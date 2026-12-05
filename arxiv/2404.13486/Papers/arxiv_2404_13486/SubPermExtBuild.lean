module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehyun Koo, "An Optimal MPC Algorithm for
   Subunit-Monge Matrix Multiplication, with Applications to LIS", arXiv:2404.13486,
   https://arxiv.org/abs/2404.13486, DOI: https://doi.org/10.1145/3626183.3659974. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_13486.MPCToolsExt

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2404_13486.UnitMongeStepEnumCols

/-!
# Left Sub-Permutation Extension Protocol and Shared Free-Bit Prefix Scan

This module implements the `(2 * L + 12)`-round deterministic MPC protocol `buildLeftExtProto`
(`main.tex:648-672`) that extends a row-compacted sub-permutation `A' : Fin kA ≃. Fin n₂` into
the full `n₂ × n₂` permutation `extendLeftSubPerm A' _` using parallel prefix sums of unoccupied
columns (`freePrefixRank`), together with distributed sub-permutation input predicates,
sorting-order helpers, and shared free-bit scan lemmas reused by `SubPermExtRight.lean`.

## Main definitions

- `IsSubPermInput`, `subPermDistVecs`: distributed nonzero-entry representation of a
  sub-permutation `P : Fin n₁ ≃. Fin n₂` on `m` machines with at most `b` entries per machine.
- `subPermExtSpace`: explicit local space bound `10 * ((L + 1) * B + 2 * b + 3)`.
- `buildLeftExtProto`: `(2 * L + 12)`-round protocol building `extendLeftSubPerm A' _`.

## Main results

- `subPermDistVecs_isSubPermInput`: canonical `subPermDistVecs` satisfies `IsSubPermInput`.
- `mergeSort_perm_eq_of_pairwise_le`: sorting any permutation of a sorted list recovers it.
- `freeBitSlice_scan_eq`, `list_sum_freeBit_le`: distributed exclusive prefix-sum alignment with
  `freePrefixRank`.
- `buildLeftExt_correct_and_space`: exact correctness and local space bound for
  `buildLeftExtProto`.
-/

public section

namespace Papers.arxiv_2404_13486

section SubPermInputAndSort

/-- Predicate asserting that `xs : Fin m → List (WVec w 2)` is a valid distributed nonzero-entry
representation of `P : Fin n₁ ≃. Fin n₂` on `m` machines with at most `b` entries per machine:
the concatenation of all machine lists is a permutation of the nonzero `(row, col)` word pairs
of `P`. -/
@[expose] def IsSubPermInput {m n₁ n₂ : ℕ} (b w : ℕ) (P : Fin n₁ ≃. Fin n₂)
    (xs : Fin m → List (WVec w 2)) : Prop :=
  (∀ u : Fin m, (xs u).length ≤ b) ∧
  ((List.finRange m).flatMap xs).Perm
    ((subPermNonzeros P).map fun p ↦
      wvec2 (encodeNatWord w p.1.val) (encodeNatWord w p.2.val))

/-- Canonical distributed `WVec w 2` array of a sub-permutation `P : Fin n₁ ≃. Fin n₂`. -/
def subPermDistVecs (b w : ℕ) {m n₁ n₂ : ℕ} (P : Fin n₁ ≃. Fin n₂) (u : Fin m) :
    List (WVec w 2) :=
  let nz := subPermNonzeros P
  distArray b (fun i : Fin nz.length ↦
    wvec2 (encodeNatWord w (nz[i.val]).1.val) (encodeNatWord w (nz[i.val]).2.val)) u

/-- Flattening `subPermDistVecs` yields `subPermDistWords`. -/
theorem subPermDistVecs_flatMap {b w m n₁ n₂ : ℕ} (P : Fin n₁ ≃. Fin n₂) (u : Fin m) :
    (subPermDistVecs b w P u).flatMap WVec.toList = subPermDistWords b w P u := by
  rw [subPermDistWords_eq_flatMap]; rfl

/-- `subPermDistVecs b w P` satisfies `IsSubPermInput b w P` whenever `min n₁ n₂ ≤ m * b`. -/
theorem subPermDistVecs_isSubPermInput {b w m n₁ n₂ : ℕ} (hb : 0 < b)
    (hmn : min n₁ n₂ ≤ m * b) (P : Fin n₁ ≃. Fin n₂) :
    IsSubPermInput (m := m) b w P (subPermDistVecs b w P) := by
  refine ⟨fun u ↦ distArray_length_le hb _ u, ?_⟩
  have hlen : (subPermNonzeros P).length ≤ m * b :=
    le_trans (subPermNonzeros_spec P).2.2.2 hmn
  unfold subPermDistVecs
  rw [distArray_flatMap_eq hb hlen]
  have heq : List.ofFn (fun i : Fin (subPermNonzeros P).length ↦
      wvec2 (encodeNatWord w ((subPermNonzeros P)[i.val]).1.val)
        (encodeNatWord w ((subPermNonzeros P)[i.val]).2.val)) =
      (subPermNonzeros P).map fun p ↦
        wvec2 (encodeNatWord w p.1.val) (encodeNatWord w p.2.val) := by
    refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
    simp
  rw [heq]

/-- Lexicographic comparison on `wvec2`: strictly smaller first coordinate implies `≤`. -/
theorem wvec2_le_of_fst_lt {w : ℕ} {a₁ b₁ a₂ b₂ : Fin (2 ^ w)} (h : a₁ < a₂) :
    wvec2 a₁ b₁ ≤ wvec2 a₂ b₂ :=
  le_of_lt ((wvec2_lt_iff a₁ b₁ a₂ b₂).mpr (Prod.Lex.left _ _ h))

/-- Sorting any permutation of a `Pairwise (· ≤ ·)` list recovers that exact list. -/
theorem mergeSort_perm_eq_of_pairwise_le {α : Type*} [LinearOrder α] {l target : List α}
    (hp : l.Perm target) (hsorted : target.Pairwise (· ≤ ·)) :
    l.mergeSort (fun x y ↦ decide (x ≤ y)) = target := by
  have hperm : (l.mergeSort (fun x y ↦ decide (x ≤ y))).Perm target :=
    (List.mergeSort_perm l _).trans hp
  have hpw : (l.mergeSort (fun x y ↦ decide (x ≤ y))).Pairwise (· ≤ ·) :=
    (List.pairwise_mergeSort (le := fun x y : α ↦ decide (x ≤ y))
      (fun _ _ _ h1 h2 ↦ decide_eq_true (le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
      (fun a b ↦ by cases le_total a b <;> simp [*]) _).imp fun h ↦ of_decide_eq_true h
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2) hpw hsorted

/-- Coordinate `0` of `wvec2 a b` via `getD`. -/
theorem wvec2_getD_0 {w : ℕ} (a b d : Fin (2 ^ w)) : (wvec2 a b).toList.getD 0 d = a := by
  rw [wvec2_toList]; rfl

/-- Coordinate `1` of `wvec2 a b` via `getD`. -/
theorem wvec2_getD_1 {w : ℕ} (a b d : Fin (2 ^ w)) : (wvec2 a b).toList.getD 1 d = b := by
  rw [wvec2_toList]; rfl

/-- Coordinate `0` of `wvec1 a` via `getD`. -/
theorem wvec1_getD_0 {w : ℕ} (a d : Fin (2 ^ w)) : (wvec1 a).toList.getD 0 d = a := by
  rw [wvec1_toList]; rfl

/-- Pairwise sortedness of the encoded row-sorted nonzero list of `P`. -/
theorem subPermNonzeros_wvec2_pairwise_le {n₁ n₂ w : ℕ} (hn₁ : n₁ < 2 ^ w)
    (P : Fin n₁ ≃. Fin n₂) :
    ((subPermNonzeros P).map fun p ↦
      wvec2 (encodeNatWord w p.1.val) (encodeNatWord w p.2.val)).Pairwise (· ≤ ·) := by
  rw [List.pairwise_map]
  exact (subPermNonzeros_spec P).2.1.imp fun {p q} hpq ↦ by
    refine wvec2_le_of_fst_lt ?_
    change (encodeNatWord w p.1.val).val < (encodeNatWord w q.1.val).val
    rw [encodeNatWord_val (lt_trans p.1.isLt hn₁), encodeNatWord_val (lt_trans q.1.isLt hn₁)]
    exact hpq

/-- Pairwise sortedness of the encoded column-sorted nonzero list of `P`. -/
theorem subPermNonzerosCol_wvec2_pairwise_le {n₂ n₃ w : ℕ} (hn₃ : n₃ < 2 ^ w)
    (P : Fin n₂ ≃. Fin n₃) :
    ((subPermNonzerosCol P).map fun p ↦
      wvec2 (encodeNatWord w p.1.val) (encodeNatWord w p.2.val)).Pairwise (· ≤ ·) := by
  rw [subPermNonzerosCol_eq_symm]
  exact subPermNonzeros_wvec2_pairwise_le hn₃ P.symm

end SubPermInputAndSort

section SharedFreeBitScan

private lemma scanListExcl_add_getElem_local (acc : ℕ) (l : List ℕ) (i : ℕ) (hi : i < l.length) :
    (scanListExcl (· + ·) acc l)[i]'(by rw [scanListExcl_length]; exact hi) =
      (l[i], acc + (l.take i).sum) := by
  induction l generalizing acc i with
  | nil => simp at hi
  | cons x t ih =>
    cases i with
    | zero => simp [scanListExcl_cons]
    | succ j =>
      simp only [scanListExcl_cons, List.getElem_cons_succ, List.take_succ_cons, List.sum_cons]
      rw [ih (acc + x) j (by simpa using hi)]
      exact Prod.ext rfl (by omega)

private lemma list_sum_take_ofFn_eq_card_filter {n : ℕ} (occ : Finset (Fin n)) (k : ℕ)
    (hk : k ≤ n) :
    ((List.ofFn (fun x : Fin n ↦ if x ∈ occ then (0 : ℕ) else 1)).take k).sum =
      (Finset.univ.filter fun y : Fin n ↦ y.val < k ∧ y ∉ occ).card := by
  have h1 : (List.ofFn (fun x : Fin n ↦ if x ∈ occ then (0 : ℕ) else 1)).take k =
      ((List.finRange n).take k).map fun x : Fin n ↦ if x ∈ occ then (0 : ℕ) else 1 := by
    rw [List.ofFn_eq_map, List.map_take]
  rw [h1]
  have h2 : ∀ l : List (Fin n),
      (l.map fun x : Fin n ↦ if x ∈ occ then (0 : ℕ) else 1).sum =
        (l.filter fun x : Fin n ↦ decide (x ∉ occ)).length := fun l ↦ by
    induction l with
    | nil => simp
    | cons x t ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      by_cases hx : x ∈ occ <;> simp [hx, ih]; omega
  rw [h2]
  have hnd : (((List.finRange n).take k).filter fun x : Fin n ↦ decide (x ∉ occ)).Nodup :=
    ((List.nodup_finRange n).take).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1; ext y
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hy, hnot⟩
    rw [List.mem_iff_getElem] at hy
    rcases hy with ⟨j, hj, hEq⟩
    have hj_k : j < k := by rw [List.length_take, List.length_finRange] at hj; omega
    have hval : y.val = j := by
      have : ((List.finRange n).take k)[j] = ⟨j, lt_of_lt_of_le hj_k hk⟩ := by simp
      rw [this] at hEq; exact (congrArg Fin.val hEq).symm
    exact ⟨hval ▸ hj_k, hnot⟩
  · rintro ⟨hyk, hnot⟩
    refine ⟨?_, hnot⟩
    rw [List.mem_iff_getElem]
    exact ⟨y.val, by rw [List.length_take, List.length_finRange]; omega, by simp⟩

/-- Distributed exclusive prefix sum of the indicator `x ∉ occ` equals `freePrefixRank occ x`. -/
theorem freeBitSlice_scan_eq {m b n₂ : ℕ} (hb : 0 < b) (_hn₂ : n₂ ≤ m * b)
    (occ : Finset (Fin n₂)) (u : Fin m) :
    let f : Fin n₂ → ℕ := fun x ↦ if x ∈ occ then 0 else 1
    let xs : Fin m → List ℕ := fun v ↦ distArray b f v
    let prefU := rangeProd (· + ·) 0 (fun v ↦ (xs v).sum) 0 u.val
    scanListExcl (· + ·) prefU (xs u) =
      (List.finRange (min b (n₂ - u.val * b))).map fun off ↦
        let x : Fin n₂ := ⟨u.val * b + off.val, by omega⟩
        (if x ∈ occ then 0 else 1, freePrefixRank occ x) := by
  intro f xs prefU
  have hlen_u : (xs u).length = min b (n₂ - u.val * b) := by
    dsimp only [xs]; rw [distArray_eq_drop_take hb, List.length_take, List.length_drop,
      List.length_ofFn]
  have hpref_eq : prefU = ((List.ofFn f).take (u.val * b)).sum := by
    have hfun : (fun v ↦ (xs v).sum) = fun v ↦ (xs v).foldl (· + ·) 0 := by
      funext v
      have hfold : ∀ (a : ℕ) (l : List ℕ), l.foldl (· + ·) a = a + l.sum := fun a l ↦ by
        induction l generalizing a with
        | nil => simp
        | cons x t ih => simp only [List.foldl_cons, List.sum_cons, ih]; omega
      rw [hfold, Nat.zero_add]
    dsimp only [prefU]
    rw [hfun, rangeProd_eq_foldl_take (· + ·) 0 Nat.add_assoc Nat.zero_add Nat.add_zero xs
      u.val (le_of_lt u.isLt)]
    have hfold : ∀ (a : ℕ) (l : List ℕ), l.foldl (· + ·) a = a + l.sum := fun a l ↦ by
      induction l generalizing a with
      | nil => simp
      | cons x t ih => simp only [List.foldl_cons, List.sum_cons, ih]; omega
    rw [hfold, Nat.zero_add]
    have hflat_take :
        ((List.finRange m).take u.val).flatMap xs = (List.ofFn f).take (u.val * b) := by
      have hrec : ∀ k ≤ m, ((List.finRange m).take k).flatMap xs = (List.ofFn f).take (k * b) := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
          rw [List.take_add_one, List.getElem?_eq_getElem (by rw [List.length_finRange]; omega),
            Option.toList_some, List.flatMap_append, List.flatMap_singleton, ih (by omega)]
          simp only [List.getElem_finRange]
          dsimp only [xs]
          rw [distArray_eq_drop_take hb]
          have hmul : (k + 1) * b = k * b + b := by ring
          rw [hmul, ← List.take_append_drop (k * b) ((List.ofFn f).take (k * b + b)),
            List.take_take, Nat.min_eq_left (by omega), List.drop_take]
          have hsub : k * b + b - k * b = b := by omega
          rw [hsub]; simp only [Fin.val_cast]
      exact hrec u.val (le_of_lt u.isLt)
    rw [hflat_take]
  refine List.ext_getElem (by rw [scanListExcl_length, hlen_u, List.length_map,
      List.length_finRange]) fun i h1 h2 ↦ ?_
  have hi_u : i < (xs u).length := by rw [scanListExcl_length] at h1; exact h1
  have hi_min : i < min b (n₂ - u.val * b) := hlen_u ▸ hi_u
  rw [scanListExcl_add_getElem_local prefU (xs u) i hi_u, List.getElem_map, List.getElem_finRange]
  have hget : (xs u)[i]'hi_u = f ⟨u.val * b + i, by omega⟩ := by
    dsimp only [xs]; simp only [distArray_eq_drop_take hb, List.getElem_take, List.getElem_drop,
      List.getElem_ofFn]
  have htake_u : (xs u).take i = ((List.ofFn f).drop (u.val * b)).take i := by
    dsimp only [xs]; rw [distArray_eq_drop_take hb, List.take_take, Nat.min_eq_left (by omega)]
  have hsum_add : prefU + ((xs u).take i).sum = ((List.ofFn f).take (u.val * b + i)).sum := by
    rw [hpref_eq, htake_u, ← List.sum_append]
    congr 1
    rw [← List.take_append_drop (u.val * b) ((List.ofFn f).take (u.val * b + i)),
      List.take_take, Nat.min_eq_left (by omega), List.drop_take]
    have hsub : u.val * b + i - u.val * b = i := by omega
    rw [hsub]
  rw [hget, hsum_add, list_sum_take_ofFn_eq_card_filter occ (u.val * b + i) (by omega)]
  dsimp only [f]
  rw [freePrefixRank_eq_card]
  simp only [Fin.val_cast]

/-- Total sum of distributed free-bit indicators across all machines is at most `n₂`. -/
theorem list_sum_freeBit_le {m b n₂ : ℕ} (hb : 0 < b) (hn₂ : n₂ ≤ m * b)
    (occ : Finset (Fin n₂)) :
    ((List.finRange m).flatMap fun v ↦
      distArray b (fun x : Fin n₂ ↦ if x ∈ occ then (0 : ℕ) else 1) v).sum ≤ n₂ := by
  rw [distArray_flatMap_eq hb hn₂]
  have h := list_sum_take_ofFn_eq_card_filter occ n₂ le_rfl
  rw [List.take_of_length_le (by simp)] at h
  rw [h]
  exact le_trans (Finset.card_le_univ _) (by simp)

/-- Injectivity bound on `List.filterMap` into a finite type `α`. -/
theorem filterMap_flatMap_length_le_card {α β : Type*} [Fintype α]
    (l : List β) (key : β → Option α) (hinj : ∀ x ∈ l, ∀ y ∈ l, key x = key y →
      (key x).isSome → x = y) (hnd : l.Nodup) :
    (l.filterMap key).length ≤ Fintype.card α := by
  classical
  have hnd_fm : (l.filterMap key).Nodup := by
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.nodup_cons] at hnd
      cases hk : key a with
      | none =>
        simp only [List.filterMap_cons, hk]
        exact ih (fun x hx y hy hEq hsome ↦
          hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hEq hsome) hnd.2
      | some k =>
        simp only [List.filterMap_cons, hk, List.nodup_cons]
        refine ⟨fun hmem ↦ ?_, ih (fun x hx y hy hEq hsome ↦
          hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hEq hsome) hnd.2⟩
        rw [List.mem_filterMap] at hmem
        rcases hmem with ⟨y, hy, hyk⟩
        have hEq := hinj a List.mem_cons_self y (List.mem_cons_of_mem _ hy)
          (hk.trans hyk.symm) (by simp [hk])
        exact hnd.1 (hEq ▸ hy)
  rw [← List.toFinset_card_of_nodup hnd_fm]
  exact Finset.card_le_univ _

/-- Exact length of `distArray b f u` for a length-`n` array. -/
theorem distArray_length_min {m b n : ℕ} {X : Type*} (hb : 0 < b) (f : Fin n → X)
    (u : Fin m) : (distArray b f u).length = min b (n - u.val * b) := by
  rw [distArray_eq_drop_take hb, List.length_take, List.length_drop, List.length_ofFn]

/-- Length of a flattened `List (WVec w 2)` equals twice its length. -/
theorem length_flatMap_wvec2_list {w : ℕ} (l : List (WVec w 2)) :
    (l.flatMap WVec.toList).length = 2 * l.length := by
  rw [length_flatMap_wvec]

end SharedFreeBitScan

section BuildLeftAndRightExt

/-- Uniform local space bound for `buildLeftExtProto` and `buildRightExtProto`. -/
@[expose] def subPermExtSpace (B L b : ℕ) : ℕ :=
  10 * ((L + 1) * B + 2 * b + 3)

/-- Equational formula for `subPermExtSpace`. -/
theorem subPermExtSpace_eq (B L b : ℕ) :
    subPermExtSpace B L b = 10 * ((L + 1) * B + 2 * b + 3) := by rfl

/-- `(2 * L + 12)`-round deterministic MPC protocol extending a row-compacted sub-permutation
`A' : Fin kA ≃. Fin n₂` (given as `packPair w [kA] (distArray (2 * b) sortedA)`) to the full
permutation `extendLeftSubPerm A' _` (`main.tex:671`). -/
def buildLeftExtProto (n₂ m b B L w : ℕ) : MPCProtocol m (Fin (2 ^ w)) :=
  let z := encodeNatWord w 0
  let p0 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (_, sA) := unpackPair mem
    packPair w sA mem
  let a1 : MPCProtocol m (Fin (2 ^ w)) := routeWVecMap fun _ mem ↦
    (decodeStream 2 (by decide) (WVec.ofList? 2) mem).filterMap fun v ↦
      let c := (v.toList.getD 1 z).val
      if h : c / b < m then some (⟨c / b, h⟩, wvec1 (encodeNatWord w c)) else none
  let a2 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun v mem ↦
    let occV := decodeStream 1 (by decide) (WVec.ofList? 1) mem
    (List.finRange (min b (n₂ - v.val * b))).map fun off ↦
      let c := v.val * b + off.val
      if occV.any (fun x ↦ decide ((x.toList.getD 0 z).val = c)) then
        encodeNatWord w 0
      else
        encodeNatWord w 1
  let a3 : MPCProtocol m (Fin (2 ^ w)) := fwPrefixScanExclNat m B L w
  let a4 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun v mem ↦
    let pairs := decodeStream 2 (by decide) (WVec.ofList? 2) mem
    (pairs.zipIdx.filterMap fun p ↦
      let bit := (p.1.toList.getD 0 z).val
      let rk := (p.1.toList.getD 1 z).val
      if bit = 1 then some (wvec2 (encodeNatWord w rk) (encodeNatWord w (v.val * b + p.2)))
      else none).flatMap WVec.toList
  let innerA := a1.seq 1 (a2.seq 1 (a3.seq (2 * L + 4) a4))
  let p1 := innerA.withSaved (2 * L + 7)
  let p2 : MPCProtocol m (Fin (2 ^ w)) := routeWVecMap fun u mem ↦
    let (freeW, savedW) := unpackPair mem
    let (kAW, sAW) := unpackPair savedW
    let kA := (kAW.getD 0 z).val
    let freeVecs := decodeStream 2 (by decide) (WVec.ofList? 2) freeW
    let sAVecs := decodeStream 2 (by decide) (WVec.ofList? 2) sAW
    let freeMsgs := freeVecs.filterMap fun v ↦
      let r := (v.toList.getD 0 z).val
      if h : r / b < m then some (⟨r / b, h⟩, v) else none
    let occMsgs := sAVecs.zipIdx.filterMap fun p ↦
      let i := u.val * (2 * b) + p.2
      let r := (n₂ - kA) + i
      let cW := p.1.toList.getD 1 z
      if h : r / b < m then some (⟨r / b, h⟩, wvec2 (encodeNatWord w r) cW) else none
    freeMsgs ++ occMsgs
  let p3 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun v mem ↦
    let recV := decodeStream 2 (by decide) (WVec.ofList? 2) mem
    placeByKey (min b (n₂ - v.val * b))
      (fun x ↦ (x.toList.getD 0 z).val - v.val * b)
      (fun x ↦ x.toList.getD 1 z) z recV
  p0.seq 1 (p1.seq (2 * L + 9) (p2.seq 1 p3))

/-- Exact correctness and space bound for `buildLeftExtProto` (`main.tex:671`). -/
theorem buildLeftExt_correct_and_space {n₁ n₂ m b B L w : ℕ}
    (hb : 0 < b) (hB : 0 < B) (hL : 1 ≤ L) (hmL : m ≤ B ^ L) (hn₂ : n₂ ≤ m * b)
    (h2 : 2 < 2 ^ w) (hL_w : L < 2 ^ w) (hB_w : B < 2 ^ w)
    (hS_w : subPermExtSpace B L b < 2 ^ w) (hn₂_w : n₂ < 2 ^ w)
    (P_A : Fin n₁ ≃. Fin n₂) :
    let nzA := subPermNonzeros P_A
    let kA := nzA.length
    let A' := compactLeftSubPerm P_A
    let hA_tot : ∀ i : Fin kA, ∃ c : Fin n₂, A' i = some c := fun i ↦
      ⟨(nzA[i.val]).2, (compactLeft_spec P_A).2.2 i⟩
    let σA := extendLeftSubPerm A' hA_tot
    let sortedA : Fin kA → WVec w 2 := fun i ↦
      wvec2 (encodeNatWord w (nzA[i.val]).1.val) (encodeNatWord w (nzA[i.val]).2.val)
    let init : Fin m → List (Fin (2 ^ w)) := fun u ↦
      packPair w [encodeNatWord w kA] ((distArray (2 * b) sortedA u).flatMap WVec.toList)
    (∀ u : Fin m,
      (buildLeftExtProto n₂ m b B L w).run init (2 * L + 12) u =
        distArray b (fun r : Fin n₂ ↦ encodeNatWord w (σA r).val) u) ∧
    (buildLeftExtProto n₂ m b B L w).RespectsSpace init (2 * L + 12) (subPermExtSpace B L b) := by
  classical
  intro nzA kA A' hA_tot σA sortedA init
  let z := encodeNatWord w 0
  let S := subPermExtSpace B L b
  have h1 : 1 < 2 ^ w := by omega
  have hLB : 1 ≤ (L + 1) * B := Nat.mul_pos (by omega) hB
  have h2b_pos : 0 < 2 * b := by omega
  have hkA_le : kA ≤ n₂ := le_trans (subPermNonzeros_spec P_A).2.2.2 (min_le_right ..)
  have hkA_le_m2b : kA ≤ m * (2 * b) := by
    have : m * b ≤ m * (2 * b) := Nat.mul_le_mul_left m (by omega)
    omega
  have hkA_w : kA < 2 ^ w := lt_of_le_of_lt hkA_le hn₂_w
  let occ : Finset (Fin n₂) := Finset.univ.filter fun c : Fin n₂ ↦ (A'.symm c).isSome
  have hσ_spec := extendLeftSubPerm_spec A' hA_tot
  let sA_w : Fin m → List (Fin (2 ^ w)) := fun u ↦ (distArray (2 * b) sortedA u).flatMap WVec.toList
  have hsA_len : ∀ u : Fin m, (sA_w u).length ≤ 4 * b := fun u ↦ by
    dsimp only [sA_w]; rw [length_flatMap_wvec2_list]
    have := distArray_length_le h2b_pos sortedA u; omega
  have hinit_len : ∀ u : Fin m, (init u).length ≤ 4 * b + 2 := fun u ↦ by
    dsimp only [init]; rw [packPair_length]
    have := hsA_len u; dsimp only [sA_w] at this; simp only [List.length_singleton]; omega
  have hunpack_init : ∀ u : Fin m,
      unpackPair (init u) = ([encodeNatWord w kA], sA_w u) :=
    fun u ↦ unpackPair_packPair (by rw [List.length_singleton]; exact h1)
  let p0 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (_, sA) := unpackPair mem
    packPair w sA mem
  let emitA1 : Fin m → List (Fin (2 ^ w)) → List (Fin m × WVec w 1) := fun _ mem ↦
    (decodeStream 2 (by decide) (WVec.ofList? 2) mem).filterMap fun v ↦
      let c := (v.toList.getD 1 z).val
      if h : c / b < m then some (⟨c / b, h⟩, wvec1 (encodeNatWord w c)) else none
  let a1 : MPCProtocol m (Fin (2 ^ w)) := routeWVecMap emitA1
  let a2 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun v mem ↦
    let occV := decodeStream 1 (by decide) (WVec.ofList? 1) mem
    (List.finRange (min b (n₂ - v.val * b))).map fun off ↦
      let c := v.val * b + off.val
      if occV.any (fun x ↦ decide ((x.toList.getD 0 z).val = c)) then
        encodeNatWord w 0
      else
        encodeNatWord w 1
  let a3 : MPCProtocol m (Fin (2 ^ w)) := fwPrefixScanExclNat m B L w
  let a4 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun v mem ↦
    let pairs := decodeStream 2 (by decide) (WVec.ofList? 2) mem
    (pairs.zipIdx.filterMap fun p ↦
      let bit := (p.1.toList.getD 0 z).val
      let rk := (p.1.toList.getD 1 z).val
      if bit = 1 then some (wvec2 (encodeNatWord w rk) (encodeNatWord w (v.val * b + p.2)))
      else none).flatMap WVec.toList
  let innerA := a1.seq 1 (a2.seq 1 (a3.seq (2 * L + 4) a4))
  let p1 := innerA.withSaved (2 * L + 7)
  let emitP2 : Fin m → List (Fin (2 ^ w)) → List (Fin m × WVec w 2) := fun u mem ↦
    let (freeW, savedW) := unpackPair mem
    let (kAW, sAW) := unpackPair savedW
    let kA' := (kAW.getD 0 z).val
    let freeVecs := decodeStream 2 (by decide) (WVec.ofList? 2) freeW
    let sAVecs := decodeStream 2 (by decide) (WVec.ofList? 2) sAW
    let freeMsgs := freeVecs.filterMap fun v ↦
      let r := (v.toList.getD 0 z).val
      if h : r / b < m then some (⟨r / b, h⟩, v) else none
    let occMsgs := sAVecs.zipIdx.filterMap fun p ↦
      let i := u.val * (2 * b) + p.2
      let r := (n₂ - kA') + i
      let cW := p.1.toList.getD 1 z
      if h : r / b < m then some (⟨r / b, h⟩, wvec2 (encodeNatWord w r) cW) else none
    freeMsgs ++ occMsgs
  let p2 : MPCProtocol m (Fin (2 ^ w)) := routeWVecMap emitP2
  let p3 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun v mem ↦
    let recV := decodeStream 2 (by decide) (WVec.ofList? 2) mem
    placeByKey (min b (n₂ - v.val * b))
      (fun x ↦ (x.toList.getD 0 z).val - v.val * b)
      (fun x ↦ x.toList.getD 1 z) z recV
  let st0 : Fin m → List (Fin (2 ^ w)) := fun u ↦ packPair w (sA_w u) (init u)
  have hp0_run : p0.run init 1 = st0 := funext fun u ↦ by
    rw [MPCProtocol.run_localStep, hunpack_init u]
  have hp0_sp : p0.RespectsSpace init 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by have := hinit_len u; dsimp only [S, subPermExtSpace]; omega)
      (fun u ↦ by
        have h' := congrFun hp0_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st0, S, subPermExtSpace]; rw [packPair_length]
        have := hsA_len u; have := hinit_len u; omega)
  -- Analyze `innerA` on `sA_w`.
  let sIn : ℕ := 4 * ((L + 1) * B + 1 + b)
  let recvA1 : Fin m → List (WVec w 1) := fun v ↦
    (List.finRange kA).filterMap fun i ↦
      let c := (nzA[i.val]).2
      if c.val / b = v.val then some (wvec1 (encodeNatWord w c.val)) else none
  have hdiv_m : ∀ c : Fin n₂, c.val / b < m := fun c ↦
    Nat.div_lt_of_lt_mul (mul_comm m b ▸ lt_of_lt_of_le c.isLt hn₂)
  have hemitA1 : ∀ u : Fin m, emitA1 u (sA_w u) =
      distArray (2 * b) (fun i : Fin kA ↦
        let c := (nzA[i.val]).2
        ((⟨c.val / b, hdiv_m c⟩ : Fin m), wvec1 (encodeNatWord w c.val))) u := fun u ↦ by
    dsimp only [emitA1, sA_w]
    rw [decodeStream_wvec (by decide), distArray_eq_drop_take h2b_pos,
      distArray_eq_drop_take h2b_pos, List.ofFn_eq_map, List.ofFn_eq_map,
      ← List.map_drop, ← List.map_take, ← List.map_drop, ← List.map_take, List.filterMap_map]
    have hmap_eq : ∀ l : List (Fin kA),
        (l.filterMap fun i ↦
          let c := ((sortedA i).toList.getD 1 z).val
          if h : c / b < m then some ((⟨c / b, h⟩ : Fin m), wvec1 (encodeNatWord w c))
          else none) =
        l.map fun i ↦
          let c := (nzA[i.val]).2
          ((⟨c.val / b, hdiv_m c⟩ : Fin m), wvec1 (encodeNatWord w c.val)) := fun l ↦ by
      induction l with
      | nil => rfl
      | cons i t ih =>
        rw [List.filterMap_cons, List.map_cons]
        have hhead : (let c := ((sortedA i).toList.getD 1 z).val
            if h : c / b < m then some ((⟨c / b, h⟩ : Fin m), wvec1 (encodeNatWord w c))
            else none) =
          some ((⟨(nzA[i.val]).2.val / b, hdiv_m (nzA[i.val]).2⟩ : Fin m),
            wvec1 (encodeNatWord w (nzA[i.val]).2.val)) := by
          simp only [sortedA, wvec2_getD_1, encodeNatWord_val (lt_trans (nzA[i.val]).2.isLt hn₂_w),
            hdiv_m, ↓reduceDIte]
        rw [hhead, ih]
    exact hmap_eq _
  have hrecvA1_eq : ∀ v : Fin m,
      ((List.finRange m).flatMap fun u ↦
        (emitA1 u (sA_w u)).filterMap fun p ↦ if p.1 = v then some p.2 else none) =
      recvA1 v := fun v ↦ by
    simp_rw [hemitA1]
    rw [← List.filterMap_flatMap, distArray_flatMap_eq h2b_pos hkA_le_m2b, List.ofFn_eq_map,
      List.filterMap_map]
    refine List.filterMap_congr fun i _ ↦ ?_
    dsimp only [Function.comp_apply]
    by_cases h : (nzA[i.val]).2.val / b = v.val <;> simp [Fin.ext_iff, h]
  have hrecvA1_mem : ∀ (v : Fin m) (c : Fin n₂),
      c.val / b = v.val →
      ((recvA1 v).any (fun x ↦ decide ((x.toList.getD 0 z).val = c.val)) = true ↔ c ∈ occ) := by
    intro v c hdiv
    simp only [List.any_eq_true, decide_eq_true_eq, recvA1, List.mem_filterMap, List.mem_finRange,
      true_and]
    constructor
    · rintro ⟨x, ⟨i, hi⟩, hx⟩
      by_cases hci : (nzA[i.val]).2.val / b = v.val
      · simp only [hci, ↓reduceIte, Option.some.injEq] at hi
        rw [← hi, wvec1_getD_0, encodeNatWord_val (lt_trans (nzA[i.val]).2.isLt hn₂_w)] at hx
        have hEq : (nzA[i.val]).2 = c := Fin.ext hx
        have hAi : A' i = some c := hEq ▸ (compactLeft_spec P_A).2.2 i
        have hsym := A'.eq_some_iff.mpr hAi
        simp [occ, hsym]
      · simp [hci] at hi
    · intro hc_occ
      simp only [occ, Finset.mem_filter, Finset.mem_univ, true_and,
        Option.isSome_iff_exists] at hc_occ
      rcases hc_occ with ⟨i, hi⟩
      have hAi : A' i = some c := A'.eq_some_iff.mp hi
      have hEq : (nzA[i.val]).2 = c :=
        Option.some.inj ((compactLeft_spec P_A).2.2 i |>.symm.trans hAi)
      refine ⟨wvec1 (encodeNatWord w c.val), ⟨i, ?_⟩, ?_⟩
      · simp [hEq, hdiv]
      · rw [wvec1_getD_0, encodeNatWord_val (lt_trans c.isLt hn₂_w)]
  have hrecvA1_len : ∀ v : Fin m, (recvA1 v).length ≤ b := fun v ↦ by
    dsimp only [recvA1]
    have hkey_eq : ((List.finRange kA).filterMap fun i ↦
        let c := (nzA[i.val]).2
        if c.val / b = v.val then some (wvec1 (encodeNatWord w c.val)) else none).length =
      ((List.finRange kA).filterMap fun i : Fin kA ↦
        let c := (nzA[i.val]).2
        if c.val / b = v.val then
          some (⟨c.val % b, Nat.mod_lt _ hb⟩ : Fin b)
        else none).length := by
      generalize List.finRange kA = l
      induction l with
      | nil => rfl
      | cons i t ih =>
        simp only [List.filterMap_cons]
        by_cases h : (nzA[i.val]).2.val / b = v.val <;> simp [h, ih]
    rw [hkey_eq]
    have hle := filterMap_flatMap_length_le_card (List.finRange kA)
      (fun i : Fin kA ↦
        let c := (nzA[i.val]).2
        if c.val / b = v.val then some (⟨c.val % b, Nat.mod_lt _ hb⟩ : Fin b) else none)
      (fun i _ j _ hEq hsome ↦ by
        dsimp only [] at hEq hsome
        by_cases hi : (nzA[i.val]).2.val / b = v.val
        · by_cases hj : (nzA[j.val]).2.val / b = v.val
          · simp only [hi, hj, ↓reduceIte, Option.some.injEq, Fin.ext_iff] at hEq
            have hcEq : (nzA[i.val]).2 = (nzA[j.val]).2 := Fin.ext (by
              rw [← Nat.div_add_mod (nzA[i.val]).2.val b, ← Nat.div_add_mod (nzA[j.val]).2.val b,
                hi, hj, hEq])
            have hAi := (compactLeft_spec P_A).2.2 i
            have hAj := (compactLeft_spec P_A).2.2 j
            rw [hcEq] at hAi
            exact A'.inj hAi hAj
          · simp [hi, hj] at hEq
        · simp [hi] at hsome)
      (List.nodup_finRange kA)
    simpa using hle
  have ha1_run : a1.run sA_w 1 = fun v ↦ (recvA1 v).flatMap WVec.toList := funext fun v ↦ by
    rw [routeWVecMap_run, hrecvA1_eq v]
  have ha1_sp : a1.RespectsSpace sA_w 1 sIn :=
    routeWVecMap_respectsSpace _ _ _
      (fun u ↦ by have := hsA_len u; dsimp only [sIn]; omega)
      (fun u ↦ by
        rw [hemitA1 u]
        exact le_trans (Nat.mul_le_mul_left 1 (distArray_length_le h2b_pos _ u))
          (by dsimp only [sIn]; omega))
      (fun v ↦ by rw [hrecvA1_eq v]; have := hrecvA1_len v; dsimp only [sIn]; omega)
  let freeBits : Fin m → List ℕ := fun v ↦
    distArray b (fun x : Fin n₂ ↦ if x ∈ occ then 0 else 1) v
  have ha2_run : a2.run (fun v ↦ (recvA1 v).flatMap WVec.toList) 1 =
      fun v ↦ (freeBits v).map (encodeNatWord w) := funext fun v ↦ by
    rw [MPCProtocol.run_localStep, decodeStream_wvec (by decide)]
    dsimp only [freeBits]
    have hlen_fb : (distArray b (fun x : Fin n₂ ↦ if x ∈ occ then 0 else 1) v).length =
        min b (n₂ - v.val * b) := distArray_length_min hb _ v
    refine List.ext_getElem (by rw [List.length_map, List.length_finRange, List.length_map,
        hlen_fb]) fun i h1' h2' ↦ ?_
    have hi_min : i < min b (n₂ - v.val * b) := by simpa using h1'
    have hlt_n₂ : v.val * b + i < n₂ := by omega
    have hdiv_i : (v.val * b + i) / b = v.val := by
      have : i < b := by omega
      rw [mul_comm v.val b, Nat.mul_add_div hb, Nat.div_eq_of_lt this]; omega
    rw [List.getElem_map, List.getElem_finRange, List.getElem_map]
    have hdt : (distArray b (fun x : Fin n₂ ↦ if x ∈ occ then 0 else 1) v)[i]'(hlen_fb ▸ hi_min) =
        if (⟨v.val * b + i, hlt_n₂⟩ : Fin n₂) ∈ occ then 0 else 1 := by
      simp only [distArray_eq_drop_take hb, List.getElem_take, List.getElem_drop, List.getElem_ofFn]
    rw [hdt]
    have hiff := hrecvA1_mem v ⟨v.val * b + i, hlt_n₂⟩ hdiv_i
    dsimp only [Fin.val_cast, Fin.val_mk]
    by_cases hmem : (⟨v.val * b + i, hlt_n₂⟩ : Fin n₂) ∈ occ
    · have htrue := hiff.mpr hmem; simp only [htrue, hmem, ↓reduceIte]
    · have hfalse : (recvA1 v).any (fun x ↦ decide ((x.toList.getD 0 z).val = v.val * b + i)) =
          false := Bool.eq_false_iff.mpr fun ht ↦ hmem (hiff.mp ht)
      simp only [hfalse, Bool.false_eq_true, hmem, ↓reduceIte]
  have ha2_sp : a2.RespectsSpace (fun v ↦ (recvA1 v).flatMap WVec.toList) 1 sIn :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun v ↦ by rw [length_flatMap_wvec]; have := hrecvA1_len v; dsimp only [sIn]; omega)
      (fun v ↦ by
        have h' := congrFun ha2_run v; rw [MPCProtocol.run_localStep] at h'; rw [h']
        rw [List.length_map]
        have hlen := distArray_length_le hb (fun x : Fin n₂ ↦ if x ∈ occ then 0 else 1) v
        dsimp only [freeBits, sIn]; omega)
  have ha3 := fwPrefixScanExclNat_correct_and_space hB hL hmL h2 hL_w hB_w freeBits
    (fun v ↦ distArray_length_le hb _ v)
    (lt_of_le_of_lt (list_sum_freeBit_le hb hn₂ occ) hn₂_w)
  let freeVecs : Fin m → List (WVec w 2) := fun v ↦
    (List.finRange (min b (n₂ - v.val * b))).filterMap fun off ↦
      let c : Fin n₂ := ⟨v.val * b + off.val, by omega⟩
      if c ∈ occ then none
      else some (wvec2 (encodeNatWord w (freePrefixRank occ c)) (encodeNatWord w c.val))
  have hfreeVecs_len : ∀ v : Fin m, (freeVecs v).length ≤ b := fun v ↦ by
    dsimp only [freeVecs]
    exact le_trans (List.length_filterMap_le ..) (by rw [List.length_finRange]; omega)
  let stA3 : Fin m → List (Fin (2 ^ w)) := fun v ↦
    (scanListExcl (· + ·) (rangeProd (· + ·) 0 (fun u ↦ (freeBits u).sum) 0 v.val)
      (freeBits v)).flatMap fun p ↦ [encodeNatWord w p.1, encodeNatWord w p.2]
  have ha4_run : a4.run stA3 1 = fun v ↦ (freeVecs v).flatMap WVec.toList := funext fun v ↦ by
    rw [MPCProtocol.run_localStep]
    have hstA3_wvec : stA3 v =
        ((scanListExcl (· + ·) (rangeProd (· + ·) 0 (fun u ↦ (freeBits u).sum) 0 v.val)
          (freeBits v)).map fun p ↦ wvec2 (encodeNatWord w p.1) (encodeNatWord w p.2)).flatMap
            WVec.toList := by
      dsimp only [stA3]; rw [List.flatMap_map]
      refine List.flatMap_congr fun p _ ↦ ?_
      rw [wvec2_toList]
    rw [hstA3_wvec, decodeStream_wvec (by decide), freeBitSlice_scan_eq hb hn₂ occ v,
      List.map_map]
    dsimp only []
    congr 1
    have hzip : ∀ (l : List (Fin (min b (n₂ - v.val * b))))
        (g : Fin (min b (n₂ - v.val * b)) → WVec w 2) (k : ℕ),
        (l.map g).zipIdx k = (l.zipIdx k).map fun p ↦ (g p.1, p.2) := fun l g k ↦ by
      induction l generalizing k with
      | nil => rfl
      | cons a t ih => simp [List.zipIdx_cons, ih]
    rw [hzip, List.filterMap_map]
    have hfr_zip : (List.finRange (min b (n₂ - v.val * b))).zipIdx =
        (List.finRange (min b (n₂ - v.val * b))).map fun off ↦ (off, off.val) := by
      refine List.ext_getElem (by simp) fun i h1' h2' ↦ ?_
      simp [List.getElem_zipIdx]
    rw [hfr_zip, List.filterMap_map]
    refine List.filterMap_congr fun off _ ↦ ?_
    dsimp only [Function.comp_apply]
    rw [wvec2_getD_0, wvec2_getD_1]
    set c : Fin n₂ := ⟨v.val * b + off.val, by omega⟩
    by_cases hc : c ∈ occ
    · simp only [hc, ↓reduceIte, encodeNatWord_val (by omega : 0 < 2 ^ w),
        show (0 : ℕ) ≠ 1 by decide]
    · have hrk_lt : freePrefixRank occ c < 2 ^ w := by
        have := (freePrefixRank_spec occ).1 c hc; omega
      simp only [hc, ↓reduceIte, encodeNatWord_val (by omega : 1 < 2 ^ w),
        encodeNatWord_val hrk_lt]
  have ha4_sp : a4.RespectsSpace stA3 1 sIn :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun v ↦ by
        have hsp' := (MPCProtocol.respectsSpace_iff ..).mp ha3.2
        have hle := hsp'.2.2 (2 * L + 4) le_rfl v
        rw [ha3.1 v] at hle; exact hle)
      (fun v ↦ by
        have h' := congrFun ha4_run v; rw [MPCProtocol.run_localStep] at h'; rw [h']
        rw [length_flatMap_wvec2_list]; have := hfreeVecs_len v; dsimp only [sIn]; omega)
  have hinner_run : innerA.run sA_w (2 * L + 7) = fun v ↦ (freeVecs v).flatMap WVec.toList := by
    have hR : 2 * L + 7 = 1 + (1 + ((2 * L + 4) + 1)) := by omega
    rw [hR]; dsimp only [innerA]
    rw [MPCProtocol.run_seq, ha1_run, MPCProtocol.run_seq, ha2_run, MPCProtocol.run_seq]
    have hst : a3.run (fun v ↦ (freeBits v).map (encodeNatWord w)) (2 * L + 4) = stA3 :=
      funext ha3.1
    rw [hst, ha4_run]
  have hinner_sp : innerA.RespectsSpace sA_w (2 * L + 7) sIn := by
    have hR : 2 * L + 7 = 1 + (1 + ((2 * L + 4) + 1)) := by omega
    rw [hR]; dsimp only [innerA]
    refine MPCProtocol.respectsSpace_seq ha1_sp ?_; rw [ha1_run]
    refine MPCProtocol.respectsSpace_seq ha2_sp ?_; rw [ha2_run]
    refine MPCProtocol.respectsSpace_seq ha3.2 ?_
    have hst : a3.run (fun v ↦ (freeBits v).map (encodeNatWord w)) (2 * L + 4) = stA3 :=
      funext ha3.1
    rw [hst]; exact ha4_sp
  have hp1_res := MPCProtocol.withSaved_run_and_space h1
    (by dsimp only [sIn, S, subPermExtSpace] at hS_w ⊢; omega) hinner_sp hinit_len
  let st1 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w ((freeVecs u).flatMap WVec.toList) (init u)
  have hp1_run : p1.run st0 (2 * L + 9) = st1 := funext fun u ↦ by
    have h := hp1_res.1 u
    rw [hinner_run] at h; exact h
  have hp1_sp : p1.RespectsSpace st0 (2 * L + 9) S :=
    MPCProtocol.respectsSpace_mono hp1_res.2
      (by dsimp only [sIn, S, subPermExtSpace]; omega)
  -- Analyze Phase `p2` (scatter `(r, σA r)` to `r / b`) and `p3` (reconstruct `distArray b σA`).
  let freeEmit : Fin m → List (Fin m × WVec w 2) := fun u ↦
    (freeVecs u).filterMap fun v ↦
      let r := (v.toList.getD 0 z).val
      if h : r / b < m then some (⟨r / b, h⟩, v) else none
  let occEmit : Fin m → List (Fin m × WVec w 2) := fun u ↦
    (distArray (2 * b) sortedA u).zipIdx.filterMap fun p ↦
      let i := u.val * (2 * b) + p.2
      let r := (n₂ - kA) + i
      let cW := p.1.toList.getD 1 z
      if h : r / b < m then some (⟨r / b, h⟩, wvec2 (encodeNatWord w r) cW) else none
  have hemit2_eq : ∀ u : Fin m, emitP2 u (st1 u) = freeEmit u ++ occEmit u := fun u ↦ by
    have hfl : ((freeVecs u).flatMap WVec.toList).length < 2 ^ w := by
      rw [length_flatMap_wvec2_list]; have := hfreeVecs_len u
      dsimp only [S, subPermExtSpace] at hS_w; omega
    dsimp only [emitP2, st1]
    rw [unpackPair_packPair hfl, hunpack_init u, decodeStream_wvec (by decide),
      decodeStream_wvec (by decide)]
    simp only [List.getD_cons_zero, encodeNatWord_val hkA_w, freeEmit, occEmit]
  have hfreeEmit_flat : (List.finRange m).flatMap freeEmit =
      (List.finRange n₂).filterMap fun c : Fin n₂ ↦
        if c ∈ occ then none
        else
          let r := σA.symm c
          some ((⟨r.val / b, hdiv_m r⟩ : Fin m),
            wvec2 (encodeNatWord w r.val) (encodeNatWord w c.val)) := by
    have hu_eq : ∀ u : Fin m, freeEmit u =
        (distArray b (fun c : Fin n₂ ↦
          if c ∈ occ then none
          else
            let r := σA.symm c
            some ((⟨r.val / b, hdiv_m r⟩ : Fin m),
              wvec2 (encodeNatWord w r.val) (encodeNatWord w c.val))) u).filterMap id := fun u ↦ by
      dsimp only [freeEmit, freeVecs]
      rw [distArray_eq_drop_take hb, List.ofFn_eq_map, ← List.map_drop, ← List.map_take,
        List.filterMap_map]
      have hdt_eq : ((List.finRange n₂).drop (u.val * b)).take b =
          (List.finRange (min b (n₂ - u.val * b))).map
            fun off ↦ ⟨u.val * b + off.val, by omega⟩ := by
        refine List.ext_getElem (by simp) fun i h1' h2' ↦ ?_
        simp
      rw [hdt_eq, List.filterMap_map]
      have hcomp : ∀ l : List (Fin (min b (n₂ - u.val * b))),
          ((l.filterMap fun off ↦
            let c : Fin n₂ := ⟨u.val * b + off.val, by omega⟩
            if c ∈ occ then none
            else
              some (wvec2 (encodeNatWord w (freePrefixRank occ c))
                (encodeNatWord w c.val))).filterMap
              fun v ↦
                let r := (v.toList.getD 0 z).val
                if h : r / b < m then some ((⟨r / b, h⟩ : Fin m), v) else none) =
          l.filterMap fun off ↦
            let c : Fin n₂ := ⟨u.val * b + off.val, by omega⟩
            if c ∈ occ then none
            else
              let r := σA.symm c
              some ((⟨r.val / b, hdiv_m r⟩ : Fin m),
                wvec2 (encodeNatWord w r.val) (encodeNatWord w c.val)) := by
        intro l
        induction l with
        | nil => rfl
        | cons off t ih =>
          rw [List.filterMap_cons, List.filterMap_cons]
          by_cases hc : (⟨u.val * b + off.val, by omega⟩ : Fin n₂) ∈ occ
          · simp only [hc, ↓reduceIte]; exact ih
          · set c : Fin n₂ := ⟨u.val * b + off.val, by omega⟩
            have hA_none : A'.symm c = none := by
              simp only [occ, Finset.mem_filter, Finset.mem_univ, true_and,
                Option.isSome_iff_ne_none, ne_eq, not_not] at hc
              exact hc
            have hsym_val : (σA.symm c).val = freePrefixRank occ c := hσ_spec.2.2 c hA_none
            have hr_lt : freePrefixRank occ c < 2 ^ w :=
              lt_trans (hsym_val ▸ (σA.symm c).isLt) hn₂_w
            simp only [hc, ↓reduceIte, List.filterMap_cons, wvec2_getD_0,
              encodeNatWord_val hr_lt]
            have hdiv : freePrefixRank occ c / b < m := by rw [← hsym_val]; exact hdiv_m (σA.symm c)
            simp only [hdiv, ↓reduceDIte]
            refine congrArg₂ List.cons
              (Prod.ext (Fin.ext (by simp [hsym_val])) (by dsimp only []; rw [← hsym_val])) ih
      exact hcomp _
    have hfm : (List.finRange m).flatMap freeEmit =
        ((List.finRange m).flatMap fun u ↦ distArray b (fun c : Fin n₂ ↦
          if c ∈ occ then none
          else
            let r := σA.symm c
            some ((⟨r.val / b, hdiv_m r⟩ : Fin m),
              wvec2 (encodeNatWord w r.val) (encodeNatWord w c.val))) u).filterMap id := by
      rw [List.filterMap_flatMap]
      exact List.flatMap_congr fun u _ ↦ hu_eq u
    rw [hfm, distArray_flatMap_eq hb hn₂, List.ofFn_eq_map, List.filterMap_map]
    rfl
  have hoccEmit_flat : (List.finRange m).flatMap occEmit =
      (List.finRange kA).map fun i : Fin kA ↦
        let r : Fin n₂ := ⟨(n₂ - kA) + i.val, by omega⟩
        ((⟨r.val / b, hdiv_m r⟩ : Fin m),
          wvec2 (encodeNatWord w r.val) (encodeNatWord w (σA r).val)) := by
    have hu_eq : ∀ u : Fin m, occEmit u =
        distArray (2 * b) (fun i : Fin kA ↦
          let r : Fin n₂ := ⟨(n₂ - kA) + i.val, by omega⟩
          ((⟨r.val / b, hdiv_m r⟩ : Fin m),
            wvec2 (encodeNatWord w r.val) (encodeNatWord w (σA r).val))) u := by
      intro u
      dsimp only [occEmit]
      rw [distArray_zipIdx h2b_pos sortedA u, distArray_eq_filterMap]
      generalize List.finRange kA = l
      induction l with
      | nil => rfl
      | cons i t ih =>
        by_cases hd : i.val / (2 * b) = u.val
        · have hi_eq : u.val * (2 * b) + i.val % (2 * b) = i.val := by
            rw [← hd, mul_comm]; exact Nat.div_add_mod i.val (2 * b)
          let r : Fin n₂ := ⟨(n₂ - kA) + i.val, by omega⟩
          have hr_comm : (⟨i.val + (n₂ - kA), by omega⟩ : Fin n₂) = r :=
            Fin.ext (by dsimp only [r]; omega)
          have hσr : σA r = (nzA[i.val]).2 := by
            rw [← hr_comm]
            exact (hσ_spec.2.1 i (nzA[i.val]).2).mpr ((compactLeft_spec P_A).2.2 i)
          simp only [List.filterMap_cons, hd, ↓reduceIte, hi_eq, sortedA, wvec2_getD_1]
          have hdiv_r : ((n₂ - kA) + i.val) / b < m := hdiv_m r
          simp only [hdiv_r, ↓reduceDIte]
          rw [← hσr]
          exact congrArg _ ih
        · simp only [List.filterMap_cons, hd, ↓reduceIte]; exact ih
    have hfm : (List.finRange m).flatMap occEmit =
        (List.finRange m).flatMap fun u ↦ distArray (2 * b) (fun i : Fin kA ↦
          let r : Fin n₂ := ⟨(n₂ - kA) + i.val, by omega⟩
          ((⟨r.val / b, hdiv_m r⟩ : Fin m),
            wvec2 (encodeNatWord w r.val) (encodeNatWord w (σA r).val))) u :=
      List.flatMap_congr fun u _ ↦ hu_eq u
    rw [hfm, distArray_flatMap_eq h2b_pos hkA_le_m2b, List.ofFn_eq_map]
  let recv2 : Fin m → List (WVec w 2) := fun v ↦
    ((List.finRange m).flatMap fun u ↦
      (freeEmit u ++ occEmit u).filterMap fun p ↦ if p.1 = v then some p.2 else none)
  let freeHalf : Fin m → List (WVec w 2) := fun v ↦
    (List.finRange n₂).filterMap fun c : Fin n₂ ↦
      if c ∈ occ then none
      else if (σA.symm c).val / b = v.val then
        some (wvec2 (encodeNatWord w (σA.symm c).val) (encodeNatWord w c.val))
      else none
  let occHalf : Fin m → List (WVec w 2) := fun v ↦
    (List.finRange kA).filterMap fun i : Fin kA ↦
      let r : Fin n₂ := ⟨(n₂ - kA) + i.val, by omega⟩
      if r.val / b = v.val then
        some (wvec2 (encodeNatWord w r.val) (encodeNatWord w (σA r).val))
      else none
  have hrecv2_perm : ∀ v : Fin m, (recv2 v).Perm (freeHalf v ++ occHalf v) := fun v ↦ by
    have hsplit : ∀ l : List (Fin m),
        (l.flatMap fun u ↦ (freeEmit u ++ occEmit u).filterMap
          fun p ↦ if p.1 = v then some p.2 else none).Perm
        (((l.flatMap freeEmit).filterMap fun p ↦ if p.1 = v then some p.2 else none) ++
         ((l.flatMap occEmit).filterMap fun p ↦ if p.1 = v then some p.2 else none)) := fun l ↦ by
      induction l with
      | nil => simp
      | cons u t ih =>
        rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.filterMap_append,
          List.filterMap_append, List.filterMap_append]
        let A := (freeEmit u).filterMap fun p ↦ if p.1 = v then some p.2 else none
        let B' := (occEmit u).filterMap fun p ↦ if p.1 = v then some p.2 else none
        let C := (t.flatMap freeEmit).filterMap fun p ↦ if p.1 = v then some p.2 else none
        let D := (t.flatMap occEmit).filterMap fun p ↦ if p.1 = v then some p.2 else none
        refine (List.Perm.append_left (A ++ B') ih).trans ?_
        rw [List.append_assoc, List.append_assoc]
        refine List.Perm.append_left A ?_
        rw [← List.append_assoc, ← List.append_assoc]
        exact List.Perm.append_right D List.perm_append_comm
    have h1' := hsplit (List.finRange m)
    rw [hfreeEmit_flat, hoccEmit_flat] at h1'
    have hfree_eq : (((List.finRange n₂).filterMap fun c : Fin n₂ ↦
        if c ∈ occ then none
        else
          let r := σA.symm c
          some ((⟨r.val / b, hdiv_m r⟩ : Fin m),
            wvec2 (encodeNatWord w r.val) (encodeNatWord w c.val))).filterMap
          fun p ↦ if p.1 = v then some p.2 else none) = freeHalf v := by
      dsimp only [freeHalf]
      generalize List.finRange n₂ = l
      induction l with
      | nil => rfl
      | cons c t ih =>
        rw [List.filterMap_cons, List.filterMap_cons]
        by_cases hc : c ∈ occ
        · simp only [hc, ↓reduceIte]; exact ih
        · simp only [hc, ↓reduceIte, List.filterMap_cons]
          by_cases hd : (σA.symm c).val / b = v.val
          · have hfv : (⟨(σA.symm c).val / b, hdiv_m (σA.symm c)⟩ : Fin m) = v := Fin.ext hd
            rw [ite_eq_left_of_eq_true _ _ (eq_true hfv),
              ite_eq_left_of_eq_true _ _ (eq_true hd)]
            exact congrArg _ ih
          · have hfv : (⟨(σA.symm c).val / b, hdiv_m (σA.symm c)⟩ : Fin m) ≠ v :=
              fun h ↦ hd (congrArg Fin.val h)
            rw [ite_eq_right_of_eq_false _ _ (eq_false hfv),
              ite_eq_right_of_eq_false _ _ (eq_false hd)]
            exact ih
    have hocc_eq : (((List.finRange kA).map fun i : Fin kA ↦
        let r : Fin n₂ := ⟨(n₂ - kA) + i.val, by omega⟩
        ((⟨r.val / b, hdiv_m r⟩ : Fin m),
          wvec2 (encodeNatWord w r.val) (encodeNatWord w (σA r).val))).filterMap
          fun p ↦ if p.1 = v then some p.2 else none) = occHalf v := by
      rw [List.filterMap_map]
      refine List.filterMap_congr fun i _ ↦ ?_
      dsimp only [Function.comp_apply]
      by_cases hd : ((n₂ - kA) + i.val) / b = v.val <;> simp [Fin.ext_iff, hd]
    rw [hfree_eq, hocc_eq] at h1'
    exact h1'
  have hfreeHalf_len : ∀ v : Fin m, (freeHalf v).length ≤ b := fun v ↦ by
    dsimp only [freeHalf]
    have hkey_eq : ((List.finRange n₂).filterMap fun c : Fin n₂ ↦
        if c ∈ occ then none
        else if (σA.symm c).val / b = v.val then
          some (wvec2 (encodeNatWord w (σA.symm c).val) (encodeNatWord w c.val))
        else none).length =
      ((List.finRange n₂).filterMap fun c : Fin n₂ ↦
        if c ∈ occ then none
        else if (σA.symm c).val / b = v.val then
          some (⟨(σA.symm c).val % b, Nat.mod_lt _ hb⟩ : Fin b)
        else none).length := by
      generalize List.finRange n₂ = l
      induction l with
      | nil => rfl
      | cons c t ih =>
        simp only [List.filterMap_cons]
        by_cases hc : c ∈ occ
        · simp [hc, ih]
        · by_cases hd : (σA.symm c).val / b = v.val <;> simp [hc, hd, ih]
    rw [hkey_eq]
    have hle := filterMap_flatMap_length_le_card (List.finRange n₂)
      (fun c : Fin n₂ ↦
        if c ∈ occ then none
        else if (σA.symm c).val / b = v.val then
          some (⟨(σA.symm c).val % b, Nat.mod_lt _ hb⟩ : Fin b)
        else none)
      (fun c₁ _ c₂ _ hEq hsome ↦ by
        by_cases h1o : c₁ ∈ occ
        · simp [h1o] at hsome
        · by_cases hd1 : (σA.symm c₁).val / b = v.val
          · by_cases h2o : c₂ ∈ occ
            · simp [h1o, hd1, h2o] at hEq
            · by_cases hd2 : (σA.symm c₂).val / b = v.val
              · simp only [h1o, hd1, h2o, hd2, ↓reduceIte, Option.some.injEq, Fin.ext_iff] at hEq
                have hrEq : σA.symm c₁ = σA.symm c₂ := Fin.ext (by
                  rw [← Nat.div_add_mod (σA.symm c₁).val b, ← Nat.div_add_mod (σA.symm c₂).val b,
                    hd1, hd2, hEq])
                exact σA.symm.injective hrEq
              · simp [h1o, hd1, h2o, hd2] at hEq
          · simp [h1o, hd1] at hsome)
      (List.nodup_finRange n₂)
    simpa using hle
  have hoccHalf_len : ∀ v : Fin m, (occHalf v).length ≤ b := fun v ↦ by
    dsimp only [occHalf]
    have hkey_eq : ((List.finRange kA).filterMap fun i : Fin kA ↦
        let r : Fin n₂ := ⟨(n₂ - kA) + i.val, by omega⟩
        if r.val / b = v.val then
          some (wvec2 (encodeNatWord w r.val) (encodeNatWord w (σA r).val))
        else none).length =
      ((List.finRange kA).filterMap fun i : Fin kA ↦
        let r : Fin n₂ := ⟨(n₂ - kA) + i.val, by omega⟩
        if r.val / b = v.val then
          some (⟨r.val % b, Nat.mod_lt _ hb⟩ : Fin b)
        else none).length := by
      generalize List.finRange kA = l
      induction l with
      | nil => rfl
      | cons i t ih =>
        simp only [List.filterMap_cons]
        by_cases hd : ((n₂ - kA) + i.val) / b = v.val <;> simp [hd, ih]
    rw [hkey_eq]
    have hle := filterMap_flatMap_length_le_card (List.finRange kA)
      (fun i : Fin kA ↦
        let r : Fin n₂ := ⟨(n₂ - kA) + i.val, by omega⟩
        if r.val / b = v.val then some (⟨r.val % b, Nat.mod_lt _ hb⟩ : Fin b) else none)
      (fun i₁ _ i₂ _ hEq hsome ↦ by
        dsimp only [] at hEq hsome
        by_cases hd1 : ((n₂ - kA) + i₁.val) / b = v.val
        · by_cases hd2 : ((n₂ - kA) + i₂.val) / b = v.val
          · simp only [hd1, hd2, ↓reduceIte, Option.some.injEq, Fin.ext_iff] at hEq
            have hrEq : (n₂ - kA) + i₁.val = (n₂ - kA) + i₂.val := by
              rw [← Nat.div_add_mod ((n₂ - kA) + i₁.val) b,
                ← Nat.div_add_mod ((n₂ - kA) + i₂.val) b, hd1, hd2, hEq]
            exact Fin.ext (by omega)
          · simp [hd1, hd2] at hEq
        · simp [hd1] at hsome)
      (List.nodup_finRange kA)
    simpa using hle
  have hrecv2_len : ∀ v : Fin m, (recv2 v).length ≤ 2 * b := fun v ↦ by
    rw [(hrecv2_perm v).length_eq, List.length_append]
    have := hfreeHalf_len v; have := hoccHalf_len v; omega
  have hp2_run : p2.run st1 1 = fun v ↦ (recv2 v).flatMap WVec.toList := funext fun v ↦ by
    rw [routeWVecMap_run]
    congr 1
    dsimp only [recv2]
    refine List.flatMap_congr fun u _ ↦ ?_
    rw [hemit2_eq u]
  have hp2_sp : p2.RespectsSpace st1 1 S :=
    routeWVecMap_respectsSpace _ _ _
      (fun u ↦ by
        dsimp only [st1, S, subPermExtSpace]
        rw [packPair_length, length_flatMap_wvec2_list]
        have := hfreeVecs_len u; have := hinit_len u; omega)
      (fun u ↦ by
        rw [hemit2_eq u, List.length_append]
        have h1' : (freeEmit u).length ≤ b :=
          le_trans (List.length_filterMap_le ..) (hfreeVecs_len u)
        have h2' : (occEmit u).length ≤ 2 * b := by
          dsimp only [occEmit]
          exact le_trans (List.length_filterMap_le ..)
            (by rw [List.length_zipIdx]; exact distArray_length_le h2b_pos sortedA u)
        dsimp only [S, subPermExtSpace]; omega)
      (fun v ↦ by
        have hEq : ((List.finRange m).flatMap fun u ↦
            (emitP2 u (st1 u)).filterMap fun p ↦ if p.1 = v then some p.2 else none) = recv2 v := by
          dsimp only [recv2]
          refine List.flatMap_congr fun u _ ↦ ?_; rw [hemit2_eq u]
        rw [hEq]; have := hrecv2_len v; dsimp only [S, subPermExtSpace]; omega)
  have hp3_run : p3.run (fun v ↦ (recv2 v).flatMap WVec.toList) 1 =
      fun v ↦ distArray b (fun r : Fin n₂ ↦ encodeNatWord w (σA r).val) v := funext fun v ↦ by
    rw [MPCProtocol.run_localStep, decodeStream_wvec (by decide)]
    have hpbk := placeByKey_eq
      (b := min b (n₂ - v.val * b))
      (keyOf := fun x : WVec w 2 ↦ (x.toList.getD 0 z).val - v.val * b)
      (valOf := fun x : WVec w 2 ↦ x.toList.getD 1 z)
      (default := z) (L := recv2 v)
      (target := fun off ↦ encodeNatWord w (σA ⟨v.val * b + off.val, by omega⟩).val)
      (fun off ↦ by
        let r : Fin n₂ := ⟨v.val * b + off.val, by omega⟩
        have hdiv_r : r.val / b = v.val := by
          have : off.val < b := by omega
          have hcomm : ∀ x y : ℕ, (x * b + y) / b = (b * x + y) / b :=
            fun x y ↦ by rw [mul_comm x b]
          change (v.val * b + off.val) / b = v.val
          rw [hcomm v.val off.val, Nat.mul_add_div hb, Nat.div_eq_of_lt this]; omega
        refine ⟨wvec2 (encodeNatWord w r.val) (encodeNatWord w (σA r).val), ?_, ?_⟩
        · rw [(hrecv2_perm v).mem_iff, List.mem_append]
          by_cases hr : r.val < n₂ - kA
          · left
            dsimp only [freeHalf]; rw [List.mem_filterMap]
            refine ⟨σA r, List.mem_finRange _, ?_⟩
            have hnot : σA r ∉ occ := by
              intro hmem
              simp only [occ, Finset.mem_filter, Finset.mem_univ, true_and,
                Option.isSome_iff_exists] at hmem
              rcases hmem with ⟨i, hi⟩
              have hi_lt : i.val < kA := i.isLt
              have hAi : A' i = some (σA r) := A'.eq_some_iff.mp hi
              have hσi : σA ⟨i.val + (n₂ - kA), by omega⟩ = σA r := (hσ_spec.2.1 i (σA r)).mpr hAi
              have hrEq := congrArg Fin.val (σA.injective hσi)
              dsimp only [Fin.val_mk] at hrEq; omega
            simp only [hnot, ↓reduceIte, Equiv.symm_apply_apply, hdiv_r]
          · right
            dsimp only [occHalf]; rw [List.mem_filterMap]
            let i : Fin kA := ⟨r.val - (n₂ - kA), by omega⟩
            refine ⟨i, List.mem_finRange i, ?_⟩
            have hr_eq : (⟨(n₂ - kA) + i.val, by omega⟩ : Fin n₂) = r :=
              Fin.ext (by dsimp only [i]; omega)
            have hdiv' : ((n₂ - kA) + i.val) / b = v.val := by
              have hv := congrArg Fin.val hr_eq
              dsimp only [Fin.val_mk] at hv; rw [hv]; exact hdiv_r
            simp only [hr_eq, hdiv', ↓reduceIte]
            have hval : (n₂ - kA) + i.val = r.val := congrArg Fin.val hr_eq
            rw [hval]
        · rw [wvec2_getD_0, encodeNatWord_val (lt_trans r.isLt hn₂_w)]
          dsimp only [r]; omega)
      (fun x hx hlt ↦ by
        rw [(hrecv2_perm v).mem_iff, List.mem_append] at hx
        rcases hx with hx | hx
        · dsimp only [freeHalf] at hx; rw [List.mem_filterMap] at hx
          rcases hx with ⟨c, _, hc⟩
          by_cases hco : c ∈ occ
          · simp [hco] at hc
          · by_cases hdiv : (σA.symm c).val / b = v.val
            · simp only [hco, hdiv, ↓reduceIte, Option.some.injEq] at hc
              subst hc
              have h0 : ((wvec2 (encodeNatWord w (σA.symm c).val)
                  (encodeNatWord w c.val)).toList.getD 0 z).val = (σA.symm c).val := by
                rw [wvec2_getD_0, encodeNatWord_val (lt_trans (σA.symm c).isLt hn₂_w)]
              have hle : v.val * b ≤ (σA.symm c).val := by
                rw [← hdiv, mul_comm]; exact Nat.mul_div_le ..
              have hr_eq : (⟨v.val * b +
                  (((wvec2 (encodeNatWord w (σA.symm c).val)
                    (encodeNatWord w c.val)).toList.getD 0 z).val - v.val * b),
                  by omega⟩ : Fin n₂) = σA.symm c := Fin.ext (by dsimp only [Fin.val_mk]; omega)
              rw [wvec2_getD_1, hr_eq, Equiv.apply_symm_apply]
            · simp [hco, hdiv] at hc
        · dsimp only [occHalf] at hx; rw [List.mem_filterMap] at hx
          rcases hx with ⟨i, _, hi⟩
          let r : Fin n₂ := ⟨(n₂ - kA) + i.val, by omega⟩
          by_cases hdiv : ((n₂ - kA) + i.val) / b = v.val
          · simp only [hdiv, ↓reduceIte, Option.some.injEq] at hi
            subst hi
            have h0 : ((wvec2 (encodeNatWord w r.val)
                (encodeNatWord w (σA r).val)).toList.getD 0 z).val = r.val := by
              rw [wvec2_getD_0, encodeNatWord_val (lt_trans r.isLt hn₂_w)]
            have hle : v.val * b ≤ r.val := by
              change v.val * b ≤ (n₂ - kA) + i.val
              rw [← hdiv, mul_comm]; exact Nat.mul_div_le ..
            have hr_eq : (⟨v.val * b +
                (((wvec2 (encodeNatWord w r.val)
                  (encodeNatWord w (σA r).val)).toList.getD 0 z).val - v.val * b),
                by omega⟩ : Fin n₂) = r := Fin.ext (by dsimp only [Fin.val_mk]; omega)
            rw [wvec2_getD_1, hr_eq]
          · simp [hdiv] at hi)
    rw [hpbk]
    refine List.ext_getElem (by rw [List.length_map, List.length_finRange, distArray_length_min hb])
      fun i h1' h2' ↦ ?_
    simp only [List.getElem_map, List.getElem_finRange, distArray_eq_drop_take hb,
      List.getElem_take, List.getElem_drop, List.getElem_ofFn, Fin.val_cast]
  have hp3_sp : p3.RespectsSpace (fun v ↦ (recv2 v).flatMap WVec.toList) 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun v ↦ by
        rw [length_flatMap_wvec2_list]
        have := hrecv2_len v; dsimp only [S, subPermExtSpace]; omega)
      (fun v ↦ by
        have h' := congrFun hp3_run v; rw [MPCProtocol.run_localStep] at h'; rw [h']
        have := distArray_length_le hb (fun r : Fin n₂ ↦ encodeNatWord w (σA r).val) v
        dsimp only [S, subPermExtSpace]; omega)
  have hR : 2 * L + 12 = 1 + ((2 * L + 9) + (1 + 1)) := by omega
  refine ⟨fun u ↦ ?_, ?_⟩
  · rw [hR]; unfold buildLeftExtProto
    change (p0.seq 1 (p1.seq (2 * L + 9) (p2.seq 1 p3))).run init _ u = _
    rw [MPCProtocol.run_seq, hp0_run, MPCProtocol.run_seq, hp1_run, MPCProtocol.run_seq,
      hp2_run, hp3_run]
  · rw [hR]; unfold buildLeftExtProto
    change (p0.seq 1 (p1.seq (2 * L + 9) (p2.seq 1 p3))).RespectsSpace init _ S
    refine MPCProtocol.respectsSpace_seq hp0_sp ?_; rw [hp0_run]
    refine MPCProtocol.respectsSpace_seq hp1_sp ?_; rw [hp1_run]
    refine MPCProtocol.respectsSpace_seq hp2_sp ?_; rw [hp2_run]
    exact hp3_sp

end BuildLeftAndRightExt

end Papers.arxiv_2404_13486
