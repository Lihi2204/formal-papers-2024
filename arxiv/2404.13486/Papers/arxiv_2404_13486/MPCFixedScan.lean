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

public import Papers.arxiv_2404_13486.MPCFixedWidth

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fixed-Width `Fin (2 ^ w)` Prefix Scan, Segmented Fill, Replication, and Multi-Lookup

This module completes the fixed-width `Fin (2 ^ w)` MPC toolbox started in `MPCFixedWidth.lean`
with exclusive integer prefix sum (`fwPrefixScanExclNat`), segmented last-`some` fill
(`fwSegmentedFillWVec`), parallel replication (`fwReplicateWVec`), and hotspot-free multi-lookup
(`fwMultiLookupWVec`).

## Main definitions

- `fwPrefixScanExclNat`: fixed-width exclusive natural-number prefix sum on `Fin (2 ^ w)`.
- `optWVecEnc`, `optWVecDec`, `fwSegmentedFillWVec`: fixed-width segmented last-`some` fill on
  `Option (WVec w k)`.
- `fwReplicateWVec`: fixed-width parallel replication of `(WVec w k, count)` items.
- `fwMultiLookupWVec`: hotspot-free multi-lookup into a distributed `WVec w kVal` table via
  `fwSortWVec` + `fwSegmentedFillWVec`.

## Main results

- `fwPrefixScanExclNat_correct_and_space`
- `fwSegmentedFillWVec_correct_and_space`
- `fwReplicateWVec_correct_and_space`
- `fwMultiLookupWVec_correct_and_space`
-/

public section

namespace Papers.arxiv_2404_13486

section FixedWidthScan

/-- Local modular addition on `Fin (2 ^ w)`. -/
private def addWord (w : ℕ) (a b : Fin (2 ^ w)) : Fin (2 ^ w) :=
  ⟨(a.val + b.val) % 2 ^ w, Nat.mod_lt _ (Nat.two_pow_pos w)⟩

private lemma addWord_assoc (w : ℕ) (a b c : Fin (2 ^ w)) :
    addWord w (addWord w a b) c = addWord w a (addWord w b c) := by
  apply Fin.ext
  simp only [addWord, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

private lemma addWord_zero_left (w : ℕ) (a : Fin (2 ^ w)) :
    addWord w (encodeNatWord w 0) a = a := by
  apply Fin.ext
  change ((encodeNatWord w 0).val + a.val) % 2 ^ w = a.val
  rw [encodeNatWord_val (Nat.two_pow_pos w), zero_add, Nat.mod_eq_of_lt a.isLt]

private lemma addWord_zero_right (w : ℕ) (a : Fin (2 ^ w)) :
    addWord w a (encodeNatWord w 0) = a := by
  apply Fin.ext
  change (a.val + (encodeNatWord w 0).val) % 2 ^ w = a.val
  rw [encodeNatWord_val (Nat.two_pow_pos w), add_zero, Nat.mod_eq_of_lt a.isLt]

private def natScanEnc (w : ℕ) :
    (TreeMsg (Fin (2 ^ w)) ⊕ Fin (2 ^ w) × Fin (2 ^ w)) → List (Fin (2 ^ w))
  | Sum.inl (Sum.inl (lv, cid, v)) =>
      [encodeNatWord w 0, encodeNatWord w lv, encodeNatWord w cid, v]
  | Sum.inl (Sum.inr (lv, v)) =>
      [encodeNatWord w 1, encodeNatWord w lv, encodeNatWord w 0, v]
  | Sum.inr (a, b) => [encodeNatWord w 2, a, b, encodeNatWord w 0]

private def natScanDec (w : ℕ) :
    List (Fin (2 ^ w)) → Option (TreeMsg (Fin (2 ^ w)) ⊕ Fin (2 ^ w) × Fin (2 ^ w))
  | [t, a, b, c] =>
      if t.val = 0 then some (Sum.inl (Sum.inl (a.val, b.val, c)))
      else if t.val = 1 then some (Sum.inl (Sum.inr (a.val, c)))
      else if t.val = 2 then some (Sum.inr (a, b))
      else none
  | _ => none

private lemma natScanEnc_length (w : ℕ)
    (x : TreeMsg (Fin (2 ^ w)) ⊕ Fin (2 ^ w) × Fin (2 ^ w)) : (natScanEnc w x).length = 4 := by
  cases x with
  | inl t => cases t <;> rfl
  | inr _ => rfl

private lemma natScanDec_natScanEnc {w B L : ℕ} (h2 : 2 < 2 ^ w) (hL : L < 2 ^ w)
    (hB : B < 2 ^ w) (x : TreeMsg (Fin (2 ^ w)) ⊕ Fin (2 ^ w) × Fin (2 ^ w))
    (hx : Sum.elim (TreeMsgGood B L) (fun _ ↦ True) x) :
    natScanDec w (natScanEnc w x) = some x := by
  cases x with
  | inl t =>
    cases t with
    | inl p =>
      rcases p with ⟨lv, cid, v⟩
      rcases (treeMsgGood_inl B L lv cid v).mp hx with ⟨hl, hcid⟩
      simp only [natScanEnc, natScanDec, encodeNatWord_val (by omega : 0 < 2 ^ w), ↓reduceIte,
        encodeNatWord_val (lt_of_le_of_lt hl hL), encodeNatWord_val (lt_trans hcid hB)]
    | inr p =>
      rcases p with ⟨lv, v⟩
      have hl : lv ≤ L := (treeMsgGood_inr B L lv v).mp hx
      simp only [natScanEnc, natScanDec, encodeNatWord_val (by omega : 1 < 2 ^ w),
        show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, encodeNatWord_val (lt_of_le_of_lt hl hL)]
  | inr p =>
    simp only [natScanEnc, natScanDec, encodeNatWord_val h2,
      show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]

/-- Fixed-width exclusive natural-number prefix sum over `Fin (2 ^ w)`.
Input on machine `u`: `(xs u).map (encodeNatWord w)`.
Output: pairs `[encodeNatWord w x, encodeNatWord w off]` for each `(x, off)` in `scanListExcl`. -/
def fwPrefixScanExclNat (m B L w : ℕ) : MPCProtocol m (Fin (2 ^ w)) :=
  let zeroW : Fin (2 ^ w) := encodeNatWord w 0
  let pre : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    mem.flatMap fun x ↦ natScanEnc w (Sum.inr (x, zeroW))
  let core : MPCProtocol m (Fin (2 ^ w)) :=
    (mpcPrefixScanExclProto m B L (addWord w) zeroW).compileFixed 4 (by omega)
      (natScanEnc w) (natScanDec w)
  let post : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    (decodeStream 4 (by omega) (natScanDec w) mem).flatMap fun msg ↦
      match msg with | Sum.inr (x, off) => [x, off] | Sum.inl _ => []
  pre.seq 1 (core.seq (2 * L + 2) post)

private lemma addWord_encodeNatWord {w a b : ℕ} (hab : a + b < 2 ^ w) :
    addWord w (encodeNatWord w a) (encodeNatWord w b) = encodeNatWord w (a + b) := by
  apply Fin.ext
  change ((encodeNatWord w a).val + (encodeNatWord w b).val) % 2 ^ w =
    (encodeNatWord w (a + b)).val
  rw [encodeNatWord_val (by omega), encodeNatWord_val (by omega), encodeNatWord_val hab,
    Nat.mod_eq_of_lt hab]

private lemma addWord_foldl_eq {w acc : ℕ} {l : List ℕ} (h : acc + l.sum < 2 ^ w) :
    (l.map (encodeNatWord w)).foldl (addWord w) (encodeNatWord w acc) =
      encodeNatWord w (acc + l.sum) := by
  induction l generalizing acc with
  | nil => simp
  | cons x t ih =>
    simp only [List.map_cons, List.foldl_cons, List.sum_cons] at h ⊢
    rw [addWord_encodeNatWord (by omega), ih (by omega), Nat.add_assoc]

private lemma scanListExcl_addWord_eq {w acc : ℕ} {l : List ℕ} (h : acc + l.sum < 2 ^ w) :
    scanListExcl (addWord w) (encodeNatWord w acc) (l.map (encodeNatWord w)) =
      (scanListExcl (· + ·) acc l).map fun p ↦ (encodeNatWord w p.1, encodeNatWord w p.2) := by
  induction l generalizing acc with
  | nil => simp [scanListExcl_nil]
  | cons x t ih =>
    simp only [List.sum_cons] at h
    rw [List.map_cons, scanListExcl_cons, scanListExcl_cons, List.map_cons,
      addWord_encodeNatWord (by omega)]
    exact congrArg _ (ih (by omega))

private lemma foldl_add_eq_sum (acc : ℕ) (l : List ℕ) : l.foldl (· + ·) acc = acc + l.sum := by
  induction l generalizing acc with
  | nil => simp
  | cons x t ih => simp only [List.foldl_cons, List.sum_cons, ih]; omega

/-- Correctness and space bound for `fwPrefixScanExclNat`. -/
theorem fwPrefixScanExclNat_correct_and_space {m B L b w : ℕ}
    (hB : 0 < B) (hL : 1 ≤ L) (hmL : m ≤ B ^ L)
    (h2 : 2 < 2 ^ w) (hL_w : L < 2 ^ w) (hB_w : B < 2 ^ w)
    (xs : Fin m → List ℕ) (hxs : ∀ u, (xs u).length ≤ b)
    (hsum : ((List.finRange m).flatMap xs).sum < 2 ^ w) :
    let init : Fin m → List (Fin (2 ^ w)) := fun u ↦ (xs u).map (encodeNatWord w)
    (∀ u : Fin m,
      (fwPrefixScanExclNat m B L w).run init (2 * L + 4) u =
        (scanListExcl (· + ·) (rangeProd (· + ·) 0 (fun v ↦ (xs v).sum) 0 u.val) (xs u)).flatMap
          fun p ↦ [encodeNatWord w p.1, encodeNatWord w p.2]) ∧
    (fwPrefixScanExclNat m B L w).RespectsSpace init (2 * L + 4) (4 * ((L + 1) * B + 1 + b)) := by
  intro init
  let zeroW : Fin (2 ^ w) := encodeNatWord w 0
  let xsW : Fin m → List (Fin (2 ^ w)) := fun u ↦ (xs u).map (encodeNatWord w)
  let initMsg : Fin m → List (TreeMsg (Fin (2 ^ w)) ⊕ Fin (2 ^ w) × Fin (2 ^ w)) :=
    fun u ↦ (xsW u).map fun x ↦ Sum.inr (x, zeroW)
  have hlen4 : ∀ l : List (TreeMsg (Fin (2 ^ w)) ⊕ Fin (2 ^ w) × Fin (2 ^ w)),
      (l.flatMap (natScanEnc w)).length = 4 * l.length := fun l ↦ by
    induction l with | nil => simp | cons x t ih => simp [natScanEnc_length, ih]; omega
  let pre : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    mem.flatMap fun x ↦ natScanEnc w (Sum.inr (x, zeroW))
  let core : MPCProtocol m (Fin (2 ^ w)) :=
    (mpcPrefixScanExclProto m B L (addWord w) zeroW).compileFixed 4 (by omega)
      (natScanEnc w) (natScanDec w)
  let post : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    (decodeStream 4 (by omega) (natScanDec w) mem).flatMap fun msg ↦
      match msg with | Sum.inr (x, off) => [x, off] | Sum.inl _ => []
  have hpre_run : pre.run init 1 = fun u ↦ (initMsg u).flatMap (natScanEnc w) := by
    funext u; rw [MPCProtocol.run_localStep]; simp only [init, initMsg, xsW, List.flatMap_map]
  have hpre_sp : pre.RespectsSpace init 1 (4 * ((L + 1) * B + 1 + b)) :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by dsimp only [init]; rw [List.length_map]; have := hxs u; omega)
      (fun u ↦ by
        dsimp only [init]
        rw [← List.flatMap_map (f := fun x ↦ Sum.inr (x, zeroW)), hlen4, List.length_map,
          List.length_map]
        have := hxs u; omega)
  have hpg := mpcPrefixScanExclProto_preservesGood (L := L) (addWord w) zeroW hB xsW
  have hsp := mpcPrefixScanExclProto_respectsSpace (addWord w) zeroW
    (addWord_assoc w) (addWord_zero_left w) (addWord_zero_right w) hB hmL xsW
    (fun u ↦ by dsimp only [xsW]; rw [List.length_map]; exact hxs u)
  have hdec := fun x hx ↦ natScanDec_natScanEnc h2 hL_w hB_w x hx
  have hcore_run : core.run (fun u ↦ (initMsg u).flatMap (natScanEnc w)) (2 * L + 2) =
      fun u ↦ ((mpcPrefixScanExclProto m B L (addWord w) zeroW).run initMsg (2 * L + 2) u).flatMap
        (natScanEnc w) :=
    MPCProtocol.compileFixed_run_of_good 4 (by omega)
      (Sum.elim (TreeMsgGood B L) fun _ ↦ True) (natScanEnc w) (natScanDec w)
      (natScanEnc_length w) hdec (mpcPrefixScanExclProto m B L (addWord w) zeroW) initMsg
      (2 * L + 2) ((MPCProtocol.preservesGood_iff ..).mp hpg).1
      ((MPCProtocol.preservesGood_iff ..).mp hpg).2 (2 * L + 2) le_rfl
  have hcore_sp : core.RespectsSpace (fun u ↦ (initMsg u).flatMap (natScanEnc w))
      (2 * L + 2) (4 * ((L + 1) * B + 1 + b)) :=
    MPCProtocol.compileFixed_respectsSpace_of_good 4 (by omega)
      (Sum.elim (TreeMsgGood B L) fun _ ↦ True) (natScanEnc w) (natScanDec w)
      (natScanEnc_length w) hdec hsp
      ((MPCProtocol.preservesGood_iff ..).mp hpg).1 ((MPCProtocol.preservesGood_iff ..).mp hpg).2
  have hcore_sp' := (MPCProtocol.respectsSpace_iff ..).mp hcore_sp
  have htake_sum_le : ∀ k ≤ m,
      (((List.finRange m).take k).flatMap xs).sum ≤ ((List.finRange m).flatMap xs).sum := by
    intro k _
    calc (((List.finRange m).take k).flatMap xs).sum
        ≤ (((List.finRange m).take k).flatMap xs).sum +
            (((List.finRange m).drop k).flatMap xs).sum := Nat.le_add_right _ _
      _ = ((List.finRange m).flatMap xs).sum := by
            rw [← List.sum_append, ← List.flatMap_append, List.take_append_drop]
  have hrange_nat : ∀ k ≤ m,
      rangeProd (· + ·) 0 (fun v ↦ (xs v).sum) 0 k =
        (((List.finRange m).take k).flatMap xs).sum := by
    intro k hk
    have hfun : (fun v ↦ (xs v).sum) = fun v ↦ (xs v).foldl (· + ·) 0 := by
      funext v; rw [foldl_add_eq_sum, Nat.zero_add]
    rw [hfun, rangeProd_eq_foldl_take (· + ·) 0 Nat.add_assoc Nat.zero_add Nat.add_zero xs k hk,
      foldl_add_eq_sum, Nat.zero_add]
  have hrange_eq : ∀ k ≤ m,
      rangeProd (addWord w) zeroW (fun v ↦ (xsW v).foldl (addWord w) zeroW) 0 k =
        encodeNatWord w (rangeProd (· + ·) 0 (fun v ↦ (xs v).sum) 0 k) := by
    intro k hk
    rw [rangeProd_eq_foldl_take (addWord w) zeroW (addWord_assoc w) (addWord_zero_left w)
      (addWord_zero_right w) xsW k hk, hrange_nat k hk]
    have hmap : ((List.finRange m).take k).flatMap xsW =
        (((List.finRange m).take k).flatMap xs).map (encodeNatWord w) := by
      dsimp only [xsW]; rw [List.map_flatMap]
    rw [hmap]
    have hlt : 0 + (((List.finRange m).take k).flatMap xs).sum < 2 ^ w := by
      rw [Nat.zero_add]; exact lt_of_le_of_lt (htake_sum_le k hk) hsum
    simpa [zeroW] using addWord_foldl_eq (w := w) hlt
  have hRsplit : 2 * L + 4 = 1 + ((2 * L + 2) + 1) := by omega
  refine ⟨fun u ↦ ?_, ?_⟩
  · rw [hRsplit]; unfold fwPrefixScanExclNat
    change (pre.seq 1 (core.seq (2 * L + 2) post)).run init _ u = _
    rw [MPCProtocol.run_seq, hpre_run, MPCProtocol.run_seq, hcore_run, MPCProtocol.run_localStep]
    rw [decodeStream_flatMap_enc_of_good 4 (by omega)
      (Sum.elim (TreeMsgGood B L) fun _ ↦ True) (natScanEnc w) (natScanDec w)
      (natScanEnc_length w) hdec _
      (fun x hx ↦ MPCProtocol.preservesGood_run_mem hpg le_rfl u hx)]
    rw [mpcPrefixScanExclProto_correct (addWord w) zeroW (addWord_assoc w) (addWord_zero_left w)
      (addWord_zero_right w) hB hL hmL xsW u, hrange_eq u.val (le_of_lt u.isLt)]
    have hsum_u : rangeProd (· + ·) 0 (fun v ↦ (xs v).sum) 0 u.val + (xs u).sum < 2 ^ w := by
      rw [hrange_nat u.val (le_of_lt u.isLt)]
      have htake1 : (List.finRange m).take (u.val + 1) = (List.finRange m).take u.val ++ [u] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp)]; simp
      have hle := htake_sum_le (u.val + 1) u.isLt
      rw [htake1, List.flatMap_append, List.flatMap_singleton, List.sum_append] at hle
      exact lt_of_le_of_lt hle hsum
    have hsc := scanListExcl_addWord_eq (w := w) hsum_u
    change ((scanListExcl (addWord w) _ (xsW u)).map Sum.inr).flatMap _ = _
    rw [hsc, List.map_map, List.flatMap_map]
    rfl
  · rw [hRsplit]; unfold fwPrefixScanExclNat
    change (pre.seq 1 (core.seq (2 * L + 2) post)).RespectsSpace init _ _
    refine MPCProtocol.respectsSpace_seq hpre_sp ?_; rw [hpre_run]
    refine MPCProtocol.respectsSpace_seq hcore_sp ?_; rw [hcore_run]
    refine MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        have := hcore_sp'.2.2 (2 * L + 2) le_rfl u
        rwa [hcore_run] at this)
      (fun u ↦ by
        rw [decodeStream_flatMap_enc_of_good 4 (by omega)
          (Sum.elim (TreeMsgGood B L) fun _ ↦ True) (natScanEnc w) (natScanDec w)
          (natScanEnc_length w) hdec _
          (fun x hx ↦ MPCProtocol.preservesGood_run_mem hpg le_rfl u hx)]
        rw [mpcPrefixScanExclProto_correct (addWord w) zeroW (addWord_assoc w)
          (addWord_zero_left w) (addWord_zero_right w) hB hL hmL xsW u, List.flatMap_map]
        have hlen2 : ∀ l : List (Fin (2 ^ w) × Fin (2 ^ w)),
            (l.flatMap fun p ↦ [p.1, p.2]).length = 2 * l.length := fun l ↦ by
          induction l with | nil => simp | cons x t ih => simp [ih]; omega
        change (((scanListExcl (addWord w) _ (xsW u)).flatMap fun p ↦ [p.1, p.2]).length) ≤ _
        rw [hlen2, scanListExcl_length]
        dsimp only [xsW]; rw [List.length_map]; have := hxs u; omega)

/-- Encode `Option (WVec w k)` into `k + 1` words (`0 :: zeros` for `none`, `1 :: v.toList` for
`some v`). -/
def optWVecEnc (w k : ℕ) : Option (WVec w k) → List (Fin (2 ^ w))
  | none => encodeNatWord w 0 :: (WVec.zero w k).toList
  | some v => encodeNatWord w 1 :: v.toList

/-- Decode `k + 1` words into `Option (Option (WVec w k))`. -/
def optWVecDec (w k : ℕ) : List (Fin (2 ^ w)) → Option (Option (WVec w k))
  | t :: rest =>
      if t.val = 0 then if rest.length = k then some none else none
      else if t.val = 1 then (WVec.ofList? k rest).map some
      else none
  | _ => none

/-- Length of `optWVecEnc w k o` equals `k + 1`. -/
theorem optWVecEnc_length (w k : ℕ) (o : Option (WVec w k)) :
    (optWVecEnc w k o).length = k + 1 := by
  cases o with
  | none => simp [optWVecEnc, (WVec.zero w k).hlen]
  | some v => simp [optWVecEnc, v.hlen]

/-- Decoding `optWVecEnc` recovers the original `Option (WVec w k)`. -/
theorem optWVecDec_optWVecEnc {w k : ℕ} (h1 : 1 < 2 ^ w) (o : Option (WVec w k)) :
    optWVecDec w k (optWVecEnc w k o) = some o := by
  cases o with
  | none =>
    simp [optWVecEnc, optWVecDec, encodeNatWord_val (by omega : 0 < 2 ^ w), (WVec.zero w k).hlen]
  | some v =>
    simp [optWVecEnc, optWVecDec, encodeNatWord_val h1, WVec.ofList?_toList]

private def fillScanEnc (w k : ℕ) :
    (TreeMsg (Option (WVec w k)) ⊕ Option (WVec w k) × Option (WVec w k)) → List (Fin (2 ^ w))
  | Sum.inl (Sum.inl (lv, cid, o)) =>
      encodeNatWord w 0 :: encodeNatWord w lv :: encodeNatWord w cid ::
        (optWVecEnc w k o ++ optWVecEnc w k none)
  | Sum.inl (Sum.inr (lv, o)) =>
      encodeNatWord w 1 :: encodeNatWord w lv :: encodeNatWord w 0 ::
        (optWVecEnc w k o ++ optWVecEnc w k none)
  | Sum.inr (o₁, o₂) =>
      encodeNatWord w 2 :: encodeNatWord w 0 :: encodeNatWord w 0 ::
        (optWVecEnc w k o₁ ++ optWVecEnc w k o₂)

private def fillScanDec (w k : ℕ) :
    List (Fin (2 ^ w)) →
      Option (TreeMsg (Option (WVec w k)) ⊕ Option (WVec w k) × Option (WVec w k))
  | t :: a :: b :: rest =>
      let l₁ := rest.take (k + 1)
      let l₂ := rest.drop (k + 1)
      if t.val = 0 then
        if l₂.length = k + 1 then
          (optWVecDec w k l₁).map fun o ↦ Sum.inl (Sum.inl (a.val, b.val, o))
        else none
      else if t.val = 1 then
        if l₂.length = k + 1 then
          (optWVecDec w k l₁).map fun o ↦ Sum.inl (Sum.inr (a.val, o))
        else none
      else if t.val = 2 then
        (optWVecDec w k l₁).bind fun o₁ ↦ (optWVecDec w k l₂).map fun o₂ ↦ Sum.inr (o₁, o₂)
      else none
  | _ => none

private lemma fillScanEnc_length (w k : ℕ)
    (x : TreeMsg (Option (WVec w k)) ⊕ Option (WVec w k) × Option (WVec w k)) :
    (fillScanEnc w k x).length = 2 * k + 5 := by
  cases x with
  | inl t => cases t <;> (simp [fillScanEnc, optWVecEnc_length]; omega)
  | inr p => simp [fillScanEnc, optWVecEnc_length]; omega

private lemma fillScanDec_fillScanEnc {w k B L : ℕ} (h2 : 2 < 2 ^ w) (hL : L < 2 ^ w)
    (hB : B < 2 ^ w)
    (x : TreeMsg (Option (WVec w k)) ⊕ Option (WVec w k) × Option (WVec w k))
    (hx : Sum.elim (TreeMsgGood B L) (fun _ ↦ True) x) :
    fillScanDec w k (fillScanEnc w k x) = some x := by
  have h1 : 1 < 2 ^ w := by omega
  rcases x with (⟨lv, cid, o⟩ | ⟨lv, o⟩) | ⟨o₁, o₂⟩
  · rcases (treeMsgGood_inl B L lv cid o).mp hx with ⟨hl, hcid⟩
    simp [fillScanEnc, fillScanDec, encodeNatWord_val (by omega : 0 < 2 ^ w),
      encodeNatWord_val (lt_of_le_of_lt hl hL), encodeNatWord_val (lt_trans hcid hB),
      List.take_left' (optWVecEnc_length w k o), List.drop_left' (optWVecEnc_length w k o),
      optWVecEnc_length, optWVecDec_optWVecEnc h1]
  · have hl : lv ≤ L := (treeMsgGood_inr B L lv o).mp hx
    simp [fillScanEnc, fillScanDec, encodeNatWord_val h1,
      encodeNatWord_val (lt_of_le_of_lt hl hL), List.take_left' (optWVecEnc_length w k o),
      List.drop_left' (optWVecEnc_length w k o), optWVecEnc_length, optWVecDec_optWVecEnc h1]
  · simp [fillScanEnc, fillScanDec, encodeNatWord_val h2,
      List.take_left' (optWVecEnc_length w k o₁), List.drop_left' (optWVecEnc_length w k o₁),
      optWVecDec_optWVecEnc h1]

/-- Fixed-width segmented fill (`lastSomeOp`) on `Option (WVec w k)` streams over `Fin (2 ^ w)`. -/
def fwSegmentedFillWVec (k m B L w : ℕ) : MPCProtocol m (Fin (2 ^ w)) :=
  let pre : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    (decodeStream (k + 1) (Nat.succ_pos k) (optWVecDec w k) mem).flatMap fun o ↦
      fillScanEnc w k (Sum.inr (o, none))
  let core : MPCProtocol m (Fin (2 ^ w)) :=
    (mpcPrefixScanInclProto m B L (lastSomeOp (X := WVec w k)) none).compileFixed
      (2 * k + 5) (by omega) (fillScanEnc w k) (fillScanDec w k)
  let post : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    (decodeStream (2 * k + 5) (by omega) (fillScanDec w k) mem).flatMap fun msg ↦
      match msg with | Sum.inr (_, pref) => optWVecEnc w k pref | Sum.inl _ => []
  pre.seq 1 (core.seq (2 * L + 2) post)

/-- Correctness and space bound for `fwSegmentedFillWVec`. -/
theorem fwSegmentedFillWVec_correct_and_space {k m B L b w : ℕ}
    (hB : 0 < B) (hL : 1 ≤ L) (hmL : m ≤ B ^ L)
    (h2 : 2 < 2 ^ w) (hL_w : L < 2 ^ w) (hB_w : B < 2 ^ w)
    (xs : Fin m → List (Option (WVec w k))) (hxs : ∀ u, (xs u).length ≤ b) :
    let init : Fin m → List (Fin (2 ^ w)) := fun u ↦ (xs u).flatMap (optWVecEnc w k)
    (∀ u : Fin m,
      (fwSegmentedFillWVec k m B L w).run init (2 * L + 4) u =
        (scanListIncl lastSomeOp
          (rangeProd lastSomeOp none (fun v ↦ (xs v).foldl lastSomeOp none) 0 u.val)
          (xs u)).flatMap fun p ↦ optWVecEnc w k p.2) ∧
    (fwSegmentedFillWVec k m B L w).RespectsSpace init (2 * L + 4)
      ((2 * k + 5) * ((L + 1) * B + 1 + b)) := by
  intro init
  have h1 : 1 < 2 ^ w := by omega
  let initMsg : Fin m →
      List (TreeMsg (Option (WVec w k)) ⊕ Option (WVec w k) × Option (WVec w k)) :=
    fun u ↦ (xs u).map fun o ↦ Sum.inr (o, none)
  have hlen_in : ∀ l : List (Option (WVec w k)),
      (l.flatMap (optWVecEnc w k)).length = (k + 1) * l.length := fun l ↦ by
    induction l with | nil => simp | cons o t ih => simp [optWVecEnc_length, ih]; ring
  have hlen_enc : ∀ l : List (TreeMsg (Option (WVec w k)) ⊕ Option (WVec w k) × Option (WVec w k)),
      (l.flatMap (fillScanEnc w k)).length = (2 * k + 5) * l.length := fun l ↦ by
    induction l with | nil => simp | cons x t ih => simp [fillScanEnc_length, ih]; ring
  have hdec_in : ∀ l : List (Option (WVec w k)),
      decodeStream (k + 1) (Nat.succ_pos k) (optWVecDec w k) (l.flatMap (optWVecEnc w k)) = l :=
    fun l ↦ decodeStream_flatMap_enc_of_good (k + 1) (Nat.succ_pos k) (fun _ ↦ True)
      (optWVecEnc w k) (optWVecDec w k) (optWVecEnc_length w k)
      (fun o _ ↦ optWVecDec_optWVecEnc h1 o) l (fun _ _ ↦ trivial)
  let pre : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    (decodeStream (k + 1) (Nat.succ_pos k) (optWVecDec w k) mem).flatMap fun o ↦
      fillScanEnc w k (Sum.inr (o, none))
  let core : MPCProtocol m (Fin (2 ^ w)) :=
    (mpcPrefixScanInclProto m B L (lastSomeOp (X := WVec w k)) none).compileFixed
      (2 * k + 5) (by omega) (fillScanEnc w k) (fillScanDec w k)
  let post : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    (decodeStream (2 * k + 5) (by omega) (fillScanDec w k) mem).flatMap fun msg ↦
      match msg with | Sum.inr (_, pref) => optWVecEnc w k pref | Sum.inl _ => []
  have hpre_run : pre.run init 1 = fun u ↦ (initMsg u).flatMap (fillScanEnc w k) := by
    funext u; rw [MPCProtocol.run_localStep]; dsimp only [init, initMsg]
    rw [hdec_in, List.flatMap_map]
  have hpre_sp : pre.RespectsSpace init 1 ((2 * k + 5) * ((L + 1) * B + 1 + b)) :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [init]; rw [hlen_in]
        exact le_trans (Nat.mul_le_mul_left (k + 1) (hxs u))
          (Nat.mul_le_mul (by omega) (by omega)))
      (fun u ↦ by
        dsimp only [init]; rw [hdec_in, ← List.flatMap_map (f := fun o ↦ Sum.inr (o, none)),
          hlen_enc, List.length_map]
        exact Nat.mul_le_mul_left (2 * k + 5) (le_trans (hxs u) (by omega)))
  have hpg := mpcPrefixScanInclProto_preservesGood (L := L) (lastSomeOp (X := WVec w k)) none hB xs
  have hsp := mpcSegmentedFill_respectsSpace hB hmL xs hxs
  have hdec : ∀ x, Sum.elim (TreeMsgGood B L) (fun _ ↦ True) x →
      fillScanDec w k (fillScanEnc w k x) = some x :=
    fun x hx ↦ fillScanDec_fillScanEnc h2 hL_w hB_w x hx
  have hcore_run : core.run (fun u ↦ (initMsg u).flatMap (fillScanEnc w k)) (2 * L + 2) =
      fun u ↦ ((mpcPrefixScanInclProto m B L (lastSomeOp (X := WVec w k)) none).run
        initMsg (2 * L + 2) u).flatMap (fillScanEnc w k) :=
    MPCProtocol.compileFixed_run_of_good (2 * k + 5) (by omega)
      (Sum.elim (TreeMsgGood B L) fun _ ↦ True) (fillScanEnc w k) (fillScanDec w k)
      (fillScanEnc_length w k) hdec
      (mpcPrefixScanInclProto m B L (lastSomeOp (X := WVec w k)) none) initMsg (2 * L + 2)
      ((MPCProtocol.preservesGood_iff ..).mp hpg).1 ((MPCProtocol.preservesGood_iff ..).mp hpg).2
      (2 * L + 2) le_rfl
  have hcore_sp : core.RespectsSpace (fun u ↦ (initMsg u).flatMap (fillScanEnc w k))
      (2 * L + 2) ((2 * k + 5) * ((L + 1) * B + 1 + b)) :=
    MPCProtocol.compileFixed_respectsSpace_of_good (2 * k + 5) (by omega)
      (Sum.elim (TreeMsgGood B L) fun _ ↦ True) (fillScanEnc w k) (fillScanDec w k)
      (fillScanEnc_length w k) hdec hsp
      ((MPCProtocol.preservesGood_iff ..).mp hpg).1 ((MPCProtocol.preservesGood_iff ..).mp hpg).2
  have hcore_sp' := (MPCProtocol.respectsSpace_iff ..).mp hcore_sp
  have hRsplit : 2 * L + 4 = 1 + ((2 * L + 2) + 1) := by omega
  refine ⟨fun u ↦ ?_, ?_⟩
  · rw [hRsplit]; unfold fwSegmentedFillWVec
    change (pre.seq 1 (core.seq (2 * L + 2) post)).run init _ u = _
    rw [MPCProtocol.run_seq, hpre_run, MPCProtocol.run_seq, hcore_run, MPCProtocol.run_localStep]
    rw [decodeStream_flatMap_enc_of_good (2 * k + 5) (by omega)
      (Sum.elim (TreeMsgGood B L) fun _ ↦ True) (fillScanEnc w k) (fillScanDec w k)
      (fillScanEnc_length w k) hdec _
      (fun x hx ↦ MPCProtocol.preservesGood_run_mem hpg le_rfl u hx)]
    rw [mpcSegmentedFill_correct hB hL hmL xs u, List.flatMap_map]
  · rw [hRsplit]; unfold fwSegmentedFillWVec
    change (pre.seq 1 (core.seq (2 * L + 2) post)).RespectsSpace init _ _
    refine MPCProtocol.respectsSpace_seq hpre_sp ?_; rw [hpre_run]
    refine MPCProtocol.respectsSpace_seq hcore_sp ?_; rw [hcore_run]
    refine MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        have := hcore_sp'.2.2 (2 * L + 2) le_rfl u
        rwa [hcore_run] at this)
      (fun u ↦ by
        rw [decodeStream_flatMap_enc_of_good (2 * k + 5) (by omega)
          (Sum.elim (TreeMsgGood B L) fun _ ↦ True) (fillScanEnc w k) (fillScanDec w k)
          (fillScanEnc_length w k) hdec _
          (fun x hx ↦ MPCProtocol.preservesGood_run_mem hpg le_rfl u hx)]
        rw [mpcSegmentedFill_correct hB hL hmL xs u, List.flatMap_map]
        have hlen_out : ∀ l : List (Option (WVec w k) × Option (WVec w k)),
            (l.flatMap fun p ↦ optWVecEnc w k p.2).length = (k + 1) * l.length := fun l ↦ by
          induction l with | nil => simp | cons p t ih => simp [optWVecEnc_length, ih]; ring
        rw [hlen_out, scanListIncl_length]
        exact le_trans (Nat.mul_le_mul_left (k + 1) (hxs u))
          (Nat.mul_le_mul (by omega) (by omega)))

end FixedWidthScan

section FixedWidthReplicate

private def opt2WVecEnc (w k : ℕ) : Option (Option (WVec w k)) → List (Fin (2 ^ w))
  | none => encodeNatWord w 0 :: (WVec.zero w k).toList
  | some none => encodeNatWord w 1 :: (WVec.zero w k).toList
  | some (some v) => encodeNatWord w 2 :: v.toList

private def opt2WVecDec (w k : ℕ) : List (Fin (2 ^ w)) → Option (Option (Option (WVec w k)))
  | t :: rest =>
      if t.val = 0 then if rest.length = k then some none else none
      else if t.val = 1 then if rest.length = k then some (some none) else none
      else if t.val = 2 then (WVec.ofList? k rest).map fun v ↦ some (some v)
      else none
  | _ => none

private lemma opt2WVecEnc_length (w k : ℕ) (o : Option (Option (WVec w k))) :
    (opt2WVecEnc w k o).length = k + 1 := by
  cases o with
  | none => simp [opt2WVecEnc, (WVec.zero w k).hlen]
  | some o' => cases o' with
    | none => simp [opt2WVecEnc, (WVec.zero w k).hlen]
    | some v => simp [opt2WVecEnc, v.hlen]

private lemma opt2WVecDec_opt2WVecEnc {w k : ℕ} (h2 : 2 < 2 ^ w)
    (o : Option (Option (WVec w k))) :
    opt2WVecDec w k (opt2WVecEnc w k o) = some o := by
  cases o with
  | none =>
    simp [opt2WVecEnc, opt2WVecDec, encodeNatWord_val (by omega : 0 < 2 ^ w), (WVec.zero w k).hlen]
  | some o' => cases o' with
    | none =>
      simp [opt2WVecEnc, opt2WVecDec, encodeNatWord_val (by omega : 1 < 2 ^ w),
        (WVec.zero w k).hlen]
    | some v =>
      simp [opt2WVecEnc, opt2WVecDec, encodeNatWord_val h2, WVec.ofList?_toList]

private def wRepEnc {w k M : ℕ} : RepMsg (WVec w k) M → List (Fin (2 ^ w))
  | RepMsg.scan (Sum.inl (Sum.inl (lv, cid, v))) =>
      encodeNatWord w 0 :: encodeNatWord w lv :: encodeNatWord w cid :: encodeNatWord w v.val ::
        (opt2WVecEnc w k none ++ opt2WVecEnc w k none)
  | RepMsg.scan (Sum.inl (Sum.inr (lv, v))) =>
      encodeNatWord w 1 :: encodeNatWord w lv :: encodeNatWord w 0 :: encodeNatWord w v.val ::
        (opt2WVecEnc w k none ++ opt2WVecEnc w k none)
  | RepMsg.scan (Sum.inr (a, b)) =>
      encodeNatWord w 2 :: encodeNatWord w a.val :: encodeNatWord w b.val :: encodeNatWord w 0 ::
        (opt2WVecEnc w k none ++ opt2WVecEnc w k none)
  | RepMsg.item v cnt =>
      encodeNatWord w 3 :: encodeNatWord w cnt :: encodeNatWord w 0 :: encodeNatWord w 0 ::
        (opt2WVecEnc w k (some (some v)) ++ opt2WVecEnc w k none)
  | RepMsg.placed off val =>
      encodeNatWord w 4 :: encodeNatWord w off :: encodeNatWord w 0 :: encodeNatWord w 0 ::
        (opt2WVecEnc w k (some val) ++ opt2WVecEnc w k none)
  | RepMsg.fill (Sum.inl (Sum.inl (lv, cid, o))) =>
      encodeNatWord w 5 :: encodeNatWord w lv :: encodeNatWord w cid :: encodeNatWord w 0 ::
        (opt2WVecEnc w k o ++ opt2WVecEnc w k none)
  | RepMsg.fill (Sum.inl (Sum.inr (lv, o))) =>
      encodeNatWord w 6 :: encodeNatWord w lv :: encodeNatWord w 0 :: encodeNatWord w 0 ::
        (opt2WVecEnc w k o ++ opt2WVecEnc w k none)
  | RepMsg.fill (Sum.inr (o₁, o₂)) =>
      encodeNatWord w 7 :: encodeNatWord w 0 :: encodeNatWord w 0 :: encodeNatWord w 0 ::
        (opt2WVecEnc w k o₁ ++ opt2WVecEnc w k o₂)
  | RepMsg.out v =>
      encodeNatWord w 8 :: encodeNatWord w 0 :: encodeNatWord w 0 :: encodeNatWord w 0 ::
        (opt2WVecEnc w k (some (some v)) ++ opt2WVecEnc w k none)

private def wRepDec (w k M : ℕ) : List (Fin (2 ^ w)) → Option (RepMsg (WVec w k) M)
  | t :: a :: b :: c :: rest =>
      let l₁ := rest.take (k + 1)
      let l₂ := rest.drop (k + 1)
      if t.val = 0 then
        if h : c.val < M ∧ rest.length = 2 * k + 2 then
          some (RepMsg.scan (Sum.inl (Sum.inl (a.val, b.val, ⟨c.val, h.1⟩))))
        else none
      else if t.val = 1 then
        if h : c.val < M ∧ rest.length = 2 * k + 2 then
          some (RepMsg.scan (Sum.inl (Sum.inr (a.val, ⟨c.val, h.1⟩))))
        else none
      else if t.val = 2 then
        if h : a.val < M ∧ b.val < M ∧ rest.length = 2 * k + 2 then
          some (RepMsg.scan (Sum.inr (⟨a.val, h.1⟩, ⟨b.val, h.2.1⟩)))
        else none
      else if t.val = 3 then
        if l₂.length = k + 1 then
          match opt2WVecDec w k l₁ with
          | some (some (some v)) => some (RepMsg.item v a.val)
          | _ => none
        else none
      else if t.val = 4 then
        if l₂.length = k + 1 then
          match opt2WVecDec w k l₁ with
          | some (some o) => some (RepMsg.placed a.val o)
          | _ => none
        else none
      else if t.val = 5 then
        if l₂.length = k + 1 then
          (opt2WVecDec w k l₁).map fun o ↦ RepMsg.fill (Sum.inl (Sum.inl (a.val, b.val, o)))
        else none
      else if t.val = 6 then
        if l₂.length = k + 1 then
          (opt2WVecDec w k l₁).map fun o ↦ RepMsg.fill (Sum.inl (Sum.inr (a.val, o)))
        else none
      else if t.val = 7 then
        (opt2WVecDec w k l₁).bind fun o₁ ↦ (opt2WVecDec w k l₂).map fun o₂ ↦
          RepMsg.fill (Sum.inr (o₁, o₂))
      else if t.val = 8 then
        if l₂.length = k + 1 then
          match opt2WVecDec w k l₁ with
          | some (some (some v)) => some (RepMsg.out v)
          | _ => none
        else none
      else none
  | _ => none

private lemma wRepEnc_length {w k M : ℕ} (msg : RepMsg (WVec w k) M) :
    (wRepEnc msg).length = 2 * k + 6 := by
  cases msg with
  | scan z => cases z with
    | inl t => cases t <;> (simp [wRepEnc, opt2WVecEnc_length]; omega)
    | inr _ => simp [wRepEnc, opt2WVecEnc_length]; omega
  | item _ _ => simp [wRepEnc, opt2WVecEnc_length]; omega
  | placed _ _ => simp [wRepEnc, opt2WVecEnc_length]; omega
  | fill z => cases z with
    | inl t => cases t <;> (simp [wRepEnc, opt2WVecEnc_length]; omega)
    | inr _ => simp [wRepEnc, opt2WVecEnc_length]; omega
  | out _ => simp [wRepEnc, opt2WVecEnc_length]; omega

private lemma wRepDec_wRepEnc {w k B L b N_bound M : ℕ}
    (h10 : 10 < 2 ^ w) (hL : L < 2 ^ w) (hB : B < 2 ^ w)
    (hb : b < 2 ^ w) (hN : N_bound < 2 ^ w) (hM : M < 2 ^ w)
    (msg : RepMsg (WVec w k) M) (hgood : RepMsgGood B L b N_bound msg) :
    wRepDec w k M (wRepEnc msg) = some msg := by
  have h2 : 2 < 2 ^ w := by omega
  cases msg with
  | scan s =>
    rcases s with (⟨lv, cid, v⟩ | ⟨lv, v⟩) | ⟨a, b⟩
    · have ht := (repMsgGood_scan_inl _).mp hgood
      rcases (treeMsgGood_inl B L lv cid v).mp ht with ⟨hl, hcid⟩
      simp [wRepEnc, wRepDec, encodeNatWord_val (by omega : 0 < 2 ^ w),
        encodeNatWord_val (lt_of_le_of_lt hl hL), encodeNatWord_val (lt_trans hcid hB),
        encodeNatWord_val (lt_trans v.isLt hM), opt2WVecEnc_length, v.isLt,
        show k + 1 + (k + 1) = 2 * k + 2 by omega]
    · have hl : lv ≤ L := (treeMsgGood_inr B L lv v).mp ((repMsgGood_scan_inl _).mp hgood)
      simp [wRepEnc, wRepDec, encodeNatWord_val (by omega : 1 < 2 ^ w),
        encodeNatWord_val (lt_of_le_of_lt hl hL), encodeNatWord_val (lt_trans v.isLt hM),
        opt2WVecEnc_length, v.isLt, show k + 1 + (k + 1) = 2 * k + 2 by omega]
    · simp [wRepEnc, wRepDec, encodeNatWord_val h2, encodeNatWord_val (lt_trans a.isLt hM),
        encodeNatWord_val (lt_trans b.isLt hM), opt2WVecEnc_length, a.isLt, b.isLt,
        show k + 1 + (k + 1) = 2 * k + 2 by omega]
  | item v cnt =>
    have hcnt : cnt ≤ N_bound := (repMsgGood_item v cnt).mp hgood
    simp [wRepEnc, wRepDec, encodeNatWord_val (by omega : 3 < 2 ^ w),
      List.take_left' (opt2WVecEnc_length w k _), List.drop_left' (opt2WVecEnc_length w k _),
      opt2WVecEnc_length, opt2WVecDec_opt2WVecEnc h2, encodeNatWord_val (lt_of_le_of_lt hcnt hN)]
  | placed off val =>
    have hoff : off < b := (repMsgGood_placed off val).mp hgood
    simp [wRepEnc, wRepDec, encodeNatWord_val (by omega : 4 < 2 ^ w),
      List.take_left' (opt2WVecEnc_length w k _), List.drop_left' (opt2WVecEnc_length w k _),
      opt2WVecEnc_length, opt2WVecDec_opt2WVecEnc h2, encodeNatWord_val (lt_trans hoff hb)]
  | fill s =>
    cases s with
    | inl t =>
      have ht : TreeMsgGood B L t := (repMsgGood_fill_inl t).mp hgood
      cases t with
      | inl p =>
        rcases p with ⟨lv, cid, o⟩
        rcases (treeMsgGood_inl B L lv cid o).mp ht with ⟨hl, hcid⟩
        simp [wRepEnc, wRepDec, encodeNatWord_val (by omega : 5 < 2 ^ w),
          List.take_left' (opt2WVecEnc_length w k _), List.drop_left' (opt2WVecEnc_length w k _),
          opt2WVecEnc_length, opt2WVecDec_opt2WVecEnc h2,
          encodeNatWord_val (lt_of_le_of_lt hl hL), encodeNatWord_val (lt_trans hcid hB)]
      | inr p =>
        rcases p with ⟨lv, o⟩
        have hl : lv ≤ L := (treeMsgGood_inr B L lv o).mp ht
        simp [wRepEnc, wRepDec, encodeNatWord_val (by omega : 6 < 2 ^ w),
          List.take_left' (opt2WVecEnc_length w k _), List.drop_left' (opt2WVecEnc_length w k _),
          opt2WVecEnc_length, opt2WVecDec_opt2WVecEnc h2,
          encodeNatWord_val (lt_of_le_of_lt hl hL)]
    | inr p =>
      rcases p with ⟨o₁, o₂⟩
      simp [wRepEnc, wRepDec, encodeNatWord_val (by omega : 7 < 2 ^ w),
        List.take_left' (opt2WVecEnc_length w k _), List.drop_left' (opt2WVecEnc_length w k _),
        opt2WVecDec_opt2WVecEnc h2]
  | out v =>
    simp [wRepEnc, wRepDec, encodeNatWord_val (by omega : 8 < 2 ^ w),
      List.take_left' (opt2WVecEnc_length w k _), List.drop_left' (opt2WVecEnc_length w k _),
      opt2WVecEnc_length, opt2WVecDec_opt2WVecEnc h2]

private def repPairDec (w k : ℕ) : List (Fin (2 ^ w)) → Option (WVec w k × ℕ)
  | cnt :: rest => (WVec.ofList? k rest).map fun v ↦ (v, cnt.val)
  | _ => none

/-- Fixed-width parallel replication of `(WVec w k, count)` items over `Fin (2 ^ w)`.
Input on machine `u`: `(xs u).flatMap fun p ↦ encodeNatWord w p.2 :: p.1.toList`.
Output after `4 * L + 10` rounds: `(distArray b expanded u).flatMap WVec.toList`. -/
def fwReplicateWVec (k m B L b w : ℕ) (hm : 0 < m) : MPCProtocol m (Fin (2 ^ w)) :=
  let M := m * b + 1
  let pre : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    (decodeStream (k + 1) (Nat.succ_pos k) (repPairDec w k) mem).flatMap fun p ↦
      wRepEnc (M := M) (RepMsg.item p.1 p.2)
  let core : MPCProtocol m (Fin (2 ^ w)) :=
    (mpcReplicateProto (X := WVec w k) m B L b hm).compileFixed (2 * k + 6) (by omega)
      wRepEnc (wRepDec w k M)
  let post : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    (decodeStream (2 * k + 6) (by omega) (wRepDec w k M) mem).flatMap fun msg ↦
      match msg with | RepMsg.out v => v.toList | _ => []
  pre.seq 1 (core.seq (4 * L + 8) post)

/-- Correctness and space bound for `fwReplicateWVec`. -/
theorem fwReplicateWVec_correct_and_space {k m B L b w : ℕ}
    (hm : 0 < m) (hB : 0 < B) (hL : 1 ≤ L) (hb : 0 < b) (hmL : m ≤ B ^ L)
    (h10 : 10 < 2 ^ w) (hL_w : L < 2 ^ w) (hB_w : B < 2 ^ w) (hM_w : m * b + 1 < 2 ^ w)
    (xs : Fin m → List (WVec w k × ℕ)) (hxs : ∀ u, (xs u).length ≤ b)
    (hTot : (((List.finRange m).flatMap xs).map Prod.snd).sum ≤ m * b) :
    let init : Fin m → List (Fin (2 ^ w)) :=
      fun u ↦ (xs u).flatMap fun p ↦ encodeNatWord w p.2 :: p.1.toList
    let expanded : List (WVec w k) :=
      ((List.finRange m).flatMap xs).flatMap fun p ↦ List.replicate p.2 p.1
    (∀ u : Fin m,
      (fwReplicateWVec k m B L b w hm).run init (4 * L + 10) u =
        (distArray b (fun i : Fin expanded.length ↦ expanded[i.val]) u).flatMap WVec.toList) ∧
    (fwReplicateWVec k m B L b w hm).RespectsSpace init (4 * L + 10)
      ((2 * k + 6) * ((L + 1) * B + 2 * b + 2)) := by
  intro init expanded
  let M := m * b + 1
  have hb_w : b < 2 ^ w := by
    have : b ≤ m * b := Nat.le_mul_of_pos_left b hm; omega
  have hmb_w : m * b < 2 ^ w := by omega
  have hcnt_lt : ∀ u : Fin m, ∀ p ∈ xs u, p.2 < 2 ^ w := fun u p hp ↦ by
    have hmem : p.2 ∈ ((List.finRange m).flatMap xs).map Prod.snd :=
      List.mem_map.mpr ⟨p, List.mem_flatMap.mpr ⟨u, List.mem_finRange u, hp⟩, rfl⟩
    have hle : p.2 ≤ (((List.finRange m).flatMap xs).map Prod.snd).sum :=
      List.le_sum_of_mem hmem
    omega
  let initMsg : Fin m → List (RepMsg (WVec w k) M) :=
    fun u ↦ (xs u).map fun p ↦ RepMsg.item p.1 p.2
  have hdec_in : ∀ u : Fin m,
      decodeStream (k + 1) (Nat.succ_pos k) (repPairDec w k) (init u) = xs u := fun u ↦
    decodeStream_flatMap_enc_of_good (k + 1) (Nat.succ_pos k)
      (fun p : WVec w k × ℕ ↦ p.2 < 2 ^ w)
      (fun p ↦ encodeNatWord w p.2 :: p.1.toList) (repPairDec w k)
      (fun p ↦ by simp [p.1.hlen])
      (fun p hp ↦ by
        simp only [repPairDec, WVec.ofList?_toList, Option.map_some, encodeNatWord_val hp])
      (xs u) (hcnt_lt u)
  have hlen_in : ∀ l : List (WVec w k × ℕ),
      (l.flatMap fun p ↦ encodeNatWord w p.2 :: p.1.toList).length = (k + 1) * l.length :=
    fun l ↦ by induction l with | nil => simp | cons p t ih => simp [p.1.hlen, ih]; ring
  have hlen_enc : ∀ l : List (RepMsg (WVec w k) M),
      (l.flatMap wRepEnc).length = (2 * k + 6) * l.length := fun l ↦ by
    induction l with | nil => simp | cons x t ih => simp [wRepEnc_length, ih]; ring
  let pre : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    (decodeStream (k + 1) (Nat.succ_pos k) (repPairDec w k) mem).flatMap fun p ↦
      wRepEnc (M := M) (RepMsg.item p.1 p.2)
  let core : MPCProtocol m (Fin (2 ^ w)) :=
    (mpcReplicateProto (X := WVec w k) m B L b hm).compileFixed (2 * k + 6) (by omega)
      wRepEnc (wRepDec w k M)
  let post : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    (decodeStream (2 * k + 6) (by omega) (wRepDec w k M) mem).flatMap fun msg ↦
      match msg with | RepMsg.out v => v.toList | _ => []
  have hpre_run : pre.run init 1 = fun u ↦ (initMsg u).flatMap wRepEnc := by
    funext u; rw [MPCProtocol.run_localStep]; rw [hdec_in u]; dsimp only [initMsg]
    rw [List.flatMap_map]
  have hpre_sp : pre.RespectsSpace init 1 ((2 * k + 6) * ((L + 1) * B + 2 * b + 2)) :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [init]; rw [hlen_in]
        exact le_trans (Nat.mul_le_mul_left (k + 1) (hxs u))
          (Nat.mul_le_mul (by omega) (by omega)))
      (fun u ↦ by
        rw [hdec_in u]
        have heq : (xs u).flatMap (fun p ↦ wRepEnc (M := M) (RepMsg.item p.1 p.2)) =
            ((xs u).map (fun p ↦ RepMsg.item (M := M) p.1 p.2)).flatMap wRepEnc := by
          rw [List.flatMap_map]
        rw [heq, hlen_enc, List.length_map]
        exact Nat.mul_le_mul_left (2 * k + 6) (le_trans (hxs u) (by omega)))
  have hrep := mpcReplicateProto_correct_and_space hm hB hL hb hmL xs hxs hTot
  have hdec : ∀ msg : RepMsg (WVec w k) M,
      RepMsgGood B L b (m * b) msg → wRepDec w k M (wRepEnc msg) = some msg :=
    fun msg hg ↦ wRepDec_wRepEnc h10 hL_w hB_w hb_w hmb_w hM_w msg hg
  have hcore_run : core.run (fun u ↦ (initMsg u).flatMap wRepEnc) (4 * L + 8) =
      fun u ↦ ((distArray b (fun i : Fin expanded.length ↦ expanded[i.val]) u).map
        (RepMsg.out (M := M))).flatMap wRepEnc := by
    have hr := MPCProtocol.compileFixed_run_of_good (2 * k + 6) (by omega)
      (RepMsgGood B L b (m * b)) wRepEnc (wRepDec w k M) (wRepEnc_length (w := w) (k := k)) hdec
      (mpcReplicateProto (X := WVec w k) m B L b hm) initMsg (4 * L + 8)
      ((MPCProtocol.preservesGood_iff ..).mp hrep.2.2).1
      ((MPCProtocol.preservesGood_iff ..).mp hrep.2.2).2 (4 * L + 8) le_rfl
    rw [hr]; funext u; exact congrArg _ (hrep.1 u)
  have hcore_sp : core.RespectsSpace (fun u ↦ (initMsg u).flatMap wRepEnc) (4 * L + 8)
      ((2 * k + 6) * ((L + 1) * B + 2 * b + 2)) :=
    MPCProtocol.compileFixed_respectsSpace_of_good (2 * k + 6) (by omega)
      (RepMsgGood B L b (m * b)) wRepEnc (wRepDec w k M) (wRepEnc_length (w := w) (k := k)) hdec
      hrep.2.1 ((MPCProtocol.preservesGood_iff ..).mp hrep.2.2).1
      ((MPCProtocol.preservesGood_iff ..).mp hrep.2.2).2
  have hRsplit : 4 * L + 10 = 1 + ((4 * L + 8) + 1) := by omega
  refine ⟨fun u ↦ ?_, ?_⟩
  · rw [hRsplit]; unfold fwReplicateWVec
    change (pre.seq 1 (core.seq (4 * L + 8) post)).run init _ u = _
    rw [MPCProtocol.run_seq, hpre_run, MPCProtocol.run_seq, hcore_run, MPCProtocol.run_localStep]
    rw [decodeStream_flatMap_enc_of_good (2 * k + 6) (by omega)
      (RepMsgGood B L b (m * b)) wRepEnc (wRepDec w k M) (wRepEnc_length (w := w) (k := k)) hdec _
      (fun x hx ↦ by rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact repMsgGood_out _)]
    rw [List.flatMap_map]
  · rw [hRsplit]; unfold fwReplicateWVec
    change (pre.seq 1 (core.seq (4 * L + 8) post)).RespectsSpace init _ _
    refine MPCProtocol.respectsSpace_seq hpre_sp ?_; rw [hpre_run]
    refine MPCProtocol.respectsSpace_seq hcore_sp ?_; rw [hcore_run]
    refine MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        rw [hlen_enc, List.length_map]
        exact Nat.mul_le_mul_left (2 * k + 6) (le_trans (distArray_length_le hb _ u) (by omega)))
      (fun u ↦ by
        rw [decodeStream_flatMap_enc_of_good (2 * k + 6) (by omega)
          (RepMsgGood B L b (m * b)) wRepEnc (wRepDec w k M) (wRepEnc_length (w := w) (k := k))
          hdec _
          (fun x hx ↦ by rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact repMsgGood_out _)]
        rw [List.flatMap_map, length_flatMap_wvec]
        exact le_trans (Nat.mul_le_mul_left k (distArray_length_le hb _ u))
          (Nat.mul_le_mul (by omega) (by omega)))

end FixedWidthReplicate

section FixedWidthMultiLookup

/-- Combine key `idx`, tag `0/1`, value `WVec w kVal`, and payload `WVec w kPay` into a single
`WVec w (2 + kVal + kPay)`. -/
def lookupEntry {w kVal kPay : ℕ} (idx tag : Fin (2 ^ w))
    (val : WVec w kVal) (pay : WVec w kPay) : WVec w (2 + kVal + kPay) :=
  ⟨idx :: tag :: (val.toList ++ pay.toList), by simp [val.hlen, pay.hlen]; omega⟩

private def lookupEntryTag {w kVal kPay : ℕ} (v : WVec w (2 + kVal + kPay)) : ℕ :=
  match v.toList with
  | _ :: t :: _ => t.val
  | _ => 0

private def lookupEntryVal {w kVal kPay : ℕ} (v : WVec w (2 + kVal + kPay)) : WVec w kVal :=
  ⟨(v.toList.drop 2).take kVal, by
    rw [List.length_take, List.length_drop, v.hlen]; omega⟩

private def lookupEntryPay {w kVal kPay : ℕ} (v : WVec w (2 + kVal + kPay)) : WVec w kPay :=
  ⟨(v.toList.drop 2).drop kVal, by
    rw [List.length_drop, List.length_drop, v.hlen]; omega⟩

private lemma lookupEntry_fields {w kVal kPay : ℕ} (idx tag : Fin (2 ^ w))
    (val : WVec w kVal) (pay : WVec w kPay) :
    lookupEntryTag (lookupEntry idx tag val pay) = tag.val ∧
    lookupEntryVal (lookupEntry idx tag val pay) = val ∧
    lookupEntryPay (lookupEntry idx tag val pay) = pay := by
  refine ⟨rfl, WVec.ext ?_, WVec.ext ?_⟩
  · simp [lookupEntryVal, lookupEntry, List.take_left' val.hlen]
  · simp [lookupEntryPay, lookupEntry, List.drop_left' val.hlen]

/-- Helper: in any pairwise-sorted list `sorted` of `lookupEntry` items where every requested
index `idx` appears with tag `0` and value `T idx` (uniquely among tag `0` entries), a
`lastSomeOp` inclusive scan assigns `some (T idx)` to every tag-`1` entry `(idx, 1, _, pay)`. -/
private lemma sorted_lookup_scan_spec {w kVal kPay nT : ℕ} (h1 : 1 < 2 ^ w) (hnT : nT < 2 ^ w)
    (T : Fin nT → WVec w kVal) (sorted : List (WVec w (2 + kVal + kPay)))
    (hpw : sorted.Pairwise (· ≤ ·))
    (hvalid : ∀ v ∈ sorted,
      (∃ i : Fin nT, v = lookupEntry (encodeNatWord w i.val) (encodeNatWord w 0) (T i)
          (WVec.zero w kPay)) ∨
      (∃ (i : Fin nT) (pay : WVec w kPay),
        v = lookupEntry (encodeNatWord w i.val) (encodeNatWord w 1) (WVec.zero w kVal) pay))
    (hcover : ∀ i : Fin nT,
      lookupEntry (encodeNatWord w i.val) (encodeNatWord w 0) (T i) (WVec.zero w kPay) ∈ sorted) :
    let toOpt : WVec w (2 + kVal + kPay) → Option (WVec w kVal) := fun v ↦
      if lookupEntryTag v = 0 then some (lookupEntryVal v) else none
    let filled := (scanListIncl lastSomeOp none (sorted.map toOpt)).map Prod.snd
    (sorted.zip filled).filterMap (fun p ↦
      if lookupEntryTag p.1 = 1 then
        p.2.map fun val ↦ WVec.append (lookupEntryPay p.1) val
      else none) =
    sorted.filterMap (fun v ↦
      if lookupEntryTag v = 1 then
        match v.toList with
        | idx :: _ =>
            if h : idx.val < nT then some (WVec.append (lookupEntryPay v) (T ⟨idx.val, h⟩))
            else none
        | _ => none
      else none) := by
  intro toOpt filled
  have hlt_tag01 : ∀ (i : Fin nT) (pay : WVec w kPay),
      lookupEntry (encodeNatWord w i.val) (encodeNatWord w 0) (T i) (WVec.zero w kPay) <
      lookupEntry (encodeNatWord w i.val) (encodeNatWord w 1) (WVec.zero w kVal) pay := by
    intro i pay
    rw [WVec.lt_iff]
    change List.Lex (· < ·)
      (encodeNatWord w i.val :: encodeNatWord w 0 :: _)
      (encodeNatWord w i.val :: encodeNatWord w 1 :: _)
    refine List.Lex.cons (List.Lex.rel ?_)
    change (encodeNatWord w 0).val < (encodeNatWord w 1).val
    rw [encodeNatWord_val (by omega), encodeNatWord_val h1]; omega
  have hhead_le : ∀ {u v : WVec w (2 + kVal + kPay)}, u ≤ v →
      ∀ (a b : Fin (2 ^ w)) (tu tv : List (Fin (2 ^ w))),
        u.toList = a :: tu → v.toList = b :: tv → a.val ≤ b.val := by
    intro u v huv a b tu tv hu hv
    rw [WVec.le_iff] at huv
    rcases huv with hlt | rfl
    · rw [WVec.lt_iff, hu, hv] at hlt
      cases hlt with
      | rel h => exact le_of_lt h
      | cons _ => exact le_rfl
    · rw [hu] at hv; cases hv; exact le_rfl
  have hkey_mono : ∀ (pref suf : List (WVec w (2 + kVal + kPay))) (v : WVec w (2 + kVal + kPay)),
      sorted = pref ++ v :: suf →
      ∀ (i : Fin nT) (pay : WVec w kPay),
        v = lookupEntry (encodeNatWord w i.val) (encodeNatWord w 1) (WVec.zero w kVal) pay →
        (pref.map toOpt).foldl lastSomeOp none = some (T i) := by
    intro pref suf v hEq i pay hv
    have hmem0 := hcover i
    rw [hEq, List.mem_append, List.mem_cons] at hmem0
    have hpw_eq := hEq ▸ hpw
    rw [List.pairwise_append] at hpw_eq
    have hmem_pref : lookupEntry (encodeNatWord w i.val) (encodeNatWord w 0) (T i)
        (WVec.zero w kPay) ∈ pref := by
      rcases hmem0 with hp | heq | hs
      · exact hp
      · exfalso
        have ht := congrArg lookupEntryTag heq
        rw [hv, (lookupEntry_fields ..).1, (lookupEntry_fields ..).1,
          encodeNatWord_val (by omega), encodeNatWord_val h1] at ht
        omega
      · exfalso
        have hle := (List.pairwise_cons.mp hpw_eq.2.1).1 _ hs
        rw [hv] at hle
        exact not_lt_of_ge hle (hlt_tag01 i pay)
    have hfold_tail : ∀ (l : List (WVec w (2 + kVal + kPay))) (acc : Option (WVec w kVal)),
        (∀ x ∈ l, x ∈ pref) →
        (∃ a ∈ l, a = lookupEntry (encodeNatWord w i.val) (encodeNatWord w 0) (T i)
          (WVec.zero w kPay)) →
        (∀ x ∈ l, toOpt x = none ∨
          x = lookupEntry (encodeNatWord w i.val) (encodeNatWord w 0) (T i)
            (WVec.zero w kPay) ∨
          ∃ j : Fin nT, j.val < i.val ∧
            x = lookupEntry (encodeNatWord w j.val) (encodeNatWord w 0) (T j)
              (WVec.zero w kPay)) →
        l.Pairwise (· ≤ ·) →
        (l.map toOpt).foldl lastSomeOp acc = some (T i) := by
      intro l
      induction l with
      | nil => intro _ _ ⟨_, ha, _⟩; simp at ha
      | cons x t ih =>
        intro acc hsub hex hall hpwt
        rw [List.pairwise_cons] at hpwt
        simp only [List.map_cons, List.foldl_cons]
        have hx_class := hall x List.mem_cons_self
        by_cases hxt : ∃ a ∈ t,
            a = lookupEntry (encodeNatWord w i.val) (encodeNatWord w 0) (T i) (WVec.zero w kPay)
        · exact ih (lastSomeOp acc (toOpt x))
            (fun y hy ↦ hsub y (List.mem_cons_of_mem x hy)) hxt
            (fun y hy ↦ hall y (List.mem_cons_of_mem x hy)) hpwt.2
        · have hx_eq : x = lookupEntry (encodeNatWord w i.val) (encodeNatWord w 0) (T i)
              (WVec.zero w kPay) := by
            rcases hex with ⟨a, ha, rfl⟩
            rcases List.mem_cons.mp ha with rfl | ht
            · rfl
            · exact False.elim (hxt ⟨_, ht, rfl⟩)
          have hoptx : toOpt x = some (T i) := by
            rw [hx_eq]; dsimp only [toOpt]
            rw [(lookupEntry_fields ..).1, (lookupEntry_fields ..).2.1,
              encodeNatWord_val (by omega)]; rfl
          rw [hoptx]
          have hnone : ∀ y ∈ t, toOpt y = none := by
            intro y hy
            rcases hall y (List.mem_cons_of_mem x hy) with h0 | hyEq | ⟨j, hjlt, hyEq⟩
            · exact h0
            · exact False.elim (hxt ⟨y, hy, hyEq⟩)
            · exfalso
              have hxy : x ≤ y := hpwt.1 y hy
              rw [hx_eq, hyEq] at hxy
              have hle_i := hhead_le hxy _ _ _ _ rfl rfl
              rw [encodeNatWord_val (lt_trans i.isLt hnT),
                encodeNatWord_val (lt_trans j.isLt hnT)] at hle_i
              omega
          have hfold_none : ∀ (u : List (WVec w (2 + kVal + kPay))) (z : Option (WVec w kVal)),
              (∀ y ∈ u, toOpt y = none) → (u.map toOpt).foldl lastSomeOp z = z := by
            intro u
            induction u with
            | nil => intro _ _; rfl
            | cons y rest ihr =>
              intro z hz
              simp only [List.map_cons, List.foldl_cons, hz y List.mem_cons_self,
                lastSomeOp_none_right]
              exact ihr z fun a ha ↦ hz a (List.mem_cons_of_mem y ha)
          rw [hfold_none t _ hnone, lastSomeOp_some_right]
    refine hfold_tail pref none (fun _ h ↦ h) ⟨_, hmem_pref, rfl⟩ (fun x hx ↦ ?_) hpw_eq.1
    have hx_mem : x ∈ sorted := by rw [hEq]; exact List.mem_append_left _ hx
    rcases hvalid x hx_mem with ⟨j, rfl⟩ | ⟨j, p', rfl⟩
    · have hxv : lookupEntry (encodeNatWord w j.val) (encodeNatWord w 0) (T j)
          (WVec.zero w kPay) ≤ v := hpw_eq.2.2 _ hx v List.mem_cons_self
      rw [hv] at hxv
      have hle_ji := hhead_le hxv _ _ _ _ rfl rfl
      rw [encodeNatWord_val (lt_trans j.isLt hnT),
        encodeNatWord_val (lt_trans i.isLt hnT)] at hle_ji
      by_cases hji : j.val = i.val
      · right; left; have : j = i := Fin.ext hji; subst this; rfl
      · right; right; exact ⟨j, by omega, rfl⟩
    · left; dsimp only [toOpt]
      rw [(lookupEntry_fields ..).1, encodeNatWord_val h1]; rfl
  have haux : ∀ (pref suf : List (WVec w (2 + kVal + kPay))),
      sorted = pref ++ suf →
      let acc := (pref.map toOpt).foldl lastSomeOp none
      (suf.zip ((scanListIncl lastSomeOp acc (suf.map toOpt)).map Prod.snd)).filterMap
        (fun p ↦ if lookupEntryTag p.1 = 1 then
          p.2.map fun val ↦ WVec.append (lookupEntryPay p.1) val else none) =
      suf.filterMap (fun v ↦
        if lookupEntryTag v = 1 then
          match v.toList with
          | idx :: _ =>
              if h : idx.val < nT then some (WVec.append (lookupEntryPay v) (T ⟨idx.val, h⟩))
              else none
          | _ => none
        else none) := by
    intro pref suf
    induction suf generalizing pref with
    | nil => intro _; simp [scanListIncl_nil]
    | cons v rest ih =>
      intro hEq
      dsimp only
      rw [List.map_cons, scanListIncl_cons, List.map_cons, List.zip_cons_cons,
        List.filterMap_cons, List.filterMap_cons]
      have hrec := ih (pref ++ [v]) (by simpa [List.append_assoc] using hEq)
      have hacc_next :
          ((pref ++ [v]).map toOpt).foldl lastSomeOp none =
            lastSomeOp ((pref.map toOpt).foldl lastSomeOp none) (toOpt v) := by
        simp [List.map_append, List.foldl_append]
      rw [hacc_next] at hrec
      have hv_mem : v ∈ sorted := by rw [hEq]; simp
      rcases hvalid v hv_mem with ⟨i, rfl⟩ | ⟨i, pay, rfl⟩
      · have htag : lookupEntryTag (lookupEntry (encodeNatWord w i.val) (encodeNatWord w 0)
            (T i) (WVec.zero w kPay)) = 0 := by
          rw [(lookupEntry_fields ..).1, encodeNatWord_val (by omega)]
        simp only [htag, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte]
        exact hrec
      · have htag : lookupEntryTag (lookupEntry (encodeNatWord w i.val) (encodeNatWord w 1)
            (WVec.zero w kVal) pay) = 1 := by
          rw [(lookupEntry_fields ..).1, encodeNatWord_val h1]
        have hoptv : toOpt (lookupEntry (encodeNatWord w i.val) (encodeNatWord w 1)
            (WVec.zero w kVal) pay) = none := by
          dsimp only [toOpt]; rw [htag]; rfl
        have hpref := hkey_mono pref rest _ hEq i pay rfl
        have hval_i : (encodeNatWord w i.val).val = i.val :=
          encodeNatWord_val (lt_trans i.isLt hnT)
        rw [htag, hoptv, lastSomeOp_none_right, hpref]
        rw [hoptv, lastSomeOp_none_right, hpref] at hrec
        simp only [↓reduceIte, Option.map_some, lookupEntry, hval_i, i.isLt, ↓reduceDIte, Fin.eta]
        rw [hrec]
  simpa [filled] using haux [] sorted rfl

/-- Fixed-width hotspot-free multi-lookup protocol (`fwSortWVec` + `fwSegmentedFillWVec`):
given `packPair w ((distArray b T u).flatMap WVec.toList) ((reqs u).flatMap (idx :: pay))` on each
machine `u`, outputs `(answered u).flatMap WVec.toList` where each answered item is
`WVec.append pay (T idx)`, with total space `O(b_sort)` and zero hotspots regardless of how many
requests target the same table index `idx`. -/
def fwMultiLookupWVec (kVal kPay : ℕ) (hkVal : 0 < kVal) (hkPay : 0 < kPay)
    (cs : List ℕ) (hcs1 : ∀ c ∈ cs, 1 ≤ c) (B L b b_sort w : ℕ) :
    MPCProtocol cs.prod (Fin (2 ^ w)) :=
  let kTot := 2 + kVal + kPay
  let hkTot : 0 < kTot := by omega
  let m := cs.prod
  let reqDec : List (Fin (2 ^ w)) → Option (Fin (2 ^ w) × WVec w kPay) := fun l ↦
    match l with | idx :: rest => (WVec.ofList? kPay rest).map fun p ↦ (idx, p) | _ => none
  let mix : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    let (tWords, rWords) := unpackPair mem
    let ts := decodeStream kVal hkVal (WVec.ofList? kVal) tWords
    let rs := decodeStream (kPay + 1) (Nat.succ_pos kPay) reqDec rWords
    let tEntries := ts.zipIdx.map fun p ↦
      lookupEntry (encodeNatWord w (u.val * b + p.2)) (encodeNatWord w 0) p.1 (WVec.zero w kPay)
    let rEntries := rs.map fun p ↦
      lookupEntry p.1 (encodeNatWord w 1) (WVec.zero w kVal) p.2
    (tEntries ++ rEntries).flatMap WVec.toList
  let sortP := fwSortWVec kTot b_sort w hkTot cs hcs1
  let prepFill : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let entries := decodeStream kTot hkTot (WVec.ofList? kTot) mem
    let opts := entries.map fun v ↦
      if lookupEntryTag v = 0 then some (lookupEntryVal v) else none
    packPair w (opts.flatMap (optWVecEnc w kVal)) mem
  let fillSaved := (fwSegmentedFillWVec kVal m B L w).withSaved (2 * L + 4)
  let extract : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (fWords, sWords) := unpackPair mem
    let filled := decodeStream (kVal + 1) (Nat.succ_pos kVal) (optWVecDec w kVal) fWords
    let entries := decodeStream kTot hkTot (WVec.ofList? kTot) sWords
    ((entries.zip filled).filterMap fun p ↦
      if lookupEntryTag p.1 = 1 then
        p.2.map fun val ↦ WVec.append (lookupEntryPay p.1) val
      else none).flatMap WVec.toList
  mix.seq 1 <|
  sortP.seq (colSortRounds cs.length + 4) <|
  prepFill.seq 1 <|
  fillSaved.seq (2 * L + 6) extract

/-- Correctness and space bound for `fwMultiLookupWVec`:
1. The concatenation across machines of the output `WVec w (kPay + kVal)` items is a permutation of
   all `(pay, T idx)` answered requests.
2. Each machine outputs at most `b_sort` items (each `kPay + kVal` words).
3. Local space per machine is bounded by `2 * ((2 * kVal + 5) * ((L + 1) * B + 1 + b_sort) +
   (2 + kVal + kPay) * b_sort) + 1`. -/
theorem fwMultiLookupWVec_correct_and_space {kVal kPay B L b b_sort b_req w nT : ℕ}
    (hkVal : 0 < kVal) (hkPay : 0 < kPay) (hB : 0 < B) (hL : 1 ≤ L) (hb : 0 < b)
    (hbs : 0 < b_sort) (h2bs : 2 ∣ b_sort) (hb_add : b + b_req ≤ b_sort)
    (cs : List ℕ) (hcs : ∀ c ∈ cs, 2 ≤ c ∧ 2 * c ^ 2 ≤ b_sort) (hmL : cs.prod ≤ B ^ L)
    (hnT : nT ≤ cs.prod * b)
    (h2 : 2 < 2 ^ w) (hL_w : L < 2 ^ w) (hB_w : B < 2 ^ w)
    (hnT_w : nT < 2 ^ w) (hb_sort_w : b_sort < 2 ^ w)
    (hkv_w : kVal * b < 2 ^ w) (hsp_w : (2 * kVal + 5) * ((L + 1) * B + 1 + b_sort) < 2 ^ w)
    (T : Fin nT → WVec w kVal)
    (reqs : Fin cs.prod → List (Fin nT × WVec w kPay))
    (hreqs : ∀ u, (reqs u).length ≤ b_req) :
    let hcs1 : ∀ c ∈ cs, 1 ≤ c := fun c hc ↦ le_trans (by omega) (hcs c hc).1
    let init : Fin cs.prod → List (Fin (2 ^ w)) := fun u ↦
      packPair w ((distArray b T u).flatMap WVec.toList)
        ((reqs u).flatMap fun p ↦ encodeNatWord w p.1.val :: p.2.toList)
    let R := colSortRounds cs.length + 2 * L + 13
    let S := 2 * ((2 * kVal + 5) * ((L + 1) * B + 1 + b_sort) +
      (2 + kVal + kPay) * b_sort) + 1
    let outVecs : Fin cs.prod → List (WVec w (kPay + kVal)) := fun u ↦
      decodeStream (kPay + kVal) (by omega) (WVec.ofList? (kPay + kVal))
        ((fwMultiLookupWVec kVal kPay hkVal hkPay cs hcs1 B L b b_sort w).run init R u)
    (∀ u : Fin cs.prod,
      (fwMultiLookupWVec kVal kPay hkVal hkPay cs hcs1 B L b b_sort w).run init R u =
        (outVecs u).flatMap WVec.toList ∧ (outVecs u).length ≤ b_sort) ∧
    ((List.finRange cs.prod).flatMap outVecs).Perm
      (((List.finRange cs.prod).flatMap reqs).map fun p ↦ WVec.append p.2 (T p.1)) ∧
    (fwMultiLookupWVec kVal kPay hkVal hkPay cs hcs1 B L b b_sort w).RespectsSpace init R S := by
  intro hcs1 init R S outVecs
  have h1 : 1 < 2 ^ w := by omega
  let kTot := 2 + kVal + kPay
  have hkTot : 0 < kTot := by omega
  let m := cs.prod
  let reqDec : List (Fin (2 ^ w)) → Option (Fin (2 ^ w) × WVec w kPay) := fun l ↦
    match l with | idx :: rest => (WVec.ofList? kPay rest).map fun p ↦ (idx, p) | _ => none
  have hdec_req : ∀ l : List (Fin nT × WVec w kPay),
      decodeStream (kPay + 1) (Nat.succ_pos kPay) reqDec
        (l.flatMap fun p ↦ encodeNatWord w p.1.val :: p.2.toList) =
      l.map fun p ↦ (encodeNatWord w p.1.val, p.2) := fun l ↦ by
    have h1' : (l.flatMap fun p ↦ encodeNatWord w p.1.val :: p.2.toList) =
        (l.map fun p ↦ (encodeNatWord w p.1.val, p.2)).flatMap fun q ↦ q.1 :: q.2.toList := by
      rw [List.flatMap_map]
    rw [h1']
    exact decodeStream_flatMap_enc_of_good (kPay + 1) (Nat.succ_pos kPay) (fun _ ↦ True)
      (fun q : Fin (2 ^ w) × WVec w kPay ↦ q.1 :: q.2.toList) reqDec
      (fun q ↦ by simp [q.2.hlen])
      (fun q _ ↦ by simp [reqDec, WVec.ofList?_toList]) _ (fun _ _ ↦ trivial)
  have hlen_req : ∀ l : List (Fin nT × WVec w kPay),
      (l.flatMap fun p ↦ encodeNatWord w p.1.val :: p.2.toList).length = (kPay + 1) * l.length :=
    fun l ↦ by induction l with | nil => simp | cons p t ih => simp [p.2.hlen, ih]; ring
  let xsMix : Fin m → List (WVec w kTot) := fun u ↦
    ((distArray b T u).zipIdx.map fun p ↦
      lookupEntry (encodeNatWord w (u.val * b + p.2)) (encodeNatWord w 0) p.1 (WVec.zero w kPay)) ++
    ((reqs u).map fun p ↦
      lookupEntry (encodeNatWord w p.1.val) (encodeNatWord w 1) (WVec.zero w kVal) p.2)
  have hxsMix_len : ∀ u : Fin m, (xsMix u).length ≤ b_sort := fun u ↦ by
    dsimp only [xsMix]
    rw [List.length_append, List.length_map, List.length_zipIdx, List.length_map]
    have := distArray_length_le hb T u; have := hreqs u; omega
  have hts_eq : ∀ u : Fin m,
      ((distArray (m := m) b T u).zipIdx.map fun p ↦
        lookupEntry (encodeNatWord w (u.val * b + p.2)) (encodeNatWord w 0) p.1
          (WVec.zero w kPay)) =
      distArray b (fun i : Fin nT ↦
        lookupEntry (encodeNatWord w i.val) (encodeNatWord w 0) (T i) (WVec.zero w kPay)) u := by
    intro u
    rw [distArray_zipIdx hb, distArray_eq_filterMap, List.map_filterMap]
    refine List.filterMap_congr fun i _ ↦ ?_
    by_cases hdiv : i.val / b = u.val
    · have hdm : u.val * b + i.val % b = i.val := by rw [← hdiv]; exact Nat.div_add_mod' i.val b
      simp [hdiv, hdm]
    · simp [hdiv]
  let mix : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    let (tWords, rWords) := unpackPair mem
    let ts := decodeStream kVal hkVal (WVec.ofList? kVal) tWords
    let rs := decodeStream (kPay + 1) (Nat.succ_pos kPay) reqDec rWords
    let tEntries := ts.zipIdx.map fun p ↦
      lookupEntry (encodeNatWord w (u.val * b + p.2)) (encodeNatWord w 0) p.1 (WVec.zero w kPay)
    let rEntries := rs.map fun p ↦
      lookupEntry p.1 (encodeNatWord w 1) (WVec.zero w kVal) p.2
    (tEntries ++ rEntries).flatMap WVec.toList
  let sortP := fwSortWVec kTot b_sort w hkTot cs hcs1
  let prepFill : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let entries := decodeStream kTot hkTot (WVec.ofList? kTot) mem
    let opts := entries.map fun v ↦
      if lookupEntryTag v = 0 then some (lookupEntryVal v) else none
    packPair w (opts.flatMap (optWVecEnc w kVal)) mem
  let fillSaved := (fwSegmentedFillWVec kVal m B L w).withSaved (2 * L + 4)
  let extract : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (fWords, sWords) := unpackPair mem
    let filled := decodeStream (kVal + 1) (Nat.succ_pos kVal) (optWVecDec w kVal) fWords
    let entries := decodeStream kTot hkTot (WVec.ofList? kTot) sWords
    ((entries.zip filled).filterMap fun p ↦
      if lookupEntryTag p.1 = 1 then
        p.2.map fun val ↦ WVec.append (lookupEntryPay p.1) val
      else none).flatMap WVec.toList
  have hmix_run : mix.run init 1 = fun u ↦ (xsMix u).flatMap WVec.toList := by
    funext u; rw [MPCProtocol.run_localStep]; dsimp only [init, xsMix]
    have ht_lt : ((distArray (m := m) b T u).flatMap WVec.toList).length < 2 ^ w := by
      rw [length_flatMap_wvec]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left kVal (distArray_length_le hb T u)) hkv_w
    rw [unpackPair_packPair ht_lt, decodeStream_wvec hkVal, hdec_req, List.map_map]
    rfl
  have hS_ge_sort : (kTot + 2) * b_sort ≤ S := by
    dsimp only [S, kTot]
    have h1' : b_sort ≤ (L + 1) * B + 1 + b_sort := by omega
    have h2' : 2 * b_sort ≤ (2 * kVal + 5) * ((L + 1) * B + 1 + b_sort) :=
      Nat.mul_le_mul (by omega) h1'
    have h3' : 2 * (2 + kVal + kPay) * b_sort = 2 * ((2 + kVal + kPay) * b_sort) := by ring
    nlinarith
  have hmix_sp : mix.RespectsSpace init 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [init]
        rw [packPair_length, length_flatMap_wvec, hlen_req]
        have h1' := distArray_length_le hb T u
        have h2' := hreqs u
        have h3' : kVal * (distArray (m := m) b T u).length + (kPay + 1) * (reqs u).length ≤
            (kVal + kPay + 1) * b_sort := by
          have ha : kVal * (distArray (m := m) b T u).length ≤ kVal * b :=
            Nat.mul_le_mul_left kVal h1'
          have hb' : (kPay + 1) * (reqs u).length ≤ (kPay + 1) * b_req :=
            Nat.mul_le_mul_left (kPay + 1) h2'
          have hc : kVal * b + (kPay + 1) * b_req ≤ (kVal + kPay + 1) * (b + b_req) := by nlinarith
          exact le_trans (by omega) (le_trans hc (Nat.mul_le_mul_left _ hb_add))
        have h4' : (kVal + kPay + 1) * b_sort + 1 ≤ S := by
          have hle : (kVal + kPay + 1) * b_sort + 1 ≤ (kTot + 2) * b_sort := by
            dsimp only [kTot]; nlinarith
          exact le_trans hle hS_ge_sort
        omega)
      (fun u ↦ by
        have ht_lt : ((distArray (m := m) b T u).flatMap WVec.toList).length < 2 ^ w := by
          rw [length_flatMap_wvec]
          exact lt_of_le_of_lt (Nat.mul_le_mul_left kVal (distArray_length_le hb T u)) hkv_w
        dsimp only [init]
        rw [unpackPair_packPair ht_lt, decodeStream_wvec hkVal, hdec_req, List.map_map]
        change ((xsMix u).flatMap WVec.toList).length ≤ S
        rw [length_flatMap_wvec]
        exact le_trans (Nat.mul_le_mul_left kTot (hxsMix_len u))
          (le_trans (Nat.mul_le_mul_right b_sort (by omega)) hS_ge_sort))
  let sorted := ((List.finRange m).flatMap xsMix).mergeSort (fun x y ↦ decide (x ≤ y))
  have hsort := fwSortWVec_correct_and_space hkTot hbs h2bs h1 hb_sort_w cs hcs xsMix hxsMix_len
  let sortedSlices : Fin m → List (WVec w kTot) :=
    distArray b_sort (fun i : Fin sorted.length ↦ sorted[i.val])
  have hsort_len : ∀ u : Fin m, (sortedSlices u).length ≤ b_sort :=
    fun u ↦ distArray_length_le hbs _ u
  let toOpt : WVec w kTot → Option (WVec w kVal) := fun v ↦
    if lookupEntryTag v = 0 then some (lookupEntryVal v) else none
  let optSlices : Fin m → List (Option (WVec w kVal)) := fun u ↦ (sortedSlices u).map toOpt
  have hopt_len : ∀ u : Fin m, (optSlices u).length ≤ b_sort := fun u ↦ by
    dsimp only [optSlices]; rw [List.length_map]; exact hsort_len u
  have hlen_opt : ∀ l : List (Option (WVec w kVal)),
      (l.flatMap (optWVecEnc w kVal)).length = (kVal + 1) * l.length := fun l ↦ by
    induction l with | nil => simp | cons o t ih => simp [optWVecEnc_length, ih]; ring
  have hprep_run : prepFill.run (fun u ↦ (sortedSlices u).flatMap WVec.toList) 1 =
      fun u ↦ packPair w ((optSlices u).flatMap (optWVecEnc w kVal))
        ((sortedSlices u).flatMap WVec.toList) := by
    funext u; rw [MPCProtocol.run_localStep]; rw [decodeStream_wvec hkTot]
  have hprep_sp : prepFill.RespectsSpace (fun u ↦ (sortedSlices u).flatMap WVec.toList) 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        rw [length_flatMap_wvec]
        exact le_trans (Nat.mul_le_mul_left kTot (hsort_len u))
          (le_trans (Nat.mul_le_mul_right b_sort (by omega)) hS_ge_sort))
      (fun u ↦ by
        rw [decodeStream_wvec hkTot, packPair_length, hlen_opt, List.length_map,
          length_flatMap_wvec]
        have h1' := hsort_len u
        have h2' : (kVal + 1) * (sortedSlices u).length ≤
            (2 * kVal + 5) * ((L + 1) * B + 1 + b_sort) :=
          le_trans (Nat.mul_le_mul_left (kVal + 1) h1') (Nat.mul_le_mul (by omega) (by omega))
        have h3' : kTot * (sortedSlices u).length ≤ kTot * b_sort :=
          Nat.mul_le_mul_left kTot h1'
        dsimp only [S, kTot] at h2' h3' ⊢; omega)
  have hfill := fwSegmentedFillWVec_correct_and_space (k := kVal) hB hL hmL h2 hL_w hB_w
    optSlices hopt_len
  have hfillS := MPCProtocol.withSaved_run_and_space h1 hsp_w hfill.2
    (saved := fun u ↦ (sortedSlices u).flatMap WVec.toList)
    (sS := kTot * b_sort)
    (fun u ↦ by rw [length_flatMap_wvec]; exact Nat.mul_le_mul_left kTot (hsort_len u))
  let filledSlices : Fin m → List (Option (WVec w kVal)) := fun u ↦
    (scanListIncl lastSomeOp
      (rangeProd lastSomeOp none (fun v ↦ (optSlices v).foldl lastSomeOp none) 0 u.val)
      (optSlices u)).map Prod.snd
  have hfill_out_eq : ∀ u : Fin m,
      (fwSegmentedFillWVec kVal m B L w).run
        (fun v ↦ (optSlices v).flatMap (optWVecEnc w kVal)) (2 * L + 4) u =
      (filledSlices u).flatMap (optWVecEnc w kVal) := fun u ↦ by
    rw [hfill.1 u]; dsimp only [filledSlices]; rw [List.flatMap_map]
  have hfillS_run : fillSaved.run
      (fun u ↦ packPair w ((optSlices u).flatMap (optWVecEnc w kVal))
        ((sortedSlices u).flatMap WVec.toList)) (2 * L + 6) =
      fun u ↦ packPair w ((filledSlices u).flatMap (optWVecEnc w kVal))
        ((sortedSlices u).flatMap WVec.toList) :=
    funext fun v ↦ by rw [hfillS.1 v, hfill_out_eq v]
  have hfilled_len : ∀ u : Fin m, (filledSlices u).length = (sortedSlices u).length := fun u ↦ by
    dsimp only [filledSlices, optSlices]; rw [List.length_map, scanListIncl_length, List.length_map]
  let outLists : Fin m → List (WVec w (kPay + kVal)) := fun u ↦
    ((sortedSlices u).zip (filledSlices u)).filterMap fun p ↦
      if lookupEntryTag p.1 = 1 then
        p.2.map fun val ↦ WVec.append (lookupEntryPay p.1) val
      else none
  have hdec_opt : ∀ l : List (Option (WVec w kVal)),
      decodeStream (kVal + 1) (Nat.succ_pos kVal) (optWVecDec w kVal)
        (l.flatMap (optWVecEnc w kVal)) = l :=
    fun l ↦ decodeStream_flatMap_enc_of_good (kVal + 1) (Nat.succ_pos kVal) (fun _ ↦ True)
      (optWVecEnc w kVal) (optWVecDec w kVal) (optWVecEnc_length w kVal)
      (fun o _ ↦ optWVecDec_optWVecEnc h1 o) l (fun _ _ ↦ trivial)
  have hextract_run : extract.run
      (fun u ↦ packPair w ((filledSlices u).flatMap (optWVecEnc w kVal))
        ((sortedSlices u).flatMap WVec.toList)) 1 =
      fun u ↦ (outLists u).flatMap WVec.toList := by
    funext u; rw [MPCProtocol.run_localStep]
    have hf_lt : ((filledSlices u).flatMap (optWVecEnc w kVal)).length < 2 ^ w := by
      rw [hlen_opt, hfilled_len u]
      have h1' : (kVal + 1) * (sortedSlices u).length ≤
          (2 * kVal + 5) * ((L + 1) * B + 1 + b_sort) :=
        le_trans (Nat.mul_le_mul_left (kVal + 1) (hsort_len u))
          (Nat.mul_le_mul (by omega) (by omega))
      exact lt_of_le_of_lt h1' hsp_w
    rw [unpackPair_packPair hf_lt]; dsimp only []
    rw [hdec_opt, decodeStream_wvec hkTot]
  have hout_len : ∀ u : Fin m, (outLists u).length ≤ b_sort := fun u ↦ by
    dsimp only [outLists]
    refine le_trans (List.length_filterMap_le _ _) ?_
    rw [List.length_zip, hfilled_len u, min_self]; exact hsort_len u
  have hextract_sp : extract.RespectsSpace
      (fun u ↦ packPair w ((filledSlices u).flatMap (optWVecEnc w kVal))
        ((sortedSlices u).flatMap WVec.toList)) 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        rw [packPair_length, hlen_opt, hfilled_len u, length_flatMap_wvec]
        have h1' := hsort_len u
        have h2' : (kVal + 1) * (sortedSlices u).length ≤
            (2 * kVal + 5) * ((L + 1) * B + 1 + b_sort) :=
          le_trans (Nat.mul_le_mul_left (kVal + 1) h1') (Nat.mul_le_mul (by omega) (by omega))
        have h3' : kTot * (sortedSlices u).length ≤ kTot * b_sort :=
          Nat.mul_le_mul_left kTot h1'
        dsimp only [S, kTot] at h2' h3' ⊢; omega)
      (fun u ↦ by
        have hf_lt : ((filledSlices u).flatMap (optWVecEnc w kVal)).length < 2 ^ w := by
          rw [hlen_opt, hfilled_len u]
          exact lt_of_le_of_lt (le_trans (Nat.mul_le_mul_left (kVal + 1) (hsort_len u))
            (Nat.mul_le_mul (by omega) (by omega))) hsp_w
        rw [unpackPair_packPair hf_lt]; dsimp only []
        rw [hdec_opt, decodeStream_wvec hkTot]
        change ((outLists u).flatMap WVec.toList).length ≤ S
        rw [length_flatMap_wvec]
        exact le_trans (Nat.mul_le_mul_left (kPay + kVal) (hout_len u))
          (le_trans (Nat.mul_le_mul_right b_sort (by dsimp only [kTot]; omega)) hS_ge_sort))
  have hRsplit : R = 1 + ((colSortRounds cs.length + 4) + (1 + ((2 * L + 6) + 1))) := by
    dsimp only [R]; omega
  have hrun_full : ∀ u : Fin m,
      (fwMultiLookupWVec kVal kPay hkVal hkPay cs hcs1 B L b b_sort w).run init R u =
        (outLists u).flatMap WVec.toList := by
    intro u
    rw [hRsplit]; unfold fwMultiLookupWVec
    change (mix.seq 1 (sortP.seq (colSortRounds cs.length + 4)
      (prepFill.seq 1 (fillSaved.seq (2 * L + 6) extract)))).run init _ u = _
    rw [MPCProtocol.run_seq, hmix_run, MPCProtocol.run_seq, funext hsort.1,
      MPCProtocol.run_seq, hprep_run, MPCProtocol.run_seq, hfillS_run, hextract_run]
  have houtVecs_eq : ∀ u : Fin m, outVecs u = outLists u := fun u ↦ by
    dsimp only [outVecs]; rw [hrun_full u, decodeStream_wvec (by omega)]
  have hsp_full :
      (fwMultiLookupWVec kVal kPay hkVal hkPay cs hcs1 B L b b_sort w).RespectsSpace init R S := by
    rw [hRsplit]; unfold fwMultiLookupWVec
    change (mix.seq 1 (sortP.seq (colSortRounds cs.length + 4)
      (prepFill.seq 1 (fillSaved.seq (2 * L + 6) extract)))).RespectsSpace init _ S
    refine MPCProtocol.respectsSpace_seq hmix_sp ?_; rw [hmix_run]
    refine MPCProtocol.respectsSpace_seq (MPCProtocol.respectsSpace_mono hsort.2 hS_ge_sort) ?_
    rw [funext hsort.1]
    refine MPCProtocol.respectsSpace_seq hprep_sp ?_; rw [hprep_run]
    refine MPCProtocol.respectsSpace_seq hfillS.2 ?_; rw [hfillS_run]
    exact hextract_sp
  refine ⟨fun u ↦ ⟨by rw [hrun_full u, houtVecs_eq u], by rw [houtVecs_eq u]; exact hout_len u⟩,
    ?_, hsp_full⟩
  -- Permutation correctness via `sorted_lookup_scan_spec`
  have hsorted_len_le : sorted.length ≤ m * b_sort := by
    have hperm : sorted.Perm ((List.finRange m).flatMap xsMix) := List.mergeSort_perm _ _
    rw [hperm.length_eq, List.length_flatMap]
    calc (((List.finRange m).map fun u ↦ (xsMix u).length).sum)
        ≤ ((List.finRange m).map fun _ ↦ b_sort).sum :=
          List.sum_le_sum fun u _ ↦ hxsMix_len u
      _ = m * b_sort := by simp
  have hflat_sorted : (List.finRange m).flatMap sortedSlices = sorted := by
    have h1' := distArray_flatMap_eq hbs hsorted_len_le
      (fun i : Fin sorted.length ↦ sorted[i.val])
    have hofFn : List.ofFn (fun i : Fin sorted.length ↦ sorted[i.val]) = sorted :=
      List.ofFn_getElem
    exact h1'.trans hofFn
  have hflat_filled : (List.finRange m).flatMap filledSlices =
      (scanListIncl lastSomeOp none (sorted.map toOpt)).map Prod.snd := by
    dsimp only [filledSlices]
    rw [← List.map_flatMap, flatMap_scanListIncl lastSomeOp none lastSomeOp_assoc
      lastSomeOp_none_left lastSomeOp_none_right optSlices]
    have hflat_opt : (List.finRange m).flatMap optSlices = sorted.map toOpt := by
      dsimp only [optSlices]; rw [← List.map_flatMap, hflat_sorted]
    rw [hflat_opt]
  have hzip_flat : ∀ l : List (Fin m),
      (l.flatMap fun u ↦ (sortedSlices u).zip (filledSlices u)) =
      (l.flatMap sortedSlices).zip (l.flatMap filledSlices) := by
    intro l
    induction l with
    | nil => rfl
    | cons u t ih =>
      simp only [List.flatMap_cons]
      rw [List.zip_append (hfilled_len u).symm, ih]
  have hflat_out : (List.finRange m).flatMap outVecs =
      (sorted.zip ((scanListIncl lastSomeOp none (sorted.map toOpt)).map Prod.snd)).filterMap
        (fun p ↦ if lookupEntryTag p.1 = 1 then
          p.2.map fun val ↦ WVec.append (lookupEntryPay p.1) val else none) := by
    have h1' : (List.finRange m).flatMap outVecs = (List.finRange m).flatMap outLists :=
      List.flatMap_congr fun u _ ↦ houtVecs_eq u
    rw [h1']
    dsimp only [outLists]
    rw [← List.filterMap_flatMap, hzip_flat, hflat_sorted, hflat_filled]
  have hperm_s : sorted.Perm ((List.finRange m).flatMap xsMix) := List.mergeSort_perm _ _
  have hpw_s : sorted.Pairwise (· ≤ ·) :=
    List.Pairwise.imp (fun h ↦ of_decide_eq_true h)
      (List.pairwise_mergeSort (fun _ _ _ hab hbc ↦ by
        simp only [decide_eq_true_eq] at hab hbc ⊢; exact le_trans hab hbc)
        (fun a c ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total a c) _)
  have hvalid : ∀ v ∈ sorted,
      (∃ i : Fin nT, v = lookupEntry (encodeNatWord w i.val) (encodeNatWord w 0) (T i)
          (WVec.zero w kPay)) ∨
      (∃ (i : Fin nT) (pay : WVec w kPay),
        v = lookupEntry (encodeNatWord w i.val) (encodeNatWord w 1) (WVec.zero w kVal) pay) := by
    intro v hv
    rw [hperm_s.mem_iff, List.mem_flatMap] at hv
    rcases hv with ⟨u, _, hvu⟩
    dsimp only [xsMix] at hvu
    rw [hts_eq u, List.mem_append] at hvu
    rcases hvu with ht | hr
    · rw [distArray_eq_filterMap, List.mem_filterMap] at ht
      rcases ht with ⟨i, _, hi⟩
      split_ifs at hi; simp only [Option.some.injEq] at hi; exact Or.inl ⟨i, hi.symm⟩
    · rcases List.mem_map.mp hr with ⟨⟨i, pay⟩, _, rfl⟩
      exact Or.inr ⟨i, pay, rfl⟩
  have hcover : ∀ i : Fin nT,
      lookupEntry (encodeNatWord w i.val) (encodeNatWord w 0) (T i) (WVec.zero w kPay) ∈ sorted :=
    fun i ↦ by
      rw [hperm_s.mem_iff, List.mem_flatMap]
      have hdiv_lt : i.val / b < m :=
        Nat.div_lt_of_lt_mul (mul_comm m b ▸ lt_of_lt_of_le i.isLt hnT)
      refine ⟨⟨i.val / b, hdiv_lt⟩, List.mem_finRange _, ?_⟩
      dsimp only [xsMix]
      have hts_u := hts_eq ⟨i.val / b, hdiv_lt⟩
      rw [hts_u, List.mem_append]; left
      rw [distArray_eq_filterMap, List.mem_filterMap]
      exact ⟨i, List.mem_finRange i, by simp⟩
  rw [hflat_out, sorted_lookup_scan_spec h1 hnT_w T sorted hpw_s hvalid hcover]
  let extractFn : WVec w kTot → Option (WVec w (kPay + kVal)) := fun v ↦
    if lookupEntryTag v = 1 then match v.toList with
      | idx :: _ => if h : idx.val < nT then
          some (WVec.append (lookupEntryPay v) (T ⟨idx.val, h⟩)) else none
      | _ => none
    else none
  refine (hperm_s.filterMap extractFn).trans ?_
  have hflat_fm : (((List.finRange m).flatMap xsMix).filterMap extractFn) =
      ((List.finRange m).flatMap reqs).map fun p ↦ WVec.append p.2 (T p.1) := by
    rw [List.filterMap_flatMap, List.map_flatMap]
    refine List.flatMap_congr fun u _ ↦ ?_
    dsimp only [xsMix]; rw [hts_eq u, List.filterMap_append]
    have hT_nil : (distArray (m := m) b (fun i : Fin nT ↦
        lookupEntry (encodeNatWord w i.val) (encodeNatWord w 0) (T i) (WVec.zero w kPay))
          u).filterMap extractFn = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro v hv
      rw [distArray_eq_filterMap, List.mem_filterMap] at hv
      rcases hv with ⟨i, _, hi⟩
      split_ifs at hi; simp only [Option.some.injEq] at hi; subst hi
      dsimp only [extractFn]; rw [(lookupEntry_fields ..).1, encodeNatWord_val (by omega)]; rfl
    rw [hT_nil, List.nil_append, List.filterMap_map]
    have hR : ∀ l : List (Fin nT × WVec w kPay),
        l.filterMap (fun p ↦ extractFn (lookupEntry (encodeNatWord w p.1.val) (encodeNatWord w 1)
          (WVec.zero w kVal) p.2)) = l.map fun p ↦ WVec.append p.2 (T p.1) := fun l ↦ by
      induction l with
      | nil => rfl
      | cons p t ih =>
        rw [List.filterMap_cons, List.map_cons]
        have hstep : extractFn (lookupEntry (encodeNatWord w p.1.val) (encodeNatWord w 1)
            (WVec.zero w kVal) p.2) = some (WVec.append p.2 (T p.1)) := by
          dsimp only [extractFn]
          rw [(lookupEntry_fields ..).1, (lookupEntry_fields ..).2.2, encodeNatWord_val h1]
          simp only [↓reduceIte, lookupEntry, encodeNatWord_val (lt_trans p.1.isLt hnT_w),
            p.1.isLt, ↓reduceDIte, Fin.eta]
        rw [hstep, ih]
    exact hR (reqs u)
  rw [hflat_fm]

end FixedWidthMultiLookup

end Papers.arxiv_2404_13486
