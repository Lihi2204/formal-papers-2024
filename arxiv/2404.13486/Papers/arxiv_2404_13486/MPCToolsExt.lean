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

public import Papers.arxiv_2404_13486.MPCFixedScan
public import Papers.arxiv_2404_13486.MPCRoute
public import Papers.arxiv_2404_13486.SubunitMongeOps

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2404_13486.MPCReplicate

/-!
# Section 4 Fixed-Width MPC Primitives and Sub-Permutation Extension Algebra

This module provides reusable Section 4 building blocks shared by `ApplicationsExt.lean`
(`\label{thm:main_ext}`) and `Applications.lean` (`\label{thm:main_lis}`, `\label{cor:main_lcs}`,
`\label{cor:main_semilocal_lis}`, `\label{cor:main_semilocal_lcs}`):

- `fwBroadcastTotalProto`: `O_δ(1)`-round total-sum broadcast over `Fin (2 ^ w)` using
  `fwPrefixScanExclNat`, 1-round routing to machine `0`, and `fwSegmentedFillWVec`;
- `route2bToBPartialProto`: 2-round redistribution of any partial distributed array (`len ≤ m * b`)
  from `distArray (2 * b)` into `distArray b`;
- `subPermNonzeros`, `subPermDistWords`: canonical nonzero-entry list and distributed word-stream
  representation of a sub-permutation matrix `P : Fin n₁ ≃. Fin n₂`;
- `extendLeftSubPerm` and `extendRightSubPerm`: explicit prefix-rank extensions (`main.tex:671`)
  of compacted sub-permutation matrices `A' : Fin kA ≃. Fin n₂` and `B' : Fin n₂ ≃. Fin kB` to
  square permutations on `Fin n₂` satisfying the hypotheses of `boxdot_extendToPerm`.

## Main definitions

- `fwBroadcastTotalProto`, `route2bToBPartialProto`
- `subPermNonzeros`, `subPermDistWords`
- `extendLeftSubPerm`, `extendRightSubPerm`

## Main results

- `fwBroadcastTotal_correct_and_space`
- `route2bToBPartial_correct_and_space`
- `subPermNonzeros_spec`
- `extendLeftSubPerm_spec`, `extendRightSubPerm_spec`
-/

public section

namespace Papers.arxiv_2404_13486

section BroadcastTotal

/-- Single-word vector constructor `WVec w 1`. -/
def wvec1 {w : ℕ} (a : Fin (2 ^ w)) : WVec w 1 := ⟨[a], rfl⟩

/-- Underlying list of `wvec1 a`. -/
theorem wvec1_toList {w : ℕ} (a : Fin (2 ^ w)) : (wvec1 a).toList = [a] := by rfl

/-- Fixed-width total-sum broadcast protocol on `m` machines (`hm : 0 < m`):
given a single word `[encodeNatWord w (val u)]` on each machine `u` (with `∑ val < 2 ^ w`),
outputs `[encodeNatWord w ((List.finRange m).map val).sum]` on every machine `u` in
`4 * L + 11` rounds and `7 * ((L + 1) * B + 2)` word space. -/
def fwBroadcastTotalProto (m B L w : ℕ) (hm : 0 < m) : MPCProtocol m (Fin (2 ^ w)) :=
  let z := encodeNatWord w 0
  let p1 := fwPrefixScanExclNat m B L w
  let p2 : MPCProtocol m (Fin (2 ^ w)) := routeWVecMap (k := 1) fun u mem ↦
    if u.val + 1 = m then
      let v := mem.getD 0 z
      let pref := mem.getD 1 z
      [(⟨0, hm⟩, wvec1 (encodeNatWord w (v.val + pref.val)))]
    else []
  let p3 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    if u.val = 0 then optWVecEnc w 1 (some (wvec1 (mem.getD 0 z)))
    else optWVecEnc w 1 none
  let p4 := fwSegmentedFillWVec 1 m B L w
  let p5 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    match optWVecDec w 1 mem with
    | some (some v) => v.toList
    | _ => [z]
  p1.seq (2 * L + 4) (p2.seq 1 (p3.seq 1 (p4.seq (2 * L + 4) p5)))

/-- Helper: `rangeProd (· + ·) 0 f 0 k` equals the sum of `f v` over `v < k`. -/
private lemma rangeProd_add_eq_sum {m : ℕ} (f : Fin m → ℕ) (k : ℕ) (hk : k ≤ m) :
    rangeProd (· + ·) 0 f 0 k = (((List.finRange m).take k).map f).sum := by
  have h1 := rangeProd_eq_foldl_take (· + ·) 0 Nat.add_assoc Nat.zero_add Nat.add_zero
    (fun u ↦ [f u]) k hk
  have hfold : ∀ (acc : ℕ) (l : List ℕ), l.foldl (· + ·) acc = acc + l.sum := fun acc l ↦ by
    induction l generalizing acc with
    | nil => simp
    | cons a t ih => simp only [List.foldl_cons, List.sum_cons, ih]; omega
  have hfun : (fun v : Fin m ↦ ([f v] : List ℕ).foldl (· + ·) 0) = f := by funext v; simp
  rw [hfun, hfold, Nat.zero_add] at h1
  have hflat : ((List.finRange m).take k).flatMap (fun u ↦ [f u]) =
      ((List.finRange m).take k).map f := by
    induction ((List.finRange m).take k) with | nil => rfl | cons a t ih => simp [ih]
  rw [h1, hflat]

/-- Helper: `rangeProd lastSomeOp none` over a prefix starting with `some x` followed by `none`s
equals `some x`. -/
private lemma rangeProd_lastSome_head {X : Type*} {m : ℕ} (x : X) (k : ℕ) (hk : 1 ≤ k)
    (hkm : k ≤ m) :
    rangeProd lastSomeOp none
      (fun v : Fin m ↦ ([if v.val = 0 then some x else none] : List (Option X)).foldl
        lastSomeOp none) 0 k = some x := by
  have h1 := rangeProd_eq_foldl_take lastSomeOp none lastSomeOp_assoc lastSomeOp_none_left
    lastSomeOp_none_right (fun v : Fin m ↦ [if v.val = 0 then some x else none]) k hkm
  rw [h1]
  have hflat : ((List.finRange m).take k).flatMap
      (fun v : Fin m ↦ [if v.val = 0 then some x else none]) =
      ((List.finRange m).take k).map fun v : Fin m ↦ if v.val = 0 then some x else none := by
    induction ((List.finRange m).take k) with | nil => rfl | cons a t ih => simp [ih]
  rw [hflat]
  have htake : (List.finRange m).take k =
      ⟨0, by omega⟩ :: ((List.finRange m).take k).tail := by
    cases h : (List.finRange m).take k with
    | nil =>
      have hlen := congrArg List.length h
      rw [List.length_take, List.length_finRange, List.length_nil, min_eq_left hkm] at hlen; omega
    | cons a t =>
      have ha : a = ⟨0, by omega⟩ := by
        have h0 := congrArg (fun l ↦ l[0]?) h
        rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem (by simp; omega)] at h0
        simp only [List.getElem_finRange, List.getElem?_cons_zero, Option.some.injEq] at h0
        exact h0.symm
      rw [ha]; rfl
  rw [htake, List.map_cons, List.foldl_cons]
  simp only [↓reduceIte, lastSomeOp_none_left]
  have htail_none : ∀ l : List (Fin m), (∀ v ∈ l, v.val ≠ 0) →
      (l.map fun v : Fin m ↦ if v.val = 0 then some x else none).foldl lastSomeOp (some x) =
        some x := fun l hl ↦ by
    induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [List.map_cons, List.foldl_cons, hl a List.mem_cons_self, ↓reduceIte,
        lastSomeOp_none_right]
      exact ih fun v hv ↦ hl v (List.mem_cons_of_mem a hv)
  refine htail_none _ fun v hv ↦ ?_
  have hnd : ((List.finRange m).take k).Nodup := (List.nodup_finRange m).take
  rw [htake, List.nodup_cons] at hnd
  intro hv0
  have hvEq : v = ⟨0, by omega⟩ := Fin.ext hv0
  exact hnd.1 (hvEq ▸ hv)

/-- Correctness and space bound for `fwBroadcastTotalProto`. -/
theorem fwBroadcastTotal_correct_and_space {m B L w : ℕ}
    (hm : 0 < m) (hB : 0 < B) (hL : 1 ≤ L) (hmL : m ≤ B ^ L)
    (h2 : 2 < 2 ^ w) (hL_w : L < 2 ^ w) (hB_w : B < 2 ^ w)
    (val : Fin m → ℕ) (hsum : ((List.finRange m).map val).sum < 2 ^ w) :
    let init : Fin m → List (Fin (2 ^ w)) := fun u ↦ [encodeNatWord w (val u)]
    let tot := ((List.finRange m).map val).sum
    (∀ u : Fin m,
      (fwBroadcastTotalProto m B L w hm).run init (4 * L + 11) u = [encodeNatWord w tot]) ∧
    (fwBroadcastTotalProto m B L w hm).RespectsSpace init (4 * L + 11) (7 * ((L + 1) * B + 2)) := by
  intro init tot
  let z := encodeNatWord w 0
  let S := 7 * ((L + 1) * B + 2)
  let p1 := fwPrefixScanExclNat m B L w
  let emit2 : Fin m → List (Fin (2 ^ w)) → List (Fin m × WVec w 1) := fun u mem ↦
    if u.val + 1 = m then
      let v := mem.getD 0 z; let pref := mem.getD 1 z
      [(⟨0, hm⟩, wvec1 (encodeNatWord w (v.val + pref.val)))]
    else []
  let p2 := routeWVecMap emit2
  let p3 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    if u.val = 0 then optWVecEnc w 1 (some (wvec1 (mem.getD 0 z))) else optWVecEnc w 1 none
  let p4 := fwSegmentedFillWVec 1 m B L w
  let p5 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    match optWVecDec w 1 mem with
    | some (some v) => v.toList
    | _ => [z]
  have h1 : 1 < 2 ^ w := by omega
  have htot_lt : tot < 2 ^ w := hsum
  have hflat_val : ((List.finRange m).flatMap fun u ↦ [val u]) = (List.finRange m).map val := by
    induction (List.finRange m) with | nil => rfl | cons a t ih => simp [ih]
  have hp1 := fwPrefixScanExclNat_correct_and_space (m := m) (B := B) (L := L) (b := 1) (w := w)
    hB hL hmL h2 hL_w hB_w (fun u ↦ [val u]) (fun _ ↦ le_rfl) (by rwa [hflat_val])
  let pref : Fin m → ℕ := fun u ↦ rangeProd (· + ·) 0 (fun v ↦ ([val v] : List ℕ).sum) 0 u.val
  let st1 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    [encodeNatWord w (val u), encodeNatWord w (pref u)]
  have hp1_run : p1.run init (2 * L + 4) = st1 := funext fun u ↦ by
    have h := hp1.1 u
    simp only [scanListExcl_cons, scanListExcl_nil, List.flatMap_cons, List.flatMap_nil,
      List.append_nil] at h
    exact h
  have hp1_sp : p1.RespectsSpace init (2 * L + 4) S :=
    MPCProtocol.respectsSpace_mono hp1.2 (by dsimp only [S]; omega)
  have hlast_tot : val ⟨m - 1, by omega⟩ + pref ⟨m - 1, by omega⟩ = tot := by
    dsimp only [pref, tot]
    have hsum_eq : (fun v : Fin m ↦ ([val v] : List ℕ).sum) = val := by funext v; simp
    rw [hsum_eq, rangeProd_add_eq_sum val (m - 1) (by omega)]
    have hfr : List.finRange m = (List.finRange m).take (m - 1) ++ [⟨m - 1, by omega⟩] := by
      refine List.ext_getElem (by simp; omega) fun i hi _ ↦ ?_
      have him : i < m := by simpa using hi
      by_cases hlt : i < m - 1
      · have hlen1 : i < ((List.finRange m).take (m - 1)).length := by simp; omega
        simp [List.getElem_append_left hlen1]
      · have heq : i = m - 1 := by omega
        subst heq
        have hlen2 : ((List.finRange m).take (m - 1)).length ≤ m - 1 := by simp
        simp [List.getElem_append_right hlen2]
    conv_rhs => rw [hfr, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    omega
  have hval_lt : val ⟨m - 1, by omega⟩ < 2 ^ w := by omega
  have hpref_lt : pref ⟨m - 1, by omega⟩ < 2 ^ w := by omega
  have hemit2 : ∀ u : Fin m, emit2 u (st1 u) =
      if u.val + 1 = m then [(⟨0, hm⟩, wvec1 (encodeNatWord w tot))] else [] := fun u ↦ by
    dsimp only [emit2, st1]
    split_ifs with hu
    · have hu_eq : u = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp only []; omega)
      rw [hu_eq]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, encodeNatWord_val hval_lt, encodeNatWord_val hpref_lt, hlast_tot]
    · rfl
  let st2 : Fin m → List (Fin (2 ^ w)) := fun v ↦
    if v.val = 0 then [encodeNatWord w tot] else []
  have hrecv2 : ∀ v : Fin m,
      ((List.finRange m).flatMap fun u ↦
        (emit2 u (st1 u)).filterMap fun p ↦ if p.1 = v then some p.2 else none) =
      if v.val = 0 then [wvec1 (encodeNatWord w tot)] else [] := fun v ↦ by
    have h1' : ∀ u : Fin m,
        ((emit2 u (st1 u)).filterMap fun p ↦ if p.1 = v then some p.2 else none) =
        if u = ⟨m - 1, by omega⟩ then
          if v.val = 0 then [wvec1 (encodeNatWord w tot)] else []
        else [] := fun u ↦ by
      rw [hemit2 u]
      by_cases hu : u.val + 1 = m
      · have hu' : u = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp only []; omega)
        simp only [hu, ↓reduceIte]; rw [hu']; simp only [↓reduceIte]
        by_cases hv : v.val = 0
        · have hv' : (⟨0, hm⟩ : Fin m) = v := Fin.ext hv.symm
          simp [hv, hv']
        · have hv' : (⟨0, hm⟩ : Fin m) ≠ v := fun h ↦ hv (congrArg Fin.val h).symm
          simp [hv, hv']
      · have hu' : u ≠ ⟨m - 1, by omega⟩ := fun h ↦ hu (by rw [h]; simp; omega)
        simp [hu, hu']
    simp_rw [h1']
    have hsingle : ∀ (l : List (Fin m)) (t : Fin m) (a : List (WVec w 1)),
        l.Nodup → t ∈ l →
        (l.flatMap fun u ↦ if u = t then a else []) = a := fun l t a hnd ht ↦ by
      induction l with
      | nil => simp at ht
      | cons x xs ih =>
        rw [List.nodup_cons] at hnd
        rw [List.flatMap_cons]
        by_cases hxt : x = t
        · subst hxt; simp only [↓reduceIte]
          have hnil : (xs.flatMap fun u ↦ if u = x then a else []) = [] := by
            rw [List.flatMap_eq_nil_iff]
            intro y hy; simp [show y ≠ x from fun h ↦ hnd.1 (h ▸ hy)]
          rw [hnil, List.append_nil]
        · simp only [hxt, ↓reduceIte, List.nil_append]
          exact ih hnd.2 ((List.mem_cons.mp ht).resolve_left (Ne.symm hxt))
    exact hsingle (List.finRange m) ⟨m - 1, by omega⟩ _
      (List.nodup_finRange m) (List.mem_finRange _)
  have hp2_run : p2.run st1 1 = st2 := funext fun v ↦ by
    rw [routeWVecMap_run, hrecv2 v]; dsimp only [st2]; split_ifs <;> rfl
  have hp2_sp : p2.RespectsSpace st1 1 S :=
    routeWVecMap_respectsSpace emit2 st1 S
      (fun u ↦ by dsimp only [st1, S]; simp; omega)
      (fun u ↦ by rw [hemit2 u]; dsimp only [S]; split_ifs <;> simp; omega)
      (fun v ↦ by rw [hrecv2 v]; dsimp only [S]; split_ifs <;> simp; omega)
  let xs4 : Fin m → List (Option (WVec w 1)) := fun u ↦
    [if u.val = 0 then some (wvec1 (encodeNatWord w tot)) else none]
  let st3 : Fin m → List (Fin (2 ^ w)) := fun u ↦ (xs4 u).flatMap (optWVecEnc w 1)
  have hp3_run : p3.run st2 1 = st3 := funext fun u ↦ by
    rw [MPCProtocol.run_localStep]; dsimp only [st2, st3, xs4]
    by_cases hu : u.val = 0 <;> simp [hu]
  have hp3_sp : p3.RespectsSpace st2 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by dsimp only [st2, S]; split_ifs <;> simp; omega)
      (fun u ↦ by
        have h' := congrFun hp3_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st3, xs4, S]
        rw [List.flatMap_cons, List.flatMap_nil, List.append_nil, optWVecEnc_length]; omega)
  have hp4 := fwSegmentedFillWVec_correct_and_space (k := 1) (m := m) (B := B) (L := L)
    (b := 1) (w := w) hB hL hmL h2 hL_w hB_w xs4 (fun _ ↦ le_rfl)
  let st4 : Fin m → List (Fin (2 ^ w)) := fun _ ↦
    optWVecEnc w 1 (some (wvec1 (encodeNatWord w tot)))
  have hp4_run : p4.run st3 (2 * L + 4) = st4 := funext fun u ↦ by
    have h := hp4.1 u
    dsimp only [st3, st4] at h ⊢
    rw [h]
    by_cases hu : u.val = 0
    · have h0 : rangeProd lastSomeOp none
          (fun v ↦ (xs4 v).foldl lastSomeOp none) 0 u.val = none := by
        rw [hu]; exact rangeProd_empty _ _ _ (le_refl 0)
      rw [h0]; simp only [xs4, hu, ↓reduceIte, scanListIncl_cons, scanListIncl_nil,
        lastSomeOp_none_left, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    · have h1'' : rangeProd lastSomeOp none
          (fun v ↦ (xs4 v).foldl lastSomeOp none) 0 u.val =
          some (wvec1 (encodeNatWord w tot)) :=
        rangeProd_lastSome_head (wvec1 (encodeNatWord w tot)) u.val (by omega) (le_of_lt u.isLt)
      rw [h1'']; simp only [xs4, hu, ↓reduceIte, scanListIncl_cons, scanListIncl_nil,
        lastSomeOp_none_right, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have hp4_sp : p4.RespectsSpace st3 (2 * L + 4) S := hp4.2
  have hp5_run : p5.run st4 1 = fun _ ↦ [encodeNatWord w tot] := funext fun u ↦ by
    rw [MPCProtocol.run_localStep]; dsimp only [st4]
    rw [optWVecDec_optWVecEnc h1]; rfl
  have hp5_sp : p5.RespectsSpace st4 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by dsimp only [st4, S]; rw [optWVecEnc_length]; omega)
      (fun u ↦ by
        have h' := congrFun hp5_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [S]; simp; omega)
  have hR : 4 * L + 11 = (2 * L + 4) + (1 + (1 + ((2 * L + 4) + 1))) := by omega
  refine ⟨fun u ↦ ?_, ?_⟩
  · rw [hR]; unfold fwBroadcastTotalProto
    change (p1.seq (2 * L + 4) (p2.seq 1 (p3.seq 1 (p4.seq (2 * L + 4) p5)))).run init _ u = _
    rw [MPCProtocol.run_seq, hp1_run, MPCProtocol.run_seq, hp2_run, MPCProtocol.run_seq, hp3_run,
      MPCProtocol.run_seq, hp4_run, hp5_run]
  · rw [hR]; unfold fwBroadcastTotalProto
    change (p1.seq (2 * L + 4) (p2.seq 1 (p3.seq 1 (p4.seq (2 * L + 4) p5)))).RespectsSpace
      init _ S
    refine MPCProtocol.respectsSpace_seq hp1_sp ?_; rw [hp1_run]
    refine MPCProtocol.respectsSpace_seq hp2_sp ?_; rw [hp2_run]
    refine MPCProtocol.respectsSpace_seq hp3_sp ?_; rw [hp3_run]
    refine MPCProtocol.respectsSpace_seq hp4_sp ?_; rw [hp4_run]
    exact hp5_sp

end BroadcastTotal

section PartialRedistribute

/-- 2-round fixed-width redistribution from `distArray (2 * b)` to `distArray b` supporting any
partial array of length `len ≤ m * b` (not requiring `len = m * b`). -/
def route2bToBPartialProto (k m b w : ℕ) (hk : 0 < k) : MPCProtocol m (Fin (2 ^ w)) :=
  let z := encodeNatWord w 0
  let r1 : MPCProtocol m (Fin (2 ^ w)) := routeWVecMap (k := k + 1) fun u mem ↦
    let vecs := decodeStream k hk (WVec.ofList? k) mem
    (vecs.zipIdx).filterMap fun p ↦
      let idx := u.val * (2 * b) + p.2
      if hdst : idx / b < m then
        some (⟨idx / b, hdst⟩, WVec.cons (encodeNatWord w (idx % b)) p.1)
      else none
  let r2 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let vecs := decodeStream (k + 1) (Nat.succ_pos k) (WVec.ofList? (k + 1)) mem
    let out := (List.finRange b).filterMap fun off : Fin b ↦
      (vecs.find? fun v ↦ decide ((v.toList.getD 0 z).val = off.val)).bind fun v ↦
        WVec.ofList? k v.toList.tail
    out.flatMap WVec.toList
  r1.seq 1 r2

/-- Correctness and space bound for `route2bToBPartialProto` on any `f : Fin len → WVec w k` with
`len ≤ m * b`. -/
theorem route2bToBPartial_correct_and_space {k m b w len : ℕ}
    (hk : 0 < k) (hb : 0 < b) (hb_w : b < 2 ^ w) (hlen : len ≤ m * b)
    (f : Fin len → WVec w k) :
    let init : Fin m → List (Fin (2 ^ w)) := fun u ↦
      (distArray (2 * b) f u).flatMap WVec.toList
    (∀ u : Fin m, (route2bToBPartialProto k m b w hk).run init 2 u =
      (distArray b f u).flatMap WVec.toList) ∧
    (route2bToBPartialProto k m b w hk).RespectsSpace init 2 (2 * (k + 1) * b) := by
  intro init
  have h2b : 0 < 2 * b := by omega
  let z := encodeNatWord w 0
  let emit : Fin m → List (Fin (2 ^ w)) → List (Fin m × WVec w (k + 1)) := fun u mem ↦
    let vecs := decodeStream k hk (WVec.ofList? k) mem
    (vecs.zipIdx).filterMap fun p ↦
      let idx := u.val * (2 * b) + p.2
      if hdst : idx / b < m then
        some (⟨idx / b, hdst⟩, WVec.cons (encodeNatWord w (idx % b)) p.1)
      else none
  let r1 := routeWVecMap emit
  let r2 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let vecs := decodeStream (k + 1) (Nat.succ_pos k) (WVec.ofList? (k + 1)) mem
    let out := (List.finRange b).filterMap fun off : Fin b ↦
      (vecs.find? fun v ↦ decide ((v.toList.getD 0 z).val = off.val)).bind fun v ↦
        WVec.ofList? k v.toList.tail
    out.flatMap WVec.toList
  have hdiv_lt : ∀ i : Fin len, i.val / b < m := fun i ↦
    Nat.div_lt_of_lt_mul (mul_comm m b ▸ lt_of_lt_of_le i.isLt hlen)
  have hemit_eq : ∀ u : Fin m,
      emit u (init u) = distArray (2 * b) (fun i : Fin len ↦
        (⟨i.val / b, hdiv_lt i⟩, WVec.cons (encodeNatWord w (i.val % b)) (f i))) u := fun u ↦ by
    dsimp only [emit, init]
    rw [decodeStream_wvec hk, distArray_zipIdx h2b f u, distArray_eq_filterMap,
      List.filterMap_filterMap]
    refine List.filterMap_congr fun i _ ↦ ?_
    by_cases h : i.val / (2 * b) = u.val
    · have hidx : u.val * (2 * b) + i.val % (2 * b) = i.val := by
        rw [← h]; exact Nat.div_add_mod' i.val (2 * b)
      simp [h, hidx, hdiv_lt i]
    · simp [h]
  let recv : Fin m → List (WVec w (k + 1)) := fun v ↦
    (List.finRange m).flatMap fun u ↦
      (emit u (init u)).filterMap fun p ↦ if p.1 = v then some p.2 else none
  have hrecv_eq : ∀ v : Fin m, recv v = (List.finRange len).filterMap fun i : Fin len ↦
      if i.val / b = v.val then some (WVec.cons (encodeNatWord w (i.val % b)) (f i)) else none :=
    fun v ↦ by
      dsimp only [recv]; simp_rw [hemit_eq]
      have hlen2 : len ≤ m * (2 * b) :=
        le_trans hlen (Nat.mul_le_mul_left m (by omega))
      rw [← List.filterMap_flatMap, distArray_flatMap_eq h2b hlen2, List.ofFn_eq_map,
        List.filterMap_map]
      refine List.filterMap_congr fun i _ ↦ ?_
      simp [Fin.ext_iff]
  have hrecv_len : ∀ v : Fin m, (recv v).length ≤ b := fun v ↦ by
    rw [hrecv_eq v]
    have h := distArray_length_le hb (fun i : Fin len ↦
      WVec.cons (encodeNatWord w (i.val % b)) (f i)) v
    rwa [distArray_eq_filterMap] at h
  have hr1_run : r1.run init 1 = fun v ↦ (recv v).flatMap WVec.toList :=
    funext fun v ↦ routeWVecMap_run emit init v
  have hr1_sp : r1.RespectsSpace init 1 (2 * (k + 1) * b) :=
    routeWVecMap_respectsSpace emit init (2 * (k + 1) * b)
      (fun u ↦ by
        dsimp only [init]; rw [length_flatMap_wvec]
        have := distArray_length_le h2b f u; nlinarith)
      (fun u ↦ by
        rw [hemit_eq u]
        have := distArray_length_le h2b (fun i : Fin len ↦
          ((⟨i.val / b, hdiv_lt i⟩ : Fin m),
            WVec.cons (encodeNatWord w (i.val % b)) (f i))) u
        nlinarith)
      (fun v ↦ by change (k + 1) * (recv v).length ≤ _; have := hrecv_len v; nlinarith)
  have hr2_run : r2.run (fun v ↦ (recv v).flatMap WVec.toList) 1 =
      fun v ↦ (distArray b f v).flatMap WVec.toList := funext fun v ↦ by
    rw [MPCProtocol.run_localStep, decodeStream_wvec (Nat.succ_pos k)]
    dsimp only []; congr 1
    rw [distArray_eq_finRange_b hb f v]
    refine List.filterMap_congr fun off _ ↦ ?_
    by_cases hlt : v.val * b + off.val < len
    · simp only [hlt, ↓reduceDIte]
      cases hf : (recv v).find? (fun x ↦ decide ((x.toList.getD 0 z).val = off.val)) with
      | none =>
        have hnone := List.find?_eq_none.mp hf
        let i : Fin len := ⟨v.val * b + off.val, hlt⟩
        have hdiv : i.val / b = v.val := by
          dsimp only [i]; rw [mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt off.isLt, add_zero]
        have hmod : i.val % b = off.val := by
          dsimp only [i]; rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt off.isLt]
        have hmem : WVec.cons (encodeNatWord w (i.val % b)) (f i) ∈ recv v := by
          rw [hrecv_eq v, List.mem_filterMap]; exact ⟨i, List.mem_finRange i, by simp [hdiv]⟩
        have hfalse := hnone _ hmem
        simp only [WVec.cons_toList, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
          Option.getD_some, hmod, encodeNatWord_val (lt_trans off.isLt hb_w),
          decide_eq_true_eq] at hfalse
        exact False.elim (hfalse trivial)
      | some x =>
        have hx_mem := List.mem_of_find?_eq_some hf
        have hx_p := List.find?_some hf
        rw [hrecv_eq v, List.mem_filterMap] at hx_mem
        rcases hx_mem with ⟨i, _, hi⟩
        split_ifs at hi with hdiv
        simp only [Option.some.injEq] at hi; subst hi
        simp only [WVec.cons_toList, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
          Option.getD_some, encodeNatWord_val (lt_trans (Nat.mod_lt i.val hb) hb_w),
          decide_eq_true_eq] at hx_p
        have hi_eq : i = ⟨v.val * b + off.val, hlt⟩ := Fin.ext (by
          dsimp only []; rw [← hdiv, ← hx_p]; exact (Nat.div_add_mod' i.val b).symm)
        simp only [WVec.cons_toList, List.tail_cons, Option.bind_some, WVec.ofList?_toList, hi_eq]
    · simp only [hlt, ↓reduceDIte]
      cases hf : (recv v).find? (fun x ↦ decide ((x.toList.getD 0 z).val = off.val)) with
      | none => rfl
      | some x =>
        have hx_mem := List.mem_of_find?_eq_some hf
        have hx_p := List.find?_some hf
        rw [hrecv_eq v, List.mem_filterMap] at hx_mem
        rcases hx_mem with ⟨i, _, hi⟩
        split_ifs at hi with hdiv
        simp only [Option.some.injEq] at hi; subst hi
        simp only [WVec.cons_toList, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
          Option.getD_some, encodeNatWord_val (lt_trans (Nat.mod_lt i.val hb) hb_w),
          decide_eq_true_eq] at hx_p
        have hi_val : i.val = v.val * b + off.val := by
          rw [← hdiv, ← hx_p]; exact (Nat.div_add_mod' i.val b).symm
        exact False.elim (hlt (hi_val ▸ i.isLt))
  have hr2_sp : r2.RespectsSpace (fun v ↦ (recv v).flatMap WVec.toList) 1 (2 * (k + 1) * b) :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun v ↦ by rw [length_flatMap_wvec]; have := hrecv_len v; nlinarith)
      (fun v ↦ by
        have h' := congrFun hr2_run v; rw [MPCProtocol.run_localStep] at h'; rw [h']
        rw [length_flatMap_wvec]; have := distArray_length_le hb f v; nlinarith)
  refine ⟨fun u ↦ ?_, ?_⟩
  · change (r1.seq 1 r2).run init (1 + 1) u = _
    rw [MPCProtocol.run_seq, hr1_run, hr2_run]
  · change (r1.seq 1 r2).RespectsSpace init (1 + 1) _
    refine MPCProtocol.respectsSpace_seq hr1_sp ?_; rw [hr1_run]; exact hr2_sp

end PartialRedistribute

section SubPermAlgebra

/-- Canonical row-sorted list of nonzero `(row, col)` index pairs of a sub-permutation matrix
`P : Fin n₁ ≃. Fin n₂`. -/
def subPermNonzeros {n₁ n₂ : ℕ} (P : Fin n₁ ≃. Fin n₂) : List (Fin n₁ × Fin n₂) :=
  (List.finRange n₁).filterMap fun r ↦ (P r).map fun c ↦ (r, c)

/-- Canonical distributed fixed-width `Fin (2 ^ w)` word representation of `P : Fin n₁ ≃. Fin n₂`
on `m` machines with block size `b`: machine `u` holds `distArray b` of `wvec2 r c` for
`(r, c) ∈ subPermNonzeros P`, flattened to `List (Fin (2 ^ w))`. -/
def subPermDistWords (b w : ℕ) {m n₁ n₂ : ℕ} (P : Fin n₁ ≃. Fin n₂) (u : Fin m) :
    List (Fin (2 ^ w)) :=
  let nz := subPermNonzeros P
  (distArray b (fun i : Fin nz.length ↦
    wvec2 (encodeNatWord w (nz[i.val]).1.val) (encodeNatWord w (nz[i.val]).2.val)) u).flatMap
      WVec.toList

/-- Expansion of `subPermDistWords` into flattened `distArray b` of `wvec2` pairs. -/
theorem subPermDistWords_eq_flatMap (b w : ℕ) {m n₁ n₂ : ℕ} (P : Fin n₁ ≃. Fin n₂) (u : Fin m) :
    subPermDistWords b w P u =
      (distArray b (fun i : Fin (subPermNonzeros P).length ↦
        wvec2 (encodeNatWord w ((subPermNonzeros P)[i.val]).1.val)
          (encodeNatWord w ((subPermNonzeros P)[i.val]).2.val)) u).flatMap WVec.toList := by rfl

/-- Structural specification of `subPermNonzeros P`: exact membership, strict row monotonicity,
distinctness of both rows and columns, and `length ≤ min n₁ n₂`. -/
theorem subPermNonzeros_spec {n₁ n₂ : ℕ} (P : Fin n₁ ≃. Fin n₂) :
    (∀ p : Fin n₁ × Fin n₂, p ∈ subPermNonzeros P ↔ P p.1 = some p.2) ∧
    (subPermNonzeros P).Pairwise (fun p q ↦ p.1 < q.1) ∧
    (subPermNonzeros P).Nodup ∧
    (subPermNonzeros P).length ≤ min n₁ n₂ := by
  have hmem : ∀ p : Fin n₁ × Fin n₂, p ∈ subPermNonzeros P ↔ P p.1 = some p.2 := fun p ↦ by
    unfold subPermNonzeros
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨r, _, hr⟩
      rw [Option.map_eq_some_iff] at hr
      rcases hr with ⟨c, hc, hEq⟩
      cases hEq; exact hc
    · intro h; exact ⟨p.1, List.mem_finRange p.1, by simp [h]⟩
  have hpw : (subPermNonzeros P).Pairwise (fun p q ↦ p.1 < q.1) := by
    unfold subPermNonzeros
    have hfr : (List.finRange n₁).Pairwise (· < ·) :=
      List.pairwise_iff_getElem.mpr fun a b _ _ hab ↦ by simpa using hab
    have haux : ∀ l : List (Fin n₁), l.Pairwise (· < ·) →
        (l.filterMap fun r ↦ (P r).map fun c ↦ (r, c)).Pairwise (fun p q ↦ p.1 < q.1) := by
      intro l hl
      induction l with
      | nil => simp
      | cons r t ih =>
        rw [List.pairwise_cons] at hl
        cases hr : P r with
        | none => simp only [List.filterMap_cons, hr, Option.map_none]; exact ih hl.2
        | some c =>
          simp only [List.filterMap_cons, hr, Option.map_some, List.pairwise_cons]
          refine ⟨fun q hq ↦ ?_, ih hl.2⟩
          rw [List.mem_filterMap] at hq
          rcases hq with ⟨r', hr', hEq⟩
          rw [Option.map_eq_some_iff] at hEq
          rcases hEq with ⟨c', _, rfl⟩
          exact hl.1 r' hr'
    exact haux (List.finRange n₁) hfr
  have hnd : (subPermNonzeros P).Nodup := hpw.imp fun h hEq ↦ ne_of_lt h (congrArg Prod.fst hEq)
  have hlen1 : (subPermNonzeros P).length ≤ n₁ := by
    unfold subPermNonzeros
    exact le_trans (List.length_filterMap_le ..) (by simp)
  have hlen2 : (subPermNonzeros P).length ≤ n₂ := by
    have hinj : ((subPermNonzeros P).map Prod.snd).Nodup := by
      rw [List.nodup_map_iff_inj_on hnd]
      intro p hp q hq hEq
      have hp' := (hmem p).mp hp; have hq' := (hmem q).mp hq
      have hr : p.1 = q.1 := P.inj hp' (hEq ▸ hq')
      exact Prod.ext hr hEq
    have hcard := List.toFinset_card_of_nodup hinj
    rw [List.length_map] at hcard
    rw [← hcard]
    exact le_trans (Finset.card_le_univ _) (by simp)
  exact ⟨hmem, hpw, hnd, le_min hlen1 hlen2⟩

/-- Length of `subPermDistWords b w P u` is at most `2 * b`. -/
theorem subPermDistWords_length_le {b w m n₁ n₂ : ℕ} (hb : 0 < b)
    (P : Fin n₁ ≃. Fin n₂) (u : Fin m) :
    (subPermDistWords b w P u).length ≤ 2 * b := by
  unfold subPermDistWords
  rw [length_flatMap_wvec]
  have := distArray_length_le hb (fun i : Fin (subPermNonzeros P).length ↦
    wvec2 (encodeNatWord w ((subPermNonzeros P)[i.val]).1.val)
      (encodeNatWord w ((subPermNonzeros P)[i.val]).2.val)) u
  omega

/-- Canonical column-sorted list of nonzero `(col, row)` index pairs of `P : Fin n₂ ≃. Fin n₃`. -/
def subPermNonzerosCol {n₂ n₃ : ℕ} (P : Fin n₂ ≃. Fin n₃) : List (Fin n₃ × Fin n₂) :=
  subPermNonzeros P.symm

/-- `subPermNonzerosCol P` equals `subPermNonzeros P.symm`. -/
theorem subPermNonzerosCol_eq_symm {n₂ n₃ : ℕ} (P : Fin n₂ ≃. Fin n₃) :
    subPermNonzerosCol P = subPermNonzeros P.symm := by rfl

/-- Structural specification of `subPermNonzerosCol P`. -/
theorem subPermNonzerosCol_spec {n₂ n₃ : ℕ} (P : Fin n₂ ≃. Fin n₃) :
    (∀ p : Fin n₃ × Fin n₂, p ∈ subPermNonzerosCol P ↔ P p.2 = some p.1) ∧
    (subPermNonzerosCol P).Pairwise (fun p q ↦ p.1 < q.1) ∧
    (subPermNonzerosCol P).Nodup ∧
    (subPermNonzerosCol P).length ≤ min n₃ n₂ := by
  have h := subPermNonzeros_spec P.symm
  refine ⟨fun p ↦ (h.1 p).trans P.eq_some_iff, h.2.1, h.2.2.1, h.2.2.2⟩

/-- Row-compaction order embedding `Fin kA ↪o Fin n₁` and compacted sub-permutation
`Fin kA ≃. Fin n₂` induced by `subPermNonzeros P_A`. -/
def compactLeftEmb {n₁ n₂ : ℕ} (P_A : Fin n₁ ≃. Fin n₂) :
    Fin (subPermNonzeros P_A).length ↪o Fin n₁ :=
  OrderEmbedding.ofStrictMono
    (fun i ↦ ((subPermNonzeros P_A)[i.val]).1)
    (fun a b hab ↦ List.pairwise_iff_getElem.mp (subPermNonzeros_spec P_A).2.1
      a.val b.val a.isLt b.isLt hab)

/-- Compacted sub-permutation `A' : Fin kA ≃. Fin n₂` obtained by dropping all zero rows of `P_A`.
-/
def compactLeftSubPerm {n₁ n₂ : ℕ} (P_A : Fin n₁ ≃. Fin n₂) :
    Fin (subPermNonzeros P_A).length ≃. Fin n₂ where
  toFun i := some ((subPermNonzeros P_A)[i.val]).2
  invFun c := (P_A.symm c).bind fun r ↦
    Fin.find? fun i : Fin (subPermNonzeros P_A).length ↦ decide (compactLeftEmb P_A i = r)
  inv i c := by
    have hsp := subPermNonzeros_spec P_A
    have hmem_i : (subPermNonzeros P_A)[i.val] ∈ subPermNonzeros P_A := List.getElem_mem i.isLt
    have hPi : P_A (compactLeftEmb P_A i) = some ((subPermNonzeros P_A)[i.val]).2 :=
      (hsp.1 _).mp hmem_i
    rw [Option.bind_eq_some_iff]
    constructor
    · rintro ⟨r, hr, hfind⟩
      have hfind_spec := (fin_find?_eq_some_iff_of_unique _ (fun x y hx hy ↦
        (compactLeftEmb P_A).injective
          ((of_decide_eq_true hx).trans (of_decide_eq_true hy).symm)) i).mp hfind
      have hrEq : compactLeftEmb P_A i = r := of_decide_eq_true hfind_spec
      have hPrc : P_A r = some c := P_A.eq_some_iff.mp hr
      rw [← hrEq, hPi] at hPrc
      exact hPrc
    · intro hc
      simp only [Option.some.injEq] at hc
      refine ⟨compactLeftEmb P_A i, P_A.eq_some_iff.mpr (hc ▸ hPi), ?_⟩
      exact (fin_find?_eq_some_iff_of_unique _ (fun x y hx hy ↦
        (compactLeftEmb P_A).injective
          ((of_decide_eq_true hx).trans (of_decide_eq_true hy).symm)) i).mpr (decide_eq_true rfl)

/-- Column-compaction order embedding `Fin kB ↪o Fin n₃` induced by `subPermNonzerosCol P_B`. -/
def compactRightEmb {n₂ n₃ : ℕ} (P_B : Fin n₂ ≃. Fin n₃) :
    Fin (subPermNonzerosCol P_B).length ↪o Fin n₃ :=
  OrderEmbedding.ofStrictMono
    (fun j ↦ ((subPermNonzerosCol P_B)[j.val]).1)
    (fun a b hab ↦ List.pairwise_iff_getElem.mp (subPermNonzerosCol_spec P_B).2.1
      a.val b.val a.isLt b.isLt hab)

/-- Compacted sub-permutation `B' : Fin n₂ ≃. Fin kB` obtained by dropping all zero columns of
`P_B`. -/
def compactRightSubPerm {n₂ n₃ : ℕ} (P_B : Fin n₂ ≃. Fin n₃) :
    Fin n₂ ≃. Fin (subPermNonzerosCol P_B).length :=
  (compactLeftSubPerm P_B.symm).symm

/-- Specification of `compactLeftEmb` and `compactLeftSubPerm` for `boxdot_compact`. -/
theorem compactLeft_spec {n₁ n₂ : ℕ} (P_A : Fin n₁ ≃. Fin n₂) :
    (∀ r : Fin n₁, r ∉ Set.range (compactLeftEmb P_A) → P_A r = none) ∧
    (∀ (i : Fin (subPermNonzeros P_A).length) (c : Fin n₂),
      P_A (compactLeftEmb P_A i) = some c ↔ compactLeftSubPerm P_A i = some c) ∧
    (∀ i : Fin (subPermNonzeros P_A).length,
      compactLeftSubPerm P_A i = some ((subPermNonzeros P_A)[i.val]).2) := by
  have hsp := subPermNonzeros_spec P_A
  refine ⟨fun r hr ↦ ?_, fun i c ↦ ?_, fun _ ↦ rfl⟩
  · cases hPr : P_A r with
    | none => rfl
    | some c =>
      have hmem : (r, c) ∈ subPermNonzeros P_A := (hsp.1 (r, c)).mpr hPr
      rcases List.mem_iff_getElem.mp hmem with ⟨idx, hidx, hEq⟩
      exact False.elim (hr ⟨⟨idx, hidx⟩, congrArg Prod.fst hEq⟩)
  · have hPi : P_A (compactLeftEmb P_A i) = some ((subPermNonzeros P_A)[i.val]).2 :=
      (hsp.1 _).mp (List.getElem_mem i.isLt)
    rw [hPi]; rfl

/-- Specification of `compactRightEmb` and `compactRightSubPerm` for `boxdot_compact`. -/
theorem compactRight_spec {n₂ n₃ : ℕ} (P_B : Fin n₂ ≃. Fin n₃) :
    (∀ c : Fin n₃, c ∉ Set.range (compactRightEmb P_B) → P_B.symm c = none) ∧
    (∀ (r : Fin n₂) (j : Fin (subPermNonzerosCol P_B).length),
      P_B r = some (compactRightEmb P_B j) ↔ compactRightSubPerm P_B r = some j) ∧
    (∀ j : Fin (subPermNonzerosCol P_B).length,
      compactRightSubPerm P_B ((subPermNonzerosCol P_B)[j.val]).2 = some j) := by
  have h := compactLeft_spec P_B.symm
  refine ⟨h.1, fun r j ↦ ?_, fun j ↦ ?_⟩
  · rw [← P_B.eq_some_iff]
    change P_B.symm (compactLeftEmb P_B.symm j) = some r ↔
      (compactLeftSubPerm P_B.symm).symm r = some j
    rw [h.2.1 j r]
    exact (compactLeftSubPerm P_B.symm).eq_some_iff.symm
  · change (compactLeftSubPerm P_B.symm).symm ((subPermNonzeros P_B.symm)[j.val]).2 = some j
    exact (compactLeftSubPerm P_B.symm).eq_some_iff.mpr (h.2.2 j)

/-- Exclusive prefix rank of `x : Fin n` among elements NOT in `S : Finset (Fin n)`. -/
def freePrefixRank {n : ℕ} (S : Finset (Fin n)) (x : Fin n) : ℕ :=
  (Finset.univ.filter fun y : Fin n ↦ y.val < x.val ∧ y ∉ S).card

/-- Cardinality characterization of `freePrefixRank`. -/
theorem freePrefixRank_eq_card {n : ℕ} (S : Finset (Fin n)) (x : Fin n) :
    freePrefixRank S x = (Finset.univ.filter fun y : Fin n ↦ y.val < x.val ∧ y ∉ S).card := by rfl

/-- Number of elements not in `S` equals `n - S.card`. -/
theorem card_not_mem_fin {n : ℕ} (S : Finset (Fin n)) :
    (Finset.univ.filter fun y : Fin n ↦ y ∉ S).card = n - S.card := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (· ∈ S)
  have h1 : (Finset.univ.filter fun y : Fin n ↦ y ∈ S).card = S.card := by
    congr 1; ext y; simp
  rw [h1, Finset.card_univ, Fintype.card_fin] at h; omega

/-- `freePrefixRank S` is strictly monotone on `Sᶜ` and maps `Sᶜ` bijectively onto
`Fin (n - S.card)`. -/
theorem freePrefixRank_spec {n : ℕ} (S : Finset (Fin n)) :
    (∀ x : Fin n, x ∉ S → freePrefixRank S x < n - S.card) ∧
    (∀ x y : Fin n, x ∉ S → y ∉ S → x < y → freePrefixRank S x < freePrefixRank S y) ∧
    (∀ q < n - S.card, ∃! x : Fin n, x ∉ S ∧ freePrefixRank S x = q) := by
  have hlt : ∀ x : Fin n, x ∉ S → freePrefixRank S x < n - S.card := fun x hx ↦ by
    rw [← card_not_mem_fin S]; unfold freePrefixRank
    refine Finset.card_lt_card ⟨fun y hy ↦ ?_, fun hsub ↦ ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; exact hy.2
    · have := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this; omega
  have hmono : ∀ x y : Fin n, x ∉ S → y ∉ S → x < y →
      freePrefixRank S x < freePrefixRank S y := fun x y hx _ hxy ↦ by
    unfold freePrefixRank
    refine Finset.card_lt_card ⟨fun z hz ↦ ?_, fun hsub ↦ ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact ⟨lt_trans hz.1 hxy, hz.2⟩
    · have := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxy, hx⟩)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this; omega
  have hinj : ∀ x y : Fin n, x ∉ S → y ∉ S → freePrefixRank S x = freePrefixRank S y → x = y := by
    intro x y hx hy hEq
    rcases lt_trichotomy x y with h | rfl | h
    · exact False.elim (ne_of_lt (hmono x y hx hy h) hEq)
    · rfl
    · exact False.elim (ne_of_gt (hmono y x hy hx h) hEq)
  have hbij : ∀ q < n - S.card, ∃! x : Fin n, x ∉ S ∧ freePrefixRank S x = q := by
    let compl := Finset.univ.filter fun y : Fin n ↦ y ∉ S
    let f : Fin n → ℕ := freePrefixRank S
    have himg_sub : compl.image f ⊆ Finset.range (n - S.card) := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨x, hx, rfl⟩
      exact Finset.mem_range.mpr (hlt x (Finset.mem_filter.mp hx).2)
    have hcard_img : (compl.image f).card = n - S.card := by
      rw [Finset.card_image_of_injOn (fun x hx y hy hEq ↦
        hinj x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 hEq),
        card_not_mem_fin S]
    have himg_eq : compl.image f = Finset.range (n - S.card) :=
      Finset.eq_of_subset_of_card_le himg_sub (by rw [hcard_img, Finset.card_range])
    intro q hq
    have hq' : q ∈ compl.image f := himg_eq ▸ Finset.mem_range.mpr hq
    rcases Finset.mem_image.mp hq' with ⟨x, hx, hfx⟩
    exact ⟨x, ⟨(Finset.mem_filter.mp hx).2, hfx⟩, fun y ⟨hy, hfy⟩ ↦
      hinj y x hy (Finset.mem_filter.mp hx).2 (hfy.trans hfx.symm)⟩
  exact ⟨hlt, hmono, hbij⟩

/-- Helper: cardinality of the image of a totally defined partial bijection `Fin a ≃. Fin b`
equals `a`. -/
private lemma card_filter_symm_isSome {a b : ℕ} (f : Fin a ≃. Fin b)
    (hf : ∀ i : Fin a, ∃ c : Fin b, f i = some c) :
    (Finset.univ.filter fun c : Fin b ↦ (f.symm c).isSome).card = a := by
  trans (Finset.univ : Finset (Fin a)).card
  · refine Finset.card_bij (fun c hc ↦ (f.symm c).get (Finset.mem_filter.mp hc).2)
      (fun _ _ ↦ Finset.mem_univ _) (fun c₁ hc₁ c₂ hc₂ hEq ↦ ?_) (fun i _ ↦ ?_)
    · have h1 : f.symm c₁ = some ((f.symm c₁).get (Finset.mem_filter.mp hc₁).2) :=
        (Option.some_get _).symm
      have h2 : f.symm c₂ = some ((f.symm c₂).get (Finset.mem_filter.mp hc₂).2) :=
        (Option.some_get _).symm
      rw [hEq] at h1; exact f.symm.inj h1 h2
    · rcases hf i with ⟨c, hc⟩
      have hsym : f.symm c = some i := f.eq_some_iff.mpr hc
      exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, by simp [hsym]⟩, by simp [hsym]⟩
  · simp

/-- Explicit prefix-rank permutation extension of `A' : Fin kA ≃. Fin n₂` (with all rows nonzero,
i.e. `∀ i, ∃ c, A' i = some c`) to `Equiv.Perm (Fin n₂)` (`main.tex:671`):
- rows `0 .. n₂ - kA - 1` map in increasing order to the unoccupied columns of `A'`;
- rows `(n₂ - kA) + i` (`i : Fin kA`) map to `A' i`. -/
noncomputable def extendLeftSubPerm {kA n₂ : ℕ} (A' : Fin kA ≃. Fin n₂)
    (hA_tot : ∀ i : Fin kA, ∃ c : Fin n₂, A' i = some c) : Equiv.Perm (Fin n₂) := by
  classical
  let occ : Finset (Fin n₂) := Finset.univ.filter fun c : Fin n₂ ↦ (A'.symm c).isSome
  have hocc_card : occ.card = kA := card_filter_symm_isSome A' hA_tot
  have hkA_le : kA ≤ n₂ := by
    rw [← hocc_card]; exact le_trans (Finset.card_le_univ _) (by simp)
  have hspec : (∀ x : Fin n₂, x ∉ occ → freePrefixRank occ x < n₂ - kA) ∧
      (∀ q < n₂ - kA, ∃! x : Fin n₂, x ∉ occ ∧ freePrefixRank occ x = q) := by
    have hs := freePrefixRank_spec occ; rw [hocc_card] at hs; exact ⟨hs.1, hs.2.2⟩
  let toF : Fin n₂ → Fin n₂ := fun r ↦
    if hr : r.val < n₂ - kA then
      Classical.choose (hspec.2 r.val hr).exists
    else
      Classical.choose (hA_tot ⟨r.val - (n₂ - kA), by omega⟩)
  let invF : Fin n₂ → Fin n₂ := fun c ↦
    match h : A'.symm c with
    | some i => ⟨i.val + (n₂ - kA), by omega⟩
    | none => ⟨freePrefixRank occ c, by
        have hc_not : c ∉ occ := by simp [occ, h]
        have := hspec.1 c hc_not; omega⟩
  refine ⟨toF, invF, ?_, ?_⟩
  · intro r
    by_cases hr : r.val < n₂ - kA
    · have hto : toF r = Classical.choose (hspec.2 r.val hr).exists := by
        dsimp only [toF]; simp only [hr, ↓reduceDIte]
      rw [hto]
      set x := Classical.choose (hspec.2 r.val hr).exists
      have hx_spec : x ∉ occ ∧ freePrefixRank occ x = r.val :=
        Classical.choose_spec (hspec.2 r.val hr).exists
      have hnone : A'.symm x = none := by
        have hnot := hx_spec.1
        simp only [occ, Finset.mem_filter, Finset.mem_univ, true_and,
          Option.isSome_iff_ne_none, ne_eq, not_not] at hnot
        exact hnot
      dsimp only [invF]
      split
      · next i heq => rw [hnone] at heq; cases heq
      · exact Fin.ext hx_spec.2
    · have hto : toF r = Classical.choose (hA_tot ⟨r.val - (n₂ - kA), by omega⟩) := by
        dsimp only [toF]; simp only [hr, ↓reduceDIte]
      rw [hto]
      set x := Classical.choose (hA_tot ⟨r.val - (n₂ - kA), by omega⟩)
      have hx_spec : A' ⟨r.val - (n₂ - kA), by omega⟩ = some x :=
        Classical.choose_spec (hA_tot ⟨r.val - (n₂ - kA), by omega⟩)
      have hsym : A'.symm x = some ⟨r.val - (n₂ - kA), by omega⟩ := A'.eq_some_iff.mpr hx_spec
      dsimp only [invF]
      split
      · next i heq =>
        rw [hsym] at heq; cases heq; exact Fin.ext (by dsimp only []; omega)
      · next heq => rw [hsym] at heq; cases heq
  · intro c
    dsimp only [toF, invF]
    split
    · next i hsym =>
      have hge : ¬ i.val + (n₂ - kA) < n₂ - kA := by omega
      simp only [hge, ↓reduceDIte]
      have hi_eq : (⟨i.val + (n₂ - kA) - (n₂ - kA), by omega⟩ : Fin kA) = i :=
        Fin.ext (by simp)
      have hc1 : A' ⟨i.val + (n₂ - kA) - (n₂ - kA), by omega⟩ = some c := by
        rw [hi_eq]; exact A'.eq_some_iff.mp hsym
      have hc2 := Classical.choose_spec (hA_tot ⟨i.val + (n₂ - kA) - (n₂ - kA), by omega⟩)
      exact Option.some.inj (hc2.symm.trans hc1)
    · next hsym =>
      have hc_not : c ∉ occ := by simp [occ, hsym]
      have hlt : freePrefixRank occ c < n₂ - kA := hspec.1 c hc_not
      simp only [hlt, ↓reduceDIte]
      have hch := Classical.choose_spec (hspec.2 (freePrefixRank occ c) hlt).exists
      exact (hspec.2 (freePrefixRank occ c) hlt).unique hch ⟨hc_not, rfl⟩

/-- Specification of `extendLeftSubPerm`: gives the exact inverse formula (matching `main.tex:671`'s
free-column prefix rank) and the extension property `hExtA` for `boxdot_extendToPerm`. -/
theorem extendLeftSubPerm_spec {kA n₂ : ℕ} (A' : Fin kA ≃. Fin n₂)
    (hA_tot : ∀ i : Fin kA, ∃ c : Fin n₂, A' i = some c) :
    let occ : Finset (Fin n₂) := Finset.univ.filter fun c : Fin n₂ ↦ (A'.symm c).isSome
    kA ≤ n₂ ∧
    (∀ (i : Fin kA) (c : Fin n₂),
      extendLeftSubPerm A' hA_tot ⟨i.val + (n₂ - kA), by
        have hcard := card_filter_symm_isSome A' hA_tot
        have hle : (Finset.univ.filter fun c : Fin n₂ ↦ (A'.symm c).isSome).card ≤ n₂ :=
          le_trans (Finset.card_le_univ _) (by simp)
        omega⟩ = c ↔ A' i = some c) ∧
    (∀ c : Fin n₂, A'.symm c = none →
      ((extendLeftSubPerm A' hA_tot).symm c).val = freePrefixRank occ c) := by
  classical
  intro occ
  have hcard : occ.card = kA := card_filter_symm_isSome A' hA_tot
  have hkA_le : kA ≤ n₂ := by
    rw [← hcard]; exact le_trans (Finset.card_le_univ _) (by simp)
  have hsym_val : ∀ c : Fin n₂,
      ((extendLeftSubPerm A' hA_tot).symm c).val =
        match A'.symm c with
        | some j => j.val + (n₂ - kA)
        | none => freePrefixRank occ c := fun c ↦ by
    unfold extendLeftSubPerm
    change (match h : A'.symm c with
      | some j => (⟨j.val + (n₂ - kA), _⟩ : Fin n₂)
      | none => (⟨freePrefixRank occ c, _⟩ : Fin n₂)).val = _
    split <;> simp [*]
  refine ⟨hkA_le, fun i c ↦ ?_, fun c hc ↦ by rw [hsym_val c, hc]⟩
  constructor
  · intro h
    have hsym : (extendLeftSubPerm A' hA_tot).symm c = ⟨i.val + (n₂ - kA), by omega⟩ :=
      (extendLeftSubPerm A' hA_tot).symm_apply_eq.mpr h.symm
    have hv := congrArg Fin.val hsym
    dsimp only [] at hv
    rw [hsym_val c] at hv
    cases hA : A'.symm c with
    | none =>
      simp only [hA] at hv
      have hlt : freePrefixRank occ c < n₂ - kA := hcard ▸ (freePrefixRank_spec occ).1 c
        (by simp [occ, hA])
      omega
    | some j =>
      rw [hA] at hv
      change j.val + (n₂ - kA) = i.val + (n₂ - kA) at hv
      have hji : j = i := Fin.ext (by omega)
      rw [hji] at hA; exact A'.eq_some_iff.mp hA
  · intro h
    have hsym : A'.symm c = some i := A'.eq_some_iff.mpr h
    have hinv : (⟨i.val + (n₂ - kA), by omega⟩ : Fin n₂) =
        (extendLeftSubPerm A' hA_tot).symm c :=
      Fin.ext (by rw [hsym_val c, hsym])
    exact (Equiv.eq_symm_apply (extendLeftSubPerm A' hA_tot)).mp hinv

/-- Explicit prefix-rank permutation extension of `B' : Fin n₂ ≃. Fin kB` (with all columns nonzero,
i.e. `∀ j, ∃ r, B' r = some j`) to `Equiv.Perm (Fin n₂)` (transpose of `main.tex:671`):
- occupied row `r` (`B' r = some j`) maps to `j < kB`;
- empty row `r` (`B' r = none`) maps to `kB + freePrefixRank occ r`. -/
noncomputable def extendRightSubPerm {n₂ kB : ℕ} (B' : Fin n₂ ≃. Fin kB)
    (hB_tot : ∀ j : Fin kB, ∃ r : Fin n₂, B' r = some j) : Equiv.Perm (Fin n₂) := by
  classical
  let occ : Finset (Fin n₂) := Finset.univ.filter fun r : Fin n₂ ↦ (B' r).isSome
  have hocc_card : occ.card = kB :=
    card_filter_symm_isSome B'.symm (fun j ↦ by
      rcases hB_tot j with ⟨r, hr⟩; exact ⟨r, B'.eq_some_iff.mpr hr⟩)
  have hkB_le : kB ≤ n₂ := by
    rw [← hocc_card]; exact le_trans (Finset.card_le_univ _) (by simp)
  have hspec : (∀ x : Fin n₂, x ∉ occ → freePrefixRank occ x < n₂ - kB) ∧
      (∀ q < n₂ - kB, ∃! x : Fin n₂, x ∉ occ ∧ freePrefixRank occ x = q) := by
    have hs := freePrefixRank_spec occ; rw [hocc_card] at hs; exact ⟨hs.1, hs.2.2⟩
  let toF : Fin n₂ → Fin n₂ := fun r ↦
    match h : B' r with
    | some j => ⟨j.val, by omega⟩
    | none => ⟨kB + freePrefixRank occ r, by
        have hr_not : r ∉ occ := by simp [occ, h]
        have := hspec.1 r hr_not; omega⟩
  let invF : Fin n₂ → Fin n₂ := fun c ↦
    if hc : c.val < kB then
      Classical.choose (hB_tot ⟨c.val, hc⟩)
    else
      Classical.choose (hspec.2 (c.val - kB) (by omega)).exists
  refine ⟨toF, invF, ?_, ?_⟩
  · intro r
    dsimp only [toF, invF]
    split
    · next j hBr =>
      simp only [j.isLt, ↓reduceDIte]
      have hch : B' (Classical.choose (hB_tot j)) = some j := Classical.choose_spec (hB_tot j)
      exact B'.inj hch hBr
    · next hBr =>
      have hr_not : r ∉ occ := by simp [occ, hBr]
      have hge : ¬ kB + freePrefixRank occ r < kB := by omega
      simp only [hge, ↓reduceDIte]
      have hr_lt : freePrefixRank occ r < n₂ - kB := hspec.1 r hr_not
      have hsub : kB + freePrefixRank occ r - kB = freePrefixRank occ r := by omega
      have hch := Classical.choose_spec
        (hspec.2 (kB + freePrefixRank occ r - kB) (by omega)).exists
      exact (hspec.2 (freePrefixRank occ r) hr_lt).unique (by simpa [hsub] using hch)
        ⟨hr_not, rfl⟩
  · intro c
    by_cases hc : c.val < kB
    · have hinv : invF c = Classical.choose (hB_tot ⟨c.val, hc⟩) := by
        dsimp only [invF]; simp only [hc, ↓reduceDIte]
      rw [hinv]
      set r := Classical.choose (hB_tot ⟨c.val, hc⟩)
      have hch : B' r = some ⟨c.val, hc⟩ := Classical.choose_spec (hB_tot ⟨c.val, hc⟩)
      dsimp only [toF]
      split
      · next j heq => rw [hch] at heq; cases heq; exact Fin.ext rfl
      · next heq => rw [hch] at heq; cases heq
    · have hinv : invF c = Classical.choose (hspec.2 (c.val - kB) (by omega)).exists := by
        dsimp only [invF]; simp only [hc, ↓reduceDIte]
      rw [hinv]
      set r := Classical.choose (hspec.2 (c.val - kB) (by omega)).exists
      have hr_spec : r ∉ occ ∧ freePrefixRank occ r = c.val - kB :=
        Classical.choose_spec (hspec.2 (c.val - kB) (by omega)).exists
      have hnone : B' r = none := by
        have hnot := hr_spec.1
        simp only [occ, Finset.mem_filter, Finset.mem_univ, true_and,
          Option.isSome_iff_ne_none, ne_eq, not_not] at hnot
        exact hnot
      dsimp only [toF]
      split
      · next j heq => rw [hnone] at heq; cases heq
      · exact Fin.ext (by dsimp only []; rw [hr_spec.2]; omega)

/-- Specification of `extendRightSubPerm`: gives the exact pointwise formula (matching the
transpose of `main.tex:671`) and the extension property `hExtB` for `boxdot_extendToPerm`. -/
theorem extendRightSubPerm_spec {n₂ kB : ℕ} (B' : Fin n₂ ≃. Fin kB)
    (hB_tot : ∀ j : Fin kB, ∃ r : Fin n₂, B' r = some j) :
    let occ : Finset (Fin n₂) := Finset.univ.filter fun r : Fin n₂ ↦ (B' r).isSome
    kB ≤ n₂ ∧
    (∀ r : Fin n₂,
      (extendRightSubPerm B' hB_tot r).val =
        match B' r with
        | some j => j.val
        | none => kB + freePrefixRank occ r) ∧
    (∀ (r : Fin n₂) (j : Fin kB),
      extendRightSubPerm B' hB_tot r = ⟨j.val, by
        have hcard : (Finset.univ.filter fun r : Fin n₂ ↦ (B' r).isSome).card = kB :=
          card_filter_symm_isSome B'.symm (fun j ↦ by
            rcases hB_tot j with ⟨r, hr⟩; exact ⟨r, B'.eq_some_iff.mpr hr⟩)
        have hle := Finset.card_le_univ (Finset.univ.filter fun r : Fin n₂ ↦ (B' r).isSome)
        simp at hle; omega⟩ ↔ B' r = some j) := by
  classical
  intro occ
  have hcard : occ.card = kB :=
    card_filter_symm_isSome B'.symm (fun j ↦ by
      rcases hB_tot j with ⟨r, hr⟩; exact ⟨r, B'.eq_some_iff.mpr hr⟩)
  have hkB_le : kB ≤ n₂ := by
    rw [← hcard]; exact le_trans (Finset.card_le_univ _) (by simp)
  have hval : ∀ r : Fin n₂, (extendRightSubPerm B' hB_tot r).val =
      match B' r with | some j => j.val | none => kB + freePrefixRank occ r := fun r ↦ by
    unfold extendRightSubPerm
    change (match h : B' r with
      | some j => (⟨j.val, _⟩ : Fin n₂)
      | none => (⟨kB + freePrefixRank occ r, _⟩ : Fin n₂)).val = _
    split <;> simp [*]
  refine ⟨hkB_le, hval, fun r j ↦ ?_⟩
  constructor
  · intro h
    have hv := congrArg Fin.val h
    dsimp only [] at hv
    rw [hval r] at hv
    cases hBr : B' r with
    | none =>
      rw [hBr] at hv
      change kB + freePrefixRank occ r = j.val at hv
      have hj : j.val < kB := j.isLt; omega
    | some j' => simp only [hBr] at hv; exact congrArg some (Fin.ext hv)
  · intro h
    apply Fin.ext; rw [hval r, h]

end SubPermAlgebra

end Papers.arxiv_2404_13486
