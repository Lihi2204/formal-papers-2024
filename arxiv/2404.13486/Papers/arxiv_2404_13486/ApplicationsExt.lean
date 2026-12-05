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

public import Papers.arxiv_2404_13486.SubPermRecover
public import Papers.arxiv_2404_13486.UnitMongeMPC

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2404_13486.UnitMongeStepEnumCols

/-!
# Subunit-Monge (Sub-Permutation) Matrix Multiplication in `O(1)` MPC Rounds

This module composes fixed-width sorting (`fwSortWVec`), parallel total broadcasts
(`fwBroadcastTotalProto`), prefix-rank permutation extensions (`buildLeftExtProto`,
`buildRightExtProto`), constant-round square unit-Monge multiplication (`unitMongePadProto`), and
submatrix product recovery (`recoverSubPermBoxdotProto`) to prove Theorem `thm:main_ext`
(`main.tex:224-227, 643-674`) of Jaehyun Koo, *An Optimal MPC Algorithm for Subunit-Monge Matrix
Multiplication, with Applications to LIS* (`arXiv:2404.13486`).

## Main definitions

- `subPermBoxdotRounds`, `subPermBoxdotSpace`: exact round and local space bounds.
- `subPermBoxdotCoreProto`: deterministic fixed-width MPC protocol for arbitrary rectangular
  sub-permutation multiplication `P_A ⊞ P_B`.
- `subPermConstRounds`, `subPermConstSpace`, `subPermWordCoeff`: `O_δ(1)` scaling constants.

## Main results

- `subPermBoxdotCore_correct_and_space`: exact correctness and local space bound for
  `subPermBoxdotCoreProto` on any valid distributed nonzero-entry input (`IsSubPermInput`).
- `thm_main_ext`: formalization of `\label{thm:main_ext}` (`main.tex:224-227, 643-674`).
-/

public section

namespace Papers.arxiv_2404_13486

section SubPermBoxdotCore

/-- Round complexity of `subPermBoxdotCoreProto` at tree depth `L`, search-tree depth `T`, and
recursion depth `d`. -/
def subPermBoxdotRounds (L T d : ℕ) : ℕ :=
  3 * colSortRounds d + 12 * L + unitMongeRecRounds L T d + 88

/-- Local space bound of `subPermBoxdotCoreProto` at fanout `B`, depth `L`, block size `b`, and
recursion depth `d`. -/
def subPermBoxdotSpace (B L b d : ℕ) : ℕ :=
  2 * (unitMongeRecSpace B L b d + subPermExtSpace B L b + 12 * b + 16) + 40 * b + 32

/-- Deterministic fixed-width MPC protocol computing the implicit subunit-Monge product
`subPermDistWords b w (boxdot P_A P_B)` from arbitrary distributed nonzero-entry representations
`packPair w xsA_w xsB_w` (`\label{thm:main_ext}`, `main.tex:643-674`). -/
noncomputable def subPermBoxdotCoreProto (n₂ H G qG b T B L w : ℕ) (cs : List ℕ)
    (hcs2 : ∀ c ∈ cs, 2 ≤ c) : MPCProtocol cs.prod (Fin (2 ^ w)) :=
  let m := cs.prod
  let z := encodeNatWord w 0
  let hcs1 : ∀ c ∈ cs, 1 ≤ c := fun c hc ↦ le_trans (by omega) (hcs2 c hc)
  let hm_pos : 0 < m := prod_pos_of_ge_one cs hcs1
  let rSort := colSortRounds cs.length + 4
  let rBcast := 4 * L + 11
  let rLeft := 2 * L + 12
  let rRight := 2 * L + 9
  let rUnit := unitMongeRecRounds L T cs.length + 2
  let q1 := (fwSortWVec 2 (2 * b) w (by decide) cs hcs1).withSaved rSort
  let q2 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (sAW, xsBW) := unpackPair mem
    let bVecs := decodeStream 2 (by decide) (WVec.ofList? 2) xsBW
    let swapped := (bVecs.map fun v ↦
      wvec2 (v.toList.getD 1 z) (v.toList.getD 0 z)).flatMap WVec.toList
    packPair w swapped sAW
  let q3 := (fwSortWVec 2 (2 * b) w (by decide) cs hcs1).withSaved rSort
  let q4 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (sBW, sAW) := unpackPair mem
    let cntA := sAW.length / 2
    packPair w [encodeNatWord w cntA] (packPair w sAW sBW)
  let q5 := (fwBroadcastTotalProto m B L w hm_pos).withSaved rBcast
  let q6 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (kAW, rest) := unpackPair mem
    let (_, sBW) := unpackPair rest
    let cntB := sBW.length / 2
    packPair w [encodeNatWord w cntB] (packPair w kAW rest)
  let q7 := (fwBroadcastTotalProto m B L w hm_pos).withSaved rBcast
  let q8 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (kBW, rest1) := unpackPair mem
    let (kAW, rest2) := unpackPair rest1
    let (sAW, _) := unpackPair rest2
    let kAB := [kAW.getD 0 z, kBW.getD 0 z]
    packPair w (packPair w kAW sAW) (packPair w kAB rest2)
  let q9 := (buildLeftExtProto n₂ m b B L w).withSaved rLeft
  let q10 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (sigA, rest1) := unpackPair mem
    let (kAB, rest2) := unpackPair rest1
    let (_, sBW) := unpackPair rest2
    packPair w (packPair w [kAB.getD 1 z] sBW) (packPair w sigA rest1)
  let q11 := (buildRightExtProto n₂ m b B L w).withSaved rRight
  let q12 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (sigB, rest1) := unpackPair mem
    let (sigA, rest2) := unpackPair rest1
    packPair w (sigA ++ sigB) rest2
  let q13 := (unitMongePadProto n₂ H G qG b T B L w cs hcs2).withSaved rUnit
  let q14 := recoverSubPermBoxdotProto n₂ b w cs hcs1
  q1.seq (rSort + 2) (q2.seq 1 (q3.seq (rSort + 2) (q4.seq 1 (q5.seq (rBcast + 2)
    (q6.seq 1 (q7.seq (rBcast + 2) (q8.seq 1 (q9.seq (rLeft + 2)
      (q10.seq 1 (q11.seq (rRight + 2) (q12.seq 1 (q13.seq (rUnit + 2) q14))))))))))))

private lemma length_distArray_sum {m b n : ℕ} {X : Type*} (hb : 0 < b) (hnm : n ≤ m * b)
    (f : Fin n → X) :
    ((List.finRange m).map fun u ↦ (distArray b f u).length).sum = n := by
  have h1 : ((List.finRange m).flatMap (distArray b f)).length = n := by
    rw [distArray_flatMap_eq hb hnm, List.length_ofFn]
  rwa [List.length_flatMap] at h1

private lemma swap_subPermNonzeros_perm {n₂ n₃ w : ℕ} (hn₂_w : n₂ < 2 ^ w) (hn₃_w : n₃ < 2 ^ w)
    (P_B : Fin n₂ ≃. Fin n₃) :
    let z := encodeNatWord w 0
    (((subPermNonzeros P_B).map fun p ↦
        wvec2 (encodeNatWord w p.1.val) (encodeNatWord w p.2.val)).map
      fun v ↦ wvec2 (v.toList.getD 1 z) (v.toList.getD 0 z)).Perm
    ((subPermNonzerosCol P_B).map fun p ↦
      wvec2 (encodeNatWord w p.1.val) (encodeNatWord w p.2.val)) := by
  intro z
  rw [List.map_map]
  have hsimp : ((subPermNonzeros P_B).map
      ((fun v : WVec w 2 ↦ wvec2 (v.toList.getD 1 z) (v.toList.getD 0 z)) ∘
        fun p : Fin n₂ × Fin n₃ ↦ wvec2 (encodeNatWord w p.1.val) (encodeNatWord w p.2.val))) =
      (subPermNonzeros P_B).map fun p ↦
        wvec2 (encodeNatWord w p.2.val) (encodeNatWord w p.1.val) := by
    refine List.map_congr_left fun p _ ↦ ?_
    simp only [Function.comp_apply, wvec2_getD_0, wvec2_getD_1]
  rw [hsimp]
  have hnd1 : ((subPermNonzeros P_B).map fun p ↦
      wvec2 (encodeNatWord w p.2.val) (encodeNatWord w p.1.val)).Nodup := by
    rw [List.nodup_map_iff_inj_on (subPermNonzeros_spec P_B).2.2.1]
    intro p _ q _ hEq
    have h0 := congrArg (fun x : WVec w 2 ↦ (x.toList.getD 0 z).val) hEq
    have h1' := congrArg (fun x : WVec w 2 ↦ (x.toList.getD 1 z).val) hEq
    rw [wvec2_getD_0, wvec2_getD_0, encodeNatWord_val (lt_trans p.2.isLt hn₃_w),
      encodeNatWord_val (lt_trans q.2.isLt hn₃_w)] at h0
    rw [wvec2_getD_1, wvec2_getD_1, encodeNatWord_val (lt_trans p.1.isLt hn₂_w),
      encodeNatWord_val (lt_trans q.1.isLt hn₂_w)] at h1'
    exact Prod.ext (Fin.ext h1') (Fin.ext h0)
  have hnd2 : ((subPermNonzerosCol P_B).map fun p ↦
      wvec2 (encodeNatWord w p.1.val) (encodeNatWord w p.2.val)).Nodup := by
    rw [List.nodup_map_iff_inj_on (subPermNonzerosCol_spec P_B).2.2.1]
    intro p _ q _ hEq
    have h0 := congrArg (fun x : WVec w 2 ↦ (x.toList.getD 0 z).val) hEq
    have h1' := congrArg (fun x : WVec w 2 ↦ (x.toList.getD 1 z).val) hEq
    rw [wvec2_getD_0, wvec2_getD_0, encodeNatWord_val (lt_trans p.1.isLt hn₃_w),
      encodeNatWord_val (lt_trans q.1.isLt hn₃_w)] at h0
    rw [wvec2_getD_1, wvec2_getD_1, encodeNatWord_val (lt_trans p.2.isLt hn₂_w),
      encodeNatWord_val (lt_trans q.2.isLt hn₂_w)] at h1'
    exact Prod.ext (Fin.ext h0) (Fin.ext h1')
  refine (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun x ↦ ?_
  rw [List.mem_map, List.mem_map]
  constructor
  · rintro ⟨⟨r, c⟩, hmem, rfl⟩
    have hP : P_B r = some c := (subPermNonzeros_spec P_B).1 _ |>.mp hmem
    exact ⟨(c, r), (subPermNonzerosCol_spec P_B).1 _ |>.mpr hP, rfl⟩
  · rintro ⟨⟨c, r⟩, hmem, rfl⟩
    have hP : P_B r = some c := (subPermNonzerosCol_spec P_B).1 _ |>.mp hmem
    exact ⟨(r, c), (subPermNonzeros_spec P_B).1 _ |>.mpr hP, rfl⟩

/-- Exact correctness and space bound for `subPermBoxdotCoreProto` (`\label{thm:main_ext}`). -/
theorem subPermBoxdotCore_correct_and_space {n₁ n₂ n₃ H G qG b T B L w : ℕ}
    (hH4 : 4 ≤ H) (hG_eq : G = H ^ 10) (hb : 0 < b) (hB : 0 < B) (hL : 1 ≤ L)
    (cs : List ℕ) (hcs : ∀ c ∈ cs, 2 ≤ c ∧ c ≤ H)
    (hgrid : cs ≠ [] → b = qG * G ∧ 1 ≤ qG ∧ qG ≤ 1024 ∧ 1024 ≤ H ^ 5)
    (hn₁ : n₁ ≤ cs.prod * b) (hn₂ : n₂ ≤ cs.prod * b) (hn₃ : n₃ ≤ cs.prod * b)
    (hmL : cs.prod ≤ B ^ L) (hnT : cs ≠ [] → cs.prod * b < H ^ T)
    (h10 : 10 < 2 ^ w) (hL_w : L < 2 ^ w) (hB_w : B < 2 ^ w) (hHT_w : H ^ T < 2 ^ w)
    (h25n_w : 25 * (cs.prod * b) + 2 < 2 ^ w)
    (hS_w : subPermBoxdotSpace B L b cs.length < 2 ^ w)
    (P_A : Fin n₁ ≃. Fin n₂) (P_B : Fin n₂ ≃. Fin n₃)
    (xsA xsB : Fin cs.prod → List (WVec w 2))
    (hA_in : IsSubPermInput b w P_A xsA) (hB_in : IsSubPermInput b w P_B xsB) :
    let hcs2 : ∀ c ∈ cs, 2 ≤ c := fun c hc ↦ (hcs c hc).1
    let init : Fin cs.prod → List (Fin (2 ^ w)) := fun u ↦
      packPair w ((xsA u).flatMap WVec.toList) ((xsB u).flatMap WVec.toList)
    let P := subPermBoxdotCoreProto n₂ H G qG b T B L w cs hcs2
    let R := subPermBoxdotRounds L T cs.length
    let S := subPermBoxdotSpace B L b cs.length
    (∀ u : Fin cs.prod, P.run init R u = subPermDistWords b w (boxdot P_A P_B) u) ∧
    P.RespectsSpace init R S := by
  classical
  intro hcs2 init P R S
  let m := cs.prod
  let z := encodeNatWord w 0
  let hcs1 : ∀ c ∈ cs, 1 ≤ c := fun c hc ↦ le_trans (by omega) (hcs2 c hc)
  have hcs2b : ∀ c ∈ cs, 2 ≤ c ∧ 2 * c ^ 2 ≤ 2 * b := fun c hc ↦ by
    have hne : cs ≠ [] := fun hnil ↦ by subst hnil; cases hc
    rcases hgrid hne with ⟨hbEq, hqG, _, _⟩
    rcases hcs c hc with ⟨hc2, hcH⟩
    refine ⟨hc2, ?_⟩
    have hc2_le : c ^ 2 ≤ G := by
      rw [hG_eq]
      calc c ^ 2 ≤ H ^ 2 := Nat.pow_le_pow_left hcH 2
        _ ≤ H ^ 10 := Nat.pow_le_pow_right (by omega) (by omega)
    have hG_le : G ≤ b := by rw [hbEq]; exact Nat.le_mul_of_pos_left G hqG
    omega
  have hm_pos : 0 < m := prod_pos_of_ge_one cs hcs1
  have h1 : 1 < 2 ^ w := by omega
  have h2 : 2 < 2 ^ w := by omega
  have h2b_pos : 0 < 2 * b := by omega
  have h2b_even : 2 ∣ 2 * b := ⟨b, rfl⟩
  have hLB : 1 ≤ (L + 1) * B := Nat.mul_pos (by omega) hB
  have hmb_w : m * b < 2 ^ w := by dsimp only [m]; omega
  have hn₁_w : n₁ < 2 ^ w := lt_of_le_of_lt hn₁ hmb_w
  have hn₂_w : n₂ < 2 ^ w := lt_of_le_of_lt hn₂ hmb_w
  have hn₃_w : n₃ < 2 ^ w := lt_of_le_of_lt hn₃ hmb_w
  have h2b_w : 2 * b < 2 ^ w := by
    have : 2 * b ≤ 2 * (m * b) := Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left b hm_pos)
    dsimp only [m] at this ⊢; omega
  have hUnit_w : unitMongeRecSpace B L b cs.length < 2 ^ w := by
    dsimp only [S, subPermBoxdotSpace] at hS_w; omega
  have hExt_w : subPermExtSpace B L b < 2 ^ w := by
    dsimp only [S, subPermBoxdotSpace] at hS_w; omega
  have hRec_w : recoverSubPermSpace b < 2 ^ w := by
    simp only [subPermBoxdotSpace, recoverSubPermSpace_eq] at hS_w ⊢; omega
  let nzA := subPermNonzeros P_A
  let nzB := subPermNonzerosCol P_B
  let kA := nzA.length
  let kB := nzB.length
  have hkA_le : kA ≤ n₂ := le_trans (subPermNonzeros_spec P_A).2.2.2 (min_le_right ..)
  have hkB_le : kB ≤ n₂ := le_trans (subPermNonzerosCol_spec P_B).2.2.2 (min_le_right ..)
  have hkA_m2b : kA ≤ m * (2 * b) := by
    have : m * b ≤ m * (2 * b) := Nat.mul_le_mul_left m (by omega)
    dsimp only [m] at this ⊢; omega
  have hkB_m2b : kB ≤ m * (2 * b) := by
    have : m * b ≤ m * (2 * b) := Nat.mul_le_mul_left m (by omega)
    dsimp only [m] at this ⊢; omega
  let sortedA : Fin kA → WVec w 2 := fun i ↦
    wvec2 (encodeNatWord w (nzA[i.val]).1.val) (encodeNatWord w (nzA[i.val]).2.val)
  let sortedB : Fin kB → WVec w 2 := fun j ↦
    wvec2 (encodeNatWord w (nzB[j.val]).1.val) (encodeNatWord w (nzB[j.val]).2.val)
  let A' := compactLeftSubPerm P_A
  let B' := compactRightSubPerm P_B
  let hA_tot : ∀ i : Fin kA, ∃ c : Fin n₂, A' i = some c := fun i ↦
    ⟨(nzA[i.val]).2, (compactLeft_spec P_A).2.2 i⟩
  let hB_tot : ∀ j : Fin kB, ∃ r : Fin n₂, B' r = some j := fun j ↦
    ⟨(nzB[j.val]).2, (compactRight_spec P_B).2.2 j⟩
  let σA := extendLeftSubPerm A' hA_tot
  let σB := extendRightSubPerm B' hB_tot
  let xsA_w : Fin m → List (Fin (2 ^ w)) := fun u ↦ (xsA u).flatMap WVec.toList
  let xsB_w : Fin m → List (Fin (2 ^ w)) := fun u ↦ (xsB u).flatMap WVec.toList
  let sA_w : Fin m → List (Fin (2 ^ w)) := fun u ↦ (distArray (2 * b) sortedA u).flatMap WVec.toList
  let sB_w : Fin m → List (Fin (2 ^ w)) := fun u ↦ (distArray (2 * b) sortedB u).flatMap WVec.toList
  let sigA_w : Fin m → List (Fin (2 ^ w)) := fun u ↦
    distArray b (fun r : Fin n₂ ↦ encodeNatWord w (σA r).val) u
  let sigB_w : Fin m → List (Fin (2 ^ w)) := fun u ↦
    distArray b (fun r : Fin n₂ ↦ encodeNatWord w (σB r).val) u
  let sigC_w : Fin m → List (Fin (2 ^ w)) := fun u ↦
    distArray b (fun r : Fin n₂ ↦ encodeNatWord w (permBoxdot σA σB r).val) u
  have hxsA_len : ∀ u, (xsA_w u).length ≤ 2 * b := fun u ↦ by
    dsimp only [xsA_w]; rw [length_flatMap_wvec2_list]; have := hA_in.1 u; omega
  have hxsB_len : ∀ u, (xsB_w u).length ≤ 2 * b := fun u ↦ by
    dsimp only [xsB_w]; rw [length_flatMap_wvec2_list]; have := hB_in.1 u; omega
  have hsA_len : ∀ u, (sA_w u).length ≤ 4 * b := fun u ↦ by
    dsimp only [sA_w]; rw [length_flatMap_wvec2_list]
    have := distArray_length_le h2b_pos sortedA u; omega
  have hsB_len : ∀ u, (sB_w u).length ≤ 4 * b := fun u ↦ by
    dsimp only [sB_w]; rw [length_flatMap_wvec2_list]
    have := distArray_length_le h2b_pos sortedB u; omega
  have hsigA_len : ∀ u, (sigA_w u).length ≤ b := fun u ↦ distArray_length_le hb _ u
  have hsigB_len : ∀ u, (sigB_w u).length ≤ b := fun u ↦ distArray_length_le hb _ u
  -- Name the 14 stages identically to `subPermBoxdotCoreProto`.
  let rSort := colSortRounds cs.length + 4
  let rBcast := 4 * L + 11
  let rLeft := 2 * L + 12
  let rRight := 2 * L + 9
  let rUnit := unitMongeRecRounds L T cs.length + 2
  let q1 := (fwSortWVec 2 (2 * b) w (by decide) cs hcs1).withSaved rSort
  let q2 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (sAW, xsBW) := unpackPair mem
    let bVecs := decodeStream 2 (by decide) (WVec.ofList? 2) xsBW
    let swapped := (bVecs.map fun v ↦
      wvec2 (v.toList.getD 1 z) (v.toList.getD 0 z)).flatMap WVec.toList
    packPair w swapped sAW
  let q3 := (fwSortWVec 2 (2 * b) w (by decide) cs hcs1).withSaved rSort
  let q4 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (sBW, sAW) := unpackPair mem
    let cntA := sAW.length / 2
    packPair w [encodeNatWord w cntA] (packPair w sAW sBW)
  let q5 := (fwBroadcastTotalProto m B L w hm_pos).withSaved rBcast
  let q6 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (kAW, rest) := unpackPair mem
    let (_, sBW) := unpackPair rest
    let cntB := sBW.length / 2
    packPair w [encodeNatWord w cntB] (packPair w kAW rest)
  let q7 := (fwBroadcastTotalProto m B L w hm_pos).withSaved rBcast
  let q8 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (kBW, rest1) := unpackPair mem
    let (kAW, rest2) := unpackPair rest1
    let (sAW, _) := unpackPair rest2
    let kAB := [kAW.getD 0 z, kBW.getD 0 z]
    packPair w (packPair w kAW sAW) (packPair w kAB rest2)
  let q9 := (buildLeftExtProto n₂ m b B L w).withSaved rLeft
  let q10 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (sigA, rest1) := unpackPair mem
    let (kAB, rest2) := unpackPair rest1
    let (_, sBW) := unpackPair rest2
    packPair w (packPair w [kAB.getD 1 z] sBW) (packPair w sigA rest1)
  let q11 := (buildRightExtProto n₂ m b B L w).withSaved rRight
  let q12 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (sigB, rest1) := unpackPair mem
    let (sigA, rest2) := unpackPair rest1
    packPair w (sigA ++ sigB) rest2
  let q13 := (unitMongePadProto n₂ H G qG b T B L w cs hcs2).withSaved rUnit
  let q14 := recoverSubPermBoxdotProto n₂ b w cs hcs1
  -- Phase 1 (`q1`: sort `xsA` into `sA_w`, saving `xsB_w`).
  have hsortA := fwSortWVec_correct_and_space (k := 2) (b_sort := 2 * b) (w := w)
    (by decide) h2b_pos h2b_even h1 h2b_w cs hcs2b xsA (fun u ↦ le_trans (hA_in.1 u) (by omega))
  have hsortA_eq : ∀ u, (fwSortWVec 2 (2 * b) w (by decide) cs hcs1).run xsA_w rSort u = sA_w u :=
    fun u ↦ by
      rw [hsortA.1 u]; dsimp only [sA_w]; congr 1
      have hms :=
        mergeSort_perm_eq_of_pairwise_le hA_in.2 (subPermNonzeros_wvec2_pairwise_le hn₁_w P_A)
      have hlen_eq : (((List.finRange m).flatMap xsA).mergeSort (fun x y ↦ decide (x ≤ y))).length =
          kA := by rw [hms]; dsimp only [kA, nzA]; rw [List.length_map]
      rw [distArray_eq_drop_take h2b_pos, distArray_eq_drop_take h2b_pos]
      congr 2
      refine List.ext_getElem (by rw [List.length_ofFn, List.length_ofFn]; exact hlen_eq)
        fun i h1' h2' ↦ ?_
      simp only [List.getElem_ofFn]
      have hget : (((List.finRange m).flatMap xsA).mergeSort (fun x y ↦ decide (x ≤ y)))[i]'(by
          simpa using h1') =
        ((nzA.map fun p ↦ wvec2 (encodeNatWord w p.1.val) (encodeNatWord w p.2.val)))[i]'(by
          dsimp only [kA] at h2'; simpa using h2') := by congr 1
      rw [hget, List.getElem_map]
  have hq1_res := MPCProtocol.withSaved_run_and_space h1
    (by simp only [subPermBoxdotSpace, subPermExtSpace_eq] at hS_w; omega) hsortA.2 hxsB_len
  let st1 : Fin m → List (Fin (2 ^ w)) := fun u ↦ packPair w (sA_w u) (xsB_w u)
  have hq1_run : q1.run init (rSort + 2) = st1 := funext fun u ↦ by
    have h := hq1_res.1 u; rw [hsortA_eq u] at h; exact h
  have hq1_sp : q1.RespectsSpace init (rSort + 2) S :=
    MPCProtocol.respectsSpace_mono hq1_res.2
      (by simp only [S, subPermBoxdotSpace, subPermExtSpace_eq]; omega)
  -- Phase 2 (`q2`: swap coordinates of `xsB`) and Phase 3 (`q3`: sort swapped `xsB` into `sB_w`).
  let swappedB : Fin m → List (WVec w 2) := fun u ↦
    (xsB u).map fun v ↦ wvec2 (v.toList.getD 1 z) (v.toList.getD 0 z)
  let swappedB_w : Fin m → List (Fin (2 ^ w)) := fun u ↦ (swappedB u).flatMap WVec.toList
  have hswappedB_len : ∀ u, (swappedB u).length ≤ 2 * b := fun u ↦ by
    dsimp only [swappedB]; rw [List.length_map]; have := hB_in.1 u; omega
  let st2 : Fin m → List (Fin (2 ^ w)) := fun u ↦ packPair w (swappedB_w u) (sA_w u)
  have hq2_run : q2.run st1 1 = st2 := funext fun u ↦ by
    rw [MPCProtocol.run_localStep]
    have hlt : (sA_w u).length < 2 ^ w := by
      have := hsA_len u; simp only [subPermBoxdotSpace, subPermExtSpace_eq] at hS_w; omega
    dsimp only [st1, st2, xsB_w, swappedB_w, swappedB]
    rw [unpackPair_packPair hlt, decodeStream_wvec (by decide)]
  have hq2_sp : q2.RespectsSpace st1 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [st1, S, subPermBoxdotSpace]; rw [subPermExtSpace_eq, packPair_length]
        have := hsA_len u; have := hxsB_len u; omega)
      (fun u ↦ by
        have h' := congrFun hq2_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st2, S, subPermBoxdotSpace]; rw [subPermExtSpace_eq, packPair_length]
        dsimp only [swappedB_w]; rw [length_flatMap_wvec2_list]
        have := hswappedB_len u; have := hsA_len u; omega)
  have hsortB := fwSortWVec_correct_and_space (k := 2) (b_sort := 2 * b) (w := w)
    (by decide) h2b_pos h2b_even h1 h2b_w cs hcs2b swappedB hswappedB_len
  have hswap_perm : ((List.finRange m).flatMap swappedB).Perm
      (nzB.map fun p ↦ wvec2 (encodeNatWord w p.1.val) (encodeNatWord w p.2.val)) := by
    have hfm : (List.finRange m).flatMap swappedB =
        ((List.finRange m).flatMap xsB).map fun v ↦
          wvec2 (v.toList.getD 1 z) (v.toList.getD 0 z) := by
      dsimp only [swappedB]; rw [List.map_flatMap]
    rw [hfm]
    exact (hB_in.2.map _).trans (swap_subPermNonzeros_perm hn₂_w hn₃_w P_B)
  have hsortB_eq : ∀ u, (fwSortWVec 2 (2 * b) w (by decide) cs hcs1).run swappedB_w rSort u =
      sB_w u := fun u ↦ by
    rw [hsortB.1 u]; dsimp only [sB_w]; congr 1
    have hms := mergeSort_perm_eq_of_pairwise_le hswap_perm
      (subPermNonzerosCol_wvec2_pairwise_le hn₃_w P_B)
    have hlen_eq : (((List.finRange m).flatMap swappedB).mergeSort
        (fun x y ↦ decide (x ≤ y))).length = kB := by
      rw [hms]; dsimp only [kB, nzB]; rw [List.length_map]
    rw [distArray_eq_drop_take h2b_pos, distArray_eq_drop_take h2b_pos]
    congr 2
    refine List.ext_getElem (by rw [List.length_ofFn, List.length_ofFn]; exact hlen_eq)
      fun i h1' h2' ↦ ?_
    simp only [List.getElem_ofFn]
    have hget : (((List.finRange m).flatMap swappedB).mergeSort (fun x y ↦ decide (x ≤ y)))[i]'(by
        simpa using h1') =
      ((nzB.map fun p ↦ wvec2 (encodeNatWord w p.1.val) (encodeNatWord w p.2.val)))[i]'(by
        dsimp only [kB] at h2'; simpa using h2') := by congr 1
    rw [hget, List.getElem_map]
  have hq3_res := MPCProtocol.withSaved_run_and_space h1
    (by simp only [subPermBoxdotSpace, subPermExtSpace_eq] at hS_w; omega) hsortB.2 hsA_len
  let st3 : Fin m → List (Fin (2 ^ w)) := fun u ↦ packPair w (sB_w u) (sA_w u)
  have hq3_run : q3.run st2 (rSort + 2) = st3 := funext fun u ↦ by
    have h := hq3_res.1 u; rw [hsortB_eq u] at h; exact h
  have hq3_sp : q3.RespectsSpace st2 (rSort + 2) S :=
    MPCProtocol.respectsSpace_mono hq3_res.2
      (by simp only [S, subPermBoxdotSpace, subPermExtSpace_eq]; omega)
  -- Phases 4–7 (`q4`–`q7`: broadcast `kA` and `kB` to all machines).
  let cntAFn : Fin m → ℕ := fun u ↦ (distArray (2 * b) sortedA u).length
  let cntBFn : Fin m → ℕ := fun u ↦ (distArray (2 * b) sortedB u).length
  let pairAB : Fin m → List (Fin (2 ^ w)) := fun u ↦ packPair w (sA_w u) (sB_w u)
  have hpairAB_len : ∀ u, (pairAB u).length ≤ 8 * b + 1 := fun u ↦ by
    dsimp only [pairAB]; rw [packPair_length]; have := hsA_len u; have := hsB_len u; omega
  let st4 : Fin m → List (Fin (2 ^ w)) := fun u ↦ packPair w [encodeNatWord w (cntAFn u)] (pairAB u)
  have hq4_run : q4.run st3 1 = st4 := funext fun u ↦ by
    rw [MPCProtocol.run_localStep]
    have hlt : (sB_w u).length < 2 ^ w := by
      have := hsB_len u; simp only [subPermBoxdotSpace, subPermExtSpace_eq] at hS_w; omega
    dsimp only [st3, st4, pairAB]
    rw [unpackPair_packPair hlt]
    have hdiv : (sA_w u).length / 2 = cntAFn u := by
      dsimp only [sA_w, cntAFn]; rw [length_flatMap_wvec2_list]; omega
    rw [hdiv]
  have hq4_sp : q4.RespectsSpace st3 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [st3, S, subPermBoxdotSpace]; rw [subPermExtSpace_eq, packPair_length]
        have := hsA_len u; have := hsB_len u; omega)
      (fun u ↦ by
        have h' := congrFun hq4_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st4, S, subPermBoxdotSpace]; rw [subPermExtSpace_eq, packPair_length]
        have := hpairAB_len u; simp only [List.length_singleton]; omega)
  have hsumA : ((List.finRange m).map cntAFn).sum = kA :=
    length_distArray_sum h2b_pos hkA_m2b sortedA
  have hbcastA := fwBroadcastTotal_correct_and_space hm_pos hB hL hmL h2 hL_w hB_w cntAFn
    (hsumA.symm ▸ lt_of_le_of_lt hkA_le hn₂_w)
  have hq5_res := MPCProtocol.withSaved_run_and_space h1
    (by simp only [subPermBoxdotSpace, subPermExtSpace_eq] at hS_w; omega) hbcastA.2 hpairAB_len
  let st5 : Fin m → List (Fin (2 ^ w)) := fun u ↦ packPair w [encodeNatWord w kA] (pairAB u)
  have hq5_run : q5.run st4 (rBcast + 2) = st5 := funext fun u ↦ by
    have h := hq5_res.1 u; rw [hbcastA.1 u, hsumA] at h; exact h
  have hq5_sp : q5.RespectsSpace st4 (rBcast + 2) S :=
    MPCProtocol.respectsSpace_mono hq5_res.2
      (by simp only [S, subPermBoxdotSpace, subPermExtSpace_eq]; omega)
  have hst5_len : ∀ u, (st5 u).length ≤ 8 * b + 3 := fun u ↦ by
    dsimp only [st5]; rw [packPair_length]; have := hpairAB_len u
    simp only [List.length_singleton]; omega
  let st6 : Fin m → List (Fin (2 ^ w)) := fun u ↦ packPair w [encodeNatWord w (cntBFn u)] (st5 u)
  have hq6_run : q6.run st5 1 = st6 := funext fun u ↦ by
    rw [MPCProtocol.run_localStep]
    have hltA : (sA_w u).length < 2 ^ w := by
      have := hsA_len u; simp only [subPermBoxdotSpace, subPermExtSpace_eq] at hS_w; omega
    dsimp only [st5, st6, pairAB]
    rw [unpackPair_packPair (by rw [List.length_singleton]; exact h1), unpackPair_packPair hltA]
    have hdiv : (sB_w u).length / 2 = cntBFn u := by
      dsimp only [sB_w, cntBFn]; rw [length_flatMap_wvec2_list]; omega
    rw [hdiv]
  have hq6_sp : q6.RespectsSpace st5 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by have := hst5_len u; simp only [S, subPermBoxdotSpace, subPermExtSpace_eq]; omega)
      (fun u ↦ by
        have h' := congrFun hq6_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st6, S, subPermBoxdotSpace]; rw [subPermExtSpace_eq, packPair_length]
        have := hst5_len u; simp only [List.length_singleton]; omega)
  have hsumB : ((List.finRange m).map cntBFn).sum = kB :=
    length_distArray_sum h2b_pos hkB_m2b sortedB
  have hbcastB := fwBroadcastTotal_correct_and_space hm_pos hB hL hmL h2 hL_w hB_w cntBFn
    (hsumB.symm ▸ lt_of_le_of_lt hkB_le hn₂_w)
  have hq7_res := MPCProtocol.withSaved_run_and_space h1
    (by simp only [subPermBoxdotSpace, subPermExtSpace_eq] at hS_w; omega) hbcastB.2 hst5_len
  let st7 : Fin m → List (Fin (2 ^ w)) := fun u ↦ packPair w [encodeNatWord w kB] (st5 u)
  have hq7_run : q7.run st6 (rBcast + 2) = st7 := funext fun u ↦ by
    have h := hq7_res.1 u; rw [hbcastB.1 u, hsumB] at h; exact h
  have hq7_sp : q7.RespectsSpace st6 (rBcast + 2) S :=
    MPCProtocol.respectsSpace_mono hq7_res.2
      (by simp only [S, subPermBoxdotSpace, subPermExtSpace_eq]; omega)
  -- Phases 8–11 (`q8`–`q11`: build `σA` and `σB` via `buildLeftExtProto` & `buildRightExtProto`).
  let kAB_w : List (Fin (2 ^ w)) := [encodeNatWord w kA, encodeNatWord w kB]
  let metaAB : Fin m → List (Fin (2 ^ w)) := fun u ↦ packPair w kAB_w (pairAB u)
  have hmetaAB_len : ∀ u, (metaAB u).length ≤ 8 * b + 4 := fun u ↦ by
    dsimp only [metaAB, kAB_w]; rw [packPair_length]; have := hpairAB_len u
    simp only [List.length_cons, List.length_nil]; omega
  let inLeft : Fin m → List (Fin (2 ^ w)) := fun u ↦ packPair w [encodeNatWord w kA] (sA_w u)
  let st8 : Fin m → List (Fin (2 ^ w)) := fun u ↦ packPair w (inLeft u) (metaAB u)
  have hq8_run : q8.run st7 1 = st8 := funext fun u ↦ by
    rw [MPCProtocol.run_localStep]
    have hltA : (sA_w u).length < 2 ^ w := by
      have := hsA_len u; simp only [subPermBoxdotSpace, subPermExtSpace_eq] at hS_w; omega
    dsimp only [st7, st5, st8, inLeft, metaAB, pairAB, kAB_w]
    rw [unpackPair_packPair (by rw [List.length_singleton]; exact h1),
      unpackPair_packPair (by rw [List.length_singleton]; exact h1), unpackPair_packPair hltA]
    rfl
  have hq8_sp : q8.RespectsSpace st7 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [st7, S, subPermBoxdotSpace]; rw [subPermExtSpace_eq, packPair_length]
        have := hst5_len u; simp only [List.length_singleton]; omega)
      (fun u ↦ by
        have h' := congrFun hq8_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st8, inLeft, S, subPermBoxdotSpace]; rw [subPermExtSpace_eq]
        rw [packPair_length, packPair_length]
        have := hsA_len u; have := hmetaAB_len u; simp only [List.length_singleton]; omega)
  have hleft := buildLeftExt_correct_and_space hb hB hL hmL hn₂ h2 hL_w hB_w hExt_w hn₂_w P_A
  have hq9_res := MPCProtocol.withSaved_run_and_space h1 hExt_w hleft.2 hmetaAB_len
  let st9 : Fin m → List (Fin (2 ^ w)) := fun u ↦ packPair w (sigA_w u) (metaAB u)
  have hq9_run : q9.run st8 (rLeft + 2) = st9 := funext fun u ↦ by
    have h := hq9_res.1 u; rw [hleft.1 u] at h; exact h
  have hq9_sp : q9.RespectsSpace st8 (rLeft + 2) S :=
    MPCProtocol.respectsSpace_mono hq9_res.2
      (by dsimp only [S, subPermBoxdotSpace]; omega)
  have hst9_len : ∀ u, (st9 u).length ≤ 9 * b + 5 := fun u ↦ by
    dsimp only [st9]; rw [packPair_length]; have := hsigA_len u; have := hmetaAB_len u; omega
  let inRight : Fin m → List (Fin (2 ^ w)) := fun u ↦ packPair w [encodeNatWord w kB] (sB_w u)
  let st10 : Fin m → List (Fin (2 ^ w)) := fun u ↦ packPair w (inRight u) (st9 u)
  have hq10_run : q10.run st9 1 = st10 := funext fun u ↦ by
    rw [MPCProtocol.run_localStep]
    have hlt1 : (sigA_w u).length < 2 ^ w := by
      have := hsigA_len u; simp only [subPermBoxdotSpace, subPermExtSpace_eq] at hS_w; omega
    have hlt2 : kAB_w.length < 2 ^ w := by
      dsimp only [kAB_w]; simp only [List.length_cons, List.length_nil]; omega
    have hlt3 : (sA_w u).length < 2 ^ w := by
      have := hsA_len u; simp only [subPermBoxdotSpace, subPermExtSpace_eq] at hS_w; omega
    dsimp only [st9, st10, inRight, metaAB, pairAB]
    rw [unpackPair_packPair hlt1, unpackPair_packPair hlt2, unpackPair_packPair hlt3]
    rfl
  have hq10_sp : q10.RespectsSpace st9 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by have := hst9_len u; simp only [S, subPermBoxdotSpace, subPermExtSpace_eq]; omega)
      (fun u ↦ by
        have h' := congrFun hq10_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st10, inRight, S, subPermBoxdotSpace]; rw [subPermExtSpace_eq]
        rw [packPair_length, packPair_length]
        have := hsB_len u; have := hst9_len u; simp only [List.length_singleton]; omega)
  have hright := buildRightExt_correct_and_space hb hB hL hmL hn₂ h2 hL_w hB_w hExt_w hn₂_w P_B
  have hq11_res := MPCProtocol.withSaved_run_and_space h1 hExt_w hright.2 hst9_len
  let st11 : Fin m → List (Fin (2 ^ w)) := fun u ↦ packPair w (sigB_w u) (st9 u)
  have hq11_run : q11.run st10 (rRight + 2) = st11 := funext fun u ↦ by
    have h := hq11_res.1 u; rw [hright.1 u] at h; exact h
  have hq11_sp : q11.RespectsSpace st10 (rRight + 2) S :=
    MPCProtocol.respectsSpace_mono hq11_res.2
      (by dsimp only [S, subPermBoxdotSpace]; omega)
  -- Phases 12–14 (`q12`: form `σA ++ σB`; `q13`: `unitMongePadProto n₂`; `q14`: recover product).
  let st12 : Fin m → List (Fin (2 ^ w)) := fun u ↦ packPair w (sigA_w u ++ sigB_w u) (metaAB u)
  have hq12_run : q12.run st11 1 = st12 := funext fun u ↦ by
    rw [MPCProtocol.run_localStep]
    have hlt1 : (sigB_w u).length < 2 ^ w := by
      have := hsigB_len u; simp only [subPermBoxdotSpace, subPermExtSpace_eq] at hS_w; omega
    have hlt2 : (sigA_w u).length < 2 ^ w := by
      have := hsigA_len u; simp only [subPermBoxdotSpace, subPermExtSpace_eq] at hS_w; omega
    dsimp only [st11, st9, st12]
    rw [unpackPair_packPair hlt1, unpackPair_packPair hlt2]
  have hq12_sp : q12.RespectsSpace st11 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [st11, S, subPermBoxdotSpace]; rw [subPermExtSpace_eq, packPair_length]
        have := hsigB_len u; have := hst9_len u; omega)
      (fun u ↦ by
        have h' := congrFun hq12_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st12, S, subPermBoxdotSpace]; rw [subPermExtSpace_eq]
        rw [packPair_length, List.length_append]
        have := hsigA_len u; have := hsigB_len u; have := hmetaAB_len u; omega)
  have hunit := unitMongePad_correct_and_space (n := n₂) hH4 hG_eq hb hB hL cs hn₂ hcs hgrid
    hmL hnT h10 hL_w hB_w hHT_w h25n_w hUnit_w σA σB
  have hq13_res := MPCProtocol.withSaved_run_and_space h1 hUnit_w hunit.2 hmetaAB_len
  let st13 : Fin m → List (Fin (2 ^ w)) := fun u ↦ packPair w (sigC_w u) (metaAB u)
  have hq13_run : q13.run st12 (rUnit + 2) = st13 := funext fun u ↦ by
    have h := hq13_res.1 u; rw [hunit.1 u] at h; exact h
  have hq13_sp : q13.RespectsSpace st12 (rUnit + 2) S :=
    MPCProtocol.respectsSpace_mono hq13_res.2
      (by dsimp only [S, subPermBoxdotSpace]; omega)
  have hrec := recoverSubPermBoxdot_correct_and_space hb cs hcs2b hn₁ hn₂ h1 hn₁_w hn₂_w hn₃_w
    hRec_w P_A P_B
  have hR_eq : R = (rSort + 2) + (1 + ((rSort + 2) + (1 + ((rBcast + 2) + (1 + ((rBcast + 2) +
      (1 + ((rLeft + 2) + (1 + ((rRight + 2) + (1 + ((rUnit + 2) +
        recoverSubPermRounds cs.length)))))))))))) := by
    dsimp only [R, subPermBoxdotRounds, rSort, rBcast, rLeft, rRight, rUnit]
    rw [recoverSubPermRounds_eq]
    omega
  refine ⟨fun u ↦ ?_, ?_⟩
  · rw [hR_eq]; dsimp only [P]; unfold subPermBoxdotCoreProto
    change (q1.seq (rSort + 2) (q2.seq 1 (q3.seq (rSort + 2) (q4.seq 1 (q5.seq (rBcast + 2)
      (q6.seq 1 (q7.seq (rBcast + 2) (q8.seq 1 (q9.seq (rLeft + 2)
        (q10.seq 1 (q11.seq (rRight + 2) (q12.seq 1
          (q13.seq (rUnit + 2) q14))))))))))))).run init _ u = _
    rw [MPCProtocol.run_seq, hq1_run, MPCProtocol.run_seq, hq2_run, MPCProtocol.run_seq, hq3_run,
      MPCProtocol.run_seq, hq4_run, MPCProtocol.run_seq, hq5_run, MPCProtocol.run_seq, hq6_run,
      MPCProtocol.run_seq, hq7_run, MPCProtocol.run_seq, hq8_run, MPCProtocol.run_seq, hq9_run,
      MPCProtocol.run_seq, hq10_run, MPCProtocol.run_seq, hq11_run, MPCProtocol.run_seq, hq12_run,
      MPCProtocol.run_seq, hq13_run]
    exact hrec.1 u
  · rw [hR_eq]; dsimp only [P]; unfold subPermBoxdotCoreProto
    change (q1.seq (rSort + 2) (q2.seq 1 (q3.seq (rSort + 2) (q4.seq 1 (q5.seq (rBcast + 2)
      (q6.seq 1 (q7.seq (rBcast + 2) (q8.seq 1 (q9.seq (rLeft + 2)
        (q10.seq 1 (q11.seq (rRight + 2) (q12.seq 1
          (q13.seq (rUnit + 2) q14))))))))))))).RespectsSpace init _ S
    refine MPCProtocol.respectsSpace_seq hq1_sp ?_; rw [hq1_run]
    refine MPCProtocol.respectsSpace_seq hq2_sp ?_; rw [hq2_run]
    refine MPCProtocol.respectsSpace_seq hq3_sp ?_; rw [hq3_run]
    refine MPCProtocol.respectsSpace_seq hq4_sp ?_; rw [hq4_run]
    refine MPCProtocol.respectsSpace_seq hq5_sp ?_; rw [hq5_run]
    refine MPCProtocol.respectsSpace_seq hq6_sp ?_; rw [hq6_run]
    refine MPCProtocol.respectsSpace_seq hq7_sp ?_; rw [hq7_run]
    refine MPCProtocol.respectsSpace_seq hq8_sp ?_; rw [hq8_run]
    refine MPCProtocol.respectsSpace_seq hq9_sp ?_; rw [hq9_run]
    refine MPCProtocol.respectsSpace_seq hq10_sp ?_; rw [hq10_run]
    refine MPCProtocol.respectsSpace_seq hq11_sp ?_; rw [hq11_run]
    refine MPCProtocol.respectsSpace_seq hq12_sp ?_; rw [hq12_run]
    refine MPCProtocol.respectsSpace_seq hq13_sp ?_; rw [hq13_run]
    exact MPCProtocol.respectsSpace_mono hrec.2
      (by simp only [S, subPermBoxdotSpace, recoverSubPermSpace_eq]; omega)

end SubPermBoxdotCore

section MainExtTheorem

/-- `O_δ(1)` round constant for `thm_main_ext` (`\label{thm:main_ext}`). -/
noncomputable def subPermConstRounds (δ : ℝ) : ℕ :=
  let D := scaleDepthBound δ
  subPermBoxdotRounds (D + 1) (D + 16) D

/-- `O_δ(1)` local-space coefficient for `thm_main_ext`. -/
noncomputable def subPermConstSpace (δ : ℝ) : ℕ :=
  let D := scaleDepthBound δ
  let N0 := scaleSmallBound δ
  2 * (unitMongeConstSpace δ + (50 * (D + 2) + 80) * max 2 N0) + 100 * max 2 N0

/-- `O_δ(1)` word-width coefficient for `thm_main_ext`. -/
noncomputable def subPermWordCoeff (δ : ℝ) : ℕ :=
  2 * unitMongeWordCoeff δ + 8

/-- **Subunit-Monge (Sub-Permutation) Matrix Multiplication in `O(1)` MPC Rounds**
(`\label{thm:main_ext}`, `main.tex:224-227, 643-674`):
for every constant `0 < δ < 1`, there exist `O_δ(1)` rounds `R` and constants `C_m, C_s, C_w`
(`1 ≤ C_w`) such that for all matrix dimensions `n₁, n₂, n₃` (setting
`N = max 1 (max n₁ (max n₂ n₃))`) and every word bit-width `w ≥ C_w * (Nat.log 2 (N + 2) + 1)`
(in particular `w = Θ_δ(log N)` bits, guaranteeing `N + 2 < 2 ^ w`), there is a uniform
deterministic `R`-round MPC protocol on `m ≤ C_m * ⌈N ^ δ⌉₊` machines and
`s ≤ C_s * ⌈N ^ (1 - δ)⌉₊` local space (`O_δ(N)` total space) over `w`-bit words (`Fin (2 ^ w)`)
that computes the implicit subunit-Monge product `P_C = P_A ⊞ P_B`
(`subPermDistWords b w (boxdot P_A P_B)`) for every pair of sub-permutation matrices
`P_A : Fin n₁ ≃. Fin n₂`, `P_B : Fin n₂ ≃. Fin n₃` given in any distributed nonzero-entry
representation (`IsSubPermInput`). -/
theorem thm_main_ext (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ R C_m C_s C_w : ℕ, 1 ≤ C_w ∧ ∀ (n₁ n₂ n₃ : ℕ),
      let N := max 1 (max n₁ (max n₂ n₃))
      ∀ (w : ℕ), C_w * (Nat.log 2 (N + 2) + 1) ≤ w →
        ∃ (m b s : ℕ) (P : MPCProtocol m (Fin (2 ^ w))),
          0 < m ∧ 0 < b ∧ N ≤ m * b ∧
          m ≤ C_m * ⌈(N : ℝ) ^ δ⌉₊ ∧
          s ≤ C_s * ⌈(N : ℝ) ^ (1 - δ)⌉₊ ∧
          ∀ (P_A : Fin n₁ ≃. Fin n₂) (P_B : Fin n₂ ≃. Fin n₃)
            (xsA xsB : Fin m → List (WVec w 2)),
            IsSubPermInput b w P_A xsA →
            IsSubPermInput b w P_B xsB →
            let init : Fin m → List (Fin (2 ^ w)) := fun u ↦
              packPair w ((xsA u).flatMap WVec.toList) ((xsB u).flatMap WVec.toList)
            (∀ u : Fin m, P.run init R u = subPermDistWords b w (boxdot P_A P_B) u) ∧
            P.RespectsSpace init R s := by
  refine ⟨subPermConstRounds δ, 2, subPermConstSpace δ, subPermWordCoeff δ,
    by dsimp only [subPermWordCoeff]; omega, fun n₁ n₂ n₃ ↦ ?_⟩
  intro N w hw
  have hN : 1 ≤ N := le_max_left 1 _
  have hn₁N : n₁ ≤ N := le_trans (le_max_left ..) (le_max_right ..)
  have hn₂N : n₂ ≤ N := le_trans (le_trans (le_max_left ..) (le_max_right ..)) (le_max_right ..)
  have hn₃N : n₃ ≤ N := le_trans (le_trans (le_max_right ..) (le_max_right ..)) (le_max_right ..)
  let sch := chooseScaleSchedule δ hδ0 hδ1 N hN
  have hspec := chooseScaleSchedule_spec hδ0 hδ1 hN
  let D := scaleDepthBound δ
  let N0 := scaleSmallBound δ
  let L := D + 1
  let T := sch.cs.length + 16
  let l := Nat.log 2 (N + 2) + 1
  have hl_ge : 2 ≤ l := by
    have h1 : 2 ^ 1 ≤ N + 2 := by omega
    have h2 := Nat.log_mono_right (b := 2) h1
    rw [Nat.log_pow (show 1 < 2 by decide)] at h2
    dsimp only [l]; omega
  have hw_unit : unitMongeWordCoeff δ * l ≤ w := by
    have h1 : unitMongeWordCoeff δ * l ≤ subPermWordCoeff δ * l :=
      Nat.mul_le_mul_right l (by dsimp only [subPermWordCoeff]; omega)
    exact le_trans h1 hw
  have hw_gap : 2 * (unitMongeWordCoeff δ * l) + 16 ≤ w := by
    have hdef : subPermWordCoeff δ * l = 2 * (unitMongeWordCoeff δ * l) + 8 * l := by
      dsimp only [subPermWordCoeff]; ring
    dsimp only [l] at hl_ge hdef ⊢; omega
  have hcap := unitMongeSchedule_word_capacity hδ0 hδ1 hN hw_unit
  have hcap0 := unitMongeSchedule_word_capacity hδ0 hδ1 hN (le_refl (unitMongeWordCoeff δ * l))
  have hlen_le : sch.cs.length ≤ D := hspec.1
  have hH_le_5b : sch.H ≤ 5 * sch.b := by
    have := hspec.2.2.2.1; have := sch.hb; dsimp only [sch] at *; omega
  have hExt_le_b :
      subPermExtSpace sch.H L sch.b + 12 * sch.b + 16 ≤ (50 * (D + 2) + 80) * sch.b := by
    have h1 : (L + 1) * sch.H ≤ (D + 2) * (5 * sch.b) :=
      Nat.mul_le_mul (by dsimp only [L]; omega) hH_le_5b
    have h2 : 10 * ((L + 1) * sch.H) ≤ 50 * (D + 2) * sch.b := by
      calc 10 * ((L + 1) * sch.H) ≤ 10 * ((D + 2) * (5 * sch.b)) := Nat.mul_le_mul_left 10 h1
        _ = 50 * (D + 2) * sch.b := by ring
    have h3 : (50 * (D + 2) + 80) * sch.b = 50 * (D + 2) * sch.b + 80 * sch.b := by ring
    have := sch.hb
    rw [subPermExtSpace_eq]; omega
  have hceil_pos : 1 ≤ ⌈(N : ℝ) ^ (1 - δ)⌉₊ := by
    have hpos : (0 : ℝ) < (N : ℝ) ^ (1 - δ) :=
      Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
    exact Nat.ceil_pos.mpr hpos
  have hsp_le_const : subPermBoxdotSpace sch.H L sch.b sch.cs.length ≤
      subPermConstSpace δ * ⌈(N : ℝ) ^ (1 - δ)⌉₊ := by
    have hb_le : sch.b ≤ max 2 N0 * ⌈(N : ℝ) ^ (1 - δ)⌉₊ := hspec.2.2.1
    have hunit_le : unitMongeRecSpace sch.H L sch.b sch.cs.length ≤
        unitMongeConstSpace δ * ⌈(N : ℝ) ^ (1 - δ)⌉₊ := hcap.2.2.2.2.2.2.2
    have hE1 : subPermExtSpace sch.H L sch.b + 12 * sch.b + 16 ≤
        (50 * (D + 2) + 80) * max 2 N0 * ⌈(N : ℝ) ^ (1 - δ)⌉₊ := by
      calc subPermExtSpace sch.H L sch.b + 12 * sch.b + 16
          ≤ (50 * (D + 2) + 80) * sch.b := hExt_le_b
        _ ≤ (50 * (D + 2) + 80) * (max 2 N0 * ⌈(N : ℝ) ^ (1 - δ)⌉₊) :=
            Nat.mul_le_mul_left _ hb_le
        _ = (50 * (D + 2) + 80) * max 2 N0 * ⌈(N : ℝ) ^ (1 - δ)⌉₊ := by ring
    have hE2 : 40 * sch.b + 32 ≤ 100 * max 2 N0 * ⌈(N : ℝ) ^ (1 - δ)⌉₊ := by
      have h1 : 40 * sch.b ≤ 40 * (max 2 N0 * ⌈(N : ℝ) ^ (1 - δ)⌉₊) := Nat.mul_le_mul_left 40 hb_le
      have h2 : 32 ≤ 60 * (max 2 N0 * ⌈(N : ℝ) ^ (1 - δ)⌉₊) := by
        have : 2 ≤ max 2 N0 := le_max_left 2 N0
        have : 2 ≤ max 2 N0 * ⌈(N : ℝ) ^ (1 - δ)⌉₊ := by nlinarith
        omega
      have h3 : 40 * (max 2 N0 * ⌈(N : ℝ) ^ (1 - δ)⌉₊) + 60 * (max 2 N0 * ⌈(N : ℝ) ^ (1 - δ)⌉₊) =
          100 * max 2 N0 * ⌈(N : ℝ) ^ (1 - δ)⌉₊ := by ring
      omega
    have hExpand : subPermConstSpace δ * ⌈(N : ℝ) ^ (1 - δ)⌉₊ =
        2 * (unitMongeConstSpace δ * ⌈(N : ℝ) ^ (1 - δ)⌉₊ +
          (50 * (D + 2) + 80) * max 2 N0 * ⌈(N : ℝ) ^ (1 - δ)⌉₊) +
        100 * max 2 N0 * ⌈(N : ℝ) ^ (1 - δ)⌉₊ := by
      dsimp only [subPermConstSpace, D, N0]; ring
    dsimp only [subPermBoxdotSpace]; omega
  have hS_w : subPermBoxdotSpace sch.H L sch.b sch.cs.length < 2 ^ w := by
    let wU := unitMongeWordCoeff δ * l
    have h2wU_pos : 1 ≤ 2 ^ wU := Nat.one_le_two_pow
    have h2w_ge : 2 ^ 16 * (2 ^ wU * 2 ^ wU) ≤ 2 ^ w := by
      calc 2 ^ 16 * (2 ^ wU * 2 ^ wU) = 2 ^ (16 + (wU + wU)) := by
            rw [← pow_add, ← pow_add]
        _ ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) (by dsimp only [wU]; omega)
    have hunit_lt : unitMongeRecSpace sch.H L sch.b sch.cs.length < 2 ^ wU := hcap0.2.2.2.2.2.1
    have hL_lt : L < 2 ^ wU := hcap0.2.1
    have hH_lt : sch.H < 2 ^ wU := hcap0.2.2.1
    have hb_lt : sch.b < 2 ^ wU := by
      have : sch.b ≤ sch.cs.prod * sch.b := Nat.le_mul_of_pos_left sch.b sch.prod_pos
      have := hcap0.2.2.2.2.1; dsimp only [sch, wU] at *; omega
    have hLH_lt : (L + 1) * sch.H ≤ 2 * (2 ^ wU * 2 ^ wU) := by
      have h1 : L + 1 ≤ 2 * 2 ^ wU := by omega
      calc (L + 1) * sch.H ≤ (2 * 2 ^ wU) * (2 ^ wU) := Nat.mul_le_mul h1 (le_of_lt hH_lt)
        _ = 2 * (2 ^ wU * 2 ^ wU) := by ring
    have h1_le_sq : 1 ≤ 2 ^ wU * 2 ^ wU := Nat.mul_pos h2wU_pos h2wU_pos
    have h2wU_le_sq : 2 ^ wU ≤ 2 ^ wU * 2 ^ wU := Nat.le_mul_of_pos_right _ h2wU_pos
    have hbound : subPermBoxdotSpace sch.H L sch.b sch.cs.length ≤ 200 * (2 ^ wU * 2 ^ wU) := by
      simp only [subPermBoxdotSpace, subPermExtSpace_eq]; omega
    have h200 : 200 * (2 ^ wU * 2 ^ wU) < 2 ^ 16 * (2 ^ wU * 2 ^ wU) :=
      Nat.mul_lt_mul_of_pos_right (by decide) h1_le_sq
    exact lt_of_le_of_lt hbound (lt_of_lt_of_le h200 h2w_ge)
  let P0 := subPermBoxdotCoreProto n₂ sch.H sch.G sch.qG sch.b T sch.H L w sch.cs
    (fun c hc ↦ (sch.hcs c hc).1)
  let rActual := subPermBoxdotRounds L T sch.cs.length
  have hR_le : rActual ≤ subPermConstRounds δ := by
    dsimp only [rActual, subPermConstRounds, subPermBoxdotRounds, L, T, D]
    have h1 := colSortRounds_mono hlen_le
    have h2 := unitMongeRecRounds_mono (L₁ := scaleDepthBound δ + 1) (L₂ := scaleDepthBound δ + 1)
      (T₁ := sch.cs.length + 16) (T₂ := scaleDepthBound δ + 16) le_rfl (by omega) hlen_le
    dsimp only [D] at h1 h2
    omega
  refine ⟨sch.cs.prod, sch.b, subPermConstSpace δ * ⌈(N : ℝ) ^ (1 - δ)⌉₊,
    P0.padRounds rActual,
    sch.prod_pos, sch.hb, sch.hnm, hspec.2.1, le_rfl,
    fun P_A P_B xsA xsB hA_in hB_in ↦ ?_⟩
  have hcore := subPermBoxdotCore_correct_and_space sch.hH sch.hG sch.hb
    (by have := sch.hH; omega) (by omega) sch.cs sch.hcs
    (fun hne ↦ by
      rcases sch.hgrid hne with ⟨h1, h2, h3⟩
      exact ⟨h1, h2, h3, hspec.2.2.2.2.2 hne⟩)
    (le_trans hn₁N sch.hnm) (le_trans hn₂N sch.hnm) (le_trans hn₃N sch.hnm)
    (le_trans sch.prod_le_H_pow (Nat.pow_le_pow_right (by have := sch.hH; omega)
      (le_trans hlen_le (Nat.le_succ _))))
    hcap.2.2.2.2.2.2.1 hcap.1 hcap.2.1 hcap.2.2.1 hcap.2.2.2.1 hcap.2.2.2.2.1 hS_w
    P_A P_B xsA xsB hA_in hB_in
  refine ⟨fun u ↦ ?_, ?_⟩
  · rw [MPCProtocol.run_padRounds _ _ hR_le]; exact hcore.1 u
  · exact MPCProtocol.respectsSpace_padRounds
      (MPCProtocol.respectsSpace_mono hcore.2 hsp_le_const) hR_le

end MainExtTheorem

end Papers.arxiv_2404_13486
