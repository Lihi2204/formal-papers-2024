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

public import Papers.arxiv_2404_13486.BatchedSubPermRight
public import Papers.arxiv_2404_13486.UnitMongeMPC

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2404_13486.UnitMongeStepEnumCols

/-!
# Batched Block-Diagonal Sub-Permutation Multiplication Protocol

This module implements:
1. `recoverBatchedBoxdotProto`: a 6-round sorting-free deterministic MPC protocol recovering
   `blockSubPermCol P (fun t ↦ boxdot (A t) (B t))` from `(σC, blockRowEmb P A, blockColEmb P B)`.
2. `batchedBlockBoxdotProto`: the full `O_δ(1)`-round deterministic MPC protocol computing
   all block-diagonal sub-permutation products `boxdot (A t) (B t)` in parallel across a
   `BlockPartition n`, via one call each to `buildBatchedLeftExtProto`, `buildBatchedRightExtProto`,
   `unitMongePadProto`, and `recoverBatchedBoxdotProto`.

## Main definitions

- `recoverBatchedRounds`, `recoverBatchedSpace`: round count (`6`) and space bound (`16 * b + 8`).
- `recoverBatchedBoxdotProto`: 6-round sorting-free batched recovery protocol.
- `batchedBlockBoxdotRounds`, `batchedBlockBoxdotSpace`: uniform round and space bounds.
- `batchedBlockBoxdotProto`: full batched block-diagonal sub-permutation multiplication protocol.

## Main results

- `recoverBatchedBoxdot_correct_and_space`: exact correctness and space bound of recovery.
- `batchedBlockBoxdot_correct_and_space`: exact correctness and space bound of batched `boxdot`.
-/

public section

namespace Papers.arxiv_2404_13486

section RecoverBatchedBoxdot

/-- Round count of `recoverBatchedBoxdotProto`. -/
@[expose] def recoverBatchedRounds : ℕ := 6

/-- Local space bound of `recoverBatchedBoxdotProto`. -/
@[expose] def recoverBatchedSpace (b : ℕ) : ℕ := 16 * b + 8

/-- 6-round sorting-free deterministic MPC protocol recovering
`blockSubPermCol P (fun t ↦ boxdot (A t) (B t))` from
`wvec3 (σC x') (blockRowEmb P A x') (blockColEmb P B x')` in `distArray b`. -/
def recoverBatchedBoxdotProto (n m b w : ℕ) : MPCProtocol m (Fin (2 ^ w)) :=
  let z := encodeNatWord w 0
  let p0 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦ packPair w mem mem
  let emitQuery : Fin m → List (Fin (2 ^ w)) → List (Fin m × WVec w 2) := fun _ mem ↦
    (decodeStream 3 (by decide) (WVec.ofList? 3) mem).filterMap fun v ↦
      let y' := (v.toList.getD 0 z).val
      let r := (v.toList.getD 1 z).val
      if h : r < n ∧ y' / b < m then
        some (⟨y' / b, h.2⟩, wvec2 (encodeNatWord w y') (encodeNatWord w r))
      else none
  let p1 : MPCProtocol m (Fin (2 ^ w)) := (routeWVecMap emitQuery).withSaved 1
  let emitAns : Fin m → List (Fin (2 ^ w)) → List (Fin m × WVec w 2) := fun _ mem ↦
    let (qW, savedW) := unpackPair mem
    let queries := decodeStream 2 (by decide) (WVec.ofList? 2) qW
    let saved := decodeStream 3 (by decide) (WVec.ofList? 3) savedW
    queries.filterMap fun q ↦
      let y' := (q.toList.getD 0 z).val
      let r := (q.toList.getD 1 z).val
      let c := ((saved.getD (y' % b) (WVec.zero w 3)).toList.getD 2 z).val
      if h : c < n ∧ r / b < m then
        some (⟨r / b, h.2⟩, wvec2 (encodeNatWord w r) (encodeNatWord w c))
      else none
  let p2 : MPCProtocol m (Fin (2 ^ w)) := routeWVecMap emitAns
  let p3 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    let ans := decodeStream 2 (by decide) (WVec.ofList? 2) mem
    (List.finRange (min b (n - u.val * b))).map fun off ↦
      let x := u.val * b + off.val
      match ans.find? fun a ↦ decide ((a.toList.getD 0 z).val = x) with
      | some a => a.toList.getD 1 z
      | none => encodeNatWord w n
  p0.seq 1 (p1.seq 3 (p2.seq 1 p3))

private lemma blockRowEmb_inj {n : ℕ} (P : BlockPartition n)
    (A : ∀ t : Fin P.sizes.length, Fin P.sizes[t.val] ≃. Fin P.sizes[t.val])
    {x₁' x₂' : Fin n} (h1 : blockRowEmb P A x₁' < n)
    (heq : blockRowEmb P A x₁' = blockRowEmb P A x₂') : x₁' = x₂' := by
  let t₁ := P.blockOf x₁'; let r₁' := P.localIdx x₁'
  let t₂ := P.blockOf x₂'; let r₂' := P.localIdx x₂'
  have hx₁ := (P.blockOf_spec x₁').2.2
  have hx₂ := (P.blockOf_spec x₂').2.2
  have h1' : blockRowEmb P A (P.globalIdx t₁ r₁') < n := hx₁.symm ▸ h1
  have heq' : blockRowEmb P A (P.globalIdx t₁ r₁') = blockRowEmb P A (P.globalIdx t₂ r₂') := by
    rw [hx₁, hx₂]; exact heq
  rw [blockRowEmb_globalIdx] at h1' heq'
  rw [blockRowEmb_globalIdx] at heq'
  by_cases hg1 : P.sizes[t₁.val] - (subPermNonzeros (A t₁)).length ≤ r₁'.val
  · simp only [hg1, ↓reduceDIte] at h1' heq'
    by_cases hg2 : P.sizes[t₂.val] - (subPermNonzeros (A t₂)).length ≤ r₂'.val
    · simp only [hg2, ↓reduceDIte] at heq'
      have hgl : P.globalIdx t₁ (compactLeftEmb (A t₁)
          ⟨r₁'.val - (P.sizes[t₁.val] - (subPermNonzeros (A t₁)).length), by
            have := le_trans (subPermNonzeros_spec (A t₁)).2.2.2 (min_le_left ..)
            have hr₁_lt : r₁'.val < P.sizes[t₁.val] := r₁'.isLt; omega⟩) =
        P.globalIdx t₂ (compactLeftEmb (A t₂)
          ⟨r₂'.val - (P.sizes[t₂.val] - (subPermNonzeros (A t₂)).length), by
            have := le_trans (subPermNonzeros_spec (A t₂)).2.2.2 (min_le_left ..)
            have hr₂_lt : r₂'.val < P.sizes[t₂.val] := r₂'.isLt; omega⟩) := Fin.ext heq'
      have hinj := P.globalIdx_inj hgl
      have hsame : ∀ (ta tb : Fin P.sizes.length) (ht : ta = tb)
          (ra : Fin P.sizes[ta.val]) (rb : Fin P.sizes[tb.val])
          (ha : P.sizes[ta.val] - (subPermNonzeros (A ta)).length ≤ ra.val)
          (hb' : P.sizes[tb.val] - (subPermNonzeros (A tb)).length ≤ rb.val),
          (compactLeftEmb (A ta) ⟨ra.val - (P.sizes[ta.val] - (subPermNonzeros (A ta)).length),
            by have := le_trans (subPermNonzeros_spec (A ta)).2.2.2 (min_le_left ..)
               have := ra.isLt; omega⟩).val =
          (compactLeftEmb (A tb) ⟨rb.val - (P.sizes[tb.val] - (subPermNonzeros (A tb)).length),
            by have := le_trans (subPermNonzeros_spec (A tb)).2.2.2 (min_le_left ..)
               have := rb.isLt; omega⟩).val →
          P.globalIdx ta ra = P.globalIdx tb rb := by
        intro ta tb ht ra rb ha hb' hval; subst ht
        have hi := congrArg Fin.val ((compactLeftEmb (A ta)).injective (Fin.ext hval))
        dsimp only [Fin.val_mk] at hi
        rw [Fin.ext (show ra.val = rb.val by omega)]
      rw [← hx₁, ← hx₂]
      exact hsame t₁ t₂ hinj.1 r₁' r₂' hg1 hg2 hinj.2
    · simp only [hg2, ↓reduceDIte] at heq'; omega
  · simp only [hg1, ↓reduceDIte] at h1'; omega

private lemma blockRowEmb_le {n : ℕ} (P : BlockPartition n)
    (A : ∀ t : Fin P.sizes.length, Fin P.sizes[t.val] ≃. Fin P.sizes[t.val]) (x' : Fin n) :
    blockRowEmb P A x' ≤ n := by
  have hx' := (P.blockOf_spec x').2.2
  rw [← hx', blockRowEmb_globalIdx]
  dsimp only []
  split_ifs with h
  · exact le_of_lt (P.globalIdx _ _).isLt
  · exact le_rfl

private lemma blockColEmb_le {n : ℕ} (P : BlockPartition n)
    (B : ∀ t : Fin P.sizes.length, Fin P.sizes[t.val] ≃. Fin P.sizes[t.val]) (y' : Fin n) :
    blockColEmb P B y' ≤ n := by
  have hy' := (P.blockOf_spec y').2.2
  rw [← hy', blockColEmb_globalIdx]
  dsimp only []
  split_ifs with h
  · exact le_of_lt (P.globalIdx _ _).isLt
  · exact le_rfl

private lemma permBoxdot_extendBlockDiag_blockOf {n : ℕ} (P : BlockPartition n)
    (A B : ∀ t : Fin P.sizes.length, Fin P.sizes[t.val] ≃. Fin P.sizes[t.val]) (x' : Fin n) :
    P.blockOf (permBoxdot (extendLeftBlockDiag P A) (extendRightBlockDiag P B) x') =
      P.blockOf x' := by
  let σA_loc : ∀ t : Fin P.sizes.length, Equiv.Perm (Fin P.sizes[t.val]) := fun t ↦
    extendLeftSubPerm (compactLeftSubPerm (A t)) fun i ↦
      ⟨((subPermNonzeros (A t))[i.val]).2, (compactLeft_spec (A t)).2.2 i⟩
  let σB_loc : ∀ t : Fin P.sizes.length, Equiv.Perm (Fin P.sizes[t.val]) := fun t ↦
    extendRightSubPerm (compactRightSubPerm (B t)) fun j ↦
      ⟨((subPermNonzerosCol (B t))[j.val]).2, (compactRight_spec (B t)).2.2 j⟩
  have hEA : extendLeftBlockDiag P A = blockDiagPermOf P σA_loc := by
    ext z
    have hz := (P.blockOf_spec z).2.2
    rw [← hz, extendLeftBlockDiag_globalIdx, blockDiagPermOf_globalIdx]
  have hEB : extendRightBlockDiag P B = blockDiagPermOf P σB_loc := by
    ext z
    have hz := (P.blockOf_spec z).2.2
    rw [← hz, extendRightBlockDiag_globalIdx, blockDiagPermOf_globalIdx]
  have hx' := (P.blockOf_spec x').2.2
  rw [hEA, hEB, permBoxdot_blockDiagPermOf]
  have hstep := congrArg (blockDiagPermOf P fun t ↦ permBoxdot (σA_loc t) (σB_loc t)) hx'.symm
  rw [hstep, blockDiagPermOf_globalIdx, P.blockOf_globalIdx]

private lemma blockSubPermCol_boxdot_eq_iff {n : ℕ} (P : BlockPartition n)
    (A B : ∀ t : Fin P.sizes.length, Fin P.sizes[t.val] ≃. Fin P.sizes[t.val])
    (x : Fin n) (cVal : ℕ) (hc_lt : cVal < n) :
    let σC := permBoxdot (extendLeftBlockDiag P A) (extendRightBlockDiag P B)
    blockSubPermCol P (fun t ↦ boxdot (A t) (B t)) x = cVal ↔
      ∃ x' : Fin n, blockRowEmb P A x' = x.val ∧ blockColEmb P B (σC x') = cVal := by
  intro σC
  let t := P.blockOf x
  let r := P.localIdx x
  have hx_eq : P.globalIdx t r = x := (P.blockOf_spec x).2.2
  constructor
  · intro hcol
    have hcol' : blockSubPermCol P (fun t ↦ boxdot (A t) (B t)) (P.globalIdx t r) = cVal :=
      hx_eq.symm ▸ hcol
    rw [blockSubPermCol_globalIdx] at hcol'
    cases hbd : boxdot (A t) (B t) r with
    | none => rw [hbd, Option.elim_none] at hcol'; omega
    | some c =>
      rw [hbd, Option.elim_some] at hcol'
      rcases (permBoxdot_extendBlockDiag_recover P A B t r c).mp hbd with ⟨i, j, hr, hc, hσ⟩
      have hkA_le : (subPermNonzeros (A t)).length ≤ P.sizes[t.val] :=
        le_trans (subPermNonzeros_spec (A t)).2.2.2 (min_le_left ..)
      have hkB_le : (subPermNonzerosCol (B t)).length ≤ P.sizes[t.val] :=
        le_trans (subPermNonzerosCol_spec (B t)).2.2.2 (min_le_left ..)
      let x' := P.globalIdx t ⟨i.val + (P.sizes[t.val] - (subPermNonzeros (A t)).length), by omega⟩
      refine ⟨x', ?_, ?_⟩
      · dsimp only [x']; rw [blockRowEmb_globalIdx]
        have hge : P.sizes[t.val] - (subPermNonzeros (A t)).length ≤
            i.val + (P.sizes[t.val] - (subPermNonzeros (A t)).length) := Nat.le_add_left ..
        simp only [hge, ↓reduceDIte]
        have hi_eq : (⟨i.val + (P.sizes[t.val] - (subPermNonzeros (A t)).length) -
            (P.sizes[t.val] - (subPermNonzeros (A t)).length), by omega⟩ :
            Fin (subPermNonzeros (A t)).length) = i := Fin.ext (by dsimp only [Fin.val_mk]; omega)
        rw [hi_eq, hr, hx_eq]
      · dsimp only [σC, x']; rw [hσ, blockColEmb_globalIdx]
        have hj_lt : j.val < (subPermNonzerosCol (B t)).length := j.isLt
        simp only [hj_lt, ↓reduceDIte]
        have hj_eq : (⟨j.val, hj_lt⟩ : Fin (subPermNonzerosCol (B t)).length) = j := Fin.ext rfl
        rw [hj_eq, hc, hcol']
  · rintro ⟨x', hre, hce⟩
    let t₁ := P.blockOf x'
    let r₁' := P.localIdx x'
    have hx'_eq : P.globalIdx t₁ r₁' = x' := (P.blockOf_spec x').2.2
    have hre' : blockRowEmb P A (P.globalIdx t₁ r₁') = (P.globalIdx t r).val := by
      rw [hx'_eq, hx_eq]; exact hre
    rw [blockRowEmb_globalIdx] at hre'
    by_cases hge : P.sizes[t₁.val] - (subPermNonzeros (A t₁)).length ≤ r₁'.val
    · simp only [hge, ↓reduceDIte] at hre'
      have hkA_le : (subPermNonzeros (A t₁)).length ≤ P.sizes[t₁.val] :=
        le_trans (subPermNonzeros_spec (A t₁)).2.2.2 (min_le_left ..)
      have hr₁'_lt : r₁'.val < P.sizes[t₁.val] := r₁'.isLt
      let i₁ : Fin (subPermNonzeros (A t₁)).length :=
        ⟨r₁'.val - (P.sizes[t₁.val] - (subPermNonzeros (A t₁)).length), by omega⟩
      have hinj := P.globalIdx_inj (Fin.ext hre')
      have ht_eq : t₁ = t := hinj.1
      have hblk_y' : P.blockOf (σC x') = t := by
        rw [permBoxdot_extendBlockDiag_blockOf]; exact ht_eq
      let y' := σC x'
      let c₁' := P.localIdx y'
      have hy'_eq : P.globalIdx (P.blockOf y') c₁' = y' := (P.blockOf_spec y').2.2
      have hce' : blockColEmb P B (P.globalIdx (P.blockOf y') c₁') = cVal := by
        rw [hy'_eq]; exact hce
      rw [blockColEmb_globalIdx] at hce'
      by_cases hlt_j : c₁'.val < (subPermNonzerosCol (B (P.blockOf y'))).length
      · simp only [hlt_j, ↓reduceDIte] at hce'
        have hstep : ∀ (ta tb : Fin P.sizes.length) (ht1 : ta = t) (ht2 : tb = t)
            (ra : Fin P.sizes[ta.val]) (cb : Fin P.sizes[tb.val])
            (hge' : P.sizes[ta.val] - (subPermNonzeros (A ta)).length ≤ ra.val)
            (hlt' : cb.val < (subPermNonzerosCol (B tb)).length),
            (compactLeftEmb (A ta) ⟨ra.val - (P.sizes[ta.val] - (subPermNonzeros (A ta)).length),
              by have := le_trans (subPermNonzeros_spec (A ta)).2.2.2 (min_le_left ..)
                 have := ra.isLt; omega⟩).val = r.val →
            σC (P.globalIdx ta ra) = P.globalIdx tb cb →
            (P.globalIdx tb (compactRightEmb (B tb) ⟨cb.val, hlt'⟩)).val = cVal →
            blockSubPermCol P (fun s ↦ boxdot (A s) (B s)) (P.globalIdx t r) = cVal := by
          intro ta tb ht1 ht2 ra cb hge' hlt' hr_eq hσ_eq hc_eq
          subst ht1; subst ht2
          have hkA' : (subPermNonzeros (A t)).length ≤ P.sizes[t.val] :=
            le_trans (subPermNonzeros_spec (A t)).2.2.2 (min_le_left ..)
          let i : Fin (subPermNonzeros (A t)).length :=
            ⟨ra.val - (P.sizes[t.val] - (subPermNonzeros (A t)).length),
              by have hra : ra.val < P.sizes[t.val] := ra.isLt; omega⟩
          let j : Fin (subPermNonzerosCol (B t)).length := ⟨cb.val, hlt'⟩
          let c := compactRightEmb (B t) j
          have hra_mk : ra = ⟨i.val + (P.sizes[t.val] - (subPermNonzeros (A t)).length),
              by dsimp only [i]; omega⟩ := Fin.ext (by dsimp only [i]; omega)
          have hcb_mk : cb = ⟨j.val, by
              have := le_trans (subPermNonzerosCol_spec (B t)).2.2.2 (min_le_left ..)
              have := j.isLt; omega⟩ := Fin.ext rfl
          have hbd : boxdot (A t) (B t) r = some c :=
            (permBoxdot_extendBlockDiag_recover P A B t r c).mpr
              ⟨i, j, Fin.ext hr_eq, rfl, by rw [← hra_mk, ← hcb_mk]; exact hσ_eq⟩
          rw [blockSubPermCol_globalIdx, hbd, Option.elim_some]
          exact hc_eq
        have hcol_r := hstep t₁ (P.blockOf y') ht_eq hblk_y' r₁' c₁' hge hlt_j hinj.2
          (by rw [hx'_eq, hy'_eq]) hce'
        rwa [hx_eq] at hcol_r
      · simp only [hlt_j, ↓reduceDIte] at hce'; omega
    · simp only [hge, ↓reduceDIte] at hre'; have := (P.globalIdx t r).isLt; omega

/-- Exact correctness and space bound of `recoverBatchedBoxdotProto`. -/
theorem recoverBatchedBoxdot_correct_and_space {n m b w : ℕ}
    (hb : 0 < b) (hn : n ≤ m * b) (h1 : 1 < 2 ^ w)
    (hS_w : recoverBatchedSpace b < 2 ^ w) (hn_w : n + 1 < 2 ^ w)
    (P : BlockPartition n)
    (A B : ∀ t : Fin P.sizes.length, Fin P.sizes[t.val] ≃. Fin P.sizes[t.val]) :
    let σC := permBoxdot (extendLeftBlockDiag P A) (extendRightBlockDiag P B)
    let inVec : Fin n → WVec w 3 := fun x' ↦
      wvec3 (encodeNatWord w (σC x').val)
        (encodeNatWord w (blockRowEmb P A x'))
        (encodeNatWord w (blockColEmb P B x'))
    let init : Fin m → List (Fin (2 ^ w)) := fun u ↦ (distArray b inVec u).flatMap WVec.toList
    (∀ u : Fin m, (recoverBatchedBoxdotProto n m b w).run init recoverBatchedRounds u =
      distArray b (fun x ↦ encodeNatWord w (blockSubPermCol P (fun t ↦ boxdot (A t) (B t)) x)) u) ∧
    (recoverBatchedBoxdotProto n m b w).RespectsSpace init recoverBatchedRounds
      (recoverBatchedSpace b) := by
  intro σC inVec init
  let z := encodeNatWord w 0
  let S := recoverBatchedSpace b
  have hn_lt : n < 2 ^ w := by omega
  have hdiv_b : ∀ x : ℕ, x < n → x / b < m := fun x hx ↦
    Nat.div_lt_of_lt_mul (mul_comm m b ▸ lt_of_lt_of_le hx hn)
  let p0 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦ packPair w mem mem
  let emitQuery : Fin m → List (Fin (2 ^ w)) → List (Fin m × WVec w 2) := fun _ mem ↦
    (decodeStream 3 (by decide) (WVec.ofList? 3) mem).filterMap fun v ↦
      let y' := (v.toList.getD 0 z).val
      let r := (v.toList.getD 1 z).val
      if h : r < n ∧ y' / b < m then
        some (⟨y' / b, h.2⟩, wvec2 (encodeNatWord w y') (encodeNatWord w r))
      else none
  let p1 : MPCProtocol m (Fin (2 ^ w)) := (routeWVecMap emitQuery).withSaved 1
  let emitAns : Fin m → List (Fin (2 ^ w)) → List (Fin m × WVec w 2) := fun _ mem ↦
    let (qW, savedW) := unpackPair mem
    let queries := decodeStream 2 (by decide) (WVec.ofList? 2) qW
    let saved := decodeStream 3 (by decide) (WVec.ofList? 3) savedW
    queries.filterMap fun q ↦
      let y' := (q.toList.getD 0 z).val
      let r := (q.toList.getD 1 z).val
      let c := ((saved.getD (y' % b) (WVec.zero w 3)).toList.getD 2 z).val
      if h : c < n ∧ r / b < m then
        some (⟨r / b, h.2⟩, wvec2 (encodeNatWord w r) (encodeNatWord w c))
      else none
  let p2 : MPCProtocol m (Fin (2 ^ w)) := routeWVecMap emitAns
  let p3 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    let ans := decodeStream 2 (by decide) (WVec.ofList? 2) mem
    (List.finRange (min b (n - u.val * b))).map fun off ↦
      let x := u.val * b + off.val
      match ans.find? fun a ↦ decide ((a.toList.getD 0 z).val = x) with
      | some a => a.toList.getD 1 z
      | none => encodeNatWord w n
  have hinit_len : ∀ u, (init u).length ≤ 3 * b := fun u ↦ by
    dsimp only [init]; rw [length_flatMap_wvec]; have := distArray_length_le hb inVec u; omega
  let st0 : Fin m → List (Fin (2 ^ w)) := fun u ↦ packPair w (init u) (init u)
  have hp0_run : p0.run init 1 = st0 := funext fun u ↦ by rw [MPCProtocol.run_localStep]
  have hp0_sp : p0.RespectsSpace init 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by have := hinit_len u; dsimp only [S, recoverBatchedSpace]; omega)
      (fun u ↦ by
        dsimp only [S, recoverBatchedSpace]; rw [packPair_length]; have := hinit_len u; omega)
  have hemitQ : ∀ u, emitQuery u (init u) = (distArray b (fun x' : Fin n ↦
      if blockRowEmb P A x' < n then
        some ((⟨(σC x').val / b, hdiv_b _ (σC x').isLt⟩ : Fin m),
          wvec2 (encodeNatWord w (σC x').val) (encodeNatWord w (blockRowEmb P A x')))
      else none) u).filterMap id := fun u ↦ by
    dsimp only [emitQuery, init]
    rw [decodeStream_wvec (by decide), distArray_eq_filterMap, distArray_eq_filterMap,
      List.filterMap_filterMap, List.filterMap_filterMap]
    refine List.filterMap_congr fun x' _ ↦ ?_
    by_cases hd : x'.val / b = u.val
    · simp only [hd, ↓reduceIte, Option.bind_some, inVec, wvec3_getD_0, wvec3_getD_1,
        encodeNatWord_val (lt_trans (σC x').isLt hn_lt),
        encodeNatWord_val (lt_of_le_of_lt (blockRowEmb_le P A x') hn_lt), id_eq]
      by_cases hr : blockRowEmb P A x' < n
      · have hdv := hdiv_b _ (σC x').isLt
        simp only [hr, hdv, and_self, ↓reduceDIte, ↓reduceIte]
      · simp only [hr, false_and, ↓reduceDIte, ↓reduceIte]
    · simp [hd]
  let recvQ : Fin m → List (WVec w 2) := fun v ↦
    (List.finRange n).filterMap fun x' : Fin n ↦
      if blockRowEmb P A x' < n ∧ (σC x').val / b = v.val then
        some (wvec2 (encodeNatWord w (σC x').val) (encodeNatWord w (blockRowEmb P A x')))
      else none
  have hrecvQ_eq : ∀ v,
      ((List.finRange m).flatMap fun u ↦
        (emitQuery u (init u)).filterMap fun p ↦ if p.1 = v then some p.2 else none) =
      recvQ v := fun v ↦ by
    simp_rw [hemitQ]
    rw [← List.filterMap_flatMap]
    have hflat : ((List.finRange m).flatMap fun u ↦
        (distArray b (fun x' : Fin n ↦
          if blockRowEmb P A x' < n then
            some ((⟨(σC x').val / b, hdiv_b _ (σC x').isLt⟩ : Fin m),
              wvec2 (encodeNatWord w (σC x').val) (encodeNatWord w (blockRowEmb P A x')))
          else none) u).filterMap id) =
        (List.finRange n).filterMap fun x' : Fin n ↦
          if blockRowEmb P A x' < n then
            some ((⟨(σC x').val / b, hdiv_b _ (σC x').isLt⟩ : Fin m),
              wvec2 (encodeNatWord w (σC x').val) (encodeNatWord w (blockRowEmb P A x')))
          else none := by
      rw [← List.filterMap_flatMap, distArray_flatMap_eq hb hn, List.ofFn_eq_map,
        List.filterMap_map]
      rfl
    rw [hflat, List.filterMap_filterMap]
    refine List.filterMap_congr fun x' _ ↦ ?_
    by_cases hr : blockRowEmb P A x' < n
    · by_cases hd : (σC x').val / b = v.val <;> simp [hr, hd, Fin.ext_iff]
    · simp [hr]
  have hrecvQ_len : ∀ v, (recvQ v).length ≤ b := fun v ↦ by
    dsimp only [recvQ]
    have hkey_eq : ((List.finRange n).filterMap fun x' : Fin n ↦
        if blockRowEmb P A x' < n ∧ (σC x').val / b = v.val then
          some (wvec2 (encodeNatWord w (σC x').val) (encodeNatWord w (blockRowEmb P A x')))
        else none).length =
      ((List.finRange n).filterMap fun x' : Fin n ↦
        if blockRowEmb P A x' < n ∧ (σC x').val / b = v.val then
          some (⟨(σC x').val % b, Nat.mod_lt _ hb⟩ : Fin b)
        else none).length := by
      generalize List.finRange n = l
      induction l with
      | nil => rfl
      | cons x' tl ih =>
        by_cases hc : blockRowEmb P A x' < n ∧ (σC x').val / b = v.val
        · simp only [List.filterMap_cons, hc, and_self, ↓reduceIte, List.length_cons, ih]
        · simp only [List.filterMap_cons, hc, ↓reduceIte, ih]
    rw [hkey_eq]
    have hle := filterMap_flatMap_length_le_card (List.finRange n)
      (fun x' : Fin n ↦
        if blockRowEmb P A x' < n ∧ (σC x').val / b = v.val then
          some (⟨(σC x').val % b, Nat.mod_lt _ hb⟩ : Fin b)
        else none)
      (fun x₁ _ x₂ _ hEq hsome ↦ by
        by_cases hc1 : blockRowEmb P A x₁ < n ∧ (σC x₁).val / b = v.val
        · by_cases hc2 : blockRowEmb P A x₂ < n ∧ (σC x₂).val / b = v.val
          · simp only [hc1, hc2, and_self, ↓reduceIte, Option.some.injEq, Fin.ext_iff] at hEq
            have heq : σC x₁ = σC x₂ := Fin.ext (by
              rw [← Nat.div_add_mod (σC x₁).val b, ← Nat.div_add_mod (σC x₂).val b,
                hc1.2, hc2.2, hEq])
            exact σC.injective heq
          · simp [hc1, hc2] at hEq
        · simp [hc1] at hsome)
      (List.nodup_finRange n)
    simpa [Fintype.card_fin] using hle
  have hp1_in_sp : (routeWVecMap emitQuery).RespectsSpace init 1 (3 * b) :=
    routeWVecMap_respectsSpace _ _ _ hinit_len
      (fun u ↦ by
        rw [hemitQ u]
        exact le_trans (Nat.mul_le_mul_left 2
          (le_trans (List.length_filterMap_le ..) (distArray_length_le hb _ u))) (by omega))
      (fun v ↦ by rw [hrecvQ_eq v]; have := hrecvQ_len v; omega)
  have hp1_res := MPCProtocol.withSaved_run_and_space h1
    (by dsimp only [S, recoverBatchedSpace] at hS_w; omega) hp1_in_sp hinit_len
  let st1 : Fin m → List (Fin (2 ^ w)) := fun v ↦
    packPair w ((recvQ v).flatMap WVec.toList) (init v)
  have hp1_run : p1.run st0 3 = st1 := funext fun v ↦ by
    have h := hp1_res.1 v; rw [routeWVecMap_run, hrecvQ_eq v] at h; exact h
  have hp1_sp : p1.RespectsSpace st0 3 S :=
    MPCProtocol.respectsSpace_mono hp1_res.2 (by dsimp only [S, recoverBatchedSpace]; omega)
  have hemitA : ∀ v : Fin m, emitAns v (st1 v) =
      (List.finRange n).filterMap fun x' : Fin n ↦
        if h : blockRowEmb P A x' < n ∧ (σC x').val / b = v.val ∧
            blockColEmb P B (σC x') < n then
          some ((⟨blockRowEmb P A x' / b, hdiv_b _ h.1⟩ : Fin m),
            wvec2 (encodeNatWord w (blockRowEmb P A x'))
              (encodeNatWord w (blockColEmb P B (σC x'))))
        else none := fun v ↦ by
    dsimp only [emitAns, st1, init]
    have hlen_q : ((recvQ v).flatMap WVec.toList).length < 2 ^ w := by
      rw [length_flatMap_wvec]; have := hrecvQ_len v
      dsimp only [S, recoverBatchedSpace] at hS_w; omega
    rw [unpackPair_packPair hlen_q, decodeStream_wvec (by decide), decodeStream_wvec (by decide)]
    dsimp only [recvQ]
    rw [List.filterMap_filterMap]
    refine List.filterMap_congr fun x' _ ↦ ?_
    by_cases hc : blockRowEmb P A x' < n ∧ (σC x').val / b = v.val
    · have hmod_lt : (σC x').val % b < (distArray b inVec v).length := by
        rw [distArray_length_min hb]
        refine lt_min (Nat.mod_lt _ hb) ?_
        have hdm := Nat.div_add_mod (σC x').val b
        rw [hc.2, mul_comm] at hdm
        have := (σC x').isLt; omega
      have hget : (distArray b inVec v).getD ((σC x').val % b) (WVec.zero w 3) = inVec (σC x') := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmod_lt, Option.getD_some]
        simp only [distArray_eq_drop_take hb, List.getElem_take, List.getElem_drop,
          List.getElem_ofFn]
        congr 1; apply Fin.ext; dsimp only [Fin.val_mk]
        have hdm := Nat.div_add_mod (σC x').val b
        rw [hc.2, mul_comm] at hdm; exact hdm
      simp only [hc, and_self, ↓reduceIte, Option.bind_some, wvec2_getD_0, wvec2_getD_1,
        encodeNatWord_val (lt_trans (σC x').isLt hn_lt),
        encodeNatWord_val (lt_trans hc.1 hn_lt), hget, inVec, wvec3_getD_2,
        encodeNatWord_val (lt_of_le_of_lt (blockColEmb_le P B (σC x')) hn_lt)]
      by_cases hce : blockColEmb P B (σC x') < n
      · have hdv := hdiv_b _ hc.1
        simp only [hce, hdv, and_self, ↓reduceDIte]
      · simp only [hce, false_and, and_false, ↓reduceDIte]
    · simp only [hc, ↓reduceIte, Option.bind_none]
      have hnot : ¬ (blockRowEmb P A x' < n ∧ (σC x').val / b = v.val ∧
          blockColEmb P B (σC x') < n) := fun h ↦ hc ⟨h.1, h.2.1⟩
      simp only [hnot, ↓reduceDIte]
  let recvA : Fin m → List (WVec w 2) := fun u ↦
    (List.finRange m).flatMap fun v ↦
      (emitAns v (st1 v)).filterMap fun p ↦ if p.1 = u then some p.2 else none
  have hrecvA_len : ∀ u, (recvA u).length ≤ b := fun u ↦ by
    dsimp only [recvA]
    simp_rw [hemitA]
    have hflat_nodup : ((List.finRange m).flatMap fun v ↦
        ((List.finRange n).filterMap fun x' : Fin n ↦
          if h : blockRowEmb P A x' < n ∧ (σC x').val / b = v.val ∧
              blockColEmb P B (σC x') < n then
            some ((⟨blockRowEmb P A x' / b, hdiv_b _ h.1⟩ : Fin m),
              wvec2 (encodeNatWord w (blockRowEmb P A x'))
                (encodeNatWord w (blockColEmb P B (σC x'))))
          else none).filterMap fun p ↦ if p.1 = u then some p.2 else none).length =
      ((List.finRange m).flatMap fun v ↦
        (List.finRange n).filterMap fun x' : Fin n ↦
          if blockRowEmb P A x' < n ∧ (σC x').val / b = v.val ∧
              blockColEmb P B (σC x') < n ∧ blockRowEmb P A x' / b = u.val then
            some (⟨blockRowEmb P A x' % b, Nat.mod_lt _ hb⟩ : Fin b)
          else none).length := by
      rw [List.length_flatMap, List.length_flatMap]
      congr 1; refine List.map_congr_left fun v _ ↦ ?_
      rw [List.filterMap_filterMap]
      generalize List.finRange n = l
      induction l with
      | nil => rfl
      | cons x' tl ih =>
        by_cases h1' : blockRowEmb P A x' < n ∧ (σC x').val / b = v.val ∧
            blockColEmb P B (σC x') < n
        · by_cases hu : blockRowEmb P A x' / b = u.val
          · have h2' : blockRowEmb P A x' < n ∧ (σC x').val / b = v.val ∧
                blockColEmb P B (σC x') < n ∧ blockRowEmb P A x' / b = u.val :=
              ⟨h1'.1, h1'.2.1, h1'.2.2, hu⟩
            have hL : (if h : blockRowEmb P A x' < n ∧ (σC x').val / b = v.val ∧
                blockColEmb P B (σC x') < n then
                some ((⟨blockRowEmb P A x' / b, hdiv_b _ h.1⟩ : Fin m),
                  wvec2 (encodeNatWord w (blockRowEmb P A x'))
                    (encodeNatWord w (blockColEmb P B (σC x'))))
              else none).bind (fun p ↦ if p.1 = u then some p.2 else none) =
              some (wvec2 (encodeNatWord w (blockRowEmb P A x'))
                (encodeNatWord w (blockColEmb P B (σC x')))) := by
              rw [dite_eq_left h1', Option.bind_some]
              have hu' : (⟨blockRowEmb P A x' / b, hdiv_b _ h1'.1⟩ : Fin m) = u := Fin.ext hu
              simp only [hu', ↓reduceIte]
            have hR : (if blockRowEmb P A x' < n ∧ (σC x').val / b = v.val ∧
                blockColEmb P B (σC x') < n ∧ blockRowEmb P A x' / b = u.val then
                some (⟨blockRowEmb P A x' % b, Nat.mod_lt _ hb⟩ : Fin b)
              else none) = some (⟨blockRowEmb P A x' % b, Nat.mod_lt _ hb⟩ : Fin b) := by
              simp only [h2', and_self, ↓reduceIte]
            rw [List.filterMap_cons, List.filterMap_cons, hL, hR]
            simp only [List.length_cons, ih]
          · have h2' : ¬ (blockRowEmb P A x' < n ∧ (σC x').val / b = v.val ∧
                blockColEmb P B (σC x') < n ∧ blockRowEmb P A x' / b = u.val) :=
              fun h ↦ hu h.2.2.2
            have hL : (if h : blockRowEmb P A x' < n ∧ (σC x').val / b = v.val ∧
                blockColEmb P B (σC x') < n then
                some ((⟨blockRowEmb P A x' / b, hdiv_b _ h.1⟩ : Fin m),
                  wvec2 (encodeNatWord w (blockRowEmb P A x'))
                    (encodeNatWord w (blockColEmb P B (σC x'))))
              else none).bind (fun p ↦ if p.1 = u then some p.2 else none) = none := by
              rw [dite_eq_left h1', Option.bind_some]
              have hu' : (⟨blockRowEmb P A x' / b, hdiv_b _ h1'.1⟩ : Fin m) ≠ u :=
                fun h ↦ hu (congrArg Fin.val h)
              simp only [hu', ↓reduceIte]
            have hR : (if blockRowEmb P A x' < n ∧ (σC x').val / b = v.val ∧
                blockColEmb P B (σC x') < n ∧ blockRowEmb P A x' / b = u.val then
                some (⟨blockRowEmb P A x' % b, Nat.mod_lt _ hb⟩ : Fin b)
              else none) = none := by simp only [h2', ↓reduceIte]
            rw [List.filterMap_cons, List.filterMap_cons, hL, hR]
            exact ih
        · have h2' : ¬ (blockRowEmb P A x' < n ∧ (σC x').val / b = v.val ∧
              blockColEmb P B (σC x') < n ∧ blockRowEmb P A x' / b = u.val) :=
            fun h ↦ h1' ⟨h.1, h.2.1, h.2.2.1⟩
          have hL : (if h : blockRowEmb P A x' < n ∧ (σC x').val / b = v.val ∧
              blockColEmb P B (σC x') < n then
              some ((⟨blockRowEmb P A x' / b, hdiv_b _ h.1⟩ : Fin m),
                wvec2 (encodeNatWord w (blockRowEmb P A x'))
                  (encodeNatWord w (blockColEmb P B (σC x'))))
            else none).bind (fun p ↦ if p.1 = u then some p.2 else none) = none := by
            rw [dite_eq_right h1', Option.bind_none]
          have hR : (if blockRowEmb P A x' < n ∧ (σC x').val / b = v.val ∧
              blockColEmb P B (σC x') < n ∧ blockRowEmb P A x' / b = u.val then
              some (⟨blockRowEmb P A x' % b, Nat.mod_lt _ hb⟩ : Fin b)
            else none) = none := by simp only [h2', ↓reduceIte]
          rw [List.filterMap_cons, List.filterMap_cons, hL, hR]
          exact ih
    rw [hflat_nodup]
    have hperm_flat : ((List.finRange m).flatMap fun v ↦
        (List.finRange n).filterMap fun x' : Fin n ↦
          if blockRowEmb P A x' < n ∧ (σC x').val / b = v.val ∧
              blockColEmb P B (σC x') < n ∧ blockRowEmb P A x' / b = u.val then
            some (⟨blockRowEmb P A x' % b, Nat.mod_lt _ hb⟩ : Fin b)
          else none).length =
      ((List.finRange n).filterMap fun x' : Fin n ↦
        if blockRowEmb P A x' < n ∧ blockColEmb P B (σC x') < n ∧
            blockRowEmb P A x' / b = u.val then
          some (⟨blockRowEmb P A x' % b, Nat.mod_lt _ hb⟩ : Fin b)
        else none).length := by
      have hcard_eq : ∀ (x' : Fin n),
          ((List.finRange m).filterMap fun v ↦
            if blockRowEmb P A x' < n ∧ (σC x').val / b = v.val ∧
                blockColEmb P B (σC x') < n ∧ blockRowEmb P A x' / b = u.val then
              some (⟨blockRowEmb P A x' % b, Nat.mod_lt _ hb⟩ : Fin b)
            else none).length =
          (if blockRowEmb P A x' < n ∧ blockColEmb P B (σC x') < n ∧
              blockRowEmb P A x' / b = u.val then 1 else 0) := fun x' ↦ by
        by_cases hc : blockRowEmb P A x' < n ∧ blockColEmb P B (σC x') < n ∧
            blockRowEmb P A x' / b = u.val
        · have hfm : ((List.finRange m).filterMap fun v ↦
              if blockRowEmb P A x' < n ∧ (σC x').val / b = v.val ∧
                  blockColEmb P B (σC x') < n ∧ blockRowEmb P A x' / b = u.val then
                some (⟨blockRowEmb P A x' % b, Nat.mod_lt _ hb⟩ : Fin b)
              else none) =
              ((List.finRange m).filter fun v ↦
                v == ⟨(σC x').val / b, hdiv_b _ (σC x').isLt⟩).map
                fun _ ↦ (⟨blockRowEmb P A x' % b, Nat.mod_lt _ hb⟩ : Fin b) := by
            generalize List.finRange m = l
            induction l with
            | nil => rfl
            | cons v tl ih =>
              rw [List.filterMap_cons, List.filter_cons]
              by_cases hv : (σC x').val / b = v.val
              · have hcond : blockRowEmb P A x' < n ∧ (σC x').val / b = v.val ∧
                    blockColEmb P B (σC x') < n ∧ blockRowEmb P A x' / b = u.val :=
                  ⟨hc.1, hv, hc.2.1, hc.2.2⟩
                have hbeq : (v == ⟨(σC x').val / b, hdiv_b _ (σC x').isLt⟩) = true :=
                  beq_iff_eq.mpr (Fin.ext hv.symm)
                have hite : (if blockRowEmb P A x' < n ∧ (σC x').val / b = v.val ∧
                    blockColEmb P B (σC x') < n ∧ blockRowEmb P A x' / b = u.val then
                    some (⟨blockRowEmb P A x' % b, Nat.mod_lt _ hb⟩ : Fin b)
                  else none) = some (⟨blockRowEmb P A x' % b, Nat.mod_lt _ hb⟩ : Fin b) := by
                  simp only [hcond, and_self, ↓reduceIte]
                rw [hite, hbeq]; simp only [↓reduceIte, List.map_cons, ih]
              · have hcond : ¬ (blockRowEmb P A x' < n ∧ (σC x').val / b = v.val ∧
                    blockColEmb P B (σC x') < n ∧ blockRowEmb P A x' / b = u.val) :=
                  fun h ↦ hv h.2.1
                have hbeq : (v == ⟨(σC x').val / b, hdiv_b _ (σC x').isLt⟩) = false :=
                  beq_false_of_ne fun h ↦ hv (congrArg Fin.val h).symm
                have hite : (if blockRowEmb P A x' < n ∧ (σC x').val / b = v.val ∧
                    blockColEmb P B (σC x') < n ∧ blockRowEmb P A x' / b = u.val then
                    some (⟨blockRowEmb P A x' % b, Nat.mod_lt _ hb⟩ : Fin b)
                  else none) = none := by simp only [hcond, ↓reduceIte]
                rw [hite, hbeq]; simp only [Bool.false_eq_true, ↓reduceIte, ih]
          rw [hfm, List.length_map]
          simp only [hc, and_self, ↓reduceIte]
          have hcnt : ((List.finRange m).filter fun v ↦
              v == ⟨(σC x').val / b, hdiv_b _ (σC x').isLt⟩).length = 1 := by
            have hnodup := List.nodup_finRange m
            have hmem := List.mem_finRange (⟨(σC x').val / b, hdiv_b _ (σC x').isLt⟩ : Fin m)
            have := List.count_eq_one_of_mem hnodup hmem
            simpa [List.count, List.countP_eq_length_filter] using this
          exact hcnt
        · simp only [hc, ↓reduceIte]
          have hnil : ((List.finRange m).filterMap fun v ↦
              if blockRowEmb P A x' < n ∧ (σC x').val / b = v.val ∧
                  blockColEmb P B (σC x') < n ∧ blockRowEmb P A x' / b = u.val then
                some (⟨blockRowEmb P A x' % b, Nat.mod_lt _ hb⟩ : Fin b)
              else none) = [] := by
            rw [List.filterMap_eq_nil_iff]
            intro v _
            have hnot : ¬ (blockRowEmb P A x' < n ∧ (σC x').val / b = v.val ∧
                blockColEmb P B (σC x') < n ∧ blockRowEmb P A x' / b = u.val) :=
              fun h ↦ hc ⟨h.1, h.2.2.1, h.2.2.2⟩
            simp [hnot]
          rw [hnil]; rfl
      have hswap : ∀ (P' : Fin m → Fin n → Option (Fin b)),
          ((List.finRange m).flatMap fun v ↦ (List.finRange n).filterMap (P' v)).length =
          ((List.finRange n).flatMap fun x' ↦ (List.finRange m).filterMap (fun v ↦ P' v x')).length
          := by
        intro P'
        have hlen_fm : ∀ {α β : Type} (l : List α) (f : α → Option β),
            (l.filterMap f).length = (l.map fun a ↦ if (f a).isSome then 1 else 0).sum := by
          intro α β l f; induction l with
          | nil => simp
          | cons a tl ih =>
            cases hfa : f a with
            | none => simp [hfa, ih]
            | some b' => simp [hfa, ih, Nat.add_comm]
        rw [List.length_flatMap, List.length_flatMap]
        have hL : ((List.finRange m).map fun v ↦ ((List.finRange n).filterMap (P' v)).length) =
            (List.finRange m).map fun v ↦
              ((List.finRange n).map fun x' ↦ if (P' v x').isSome then 1 else 0).sum :=
          List.map_congr_left fun v _ ↦ hlen_fm _ _
        have hR : ((List.finRange n).map
              fun x' ↦ ((List.finRange m).filterMap fun v ↦ P' v x').length) =
            (List.finRange n).map fun x' ↦
              ((List.finRange m).map fun v ↦ if (P' v x').isSome then 1 else 0).sum :=
          List.map_congr_left fun x' _ ↦ hlen_fm _ _
        rw [hL, hR]
        have hsum_comm : ∀ (l₁ : List (Fin m)) (l₂ : List (Fin n)) (g : Fin m → Fin n → ℕ),
            (l₁.map fun v ↦ (l₂.map fun x' ↦ g v x').sum).sum =
            (l₂.map fun x' ↦ (l₁.map fun v ↦ g v x').sum).sum := by
          intro l₁ l₂ g; induction l₁ with
          | nil => simp
          | cons v tl ih =>
            simp only [List.map_cons, List.sum_cons, ih]
            have hadd : ∀ (l : List (Fin n)) (f₁ f₂ : Fin n → ℕ),
                (l.map f₁).sum + (l.map f₂).sum = (l.map fun x ↦ f₁ x + f₂ x).sum := by
              intro l f₁ f₂; induction l with
              | nil => simp
              | cons a t ih2 => simp only [List.map_cons, List.sum_cons]; omega
            exact hadd l₂ _ _
        exact hsum_comm (List.finRange m) (List.finRange n)
          (fun v x' ↦ if (P' v x').isSome then 1 else 0)
      rw [hswap]
      rw [List.length_flatMap]
      have hlen_rhs : ((List.finRange n).filterMap fun x' : Fin n ↦
          if blockRowEmb P A x' < n ∧ blockColEmb P B (σC x') < n ∧
              blockRowEmb P A x' / b = u.val then
            some (⟨blockRowEmb P A x' % b, Nat.mod_lt _ hb⟩ : Fin b)
          else none).length =
        ((List.finRange n).map fun x' : Fin n ↦
          if blockRowEmb P A x' < n ∧ blockColEmb P B (σC x') < n ∧
              blockRowEmb P A x' / b = u.val then 1 else 0).sum := by
        generalize List.finRange n = l
        induction l with
        | nil => simp
        | cons x' tl ih =>
          by_cases hc : blockRowEmb P A x' < n ∧ blockColEmb P B (σC x') < n ∧
              blockRowEmb P A x' / b = u.val
          · simp [hc, ih, Nat.add_comm]
          · simp [hc, ih]
      rw [hlen_rhs]; congr 1; exact List.map_congr_left fun x' _ ↦ hcard_eq x'
    rw [hperm_flat]
    have hle := filterMap_flatMap_length_le_card (List.finRange n)
      (fun x' : Fin n ↦
        if blockRowEmb P A x' < n ∧ blockColEmb P B (σC x') < n ∧
            blockRowEmb P A x' / b = u.val then
          some (⟨blockRowEmb P A x' % b, Nat.mod_lt _ hb⟩ : Fin b)
        else none)
      (fun x₁ _ x₂ _ hEq hsome ↦ by
        by_cases hc1 : blockRowEmb P A x₁ < n ∧ blockColEmb P B (σC x₁) < n ∧
            blockRowEmb P A x₁ / b = u.val
        · by_cases hc2 : blockRowEmb P A x₂ < n ∧ blockColEmb P B (σC x₂) < n ∧
              blockRowEmb P A x₂ / b = u.val
          · simp only [hc1, hc2, and_self, ↓reduceIte, Option.some.injEq, Fin.ext_iff] at hEq
            have heq : blockRowEmb P A x₁ = blockRowEmb P A x₂ := by
              rw [← Nat.div_add_mod (blockRowEmb P A x₁) b,
                ← Nat.div_add_mod (blockRowEmb P A x₂) b, hc1.2.2, hc2.2.2, hEq]
            exact blockRowEmb_inj P A hc1.1 heq
          · simp [hc1, hc2] at hEq
        · simp [hc1] at hsome)
      (List.nodup_finRange n)
    simpa [Fintype.card_fin] using hle
  have hrecvA_mem_iff : ∀ (u : Fin m) (a : WVec w 2), a ∈ recvA u ↔
      ∃ x' : Fin n, blockRowEmb P A x' < n ∧ blockColEmb P B (σC x') < n ∧
        blockRowEmb P A x' / b = u.val ∧
        a = wvec2 (encodeNatWord w (blockRowEmb P A x'))
          (encodeNatWord w (blockColEmb P B (σC x'))) := fun u a ↦ by
    dsimp only [recvA]
    simp_rw [hemitA]
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap]
    constructor
    · rintro ⟨v, p, ⟨x', hx'⟩, hp⟩
      split_ifs at hx' with hc
      cases hx'
      split_ifs at hp with hu
      cases hp
      exact ⟨x', hc.1, hc.2.2, congrArg Fin.val hu, rfl⟩
    · rintro ⟨x', hre, hce, hdiv, rfl⟩
      refine ⟨⟨(σC x').val / b, hdiv_b _ (σC x').isLt⟩,
        (⟨blockRowEmb P A x' / b, hdiv_b _ hre⟩,
          wvec2 (encodeNatWord w (blockRowEmb P A x'))
            (encodeNatWord w (blockColEmb P B (σC x')))),
        ⟨x', ?_⟩, ?_⟩
      · have hc : blockRowEmb P A x' < n ∧ (σC x').val / b = (σC x').val / b ∧
            blockColEmb P B (σC x') < n := ⟨hre, rfl, hce⟩
        simp only [hc, and_self, ↓reduceDIte]
      · have hu : (⟨blockRowEmb P A x' / b, hdiv_b _ hre⟩ : Fin m) = u := Fin.ext hdiv
        simp only [hu, ↓reduceIte]
  have hp2_run : p2.run st1 1 = fun u ↦ (recvA u).flatMap WVec.toList :=
    funext fun u ↦ routeWVecMap_run emitAns st1 u
  have hp2_sp : p2.RespectsSpace st1 1 S :=
    routeWVecMap_respectsSpace _ _ _
      (fun v ↦ by
        dsimp only [st1, S, recoverBatchedSpace]; rw [packPair_length, length_flatMap_wvec]
        have := hrecvQ_len v; have := hinit_len v; omega)
      (fun v ↦ by
        have hlen_e : (emitAns v (st1 v)).length ≤ b := by
          dsimp only [emitAns, st1, init]
          have hlen_q : ((recvQ v).flatMap WVec.toList).length < 2 ^ w := by
            rw [length_flatMap_wvec]; have := hrecvQ_len v
            dsimp only [S, recoverBatchedSpace] at hS_w; omega
          rw [unpackPair_packPair hlen_q, decodeStream_wvec (by decide),
            decodeStream_wvec (by decide)]
          exact le_trans (List.length_filterMap_le ..) (hrecvQ_len v)
        dsimp only [S, recoverBatchedSpace]; omega)
      (fun u ↦ by
        change 2 * (recvA u).length ≤ S
        have := hrecvA_len u; dsimp only [S, recoverBatchedSpace]; omega)
  have hp3_run : p3.run (fun u ↦ (recvA u).flatMap WVec.toList) 1 =
      fun u ↦ distArray b
        (fun x ↦ encodeNatWord w (blockSubPermCol P (fun t ↦ boxdot (A t) (B t)) x)) u :=
    funext fun u ↦ by
      rw [MPCProtocol.run_localStep, decodeStream_wvec (by decide)]
      dsimp only []
      refine List.ext_getElem (by
          rw [List.length_map, List.length_finRange, distArray_length_min hb])
        fun i h1' h2' ↦ ?_
      have hi_min : i < min b (n - u.val * b) := by simpa using h1'
      let x : Fin n := ⟨u.val * b + i, by omega⟩
      have hdiv_x : x.val / b = u.val := by
        have : i < b := by omega
        dsimp only [x]; rw [mul_comm u.val b, Nat.mul_add_div hb, Nat.div_eq_of_lt this]; omega
      rw [List.getElem_map, List.getElem_finRange]
      have hdt : (distArray b (fun y ↦
          encodeNatWord w (blockSubPermCol P (fun t ↦ boxdot (A t) (B t)) y)) u)[i]'h2' =
          encodeNatWord w (blockSubPermCol P (fun t ↦ boxdot (A t) (B t)) x) := by
        simp only [distArray_eq_drop_take hb, List.getElem_take, List.getElem_drop,
          List.getElem_ofFn, x]
      rw [hdt]
      dsimp only [Fin.val_cast, Fin.val_mk]
      change (match (recvA u).find? fun a ↦ decide ((a.toList.getD 0 z).val = x.val) with
        | some a => a.toList.getD 1 z
        | none => encodeNatWord w n) =
        encodeNatWord w (blockSubPermCol P (fun t ↦ boxdot (A t) (B t)) x)
      cases hf : (recvA u).find? fun a ↦ decide ((a.toList.getD 0 z).val = x.val) with
      | some a =>
        have hmem := (hrecvA_mem_iff u a).mp (List.mem_of_find?_eq_some hf)
        rcases hmem with ⟨x', hre, hce, _, rfl⟩
        have hkey : ((wvec2 (encodeNatWord w (blockRowEmb P A x'))
            (encodeNatWord w (blockColEmb P B (σC x')))).toList.getD 0 z).val = x.val := by
          simpa using List.find?_some hf
        rw [wvec2_getD_0, encodeNatWord_val (lt_trans hre hn_lt)] at hkey
        have hcol := (blockSubPermCol_boxdot_eq_iff P A B x (blockColEmb P B (σC x')) hce).mpr
          ⟨x', hkey, rfl⟩
        dsimp only []
        rw [wvec2_getD_1, hcol]
      | none =>
        have hnot : ¬ blockSubPermCol P (fun t ↦ boxdot (A t) (B t)) x < n := by
          intro hlt_c
          rcases (blockSubPermCol_boxdot_eq_iff P A B x _ hlt_c).mp rfl with ⟨x', hre, hce⟩
          have hmem := (hrecvA_mem_iff u (wvec2 (encodeNatWord w x.val)
            (encodeNatWord w (blockSubPermCol P (fun t ↦ boxdot (A t) (B t)) x)))).mpr
            ⟨x', hre ▸ x.isLt, hce ▸ hlt_c, hre ▸ hdiv_x, by rw [hre, hce]⟩
          have hfalse := List.find?_eq_none.mp hf _ hmem
          rw [wvec2_getD_0, encodeNatWord_val (lt_trans x.isLt hn_lt)] at hfalse
          simp at hfalse
        have heq_n : blockSubPermCol P (fun t ↦ boxdot (A t) (B t)) x = n :=
          le_antisymm (blockSubPermCol_le P _ x) (Nat.le_of_not_lt hnot)
        rw [heq_n]
  have hp3_sp : p3.RespectsSpace (fun u ↦ (recvA u).flatMap WVec.toList) 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        rw [length_flatMap_wvec]; have := hrecvA_len u; dsimp only [S, recoverBatchedSpace]; omega)
      (fun u ↦ by
        have h' := congrFun hp3_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        have := distArray_length_le hb
          (fun x ↦ encodeNatWord w (blockSubPermCol P (fun t ↦ boxdot (A t) (B t)) x)) u
        dsimp only [S, recoverBatchedSpace]; omega)
  have hR : recoverBatchedRounds = 1 + (3 + (1 + 1)) := rfl
  refine ⟨fun u ↦ ?_, ?_⟩
  · rw [hR]; unfold recoverBatchedBoxdotProto
    change (p0.seq 1 (p1.seq 3 (p2.seq 1 p3))).run init _ u = _
    rw [MPCProtocol.run_seq, hp0_run, MPCProtocol.run_seq, hp1_run, MPCProtocol.run_seq, hp2_run,
      hp3_run]
  · rw [hR]; unfold recoverBatchedBoxdotProto
    change (p0.seq 1 (p1.seq 3 (p2.seq 1 p3))).RespectsSpace init _ S
    refine MPCProtocol.respectsSpace_seq hp0_sp ?_
    rw [hp0_run]; refine MPCProtocol.respectsSpace_seq hp1_sp ?_
    rw [hp1_run]; refine MPCProtocol.respectsSpace_seq hp2_sp ?_
    rw [hp2_run]; exact hp3_sp

end RecoverBatchedBoxdot

section BatchedBlockBoxdot

/-- Exact round count of `batchedBlockBoxdotProto`. -/
@[expose] def batchedBlockBoxdotRounds (L T d : ℕ) : ℕ :=
  2 * batchedExtRounds L + unitMongeRecRounds L T d + 18

/-- Equational formula for `batchedBlockBoxdotRounds`. -/
theorem batchedBlockBoxdotRounds_eq (L T d : ℕ) :
    batchedBlockBoxdotRounds L T d = 2 * batchedExtRounds L + unitMongeRecRounds L T d + 18 := by
  rfl

/-- Exact local per-machine space bound of `batchedBlockBoxdotProto`. -/
@[expose] def batchedBlockBoxdotSpace (B L b d : ℕ) : ℕ :=
  2 * (unitMongeRecSpace B L b d + batchedExtSpace B L b + 8 * b) + 32

/-- Equational formula for `batchedBlockBoxdotSpace`. -/
theorem batchedBlockBoxdotSpace_eq (B L b d : ℕ) :
    batchedBlockBoxdotSpace B L b d =
      2 * (unitMongeRecSpace B L b d + batchedExtSpace B L b + 8 * b) + 32 := by rfl

/-- Full `O_δ(1)`-round deterministic MPC protocol computing
`blockSubPermCol P (fun t ↦ boxdot (A t) (B t))` across all blocks of a `BlockPartition n` in
parallel from `wvec4 off sz (blockSubPermCol P A x) (blockSubPermCol P B x)` in `distArray b`. -/
noncomputable def batchedBlockBoxdotProto (n H G qG b T B L w : ℕ) (cs : List ℕ)
    (hcs2 : ∀ c ∈ cs, 2 ≤ c) : MPCProtocol cs.prod (Fin (2 ^ w)) :=
  let m := cs.prod
  let z := encodeNatWord w 0
  let rExt := batchedExtRounds L
  let rUnit := unitMongeRecRounds L T cs.length + 2
  let q0 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let vs := decodeStream 4 (by decide) (WVec.ofList? 4) mem
    let inA := (vs.map fun v ↦
      wvec3 (v.toList.getD 0 z) (v.toList.getD 1 z) (v.toList.getD 2 z)).flatMap WVec.toList
    let inB := (vs.map fun v ↦
      wvec3 (v.toList.getD 0 z) (v.toList.getD 1 z) (v.toList.getD 3 z)).flatMap WVec.toList
    packPair w inA inB
  let q1 := (buildBatchedLeftExtProto n m b B L w).withSaved rExt
  let q2 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (outA, inB) := unpackPair mem
    packPair w inB outA
  let q3 := (buildBatchedRightExtProto n m b B L w).withSaved rExt
  let q4 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (outBW, outAW) := unpackPair mem
    let oA := decodeStream 2 (by decide) (WVec.ofList? 2) outAW
    let oB := decodeStream 2 (by decide) (WVec.ofList? 2) outBW
    let sigA := oA.map fun v ↦ v.toList.getD 0 z
    let sigB := oB.map fun v ↦ v.toList.getD 0 z
    let embs := ((oA.zip oB).map fun q ↦
      wvec2 (q.1.toList.getD 1 z) (q.2.toList.getD 1 z)).flatMap WVec.toList
    packPair w (sigA ++ sigB) embs
  let q5 := (unitMongePadProto n H G qG b T B L w cs hcs2).withSaved rUnit
  let q6 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (sigC, embsW) := unpackPair mem
    let embs := decodeStream 2 (by decide) (WVec.ofList? 2) embsW
    ((sigC.zip embs).map fun q ↦
      wvec3 q.1 (q.2.toList.getD 0 z) (q.2.toList.getD 1 z)).flatMap WVec.toList
  let q7 := recoverBatchedBoxdotProto n m b w
  q0.seq 1 (q1.seq (rExt + 2) (q2.seq 1 (q3.seq (rExt + 2)
    (q4.seq 1 (q5.seq (rUnit + 2) (q6.seq 1 q7))))))

/-- Exact correctness and space bound of `batchedBlockBoxdotProto`. -/
theorem batchedBlockBoxdot_correct_and_space {n H G qG b T B L w : ℕ}
    (hH4 : 4 ≤ H) (hG_eq : G = H ^ 10) (hb : 0 < b) (hB : 0 < B) (hL : 1 ≤ L)
    (cs : List ℕ) (hcs : ∀ c ∈ cs, 2 ≤ c ∧ c ≤ H)
    (hgrid : cs ≠ [] → b = qG * G ∧ 1 ≤ qG ∧ qG ≤ 1024 ∧ 1024 ≤ H ^ 5)
    (hn : n ≤ cs.prod * b) (hmL : cs.prod ≤ B ^ L)
    (hnT : cs ≠ [] → cs.prod * b < H ^ T)
    (h10 : 10 < 2 ^ w) (hL_w : L < 2 ^ w) (hB_w : B < 2 ^ w) (hHT_w : H ^ T < 2 ^ w)
    (h25n_w : 25 * (cs.prod * b) + 2 < 2 ^ w)
    (hS_w : batchedBlockBoxdotSpace B L b cs.length < 2 ^ w)
    (P : BlockPartition n)
    (A Bm : ∀ t : Fin P.sizes.length, Fin P.sizes[t.val] ≃. Fin P.sizes[t.val]) :
    let hcs2 : ∀ c ∈ cs, 2 ≤ c := fun c hc ↦ (hcs c hc).1
    let inVec : Fin n → WVec w 4 := fun x ↦
      wvec4 (encodeNatWord w (P.blockStart (P.blockOf x)))
        (encodeNatWord w P.sizes[(P.blockOf x).val])
        (encodeNatWord w (blockSubPermCol P A x))
        (encodeNatWord w (blockSubPermCol P Bm x))
    let init : Fin cs.prod → List (Fin (2 ^ w)) := fun u ↦ (distArray b inVec u).flatMap WVec.toList
    let Q := batchedBlockBoxdotProto n H G qG b T B L w cs hcs2
    let R := batchedBlockBoxdotRounds L T cs.length
    let S := batchedBlockBoxdotSpace B L b cs.length
    (∀ u : Fin cs.prod, Q.run init R u =
      distArray b (fun x ↦ encodeNatWord w (blockSubPermCol P (fun t ↦ boxdot (A t) (Bm t)) x)) u) ∧
    Q.RespectsSpace init R S := by
  intro hcs2 inVec init Q R S
  let m := cs.prod
  let z := encodeNatWord w 0
  let rExt := batchedExtRounds L
  let rUnit := unitMongeRecRounds L T cs.length + 2
  have h1 : 1 < 2 ^ w := by omega
  have h2 : 2 < 2 ^ w := by omega
  have hn_w : n + 1 < 2 ^ w := by omega
  have hExt_w : batchedExtSpace B L b < 2 ^ w := by
    dsimp only [S, batchedBlockBoxdotSpace] at hS_w; omega
  have hUnit_w : unitMongeRecSpace B L b cs.length < 2 ^ w := by
    dsimp only [S, batchedBlockBoxdotSpace] at hS_w; omega
  have hRec_w : recoverBatchedSpace b < 2 ^ w := by
    dsimp only [S, batchedBlockBoxdotSpace, recoverBatchedSpace] at hS_w ⊢
    simp only [batchedExtSpace_eq, segBitScanSpace_eq] at hS_w ⊢; omega
  let inA : Fin n → WVec w 3 := fun x ↦
    wvec3 (encodeNatWord w (P.blockStart (P.blockOf x)))
      (encodeNatWord w P.sizes[(P.blockOf x).val])
      (encodeNatWord w (blockSubPermCol P A x))
  let inB : Fin n → WVec w 3 := fun x ↦
    wvec3 (encodeNatWord w (P.blockStart (P.blockOf x)))
      (encodeNatWord w P.sizes[(P.blockOf x).val])
      (encodeNatWord w (blockSubPermCol P Bm x))
  let outA : Fin n → WVec w 2 := fun x ↦
    wvec2 (encodeNatWord w (extendLeftBlockDiag P A x).val)
      (encodeNatWord w (blockRowEmb P A x))
  let outB : Fin n → WVec w 2 := fun x ↦
    wvec2 (encodeNatWord w (extendRightBlockDiag P Bm x).val)
      (encodeNatWord w (blockColEmb P Bm x))
  let embVec : Fin n → WVec w 2 := fun x ↦
    wvec2 (encodeNatWord w (blockRowEmb P A x)) (encodeNatWord w (blockColEmb P Bm x))
  let σC := permBoxdot (extendLeftBlockDiag P A) (extendRightBlockDiag P Bm)
  let recIn : Fin n → WVec w 3 := fun x ↦
    wvec3 (encodeNatWord w (σC x).val)
      (encodeNatWord w (blockRowEmb P A x)) (encodeNatWord w (blockColEmb P Bm x))
  let inAW : Fin m → List (Fin (2 ^ w)) := fun u ↦ (distArray b inA u).flatMap WVec.toList
  let inBW : Fin m → List (Fin (2 ^ w)) := fun u ↦ (distArray b inB u).flatMap WVec.toList
  let outAW : Fin m → List (Fin (2 ^ w)) := fun u ↦ (distArray b outA u).flatMap WVec.toList
  let outBW : Fin m → List (Fin (2 ^ w)) := fun u ↦ (distArray b outB u).flatMap WVec.toList
  let embW : Fin m → List (Fin (2 ^ w)) := fun u ↦ (distArray b embVec u).flatMap WVec.toList
  let sigAW : Fin m → List (Fin (2 ^ w)) := fun u ↦
    distArray b (fun x ↦ encodeNatWord w (extendLeftBlockDiag P A x).val) u
  let sigBW : Fin m → List (Fin (2 ^ w)) := fun u ↦
    distArray b (fun x ↦ encodeNatWord w (extendRightBlockDiag P Bm x).val) u
  let sigCW : Fin m → List (Fin (2 ^ w)) := fun u ↦
    distArray b (fun x ↦ encodeNatWord w (σC x).val) u
  have hinA_len : ∀ u, (inAW u).length ≤ 3 * b := fun u ↦ by
    dsimp only [inAW]; rw [length_flatMap_wvec]; have := distArray_length_le hb inA u; omega
  have hinB_len : ∀ u, (inBW u).length ≤ 3 * b := fun u ↦ by
    dsimp only [inBW]; rw [length_flatMap_wvec]; have := distArray_length_le hb inB u; omega
  have houtA_len : ∀ u, (outAW u).length ≤ 2 * b := fun u ↦ by
    dsimp only [outAW]; rw [length_flatMap_wvec]; have := distArray_length_le hb outA u; omega
  have houtB_len : ∀ u, (outBW u).length ≤ 2 * b := fun u ↦ by
    dsimp only [outBW]; rw [length_flatMap_wvec]; have := distArray_length_le hb outB u; omega
  have hemb_len : ∀ u, (embW u).length ≤ 2 * b := fun u ↦ by
    dsimp only [embW]; rw [length_flatMap_wvec]; have := distArray_length_le hb embVec u; omega
  let q0 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let vs := decodeStream 4 (by decide) (WVec.ofList? 4) mem
    let aL := (vs.map fun v ↦
      wvec3 (v.toList.getD 0 z) (v.toList.getD 1 z) (v.toList.getD 2 z)).flatMap WVec.toList
    let bL := (vs.map fun v ↦
      wvec3 (v.toList.getD 0 z) (v.toList.getD 1 z) (v.toList.getD 3 z)).flatMap WVec.toList
    packPair w aL bL
  let q1 := (buildBatchedLeftExtProto n m b B L w).withSaved rExt
  let q2 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (aW, bW) := unpackPair mem
    packPair w bW aW
  let q3 := (buildBatchedRightExtProto n m b B L w).withSaved rExt
  let q4 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (bW, aW) := unpackPair mem
    let oA := decodeStream 2 (by decide) (WVec.ofList? 2) aW
    let oB := decodeStream 2 (by decide) (WVec.ofList? 2) bW
    let sA := oA.map fun v ↦ v.toList.getD 0 z
    let sB := oB.map fun v ↦ v.toList.getD 0 z
    let em := ((oA.zip oB).map fun q ↦
      wvec2 (q.1.toList.getD 1 z) (q.2.toList.getD 1 z)).flatMap WVec.toList
    packPair w (sA ++ sB) em
  let q5 := (unitMongePadProto n H G qG b T B L w cs hcs2).withSaved rUnit
  let q6 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (sC, eW) := unpackPair mem
    let em := decodeStream 2 (by decide) (WVec.ofList? 2) eW
    ((sC.zip em).map fun q ↦
      wvec3 q.1 (q.2.toList.getD 0 z) (q.2.toList.getD 1 z)).flatMap WVec.toList
  let q7 := recoverBatchedBoxdotProto n m b w
  let st0 : Fin m → List (Fin (2 ^ w)) := fun u ↦ packPair w (inAW u) (inBW u)
  have hq0_run : q0.run init 1 = st0 := funext fun u ↦ by
    rw [MPCProtocol.run_localStep]; dsimp only [init, st0, inAW, inBW]
    rw [decodeStream_wvec (by decide)]
    congr 1 <;> congr 1
    · rw [distArray_eq_drop_take hb, distArray_eq_drop_take hb, List.ofFn_eq_map, List.ofFn_eq_map,
        ← List.map_drop, ← List.map_drop, ← List.map_take, ← List.map_take, List.map_map]
      exact List.map_congr_left fun x _ ↦ by
        simp only [Function.comp_apply, inVec, inA, wvec4_getD_0, wvec4_getD_1, wvec4_getD_2]
    · rw [distArray_eq_drop_take hb, distArray_eq_drop_take hb, List.ofFn_eq_map, List.ofFn_eq_map,
        ← List.map_drop, ← List.map_drop, ← List.map_take, ← List.map_take, List.map_map]
      exact List.map_congr_left fun x _ ↦ by
        simp only [Function.comp_apply, inVec, inB, wvec4_getD_0, wvec4_getD_1, wvec4_getD_3]
  have hq0_sp : q0.RespectsSpace init 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [init, S, batchedBlockBoxdotSpace]
        simp only [batchedExtSpace_eq, segBitScanSpace_eq]
        rw [length_flatMap_wvec]; have := distArray_length_le hb inVec u; omega)
      (fun u ↦ by
        have h' := congrFun hq0_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st0, S, batchedBlockBoxdotSpace]
        simp only [batchedExtSpace_eq, segBitScanSpace_eq]
        rw [packPair_length]; have := hinA_len u; have := hinB_len u; omega)
  have hleft := buildBatchedLeftExt_correct_and_space hb hB hL hmL hn h2 hL_w hB_w hExt_w hn_w P A
  have hq1_res := MPCProtocol.withSaved_run_and_space h1 hExt_w hleft.2 hinB_len
  let st1 : Fin m → List (Fin (2 ^ w)) := fun u ↦ packPair w (outAW u) (inBW u)
  have hq1_run : q1.run st0 (rExt + 2) = st1 := funext fun u ↦ by
    have h := hq1_res.1 u; rw [hleft.1 u] at h; exact h
  have hq1_sp : q1.RespectsSpace st0 (rExt + 2) S :=
    MPCProtocol.respectsSpace_mono hq1_res.2 (by dsimp only [S, batchedBlockBoxdotSpace]; omega)
  let st2 : Fin m → List (Fin (2 ^ w)) := fun u ↦ packPair w (inBW u) (outAW u)
  have hq2_run : q2.run st1 1 = st2 := funext fun u ↦ by
    rw [MPCProtocol.run_localStep]; dsimp only [st1, st2]
    have hlt : (outAW u).length < 2 ^ w := by
      have := houtA_len u; dsimp only [S, batchedBlockBoxdotSpace] at hS_w; omega
    rw [unpackPair_packPair hlt]
  have hq2_sp : q2.RespectsSpace st1 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [st1, S, batchedBlockBoxdotSpace]
        simp only [batchedExtSpace_eq, segBitScanSpace_eq]
        rw [packPair_length]; have := houtA_len u; have := hinB_len u; omega)
      (fun u ↦ by
        have h' := congrFun hq2_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st2, S, batchedBlockBoxdotSpace]
        simp only [batchedExtSpace_eq, segBitScanSpace_eq]
        rw [packPair_length]; have := hinB_len u; have := houtA_len u; omega)
  have hright := buildBatchedRightExt_correct_and_space hb hB hL hmL hn h2 hL_w hB_w hExt_w hn_w
    P Bm
  have hq3_res := MPCProtocol.withSaved_run_and_space h1 hExt_w hright.2 houtA_len
  let st3 : Fin m → List (Fin (2 ^ w)) := fun u ↦ packPair w (outBW u) (outAW u)
  have hq3_run : q3.run st2 (rExt + 2) = st3 := funext fun u ↦ by
    have h := hq3_res.1 u; rw [hright.1 u] at h; exact h
  have hq3_sp : q3.RespectsSpace st2 (rExt + 2) S :=
    MPCProtocol.respectsSpace_mono hq3_res.2 (by dsimp only [S, batchedBlockBoxdotSpace]; omega)
  let st4 : Fin m → List (Fin (2 ^ w)) := fun u ↦ packPair w (sigAW u ++ sigBW u) (embW u)
  have hq4_run : q4.run st3 1 = st4 := funext fun u ↦ by
    rw [MPCProtocol.run_localStep]; dsimp only [st3, st4, outAW, outBW, sigAW, sigBW, embW]
    have hlt : ((distArray b outB u).flatMap WVec.toList).length < 2 ^ w := by
      have := houtB_len u; dsimp only [outBW] at this
      dsimp only [S, batchedBlockBoxdotSpace] at hS_w; omega
    rw [unpackPair_packPair hlt, decodeStream_wvec (by decide), decodeStream_wvec (by decide)]
    congr 1
    · congr 1
      · rw [distArray_eq_drop_take hb, distArray_eq_drop_take hb, List.ofFn_eq_map,
          List.ofFn_eq_map, ← List.map_drop, ← List.map_drop, ← List.map_take, ← List.map_take,
          List.map_map]
        exact List.map_congr_left fun x _ ↦ by
          simp only [Function.comp_apply, outA, wvec2_getD_0]
      · rw [distArray_eq_drop_take hb, distArray_eq_drop_take hb, List.ofFn_eq_map,
          List.ofFn_eq_map, ← List.map_drop, ← List.map_drop, ← List.map_take, ← List.map_take,
          List.map_map]
        exact List.map_congr_left fun x _ ↦ by
          simp only [Function.comp_apply, outB, wvec2_getD_0]
    · congr 1
      refine List.ext_getElem (by
          rw [List.length_map, List.length_zip, distArray_length_min hb, distArray_length_min hb,
            distArray_length_min hb, min_self]) fun i h1' h2' ↦ ?_
      simp only [List.getElem_map, List.getElem_zip, distArray_eq_drop_take hb, List.getElem_take,
        List.getElem_drop, List.getElem_ofFn, outA, outB, embVec, wvec2_getD_1]
  have hq4_sp : q4.RespectsSpace st3 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [st3, S, batchedBlockBoxdotSpace]
        simp only [batchedExtSpace_eq, segBitScanSpace_eq]
        rw [packPair_length]; have := houtB_len u; have := houtA_len u; omega)
      (fun u ↦ by
        have h' := congrFun hq4_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st4, S, batchedBlockBoxdotSpace]
        simp only [batchedExtSpace_eq, segBitScanSpace_eq]
        rw [packPair_length, List.length_append]
        have := distArray_length_le hb (fun x ↦ encodeNatWord w (extendLeftBlockDiag P A x).val) u
        have := distArray_length_le hb (fun x ↦ encodeNatWord w (extendRightBlockDiag P Bm x).val) u
        have := hemb_len u; dsimp only [sigAW, sigBW]; omega)
  have hunit := unitMongePad_correct_and_space (n := n) hH4 hG_eq hb hB hL cs hn hcs hgrid
    hmL hnT h10 hL_w hB_w hHT_w h25n_w hUnit_w
    (extendLeftBlockDiag P A) (extendRightBlockDiag P Bm)
  have hq5_res := MPCProtocol.withSaved_run_and_space h1 hUnit_w hunit.2 hemb_len
  let st5 : Fin m → List (Fin (2 ^ w)) := fun u ↦ packPair w (sigCW u) (embW u)
  have hq5_run : q5.run st4 (rUnit + 2) = st5 := funext fun u ↦ by
    have h := hq5_res.1 u; rw [hunit.1 u] at h; exact h
  have hq5_sp : q5.RespectsSpace st4 (rUnit + 2) S :=
    MPCProtocol.respectsSpace_mono hq5_res.2 (by dsimp only [S, batchedBlockBoxdotSpace]; omega)
  let st6 : Fin m → List (Fin (2 ^ w)) := fun u ↦ (distArray b recIn u).flatMap WVec.toList
  have hq6_run : q6.run st5 1 = st6 := funext fun u ↦ by
    rw [MPCProtocol.run_localStep]; dsimp only [st5, st6, sigCW, embW]
    have hlt : (distArray b (fun x ↦ encodeNatWord w (σC x).val) u).length < 2 ^ w := by
      have := distArray_length_le hb (fun x ↦ encodeNatWord w (σC x).val) u
      dsimp only [S, batchedBlockBoxdotSpace] at hS_w; omega
    rw [unpackPair_packPair hlt, decodeStream_wvec (by decide)]
    congr 1
    refine List.ext_getElem (by
        rw [List.length_map, List.length_zip, distArray_length_min hb, distArray_length_min hb,
          distArray_length_min hb, min_self]) fun i h1' h2' ↦ ?_
    simp only [List.getElem_map, List.getElem_zip, distArray_eq_drop_take hb, List.getElem_take,
      List.getElem_drop, List.getElem_ofFn, embVec, recIn, wvec2_getD_0, wvec2_getD_1]
  have hq6_sp : q6.RespectsSpace st5 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [st5, S, batchedBlockBoxdotSpace]
        simp only [batchedExtSpace_eq, segBitScanSpace_eq]
        rw [packPair_length]; have := distArray_length_le hb (fun x ↦ encodeNatWord w (σC x).val) u
        have := hemb_len u; dsimp only [sigCW]; omega)
      (fun u ↦ by
        have h' := congrFun hq6_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st6, S, batchedBlockBoxdotSpace]
        simp only [batchedExtSpace_eq, segBitScanSpace_eq]
        rw [length_flatMap_wvec]; have := distArray_length_le hb recIn u; omega)
  have hrec := recoverBatchedBoxdot_correct_and_space hb hn h1 hRec_w hn_w P A Bm
  have hR_eq : R = 1 + ((rExt + 2) + (1 + ((rExt + 2) +
      (1 + ((rUnit + 2) + (1 + recoverBatchedRounds)))))) := by
    dsimp only [R, batchedBlockBoxdotRounds, rExt, rUnit, recoverBatchedRounds]; omega
  refine ⟨fun u ↦ ?_, ?_⟩
  · rw [hR_eq]; dsimp only [Q]; unfold batchedBlockBoxdotProto
    change (q0.seq 1 (q1.seq (rExt + 2) (q2.seq 1 (q3.seq (rExt + 2)
      (q4.seq 1 (q5.seq (rUnit + 2) (q6.seq 1 q7))))))).run init _ u = _
    rw [MPCProtocol.run_seq, hq0_run, MPCProtocol.run_seq, hq1_run, MPCProtocol.run_seq, hq2_run,
      MPCProtocol.run_seq, hq3_run, MPCProtocol.run_seq, hq4_run, MPCProtocol.run_seq, hq5_run,
      MPCProtocol.run_seq, hq6_run]
    exact hrec.1 u
  · rw [hR_eq]; dsimp only [Q]; unfold batchedBlockBoxdotProto
    change (q0.seq 1 (q1.seq (rExt + 2) (q2.seq 1 (q3.seq (rExt + 2)
      (q4.seq 1 (q5.seq (rUnit + 2) (q6.seq 1 q7))))))).RespectsSpace init _ S
    refine MPCProtocol.respectsSpace_seq hq0_sp ?_; rw [hq0_run]
    refine MPCProtocol.respectsSpace_seq hq1_sp ?_; rw [hq1_run]
    refine MPCProtocol.respectsSpace_seq hq2_sp ?_; rw [hq2_run]
    refine MPCProtocol.respectsSpace_seq hq3_sp ?_; rw [hq3_run]
    refine MPCProtocol.respectsSpace_seq hq4_sp ?_; rw [hq4_run]
    refine MPCProtocol.respectsSpace_seq hq5_sp ?_; rw [hq5_run]
    refine MPCProtocol.respectsSpace_seq hq6_sp ?_; rw [hq6_run]
    exact MPCProtocol.respectsSpace_mono hrec.2
      (by
        dsimp only [S, batchedBlockBoxdotSpace, recoverBatchedSpace]
        simp only [batchedExtSpace_eq, segBitScanSpace_eq]; omega)

end BatchedBlockBoxdot

end Papers.arxiv_2404_13486
