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

public import Papers.arxiv_2404_13486.SubPermExtRight

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2404_13486.UnitMongeStepEnumCols

/-!
# Sub-Permutation Product Recovery Protocol

This module implements the `(colSortRounds cs.length + 15)`-round deterministic MPC protocol
`recoverSubPermBoxdotProto` (`main.tex:658-674`), which takes the extended square unit-Monge product
`permBoxdot σA σB : Equiv.Perm (Fin n₂)` together with the compacted row/column tables `sortedA`
and `sortedB`, restricts to the lower-left `kA × kB` submatrix (`boxdot_extendToPerm`), lifts back
to original row and column indices (`boxdot_compact`), sorts by row index, and redistributes to
block size `b` to output `subPermDistWords b w (boxdot P_A P_B)`.

## Main definitions

- `recoverSubPermRounds`, `recoverSubPermSpace`: round count and local space bound.
- `recoverSubPermBoxdotProto`: deterministic MPC recovery protocol.

## Main results

- `recoverSubPermBoxdot_correct_and_space`: exact correctness and local space bound.
-/

public section

namespace Papers.arxiv_2404_13486

section RecoverSubPermBoxdot

/-- Round count of `recoverSubPermBoxdotProto` for fanout schedule length `d`. -/
@[expose] def recoverSubPermRounds (d : ℕ) : ℕ :=
  colSortRounds d + 15

/-- Equational formula for `recoverSubPermRounds`. -/
theorem recoverSubPermRounds_eq (d : ℕ) : recoverSubPermRounds d = colSortRounds d + 15 := by rfl

/-- Local space bound of `recoverSubPermBoxdotProto` for block size `b`. -/
@[expose] def recoverSubPermSpace (b : ℕ) : ℕ :=
  40 * b + 32

/-- Equational formula for `recoverSubPermSpace`. -/
theorem recoverSubPermSpace_eq (b : ℕ) : recoverSubPermSpace b = 40 * b + 32 := by rfl

/-- Deterministic MPC protocol recovering `subPermDistWords b w (boxdot P_A P_B)` from
`packPair w sigmaC (packPair w [kA, kB] (packPair w sortedA sortedB))` (`main.tex:658-674`). -/
def recoverSubPermBoxdotProto (n₂ b w : ℕ) (cs : List ℕ) (hcs1 : ∀ c ∈ cs, 1 ≤ c) :
    MPCProtocol cs.prod (Fin (2 ^ w)) :=
  let m := cs.prod
  let z := encodeNatWord w 0
  let r0 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (sigmaC, rest1) := unpackPair mem
    let (kAB, rest2) := unpackPair rest1
    let (sAW, sBW) := unpackPair rest2
    let kAW := [kAB.getD 0 z]
    packPair w (packPair w kAW sAW) (packPair w sigmaC (packPair w kAB sBW))
  let emitShiftA : Fin m → List (Fin (2 ^ w)) → List (Fin m × WVec w 2) := fun u mem ↦
    let (kAW, sAW) := unpackPair mem
    let kA := (kAW.getD 0 z).val
    let sAV := decodeStream 2 (by decide) (WVec.ofList? 2) sAW
    sAV.zipIdx.filterMap fun p ↦
      let i := u.val * (2 * b) + p.2
      let r' := (n₂ - kA) + i
      let rowW := p.1.toList.getD 0 z
      if h : r' / b < m then some (⟨r' / b, h⟩, wvec2 (encodeNatWord w r') rowW) else none
  let r1 : MPCProtocol m (Fin (2 ^ w)) := (routeWVecMap emitShiftA).withSaved 1
  let r2 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun v mem ↦
    let (shW, saved1) := unpackPair mem
    let (sigmaC, rest1) := unpackPair saved1
    let (kAB, sBW) := unpackPair rest1
    let kA := (kAB.getD 0 z).val
    let kB := (kAB.getD 1 z).val
    let shV := decodeStream 2 (by decide) (WVec.ofList? 2) shW
    let matched := sigmaC.zipIdx.filterMap fun p ↦
      let r' := v.val * b + p.2
      let c' := p.1.val
      if n₂ - kA ≤ r' ∧ c' < kB then
        match shV.find? fun x ↦ decide ((x.toList.getD 0 z).val = r') with
        | some x => some (wvec2 p.1 (x.toList.getD 1 z))
        | none => none
      else none
    packPair w (matched.flatMap WVec.toList) sBW
  let emitMatch : Fin m → List (Fin (2 ^ w)) → List (Fin m × WVec w 2) := fun _ mem ↦
    let mV := decodeStream 2 (by decide) (WVec.ofList? 2) mem
    mV.filterMap fun x ↦
      let c' := (x.toList.getD 0 z).val
      if h : c' / (2 * b) < m then some (⟨c' / (2 * b), h⟩, x) else none
  let r3 : MPCProtocol m (Fin (2 ^ w)) := (routeWVecMap emitMatch).withSaved 1
  let r4 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (mAtV, sBW) := unpackPair mem
    let mV := decodeStream 2 (by decide) (WVec.ofList? 2) mAtV
    let sBV := decodeStream 2 (by decide) (WVec.ofList? 2) sBW
    (mV.map fun x ↦
      let c' := (x.toList.getD 0 z).val
      let rowW := x.toList.getD 1 z
      let colW := (sBV.getD (c' % (2 * b)) (WVec.zero w 2)).toList.getD 0 z
      wvec2 rowW colW).flatMap WVec.toList
  let r5 : MPCProtocol m (Fin (2 ^ w)) := fwSortWVec 2 (2 * b) w (by decide) cs hcs1
  let r6 : MPCProtocol m (Fin (2 ^ w)) := route2bToBPartialProto 2 m b w (by decide)
  r0.seq 1 (r1.seq 3 (r2.seq 1 (r3.seq 3 (r4.seq 1 (r5.seq (colSortRounds cs.length + 4) r6)))))

private lemma perm_flatMap_bucket_filterMap {α β : Type*} {m : ℕ}
    (l : List α) (f : α → Option (Fin m × β)) :
    ((List.finRange m).flatMap fun v ↦
      l.filterMap fun x ↦ (f x).bind fun p ↦ if p.1 = v then some p.2 else none).Perm
    (l.filterMap fun x ↦ (f x).map Prod.snd) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases hfa : f a with
    | none =>
      simp only [List.filterMap_cons, hfa, Option.bind_none, Option.map_none]
      exact ih
    | some p =>
      rcases p with ⟨v₀, y⟩
      simp only [List.filterMap_cons, hfa, Option.bind_some, Option.map_some]
      have hcons : ∀ (L : List (Fin m)), L.Nodup → v₀ ∈ L →
          (L.flatMap fun v ↦
            (if v₀ = v then [y] else []) ++
              t.filterMap fun x ↦ (f x).bind fun q ↦ if q.1 = v then some q.2 else none).Perm
          (y :: L.flatMap fun v ↦
            t.filterMap fun x ↦ (f x).bind fun q ↦ if q.1 = v then some q.2 else none) := by
        intro L hnd hv₀
        induction L with
        | nil => simp at hv₀
        | cons v ts ihts =>
          rw [List.nodup_cons] at hnd
          simp only [List.flatMap_cons]
          by_cases hvv : v₀ = v
          · subst hvv
            simp only [↓reduceIte, List.cons_append]
            refine List.Perm.cons y (List.Perm.append_left _ ?_)
            have hrest : (ts.flatMap fun v' ↦
                (if v₀ = v' then [y] else []) ++
                  t.filterMap fun x ↦ (f x).bind fun q ↦ if q.1 = v' then some q.2 else none) =
                ts.flatMap fun v' ↦
                  t.filterMap fun x ↦ (f x).bind fun q ↦ if q.1 = v' then some q.2 else none := by
              refine List.flatMap_congr fun v' hv' ↦ ?_
              have hne : v₀ ≠ v' := fun h ↦ hnd.1 (h ▸ hv')
              simp [hne]
            rw [hrest]
          · simp only [hvv, ↓reduceIte, List.nil_append]
            exact (List.Perm.append_left _ (ihts hnd.2
              ((List.mem_cons.mp hv₀).resolve_left hvv))).trans List.perm_middle
      refine (List.Perm.of_eq ?_).trans
        ((hcons (List.finRange m) (List.nodup_finRange m) (List.mem_finRange v₀)).trans
          (List.Perm.cons y ih))
      refine List.flatMap_congr fun v _ ↦ ?_
      by_cases h : v₀ = v <;> simp [h]

/-- Exact correctness and space bound for `recoverSubPermBoxdotProto` (`main.tex:658-674`). -/
theorem recoverSubPermBoxdot_correct_and_space {n₁ n₂ n₃ b w : ℕ}
    (hb : 0 < b) (cs : List ℕ) (hcs : ∀ c ∈ cs, 2 ≤ c ∧ 2 * c ^ 2 ≤ 2 * b)
    (hn₁ : n₁ ≤ cs.prod * b) (hn₂ : n₂ ≤ cs.prod * b)
    (h1 : 1 < 2 ^ w) (hn₁_w : n₁ < 2 ^ w) (hn₂_w : n₂ < 2 ^ w) (hn₃_w : n₃ < 2 ^ w)
    (hS_w : recoverSubPermSpace b < 2 ^ w)
    (P_A : Fin n₁ ≃. Fin n₂) (P_B : Fin n₂ ≃. Fin n₃) :
    let hcs1 : ∀ c ∈ cs, 1 ≤ c := fun c hc ↦ le_trans (by omega) (hcs c hc).1
    let nzA := subPermNonzeros P_A
    let nzB := subPermNonzerosCol P_B
    let kA := nzA.length
    let kB := nzB.length
    let A' := compactLeftSubPerm P_A
    let B' := compactRightSubPerm P_B
    let hA_tot : ∀ i : Fin kA, ∃ c : Fin n₂, A' i = some c := fun i ↦
      ⟨(nzA[i.val]).2, (compactLeft_spec P_A).2.2 i⟩
    let hB_tot : ∀ j : Fin kB, ∃ r : Fin n₂, B' r = some j := fun j ↦
      ⟨(nzB[j.val]).2, (compactRight_spec P_B).2.2 j⟩
    let σA := extendLeftSubPerm A' hA_tot
    let σB := extendRightSubPerm B' hB_tot
    let sortedA : Fin kA → WVec w 2 := fun i ↦
      wvec2 (encodeNatWord w (nzA[i.val]).1.val) (encodeNatWord w (nzA[i.val]).2.val)
    let sortedB : Fin kB → WVec w 2 := fun j ↦
      wvec2 (encodeNatWord w (nzB[j.val]).1.val) (encodeNatWord w (nzB[j.val]).2.val)
    let init : Fin cs.prod → List (Fin (2 ^ w)) := fun u ↦
      packPair w (distArray b (fun r : Fin n₂ ↦ encodeNatWord w (permBoxdot σA σB r).val) u)
        (packPair w [encodeNatWord w kA, encodeNatWord w kB]
          (packPair w ((distArray (2 * b) sortedA u).flatMap WVec.toList)
            ((distArray (2 * b) sortedB u).flatMap WVec.toList)))
    (∀ u : Fin cs.prod,
      (recoverSubPermBoxdotProto n₂ b w cs hcs1).run init (recoverSubPermRounds cs.length) u =
        subPermDistWords b w (boxdot P_A P_B) u) ∧
    (recoverSubPermBoxdotProto n₂ b w cs hcs1).RespectsSpace init
      (recoverSubPermRounds cs.length) (recoverSubPermSpace b) := by
  classical
  intro hcs1 nzA nzB kA kB A' B' hA_tot hB_tot σA σB sortedA sortedB init
  let m := cs.prod
  let z := encodeNatWord w 0
  let S := recoverSubPermSpace b
  have h2b_pos : 0 < 2 * b := by omega
  have h2b_even : 2 ∣ 2 * b := ⟨b, rfl⟩
  have h2b_w : 2 * b < 2 ^ w := by dsimp only [S, recoverSubPermSpace] at hS_w; omega
  have hkA_le : kA ≤ n₂ := le_trans (subPermNonzeros_spec P_A).2.2.2 (min_le_right ..)
  have hkB_le : kB ≤ n₂ := le_trans (subPermNonzerosCol_spec P_B).2.2.2 (min_le_right ..)
  have hkA_le_m2b : kA ≤ m * (2 * b) := by
    dsimp only [m]
    have : cs.prod * b ≤ cs.prod * (2 * b) := Nat.mul_le_mul_left cs.prod (by omega)
    omega
  have hkB_le_m2b : kB ≤ m * (2 * b) := by
    dsimp only [m]
    have : cs.prod * b ≤ cs.prod * (2 * b) := Nat.mul_le_mul_left cs.prod (by omega)
    omega
  have hkA_w : kA < 2 ^ w := lt_of_le_of_lt hkA_le hn₂_w
  have hkB_w : kB < 2 ^ w := lt_of_le_of_lt hkB_le hn₂_w
  have hdiv_b : ∀ r : Fin n₂, r.val / b < m := fun r ↦
    Nat.div_lt_of_lt_mul (mul_comm m b ▸ lt_of_lt_of_le r.isLt hn₂)
  have hdiv_2b : ∀ j : Fin kB, j.val / (2 * b) < m := fun j ↦
    Nat.div_lt_of_lt_mul (mul_comm m (2 * b) ▸ lt_of_lt_of_le j.isLt hkB_le_m2b)
  -- Key algebraic identity linking `permBoxdot σA σB` to `boxdot P_A P_B`.
  have hσA_ext := (extendLeftSubPerm_spec A' hA_tot).2.1
  have hσB_ext := (extendRightSubPerm_spec B' hB_tot).2.2
  have hbd_ext := boxdot_extendToPerm (A := A') (B := B') (σA := σA) (σB := σB)
    hkA_le hkB_le hσA_ext hσB_ext
  have hcomp_left := compactLeft_spec P_A
  have hcomp_right := compactRight_spec P_B
  have hbd_comp := boxdot_compact (compactLeftEmb P_A) (compactRightEmb P_B) P_A P_B A' B'
    hcomp_left.1 hcomp_left.2.1 hcomp_right.1 hcomp_right.2.1
  let sigmaC_w : Fin m → List (Fin (2 ^ w)) := fun u ↦
    distArray b (fun r : Fin n₂ ↦ encodeNatWord w (permBoxdot σA σB r).val) u
  let sA_w : Fin m → List (Fin (2 ^ w)) := fun u ↦
    (distArray (2 * b) sortedA u).flatMap WVec.toList
  let sB_w : Fin m → List (Fin (2 ^ w)) := fun u ↦
    (distArray (2 * b) sortedB u).flatMap WVec.toList
  let kAB_w : List (Fin (2 ^ w)) := [encodeNatWord w kA, encodeNatWord w kB]
  have hsigmaC_len : ∀ u, (sigmaC_w u).length ≤ b := fun u ↦ distArray_length_le hb _ u
  have hsA_len : ∀ u, (sA_w u).length ≤ 4 * b := fun u ↦ by
    dsimp only [sA_w]; rw [length_flatMap_wvec2_list]
    have := distArray_length_le h2b_pos sortedA u; omega
  have hsB_len : ∀ u, (sB_w u).length ≤ 4 * b := fun u ↦ by
    dsimp only [sB_w]; rw [length_flatMap_wvec2_list]
    have := distArray_length_le h2b_pos sortedB u; omega
  let r0 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (sigmaC, rest1) := unpackPair mem
    let (kAB, rest2) := unpackPair rest1
    let (sAW, sBW) := unpackPair rest2
    let kAW := [kAB.getD 0 z]
    packPair w (packPair w kAW sAW) (packPair w sigmaC (packPair w kAB sBW))
  let emitShiftA : Fin m → List (Fin (2 ^ w)) → List (Fin m × WVec w 2) := fun u mem ↦
    let (kAW, sAW) := unpackPair mem
    let kA' := (kAW.getD 0 z).val
    let sAV := decodeStream 2 (by decide) (WVec.ofList? 2) sAW
    sAV.zipIdx.filterMap fun p ↦
      let i := u.val * (2 * b) + p.2
      let r' := (n₂ - kA') + i
      let rowW := p.1.toList.getD 0 z
      if h : r' / b < m then some (⟨r' / b, h⟩, wvec2 (encodeNatWord w r') rowW) else none
  let r1 : MPCProtocol m (Fin (2 ^ w)) := (routeWVecMap emitShiftA).withSaved 1
  let r2 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun v mem ↦
    let (shW, saved1) := unpackPair mem
    let (sigmaC, rest1) := unpackPair saved1
    let (kAB, sBW) := unpackPair rest1
    let kA' := (kAB.getD 0 z).val
    let kB' := (kAB.getD 1 z).val
    let shV := decodeStream 2 (by decide) (WVec.ofList? 2) shW
    let matched := sigmaC.zipIdx.filterMap fun p ↦
      let r' := v.val * b + p.2
      let c' := p.1.val
      if n₂ - kA' ≤ r' ∧ c' < kB' then
        match shV.find? fun x ↦ decide ((x.toList.getD 0 z).val = r') with
        | some x => some (wvec2 p.1 (x.toList.getD 1 z))
        | none => none
      else none
    packPair w (matched.flatMap WVec.toList) sBW
  let emitMatch : Fin m → List (Fin (2 ^ w)) → List (Fin m × WVec w 2) := fun _ mem ↦
    let mV := decodeStream 2 (by decide) (WVec.ofList? 2) mem
    mV.filterMap fun x ↦
      let c' := (x.toList.getD 0 z).val
      if h : c' / (2 * b) < m then some (⟨c' / (2 * b), h⟩, x) else none
  let r3 : MPCProtocol m (Fin (2 ^ w)) := (routeWVecMap emitMatch).withSaved 1
  let r4 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (mAtV, sBW) := unpackPair mem
    let mV := decodeStream 2 (by decide) (WVec.ofList? 2) mAtV
    let sBV := decodeStream 2 (by decide) (WVec.ofList? 2) sBW
    (mV.map fun x ↦
      let c' := (x.toList.getD 0 z).val
      let rowW := x.toList.getD 1 z
      let colW := (sBV.getD (c' % (2 * b)) (WVec.zero w 2)).toList.getD 0 z
      wvec2 rowW colW).flatMap WVec.toList
  let r5 : MPCProtocol m (Fin (2 ^ w)) := fwSortWVec 2 (2 * b) w (by decide) cs hcs1
  let r6 : MPCProtocol m (Fin (2 ^ w)) := route2bToBPartialProto 2 m b w (by decide)
  -- Step 0 (`r0`).
  let act0 : Fin m → List (Fin (2 ^ w)) := fun u ↦ packPair w [encodeNatWord w kA] (sA_w u)
  let sav0 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w (sigmaC_w u) (packPair w kAB_w (sB_w u))
  let st0 : Fin m → List (Fin (2 ^ w)) := fun u ↦ packPair w (act0 u) (sav0 u)
  have hact0_len : ∀ u, (act0 u).length ≤ 4 * b + 2 := fun u ↦ by
    dsimp only [act0]; rw [packPair_length]
    have := hsA_len u; simp only [List.length_singleton]; omega
  have hsav0_len : ∀ u, (sav0 u).length ≤ 5 * b + 4 := fun u ↦ by
    dsimp only [sav0]; rw [packPair_length, packPair_length]
    have := hsigmaC_len u; have := hsB_len u; dsimp only [kAB_w]; simp only [List.length_cons,
      List.length_nil]; omega
  have hinit_len : ∀ u, (init u).length ≤ 9 * b + 5 := fun u ↦ by
    have h1' := hsigmaC_len u
    have h2' := hsA_len u
    have h3' := hsB_len u
    dsimp only [sigmaC_w, sA_w, sB_w] at h1' h2' h3'
    dsimp only [init, kAB_w]; rw [packPair_length, packPair_length, packPair_length]
    simp only [List.length_cons, List.length_nil]; omega
  have hr0_run : r0.run init 1 = st0 := funext fun u ↦ by
    rw [MPCProtocol.run_localStep]
    have h1' : (sigmaC_w u).length < 2 ^ w := by
      have := hsigmaC_len u; dsimp only [S, recoverSubPermSpace] at hS_w; omega
    have h2' : kAB_w.length < 2 ^ w := by
      dsimp only [kAB_w, S, recoverSubPermSpace] at hS_w ⊢
      simp only [List.length_cons, List.length_nil]; omega
    have h3' : (sA_w u).length < 2 ^ w := by
      have := hsA_len u; dsimp only [S, recoverSubPermSpace] at hS_w; omega
    change (let (sigmaC, rest1) := unpackPair (packPair w (sigmaC_w u)
              (packPair w kAB_w (packPair w (sA_w u) (sB_w u))))
            let (kAB, rest2) := unpackPair rest1
            let (sAW, sBW) := unpackPair rest2
            let kAW := [kAB.getD 0 z]
            packPair w (packPair w kAW sAW) (packPair w sigmaC (packPair w kAB sBW))) = st0 u
    rw [unpackPair_packPair h1']; dsimp only []
    rw [unpackPair_packPair h2']; dsimp only []
    rw [unpackPair_packPair h3']; rfl
  have hr0_sp : r0.RespectsSpace init 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by have := hinit_len u; dsimp only [S, recoverSubPermSpace]; omega)
      (fun u ↦ by
        have h' := congrFun hr0_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st0, S, recoverSubPermSpace]; rw [packPair_length]
        have := hact0_len u; have := hsav0_len u; omega)
  -- Step 1 (`r1`: scatter shifted row-index pairs `(n₂ - kA + i, rowEmb i)`).
  have hemitShiftA : ∀ u : Fin m, emitShiftA u (act0 u) =
      distArray (2 * b) (fun i : Fin kA ↦
        let r' : Fin n₂ := ⟨(n₂ - kA) + i.val, by omega⟩
        ((⟨r'.val / b, hdiv_b r'⟩ : Fin m),
          wvec2 (encodeNatWord w r'.val) (encodeNatWord w (nzA[i.val]).1.val))) u := fun u ↦ by
    dsimp only [emitShiftA, act0, sA_w]
    rw [unpackPair_packPair (by rw [List.length_singleton]; omega), decodeStream_wvec (by decide)]
    simp only [List.getD_cons_zero, encodeNatWord_val hkA_w]
    rw [distArray_zipIdx h2b_pos sortedA u, distArray_eq_filterMap, distArray_eq_filterMap]
    generalize List.finRange kA = l
    induction l with
    | nil => rfl
    | cons i t ih =>
      by_cases hd : i.val / (2 * b) = u.val
      · have hi_eq : u.val * (2 * b) + i.val % (2 * b) = i.val := by
          rw [← hd, mul_comm]; exact Nat.div_add_mod i.val (2 * b)
        let r' : Fin n₂ := ⟨(n₂ - kA) + i.val, by omega⟩
        have hdiv : ((n₂ - kA) + i.val) / b < m := hdiv_b r'
        simp only [List.filterMap_cons, hd, ↓reduceIte, hi_eq, sortedA, wvec2_getD_0, hdiv,
          ↓reduceDIte]
        exact congrArg _ ih
      · simp only [List.filterMap_cons, hd, ↓reduceIte]; exact ih
  let shRecv : Fin m → List (WVec w 2) := fun v ↦
    (List.finRange kA).filterMap fun i : Fin kA ↦
      let r' : Fin n₂ := ⟨(n₂ - kA) + i.val, by omega⟩
      if r'.val / b = v.val then
        some (wvec2 (encodeNatWord w r'.val) (encodeNatWord w (nzA[i.val]).1.val))
      else none
  have hshRecv_eq : ∀ v : Fin m,
      ((List.finRange m).flatMap fun u ↦
        (emitShiftA u (act0 u)).filterMap fun p ↦ if p.1 = v then some p.2 else none) =
      shRecv v := fun v ↦ by
    simp_rw [hemitShiftA]
    rw [← List.filterMap_flatMap, distArray_flatMap_eq h2b_pos hkA_le_m2b, List.ofFn_eq_map,
      List.filterMap_map]
    refine List.filterMap_congr fun i _ ↦ ?_
    dsimp only [Function.comp_apply]
    by_cases hd : ((n₂ - kA) + i.val) / b = v.val <;> simp [Fin.ext_iff, hd]
  have hshRecv_len : ∀ v : Fin m, (shRecv v).length ≤ b := fun v ↦ by
    dsimp only [shRecv]
    have hkey_eq : ((List.finRange kA).filterMap fun i : Fin kA ↦
        let r' : Fin n₂ := ⟨(n₂ - kA) + i.val, by omega⟩
        if r'.val / b = v.val then
          some (wvec2 (encodeNatWord w r'.val) (encodeNatWord w (nzA[i.val]).1.val))
        else none).length =
      ((List.finRange kA).filterMap fun i : Fin kA ↦
        let r' : Fin n₂ := ⟨(n₂ - kA) + i.val, by omega⟩
        if r'.val / b = v.val then
          some (⟨r'.val % b, Nat.mod_lt _ hb⟩ : Fin b)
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
        let r' : Fin n₂ := ⟨(n₂ - kA) + i.val, by omega⟩
        if r'.val / b = v.val then some (⟨r'.val % b, Nat.mod_lt _ hb⟩ : Fin b) else none)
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
  have hr1_inner_sp : (routeWVecMap emitShiftA).RespectsSpace act0 1 (4 * b + 2) :=
    routeWVecMap_respectsSpace _ _ _ hact0_len
      (fun u ↦ by
        rw [hemitShiftA u]
        have := distArray_length_le h2b_pos (fun i : Fin kA ↦
          let r' : Fin n₂ := ⟨(n₂ - kA) + i.val, by omega⟩
          ((⟨r'.val / b, hdiv_b r'⟩ : Fin m),
            wvec2 (encodeNatWord w r'.val) (encodeNatWord w (nzA[i.val]).1.val))) u
        omega)
      (fun v ↦ by rw [hshRecv_eq v]; have := hshRecv_len v; omega)
  have hr1_res := MPCProtocol.withSaved_run_and_space h1
    (by dsimp only [S, recoverSubPermSpace] at hS_w; omega) hr1_inner_sp hsav0_len
  let st1 : Fin m → List (Fin (2 ^ w)) := fun v ↦
    packPair w ((shRecv v).flatMap WVec.toList) (sav0 v)
  have hr1_run : r1.run st0 3 = st1 := funext fun v ↦ by
    have h := hr1_res.1 v
    rw [routeWVecMap_run, hshRecv_eq v] at h; exact h
  have hr1_sp : r1.RespectsSpace st0 3 S :=
    MPCProtocol.respectsSpace_mono hr1_res.2 (by dsimp only [S, recoverSubPermSpace]; omega)
  -- Step 2 (`r2`: filter lower-left `kA × kB` entries of `permBoxdot σA σB`).
  let matchedV : Fin m → List (WVec w 2) := fun v ↦
    (List.finRange n₂).filterMap fun r' : Fin n₂ ↦
      if hdiv : r'.val / b = v.val then
        if hcond : n₂ - kA ≤ r'.val ∧ (permBoxdot σA σB r').val < kB then
          let i : Fin kA := ⟨r'.val - (n₂ - kA), by omega⟩
          some (wvec2 (encodeNatWord w (permBoxdot σA σB r').val)
            (encodeNatWord w (nzA[i.val]).1.val))
        else none
      else none
  have hmatchedV_len : ∀ v : Fin m, (matchedV v).length ≤ b := fun v ↦ by
    dsimp only [matchedV]
    have hkey_eq : ((List.finRange n₂).filterMap fun r' : Fin n₂ ↦
        if r'.val / b = v.val then
          if hcond : n₂ - kA ≤ r'.val ∧ (permBoxdot σA σB r').val < kB then
            let i : Fin kA := ⟨r'.val - (n₂ - kA), by omega⟩
            some (wvec2 (encodeNatWord w (permBoxdot σA σB r').val)
              (encodeNatWord w (nzA[i.val]).1.val))
          else none
        else none).length ≤
      ((List.finRange n₂).filterMap fun r' : Fin n₂ ↦
        if r'.val / b = v.val then
          some (⟨r'.val % b, Nat.mod_lt _ hb⟩ : Fin b)
        else none).length := by
      generalize List.finRange n₂ = l
      induction l with
      | nil => simp
      | cons r' t ih =>
        simp only [List.filterMap_cons]
        by_cases hd : r'.val / b = v.val
        · by_cases hc : n₂ - kA ≤ r'.val ∧ (permBoxdot σA σB r').val < kB
          · simp only [hd, hc, and_self, ↓reduceIte, ↓reduceDIte, List.length_cons]
            exact Nat.succ_le_succ ih
          · simp only [hd, hc, ↓reduceIte, ↓reduceDIte, List.length_cons]
            exact le_trans ih (Nat.le_succ _)
        · simp only [hd, ↓reduceIte]; exact ih
    refine le_trans hkey_eq ?_
    have hle := filterMap_flatMap_length_le_card (List.finRange n₂)
      (fun r' : Fin n₂ ↦
        if r'.val / b = v.val then some (⟨r'.val % b, Nat.mod_lt _ hb⟩ : Fin b) else none)
      (fun r₁ _ r₂ _ hEq hsome ↦ by
        by_cases hd1 : r₁.val / b = v.val
        · by_cases hd2 : r₂.val / b = v.val
          · simp only [hd1, hd2, ↓reduceIte, Option.some.injEq, Fin.ext_iff] at hEq
            exact Fin.ext (by
              rw [← Nat.div_add_mod r₁.val b, ← Nat.div_add_mod r₂.val b, hd1, hd2, hEq])
          · simp [hd1, hd2] at hEq
        · simp [hd1] at hsome)
      (List.nodup_finRange n₂)
    simpa using hle
  let st2 : Fin m → List (Fin (2 ^ w)) := fun v ↦
    packPair w ((matchedV v).flatMap WVec.toList) (sB_w v)
  have hshRecv_find : ∀ (v : Fin m) (r' : Fin n₂), r'.val / b = v.val →
      (hge : n₂ - kA ≤ r'.val) →
      (shRecv v).find? (fun x ↦ decide ((x.toList.getD 0 z).val = r'.val)) =
        some (wvec2 (encodeNatWord w r'.val)
          (encodeNatWord w (nzA[r'.val - (n₂ - kA)]'(by
            have := r'.isLt; have hadd : n₂ - kA + kA = n₂ := Nat.sub_add_cancel hkA_le
            change r'.val - (n₂ - kA) < kA; omega)).1.val)) :=
    fun v r' hdiv hge ↦ by
    let i₀ : Fin kA := ⟨r'.val - (n₂ - kA), by
      have := r'.isLt; have hadd : n₂ - kA + kA = n₂ := Nat.sub_add_cancel hkA_le; omega⟩
    have hr₀ : (n₂ - kA) + i₀.val = r'.val := by dsimp only [i₀]; omega
    cases hf : (shRecv v).find? (fun x ↦ decide ((x.toList.getD 0 z).val = r'.val)) with
    | none =>
      have hmem : wvec2 (encodeNatWord w r'.val) (encodeNatWord w (nzA[i₀.val]'i₀.isLt).1.val) ∈
          shRecv v := by
        dsimp only [shRecv]; rw [List.mem_filterMap]
        exact ⟨i₀, List.mem_finRange i₀, by simp [hr₀, hdiv]⟩
      have hfalse := List.find?_eq_none.mp hf _ hmem
      rw [wvec2_getD_0, encodeNatWord_val (lt_trans r'.isLt hn₂_w)] at hfalse
      simp at hfalse
    | some x =>
      have hx_mem := List.mem_of_find?_eq_some hf
      have hx_eq : (x.toList.getD 0 z).val = r'.val := by
        have := List.find?_some hf; simpa using this
      dsimp only [shRecv] at hx_mem; rw [List.mem_filterMap] at hx_mem
      rcases hx_mem with ⟨i, _, hi⟩
      by_cases hd : ((n₂ - kA) + i.val) / b = v.val
      · simp only [hd, ↓reduceIte, Option.some.injEq] at hi
        rw [← hi, wvec2_getD_0, encodeNatWord_val (by have := i.isLt; omega)] at hx_eq
        have hi_eq : i.val = r'.val - (n₂ - kA) := by omega
        rw [← hi]; congr 1
        exact congrArg₂ wvec2 (congrArg (encodeNatWord w) hx_eq) (by simp only [hi_eq])
      · simp [hd] at hi
  have hr2_run : r2.run st1 1 = st2 := funext fun v ↦ by
    rw [MPCProtocol.run_localStep]
    have h1' : ((shRecv v).flatMap WVec.toList).length < 2 ^ w := by
      rw [length_flatMap_wvec2_list]; have := hshRecv_len v
      dsimp only [S, recoverSubPermSpace] at hS_w; omega
    have h2' : (sigmaC_w v).length < 2 ^ w := by
      have := hsigmaC_len v; dsimp only [S, recoverSubPermSpace] at hS_w; omega
    have h3' : kAB_w.length < 2 ^ w := by
      dsimp only [kAB_w, S, recoverSubPermSpace] at hS_w ⊢
      simp only [List.length_cons, List.length_nil]; omega
    dsimp only [st1, sav0, st2]
    rw [unpackPair_packPair h1', unpackPair_packPair h2', unpackPair_packPair h3',
      decodeStream_wvec (by decide)]
    dsimp only [kAB_w]
    simp only [List.getD_cons_zero, List.getD_cons_succ, encodeNatWord_val hkA_w,
      encodeNatWord_val hkB_w]
    congr 2
    dsimp only [sigmaC_w, matchedV]
    rw [distArray_zipIdx hb _ v]
    generalize List.finRange n₂ = l
    induction l with
    | nil => rfl
    | cons r' t ih =>
      by_cases hd : r'.val / b = v.val
      · have hr_eq : v.val * b + r'.val % b = r'.val := by
          rw [← hd, mul_comm]; exact Nat.div_add_mod r'.val b
        simp only [List.filterMap_cons, hd, ↓reduceIte, hr_eq,
          encodeNatWord_val (lt_trans (permBoxdot σA σB r').isLt hn₂_w)]
        by_cases hcond : n₂ - kA ≤ r'.val ∧ (permBoxdot σA σB r').val < kB
        · simp only [hcond, and_self, ↓reduceIte, ↓reduceDIte,
            hshRecv_find v r' hd hcond.1, wvec2_getD_1]
          exact congrArg _ ih
        · simp only [hcond, ↓reduceIte, ↓reduceDIte]; exact ih
      · simp only [List.filterMap_cons, hd, ↓reduceIte]; exact ih
  have hr2_sp : r2.RespectsSpace st1 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun v ↦ by
        dsimp only [st1, S, recoverSubPermSpace]
        rw [packPair_length, length_flatMap_wvec2_list]
        have := hshRecv_len v; have := hsav0_len v; omega)
      (fun v ↦ by
        have h' := congrFun hr2_run v; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st2, S, recoverSubPermSpace]; rw [packPair_length, length_flatMap_wvec2_list]
        have := hmatchedV_len v; have := hsB_len v; omega)
  -- Step 3 (`r3`: scatter matched `(c', rowEmb i)` to machine `c' / (2 * b)`).
  have hmatchedV_flat : (List.finRange m).flatMap matchedV =
      (List.finRange n₂).filterMap fun r' : Fin n₂ ↦
        if hcond : n₂ - kA ≤ r'.val ∧ (permBoxdot σA σB r').val < kB then
          let i : Fin kA := ⟨r'.val - (n₂ - kA), by omega⟩
          some (wvec2 (encodeNatWord w (permBoxdot σA σB r').val)
            (encodeNatWord w (nzA[i.val]).1.val))
        else none := by
    have hmv_eq : ∀ v : Fin m, matchedV v =
        (distArray b (fun r' : Fin n₂ ↦
          if hcond : n₂ - kA ≤ r'.val ∧ (permBoxdot σA σB r').val < kB then
            let i : Fin kA := ⟨r'.val - (n₂ - kA), by omega⟩
            some (wvec2 (encodeNatWord w (permBoxdot σA σB r').val)
              (encodeNatWord w (nzA[i.val]).1.val))
          else none) v).filterMap id := fun v ↦ by
      dsimp only [matchedV]
      rw [distArray_eq_filterMap]
      generalize List.finRange n₂ = l
      induction l with
      | nil => rfl
      | cons r' t ih =>
        by_cases hd : r'.val / b = v.val
        · by_cases hc : n₂ - kA ≤ r'.val ∧ (permBoxdot σA σB r').val < kB
          · simp only [List.filterMap_cons, hd, hc, and_self, ↓reduceIte, ↓reduceDIte, id_eq]
            exact congrArg _ ih
          · simp only [List.filterMap_cons, hd, hc, ↓reduceIte, ↓reduceDIte, id_eq]; exact ih
        · simp only [List.filterMap_cons, hd, ↓reduceIte]; exact ih
    change (List.finRange m).flatMap (fun v ↦ matchedV v) = _
    simp_rw [hmv_eq]
    rw [← List.filterMap_flatMap, distArray_flatMap_eq hb hn₂, List.ofFn_eq_map,
      List.filterMap_map]
    rfl
  let recvMatch : Fin m → List (WVec w 2) := fun v ↦
    (List.finRange n₂).filterMap fun r' : Fin n₂ ↦
      if hcond : n₂ - kA ≤ r'.val ∧ (permBoxdot σA σB r').val < kB then
        if (permBoxdot σA σB r').val / (2 * b) = v.val then
          let i : Fin kA := ⟨r'.val - (n₂ - kA), by omega⟩
          some (wvec2 (encodeNatWord w (permBoxdot σA σB r').val)
            (encodeNatWord w (nzA[i.val]'i.isLt).1.val))
        else none
      else none
  have hrecvMatch_eq : ∀ v : Fin m,
      ((List.finRange m).flatMap fun u ↦
        (emitMatch u ((matchedV u).flatMap WVec.toList)).filterMap
          fun p ↦ if p.1 = v then some p.2 else none) = recvMatch v := fun v ↦ by
    have hemitM : ∀ u : Fin m, emitMatch u ((matchedV u).flatMap WVec.toList) =
        (matchedV u).filterMap fun x ↦
          let c' := (x.toList.getD 0 z).val
          if h : c' / (2 * b) < m then some (⟨c' / (2 * b), h⟩, x) else none := fun u ↦ by
      dsimp only [emitMatch]; rw [decodeStream_wvec (by decide)]
    simp_rw [hemitM]
    rw [← List.filterMap_flatMap, ← List.filterMap_flatMap, hmatchedV_flat,
      List.filterMap_filterMap, List.filterMap_filterMap]
    refine List.filterMap_congr fun r' _ ↦ ?_
    by_cases hc : n₂ - kA ≤ r'.val ∧ (permBoxdot σA σB r').val < kB
    · have hdiv_lt : (permBoxdot σA σB r').val / (2 * b) < m :=
        hdiv_2b ⟨(permBoxdot σA σB r').val, hc.2⟩
      simp only [hc, and_self, ↓reduceDIte, Option.bind_some, wvec2_getD_0,
        encodeNatWord_val (lt_trans (permBoxdot σA σB r').isLt hn₂_w), hdiv_lt, Fin.ext_iff]
    · simp only [hc, ↓reduceDIte, Option.bind_none]
  have hrecvMatch_len : ∀ v : Fin m, (recvMatch v).length ≤ 2 * b := fun v ↦ by
    dsimp only [recvMatch]
    have hkey_eq : ((List.finRange n₂).filterMap fun r' : Fin n₂ ↦
        if hcond : n₂ - kA ≤ r'.val ∧ (permBoxdot σA σB r').val < kB then
          if (permBoxdot σA σB r').val / (2 * b) = v.val then
            let i : Fin kA := ⟨r'.val - (n₂ - kA), by omega⟩
            some (wvec2 (encodeNatWord w (permBoxdot σA σB r').val)
              (encodeNatWord w (nzA[i.val]'i.isLt).1.val))
          else none
        else none).length =
      ((List.finRange n₂).filterMap fun r' : Fin n₂ ↦
        if n₂ - kA ≤ r'.val ∧ (permBoxdot σA σB r').val < kB then
          if (permBoxdot σA σB r').val / (2 * b) = v.val then
            some (⟨(permBoxdot σA σB r').val % (2 * b), Nat.mod_lt _ h2b_pos⟩ : Fin (2 * b))
          else none
        else none).length := by
      generalize List.finRange n₂ = l
      induction l with
      | nil => rfl
      | cons r' t ih =>
        by_cases hc : n₂ - kA ≤ r'.val ∧ (permBoxdot σA σB r').val < kB
        · by_cases hd : (permBoxdot σA σB r').val / (2 * b) = v.val
          · simp only [List.filterMap_cons, hc, and_self, hd, ↓reduceDIte, ↓reduceIte,
              List.length_cons, ih]
          · simp only [List.filterMap_cons, hc, and_self, hd, ↓reduceDIte, ↓reduceIte, ih]
        · simp only [List.filterMap_cons, hc, ↓reduceDIte, ↓reduceIte, ih]
    rw [hkey_eq]
    have hle := filterMap_flatMap_length_le_card (List.finRange n₂)
      (fun r' : Fin n₂ ↦
        if n₂ - kA ≤ r'.val ∧ (permBoxdot σA σB r').val < kB then
          if (permBoxdot σA σB r').val / (2 * b) = v.val then
            some (⟨(permBoxdot σA σB r').val % (2 * b), Nat.mod_lt _ h2b_pos⟩ : Fin (2 * b))
          else none
        else none)
      (fun r₁ _ r₂ _ hEq hsome ↦ by
        by_cases hc1 : n₂ - kA ≤ r₁.val ∧ (permBoxdot σA σB r₁).val < kB
        · by_cases hd1 : (permBoxdot σA σB r₁).val / (2 * b) = v.val
          · by_cases hc2 : n₂ - kA ≤ r₂.val ∧ (permBoxdot σA σB r₂).val < kB
            · by_cases hd2 : (permBoxdot σA σB r₂).val / (2 * b) = v.val
              · simp only [hc1, hd1, hc2, hd2, and_self, ↓reduceIte, Option.some.injEq,
                  Fin.ext_iff] at hEq
                have hcEq : permBoxdot σA σB r₁ = permBoxdot σA σB r₂ := Fin.ext (by
                  rw [← Nat.div_add_mod (permBoxdot σA σB r₁).val (2 * b),
                    ← Nat.div_add_mod (permBoxdot σA σB r₂).val (2 * b), hd1, hd2, hEq])
                exact (permBoxdot σA σB).injective hcEq
              · simp only [hc1, hd1, hc2, hd2, and_self, ↓reduceIte, reduceCtorEq] at hEq
            · simp only [hc1, hd1, hc2, and_self, ↓reduceIte, reduceCtorEq] at hEq
          · simp only [hc1, hd1, and_self, ↓reduceIte, Option.isSome_none,
              Bool.false_eq_true] at hsome
        · simp only [hc1, ↓reduceIte, Option.isSome_none, Bool.false_eq_true] at hsome)
      (List.nodup_finRange n₂)
    simpa using hle
  have hr3_inner_sp : (routeWVecMap emitMatch).RespectsSpace
      (fun u ↦ (matchedV u).flatMap WVec.toList) 1 (4 * b) :=
    routeWVecMap_respectsSpace _ _ _
      (fun u ↦ by rw [length_flatMap_wvec2_list]; have := hmatchedV_len u; omega)
      (fun u ↦ by
        have hlen_em : (emitMatch u ((matchedV u).flatMap WVec.toList)).length ≤
            (matchedV u).length := by
          dsimp only [emitMatch]; rw [decodeStream_wvec (by decide)]
          exact List.length_filterMap_le ..
        have := hmatchedV_len u; omega)
      (fun v ↦ by rw [hrecvMatch_eq v]; have := hrecvMatch_len v; omega)
  have hr3_res := MPCProtocol.withSaved_run_and_space h1
    (by dsimp only [S, recoverSubPermSpace] at hS_w; omega) hr3_inner_sp hsB_len
  let st3 : Fin m → List (Fin (2 ^ w)) := fun v ↦
    packPair w ((recvMatch v).flatMap WVec.toList) (sB_w v)
  have hr3_run : r3.run st2 3 = st3 := funext fun v ↦ by
    have h := hr3_res.1 v
    rw [routeWVecMap_run, hrecvMatch_eq v] at h; exact h
  have hr3_sp : r3.RespectsSpace st2 3 S :=
    MPCProtocol.respectsSpace_mono hr3_res.2 (by dsimp only [S, recoverSubPermSpace]; omega)
  -- Step 4 (`r4`: look up original column index `colEmb c'` in `sortedB`).
  let pairsV : Fin m → List (WVec w 2) := fun v ↦
    (List.finRange n₂).filterMap fun r' : Fin n₂ ↦
      if hcond : n₂ - kA ≤ r'.val ∧ (permBoxdot σA σB r').val < kB then
        if (permBoxdot σA σB r').val / (2 * b) = v.val then
          let i : Fin kA := ⟨r'.val - (n₂ - kA), by omega⟩
          let j : Fin kB := ⟨(permBoxdot σA σB r').val, hcond.2⟩
          some (wvec2 (encodeNatWord w (nzA[i.val]).1.val) (encodeNatWord w (nzB[j.val]).1.val))
        else none
      else none
  have hpairsV_len : ∀ v : Fin m, (pairsV v).length ≤ 2 * b := fun v ↦ by
    have hlen : (pairsV v).length = (recvMatch v).length := by
      dsimp only [pairsV, recvMatch]
      generalize List.finRange n₂ = l
      induction l with
      | nil => rfl
      | cons r' t ih =>
        by_cases hc : n₂ - kA ≤ r'.val ∧ (permBoxdot σA σB r').val < kB
        · by_cases hd : (permBoxdot σA σB r').val / (2 * b) = v.val
          · simp only [List.filterMap_cons, hc, and_self, hd, ↓reduceDIte, ↓reduceIte,
              List.length_cons, ih]
          · simp only [List.filterMap_cons, hc, and_self, hd, ↓reduceDIte, ↓reduceIte, ih]
        · simp only [List.filterMap_cons, hc, ↓reduceDIte, ih]
    rw [hlen]; exact hrecvMatch_len v
  have hr4_run : r4.run st3 1 = fun v ↦ (pairsV v).flatMap WVec.toList := funext fun v ↦ by
    rw [MPCProtocol.run_localStep]
    have hlen_m : ((recvMatch v).flatMap WVec.toList).length < 2 ^ w := by
      rw [length_flatMap_wvec2_list]; have := hrecvMatch_len v
      dsimp only [S, recoverSubPermSpace] at hS_w; omega
    dsimp only [st3, sB_w]
    rw [unpackPair_packPair hlen_m, decodeStream_wvec (by decide), decodeStream_wvec (by decide)]
    congr 1
    dsimp only [recvMatch, pairsV]
    generalize List.finRange n₂ = l
    induction l with
    | nil => rfl
    | cons r' t ih =>
      by_cases hc : n₂ - kA ≤ r'.val ∧ (permBoxdot σA σB r').val < kB
      · by_cases hd : (permBoxdot σA σB r').val / (2 * b) = v.val
        · simp only [List.filterMap_cons, hc, and_self, ↓reduceDIte, hd, ↓reduceIte, List.map_cons,
            wvec2_getD_0, wvec2_getD_1,
            encodeNatWord_val (lt_trans (permBoxdot σA σB r').isLt hn₂_w)]
          have hoff_lt :
              (permBoxdot σA σB r').val % (2 * b) < (distArray (2 * b) sortedB v).length := by
            rw [distArray_length_min h2b_pos]
            have hmod : (permBoxdot σA σB r').val % (2 * b) < 2 * b := Nat.mod_lt _ h2b_pos
            have hmul : v.val * (2 * b) + (permBoxdot σA σB r').val % (2 * b) =
                (permBoxdot σA σB r').val := by
              rw [← hd, mul_comm]; exact Nat.div_add_mod ..
            omega
          have hget : (distArray (2 * b) sortedB v).getD ((permBoxdot σA σB r').val % (2 * b))
              (WVec.zero w 2) = sortedB ⟨(permBoxdot σA σB r').val, hc.2⟩ := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hoff_lt, Option.getD_some]
            simp only [distArray_eq_drop_take h2b_pos, List.getElem_take, List.getElem_drop,
              List.getElem_ofFn]
            have hmul : v.val * (2 * b) + (permBoxdot σA σB r').val % (2 * b) =
                (permBoxdot σA σB r').val := by
              rw [← hd, mul_comm]; exact Nat.div_add_mod ..
            congr 1; exact Fin.ext hmul
          rw [hget]; simp only [sortedB, wvec2_getD_0]
          exact congrArg _ ih
        · simp only [List.filterMap_cons, hc, and_self, ↓reduceDIte, hd, ↓reduceIte]; exact ih
      · simp only [List.filterMap_cons, hc, ↓reduceDIte]; exact ih
  have hr4_sp : r4.RespectsSpace st3 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun v ↦ by
        dsimp only [st3, S, recoverSubPermSpace]; rw [packPair_length, length_flatMap_wvec2_list]
        have := hrecvMatch_len v; have := hsB_len v; omega)
      (fun v ↦ by
        have h' := congrFun hr4_run v; rw [MPCProtocol.run_localStep] at h'; rw [h']
        rw [length_flatMap_wvec2_list]; have := hpairsV_len v
        dsimp only [S, recoverSubPermSpace]; omega)
  -- Show `(List.finRange m).flatMap pairsV` is a permutation of `subPermNonzeros (boxdot P_A P_B)`.
  let targetVecs : List (WVec w 2) :=
    (subPermNonzeros (boxdot P_A P_B)).map fun p ↦
      wvec2 (encodeNatWord w p.1.val) (encodeNatWord w p.2.val)
  have hpairs_perm : ((List.finRange m).flatMap pairsV).Perm targetVecs := by
    have hEmbL : ∀ i : Fin kA, compactLeftEmb P_A i = (nzA[i.val]).1 := fun i ↦
      P_A.inj (((compactLeft_spec P_A).2.1 i _).mpr ((compactLeft_spec P_A).2.2 i))
        (((subPermNonzeros_spec P_A).1 _).mp (List.getElem_mem i.isLt))
    have hEmbR : ∀ j : Fin kB, compactRightEmb P_B j = (nzB[j.val]).1 := fun j ↦
      Option.some.inj ((((compactRight_spec P_B).2.1 _ j).mpr
        ((compactRight_spec P_B).2.2 j)).symm.trans
        (((subPermNonzerosCol_spec P_B).1 _).mp (List.getElem_mem j.isLt)))
    let fPair : Fin n₂ → Option (Fin m × WVec w 2) := fun r' ↦
      if hcond : n₂ - kA ≤ r'.val ∧ (permBoxdot σA σB r').val < kB then
        let i : Fin kA := ⟨r'.val - (n₂ - kA), by have := r'.isLt; omega⟩
        let j : Fin kB := ⟨(permBoxdot σA σB r').val, hcond.2⟩
        some (⟨(permBoxdot σA σB r').val / (2 * b), hdiv_2b j⟩,
          wvec2 (encodeNatWord w (nzA[i.val]'i.isLt).1.val)
            (encodeNatWord w (nzB[j.val]'j.isLt).1.val))
      else none
    let allPairs : List (WVec w 2) :=
      (List.finRange n₂).filterMap fun r' : Fin n₂ ↦ (fPair r').map Prod.snd
    have hpairsV_eq : ∀ v : Fin m, pairsV v =
        (List.finRange n₂).filterMap fun r' ↦
          (fPair r').bind fun p ↦ if p.1 = v then some p.2 else none := fun v ↦ by
      refine List.filterMap_congr fun r' _ ↦ ?_
      dsimp only [fPair]
      by_cases hc : n₂ - kA ≤ r'.val ∧ (permBoxdot σA σB r').val < kB
      · by_cases hd : (permBoxdot σA σB r').val / (2 * b) = v.val
        · simp only [hc, and_self, ↓reduceDIte, Option.bind_some, Fin.ext_iff, hd, ↓reduceIte]
        · simp only [hc, and_self, ↓reduceDIte, Option.bind_some, Fin.ext_iff, hd, ↓reduceIte]
      · simp only [hc, ↓reduceDIte, Option.bind_none]
    have hflat_perm : ((List.finRange m).flatMap pairsV).Perm allPairs := by
      change ((List.finRange m).flatMap fun v ↦ pairsV v).Perm allPairs
      simp_rw [hpairsV_eq]
      exact perm_flatMap_bucket_filterMap (List.finRange n₂) fPair
    refine hflat_perm.trans ?_
    have hall_nd : allPairs.Nodup := by
      refine List.Nodup.filterMap (fun r₁ r₂ x hr₁ hr₂ ↦ ?_) (List.nodup_finRange n₂)
      dsimp only [fPair] at hr₁ hr₂
      by_cases hc1 : n₂ - kA ≤ r₁.val ∧ (permBoxdot σA σB r₁).val < kB
      · by_cases hc2 : n₂ - kA ≤ r₂.val ∧ (permBoxdot σA σB r₂).val < kB
        · simp only [hc1, and_self, ↓reduceDIte, Option.map_some, Option.mem_def,
            Option.some.injEq] at hr₁
          simp only [hc2, and_self, ↓reduceDIte, Option.map_some, Option.mem_def,
            Option.some.injEq] at hr₂
          have heq := hr₁.trans hr₂.symm
          have h0 := congrArg (fun v : WVec w 2 ↦ (v.toList.getD 0 z).val) heq
          rw [wvec2_getD_0, wvec2_getD_0,
            encodeNatWord_val (lt_trans (nzA[r₁.val - (n₂ - kA)]'(by
              have := r₁.isLt; have := Nat.sub_add_cancel hkA_le; omega)).1.isLt hn₁_w),
            encodeNatWord_val
              (lt_trans (nzA[r₂.val - (n₂ - kA)]'(by
                have := r₂.isLt; have := Nat.sub_add_cancel hkA_le; omega)).1.isLt hn₁_w)] at h0
          have hEmb : compactLeftEmb P_A ⟨r₁.val - (n₂ - kA), by
              change r₁.val - (n₂ - kA) < nzA.length
              have := r₁.isLt; have := Nat.sub_add_cancel hkA_le; omega⟩ =
              compactLeftEmb P_A ⟨r₂.val - (n₂ - kA), by
                change r₂.val - (n₂ - kA) < nzA.length
                have := r₂.isLt; have := Nat.sub_add_cancel hkA_le; omega⟩ := by
            rw [hEmbL, hEmbL]; exact Fin.ext h0
          have hiEq := congrArg Fin.val ((compactLeftEmb P_A).injective hEmb)
          dsimp only [Fin.val_mk] at hiEq
          exact Fin.ext (by omega)
        · simp only [hc2, ↓reduceDIte, Option.map_none, Option.mem_def, reduceCtorEq] at hr₂
      · simp only [hc1, ↓reduceDIte, Option.map_none, Option.mem_def, reduceCtorEq] at hr₁
    have htar_nd : targetVecs.Nodup := by
      dsimp only [targetVecs]
      rw [List.nodup_map_iff_inj_on (subPermNonzeros_spec (boxdot P_A P_B)).2.2.1]
      intro p _ q _ hEq
      have h0 := congrArg (fun x : WVec w 2 ↦ (x.toList.getD 0 z).val) hEq
      have h1' := congrArg (fun x : WVec w 2 ↦ (x.toList.getD 1 z).val) hEq
      rw [wvec2_getD_0, wvec2_getD_0, encodeNatWord_val (lt_trans p.1.isLt hn₁_w),
        encodeNatWord_val (lt_trans q.1.isLt hn₁_w)] at h0
      rw [wvec2_getD_1, wvec2_getD_1, encodeNatWord_val (lt_trans p.2.isLt hn₃_w),
        encodeNatWord_val (lt_trans q.2.isLt hn₃_w)] at h1'
      exact Prod.ext (Fin.ext h0) (Fin.ext h1')
    refine (List.perm_ext_iff_of_nodup hall_nd htar_nd).mpr fun x ↦ ?_
    dsimp only [allPairs, targetVecs, fPair]
    rw [List.mem_filterMap, List.mem_map]
    constructor
    · rintro ⟨r', _, hr'⟩
      by_cases hc : n₂ - kA ≤ r'.val ∧ (permBoxdot σA σB r').val < kB
      · simp only [hc, and_self, ↓reduceDIte, Option.map_some, Option.some.injEq] at hr'
        let i : Fin kA := ⟨r'.val - (n₂ - kA), by omega⟩
        let j : Fin kB := ⟨(permBoxdot σA σB r').val, hc.2⟩
        have hperm_eq : permBoxdot σA σB ⟨i.val + (n₂ - kA), by omega⟩ =
            ⟨j.val, by omega⟩ := by
          have hr_eq : (⟨i.val + (n₂ - kA), by omega⟩ : Fin n₂) = r' :=
            Fin.ext (by dsimp only [i]; omega)
          rw [hr_eq]
        have hbd' : boxdot A' B' i = some j := (hbd_ext i j).mp hperm_eq
        have hbd_orig : boxdot P_A P_B (compactLeftEmb P_A i) = some (compactRightEmb P_B j) :=
          (hbd_comp (compactLeftEmb P_A i) (compactRightEmb P_B j)).mpr ⟨i, j, rfl, rfl, hbd'⟩
        refine ⟨(compactLeftEmb P_A i, compactRightEmb P_B j),
          (subPermNonzeros_spec (boxdot P_A P_B)).1 _ |>.mpr hbd_orig, ?_⟩
        rw [hEmbL i, hEmbR j]; exact hr'
      · simp only [hc, ↓reduceDIte, Option.map_none, reduceCtorEq] at hr'
    · rintro ⟨⟨r, c⟩, hmem, rfl⟩
      have hbd_rc : boxdot P_A P_B r = some c :=
        (subPermNonzeros_spec (boxdot P_A P_B)).1 _ |>.mp hmem
      rcases (hbd_comp r c).mp hbd_rc with ⟨i, j, hrEq, hcEq, hbd'⟩
      have hi_lt : i.val + (n₂ - kA) < n₂ := by
        have hi' : i.val < kA := i.isLt
        have := Nat.sub_add_cancel hkA_le; omega
      have hj_lt : j.val < n₂ := lt_of_lt_of_le j.isLt hkB_le
      have hperm_eq : permBoxdot σA σB ⟨i.val + (n₂ - kA), hi_lt⟩ = ⟨j.val, hj_lt⟩ :=
        (hbd_ext i j).mpr hbd'
      let r' : Fin n₂ := ⟨i.val + (n₂ - kA), hi_lt⟩
      refine ⟨r', List.mem_finRange r', ?_⟩
      have hc' : n₂ - kA ≤ r'.val ∧ (permBoxdot σA σB r').val < kB := by
        refine ⟨by dsimp only [r']; omega, ?_⟩
        rw [hperm_eq]; exact j.isLt
      simp only [hc', and_self, ↓reduceDIte, Option.map_some, Option.some.injEq]
      have hi_eq : r'.val - (n₂ - kA) = i.val := by dsimp only [r']; omega
      have hj_eq : (permBoxdot σA σB r').val = j.val := by rw [hperm_eq]
      rw [← hrEq, ← hcEq, hEmbL i, hEmbR j]
      simp only [hi_eq, hj_eq]
  -- Step 5 (`r5`: `fwSortWVec 2 (2 * b) w`) and Step 6 (`r6`: `route2bToBPartialProto 2 m b w`).
  have hr5 := fwSortWVec_correct_and_space (k := 2) (b_sort := 2 * b) (w := w)
    (by decide) h2b_pos h2b_even h1 h2b_w cs hcs pairsV hpairsV_len
  have hsorted_eq : ((List.finRange m).flatMap pairsV).mergeSort (fun x y ↦ decide (x ≤ y)) =
      targetVecs :=
    mergeSort_perm_eq_of_pairwise_le hpairs_perm
      (subPermNonzeros_wvec2_pairwise_le hn₁_w (boxdot P_A P_B))
  let nzC := subPermNonzeros (boxdot P_A P_B)
  let targetFn : Fin nzC.length → WVec w 2 := fun i ↦
    wvec2 (encodeNatWord w (nzC[i.val]).1.val) (encodeNatWord w (nzC[i.val]).2.val)
  have hst5_eq : ∀ u : Fin m,
      r5.run (fun v ↦ (pairsV v).flatMap WVec.toList) (colSortRounds cs.length + 4) u =
        (distArray (2 * b) targetFn u).flatMap WVec.toList := fun u ↦ by
    rw [hr5.1 u]
    congr 1
    have hlen_eq :
        (((List.finRange m).flatMap pairsV).mergeSort (fun x y ↦ decide (x ≤ y))).length =
          nzC.length := by rw [hsorted_eq]; dsimp only [targetVecs, nzC]; rw [List.length_map]
    rw [distArray_eq_drop_take h2b_pos, distArray_eq_drop_take h2b_pos]
    congr 2
    refine List.ext_getElem (by simp only [List.length_ofFn]; exact hlen_eq) fun i h1' h2' ↦ ?_
    simp only [List.getElem_ofFn]
    have hget : (((List.finRange m).flatMap pairsV).mergeSort (fun x y ↦ decide (x ≤ y)))[i]'(by
        simpa using h1') = targetVecs[i]'(by dsimp only [targetVecs, nzC]; simpa using h2') := by
      congr 1
    rw [hget]; dsimp only [targetVecs, targetFn, nzC]; rw [List.getElem_map]
  have hlenC : nzC.length ≤ m * b :=
    le_trans (le_trans (subPermNonzeros_spec (boxdot P_A P_B)).2.2.2 (min_le_left ..)) hn₁
  have hr6 := route2bToBPartial_correct_and_space (k := 2) (m := m) (b := b) (w := w)
    (by decide) hb (by dsimp only [S, recoverSubPermSpace] at hS_w; omega) hlenC targetFn
  have hR : recoverSubPermRounds cs.length =
      1 + (3 + (1 + (3 + (1 + ((colSortRounds cs.length + 4) + 2))))) := by
    dsimp only [recoverSubPermRounds]; omega
  refine ⟨fun u ↦ ?_, ?_⟩
  · rw [hR]; unfold recoverSubPermBoxdotProto
    change (r0.seq 1 (r1.seq 3 (r2.seq 1 (r3.seq 3 (r4.seq 1
      (r5.seq (colSortRounds cs.length + 4) r6)))))).run init _ u = _
    rw [MPCProtocol.run_seq, hr0_run, MPCProtocol.run_seq, hr1_run, MPCProtocol.run_seq,
      hr2_run, MPCProtocol.run_seq, hr3_run, MPCProtocol.run_seq, hr4_run, MPCProtocol.run_seq,
      funext hst5_eq, hr6.1 u, subPermDistWords_eq_flatMap]
  · rw [hR]; unfold recoverSubPermBoxdotProto
    change (r0.seq 1 (r1.seq 3 (r2.seq 1 (r3.seq 3 (r4.seq 1
      (r5.seq (colSortRounds cs.length + 4) r6)))))).RespectsSpace init _ S
    refine MPCProtocol.respectsSpace_seq hr0_sp ?_; rw [hr0_run]
    refine MPCProtocol.respectsSpace_seq hr1_sp ?_; rw [hr1_run]
    refine MPCProtocol.respectsSpace_seq hr2_sp ?_; rw [hr2_run]
    refine MPCProtocol.respectsSpace_seq hr3_sp ?_; rw [hr3_run]
    refine MPCProtocol.respectsSpace_seq hr4_sp ?_; rw [hr4_run]
    refine MPCProtocol.respectsSpace_seq
      (MPCProtocol.respectsSpace_mono hr5.2 (by dsimp only [S, recoverSubPermSpace]; omega)) ?_
    rw [funext hst5_eq]
    exact MPCProtocol.respectsSpace_mono hr6.2 (by dsimp only [S, recoverSubPermSpace]; omega)

end RecoverSubPermBoxdot

end Papers.arxiv_2404_13486
