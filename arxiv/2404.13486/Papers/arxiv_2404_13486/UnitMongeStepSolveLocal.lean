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

public import Papers.arxiv_2404_13486.UnitMongeStepDeliver

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3.3 Local Subgrid Reconstruction, Solving, and Permutation Merge

This module implements the final phase of Section 3.3 (`main.tex:636-638`) of Jaehyun Koo, *An
Optimal MPC Algorithm for Subunit-Monge Matrix Multiplication, with Applications to LIS*
(`arXiv:2404.13486`):
- `buildSubgridInstance`: locally reconstructs `SubgridInstance h n` for an assigned subgrid
  `(I, J)` from the delivered 7-word boundary stream (`bnds`) and 5-word row/column point streams
  (`rowPts`, `colPts`).
- `solveAssignedSubgrids`: enumerates all active subgrids `(I, J)` assigned to a machine (via
  `k = 0` boundary entries), runs the executable local DP `solveSubgrid` on each, and deduplicates
  the resulting interesting points `(r, c)`.
- `unitMongeSolveAndMergeProto`: 5-round deterministic MPC protocol that solves all assigned
  subgrids locally, routes each interesting point `(r, c)` to row owner `r / b`, and merges the
  interesting points into the recursive union permutation `uP` to recover `permBoxdot σA σB`.

## Main definitions

- `buildSubgridInstance`, `solveAssignedSubgrids`
- `solveMergeRounds`, `solveMergeSpace`, `unitMongeSolveAndMergeProto`

## Main results

- `buildSubgridInstance_correct`
- `solveAssignedSubgrids_spec`
- `unitMongeSolveAndMerge_correct_and_space`
-/

public section

namespace Papers.arxiv_2404_13486

section LocalSubgridReconstruction

/-- Reconstruct a `SubgridInstance h n` for subgrid `(I, J)` from the delivered boundary records
`(I, J, k, topCut, topDelta, rightCut, rightDelta)` and point records
`(I, J, color, coord, partner)`. -/
def buildSubgridInstance (h n G w : ℕ) (hH : 0 < h)
    (bnds : List (WVec w 7)) (rowPts colPts : List (WVec w 5)) (I J : ℕ) :
    SubgridInstance h n :=
  let z := encodeNatWord w 0
  let findBnd : Fin h → Option (WVec w 7) := fun k ↦
    bnds.find? fun v ↦
      match v.toList with
      | [wI, wJ, wk, _, _, _, _] => decide (wI.val = I ∧ wJ.val = J ∧ wk.val = k.val)
      | _ => false
  let topCut : Fin h → ℕ := fun k ↦
    match findBnd k with | some v => (v.toList.getD 3 z).val | none => 0
  let rightCut : Fin h → ℕ := fun k ↦
    match findBnd k with | some v => (v.toList.getD 5 z).val | none => 0
  { r₀ := (subgridBound n G I).val
    r₁ := (subgridBound n G (I + 1)).val
    c₀ := (subgridBound n G J).val
    c₁ := (subgridBound n G (J + 1)).val
    topOpt := fun j ↦
      match Fin.find? (fun k : Fin h ↦ decide (j.val < topCut k)) with
      | some k => k
      | none => ⟨h - 1, by omega⟩
    rightOpt := fun r ↦
      match Fin.find? (fun k : Fin h ↦ decide (r.val < rightCut k)) with
      | some k => k
      | none => ⟨h - 1, by omega⟩
    topDelta := fun _ k ↦
      match findBnd k with | some v => decodeBiasInt n (v.toList.getD 4 z) | none => 0
    rightDelta := fun _ k ↦
      match findBnd k with | some v => decodeBiasInt n (v.toList.getD 6 z) | none => 0
    rowInfo := fun r ↦
      match rowPts.find? (fun v ↦
        match v.toList with
        | [wI, wJ, _, wr, _] => decide (wI.val = I ∧ wJ.val = J ∧ wr.val = r.val)
        | _ => false) with
      | some v =>
        match v.toList with
        | [_, _, wCol, _, wPart] =>
          if h1 : wCol.val < h ∧ wPart.val < n then some (⟨wCol.val, h1.1⟩, ⟨wPart.val, h1.2⟩)
          else none
        | _ => none
      | none => none
    colInfo := fun c ↦
      match colPts.find? (fun v ↦
        match v.toList with
        | [wI, wJ, _, wc, _] => decide (wI.val = I ∧ wJ.val = J ∧ wc.val = c.val)
        | _ => false) with
      | some v =>
        match v.toList with
        | [_, _, wCol, _, wPart] =>
          if h1 : wCol.val < h ∧ wPart.val < n then some (⟨wCol.val, h1.1⟩, ⟨wPart.val, h1.2⟩)
          else none
        | _ => none
      | none => none }

/-- Helper running `solveSubgridAux` on a reconstructed `SubgridInstance`. -/
def solveReconstructedSubgrid (h n G w : ℕ) (hH : 0 < h)
    (bnds : List (WVec w 7)) (rowPts colPts : List (WVec w 5)) (I J : ℕ) : List (Fin n × Fin n) :=
  let inst := buildSubgridInstance h n G w hH bnds rowPts colPts I J
  solveSubgridAux inst inst.topOpt inst.topDelta (inst.r₁ - inst.r₀) inst.r₀
    (by
      have h1 : inst.r₁ ≤ n := by
        simp only [inst, buildSubgridInstance, subgridBound_val]; exact min_le_right _ _
      have h2 : inst.r₀ ≤ inst.r₁ := by
        simp only [inst, buildSubgridInstance, subgridBound_val]
        exact min_le_min_right _ (Nat.mul_le_mul_right G (Nat.le_succ I))
      omega)
    (by simp only [inst, buildSubgridInstance, subgridBound_val]; exact min_le_right _ _)

/-- Solve all active subgrids assigned to a machine by enumerating `(I, J)` from `k = 0` boundary
records, running `solveSubgridAux`, and deduplicating the emitted interesting points `(r, c)`. -/
def solveAssignedSubgrids (h n G w : ℕ) (hH : 0 < h)
    (bnds : List (WVec w 7)) (rowPts colPts : List (WVec w 5)) : List (Fin n × Fin n) :=
  let subgrids : List (ℕ × ℕ) :=
    bnds.filterMap fun v ↦
      match v.toList with
      | [wI, wJ, wk, _, _, _, _] => if wk.val = 0 then some (wI.val, wJ.val) else none
      | _ => none
  (subgrids.flatMap fun p ↦ solveReconstructedSubgrid h n G w hH bnds rowPts colPts p.1 p.2).dedup

/-- Correctness of `buildSubgridInstance` + `solveSubgrid` for a single active subgrid `(I, J)`. -/
theorem buildSubgridInstance_correct {h B_blk G M w : ℕ}
    (hH : 0 < h) (hB : 0 < B_blk)
    (h3n_w : 3 * (h * B_blk) + 2 < 2 ^ w) (hM_w : M < 2 ^ w) (hh_w : h < 2 ^ w)
    (σA σB : Equiv.Perm (Fin (h * B_blk)))
    (bnds : List (WVec w 7)) (rowPts colPts : List (WVec w 5))
    (I J : Fin M)
    (hbnd_valid : ∀ v ∈ bnds,
      ∃ (I' J' : Fin M) (k : Fin h),
        let cutT := optCutFromCmp h (h * B_blk)
          (cmpRow hB σA σB (subgridBound (h * B_blk) G I'.val)) k
        let delT := if hk : k.val + 1 < h then
          blockDelta hB σA σB k ⟨k.val + 1, hk⟩ (subgridBound (h * B_blk) G I'.val)
            (clampFin (h * B_blk) (cutT - 1)) else 0
        let cutR := optCutFromCmp h (h * B_blk)
          (cmpCol hB σA σB (subgridBound (h * B_blk) G (J'.val + 1))) k
        let delR := if hk : k.val + 1 < h then
          blockDelta hB σA σB k ⟨k.val + 1, hk⟩ (clampFin (h * B_blk) (cutR - 1))
            (subgridBound (h * B_blk) G (J'.val + 1)) else 0
        v = wvec7 (encodeNatWord w I'.val) (encodeNatWord w J'.val) (encodeNatWord w k.val)
          (encodeNatWord w cutT) (encodeBiasInt w (h * B_blk) delT)
          (encodeNatWord w cutR) (encodeBiasInt w (h * B_blk) delR))
    (hbnd_has : ∀ k : Fin h,
      let cutT := optCutFromCmp h (h * B_blk)
        (cmpRow hB σA σB (subgridBound (h * B_blk) G I.val)) k
      let delT := if hk : k.val + 1 < h then
        blockDelta hB σA σB k ⟨k.val + 1, hk⟩ (subgridBound (h * B_blk) G I.val)
          (clampFin (h * B_blk) (cutT - 1)) else 0
      let cutR := optCutFromCmp h (h * B_blk)
        (cmpCol hB σA σB (subgridBound (h * B_blk) G (J.val + 1))) k
      let delR := if hk : k.val + 1 < h then
        blockDelta hB σA σB k ⟨k.val + 1, hk⟩ (clampFin (h * B_blk) (cutR - 1))
          (subgridBound (h * B_blk) G (J.val + 1)) else 0
      wvec7 (encodeNatWord w I.val) (encodeNatWord w J.val) (encodeNatWord w k.val)
        (encodeNatWord w cutT) (encodeBiasInt w (h * B_blk) delT)
        (encodeNatWord w cutR) (encodeBiasInt w (h * B_blk) delR) ∈ bnds)
    (hrow_valid : ∀ v ∈ rowPts,
      ∃ (I' J' : Fin M) (r : Fin (h * B_blk)),
        v = wvec5 (encodeNatWord w I'.val) (encodeNatWord w J'.val)
          (encodeNatWord w (rowColor σA r).val) (encodeNatWord w r.val)
          (encodeNatWord w (unionPerm hB σA σB r).val))
    (hcol_valid : ∀ v ∈ colPts,
      ∃ (I' J' : Fin M) (c : Fin (h * B_blk)),
        v = wvec5 (encodeNatWord w I'.val) (encodeNatWord w J'.val)
          (encodeNatWord w (colColor σB c).val) (encodeNatWord w c.val)
          (encodeNatWord w ((unionPerm hB σA σB).symm c).val))
    (hrow_has : ∀ r : Fin (h * B_blk), PointAddedToSubgrid hH hB σA σB G r I.val J.val →
      (∃ q : Fin h, q.val + 1 < h ∧
        ((rowColor σA r).val = q.val ∨ (rowColor σA r).val = q.val + 1) ∧
        RowPiercedInSubgrid hH hB σA σB G q I.val J.val r) →
      wvec5 (encodeNatWord w I.val) (encodeNatWord w J.val)
        (encodeNatWord w (rowColor σA r).val) (encodeNatWord w r.val)
        (encodeNatWord w (unionPerm hB σA σB r).val) ∈ rowPts)
    (hcol_has : ∀ c : Fin (h * B_blk),
      (∃ q : Fin h, q.val + 1 < h ∧
        ((colColor σB c).val = q.val ∨ (colColor σB c).val = q.val + 1) ∧
        ColPiercedInSubgrid hH hB σA σB G q I.val J.val c) →
      wvec5 (encodeNatWord w I.val) (encodeNatWord w J.val)
        (encodeNatWord w (colColor σB c).val) (encodeNatWord w c.val)
        (encodeNatWord w ((unionPerm hB σA σB).symm c).val) ∈ colPts) :
    ∀ p : Fin (h * B_blk) × Fin (h * B_blk),
      p ∈ solveReconstructedSubgrid h (h * B_blk) G w hH bnds rowPts colPts I.val J.val ↔
      InSubgrid G I.val J.val p.1 p.2 ∧ IsInteresting hH hB σA σB p.1 p.2 := by
  let inst := buildSubgridInstance h (h * B_blk) G w hH bnds rowPts colPts I.val J.val
  let n := h * B_blk
  let cutT : Fin h → ℕ := fun k ↦
    optCutFromCmp h n (cmpRow hB σA σB (subgridBound n G I.val)) k
  let delT : Fin h → ℤ := fun k ↦
    if hk : k.val + 1 < h then
      blockDelta hB σA σB k ⟨k.val + 1, hk⟩ (subgridBound n G I.val) (clampFin n (cutT k - 1))
    else 0
  let cutR : Fin h → ℕ := fun k ↦
    optCutFromCmp h n (cmpCol hB σA σB (subgridBound n G (J.val + 1))) k
  let delR : Fin h → ℤ := fun k ↦
    if hk : k.val + 1 < h then
      blockDelta hB σA σB k ⟨k.val + 1, hk⟩ (clampFin n (cutR k - 1))
        (subgridBound n G (J.val + 1))
    else 0
  have hcutT_w : ∀ k, cutT k < 2 ^ w := fun k ↦
    lt_of_le_of_lt (optCutFromCmp_le h n _ k) (by omega)
  have hcutR_w : ∀ k, cutR k < 2 ^ w := fun k ↦
    lt_of_le_of_lt (optCutFromCmp_le h n _ k) (by omega)
  have hdelT_bnd : ∀ k, -(n : ℤ) ≤ delT k ∧ delT k ≤ n := fun k ↦ by
    dsimp only [delT]; split_ifs
    · exact blockDelta_bounds hB σA σB _ _ _ _
    · omega
  have hdelR_bnd : ∀ k, -(n : ℤ) ≤ delR k ∧ delR k ≤ n := fun k ↦ by
    dsimp only [delR]; split_ifs
    · exact blockDelta_bounds hB σA σB _ _ _ _
    · omega
  have hfindBnd : ∀ k : Fin h,
      bnds.find? (fun v ↦
        match v.toList with
        | [wI, wJ, wk, _, _, _, _] => decide (wI.val = I.val ∧ wJ.val = J.val ∧ wk.val = k.val)
        | _ => false) =
      some (wvec7 (encodeNatWord w I.val) (encodeNatWord w J.val) (encodeNatWord w k.val)
        (encodeNatWord w (cutT k)) (encodeBiasInt w n (delT k))
        (encodeNatWord w (cutR k)) (encodeBiasInt w n (delR k))) := fun k ↦ by
    have hpred : (fun v : WVec w 7 ↦
        match v.toList with
        | [wI, wJ, wk, _, _, _, _] => decide (wI.val = I.val ∧ wJ.val = J.val ∧ wk.val = k.val)
        | _ => false)
        (wvec7 (encodeNatWord w I.val) (encodeNatWord w J.val) (encodeNatWord w k.val)
          (encodeNatWord w (cutT k)) (encodeBiasInt w n (delT k))
          (encodeNatWord w (cutR k)) (encodeBiasInt w n (delR k))) = true := by
      dsimp only []; rw [wvec7_toList]; dsimp only []
      rw [encodeNatWord_val (lt_trans I.isLt hM_w), encodeNatWord_val (lt_trans J.isLt hM_w),
        encodeNatWord_val (lt_trans k.isLt hh_w)]
      simp
    cases hf : bnds.find? (fun v ↦
        match v.toList with
        | [wI, wJ, wk, _, _, _, _] => decide (wI.val = I.val ∧ wJ.val = J.val ∧ wk.val = k.val)
        | _ => false) with
    | none =>
      have hfalse := List.find?_eq_none.mp hf _ (hbnd_has k)
      dsimp only [cutT, delT, cutR, delR] at hpred
      rw [hpred] at hfalse; exact False.elim (hfalse rfl)
    | some v =>
      have hv_mem := List.mem_of_find?_eq_some hf
      have hv_p := List.find?_some hf
      rcases hbnd_valid v hv_mem with ⟨I', J', k', rfl⟩
      rw [wvec7_toList] at hv_p; dsimp only [] at hv_p
      rw [encodeNatWord_val (lt_trans I'.isLt hM_w), encodeNatWord_val (lt_trans J'.isLt hM_w),
        encodeNatWord_val (lt_trans k'.isLt hh_w)] at hv_p
      simp only [decide_eq_true_eq] at hv_p
      have hI' : I' = I := Fin.ext hv_p.1
      have hJ' : J' = J := Fin.ext hv_p.2.1
      have hk' : k' = k := Fin.ext hv_p.2.2
      subst hI' hJ' hk'; rfl
  have htopCut_eq : ∀ k : Fin h,
      (match bnds.find? (fun v ↦
        match v.toList with
        | [wI, wJ, wk, _, _, _, _] => decide (wI.val = I.val ∧ wJ.val = J.val ∧ wk.val = k.val)
        | _ => false) with | some v => (v.toList.getD 3 (encodeNatWord w 0)).val | none => 0) =
      cutT k := fun k ↦ by
    rw [hfindBnd k]; dsimp only []; rw [wvec7_toList]
    exact encodeNatWord_val (hcutT_w k)
  have hrightCut_eq : ∀ k : Fin h,
      (match bnds.find? (fun v ↦
        match v.toList with
        | [wI, wJ, wk, _, _, _, _] => decide (wI.val = I.val ∧ wJ.val = J.val ∧ wk.val = k.val)
        | _ => false) with | some v => (v.toList.getD 5 (encodeNatWord w 0)).val | none => 0) =
      cutR k := fun k ↦ by
    rw [hfindBnd k]; dsimp only []; rw [wvec7_toList]
    exact encodeNatWord_val (hcutR_w k)
  have htopDelta_eq : ∀ (j : Fin (n + 1)) (k : Fin h), inst.topDelta j k = delT k := fun _ k ↦ by
    dsimp only [inst, buildSubgridInstance]; rw [hfindBnd k]; dsimp only []; rw [wvec7_toList]
    have hbnd := hdelT_bnd k
    exact decodeBiasInt_encodeBiasInt (by omega) (by omega)
  have hrightDelta_eq : ∀ (r : Fin (n + 1)) (k : Fin h), inst.rightDelta r k = delR k :=
    fun _ k ↦ by
      dsimp only [inst, buildSubgridInstance]; rw [hfindBnd k]; dsimp only []; rw [wvec7_toList]
      have hbnd := hdelR_bnd k
      exact decodeBiasInt_encodeBiasInt (by omega) (by omega)
  have hTopOpt : ∀ j : Fin (n + 1), inst.c₀ ≤ j.val → j.val ≤ inst.c₁ →
      inst.topOpt j = blockOpt hH hB σA σB (subgridBound n G I.val) j := fun j _ _ ↦ by
    dsimp only [inst, buildSubgridInstance]
    have heq : (fun k : Fin h ↦ decide (j.val <
        match bnds.find? (fun v ↦
          match v.toList with
          | [wI, wJ, wk, _, _, _, _] => decide (wI.val = I.val ∧ wJ.val = J.val ∧ wk.val = k.val)
          | _ => false) with | some v => (v.toList.getD 3 (encodeNatWord w 0)).val | none => 0)) =
        fun k : Fin h ↦ decide (j.val < cutT k) :=
      funext fun k ↦ by rw [htopCut_eq k]
    rw [heq]
    set o := blockOpt hH hB σA σB (subgridBound n G I.val) j
    have hex : (Fin.find? fun k : Fin h ↦ decide (j.val < cutT k)).isSome :=
      Fin.isSome_find?_iff.mpr
        ⟨o, decide_eq_true ((lt_optCutFromCmp_row_iff hH hB σA σB _ o j).mpr le_rfl)⟩
    cases hf : Fin.find? (fun k : Fin h ↦ decide (j.val < cutT k)) with
    | none => rw [hf] at hex; simp at hex
    | some k =>
      have hmem := (Fin.mem_find?_iff).mp hf
      have hle : o ≤ k := (lt_optCutFromCmp_row_iff hH hB σA σB _ k j).mp (of_decide_eq_true hmem.1)
      apply le_antisymm _ hle
      by_contra hlt; push Not at hlt
      have hnot := hmem.2 o hlt
      simp only [decide_eq_true_eq] at hnot
      exact hnot ((lt_optCutFromCmp_row_iff hH hB σA σB _ o j).mpr le_rfl)
  have hRightOpt : ∀ r : Fin (n + 1), inst.r₀ ≤ r.val → r.val ≤ inst.r₁ →
      inst.rightOpt r = blockOpt hH hB σA σB r (subgridBound n G (J.val + 1)) := fun r _ _ ↦ by
    dsimp only [inst, buildSubgridInstance]
    have heq : (fun k : Fin h ↦ decide (r.val <
        match bnds.find? (fun v ↦
          match v.toList with
          | [wI, wJ, wk, _, _, _, _] => decide (wI.val = I.val ∧ wJ.val = J.val ∧ wk.val = k.val)
          | _ => false) with | some v => (v.toList.getD 5 (encodeNatWord w 0)).val | none => 0)) =
        fun k : Fin h ↦ decide (r.val < cutR k) :=
      funext fun k ↦ by rw [hrightCut_eq k]
    rw [heq]
    set o := blockOpt hH hB σA σB r (subgridBound n G (J.val + 1))
    have hex : (Fin.find? fun k : Fin h ↦ decide (r.val < cutR k)).isSome :=
      Fin.isSome_find?_iff.mpr
        ⟨o, decide_eq_true ((lt_optCutFromCmp_col_iff hH hB σA σB _ o r).mpr le_rfl)⟩
    cases hf : Fin.find? (fun k : Fin h ↦ decide (r.val < cutR k)) with
    | none => rw [hf] at hex; simp at hex
    | some k =>
      have hmem := (Fin.mem_find?_iff).mp hf
      have hle : o ≤ k := (lt_optCutFromCmp_col_iff hH hB σA σB _ k r).mp (of_decide_eq_true hmem.1)
      apply le_antisymm _ hle
      by_contra hlt; push Not at hlt
      have hnot := hmem.2 o hlt
      simp only [decide_eq_true_eq] at hnot
      exact hnot ((lt_optCutFromCmp_col_iff hH hB σA σB _ o r).mpr le_rfl)
  have hTopDelta : ∀ (j : Fin n) (k k' : Fin h), inst.c₀ ≤ j.val → j.val < inst.c₁ →
      blockOpt hH hB σA σB (subgridBound n G I.val) j.castSucc ≤ k →
      k < blockOpt hH hB σA σB (subgridBound n G I.val) j.succ →
      k'.val = k.val + 1 →
      inst.topDelta j.castSucc k =
        blockDelta hB σA σB k k' (subgridBound n G I.val) j.castSucc := by
    intro j k k' _ _ h1 h2 hkk'
    rw [htopDelta_eq]; dsimp only [delT]
    have hk_lt : k.val + 1 < h := by rw [← hkk']; exact k'.isLt
    simp only [hk_lt, ↓reduceDIte]
    have hjump : j.val + 1 = cutT k :=
      (rowJump_iff_eq_cut hH hB σA σB (subgridBound n G I.val) j k).mp ⟨h1, h2⟩
    have hclamp : clampFin n (cutT k - 1) = j.castSucc := by
      apply Fin.ext; rw [clampFin_val, Fin.val_castSucc]; have := j.isLt; omega
    have hk'eq : (⟨k.val + 1, hk_lt⟩ : Fin h) = k' := Fin.ext hkk'.symm
    rw [hclamp, hk'eq]
  have hRightDelta : ∀ (r : Fin n) (k k' : Fin h), inst.r₀ ≤ r.val → r.val < inst.r₁ →
      blockOpt hH hB σA σB r.castSucc (subgridBound n G (J.val + 1)) ≤ k →
      k < blockOpt hH hB σA σB r.succ (subgridBound n G (J.val + 1)) →
      k'.val = k.val + 1 →
      inst.rightDelta r.castSucc k =
        blockDelta hB σA σB k k' r.castSucc (subgridBound n G (J.val + 1)) := by
    intro r k k' _ _ h1 h2 hkk'
    rw [hrightDelta_eq]; dsimp only [delR]
    have hk_lt : k.val + 1 < h := by rw [← hkk']; exact k'.isLt
    simp only [hk_lt, ↓reduceDIte]
    have hjump : r.val + 1 = cutR k :=
      (colJump_iff_eq_cut hH hB σA σB (subgridBound n G (J.val + 1)) r k).mp ⟨h1, h2⟩
    have hclamp : clampFin n (cutR k - 1) = r.castSucc := by
      apply Fin.ext; rw [clampFin_val, Fin.val_castSucc]; have := r.isLt; omega
    have hk'eq : (⟨k.val + 1, hk_lt⟩ : Fin h) = k' := Fin.ext hkk'.symm
    rw [hclamp, hk'eq]
  have hRowValid : ∀ r : Fin n, ∀ p, inst.rowInfo r = some p →
      p = (rowColor σA r, unionPerm hB σA σB r) := fun r p hp ↦ by
    dsimp only [inst, buildSubgridInstance] at hp
    cases hf : rowPts.find? (fun v ↦
        match v.toList with
        | [wI, wJ, _, wr, _] => decide (wI.val = I.val ∧ wJ.val = J.val ∧ wr.val = r.val)
        | _ => false) with
    | none => rw [hf] at hp; simp at hp
    | some v =>
      rw [hf] at hp
      have hv_mem := List.mem_of_find?_eq_some hf
      have hv_p := List.find?_some hf
      rcases hrow_valid v hv_mem with ⟨I', J', r', rfl⟩
      dsimp only [] at hv_p hp; rw [wvec5_toList] at hv_p hp; dsimp only [] at hv_p hp
      rw [encodeNatWord_val (lt_trans I'.isLt hM_w), encodeNatWord_val (lt_trans J'.isLt hM_w),
        encodeNatWord_val (lt_trans r'.isLt (by omega))] at hv_p
      simp only [decide_eq_true_eq] at hv_p
      have hr' : r' = r := Fin.ext hv_p.2.2; rw [hr'] at hp
      have hcol_w : (encodeNatWord w (rowColor σA r).val).val = (rowColor σA r).val :=
        encodeNatWord_val (lt_trans (rowColor σA r).isLt hh_w)
      have hup_w : (encodeNatWord w (unionPerm hB σA σB r).val).val = (unionPerm hB σA σB r).val :=
        encodeNatWord_val (lt_trans (unionPerm hB σA σB r).isLt (by omega))
      simp only [hcol_w, hup_w, (rowColor σA r).isLt, (unionPerm hB σA σB r).isLt, and_self,
        ↓reduceDIte, Option.some.injEq] at hp
      rw [← hp]
  have hColValid : ∀ c : Fin n, ∀ p, inst.colInfo c = some p →
      p = (colColor σB c, (unionPerm hB σA σB).symm c) := fun c p hp ↦ by
    dsimp only [inst, buildSubgridInstance] at hp
    cases hf : colPts.find? (fun v ↦
        match v.toList with
        | [wI, wJ, _, wc, _] => decide (wI.val = I.val ∧ wJ.val = J.val ∧ wc.val = c.val)
        | _ => false) with
    | none => rw [hf] at hp; simp at hp
    | some v =>
      rw [hf] at hp
      have hv_mem := List.mem_of_find?_eq_some hf
      have hv_p := List.find?_some hf
      rcases hcol_valid v hv_mem with ⟨I', J', c', rfl⟩
      dsimp only [] at hv_p hp; rw [wvec5_toList] at hv_p hp; dsimp only [] at hv_p hp
      rw [encodeNatWord_val (lt_trans I'.isLt hM_w), encodeNatWord_val (lt_trans J'.isLt hM_w),
        encodeNatWord_val (lt_trans c'.isLt (by omega))] at hv_p
      simp only [decide_eq_true_eq] at hv_p
      have hc' : c' = c := Fin.ext hv_p.2.2; rw [hc'] at hp
      have hcol_w : (encodeNatWord w (colColor σB c).val).val = (colColor σB c).val :=
        encodeNatWord_val (lt_trans (colColor σB c).isLt hh_w)
      have hup_w : (encodeNatWord w ((unionPerm hB σA σB).symm c).val).val =
          ((unionPerm hB σA σB).symm c).val :=
        encodeNatWord_val (lt_trans ((unionPerm hB σA σB).symm c).isLt (by omega))
      simp only [hcol_w, hup_w, (colColor σB c).isLt, ((unionPerm hB σA σB).symm c).isLt, and_self,
        ↓reduceDIte, Option.some.injEq] at hp
      rw [← hp]
  -- Apply `solveSubgridAux_correct` directly (notice `hRowPres` and `hColPres` only fire on
  -- pierced rows/cols, which is strictly weaker than `PointAddedToSubgrid`!)
  have hr₀ : inst.r₀ = (subgridBound n G I.val).val := rfl
  have hr₁ : inst.r₁ = (subgridBound n G (I.val + 1)).val := rfl
  have hc₀ : inst.c₀ = (subgridBound n G J.val).val := rfl
  have hc₁ : inst.c₁ = (subgridBound n G (J.val + 1)).val := rfl
  have hr₁_le : inst.r₁ ≤ n := by rw [hr₁, subgridBound_val]; exact min_le_right _ _
  have hr₀₁ : inst.r₀ ≤ inst.r₁ := by
    rw [hr₀, hr₁, subgridBound_val, subgridBound_val]
    exact min_le_min_right _ (Nat.mul_le_mul_right G (Nat.le_succ I.val))
  have hc₀₁ : inst.c₀ ≤ inst.c₁ := by
    rw [hc₀, hc₁, subgridBound_val, subgridBound_val]
    exact min_le_min_right _ (Nat.mul_le_mul_right G (Nat.le_succ J.val))
  have hc₁_le : inst.c₁ ≤ n := by rw [hc₁, subgridBound_val]; exact min_le_right _ _
  have hin_iff : ∀ r c : Fin n,
      InSubgrid G I.val J.val r c ↔
        inst.r₀ ≤ r.val ∧ r.val < inst.r₁ ∧ inst.c₀ ≤ c.val ∧ c.val < inst.c₁ := by
    intro r c; rw [inSubgrid_iff, hr₀, hr₁, hc₀, hc₁, subgridBound_val, subgridBound_val,
      subgridBound_val, subgridBound_val]
    have := r.isLt; have := c.isLt; omega
  have hAux := solveSubgridAux_correct hH hB σA σB inst hc₀₁ hc₁_le hRowValid hColValid
    (fun r h1 h2 ↦ by
      have hcEq : (⟨inst.c₁, Nat.lt_succ_of_le hc₁_le⟩ : Fin (n + 1)) =
          subgridBound n G (J.val + 1) := Fin.ext hc₁
      rw [hcEq]; exact hRightOpt r h1 h2)
    (fun r k k' h1 h2 hk1 hk2 hkk' ↦ by
      have hcEq : (⟨inst.c₁, Nat.lt_succ_of_le hc₁_le⟩ : Fin (n + 1)) =
          subgridBound n G (J.val + 1) := Fin.ext hc₁
      rw [hcEq] at hk1 hk2 ⊢; exact hRightDelta r k k' h1 h2 hk1 hk2 hkk')
    (fun r c k hr1 hr2 hc1 hc2 hk1 hk2 hcol ↦ by
      have hkt : k.val + 1 < h := by
        have hlt : k.val < (blockOpt hH hB σA σB r.succ c.succ).val := hk2
        have h2 := (blockOpt hH hB σA σB r.succ c.succ).isLt; omega
      have hpierced : IsPierced hH hB σA σB k r c :=
        (isPierced_iff hH hB σA σB k r c).mpr ⟨hk1, hk2⟩
      have hin : InSubgrid G I.val J.val r c := (hin_iff r c).mpr ⟨hr1, hr2, hc1, hc2⟩
      have hrp : RowPiercedInSubgrid hH hB σA σB G k I.val J.val r :=
        (rowPiercedInSubgrid_def hH hB σA σB G k I.val J.val r).mpr ⟨c, hin, hpierced⟩
      have hadded : PointAddedToSubgrid hH hB σA σB G r I.val J.val :=
        (pointAddedToSubgrid_iff hH hB σA σB G r I.val J.val).mpr ⟨k, hkt, hcol, Or.inl hrp⟩
      have hmem := hrow_has r hadded ⟨k, hkt, hcol, hrp⟩
      dsimp only [inst, buildSubgridInstance]
      cases hf : rowPts.find? (fun v ↦
          match v.toList with
          | [wI, wJ, _, wr, _] => decide (wI.val = I.val ∧ wJ.val = J.val ∧ wr.val = r.val)
          | _ => false) with
      | none =>
        have hnone := List.find?_eq_none.mp hf _ hmem
        rw [wvec5_toList] at hnone; dsimp only [] at hnone
        rw [encodeNatWord_val (lt_trans I.isLt hM_w), encodeNatWord_val (lt_trans J.isLt hM_w),
          encodeNatWord_val (lt_trans r.isLt (by omega))] at hnone
        simp at hnone
      | some v =>
        have hv_mem := List.mem_of_find?_eq_some hf
        have hv_p := List.find?_some hf
        rcases hrow_valid v hv_mem with ⟨I', J', r', rfl⟩
        simp only [wvec5_toList] at hv_p ⊢
        rw [encodeNatWord_val (lt_trans I'.isLt hM_w), encodeNatWord_val (lt_trans J'.isLt hM_w),
          encodeNatWord_val (lt_trans r'.isLt (by omega))] at hv_p
        simp only [decide_eq_true_eq] at hv_p
        have hr' : r' = r := Fin.ext hv_p.2.2; rw [hr']
        have hcol_w : (encodeNatWord w (rowColor σA r).val).val = (rowColor σA r).val :=
          encodeNatWord_val (lt_trans (rowColor σA r).isLt hh_w)
        have hup_w : (encodeNatWord w (unionPerm hB σA σB r).val).val =
            (unionPerm hB σA σB r).val :=
          encodeNatWord_val (lt_trans (unionPerm hB σA σB r).isLt (by omega))
        simp only [hcol_w, hup_w, (rowColor σA r).isLt, (unionPerm hB σA σB r).isLt, and_self,
          ↓reduceDIte])
    (fun r c k hr1 hr2 hc1 hc2 hk1 hk2 hcol ↦ by
      have hkt : k.val + 1 < h := by
        have hlt : k.val < (blockOpt hH hB σA σB r.succ c.succ).val := hk2
        have h2 := (blockOpt hH hB σA σB r.succ c.succ).isLt; omega
      have hpierced : IsPierced hH hB σA σB k r c :=
        (isPierced_iff hH hB σA σB k r c).mpr ⟨hk1, hk2⟩
      have hin : InSubgrid G I.val J.val r c := (hin_iff r c).mpr ⟨hr1, hr2, hc1, hc2⟩
      have hcp : ColPiercedInSubgrid hH hB σA σB G k I.val J.val c :=
        (colPiercedInSubgrid_def hH hB σA σB G k I.val J.val c).mpr ⟨r, hin, hpierced⟩
      have hmem := hcol_has c ⟨k, hkt, hcol, hcp⟩
      dsimp only [inst, buildSubgridInstance]
      cases hf : colPts.find? (fun v ↦
          match v.toList with
          | [wI, wJ, _, wc, _] => decide (wI.val = I.val ∧ wJ.val = J.val ∧ wc.val = c.val)
          | _ => false) with
      | none =>
        have hnone := List.find?_eq_none.mp hf _ hmem
        rw [wvec5_toList] at hnone; dsimp only [] at hnone
        rw [encodeNatWord_val (lt_trans I.isLt hM_w), encodeNatWord_val (lt_trans J.isLt hM_w),
          encodeNatWord_val (lt_trans c.isLt (by omega))] at hnone
        simp at hnone
      | some v =>
        have hv_mem := List.mem_of_find?_eq_some hf
        have hv_p := List.find?_some hf
        rcases hcol_valid v hv_mem with ⟨I', J', c', rfl⟩
        simp only [wvec5_toList] at hv_p ⊢
        rw [encodeNatWord_val (lt_trans I'.isLt hM_w), encodeNatWord_val (lt_trans J'.isLt hM_w),
          encodeNatWord_val (lt_trans c'.isLt (by omega))] at hv_p
        simp only [decide_eq_true_eq] at hv_p
        have hc' : c' = c := Fin.ext hv_p.2.2; rw [hc']
        have hcol_w : (encodeNatWord w (colColor σB c).val).val = (colColor σB c).val :=
          encodeNatWord_val (lt_trans (colColor σB c).isLt hh_w)
        have hup_w : (encodeNatWord w ((unionPerm hB σA σB).symm c).val).val =
            ((unionPerm hB σA σB).symm c).val :=
          encodeNatWord_val (lt_trans ((unionPerm hB σA σB).symm c).isLt (by omega))
        simp only [hcol_w, hup_w, (colColor σB c).isLt, ((unionPerm hB σA σB).symm c).isLt,
          and_self, ↓reduceDIte])
    (inst.r₁ - inst.r₀) inst.r₀ (by omega) le_rfl (Nat.add_sub_of_le hr₀₁)
    inst.topOpt inst.topDelta
    (fun j hj1 hj2 ↦ by
      have hrEq : (⟨inst.r₀, by omega⟩ : Fin (n + 1)) = subgridBound n G I.val := Fin.ext hr₀
      rw [hrEq]; exact hTopOpt j hj1 hj2)
    (fun j k k' hj1 hj2 hk1 hk2 hkk' ↦ by
      have hrEq : (⟨inst.r₀, by omega⟩ : Fin (n + 1)) = subgridBound n G I.val := Fin.ext hr₀
      rw [hrEq] at hk1 hk2 ⊢; exact hTopDelta j k k' hj1 hj2 hk1 hk2 hkk')
  intro p; dsimp only [solveReconstructedSubgrid]; rw [hAux p, hin_iff p.1 p.2]; tauto

/-- `solveAssignedSubgrids` produces a duplicate-free list of interesting points. -/
theorem solveAssignedSubgrids_nodup {h n G w : ℕ} (hH : 0 < h)
    (bnds : List (WVec w 7)) (rowPts colPts : List (WVec w 5)) :
    (solveAssignedSubgrids h n G w hH bnds rowPts colPts).Nodup :=
  List.nodup_dedup _

/-- Membership characterization for `solveAssignedSubgrids`. -/
theorem mem_solveAssignedSubgrids {h n G w : ℕ} (hH : 0 < h)
    (bnds : List (WVec w 7)) (rowPts colPts : List (WVec w 5)) (p : Fin n × Fin n) :
    p ∈ solveAssignedSubgrids h n G w hH bnds rowPts colPts ↔
      ∃ q ∈ bnds.filterMap (fun v ↦
        match v.toList with
        | [wI, wJ, wk, _, _, _, _] => if wk.val = 0 then some (wI.val, wJ.val) else none
        | _ => none),
        p ∈ solveReconstructedSubgrid h n G w hH bnds rowPts colPts q.1 q.2 := by
  unfold solveAssignedSubgrids
  rw [List.mem_dedup, List.mem_flatMap]
  rfl

/-- Transport membership in `solveAssignedSubgrids` along an equality of grid sizes. -/
theorem solveAssignedSubgrids_congr {h n₁ n₂ G w : ℕ} (hH : 0 < h) (hn : n₁ = n₂)
    (bnds : List (WVec w 7)) (rowPts colPts : List (WVec w 5)) (p : Fin n₁ × Fin n₁) :
    p ∈ solveAssignedSubgrids h n₁ G w hH bnds rowPts colPts ↔
      (finCongr hn p.1,
        finCongr hn p.2) ∈ solveAssignedSubgrids h n₂ G w hH bnds rowPts colPts := by
  subst hn; rfl

/-- Transport length of `solveAssignedSubgrids` along an equality of grid sizes. -/
theorem solveAssignedSubgrids_length_congr {h n₁ n₂ G w : ℕ} (hH : 0 < h) (hn : n₁ = n₂)
    (bnds : List (WVec w 7)) (rowPts colPts : List (WVec w 5)) :
    (solveAssignedSubgrids h n₁ G w hH bnds rowPts colPts).length =
      (solveAssignedSubgrids h n₂ G w hH bnds rowPts colPts).length := by
  subst hn; rfl

/-- Transport `permBoxdot` along `finCongr`. -/
theorem permBoxdot_finCongr_val {n₁ n₂ : ℕ} (hn : n₁ = n₂)
    (σA σB : Equiv.Perm (Fin n₁)) (r : Fin n₁) :
    (permBoxdot σA σB r).val =
      (permBoxdot ((finCongr hn).symm.trans (σA.trans (finCongr hn)))
        ((finCongr hn).symm.trans (σB.trans (finCongr hn))) (finCongr hn r)).val := by
  subst hn; rfl

end LocalSubgridReconstruction

end Papers.arxiv_2404_13486
