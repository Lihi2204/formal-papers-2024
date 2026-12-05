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

public import Papers.arxiv_2409_03681.Candidates
public import Papers.arxiv_2409_03681.EllipsoidLP
public import Papers.arxiv_2409_03681.LenstraKannanPoly
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Algorithm, Exact Correctness, and Asymptotic Bounds (Theorem 1 Core)

This module defines the main equality-form ILP solver `solveEqILP` of **Theorem 1 (`thm:main`,
`main.tex:554-564`, proof `main.tex:801-810`)**, proves its exact soundness and completeness
(`solveEqILP_spec`), and establishes the elementary and real-logarithm time factor bounds
(`mainTimeFactor_le_pow`, `mainTimeFactor_le_rpow`). The native multi-tape Turing-machine
factored-time/polynomial-space certificate, final `thm_main`, WordRAM decision corollary, and
non-degenerate witness are assembled in `Papers/arxiv_2409_03681/Main.lean`.

## Main definitions

* `Papers.arxiv_2409_03681.effDelta`, `Papers.arxiv_2409_03681.supportIndices`,
  `Papers.arxiv_2409_03681.restrictEqToIneq`, `Papers.arxiv_2409_03681.liftSupportSol`
* `Papers.arxiv_2409_03681.solveCandStep`, `Papers.arxiv_2409_03681.solveEqILP`
* `Papers.arxiv_2409_03681.mainTimeFactor`

## Main results

* `Papers.arxiv_2409_03681.restrictEqToIneq_spec`: exact correspondence between equality-form ILP
  restricted to a support and the inequality-form sub-ILP solved by Lenstra–Kannan.
* `Papers.arxiv_2409_03681.solveEqILP_spec`: exact soundness and completeness of `solveEqILP`.
* `Papers.arxiv_2409_03681.mainTimeFactor_le_pow`,
  `Papers.arxiv_2409_03681.mainTimeFactor_le_rpow`:
  `(m * Δ) ^ (O(m * (log m + log log Δ)))` upper bounds.
-/

public section

namespace Papers.arxiv_2409_03681

open Finset Matrix
open scoped BigOperators

section MainDefs

/-- Effective entry-magnitude bound `max 2 P.maxAbsA`, guaranteeing `Δ ≥ 2` and `InfNormLe`. -/
@[expose] def effDelta (P : EqILPInput) : ℕ :=
  max 2 P.maxAbsA

/-- `effDelta P` is always at least `2`. -/
theorem two_le_effDelta (P : EqILPInput) : 2 ≤ effDelta P :=
  le_max_left 2 P.maxAbsA

private lemma foldl_max_ge_init (l : List ℤ) (init : ℕ) :
    init ≤ l.foldl (fun a z ↦ max a z.natAbs) init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons z tl ih =>
    simp only [List.foldl_cons]
    exact (le_max_left init z.natAbs).trans (ih _)

private lemma foldl_max_ge_mem (l : List ℤ) (init : ℕ) {z : ℤ} (hz : z ∈ l) :
    z.natAbs ≤ l.foldl (fun a w ↦ max a w.natAbs) init := by
  induction l generalizing init with
  | nil => cases hz
  | cons w tl ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hz with rfl | htl
    · exact (le_max_right init z.natAbs).trans (foldl_max_ge_init tl _)
    · exact ih _ htl

private lemma foldl_rows_max_ge_init (rows : List (List ℤ)) (n init : ℕ) :
    init ≤ rows.foldl (fun acc row ↦ (row.take n).foldl (fun a z ↦ max a z.natAbs) acc) init := by
  induction rows generalizing init with
  | nil => exact le_rfl
  | cons r tl ih =>
    simp only [List.foldl_cons]
    exact (foldl_max_ge_init (r.take n) init).trans (ih _)

private lemma foldl_rows_max_ge_mem (rows : List (List ℤ)) (n init : ℕ)
    {row : List ℤ} (hr : row ∈ rows) {z : ℤ} (hz : z ∈ row.take n) :
    z.natAbs ≤
      rows.foldl (fun acc r ↦ (r.take n).foldl (fun a w ↦ max a w.natAbs) acc) init := by
  induction rows generalizing init with
  | nil => cases hr
  | cons r tl ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hr with rfl | htl
    · exact (foldl_max_ge_mem (row.take n) init hz).trans (foldl_rows_max_ge_init tl n _)
    · exact ih _ htl

/-- Every entry of `P.toMatrix` has absolute value at most `effDelta P`. -/
theorem infNormLe_effDelta (P : EqILPInput) : InfNormLe P.toMatrix (effDelta P) := by
  intro i j
  rw [EqILPInput.toMatrix_apply]
  by_cases hi : i.val < P.rows.length
  · rw [List.getD_eq_getElem _ _ hi]
    by_cases hj : j.val < P.rows[i.val].length
    · rw [List.getD_eq_getElem _ _ hj]
      have hrow_mem : P.rows[i.val] ∈ P.rows.take P.numRows := by
        rw [List.mem_iff_getElem]
        refine ⟨i.val, by rw [List.length_take]; exact Nat.lt_min.mpr ⟨i.isLt, hi⟩, by
          rw [List.getElem_take]⟩
      have hz_mem : P.rows[i.val][j.val] ∈ P.rows[i.val].take P.numCols := by
        rw [List.mem_iff_getElem]
        refine ⟨j.val, by rw [List.length_take]; exact Nat.lt_min.mpr ⟨j.isLt, hj⟩, by
          rw [List.getElem_take]⟩
      have hle : P.rows[i.val][j.val].natAbs ≤ P.maxAbsA :=
        foldl_rows_max_ge_mem (P.rows.take P.numRows) P.numCols 0 hrow_mem hz_mem
      have hle2 : P.rows[i.val][j.val].natAbs ≤ effDelta P :=
        hle.trans (le_max_right 2 P.maxAbsA)
      have hcast : |P.rows[i.val][j.val]| = (P.rows[i.val][j.val].natAbs : ℤ) :=
        (Int.natCast_natAbs _).symm
      rw [hcast]
      exact_mod_cast hle2
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hj), abs_zero]; exact Nat.cast_nonneg _
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi), List.getD_nil, abs_zero]
    exact Nat.cast_nonneg _

private lemma foldl_max_le (l : List ℤ) (init B : ℕ) (hi : init ≤ B)
    (hl : ∀ z ∈ l, z.natAbs ≤ B) :
    l.foldl (fun a z ↦ max a z.natAbs) init ≤ B := by
  induction l generalizing init with
  | nil => exact hi
  | cons z tl ih =>
    simp only [List.foldl_cons]
    exact ih _ (max_le hi (hl z List.mem_cons_self)) fun w hw ↦ hl w (List.mem_cons_of_mem z hw)

private lemma foldl_rows_max_le (rows : List (List ℤ)) (n init B : ℕ) (hi : init ≤ B)
    (hrows : ∀ r ∈ rows, ∀ z ∈ r.take n, z.natAbs ≤ B) :
    rows.foldl (fun acc r ↦ (r.take n).foldl (fun a z ↦ max a z.natAbs) acc) init ≤ B := by
  induction rows generalizing init with
  | nil => exact hi
  | cons r tl ih =>
    simp only [List.foldl_cons]
    exact ih _ (foldl_max_le (r.take n) init B hi (hrows r List.mem_cons_self))
      fun r' hr' ↦ hrows r' (List.mem_cons_of_mem r hr')

/-- If `2 ≤ Δ` and `InfNormLe P.toMatrix Δ`, then `effDelta P ≤ Δ`. -/
theorem effDelta_le_of_infNormLe (P : EqILPInput) {Δ : ℕ} (hΔ : 2 ≤ Δ)
    (hA : InfNormLe P.toMatrix Δ) : effDelta P ≤ Δ := by
  unfold effDelta
  refine max_le hΔ ?_
  refine foldl_rows_max_le (P.rows.take P.numRows) P.numCols 0 Δ (Nat.zero_le Δ) ?_
  intro row hrow z hz
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hrow
  rw [List.length_take] at hi
  have hi_m : i < P.numRows := (Nat.lt_min.mp hi).1
  have hi_len : i < P.rows.length := (Nat.lt_min.mp hi).2
  rw [List.getElem_take] at hz
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hz
  rw [List.length_take] at hj
  have hj_n : j < P.numCols := (Nat.lt_min.mp hj).1
  have hj_len : j < P.rows[i].length := (Nat.lt_min.mp hj).2
  rw [List.getElem_take]
  have hAi := hA ⟨i, hi_m⟩ ⟨j, hj_n⟩
  have hent : P.toMatrix ⟨i, hi_m⟩ ⟨j, hj_n⟩ = P.rows[i][j] := by
    rw [EqILPInput.toMatrix_apply, List.getD_eq_getElem _ _ hi_len,
      List.getD_eq_getElem _ _ hj_len]
  rw [hent, ← Int.natCast_natAbs] at hAi
  exact_mod_cast hAi

/-- Sorted list of nonzero coordinate indices `j < n` of `xs : List ℕ`. -/
@[expose] def supportIndices (n : ℕ) (xs : List ℕ) : List ℕ :=
  (List.range n).filter fun j ↦ decide (xs.getD j 0 ≠ 0)

/-- The list of nonzero coordinate indices `supportIndices n xs` has no duplicates. -/
theorem supportIndices_nodup (n : ℕ) (xs : List ℕ) : (supportIndices n xs).Nodup :=
  List.Nodup.filter _ List.nodup_range

/-- Membership characterization for `supportIndices n xs`. -/
theorem mem_supportIndices_iff {n j : ℕ} {xs : List ℕ} :
    j ∈ supportIndices n xs ↔ j < n ∧ xs.getD j 0 ≠ 0 := by
  simp [supportIndices]

/-- `supportIndices n xs` has length at most `n`. -/
theorem supportIndices_length_le_n (n : ℕ) (xs : List ℕ) :
    (supportIndices n xs).length ≤ n := by
  unfold supportIndices
  exact (List.length_filter_le _ _).trans (by simp)

private lemma filter_count_le_sum (xs : List ℕ) :
    ∀ k : ℕ, ((List.range k).filter fun j ↦ decide (xs.getD j 0 ≠ 0)).length ≤ xs.sum := by
  intro k
  have hsub : ∀ m : ℕ,
      ((List.range m).filter fun j ↦ decide (xs.getD j 0 ≠ 0)).length ≤
        ((List.range m).map fun j ↦ xs.getD j 0).sum := by
    intro m
    induction m with
    | zero => simp
    | succ r ih =>
      rw [List.range_succ, List.filter_append, List.length_append, List.map_append,
        List.sum_append, List.map_singleton, List.sum_singleton]
      have hflt : ([r].filter fun j ↦ decide (xs.getD j 0 ≠ 0)).length ≤ xs.getD r 0 := by
        rw [List.filter_cons, List.filter_nil]
        by_cases h0 : xs.getD r 0 = 0
        · simp only [h0, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
            List.length_nil]
          omega
        · have : 1 ≤ xs.getD r 0 := Nat.pos_of_ne_zero h0
          simp only [h0, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.length_singleton]
          omega
      omega
  have hsum_le : ∀ m : ℕ, ((List.range m).map fun j ↦ xs.getD j 0).sum ≤ xs.sum := by
    intro m
    induction m with
    | zero => simp
    | succ r ih =>
      by_cases hr : r < xs.length
      · have hsplit : ∀ l : List ℕ, ∀ t ≤ l.length,
            ((List.range t).map fun j ↦ l.getD j 0).sum = (l.take t).sum := by
          intro l t
          induction t with
          | zero => intro _; simp
          | succ u ihu =>
            intro hu
            rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
              List.sum_singleton, ihu (by omega), List.take_add_one,
              List.getElem?_eq_getElem (by omega), Option.toList_some, List.sum_append,
              List.sum_singleton, List.getD_eq_getElem _ _ (by omega)]
        rw [hsplit xs (r + 1) (by omega)]
        have hcat := congrArg List.sum (List.take_append_drop (r + 1) xs)
        rw [List.sum_append] at hcat
        omega
      · rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton, List.getD_eq_default _ _ (Nat.le_of_not_lt hr)]
        omega
  exact (hsub k).trans (hsum_le k)

/-- The support cardinality `(supportIndices n xs).length` is at most `listNatSum xs`. -/
theorem supportIndices_length_le_listNatSum (n : ℕ) (xs : List ℕ) :
    (supportIndices n xs).length ≤ listNatSum xs := by
  rw [listNatSum_eq]
  exact filter_count_le_sum xs n

/-- Restrict equality-form ILP `P` to variables indexed by `supp`, returning the equivalent
`supp.length`-variable inequality-form LP `(A_S y ≤ b, -A_S y ≤ -b, -y ≤ 0)` and negated
objective `-c_S` (so maximizing `(-c_S)ᵀ y` minimizes `c_Sᵀ y`). -/
@[expose] def restrictEqToIneq (P : EqILPInput) (supp : List ℕ) : IntLPIneq × List ℤ :=
  let m := P.numRows
  let k := supp.length
  let rowsPos := (List.range m).map fun i ↦
    (List.range k).map fun r ↦ (P.rows.getD i []).getD (supp.getD r 0) 0
  let rowsNeg := (List.range m).map fun i ↦
    (List.range k).map fun r ↦ -((P.rows.getD i []).getD (supp.getD r 0) 0)
  let rowsNonneg := (List.range k).map fun r ↦
    (List.range k).map fun t ↦ if decide (t = r) then (-1 : ℤ) else 0
  let rhsPos := (List.range m).map fun i ↦ P.rhs.getD i 0
  let rhsNeg := (List.range m).map fun i ↦ -(P.rhs.getD i 0)
  let rhsNonneg := List.replicate k (0 : ℤ)
  let lp : IntLPIneq :=
    { numRows := m + m + k
      numCols := k
      rows := rowsPos ++ rowsNeg ++ rowsNonneg
      rhs := rhsPos ++ rhsNeg ++ rhsNonneg }
  let negObj : List ℤ := (List.range k).map fun r ↦ -(P.obj.getD (supp.getD r 0) 0)
  (lp, negObj)

/-- Lift a nonnegative integer solution `yZ` on variables `supp` back to a full length-`n`
nonnegative vector supported on `supp`. -/
@[expose] def liftSupportSol (n : ℕ) (supp : List ℕ) (yZ : List ℤ) : List ℕ :=
  let indexed := supp.zipIdx
  (List.range n).map fun j ↦
    (indexed.find? fun p ↦ decide (p.1 = j)).elim 0 fun p ↦ (yZ.getD p.2 0).toNat

/-- `liftSupportSol n supp yZ` always has length `n`. -/
theorem liftSupportSol_length (n : ℕ) (supp : List ℕ) (yZ : List ℤ) :
    (liftSupportSol n supp yZ).length = n := by
  simp [liftSupportSol]

private lemma zipIdx_find_nodup {supp : List ℕ} (hnodup : supp.Nodup) :
    (∀ (r : Fin supp.length),
      (supp.zipIdx.find? fun p ↦ decide (p.1 = supp[r.val])) = some (supp[r.val], r.val)) ∧
    (∀ j : ℕ, j ∉ supp → (supp.zipIdx.find? fun p ↦ decide (p.1 = j)) = none) := by
  constructor
  · intro r
    rw [List.find?_eq_some_iff_getElem]
    have hlen : supp.zipIdx.length = supp.length := List.length_zipIdx
    refine ⟨by simp, r.val, by omega, ?_, fun s hs ↦ ?_⟩
    · rw [List.getElem_zipIdx]; simp
    · rw [List.getElem_zipIdx]
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      intro heq
      have hsr : s = r.val := (List.Nodup.getElem_inj_iff hnodup).mp heq
      omega
  · intro j hj
    rw [List.find?_eq_none]
    intro p hp
    have hp1 : p.1 ∈ supp := by
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
      rw [List.length_zipIdx] at hk
      rw [List.getElem_zipIdx]
      exact List.getElem_mem hk
    simp only [decide_eq_true_eq]
    intro heq
    exact hj (heq ▸ hp1)

/-- Entrywise values of `liftSupportSol n supp yZ` when `supp` is duplicate-free. -/
theorem liftSupportSol_getD_of_nodup {n : ℕ} {supp : List ℕ} (hnodup : supp.Nodup)
    (yZ : List ℤ) :
    (∀ (r : Fin supp.length), supp[r.val] < n →
      (liftSupportSol n supp yZ).getD supp[r.val] 0 = (yZ.getD r.val 0).toNat) ∧
    (∀ j : ℕ, j ∉ supp → (liftSupportSol n supp yZ).getD j 0 = 0) := by
  obtain ⟨hfind_some, hfind_none⟩ := zipIdx_find_nodup hnodup
  constructor
  · intro r hlt
    unfold liftSupportSol
    rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_map, List.getElem_range,
      hfind_some r]
    rfl
  · intro j hj
    unfold liftSupportSol
    by_cases hlt : j < n
    · rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_map, List.getElem_range,
        hfind_none j hj]
      rfl
    · rw [List.getD_eq_default _ _ (by simp; omega)]

/-- Exact feasibility and objective correspondence between `restrictEqToIneq P supp` and the
support-restricted equality-form ILP on `supp = supportIndices P.numCols xs`. -/
theorem restrictEqToIneq_spec (P : EqILPInput) {supp : List ℕ}
    (hnodup : supp.Nodup) (hlt : ∀ j ∈ supp, j < P.numCols) :
    let sub := restrictEqToIneq P supp
    let negC : Fin supp.length → ℤ := fun r ↦ sub.2.getD r.val 0
    (∀ yZ : List ℤ,
      sub.1.toMatrix *ᵥ listToIntVec supp.length yZ ≤ sub.1.toRhs →
      let x : Fin P.numCols → ℕ := fun j ↦ (liftSupportSol P.numCols supp yZ).getD j.val 0
      IsFeasible P.toMatrix P.toRhs x ∧
      objVal P.toObj x = -(negC ⬝ᵥ listToIntVec supp.length yZ)) ∧
    (∀ x : Fin P.numCols → ℕ,
      IsFeasible P.toMatrix P.toRhs x →
      (∀ j : Fin P.numCols, x j ≠ 0 → j.val ∈ supp) →
      let y : Fin supp.length → ℤ := fun r ↦ (x ⟨supp[r.val], hlt _ (List.getElem_mem r.isLt)⟩ : ℤ)
      sub.1.toMatrix *ᵥ y ≤ sub.1.toRhs ∧
      negC ⬝ᵥ y = -(objVal P.toObj x)) := by
  dsimp only
  -- Characterize entries of `(restrictEqToIneq P supp).1.toMatrix`, `.toRhs`, and `.2`.
  have hnegC : ∀ r : Fin supp.length,
      (restrictEqToIneq P supp).2.getD r.val 0 =
        -P.toObj ⟨supp[r.val], hlt _ (List.getElem_mem r.isLt)⟩ := by
    intro r
    unfold restrictEqToIneq
    dsimp only
    rw [List.getD_eq_getElem _ _ (by simp [r.isLt]), List.getElem_map, List.getElem_range,
      List.getD_eq_getElem _ _ r.isLt]
    rfl
  have hrhs_p : ∀ (idx : Fin (restrictEqToIneq P supp).1.numRows) (i : Fin P.numRows),
      idx.val = i.val → (restrictEqToIneq P supp).1.toRhs idx = P.toRhs i := by
    intro idx i hidx
    rw [IntLPIneq.toRhs_apply]; unfold restrictEqToIneq; dsimp only
    rw [hidx, List.getD_eq_getElem _ _ (by simp; omega),
      List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp [i.isLt]),
      List.getElem_map, List.getElem_range]
    rfl
  have hrhs_n : ∀ (idx : Fin (restrictEqToIneq P supp).1.numRows) (i : Fin P.numRows),
      idx.val = P.numRows + i.val → (restrictEqToIneq P supp).1.toRhs idx = -P.toRhs i := by
    intro idx i hidx
    rw [IntLPIneq.toRhs_apply]; unfold restrictEqToIneq; dsimp only
    rw [hidx, List.getD_eq_getElem _ _ (by simp; omega),
      List.getElem_append_left (by simp), List.getElem_append_right (by simp),
      List.getElem_map, List.getElem_range]
    simp only [List.length_map, List.length_range, Nat.add_sub_cancel_left]
    rfl
  have hrhs_nn : ∀ (idx : Fin (restrictEqToIneq P supp).1.numRows) (r : Fin supp.length),
      idx.val = P.numRows + P.numRows + r.val → (restrictEqToIneq P supp).1.toRhs idx = 0 := by
    intro idx r hidx
    rw [IntLPIneq.toRhs_apply]; unfold restrictEqToIneq; dsimp only
    rw [hidx, List.getD_eq_getElem _ _ (by simp; omega),
      List.getElem_append_right (by simp), List.getElem_replicate]
  have hrow_pos : ∀ (idx : Fin (restrictEqToIneq P supp).1.numRows) (i : Fin P.numRows)
      (r : Fin (restrictEqToIneq P supp).1.numCols), idx.val = i.val →
      (restrictEqToIneq P supp).1.toMatrix idx r =
        P.toMatrix i ⟨supp[r.val], hlt _ (List.getElem_mem r.isLt)⟩ := by
    intro idx i r hidx
    have hrow : (restrictEqToIneq P supp).1.rows.getD idx.val [] =
        (List.range supp.length).map fun t ↦ (P.rows.getD i.val []).getD (supp.getD t 0) 0 := by
      unfold restrictEqToIneq; dsimp only
      rw [hidx, List.getD_eq_getElem _ _ (by simp; omega),
        List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp [i.isLt]),
        List.getElem_map, List.getElem_range]
    rw [IntLPIneq.toMatrix_apply, hrow,
      List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; exact r.isLt),
      List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ r.isLt]
    rfl
  have hrow_neg : ∀ (idx : Fin (restrictEqToIneq P supp).1.numRows) (i : Fin P.numRows)
      (r : Fin (restrictEqToIneq P supp).1.numCols), idx.val = P.numRows + i.val →
      (restrictEqToIneq P supp).1.toMatrix idx r =
        -P.toMatrix i ⟨supp[r.val], hlt _ (List.getElem_mem r.isLt)⟩ := by
    intro idx i r hidx
    have hrow : (restrictEqToIneq P supp).1.rows.getD idx.val [] =
        (List.range supp.length).map fun t ↦ -((P.rows.getD i.val []).getD (supp.getD t 0) 0) := by
      unfold restrictEqToIneq; dsimp only
      rw [hidx, List.getD_eq_getElem _ _ (by simp; omega),
        List.getElem_append_left (by simp), List.getElem_append_right (by simp),
        List.getElem_map, List.getElem_range]
      simp only [List.length_map, List.length_range, Nat.add_sub_cancel_left]
    rw [IntLPIneq.toMatrix_apply, hrow,
      List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; exact r.isLt),
      List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ r.isLt]
    rfl
  have hrow_nn : ∀ (idx : Fin (restrictEqToIneq P supp).1.numRows)
      (r t : Fin (restrictEqToIneq P supp).1.numCols), idx.val = P.numRows + P.numRows + r.val →
      (restrictEqToIneq P supp).1.toMatrix idx t = if t = r then (-1 : ℤ) else 0 := by
    intro idx r t hidx
    have hr : r.val < supp.length := r.isLt
    have hrow : (restrictEqToIneq P supp).1.rows.getD idx.val [] =
        (List.range supp.length).map fun u ↦ if decide (u = r.val) then (-1 : ℤ) else 0 := by
      unfold restrictEqToIneq; dsimp only
      rw [hidx, List.getD_eq_getElem _ _ (by simp; omega),
        List.getElem_append_right (by simp), List.getElem_map, List.getElem_range]
      simp only [List.length_append, List.length_map, List.length_range, Nat.add_sub_cancel_left]
    rw [IntLPIneq.toMatrix_apply, hrow,
      List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; exact t.isLt),
      List.getElem_map, List.getElem_range]
    by_cases htr : t = r
    · subst htr; simp
    · have hne : t.val ≠ r.val := fun h ↦ htr (Fin.ext h)
      simp [htr, hne]
  -- Support-sum identity: summing `f j` over `Fin P.numCols` when `f j = 0` off `supp`.
  have hsum_supp : ∀ (f : Fin P.numCols → ℤ),
      (∀ j : Fin P.numCols, j.val ∉ supp → f j = 0) →
      ∑ j : Fin P.numCols, f j =
        ∑ r : Fin supp.length, f ⟨supp[r.val], hlt _ (List.getElem_mem r.isLt)⟩ := by
    intro f hf0
    have hfilt : ∑ j : Fin P.numCols, f j =
        ∑ j ∈ Finset.univ.filter (fun j : Fin P.numCols ↦ j.val ∈ supp), f j := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j.val ∈ supp <;> simp [hj, hf0]
    rw [hfilt]
    symm
    refine Finset.sum_bij (fun (r : Fin supp.length) _ ↦
        ⟨supp[r.val], hlt _ (List.getElem_mem r.isLt)⟩)
      (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.getElem_mem r.isLt⟩)
      (fun a _ b _ h ↦ Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp (congrArg Fin.val h)))
      (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
    obtain ⟨r, hr, hr_eq⟩ := List.mem_iff_getElem.mp (Finset.mem_filter.mp hj).2
    exact ⟨⟨r, hr⟩, Finset.mem_univ _, Fin.ext hr_eq⟩
  constructor
  · intro yZ hyZ
    let x : Fin P.numCols → ℕ := fun j ↦ (liftSupportSol P.numCols supp yZ).getD j.val 0
    have hy_nn : ∀ r : Fin supp.length, 0 ≤ listToIntVec supp.length yZ r := by
      intro r
      let idx : Fin (restrictEqToIneq P supp).1.numRows :=
        ⟨P.numRows + P.numRows + r.val, by dsimp [restrictEqToIneq]; omega⟩
      have h1 := hyZ idx
      rw [hrhs_nn idx r rfl] at h1
      have hmul : ((restrictEqToIneq P supp).1.toMatrix *ᵥ listToIntVec supp.length yZ) idx =
          -listToIntVec supp.length yZ r := by
        simp only [mulVec, dotProduct]
        let r' : Fin (restrictEqToIneq P supp).1.numCols := r
        have hterm : ∀ t : Fin (restrictEqToIneq P supp).1.numCols,
            (restrictEqToIneq P supp).1.toMatrix idx t * listToIntVec supp.length yZ t =
              if t = r' then -listToIntVec supp.length yZ r' else 0 := fun t ↦ by
          rw [hrow_nn idx r' t rfl]; by_cases htr : t = r' <;> simp [htr]
        rw [Finset.sum_congr rfl fun t _ ↦ hterm t, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        rfl
      rw [hmul] at h1
      exact neg_nonpos.mp h1
    obtain ⟨hlift_in, hlift_out⟩ := liftSupportSol_getD_of_nodup (n := P.numCols) hnodup yZ
    have hx_at : ∀ r : Fin supp.length,
        toIntVec x ⟨supp[r.val], hlt _ (List.getElem_mem r.isLt)⟩ =
          listToIntVec supp.length yZ r := by
      intro r
      simp only [toIntVec_apply, x]
      rw [hlift_in r (hlt _ (List.getElem_mem r.isLt))]
      exact Int.toNat_of_nonneg (hy_nn r)
    have hx_off : ∀ j : Fin P.numCols, j.val ∉ supp → toIntVec x j = 0 := by
      intro j hj; simp only [toIntVec_apply, x, hlift_out j.val hj, Nat.cast_zero]
    constructor
    · ext i
      let idxP : Fin (restrictEqToIneq P supp).1.numRows :=
        ⟨i.val, by dsimp [restrictEqToIneq]; omega⟩
      let idxN : Fin (restrictEqToIneq P supp).1.numRows :=
        ⟨P.numRows + i.val, by dsimp [restrictEqToIneq]; omega⟩
      have hle := hyZ idxP
      have hge := hyZ idxN
      have hAx : (P.toMatrix *ᵥ toIntVec x) i =
          ((restrictEqToIneq P supp).1.toMatrix *ᵥ listToIntVec supp.length yZ) idxP := by
        simp only [mulVec, dotProduct]
        rw [hsum_supp _ (fun j hj ↦ by rw [hx_off j hj, mul_zero])]
        refine Finset.sum_congr rfl fun r _ ↦ by rw [hx_at r, hrow_pos idxP i r rfl]
      have hnegAx : -((P.toMatrix *ᵥ toIntVec x) i) =
          ((restrictEqToIneq P supp).1.toMatrix *ᵥ listToIntVec supp.length yZ) idxN := by
        simp only [mulVec, dotProduct]
        rw [hsum_supp _ (fun j hj ↦ by rw [hx_off j hj, mul_zero]), ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ by rw [hx_at r, hrow_neg idxN i r rfl, neg_mul]
      rw [hrhs_p idxP i rfl, ← hAx] at hle
      rw [hrhs_n idxN i rfl, ← hnegAx] at hge
      exact le_antisymm hle (neg_le_neg_iff.mp hge)
    · rw [objVal_eq_dotProduct, dotProduct,
        hsum_supp _ (fun j hj ↦ by rw [hx_off j hj, mul_zero]), dotProduct,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ by rw [hx_at r, hnegC r, neg_mul, neg_neg]
  · intro x hx_feas hx_supp
    let y : Fin supp.length → ℤ := fun r ↦ (x ⟨supp[r.val], hlt _ (List.getElem_mem r.isLt)⟩ : ℤ)
    constructor
    · intro idx
      by_cases h1 : idx.val < P.numRows
      · set i : Fin P.numRows := ⟨idx.val, h1⟩
        rw [hrhs_p idx i rfl, ← hx_feas]
        simp only [mulVec, dotProduct]
        rw [hsum_supp _ (fun j hj ↦ by
            have : x j = 0 := by by_contra hne; exact hj (hx_supp j hne)
            simp [toIntVec_apply, this])]
        refine le_of_eq (Finset.sum_congr rfl fun r _ ↦ by rw [hrow_pos idx i r rfl]; rfl)
      · by_cases h2 : idx.val < P.numRows + P.numRows
        · set i : Fin P.numRows := ⟨idx.val - P.numRows, by omega⟩
          have hidx_eq : idx.val = P.numRows + i.val := by dsimp only [i]; omega
          rw [hrhs_n idx i hidx_eq, ← hx_feas]
          simp only [mulVec, dotProduct]
          rw [hsum_supp _ (fun j hj ↦ by
              have : x j = 0 := by by_contra hne; exact hj (hx_supp j hne)
              simp [toIntVec_apply, this]), ← Finset.sum_neg_distrib]
          refine le_of_eq (Finset.sum_congr rfl fun r _ ↦ ?_)
          rw [hrow_neg idx i r hidx_eq, neg_mul]
          rfl
        · have hidx_lt : idx.val < P.numRows + P.numRows + supp.length := idx.isLt
          set r : Fin supp.length := ⟨idx.val - (P.numRows + P.numRows), by omega⟩
          let r' : Fin (restrictEqToIneq P supp).1.numCols := r
          have hidx_eq : idx.val = P.numRows + P.numRows + r.val := by dsimp only [r]; omega
          rw [hrhs_nn idx r hidx_eq]
          simp only [mulVec, dotProduct]
          have hterm : ∀ t : Fin (restrictEqToIneq P supp).1.numCols,
              (restrictEqToIneq P supp).1.toMatrix idx t * y t =
                if t = r' then -y r' else 0 := fun t ↦ by
            rw [hrow_nn idx r' t hidx_eq]; by_cases htr : t = r' <;> simp [htr]
          rw [Finset.sum_congr rfl fun t _ ↦ hterm t, Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ↓reduceIte]
          exact neg_nonpos.mpr (Nat.cast_nonneg _)
    · rw [objVal_eq_dotProduct, dotProduct, dotProduct,
        hsum_supp _ (fun j hj ↦ by
          have : x j = 0 := by by_contra hne; exact hj (hx_supp j hne)
          simp [toIntVec_apply, this]), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ by rw [hnegC r, neg_mul]; rfl

/-- Per-candidate streaming step for Theorem 1: restricts `P` to the candidate support `S`, solves
the `|S| ≤ Γ`-variable sub-ILP via `lenstraOpt`, lifts the optimal sub-solution back to `ℕ^n`, and
retains the feasible solution of smallest objective value `cᵀ x`. -/
@[expose] def solveCandStep (q : ((EqILPInput × ℕ) × EqSolOutput) × EqSolOutput) : EqSolOutput :=
  let P := q.1.1.1
  let Δ := q.1.1.2
  let acc := q.1.2
  q.2.elim acc fun xs ↦
    let supp := supportIndices P.numCols xs
    let Γ := gammaUpper P.numRows Δ
    if decide (supp.length ≤ Γ) then
      let sub := restrictEqToIneq P supp
      (lenstraOpt sub.1 sub.2).elim acc fun yZ ↦
        let xCand := liftSupportSol P.numCols supp yZ
        acc.elim (some xCand) fun best ↦
          if decide (intDotList P.numCols P.obj (xCand.map Int.ofNat) <
              intDotList P.numCols P.obj (best.map Int.ofNat)) then
            some xCand
          else some best
    else acc

/-- **Main algorithm of Theorem 1 (`thm:main`, `main.tex:554-564`, `801-810`)**:
Checks unboundedness via `lpHasNegRay`, then streams through all candidate supports of Lemma 7
solving each `≤ Γ`-variable sub-ILP with Lenstra–Kannan (`lenstraOpt`) and retaining only the
single best solution in polynomial space. -/
@[expose] def solveEqILP (P : EqILPInput) : EqSolOutput :=
  if lpHasNegRay P then none
  else
    let Δ := effDelta P
    (List.range (candidateBoxCount P.numRows Δ)).foldl
      (fun acc idx ↦ solveCandStep (((P, Δ), acc), candidateFromIdxList P Δ idx))
      none

end MainDefs

section MainCorrectness

private lemma intDotList_map_ofNat_eq_objVal (P : EqILPInput) (xs : List ℕ) :
    intDotList P.numCols P.obj (xs.map Int.ofNat) =
      objVal P.toObj (fun j ↦ xs.getD j.val 0) := by
  rw [intDotList_eq_dotProduct, objVal_eq_dotProduct]
  unfold dotProduct
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  rw [toIntVec_apply]; dsimp only
  by_cases hj : j.val < xs.length
  · rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj), List.getElem_map,
      List.getD_eq_getElem _ _ hj]
    rfl
  · rw [List.getD_eq_default _ _ (by rw [List.length_map]; exact Nat.le_of_not_lt hj),
      List.getD_eq_default _ _ (Nat.le_of_not_lt hj)]
    rfl

private lemma solveCandStep_preserves_feasible (P : EqILPInput) (Δ : ℕ)
    (acc cand : EqSolOutput)
    (hacc : ∀ x, acc = some x →
      x.length = P.numCols ∧ IsFeasible P.toMatrix P.toRhs (fun j ↦ x.getD j.val 0)) :
    (∀ x, solveCandStep (((P, Δ), acc), cand) = some x →
      x.length = P.numCols ∧ IsFeasible P.toMatrix P.toRhs (fun j ↦ x.getD j.val 0)) ∧
    (∀ best, acc = some best →
      ∃ res, solveCandStep (((P, Δ), acc), cand) = some res ∧
        objVal P.toObj (fun j ↦ res.getD j.val 0) ≤
          objVal P.toObj (fun j ↦ best.getD j.val 0)) := by
  unfold solveCandStep
  dsimp only
  cases cand with
  | none =>
    simp only [Option.elim_none]
    exact ⟨hacc, fun best hb ↦ ⟨best, hb, le_rfl⟩⟩
  | some xs =>
    simp only [Option.elim_some]
    set supp := supportIndices P.numCols xs
    by_cases hle : supp.length ≤ gammaUpper P.numRows Δ
    · simp only [hle, decide_true, ↓reduceIte]
      set sub := restrictEqToIneq P supp
      rcases hopt : lenstraOpt sub.1 sub.2 with _ | yZ
      · simp only [Option.elim_none]
        exact ⟨hacc, fun best hb ↦ ⟨best, hb, le_rfl⟩⟩
      · simp only [Option.elim_some]
        have hspec := (lenstraOpt_spec sub.1 sub.2).1 yZ hopt
        have hsub := restrictEqToIneq_spec P (supportIndices_nodup P.numCols xs)
          (fun j hj ↦ (mem_supportIndices_iff.mp hj).1)
        have hcand_feas : IsFeasible P.toMatrix P.toRhs
            (fun j ↦ (liftSupportSol P.numCols supp yZ).getD j.val 0) :=
          (hsub.1 yZ hspec.2.1).1
        have hcand_len : (liftSupportSol P.numCols supp yZ).length = P.numCols :=
          liftSupportSol_length P.numCols supp yZ
        cases acc with
        | none =>
          simp only [Option.elim_none]
          exact ⟨fun x hx ↦ by cases hx; exact ⟨hcand_len, hcand_feas⟩,
            fun _ h ↦ (by cases h)⟩
        | some best =>
          simp only [Option.elim_some]
          constructor
          · intro x hx
            split_ifs at hx with hlt
            · cases hx; exact ⟨hcand_len, hcand_feas⟩
            · cases hx; exact hacc best rfl
          · intro b hb
            cases hb
            by_cases hlt :
                intDotList P.numCols P.obj ((liftSupportSol P.numCols supp yZ).map Int.ofNat) <
                intDotList P.numCols P.obj (best.map Int.ofNat)
            · simp only [hlt, decide_true, ↓reduceIte]
              refine ⟨liftSupportSol P.numCols supp yZ, rfl, ?_⟩
              rw [intDotList_map_ofNat_eq_objVal, intDotList_map_ofNat_eq_objVal] at hlt
              exact le_of_lt hlt
            · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
              exact ⟨best, rfl, le_rfl⟩
    · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hacc, fun best hb ↦ ⟨best, hb, le_rfl⟩⟩

private lemma solveCandStep_hits_optimal (P : EqILPInput) (Δ : ℕ) (acc : EqSolOutput)
    {xs : List ℕ} {xStar : Fin P.numCols → ℕ}
    (hoptStar : IsOptimal P.toMatrix P.toRhs P.toObj xStar)
    (hlen_le : (supportIndices P.numCols xs).length ≤ gammaUpper P.numRows Δ)
    (hsupp_cov : ∀ j : Fin P.numCols, xStar j ≠ 0 → j.val ∈ supportIndices P.numCols xs) :
    ∃ res, solveCandStep (((P, Δ), acc), some xs) = some res ∧
      objVal P.toObj (fun j ↦ res.getD j.val 0) ≤ objVal P.toObj xStar := by
  unfold solveCandStep
  simp only [Option.elim_some, hlen_le, decide_true, ↓reduceIte]
  set supp := supportIndices P.numCols xs
  set sub := restrictEqToIneq P supp
  have hsub := restrictEqToIneq_spec P (supportIndices_nodup P.numCols xs)
    (fun j hj ↦ (mem_supportIndices_iff.mp hj).1)
  obtain ⟨hyStar_feas, hyStar_obj⟩ := hsub.2 xStar hoptStar.1 hsupp_cov
  have hsub_bdd : IneqBounded sub.1.toMatrix sub.1.toRhs (fun r ↦ sub.2.getD r.val 0) := by
    refine ⟨-(objVal P.toObj xStar), fun y hy ↦ ?_⟩
    have hy_eq : listToIntVec supp.length (List.ofFn y) = y := by
      ext r
      rw [listToIntVec_apply,
        List.getD_eq_getElem _ _ (by simp only [List.length_ofFn]; exact r.isLt),
        List.getElem_ofFn]; rfl
    have hy_feas' : sub.1.toMatrix *ᵥ listToIntVec supp.length (List.ofFn y) ≤ sub.1.toRhs := by
      rwa [hy_eq]
    obtain ⟨hx_feas, hx_obj⟩ := hsub.1 (List.ofFn y) hy_feas'
    have hge := hoptStar.2 _ hx_feas
    rw [hy_eq] at hx_obj
    change objVal P.toObj _ = -((fun r : Fin sub.1.numCols ↦ sub.2.getD r.val 0) ⬝ᵥ y) at hx_obj
    linarith
  have hsub_spec := lenstraOpt_spec sub.1 sub.2
  rcases hopt : lenstraOpt sub.1 sub.2 with _ | yZ
  · exact absurd ⟨⟨_, hyStar_feas⟩, hsub_bdd⟩ (hsub_spec.2.mp hopt)
  · simp only [Option.elim_some]
    obtain ⟨_, hyZ_feas, hyZ_opt⟩ := hsub_spec.1 yZ hopt
    obtain ⟨_, hcand_obj⟩ := hsub.1 yZ hyZ_feas
    have hcand_le : objVal P.toObj (fun j ↦ (liftSupportSol P.numCols supp yZ).getD j.val 0) ≤
        objVal P.toObj xStar :=
      calc objVal P.toObj (fun j ↦ (liftSupportSol P.numCols supp yZ).getD j.val 0)
          = -((fun r : Fin sub.1.numCols ↦ sub.2.getD r.val 0) ⬝ᵥ
              listToIntVec sub.1.numCols yZ) := hcand_obj
        _ ≤ -((fun r : Fin sub.1.numCols ↦ sub.2.getD r.val 0) ⬝ᵥ
              (fun r : Fin sub.1.numCols ↦
                (xStar ⟨(supportIndices P.numCols xs)[r.val],
                  (mem_supportIndices_iff.mp (List.getElem_mem r.isLt)).1⟩ : ℤ))) :=
            neg_le_neg (hyZ_opt _ hyStar_feas)
        _ = -(-objVal P.toObj xStar) := congrArg Neg.neg hyStar_obj
        _ = objVal P.toObj xStar := neg_neg _
    cases acc with
    | none => exact ⟨liftSupportSol P.numCols supp yZ, rfl, hcand_le⟩
    | some best =>
      simp only [Option.elim_some]
      by_cases hlt :
          intDotList P.numCols P.obj ((liftSupportSol P.numCols supp yZ).map Int.ofNat) <
          intDotList P.numCols P.obj (best.map Int.ofNat)
      · simp only [hlt, decide_true, ↓reduceIte]
        exact ⟨liftSupportSol P.numCols supp yZ, rfl, hcand_le⟩
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [intDotList_map_ofNat_eq_objVal, intDotList_map_ofNat_eq_objVal] at hlt
        exact ⟨best, rfl, by linarith⟩

/-- **Exact soundness and completeness of `solveEqILP`**:
returns `some x` of length `P.numCols` achieving `IsOptimal P.toMatrix P.toRhs P.toObj` iff an
optimal solution exists (equivalently, `P` is feasible and bounded below), and `none` otherwise. -/
theorem solveEqILP_spec (P : EqILPInput) :
    (∀ x, solveEqILP P = some x →
      x.length = P.numCols ∧
      IsOptimal P.toMatrix P.toRhs P.toObj (fun j ↦ x.getD j.val 0)) ∧
    (solveEqILP P = none ↔
      ¬ ((∃ x : Fin P.numCols → ℕ, IsFeasible P.toMatrix P.toRhs x) ∧
         IsBounded P.toMatrix P.toRhs P.toObj)) := by
  unfold solveEqILP
  rcases hray : lpHasNegRay P with _ | _
  · simp only [Bool.false_eq_true, ↓reduceIte]
    set Δ := effDelta P
    set N := candidateBoxCount P.numRows Δ
    have hΔ2 : 2 ≤ Δ := two_le_effDelta P
    have hA : InfNormLe P.toMatrix Δ := infNormLe_effDelta P
    -- Fold invariant: every non-`none` accumulator is feasible, and obj value only decreases.
    have hfold_feas : ∀ k : ℕ,
        ∀ x, (List.range k).foldl
            (fun acc idx ↦ solveCandStep (((P, Δ), acc), candidateFromIdxList P Δ idx))
            none = some x →
          x.length = P.numCols ∧ IsFeasible P.toMatrix P.toRhs (fun j ↦ x.getD j.val 0) := by
      intro k
      induction k with
      | zero => intro _ h; cases h
      | succ t ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        exact (solveCandStep_preserves_feasible P Δ _ _ ih).1
    have hfold_mono : ∀ (a b : ℕ), a ≤ b →
        ∀ x, (List.range a).foldl
            (fun acc idx ↦ solveCandStep (((P, Δ), acc), candidateFromIdxList P Δ idx))
            none = some x →
          ∃ y, (List.range b).foldl
              (fun acc idx ↦ solveCandStep (((P, Δ), acc), candidateFromIdxList P Δ idx))
              none = some y ∧
            objVal P.toObj (fun j ↦ y.getD j.val 0) ≤
              objVal P.toObj (fun j ↦ x.getD j.val 0) := by
      intro a b hab
      induction b with
      | zero =>
        have ha0 : a = 0 := by omega
        subst ha0; intro x hx; exact ⟨x, hx, le_rfl⟩
      | succ t ih =>
        intro x hx
        by_cases hat : a = t + 1
        · subst hat; exact ⟨x, hx, le_rfl⟩
        · obtain ⟨y, hy, hyle⟩ := ih (by omega) x hx
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          obtain ⟨z, hz, hzle⟩ := (solveCandStep_preserves_feasible P Δ _ _ (hfold_feas t)).2 y hy
          exact ⟨z, hz, hzle.trans hyle⟩
    -- Completeness: if feasible & bounded, Lemma 7 hits an optimal support and the fold finds it.
    have hhit_opt : (∃ x, IsFeasible P.toMatrix P.toRhs x) → IsBounded P.toMatrix P.toRhs P.toObj →
        ∃ res, (List.range N).foldl
            (fun acc idx ↦ solveCandStep (((P, Δ), acc), candidateFromIdxList P Δ idx))
            none = some res ∧
          res.length = P.numCols ∧
          IsOptimal P.toMatrix P.toRhs P.toObj (fun j ↦ res.getD j.val 0) := by
      intro hfeas hbdd
      have hcandSet := candidateSupportSet_isCandidateSupportSet (c :=
        P.toObj) (by omega : 1 ≤ Δ) hA
      obtain ⟨xStar, hxStar_opt, hxStar_mem⟩ := hcandSet.2 P.toRhs hfeas hbdd
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := mem_candidateSupportSet_iff.mp hxStar_mem
      have hidx_lt_N : idx < N := by
        dsimp only [N]; rw [candidateBoxCount_eq]; exact hidx_lt
      have hlist_eq : candidateFromIdxList P Δ idx = some (List.ofFn (supportIndicator xStar)) := by
        rw [candidateFromIdxList_eq_map, hidx_eq]; rfl
      set xs := List.ofFn (supportIndicator xStar)
      have hlen_le : (supportIndices P.numCols xs).length ≤ gammaUpper P.numRows Δ := by
        have hsum_eq : listNatSum xs = l1Norm (supportIndicator xStar) := listNatSum_ofFn _
        have hcara : (l1Norm (supportIndicator xStar) : ℝ) ≤ gammaReal P.numRows Δ :=
          (hcandSet.1 _ hxStar_mem).2
        have hleR : (l1Norm (supportIndicator xStar) : ℝ) ≤ (gammaUpper P.numRows Δ : ℝ) :=
          hcara.trans (gammaReal_le_gammaUpper P.numRows Δ (by omega))
        have hleN : l1Norm (supportIndicator xStar) ≤ gammaUpper P.numRows Δ := by
          exact_mod_cast hleR
        exact (supportIndices_length_le_listNatSum P.numCols xs).trans (by omega)
      have hsupp_cov : ∀ j : Fin P.numCols, xStar j ≠ 0 → j.val ∈ supportIndices P.numCols xs := by
        intro j hj
        rw [mem_supportIndices_iff]
        refine ⟨j.isLt, ?_⟩
        rw [List.getD_eq_getElem _ _ (by simp [xs])]
        simp [xs, supportIndicator_apply, hj]
      have hstep_hit := solveCandStep_hits_optimal P Δ
        ((List.range idx).foldl
          (fun acc i ↦ solveCandStep (((P, Δ), acc), candidateFromIdxList P Δ i)) none)
        hxStar_opt hlen_le hsupp_cov
      obtain ⟨midRes, hmid_eq, hmid_le⟩ := hstep_hit
      have hrange_idx1 : (List.range (idx + 1)).foldl
          (fun acc i ↦ solveCandStep (((P, Δ), acc), candidateFromIdxList P Δ i)) none =
          some midRes := by
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hlist_eq]
        exact hmid_eq
      obtain ⟨finalRes, hfinal_eq, hfinal_le⟩ :=
        hfold_mono (idx + 1) N (by omega) midRes hrange_idx1
      obtain ⟨hflen, hffeas⟩ := hfold_feas N finalRes hfinal_eq
      refine ⟨finalRes, hfinal_eq, hflen, hffeas, fun y hy ↦ ?_⟩
      exact (hfinal_le.trans hmid_le).trans (hxStar_opt.2 y hy)
    constructor
    · intro x hx
      obtain ⟨hxlen, hxfeas⟩ := hfold_feas N x hx
      have hbdd : IsBounded P.toMatrix P.toRhs P.toObj := by
        by_contra hnot
        have hray_true := (eqILP_unbounded_iff_lpHasNegRay P ⟨_, hxfeas⟩).mpr hnot
        rw [hray] at hray_true
        cases hray_true
      obtain ⟨res, hres_eq, _, hres_opt⟩ := hhit_opt ⟨_, hxfeas⟩ hbdd
      rw [hx] at hres_eq
      injection hres_eq with hrx
      subst hrx
      exact ⟨hxlen, hres_opt⟩
    · constructor
      · intro hnone ⟨hfeas, hbdd⟩
        obtain ⟨res, hres_eq, _⟩ := hhit_opt hfeas hbdd
        rw [hnone] at hres_eq
        cases hres_eq
      · intro hno
        cases hres : (List.range N).foldl
            (fun acc idx ↦ solveCandStep (((P, Δ), acc), candidateFromIdxList P Δ idx)) none with
        | none => rfl
        | some x =>
          obtain ⟨_, hxfeas⟩ := hfold_feas N x hres
          have hbdd : IsBounded P.toMatrix P.toRhs P.toObj := by
            by_contra hnot
            have hray_true := (eqILP_unbounded_iff_lpHasNegRay P ⟨_, hxfeas⟩).mpr hnot
            rw [hray] at hray_true
            cases hray_true
          exact absurd ⟨⟨_, hxfeas⟩, hbdd⟩ hno
  · simp only [↓reduceIte]
    refine ⟨fun _ h ↦ (by cases h), ⟨fun _ ⟨hfeas, hbdd⟩ ↦ ?_, fun _ ↦ trivial⟩⟩
    exact (eqILP_unbounded_iff_lpHasNegRay P hfeas).mp hray hbdd

end MainCorrectness

section MainAsymptotics

/-- Explicit factored-time bound for `solveEqILP`:
`((2 * Γ * Δ + 1)^m + 1) * (candidateBranchFactor m Δ + lkTimeFactor Γ)`. -/
@[expose] def mainTimeFactor (m Δ : ℕ) : ℕ :=
  (candidateBoxCount m Δ + 1) * (candidateBranchFactor m Δ + lkTimeFactor (gammaUpper m Δ))

/-- `mainTimeFactor m Δ` is always at least `1`. -/
theorem one_le_mainTimeFactor (m Δ : ℕ) : 1 ≤ mainTimeFactor m Δ := by
  unfold mainTimeFactor
  have h1 := one_le_lkTimeFactor (gammaUpper m Δ)
  exact Nat.mul_pos (Nat.succ_pos _) (by omega)

/-- Monotonicity of `mainTimeFactor m Δ` in `Δ`. -/
theorem mainTimeFactor_mono_delta {m Δ₁ Δ₂ : ℕ} (h : Δ₁ ≤ Δ₂) :
    mainTimeFactor m Δ₁ ≤ mainTimeFactor m Δ₂ := by
  have hΓ : gammaUpper m Δ₁ ≤ gammaUpper m Δ₂ := by
    rw [gammaUpper_eq, gammaUpper_eq]
    have hlog : Nat.log 2 Δ₁ ≤ Nat.log 2 Δ₂ := Nat.log_mono_right h
    exact Nat.mul_le_mul_left _ (by omega)
  have hbox : candidateBoxCount m Δ₁ ≤ candidateBoxCount m Δ₂ := by
    rw [candidateBoxCount_eq, candidateBoxCount_eq]
    exact Nat.pow_le_pow_left (by
      have := Nat.mul_le_mul hΓ h; omega) m
  have hbr : candidateBranchFactor m Δ₁ ≤ candidateBranchFactor m Δ₂ := by
    rw [candidateBranchFactor_eq, candidateBranchFactor_eq]
    have hbase : 2 * (2 * (gammaUpper m Δ₁ * Δ₁) + 1) ^ m ≤
        2 * (2 * (gammaUpper m Δ₂ * Δ₂) + 1) ^ m := by
      have := Nat.mul_le_mul hΓ h
      exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) m)
    have hbase_pos : 1 ≤ 2 * (2 * (gammaUpper m Δ₂ * Δ₂) + 1) ^ m := by
      have := Nat.one_le_pow m (2 * (gammaUpper m Δ₂ * Δ₂) + 1) (by omega); omega
    exact (Nat.pow_le_pow_left hbase _).trans
      (Nat.pow_le_pow_right hbase_pos (Nat.add_le_add_right (Nat.log_mono_right hΓ) 1))
  have hlk : lkTimeFactor (gammaUpper m Δ₁) ≤ lkTimeFactor (gammaUpper m Δ₂) :=
    lkTimeFactor_mono hΓ
  unfold mainTimeFactor
  exact Nat.mul_le_mul (Nat.add_le_add_right hbox 1) (Nat.add_le_add hbr hlk)

/-- **Elementary asymptotic bound for Theorem 1 (`main.tex:559`, `806-809`)**:
for `1 ≤ m` and `2 ≤ Δ`,
`mainTimeFactor m Δ ≤ (m * Δ) ^ (5100 * m * (Nat.log 2 m + Nat.log 2 (Nat.log 2 Δ + 1) + 1))`. -/
theorem mainTimeFactor_le_pow {m Δ : ℕ} (hm : 1 ≤ m) (hΔ : 2 ≤ Δ) :
    mainTimeFactor m Δ ≤
      (m * Δ) ^ (5100 * m * (Nat.log 2 m + Nat.log 2 (Nat.log 2 Δ + 1) + 1)) := by
  set Γ := gammaUpper m Δ
  set P := m * Δ
  have hP2 : 2 ≤ P := by
    have : 1 * 2 ≤ m * Δ := Nat.mul_le_mul hm hΔ
    omega
  have hlogP1 : 1 ≤ Nat.log 2 P := Nat.le_log_of_pow_le (by omega) (by simpa using hP2)
  have hlogΓ_le : Nat.log 2 Γ ≤ 2 * Nat.log 2 m + Nat.log 2 (Nat.log 2 Δ + 1) + 8 := by
    have hΓ_bd : Γ < 2 ^ (2 * Nat.log 2 m + Nat.log 2 (Nat.log 2 Δ + 1) + 9) := by
      have hm_lt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by omega) m
      have hlogΔ_lt : Nat.log 2 Δ + 1 < 2 ^ (Nat.log 2 (Nat.log 2 Δ + 1) + 1) :=
        Nat.lt_pow_succ_log_self (by omega) (Nat.log 2 Δ + 1)
      have hlogm_le : Nat.log 2 (m + 1) ≤ m := by
        have h1 : m + 1 ≤ 2 ^ m := by
          have : m < 2 ^ m := Nat.lt_two_pow_self
          omega
        by_cases hm1 : m = 1
        · subst hm1; decide
        · have h2 : m + 1 < 2 ^ m := by
            have : ∀ k ≥ 2, k + 1 < 2 ^ k := by
              intro k hk
              induction k with
              | zero => omega
              | succ r ih =>
                by_cases hr : r = 1
                · subst hr; decide
                · have := ih (by omega); rw [pow_succ]; omega
            exact this m (by omega)
          exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) (by
            have : 2 ^ m < 2 ^ (m + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self m)
            omega))
      have hΓ_mul : Γ ≤ 24 * m ^ 2 * (Nat.log 2 Δ + 1) := by
        rw [show Γ = 2 * (m + 1) * (Nat.log 2 (m + 1) + Nat.log 2 Δ + 4) from gammaUpper_eq m Δ]
        have h1 : 2 * (m + 1) ≤ 4 * m := by omega
        have h2 : Nat.log 2 (m + 1) + Nat.log 2 Δ + 4 ≤ 6 * m * (Nat.log 2 Δ + 1) := by
          nlinarith
        calc 2 * (m + 1) * (Nat.log 2 (m + 1) + Nat.log 2 Δ + 4)
            ≤ (4 * m) * (6 * m * (Nat.log 2 Δ + 1)) := Nat.mul_le_mul h1 h2
          _ = 24 * m ^ 2 * (Nat.log 2 Δ + 1) := by ring
      have hm2_lt : m ^ 2 < 2 ^ (2 * Nat.log 2 m + 2) := by
        have hmul := Nat.mul_lt_mul'' hm_lt hm_lt
        rw [← sq, ← pow_add] at hmul
        have hex : (Nat.log 2 m + 1) + (Nat.log 2 m + 1) = 2 * Nat.log 2 m + 2 := by omega
        rwa [hex] at hmul
      calc Γ ≤ 24 * m ^ 2 * (Nat.log 2 Δ + 1) := hΓ_mul
        _ < 32 * 2 ^ (2 * Nat.log 2 m + 2) * 2 ^ (Nat.log 2 (Nat.log 2 Δ + 1) + 1) := by
            have h1 : 24 * m ^ 2 < 32 * 2 ^ (2 * Nat.log 2 m + 2) := by
              have h24 : 24 * m ^ 2 ≤ 32 * m ^ 2 := Nat.mul_le_mul_right _ (by omega)
              have hlt : 32 * m ^ 2 < 32 * 2 ^ (2 * Nat.log 2 m + 2) :=
                Nat.mul_lt_mul_of_pos_left hm2_lt (by omega)
              exact lt_of_le_of_lt h24 hlt
            exact Nat.mul_lt_mul'' h1 hlogΔ_lt
        _ = 2 ^ (2 * Nat.log 2 m + Nat.log 2 (Nat.log 2 Δ + 1) + 8) := by
            have h32 : (32 : ℕ) = 2 ^ 5 := by norm_num
            rw [h32, ← pow_add, ← pow_add]; congr 1; omega
        _ ≤ 2 ^ (2 * Nat.log 2 m + Nat.log 2 (Nat.log 2 Δ + 1) + 9) :=
            Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    have hΓne : Γ ≠ 0 := by
      have : Γ = 2 * (m + 1) * (Nat.log 2 (m + 1) + Nat.log 2 Δ + 4) := gammaUpper_eq m Δ
      have : 0 < Γ := by rw [this]; positivity
      omega
    exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow hΓne hΓ_bd)
  -- Bound `lkTimeFactor Γ ≤ P ^ (500 * m * (Nat.log 2 Γ + 2))`.
  have hΓ_lin : Γ + 1 ≤ 25 * m * Nat.log 2 P := by
    have hlogm1 : Nat.log 2 (m + 1) ≤ Nat.log 2 m + 1 := by
      have hm1 : m + 1 ≤ 2 * m := by omega
      have hlt : m + 1 < 2 ^ (Nat.log 2 m + 2) := by
        have := Nat.lt_pow_succ_log_self (by omega : 1 < 2) m
        rw [pow_succ]; omega
      exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) hlt)
    have hlog_sum : Nat.log 2 m + Nat.log 2 Δ ≤ Nat.log 2 P := by
      refine Nat.le_log_of_pow_le (by omega) ?_
      rw [pow_add]
      exact Nat.mul_le_mul (Nat.pow_log_le_self 2 (by omega)) (Nat.pow_log_le_self 2 (by omega))
    have hlog_tot : Nat.log 2 (m + 1) + Nat.log 2 Δ + 4 ≤ 6 * Nat.log 2 P := by omega
    rw [show Γ = 2 * (m + 1) * (Nat.log 2 (m + 1) + Nat.log 2 Δ + 4) from gammaUpper_eq m Δ]
    have h1 : 2 * (m + 1) ≤ 4 * m := by omega
    have h2 : 2 * (m + 1) * (Nat.log 2 (m + 1) + Nat.log 2 Δ + 4) ≤ 24 * m * Nat.log 2 P := by
      calc 2 * (m + 1) * (Nat.log 2 (m + 1) + Nat.log 2 Δ + 4)
          ≤ (4 * m) * (6 * Nat.log 2 P) := Nat.mul_le_mul h1 hlog_tot
        _ = 24 * m * Nat.log 2 P := by ring
    have h3 : 1 ≤ m * Nat.log 2 P := Nat.mul_pos hm hlogP1
    nlinarith
  have hlk_le : lkTimeFactor Γ ≤ P ^ (500 * m * (Nat.log 2 Γ + 2)) := by
    have h1 := lkTimeFactor_le_pow Γ
    have hΓ2 : Γ + 2 ≤ 2 ^ (Nat.log 2 Γ + 2) := by
      have hlt := Nat.lt_pow_succ_log_self (by omega : 1 < 2) Γ
      have hp : 1 ≤ 2 ^ (Nat.log 2 Γ + 1) := Nat.one_le_two_pow
      rw [pow_succ]; omega
    have hexp : 20 * (Γ + 1) ≤ 500 * m * Nat.log 2 P := by nlinarith
    have h2pow : 2 ^ Nat.log 2 P ≤ P := Nat.pow_log_le_self 2 (by omega)
    calc lkTimeFactor Γ ≤ (Γ + 2) ^ (20 * (Γ + 1)) := h1
      _ ≤ (2 ^ (Nat.log 2 Γ + 2)) ^ (500 * m * Nat.log 2 P) :=
          (Nat.pow_le_pow_left hΓ2 _).trans (Nat.pow_le_pow_right (by positivity) hexp)
      _ = 2 ^ ((Nat.log 2 Γ + 2) * (500 * m * Nat.log 2 P)) := (pow_mul 2 _ _).symm
      _ = 2 ^ (Nat.log 2 P * (500 * m * (Nat.log 2 Γ + 2))) := by congr 1; ring
      _ = (2 ^ Nat.log 2 P) ^ (500 * m * (Nat.log 2 Γ + 2)) := pow_mul 2 _ _
      _ ≤ P ^ (500 * m * (Nat.log 2 Γ + 2)) := Nat.pow_le_pow_left h2pow _
  -- Combine `candidateBoxCount`, `candidateBranchFactor`, and `lkTimeFactor`.
  have hbox_le : candidateBoxCount m Δ + 1 ≤ P ^ (9 * m) := by
    rw [candidateBoxCount_eq]
    have hb1 : (2 * (Γ * Δ) + 1) ^ m ≤ P ^ (8 * m) :=
      (Nat.pow_le_pow_left (two_mul_gammaUpper_mul_add_one_le hm hΔ) m).trans_eq
        (pow_mul P 8 m).symm
    have hpos : 1 ≤ (2 * (Γ * Δ) + 1) ^ m := Nat.one_le_pow m _ (by omega)
    have h2P : 2 ≤ P ^ m := hP2.trans (Nat.le_self_pow (by omega) P)
    calc (2 * (Γ * Δ) + 1) ^ m + 1 ≤ 2 * (2 * (Γ * Δ) + 1) ^ m := by omega
      _ ≤ P ^ m * P ^ (8 * m) := Nat.mul_le_mul h2P hb1
      _ = P ^ (9 * m) := by rw [← pow_add]; congr 1; omega
  have hbr_le : candidateBranchFactor m Δ ≤ P ^ (9 * m * (Nat.log 2 Γ + 2)) := by
    have h1 := candidateEnum_factor_le_pow hm hΔ
    rw [candidateBranchFactor_eq]
    have hbox_pos : 1 ≤ (2 * (Γ * Δ) + 1) ^ m + 1 := by omega
    exact (Nat.le_mul_of_pos_left _ hbox_pos).trans h1
  have hsum_le : candidateBranchFactor m Δ + lkTimeFactor Γ ≤
      P ^ (501 * m * (Nat.log 2 Γ + 2)) := by
    have hbr' : candidateBranchFactor m Δ ≤ P ^ (500 * m * (Nat.log 2 Γ + 2)) :=
      hbr_le.trans (Nat.pow_le_pow_right (by omega)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right m (by omega))))
    have h2P : 2 ≤ P ^ (m * (Nat.log 2 Γ + 2)) :=
      hP2.trans (Nat.le_self_pow (by positivity) P)
    calc candidateBranchFactor m Δ + lkTimeFactor Γ
        ≤ 2 * P ^ (500 * m * (Nat.log 2 Γ + 2)) := by omega
      _ ≤ P ^ (m * (Nat.log 2 Γ + 2)) * P ^ (500 * m * (Nat.log 2 Γ + 2)) :=
          Nat.mul_le_mul_right _ h2P
      _ = P ^ (501 * m * (Nat.log 2 Γ + 2)) := by rw [← pow_add]; congr 1; ring
  have htot_exp : 9 * m + 501 * m * (Nat.log 2 Γ + 2) ≤
      5100 * m * (Nat.log 2 m + Nat.log 2 (Nat.log 2 Δ + 1) + 1) := by
    have h1 : 9 * m ≤ 9 * m * (Nat.log 2 Γ + 2) := by nlinarith
    have h2 : Nat.log 2 Γ + 2 ≤ 10 * (Nat.log 2 m + Nat.log 2 (Nat.log 2 Δ + 1) + 1) := by omega
    nlinarith
  unfold mainTimeFactor
  calc (candidateBoxCount m Δ + 1) * (candidateBranchFactor m Δ + lkTimeFactor Γ)
      ≤ P ^ (9 * m) * P ^ (501 * m * (Nat.log 2 Γ + 2)) := Nat.mul_le_mul hbox_le hsum_le
    _ = P ^ (9 * m + 501 * m * (Nat.log 2 Γ + 2)) := (pow_add P _ _).symm
    _ ≤ P ^ (5100 * m * (Nat.log 2 m + Nat.log 2 (Nat.log 2 Δ + 1) + 1)) :=
        Nat.pow_le_pow_right (by omega) htot_exp

/-- Real-logarithm form of `mainTimeFactor_le_pow` directly matching
`(m * Δ) ^ (O(m * (log m + log log Δ)))` in `main.tex:559`. -/
theorem mainTimeFactor_le_rpow {m Δ : ℕ} (hm : 1 ≤ m) (hΔ : 2 ≤ Δ) :
    (mainTimeFactor m Δ : ℝ) ≤
      ((m * Δ : ℕ) : ℝ) ^
        (10200 * (m : ℝ) * (Real.logb 2 (m : ℝ) + Real.logb 2 (Real.logb 2 (Δ : ℝ)) + 2)) := by
  have h1 : (mainTimeFactor m Δ : ℝ) ≤
      ((m * Δ : ℕ) : ℝ) ^ (5100 * m * (Nat.log 2 m + Nat.log 2 (Nat.log 2 Δ + 1) + 1)) := by
    exact_mod_cast mainTimeFactor_le_pow hm hΔ
  rw [← Real.rpow_natCast] at h1
  refine h1.trans (Real.rpow_le_rpow_of_exponent_le (by
    have : 2 ≤ m * Δ := by have := Nat.mul_le_mul hm hΔ; omega
    have : (2 : ℝ) ≤ ((m * Δ : ℕ) : ℝ) := by exact_mod_cast this
    linarith) ?_)
  have hlogm : (Nat.log 2 m : ℝ) ≤ Real.logb 2 (m : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by positivity)]
    rw [Real.rpow_natCast]
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlogΔ_ge1 : (1 : ℝ) ≤ Real.logb 2 (Δ : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by positivity), Real.rpow_one]
    exact_mod_cast hΔ
  have hlogΔ_nat : (Nat.log 2 Δ : ℝ) ≤ Real.logb 2 (Δ : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by positivity), Real.rpow_natCast]
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hloglog : (Nat.log 2 (Nat.log 2 Δ + 1) : ℝ) ≤
      Real.logb 2 (Real.logb 2 (Δ : ℝ)) + 1 := by
    have hle1 : (Nat.log 2 (Nat.log 2 Δ + 1) : ℝ) ≤ Real.logb 2 ((Nat.log 2 Δ + 1 : ℕ) : ℝ) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by positivity), Real.rpow_natCast]
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hle2 : ((Nat.log 2 Δ + 1 : ℕ) : ℝ) ≤ 2 * Real.logb 2 (Δ : ℝ) := by
      push_cast; linarith
    have hle3 : Real.logb 2 ((Nat.log 2 Δ + 1 : ℕ) : ℝ) ≤
        Real.logb 2 (2 * Real.logb 2 (Δ : ℝ)) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) hle2
    have hle4 : Real.logb 2 (2 * Real.logb 2 (Δ : ℝ)) =
        1 + Real.logb 2 (Real.logb 2 (Δ : ℝ)) := by
      rw [Real.logb_mul (by norm_num) (by linarith), Real.logb_self_eq_one (by norm_num)]
    linarith
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hlogm_nn : 0 ≤ Real.logb 2 (m : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hm)
  have hloglog_nn : 0 ≤ Real.logb 2 (Real.logb 2 (Δ : ℝ)) :=
    Real.logb_nonneg (by norm_num) hlogΔ_ge1
  push_cast
  nlinarith

end MainAsymptotics

end Papers.arxiv_2409_03681
