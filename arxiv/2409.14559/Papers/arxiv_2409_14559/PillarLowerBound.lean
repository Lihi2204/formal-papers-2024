module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Radoszewski, Wiktor Zuba, "Computing
   String Covers in Sublinear Time", arXiv:2409.14559, https://arxiv.org/abs/2409.14559, DOI:
   https://doi.org/10.1007/978-3-031-72200-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Query.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2409_14559.PillarModel
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

/-!
# PILLAR Model Lower Bound and Remark (Section 5 & §3 of `arXiv:2409.14559`)

This module proves **Theorem `\label{thm:main2}`** (`main.tex:174-182`, proved in Section 5,
`main.tex:433-455`) using the binary de Bruijn sequences, PILLAR query model, and morphism `ϕ`
constructed in `Papers.arxiv_2409_14559.PillarModel`:

* No PILLAR algorithm can decide whether a length-`n` binary string is superprimitive in
  `o(n / log n)` PILLAR operations (`pillar_superprimitive_lower_bound`).
* No PILLAR algorithm can decide whether a given prefix `T[0 .. ℓ)` is a cover of `T` in
  `o(n / log n)` PILLAR operations (`pillar_prefix_cover_lower_bound`).
* Consequently, computing the shortest cover length requires `Ω(n / log n)` PILLAR operations
  (`pillar_shortest_cover_lower_bound`).

It also formalizes the Remark at `main.tex:331-333` (`pillar_longCovers_upper_bound`): given the
dyadic border arithmetic progressions of `T`, finding all long covers uses `O(n / c)` PILLAR
`IPM` operations.

## Main definitions

* `Papers.arxiv_2409_14559.pillarFindOccs`: PILLAR `IPM` window-scanning routine.

## Main results

* `Papers.arxiv_2409_14559.pillar_adversary_indistinguishable`: core adversary theorem on `T_k`.
* `Papers.arxiv_2409_14559.pillar_superprimitive_lower_bound`: **Theorem `\label{thm:main2}`**
  (superprimitivity).
* `Papers.arxiv_2409_14559.pillar_prefix_cover_lower_bound`: **Theorem `\label{thm:main2}`**
  (prefix-cover decision).
* `Papers.arxiv_2409_14559.pillar_shortest_cover_lower_bound`: **Theorem `\label{thm:main2}`**
  consequence for shortest cover (`main.tex:182`).
* `Papers.arxiv_2409_14559.pillar_longCovers_upper_bound`: Remark (`main.tex:331-333`) upper
  bound on PILLAR `IPM` queries for long covers.
-/

public section

namespace Papers.arxiv_2409_14559

open Cslib (FreeM)
open Cslib.FreeM

/-! ## Adversary Touched-Position Analysis -/

/-- Set of positions of `T` touched by a single PILLAR operation `op` when executed on `[T]`
(with long-factor threshold `45 * (k + 1)`). -/
private def touchedByOp (k : ℕ) (T : List Bool) : {ι : Type} → PillarOp ι → Finset ℕ
  | _, .extract _ _ _ => ∅
  | _, .length _ => ∅
  | _, .access S i =>
    if S.idx = 0 ∧ S.l + i < min S.r T.length then {S.l + i} else ∅
  | _, .lcp X Y =>
    if X.idx = 0 ∧ Y.idx = 0 ∧ X.l ≠ Y.l then
      let ℓ := lcp (evalFrag [T] X) (evalFrag [T] Y)
      Finset.Icc X.l (X.l + ℓ) ∪ Finset.Icc Y.l (Y.l + ℓ)
    else ∅
  | _, .lcpr X Y =>
    if X.idx = 0 ∧ Y.idx = 0 ∧ min X.r T.length ≠ min Y.r T.length then
      let ℓ := lcpr (evalFrag [T] X) (evalFrag [T] Y)
      let ex := min X.r T.length
      let ey := min Y.r T.length
      Finset.Icc (ex - (ℓ + 1)) ex ∪ Finset.Icc (ey - (ℓ + 1)) ey
    else ∅
  | _, .ipm X Y =>
    let xlen := (evalFrag [T] X).length
    let ylen := (evalFrag [T] Y).length
    if X.idx = 0 ∧ Y.idx = 0 ∧ 0 < xlen ∧ ylen ≤ 2 * xlen ∧ xlen < 45 * (k + 1) then
      Finset.Ico X.l (min X.r T.length) ∪ Finset.Ico Y.l (min Y.r T.length)
    else ∅

private theorem evalFrag_singleton_zero (T : List Bool) {F : Fragment} (hF : F.idx = 0) :
    evalFrag [T] F = subword T F.l (min F.r T.length) := by
  rw [evalFrag_singleton_of_eq_zero T hF, subword_eq_of_min_length]

/-- Every single PILLAR query on `T_k = pillarMorph B` touches at most `135 * (k + 1)` positions. -/
private theorem card_touchedByOp_le {B : List Bool} {k : ℕ} (hk : 1 ≤ k)
    (hdb : ∀ i j, i + k ≤ B.length → j + k ≤ B.length →
      subword B i (i + k) = subword B j (j + k) → i = j)
    {ι : Type} (op : PillarOp ι) :
    (touchedByOp k (pillarMorph B) op).card ≤ 135 * (k + 1) := by
  set T := pillarMorph B
  cases op with
  | extract _ _ _ => simp [touchedByOp]
  | length _ => simp [touchedByOp]
  | access S i =>
    simp only [touchedByOp]
    split_ifs
    · simp; omega
    · simp
  | lcp X Y =>
    simp only [touchedByOp]
    split_ifs with hcond
    · obtain ⟨hX0, hY0, hne⟩ := hcond
      set ℓ := lcp (evalFrag [T] X) (evalFrag [T] Y)
      have hℓ_lt : ℓ < 15 * (k + 1) - 1 := by
        by_contra hge
        have hspec := lcp_eq_iff.mp (rfl : lcp (evalFrag [T] X) (evalFrag [T] Y) = ℓ)
        have hXeq := evalFrag_singleton_zero T hX0
        have hYeq := evalFrag_singleton_zero T hY0
        have hXlen := length_evalFrag_singleton_zero T hX0
        have hYlen := length_evalFrag_singleton_zero T hY0
        have hXtake : (evalFrag [T] X).take ℓ = subword T X.l (X.l + ℓ) := by
          rw [hXeq]; apply List.ext_getElem
          · rw [List.length_take, length_subword_of_le (Nat.min_le_right _ _),
                length_subword_of_le (by omega)]; omega
          · intro j hj1 hj2
            rw [List.length_take, length_subword_of_le (Nat.min_le_right _ _)] at hj1
            rw [List.getElem_take,
                getElem_subword (by rw [length_subword_of_le (Nat.min_le_right _ _)]; omega),
                getElem_subword (by rw [length_subword_of_le (by omega)]; omega)]
        have hYtake : (evalFrag [T] Y).take ℓ = subword T Y.l (Y.l + ℓ) := by
          rw [hYeq]; apply List.ext_getElem
          · rw [List.length_take, length_subword_of_le (Nat.min_le_right _ _),
                length_subword_of_le (by omega)]; omega
          · intro j hj1 hj2
            rw [List.length_take, length_subword_of_le (Nat.min_le_right _ _)] at hj1
            rw [List.getElem_take,
                getElem_subword (by rw [length_subword_of_le (Nat.min_le_right _ _)]; omega),
                getElem_subword (by rw [length_subword_of_le (by omega)]; omega)]
        have hsub_eq : subword T X.l (X.l + ℓ) = subword T Y.l (Y.l + ℓ) := by
          rw [← hXtake, ← hYtake, hspec.2.2.1]
        have hXr : min X.r T.length ≤ T.length := Nat.min_le_right _ _
        have hYr : min Y.r T.length ≤ T.length := Nat.min_le_right _ _
        have hTeq : T.length = (pillarMorph B).length := rfl
        exact hne (pillarMorph_unique_long_factor hk hdb (by omega) (by omega) (by omega) hsub_eq)
      calc (Finset.Icc X.l (X.l + ℓ) ∪ Finset.Icc Y.l (Y.l + ℓ)).card
          ≤ (Finset.Icc X.l (X.l + ℓ)).card + (Finset.Icc Y.l (Y.l + ℓ)).card :=
            Finset.card_union_le _ _
        _ = (ℓ + 1) + (ℓ + 1) := by simp; omega
        _ ≤ 135 * (k + 1) := by omega
    · simp
  | lcpr X Y =>
    simp only [touchedByOp]
    split_ifs with hcond
    · obtain ⟨hX0, hY0, hne⟩ := hcond
      set ℓ := lcpr (evalFrag [T] X) (evalFrag [T] Y)
      set ex := min X.r T.length
      set ey := min Y.r T.length
      have hℓ_lt : ℓ < 15 * (k + 1) - 1 := by
        by_contra hge
        have hXeq : evalFrag [T] X = subword T X.l ex := evalFrag_singleton_zero T hX0
        have hYeq : evalFrag [T] Y = subword T Y.l ey := evalFrag_singleton_zero T hY0
        have hXlen : (evalFrag [T] X).length = ex - X.l := length_evalFrag_singleton_zero T hX0
        have hYlen : (evalFrag [T] Y).length = ey - Y.l := length_evalFrag_singleton_zero T hY0
        have hspec := (lcp_eq_iff (X := (evalFrag [T] X).reverse)
          (Y := (evalFrag [T] Y).reverse) (k := ℓ)).mp rfl
        have hspec1 : ℓ ≤ (evalFrag [T] X).length := by
          have h := hspec.1; rwa [List.length_reverse] at h
        have hspec2 : ℓ ≤ (evalFrag [T] Y).length := by
          have h := hspec.2.1; rwa [List.length_reverse] at h
        have hsub_eq : subword T (ex - ℓ) ex = subword T (ey - ℓ) ey := by
          apply List.ext_getElem
          · rw [length_subword_of_le (Nat.min_le_right _ _),
                length_subword_of_le (Nat.min_le_right _ _)]; omega
          · intro j hj1 hj2
            rw [length_subword_of_le (Nat.min_le_right _ _)] at hj1
            rw [getElem_subword (by rw [length_subword_of_le (Nat.min_le_right _ _)]; omega),
                getElem_subword (by rw [length_subword_of_le (Nat.min_le_right _ _)]; omega)]
            have hrev := congrArg (fun l : List Bool ↦ l[ℓ - 1 - j]?) hspec.2.2.1
            rw [List.getElem?_eq_getElem (by rw [List.length_take, List.length_reverse]; omega),
                List.getElem?_eq_getElem
                  (by rw [List.length_take, List.length_reverse]; omega)] at hrev
            have hrev' := Option.some.inj hrev
            simp only [List.getElem_take, List.getElem_reverse] at hrev'
            have hx_at :
                (evalFrag [T] X)[(evalFrag [T] X).length - 1 - (ℓ - 1 - j)]'(by omega) =
                  T[ex - ℓ + j]'(by omega) := by
              calc (evalFrag [T] X)[(evalFrag [T] X).length - 1 - (ℓ - 1 - j)]'(by omega)
                  = (subword T X.l ex)[(evalFrag [T] X).length - 1 - (ℓ - 1 - j)]'(by
                      rw [← hXeq]; omega) := by simp [hXeq]
                _ = T[X.l + ((evalFrag [T] X).length - 1 - (ℓ - 1 - j))]'(by omega) :=
                    getElem_subword (by rw [length_subword_of_le (Nat.min_le_right _ _)]; omega)
                _ = T[ex - ℓ + j]'(by omega) := by congr 1; omega
            have hy_at :
                (evalFrag [T] Y)[(evalFrag [T] Y).length - 1 - (ℓ - 1 - j)]'(by omega) =
                  T[ey - ℓ + j]'(by omega) := by
              calc (evalFrag [T] Y)[(evalFrag [T] Y).length - 1 - (ℓ - 1 - j)]'(by omega)
                  = (subword T Y.l ey)[(evalFrag [T] Y).length - 1 - (ℓ - 1 - j)]'(by
                      rw [← hYeq]; omega) := by simp [hYeq]
                _ = T[Y.l + ((evalFrag [T] Y).length - 1 - (ℓ - 1 - j))]'(by omega) :=
                    getElem_subword (by rw [length_subword_of_le (Nat.min_le_right _ _)]; omega)
                _ = T[ey - ℓ + j]'(by omega) := by congr 1; omega
            rw [← hx_at, ← hy_at]; exact hrev'
        have hstart := pillarMorph_unique_long_factor hk hdb (by omega)
          (by omega : (ex - ℓ) + ℓ ≤ T.length) (by omega : (ey - ℓ) + ℓ ≤ T.length)
          (by rwa [show ex - ℓ + ℓ = ex by omega, show ey - ℓ + ℓ = ey by omega])
        exact hne (by omega)
      calc (Finset.Icc (ex - (ℓ + 1)) ex ∪ Finset.Icc (ey - (ℓ + 1)) ey).card
          ≤ (Finset.Icc (ex - (ℓ + 1)) ex).card + (Finset.Icc (ey - (ℓ + 1)) ey).card :=
            Finset.card_union_le _ _
        _ ≤ (ℓ + 2) + (ℓ + 2) := by
            have h1 : (Finset.Icc (ex - (ℓ + 1)) ex).card ≤ ℓ + 2 := by simp; omega
            have h2 : (Finset.Icc (ey - (ℓ + 1)) ey).card ≤ ℓ + 2 := by simp; omega
            omega
        _ ≤ 135 * (k + 1) := by omega
    · simp
  | ipm X Y =>
    simp only [touchedByOp]
    split_ifs with hcond
    · obtain ⟨hX0, hY0, hXpos, hYX, hXlt⟩ := hcond
      have hXlen := length_evalFrag_singleton_zero T hX0
      have hYlen := length_evalFrag_singleton_zero T hY0
      calc (Finset.Ico X.l (min X.r T.length) ∪ Finset.Ico Y.l (min Y.r T.length)).card
          ≤ (Finset.Ico X.l (min X.r T.length)).card +
              (Finset.Ico Y.l (min Y.r T.length)).card := Finset.card_union_le _ _
        _ = (evalFrag [T] X).length + (evalFrag [T] Y).length := by simp [hXlen, hYlen]
        _ ≤ 135 * (k + 1) := by omega
    · simp

/-- If `i` is not in `touchedByOp k (pillarMorph B) op`, then `pillarOracle [flipBit T i] op`
agrees with `pillarOracle [T] op`. -/
private theorem pillarOracle_flipBit_eq_of_not_mem {B : List Bool} {k : ℕ} (hk : 1 ≤ k)
    (hdb : ∀ i j, i + k ≤ B.length → j + k ≤ B.length →
      subword B i (i + k) = subword B j (j + k) → i = j)
    {i : ℕ} (hi : i < (pillarMorph B).length) {ι : Type} (op : PillarOp ι)
    (hnot : i ∉ touchedByOp k (pillarMorph B) op) :
    pillarOracle [flipBit (pillarMorph B) i] op = pillarOracle [pillarMorph B] op := by
  set T := pillarMorph B
  set T' := flipBit T i
  have hT'len : T'.length = T.length := length_flipBit T i
  have hflip_ne : ∀ j (hj : j < T.length), j ≠ i → T'[j]'(by omega) = T[j]'hj :=
    fun j hj hne ↦ getElem_flipBit_ne hj hne
  have heval_len : ∀ F, (evalFrag [T'] F).length = (evalFrag [T] F).length := by
    intro F
    by_cases hidx : F.idx = 0
    · rw [length_evalFrag_singleton_zero T' hidx, length_evalFrag_singleton_zero T hidx, hT'len]
    · rw [evalFrag_singleton_of_ne_zero T' hidx, evalFrag_singleton_of_ne_zero T hidx]
  have heval_eq_of_disj : ∀ F, (F.idx = 0 → i ∉ Finset.Ico F.l (min F.r T.length)) →
      evalFrag [T'] F = evalFrag [T] F := by
    intro F hdisj
    by_cases hidx : F.idx = 0
    · have hdisj' := hdisj hidx
      simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hdisj'
      rw [evalFrag_singleton_of_eq_zero T' hidx, evalFrag_singleton_of_eq_zero T hidx]
      exact subword_ext_of_eq_on hT'len fun j hj1 hj2 ↦ hflip_ne j (by omega) (by omega)
    · rw [evalFrag_singleton_of_ne_zero T' hidx, evalFrag_singleton_of_ne_zero T hidx]
  cases op with
  | extract S l r => rfl
  | length S => exact heval_len S
  | access S j =>
    rw [pillarOracle_access, pillarOracle_access]
    by_cases hidx : S.idx = 0
    · simp only [touchedByOp, hidx, true_and] at hnot
      by_cases hj : S.l + j < min S.r T.length
      · simp only [hj, ↓reduceIte, Finset.mem_singleton] at hnot
        have hlen1 : j < (evalFrag [T] S).length := by
          rw [length_evalFrag_singleton_zero T hidx]; omega
        have hlen2 : j < (evalFrag [T'] S).length := by rw [heval_len]; exact hlen1
        rw [List.getElem?_eq_getElem hlen2, List.getElem?_eq_getElem hlen1]
        congr 1
        rw [getElem_evalFrag_singleton_zero T' hidx hlen2,
          getElem_evalFrag_singleton_zero T hidx hlen1]
        exact hflip_ne (S.l + j) (by omega) (by omega)
      · have hlen1 : (evalFrag [T] S).length ≤ j := by
          rw [length_evalFrag_singleton_zero T hidx]; omega
        have hlen2 : (evalFrag [T'] S).length ≤ j := by rw [heval_len]; exact hlen1
        rw [List.getElem?_eq_none hlen2, List.getElem?_eq_none hlen1]
    · rw [evalFrag_singleton_of_ne_zero T' hidx, evalFrag_singleton_of_ne_zero T hidx]
  | lcp X Y =>
    rw [pillarOracle_lcp, pillarOracle_lcp]
    by_cases h0 : X.idx = 0 ∧ Y.idx = 0
    · obtain ⟨hX0, hY0⟩ := h0
      by_cases hsame : X.l = Y.l
      · have hlcp_same : ∀ U : List Bool, U.length = T.length →
            lcp (evalFrag [U] X) (evalFrag [U] Y) =
              min (evalFrag [U] X).length (evalFrag [U] Y).length := by
          intro U hU
          rw [lcp_eq_iff]
          refine ⟨Nat.min_le_left _ _, Nat.min_le_right _ _, ?_, fun h1 h2 ↦ by omega⟩
          apply List.ext_getElem
          · simp
          · intro j hj1 hj2
            rw [List.getElem_take, List.getElem_take,
              getElem_evalFrag_singleton_zero U hX0, getElem_evalFrag_singleton_zero U hY0]
            simp only [hsame]
        rw [hlcp_same T' hT'len, hlcp_same T rfl, heval_len, heval_len]
      · change i ∉ touchedByOp k T (PillarOp.lcp X Y) at hnot
        have hcond_lcp : X.idx = 0 ∧ Y.idx = 0 ∧ X.l ≠ Y.l := ⟨hX0, hY0, hsame⟩
        rw [touchedByOp, ite_eq_left_iff.mpr (fun h ↦ absurd hcond_lcp h), Finset.mem_union,
          Finset.mem_Icc, Finset.mem_Icc, not_or] at hnot
        set ℓ := lcp (evalFrag [T] X) (evalFrag [T] Y)
        have hspec := lcp_eq_iff.mp (rfl : lcp (evalFrag [T] X) (evalFrag [T] Y) = ℓ)
        rw [lcp_eq_iff]
        refine ⟨by rw [heval_len]; exact hspec.1, by rw [heval_len]; exact hspec.2.1, ?_, ?_⟩
        · have htake_eq : ∀ F : Fragment, F.idx = 0 → ¬ (F.l ≤ i ∧ i ≤ F.l + ℓ) →
              (evalFrag [T'] F).take ℓ = (evalFrag [T] F).take ℓ := by
            intro F hF0 hnotF
            apply List.ext_getElem
            · simp [heval_len]
            · intro j hj1 hj2
              simp only [List.length_take, heval_len, length_evalFrag_singleton_zero T hF0] at hj1
              rw [List.getElem_take, List.getElem_take,
                getElem_evalFrag_singleton_zero T' hF0, getElem_evalFrag_singleton_zero T hF0]
              exact hflip_ne (F.l + j) (by omega) (by omega)
          rw [htake_eq X hX0 hnot.1, htake_eq Y hY0 hnot.2, hspec.2.2.1]
        · intro h1 h2
          rw [heval_len] at h1 h2
          have hne := hspec.2.2.2 h1 h2
          have hXlen := length_evalFrag_singleton_zero T hX0
          have hYlen := length_evalFrag_singleton_zero T hY0
          have hXr : min X.r T.length ≤ T.length := Nat.min_le_right _ _
          have hYr : min Y.r T.length ≤ T.length := Nat.min_le_right _ _
          have hXat : (evalFrag [T'] X)[ℓ]'(by rw [heval_len]; exact h1) =
              (evalFrag [T] X)[ℓ]'h1 := by
            rw [getElem_evalFrag_singleton_zero T' hX0, getElem_evalFrag_singleton_zero T hX0]
            exact hflip_ne (X.l + ℓ) (by omega) (by omega)
          have hYat : (evalFrag [T'] Y)[ℓ]'(by rw [heval_len]; exact h2) =
              (evalFrag [T] Y)[ℓ]'h2 := by
            rw [getElem_evalFrag_singleton_zero T' hY0, getElem_evalFrag_singleton_zero T hY0]
            exact hflip_ne (Y.l + ℓ) (by omega) (by omega)
          rw [hXat, hYat]
          exact hne
    · have hX_or_Y : X.idx ≠ 0 ∨ Y.idx ≠ 0 := by tauto
      rcases hX_or_Y with hX | hY
      · rw [evalFrag_singleton_of_ne_zero T' hX, evalFrag_singleton_of_ne_zero T hX,
          lcp_nil_left, lcp_nil_left]
      · rw [evalFrag_singleton_of_ne_zero T' hY, evalFrag_singleton_of_ne_zero T hY,
          lcp_nil_right, lcp_nil_right]
  | lcpr X Y =>
    rw [pillarOracle_lcpr, pillarOracle_lcpr]
    by_cases h0 : X.idx = 0 ∧ Y.idx = 0
    · obtain ⟨hX0, hY0⟩ := h0
      set ex := min X.r T.length
      set ey := min Y.r T.length
      by_cases hsame : ex = ey
      · have hlcpr_same : ∀ U : List Bool, U.length = T.length →
            lcpr (evalFrag [U] X) (evalFrag [U] Y) =
              min (evalFrag [U] X).length (evalFrag [U] Y).length := by
          intro U hU
          rw [lcpr_eq_iff]
          refine ⟨Nat.min_le_left _ _, Nat.min_le_right _ _, fun j hj ↦ ?_,
            fun h1 h2 ↦ by omega⟩
          rw [getElem_evalFrag_singleton_zero U hX0, getElem_evalFrag_singleton_zero U hY0]
          congr 1
          have hXl := length_evalFrag_singleton_zero U hX0
          have hYl := length_evalFrag_singleton_zero U hY0
          omega
        rw [hlcpr_same T' hT'len, hlcpr_same T rfl, heval_len, heval_len]
      · change i ∉ touchedByOp k T (PillarOp.lcpr X Y) at hnot
        have hcond_lcpr : X.idx = 0 ∧ Y.idx = 0 ∧ min X.r T.length ≠ min Y.r T.length :=
          ⟨hX0, hY0, hsame⟩
        rw [touchedByOp, ite_eq_left_iff.mpr (fun h ↦ absurd hcond_lcpr h), Finset.mem_union,
          Finset.mem_Icc, Finset.mem_Icc, not_or] at hnot
        set ℓ := lcpr (evalFrag [T] X) (evalFrag [T] Y)
        obtain ⟨hspec1, hspec2, hspec_eq, hspec_ne⟩ :=
          lcpr_eq_iff.mp (rfl : lcpr (evalFrag [T] X) (evalFrag [T] Y) = ℓ)
        have hrev_at : ∀ (F : Fragment) (hF0 : F.idx = 0) (j : ℕ)
            (hj : j < (evalFrag [T] F).length), j ≤ ℓ →
            ¬ (min F.r T.length - (ℓ + 1) ≤ i ∧ i ≤ min F.r T.length) →
            (evalFrag [T'] F)[(evalFrag [T'] F).length - 1 - j]'(by rw [heval_len]; omega) =
              (evalFrag [T] F)[(evalFrag [T] F).length - 1 - j]'(by omega) := by
          intro F hF0 j hj hjle hnotF
          have hlenF := length_evalFrag_singleton_zero T hF0
          have hlenF' := length_evalFrag_singleton_zero T' hF0
          rw [getElem_evalFrag_singleton_zero T' hF0, getElem_evalFrag_singleton_zero T hF0]
          calc T'[F.l + ((evalFrag [T'] F).length - 1 - j)]'(by omega)
              = T'[F.l + ((evalFrag [T] F).length - 1 - j)]'(by omega) := by congr 1; omega
            _ = T[F.l + ((evalFrag [T] F).length - 1 - j)]'(by omega) :=
                hflip_ne _ (by omega) (by omega)
        rw [lcpr_eq_iff]
        refine ⟨by rw [heval_len]; exact hspec1, by rw [heval_len]; exact hspec2,
          fun j hj ↦ ?_, fun h1 h2 ↦ ?_⟩
        · rw [hrev_at X hX0 j (by omega) (by omega) hnot.1,
            hrev_at Y hY0 j (by omega) (by omega) hnot.2]
          exact hspec_eq j hj
        · rw [heval_len] at h1 h2
          rw [hrev_at X hX0 ℓ h1 le_rfl hnot.1, hrev_at Y hY0 ℓ h2 le_rfl hnot.2]
          exact hspec_ne h1 h2
    · have hX_or_Y : X.idx ≠ 0 ∨ Y.idx ≠ 0 := by tauto
      rcases hX_or_Y with hX | hY
      · rw [evalFrag_singleton_of_ne_zero T' hX, evalFrag_singleton_of_ne_zero T hX,
          lcpr_nil_left, lcpr_nil_left]
      · rw [evalFrag_singleton_of_ne_zero T' hY, evalFrag_singleton_of_ne_zero T hY,
          lcpr_nil_right, lcpr_nil_right]
  | ipm X Y =>
    rw [pillarOracle_ipm, pillarOracle_ipm]
    by_cases hvalid : X.idx = 0 ∧ Y.idx = 0 ∧ 0 < (evalFrag [T] X).length ∧
        (evalFrag [T] Y).length ≤ 2 * (evalFrag [T] X).length
    · obtain ⟨hX0, hY0, hXpos, hYX⟩ := hvalid
      by_cases hshort : (evalFrag [T] X).length < 45 * (k + 1)
      · simp only [touchedByOp, hX0, hY0, hXpos, hYX, hshort, and_self, ↓reduceIte,
          Finset.mem_union, not_or] at hnot
        rw [heval_eq_of_disj X (fun _ ↦ hnot.1), heval_eq_of_disj Y (fun _ ↦ hnot.2)]
      · have hXbig : 45 * (k + 1) ≤ (evalFrag [T] X).length := by omega
        have hXlen := length_evalFrag_singleton_zero T hX0
        have hYlen := length_evalFrag_singleton_zero T hY0
        have hocc_iff : ∀ p,
            OccursAt (evalFrag [T'] X) (evalFrag [T'] Y) p ↔
              OccursAt (evalFrag [T] X) (evalFrag [T] Y) p := by
          have hchar : ∀ U : List Bool, U.length = T.length →
              (∀ a b L, 15 * (k + 1) - 1 ≤ L → a + L ≤ U.length → b + L ≤ U.length →
                (∀ j < L, a + j ≠ i ∧ b + j ≠ i) →
                subword U a (a + L) = subword U b (b + L) → a = b) →
              ∀ p, OccursAt (evalFrag [U] X) (evalFrag [U] Y) p ↔
                (Y.l + p = X.l ∧ p + (evalFrag [T] X).length ≤ (evalFrag [T] Y).length) := by
            intro U hU huniq p
            have hXU_len : (evalFrag [U] X).length = (evalFrag [T] X).length := by
              rw [length_evalFrag_singleton_zero U hX0, hU, hXlen]
            have hYU_len : (evalFrag [U] Y).length = (evalFrag [T] Y).length := by
              rw [length_evalFrag_singleton_zero U hY0, hU, hYlen]
            constructor
            · intro hocc
              refine ⟨?_, by have := hocc.1; omega⟩
              set M := 15 * (k + 1)
              have h3M : 3 * M ≤ (evalFrag [T] X).length := by omega
              have hgood : ∃ t < 3, ∀ j < M,
                  (Y.l + p + t * M) + j ≠ i ∧ (X.l + t * M) + j ≠ i := by
                by_contra hall
                push Not at hall
                obtain ⟨j0, hj0, h0⟩ := hall 0 (by omega)
                obtain ⟨j1, hj1, h1⟩ := hall 1 (by omega)
                obtain ⟨j2, hj2, h2⟩ := hall 2 (by omega)
                have h0' : Y.l + p + 0 * M + j0 = i ∨ X.l + 0 * M + j0 = i :=
                  if h : Y.l + p + 0 * M + j0 = i then Or.inl h else Or.inr (h0 h)
                have h1' : Y.l + p + 1 * M + j1 = i ∨ X.l + 1 * M + j1 = i :=
                  if h : Y.l + p + 1 * M + j1 = i then Or.inl h else Or.inr (h1 h)
                have h2' : Y.l + p + 2 * M + j2 = i ∨ X.l + 2 * M + j2 = i :=
                  if h : Y.l + p + 2 * M + j2 = i then Or.inl h else Or.inr (h2 h)
                rcases h0' with h0a | h0b <;> rcases h1' with h1a | h1b <;>
                  rcases h2' with h2a | h2b
                all_goals omega
              obtain ⟨t, ht3, htgood⟩ := hgood
              have htM : t * M + M ≤ 3 * M := by
                have ht1 : t + 1 ≤ 3 := by omega
                calc t * M + M = (t + 1) * M := by ring
                  _ ≤ 3 * M := Nat.mul_le_mul_right M ht1
              have hXr : min X.r T.length ≤ T.length := Nat.min_le_right _ _
              have hYr : min Y.r T.length ≤ T.length := Nat.min_le_right _ _
              have hsub_eq : subword U (Y.l + p + t * M) (Y.l + p + t * M + M) =
                  subword U (X.l + t * M) (X.l + t * M + M) := by
                apply List.ext_getElem
                · have := hocc.1
                  rw [length_subword_of_le (by omega), length_subword_of_le (by omega)]; omega
                · intro j hj1 hj2
                  have := hocc.1
                  rw [length_subword_of_le (by omega)] at hj1
                  rw [getElem_subword (by rw [length_subword_of_le (by omega)]; omega),
                      getElem_subword (by rw [length_subword_of_le (by omega)]; omega)]
                  have e := hocc.getElem (j := t * M + j) (by omega)
                  rw [getElem_evalFrag_singleton_zero U hY0,
                    getElem_evalFrag_singleton_zero U hX0] at e
                  calc U[Y.l + p + t * M + j]'(by omega)
                      = U[Y.l + (p + (t * M + j))]'(by omega) := by congr 1; omega
                    _ = U[X.l + (t * M + j)]'(by omega) := e
                    _ = U[X.l + t * M + j]'(by omega) := by congr 1; omega
              have := hocc.1
              have heq_t := huniq (Y.l + p + t * M) (X.l + t * M) M (by omega)
                (by omega) (by omega) htgood hsub_eq
              omega
            · rintro ⟨hp_eq, hple⟩
              rw [occursAt_iff_getElem]
              refine ⟨by omega, fun j hj ↦ ?_⟩
              rw [getElem_evalFrag_singleton_zero U hY0, getElem_evalFrag_singleton_zero U hX0]
              congr 1; omega
          have huniqT' : ∀ a b L, 15 * (k + 1) - 1 ≤ L → a + L ≤ T'.length → b + L ≤ T'.length →
              (∀ j < L, a + j ≠ i ∧ b + j ≠ i) →
              subword T' a (a + L) = subword T' b (b + L) → a = b := by
            intro a b L hL ha hb havoid hsub
            have haT : a + L ≤ T.length := by omega
            have hbT : b + L ≤ T.length := by omega
            apply pillarMorph_unique_long_factor hk hdb hL haT hbT
            apply List.ext_getElem
            · rw [length_subword_of_le haT, length_subword_of_le hbT]; omega
            · intro j hj1 hj2
              rw [length_subword_of_le haT] at hj1
              rw [getElem_subword (by rw [length_subword_of_le haT]; omega),
                  getElem_subword (by rw [length_subword_of_le hbT]; omega)]
              have hget : (subword T' a (a + L))[j]'(by rw [length_subword_of_le ha]; omega) =
                  (subword T' b (b + L))[j]'(by rw [length_subword_of_le hb]; omega) := by
                simp [hsub]
              rw [getElem_subword (by rw [length_subword_of_le ha]; omega),
                  getElem_subword (by rw [length_subword_of_le hb]; omega),
                  hflip_ne (a + j) (by omega) (havoid j (by omega)).1,
                  hflip_ne (b + j) (by omega) (havoid j (by omega)).2] at hget
              exact hget
          have huniqT : ∀ a b L, 15 * (k + 1) - 1 ≤ L → a + L ≤ T.length → b + L ≤ T.length →
              (∀ j < L, a + j ≠ i ∧ b + j ≠ i) →
              subword T a (a + L) = subword T b (b + L) → a = b :=
            fun a b L hL ha hb _ hsub ↦ pillarMorph_unique_long_factor hk hdb hL ha hb hsub
          intro p
          rw [hchar T' hT'len huniqT' p, hchar T rfl huniqT p]
        exact ipmAnswer_eq_of_occursAt_iff (heval_len X) (heval_len Y) hocc_iff
    · by_cases h0 : X.idx = 0 ∧ Y.idx = 0
      · rcases Nat.eq_zero_or_pos (evalFrag [T] X).length with hlen0 | hlenpos
        · have hlen0' : (evalFrag [T'] X).length = 0 := by rw [heval_len, hlen0]
          rw [ipmAnswer_eq_none_of_invalid (Or.inl hlen0'),
            ipmAnswer_eq_none_of_invalid (Or.inl hlen0)]
        · have hgt : 2 * (evalFrag [T] X).length < (evalFrag [T] Y).length := by omega
          have hgt' : 2 * (evalFrag [T'] X).length < (evalFrag [T'] Y).length := by
            rw [heval_len, heval_len]; exact hgt
          rw [ipmAnswer_eq_none_of_invalid (Or.inr (Or.inl hgt')),
            ipmAnswer_eq_none_of_invalid (Or.inr (Or.inl hgt))]
      · have hX_or_Y : X.idx ≠ 0 ∨ Y.idx ≠ 0 := by tauto
        rcases hX_or_Y with hX | hY
        · rw [evalFrag_singleton_of_ne_zero T' hX, evalFrag_singleton_of_ne_zero T hX,
            ipmAnswer_nil_left, ipmAnswer_nil_left]
        · rw [evalFrag_singleton_of_ne_zero T' hY, evalFrag_singleton_of_ne_zero T hY,
            ipmAnswer_nil_right, ipmAnswer_nil_right]

/-- Accumulate all positions touched along the trace of `p : FreeM PillarOp α` on `[T]`. -/
private def touchedSet {α : Type} (k : ℕ) (T : List Bool) : FreeM PillarOp α → Finset ℕ
  | .pure _ => ∅
  | .liftBind op cont =>
    touchedByOp k T op ∪ touchedSet k T (cont (pillarOracle [T] op))

private theorem card_touchedSet_le {α : Type} {B : List Bool} {k : ℕ} (hk : 1 ≤ k)
    (hdb : ∀ i j, i + k ≤ B.length → j + k ≤ B.length →
      subword B i (i + k) = subword B j (j + k) → i = j)
    (p : FreeM PillarOp α) :
    (touchedSet k (pillarMorph B) p).card ≤
      135 * (k + 1) * p.countQueries (pillarOracle [pillarMorph B]) := by
  induction p with
  | pure a =>
    change (∅ : Finset ℕ).card ≤ _
    simp
  | lift_bind op cont ih =>
    change (touchedByOp k (pillarMorph B) op ∪
        touchedSet k (pillarMorph B) (cont (pillarOracle [pillarMorph B] op))).card ≤
      135 * (k + 1) *
        (1 + (cont (pillarOracle [pillarMorph B] op)).countQueries (pillarOracle [pillarMorph B]))
    have h1 := card_touchedByOp_le hk hdb op
    have h2 := ih (pillarOracle [pillarMorph B] op)
    calc (touchedByOp k (pillarMorph B) op ∪
            touchedSet k (pillarMorph B) (cont (pillarOracle [pillarMorph B] op))).card
        ≤ (touchedByOp k (pillarMorph B) op).card +
            (touchedSet k (pillarMorph B) (cont (pillarOracle [pillarMorph B] op))).card :=
          Finset.card_union_le _ _
      _ ≤ 135 * (k + 1) +
            135 * (k + 1) * (cont (pillarOracle [pillarMorph B] op)).countQueries
              (pillarOracle [pillarMorph B]) := Nat.add_le_add h1 h2
      _ = 135 * (k + 1) *
            (1 + (cont (pillarOracle [pillarMorph B] op)).countQueries
              (pillarOracle [pillarMorph B])) := by ring

private theorem eval_flipBit_eq_of_not_mem {α : Type} {B : List Bool} {k : ℕ} (hk : 1 ≤ k)
    (hdb : ∀ i j, i + k ≤ B.length → j + k ≤ B.length →
      subword B i (i + k) = subword B j (j + k) → i = j)
    {i : ℕ} (hi : i < (pillarMorph B).length) (p : FreeM PillarOp α)
    (hnot : i ∉ touchedSet k (pillarMorph B) p) :
    p.eval (pillarOracle [flipBit (pillarMorph B) i]) = p.eval (pillarOracle [pillarMorph B]) := by
  induction p with
  | pure a => rfl
  | lift_bind op cont ih =>
    change i ∉ touchedByOp k (pillarMorph B) op ∪
      touchedSet k (pillarMorph B) (cont (pillarOracle [pillarMorph B] op)) at hnot
    rw [Finset.mem_union, not_or] at hnot
    have hop := pillarOracle_flipBit_eq_of_not_mem hk hdb hi op hnot.1
    change (FreeM.lift op >>= cont).eval (pillarOracle [flipBit (pillarMorph B) i]) =
      (FreeM.lift op >>= cont).eval (pillarOracle [pillarMorph B])
    rw [eval_liftBind, eval_liftBind, hop]
    exact ih (pillarOracle [pillarMorph B] op) hnot.2

/-- Core adversarial indistinguishability lemma (`main.tex:436, 453-455`): for every `k ≥ 1` there
exists a binary string `T_k` of length `n_k = 15 * (2^k + k - 1)` covered by `aba` (`T_k[0..3)`)
such that for any PILLAR program `p : FreeM PillarOp α` making `q` queries on `T_k` with
`135 * (k + 1) * q < n_k`, there exists a superprimitive string `T'` of the same length `n_k` on
which `p` returns the exact same output. -/
theorem pillar_adversary_indistinguishable {α : Type} {k : ℕ} (hk : 1 ≤ k) :
    ∃ T : List Bool, T.length = 15 * (2 ^ k + k - 1) ∧
      IsCover (T.take 3) T ∧ ¬ IsSuperprimitive T ∧
      ∀ (p : FreeM PillarOp α),
        135 * (k + 1) * p.countQueries (pillarOracle [T]) < T.length →
        ∃ T' : List Bool, T'.length = T.length ∧
          IsSuperprimitive T' ∧ ¬ IsCover (T'.take 3) T' ∧
          p.eval (pillarOracle [T']) = p.eval (pillarOracle [T]) := by
  obtain ⟨B, hB_len, hdb⟩ := exists_binary_deBruijn hk
  have h2k : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  have hB2 : 2 ≤ B.length := by omega
  set T := pillarMorph B
  have hTlen : T.length = 15 * (2 ^ k + k - 1) := by rw [length_pillarMorph, hB_len]
  have hT_take3 : T.take 3 = [true, false, true] := by
    have hchars : ∀ b : Bool, (pillarMorphBit b).take 3 = [true, false, true] := by decide
    apply List.ext_getElem
    · rw [List.length_take_of_le (by omega)]; rfl
    · intro j hj1 hj2
      simp only [List.length_cons, List.length_nil] at hj2
      rw [List.getElem_take, getElem_pillarMorph]
      have hdiv : j / 15 = 0 := Nat.div_eq_of_lt (by omega)
      have hmod : j % 15 = j := Nat.mod_eq_of_lt (by omega)
      simp only [hdiv, hmod]
      have htake := congrArg (fun l : List Bool ↦ l[j]?) (hchars (B[0]'(by omega)))
      rw [List.getElem?_eq_getElem (by simp; omega),
          List.getElem?_eq_getElem (show j < [true, false, true].length by simp; omega)] at htake
      have htake' := Option.some.inj htake
      rwa [List.getElem_take] at htake'
  have hT_cov : IsCover (T.take 3) T := by
    rw [hT_take3]; exact pillarMorph_isCover_aba B
  have hT_not_sp : ¬ IsSuperprimitive T := fun hsp ↦
    hsp (T.take 3) ⟨hT_cov, by rw [List.length_take_of_le (by omega)]; omega⟩
  refine ⟨T, hTlen, hT_cov, hT_not_sp, fun p hq ↦ ?_⟩
  have hcard_lt : (touchedSet k T p).card < (Finset.range T.length).card := by
    rw [Finset.card_range]
    exact (card_touchedSet_le hk hdb p).trans_lt hq
  have hex_i : ∃ i ∈ Finset.range T.length, i ∉ touchedSet k T p := by
    by_contra hall
    push Not at hall
    have hsub : Finset.range T.length ⊆ touchedSet k T p := fun x hx ↦ hall x hx
    have := Finset.card_le_card hsub
    omega
  obtain ⟨i, hi_mem, hi_not⟩ := hex_i
  have hi : i < T.length := Finset.mem_range.mp hi_mem
  set T' := flipBit T i
  have hT'len : T'.length = T.length := length_flipBit T i
  have hT'_sp : IsSuperprimitive T' := pillarMorph_flip_superprimitive hB2 hi
  have hT'_not_cov : ¬ IsCover (T'.take 3) T' := fun hc ↦
    hT'_sp (T'.take 3) ⟨hc, by rw [List.length_take_of_le (by omega)]; omega⟩
  exact ⟨T', hT'len, hT'_sp, hT'_not_cov, eval_flipBit_eq_of_not_mem hk hdb hi p hi_not⟩

/-- Quantitative helper: for every `k ≥ 2`, `n_k = 15 * (2^k + k - 1)` satisfies
`n_k / (540 * Real.log n_k) < n_k / (135 * (k + 1))`. -/
private theorem pillar_const_ineq {k : ℕ} (hk : 2 ≤ k) :
    ((15 * (2 ^ k + k - 1) : ℕ) : ℝ) / (540 * Real.log ((15 * (2 ^ k + k - 1) : ℕ) : ℝ)) <
      ((15 * (2 ^ k + k - 1) : ℕ) : ℝ) / (135 * ((k + 1 : ℕ) : ℝ)) := by
  set n : ℕ := 15 * (2 ^ k + k - 1)
  have h2k : 4 ≤ 2 ^ k := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hpow_le : (2 : ℝ) ^ (k + 1) ≤ (n : ℝ) := by
    have hnat : 2 ^ (k + 1) ≤ n := by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    exact_mod_cast hnat
  have hlog_ge : ((k + 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    have h1 : Real.log ((2 : ℝ) ^ (k + 1)) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) hpow_le
    rwa [Real.log_pow] at h1
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  have hk_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  have hden_lt : (135 * ((k + 1 : ℕ) : ℝ)) < 540 * Real.log (n : ℝ) := by
    have h1 : ((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) < ((k + 1 : ℕ) : ℝ) * Real.log 2 :=
      mul_lt_mul_of_pos_left hlog2 hk_pos
    linarith
  have h135_pos : (0 : ℝ) < 135 * ((k + 1 : ℕ) : ℝ) := by positivity
  exact div_lt_div_of_pos_left hn_pos h135_pos hden_lt

/-- **Theorem `\label{thm:main2}` (Part 1 — Superprimitivity)** (`main.tex:174-180`):
There is no PILLAR algorithm that decides whether a length-`n` binary string is superprimitive using
`o(n / log n)` PILLAR operations. -/
theorem pillar_superprimitive_lower_bound (alg : ℕ → FreeM PillarOp Bool)
    (hcorrect : ∀ (T : List Bool), 0 < T.length →
      (alg T.length).eval (pillarOracle [T]) = decide (IsSuperprimitive T)) :
    ∀ N : ℕ, ∃ n ≥ N, ∃ T : List Bool, T.length = n ∧
      (n : ℝ) / (540 * Real.log (n : ℝ)) ≤
        ((alg n).countQueries (pillarOracle [T]) : ℝ) := by
  intro N
  set k := max 2 N
  have hk2 : 2 ≤ k := le_max_left 2 N
  obtain ⟨T, hTlen, _, hT_not_sp, hadv⟩ :=
    pillar_adversary_indistinguishable (α := Bool) (k := k) (by omega)
  have h2k : k ≤ 2 ^ k := Nat.le_of_lt Nat.lt_two_pow_self
  have hn_ge : N ≤ T.length := by
    have : N ≤ k := le_max_right 2 N
    omega
  refine ⟨T.length, hn_ge, T, rfl, ?_⟩
  by_contra hlt
  push Not at hlt
  have hineq := pillar_const_ineq hk2
  have hlt2 : ((alg T.length).countQueries (pillarOracle [T]) : ℝ) <
      (T.length : ℝ) / (135 * (k + 1 : ℕ)) := by
    rw [hTlen] at hlt ⊢
    exact hlt.trans hineq
  have hnat_lt : 135 * (k + 1) * (alg T.length).countQueries (pillarOracle [T]) < T.length := by
    have hpos : (0 : ℝ) < (135 * (k + 1 : ℕ) : ℝ) := by positivity
    have hmul : ((alg T.length).countQueries (pillarOracle [T]) : ℝ) *
        (135 * (k + 1 : ℕ) : ℝ) < (T.length : ℝ) := (lt_div_iff₀ hpos).mp hlt2
    have hcast : ((135 * (k + 1) * (alg T.length).countQueries (pillarOracle [T]) : ℕ) : ℝ) <
        (T.length : ℝ) := by
      push_cast at hmul ⊢; linarith
    exact_mod_cast hcast
  obtain ⟨T', hT'len, hT'_sp, _, heval⟩ := hadv (alg T.length) hnat_lt
  have h1 := hcorrect T (by omega)
  have h2 := hcorrect T' (by omega)
  rw [hT'len] at h2
  rw [h2, h1] at heval
  simp [hT'_sp, hT_not_sp] at heval

/-- **Theorem `\label{thm:main2}` (Part 2 — Testing a Given Prefix Cover)** (`main.tex:174-180`):
There is no PILLAR algorithm that, given a length-`n` binary string `T` and a prefix length
`ℓ ∈ [1 .. n]`, decides whether `T[0 .. ℓ)` covers `T` using `o(n / log n)` PILLAR operations. -/
theorem pillar_prefix_cover_lower_bound (alg : ℕ → ℕ → FreeM PillarOp Bool)
    (hcorrect : ∀ (T : List Bool) (ℓ : ℕ), 1 ≤ ℓ → ℓ ≤ T.length →
      (alg T.length ℓ).eval (pillarOracle [T]) = decide (IsCover (T.take ℓ) T)) :
    ∀ N : ℕ, ∃ n ≥ N, ∃ T : List Bool, T.length = n ∧ ∃ ℓ, 1 ≤ ℓ ∧ ℓ ≤ n ∧
      (n : ℝ) / (540 * Real.log (n : ℝ)) ≤
        ((alg n ℓ).countQueries (pillarOracle [T]) : ℝ) := by
  intro N
  set k := max 2 N
  have hk2 : 2 ≤ k := le_max_left 2 N
  obtain ⟨T, hTlen, hT_cov, _, hadv⟩ :=
    pillar_adversary_indistinguishable (α := Bool) (k := k) (by omega)
  have h2k : k ≤ 2 ^ k := Nat.le_of_lt Nat.lt_two_pow_self
  have hn_ge : N ≤ T.length := by
    have : N ≤ k := le_max_right 2 N
    omega
  refine ⟨T.length, hn_ge, T, rfl, 3, by omega, by omega, ?_⟩
  by_contra hlt
  push Not at hlt
  have hineq := pillar_const_ineq hk2
  have hlt2 : ((alg T.length 3).countQueries (pillarOracle [T]) : ℝ) <
      (T.length : ℝ) / (135 * (k + 1 : ℕ)) := by
    rw [hTlen] at hlt ⊢
    exact hlt.trans hineq
  have hnat_lt : 135 * (k + 1) * (alg T.length 3).countQueries (pillarOracle [T]) < T.length := by
    have hpos : (0 : ℝ) < (135 * (k + 1 : ℕ) : ℝ) := by positivity
    have hmul : ((alg T.length 3).countQueries (pillarOracle [T]) : ℝ) *
        (135 * (k + 1 : ℕ) : ℝ) < (T.length : ℝ) := (lt_div_iff₀ hpos).mp hlt2
    have hcast : ((135 * (k + 1) * (alg T.length 3).countQueries (pillarOracle [T]) : ℕ) : ℝ) <
        (T.length : ℝ) := by
      push_cast at hmul ⊢; linarith
    exact_mod_cast hcast
  obtain ⟨T', hT'len, _, hT'_not_cov, heval⟩ := hadv (alg T.length 3) hnat_lt
  have h1 := hcorrect T 3 (by omega) (by omega)
  have h2 := hcorrect T' 3 (by omega) (by omega)
  rw [hT'len] at h2
  rw [h2, h1] at heval
  simp [hT_cov, hT'_not_cov] at heval

/-- Consequence of **Theorem `\label{thm:main2}`** (`main.tex:182`): computing the shortest cover
length `shortestCoverLen T` requires `Ω(n / log n)` PILLAR operations. -/
theorem pillar_shortest_cover_lower_bound (alg : ℕ → FreeM PillarOp ℕ)
    (hcorrect : ∀ (T : List Bool), 0 < T.length →
      (alg T.length).eval (pillarOracle [T]) = shortestCoverLen T) :
    ∀ N : ℕ, ∃ n ≥ N, ∃ T : List Bool, T.length = n ∧
      (n : ℝ) / (540 * Real.log (n : ℝ)) ≤
        ((alg n).countQueries (pillarOracle [T]) : ℝ) := by
  let decAlg : ℕ → FreeM PillarOp Bool := fun n ↦ (fun c ↦ decide (c = n)) <$> alg n
  have hdec : ∀ (T : List Bool), 0 < T.length →
      (decAlg T.length).eval (pillarOracle [T]) = decide (IsSuperprimitive T) := by
    intro T hT
    simp only [decAlg, eval_map, hcorrect T hT, isSuperprimitive_iff_shortestCoverLen_eq hT]
  intro N
  obtain ⟨n, hn, T, hTn, hq⟩ := pillar_superprimitive_lower_bound decAlg hdec N
  refine ⟨n, hn, T, hTn, ?_⟩
  simpa [decAlg, countQueries_map] using hq

/-! ## Remark (`main.tex:331-333`): `O(n / c)` PILLAR Operations for Long Covers -/

/-- Auxiliary window-scanning loop for `pillarFindOccs`: issues PILLAR `IPM` queries for prefix
`T[0 .. len)` across `w` windows `[w' * len, min n (w' * len + 2 * len - 1))`. -/
@[expose] def pillarFindOccs.go (n len : ℕ) :
    ℕ → List (ℕ × ArithProg) → FreeM PillarOp (List (ℕ × ArithProg))
  | 0, acc => pure acc
  | w' + 1, acc =>
    let start := w' * len
    let X : Fragment := ⟨0, 0, len⟩
    let Y : Fragment := ⟨0, start, min n (start + 2 * len - 1)⟩
    FreeM.lift (PillarOp.ipm X Y) >>= fun res ↦
      match res with
      | none => pillarFindOccs.go n len w' acc
      | some ap => pillarFindOccs.go n len w' ((start, ap) :: acc)

/-- Query occurrences of prefix `T[0 .. len)` across all length-`(2 * len - 1)` windows starting
at multiples of `len` using PILLAR `IPM` queries (`main.tex:314, 331-333`). -/
@[expose] def pillarFindOccs (n len : ℕ) : FreeM PillarOp (List (ℕ × ArithProg)) :=
  pillarFindOccs.go n len (n / len + 1) []

private theorem countQueries_pillarFindOccs_go (n len w : ℕ) (acc : List (ℕ × ArithProg))
    (oracle : {ι : Type} → PillarOp ι → ι) :
    (pillarFindOccs.go n len w acc).countQueries oracle = w := by
  induction w generalizing acc with
  | zero => simp [pillarFindOccs.go, countQueries_pure]
  | succ w ih =>
    simp only [pillarFindOccs.go, countQueries_liftBind]
    cases oracle (PillarOp.ipm ⟨0, 0, len⟩ ⟨0, w * len, min n (w * len + 2 * len - 1)⟩) <;>
      simp [ih] <;> omega

theorem countQueries_pillarFindOccs (n len : ℕ) (oracle : {ι : Type} → PillarOp ι → ι) :
    (pillarFindOccs n len).countQueries oracle = n / len + 1 :=
  countQueries_pillarFindOccs_go n len (n / len + 1) [] oracle

/-- Correctness of `pillarFindOccs`: expanding the returned arithmetic progressions yields the exact
set of occurrences of `T[0 .. len)` in `T` (`main.tex:314`). -/
theorem pillarFindOccs_covers_iff {T : List Bool} {len : ℕ}
    (hlen : 1 ≤ len) (hle : len ≤ T.length) :
    ∀ p, p ∈ ((pillarFindOccs T.length len).eval (pillarOracle [T])).flatMap
      (fun ⟨s, ap⟩ ↦ (List.range ap.count).map fun t ↦ s + ap.start + t * ap.step) ↔
      OccursAt (T.take len) T p := by
  have hgo : ∀ w acc,
      (∀ p, p ∈ ((pillarFindOccs.go T.length len w acc).eval (pillarOracle [T])).flatMap
        (fun ⟨s, ap⟩ ↦ (List.range ap.count).map fun t ↦ s + ap.start + t * ap.step) ↔
        (p ∈ acc.flatMap
          (fun ⟨s, ap⟩ ↦ (List.range ap.count).map fun t ↦ s + ap.start + t * ap.step) ∨
         (p < w * len ∧ OccursAt (T.take len) T p))) := by
    intro w
    induction w with
    | zero =>
      intro acc p
      simp [pillarFindOccs.go]
    | succ w ih =>
      intro acc p
      simp only [pillarFindOccs.go, eval_liftBind]
      set X : Fragment := ⟨0, 0, len⟩
      set Y : Fragment := ⟨0, w * len, min T.length (w * len + 2 * len - 1)⟩
      have hXeq : evalFrag [T] X = T.take len := by
        rw [evalFrag_singleton_of_eq_zero T rfl, subword_zero]
      have hYeq : evalFrag [T] Y = subword T (w * len) (min T.length (w * len + 2 * len - 1)) := by
        rw [evalFrag_singleton_zero T rfl]
        congr 1; exact Nat.min_eq_left (Nat.min_le_left _ _)
      have hXlen : (evalFrag [T] X).length = len := by rw [hXeq, List.length_take_of_le hle]
      have hYlen : (evalFrag [T] Y).length ≤ 2 * len := by
        rw [hYeq, length_subword_of_le (Nat.min_le_left _ _)]; omega
      have hspec := ipmAnswer_spec (X := evalFrag [T] X) (Y := evalFrag [T] Y)
        (by omega) (by omega)
      have hocc_win : ∀ q, OccursAt (evalFrag [T] X) (evalFrag [T] Y) q ↔
          q < len ∧ OccursAt (T.take len) T (w * len + q) := by
        intro q
        rw [hXeq, hYeq, occursAt_iff_getElem, occursAt_iff_getElem]
        have hYsub_len : (subword T (w * len) (min T.length (w * len + 2 * len - 1))).length =
            min T.length (w * len + 2 * len - 1) - w * len :=
          length_subword_of_le (Nat.min_le_left _ _)
        have hTlen_take : (T.take len).length = len := List.length_take_of_le hle
        constructor
        · rintro ⟨hq1, hq2⟩
          rw [hYsub_len, hTlen_take] at hq1
          refine ⟨by omega, by rw [hTlen_take]; omega, fun j hj ↦ ?_⟩
          have e := hq2 j hj
          rw [hTlen_take] at hj
          rw [getElem_subword (by rw [hYsub_len]; omega)] at e
          calc T[w * len + q + j]'(by omega)
              = T[w * len + (q + j)]'(by omega) := by congr 1; omega
            _ = (T.take len)[j]'(by rw [hTlen_take]; exact hj) := e
        · rintro ⟨hq1, hq2, hq3⟩
          rw [hTlen_take] at hq2
          refine ⟨by rw [hYsub_len, hTlen_take]; omega, fun j hj ↦ ?_⟩
          have hj' : j < len := by rwa [hTlen_take] at hj
          rw [getElem_subword (by rw [hYsub_len]; omega)]
          calc T[w * len + (q + j)]'(by omega)
              = T[w * len + q + j]'(by omega) := by congr 1; omega
            _ = (T.take len)[j]'hj := hq3 j hj
      change p ∈ ((match ipmAnswer (evalFrag [T] X) (evalFrag [T] Y) with
        | none => pillarFindOccs.go T.length len w acc
        | some ap => pillarFindOccs.go T.length len w ((w * len, ap) :: acc)).eval
          (pillarOracle [T])).flatMap _ ↔ _
      cases hres : ipmAnswer (evalFrag [T] X) (evalFrag [T] Y) with
      | none =>
        rw [hres] at hspec
        rw [ih acc p]
        constructor
        · rintro (hacc | ⟨hpw, hocc⟩)
          · left; exact hacc
          · right
            have hle_w : w * len ≤ (w + 1) * len := Nat.mul_le_mul_right len (by omega)
            exact ⟨by omega, hocc⟩
        · rintro (hacc | ⟨hpw, hocc⟩)
          · left; exact hacc
          · right
            by_cases hlt : p < w * len
            · exact ⟨hlt, hocc⟩
            · exfalso
              have hq : p - w * len < len := by
                have : (w + 1) * len = w * len + len := by ring
                omega
              have hocc' : OccursAt (T.take len) T (w * len + (p - w * len)) := by
                rwa [show w * len + (p - w * len) = p by omega]
              exact hspec (p - w * len) ((hocc_win _).mpr ⟨hq, hocc'⟩)
      | some ap =>
        rw [hres] at hspec
        rw [ih ((w * len, ap) :: acc) p]
        simp only [List.flatMap_cons, List.mem_append, List.mem_map, List.mem_range]
        constructor
        · rintro ((⟨t, ht, rfl⟩ | hacc) | ⟨hpw, hocc⟩)
          · have hmem_ap : ap.start + t * ap.step ∈ ap.toFinset := by
              rw [ArithProg.mem_toFinset]; exact ⟨t, ht, rfl⟩
            have hocc := (hocc_win _).mp ((hspec _).mp hmem_ap)
            have hmul : (w + 1) * len = w * len + len := by ring
            right
            refine ⟨by omega, ?_⟩
            simpa [Nat.add_assoc] using hocc.2
          · left; exact hacc
          · right
            have hle_w : w * len ≤ (w + 1) * len := Nat.mul_le_mul_right len (by omega)
            exact ⟨by omega, hocc⟩
        · rintro (hacc | ⟨hpw, hocc⟩)
          · left; right; exact hacc
          · by_cases hlt : p < w * len
            · right; exact ⟨hlt, hocc⟩
            · left; left
              have hmul : (w + 1) * len = w * len + len := by ring
              have hq : p - w * len < len := by omega
              have hocc' : OccursAt (T.take len) T (w * len + (p - w * len)) := by
                rwa [show w * len + (p - w * len) = p by omega]
              have hmem_ap := (hspec (p - w * len)).mpr ((hocc_win _).mpr ⟨hq, hocc'⟩)
              rw [ArithProg.mem_toFinset] at hmem_ap
              obtain ⟨t, ht, hteq⟩ := hmem_ap
              exact ⟨t, ht, by omega⟩
  intro p
  have h := hgo (T.length / len + 1) [] p
  rw [List.flatMap_nil] at h
  simp only [List.not_mem_nil, false_or] at h
  change p ∈ ((pillarFindOccs.go T.length len (T.length / len + 1) []).eval
      (pillarOracle [T])).flatMap _ ↔ _
  rw [h]
  constructor
  · exact And.right
  · intro hocc
    refine ⟨?_, hocc⟩
    have := hocc.1
    rw [List.length_take_of_le hle] at this
    have := Nat.lt_mul_div_succ T.length hlen
    rw [Nat.mul_comm] at this
    omega

/-- **Remark (`main.tex:331-333`)**: Given the dyadic border arithmetic progressions `Γ_i` of `T`
whose lengths exceed `c ≥ 1` (at most two candidate borders per dyadic interval `[2^j, 2^(j+1))`),
computing `LCovers(T)` via `pillarFindOccs` uses at most `8 * n / c + 2 * (Nat.log 2 n + 1)`
PILLAR `IPM` operations (`O(n / c)`). -/
theorem pillar_longCovers_upper_bound {n c : ℕ} (hc : 1 ≤ c)
    (lens : List ℕ)
    (hdyadic : ∀ j, (lens.filter fun ℓ ↦ 2 ^ j ≤ ℓ ∧ ℓ < 2 ^ (j + 1)).length ≤ 2)
    (hge : ∀ ℓ ∈ lens, c < ℓ) (hle : ∀ ℓ ∈ lens, ℓ ≤ n) :
    (lens.map fun ℓ ↦ (pillarFindOccs n ℓ).countQueries (pillarOracle [])).sum ≤
      8 * n / c + 2 * (Nat.log 2 n + 1) := by
  have hsum_eq : (lens.map fun ℓ ↦ (pillarFindOccs n ℓ).countQueries (pillarOracle [])).sum =
      (lens.map fun ℓ ↦ n / ℓ).sum + lens.length := by
    have haux : ∀ L : List ℕ,
        (L.map fun ℓ ↦ (pillarFindOccs n ℓ).countQueries (pillarOracle [])).sum =
          (L.map fun ℓ ↦ n / ℓ).sum + L.length := by
      intro L
      induction L with
      | nil => simp
      | cons a tl ih =>
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.length_cons,
          ih, countQueries_pillarFindOccs]
        omega
    exact haux lens
  rw [hsum_eq]
  set j0 := Nat.log 2 c
  set j1 := Nat.log 2 n
  have h1 : ∀ a ∈ lens, ∃ j ∈ Finset.Icc j0 j1, 2 ^ j ≤ a ∧ a < 2 ^ (j + 1) := fun a ha ↦
    ⟨Nat.log 2 a, Finset.mem_Icc.mpr ⟨Nat.log_mono_right (hge a ha).le,
      Nat.log_mono_right (hle a ha)⟩, Nat.pow_log_le_self 2 (by have := hge a ha; omega),
      Nat.lt_pow_succ_log_self (by omega) a⟩
  have hpart_len : lens.length ≤ ∑ j ∈ Finset.Icc j0 j1,
      (lens.filter fun ℓ ↦ 2 ^ j ≤ ℓ ∧ ℓ < 2 ^ (j + 1)).length := by
    have hfold : ∀ (L : List ℕ),
        (∀ a ∈ L, ∃ j ∈ Finset.Icc j0 j1, 2 ^ j ≤ a ∧ a < 2 ^ (j + 1)) →
        L.length ≤ ∑ j ∈ Finset.Icc j0 j1,
          (L.filter fun ℓ ↦ 2 ^ j ≤ ℓ ∧ ℓ < 2 ^ (j + 1)).length := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons a tl ih =>
        intro hall
        obtain ⟨ja, hja, hja1, hja2⟩ := hall a (List.mem_cons_self ..)
        have htl := ih fun x hx ↦ hall x (List.mem_cons_of_mem _ hx)
        have hstep : ∑ j ∈ Finset.Icc j0 j1,
            ((a :: tl).filter fun ℓ ↦ 2 ^ j ≤ ℓ ∧ ℓ < 2 ^ (j + 1)).length =
            (∑ j ∈ Finset.Icc j0 j1,
              (tl.filter fun ℓ ↦ 2 ^ j ≤ ℓ ∧ ℓ < 2 ^ (j + 1)).length) +
            ∑ j ∈ Finset.Icc j0 j1, if 2 ^ j ≤ a ∧ a < 2 ^ (j + 1) then 1 else 0 := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro j _
          by_cases h : 2 ^ j ≤ a ∧ a < 2 ^ (j + 1)
          · simp [h]
          · simp [h]
        have hge1 : 1 ≤ ∑ j ∈ Finset.Icc j0 j1,
            if 2 ^ j ≤ a ∧ a < 2 ^ (j + 1) then 1 else 0 := by
          calc 1 = if 2 ^ ja ≤ a ∧ a < 2 ^ (ja + 1) then 1 else 0 := by simp [hja1, hja2]
            _ ≤ _ := Finset.single_le_sum
                (f := fun j ↦ if 2 ^ j ≤ a ∧ a < 2 ^ (j + 1) then 1 else 0)
                (fun _ _ ↦ by split_ifs <;> omega) hja
        simp only [List.length_cons]
        omega
    exact hfold lens h1
  have hlen_bound : lens.length ≤ 2 * (j1 + 1) := by
    calc lens.length
        ≤ ∑ j ∈ Finset.Icc j0 j1, (lens.filter fun ℓ ↦ 2 ^ j ≤ ℓ ∧ ℓ < 2 ^ (j + 1)).length :=
          hpart_len
      _ ≤ ∑ _j ∈ Finset.Icc j0 j1, 2 := Finset.sum_le_sum fun j _ ↦ hdyadic j
      _ = (Finset.Icc j0 j1).card * 2 := by simp
      _ ≤ (j1 + 1) * 2 := Nat.mul_le_mul_right 2 (by simp)
      _ = 2 * (j1 + 1) := by ring
  have hdiv_bound : (lens.map fun ℓ ↦ n / ℓ).sum ≤ 8 * n / c := by
    have hfold : ∀ (L : List ℕ),
        (∀ a ∈ L, ∃ j ∈ Finset.Icc j0 j1, 2 ^ j ≤ a ∧ a < 2 ^ (j + 1)) →
        (L.map fun ℓ ↦ n / ℓ).sum ≤ ∑ j ∈ Finset.Icc j0 j1,
          (L.filter fun ℓ ↦ 2 ^ j ≤ ℓ ∧ ℓ < 2 ^ (j + 1)).length * (n / 2 ^ j) := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons a tl ih =>
        intro hall
        obtain ⟨ja, hja, hja1, hja2⟩ := hall a (List.mem_cons_self ..)
        have htl := ih fun x hx ↦ hall x (List.mem_cons_of_mem _ hx)
        have hstep : ∑ j ∈ Finset.Icc j0 j1,
            ((a :: tl).filter fun ℓ ↦ 2 ^ j ≤ ℓ ∧ ℓ < 2 ^ (j + 1)).length * (n / 2 ^ j) =
            (∑ j ∈ Finset.Icc j0 j1,
              (tl.filter fun ℓ ↦ 2 ^ j ≤ ℓ ∧ ℓ < 2 ^ (j + 1)).length * (n / 2 ^ j)) +
            ∑ j ∈ Finset.Icc j0 j1,
              (if 2 ^ j ≤ a ∧ a < 2 ^ (j + 1) then 1 else 0) * (n / 2 ^ j) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro j _
          by_cases h : 2 ^ j ≤ a ∧ a < 2 ^ (j + 1)
          · simp [h, Nat.add_mul]
          · simp [h]
        have hge_a : n / a ≤ ∑ j ∈ Finset.Icc j0 j1,
            (if 2 ^ j ≤ a ∧ a < 2 ^ (j + 1) then 1 else 0) * (n / 2 ^ j) := by
          calc n / a ≤ n / 2 ^ ja := Nat.div_le_div_left hja1 (Nat.two_pow_pos ja)
            _ = (if 2 ^ ja ≤ a ∧ a < 2 ^ (ja + 1) then 1 else 0) * (n / 2 ^ ja) := by
                simp [hja1, hja2]
            _ ≤ _ := Finset.single_le_sum
                (f := fun j ↦ (if 2 ^ j ≤ a ∧ a < 2 ^ (j + 1) then 1 else 0) * (n / 2 ^ j))
                (fun _ _ ↦ Nat.zero_le _) hja
        simp only [List.map_cons, List.sum_cons]
        omega
    have hgeom : ∀ M k : ℕ, ∑ t ∈ Finset.range k, M / 2 ^ t ≤ 2 * M := by
      intro M k
      induction k generalizing M with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ']
        simp only [Nat.pow_zero, Nat.div_one]
        have hshift : ∑ t ∈ Finset.range k, M / 2 ^ (t + 1) =
            ∑ t ∈ Finset.range k, (M / 2) / 2 ^ t := by
          apply Finset.sum_congr rfl
          intro t _
          rw [Nat.pow_succ', Nat.div_div_eq_div_mul]
        rw [hshift]
        have := ih (M / 2)
        omega
    have hsum_le : ∑ j ∈ Finset.Icc j0 j1, 2 * (n / 2 ^ j) ≤ 4 * (n / 2 ^ j0) := by
      have hre : ∑ j ∈ Finset.Icc j0 j1, (n / 2 ^ j) ≤
          ∑ t ∈ Finset.range (j1 + 1 - j0), (n / 2 ^ j0) / 2 ^ t := by
        rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
        apply Finset.sum_le_sum
        intro t _
        rw [Nat.pow_add, ← Nat.div_div_eq_div_mul]
      have h1' := hgeom (n / 2 ^ j0) (j1 + 1 - j0)
      rw [← Finset.mul_sum]
      omega
    have h2j0 : c < 2 * 2 ^ j0 := by
      have := Nat.lt_pow_succ_log_self (by omega : 1 < 2) c
      rw [Nat.pow_succ, Nat.mul_comm] at this
      exact this
    have hfinal : 4 * (n / 2 ^ j0) ≤ 8 * n / c := by
      have hmul1 : 4 * (n / 2 ^ j0) * c ≤ 8 * n := by
        calc 4 * (n / 2 ^ j0) * c
            ≤ 4 * (n / 2 ^ j0) * (2 * 2 ^ j0) := Nat.mul_le_mul_left _ h2j0.le
          _ = 8 * (2 ^ j0 * (n / 2 ^ j0)) := by ring
          _ ≤ 8 * n := Nat.mul_le_mul_left 8 (Nat.mul_div_le n (2 ^ j0))
      exact (Nat.le_div_iff_mul_le hc).mpr hmul1
    calc (lens.map fun ℓ ↦ n / ℓ).sum
        ≤ ∑ j ∈ Finset.Icc j0 j1,
            (lens.filter fun ℓ ↦ 2 ^ j ≤ ℓ ∧ ℓ < 2 ^ (j + 1)).length * (n / 2 ^ j) :=
          hfold lens h1
      _ ≤ ∑ j ∈ Finset.Icc j0 j1, 2 * (n / 2 ^ j) :=
          Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_right _ (hdyadic j)
      _ ≤ 4 * (n / 2 ^ j0) := hsum_le
      _ ≤ 8 * n / c := hfinal
  omega

end Papers.arxiv_2409_14559

end
