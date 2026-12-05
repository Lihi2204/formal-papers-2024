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

public import Papers.arxiv_2409_14559.LongCoversLcp
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.ValidProg
import Mathlib.Tactic.Linarith

/-!
# Block-Indexed Sparse Gusfield Z-Algorithm (`arXiv:2409.14559`)

This module implements `packedSparseZProg`: given a strictly increasing array `posArr[0 .. M)`
(`posArr[0] = 0`) containing all positions `p < n` of a `b`-bit packed text `T` with
`lcp T (T.drop p) ≥ thr` and at most two positions per length-`m` block, it builds `O(n / m)`
block-index arrays `(blk1, blk2)` for `O(1)` Z-box lookups and computes `Zval[j] = lcp T
(T.drop posArr[j])` for all `j < M` in `O(M + n / m + n / c)` Word RAM time using
`packedLcpExtendProg` (`LongCoversLcp`).

## Main definitions

* `Papers.arxiv_2409_14559.fillBlkStep`: inserts `j + 1` into `blk1` or `blk2`.
* `Papers.arxiv_2409_14559.sparseZK0Prog`: `O(1)` Z-box initial match-length lookup.
* `Papers.arxiv_2409_14559.sparseZStep`: one sparse Gusfield Z-algorithm iteration.
* `Papers.arxiv_2409_14559.packedSparseZProg`: full `O(M + n / m + n / c)` sparse Z-algorithm.

## Main results

* `Papers.arxiv_2409_14559.packedSparseZProg_spec`, `realizes_packedSparseZProg`: exact
  `Zval[j] = lcp T (T.drop posArr[j])` correctness and uniform `Realizes .exact` (`¬ReadsWidth`)
  `O(M + n / m + n / c)` Word RAM certificate.
-/

public section

namespace Papers.arxiv_2409_14559

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open scoped Cslib.WordRAM
open Cslib.DataStructure
open Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

/-! ## Pure Helpers -/

private theorem packedLcpDist_eq_arrLcpAux (base b w n i k0 : ℕ) (mem : ℕ → ℕ) :
    packedLcpDist base b w n i k0 mem =
      arrLcpAux (fun j ↦ readPacked base b w mem j) n i n k0 :=
  arrLcpAux_fuel_irrel _ n i (n - (i + k0)) n k0 le_rfl (by omega)

/-! ## Program Definitions -/

/-- Inserts `j + 1` into `blk1[posArr[j] / m]` (if `0`) or `blk2[posArr[j] / m]`. -/
@[expose] def fillBlkStep (p : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) : Memory.Prog ℕ :=
  let (((blk1, blk2), (posArr, m)), j) := p
  do
    let pos ← Memory.read (posArr + j)
    let blk := pos / m
    let v1 ← Memory.read (blk1 + blk)
    if v1 = 0 then do
      Memory.write (blk1 + blk) (j + 1)
      pure (j + 1)
    else do
      Memory.write (blk2 + blk) (j + 1)
      pure (j + 1)

/-- `O(1)` Z-box initial match-length lookup for sparse positions using `(blk1, blk2)`. -/
@[expose] def sparseZK0Prog
    (d : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × (ℕ × ℕ)))) : Memory.Prog ℕ :=
  let (((posArr, Zval), (blk1, blk2)), ((m, thr), (p, (L, R)))) := d
  if p + thr ≤ R then do
    let q := p - L
    let blk := q / m
    let i1 ← Memory.read (blk1 + blk)
    if 0 < i1 then do
      let p1 ← Memory.read (posArr + (i1 - 1))
      if p1 = q then do
        let zM ← Memory.read (Zval + (i1 - 1))
        pure (min zM (R - p))
      else do
        let i2 ← Memory.read (blk2 + blk)
        if 0 < i2 then do
          let zM ← Memory.read (Zval + (i2 - 1))
          pure (min zM (R - p))
        else pure thr
    else pure thr
  else pure thr

/-- One sparse Gusfield Z-algorithm step at index `j` (`1 ≤ j < M`). -/
@[expose] def sparseZStep
    (d : ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × ((ℕ × ℕ) × (ℕ × ℕ))) ×
      (ℕ × (ℕ × ℕ))) : Memory.Prog (ℕ × (ℕ × ℕ)) :=
  let (((((base, n), (b, w)), ((c, fdTbl), (posArr, Zval))), ((blk1, blk2), (m, thr))),
      (j, (L, R))) := d
  do
    let p ← Memory.read (posArr + j)
    let k0 ← sparseZK0Prog (((posArr, Zval), (blk1, blk2)), ((m, thr), (p, (L, R))))
    let k ← packedLcpExtendProg ((((base, n), (b, w)), (c, fdTbl)), (p, k0))
    Memory.write (Zval + j) k
    if R < p + k then pure (j + 1, (p, p + k))
    else pure (j + 1, (L, R))

/-- Work cost of one `sparseZStep` iteration (`packedLcpExtendProg` chunks + 1). -/
@[expose] def sparseZStepWork
    (d : ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × ((ℕ × ℕ) × (ℕ × ℕ))) ×
      (ℕ × (ℕ × ℕ))) (sc : Memory.State) : ℕ :=
  let (((((base, n), (b, w)), ((c, _), (posArr, Zval))), ((blk1, blk2), (m, thr))),
      (j, (L, R))) := d
  let p := sc.mem (posArr + j)
  let k0 := (Memory.spec 0).clientResult sc
    (sparseZK0Prog (((posArr, Zval), (blk1, blk2)), ((m, thr), (p, (L, R)))))
  packedLcpDist base b w n p k0 sc.mem / c + 1

/-- Sparse block-indexed Gusfield Z-algorithm on `posArr[0 .. M)` (`posArr[0] = 0`, at most 2
entries per length-`m` block, complete for `lcp ≥ thr`). Returns newly allocated `Zval[0 .. M)` in
`O(M + n / m + n / c)` Word RAM time. -/
def packedSparseZProg
    (d : (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ)) : Memory.Prog ℕ :=
  let ((((base, n), (b, w)), ((c, fdTbl), (posArr, M))), (m, thr)) := d
  let numBlks := n / m + 2
  do
    let Zval ← Memory.alloc M
    let blk1 ← Memory.alloc numBlks
    let blk2 ← Memory.alloc numBlks
    let _ ← iterate fillBlkStep ((blk1, blk2), (posArr, m)) M 0
    Memory.write Zval n
    let _ ← iterate sparseZStep
      ((((base, n), (b, w)), ((c, fdTbl), (posArr, Zval))), ((blk1, blk2), (m, thr)))
      (M - 1) (1, (0, 0))
    pure Zval

/-! ## Step Specifications -/

private theorem fillBlkLoop_spec {w blk1 blk2 posArr m n M : ℕ} {s : Memory.State}
    (_hm : 0 < m)
    (hpos_lt : ∀ j < M, s.mem (posArr + j) < n)
    (hpos_mono : ∀ i j, i < j → j < M → s.mem (posArr + i) < s.mem (posArr + j))
    (hsparse : ∀ j₁ j₂ j₃, j₁ < j₂ → j₂ < j₃ → j₃ < M →
      s.mem (posArr + j₁) / m < s.mem (posArr + j₃) / m)
    (hpos_disj1 : posArr + M ≤ blk1 ∨ blk1 + (n / m + 2) ≤ posArr)
    (hpos_disj2 : posArr + M ≤ blk2 ∨ blk2 + (n / m + 2) ≤ posArr)
    (hblk_disj : blk1 + (n / m + 2) ≤ blk2)
    (hfront2 : blk2 + (n / m + 2) ≤ s.frontier)
    (hpos_front : posArr + M ≤ s.frontier)
    (hzero1 : ∀ k < n / m + 2, s.mem (blk1 + k) = 0)
    (hzero2 : ∀ k < n / m + 2, s.mem (blk2 + k) = 0)
    (hfitM : Fits w (M + 1)) :
    let p := iterate fillBlkStep ((blk1, blk2), (posArr, m)) M 0
    let s' := (Memory.spec 0).clientState s p
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p) ∧
    memoryCost p s ≤ 3 * M ∧
    s'.frontier = s.frontier ∧
    (∀ a, (a < blk1 ∨ blk1 + (n / m + 2) ≤ a) →
      (a < blk2 ∨ blk2 + (n / m + 2) ≤ a) → s'.mem a = s.mem a) ∧
    (∀ k < n / m + 2, s'.mem (blk1 + k) ≤ M ∧ s'.mem (blk2 + k) ≤ M) ∧
    ∀ j < M,
      let blk := s.mem (posArr + j) / m
      (0 < s'.mem (blk1 + blk) ∧ s'.mem (blk1 + blk) = j + 1) ∨
      (0 < s'.mem (blk1 + blk) ∧ s.mem (posArr + (s'.mem (blk1 + blk) - 1)) ≠ s.mem (posArr + j) ∧
        s'.mem (blk2 + blk) = j + 1) := by
  have hdiv_lt : ∀ j < M, s.mem (posArr + j) / m < n / m + 2 := fun j hj ↦
    lt_of_le_of_lt (Nat.div_le_div_right (hpos_lt j hj).le) (by omega)
  have hgo : ∀ rem j (sc : Memory.State), j + rem = M → sc.frontier = s.frontier →
      (∀ a, (a < blk1 ∨ blk1 + (n / m + 2) ≤ a) →
        (a < blk2 ∨ blk2 + (n / m + 2) ≤ a) → sc.mem a = s.mem a) →
      (∀ k < n / m + 2, sc.mem (blk1 + k) ≤ j ∧ sc.mem (blk2 + k) ≤ j) →
      (∀ k < n / m + 2, 0 < sc.mem (blk1 + k) →
        s.mem (posArr + (sc.mem (blk1 + k) - 1)) / m = k) →
      (∀ k < n / m + 2, 0 < sc.mem (blk2 + k) →
        0 < sc.mem (blk1 + k) ∧ sc.mem (blk1 + k) < sc.mem (blk2 + k) ∧
        s.mem (posArr + (sc.mem (blk2 + k) - 1)) / m = k) →
      (∀ u < j,
        let blk := s.mem (posArr + u) / m
        sc.mem (blk1 + blk) = u + 1 ∨
        (0 < sc.mem (blk1 + blk) ∧ sc.mem (blk1 + blk) < u + 1 ∧ sc.mem (blk2 + blk) = u + 1)) →
      let p := iterate fillBlkStep ((blk1, blk2), (posArr, m)) rem j
      let sEnd := (Memory.spec 0).clientState sc p
      (Memory.spec w).ValidHistory sc ((Memory.spec w).clientHistory sc p) ∧
      memoryCost p sc ≤ 3 * rem ∧
      sEnd.frontier = s.frontier ∧
      (∀ a, (a < blk1 ∨ blk1 + (n / m + 2) ≤ a) →
        (a < blk2 ∨ blk2 + (n / m + 2) ≤ a) → sEnd.mem a = s.mem a) ∧
      (∀ k < n / m + 2, sEnd.mem (blk1 + k) ≤ M ∧ sEnd.mem (blk2 + k) ≤ M) ∧
      ∀ u < M,
        let blk := s.mem (posArr + u) / m
        sEnd.mem (blk1 + blk) = u + 1 ∨
        (0 < sEnd.mem (blk1 + blk) ∧ sEnd.mem (blk1 + blk) < u + 1 ∧
          sEnd.mem (blk2 + blk) = u + 1) := by
    intro rem; induction rem with
    | zero =>
      intro j sc hj hfr hpre hle _ _ hcov
      have hjM : j = M := by omega
      subst hjM
      exact ⟨validHistory_pure w sc _, by rw [iterate]; simp [memoryCost_pure],
        by rw [iterate, StateTransitionSpec.clientState_pure]; exact hfr,
        fun a h1 h2 ↦ by rw [iterate, StateTransitionSpec.clientState_pure]; exact hpre a h1 h2,
        fun k hk ↦ by rw [iterate, StateTransitionSpec.clientState_pure]; exact hle k hk,
        fun u hu ↦ by rw [iterate, StateTransitionSpec.clientState_pure]; exact hcov u hu⟩
    | succ rem ih =>
      intro j sc hj hfr hpre hle hb1_ok hb2_ok hcov
      have hjM : j < M := by omega
      have hpos_eq : sc.mem (posArr + j) = s.mem (posArr + j) :=
        hpre (posArr + j) (by omega) (by omega)
      set blk := s.mem (posArr + j) / m
      have hnm0 : 0 ≤ n / m := Nat.zero_le _
      have hblk0 : 0 ≤ blk := Nat.zero_le _
      have hblk_lt : blk < n / m + 2 := hdiv_lt j hjM
      set v1 := sc.mem (blk1 + blk)
      have hv1_le : v1 ≤ j := (hle blk hblk_lt).1
      have hv2_zero : 0 < v1 → sc.mem (blk2 + blk) = 0 := fun hv1_pos ↦ by
        by_contra hne
        have ⟨h1pos, h1lt2, h2blk⟩ := hb2_ok blk hblk_lt (by omega)
        have h1blk := hb1_ok blk hblk_lt h1pos
        have h2le : sc.mem (blk2 + blk) ≤ j := (hle blk hblk_lt).2
        have hsp := hsparse (v1 - 1) (sc.mem (blk2 + blk) - 1) j (by omega) (by omega) hjM
        dsimp only [v1] at hsp
        rw [h1blk] at hsp; dsimp only [blk] at hsp; omega
      have hhv : (Memory.spec w).ValidHistory sc
          ((Memory.spec w).clientHistory sc (fillBlkStep (((blk1, blk2), (posArr, m)), j))) := by
        unfold fillBlkStep; dsimp only
        refine validHistory_read_bind (by rw [hfr]; omega) ?_
        rw [hpos_eq]
        have hbl : s.mem (posArr + j) / m < n / m + 2 := hdiv_lt j hjM
        have hbl0 : 0 ≤ s.mem (posArr + j) / m := Nat.zero_le _
        refine validHistory_read_bind (by rw [hfr]; omega) ?_
        split_ifs <;> exact validHistory_write_bind (by rw [hfr]; omega) (hfitM.of_le (by omega))
          (validHistory_pure w _ _)
      have hcost : memoryCost (fillBlkStep (((blk1, blk2), (posArr, m)), j)) sc ≤ 3 := by
        unfold fillBlkStep; dsimp only
        rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hpos_eq,
          memoryCost_bind', memoryCost_read, clientState_read, clientResult_read]
        split_ifs <;> rw [memoryCost_bind', memoryCost_write, memoryCost_pure]
      set addrW := if v1 = 0 then blk1 + blk else blk2 + blk
      set sNext : Memory.State := ⟨Function.update sc.mem addrW (j + 1), sc.frontier⟩
      have hst : (Memory.spec 0).clientState sc
          (fillBlkStep (((blk1, blk2), (posArr, m)), j)) = sNext := by
        unfold fillBlkStep; dsimp only
        rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read, hpos_eq,
          StateTransitionSpec.clientState_bind, clientState_read, clientResult_read]
        dsimp only [sNext, addrW]; split_ifs <;>
          rw [StateTransitionSpec.clientState_bind, clientState_write,
            StateTransitionSpec.clientState_pure]
      have hres : (Memory.spec 0).clientResult sc
          (fillBlkStep (((blk1, blk2), (posArr, m)), j)) = j + 1 := by
        unfold fillBlkStep; dsimp only
        rw [StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read, hpos_eq,
          StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read]
        split_ifs <;>
          rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
      have hnext_b1 : ∀ k < n / m + 2, sNext.mem (blk1 + k) =
          if k = blk ∧ v1 = 0 then j + 1 else sc.mem (blk1 + k) := fun k hk ↦ by
        dsimp only [sNext, addrW]
        by_cases h1 : k = blk ∧ v1 = 0
        · simp only [h1.1, h1.2, and_self, ↓reduceIte, Function.update_self]
        · simp only [h1, ↓reduceIte]; split_ifs with hv0
          · exact Function.update_of_ne (by omega) _ _
          · exact Function.update_of_ne (by omega) _ _
      have hnext_b2 : ∀ k < n / m + 2, sNext.mem (blk2 + k) =
          if k = blk ∧ v1 ≠ 0 then j + 1 else sc.mem (blk2 + k) := fun k hk ↦ by
        dsimp only [sNext, addrW]
        by_cases h2 : k = blk ∧ v1 ≠ 0
        · simp only [h2.1, eq_false h2.2, eq_true h2.2, and_self, ↓reduceIte, Function.update_self]
        · simp only [h2, ↓reduceIte]; split_ifs with hv0
          · exact Function.update_of_ne (by omega) _ _
          · exact Function.update_of_ne (by omega) _ _
      have ih' := ih (j + 1) sNext (by omega) hfr
        (fun a ha1 ha2 ↦ by
          dsimp only [sNext, addrW]
          have hne : a ≠ if v1 = 0 then blk1 + blk else blk2 + blk := by
            split_ifs
            · rcases ha1 with h | h <;> omega
            · rcases ha2 with h | h <;> omega
          rw [Function.update_of_ne hne]; exact hpre a ha1 ha2)
        (fun k hk ↦ by
          rw [hnext_b1 k hk, hnext_b2 k hk]
          have hle_k := hle k hk; split_ifs <;> omega)
        (fun k hk hpos ↦ by
          rw [hnext_b1 k hk] at hpos ⊢; split_ifs at hpos ⊢ with hc1
          · rcases hc1 with ⟨rfl, _⟩; simp [blk]
          · exact hb1_ok k hk hpos)
        (fun k hk hpos ↦ by
          rw [hnext_b2 k hk] at hpos ⊢; rw [hnext_b1 k hk]
          by_cases hc2 : k = blk ∧ v1 ≠ 0
          · rcases hc2 with ⟨rfl, hvne⟩
            simp only [eq_true hvne, eq_false hvne, and_false, and_true, ↓reduceIte]
            exact ⟨Nat.pos_of_ne_zero hvne, Nat.lt_succ_of_le hv1_le, by simp [blk]⟩
          · simp only [hc2, ↓reduceIte] at hpos ⊢
            by_cases hc1 : k = blk ∧ v1 = 0
            · rcases hc1 with ⟨rfl, hv0⟩
              simp only [hv0, and_self, ↓reduceIte]
              have := (hb2_ok blk hk hpos).1; dsimp only [v1] at hv0; omega
            · simp only [hc1, ↓reduceIte]; exact hb2_ok k hk hpos)
        (fun u hu ↦ by
          set bu := s.mem (posArr + u) / m
          have hbu_lt : bu < n / m + 2 := hdiv_lt u (by omega)
          change sNext.mem (blk1 + bu) = u + 1 ∨
            (0 < sNext.mem (blk1 + bu) ∧ sNext.mem (blk1 + bu) < u + 1 ∧
              sNext.mem (blk2 + bu) = u + 1)
          rw [hnext_b1 bu hbu_lt, hnext_b2 bu hbu_lt]
          by_cases huj : u = j
          · subst huj
            have hbeq : bu = blk := rfl
            by_cases hv0 : v1 = 0
            · left; simp [hbeq, hv0]
            · right
              simp only [hbeq, eq_false hv0, eq_true hv0, and_false, and_true, ↓reduceIte]
              exact ⟨Nat.pos_of_ne_zero hv0, Nat.lt_succ_of_le hv1_le⟩
          · have hcu := hcov u (by omega)
            rcases hcu with h1 | ⟨h1, h2, h3⟩
            · left
              have hne : ¬ (bu = blk ∧ v1 = 0) := fun ⟨heq, hv0⟩ ↦ by
                have hv0' : sc.mem (blk1 + bu) = 0 := by rw [heq]; exact hv0
                dsimp only [bu] at hv0'; omega
              simp only [hne, ↓reduceIte]; exact h1
            · right
              have hne1 : ¬ (bu = blk ∧ v1 = 0) := fun ⟨heq, hv0⟩ ↦ by
                have hv0' : sc.mem (blk1 + bu) = 0 := by rw [heq]; exact hv0
                dsimp only [bu] at hv0'; omega
              have hne2 : ¬ (bu = blk ∧ v1 ≠ 0) := fun ⟨heq, _⟩ ↦ by
                have hz := hv2_zero (by dsimp only [v1]; rw [← heq]; exact h1)
                rw [← heq] at hz; dsimp only [bu] at hz; omega
              simp only [hne1, hne2, ↓reduceIte]; exact ⟨h1, h2, h3⟩)
      rw [show iterate fillBlkStep ((blk1, blk2), (posArr, m)) (rem + 1) j =
            fillBlkStep (((blk1, blk2), (posArr, m)), j) >>=
              iterate fillBlkStep ((blk1, blk2), (posArr, m)) rem from rfl]
      exact ⟨validHistory_bind_step hhv (by rw [hst, hres]; exact ih'.1),
        by rw [memoryCost_bind', hst, hres]; have := ih'.2.1; omega,
        by rw [StateTransitionSpec.clientState_bind, hst, hres]; exact ih'.2.2.1,
        fun a ha1 ha2 ↦ by
          rw [StateTransitionSpec.clientState_bind, hst, hres]; exact ih'.2.2.2.1 a ha1 ha2,
        fun k hk ↦ by
          rw [StateTransitionSpec.clientState_bind, hst, hres]; exact ih'.2.2.2.2.1 k hk,
        fun u hu ↦ by
          rw [StateTransitionSpec.clientState_bind, hst, hres]; exact ih'.2.2.2.2.2 u hu⟩
  have hF := hgo M 0 s (Nat.zero_add M) rfl (fun _ _ _ ↦ rfl)
    (fun k hk ↦ ⟨by rw [hzero1 k hk], by rw [hzero2 k hk]⟩)
    (fun k hk h ↦ by rw [hzero1 k hk] at h; omega)
    (fun k hk h ↦ by rw [hzero2 k hk] at h; omega)
    (fun _ h ↦ by omega)
  refine ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2.1, fun j hj ↦ ?_⟩
  rcases hF.2.2.2.2.2 j hj with h1 | ⟨h1, h2, h3⟩
  · left; exact ⟨by omega, h1⟩
  · right
    have hlt := hpos_mono (((Memory.spec 0).clientState s
      (iterate fillBlkStep ((blk1, blk2), (posArr, m)) M 0)).mem
        (blk1 + s.mem (posArr + j) / m) - 1) j (by omega) hj
    exact ⟨h1, ne_of_lt hlt, h3⟩

private theorem arrLcp_add_k {f : ℕ → ℕ} {n i k : ℕ} (_hik : i + k ≤ n)
    (hm : ∀ t < k, i + t < n ∧ f t = f (i + t)) :
    arrLcp f n i = k + arrLcpAux f n i (n - (i + k)) k :=
  arrLcp_eq_add_arrLcpAux hm le_rfl

private theorem sparseZK0Prog_spec
    {w base n b posArr Zval blk1 blk2 m thr M j p L R : ℕ} {s : Memory.State}
    (_hm : 0 < m) (hj1 : 1 ≤ j) (hjM : j < M) (hp_eq : s.mem (posArr + j) = p)
    (hp_lt : p < n) (hRn : R ≤ n) (hLR : L ≤ R)
    (hL_pos : 0 < R → 1 ≤ L ∧ L < p)
    (hbox : ∀ t < R - L, readPacked base b w s.mem t = readPacked base b w s.mem (L + t))
    (_hpos_lt : ∀ u < M, s.mem (posArr + u) < n)
    (hpos_mono : ∀ u v, u < v → v < M → s.mem (posArr + u) < s.mem (posArr + v))
    (hZ_prev : ∀ u < j,
      s.mem (Zval + u) = arrLcp (readPacked base b w s.mem) n (s.mem (posArr + u)))
    (hp_thr : thr ≤ arrLcp (readPacked base b w s.mem) n p)
    (hcomplete : ∀ q < n, thr ≤ arrLcp (readPacked base b w s.mem) n q →
      ∃ u < M, s.mem (posArr + u) = q)
    (hblk_le : ∀ k < n / m + 2, s.mem (blk1 + k) ≤ M ∧ s.mem (blk2 + k) ≤ M)
    (hblk : ∀ u < M,
      let blk := s.mem (posArr + u) / m
      (0 < s.mem (blk1 + blk) ∧ s.mem (blk1 + blk) = u + 1) ∨
      (0 < s.mem (blk1 + blk) ∧ s.mem (posArr + (s.mem (blk1 + blk) - 1)) ≠ s.mem (posArr + u) ∧
        s.mem (blk2 + blk) = u + 1))
    (hfrontP : posArr + M ≤ s.frontier) (hfrontZ : Zval + M ≤ s.frontier)
    (hfront1 : blk1 + (n / m + 2) ≤ s.frontier) (hfront2 : blk2 + (n / m + 2) ≤ s.frontier) :
    let prog := sparseZK0Prog (((posArr, Zval), (blk1, blk2)), ((m, thr), (p, (L, R))))
    let k0 := (Memory.spec 0).clientResult s prog
    let f := readPacked base b w s.mem
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 4 ∧
    (Memory.spec 0).clientState s prog = s ∧
    p + k0 ≤ n ∧
    (∀ t < k0, p + t < n ∧ f t = f (p + t)) ∧
    packedLcpDist base b w n p k0 s.mem ≤
      max R (p + k0 + packedLcpDist base b w n p k0 s.mem) - R := by
  set f := readPacked base b w s.mem
  have hp_spec := arrLcp_spec f n p
  have hp_le := arrLcp_le_sub f n p
  have hp_thr_le : p + thr ≤ n := by omega
  by_cases hcond : p + thr ≤ R
  · have hposR : 0 < R := by have := hpos_mono 0 j (by omega) hjM; omega
    obtain ⟨hL1, hLp⟩ := hL_pos hposR
    set q := p - L
    have hq_lt_p : q < p := by omega
    have hq_lt_n : q < n := by omega
    have hq_thr : thr ≤ arrLcp f n q := by
      have hq_spec := arrLcp_spec f n q
      by_contra hlt
      rcases hq_spec.2 with hqn | ⟨_, hq_ne⟩
      · omega
      · set a := arrLcp f n q
        have ha_thr : a < thr := by omega
        have hp_a : f a = f (p + a) := (hp_spec.1 a (lt_of_lt_of_le ha_thr hp_thr)).2
        have hbox_a : f (q + a) = f (L + (q + a)) := hbox (q + a) (by omega)
        have hidx : L + (q + a) = p + a := by omega
        rw [hidx] at hbox_a
        exact hq_ne (hp_a.trans hbox_a.symm)
    obtain ⟨u, huM, hu_eq⟩ := hcomplete q hq_lt_n hq_thr
    have huj : u < j := by
      by_contra hge
      rcases lt_or_eq_of_le (show j ≤ u by omega) with hju | rfl
      · have := hpos_mono j u hju huM; omega
      · omega
    set blk := q / m
    have hblk_lt : blk < n / m + 2 :=
      lt_of_le_of_lt (Nat.div_le_div_right hq_lt_n.le) (by omega)
    have hbu := hblk u huM
    dsimp only at hbu
    rw [hu_eq] at hbu
    change (0 < s.mem (blk1 + blk) ∧ s.mem (blk1 + blk) = u + 1) ∨
      (0 < s.mem (blk1 + blk) ∧ s.mem (posArr + (s.mem (blk1 + blk) - 1)) ≠ q ∧
        s.mem (blk2 + blk) = u + 1) at hbu
    have hb1_le : s.mem (blk1 + blk) ≤ M := (hblk_le blk hblk_lt).1
    have hb2_le : s.mem (blk2 + blk) ≤ M := (hblk_le blk hblk_lt).2
    have hk0_eq :
        (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s
          (sparseZK0Prog (((posArr, Zval), (blk1, blk2)), ((m, thr), (p, (L, R)))))) ∧
        memoryCost (sparseZK0Prog (((posArr, Zval), (blk1, blk2)), ((m, thr), (p, (L, R)))))
          s ≤ 4 ∧
        (Memory.spec 0).clientState s
          (sparseZK0Prog (((posArr, Zval), (blk1, blk2)), ((m, thr), (p, (L, R))))) = s ∧
        (Memory.spec 0).clientResult s
          (sparseZK0Prog (((posArr, Zval), (blk1, blk2)), ((m, thr), (p, (L, R))))) =
          min (arrLcp f n q) (R - p) := by
      unfold sparseZK0Prog; dsimp only; simp only [hcond, ↓reduceIte]
      dsimp only [q, blk] at hblk_lt hbu hb1_le hb2_le
      have hblk0 : 0 ≤ (p - L) / m := Nat.zero_le _
      have hnm0 : 0 ≤ n / m := Nat.zero_le _
      rcases hbu with ⟨h1pos, h1eq⟩ | ⟨h1pos, h1ne, h2eq⟩
      · have hp1_eq : s.mem (posArr + (s.mem (blk1 + (p - L) / m) - 1)) = p - L := by
          rw [h1eq, Nat.add_sub_cancel]; exact hu_eq
        have hz_eq : s.mem (Zval + (s.mem (blk1 + (p - L) / m) - 1)) = arrLcp f n (p - L) := by
          rw [h1eq, Nat.add_sub_cancel, hZ_prev u huj, hu_eq]
        refine ⟨?_, ?_, ?_, ?_⟩
        · refine validHistory_read_bind (by omega) ?_
          simp only [h1pos, ↓reduceIte]
          refine validHistory_read_bind (by omega) ?_
          simp only [hp1_eq, ↓reduceIte]
          exact validHistory_read_bind (by omega) (validHistory_pure w _ _)
        · rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read]
          simp only [h1pos, ↓reduceIte]
          rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read]
          simp only [hp1_eq, ↓reduceIte]
          rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
            memoryCost_pure]
          omega
        · rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read]
          simp only [h1pos, ↓reduceIte]
          rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read]
          simp only [hp1_eq, ↓reduceIte]
          rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read,
            StateTransitionSpec.clientState_pure]
        · rw [StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read]
          simp only [h1pos, ↓reduceIte]
          rw [StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read]
          simp only [hp1_eq, ↓reduceIte]
          rw [StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read,
            StateTransitionSpec.clientResult_pure, hz_eq]
      · have h2pos : 0 < s.mem (blk2 + (p - L) / m) := by omega
        have hz_eq : s.mem (Zval + (s.mem (blk2 + (p - L) / m) - 1)) = arrLcp f n (p - L) := by
          rw [h2eq, Nat.add_sub_cancel, hZ_prev u huj, hu_eq]
        refine ⟨?_, ?_, ?_, ?_⟩
        · refine validHistory_read_bind (by omega) ?_
          simp only [h1pos, ↓reduceIte]
          refine validHistory_read_bind (by omega) ?_
          simp only [h1ne, ↓reduceIte]
          refine validHistory_read_bind (by omega) ?_
          simp only [h2pos, ↓reduceIte]
          exact validHistory_read_bind (by omega) (validHistory_pure w _ _)
        · rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read]
          simp only [h1pos, ↓reduceIte]
          rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read]
          simp only [h1ne, ↓reduceIte]
          rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read]
          simp only [h2pos, ↓reduceIte]
          rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
            memoryCost_pure]
        · rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read]
          simp only [h1pos, ↓reduceIte]
          rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read]
          simp only [h1ne, ↓reduceIte]
          rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read]
          simp only [h2pos, ↓reduceIte]
          rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read,
            StateTransitionSpec.clientState_pure]
        · rw [StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read]
          simp only [h1pos, ↓reduceIte]
          rw [StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read]
          simp only [h1ne, ↓reduceIte]
          rw [StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read]
          simp only [h2pos, ↓reduceIte]
          rw [StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read,
            StateTransitionSpec.clientResult_pure, hz_eq]
    refine ⟨hk0_eq.1, hk0_eq.2.1, hk0_eq.2.2.1, ?_, ?_, ?_⟩
    · rw [hk0_eq.2.2.2]; have := Nat.min_le_right (arrLcp f n q) (R - p); omega
    · rw [hk0_eq.2.2.2]
      by_cases hpR : p < R
      · exact (gusfield_zbox_step hLR hRn hLp hpR hbox).1
      · intro t ht; have := Nat.min_le_right (arrLcp f n q) (R - p); omega
    · rw [hk0_eq.2.2.2]
      by_cases hlt : arrLcp f n q < R - p
      · have hpR : p < R := by omega
        have hzero : packedLcpDist base b w n p (min (arrLcp f n q) (R - p)) s.mem = 0 := by
          rw [packedLcpDist_eq_arrLcpAux]
          exact (gusfield_zbox_step hLR hRn hLp hpR hbox).2 hlt
        rw [hzero]; exact Nat.zero_le _
      · have hmin : min (arrLcp f n q) (R - p) = R - p := Nat.min_eq_right (by omega)
        rw [hmin]
        have hpr : p + (R - p) = R := by omega
        rw [hpr]; omega
  · have hprog : sparseZK0Prog (((posArr, Zval), (blk1, blk2)), ((m, thr), (p, (L, R)))) =
        pure thr := by unfold sparseZK0Prog; dsimp only; simp only [hcond, ↓reduceIte]
    refine ⟨by rw [hprog]; exact validHistory_pure w s _,
      by rw [hprog, memoryCost_pure]; omega,
      by rw [hprog, StateTransitionSpec.clientState_pure],
      by rw [hprog, StateTransitionSpec.clientResult_pure]; exact hp_thr_le,
      fun t ht ↦ by
        rw [hprog, StateTransitionSpec.clientResult_pure] at ht
        have hm := hp_spec.1 t (lt_of_lt_of_le ht hp_thr)
        simpa using hm,
      by rw [hprog, StateTransitionSpec.clientResult_pure]; omega⟩

/-- Combined correctness, memory-cost, and work-telescoping specification of `iterate sparseZStep`.
Independent of `T` (stated directly on `readPacked base b w s.mem`), so both
`packedSparseZProg_spec` and `realizes_packedSparseZProg` reuse it directly. -/
private theorem sparseZLoop_spec
    {w base n b c fdTbl posArr Zval blk1 blk2 m thr M : ℕ} {s : Memory.State}
    (hb : 0 < b) (hc : 1 ≤ c) (hcb : c * b < w) (hm : 0 < m) (hM1 : 1 ≤ M)
    (hpack : base + packedWords n b w ≤ s.frontier)
    (hfd_front : fdTbl + 2 ^ (c * b) ≤ s.frontier)
    (hpos_front : posArr + M ≤ s.frontier)
    (hZ_front : Zval + M ≤ s.frontier)
    (hblk1_front : blk1 + (n / m + 2) ≤ s.frontier)
    (hblk2_front : blk2 + (n / m + 2) ≤ s.frontier)
    (hZ_disjP : Zval + M ≤ base ∨ base + packedWords n b w ≤ Zval)
    (hZ_disjFd : Zval + M ≤ fdTbl ∨ fdTbl + 2 ^ (c * b) ≤ Zval)
    (hZ_disjPos : Zval + M ≤ posArr ∨ posArr + M ≤ Zval)
    (hZ_disj1 : Zval + M ≤ blk1 ∨ blk1 + (n / m + 2) ≤ Zval)
    (hZ_disj2 : Zval + M ≤ blk2 ∨ blk2 + (n / m + 2) ≤ Zval)
    (hfd : ∀ x < 2 ^ (c * b), s.mem (fdTbl + x) = firstNonzeroChunk b c x)
    (hpos0 : s.mem (posArr + 0) = 0)
    (hpos_lt : ∀ u < M, s.mem (posArr + u) < n)
    (hpos_mono : ∀ u v, u < v → v < M → s.mem (posArr + u) < s.mem (posArr + v))
    (hpos_thr : ∀ u < M, thr ≤ arrLcp (readPacked base b w s.mem) n (s.mem (posArr + u)))
    (hcomplete : ∀ q < n, thr ≤ arrLcp (readPacked base b w s.mem) n q →
      ∃ u < M, s.mem (posArr + u) = q)
    (hblk_le : ∀ k < n / m + 2, s.mem (blk1 + k) ≤ M ∧ s.mem (blk2 + k) ≤ M)
    (hblk : ∀ u < M,
      let blk := s.mem (posArr + u) / m
      (0 < s.mem (blk1 + blk) ∧ s.mem (blk1 + blk) = u + 1) ∨
      (0 < s.mem (blk1 + blk) ∧ s.mem (posArr + (s.mem (blk1 + blk) - 1)) ≠ s.mem (posArr + u) ∧
        s.mem (blk2 + blk) = u + 1))
    (hZ0 : s.mem (Zval + 0) = n)
    (hfitN : Fits w (n + 1)) :
    let d := ((((base, n), (b, w)), ((c, fdTbl), (posArr, Zval))), ((blk1, blk2), (m, thr)))
    let prog := iterate sparseZStep d (M - 1) (1, (0, 0))
    let s' := (Memory.spec 0).clientState s prog
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 11 * M + 5 * (n / c) ∧
    iterationWork sparseZStep sparseZStepWork d (M - 1) (1, (0, 0)) s ≤ 2 * M + n / c ∧
    s'.frontier = s.frontier ∧
    (∀ a, (a < Zval ∨ Zval + M ≤ a) → s'.mem a = s.mem a) ∧
    ∀ u < M, s'.mem (Zval + u) = arrLcp (readPacked base b w s.mem) n (s.mem (posArr + u)) := by
  set d := ((((base, n), (b, w)), ((c, fdTbl), (posArr, Zval))), ((blk1, blk2), (m, thr)))
  set f := readPacked base b w s.mem
  have hgo : ∀ rem j L R (sc : Memory.State),
      1 ≤ j → j + rem = M → L ≤ R → R ≤ n →
      (0 < R → 1 ≤ L ∧ L ≤ s.mem (posArr + (j - 1))) →
      (∀ t < R - L, f t = f (L + t)) →
      sc.frontier = s.frontier →
      (∀ a, (a < Zval ∨ Zval + M ≤ a) → sc.mem a = s.mem a) →
      (∀ u < j, sc.mem (Zval + u) = arrLcp f n (s.mem (posArr + u))) →
      let prog := iterate sparseZStep d rem (j, (L, R))
      let sEnd := (Memory.spec 0).clientState sc prog
      (Memory.spec w).ValidHistory sc ((Memory.spec w).clientHistory sc prog) ∧
      c * memoryCost prog sc ≤ 11 * c * rem + 5 * (n - R) ∧
      c * iterationWork sparseZStep sparseZStepWork d rem (j, (L, R)) sc ≤
        2 * c * rem + (n - R) ∧
      sEnd.frontier = s.frontier ∧
      (∀ a, (a < Zval ∨ Zval + M ≤ a) → sEnd.mem a = s.mem a) ∧
      ∀ u < M, sEnd.mem (Zval + u) = arrLcp f n (s.mem (posArr + u)) := by
    intro rem; induction rem with
    | zero =>
      intro j L R sc _ hj _ _ _ _ hfr hpre hZprev
      have hjM : j = M := by omega
      subst hjM
      refine ⟨validHistory_pure w sc _,
        by rw [iterate, memoryCost_pure]; omega,
        by rw [iterationWork]; omega,
        by rw [iterate, StateTransitionSpec.clientState_pure]; exact hfr,
        fun a ha ↦ by rw [iterate, StateTransitionSpec.clientState_pure]; exact hpre a ha,
        fun u hu ↦ by rw [iterate, StateTransitionSpec.clientState_pure]; exact hZprev u hu⟩
    | succ rem ih =>
      intro j L R sc hj1 hj hLR hRn hL_pos hbox hfr hpre hZprev
      have hjM : j < M := by omega
      have hw : 0 < w := by have : 1 * b ≤ c * b := Nat.mul_le_mul_right b hc; omega
      have hsc_read : ∀ t < n, readPacked base b w sc.mem t = f t := fun t ht ↦
        readPacked_congr (base := base) (N := n) (k := b) (w := w) hw
          (fun a ha ↦ hpre a (by omega)) ht
      have hf_eq : ∀ u, u < n → arrLcp (readPacked base b w sc.mem) n u = arrLcp f n u :=
        fun u hu ↦ arrLcp_congr hu hsc_read
      have hpos_sc : ∀ u < M, sc.mem (posArr + u) = s.mem (posArr + u) := fun u hu ↦
        hpre (posArr + u) (by omega)
      have hfd_sc : ∀ x < 2 ^ (c * b), sc.mem (fdTbl + x) = firstNonzeroChunk b c x :=
        fun x hx ↦ by rw [hpre (fdTbl + x) (by omega)]; exact hfd x hx
      have hblk1_sc : ∀ k < n / m + 2, sc.mem (blk1 + k) = s.mem (blk1 + k) := fun k hk ↦
        hpre (blk1 + k) (by omega)
      have hblk2_sc : ∀ k < n / m + 2, sc.mem (blk2 + k) = s.mem (blk2 + k) := fun k hk ↦
        hpre (blk2 + k) (by omega)
      set p := s.mem (posArr + j)
      have hp_lt : p < n := hpos_lt j hjM
      have hp_pos : 0 < p := by
        have := hpos_mono 0 j (by omega) hjM; omega
      have hL_lt_p : 0 < R → 1 ≤ L ∧ L < p := fun hRpos ↦ by
        obtain ⟨h1, h2⟩ := hL_pos hRpos
        have := hpos_mono (j - 1) j (by omega) hjM
        exact ⟨h1, by omega⟩
      have hK0 := sparseZK0Prog_spec (w := w) (base := base) (n := n) (b := b)
        (posArr := posArr) (Zval := Zval) (blk1 := blk1) (blk2 := blk2) (m := m) (thr := thr)
        (M := M) (j := j) (p := p) (L := L) (R := R) (s := sc)
        hm hj1 hjM (hpos_sc j hjM) hp_lt hRn hLR hL_lt_p
        (fun t ht ↦ by rw [hsc_read t (by omega), hsc_read (L + t) (by omega)]; exact hbox t ht)
        (fun u hu ↦ by rw [hpos_sc u hu]; exact hpos_lt u hu)
        (fun u v huv hv ↦ by rw [hpos_sc u (by omega), hpos_sc v hv]; exact hpos_mono u v huv hv)
        (fun u hu ↦ by
          rw [hpos_sc u (by omega), hf_eq _ (hpos_lt u (by omega))]; exact hZprev u hu)
        (by rw [hf_eq p hp_lt]; exact hpos_thr j hjM)
        (fun q hq hqthr ↦ by
          rw [hf_eq q hq] at hqthr
          obtain ⟨u, hu, heq⟩ := hcomplete q hq hqthr
          exact ⟨u, hu, (hpos_sc u hu).trans heq⟩)
        (fun k hk ↦ by rw [hblk1_sc k hk, hblk2_sc k hk]; exact hblk_le k hk)
        (fun u hu ↦ by
          dsimp only
          have hb_lt : s.mem (posArr + u) / m < n / m + 2 :=
            lt_of_le_of_lt (Nat.div_le_div_right (hpos_lt u hu).le) (by omega)
          rw [hpos_sc u hu, hblk1_sc _ hb_lt, hblk2_sc _ hb_lt]
          rcases hblk u hu with h1 | ⟨h1, h2, h3⟩
          · left; exact h1
          · right
            have hb1_le := (hblk_le _ hb_lt).1
            rw [hpos_sc (s.mem (blk1 + s.mem (posArr + u) / m) - 1) (by omega)]
            exact ⟨h1, h2, h3⟩)
        (by omega) (by omega) (by omega) (by omega)
      set k0 := (Memory.spec 0).clientResult sc
        (sparseZK0Prog (((posArr, Zval), (blk1, blk2)), ((m, thr), (p, (L, R)))))
      have hExt := packedLcpExtendProg_spec (w := w) (base := base) (n := n) (b := b) (c := c)
        (fdTbl := fdTbl) (i := p) (k0 := k0) (s := sc)
        hb hc hcb hK0.2.2.2.1 (by omega) (by omega) hfd_sc
      set dist := packedLcpDist base b w n p k0 sc.mem
      set k := k0 + dist
      have hk_eq_arrLcp : k = arrLcp f n p := by
        rw [← hf_eq p hp_lt]
        exact (arrLcp_add_k hK0.2.2.2.1 hK0.2.2.2.2.1).symm
      have hpk_le : p + k ≤ n := by
        have := arrLcp_le_sub f n p; omega
      set R' := if R < p + k then p + k else R
      set L' := if R < p + k then p else L
      have hR'_eq : R' = max R (p + k) := by dsimp only [R']; split_ifs <;> omega
      have hdist_le : dist ≤ R' - R := by
        rw [hR'_eq]
        simpa only [dist, k, Nat.add_assoc] using hK0.2.2.2.2.2
      have hstep_hv : (Memory.spec w).ValidHistory sc
          ((Memory.spec w).clientHistory sc (sparseZStep (d, (j, (L, R))))) := by
        unfold sparseZStep; dsimp only [d]
        refine validHistory_read_bind (by rw [hfr]; omega) ?_
        rw [hpos_sc j hjM]
        refine validHistory_bind_step hK0.1 ?_
        rw [hK0.2.2.1]
        refine validHistory_bind_step hExt.1 ?_
        rw [hExt.2.2.1, hExt.2.2.2]
        refine validHistory_write_bind (by rw [hfr]; omega) (hfitN.of_le (by omega)) ?_
        split_ifs <;> exact validHistory_pure w _ _
      have hstep_cost : memoryCost (sparseZStep (d, (j, (L, R)))) sc ≤ 11 + 5 * (dist / c) := by
        unfold sparseZStep; dsimp only [d]
        rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hpos_sc j hjM,
          memoryCost_bind', hK0.2.2.1, memoryCost_bind', hExt.2.2.1, hExt.2.2.2,
          memoryCost_bind', memoryCost_write, clientState_write]
        have c1 := hK0.2.1; have c2 := hExt.2.1
        dsimp only [p, k0, dist] at c1 c2 ⊢
        split_ifs <;> (rw [memoryCost_pure]; omega)
      set sNext : Memory.State := ⟨Function.update sc.mem (Zval + j) k, sc.frontier⟩
      have hstep_st : (Memory.spec 0).clientState sc (sparseZStep (d, (j, (L, R)))) = sNext := by
        unfold sparseZStep; dsimp only [d]
        rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read,
          hpos_sc j hjM, StateTransitionSpec.clientState_bind, hK0.2.2.1,
          StateTransitionSpec.clientState_bind, hExt.2.2.1, hExt.2.2.2,
          StateTransitionSpec.clientState_bind, clientState_write]
        dsimp only [sNext]; split_ifs <;> rw [StateTransitionSpec.clientState_pure]
      have hstep_res : (Memory.spec 0).clientResult sc (sparseZStep (d, (j, (L, R)))) =
          (j + 1, (L', R')) := by
        unfold sparseZStep; dsimp only [d]
        rw [StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read,
          hpos_sc j hjM, StateTransitionSpec.clientResult_bind, hK0.2.2.1,
          StateTransitionSpec.clientResult_bind, hExt.2.2.1, hExt.2.2.2,
          StateTransitionSpec.clientResult_bind, clientState_write]
        dsimp only [L', R']; split_ifs <;> rw [StateTransitionSpec.clientResult_pure]
      have hwork_step : sparseZStepWork (d, (j, (L, R))) sc = dist / c + 1 := by
        unfold sparseZStepWork; dsimp only [d]; rw [hpos_sc j hjM]
      have hbox' : ∀ t < R' - L', f t = f (L' + t) := by
        intro t ht
        dsimp only [L', R'] at ht ⊢; split_ifs at ht ⊢
        · have hsp := arrLcp_spec f n p
          exact (hsp.1 t (by omega)).2
        · exact hbox t ht
      have hL'_pos : 0 < R' → 1 ≤ L' ∧ L' ≤ s.mem (posArr + (j + 1 - 1)) := by
        intro hR'pos
        dsimp only [L', R'] at hR'pos ⊢; split_ifs with hupd
        · exact ⟨by omega, by simp [p]⟩
        · obtain ⟨h1, h2⟩ := hL_pos (by omega)
          have := hpos_mono (j - 1) j (by omega) hjM
          exact ⟨h1, by simp; omega⟩
      have ih' := ih (j + 1) L' R' sNext (by omega) (by omega)
        (by dsimp only [L', R']; split_ifs <;> omega)
        (by dsimp only [R']; split_ifs <;> omega)
        hL'_pos hbox' hfr
        (fun a ha ↦ by dsimp only [sNext]; rw [Function.update_of_ne (by omega)]; exact hpre a ha)
        (fun u hu ↦ by
          dsimp only [sNext]
          by_cases huj : u = j
          · subst huj; rw [Function.update_self]; exact hk_eq_arrLcp
          · rw [Function.update_of_ne (by omega)]; exact hZprev u (by omega))
      have hmul_div : c * (dist / c) ≤ dist := Nat.mul_div_le dist c
      rw [show iterate sparseZStep d (rem + 1) (j, (L, R)) =
            sparseZStep (d, (j, (L, R))) >>= iterate sparseZStep d rem from rfl]
      refine ⟨validHistory_bind_step hstep_hv (by rw [hstep_st, hstep_res]; exact ih'.1),
        ?_, ?_,
        by rw [StateTransitionSpec.clientState_bind, hstep_st, hstep_res]; exact ih'.2.2.2.1,
        fun a ha ↦ by
          rw [StateTransitionSpec.clientState_bind, hstep_st, hstep_res]
          exact ih'.2.2.2.2.1 a ha,
        fun u hu ↦ by
          rw [StateTransitionSpec.clientState_bind, hstep_st, hstep_res]
          exact ih'.2.2.2.2.2 u hu⟩
      · rw [memoryCost_bind', hstep_st, hstep_res]
        have hih := ih'.2.1
        have hstep_c : c * memoryCost (sparseZStep (d, (j, (L, R)))) sc ≤
            11 * c + 5 * (R' - R) := by
          have h1 : c * memoryCost (sparseZStep (d, (j, (L, R)))) sc ≤
              c * (11 + 5 * (dist / c)) := Nat.mul_le_mul_left c hstep_cost
          have h2 : c * (11 + 5 * (dist / c)) = 11 * c + 5 * (c * (dist / c)) := by ring
          omega
        have hR_le_R' : R ≤ R' := by dsimp only [R']; split_ifs <;> omega
        have hR'_le_n : R' ≤ n := by dsimp only [R']; split_ifs <;> omega
        have hmul_add : c * (memoryCost (sparseZStep (d, (j, (L, R)))) sc +
            memoryCost (iterate sparseZStep d rem (j + 1, (L', R'))) sNext) =
            c * memoryCost (sparseZStep (d, (j, (L, R)))) sc +
            c * memoryCost (iterate sparseZStep d rem (j + 1, (L', R'))) sNext := by ring
        have h11 : 11 * c * (rem + 1) = 11 * c + 11 * c * rem := by ring
        omega
      · rw [iterationWork, hstep_st, hstep_res, hwork_step]
        have hih := ih'.2.2.1
        have hR_le_R' : R ≤ R' := by dsimp only [R']; split_ifs <;> omega
        have hR'_le_n : R' ≤ n := by dsimp only [R']; split_ifs <;> omega
        have hmul_add : c * (dist / c + 1 +
            iterationWork sparseZStep sparseZStepWork d rem (j + 1, (L', R')) sNext + 1) =
            c * (dist / c) + 2 * c +
            c * iterationWork sparseZStep sparseZStepWork d rem (j + 1, (L', R')) sNext := by ring
        have hcr : 2 * c * (rem + 1) = 2 * c + 2 * c * rem := by ring
        omega
  have hF := hgo (M - 1) 1 0 0 s le_rfl (by omega) le_rfl (Nat.zero_le n)
    (fun h ↦ by omega) (fun _ h ↦ by omega) rfl (fun _ _ ↦ rfl)
    (fun u hu ↦ by
      have hu0 : u = 0 := by omega
      subst hu0; rw [hZ0, hpos0, arrLcp_zero])
  have hcost_div : memoryCost (iterate sparseZStep d (M - 1) (1, (0, 0))) s ≤
      11 * M + 5 * (n / c) := by
    have h1 := hF.2.1
    have hrem : 5 * (n - 0) ≤ 5 * (c * (n / c) + c) := by
      have hdm := Nat.div_add_mod n c
      have hml := Nat.mod_lt n (show 0 < c by omega)
      omega
    have hmul : c * memoryCost (iterate sparseZStep d (M - 1) (1, (0, 0))) s ≤
        c * (11 * (M - 1) + 5 * (n / c) + 5) := by
      have : c * (11 * (M - 1) + 5 * (n / c) + 5) =
          11 * c * (M - 1) + 5 * (c * (n / c) + c) := by ring
      omega
    have hle := Nat.le_of_mul_le_mul_left hmul (show 0 < c by omega)
    omega
  have hwork_div : iterationWork sparseZStep sparseZStepWork d (M - 1) (1, (0, 0)) s ≤
      2 * M + n / c := by
    have h1 := hF.2.2.1
    have hdm := Nat.div_add_mod n c
    have hml := Nat.mod_lt n (show 0 < c by omega)
    have hmul : c * iterationWork sparseZStep sparseZStepWork d (M - 1) (1, (0, 0)) s ≤
        c * (2 * M + n / c) := by
      have : c * (2 * M + n / c) = 2 * c * (M - 1) + 2 * c + c * (n / c) := by
        have hM : M = (M - 1) + 1 := by omega
        conv_lhs => rw [hM]
        ring
      omega
    exact Nat.le_of_mul_le_mul_left hmul (show 0 < c by omega)
  exact ⟨hF.1, by omega, hwork_div, hF.2.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2⟩

private theorem clear3_props (mem : ℕ → ℕ) (fr M K : ℕ) :
    let m3 := clear (clear (clear mem fr M) (fr + M) K) (fr + M + K) K
    (∀ a < fr, m3 a = mem a) ∧ (∀ k < K, m3 (fr + M + k) = 0) ∧
    (∀ k < K, m3 (fr + M + K + k) = 0) := by
  refine ⟨fun a ha ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩ <;> (unfold clear; split_ifs <;> omega)

/-! ## Full Specification of `packedSparseZProg` -/

/-- Exact specification of `packedSparseZProg`: computes `Zval[j] = lcp T (T.drop posArr[j])` for
all `j < M` in `O(M + n / m + n / c)` memory operations, returning `Zval = s.frontier`. -/
theorem packedSparseZProg_spec
    {T : List ℕ} {w base n b c fdTbl posArr M m thr : ℕ} {s : Memory.State}
    (hn : n = T.length) (hb : 0 < b) (hc : 1 ≤ c) (hcb : c * b < w) (hm : 0 < m) (hM1 : 1 ≤ M)
    (hread : ∀ j (hj : j < T.length), readPacked base b w s.mem j = T[j]'hj)
    (hpack : base + packedWords n b w ≤ s.frontier)
    (hfd_front : fdTbl + 2 ^ (c * b) ≤ s.frontier)
    (hpos_front : posArr + M ≤ s.frontier)
    (hfd : ∀ x < 2 ^ (c * b), s.mem (fdTbl + x) = firstNonzeroChunk b c x)
    (hpos0 : s.mem (posArr + 0) = 0)
    (hpos_lt : ∀ u < M, s.mem (posArr + u) < n)
    (hpos_mono : ∀ u v, u < v → v < M → s.mem (posArr + u) < s.mem (posArr + v))
    (hsparse : ∀ j₁ j₂ j₃, j₁ < j₂ → j₂ < j₃ → j₃ < M →
      s.mem (posArr + j₁) / m < s.mem (posArr + j₃) / m)
    (hpos_thr : ∀ u < M, thr ≤ lcp T (T.drop (s.mem (posArr + u))))
    (hcomplete : ∀ q < n, thr ≤ lcp T (T.drop q) → ∃ u < M, s.mem (posArr + u) = q)
    (hfitF : Fits w (s.frontier + M + 2 * (n / m + 2) + 2))
    (hfitN : Fits w (n + 1)) :
    let d := ((((base, n), (b, w)), ((c, fdTbl), (posArr, M))), (m, thr))
    let Zval := (Memory.spec 0).clientResult s (packedSparseZProg d)
    let s' := (Memory.spec 0).clientState s (packedSparseZProg d)
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (packedSparseZProg d)) ∧
    memoryCost (packedSparseZProg d) s ≤ 15 * M + 2 * (n / m + 2) + 5 * (n / c) + 4 ∧
    Zval = s.frontier ∧
    s'.frontier = s.frontier + M + 2 * (n / m + 2) ∧
    (∀ a < s.frontier, s'.mem a = s.mem a) ∧
    ∀ u < M, s'.mem (Zval + u) = lcp T (T.drop (s.mem (posArr + u))) := by
  set numBlks := n / m + 2; set Zval := s.frontier
  set blk1 := s.frontier + M; set blk2 := s.frontier + M + numBlks
  set s1 := (Memory.spec 0).clientState s (Memory.alloc M)
  set s2 := (Memory.spec 0).clientState s1 (Memory.alloc numBlks)
  set s3 := (Memory.spec 0).clientState s2 (Memory.alloc numBlks)
  have hs1_fr : s1.frontier = s.frontier + M := rfl
  have hs2_fr : s2.frontier = s.frontier + M + numBlks := rfl
  have hs3_fr : s3.frontier = s.frontier + M + 2 * numBlks := by
    change s.frontier + M + numBlks + numBlks = _; omega
  have hcl := clear3_props s.mem s.frontier M numBlks
  have hs3_pres : ∀ a < s.frontier, s3.mem a = s.mem a := hcl.1
  have hs3_zero1 : ∀ k < numBlks, s3.mem (blk1 + k) = 0 := hcl.2.1
  have hs3_zero2 : ∀ k < numBlks, s3.mem (blk2 + k) = 0 := hcl.2.2
  have hFB := fillBlkLoop_spec (w := w) (blk1 := blk1) (blk2 := blk2) (posArr := posArr)
    (m := m) (n := n) (M := M) (s := s3) hm
    (fun j hj ↦ by rw [hs3_pres _ (by omega)]; exact hpos_lt j hj)
    (fun i j hij hj ↦ by
      rw [hs3_pres _ (by omega), hs3_pres _ (by omega)]; exact hpos_mono i j hij hj)
    (fun j₁ j₂ j₃ h1 h2 h3 ↦ by
      rw [hs3_pres _ (by omega), hs3_pres _ (by omega)]; exact hsparse j₁ j₂ j₃ h1 h2 h3)
    (Or.inl (by omega)) (Or.inl (by omega)) (by omega) (by rw [hs3_fr]; omega)
    (by rw [hs3_fr]; omega) hs3_zero1 hs3_zero2 (hfitF.of_le (by omega))
  set s4 := (Memory.spec 0).clientState s3 (iterate fillBlkStep ((blk1, blk2), (posArr, m)) M 0)
  have hs4_fr : s4.frontier = s.frontier + M + 2 * numBlks := hFB.2.2.1.trans hs3_fr
  have hs4_pres : ∀ a < s.frontier, s4.mem a = s.mem a := fun a ha ↦
    (hFB.2.2.2.1 a (Or.inl (by omega)) (Or.inl (by omega))).trans (hs3_pres a ha)
  set s5 : Memory.State := ⟨Function.update s4.mem Zval n, s4.frontier⟩
  have hs5_pres : ∀ a < s.frontier, s5.mem a = s.mem a := fun a ha ↦ by
    dsimp only [s5]; rw [Function.update_of_ne (by omega)]; exact hs4_pres a ha
  have hs5_blk1 : ∀ k < numBlks, s5.mem (blk1 + k) = s4.mem (blk1 + k) := fun k hk ↦ by
    dsimp only [s5]; exact Function.update_of_ne (by omega) _ _
  have hs5_blk2 : ∀ k < numBlks, s5.mem (blk2 + k) = s4.mem (blk2 + k) := fun k hk ↦ by
    dsimp only [s5]; exact Function.update_of_ne (by omega) _ _
  have hw : 0 < w := by have : 1 * b ≤ c * b := Nat.mul_le_mul_right b hc; omega
  have harrLcp_s5 : ∀ q < n, arrLcp (readPacked base b w s5.mem) n q = lcp T (T.drop q) := by
    intro q hq; rw [hn]
    exact arrLcp_eq_lcp_drop (by omega) fun j hj ↦ by
      rw [readPacked_congr (base := base) (N := n) (k := b) (w := w) hw
        (fun a ha ↦ hs5_pres a (by omega)) (by omega)]
      exact hread j hj
  have hSZ := sparseZLoop_spec (w := w) (base := base) (n := n) (b := b) (c := c) (fdTbl := fdTbl)
    (posArr := posArr) (Zval := Zval) (blk1 := blk1) (blk2 := blk2) (m := m) (thr := thr)
    (M := M) (s := s5) hb hc hcb hm hM1
    (by dsimp only [s5]; rw [hs4_fr]; omega) (by dsimp only [s5]; rw [hs4_fr]; omega)
    (by dsimp only [s5]; rw [hs4_fr]; omega) (by dsimp only [s5]; rw [hs4_fr]; omega)
    (by dsimp only [s5]; rw [hs4_fr]; omega) (by dsimp only [s5]; rw [hs4_fr]; omega)
    (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))
    (Or.inl (by omega)) (Or.inl (by omega))
    (fun x hx ↦ by rw [hs5_pres _ (by omega)]; exact hfd x hx)
    (by rw [hs5_pres _ (by omega)]; exact hpos0)
    (fun u hu ↦ by rw [hs5_pres _ (by omega)]; exact hpos_lt u hu)
    (fun u v huv hv ↦ by
      rw [hs5_pres _ (by omega), hs5_pres _ (by omega)]; exact hpos_mono u v huv hv)
    (fun u hu ↦ by
      rw [hs5_pres _ (by omega), harrLcp_s5 _ (hpos_lt u hu)]; exact hpos_thr u hu)
    (fun q hq hqthr ↦ by
      rw [harrLcp_s5 q hq] at hqthr
      obtain ⟨u, hu, heq⟩ := hcomplete q hq hqthr
      exact ⟨u, hu, (hs5_pres _ (by omega)).trans heq⟩)
    (fun k hk ↦ by rw [hs5_blk1 k hk, hs5_blk2 k hk]; exact hFB.2.2.2.2.1 k hk)
    (fun u hu ↦ by
      dsimp only
      have hblt : s.mem (posArr + u) / m < numBlks :=
        lt_of_le_of_lt (Nat.div_le_div_right (hpos_lt u hu).le) (by omega)
      have hpu : s5.mem (posArr + u) = s.mem (posArr + u) := hs5_pres _ (by omega)
      rw [hpu, hs5_blk1 _ hblt, hs5_blk2 _ hblt]
      have hbu : (0 < s4.mem (blk1 + s.mem (posArr + u) / m) ∧
            s4.mem (blk1 + s.mem (posArr + u) / m) = u + 1) ∨
          (0 < s4.mem (blk1 + s.mem (posArr + u) / m) ∧
            s3.mem (posArr + (s4.mem (blk1 + s.mem (posArr + u) / m) - 1)) ≠
              s.mem (posArr + u) ∧
            s4.mem (blk2 + s.mem (posArr + u) / m) = u + 1) := by
        have h := hFB.2.2.2.2.2 u hu; dsimp only at h; rwa [hs3_pres _ (by omega)] at h
      rcases hbu with h1 | ⟨h1, h2, h3⟩
      · exact Or.inl h1
      · have hb1_le : s4.mem (blk1 + s.mem (posArr + u) / m) ≤ M := (hFB.2.2.2.2.1 _ hblt).1
        rw [hs3_pres _ (by omega)] at h2; rw [hs5_pres _ (by omega)]
        exact Or.inr ⟨h1, h2, h3⟩)
    (by dsimp only [s5]; rw [Nat.add_zero, Function.update_self]) hfitN
  have hst_all : (Memory.spec 0).clientState s
      (packedSparseZProg ((((base, n), (b, w)), ((c, fdTbl), (posArr, M))), (m, thr))) =
      (Memory.spec 0).clientState s5
        (iterate sparseZStep
          ((((base, n), (b, w)), ((c, fdTbl), (posArr, Zval))), ((blk1, blk2), (m, thr)))
          (M - 1) (1, (0, 0))) := by
    unfold packedSparseZProg; dsimp only
    rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
      StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
      StateTransitionSpec.clientState_bind, clientState_write,
      StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]; rfl
  have hres_all : (Memory.spec 0).clientResult s
      (packedSparseZProg ((((base, n), (b, w)), ((c, fdTbl), (posArr, M))), (m, thr))) = Zval := by
    unfold packedSparseZProg; dsimp only
    rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_bind,
      StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_bind,
      StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_bind,
      StateTransitionSpec.clientResult_pure]; rfl
  refine ⟨?_, ?_, hres_all, ?_, ?_, ?_⟩
  · unfold packedSparseZProg; dsimp only
    refine validHistory_bind_step (validHistory_alloc (hfitF.of_le (by omega)))
      (validHistory_bind_step (validHistory_alloc (hfitF.of_le (by rw [hs1_fr]; omega)))
        (validHistory_bind_step (validHistory_alloc (hfitF.of_le (by rw [hs2_fr]; omega)))
          (validHistory_bind_step hFB.1 (validHistory_write_bind
            (show Zval < s4.frontier by rw [hs4_fr]; omega) (hfitN.of_le (by omega))
            (validHistory_bind_step hSZ.1 (validHistory_pure w _ _))))))
  · unfold packedSparseZProg; dsimp only
    rw [memoryCost_bind', memoryCost_alloc, memoryCost_bind', memoryCost_alloc,
      memoryCost_bind', memoryCost_alloc, memoryCost_bind', memoryCost_bind',
      memoryCost_write, clientState_write, memoryCost_bind', memoryCost_pure, Nat.add_zero]
    change M + 1 + (numBlks + 1 + (numBlks + 1 + (memoryCost (iterate fillBlkStep
      ((blk1, blk2), (posArr, m)) M 0) s3 + (1 + memoryCost (iterate sparseZStep
        ((((base, n), (b, w)), ((c, fdTbl), (posArr, Zval))), ((blk1, blk2), (m, thr)))
        (M - 1) (1, (0, 0))) s5)))) ≤ _
    have c1 := hFB.2.1; have c2 := hSZ.2.1; omega
  · rw [hst_all, hSZ.2.2.2.1]; exact hs4_fr
  · intro a ha; rw [hst_all]
    exact (hSZ.2.2.2.2.1 a (Or.inl (by omega))).trans (hs5_pres a ha)
  · intro u hu; rw [hres_all, hst_all, hSZ.2.2.2.2.2 u hu, hs5_pres _ (by omega)]
    exact harrLcp_s5 _ (hpos_lt u hu)

/-! ## Uniform Word RAM Realization Certificates -/

/-- Uniform `Realizes .exact` certificate for `fillBlkStep`. -/
private theorem realizes_fillBlkStep :
    Realizes .exact fillBlkStep
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w p sc ↦
        let (((blk1, blk2), (posArr, m)), j) := p
        1 ≤ w ∧ 1 ≤ m ∧ Fits w (posArr + j + 1) ∧ Fits w (j + 2) ∧
        Fits w (blk1 + sc.mem (posArr + j) / m + 1) ∧
        Fits w (blk2 + sc.mem (posArr + j) / m + 1))
      (fun _ _ ↦ 0) := by
  unfold fillBlkStep
  realize
  all_goals
    rcases d with ⟨⟨⟨blk1, blk2⟩, ⟨posArr, m⟩⟩, j⟩
    rcases h with ⟨hw1, hm1, hfitP, hfitJ, hfit1, hfit2⟩
    dsimp only at *
    first
      | omega
      | exact hfitP.of_le (by omega)
      | exact hfit1.of_le (by omega)
      | exact hfit2.of_le (by omega)

/-- Uniform `Realizes .exact` certificate for `sparseZK0Prog`. -/
private theorem realizes_sparseZK0Prog :
    Realizes .exact sparseZK0Prog
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × (ℕ × ℕ)))))
      (WordEncoding.encode (α := ℕ))
      (fun w d sc ↦
        let (((posArr, Zval), (blk1, blk2)), ((m, thr), (p, (L, R)))) := d
        1 ≤ w ∧ 1 ≤ m ∧ Fits w (p + thr + 1) ∧ Fits w (R + 1) ∧
        (p + thr ≤ R →
          L ≤ p ∧
          Fits w (blk1 + (p - L) / m + 1) ∧ Fits w (blk2 + (p - L) / m + 1) ∧
          (0 < sc.mem (blk1 + (p - L) / m) →
            Fits w (posArr + (sc.mem (blk1 + (p - L) / m) - 1) + 1) ∧
            Fits w (Zval + (sc.mem (blk1 + (p - L) / m) - 1) + 1)) ∧
          (0 < sc.mem (blk2 + (p - L) / m) →
            Fits w (Zval + (sc.mem (blk2 + (p - L) / m) - 1) + 1))))
      (fun _ _ ↦ 0) := by
  unfold sparseZK0Prog
  realize
  all_goals
    rcases d with ⟨⟨⟨posArr, Zval⟩, ⟨blk1, blk2⟩⟩, ⟨⟨m, thr⟩, ⟨p, ⟨L, R⟩⟩⟩⟩
    rcases h with ⟨hw1, hm1, hfitPT, hfitR, hcond⟩
    dsimp only at *
    first
      | omega
      | exact hfitPT.of_le (by omega)
      | (obtain ⟨hLp, hfit1, hfit2, hb1, hb2⟩ := hcond (by omega)
         first
           | omega
           | exact hfit1.of_le (by omega)
           | exact hfit2.of_le (by omega)
           | (have ⟨hp1, hz1⟩ := hb1 (by assumption)
              first | exact hp1.of_le (by omega) | exact hz1.of_le (by omega))
           | (have hz2 := hb2 (by assumption); exact hz2.of_le (by omega)))

/-- Uniform `Realizes .exact` certificate for `sparseZStep`. -/
private theorem realizes_sparseZStep :
    Realizes .exact sparseZStep
      (WordEncoding.encode
        (α := ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × ((ℕ × ℕ) × (ℕ × ℕ))) ×
          (ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (fun w d sc ↦
        let (((((base, n), (b, ww)), ((c, fdTbl), (posArr, Zval))), ((blk1, blk2), (m, thr))),
            (j, (L, R))) := d
        let p := sc.mem (posArr + j)
        let k0 := (Memory.spec 0).clientResult sc
          (sparseZK0Prog (((posArr, Zval), (blk1, blk2)), ((m, thr), (p, (L, R)))))
        w = ww ∧ 1 ≤ w ∧ 1 ≤ b ∧ 1 ≤ c ∧ c * b < w ∧ 1 ≤ m ∧
        p < n ∧ thr ≤ n ∧ R ≤ n ∧
        Fits w (base + packedWords n b w) ∧ Fits w (fdTbl + 2 ^ (c * b) + 2) ∧
        Fits w (posArr + j + 1) ∧ Fits w (Zval + j + 1) ∧
        Fits w (j + 2) ∧ Fits w (2 * n + c + 2) ∧
        (p + thr ≤ R →
          L ≤ p ∧
          Fits w (blk1 + (p - L) / m + 1) ∧ Fits w (blk2 + (p - L) / m + 1) ∧
          (0 < sc.mem (blk1 + (p - L) / m) →
            Fits w (posArr + (sc.mem (blk1 + (p - L) / m) - 1) + 1) ∧
            Fits w (Zval + (sc.mem (blk1 + (p - L) / m) - 1) + 1)) ∧
          (0 < sc.mem (blk2 + (p - L) / m) →
            Fits w (Zval + (sc.mem (blk2 + (p - L) / m) - 1) + 1))) ∧
        p + k0 ≤ n ∧
        ∀ x < 2 ^ (c * b), sc.mem (fdTbl + x) = firstNonzeroChunk b c x)
      sparseZStepWork := by
  unfold sparseZStep
  realize [realizes_sparseZK0Prog, realizes_packedLcpExtendProg]
  all_goals
    rcases d with ⟨⟨⟨⟨⟨base, n⟩, ⟨b, ww⟩⟩, ⟨⟨c, fdTbl⟩, ⟨posArr, Zval⟩⟩⟩,
      ⟨⟨blk1, blk2⟩, ⟨m, thr⟩⟩⟩, ⟨j, ⟨L, R⟩⟩⟩
    rcases h with ⟨rfl, hw1, hb1, hc1, hcb, hm1, hp_lt, hthr_le, hRn, hfitB, hfitFd,
      hfitPos, hfitZ, hfitJ, hfit2N, hcond, hpk0, hfd⟩
    dsimp only [sparseZStepWork] at *
  all_goals
    have hk0_st : (Memory.spec 0).clientState s (sparseZK0Prog
        (((posArr, Zval), (blk1, blk2)), ((m, thr), (s.mem (posArr + j), (L, R))))) = s := by
      unfold sparseZK0Prog; dsimp only; split_ifs
      · rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read]
        split_ifs
        · rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read]
          split_ifs
          · rw [StateTransitionSpec.clientState_bind, clientState_read,
              StateTransitionSpec.clientState_pure]
          · rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read]
            split_ifs
            · rw [StateTransitionSpec.clientState_bind, clientState_read,
                StateTransitionSpec.clientState_pure]
            · rw [StateTransitionSpec.clientState_pure]
        · rw [StateTransitionSpec.clientState_pure]
      · rw [StateTransitionSpec.clientState_pure]
    try rw [hk0_st]
    first
      | done
      | omega
      | exact hfitPos.of_le (by omega)
      | exact hfitZ.of_le (by omega)
      | exact hfit2N.of_le (by omega)
      | (set k0 := (Memory.spec 0).clientResult s (sparseZK0Prog
            (((posArr, Zval), (blk1, blk2)), ((m, thr), (s.mem (posArr + j), (L, R)))))
         set frDummy := max (base + packedWords n b w) (fdTbl + 2 ^ (c * b))
         have hExt := packedLcpExtendProg_spec (w := w) (base := base) (n := n) (b := b) (c := c)
           (fdTbl := fdTbl) (i := s.mem (posArr + j)) (k0 := k0) (s := ⟨s.mem, frDummy⟩)
           hb1 hc1 hcb hpk0 (le_max_left _ _) (le_max_right _ _) hfd
         have hres_eq : (Memory.spec 0).clientResult s
             (packedLcpExtendProg ((((base, n), (b, w)), (c, fdTbl)), (s.mem (posArr + j), k0))) =
             k0 + packedLcpDist base b w n (s.mem (posArr + j)) k0 s.mem :=
           (clientResult_packedLcpExtendProg_mem_congr (((base, n), (b, w)), (c, fdTbl))
             (s.mem (posArr + j)) k0 (s1 := s) (s2 := ⟨s.mem, frDummy⟩) rfl).trans hExt.2.2.2
         have hdist_le : packedLcpDist base b w n (s.mem (posArr + j)) k0 s.mem ≤
             n - (s.mem (posArr + j) + k0) := arrLcpAux_le_sub _ n _ _ _
         rw [hres_eq]; exact hfit2N.of_le (by omega))

/-- Uniform `Realizes .exact` (`¬ReadsWidth`) certificate for `packedSparseZProg` (`O(M + n / m +
n / c)` work). -/
theorem realizes_packedSparseZProg :
    Realizes .exact packedSparseZProg
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w d s ↦
        let ((((base, n), (b, ww)), ((c, fdTbl), (posArr, M))), (m, thr)) := d
        w = ww ∧ 1 ≤ w ∧ 1 ≤ b ∧ 1 ≤ c ∧ c * b < w ∧ 1 ≤ m ∧ 1 ≤ M ∧ thr ≤ n ∧
        base + packedWords n b w ≤ s.frontier ∧ fdTbl + 2 ^ (c * b) ≤ s.frontier ∧
        posArr + M ≤ s.frontier ∧
        (∀ x < 2 ^ (c * b), s.mem (fdTbl + x) = firstNonzeroChunk b c x) ∧
        s.mem (posArr + 0) = 0 ∧ (∀ u < M, s.mem (posArr + u) < n) ∧
        (∀ u v, u < v → v < M → s.mem (posArr + u) < s.mem (posArr + v)) ∧
        (∀ j₁ j₂ j₃, j₁ < j₂ → j₂ < j₃ → j₃ < M →
          s.mem (posArr + j₁) / m < s.mem (posArr + j₃) / m) ∧
        (∀ u < M, thr ≤ arrLcp (readPacked base b w s.mem) n (s.mem (posArr + u))) ∧
        (∀ q < n, thr ≤ arrLcp (readPacked base b w s.mem) n q →
          ∃ u < M, s.mem (posArr + u) = q) ∧
        Fits w (s.frontier + M + 2 * (n / m + 2) + 2) ∧ Fits w (2 * n + c + 2))
      (fun d _ ↦
        let ((((_, n), (_, _)), ((c, _), (_, M))), (m, _)) := d
        4 * M + 2 * (n / m + 2) + n / c) := by
  unfold packedSparseZProg
  realize [realizes_fillBlkStep, realizes_sparseZStep]
  all_goals
    rcases d with ⟨⟨⟨⟨base, n⟩, ⟨b, ww⟩⟩, ⟨⟨c, fdTbl⟩, ⟨posArr, M⟩⟩⟩, ⟨m, thr⟩⟩
    rcases h with ⟨rfl, hw1, hb1, hc1, hcb, hm1, hM1, hthr_le, hpack, hfd_front, hpos_front,
      hfd, hpos0, hpos_lt, hpos_mono, hsparse, hpos_thr, hcomplete, hfitF, hfit2N⟩
    try dsimp only
    try first
      | omega
      | exact hfitF.of_le (by omega)
  · set numBlks := n / m + 2; set Zval := s.frontier
    have hnm0 : 0 ≤ n / m := Nat.zero_le _
    set blk1 := s.frontier + M; set blk2 := s.frontier + M + numBlks
    set s1 := (Memory.spec 0).clientState s (Memory.alloc M)
    set s2 := (Memory.spec 0).clientState s1 (Memory.alloc numBlks)
    set s3 := (Memory.spec 0).clientState s2 (Memory.alloc numBlks)
    have hcl := clear3_props s.mem s.frontier M numBlks
    have hs3_pres : ∀ a < s.frontier, s3.mem a = s.mem a := hcl.1
    apply iterationSafe_of_stepInv
      (I := fun rem (j : ℕ) (sc : Memory.State) ↦
        j + rem = M ∧ ∀ a < s.frontier, sc.mem a = s.mem a)
    · intro rem j sc ⟨hjr, hpre⟩
      dsimp only
      have hpos_j : sc.mem (posArr + j) < n := by
        rw [hpre _ (by omega)]; exact hpos_lt j (by omega)
      have hdiv0 : 0 ≤ sc.mem (posArr + j) / m := Nat.zero_le _
      have hdiv_lt : sc.mem (posArr + j) / m < numBlks :=
        lt_of_le_of_lt (Nat.div_le_div_right hpos_j.le) (by omega)
      refine ⟨⟨hw1, hm1, hfitF.of_le (by omega), hfitF.of_le (by omega),
        hfitF.of_le (by omega), hfitF.of_le (by omega)⟩, ?_, ?_⟩
      · unfold fillBlkStep; dsimp only
        rw [StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read,
          StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read]
        split_ifs <;>
          (rw [StateTransitionSpec.clientResult_bind,
            StateTransitionSpec.clientResult_pure]; omega)
      · intro a ha
        unfold fillBlkStep; dsimp only
        rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read,
          StateTransitionSpec.clientState_bind, clientState_read, clientResult_read]
        split_ifs <;>
          (rw [StateTransitionSpec.clientState_bind, clientState_write,
            StateTransitionSpec.clientState_pure]
           dsimp only; rw [Function.update_of_ne (by omega)]; exact hpre a ha)
    · exact ⟨Nat.zero_add M, hs3_pres⟩
  all_goals
    set numBlks := n / m + 2; set Zval := s.frontier
    have hnm0 : 0 ≤ n / m := Nat.zero_le _
    set blk1 := s.frontier + M; set blk2 := s.frontier + M + numBlks
    set s1 := (Memory.spec 0).clientState s (Memory.alloc M)
    set s2 := (Memory.spec 0).clientState s1 (Memory.alloc numBlks)
    set s3 := (Memory.spec 0).clientState s2 (Memory.alloc numBlks)
    have hs3_fr : s3.frontier = s.frontier + M + 2 * numBlks := by
      change s.frontier + M + numBlks + numBlks = _; omega
    have hcl := clear3_props s.mem s.frontier M numBlks
    have hs3_pres : ∀ a < s.frontier, s3.mem a = s.mem a := hcl.1
    have hs3_zero1 : ∀ k < numBlks, s3.mem (blk1 + k) = 0 := hcl.2.1
    have hs3_zero2 : ∀ k < numBlks, s3.mem (blk2 + k) = 0 := hcl.2.2
    have hFB := fillBlkLoop_spec (w := w) (blk1 := blk1) (blk2 := blk2) (posArr := posArr)
      (m := m) (n := n) (M := M) (s := s3) hm1
      (fun j hj ↦ by rw [hs3_pres _ (by omega)]; exact hpos_lt j hj)
      (fun i j hij hj ↦ by
        rw [hs3_pres _ (by omega), hs3_pres _ (by omega)]; exact hpos_mono i j hij hj)
      (fun j₁ j₂ j₃ h1 h2 h3 ↦ by
        rw [hs3_pres _ (by omega), hs3_pres _ (by omega)]; exact hsparse j₁ j₂ j₃ h1 h2 h3)
      (Or.inl (by omega)) (Or.inl (by omega)) (by omega) (by rw [hs3_fr]; omega)
      (by rw [hs3_fr]; omega) hs3_zero1 hs3_zero2 (hfitF.of_le (by omega))
    set s4 := (Memory.spec 0).clientState s3
      (iterate fillBlkStep ((blk1, blk2), (posArr, m)) M 0)
    have hs4_fr : s4.frontier = s.frontier + M + 2 * numBlks := hFB.2.2.1.trans hs3_fr
    have hs4_pres : ∀ a < s.frontier, s4.mem a = s.mem a := fun a ha ↦
      (hFB.2.2.2.1 a (Or.inl (by omega)) (Or.inl (by omega))).trans (hs3_pres a ha)
    set s5 : Memory.State := ⟨Function.update s4.mem Zval n, s4.frontier⟩
    have hs5_pres : ∀ a < s.frontier, s5.mem a = s.mem a := fun a ha ↦ by
      dsimp only [s5]; rw [Function.update_of_ne (by omega)]; exact hs4_pres a ha
    have hs5_blk1 : ∀ k < numBlks, s5.mem (blk1 + k) = s4.mem (blk1 + k) := fun k hk ↦ by
      dsimp only [s5]; exact Function.update_of_ne (by omega) _ _
    have hs5_blk2 : ∀ k < numBlks, s5.mem (blk2 + k) = s4.mem (blk2 + k) := fun k hk ↦ by
      dsimp only [s5]; exact Function.update_of_ne (by omega) _ _
    have hsc_read5 : ∀ t < n, readPacked base b w s5.mem t = readPacked base b w s.mem t :=
      fun t ht ↦ readPacked_congr (base := base) (N := n) (k := b) (w := w) (by omega)
        (fun a ha ↦ hs5_pres a (by omega)) ht
    have harrLcp5 : ∀ q < n, arrLcp (readPacked base b w s5.mem) n q =
        arrLcp (readPacked base b w s.mem) n q := fun q hq ↦ arrLcp_congr hq hsc_read5
  · apply iterationSafe_of_stepInv
      (I := fun rem (st : ℕ × (ℕ × ℕ)) (sc : Memory.State) ↦
        1 ≤ st.1 ∧ st.1 + rem = M ∧ st.2.1 ≤ st.2.2 ∧ st.2.2 ≤ n ∧
        (0 < st.2.2 → 1 ≤ st.2.1 ∧ st.2.1 ≤ s.mem (posArr + (st.1 - 1))) ∧
        (∀ t < st.2.2 - st.2.1,
          readPacked base b w s.mem t = readPacked base b w s.mem (st.2.1 + t)) ∧
        sc.frontier = s5.frontier ∧
        (∀ a, (a < Zval ∨ Zval + M ≤ a) → sc.mem a = s5.mem a) ∧
        ∀ u < st.1, sc.mem (Zval + u) =
          arrLcp (readPacked base b w s.mem) n (s.mem (posArr + u)))
    · intro rem ⟨j, L, R⟩ sc ⟨hj1, hjr, hLR, hRn, hL_pos, hbox, hfr, hpre, hZprev⟩
      dsimp only at hj1 hjr hLR hRn hL_pos hbox hZprev ⊢
      have hjM : j < M := by omega
      have hsc_pres : ∀ a < s.frontier, sc.mem a = s.mem a := fun a ha ↦
        (hpre a (Or.inl (by omega))).trans (hs5_pres a ha)
      have hsc_b1 : ∀ k < numBlks, sc.mem (blk1 + k) = s4.mem (blk1 + k) := fun k hk ↦
        (hpre _ (Or.inr (by omega))).trans (hs5_blk1 k hk)
      have hsc_b2 : ∀ k < numBlks, sc.mem (blk2 + k) = s4.mem (blk2 + k) := fun k hk ↦
        (hpre _ (Or.inr (by omega))).trans (hs5_blk2 k hk)
      have hsc_read : ∀ t < n, readPacked base b w sc.mem t =
          readPacked base b w s.mem t := fun t ht ↦
        readPacked_congr (base := base) (N := n) (k := b) (w := w) (by omega)
          (fun a ha ↦ hsc_pres a (by omega)) ht
      have harrLcp_sc : ∀ q < n, arrLcp (readPacked base b w sc.mem) n q =
          arrLcp (readPacked base b w s.mem) n q :=
        fun q hq ↦ arrLcp_congr hq hsc_read
      set p := s.mem (posArr + j)
      have hp_lt : p < n := hpos_lt j hjM
      have hL_lt_p : 0 < R → 1 ≤ L ∧ L < p := fun hRpos ↦ by
        obtain ⟨h1, h2⟩ := hL_pos hRpos
        have := hpos_mono (j - 1) j (by omega) hjM; exact ⟨h1, by dsimp only [p]; omega⟩
      have hfr_sc : sc.frontier = s.frontier + M + 2 * numBlks := by
        rw [hfr]; exact hs4_fr
      have hK0 := sparseZK0Prog_spec (w := w) (base := base) (n := n) (b := b)
        (posArr := posArr) (Zval := Zval) (blk1 := blk1) (blk2 := blk2) (m := m)
        (thr := thr) (M := M) (j := j) (p := p) (L := L) (R := R) (s := sc)
        hm1 hj1 hjM (hsc_pres (posArr + j) (by omega)) hp_lt hRn hLR hL_lt_p
        (fun t ht ↦ by rw [hsc_read t (by omega), hsc_read (L + t) (by omega)]; exact hbox t ht)
        (fun u hu ↦ by rw [hsc_pres (posArr + u) (by omega)]; exact hpos_lt u hu)
        (fun u v huv hv ↦ by
          rw [hsc_pres (posArr + u) (by omega), hsc_pres (posArr + v) (by omega)]
          exact hpos_mono u v huv hv)
        (fun u hu ↦ by
          rw [hsc_pres (posArr + u) (by omega), harrLcp_sc _ (hpos_lt u (by omega))]
          exact hZprev u hu)
        (by rw [harrLcp_sc p hp_lt]; exact hpos_thr j hjM)
        (fun q hq hqthr ↦ by
          rw [harrLcp_sc q hq] at hqthr
          obtain ⟨u, hu, heq⟩ := hcomplete q hq hqthr
          exact ⟨u, hu, (hsc_pres (posArr + u) (by omega)).trans heq⟩)
        (fun k hk ↦ by rw [hsc_b1 k hk, hsc_b2 k hk]; exact hFB.2.2.2.2.1 k hk)
        (fun u hu ↦ by
          dsimp only
          have hblt : s.mem (posArr + u) / m < numBlks :=
            lt_of_le_of_lt (Nat.div_le_div_right (hpos_lt u hu).le) (by omega)
          rw [hsc_pres (posArr + u) (by omega), hsc_b1 _ hblt, hsc_b2 _ hblt]
          have h := hFB.2.2.2.2.2 u hu; dsimp only at h
          rw [hs3_pres (posArr + u) (by omega)] at h
          rcases h with h1 | ⟨h1, h2, h3⟩
          · exact Or.inl h1
          · have hb1_le := (hFB.2.2.2.2.1 _ hblt).1
            have hb1_le' : s4.mem (blk1 + s.mem (posArr + u) / m) ≤ M := hb1_le
            rw [hs3_pres _ (by omega)] at h2; rw [hsc_pres _ (by omega)]
            exact Or.inr ⟨h1, h2, h3⟩)
        (by omega) (by omega) (by omega) (by omega)
      set k0 := (Memory.spec 0).clientResult sc
        (sparseZK0Prog (((posArr, Zval), (blk1, blk2)), ((m, thr), (p, (L, R)))))
      have hExt := packedLcpExtendProg_spec (w := w) (base := base) (n := n) (b := b)
        (c := c) (fdTbl := fdTbl) (i := p) (k0 := k0) (s := sc) hb1 hc1 hcb
        hK0.2.2.2.1 (by omega) (by omega)
        (fun x hx ↦ by rw [hsc_pres _ (by omega)]; exact hfd x hx)
      set dist := packedLcpDist base b w n p k0 sc.mem; set k := k0 + dist
      have hk_eq : k = arrLcp (readPacked base b w s.mem) n p := by
        rw [← harrLcp_sc p hp_lt]
        exact (arrLcp_add_k hK0.2.2.2.1 hK0.2.2.2.2.1).symm
      have hpk_le : p + k ≤ n := by
        have := arrLcp_le_sub (readPacked base b w s.mem) n p; omega
      have hst_step : (Memory.spec 0).clientState sc
          (sparseZStep (((((base, n), (b, w)), ((c, fdTbl), (posArr, Zval))),
            ((blk1, blk2), (m, thr))), (j, (L, R)))) =
          ⟨Function.update sc.mem (Zval + j) k, sc.frontier⟩ := by
        unfold sparseZStep; dsimp only
        rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read,
          hsc_pres (posArr + j) (by omega), StateTransitionSpec.clientState_bind, hK0.2.2.1,
          StateTransitionSpec.clientState_bind, hExt.2.2.1, hExt.2.2.2,
          StateTransitionSpec.clientState_bind, clientState_write]
        split_ifs <;> rw [StateTransitionSpec.clientState_pure]
      have hres_step : (Memory.spec 0).clientResult sc
          (sparseZStep (((((base, n), (b, w)), ((c, fdTbl), (posArr, Zval))),
            ((blk1, blk2), (m, thr))), (j, (L, R)))) =
          (j + 1, if R < p + k then (p, p + k) else (L, R)) := by
        unfold sparseZStep; dsimp only
        rw [StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read,
          hsc_pres (posArr + j) (by omega), StateTransitionSpec.clientResult_bind, hK0.2.2.1,
          StateTransitionSpec.clientResult_bind, hExt.2.2.1, hExt.2.2.2,
          StateTransitionSpec.clientResult_bind, clientState_write]
        split_ifs <;> rw [StateTransitionSpec.clientResult_pure]
      refine ⟨⟨rfl, hw1, hb1, hc1, hcb, hm1,
          by rw [hsc_pres (posArr + j) (by omega)]; exact hp_lt, hthr_le, hRn,
          hfitF.of_le (by omega), hfitF.of_le (by omega), hfitF.of_le (by omega),
          hfitF.of_le (by omega), hfitF.of_le (by omega), hfit2N,
          fun hcond ↦ by
            rw [hsc_pres (posArr + j) (by omega)] at hcond ⊢
            have hposR : 0 < R := by have := hpos_mono 0 j (by omega) hjM; omega
            obtain ⟨_, hLp⟩ := hL_lt_p hposR
            dsimp only [p] at hp_lt hLp
            have hdiv0 : 0 ≤ (s.mem (posArr + j) - L) / m := Nat.zero_le _
            have hdiv_lt : (s.mem (posArr + j) - L) / m < numBlks :=
              lt_of_le_of_lt (Nat.div_le_div_right (show s.mem (posArr + j) - L ≤ n by omega))
                (by omega)
            refine ⟨by omega, hfitF.of_le (by omega), hfitF.of_le (by omega),
              fun _ ↦ by
                have h1 := (hFB.2.2.2.2.1 _ hdiv_lt).1
                dsimp only [s4] at hsc_b1; rw [hsc_b1 _ hdiv_lt]
                exact ⟨hfitF.of_le (by omega), hfitF.of_le (by omega)⟩,
              fun _ ↦ by
                have h2 := (hFB.2.2.2.2.1 _ hdiv_lt).2
                dsimp only [s4] at hsc_b2; rw [hsc_b2 _ hdiv_lt]
                exact hfitF.of_le (by omega)⟩,
          by rw [hsc_pres (posArr + j) (by omega)]; exact hK0.2.2.2.1,
          fun x hx ↦ by rw [hsc_pres _ (by omega)]; exact hfd x hx⟩, ?_⟩
      · rw [hst_step, hres_step]; dsimp only
        have hp_pos : 0 < p := by have := hpos_mono 0 j (by omega) hjM; omega
        refine ⟨by omega, by omega, by split_ifs <;> omega, by split_ifs <;> omega,
          fun hR' ↦ by
            split_ifs at hR' ⊢ with hupd
            · exact ⟨by omega, by simp [p]⟩
            · obtain ⟨h1, h2⟩ := hL_pos (by omega)
              have := hpos_mono (j - 1) j (by omega) hjM; exact ⟨h1, by simp; omega⟩,
          fun t ht ↦ by
            split_ifs at ht ⊢
            · have hsp := arrLcp_spec (readPacked base b w s.mem) n p
              exact (hsp.1 t (by omega)).2
            · exact hbox t ht,
          hfr,
          fun a ha ↦ by rw [Function.update_of_ne (by omega)]; exact hpre a ha,
          fun u hu ↦ by
            by_cases huj : u = j
            · subst huj; rw [Function.update_self]; exact hk_eq
            · rw [Function.update_of_ne (by omega)]; exact hZprev u (by omega)⟩
    · dsimp only
      exact ⟨le_rfl, by omega, le_rfl, Nat.zero_le n, fun h ↦ by omega,
        fun _ h ↦ by omega, rfl, fun _ _ ↦ rfl, fun u hu ↦ by
          have hu0 : u = 0 := by omega
          subst hu0
          rw [Nat.add_zero, Function.update_self, hpos0, arrLcp_zero]⟩
  · have hSZ := sparseZLoop_spec (w := w) (base := base) (n := n) (b := b) (c := c)
      (fdTbl := fdTbl) (posArr := posArr) (Zval := Zval) (blk1 := blk1) (blk2 := blk2)
      (m := m) (thr := thr) (M := M) (s := s5) hb1 hc1 hcb hm1 hM1
      (by dsimp only [s5]; rw [hs4_fr]; omega) (by dsimp only [s5]; rw [hs4_fr]; omega)
      (by dsimp only [s5]; rw [hs4_fr]; omega) (by dsimp only [s5]; rw [hs4_fr]; omega)
      (by dsimp only [s5]; rw [hs4_fr]; omega) (by dsimp only [s5]; rw [hs4_fr]; omega)
      (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))
      (Or.inl (by omega)) (Or.inl (by omega))
      (fun x hx ↦ by rw [hs5_pres _ (by omega)]; exact hfd x hx)
      (by rw [hs5_pres _ (by omega)]; exact hpos0)
      (fun u hu ↦ by rw [hs5_pres _ (by omega)]; exact hpos_lt u hu)
      (fun u v huv hv ↦ by
        rw [hs5_pres _ (by omega), hs5_pres _ (by omega)]; exact hpos_mono u v huv hv)
      (fun u hu ↦ by
        rw [hs5_pres _ (by omega), harrLcp5 _ (hpos_lt u hu)]; exact hpos_thr u hu)
      (fun q hq hqthr ↦ by
        rw [harrLcp5 q hq] at hqthr
        obtain ⟨u, hu, heq⟩ := hcomplete q hq hqthr
        exact ⟨u, hu, (hs5_pres _ (by omega)).trans heq⟩)
      (fun k hk ↦ by rw [hs5_blk1 k hk, hs5_blk2 k hk]; exact hFB.2.2.2.2.1 k hk)
      (fun u hu ↦ by
        dsimp only
        have hblt : s.mem (posArr + u) / m < numBlks :=
          lt_of_le_of_lt (Nat.div_le_div_right (hpos_lt u hu).le) (by omega)
        rw [hs5_pres (posArr + u) (by omega), hs5_blk1 _ hblt, hs5_blk2 _ hblt]
        have h := hFB.2.2.2.2.2 u hu; dsimp only at h
        rw [hs3_pres (posArr + u) (by omega)] at h
        rcases h with h1 | ⟨h1, h2, h3⟩
        · exact Or.inl h1
        · have hb1_le := (hFB.2.2.2.2.1 _ hblt).1
          have hb1_le' : s4.mem (blk1 + s.mem (posArr + u) / m) ≤ M := hb1_le
          rw [hs3_pres _ (by omega)] at h2; rw [hs5_pres _ (by omega)]
          exact Or.inr ⟨h1, h2, h3⟩)
      (by dsimp only [s5]; rw [Nat.add_zero, Function.update_self]) (hfit2N.of_le (by omega))
    set cfgZ := ((((base, n), (b, w)), ((c, fdTbl), (posArr, Zval))), ((blk1, blk2), (m, thr)))
    have hweq : ∀ rem st sc, iterationWork sparseZStep
        (fun x sc' ↦ sparseZStepWork (cfgZ, (x.2.1, (x.2.2.1, x.2.2.2))) sc') cfgZ rem st
        sc = iterationWork sparseZStep sparseZStepWork cfgZ rem st sc := by
      intro rem; induction rem with | zero => intros; rfl | succ _ ih =>
        intro _ _; simp only [iterationWork, ih]
    have hwSZ := hSZ.2.2.1
    change iterationWork sparseZStep _ cfgZ (M - 1) (1, (0, 0)) s5 ≤ _; rw [hweq]; omega

end Papers.arxiv_2409_14559

end
