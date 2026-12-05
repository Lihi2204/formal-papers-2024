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

public import Papers.arxiv_2409_14559.LongCoversHelpers
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.ValidProg
import Mathlib.Tactic.Linarith

/-!
# Case B2b Two-Pointer Run Filter for Long Covers (`arXiv:2409.14559`, Section 3.2)

This module implements `filterRunsOccsProg`: in Case B2b (`T[0 .. L)` has period `p` with
`2 * p ≤ c ≤ L < n` and `T[L] ≠ T[L - p]`), given the sorted occurrences `occArr[0 .. numHits)` of
the aperiodic break factor `Q = T[L - c .. L + 1)` and the sorted maximal period-`p` runs
`(runL, runR)[0 .. numRuns)`, a single linear two-pointer scan filters `occArr` in
`O(numHits + numRuns)` Word RAM time to produce the exact sorted, 2-per-`(c + 1)`-block sparse
array `posArr[0 .. M)` of all positions `pos < n` where `T[0 .. L + 1)` occurs in `T`.

## Main definitions

* `Papers.arxiv_2409_14559.filterRunsOccsStep`: one two-pointer step advancing either `i` or `j`.
* `Papers.arxiv_2409_14559.filterRunsOccsProg`: allocates `posArr` and runs the two-pointer scan.

## Main results

* `Papers.arxiv_2409_14559.occursAt_take_succ_L_iff_lcp`: equivalence between `OccursAt
  (T.take (L + 1)) T pos` and `L + 1 ≤ lcp T (T.drop pos)`.
* `Papers.arxiv_2409_14559.filterRunsOccsProg_spec`: exact completeness, strict monotonicity,
  `posArr[0] = 0`, 2-per-`(c + 1)`-block sparsity, and `O(numHits + numRuns)` memory cost.
* `Papers.arxiv_2409_14559.realizes_filterRunsOccsProg`: uniform `Realizes .exact` (`¬ReadsWidth`)
  certificate with `O(numHits + numRuns)` work.
-/

public section

namespace Papers.arxiv_2409_14559

open Cslib.Algorithms.Lean.KMP (IsPeriod)
open Cslib.WordRAM
open Cslib.WordRAM.Realization
open scoped Cslib.WordRAM
open Cslib.DataStructure
open Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

/-! ## Pure Equivalence for `T.take (L + 1)` Occurrences -/

/-- `OccursAt (T.take k) T pos ↔ k ≤ lcp T (T.drop pos)` for `1 ≤ k ≤ T.length`. -/
theorem occursAt_take_iff_le_lcp {α : Type*} [DecidableEq α] {T : List α} {k pos : ℕ}
    (hk : 1 ≤ k ∧ k ≤ T.length) :
    OccursAt (T.take k) T pos ↔ k ≤ lcp T (T.drop pos) := by
  have hsp := (lcp_eq_iff (X := T) (Y := T.drop pos) (k := lcp T (T.drop pos))).mp rfl
  have hsp1 : lcp T (T.drop pos) ≤ T.length := hsp.1
  have hsp2 : lcp T (T.drop pos) ≤ T.length - pos := by
    have := hsp.2.1; rwa [List.length_drop] at this
  constructor
  · intro ho
    rw [occursAt_iff_getElem] at ho
    simp only [List.length_take_of_le hk.2] at ho
    have ho1 := ho.1
    by_contra hlt
    have hlt' : lcp T (T.drop pos) < k := by omega
    have hne := hsp.2.2.2 (by omega) (by rw [List.length_drop]; omega)
    rw [List.getElem_drop] at hne
    have hm := ho.2 (lcp T (T.drop pos)) hlt'
    simp only [List.getElem_take] at hm
    exact hne hm.symm
  · intro hle
    rw [occursAt_iff_getElem]
    simp only [List.length_take_of_le hk.2]
    refine ⟨by omega, fun j hj ↦ ?_⟩
    simp only [List.getElem_take]
    have h := congrArg (fun S ↦ S[j]?) hsp.2.2.1
    rw [List.getElem?_eq_getElem (by rw [List.length_take_of_le hsp.1]; omega),
      List.getElem?_eq_getElem (by rw [List.length_take_of_le hsp.2.1]; omega),
      Option.some.injEq, List.getElem_take, List.getElem_take, List.getElem_drop] at h
    exact h.symm

/-- Case B2b exact criterion: for `pos + (L - c)` an occurrence of `Q = subword T (L - c) (L + 1)`
and `j` the first maximal period-`p` run with `pos + L ≤ rR j`, `T.take (L + 1)` occurs at `pos` iff
`j < numRuns ∧ rL j ≤ pos ∧ δ j < p ∧ rL j + δ j ≤ pos ∧ (pos - (rL j + δ j)) % p = 0`. -/
private theorem occursAt_take_succ_L_iff_firstRun {T : List ℕ} {f : ℕ → ℕ}
    {b c p L numRuns pos j : ℕ} {rL rR δ : ℕ → ℕ}
    (hb : 0 < b) (hT_lt : ∀ a ∈ T, a < 2 ^ b)
    (hread : ∀ u (hu : u < T.length), f u = T[u]'hu)
    (hp : 0 < p) (h2p : 2 * p ≤ c) (hcL : c ≤ L) (hLn : L < T.length)
    (hperL : IsPeriod (T.take L) p)
    (hmin : ∀ q, 0 < q → q < p → ¬ IsPeriod (T.take c) q)
    (hruns_max : ∀ u < numRuns, IsMaxPeriodRun f T.length p c (rL u) (rR u))
    (hruns_ord : ∀ u, u + 1 < numRuns →
      rR u ≤ rL (u + 1) + p - 1 ∧ rL u < rL (u + 1) ∧ rR u < rR (u + 1))
    (hruns_comp : ∀ a b', IsMaxPeriodRun f T.length p c a b' →
      ∃ u < numRuns, rL u = a ∧ rR u = b')
    (hδ_eq : ∀ u < numRuns,
      δ u = firstShiftMatch b p (packFactor b (T.take p))
        (packFactor b (subword T (rL u) (rL u + 2 * p))))
    (hoccQ : OccursAt (subword T (L - c) (L + 1)) T (pos + (L - c)))
    (hj_le : j ≤ numRuns)
    (hj_prev : ∀ u < j, rR u < pos + L)
    (hj_cur : j < numRuns → pos + L ≤ rR j) :
    OccursAt (T.take (L + 1)) T pos ↔
      j < numRuns ∧ rL j ≤ pos ∧ δ j < p ∧ rL j + δ j ≤ pos ∧ (pos - (rL j + δ j)) % p = 0 := by
  have hord_trans : ∀ u₁ u₂, u₁ < u₂ → u₂ < numRuns →
      rR u₁ ≤ rL u₂ + p - 1 ∧ rL u₁ < rL u₂ ∧ rR u₁ < rR u₂ := by
    intro u₁ u₂ h12 h2
    induction h12 with
    | refl => exact hruns_ord u₁ h2
    | @step k hk ih =>
      obtain ⟨h1, h2', h3'⟩ := ih (by omega)
      obtain ⟨h4, h5, h6⟩ := hruns_ord k h2
      have hMk1 := (hruns_max k (by omega)).1
      change rR u₁ ≤ rL (k + 1) + p - 1 ∧ rL u₁ < rL (k + 1) ∧ rR u₁ < rR (k + 1)
      exact ⟨by omega, by omega, by omega⟩
  have hrun_per : ∀ u (hu : u < numRuns), ∀ i, rL u ≤ i → ∀ hi2 : i + p < rR u,
      T[i]'(by have := (hruns_max u hu).2.1; omega) =
      T[i + p]'(by have := (hruns_max u hu).2.1; omega) := by
    intro u hu i hi1 hi2
    have hM := hruns_max u hu
    have hM2 := hM.2.1
    rw [← hread i (by omega), ← hread (i + p) (by omega)]
    exact hM.2.2.1 i hi1 hi2
  have hQlen : (subword T (L - c) (L + 1)).length = c + 1 := by
    rw [length_subword_of_le (by omega)]; omega
  have hposL1 : pos + (L + 1) ≤ T.length := by have := hoccQ.1; rw [hQlen] at this; omega
  constructor
  · intro hocc
    have hoccL : OccursAt (T.take L) T pos := by
      rw [occursAt_iff_getElem]
      simp only [List.length_take_of_le (show L ≤ T.length by omega)]
      refine ⟨by omega, fun t ht ↦ ?_⟩
      simp only [List.getElem_take]
      have h := hocc.getElem (j := t) (by rw [List.length_take_of_le (by omega)]; omega)
      simpa only [List.getElem_take] using h
    obtain ⟨a, b', hMab, ha_le, hb_ge⟩ := exists_maxPeriodRun_of_occursAt hread hp hcL le_rfl
      hLn.le hperL hoccL
    obtain ⟨u, hu, rfl, rfl⟩ := hruns_comp a b' hMab
    have huj : u = j := by
      rcases lt_trichotomy u j with hlt | rfl | hgt
      · have := hj_prev u hlt; omega
      · rfl
      · have hjlt : j < numRuns := by omega
        have hjR := hj_cur hjlt
        have ho := hord_trans j u hgt hu
        omega
    subst huj
    have hMj := hruns_max u hu
    have hMj1 := hMj.1
    have hsh := (occursAt_take_iff_shift_in_period hb hT_lt hp h2p hcL hLn.le hperL hmin
      (by omega) hMj.2.1 (hrun_per u hu) (by omega) le_rfl ha_le hb_ge).mp hoccL
    rw [← hδ_eq u hu] at hsh
    exact ⟨hu, ha_le, hsh⟩
  · rintro ⟨hjlt, hrL_le, hδ, hsle, hmod0⟩
    have hMj := hruns_max j hjlt
    have hMj1 := hMj.1
    have hjR := hj_cur hjlt
    have hoccL : OccursAt (T.take L) T pos := by
      apply (occursAt_take_iff_shift_in_period hb hT_lt hp h2p hcL hLn.le hperL hmin
        (by omega) hMj.2.1 (hrun_per j hjlt) (by omega) le_rfl hrL_le hjR).mpr
      rw [← hδ_eq j hjlt]; exact ⟨hδ, hsle, hmod0⟩
    rw [occursAt_iff_getElem]
    simp only [List.length_take_of_le (show L + 1 ≤ T.length by omega)]
    refine ⟨hposL1, fun t ht ↦ ?_⟩
    simp only [List.getElem_take]
    by_cases htL : t < L
    · have h := hoccL.getElem (j := t) (by rw [List.length_take_of_le (by omega)]; exact htL)
      simpa only [List.getElem_take] using h
    · have ht_eq : t = L := by omega
      have hQ := hoccQ.getElem (j := c) (by rw [hQlen]; omega)
      rw [getElem_subword (by rw [hQlen]; omega)] at hQ
      have h1 : pos + (L - c) + c = pos + t := by omega
      have h2 : L - c + c = t := by omega
      simpa only [h1, h2] using hQ

/-! ## Word RAM Program (`filterRunsOccsStep`, `filterRunsOccsProg`) -/

/-- One two-pointer step for Case B2b filtering: advances `j` while `runR[j] < pos + L`, else checks
run membership and shift congruence, optionally writes `pos` to `posArr[M]`, and advances `i`. -/
@[expose] def filterRunsOccsStep
    (d : ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) ×
        ((ℕ × ℕ) × ((ℕ × ℕ) × ℕ))) × (ℕ × (ℕ × ℕ))) : Memory.Prog (ℕ × (ℕ × ℕ)) :=
  let (((((base, b), (w, p)), ((c, L), (occArr, _numHits))),
      ((runL, runR), ((numRuns, shiftTbl), posArr))), (i, (j, M))) := d
  do
    let q ← Memory.read (occArr + i)
    if q < L - c then
      pure (i + 1, (j, M))
    else
      let pos := q - (L - c)
      if j < numRuns then do
        let rR ← Memory.read (runR + j)
        if rR < pos + L then
          pure (i, (j + 1, M))
        else do
          let rL ← Memory.read (runL + j)
          if rL ≤ pos then do
            let blk ← readBlockProg (((base, rL), (b, w)), 2 * p * b)
            let δ ← Memory.read (shiftTbl + blk)
            if δ < p then
              if rL + δ ≤ pos then
                if (pos - (rL + δ)) % p = 0 then do
                  Memory.write (posArr + M) pos
                  pure (i + 1, (j, M + 1))
                else pure (i + 1, (j, M))
              else pure (i + 1, (j, M))
            else pure (i + 1, (j, M))
          else pure (i + 1, (j, M))
      else pure (i + 1, (j, M))

/-- Allocates `posArr` of size `numHits + 1` and filters `occArr[0 .. numHits)` against maximal
period-`p` runs `(runL, runR)[0 .. numRuns)` in `O(numHits + numRuns)` Word RAM time, returning
`(posArr, M)`. -/
def filterRunsOccsProg
    (d : (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × ((ℕ × ℕ) × (ℕ × ℕ))) :
    Memory.Prog (ℕ × ℕ) :=
  let ((((base, b), (w, p)), ((c, L), (occArr, numHits))),
      ((runL, runR), (numRuns, shiftTbl))) := d
  do
    let posArr ← Memory.alloc (numHits + 1)
    let res ← boundedWhile
      (fun (cfg : (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × ((ℕ × ℕ) × ((ℕ × ℕ) × ℕ)))
        (st : ℕ × (ℕ × ℕ)) ↦ st.1 < cfg.1.2.2.2)
      filterRunsOccsStep
      ((((base, b), (w, p)), ((c, L), (occArr, numHits))),
        ((runL, runR), ((numRuns, shiftTbl), posArr)))
      (numHits + numRuns + 1) (0, (0, 0))
    pure (posArr, res.2.2)

/-! ## Correctness & Complexity Specification (`filterRunsOccsProg_spec`) -/

/-- Full specification of `filterRunsOccsProg`: produces `(posArr, M)` in `O(numHits + numRuns)`
memory operations with `posArr[0] = 0`, strict monotonicity, 2-per-`(c + 1)`-block sparsity, and
exact equality with `{pos < n | OccursAt (T.take (L + 1)) T pos}`. -/
theorem filterRunsOccsProg_spec
    {T : List ℕ} {w base n b p c L occArr numHits runL runR numRuns shiftTbl : ℕ}
    {s : Memory.State}
    (hn : n = T.length) (hb : 0 < b) (hp : 1 ≤ p) (h2p : 2 * p ≤ c) (hcL : c ≤ L) (hLn : L < n)
    (h2pb : 2 * p * b < w)
    (hperL : IsPeriod (T.take L) p)
    (hmin : ∀ q, 0 < q → q < p → ¬ IsPeriod (T.take c) q)
    (hbreak : T[L]'(by omega) ≠ T[L - p]'(by omega))
    (hT_lt : ∀ a ∈ T, a < 2 ^ b)
    (hread : ∀ u (hu : u < T.length), readPacked base b w s.mem u = T[u]'hu)
    (hpack : base + packedWords n b w ≤ s.frontier)
    (hocc_f : occArr + numHits ≤ s.frontier)
    (hrunL_f : runL + numRuns ≤ s.frontier)
    (hrunR_f : runR + numRuns ≤ s.frontier)
    (hsh_f : shiftTbl + 2 ^ (2 * p * b) ≤ s.frontier)
    (hocc_mono : ∀ u v, u < v → v < numHits → s.mem (occArr + u) < s.mem (occArr + v))
    (hocc_iff : ∀ q, OccursAt (subword T (L - c) (L + 1)) T q ↔
      ∃ u < numHits, s.mem (occArr + u) = q)
    (hruns_max : ∀ u < numRuns,
      IsMaxPeriodRun (readPacked base b w s.mem) n p c (s.mem (runL + u)) (s.mem (runR + u)))
    (hruns_ord : ∀ u, u + 1 < numRuns →
      s.mem (runR + u) ≤ s.mem (runL + (u + 1)) + p - 1 ∧
      s.mem (runL + u) < s.mem (runL + (u + 1)) ∧
      s.mem (runR + u) < s.mem (runR + (u + 1)))
    (hruns_comp : ∀ a b', IsMaxPeriodRun (readPacked base b w s.mem) n p c a b' →
      ∃ u < numRuns, s.mem (runL + u) = a ∧ s.mem (runR + u) = b')
    (hsh_val : ∀ x < 2 ^ (2 * p * b),
      s.mem (shiftTbl + x) = firstShiftMatch b p (packFactor b (T.take p)) x)
    (hfitF : Fits w (s.frontier + numHits + 2))
    (hfitN : Fits w (n + 1)) :
    let d := ((((base, b), (w, p)), ((c, L), (occArr, numHits))),
      ((runL, runR), (numRuns, shiftTbl)))
    let res := (Memory.spec 0).clientResult s (filterRunsOccsProg d)
    let s' := (Memory.spec 0).clientState s (filterRunsOccsProg d)
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (filterRunsOccsProg d)) ∧
    memoryCost (filterRunsOccsProg d) s ≤ 8 * numHits + 7 * numRuns + 3 ∧
    res.1 = s.frontier ∧
    s'.frontier = s.frontier + (numHits + 1) ∧
    (∀ a < s.frontier, s'.mem a = s.mem a) ∧
    1 ≤ res.2 ∧ res.2 ≤ numHits ∧
    s'.mem (res.1 + 0) = 0 ∧
    (∀ u < res.2, s'.mem (res.1 + u) < n) ∧
    (∀ u v, u < v → v < res.2 → s'.mem (res.1 + u) < s'.mem (res.1 + v)) ∧
    (∀ j₁ j₂ j₃, j₁ < j₂ → j₂ < j₃ → j₃ < res.2 →
      s'.mem (res.1 + j₁) / (c + 1) < s'.mem (res.1 + j₃) / (c + 1)) ∧
    (∀ pos, OccursAt (T.take (L + 1)) T pos ↔ ∃ u < res.2, s'.mem (res.1 + u) = pos) := by
  have hQ_aper : IsAperiodic (subword T (L - c) (L + 1)) :=
    isAperiodic_breakFactor (by omega) h2p hcL (by omega) hperL hmin hbreak
  have hQ_len : (subword T (L - c) (L + 1)).length = c + 1 := by
    rw [length_subword_of_le (by omega)]; omega
  set posArr := s.frontier
  set s1 := (Memory.spec 0).clientState s (Memory.alloc (numHits + 1))
  have hs1_fr : s1.frontier = s.frontier + (numHits + 1) := rfl
  have hs1_pres : ∀ a < s.frontier, s1.mem a = s.mem a := fun a ha ↦ by
    change clear s.mem s.frontier (numHits + 1) a = s.mem a; unfold clear; split_ifs <;> omega
  set cfg := ((((base, b), (w, p)), ((c, L), (occArr, numHits))),
    ((runL, runR), ((numRuns, shiftTbl), posArr)))
  set guard : (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × ((ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) →
      ℕ × (ℕ × ℕ) → Prop := fun cf st ↦ st.1 < cf.1.2.2.2
  set rLf := fun u ↦ s.mem (runL + u)
  set rRf := fun u ↦ s.mem (runR + u)
  set δf := fun u ↦ firstShiftMatch b p (packFactor b (T.take p))
    (packFactor b (subword T (rLf u) (rLf u + 2 * p)))
  have hread_f : ∀ u (hu : u < T.length), readPacked base b w s.mem u = T[u]'hu := hread
  have hocc_lt : ∀ u < numHits, s.mem (occArr + u) + (c + 1) ≤ n := fun u hu ↦ by
    have ho := (hocc_iff _).mpr ⟨u, hu, rfl⟩
    have := ho.1; rw [hQ_len] at this; omega
  have hloop : ∀ fuel i j M (sc : Memory.State),
      i ≤ numHits → j ≤ numRuns → M ≤ i →
      (numHits - i) + (numRuns - j) ≤ fuel →
      sc.frontier = s.frontier + (numHits + 1) →
      (∀ a < s.frontier, sc.mem a = s.mem a) →
      (∀ u < j, i < numHits → rRf u < (s.mem (occArr + i) - (L - c)) + L) →
      (∀ u < M, sc.mem (posArr + u) + (L - c) <
        if h : i < numHits then s.mem (occArr + i) else n + 1) →
      (∀ u < M, sc.mem (posArr + u) < n) →
      (∀ u v, u < v → v < M → sc.mem (posArr + u) < sc.mem (posArr + v)) →
      (∀ pos, (pos + (L - c) < if h : i < numHits then s.mem (occArr + i) else n + 1) →
        (OccursAt (T.take (L + 1)) T pos ↔ ∃ u < M, sc.mem (posArr + u) = pos)) →
      let prog := boundedWhile guard filterRunsOccsStep cfg fuel (i, (j, M))
      let res := (Memory.spec 0).clientResult sc prog
      let sEnd := (Memory.spec 0).clientState sc prog
      (Memory.spec w).ValidHistory sc ((Memory.spec w).clientHistory sc prog) ∧
      memoryCost prog sc ≤ 7 * ((numHits - i) + (numRuns - j)) ∧
      sEnd.frontier = s.frontier + (numHits + 1) ∧
      (∀ a < s.frontier, sEnd.mem a = s.mem a) ∧
      res.2.2 ≤ numHits ∧
      (∀ u < res.2.2, sEnd.mem (posArr + u) < n) ∧
      (∀ u v, u < v → v < res.2.2 → sEnd.mem (posArr + u) < sEnd.mem (posArr + v)) ∧
      (∀ pos, OccursAt (T.take (L + 1)) T pos ↔ ∃ u < res.2.2, sEnd.mem (posArr + u) = pos) := by
    intro fuel; induction fuel with
    | zero =>
      intro i j M sc hi hj hMi hfuel hfr hpre _ hlt_cur hlt hmono hcomp
      have hi_eq : i = numHits := by omega
      dsimp only
      rw [show boundedWhile guard filterRunsOccsStep cfg 0 (i, (j, M)) =
            pure (i, (j, M)) from rfl,
          StateTransitionSpec.clientState_pure, StateTransitionSpec.clientResult_pure]
      dsimp only
      refine ⟨validHistory_pure w sc _, by simp [memoryCost_pure], hfr, hpre, by omega, hlt, hmono,
        fun pos ↦ ?_⟩
      by_cases hpos : pos + (L - c) < n + 1
      · simpa [hi_eq, lt_irrefl] using hcomp pos (by simpa [hi_eq, lt_irrefl] using hpos)
      · constructor
        · intro ho; have := ho.1; rw [List.length_take_of_le (by omega)] at this; omega
        · rintro ⟨u, hu, rfl⟩; have := hlt_cur u hu; simp [hi_eq] at this; omega
    | succ fuel ih =>
      intro i j M sc hi hj hMi hfuel hfr hpre hj_prev hlt_cur hlt hmono hcomp
      dsimp only
      by_cases hi_lt : i < numHits
      · have hgd : guard cfg (i, (j, M)) := hi_lt
        have hbw_step : boundedWhile guard filterRunsOccsStep cfg (fuel + 1) (i, (j, M)) =
            filterRunsOccsStep (cfg, (i, (j, M))) >>=
              boundedWhile guard filterRunsOccsStep cfg fuel := by
          simp [boundedWhile, hgd]
        rw [hbw_step]
        set q := s.mem (occArr + i)
        have hq_sc : sc.mem (occArr + i) = q := hpre _ (by omega)
        have hq_occ : OccursAt (subword T (L - c) (L + 1)) T q :=
          (hocc_iff q).mpr ⟨i, hi_lt, rfl⟩
        have hq_lt_n : q + (c + 1) ≤ n := hocc_lt i hi_lt
        have hnext_bound : ∀ pos, pos + (L - c) <
            (if h : i + 1 < numHits then s.mem (occArr + (i + 1)) else n + 1) →
            pos + (L - c) = q ∨ pos + (L - c) < q ∨
              (q < pos + (L - c) ∧ ¬ OccursAt (subword T (L - c) (L + 1)) T (pos + (L - c))) := by
          intro pos hpos
          rcases lt_trichotomy (pos + (L - c)) q with hltq | heqq | hgtq
          · exact Or.inr (Or.inl hltq)
          · exact Or.inl heqq
          · refine Or.inr (Or.inr ⟨hgtq, fun ho ↦ ?_⟩)
            obtain ⟨u, hu, heq⟩ := (hocc_iff _).mp ho
            by_cases hui : u ≤ i
            · rcases eq_or_lt_of_le hui with rfl | hlt'
              · omega
              · have := hocc_mono u i hlt' hi_lt; omega
            · have hi1 : i + 1 < numHits := by omega
              simp only [hi1, ↓reduceDIte] at hpos
              rcases eq_or_lt_of_le (show i + 1 ≤ u by omega) with rfl | hlt'
              · omega
              · have := hocc_mono (i + 1) u hlt' hu; omega
        have hocc_implies_Q : ∀ pos, OccursAt (T.take (L + 1)) T pos →
            OccursAt (subword T (L - c) (L + 1)) T (pos + (L - c)) := by
          intro pos ho
          rw [occursAt_iff_getElem]; simp only [hQ_len]
          have h1 := ho.1; rw [List.length_take_of_le (by omega)] at h1
          refine ⟨by omega, fun t ht ↦ ?_⟩
          rw [getElem_subword (by rw [hQ_len]; exact ht)]
          have h2 := ho.getElem (j := L - c + t) (by rw [List.length_take_of_le (by omega)]; omega)
          simp only [List.getElem_take] at h2
          simpa only [show pos + (L - c) + t = pos + (L - c + t) by omega] using h2
        by_cases hql : q < L - c
        · have hstep_eq : filterRunsOccsStep (cfg, (i, (j, M))) =
              (Memory.read (occArr + i) >>= fun q' ↦
                if q' < L - c then pure (i + 1, (j, M))
                else
                  if j < numRuns then do
                    let rR ← Memory.read (runR + j)
                    if rR < q' - (L - c) + L then pure (i, (j + 1, M))
                    else do
                      let rL ← Memory.read (runL + j)
                      if rL ≤ q' - (L - c) then do
                        let blk ← readBlockProg (((base, rL), (b, w)), 2 * p * b)
                        let δ ← Memory.read (shiftTbl + blk)
                        if δ < p then
                          if rL + δ ≤ q' - (L - c) then
                            if (q' - (L - c) - (rL + δ)) % p = 0 then do
                              Memory.write (posArr + M) (q' - (L - c))
                              pure (i + 1, (j, M + 1))
                            else pure (i + 1, (j, M))
                          else pure (i + 1, (j, M))
                        else pure (i + 1, (j, M))
                      else pure (i + 1, (j, M))
                  else pure (i + 1, (j, M))) := rfl
          have hst_hv : (Memory.spec w).ValidHistory sc
              ((Memory.spec w).clientHistory sc (filterRunsOccsStep (cfg, (i, (j, M))))) := by
            rw [hstep_eq]
            refine validHistory_read_bind (by omega) ?_
            rw [hq_sc]; simp only [hql, ↓reduceIte]; exact validHistory_pure w sc _
          have hst_cost : memoryCost (filterRunsOccsStep (cfg, (i, (j, M)))) sc ≤ 1 := by
            rw [hstep_eq, memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
              hq_sc]
            simp only [hql, ↓reduceIte, memoryCost_pure]; omega
          have hst_st : (Memory.spec 0).clientState sc (filterRunsOccsStep (cfg, (i, (j, M)))) =
              sc := by
            rw [hstep_eq, StateTransitionSpec.clientState_bind, clientState_read, clientResult_read,
              hq_sc]
            simp only [hql, ↓reduceIte]; rfl
          have hst_res : (Memory.spec 0).clientResult sc (filterRunsOccsStep (cfg, (i, (j, M)))) =
              (i + 1, (j, M)) := by
            rw [hstep_eq, StateTransitionSpec.clientResult_bind, clientState_read,
              clientResult_read, hq_sc]
            simp only [hql, ↓reduceIte, StateTransitionSpec.clientResult_pure]
          have ih' := ih (i + 1) j M sc (by omega) hj (by omega) (by omega) hfr hpre
            (fun u hu hi1 ↦ by
              have hqm := hocc_mono i (i + 1) (Nat.lt_succ_self i) hi1
              have := hj_prev u hu hi_lt; omega)
            (fun u hu ↦ by
              have h1 := hlt_cur u hu; simp only [hi_lt, ↓reduceDIte] at h1
              split_ifs with hi1
              · have := hocc_mono i (i + 1) (Nat.lt_succ_self i) hi1; omega
              · omega)
            hlt hmono
            (fun pos hpos ↦ by
              rcases hnext_bound pos hpos with heqq | hltq | ⟨_, hnoQ⟩
              · omega
              · exact hcomp pos (by simpa [hi_lt] using hltq)
              · constructor
                · intro ho; exact absurd (hocc_implies_Q pos ho) hnoQ
                · rintro ⟨u, hu, rfl⟩
                  have h1 := hlt_cur u hu; simp only [hi_lt, ↓reduceDIte] at h1; omega)
          exact ⟨validHistory_bind_step hst_hv (by rw [hst_st, hst_res]; exact ih'.1),
            by rw [memoryCost_bind', hst_st, hst_res]; have := ih'.2.1; omega,
            by rw [StateTransitionSpec.clientState_bind, hst_st, hst_res]; exact ih'.2.2.1,
            fun a ha ↦ by
              rw [StateTransitionSpec.clientState_bind, hst_st, hst_res]
              exact ih'.2.2.2.1 a ha,
            by rw [StateTransitionSpec.clientResult_bind, hst_st, hst_res]; exact ih'.2.2.2.2.1,
            fun u hu ↦ by
              rw [StateTransitionSpec.clientResult_bind, hst_st, hst_res] at hu
              rw [StateTransitionSpec.clientState_bind, hst_st, hst_res]
              exact ih'.2.2.2.2.2.1 u hu,
            fun u v huv hv ↦ by
              rw [StateTransitionSpec.clientResult_bind, hst_st, hst_res] at hv
              rw [StateTransitionSpec.clientState_bind, hst_st, hst_res]
              exact ih'.2.2.2.2.2.2.1 u v huv hv,
            fun pos ↦ by
              rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientState_bind,
                hst_st, hst_res]
              exact ih'.2.2.2.2.2.2.2 pos⟩
        · set pos := q - (L - c)
          have hpos_add : pos + (L - c) = q := by omega
          have hpos_lt : pos < n := by omega
          by_cases hj_lt : j < numRuns
          · have hrR_sc : sc.mem (runR + j) = rRf j := hpre _ (by omega)
            have hrL_sc : sc.mem (runL + j) = rLf j := hpre _ (by omega)
            have hMj := hruns_max j hj_lt
            have hMj1 : rLf j + c ≤ rRf j := hMj.1
            have hMj2 : rRf j ≤ n := hMj.2.1
            by_cases hadv : rRf j < pos + L
            · have hst_hv : (Memory.spec w).ValidHistory sc
                  ((Memory.spec w).clientHistory sc (filterRunsOccsStep (cfg, (i, (j, M))))) := by
                unfold filterRunsOccsStep; dsimp only [cfg]
                refine validHistory_read_bind (by omega) ?_
                rw [hq_sc]; simp only [hql, hj_lt, ↓reduceIte]
                refine validHistory_read_bind (by omega) ?_
                rw [hrR_sc]; simp only [show rRf j < q - (L - c) + L from hadv, ↓reduceIte]
                exact validHistory_pure w sc _
              have hst_cost : memoryCost (filterRunsOccsStep (cfg, (i, (j, M)))) sc ≤ 2 := by
                unfold filterRunsOccsStep; dsimp only [cfg]
                rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hq_sc]
                simp only [hql, hj_lt, ↓reduceIte]
                rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hrR_sc]
                simp only [show rRf j < q - (L - c) + L from hadv, ↓reduceIte, memoryCost_pure]
                omega
              have hst_st : (Memory.spec 0).clientState sc
                  (filterRunsOccsStep (cfg, (i, (j, M)))) = sc := by
                unfold filterRunsOccsStep; dsimp only [cfg]
                rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read,
                  hq_sc]
                simp only [hql, hj_lt, ↓reduceIte]
                rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read,
                  hrR_sc]
                simp only [show rRf j < q - (L - c) + L from hadv, ↓reduceIte]; rfl
              have hst_res : (Memory.spec 0).clientResult sc
                  (filterRunsOccsStep (cfg, (i, (j, M)))) = (i, (j + 1, M)) := by
                unfold filterRunsOccsStep; dsimp only [cfg]
                rw [StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read,
                  hq_sc]
                simp only [hql, hj_lt, ↓reduceIte]
                rw [StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read,
                  hrR_sc]
                simp only [show rRf j < q - (L - c) + L from hadv, ↓reduceIte,
                  StateTransitionSpec.clientResult_pure]
              have ih' := ih i (j + 1) M sc hi (by omega) hMi (by omega) hfr hpre
                (fun u hu _ ↦ by
                  rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt' | rfl
                  · exact hj_prev u hlt' hi_lt
                  · exact hadv)
                hlt_cur hlt hmono hcomp
              exact ⟨validHistory_bind_step hst_hv (by rw [hst_st, hst_res]; exact ih'.1),
                by rw [memoryCost_bind', hst_st, hst_res]; have := ih'.2.1; omega,
                by rw [StateTransitionSpec.clientState_bind, hst_st, hst_res]; exact ih'.2.2.1,
                fun a ha ↦ by
                  rw [StateTransitionSpec.clientState_bind, hst_st, hst_res]
                  exact ih'.2.2.2.1 a ha,
                by rw [StateTransitionSpec.clientResult_bind, hst_st, hst_res]; exact ih'.2.2.2.2.1,
                fun u hu ↦ by
                  rw [StateTransitionSpec.clientResult_bind, hst_st, hst_res] at hu
                  rw [StateTransitionSpec.clientState_bind, hst_st, hst_res]
                  exact ih'.2.2.2.2.2.1 u hu,
                fun u v huv hv ↦ by
                  rw [StateTransitionSpec.clientResult_bind, hst_st, hst_res] at hv
                  rw [StateTransitionSpec.clientState_bind, hst_st, hst_res]
                  exact ih'.2.2.2.2.2.2.1 u v huv hv,
                fun p' ↦ by
                  rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientState_bind,
                    hst_st, hst_res]
                  exact ih'.2.2.2.2.2.2.2 p'⟩
            · -- `pos + L ≤ rRf j`: check run `j` and advance `i`!
              have hsc_read : ∀ u (hu : u < T.length), readPacked base b w sc.mem u = T[u]'hu :=
                fun u hu ↦ by
                  rw [readPacked_congr (base := base) (N := n) (k := b) (w := w) (by
                    have : 2 * 1 * b ≤ 2 * p * b := by
                      exact Nat.mul_le_mul_right b (Nat.mul_le_mul_left 2 hp)
                    omega) (fun a ha ↦ hpre a (by omega)) (by omega)]
                  exact hread u hu
              have hblk_val : (Memory.spec 0).clientResult sc
                  (readBlockProg (((base, rLf j), (b, w)), 2 * p * b)) =
                  packFactor b (subword T (rLf j) (rLf j + 2 * p)) := by
                rw [clientResult_readBlockProg,
                  readBitSlice_eq_packFactor hb (by omega) (by omega) (by omega) hT_lt hsc_read]
              have hblk_lt :
                  packFactor b (subword T (rLf j) (rLf j + 2 * p)) < 2 ^ (2 * p * b) := by
                have h1 := packFactor_lt (b := b) (S := subword T (rLf j) (rLf j + 2 * p))
                  (fun a ha ↦ by
                    obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem ha; rw [getElem_subword hu]
                    exact hT_lt _ (List.getElem_mem _))
                rw [length_subword_of_le (by omega)] at h1
                simpa only [show rLf j + 2 * p - rLf j = 2 * p by omega] using h1
              have hsh_j : sc.mem (shiftTbl + packFactor b (subword T (rLf j) (rLf j + 2 * p))) =
                  δf j := (hpre _ (by omega)).trans (hsh_val _ hblk_lt)
              have hcrit := occursAt_take_succ_L_iff_firstRun hb hT_lt hread_f (by omega) h2p hcL
                (by omega) hperL hmin (by simpa [hn] using hruns_max) hruns_ord
                (by simpa [hn] using hruns_comp) (fun _ _ ↦ rfl) (by rwa [hpos_add]) hj
                (fun u hu ↦ hj_prev u hu hi_lt) (fun _ ↦ by omega)
              set keep : Prop := rLf j ≤ pos ∧ δf j < p ∧ rLf j + δf j ≤ pos ∧
                (pos - (rLf j + δf j)) % p = 0
              have hkeep_iff : OccursAt (T.take (L + 1)) T pos ↔ keep := by
                rw [hcrit]; simp [keep, hj_lt]
              have hst_hv : (Memory.spec w).ValidHistory sc
                  ((Memory.spec w).clientHistory sc (filterRunsOccsStep (cfg, (i, (j, M))))) := by
                unfold filterRunsOccsStep; dsimp only [cfg]
                refine validHistory_read_bind (by omega) ?_
                rw [hq_sc]; simp only [hql, hj_lt, ↓reduceIte]
                refine validHistory_read_bind (by omega) ?_
                rw [hrR_sc]; simp only [show ¬ rRf j < q - (L - c) + L from hadv, ↓reduceIte]
                refine validHistory_read_bind (by omega) ?_
                rw [hrL_sc]
                split_ifs with h1
                · refine validHistory_bind_step
                    (validHistory_readBlockProg (N := n) (by omega) (by omega) (by omega)) ?_
                  rw [clientState_readBlockProg, hblk_val]
                  refine validHistory_read_bind (by omega) ?_
                  rw [hsh_j]
                  split_ifs
                  · exact validHistory_write_bind (by omega) (hfitN.of_le (by omega))
                      (validHistory_pure w _ _)
                  · exact validHistory_pure w sc _
                  · exact validHistory_pure w sc _
                  · exact validHistory_pure w sc _
                · exact validHistory_pure w sc _
              have hst_cost : memoryCost (filterRunsOccsStep (cfg, (i, (j, M)))) sc ≤ 7 := by
                unfold filterRunsOccsStep; dsimp only [cfg]
                rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hq_sc]
                simp only [hql, hj_lt, ↓reduceIte]
                rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hrR_sc]
                simp only [show ¬ rRf j < q - (L - c) + L from hadv, ↓reduceIte]
                rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hrL_sc]
                split_ifs
                · rw [memoryCost_bind', memoryCost_readBlockProg, clientState_readBlockProg,
                    hblk_val, memoryCost_bind', memoryCost_read, clientState_read,
                    clientResult_read, hsh_j]
                  split_ifs
                  · rw [memoryCost_bind', memoryCost_write, memoryCost_pure]
                  · rw [memoryCost_pure]; omega
                  · rw [memoryCost_pure]; omega
                  · rw [memoryCost_pure]; omega
                · rw [memoryCost_pure]; omega
              set sc' : Memory.State := if keep then
                ⟨Function.update sc.mem (posArr + M) pos, sc.frontier⟩ else sc
              set M' := if keep then M + 1 else M
              have hst_st : (Memory.spec 0).clientState sc
                  (filterRunsOccsStep (cfg, (i, (j, M)))) = sc' := by
                unfold filterRunsOccsStep; dsimp only [cfg, sc', keep, pos]
                rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read,
                  hq_sc]
                simp only [hql, hj_lt, ↓reduceIte]
                rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read,
                  hrR_sc]
                simp only [show ¬ rRf j < q - (L - c) + L from hadv, ↓reduceIte]
                rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read,
                  hrL_sc]
                by_cases h1 : rLf j ≤ q - (L - c)
                · simp only [h1, true_and, ↓reduceIte]
                  rw [StateTransitionSpec.clientState_bind, clientState_readBlockProg, hblk_val,
                    StateTransitionSpec.clientState_bind, clientState_read, clientResult_read,
                    hsh_j]
                  by_cases h2 : δf j < p
                  · simp only [h2, true_and, ↓reduceIte]
                    by_cases h3 : rLf j + δf j ≤ q - (L - c)
                    · simp only [h3, true_and, ↓reduceIte]
                      by_cases h4 : (q - (L - c) - (rLf j + δf j)) % p = 0
                      · simp only [h4, ↓reduceIte]
                        rw [StateTransitionSpec.clientState_bind, clientState_write]; rfl
                      · simp only [h4, ↓reduceIte]; rfl
                    · simp only [h3, false_and, ↓reduceIte]; rfl
                  · simp only [h2, false_and, ↓reduceIte]; rfl
                · simp only [h1, false_and, ↓reduceIte]; rfl
              have hst_res : (Memory.spec 0).clientResult sc
                  (filterRunsOccsStep (cfg, (i, (j, M)))) = (i + 1, (j, M')) := by
                unfold filterRunsOccsStep; dsimp only [cfg, M', keep, pos]
                rw [StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read,
                  hq_sc]
                simp only [hql, hj_lt, ↓reduceIte]
                rw [StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read,
                  hrR_sc]
                simp only [show ¬ rRf j < q - (L - c) + L from hadv, ↓reduceIte]
                rw [StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read,
                  hrL_sc]
                by_cases h1 : rLf j ≤ q - (L - c)
                · simp only [h1, true_and, ↓reduceIte]
                  rw [StateTransitionSpec.clientResult_bind, clientState_readBlockProg, hblk_val,
                    StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read,
                    hsh_j]
                  by_cases h2 : δf j < p
                  · simp only [h2, true_and, ↓reduceIte]
                    by_cases h3 : rLf j + δf j ≤ q - (L - c)
                    · simp only [h3, true_and, ↓reduceIte]
                      by_cases h4 : (q - (L - c) - (rLf j + δf j)) % p = 0
                      · simp only [h4, ↓reduceIte, StateTransitionSpec.clientResult_bind,
                          StateTransitionSpec.clientResult_pure]
                      · simp only [h4, ↓reduceIte, StateTransitionSpec.clientResult_pure]
                    · simp only [h3, false_and, ↓reduceIte, StateTransitionSpec.clientResult_pure]
                  · simp only [h2, false_and, ↓reduceIte, StateTransitionSpec.clientResult_pure]
                · simp only [h1, false_and, ↓reduceIte, StateTransitionSpec.clientResult_pure]
              have hsc'_old : ∀ u < M, sc'.mem (posArr + u) = sc.mem (posArr + u) := fun u hu ↦ by
                dsimp only [sc']; split_ifs
                · exact Function.update_of_ne (by omega) _ _
                · rfl
              have ih' := ih (i + 1) j M' sc' (by omega) hj
                (by dsimp only [M']; split_ifs <;> omega) (by omega)
                (by dsimp only [sc']; split_ifs <;> exact hfr)
                (fun a ha ↦ by
                  dsimp only [sc']; split_ifs
                  · dsimp only; rw [Function.update_of_ne (by omega)]; exact hpre a ha
                  · exact hpre a ha)
                (fun u hu hi1 ↦ by
                  have hqm := hocc_mono i (i + 1) (Nat.lt_succ_self i) hi1
                  have := hj_prev u hu hi_lt; omega)
                (fun u hu ↦ by
                  by_cases hum : u < M
                  · rw [hsc'_old u hum]
                    have h1 := hlt_cur u hum; simp only [hi_lt, ↓reduceDIte] at h1
                    split_ifs with hi1
                    · have := hocc_mono i (i + 1) (Nat.lt_succ_self i) hi1; omega
                    · omega
                  · have hk : keep := by
                      by_contra hnk; dsimp only [M'] at hu; simp [hnk] at hu; omega
                    have hu_eq : u = M := by dsimp only [M'] at hu; simp [hk] at hu; omega
                    subst hu_eq; dsimp only [sc']; simp only [hk, ↓reduceIte, Function.update_self]
                    split_ifs with hi1
                    · have := hocc_mono i (i + 1) (Nat.lt_succ_self i) hi1; omega
                    · omega)
                (fun u hu ↦ by
                  by_cases hum : u < M
                  · rw [hsc'_old u hum]; exact hlt u hum
                  · have hk : keep := by
                      by_contra hnk; dsimp only [M'] at hu; simp [hnk] at hu; omega
                    have hu_eq : u = M := by dsimp only [M'] at hu; simp [hk] at hu; omega
                    subst hu_eq; dsimp only [sc']; simp only [hk, ↓reduceIte, Function.update_self]
                    exact hpos_lt)
                (fun u v huv hv ↦ by
                  by_cases hvm : v < M
                  · rw [hsc'_old u (by omega), hsc'_old v hvm]; exact hmono u v huv hvm
                  · have hk : keep := by
                      by_contra hnk; dsimp only [M'] at hv; simp [hnk] at hv; omega
                    have hv_eq : v = M := by dsimp only [M'] at hv; simp [hk] at hv; omega
                    subst hv_eq; rw [hsc'_old u (by omega)]
                    dsimp only [sc']; simp only [hk, ↓reduceIte, Function.update_self]
                    have h1 := hlt_cur u (by omega); simp only [hi_lt, ↓reduceDIte] at h1; omega)
                (fun p' hp' ↦ by
                  rcases hnext_bound p' hp' with heqq | hltq | ⟨hgtq, hnoQ⟩
                  · have hp'_eq : p' = pos := by omega
                    subst hp'_eq; rw [hkeep_iff]
                    constructor
                    · intro hk
                      refine ⟨M, by dsimp only [M']; simp [hk], ?_⟩
                      dsimp only [sc']; simp [hk]
                    · rintro ⟨u, hu, heq⟩
                      by_cases hum : u < M
                      · rw [hsc'_old u hum] at heq
                        have h1 := hlt_cur u hum; simp only [hi_lt, ↓reduceDIte] at h1; omega
                      · by_contra hnk; dsimp only [M'] at hu; simp [hnk] at hu; omega
                  · rw [hcomp p' (by simpa [hi_lt] using hltq)]
                    constructor
                    · rintro ⟨u, hu, rfl⟩
                      exact ⟨u, by dsimp only [M']; split_ifs <;> omega, hsc'_old u hu⟩
                    · rintro ⟨u, hu, heq⟩
                      by_cases hum : u < M
                      · exact ⟨u, hum, (hsc'_old u hum).symm.trans heq⟩
                      · have hk : keep := by
                          by_contra hnk; dsimp only [M'] at hu; simp [hnk] at hu; omega
                        have hu_eq : u = M := by dsimp only [M'] at hu; simp [hk] at hu; omega
                        subst hu_eq; dsimp only [sc'] at heq; simp [hk] at heq; omega
                  · constructor
                    · intro ho; exact absurd (hocc_implies_Q p' ho) hnoQ
                    · rintro ⟨u, hu, heq⟩
                      by_cases hum : u < M
                      · rw [hsc'_old u hum] at heq
                        have h1 := hlt_cur u hum; simp only [hi_lt, ↓reduceDIte] at h1; omega
                      · have hk : keep := by
                          by_contra hnk; dsimp only [M'] at hu; simp [hnk] at hu; omega
                        have hu_eq : u = M := by dsimp only [M'] at hu; simp [hk] at hu; omega
                        subst hu_eq; dsimp only [sc'] at heq; simp [hk] at heq; omega)
              exact ⟨validHistory_bind_step hst_hv (by rw [hst_st, hst_res]; exact ih'.1),
                by rw [memoryCost_bind', hst_st, hst_res]; have := ih'.2.1; omega,
                by rw [StateTransitionSpec.clientState_bind, hst_st, hst_res]; exact ih'.2.2.1,
                fun a ha ↦ by
                  rw [StateTransitionSpec.clientState_bind, hst_st, hst_res]
                  exact ih'.2.2.2.1 a ha,
                by rw [StateTransitionSpec.clientResult_bind, hst_st, hst_res]; exact ih'.2.2.2.2.1,
                fun u hu ↦ by
                  rw [StateTransitionSpec.clientResult_bind, hst_st, hst_res] at hu
                  rw [StateTransitionSpec.clientState_bind, hst_st, hst_res]
                  exact ih'.2.2.2.2.2.1 u hu,
                fun u v huv hv ↦ by
                  rw [StateTransitionSpec.clientResult_bind, hst_st, hst_res] at hv
                  rw [StateTransitionSpec.clientState_bind, hst_st, hst_res]
                  exact ih'.2.2.2.2.2.2.1 u v huv hv,
                fun p' ↦ by
                  rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientState_bind,
                    hst_st, hst_res]
                  exact ih'.2.2.2.2.2.2.2 p'⟩
          · -- `j = numRuns`: no remaining run can contain `pos`, advance `i`!
            have hnot_occ : ¬ OccursAt (T.take (L + 1)) T pos := by
              have hcrit := occursAt_take_succ_L_iff_firstRun hb hT_lt hread_f (by omega) h2p hcL
                (by omega) hperL hmin (by simpa [hn] using hruns_max) hruns_ord
                (by simpa [hn] using hruns_comp) (fun _ _ ↦ rfl) (by rwa [hpos_add]) hj
                (fun u hu ↦ hj_prev u hu hi_lt) (fun h ↦ absurd h hj_lt)
              rw [hcrit]; rintro ⟨h, _⟩; exact hj_lt h
            have hst_hv : (Memory.spec w).ValidHistory sc
                ((Memory.spec w).clientHistory sc (filterRunsOccsStep (cfg, (i, (j, M))))) := by
              unfold filterRunsOccsStep; dsimp only [cfg]
              refine validHistory_read_bind (by omega) ?_
              rw [hq_sc]; simp only [hql, hj_lt, ↓reduceIte]; exact validHistory_pure w sc _
            have hst_cost : memoryCost (filterRunsOccsStep (cfg, (i, (j, M)))) sc ≤ 1 := by
              unfold filterRunsOccsStep; dsimp only [cfg]
              rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hq_sc]
              simp only [hql, hj_lt, ↓reduceIte, memoryCost_pure]; omega
            have hst_st : (Memory.spec 0).clientState sc
                (filterRunsOccsStep (cfg, (i, (j, M)))) = sc := by
              unfold filterRunsOccsStep; dsimp only [cfg]
              rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read, hq_sc]
              simp only [hql, hj_lt, ↓reduceIte]; rfl
            have hst_res : (Memory.spec 0).clientResult sc
                (filterRunsOccsStep (cfg, (i, (j, M)))) = (i + 1, (j, M)) := by
              unfold filterRunsOccsStep; dsimp only [cfg]
              rw [StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read, hq_sc]
              simp only [hql, hj_lt, ↓reduceIte, StateTransitionSpec.clientResult_pure]
            have ih' := ih (i + 1) j M sc (by omega) hj (by omega) (by omega) hfr hpre
              (fun u hu hi1 ↦ by
                have hqm := hocc_mono i (i + 1) (Nat.lt_succ_self i) hi1
                have := hj_prev u hu hi_lt; omega)
              (fun u hu ↦ by
                have h1 := hlt_cur u hu; simp only [hi_lt, ↓reduceDIte] at h1
                split_ifs with hi1
                · have := hocc_mono i (i + 1) (Nat.lt_succ_self i) hi1; omega
                · omega)
              hlt hmono
              (fun p' hp' ↦ by
                rcases hnext_bound p' hp' with heqq | hltq | ⟨_, hnoQ⟩
                · have hp'_eq : p' = pos := by omega
                  subst hp'_eq
                  constructor
                  · intro ho; exact absurd ho hnot_occ
                  · rintro ⟨u, hu, heq⟩
                    have h1 := hlt_cur u hu; simp only [hi_lt, ↓reduceDIte] at h1; omega
                · exact hcomp p' (by simpa [hi_lt] using hltq)
                · constructor
                  · intro ho; exact absurd (hocc_implies_Q p' ho) hnoQ
                  · rintro ⟨u, hu, rfl⟩
                    have h1 := hlt_cur u hu; simp only [hi_lt, ↓reduceDIte] at h1; omega)
            exact ⟨validHistory_bind_step hst_hv (by rw [hst_st, hst_res]; exact ih'.1),
              by rw [memoryCost_bind', hst_st, hst_res]; have := ih'.2.1; omega,
              by rw [StateTransitionSpec.clientState_bind, hst_st, hst_res]; exact ih'.2.2.1,
              fun a ha ↦ by
                rw [StateTransitionSpec.clientState_bind, hst_st, hst_res]
                exact ih'.2.2.2.1 a ha,
              by rw [StateTransitionSpec.clientResult_bind, hst_st, hst_res]; exact ih'.2.2.2.2.1,
              fun u hu ↦ by
                rw [StateTransitionSpec.clientResult_bind, hst_st, hst_res] at hu
                rw [StateTransitionSpec.clientState_bind, hst_st, hst_res]
                exact ih'.2.2.2.2.2.1 u hu,
              fun u v huv hv ↦ by
                rw [StateTransitionSpec.clientResult_bind, hst_st, hst_res] at hv
                rw [StateTransitionSpec.clientState_bind, hst_st, hst_res]
                exact ih'.2.2.2.2.2.2.1 u v huv hv,
              fun p' ↦ by
                rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientState_bind,
                  hst_st, hst_res]
                exact ih'.2.2.2.2.2.2.2 p'⟩
      · have hngd : ¬ guard cfg (i, (j, M)) := hi_lt
        rw [show boundedWhile guard filterRunsOccsStep cfg (fuel + 1) (i, (j, M)) =
              pure (i, (j, M)) by simp [boundedWhile, hngd],
            StateTransitionSpec.clientState_pure, StateTransitionSpec.clientResult_pure]
        dsimp only
        refine ⟨validHistory_pure w sc _, by simp [memoryCost_pure], hfr, hpre, by omega,
          hlt, hmono, fun pos ↦ ?_⟩
        by_cases hpos : pos + (L - c) < n + 1
        · simpa [hi_lt] using hcomp pos (by simpa [hi_lt] using hpos)
        · constructor
          · intro ho; have := ho.1; rw [List.length_take_of_le (by omega)] at this; omega
          · rintro ⟨u, hu, rfl⟩; have := hlt_cur u hu; simp [hi_lt] at this; omega
  have hL := hloop (numHits + numRuns + 1) 0 0 0 s1 (Nat.zero_le _) (Nat.zero_le _) le_rfl
    (by omega) hs1_fr hs1_pres (fun _ h ↦ by omega) (fun _ h ↦ by omega) (fun _ h ↦ by omega)
    (fun _ _ _ h ↦ by omega)
    (fun pos hpos ↦ by
      constructor
      · intro ho
        have hQ : OccursAt (subword T (L - c) (L + 1)) T (pos + (L - c)) := by
          rw [occursAt_iff_getElem]; simp only [hQ_len]
          have h1 := ho.1; rw [List.length_take_of_le (by omega)] at h1
          refine ⟨by omega, fun t ht ↦ ?_⟩
          rw [getElem_subword (by rw [hQ_len]; exact ht)]
          have h2 := ho.getElem (j := L - c + t) (by rw [List.length_take_of_le (by omega)]; omega)
          simp only [List.getElem_take] at h2
          simpa only [show pos + (L - c) + t = pos + (L - c + t) by omega] using h2
        obtain ⟨u, hu, heq⟩ := (hocc_iff _).mp hQ
        have h0lt : 0 < numHits := by omega
        simp only [h0lt, ↓reduceDIte] at hpos
        rcases Nat.eq_zero_or_pos u with rfl | hu_pos
        · omega
        · have := hocc_mono 0 u hu_pos hu; omega
      · rintro ⟨_, h, _⟩; omega)
  dsimp only [guard, cfg] at hL
  set resL := (Memory.spec 0).clientResult s1
    (boundedWhile (fun cf st ↦ st.1 < cf.1.2.2.2) filterRunsOccsStep
      ((((base, b), (w, p)), ((c, L), (occArr, numHits))),
        ((runL, runR), ((numRuns, shiftTbl), posArr)))
      (numHits + numRuns + 1) (0, (0, 0)))
  set sEnd := (Memory.spec 0).clientState s1
    (boundedWhile (fun cf st ↦ st.1 < cf.1.2.2.2) filterRunsOccsStep
      ((((base, b), (w, p)), ((c, L), (occArr, numHits))),
        ((runL, runR), ((numRuns, shiftTbl), posArr)))
      (numHits + numRuns + 1) (0, (0, 0)))
  have hres_all : (Memory.spec 0).clientResult s (filterRunsOccsProg
      ((((base, b), (w, p)), ((c, L), (occArr, numHits))), ((runL, runR), (numRuns, shiftTbl)))) =
      (posArr, resL.2.2) := by
    unfold filterRunsOccsProg; dsimp only
    rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_bind,
      StateTransitionSpec.clientResult_pure]; rfl
  have hst_all : (Memory.spec 0).clientState s (filterRunsOccsProg
      ((((base, b), (w, p)), ((c, L), (occArr, numHits))), ((runL, runR), (numRuns, shiftTbl)))) =
      sEnd := by
    unfold filterRunsOccsProg; dsimp only
    rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
      StateTransitionSpec.clientState_pure]; rfl
  have h0_occ : OccursAt (T.take (L + 1)) T 0 := occursAt_zero_iff.mpr (List.take_prefix _ _)
  obtain ⟨u0, hu0, heq0⟩ := (hL.2.2.2.2.2.2.2 0).mp h0_occ
  change u0 < resL.2.2 at hu0
  have hM1 : 1 ≤ resL.2.2 := by omega
  have hpos0 : sEnd.mem (posArr + 0) = 0 := by
    rcases Nat.eq_zero_or_pos u0 with rfl | hup
    · exact heq0
    · have := hL.2.2.2.2.2.2.1 0 u0 hup hu0; omega
  refine ⟨?_, ?_, by rw [hres_all], by rw [hst_all]; exact hL.2.2.1,
    fun a ha ↦ by rw [hst_all]; exact hL.2.2.2.1 a ha,
    by rw [hres_all]; exact hM1, by rw [hres_all]; exact hL.2.2.2.2.1,
    by rw [hres_all, hst_all]; exact hpos0,
    fun u hu ↦ by rw [hres_all] at hu ⊢; rw [hst_all]; exact hL.2.2.2.2.2.1 u hu,
    fun u v huv hv ↦ by rw [hres_all] at hv ⊢; rw [hst_all]; exact hL.2.2.2.2.2.2.1 u v huv hv,
    fun j₁ j₂ j₃ h12 h23 h3 ↦ ?_,
    fun pos ↦ by rw [hres_all, hst_all]; exact hL.2.2.2.2.2.2.2 pos⟩
  · unfold filterRunsOccsProg; dsimp only
    exact validHistory_bind_step (validHistory_alloc (hfitF.of_le (by omega)))
      (validHistory_bind_step hL.1 (validHistory_pure w _ _))
  · unfold filterRunsOccsProg; dsimp only
    rw [memoryCost_bind', memoryCost_alloc, memoryCost_bind', memoryCost_pure, Nat.add_zero]
    rw [show (Memory.spec 0).clientResult s (Memory.alloc (numHits + 1)) = posArr from rfl,
      show (Memory.spec 0).clientState s (Memory.alloc (numHits + 1)) = s1 from rfl]
    have hcostL := hL.2.1; omega
  · rw [hres_all] at h3 ⊢; rw [hst_all]
    dsimp only at h3 ⊢
    have hocc_Q_of : ∀ u < resL.2.2,
        OccursAt (subword T (L - c) (L + 1)) T (sEnd.mem (posArr + u) + (L - c)) := fun u hu ↦ by
      have ho := (hL.2.2.2.2.2.2.2 _).mpr ⟨u, hu, rfl⟩
      rw [occursAt_iff_getElem]; simp only [hQ_len]
      have h1 := ho.1; rw [List.length_take_of_le (by omega)] at h1
      refine ⟨by omega, fun t ht ↦ ?_⟩
      rw [getElem_subword (by rw [hQ_len]; exact ht)]
      have h2 := ho.getElem (j := L - c + t) (by rw [List.length_take_of_le (by omega)]; omega)
      simp only [List.getElem_take] at h2
      simpa only [show sEnd.mem (posArr + u) + (L - c) + t =
        sEnd.mem (posArr + u) + (L - c + t) by omega] using h2
    have h12' : sEnd.mem (posArr + j₁) < sEnd.mem (posArr + j₂) :=
      hL.2.2.2.2.2.2.1 j₁ j₂ h12 (by omega)
    have h23' : sEnd.mem (posArr + j₂) < sEnd.mem (posArr + j₃) :=
      hL.2.2.2.2.2.2.1 j₂ j₃ h23 h3
    have hgap := aperiodic_occ_gap_two hQ_aper (by omega) (by omega)
      (hocc_Q_of j₁ (by omega)) (hocc_Q_of j₂ (by omega)) (hocc_Q_of j₃ h3)
    rw [hQ_len] at hgap
    have hdiv : sEnd.mem (posArr + j₁) / (c + 1) + 1 =
        (sEnd.mem (posArr + j₁) + (c + 1)) / (c + 1) :=
      (Nat.add_div_right _ (Nat.succ_pos c)).symm
    have hle := Nat.div_le_div_right (c := c + 1) (show sEnd.mem (posArr + j₁) + (c + 1) ≤
      sEnd.mem (posArr + j₃) by omega)
    omega

/-! ## Uniform Realization Certificates (`realizes_filterRunsOccsProg`) -/

private theorem realizes_filterRunsOccsStep :
    Realizes .exact filterRunsOccsStep
      (WordEncoding.encode (α := ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) ×
        ((ℕ × ℕ) × ((ℕ × ℕ) × ℕ))) × (ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (fun w d s ↦
        let (((((base, b), (ww, p)), ((c, L), (occArr, numHits))),
            ((runL, runR), ((numRuns, shiftTbl), posArr))), (i, (j, M))) := d
        ∃ n, w = ww ∧ 1 ≤ w ∧ 1 ≤ b ∧ 1 ≤ p ∧ 2 * p * b < w ∧ c ≤ L ∧ L < n ∧
          i < numHits ∧ j ≤ numRuns ∧ M ≤ i ∧
          s.mem (occArr + i) ≤ n ∧
          (j < numRuns → s.mem (runL + j) + 2 * p ≤ s.mem (runR + j) ∧ s.mem (runR + j) ≤ n) ∧
          Fits w (base + packedWords n b w) ∧
          Fits w (occArr + numHits + 1) ∧
          Fits w (runL + numRuns + 1) ∧ Fits w (runR + numRuns + 1) ∧
          Fits w (shiftTbl + 2 ^ (2 * p * b) + 2) ∧
          Fits w (posArr + numHits + 1) ∧
          Fits w (numHits + numRuns + 2) ∧ Fits w (2 * n + p + 2) ∧
          ∀ x < 2 ^ (2 * p * b), s.mem (shiftTbl + x) ≤ p)
      (fun _ _ ↦ 0) := by
  unfold filterRunsOccsStep
  realize [realizes_readBlockProg]
  all_goals
    rcases d with ⟨⟨⟨⟨⟨base, b⟩, ⟨ww, p⟩⟩, ⟨⟨c, L⟩, ⟨occArr, numHits⟩⟩⟩,
      ⟨⟨runL, runR⟩, ⟨⟨numRuns, shiftTbl⟩, posArr⟩⟩⟩, ⟨i, ⟨j, M⟩⟩⟩
    rcases h with ⟨n, rfl, hw1, hb1, hp1, h2pb, hcL, hLn, hi, hj, hMi, hq_le, hr_ok,
      hfitB, hfitOcc, hfitRL, hfitRR, hfitSh, hfitPos, hfitM, hfitN, hsh_le⟩
    dsimp only at *
  all_goals
    repeat rw [clientState_readBlockProg] at *
    have hw2 : 2 ≤ w := by
      have : 2 * 1 * 1 ≤ 2 * p * b := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hp1) hb1; omega
    have hb_lt : b < w := by
      have : 2 * b ≤ 2 * p * b := Nat.mul_le_mul_right b (by omega); omega
    have h2p_fit : 2 * p < 2 ^ w := by
      have : 2 * p * 1 ≤ 2 * p * b := Nat.mul_le_mul_left (2 * p) hb1
      exact lt_of_le_of_lt (by omega) (lt_trans h2pb Nat.lt_two_pow_self)
    first
      | omega
      | exact Nat.lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) hw2)
      | exact (show Fits w (2 * p) by unfold Fits; exact h2p_fit)
      | exact lt_trans h2pb Nat.lt_two_pow_self
      | exact hfitOcc.of_le (by omega)
      | exact hfitRL.of_le (by omega)
      | exact hfitRR.of_le (by omega)
      | exact hfitPos.of_le (by omega)
      | exact hfitN.of_le (by omega)
      | (have ⟨hro1, hro2⟩ := hr_ok (by assumption)
         first
           | exact ⟨n, rfl, hw1, by omega, h2pb, by omega, hfitB⟩
           | (have hblk : (Memory.spec 0).clientResult s
                  (readBlockProg (((base, s.mem (runL + j)), (b, w)), 2 * p * b)) <
                  2 ^ (2 * p * b) := by
                rw [clientResult_readBlockProg]; exact readBitSlice_lt _ _ _ _ _ _
              have hδ_le := hsh_le _ hblk
              exact hfitSh.of_le (by omega)))

/-- Uniform `Realizes .exact` (`¬ReadsWidth`) certificate for `filterRunsOccsProg` with work
`numHits + numRuns + 1`. -/
theorem realizes_filterRunsOccsProg :
    Realizes .exact filterRunsOccsProg
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) ×
        ((ℕ × ℕ) × (ℕ × ℕ))))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d s ↦
        let ((((base, b), (ww, p)), ((c, L), (occArr, numHits))),
            ((runL, runR), (numRuns, shiftTbl))) := d
        ∃ n, w = ww ∧ 1 ≤ w ∧ 1 ≤ b ∧ 1 ≤ p ∧ 2 * p * b < w ∧ c ≤ L ∧ L < n ∧
          occArr + numHits ≤ s.frontier ∧ runL + numRuns ≤ s.frontier ∧
          runR + numRuns ≤ s.frontier ∧ shiftTbl + 2 ^ (2 * p * b) ≤ s.frontier ∧
          (∀ u < numHits, s.mem (occArr + u) ≤ n) ∧
          (∀ u < numRuns, s.mem (runL + u) + 2 * p ≤ s.mem (runR + u) ∧ s.mem (runR + u) ≤ n) ∧
          (∀ x < 2 ^ (2 * p * b), s.mem (shiftTbl + x) ≤ p) ∧
          Fits w (base + packedWords n b w) ∧
          Fits w (s.frontier + numHits + 2) ∧
          Fits w (numHits + numRuns + 2) ∧ Fits w (2 * n + p + 2))
      (fun d _ ↦ d.1.2.2.2 + d.2.2.1 + 1) := by
  unfold filterRunsOccsProg
  realize [realizes_filterRunsOccsStep]
  all_goals
    rcases d with ⟨⟨⟨⟨base, b⟩, ⟨ww, p⟩⟩, ⟨⟨c, L⟩, ⟨occArr, numHits⟩⟩⟩,
      ⟨⟨runL, runR⟩, ⟨numRuns, shiftTbl⟩⟩⟩
    rcases h with ⟨n, rfl, hw1, hb1, hp1, h2pb, hcL, hLn, hocc_f, hrunL_f, hrunR_f, hsh_f,
      hocc_le, hruns_ok, hsh_le, hfitB, hfitF, hfitM, hfitN⟩
    dsimp only at *
  all_goals
    try first
      | omega
      | exact hfitF.of_le (by omega)
  · intro hv
    set posArr := s.frontier
    set s1 := (Memory.spec 0).clientState s (Memory.alloc (numHits + 1))
    have hs1_pres : ∀ a < s.frontier, s1.mem a = s.mem a := fun a ha ↦ by
      change clear s.mem s.frontier (numHits + 1) a = s.mem a
      unfold clear; split_ifs <;> omega
    set cfg := ((((base, b), (w, p)), ((c, L), (occArr, numHits))),
      ((runL, runR), ((numRuns, shiftTbl), posArr)))
    have hstep_pres : ∀ (st : ℕ × (ℕ × ℕ)) (sc : Memory.State),
        st.1 < numHits → st.2.1 ≤ numRuns → st.2.2 ≤ st.1 →
        (∀ a < s.frontier, sc.mem a = s.mem a) →
        (∀ a < s.frontier,
          ((Memory.spec 0).clientState sc (filterRunsOccsStep (cfg, st))).mem a = s.mem a) ∧
        let nxt := (Memory.spec 0).clientResult sc (filterRunsOccsStep (cfg, st))
        nxt.1 ≤ numHits ∧ nxt.2.1 ≤ numRuns ∧ nxt.2.2 ≤ nxt.1 ∧
        (numHits - nxt.1) + (numRuns - nxt.2.1) < (numHits - st.1) + (numRuns - st.2.1) := by
      rintro ⟨i, j, M⟩ sc hi hj hMi hpre
      dsimp only at hi hj hMi
      refine ⟨?_, ?_⟩
      · intro a ha
        unfold filterRunsOccsStep; dsimp only [cfg]
        rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read]
        split_ifs
        · exact hpre a ha
        · rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read]
          split_ifs
          · exact hpre a ha
          · rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read]
            split_ifs
            · rw [StateTransitionSpec.clientState_bind, clientState_readBlockProg,
                StateTransitionSpec.clientState_bind, clientState_read, clientResult_read]
              split_ifs
              · rw [StateTransitionSpec.clientState_bind, clientState_write]
                change Function.update sc.mem (posArr + M) _ a = s.mem a
                rw [Function.update_of_ne (by omega)]; exact hpre a ha
              all_goals exact hpre a ha
            · exact hpre a ha
        · exact hpre a ha
      · dsimp only
        unfold filterRunsOccsStep; dsimp only [cfg]
        rw [StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read]
        split_ifs
        · change i + 1 ≤ numHits ∧ j ≤ numRuns ∧ M ≤ i + 1 ∧
            (numHits - (i + 1)) + (numRuns - j) < (numHits - i) + (numRuns - j); omega
        · rw [StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read]
          split_ifs
          · change i ≤ numHits ∧ j + 1 ≤ numRuns ∧ M ≤ i ∧
              (numHits - i) + (numRuns - (j + 1)) < (numHits - i) + (numRuns - j); omega
          · rw [StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read]
            split_ifs
            · rw [StateTransitionSpec.clientResult_bind, clientState_readBlockProg,
                StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read]
              split_ifs
              · rw [StateTransitionSpec.clientResult_bind, clientState_write]
                change i + 1 ≤ numHits ∧ j ≤ numRuns ∧ M + 1 ≤ i + 1 ∧
                  (numHits - (i + 1)) + (numRuns - j) < (numHits - i) + (numRuns - j); omega
              all_goals
                change i + 1 ≤ numHits ∧ j ≤ numRuns ∧ M ≤ i + 1 ∧
                  (numHits - (i + 1)) + (numRuns - j) < (numHits - i) + (numRuns - j); omega
            · change i + 1 ≤ numHits ∧ j ≤ numRuns ∧ M ≤ i + 1 ∧
                (numHits - (i + 1)) + (numRuns - j) < (numHits - i) + (numRuns - j); omega
        · change i + 1 ≤ numHits ∧ j ≤ numRuns ∧ M ≤ i + 1 ∧
            (numHits - (i + 1)) + (numRuns - j) < (numHits - i) + (numRuns - j); omega
    apply whileSafe_of_measure
      (guard := fun (cf : (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) ×
          ((ℕ × ℕ) × ((ℕ × ℕ) × ℕ))) (st : ℕ × (ℕ × ℕ)) ↦ st.1 < cf.1.2.2.2)
      (I := fun (st : ℕ × (ℕ × ℕ)) sc ↦
        st.1 ≤ numHits ∧ st.2.1 ≤ numRuns ∧ st.2.2 ≤ st.1 ∧
        ∀ a < s.frontier, sc.mem a = s.mem a)
      (rank := fun (st : ℕ × (ℕ × ℕ)) _ ↦
        if st.1 < numHits then (numHits - st.1) + (numRuns - st.2.1) + 1 else 0)
    · intro st _ _ hr; split_ifs at hr with hlt
      · omega
    · intro st sc ⟨hi, hj, hMi, hpre⟩ hgd _
      dsimp only
      have hgd' : st.1 < numHits := hgd
      have hsp := hstep_pres st sc hgd' hj hMi hpre
      refine ⟨⟨n, rfl, hw1, hb1, hp1, h2pb, hcL, hLn, hgd', hj, hMi,
        by rw [hpre _ (by omega)]; exact hocc_le st.1 hgd',
        fun hju ↦ by
          rw [hpre _ (by omega), hpre _ (by omega)]; exact hruns_ok st.2.1 hju,
        hfitB, hfitF.of_le (by omega), hfitF.of_le (by omega), hfitF.of_le (by omega),
        hfitF.of_le (by omega), hfitF.of_le (by omega), hfitM, hfitN,
        fun x hx ↦ by rw [hpre _ (by omega)]; exact hsh_le x hx⟩,
        ⟨hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, hsp.1⟩, ?_⟩
      simp only [hgd', ↓reduceIte]
      split_ifs <;> omega
    · exact ⟨Nat.zero_le _, Nat.zero_le _, le_rfl, hs1_pres⟩
    · split_ifs <;> omega
    · exact hv

end Papers.arxiv_2409_14559

end
