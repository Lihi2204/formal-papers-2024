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

public import Papers.arxiv_2409_14559.LongCoversCases
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.ValidProg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Long Covers in Sublinear Time (`arXiv:2409.14559`, Lemma 2 / Section 3.2)

This module completes the unconditional sublinear-time Word RAM long-cover algorithm
(`longCoversProg`), computing all covers of length `> c` of a packed length-`n` string `T` in
`O(2^(2*(c+1)*b) * (c + 2) + n / c + c + √n + log n)` Word RAM time (which is
`O(n * b / log n)` for `c = ⌊log₂ n / (8 * b)⌋`) without any axiomatized PILLAR / IPM black box:

1. **`longCoversCaseB2bProg`**: handles covers in `(L .. n]` when `p ≤ c / 2` and `L < n`,
   locating occurrences of the aperiodic break factor `Q = T[L - c .. L + 1)`, filtering them
   against maximal period-`p` runs (`filterRunsOccsProg`), and sweeping via `sparseZDllCoversProg`.
2. **`longCoversProg`**: builds `fdTbl` and `tzTbl`, finds the minimal prefix period `p` of
   `T[0 .. c)`, and dispatches cleanly across Case A (`c / 2 < p`), Case B1 (`L = n`), and
   Case B2 (`L < n`, sequentially executing `longCoversCaseB2aProg` then `longCoversCaseB2bProg`).

## Main definitions

* `Papers.arxiv_2409_14559.longCoversCaseB2bProg`: Case B2b subprogram (`(L .. n]` covers).
* `Papers.arxiv_2409_14559.longCoversSpaceBudget`: total workspace allocation upper bound.
* `Papers.arxiv_2409_14559.longCoversProg`: full sublinear-time long-cover Word RAM program.

## Main results

* `Papers.arxiv_2409_14559.longCoversCaseB2bProg_spec`, `realizes_longCoversCaseB2bProg`.
* `Papers.arxiv_2409_14559.longCoversProg_spec`, `realizes_longCoversProg`: exact `APBufInv`
  advancement from `c` to `n` and uniform `Realizes .exact` (`¬ReadsWidth`) time certificate.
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

/-! ## Pure Period-Extension Bridges -/

/-- Extending a period `p` of `T.take c` via `perExtR` yields a period of `T.take L` (`L = c + d`),
and if `L < T.length` then `T[L] ≠ T[L - p]`. -/
private theorem isPeriod_take_of_perExtR {T : List ℕ} {f : ℕ → ℕ} {n c p L : ℕ}
    (hn : n = T.length) (hp : 1 ≤ p) (hc : p ≤ c) (hcn : c ≤ n)
    (hL_eq : L = c + perExtR f n p c)
    (hread : ∀ j (hj : j < T.length), f j = T[j]'hj)
    (hper_c : IsPeriod (T.take c) p) :
    c ≤ L ∧ L ≤ n ∧ IsPeriod (T.take L) p ∧
    (∀ hLn : L < T.length, T[L]'hLn ≠ T[L - p]'(by omega)) := by
  subst hn; subst hL_eq
  set L := c + perExtR f T.length p c
  have hsp := perExtR_spec f T.length p c
  have hle := perExtR_le f T.length p c
  have hLn : L ≤ T.length := by dsimp only [L]; omega
  refine ⟨Nat.le_add_right _ _, hLn, ?_, ?_⟩
  · intro i hi
    rw [List.length_take_of_le hLn] at hi
    simp only [List.getElem_take]
    by_cases hic : i + p < c
    · have h := hper_c i (by rw [List.length_take_of_le hcn]; exact hic)
      simp only [List.getElem_take] at h
      exact h
    · have ht := (hsp.1 (i + p - c) (by dsimp only [L] at hi; omega)).2
      rw [hread _ (by omega), hread _ (by omega)] at ht
      have h1 : T[i]'(by omega) = T[c + (i + p - c) - p]'(by omega) := by congr 1; omega
      have h2 : T[c + (i + p - c)]'(by omega) = T[i + p]'(by omega) := by congr 1; omega
      exact h1.trans (ht.symm.trans h2)
  · intro hLt
    rcases hsp.2 with hEq | ⟨_, hne⟩
    · omega
    · rw [hread _ (by omega), hread _ (by omega)] at hne
      exact hne

private theorem div_c_add_one_le (n c : ℕ) (hc : 1 ≤ c) :
    (n - 2 * (c + 1)) / (c + 1) ≤ n / c :=
  (Nat.div_le_div_right (Nat.sub_le _ _)).trans (Nat.div_le_div_left (by omega) (by omega))

private theorem div_succ_le (n c : ℕ) (hc : 1 ≤ c) : n / (c + 1) ≤ n / c :=
  Nat.div_le_div_left (by omega) (by omega)

/-- Semireducible precondition wrapper preventing `realize` from splitting a multi-conjunct callee
precondition into dozens of separate subgoals before shared stage facts are established once. -/
private def WrapPre {α : Type} (P : ℕ → α → Memory.State → Prop)
    (w : ℕ) (d : α) (s : Memory.State) : Prop := P w d s

private theorem realizes_wrapPre {mode : Basis} {α β : Type} {k₁ k₂ : ℕ}
    {p : α → Memory.Prog β} {encA : α ↪ Fin k₁ → ℕ} {encB : β ↪ Fin k₂ → ℕ}
    {P : ℕ → α → Memory.State → Prop} {W : α → Memory.State → ℕ}
    (h : Realizes mode p encA encB P W) :
    Realizes mode p encA encB (WrapPre P) W := h

private theorem packedText_eq_of_read {T : List ℕ} {base n b w : ℕ} {mem : ℕ → ℕ}
    (hn : n = T.length) (hread : ∀ j (hj : j < T.length), readPacked base b w mem j = T[j]'hj) :
    packedText base n b w mem = T := by
  refine List.ext_getElem (by simp [hn]) fun i hi _ ↦ ?_
  rw [getElem_packedText hi, hread i (by simpa [hn] using hi)]

/-! ## 1. Case B2b: Long Covers in `(L .. n]` (`p ≤ c / 2`, `L < n`) -/

/-- Case B2b subprogram: finds all occurrences of the aperiodic break factor
`Q = T[L - c .. L + 1)` (length `c + 1`), filters them against the maximal period-`p` runs into
the sorted `(c + 1)`-sparse occurrences of `T[0 .. L + 1)`, and sweeps all covers in `(L .. n]`
into `apBuf` via `sparseZDllCoversProg`. -/
def longCoversCaseB2bProg
    (d : ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) ×
      (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)))) : Memory.Prog Unit :=
  let ((((base, n), (b, w)), ((c, p), (L, fdTbl))),
    (((runL, runR), (numRuns, shiftTbl)), (apBuf, logn))) := d
  do
    let patQ ← readBlockProg (((base, L - c), (b, w)), (c + 1) * b)
    let occTbls ← buildOccTablesProg ((b, c + 1), patQ)
    let hitRes ← findAperiodicOccsProg (((base, n), (b, w)), ((c + 1, patQ), occTbls))
    let filtRes ← filterRunsOccsProg
      ((((base, b), (w, p)), ((c, L), hitRes)), ((runL, runR), (numRuns, shiftTbl)))
    sparseZDllCoversProg
      ((((base, n), (b, w)), ((c, fdTbl), filtRes)), ((c + 1, (L + 1, L)), (apBuf, logn)))

/-- Full specification of `longCoversCaseB2bProg`: advances `APBufInv` from `L` to `n` in
`O(2^(2*(c+1)*b) + n / c + c + √n + log n)` memory operations. -/
theorem longCoversCaseB2bProg_spec
    {T : List ℕ} {w base n b c p L fdTbl runL runR numRuns shiftTbl apBuf logn : ℕ}
    {s : Memory.State}
    (hn : n = T.length) (hb : 0 < b) (hc4 : 4 ≤ c) (h3c : 3 * c ≤ n)
    (hp : 1 ≤ p) (h2p : 2 * p ≤ c) (hcL : c ≤ L) (hLn : L < n)
    (h2cb : 2 * (c + 1) * b < w) (hlogn : logn = Nat.log 2 n)
    (hperL : IsPeriod (T.take L) p)
    (hmin : ∀ q, 0 < q → q < p → ¬ IsPeriod (T.take c) q)
    (hbreak : T[L]'(by omega) ≠ T[L - p]'(by omega))
    (hT_lt : ∀ a ∈ T, a < 2 ^ b)
    (hread : ∀ j (hj : j < T.length), readPacked base b w s.mem j = T[j]'hj)
    (hpack : base + packedWords n b w ≤ s.frontier)
    (hfd_front : fdTbl + 2 ^ (c * b) ≤ s.frontier)
    (hrunL_f : runL + numRuns ≤ s.frontier)
    (hrunR_f : runR + numRuns ≤ s.frontier)
    (hsh_f : shiftTbl + 2 ^ (2 * p * b) ≤ s.frontier)
    (hbuf_front : apBuf + 3 * (logn + 1) ≤ s.frontier)
    (hnumR_le : numRuns ≤ 2 * (n / c) + 2)
    (hfd : ∀ x < 2 ^ (c * b), s.mem (fdTbl + x) = firstNonzeroChunk b c x)
    (hsh_val : ∀ x < 2 ^ (2 * p * b),
      s.mem (shiftTbl + x) = firstShiftMatch b p (packFactor b (T.take p)) x)
    (hruns_max : ∀ u < numRuns,
      IsMaxPeriodRun (readPacked base b w s.mem) n p c (s.mem (runL + u)) (s.mem (runR + u)))
    (hruns_ord : ∀ u, u + 1 < numRuns →
      s.mem (runR + u) ≤ s.mem (runL + (u + 1)) + p - 1 ∧
      s.mem (runL + u) < s.mem (runL + (u + 1)) ∧
      s.mem (runR + u) < s.mem (runR + (u + 1)))
    (hruns_comp : ∀ a b', IsMaxPeriodRun (readPacked base b w s.mem) n p c a b' →
      ∃ u < numRuns, s.mem (runL + u) = a ∧ s.mem (runR + u) = b')
    (hinv : APBufInv T apBuf (logn + 1) L s.mem)
    (hfitF : Fits w (s.frontier + 2 * 2 ^ (2 * (c + 1) * b) + 18 * (n / c) + c +
      2 ^ (logn / 2 + 1) + 40))
    (hfitN : Fits w (n + 2)) :
    let d := ((((base, n), (b, w)), ((c, p), (L, fdTbl))),
      (((runL, runR), (numRuns, shiftTbl)), (apBuf, logn)))
    let s' := (Memory.spec 0).clientState s (longCoversCaseB2bProg d)
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (longCoversCaseB2bProg d)) ∧
    memoryCost (longCoversCaseB2bProg d) s ≤
      4 * 2 ^ (2 * (c + 1) * b) + 165 * (n / c) + 4 * c + 7 * 2 ^ (logn / 2 + 1) + 185 ∧
    s'.frontier ≤ s.frontier + 2 * 2 ^ (2 * (c + 1) * b) + 16 * (n / c) + c +
      2 ^ (logn / 2 + 1) + 32 ∧
    (∀ a < s.frontier, (a < apBuf ∨ apBuf + 3 * (logn + 1) ≤ a) → s'.mem a = s.mem a) ∧
    APBufInv T apBuf (logn + 1) n s'.mem := by
  have hc1b : (c + 1) * b < w := by
    have : 1 * ((c + 1) * b) ≤ 2 * (c + 1) * b := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have hcb : c * b < w := lt_of_le_of_lt (Nat.mul_le_mul_right b (by omega)) hc1b
  have h2pb : 2 * p * b < w := lt_of_le_of_lt (Nat.mul_le_mul_right b h2p) hcb
  have hw : 0 < w := by omega
  have hpow_pos : 0 < 2 ^ (logn / 2) := Nat.two_pow_pos _
  have hQ_aper : IsAperiodic (subword T (L - c) (L + 1)) :=
    isAperiodic_breakFactor (by omega) h2p hcL (by omega) hperL hmin hbreak
  have hQ_len : (subword T (L - c) (L + 1)).length = c + 1 := by
    rw [length_subword_of_le (by omega)]; omega
  have hQ_lt : ∀ a ∈ subword T (L - c) (L + 1), a < 2 ^ b := fun a ha ↦ by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha; rw [getElem_subword hj]
    exact hT_lt _ (List.getElem_mem _)
  have hpat_hv : (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (readBlockProg (((base, L - c), (b, w)), (c + 1) * b))) :=
    validHistory_readBlockProg (N := n) (by omega) (by omega) hpack
  have hpat_eq : (Memory.spec 0).clientResult s
      (readBlockProg (((base, L - c), (b, w)), (c + 1) * b)) =
      packFactor b (subword T (L - c) (L + 1)) := by
    rw [clientResult_readBlockProg,
      readBitSlice_eq_packFactor hb hw hc1b.le (show L - c + (c + 1) ≤ T.length by omega)
        hT_lt hread]
    congr 2; omega
  set patQ := (Memory.spec 0).clientResult s (readBlockProg (((base, L - c), (b, w)), (c + 1) * b))
  obtain ⟨hBT_hv, hBT_cost, hocc_eq, hs1_fr, hs1_pres, hBT_o1, hBT_o2⟩ := buildOccTablesProg_spec
    (w := w) (b := b) (m := c + 1) (patVal := patQ) (s := s)
    (hfitF.of_le (by omega)) (hfitN.of_le (by omega))
  set s1 := (Memory.spec 0).clientState s (buildOccTablesProg ((b, c + 1), patQ))
  have hs1_read : ∀ j (hj : j < T.length), readPacked base b w s1.mem j = T[j]'hj := fun j hj ↦
    (readPacked_congr (base := base) (N := n) (k := b) (w := w) hw
      (fun a ha ↦ hs1_pres a (by omega)) (by omega)).trans (hread j hj)
  have hdiv_c1 : (n - 2 * (c + 1)) / (c + 1) ≤ n / c := div_c_add_one_le n c (by omega)
  set occ1 := s.frontier
  set occ2 := s.frontier + 2 ^ (2 * (c + 1) * b)
  obtain ⟨hFO_hv, hFO_cost, hhit_arr, hfr2, hs2_pres, hM2, hQ_lt_raw, hQ_mono, hQ_iff⟩ :=
    findAperiodicOccsProg_spec (T := T) (P := subword T (L - c) (L + 1)) (w := w)
      (base := base) (n := n) (b := b) (m := c + 1) (patVal := patQ) (occ1 := occ1)
      (occ2 := occ2) (s := s1)
      hn hQ_len (by omega) (by omega) hQ_aper hb h2cb hT_lt hQ_lt hpat_eq hs1_read (by omega)
      (by rw [hs1_fr]; omega) (by rw [hs1_fr]; omega)
      (by simpa [hocc_eq, occ1] using hBT_o1) (by simpa [hocc_eq, occ2] using hBT_o2)
      (hfitF.of_le (by rw [hs1_fr]; omega)) hfitN
  set hitRes := (Memory.spec 0).clientResult s1
    (findAperiodicOccsProg (((base, n), (b, w)), ((c + 1, patQ), (occ1, occ2))))
  set s2 := (Memory.spec 0).clientState s1
    (findAperiodicOccsProg (((base, n), (b, w)), ((c + 1, patQ), (occ1, occ2))))
  have htail_le : n - (c + 1) + 1 - ((n - 2 * (c + 1)) / (c + 1) + 1) * (c + 1) ≤ c + 1 := by
    have hdm : (n - 2 * (c + 1)) / (c + 1) * (c + 1) + (n - 2 * (c + 1)) % (c + 1) =
        n - 2 * (c + 1) := by rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
    have hml := Nat.mod_lt (n - 2 * (c + 1)) (show 0 < c + 1 by omega)
    rw [Nat.add_one_mul]; omega
  have hs2_fr : s2.frontier ≤ s1.frontier + 2 * (n / c) + c + 4 := by
    change s2.frontier = _ at hfr2; omega
  have hs2_pres0 : ∀ a < s.frontier, s2.mem a = s.mem a := fun a ha ↦
    (hs2_pres a (by omega)).trans (hs1_pres a ha)
  have hs2_read : ∀ j (hj : j < T.length), readPacked base b w s2.mem j = T[j]'hj := fun j hj ↦
    (readPacked_congr (base := base) (N := n) (k := b) (w := w) hw
      (fun a ha ↦ hs2_pres0 a (by omega)) (by omega)).trans (hread j hj)
  have hQ_lt_n : ∀ u < hitRes.2, s2.mem (hitRes.1 + u) < n := fun u hu ↦ by
    have h1 : s2.mem (hitRes.1 + u) + (c + 1) ≤ n := hQ_lt_raw u hu; omega
  have hQ_sparse : ∀ j₁ j₂ j₃, j₁ < j₂ → j₂ < j₃ → j₃ < hitRes.2 →
      s2.mem (hitRes.1 + j₁) / (c + 1) < s2.mem (hitRes.1 + j₃) / (c + 1) :=
    fun j₁ j₂ j₃ h12 h23 h3 ↦ by
      have hgap := aperiodic_occ_gap_two hQ_aper (hQ_mono j₁ j₂ h12 (by omega))
        (hQ_mono j₂ j₃ h23 h3) ((hQ_iff _).mpr ⟨j₁, by omega, rfl⟩)
        ((hQ_iff _).mpr ⟨j₂, by omega, rfl⟩) ((hQ_iff _).mpr ⟨j₃, h3, rfl⟩)
      rw [hQ_len] at hgap
      have hdiv : s2.mem (hitRes.1 + j₁) / (c + 1) + 1 =
          (s2.mem (hitRes.1 + j₁) + (c + 1)) / (c + 1) :=
        (Nat.add_div_right _ (show 0 < c + 1 by omega)).symm
      have := Nat.div_le_div_right (c := c + 1) hgap; omega
  have hnumH_le : hitRes.2 ≤ 2 * (n / c) + 2 :=
    (occCount_le_of_aperiodic_gap hQ_lt_n hQ_sparse).trans
      (by have := div_succ_le n c (by omega); omega)
  have hmax_s2 : ∀ a b', IsMaxPeriodRun (readPacked base b w s2.mem) n p c a b' ↔
      IsMaxPeriodRun (readPacked base b w s.mem) n p c a b' := fun _ _ ↦
    isMaxPeriodRun_congr (by omega) fun t ht ↦
      readPacked_congr (base := base) (N := n) (k := b) (w := w) hw
        (fun addr haddr ↦ hs2_pres0 addr (by omega)) ht
  obtain ⟨hFL_hv, hFL_cost, hfilt_arr, hs3_fr, hs3_pres2, hM1, hMle_f, hpos0, hpos_lt, hpos_mono,
      hpos_sparse, hpos_iff⟩ := filterRunsOccsProg_spec (T := T) (w := w) (base := base) (n := n)
    (b := b) (p := p) (c := c) (L := L) (occArr := hitRes.1) (numHits := hitRes.2) (runL := runL)
    (runR := runR) (numRuns := numRuns) (shiftTbl := shiftTbl) (s := s2)
    hn hb hp h2p hcL hLn h2pb hperL hmin hbreak hT_lt hs2_read (by omega)
    (by change s2.frontier = _ at hfr2; change hitRes.2 ≤ _ at hM2; omega)
    (by omega) (by omega) (by omega) hQ_mono hQ_iff
    (fun u hu ↦ by
      rw [hs2_pres0 _ (by omega), hs2_pres0 _ (by omega), hmax_s2]; exact hruns_max u hu)
    (fun u hu ↦ by
      rw [hs2_pres0 _ (by omega), hs2_pres0 _ (by omega), hs2_pres0 _ (by omega),
        hs2_pres0 _ (by omega)]; exact hruns_ord u hu)
    (fun a b' hm ↦ by
      obtain ⟨u, hu, h1, h2⟩ := hruns_comp a b' ((hmax_s2 a b').mp hm)
      exact ⟨u, hu, (hs2_pres0 _ (by omega)).trans h1, (hs2_pres0 _ (by omega)).trans h2⟩)
    (fun x hx ↦ by rw [hs2_pres0 _ (by omega)]; exact hsh_val x hx)
    (hfitF.of_le (by omega)) (hfitN.of_le (by omega))
  set filtRes := (Memory.spec 0).clientResult s2 (filterRunsOccsProg
    ((((base, b), (w, p)), ((c, L), (hitRes.1, hitRes.2))), ((runL, runR), (numRuns, shiftTbl))))
  set s3 := (Memory.spec 0).clientState s2 (filterRunsOccsProg
    ((((base, b), (w, p)), ((c, L), (hitRes.1, hitRes.2))), ((runL, runR), (numRuns, shiftTbl))))
  have hs3_pres0 : ∀ a < s.frontier, s3.mem a = s.mem a := fun a ha ↦
    (hs3_pres2 a (by omega)).trans (hs2_pres0 a ha)
  have hs3_read : ∀ j (hj : j < T.length), readPacked base b w s3.mem j = T[j]'hj := fun j hj ↦
    (readPacked_congr (base := base) (N := n) (k := b) (w := w) hw
      (fun a ha ↦ hs3_pres0 a (by omega)) (by omega)).trans (hread j hj)
  have hM_le : filtRes.2 ≤ 2 * (n / c) + 2 := hMle_f.trans hnumH_le
  have hdiv_s : n / (c + 1) ≤ n / c := div_succ_le n c (by omega)
  obtain ⟨hZDLL_hv, hZDLL_cost, hZDLL_fr, hZDLL_pres, hZDLL_inv⟩ := sparseZDllCoversProg_spec
    (T := T) (w := w) (base := base) (n := n) (b := b)
    (c := c) (fdTbl := fdTbl) (posArr := filtRes.1) (M := filtRes.2) (m := c + 1) (thr := L + 1)
    (lo := L) (apBuf := apBuf) (logn := logn) (s := s3)
    hn (by omega) hb (by omega) hcb (Nat.succ_pos c) hM1 hLn.le le_rfl hlogn hs3_read
    (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
    (fun x hx ↦ by rw [hs3_pres0 _ (by omega)]; exact hfd x hx)
    hpos0 hpos_lt hpos_mono hpos_sparse
    (fun u hu ↦ (occursAt_take_iff_le_lcp (by omega)).mp ((hpos_iff _).mpr ⟨u, hu, rfl⟩))
    (fun q hq hqlcp ↦ (hpos_iff q).mp ((occursAt_take_iff_le_lcp (by omega)).mpr hqlcp))
    (apBufInv_congr (fun a ha1 ha2 ↦ hs3_pres0 a (by omega)) hinv)
    (hfitF.of_le (by omega)) (hfitN.of_le (by omega))
  have hpat_def : (Memory.spec 0).clientResult s
      (readBlockProg (((base, L - c), (b, w)), (c + 1) * b)) = patQ := rfl
  have hs1_def : (Memory.spec 0).clientState s (buildOccTablesProg ((b, c + 1), patQ)) = s1 := rfl
  have hs2_def : (Memory.spec 0).clientState s1
      (findAperiodicOccsProg (((base, n), (b, w)), ((c + 1, patQ), (occ1, occ2)))) = s2 := rfl
  have hhitRes_eta : (Memory.spec 0).clientResult s1
      (findAperiodicOccsProg (((base, n), (b, w)), ((c + 1, patQ), (occ1, occ2)))) =
      (hitRes.1, hitRes.2) := Prod.mk.eta.symm
  have hs3_def : (Memory.spec 0).clientState s2 (filterRunsOccsProg
      ((((base, b), (w, p)), ((c, L), (hitRes.1, hitRes.2))),
        ((runL, runR), (numRuns, shiftTbl)))) = s3 := rfl
  have hfiltRes_eta : (Memory.spec 0).clientResult s2 (filterRunsOccsProg
      ((((base, b), (w, p)), ((c, L), (hitRes.1, hitRes.2))),
        ((runL, runR), (numRuns, shiftTbl)))) = (filtRes.1, filtRes.2) := Prod.mk.eta.symm
  have hst_all : (Memory.spec 0).clientState s (longCoversCaseB2bProg
      ((((base, n), (b, w)), ((c, p), (L, fdTbl))),
        (((runL, runR), (numRuns, shiftTbl)), (apBuf, logn)))) =
      (Memory.spec 0).clientState s3 (sparseZDllCoversProg
        ((((base, n), (b, w)), ((c, fdTbl), (filtRes.1, filtRes.2))),
          ((c + 1, (L + 1, L)), (apBuf, logn)))) := by
    unfold longCoversCaseB2bProg; dsimp only
    rw [StateTransitionSpec.clientState_bind, clientState_readBlockProg, hpat_def,
      StateTransitionSpec.clientState_bind, hs1_def, hocc_eq,
      StateTransitionSpec.clientState_bind, hs2_def, hhitRes_eta,
      StateTransitionSpec.clientState_bind, hs3_def, hfiltRes_eta]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold longCoversCaseB2bProg; dsimp only
    refine validHistory_bind_step hpat_hv ?_
    rw [clientState_readBlockProg, hpat_def]
    refine validHistory_bind_step hBT_hv ?_
    rw [hs1_def, hocc_eq]
    refine validHistory_bind_step hFO_hv ?_
    rw [hs2_def, hhitRes_eta]
    refine validHistory_bind_step hFL_hv ?_
    rw [hs3_def, hfiltRes_eta]
    exact hZDLL_hv
  · unfold longCoversCaseB2bProg; dsimp only
    rw [memoryCost_bind', memoryCost_readBlockProg, clientState_readBlockProg, hpat_def,
      memoryCost_bind', hs1_def, hocc_eq, memoryCost_bind', hs2_def, hhitRes_eta,
      memoryCost_bind', hs3_def, hfiltRes_eta]
    omega
  · rw [hst_all, hZDLL_fr]; omega
  · intro a ha hdisj
    rw [hst_all]
    exact (hZDLL_pres a (by omega) hdisj).trans (hs3_pres0 a ha)
  · rw [hst_all]; exact hZDLL_inv

private theorem caseB2b_stage2_facts {w base n b c p L logn : ℕ} {s : Memory.State}
    (hw2 : 2 ≤ w) (hb1 : 1 ≤ b) (hc4 : 4 ≤ c) (h3c : 3 * c ≤ n) (hp1 : 1 ≤ p) (h2p : 2 * p ≤ c)
    (hcL : c ≤ L) (hLn : L < n) (h2cb : 2 * (c + 1) * b < w)
    (hperL : IsPeriod ((packedText base n b w s.mem).take L) p)
    (hmin : ∀ q, 0 < q → q < p → ¬ IsPeriod ((packedText base n b w s.mem).take c) q)
    (hbreak : ∀ hLt : L < (packedText base n b w s.mem).length,
      (packedText base n b w s.mem)[L]'hLt ≠ (packedText base n b w s.mem)[L - p]'(by omega))
    (hpack : base + packedWords n b w ≤ s.frontier)
    (hfitF : Fits w (s.frontier + 2 * 2 ^ (2 * (c + 1) * b) + 18 * (n / c) + c +
      2 ^ (logn / 2 + 1) + 40))
    (hfit2N : Fits w (2 * n + c + 2)) :
    let T := packedText base n b w s.mem
    let patQ := (Memory.spec 0).clientResult s
      (readBlockProg (((base, L - c), (b, w)), (c + 1) * b))
    let s1 := (Memory.spec 0).clientState s (buildOccTablesProg ((b, c + 1), patQ))
    let occ1 := s.frontier
    let occ2 := s.frontier + 2 ^ (2 * (c + 1) * b)
    let hitRes := (Memory.spec 0).clientResult s1
      (findAperiodicOccsProg (((base, n), (b, w)), ((c + 1, patQ), (occ1, occ2))))
    let s2 := (Memory.spec 0).clientState s1
      (findAperiodicOccsProg (((base, n), (b, w)), ((c + 1, patQ), (occ1, occ2))))
    (Memory.spec 0).clientResult s (buildOccTablesProg ((b, c + 1), patQ)) = (occ1, occ2) ∧
    s1.frontier = s.frontier + 2 * 2 ^ (2 * (c + 1) * b) ∧
    (∀ x < 2 ^ (2 * (c + 1) * b), s1.mem (occ1 + x) ≤ c + 1 ∧ s1.mem (occ2 + x) ≤ c + 1) ∧
    hitRes.1 + hitRes.2 ≤ s2.frontier ∧
    s.frontier ≤ s2.frontier ∧
    s2.frontier ≤ s1.frontier + 2 * (n / c) + c + 4 ∧
    (∀ a < s.frontier, s2.mem a = s.mem a) ∧
    hitRes.2 ≤ 2 * (n / c) + 2 ∧
    (∀ u < hitRes.2, s2.mem (hitRes.1 + u) < n) ∧
    (∀ u v, u < v → v < hitRes.2 → s2.mem (hitRes.1 + u) < s2.mem (hitRes.1 + v)) ∧
    (∀ q, OccursAt (subword T (L - c) (L + 1)) T q ↔
      ∃ u < hitRes.2, s2.mem (hitRes.1 + u) = q) := by
  dsimp only
  set T := packedText base n b w s.mem
  have hTlen : n = T.length := (length_packedText base n b w s.mem).symm
  have hread : ∀ j (hj : j < T.length), readPacked base b w s.mem j = T[j]'hj := fun j hj ↦
    (getElem_packedText hj).symm
  have hc1b : (c + 1) * b < w := by
    have : 1 * ((c + 1) * b) ≤ 2 * (c + 1) * b := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have hw : 0 < w := by omega
  have hpow_pos : 0 < 2 ^ (logn / 2) := Nat.two_pow_pos _
  have hdiv_c1 : (n - 2 * (c + 1)) / (c + 1) ≤ n / c := div_c_add_one_le n c (by omega)
  have hdiv_s : n / (c + 1) ≤ n / c := div_succ_le n c (by omega)
  have hQ_aper : IsAperiodic (subword T (L - c) (L + 1)) :=
    isAperiodic_breakFactor (by omega) h2p hcL (by omega) hperL hmin
      (hbreak (by rw [length_packedText]; omega))
  have hQ_len : (subword T (L - c) (L + 1)).length = c + 1 := by
    rw [length_subword_of_le (by omega)]; omega
  have hQ_lt : ∀ a ∈ subword T (L - c) (L + 1), a < 2 ^ b := fun a ha ↦ by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha; rw [getElem_subword hj]
    exact packedText_lt _ (List.getElem_mem _)
  set patQ := (Memory.spec 0).clientResult s (readBlockProg (((base, L - c), (b, w)), (c + 1) * b))
  have hpat_eq : patQ = packFactor b (subword T (L - c) (L + 1)) := by
    dsimp only [patQ]
    rw [clientResult_readBlockProg,
      readBitSlice_eq_packFactor hb1 hw hc1b.le (show L - c + (c + 1) ≤ T.length by omega)
        packedText_lt hread]
    congr 2; omega
  obtain ⟨_, _, hocc_eq, hs1_fr, hs1_pres, hBT_o1, hBT_o2⟩ := buildOccTablesProg_spec
    (w := w) (b := b) (m := c + 1) (patVal := patQ) (s := s)
    (hfitF.of_le (by omega)) (hfit2N.of_le (by omega))
  set s1 := (Memory.spec 0).clientState s (buildOccTablesProg ((b, c + 1), patQ))
  set occ1 := s.frontier
  set occ2 := s.frontier + 2 ^ (2 * (c + 1) * b)
  have hs1_read : ∀ j (hj : j < T.length), readPacked base b w s1.mem j = T[j]'hj := fun j hj ↦
    (readPacked_congr (base := base) (N := n) (k := b) (w := w) hw
      (fun a ha ↦ hs1_pres a (by omega)) (by omega)).trans (hread j hj)
  obtain ⟨_, _, hhit_arr, hfr2, hs2_pres, hM2, hQ_lt_raw, hQ_mono, hQ_iff⟩ :=
    findAperiodicOccsProg_spec (T := T) (P := subword T (L - c) (L + 1)) (w := w)
      (base := base) (n := n) (b := b) (m := c + 1) (patVal := patQ) (occ1 := occ1)
      (occ2 := occ2) (s := s1) hTlen hQ_len (by omega) (by omega) hQ_aper hb1 h2cb
      packedText_lt hQ_lt hpat_eq hs1_read (by omega) (by rw [hs1_fr]; omega)
      (by rw [hs1_fr]; omega)
      (by simpa [hocc_eq, occ1] using hBT_o1) (by simpa [hocc_eq, occ2] using hBT_o2)
      (hfitF.of_le (by rw [hs1_fr]; omega)) (hfit2N.of_le (by omega))
  set hitRes := (Memory.spec 0).clientResult s1
    (findAperiodicOccsProg (((base, n), (b, w)), ((c + 1, patQ), (occ1, occ2))))
  set s2 := (Memory.spec 0).clientState s1
    (findAperiodicOccsProg (((base, n), (b, w)), ((c + 1, patQ), (occ1, occ2))))
  have htail_le : n - (c + 1) + 1 - ((n - 2 * (c + 1)) / (c + 1) + 1) * (c + 1) ≤ c + 1 := by
    have hdm : (n - 2 * (c + 1)) / (c + 1) * (c + 1) + (n - 2 * (c + 1)) % (c + 1) =
        n - 2 * (c + 1) := by rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
    have hml := Nat.mod_lt (n - 2 * (c + 1)) (show 0 < c + 1 by omega)
    rw [Nat.add_one_mul]; omega
  have hs2_fr : s2.frontier ≤ s1.frontier + 2 * (n / c) + c + 4 := by
    change s2.frontier = _ at hfr2; omega
  have hs2_pres0 : ∀ a < s.frontier, s2.mem a = s.mem a := fun a ha ↦
    (hs2_pres a (by omega)).trans (hs1_pres a ha)
  have hQ_lt_n : ∀ u < hitRes.2, s2.mem (hitRes.1 + u) < n := fun u hu ↦ by
    have h1 : s2.mem (hitRes.1 + u) + (c + 1) ≤ n := hQ_lt_raw u hu; omega
  have hQ_sparse : ∀ j₁ j₂ j₃, j₁ < j₂ → j₂ < j₃ → j₃ < hitRes.2 →
      s2.mem (hitRes.1 + j₁) / (c + 1) < s2.mem (hitRes.1 + j₃) / (c + 1) :=
    fun j₁ j₂ j₃ h12 h23 h3 ↦ by
      have hgap := aperiodic_occ_gap_two hQ_aper (hQ_mono j₁ j₂ h12 (by omega))
        (hQ_mono j₂ j₃ h23 h3) ((hQ_iff _).mpr ⟨j₁, by omega, rfl⟩)
        ((hQ_iff _).mpr ⟨j₂, by omega, rfl⟩) ((hQ_iff _).mpr ⟨j₃, h3, rfl⟩)
      rw [hQ_len] at hgap
      have hdiv : s2.mem (hitRes.1 + j₁) / (c + 1) + 1 =
          (s2.mem (hitRes.1 + j₁) + (c + 1)) / (c + 1) :=
        (Nat.add_div_right _ (show 0 < c + 1 by omega)).symm
      have := Nat.div_le_div_right (c := c + 1) hgap; omega
  have hnumH_le : hitRes.2 ≤ 2 * (n / c) + 2 :=
    (occCount_le_of_aperiodic_gap hQ_lt_n hQ_sparse).trans (by omega)
  refine ⟨hocc_eq, hs1_fr, fun x hx ↦ ?_, ?_, ?_, hs2_fr, hs2_pres0, hnumH_le, hQ_lt_n, hQ_mono,
    hQ_iff⟩
  · rw [show occ1 = ((Memory.spec 0).clientResult s (buildOccTablesProg ((b, c + 1), patQ))).1 by
          rw [hocc_eq],
      show occ2 = ((Memory.spec 0).clientResult s (buildOccTablesProg ((b, c + 1), patQ))).2 by
          rw [hocc_eq],
      hBT_o1 x hx, hBT_o2 x hx]
    exact ⟨occFirst_occSecond_props.1, occFirst_occSecond_props.2.1⟩
  · change s2.frontier = _ at hfr2; change hitRes.2 ≤ _ at hM2; omega
  · change s2.frontier = _ at hfr2; omega

private theorem caseB2b_stage3_facts
    {w base n b c p L runL runR numRuns shiftTbl : ℕ} {hitRes : ℕ × ℕ}
    {s s2 : Memory.State}
    (hw2 : 2 ≤ w) (hb1 : 1 ≤ b) (hp1 : 1 ≤ p) (h2p : 2 * p ≤ c)
    (hcL : c ≤ L) (hLn : L < n) (h2pb : 2 * p * b < w)
    (hperL : IsPeriod ((packedText base n b w s.mem).take L) p)
    (hmin : ∀ q, 0 < q → q < p → ¬ IsPeriod ((packedText base n b w s.mem).take c) q)
    (hbreak : ∀ hLt : L < (packedText base n b w s.mem).length,
      (packedText base n b w s.mem)[L]'hLt ≠ (packedText base n b w s.mem)[L - p]'(by omega))
    (hpack : base + packedWords n b w ≤ s.frontier)
    (hrunL_f : runL + numRuns ≤ s.frontier) (hrunR_f : runR + numRuns ≤ s.frontier)
    (hsh_f : shiftTbl + 2 ^ (2 * p * b) ≤ s.frontier)
    (hocc_f : hitRes.1 + hitRes.2 ≤ s2.frontier) (hs_le : s.frontier ≤ s2.frontier)
    (hs2_pres0 : ∀ a < s.frontier, s2.mem a = s.mem a)
    (hnumH_le : hitRes.2 ≤ 2 * (n / c) + 2)
    (hQ_mono : ∀ u v, u < v → v < hitRes.2 → s2.mem (hitRes.1 + u) < s2.mem (hitRes.1 + v))
    (hQ_iff : ∀ q, OccursAt (subword (packedText base n b w s.mem) (L - c) (L + 1))
        (packedText base n b w s.mem) q ↔ ∃ u < hitRes.2, s2.mem (hitRes.1 + u) = q)
    (hsh_val : ∀ x < 2 ^ (2 * p * b),
      s.mem (shiftTbl + x) =
        firstShiftMatch b p (packFactor b ((packedText base n b w s.mem).take p)) x)
    (hruns_max : ∀ u < numRuns,
      IsMaxPeriodRun (readPacked base b w s.mem) n p c (s.mem (runL + u)) (s.mem (runR + u)))
    (hruns_ord : ∀ u, u + 1 < numRuns →
      s.mem (runR + u) ≤ s.mem (runL + (u + 1)) + p - 1 ∧
      s.mem (runL + u) < s.mem (runL + (u + 1)) ∧
      s.mem (runR + u) < s.mem (runR + (u + 1)))
    (hruns_comp : ∀ a b', IsMaxPeriodRun (readPacked base b w s.mem) n p c a b' →
      ∃ u < numRuns, s.mem (runL + u) = a ∧ s.mem (runR + u) = b')
    (hfit2 : Fits w (s2.frontier + hitRes.2 + 2))
    (hfitN : Fits w (n + 1)) :
    let T := packedText base n b w s.mem
    let filtRes := (Memory.spec 0).clientResult s2 (filterRunsOccsProg
      ((((base, b), (w, p)), ((c, L), hitRes)), ((runL, runR), (numRuns, shiftTbl))))
    let s3 := (Memory.spec 0).clientState s2 (filterRunsOccsProg
      ((((base, b), (w, p)), ((c, L), hitRes)), ((runL, runR), (numRuns, shiftTbl))))
    filtRes.1 = s2.frontier ∧
    s3.frontier = s2.frontier + (hitRes.2 + 1) ∧
    (∀ a < s.frontier, s3.mem a = s.mem a) ∧
    packedText base n b w s3.mem = T ∧
    1 ≤ filtRes.2 ∧ filtRes.2 ≤ hitRes.2 ∧ filtRes.2 ≤ 2 * (n / c) + 2 ∧
    s3.mem (filtRes.1 + 0) = 0 ∧
    (∀ u < filtRes.2, s3.mem (filtRes.1 + u) < n) ∧
    (∀ u v, u < v → v < filtRes.2 → s3.mem (filtRes.1 + u) < s3.mem (filtRes.1 + v)) ∧
    (∀ j₁ j₂ j₃, j₁ < j₂ → j₂ < j₃ → j₃ < filtRes.2 →
      s3.mem (filtRes.1 + j₁) / (c + 1) < s3.mem (filtRes.1 + j₃) / (c + 1)) ∧
    (∀ u < filtRes.2, L + 1 ≤ lcp T (T.drop (s3.mem (filtRes.1 + u)))) ∧
    (∀ q < n, L + 1 ≤ lcp T (T.drop q) → ∃ u < filtRes.2, s3.mem (filtRes.1 + u) = q) := by
  dsimp only
  set T := packedText base n b w s.mem
  have hTlen : n = T.length := (length_packedText base n b w s.mem).symm
  have hw : 0 < w := by omega
  have hread : ∀ j (hj : j < T.length), readPacked base b w s.mem j = T[j]'hj := fun j hj ↦
    (getElem_packedText hj).symm
  have hs2_read : ∀ j (hj : j < T.length), readPacked base b w s2.mem j = T[j]'hj := fun j hj ↦
    (readPacked_congr (base := base) (N := n) (k := b) (w := w) hw
      (fun a ha ↦ hs2_pres0 a (by omega)) (by omega)).trans (hread j hj)
  have hmax_s2 : ∀ a b', IsMaxPeriodRun (readPacked base b w s2.mem) n p c a b' ↔
      IsMaxPeriodRun (readPacked base b w s.mem) n p c a b' := fun _ _ ↦
    isMaxPeriodRun_congr (by omega) fun t ht ↦
      readPacked_congr (base := base) (N := n) (k := b) (w := w) hw
        (fun addr haddr ↦ hs2_pres0 addr (by omega)) ht
  obtain ⟨_, _, hfilt_arr, hs3_fr, hs3_pres, hM1, hMle, hpos0, hpos_lt, hpos_mono, hpos_sp,
      hpos_iff⟩ := filterRunsOccsProg_spec (T := T) (w := w) (base := base) (n := n)
    (b := b) (p := p) (c := c) (L := L) (occArr := hitRes.1) (numHits := hitRes.2) (runL := runL)
    (runR := runR) (numRuns := numRuns) (shiftTbl := shiftTbl) (s := s2)
    hTlen hb1 hp1 h2p hcL hLn h2pb hperL hmin (hbreak (by rw [length_packedText]; omega))
    packedText_lt hs2_read (by omega) hocc_f (by omega) (by omega) (by omega) hQ_mono hQ_iff
    (fun u hu ↦ by
      rw [hs2_pres0 _ (by omega), hs2_pres0 _ (by omega), hmax_s2]; exact hruns_max u hu)
    (fun u hu ↦ by
      rw [hs2_pres0 _ (by omega), hs2_pres0 _ (by omega), hs2_pres0 _ (by omega),
        hs2_pres0 _ (by omega)]; exact hruns_ord u hu)
    (fun a b' hm ↦ by
      obtain ⟨u, hu, h1, h2⟩ := hruns_comp a b' ((hmax_s2 a b').mp hm)
      exact ⟨u, hu, (hs2_pres0 _ (by omega)).trans h1, (hs2_pres0 _ (by omega)).trans h2⟩)
    (fun x hx ↦ by rw [hs2_pres0 _ (by omega)]; exact hsh_val x hx) hfit2 hfitN
  set s3 := (Memory.spec 0).clientState s2 (filterRunsOccsProg
    ((((base, b), (w, p)), ((c, L), hitRes)), ((runL, runR), (numRuns, shiftTbl))))
  have hs3_pres0 : ∀ a < s.frontier, s3.mem a = s.mem a := fun a ha ↦
    (hs3_pres a (by omega)).trans (hs2_pres0 a ha)
  exact ⟨hfilt_arr, hs3_fr, hs3_pres0, packedText_congr hw hpack hs3_pres0, hM1,
    hMle, hMle.trans hnumH_le, hpos0, hpos_lt, hpos_mono, hpos_sp,
    fun u hu ↦ (occursAt_take_iff_le_lcp (by omega)).mp ((hpos_iff _).mpr ⟨u, hu, rfl⟩),
    fun q hq hqlcp ↦ (hpos_iff q).mp ((occursAt_take_iff_le_lcp (by omega)).mpr hqlcp)⟩

/-- Uniform `Realizes .exact` certificate for `longCoversCaseB2bProg`. -/
theorem realizes_longCoversCaseB2bProg :
    Realizes .exact longCoversCaseB2bProg
      (WordEncoding.encode (α := ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) ×
        (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)))))
      (WordEncoding.encode (α := Unit))
      (fun w d s ↦
        let ((((base, n), (b, ww)), ((c, p), (L, fdTbl))),
          (((runL, runR), (numRuns, shiftTbl)), (apBuf, logn))) := d
        let T := packedText base n b w s.mem
        w = ww ∧ 2 ≤ w ∧ 1 ≤ b ∧ 4 ≤ c ∧ 3 * c ≤ n ∧ 1 ≤ p ∧ 2 * p ≤ c ∧
        c ≤ L ∧ L < n ∧ 2 * (c + 1) * b < w ∧ logn = Nat.log 2 n ∧
        IsPeriod (T.take L) p ∧
        (∀ q, 0 < q → q < p → ¬ IsPeriod (T.take c) q) ∧
        (∀ hLt : L < T.length, T[L]'hLt ≠ T[L - p]'(by omega)) ∧
        base + packedWords n b w ≤ s.frontier ∧
        fdTbl + 2 ^ (c * b) ≤ s.frontier ∧
        runL + numRuns ≤ s.frontier ∧ runR + numRuns ≤ s.frontier ∧
        shiftTbl + 2 ^ (2 * p * b) ≤ s.frontier ∧
        apBuf + 3 * (logn + 1) ≤ s.frontier ∧
        numRuns ≤ 2 * (n / c) + 2 ∧
        (∀ x < 2 ^ (c * b), s.mem (fdTbl + x) = firstNonzeroChunk b c x) ∧
        (∀ x < 2 ^ (2 * p * b),
          s.mem (shiftTbl + x) = firstShiftMatch b p (packFactor b (T.take p)) x) ∧
        (∀ u < numRuns,
          IsMaxPeriodRun (readPacked base b w s.mem) n p c (s.mem (runL + u)) (s.mem (runR + u))) ∧
        (∀ u, u + 1 < numRuns →
          s.mem (runR + u) ≤ s.mem (runL + (u + 1)) + p - 1 ∧
          s.mem (runL + u) < s.mem (runL + (u + 1)) ∧
          s.mem (runR + u) < s.mem (runR + (u + 1))) ∧
        (∀ a b', IsMaxPeriodRun (readPacked base b w s.mem) n p c a b' →
          ∃ u < numRuns, s.mem (runL + u) = a ∧ s.mem (runR + u) = b') ∧
        APBufInv T apBuf (logn + 1) L s.mem ∧
        Fits w (s.frontier + 2 * 2 ^ (2 * (c + 1) * b) + 18 * (n / c) + c +
          2 ^ (logn / 2 + 1) + 40) ∧
        Fits w (2 * n + c + 2) ∧ Fits w (logn + 2))
      (fun d _ ↦
        let ((((_, n), (b, _)), ((c, _), _)), ((_, _), (_, logn))) := d
        2 ^ (2 * (c + 1) * b) * (c + 2) + 33 * (n / c) + 2 * c +
          4 * 2 ^ (logn / 2 + 1) + logn + 42) := by
  unfold longCoversCaseB2bProg
  realize [realizes_readBlockProg, realizes_wrapPre realizes_buildOccTablesProg,
    realizes_wrapPre realizes_findAperiodicOccsProg, realizes_filterRunsOccsProg,
    realizes_wrapPre realizes_sparseZDllCoversProg]
  all_goals
    rcases d with ⟨⟨⟨⟨base, n⟩, ⟨b, ww⟩⟩, ⟨⟨c, p⟩, ⟨L, fdTbl⟩⟩⟩,
      ⟨⟨⟨runL, runR⟩, ⟨numRuns, shiftTbl⟩⟩, ⟨apBuf, logn⟩⟩⟩
    rcases h with ⟨rfl, hw2, hb1, hc4, h3c, hp1, h2p, hcL, hLn, h2cb, hlogn, hperL, hmin, hbreak,
      hpack, hfd_f, hrunL_f, hrunR_f, hsh_f, hbuf_f, hnumR_le, hfd, hsh_val, hruns_max, hruns_ord,
      hruns_comp, hinv, hfitF, hfit2N, hfitLog⟩
    dsimp only at *
  all_goals
    have hc1b : (c + 1) * b < w := by
      have : 1 * ((c + 1) * b) ≤ 2 * (c + 1) * b := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
      omega
    have hcb : c * b < w := lt_of_le_of_lt (Nat.mul_le_mul_right b (by omega)) hc1b
    have hbw : b ≤ w := le_trans (Nat.le_mul_of_pos_left b (by omega)) hcb.le
    have h2pb : 2 * p * b < w := lt_of_le_of_lt (Nat.mul_le_mul_right b h2p) hcb
    have hpow_pos : 0 < 2 ^ (logn / 2) := Nat.two_pow_pos _
    have hdiv_c1 : (n - 2 * (c + 1)) / (c + 1) ≤ n / c := div_c_add_one_le n c (by omega)
    have hdiv_s : n / (c + 1) ≤ n / c := div_succ_le n c (by omega)
    try rw [clientState_readBlockProg]
    try first
      | exact lt_trans hc1b Nat.lt_two_pow_self
      | (with_reducible apply hfitF.of_le; omega)
      | (with_reducible apply hfit2N.of_le; omega)
      | exact ⟨n, rfl, by omega, hbw, hc1b, by omega, hfitF.of_le (by omega)⟩
      | omega
      | (unfold WrapPre; dsimp only; exact ⟨by omega, hb1, by omega, h2cb,
          hfitF.of_le (by omega), hfit2N.of_le (by omega)⟩)
  all_goals
    obtain ⟨hocc_eq, hs1_fr, hocc_le, hhit_f, hs2_ge, hs2_fr, hs2_pres0, hnumH_le, hQ_lt_n,
      hQ_mono, hQ_iff⟩ := caseB2b_stage2_facts hw2 hb1 hc4 h3c hp1 h2p hcL hLn h2cb hperL hmin
        hbreak hpack hfitF hfit2N
    rw [hocc_eq]
    try first
      | (unfold WrapPre; dsimp only; exact ⟨rfl, by omega, hb1, by omega, by omega, h2cb,
          hfitF.of_le (by omega), hfitF.of_le (by omega), hfitF.of_le (by omega),
          by rw [hs1_fr]; omega, by rw [hs1_fr]; omega, hocc_le,
          hfitF.of_le (by rw [hs1_fr]; omega), hfit2N.of_le (by omega)⟩)
      | exact ⟨n, rfl, by omega, hb1, hp1, h2pb, hcL, hLn, hhit_f,
          by omega, by omega, by omega, fun u hu ↦ (hQ_lt_n u hu).le,
          fun u hu ↦ by
            rw [hs2_pres0 _ (by omega), hs2_pres0 _ (by omega)]
            have hm1 := (hruns_max u hu).1; exact ⟨by omega, (hruns_max u hu).2.1⟩,
          fun x hx ↦ by rw [hs2_pres0 _ (by omega), hsh_val x hx]; exact firstShiftMatch_spec.1,
          hfitF.of_le (by omega), hfitF.of_le (by omega),
          hfitF.of_le (by omega), hfit2N.of_le (by omega)⟩
  all_goals
    obtain ⟨hfilt_arr, hs3_fr, hs3_pres0, hT3_eq, hM1_f, hMle_h, hM_le, hpos0_f, hpos_lt_f,
      hpos_mono_f, hpos_sp_f, hpos_lcp_f, hpos_comp_f⟩ := caseB2b_stage3_facts hw2 hb1 hp1 h2p
        hcL hLn h2pb hperL hmin hbreak hpack hrunL_f hrunR_f hsh_f hhit_f hs2_ge hs2_pres0 hnumH_le
        hQ_mono hQ_iff hsh_val hruns_max hruns_ord hruns_comp (hfitF.of_le (by omega))
        (hfit2N.of_le (by omega))
    (try (unfold WrapPre; dsimp only; repeat' apply And.intro)) <;>
      first
        | exact rfl | exact hfit2N | exact hfitLog
        | exact hM1_f | exact hpos0_f | exact hpos_lt_f | exact hpos_mono_f | exact hpos_sp_f
        | (with_reducible apply hfitF.of_le; omega)
        | (left; omega)
        | omega
        | (have hc11 : c + 1 + 1 = c + 2 := by omega
           simp only [hc11]; omega)
        | exact fun x hx ↦ by rw [hs3_pres0 _ (by omega)]; exact hfd x hx
        | exact fun u hu ↦ by rw [hT3_eq]; exact hpos_lcp_f u hu
        | exact fun q hq hqlcp ↦ by rw [hT3_eq] at hqlcp; exact hpos_comp_f q hq hqlcp
        | (rw [hT3_eq]; exact apBufInv_congr (fun a ha1 ha2 ↦ hs3_pres0 a (by omega)) hinv)

/-! ## 2. Case B2 Combined Subprogram (`longCoversCaseB2Prog`) -/

private theorem pow_le_pow_2c1 {c b p : ℕ} (h2p : 2 * p ≤ c) :
    2 ^ (2 * p * b) ≤ 2 ^ (c * b) ∧ 2 ^ (c * b) ≤ 2 ^ (2 * c * b) ∧
    2 ^ (2 * c * b) ≤ 2 ^ (2 * (c + 1) * b) :=
  ⟨Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right b h2p),
   Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right b (by omega)),
   Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right b (by omega))⟩

/-- Case B2 subprogram (`p ≤ c / 2`, `L < n`): builds `shiftTbl`, computes all maximal period-`p`
runs of length `≥ c`, then executes `longCoversCaseB2aProg` (`(c .. L]`) and
`longCoversCaseB2bProg` (`(L .. n]`). -/
private def longCoversCaseB2Prog
    (d : ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × ((ℕ × ℕ) × ℕ))) : Memory.Prog Unit :=
  let ((((base, n), (b, w)), ((c, p), (L, fdTbl))), ((tzTbl, apBuf), logn)) := d
  do
    let patP ← readBlockProg (((base, 0), (b, w)), p * b)
    let shiftTbl ← buildShiftTableProg ((b, p), patP)
    let runsRes ← findPeriodRunsProg (((base, n), (b, w)), ((c, p), (fdTbl, tzTbl)))
    longCoversCaseB2aProg
      ((((base, n), (b, w)), ((c, p), (L, tzTbl))),
        (((runsRes.1.1, runsRes.1.2), (runsRes.2, shiftTbl)), (apBuf, logn)))
    longCoversCaseB2bProg
      ((((base, n), (b, w)), ((c, p), (L, fdTbl))),
        (((runsRes.1.1, runsRes.1.2), (runsRes.2, shiftTbl)), (apBuf, logn)))

private theorem caseB2_stage3_facts
    {T : List ℕ} {w base n b c p L fdTbl tzTbl apBuf logn : ℕ} {s : Memory.State}
    (hn : n = T.length) (hb : 0 < b) (hc4 : 4 ≤ c) (h3c : 3 * c ≤ n)
    (hp : 1 ≤ p) (h2p : 2 * p ≤ c) (hcL : c ≤ L) (hLn : L < n)
    (h2cb : 2 * (c + 1) * b < w) (hlogn : logn = Nat.log 2 n)
    (hperL : IsPeriod (T.take L) p)
    (hmin : ∀ q, 0 < q → q < p → ¬ IsPeriod (T.take c) q)
    (hT_lt : ∀ a ∈ T, a < 2 ^ b)
    (hread : ∀ j (hj : j < T.length), readPacked base b w s.mem j = T[j]'hj)
    (hpack : base + packedWords n b w ≤ s.frontier)
    (hfd_f : fdTbl + 2 ^ (c * b) ≤ s.frontier) (htz_f : tzTbl + 2 ^ (c * b) ≤ s.frontier)
    (hbuf_f : apBuf + 3 * (logn + 1) ≤ s.frontier)
    (hdisj_pack : apBuf + 3 * (logn + 1) ≤ base ∨ base + packedWords n b w ≤ apBuf)
    (hdisj_fd : apBuf + 3 * (logn + 1) ≤ fdTbl)
    (hfd : ∀ x < 2 ^ (c * b), s.mem (fdTbl + x) = firstNonzeroChunk b c x)
    (htz : ∀ x < 2 ^ (c * b), s.mem (tzTbl + x) = trailZeroChunks b c x)
    (hinv : APBufInv T apBuf (logn + 1) c s.mem)
    (hfitF : Fits w (s.frontier + 3 * 2 ^ (2 * (c + 1) * b) + 22 * (n / c) + c +
      2 ^ (logn / 2 + 1) + 46))
    (hfitN : Fits w (n + 2)) :
    let patP := (Memory.spec 0).clientResult s (readBlockProg (((base, 0), (b, w)), p * b))
    let shiftTbl := (Memory.spec 0).clientResult s (buildShiftTableProg ((b, p), patP))
    let s1 := (Memory.spec 0).clientState s (buildShiftTableProg ((b, p), patP))
    let runsRes := (Memory.spec 0).clientResult s1
      (findPeriodRunsProg (((base, n), (b, w)), ((c, p), (fdTbl, tzTbl))))
    let s2 := (Memory.spec 0).clientState s1
      (findPeriodRunsProg (((base, n), (b, w)), ((c, p), (fdTbl, tzTbl))))
    let s3 := (Memory.spec 0).clientState s2 (longCoversCaseB2aProg
      ((((base, n), (b, w)), ((c, p), (L, tzTbl))),
        (((runsRes.1.1, runsRes.1.2), (runsRes.2, shiftTbl)), (apBuf, logn))))
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (readBlockProg (((base, 0), (b, w)), p * b))) ∧
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (buildShiftTableProg ((b, p), patP))) ∧
    memoryCost (buildShiftTableProg ((b, p), patP)) s ≤ 2 * 2 ^ (2 * p * b) + 1 ∧
    (Memory.spec w).ValidHistory s1 ((Memory.spec w).clientHistory s1
      (findPeriodRunsProg (((base, n), (b, w)), ((c, p), (fdTbl, tzTbl))))) ∧
    memoryCost (findPeriodRunsProg (((base, n), (b, w)), ((c, p), (fdTbl, tzTbl)))) s1 ≤
      120 * (n / c) + 140 ∧
    (Memory.spec w).ValidHistory s2 ((Memory.spec w).clientHistory s2 (longCoversCaseB2aProg
      ((((base, n), (b, w)), ((c, p), (L, tzTbl))),
        (((runsRes.1.1, runsRes.1.2), (runsRes.2, shiftTbl)), (apBuf, logn))))) ∧
    memoryCost (longCoversCaseB2aProg
      ((((base, n), (b, w)), ((c, p), (L, tzTbl))),
        (((runsRes.1.1, runsRes.1.2), (runsRes.2, shiftTbl)), (apBuf, logn)))) s2 ≤
      5 * (n / c + 1) + 5 * runsRes.2 + 5 * (logn + 1) + 4 ∧
    shiftTbl = s.frontier ∧
    s1.frontier = s.frontier + 2 ^ (2 * p * b) ∧
    (∀ x < 2 ^ (c * b), s1.mem (fdTbl + x) = firstNonzeroChunk b c x) ∧
    (∀ x < 2 ^ (c * b), s1.mem (tzTbl + x) = trailZeroChunks b c x) ∧
    runsRes.1.1 = s1.frontier ∧
    runsRes.1.2 = s1.frontier + (2 * (n / c) + 2) ∧
    s2.frontier = s1.frontier + 2 * (2 * (n / c) + 2) ∧
    runsRes.2 < 2 * (n / c) + 2 ∧
    (∀ x < 2 ^ (c * b), s2.mem (tzTbl + x) = trailZeroChunks b c x) ∧
    (∀ x < 2 ^ (2 * p * b),
      s2.mem (shiftTbl + x) = firstShiftMatch b p (packFactor b (T.take p)) x) ∧
    (∀ u < runsRes.2, IsMaxPeriodRun (readPacked base b w s2.mem) n p c
      (s2.mem (runsRes.1.1 + u)) (s2.mem (runsRes.1.2 + u))) ∧
    APBufInv T apBuf (logn + 1) c s2.mem ∧
    s3.frontier = s2.frontier ∧
    (∀ a < s.frontier, (a < apBuf ∨ apBuf + 3 * (logn + 1) ≤ a) → s3.mem a = s.mem a) ∧
    (∀ j (hj : j < T.length), readPacked base b w s3.mem j = T[j]'hj) ∧
    (∀ x < 2 ^ (c * b), s3.mem (fdTbl + x) = firstNonzeroChunk b c x) ∧
    (∀ x < 2 ^ (2 * p * b),
      s3.mem (shiftTbl + x) = firstShiftMatch b p (packFactor b (T.take p)) x) ∧
    (∀ u < runsRes.2, IsMaxPeriodRun (readPacked base b w s3.mem) n p c
      (s3.mem (runsRes.1.1 + u)) (s3.mem (runsRes.1.2 + u))) ∧
    (∀ u, u + 1 < runsRes.2 →
      s3.mem (runsRes.1.2 + u) ≤ s3.mem (runsRes.1.1 + (u + 1)) + p - 1 ∧
      s3.mem (runsRes.1.1 + u) < s3.mem (runsRes.1.1 + (u + 1)) ∧
      s3.mem (runsRes.1.2 + u) < s3.mem (runsRes.1.2 + (u + 1))) ∧
    (∀ a b', IsMaxPeriodRun (readPacked base b w s3.mem) n p c a b' →
      ∃ u < runsRes.2, s3.mem (runsRes.1.1 + u) = a ∧ s3.mem (runsRes.1.2 + u) = b') ∧
    APBufInv T apBuf (logn + 1) L s3.mem := by
  dsimp only
  have hcb : c * b < w := lt_of_le_of_lt (Nat.mul_le_mul_right b (by omega)) h2cb
  have hpb : p * b < w := lt_of_le_of_lt (Nat.mul_le_mul_right b (by omega)) hcb
  have hw : 0 < w := by omega
  have hpow_pos : 0 < 2 ^ (logn / 2) := Nat.two_pow_pos _
  have ⟨hpow_2p, hpow_c2, hpow_2c⟩ := pow_le_pow_2c1 (b := b) h2p
  have hpow_2p_big : 2 ^ (2 * p * b) ≤ 2 ^ (2 * (c + 1) * b) :=
    (hpow_2p.trans hpow_c2).trans hpow_2c
  have hpatP_hv : (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (readBlockProg (((base, 0), (b, w)), p * b))) :=
    validHistory_readBlockProg (N := n) (by omega) (by omega) hpack
  have hpatP_eq : (Memory.spec 0).clientResult s (readBlockProg (((base, 0), (b, w)), p * b)) =
      packFactor b (T.take p) := by
    rw [clientResult_readBlockProg,
      readBitSlice_eq_packFactor hb hw hpb.le (show 0 + p ≤ T.length by omega) hT_lt hread,
      Nat.zero_add, subword_zero]
  set patP := (Memory.spec 0).clientResult s (readBlockProg (((base, 0), (b, w)), p * b))
  obtain ⟨hST_hv, hST_cost, hsh_eq, hs1_fr, hs1_pres, hST_val⟩ := buildShiftTableProg_spec
    (w := w) (b := b) (pLen := p) (patVal := patP) (s := s)
    (hfitF.of_le (by omega)) (hfitN.of_le (by omega))
  set shiftTbl := (Memory.spec 0).clientResult s (buildShiftTableProg ((b, p), patP))
  set s1 := (Memory.spec 0).clientState s (buildShiftTableProg ((b, p), patP))
  have hs1_fd : ∀ x < 2 ^ (c * b), s1.mem (fdTbl + x) = firstNonzeroChunk b c x := fun x hx ↦
    (hs1_pres _ (by omega)).trans (hfd x hx)
  have hs1_tz : ∀ x < 2 ^ (c * b), s1.mem (tzTbl + x) = trailZeroChunks b c x := fun x hx ↦
    (hs1_pres _ (by omega)).trans (htz x hx)
  obtain ⟨hFR_hv, hFR_cost, hrunL_eq, hrunR_eq, hs2_fr, hs2_pres1, hnumR_lt, hFR_max, hFR_ord,
      hFR_comp⟩ := findPeriodRunsProg_spec (w := w) (base := base) (n := n) (b := b) (c := c)
    (p := p) (fdTbl := fdTbl) (tzTbl := tzTbl) (s := s1)
    hb hc4 hp h2p (by omega) hcb (by omega) (by omega) (by omega) hs1_fd hs1_tz
    (hfitF.of_le (by omega)) (hfitN.of_le (by omega))
  set runsRes := (Memory.spec 0).clientResult s1
    (findPeriodRunsProg (((base, n), (b, w)), ((c, p), (fdTbl, tzTbl))))
  set s2 := (Memory.spec 0).clientState s1
    (findPeriodRunsProg (((base, n), (b, w)), ((c, p), (fdTbl, tzTbl))))
  have hs2_pres0 : ∀ a < s.frontier, s2.mem a = s.mem a := fun a ha ↦
    (hs2_pres1 a (by omega)).trans (hs1_pres a ha)
  have hs2_read : ∀ j (hj : j < T.length), readPacked base b w s2.mem j = T[j]'hj := fun j hj ↦
    (readPacked_congr (base := base) (N := n) (k := b) (w := w) hw
      (fun a ha ↦ hs2_pres0 a (by omega)) (by omega)).trans (hread j hj)
  have hs2_read_s1 : ∀ t < n, readPacked base b w s2.mem t = readPacked base b w s1.mem t :=
    fun t ht ↦ readPacked_congr (base := base) (N := n) (k := b) (w := w) hw
      (fun a ha ↦ hs2_pres1 a (by omega)) ht
  have hmax_s2 : ∀ a b', IsMaxPeriodRun (readPacked base b w s2.mem) n p c a b' ↔
      IsMaxPeriodRun (readPacked base b w s1.mem) n p c a b' := fun _ _ ↦
    isMaxPeriodRun_congr (by omega) hs2_read_s1
  have hs2_tz : ∀ x < 2 ^ (c * b), s2.mem (tzTbl + x) = trailZeroChunks b c x := fun x hx ↦
    (hs2_pres1 _ (by omega)).trans (hs1_tz x hx)
  have hs2_sh : ∀ x < 2 ^ (2 * p * b),
      s2.mem (shiftTbl + x) = firstShiftMatch b p (packFactor b (T.take p)) x := fun x hx ↦
    (hs2_pres1 _ (by omega)).trans (by rw [← hpatP_eq]; exact hST_val x hx)
  have hs2_max : ∀ u < runsRes.2, IsMaxPeriodRun (readPacked base b w s2.mem) n p c
      (s2.mem (runsRes.1.1 + u)) (s2.mem (runsRes.1.2 + u)) := fun u hu ↦
    (hmax_s2 _ _).mpr (hFR_max u hu)
  have hs2_comp : ∀ a b', IsMaxPeriodRun (readPacked base b w s2.mem) n p c a b' →
      ∃ u < runsRes.2, s2.mem (runsRes.1.1 + u) = a ∧ s2.mem (runsRes.1.2 + u) = b' :=
    fun a b' hm ↦ hFR_comp a b' ((hmax_s2 a b').mp hm)
  have hs2_inv : APBufInv T apBuf (logn + 1) c s2.mem :=
    apBufInv_congr (fun a ha1 ha2 ↦ hs2_pres0 a (by omega)) hinv
  obtain ⟨hB2a_hv, hB2a_cost, hs3_fr, hs3_pres, hB2a_inv⟩ := longCoversCaseB2aProg_spec
    (T := T) (w := w) (base := base) (n := n) (b := b) (c := c) (p := p) (L := L) (tzTbl := tzTbl)
    (runL := runsRes.1.1) (runR := runsRes.1.2) (numRuns := runsRes.2) (shiftTbl := shiftTbl)
    (apBuf := apBuf) (logn := logn) (s := s2)
    hn hb hp h2p hcL hLn hcb hlogn hperL hmin hT_lt hs2_read (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) hs2_tz hs2_sh hs2_max hFR_ord hs2_comp hs2_inv
    (hfitN.of_le (by omega))
  set s3 := (Memory.spec 0).clientState s2 (longCoversCaseB2aProg
    ((((base, n), (b, w)), ((c, p), (L, tzTbl))),
      (((runsRes.1.1, runsRes.1.2), (runsRes.2, shiftTbl)), (apBuf, logn))))
  have hs3_read_s2 : ∀ t < n, readPacked base b w s3.mem t = readPacked base b w s2.mem t :=
    fun t ht ↦ readPacked_congr (base := base) (N := n) (k := b) (w := w) hw
      (fun a ha ↦ hs3_pres a (by rcases hdisj_pack with h | h <;> omega)) ht
  have hmax_s3 : ∀ a b', IsMaxPeriodRun (readPacked base b w s3.mem) n p c a b' ↔
      IsMaxPeriodRun (readPacked base b w s2.mem) n p c a b' := fun _ _ ↦
    isMaxPeriodRun_congr (by omega) hs3_read_s2
  refine ⟨hpatP_hv, hST_hv, hST_cost, hFR_hv, hFR_cost, hB2a_hv, hB2a_cost, hsh_eq, hs1_fr, hs1_fd,
    hs1_tz, hrunL_eq, hrunR_eq, hs2_fr, hnumR_lt, hs2_tz, hs2_sh, hs2_max, hs2_inv, hs3_fr,
    fun a ha hdisj ↦ (hs3_pres a hdisj).trans (hs2_pres0 a ha),
    fun j hj ↦ (hs3_read_s2 j (by omega)).trans (hs2_read j hj),
    fun x hx ↦ (hs3_pres _ (Or.inr (by omega))).trans
      ((hs2_pres1 _ (by omega)).trans (hs1_fd x hx)),
    fun x hx ↦ (hs3_pres _ (Or.inr (by omega))).trans (hs2_sh x hx),
    fun u hu ↦ by
      rw [hs3_pres _ (Or.inr (by omega)), hs3_pres _ (Or.inr (by omega)), hmax_s3]
      exact hs2_max u hu,
    fun u hu ↦ by
      rw [hs3_pres _ (Or.inr (by omega)), hs3_pres _ (Or.inr (by omega)),
        hs3_pres _ (Or.inr (by omega)), hs3_pres _ (Or.inr (by omega))]
      exact hFR_ord u hu,
    fun a b' hm ↦ by
      obtain ⟨u, hu, h1, h2⟩ := hs2_comp a b' ((hmax_s3 a b').mp hm)
      exact ⟨u, hu, (hs3_pres _ (Or.inr (by omega))).trans h1,
        (hs3_pres _ (Or.inr (by omega))).trans h2⟩,
    hB2a_inv⟩

private theorem longCoversCaseB2Prog_spec
    {T : List ℕ} {w base n b c p L fdTbl tzTbl apBuf logn : ℕ} {s : Memory.State}
    (hn : n = T.length) (hb : 0 < b) (hc4 : 4 ≤ c) (h3c : 3 * c ≤ n)
    (hp : 1 ≤ p) (h2p : 2 * p ≤ c) (hcL : c ≤ L) (hLn : L < n)
    (h2cb : 2 * (c + 1) * b < w) (hlogn : logn = Nat.log 2 n)
    (hperL : IsPeriod (T.take L) p)
    (hmin : ∀ q, 0 < q → q < p → ¬ IsPeriod (T.take c) q)
    (hbreak : T[L]'(by omega) ≠ T[L - p]'(by omega))
    (hT_lt : ∀ a ∈ T, a < 2 ^ b)
    (hread : ∀ j (hj : j < T.length), readPacked base b w s.mem j = T[j]'hj)
    (hpack : base + packedWords n b w ≤ s.frontier)
    (hfd_f : fdTbl + 2 ^ (c * b) ≤ s.frontier) (htz_f : tzTbl + 2 ^ (c * b) ≤ s.frontier)
    (hbuf_f : apBuf + 3 * (logn + 1) ≤ s.frontier)
    (hdisj_pack : apBuf + 3 * (logn + 1) ≤ base ∨ base + packedWords n b w ≤ apBuf)
    (hdisj_fd : apBuf + 3 * (logn + 1) ≤ fdTbl)
    (hfd : ∀ x < 2 ^ (c * b), s.mem (fdTbl + x) = firstNonzeroChunk b c x)
    (htz : ∀ x < 2 ^ (c * b), s.mem (tzTbl + x) = trailZeroChunks b c x)
    (hinv : APBufInv T apBuf (logn + 1) c s.mem)
    (hfitF : Fits w (s.frontier + 3 * 2 ^ (2 * (c + 1) * b) + 22 * (n / c) + c +
      2 ^ (logn / 2 + 1) + 46))
    (hfitN : Fits w (n + 2)) :
    let d := ((((base, n), (b, w)), ((c, p), (L, fdTbl))), ((tzTbl, apBuf), logn))
    let s' := (Memory.spec 0).clientState s (longCoversCaseB2Prog d)
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (longCoversCaseB2Prog d)) ∧
    memoryCost (longCoversCaseB2Prog d) s ≤
      6 * 2 ^ (2 * (c + 1) * b) + 300 * (n / c) + 4 * c + 7 * 2 ^ (logn / 2 + 1) +
        5 * (logn + 1) + 347 ∧
    s'.frontier ≤ s.frontier + 3 * 2 ^ (2 * (c + 1) * b) + 20 * (n / c) + c +
      2 ^ (logn / 2 + 1) + 36 ∧
    (∀ a < s.frontier, (a < apBuf ∨ apBuf + 3 * (logn + 1) ≤ a) → s'.mem a = s.mem a) ∧
    APBufInv T apBuf (logn + 1) n s'.mem := by
  have hpow_pos : 0 < 2 ^ (logn / 2) := Nat.two_pow_pos _
  have ⟨hpow_2p, hpow_c2, hpow_2c⟩ := pow_le_pow_2c1 (b := b) h2p
  have hpow_2p_big : 2 ^ (2 * p * b) ≤ 2 ^ (2 * (c + 1) * b) :=
    (hpow_2p.trans hpow_c2).trans hpow_2c
  obtain ⟨hpatP_hv, hST_hv, hST_cost, hFR_hv, hFR_cost, hB2a_hv, hB2a_cost, hsh_eq, hs1_fr, _, _,
      hrunL_eq, hrunR_eq, hs2_fr, hnumR_lt, _, _, _, _, hs3_fr, hs3_pres0, hs3_read, hs3_fd, hs3_sh,
      hs3_max, hs3_ord, hs3_comp, hB2a_inv⟩ := caseB2_stage3_facts hn hb hc4 h3c hp h2p hcL hLn
    h2cb hlogn hperL hmin hT_lt hread hpack hfd_f htz_f hbuf_f hdisj_pack hdisj_fd hfd htz hinv
    hfitF hfitN
  set patP := (Memory.spec 0).clientResult s (readBlockProg (((base, 0), (b, w)), p * b))
  set shiftTbl := (Memory.spec 0).clientResult s (buildShiftTableProg ((b, p), patP))
  set s1 := (Memory.spec 0).clientState s (buildShiftTableProg ((b, p), patP))
  set runsRes := (Memory.spec 0).clientResult s1
    (findPeriodRunsProg (((base, n), (b, w)), ((c, p), (fdTbl, tzTbl))))
  set s2 := (Memory.spec 0).clientState s1
    (findPeriodRunsProg (((base, n), (b, w)), ((c, p), (fdTbl, tzTbl))))
  set s3 := (Memory.spec 0).clientState s2 (longCoversCaseB2aProg
    ((((base, n), (b, w)), ((c, p), (L, tzTbl))),
      (((runsRes.1.1, runsRes.1.2), (runsRes.2, shiftTbl)), (apBuf, logn))))
  obtain ⟨hB2b_hv, hB2b_cost, hB2b_fr, hB2b_pres, hB2b_inv⟩ := longCoversCaseB2bProg_spec
    (T := T) (w := w) (base := base) (n := n) (b := b) (c := c) (p := p) (L := L) (fdTbl := fdTbl)
    (runL := runsRes.1.1) (runR := runsRes.1.2) (numRuns := runsRes.2) (shiftTbl := shiftTbl)
    (apBuf := apBuf) (logn := logn) (s := s3)
    hn hb hc4 h3c hp h2p hcL hLn h2cb hlogn hperL hmin hbreak hT_lt hs3_read
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hs3_fd hs3_sh hs3_max hs3_ord hs3_comp hB2a_inv (hfitF.of_le (by omega)) hfitN
  have hpat_def : (Memory.spec 0).clientResult s (readBlockProg (((base, 0), (b, w)), p * b)) =
      patP := rfl
  have hsh_def : (Memory.spec 0).clientResult s (buildShiftTableProg ((b, p), patP)) =
      shiftTbl := rfl
  have hs1_def : (Memory.spec 0).clientState s (buildShiftTableProg ((b, p), patP)) = s1 := rfl
  have hruns_def : (Memory.spec 0).clientResult s1
      (findPeriodRunsProg (((base, n), (b, w)), ((c, p), (fdTbl, tzTbl)))) = runsRes := rfl
  have hs2_def : (Memory.spec 0).clientState s1
      (findPeriodRunsProg (((base, n), (b, w)), ((c, p), (fdTbl, tzTbl)))) = s2 := rfl
  have hs3_def : (Memory.spec 0).clientState s2 (longCoversCaseB2aProg
      ((((base, n), (b, w)), ((c, p), (L, tzTbl))),
        (((runsRes.1.1, runsRes.1.2), (runsRes.2, shiftTbl)), (apBuf, logn)))) = s3 := rfl
  have hst_all : (Memory.spec 0).clientState s (longCoversCaseB2Prog
      ((((base, n), (b, w)), ((c, p), (L, fdTbl))), ((tzTbl, apBuf), logn))) =
      (Memory.spec 0).clientState s3 (longCoversCaseB2bProg
        ((((base, n), (b, w)), ((c, p), (L, fdTbl))),
          (((runsRes.1.1, runsRes.1.2), (runsRes.2, shiftTbl)), (apBuf, logn)))) := by
    unfold longCoversCaseB2Prog; dsimp only
    rw [StateTransitionSpec.clientState_bind, clientState_readBlockProg, hpat_def,
      StateTransitionSpec.clientState_bind, hs1_def, hsh_def,
      StateTransitionSpec.clientState_bind, hs2_def, hruns_def,
      StateTransitionSpec.clientState_bind, hs3_def]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold longCoversCaseB2Prog; dsimp only
    refine validHistory_bind_step hpatP_hv ?_
    rw [clientState_readBlockProg, hpat_def]
    refine validHistory_bind_step hST_hv ?_
    rw [hs1_def, hsh_def]
    refine validHistory_bind_step hFR_hv ?_
    rw [hs2_def, hruns_def]
    refine validHistory_bind_step hB2a_hv ?_
    rw [hs3_def]; exact hB2b_hv
  · unfold longCoversCaseB2Prog; dsimp only
    rw [memoryCost_bind', memoryCost_readBlockProg, clientState_readBlockProg, hpat_def,
      memoryCost_bind', hs1_def, hsh_def, memoryCost_bind', hs2_def, hruns_def,
      memoryCost_bind', hs3_def]
    omega
  · rw [hst_all]; omega
  · intro a ha hdisj; rw [hst_all]
    exact (hB2b_pres a (by omega) hdisj).trans (hs3_pres0 a ha hdisj)
  · rw [hst_all]; exact hB2b_inv

private theorem realizes_longCoversCaseB2Prog :
    Realizes .exact longCoversCaseB2Prog
      (WordEncoding.encode (α := ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × ((ℕ × ℕ) × ℕ))))
      (WordEncoding.encode (α := Unit))
      (fun w d s ↦
        let ((((base, n), (b, ww)), ((c, p), (L, fdTbl))), ((tzTbl, apBuf), logn)) := d
        let T := packedText base n b w s.mem
        w = ww ∧ 2 ≤ w ∧ 1 ≤ b ∧ 4 ≤ c ∧ 3 * c ≤ n ∧ 1 ≤ p ∧ 2 * p ≤ c ∧
        c ≤ L ∧ L < n ∧ 2 * (c + 1) * b < w ∧ logn = Nat.log 2 n ∧
        IsPeriod (T.take L) p ∧
        (∀ q, 0 < q → q < p → ¬ IsPeriod (T.take c) q) ∧
        (∀ hLt : L < T.length, T[L]'hLt ≠ T[L - p]'(by omega)) ∧
        base + packedWords n b w ≤ s.frontier ∧
        fdTbl + 2 ^ (c * b) ≤ s.frontier ∧ tzTbl + 2 ^ (c * b) ≤ s.frontier ∧
        apBuf + 3 * (logn + 1) ≤ s.frontier ∧
        (apBuf + 3 * (logn + 1) ≤ base ∨ base + packedWords n b w ≤ apBuf) ∧
        apBuf + 3 * (logn + 1) ≤ fdTbl ∧
        (∀ x < 2 ^ (c * b), s.mem (fdTbl + x) = firstNonzeroChunk b c x) ∧
        (∀ x < 2 ^ (c * b), s.mem (tzTbl + x) = trailZeroChunks b c x) ∧
        APBufInv T apBuf (logn + 1) c s.mem ∧
        Fits w (s.frontier + 3 * 2 ^ (2 * (c + 1) * b) + 22 * (n / c) + c +
          2 ^ (logn / 2 + 1) + 46) ∧
        Fits w (2 ^ (logn + 2) + c + 1) ∧
        Fits w (2 * n + c + 2) ∧ Fits w (logn + 2))
      (fun d _ ↦
        let ((((_, n), (b, _)), ((c, _), _)), (_, logn)) := d
        2 * 2 ^ (2 * (c + 1) * b) * (c + 2) + 62 * (n / c) + 2 * c +
          4 * 2 ^ (logn / 2 + 1) + 2 * logn + 75) := by
  unfold longCoversCaseB2Prog
  realize [realizes_readBlockProg, realizes_wrapPre realizes_buildShiftTableProg,
    realizes_wrapPre realizes_findPeriodRunsProg, realizes_wrapPre realizes_longCoversCaseB2aProg,
    realizes_wrapPre realizes_longCoversCaseB2bProg]
  all_goals
    rcases d with ⟨⟨⟨⟨base, n⟩, ⟨b, ww⟩⟩, ⟨⟨c, p⟩, ⟨L, fdTbl⟩⟩⟩, ⟨⟨tzTbl, apBuf⟩, logn⟩⟩
    rcases h with ⟨rfl, hw2, hb1, hc4, h3c, hp1, h2p, hcL, hLn, h2cb, hlogn, hperL, hmin, hbreak,
      hpack, hfd_f, htz_f, hbuf_f, hdisj_pack, hdisj_fd, hfd, htz, hinv, hfitF, hfitPow, hfit2N,
      hfitLog⟩
    dsimp only at *
  all_goals
    have hcb : c * b < w := lt_of_le_of_lt (Nat.mul_le_mul_right b (by omega)) h2cb
    have hpb : p * b < w := lt_of_le_of_lt (Nat.mul_le_mul_right b (by omega)) hcb
    have h2pb : 2 * p * b < w := lt_of_le_of_lt (Nat.mul_le_mul_right b h2p) hcb
    have hbw : b ≤ w := le_trans (Nat.le_mul_of_pos_left b (by omega)) hcb.le
    have hpow_pos : 0 < 2 ^ (logn / 2) := Nat.two_pow_pos _
    have ⟨hpow_2p, hpow_c2, hpow_2c⟩ := pow_le_pow_2c1 (b := b) h2p
    have hpow_2p_big : 2 ^ (2 * p * b) ≤ 2 ^ (2 * (c + 1) * b) :=
      (hpow_2p.trans hpow_c2).trans hpow_2c
    try rw [clientState_readBlockProg]
    try first
      | exact lt_trans hpb Nat.lt_two_pow_self
      | exact ⟨n, rfl, by omega, hbw, hpb, by omega, hfitF.of_le (by omega)⟩
      | omega
      | (unfold WrapPre; dsimp only; exact ⟨by omega, hb1, hp1, h2pb,
          hfitF.of_le (by omega), hfit2N.of_le (by omega)⟩)
  all_goals
    obtain ⟨_, _, _, _, _, _, _, hsh_eq, hs1_fr, hs1_fd, hs1_tz, hrunL_eq, hrunR_eq, hs2_fr,
      hnumR_lt, hs2_tz, hs2_sh, hs2_max, hs2_inv, hs3_fr, _, hs3_read, hs3_fd, hs3_sh, hs3_max,
      hs3_ord, hs3_comp, hs3_inv⟩ := caseB2_stage3_facts (T := packedText base n b w s.mem)
        (length_packedText base n b w s.mem).symm hb1 hc4 h3c hp1 h2p hcL hLn h2cb hlogn hperL
        hmin packedText_lt (fun j hj ↦ (getElem_packedText hj).symm) hpack hfd_f htz_f hbuf_f
        hdisj_pack hdisj_fd hfd htz hinv hfitF (hfit2N.of_le (by omega))
    have hT3_eq := packedText_eq_of_read (length_packedText base n b w s.mem).symm hs3_read
    (try (unfold WrapPre; dsimp only; repeat' apply And.intro)) <;>
      first
        | exact rfl | exact hfit2N | exact hfitLog
        | exact hs1_fd | exact hs1_tz | exact hs2_tz | exact hs3_fd
        | exact hs3_max | exact hs3_ord | exact hs3_comp
        | exact apBufInv_slot_bounds hs2_inv
        | (with_reducible apply hfitF.of_le; omega)
        | (with_reducible apply hfitPow.of_le; omega)
        | (with_reducible apply hfit2N.of_le; omega)
        | exact fun x hx ↦ by rw [hs2_sh x hx]; exact firstShiftMatch_spec.1
        | exact fun j hj ↦ ⟨by have := (hs2_max j hj).1; omega, (hs2_max j hj).2.1⟩
        | (rw [hT3_eq]; exact hperL)
        | (rw [hT3_eq]; exact hmin)
        | (intro hLt; simp only [hT3_eq] at hLt ⊢; exact hbreak hLt)
        | exact fun x hx ↦ by rw [hT3_eq]; exact hs3_sh x hx
        | (rw [hT3_eq]; exact hs3_inv)
        | omega
        | (have h1 : 2 ^ (2 * p * b) * (p + 1) ≤ 2 ^ (2 * (c + 1) * b) * (c + 2) :=
             Nat.mul_le_mul hpow_2p_big (by omega)
           have h2 : 2 * 2 ^ (2 * (c + 1) * b) * (c + 2) =
               2 * (2 ^ (2 * (c + 1) * b) * (c + 2)) := by ring
           omega)

/-! ## 3. Full Sublinear-Time Long-Cover Program (`longCoversProg`) -/

/-- Workspace allocation budget for `longCoversProg` (`O(2^(2*(c+1)*b) + n / c + c + √n)`). -/
@[expose] def longCoversSpaceBudget (n b c logn : ℕ) : ℕ :=
  5 * 2 ^ (2 * (c + 1) * b) + 24 * (n / c) + 4 * c + 2 ^ (logn / 2 + 1) + 64

theorem longCoversSpaceBudget_le {n b c logn : ℕ}
    (h1 : 2 ^ (2 * (c + 1) * b) ≤ n / c) (h2 : 2 ^ (logn / 2 + 1) ≤ n / c)
    (h3 : 3 * c ≤ n) (h4 : 4 * (n / c) ≤ n) :
    longCoversSpaceBudget n b c logn ≤ 9 * n + 64 := by
  unfold longCoversSpaceBudget; omega

/-- Full sublinear-time long-cover Word RAM program (`arXiv:2409.14559`, Lemma 2 / Section 3.2):
starting from `APBufInv T apBuf (logn + 1) c s.mem`, computes all covers of length `> c` and merges
them into `apBuf` in `O(2^(2*(c+1)*b) * (c + 2) + n / c + c + √n + log n)` Word RAM time. -/
def longCoversProg (d : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) : Memory.Prog Unit :=
  let (((base, n), (b, w)), ((c, apBuf), logn)) := d
  do
    let fdTbl ← buildFirstDiffProg (b, c)
    let tzTbl ← buildTrailZeroProg (b, c)
    let p ← minPeriodPrefixProg (((base, n), (b, w)), c)
    if c / 2 < p then
      longCoversCaseAProg (((base, n), (b, w)), ((c, fdTbl), (apBuf, logn)))
    else do
      let L ← packedPerRightProg (((((base, n), (b, w)), (c, fdTbl)), p), c)
      if L = n then
        longCoversCaseB1Prog ((apBuf, logn), ((n, c), p))
      else
        longCoversCaseB2Prog
          ((((base, n), (b, w)), ((c, p), (L, fdTbl))), ((tzTbl, apBuf), logn))

private theorem longCovers_tables_facts
    {T : List ℕ} {w base n b c apBuf logn : ℕ} {s : Memory.State}
    (hn : n = T.length) (hb : 0 < b) (hc4 : 4 ≤ c) (h3c : 3 * c ≤ n) (h2cb : 2 * (c + 1) * b < w)
    (hT_lt : ∀ a ∈ T, a < 2 ^ b)
    (hread : ∀ j (hj : j < T.length), readPacked base b w s.mem j = T[j]'hj)
    (hpack : base + packedWords n b w ≤ s.frontier)
    (hbuf_f : apBuf + 3 * (logn + 1) ≤ s.frontier)
    (hinv : APBufInv T apBuf (logn + 1) c s.mem)
    (hfitF : Fits w (s.frontier + longCoversSpaceBudget n b c logn))
    (hfitN : Fits w (n + 2)) :
    let fdTbl := (Memory.spec 0).clientResult s (buildFirstDiffProg (b, c))
    let s1 := (Memory.spec 0).clientState s (buildFirstDiffProg (b, c))
    let tzTbl := (Memory.spec 0).clientResult s1 (buildTrailZeroProg (b, c))
    let s2 := (Memory.spec 0).clientState s1 (buildTrailZeroProg (b, c))
    let p := (Memory.spec 0).clientResult s2 (minPeriodPrefixProg (((base, n), (b, w)), c))
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (buildFirstDiffProg (b, c))) ∧
    memoryCost (buildFirstDiffProg (b, c)) s ≤ 2 * 2 ^ (c * b) + 1 ∧
    (Memory.spec w).ValidHistory s1
      ((Memory.spec w).clientHistory s1 (buildTrailZeroProg (b, c))) ∧
    memoryCost (buildTrailZeroProg (b, c)) s1 ≤ 2 * 2 ^ (c * b) + 1 ∧
    (Memory.spec w).ValidHistory s2
      ((Memory.spec w).clientHistory s2 (minPeriodPrefixProg (((base, n), (b, w)), c))) ∧
    memoryCost (minPeriodPrefixProg (((base, n), (b, w)), c)) s2 ≤ 2 * c ∧
    fdTbl = s.frontier ∧
    s1.frontier = s.frontier + 2 ^ (c * b) ∧
    tzTbl = s1.frontier ∧
    s2.frontier = s1.frontier + 2 ^ (c * b) ∧
    (∀ a < s.frontier, s2.mem a = s.mem a) ∧
    (∀ j (hj : j < T.length), readPacked base b w s2.mem j = T[j]'hj) ∧
    (∀ x < 2 ^ (c * b), s2.mem (fdTbl + x) = firstNonzeroChunk b c x) ∧
    (∀ x < 2 ^ (c * b), s2.mem (tzTbl + x) = trailZeroChunks b c x) ∧
    APBufInv T apBuf (logn + 1) c s2.mem ∧
    (Memory.spec 0).clientState s2 (minPeriodPrefixProg (((base, n), (b, w)), c)) = s2 ∧
    1 ≤ p ∧ p ≤ c / 2 + 1 ∧
    (p ≤ c / 2 → IsPeriod (T.take c) p ∧ ∀ q, 0 < q → q < p → ¬ IsPeriod (T.take c) q) ∧
    (p = c / 2 + 1 → IsAperiodic (T.take c)) := by
  dsimp only
  have hcb : c * b < w := lt_of_le_of_lt (Nat.mul_le_mul_right b (by omega)) h2cb
  have hw : 0 < w := by omega
  have hpow_pos : 0 < 2 ^ (logn / 2) := Nat.two_pow_pos _
  have hpow_c : 2 ^ (c * b) ≤ 2 ^ (2 * (c + 1) * b) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right b (by omega))
  have hFD := buildFirstDiffProg_spec (w := w) (b := b) (len := c) (s := s)
    (hfitF.of_le (by unfold longCoversSpaceBudget; omega)) (hfitN.of_le (by omega))
  set s1 := (Memory.spec 0).clientState s (buildFirstDiffProg (b, c))
  have hs1_fr : s1.frontier = s.frontier + 2 ^ (c * b) := hFD.2.2.2.1
  have hs1_pres : ∀ a < s.frontier, s1.mem a = s.mem a := hFD.2.2.2.2.1
  have hTZ := buildTrailZeroProg_spec (w := w) (b := b) (len := c) (s := s1)
    (hfitF.of_le (by rw [hs1_fr]; unfold longCoversSpaceBudget; omega)) (hfitN.of_le (by omega))
  set s2 := (Memory.spec 0).clientState s1 (buildTrailZeroProg (b, c))
  have hs2_fr : s2.frontier = s1.frontier + 2 ^ (c * b) := hTZ.2.2.2.1
  have hs2_pres1 : ∀ a < s1.frontier, s2.mem a = s1.mem a := hTZ.2.2.2.2.1
  have hs2_pres0 : ∀ a < s.frontier, s2.mem a = s.mem a := fun a ha ↦
    (hs2_pres1 a (by omega)).trans (hs1_pres a ha)
  have hs2_read : ∀ j (hj : j < T.length), readPacked base b w s2.mem j = T[j]'hj := fun j hj ↦
    (readPacked_congr (base := base) (N := n) (k := b) (w := w) hw
      (fun a ha ↦ hs2_pres0 a (by omega)) (by omega)).trans (hread j hj)
  have hMP := minPeriodPrefixProg_spec (T := T) (w := w) (base := base) (n := n) (b := b) (c := c)
    (s := s2) hn hb (by omega) (by omega) hcb (by omega) hT_lt hs2_read
  exact ⟨hFD.1, hFD.2.1, hTZ.1, hTZ.2.1, hMP.1, hMP.2.1, hFD.2.2.1, hs1_fr, hTZ.2.2.1, hs2_fr,
    hs2_pres0, hs2_read, fun x hx ↦ (hs2_pres1 _ (by omega)).trans (hFD.2.2.2.2.2 x hx),
    hTZ.2.2.2.2.2, apBufInv_congr (fun a ha1 ha2 ↦ hs2_pres0 a (by omega)) hinv, hMP.2.2.1,
    hMP.2.2.2.1, hMP.2.2.2.2.1, hMP.2.2.2.2.2.1, hMP.2.2.2.2.2.2⟩

/-- Exact specification of `longCoversProg`: starting from `APBufInv T apBuf (logn + 1) c s.mem`,
establishes `APBufInv T apBuf (logn + 1) n s'.mem` with total frontier growth at most
`longCoversSpaceBudget n b c logn` and `O(2^(2*(c+1)*b) + n / c + c + √n + log n)` memory ops. -/
theorem longCoversProg_spec
    {T : List ℕ} {w base n b c apBuf logn : ℕ} {s : Memory.State}
    (hn : n = T.length) (hb : 0 < b) (hc4 : 4 ≤ c) (h3c : 3 * c ≤ n)
    (h2cb : 2 * (c + 1) * b < w) (hlogn : logn = Nat.log 2 n)
    (hT_lt : ∀ a ∈ T, a < 2 ^ b)
    (hread : ∀ j (hj : j < T.length), readPacked base b w s.mem j = T[j]'hj)
    (hpack : base + packedWords n b w ≤ s.frontier)
    (hbuf_front : apBuf + 3 * (logn + 1) ≤ s.frontier)
    (hdisj_buf_pack : apBuf + 3 * (logn + 1) ≤ base ∨ base + packedWords n b w ≤ apBuf)
    (hinv : APBufInv T apBuf (logn + 1) c s.mem)
    (hfitF : Fits w (s.frontier + longCoversSpaceBudget n b c logn))
    (hfitN : Fits w (n + 2)) :
    let d := (((base, n), (b, w)), ((c, apBuf), logn))
    let s' := (Memory.spec 0).clientState s (longCoversProg d)
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (longCoversProg d)) ∧
    memoryCost (longCoversProg d) s ≤
      10 * 2 ^ (2 * (c + 1) * b) + 310 * (n / c) + 6 * c + 7 * 2 ^ (logn / 2 + 1) +
        5 * (logn + 1) + 360 ∧
    s'.frontier ≤ s.frontier + longCoversSpaceBudget n b c logn ∧
    (∀ a < s.frontier, (a < apBuf ∨ apBuf + 3 * (logn + 1) ≤ a) → s'.mem a = s.mem a) ∧
    APBufInv T apBuf (logn + 1) n s'.mem := by
  have hcb : c * b < w := lt_of_le_of_lt (Nat.mul_le_mul_right b (by omega)) h2cb
  have h2c_b : 2 * c * b < w := lt_of_le_of_lt (Nat.mul_le_mul_right b (by omega)) h2cb
  have hpow_pos : 0 < 2 ^ (logn / 2) := Nat.two_pow_pos _
  have hpow_c : 2 ^ (c * b) ≤ 2 ^ (2 * (c + 1) * b) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right b (by omega))
  have hpow_2c : 2 ^ (2 * c * b) ≤ 2 ^ (2 * (c + 1) * b) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right b (by omega))
  obtain ⟨hFD_hv, hFD_cost, hTZ_hv, hTZ_cost, hMP_hv, hMP_cost, hfd_eq, hs1_fr, htz_eq, hs2_fr,
      hs2_pres0, hs2_read, hs2_fd, hs2_tz, hs2_inv, hMP_st, hp1, hp_ub, hMP_per, hMP_aper⟩ :=
    longCovers_tables_facts hn hb hc4 h3c h2cb hT_lt hread hpack hbuf_front hinv hfitF hfitN
  set fdTbl := (Memory.spec 0).clientResult s (buildFirstDiffProg (b, c))
  set s1 := (Memory.spec 0).clientState s (buildFirstDiffProg (b, c))
  set tzTbl := (Memory.spec 0).clientResult s1 (buildTrailZeroProg (b, c))
  set s2 := (Memory.spec 0).clientState s1 (buildTrailZeroProg (b, c))
  set p := (Memory.spec 0).clientResult s2 (minPeriodPrefixProg (((base, n), (b, w)), c))
  have hfd_def : (Memory.spec 0).clientResult s (buildFirstDiffProg (b, c)) = fdTbl := rfl
  have hs1_def : (Memory.spec 0).clientState s (buildFirstDiffProg (b, c)) = s1 := rfl
  have htz_def : (Memory.spec 0).clientResult s1 (buildTrailZeroProg (b, c)) = tzTbl := rfl
  have hs2_def : (Memory.spec 0).clientState s1 (buildTrailZeroProg (b, c)) = s2 := rfl
  have hp_def : (Memory.spec 0).clientResult s2 (minPeriodPrefixProg (((base, n), (b, w)), c)) =
      p := rfl
  by_cases hA : c / 2 < p
  · have hAper : IsAperiodic (T.take c) := hMP_aper (by omega)
    have hCA := longCoversCaseAProg_spec (T := T) (w := w) (base := base) (n := n) (b := b)
      (c := c) (fdTbl := fdTbl) (apBuf := apBuf) (logn := logn) (s := s2)
      hn hb hc4 h3c h2c_b hlogn hAper hT_lt hs2_read (by omega) (by omega) (by omega) hs2_fd
      hs2_inv (hfitF.of_le (by unfold longCoversSpaceBudget; omega)) hfitN
    have hst_all : (Memory.spec 0).clientState s
        (longCoversProg (((base, n), (b, w)), ((c, apBuf), logn))) =
        (Memory.spec 0).clientState s2
          (longCoversCaseAProg (((base, n), (b, w)), ((c, fdTbl), (apBuf, logn)))) := by
      unfold longCoversProg; dsimp only
      rw [StateTransitionSpec.clientState_bind, hfd_def, hs1_def,
        StateTransitionSpec.clientState_bind, htz_def, hs2_def,
        StateTransitionSpec.clientState_bind, hp_def, hMP_st]
      simp only [hA, ↓reduceIte]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold longCoversProg; dsimp only
      refine validHistory_bind_step hFD_hv ?_
      rw [hfd_def, hs1_def]
      refine validHistory_bind_step hTZ_hv ?_
      rw [htz_def, hs2_def]
      refine validHistory_bind_step hMP_hv ?_
      rw [hp_def, hMP_st]; simp only [hA, ↓reduceIte]; exact hCA.1
    · unfold longCoversProg; dsimp only
      rw [memoryCost_bind', hfd_def, hs1_def, memoryCost_bind', htz_def, hs2_def,
        memoryCost_bind', hp_def, hMP_st]
      simp only [hA, ↓reduceIte]
      have c4 := hCA.2.1; omega
    · rw [hst_all]; have := hCA.2.2.1; unfold longCoversSpaceBudget; omega
    · intro a ha hdisj; rw [hst_all]
      exact (hCA.2.2.2.1 a (by omega) hdisj).trans (hs2_pres0 a ha)
    · rw [hst_all]; exact hCA.2.2.2.2
  · have hp_le : p ≤ c / 2 := by omega
    have h2p : 2 * p ≤ c := by omega
    obtain ⟨hper_c, hmin⟩ := hMP_per hp_le
    have hPR := packedPerRightProg_spec (w := w) (base := base) (n := n) (b := b) (c := c)
      (fdTbl := fdTbl) (p := p) (pos := c) (s := s2) hb (by omega) hcb (by omega) (by omega)
      (by omega) (by omega) hs2_fd
    set L := (Memory.spec 0).clientResult s2
      (packedPerRightProg (((((base, n), (b, w)), (c, fdTbl)), p), c))
    have hL_def : (Memory.spec 0).clientResult s2
        (packedPerRightProg (((((base, n), (b, w)), (c, fdTbl)), p), c)) = L := rfl
    have hPR_st : (Memory.spec 0).clientState s2
        (packedPerRightProg (((((base, n), (b, w)), (c, fdTbl)), p), c)) = s2 := hPR.2.2.1
    have hL_eq : L = c + perExtR (readPacked base b w s2.mem) n p c := hPR.2.2.2
    have hperR_le_n : perExtR (readPacked base b w s2.mem) n p c ≤ n :=
      (perExtR_le _ n p c).trans (Nat.sub_le _ _)
    have hdiv_perR : perExtR (readPacked base b w s2.mem) n p c / c ≤ n / c :=
      Nat.div_le_div_right hperR_le_n
    obtain ⟨hcL, hLn_le, hperL, hbreakL'⟩ :=
      isPeriod_take_of_perExtR hn hp1 (by omega) (by omega) hL_eq hs2_read hper_c
    by_cases hLn : L = n
    · have hperT : IsPeriod T p := by
        simpa only [hLn, hn, List.take_length] using hperL
      have hCB1 := longCoversCaseB1Prog_spec (T := T) (w := w) (apBuf := apBuf) (logn := logn)
        (n := n) (c := c) (p := p) (s := s2) hn hp1 h2p (by omega) hlogn hperT hmin hs2_inv
        (by omega) (hfitN.of_le (by omega))
      have hst_all : (Memory.spec 0).clientState s
          (longCoversProg (((base, n), (b, w)), ((c, apBuf), logn))) =
          (Memory.spec 0).clientState s2 (longCoversCaseB1Prog ((apBuf, logn), ((n, c), p))) := by
        unfold longCoversProg; dsimp only
        rw [StateTransitionSpec.clientState_bind, hfd_def, hs1_def,
          StateTransitionSpec.clientState_bind, htz_def, hs2_def,
          StateTransitionSpec.clientState_bind, hp_def, hMP_st]
        simp only [hA, ↓reduceIte]
        rw [StateTransitionSpec.clientState_bind, hL_def, hPR_st]
        simp only [hLn, ↓reduceIte]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · unfold longCoversProg; dsimp only
        refine validHistory_bind_step hFD_hv ?_
        rw [hfd_def, hs1_def]
        refine validHistory_bind_step hTZ_hv ?_
        rw [htz_def, hs2_def]
        refine validHistory_bind_step hMP_hv ?_
        rw [hp_def, hMP_st]; simp only [hA, ↓reduceIte]
        refine validHistory_bind_step hPR.1 ?_
        rw [hL_def, hPR_st]; simp only [hLn, ↓reduceIte]; exact hCB1.1
      · unfold longCoversProg; dsimp only
        rw [memoryCost_bind', hfd_def, hs1_def, memoryCost_bind', htz_def, hs2_def,
          memoryCost_bind', hp_def, hMP_st]
        simp only [hA, ↓reduceIte]
        rw [memoryCost_bind', hL_def, hPR_st]
        simp only [hLn, ↓reduceIte]
        have c4 := hPR.2.1; have c5 := hCB1.2.1; omega
      · rw [hst_all, hCB1.2.2.1]; unfold longCoversSpaceBudget; omega
      · intro a ha hdisj; rw [hst_all]
        exact (hCB1.2.2.2.1 a hdisj).trans (hs2_pres0 a ha)
      · rw [hst_all]; exact hCB1.2.2.2.2
    · have hL_lt : L < n := by omega
      have hB2 := longCoversCaseB2Prog_spec (T := T) (w := w) (base := base) (n := n) (b := b)
        (c := c) (p := p) (L := L) (fdTbl := fdTbl) (tzTbl := tzTbl) (apBuf := apBuf)
        (logn := logn) (s := s2) hn hb hc4 h3c hp1 h2p hcL hL_lt h2cb hlogn hperL hmin
        (hbreakL' (by omega)) hT_lt hs2_read (by omega) (by omega) (by omega) (by omega)
        hdisj_buf_pack (by omega) hs2_fd hs2_tz hs2_inv
        (hfitF.of_le (by unfold longCoversSpaceBudget; omega)) hfitN
      have hst_all : (Memory.spec 0).clientState s
          (longCoversProg (((base, n), (b, w)), ((c, apBuf), logn))) =
          (Memory.spec 0).clientState s2 (longCoversCaseB2Prog
            ((((base, n), (b, w)), ((c, p), (L, fdTbl))), ((tzTbl, apBuf), logn))) := by
        unfold longCoversProg; dsimp only
        rw [StateTransitionSpec.clientState_bind, hfd_def, hs1_def,
          StateTransitionSpec.clientState_bind, htz_def, hs2_def,
          StateTransitionSpec.clientState_bind, hp_def, hMP_st]
        simp only [hA, ↓reduceIte]
        rw [StateTransitionSpec.clientState_bind, hL_def, hPR_st]
        simp only [hLn, ↓reduceIte]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · unfold longCoversProg; dsimp only
        refine validHistory_bind_step hFD_hv ?_
        rw [hfd_def, hs1_def]
        refine validHistory_bind_step hTZ_hv ?_
        rw [htz_def, hs2_def]
        refine validHistory_bind_step hMP_hv ?_
        rw [hp_def, hMP_st]; simp only [hA, ↓reduceIte]
        refine validHistory_bind_step hPR.1 ?_
        rw [hL_def, hPR_st]; simp only [hLn, ↓reduceIte]; exact hB2.1
      · unfold longCoversProg; dsimp only
        rw [memoryCost_bind', hfd_def, hs1_def, memoryCost_bind', htz_def, hs2_def,
          memoryCost_bind', hp_def, hMP_st]
        simp only [hA, ↓reduceIte]
        rw [memoryCost_bind', hL_def, hPR_st]
        simp only [hLn, ↓reduceIte]
        have c4 := hPR.2.1; have c5 := hB2.2.1; omega
      · rw [hst_all]; have := hB2.2.2.1; unfold longCoversSpaceBudget; omega
      · intro a ha hdisj; rw [hst_all]
        exact (hB2.2.2.2.1 a (by omega) hdisj).trans (hs2_pres0 a ha)
      · rw [hst_all]; exact hB2.2.2.2.2

/-- Uniform `Realizes .exact` (`¬ReadsWidth`) certificate for `longCoversProg`:
total work `O(2^(2*(c+1)*b) * (c + 2) + n / c + c + √n + log n)`. -/
theorem realizes_longCoversProg :
    Realizes .exact longCoversProg
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w d s ↦
        let (((base, n), (b, ww)), ((c, apBuf), logn)) := d
        let T := packedText base n b w s.mem
        w = ww ∧ 2 ≤ w ∧ 1 ≤ b ∧ 4 ≤ c ∧ 3 * c ≤ n ∧ 2 * (c + 1) * b < w ∧
        logn = Nat.log 2 n ∧
        base + packedWords n b w ≤ s.frontier ∧
        apBuf + 3 * (logn + 1) ≤ s.frontier ∧
        (apBuf + 3 * (logn + 1) ≤ base ∨ base + packedWords n b w ≤ apBuf) ∧
        APBufInv T apBuf (logn + 1) c s.mem ∧
        Fits w (s.frontier + longCoversSpaceBudget n b c logn) ∧
        Fits w (2 ^ (logn + 2) + c + 1) ∧
        Fits w (2 * n + c + 2) ∧ Fits w (logn + 2))
      (fun d _ ↦
        let (((_, n), (b, _)), ((c, _), logn)) := d
        4 * 2 ^ (2 * (c + 1) * b) * (c + 2) + 64 * (n / c) + 3 * c +
          4 * 2 ^ (logn / 2 + 1) + 2 * logn + 80) := by
  unfold longCoversProg
  realize [realizes_wrapPre realizes_buildFirstDiffProg,
    realizes_wrapPre realizes_buildTrailZeroProg, realizes_wrapPre realizes_minPeriodPrefixProg,
    realizes_wrapPre realizes_longCoversCaseAProg, realizes_wrapPre realizes_packedPerRightProg,
    realizes_wrapPre realizes_longCoversCaseB1Prog, realizes_wrapPre realizes_longCoversCaseB2Prog]
  all_goals
    rcases d with ⟨⟨⟨base, n⟩, ⟨b, ww⟩⟩, ⟨⟨c, apBuf⟩, logn⟩⟩
    rcases h with ⟨rfl, hw2, hb1, hc4, h3c, h2cb, hlogn, hpack, hbuf_f, hdisj, hinv,
      hfitF, hfitPow, hfit2N, hfitLog⟩
    dsimp only at *
  all_goals
    have hcb : c * b < w := lt_of_le_of_lt (Nat.mul_le_mul_right b (by omega)) h2cb
    have h2c_b : 2 * c * b < w := lt_of_le_of_lt (Nat.mul_le_mul_right b (by omega)) h2cb
    have hpow_pos : 0 < 2 ^ (logn / 2) := Nat.two_pow_pos _
    have hpow_c : 2 ^ (c * b) ≤ 2 ^ (2 * (c + 1) * b) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right b (by omega))
    have hpow_2c : 2 ^ (2 * c * b) ≤ 2 ^ (2 * (c + 1) * b) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right b (by omega))
    have h2fit : Fits w 2 :=
      lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) hw2)
    try first
      | exact h2fit
      | omega
      | (unfold WrapPre; dsimp only; exact ⟨by omega, hb1, by omega, hcb,
          hfitF.of_le (by unfold longCoversSpaceBudget; omega), hfit2N.of_le (by omega)⟩)
  all_goals
    obtain ⟨_, _, _, _, _, _, hfd_eq, hs1_fr, htz_eq, hs2_fr, hs2_pres0, _, hs2_fd, hs2_tz, hs2_inv,
      hMP_st, hp1, hp_ub, hMP_per, hMP_aper⟩ := longCovers_tables_facts
        (T := packedText base n b w s.mem) (length_packedText base n b w s.mem).symm hb1 hc4 h3c
        h2cb packedText_lt (fun j hj ↦ (getElem_packedText hj).symm) hpack hbuf_f hinv hfitF
        (hfit2N.of_le (by omega))
    have hT2_eq : packedText base n b w
        ((Memory.spec 0).clientState ((Memory.spec 0).clientState s (buildFirstDiffProg (b, c)))
          (buildTrailZeroProg (b, c))).mem = packedText base n b w s.mem :=
      packedText_congr (by omega) hpack hs2_pres0
    simp only [hMP_st] at *
    try ((try (unfold WrapPre; dsimp only; repeat' apply And.intro)) <;>
      first
        | exact rfl | exact hfit2N | exact hfitLog
        | exact hs2_fd
        | (with_reducible apply hfitF.of_le; unfold longCoversSpaceBudget; omega)
        | (with_reducible apply hfit2N.of_le; omega)
        | (rw [hT2_eq]; exact hMP_aper (by omega))
        | (rw [hT2_eq]; exact hs2_inv)
        | omega
        | (have h1 : 2 ^ (c * b) * (c + 1) ≤ 2 ^ (2 * (c + 1) * b) * (c + 2) :=
             Nat.mul_le_mul hpow_c (by omega)
           have h2 : 2 ^ (2 * c * b) * (c + 1) ≤ 2 ^ (2 * (c + 1) * b) * (c + 2) :=
             Nat.mul_le_mul hpow_2c (by omega)
           have h2m : 2 * 2 ^ (2 * (c + 1) * b) * (c + 2) =
               2 * (2 ^ (2 * (c + 1) * b) * (c + 2)) := by ring
           have h4m : 4 * 2 ^ (2 * (c + 1) * b) * (c + 2) =
               4 * (2 ^ (2 * (c + 1) * b) * (c + 2)) := by ring
           have h3 : ∀ f q, perExtR f n q c / c ≤ n / c := fun f q ↦
             Nat.div_le_div_right ((perExtR_le f n q c).trans (Nat.sub_le _ _))
           have := h3 (readPacked base b w
               ((Memory.spec 0).clientState
                 ((Memory.spec 0).clientState s (buildFirstDiffProg (b, c)))
                 (buildTrailZeroProg (b, c))).mem)
             ((Memory.spec 0).clientResult
               ((Memory.spec 0).clientState
                 ((Memory.spec 0).clientState s (buildFirstDiffProg (b, c)))
                 (buildTrailZeroProg (b, c))) (minPeriodPrefixProg (((base, n), (b, w)), c)))
           split_ifs <;> omega))
  all_goals
    have hp_le : (Memory.spec 0).clientResult
        ((Memory.spec 0).clientState ((Memory.spec 0).clientState s (buildFirstDiffProg (b, c)))
          (buildTrailZeroProg (b, c))) (minPeriodPrefixProg (((base, n), (b, w)), c)) ≤
        c / 2 := by omega
    obtain ⟨hper_c, hmin⟩ := hMP_per hp_le
    set fdTbl := (Memory.spec 0).clientResult s (buildFirstDiffProg (b, c))
    set s2 := (Memory.spec 0).clientState
      ((Memory.spec 0).clientState s (buildFirstDiffProg (b, c))) (buildTrailZeroProg (b, c))
    set p := (Memory.spec 0).clientResult s2 (minPeriodPrefixProg (((base, n), (b, w)), c))
    have hT2_s2 : packedText base n b w s2.mem = packedText base n b w s.mem := hT2_eq
    have hPR := packedPerRightProg_spec (w := w) (base := base) (n := n) (b := b)
      (c := c) (fdTbl := fdTbl) (p := p) (pos := c) (s := s2) hb1 (by omega) hcb
      (by omega) (by omega) (by omega) (by omega) hs2_fd
    have hPR_st : (Memory.spec 0).clientState s2
        (packedPerRightProg (((((base, n), (b, w)), (c, fdTbl)), p), c)) = s2 := hPR.2.2.1
    have hL_eq : (Memory.spec 0).clientResult s2
        (packedPerRightProg (((((base, n), (b, w)), (c, fdTbl)), p), c)) =
        c + perExtR (readPacked base b w s2.mem) n p c := hPR.2.2.2
    set T2 := packedText base n b w s2.mem
    have hT2len : n = T2.length := (length_packedText base n b w s2.mem).symm
    have hs2_read : ∀ j (hj : j < T2.length), readPacked base b w s2.mem j = T2[j]'hj :=
      fun j hj ↦ (getElem_packedText hj).symm
    have hper_c2 : IsPeriod (T2.take c) p := by rwa [hT2_s2]
    obtain ⟨hcL, hLn_le, hperL, hbreakL'⟩ :=
      isPeriod_take_of_perExtR hT2len hp1 (by omega) (by omega) hL_eq hs2_read hper_c2
    rw [hPR_st]
    have hT2_raw : packedText base n b w s2.mem = packedText base n b w s.mem := hT2_eq
    (unfold WrapPre; dsimp only; repeat' apply And.intro) <;>
      first
        | exact rfl | exact hfit2N | exact hfitLog | exact hdisj
        | exact hs2_fd | exact hs2_tz | exact hperL | exact hbreakL'
        | exact apBufInv_slot_bounds hs2_inv
        | (rw [hT2_raw]; exact hmin)
        | (rw [hT2_raw]; exact hs2_inv)
        | (with_reducible apply hfitF.of_le; unfold longCoversSpaceBudget; omega)
        | (with_reducible apply hfitPow.of_le; omega)
        | (with_reducible apply hfit2N.of_le; omega)
        | omega

end Papers.arxiv_2409_14559

end
