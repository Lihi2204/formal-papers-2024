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

public import Papers.arxiv_2409_14559.LongCoversFilter
public import Papers.arxiv_2409_14559.LongCoversZ
public import Papers.arxiv_2409_14559.RadixSort
public import Papers.arxiv_2409_14559.SparseZCovers
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.ValidProg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Long-Cover Case Subprograms and Shared Pipeline (`arXiv:2409.14559`, Lemma 2)

This module provides the shared helpers and case subprograms used by `longCoversProg`
(`LongCovers.lean`):

1. **Shared helpers**: `packedText`, `apBufInv_extend_no_covers`, `apBufInv_slot_bounds`,
   `occCount_le_of_aperiodic_gap`, `radixBase_bounds`, and `caseB1_ap_eq`.
2. **`sparseZDllCoversProg`**: shared `packedSparseZProg` → `radixSortIdxProg` → `dllCoversProg`
   pipeline used by both Case A (`T.take c` aperiodic) and Case B2b (long covers `(L .. n]`).
3. **`longCoversCaseAProg`**: handles the aperiodic prefix case `c / 2 < p`.
4. **`longCoversCaseB1Prog`**: handles the globally periodic case `p ≤ c / 2, L = n`.
5. **`longCoversCaseB2aProg`**: handles covers in `(c .. L]` when `p ≤ c / 2, L < n`.

## Main definitions

* `Papers.arxiv_2409_14559.packedText`: text decoded from packed memory.
* `Papers.arxiv_2409_14559.sparseZDllCoversProg`: shared sparse-Z + radix-sort + DLL sweep.
* `Papers.arxiv_2409_14559.longCoversCaseAProg`: Case A subprogram.
* `Papers.arxiv_2409_14559.longCoversCaseB1Prog`: Case B1 subprogram.
* `Papers.arxiv_2409_14559.longCoversCaseB2aProg`: Case B2a subprogram.

## Main results

* `Papers.arxiv_2409_14559.sparseZDllCoversProg_spec`, `realizes_sparseZDllCoversProg`.
* `Papers.arxiv_2409_14559.longCoversCaseAProg_spec`, `realizes_longCoversCaseAProg`.
* `Papers.arxiv_2409_14559.longCoversCaseB1Prog_spec`, `realizes_longCoversCaseB1Prog`.
* `Papers.arxiv_2409_14559.longCoversCaseB2aProg_spec`, `realizes_longCoversCaseB2aProg`.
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

/-! ## Shared Pure Helpers -/

/-- Decoded length-`n` symbol list stored in `b`-bit packed form starting at `base`. -/
@[expose] def packedText (base n b w : ℕ) (mem : ℕ → ℕ) : List ℕ :=
  List.ofFn fun j : Fin n ↦ readPacked base b w mem j.val

@[simp]
theorem length_packedText (base n b w : ℕ) (mem : ℕ → ℕ) :
    (packedText base n b w mem).length = n := by
  simp [packedText]

theorem getElem_packedText {base n b w : ℕ} {mem : ℕ → ℕ} {j : ℕ}
    (hj : j < (packedText base n b w mem).length) :
    (packedText base n b w mem)[j]'hj = readPacked base b w mem j := by
  simp [packedText]

theorem packedText_lt {base n b w : ℕ} {mem : ℕ → ℕ} :
    ∀ a ∈ packedText base n b w mem, a < 2 ^ b := by
  intro a ha
  rw [List.mem_iff_getElem] at ha
  obtain ⟨j, hj, rfl⟩ := ha
  rw [getElem_packedText hj]
  exact readBitSlice_lt _ _ _ _ _ _

theorem packedText_eq_of_hread {T : List ℕ} {base n b w : ℕ} {mem : ℕ → ℕ}
    (hn : n = T.length)
    (hread : ∀ j (hj : j < T.length), readPacked base b w mem j = T[j]'hj) :
    packedText base n b w mem = T := by
  apply List.ext_getElem
  · rw [length_packedText, hn]
  · intro j hj1 hj2
    rw [getElem_packedText hj1, hread j hj2]

theorem packedText_congr {base n b w fr : ℕ} {mem₁ mem₂ : ℕ → ℕ}
    (hw : 0 < w) (hpack : base + packedWords n b w ≤ fr)
    (hpres : ∀ a < fr, mem₁ a = mem₂ a) :
    packedText base n b w mem₁ = packedText base n b w mem₂ := by
  apply List.ext_getElem
  · simp
  · intro j hj1 _
    rw [length_packedText] at hj1
    rw [getElem_packedText, getElem_packedText]
    exact readPacked_congr (base := base) (N := n) (k := b) (w := w) hw
      (fun a ha ↦ hpres a (by omega)) hj1

/-- Extending `APBufInv` across an interval `(lo .. hi]` containing no cover lengths. -/
theorem apBufInv_extend_no_covers {T : List ℕ} {apBuf slots lo hi : ℕ} {mem : ℕ → ℕ}
    (hlo : lo ≤ hi) (hinv : APBufInv T apBuf slots lo mem)
    (hnone : ∀ ℓ, lo < ℓ → ℓ ≤ hi → ¬ IsCover (T.take ℓ) T) :
    APBufInv T apBuf slots hi mem := by
  intro k hk
  obtain ⟨hset, hcan⟩ := hinv k hk
  refine ⟨?_, hcan⟩
  rw [hset]
  ext ℓ
  simp only [Finset.mem_filter, mem_coverLengths]
  constructor
  · rintro ⟨⟨hℓ1, hℓn, hcov⟩, h1, h2, hle⟩
    exact ⟨⟨hℓ1, hℓn, hcov⟩, h1, h2, le_trans hle hlo⟩
  · rintro ⟨⟨hℓ1, hℓn, hcov⟩, h1, h2, hle⟩
    have hnot : ¬ lo < ℓ := fun hlt ↦ hnone ℓ hlt hle hcov
    exact ⟨⟨hℓ1, hℓn, hcov⟩, h1, h2, by omega⟩

/-- Congruence of `APBufInv` under memory preservation on `[apBuf, apBuf + 3 * slots)`. -/
theorem apBufInv_congr {T : List ℕ} {apBuf slots upTo : ℕ} {mem₁ mem₂ : ℕ → ℕ}
    (hpres : ∀ a, apBuf ≤ a → a < apBuf + 3 * slots → mem₁ a = mem₂ a)
    (hinv : APBufInv T apBuf slots upTo mem₂) :
    APBufInv T apBuf slots upTo mem₁ := by
  intro k hk
  have hslot : readAPSlot mem₁ apBuf k = readAPSlot mem₂ apBuf k :=
    readAPSlot_congr (hpres (apBuf + 3 * k) (by omega) (by omega))
      (hpres (apBuf + 3 * k + 1) (by omega) (by omega))
      (hpres (apBuf + 3 * k + 2) (by omega) (by omega))
  rw [hslot]; exact hinv k hk

/-- Slot count and singleton-start upper bounds implied by `APBufInv`. -/
theorem apBufInv_slot_bounds {T : List ℕ} {apBuf slots upTo : ℕ} {mem : ℕ → ℕ}
    (hinv : APBufInv T apBuf slots upTo mem) :
    ∀ k < slots, mem (apBuf + 3 * k + 2) ≤ upTo ∧
      (mem (apBuf + 3 * k + 2) = 1 → mem (apBuf + 3 * k) ≤ upTo) := by
  intro k hk
  obtain ⟨hset, hcan⟩ := hinv k hk
  set ap := readAPSlot mem apBuf k
  have hsub : ap.toFinset ⊆ Finset.Icc 1 upTo := by
    intro ℓ hℓ
    rw [hset, Finset.mem_filter, mem_coverLengths] at hℓ
    exact Finset.mem_Icc.mpr ⟨hℓ.1.1, hℓ.2.2.2⟩
  have hcard_le : ap.toFinset.card ≤ upTo := by
    calc ap.toFinset.card ≤ (Finset.Icc 1 upTo).card := Finset.card_le_card hsub
      _ = upTo := by simp
  have hcnt_eq : ap.count = ap.toFinset.card := (ArithProg.card_toFinset_eq_count hcan.2.2).symm
  refine ⟨by rw [← readAPSlot_count mem apBuf k]; exact hcnt_eq.trans_le hcard_le, fun hc1 ↦ ?_⟩
  have hmem : ap.start ∈ ap.toFinset := by
    rw [ArithProg.mem_toFinset]
    exact ⟨0, by rw [show ap.count = mem (apBuf + 3 * k + 2) from readAPSlot_count mem apBuf k]
                 omega, by simp⟩
  have hIcc := hsub hmem
  exact (Finset.mem_Icc.mp hIcc).2

/-- Any strictly increasing sequence of `M` positions in `[0, n)` with `pos[j₁]/m < pos[j₃]/m`
whenever `j₁ < j₂ < j₃` has length `M ≤ 2 * (n / m) + 2`. -/
theorem occCount_le_of_aperiodic_gap {n m M : ℕ} {pos : ℕ → ℕ}
    (hlt : ∀ u < M, pos u < n)
    (hsparse : ∀ j₁ j₂ j₃, j₁ < j₂ → j₂ < j₃ → j₃ < M → pos j₁ / m < pos j₃ / m) :
    M ≤ 2 * (n / m) + 2 := by
  have hstep : ∀ k, 2 * k < M → k ≤ pos (2 * k) / m := by
    intro k; induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hsparse (2 * k) (2 * k + 1) (2 * (k + 1)) (by omega) (by omega) (by omega)
      change k + 1 ≤ pos (2 * (k + 1)) / m; omega
  by_cases hM2 : M ≤ 2
  · omega
  · set k := (M - 1) / 2
    have h2k : 2 * k < M := by omega
    have hk_le := hstep k h2k
    have hpos_div : pos (2 * k) / m ≤ n / m := Nat.div_le_div_right (hlt (2 * k) h2k).le
    have hM_le : M ≤ 2 * k + 2 := by omega
    omega

/-- Basic bounds for the 2-pass radix sort base `B = 1 <<< (logn / 2 + 1)`. -/
theorem radixBase_bounds {n logn : ℕ} (hn : 1 ≤ n) (hlogn : logn = Nat.log 2 n) :
    let B := 1 <<< (logn / 2 + 1)
    B = 2 ^ (logn / 2 + 1) ∧ 0 < B ∧ n < B * B ∧ B * B ≤ 4 * n ∧ B ≤ 2 * n + 2 := by
  have hBeq : 1 <<< (logn / 2 + 1) = 2 ^ (logn / 2 + 1) := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hpos : 0 < 2 ^ (logn / 2 + 1) := Nat.two_pow_pos _
  have hgt : n < 2 ^ (logn / 2 + 1) * 2 ^ (logn / 2 + 1) := by
    rw [← Nat.pow_add]
    exact (Nat.lt_pow_succ_log_self (by decide) n).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hsq : 2 ^ (logn / 2 + 1) * 2 ^ (logn / 2 + 1) ≤ 4 * n := by
    rw [← Nat.pow_add, show logn / 2 + 1 + (logn / 2 + 1) = 2 + 2 * (logn / 2) by omega,
      Nat.pow_add]
    have h1 : 2 ^ (2 * (logn / 2)) ≤ 2 ^ logn := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ^ logn ≤ n := by rw [hlogn]; exact Nat.pow_log_le_self 2 (by omega)
    have : (2 : ℕ) ^ 2 = 4 := by decide
    nlinarith
  have hlin : 2 ^ (logn / 2 + 1) ≤ 2 * n + 2 := by
    have : 2 ^ (logn / 2 + 1) ≤ 2 ^ (logn / 2 + 1) * 2 ^ (logn / 2 + 1) :=
      Nat.le_mul_of_pos_right _ hpos
    have : 2 ^ (logn / 2 + 1) ≤ 2 * n := by
      by_contra h
      have hge : 2 * n + 1 ≤ 2 ^ (logn / 2 + 1) := by omega
      nlinarith
    omega
  exact ⟨hBeq, by rw [hBeq]; exact hpos, by rw [hBeq]; exact hgt,
    by rw [hBeq]; exact hsq, by rw [hBeq]; exact hlin⟩

/-- Exact canonical AP characterization for Case B1 (`IsPeriod T p`, covers in `(c .. n]`). -/
theorem caseB1_ap_eq {α : Type*} [DecidableEq α] {T : List α} {c p : ℕ}
    (hp : 0 < p) (h2p : 2 * p ≤ c) (hc : c < T.length)
    (hper : IsPeriod T p) (hmin : ∀ q, 0 < q → q < p → ¬ IsPeriod (T.take c) q) :
    let n := T.length
    let cnt := (n - (c + 1)) / p + 1
    let start := n - (cnt - 1) * p
    let stp := if 2 ≤ cnt then p else 0
    IsCanonicalAP ⟨start, stp, cnt⟩ ∧
    (ArithProg.mk start stp cnt).toFinset =
      (coverLengths T).filter (fun ℓ ↦ c < ℓ ∧ ℓ ≤ n) ∧
    c < start ∧ start + (cnt - 1) * stp ≤ n ∧ cnt ≤ n := by
  dsimp only
  set n := T.length
  set cnt := (n - (c + 1)) / p + 1
  set start := n - (cnt - 1) * p
  set stp := if 2 ≤ cnt then p else 0
  have hmul_le : (cnt - 1) * p ≤ n - (c + 1) := by
    dsimp only [cnt]; rw [Nat.add_sub_cancel]; exact Nat.div_mul_le_self _ _
  have hc' : c < n := hc
  have hstart_gt : c < start := by dsimp only [start]; omega
  have hstart_le : start ≤ n := by dsimp only [start]; omega
  have hcnt_pos : 1 ≤ cnt := Nat.succ_pos _
  have hcnt_le : cnt ≤ n := by
    have : (n - (c + 1)) / p ≤ n - (c + 1) := Nat.div_le_self _ _
    dsimp only [cnt]; omega
  have hcan : IsCanonicalAP ⟨start, stp, cnt⟩ := by
    refine ⟨fun h0 ↦ by dsimp only at h0; omega,
      fun h1 ↦ by dsimp only [stp] at h1 ⊢; simp [show ¬ 2 ≤ cnt by omega],
      fun h2 ↦ by dsimp only [stp] at h2 ⊢; simp [h2, hp]⟩
  have hlast_le : start + (cnt - 1) * stp ≤ n := by
    dsimp only [stp]; split_ifs <;> omega
  have hset : (ArithProg.mk start stp cnt).toFinset =
      (coverLengths T).filter (fun ℓ ↦ c < ℓ ∧ ℓ ≤ n) := by
    ext ℓ
    simp only [ArithProg.mem_toFinset, Finset.mem_filter, mem_coverLengths]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hℓ_gt : c < start + i * stp := by omega
      have hℓ_le : start + i * stp ≤ n := by
        dsimp only [stp]; split_ifs with h2
        · have : i * p ≤ (cnt - 1) * p := Nat.mul_le_mul_right p (by omega)
          omega
        · simp; omega
      have hcov : IsCover (T.take (start + i * stp)) T := by
        rw [caseB1_cover_iff hp h2p hc.le hper hmin hℓ_gt hℓ_le]
        dsimp only [stp]; split_ifs with h2
        · refine ⟨cnt - 1 - i, ?_⟩
          have : (cnt - 1) * p = i * p + (cnt - 1 - i) * p := by
            rw [← Nat.add_mul]; congr 1; omega
          have : p * (cnt - 1 - i) = (cnt - 1 - i) * p := Nat.mul_comm _ _
          omega
        · have hi0 : i = 0 := by omega
          have hc1 : cnt = 1 := by omega
          subst hi0; simp [start, hc1, n]
      exact ⟨⟨by omega, hℓ_le, hcov⟩, hℓ_gt, hℓ_le⟩
    · rintro ⟨⟨_, _, hcov⟩, hℓ_gt, hℓ_le⟩
      have hdvd : p ∣ n - ℓ := (caseB1_cover_iff hp h2p hc.le hper hmin hℓ_gt hℓ_le).mp hcov
      obtain ⟨k, hk⟩ := hdvd
      have hk_le : k ≤ (n - (c + 1)) / p := by
        apply (Nat.le_div_iff_mul_le hp).mpr
        rw [Nat.mul_comm] at hk; omega
      refine ⟨cnt - 1 - k, by omega, ?_⟩
      dsimp only [stp]; split_ifs with h2
      · have h1 : (cnt - 1) * p = (cnt - 1 - k) * p + k * p := by
          rw [← Nat.add_mul]; congr 1; omega
        rw [Nat.mul_comm] at hk; omega
      · have hc1 : cnt = 1 := by omega
        have hk0 : k = 0 := by omega
        subst hk0; simp [start, hc1] at hk ⊢; omega
  exact ⟨hcan, hset, hstart_gt, hlast_le, hcnt_le⟩

/-! ## 1. Shared Sparse-Z + Radix-Sort + DLL Sweep (`sparseZDllCoversProg`) -/

/-- Shared `O(M + n / m + n / c + √n + log n)` pipeline computing sparse Z-values for `m`-sparse
occurrences `posArr[0 .. M)`, radix-sorting them by Z-value, and merging covers in `(lo .. n]`
into `apBuf`. Argument: `((((base, n), (b, w)), ((c, fdTbl), (posArr, M))), ((m, (thr, lo)),
(apBuf, logn)))`. -/
def sparseZDllCoversProg
    (d : ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) ×
      ((ℕ × (ℕ × ℕ)) × (ℕ × ℕ)))) : Memory.Prog Unit :=
  let ((((base, n), (b, w)), ((c, fdTbl), (posArr, M))), ((m, (thr, lo)), (apBuf, logn))) := d
  do
    let Zval ← packedSparseZProg
      ((((base, n), (b, w)), ((c, fdTbl), (posArr, M))), (m, thr))
    let B := 1 <<< (logn / 2 + 1)
    let ord ← radixSortIdxProg ((Zval, M), B)
    dllCoversProg (((posArr, Zval), (ord, M)), ((n, lo), (apBuf, logn)))

/-- Full specification of `sparseZDllCoversProg`. -/
theorem sparseZDllCoversProg_spec
    {T : List ℕ} {w base n b c fdTbl posArr M m thr lo apBuf logn : ℕ} {s : Memory.State}
    (hn : n = T.length) (hn1 : 1 ≤ n) (hb : 0 < b) (hc : 1 ≤ c) (hcb : c * b < w)
    (hm : 0 < m) (hM1 : 1 ≤ M) (hlo : lo ≤ n) (hthr_le : thr ≤ lo + 1)
    (hlogn : logn = Nat.log 2 n)
    (hread : ∀ j (hj : j < T.length), readPacked base b w s.mem j = T[j]'hj)
    (hpack : base + packedWords n b w ≤ s.frontier)
    (hfd_front : fdTbl + 2 ^ (c * b) ≤ s.frontier)
    (hpos_front : posArr + M ≤ s.frontier)
    (hbuf_front : apBuf + 3 * (logn + 1) ≤ s.frontier)
    (hdisj_buf_pos : apBuf + 3 * (logn + 1) ≤ posArr ∨ posArr + M ≤ apBuf)
    (hfd : ∀ x < 2 ^ (c * b), s.mem (fdTbl + x) = firstNonzeroChunk b c x)
    (hpos0 : s.mem (posArr + 0) = 0)
    (hpos_lt : ∀ u < M, s.mem (posArr + u) < n)
    (hpos_mono : ∀ u v, u < v → v < M → s.mem (posArr + u) < s.mem (posArr + v))
    (hsparse : ∀ j₁ j₂ j₃, j₁ < j₂ → j₂ < j₃ → j₃ < M →
      s.mem (posArr + j₁) / m < s.mem (posArr + j₃) / m)
    (hpos_thr : ∀ u < M, thr ≤ lcp T (T.drop (s.mem (posArr + u))))
    (hcomplete : ∀ q < n, thr ≤ lcp T (T.drop q) → ∃ u < M, s.mem (posArr + u) = q)
    (hinv : APBufInv T apBuf (logn + 1) lo s.mem)
    (hfitF : Fits w (s.frontier + 5 * M + 2 * (n / m + 2) + 2 ^ (logn / 2 + 1) + 8))
    (hfitN : Fits w (n + 1)) :
    let d := ((((base, n), (b, w)), ((c, fdTbl), (posArr, M))), ((m, (thr, lo)), (apBuf, logn)))
    let s' := (Memory.spec 0).clientState s (sparseZDllCoversProg d)
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (sparseZDllCoversProg d)) ∧
    memoryCost (sparseZDllCoversProg d) s ≤
      58 * M + 2 * (n / m + 2) + 5 * (n / c) + 7 * 2 ^ (logn / 2 + 1) + 12 ∧
    s'.frontier = s.frontier + 5 * M + 2 * (n / m + 2) + 2 ^ (logn / 2 + 1) + 2 ∧
    (∀ a < s.frontier, (a < apBuf ∨ apBuf + 3 * (logn + 1) ≤ a) → s'.mem a = s.mem a) ∧
    APBufInv T apBuf (logn + 1) n s'.mem := by
  have ⟨hBeq, hBpos, hBgt, _, _⟩ := radixBase_bounds hn1 hlogn
  set B := 1 <<< (logn / 2 + 1)
  have hSZ := packedSparseZProg_spec (T := T) (w := w) (base := base) (n := n) (b := b) (c := c)
    (fdTbl := fdTbl) (posArr := posArr) (M := M) (m := m) (thr := thr) (s := s)
    hn hb hc hcb hm hM1 hread hpack hfd_front hpos_front hfd hpos0 hpos_lt hpos_mono hsparse
    hpos_thr hcomplete (hfitF.of_le (by omega)) hfitN
  set Zval := (Memory.spec 0).clientResult s
    (packedSparseZProg ((((base, n), (b, w)), ((c, fdTbl), (posArr, M))), (m, thr)))
  set s1 := (Memory.spec 0).clientState s
    (packedSparseZProg ((((base, n), (b, w)), ((c, fdTbl), (posArr, M))), (m, thr)))
  have hZeq : Zval = s.frontier := hSZ.2.2.1
  have hs1_fr : s1.frontier = s.frontier + M + 2 * (n / m + 2) := hSZ.2.2.2.1
  have hs1_pres : ∀ a < s.frontier, s1.mem a = s.mem a := hSZ.2.2.2.2.1
  have hZval_eq : ∀ u < M, s1.mem (Zval + u) = lcp T (T.drop (s.mem (posArr + u))) :=
    hSZ.2.2.2.2.2
  have hZ_lt_B2 : ∀ u < M, s1.mem (Zval + u) < B * B := fun u hu ↦ by
    rw [hZval_eq u hu]
    have hle : lcp T (T.drop (s.mem (posArr + u))) ≤ T.length := List.lcpLen_le_length_left _ _
    omega
  have hRS := radixSortIdxProg_spec (w := w) (Zval := Zval) (M := M) (B := B) (s := s1)
    hBpos (by omega) hZ_lt_B2 (hfitF.of_le (by rw [hs1_fr, hBeq]; omega))
  set ord := (Memory.spec 0).clientResult s1 (radixSortIdxProg ((Zval, M), B))
  set s2 := (Memory.spec 0).clientState s1 (radixSortIdxProg ((Zval, M), B))
  have hord_eq : ord = s1.frontier + B + M := by
    have := hRS.2.2.1; rwa [clientResult_width] at this
  have hs2_fr : s2.frontier = s1.frontier + B + 2 * M := by
    have := hRS.2.2.2.1; rwa [clientState_width] at this
  have hs2_pres : ∀ a < s1.frontier, s2.mem a = s1.mem a := by
    have := hRS.2.2.2.2.1; rwa [clientState_width] at this
  have hord_perm : (List.ofFn fun j : Fin M ↦ s2.mem (ord + j.val)).Perm (List.range M) := by
    have := hRS.2.2.2.2.2.1; rwa [clientState_width, clientResult_width] at this
  have hord_sorted : ∀ i j, i ≤ j → j < M →
      s2.mem (Zval + s2.mem (ord + i)) ≤ s2.mem (Zval + s2.mem (ord + j)) := by
    intro i j hij hj
    have hord_lt : ∀ u < M, s2.mem (ord + u) < M := fun u hu ↦ by
      have hmem : s2.mem (ord + u) ∈ List.ofFn (fun k : Fin M ↦ s2.mem (ord + k.val)) := by
        rw [List.mem_ofFn]; exact ⟨⟨u, hu⟩, rfl⟩
      exact List.mem_range.mp (hord_perm.mem_iff.mp hmem)
    rw [hs2_pres (Zval + s2.mem (ord + i)) (by have := hord_lt i (by omega); omega),
      hs2_pres (Zval + s2.mem (ord + j)) (by have := hord_lt j hj; omega)]
    have := hRS.2.2.2.2.2.2 i j hij hj
    rwa [clientState_width, clientResult_width] at this
  have hs2_pres0 : ∀ a < s.frontier, s2.mem a = s.mem a := fun a ha ↦
    (hs2_pres a (by omega)).trans (hs1_pres a ha)
  have hDLL := dllCoversProg_spec (T := T) (w := w) (pos := posArr) (Zval := Zval) (ord := ord)
    (M := M) (n := n) (lo := lo) (apBuf := apBuf) (logn := logn) (s := s2)
    hn hM1 hlo hlogn (by omega) (by omega) (by omega) (by omega)
    hdisj_buf_pos (Or.inl (by omega)) (Or.inl (by omega))
    (by rw [hs2_pres0 posArr (by omega)]; simpa using hpos0)
    (fun i hi ↦ by rw [hs2_pres0 (posArr + i) (by omega)]; exact hpos_lt i hi)
    (fun i j hij hj ↦ by
      rw [hs2_pres0 (posArr + i) (by omega), hs2_pres0 (posArr + j) (by omega)]
      exact hpos_mono i j hij hj)
    (fun k hk ↦ by
      rw [hs2_pres (Zval + k) (by omega), hs2_pres0 (posArr + k) (by omega)]
      exact hZval_eq k hk)
    (fun p hp ℓ hℓ1 hℓ2 hℓlcp ↦ by
      obtain ⟨k, hk, hkeq⟩ := hcomplete p hp (by omega)
      exact ⟨k, hk, (hs2_pres0 (posArr + k) (by omega)).trans hkeq⟩)
    hord_perm hord_sorted
    (apBufInv_congr (fun a ha1 ha2 ↦ hs2_pres0 a (by omega)) hinv)
    (hfitF.of_le (by rw [hs2_fr, hs1_fr, hBeq]; omega)) hfitN
  have hst_eq : (Memory.spec 0).clientState s (sparseZDllCoversProg
      ((((base, n), (b, w)), ((c, fdTbl), (posArr, M))), ((m, (thr, lo)), (apBuf, logn)))) =
      (Memory.spec 0).clientState s2
        (dllCoversProg (((posArr, Zval), (ord, M)), ((n, lo), (apBuf, logn)))) := by
    unfold sparseZDllCoversProg; dsimp only
    rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold sparseZDllCoversProg; dsimp only
    exact validHistory_bind_step hSZ.1 (validHistory_bind_step hRS.1 hDLL.1)
  · unfold sparseZDllCoversProg; dsimp only
    rw [memoryCost_bind', memoryCost_bind']
    change memoryCost (packedSparseZProg ((((base, n), (b, w)), ((c, fdTbl), (posArr, M))),
        (m, thr))) s +
      (memoryCost (radixSortIdxProg ((Zval, M), B)) s1 +
        memoryCost (dllCoversProg (((posArr, Zval), (ord, M)), ((n, lo), (apBuf, logn)))) s2) ≤ _
    have c1 := hSZ.2.1
    have c2 : memoryCost (radixSortIdxProg ((Zval, M), B)) s1 ≤ 7 * B + 23 * M + 3 := hRS.2.1
    have c3 : memoryCost (dllCoversProg (((posArr, Zval), (ord, M)), ((n, lo), (apBuf, logn))))
        s2 ≤ 20 * M + 5 := hDLL.2.1
    rw [hBeq] at c2; omega
  · rw [hst_eq, hDLL.2.2.1, hs2_fr, hs1_fr, hBeq]; omega
  · intro a ha hdisj
    rw [hst_eq]
    exact (hDLL.2.2.2.1 a (by omega) hdisj).trans (hs2_pres0 a ha)
  · rw [hst_eq]; exact hDLL.2.2.2.2

/-- Uniform `Realizes .exact` certificate for `sparseZDllCoversProg`. -/
theorem realizes_sparseZDllCoversProg :
    Realizes .exact sparseZDllCoversProg
      (WordEncoding.encode (α := ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) ×
        ((ℕ × (ℕ × ℕ)) × (ℕ × ℕ)))))
      (WordEncoding.encode (α := Unit))
      (fun w d s ↦
        let ((((base, n), (b, ww)), ((c, fdTbl), (posArr, M))),
            ((m, (thr, lo)), (apBuf, logn))) := d
        let T := packedText base n b w s.mem
        w = ww ∧ 2 ≤ w ∧ 1 ≤ n ∧ 1 ≤ b ∧ 1 ≤ c ∧ c * b < w ∧ 1 ≤ m ∧ 1 ≤ M ∧
        lo ≤ n ∧ thr ≤ lo + 1 ∧ thr ≤ n ∧ logn = Nat.log 2 n ∧
        base + packedWords n b w ≤ s.frontier ∧
        fdTbl + 2 ^ (c * b) ≤ s.frontier ∧
        posArr + M ≤ s.frontier ∧
        apBuf + 3 * (logn + 1) ≤ s.frontier ∧
        (apBuf + 3 * (logn + 1) ≤ posArr ∨ posArr + M ≤ apBuf) ∧
        (∀ x < 2 ^ (c * b), s.mem (fdTbl + x) = firstNonzeroChunk b c x) ∧
        s.mem (posArr + 0) = 0 ∧
        (∀ u < M, s.mem (posArr + u) < n) ∧
        (∀ u v, u < v → v < M → s.mem (posArr + u) < s.mem (posArr + v)) ∧
        (∀ j₁ j₂ j₃, j₁ < j₂ → j₂ < j₃ → j₃ < M →
          s.mem (posArr + j₁) / m < s.mem (posArr + j₃) / m) ∧
        (∀ u < M, thr ≤ lcp T (T.drop (s.mem (posArr + u)))) ∧
        (∀ q < n, thr ≤ lcp T (T.drop q) → ∃ u < M, s.mem (posArr + u) = q) ∧
        APBufInv T apBuf (logn + 1) lo s.mem ∧
        Fits w (s.frontier + 5 * M + 2 * (n / m + 2) + 2 ^ (logn / 2 + 1) + 8) ∧
        Fits w (2 * n + c + 2) ∧ Fits w (logn + 2))
      (fun d _ ↦
        let ((((_, n), _), ((c, _), (_, M))), ((m, _), (_, logn))) := d
        11 * M + 2 * (n / m + 2) + n / c + 4 * 2 ^ (logn / 2 + 1) + logn) := by
  unfold sparseZDllCoversProg
  realize [realizes_packedSparseZProg, realizes_radixSortIdxProg, realizes_dllCoversProg]
  all_goals
    rcases d with ⟨⟨⟨⟨base, n⟩, ⟨b, ww⟩⟩, ⟨⟨c, fdTbl⟩, ⟨posArr, M⟩⟩⟩,
      ⟨⟨m, ⟨thr, lo⟩⟩, ⟨apBuf, logn⟩⟩⟩
    rcases h with ⟨rfl, hw2, hn1, hb1, hc1, hcb, hm1, hM1, hlo, hthr_lo, hthr_n, hlogn,
      hpack, hfd_f, hpos_f, hbuf_f, hdisj, hfd, hpos0, hpos_lt, hpos_mono, hsparse,
      hpos_thr, hcomplete, hinv, hfitF, hfit2N, hfitLog⟩
    dsimp only at *
  all_goals
    have hpow_pos : 0 < 2 ^ (logn / 2) := Nat.two_pow_pos _
    try first
      | exact hfit2N | exact hfitLog | exact hfd | exact hpos0 | exact hpos_lt
      | exact hpos_mono | exact hsparse | exact hdisj
      | (apply hfitF.of_le; omega)
      | (apply hfit2N.of_le; omega)
      | (apply hfitLog.of_le; omega)
      | omega
  all_goals
    have ⟨hBeq, hBpos, hBgt, _, _⟩ := radixBase_bounds hn1 hlogn
    try first
      | (rw [hBeq]; apply hfitF.of_le; omega)
      | (rw [hBeq]; omega)
  all_goals
    set T := packedText base n b w s.mem
    have hread : ∀ j (hj : j < T.length), readPacked base b w s.mem j = T[j]'hj := fun j hj ↦
      (getElem_packedText hj).symm
    have harr : ∀ q < n, arrLcp (readPacked base b w s.mem) n q = lcp T (T.drop q) := fun q hq ↦ by
      have hlen : n = T.length := (length_packedText base n b w s.mem).symm
      rw [hlen]; exact arrLcp_eq_lcp_drop (by omega) hread
    try first
      | exact fun u hu ↦ by rw [harr _ (hpos_lt u hu)]; exact hpos_thr u hu
      | exact fun q hq hqthr ↦ hcomplete q hq (by rw [← harr q hq]; exact hqthr)
  all_goals
    obtain ⟨_, _, hZeq, hs1_fr, hs1_pres, hZval_eq⟩ := packedSparseZProg_spec
      (T := T) (w := w) (base := base) (n := n) (b := b)
      (c := c) (fdTbl := fdTbl) (posArr := posArr) (M := M) (m := m) (thr := thr) (s := s)
      (length_packedText ..).symm hb1 hc1 hcb hm1 hM1 hread hpack hfd_f hpos_f hfd hpos0
      hpos_lt hpos_mono hsparse hpos_thr hcomplete (hfitF.of_le (by omega))
      (hfit2N.of_le (by omega))
    set Zval := (Memory.spec 0).clientResult s
      (packedSparseZProg ((((base, n), (b, w)), ((c, fdTbl), (posArr, M))), (m, thr)))
    set s1 := (Memory.spec 0).clientState s
      (packedSparseZProg ((((base, n), (b, w)), ((c, fdTbl), (posArr, M))), (m, thr)))
    have hZ_lt_B2 : ∀ u < M, s1.mem (Zval + u) < (1 <<< (logn / 2 + 1)) *
        (1 <<< (logn / 2 + 1)) := fun u hu ↦ by
      rw [hZval_eq u hu]
      have hle : lcp T (T.drop (s.mem (posArr + u))) ≤ n := by
        simpa [T, length_packedText] using
          List.lcpLen_le_length_left T (T.drop (s.mem (posArr + u)))
      exact lt_of_le_of_lt hle hBgt
    try first
      | exact hZ_lt_B2
      | (apply hfitF.of_le; rw [hs1_fr, hBeq]; omega)
      | omega
  all_goals
    obtain ⟨_, _, hord_eq', hs2_fr', hs2_pres', hord_perm', hord_sort'⟩ := radixSortIdxProg_spec
      (w := w) (Zval := Zval) (M := M) (B := 1 <<< (logn / 2 + 1)) (s := s1) hBpos
      (by omega) hZ_lt_B2 (hfitF.of_le (by rw [hs1_fr, hBeq]; omega))
    set ord := (Memory.spec 0).clientResult s1
      (radixSortIdxProg ((Zval, M), 1 <<< (logn / 2 + 1)))
    set s2 := (Memory.spec 0).clientState s1
      (radixSortIdxProg ((Zval, M), 1 <<< (logn / 2 + 1)))
    have hord_eq : ord = s1.frontier + (1 <<< (logn / 2 + 1)) + M := by
      rwa [clientResult_width] at hord_eq'
    have hs2_fr : s2.frontier = s1.frontier + (1 <<< (logn / 2 + 1)) + 2 * M := by
      rwa [clientState_width] at hs2_fr'
    have hs2_pres : ∀ a < s1.frontier, s2.mem a = s1.mem a := by
      rwa [clientState_width] at hs2_pres'
    have hs2_pres0 : ∀ a < s.frontier, s2.mem a = s.mem a := fun a ha ↦
      (hs2_pres a (by omega)).trans (hs1_pres a ha)
    have hord_perm : (List.ofFn fun j : Fin M ↦ s2.mem (ord + j.val)).Perm (List.range M) := by
      rwa [clientState_width, clientResult_width] at hord_perm'
    first
      | exact hord_perm
      | (apply hfitF.of_le; rw [hs2_fr, hs1_fr, hBeq]; omega)
      | omega
      | exact fun i hi ↦ by rw [hs2_pres0 _ (by omega)]; exact hpos_lt i hi
      | exact fun i j hij hj ↦ by
          rw [hs2_pres0 _ (by omega), hs2_pres0 _ (by omega)]; exact hpos_mono i j hij hj
      | exact fun k hk ↦ by
          rw [hs2_pres (Zval + k) (by omega), hZval_eq k hk]
          have := List.lcpLen_le_length_left T (T.drop (s.mem (posArr + k)))
          rw [length_packedText] at this; exact this
      | exact fun i j hij hj ↦ by
          have hord_lt : ∀ u < M, s2.mem (ord + u) < M := fun u hu ↦ by
            have hmem : s2.mem (ord + u) ∈ List.ofFn (fun k : Fin M ↦ s2.mem (ord + k.val)) :=
              by rw [List.mem_ofFn]; exact ⟨⟨u, hu⟩, rfl⟩
            exact List.mem_range.mp (hord_perm.mem_iff.mp hmem)
          rw [hs2_pres (Zval + s2.mem (ord + i)) (by have := hord_lt i (by omega); omega),
            hs2_pres (Zval + s2.mem (ord + j)) (by have := hord_lt j hj; omega)]
          have := hord_sort' i j hij hj
          rwa [clientState_width, clientResult_width] at this
      | exact fun k hk ↦ by
          rw [hs2_pres0 (apBuf + 3 * k + 2) (by omega), hs2_pres0 (apBuf + 3 * k) (by omega)]
          exact apBufInv_slot_bounds hinv k hk

/-! ## 2. Case A: Aperiodic Prefix `T[0 .. c)` (`longCoversCaseAProg`) -/

/-- Case A subprogram (`T.take c` is aperiodic): finds all occurrences of `T.take c` via
`buildOccTablesProg` + `findAperiodicOccsProg`, then runs `sparseZDllCoversProg` to update
`apBuf` from `lo = c` to `n`. -/
def longCoversCaseAProg
    (d : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) : Memory.Prog Unit :=
  let (((base, n), (b, w)), ((c, fdTbl), (apBuf, logn))) := d
  do
    let patVal ← readBlockProg (((base, 0), (b, w)), c * b)
    let occTbls ← buildOccTablesProg ((b, c), patVal)
    let occRes ← findAperiodicOccsProg (((base, n), (b, w)), ((c, patVal), occTbls))
    sparseZDllCoversProg
      ((((base, n), (b, w)), ((c, fdTbl), occRes)), ((c, (c, c)), (apBuf, logn)))

/-- Full specification of `longCoversCaseAProg`. -/
theorem longCoversCaseAProg_spec
    {T : List ℕ} {w base n b c fdTbl apBuf logn : ℕ} {s : Memory.State}
    (hn : n = T.length) (hb : 0 < b) (hc4 : 4 ≤ c) (h3c : 3 * c ≤ n) (h2cb : 2 * c * b < w)
    (hlogn : logn = Nat.log 2 n) (hA : IsAperiodic (T.take c))
    (hT_lt : ∀ a ∈ T, a < 2 ^ b)
    (hread : ∀ j (hj : j < T.length), readPacked base b w s.mem j = T[j]'hj)
    (hpack : base + packedWords n b w ≤ s.frontier)
    (hfd_front : fdTbl + 2 ^ (c * b) ≤ s.frontier)
    (hbuf_front : apBuf + 3 * (logn + 1) ≤ s.frontier)
    (hfd : ∀ x < 2 ^ (c * b), s.mem (fdTbl + x) = firstNonzeroChunk b c x)
    (hinv : APBufInv T apBuf (logn + 1) c s.mem)
    (hfitF : Fits w (s.frontier + 2 * 2 ^ (2 * c * b) + 16 * (n / c) + c +
      2 ^ (logn / 2 + 1) + 32))
    (hfitN : Fits w (n + 2)) :
    let d := (((base, n), (b, w)), ((c, fdTbl), (apBuf, logn)))
    let s' := (Memory.spec 0).clientState s (longCoversCaseAProg d)
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (longCoversCaseAProg d)) ∧
    memoryCost (longCoversCaseAProg d) s ≤
      4 * 2 ^ (2 * c * b) + 131 * (n / c) + 4 * c + 7 * 2 ^ (logn / 2 + 1) + 148 ∧
    s'.frontier ≤ s.frontier + 2 * 2 ^ (2 * c * b) + 14 * (n / c) + c +
      2 ^ (logn / 2 + 1) + 28 ∧
    (∀ a < s.frontier, (a < apBuf ∨ apBuf + 3 * (logn + 1) ≤ a) → s'.mem a = s.mem a) ∧
    APBufInv T apBuf (logn + 1) n s'.mem := by
  have hcb : c * b < w := lt_of_le_of_lt (Nat.mul_le_mul_right b (by omega)) h2cb
  have hw : 0 < w := by omega
  have hpow_pos : 0 < 2 ^ (logn / 2) := Nat.two_pow_pos _
  have hpat_hv : (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (readBlockProg (((base, 0), (b, w)), c * b))) :=
    validHistory_readBlockProg (N := n) (by omega) (by omega) hpack
  have hpat_eq : (Memory.spec 0).clientResult s (readBlockProg (((base, 0), (b, w)), c * b)) =
      packFactor b (T.take c) := by
    rw [clientResult_readBlockProg,
      readBitSlice_eq_packFactor hb hw hcb.le (show 0 + c ≤ T.length by omega) hT_lt hread,
      Nat.zero_add, subword_zero]
  set patVal := (Memory.spec 0).clientResult s (readBlockProg (((base, 0), (b, w)), c * b))
  obtain ⟨hBT_hv, hBT_cost, hocc_eq, hs1_fr, hs1_pres, hBT_o1, hBT_o2⟩ := buildOccTablesProg_spec
    (w := w) (b := b) (m := c) (patVal := patVal) (s := s)
    (hfitF.of_le (by omega)) (hfitN.of_le (by omega))
  set s1 := (Memory.spec 0).clientState s (buildOccTablesProg ((b, c), patVal))
  have hs1_read : ∀ j (hj : j < T.length), readPacked base b w s1.mem j = T[j]'hj := fun j hj ↦
    (readPacked_congr (base := base) (N := n) (k := b) (w := w) hw
      (fun a ha ↦ hs1_pres a (by omega)) (by omega)).trans (hread j hj)
  have hdiv_le : (n - 2 * c) / c ≤ n / c := Nat.div_le_div_right (Nat.sub_le _ _)
  set occ1 := s.frontier
  set occ2 := s.frontier + 2 ^ (2 * c * b)
  obtain ⟨hFO_hv, hFO_cost, hpos_eq, hfr2, hs2_pres, hM2, hocc_lt_raw, hocc_mono, hocc_iff⟩ :=
    findAperiodicOccsProg_spec (T := T) (P := T.take c) (w := w) (base := base) (n := n)
      (b := b) (m := c) (patVal := patVal) (occ1 := occ1) (occ2 := occ2) (s := s1)
      hn (by simp; omega) (by omega) (by omega) hA hb h2cb hT_lt
      (fun a ha ↦ hT_lt a (List.mem_of_mem_take ha)) hpat_eq hs1_read (by omega)
      (by rw [hs1_fr]; omega) (by rw [hs1_fr]; omega)
      (by simpa [hocc_eq, occ1] using hBT_o1) (by simpa [hocc_eq, occ2] using hBT_o2)
      (hfitF.of_le (by rw [hs1_fr]; omega)) hfitN
  set occRes := (Memory.spec 0).clientResult s1
    (findAperiodicOccsProg (((base, n), (b, w)), ((c, patVal), (occ1, occ2))))
  set s2 := (Memory.spec 0).clientState s1
    (findAperiodicOccsProg (((base, n), (b, w)), ((c, patVal), (occ1, occ2))))
  have htail_le : n - c + 1 - ((n - 2 * c) / c + 1) * c ≤ c := by
    have hdm : (n - 2 * c) / c * c + (n - 2 * c) % c = n - 2 * c := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod (n - 2 * c) c
    have hml := Nat.mod_lt (n - 2 * c) (show 0 < c by omega)
    rw [Nat.add_one_mul]; omega
  have hs2_fr : s2.frontier ≤ s1.frontier + 2 * (n / c) + c + 3 := by
    change s2.frontier = _ at hfr2; omega
  have hs2_pres0 : ∀ a < s.frontier, s2.mem a = s.mem a := fun a ha ↦
    (hs2_pres a (by omega)).trans (hs1_pres a ha)
  have hs2_read : ∀ j (hj : j < T.length), readPacked base b w s2.mem j = T[j]'hj := fun j hj ↦
    (readPacked_congr (base := base) (N := n) (k := b) (w := w) hw
      (fun a ha ↦ hs2_pres0 a (by omega)) (by omega)).trans (hread j hj)
  have hocc_lt : ∀ u < occRes.2, s2.mem (occRes.1 + u) < n := fun u hu ↦ by
    have h1 : s2.mem (occRes.1 + u) + c ≤ n := hocc_lt_raw u hu; omega
  have hocc0_ex : ∃ u < occRes.2, s2.mem (occRes.1 + u) = 0 :=
    (hocc_iff 0).mp (occursAt_take_zero T c)
  have hM1 : 1 ≤ occRes.2 := by obtain ⟨u, hu, _⟩ := hocc0_ex; omega
  have hpos0 : s2.mem (occRes.1 + 0) = 0 := by
    obtain ⟨u, hu, hu0⟩ := hocc0_ex
    by_cases h0 : u = 0
    · subst h0; exact hu0
    · have := hocc_mono 0 u (by omega) hu; omega
  have hsparse : ∀ j₁ j₂ j₃, j₁ < j₂ → j₂ < j₃ → j₃ < occRes.2 →
      s2.mem (occRes.1 + j₁) / c < s2.mem (occRes.1 + j₃) / c := fun j₁ j₂ j₃ h12 h23 h3 ↦ by
    have ho1 := (hocc_iff _).mpr ⟨j₁, by omega, rfl⟩
    have ho2 := (hocc_iff _).mpr ⟨j₂, by omega, rfl⟩
    have ho3 := (hocc_iff _).mpr ⟨j₃, h3, rfl⟩
    have hgap := aperiodic_occ_gap_two hA (hocc_mono j₁ j₂ h12 (by omega))
      (hocc_mono j₂ j₃ h23 h3) ho1 ho2 ho3
    simp only [List.length_take, Nat.min_eq_left (show c ≤ T.length by omega)] at hgap
    have hdiv : s2.mem (occRes.1 + j₁) / c + 1 = (s2.mem (occRes.1 + j₁) + c) / c :=
      (Nat.add_div_right _ (by omega)).symm
    have := Nat.div_le_div_right (c := c) hgap; omega
  have hM_le : occRes.2 ≤ 2 * (n / c) + 2 := occCount_le_of_aperiodic_gap hocc_lt hsparse
  obtain ⟨hZDLL_hv, hZDLL_cost, hZDLL_fr, hZDLL_pres, hZDLL_inv⟩ := sparseZDllCoversProg_spec
    (T := T) (w := w) (base := base) (n := n) (b := b)
    (c := c) (fdTbl := fdTbl) (posArr := occRes.1) (M := occRes.2) (m := c) (thr := c) (lo := c)
    (apBuf := apBuf) (logn := logn) (s := s2)
    hn (by omega) hb (by omega) hcb (by omega) hM1 (by omega) (by omega) hlogn hs2_read
    (by omega) (by omega) (by change s2.frontier = _ at hfr2; change occRes.2 ≤ _ at hM2; omega)
    (by omega) (Or.inl (by omega))
    (fun x hx ↦ by rw [hs2_pres0 _ (by omega)]; exact hfd x hx)
    hpos0 hocc_lt hocc_mono hsparse
    (fun u hu ↦ (occursAt_take_iff_le_lcp (by omega)).mp ((hocc_iff _).mpr ⟨u, hu, rfl⟩))
    (fun q hq hqlcp ↦ (hocc_iff q).mp ((occursAt_take_iff_le_lcp (by omega)).mpr hqlcp))
    (apBufInv_congr (fun a ha1 ha2 ↦ hs2_pres0 a (by omega)) hinv)
    (hfitF.of_le (by omega)) (hfitN.of_le (by omega))
  have hpat_def : (Memory.spec 0).clientResult s (readBlockProg (((base, 0), (b, w)), c * b)) =
      patVal := rfl
  have hs1_def : (Memory.spec 0).clientState s (buildOccTablesProg ((b, c), patVal)) = s1 := rfl
  have hs2_def : (Memory.spec 0).clientState s1
      (findAperiodicOccsProg (((base, n), (b, w)), ((c, patVal), (occ1, occ2)))) = s2 := rfl
  have hoccRes_eta : (Memory.spec 0).clientResult s1
      (findAperiodicOccsProg (((base, n), (b, w)), ((c, patVal), (occ1, occ2)))) =
      (occRes.1, occRes.2) := Prod.mk.eta.symm
  have hst_all : (Memory.spec 0).clientState s
      (longCoversCaseAProg (((base, n), (b, w)), ((c, fdTbl), (apBuf, logn)))) =
      (Memory.spec 0).clientState s2 (sparseZDllCoversProg
        ((((base, n), (b, w)), ((c, fdTbl), (occRes.1, occRes.2))),
          ((c, (c, c)), (apBuf, logn)))) := by
    unfold longCoversCaseAProg; dsimp only
    rw [StateTransitionSpec.clientState_bind, clientState_readBlockProg, hpat_def,
      StateTransitionSpec.clientState_bind, hs1_def, hocc_eq,
      StateTransitionSpec.clientState_bind, hs2_def, hoccRes_eta]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold longCoversCaseAProg; dsimp only
    refine validHistory_bind_step hpat_hv ?_
    rw [clientState_readBlockProg, hpat_def]
    refine validHistory_bind_step hBT_hv ?_
    rw [hs1_def, hocc_eq]
    refine validHistory_bind_step hFO_hv ?_
    rw [hs2_def, hoccRes_eta]
    exact hZDLL_hv
  · unfold longCoversCaseAProg; dsimp only
    rw [memoryCost_bind', memoryCost_readBlockProg, clientState_readBlockProg, hpat_def,
      memoryCost_bind', hs1_def, hocc_eq, memoryCost_bind', hs2_def, hoccRes_eta]
    omega
  · rw [hst_all, hZDLL_fr]; omega
  · intro a ha hdisj
    rw [hst_all]
    exact (hZDLL_pres a (by omega) hdisj).trans (hs2_pres0 a ha)
  · rw [hst_all]; exact hZDLL_inv

private theorem caseA_stage2_facts {w base n b c logn : ℕ} {s : Memory.State}
    (hw2 : 2 ≤ w) (hb1 : 1 ≤ b) (hc4 : 4 ≤ c) (h3c : 3 * c ≤ n) (h2cb : 2 * c * b < w)
    (hA : IsAperiodic ((packedText base n b w s.mem).take c))
    (hpack : base + packedWords n b w ≤ s.frontier)
    (hfitF : Fits w (s.frontier + 2 * 2 ^ (2 * c * b) + 16 * (n / c) + c +
      2 ^ (logn / 2 + 1) + 32))
    (hfit2N : Fits w (2 * n + c + 2)) :
    let T := packedText base n b w s.mem
    let patVal := (Memory.spec 0).clientResult s (readBlockProg (((base, 0), (b, w)), c * b))
    let s1 := (Memory.spec 0).clientState s (buildOccTablesProg ((b, c), patVal))
    let occ1 := s.frontier
    let occ2 := s.frontier + 2 ^ (2 * c * b)
    let occRes := (Memory.spec 0).clientResult s1
      (findAperiodicOccsProg (((base, n), (b, w)), ((c, patVal), (occ1, occ2))))
    let s2 := (Memory.spec 0).clientState s1
      (findAperiodicOccsProg (((base, n), (b, w)), ((c, patVal), (occ1, occ2))))
    (Memory.spec 0).clientResult s (buildOccTablesProg ((b, c), patVal)) = (occ1, occ2) ∧
    s1.frontier = s.frontier + 2 * 2 ^ (2 * c * b) ∧
    (∀ x < 2 ^ (2 * c * b), s1.mem (occ1 + x) ≤ c ∧ s1.mem (occ2 + x) ≤ c) ∧
    s.frontier ≤ occRes.1 ∧
    occRes.1 + occRes.2 ≤ s2.frontier ∧
    s.frontier ≤ s2.frontier ∧
    s2.frontier ≤ s.frontier + 2 * 2 ^ (2 * c * b) + 2 * (n / c) + c + 3 ∧
    (∀ a < s.frontier, s2.mem a = s.mem a) ∧
    packedText base n b w s2.mem = T ∧
    1 ≤ occRes.2 ∧ occRes.2 ≤ 2 * (n / c) + 2 ∧
    s2.mem (occRes.1 + 0) = 0 ∧
    (∀ u < occRes.2, s2.mem (occRes.1 + u) < n) ∧
    (∀ u v, u < v → v < occRes.2 → s2.mem (occRes.1 + u) < s2.mem (occRes.1 + v)) ∧
    (∀ j₁ j₂ j₃, j₁ < j₂ → j₂ < j₃ → j₃ < occRes.2 →
      s2.mem (occRes.1 + j₁) / c < s2.mem (occRes.1 + j₃) / c) ∧
    (∀ p, OccursAt (T.take c) T p ↔ ∃ i < occRes.2, s2.mem (occRes.1 + i) = p) := by
  dsimp only
  have hcb : c * b < w := lt_of_le_of_lt (Nat.mul_le_mul_right b (by omega)) h2cb
  have hw : 0 < w := by omega
  have hpow_pos : 0 < 2 ^ (logn / 2) := Nat.two_pow_pos _
  have hdiv_le : (n - 2 * c) / c ≤ n / c := Nat.div_le_div_right (Nat.sub_le _ _)
  set T := packedText base n b w s.mem
  have hTlen : T.length = n := length_packedText base n b w s.mem
  have hread : ∀ j (hj : j < T.length), readPacked base b w s.mem j = T[j]'hj := fun j hj ↦
    (getElem_packedText hj).symm
  set patVal := (Memory.spec 0).clientResult s (readBlockProg (((base, 0), (b, w)), c * b))
  have hpat_eq : patVal = packFactor b (T.take c) := by
    dsimp only [patVal]
    rw [clientResult_readBlockProg,
      readBitSlice_eq_packFactor hb1 hw hcb.le (show 0 + c ≤ T.length by omega)
        packedText_lt hread, Nat.zero_add, subword_zero]
  obtain ⟨_, _, hocc_eq, hs1_fr, hs1_pres, hBT_o1, hBT_o2⟩ := buildOccTablesProg_spec
    (w := w) (b := b) (m := c) (patVal := patVal) (s := s)
    (hfitF.of_le (by omega)) (hfit2N.of_le (by omega))
  set s1 := (Memory.spec 0).clientState s (buildOccTablesProg ((b, c), patVal))
  have hs1_read : ∀ j (hj : j < T.length), readPacked base b w s1.mem j = T[j]'hj :=
    fun j hj ↦ (readPacked_congr (base := base) (N := n) (k := b) (w := w) hw
      (fun a ha ↦ hs1_pres a (by omega)) (by omega)).trans (hread j hj)
  set occ1 := s.frontier
  set occ2 := s.frontier + 2 ^ (2 * c * b)
  obtain ⟨_, _, hpos_eq, hfr2, hs2_pres, hM2, hocc_lt_raw, hocc_mono, hocc_iff⟩ :=
    findAperiodicOccsProg_spec (T := T) (P := T.take c) (w := w) (base := base)
      (n := n) (b := b) (m := c) (patVal := patVal) (occ1 := occ1) (occ2 := occ2)
      (s := s1) hTlen.symm (by rw [List.length_take, hTlen]; omega) (by omega) (by omega)
      hA hb1 h2cb packedText_lt (fun a ha ↦ packedText_lt a (List.mem_of_mem_take ha)) hpat_eq
      hs1_read (by omega) (by rw [hs1_fr]; omega) (by rw [hs1_fr]; omega)
      (by simpa [hocc_eq, occ1] using hBT_o1) (by simpa [hocc_eq, occ2] using hBT_o2)
      (hfitF.of_le (by rw [hs1_fr]; omega)) (hfit2N.of_le (by omega))
  set occRes := (Memory.spec 0).clientResult s1
    (findAperiodicOccsProg (((base, n), (b, w)), ((c, patVal), (occ1, occ2))))
  set s2 := (Memory.spec 0).clientState s1
    (findAperiodicOccsProg (((base, n), (b, w)), ((c, patVal), (occ1, occ2))))
  have htail_le : n - c + 1 - ((n - 2 * c) / c + 1) * c ≤ c := by
    have hdm : (n - 2 * c) / c * c + (n - 2 * c) % c = n - 2 * c := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod (n - 2 * c) c
    have hml := Nat.mod_lt (n - 2 * c) (show 0 < c by omega)
    rw [Nat.add_one_mul]; omega
  have hs2_pres0 : ∀ a < s.frontier, s2.mem a = s.mem a := fun a ha ↦
    (hs2_pres a (by omega)).trans (hs1_pres a ha)
  have hocc_lt : ∀ u < occRes.2, s2.mem (occRes.1 + u) < n := fun u hu ↦ by
    have h1 : s2.mem (occRes.1 + u) + c ≤ n := hocc_lt_raw u hu; omega
  have hocc0_ex : ∃ u < occRes.2, s2.mem (occRes.1 + u) = 0 :=
    (hocc_iff 0).mp (occursAt_take_zero T c)
  have hM1 : 1 ≤ occRes.2 := by obtain ⟨u, hu, _⟩ := hocc0_ex; omega
  have hpos0 : s2.mem (occRes.1 + 0) = 0 := by
    obtain ⟨u, hu, hu0⟩ := hocc0_ex
    by_cases h0 : u = 0
    · subst h0; exact hu0
    · have := hocc_mono 0 u (by omega) hu; omega
  have hsparse : ∀ j₁ j₂ j₃, j₁ < j₂ → j₂ < j₃ → j₃ < occRes.2 →
      s2.mem (occRes.1 + j₁) / c < s2.mem (occRes.1 + j₃) / c := fun j₁ j₂ j₃ h12 h23 h3 ↦ by
    have hgap := aperiodic_occ_gap_two hA (hocc_mono j₁ j₂ h12 (by omega))
      (hocc_mono j₂ j₃ h23 h3) ((hocc_iff _).mpr ⟨j₁, by omega, rfl⟩)
      ((hocc_iff _).mpr ⟨j₂, by omega, rfl⟩) ((hocc_iff _).mpr ⟨j₃, h3, rfl⟩)
    rw [List.length_take, hTlen, Nat.min_eq_left (by omega)] at hgap
    have hdiv : s2.mem (occRes.1 + j₁) / c + 1 = (s2.mem (occRes.1 + j₁) + c) / c :=
      (Nat.add_div_right _ (by omega)).symm
    have := Nat.div_le_div_right (c := c) hgap; omega
  have hpos_lo : s.frontier ≤ occRes.1 := by
    change occRes.1 = _ at hpos_eq; omega
  have hpos_f : occRes.1 + occRes.2 ≤ s2.frontier := by
    change occRes.1 = _ at hpos_eq
    change s2.frontier = _ at hfr2; change occRes.2 ≤ _ at hM2; omega
  have hs2_fr_lo : s.frontier ≤ s2.frontier := by
    change s2.frontier = _ at hfr2; omega
  have hs2_fr_hi : s2.frontier ≤ s.frontier + 2 * 2 ^ (2 * c * b) + 2 * (n / c) + c + 3 := by
    change s2.frontier = _ at hfr2; omega
  refine ⟨hocc_eq, hs1_fr, fun x hx ↦ ?_, hpos_lo, hpos_f, hs2_fr_lo, hs2_fr_hi,
    hs2_pres0, packedText_congr hw hpack hs2_pres0,
    hM1, occCount_le_of_aperiodic_gap hocc_lt hsparse, hpos0, hocc_lt, hocc_mono, hsparse,
    hocc_iff⟩
  have ho1 : s1.mem (occ1 + x) = occFirst b c patVal x := by
    simpa [hocc_eq, occ1] using hBT_o1 x hx
  have ho2 : s1.mem (occ2 + x) = occSecond b c patVal x := by
    simpa [hocc_eq, occ2] using hBT_o2 x hx
  rw [ho1, ho2]; exact ⟨occFirst_occSecond_props.1, occFirst_occSecond_props.2.1⟩

/-- Uniform `Realizes .exact` certificate for `longCoversCaseAProg`. -/
theorem realizes_longCoversCaseAProg :
    Realizes .exact longCoversCaseAProg
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))))
      (WordEncoding.encode (α := Unit))
      (fun w d s ↦
        let (((base, n), (b, ww)), ((c, fdTbl), (apBuf, logn))) := d
        let T := packedText base n b w s.mem
        w = ww ∧ 2 ≤ w ∧ 1 ≤ b ∧ 4 ≤ c ∧ 3 * c ≤ n ∧ 2 * c * b < w ∧ logn = Nat.log 2 n ∧
        IsAperiodic (T.take c) ∧
        base + packedWords n b w ≤ s.frontier ∧
        fdTbl + 2 ^ (c * b) ≤ s.frontier ∧
        apBuf + 3 * (logn + 1) ≤ s.frontier ∧
        (∀ x < 2 ^ (c * b), s.mem (fdTbl + x) = firstNonzeroChunk b c x) ∧
        APBufInv T apBuf (logn + 1) c s.mem ∧
        Fits w (s.frontier + 2 * 2 ^ (2 * c * b) + 16 * (n / c) + c +
          2 ^ (logn / 2 + 1) + 32) ∧
        Fits w (2 * n + c + 2) ∧ Fits w (logn + 2))
      (fun d _ ↦
        let (((_, n), (b, _)), ((c, _), (_, logn))) := d
        2 ^ (2 * c * b) * (c + 1) + 29 * (n / c) + 2 * c + 4 * 2 ^ (logn / 2 + 1) + logn + 34) := by
  unfold longCoversCaseAProg
  realize [realizes_readBlockProg, realizes_buildOccTablesProg, realizes_findAperiodicOccsProg,
    realizes_sparseZDllCoversProg]
  all_goals
    rcases d with ⟨⟨⟨base, n⟩, ⟨b, ww⟩⟩, ⟨⟨c, fdTbl⟩, ⟨apBuf, logn⟩⟩⟩
    rcases h with ⟨rfl, hw2, hb1, hc4, h3c, h2cb, hlogn, hA, hpack, hfd_f, hbuf_f, hfd,
      hinv, hfitF, hfit2N, hfitLog⟩
    dsimp only at *
  all_goals
    have hcb : c * b < w := lt_of_le_of_lt (Nat.mul_le_mul_right b (by omega)) h2cb
    have hbw : b ≤ w := le_trans (Nat.le_mul_of_pos_left b (by omega)) hcb.le
    have hpow_pos : 0 < 2 ^ (logn / 2) := Nat.two_pow_pos _
    have hdiv_le : (n - 2 * c) / c ≤ n / c := Nat.div_le_div_right (Nat.sub_le _ _)
    try rw [clientState_readBlockProg] at *
    try first
      | exact hfit2N | exact hfitLog
      | exact lt_trans hcb Nat.lt_two_pow_self
      | (with_reducible apply hfitF.of_le; omega)
      | (with_reducible apply hfit2N.of_le; omega)
      | exact ⟨n, rfl, by omega, hbw, hcb, by omega, hfitF.of_le (by omega)⟩
      | omega
  all_goals
    obtain ⟨hocc_eq, hs1_fr, hBT_bd, hpos_lo, hpos_f, hs2_fr_lo, hs2_fr, hs2_pres0, hT2_eq, hM1,
      hM_le, hpos0, hocc_lt, hocc_mono, hsparse, hocc_iff⟩ :=
      caseA_stage2_facts hw2 hb1 hc4 h3c h2cb hA hpack hfitF hfit2N
    rw [hocc_eq] at *
    have hTlen : (packedText base n b w s.mem).length = n := length_packedText base n b w s.mem
    first
      | exact hBT_bd | exact hpos_f | exact hM1 | exact hpos0 | exact hocc_lt
      | exact hocc_mono | exact hsparse
      | (with_reducible apply hfitF.of_le; omega)
      | (left; omega)
      | omega
      | exact fun x hx ↦ by rw [hs2_pres0 _ (by omega)]; exact hfd x hx
      | exact fun u hu ↦ by
          rw [hT2_eq]
          exact (occursAt_take_iff_le_lcp (by omega)).mp ((hocc_iff _).mpr ⟨u, hu, rfl⟩)
      | exact fun q hq hqlcp ↦ by
          rw [hT2_eq] at hqlcp
          exact (hocc_iff q).mp ((occursAt_take_iff_le_lcp (by omega)).mpr hqlcp)
      | (rw [hT2_eq]; exact apBufInv_congr (fun a ha1 ha2 ↦ hs2_pres0 a (by omega)) hinv)

/-! ## 3. Case B1: Globally Periodic `T` (`p ≤ c / 2`, `L = n`) -/

/-- Case B1 subprogram (`IsPeriod T p`, `2 * p ≤ c`): computes the exact canonical AP of all covers
in `(c .. n]` and merges it into `apBuf` in `O(log n)` time. -/
def longCoversCaseB1Prog (d : (ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) : Memory.Prog Unit :=
  let ((apBuf, logn), ((n, c), p)) := d
  let cnt := (n - (c + 1)) / p + 1
  let start := n - (cnt - 1) * p
  let stp := if 2 ≤ cnt then p else 0
  mergeAPIntoAPBufProg ((apBuf, logn + 1), ((start, stp), cnt))

/-- Full specification of `longCoversCaseB1Prog`. -/
theorem longCoversCaseB1Prog_spec
    {T : List ℕ} {w apBuf logn n c p : ℕ} {s : Memory.State}
    (hn : n = T.length) (hp : 0 < p) (h2p : 2 * p ≤ c) (hc : c < n)
    (hlogn : logn = Nat.log 2 n) (hper : IsPeriod T p)
    (hmin : ∀ q, 0 < q → q < p → ¬ IsPeriod (T.take c) q)
    (hinv : APBufInv T apBuf (logn + 1) c s.mem)
    (hbuf_front : apBuf + 3 * (logn + 1) ≤ s.frontier)
    (hfitN : Fits w (n + 1)) :
    let d := ((apBuf, logn), ((n, c), p))
    let s' := (Memory.spec 0).clientState s (longCoversCaseB1Prog d)
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (longCoversCaseB1Prog d)) ∧
    memoryCost (longCoversCaseB1Prog d) s ≤ 5 * (logn + 1) ∧
    s'.frontier = s.frontier ∧
    (∀ a, a < apBuf ∨ apBuf + 3 * (logn + 1) ≤ a → s'.mem a = s.mem a) ∧
    APBufInv T apBuf (logn + 1) n s'.mem := by
  subst hn
  have ⟨hcan, hset, _, _, _⟩ := caseB1_ap_eq hp h2p hc hper hmin
  have hpow : T.length < 2 ^ (logn + 1) := by
    rw [hlogn]; exact Nat.lt_pow_succ_log_self (by decide) T.length
  unfold longCoversCaseB1Prog; dsimp only
  exact mergeAPIntoAPBufProg_spec hc.le hpow hinv hset hcan hbuf_front hfitN hfitN

/-- Uniform `Realizes .exact` certificate for `longCoversCaseB1Prog`. -/
theorem realizes_longCoversCaseB1Prog :
    Realizes .exact longCoversCaseB1Prog
      (WordEncoding.encode (α := (ℕ × ℕ) × ((ℕ × ℕ) × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w d s ↦
        let ((apBuf, logn), ((n, c), p)) := d
        2 ≤ w ∧ 1 ≤ p ∧ c < n ∧
        (∀ k < logn + 1, s.mem (apBuf + 3 * k + 2) ≤ c ∧
          (s.mem (apBuf + 3 * k + 2) = 1 → s.mem (apBuf + 3 * k) ≤ c)) ∧
        Fits w (apBuf + 3 * (logn + 1) + 3) ∧
        Fits w (2 ^ (logn + 2) + p + 1) ∧
        Fits w (2 * n + 2))
      (fun d _ ↦ d.1.2 + 1) := by
  unfold longCoversCaseB1Prog
  realize [realizes_mergeAPIntoAPBufProg]
  all_goals
    rcases d with ⟨⟨apBuf, logn⟩, ⟨⟨n, c⟩, p⟩⟩
    rcases h with ⟨hw2, hp1, hcn, hslot, hfitBuf, hfitPow, hfit2N⟩
    dsimp only at *
  all_goals
    have hmul_le : ((n - (c + 1)) / p + 1 - 1) * p ≤ n - (c + 1) := by
      rw [Nat.add_sub_cancel]; exact Nat.div_mul_le_self _ _
    have hdiv_le : (n - (c + 1)) / p ≤ n - (c + 1) := Nat.div_le_self _ _
    have hpow2 : 2 ^ (logn + 1 + 1) = 2 ^ (logn + 2) := rfl
    first
      | exact Nat.succ_pos _
      | (apply hfitBuf.of_le; omega)
      | (apply hfit2N.of_le; omega)
      | (rw [hpow2]; split_ifs <;> (apply hfitPow.of_le; omega))
      | (intro h2; refine ⟨by simp only [h2, ↓reduceIte]; omega,
          by simp only [h2, ↓reduceIte]; apply hfit2N.of_le; omega⟩)
      | omega
      | (split_ifs <;> omega)
      | exact fun k hk ↦ by
          obtain ⟨hc_le, hs_le⟩ := hslot k hk
          exact ⟨hfit2N.of_le (by omega), fun h1 i _ ↦ by have := hs_le h1; omega⟩

/-! ## 4. Case B2a: Long Covers in `(c .. L]` when `p ≤ c / 2` and `L < n` -/

/-- Conditional AP merge after `scanRunsCaseB2aProg` in Case B2a. -/
def caseB2aMergeProg
    (d : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × (ℕ × ℕ)))) : Memory.Prog Unit :=
  let (((apBuf, logn), (p, n)), ((ℓ₀, r), scanRes)) := d
  if scanRes.1 = 1 then
    if scanRes.2.1 = n then
      let cnt := if r ≤ scanRes.2.2 then r else scanRes.2.2
      if 0 < cnt then
        mergeAPIntoAPBufProg ((apBuf, logn + 1), ((ℓ₀, if 2 ≤ cnt then p else 0), cnt))
      else pure ()
    else pure ()
  else pure ()

/-- Uniform `Realizes .exact` certificate for `caseB2aMergeProg`. -/
theorem realizes_caseB2aMergeProg :
    Realizes .exact caseB2aMergeProg
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × (ℕ × ℕ)))))
      (WordEncoding.encode (α := Unit))
      (fun w d s ↦
        let (((apBuf, logn), (p, n)), ((ℓ₀, r), _)) := d
        2 ≤ w ∧ 1 ≤ p ∧ ℓ₀ + (r - 1) * p ≤ n ∧
        Fits w (apBuf + 3 * (logn + 1) + 3) ∧
        Fits w (2 ^ (logn + 2) + p + 1) ∧ Fits w (2 * n + 2) ∧
        (∀ k < logn + 1, Fits w (s.mem (apBuf + 3 * k + 2) + r) ∧
          (s.mem (apBuf + 3 * k + 2) = 1 → s.mem (apBuf + 3 * k) ≤ ℓ₀)))
      (fun d _ ↦ d.1.1.2 + 1) := by
  unfold caseB2aMergeProg
  realize [realizes_mergeAPIntoAPBufProg]
  all_goals
    rcases d with ⟨⟨⟨apBuf, logn⟩, ⟨p, n⟩⟩, ⟨⟨ℓ₀, r⟩, ⟨s1, s2, s3⟩⟩⟩
    rcases h with ⟨hw2, hp1, hmax, hfitBuf, hfitPow, hfit2N, hslot⟩
    dsimp only at *
  all_goals
    have hpow2 : 2 ^ (logn + 1 + 1) = 2 ^ (logn + 2) := rfl
    first
      | exact hfitBuf
      | (apply hfitBuf.of_le; omega)
      | (apply hfit2N.of_le; omega)
      | (rw [hpow2]; split_ifs <;> (apply hfitPow.of_le; omega))
      | (intro h2; refine ⟨by simp only [h2, ↓reduceIte]; omega, by
          simp only [h2, ↓reduceIte]; apply hfit2N.of_le
          split_ifs with hle
          · omega
          · have : (s3 - 1) * p ≤ (r - 1) * p := Nat.mul_le_mul_right p (by omega)
            omega⟩)
      | exact fun k hk ↦ by
          obtain ⟨hf, hs⟩ := hslot k hk
          exact ⟨hf.of_le (by split_ifs <;> omega), fun h1 i _ ↦ by have := hs h1; omega⟩
      | omega
      | (split_ifs <;> omega)

private def longCoversCaseB2aInnerProg
    (d : (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) ×
      ((ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)))) : Memory.Prog Unit :=
  let ((((base, b), (w, p)), ((runL, runR), (numRuns, shiftTbl))),
    ((apBuf, logn), ((c, n), (L, hiRaw)))) := d
  let hiB := if L ≤ hiRaw then L else hiRaw
  if c + 1 ≤ hiB then do
    let ℓ₀ := c + 1 + (hiRaw - (c + 1)) % p
    if ℓ₀ ≤ hiB then do
      let r := (hiB - ℓ₀) / p + 1
      let scanRes ← scanRunsCaseB2aProg
        ((((base, b), (w, p)), ((runL, runR), (shiftTbl, ℓ₀))), (numRuns, n))
      caseB2aMergeProg (((apBuf, logn), (p, n)), ((ℓ₀, r), scanRes))
    else pure ()
  else pure ()

/-- Case B2a subprogram (`2 * p ≤ c`, `c ≤ L < n`): finds all borders in `(c .. L]` via
`packedPerLeftProg` and `shiftTbl`, determines the exact cover cutoff via `scanRunsCaseB2aProg`,
and merges the resulting AP into `apBuf`. -/
def longCoversCaseB2aProg
    (d : ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) ×
      (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)))) : Memory.Prog Unit :=
  let ((((base, n), (b, w)), ((c, p), (L, tzTbl))),
    (((runL, runR), (numRuns, shiftTbl)), (apBuf, logn))) := d
  do
    let rLsuf ← packedPerLeftProg (((((base, n), (b, w)), (c, tzTbl)), p), n - p)
    let Rsuf := n - rLsuf
    if c < Rsuf then do
      let blkSuf ← readBlockProg (((base, rLsuf), (b, w)), 2 * p * b)
      let δsuf ← Memory.read (shiftTbl + blkSuf)
      if δsuf < p then
        longCoversCaseB2aInnerProg
          ((((base, b), (w, p)), ((runL, runR), (numRuns, shiftTbl))),
            ((apBuf, logn), ((c, n), (L, Rsuf - δsuf))))
      else pure ()
    else pure ()

/-- Full specification of `longCoversCaseB2aProg`: read-only except in-place updates to `apBuf`,
advancing `APBufInv` from `c` to `L` in `O(n / c + numRuns + log n)` memory ops. -/
theorem longCoversCaseB2aProg_spec
    {T : List ℕ} {w base n b c p L tzTbl runL runR numRuns shiftTbl apBuf logn : ℕ}
    {s : Memory.State}
    (hn : n = T.length) (hb : 0 < b) (hp : 1 ≤ p) (h2p : 2 * p ≤ c) (hcL : c ≤ L) (hLn : L < n)
    (hcb : c * b < w) (hlogn : logn = Nat.log 2 n)
    (hperL : IsPeriod (T.take L) p)
    (hmin : ∀ q, 0 < q → q < p → ¬ IsPeriod (T.take c) q)
    (hT_lt : ∀ a ∈ T, a < 2 ^ b)
    (hread : ∀ j (hj : j < T.length), readPacked base b w s.mem j = T[j]'hj)
    (hpack : base + packedWords n b w ≤ s.frontier)
    (htz_front : tzTbl + 2 ^ (c * b) ≤ s.frontier)
    (hrunL_f : runL + numRuns ≤ s.frontier)
    (hrunR_f : runR + numRuns ≤ s.frontier)
    (hsh_f : shiftTbl + 2 ^ (2 * p * b) ≤ s.frontier)
    (hbuf_front : apBuf + 3 * (logn + 1) ≤ s.frontier)
    (htz : ∀ x < 2 ^ (c * b), s.mem (tzTbl + x) = trailZeroChunks b c x)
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
    (hinv : APBufInv T apBuf (logn + 1) c s.mem)
    (hfitN : Fits w (n + 1)) :
    let d := ((((base, n), (b, w)), ((c, p), (L, tzTbl))),
      (((runL, runR), (numRuns, shiftTbl)), (apBuf, logn)))
    let s' := (Memory.spec 0).clientState s (longCoversCaseB2aProg d)
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (longCoversCaseB2aProg d)) ∧
    memoryCost (longCoversCaseB2aProg d) s ≤ 5 * (n / c + 1) + 5 * numRuns + 5 * (logn + 1) + 4 ∧
    s'.frontier = s.frontier ∧
    (∀ a, a < apBuf ∨ apBuf + 3 * (logn + 1) ≤ a → s'.mem a = s.mem a) ∧
    APBufInv T apBuf (logn + 1) L s'.mem := by
  have h2pb : 2 * p * b < w := lt_of_le_of_lt (Nat.mul_le_mul_right b h2p) hcb
  have hw : 0 < w := by omega
  have hPL := packedPerLeftProg_spec (w := w) (base := base) (n := n) (b := b) (c := c)
    (tzTbl := tzTbl) (p := p) (pos := n - p) (s := s)
    hb (by omega) hcb (by omega) hpack htz_front htz
  set rLsuf := n - p - perExtL (readPacked base b w s.mem) p (n - p)
  set Rsuf := n - rLsuf
  have hdist_le : perExtL (readPacked base b w s.mem) p (n - p) ≤ n :=
    (perExtL_le _ p (n - p)).trans (Nat.sub_le _ _)
  have hdiv_le : perExtL (readPacked base b w s.mem) p (n - p) / c ≤ n / c :=
    Nat.div_le_div_right hdist_le
  have hcbord := caseB2a_borders_iff (T := T) (f := readPacked base b w s.mem) (b := b) (c := c)
    (p := p) (L := L) hb hT_lt hread hp h2p hcL (by omega) hperL hmin
  dsimp only at hcbord
  have hresPL : (Memory.spec 0).clientResult s
      (packedPerLeftProg (((((base, n), (b, w)), (c, tzTbl)), p), n - p)) = rLsuf := hPL.2.2.2
  have hstPL : (Memory.spec 0).clientState s
      (packedPerLeftProg (((((base, n), (b, w)), (c, tzTbl)), p), n - p)) = s := hPL.2.2.1
  have hrLsuf_eq : T.length - p - perExtL (readPacked base b w s.mem) p (T.length - p) = rLsuf := by
    rw [← hn]
  have hRsuf_eq : T.length - rLsuf = Rsuf := by rw [← hn]
  have hRsuf_def : n - rLsuf = Rsuf := rfl
  set prog := longCoversCaseB2aProg ((((base, n), (b, w)), ((c, p), (L, tzTbl))),
    (((runL, runR), (numRuns, shiftTbl)), (apBuf, logn)))
  dsimp only
  by_cases hcR : c < Rsuf
  · have hblk_hv : (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (readBlockProg (((base, rLsuf), (b, w)), 2 * p * b))) :=
      validHistory_readBlockProg (N := n) (by omega) (by omega) hpack
    have hblk_val : (Memory.spec 0).clientResult s
        (readBlockProg (((base, rLsuf), (b, w)), 2 * p * b)) =
        packFactor b (subword T rLsuf (rLsuf + 2 * p)) := by
      rw [clientResult_readBlockProg]
      exact readBitSlice_eq_packFactor hb hw h2pb.le (by omega) hT_lt hread
    have hblk_lt : packFactor b (subword T rLsuf (rLsuf + 2 * p)) < 2 ^ (2 * p * b) := by
      rw [← hblk_val, clientResult_readBlockProg]; exact readBitSlice_lt _ _ _ _ _ _
    set δsuf := firstShiftMatch b p (packFactor b (T.take p))
      (packFactor b (subword T rLsuf (rLsuf + 2 * p)))
    have hδ_def : firstShiftMatch b p (packFactor b (T.take p))
        (packFactor b (subword T rLsuf (rLsuf + 2 * p))) = δsuf := rfl
    have hδ_mem : s.mem (shiftTbl + packFactor b (subword T rLsuf (rLsuf + 2 * p))) = δsuf :=
      hsh_val _ hblk_lt
    have hpure_after :
        (∀ ℓ, c < ℓ → ℓ ≤ L → ¬ IsCover (T.take ℓ) T) →
        (if δsuf < p then longCoversCaseB2aInnerProg
            ((((base, b), (w, p)), ((runL, runR), (numRuns, shiftTbl))),
              ((apBuf, logn), ((c, n), (L, Rsuf - δsuf))))
          else pure ()) = pure () →
        (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
        memoryCost prog s ≤ 5 * (n / c + 1) + 5 * numRuns + 5 * (logn + 1) + 4 ∧
        ((Memory.spec 0).clientState s prog).frontier = s.frontier ∧
        (∀ a, a < apBuf ∨ apBuf + 3 * (logn + 1) ≤ a →
          ((Memory.spec 0).clientState s prog).mem a = s.mem a) ∧
        APBufInv T apBuf (logn + 1) L ((Memory.spec 0).clientState s prog).mem := by
      intro hnone hbr
      have hst_p : (Memory.spec 0).clientState s prog = s := by
        unfold prog longCoversCaseB2aProg; dsimp only
        rw [StateTransitionSpec.clientState_bind, hstPL, hresPL, hRsuf_def]
        simp only [hcR, ↓reduceIte]
        rw [StateTransitionSpec.clientState_bind, clientState_readBlockProg, hblk_val,
          StateTransitionSpec.clientState_bind, clientState_read, clientResult_read, hδ_mem, hbr]
        rfl
      refine ⟨?_, ?_, by rw [hst_p], fun _ _ ↦ by rw [hst_p],
        by rw [hst_p]; exact apBufInv_extend_no_covers hcL hinv hnone⟩
      · unfold prog longCoversCaseB2aProg; dsimp only
        refine validHistory_bind_step hPL.1 ?_
        rw [hstPL, hresPL, hRsuf_def]; simp only [hcR, ↓reduceIte]
        refine validHistory_bind_step hblk_hv ?_
        rw [clientState_readBlockProg, hblk_val]
        refine validHistory_read_bind (by omega) ?_
        rw [hδ_mem, hbr]; exact validHistory_pure w _ _
      · unfold prog longCoversCaseB2aProg; dsimp only
        rw [memoryCost_bind', hstPL, hresPL, hRsuf_def]; simp only [hcR, ↓reduceIte]
        rw [memoryCost_bind', memoryCost_readBlockProg, clientState_readBlockProg, hblk_val,
          memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hδ_mem, hbr,
          memoryCost_pure]
        have c1 := hPL.2.1; omega
    by_cases hδp : δsuf < p
    · set hiB := if L ≤ Rsuf - δsuf then L else Rsuf - δsuf
      have hhiB_def : (if L ≤ Rsuf - δsuf then L else Rsuf - δsuf) = hiB := rfl
      have hhiB_eq : hiB = min L (Rsuf - δsuf) := by dsimp only [hiB]; split_ifs <;> omega
      by_cases hchi : c + 1 ≤ hiB
      · set ℓ₀ := c + 1 + (Rsuf - δsuf - (c + 1)) % p
        have hℓ₀_def : c + 1 + (Rsuf - δsuf - (c + 1)) % p = ℓ₀ := rfl
        by_cases hℓhi : ℓ₀ ≤ hiB
        · set r := (hiB - ℓ₀) / p + 1
          have hr_def : (hiB - ℓ₀) / p + 1 = r := rfl
          have hbord_iff : ∀ ℓ, c < ℓ → ℓ ≤ L →
              (IsBorder (T.take ℓ) T ↔ ∃ t < r, ℓ = ℓ₀ + t * p) := fun ℓ h1 h2 ↦ by
            have hb0 := hcbord ℓ h1 h2
            rw [hrLsuf_eq, hRsuf_eq, hδ_def] at hb0
            simp only [hcR, ↓reduceIte, hδp, ← hhiB_eq, hℓ₀_def, hℓhi, hr_def, and_self] at hb0
            exact hb0
          have hruns_ok : ∀ j < numRuns,
              s.mem (runL + j) + 2 * p ≤ s.mem (runR + j) ∧ s.mem (runR + j) ≤ n := fun j hj ↦ by
            have hm := hruns_max j hj; exact ⟨by have := hm.1; omega, hm.2.1⟩
          have hSC := scanRunsCaseB2aProg_spec (T := T) (w := w) (base := base) (n := n) (b := b)
            (p := p) (runL := runL) (runR := runR) (shiftTbl := shiftTbl) (ℓ₀ := ℓ₀)
            (numRuns := numRuns) (s := s)
            hn hb hp h2pb hpack hrunL_f hrunR_f hsh_f hT_lt hread hruns_ok hsh_val
          set scanRes := (Memory.spec 0).clientResult s (scanRunsCaseB2aProg
            ((((base, b), (w, p)), ((runL, runR), (shiftTbl, ℓ₀))), (numRuns, n)))
          have hscan_def : (Memory.spec 0).clientResult s (scanRunsCaseB2aProg
              ((((base, b), (w, p)), ((runL, runR), (shiftTbl, ℓ₀))), (numRuns, n))) = scanRes :=
            rfl
          have hmax_le : ℓ₀ + (r - 1) * p ≤ L := by
            have : (hiB - ℓ₀) / p * p ≤ hiB - ℓ₀ := Nat.div_mul_le_self _ _
            dsimp only [r, hiB] at this ⊢; rw [Nat.add_sub_cancel]; split_ifs at this ⊢ <;> omega
          have hB2a := caseB2a_cover_iff (T := T) (f := readPacked base b w s.mem) (b := b)
            (c := c) (p := p) (L := L) (ℓ₀ := ℓ₀) (r := r) (numRuns := numRuns)
            (rL := fun j ↦ s.mem (runL + j)) (rR := fun j ↦ s.mem (runR + j))
            (δ := fun j ↦ firstShiftMatch b p (packFactor b (T.take p))
              (packFactor b (subword T (s.mem (runL + j)) (s.mem (runL + j) + 2 * p))))
            hb hT_lt hread hp h2p hcL (by omega) hperL hmin (by omega) hmax_le
            (by rw [← hn]; exact hruns_max) hruns_ord (by rw [← hn]; exact hruns_comp)
            (fun _ _ ↦ rfl)
          have hscan_eq : scanRes = scanRunsRef (fun j ↦ s.mem (runL + j))
              (fun j ↦ s.mem (runR + j))
              (fun j ↦ firstShiftMatch b p (packFactor b (T.take p))
                (packFactor b (subword T (s.mem (runL + j)) (s.mem (runL + j) + 2 * p))))
              p ℓ₀ T.length numRuns := by
            rw [← hn]; exact hSC.2.2.2
          rw [← hscan_eq] at hB2a
          have hcov_iff : ∀ ℓ, c < ℓ → ℓ ≤ L →
              (IsCover (T.take ℓ) T ↔
                scanRes.1 = 1 ∧ scanRes.2.1 = n ∧
                ∃ t < min r scanRes.2.2, ℓ = ℓ₀ + t * p) := fun ℓ h1 h2 ↦ by
            constructor
            · intro hcov
              have hbd : IsBorder (T.take ℓ) T := hcov.isBorder (by omega)
              obtain ⟨t, htr, rfl⟩ := (hbord_iff ℓ h1 h2).mp hbd
              obtain ⟨h1', h2', h3'⟩ := (hB2a t htr).mp hcov
              exact ⟨h1', by rw [hn]; exact h2', t, Nat.lt_min.mpr ⟨htr, h3'⟩, rfl⟩
            · rintro ⟨h1', h2', t, ht, rfl⟩
              exact (hB2a t (lt_of_lt_of_le ht (Nat.min_le_left _ _))).mpr
                ⟨h1', by rw [← hn]; exact h2', lt_of_lt_of_le ht (Nat.min_le_right _ _)⟩
          by_cases hcond : scanRes.1 = 1 ∧ scanRes.2.1 = n ∧ 0 < min r scanRes.2.2
          · obtain ⟨hs1, hs2, hcnt_pos⟩ := hcond
            set cnt := if r ≤ scanRes.2.2 then r else scanRes.2.2
            have hcnt_def : (if r ≤ scanRes.2.2 then r else scanRes.2.2) = cnt := rfl
            have hcnt_eq : cnt = min r scanRes.2.2 := by dsimp only [cnt]; split_ifs <;> omega
            set stp := if 2 ≤ cnt then p else 0
            have hstp_def : (if 2 ≤ cnt then p else 0) = stp := rfl
            have hcan : IsCanonicalAP ⟨ℓ₀, stp, cnt⟩ :=
              ⟨fun h0 ↦ by dsimp only at h0; omega,
               fun h1 ↦ by dsimp only [stp] at h1 ⊢; simp [show ¬ 2 ≤ cnt by omega],
               fun h2 ↦ by dsimp only [stp] at h2 ⊢; simp [h2]; omega⟩
            have hap_set : (ArithProg.mk ℓ₀ stp cnt).toFinset =
                (coverLengths T).filter (fun ℓ ↦ c < ℓ ∧ ℓ ≤ L) := by
              ext ℓ
              simp only [ArithProg.mem_toFinset, Finset.mem_filter, mem_coverLengths]
              constructor
              · rintro ⟨t, ht, rfl⟩
                have htp : ℓ₀ + t * stp = ℓ₀ + t * p := by
                  dsimp only [stp]; split_ifs with h2
                  · rfl
                  · have : t = 0 := by omega
                    subst this; simp
                rw [htp]
                have hgt : c < ℓ₀ + t * p := by omega
                have hle : ℓ₀ + t * p ≤ L := by
                  have htr : t < r := lt_of_lt_of_le (by omega : t < min r scanRes.2.2)
                    (Nat.min_le_left _ _)
                  have : t * p ≤ (r - 1) * p := Nat.mul_le_mul_right p (by omega)
                  omega
                exact ⟨⟨by omega, by omega, (hcov_iff _ hgt hle).mpr
                  ⟨hs1, hs2, t, by omega, rfl⟩⟩, hgt, hle⟩
              · rintro ⟨⟨_, _, hcov⟩, hgt, hle⟩
                obtain ⟨_, _, t, ht, rfl⟩ := (hcov_iff ℓ hgt hle).mp hcov
                refine ⟨t, by omega, ?_⟩
                dsimp only [stp]; split_ifs with h2
                · rfl
                · have : t = 0 := by omega
                  subst this; simp
            have hpowL : L < 2 ^ (logn + 1) := by
              have : n < 2 ^ (logn + 1) := by
                rw [hlogn]; exact Nat.lt_pow_succ_log_self (by decide) n
              omega
            have hM := mergeAPIntoAPBufProg_spec (T := T) (w := w) (apBuf := apBuf)
              (slots := logn + 1) (lo := c) (hi := L) (start := ℓ₀) (stp := stp) (count := cnt)
              (s := s) hcL hpowL hinv hap_set hcan hbuf_front (hfitN.of_le (by omega))
              (by rw [← hn]; exact hfitN)
            have hst_m : (Memory.spec 0).clientState s prog = (Memory.spec 0).clientState s
                (mergeAPIntoAPBufProg ((apBuf, logn + 1), ((ℓ₀, stp), cnt))) := by
              unfold prog longCoversCaseB2aProg longCoversCaseB2aInnerProg caseB2aMergeProg
              dsimp only
              rw [StateTransitionSpec.clientState_bind, hstPL, hresPL, hRsuf_def]
              simp only [hcR, ↓reduceIte]
              rw [StateTransitionSpec.clientState_bind, clientState_readBlockProg, hblk_val,
                StateTransitionSpec.clientState_bind, clientState_read, clientResult_read, hδ_mem]
              simp only [hδp, ↓reduceIte, hhiB_def, hchi, hℓ₀_def, hℓhi, hr_def]
              rw [StateTransitionSpec.clientState_bind, hSC.2.2.1, hscan_def]
              simp only [hs1, hs2, ↓reduceIte, hcnt_def, hstp_def, show 0 < cnt by omega]
            refine ⟨?_, ?_, by rw [hst_m]; exact hM.2.2.1,
              fun a ha ↦ by rw [hst_m]; exact hM.2.2.2.1 a ha,
              by rw [hst_m]; exact hM.2.2.2.2⟩
            · unfold longCoversCaseB2aProg longCoversCaseB2aInnerProg caseB2aMergeProg; dsimp only
              refine validHistory_bind_step hPL.1 ?_
              rw [hstPL, hresPL, hRsuf_def]; simp only [hcR, ↓reduceIte]
              refine validHistory_bind_step hblk_hv ?_
              rw [clientState_readBlockProg, hblk_val]
              refine validHistory_read_bind (by omega) ?_
              rw [hδ_mem]; simp only [hδp, ↓reduceIte, hhiB_def, hchi, hℓ₀_def, hℓhi, hr_def]
              refine validHistory_bind_step hSC.1 ?_
              rw [hSC.2.2.1, hscan_def]
              simp only [hs1, hs2, ↓reduceIte, hcnt_def, hstp_def, show 0 < cnt by omega]
              exact hM.1
            · unfold longCoversCaseB2aProg longCoversCaseB2aInnerProg caseB2aMergeProg; dsimp only
              rw [memoryCost_bind', hstPL, hresPL, hRsuf_def]; simp only [hcR, ↓reduceIte]
              rw [memoryCost_bind', memoryCost_readBlockProg, clientState_readBlockProg, hblk_val,
                memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hδ_mem]
              simp only [hδp, ↓reduceIte, hhiB_def, hchi, hℓ₀_def, hℓhi, hr_def]
              rw [memoryCost_bind', hSC.2.2.1, hscan_def]
              simp only [hs1, hs2, ↓reduceIte, hcnt_def, hstp_def, show 0 < cnt by omega]
              have c1 := hPL.2.1; have c2 := hSC.2.1; have c3 := hM.2.1; omega
          · have hnone : ∀ ℓ, c < ℓ → ℓ ≤ L → ¬ IsCover (T.take ℓ) T := fun ℓ h1 h2 hcov ↦ by
              obtain ⟨hs1, hs2, t, ht, _⟩ := (hcov_iff ℓ h1 h2).mp hcov
              exact hcond ⟨hs1, hs2, by omega⟩
            have hbranch_pure :
                caseB2aMergeProg (((apBuf, logn), (p, n)), ((ℓ₀, r), scanRes)) = pure () := by
              unfold caseB2aMergeProg; dsimp only
              by_cases h1 : scanRes.1 = 1
              · simp only [h1, ↓reduceIte]
                by_cases h2 : scanRes.2.1 = n
                · simp only [h2, ↓reduceIte]
                  have h3 : ¬ 0 < (if r ≤ scanRes.2.2 then r else scanRes.2.2) := by
                    split_ifs <;> omega
                  simp only [h3, ↓reduceIte]
                · simp only [h2, ↓reduceIte]
              · simp only [h1, ↓reduceIte]
            have hst_pure : (Memory.spec 0).clientState s prog = s := by
              unfold prog longCoversCaseB2aProg longCoversCaseB2aInnerProg; dsimp only
              rw [StateTransitionSpec.clientState_bind, hstPL, hresPL, hRsuf_def]
              simp only [hcR, ↓reduceIte]
              rw [StateTransitionSpec.clientState_bind, clientState_readBlockProg, hblk_val,
                StateTransitionSpec.clientState_bind, clientState_read, clientResult_read, hδ_mem]
              simp only [hδp, ↓reduceIte, hhiB_def, hchi, hℓ₀_def, hℓhi, hr_def]
              rw [StateTransitionSpec.clientState_bind, hSC.2.2.1, hscan_def, hbranch_pure]; rfl
            refine ⟨?_, ?_, by rw [hst_pure], fun _ _ ↦ by rw [hst_pure],
              by rw [hst_pure]; exact apBufInv_extend_no_covers hcL hinv hnone⟩
            · unfold longCoversCaseB2aProg longCoversCaseB2aInnerProg; dsimp only
              refine validHistory_bind_step hPL.1 ?_
              rw [hstPL, hresPL, hRsuf_def]; simp only [hcR, ↓reduceIte]
              refine validHistory_bind_step hblk_hv ?_
              rw [clientState_readBlockProg, hblk_val]
              refine validHistory_read_bind (by omega) ?_
              rw [hδ_mem]; simp only [hδp, ↓reduceIte, hhiB_def, hchi, hℓ₀_def, hℓhi, hr_def]
              refine validHistory_bind_step hSC.1 ?_
              rw [hSC.2.2.1, hscan_def, hbranch_pure]
              exact validHistory_pure w _ _
            · unfold longCoversCaseB2aProg longCoversCaseB2aInnerProg; dsimp only
              rw [memoryCost_bind', hstPL, hresPL, hRsuf_def]; simp only [hcR, ↓reduceIte]
              rw [memoryCost_bind', memoryCost_readBlockProg, clientState_readBlockProg, hblk_val,
                memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hδ_mem]
              simp only [hδp, ↓reduceIte, hhiB_def, hchi, hℓ₀_def, hℓhi, hr_def]
              rw [memoryCost_bind', hSC.2.2.1, hscan_def, hbranch_pure, memoryCost_pure]
              have c1 := hPL.2.1; have c2 := hSC.2.1; omega
        · refine hpure_after (fun ℓ h1 h2 hcov ↦ ?_) (by
            unfold longCoversCaseB2aInnerProg; dsimp only
            simp only [hδp, ↓reduceIte, hhiB_def, hchi, hℓ₀_def, hℓhi])
          have hb0 := (hcbord ℓ h1 h2).mp (hcov.isBorder (by omega))
          rw [hrLsuf_eq, hRsuf_eq, hδ_def] at hb0
          simp only [hcR, ↓reduceIte, hδp, ← hhiB_eq, hℓ₀_def, hℓhi, and_false] at hb0
          obtain ⟨t, ht, _⟩ := hb0; omega
      · refine hpure_after (fun ℓ h1 h2 hcov ↦ ?_) (by
          unfold longCoversCaseB2aInnerProg; dsimp only
          simp only [hδp, ↓reduceIte, hhiB_def, hchi])
        have hb0 := (hcbord ℓ h1 h2).mp (hcov.isBorder (by omega))
        rw [hrLsuf_eq, hRsuf_eq, hδ_def] at hb0
        have hnot : ¬ c + 1 + (Rsuf - δsuf - (c + 1)) % p ≤ hiB := by omega
        simp only [hcR, ↓reduceIte, hδp, ← hhiB_eq, hnot, and_false] at hb0
        obtain ⟨t, ht, _⟩ := hb0; omega
    · refine hpure_after (fun ℓ h1 h2 hcov ↦ ?_) (by simp only [hδp, ↓reduceIte])
      have hb0 := (hcbord ℓ h1 h2).mp (hcov.isBorder (by omega))
      rw [hrLsuf_eq, hRsuf_eq, hδ_def] at hb0
      simp only [hcR, ↓reduceIte, hδp, false_and, and_false] at hb0
      obtain ⟨t, ht, _⟩ := hb0; omega
  · have hnone : ∀ ℓ, c < ℓ → ℓ ≤ L → ¬ IsCover (T.take ℓ) T := fun ℓ h1 h2 hcov ↦ by
      have hb0 := (hcbord ℓ h1 h2).mp (hcov.isBorder (by omega))
      rw [hrLsuf_eq, hRsuf_eq] at hb0
      simp only [hcR, ↓reduceIte, false_and] at hb0
      obtain ⟨t, ht, _⟩ := hb0; omega
    have hst_p : (Memory.spec 0).clientState s prog = s := by
      unfold prog longCoversCaseB2aProg; dsimp only
      rw [StateTransitionSpec.clientState_bind, hstPL, hresPL, hRsuf_def]
      simp only [hcR, ↓reduceIte]; rfl
    refine ⟨?_, ?_, by rw [hst_p], fun _ _ ↦ by rw [hst_p],
      by rw [hst_p]; exact apBufInv_extend_no_covers hcL hinv hnone⟩
    · unfold longCoversCaseB2aProg; dsimp only
      refine validHistory_bind_step hPL.1 ?_
      rw [hstPL, hresPL, hRsuf_def]; simp only [hcR, ↓reduceIte]
      exact validHistory_pure w _ _
    · unfold longCoversCaseB2aProg; dsimp only
      rw [memoryCost_bind', hstPL, hresPL, hRsuf_def]; simp only [hcR, ↓reduceIte, memoryCost_pure]
      have c1 := hPL.2.1; omega

private theorem realizes_longCoversCaseB2aInnerProg :
    Realizes .exact longCoversCaseB2aInnerProg
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) ×
        ((ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)))))
      (WordEncoding.encode (α := Unit))
      (fun w d s ↦
        let ((((base, b), (ww, p)), ((runL, runR), (numRuns, shiftTbl))),
          ((apBuf, logn), ((c, n), (L, hiRaw)))) := d
        w = ww ∧ 2 ≤ w ∧ 1 ≤ b ∧ 1 ≤ p ∧ 2 * p ≤ c ∧ 2 * p * b < w ∧ c ≤ L ∧ L < n ∧ hiRaw ≤ n ∧
        Fits w (base + packedWords n b w) ∧
        Fits w (runL + numRuns + 1) ∧ Fits w (runR + numRuns + 1) ∧
        Fits w (shiftTbl + 2 ^ (2 * p * b) + 2) ∧ Fits w (apBuf + 3 * (logn + 1) + 3) ∧
        Fits w (2 ^ (logn + 2) + p + 1) ∧ Fits w (numRuns + 2) ∧ Fits w (2 * n + c + 2) ∧
        (∀ x < 2 ^ (2 * p * b), s.mem (shiftTbl + x) ≤ p) ∧
        (∀ j < numRuns, s.mem (runL + j) + 2 * p ≤ s.mem (runR + j) ∧ s.mem (runR + j) ≤ n) ∧
        (∀ k < logn + 1, s.mem (apBuf + 3 * k + 2) ≤ c ∧
          (s.mem (apBuf + 3 * k + 2) = 1 → s.mem (apBuf + 3 * k) ≤ c)))
      (fun d _ ↦ d.1.2.2.1 + d.2.1.2 + 1) := by
  unfold longCoversCaseB2aInnerProg
  realize [realizes_scanRunsCaseB2aProg, realizes_caseB2aMergeProg]
  all_goals
    rcases d with ⟨⟨⟨⟨base, b⟩, ⟨ww, p⟩⟩, ⟨⟨runL, runR⟩, ⟨numRuns, shiftTbl⟩⟩⟩,
      ⟨⟨apBuf, logn⟩, ⟨⟨c, n⟩, ⟨L, hiRaw⟩⟩⟩⟩
    rcases h with ⟨rfl, hw2, hb1, hp1, h2p, h2pb, hcL, hLn, hhi, hfitB, hfitRL, hfitRR, hfitSh,
      hfitBuf, hfitPow, hfitNR, hfit2N, hsh_le, hruns_ok, hslot⟩
    dsimp only at *
    try rw [clientState_scanRunsCaseB2aProg] at *
  all_goals
    have hmod_le := Nat.mod_le (hiRaw - (c + 1)) p
    have hmod_lt := Nat.mod_lt (hiRaw - (c + 1)) (show 0 < p by omega)
    first
      | exact hfitB | exact hfitRL | exact hfitRR | exact hfitSh | exact hfitBuf | exact hfitPow
      | exact hfitNR | exact hsh_le | exact hruns_ok
      | (with_reducible apply hfit2N.of_le; omega)
      | (with_reducible apply hfit2N.of_le
         refine Nat.le_trans (Nat.add_le_add_right (Nat.div_le_self _ _) 1) ?_
         split_ifs at * <;> omega)
      | (rw [Nat.add_sub_cancel]
         refine Nat.le_trans (Nat.add_le_add_left (Nat.div_mul_le_self _ _) _) ?_
         split_ifs at * <;> omega)
      | exact fun k hk ↦ by
          obtain ⟨hc_le, hs_le⟩ := hslot k hk
          refine ⟨hfit2N.of_le (Nat.le_trans (Nat.add_le_add_left
              (Nat.add_le_add_right (Nat.div_le_self _ _) 1) _) (by split_ifs <;> omega)),
            fun h1 ↦ by have := hs_le h1; omega⟩
      | (split_ifs at * <;> omega)

/-- Uniform `Realizes .exact` certificate for `longCoversCaseB2aProg`. -/
theorem realizes_longCoversCaseB2aProg :
    Realizes .exact longCoversCaseB2aProg
      (WordEncoding.encode (α := ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) ×
        (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)))))
      (WordEncoding.encode (α := Unit))
      (fun w d s ↦
        let ((((base, n), (b, ww)), ((c, p), (L, tzTbl))),
          (((runL, runR), (numRuns, shiftTbl)), (apBuf, logn))) := d
        w = ww ∧ 2 ≤ w ∧ 1 ≤ b ∧ 1 ≤ p ∧ 2 * p ≤ c ∧ c ≤ L ∧ L < n ∧ c * b < w ∧
        Fits w (base + packedWords n b w) ∧ Fits w (tzTbl + 2 ^ (c * b) + 2) ∧
        Fits w (runL + numRuns + 1) ∧ Fits w (runR + numRuns + 1) ∧
        Fits w (shiftTbl + 2 ^ (2 * p * b) + 2) ∧ Fits w (apBuf + 3 * (logn + 1) + 3) ∧
        Fits w (2 ^ (logn + 2) + p + 1) ∧ Fits w (numRuns + 2) ∧ Fits w (2 * n + c + 2) ∧
        (∀ x < 2 ^ (c * b), s.mem (tzTbl + x) = trailZeroChunks b c x) ∧
        (∀ x < 2 ^ (2 * p * b), s.mem (shiftTbl + x) ≤ p) ∧
        (∀ j < numRuns, s.mem (runL + j) + 2 * p ≤ s.mem (runR + j) ∧ s.mem (runR + j) ≤ n) ∧
        (∀ k < logn + 1, s.mem (apBuf + 3 * k + 2) ≤ c ∧
          (s.mem (apBuf + 3 * k + 2) = 1 → s.mem (apBuf + 3 * k) ≤ c)))
      (fun d _ ↦ d.1.1.1.2 / d.1.2.1.1 + d.2.1.2.1 + d.2.2.2 + 2) := by
  unfold longCoversCaseB2aProg
  realize [realizes_packedPerLeftProg, realizes_readBlockProg, realizes_longCoversCaseB2aInnerProg]
  all_goals
    rcases d with ⟨⟨⟨⟨base, n⟩, ⟨b, ww⟩⟩, ⟨⟨c, p⟩, ⟨L, tzTbl⟩⟩⟩,
      ⟨⟨⟨runL, runR⟩, ⟨numRuns, shiftTbl⟩⟩, ⟨apBuf, logn⟩⟩⟩
    rcases h with ⟨rfl, hw2, hb1, hp1, h2p, hcL, hLn, hcb, hfitB, hfitTz, hfitRL, hfitRR,
      hfitSh, hfitBuf, hfitPow, hfitNR, hfit2N, htz, hsh_le, hruns_ok, hslot⟩
    dsimp only at *
  all_goals
    have h2pb : 2 * p * b < w := lt_of_le_of_lt (Nat.mul_le_mul_right b h2p) hcb
    have hbw : b ≤ w := le_trans (Nat.le_mul_of_pos_left b (by omega)) hcb.le
    try rw [clientState_packedPerLeftProg] at *
    try rw [clientState_readBlockProg] at *
    have hrL_le := clientResult_packedPerLeftProg_le base n b w c tzTbl p (n - p) s
    first
      | exact hfitB | exact hfitTz | exact hfitRL | exact hfitRR | exact hfitSh
      | exact hfitBuf | exact hfitPow | exact hfitNR | exact htz | exact hsh_le | exact hruns_ok
      | exact hslot | exact lt_trans h2pb Nat.lt_two_pow_self
      | (with_reducible apply hfit2N.of_le; omega)
      | exact ⟨n, rfl, by omega, hbw, h2pb, by omega, hfitB⟩
      | (have hblk_lt : (Memory.spec 0).clientResult s (readBlockProg (((base,
             (Memory.spec 0).clientResult s
               (packedPerLeftProg (((((base, n), (b, w)), (c, tzTbl)), p), n - p))),
             (b, w)), 2 * p * b)) < 2 ^ (2 * p * b) := by
           rw [clientResult_readBlockProg]; exact readBitSlice_lt _ _ _ _ _ _
         exact hfitSh.of_le (by omega))
      | (have hdist_le : perExtL (readPacked base b w s.mem) p (n - p) ≤ n :=
           (perExtL_le _ p (n - p)).trans (Nat.sub_le _ _)
         have hdiv_le := Nat.div_le_div_right (c := c) hdist_le; split_ifs <;> omega)
      | omega

end Papers.arxiv_2409_14559

end
