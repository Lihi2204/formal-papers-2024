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

public import Papers.arxiv_2409_14559.PackedPrimitives
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Computability.WordRAM.Realization.While
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.ValidProg
import Mathlib.Tactic.Linarith

/-!
# Dyadic Arithmetic-Progression Cover Buffer: Core Invariant & Slot Primitives (`arXiv:2409.14559`)

This module defines the shared `O(log n)`-slot dyadic arithmetic-progression buffer invariant
(`APBufInv`) and its single-slot Word RAM primitives (`advanceBucketProg`, `mergeSlotAPProg`,
`insertAPSlotProg`), used across the linear-time fallback, short-cover scanning, and both periodic
and aperiodic long-cover branches in Section 3 of `arXiv:2409.14559`.

## Main definitions

* `Papers.arxiv_2409_14559.IsCanonicalAP`: canonicality predicate for a single `ArithProg`.
* `Papers.arxiv_2409_14559.readAPSlot`, `APBufInv`: invariant asserting that the `slots` 3-word
  slots at `apBuf` store exact canonical APs for `coverLengths T ∩ [2^k, 2^(k+1)) ∩ [1 .. upTo]`.
* `Papers.arxiv_2409_14559.advanceBucketProg`: advances `(k, 2^k)` until `ℓ < 2^(k+1)`.
* `Papers.arxiv_2409_14559.mergeSlotAPProg`, `insertAPSlotProg`: merges a sub-AP or single cover
  length `ℓ` into slot `k`.

## Main results

* `Papers.arxiv_2409_14559.coverLengths_dyadic_ap`: each dyadic slice `coverLengths T ∩
  [2^k, 2^(k+1))` is a single canonical `ArithProg`.
* `Papers.arxiv_2409_14559.merge_canonical_ap_slice`: 3-case merge rule preserves canonicality
  and exactness on any dyadic slice.
* `Papers.arxiv_2409_14559.realizes_advanceBucketProg`, `realizes_mergeSlotAPProg`,
  `realizes_insertAPSlotProg`: uniform `Realizes .exact` certificates.
-/

public section

namespace Papers.arxiv_2409_14559

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open scoped Cslib.WordRAM
open Cslib.DataStructure
open Cslib.DataStructure.Memory

/-! ## Canonical Dyadic Cover AP Invariant -/

/-- Cardinality of `ap.toFinset` equals `ap.count` whenever `0 < ap.step`. -/
theorem ArithProg.card_toFinset {ap : ArithProg} (hstep : 0 < ap.step) :
    ap.toFinset.card = ap.count :=
  ArithProg.card_toFinset_eq_count (fun _ ↦ hstep)

/-- Canonicality predicate for a single `ArithProg`: empty APs have `(0, 0, 0)`, singletons have
`step = 0`, and progressions of length `≥ 2` have `0 < step`. -/
@[expose] def IsCanonicalAP (ap : ArithProg) : Prop :=
  (ap.count = 0 → ap.start = 0 ∧ ap.step = 0) ∧
  (ap.count = 1 → ap.step = 0) ∧
  (2 ≤ ap.count → 0 < ap.step)

theorem isCanonicalAP_zero : IsCanonicalAP ⟨0, 0, 0⟩ := by
  simp [IsCanonicalAP]

theorem isCanonicalAP_singleton (a : ℕ) : IsCanonicalAP ⟨a, 0, 1⟩ := by
  simp [IsCanonicalAP]

theorem isCanonicalAP_of_pos_step {a d c : ℕ} (hc : 2 ≤ c) (hd : 0 < d) :
    IsCanonicalAP ⟨a, d, c⟩ := by
  unfold IsCanonicalAP; dsimp only; exact ⟨fun h ↦ by omega, fun h ↦ by omega, fun _ ↦ hd⟩

/-- Pure 3-case merge of two canonical arithmetic progressions in the same dyadic bucket. -/
@[expose] def mergeCanonicalAP (cur add : ArithProg) : ArithProg :=
  if add.count = 0 then cur
  else if cur.count = 0 then add
  else if cur.count = 1 then ⟨cur.start, add.start - cur.start, 1 + add.count⟩
  else ⟨cur.start, cur.step, cur.count + add.count⟩

theorem mergeCanonicalAP_right_zero (cur : ArithProg) {add : ArithProg} (h : add.count = 0) :
    mergeCanonicalAP cur add = cur := by
  simp [mergeCanonicalAP, h]

theorem mergeCanonicalAP_left_zero {cur add : ArithProg} (hadd : add.count ≠ 0)
    (hcur : cur.count = 0) : mergeCanonicalAP cur add = add := by
  simp [mergeCanonicalAP, hadd, hcur]

theorem mergeCanonicalAP_count (cur add : ArithProg) :
    (mergeCanonicalAP cur add).count = cur.count + add.count := by
  unfold mergeCanonicalAP; split_ifs <;> simp <;> omega

theorem mergeCanonicalAP_start_of_count_pos {cur add : ArithProg} (hcur : 0 < cur.count) :
    (mergeCanonicalAP cur add).start = cur.start := by
  unfold mergeCanonicalAP
  split_ifs <;> first | rfl | omega

theorem mergeCanonicalAP_start_of_count_zero {cur add : ArithProg} (hcur : cur.count = 0)
    (hadd : add.count ≠ 0) : (mergeCanonicalAP cur add).start = add.start := by
  rw [mergeCanonicalAP_left_zero hadd hcur]

/-- Every dyadic slice `coverLengths T ∩ [2^k, 2^(k+1))` is represented by a single canonical
`ArithProg`. -/
theorem coverLengths_dyadic_ap {α : Type*} [DecidableEq α] (T : List α) (k : ℕ) :
    ∃ ap : ArithProg,
      ap.toFinset = (coverLengths T).filter (fun ℓ ↦ 2 ^ k ≤ ℓ ∧ ℓ < 2 ^ (k + 1)) ∧
      IsCanonicalAP ap := by
  set d := 2 ^ k
  have hd : 0 < d := Nat.two_pow_pos k
  obtain ⟨ap, hap_eq, hstep_pos, _⟩ := borders_dyadic_arithProg T hd
  have hpow2 : 2 ^ (k + 1) = 2 * d := by rw [Nat.pow_succ, Nat.mul_comm]
  -- Trim `2 * d` if it is the last element of `ap`.
  have htrim : ∃ ap' : ArithProg,
      ap'.toFinset = (Finset.Icc d (min (2 * d - 1) T.length)).filter
        (fun ℓ ↦ IsBorder (T.take ℓ) T) ∧
      (2 ≤ ap'.count → 0 < ap'.step) := by
    by_cases h2d : 2 * d ≤ T.length ∧ IsBorder (T.take (2 * d)) T
    · have h2d_mem : 2 * d ∈ ap.toFinset := by
        rw [hap_eq, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by omega, by omega⟩, h2d.2⟩
      obtain ⟨i0, hi0, hval0⟩ := ArithProg.mem_toFinset.mp h2d_mem
      have hcnt_pos : 0 < ap.count := by omega
      have hmax_le : ap.start + (ap.count - 1) * ap.step ≤ 2 * d := by
        have hm : ap.start + (ap.count - 1) * ap.step ∈ ap.toFinset :=
          ArithProg.mem_toFinset.mpr ⟨ap.count - 1, by omega, rfl⟩
        rw [hap_eq, Finset.mem_filter, Finset.mem_Icc] at hm
        omega
      refine ⟨⟨ap.start, ap.step, ap.count - 1⟩, ?_, fun h ↦ hstep_pos (by dsimp only at h; omega)⟩
      ext x
      rw [ArithProg.mem_toFinset, Finset.mem_filter, Finset.mem_Icc]
      dsimp only
      constructor
      · rintro ⟨i, hi, rfl⟩
        have hstep1 : 0 < ap.step := hstep_pos (by omega)
        have hmem : ap.start + i * ap.step ∈ ap.toFinset :=
          ArithProg.mem_toFinset.mpr ⟨i, by omega, rfl⟩
        rw [hap_eq, Finset.mem_filter, Finset.mem_Icc] at hmem
        have hmul : i * ap.step < (ap.count - 1) * ap.step :=
          Nat.mul_lt_mul_of_pos_right hi hstep1
        exact ⟨⟨hmem.1.1, by omega⟩, hmem.2⟩
      · rintro ⟨⟨hx1, hx2⟩, hbd⟩
        have hmem : x ∈ ap.toFinset := by
          rw [hap_eq, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨hx1, by omega⟩, hbd⟩
        obtain ⟨i, hi, rfl⟩ := ArithProg.mem_toFinset.mp hmem
        have hi_lt : i < ap.count - 1 := by
          by_contra hge
          have heqi : i = ap.count - 1 := by omega
          subst heqi
          by_cases h1 : ap.count = 1
          · have hi0_eq : i0 = 0 := by omega
            subst hi0_eq; simp at hval0; omega
          · have hstep1 : 0 < ap.step := hstep_pos (by omega)
            have hle : i0 * ap.step ≤ (ap.count - 1) * ap.step :=
              Nat.mul_le_mul_right _ (by omega)
            omega
        exact ⟨i, hi_lt, rfl⟩
    · refine ⟨ap, ?_, hstep_pos⟩
      ext x
      rw [hap_eq, Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hbd⟩
        have hne : x ≠ 2 * d := by intro rfl; exact h2d ⟨by omega, hbd⟩
        exact ⟨⟨h1, by omega⟩, hbd⟩
      · rintro ⟨⟨h1, h2⟩, hbd⟩
        exact ⟨⟨h1, by omega⟩, hbd⟩
  obtain ⟨ap', hap'_eq, hstep'_pos⟩ := htrim
  -- Downward closure of covers within `ap'`.
  have hdown : ∀ {i j : ℕ}, i ≤ j → j < ap'.count →
      IsCover (T.take (ap'.start + j * ap'.step)) T →
      IsCover (T.take (ap'.start + i * ap'.step)) T := by
    intro i j hij hj hcovj
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact hcovj
    · have hmi : ap'.start + i * ap'.step ∈ ap'.toFinset :=
        ArithProg.mem_toFinset.mpr ⟨i, by omega, rfl⟩
      have hmj : ap'.start + j * ap'.step ∈ ap'.toFinset :=
        ArithProg.mem_toFinset.mpr ⟨j, hj, rfl⟩
      rw [hap'_eq, Finset.mem_filter, Finset.mem_Icc] at hmi hmj
      have hle_ij : ap'.start + i * ap'.step ≤ ap'.start + j * ap'.step := by
        have := Nat.mul_le_mul_right ap'.step hij; omega
      set Bi := T.take (ap'.start + i * ap'.step)
      set Bj := T.take (ap'.start + j * ap'.step)
      have hBi_len : Bi.length = ap'.start + i * ap'.step := List.length_take_of_le (by omega)
      have hBj_len : Bj.length = ap'.start + j * ap'.step := List.length_take_of_le (by omega)
      have hBi_suf_Bj : Bi <:+ Bj := by
        have hs1 : Bi <:+ T := hmi.2.2
        have hs2 : Bj <:+ T := hmj.2.2
        rw [List.suffix_iff_eq_drop] at hs1 hs2 ⊢
        rw [hBi_len] at hs1
        rw [hBj_len] at hs2
        rw [hBi_len, hBj_len, hs2, List.drop_drop,
          show T.length - (ap'.start + j * ap'.step) +
            (ap'.start + j * ap'.step - (ap'.start + i * ap'.step)) =
            T.length - (ap'.start + i * ap'.step) by omega, ← hs1]
      have hBi_pref_Bj : Bi <+: Bj := by
        rw [List.prefix_iff_eq_take, hBi_len, List.take_take, Nat.min_eq_left hle_ij]
      have hBi_cov_Bj : IsCover Bi Bj := by
        refine ⟨by omega, fun pos hpos ↦ ?_⟩
        by_cases h1 : pos < Bi.length
        · exact ⟨0, occursAt_zero_iff.mpr hBi_pref_Bj, Nat.zero_le _, by omega⟩
        · exact ⟨Bj.length - Bi.length, (occursAt_sub_iff (by omega)).mpr hBi_suf_Bj,
            by omega, by omega⟩
      exact hBi_cov_Bj.trans hcovj
  set good := (Finset.range ap'.count).filter
    fun i ↦ IsCover (T.take (ap'.start + i * ap'.step)) T
  have hgood_eq : good = Finset.range good.card := by
    apply Finset.eq_of_subset_of_card_le _ (by simp)
    intro i hi
    rw [Finset.mem_range]
    have hsub : Finset.range (i + 1) ⊆ good := by
      intro u hu
      rw [Finset.mem_range] at hu
      simp only [good, Finset.mem_filter, Finset.mem_range] at hi ⊢
      exact ⟨by omega, hdown (by omega) hi.1 hi.2⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_range] at hle
    omega
  have hgood_le : good.card ≤ ap'.count := by
    have := Finset.card_filter_le (Finset.range ap'.count)
      (fun i ↦ IsCover (T.take (ap'.start + i * ap'.step)) T)
    rwa [Finset.card_range] at this
  let out : ArithProg :=
    if good.card = 0 then ⟨0, 0, 0⟩
    else if good.card = 1 then ⟨ap'.start, 0, 1⟩
    else ⟨ap'.start, ap'.step, good.card⟩
  refine ⟨out, ?_, ?_⟩
  · ext x
    rw [Finset.mem_filter, mem_coverLengths, hpow2]
    have hmem_raw : x ∈ ArithProg.toFinset ⟨ap'.start, ap'.step, good.card⟩ ↔
        (1 ≤ x ∧ x ≤ T.length ∧ IsCover (T.take x) T) ∧ d ≤ x ∧ x < 2 * d := by
      rw [ArithProg.mem_toFinset]
      dsimp only
      constructor
      · rintro ⟨i, hi, rfl⟩
        have hmg : i ∈ good := by rw [hgood_eq]; exact Finset.mem_range.mpr hi
        simp only [good, Finset.mem_filter, Finset.mem_range] at hmg
        have hma : ap'.start + i * ap'.step ∈ ap'.toFinset :=
          ArithProg.mem_toFinset.mpr ⟨i, hmg.1, rfl⟩
        rw [hap'_eq, Finset.mem_filter, Finset.mem_Icc] at hma
        exact ⟨⟨by omega, by omega, hmg.2⟩, hma.1.1, by omega⟩
      · rintro ⟨⟨hx1, hxT, hcov⟩, hxd, hx2d⟩
        have hbd : IsBorder (T.take x) T := hcov.isBorder (by omega)
        have hma : x ∈ ap'.toFinset := by
          rw [hap'_eq, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨hxd, by omega⟩, hbd⟩
        obtain ⟨i, hi, rfl⟩ := ArithProg.mem_toFinset.mp hma
        have hmg : i ∈ good := by
          simp only [good, Finset.mem_filter, Finset.mem_range]
          exact ⟨hi, hcov⟩
        rw [hgood_eq, Finset.mem_range] at hmg
        exact ⟨i, hmg, rfl⟩
    rw [← hmem_raw]
    dsimp only [out]
    split_ifs with h0 h1
    · simp [ArithProg.mem_toFinset, h0]
    · simp only [ArithProg.mem_toFinset, h1]
      constructor <;> (rintro ⟨i, hi, rfl⟩; exact ⟨0, by omega, by
        have : i = 0 := by omega
        subst this; simp⟩)
    · rfl
  · dsimp only [out, IsCanonicalAP]
    split_ifs with h0 h1
    · simp
    · simp
    · exact ⟨fun h ↦ by dsimp only at h; omega, fun h ↦ by dsimp only at h; omega,
        fun _ ↦ hstep'_pos (by omega)⟩

/-- Helper reading the `k`-th `ArithProg` stored at `apBuf + 3 * k`. -/
@[expose] def readAPSlot (mem : ℕ → ℕ) (apBuf k : ℕ) : ArithProg :=
  ⟨mem (apBuf + 3 * k), mem (apBuf + 3 * k + 1), mem (apBuf + 3 * k + 2)⟩

theorem readAPSlot_start (mem : ℕ → ℕ) (apBuf k : ℕ) :
    (readAPSlot mem apBuf k).start = mem (apBuf + 3 * k) := rfl

theorem readAPSlot_step (mem : ℕ → ℕ) (apBuf k : ℕ) :
    (readAPSlot mem apBuf k).step = mem (apBuf + 3 * k + 1) := rfl

theorem readAPSlot_count (mem : ℕ → ℕ) (apBuf k : ℕ) :
    (readAPSlot mem apBuf k).count = mem (apBuf + 3 * k + 2) := rfl

theorem readAPSlot_congr {mem₁ mem₂ : ℕ → ℕ} {apBuf k : ℕ}
    (h0 : mem₁ (apBuf + 3 * k) = mem₂ (apBuf + 3 * k))
    (h1 : mem₁ (apBuf + 3 * k + 1) = mem₂ (apBuf + 3 * k + 1))
    (h2 : mem₁ (apBuf + 3 * k + 2) = mem₂ (apBuf + 3 * k + 2)) :
    readAPSlot mem₁ apBuf k = readAPSlot mem₂ apBuf k := by
  unfold readAPSlot; rw [h0, h1, h2]

theorem readAPSlot_eq_mk_of_eq {mem : ℕ → ℕ} {apBuf k a d c : ℕ}
    (h0 : mem (apBuf + 3 * k) = a) (h1 : mem (apBuf + 3 * k + 1) = d)
    (h2 : mem (apBuf + 3 * k + 2) = c) : readAPSlot mem apBuf k = ⟨a, d, c⟩ := by
  unfold readAPSlot; rw [h0, h1, h2]

/-- Invariant for the `slots`-bucket dyadic AP accumulator at `apBuf`: slot `k < slots` holds a
canonical `ArithProg` whose set is `coverLengths T ∩ [2^k, 2^(k+1)) ∩ [1 .. upTo]`. -/
@[expose] def APBufInv (T : List ℕ) (apBuf slots upTo : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ k < slots,
    (readAPSlot mem apBuf k).toFinset =
      (coverLengths T).filter (fun ℓ ↦ 2 ^ k ≤ ℓ ∧ ℓ < 2 ^ (k + 1) ∧ ℓ ≤ upTo) ∧
    IsCanonicalAP (readAPSlot mem apBuf k)

/-- An all-zero buffer satisfies `APBufInv` at `upTo = 0`. -/
theorem apBufInv_zero (T : List ℕ) (apBuf slots : ℕ) (mem : ℕ → ℕ)
    (hzero : ∀ j < 3 * slots, mem (apBuf + j) = 0) :
    APBufInv T apBuf slots 0 mem := by
  intro k hk
  have h0 : mem (apBuf + 3 * k) = 0 := hzero (3 * k) (by omega)
  have h1 : mem (apBuf + 3 * k + 1) = 0 := by
    rw [Nat.add_assoc]; exact hzero (3 * k + 1) (by omega)
  have h2 : mem (apBuf + 3 * k + 2) = 0 := by
    rw [Nat.add_assoc]; exact hzero (3 * k + 2) (by omega)
  refine ⟨?_, ?_⟩
  · ext x
    simp only [readAPSlot, h0, h1, h2, ArithProg.mem_toFinset, Finset.mem_filter, mem_coverLengths]
    constructor
    · rintro ⟨i, hi, _⟩; omega
    · rintro ⟨⟨hx1, _, _⟩, _, _, hx0⟩; omega
  · simp [readAPSlot, IsCanonicalAP, h0, h1, h2]

/-- Pure AP merging step for one dyadic bucket: given a canonical AP `cur` representing the prefix
`S ∩ [1 .. lo]` of a dyadic slice `S = coverLengths T ∩ [2^k, 2^(k+1))` and a canonical AP `add`
representing `S ∩ (lo .. hi]`, `mergeCanonicalAP cur add` is a canonical AP for `S ∩ [1 .. hi]`. -/
theorem merge_canonical_ap_slice {T : List ℕ} {k lo hi : ℕ} {cur add : ArithProg}
    (hlo : lo ≤ hi)
    (hcur_eq : cur.toFinset =
      (coverLengths T).filter (fun ℓ ↦ 2 ^ k ≤ ℓ ∧ ℓ < 2 ^ (k + 1) ∧ ℓ ≤ lo))
    (hcur_can : IsCanonicalAP cur)
    (hadd_eq : add.toFinset =
      (coverLengths T).filter (fun ℓ ↦ 2 ^ k ≤ ℓ ∧ ℓ < 2 ^ (k + 1) ∧ lo < ℓ ∧ ℓ ≤ hi))
    (hadd_can : IsCanonicalAP add) :
    (mergeCanonicalAP cur add).toFinset =
      (coverLengths T).filter (fun ℓ ↦ 2 ^ k ≤ ℓ ∧ ℓ < 2 ^ (k + 1) ∧ ℓ ≤ hi) ∧
    IsCanonicalAP (mergeCanonicalAP cur add) := by
  obtain ⟨full, hfull_eq, hfull_can⟩ := coverLengths_dyadic_ap T k
  -- Any non-empty prefix of `full` shares `full.start`, `full.step` (when `count ≥ 2`), and count.
  have hprefix_of_canonical : ∀ (A : ArithProg) (cut : ℕ),
      A.toFinset = full.toFinset.filter (fun ℓ ↦ ℓ ≤ cut) →
      IsCanonicalAP A →
      ∀ (hpos : 0 < A.count),
        A.start = full.start ∧
        (2 ≤ A.count → A.step = full.step) ∧
        A.count ≤ full.count ∧
        (∀ i < A.count, A.start + i * A.step = full.start + i * full.step) := by
    intro A cut hAeq hAcan hApos
    have hcard : A.toFinset.card = A.count := ArithProg.card_toFinset_eq_count hAcan.2.2
    have hsub : A.toFinset ⊆ full.toFinset := by
      rw [hAeq]; exact Finset.filter_subset _ _
    have hfull_pos : 0 < full.count := by
      by_contra h0
      have h0' : full.count = 0 := by omega
      have hmem : A.start ∈ full.toFinset :=
        hsub (ArithProg.mem_toFinset.mpr ⟨0, hApos, by simp⟩)
      rw [ArithProg.mem_toFinset] at hmem
      obtain ⟨_, hi, _⟩ := hmem; omega
    have hcard_full : full.toFinset.card = full.count :=
      ArithProg.card_toFinset_eq_count hfull_can.2.2
    have hcnt_le : A.count ≤ full.count := by
      rw [← hcard, ← hcard_full]; exact Finset.card_le_card hsub
    have hA_min : A.start ∈ A.toFinset := ArithProg.mem_toFinset.mpr ⟨0, hApos, by simp⟩
    have hA_in_full : A.start ∈ full.toFinset := hsub hA_min
    obtain ⟨j0, hj0, hj0_eq⟩ := ArithProg.mem_toFinset.mp hA_in_full
    have hfull0_le : full.start ≤ A.start := by omega
    have hA_le_cut : A.start ≤ cut := by
      rw [hAeq, Finset.mem_filter] at hA_min; exact hA_min.2
    have hfull0_in_A : full.start ∈ A.toFinset := by
      rw [hAeq, Finset.mem_filter]
      exact ⟨ArithProg.mem_toFinset.mpr ⟨0, hfull_pos, by simp⟩, hfull0_le.trans hA_le_cut⟩
    obtain ⟨i0, _, hi0_eq⟩ := ArithProg.mem_toFinset.mp hfull0_in_A
    have hstart_eq : A.start = full.start := by omega
    have hstep_eq : 2 ≤ A.count → A.step = full.step := by
      intro hA2
      have hAstep_pos : 0 < A.step := hAcan.2.2 hA2
      have hfstep_pos : 0 < full.step := hfull_can.2.2 (by omega)
      have h1_in_A : A.start + A.step ∈ A.toFinset :=
        ArithProg.mem_toFinset.mpr ⟨1, by omega, by simp⟩
      have h1_in_full : A.start + A.step ∈ full.toFinset := hsub h1_in_A
      obtain ⟨j1, _, hj1_eq⟩ := ArithProg.mem_toFinset.mp h1_in_full
      have hj1_pos : 1 ≤ j1 := by
        by_contra hj0'; have : j1 = 0 := by omega
        subst this; simp [hstart_eq] at hj1_eq; omega
      have hstep_ge : full.step ≤ A.step := by
        have : 1 * full.step ≤ j1 * full.step := Nat.mul_le_mul_right _ hj1_pos
        omega
      have hf1_le : full.start + full.step ≤ cut := by
        rw [hAeq, Finset.mem_filter] at h1_in_A; omega
      have hf1_in_A : full.start + full.step ∈ A.toFinset := by
        rw [hAeq, Finset.mem_filter]
        exact ⟨ArithProg.mem_toFinset.mpr ⟨1, by omega, by simp⟩, hf1_le⟩
      obtain ⟨i1, _, hi1_eq⟩ := ArithProg.mem_toFinset.mp hf1_in_A
      have hi1_pos : 1 ≤ i1 := by
        by_contra hi0'; have : i1 = 0 := by omega
        subst this; simp [hstart_eq] at hi1_eq; omega
      have hstep_le : A.step ≤ full.step := by
        have : 1 * A.step ≤ i1 * A.step := Nat.mul_le_mul_right _ hi1_pos
        omega
      omega
    refine ⟨hstart_eq, hstep_eq, hcnt_le, fun i hi ↦ ?_⟩
    by_cases hA2 : 2 ≤ A.count
    · rw [hstart_eq, hstep_eq hA2]
    · have hi0 : i = 0 := by omega
      subst hi0; simp [hstart_eq]
  have hcur_filt : cur.toFinset = full.toFinset.filter (fun ℓ ↦ ℓ ≤ lo) := by
    ext x; rw [hcur_eq, Finset.mem_filter, hfull_eq, Finset.mem_filter, Finset.mem_filter]; tauto
  have hhi_filt : (coverLengths T).filter (fun ℓ ↦ 2 ^ k ≤ ℓ ∧ ℓ < 2 ^ (k + 1) ∧ ℓ ≤ hi) =
      cur.toFinset ∪ add.toFinset := by
    ext x
    simp only [Finset.mem_union, hcur_eq, hadd_eq, Finset.mem_filter]
    constructor
    · rintro ⟨hc, h1, h2, h3⟩
      by_cases hle : x ≤ lo
      · exact Or.inl ⟨hc, h1, h2, hle⟩
      · exact Or.inr ⟨hc, h1, h2, by omega, h3⟩
    · rintro (⟨hc, h1, h2, h3⟩ | ⟨hc, h1, h2, _, h3⟩)
      · exact ⟨hc, h1, h2, h3.trans hlo⟩
      · exact ⟨hc, h1, h2, h3⟩
  have hdisj : Disjoint cur.toFinset add.toFinset := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [hcur_eq, Finset.mem_filter] at hx1
    rw [hadd_eq, Finset.mem_filter] at hx2
    omega
  unfold mergeCanonicalAP
  split_ifs with ha0 hc0 hc1
  · -- `add.count = 0`
    have hadd_emp : add.toFinset = ∅ := by
      ext x; simp [ArithProg.mem_toFinset, ha0]
    rw [hhi_filt, hadd_emp, Finset.union_empty]
    exact ⟨rfl, hcur_can⟩
  · -- `cur.count = 0`, `add.count > 0`
    have hcur_emp : cur.toFinset = ∅ := by
      ext x; simp [ArithProg.mem_toFinset, hc0]
    rw [hhi_filt, hcur_emp, Finset.empty_union]
    exact ⟨rfl, hadd_can⟩
  · -- `cur.count = 1`, `add.count > 0`
    have hc_pos : 0 < cur.count := by omega
    have ha_pos : 0 < add.count := by omega
    obtain ⟨hcs, _, hcle, _⟩ := hprefix_of_canonical cur lo hcur_filt hcur_can hc_pos
    have hcard_add : add.toFinset.card = add.count :=
      ArithProg.card_toFinset_eq_count hadd_can.2.2
    have hcard_union : (cur.toFinset ∪ add.toFinset).card = 1 + add.count := by
      rw [Finset.card_union_of_disjoint hdisj, hcard_add,
        ArithProg.toFinset_eq_singleton_of_count_one hc1, Finset.card_singleton]
    have hunion_sub : cur.toFinset ∪ add.toFinset ⊆ full.toFinset := by
      rw [← hhi_filt]
      intro x hx; rw [hfull_eq, Finset.mem_filter]; rw [Finset.mem_filter] at hx; tauto
    have hf_ge2 : 2 ≤ full.count := by
      have hcard_le := Finset.card_le_card hunion_sub
      rw [hcard_union] at hcard_le
      by_contra hlt
      have hf1 : full.toFinset.card ≤ 1 := by
        have := Finset.card_image_le (f := fun i ↦ full.start + i * full.step)
          (s := Finset.range full.count)
        rw [Finset.card_range] at this
        exact this.trans (by omega)
      omega
    have hf_step_pos : 0 < full.step := hfull_can.2.2 hf_ge2
    have hunion_eq_full : cur.toFinset ∪ add.toFinset =
        (ArithProg.mk full.start full.step (1 + add.count)).toFinset := by
      apply Finset.eq_of_subset_of_card_le _ (by
        rw [hcard_union, ArithProg.card_toFinset (ap := ⟨full.start, full.step, 1 + add.count⟩)
          hf_step_pos])
      intro x hx
      have hxf : x ∈ full.toFinset := hunion_sub hx
      obtain ⟨j, hj, rfl⟩ := ArithProg.mem_toFinset.mp hxf
      rw [ArithProg.mem_toFinset]
      refine ⟨j, ?_, rfl⟩
      by_contra hge
      have hsub_j : (ArithProg.mk full.start full.step (j + 1)).toFinset ⊆
          cur.toFinset ∪ add.toFinset := by
        intro y hy
        obtain ⟨u, hu, rfl⟩ := ArithProg.mem_toFinset.mp hy
        dsimp only at hu
        rw [← hhi_filt, Finset.mem_filter]
        have hyf : full.start + u * full.step ∈ full.toFinset :=
          ArithProg.mem_toFinset.mpr ⟨u, by omega, rfl⟩
        rw [hfull_eq, Finset.mem_filter] at hyf
        rw [← hhi_filt, Finset.mem_filter] at hx
        have hle_y : full.start + u * full.step ≤ full.start + j * full.step := by
          have := Nat.mul_le_mul_right full.step (show u ≤ j by omega); omega
        exact ⟨hyf.1, hyf.2.1, hyf.2.2, hle_y.trans hx.2.2.2⟩
      have hc_le := Finset.card_le_card hsub_j
      rw [ArithProg.card_toFinset (ap := ⟨full.start, full.step, j + 1⟩) hf_step_pos,
        hcard_union] at hc_le
      dsimp only at hc_le hge; omega
    have hadd_start : add.start = full.start + full.step := by
      have ha_in : add.start ∈ add.toFinset := ArithProg.mem_toFinset.mpr ⟨0, ha_pos, by simp⟩
      have ha_in_f : add.start ∈ full.toFinset := hunion_sub (Finset.mem_union_right _ ha_in)
      obtain ⟨j, _, hj_eq⟩ := ArithProg.mem_toFinset.mp ha_in_f
      have hj1 : 1 ≤ j := by
        by_contra h0; have : j = 0 := by omega
        subst this
        have hmem_c : full.start ∈ cur.toFinset := by
          rw [← hcs]; exact ArithProg.mem_toFinset.mpr ⟨0, hc_pos, by simp⟩
        rw [Nat.zero_mul, Nat.add_zero] at hj_eq
        rw [← hj_eq] at hmem_c
        exact Finset.disjoint_left.mp hdisj hmem_c ha_in
      have hf1_in : full.start + full.step ∈ cur.toFinset ∪ add.toFinset := by
        rw [hunion_eq_full, ArithProg.mem_toFinset]
        exact ⟨1, by dsimp only; omega, by simp⟩
      have hf1_not_c : full.start + full.step ∉ cur.toFinset := by
        intro hmc
        rw [ArithProg.mem_toFinset] at hmc
        obtain ⟨i, hi, heqi⟩ := hmc
        have : i = 0 := by omega
        subst this; simp [hcs] at heqi; omega
      have hf1_in_a : full.start + full.step ∈ add.toFinset := by
        rcases Finset.mem_union.mp hf1_in with h | h
        · exact absurd h hf1_not_c
        · exact h
      obtain ⟨i, _, hi_eq⟩ := ArithProg.mem_toFinset.mp hf1_in_a
      have hge1 : full.start + full.step ≤ add.start := by
        have : 1 * full.step ≤ j * full.step := Nat.mul_le_mul_right _ hj1
        omega
      omega
    have hstep_eq : add.start - cur.start = full.step := by omega
    rw [hhi_filt, hunion_eq_full, hstep_eq, hcs]
    exact ⟨rfl, ⟨fun h ↦ by dsimp only at h; omega, fun h ↦ by dsimp only at h; omega,
      fun _ ↦ hf_step_pos⟩⟩
  · -- `2 ≤ cur.count`, `add.count > 0`
    have hc2 : 2 ≤ cur.count := by omega
    have ha_pos : 0 < add.count := by omega
    obtain ⟨hcs, hcstep, hcle, _⟩ := hprefix_of_canonical cur lo hcur_filt hcur_can (by omega)
    have hstep_eq : cur.step = full.step := hcstep hc2
    have hf_step_pos : 0 < full.step := by rw [← hstep_eq]; exact hcur_can.2.2 hc2
    have hcard_cur : cur.toFinset.card = cur.count := ArithProg.card_toFinset (hcur_can.2.2 hc2)
    have hcard_add : add.toFinset.card = add.count :=
      ArithProg.card_toFinset_eq_count hadd_can.2.2
    have hcard_union : (cur.toFinset ∪ add.toFinset).card = cur.count + add.count := by
      rw [Finset.card_union_of_disjoint hdisj, hcard_cur, hcard_add]
    have hunion_sub : cur.toFinset ∪ add.toFinset ⊆ full.toFinset := by
      rw [← hhi_filt]
      intro x hx; rw [hfull_eq, Finset.mem_filter]; rw [Finset.mem_filter] at hx; tauto
    have hunion_eq_full : cur.toFinset ∪ add.toFinset =
        (ArithProg.mk full.start full.step (cur.count + add.count)).toFinset := by
      apply Finset.eq_of_subset_of_card_le _ (by
        rw [hcard_union,
          ArithProg.card_toFinset (ap := ⟨full.start, full.step, cur.count + add.count⟩)
            hf_step_pos])
      intro x hx
      have hxf : x ∈ full.toFinset := hunion_sub hx
      obtain ⟨j, hj, rfl⟩ := ArithProg.mem_toFinset.mp hxf
      rw [ArithProg.mem_toFinset]
      refine ⟨j, ?_, rfl⟩
      by_contra hge
      have hsub_j : (ArithProg.mk full.start full.step (j + 1)).toFinset ⊆
          cur.toFinset ∪ add.toFinset := by
        intro y hy
        obtain ⟨u, hu, rfl⟩ := ArithProg.mem_toFinset.mp hy
        dsimp only at hu
        rw [← hhi_filt, Finset.mem_filter]
        have hyf : full.start + u * full.step ∈ full.toFinset :=
          ArithProg.mem_toFinset.mpr ⟨u, by omega, rfl⟩
        rw [hfull_eq, Finset.mem_filter] at hyf
        rw [← hhi_filt, Finset.mem_filter] at hx
        have hle_y : full.start + u * full.step ≤ full.start + j * full.step := by
          have := Nat.mul_le_mul_right full.step (show u ≤ j by omega); omega
        exact ⟨hyf.1, hyf.2.1, hyf.2.2, hle_y.trans hx.2.2.2⟩
      have hc_le := Finset.card_le_card hsub_j
      rw [ArithProg.card_toFinset (ap := ⟨full.start, full.step, j + 1⟩) hf_step_pos,
        hcard_union] at hc_le
      dsimp only at hc_le hge; omega
    rw [hhi_filt, hunion_eq_full, hcs, hstep_eq]
    exact ⟨rfl, ⟨fun h ↦ by dsimp only at h; omega, fun h ↦ by dsimp only at h; omega,
      fun _ ↦ hf_step_pos⟩⟩

/-! ## Bucket-Pointer Advance Subroutine (`advanceBucketProg`) -/

/-- Advances `(k, 2^k)` until `ℓ < 2^(k+1)` using a word-comparable `boundedWhile` guard
`st.2 < ℓ / 2 + 1` (equivalent to `2 * st.2 ≤ ℓ`). -/
@[expose] def advanceBucketProg (d : (ℕ × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) :=
  let ((ℓ, logn), (k, pow2)) := d
  let half1 := ℓ / 2 + 1
  boundedWhile (fun (half1, _) (st : ℕ × ℕ) ↦ st.2 < half1)
    (fun (_, st) ↦ pure (st.1 + 1, 2 * st.2)) (half1, logn) (logn + 1) (k, pow2)

private theorem advanceBucketLoop_spec (s : Memory.State) (ℓ logn steps k pow2 : ℕ)
    (hpow : pow2 = 2 ^ k) (h1 : 2 ^ k ≤ ℓ)
    (hrem : Nat.log 2 ℓ - k ≤ steps) :
    let p := boundedWhile (fun (half1, _) (st : ℕ × ℕ) ↦ st.2 < half1)
      (fun (_, st) ↦ pure (st.1 + 1, 2 * st.2)) (ℓ / 2 + 1, logn) steps (k, pow2)
    (Memory.spec 0).clientResult s p = (Nat.log 2 ℓ, 2 ^ Nat.log 2 ℓ) ∧
    (Memory.spec 0).clientState s p = s ∧
    memoryCost p s = 0 ∧
    whileWork (fun (half1, _) (st : ℕ × ℕ) ↦ st.2 < half1)
      (fun (_, st) ↦ pure (st.1 + 1, 2 * st.2)) (fun _ _ ↦ 0) (ℓ / 2 + 1, logn) steps
      (k, pow2) s = Nat.log 2 ℓ - k := by
  have hcp : ∀ {α : Type} (y : α), (Memory.spec 0).clientState s (pure y) = s := fun _ ↦ rfl
  have hcr : ∀ {α : Type} (y : α), (Memory.spec 0).clientResult s (pure y) = y := fun _ ↦ rfl
  have hℓpos : 0 < ℓ := lt_of_lt_of_le (Nat.two_pow_pos k) h1
  have hk_le : k ≤ Nat.log 2 ℓ :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr h1
  induction steps generalizing k pow2 with
  | zero =>
    have hkeq : k = Nat.log 2 ℓ := by omega
    subst hkeq; subst hpow
    simp only [boundedWhile, whileWork, memoryCost_pure, hcp, hcr, Nat.sub_self, and_self]
  | succ steps ih =>
    subst hpow
    by_cases hgd : 2 ^ k < ℓ / 2 + 1
    · have h2k1 : 2 ^ (k + 1) ≤ ℓ := by rw [Nat.pow_succ, Nat.mul_comm]; omega
      have hk1_le : k + 1 ≤ Nat.log 2 ℓ :=
        (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr h2k1
      have hsub := ih (k + 1) (2 * 2 ^ k) (by rw [Nat.pow_succ, Nat.mul_comm]) h2k1 (by omega)
        hk1_le
      simp only [boundedWhile, hgd, ↓reduceIte, StateTransitionSpec.clientResult_bind,
        hcp, hcr, whileWork]
      refine ⟨hsub.1, hsub.2.1, ?_, ?_⟩
      · rw [memoryCost_bind', memoryCost_pure, Nat.zero_add]
        exact hsub.2.2.1
      · rw [hsub.2.2.2]; omega
    · have hlt : ℓ < 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]; omega
      have hlog_lt : Nat.log 2 ℓ < k + 1 :=
        (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega)).mpr hlt
      have hkeq : k = Nat.log 2 ℓ := by omega
      subst hkeq
      simp only [boundedWhile, hgd, ↓reduceIte, whileWork, memoryCost_pure, hcp, hcr,
        Nat.sub_self, and_self]

theorem clientResult_advanceBucketProg {ℓ logn k : ℕ} (s : Memory.State)
    (h1 : 2 ^ k ≤ ℓ) (hlog : Nat.log 2 ℓ ≤ logn) :
    (Memory.spec 0).clientResult s (advanceBucketProg ((ℓ, logn), (k, 2 ^ k))) =
      (Nat.log 2 ℓ, 2 ^ Nat.log 2 ℓ) :=
  (advanceBucketLoop_spec s ℓ logn (logn + 1) k (2 ^ k) rfl h1 (by omega)).1

theorem clientState_advanceBucketProg {ℓ logn k : ℕ} (s : Memory.State)
    (h1 : 2 ^ k ≤ ℓ) (hlog : Nat.log 2 ℓ ≤ logn) :
    (Memory.spec 0).clientState s (advanceBucketProg ((ℓ, logn), (k, 2 ^ k))) = s :=
  (advanceBucketLoop_spec s ℓ logn (logn + 1) k (2 ^ k) rfl h1 (by omega)).2.1

theorem memoryCost_advanceBucketProg {ℓ logn k : ℕ} (s : Memory.State)
    (h1 : 2 ^ k ≤ ℓ) (hlog : Nat.log 2 ℓ ≤ logn) :
    memoryCost (advanceBucketProg ((ℓ, logn), (k, 2 ^ k))) s = 0 :=
  (advanceBucketLoop_spec s ℓ logn (logn + 1) k (2 ^ k) rfl h1 (by omega)).2.2.1

theorem validHistory_advanceBucketProg (w : ℕ) (d : (ℕ × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (advanceBucketProg d)) := by
  rcases d with ⟨⟨ℓ, logn⟩, ⟨k, pow2⟩⟩
  unfold advanceBucketProg
  exact validHistory_boundedWhile_inv (fun _ ↦ True) _ _ _ (fun _ _ _ _ ↦ validHistory_pure w _ _)
    (logn + 1) (k, pow2) trivial

/-- Uniform `Realizes .exact` certificate for `advanceBucketProg` (`work = Nat.log 2 ℓ - k`). -/
theorem realizes_advanceBucketProg :
    Realizes .exact advanceBucketProg
      (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ ↦
        let ((ℓ, logn), (k, pow2)) := d
        2 ≤ w ∧ pow2 = 2 ^ k ∧ 2 ^ k ≤ ℓ ∧ Nat.log 2 ℓ ≤ logn ∧ Fits w (2 * ℓ + 1) ∧
        Fits w (logn + 2))
      (fun d _ ↦ Nat.log 2 d.1.1 - d.2.1) := by
  unfold advanceBucketProg
  realize
  all_goals
    try (
      rcases d with ⟨⟨ℓ, logn⟩, ⟨k, pow2⟩⟩
      rcases h with ⟨hw2, hpow, h1, hlog, hfitℓ, hfitLog⟩
      try dsimp only
      have h4 : 4 ≤ 2 ^ w :=
        le_trans (show 4 = 2 ^ 2 by decide).le (Nat.pow_le_pow_right (by decide) hw2)
      first
        | omega
        | exact (show Fits w _ by unfold Fits; omega)
        | exact hfitℓ.of_le (by omega))
  · rcases d with ⟨⟨ℓ, logn⟩, ⟨k, pow2⟩⟩
    rcases h with ⟨hw2, hpow, h1, hlog, hfitℓ, hfitLog⟩
    have h4 : 4 ≤ 2 ^ w :=
      le_trans (show 4 = 2 ^ 2 by decide).le (Nat.pow_le_pow_right (by decide) hw2)
    apply whileSafe_of_measure (δ := ℕ × ℕ) (σ := ℕ × ℕ)
      (guard := fun p st ↦ st.2 < p.1)
      (body := fun (_, st) ↦ pure (st.1 + 1, 2 * st.2))
      (I := fun (st : ℕ × ℕ) _ ↦ st.2 = 2 ^ st.1 ∧ 2 ^ st.1 ≤ ℓ ∧ st.1 ≤ logn)
      (rank := fun (st : ℕ × ℕ) _ ↦ logn + 1 - st.1)
    · intro st _ hI hr; omega
    · intro st s' hI hgd _
      dsimp only at hgd
      have h2s : 2 ^ (st.1 + 1) ≤ ℓ := by rw [Nat.pow_succ, Nat.mul_comm, ← hI.1]; omega
      have hℓpos : 0 < ℓ := lt_of_lt_of_le (Nat.two_pow_pos st.1) hI.2.1
      have hs1 : st.1 + 1 ≤ Nat.log 2 ℓ :=
        (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr h2s
      refine ⟨?_, ?_, ?_⟩
      · dsimp only
        repeat' first
          | apply And.intro
          | exact (show Fits w _ by unfold Fits; omega)
          | exact hfitLog.of_le (by omega)
          | exact hfitℓ.of_le (by omega)
      · change 2 * st.2 = 2 ^ (st.1 + 1) ∧ 2 ^ (st.1 + 1) ≤ ℓ ∧ st.1 + 1 ≤ logn
        exact ⟨by rw [Nat.pow_succ, Nat.mul_comm, hI.1], h2s, by omega⟩
      · change logn + 1 - (st.1 + 1) < logn + 1 - st.1; omega
    · refine ⟨hpow, h1, ?_⟩
      dsimp only
      have hℓpos : 0 < ℓ := lt_of_lt_of_le (Nat.two_pow_pos k) h1
      have := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr h1
      omega
    · dsimp only; omega
  · rcases d with ⟨⟨ℓ, logn⟩, ⟨k, pow2⟩⟩
    rcases h with ⟨_, hpow, h1, hlog, _, _⟩
    dsimp only
    rw [(advanceBucketLoop_spec s ℓ logn (logn + 1) k pow2 hpow h1 (by omega)).2.2.2]

/-! ## Single-Slot Merge Program (`mergeSlotAPProg`) -/

/-- Merges a sub-AP `(subStart, subStep, subCnt)` into slot `k` of `apBuf`. -/
@[expose] def mergeSlotAPProg (d : (ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) : Memory.Prog Unit :=
  let ((apBuf, k), ((subStart, subStep), subCnt)) := d
  if subCnt = 0 then
    pure ()
  else do
    let base := apBuf + 3 * k
    let cnt ← Memory.read (base + 2)
    if cnt = 0 then do
      Memory.write base subStart
      Memory.write (base + 1) subStep
      Memory.write (base + 2) subCnt
    else if cnt = 1 then do
      let st ← Memory.read base
      Memory.write (base + 1) (subStart - st)
      Memory.write (base + 2) (1 + subCnt)
    else
      Memory.write (base + 2) (cnt + subCnt)

/-- Inserts one single cover length `ℓ` into slot `k` of `apBuf`. -/
@[expose] def insertAPSlotProg (d : (ℕ × ℕ) × ℕ) : Memory.Prog Unit :=
  mergeSlotAPProg (d.1, ((d.2, 0), 1))

theorem memoryCost_mergeSlotAPProg_le (d : (ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) (s : Memory.State) :
    memoryCost (mergeSlotAPProg d) s ≤ 5 := by
  rcases d with ⟨⟨apBuf, k⟩, ⟨⟨subStart, subStep⟩, subCnt⟩⟩
  unfold mergeSlotAPProg
  dsimp only
  split_ifs
  · simp [memoryCost_pure]
  · rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read]
    split_ifs <;> simp [memoryCost_bind', memoryCost_read, memoryCost_write]

theorem validHistory_mergeSlotAPProg {w apBuf k subStart subStep subCnt : ℕ} {s : Memory.State}
    (hfront : apBuf + 3 * k + 3 ≤ s.frontier)
    (hfitStart : Fits w subStart) (hfitStep : Fits w subStep)
    (hfitCnt : Fits w (s.mem (apBuf + 3 * k + 2) + subCnt)) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s
        (mergeSlotAPProg ((apBuf, k), ((subStart, subStep), subCnt)))) := by
  unfold mergeSlotAPProg
  dsimp only
  split_ifs
  · exact validHistory_pure w s ()
  · refine validHistory_read_bind (by omega) ?_
    split_ifs with h0 h1
    · exact validHistory_write_bind (by omega) hfitStart
        (validHistory_write_bind (by dsimp only; omega) hfitStep
          (validHistory_write (by dsimp only; omega) (hfitCnt.of_le (by omega))))
    · refine validHistory_read_bind (by omega) ?_
      exact validHistory_write_bind (by omega) (hfitStart.of_le (Nat.sub_le _ _))
        (validHistory_write (by dsimp only; omega) (hfitCnt.of_le (by omega)))
    · exact validHistory_write (by omega) hfitCnt

theorem mergeSlotAPProg_state_spec {apBuf k subStart subStep subCnt : ℕ} {s : Memory.State} :
    let s' := (Memory.spec 0).clientState s
      (mergeSlotAPProg ((apBuf, k), ((subStart, subStep), subCnt)))
    s'.frontier = s.frontier ∧
    (∀ a, a < apBuf + 3 * k ∨ apBuf + 3 * k + 3 ≤ a → s'.mem a = s.mem a) ∧
    readAPSlot s'.mem apBuf k =
      mergeCanonicalAP (readAPSlot s.mem apBuf k) ⟨subStart, subStep, subCnt⟩ := by
  dsimp only
  unfold mergeSlotAPProg mergeCanonicalAP
  dsimp only
  by_cases h0 : subCnt = 0
  · simp only [h0, ↓reduceIte]
    exact ⟨rfl, fun _ _ ↦ rfl, rfl⟩
  · simp only [h0, ↓reduceIte]
    rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read]
    have hcnt_eq : (readAPSlot s.mem apBuf k).count = s.mem (apBuf + 3 * k + 2) := rfl
    by_cases hc0 : s.mem (apBuf + 3 * k + 2) = 0
    · simp only [hc0, hcnt_eq, ↓reduceIte]
      rw [StateTransitionSpec.clientState_bind, clientState_write,
        StateTransitionSpec.clientState_bind, clientState_write, clientState_write]
      refine ⟨rfl, fun a ha ↦ ?_, ?_⟩
      · dsimp only
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]
      · unfold readAPSlot; dsimp only; simp
    · by_cases hc1 : s.mem (apBuf + 3 * k + 2) = 1
      · simp only [hc1, hcnt_eq, Nat.one_ne_zero, ↓reduceIte]
        rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read,
          StateTransitionSpec.clientState_bind, clientState_write, clientState_write]
        refine ⟨rfl, fun a ha ↦ ?_, ?_⟩
        · dsimp only
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        · unfold readAPSlot; dsimp only; simp
      · simp only [hc0, hc1, hcnt_eq, ↓reduceIte]
        rw [clientState_write]
        refine ⟨rfl, fun a ha ↦ ?_, ?_⟩
        · dsimp only; rw [Function.update_of_ne (by omega)]
        · unfold readAPSlot; dsimp only
          rw [Function.update_self, Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)]

theorem memoryCost_insertAPSlotProg_le (d : (ℕ × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (insertAPSlotProg d) s ≤ 5 := by
  unfold insertAPSlotProg; exact memoryCost_mergeSlotAPProg_le _ s

theorem validHistory_insertAPSlotProg {w apBuf k ℓ : ℕ} {s : Memory.State}
    (hfront : apBuf + 3 * k + 3 ≤ s.frontier) (hfitℓ : Fits w ℓ)
    (hfitCnt : Fits w (s.mem (apBuf + 3 * k + 2) + 1)) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (insertAPSlotProg ((apBuf, k), ℓ))) := by
  unfold insertAPSlotProg
  exact validHistory_mergeSlotAPProg hfront hfitℓ (hfitℓ.of_le (Nat.zero_le _)) hfitCnt

theorem insertAPSlotProg_state_spec {apBuf k ℓ : ℕ} {s : Memory.State} :
    let s' := (Memory.spec 0).clientState s (insertAPSlotProg ((apBuf, k), ℓ))
    s'.frontier = s.frontier ∧
    (∀ a, a < apBuf + 3 * k ∨ apBuf + 3 * k + 3 ≤ a → s'.mem a = s.mem a) ∧
    readAPSlot s'.mem apBuf k = mergeCanonicalAP (readAPSlot s.mem apBuf k) ⟨ℓ, 0, 1⟩ := by
  unfold insertAPSlotProg; exact mergeSlotAPProg_state_spec

/-- Uniform `Realizes .exact` certificate for `mergeSlotAPProg` (`work = 0`). -/
theorem realizes_mergeSlotAPProg :
    Realizes .exact mergeSlotAPProg
      (WordEncoding.encode (α := (ℕ × ℕ) × ((ℕ × ℕ) × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w d s ↦
        let ((apBuf, k), ((subStart, _subStep), subCnt)) := d
        2 ≤ w ∧ Fits w (apBuf + 3 * k + 3) ∧
        (subCnt ≠ 0 →
          Fits w (s.mem (apBuf + 3 * k + 2) + subCnt) ∧
          (s.mem (apBuf + 3 * k + 2) = 1 → s.mem (apBuf + 3 * k) ≤ subStart)))
      (fun _ _ ↦ 0) := by
  unfold mergeSlotAPProg
  realize
  all_goals
    rcases d with ⟨⟨apBuf, k⟩, ⟨⟨subStart, subStep⟩, subCnt⟩⟩
    rcases h with ⟨hw2, hfitBase, hnz⟩
    dsimp only at *
    have h4 : 4 ≤ 2 ^ w :=
      le_trans (show 4 = 2 ^ 2 by decide).le (Nat.pow_le_pow_right (by decide) hw2)
    first
      | exact Nat.one_lt_two_pow (by omega)
      | exact (show Fits w _ by unfold Fits; omega)
      | exact hfitBase.of_le (by omega)
      | (
        have hne : subCnt ≠ 0 := by assumption
        obtain ⟨hfitC, hleSt⟩ := hnz hne
        first
          | exact hfitC.of_le (by omega)
          | exact hleSt (by assumption))

theorem realizes_insertAPSlotProg :
    Realizes .exact insertAPSlotProg
      (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d s ↦
        let ((apBuf, k), ℓ) := d
        2 ≤ w ∧ Fits w (apBuf + 3 * k + 3) ∧
        Fits w (s.mem (apBuf + 3 * k + 2) + 1) ∧
        (s.mem (apBuf + 3 * k + 2) = 1 → s.mem (apBuf + 3 * k) ≤ ℓ))
      (fun _ _ ↦ 0) := by
  unfold insertAPSlotProg
  realize [realizes_mergeSlotAPProg]
  all_goals
    rcases d with ⟨⟨apBuf, k⟩, ℓ⟩
    rcases h with ⟨hw2, hfitB, hfitC, hleSt⟩
    try dsimp only
    first
      | exact Nat.one_lt_two_pow (by omega)
      | exact fun _ ↦ ⟨hfitC, hleSt⟩
      | exact hw2
      | exact hfitB

end Papers.arxiv_2409_14559

end
