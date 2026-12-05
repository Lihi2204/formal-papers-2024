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
# Sublinear-Time Right and Left Period-`p` Extensions (`arXiv:2409.14559`)

This module implements sublinear-time rightward and leftward period-`p` extensions on a `b`-bit
packed text `T` of length `n` using the Four-Russians `firstDiff` and `trailZero` tables
(`LongCoversTables`) for chunk length `c`:

1. **`packedPerRightProg`**: extends a period-`p` run rightward from `pos` (`p ≤ pos ≤ n`) in
   `O(1 + dist / c)` Word RAM time using `firstDiff`.
2. **`packedPerLeftProg`**: extends a period-`p` run leftward from `pos` (`pos + p ≤ n`) in
   `O(1 + dist / c)` Word RAM time using `trailZero`.

## Main definitions

* `Papers.arxiv_2409_14559.perExtR`, `perExtL`: pure right/left period-`p` extension distances.
* `Papers.arxiv_2409_14559.IsMaxPeriodRun`: maximal period-`p` run of length `≥ c`.
* `Papers.arxiv_2409_14559.packedPerRightProg`, `packedPerLeftProg`: `O(1 + dist / c)` extensions.

## Main results

* `Papers.arxiv_2409_14559.packedPerRightProg_spec`, `realizes_packedPerRightProg`: right
  extension correctness and uniform `Realizes .exact` (`¬ReadsWidth`) certificate.
* `Papers.arxiv_2409_14559.packedPerLeftProg_spec`, `realizes_packedPerLeftProg`: left extension
  correctness and uniform `Realizes .exact` certificate.
-/

public section

namespace Papers.arxiv_2409_14559

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open scoped Cslib.WordRAM
open Cslib.DataStructure
open Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

/-! ## Pure Period-`p` Extension and Maximal Run Theory -/

/-- Pure rightward period-`p` extension helper with explicit fuel. -/
@[expose] def perExtRAux (f : ℕ → ℕ) (n p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, pos =>
    if pos < n ∧ f pos = f (pos - p) then 1 + perExtRAux f n p fuel (pos + 1) else 0

/-- Pure rightward period-`p` extension length from `pos` (`p ≤ pos ≤ n`). -/
@[expose] def perExtR (f : ℕ → ℕ) (n p pos : ℕ) : ℕ :=
  perExtRAux f n p (n - pos) pos

/-- Pure leftward period-`p` extension helper with explicit fuel. -/
@[expose] def perExtLAux (f : ℕ → ℕ) (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, pos =>
    if 0 < pos ∧ f (pos - 1) = f (pos - 1 + p) then 1 + perExtLAux f p fuel (pos - 1) else 0

/-- Pure leftward period-`p` extension length from `pos` (`pos + p ≤ n`). -/
@[expose] def perExtL (f : ℕ → ℕ) (p pos : ℕ) : ℕ :=
  perExtLAux f p pos pos

/-- `[rL, rR)` is a maximal period-`p` run of length `≥ c` in `f[0 .. n)`. -/
@[expose] def IsMaxPeriodRun (f : ℕ → ℕ) (n p c rL rR : ℕ) : Prop :=
  rL + c ≤ rR ∧ rR ≤ n ∧
  (∀ j, rL ≤ j → j + p < rR → f j = f (j + p)) ∧
  (rL = 0 ∨ f (rL - 1) ≠ f (rL - 1 + p)) ∧
  (rR = n ∨ f rR ≠ f (rR - p))

theorem perExtRAux_le (f : ℕ → ℕ) (n p : ℕ) :
    ∀ fuel pos, perExtRAux f n p fuel pos ≤ n - pos := by
  intro fuel; induction fuel with
  | zero => intro _; exact Nat.zero_le _
  | succ fuel ih =>
    intro pos; unfold perExtRAux; split_ifs with h
    · have := ih (pos + 1); omega
    · exact Nat.zero_le _

theorem perExtRAux_spec (f : ℕ → ℕ) (n p : ℕ) :
    ∀ fuel pos, n - pos ≤ fuel →
      (∀ t < perExtRAux f n p fuel pos, pos + t < n ∧ f (pos + t) = f (pos + t - p)) ∧
      (n ≤ pos + perExtRAux f n p fuel pos ∨
        (pos + perExtRAux f n p fuel pos < n ∧
          f (pos + perExtRAux f n p fuel pos) ≠ f (pos + perExtRAux f n p fuel pos - p))) := by
  intro fuel; induction fuel with
  | zero =>
    intro pos hle
    exact ⟨fun _ ht ↦ by simp [perExtRAux] at ht, Or.inl (by simp [perExtRAux]; omega)⟩
  | succ fuel ih =>
    intro pos hle; unfold perExtRAux; split_ifs with h
    · obtain ⟨h1, h2⟩ := ih (pos + 1) (by omega)
      refine ⟨fun t ht ↦ ?_, ?_⟩
      · cases t with
        | zero => simpa using h
        | succ t' =>
          have ht' := h1 t' (by omega)
          simpa only [show pos + (t' + 1) = pos + 1 + t' by omega] using ht'
      · rcases h2 with he | ⟨hlt, hne⟩
        · left; omega
        · right
          refine ⟨by omega, ?_⟩
          simpa only [show pos + (1 + perExtRAux f n p fuel (pos + 1)) =
              pos + 1 + perExtRAux f n p fuel (pos + 1) by omega] using hne
    · refine ⟨fun _ ht ↦ by omega, ?_⟩
      by_cases hlt : pos < n
      · right; refine ⟨by omega, fun heq ↦ h ⟨hlt, ?_⟩⟩; simpa using heq
      · left; omega

theorem perExtR_eq_of_match {f : ℕ → ℕ} {n p pos d : ℕ}
    (hle : pos + d ≤ n)
    (hm : ∀ t < d, f (pos + t) = f (pos + t - p))
    (hstop : pos + d = n ∨ f (pos + d) ≠ f (pos + d - p)) :
    perExtR f n p pos = d := by
  have hsp := perExtRAux_spec f n p (n - pos) pos le_rfl
  have hbound := perExtRAux_le f n p (n - pos) pos
  unfold perExtR
  set a := perExtRAux f n p (n - pos) pos
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rcases hsp.2 with ha_n | ⟨_, ha_ne⟩
    · omega
    · exact ha_ne (hm a hlt)
  · rcases hstop with hdn | hd_ne
    · omega
    · exact hd_ne (hsp.1 d hgt).2

/-- Upper bound `perExtR f n p pos ≤ n - pos`. -/
theorem perExtR_le (f : ℕ → ℕ) (n p pos : ℕ) : perExtR f n p pos ≤ n - pos :=
  perExtRAux_le f n p (n - pos) pos

/-- Complete matching and maximality specification of `perExtR`. -/
theorem perExtR_spec (f : ℕ → ℕ) (n p pos : ℕ) :
    (∀ t < perExtR f n p pos, pos + t < n ∧ f (pos + t) = f (pos + t - p)) ∧
    (n ≤ pos + perExtR f n p pos ∨
      (pos + perExtR f n p pos < n ∧
        f (pos + perExtR f n p pos) ≠ f (pos + perExtR f n p pos - p))) :=
  perExtRAux_spec f n p (n - pos) pos le_rfl

theorem perExtR_add_c {f : ℕ → ℕ} {n p pos c : ℕ}
    (hle : pos + c ≤ n) (hm : ∀ t < c, f (pos + t) = f (pos + t - p)) :
    perExtR f n p pos = c + perExtR f n p (pos + c) := by
  have hsp := perExtRAux_spec f n p (n - (pos + c)) (pos + c) le_rfl
  have hbound := perExtRAux_le f n p (n - (pos + c)) (pos + c)
  apply perExtR_eq_of_match (by unfold perExtR; omega)
  · intro t ht
    by_cases htc : t < c
    · exact hm t htc
    · have h1 := (hsp.1 (t - c) (by unfold perExtR at ht; omega)).2
      have heq : pos + c + (t - c) = pos + t := by omega
      rw [heq] at h1; exact h1
  · rcases hsp.2 with he | ⟨_, hne⟩
    · left; unfold perExtR; omega
    · right
      have heq : pos + (c + perExtR f n p (pos + c)) =
          pos + c + perExtRAux f n p (n - (pos + c)) (pos + c) := by unfold perExtR; omega
      rw [heq]; exact hne

theorem perExtLAux_le (f : ℕ → ℕ) (p : ℕ) :
    ∀ fuel pos, perExtLAux f p fuel pos ≤ pos := by
  intro fuel; induction fuel with
  | zero => intro _; exact Nat.zero_le _
  | succ fuel ih =>
    intro pos; unfold perExtLAux; split_ifs with h
    · have := ih (pos - 1); omega
    · exact Nat.zero_le _

/-- Upper bound `perExtL f p pos ≤ pos`. -/
theorem perExtL_le (f : ℕ → ℕ) (p pos : ℕ) : perExtL f p pos ≤ pos :=
  perExtLAux_le f p pos pos

/-- Congruence for `IsMaxPeriodRun` when two arrays agree on `[0 .. n)`. -/
theorem isMaxPeriodRun_congr {f g : ℕ → ℕ} {n p c a b' : ℕ}
    (hp : p ≤ c) (hfg : ∀ t < n, f t = g t) :
    IsMaxPeriodRun f n p c a b' ↔ IsMaxPeriodRun g n p c a b' := by
  unfold IsMaxPeriodRun
  constructor <;> rintro ⟨h1, h2, h3, h4, h5⟩ <;> refine ⟨h1, h2, ?_, ?_, ?_⟩
  · intro j hj1 hj2; rw [← hfg j (by omega), ← hfg (j + p) (by omega)]; exact h3 j hj1 hj2
  · by_cases ha0 : a = 0
    · exact Or.inl ha0
    · rcases h4 with h0 | hne
      · exact Or.inl h0
      · right; rw [← hfg (a - 1) (by omega), ← hfg (a - 1 + p) (by omega)]; exact hne
  · by_cases hbn : b' = n
    · exact Or.inl hbn
    · rcases h5 with hn' | hne
      · exact Or.inl hn'
      · right; rw [← hfg b' (by omega), ← hfg (b' - p) (by omega)]; exact hne
  · intro j hj1 hj2; rw [hfg j (by omega), hfg (j + p) (by omega)]; exact h3 j hj1 hj2
  · by_cases ha0 : a = 0
    · exact Or.inl ha0
    · rcases h4 with h0 | hne
      · exact Or.inl h0
      · right; rw [hfg (a - 1) (by omega), hfg (a - 1 + p) (by omega)]; exact hne
  · by_cases hbn : b' = n
    · exact Or.inl hbn
    · rcases h5 with hn' | hne
      · exact Or.inl hn'
      · right; rw [hfg b' (by omega), hfg (b' - p) (by omega)]; exact hne

theorem perExtLAux_spec (f : ℕ → ℕ) (p : ℕ) :
    ∀ fuel pos, pos ≤ fuel →
      (∀ t < perExtLAux f p fuel pos, t < pos ∧ f (pos - 1 - t) = f (pos - 1 - t + p)) ∧
      (perExtLAux f p fuel pos = pos ∨
        (perExtLAux f p fuel pos < pos ∧
          f (pos - 1 - perExtLAux f p fuel pos) ≠
            f (pos - 1 - perExtLAux f p fuel pos + p))) := by
  intro fuel; induction fuel with
  | zero =>
    intro pos hle
    have hp0 : pos = 0 := by omega
    subst hp0
    exact ⟨fun _ ht ↦ by simp [perExtLAux] at ht, Or.inl (by simp [perExtLAux])⟩
  | succ fuel ih =>
    intro pos hle; unfold perExtLAux; split_ifs with h
    · obtain ⟨h1, h2⟩ := ih (pos - 1) (by omega)
      refine ⟨fun t ht ↦ ?_, ?_⟩
      · cases t with
        | zero => simpa using h
        | succ t' =>
          have ht' := h1 t' (by omega)
          have heq : pos - 1 - (t' + 1) = pos - 1 - 1 - t' := by omega
          rw [heq]; exact ⟨by omega, ht'.2⟩
      · rcases h2 with he | ⟨hlt, hne⟩
        · left; omega
        · right
          refine ⟨by omega, ?_⟩
          have heq : pos - 1 - (1 + perExtLAux f p fuel (pos - 1)) =
              pos - 1 - 1 - perExtLAux f p fuel (pos - 1) := by omega
          rw [heq]; exact hne
    · refine ⟨fun _ ht ↦ by omega, ?_⟩
      by_cases hp0 : 0 < pos
      · right; refine ⟨by omega, fun heq ↦ h ⟨hp0, ?_⟩⟩; simpa using heq
      · left; omega

/-- Complete matching and maximality specification of `perExtL`. -/
theorem perExtL_spec (f : ℕ → ℕ) (p pos : ℕ) :
    (∀ t < perExtL f p pos, t < pos ∧ f (pos - 1 - t) = f (pos - 1 - t + p)) ∧
    (perExtL f p pos = pos ∨
      (perExtL f p pos < pos ∧
        f (pos - 1 - perExtL f p pos) ≠ f (pos - 1 - perExtL f p pos + p))) :=
  perExtLAux_spec f p pos pos le_rfl

theorem perExtL_eq_of_match {f : ℕ → ℕ} {p pos d : ℕ}
    (hle : d ≤ pos)
    (hm : ∀ t < d, f (pos - 1 - t) = f (pos - 1 - t + p))
    (hstop : d = pos ∨ f (pos - 1 - d) ≠ f (pos - 1 - d + p)) :
    perExtL f p pos = d := by
  have hsp := perExtLAux_spec f p pos pos le_rfl
  have hbound := perExtLAux_le f p pos pos
  unfold perExtL
  set a := perExtLAux f p pos pos
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rcases hsp.2 with ha_p | ⟨_, ha_ne⟩
    · omega
    · exact ha_ne (hm a hlt)
  · rcases hstop with hdp | hd_ne
    · omega
    · exact hd_ne (hsp.1 d hgt).2

theorem perExtL_add_c {f : ℕ → ℕ} {p pos c : ℕ}
    (hle : c ≤ pos) (hm : ∀ t < c, f (pos - 1 - t) = f (pos - 1 - t + p)) :
    perExtL f p pos = c + perExtL f p (pos - c) := by
  have hsp := perExtLAux_spec f p (pos - c) (pos - c) le_rfl
  have hbound := perExtLAux_le f p (pos - c) (pos - c)
  apply perExtL_eq_of_match (by unfold perExtL; omega)
  · intro t ht
    by_cases htc : t < c
    · exact hm t htc
    · have h1 := (hsp.1 (t - c) (by unfold perExtL at ht; omega)).2
      have heq : pos - c - 1 - (t - c) = pos - 1 - t := by omega
      rw [heq] at h1; exact h1
  · rcases hsp.2 with he | ⟨_, hne⟩
    · left; unfold perExtL; omega
    · right
      have heq : pos - 1 - (c + perExtL f p (pos - c)) =
          pos - c - 1 - perExtLAux f p (pos - c) (pos - c) := by unfold perExtL; omega
      rw [heq]; exact hne

/-- Two distinct maximal period-`p` runs overlap by at most `p - 1` positions. -/
theorem maxPeriodRun_overlap_le {f : ℕ → ℕ} {n p c rL₁ rR₁ rL₂ rR₂ : ℕ}
    (hpc : p ≤ c) (h1 : IsMaxPeriodRun f n p c rL₁ rR₁) (h2 : IsMaxPeriodRun f n p c rL₂ rR₂)
    (hne : rL₁ ≠ rL₂ ∨ rR₁ ≠ rR₂) (hle : rR₁ ≤ rR₂) :
    rR₁ ≤ rL₂ + p - 1 := by
  by_contra hgt
  have hcov : rL₂ + p ≤ rR₁ := by omega
  have h1c := h1.1; have h2n := h2.2.1
  rcases lt_trichotomy rL₁ rL₂ with hlt | rfl | hgtL
  · rcases h2.2.2.2.1 with h0 | hne2
    · omega
    · exact hne2 (h1.2.2.1 (rL₂ - 1) (by omega) (by omega))
  · rcases eq_or_lt_of_le hle with rfl | hRlt
    · exact hne.elim (fun h ↦ h rfl) (fun h ↦ h rfl)
    · rcases h1.2.2.2.2 with hR1n | hne1
      · omega
      · have heq := h2.2.2.1 (rR₁ - p) (by omega) (by omega)
        rw [Nat.sub_add_cancel (by omega)] at heq
        exact hne1 heq.symm
  · rcases h1.2.2.2.1 with h0 | hne1
    · omega
    · exact hne1 (h2.2.2.1 (rL₁ - 1) (by omega) (by omega))

/-- Uniqueness of maximal period-`p` run containing any length-`(p + 1)` window `[a, a + s + p)`. -/
theorem maxPeriodRun_eq_of_contains {f : ℕ → ℕ} {n p c rL₁ rR₁ rL₂ rR₂ a s : ℕ}
    (hpc : p ≤ c) (hs : 1 ≤ s) (h1 : IsMaxPeriodRun f n p c rL₁ rR₁)
    (h2 : IsMaxPeriodRun f n p c rL₂ rR₂)
    (h1a : rL₁ ≤ a ∧ a + s + p ≤ rR₁) (h2a : rL₂ ≤ a ∧ a + s + p ≤ rR₂) :
    rL₁ = rL₂ ∧ rR₁ = rR₂ := by
  by_contra hne
  have hne' : rL₁ ≠ rL₂ ∨ rR₁ ≠ rR₂ := not_and_or.mp hne
  rcases le_total rR₁ rR₂ with hle | hle
  · have := maxPeriodRun_overlap_le hpc h1 h2 hne' hle; omega
  · have := maxPeriodRun_overlap_le hpc h2 h1 (hne'.imp Ne.symm Ne.symm) hle; omega

/-! ## Packed Chunk Lemmas for Right & Left Period Extension -/

private theorem readBitSlice_chunk_eq_readPacked_local {base b w len pos : ℕ} {mem : ℕ → ℕ}
    (_hb : 0 < b) (hlb : len * b < w) (j : ℕ) (hj : j < len) :
    ((readBitSlice base (wordOffset b w pos) (bitOffset b w pos) (len * b) w mem >>> (j * b)) &&&
      (2 ^ b - 1)) = readPacked base b w mem (pos + j) := by
  have hw : 0 < w := by
    have : 1 * b ≤ len * b := Nat.mul_le_mul_right b (by omega); omega
  have hbw : b ≤ w := by
    have : 1 * b ≤ len * b := Nat.mul_le_mul_right b (by omega); omega
  refine Nat.eq_of_testBit_eq fun r ↦ ?_
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < b
  · simp only [hr, decide_true, Bool.and_true]
    have hjr : j * b + r < len * b := by
      have : (j + 1) * b ≤ len * b := Nat.mul_le_mul_right b (by omega)
      rw [Nat.add_one_mul] at this; omega
    rw [readBitSlice_testBit (bitOffset_lt hw) hlb.le mem hjr, readPacked,
      readBitSlice_testBit (bitOffset_lt hw) hbw mem hr]
    have hidx : wordOffset b w pos * w + bitOffset b w pos + (j * b + r) =
        wordOffset b w (pos + j) * w + bitOffset b w (pos + j) + r := by
      rw [wordOffset_mul_add_bitOffset, wordOffset_mul_add_bitOffset, Nat.add_mul, Nat.add_assoc]
    rw [hidx]
  · simp only [hr, decide_false, Bool.and_false]
    exact (Nat.testBit_lt_two_pow ((readBitSlice_lt _ _ _ _ _ _).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega)))).symm

private theorem readBitSlice_chunk_xor_right {base b w len pos1 pos2 : ℕ} {mem : ℕ → ℕ}
    (hb : 0 < b) (hlb : len * b < w) :
    let x := readBitSlice base (wordOffset b w pos1) (bitOffset b w pos1) (len * b) w mem
    let y := readBitSlice base (wordOffset b w pos2) (bitOffset b w pos2) (len * b) w mem
    ∀ j < len,
      ((((x ^^^ y) >>> (j * b)) &&& (2 ^ b - 1)) = 0) ↔
        readPacked base b w mem (pos1 + j) = readPacked base b w mem (pos2 + j) := by
  intro x y j hj
  have h1 := readBitSlice_chunk_eq_readPacked_local (base := base) (b := b) (w := w) (len := len)
    (pos := pos1) (mem := mem) hb hlb j hj
  have h2 := readBitSlice_chunk_eq_readPacked_local (base := base) (b := b) (w := w) (len := len)
    (pos := pos2) (mem := mem) hb hlb j hj
  have hcx : (((x ^^^ y) >>> (j * b)) &&& (2 ^ b - 1)) =
      (((x >>> (j * b)) &&& (2 ^ b - 1)) ^^^ ((y >>> (j * b)) &&& (2 ^ b - 1))) := by
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_xor,
      Nat.testBit_two_pow_sub_one]
    by_cases hr : r < b <;> simp [hr]
  rw [hcx, h1, h2]
  constructor
  · intro h
    refine Nat.eq_of_testBit_eq fun r ↦ ?_
    have hr := congrArg (fun m ↦ m.testBit r) h
    simp only [Nat.testBit_xor, Nat.zero_testBit, bne_eq_false_iff_eq] at hr
    exact hr
  · intro h; rw [h, Nat.xor_self]

private theorem trailZeroChunks_shiftLeft_xor {b c len x y : ℕ}
    (_hb : 0 < b) (_hlen : 1 ≤ len) (hlc : len ≤ c)
    (_hx : x < 2 ^ (len * b)) (_hy : y < 2 ^ (len * b)) :
    let shifted := (x ^^^ y) <<< ((c - len) * b)
    let d := min (trailZeroChunks b c shifted) len
    (∀ t < d,
      (((x ^^^ y) >>> ((len - 1 - t) * b)) &&& (2 ^ b - 1)) = 0) ∧
    (d < len →
      (((x ^^^ y) >>> ((len - 1 - d) * b)) &&& (2 ^ b - 1)) ≠ 0) := by
  set shifted := (x ^^^ y) <<< ((c - len) * b)
  set tz := trailZeroChunks b c shifted
  set d := min tz len
  have htz := trailZeroChunks_spec (b := b) (len := c) (x := shifted)
  have hchunk_sh : ∀ t < len,
      ((shifted >>> ((c - 1 - t) * b)) &&& (2 ^ b - 1)) =
        (((x ^^^ y) >>> ((len - 1 - t) * b)) &&& (2 ^ b - 1)) := by
    intro t ht
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
    by_cases hr : r < b
    · simp only [hr, decide_true, Bool.and_true]
      dsimp only [shifted]
      rw [Nat.testBit_shiftLeft]
      have hge : (c - len) * b ≤ (c - 1 - t) * b + r := by
        have : (c - len) * b ≤ (c - 1 - t) * b := Nat.mul_le_mul_right b (by omega)
        omega
      have hsub : (c - 1 - t) * b + r - (c - len) * b = (len - 1 - t) * b + r := by
        have h1 : (c - 1 - t) * b = (c - len) * b + (len - 1 - t) * b := by
          rw [← Nat.add_mul]; congr 1; omega
        omega
      simp only [hge, decide_true, Bool.true_and, hsub]
    · simp [hr]
  refine ⟨fun t ht ↦ ?_, fun hdlt ↦ ?_⟩
  · have ht_len : t < len := lt_of_lt_of_le ht (Nat.min_le_right _ _)
    have ht_tz : t < tz := lt_of_lt_of_le ht (Nat.min_le_left _ _)
    rw [← hchunk_sh t ht_len]
    exact htz.2.1 (c - 1 - t) (by omega) (by omega)
  · have htz_lt_len : tz < len := by omega
    have hd_eq : min tz len = tz := Nat.min_eq_left htz_lt_len.le
    change (((x ^^^ y) >>> ((len - 1 - min tz len) * b)) &&& (2 ^ b - 1)) ≠ 0
    rw [hd_eq, ← hchunk_sh tz htz_lt_len]
    exact htz.2.2 (by omega)

/-! ## 1. `packedPerRightProg` (Rightward Period-`p` Extension) -/

/-- One `c`-chunk step of rightward period-`p` extension using `fdTbl`. -/
@[expose] def packedPerRightStep
    (d : ((((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) :=
  let (((((base, n), (b, w)), (c, fdTbl)), p), (pos, _cont)) := d
  if pos + c ≤ n then do
    let x ← readBlockProg (((base, pos - p), (b, w)), c * b)
    let y ← readBlockProg (((base, pos), (b, w)), c * b)
    let diff ← Memory.read (fdTbl + (x ^^^ y))
    if diff = c then pure (pos + c, 1)
    else pure (pos + diff, 0)
  else if pos < n then do
    let rem := n - pos
    let x ← readBlockProg (((base, pos - p), (b, w)), rem * b)
    let y ← readBlockProg (((base, pos), (b, w)), rem * b)
    let diff ← Memory.read (fdTbl + (x ^^^ y))
    if diff < rem then pure (pos + diff, 0)
    else pure (pos + rem, 0)
  else pure (pos, 0)

/-- Rightward period-`p` extension from `pos` (`p ≤ pos ≤ n`) in `O(1 + dist / c)` time. -/
def packedPerRightProg
    (d : ((((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ) × ℕ) : Memory.Prog ℕ :=
  let (cfg, pos) := d
  let n := cfg.1.1.1.2
  let c := cfg.1.2.1
  do
    let res ← boundedWhile (fun _ st ↦ 0 < st.2) packedPerRightStep cfg (n / c + 2) (pos, 1)
    pure res.1

private theorem packedPerRightLoop_spec {w base n b c fdTbl p : ℕ} {s : Memory.State}
    (hb : 0 < b) (hc : 1 ≤ c) (hcb : c * b < w)
    (hpack : base + packedWords n b w ≤ s.frontier)
    (hfd_front : fdTbl + 2 ^ (c * b) ≤ s.frontier)
    (hfd : ∀ x < 2 ^ (c * b), s.mem (fdTbl + x) = firstNonzeroChunk b c x) :
    ∀ fuel pos, p ≤ pos → pos ≤ n → (n - pos) / c + 1 ≤ fuel →
      let cfg := ((((base, n), (b, w)), (c, fdTbl)), p)
      let prog := boundedWhile (fun _ (st : ℕ × ℕ) ↦ 0 < st.2) packedPerRightStep cfg fuel (pos, 1)
      let dist := perExtR (readPacked base b w s.mem) n p pos
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
      memoryCost prog s ≤ 5 * (dist / c + 1) ∧
      (Memory.spec 0).clientState s prog = s ∧
      (Memory.spec 0).clientResult s prog = (pos + dist, 0) ∧
      whileWork (fun _ (st : ℕ × ℕ) ↦ 0 < st.2) packedPerRightStep (fun _ _ ↦ 0)
        cfg fuel (pos, 1) s = dist / c + 1 := by
  intro fuel; induction fuel with
  | zero => intro pos _ _ h; have := Nat.zero_le ((n - pos) / c); omega
  | succ fuel ih =>
    intro pos hppos hposn hfuel
    set cfg := ((((base, n), (b, w)), (c, fdTbl)), p)
    set f := readPacked base b w s.mem
    have hstop : ∀ q,
        let prog := boundedWhile (fun _ (st : ℕ × ℕ) ↦ 0 < st.2) packedPerRightStep cfg fuel (q, 0)
        (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
        memoryCost prog s = 0 ∧
        (Memory.spec 0).clientState s prog = s ∧
        (Memory.spec 0).clientResult s prog = (q, 0) ∧
        whileWork (fun _ (st : ℕ × ℕ) ↦ 0 < st.2) packedPerRightStep (fun _ _ ↦ 0)
          cfg fuel (q, 0) s = 0 := fun q ↦ by
      cases fuel with
      | zero =>
        exact ⟨validHistory_pure w s _, memoryCost_pure _ s,
          by rw [boundedWhile, StateTransitionSpec.clientState_pure],
          by rw [boundedWhile, StateTransitionSpec.clientResult_pure], rfl⟩
      | succ fuel' =>
        simp only [boundedWhile, whileWork, lt_self_iff_false, ↓reduceIte]
        exact ⟨validHistory_pure w s _, memoryCost_pure _ s,
          by rw [StateTransitionSpec.clientState_pure],
          by rw [StateTransitionSpec.clientResult_pure], trivial⟩
    simp only [boundedWhile, show (0 : ℕ) < 1 by decide, ↓reduceIte, whileWork]
    by_cases hfull : pos + c ≤ n
    · set x := readBitSlice base (wordOffset b w (pos - p)) (bitOffset b w (pos - p)) (c * b) w
        s.mem
      set y := readBitSlice base (wordOffset b w pos) (bitOffset b w pos) (c * b) w s.mem
      have hxor : x ^^^ y < 2 ^ (c * b) :=
        Nat.xor_lt_two_pow (readBitSlice_lt _ _ _ _ _ _) (readBitSlice_lt _ _ _ _ _ _)
      have hfd_xy : s.mem (fdTbl + (x ^^^ y)) = firstNonzeroChunk b c (x ^^^ y) := hfd _ hxor
      set d := firstNonzeroChunk b c (x ^^^ y)
      have hd_spec := firstNonzeroChunk_spec (b := b) (len := c) (x := x ^^^ y)
      have hchunk := readBitSlice_chunk_xor_right (base := base) (b := b) (w := w) (len := c)
        (pos1 := pos - p) (pos2 := pos) (mem := s.mem) hb hcb
      have hst_hv : (Memory.spec w).ValidHistory s
          ((Memory.spec w).clientHistory s (packedPerRightStep (cfg, (pos, 1)))) := by
        unfold packedPerRightStep; dsimp only [cfg]; simp only [hfull, ↓reduceIte]
        refine validHistory_bind_step
          (validHistory_readBlockProg (N := n) (by omega) (by omega) hpack) ?_
        rw [clientState_readBlockProg, clientResult_readBlockProg]
        refine validHistory_bind_step
          (validHistory_readBlockProg (N := n) (by omega) (by omega) hpack) ?_
        rw [clientState_readBlockProg, clientResult_readBlockProg]
        have hfd_lt : fdTbl + (x ^^^ y) < s.frontier := by omega
        refine validHistory_read_bind hfd_lt ?_
        split_ifs <;> exact validHistory_pure w _ _
      have hst_cost : memoryCost (packedPerRightStep (cfg, (pos, 1))) s ≤ 5 := by
        unfold packedPerRightStep; dsimp only [cfg]; simp only [hfull, ↓reduceIte]
        rw [memoryCost_bind', memoryCost_readBlockProg, clientState_readBlockProg,
          memoryCost_bind', memoryCost_readBlockProg, clientState_readBlockProg,
          memoryCost_bind', memoryCost_read, clientState_read, clientResult_read]
        split_ifs <;> rw [memoryCost_pure]
      have hst_st : (Memory.spec 0).clientState s (packedPerRightStep (cfg, (pos, 1))) = s := by
        unfold packedPerRightStep; dsimp only [cfg]; simp only [hfull, ↓reduceIte]
        rw [StateTransitionSpec.clientState_bind, clientState_readBlockProg,
          StateTransitionSpec.clientState_bind, clientState_readBlockProg,
          StateTransitionSpec.clientState_bind, clientState_read, clientResult_read]
        split_ifs <;> rw [StateTransitionSpec.clientState_pure]
      have hst_res : (Memory.spec 0).clientResult s (packedPerRightStep (cfg, (pos, 1))) =
          if d = c then (pos + c, 1) else (pos + d, 0) := by
        unfold packedPerRightStep; dsimp only [cfg]; simp only [hfull, ↓reduceIte]
        rw [StateTransitionSpec.clientResult_bind, clientState_readBlockProg,
          clientResult_readBlockProg, StateTransitionSpec.clientResult_bind,
          clientState_readBlockProg, clientResult_readBlockProg,
          StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read, hfd_xy]
        split_ifs <;> rw [StateTransitionSpec.clientResult_pure]
      rw [hst_st, hst_res]
      by_cases hdc : d = c
      · simp only [hdc, ↓reduceIte]
        have hmatch : ∀ t < c, f (pos + t) = f (pos + t - p) := fun t ht ↦ by
          have heq := (hchunk t ht).mp (hd_spec.2.1 t (by omega))
          have hsub : pos - p + t = pos + t - p := by omega
          rw [hsub] at heq; exact heq.symm
        have hdist : perExtR f n p pos = c + perExtR f n p (pos + c) :=
          perExtR_add_c hfull hmatch
        have hdiv : perExtR f n p pos / c = perExtR f n p (pos + c) / c + 1 := by
          rw [hdist, Nat.add_comm c, Nat.add_div_right _ (by omega)]
        have hfuel' : (n - (pos + c)) / c + 1 ≤ fuel := by
          have : (n - pos) / c = (n - (pos + c)) / c + 1 := by
            rw [show n - pos = (n - (pos + c)) + c by omega, Nat.add_div_right _ (by omega)]
          omega
        have ih' := ih (pos + c) (by omega) hfull hfuel'
        refine ⟨validHistory_bind_step hst_hv (by
            rw [hst_st, hst_res]; simp only [hdc, ↓reduceIte]; exact ih'.1),
          by rw [memoryCost_bind', hst_st, hst_res]; simp only [hdc, ↓reduceIte]
             have := ih'.2.1; omega,
          by rw [StateTransitionSpec.clientState_bind, hst_st, hst_res]
             simp only [hdc, ↓reduceIte]; exact ih'.2.2.1,
          by rw [StateTransitionSpec.clientResult_bind, hst_st, hst_res]
             simp only [hdc, ↓reduceIte, ih'.2.2.2.1, hdist, Nat.add_assoc],
          by rw [ih'.2.2.2.2, hdiv]; omega⟩
      · simp only [hdc, ↓reduceIte]
        have hd_lt : d < c := by omega
        have hdist : perExtR f n p pos = d := by
          apply perExtR_eq_of_match (by omega)
          · intro t ht
            have heq := (hchunk t (by omega)).mp (hd_spec.2.1 t ht)
            have hsub : pos - p + t = pos + t - p := by omega
            rw [hsub] at heq; exact heq.symm
          · right
            have hne := mt (hchunk d hd_lt).mpr (hd_spec.2.2 hd_lt)
            have hsub : pos - p + d = pos + d - p := by omega
            rw [hsub] at hne; exact fun heq ↦ hne heq.symm
        have hdiv0 : perExtR f n p pos / c = 0 := by rw [hdist]; exact Nat.div_eq_of_lt hd_lt
        have hs0 := hstop (pos + d)
        refine ⟨validHistory_bind_step hst_hv (by
            rw [hst_st, hst_res]; simp only [hdc, ↓reduceIte]; exact hs0.1),
          by rw [memoryCost_bind', hst_st, hst_res]; simp only [hdc, ↓reduceIte, hs0.2.1, hdiv0]
             omega,
          by rw [StateTransitionSpec.clientState_bind, hst_st, hst_res]
             simp only [hdc, ↓reduceIte]; exact hs0.2.2.1,
          by rw [StateTransitionSpec.clientResult_bind, hst_st, hst_res]
             simp only [hdc, ↓reduceIte, hs0.2.2.2.1, hdist],
          by rw [hs0.2.2.2.2, hdiv0]⟩
    · by_cases hlt : pos < n
      · set rem := n - pos
        have hrem_pos : 0 < rem := by omega
        have hrem_lt : rem < c := by omega
        have hrb : rem * b < w := lt_of_le_of_lt (Nat.mul_le_mul_right b hrem_lt.le) hcb
        set x := readBitSlice base (wordOffset b w (pos - p)) (bitOffset b w (pos - p)) (rem * b) w
          s.mem
        set y := readBitSlice base (wordOffset b w pos) (bitOffset b w pos) (rem * b) w s.mem
        have hxor_rem : x ^^^ y < 2 ^ (rem * b) :=
          Nat.xor_lt_two_pow (readBitSlice_lt _ _ _ _ _ _) (readBitSlice_lt _ _ _ _ _ _)
        have hxor_c : x ^^^ y < 2 ^ (c * b) :=
          lt_of_lt_of_le hxor_rem (Nat.pow_le_pow_right (by decide)
            (Nat.mul_le_mul_right b hrem_lt.le))
        have hfd_xy : s.mem (fdTbl + (x ^^^ y)) = firstNonzeroChunk b c (x ^^^ y) := hfd _ hxor_c
        set d := firstNonzeroChunk b c (x ^^^ y)
        have hd_spec := firstNonzeroChunk_spec (b := b) (len := c) (x := x ^^^ y)
        have hchunk := readBitSlice_chunk_xor_right (base := base) (b := b) (w := w) (len := rem)
          (pos1 := pos - p) (pos2 := pos) (mem := s.mem) hb hrb
        have hdist : perExtR f n p pos = min d rem := by
          apply perExtR_eq_of_match (by omega)
          · intro t ht
            have heq := (hchunk t (by omega)).mp (hd_spec.2.1 t (by omega))
            have hsub : pos - p + t = pos + t - p := by omega
            rw [hsub] at heq; exact heq.symm
          · by_cases hdm : d < rem
            · right; rw [Nat.min_eq_left hdm.le]
              have hne := mt (hchunk d hdm).mpr (hd_spec.2.2 (by omega))
              have hsub : pos - p + d = pos + d - p := by omega
              rw [hsub] at hne; exact fun heq ↦ hne heq.symm
            · left; rw [Nat.min_eq_right (by omega)]; omega
        have hdiv0 : perExtR f n p pos / c = 0 := by
          rw [hdist]; exact Nat.div_eq_of_lt (by omega)
        have hst_hv : (Memory.spec w).ValidHistory s
            ((Memory.spec w).clientHistory s (packedPerRightStep (cfg, (pos, 1)))) := by
          unfold packedPerRightStep; dsimp only [cfg]; simp only [hfull, hlt, ↓reduceIte]
          refine validHistory_bind_step
            (validHistory_readBlockProg (N := n) (by omega) (by omega) hpack) ?_
          rw [clientState_readBlockProg, clientResult_readBlockProg]
          refine validHistory_bind_step
            (validHistory_readBlockProg (N := n) (by omega) (by omega) hpack) ?_
          rw [clientState_readBlockProg, clientResult_readBlockProg]
          refine validHistory_read_bind (by change fdTbl + (x ^^^ y) < s.frontier; omega) ?_
          split_ifs <;> exact validHistory_pure w _ _
        have hst_cost : memoryCost (packedPerRightStep (cfg, (pos, 1))) s ≤ 5 := by
          unfold packedPerRightStep; dsimp only [cfg]; simp only [hfull, hlt, ↓reduceIte]
          rw [memoryCost_bind', memoryCost_readBlockProg, clientState_readBlockProg,
            memoryCost_bind', memoryCost_readBlockProg, clientState_readBlockProg,
            memoryCost_bind', memoryCost_read, clientState_read, clientResult_read]
          split_ifs <;> rw [memoryCost_pure]
        have hst_st : (Memory.spec 0).clientState s (packedPerRightStep (cfg, (pos, 1))) = s := by
          unfold packedPerRightStep; dsimp only [cfg]; simp only [hfull, hlt, ↓reduceIte]
          rw [StateTransitionSpec.clientState_bind, clientState_readBlockProg,
            StateTransitionSpec.clientState_bind, clientState_readBlockProg,
            StateTransitionSpec.clientState_bind, clientState_read, clientResult_read]
          split_ifs <;> rw [StateTransitionSpec.clientState_pure]
        have hst_res : (Memory.spec 0).clientResult s (packedPerRightStep (cfg, (pos, 1))) =
            (pos + min d rem, 0) := by
          unfold packedPerRightStep; dsimp only [cfg]; simp only [hfull, hlt, ↓reduceIte]
          rw [StateTransitionSpec.clientResult_bind, clientState_readBlockProg,
            clientResult_readBlockProg, StateTransitionSpec.clientResult_bind,
            clientState_readBlockProg, clientResult_readBlockProg,
            StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read, hfd_xy]
          split_ifs with hdm
          · rw [StateTransitionSpec.clientResult_pure, Nat.min_eq_left hdm.le]
          · rw [StateTransitionSpec.clientResult_pure, Nat.min_eq_right (by omega)]
        have hs0 := hstop (pos + min d rem)
        rw [hst_st, hst_res]
        refine ⟨validHistory_bind_step hst_hv (by rw [hst_st, hst_res]; exact hs0.1),
          by rw [memoryCost_bind', hst_st, hst_res, hs0.2.1, hdiv0]; omega,
          by rw [StateTransitionSpec.clientState_bind, hst_st, hst_res]; exact hs0.2.2.1,
          by rw [StateTransitionSpec.clientResult_bind, hst_st, hst_res, hs0.2.2.2.1, hdist],
          by rw [hs0.2.2.2.2, hdiv0]⟩
      · have hdist0 : perExtR f n p pos = 0 := by
          unfold perExtR
          have hnp : n - pos = 0 := by omega
          rw [hnp]; rfl
        have hst_eq : packedPerRightStep (cfg, (pos, 1)) = pure (pos, 0) := by
          unfold packedPerRightStep; dsimp only [cfg]; simp only [hfull, hlt, ↓reduceIte]
        have hs0 := hstop pos
        rw [hst_eq, StateTransitionSpec.clientState_pure, StateTransitionSpec.clientResult_pure]
        refine ⟨validHistory_bind_step (validHistory_pure w s _)
            (by rw [StateTransitionSpec.clientState_pure, StateTransitionSpec.clientResult_pure]
                exact hs0.1),
          by rw [memoryCost_bind', memoryCost_pure, StateTransitionSpec.clientState_pure,
              StateTransitionSpec.clientResult_pure, hs0.2.1, hdist0]; simp,
          by rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure,
              StateTransitionSpec.clientResult_pure]; exact hs0.2.2.1,
          by rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientState_pure,
              StateTransitionSpec.clientResult_pure, hs0.2.2.2.1, hdist0, Nat.add_zero],
          by rw [hs0.2.2.2.2, hdist0]; simp⟩

/-- Exact specification of `packedPerRightProg`: read-only, `O(1 + dist / c)` cost, returns
`pos + perExtR (readPacked base b w s.mem) n p pos`. -/
theorem packedPerRightProg_spec {w base n b c fdTbl p pos : ℕ} {s : Memory.State}
    (hb : 0 < b) (hc : 1 ≤ c) (hcb : c * b < w) (hppos : p ≤ pos) (hposn : pos ≤ n)
    (hpack : base + packedWords n b w ≤ s.frontier)
    (hfd_front : fdTbl + 2 ^ (c * b) ≤ s.frontier)
    (hfd : ∀ x < 2 ^ (c * b), s.mem (fdTbl + x) = firstNonzeroChunk b c x) :
    let prog := packedPerRightProg (((((base, n), (b, w)), (c, fdTbl)), p), pos)
    let dist := perExtR (readPacked base b w s.mem) n p pos
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 5 * (dist / c + 1) ∧
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog = pos + dist := by
  have hL := packedPerRightLoop_spec hb hc hcb hpack hfd_front hfd (n / c + 2) pos hppos hposn
    ((Nat.add_le_add_right (Nat.div_le_div_right (Nat.sub_le _ _)) 1).trans (by omega))
  unfold packedPerRightProg; dsimp only
  exact ⟨validHistory_bind_step hL.1 (validHistory_pure w _ _),
    by rw [memoryCost_bind', hL.2.2.1, memoryCost_pure, Nat.add_zero]; exact hL.2.1,
    by rw [StateTransitionSpec.clientState_bind, hL.2.2.1, StateTransitionSpec.clientState_pure],
    by rw [StateTransitionSpec.clientResult_bind, hL.2.2.1, StateTransitionSpec.clientResult_pure,
        hL.2.2.2.1]⟩

private theorem realizes_packedPerRightStep :
    Realizes .exact packedPerRightStep
      (WordEncoding.encode (α := ((((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d s ↦
        let (((((base, n), (b, ww)), (c, fdTbl)), p), (pos, _cont)) := d
        w = ww ∧ 1 ≤ w ∧ 1 ≤ b ∧ 1 ≤ c ∧ c * b < w ∧ p ≤ pos ∧ pos ≤ n ∧
        Fits w (base + packedWords n b w) ∧
        Fits w (fdTbl + 2 ^ (c * b) + 2) ∧
        Fits w (n + c + 2) ∧
        ∀ x < 2 ^ (c * b), s.mem (fdTbl + x) = firstNonzeroChunk b c x)
      (fun _ _ ↦ 0) := by
  unfold packedPerRightStep
  realize [realizes_readBlockProg]
  all_goals
    rcases d with ⟨⟨⟨⟨⟨base, n⟩, ⟨b, ww⟩⟩, ⟨c, fdTbl⟩⟩, p⟩, ⟨pos, cont⟩⟩
    rcases h with ⟨rfl, hw1, hb1, hc1, hcb, hppos, hposn, hfitB, hfitFd, hfitN, hfd⟩
    dsimp only at *
    repeat rw [clientState_readBlockProg] at *
    have hb_lt : b < w := by
      have : 1 * b ≤ c * b := Nat.mul_le_mul_right b hc1; omega
    first
      | omega
      | exact hfitN.of_le (by omega)
      | exact lt_trans hcb Nat.lt_two_pow_self
      | exact ⟨n, rfl, hw1, by omega, hcb, by omega, hfitB⟩
      | (have h1 : (n - pos) * b ≤ c * b := Nat.mul_le_mul_right b (by omega)
         first
           | omega
           | exact lt_trans (by omega) Nat.lt_two_pow_self
           | exact ⟨n, rfl, hw1, by omega, by omega, by omega, hfitB⟩)
      | (set x := (Memory.spec 0).clientResult s (readBlockProg (((base, pos - p), (b, w)), c * b))
         set y := (Memory.spec 0).clientResult s (readBlockProg (((base, pos), (b, w)), c * b))
         have hx : x < 2 ^ (c * b) := by
           dsimp only [x]; rw [clientResult_readBlockProg]; exact readBitSlice_lt _ _ _ _ _ _
         have hy : y < 2 ^ (c * b) := by
           dsimp only [y]; rw [clientResult_readBlockProg]; exact readBitSlice_lt _ _ _ _ _ _
         have hxor : x ^^^ y < 2 ^ (c * b) := Nat.xor_lt_two_pow hx hy
         have hd_le : s.mem (fdTbl + (x ^^^ y)) ≤ c := by
           rw [hfd _ hxor]; exact (firstNonzeroChunk_spec (b := b) (len := c) (x := x ^^^ y)).1
         first
           | exact hfitFd.of_le (by omega)
           | exact hfitN.of_le (by omega))
      | (have h1 : (n - pos) * b ≤ c * b := Nat.mul_le_mul_right b (by omega)
         set x := (Memory.spec 0).clientResult s
           (readBlockProg (((base, pos - p), (b, w)), (n - pos) * b))
         set y := (Memory.spec 0).clientResult s
           (readBlockProg (((base, pos), (b, w)), (n - pos) * b))
         have hx : x < 2 ^ (c * b) := by
           dsimp only [x]; rw [clientResult_readBlockProg]
           exact lt_of_lt_of_le (readBitSlice_lt _ _ _ _ _ _)
             (Nat.pow_le_pow_right (by decide) h1)
         have hy : y < 2 ^ (c * b) := by
           dsimp only [y]; rw [clientResult_readBlockProg]
           exact lt_of_lt_of_le (readBitSlice_lt _ _ _ _ _ _)
             (Nat.pow_le_pow_right (by decide) h1)
         have hxor : x ^^^ y < 2 ^ (c * b) := Nat.xor_lt_two_pow hx hy
         exact hfitFd.of_le (by omega))

/-- Uniform `Realizes .exact` (`¬ReadsWidth`) certificate for `packedPerRightProg`. -/
theorem realizes_packedPerRightProg :
    Realizes .exact packedPerRightProg
      (WordEncoding.encode (α := ((((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s ↦
        let (((((base, n), (b, ww)), (c, fdTbl)), p), pos) := d
        w = ww ∧ 1 ≤ w ∧ 1 ≤ b ∧ 1 ≤ c ∧ c * b < w ∧ p ≤ pos ∧ pos ≤ n ∧
        Fits w (base + packedWords n b w) ∧
        Fits w (fdTbl + 2 ^ (c * b) + 2) ∧
        Fits w (n + c + 2) ∧
        ∀ x < 2 ^ (c * b), s.mem (fdTbl + x) = firstNonzeroChunk b c x)
      (fun d s ↦
        let (((((base, n), (b, w)), (c, _)), p), pos) := d
        perExtR (readPacked base b w s.mem) n p pos / c + 1) := by
  unfold packedPerRightProg
  realize [realizes_packedPerRightStep]
  all_goals
    rcases d with ⟨⟨⟨⟨⟨base, n⟩, ⟨b, ww⟩⟩, ⟨c, fdTbl⟩⟩, p⟩, pos⟩
    rcases h with ⟨rfl, hw1, hb1, hc1, hcb, hppos, hposn, hfitB, hfitFd, hfitN, hfd⟩
    try dsimp only
  all_goals
    try first
      | omega
      | exact Nat.one_lt_two_pow (by omega)
  · apply whileSafe_of_measure
      (guard := fun _ (st : ℕ × ℕ) ↦ 0 < st.2)
      (I := fun (st : ℕ × ℕ) sc ↦ (p ≤ st.1 ∧ st.1 ≤ n) ∧ sc.mem = s.mem)
      (rank := fun (st : ℕ × ℕ) _ ↦ if 0 < st.2 then (n - st.1) / c + 1 else 0)
    · intro st _ _ hr; split_ifs at hr with hpos
      · omega
    · intro st sc ⟨⟨hp1, hpn⟩, hmeq⟩ hgd _
      refine ⟨⟨rfl, hw1, hb1, hc1, hcb, hp1, hpn, hfitB, hfitFd, hfitN,
        fun x hx ↦ by rw [hmeq]; exact hfd x hx⟩, ⟨?_, ?_⟩, ?_⟩
      · unfold packedPerRightStep; dsimp only
        by_cases hfull : st.1 + c ≤ n
        · simp only [hfull, ↓reduceIte]
          rw [StateTransitionSpec.clientResult_bind, clientState_readBlockProg,
            StateTransitionSpec.clientResult_bind, clientState_readBlockProg,
            StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read]
          set x := (Memory.spec 0).clientResult sc
            (readBlockProg (((base, st.1 - p), (b, w)), c * b))
          set y := (Memory.spec 0).clientResult sc
            (readBlockProg (((base, st.1), (b, w)), c * b))
          have hxor : x ^^^ y < 2 ^ (c * b) := Nat.xor_lt_two_pow
            (by dsimp only [x]; rw [clientResult_readBlockProg]
                exact readBitSlice_lt _ _ _ _ _ _)
            (by dsimp only [y]; rw [clientResult_readBlockProg]
                exact readBitSlice_lt _ _ _ _ _ _)
          have hd_le : sc.mem (fdTbl + (x ^^^ y)) ≤ c := by
            rw [hmeq, hfd _ hxor]; exact (firstNonzeroChunk_spec).1
          split_ifs <;> (rw [StateTransitionSpec.clientResult_pure]; exact ⟨by omega, by omega⟩)
        · by_cases hlt : st.1 < n
          · simp only [hfull, hlt, ↓reduceIte]
            rw [StateTransitionSpec.clientResult_bind, clientState_readBlockProg,
              StateTransitionSpec.clientResult_bind, clientState_readBlockProg,
              StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read]
            split_ifs <;> (rw [StateTransitionSpec.clientResult_pure]; exact ⟨by omega, by omega⟩)
          · simp only [hfull, hlt, ↓reduceIte, StateTransitionSpec.clientResult_pure]
            exact ⟨by omega, by omega⟩
      · unfold packedPerRightStep; dsimp only
        by_cases hfull : st.1 + c ≤ n
        · simp only [hfull, ↓reduceIte]
          rw [StateTransitionSpec.clientState_bind, clientState_readBlockProg,
            StateTransitionSpec.clientState_bind, clientState_readBlockProg,
            StateTransitionSpec.clientState_bind, clientState_read]
          split_ifs <;> (rw [StateTransitionSpec.clientState_pure]; exact hmeq)
        · by_cases hlt : st.1 < n
          · simp only [hfull, hlt, ↓reduceIte]
            rw [StateTransitionSpec.clientState_bind, clientState_readBlockProg,
              StateTransitionSpec.clientState_bind, clientState_readBlockProg,
              StateTransitionSpec.clientState_bind, clientState_read]
            split_ifs <;> (rw [StateTransitionSpec.clientState_pure]; exact hmeq)
          · simp only [hfull, hlt, ↓reduceIte]; exact hmeq
      · simp only [hgd, ↓reduceIte]
        unfold packedPerRightStep; dsimp only
        by_cases hfull : st.1 + c ≤ n
        · simp only [hfull, ↓reduceIte]
          rw [StateTransitionSpec.clientResult_bind, clientState_readBlockProg,
            StateTransitionSpec.clientResult_bind, clientState_readBlockProg,
            StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read]
          by_cases hdc : sc.mem (fdTbl +
              ((Memory.spec 0).clientResult sc
                  (readBlockProg (((base, st.1 - p), (b, w)), c * b)) ^^^
                (Memory.spec 0).clientResult sc
                  (readBlockProg (((base, st.1), (b, w)), c * b)))) = c
          · simp only [eq_true hdc, ↓reduceIte, StateTransitionSpec.clientResult_pure,
              Nat.zero_lt_one]
            have : (n - st.1) / c = (n - (st.1 + c)) / c + 1 := by
              rw [show n - st.1 = (n - (st.1 + c)) + c by omega,
                Nat.add_div_right _ (by omega)]
            omega
          · simp only [eq_false hdc, ↓reduceIte, StateTransitionSpec.clientResult_pure,
              Nat.not_lt_zero, Nat.zero_lt_succ]
        · by_cases hlt : st.1 < n
          · simp only [hfull, hlt, ↓reduceIte]
            rw [StateTransitionSpec.clientResult_bind, clientState_readBlockProg,
              StateTransitionSpec.clientResult_bind, clientState_readBlockProg,
              StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read]
            by_cases hdm : sc.mem (fdTbl +
                ((Memory.spec 0).clientResult sc
                    (readBlockProg (((base, st.1 - p), (b, w)), (n - st.1) * b)) ^^^
                  (Memory.spec 0).clientResult sc
                    (readBlockProg (((base, st.1), (b, w)), (n - st.1) * b)))) < n - st.1
            · simp only [eq_true hdm, ↓reduceIte, StateTransitionSpec.clientResult_pure,
                Nat.not_lt_zero, Nat.zero_lt_succ]
            · simp only [eq_false hdm, ↓reduceIte, StateTransitionSpec.clientResult_pure,
                Nat.not_lt_zero, Nat.zero_lt_succ]
          · simp only [hfull, hlt, ↓reduceIte, StateTransitionSpec.clientResult_pure,
              Nat.not_lt_zero, Nat.zero_lt_succ]
    · exact ⟨⟨hppos, hposn⟩, rfl⟩
    · simp only [Nat.zero_lt_one, ↓reduceIte]
      exact (Nat.add_le_add_right (Nat.div_le_div_right (Nat.sub_le _ _)) 1).trans (by omega)
  · set frDummy := max (base + packedWords n b w) (fdTbl + 2 ^ (c * b))
    have hL := packedPerRightLoop_spec (w := w) (base := base) (n := n) (b := b) (c := c)
      (fdTbl := fdTbl) (p := p) (s := ⟨s.mem, frDummy⟩) hb1 hc1 hcb
      (le_max_left _ _) (le_max_right _ _) hfd (n / c + 2) pos hppos hposn
      ((Nat.add_le_add_right (Nat.div_le_div_right (Nat.sub_le _ _)) 1).trans (by omega))
    have hww_irrel : ∀ fuel st (s1 s2 : Memory.State), s1.mem = s2.mem →
        whileWork (fun _ (st : ℕ × ℕ) ↦ 0 < st.2) packedPerRightStep (fun _ _ ↦ 0)
          ((((base, n), (b, w)), (c, fdTbl)), p) fuel st s1 =
        whileWork (fun _ (st : ℕ × ℕ) ↦ 0 < st.2) packedPerRightStep (fun _ _ ↦ 0)
          ((((base, n), (b, w)), (c, fdTbl)), p) fuel st s2 := by
      intro fuel; induction fuel with
      | zero => intro _ _ _ _; rfl
      | succ fuel ih =>
        intro st s1 s2 hmeq; simp only [whileWork]; split_ifs
        · have hst1 : ∀ sc : Memory.State, (Memory.spec 0).clientState sc
              (packedPerRightStep (((((base, n), (b, w)), (c, fdTbl)), p), st)) = sc := by
            intro sc; unfold packedPerRightStep; dsimp only; split_ifs <;> first
              | rw [StateTransitionSpec.clientState_pure]
              | (rw [StateTransitionSpec.clientState_bind, clientState_readBlockProg,
                   StateTransitionSpec.clientState_bind, clientState_readBlockProg,
                   StateTransitionSpec.clientState_bind, clientState_read]
                 split_ifs <;> rw [StateTransitionSpec.clientState_pure])
          have hres1 : (Memory.spec 0).clientResult s1
              (packedPerRightStep (((((base, n), (b, w)), (c, fdTbl)), p), st)) =
              (Memory.spec 0).clientResult s2
              (packedPerRightStep (((((base, n), (b, w)), (c, fdTbl)), p), st)) := by
            unfold packedPerRightStep; dsimp only; split_ifs <;> first
              | rfl
              | (repeat rw [StateTransitionSpec.clientResult_bind]
                 repeat rw [clientState_readBlockProg]
                 repeat rw [clientResult_readBlockProg]
                 repeat rw [clientState_read]
                 repeat rw [clientResult_read]
                 rw [hmeq]; split_ifs <;> simp only [StateTransitionSpec.clientResult_pure])
          rw [hst1 s1, hst1 s2, hres1, ih _ s1 s2 hmeq]
        · rfl
    exact le_of_eq ((hww_irrel (n / c + 2) (pos, 1) s ⟨s.mem, frDummy⟩ rfl).trans hL.2.2.2.2)

/-! ## 2. `packedPerLeftProg` (Leftward Period-`p` Extension) -/

/-- One `c`-chunk step of leftward period-`p` extension using `tzTbl`. -/
@[expose] def packedPerLeftStep
    (d : ((((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) :=
  let (((((base, _n), (b, w)), (c, tzTbl)), p), (pos, _cont)) := d
  if c ≤ pos then do
    let x ← readBlockProg (((base, pos - c), (b, w)), c * b)
    let y ← readBlockProg (((base, pos - c + p), (b, w)), c * b)
    let diff ← Memory.read (tzTbl + (x ^^^ y))
    if diff = c then pure (pos - c, 1)
    else pure (pos - diff, 0)
  else if 0 < pos then do
    let x ← readBlockProg (((base, 0), (b, w)), pos * b)
    let y ← readBlockProg (((base, p), (b, w)), pos * b)
    let shifted := (x ^^^ y) <<< ((c - pos) * b)
    let diff ← Memory.read (tzTbl + shifted)
    if diff < pos then pure (pos - diff, 0)
    else pure (0, 0)
  else pure (0, 0)

/-- Leftward period-`p` extension from `pos` (`pos + p ≤ n`) in `O(1 + dist / c)` time. -/
def packedPerLeftProg
    (d : ((((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ) × ℕ) : Memory.Prog ℕ :=
  let (cfg, pos) := d
  let n := cfg.1.1.1.2
  let c := cfg.1.2.1
  do
    let res ← boundedWhile (fun _ st ↦ 0 < st.2) packedPerLeftStep cfg (n / c + 2) (pos, 1)
    pure res.1

private theorem packedPerLeftLoop_spec {w base n b c tzTbl p : ℕ} {s : Memory.State}
    (hb : 0 < b) (hc : 1 ≤ c) (hcb : c * b < w)
    (hpack : base + packedWords n b w ≤ s.frontier)
    (htz_front : tzTbl + 2 ^ (c * b) ≤ s.frontier)
    (htz : ∀ x < 2 ^ (c * b), s.mem (tzTbl + x) = trailZeroChunks b c x) :
    ∀ fuel pos, pos + p ≤ n → pos / c + 1 ≤ fuel →
      let cfg := ((((base, n), (b, w)), (c, tzTbl)), p)
      let prog := boundedWhile (fun _ (st : ℕ × ℕ) ↦ 0 < st.2) packedPerLeftStep cfg fuel (pos, 1)
      let dist := perExtL (readPacked base b w s.mem) p pos
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
      memoryCost prog s ≤ 5 * (dist / c + 1) ∧
      (Memory.spec 0).clientState s prog = s ∧
      (Memory.spec 0).clientResult s prog = (pos - dist, 0) ∧
      whileWork (fun _ (st : ℕ × ℕ) ↦ 0 < st.2) packedPerLeftStep (fun _ _ ↦ 0)
        cfg fuel (pos, 1) s = dist / c + 1 := by
  intro fuel; induction fuel with
  | zero => intro pos _ h; have := Nat.zero_le (pos / c); omega
  | succ fuel ih =>
    intro pos hposp hfuel
    set cfg := ((((base, n), (b, w)), (c, tzTbl)), p)
    set f := readPacked base b w s.mem
    have hstop : ∀ q,
        let prog := boundedWhile (fun _ (st : ℕ × ℕ) ↦ 0 < st.2) packedPerLeftStep cfg fuel (q, 0)
        (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
        memoryCost prog s = 0 ∧
        (Memory.spec 0).clientState s prog = s ∧
        (Memory.spec 0).clientResult s prog = (q, 0) ∧
        whileWork (fun _ (st : ℕ × ℕ) ↦ 0 < st.2) packedPerLeftStep (fun _ _ ↦ 0)
          cfg fuel (q, 0) s = 0 := fun q ↦ by
      cases fuel with
      | zero =>
        exact ⟨validHistory_pure w s _, memoryCost_pure _ s,
          by rw [boundedWhile, StateTransitionSpec.clientState_pure],
          by rw [boundedWhile, StateTransitionSpec.clientResult_pure], rfl⟩
      | succ fuel' =>
        simp only [boundedWhile, whileWork, lt_self_iff_false, ↓reduceIte]
        exact ⟨validHistory_pure w s _, memoryCost_pure _ s,
          by rw [StateTransitionSpec.clientState_pure],
          by rw [StateTransitionSpec.clientResult_pure], trivial⟩
    simp only [boundedWhile, show (0 : ℕ) < 1 by decide, ↓reduceIte, whileWork]
    by_cases hfull : c ≤ pos
    · set x := readBitSlice base (wordOffset b w (pos - c)) (bitOffset b w (pos - c)) (c * b) w
        s.mem
      set y := readBitSlice base (wordOffset b w (pos - c + p)) (bitOffset b w (pos - c + p))
        (c * b) w s.mem
      have hxor : x ^^^ y < 2 ^ (c * b) :=
        Nat.xor_lt_two_pow (readBitSlice_lt _ _ _ _ _ _) (readBitSlice_lt _ _ _ _ _ _)
      have htz_xy : s.mem (tzTbl + (x ^^^ y)) = trailZeroChunks b c (x ^^^ y) := htz _ hxor
      set d := trailZeroChunks b c (x ^^^ y)
      have hd_spec := trailZeroChunks_spec (b := b) (len := c) (x := x ^^^ y)
      have hchunk := readBitSlice_chunk_xor_right (base := base) (b := b) (w := w) (len := c)
        (pos1 := pos - c) (pos2 := pos - c + p) (mem := s.mem) hb hcb
      have hst_hv : (Memory.spec w).ValidHistory s
          ((Memory.spec w).clientHistory s (packedPerLeftStep (cfg, (pos, 1)))) := by
        unfold packedPerLeftStep; dsimp only [cfg]; simp only [hfull, ↓reduceIte]
        refine validHistory_bind_step
          (validHistory_readBlockProg (N := n) (by omega) (by omega) hpack) ?_
        rw [clientState_readBlockProg, clientResult_readBlockProg]
        refine validHistory_bind_step
          (validHistory_readBlockProg (N := n) (by omega) (by omega) hpack) ?_
        rw [clientState_readBlockProg, clientResult_readBlockProg]
        have htz_lt : tzTbl + (x ^^^ y) < s.frontier := by omega
        refine validHistory_read_bind htz_lt ?_
        split_ifs <;> exact validHistory_pure w _ _
      have hst_cost : memoryCost (packedPerLeftStep (cfg, (pos, 1))) s ≤ 5 := by
        unfold packedPerLeftStep; dsimp only [cfg]; simp only [hfull, ↓reduceIte]
        rw [memoryCost_bind', memoryCost_readBlockProg, clientState_readBlockProg,
          memoryCost_bind', memoryCost_readBlockProg, clientState_readBlockProg,
          memoryCost_bind', memoryCost_read, clientState_read, clientResult_read]
        split_ifs <;> rw [memoryCost_pure]
      have hst_st : (Memory.spec 0).clientState s (packedPerLeftStep (cfg, (pos, 1))) = s := by
        unfold packedPerLeftStep; dsimp only [cfg]; simp only [hfull, ↓reduceIte]
        rw [StateTransitionSpec.clientState_bind, clientState_readBlockProg,
          StateTransitionSpec.clientState_bind, clientState_readBlockProg,
          StateTransitionSpec.clientState_bind, clientState_read, clientResult_read]
        split_ifs <;> rw [StateTransitionSpec.clientState_pure]
      have hst_res : (Memory.spec 0).clientResult s (packedPerLeftStep (cfg, (pos, 1))) =
          if d = c then (pos - c, 1) else (pos - d, 0) := by
        unfold packedPerLeftStep; dsimp only [cfg]; simp only [hfull, ↓reduceIte]
        rw [StateTransitionSpec.clientResult_bind, clientState_readBlockProg,
          clientResult_readBlockProg, StateTransitionSpec.clientResult_bind,
          clientState_readBlockProg, clientResult_readBlockProg,
          StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read, htz_xy]
        split_ifs <;> rw [StateTransitionSpec.clientResult_pure]
      rw [hst_st, hst_res]
      by_cases hdc : d = c
      · simp only [hdc, ↓reduceIte]
        have hmatch : ∀ t < c, f (pos - 1 - t) = f (pos - 1 - t + p) := fun t ht ↦ by
          have heq :=
            (hchunk (c - 1 - t) (by omega)).mp (hd_spec.2.1 (c - 1 - t) (by omega) (by omega))
          have h1 : pos - c + (c - 1 - t) = pos - 1 - t := by omega
          have h2 : pos - c + p + (c - 1 - t) = pos - 1 - t + p := by omega
          rw [h1, h2] at heq; exact heq
        have hdist : perExtL f p pos = c + perExtL f p (pos - c) := perExtL_add_c hfull hmatch
        have hdiv : perExtL f p pos / c = perExtL f p (pos - c) / c + 1 := by
          rw [hdist, Nat.add_comm c, Nat.add_div_right _ (by omega)]
        have hfuel' : (pos - c) / c + 1 ≤ fuel := by
          have : pos / c = (pos - c) / c + 1 := by
            conv_lhs => rw [show pos = (pos - c) + c by omega, Nat.add_div_right _ (by omega)]
          omega
        have ih' := ih (pos - c) (by omega) hfuel'
        refine ⟨validHistory_bind_step hst_hv (by
            rw [hst_st, hst_res]; simp only [hdc, ↓reduceIte]; exact ih'.1),
          by rw [memoryCost_bind', hst_st, hst_res]; simp only [hdc, ↓reduceIte]
             have := ih'.2.1; omega,
          by rw [StateTransitionSpec.clientState_bind, hst_st, hst_res]
             simp only [hdc, ↓reduceIte]; exact ih'.2.2.1,
          by rw [StateTransitionSpec.clientResult_bind, hst_st, hst_res]
             simp only [hdc, ↓reduceIte, ih'.2.2.2.1, hdist, Nat.sub_sub],
          by rw [ih'.2.2.2.2, hdiv]; omega⟩
      · simp only [hdc, ↓reduceIte]
        have hd_lt : d < c := by omega
        have hdist : perExtL f p pos = d := by
          apply perExtL_eq_of_match (by omega)
          · intro t ht
            have heq := (hchunk (c - 1 - t) (by omega)).mp
              (hd_spec.2.1 (c - 1 - t) (by omega) (by omega))
            have h1 : pos - c + (c - 1 - t) = pos - 1 - t := by omega
            have h2 : pos - c + p + (c - 1 - t) = pos - 1 - t + p := by omega
            rw [h1, h2] at heq; exact heq
          · right
            have hne := mt (hchunk (c - 1 - d) (by omega)).mpr (hd_spec.2.2 hd_lt)
            have h1 : pos - c + (c - 1 - d) = pos - 1 - d := by omega
            have h2 : pos - c + p + (c - 1 - d) = pos - 1 - d + p := by omega
            rw [h1, h2] at hne; exact hne
        have hdiv0 : perExtL f p pos / c = 0 := by rw [hdist]; exact Nat.div_eq_of_lt hd_lt
        have hs0 := hstop (pos - d)
        refine ⟨validHistory_bind_step hst_hv (by
            rw [hst_st, hst_res]; simp only [hdc, ↓reduceIte]; exact hs0.1),
          by rw [memoryCost_bind', hst_st, hst_res]; simp only [hdc, ↓reduceIte, hs0.2.1, hdiv0]
             omega,
          by rw [StateTransitionSpec.clientState_bind, hst_st, hst_res]
             simp only [hdc, ↓reduceIte]; exact hs0.2.2.1,
          by rw [StateTransitionSpec.clientResult_bind, hst_st, hst_res]
             simp only [hdc, ↓reduceIte, hs0.2.2.2.1, hdist],
          by rw [hs0.2.2.2.2, hdiv0]⟩
    · by_cases hpos0 : 0 < pos
      · have hpos_lt_c : pos < c := by omega
        have hpb : pos * b < w := lt_of_le_of_lt (Nat.mul_le_mul_right b hpos_lt_c.le) hcb
        set x := readBitSlice base (wordOffset b w 0) (bitOffset b w 0) (pos * b) w s.mem
        set y := readBitSlice base (wordOffset b w p) (bitOffset b w p) (pos * b) w s.mem
        have hx_lt : x < 2 ^ (pos * b) := readBitSlice_lt _ _ _ _ _ _
        have hy_lt : y < 2 ^ (pos * b) := readBitSlice_lt _ _ _ _ _ _
        have hxor_lt : x ^^^ y < 2 ^ (pos * b) := Nat.xor_lt_two_pow hx_lt hy_lt
        set shifted := (x ^^^ y) <<< ((c - pos) * b)
        have hsh_lt : shifted < 2 ^ (c * b) := by
          dsimp only [shifted]; rw [Nat.shiftLeft_eq]
          calc (x ^^^ y) * 2 ^ ((c - pos) * b)
              < 2 ^ (pos * b) * 2 ^ ((c - pos) * b) :=
                Nat.mul_lt_mul_of_pos_right hxor_lt (Nat.two_pow_pos _)
            _ = 2 ^ (pos * b + (c - pos) * b) := (Nat.pow_add 2 _ _).symm
            _ = 2 ^ (c * b) := by rw [← Nat.add_mul, Nat.add_sub_of_le hpos_lt_c.le]
        have htz_sh : s.mem (tzTbl + shifted) = trailZeroChunks b c shifted := htz _ hsh_lt
        have htz_spec := trailZeroChunks_shiftLeft_xor hb hpos0 hpos_lt_c.le hx_lt hy_lt
        have hchunk := readBitSlice_chunk_xor_right (base := base) (b := b) (w := w) (len := pos)
          (pos1 := 0) (pos2 := p) (mem := s.mem) hb hpb
        simp only [Nat.zero_add] at hchunk
        set d := trailZeroChunks b c shifted
        have hdist : perExtL f p pos = min d pos := by
          apply perExtL_eq_of_match (Nat.min_le_right _ _)
          · intro t ht
            have heq := (hchunk (pos - 1 - t) (by omega)).mp (htz_spec.1 t ht)
            have h2 : p + (pos - 1 - t) = pos - 1 - t + p := by omega
            rw [h2] at heq; exact heq
          · by_cases hdp : d < pos
            · right; rw [Nat.min_eq_left hdp.le]
              have h2' := htz_spec.2 (by rw [Nat.min_eq_left hdp.le]; exact hdp)
              rw [Nat.min_eq_left hdp.le] at h2'
              have hne := mt (hchunk (pos - 1 - d) (by omega)).mpr h2'
              have h2 : p + (pos - 1 - d) = pos - 1 - d + p := by omega
              rw [h2] at hne; exact hne
            · left; exact Nat.min_eq_right (by omega)
        have hdiv0 : perExtL f p pos / c = 0 := by
          rw [hdist]; exact Nat.div_eq_of_lt (by omega)
        have hst_hv : (Memory.spec w).ValidHistory s
            ((Memory.spec w).clientHistory s (packedPerLeftStep (cfg, (pos, 1)))) := by
          unfold packedPerLeftStep; dsimp only [cfg]; simp only [hfull, hpos0, ↓reduceIte]
          refine validHistory_bind_step
            (validHistory_readBlockProg (N := n) (by omega) (by omega) hpack) ?_
          rw [clientState_readBlockProg, clientResult_readBlockProg]
          refine validHistory_bind_step
            (validHistory_readBlockProg (N := n) (by omega) (by omega) hpack) ?_
          rw [clientState_readBlockProg, clientResult_readBlockProg]
          refine validHistory_read_bind (by change tzTbl + shifted < s.frontier; omega) ?_
          split_ifs <;> exact validHistory_pure w _ _
        have hst_cost : memoryCost (packedPerLeftStep (cfg, (pos, 1))) s ≤ 5 := by
          unfold packedPerLeftStep; dsimp only [cfg]; simp only [hfull, hpos0, ↓reduceIte]
          rw [memoryCost_bind', memoryCost_readBlockProg, clientState_readBlockProg,
            memoryCost_bind', memoryCost_readBlockProg, clientState_readBlockProg,
            memoryCost_bind', memoryCost_read, clientState_read, clientResult_read]
          split_ifs <;> rw [memoryCost_pure]
        have hst_st : (Memory.spec 0).clientState s (packedPerLeftStep (cfg, (pos, 1))) = s := by
          unfold packedPerLeftStep; dsimp only [cfg]; simp only [hfull, hpos0, ↓reduceIte]
          rw [StateTransitionSpec.clientState_bind, clientState_readBlockProg,
            StateTransitionSpec.clientState_bind, clientState_readBlockProg,
            StateTransitionSpec.clientState_bind, clientState_read, clientResult_read]
          split_ifs <;> rw [StateTransitionSpec.clientState_pure]
        have hst_res : (Memory.spec 0).clientResult s (packedPerLeftStep (cfg, (pos, 1))) =
            (pos - min d pos, 0) := by
          unfold packedPerLeftStep; dsimp only [cfg]; simp only [hfull, hpos0, ↓reduceIte]
          rw [StateTransitionSpec.clientResult_bind, clientState_readBlockProg,
            clientResult_readBlockProg, StateTransitionSpec.clientResult_bind,
            clientState_readBlockProg, clientResult_readBlockProg,
            StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read]
          change (Memory.spec 0).clientResult s
            (if s.mem (tzTbl + shifted) < pos then pure (pos - s.mem (tzTbl + shifted), 0)
             else pure (0, 0)) = _
          rw [htz_sh]; split_ifs with hdp
          · rw [StateTransitionSpec.clientResult_pure, Nat.min_eq_left hdp.le]
          · rw [StateTransitionSpec.clientResult_pure, Nat.min_eq_right (by omega), Nat.sub_self]
        have hs0 := hstop (pos - min d pos)
        rw [hst_st, hst_res]
        refine ⟨validHistory_bind_step hst_hv (by rw [hst_st, hst_res]; exact hs0.1),
          by rw [memoryCost_bind', hst_st, hst_res, hs0.2.1, hdiv0]; omega,
          by rw [StateTransitionSpec.clientState_bind, hst_st, hst_res]; exact hs0.2.2.1,
          by rw [StateTransitionSpec.clientResult_bind, hst_st, hst_res, hs0.2.2.2.1, hdist],
          by rw [hs0.2.2.2.2, hdiv0]⟩
      · have hp0 : pos = 0 := by omega
        subst hp0
        have hdist0 : perExtL f p 0 = 0 := rfl
        have hst_eq : packedPerLeftStep (cfg, (0, 1)) = pure (0, 0) := by
          unfold packedPerLeftStep; dsimp only [cfg]; simp only [hfull, hpos0, ↓reduceIte]
        have hs0 := hstop 0
        rw [hst_eq, StateTransitionSpec.clientState_pure, StateTransitionSpec.clientResult_pure]
        refine ⟨validHistory_bind_step (validHistory_pure w s _)
            (by rw [StateTransitionSpec.clientState_pure, StateTransitionSpec.clientResult_pure]
                exact hs0.1),
          by rw [memoryCost_bind', memoryCost_pure, StateTransitionSpec.clientState_pure,
              StateTransitionSpec.clientResult_pure, hs0.2.1, hdist0]; simp,
          by rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure,
              StateTransitionSpec.clientResult_pure]; exact hs0.2.2.1,
          by rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientState_pure,
              StateTransitionSpec.clientResult_pure, hs0.2.2.2.1, hdist0],
          by rw [hs0.2.2.2.2, hdist0]; simp⟩

/-- Exact specification of `packedPerLeftProg`: read-only, `O(1 + dist / c)` cost, returns
`pos - perExtL (readPacked base b w s.mem) p pos`. -/
theorem packedPerLeftProg_spec {w base n b c tzTbl p pos : ℕ} {s : Memory.State}
    (hb : 0 < b) (hc : 1 ≤ c) (hcb : c * b < w) (hposp : pos + p ≤ n)
    (hpack : base + packedWords n b w ≤ s.frontier)
    (htz_front : tzTbl + 2 ^ (c * b) ≤ s.frontier)
    (htz : ∀ x < 2 ^ (c * b), s.mem (tzTbl + x) = trailZeroChunks b c x) :
    let prog := packedPerLeftProg (((((base, n), (b, w)), (c, tzTbl)), p), pos)
    let dist := perExtL (readPacked base b w s.mem) p pos
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 5 * (dist / c + 1) ∧
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog = pos - dist := by
  have hL := packedPerLeftLoop_spec hb hc hcb hpack htz_front htz (n / c + 2) pos hposp
    (by have := Nat.div_le_div_right (c := c) (show pos ≤ n by omega); omega)
  unfold packedPerLeftProg; dsimp only
  exact ⟨validHistory_bind_step hL.1 (validHistory_pure w _ _),
    by rw [memoryCost_bind', hL.2.2.1, memoryCost_pure, Nat.add_zero]; exact hL.2.1,
    by rw [StateTransitionSpec.clientState_bind, hL.2.2.1, StateTransitionSpec.clientState_pure],
    by rw [StateTransitionSpec.clientResult_bind, hL.2.2.1, StateTransitionSpec.clientResult_pure,
        hL.2.2.2.1]⟩

private theorem realizes_packedPerLeftStep :
    Realizes .exact packedPerLeftStep
      (WordEncoding.encode (α := ((((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d s ↦
        let (((((base, n), (b, ww)), (c, tzTbl)), p), (pos, _cont)) := d
        w = ww ∧ 1 ≤ w ∧ 1 ≤ b ∧ 1 ≤ c ∧ c * b < w ∧ pos + p ≤ n ∧
        Fits w (base + packedWords n b w) ∧
        Fits w (tzTbl + 2 ^ (c * b) + 2) ∧
        Fits w (n + c + 2) ∧
        ∀ x < 2 ^ (c * b), s.mem (tzTbl + x) = trailZeroChunks b c x)
      (fun _ _ ↦ 0) := by
  unfold packedPerLeftStep
  realize [realizes_readBlockProg]
  all_goals
    rcases d with ⟨⟨⟨⟨⟨base, n⟩, ⟨b, ww⟩⟩, ⟨c, tzTbl⟩⟩, p⟩, ⟨pos, cont⟩⟩
    rcases h with ⟨rfl, hw1, hb1, hc1, hcb, hposp, hfitB, hfitTz, hfitN, htz⟩
    dsimp only at *
    repeat rw [clientState_readBlockProg] at *
    have hb_lt : b < w := by
      have : 1 * b ≤ c * b := Nat.mul_le_mul_right b hc1; omega
    first
      | omega
      | exact hfitN.of_le (by omega)
      | exact lt_trans hcb Nat.lt_two_pow_self
      | exact ⟨n, rfl, hw1, by omega, hcb, by omega, hfitB⟩
      | (have h1 : pos * b ≤ c * b := Nat.mul_le_mul_right b (by omega)
         first
           | omega
           | exact lt_trans (by omega) Nat.lt_two_pow_self
           | exact ⟨n, rfl, hw1, by omega, by omega, by omega, hfitB⟩)
      | (have h1 : (c - pos) * b ≤ c * b := Nat.mul_le_mul_right b (by omega)
         first | omega | exact lt_trans (by omega) Nat.lt_two_pow_self)
      | (set x := (Memory.spec 0).clientResult s (readBlockProg (((base, pos - c), (b, w)), c * b))
         set y := (Memory.spec 0).clientResult s
           (readBlockProg (((base, pos - c + p), (b, w)), c * b))
         have hx : x < 2 ^ (c * b) := by
           dsimp only [x]; rw [clientResult_readBlockProg]; exact readBitSlice_lt _ _ _ _ _ _
         have hy : y < 2 ^ (c * b) := by
           dsimp only [y]; rw [clientResult_readBlockProg]; exact readBitSlice_lt _ _ _ _ _ _
         have hxor : x ^^^ y < 2 ^ (c * b) := Nat.xor_lt_two_pow hx hy
         have hd_le : s.mem (tzTbl + (x ^^^ y)) ≤ c := by
           rw [htz _ hxor]; exact (trailZeroChunks_spec (b := b) (len := c) (x := x ^^^ y)).1
         first
           | exact hfitTz.of_le (by omega)
           | omega)
      | (set x := (Memory.spec 0).clientResult s (readBlockProg (((base, 0), (b, w)), pos * b))
         set y := (Memory.spec 0).clientResult s (readBlockProg (((base, p), (b, w)), pos * b))
         have hx : x < 2 ^ (pos * b) := by
           dsimp only [x]; rw [clientResult_readBlockProg]; exact readBitSlice_lt _ _ _ _ _ _
         have hy : y < 2 ^ (pos * b) := by
           dsimp only [y]; rw [clientResult_readBlockProg]; exact readBitSlice_lt _ _ _ _ _ _
         have hxor : x ^^^ y < 2 ^ (pos * b) := Nat.xor_lt_two_pow hx hy
         have hsh : (x ^^^ y) <<< ((c - pos) * b) < 2 ^ (c * b) := by
           rw [Nat.shiftLeft_eq]
           calc _ < 2 ^ (pos * b) * 2 ^ ((c - pos) * b) :=
                 Nat.mul_lt_mul_of_pos_right hxor (Nat.two_pow_pos _)
             _ = 2 ^ (pos * b + (c - pos) * b) := (Nat.pow_add 2 _ _).symm
             _ = 2 ^ (c * b) := by rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]
         exact hfitTz.of_le (by omega))

/-- Uniform `Realizes .exact` (`¬ReadsWidth`) certificate for `packedPerLeftProg`. -/
theorem realizes_packedPerLeftProg :
    Realizes .exact packedPerLeftProg
      (WordEncoding.encode (α := ((((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s ↦
        let (((((base, n), (b, ww)), (c, tzTbl)), p), pos) := d
        w = ww ∧ 1 ≤ w ∧ 1 ≤ b ∧ 1 ≤ c ∧ c * b < w ∧ pos + p ≤ n ∧
        Fits w (base + packedWords n b w) ∧
        Fits w (tzTbl + 2 ^ (c * b) + 2) ∧
        Fits w (n + c + 2) ∧
        ∀ x < 2 ^ (c * b), s.mem (tzTbl + x) = trailZeroChunks b c x)
      (fun d s ↦
        let (((((base, _n), (b, w)), (c, _)), p), pos) := d
        perExtL (readPacked base b w s.mem) p pos / c + 1) := by
  unfold packedPerLeftProg
  realize [realizes_packedPerLeftStep]
  all_goals
    rcases d with ⟨⟨⟨⟨⟨base, n⟩, ⟨b, ww⟩⟩, ⟨c, tzTbl⟩⟩, p⟩, pos⟩
    rcases h with ⟨rfl, hw1, hb1, hc1, hcb, hposp, hfitB, hfitTz, hfitN, htz⟩
    try dsimp only
  all_goals
    try first
      | omega
      | exact Nat.one_lt_two_pow (by omega)
  · apply whileSafe_of_measure
      (guard := fun _ (st : ℕ × ℕ) ↦ 0 < st.2)
      (I := fun (st : ℕ × ℕ) sc ↦ st.1 + p ≤ n ∧ sc.mem = s.mem)
      (rank := fun (st : ℕ × ℕ) _ ↦ if 0 < st.2 then st.1 / c + 1 else 0)
    · intro st _ _ hr; split_ifs at hr with hpos
      · omega
    · intro st sc ⟨hsp, hmeq⟩ hgd _
      refine ⟨⟨rfl, hw1, hb1, hc1, hcb, hsp, hfitB, hfitTz, hfitN,
        fun x hx ↦ by rw [hmeq]; exact htz x hx⟩, ⟨?_, ?_⟩, ?_⟩
      · unfold packedPerLeftStep; dsimp only
        by_cases hfull : c ≤ st.1
        · simp only [hfull, ↓reduceIte]
          rw [StateTransitionSpec.clientResult_bind, clientState_readBlockProg,
            StateTransitionSpec.clientResult_bind, clientState_readBlockProg,
            StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read]
          split_ifs <;> (rw [StateTransitionSpec.clientResult_pure]; omega)
        · by_cases hpos0 : 0 < st.1
          · simp only [hfull, hpos0, ↓reduceIte]
            rw [StateTransitionSpec.clientResult_bind, clientState_readBlockProg,
              StateTransitionSpec.clientResult_bind, clientState_readBlockProg,
              StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read]
            split_ifs <;> (rw [StateTransitionSpec.clientResult_pure]; omega)
          · simp only [hfull, hpos0, ↓reduceIte, StateTransitionSpec.clientResult_pure]; omega
      · unfold packedPerLeftStep; dsimp only
        by_cases hfull : c ≤ st.1
        · simp only [hfull, ↓reduceIte]
          rw [StateTransitionSpec.clientState_bind, clientState_readBlockProg,
            StateTransitionSpec.clientState_bind, clientState_readBlockProg,
            StateTransitionSpec.clientState_bind, clientState_read]
          split_ifs <;> (rw [StateTransitionSpec.clientState_pure]; exact hmeq)
        · by_cases hpos0 : 0 < st.1
          · simp only [hfull, hpos0, ↓reduceIte]
            rw [StateTransitionSpec.clientState_bind, clientState_readBlockProg,
              StateTransitionSpec.clientState_bind, clientState_readBlockProg,
              StateTransitionSpec.clientState_bind, clientState_read]
            split_ifs <;> (rw [StateTransitionSpec.clientState_pure]; exact hmeq)
          · simp only [hfull, hpos0, ↓reduceIte]; exact hmeq
      · simp only [hgd, ↓reduceIte]
        unfold packedPerLeftStep; dsimp only
        by_cases hfull : c ≤ st.1
        · simp only [hfull, ↓reduceIte]
          rw [StateTransitionSpec.clientResult_bind, clientState_readBlockProg,
            StateTransitionSpec.clientResult_bind, clientState_readBlockProg,
            StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read]
          by_cases hdc : sc.mem (tzTbl +
              ((Memory.spec 0).clientResult sc
                  (readBlockProg (((base, st.1 - c), (b, w)), c * b)) ^^^
                (Memory.spec 0).clientResult sc
                  (readBlockProg (((base, st.1 - c + p), (b, w)), c * b)))) = c
          · simp only [eq_true hdc, StateTransitionSpec.clientResult_pure,
              Nat.zero_lt_one, ↓reduceIte]
            have : st.1 / c = (st.1 - c) / c + 1 := by
              conv_lhs => rw [show st.1 = (st.1 - c) + c by omega, Nat.add_div_right _ (by omega)]
            omega
          · simp only [eq_false hdc, ↓reduceIte, StateTransitionSpec.clientResult_pure,
              Nat.not_lt_zero, Nat.zero_lt_succ]
        · by_cases hpos0 : 0 < st.1
          · simp only [hfull, hpos0, ↓reduceIte]
            rw [StateTransitionSpec.clientResult_bind, clientState_readBlockProg,
              StateTransitionSpec.clientResult_bind, clientState_readBlockProg,
              StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read]
            by_cases hdp : sc.mem (tzTbl +
                (((Memory.spec 0).clientResult sc
                    (readBlockProg (((base, 0), (b, w)), st.1 * b)) ^^^
                  (Memory.spec 0).clientResult sc
                    (readBlockProg (((base, p), (b, w)), st.1 * b))) <<<
                  ((c - st.1) * b))) < st.1
            · simp only [eq_true hdp, ↓reduceIte, StateTransitionSpec.clientResult_pure,
                Nat.not_lt_zero, Nat.zero_lt_succ]
            · simp only [eq_false hdp, ↓reduceIte, StateTransitionSpec.clientResult_pure,
                Nat.not_lt_zero, Nat.zero_lt_succ]
          · simp only [hfull, hpos0, ↓reduceIte, StateTransitionSpec.clientResult_pure,
              Nat.not_lt_zero, Nat.zero_lt_succ]
    · exact ⟨hposp, rfl⟩
    · simp only [Nat.zero_lt_one, ↓reduceIte]
      have := Nat.div_le_div_right (c := c) (show pos ≤ n by omega); omega
  · set frDummy := max (base + packedWords n b w) (tzTbl + 2 ^ (c * b))
    have hL := packedPerLeftLoop_spec (w := w) (base := base) (n := n) (b := b) (c := c)
      (tzTbl := tzTbl) (p := p) (s := ⟨s.mem, frDummy⟩) hb1 hc1 hcb
      (le_max_left _ _) (le_max_right _ _) htz (n / c + 2) pos hposp
      (by have := Nat.div_le_div_right (c := c) (show pos ≤ n by omega); omega)
    have hww_irrel : ∀ fuel st (s1 s2 : Memory.State), s1.mem = s2.mem →
        whileWork (fun _ (st : ℕ × ℕ) ↦ 0 < st.2) packedPerLeftStep (fun _ _ ↦ 0)
          ((((base, n), (b, w)), (c, tzTbl)), p) fuel st s1 =
        whileWork (fun _ (st : ℕ × ℕ) ↦ 0 < st.2) packedPerLeftStep (fun _ _ ↦ 0)
          ((((base, n), (b, w)), (c, tzTbl)), p) fuel st s2 := by
      intro fuel; induction fuel with
      | zero => intro _ _ _ _; rfl
      | succ fuel ih =>
        intro st s1 s2 hmeq; simp only [whileWork]; split_ifs
        · have hst1 : ∀ sc : Memory.State, (Memory.spec 0).clientState sc
              (packedPerLeftStep (((((base, n), (b, w)), (c, tzTbl)), p), st)) = sc := by
            intro sc; unfold packedPerLeftStep; dsimp only; split_ifs <;> first
              | rw [StateTransitionSpec.clientState_pure]
              | (rw [StateTransitionSpec.clientState_bind, clientState_readBlockProg,
                   StateTransitionSpec.clientState_bind, clientState_readBlockProg,
                   StateTransitionSpec.clientState_bind, clientState_read]
                 split_ifs <;> rw [StateTransitionSpec.clientState_pure])
          have hres1 : (Memory.spec 0).clientResult s1
              (packedPerLeftStep (((((base, n), (b, w)), (c, tzTbl)), p), st)) =
              (Memory.spec 0).clientResult s2
              (packedPerLeftStep (((((base, n), (b, w)), (c, tzTbl)), p), st)) := by
            unfold packedPerLeftStep; dsimp only; split_ifs <;> first
              | rfl
              | (repeat rw [StateTransitionSpec.clientResult_bind]
                 repeat rw [clientState_readBlockProg]
                 repeat rw [clientResult_readBlockProg]
                 repeat rw [clientState_read]
                 repeat rw [clientResult_read]
                 rw [hmeq]; split_ifs <;> simp only [StateTransitionSpec.clientResult_pure])
          rw [hst1 s1, hst1 s2, hres1, ih _ s1 s2 hmeq]
        · rfl
    exact le_of_eq ((hww_irrel (n / c + 2) (pos, 1) s ⟨s.mem, frDummy⟩ rfl).trans hL.2.2.2.2)

/-- `packedPerRightProg` is unconditionally read-only on memory state. -/
theorem clientState_packedPerRightProg (base n b w c fdTbl p pos : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s
      (packedPerRightProg (((((base, n), (b, w)), (c, fdTbl)), p), pos)) = s := by
  have hgo : ∀ fuel st (u : Memory.State),
      (Memory.spec 0).clientState u
        (boundedWhile (fun _ (st : ℕ × ℕ) ↦ 0 < st.2) packedPerRightStep
          ((((base, n), (b, w)), (c, fdTbl)), p) fuel st) = u := by
    intro fuel; induction fuel with
    | zero => intro _ _; exact StateTransitionSpec.clientState_pure _ _
    | succ fuel ih =>
      intro st u; simp only [boundedWhile]; split_ifs
      · have hst1 : (Memory.spec 0).clientState u
            (packedPerRightStep (((((base, n), (b, w)), (c, fdTbl)), p), st)) = u := by
          unfold packedPerRightStep; dsimp only; split_ifs <;> first
            | exact StateTransitionSpec.clientState_pure _ _
            | (rw [StateTransitionSpec.clientState_bind, clientState_readBlockProg,
                 StateTransitionSpec.clientState_bind, clientState_readBlockProg,
                 StateTransitionSpec.clientState_bind, clientState_read]
               split_ifs <;> rw [StateTransitionSpec.clientState_pure])
        rw [StateTransitionSpec.clientState_bind, hst1]; exact ih _ u
      · exact StateTransitionSpec.clientState_pure _ _
  unfold packedPerRightProg; dsimp only
  rw [StateTransitionSpec.clientState_bind, hgo, StateTransitionSpec.clientState_pure]

/-- `packedPerLeftProg` is unconditionally read-only on memory state. -/
theorem clientState_packedPerLeftProg (base n b w c tzTbl p pos : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s
      (packedPerLeftProg (((((base, n), (b, w)), (c, tzTbl)), p), pos)) = s := by
  have hgo : ∀ fuel st (u : Memory.State),
      (Memory.spec 0).clientState u
        (boundedWhile (fun _ (st : ℕ × ℕ) ↦ 0 < st.2) packedPerLeftStep
          ((((base, n), (b, w)), (c, tzTbl)), p) fuel st) = u := by
    intro fuel; induction fuel with
    | zero => intro _ _; exact StateTransitionSpec.clientState_pure _ _
    | succ fuel ih =>
      intro st u; simp only [boundedWhile]; split_ifs
      · have hst1 : (Memory.spec 0).clientState u
            (packedPerLeftStep (((((base, n), (b, w)), (c, tzTbl)), p), st)) = u := by
          unfold packedPerLeftStep; dsimp only; split_ifs <;> first
            | exact StateTransitionSpec.clientState_pure _ _
            | (rw [StateTransitionSpec.clientState_bind, clientState_readBlockProg,
                 StateTransitionSpec.clientState_bind, clientState_readBlockProg,
                 StateTransitionSpec.clientState_bind, clientState_read]
               split_ifs <;> rw [StateTransitionSpec.clientState_pure])
        rw [StateTransitionSpec.clientState_bind, hst1]; exact ih _ u
      · exact StateTransitionSpec.clientState_pure _ _
  unfold packedPerLeftProg; dsimp only
  rw [StateTransitionSpec.clientState_bind, hgo, StateTransitionSpec.clientState_pure]

/-- The position returned by `packedPerLeftProg` is unconditionally `≤ pos`. -/
theorem clientResult_packedPerLeftProg_le (base n b w c tzTbl p pos : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s
      (packedPerLeftProg (((((base, n), (b, w)), (c, tzTbl)), p), pos)) ≤ pos := by
  have hle_loop : ∀ fuel st (v : Memory.State), st.1 ≤ pos →
      ((Memory.spec 0).clientResult v
        (boundedWhile (fun _ (st : ℕ × ℕ) ↦ 0 < st.2) packedPerLeftStep
          ((((base, n), (b, w)), (c, tzTbl)), p) fuel st)).1 ≤ pos := by
    intro fuel; induction fuel with
    | zero => intro st _ hst; rw [boundedWhile, StateTransitionSpec.clientResult_pure]; exact hst
    | succ fuel ih =>
      intro st v hst; simp only [boundedWhile]; split_ifs
      · rw [StateTransitionSpec.clientResult_bind]
        have hstep_le : ((Memory.spec 0).clientResult v
            (packedPerLeftStep (((((base, n), (b, w)), (c, tzTbl)), p), st))).1 ≤ pos := by
          unfold packedPerLeftStep; dsimp only; split_ifs <;> first
            | (rw [StateTransitionSpec.clientResult_pure]; omega)
            | (rw [StateTransitionSpec.clientResult_bind, clientState_readBlockProg,
                 StateTransitionSpec.clientResult_bind, clientState_readBlockProg,
                 StateTransitionSpec.clientResult_bind, clientState_read]
               split_ifs <;> (rw [StateTransitionSpec.clientResult_pure]; omega))
        exact ih _ _ hstep_le
      · rw [StateTransitionSpec.clientResult_pure]; exact hst
  unfold packedPerLeftProg; dsimp only
  rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
  exact hle_loop _ _ s le_rfl

end Papers.arxiv_2409_14559

end
