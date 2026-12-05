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

public import Papers.arxiv_2409_14559.LinearCovers
public import Papers.arxiv_2409_14559.LongCovers
public import Papers.arxiv_2409_14559.ShortCovers
public import Papers.arxiv_2409_14559.SublinearCoversHelpers
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.ValidProg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sublinear-Time Computation of String Covers (`arXiv:2409.14559`, Theorem 1 & Lemmas 1–2)

This module assembles the unconditional sublinear-time Word RAM algorithms for computing all
covers, short covers, and long covers of a packed length-`n` string `T` over an alphabet of size
`σ`, proving the paper's main upper bounds under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **`allCoversProg`**: computes `Covers(T)` as at most `Nat.log 2 n + 1` pairwise-disjoint
   canonical arithmetic progressions in `O(n * charBits σ / max 1 (Nat.log 2 n) + 1)` Word RAM
   time (equivalently `O(n / log_σ n)` by `sublinear_nat_le_real_logb`). For small
   `c = ⌊log₂ n / (8 * charBits σ)⌋ < 4` it dispatches to `linearCoversProg` (`O(n) = O(n /
   log_σ n)`); for `c ≥ 4` it runs `shortCoversCoreProg`, `mergeShortFlagsIntoAPBufProg`, and
   `longCoversProg`, then compacts the dyadic AP buffer via `packAPBufProg`.
2. **`shortCoversSublinearProg` / `longCoversSublinearProg`**: filter `allCoversProg`'s canonical
   output to the exact paper threshold `c = ⌊(1/6) log_σ n⌋` (`shortCoverLengths T c` and
   `longCoverLengths T c`) in `O(log n)` additional time.
3. **Headline Word RAM Theorems**:
   - **Theorem `\label{thm:main1}`** (`all_covers_sublinear_time`, `main.tex:109-111`),
   - **Lemma `\label{lem:short}`** (`short_covers_sublinear_time`, `main.tex:226-228`),
   - **Lemma `\label{lem:long}`** (`long_covers_sublinear_time`, `main.tex:303-305`).

## Main definitions

* `Papers.arxiv_2409_14559.allCoversProg`: sublinear-time Word RAM program for `Covers(T)`.
* `Papers.arxiv_2409_14559.shortCoversSublinearProg`: sublinear-time program for `SCovers(T)`.
* `Papers.arxiv_2409_14559.longCoversSublinearProg`: sublinear-time program for `LCovers(T)`.

## Main results

* `Papers.arxiv_2409_14559.all_covers_sublinear_time`: **Theorem `\label{thm:main1}`**.
* `Papers.arxiv_2409_14559.short_covers_sublinear_time`: **Lemma `\label{lem:short}`**.
* `Papers.arxiv_2409_14559.long_covers_sublinear_time`: **Lemma `\label{lem:long}`**.
-/

public section

namespace Papers.arxiv_2409_14559

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open scoped Cslib.WordRAM
open Cslib.DataStructure
open Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

/-! ## 1. Pure Arithmetic Bounds for Sublinear Time and Word Width -/

private theorem log_add_one_le_self {n : ℕ} (hn : 1 ≤ n) : Nat.log 2 n + 1 ≤ n := by
  have h1 : Nat.log 2 n < 2 ^ Nat.log 2 n := Nat.lt_two_pow_self
  have h2 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  omega

private theorem two_pow_ge_32_mul {n w : ℕ} (hw : Nat.log 2 n + 6 ≤ w) :
    32 * 2 ^ (Nat.log 2 n + 1) ≤ 2 ^ w ∧ 32 * (n + 1) ≤ 2 ^ w := by
  have h1 : 2 ^ (Nat.log 2 n + 6) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have h2 : 2 ^ (Nat.log 2 n + 6) = 32 * 2 ^ (Nat.log 2 n + 1) := by
    rw [show Nat.log 2 n + 6 = (Nat.log 2 n + 1) + 5 by omega, Nat.pow_add]; ring
  have h3 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
  exact ⟨by omega, by omega⟩

private theorem charBits_lt_width {σ w : ℕ} (hw : 6 ≤ w) (hσw : σ ≤ 2 ^ (w - 1)) :
    charBits σ < w ∧ σ + 1 < 2 ^ w := by
  have hclog : Nat.clog 2 σ ≤ w - 1 := Nat.clog_le_of_le_pow hσw
  have hcb : charBits σ < w := by
    have := charBits_le_of_le (show 1 ≤ w - 1 by omega) hclog; omega
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    conv_lhs => rw [show w = (w - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have h2w : 1 < 2 ^ (w - 1) := Nat.one_lt_two_pow (by omega)
  exact ⟨hcb, by omega⟩

private theorem mul_div_le_mul_div_add (k x d : ℕ) (hd : 0 < d) :
    (k * x) / d ≤ k * (x / d) + k := by
  have hdm := Nat.div_add_mod x d
  have hml := Nat.mod_lt x hd
  have hle : k * x < d * (k * (x / d) + k + 1) := by nlinarith
  have h1 : d * ((k * x) / d) < d * (k * (x / d) + k + 1) :=
    lt_of_le_of_lt (Nat.mul_div_le (k * x) d) hle
  have := (Nat.mul_lt_mul_left hd).mp h1
  omega

private theorem log_sq_le_two_pow_half (k : ℕ) (hk : 32 ≤ k) :
    k * k * (k + 1) ≤ 2 ^ k ∧ k * 2 ^ (k / 2 + 1) ≤ 2 ^ k := by
  have h1 : ∀ m, 32 ≤ m → m * m * (m + 1) ≤ 2 ^ m := by
    intro m hm; induction m with
    | zero => omega
    | succ m ih =>
      by_cases h32 : m < 32
      · have hm32 : m = 31 := by omega
        subst hm32; decide
      · have hm' : 32 ≤ m := by omega
        have hi := ih hm'
        rw [Nat.pow_succ]
        have hstep : (m + 1) * (m + 1) * (m + 1 + 1) ≤ 2 * (m * m * (m + 1)) := by
          have : (m + 1) * (m + 1 + 1) ≤ 2 * (m * m) := by nlinarith
          nlinarith
        omega
  have h2 : ∀ m, 32 ≤ m → m ≤ 2 ^ (m / 2 - 1) := by
    intro m hm; induction m with
    | zero => omega
    | succ m ih =>
      by_cases h32 : m < 32
      · have hm32 : m = 31 := by omega
        subst hm32; decide
      · have hm' : 32 ≤ m := by omega
        by_cases h33 : m = 32
        · subst h33; decide
        · have hi := ih hm'
          have hstep : ∀ q, 16 ≤ q → 2 * q + 1 ≤ 2 ^ (q - 1) := by
            intro q hq; induction q with
            | zero => omega
            | succ q ihq =>
              by_cases h16 : q < 16
              · have : q = 15 := by omega
                subst this; decide
              · have := ihq (by omega)
                rw [show q + 1 - 1 = (q - 1) + 1 by omega, Nat.pow_succ]; omega
          have hq : 16 ≤ (m + 1) / 2 := by omega
          have hq_le := hstep ((m + 1) / 2) hq
          omega
  refine ⟨h1 k hk, ?_⟩
  calc k * 2 ^ (k / 2 + 1) ≤ 2 ^ (k / 2 - 1) * 2 ^ (k / 2 + 1) :=
        Nat.mul_le_mul_right _ (h2 k hk)
    _ = 2 ^ (k / 2 - 1 + (k / 2 + 1)) := (Nat.pow_add 2 _ _).symm
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)

private theorem large_c_bounds {n b : ℕ} (hb : 1 ≤ b) (hc4 : 4 ≤ Nat.log 2 n / (8 * b)) :
    let logn := Nat.log 2 n
    let c := logn / (8 * b)
    32 ≤ logn ∧ 1000 ≤ n ∧ 3 * c ≤ n ∧ 3 * c * b < logn ∧
    2 * (c + 1) * b ≤ 3 * c * b ∧
    2 ^ (3 * c * b) * (c * (2 * c + 3) + 1) ≤ n / c ∧
    2 ^ (2 * (c + 1) * b) * (c + 2) ≤ n / c ∧
    2 ^ (logn / 2 + 1) ≤ n / c ∧
    c * (logn + 1) ≤ n / c ∧
    n / c ≤ 16 * (n * b / max 1 logn + 1) := by
  set logn := Nat.log 2 n
  set c := logn / (8 * b)
  have h8bc : 8 * b * c ≤ logn := Nat.mul_div_le logn (8 * b)
  have hlog32 : 32 ≤ logn := by nlinarith
  have hn0 : n ≠ 0 := by rintro rfl; simp [logn] at hlog32
  have h2pow : 2 ^ logn ≤ n := Nat.pow_log_le_self 2 hn0
  have hn1000 : 1000 ≤ n :=
    le_trans (show 1000 ≤ 2 ^ 32 by decide) ((Nat.pow_le_pow_right (by decide) hlog32).trans h2pow)
  have hc4' : 4 ≤ Nat.log 2 n / (8 * b) := hc4
  obtain ⟨htbl, h3c, h3cb⟩ := shortCovers_table_bound (n := n) hb (by omega)
  have h2c1 : 2 * (c + 1) * b ≤ 3 * c * b := Nat.mul_le_mul_right b (by omega)
  have h2c1_le : 2 ^ (2 * (c + 1) * b) * (c + 2) ≤ n / c := by
    have h1 : 2 ^ (2 * (c + 1) * b) ≤ 2 ^ (3 * c * b) := Nat.pow_le_pow_right (by decide) h2c1
    have h2 : c + 2 ≤ c * (2 * c + 3) + 1 := by nlinarith
    exact (Nat.mul_le_mul h1 h2).trans htbl
  obtain ⟨hcb_k, hhalf_k⟩ := log_sq_le_two_pow_half logn hlog32
  have hc_le_log : c ≤ logn := Nat.div_le_self _ _
  have hhalf_le : 2 ^ (logn / 2 + 1) ≤ n / c := by
    refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
    calc 2 ^ (logn / 2 + 1) * c = c * 2 ^ (logn / 2 + 1) := Nat.mul_comm _ _
      _ ≤ logn * 2 ^ (logn / 2 + 1) := Nat.mul_le_mul_right _ hc_le_log
      _ ≤ 2 ^ logn := hhalf_k
      _ ≤ n := h2pow
  have hclog_le : c * (logn + 1) ≤ n / c := by
    refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
    calc c * (logn + 1) * c = c * c * (logn + 1) := by ring
      _ ≤ logn * logn * (logn + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul hc_le_log hc_le_log)
      _ ≤ 2 ^ logn := hcb_k
      _ ≤ n := h2pow
  have hdiv_bound : n / c ≤ 16 * (n * b / max 1 logn + 1) := by
    have hmax : max 1 logn = logn := max_eq_right (by omega)
    rw [hmax]
    have hdm : 8 * b * c + logn % (8 * b) = logn := Nat.div_add_mod logn (8 * b)
    have hml := Nat.mod_lt logn (show 0 < 8 * b by omega)
    have hlog_lt : logn < 16 * b * c := by nlinarith
    have hmul : (n / c) * logn ≤ 16 * (n * b) := by
      calc (n / c) * logn ≤ (n / c) * (16 * b * c) := Nat.mul_le_mul_left _ hlog_lt.le
        _ = 16 * ((n / c) * c * b) := by ring
        _ ≤ 16 * (n * b) := Nat.mul_le_mul_left 16
            (Nat.mul_le_mul_right b (Nat.div_mul_le_self n c))
    have hdiv1 : n / c ≤ (16 * (n * b)) / logn :=
      (Nat.le_div_iff_mul_le (by omega)).mpr hmul
    have hdiv2 := mul_div_le_mul_div_add 16 (n * b) logn (by omega)
    omega
  exact ⟨hlog32, hn1000, h3c, h3cb, h2c1, htbl, h2c1_le, hhalf_le, hclog_le, hdiv_bound⟩

private theorem common_time_bounds {n b : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ b) :
    let logn := Nat.log 2 n
    let T := n * b / max 1 logn + 1
    b ≤ T ∧ logn + 1 ≤ 2 * T ∧ (logn / (8 * b) < 4 → n ≤ 32 * T) := by
  set logn := Nat.log 2 n
  set L := max 1 logn
  have hL_pos : 0 < L := by dsimp only [L]; omega
  have hL_le_n : L ≤ n := by have := log_add_one_le_self hn; dsimp only [L]; omega
  have hb_le : b ≤ n * b / L + 1 := by
    have h1 : b * L ≤ n * b := by rw [Nat.mul_comm b L]; exact Nat.mul_le_mul_right b hL_le_n
    have h2 : b ≤ n * b / L := (Nat.le_div_iff_mul_le hL_pos).mpr h1
    omega
  have hlog_le : logn + 1 ≤ 2 * (n * b / L + 1) := by
    have hquad : ∀ k, (k + 1) * max 1 k ≤ 2 * 2 ^ k := by
      intro k; induction k with
      | zero => decide
      | succ k ih =>
        by_cases h4 : k < 4
        · interval_cases k <;> decide
        · have hm : max 1 (k + 1) = k + 1 := by omega
          have hm' : max 1 k = k := by omega
          rw [hm]; rw [hm'] at ih; rw [Nat.pow_succ]
          have : (k + 1 + 1) * (k + 1) ≤ 2 * ((k + 1) * k) := by nlinarith
          omega
    have h2pow : 2 ^ logn ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hnb : n ≤ n * b := Nat.le_mul_of_pos_right n hb
    have h1 : (logn + 1) * L ≤ 2 * (n * b) :=
      (hquad logn).trans (Nat.mul_le_mul_left 2 (h2pow.trans hnb))
    have h2 : logn + 1 ≤ (2 * (n * b)) / L := (Nat.le_div_iff_mul_le hL_pos).mpr h1
    have h3 := mul_div_le_mul_div_add 2 (n * b) L hL_pos
    omega
  refine ⟨hb_le, hlog_le, fun hc_lt ↦ ?_⟩
  have hlog_lt : logn < 32 * b := by
    have h1 := Nat.div_add_mod logn (8 * b)
    have h2 := Nat.mod_lt logn (show 0 < 8 * b by omega)
    nlinarith
  have hL_le : L ≤ 32 * b := by dsimp only [L]; omega
  have h1 : n * L ≤ 32 * (n * b) := by
    calc n * L ≤ n * (32 * b) := Nat.mul_le_mul_left n hL_le
      _ = 32 * (n * b) := by ring
  have h2 : n ≤ (32 * (n * b)) / L := (Nat.le_div_iff_mul_le hL_pos).mpr h1
  have h3 := mul_div_le_mul_div_add 32 (n * b) L hL_pos
  dsimp only [L] at h2 h3; omega

private theorem apBufInv_zero_of_clear {T : List ℕ} {apBuf slots : ℕ} {mem : ℕ → ℕ}
    (hzero : ∀ j < 3 * slots, mem (apBuf + j) = 0) :
    APBufInv T apBuf slots 0 mem := by
  intro k hk
  have hslot : readAPSlot mem apBuf k = ⟨0, 0, 0⟩ :=
    readAPSlot_eq_mk_of_eq (hzero (3 * k) (by omega))
      (by rw [show apBuf + 3 * k + 1 = apBuf + (3 * k + 1) by omega]
          exact hzero (3 * k + 1) (by omega))
      (by rw [show apBuf + 3 * k + 2 = apBuf + (3 * k + 2) by omega]
          exact hzero (3 * k + 2) (by omega))
  rw [hslot]
  refine ⟨?_, isCanonicalAP_zero⟩
  ext x
  simp only [ArithProg.toFinset_empty, Finset.notMem_empty, Finset.mem_filter, mem_coverLengths,
    false_iff]
  rintro ⟨⟨hx1, _, _⟩, _, _, hx0⟩; omega

/-! ## 2. Full Sublinear-Time Cover Algorithm (`allCoversProg`) -/

/-- Full sublinear-time Word RAM algorithm computing a representation `Covers(T)` of at most
`Nat.log 2 n + 1` pairwise-disjoint canonical arithmetic progressions for a packed text `T` stored
at `base = 4`. Returns `outPtr` storing `aps.length` at `outPtr` and `encodeArithProgs aps` at
`outPtr + 1 ..`. -/
def allCoversProg (d : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ :=
  let ((n, σ), w) := d
  do
    let logn ← log2Prog n
    let b ← charBitsProg σ
    let apBuf ← Memory.alloc (3 * (logn + 1))
    let c := logn / (8 * b)
    let _ ← if c < 4 then
      linearCoversProg (((4, n), (b, w)), (apBuf, logn))
    else do
      let outFlags ← shortCoversCoreProg (((4, n), (b, w)), c)
      mergeShortFlagsIntoAPBufProg (((outFlags, c), apBuf), logn)
      longCoversProg (((4, n), (b, w)), ((c, apBuf), logn))
    packAPBufProg (apBuf, logn + 1)

/-- Exact work-bound expression for `realizes_allCoversProg` (`O(n * b / max 1 logn + 1)`). -/
@[expose] def allCoversWork_bound (n b logn : ℕ) : ℕ :=
  let c := logn / (8 * b)
  logn + b + (if c < 4 then 22 * n + logn
    else ((n - 3 * c) / c + 1) + c * (2 ^ (3 * c * b) * (2 * c + 1) + 4 * c + 1) +
      c * (logn + 2) +
      (4 * 2 ^ (2 * (c + 1) * b) * (c + 2) + 64 * (n / c) + 3 * c +
        4 * 2 ^ (logn / 2 + 1) + 2 * logn + 80)) + 2 * (logn + 1)

private theorem large_c_branch_cost {n b c logn mc1 mc2 mc3 : ℕ}
    (hc_ge : 4 ≤ c) (htbl : 2 ^ (3 * c * b) * (c * (2 * c + 3) + 1) ≤ n / c)
    (h2c1_le : 2 ^ (2 * (c + 1) * b) * (c + 2) ≤ n / c)
    (hhalf_le : 2 ^ (logn / 2 + 1) ≤ n / c)
    (hclog_le : c * (logn + 1) ≤ n / c)
    (hnc_T : n / c ≤ 16 * (n * b / max 1 logn + 1))
    (c1 : mc1 ≤ 2 ^ (3 * c * b) * (c + 1) + 3 * ((n - 3 * c) / c + 1) + 2 * c + 7)
    (c2 : mc2 ≤ c * (5 * (logn + 1) + 1))
    (c3 : mc3 ≤ 10 * 2 ^ (2 * (c + 1) * b) + 310 * (n / c) + 6 * c + 7 * 2 ^ (logn / 2 + 1) +
      5 * (logn + 1) + 360) :
    mc1 + (mc2 + mc3) +
      (((n - 3 * c) / c + 1) + c * (2 ^ (3 * c * b) * (2 * c + 1) + 4 * c + 1) +
        c * (logn + 2) +
        (4 * 2 ^ (2 * (c + 1) * b) * (c + 2) + 64 * (n / c) + 3 * c +
          4 * 2 ^ (logn / 2 + 1) + 2 * logn + 80)) ≤
      8900 * (n * b / max 1 logn + 1) := by
  have hdiv_sc : (n - 3 * c) / c ≤ n / c := Nat.div_le_div_right (Nat.sub_le _ _)
  have hsc_c1 : 2 ^ (3 * c * b) * (c + 1) ≤ n / c :=
    (Nat.mul_le_mul_left _ (by nlinarith)).trans htbl
  have hsc_wk1 : c * (2 ^ (3 * c * b) * (2 * c + 1)) ≤ n / c := by
    have : c * (2 ^ (3 * c * b) * (2 * c + 1)) = 2 ^ (3 * c * b) * (c * (2 * c + 1)) := by ring
    rw [this]; exact (Nat.mul_le_mul_left _ (by nlinarith)).trans htbl
  have hsc_wk2 : c * (4 * c + 1) ≤ 2 * (n / c) := by
    have : c * (4 * c + 1) ≤ 2 * (c * (2 * c + 3) + 1) := by nlinarith
    have h2 : c * (2 * c + 3) + 1 ≤ 2 ^ (3 * c * b) * (c * (2 * c + 3) + 1) :=
      Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    omega
  have hmul_expand : c * (2 ^ (3 * c * b) * (2 * c + 1) + 4 * c + 1) =
      c * (2 ^ (3 * c * b) * (2 * c + 1)) + c * (4 * c + 1) := by ring
  have h4mul : 4 * 2 ^ (2 * (c + 1) * b) * (c + 2) =
      4 * (2 ^ (2 * (c + 1) * b) * (c + 2)) := by ring
  have h2c1_pow : 2 ^ (2 * (c + 1) * b) ≤ n / c :=
    le_trans (Nat.le_mul_of_pos_right _ (by omega)) h2c1_le
  have hmf_c : c * (5 * (logn + 1) + 1) ≤ 6 * (c * (logn + 1)) := by nlinarith
  have hmf_w : c * (logn + 2) ≤ 2 * (c * (logn + 1)) := by nlinarith
  have hc_le_nc : c ≤ n / c := le_trans (Nat.le_mul_of_pos_right c (by omega)) hclog_le
  have hlog_le_nc : logn + 1 ≤ n / c := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hclog_le
  rw [hmul_expand, h4mul]; omega

/-- Full specification of `allCoversProg` on an initial state `s` containing the packed text `T`
at `base = 4` with `s.frontier = 4 + packedWords T.length (charBits σ) w`. -/
theorem allCoversProg_spec {T : List ℕ} {σ w : ℕ} {s : Memory.State}
    (hn : 1 ≤ T.length) (hσ : 1 ≤ σ) (hT_lt : ∀ a ∈ T, a < 2 ^ charBits σ)
    (hw : Nat.log 2 T.length + 6 ≤ w) (hσw : σ ≤ 2 ^ (w - 1))
    (hfr0 : s.frontier = 4 + packedWords T.length (charBits σ) w)
    (hwf0 : Memory.WellFormed w s)
    (hread0 : ∀ j (hj : j < T.length), readPacked 4 (charBits σ) w s.mem j = T[j]'hj) :
    let n := T.length
    let d := ((n, σ), w)
    let outPtr := (Memory.spec 0).clientResult s (allCoversProg d)
    let s' := (Memory.spec 0).clientState s (allCoversProg d)
    ∃ aps : List ArithProg,
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (allCoversProg d)) ∧
      memoryCost (allCoversProg d) s +
        allCoversWork_bound n (charBits σ) (Nat.log 2 n) + 1 ≤
          9000 * (n * charBits σ / max 1 (Nat.log 2 n) + 1) ∧
      outPtr + 1 + 3 * aps.length ≤ s'.frontier ∧
      s'.frontier ≤ 22 * n + 12 ∧
      RepresentsSet (coverLengths T) aps ∧
      aps.length ≤ Nat.log 2 n + 1 ∧
      (∀ ap ∈ aps, IsCanonicalAP ap ∧ ap.start ≤ n ∧ ap.step ≤ n ∧ ap.count ≤ n ∧
        (2 ≤ ap.count → ap.start + (ap.count - 1) * ap.step ≤ n)) ∧
      s'.mem outPtr = aps.length ∧
      ∀ j (hj : j < (encodeArithProgs aps).length),
        s'.mem (outPtr + 1 + j) = (encodeArithProgs aps)[j]'hj := by
  set n := T.length
  set logn := Nat.log 2 n
  set b := charBits σ
  set c := logn / (8 * b)
  have hb1 : 1 ≤ b := charBits_pos σ
  have ⟨hbw, hσ1⟩ := charBits_lt_width (by omega) hσw
  have ⟨hpow32, hn32⟩ := two_pow_ge_32_mul hw
  have hlog_le_n : logn + 1 ≤ n := log_add_one_le_self hn
  have hpw_le : packedWords n b w ≤ n + 2 := packedWords_le_add_two (by omega) hbw
  have hpow_n : n < 2 ^ (logn + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have hpow_half_pos : 0 < 2 ^ (logn / 2) := Nat.two_pow_pos _
  obtain ⟨(hb_T : b ≤ n * b / max 1 logn + 1),
      (hlog_T : logn + 1 ≤ 2 * (n * b / max 1 logn + 1)),
      (hsmall_T : c < 4 → n ≤ 32 * (n * b / max 1 logn + 1))⟩ :=
    common_time_bounds hn hb1
  set apBuf := s.frontier
  set s1 := (Memory.spec 0).clientState s (Memory.alloc (3 * (logn + 1)))
  have hs1_fr : s1.frontier = apBuf + 3 * (logn + 1) := rfl
  have hs1_pres : ∀ a < apBuf, s1.mem a = s.mem a := fun a ha ↦ by
    change clear s.mem apBuf (3 * (logn + 1)) a = s.mem a; unfold clear; split_ifs <;> omega
  have hs1_zero : ∀ j < 3 * (logn + 1), s1.mem (apBuf + j) = 0 := fun j hj ↦ by
    change clear s.mem apBuf (3 * (logn + 1)) (apBuf + j) = 0; unfold clear; split_ifs <;> omega
  have hs1_inv0 : APBufInv T apBuf (logn + 1) 0 s1.mem := apBufInv_zero_of_clear hs1_zero
  have hs1_read : ∀ j (hj : j < T.length), readPacked 4 b w s1.mem j = T[j]'hj := fun j hj ↦
    (readPacked_congr (base := 4) (N := n) (k := b) (w := w) (by omega)
      (fun a ha ↦ hs1_pres a (by omega)) hj).trans (hread0 j hj)
  have hv_alloc : (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (Memory.alloc (3 * (logn + 1)))) :=
    validHistory_alloc (by unfold Fits; omega)
  have hwf1 : Memory.WellFormed w s1 := wellFormed_clientState hwf0 hv_alloc
  -- Branch: compute `APBufInv T apBuf (logn + 1) n sB.mem` in both cases `c < 4` and `4 ≤ c`.
  let branchProg : Memory.Prog Unit :=
    if c < 4 then linearCoversProg (((4, n), (b, w)), (apBuf, logn))
    else do
      let outFlags ← shortCoversCoreProg (((4, n), (b, w)), c)
      mergeShortFlagsIntoAPBufProg (((outFlags, c), apBuf), logn)
      longCoversProg (((4, n), (b, w)), ((c, apBuf), logn))
  set sB := (Memory.spec 0).clientState s1 branchProg
  have hB : (Memory.spec w).ValidHistory s1 ((Memory.spec w).clientHistory s1 branchProg) ∧
      memoryCost branchProg s1 +
        (if c < 4 then 22 * n + logn
         else ((n - 3 * c) / c + 1) + c * (2 ^ (3 * c * b) * (2 * c + 1) + 4 * c + 1) +
           c * (logn + 2) +
           (4 * 2 ^ (2 * (c + 1) * b) * (c + 2) + 64 * (n / c) + 3 * c +
             4 * 2 ^ (logn / 2 + 1) + 2 * logn + 80)) ≤
          8900 * (n * b / max 1 logn + 1) ∧
      sB.frontier ≤ 18 * n + 10 ∧
      apBuf + 3 * (logn + 1) ≤ sB.frontier ∧
      APBufInv T apBuf (logn + 1) n sB.mem := by
    by_cases hc4 : c < 4
    · have hlin := linearCoversProg_spec (T := T) (w := w) (base := 4) (n := n) (b := b)
        (apBuf := apBuf) (logn := logn) (s := s1)
        rfl hn hb1 hbw rfl hT_lt hs1_read (by omega) (by omega) hs1_inv0
        (by unfold Fits; omega)
      have hpow_half : 2 ^ (logn / 2 + 1) ≤ 2 * n := by
        have h1 : 2 ^ (logn / 2) ≤ 2 ^ logn :=
          Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ _)
        have h2 : 2 ^ logn ≤ n := Nat.pow_log_le_self 2 (by omega)
        rw [Nat.pow_succ, Nat.mul_comm]; exact Nat.mul_le_mul_left 2 (h1.trans h2)
      have hn_T := hsmall_T hc4
      refine ⟨by dsimp only [branchProg]; simp only [hc4, ↓reduceIte]; exact hlin.1,
        by dsimp only [branchProg]; simp only [hc4, ↓reduceIte]; have := hlin.2.1; omega,
        by dsimp only [sB, branchProg]; simp only [hc4, ↓reduceIte]; have := hlin.2.2.1; omega,
        by dsimp only [sB, branchProg]; simp only [hc4, ↓reduceIte]; have := hlin.2.2.1; omega,
        by dsimp only [sB, branchProg]; simp only [hc4, ↓reduceIte]; exact hlin.2.2.2.2⟩
    · have hc_ge : 4 ≤ c := by omega
      obtain ⟨(hlog32 : 32 ≤ logn), (hn1000 : 1000 ≤ n), (h3c : 3 * c ≤ n),
          (h3cb : 3 * c * b < logn), (h2c1 : 2 * (c + 1) * b ≤ 3 * c * b),
          (htbl : 2 ^ (3 * c * b) * (c * (2 * c + 3) + 1) ≤ n / c),
          (h2c1_le : 2 ^ (2 * (c + 1) * b) * (c + 2) ≤ n / c),
          (hhalf_le : 2 ^ (logn / 2 + 1) ≤ n / c),
          (hclog_le : c * (logn + 1) ≤ n / c),
          (hnc_T : n / c ≤ 16 * (n * b / max 1 logn + 1))⟩ :=
        large_c_bounds hb1 hc_ge
      have hpow_3cb_pos : 0 < 2 ^ (3 * c * b) := Nat.two_pow_pos _
      have h2pow_le_nc : 2 ^ (3 * c * b) ≤ n / c :=
        le_trans (Nat.le_mul_of_pos_right _ (by positivity)) htbl
      have h2c1_pow : 2 ^ (2 * (c + 1) * b) ≤ n / c :=
        (Nat.pow_le_pow_right (by decide) h2c1).trans h2pow_le_nc
      have hnc_le_n4 : 4 * (n / c) ≤ n :=
        (Nat.mul_le_mul_right (n / c) hc_ge).trans
          (by rw [Nat.mul_comm]; exact Nat.div_mul_le_self n c)
      have hSC := shortCoversCoreProg_spec (T := T) (base := 4) (b := b) (w := w) (c := c)
        (s := s1) hb1 (by omega) (by omega) h3c (by omega) hT_lt
        (by change 4 + packedWords n b w ≤ _; omega) hs1_read (by unfold Fits; omega)
      dsimp only at hSC; rw [clientResult_width, clientState_width] at hSC
      set outFlags := (Memory.spec 0).clientResult s1 (shortCoversCoreProg (((4, n), (b, w)), c))
      set s2 := (Memory.spec 0).clientState s1 (shortCoversCoreProg (((4, n), (b, w)), c))
      have hout_eq : outFlags = s1.frontier + 2 ^ (3 * c * b) := hSC.2.2.1
      have hs2_fr : s2.frontier = s1.frontier + 2 ^ (3 * c * b) + c + 1 := hSC.2.2.2.1
      have hs2_pres : ∀ a < s1.frontier, s2.mem a = s1.mem a := hSC.2.2.2.2.1
      have hs2_inv0 : APBufInv T apBuf (logn + 1) 0 s2.mem :=
        apBufInv_congr (fun a ha1 ha2 ↦ hs2_pres a (by omega)) hs1_inv0
      have hMF := mergeShortFlagsIntoAPBufProg_spec (T := T) (w := w) (outFlags := outFlags)
        (c := c) (apBuf := apBuf) (logn := logn) (s := s2)
        (by omega) hpow_n (by omega) (by omega) (Or.inl (by omega)) hSC.2.2.2.2.2 hs2_inv0
        (by unfold Fits; omega)
      set s3 := (Memory.spec 0).clientState s2
        (mergeShortFlagsIntoAPBufProg (((outFlags, c), apBuf), logn))
      have hs3_fr : s3.frontier = s2.frontier := hMF.2.2.1
      have hs3_pres : ∀ a, a < apBuf ∨ apBuf + 3 * (logn + 1) ≤ a → s3.mem a = s2.mem a :=
        hMF.2.2.2.1
      have hs3_read : ∀ j (hj : j < T.length), readPacked 4 b w s3.mem j = T[j]'hj := fun j hj ↦
        (readPacked_congr (base := 4) (N := n) (k := b) (w := w) (by omega)
          (fun a ha ↦ (hs3_pres a (Or.inl (by omega))).trans (hs2_pres a (by omega))) hj).trans
          (hs1_read j hj)
      have hbud_le : longCoversSpaceBudget n b c logn ≤ 9 * n + 64 :=
        longCoversSpaceBudget_le h2c1_pow hhalf_le h3c hnc_le_n4
      have hLC := longCoversProg_spec (T := T) (w := w) (base := 4) (n := n) (b := b) (c := c)
        (apBuf := apBuf) (logn := logn) (s := s3)
        rfl hb1 hc_ge h3c (by omega) rfl hT_lt hs3_read (by omega) (by omega) (Or.inr (by omega))
        hMF.2.2.2.2 (by unfold Fits; omega) (by unfold Fits; omega)
      have hsc_def : (Memory.spec 0).clientResult s1 (shortCoversCoreProg (((4, n), (b, w)), c)) =
          outFlags := rfl
      have hs2_def : (Memory.spec 0).clientState s1 (shortCoversCoreProg (((4, n), (b, w)), c)) =
          s2 := rfl
      have hs3_def : (Memory.spec 0).clientState s2
          (mergeShortFlagsIntoAPBufProg (((outFlags, c), apBuf), logn)) = s3 := rfl
      have hsB_eq : sB = (Memory.spec 0).clientState s3
          (longCoversProg (((4, n), (b, w)), ((c, apBuf), logn))) := by
        dsimp only [sB, branchProg]; simp only [hc4, ↓reduceIte]
        rw [StateTransitionSpec.clientState_bind, hs2_def, hsc_def,
          StateTransitionSpec.clientState_bind, hs3_def]
      refine ⟨?_, ?_, ?_, ?_, by rw [hsB_eq]; exact hLC.2.2.2.2⟩
      · dsimp only [branchProg]; simp only [hc4, ↓reduceIte]
        refine validHistory_bind_step hSC.1 ?_
        rw [hs2_def, hsc_def]
        refine validHistory_bind_step hMF.1 ?_
        rw [hs3_def]; exact hLC.1
      · dsimp only [branchProg]; simp only [hc4, ↓reduceIte]
        rw [memoryCost_bind', hs2_def, hsc_def, memoryCost_bind', hs3_def]
        exact large_c_branch_cost hc_ge htbl h2c1_le hhalf_le hclog_le hnc_T
          hSC.2.1 hMF.2.1 hLC.2.1
      · rw [hsB_eq]; have := hLC.2.2.1; omega
      · rw [hsB_eq]
        have hmono := Memory.frontier_le_clientState (w := 0) s3
          (longCoversProg (((4, n), (b, w)), ((c, apBuf), logn)))
        omega
  have hwfB : Memory.WellFormed w sB := wellFormed_clientState hwf1 hB.1
  have hPK := packAPBufProg_spec (w := w) (apBuf := apBuf) (slots := logn + 1) (s := sB)
    hwfB hB.2.2.2.1 (by unfold Fits; omega)
  rw [clientResult_width, clientState_width] at hPK
  set aps := extractAPs sB.mem apBuf (logn + 1)
  obtain ⟨hrep, hlen_aps⟩ := extractAPs_represents hpow_n hB.2.2.2.2
  have haps_props : ∀ ap ∈ aps, IsCanonicalAP ap ∧ ap.start ≤ n ∧ ap.step ≤ n ∧ ap.count ≤ n ∧
      (2 ≤ ap.count → ap.start + (ap.count - 1) * ap.step ≤ n) := by
    intro ap hap
    obtain ⟨⟨k, hk, rfl⟩, hne⟩ := mem_extractAPs.mp hap
    obtain ⟨hset_k, hcan_k⟩ := hB.2.2.2.2 k hk
    have hmem_of : ∀ i < (readAPSlot sB.mem apBuf k).count,
        (readAPSlot sB.mem apBuf k).start + i * (readAPSlot sB.mem apBuf k).step ≤ n :=
          fun i hi ↦ by
      have hm : (readAPSlot sB.mem apBuf k).start + i * (readAPSlot sB.mem apBuf k).step ∈
          (readAPSlot sB.mem apBuf k).toFinset := by
        rw [ArithProg.mem_toFinset]; exact ⟨i, hi, rfl⟩
      rw [hset_k, Finset.mem_filter, mem_coverLengths] at hm
      exact hm.1.2.1
    have hst_le : (readAPSlot sB.mem apBuf k).start ≤ n := by
      simpa using hmem_of 0 (by omega)
    have hlast_le : ∀ h2 : 2 ≤ (readAPSlot sB.mem apBuf k).count,
        (readAPSlot sB.mem apBuf k).start +
          ((readAPSlot sB.mem apBuf k).count - 1) * (readAPSlot sB.mem apBuf k).step ≤ n :=
      fun h2 ↦ hmem_of _ (by omega)
    have hsp_le : (readAPSlot sB.mem apBuf k).step ≤ n := by
      by_cases h2 : 2 ≤ (readAPSlot sB.mem apBuf k).count
      · have hl := hlast_le h2
        have : (readAPSlot sB.mem apBuf k).step ≤
            ((readAPSlot sB.mem apBuf k).count - 1) * (readAPSlot sB.mem apBuf k).step :=
          Nat.le_mul_of_pos_left _ (by omega)
        omega
      · have hc1 : (readAPSlot sB.mem apBuf k).count = 1 := by omega
        rw [hcan_k.2.1 hc1]; exact Nat.zero_le n
    have hcn_le : (readAPSlot sB.mem apBuf k).count ≤ n := by
      by_cases h2 : 2 ≤ (readAPSlot sB.mem apBuf k).count
      · have hl := hlast_le h2
        have hpos := hcan_k.2.2 h2
        have : (readAPSlot sB.mem apBuf k).count - 1 ≤
            ((readAPSlot sB.mem apBuf k).count - 1) * (readAPSlot sB.mem apBuf k).step :=
          Nat.le_mul_of_pos_right _ hpos
        have hst1 : 1 ≤ (readAPSlot sB.mem apBuf k).start := by
          have hm : (readAPSlot sB.mem apBuf k).start ∈ (readAPSlot sB.mem apBuf k).toFinset := by
            rw [ArithProg.mem_toFinset]; exact ⟨0, by omega, by simp⟩
          rw [hset_k, Finset.mem_filter, mem_coverLengths] at hm
          exact hm.1.1
        omega
      · omega
    exact ⟨hcan_k, hst_le, hsp_le, hcn_le, hlast_le⟩
  have ha_st : (Memory.spec 0).clientState s (Memory.alloc (3 * (logn + 1))) = s1 := rfl
  have ha_res : (Memory.spec 0).clientResult s (Memory.alloc (3 * (logn + 1))) = apBuf := rfl
  have hb_st : (Memory.spec 0).clientState s1 branchProg = sB := rfl
  have hprog_eq :
      (if Nat.log 2 n / (8 * charBits σ) < 4 then do
          linearCoversProg (((4, n), (charBits σ, w)), (apBuf, Nat.log 2 n))
          packAPBufProg (apBuf, Nat.log 2 n + 1)
        else do
          let outFlags ← shortCoversCoreProg
            (((4, n), (charBits σ, w)), Nat.log 2 n / (8 * charBits σ))
          mergeShortFlagsIntoAPBufProg
            (((outFlags, Nat.log 2 n / (8 * charBits σ)), apBuf), Nat.log 2 n)
          longCoversProg
            (((4, n), (charBits σ, w)), ((Nat.log 2 n / (8 * charBits σ), apBuf), Nat.log 2 n))
          packAPBufProg (apBuf, Nat.log 2 n + 1)) =
      (branchProg >>= fun _ ↦ packAPBufProg (apBuf, logn + 1)) := by
    dsimp only [branchProg, c, b, logn]
    split_ifs
    · rfl
    · simp only [bind_assoc]
  have hst_all : (Memory.spec 0).clientState s (allCoversProg ((n, σ), w)) =
      (Memory.spec 0).clientState sB (packAPBufProg (apBuf, logn + 1)) := by
    unfold allCoversProg; dsimp only
    rw [StateTransitionSpec.clientState_bind, clientState_log2Prog, clientResult_log2Prog,
      StateTransitionSpec.clientState_bind, clientState_charBitsProg, clientResult_charBitsProg,
      StateTransitionSpec.clientState_bind, ha_st, ha_res, hprog_eq,
      StateTransitionSpec.clientState_bind, hb_st]
  have hres_all : (Memory.spec 0).clientResult s (allCoversProg ((n, σ), w)) = sB.frontier := by
    unfold allCoversProg; dsimp only
    rw [StateTransitionSpec.clientResult_bind, clientState_log2Prog, clientResult_log2Prog,
      StateTransitionSpec.clientResult_bind, clientState_charBitsProg, clientResult_charBitsProg,
      StateTransitionSpec.clientResult_bind, ha_st, ha_res, hprog_eq,
      StateTransitionSpec.clientResult_bind, hb_st]
    exact hPK.2.2.1
  refine ⟨aps, ?_, ?_, ?_, ?_, hrep, hlen_aps, haps_props, ?_, ?_⟩
  · unfold allCoversProg; dsimp only
    refine validHistory_bind_step (validHistory_log2Prog w n s) ?_
    rw [clientState_log2Prog, clientResult_log2Prog]
    refine validHistory_bind_step (validHistory_charBitsProg w σ s) ?_
    rw [clientState_charBitsProg, clientResult_charBitsProg]
    refine validHistory_bind_step hv_alloc ?_
    rw [ha_st, ha_res, hprog_eq]
    refine validHistory_bind_step hB.1 ?_
    rw [hb_st]; exact hPK.1
  · unfold allCoversProg; dsimp only
    rw [memoryCost_bind', memoryCost_log2Prog, clientState_log2Prog, clientResult_log2Prog,
      memoryCost_bind', memoryCost_charBitsProg, clientState_charBitsProg,
      clientResult_charBitsProg, memoryCost_bind', memoryCost_alloc, ha_st, ha_res, hprog_eq,
      memoryCost_bind', hb_st]
    have h1 := hB.2.1; have h2 := hPK.2.1
    unfold allCoversWork_bound
    dsimp only [c, logn] at h1 h2 hlog_T hb_T ⊢
    omega
  · rw [hst_all, hres_all, hPK.2.2.2.1]; omega
  · rw [hst_all, hPK.2.2.2.1]
    have hlen_aps' : aps.length ≤ logn + 1 := hlen_aps
    have := hB.2.2.1; omega
  · rw [hst_all, hres_all, ← hPK.2.2.1]; exact hPK.2.2.2.2.2.1
  · intro j hj; rw [hst_all, hres_all, ← hPK.2.2.1]; exact hPK.2.2.2.2.2.2 j hj

private def WrapPre {α : Type} (P : ℕ → α → Memory.State → Prop)
    (w : ℕ) (d : α) (s : Memory.State) : Prop := P w d s

private theorem realizes_wrapPre {mode : Basis} {α β : Type} {k₁ k₂ : ℕ}
    {p : α → Memory.Prog β} {encA : α ↪ Fin k₁ → ℕ} {encB : β ↪ Fin k₂ → ℕ}
    {P : ℕ → α → Memory.State → Prop} {W : α → Memory.State → ℕ}
    (h : Realizes mode p encA encB P W) :
    Realizes mode p encA encB (WrapPre P) W := h

private theorem eight_mul_lt_two_pow {w : ℕ} (hw : 6 ≤ w) : 8 * w < 2 ^ w := by
  induction w, hw using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h1 : 8 < 2 ^ k := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hk)
    rw [Nat.pow_succ]; omega

private theorem allCovers_then_stage {n σ w : ℕ} {s : Memory.State}
    (hn1 : 1 ≤ n) (hw : Nat.log 2 n + 6 ≤ w) (hσw : σ ≤ 2 ^ (w - 1))
    (hfr0 : s.frontier = 4 + packedWords n (charBits σ) w) :
    let logn := Nat.log 2 n
    let b := charBits σ
    let apBuf := s.frontier
    let s1 := (Memory.spec 0).clientState s (Memory.alloc (3 * (logn + 1)))
    let sL := (Memory.spec 0).clientState s1 (linearCoversProg (((4, n), (b, w)), (apBuf, logn)))
    Fits w (sL.frontier + 1 + 3 * (logn + 1) + 1) := by
  dsimp only
  set logn := Nat.log 2 n
  set b := charBits σ
  set apBuf := s.frontier
  set s1 := (Memory.spec 0).clientState s (Memory.alloc (3 * (logn + 1)))
  set sL := (Memory.spec 0).clientState s1 (linearCoversProg (((4, n), (b, w)), (apBuf, logn)))
  have hb1 : 1 ≤ b := charBits_pos σ
  have ⟨hbw, _⟩ := charBits_lt_width (by omega) hσw
  have ⟨_, hn32⟩ := two_pow_ge_32_mul hw
  have hlog_le_n : logn + 1 ≤ n := log_add_one_le_self hn1
  have hpw_le : packedWords n b w ≤ n + 2 := packedWords_le_add_two (by omega) hbw
  have hs1_fr : s1.frontier = apBuf + 3 * (logn + 1) := rfl
  have hs1_zero : ∀ j < 3 * (logn + 1), s1.mem (apBuf + j) = 0 := fun j hj ↦ by
    change clear s.mem apBuf (3 * (logn + 1)) (apBuf + j) = 0
    unfold clear; split_ifs <;> omega
  set T := packedText 4 n b w s1.mem
  have hTlen : n = T.length := (length_packedText 4 n b w s1.mem).symm
  have hread : ∀ j (hj : j < T.length), readPacked 4 b w s1.mem j = T[j]'hj :=
    fun j hj ↦ (getElem_packedText hj).symm
  have hinv0 : APBufInv T apBuf (logn + 1) 0 s1.mem := apBufInv_zero_of_clear hs1_zero
  have hlin := linearCoversProg_spec (T := T) (w := w) (base := 4) (n := n) (b := b)
    (apBuf := apBuf) (logn := logn) (s := s1)
    hTlen hn1 hb1 hbw rfl packedText_lt hread (by omega) (by omega) hinv0 (by unfold Fits; omega)
  have hpow_half : 2 ^ (logn / 2 + 1) ≤ 2 * n := by
    have h1 : 2 ^ (logn / 2) ≤ 2 ^ logn := Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ _)
    have h2 : 2 ^ logn ≤ n := Nat.pow_log_le_self 2 (by omega)
    rw [Nat.pow_succ, Nat.mul_comm]; exact Nat.mul_le_mul_left 2 (h1.trans h2)
  have hLfr : sL.frontier = _ := hlin.2.2.1
  unfold Fits; omega

private theorem allCovers_else_stage {n σ w : ℕ} {s : Memory.State}
    (hn1 : 1 ≤ n) (hw : Nat.log 2 n + 6 ≤ w) (hσw : σ ≤ 2 ^ (w - 1))
    (hfr0 : s.frontier = 4 + packedWords n (charBits σ) w)
    (hc_ge : 4 ≤ Nat.log 2 n / (8 * charBits σ)) :
    let logn := Nat.log 2 n
    let b := charBits σ
    let c := logn / (8 * b)
    let apBuf := s.frontier
    let s1 := (Memory.spec 0).clientState s (Memory.alloc (3 * (logn + 1)))
    let outFlags := (Memory.spec 0).clientResult s1 (shortCoversCoreProg (((4, n), (b, w)), c))
    let s2 := (Memory.spec 0).clientState s1 (shortCoversCoreProg (((4, n), (b, w)), c))
    let s3 := (Memory.spec 0).clientState s2
      (mergeShortFlagsIntoAPBufProg (((outFlags, c), apBuf), logn))
    let s4 := (Memory.spec 0).clientState s3 (longCoversProg (((4, n), (b, w)), ((c, apBuf), logn)))
    (3 * c ≤ n ∧ 3 * c * b < w ∧ 2 * (c + 1) * b < w ∧
      Fits w (s1.frontier + 2 ^ (3 * c * b) + c + 2)) ∧
    (Fits w (outFlags + c + 2) ∧ ∀ k < logn + 1, s2.mem (apBuf + 3 * k + 2) = 0) ∧
    (4 + packedWords n b w ≤ s3.frontier ∧ apBuf + 3 * (logn + 1) ≤ s3.frontier ∧
      (apBuf + 3 * (logn + 1) ≤ 4 ∨ 4 + packedWords n b w ≤ apBuf) ∧
      APBufInv (packedText 4 n b w s3.mem) apBuf (logn + 1) c s3.mem ∧
      Fits w (s3.frontier + longCoversSpaceBudget n b c logn) ∧
      Fits w (2 ^ (logn + 2) + c + 1) ∧ Fits w (2 * n + c + 2)) ∧
    Fits w (s4.frontier + 1 + 3 * (logn + 1) + 1) := by
  dsimp only
  set logn := Nat.log 2 n
  set b := charBits σ
  set c := logn / (8 * b)
  set apBuf := s.frontier
  set s1 := (Memory.spec 0).clientState s (Memory.alloc (3 * (logn + 1)))
  set outFlags := (Memory.spec 0).clientResult s1 (shortCoversCoreProg (((4, n), (b, w)), c))
  set s2 := (Memory.spec 0).clientState s1 (shortCoversCoreProg (((4, n), (b, w)), c))
  set s3 := (Memory.spec 0).clientState s2
    (mergeShortFlagsIntoAPBufProg (((outFlags, c), apBuf), logn))
  set s4 := (Memory.spec 0).clientState s3 (longCoversProg (((4, n), (b, w)), ((c, apBuf), logn)))
  have hb1 : 1 ≤ b := charBits_pos σ
  have ⟨hbw, _⟩ := charBits_lt_width (by omega) hσw
  have ⟨hpow32, hn32⟩ := two_pow_ge_32_mul hw
  have hpow64 : 64 * 2 ^ logn ≤ 2 ^ w := by
    have h1 : 32 * 2 ^ (logn + 1) ≤ 2 ^ w := hpow32
    rw [Nat.pow_succ] at h1; omega
  have hpow22 : 2 ^ (logn + 2) = 4 * 2 ^ logn := by ring
  have hpow_logn_pos : 0 < 2 ^ logn := Nat.two_pow_pos _
  have hlog_le_n : logn + 1 ≤ n := log_add_one_le_self hn1
  have hpw_le : packedWords n b w ≤ n + 2 := packedWords_le_add_two (by omega) hbw
  have hs1_fr : s1.frontier = apBuf + 3 * (logn + 1) := rfl
  have hs1_zero : ∀ j < 3 * (logn + 1), s1.mem (apBuf + j) = 0 := fun j hj ↦ by
    change clear s.mem apBuf (3 * (logn + 1)) (apBuf + j) = 0
    unfold clear; split_ifs <;> omega
  obtain ⟨_, (hn1000 : 1000 ≤ n), (h3c : 3 * c ≤ n), (h3cb : 3 * c * b < logn),
      (h2c1 : 2 * (c + 1) * b ≤ 3 * c * b),
      (htbl : 2 ^ (3 * c * b) * (c * (2 * c + 3) + 1) ≤ n / c), _,
      (hhalf_le : 2 ^ (logn / 2 + 1) ≤ n / c), _, _⟩ := large_c_bounds hb1 hc_ge
  have hpow_3cb_pos : 0 < 2 ^ (3 * c * b) := Nat.two_pow_pos _
  have hpow_2c1_pos : 0 < 2 ^ (2 * (c + 1) * b) := Nat.two_pow_pos _
  have hpow_half_pos : 0 < 2 ^ (logn / 2) := Nat.two_pow_pos _
  have h2pow_le_nc : 2 ^ (3 * c * b) ≤ n / c :=
    le_trans (Nat.le_mul_of_pos_right _ (by positivity)) htbl
  have h2c1_pow : 2 ^ (2 * (c + 1) * b) ≤ n / c :=
    (Nat.pow_le_pow_right (by decide) h2c1).trans h2pow_le_nc
  have hnc_le_n4 : 4 * (n / c) ≤ n :=
    (Nat.mul_le_mul_right (n / c) hc_ge).trans (by rw [Nat.mul_comm]; exact Nat.div_mul_le_self n c)
  set T := packedText 4 n b w s1.mem
  have hTlen : n = T.length := (length_packedText 4 n b w s1.mem).symm
  have hread : ∀ j (hj : j < T.length), readPacked 4 b w s1.mem j = T[j]'hj :=
    fun j hj ↦ (getElem_packedText hj).symm
  have hinv0 : APBufInv T apBuf (logn + 1) 0 s1.mem := apBufInv_zero_of_clear hs1_zero
  have hSC := shortCoversCoreProg_spec (T := T) (base := 4) (b := b) (w := w) (c := c)
    (s := s1) hb1 (by omega) (by omega) (by omega) (by omega) packedText_lt
    (by rw [← hTlen]; omega) hread (by unfold Fits; omega)
  dsimp only at hSC; rw [clientResult_width, clientState_width, ← hTlen] at hSC
  have hout_eq : outFlags = s1.frontier + 2 ^ (3 * c * b) := hSC.2.2.1
  have hs2_fr : s2.frontier = s1.frontier + 2 ^ (3 * c * b) + c + 1 := hSC.2.2.2.1
  have hs2_pres : ∀ a < s1.frontier, s2.mem a = s1.mem a := hSC.2.2.2.2.1
  have hs2_inv0 : APBufInv T apBuf (logn + 1) 0 s2.mem :=
    apBufInv_congr (fun a ha1 ha2 ↦ hs2_pres a (by omega)) hinv0
  have hpow_n : T.length < 2 ^ (logn + 1) := by
    rw [← hTlen]; exact Nat.lt_pow_succ_log_self (by decide) n
  have hMF := mergeShortFlagsIntoAPBufProg_spec (T := T) (w := w) (outFlags := outFlags)
    (c := c) (apBuf := apBuf) (logn := logn) (s := s2)
    (by omega) hpow_n (by omega) (by omega) (Or.inl (by omega)) hSC.2.2.2.2.2 hs2_inv0
    (by unfold Fits; omega)
  have hs3_fr : s3.frontier = s2.frontier := hMF.2.2.1
  have hs3_read : ∀ j (hj : j < T.length), readPacked 4 b w s3.mem j = T[j]'hj :=
    fun j hj ↦ (readPacked_congr (base := 4) (N := n) (k := b) (w := w) (by omega)
      (fun a ha ↦ (hMF.2.2.2.1 a (Or.inl (by omega))).trans (hs2_pres a (by omega)))
      (by omega)).trans (hread j hj)
  have hT3_eq : packedText 4 n b w s3.mem = T :=
    packedText_congr (fr := apBuf) (by omega) (by omega)
      (fun a ha ↦ (hMF.2.2.2.1 a (Or.inl (by omega))).trans (hs2_pres a (by omega)))
  have hbud : longCoversSpaceBudget n b c logn ≤ 9 * n + 64 :=
    longCoversSpaceBudget_le h2c1_pow hhalf_le h3c hnc_le_n4
  have hLC := longCoversProg_spec (T := T) (w := w) (base := 4) (n := n) (b := b) (c := c)
    (apBuf := apBuf) (logn := logn) (s := s3)
    hTlen hb1 hc_ge h3c (by omega) rfl packedText_lt hs3_read (by omega) (by omega)
    (Or.inr (by omega)) hMF.2.2.2.2 (by unfold Fits; omega) (by unfold Fits; omega)
  have h4fr : s4.frontier ≤ s3.frontier + longCoversSpaceBudget n b c logn := hLC.2.2.1
  refine ⟨⟨h3c, by omega, by omega, by unfold Fits; omega⟩,
    ⟨by unfold Fits; omega, fun k hk ↦ by
      rw [hs2_pres _ (by omega)]; exact hs1_zero (3 * k + 2) (by omega)⟩,
    ⟨by omega, by omega, Or.inr (by omega), by rw [hT3_eq]; exact hMF.2.2.2.2,
      by unfold Fits; omega, by unfold Fits; omega, by unfold Fits; omega⟩,
    by unfold Fits; omega⟩

/-- Uniform `Realizes .exact` (`¬ReadsWidth`) certificate for `allCoversProg`. -/
theorem realizes_allCoversProg :
    Realizes .exact allCoversProg
      (WordEncoding.encode (α := (ℕ × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w d s ↦
        let ((n, σ), ww) := d
        w = ww ∧ 1 ≤ n ∧ 1 ≤ σ ∧ Nat.log 2 n + 6 ≤ w ∧ σ ≤ 2 ^ (w - 1) ∧
        s.frontier = 4 + packedWords n (charBits σ) w)
      (fun d _ ↦
        let ((n, σ), _) := d
        allCoversWork_bound n (charBits σ) (Nat.log 2 n)) := by
  unfold allCoversProg
  realize [realizes_wrapPre realizes_log2Prog, realizes_wrapPre realizes_charBitsProg,
    realizes_wrapPre realizes_linearCoversProg, realizes_wrapPre realizes_shortCoversCoreProg,
    realizes_wrapPre realizes_mergeShortFlagsIntoAPBufProg,
    realizes_wrapPre realizes_longCoversProg, realizes_wrapPre realizes_packAPBufProg]
  all_goals
    rcases d with ⟨⟨n, σ⟩, ww⟩
    rcases h with ⟨rfl, hn1, hσ1, hw, hσw, hfr0⟩
    dsimp only at *
    have hb1 : 1 ≤ charBits σ := charBits_pos σ
    have ⟨hbw, hσ_lt⟩ := charBits_lt_width (by omega) hσw
    have ⟨hpow32, hn32⟩ := two_pow_ge_32_mul hw
    have hw8 : 8 * w < 2 ^ w := eight_mul_lt_two_pow (by omega)
    have hlog_le_n : Nat.log 2 n + 1 ≤ n := log_add_one_le_self hn1
    have hpw_le : packedWords n (charBits σ) w ≤ n + 2 := packedWords_le_add_two (by omega) hbw
    try rw [clientState_log2Prog]
    try rw [clientState_charBitsProg]
    try rw [clientResult_log2Prog]
    try rw [clientResult_charBitsProg]
    try first
      | exact (show Fits w _ by unfold Fits; omega)
      | omega
  · unfold WrapPre; dsimp only; exact ⟨by omega, by unfold Fits; omega⟩
  · unfold WrapPre; dsimp only; exact ⟨by omega, by unfold Fits; omega⟩
  · unfold WrapPre; dsimp only
    set logn := Nat.log 2 n; set b := charBits σ; set apBuf := s.frontier
    set s1 := (Memory.spec 0).clientState s (Memory.alloc (3 * (logn + 1)))
    have hs1_fr : s1.frontier = apBuf + 3 * (logn + 1) := rfl
    have hs1_zero : ∀ j < logn + 1, s1.mem (apBuf + 3 * j + 2) = 0 := fun j hj ↦ by
      change clear s.mem apBuf (3 * (logn + 1)) (apBuf + 3 * j + 2) = 0
      unfold clear; split_ifs <;> omega
    exact ⟨rfl, by omega, hn1, hb1, hbw, rfl, by omega, by omega, hs1_zero,
      by unfold Fits; omega, by unfold Fits; omega⟩
  · unfold WrapPre; dsimp only
    exact ⟨by omega, by unfold Fits; omega, allCovers_then_stage hn1 hw hσw hfr0⟩
  · unfold WrapPre; dsimp only
    rw [clientState_log2Prog, clientResult_log2Prog, clientResult_charBitsProg] at hc
    have hc_ge : 4 ≤ Nat.log 2 n / (8 * charBits σ) := by omega
    obtain ⟨⟨h3c, h3cb, _, hfitSC⟩, _, _, _⟩ := allCovers_else_stage hn1 hw hσw hfr0 hc_ge
    exact ⟨rfl, by omega, hb1, by omega, by omega, h3c, h3cb,
      by unfold Fits; omega, hfitSC, by unfold Fits; omega⟩
  · unfold WrapPre; dsimp only
    rw [clientState_log2Prog, clientResult_log2Prog, clientResult_charBitsProg] at hc
    have hc_ge : 4 ≤ Nat.log 2 n / (8 * charBits σ) := by omega
    obtain ⟨⟨h3c, _, _, _⟩, ⟨hfitOF, hz2⟩, _, _⟩ := allCovers_else_stage hn1 hw hσw hfr0 hc_ge
    have hpow22 : 2 ^ (Nat.log 2 n + 2) = 4 * 2 ^ Nat.log 2 n := by ring
    have hpow_pos : 0 < 2 ^ Nat.log 2 n := Nat.two_pow_pos _
    exact ⟨by omega, hfitOF, by unfold Fits; omega, by unfold Fits; omega,
      by unfold Fits; omega, hz2⟩
  · unfold WrapPre; dsimp only
    rw [clientState_log2Prog, clientResult_log2Prog, clientResult_charBitsProg] at hc
    have hc_ge : 4 ≤ Nat.log 2 n / (8 * charBits σ) := by omega
    obtain ⟨⟨h3c, _, h2cb, _⟩, _, ⟨hpk3, hbuf3, hdisj3, hinv3, hbud3, hpow3, h2n3⟩, _⟩ :=
      allCovers_else_stage hn1 hw hσw hfr0 hc_ge
    exact ⟨rfl, by omega, hb1, hc_ge, h3c, h2cb, rfl, hpk3, hbuf3, hdisj3, hinv3, hbud3,
      hpow3, h2n3, by unfold Fits; omega⟩
  · unfold WrapPre; dsimp only
    rw [clientState_log2Prog, clientResult_log2Prog, clientResult_charBitsProg] at hc
    have hc_ge : 4 ≤ Nat.log 2 n / (8 * charBits σ) := by omega
    obtain ⟨_, _, _, hfit4⟩ := allCovers_else_stage hn1 hw hσw hfr0 hc_ge
    exact ⟨by omega, by unfold Fits; omega, hfit4⟩
  · unfold allCoversWork_bound; dsimp only; split_ifs <;> omega

/-! ## 3. Filtered Sublinear-Time Programs for `SCovers(T)` and `LCovers(T)` -/

/-- Sublinear-time Word RAM program computing `SCovers(T)` at the exact paper threshold
`c = ⌊(1/6) log_σ n⌋`. -/
def shortCoversSublinearProg (d : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ :=
  let ((n, σ), w) := d
  do
    let outPtr ← allCoversProg ((n, σ), w)
    let logσ ← logBaseProg (n, σ)
    filterAPsRangeProg ((outPtr, 1), logσ / 6)

/-- Sublinear-time Word RAM program computing `LCovers(T)` at the exact paper threshold
`c = ⌊(1/6) log_σ n⌋`. -/
def longCoversSublinearProg (d : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ :=
  let ((n, σ), w) := d
  do
    let outPtr ← allCoversProg ((n, σ), w)
    let logσ ← logBaseProg (n, σ)
    filterAPsRangeProg ((outPtr, logσ / 6 + 1), n)

private theorem encodeArithProgs_getElem_sub (L : List ArithProg) (q : ℕ) (hq : q < L.length) :
    (encodeArithProgs L)[3 * q]'(by simp; omega) = (L[q]'hq).start ∧
    (encodeArithProgs L)[3 * q + 1]'(by simp; omega) = (L[q]'hq).step ∧
    (encodeArithProgs L)[3 * q + 2]'(by simp; omega) = (L[q]'hq).count :=
  getElem_encodeArithProgs L q hq

private theorem filter_pre_of_allCovers {n σ w lo hi : ℕ} {s : Memory.State}
    (hn1 : 1 ≤ n) (hσ1 : 1 ≤ σ) (hw : Nat.log 2 n + 6 ≤ w) (hσw : σ ≤ 2 ^ (w - 1))
    (hfr0 : s.frontier = 4 + packedWords n (charBits σ) w) (hwf0 : Memory.WellFormed w s)
    (hlo : lo ≤ n + 1) (hhi : hi ≤ n) :
    let outPtr := (Memory.spec 0).clientResult s (allCoversProg ((n, σ), w))
    let s1 := (Memory.spec 0).clientState s (allCoversProg ((n, σ), w))
    let m := s1.mem outPtr
    m ≤ Nat.log 2 n + 1 ∧
    outPtr + 1 + 3 * m ≤ s1.frontier ∧
    Fits w (s1.frontier + 1 + 3 * m + 3) ∧
    Fits w (hi + 1) ∧
    ∀ k < m,
      Fits w (lo + s1.mem (outPtr + 1 + 3 * k + 1) + 1) ∧
      (2 ≤ s1.mem (outPtr + 1 + 3 * k + 2) → s1.mem (outPtr + 1 + 3 * k + 1) ≠ 0 →
        Fits w (s1.mem (outPtr + 1 + 3 * k) +
          (s1.mem (outPtr + 1 + 3 * k + 2) - 1) * s1.mem (outPtr + 1 + 3 * k + 1) + 1) ∧
        Fits w (s1.mem (outPtr + 1 + 3 * k + 2) + 1)) := by
  set T := packedText 4 n (charBits σ) w s.mem
  have hTlen : T.length = n := length_packedText 4 n (charBits σ) w s.mem
  have hread : ∀ j (hj : j < T.length), readPacked 4 (charBits σ) w s.mem j = T[j]'hj :=
    fun j hj ↦ (getElem_packedText hj).symm
  have ⟨_, hn32⟩ := two_pow_ge_32_mul hw
  have hlog_le_n : Nat.log 2 n + 1 ≤ n := log_add_one_le_self hn1
  obtain ⟨aps, _, _, hfront1, hfr1_le, _, hlen1, hprops, hcnt1, hmem1⟩ :=
    allCoversProg_spec (T := T) (σ := σ) (w := w) (s := s) (by omega) hσ1 packedText_lt
      (by rwa [hTlen]) hσw (by rwa [hTlen]) hwf0 hread
  rw [hTlen] at hfront1 hfr1_le hlen1 hprops hcnt1 hmem1
  refine ⟨by rw [hcnt1]; exact hlen1, by rw [hcnt1]; exact hfront1,
    by unfold Fits; rw [hcnt1]; omega, by unfold Fits; omega, fun k hk ↦ ?_⟩
  rw [hcnt1] at hk
  obtain ⟨he0, he1, he2⟩ := encodeArithProgs_getElem_sub aps k hk
  have hm0 : ((Memory.spec 0).clientState s (allCoversProg ((n, σ), w))).mem
      ((Memory.spec 0).clientResult s (allCoversProg ((n, σ), w)) + 1 + 3 * k) =
      (aps[k]'hk).start :=
    (hmem1 (3 * k) (by rw [length_encodeArithProgs]; omega)).trans he0
  have hm1 : ((Memory.spec 0).clientState s (allCoversProg ((n, σ), w))).mem
      ((Memory.spec 0).clientResult s (allCoversProg ((n, σ), w)) + 1 + 3 * k + 1) =
      (aps[k]'hk).step := by
    rw [show (Memory.spec 0).clientResult s (allCoversProg ((n, σ), w)) + 1 + 3 * k + 1 =
      (Memory.spec 0).clientResult s (allCoversProg ((n, σ), w)) + 1 + (3 * k + 1) by omega]
    exact (hmem1 (3 * k + 1) (by rw [length_encodeArithProgs]; omega)).trans he1
  have hm2 : ((Memory.spec 0).clientState s (allCoversProg ((n, σ), w))).mem
      ((Memory.spec 0).clientResult s (allCoversProg ((n, σ), w)) + 1 + 3 * k + 2) =
      (aps[k]'hk).count := by
    rw [show (Memory.spec 0).clientResult s (allCoversProg ((n, σ), w)) + 1 + 3 * k + 2 =
      (Memory.spec 0).clientResult s (allCoversProg ((n, σ), w)) + 1 + (3 * k + 2) by omega]
    exact (hmem1 (3 * k + 2) (by rw [length_encodeArithProgs]; omega)).trans he2
  obtain ⟨_, hst, hsp, hcn, hlast⟩ := hprops (aps[k]'hk) (List.getElem_mem hk)
  rw [hm0, hm1, hm2]
  exact ⟨by unfold Fits; omega, fun h2 _ ↦ ⟨by have := hlast h2; unfold Fits; omega,
    by unfold Fits; omega⟩⟩

private theorem realizes_shortCoversSublinearProg :
    Realizes .exact shortCoversSublinearProg
      (WordEncoding.encode (α := (ℕ × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w d s ↦
        let ((n, σ), ww) := d
        w = ww ∧ 1 ≤ n ∧ 1 ≤ σ ∧ Nat.log 2 n + 6 ≤ w ∧ σ ≤ 2 ^ (w - 1) ∧
        s.frontier = 4 + packedWords n (charBits σ) w ∧
        Memory.WellFormed w s)
      (fun d _ ↦
        let ((n, σ), _) := d
        allCoversWork_bound n (charBits σ) (Nat.log 2 n) + 2 * Nat.log 2 n + 1) := by
  unfold shortCoversSublinearProg
  realize [realizes_allCoversProg, realizes_logBaseProg, realizes_filterAPsRangeProg]
  all_goals
    rcases d with ⟨⟨n, σ⟩, ww⟩
    rcases h with ⟨rfl, hn1, hσ1, hw, hσw, hfr0, hwf0⟩
    dsimp only at *
  all_goals
    have ⟨_, hσ_lt⟩ := charBits_lt_width (by omega) hσw
    have ⟨_, hn32⟩ := two_pow_ge_32_mul hw
    have hlog_le_n : Nat.log 2 n + 1 ≤ n := log_add_one_le_self hn1
    have hls := logBaseProg_spec w n σ ((Memory.spec 0).clientState s (allCoversProg ((n, σ), w)))
    simp only [hls.2.2.1, hls.2.2.2] at *
    have hlogσ_le : (if σ ≤ 1 then 0 else Nat.log σ n) / 6 ≤ n := by
      split_ifs with h1
      · omega
      · have : Nat.log σ n ≤ Nat.log 2 n := Nat.log_anti_left (by decide) (by omega)
        have : Nat.log σ n / 6 ≤ Nat.log σ n := Nat.div_le_self _ _
        omega
    obtain ⟨hm_le, hfront, hfitF, hfitHi, haps⟩ :=
      filter_pre_of_allCovers (lo := 1) hn1 hσ1 hw hσw hfr0 hwf0 (by omega) hlogσ_le
    first
      | exact hfr0 | exact hfront | exact hfitF | exact hfitHi | exact haps
      | exact (show Fits w _ by unfold Fits; omega)
      | omega

private theorem realizes_longCoversSublinearProg :
    Realizes .exact longCoversSublinearProg
      (WordEncoding.encode (α := (ℕ × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w d s ↦
        let ((n, σ), ww) := d
        w = ww ∧ 1 ≤ n ∧ 1 ≤ σ ∧ Nat.log 2 n + 6 ≤ w ∧ σ ≤ 2 ^ (w - 1) ∧
        s.frontier = 4 + packedWords n (charBits σ) w ∧
        Memory.WellFormed w s)
      (fun d _ ↦
        let ((n, σ), _) := d
        allCoversWork_bound n (charBits σ) (Nat.log 2 n) + 2 * Nat.log 2 n + 1) := by
  unfold longCoversSublinearProg
  realize [realizes_allCoversProg, realizes_logBaseProg, realizes_filterAPsRangeProg]
  all_goals
    rcases d with ⟨⟨n, σ⟩, ww⟩
    rcases h with ⟨rfl, hn1, hσ1, hw, hσw, hfr0, hwf0⟩
    dsimp only at *
  all_goals
    have ⟨_, hσ_lt⟩ := charBits_lt_width (by omega) hσw
    have ⟨_, hn32⟩ := two_pow_ge_32_mul hw
    have hlog_le_n : Nat.log 2 n + 1 ≤ n := log_add_one_le_self hn1
    have hls := logBaseProg_spec w n σ ((Memory.spec 0).clientState s (allCoversProg ((n, σ), w)))
    simp only [hls.2.2.1, hls.2.2.2] at *
    have hlogσ_le : (if σ ≤ 1 then 0 else Nat.log σ n) / 6 + 1 ≤ n + 1 := by
      split_ifs with h1
      · omega
      · have : Nat.log σ n ≤ Nat.log 2 n := Nat.log_anti_left (by decide) (by omega)
        have : Nat.log σ n / 6 ≤ Nat.log σ n := Nat.div_le_self _ _
        omega
    obtain ⟨hm_le, hfront, hfitF, hfitHi, haps⟩ :=
      filter_pre_of_allCovers hn1 hσ1 hw hσw hfr0 hwf0 hlogσ_le le_rfl
    first
      | exact hfr0 | exact hfront | exact hfitF | exact hfitHi | exact haps
      | exact (show Fits w _ by unfold Fits; omega)
      | omega

/-! ## 4. Headline Word RAM Theorems
-/

private theorem encodePackedText_init_facts {T : List ℕ} {σ w : ℕ}
    (hn : 1 ≤ T.length) (hσ : 1 ≤ σ) (hT : ∀ a ∈ T, a < σ)
    (hw : Nat.log 2 T.length + 6 ≤ w) (hσw : σ ≤ 2 ^ (w - 1)) :
    let words := encodePackedText σ w T
    let s0 := Memory.State.init words
    (∀ i : Fin (WordEncoding.width ((ℕ × ℕ) × ℕ)),
      words.getD i.val 0 = WordEncoding.encode ((T.length, σ), w) i) ∧
    WordEncoding.width ((ℕ × ℕ) × ℕ) ≤ words.length ∧
    Fits w (words.length + 1) ∧
    InputFits w words ∧
    Memory.WellFormed w s0 ∧
    s0.frontier = 4 + packedWords T.length (charBits σ) w ∧
    ∀ j (hj : j < T.length), readPacked 4 (charBits σ) w s0.mem j = T[j]'hj := by
  set words := encodePackedText σ w T
  set b := charBits σ
  have ⟨hbw, hσ1⟩ := charBits_lt_width (by omega) hσw
  have ⟨_, hn32⟩ := two_pow_ge_32_mul hw
  have hpw_le : packedWords T.length b w ≤ T.length + 2 := packedWords_le_add_two (by omega) hbw
  have hlen : words.length = 3 + packedWords T.length b w := length_encodePackedText σ w T
  have hfit_len : Fits w (words.length + 1) := by unfold Fits; omega
  have hin : InputFits w words := by
    refine ⟨hfit_len.of_le (by omega), fun x hx ↦ ?_⟩
    rcases mem_encodePackedText.mp hx with rfl | rfl | rfl | hx
    · unfold Fits; omega
    · unfold Fits; omega
    · exact Nat.lt_two_pow_self
    · exact packListWords_mem_lt (by omega) hbw.le T hx
  refine ⟨fun i ↦ by fin_cases i <;> rfl,
    by change 3 ≤ words.length; omega, hfit_len, hin,
    Memory.wellFormed_init hin hfit_len,
    by change words.length + 1 = _; omega,
    readPacked_init_encodePackedText (by omega) hT⟩

/-- **Theorem `\label{thm:main1}`** (`main.tex:109-111`):
There exists a fixed width-blind standard Word RAM program (`Program .standard r`,
`¬prog.ReadsWidth`) and a universal constant `C` such that for every nonempty string `T` of length
`n` over an alphabet `[0, σ)` (`1 ≤ σ ≤ 2 ^ (w - 1)`) given in packed representation
`encodePackedText σ w T` on a `w`-bit machine (`w ≥ Nat.log 2 n + 6`), running `prog` halts in
`O(n * charBits σ / max 1 (Nat.log 2 n) + 1)` Word RAM steps (which is `O(n / Real.logb σ n)` by
`sublinear_nat_le_real_logb`), returning a pointer `outPtr` to a representation `aps` of all covers
`coverLengths T` consisting of at most `Nat.log 2 n + 1` pairwise-disjoint arithmetic progressions
encoded as `[aps.length] ++ encodeArithProgs aps` in final memory `y.mem`. -/
theorem all_covers_sublinear_time :
    ∃ r C pc : ℕ, ∃ prog : Program .standard r, ¬prog.ReadsWidth ∧
      ∀ (T : List ℕ) (σ w : ℕ),
        1 ≤ T.length → 1 ≤ σ → (∀ a ∈ T, a < σ) →
        Nat.log 2 T.length + 6 ≤ w → σ ≤ 2 ^ (w - 1) →
        ∃ y steps outPtr, ∃ aps : List ArithProg,
          Runs w prog (State.init (encodePackedText σ w T)) ⟨pc, y⟩ steps ∧
          step w prog ⟨pc, y⟩ = .halt outPtr ∧
          RepresentsSet (coverLengths T) aps ∧
          aps.length ≤ Nat.log 2 T.length + 1 ∧
          y.mem outPtr = aps.length ∧
          (∀ j (hj : j < (encodeArithProgs aps).length),
            y.mem (outPtr + 1 + j) = (encodeArithProgs aps)[j]'hj) ∧
          steps + 1 ≤ C * (T.length * charBits σ / max 1 (Nat.log 2 T.length) + 1) := by
  obtain ⟨r, C, pc, prog, hnw, _, _, hrun⟩ :=
    realizes_allCoversProg.exists_standard_basis_init_program_state_from_words (0 : Fin 1)
  refine ⟨r, C * 9000 + 2, pc, prog, hnw, fun T σ w hn hσ hT hw hσw ↦ ?_⟩
  obtain ⟨hlay, hlen_w, hfit_len, hin, hwf0, hfr0, hread0⟩ :=
    encodePackedText_init_facts hn hσ hT hw hσw
  set words := encodePackedText σ w T
  set s0 := Memory.State.init words
  obtain ⟨aps, hv, hcost, _, _, hrep, hlen_aps, _, hcnt, hmem⟩ :=
    allCoversProg_spec (T := T) (σ := σ) (w := w) (s := s0) hn hσ
      (fun a ha ↦ lt_two_pow_charBits (hT a ha)) hw hσw hfr0 hwf0 hread0
  obtain ⟨y, steps, hruns, hhalt, hmem_y, _, htime⟩ :=
    hrun w ((T.length, σ), w) words hlay hlen_w hfit_len hin ⟨rfl, hn, hσ, hw, hσw, hfr0⟩ hv
  set outPtr := (Memory.spec 0).clientResult s0 (allCoversProg ((T.length, σ), w))
  have hout_eq : WordEncoding.encode
      ((Memory.spec w).clientResult s0 (allCoversProg ((T.length, σ), w))) (0 : Fin 1) =
      outPtr := by
    rw [clientResult_width]; rfl
  rw [hout_eq] at hhalt
  have hymem : y.mem = ((Memory.spec 0).clientState s0 (allCoversProg ((T.length, σ), w))).mem := by
    have h1 := congrArg Memory.State.mem hmem_y
    rwa [clientState_width] at h1
  refine ⟨y, steps, outPtr, aps, hruns, hhalt, hrep, hlen_aps, by rw [hymem]; exact hcnt,
    fun j hj ↦ by rw [hymem]; exact hmem j hj, ?_⟩
  have hmulC := Nat.mul_le_mul_left C hcost
  have hC1 : C * (9000 * (T.length * charBits σ / max 1 (Nat.log 2 T.length) + 1)) =
      (C * 9000) * (T.length * charBits σ / max 1 (Nat.log 2 T.length) + 1) := by ring
  have hC2 : (C * 9000) * (T.length * charBits σ / max 1 (Nat.log 2 T.length) + 1) + 1 ≤
      (C * 9000 + 2) * (T.length * charBits σ / max 1 (Nat.log 2 T.length) + 1) := by
    rw [Nat.add_mul]; omega
  dsimp only at htime
  change steps + 1 ≤ C * (memoryCost (allCoversProg ((T.length, σ), w)) s0 +
      allCoversWork_bound T.length (charBits σ) (Nat.log 2 T.length) + 1) + 1 at htime
  omega

/-- **Lemma `\label{lem:short}`** (`main.tex:226-228`):
There exists a fixed width-blind standard Word RAM program (`Program .standard r`,
`¬prog.ReadsWidth`) and a universal constant `C` such that for every nonempty packed text `T` of
length `n` over `[0, σ)`, setting the paper threshold `c = if σ ≤ 1 then 0 else Nat.log σ n / 6`,
running `prog` computes a representation of `shortCoverLengths T c` (`SCovers(T)`) of at most
`Nat.log 2 n + 1` pairwise-disjoint arithmetic progressions in
`O(n * charBits σ / max 1 (Nat.log 2 n) + 1)` (`O(n / log_σ n)`) Word RAM time. -/
theorem short_covers_sublinear_time :
    ∃ r C pc : ℕ, ∃ prog : Program .standard r, ¬prog.ReadsWidth ∧
      ∀ (T : List ℕ) (σ w : ℕ),
        1 ≤ T.length → 1 ≤ σ → (∀ a ∈ T, a < σ) →
        Nat.log 2 T.length + 6 ≤ w → σ ≤ 2 ^ (w - 1) →
        let c := if σ ≤ 1 then 0 else Nat.log σ T.length / 6
        ∃ y steps outPtr, ∃ aps : List ArithProg,
          Runs w prog (State.init (encodePackedText σ w T)) ⟨pc, y⟩ steps ∧
          step w prog ⟨pc, y⟩ = .halt outPtr ∧
          RepresentsSet (shortCoverLengths T c) aps ∧
          aps.length ≤ Nat.log 2 T.length + 1 ∧
          y.mem outPtr = aps.length ∧
          (∀ j (hj : j < (encodeArithProgs aps).length),
            y.mem (outPtr + 1 + j) = (encodeArithProgs aps)[j]'hj) ∧
          steps + 1 ≤ C * (T.length * charBits σ / max 1 (Nat.log 2 T.length) + 1) := by
  obtain ⟨r, C, pc, prog, hnw, _, _, hrun⟩ :=
    realizes_shortCoversSublinearProg.exists_standard_basis_init_program_state_from_words
      (0 : Fin 1)
  refine ⟨r, C * 9100 + 2, pc, prog, hnw, fun T σ w hn hσ hT hw hσw ↦ ?_⟩
  obtain ⟨hlay, hlen_w, hfit_len, hin, hwf0, hfr0, hread0⟩ :=
    encodePackedText_init_facts hn hσ hT hw hσw
  set words := encodePackedText σ w T
  set s0 := Memory.State.init words
  have ⟨_, hn32⟩ := two_pow_ge_32_mul hw
  have hlog_le_n : Nat.log 2 T.length + 1 ≤ T.length := log_add_one_le_self hn
  have ⟨_, hlog_T, _⟩ := common_time_bounds hn (charBits_pos σ)
  obtain ⟨aps1, hv1, hcost1, hfront1, hfr1_le, hrep1, hlen1, hprops1, hcnt1, hmem1⟩ :=
    allCoversProg_spec (T := T) (σ := σ) (w := w) (s := s0) hn hσ
      (fun a ha ↦ lt_two_pow_charBits (hT a ha)) hw hσw hfr0 hwf0 hread0
  set out1 := (Memory.spec 0).clientResult s0 (allCoversProg ((T.length, σ), w))
  set s1 := (Memory.spec 0).clientState s0 (allCoversProg ((T.length, σ), w))
  have hls := logBaseProg_spec w T.length σ s1
  set logσ := if σ ≤ 1 then 0 else Nat.log σ T.length
  set c := logσ / 6
  have hc_le : c ≤ T.length := by
    dsimp only [c, logσ]; split_ifs
    · omega
    · have : Nat.log σ T.length ≤ Nat.log 2 T.length := Nat.log_anti_left (by decide) (by omega)
      have : Nat.log σ T.length / 6 ≤ Nat.log σ T.length := Nat.div_le_self _ _
      omega
  have hF := filterAPsRangeProg_spec (S := coverLengths T) (aps := aps1) (w := w)
    (outPtr := out1) (lo := 1) (hi := c) (s := s1) hrep1 (fun ap hap ↦ (hprops1 ap hap).1)
    hfront1 hcnt1 hmem1 (by unfold Fits; omega)
    (fun ap hap ↦ by obtain ⟨_, h1, h2, h3, _⟩ := hprops1 ap hap; exact ⟨by unfold Fits; omega,
      by unfold Fits; omega, by unfold Fits; omega⟩)
    (by unfold Fits; omega)
  have hS_eq : (coverLengths T).filter (fun x ↦ 1 ≤ x ∧ x ≤ c) = shortCoverLengths T c := by
    ext x; simp only [mem_shortCoverLengths, Finset.mem_filter, mem_coverLengths]
    constructor
    · rintro ⟨hx, _, hle⟩; exact ⟨hx, hle⟩
    · rintro ⟨⟨hx1, hx2, hx3⟩, hle⟩; exact ⟨⟨hx1, hx2, hx3⟩, hx1, hle⟩
  have hst1_def : (Memory.spec 0).clientState s0 (allCoversProg ((T.length, σ), w)) = s1 := rfl
  have hres1_def : (Memory.spec 0).clientResult s0 (allCoversProg ((T.length, σ), w)) = out1 := rfl
  have hls_res_div : (Memory.spec 0).clientResult s1 (logBaseProg (T.length, σ)) / 6 = c := by
    rw [hls.2.2.2]
  have hv_all : (Memory.spec w).ValidHistory s0
      ((Memory.spec w).clientHistory s0 (shortCoversSublinearProg ((T.length, σ), w))) := by
    unfold shortCoversSublinearProg; dsimp only
    refine validHistory_bind_step hv1 ?_
    rw [hst1_def, hres1_def]
    refine validHistory_bind_step hls.1 ?_
    rw [hls.2.2.1, hls_res_div]; exact hF.1
  have hst_all : (Memory.spec 0).clientState s0 (shortCoversSublinearProg ((T.length, σ), w)) =
      (Memory.spec 0).clientState s1 (filterAPsRangeProg ((out1, 1), c)) := by
    unfold shortCoversSublinearProg; dsimp only
    rw [StateTransitionSpec.clientState_bind, hst1_def, hres1_def,
      StateTransitionSpec.clientState_bind, hls.2.2.1, hls_res_div]
  have hres_all : (Memory.spec 0).clientResult s0 (shortCoversSublinearProg ((T.length, σ), w)) =
      (Memory.spec 0).clientResult s1 (filterAPsRangeProg ((out1, 1), c)) := by
    unfold shortCoversSublinearProg; dsimp only
    rw [StateTransitionSpec.clientResult_bind, hst1_def, hres1_def,
      StateTransitionSpec.clientResult_bind, hls.2.2.1, hls_res_div]
  have hmc_all : memoryCost (shortCoversSublinearProg ((T.length, σ), w)) s0 ≤
      memoryCost (allCoversProg ((T.length, σ), w)) s0 + (9 * aps1.length + 4) := by
    unfold shortCoversSublinearProg; dsimp only
    rw [memoryCost_bind', hst1_def, hres1_def, memoryCost_bind', hls.2.1, hls.2.2.1, hls_res_div]
    have := hF.2.1; omega
  obtain ⟨y, steps, hruns, hhalt, hmem_y, _, htime⟩ :=
    hrun w ((T.length, σ), w) words hlay hlen_w hfit_len hin
      ⟨rfl, hn, hσ, hw, hσw, hfr0, hwf0⟩ hv_all
  set out2 := (Memory.spec 0).clientResult s1 (filterAPsRangeProg ((out1, 1), c))
  have hout_eq : WordEncoding.encode
      ((Memory.spec w).clientResult s0 (shortCoversSublinearProg ((T.length, σ), w)))
      (0 : Fin 1) = out2 := by
    rw [clientResult_width, hres_all]; rfl
  rw [hout_eq] at hhalt
  have hymem : y.mem =
      ((Memory.spec 0).clientState s1 (filterAPsRangeProg ((out1, 1), c))).mem := by
    have h1 := congrArg Memory.State.mem hmem_y
    rwa [clientState_width, hst_all] at h1
  set aps2 := (aps1.map fun ap ↦ clipAP ap 1 c).filter fun ap ↦ decide (ap.count ≠ 0)
  have hc_eq : c = if σ ≤ 1 then 0 else Nat.log σ T.length / 6 := by
    dsimp only [c, logσ]; split_ifs <;> rfl
  refine ⟨y, steps, out2, aps2, hruns, hhalt, by rw [← hc_eq, ← hS_eq]; exact hF.2.2.2.2.1,
    hF.2.2.2.2.2.1.trans hlen1, by rw [hymem]; exact hF.2.2.2.2.2.2.1,
    fun j hj ↦ by rw [hymem]; exact hF.2.2.2.2.2.2.2 j hj, ?_⟩
  have htot : memoryCost (shortCoversSublinearProg ((T.length, σ), w)) s0 +
      (allCoversWork_bound T.length (charBits σ) (Nat.log 2 T.length) +
        2 * Nat.log 2 T.length + 1) + 1 ≤
      9100 * (T.length * charBits σ / max 1 (Nat.log 2 T.length) + 1) := by omega
  have hmulC := Nat.mul_le_mul_left C htot
  have hC1 : C * (9100 * (T.length * charBits σ / max 1 (Nat.log 2 T.length) + 1)) =
      (C * 9100) * (T.length * charBits σ / max 1 (Nat.log 2 T.length) + 1) := by ring
  have hC2 : (C * 9100) * (T.length * charBits σ / max 1 (Nat.log 2 T.length) + 1) + 1 ≤
      (C * 9100 + 2) * (T.length * charBits σ / max 1 (Nat.log 2 T.length) + 1) := by
    rw [Nat.add_mul]; omega
  dsimp only at htime
  change steps + 1 ≤ C * (memoryCost (shortCoversSublinearProg ((T.length, σ), w)) s0 +
      (allCoversWork_bound T.length (charBits σ) (Nat.log 2 T.length) +
        2 * Nat.log 2 T.length + 1) + 1) + 1 at htime
  omega

/-- **Lemma `\label{lem:long}`** (`main.tex:303-305`):
There exists a fixed width-blind standard Word RAM program (`Program .standard r`,
`¬prog.ReadsWidth`) and a universal constant `C` such that for every nonempty packed text `T` of
length `n` over `[0, σ)`, setting the paper threshold `c = if σ ≤ 1 then 0 else Nat.log σ n / 6`,
running `prog` computes a representation of `longCoverLengths T c` (`LCovers(T)`) of at most
`Nat.log 2 n + 1` pairwise-disjoint arithmetic progressions in
`O(n * charBits σ / max 1 (Nat.log 2 n) + 1)` (`O(n / log_σ n)`) Word RAM time, proved
unconditionally under standard Lean axioms. -/
theorem long_covers_sublinear_time :
    ∃ r C pc : ℕ, ∃ prog : Program .standard r, ¬prog.ReadsWidth ∧
      ∀ (T : List ℕ) (σ w : ℕ),
        1 ≤ T.length → 1 ≤ σ → (∀ a ∈ T, a < σ) →
        Nat.log 2 T.length + 6 ≤ w → σ ≤ 2 ^ (w - 1) →
        let c := if σ ≤ 1 then 0 else Nat.log σ T.length / 6
        ∃ y steps outPtr, ∃ aps : List ArithProg,
          Runs w prog (State.init (encodePackedText σ w T)) ⟨pc, y⟩ steps ∧
          step w prog ⟨pc, y⟩ = .halt outPtr ∧
          RepresentsSet (longCoverLengths T c) aps ∧
          aps.length ≤ Nat.log 2 T.length + 1 ∧
          y.mem outPtr = aps.length ∧
          (∀ j (hj : j < (encodeArithProgs aps).length),
            y.mem (outPtr + 1 + j) = (encodeArithProgs aps)[j]'hj) ∧
          steps + 1 ≤ C * (T.length * charBits σ / max 1 (Nat.log 2 T.length) + 1) := by
  obtain ⟨r, C, pc, prog, hnw, _, _, hrun⟩ :=
    realizes_longCoversSublinearProg.exists_standard_basis_init_program_state_from_words (0 : Fin 1)
  refine ⟨r, C * 9100 + 2, pc, prog, hnw, fun T σ w hn hσ hT hw hσw ↦ ?_⟩
  obtain ⟨hlay, hlen_w, hfit_len, hin, hwf0, hfr0, hread0⟩ :=
    encodePackedText_init_facts hn hσ hT hw hσw
  set words := encodePackedText σ w T
  set s0 := Memory.State.init words
  have ⟨_, hn32⟩ := two_pow_ge_32_mul hw
  have hlog_le_n : Nat.log 2 T.length + 1 ≤ T.length := log_add_one_le_self hn
  have ⟨_, hlog_T, _⟩ := common_time_bounds hn (charBits_pos σ)
  obtain ⟨aps1, hv1, hcost1, hfront1, hfr1_le, hrep1, hlen1, hprops1, hcnt1, hmem1⟩ :=
    allCoversProg_spec (T := T) (σ := σ) (w := w) (s := s0) hn hσ
      (fun a ha ↦ lt_two_pow_charBits (hT a ha)) hw hσw hfr0 hwf0 hread0
  set out1 := (Memory.spec 0).clientResult s0 (allCoversProg ((T.length, σ), w))
  set s1 := (Memory.spec 0).clientState s0 (allCoversProg ((T.length, σ), w))
  have hls := logBaseProg_spec w T.length σ s1
  set logσ := if σ ≤ 1 then 0 else Nat.log σ T.length
  set c := logσ / 6
  have hc_le : c ≤ T.length := by
    dsimp only [c, logσ]; split_ifs
    · omega
    · have : Nat.log σ T.length ≤ Nat.log 2 T.length := Nat.log_anti_left (by decide) (by omega)
      have : Nat.log σ T.length / 6 ≤ Nat.log σ T.length := Nat.div_le_self _ _
      omega
  have hF := filterAPsRangeProg_spec (S := coverLengths T) (aps := aps1) (w := w)
    (outPtr := out1) (lo := c + 1) (hi := T.length) (s := s1) hrep1
    (fun ap hap ↦ (hprops1 ap hap).1)
    hfront1 hcnt1 hmem1 (by unfold Fits; omega)
    (fun ap hap ↦ by obtain ⟨_, h1, h2, h3, _⟩ := hprops1 ap hap; exact ⟨by unfold Fits; omega,
      by unfold Fits; omega, by unfold Fits; omega⟩)
    (by unfold Fits; omega)
  have hL_eq : (coverLengths T).filter (fun x ↦ c + 1 ≤ x ∧ x ≤ T.length) =
      longCoverLengths T c := by
    ext x; simp only [mem_longCoverLengths, Finset.mem_filter, mem_coverLengths]
    constructor
    · rintro ⟨hx, hgt, _⟩; exact ⟨hx, by omega⟩
    · rintro ⟨⟨hx1, hx2, hx3⟩, hgt⟩; exact ⟨⟨hx1, hx2, hx3⟩, by omega, hx2⟩
  have hst1_def : (Memory.spec 0).clientState s0 (allCoversProg ((T.length, σ), w)) = s1 := rfl
  have hres1_def : (Memory.spec 0).clientResult s0 (allCoversProg ((T.length, σ), w)) = out1 := rfl
  have hls_res_div : (Memory.spec 0).clientResult s1 (logBaseProg (T.length, σ)) / 6 = c := by
    rw [hls.2.2.2]
  have hv_all : (Memory.spec w).ValidHistory s0
      ((Memory.spec w).clientHistory s0 (longCoversSublinearProg ((T.length, σ), w))) := by
    unfold longCoversSublinearProg; dsimp only
    refine validHistory_bind_step hv1 ?_
    rw [hst1_def, hres1_def]
    refine validHistory_bind_step hls.1 ?_
    rw [hls.2.2.1, hls_res_div]; exact hF.1
  have hst_all : (Memory.spec 0).clientState s0 (longCoversSublinearProg ((T.length, σ), w)) =
      (Memory.spec 0).clientState s1 (filterAPsRangeProg ((out1, c + 1), T.length)) := by
    unfold longCoversSublinearProg; dsimp only
    rw [StateTransitionSpec.clientState_bind, hst1_def, hres1_def,
      StateTransitionSpec.clientState_bind, hls.2.2.1, hls_res_div]
  have hres_all : (Memory.spec 0).clientResult s0 (longCoversSublinearProg ((T.length, σ), w)) =
      (Memory.spec 0).clientResult s1 (filterAPsRangeProg ((out1, c + 1), T.length)) := by
    unfold longCoversSublinearProg; dsimp only
    rw [StateTransitionSpec.clientResult_bind, hst1_def, hres1_def,
      StateTransitionSpec.clientResult_bind, hls.2.2.1, hls_res_div]
  have hmc_all : memoryCost (longCoversSublinearProg ((T.length, σ), w)) s0 ≤
      memoryCost (allCoversProg ((T.length, σ), w)) s0 + (9 * aps1.length + 4) := by
    unfold longCoversSublinearProg; dsimp only
    rw [memoryCost_bind', hst1_def, hres1_def, memoryCost_bind', hls.2.1, hls.2.2.1, hls_res_div]
    have := hF.2.1; omega
  obtain ⟨y, steps, hruns, hhalt, hmem_y, _, htime⟩ :=
    hrun w ((T.length, σ), w) words hlay hlen_w hfit_len hin
      ⟨rfl, hn, hσ, hw, hσw, hfr0, hwf0⟩ hv_all
  set out2 := (Memory.spec 0).clientResult s1 (filterAPsRangeProg ((out1, c + 1), T.length))
  have hout_eq : WordEncoding.encode
      ((Memory.spec w).clientResult s0 (longCoversSublinearProg ((T.length, σ), w)))
      (0 : Fin 1) = out2 := by
    rw [clientResult_width, hres_all]; rfl
  rw [hout_eq] at hhalt
  have hymem : y.mem =
      ((Memory.spec 0).clientState s1 (filterAPsRangeProg ((out1, c + 1), T.length))).mem := by
    have h1 := congrArg Memory.State.mem hmem_y
    rwa [clientState_width, hst_all] at h1
  set aps2 := (aps1.map fun ap ↦ clipAP ap (c + 1) T.length).filter fun ap ↦ decide (ap.count ≠ 0)
  have hc_eq : c = if σ ≤ 1 then 0 else Nat.log σ T.length / 6 := by
    dsimp only [c, logσ]; split_ifs <;> rfl
  refine ⟨y, steps, out2, aps2, hruns, hhalt, by rw [← hc_eq, ← hL_eq]; exact hF.2.2.2.2.1,
    hF.2.2.2.2.2.1.trans hlen1, by rw [hymem]; exact hF.2.2.2.2.2.2.1,
    fun j hj ↦ by rw [hymem]; exact hF.2.2.2.2.2.2.2 j hj, ?_⟩
  have htot : memoryCost (longCoversSublinearProg ((T.length, σ), w)) s0 +
      (allCoversWork_bound T.length (charBits σ) (Nat.log 2 T.length) +
        2 * Nat.log 2 T.length + 1) + 1 ≤
      9100 * (T.length * charBits σ / max 1 (Nat.log 2 T.length) + 1) := by omega
  have hmulC := Nat.mul_le_mul_left C htot
  have hC1 : C * (9100 * (T.length * charBits σ / max 1 (Nat.log 2 T.length) + 1)) =
      (C * 9100) * (T.length * charBits σ / max 1 (Nat.log 2 T.length) + 1) := by ring
  have hC2 : (C * 9100) * (T.length * charBits σ / max 1 (Nat.log 2 T.length) + 1) + 1 ≤
      (C * 9100 + 2) * (T.length * charBits σ / max 1 (Nat.log 2 T.length) + 1) := by
    rw [Nat.add_mul]; omega
  dsimp only at htime
  change steps + 1 ≤ C * (memoryCost (longCoversSublinearProg ((T.length, σ), w)) s0 +
      (allCoversWork_bound T.length (charBits σ) (Nat.log 2 T.length) +
        2 * Nat.log 2 T.length + 1) + 1) + 1 at htime
  omega

end Papers.arxiv_2409_14559

end
