module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charlie Dickens, Eric Bax, Alexander
   Saydakov, "Key Compression Limits for $k$-Minimum Value Sketches", arXiv:2409.02852 (v1),
   https://arxiv.org/abs/2409.02852. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.BitVec
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# KMV Sketch Compression and Decompression

This module formalizes the $k$-Minimum Values (KMV) sketch compression and decompression
algorithm of Section 3.1 ("Implementing Compression") and Figure `fig:compression_example` from
Dickens, Bax, and Saydakov (`arXiv:2409.02852v1`).

Given $k$ strictly positive sorted $b$-bit hash keys $0 < h[0] < h[1] < \dots < h[k-1] < 2^b$:
- Step A computes successive differences $\Delta_0 = h[0]$ and $\Delta_{j+1} = h[j+1] - h[j]$,
  which are strictly positive, suffer no bitvector underflow or unsigned overflow, and
  telescope back to $h$.
- Step B computes the bitwise OR of all $\Delta_j$ and counts its leading zero bits $m$, proving
  that $m = \min_j \mathrm{clz}(\Delta_j)$, that $m < b$ when $k \ge 1$, and that under the
  Apache DataSketches $63$-bit convention ($b = 64$, $h[j] < 2^{63}$) we have $1 \le m \le 63 <
  2^6$.
- Step C stores $m$ together with the lower $x = b - m$ bits $\delta_j$ of each $\Delta_j$,
  establishing lossless round-trip recovery (`decompressKmv (compressKmv h) = h`), payload
  bit/byte counts, lossless 8-key block packing (`pack8`/`unpack8`), the DataSketches
  32792-byte uncompressed size identity, and a concrete non-vacuity witness.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2409_02852

/-! ## Section 1: Sorted Strictly Positive Hash Keys -/

/-- Strict monotonicity of the natural-number values of a `BitVec b` array is equivalent to
pairwise strict `BitVec` inequality. -/
theorem bitVec_strictMono_iff {b k : ℕ} {h : Fin k → BitVec b} :
    StrictMono (fun i ↦ (h i).toNat) ↔ ∀ ⦃i j : Fin k⦄, i < j → h i < h j := by
  constructor
  · intro hmono i j hij
    exact BitVec.lt_def.mpr (hmono hij)
  · intro hlt i j hij
    exact BitVec.lt_def.mp (hlt hij)

/-- If the first key is strictly positive and keys are strictly increasing, then every key is
strictly positive. -/
theorem forall_pos_of_zero_lt_of_strictMono {b k : ℕ} {h : Fin k → BitVec b}
    (hk : 0 < k) (h0 : 0#b < h ⟨0, hk⟩) (hmono : StrictMono (fun i ↦ (h i).toNat)) :
    ∀ i : Fin k, 0#b < h i := by
  intro i
  rw [BitVec.lt_def, BitVec.toNat_zero] at h0 ⊢
  rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
  · have hi : i = ⟨0, hk⟩ := Fin.ext hi0
    simpa [hi] using h0
  · have hlt : (⟨0, hk⟩ : Fin k) < i := hipos
    exact Nat.lt_trans h0 (hmono hlt)

/-- Converts a family of `b`-bit natural-number keys into `BitVec b` keys. -/
def keysOfNat {b k : ℕ} (hNat : Fin k → ℕ) (hlt : ∀ i : Fin k, hNat i < 2 ^ b)
    (i : Fin k) : BitVec b :=
  BitVec.ofNatLT (hNat i) (hlt i)

/-- Unapplied definitional equation for `keysOfNat`. -/
theorem keysOfNat_def {b k : ℕ} (hNat : Fin k → ℕ) (hlt : ∀ i : Fin k, hNat i < 2 ^ b) :
    keysOfNat hNat hlt = fun i ↦ BitVec.ofNatLT (hNat i) (hlt i) := by
  rfl

/-- Applied evaluation rule for `keysOfNat`. -/
@[simp]
theorem keysOfNat_apply {b k : ℕ} (hNat : Fin k → ℕ) (hlt : ∀ i : Fin k, hNat i < 2 ^ b)
    (i : Fin k) : keysOfNat hNat hlt i = BitVec.ofNatLT (hNat i) (hlt i) := by
  rfl

/-- Converting natural-number keys preserves their numerical values. -/
theorem toNat_keysOfNat {b k : ℕ} (hNat : Fin k → ℕ) (hlt : ∀ i : Fin k, hNat i < 2 ^ b)
    (i : Fin k) : (keysOfNat hNat hlt i).toNat = hNat i := by
  simp

/-- Positivity of `keysOfNat` keys reduces to positivity of the natural-number keys. -/
theorem keysOfNat_pos_iff {b k : ℕ} (hNat : Fin k → ℕ) (hlt : ∀ i : Fin k, hNat i < 2 ^ b) :
    (∀ i : Fin k, 0#b < keysOfNat hNat hlt i) ↔ ∀ i : Fin k, 0 < hNat i := by
  simp [BitVec.lt_def]

/-- Strict monotonicity of `keysOfNat` keys reduces to strict monotonicity of `hNat`. -/
theorem keysOfNat_strictMono_iff {b k : ℕ} (hNat : Fin k → ℕ)
    (hlt : ∀ i : Fin k, hNat i < 2 ^ b) :
    StrictMono (fun i ↦ (keysOfNat hNat hlt i).toNat) ↔ StrictMono hNat := by
  simp

/-! ## Section 2: Successive Differences and Telescoping Reconstruction (Step A) -/

/-- Successive differences of an array of `b`-bit hash keys: `Δ_0 = h[0]` and
`Δ_{j+1} = h[j+1] - h[j]`. -/
def diffSeq {b k : ℕ} (h : Fin k → BitVec b) (j : Fin k) : BitVec b :=
  if hj : j.1 = 0 then h j
  else h j - h ⟨j.1 - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hj) Nat.one_pos) j.isLt⟩

/-- Unapplied definitional equation for `diffSeq`. -/
theorem diffSeq_def {b k : ℕ} (h : Fin k → BitVec b) :
    diffSeq h = fun j ↦
      if hj : j.1 = 0 then h j
      else
        h j -
          h ⟨j.1 - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hj) Nat.one_pos) j.isLt⟩ := by
  rfl

/-- Applied evaluation rule for `diffSeq`. -/
@[simp]
theorem diffSeq_apply {b k : ℕ} (h : Fin k → BitVec b) (j : Fin k) :
    diffSeq h j =
      if hj : j.1 = 0 then h j
      else
        h j -
          h ⟨j.1 - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hj) Nat.one_pos) j.isLt⟩ := by
  rfl

/-- Base case of `diffSeq` at index `0`. -/
theorem diffSeq_zero {b k : ℕ} (h : Fin k → BitVec b) (hk : 0 < k) :
    diffSeq h ⟨0, hk⟩ = h ⟨0, hk⟩ := by
  simp

/-- Successive case of `diffSeq` at index `r + 1`. -/
theorem diffSeq_succ {b k : ℕ} (h : Fin k → BitVec b) {r : ℕ} (hr : r + 1 < k) :
    diffSeq h ⟨r + 1, hr⟩ = h ⟨r + 1, hr⟩ - h ⟨r, Nat.lt_of_succ_lt hr⟩ := by
  simp

/-- Natural-number value of `diffSeq` at index `0`. -/
theorem toNat_diffSeq_zero {b k : ℕ} (h : Fin k → BitVec b) (hk : 0 < k) :
    (diffSeq h ⟨0, hk⟩).toNat = (h ⟨0, hk⟩).toNat := by
  simp

/-- Under strict monotonicity, `diffSeq` at `r + 1` computes the exact natural-number difference
without `BitVec` underflow. -/
theorem toNat_diffSeq_succ {b k : ℕ} {h : Fin k → BitVec b}
    (hmono : StrictMono (fun i ↦ (h i).toNat)) {r : ℕ} (hr : r + 1 < k) :
    (diffSeq h ⟨r + 1, hr⟩).toNat =
      (h ⟨r + 1, hr⟩).toNat - (h ⟨r, Nat.lt_of_succ_lt hr⟩).toNat := by
  have hle : h ⟨r, Nat.lt_of_succ_lt hr⟩ ≤ h ⟨r + 1, hr⟩ := by
    rw [BitVec.le_def]
    exact Nat.le_of_lt (hmono (Nat.lt_succ_self r))
  rw [diffSeq_succ, BitVec.toNat_sub_of_le hle]

/-- Every successive difference of strictly positive strictly increasing keys is positive. -/
theorem diffSeq_pos {b k : ℕ} {h : Fin k → BitVec b}
    (hpos : ∀ i : Fin k, 0#b < h i) (hmono : StrictMono (fun i ↦ (h i).toNat))
    (j : Fin k) : 0#b < diffSeq h j := by
  rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
  · have hj : j = ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt⟩ := Fin.ext hj0
    rw [hj, diffSeq_zero]
    exact hpos ⟨0, _⟩
  · obtain ⟨r, hr_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hjpos)
    have hr : r + 1 < k := by omega
    have hj : j = ⟨r + 1, hr⟩ := Fin.ext hr_eq
    rw [hj, BitVec.lt_def, BitVec.toNat_zero, toNat_diffSeq_succ hmono hr]
    exact Nat.sub_pos_of_lt (hmono (Nat.lt_succ_self r))

/-- Every successive difference of strictly positive strictly increasing keys is nonzero. -/
theorem diffSeq_ne_zero {b k : ℕ} {h : Fin k → BitVec b}
    (hpos : ∀ i : Fin k, 0#b < h i) (hmono : StrictMono (fun i ↦ (h i).toNat))
    (j : Fin k) : diffSeq h j ≠ 0#b :=
  (BitVec.ne_of_lt (diffSeq_pos hpos hmono j)).symm

/-- Under strict monotonicity, each successive difference is bounded above by the corresponding
key. -/
theorem diffSeq_le_key {b k : ℕ} {h : Fin k → BitVec b}
    (hmono : StrictMono (fun i ↦ (h i).toNat)) (j : Fin k) : diffSeq h j ≤ h j := by
  rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
  · have hj : j = ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt⟩ := Fin.ext hj0
    rw [hj, diffSeq_zero]
    exact BitVec.le_refl _
  · obtain ⟨r, hr_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hjpos)
    have hr : r + 1 < k := by omega
    have hj : j = ⟨r + 1, hr⟩ := Fin.ext hr_eq
    rw [hj, BitVec.le_def, toNat_diffSeq_succ hmono hr]
    exact Nat.sub_le _ _

/-- Prefix sum reconstructing keys up to index `j` from successive differences. -/
def prefixSum {b k : ℕ} (Δ : Fin k → BitVec b) (j : Fin k) : BitVec b :=
  ∑ r ∈ Finset.Iic j, Δ r

/-- Unapplied definitional equation for `prefixSum`. -/
theorem prefixSum_def {b k : ℕ} (Δ : Fin k → BitVec b) :
    prefixSum Δ = fun j ↦ ∑ r ∈ Finset.Iic j, Δ r := by
  rfl

/-- Applied evaluation rule for `prefixSum`. -/
@[simp]
theorem prefixSum_apply {b k : ℕ} (Δ : Fin k → BitVec b) (j : Fin k) :
    prefixSum Δ j = ∑ r ∈ Finset.Iic j, Δ r := by
  rfl

private theorem finset_Iic_zero_eq {k : ℕ} (hk : 0 < k) :
    Finset.Iic (⟨0, hk⟩ : Fin k) = {⟨0, hk⟩} := by
  ext x
  simp [Fin.le_def, Fin.ext_iff]

private theorem finset_Iic_succ_eq {k r : ℕ} (hr : r + 1 < k) :
    Finset.Iic (⟨r + 1, hr⟩ : Fin k) =
      insert ⟨r + 1, hr⟩ (Finset.Iic ⟨r, Nat.lt_of_succ_lt hr⟩) := by
  ext x
  simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff]
  omega

private theorem notMem_Iic_succ {k r : ℕ} (hr : r + 1 < k) :
    (⟨r + 1, hr⟩ : Fin k) ∉ Finset.Iic ⟨r, Nat.lt_of_succ_lt hr⟩ := by
  simp [Fin.le_def]

/-- Prefix sum at index `0` equals the initial term. -/
theorem prefixSum_zero {b k : ℕ} (Δ : Fin k → BitVec b) (hk : 0 < k) :
    prefixSum Δ ⟨0, hk⟩ = Δ ⟨0, hk⟩ := by
  simp [prefixSum_apply, finset_Iic_zero_eq hk]

/-- Prefix sum recurrence from index `r` to `r + 1`. -/
theorem prefixSum_succ {b k : ℕ} (Δ : Fin k → BitVec b) {r : ℕ} (hr : r + 1 < k) :
    prefixSum Δ ⟨r + 1, hr⟩ = prefixSum Δ ⟨r, Nat.lt_of_succ_lt hr⟩ + Δ ⟨r + 1, hr⟩ := by
  simp only [prefixSum_apply, finset_Iic_succ_eq hr]
  rw [Finset.sum_insert (notMem_Iic_succ hr), add_comm]

/-- Telescoping reconstruction of the original `BitVec b` keys from `diffSeq`. -/
theorem prefixSum_diffSeq {b k : ℕ} (h : Fin k → BitVec b) (j : Fin k) :
    prefixSum (diffSeq h) j = h j := by
  rcases j with ⟨n, hn⟩
  induction n with
  | zero => rw [prefixSum_zero, diffSeq_zero]
  | succ r ih =>
    have hr : r < k := Nat.lt_of_succ_lt hn
    rw [prefixSum_succ (diffSeq h) hn, ih hr, diffSeq_succ h hn, add_sub_cancel]

/-- Exact natural-number telescoping sum of `diffSeq`, showing no `BitVec` overflow occurs at
any prefix. -/
theorem sum_toNat_diffSeq {b k : ℕ} {h : Fin k → BitVec b}
    (hmono : StrictMono (fun i ↦ (h i).toNat)) (j : Fin k) :
    (∑ r ∈ Finset.Iic j, (diffSeq h r).toNat) = (h j).toNat := by
  rcases j with ⟨n, hn⟩
  induction n with
  | zero =>
    rw [finset_Iic_zero_eq hn, Finset.sum_singleton, toNat_diffSeq_zero]
  | succ r ih =>
    have hr : r < k := Nat.lt_of_succ_lt hn
    rw [finset_Iic_succ_eq hn, Finset.sum_insert (notMem_Iic_succ hn), add_comm, ih hr,
      toNat_diffSeq_succ hmono hn]
    exact Nat.add_sub_cancel' (Nat.le_of_lt (hmono (Nat.lt_succ_self r)))

/-- Every prefix sum of natural-number differences remains strictly below `2 ^ b`. -/
theorem sum_toNat_diffSeq_lt_two_pow {b k : ℕ} {h : Fin k → BitVec b}
    (hmono : StrictMono (fun i ↦ (h i).toNat)) (j : Fin k) :
    (∑ r ∈ Finset.Iic j, (diffSeq h r).toNat) < 2 ^ b := by
  rw [sum_toNat_diffSeq hmono j]
  exact (h j).isLt

/-! ## Section 3: Leading Zeros and Bitwise OR (Step B) -/

/-- Number of leading zero bits of a `b`-bit vector from bit `b - 1` downwards. Returns `b`
when `v = 0#b`, and `b - (Nat.log 2 v.toNat + 1)` otherwise. -/
def leadingZeroCount {b : ℕ} (v : BitVec b) : ℕ :=
  if v.toNat = 0 then b else b - (Nat.log 2 v.toNat + 1)

/-- Unapplied definitional equation for `leadingZeroCount`. -/
theorem leadingZeroCount_def (b : ℕ) :
    (leadingZeroCount (b := b)) =
      fun v ↦ if v.toNat = 0 then b else b - (Nat.log 2 v.toNat + 1) := by
  rfl

/-- Applied evaluation rule for `leadingZeroCount`. -/
@[simp]
theorem leadingZeroCount_apply {b : ℕ} (v : BitVec b) :
    leadingZeroCount v = if v.toNat = 0 then b else b - (Nat.log 2 v.toNat + 1) := by
  rfl

/-- Leading zero count of `0#b` is `b`. -/
theorem leadingZeroCount_zero {b : ℕ} : leadingZeroCount (0#b) = b := by
  simp

/-- Formula for `leadingZeroCount` on nonzero bitvectors. -/
theorem leadingZeroCount_eq_sub_log {b : ℕ} {v : BitVec b} (hv : v ≠ 0#b) :
    leadingZeroCount v = b - (Nat.log 2 v.toNat + 1) := by
  have hv0 : v.toNat ≠ 0 := by
    intro h0
    apply hv
    exact BitVec.eq_of_toNat_eq (by simpa using h0)
  simp [hv0]

/-- Leading zero count never exceeds the bitwidth `b`. -/
theorem leadingZeroCount_le {b : ℕ} (v : BitVec b) : leadingZeroCount v ≤ b := by
  by_cases hv : v.toNat = 0 <;> simp [hv]

private theorem log_succ_le_of_ne_zero {b : ℕ} {v : BitVec b} (hv : v.toNat ≠ 0) :
    Nat.log 2 v.toNat + 1 ≤ b :=
  Nat.log_lt_of_lt_pow hv v.isLt

/-- Leading zero count is strictly less than `b` if and only if `v ≠ 0#b`. -/
theorem leadingZeroCount_lt_iff_ne_zero {b : ℕ} {v : BitVec b} :
    leadingZeroCount v < b ↔ v ≠ 0#b := by
  by_cases hv : v.toNat = 0
  · have hveq : v = 0#b := BitVec.eq_of_toNat_eq (by simpa using hv)
    simp [hveq]
  · have hvne : v ≠ 0#b := fun h ↦ hv (by simp [h])
    have hlog := log_succ_le_of_ne_zero hv
    rw [leadingZeroCount_eq_sub_log hvne]
    constructor
    · intro _; exact hvne
    · intro _; omega

/-- Leading zero count equals `b` if and only if `v = 0#b`. -/
theorem leadingZeroCount_eq_iff_eq_zero {b : ℕ} {v : BitVec b} :
    leadingZeroCount v = b ↔ v = 0#b := by
  constructor
  · intro h
    by_contra hne
    have hlt := leadingZeroCount_lt_iff_ne_zero.mpr hne
    omega
  · intro h
    rw [h, leadingZeroCount_zero]

/-- Upper bound `v.toNat < 2 ^ (b - leadingZeroCount v)`. -/
theorem toNat_lt_two_pow_sub_leadingZeroCount {b : ℕ} (v : BitVec b) :
    v.toNat < 2 ^ (b - leadingZeroCount v) := by
  by_cases hv : v.toNat = 0
  · simp [hv]
  · have hlog := log_succ_le_of_ne_zero hv
    have hsub : b - (b - (Nat.log 2 v.toNat + 1)) = Nat.log 2 v.toNat + 1 := by omega
    simp only [leadingZeroCount_apply, hv, ↓reduceIte, hsub]
    exact Nat.lt_pow_succ_log_self (by norm_num) v.toNat

/-- Tight lower bound `2 ^ (b - 1 - leadingZeroCount v) ≤ v.toNat` for nonzero `v`. -/
theorem two_pow_sub_leadingZeroCount_le_toNat {b : ℕ} {v : BitVec b} (hv : v ≠ 0#b) :
    2 ^ (b - 1 - leadingZeroCount v) ≤ v.toNat := by
  have hv0 : v.toNat ≠ 0 := fun h ↦ hv (BitVec.eq_of_toNat_eq (by simpa using h))
  have hlog := log_succ_le_of_ne_zero hv0
  have hsub : b - 1 - (b - (Nat.log 2 v.toNat + 1)) = Nat.log 2 v.toNat := by omega
  rw [leadingZeroCount_eq_sub_log hv, hsub]
  exact Nat.pow_log_le_self 2 hv0

/-- All `leadingZeroCount v` most significant bits of `v` are `false`. -/
theorem getLsbD_false_of_leadingZeroCount {b idx : ℕ} {v : BitVec b}
    (hlo : b - leadingZeroCount v ≤ idx) (_hhi : idx < b) :
    v.getLsbD idx = false := by
  rw [BitVec.getLsbD, Nat.testBit_lt_two_pow]
  exact lt_of_lt_of_le (toNat_lt_two_pow_sub_leadingZeroCount v)
    (Nat.pow_le_pow_right (by norm_num) hlo)

/-- For nonzero `v`, the bit immediately below the leading zeros is `true`. -/
theorem getLsbD_true_of_leadingZeroCount {b : ℕ} {v : BitVec b} (hv : v ≠ 0#b) :
    v.getLsbD (b - 1 - leadingZeroCount v) = true := by
  have hlt : b - 1 - leadingZeroCount v < b := by
    have := leadingZeroCount_lt_iff_ne_zero.mpr hv
    omega
  rw [BitVec.getLsbD_eq_getElem hlt]
  apply BitVec.getElem_eq_true_of_lt_of_le hlt
  · have hsucc : (b - 1 - leadingZeroCount v) + 1 = b - leadingZeroCount v := by
      have := leadingZeroCount_lt_iff_ne_zero.mpr hv
      omega
    rw [hsucc]
    exact toNat_lt_two_pow_sub_leadingZeroCount v
  · exact two_pow_sub_leadingZeroCount_le_toNat hv

/-- Exact threshold characterization of `leadingZeroCount` via `v.toNat < 2 ^ (b - m)`. -/
theorem le_leadingZeroCount_iff_toNat_lt {b m : ℕ} {v : BitVec b} :
    m ≤ leadingZeroCount v ↔ m ≤ b ∧ v.toNat < 2 ^ (b - m) := by
  constructor
  · intro hm
    refine ⟨le_trans hm (leadingZeroCount_le v), ?_⟩
    exact lt_of_lt_of_le (toNat_lt_two_pow_sub_leadingZeroCount v)
      (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le_sub_left hm b))
  · rintro ⟨hmb, hlt⟩
    by_cases hv : v.toNat = 0
    · simp [hv, hmb]
    · have hlog := log_succ_le_of_ne_zero hv
      have hloglt : Nat.log 2 v.toNat < b - m :=
        Nat.log_lt_of_lt_pow hv hlt
      have hvne : v ≠ 0#b := fun h ↦ hv (by simp [h])
      rw [leadingZeroCount_eq_sub_log hvne]
      omega

/-- Exact MSB-bit characterization of `m ≤ leadingZeroCount v`. -/
theorem le_leadingZeroCount_iff_getLsbD_false {b m : ℕ} {v : BitVec b} :
    m ≤ leadingZeroCount v ↔
      m ≤ b ∧ ∀ idx : ℕ, b - m ≤ idx → idx < b → v.getLsbD idx = false := by
  rw [le_leadingZeroCount_iff_toNat_lt]
  refine and_congr_right fun hmb ↦ ?_
  by_cases hm : m = 0
  · subst hm
    simp only [Nat.sub_zero, v.isLt, true_iff]
    intro idx h1 h2
    omega
  · have hbm : b - m < b := Nat.sub_lt (lt_of_lt_of_le (Nat.pos_of_ne_zero hm) hmb)
      (Nat.pos_of_ne_zero hm)
    rw [BitVec.toNat_lt_iff_getLsbD_eq_false (b - m) hbm]
    constructor
    · intro h idx hlo _hhi
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hlo
      exact h k
    · intro h k
      by_cases hk : b - m + k < b
      · exact h (b - m + k) (Nat.le_add_right _ _) hk
      · simp only [Nat.not_lt] at hk
        exact BitVec.getLsbD_of_ge v (b - m + k) hk

/-- Exact equality characterization of `leadingZeroCount v = m` via natural-number bounds. -/
theorem leadingZeroCount_eq_iff_toNat {b m : ℕ} {v : BitVec b} :
    leadingZeroCount v = m ↔
      m ≤ b ∧ v.toNat < 2 ^ (b - m) ∧ (m < b → 2 ^ (b - 1 - m) ≤ v.toNat) := by
  constructor
  · rintro rfl
    refine ⟨leadingZeroCount_le v, toNat_lt_two_pow_sub_leadingZeroCount v, fun hlt ↦ ?_⟩
    exact two_pow_sub_leadingZeroCount_le_toNat (leadingZeroCount_lt_iff_ne_zero.mp hlt)
  · rintro ⟨hmb, hlt, hge⟩
    have hmle : m ≤ leadingZeroCount v :=
      le_leadingZeroCount_iff_toNat_lt.mpr ⟨hmb, hlt⟩
    rcases Nat.eq_or_lt_of_le hmb with rfl | hltb
    · exact le_antisymm (leadingZeroCount_le v) hmle
    · have hvge := hge hltb
      have hvpos : 0 < v.toNat := lt_of_lt_of_le (Nat.two_pow_pos _) hvge
      have hvne : v ≠ 0#b := fun h ↦ by simp [h] at hvpos
      have hlog_ge : b - 1 - m ≤ Nat.log 2 v.toNat := by
        by_contra hcon
        simp only [Nat.not_le] at hcon
        have : v.toNat < 2 ^ (b - 1 - m) := by
          have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) v.toNat
          exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) hcon)
        omega
      have hlog := log_succ_le_of_ne_zero (Nat.ne_of_gt hvpos)
      rw [leadingZeroCount_eq_sub_log hvne] at hmle ⊢
      omega

/-- Exact equality characterization of `leadingZeroCount v = m` via the MSB bit predicate. -/
theorem leadingZeroCount_eq_iff_getLsbD {b m : ℕ} {v : BitVec b} :
    leadingZeroCount v = m ↔
      m ≤ b ∧
        (∀ idx : ℕ, b - m ≤ idx → idx < b → v.getLsbD idx = false) ∧
        (m < b → v.getLsbD (b - 1 - m) = true) := by
  constructor
  · rintro rfl
    refine ⟨leadingZeroCount_le v, fun idx hlo hhi ↦
      getLsbD_false_of_leadingZeroCount hlo hhi, fun hlt ↦ ?_⟩
    exact getLsbD_true_of_leadingZeroCount (leadingZeroCount_lt_iff_ne_zero.mp hlt)
  · rintro ⟨hmb, hfalse, htrue⟩
    have hmle : m ≤ leadingZeroCount v :=
      le_leadingZeroCount_iff_getLsbD_false.mpr ⟨hmb, hfalse⟩
    rcases Nat.eq_or_lt_of_le hmb with rfl | hltb
    · exact le_antisymm (leadingZeroCount_le v) hmle
    · have hbit := htrue hltb
      have hidx : b - 1 - m < b := by omega
      rw [BitVec.getLsbD_eq_getElem hidx] at hbit
      have hge := Nat.ge_two_pow_of_testBit (x := v.toNat) (i := b - 1 - m) hbit
      have hlt : v.toNat < 2 ^ (b - m) :=
        (le_leadingZeroCount_iff_toNat_lt.mp hmle).2
      exact (leadingZeroCount_eq_iff_toNat).mpr ⟨hmb, hlt, fun _ ↦ hge⟩

/-- Agreement between `leadingZeroCount` and Lean core's `BitVec.clz`. -/
theorem toNat_clz_eq_leadingZeroCount {b : ℕ} (v : BitVec b) :
    (BitVec.clz v).toNat = leadingZeroCount v := by
  by_cases hv : v = 0#b
  · subst hv
    have hclz : BitVec.clz (0#b) = BitVec.ofNat b b := BitVec.clz_eq_iff_eq_zero.mpr rfl
    rw [hclz, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_pow_self (by norm_num)),
      leadingZeroCount_zero]
  · have hlt : BitVec.clz v < BitVec.ofNat b b :=
      BitVec.clz_lt_iff_ne_zero.mpr hv
    rw [BitVec.lt_def, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_pow_self (by norm_num))] at hlt
    have hb : 0 < b := lt_of_le_of_lt (Nat.zero_le _) hlt
    symm
    exact leadingZeroCount_eq_iff_toNat.mpr
      ⟨Nat.le_of_lt hlt, BitVec.toNat_lt_two_pow_sub_clz,
        fun _ ↦ BitVec.two_pow_sub_clz_le_toNat_of_ne_zero hb hv⟩

/-- The leading zero count of a bitwise OR is the minimum of the individual leading zero
counts. -/
theorem leadingZeroCount_or {b : ℕ} (u v : BitVec b) :
    leadingZeroCount (u ||| v) = min (leadingZeroCount u) (leadingZeroCount v) := by
  apply le_antisymm
  · rw [le_min_iff]
    constructor
    · refine le_leadingZeroCount_iff_getLsbD_false.mpr
        ⟨leadingZeroCount_le _, fun idx hlo hhi ↦ ?_⟩
      have hor := getLsbD_false_of_leadingZeroCount (v := u ||| v) hlo hhi
      rw [BitVec.getLsbD_or, Bool.or_eq_false_iff] at hor
      exact hor.1
    · refine le_leadingZeroCount_iff_getLsbD_false.mpr
        ⟨leadingZeroCount_le _, fun idx hlo hhi ↦ ?_⟩
      have hor := getLsbD_false_of_leadingZeroCount (v := u ||| v) hlo hhi
      rw [BitVec.getLsbD_or, Bool.or_eq_false_iff] at hor
      exact hor.2
  · refine le_leadingZeroCount_iff_getLsbD_false.mpr
      ⟨le_trans (min_le_left _ _) (leadingZeroCount_le u), fun idx hlo hhi ↦ ?_⟩
    rw [BitVec.getLsbD_or, Bool.or_eq_false_iff]
    constructor
    · exact getLsbD_false_of_leadingZeroCount
        (le_trans (Nat.sub_le_sub_left (min_le_left _ _) b) hlo) hhi
    · exact getLsbD_false_of_leadingZeroCount
        (le_trans (Nat.sub_le_sub_left (min_le_right _ _) b) hlo) hhi

/-- Bitwise OR fold over a `Fin k`-indexed family of `b`-bit vectors. -/
def bitVecOr {b k : ℕ} (v : Fin k → BitVec b) : BitVec b :=
  Fin.foldl k (fun acc j ↦ acc ||| v j) 0#b

/-- Unapplied definitional equation for `bitVecOr`. -/
theorem bitVecOr_def {b k : ℕ} (v : Fin k → BitVec b) :
    bitVecOr v = Fin.foldl k (fun acc j ↦ acc ||| v j) 0#b := by
  rfl

/-- Applied evaluation rule for `bitVecOr`. -/
@[simp]
theorem bitVecOr_apply {b k : ℕ} (v : Fin k → BitVec b) :
    bitVecOr v = Fin.foldl k (fun acc j ↦ acc ||| v j) 0#b := by
  rfl

private theorem leadingZeroCount_bitVecOr_succ {b n : ℕ} (v : Fin (n + 1) → BitVec b) :
    leadingZeroCount (bitVecOr v) =
      Finset.univ.inf' Finset.univ_nonempty (fun j ↦ leadingZeroCount (v j)) := by
  induction n with
  | zero =>
    have h0 : bitVecOr v = v 0 := by
      apply BitVec.eq_of_toNat_eq
      simp [bitVecOr_apply, Fin.foldl_succ_last, Fin.foldl_zero]
    rw [h0]
    apply le_antisymm
    · refine Finset.le_inf' _ _ fun j _ ↦ ?_
      rw [Fin.eq_zero j]
    · exact Finset.inf'_le (fun j ↦ leadingZeroCount (v j)) (Finset.mem_univ 0)
  | succ n ih =>
    have hfold : bitVecOr v = bitVecOr (fun j : Fin (n + 1) ↦ v j.castSucc) |||
        v (Fin.last (n + 1)) := by
      simp [bitVecOr_apply, Fin.foldl_succ_last]
    rw [hfold, leadingZeroCount_or, ih (fun j ↦ v j.castSucc)]
    apply le_antisymm
    · rw [Finset.le_inf'_iff]
      intro j _
      refine Fin.lastCases ?_ ?_ j
      · exact min_le_right _ _
      · intro i
        exact le_trans (min_le_left _ _) (Finset.inf'_le _ (Finset.mem_univ i))
    · rw [le_min_iff]
      constructor
      · rw [Finset.le_inf'_iff]
        intro i _
        exact Finset.inf'_le _ (Finset.mem_univ i.castSucc)
      · exact Finset.inf'_le _ (Finset.mem_univ (Fin.last (n + 1)))

/-- For `k ≥ 1`, the leading zero count of `bitVecOr v` equals the minimum leading zero count
over all entries `v j`. -/
theorem leadingZeroCount_bitVecOr {b k : ℕ} (hk : 0 < k) (v : Fin k → BitVec b) :
    leadingZeroCount (bitVecOr v) =
      Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun j ↦ leadingZeroCount (v j)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  exact leadingZeroCount_bitVecOr_succ v

/-- Variant of `leadingZeroCount_bitVecOr` using `Finset.univ_nonempty` when `[NeZero k]`. -/
theorem leadingZeroCount_bitVecOr_neZero {b k : ℕ} [NeZero k] (v : Fin k → BitVec b) :
    leadingZeroCount (bitVecOr v) =
      Finset.univ.inf' Finset.univ_nonempty (fun j ↦ leadingZeroCount (v j)) :=
  leadingZeroCount_bitVecOr (NeZero.pos k) v

/-- Pointwise lower bound: `leadingZeroCount (bitVecOr v) ≤ leadingZeroCount (v j)`. -/
theorem leadingZeroCount_bitVecOr_le {b k : ℕ} (v : Fin k → BitVec b) (j : Fin k) :
    leadingZeroCount (bitVecOr v) ≤ leadingZeroCount (v j) := by
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  rw [leadingZeroCount_bitVecOr hk v]
  exact Finset.inf'_le _ (Finset.mem_univ j)

/-- Bitwise OR of all successive differences `Δ_j = diffSeq h j`. -/
def diffOr {b k : ℕ} (h : Fin k → BitVec b) : BitVec b :=
  bitVecOr (diffSeq h)

/-- Unapplied definitional equation for `diffOr`. -/
theorem diffOr_def {b k : ℕ} (h : Fin k → BitVec b) :
    diffOr h = bitVecOr (diffSeq h) := by
  rfl

/-- Applied evaluation rule for `diffOr`. -/
@[simp]
theorem diffOr_apply {b k : ℕ} (h : Fin k → BitVec b) :
    diffOr h = bitVecOr (diffSeq h) := by
  rfl

/-- For `k ≥ 1`, the leading zero count of `diffOr h` equals the minimum of the leading zero
counts of all successive differences `diffSeq h j`. -/
theorem leadingZeroCount_diffOr {b k : ℕ} (hk : 0 < k) (h : Fin k → BitVec b) :
    leadingZeroCount (diffOr h) =
      Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun j ↦ leadingZeroCount (diffSeq h j)) :=
  leadingZeroCount_bitVecOr hk (diffSeq h)

/-- Variant of `leadingZeroCount_diffOr` with `[NeZero k]` and `Finset.univ_nonempty`. -/
theorem leadingZeroCount_diffOr_neZero {b k : ℕ} [NeZero k] (h : Fin k → BitVec b) :
    leadingZeroCount (diffOr h) =
      Finset.univ.inf' Finset.univ_nonempty (fun j ↦ leadingZeroCount (diffSeq h j)) :=
  leadingZeroCount_bitVecOr_neZero (diffSeq h)

/-- Pointwise bound `leadingZeroCount (diffOr h) ≤ leadingZeroCount (diffSeq h j)`. -/
theorem leadingZeroCount_diffOr_le {b k : ℕ} (h : Fin k → BitVec b) (j : Fin k) :
    leadingZeroCount (diffOr h) ≤ leadingZeroCount (diffSeq h j) :=
  leadingZeroCount_bitVecOr_le (diffSeq h) j

/-- For `k ≥ 1` and strictly positive sorted keys, `diffOr h` is nonzero so its leading zero
count satisfies `m < b` (since `Δ_0 = h[0] > 0`). -/
theorem leadingZeroCount_diffOr_lt {b k : ℕ} (hk : 0 < k) {h : Fin k → BitVec b}
    (hpos : ∀ j : Fin k, 0#b < h j) (hmono : StrictMono (fun j ↦ (h j).toNat)) :
    leadingZeroCount (diffOr h) < b := by
  have hle : leadingZeroCount (diffOr h) ≤ leadingZeroCount (diffSeq h ⟨0, hk⟩) :=
    leadingZeroCount_diffOr_le h ⟨0, hk⟩
  have hlt : leadingZeroCount (diffSeq h ⟨0, hk⟩) < b :=
    leadingZeroCount_lt_iff_ne_zero.mpr (diffSeq_ne_zero hpos hmono ⟨0, hk⟩)
  exact lt_of_le_of_lt hle hlt

/-- Apache DataSketches specialization (`b = 64`, all keys `< 2^63`, `k ≥ 1`): the minimum
leading zero count `m` satisfies `1 ≤ m ≤ 63`, so `m < 2 ^ 6` fits in `6` bits. -/
theorem datasketches_leadingZeroCount_bounds {k : ℕ} (hk : 0 < k)
    {h : Fin k → BitVec 64} (hpos : ∀ j : Fin k, 0#64 < h j)
    (hmono : StrictMono (fun j ↦ (h j).toNat)) (hlt63 : ∀ j : Fin k, (h j).toNat < 2 ^ 63) :
    1 ≤ leadingZeroCount (diffOr h) ∧
      leadingZeroCount (diffOr h) ≤ 63 ∧
      leadingZeroCount (diffOr h) < 2 ^ 6 := by
  have h1 : 1 ≤ leadingZeroCount (diffOr h) := by
    rw [leadingZeroCount_diffOr hk h]
    refine Finset.le_inf' _ _ fun j _ ↦ ?_
    refine le_leadingZeroCount_iff_toNat_lt.mpr ⟨by omega, ?_⟩
    have hle : (diffSeq h j).toNat ≤ (h j).toNat :=
      BitVec.le_def.mp (diffSeq_le_key hmono j)
    exact lt_of_le_of_lt hle (hlt63 j)
  have hlt : leadingZeroCount (diffOr h) < 64 :=
    leadingZeroCount_diffOr_lt hk hpos hmono
  refine ⟨h1, by omega, by omega⟩

/-! ## Section 4: Trimming, Compression, Decompression, and Payload Formulas (Step C) -/

/-- Compressed representation of a `k`-key `b`-bit KMV sketch: the common leading-zero count
`leadingZeros` and the `k` trimmed successive differences in `BitVec (b - leadingZeros)`. -/
structure CompressedKmv (b k : ℕ) where
  /-- Common number of leading zero bits `m` across all successive differences. -/
  leadingZeros : ℕ
  /-- Trimmed lower `b - m` bits of each successive difference. -/
  diffs : Fin k → BitVec (b - leadingZeros)

/-- Compresses a `k`-key `b`-bit hash-key array by computing successive differences `Δ_j`,
counting the leading zero bits `m` of their bitwise OR, and truncating each `Δ_j` to its
lower `b - m` bits. -/
@[expose]
def compressKmv {b k : ℕ} (h : Fin k → BitVec b) : CompressedKmv b k where
  leadingZeros := leadingZeroCount (diffOr h)
  diffs j := (diffSeq h j).truncate (b - leadingZeroCount (diffOr h))

/-- Decompresses a `CompressedKmv b k` back into `k` `b`-bit hash keys by zero-extending each
trimmed difference to `b` bits and taking prefix sums. -/
def decompressKmv {b k : ℕ} (c : CompressedKmv b k) : Fin k → BitVec b :=
  prefixSum fun j ↦ BitVec.setWidth b (c.diffs j)

/-- Definitional equation for the `leadingZeros` field of `compressKmv`. -/
@[simp]
theorem compressKmv_leadingZeros {b k : ℕ} (h : Fin k → BitVec b) :
    (compressKmv h).leadingZeros = leadingZeroCount (diffOr h) := rfl

/-- Definitional equation for the `diffs` field of `compressKmv`. -/
theorem compressKmv_diffs {b k : ℕ} (h : Fin k → BitVec b) (j : Fin k) :
    (compressKmv h).diffs j = (diffSeq h j).truncate (b - leadingZeroCount (diffOr h)) := rfl

/-- Unapplied definitional equation for `decompressKmv`. -/
theorem decompressKmv_def {b k : ℕ} (c : CompressedKmv b k) :
    decompressKmv c = prefixSum fun j ↦ BitVec.setWidth b (c.diffs j) := by
  rfl

/-- Applied evaluation rule for `decompressKmv`. -/
@[simp]
theorem decompressKmv_apply {b k : ℕ} (c : CompressedKmv b k) (j : Fin k) :
    decompressKmv c j = prefixSum (fun r ↦ BitVec.setWidth b (c.diffs r)) j := by
  rfl

/-- Every successive difference fits strictly inside `b - m` bits, where
`m = leadingZeroCount (diffOr h)`. -/
theorem toNat_diffSeq_lt_two_pow_sub {b k : ℕ} (h : Fin k → BitVec b) (j : Fin k) :
    (diffSeq h j).toNat < 2 ^ (b - leadingZeroCount (diffOr h)) := by
  have hm : leadingZeroCount (diffOr h) ≤ leadingZeroCount (diffSeq h j) :=
    leadingZeroCount_diffOr_le h j
  exact (le_leadingZeroCount_iff_toNat_lt.mp hm).2

/-- Zero-extending a trimmed difference `(diffSeq h j).truncate (b - m)` back to width `b`
recovers `diffSeq h j` exactly. -/
theorem setWidth_truncate_diffSeq {b k : ℕ} (h : Fin k → BitVec b) (j : Fin k) :
    BitVec.setWidth b ((diffSeq h j).truncate (b - leadingZeroCount (diffOr h))) =
      diffSeq h j := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (toNat_diffSeq_lt_two_pow_sub h j)]
  exact Nat.mod_eq_of_lt (diffSeq h j).isLt

/-- Lossless round-trip theorem: decompressing a compressed KMV sketch recovers the original
hash-key array identically. -/
theorem decompressKmv_compressKmv {b k : ℕ} (h : Fin k → BitVec b) :
    decompressKmv (compressKmv h) = h := by
  funext j
  rw [decompressKmv_apply]
  have hrec : (fun r : Fin k ↦ BitVec.setWidth b ((compressKmv h).diffs r)) = diffSeq h := by
    funext r
    rw [compressKmv_diffs]
    exact setWidth_truncate_diffSeq h r
  rw [hrec]
  exact prefixSum_diffSeq h j

/-- Number of payload bits used to store the `k` trimmed differences in `c`. -/
def compressedPayloadBits {b k : ℕ} (c : CompressedKmv b k) : ℕ :=
  k * (b - c.leadingZeros)

/-- Unapplied definitional equation for `compressedPayloadBits`. -/
theorem compressedPayloadBits_def (b k : ℕ) :
    (compressedPayloadBits (b := b) (k := k)) = fun c ↦ k * (b - c.leadingZeros) := by
  rfl

/-- Applied evaluation rule for `compressedPayloadBits`. -/
@[simp]
theorem compressedPayloadBits_apply {b k : ℕ} (c : CompressedKmv b k) :
    compressedPayloadBits c = k * (b - c.leadingZeros) := by
  rfl

/-- Payload bit count of `compressKmv h` equals `k * (b - leadingZeroCount (diffOr h))`. -/
theorem compressedPayloadBits_compressKmv {b k : ℕ} (h : Fin k → BitVec b) :
    compressedPayloadBits (compressKmv h) = k * (b - leadingZeroCount (diffOr h)) := by
  simp

/-- When `k ≥ 1` and at least one leading zero is shared (`1 ≤ m` and `1 ≤ b`), compression
strictly reduces payload bit count below `k * b`. -/
theorem compressedPayloadBits_lt_uncompressed {b k : ℕ} (hk : 0 < k) (hb : 0 < b)
    {h : Fin k → BitVec b} (hm : 1 ≤ leadingZeroCount (diffOr h)) :
    compressedPayloadBits (compressKmv h) < k * b := by
  rw [compressedPayloadBits_compressKmv]
  exact Nat.mul_lt_mul_of_pos_left (by omega) hk

/-- In the DataSketches `63`-bit setting (`b = 64`, `k ≥ 1`, `h[j] < 2^63`), compression strictly
reduces the payload bit count below `64 * k` bits (`8 * k` bytes). -/
theorem datasketches_compressedPayloadBits_lt {k : ℕ} (hk : 0 < k)
    {h : Fin k → BitVec 64} (hpos : ∀ j : Fin k, 0#64 < h j)
    (hmono : StrictMono (fun j ↦ (h j).toNat)) (hlt63 : ∀ j : Fin k, (h j).toNat < 2 ^ 63) :
    compressedPayloadBits (compressKmv h) < k * 64 := by
  have hm := (datasketches_leadingZeroCount_bounds hk hpos hmono hlt63).1
  exact compressedPayloadBits_lt_uncompressed hk (by omega) hm

/-- Uncompressed sketch byte count (`(k * b) / 8 + headerBytes`). -/
def uncompressedSketchBytes (b k headerBytes : ℕ) : ℕ :=
  (k * b) / 8 + headerBytes

/-- Unapplied definitional equation for `uncompressedSketchBytes`. -/
theorem uncompressedSketchBytes_def :
    uncompressedSketchBytes = fun b k headerBytes ↦ (k * b) / 8 + headerBytes := by
  rfl

/-- Applied evaluation rule for `uncompressedSketchBytes`. -/
@[simp]
theorem uncompressedSketchBytes_apply (b k headerBytes : ℕ) :
    uncompressedSketchBytes b k headerBytes = (k * b) / 8 + headerBytes := by
  rfl

/-- Apache DataSketches uncompressed size witness at `b = 64`, `k = 2^12 = 4096`, and a
`24`-byte header: `8 * 4096 + 24 = 32792` bytes. -/
theorem datasketches_uncompressed_bytes :
    uncompressedSketchBytes 64 (2 ^ 12) 24 = 32792 := by
  norm_num [uncompressedSketchBytes_apply]

/-- Encodes `n` bitvectors of width `w` into a natural number in base `2 ^ w`. -/
def encodeBits (w : ℕ) : (n : ℕ) → (Fin n → BitVec w) → ℕ
  | 0, _ => 0
  | n + 1, f => (f 0).toNat + 2 ^ w * encodeBits w n (fun i ↦ f i.succ)

/-- Decodes the `j`-th `w`-bit block from a natural number packed in base `2 ^ w`. -/
def decodeBits (w n : ℕ) (m : ℕ) (j : Fin n) : BitVec w :=
  BitVec.ofNat w (m / 2 ^ (w * j.1))

/-- Unapplied definitional equation for `decodeBits`. -/
theorem decodeBits_def (w n m : ℕ) :
    decodeBits w n m = fun j ↦ BitVec.ofNat w (m / 2 ^ (w * j.1)) := by
  rfl

/-- Applied evaluation rule for `decodeBits`. -/
@[simp]
theorem decodeBits_apply (w n m : ℕ) (j : Fin n) :
    decodeBits w n m j = BitVec.ofNat w (m / 2 ^ (w * j.1)) := by
  rfl

private theorem encodeBits_lt (w n : ℕ) (f : Fin n → BitVec w) :
    encodeBits w n f < 2 ^ (w * n) := by
  induction n with
  | zero => simp [encodeBits]
  | succ n ih =>
    simp only [encodeBits, Nat.mul_succ, pow_add]
    have ha : (f 0).toNat + 1 ≤ 2 ^ w := (f 0).isLt
    have hb : encodeBits w n (fun i ↦ f i.succ) + 1 ≤ 2 ^ (w * n) := ih (fun i ↦ f i.succ)
    nlinarith [Nat.two_pow_pos w, Nat.two_pow_pos (w * n)]

private theorem decodeBits_encodeBits (w n : ℕ) (f : Fin n → BitVec w) (j : Fin n) :
    decodeBits w n (encodeBits w n f) j = f j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.cases ?_ ?_ j
    · apply BitVec.eq_of_toNat_eq
      simp only [decodeBits_apply, Fin.val_zero, mul_zero, pow_zero, Nat.div_one, encodeBits,
        BitVec.toNat_ofNat]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (f 0).isLt]
    · intro i
      have hdiv :
          encodeBits w (n + 1) f / 2 ^ (w * i.succ.1) =
            encodeBits w n (fun r ↦ f r.succ) / 2 ^ (w * i.1) := by
        simp only [encodeBits, Fin.val_succ, Nat.mul_succ, pow_add]
        rw [mul_comm (2 ^ (w * i.1)) (2 ^ w), ← Nat.div_div_eq_div_mul]
        rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos w),
          Nat.div_eq_of_lt (f 0).isLt, Nat.zero_add]
      rw [decodeBits_apply, hdiv]
      exact ih (fun r ↦ f r.succ) i

private theorem mod_add_mul_div_mod (m a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    m % a + a * ((m / a) % b) = m % (a * b) := by
  have h1 : m = (a * b) * ((m / a) / b) + (m % a + a * ((m / a) % b)) := by
    have hma : a * (m / a) + m % a = m := Nat.div_add_mod m a
    have hmb : b * ((m / a) / b) + (m / a) % b = m / a := Nat.div_add_mod (m / a) b
    calc
      m = a * (m / a) + m % a := hma.symm
      _ = a * (b * ((m / a) / b) + (m / a) % b) + m % a := by rw [hmb]
      _ = (a * b) * ((m / a) / b) + (m % a + a * ((m / a) % b)) := by ring
  have hlt : m % a + a * ((m / a) % b) < a * b := by
    have hma : m % a < a := Nat.mod_lt m ha
    have hmb : (m / a) % b + 1 ≤ b := Nat.mod_lt (m / a) hb
    nlinarith
  conv_rhs => rw [h1]
  rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt]

private theorem encodeBits_decodeBits (w n m : ℕ) :
    encodeBits w n (decodeBits w n m) = m % 2 ^ (w * n) := by
  induction n generalizing m with
  | zero => simp [encodeBits, Nat.mod_one]
  | succ n ih =>
    simp only [encodeBits, decodeBits_apply, Fin.val_zero, mul_zero, pow_zero, Nat.div_one,
      BitVec.toNat_ofNat]
    have hsub : (fun i : Fin n ↦ BitVec.ofNat w (m / 2 ^ (w * i.succ.1))) =
        decodeBits w n (m / 2 ^ w) := by
      funext i
      simp only [decodeBits_apply, Fin.val_succ, Nat.mul_succ, pow_add]
      rw [mul_comm (2 ^ (w * i.1)) (2 ^ w), ← Nat.div_div_eq_div_mul]
    rw [hsub, ih (m / 2 ^ w)]
    rw [Nat.mul_succ, pow_add, mul_comm (2 ^ (w * n))]
    exact mod_add_mul_div_mod m (2 ^ w) (2 ^ (w * n)) (Nat.two_pow_pos w)
      (Nat.two_pow_pos (w * n))

/-- `pack8` packs a block of `8` trimmed `x`-bit differences into exactly `x` bytes
(`Fin x → BitVec 8`). -/
def pack8 {x : ℕ} (block : Fin 8 → BitVec x) : Fin x → BitVec 8 :=
  decodeBits 8 x (encodeBits x 8 block)

/-- Unapplied definitional equation for `pack8`. -/
theorem pack8_def (x : ℕ) :
    (pack8 (x := x)) = fun block ↦ decodeBits 8 x (encodeBits x 8 block) := by
  rfl

/-- Applied evaluation rule for `pack8`. -/
@[simp]
theorem pack8_apply {x : ℕ} (block : Fin 8 → BitVec x) (t : Fin x) :
    pack8 block t = decodeBits 8 x (encodeBits x 8 block) t := by
  rfl

/-- `unpack8` unpacks `x` bytes (`Fin x → BitVec 8`) back into `8` `x`-bit differences. -/
def unpack8 {x : ℕ} (bytes : Fin x → BitVec 8) : Fin 8 → BitVec x :=
  decodeBits x 8 (encodeBits 8 x bytes)

/-- Unapplied definitional equation for `unpack8`. -/
theorem unpack8_def (x : ℕ) :
    (unpack8 (x := x)) = fun bytes ↦ decodeBits x 8 (encodeBits 8 x bytes) := by
  rfl

/-- Applied evaluation rule for `unpack8`. -/
@[simp]
theorem unpack8_apply {x : ℕ} (bytes : Fin x → BitVec 8) (j : Fin 8) :
    unpack8 bytes j = decodeBits x 8 (encodeBits 8 x bytes) j := by
  rfl

/-- `unpack8` is a left inverse of `pack8`: unpacking the `x` packed bytes recovers the `8`
`x`-bit values exactly. -/
theorem unpack8_pack8 {x : ℕ} (block : Fin 8 → BitVec x) :
    unpack8 (pack8 block) = block := by
  funext j
  rw [unpack8_apply]
  have hp : pack8 block = decodeBits 8 x (encodeBits x 8 block) := by
    funext t
    exact pack8_apply block t
  rw [hp, encodeBits_decodeBits, Nat.mod_eq_of_lt]
  · exact decodeBits_encodeBits x 8 block j
  · rw [mul_comm 8 x]
    exact encodeBits_lt x 8 block

/-- `pack8` is a left inverse of `unpack8`, establishing a bijection between `8` `x`-bit keys
and `x` bytes (`8 * x` bits = `x` bytes). -/
theorem pack8_unpack8 {x : ℕ} (bytes : Fin x → BitVec 8) :
    pack8 (unpack8 bytes) = bytes := by
  funext t
  rw [pack8_apply]
  have hu : unpack8 bytes = decodeBits x 8 (encodeBits 8 x bytes) := by
    funext j
    exact unpack8_apply bytes j
  rw [hu, encodeBits_decodeBits, Nat.mod_eq_of_lt]
  · exact decodeBits_encodeBits 8 x bytes t
  · rw [mul_comm x 8]
    exact encodeBits_lt 8 x bytes

/-- Exact bit-budget identity for 8-key block packing: `8` keys of `x` bits occupy `x`
`8`-bit bytes. -/
theorem pack8_bit_count (x : ℕ) : 8 * x = x * 8 ∧ (8 * x) / 8 = x :=
  ⟨Nat.mul_comm 8 x, Nat.mul_div_right x (by decide)⟩

/-! ## Section 5: Non-Vacuity Witness -/

/-- Concrete 5-key `BitVec 64` sketch (`4, 33, 112, 128, 145`) modeled on
`example_table_small.tex`. -/
def exampleSketchKeys : Fin 5 → BitVec 64 :=
  ![4#64, 33#64, 112#64, 128#64, 145#64]

/-- Unapplied definitional equation for `exampleSketchKeys`. -/
theorem exampleSketchKeys_def :
    exampleSketchKeys = ![4#64, 33#64, 112#64, 128#64, 145#64] := by
  rfl

/-- Applied evaluation rule for `exampleSketchKeys`. -/
@[simp]
theorem exampleSketchKeys_apply (j : Fin 5) :
    exampleSketchKeys j = ![4#64, 33#64, 112#64, 128#64, 145#64] j := by
  rfl

/-- Concrete non-vacuity theorem: `exampleSketchKeys` is a valid strictly increasing positive
`BitVec 64` sketch of length `5 ≥ 2` with all keys below `2^63`, compresses to `m = 57`
leading zeros (`x = 7` bits per difference, `35` payload bits vs. `320` uncompressed), and
round-trips losslessly. -/
theorem exampleSketch_nonvacuity :
    (2 : ℕ) ≤ 5 ∧
      (∀ j : Fin 5, 0#64 < exampleSketchKeys j) ∧
      StrictMono (fun j ↦ (exampleSketchKeys j).toNat) ∧
      (∀ j : Fin 5, (exampleSketchKeys j).toNat < 2 ^ 63) ∧
      (compressKmv exampleSketchKeys).leadingZeros = 57 ∧
      64 - (compressKmv exampleSketchKeys).leadingZeros = 7 ∧
      compressedPayloadBits (compressKmv exampleSketchKeys) = 35 ∧
      decompressKmv (compressKmv exampleSketchKeys) = exampleSketchKeys := by
  have hpos : ∀ j : Fin 5, 0#64 < exampleSketchKeys j := by
    intro j
    fin_cases j <;> simp [BitVec.lt_def]
  have hmono : StrictMono (fun j ↦ (exampleSketchKeys j).toNat) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hlt63 : ∀ j : Fin 5, (exampleSketchKeys j).toNat < 2 ^ 63 := by
    intro j
    fin_cases j <;> norm_num
  have hdiffOr : (diffOr exampleSketchKeys).toNat = 95 := by
    simp only [diffOr_apply, bitVecOr_apply, Fin.foldl_succ_last, Fin.foldl_zero,
      diffSeq_apply, exampleSketchKeys_apply]
    decide
  have hm : leadingZeroCount (diffOr exampleSketchKeys) = 57 := by
    rw [leadingZeroCount_eq_iff_toNat]
    refine ⟨by omega, ?_, fun _ ↦ ?_⟩ <;> rw [hdiffOr] <;> norm_num
  refine ⟨by omega, hpos, hmono, hlt63, ?_, ?_, ?_, decompressKmv_compressKmv exampleSketchKeys⟩
  · rw [compressKmv_leadingZeros, hm]
  · rw [compressKmv_leadingZeros, hm]
  · rw [compressedPayloadBits_compressKmv, hm]

end Papers.arxiv_2409_02852
