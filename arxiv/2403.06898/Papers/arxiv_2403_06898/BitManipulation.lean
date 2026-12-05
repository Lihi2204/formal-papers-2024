module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Liao, Ye Liu, Yonghua Ding, Le Cai,
   Jianjun Chen, "SFVInt: Simple, Fast and Generic Variable-Length Integer Decoding using Bit
   Manipulation Instructions", arXiv:2403.06898, https://arxiv.org/abs/2403.06898. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# BMI2 Bit Manipulation Primitives and Byte-Packed Word Lemmas

Formalizes the x86-64 BMI2 instructions `PEXT` (Parallel Bit Extract) and `PDEP` (Parallel Bit
Deposit), hardware population count (`POPCNT`), little-endian 64-bit byte packing, and the
continuation-bit (`0x80`) and 7-bit payload (`0x7f`) mask families used in SFVInt
(`arXiv:2403.06898`, Sections 2.2 and 3.1–3.2).

## Main definitions

- `Papers.arxiv_2403_06898.popcount`: number of set bits in a `BitVec w` (proved equal to
  core Lean `BitVec.cpop.toNat`).
- `Papers.arxiv_2403_06898.pext`: BMI2 Parallel Bit Extract (`_pext_u64` / `_pext_u32`).
- `Papers.arxiv_2403_06898.pdep`: BMI2 Parallel Bit Deposit (`_pdep_u64` / `_pdep_u32`).
- `Papers.arxiv_2403_06898.packBytesLE`: little-endian 64-bit word load from a byte list.
- `Papers.arxiv_2403_06898.msbMask`, `Papers.arxiv_2403_06898.payloadMask`: SFVInt MSB
  extraction masks (`0x0000808080808080`, `0x0080808080808080`, `0x8080808080808080`) and
  contiguous 7-bit payload extraction masks.

## Main results

- `Papers.arxiv_2403_06898.pdep_pext` and `Papers.arxiv_2403_06898.pext_pdep`: exact
  complementarity between `PEXT` and `PDEP` (Section 2.2).
- `Papers.arxiv_2403_06898.getLsbD_pext_rank` and
  `Papers.arxiv_2403_06898.getLsbD_pdep_of_mask_true`: bit-level rank specifications matching
  Intel/AMD BMI2 semantics.
- `Papers.arxiv_2403_06898.getLsbD_pext_packBytesLE_msbMask` and
  `Papers.arxiv_2403_06898.pext_packBytesLE_payloadMask`: byte-level characterization of
  `_pext_u64` on little-endian 64-bit words for continuation bits and contiguous 7-bit payloads.
- `Papers.arxiv_2403_06898.popcount_not_and_msbMask8`: exact termination-byte count via
  `POPCNT(~word & 0x8080808080808080)` (Section 3.1).
-/

public section

namespace Papers.arxiv_2403_06898

/-! ### Natural-number bitwise kernels -/

/-- Number of `1`-bits in the lowest `n` bit positions of a natural number `x`. -/
def popcountNat : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, x => x % 2 + popcountNat n (x / 2)

/-- Parallel bit extraction (`PEXT`) over the lowest `n` bit positions of `src` under `mask`. -/
def pextNat : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n + 1, src, mask =>
    if mask % 2 = 1 then
      src % 2 + 2 * pextNat n (src / 2) (mask / 2)
    else
      pextNat n (src / 2) (mask / 2)

/-- Parallel bit deposit (`PDEP`) over the lowest `n` bit positions of `src` under `mask`. -/
def pdepNat : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n + 1, src, mask =>
    if mask % 2 = 1 then
      src % 2 + 2 * pdepNat n (src / 2) (mask / 2)
    else
      2 * pdepNat n src (mask / 2)

@[simp]
theorem popcountNat_zero (x : ℕ) : popcountNat 0 x = 0 := by
  rw [popcountNat]

@[simp]
theorem popcountNat_succ (n x : ℕ) :
    popcountNat (n + 1) x = x % 2 + popcountNat n (x / 2) := by
  rw [popcountNat]

@[simp]
theorem pextNat_zero (src mask : ℕ) : pextNat 0 src mask = 0 := by
  rw [pextNat]

@[simp]
theorem pdepNat_zero (src mask : ℕ) : pdepNat 0 src mask = 0 := by
  rw [pdepNat]

private theorem mod_two_mul_split (x m : ℕ) :
    x % (2 * m) = x % 2 + 2 * ((x / 2) % m) := by
  have hm := Nat.mod_mul_right_mod x 2 m
  have hd := Nat.mod_mul_right_div_self x 2 m
  omega

theorem popcountNat_le (n x : ℕ) : popcountNat n x ≤ n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    simp only [popcountNat_succ]
    have := ih (x / 2)
    omega

theorem popcountNat_zero_arg (n : ℕ) : popcountNat n 0 = 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

theorem popcountNat_eq_sum (n x : ℕ) :
    popcountNat n x = ∑ i ∈ Finset.range n, (x.testBit i).toNat := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [popcountNat_succ, Finset.sum_range_succ', ih (x / 2)]
    have h0 : (x.testBit 0).toNat = x % 2 := by
      rw [Nat.testBit_zero]
      by_cases h : x % 2 = 1
      · simp [h]
      · have h0' : x % 2 = 0 := by omega
        simp [h0']
    have hstep :
        ∀ i, ((x / 2).testBit i).toNat = (x.testBit (i + 1)).toNat := by
      intro i
      rw [Nat.testBit_succ]
    rw [h0, Nat.add_comm]
    congr 1
    exact Finset.sum_congr rfl fun i _ => hstep i

theorem popcountNat_add_split (k n x : ℕ) :
    popcountNat (k + n) x = popcountNat k x + popcountNat n (x / 2 ^ k) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_add, popcountNat_succ, popcountNat_succ, ih (x / 2)]
    rw [Nat.div_div_eq_div_mul, Nat.pow_succ']
    omega

theorem popcountNat_mod_two_pow (n x : ℕ) :
    popcountNat n (x % 2 ^ n) = popcountNat n x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    simp only [popcountNat_succ]
    have hmod : (x % 2 ^ (n + 1)) % 2 = x % 2 := by
      rw [Nat.pow_succ', Nat.mod_mul_right_mod]
    have hdiv : (x % 2 ^ (n + 1)) / 2 = (x / 2) % 2 ^ n := by
      rw [Nat.pow_succ', Nat.mod_mul_right_div_self]
    rw [hmod, hdiv, ih (x / 2)]

theorem pextNat_lt_two_pow_popcount (n src mask : ℕ) :
    pextNat n src mask < 2 ^ popcountNat n mask := by
  induction n generalizing src mask with
  | zero => simp
  | succ n ih =>
    simp only [pextNat, popcountNat_succ]
    have hih := ih (src / 2) (mask / 2)
    split_ifs with h
    · rw [h, Nat.pow_add, Nat.pow_one]
      omega
    · have hm0 : mask % 2 = 0 := by omega
      rw [hm0, Nat.zero_add]
      exact hih

theorem pextNat_lt_two_pow (n src mask : ℕ) : pextNat n src mask < 2 ^ n :=
  lt_of_lt_of_le (pextNat_lt_two_pow_popcount n src mask)
    (Nat.pow_le_pow_right (by decide) (popcountNat_le n mask))

theorem pdepNat_lt_two_pow (n src mask : ℕ) : pdepNat n src mask < 2 ^ n := by
  induction n generalizing src mask with
  | zero => simp
  | succ n ih =>
    simp only [pdepNat, Nat.pow_succ']
    split_ifs
    · have := ih (src / 2) (mask / 2)
      omega
    · have := ih src (mask / 2)
      omega

theorem pextNat_zero_mask (n src : ℕ) : pextNat n src 0 = 0 := by
  induction n generalizing src with
  | zero => simp
  | succ n ih => simp [pextNat, ih]

theorem pdepNat_zero_mask (n src : ℕ) : pdepNat n src 0 = 0 := by
  induction n generalizing src with
  | zero => simp
  | succ n ih => simp [pdepNat, ih]

theorem pextNat_mod_two_pow (n src mask : ℕ) :
    pextNat n (src % 2 ^ n) (mask % 2 ^ n) = pextNat n src mask := by
  induction n generalizing src mask with
  | zero => simp
  | succ n ih =>
    simp only [pextNat]
    have hsmod : (src % 2 ^ (n + 1)) % 2 = src % 2 := by
      rw [Nat.pow_succ', Nat.mod_mul_right_mod]
    have hmmod : (mask % 2 ^ (n + 1)) % 2 = mask % 2 := by
      rw [Nat.pow_succ', Nat.mod_mul_right_mod]
    have hsdiv : (src % 2 ^ (n + 1)) / 2 = (src / 2) % 2 ^ n := by
      rw [Nat.pow_succ', Nat.mod_mul_right_div_self]
    have hmdiv : (mask % 2 ^ (n + 1)) / 2 = (mask / 2) % 2 ^ n := by
      rw [Nat.pow_succ', Nat.mod_mul_right_div_self]
    rw [hsmod, hmmod, hsdiv, hmdiv, ih]

theorem pextNat_split (k n src mask : ℕ) :
    pextNat (k + n) src mask =
      pextNat k src mask +
        2 ^ popcountNat k mask * pextNat n (src / 2 ^ k) (mask / 2 ^ k) := by
  induction k generalizing src mask with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [pextNat, popcountNat_succ]
    rw [ih (src / 2) (mask / 2)]
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.pow_succ']
    split_ifs with h
    · rw [h, Nat.pow_add, Nat.pow_one]
      ring
    · have hm0 : mask % 2 = 0 := by omega
      rw [hm0, Nat.zero_add]

theorem pextNat_ones_mask (n src mask : ℕ) (hmask : mask % 2 ^ n = 2 ^ n - 1) :
    pextNat n src mask = src % 2 ^ n := by
  induction n generalizing src mask with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hm_odd : mask % 2 = 1 := by
      have h1 : (mask % 2 ^ (n + 1)) % 2 = mask % 2 := by
        rw [Nat.pow_succ', Nat.mod_mul_right_mod]
      rw [← h1, hmask, Nat.pow_succ']
      omega
    have hm_div : (mask / 2) % 2 ^ n = 2 ^ n - 1 := by
      have h1 : (mask % 2 ^ (n + 1)) / 2 = (mask / 2) % 2 ^ n := by
        rw [Nat.pow_succ', Nat.mod_mul_right_div_self]
      rw [← h1, hmask, Nat.pow_succ']
      omega
    simp only [pextNat, hm_odd, ↓reduceIte, ih (src / 2) (mask / 2) hm_div]
    rw [Nat.pow_succ', mod_two_mul_split]

theorem pextNat_pdepNat (n src mask : ℕ) :
    pextNat n (pdepNat n src mask) mask = src % 2 ^ popcountNat n mask := by
  induction n generalizing src mask with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    simp only [pdepNat, pextNat, popcountNat_succ]
    split_ifs with h
    · have hmod : (src % 2 + 2 * pdepNat n (src / 2) (mask / 2)) % 2 = src % 2 := by omega
      have hdiv : (src % 2 + 2 * pdepNat n (src / 2) (mask / 2)) / 2 =
          pdepNat n (src / 2) (mask / 2) := by omega
      rw [hmod, hdiv, ih (src / 2) (mask / 2), h, Nat.pow_add, Nat.pow_one]
      rw [mod_two_mul_split]
    · have hm0 : mask % 2 = 0 := by omega
      have hdiv : (2 * pdepNat n src (mask / 2)) / 2 = pdepNat n src (mask / 2) := by omega
      rw [hdiv, ih src (mask / 2), hm0, Nat.zero_add]

theorem pdepNat_pextNat (n src mask : ℕ) :
    pdepNat n (pextNat n src mask) mask = (src &&& mask) % 2 ^ n := by
  induction n generalizing src mask with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    simp only [pextNat, pdepNat]
    have hand_div : (src &&& mask) / 2 = (src / 2) &&& (mask / 2) := by
      rw [← Nat.shiftRight_eq_div_pow _ 1, ← Nat.shiftRight_eq_div_pow _ 1,
        ← Nat.shiftRight_eq_div_pow _ 1, Nat.shiftRight_and_distrib]
    have hand_mod : (src &&& mask) % 2 = if mask % 2 = 1 then src % 2 else 0 := by
      have hb : ((src &&& mask).testBit 0) = (src.testBit 0 && mask.testBit 0) :=
        Nat.testBit_and src mask 0
      simp only [Nat.testBit_zero] at hb
      split_ifs with h
      · by_cases hs : src % 2 = 1
        · have hb1 : decide ((src &&& mask) % 2 = 1) = true := by rw [hb]; simp [h, hs]
          have : (src &&& mask) % 2 = 1 := of_decide_eq_true hb1
          omega
        · have hb0 : decide ((src &&& mask) % 2 = 1) = false := by rw [hb]; simp [h, hs]
          have : (src &&& mask) % 2 ≠ 1 := of_decide_eq_false hb0
          omega
      · have hb0 : decide ((src &&& mask) % 2 = 1) = false := by rw [hb]; simp [h]
        have : (src &&& mask) % 2 ≠ 1 := of_decide_eq_false hb0
        omega
    rw [Nat.pow_succ', mod_two_mul_split, hand_div, hand_mod]
    split_ifs with h
    · have hmod : (src % 2 + 2 * pextNat n (src / 2) (mask / 2)) % 2 = src % 2 := by omega
      have hdiv : (src % 2 + 2 * pextNat n (src / 2) (mask / 2)) / 2 =
          pextNat n (src / 2) (mask / 2) := by omega
      rw [hmod, hdiv, ih (src / 2) (mask / 2)]
    · rw [Nat.zero_add, ih (src / 2) (mask / 2)]

/-- Intel/AMD BMI2 bit-level rank specification for `pextNat`: bit `i < n` of `src` with
`mask.testBit i = true` is placed at output bit position `popcountNat i mask`. -/
theorem testBit_pextNat_rank (n src mask i : ℕ) (hi : i < n)
    (hmask : mask.testBit i = true) :
    (pextNat n src mask).testBit (popcountNat i mask) = src.testBit i := by
  induction n generalizing src mask i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      rw [Nat.testBit_zero] at hmask
      have hm1 : mask % 2 = 1 := by simpa using hmask
      simp only [popcountNat_zero, pextNat, hm1, ↓reduceIte, Nat.testBit_zero]
      have hmod : (src % 2 + 2 * pextNat n (src / 2) (mask / 2)) % 2 = src % 2 := by omega
      rw [hmod]
    | succ i =>
      rw [Nat.testBit_succ] at hmask
      simp only [pextNat, popcountNat_succ]
      split_ifs with hm
      · rw [hm, Nat.add_comm 1, Nat.testBit_succ]
        have hdiv : (src % 2 + 2 * pextNat n (src / 2) (mask / 2)) / 2 =
            pextNat n (src / 2) (mask / 2) := by omega
        rw [hdiv, ih (src / 2) (mask / 2) i (by omega) hmask, ← Nat.testBit_succ]
      · have hm0 : mask % 2 = 0 := by omega
        rw [hm0, Nat.zero_add, ih (src / 2) (mask / 2) i (by omega) hmask, ← Nat.testBit_succ]

theorem testBit_pextNat_eq_false_of_ge (n src mask k : ℕ) (hk : popcountNat n mask ≤ k) :
    (pextNat n src mask).testBit k = false := by
  apply Nat.testBit_lt_two_pow
  exact lt_of_lt_of_le (pextNat_lt_two_pow_popcount n src mask)
    (Nat.pow_le_pow_right (by decide) hk)

/-- Intel/AMD BMI2 bit-level rank specification for `pdepNat` at masked-in positions. -/
theorem testBit_pdepNat_of_mask_true (n src mask i : ℕ) (hi : i < n)
    (hmask : mask.testBit i = true) :
    (pdepNat n src mask).testBit i = src.testBit (popcountNat i mask) := by
  induction n generalizing src mask i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      rw [Nat.testBit_zero] at hmask
      have hm1 : mask % 2 = 1 := by simpa using hmask
      simp only [popcountNat_zero, pdepNat, hm1, ↓reduceIte, Nat.testBit_zero]
      have hmod : (src % 2 + 2 * pdepNat n (src / 2) (mask / 2)) % 2 = src % 2 := by omega
      rw [hmod]
    | succ i =>
      rw [Nat.testBit_succ] at hmask
      simp only [pdepNat, popcountNat_succ, Nat.testBit_succ]
      split_ifs with hm
      · have hdiv : (src % 2 + 2 * pdepNat n (src / 2) (mask / 2)) / 2 =
            pdepNat n (src / 2) (mask / 2) := by omega
        rw [hdiv, ih (src / 2) (mask / 2) i (by omega) hmask, hm, Nat.add_comm 1, Nat.testBit_succ]
      · have hm0 : mask % 2 = 0 := by omega
        have hdiv : (2 * pdepNat n src (mask / 2)) / 2 = pdepNat n src (mask / 2) := by omega
        rw [hdiv, ih src (mask / 2) i (by omega) hmask, hm0, Nat.zero_add]

/-- Intel/AMD BMI2 bit-level specification for `pdepNat` at masked-out positions. -/
theorem testBit_pdepNat_of_mask_false (n src mask i : ℕ) (hmask : mask.testBit i = false) :
    (pdepNat n src mask).testBit i = false := by
  induction n generalizing src mask i with
  | zero => simp
  | succ n ih =>
    cases i with
    | zero =>
      rw [Nat.testBit_zero] at hmask
      have hm0 : mask % 2 = 0 := by
        by_contra h
        have : mask % 2 = 1 := by omega
        simp [this] at hmask
      simp [pdepNat, hm0, Nat.testBit_zero]
    | succ i =>
      rw [Nat.testBit_succ] at hmask
      simp only [pdepNat, Nat.testBit_succ]
      split_ifs
      · have hdiv : (src % 2 + 2 * pdepNat n (src / 2) (mask / 2)) / 2 =
            pdepNat n (src / 2) (mask / 2) := by omega
        rw [hdiv]
        exact ih (src / 2) (mask / 2) i hmask
      · have hdiv : (2 * pdepNat n src (mask / 2)) / 2 = pdepNat n src (mask / 2) := by omega
        rw [hdiv]
        exact ih src (mask / 2) i hmask

/-! ### `BitVec` BMI2 operations (`POPCNT`, `PEXT`, `PDEP`) -/

/-- Hardware `POPCNT`: number of set bits in a `w`-bit vector `x`. -/
def popcount {w : ℕ} (x : BitVec w) : ℕ :=
  popcountNat w x.toNat

/-- BMI2 Parallel Bit Extract (`PEXT`, Intel/AMD `_pext_u64` / `_pext_u32`): extracts the bits of
`src` selected by `mask` into the lowest contiguous bit positions of the result. -/
def pext {w : ℕ} (src mask : BitVec w) : BitVec w :=
  BitVec.ofNat w (pextNat w src.toNat mask.toNat)

/-- BMI2 Parallel Bit Deposit (`PDEP`, Intel/AMD `_pdep_u64` / `_pdep_u32`): deposits contiguous
low-order bits of `src` into the bit positions selected by `mask`. -/
def pdep {w : ℕ} (src mask : BitVec w) : BitVec w :=
  BitVec.ofNat w (pdepNat w src.toNat mask.toNat)

theorem popcount_eq_sum_getLsbD {w : ℕ} (x : BitVec w) :
    popcount x = ∑ i ∈ Finset.range w, (x.getLsbD i).toNat := by
  simp only [popcount, popcountNat_eq_sum, BitVec.getLsbD]

theorem popcount_le {w : ℕ} (x : BitVec w) : popcount x ≤ w :=
  popcountNat_le w x.toNat

@[simp]
theorem popcount_zero (w : ℕ) : popcount (0#w) = 0 :=
  popcountNat_zero_arg w

private theorem cpopNatRec_eq_add_popcountNat {w : ℕ} (x : BitVec w) (k acc : ℕ) (hk : k ≤ w) :
    x.cpopNatRec k acc = acc + popcountNat k x.toNat := by
  induction k generalizing acc with
  | zero =>
    simp [BitVec.cpopNatRec]
  | succ k ih =>
    rw [BitVec.cpopNatRec]
    have hsplit : popcountNat (k + 1) x.toNat =
        popcountNat k x.toNat + (x.getLsbD k).toNat := by
      rw [popcountNat_eq_sum, popcountNat_eq_sum, Finset.sum_range_succ, BitVec.getLsbD]
    rw [hsplit]
    have hih := ih (acc + (x.getLsbD k).toNat) (by omega)
    rw [hih]
    omega

/-- Our `popcount` agrees identically with core Lean's `BitVec.cpop.toNat` for every width `w`. -/
theorem popcount_eq_toNat_cpop {w : ℕ} (x : BitVec w) : popcount x = x.cpop.toNat := by
  rw [BitVec.toNat_cpop, cpopNatRec_eq_add_popcountNat x w 0 (le_refl w), Nat.zero_add]
  rfl

theorem pext_toNat {w : ℕ} (src mask : BitVec w) :
    (pext src mask).toNat = pextNat w src.toNat mask.toNat := by
  simp only [pext, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (pextNat_lt_two_pow w src.toNat mask.toNat)

theorem pdep_toNat {w : ℕ} (src mask : BitVec w) :
    (pdep src mask).toNat = pdepNat w src.toNat mask.toNat := by
  simp only [pdep, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (pdepNat_lt_two_pow w src.toNat mask.toNat)

theorem pext_toNat_lt {w : ℕ} (src mask : BitVec w) :
    (pext src mask).toNat < 2 ^ popcount mask := by
  rw [pext_toNat]
  exact pextNat_lt_two_pow_popcount w src.toNat mask.toNat

@[simp]
theorem pext_zero_right {w : ℕ} (src : BitVec w) : pext src 0#w = 0#w := by
  apply BitVec.eq_of_toNat_eq
  simp [pext_toNat, pextNat_zero_mask]

@[simp]
theorem pdep_zero_right {w : ℕ} (src : BitVec w) : pdep src 0#w = 0#w := by
  apply BitVec.eq_of_toNat_eq
  simp [pdep_toNat, pdepNat_zero_mask]

/-- `PDEP` after `PEXT` under the same `mask` recovers `src &&& mask` (Section 2.2 complementarity).
-/
theorem pdep_pext {w : ℕ} (src mask : BitVec w) :
    pdep (pext src mask) mask = src &&& mask := by
  apply BitVec.eq_of_toNat_eq
  rw [pdep_toNat, pext_toNat, pdepNat_pextNat, BitVec.toNat_and]
  exact Nat.mod_eq_of_lt (Nat.and_lt_two_pow src.toNat (n := w) mask.isLt)

/-- `PEXT` after `PDEP` under the same `mask` extracts the lowest `popcount mask` bits of `src`
(Section 2.2 complementarity). -/
theorem pext_pdep {w : ℕ} (src mask : BitVec w) :
    (pext (pdep src mask) mask).toNat = src.toNat % 2 ^ popcount mask := by
  rw [pext_toNat, pdep_toNat, pextNat_pdepNat]
  rfl

/-- Exact bit-level rank characterization of `pext`. -/
theorem getLsbD_pext_rank {w : ℕ} (src mask : BitVec w) (i : ℕ) (hi : i < w)
    (hmask : mask.getLsbD i = true) :
    (pext src mask).getLsbD (popcountNat i mask.toNat) = src.getLsbD i := by
  rw [BitVec.getLsbD, BitVec.getLsbD, pext_toNat]
  rw [BitVec.getLsbD] at hmask
  exact testBit_pextNat_rank w src.toNat mask.toNat i hi hmask

theorem getLsbD_pext_eq_false_of_ge {w : ℕ} (src mask : BitVec w) (k : ℕ)
    (hk : popcount mask ≤ k) :
    (pext src mask).getLsbD k = false := by
  rw [BitVec.getLsbD, pext_toNat]
  exact testBit_pextNat_eq_false_of_ge w src.toNat mask.toNat k hk

/-- Exact bit-level rank characterization of `pdep` on masked-in bits. -/
theorem getLsbD_pdep_of_mask_true {w : ℕ} (src mask : BitVec w) (i : ℕ) (hi : i < w)
    (hmask : mask.getLsbD i = true) :
    (pdep src mask).getLsbD i = src.getLsbD (popcountNat i mask.toNat) := by
  rw [BitVec.getLsbD, BitVec.getLsbD, pdep_toNat]
  rw [BitVec.getLsbD] at hmask
  exact testBit_pdepNat_of_mask_true w src.toNat mask.toNat i hi hmask

/-- Exact bit-level characterization of `pdep` on masked-out bits. -/
theorem getLsbD_pdep_of_mask_false {w : ℕ} (src mask : BitVec w) (i : ℕ)
    (hmask : mask.getLsbD i = false) :
    (pdep src mask).getLsbD i = false := by
  rw [BitVec.getLsbD, pdep_toNat]
  rw [BitVec.getLsbD] at hmask
  exact testBit_pdepNat_of_mask_false w src.toNat mask.toNat i hmask

/-! ### Little-endian 64-bit word packing and SFVInt bitmasks -/

/-- Pack the first `k` bytes of `bs` (zero-padded) in little-endian order into a natural number. -/
def packBytesLENat : ℕ → List UInt8 → ℕ
  | 0, _ => 0
  | _ + 1, [] => 0
  | k + 1, b :: bs => b.toNat + 256 * packBytesLENat k bs

/-- Little-endian 64-bit word load `*(const uint64_t*)(buf)` taking the first 8 bytes of `bs`
(zero-padded if shorter). -/
def packBytesLE (bs : List UInt8) : BitVec 64 :=
  BitVec.ofNat 64 (packBytesLENat 8 bs)

/-- Natural-number MSB mask placing `0x80` in bytes `0, ..., len - 1`. -/
def msbMaskNat : ℕ → ℕ
  | 0 => 0
  | k + 1 => 0x80 + 256 * msbMaskNat k

/-- 64-bit MSB extraction mask placing `0x80` in bytes `0, ..., len - 1` (`0x0000808080808080`
for `len = 6`, `0x0080808080808080` for `len = 7`, `0x8080808080808080` for `len = 8`). -/
def msbMask (len : ℕ) : BitVec 64 :=
  BitVec.ofNat 64 (msbMaskNat len)

/-- Natural-number contiguous 7-bit payload mask placing `0x7f` in bytes `start .. start+len-1`. -/
def payloadMaskNat : ℕ → ℕ → ℕ
  | 0, 0 => 0
  | 0, len + 1 => 0x7f + 256 * payloadMaskNat 0 len
  | start + 1, len => 256 * payloadMaskNat start len

/-- 64-bit contiguous 7-bit payload extraction mask placing `0x7f` in bytes
`start .. start + len - 1`. -/
def payloadMask (start len : ℕ) : BitVec 64 :=
  BitVec.ofNat 64 (payloadMaskNat start len)

@[simp]
theorem packBytesLENat_nil (k : ℕ) : packBytesLENat k [] = 0 := by
  cases k <;> rw [packBytesLENat]

theorem packBytesLENat_append_of_le (k : ℕ) (bs₁ bs₂ : List UInt8) (h : k ≤ bs₁.length) :
    packBytesLENat k (bs₁ ++ bs₂) = packBytesLENat k bs₁ := by
  induction k generalizing bs₁ with
  | zero => simp [packBytesLENat]
  | succ k ih =>
    cases bs₁ with
    | nil => simp at h
    | cons b bs₁ =>
      simp only [List.cons_append, packBytesLENat]
      rw [ih bs₁ (by simpa using h)]

/-- Little-endian 64-bit load depends only on the first 8 bytes (memory-safety prefix property). -/
theorem packBytesLE_append_of_le (bs₁ bs₂ : List UInt8) (h : 8 ≤ bs₁.length) :
    packBytesLE (bs₁ ++ bs₂) = packBytesLE bs₁ := by
  simp only [packBytesLE, packBytesLENat_append_of_le 8 bs₁ bs₂ h]

theorem packBytesLENat_lt (k : ℕ) (bs : List UInt8) :
    packBytesLENat k bs < 2 ^ (8 * k) := by
  induction k generalizing bs with
  | zero => simp [packBytesLENat]
  | succ k ih =>
    cases bs with
    | nil =>
      simp only [packBytesLENat]
      exact Nat.two_pow_pos _
    | cons b bs =>
      simp only [packBytesLENat]
      have hb : b.toNat < 256 := b.toBitVec.isLt
      have hih := ih bs
      have hpow : 2 ^ (8 * (k + 1)) = 256 * 2 ^ (8 * k) := by
        rw [Nat.mul_add, Nat.pow_add]; ring
      rw [hpow]
      omega

theorem msbMaskNat_lt (k : ℕ) : msbMaskNat k < 2 ^ (8 * k) := by
  induction k with
  | zero => simp [msbMaskNat]
  | succ k ih =>
    simp only [msbMaskNat]
    have hpow : 2 ^ (8 * (k + 1)) = 256 * 2 ^ (8 * k) := by
      rw [Nat.mul_add, Nat.pow_add]; ring
    rw [hpow]
    omega

theorem payloadMaskNat_lt (start len : ℕ) :
    payloadMaskNat start len < 2 ^ (8 * (start + len)) := by
  induction start with
  | zero =>
    simp only [Nat.zero_add]
    induction len with
    | zero => simp [payloadMaskNat]
    | succ len ih =>
      simp only [payloadMaskNat]
      have hpow : 2 ^ (8 * (len + 1)) = 256 * 2 ^ (8 * len) := by
        rw [Nat.mul_add, Nat.pow_add]; ring
      rw [hpow]
      omega
  | succ start ih =>
    simp only [payloadMaskNat]
    have hpow : 2 ^ (8 * (start + 1 + len)) = 256 * 2 ^ (8 * (start + len)) := by
      have : 8 * (start + 1 + len) = 8 + 8 * (start + len) := by omega
      rw [this, Nat.pow_add]
    rw [hpow]
    omega

theorem packBytesLE_toNat (bs : List UInt8) :
    (packBytesLE bs).toNat = packBytesLENat 8 bs := by
  simp only [packBytesLE, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (packBytesLENat_lt 8 bs)

theorem msbMask_toNat {len : ℕ} (hlen : len ≤ 8) :
    (msbMask len).toNat = msbMaskNat len := by
  simp only [msbMask, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le (msbMaskNat_lt len)
    (Nat.pow_le_pow_right (by decide) (by omega)))

@[simp]
theorem payloadMaskNat_zero_succ (len : ℕ) :
    payloadMaskNat 0 (len + 1) = 0x7f + 256 * payloadMaskNat 0 len := by
  rw [payloadMaskNat]

@[simp]
theorem payloadMaskNat_succ (start len : ℕ) :
    payloadMaskNat (start + 1) len = 256 * payloadMaskNat start len := by
  rw [payloadMaskNat]

@[simp]
theorem payloadMaskNat_zero_len (start : ℕ) : payloadMaskNat start 0 = 0 := by
  induction start with
  | zero => rw [payloadMaskNat]
  | succ start ih => simp [ih]

theorem payloadMask_toNat {start len : ℕ} (h : start + len ≤ 8) :
    (payloadMask start len).toNat = payloadMaskNat start len := by
  simp only [payloadMask, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le (payloadMaskNat_lt start len)
    (Nat.pow_le_pow_right (by decide) (by omega)))

@[simp]
theorem payloadMask_zero_len (start : ℕ) : payloadMask start 0 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [payloadMask, BitVec.toNat_ofNat, payloadMaskNat_zero_len, BitVec.toNat_ofNat]

/-- SFVInt 6-byte MSB mask (`main.tex:416, 478`). -/
theorem msbMask_6 : msbMask 6 = 0x0000808080808080#64 := by decide

/-- SFVInt 7-byte MSB mask (`main.tex:416`). -/
theorem msbMask_7 : msbMask 7 = 0x0080808080808080#64 := by decide

/-- SFVInt 8-byte MSB mask (`main.tex:416, 423`). -/
theorem msbMask_8 : msbMask 8 = 0x8080808080808080#64 := by decide

private theorem popcountNat_8_byte_0x80 (c : ℕ) :
    popcountNat 8 (0x80 + 256 * c) = 1 := by
  have h : popcountNat 8 (0x80 + 256 * c) = popcountNat 8 ((0x80 + 256 * c) % 2 ^ 8) :=
    (popcountNat_mod_two_pow 8 _).symm
  rw [h]
  have hmod : (0x80 + 256 * c) % 2 ^ 8 = 0x80 := by omega
  rw [hmod]
  decide

private theorem popcountNat_8_byte_0x7f (c : ℕ) :
    popcountNat 8 (0x7f + 256 * c) = 7 := by
  have h : popcountNat 8 (0x7f + 256 * c) = popcountNat 8 ((0x7f + 256 * c) % 2 ^ 8) :=
    (popcountNat_mod_two_pow 8 _).symm
  rw [h]
  have hmod : (0x7f + 256 * c) % 2 ^ 8 = 0x7f := by omega
  rw [hmod]
  decide

private theorem popcountNat_8_byte_zero (c : ℕ) :
    popcountNat 8 (256 * c) = 0 := by
  have h : popcountNat 8 (256 * c) = popcountNat 8 ((256 * c) % 2 ^ 8) :=
    (popcountNat_mod_two_pow 8 _).symm
  rw [h]
  have hmod : (256 * c) % 2 ^ 8 = 0 := by omega
  rw [hmod]
  decide

private theorem pextNat_8_byte_0x80 (b x c : ℕ) (hb : b < 256) :
    pextNat 8 (b + 256 * x) (0x80 + 256 * c) = b / 128 := by
  have h : pextNat 8 (b + 256 * x) (0x80 + 256 * c) =
      pextNat 8 ((b + 256 * x) % 2 ^ 8) ((0x80 + 256 * c) % 2 ^ 8) :=
    (pextNat_mod_two_pow 8 _ _).symm
  rw [h]
  have h1 : (b + 256 * x) % 2 ^ 8 = b := by omega
  have h2 : (0x80 + 256 * c) % 2 ^ 8 = 0x80 := by omega
  rw [h1, h2]
  have hsplit : pextNat (7 + 1) b 0x80 =
      pextNat 7 b 0x80 + 2 ^ popcountNat 7 0x80 * pextNat 1 (b / 2 ^ 7) (0x80 / 2 ^ 7) :=
    pextNat_split 7 1 b 0x80
  change pextNat (7 + 1) b 0x80 = b / 128
  rw [hsplit]
  have hp0 : pextNat 7 b 0x80 = 0 := by
    rw [← pextNat_mod_two_pow 7 b 0x80]
    have : 0x80 % 2 ^ 7 = 0 := by decide
    rw [this, pextNat_zero_mask]
  have hc0 : popcountNat 7 0x80 = 0 := by
    rw [← popcountNat_mod_two_pow 7 0x80]
    have : 0x80 % 2 ^ 7 = 0 := by decide
    rw [this, popcountNat_zero_arg]
  rw [hp0, hc0]
  simp [pextNat]
  omega

private theorem pextNat_8_byte_0x7f (b x c : ℕ) (hb : b < 256) :
    pextNat 8 (b + 256 * x) (0x7f + 256 * c) = b % 128 := by
  have h : pextNat 8 (b + 256 * x) (0x7f + 256 * c) =
      pextNat 8 ((b + 256 * x) % 2 ^ 8) ((0x7f + 256 * c) % 2 ^ 8) :=
    (pextNat_mod_two_pow 8 _ _).symm
  rw [h]
  have h1 : (b + 256 * x) % 2 ^ 8 = b := by omega
  have h2 : (0x7f + 256 * c) % 2 ^ 8 = 0x7f := by omega
  rw [h1, h2]
  change pextNat (7 + 1) b 0x7f = b % 128
  rw [pextNat_split 7 1 b 0x7f]
  have h7 : pextNat 7 b 0x7f = b % 2 ^ 7 := pextNat_ones_mask 7 b 0x7f (by decide)
  have h1m : 0x7f / 2 ^ 7 = 0 := by decide
  rw [h7, h1m, pextNat_zero_mask]
  simp

private theorem pextNat_8_byte_zero (b x c : ℕ) :
    pextNat 8 (b + 256 * x) (256 * c) = 0 := by
  have h : pextNat 8 (b + 256 * x) (256 * c) =
      pextNat 8 ((b + 256 * x) % 2 ^ 8) ((256 * c) % 2 ^ 8) :=
    (pextNat_mod_two_pow 8 _ _).symm
  rw [h]
  have h2 : (256 * c) % 2 ^ 8 = 0 := by omega
  rw [h2, pextNat_zero_mask]

private theorem popcountNat_msbMaskNat (k len : ℕ) (hlen : len ≤ k) :
    popcountNat (8 * k) (msbMaskNat len) = len := by
  induction k generalizing len with
  | zero =>
    have : len = 0 := by omega
    subst this; simp [msbMaskNat]
  | succ k ih =>
    cases len with
    | zero => simp [msbMaskNat, popcountNat_zero_arg]
    | succ len =>
      have hsplit : 8 * (k + 1) = 8 + 8 * k := by omega
      rw [hsplit, popcountNat_add_split 8 (8 * k), msbMaskNat]
      rw [popcountNat_8_byte_0x80]
      have hdiv : (0x80 + 256 * msbMaskNat len) / 2 ^ 8 = msbMaskNat len := by omega
      rw [hdiv, ih len (by omega)]
      omega

theorem popcount_msbMask {len : ℕ} (hlen : len ≤ 8) :
    popcount (msbMask len) = len := by
  rw [popcount, msbMask_toNat hlen]
  exact popcountNat_msbMaskNat 8 len hlen

/-- Number of set bits in `payloadMask start len` is `7 * len` when `start + len ≤ 8`. -/
theorem popcount_payloadMask {start len : ℕ} (h : start + len ≤ 8) :
    popcount (payloadMask start len) = 7 * len := by
  rw [popcount, payloadMask_toNat h]
  suffices ∀ k s l, s + l ≤ k → popcountNat (8 * k) (payloadMaskNat s l) = 7 * l from
    this 8 start len h
  intro k
  induction k with
  | zero =>
    intro s l hsl
    have hs : s = 0 := by omega
    have hl : l = 0 := by omega
    subst hs hl; simp
  | succ k ih =>
    intro s l hsl
    have hsplit : 8 * (k + 1) = 8 + 8 * k := by omega
    rw [hsplit, popcountNat_add_split 8 (8 * k)]
    cases s with
    | zero =>
      cases l with
      | zero => simp [popcountNat_zero_arg]
      | succ l =>
        simp only [payloadMaskNat, popcountNat_8_byte_0x7f]
        have hdiv : (0x7f + 256 * payloadMaskNat 0 l) / 2 ^ 8 = payloadMaskNat 0 l := by omega
        rw [hdiv, ih 0 l (by omega)]
        omega
    | succ s =>
      simp only [payloadMaskNat, popcountNat_8_byte_zero]
      have hdiv : (256 * payloadMaskNat s l) / 2 ^ 8 = payloadMaskNat s l := by omega
      rw [hdiv, ih s l (by omega), Nat.zero_add]

private theorem pextNat_packBytesLENat_msbMaskNat (k len : ℕ) (hlen : len ≤ k) (bs : List UInt8) :
    pextNat (8 * k) (packBytesLENat k bs) (msbMaskNat len) =
      ∑ i ∈ Finset.range len, ((bs.getD i 0).toNat / 128) * 2 ^ i := by
  induction k generalizing len bs with
  | zero =>
    have : len = 0 := by omega
    subst this; simp [msbMaskNat]
  | succ k ih =>
    cases len with
    | zero => simp [msbMaskNat, pextNat_zero_mask]
    | succ len =>
      have hsplit : 8 * (k + 1) = 8 + 8 * k := by omega
      rw [hsplit, pextNat_split 8 (8 * k), msbMaskNat, popcountNat_8_byte_0x80, Nat.pow_one]
      have hmdiv : (0x80 + 256 * msbMaskNat len) / 2 ^ 8 = msbMaskNat len := by omega
      cases bs with
      | nil =>
        have hp0 : packBytesLENat (k + 1) [] = 0 + 256 * packBytesLENat k [] := by
          simp
        rw [hp0, pextNat_8_byte_0x80 0 _ _ (by decide), hmdiv]
        have hsdiv : (0 + 256 * packBytesLENat k []) / 2 ^ 8 = packBytesLENat k [] := by omega
        rw [hsdiv, ih len (by omega) []]
        simp
      | cons b bs =>
        simp only [packBytesLENat]
        have hb : b.toNat < 256 := b.toBitVec.isLt
        rw [pextNat_8_byte_0x80 b.toNat _ _ hb, hmdiv]
        have hsdiv : (b.toNat + 256 * packBytesLENat k bs) / 2 ^ 8 = packBytesLENat k bs := by
          omega
        rw [hsdiv, ih len (by omega) bs, Finset.sum_range_succ', Finset.mul_sum]
        have hsum :
            ∑ x ∈ Finset.range len, 2 * (((bs.getD x 0).toNat / 128) * 2 ^ x) =
              ∑ x ∈ Finset.range len, ((bs.getD x 0).toNat / 128) * 2 ^ (x + 1) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Nat.pow_succ']
          ring
        rw [hsum]
        simp [Nat.add_comm]

/-- Closed-form sum for `_pext_u64(packBytesLE bs, msbMask len)` (Section 3.2 Mask Configuration).
-/
theorem pext_packBytesLE_msbMask_toNat {len : ℕ} (hlen : len ≤ 8) (bs : List UInt8) :
    (pext (packBytesLE bs) (msbMask len)).toNat =
      ∑ i ∈ Finset.range len, ((bs.getD i 0).toNat / 128) * 2 ^ i := by
  rw [pext_toNat, packBytesLE_toNat, msbMask_toNat hlen]
  exact pextNat_packBytesLENat_msbMaskNat 8 len hlen bs

/-- Output range bound for `_pext_u64(word, mask)`: `0..63` for 6-byte mask, `0..127` for 7-byte,
and `0..255` for 8-byte (`main.tex:416`). -/
theorem pext_packBytesLE_msbMask_lt {len : ℕ} (hlen : len ≤ 8) (bs : List UInt8) :
    (pext (packBytesLE bs) (msbMask len)).toNat < 2 ^ len := by
  have h := pext_toNat_lt (packBytesLE bs) (msbMask len)
  rwa [popcount_msbMask hlen] at h

private theorem testBit_sum_bits (len : ℕ) (f : ℕ → ℕ) (hf : ∀ i < len, f i < 2)
    (j : ℕ) (hj : j < len) :
    (∑ i ∈ Finset.range len, f i * 2 ^ i).testBit j = decide (f j = 1) := by
  induction len generalizing f j with
  | zero => omega
  | succ len ih =>
    rw [Finset.sum_range_succ']
    have hsum :
        ∑ x ∈ Finset.range len, f (x + 1) * 2 ^ (x + 1) =
          2 * ∑ x ∈ Finset.range len, f (x + 1) * 2 ^ x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Nat.pow_succ']
      ring
    rw [hsum, Nat.pow_zero, Nat.mul_one, Nat.add_comm]
    cases j with
    | zero =>
      rw [Nat.testBit_zero]
      have hf0 := hf 0 (by omega)
      have hmod : (f 0 + 2 * ∑ x ∈ Finset.range len, f (x + 1) * 2 ^ x) % 2 = f 0 := by omega
      rw [hmod]
    | succ j =>
      rw [Nat.testBit_succ]
      have hf0 := hf 0 (by omega)
      have hdiv : (f 0 + 2 * ∑ x ∈ Finset.range len, f (x + 1) * 2 ^ x) / 2 =
          ∑ x ∈ Finset.range len, f (x + 1) * 2 ^ x := by omega
      rw [hdiv]
      exact ih (fun i => f (i + 1)) (fun i hi => hf (i + 1) (by omega)) j (by omega)

/-- Bit `i < len` of `_pext_u64(packBytesLE bs, msbMask len)` is `true` iff byte `i` has
continuation bit (MSB) set (`≥ 128`). -/
theorem getLsbD_pext_packBytesLE_msbMask {len i : ℕ} (hlen : len ≤ 8) (hi : i < len)
    (bs : List UInt8) :
    (pext (packBytesLE bs) (msbMask len)).getLsbD i = decide (128 ≤ (bs.getD i 0).toNat) := by
  rw [BitVec.getLsbD, pext_packBytesLE_msbMask_toNat hlen bs]
  have hf : ∀ k < len, (bs.getD k 0).toNat / 128 < 2 := by
    intro k _
    have hb : (bs.getD k 0).toNat < 256 := (bs.getD k 0).toBitVec.isLt
    omega
  rw [testBit_sum_bits len (fun k => (bs.getD k 0).toNat / 128) hf i hi]
  have hb : (bs.getD i 0).toNat < 256 := (bs.getD i 0).toBitVec.isLt
  generalize (bs.getD i 0).toNat = v at hb ⊢
  by_cases h : 128 ≤ v
  · have hdiv : v / 128 = 1 := by omega
    simp [h, hdiv]
  · have hdiv : v / 128 = 0 := by omega
    simp [h, hdiv]

/-- Number of `1`-bits in `mval = _pext_u64(packBytesLE bs, msbMask len)` equals the number of
continuation bytes among the first `len` bytes of `bs`. -/
theorem popcount_pext_packBytesLE_msbMask {len : ℕ} (hlen : len ≤ 8) (bs : List UInt8) :
    popcount (pext (packBytesLE bs) (msbMask len)) =
      ∑ i ∈ Finset.range len, (decide (128 ≤ (bs.getD i 0).toNat)).toNat := by
  rw [popcount_eq_sum_getLsbD]
  have hrange : Finset.range 64 = Finset.range (len + (64 - len)) := by
    congr 1; omega
  rw [hrange, Finset.sum_range_add]
  have hrest :
      ∑ x ∈ Finset.range (64 - len),
        ((pext (packBytesLE bs) (msbMask len)).getLsbD (len + x)).toNat = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    have hge : popcount (msbMask len) ≤ len + x := by
      rw [popcount_msbMask hlen]; omega
    rw [getLsbD_pext_eq_false_of_ge _ _ _ hge]
    rfl
  rw [hrest, Nat.add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [getLsbD_pext_packBytesLE_msbMask hlen hi bs]

private theorem pextNat_packBytesLENat_payloadMaskNat (k start len : ℕ)
    (h : start + len ≤ k) (bs : List UInt8) :
    pextNat (8 * k) (packBytesLENat k bs) (payloadMaskNat start len) =
      ∑ j ∈ Finset.range len, ((bs.getD (start + j) 0).toNat % 128) * 2 ^ (7 * j) := by
  induction k generalizing start len bs with
  | zero =>
    have hl : len = 0 := by omega
    subst hl; simp
  | succ k ih =>
    have hsplit : 8 * (k + 1) = 8 + 8 * k := by omega
    rw [hsplit, pextNat_split 8 (8 * k)]
    cases start with
    | zero =>
      cases len with
      | zero => simp [pextNat_zero_mask]
      | succ len =>
        simp only [payloadMaskNat, popcountNat_8_byte_0x7f]
        have hmdiv : (0x7f + 256 * payloadMaskNat 0 len) / 2 ^ 8 = payloadMaskNat 0 len := by omega
        cases bs with
        | nil =>
          have hp0 : packBytesLENat (k + 1) [] = 0 + 256 * packBytesLENat k [] := by
            simp
          rw [hp0, pextNat_8_byte_0x7f 0 _ _ (by decide), hmdiv]
          have hsdiv : (0 + 256 * packBytesLENat k []) / 2 ^ 8 = packBytesLENat k [] := by omega
          rw [hsdiv, ih 0 len (by omega) []]
          simp
        | cons b bs =>
          simp only [packBytesLENat]
          have hb : b.toNat < 256 := b.toBitVec.isLt
          rw [pextNat_8_byte_0x7f b.toNat _ _ hb, hmdiv]
          have hsdiv : (b.toNat + 256 * packBytesLENat k bs) / 2 ^ 8 = packBytesLENat k bs := by
            omega
          rw [hsdiv, ih 0 len (by omega) bs, Finset.sum_range_succ', Finset.mul_sum]
          have hsum :
              ∑ x ∈ Finset.range len,
                  2 ^ 7 * (((bs.getD (0 + x) 0).toNat % 128) * 2 ^ (7 * x)) =
                ∑ x ∈ Finset.range len,
                  (((b :: bs).getD (0 + (x + 1)) 0).toNat % 128) * 2 ^ (7 * (x + 1)) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            have hget : (b :: bs).getD (0 + (x + 1)) 0 = bs.getD (0 + x) 0 := by simp
            rw [hget, Nat.mul_add, Nat.pow_add]
            ring
          rw [hsum]
          simp [Nat.add_comm]
    | succ start =>
      simp only [payloadMaskNat, popcountNat_8_byte_zero, Nat.pow_zero, Nat.one_mul]
      have hmdiv : (256 * payloadMaskNat start len) / 2 ^ 8 = payloadMaskNat start len := by omega
      cases bs with
      | nil =>
        have hp0 : packBytesLENat (k + 1) [] = 0 + 256 * packBytesLENat k [] := by
          simp
        rw [hp0, pextNat_8_byte_zero 0 _ _, hmdiv, Nat.zero_add]
        have hsdiv : (0 + 256 * packBytesLENat k []) / 2 ^ 8 = packBytesLENat k [] := by omega
        rw [hsdiv, ih start len (by omega) []]
        simp
      | cons b bs =>
        simp only [packBytesLENat]
        have hb : b.toNat < 256 := b.toBitVec.isLt
        rw [pextNat_8_byte_zero b.toNat _ _, hmdiv, Nat.zero_add]
        have hsdiv : (b.toNat + 256 * packBytesLENat k bs) / 2 ^ 8 = packBytesLENat k bs := by
          omega
        rw [hsdiv, ih start len (by omega) bs]
        refine Finset.sum_congr rfl fun j _ => ?_
        have : start + 1 + j = (start + j) + 1 := by omega
        rw [this, List.getD_cons_succ]

/-- Core SFVInt BMI2 extraction theorem: `_pext_u64(packBytesLE bs, payloadMask start len)`
extracts and assembles the low 7 bits of bytes `start .. start + len - 1` in little-endian
base-128 order (`main.tex:423-526`). -/
theorem pext_packBytesLE_payloadMask {start len : ℕ} (h : start + len ≤ 8) (bs : List UInt8) :
    (pext (packBytesLE bs) (payloadMask start len)).toNat =
      ∑ j ∈ Finset.range len, ((bs.getD (start + j) 0).toNat % 128) * 2 ^ (7 * j) := by
  rw [pext_toNat, packBytesLE_toNat, payloadMask_toNat h]
  exact pextNat_packBytesLENat_payloadMaskNat 8 start len h bs

private theorem getLsbD_packBytesLENat_byte_msb (k i : ℕ) (hi : i < k) (bs : List UInt8) :
    (packBytesLENat k bs).testBit (8 * i + 7) = decide (128 ≤ (bs.getD i 0).toNat) := by
  induction k generalizing i bs with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero =>
      cases bs with
      | nil => simp [packBytesLENat]
      | cons b bs =>
        simp only [packBytesLENat, Nat.mul_zero, Nat.zero_add, List.getD_cons_zero]
        have hb : b.toNat < 256 := b.toBitVec.isLt
        have htb : (b.toNat + 256 * packBytesLENat k bs).testBit 7 = b.toNat.testBit 7 := by
          have hm := Nat.testBit_mod_two_pow (b.toNat + 256 * packBytesLENat k bs) 8 7
          have hmod : (b.toNat + 256 * packBytesLENat k bs) % 2 ^ 8 = b.toNat := by omega
          simpa [hmod] using hm.symm
        rw [htb, Nat.testBit_eq_decide_div_mod_eq]
        by_cases h : 128 ≤ b.toNat <;> simp [h] <;> omega
    | succ i =>
      cases bs with
      | nil => simp [packBytesLENat]
      | cons b bs =>
        simp only [packBytesLENat, List.getD_cons_succ]
        have hb : b.toNat < 256 := b.toBitVec.isLt
        have hidx : 8 * (i + 1) + 7 = (8 * i + 7) + 8 := by omega
        rw [hidx, Nat.testBit_add]
        have hdiv : (b.toNat + 256 * packBytesLENat k bs) / 2 ^ 8 = packBytesLENat k bs := by
          omega
        rw [hdiv]
        exact ih i (by omega) bs

private theorem sum_range_eight_mul (m : ℕ) (f : ℕ → ℕ) :
    ∑ j ∈ Finset.range (8 * m), f j =
      ∑ i ∈ Finset.range m, ∑ r ∈ Finset.range 8, f (8 * i + r) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_add, Nat.mul_one, Finset.sum_range_add, ih,
      Finset.sum_range_succ (f := fun i => ∑ r ∈ Finset.range 8, f (8 * i + r))]

/-- Exact termination-byte count via `POPCNT(~word & 0x8080808080808080)` used in Algorithm
`LEB128 Integer Skipping` (`main.tex:366`). -/
theorem popcount_not_and_msbMask8 (bs : List UInt8) :
    popcount (~~~(packBytesLE bs) &&& 0x8080808080808080#64) =
      ∑ i ∈ Finset.range 8, (decide ((bs.getD i 0).toNat < 128)).toNat := by
  rw [popcount_eq_sum_getLsbD]
  have hsum := sum_range_eight_mul 8
    (fun j => ((~~~(packBytesLE bs) &&& 0x8080808080808080#64).getLsbD j).toNat)
  change ∑ j ∈ Finset.range (8 * 8), _ = _
  rw [hsum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [Finset.sum_range_succ]
  have hlow :
      ∑ r ∈ Finset.range 7,
        ((~~~(packBytesLE bs) &&& 0x8080808080808080#64).getLsbD (8 * i + r)).toNat = 0 := by
    refine Finset.sum_eq_zero fun r hr => ?_
    rw [Finset.mem_range] at hr
    have hm : (0x8080808080808080#64).getLsbD (8 * i + r) = false := by
      interval_cases i <;> interval_cases r <;> decide
    simp [BitVec.getLsbD_and, hm]
  rw [hlow, Nat.zero_add]
  have hm7 : (0x8080808080808080#64).getLsbD (8 * i + 7) = true := by
    interval_cases i <;> decide
  have hlt : 8 * i + 7 < 64 := by omega
  rw [BitVec.getLsbD_and, hm7, Bool.and_true, BitVec.getLsbD_not]
  simp only [hlt, decide_true, Bool.true_and, BitVec.getLsbD, packBytesLE_toNat,
    getLsbD_packBytesLENat_byte_msb 8 i hi bs]
  generalize (bs.getD i 0).toNat = v
  by_cases h : v < 128
  · have hge : ¬(128 ≤ v) := by omega
    simp [h, hge]
  · have hge : 128 ≤ v := by omega
    simp [h, hge]

end Papers.arxiv_2403_06898

end
