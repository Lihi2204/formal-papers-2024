module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wonseok Choi, Jongmin Kim, Jung Ho Ahn,
   "Cheddar: A Swift Fully Homomorphic Encryption Library Designed for GPU Architectures",
   arXiv:2407.13055, https://arxiv.org/abs/2407.13055, DOI:
   https://doi.org/10.1145/3760250.3762223. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# 32-bit Signed Montgomery Reduction (SMR) and Lazy Reduction for BConv

This module formalizes Section 4.1--4.2 (Algorithm 2 and BConv lazy reduction) of
Wonseok Choi, Jongmin Kim, and Jung Ho Ahn,
*Cheddar: A Swift Fully Homomorphic Encryption Library Designed for GPU Architectures*
(`arXiv:2407.13055`, `main.tex`).

## Main definitions

* `Papers.arxiv_2407_13055.signedMod32`, `mullo32`, `mulhi32`, `smr32`:
  32-bit signed Montgomery reduction (Algorithm 2, `main.tex:606-618`).
* `Papers.arxiv_2407_13055.smr32Hw`: machine-word `Int64`/`Int32` implementation of Algorithm 2.
* `Papers.arxiv_2407_13055.adjustRange32`, `lazyBConvAcc`, `lazyBConvSmr`:
  SMR-based lazy reduction accumulator for BConv matrix multiplication (initial 8-product batch,
  repeated `±2^32 * p` range adjustment + 4-product batches, and final SMR; `main.tex:664-670`).

## Main results

* `Papers.arxiv_2407_13055.smr32_exact_eq`, `smr32_modEq`, `smr32_zmod_eq`, `smr32_bounds`:
  exact congruence `y ≡ x * 2^{-32} (mod q)` and strict output range `y ∈ (-q, q)` of Algorithm 2.
* `Papers.arxiv_2407_13055.smr32_montMul_closed`: closure of Montgomery-form multiplication
  in `(-q, q)` for `q < 2^31` (`main.tex:599`).
* `Papers.arxiv_2407_13055.smr32_upper_boundary_sharp`: sharpness of `x < q * 2^31` in Alg. 2.
* `Papers.arxiv_2407_13055.smr32Hw_toInt_eq_smr32`: bit-exact equivalence between the GPU
  `Int64`/`Int32` arithmetic and `smr32` with zero signed overflow.
* `Papers.arxiv_2407_13055.bconvLazyProduct_bounds`, `bconvLazy_eight_sum_bounds`,
  `bconvLazy_four_more_bounds`, `lazyBConvAcc_correct`, `lazyBConvSmr_correct`:
  64-bit signed non-overflow, range invariants, and exact modular correctness of lazy BConv.
* `Papers.arxiv_2407_13055.unsigned_vs_signed_product_width`: proof that unsigned Montgomery
  products span twice the interval width of signed centered products (`main.tex:670`).
-/

public section

namespace Papers.arxiv_2407_13055

/-! ### Algorithm 2: 32-bit Signed Montgomery Reduction (SMR) -/

/-- Centered 32-bit signed residue in `[-2^31, 2^31)` congruent to `a` modulo `2^32`. -/
def signedMod32 (a : ℤ) : ℤ :=
  (a + 2 ^ 31) % 2 ^ 32 - 2 ^ 31

/-- Lower 32 bits of a signed product in `[-2^31, 2^31)` (`mullo32`, `main.tex:614`). -/
def mullo32 (a b : ℤ) : ℤ :=
  signedMod32 (a * b)

/-- Upper 32 bits of a signed 64-bit product (`mulhi32`, `main.tex:615`), matching two's-complement
arithmetic right shift by 32 bits (`Int.ediv` by `2^32`). -/
def mulhi32 (a b : ℤ) : ℤ :=
  (a * b) / 2 ^ 32

/-- 32-bit signed Montgomery reduction (Algorithm 2, `main.tex:606-618`):
splits `x = x_hi * 2^32 + x_lo` with `x_lo ∈ [0, 2^32)`, computes
`z₁ = mullo32 x_lo m`, `z₂ = mulhi32 z₁ q`, and returns `x_hi - z₂`. -/
def smr32 (x q m : ℤ) : ℤ :=
  x / 2 ^ 32 - mulhi32 (mullo32 (x % 2 ^ 32) m) q

/-- Range of `signedMod32`: always in `[-2^31, 2^31)`. -/
theorem signedMod32_bounds (a : ℤ) : -2 ^ 31 ≤ signedMod32 a ∧ signedMod32 a < 2 ^ 31 := by
  have h1 : 0 ≤ (a + 2 ^ 31) % (2 ^ 32 : ℤ) := Int.emod_nonneg _ (by norm_num)
  have h2 : (a + 2 ^ 31) % (2 ^ 32 : ℤ) < 2 ^ 32 := Int.emod_lt_of_pos _ (by norm_num)
  simp only [signedMod32]
  constructor <;> linarith

/-- Congruence of `signedMod32`: `signedMod32 a ≡ a [ZMOD 2^32]`. -/
theorem signedMod32_modEq (a : ℤ) : signedMod32 a ≡ a [ZMOD 2 ^ 32] := by
  rw [Int.ModEq]
  have h : signedMod32 a = (a + 2 ^ 31) % 2 ^ 32 - 2 ^ 31 := rfl
  rw [h]
  have h1 : ((a + 2 ^ 31) % (2 ^ 32 : ℤ) - 2 ^ 31) % (2 ^ 32 : ℤ) =
      ((a + 2 ^ 31) - 2 ^ 31) % (2 ^ 32 : ℤ) := by
    rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
  rw [h1]
  simp

/-- Exact identity for `signedMod32` when `a` already lies in `[-2^31, 2^31)`. -/
theorem signedMod32_of_bounds {a : ℤ} (hlo : -2 ^ 31 ≤ a) (hhi : a < 2 ^ 31) :
    signedMod32 a = a := by
  simp only [signedMod32]
  have h0 : 0 ≤ a + 2 ^ 31 := by linarith
  have h1 : a + 2 ^ 31 < 2 ^ 32 := by linarith
  rw [Int.emod_eq_of_lt h0 h1]
  ring

/-- Range of `mullo32`: always in `[-2^31, 2^31)`. -/
theorem mullo32_bounds (a b : ℤ) : -2 ^ 31 ≤ mullo32 a b ∧ mullo32 a b < 2 ^ 31 :=
  signedMod32_bounds (a * b)

/-- Congruence of `mullo32`: `mullo32 a b ≡ a * b [ZMOD 2^32]`. -/
theorem mullo32_modEq (a b : ℤ) : mullo32 a b ≡ a * b [ZMOD 2 ^ 32] :=
  signedMod32_modEq (a * b)

/-- Exact Montgomery division identity for Algorithm 2 (`main.tex:613-616`):
whenever `q * m ≡ 1 [ZMOD 2^32]`, `smr32 x q m * 2^32 = x - mullo32 (x % 2^32) m * q`. -/
theorem smr32_exact_eq {x q m : ℤ} (hm : q * m ≡ 1 [ZMOD 2 ^ 32]) :
    smr32 x q m * 2 ^ 32 = x - mullo32 (x % 2 ^ 32) m * q := by
  set xlo : ℤ := x % 2 ^ 32
  set z₁ : ℤ := mullo32 xlo m
  have hx : 2 ^ 32 * (x / 2 ^ 32) + xlo = x := by omega
  have hz : 2 ^ 32 * ((z₁ * q) / 2 ^ 32) + (z₁ * q) % 2 ^ 32 = z₁ * q := by omega
  have hzmod : z₁ * q ≡ xlo [ZMOD 2 ^ 32] := by
    calc
      z₁ * q ≡ (xlo * m) * q [ZMOD 2 ^ 32] := (mullo32_modEq xlo m).mul_right q
      _ = xlo * (q * m) := by ring
      _ ≡ xlo * 1 [ZMOD 2 ^ 32] := hm.mul_left xlo
      _ = xlo := by ring
  have hrem : (z₁ * q) % 2 ^ 32 = xlo := by
    have h0 : 0 ≤ xlo := Int.emod_nonneg x (by norm_num)
    have h1 : xlo < 2 ^ 32 := Int.emod_lt_of_pos x (by norm_num)
    rw [Int.ModEq] at hzmod
    rw [hzmod, Int.emod_eq_of_lt h0 h1]
  rw [hrem] at hz
  have hdef : smr32 x q m = x / 2 ^ 32 - (z₁ * q) / 2 ^ 32 := rfl
  rw [hdef]
  linarith

/-- Modular correctness of Algorithm 2 (`main.tex:612`):
`smr32 x q m * 2^32 ≡ x [ZMOD q]`. -/
theorem smr32_modEq {x q m : ℤ} (hm : q * m ≡ 1 [ZMOD 2 ^ 32]) :
    smr32 x q m * 2 ^ 32 ≡ x [ZMOD q] := by
  rw [smr32_exact_eq hm]
  rw [Int.modEq_iff_dvd]
  exact ⟨mullo32 (x % 2 ^ 32) m, by ring⟩

/-- Modular correctness of Algorithm 2 in `ZMod q` for any odd natural modulus `q`:
`(smr32 x q m : ZMod q) = (x : ZMod q) * (2^32 : ZMod q)⁻¹` (`main.tex:612`). -/
theorem smr32_zmod_eq {x m : ℤ} {q : ℕ} (hq : Odd q) (hm : (q : ℤ) * m ≡ 1 [ZMOD 2 ^ 32]) :
    (smr32 x q m : ZMod q) = (x : ZMod q) * ((2 ^ 32 : ZMod q)⁻¹) := by
  have hcongr : ((smr32 x q m * 2 ^ 32 : ℤ) : ZMod q) = (x : ZMod q) :=
    (ZMod.intCast_eq_intCast_iff _ _ q).2 (smr32_modEq hm)
  have hcop : Nat.Coprime (2 ^ 32) q :=
    Nat.Coprime.pow_left 32 (Nat.coprime_two_left.2 hq)
  have hunit' : IsUnit (2 ^ 32 : ZMod q) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using (ZMod.isUnit_iff_coprime (2 ^ 32) q).2 hcop
  have hunit : (2 ^ 32 : ZMod q) * ((2 ^ 32 : ZMod q)⁻¹) = 1 :=
    ZMod.mul_inv_of_unit _ hunit'
  have hmul : (smr32 x q m : ZMod q) * (2 ^ 32 : ZMod q) = (x : ZMod q) := by
    simpa only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using hcongr
  calc
    (smr32 x q m : ZMod q)
        = (smr32 x q m : ZMod q) * ((2 ^ 32 : ZMod q) * ((2 ^ 32 : ZMod q)⁻¹)) := by
            rw [hunit, mul_one]
    _ = ((smr32 x q m : ZMod q) * (2 ^ 32 : ZMod q)) * ((2 ^ 32 : ZMod q)⁻¹) := by ring
    _ = (x : ZMod q) * ((2 ^ 32 : ZMod q)⁻¹) := by rw [hmul]

/-- Strict output range of Algorithm 2 (`main.tex:611-612`):
for `0 < q`, `x ∈ [-q * 2^31, q * 2^31)`, and `q * m ≡ 1 [ZMOD 2^32]`,
the reduced output satisfies `smr32 x q m ∈ (-q, q)`. -/
theorem smr32_bounds {x q m : ℤ} (hq : 0 < q) (hxlo : -q * 2 ^ 31 ≤ x) (hxhi : x < q * 2 ^ 31)
    (hm : q * m ≡ 1 [ZMOD 2 ^ 32]) :
    -q < smr32 x q m ∧ smr32 x q m < q := by
  have heq := smr32_exact_eq (x := x) hm
  obtain ⟨hzlo, hzhi⟩ := mullo32_bounds (x % 2 ^ 32) m
  have h1 : mullo32 (x % 2 ^ 32) m ≤ 2 ^ 31 - 1 := by omega
  have hmul_hi : mullo32 (x % 2 ^ 32) m * q ≤ (2 ^ 31 - 1) * q :=
    mul_le_mul_of_nonneg_right h1 hq.le
  have hmul_lo : (-2 ^ 31) * q ≤ mullo32 (x % 2 ^ 32) m * q :=
    mul_le_mul_of_nonneg_right hzlo hq.le
  constructor <;> linarith

/-- Closure of Montgomery multiplication under Algorithm 2 (`main.tex:599`):
for `0 < q < 2^31`, if `a, b ∈ (-q, q)` represent `x * 2^32` and `y * 2^32` modulo `q`,
then `smr32 (a * b) q m` lies in `(-q, q)` and represents `(x * y) * 2^32` modulo `q`. -/
theorem smr32_montMul_closed {a b q m : ℤ} (hqpos : 0 < q) (hqlt : q < 2 ^ 31)
    (ha : -q < a ∧ a < q) (hb : -q < b ∧ b < q) (hm : q * m ≡ 1 [ZMOD 2 ^ 32]) :
    (-q < smr32 (a * b) q m ∧ smr32 (a * b) q m < q) ∧
      smr32 (a * b) q m * 2 ^ 32 ≡ a * b [ZMOD q] := by
  have hab_abs : |a * b| < q * 2 ^ 31 := by
    have ha' : |a| < q := abs_lt.2 ha
    have hb' : |b| < 2 ^ 31 := by
      rw [abs_lt]
      constructor <;> linarith
    rw [abs_mul]
    calc
      |a| * |b| ≤ q * |b| := mul_le_mul_of_nonneg_right ha'.le (abs_nonneg b)
      _ < q * 2 ^ 31 := mul_lt_mul_of_pos_left hb' hqpos
  have hab := abs_lt.1 hab_abs
  exact ⟨smr32_bounds hqpos (by linarith) hab.2 hm, smr32_modEq hm⟩

/-- Sharpness of the strict upper bound `x < q * 2^31` in Algorithm 2 (`main.tex:611`):
for `q = 17` and `m = -252645135` (`17 * m = 1 - 2^32 ≡ 1 [ZMOD 2^32]`), taking `x = 17 * 2^31`
gives `mullo32 (x % 2^32) m = -2^31` and `smr32 x q m = 17 = q ∉ (-q, q)`. -/
theorem smr32_upper_boundary_sharp :
    let q : ℤ := 17
    let m : ℤ := -252645135
    let x : ℤ := q * 2 ^ 31
    0 < q ∧ q < 2 ^ 31 ∧ -2 ^ 31 ≤ m ∧ m < 2 ^ 31 ∧
      q * m ≡ 1 [ZMOD 2 ^ 32] ∧ smr32 x q m = q := by
  decide

/-! ### Bit-exact `Int64`/`Int32` machine-word implementation of Algorithm 2 -/

/-- Hardware-level `Int64`/`Int32` implementation of Algorithm 2 (`main.tex:613-616`) using
signed 32-bit wrap-around multiplication (`mullo32`) and signed 64-bit arithmetic right shift
by 32 (`mulhi32`). -/
def smr32Hw (x : Int64) (q m : Int32) : Int32 :=
  let xhi : Int32 := (x >>> 32).toInt32
  let xlo : Int32 := x.toInt32
  let z₁ : Int32 := xlo * m
  let z₂ : Int32 := ((z₁.toInt64 * q.toInt64) >>> 32).toInt32
  xhi - z₂

private theorem bmod32_eq_signedMod32 (a : ℤ) :
    a.bmod (2 ^ 32) = signedMod32 a := by
  simp only [Int.bmod_def, signedMod32]
  split_ifs <;> omega

private theorem int64_toInt_shiftRight32 (x : Int64) :
    (x >>> (32 : Int64)).toInt = x.toInt / 2 ^ 32 := by
  have hbv : (x >>> (32 : Int64)).toBitVec = x.toBitVec.sshiftRight 32 := rfl
  rw [← Int64.toInt_toBitVec, hbv, BitVec.toInt_sshiftRight, Int64.toInt_toBitVec,
    Int.shiftRight_eq_div_pow]
  norm_cast

private theorem int32_toInt_of_int64_toInt32 (x : Int64) :
    x.toInt32.toInt = signedMod32 x.toInt := by
  rw [Int64.toInt_toInt32, bmod32_eq_signedMod32]

private theorem int32_toInt_mul (a b : Int32) :
    (a * b).toInt = signedMod32 (a.toInt * b.toInt) := by
  rw [Int32.toInt_mul, bmod32_eq_signedMod32]

private theorem int32_toInt_sub_of_bounds {a b : Int32}
    (hlo : -2 ^ 31 ≤ a.toInt - b.toInt) (hhi : a.toInt - b.toInt < 2 ^ 31) :
    (a - b).toInt = a.toInt - b.toInt := by
  rw [Int32.toInt_sub, Int.bmod_def]
  split_ifs <;> omega

private theorem int64_toInt_mul_of_bounds {a b : Int64}
    (hlo : -2 ^ 63 ≤ a.toInt * b.toInt) (hhi : a.toInt * b.toInt < 2 ^ 63) :
    (a * b).toInt = a.toInt * b.toInt := by
  rw [Int64.toInt_mul, Int.bmod_def]
  split_ifs <;> omega

/-- Bit-exact equivalence between the GPU `Int64`/`Int32` implementation `smr32Hw` and the
exact integer specification `smr32` (Algorithm 2, `main.tex:606-618`), proving zero signed
32-bit or 64-bit overflow under Algorithm 2's preconditions. -/
theorem smr32Hw_toInt_eq_smr32 {x : Int64} {q m : Int32}
    (hqpos : 0 < q.toInt) (hqlt : q.toInt < 2 ^ 31)
    (hxlo : -q.toInt * 2 ^ 31 ≤ x.toInt) (hxhi : x.toInt < q.toInt * 2 ^ 31)
    (hm : q.toInt * m.toInt ≡ 1 [ZMOD 2 ^ 32]) :
    (smr32Hw x q m).toInt = smr32 x.toInt q.toInt m.toInt := by
  have hxhi_bounds : -2 ^ 31 ≤ x.toInt / 2 ^ 32 ∧ x.toInt / 2 ^ 32 < 2 ^ 31 := by
    have hqle : q.toInt ≤ 2 ^ 31 - 1 := by omega
    have h1 : -(2 ^ 31 - 1) * 2 ^ 31 ≤ x.toInt := by nlinarith
    have h2 : x.toInt < (2 ^ 31 - 1) * 2 ^ 31 := by nlinarith
    omega
  have hxhi_eq : ((x >>> (32 : Int64)).toInt32).toInt = x.toInt / 2 ^ 32 := by
    rw [int32_toInt_of_int64_toInt32, int64_toInt_shiftRight32]
    exact signedMod32_of_bounds hxhi_bounds.1 hxhi_bounds.2
  have hz1_eq : (x.toInt32 * m).toInt = mullo32 (x.toInt % 2 ^ 32) m.toInt := by
    rw [int32_toInt_mul, int32_toInt_of_int64_toInt32]
    have hcong : signedMod32 x.toInt * m.toInt ≡ (x.toInt % 2 ^ 32) * m.toInt [ZMOD 2 ^ 32] := by
      have h1 : signedMod32 x.toInt ≡ x.toInt [ZMOD 2 ^ 32] := signedMod32_modEq x.toInt
      have h2 : x.toInt ≡ x.toInt % 2 ^ 32 [ZMOD 2 ^ 32] := (Int.mod_modEq x.toInt (2 ^ 32)).symm
      exact (h1.trans h2).mul_right m.toInt
    have hcong' :
        (signedMod32 x.toInt * m.toInt + 2 ^ 31) % 2 ^ 32 =
          ((x.toInt % 2 ^ 32) * m.toInt + 2 ^ 31) % 2 ^ 32 :=
      hcong.add_right (2 ^ 31)
    unfold mullo32
    change (signedMod32 x.toInt * m.toInt + 2 ^ 31) % 2 ^ 32 - 2 ^ 31 =
      ((x.toInt % 2 ^ 32) * m.toInt + 2 ^ 31) % 2 ^ 32 - 2 ^ 31
    rw [hcong']
  set z₁ : Int32 := x.toInt32 * m
  have hz1_b : -2 ^ 31 ≤ z₁.toInt ∧ z₁.toInt < 2 ^ 31 := by
    rw [hz1_eq]
    exact mullo32_bounds _ _
  have hprod_b : -2 ^ 63 ≤ z₁.toInt64.toInt * q.toInt64.toInt ∧
      z₁.toInt64.toInt * q.toInt64.toInt < 2 ^ 63 := by
    simp only [Int32.toInt_toInt64]
    constructor <;> nlinarith
  have hmul64 : (z₁.toInt64 * q.toInt64).toInt = z₁.toInt * q.toInt := by
    rw [int64_toInt_mul_of_bounds hprod_b.1 hprod_b.2]
    simp only [Int32.toInt_toInt64]
  have hz2_b : -2 ^ 31 ≤ (z₁.toInt * q.toInt) / 2 ^ 32 ∧
      (z₁.toInt * q.toInt) / 2 ^ 32 < 2 ^ 31 := by
    have hlo' : -(2 ^ 31 : ℤ) * 2 ^ 31 ≤ z₁.toInt * q.toInt := by nlinarith
    have hhi' : z₁.toInt * q.toInt < (2 ^ 31 : ℤ) * 2 ^ 31 := by nlinarith
    omega
  have hz2_eq : (((z₁.toInt64 * q.toInt64) >>> (32 : Int64)).toInt32).toInt =
      mulhi32 (mullo32 (x.toInt % 2 ^ 32) m.toInt) q.toInt := by
    rw [int32_toInt_of_int64_toInt32, int64_toInt_shiftRight32, hmul64,
      signedMod32_of_bounds hz2_b.1 hz2_b.2, hz1_eq]
    rfl
  have hsmr_b := smr32_bounds hqpos hxlo hxhi hm
  have hsub_b : -2 ^ 31 ≤ ((x >>> (32 : Int64)).toInt32).toInt -
        (((z₁.toInt64 * q.toInt64) >>> (32 : Int64)).toInt32).toInt ∧
      ((x >>> (32 : Int64)).toInt32).toInt -
        (((z₁.toInt64 * q.toInt64) >>> (32 : Int64)).toInt32).toInt < 2 ^ 31 := by
    rw [hxhi_eq, hz2_eq]
    change -2 ^ 31 ≤ smr32 x.toInt q.toInt m.toInt ∧ smr32 x.toInt q.toInt m.toInt < 2 ^ 31
    constructor <;> linarith
  simp only [smr32Hw]
  rw [int32_toInt_sub_of_bounds hsub_b.1 hsub_b.2, hxhi_eq, hz2_eq]
  rfl

/-! ### Section 4.2: SMR-based Lazy Reduction for BConv Matrix Multiplication -/

/-- Single centered BConv product range bound (`main.tex:665`):
if `0 < q < 2^31`, `0 < p < 2^31`, `temp[j] ∈ (-q/2, q/2)`, and `c ∈ (-p/2, p/2)`,
then `temp[j] * c ∈ (-2^29 * p, 2^29 * p) ⊆ (-2^60, 2^60)`. -/
theorem bconvLazyProduct_bounds {q p t c : ℤ} (hqlt : q < 2 ^ 31)
    (hppos : 0 < p) (hplt : p < 2 ^ 31)
    (ht : 2 * |t| < q) (hc : 2 * |c| < p) :
    |t * c| < 2 ^ 29 * p ∧ |t * c| < 2 ^ 60 := by
  have ht30 : |t| < 2 ^ 30 := by omega
  have h1 : |t * c| < 2 ^ 29 * p := by
    rw [abs_mul]
    have h0t : 0 ≤ |t| := abs_nonneg t
    have h0c : 0 ≤ |c| := abs_nonneg c
    have h2 : 2 * (|t| * |c|) < 2 ^ 30 * p := by nlinarith
    linarith
  exact ⟨h1, by nlinarith⟩

/-- Accumulating up to 8 centered BConv products (`main.tex:666`):
any list of at most 8 terms strictly in `(-2^29 * p, 2^29 * p)` sums strictly inside
`(-2^32 * p, 2^32 * p) ⊆ (-2^63, 2^63)` (no signed 64-bit integer overflow). -/
theorem bconvLazy_eight_sum_bounds {p : ℤ} (hppos : 0 < p) (hplt : p < 2 ^ 31)
    {terms : List ℤ} (hlen : terms.length ≤ 8) (hmem : ∀ x ∈ terms, |x| < 2 ^ 29 * p) :
    |terms.sum| < 2 ^ 32 * p ∧ |terms.sum| < 2 ^ 63 := by
  have hsum : ∀ (l : List ℤ), (∀ x ∈ l, |x| < 2 ^ 29 * p) →
      |l.sum| ≤ (l.length : ℤ) * (2 ^ 29 * p) ∧
        (l ≠ [] → |l.sum| < (l.length : ℤ) * (2 ^ 29 * p)) := by
    intro l
    induction l with
    | nil =>
      intro _
      simp
    | cons a tl ih =>
      intro h
      have ha : |a| < 2 ^ 29 * p := h a (by simp)
      have htl := ih fun x hx ↦ h x (by simp [hx])
      have htri : |a + tl.sum| ≤ |a| + |tl.sum| := abs_add_le a tl.sum
      simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have hlt : |a + tl.sum| < ((tl.length : ℤ) + 1) * (2 ^ 29 * p) := by linarith [htl.1]
      exact ⟨hlt.le, fun _ ↦ hlt⟩
  have h1 : |terms.sum| < 2 ^ 32 * p := by
    rcases terms with _ | ⟨a, tl⟩
    · simp only [List.sum_nil, abs_zero]
      linarith
    · have hlt := (hsum (a :: tl) hmem).2 (List.cons_ne_nil a tl)
      have hlen' : ((a :: tl).length : ℤ) ≤ 8 := by exact_mod_cast hlen
      nlinarith
  exact ⟨h1, by nlinarith⟩

/-- Range adjustment step for lazy BConv (`main.tex:667`):
adds or subtracts `2^32 * p` to bring an accumulator in `(-2^32 * p, 2^32 * p)` into
the SMR input interval `[-2^31 * p, 2^31 * p)`. -/
def adjustRange32 (p s : ℤ) : ℤ :=
  if 2 ^ 31 * p ≤ s then
    s - 2 ^ 32 * p
  else if s < -2 ^ 31 * p then
    s + 2 ^ 32 * p
  else
    s

/-- `adjustRange32` preserves congruence modulo `2^32 * p` (and hence modulo `p`). -/
theorem adjustRange32_modEq (p s : ℤ) :
    adjustRange32 p s ≡ s [ZMOD 2 ^ 32 * p] := by
  simp only [adjustRange32]
  split_ifs
  · rw [Int.modEq_iff_dvd]
    exact ⟨1, by ring⟩
  · rw [Int.modEq_iff_dvd]
    exact ⟨-1, by ring⟩
  · rfl

/-- `adjustRange32` maps `(-2^32 * p, 2^32 * p)` into `[-2^31 * p, 2^31 * p)`. -/
theorem adjustRange32_bounds {p s : ℤ} (hlo : -2 ^ 32 * p < s) (hhi : s < 2 ^ 32 * p) :
    -2 ^ 31 * p ≤ adjustRange32 p s ∧ adjustRange32 p s < 2 ^ 31 * p := by
  simp only [adjustRange32]
  split_ifs <;> constructor <;> linarith

/-- Adding up to 4 more centered products to an adjusted accumulator in `[-2^31 * p, 2^31 * p)`
stays strictly inside `(-2^32 * p, 2^32 * p) ⊆ (-2^63, 2^63)` (`main.tex:667`). -/
theorem bconvLazy_four_more_bounds {p acc : ℤ} (hppos : 0 < p) (hplt : p < 2 ^ 31)
    (hacc : -2 ^ 31 * p ≤ acc ∧ acc < 2 ^ 31 * p)
    {chunk : List ℤ} (hlen : chunk.length ≤ 4) (hmem : ∀ x ∈ chunk, |x| < 2 ^ 29 * p) :
    |acc + chunk.sum| < 2 ^ 32 * p ∧ |acc + chunk.sum| < 2 ^ 63 := by
  have hsum : ∀ (l : List ℤ), (∀ x ∈ l, |x| < 2 ^ 29 * p) →
      |l.sum| ≤ (l.length : ℤ) * (2 ^ 29 * p) ∧
        (l ≠ [] → |l.sum| < (l.length : ℤ) * (2 ^ 29 * p)) := by
    intro l
    induction l with
    | nil =>
      intro _
      simp
    | cons a tl ih =>
      intro h
      have ha : |a| < 2 ^ 29 * p := h a (by simp)
      have htl := ih fun x hx ↦ h x (by simp [hx])
      have htri : |a + tl.sum| ≤ |a| + |tl.sum| := abs_add_le a tl.sum
      simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have hlt : |a + tl.sum| < ((tl.length : ℤ) + 1) * (2 ^ 29 * p) := by linarith [htl.1]
      exact ⟨hlt.le, fun _ ↦ hlt⟩
  have h1 : |acc + chunk.sum| < 2 ^ 32 * p := by
    rw [abs_lt]
    rcases chunk with _ | ⟨a, tl⟩
    · simp only [List.sum_nil, add_zero]
      constructor <;> linarith
    · have hlt := (hsum (a :: tl) hmem).2 (List.cons_ne_nil a tl)
      have hlen' : ((a :: tl).length : ℤ) ≤ 4 := by exact_mod_cast hlen
      have hchunk : |((a :: tl).sum)| < 2 ^ 31 * p := by nlinarith
      have hcb := abs_lt.1 hchunk
      constructor <;> linarith
  exact ⟨h1, by nlinarith⟩

/-- Helper loop for `lazyBConvAcc`: repeatedly applies `adjustRange32` and accumulates 4 terms. -/
def lazyBConvLoop (p acc : ℤ) : List ℤ → ℤ
  | [] => adjustRange32 p acc
  | a :: tl =>
    let rest := a :: tl
    lazyBConvLoop p (adjustRange32 p acc + (rest.take 4).sum) (rest.drop 4)
termination_by l => l.length

/-- Full SMR-based lazy BConv accumulator (`main.tex:666-668`):
sums the first 8 products, then repeatedly adjusts the range by `±2^32 * p` and adds 4 products,
finishing with a final range adjustment into `[-2^31 * p, 2^31 * p)`. -/
def lazyBConvAcc (p : ℤ) (terms : List ℤ) : ℤ :=
  lazyBConvLoop p (terms.take 8).sum (terms.drop 8)

private theorem lazyBConvLoop_correct (p : ℤ) (hppos : 0 < p) (hplt : p < 2 ^ 31) :
    ∀ (l : List ℤ) (acc : ℤ),
      |acc| < 2 ^ 32 * p →
      (∀ x ∈ l, |x| < 2 ^ 29 * p) →
      lazyBConvLoop p acc l ≡ acc + l.sum [ZMOD 2 ^ 32 * p] ∧
        (-2 ^ 31 * p ≤ lazyBConvLoop p acc l ∧ lazyBConvLoop p acc l < 2 ^ 31 * p) := by
  intro l
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | ind n ih =>
    intro acc hacc hmem
    cases l with
    | nil =>
      rw [lazyBConvLoop]
      have habs := abs_lt.1 hacc
      exact ⟨by simpa using adjustRange32_modEq p acc,
        adjustRange32_bounds (by linarith) habs.2⟩
    | cons a tl =>
      let rest := a :: tl
      have hdrop_len : (rest.drop 4).length < n := by
        simp only [rest, List.length_drop, List.length_cons] at hn ⊢
        omega
      have habs := abs_lt.1 hacc
      have hadj := adjustRange32_bounds (by linarith) habs.2
      have htake_len : (rest.take 4).length ≤ 4 := by
        simp [List.length_take]
      have htake_mem : ∀ x ∈ rest.take 4, |x| < 2 ^ 29 * p := fun x hx ↦
        hmem x (List.mem_of_mem_take hx)
      have hdrop_mem : ∀ x ∈ rest.drop 4, |x| < 2 ^ 29 * p := fun x hx ↦
        hmem x (List.mem_of_mem_drop hx)
      have hnext_abs := (bconvLazy_four_more_bounds hppos hplt hadj htake_len htake_mem).1
      have hrec := ih (rest.drop 4).length hdrop_len (rest.drop 4) rfl
        (adjustRange32 p acc + (rest.take 4).sum) hnext_abs hdrop_mem
      have hstep : lazyBConvLoop p acc (a :: tl) =
          lazyBConvLoop p (adjustRange32 p acc + (rest.take 4).sum) (rest.drop 4) := by
        rw [lazyBConvLoop]
      rw [hstep]
      refine ⟨?_, hrec.2⟩
      have hsplit : (rest.take 4).sum + (rest.drop 4).sum = rest.sum := by
        rw [← List.sum_append, List.take_append_drop]
      calc
        lazyBConvLoop p (adjustRange32 p acc + (rest.take 4).sum) (rest.drop 4)
            ≡ (adjustRange32 p acc + (rest.take 4).sum) + (rest.drop 4).sum [ZMOD 2 ^ 32 * p] :=
            hrec.1
        _ = adjustRange32 p acc + ((rest.take 4).sum + (rest.drop 4).sum) := by ring
        _ = adjustRange32 p acc + rest.sum := by rw [hsplit]
        _ ≡ acc + rest.sum [ZMOD 2 ^ 32 * p] := (adjustRange32_modEq p acc).add_right rest.sum

/-- Correctness of `lazyBConvAcc` (`main.tex:665-669`):
for `0 < p < 2^31` and any list of centered BConv products strictly in `(-2^29 * p, 2^29 * p)`,
the lazy accumulator is congruent to `terms.sum` modulo `2^32 * p` (hence modulo `p`) and lands
in the exact SMR input range `[-2^31 * p, 2^31 * p)`. -/
theorem lazyBConvAcc_correct {p : ℤ} (hppos : 0 < p) (hplt : p < 2 ^ 31)
    (terms : List ℤ) (hmem : ∀ x ∈ terms, |x| < 2 ^ 29 * p) :
    lazyBConvAcc p terms ≡ terms.sum [ZMOD 2 ^ 32 * p] ∧
      (-2 ^ 31 * p ≤ lazyBConvAcc p terms ∧ lazyBConvAcc p terms < 2 ^ 31 * p) := by
  unfold lazyBConvAcc
  have htake_len : (terms.take 8).length ≤ 8 := by simp [List.length_take]
  have htake_mem : ∀ x ∈ terms.take 8, |x| < 2 ^ 29 * p := fun x hx ↦
    hmem x (List.mem_of_mem_take hx)
  have hdrop_mem : ∀ x ∈ terms.drop 8, |x| < 2 ^ 29 * p := fun x hx ↦
    hmem x (List.mem_of_mem_drop hx)
  have hinit := (bconvLazy_eight_sum_bounds hppos hplt htake_len htake_mem).1
  have hloop := lazyBConvLoop_correct p hppos hplt (terms.drop 8) (terms.take 8).sum hinit hdrop_mem
  have hsplit : (terms.take 8).sum + (terms.drop 8).sum = terms.sum := by
    rw [← List.sum_append, List.take_append_drop]
  rw [hsplit] at hloop
  exact hloop

/-- Composing `lazyBConvAcc` with Algorithm 2 (`smr32`) (`main.tex:669`). -/
def lazyBConvSmr (p m : ℤ) (terms : List ℤ) : ℤ :=
  smr32 (lazyBConvAcc p terms) p m

/-- End-to-end correctness of lazy BConv followed by SMR (`main.tex:665-669`):
returns a value strictly in `(-p, p)` congruent to `terms.sum * 2^{-32}` modulo `p`.
When each term is pre-multiplied by `2^32` (Montgomery-form BConv matrix, `main.tex:784`),
the factor `2^32` cancels identically. -/
theorem lazyBConvSmr_correct {p m : ℤ} (hppos : 0 < p) (hplt : p < 2 ^ 31)
    (hm : p * m ≡ 1 [ZMOD 2 ^ 32])
    (terms : List ℤ) (hmem : ∀ x ∈ terms, |x| < 2 ^ 29 * p) :
    (-p < lazyBConvSmr p m terms ∧ lazyBConvSmr p m terms < p) ∧
      lazyBConvSmr p m terms * 2 ^ 32 ≡ terms.sum [ZMOD p] := by
  obtain ⟨hmod, hlo, hhi⟩ := lazyBConvAcc_correct hppos hplt terms hmem
  have hbounds := smr32_bounds hppos (by linarith) (by linarith) hm
  have hsmr := smr32_modEq (x := lazyBConvAcc p terms) hm
  have hmodp : lazyBConvAcc p terms ≡ terms.sum [ZMOD p] :=
    Int.ModEq.of_mul_left (2 ^ 32) hmod
  exact ⟨hbounds, hsmr.trans hmodp⟩

/-- Comparison with unsigned Montgomery reduction (`main.tex:670`):
for unsigned operands in `[0, 2^31)` and `[0, p)`, the product interval `[0, 2^31 * p)` has width
`2^31 * p`, which is exactly twice the width `2^30 * p` of the signed centered product interval
`(-2^29 * p, 2^29 * p)` (requiring twice as many range adjustments). -/
theorem unsigned_vs_signed_product_width (p : ℤ) :
    (2 ^ 31 * p - 0) = 2 * (2 ^ 29 * p - (-2 ^ 29 * p)) := by
  ring

end Papers.arxiv_2407_13055
