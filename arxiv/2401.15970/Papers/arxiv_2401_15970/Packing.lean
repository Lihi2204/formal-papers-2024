module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianshi Xu, Meng Li, Runsheng Wang,
   "HEQuant: Marrying Homomorphic Encryption and Quantization for Communication-Efficient
   Private Inference", arXiv:2401.15970, https://arxiv.org/abs/2401.15970. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2401_15970.Defs
public import Papers.arxiv_2401_15970.Protocol
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# HEQuant: Intra-Coefficient Packing and Accumulation Bit-Width Reduction

Formalizes Section 4.2 of `arXiv:2401.15970` (`main.tex:604-782`):
- **Within-Channel Packing** (`main.tex:661-666`): packs two activations in the same channel into
  one coefficient `x₀ + 2^s * x₁` modulo `2^(2s)`, yielding simultaneous recovery of two outputs
  for `1 × 1` convolutions (both scalar and full negacyclic polynomial-ring Conv2D) and proving
  the structural kernel-size-1 obstruction (`Table 3`, `main.tex:693`, `main.tex:709`).
- **Cross-Channel Packing** (`main.tex:671-676`): packs pairs of channel activations as
  `x₀ + 2^s * x₁` and weights in reversed slot order as `w₁ + 2^s * w₀` modulo `2^(2s)`, proving
  exact upper-half recovery for arbitrary `Rh × Rw` convolutions in `ZMod (2^(2s))[X] / (X^N + 1)`
  as well as signed-integer borrow/bias recovery.
- **Accumulation Bit-Width Reduction** (`main.tex:753-771`): proves the Strategy 1 worst-case
  bound `b_w + b_x + ⌈log₂ e⌉`, the Strategy 2 `ℓ₁`-weight bound `b_x + ⌈log₂ ‖w‖₁⌉`, and that
  Strategy 2 always improves upon Strategy 1, then links both directly to zero-overflow packing.
-/

public section

namespace Papers.arxiv_2401_15970

open Polynomial

/-! ### Packing Definitions -/

/-- Within-Channel intra-coefficient packing of two activations `x₀, x₁` with slot width `s`
(`main.tex:640-666`): `x₀ + 2^s * x₁`. -/
def packWithin {R : Type*} [Semiring R] (s : ℕ) (x₀ x₁ : R) : R :=
  x₀ + (2 : R) ^ s * x₁

/-- Cross-Channel intra-coefficient input packing of two channel activations `x₀, x₁` with slot
width `s` (`main.tex:671-676`): `x₀ + 2^s * x₁`. -/
def packCrossInput {R : Type*} [Semiring R] (s : ℕ) (x₀ x₁ : R) : R :=
  x₀ + (2 : R) ^ s * x₁

/-- Cross-Channel intra-coefficient weight packing in reversed slot order for weights `w₀, w₁`
with slot width `s` (`main.tex:673-676`): `w₁ + 2^s * w₀`. -/
def packCrossWeight {R : Type*} [Semiring R] (s : ℕ) (w₀ w₁ : R) : R :=
  w₁ + (2 : R) ^ s * w₀

/-- Lower `s`-bit extraction (`val mod 2^s`) from a `ZMod (2 ^ (2 * s))` coefficient. -/
def unpackLow (s : ℕ) (z : ZMod (2 ^ (2 * s))) : ℕ :=
  z.val % 2 ^ s

/-- Upper `s`-bit extraction (`val / 2^s`, right-shift by `s`) from `ZMod (2 ^ (2 * s))`. -/
def unpackHigh (s : ℕ) (z : ZMod (2 ^ (2 * s))) : ℕ :=
  z.val / 2 ^ s

/-- Algebraic formula for `packWithin`. -/
theorem packWithin_eq_add_mul {R : Type*} [Semiring R] (s : ℕ) (x₀ x₁ : R) :
    packWithin s x₀ x₁ = x₀ + (2 : R) ^ s * x₁ := by rfl

/-- Algebraic formula for `packCrossInput`. -/
theorem packCrossInput_eq_add_mul {R : Type*} [Semiring R] (s : ℕ) (x₀ x₁ : R) :
    packCrossInput s x₀ x₁ = x₀ + (2 : R) ^ s * x₁ := by rfl

/-- Algebraic formula for `packCrossWeight`. -/
theorem packCrossWeight_eq_add_mul {R : Type*} [Semiring R] (s : ℕ) (w₀ w₁ : R) :
    packCrossWeight s w₀ w₁ = w₁ + (2 : R) ^ s * w₀ := by rfl

/-- Remainder characterization of `unpackLow`. -/
theorem unpackLow_eq_mod (s : ℕ) (z : ZMod (2 ^ (2 * s))) :
    unpackLow s z = z.val % 2 ^ s := by rfl

/-- Quotient characterization of `unpackHigh`. -/
theorem unpackHigh_eq_div (s : ℕ) (z : ZMod (2 ^ (2 * s))) :
    unpackHigh s z = z.val / 2 ^ s := by rfl

/-- Strategy 1 accumulation bit width (`main.tex:758`): `b_w + b_x + ⌈log₂ e⌉`. -/
noncomputable def accumBitsStrategy1 (bx bw e : ℕ) : ℕ :=
  bw + bx + ⌈Real.logb 2 (e : ℝ)⌉₊

/-- Strategy 2 accumulation bit width (`main.tex:770`): `b_x + ⌈log₂ ‖w‖₁⌉`. -/
noncomputable def accumBitsStrategy2 {ι : Type*} [Fintype ι] (bx : ℕ) (w : ι → ℝ) : ℕ :=
  bx + ⌈Real.logb 2 (∑ i : ι, |w i|)⌉₊

/-! ### Core Modular Arithmetic for `2^s`-Radix Packing -/

private theorem two_pow_mul_two_pow_zmod (s : ℕ) :
    ((2 : ZMod (2 ^ (2 * s))) ^ s) * ((2 : ZMod (2 ^ (2 * s))) ^ s) = 0 := by
  have h1 : (2 : ZMod (2 ^ (2 * s))) ^ s * (2 : ZMod (2 ^ (2 * s))) ^ s =
      (2 : ZMod (2 ^ (2 * s))) ^ (2 * s) := by
    rw [← pow_add, two_mul]
  rw [h1]
  have hcast : ((2 ^ (2 * s) : ℕ) : ZMod (2 ^ (2 * s))) = 0 := ZMod.natCast_self _
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcast

private theorem val_pack_nat (s a b : ℕ) (ha : a < 2 ^ s) (hb : b < 2 ^ s) :
    ((a : ZMod (2 ^ (2 * s))) + (2 : ZMod (2 ^ (2 * s))) ^ s * (b : ZMod (2 ^ (2 * s)))).val =
      a + 2 ^ s * b := by
  have hlt : a + 2 ^ s * b < 2 ^ (2 * s) := by
    have hpow : 2 ^ (2 * s) = 2 ^ s * 2 ^ s := by rw [two_mul, pow_add]
    rw [hpow]
    calc a + 2 ^ s * b < 2 ^ s + 2 ^ s * b := Nat.add_lt_add_right ha _
      _ = 2 ^ s * (b + 1) := by ring
      _ ≤ 2 ^ s * 2 ^ s := Nat.mul_le_mul_left _ hb
  have heq : (a : ZMod (2 ^ (2 * s))) +
      (2 : ZMod (2 ^ (2 * s))) ^ s * (b : ZMod (2 ^ (2 * s))) =
      ((a + 2 ^ s * b : ℕ) : ZMod (2 ^ (2 * s))) := by
    push_cast
    rfl
  rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

/-- Exact lower-slot extraction from `a + 2^s * b (mod 2^(2s))` when `a, b < 2^s`. -/
theorem unpackLow_add_mul_pow (s a b : ℕ) (ha : a < 2 ^ s) (hb : b < 2 ^ s) :
    unpackLow s ((a : ZMod (2 ^ (2 * s))) +
      (2 : ZMod (2 ^ (2 * s))) ^ s * (b : ZMod (2 ^ (2 * s)))) = a := by
  rw [unpackLow, val_pack_nat s a b ha hb, Nat.mul_comm, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt ha]

/-- Exact upper-slot extraction from `a + 2^s * b (mod 2^(2s))` when `a, b < 2^s`. -/
theorem unpackHigh_add_mul_pow (s a b : ℕ) (ha : a < 2 ^ s) (hb : b < 2 ^ s) :
    unpackHigh s ((a : ZMod (2 ^ (2 * s))) +
      (2 : ZMod (2 ^ (2 * s))) ^ s * (b : ZMod (2 ^ (2 * s)))) = b := by
  rw [unpackHigh, val_pack_nat s a b ha hb, Nat.mul_comm (2 ^ s) b,
    Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt ha, zero_add]

/-! ### Within-Channel Packing (Section 4.2, `main.tex:661-666`) -/

/-- Linearity of Within-Channel packing under weighted summation over any commutative semiring:
`∑ i, packWithin s (x₀ i) (x₁ i) * w i = (∑ i, x₀ i * w i) + 2^s * (∑ i, x₁ i * w i)`. -/
theorem withinChannel_sum_eq {R : Type*} [CommSemiring R] {ι : Type*} [Fintype ι]
    (s : ℕ) (x₀ x₁ w : ι → R) :
    ∑ i : ι, packWithin s (x₀ i) (x₁ i) * w i =
      (∑ i : ι, x₀ i * w i) + (2 : R) ^ s * (∑ i : ι, x₁ i * w i) := by
  simp only [packWithin, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Exact simultaneous recovery of both output activations under Within-Channel packing
(`main.tex:661-666`): provided both accumulated outputs lie below `2^s`, `unpackLow` and
`unpackHigh` recover `∑ i, x₀ i * w i` and `∑ i, x₁ i * w i` from a single `ZMod (2^(2s))`
coefficient. -/
theorem withinChannel_exact_recovery {ι : Type*} [Fintype ι] (s : ℕ) (x₀ x₁ w : ι → ℕ)
    (h₀ : ∑ i : ι, x₀ i * w i < 2 ^ s) (h₁ : ∑ i : ι, x₁ i * w i < 2 ^ s) :
    let z : ZMod (2 ^ (2 * s)) :=
      ∑ i : ι, packWithin s (x₀ i : ZMod (2 ^ (2 * s))) (x₁ i : ZMod (2 ^ (2 * s))) *
        (w i : ZMod (2 ^ (2 * s)))
    unpackLow s z = ∑ i : ι, x₀ i * w i ∧ unpackHigh s z = ∑ i : ι, x₁ i * w i := by
  dsimp only
  have hsum :
      (∑ i : ι, packWithin s (x₀ i : ZMod (2 ^ (2 * s))) (x₁ i : ZMod (2 ^ (2 * s))) *
        (w i : ZMod (2 ^ (2 * s)))) =
      ((∑ i : ι, x₀ i * w i : ℕ) : ZMod (2 ^ (2 * s))) +
        (2 : ZMod (2 ^ (2 * s))) ^ s * ((∑ i : ι, x₁ i * w i : ℕ) : ZMod (2 ^ (2 * s))) := by
    rw [withinChannel_sum_eq]
    push_cast
    rfl
  rw [hsum]
  exact ⟨unpackLow_add_mul_pow s _ _ h₀ h₁, unpackHigh_add_mul_pow s _ _ h₀ h₁⟩

/-- Full negacyclic polynomial-ring Within-Channel Packing for `1 × 1` Conv2D (`main.tex:661-666`,
Table 3): packing adjacent spatial activations `(h, 2u)` and `(h, 2u + 1)` into one coefficient
halves the polynomial degree requirement from `C * H * (2W') ≤ N` to `C * H * W' ≤ N` and
recovers BOTH outputs from a single coefficient of the negacyclic product modulo `X^N + 1`. -/
theorem withinChannel_negacyclic_conv1x1 {N C H W' : ℕ} (s : ℕ)
    (x : Fin C → Fin H → Fin (2 * W') → ℕ) (w : Fin C → Fin 1 → Fin 1 → ℕ)
    (hC : 0 < C) (h : ℕ) (u : ℕ) (hh : h + 1 ≤ H) (hu : u + 1 ≤ W')
    (hfit : C * (H * W') ≤ N)
    (h₀ : conv2D x w h (2 * u) hh (by omega) < 2 ^ s)
    (h₁ : conv2D x w h (2 * u + 1) hh (by omega) < 2 ^ s) :
    let xPack : Fin C → Fin H → Fin W' → ZMod (2 ^ (2 * s)) :=
      fun c r col ↦ packWithin s
        (x c r ⟨2 * col.1, by omega⟩ : ZMod (2 ^ (2 * s)))
        (x c r ⟨2 * col.1 + 1, by omega⟩ : ZMod (2 ^ (2 * s)))
    let wCast : Fin C → Fin 1 → Fin 1 → ZMod (2 ^ (2 * s)) :=
      fun c r col ↦ (w c r col : ZMod (2 ^ (2 * s)))
    let z := ((encodeConvInput xPack * encodeConvFilter H W' wCast) %ₘ (X ^ N + 1)).coeff
      (convOutputIndex C H W' 1 1 h u)
    unpackLow s z = conv2D x w h (2 * u) hh (by omega) ∧
      unpackHigh s z = conv2D x w h (2 * u + 1) hh (by omega) := by
  dsimp only
  rw [coeff_negacyclic_conv2D _ _ h u hC Nat.one_pos Nat.one_pos hh hu hfit]
  simp only [conv2D_one_one]
  exact withinChannel_exact_recovery s
    (fun c ↦ x c ⟨h, by omega⟩ ⟨2 * u, by omega⟩)
    (fun c ↦ x c ⟨h, by omega⟩ ⟨2 * u + 1, by omega⟩)
    (fun c ↦ w c 0 0)
    (by simpa only [conv2D_one_one] using h₀)
    (by simpa only [conv2D_one_one] using h₁)

/-- Kernel-size-1 limitation of Within-Channel packing (Table 3, `main.tex:693`, `main.tex:709`):
multiplying `packWithin s x₀ x₁` by any single scalar weight `w̃` yields a lower `s`-bit slot
independent of `x₁`. Hence for any nonzero second kernel tap `0 < w₁`, no single weight `w̃` can
produce `x₀ * w₀ + x₁ * w₁` in the lower slot for all binary activations `x₀, x₁ ∈ {0, 1}`. -/
theorem withinChannel_kernelSize_gt_one_obstruction (s : ℕ)
    (w₀ w₁ : ℕ) (hw₁_pos : 0 < w₁) :
    ¬ ∃ wTilde : ZMod (2 ^ (2 * s)), ∀ x₀ x₁ : ℕ, x₀ ≤ 1 → x₁ ≤ 1 →
      unpackLow s (packWithin s (x₀ : ZMod (2 ^ (2 * s))) (x₁ : ZMod (2 ^ (2 * s))) * wTilde) =
        x₀ * w₀ + x₁ * w₁ := by
  rintro ⟨wTilde, h⟩
  have h01 := h 0 1 (by omega) (by omega)
  have hindep : unpackLow s
      (packWithin s (0 : ZMod (2 ^ (2 * s))) (1 : ZMod (2 ^ (2 * s))) * wTilde) = 0 := by
    simp only [packWithin, zero_add, mul_one, unpackLow]
    have hpow : (2 : ℕ) ^ s ∣ 2 ^ (2 * s) := Nat.pow_dvd_pow 2 (by omega)
    have hmul : ((2 : ZMod (2 ^ (2 * s))) ^ s * wTilde) =
        ((2 ^ s * wTilde.val : ℕ) : ZMod (2 ^ (2 * s))) := by
      push_cast
      rw [ZMod.natCast_zmod_val]
    rw [hmul, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hpow, Nat.mul_mod_right]
  rw [Nat.cast_zero, Nat.cast_one, hindep] at h01
  omega

/-! ### Cross-Channel Packing (Section 4.2, `main.tex:671-676`, `main.tex:709-714`) -/

/-- Fundamental Cross-Channel Packing identity in `ZMod (2^(2s))` (`main.tex:671-676`):
`(x₀ + 2^s x₁)(w₁ + 2^s w₀) = x₀ w₁ + 2^s (x₀ w₀ + x₁ w₁)` because `2^(2s) = 0` in
`ZMod (2^(2s))`. The desired inner product `x₀ w₀ + x₁ w₁` lands in the upper `s` bits while
`x₀ w₁` occupies the lower `s` bits. -/
theorem crossChannel_mul_eq (s : ℕ) (x₀ x₁ w₀ w₁ : ZMod (2 ^ (2 * s))) :
    packCrossInput s x₀ x₁ * packCrossWeight s w₀ w₁ =
      x₀ * w₁ + (2 : ZMod (2 ^ (2 * s))) ^ s * (x₀ * w₀ + x₁ * w₁) := by
  simp only [packCrossInput, packCrossWeight]
  calc (x₀ + 2 ^ s * x₁) * (w₁ + 2 ^ s * w₀)
      = x₀ * w₁ + 2 ^ s * (x₀ * w₀ + x₁ * w₁) + (2 ^ s * 2 ^ s) * (x₁ * w₀) := by ring
    _ = x₀ * w₁ + 2 ^ s * (x₀ * w₀ + x₁ * w₁) := by
        rw [two_pow_mul_two_pow_zmod s, zero_mul, add_zero]

/-- Summed Cross-Channel Packing identity in `ZMod (2^(2s))`. -/
theorem crossChannel_sum_eq {ι : Type*} [Fintype ι] (s : ℕ)
    (x₀ x₁ w₀ w₁ : ι → ZMod (2 ^ (2 * s))) :
    ∑ i : ι, packCrossInput s (x₀ i) (x₁ i) * packCrossWeight s (w₀ i) (w₁ i) =
      (∑ i : ι, x₀ i * w₁ i) +
        (2 : ZMod (2 ^ (2 * s))) ^ s * (∑ i : ι, (x₀ i * w₀ i + x₁ i * w₁ i)) := by
  simp only [crossChannel_mul_eq]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Exact upper-half recovery for unsigned Cross-Channel Packing (`main.tex:674-676`):
provided both the lower-half cross sum `∑ x₀ i * w₁ i` and the target sum
`∑ (x₀ i * w₀ i + x₁ i * w₁ i)` stay strictly below `2^s`, `unpackHigh s` recovers the exact
full inner product. -/
theorem crossChannel_exact_recovery {ι : Type*} [Fintype ι] (s : ℕ) (x₀ x₁ w₀ w₁ : ι → ℕ)
    (hcross : ∑ i : ι, x₀ i * w₁ i < 2 ^ s)
    (htarget : ∑ i : ι, (x₀ i * w₀ i + x₁ i * w₁ i) < 2 ^ s) :
    unpackHigh s
      (∑ i : ι,
        packCrossInput s (x₀ i : ZMod (2 ^ (2 * s))) (x₁ i : ZMod (2 ^ (2 * s))) *
          packCrossWeight s (w₀ i : ZMod (2 ^ (2 * s))) (w₁ i : ZMod (2 ^ (2 * s)))) =
      ∑ i : ι, (x₀ i * w₀ i + x₁ i * w₁ i) := by
  rw [crossChannel_sum_eq]
  have hcast :
      (∑ i : ι, (x₀ i : ZMod (2 ^ (2 * s))) * (w₁ i : ZMod (2 ^ (2 * s)))) +
        (2 : ZMod (2 ^ (2 * s))) ^ s *
          (∑ i : ι, ((x₀ i : ZMod (2 ^ (2 * s))) * (w₀ i : ZMod (2 ^ (2 * s))) +
            (x₁ i : ZMod (2 ^ (2 * s))) * (w₁ i : ZMod (2 ^ (2 * s))))) =
      ((∑ i : ι, x₀ i * w₁ i : ℕ) : ZMod (2 ^ (2 * s))) +
        (2 : ZMod (2 ^ (2 * s))) ^ s *
          ((∑ i : ι, (x₀ i * w₀ i + x₁ i * w₁ i) : ℕ) : ZMod (2 ^ (2 * s))) := by
    push_cast
    rfl
  rw [hcast]
  exact unpackHigh_add_mul_pow s _ _ hcross htarget

/-- Signed Cross-Channel Packing recovery with rounding bias `2^(s-1)`:
when signed integer activations and weights satisfy `|∑ x₀ i * w₁ i| < 2^(s-1)` (so the lower
cross-term may be negative!) and target `H = ∑ (x₀ i * w₀ i + x₁ i * w₁ i) ∈ [0, 2^s)`, adding
the centering bias `2^(s-1)` in `ZMod (2^(2s))` before right-shifting by `s` eliminates any
signed borrow and recovers `H` identically. -/
theorem crossChannel_signed_recovery {ι : Type*} [Fintype ι] (s : ℕ) (hs : 0 < s)
    (x₀ x₁ w₀ w₁ : ι → ℤ)
    (hcross_lo : -((2 : ℤ) ^ (s - 1)) ≤ ∑ i : ι, x₀ i * w₁ i)
    (hcross_hi : ∑ i : ι, x₀ i * w₁ i < (2 : ℤ) ^ (s - 1))
    (htarget_lo : 0 ≤ ∑ i : ι, (x₀ i * w₀ i + x₁ i * w₁ i))
    (htarget_hi : ∑ i : ι, (x₀ i * w₀ i + x₁ i * w₁ i) < (2 : ℤ) ^ s) :
    let z : ZMod (2 ^ (2 * s)) :=
      (∑ i : ι,
        packCrossInput s (x₀ i : ZMod (2 ^ (2 * s))) (x₁ i : ZMod (2 ^ (2 * s))) *
          packCrossWeight s (w₀ i : ZMod (2 ^ (2 * s))) (w₁ i : ZMod (2 ^ (2 * s)))) +
        (2 : ZMod (2 ^ (2 * s))) ^ (s - 1)
    (unpackHigh s z : ℤ) = ∑ i : ι, (x₀ i * w₀ i + x₁ i * w₁ i) := by
  dsimp only
  set L : ℤ := ∑ i : ι, x₀ i * w₁ i
  set H : ℤ := ∑ i : ι, (x₀ i * w₀ i + x₁ i * w₁ i)
  have hpow : (2 : ℤ) ^ s = 2 * (2 : ℤ) ^ (s - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hs, pow_succ, mul_comm]
  have hL_nn : 0 ≤ L + (2 : ℤ) ^ (s - 1) := by omega
  have hL_lt : (L + (2 : ℤ) ^ (s - 1)).toNat < 2 ^ s := by
    have h1 : L + (2 : ℤ) ^ (s - 1) < (2 : ℤ) ^ s := by omega
    zify [Int.toNat_of_nonneg hL_nn]
    exact h1
  have hH_lt : H.toNat < 2 ^ s := by
    zify [Int.toNat_of_nonneg htarget_lo]
    exact htarget_hi
  have hsum :
      (∑ i : ι,
        packCrossInput s (x₀ i : ZMod (2 ^ (2 * s))) (x₁ i : ZMod (2 ^ (2 * s))) *
          packCrossWeight s (w₀ i : ZMod (2 ^ (2 * s))) (w₁ i : ZMod (2 ^ (2 * s)))) +
        (2 : ZMod (2 ^ (2 * s))) ^ (s - 1) =
      (((L + (2 : ℤ) ^ (s - 1)).toNat : ℕ) : ZMod (2 ^ (2 * s))) +
        (2 : ZMod (2 ^ (2 * s))) ^ s * ((H.toNat : ℕ) : ZMod (2 ^ (2 * s))) := by
    rw [crossChannel_sum_eq]
    have hLcast : (((L + (2 : ℤ) ^ (s - 1)).toNat : ℕ) : ZMod (2 ^ (2 * s))) =
        (L : ZMod (2 ^ (2 * s))) + (2 : ZMod (2 ^ (2 * s))) ^ (s - 1) := by
      have h1 := congrArg (Int.cast (R := ZMod (2 ^ (2 * s)))) (Int.toNat_of_nonneg hL_nn)
      simpa only [Int.cast_natCast, Int.cast_add, Int.cast_pow, Int.cast_ofNat] using h1
    have hHcast : ((H.toNat : ℕ) : ZMod (2 ^ (2 * s))) = (H : ZMod (2 ^ (2 * s))) := by
      have h1 : ((H.toNat : ℤ) : ZMod (2 ^ (2 * s))) = (H : ZMod (2 ^ (2 * s))) := by
        rw [Int.toNat_of_nonneg htarget_lo]
      simpa only [Int.cast_natCast] using h1
    rw [hLcast, hHcast]
    simp only [L, H]
    push_cast
    ring
  rw [hsum, unpackHigh_add_mul_pow s _ _ hL_lt hH_lt, Int.toNat_of_nonneg htarget_lo]

private theorem sum_fin_two_mul {M : Type*} [AddCommMonoid M] (C' : ℕ) (f : Fin (2 * C') → M) :
    ∑ c : Fin (2 * C'), f c =
      ∑ c : Fin C', (f ⟨2 * c.1, by omega⟩ + f ⟨2 * c.1 + 1, by omega⟩) := by
  let e : Fin C' × Fin 2 ≃ Fin (2 * C') :=
    { toFun := fun p ↦ ⟨2 * p.1.1 + p.2.1, by omega⟩
      invFun := fun i ↦ (⟨i.1 / 2, by omega⟩, ⟨i.1 % 2, by omega⟩)
      left_inv := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ by
        ext <;> dsimp only <;> omega
      right_inv := fun ⟨i, hi⟩ ↦ by
        ext; dsimp only; omega }
  rw [← Equiv.sum_comp e f, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Fin.sum_univ_two]
  rfl

/-- Full negacyclic polynomial-ring Cross-Channel Packing for arbitrary `Rh × Rw` Conv2D
(`main.tex:671-676`, `main.tex:709`): pairing channels `2c` and `2c + 1` halves the polynomial
degree requirement from `(2C') * H * W ≤ N` to `C' * H * W ≤ N` for EVERY kernel size `(Rh, Rw)`
and recovers `conv2D x w h u` identically from the upper `s` bits of a single coefficient modulo
`X^N + 1`. -/
theorem crossChannel_negacyclic_conv2D {N C' H W Rh Rw : ℕ} (s : ℕ)
    (x : Fin (2 * C') → Fin H → Fin W → ℕ) (w : Fin (2 * C') → Fin Rh → Fin Rw → ℕ)
    (hC' : 0 < C') (hRh : 0 < Rh) (hRw : 0 < Rw)
    (h u : ℕ) (hh : h + Rh ≤ H) (hu : u + Rw ≤ W) (hfit : C' * (H * W) ≤ N)
    (hcross : ∑ c : Fin C', ∑ r : Fin Rh, ∑ t : Fin Rw,
      x ⟨2 * c.1, by omega⟩ ⟨h + r.1, by omega⟩ ⟨u + t.1, by omega⟩ *
        w ⟨2 * c.1 + 1, by omega⟩ r t < 2 ^ s)
    (htarget : conv2D x w h u hh hu < 2 ^ s) :
    let xPack : Fin C' → Fin H → Fin W → ZMod (2 ^ (2 * s)) :=
      fun c r col ↦ packCrossInput s
        (x ⟨2 * c.1, by omega⟩ r col : ZMod (2 ^ (2 * s)))
        (x ⟨2 * c.1 + 1, by omega⟩ r col : ZMod (2 ^ (2 * s)))
    let wPack : Fin C' → Fin Rh → Fin Rw → ZMod (2 ^ (2 * s)) :=
      fun c r col ↦ packCrossWeight s
        (w ⟨2 * c.1, by omega⟩ r col : ZMod (2 ^ (2 * s)))
        (w ⟨2 * c.1 + 1, by omega⟩ r col : ZMod (2 ^ (2 * s)))
    let z := ((encodeConvInput xPack * encodeConvFilter H W wPack) %ₘ (X ^ N + 1)).coeff
      (convOutputIndex C' H W Rh Rw h u)
    unpackHigh s z = conv2D x w h u hh hu := by
  dsimp only
  rw [coeff_negacyclic_conv2D _ _ h u hC' hRh hRw hh hu hfit]
  have hconv_pair : conv2D x w h u hh hu =
      ∑ p : Fin C' × Fin Rh × Fin Rw,
        (x ⟨2 * p.1.1, by omega⟩ ⟨h + p.2.1.1, by omega⟩ ⟨u + p.2.2.1, by omega⟩ *
            w ⟨2 * p.1.1, by omega⟩ p.2.1 p.2.2 +
          x ⟨2 * p.1.1 + 1, by omega⟩ ⟨h + p.2.1.1, by omega⟩ ⟨u + p.2.2.1, by omega⟩ *
            w ⟨2 * p.1.1 + 1, by omega⟩ p.2.1 p.2.2) := by
    simp only [conv2D_eq_sum, Fintype.sum_prod_type]
    rw [sum_fin_two_mul]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [Finset.sum_add_distrib]
  have hcross_pair :
      (∑ p : Fin C' × Fin Rh × Fin Rw,
        x ⟨2 * p.1.1, by omega⟩ ⟨h + p.2.1.1, by omega⟩ ⟨u + p.2.2.1, by omega⟩ *
          w ⟨2 * p.1.1 + 1, by omega⟩ p.2.1 p.2.2) < 2 ^ s := by
    simpa only [Fintype.sum_prod_type] using hcross
  have hpack_pair :
      conv2D
        (fun (c : Fin C') (r : Fin H) (col : Fin W) ↦ packCrossInput s
          (x ⟨2 * c.1, by omega⟩ r col : ZMod (2 ^ (2 * s)))
          (x ⟨2 * c.1 + 1, by omega⟩ r col : ZMod (2 ^ (2 * s))))
        (fun (c : Fin C') (r : Fin Rh) (col : Fin Rw) ↦ packCrossWeight s
          (w ⟨2 * c.1, by omega⟩ r col : ZMod (2 ^ (2 * s)))
          (w ⟨2 * c.1 + 1, by omega⟩ r col : ZMod (2 ^ (2 * s))))
        h u hh hu =
      ∑ p : Fin C' × Fin Rh × Fin Rw,
        packCrossInput s
          (x ⟨2 * p.1.1, by omega⟩ ⟨h + p.2.1.1, by omega⟩ ⟨u + p.2.2.1, by omega⟩ :
            ZMod (2 ^ (2 * s)))
          (x ⟨2 * p.1.1 + 1, by omega⟩ ⟨h + p.2.1.1, by omega⟩ ⟨u + p.2.2.1, by omega⟩ :
            ZMod (2 ^ (2 * s))) *
        packCrossWeight s
          (w ⟨2 * p.1.1, by omega⟩ p.2.1 p.2.2 : ZMod (2 ^ (2 * s)))
          (w ⟨2 * p.1.1 + 1, by omega⟩ p.2.1 p.2.2 : ZMod (2 ^ (2 * s))) := by
    simp only [conv2D_eq_sum, Fintype.sum_prod_type]
  rw [hpack_pair, hconv_pair]
  exact crossChannel_exact_recovery s
    (fun p : Fin C' × Fin Rh × Fin Rw ↦
      x ⟨2 * p.1.1, by omega⟩ ⟨h + p.2.1.1, by omega⟩ ⟨u + p.2.2.1, by omega⟩)
    (fun p : Fin C' × Fin Rh × Fin Rw ↦
      x ⟨2 * p.1.1 + 1, by omega⟩ ⟨h + p.2.1.1, by omega⟩ ⟨u + p.2.2.1, by omega⟩)
    (fun p : Fin C' × Fin Rh × Fin Rw ↦ w ⟨2 * p.1.1, by omega⟩ p.2.1 p.2.2)
    (fun p : Fin C' × Fin Rh × Fin Rw ↦ w ⟨2 * p.1.1 + 1, by omega⟩ p.2.1 p.2.2)
    hcross_pair (hconv_pair ▸ htarget)

/-! ### Accumulation Bit-Width Reduction (Section 4.2, `main.tex:753-771`) -/

private theorem le_two_pow_ceil_logb {y : ℝ} (hy : 0 < y) :
    y ≤ (2 : ℝ) ^ (⌈Real.logb 2 y⌉₊) := by
  have h1 : Real.logb 2 y ≤ (⌈Real.logb 2 y⌉₊ : ℝ) := Nat.le_ceil _
  calc y = (2 : ℝ) ^ (Real.logb 2 y) := (Real.rpow_logb (by norm_num) (by norm_num) hy).symm
    _ ≤ (2 : ℝ) ^ (⌈Real.logb 2 y⌉₊ : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
    _ = (2 : ℝ) ^ (⌈Real.logb 2 y⌉₊) := Real.rpow_natCast 2 _

/-- Strategy 1 accumulation bound (`main.tex:758`):
for `e ≥ 1` terms with `|x i| ≤ 2^bx` and `|w i| ≤ 2^bw`,
`|∑ i, x i * w i| ≤ e * 2^(bx + bw) ≤ 2^(accumBitsStrategy1 bx bw e)`. -/
theorem strategy1_accum_bound {e : ℕ} (he : 0 < e) (bx bw : ℕ) (x w : Fin e → ℝ)
    (hx : ∀ i, |x i| ≤ (2 : ℝ) ^ bx) (hw : ∀ i, |w i| ≤ (2 : ℝ) ^ bw) :
    |∑ i : Fin e, x i * w i| ≤ (2 : ℝ) ^ (accumBitsStrategy1 bx bw e) := by
  have hsum : |∑ i : Fin e, x i * w i| ≤ (e : ℝ) * ((2 : ℝ) ^ bx * (2 : ℝ) ^ bw) := by
    calc |∑ i : Fin e, x i * w i|
        ≤ ∑ i : Fin e, |x i * w i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin e, |x i| * |w i| := by simp only [abs_mul]
      _ ≤ ∑ _i : Fin e, (2 : ℝ) ^ bx * (2 : ℝ) ^ bw :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul (hx i) (hw i) (abs_nonneg _) (by positivity)
      _ = (e : ℝ) * ((2 : ℝ) ^ bx * (2 : ℝ) ^ bw) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hepos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he
  have hceil : (e : ℝ) ≤ (2 : ℝ) ^ (⌈Real.logb 2 (e : ℝ)⌉₊) := le_two_pow_ceil_logb hepos
  calc |∑ i : Fin e, x i * w i|
      ≤ (e : ℝ) * ((2 : ℝ) ^ bx * (2 : ℝ) ^ bw) := hsum
    _ ≤ (2 : ℝ) ^ (⌈Real.logb 2 (e : ℝ)⌉₊) * ((2 : ℝ) ^ bx * (2 : ℝ) ^ bw) :=
        mul_le_mul_of_nonneg_right hceil (by positivity)
    _ = (2 : ℝ) ^ (accumBitsStrategy1 bx bw e) := by
        simp only [accumBitsStrategy1, pow_add]
        ring

/-- Strategy 2 chain of inequalities (`main.tex:769`):
`|∑ i, x i * w i| ≤ ∑ i, |x i * w i| = ∑ i, |x i| * |w i| ≤ 2^bx * ∑ i, |w i|`. -/
theorem strategy2_l1_bound {ι : Type*} [Fintype ι] (bx : ℕ) (x w : ι → ℝ)
    (hx : ∀ i, |x i| ≤ (2 : ℝ) ^ bx) :
    |∑ i : ι, x i * w i| ≤ (2 : ℝ) ^ bx * ∑ i : ι, |w i| := by
  calc |∑ i : ι, x i * w i|
      ≤ ∑ i : ι, |x i * w i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : ι, |x i| * |w i| := by simp only [abs_mul]
    _ ≤ ∑ i : ι, (2 : ℝ) ^ bx * |w i| :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hx i) (abs_nonneg _)
    _ = (2 : ℝ) ^ bx * ∑ i : ι, |w i| := by rw [← Finset.mul_sum]

/-- Strategy 2 bit-width bound (`main.tex:770`):
when the frozen channel weight vector has nonzero `ℓ₁`-norm `0 < ‖w‖₁` and `|x i| ≤ 2^bx`,
`|∑ i, x i * w i| ≤ 2^(accumBitsStrategy2 bx w)` (and strictly `<` when `|x i| < 2^bx`). -/
theorem strategy2_accum_bound {ι : Type*} [Fintype ι] (bx : ℕ) (x w : ι → ℝ)
    (hx : ∀ i, |x i| ≤ (2 : ℝ) ^ bx) (hw_pos : 0 < ∑ i : ι, |w i|) :
    |∑ i : ι, x i * w i| ≤ (2 : ℝ) ^ (accumBitsStrategy2 bx w) := by
  have hceil : (∑ i : ι, |w i|) ≤ (2 : ℝ) ^ (⌈Real.logb 2 (∑ i : ι, |w i|)⌉₊) :=
    le_two_pow_ceil_logb hw_pos
  calc |∑ i : ι, x i * w i|
      ≤ (2 : ℝ) ^ bx * ∑ i : ι, |w i| := strategy2_l1_bound bx x w hx
    _ ≤ (2 : ℝ) ^ bx * (2 : ℝ) ^ (⌈Real.logb 2 (∑ i : ι, |w i|)⌉₊) :=
        mul_le_mul_of_nonneg_left hceil (by positivity)
    _ = (2 : ℝ) ^ (accumBitsStrategy2 bx w) := by
        simp only [accumBitsStrategy2, pow_add]

/-- Strict Strategy 2 no-overflow bound when activations satisfy `|x i| < 2^bx` (standard `bx`-bit
unsigned range `[0, 2^bx)`): `|∑ i, x i * w i| < 2^(accumBitsStrategy2 bx w)`. -/
theorem strategy2_accum_bound_strict {ι : Type*} [Fintype ι] (bx : ℕ) (x w : ι → ℝ)
    (hx : ∀ i, |x i| < (2 : ℝ) ^ bx) (hw_pos : 0 < ∑ i : ι, |w i|) :
    |∑ i : ι, x i * w i| < (2 : ℝ) ^ (accumBitsStrategy2 bx w) := by
  have hstrict : ∑ i : ι, |x i| * |w i| < ∑ i : ι, (2 : ℝ) ^ bx * |w i| := by
    have hex : ∃ i : ι, 0 < |w i| := by
      by_contra hall
      push Not at hall
      have hle : ∑ i : ι, |w i| ≤ 0 := Finset.sum_nonpos fun i _ ↦ hall i
      linarith
    rcases hex with ⟨i₀, hi₀⟩
    exact Finset.sum_lt_sum
      (fun i _ ↦ mul_le_mul_of_nonneg_right (le_of_lt (hx i)) (abs_nonneg _))
      ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_right (hx i₀) hi₀⟩
  have hceil : (∑ i : ι, |w i|) ≤ (2 : ℝ) ^ (⌈Real.logb 2 (∑ i : ι, |w i|)⌉₊) :=
    le_two_pow_ceil_logb hw_pos
  calc |∑ i : ι, x i * w i|
      ≤ ∑ i : ι, |x i * w i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : ι, |x i| * |w i| := by simp only [abs_mul]
    _ < ∑ i : ι, (2 : ℝ) ^ bx * |w i| := hstrict
    _ = (2 : ℝ) ^ bx * ∑ i : ι, |w i| := by rw [← Finset.mul_sum]
    _ ≤ (2 : ℝ) ^ bx * (2 : ℝ) ^ (⌈Real.logb 2 (∑ i : ι, |w i|)⌉₊) :=
        mul_le_mul_of_nonneg_left hceil (by positivity)
    _ = (2 : ℝ) ^ (accumBitsStrategy2 bx w) := by
        simp only [accumBitsStrategy2, pow_add]

/-- Strategy 2 always yields an accumulation bit width at most Strategy 1 (`main.tex:760-770`):
whenever `|w i| ≤ 2^bw` and `0 < ∑ i, |w i|`,
`accumBitsStrategy2 bx w ≤ accumBitsStrategy1 bx bw e`. -/
theorem strategy2_le_strategy1 {e : ℕ} (bx bw : ℕ) (w : Fin e → ℝ)
    (hw : ∀ i, |w i| ≤ (2 : ℝ) ^ bw) (hw_pos : 0 < ∑ i : Fin e, |w i|) :
    accumBitsStrategy2 bx w ≤ accumBitsStrategy1 bx bw e := by
  have he : 0 < e := by
    by_contra h0
    have he0 : e = 0 := by omega
    subst he0
    simp only [Finset.univ_eq_empty, Finset.sum_empty, lt_self_iff_false] at hw_pos
  have hl1 : ∑ i : Fin e, |w i| ≤ (e : ℝ) * (2 : ℝ) ^ bw := by
    calc ∑ i : Fin e, |w i|
        ≤ ∑ _i : Fin e, (2 : ℝ) ^ bw := Finset.sum_le_sum fun i _ ↦ hw i
      _ = (e : ℝ) * (2 : ℝ) ^ bw := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hlog : Real.logb 2 (∑ i : Fin e, |w i|) ≤ (bw : ℝ) + Real.logb 2 (e : ℝ) := by
    have hmono : Real.logb 2 (∑ i : Fin e, |w i|) ≤ Real.logb 2 ((e : ℝ) * (2 : ℝ) ^ bw) :=
      Real.logb_le_logb_of_le (by norm_num) hw_pos hl1
    have hmul : Real.logb 2 ((e : ℝ) * (2 : ℝ) ^ bw) =
        Real.logb 2 (e : ℝ) + Real.logb 2 ((2 : ℝ) ^ bw) :=
      Real.logb_mul (Nat.cast_ne_zero.mpr (Nat.ne_of_gt he)) (by positivity)
    have hpow : Real.logb 2 ((2 : ℝ) ^ bw) = (bw : ℝ) := by
      rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]
    linarith
  have hceil : ⌈Real.logb 2 (∑ i : Fin e, |w i|)⌉₊ ≤ bw + ⌈Real.logb 2 (e : ℝ)⌉₊ := by
    rw [Nat.ceil_le]
    push_cast
    linarith [Nat.le_ceil (Real.logb 2 (e : ℝ))]
  simp only [accumBitsStrategy2, accumBitsStrategy1]
  omega

/-- End-to-end zero-overflow Within-Channel Packing theorem driven by Strategy 2:
if activations are unsigned `bx`-bit (`< 2^bx`) and frozen weights `w : ι → ℕ` are nonzero,
choosing slot width `s ≥ accumBitsStrategy2 bx (fun i ↦ (w i : ℝ))` guarantees exact recovery
of BOTH packed outputs from a single `ZMod (2^(2s))` accumulation. -/
theorem withinChannel_exact_of_strategy2 {ι : Type*} [Fintype ι] (bx s : ℕ)
    (x₀ x₁ w : ι → ℕ)
    (hx₀ : ∀ i, x₀ i < 2 ^ bx) (hx₁ : ∀ i, x₁ i < 2 ^ bx)
    (hw_ne : ∃ i, 0 < w i)
    (hs : accumBitsStrategy2 bx (fun i ↦ (w i : ℝ)) ≤ s) :
    let z : ZMod (2 ^ (2 * s)) :=
      ∑ i : ι, packWithin s (x₀ i : ZMod (2 ^ (2 * s))) (x₁ i : ZMod (2 ^ (2 * s))) *
        (w i : ZMod (2 ^ (2 * s)))
    unpackLow s z = ∑ i : ι, x₀ i * w i ∧ unpackHigh s z = ∑ i : ι, x₁ i * w i := by
  have hw_pos : 0 < ∑ i : ι, |(w i : ℝ)| := by
    rcases hw_ne with ⟨i₀, hi₀⟩
    refine lt_of_lt_of_le (b := |(w i₀ : ℝ)|) ?_ ?_
    · rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact Nat.cast_pos.mpr hi₀
    · exact Finset.single_le_sum (f := fun i ↦ |(w i : ℝ)|)
        (fun i _ ↦ abs_nonneg _) (Finset.mem_univ i₀)
  have hbound : ∀ (x : ι → ℕ), (∀ i, x i < 2 ^ bx) → ∑ i : ι, x i * w i < 2 ^ s := by
    intro x hx
    have hlt := strategy2_accum_bound_strict bx (fun i ↦ (x i : ℝ)) (fun i ↦ (w i : ℝ))
      (fun i ↦ by
        rw [abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast hx i)
      hw_pos
    have hle : (2 : ℝ) ^ (accumBitsStrategy2 bx (fun i ↦ (w i : ℝ))) ≤ (2 : ℝ) ^ s :=
      pow_le_pow_right₀ (by norm_num) hs
    have hsum_nn : 0 ≤ ∑ i : ι, (x i : ℝ) * (w i : ℝ) :=
      Finset.sum_nonneg fun i _ ↦ by positivity
    rw [abs_of_nonneg hsum_nn] at hlt
    have hreal : ((∑ i : ι, x i * w i : ℕ) : ℝ) < ((2 ^ s : ℕ) : ℝ) := by
      push_cast
      exact lt_of_lt_of_le hlt hle
    exact_mod_cast hreal
  exact withinChannel_exact_recovery s x₀ x₁ w (hbound x₀ hx₀) (hbound x₁ hx₁)

end Papers.arxiv_2401_15970
