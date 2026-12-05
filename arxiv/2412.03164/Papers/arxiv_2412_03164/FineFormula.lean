module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josef Dick, Friedrich Pillichshammer,
   "Lebesgue constants for the Walsh system and the discrepancy of the van der Corput sequence",
   arXiv:2412.03164, https://arxiv.org/abs/2412.03164, DOI:
   https://doi.org/10.1007/s00013-024-02087-6. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_03164.Defs
public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fine's Binary Formula, Dyadic Splitting, and Béjian–Faure Representation

Formalizes the Walsh Lebesgue function constancy `walshLebesgueFunction_eq_const`, Fine's
dyadic splitting (`walshLebesgueConst_two_pow_add`) and binary formula
(`walshLebesgueConst_eq_fine_sum`), the Béjian–Faure nearest-integer dyadic series
`nearestIntDyadicSum n = ∑' r, Real.distInt (n / 2^(r+1))`, its finite truncation
(`nearestIntDyadicSum_eq_finset`), the identity `walshLebesgueConst_eq_nearestIntDyadicSum`,
and Fine's Theorem 1 Item 1 recurrences (`walshLebesgueConst_two_mul`,
`walshLebesgueConst_two_mul_add_one`).

## Source correspondence

- `main.tex` (`arXiv:2412.03164`), "Walsh functions"
  (L62-96, Theorem 1 `(1)` and Item 1) and "Applications" (L152-156).
-/

public section

namespace Papers.arxiv_2412_03164

open MeasureTheory Set
open scoped BigOperators

/-! ### 1. Walsh Multiplication at Powers of Two and Dyadic Cell Constancy -/

/-- Multiplicative splitting of `walshFn` at multiples of `2 ^ m`. -/
theorem walshFn_two_pow_mul_add (m κ r : ℕ) (hr : r < 2 ^ m) (x : ℝ) :
    walshFn (κ * 2 ^ m + r) x = walshFn (κ * 2 ^ m) x * walshFn r x := by
  rw [walshFn_def, walshFn_def, walshFn_def,
    QMC.walsh_mul_top_digit (by norm_num : 1 < 2) hr (Int.fract x)]
  conv_lhs =>
    rw [qmcWalsh_two_real (κ * 2 ^ m) (Int.fract x), qmcWalsh_two_real r (Int.fract x)]
  rw [← Complex.ofReal_mul, Complex.ofReal_re]

/-- Multiplicative splitting `wal_{2^m + r}(x) = wal_{2^m}(x) * wal_r(x)` for `r < 2 ^ m`. -/
theorem walshFn_add_two_pow {m r : ℕ} (hr : r < 2 ^ m) (x : ℝ) :
    walshFn (2 ^ m + r) x = walshFn (2 ^ m) x * walshFn r x := by
  simpa using walshFn_two_pow_mul_add m 1 r hr x

/-- Evaluation of `wal_{2^m}(x)` on `[0, 1)` as `(-1) ^ realDigit 2 x m`. -/
theorem walshFn_two_pow (m : ℕ) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    walshFn (2 ^ m) x = (-1 : ℝ) ^ QMC.realDigit 2 x m := by
  rw [walshFn_eq_of_mem_Ico (2 ^ m) hx]
  have h1 : QMC.walsh 2 (2 ^ m) x = QMC.walsh 2 (1 * 2 ^ m) x := by rw [one_mul]
  rw [h1, QMC.walsh_single_digit (by norm_num : 1 < 2) (by norm_num : 1 < 2) x, one_mul,
    show QMC.walshRoot 2 = (-1 : ℂ) by
      rw [QMC.walshRoot_def, show 2 * (Real.pi : ℂ) * Complex.I / ((2 : ℕ) : ℂ) =
        Real.pi * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]]
  norm_cast

private def xorNat (M a c : ℕ) : ℕ :=
  ∑ r ∈ Finset.range M, ((QMC.digit 2 a r + QMC.digit 2 c r) % 2) * 2 ^ r

private lemma xorNat_lt {M a c : ℕ} : xorNat M a c < 2 ^ M :=
  QMC.sum_lt_pow_of_digits_lt (by norm_num : 0 < 2) fun _ _ ↦ Nat.mod_lt _ (by norm_num)

private lemma digit_xorNat {M a c r : ℕ} (hr : r < M) :
    QMC.digit 2 (xorNat M a c) r = (QMC.digit 2 a r + QMC.digit 2 c r) % 2 :=
  QMC.digit_sum_mul_pow (by norm_num : 0 < 2) (fun _ _ ↦ Nat.mod_lt _ (by norm_num)) hr

private lemma xorNat_invol {M a c : ℕ} (hc : c < 2 ^ M) :
    xorNat M a (xorNat M a c) = c := by
  conv_rhs => rw [← QMC.sum_digit_mul_pow (by norm_num : 1 < 2) hc]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [digit_xorNat (Finset.mem_range.1 hr)]
  have ha : QMC.digit 2 a r < 2 := QMC.digit_lt (by norm_num) a r
  have hc_dig : QMC.digit 2 c r < 2 := QMC.digit_lt (by norm_num) c r
  congr 1; omega

private lemma xorNat_zero_left {M c : ℕ} (hc : c < 2 ^ M) : xorNat M 0 c = c := by
  conv_rhs => rw [← QMC.sum_digit_mul_pow (by norm_num : 1 < 2) hc]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hc_dig : QMC.digit 2 c r < 2 := QMC.digit_lt (by norm_num) c r
  simp [QMC.digit_zero, Nat.mod_eq_of_lt hc_dig]

private noncomputable def dyadicKernelCell (M n c : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n,
    (-1 : ℝ) ^ (∑ j ∈ Finset.range M, QMC.digit 2 k j * QMC.digit 2 c (M - 1 - j))

private lemma neg_one_pow_eq_of_mod_two {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : ℝ) ^ a = (-1 : ℝ) ^ b := by
  have mod2 (n : ℕ) : (-1 : ℝ) ^ n = (-1 : ℝ) ^ (n % 2) := by
    conv_lhs => rw [← Nat.div_add_mod n 2, pow_add, pow_mul]
    norm_num
  rw [mod2 a, mod2 b, h]

private lemma walshDirichletKernel_eq_dyadicKernelCell {M n a c : ℕ} (hn : n ≤ 2 ^ M)
    (ha : a < 2 ^ M) (hc : c < 2 ^ M) {x u : ℝ}
    (hx1 : (a : ℝ) / (2 : ℝ) ^ M ≤ x) (hx2 : x < ((a + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M)
    (hu1 : (c : ℝ) / (2 : ℝ) ^ M ≤ u) (hu2 : u < ((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M) :
    walshDirichletKernel n x u = dyadicKernelCell M n (xorNat M a c) := by
  have h2M : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have mem01 {k : ℕ} {y : ℝ} (hk : k < 2 ^ M) (hy1 : (k : ℝ) / (2 : ℝ) ^ M ≤ y)
      (hy2 : y < ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M) : y ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨le_trans (by positivity) hy1, hy2.trans_le
      ((div_le_one h2M).2 (by exact_mod_cast (by omega : k + 1 ≤ 2 ^ M)))⟩
  rw [walshDirichletKernel_def, dyadicKernelCell]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkM : k < 2 ^ M := (Finset.mem_range.1 hk).trans_le hn
  rw [walshFn_eq_neg_one_pow_sum hkM (mem01 ha hx1 hx2),
    walshFn_eq_neg_one_pow_sum hkM (mem01 hc hu1 hu2), ← pow_add, ← Finset.sum_add_distrib,
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hdx : QMC.realDigit 2 x j = QMC.digit 2 a (M - 1 - j) :=
    QMC.realDigit_of_mem_cell (by norm_num : 1 < 2) hj (by simpa using hx1) (by simpa using hx2)
  have hdu : QMC.realDigit 2 u j = QMC.digit 2 c (M - 1 - j) :=
    QMC.realDigit_of_mem_cell (by norm_num : 1 < 2) hj (by simpa using hu1) (by simpa using hu2)
  rw [hdx, hdu, digit_xorNat (by omega : M - 1 - j < M)]
  refine neg_one_pow_eq_of_mod_two ?_
  set d := QMC.digit 2 k j
  set p := QMC.digit 2 a (M - 1 - j)
  set q := QMC.digit 2 c (M - 1 - j)
  have hdiv := Nat.div_add_mod (p + q) 2
  rw [show d * p + d * q = 2 * (d * ((p + q) / 2)) + d * ((p + q) % 2) by nlinarith,
    Nat.mul_add_mod]

private lemma intervalIntegrable_abs_walshDirichletKernel (n : ℕ) (y : ℝ) :
    IntervalIntegrable (fun u ↦ |walshDirichletKernel n y u|) volume 0 1 := by
  have heq : (fun u ↦ |walshDirichletKernel n y u|) =
      fun u ↦ |(∑ k ∈ Finset.range n, fun v ↦ walshFn k y * walshFn k v) u| := by
    ext u; simp [walshDirichletKernel_def]
  rw [heq]
  exact IntervalIntegrable.abs (IntervalIntegrable.sum (Finset.range n) fun k _ ↦
    (intervalIntegrable_walshFn k).const_mul (walshFn k y))

private lemma intervalIntegral_eq_sub_mul_of_eqOn {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (h : Set.EqOn f (fun _ ↦ c) (Set.Ico a b)) : ∫ u in a..b, f u = (b - a) * c := by
  rw [intervalIntegral.integral_of_le hab, ← integral_Ico_eq_integral_Ioc,
    setIntegral_congr_fun measurableSet_Ico h, setIntegral_const, smul_eq_mul,
    Real.volume_real_Ico_of_le hab]

/-- Fine's constancy theorem (`main.tex` L81-82): the `n`-th Walsh Lebesgue function `L_n(x)`
is independent of `x ∈ ℝ` and equals the Lebesgue constant `L_n = L_n(0)`. -/
theorem walshLebesgueFunction_eq_const (n : ℕ) (x : ℝ) :
    walshLebesgueFunction n x = walshLebesgueConst n := by
  have hfract : walshLebesgueFunction n x = walshLebesgueFunction n (Int.fract x) := by
    rw [walshLebesgueFunction_def, walshLebesgueFunction_def]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    simp only [walshDirichletKernel_def, walshFn_fract]
  rw [hfract, walshLebesgueConst_def]
  set x' : ℝ := Int.fract x
  have hx'_mem : x' ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  let M : ℕ := n
  have hn : n ≤ 2 ^ M := Nat.lt_two_pow_self.le
  have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  set a : ℕ := Nat.floor (x' * (2 : ℝ) ^ M)
  have ha : a < 2 ^ M := by
    rw [Nat.floor_lt (mul_nonneg hx'_mem.1 h2M_pos.le)]
    exact_mod_cast mul_lt_of_lt_one_left h2M_pos hx'_mem.2
  have hxa1 : (a : ℝ) / (2 : ℝ) ^ M ≤ x' :=
    (div_le_iff₀ h2M_pos).2 (Nat.floor_le (mul_nonneg hx'_mem.1 h2M_pos.le))
  have hxa2 : x' < ((a + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M := by
    rw [lt_div_iff₀ h2M_pos]; push_cast; exact Nat.lt_floor_add_one _
  have h0_lt : (0 : ℕ) < 2 ^ M := by positivity
  have hsplit : ∀ y : ℝ, IntervalIntegrable (fun u ↦ |walshDirichletKernel n y u|) volume 0 1 →
      ∀ c : ℕ, c < 2 ^ M →
        IntervalIntegrable (fun u ↦ |walshDirichletKernel n y u|) volume
          ((c : ℝ) / ((2 ^ M : ℕ) : ℝ)) (((c + 1 : ℕ) : ℝ) / ((2 ^ M : ℕ) : ℝ)) := by
    intro y hy c hc
    have hle : (c : ℝ) / ((2 ^ M : ℕ) : ℝ) ≤ ((c + 1 : ℕ) : ℝ) / ((2 ^ M : ℕ) : ℝ) := by
      gcongr; omega
    refine hy.mono_set ?_
    rw [Set.uIcc_of_le hle, Set.uIcc_of_le zero_le_one]
    exact fun u hu ↦ ⟨le_trans (by positivity) hu.1, hu.2.trans
      ((div_le_one (by exact_mod_cast h0_lt)).2 (by exact_mod_cast (by omega : c + 1 ≤ 2 ^ M)))⟩
  rw [walshLebesgueFunction_def, walshLebesgueFunction_def,
    QMC.intervalIntegral_unit_eq_sum h0_lt
      (hsplit x' (intervalIntegrable_abs_walshDirichletKernel n x')),
    QMC.intervalIntegral_unit_eq_sum h0_lt
      (hsplit 0 (intervalIntegrable_abs_walshDirichletKernel n 0))]
  have hcell_int : ∀ b : ℕ, b < 2 ^ M →
      {z : ℝ} → (b : ℝ) / (2 : ℝ) ^ M ≤ z → z < ((b + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M →
      ∀ c ∈ Finset.range (2 ^ M),
        ∫ u in ((c : ℝ) / ((2 ^ M : ℕ) : ℝ))..(((c + 1 : ℕ) : ℝ) / ((2 ^ M : ℕ) : ℝ)),
          |walshDirichletKernel n z u| =
            (1 / (2 : ℝ) ^ M) * |dyadicKernelCell M n (xorNat M b c)| := by
    intro b hb z hz1 hz2 c hc
    rw [Finset.mem_range] at hc
    rw [intervalIntegral_eq_sub_mul_of_eqOn (by gcongr; omega) fun u hu ↦ by
      dsimp only
      rw [walshDirichletKernel_eq_dyadicKernelCell hn hb hc hz1 hz2
        (by simpa using hu.1) (by simpa using hu.2)]]
    rw [show ((c + 1 : ℕ) : ℝ) / ((2 ^ M : ℕ) : ℝ) - (c : ℝ) / ((2 ^ M : ℕ) : ℝ) =
      1 / (2 : ℝ) ^ M by push_cast; ring]
  rw [Finset.sum_congr rfl (hcell_int a ha hxa1 hxa2),
    Finset.sum_congr rfl (hcell_int 0 h0_lt (by simp) (by positivity))]
  exact Finset.sum_nbij' (xorNat M a) (xorNat M a)
    (fun _ _ ↦ Finset.mem_range.2 xorNat_lt) (fun _ _ ↦ Finset.mem_range.2 xorNat_lt)
    (fun c hc ↦ xorNat_invol (Finset.mem_range.1 hc))
    (fun c hc ↦ xorNat_invol (Finset.mem_range.1 hc))
    (fun _ _ ↦ by rw [xorNat_zero_left xorNat_lt])

/-! ### 2. Dyadic Splitting and Fine's Binary Formula (1) -/

private lemma realDigit_zero_of_lt_inv_two_pow {m a : ℕ} (ha : a < m) {u : ℝ}
    (hu1 : u < 1 / (2 : ℝ) ^ m) : QMC.realDigit 2 u a = 0 := by
  have hpow_le : (2 : ℝ) ^ (a + 1) ≤ (2 : ℝ) ^ m := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)
  have hmul_lt : u * ((2 : ℕ) : ℝ) ^ (a + 1) < 1 := by
    push_cast
    calc u * (2 : ℝ) ^ (a + 1) < (1 / (2 : ℝ) ^ m) * (2 : ℝ) ^ (a + 1) :=
          mul_lt_mul_of_pos_right hu1 (by positivity)
      _ ≤ 1 := by rw [one_div_mul_eq_div, div_le_one (by positivity)]; exact hpow_le
  rw [QMC.realDigit_def, Nat.floor_eq_zero.2 hmul_lt, Nat.zero_mod]

private lemma forall_realDigit_eq_zero_iff {m : ℕ} {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    (∀ a < m, QMC.realDigit 2 u a = 0) ↔ u < 1 / (2 : ℝ) ^ m := by
  constructor
  · intro hall
    have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    set c : ℕ := Nat.floor (u * (2 : ℝ) ^ m)
    have hc : c < 2 ^ m := by
      rw [Nat.floor_lt (mul_nonneg hu.1 h2m.le)]
      exact_mod_cast mul_lt_of_lt_one_left h2m hu.2
    have huc1 : (c : ℝ) / (2 : ℝ) ^ m ≤ u :=
      (div_le_iff₀ h2m).2 (Nat.floor_le (mul_nonneg hu.1 h2m.le))
    have huc2 : u < ((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m := by
      rw [lt_div_iff₀ h2m]; push_cast; exact Nat.lt_floor_add_one _
    have hc0 : c = 0 := by
      rw [← QMC.sum_digit_mul_pow (by norm_num : 1 < 2) hc]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj' : j < m := Finset.mem_range.1 hj
      have ha : m - 1 - j < m := by omega
      have hdig := QMC.realDigit_of_mem_cell (b := 2) (by norm_num) ha
        (by simpa using huc1) (by simpa using huc2)
      rw [show m - 1 - (m - 1 - j) = j by omega] at hdig
      rw [← hdig, hall (m - 1 - j) ha, zero_mul]
    rw [hc0] at huc2; simpa using huc2
  · intro hu1 a ha; exact realDigit_zero_of_lt_inv_two_pow ha hu1

private lemma sum_walshFn_two_pow_eq (m : ℕ) {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    ∑ k ∈ Finset.range (2 ^ m), walshFn k u =
      if u < 1 / (2 : ℝ) ^ m then (2 : ℝ) ^ m else 0 := by
  have hre : ∑ k ∈ Finset.range (2 ^ m), walshFn k u =
      (∑ k ∈ Finset.range (2 ^ m), QMC.walsh 2 k u * star (QMC.walsh 2 k 0)).re := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [walshFn_eq_of_mem_Ico k hu,
      show QMC.walsh 2 k 0 = 1 by simp [QMC.walsh_def, QMC.realDigit_zero], star_one, mul_one]
  rw [hre, QMC.sum_walsh_dirichletKernel (by norm_num : 1 < 2) m u 0]
  have hiff : (∀ a < m, QMC.realDigit 2 u a = QMC.realDigit 2 0 a) ↔ u < 1 / (2 : ℝ) ^ m := by
    simp only [QMC.realDigit_zero]; exact forall_realDigit_eq_zero_iff hu
  split_ifs with h1 h2 h2
  · rw [show ((2 ^ m : ℕ) : ℂ) = (((2 ^ m : ℕ) : ℝ) : ℂ) by norm_cast, Complex.ofReal_re]
    push_cast; rfl
  · exact absurd (hiff.1 h1) h2
  · exact absurd (hiff.2 h2) h1
  · simp

private lemma walshFn_eq_one_of_lt_inv_two_pow {m k : ℕ} (hk : k < 2 ^ m) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1 / (2 : ℝ) ^ m) : walshFn k u = 1 := by
  have h1 : 1 / (2 : ℝ) ^ m ≤ 1 :=
    div_le_one_of_le₀ (by norm_cast; exact Nat.one_le_two_pow) (by positivity)
  rw [walshFn_eq_neg_one_pow_sum hk ⟨hu0, hu1.trans_le h1⟩]
  have hsum : ∑ j ∈ Finset.range m, QMC.digit 2 k j * QMC.realDigit 2 u j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [realDigit_zero_of_lt_inv_two_pow (Finset.mem_range.1 hj) hu1, mul_zero]
  rw [hsum, pow_zero]

private lemma walshFn_two_pow_of_lt_half {m : ℕ} {u : ℝ} (hu0 : 0 ≤ u)
    (hu1 : u < 1 / (2 : ℝ) ^ (m + 1)) : walshFn (2 ^ m) u = 1 := by
  have hle1 : 1 / (2 : ℝ) ^ (m + 1) ≤ 1 :=
    div_le_one_of_le₀ (by norm_cast; exact Nat.one_le_two_pow) (by positivity)
  rw [walshFn_two_pow m ⟨hu0, hu1.trans_le hle1⟩,
    realDigit_zero_of_lt_inv_two_pow (Nat.lt_succ_self m) hu1, pow_zero]

private lemma walshFn_two_pow_of_half_le {m : ℕ} {u : ℝ}
    (hu0 : 1 / (2 : ℝ) ^ (m + 1) ≤ u) (hu1 : u < 1 / (2 : ℝ) ^ m) :
    walshFn (2 ^ m) u = -1 := by
  have hu : u ∈ Set.Ico (0 : ℝ) 1 := ⟨le_trans (by positivity) hu0,
    hu1.trans_le (div_le_one_of_le₀ (by norm_cast; exact Nat.one_le_two_pow) (by positivity))⟩
  have hmul_ge : (1 : ℝ) ≤ u * ((2 : ℕ) : ℝ) ^ (m + 1) := by
    push_cast; exact (div_le_iff₀ (by positivity)).1 hu0
  have hmul_lt : u * ((2 : ℕ) : ℝ) ^ (m + 1) < 2 := by
    push_cast
    calc u * (2 : ℝ) ^ (m + 1) < (1 / (2 : ℝ) ^ m) * (2 : ℝ) ^ (m + 1) :=
          mul_lt_mul_of_pos_right hu1 (by positivity)
      _ = 2 := by rw [pow_succ]; field_simp
  have hfl : Nat.floor (u * ((2 : ℕ) : ℝ) ^ (m + 1)) = 1 := by
    rw [Nat.floor_eq_iff (by linarith)]; norm_num; exact ⟨hmul_ge, hmul_lt⟩
  rw [walshFn_two_pow m hu, QMC.realDigit_def, hfl]; norm_num

private lemma intervalIntegrable_abs_sum_subinterval {n : ℕ} {a b : ℝ} (ha0 : 0 ≤ a)
    (hab : a ≤ b) (hb1 : b ≤ 1) :
    IntervalIntegrable (fun u ↦ |∑ k ∈ Finset.range n, walshFn k u|) volume a b := by
  have heq : (fun u ↦ |∑ k ∈ Finset.range n, walshFn k u|) =
      fun u ↦ |(∑ k ∈ Finset.range n, walshFn k) u| := by ext u; simp
  have hint : IntervalIntegrable (fun u ↦ |∑ k ∈ Finset.range n, walshFn k u|) volume 0 1 := by
    rw [heq]
    exact IntervalIntegrable.abs (IntervalIntegrable.sum (Finset.range n) fun k _ ↦
      intervalIntegrable_walshFn k)
  refine hint.mono_set ?_
  rw [Set.uIcc_of_le hab, Set.uIcc_of_le zero_le_one]
  exact Set.Icc_subset_Icc ha0 hb1

/-- Base case `L_1 = 1` of the Walsh Lebesgue constant. -/
theorem walshLebesgueConst_one : walshLebesgueConst 1 = 1 := by
  rw [walshLebesgueConst_eq_integral_sum]
  simp

/-- Every power-of-two Walsh Lebesgue constant equals `1`: `L_{2^m} = 1`. -/
theorem walshLebesgueConst_two_pow (m : ℕ) : walshLebesgueConst (2 ^ m) = 1 := by
  rw [walshLebesgueConst_eq_integral_sum]
  set a : ℝ := 1 / (2 : ℝ) ^ m
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a ≤ 1 :=
    div_le_one_of_le₀ (by norm_cast; exact Nat.one_le_two_pow) (by positivity)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_abs_sum_subinterval le_rfl ha0 ha1)
    (intervalIntegrable_abs_sum_subinterval ha0 ha1 le_rfl)]
  have hI1 : ∫ u in (0 : ℝ)..a, |∑ k ∈ Finset.range (2 ^ m), walshFn k u| = 1 := by
    rw [intervalIntegral_eq_sub_mul_of_eqOn ha0 fun u hu ↦ by
      dsimp only
      rw [sum_walshFn_two_pow_eq m ⟨hu.1, hu.2.trans_le ha1⟩,
        ite_eq_left_iff.2 (fun h ↦ absurd hu.2 h), abs_of_nonneg (by positivity)], sub_zero]
    dsimp only [a]; field_simp
  have hI2 : ∫ u in a..1, |∑ k ∈ Finset.range (2 ^ m), walshFn k u| = 0 := by
    rw [intervalIntegral_eq_sub_mul_of_eqOn ha1 fun u hu ↦ by
      dsimp only
      have hnlt : ¬ u < a := not_lt.2 hu.1
      rw [sum_walshFn_two_pow_eq m ⟨ha0.trans hu.1, hu.2⟩,
        ite_eq_right_iff.2 (fun h ↦ absurd h hnlt), abs_zero], mul_zero]
  rw [hI1, hI2, add_zero]

/-- Dyadic splitting identity for Walsh Lebesgue constants:
`L_{2^m + r} = 1 + L_r - r / 2^m` for all `r ≤ 2 ^ m`. -/
theorem walshLebesgueConst_two_pow_add {m r : ℕ} (hr : r ≤ 2 ^ m) :
    walshLebesgueConst (2 ^ m + r) = 1 + walshLebesgueConst r - (r : ℝ) / (2 : ℝ) ^ m := by
  rcases eq_or_lt_of_le hr with rfl | hr_lt
  · rw [show 2 ^ m + 2 ^ m = 2 ^ (m + 1) by ring, walshLebesgueConst_two_pow,
      walshLebesgueConst_two_pow]
    push_cast; rw [div_self (by positivity)]; ring
  · set a : ℝ := 1 / (2 : ℝ) ^ m
    set b : ℝ := 1 / (2 : ℝ) ^ (m + 1)
    have hb0 : 0 ≤ b := by positivity
    have hba : b ≤ a := one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m))
    have ha1 : a ≤ 1 :=
      div_le_one_of_le₀ (by norm_cast; exact Nat.one_le_two_pow) (by positivity)
    have hsum_split : ∀ u ∈ Set.Ico (0 : ℝ) 1,
        ∑ k ∈ Finset.range (2 ^ m + r), walshFn k u =
          (∑ k ∈ Finset.range (2 ^ m), walshFn k u) +
            walshFn (2 ^ m) u * ∑ k ∈ Finset.range r, walshFn k u := fun u _ ↦ by
      rw [Finset.sum_range_add, Finset.mul_sum]; congr 1
      exact Finset.sum_congr rfl fun k hk ↦
        walshFn_add_two_pow ((Finset.mem_range.1 hk).trans hr_lt) u
    have hinner_const : ∀ u, 0 ≤ u → u < a →
        ∑ k ∈ Finset.range r, walshFn k u = (r : ℝ) := fun u hu0 hu1 ↦ by
      rw [Finset.sum_congr rfl fun k hk ↦ walshFn_eq_one_of_lt_inv_two_pow
        ((Finset.mem_range.1 hk).trans hr_lt) hu0 hu1,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hint1 :=
      intervalIntegrable_abs_sum_subinterval (n := 2 ^ m + r) le_rfl hb0 (hba.trans ha1)
    have hint2 := intervalIntegrable_abs_sum_subinterval (n := 2 ^ m + r) hb0 hba ha1
    have hint3 :=
      intervalIntegrable_abs_sum_subinterval (n := 2 ^ m + r) (hb0.trans hba) ha1 le_rfl
    have hI1 : ∫ u in (0 : ℝ)..b, |∑ k ∈ Finset.range (2 ^ m + r), walshFn k u| =
        b * ((2 : ℝ) ^ m + r) := by
      rw [intervalIntegral_eq_sub_mul_of_eqOn hb0 fun u hu ↦ by
        dsimp only
        have hua : u < a := hu.2.trans_le hba
        have hu_unit : u ∈ Set.Ico (0 : ℝ) 1 := ⟨hu.1, hua.trans_le ha1⟩
        rw [hsum_split u hu_unit, sum_walshFn_two_pow_eq m hu_unit,
          ite_eq_left_iff.2 (fun h ↦ absurd hua h), walshFn_two_pow_of_lt_half hu.1 hu.2,
          hinner_const u hu.1 hua, one_mul, abs_of_nonneg (by positivity)], sub_zero]
    have hI2 : ∫ u in b..a, |∑ k ∈ Finset.range (2 ^ m + r), walshFn k u| =
        (a - b) * ((2 : ℝ) ^ m - r) := by
      have hr_real : (r : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hr_lt.le
      exact intervalIntegral_eq_sub_mul_of_eqOn hba fun u hu ↦ by
        dsimp only
        have hu0 : 0 ≤ u := hb0.trans hu.1
        have hu_unit : u ∈ Set.Ico (0 : ℝ) 1 := ⟨hu0, hu.2.trans_le ha1⟩
        rw [hsum_split u hu_unit, sum_walshFn_two_pow_eq m hu_unit,
          ite_eq_left_iff.2 (fun h ↦ absurd hu.2 h), walshFn_two_pow_of_half_le hu.1 hu.2,
          hinner_const u hu0 hu.2, neg_one_mul, ← sub_eq_add_neg,
          abs_of_nonneg (sub_nonneg.2 hr_real)]
    have hI12 : (∫ u in (0 : ℝ)..b, |∑ k ∈ Finset.range (2 ^ m + r), walshFn k u|) +
        ∫ u in b..a, |∑ k ∈ Finset.range (2 ^ m + r), walshFn k u| = 1 := by
      rw [hI1, hI2, show a = 2 * b by dsimp only [a, b]; rw [pow_succ]; field_simp]
      dsimp only [b]; field_simp; ring
    have hI3 : ∫ u in a..1, |∑ k ∈ Finset.range (2 ^ m + r), walshFn k u| =
        ∫ u in a..1, |∑ k ∈ Finset.range r, walshFn k u| := by
      rw [intervalIntegral.integral_of_le ha1, intervalIntegral.integral_of_le ha1,
        ← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
      refine setIntegral_congr_fun measurableSet_Ico fun u hu ↦ ?_
      have hu_unit : u ∈ Set.Ico (0 : ℝ) 1 := ⟨(hb0.trans hba).trans hu.1, hu.2⟩
      rw [hsum_split u hu_unit, sum_walshFn_two_pow_eq m hu_unit,
        ite_eq_right_iff.2 (fun h ↦ absurd h (not_lt.2 hu.1)), zero_add, abs_mul, abs_walshFn,
        one_mul]
    have hIr :
        ∫ u in (0 : ℝ)..a, |∑ k ∈ Finset.range r, walshFn k u| = (r : ℝ) / (2 : ℝ) ^ m := by
      rw [intervalIntegral_eq_sub_mul_of_eqOn (hb0.trans hba) fun u hu ↦ by
        dsimp only; rw [hinner_const u hu.1 hu.2, abs_of_nonneg (Nat.cast_nonneg r)], sub_zero]
      dsimp only [a]; ring
    have hLr : walshLebesgueConst r = (r : ℝ) / (2 : ℝ) ^ m +
        ∫ u in a..1, |∑ k ∈ Finset.range r, walshFn k u| := by
      rw [walshLebesgueConst_eq_integral_sum, ← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_abs_sum_subinterval le_rfl (hb0.trans hba) ha1)
        (intervalIntegrable_abs_sum_subinterval (hb0.trans hba) ha1 le_rfl), hIr]
    rw [walshLebesgueConst_eq_integral_sum,
      ← intervalIntegral.integral_add_adjacent_intervals (hint1.trans hint2) hint3,
      ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hI12, hI3]
    linarith

private lemma sum_two_pow_lt_of_lt {m : ℕ} {s : Finset ℕ} (hs : ∀ a ∈ s, a < m) :
    ∑ a ∈ s, 2 ^ a < 2 ^ m := by
  have hgeom : ∑ a ∈ Finset.range m, 2 ^ a + 1 = 2 ^ m := by
    clear hs s
    induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, pow_succ']; omega
  have hle := Finset.sum_le_sum_of_subset (f := (2 ^ ·))
    (fun a ha ↦ Finset.mem_range.2 (hs a ha))
  omega

/-- Fine's binary formula (`thm:fine`, eq. `(1)`) indexed by a finite set of distinct binary
exponents `s : Finset ℕ`. -/
theorem walshLebesgueConst_eq_fine_finset {n : ℕ} {s : Finset ℕ}
    (hn : n = ∑ a ∈ s, 2 ^ a) :
    walshLebesgueConst n =
      (s.card : ℝ) -
        ∑ b ∈ s, ∑ a ∈ s.filter (· < b), (2 : ℝ) ^ ((a : ℤ) - (b : ℤ)) := by
  induction hk : s.card generalizing n s with
  | zero => rw [Finset.card_eq_zero.1 hk] at hn ⊢; simp [hn]
  | succ k ih =>
    have hs_ne : s.Nonempty := Finset.card_pos.1 (by omega)
    set m : ℕ := s.max' hs_ne
    have hm_mem : m ∈ s := Finset.max'_mem s hs_ne
    set s' : Finset ℕ := s.erase m
    have hs'_card : s'.card = k := by rw [Finset.card_erase_of_mem hm_mem, hk, Nat.add_sub_cancel]
    have hm_lt : ∀ a ∈ s', a < m := fun a ha ↦ lt_of_le_of_ne
      (Finset.le_max' s a (Finset.mem_of_mem_erase ha)) (Finset.ne_of_mem_erase ha)
    have hinsert : insert m s' = s := Finset.insert_erase hm_mem
    have hm_not : m ∉ s' := Finset.notMem_erase m s
    set r : ℕ := ∑ a ∈ s', 2 ^ a
    have hr_lt : r < 2 ^ m := sum_two_pow_lt_of_lt hm_lt
    have hn_split : n = 2 ^ m + r := by rw [hn, ← hinsert, Finset.sum_insert hm_not]
    rw [hn_split, walshLebesgueConst_two_pow_add hr_lt.le, ih (n := r) rfl hs'_card]
    have hr_div : (r : ℝ) / (2 : ℝ) ^ m = ∑ a ∈ s', (2 : ℝ) ^ ((a : ℤ) - (m : ℤ)) := by
      dsimp only [r]; rw [Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast (2 : ℝ) a, ← zpow_natCast (2 : ℝ) m,
        ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
    have hsum_split :
        ∑ b ∈ s, ∑ a ∈ s.filter (· < b), (2 : ℝ) ^ ((a : ℤ) - (b : ℤ)) =
          (∑ a ∈ s', (2 : ℝ) ^ ((a : ℤ) - (m : ℤ))) +
            ∑ b ∈ s', ∑ a ∈ s'.filter (· < b), (2 : ℝ) ^ ((a : ℤ) - (b : ℤ)) := by
      conv_lhs => rw [← hinsert, Finset.sum_insert hm_not]
      have htop : s.filter (· < m) = s' := by
        ext a; simp only [Finset.mem_filter, s', Finset.mem_erase]
        exact ⟨fun ⟨ha, ham⟩ ↦ ⟨ham.ne, ha⟩,
          fun ⟨hne, ha⟩ ↦ ⟨ha, hm_lt a (Finset.mem_erase.2 ⟨hne, ha⟩)⟩⟩
      have hrest : ∀ b ∈ s', s.filter (· < b) = s'.filter (· < b) := fun b hb ↦ by
        have hbm : b < m := hm_lt b hb
        ext a; simp only [Finset.mem_filter, s', Finset.mem_erase]
        refine ⟨fun ⟨ha, hab⟩ ↦ ⟨⟨fun h ↦ by subst h; exact absurd hab (not_lt.2 hbm.le), ha⟩,
          hab⟩, fun ⟨⟨_, ha⟩, hab⟩ ↦ ⟨ha, hab⟩⟩
      rw [hinsert, htop]
      congr 1; exact Finset.sum_congr rfl fun b hb ↦ by rw [hrest b hb]
    rw [hr_div, hsum_split]; push_cast; ring

/-- Fine's binary formula (`thm:fine`, eq. `(1)`): for `n = ∑ i : Fin ν, 2 ^ exps i` with
strictly decreasing exponents `exps 0 > exps 1 > ... > exps (ν - 1) ≥ 0`,
`L_n = ν - ∑_{j < i} 2^{exps i - exps j}`. -/
theorem walshLebesgueConst_eq_fine_sum {n ν : ℕ} (exps : Fin ν → ℕ)
    (hexps : StrictAnti exps) (hn : n = ∑ i : Fin ν, 2 ^ exps i) :
    walshLebesgueConst n =
      (ν : ℝ) -
        ∑ j : Fin ν, ∑ i ∈ Finset.Ioi j, (2 : ℝ) ^ ((exps i : ℤ) - (exps j : ℤ)) := by
  set s : Finset ℕ := Finset.univ.image exps
  have hinj : Function.Injective exps := hexps.injective
  have hs_card : s.card = ν := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hn_s : n = ∑ a ∈ s, 2 ^ a := by rw [hn, Finset.sum_image (fun x _ y _ h ↦ hinj h)]
  rw [walshLebesgueConst_eq_fine_finset hn_s, hs_card]
  congr 1
  rw [Finset.sum_image (fun x _ y _ h ↦ hinj h)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfilter : s.filter (· < exps j) = (Finset.Ioi j).image exps := by
    ext a
    simp only [s, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Ioi]
    constructor
    · rintro ⟨⟨i, rfl⟩, hij⟩; exact ⟨i, hexps.lt_iff_gt.1 hij, rfl⟩
    · rintro ⟨i, hij, rfl⟩; exact ⟨⟨i, rfl⟩, hexps.lt_iff_gt.2 hij⟩
  rw [hfilter, Finset.sum_image (fun x _ y _ h ↦ hinj h)]

/-! ### 3. Béjian–Faure Nearest-Integer Dyadic Sum and Theorem 1 Item 1 -/

/-- The Béjian–Faure nearest-integer dyadic series `∑_{r=1}^∞ ‖n / 2^r‖`. -/
noncomputable def nearestIntDyadicSum (n : ℕ) : ℝ :=
  ∑' r : ℕ, Real.distInt ((n : ℝ) / (2 : ℝ) ^ (r + 1))

/-- Definitional equality for `nearestIntDyadicSum`. -/
theorem nearestIntDyadicSum_def (n : ℕ) :
    nearestIntDyadicSum n = ∑' r : ℕ, Real.distInt ((n : ℝ) / (2 : ℝ) ^ (r + 1)) := by rfl

/-- The Béjian–Faure dyadic sum at `0` vanishes. -/
@[simp]
theorem nearestIntDyadicSum_zero : nearestIntDyadicSum 0 = 0 := by
  simp [nearestIntDyadicSum_def]

/-- Summability of the Béjian–Faure nearest-integer dyadic series for every `n : ℕ`. -/
theorem summable_distInt_div_two_pow (n : ℕ) :
    Summable (fun r : ℕ ↦ Real.distInt ((n : ℝ) / (2 : ℝ) ^ (r + 1))) := by
  have hgeom : Summable (fun r : ℕ ↦ ((n : ℝ) / 2) * (1 / 2 : ℝ) ^ r) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine Summable.of_nonneg_of_le (fun r ↦ Real.distInt_nonneg _) (fun r ↦ ?_) hgeom
  have hle := Real.distInt_le_abs_sub_int ((n : ℝ) / (2 : ℝ) ^ (r + 1)) 0
  rw [Int.cast_zero, sub_zero, abs_of_nonneg (by positivity)] at hle
  refine hle.trans_eq ?_
  rw [pow_succ', one_div, inv_pow]
  ring

private lemma distInt_eq_self_of_nonneg_of_le_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.distInt x = x := by
  refine le_antisymm (by simpa [abs_of_nonneg hx0] using Real.distInt_le_abs_sub_int x 0) ?_
  rw [Real.distInt_def]
  rcases le_or_gt (round x) 0 with hz | hz
  · have : (round x : ℝ) ≤ 0 := by exact_mod_cast hz
    exact (le_sub_self_iff x |>.mpr this).trans (le_abs_self _)
  · have : (1 : ℝ) ≤ round x := by exact_mod_cast hz
    exact le_trans (by linarith) (neg_le_abs (x - round x))

private lemma distInt_eq_one_sub_of_half_le_of_le_one {x : ℝ} (hx0 : 1 / 2 ≤ x) (hx1 : x ≤ 1) :
    Real.distInt x = 1 - x := by
  rw [← Real.distInt_sub_one, ← Real.distInt_neg, neg_sub]
  exact distInt_eq_self_of_nonneg_of_le_half (by linarith) (by linarith)

private lemma nearestIntDyadicSum_eq_finset_of_le {n m : ℕ} (hnm : n ≤ 2 ^ m) :
    nearestIntDyadicSum n =
      ∑ r ∈ Finset.range m, Real.distInt ((n : ℝ) / (2 : ℝ) ^ (r + 1)) +
        (n : ℝ) / (2 : ℝ) ^ m := by
  rw [nearestIntDyadicSum_def, ← (summable_distInt_div_two_pow n).sum_add_tsum_nat_add m]
  congr 1
  have htail : ∀ k : ℕ, Real.distInt ((n : ℝ) / (2 : ℝ) ^ (k + m + 1)) =
      ((n : ℝ) / (2 : ℝ) ^ (m + 1)) * (1 / 2 : ℝ) ^ k := fun k ↦ by
    have hle_half : (n : ℝ) / (2 : ℝ) ^ (k + m + 1) ≤ 1 / 2 :=
      (div_le_div_iff₀ (by positivity) (by norm_num)).2 <| by
        have hle : 2 * n ≤ 2 ^ (k + m + 1) :=
          (Nat.mul_le_mul_left 2 hnm).trans <| (pow_succ' 2 m).symm.le.trans <|
            Nat.pow_le_pow_right (by norm_num) (by omega)
        exact_mod_cast (by linarith : n * 2 ≤ 1 * 2 ^ (k + m + 1))
    rw [distInt_eq_self_of_nonneg_of_le_half (by positivity) hle_half,
      show k + m + 1 = (m + 1) + k by omega, pow_add, one_div, inv_pow]
    ring
  simp_rw [htail, tsum_mul_left]
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num), pow_succ']
  ring

/-- Finite truncation of the Béjian–Faure nearest-integer dyadic sum (`main.tex` L153-155):
for `1 ≤ n ≤ 2 ^ m`, `∑' r, ‖n / 2^(r+1)‖ = ∑ r < m, ‖n / 2^(r+1)‖ + n / 2^m`. -/
theorem nearestIntDyadicSum_eq_finset {n m : ℕ} (_hn : 1 ≤ n) (hnm : n ≤ 2 ^ m) :
    nearestIntDyadicSum n =
      ∑ r ∈ Finset.range m, Real.distInt ((n : ℝ) / (2 : ℝ) ^ (r + 1)) +
        (n : ℝ) / (2 : ℝ) ^ m :=
  nearestIntDyadicSum_eq_finset_of_le hnm

/-- Even-index invariance `nearestIntDyadicSum (2 * n) = nearestIntDyadicSum n`. -/
theorem nearestIntDyadicSum_two_mul (n : ℕ) :
    nearestIntDyadicSum (2 * n) = nearestIntDyadicSum n := by
  rw [nearestIntDyadicSum_def, (summable_distInt_div_two_pow (2 * n)).tsum_eq_zero_add]
  have h0 : Real.distInt (((2 * n : ℕ) : ℝ) / (2 : ℝ) ^ (0 + 1)) = 0 := by
    rw [show ((2 * n : ℕ) : ℝ) / (2 : ℝ) ^ (0 + 1) = (n : ℝ) by push_cast; ring,
      Real.distInt_natCast]
  have hshift : (fun k : ℕ ↦ Real.distInt (((2 * n : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1 + 1))) =
      fun k : ℕ ↦ Real.distInt ((n : ℝ) / (2 : ℝ) ^ (k + 1)) := by
    ext k; congr 1; push_cast; rw [pow_succ']; ring
  rw [h0, zero_add, hshift, ← nearestIntDyadicSum_def]

private lemma distInt_two_mul_add_one_term (n k : ℕ) :
    Real.distInt (((2 * n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 2)) =
      (Real.distInt ((n : ℝ) / (2 : ℝ) ^ (k + 1)) +
        Real.distInt (((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1))) / 2 := by
  set M : ℕ := 2 ^ (k + 1)
  set q : ℕ := n / M
  set s : ℕ := n % M
  have hn_eq : n = q * M + s := by rw [mul_comm]; exact (Nat.div_add_mod n M).symm
  have hs_lt : s < M := Nat.mod_lt n (by positivity)
  have h1 : (n : ℝ) / (2 : ℝ) ^ (k + 1) = (s : ℝ) / (2 : ℝ) ^ (k + 1) + (q : ℤ) := by
    rw [hn_eq]; push_cast [M]; field_simp; ring
  have h2 : ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1) =
      ((s + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1) + (q : ℤ) := by
    rw [hn_eq]; push_cast [M]; field_simp; ring
  have h3 : ((2 * n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 2) =
      ((2 * s + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 2) + (q : ℤ) := by
    rw [hn_eq]; push_cast [M]; rw [pow_succ']; field_simp; ring
  rw [h1, h2, h3, Real.distInt_add_intCast, Real.distInt_add_intCast, Real.distInt_add_intCast]
  have hlo : ∀ a m : ℕ, a * 2 ≤ 1 * 2 ^ m →
      Real.distInt ((a : ℝ) / (2 : ℝ) ^ m) = (a : ℝ) / (2 : ℝ) ^ m := fun a m h ↦
    distInt_eq_self_of_nonneg_of_le_half (by positivity)
      ((div_le_div_iff₀ (by positivity) (by norm_num)).2 (by exact_mod_cast h))
  have hhi : ∀ a m : ℕ, 1 * 2 ^ m ≤ a * 2 → a ≤ 2 ^ m →
      Real.distInt ((a : ℝ) / (2 : ℝ) ^ m) = 1 - (a : ℝ) / (2 : ℝ) ^ m := fun a m h1 h2 ↦
    distInt_eq_one_sub_of_half_le_of_le_one
      ((div_le_div_iff₀ (by norm_num) (by positivity)).2 (by exact_mod_cast h1))
      ((div_le_one (by positivity)).2 (by exact_mod_cast h2))
  rcases lt_or_ge s (2 ^ k) with hs_half | hs_half
  · rw [hlo s (k + 1) (by rw [pow_succ']; omega),
      hlo (s + 1) (k + 1) (by rw [pow_succ']; omega),
      hlo (2 * s + 1) (k + 2) (by rw [pow_succ', pow_succ']; omega), pow_succ']
    push_cast; ring
  · rw [hhi s (k + 1) (by rw [pow_succ']; omega) hs_lt.le,
      hhi (s + 1) (k + 1) (by rw [pow_succ']; omega) hs_lt,
      hhi (2 * s + 1) (k + 2) (by rw [pow_succ', pow_succ']; omega)
        (by rw [pow_succ']; omega), pow_succ']
    push_cast; ring

/-- Odd-index recurrence for `nearestIntDyadicSum`:
`L*(2n+1) = (1 + L*(n) + L*(n+1)) / 2`. -/
theorem nearestIntDyadicSum_two_mul_add_one (n : ℕ) :
    nearestIntDyadicSum (2 * n + 1) =
      (1 + nearestIntDyadicSum n + nearestIntDyadicSum (n + 1)) / 2 := by
  rw [nearestIntDyadicSum_def, (summable_distInt_div_two_pow (2 * n + 1)).tsum_eq_zero_add]
  have h0 : Real.distInt (((2 * n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (0 + 1)) = 1 / 2 := by
    rw [show ((2 * n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (0 + 1) = (1 / 2 : ℝ) + (n : ℤ) by push_cast; ring,
      Real.distInt_add_intCast]
    exact distInt_eq_self_of_nonneg_of_le_half (by norm_num) le_rfl
  have hshift :
      (fun k : ℕ ↦ Real.distInt (((2 * n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1 + 1))) =
        fun k : ℕ ↦ (Real.distInt ((n : ℝ) / (2 : ℝ) ^ (k + 1)) +
          Real.distInt (((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1))) * (1 / 2 : ℝ) := by
    ext k; rw [distInt_two_mul_add_one_term n k]; ring
  rw [h0, hshift, tsum_mul_right,
    (summable_distInt_div_two_pow n).tsum_add (summable_distInt_div_two_pow (n + 1)),
    ← nearestIntDyadicSum_def, ← nearestIntDyadicSum_def]
  ring

private lemma nearestIntDyadicSum_two_pow (m : ℕ) : nearestIntDyadicSum (2 ^ m) = 1 := by
  induction m with
  | zero => simpa using nearestIntDyadicSum_eq_finset_of_le (n := 1) (m := 0) (by norm_num)
  | succ k ih => rw [pow_succ', nearestIntDyadicSum_two_mul, ih]

/-- Dyadic splitting identity for `nearestIntDyadicSum`:
`nearestIntDyadicSum (2 ^ m + r) = 1 + nearestIntDyadicSum r - r / 2 ^ m` for `r ≤ 2 ^ m`. -/
theorem nearestIntDyadicSum_two_pow_add {m r : ℕ} (hr : r ≤ 2 ^ m) :
    nearestIntDyadicSum (2 ^ m + r) = 1 + nearestIntDyadicSum r - (r : ℝ) / (2 : ℝ) ^ m := by
  rcases Nat.eq_zero_or_pos r with rfl | _
  · simp [nearestIntDyadicSum_two_pow m]
  · have h_le1 : 2 ^ m + r ≤ 2 ^ (m + 1) := by rw [pow_succ']; omega
    rw [nearestIntDyadicSum_eq_finset_of_le h_le1, nearestIntDyadicSum_eq_finset_of_le hr,
      Finset.sum_range_succ]
    have hfront :
        ∑ k ∈ Finset.range m, Real.distInt (((2 ^ m + r : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1)) =
          ∑ k ∈ Finset.range m, Real.distInt ((r : ℝ) / (2 : ℝ) ^ (k + 1)) :=
      Finset.sum_congr rfl fun k hk ↦ by
        have hpow : 2 ^ m = 2 ^ (m - (k + 1)) * 2 ^ (k + 1) := by
          rw [← pow_add, Nat.sub_add_cancel (Finset.mem_range.1 hk)]
        rw [show ((2 ^ m + r : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1) =
          (r : ℝ) / (2 : ℝ) ^ (k + 1) + ((2 ^ (m - (k + 1)) : ℕ) : ℤ) by
          conv_lhs => rw [hpow]
          push_cast; field_simp; ring, Real.distInt_add_intCast]
    have htail : ((2 ^ m + r : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1) =
        1 / 2 + (r : ℝ) / (2 : ℝ) ^ (m + 1) := by push_cast; rw [pow_succ']; field_simp
    have hr_le : (r : ℝ) / (2 : ℝ) ^ (m + 1) ≤ 1 / 2 :=
      (div_le_div_iff₀ (by positivity) (by norm_num)).2
        (by exact_mod_cast (by rw [pow_succ']; omega : r * 2 ≤ 1 * 2 ^ (m + 1)))
    have hlast : Real.distInt (((2 ^ m + r : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1)) =
        1 - (1 / 2 + (r : ℝ) / (2 : ℝ) ^ (m + 1)) := by
      rw [htail]
      exact distInt_eq_one_sub_of_half_le_of_le_one
        (by linarith [show (0 : ℝ) ≤ (r : ℝ) / (2 : ℝ) ^ (m + 1) by positivity]) (by linarith)
    rw [hfront, hlast, htail]; ring

/-- Béjian–Faure representation of the Walsh Lebesgue constant (`main.tex` L152-156):
`L_n = ∑_{r=1}^∞ ‖n / 2^r‖` for every `n : ℕ`. -/
theorem walshLebesgueConst_eq_nearestIntDyadicSum (n : ℕ) :
    walshLebesgueConst n = nearestIntDyadicSum n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ k =>
      set m : ℕ := Nat.log 2 (k + 1)
      have hm_le : 2 ^ m ≤ k + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero k)
      have hm_lt : k + 1 < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) (k + 1)
      set r : ℕ := (k + 1) - 2 ^ m
      have hr_lt : r < 2 ^ m := by rw [pow_succ'] at hm_lt; omega
      have hpos : 0 < 2 ^ m := by positivity
      have hr_lt_n : r < k + 1 := by omega
      rw [(Nat.add_sub_of_le hm_le).symm, walshLebesgueConst_two_pow_add hr_lt.le,
        nearestIntDyadicSum_two_pow_add hr_lt.le, ih r hr_lt_n]

/-- Fine's Theorem 1 Item 1 (`thm:fine` Item 1, L90): `L_{2n} = L_n`. -/
theorem walshLebesgueConst_two_mul (n : ℕ) :
    walshLebesgueConst (2 * n) = walshLebesgueConst n := by
  rw [walshLebesgueConst_eq_nearestIntDyadicSum, walshLebesgueConst_eq_nearestIntDyadicSum,
    nearestIntDyadicSum_two_mul]

/-- Fine's Theorem 1 Item 1 (`thm:fine` Item 1, L90): `L_{2n+1} = (1 + L_n + L_{n+1}) / 2`. -/
theorem walshLebesgueConst_two_mul_add_one (n : ℕ) :
    walshLebesgueConst (2 * n + 1) =
      (1 + walshLebesgueConst n + walshLebesgueConst (n + 1)) / 2 := by
  rw [walshLebesgueConst_eq_nearestIntDyadicSum, walshLebesgueConst_eq_nearestIntDyadicSum,
    walshLebesgueConst_eq_nearestIntDyadicSum, nearestIntDyadicSum_two_mul_add_one]

/-- Nonnegativity of every Walsh Lebesgue constant `L_n ≥ 0`. -/
theorem walshLebesgueConst_nonneg (n : ℕ) : 0 ≤ walshLebesgueConst n := by
  rw [walshLebesgueConst_eq_integral_sum]
  exact intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _

end Papers.arxiv_2412_03164
