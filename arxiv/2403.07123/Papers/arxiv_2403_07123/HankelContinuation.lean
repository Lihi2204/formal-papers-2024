module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mümün Can, Levent Kargın, Mehmet Cenkci,
   Ayhan Dil, "On certain harmonic zeta functions", arXiv:2403.07123,
   https://arxiv.org/abs/2403.07123. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_07123.Defs
public import Papers.arxiv_2403_07123.HankelIntegral
public import Papers.arxiv_2403_07123.HurwitzZetaPos

import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Generating Function, Mellin Continuation, Poles, and Laurent Series of $\zeta_{A(k)}(s)$

Formalizes the Dirichlet-series convergence, Mellin integral split, analytic continuation
(`Theorem mteo1`), meromorphicity away from $\{1, 0\} \cup \{1 - 2j : j \ge 1\}$, residues at
$s = 1, 0, 1 - 2j$, and local Laurent series expansion at $s = 1$ of $\zeta_{A(k)}(s)$ from
`C_H_Zeta.tex` (§2.2, §3).

## Main declarations

- `periodicHarmonic_nonneg`, `periodicHarmonic_le_genHarmonic`, `periodicHarmonic_le_nat`:
  positivity and upper bounds for $A_n(k)$.
- `hasSum_periodicHarmonic_pow`, `summable_periodicHarmonic_div_cpow`: generating function
  $\sum_{n=1}^\infty A_n(k) u^n = -\log(1 - u) / (1 - u^k)$ on $\|u\| < 1$ and absolute
  convergence of $\sum_{n=1}^\infty A_n(k) / n^s$ for $\mathrm{Re}(s) > 1$.
- `integrableOn_mellin_periodicHarmonic`, `integral_mellin_periodicHarmonic`,
  `integrableOn_mellin_bose_log`, `integral_mellin_bose_log`, `hasSum_zetaA`,
  `zetaA_one_hasSum_harmonic`: Mellin integral split and Dirichlet-series representation
  `HasSum (fun n ↦ A_{n+1}(k) / (n + 1)^s) (zetaA k s)` for $\mathrm{Re}(s) > 1$.
- `theorem_mteo1`, `tendsto_Gamma_one_sub_mul_hankelIntegral`,
  `zetaA_eq_hankelIntegral_of_re_nonpos`: analytic continuation formula (`mteo1`), limit of
  $\Gamma(1 - z) I(z, k)$ at positive integers, and half-plane representation for
  $\mathrm{Re}(s) \le 0$.
- `analyticOnNhd_zetaA`, `exists_analyticAt_zetaA_one`, `tendsto_zetaA_residue_one`,
  `tendsto_zetaA_residue_zero`, `tendsto_zetaA_residue_zero_eq_half`,
  `tendsto_zetaA_residue_one_sub_two_mul`, `tendsto_zetaA_residue_one_sub_two_mul_eq_bernoulli`,
  `hasSum_zetaA_laurent_at_one`: meromorphicity, explicit residues at $1, 0, 1 - 2j$, and
  convergent Laurent series around $s = 1$ on $0 < \|s - 1\| < 1$.

## Source correspondence (`C_H_Zeta.tex`)

- Eq. `gAnk` (L332), L714–753: `hasSum_periodicHarmonic_pow`, `periodicHarmonic_nonneg`,
  `periodicHarmonic_le_genHarmonic`, `summable_periodicHarmonic_div_cpow`.
- L697–776: `integrableOn_mellin_periodicHarmonic`, `integral_mellin_periodicHarmonic`,
  `integrableOn_mellin_bose_log`, `integral_mellin_bose_log`, `hasSum_zetaA`.
- Theorem `mteo1` (Eq. `2`, L353–362): `theorem_mteo1`,
  `tendsto_Gamma_one_sub_mul_hankelIntegral`, `zetaA_eq_hankelIntegral_of_re_nonpos`.
- Eq. `res1` (L785–789) & simple poles (L793–800): `analyticOnNhd_zetaA`,
  `exists_analyticAt_zetaA_one`, `tendsto_zetaA_residue_one`, `tendsto_zetaA_residue_zero`,
  `tendsto_zetaA_residue_one_sub_two_mul`.
- Eq. `azetaL` (L814–818): `hasSum_zetaA_laurent_at_one`.

## Formalization notes

None.
-/

public section

open Complex Real Filter MeasureTheory Finset
open scoped Topology

namespace Papers.arxiv_2403_07123

/-! ### 1. Bounds, Generating Function, and Dirichlet Convergence of `periodicHarmonic` -/

/-- Nonnegativity of the periodic harmonic numbers: $0 \le A_n(k)$. -/
theorem periodicHarmonic_nonneg (k n : ℕ) : 0 ≤ periodicHarmonic k n := by
  rw [periodicHarmonic_def]
  exact Finset.sum_nonneg fun j _ ↦ by positivity

/-- Harmonic upper bound $A_n(k) \le H_n$ for all $k, n \in \mathbb{N}$. -/
theorem periodicHarmonic_le_genHarmonic (k n : ℕ) :
    periodicHarmonic k n ≤ Harmonic.genHarmonic n 1 := by
  rw [periodicHarmonic_def, Harmonic.genHarmonic_def]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [Real.rpow_neg_one, ← one_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg j)
  rw [periodIndicator_def]
  split_ifs <;> norm_num

/-- Linear upper bound $A_n(k) \le n$ for all $k, n \in \mathbb{N}$. -/
theorem periodicHarmonic_le_nat (k n : ℕ) : periodicHarmonic k n ≤ (n : ℝ) := by
  rw [periodicHarmonic_def]
  calc ∑ j ∈ Finset.Icc 1 n, (periodIndicator k n j : ℝ) / (j : ℝ)
      ≤ ∑ _j ∈ Finset.Icc 1 n, (1 : ℝ) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
        have hind : (periodIndicator k n j : ℝ) ≤ 1 := by
          rw [periodIndicator_def]; split_ifs <;> norm_num
        exact (div_le_one (by positivity)).mpr (hind.trans hj1)
    _ = (n : ℝ) := by simp

private lemma dvd_sub_iff_mod_eq {k j m : ℕ} (hjm : j ≤ m) :
    k ∣ m - j ↔ j % k = m % k := by
  constructor
  · rintro ⟨q, hq⟩
    have hm : m = j + k * q := by omega
    rw [hm, Nat.add_mul_mod_self_left]
  · intro hmod
    have hj_eq := Nat.div_add_mod j k
    have hm_eq := Nat.div_add_mod m k
    have hdiv : j / k ≤ m / k := Nat.div_le_div_right hjm
    refine ⟨m / k - j / k, ?_⟩
    rw [Nat.mul_sub]
    omega

/-- Generating function of the periodic harmonic numbers: for $k \ge 1$ and $\|u\| < 1$,
$$\sum_{n=1}^\infty A_n(k) u^n = -\frac{\log(1 - u)}{1 - u^k}.$$ -/
theorem hasSum_periodicHarmonic_pow {k : ℕ} (hk : 1 ≤ k) {u : ℂ} (hu : ‖u‖ < 1) :
    HasSum (fun n : ℕ ↦ (periodicHarmonic k (n + 1) : ℂ) * u ^ (n + 1))
      (-Complex.log (1 - u) / (1 - u ^ k)) := by
  let a : ℕ → ℂ := fun j ↦ u ^ j / (j : ℂ)
  let b : ℕ → ℂ := fun m ↦ if k ∣ m then u ^ m else 0
  have ha_sum : HasSum a (-Complex.log (1 - u)) := Complex.hasSum_taylorSeries_neg_log hu
  have ha_norm : Summable (fun j : ℕ ↦ ‖a j‖) := by
    refine (summable_geometric_of_lt_one (norm_nonneg u) hu).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun j ↦ ?_
    dsimp only [a]
    rcases eq_or_ne j 0 with rfl | hj
    · simp
    · rw [norm_div, norm_pow, Complex.norm_natCast]
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hj
      exact div_le_self (pow_nonneg (norm_nonneg u) j) hj1
  have huk : ‖u ^ k‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg u) hu (by omega)
  have hphi_inj : Function.Injective (fun r : ℕ ↦ k * r) :=
    fun _ _ h ↦ mul_left_cancel₀ (by omega : k ≠ 0) h
  have hb_supp : ∀ m : ℕ, m ∉ Set.range (fun r : ℕ ↦ k * r) → b m = 0 := by
    intro m hm
    have hndvd : ¬ k ∣ m := fun ⟨r, hr⟩ ↦ hm ⟨r, hr.symm⟩
    simp [b, hndvd]
  have hb_comp : (fun r : ℕ ↦ b (k * r)) = fun r : ℕ ↦ (u ^ k) ^ r := by
    ext r; simp [b, pow_mul]
  have hb_sum : HasSum b ((1 - u ^ k)⁻¹) := by
    rw [← hphi_inj.hasSum_iff hb_supp]
    simpa [Function.comp_def, hb_comp] using hasSum_geometric_of_norm_lt_one huk
  have hb_norm : Summable (fun m : ℕ ↦ ‖b m‖) := by
    rw [← hphi_inj.summable_iff (fun m hm ↦ by simp [hb_supp m hm])]
    exact (summable_geometric_of_lt_one (norm_nonneg (u ^ k)) huk).congr fun r ↦ by
      simp [b, pow_mul]
  have hprod := hasSum_sum_range_mul_of_summable_norm ha_norm hb_norm
  rw [ha_sum.tsum_eq, hb_sum.tsum_eq, ← div_eq_mul_inv] at hprod
  have h0 : ∑ j ∈ Finset.range (0 + 1), a j * b (0 - j) = 0 := by simp [a]
  have hshift := (hasSum_nat_add_iff' 1).mpr hprod
  rw [Finset.sum_range_one, h0, sub_zero] at hshift
  refine hshift.congr_fun fun n ↦ ?_
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n + 1 + 1)]
  have ha0 : a 0 = 0 := by simp [a]
  rw [ha0, zero_mul, zero_add, Nat.zero_add, Finset.Ico_add_one_right_eq_Icc]
  have hterm : ∑ j ∈ Finset.Icc 1 (n + 1), a j * b (n + 1 - j) =
      (∑ j ∈ Finset.Icc 1 (n + 1),
        ((periodIndicator k (n + 1) j : ℂ) / (j : ℂ))) * u ^ (n + 1) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ n + 1 := (Finset.mem_Icc.mp hj).2
    have hpow : u ^ j * u ^ (n + 1 - j) = u ^ (n + 1) := by
      rw [← pow_add, Nat.add_sub_cancel' hjm]
    dsimp only [a, b]
    rw [periodIndicator_def]
    by_cases hdvd : k ∣ n + 1 - j
    · have hmod : j % k = (n + 1) % k := (dvd_sub_iff_mod_eq hjm).mp hdvd
      simp only [hdvd, hmod, ↓reduceIte, Nat.cast_one, div_eq_mul_inv, one_mul]
      calc (u ^ j * (j : ℂ)⁻¹) * u ^ (n + 1 - j)
          = (u ^ j * u ^ (n + 1 - j)) * (j : ℂ)⁻¹ := by ring
        _ = (j : ℂ)⁻¹ * u ^ (n + 1) := by rw [hpow]; ring
    · have hmod : j % k ≠ (n + 1) % k := mt (dvd_sub_iff_mod_eq hjm).mpr hdvd
      simp [hdvd, hmod]
  rw [hterm, periodicHarmonic_def]
  push_cast; rfl

private lemma hasSum_periodicHarmonic_exp_neg {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 < x) :
    HasSum
      (fun n : ℕ ↦
        (periodicHarmonic k (n + 1) : ℂ) * Complex.exp (-((n + 1 + k : ℕ) : ℂ) * x))
      (Complex.exp (-(k : ℂ) * x) / (Complex.exp (-(k : ℂ) * x) - 1) *
        Complex.log (1 - Complex.exp (-x))) := by
  have hnorm : ‖Complex.exp (-(x : ℂ))‖ < 1 := by
    rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal]
    exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
  have hgen := (hasSum_periodicHarmonic_pow hk hnorm).mul_left (Complex.exp (-(k : ℂ) * x))
  have hrhs : Complex.exp (-(k : ℂ) * x) *
        (-Complex.log (1 - Complex.exp (-(x : ℂ))) / (1 - Complex.exp (-(x : ℂ)) ^ k)) =
      Complex.exp (-(k : ℂ) * x) / (Complex.exp (-(k : ℂ) * x) - 1) *
        Complex.log (1 - Complex.exp (-x)) := by
    have hexp_k : Complex.exp (-(x : ℂ)) ^ k = Complex.exp (-(k : ℂ) * x) := by
      rw [← Complex.exp_nat_mul]; congr 1; ring
    have hdiv_neg : ∀ a b : ℂ, -a / (1 - b) = a / (b - 1) := fun a b ↦ by
      rw [div_eq_mul_inv, div_eq_mul_inv, neg_mul a, ← mul_neg, ← inv_neg, neg_sub]
    rw [hexp_k, hdiv_neg]
    ring
  rw [hrhs] at hgen
  refine hgen.congr_fun fun n ↦ ?_
  have hexp_n : Complex.exp (-(x : ℂ)) ^ (n + 1) = Complex.exp (-((n + 1 : ℕ) : ℂ) * x) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [hexp_n, mul_left_comm, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- Absolute summability of $\sum_{n=1}^\infty \frac{A_n(k)}{n^s}$ for $k \ge 1$ and
$\mathrm{Re}(s) > 1$. -/
theorem summable_norm_periodicHarmonic_div_cpow {k : ℕ} (_hk : 1 ≤ k) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ ↦ ‖(periodicHarmonic k (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s‖) := by
  let δ : ℝ := min (1 / 2 : ℝ) ((s.re - 1) / 2)
  have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hδs : δ ≤ (s.re - 1) / 2 := min_le_right _ _
  have hrpow_sum : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ (s.re - δ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by linarith)).comp_injective (add_left_injective 1)
  refine (hrpow_sum.mul_left δ⁻¹).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hA_le : periodicHarmonic k (n + 1) ≤ ((n + 1 : ℕ) : ℝ) ^ δ / δ :=
    calc periodicHarmonic k (n + 1)
        ≤ Harmonic.genHarmonic (n + 1) 1 := periodicHarmonic_le_genHarmonic k (n + 1)
      _ ≤ Harmonic.genHarmonic (n + 1) (1 - δ) :=
          Harmonic.genHarmonic_anti_right (n + 1) (by linarith)
      _ ≤ ((n + 1 : ℕ) : ℝ) ^ (1 - (1 - δ)) / (1 - (1 - δ)) :=
          Harmonic.genHarmonic_le_rpow_div_one_sub (n + 1) (by linarith) (by linarith)
      _ = ((n + 1 : ℕ) : ℝ) ^ δ / δ := by ring_nf
  have hnorm_eq : ‖(periodicHarmonic k (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s‖ =
      periodicHarmonic k (n + 1) / ((n + 1 : ℕ) : ℝ) ^ s.re := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (periodicHarmonic_nonneg k (n + 1)),
      ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
  rw [hnorm_eq]
  calc periodicHarmonic k (n + 1) / ((n + 1 : ℕ) : ℝ) ^ s.re
      ≤ (((n + 1 : ℕ) : ℝ) ^ δ / δ) / ((n + 1 : ℕ) : ℝ) ^ s.re :=
        div_le_div_of_nonneg_right hA_le (Real.rpow_nonneg hn_pos.le _)
    _ = δ⁻¹ * (((n + 1 : ℕ) : ℝ) ^ (s.re - δ))⁻¹ := by
        have hr : ((n + 1 : ℕ) : ℝ) ^ δ * (((n + 1 : ℕ) : ℝ) ^ s.re)⁻¹ =
            (((n + 1 : ℕ) : ℝ) ^ (s.re - δ))⁻¹ := by
          rw [← Real.rpow_neg hn_pos.le, ← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos]
          congr 1; ring
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, mul_comm δ⁻¹, ← mul_assoc, hr, mul_comm]

/-- Dirichlet series convergence: $\sum_{n=1}^\infty \frac{A_n(k)}{n^s}$ is summable for
$k \ge 1$ and $\mathrm{Re}(s) > 1$. -/
theorem summable_periodicHarmonic_div_cpow {k : ℕ} (hk : 1 ≤ k) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ ↦ (periodicHarmonic k (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s) :=
  Summable.of_norm (summable_norm_periodicHarmonic_div_cpow hk hs)

/-! ### 2. Mellin Split and Dirichlet Series Representation of `zetaA` -/

private noncomputable def boseKernel (k : ℕ) (x : ℝ) : ℂ :=
  Complex.exp (-(k : ℂ) * x) / (1 - Complex.exp (-(k : ℂ) * x))

private lemma boseKernel_ofReal {k : ℕ} {x : ℝ} :
    boseKernel k x = ((Real.exp (-(k : ℝ) * x) / (1 - Real.exp (-(k : ℝ) * x)) : ℝ) : ℂ) := by
  dsimp only [boseKernel]
  push_cast [Complex.ofReal_exp]
  rfl

private lemma boseKernel_norm_le_inv {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 < x) :
    ‖boseKernel k x‖ ≤ x⁻¹ := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkx : 0 < (k : ℝ) * x := by positivity
  have hexp_pos : 0 < Real.exp ((k : ℝ) * x) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hkx)
  have h1 : x ≤ Real.exp ((k : ℝ) * x) - 1 := by
    have := Real.add_one_le_exp ((k : ℝ) * x)
    nlinarith
  have hden : 0 < 1 - Real.exp (-(k : ℝ) * x) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  rw [boseKernel_ofReal, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le hden.le)]
  have heq : Real.exp (-(k : ℝ) * x) / (1 - Real.exp (-(k : ℝ) * x)) =
      (Real.exp ((k : ℝ) * x) - 1)⁻¹ := by
    rw [neg_mul, Real.exp_neg]
    field_simp [(Real.exp_pos ((k : ℝ) * x)).ne', hexp_pos.ne', hden.ne']
  rw [heq]
  exact inv_anti₀ hx h1

private lemma boseKernel_norm_le_exp_tail {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 1 ≤ x) :
    ‖boseKernel k x‖ ≤ (1 - Real.exp (-1))⁻¹ * Real.exp (-x) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hden0 : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hden : 1 - Real.exp (-1) ≤ 1 - Real.exp (-(k : ℝ) * x) := by
    linarith [Real.exp_le_exp.mpr (by nlinarith : -(k : ℝ) * x ≤ -1)]
  have hexp : Real.exp (-(k : ℝ) * x) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by nlinarith)
  rw [boseKernel_ofReal, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le (by linarith))]
  rw [inv_mul_eq_div]
  exact div_le_div₀ (Real.exp_pos _).le hexp hden0 hden

private lemma continuousOn_boseKernel {k : ℕ} (hk : 1 ≤ k) :
    ContinuousOn (boseKernel k) (Set.Ioi 0) := by
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦ ?_
  have hk_pos : (0 : ℝ) < k := by positivity
  have hlt : Real.exp (-(k : ℝ) * x) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith [mul_pos hk_pos hx])
  have hne : ((1 - Real.exp (-(k : ℝ) * x) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by linarith)
  simpa [Complex.ofReal_exp] using hne

private lemma boseKernel_isBigO_nhdsGT_zero {k : ℕ} (hk : 1 ≤ k) :
    boseKernel k =O[𝓝[>] 0] (fun x : ℝ ↦ x ^ (-(1 : ℝ))) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hx.le _), Real.rpow_neg_one]
  exact boseKernel_norm_le_inv hk hx

private lemma boseKernel_isBigO_atTop {k : ℕ} (hk : 1 ≤ k) :
    boseKernel k =O[atTop] (fun x : ℝ ↦ Real.exp (-x)) := by
  refine Asymptotics.IsBigO.of_bound (1 - Real.exp (-1))⁻¹ ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact boseKernel_norm_le_exp_tail hk hx

private lemma boseKernel_isBigO_rpow_atTop {k : ℕ} (hk : 1 ≤ k) (a : ℝ) :
    boseKernel k =O[atTop] (fun x : ℝ ↦ x ^ (-a)) :=
  (boseKernel_isBigO_atTop hk).trans
    (by simpa [neg_one_mul] using (isLittleO_exp_neg_mul_rpow_atTop zero_lt_one (-a)).isBigO)

private lemma hasMellin_boseKernel_one {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * boseKernel 1 t) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * boseKernel 1 t =
        Complex.Gamma s * riemannZeta s := by
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  have hint : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * boseKernel 1 t) (Set.Ioi 0) :=
    mellinConvergent_of_isBigO_rpow
      ((continuousOn_boseKernel le_rfl).locallyIntegrableOn measurableSet_Ioi)
      (boseKernel_isBigO_rpow_atTop le_rfl (s.re + 1)) (by linarith)
      (boseKernel_isBigO_nhdsGT_zero le_rfl) hs
  refine ⟨hint, ?_⟩
  let G : ℕ → ℝ → ℂ := fun n t ↦
    (t : ℂ) ^ (s - 1) * Complex.exp (-((n + 1 : ℕ) : ℂ) * (t : ℂ))
  have hG_int : ∀ n : ℕ, Integrable (G n) (volume.restrict (Set.Ioi 0)) := fun n ↦ by
    have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    refine (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hs0 hn1).mono'
      (((continuousOn_of_forall_continuousAt fun t ht ↦
        (Complex.continuousAt_ofReal_cpow_const t (s - 1) (.inr (ne_of_gt ht))).mul
          (by fun_prop))).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    dsimp only [G]
    have hexp_re : (-((n + 1 : ℕ) : ℂ) * (t : ℂ)).re = -(((n + 1 : ℕ) : ℝ) * t) := by
      simp [Complex.mul_re]; ring
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re,
      Complex.norm_exp, hexp_re]
  have hG_norm_val : ∀ n : ℕ,
      ∫ t in Set.Ioi (0 : ℝ), ‖G n t‖ =
        Real.Gamma s.re * (1 / ((n + 1 : ℕ) : ℝ) ^ s.re) := fun n ↦ by
    have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hcongr : ∫ t in Set.Ioi (0 : ℝ), ‖G n t‖ =
        ∫ t in Set.Ioi (0 : ℝ), t ^ (s.re - 1) * Real.exp (-(((n + 1 : ℕ) : ℝ) * t)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      dsimp only [G]
      have hexp_re : (-((n + 1 : ℕ) : ℂ) * (t : ℂ)).re = -(((n + 1 : ℕ) : ℝ) * t) := by
        simp [Complex.mul_re]; ring
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re,
        Complex.norm_exp, hexp_re]
    rw [hcongr, Real.integral_rpow_mul_exp_neg_mul_Ioi hs0 hn1,
      Real.div_rpow zero_le_one hn1.le, Real.one_rpow]
    ring
  have hrpow_sum : Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ s.re) := by
    have h := (Real.summable_nat_rpow_inv.mpr hs).comp_injective (add_left_injective 1)
    simpa [one_div, Function.comp_def] using h
  have hG_norm_sum : Summable (fun n : ℕ ↦ ∫ t in Set.Ioi (0 : ℝ), ‖G n t‖) := by
    simp_rw [hG_norm_val]
    exact hrpow_sum.mul_left _
  have htsum := MeasureTheory.integral_tsum_of_summable_integral_norm hG_int hG_norm_sum
  have hpoint : ∀ t ∈ Set.Ioi (0 : ℝ),
      (t : ℂ) ^ (s - 1) * boseKernel 1 t = ∑' n : ℕ, G n t := fun t (ht : 0 < t) ↦ by
    have hlt : ‖Complex.exp (-(t : ℂ))‖ < 1 := by
      rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal]
      exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
    have hgeom := (hasSum_geometric_of_norm_lt_one hlt).mul_left
      ((t : ℂ) ^ (s - 1) * Complex.exp (-(t : ℂ)))
    rw [← div_eq_mul_inv] at hgeom
    have hcongr : HasSum (G · t)
        ((t : ℂ) ^ (s - 1) * Complex.exp (-(t : ℂ)) / (1 - Complex.exp (-(t : ℂ)))) := by
      refine hgeom.congr_fun fun n ↦ ?_
      dsimp only [G]
      rw [← Complex.exp_nat_mul, mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [hcongr.tsum_eq]
    dsimp only [boseKernel]
    simp only [Nat.cast_one, neg_mul, one_mul]
    ring
  have hval : ∀ n : ℕ,
      ∫ t in Set.Ioi (0 : ℝ), G n t = Complex.Gamma s * (1 / ((n + 1 : ℕ) : ℂ) ^ s) := fun n ↦ by
    have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hcongr : ∫ t in Set.Ioi (0 : ℝ), G n t =
        ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) *
          Complex.exp (-((((n + 1 : ℕ) : ℝ) : ℂ) * (t : ℂ))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      dsimp only [G]; congr 2; push_cast; ring
    rw [hcongr, Complex.integral_cpow_mul_exp_neg_mul_Ioi hs0 hn1]
    have hr_ne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow_ne : ((n + 1 : ℕ) : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hr_ne)
    have h1_div : (1 / (((n + 1 : ℕ) : ℝ) : ℂ)) ^ s = 1 / ((n + 1 : ℕ) : ℂ) ^ s := by
      have hmul : (((n + 1 : ℕ) : ℂ)⁻¹) ^ s * ((n + 1 : ℕ) : ℂ) ^ s = 1 := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv,
          ← Complex.mul_cpow_ofReal_nonneg (inv_nonneg.mpr hn1.le) hn1.le s,
          ← Complex.ofReal_mul, inv_mul_cancel₀ hn1.ne', Complex.ofReal_one, Complex.one_cpow]
      rw [one_div, one_div, Complex.ofReal_natCast]
      exact mul_right_cancel₀ hpow_ne (hmul.trans (inv_mul_cancel₀ hpow_ne).symm)
    rw [h1_div, mul_comm]
  rw [setIntegral_congr_fun measurableSet_Ioi hpoint, ← htsum]
  simp_rw [hval, tsum_mul_left, Nat.cast_add, Nat.cast_one,
    ← zeta_eq_tsum_one_div_nat_add_one_cpow hs]

private lemma integral_mellin_boseKernel_one_log {s : ℂ} (hs : 1 < s.re) :
    ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * boseKernel 1 t * Complex.log t =
      deriv Complex.Gamma s * riemannZeta s + Complex.Gamma s * deriv riemannZeta s := by
  have hd_mellin := (mellin_hasDerivAt_of_isBigO_rpow (a := s.re + 1) (b := 1)
    ((continuousOn_boseKernel le_rfl).locallyIntegrableOn measurableSet_Ioi)
    (boseKernel_isBigO_rpow_atTop le_rfl (s.re + 1)) (by linarith)
    (boseKernel_isBigO_nhdsGT_zero le_rfl) hs).2
  have hev : mellin (boseKernel 1) =ᶠ[𝓝 s] fun z : ℂ ↦ Complex.Gamma z * riemannZeta z := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
    simpa [mellin, smul_eq_mul] using (hasMellin_boseKernel_one hz).2
  have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs
  have hsneg : ∀ m : ℕ, s ≠ -(m : ℂ) := fun m hm ↦ by
    have hre := congrArg Complex.re hm
    simp only [Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hd_prod : HasDerivAt (fun z : ℂ ↦ Complex.Gamma z * riemannZeta z)
      (deriv Complex.Gamma s * riemannZeta s + Complex.Gamma s * deriv riemannZeta s) s :=
    (Complex.differentiableAt_Gamma s hsneg).hasDerivAt.mul
      (differentiableAt_riemannZeta hs1).hasDerivAt
  have hd_eq := (hd_mellin.congr_of_eventuallyEq hev.symm).deriv.symm.trans hd_prod.deriv
  rw [mellin] at hd_eq
  calc ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * boseKernel 1 t * Complex.log t
      = ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * (Real.log t • boseKernel 1 t) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
        rw [Complex.real_smul, Complex.ofReal_log ht.le]; ring
    _ = deriv Complex.Gamma s * riemannZeta s + Complex.Gamma s * deriv riemannZeta s := hd_eq

/-- Integrability on $(0, \infty)$ of the logarithmic Bose–Einstein Mellin integrand
$x^{s-1} \frac{e^{-kx}}{1 - e^{-kx}} \log x$ for $k \ge 1$ and $\mathrm{Re}(s) > 1$. -/
theorem integrableOn_mellin_bose_log {k : ℕ} (hk : 1 ≤ k) {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn
      (fun x : ℝ ↦
        (x : ℂ) ^ (s - 1) * (Complex.exp (-(k : ℂ) * x) / (1 - Complex.exp (-(k : ℂ) * x))) *
          Complex.log x)
      (Set.Ioi 0) := by
  let b : ℝ := (1 + s.re) / 2
  have hb_top : (fun x : ℝ ↦ Real.log x • boseKernel k x) =O[atTop] (· ^ (-(s.re + 1))) :=
    isBigO_rpow_top_log_smul (by linarith) (boseKernel_isBigO_rpow_atTop hk (s.re + 2))
  have hb_bot : (fun x : ℝ ↦ Real.log x • boseKernel k x) =O[𝓝[>] 0] (· ^ (-b)) :=
    isBigO_rpow_zero_log_smul (by dsimp [b]; linarith) (boseKernel_isBigO_nhdsGT_zero hk)
  have hloc : LocallyIntegrableOn (fun x : ℝ ↦ Real.log x • boseKernel k x) (Set.Ioi 0) :=
    ((continuousOn_of_forall_continuousAt fun x hx ↦
      (Complex.continuous_ofReal.continuousAt.comp
        (Real.continuousAt_log (Set.mem_Ioi.mp hx).ne'))).smul
      (continuousOn_boseKernel hk)).locallyIntegrableOn measurableSet_Ioi
  have hm := mellinConvergent_of_isBigO_rpow hloc hb_top (by linarith) hb_bot
    (by dsimp [b]; linarith)
  refine hm.congr_fun (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [smul_eq_mul, Complex.real_smul, Complex.ofReal_log hx.le]
  dsimp only [boseKernel]; ring

/-- Second Mellin integral in `C_H_Zeta.tex` (L762–775): for $k \ge 1$ and $\mathrm{Re}(s) > 1$,
$$\int_0^\infty x^{s-1} \frac{e^{-kx}}{1 - e^{-kx}} \log x \, dx
  = k^{-s} \bigl(\Gamma'(s)\zeta(s) + \Gamma(s)\zeta'(s)
    - \log k \, \Gamma(s)\zeta(s)\bigr).$$ -/
theorem integral_mellin_bose_log {k : ℕ} (hk : 1 ≤ k) {s : ℂ} (hs : 1 < s.re) :
    ∫ x in Set.Ioi (0 : ℝ),
        (x : ℂ) ^ (s - 1) * (Complex.exp (-(k : ℂ) * x) / (1 - Complex.exp (-(k : ℂ) * x))) *
          Complex.log x =
      (k : ℂ) ^ (-s) *
        (deriv Complex.Gamma s * riemannZeta s + Complex.Gamma s * deriv riemannZeta s -
          Complex.log k * Complex.Gamma s * riemannZeta s) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  let f : ℝ → ℂ := boseKernel 1
  have hf_loc : LocallyIntegrableOn f (Set.Ioi 0) :=
    (continuousOn_boseKernel le_rfl).locallyIntegrableOn measurableSet_Ioi
  have hf_conv : MellinConvergent f s := (hasMellin_boseKernel_one hs).1
  have hflog_conv : MellinConvergent (fun t : ℝ ↦ Real.log t • f t) s :=
    (mellin_hasDerivAt_of_isBigO_rpow (a := s.re + 1) (b := 1) hf_loc
      (boseKernel_isBigO_rpow_atTop le_rfl (s.re + 1)) (by linarith)
      (boseKernel_isBigO_nhdsGT_zero le_rfl) hs).1
  have hconv1 : MellinConvergent (fun x : ℝ ↦ Real.log ((k : ℝ) * x) • f ((k : ℝ) * x)) s :=
    (MellinConvergent.comp_mul_left (f := fun t ↦ Real.log t • f t) hk_pos).mpr hflog_conv
  have hconv1' :
      IntegrableOn
        (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * (Real.log ((k : ℝ) * x) • f ((k : ℝ) * x)))
        (Set.Ioi 0) :=
    hconv1.congr_fun (fun x _ ↦ by dsimp only; rw [smul_eq_mul]) measurableSet_Ioi
  have hconv2 : MellinConvergent (fun x : ℝ ↦ f ((k : ℝ) * x)) s :=
    (MellinConvergent.comp_mul_left (f := f) hk_pos).mpr hf_conv
  have hconv2_tmp :
      IntegrableOn (fun x : ℝ ↦ Complex.log (k : ℂ) * ((x : ℂ) ^ (s - 1) • f ((k : ℝ) * x)))
        (Set.Ioi 0) :=
    hconv2.const_mul (Complex.log (k : ℂ))
  have hconv2' :
      IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * (Complex.log (k : ℂ) * f ((k : ℝ) * x)))
        (Set.Ioi 0) :=
    hconv2_tmp.congr_fun (fun x _ ↦ by dsimp only; rw [smul_eq_mul]; ring) measurableSet_Ioi
  have hcongr :
      ∫ x in Set.Ioi (0 : ℝ),
          (x : ℂ) ^ (s - 1) * (Complex.exp (-(k : ℂ) * x) / (1 - Complex.exp (-(k : ℂ) * x))) *
            Complex.log x =
        ∫ x in Set.Ioi (0 : ℝ),
          ((x : ℂ) ^ (s - 1) * (Real.log ((k : ℝ) * x) • f ((k : ℝ) * x)) -
            (x : ℂ) ^ (s - 1) * (Complex.log (k : ℂ) * f ((k : ℝ) * x))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    have hf_eq : f ((k : ℝ) * x) =
        Complex.exp (-(k : ℂ) * x) / (1 - Complex.exp (-(k : ℂ) * x)) := by
      dsimp only [f, boseKernel]; push_cast; ring_nf
    rw [hf_eq, Complex.real_smul, Real.log_mul hk_pos.ne' hx.ne', Complex.ofReal_add,
      Complex.ofReal_log hk_pos.le, Complex.ofReal_log hx.le, Complex.ofReal_natCast]
    ring
  rw [hcongr, integral_sub hconv1' hconv2']
  have hm1 :
      ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * (Real.log ((k : ℝ) * x) • f ((k : ℝ) * x)) =
        (k : ℂ) ^ (-s) *
          (deriv Complex.Gamma s * riemannZeta s + Complex.Gamma s * deriv riemannZeta s) := by
    have hcomp := mellin_comp_mul_left (fun t : ℝ ↦ Real.log t • f t) s hk_pos
    rw [mellin, mellin] at hcomp
    simp only [smul_eq_mul, Complex.ofReal_natCast] at hcomp
    rw [hcomp, ← integral_mellin_boseKernel_one_log hs]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [Complex.real_smul, Complex.ofReal_log ht.le]
    dsimp only [f]; ring
  have hm2 :
      ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * (Complex.log (k : ℂ) * f ((k : ℝ) * x)) =
        (k : ℂ) ^ (-s) * (Complex.log k * Complex.Gamma s * riemannZeta s) := by
    have hcomp := mellin_comp_mul_left f s hk_pos
    rw [mellin, mellin] at hcomp
    simp only [smul_eq_mul, Complex.ofReal_natCast] at hcomp
    have hpull :
        ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * (Complex.log (k : ℂ) * f ((k : ℝ) * x)) =
          Complex.log (k : ℂ) * ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * f ((k : ℝ) * x) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by ring
    rw [hpull, hcomp, (hasMellin_boseKernel_one hs).2]
    ring
  rw [hm1, hm2]; ring

/-- Integrability on $(0, \infty)$ of the first Mellin integrand
$x^{s-1} \frac{e^{-kx}}{e^{-kx} - 1} \log(1 - e^{-x})$ for $k \ge 1$ and $\mathrm{Re}(s) > 1$. -/
theorem integrableOn_mellin_periodicHarmonic {k : ℕ} (hk : 1 ≤ k) {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn
      (fun x : ℝ ↦
        (x : ℂ) ^ (s - 1) * (Complex.exp (-(k : ℂ) * x) / (Complex.exp (-(k : ℂ) * x) - 1)) *
          Complex.log (1 - Complex.exp (-x)))
      (Set.Ioi 0) := by
  have h1 := integrableOn_hankelRay hk (zero_lt_one.trans hs)
  have h2 := integrableOn_mellin_bose_log hk hs
  refine (h1.sub h2).congr_fun (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
  have h1e : 0 < 1 - Real.exp (-x) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))
  have hlog : Complex.log ((1 - Complex.exp (-(x : ℂ))) / (x : ℂ)) =
      Complex.log (1 - Complex.exp (-(x : ℂ))) - Complex.log (x : ℂ) := by
    have hcast : (1 - Complex.exp (-(x : ℂ))) / (x : ℂ) =
        (((1 - Real.exp (-x)) / x : ℝ) : ℂ) := by push_cast [Complex.ofReal_exp]; rfl
    have hcast1 : (1 - Complex.exp (-(x : ℂ))) = ((1 - Real.exp (-x) : ℝ) : ℂ) := by
      push_cast [Complex.ofReal_exp]; rfl
    rw [hcast, ← Complex.ofReal_log (div_pos h1e hx).le, Real.log_div h1e.ne' hx.ne',
      Complex.ofReal_sub, Complex.ofReal_log h1e.le, Complex.ofReal_log hx.le, ← hcast1]
  have hneg_den : (Complex.exp (-(k : ℂ) * x) - 1)⁻¹ =
      -(1 - Complex.exp (-(k : ℂ) * x))⁻¹ := by
    rw [← inv_neg, neg_sub]
  dsimp only [Pi.sub_apply]
  rw [hlog, div_eq_mul_inv, div_eq_mul_inv, hneg_den]
  ring

/-- First Mellin integral in `C_H_Zeta.tex` (L708–759): for $k \ge 1$ and $\mathrm{Re}(s) > 1$,
$$\int_0^\infty x^{s-1} \frac{e^{-kx}}{e^{-kx} - 1} \log(1 - e^{-x}) \, dx
  = \Gamma(s) \left(\sum_{n=1}^\infty \frac{A_n(k)}{n^s} - \zeta(s + 1)\right).$$ -/
theorem integral_mellin_periodicHarmonic {k : ℕ} (hk : 1 ≤ k) {s : ℂ} (hs : 1 < s.re) :
    ∫ x in Set.Ioi (0 : ℝ),
        (x : ℂ) ^ (s - 1) * (Complex.exp (-(k : ℂ) * x) / (Complex.exp (-(k : ℂ) * x) - 1)) *
          Complex.log (1 - Complex.exp (-x)) =
      Complex.Gamma s *
        (∑' n : ℕ, (periodicHarmonic k (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s -
          riemannZeta (s + 1)) := by
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  let F : ℕ → ℝ → ℂ := fun n x ↦
    (x : ℂ) ^ (s - 1) *
      ((periodicHarmonic k (n + 1) : ℂ) * Complex.exp (-((n + 1 + k : ℕ) : ℂ) * x))
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Set.Ioi 0)) := fun n ↦ by
    have hnk : (0 : ℝ) < ((n + 1 + k : ℕ) : ℝ) := by positivity
    refine ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hs0 hnk).const_mul
      (periodicHarmonic k (n + 1))).mono'
      (((continuousOn_of_forall_continuousAt fun x hx ↦
        (Complex.continuousAt_ofReal_cpow_const x (s - 1) (.inr (ne_of_gt hx))).mul
          (by fun_prop))).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    dsimp only [F]
    have hexp_re : (-((n + 1 + k : ℕ) : ℂ) * (x : ℂ)).re = -(((n + 1 + k : ℕ) : ℝ) * x) := by
      simp [Complex.mul_re]; ring
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.sub_re,
      Complex.one_re, Complex.norm_real, Real.norm_of_nonneg (periodicHarmonic_nonneg k (n + 1)),
      Complex.norm_exp, hexp_re]
    ring_nf; rfl
  have hF_norm_val : ∀ n : ℕ,
      ∫ x in Set.Ioi (0 : ℝ), ‖F n x‖ =
        Real.Gamma s.re * (periodicHarmonic k (n + 1) / ((n + 1 + k : ℕ) : ℝ) ^ s.re) :=
    fun n ↦ by
    have hnk : (0 : ℝ) < ((n + 1 + k : ℕ) : ℝ) := by positivity
    have hcongr : ∫ x in Set.Ioi (0 : ℝ), ‖F n x‖ =
        ∫ x in Set.Ioi (0 : ℝ),
          periodicHarmonic k (n + 1) *
            (x ^ (s.re - 1) * Real.exp (-(((n + 1 + k : ℕ) : ℝ) * x))) :=
      setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ by
        dsimp only [F]
        have hexp_re : (-((n + 1 + k : ℕ) : ℂ) * (x : ℂ)).re =
            -(((n + 1 + k : ℕ) : ℝ) * x) := by
          simp [Complex.mul_re]; ring
        rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.sub_re,
          Complex.one_re, Complex.norm_real,
          Real.norm_of_nonneg (periodicHarmonic_nonneg k (n + 1)),
          Complex.norm_exp, hexp_re]
        ring
    rw [hcongr, integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hs0 hnk,
      Real.div_rpow zero_le_one hnk.le, Real.one_rpow]
    ring
  have hF_norm_sum : Summable (fun n : ℕ ↦ ∫ x in Set.Ioi (0 : ℝ), ‖F n x‖) := by
    have hbase := (summable_norm_periodicHarmonic_div_cpow hk hs).mul_left (Real.Gamma s.re)
    refine hbase.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [hF_norm_val n]
    have hnn : 0 ≤ Real.Gamma s.re := (Real.Gamma_pos_of_pos hs0).le
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hnorm_eq : ‖(periodicHarmonic k (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s‖ =
        periodicHarmonic k (n + 1) / ((n + 1 : ℕ) : ℝ) ^ s.re := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (periodicHarmonic_nonneg k (n + 1)),
        ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn1_pos]
    rw [hnorm_eq]
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
      (periodicHarmonic_nonneg k (n + 1)) (Real.rpow_pos_of_pos hn1_pos _) ?_) hnn
    exact Real.rpow_le_rpow hn1_pos.le (by exact_mod_cast (by omega : n + 1 ≤ n + 1 + k)) hs0.le
  have htsum := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_norm_sum
  have hpoint : ∀ x ∈ Set.Ioi (0 : ℝ),
      (x : ℂ) ^ (s - 1) * (Complex.exp (-(k : ℂ) * x) / (Complex.exp (-(k : ℂ) * x) - 1)) *
        Complex.log (1 - Complex.exp (-x)) = ∑' n : ℕ, F n x := fun x (hx : 0 < x) ↦ by
    rw [mul_assoc, ← (hasSum_periodicHarmonic_exp_neg hk hx).tsum_eq, ← tsum_mul_left]
  have hF_eval : ∀ n : ℕ,
      ∫ x in Set.Ioi (0 : ℝ), F n x =
        Complex.Gamma s * ((periodicHarmonic k (n + 1) : ℂ) / ((n + 1 + k : ℕ) : ℂ) ^ s) :=
    fun n ↦ by
    have hnk : (0 : ℝ) < ((n + 1 + k : ℕ) : ℝ) := by positivity
    have hcongr : ∫ x in Set.Ioi (0 : ℝ), F n x =
        (periodicHarmonic k (n + 1) : ℂ) * ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) *
          Complex.exp (-((((n + 1 + k : ℕ) : ℝ) : ℂ) * (x : ℂ))) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      dsimp only [F]; push_cast; rw [neg_mul]; ring
    rw [hcongr, Complex.integral_cpow_mul_exp_neg_mul_Ioi hs0 hnk]
    have hr_ne : ((n + 1 + k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow_ne : ((n + 1 + k : ℕ) : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hr_ne)
    have h1_div : (1 / (((n + 1 + k : ℕ) : ℝ) : ℂ)) ^ s = (((n + 1 + k : ℕ) : ℂ) ^ s)⁻¹ := by
      have hmul : (((n + 1 + k : ℕ) : ℂ)⁻¹) ^ s * ((n + 1 + k : ℕ) : ℂ) ^ s = 1 := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv,
          ← Complex.mul_cpow_ofReal_nonneg (inv_nonneg.mpr hnk.le) hnk.le s,
          ← Complex.ofReal_mul, inv_mul_cancel₀ hnk.ne', Complex.ofReal_one, Complex.one_cpow]
      rw [one_div, Complex.ofReal_natCast]
      exact mul_right_cancel₀ hpow_ne (hmul.trans (inv_mul_cancel₀ hpow_ne).symm)
    rw [h1_div, div_eq_mul_inv]; ring
  have hshift_sum :
      ∑' n : ℕ, (periodicHarmonic k (n + 1) : ℂ) / ((n + 1 + k : ℕ) : ℂ) ^ s =
        ∑' n : ℕ, (periodicHarmonic k (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s -
          riemannZeta (s + 1) := by
    have hs1 : 1 < (s + 1).re := by simp; linarith
    have hsum1 := summable_periodicHarmonic_div_cpow hk hs
    have hsum2 : Summable (fun m : ℕ ↦ 1 / ((m + 1 : ℕ) : ℂ) ^ (s + 1)) := by
      refine (Complex.summable_one_div_nat_cpow.mpr hs1).comp_injective
        (add_left_injective 1) |>.congr fun m ↦ ?_
      simp [one_div]
    let d : ℕ → ℂ := fun m ↦
      (periodicHarmonic k (m + 1) : ℂ) / ((m + 1 : ℕ) : ℂ) ^ s -
        1 / ((m + 1 : ℕ) : ℂ) ^ (s + 1)
    have hd_sum : Summable d := hsum1.sub hsum2
    have hzeta_eq : riemannZeta (s + 1) = ∑' m : ℕ, 1 / ((m + 1 : ℕ) : ℂ) ^ (s + 1) := by
      simpa using zeta_eq_tsum_one_div_nat_add_one_cpow hs1
    rw [hzeta_eq, ← hsum1.tsum_sub hsum2, ← hd_sum.sum_add_tsum_nat_add k]
    have hhead : ∑ m ∈ Finset.range k, d m = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hmk : m + 1 ≤ k := Finset.mem_range.mp hm
      have hm_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hpow_ne : ((m + 1 : ℕ) : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hm_ne)
      have hpow1 : ((m + 1 : ℕ) : ℂ) ^ (s + 1) = ((m + 1 : ℕ) : ℂ) ^ s * ((m + 1 : ℕ) : ℂ) := by
        rw [Complex.cpow_add _ _ hm_ne, Complex.cpow_one]
      dsimp only [d]
      rw [periodicHarmonic_of_le (by omega) hmk, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_natCast, hpow1]
      field_simp [hm_ne, hpow_ne]
      ring
    have htail : ∀ n : ℕ,
        d (n + k) = (periodicHarmonic k (n + 1) : ℂ) / ((n + 1 + k : ℕ) : ℂ) ^ s := fun n ↦ by
      have hm_ne : ((n + 1 + k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hpow_ne : ((n + 1 + k : ℕ) : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hm_ne)
      have hpow1 : ((n + 1 + k : ℕ) : ℂ) ^ (s + 1) =
          ((n + 1 + k : ℕ) : ℂ) ^ s * ((n + 1 + k : ℕ) : ℂ) := by
        rw [Complex.cpow_add _ _ hm_ne, Complex.cpow_one]
      have hsub := periodicHarmonic_sub_eq hk (by omega : k < n + 1 + k)
      have hnk_eq : n + 1 + k - k = n + 1 := by omega
      rw [hnk_eq] at hsub
      have hsubC : (periodicHarmonic k (n + 1) : ℂ) =
          (periodicHarmonic k (n + 1 + k) : ℂ) - 1 / ((n + 1 + k : ℕ) : ℂ) := by
        have h := congrArg (fun r : ℝ ↦ (r : ℂ)) hsub
        simpa [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
          using h
      dsimp only [d]
      rw [show n + k + 1 = n + 1 + k by omega, hpow1, hsubC]
      field_simp [hm_ne, hpow_ne]
    simp_rw [htail]
    rw [hhead, zero_add]
  rw [setIntegral_congr_fun measurableSet_Ioi hpoint, ← htsum]
  simp_rw [hF_eval, tsum_mul_left, hshift_sum]

/-- Dirichlet series evaluation: for $k \ge 1$ and $\mathrm{Re}(s) > 1$,
$$\sum_{n=1}^\infty \frac{A_n(k)}{n^s} = \zeta_{A(k)}(s).$$ -/
theorem hasSum_zetaA {k : ℕ} (hk : 1 ≤ k) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ ↦ (periodicHarmonic k (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s)
      (zetaA k s) := by
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs
  have hsneg : ∀ m : ℕ, s ≠ -(m : ℂ) := fun m hm ↦ by
    have hre := congrArg Complex.re hm
    simp only [Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hGamma_ne : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero hsneg
  have hsplit :
      ∫ x in Set.Ioi (0 : ℝ),
          (x : ℂ) ^ (s - 1) * (Complex.exp (-(k : ℂ) * x) / (Complex.exp (-(k : ℂ) * x) - 1)) *
            Complex.log ((1 - Complex.exp (-x)) / x) =
        Complex.Gamma s *
            (∑' n : ℕ, (periodicHarmonic k (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s -
              riemannZeta (s + 1)) +
          (k : ℂ) ^ (-s) *
            (deriv Complex.Gamma s * riemannZeta s + Complex.Gamma s * deriv riemannZeta s -
              Complex.log k * Complex.Gamma s * riemannZeta s) := by
    have hcongr :
        ∫ x in Set.Ioi (0 : ℝ),
            (x : ℂ) ^ (s - 1) * (Complex.exp (-(k : ℂ) * x) / (Complex.exp (-(k : ℂ) * x) - 1)) *
              Complex.log ((1 - Complex.exp (-x)) / x) =
          ∫ x in Set.Ioi (0 : ℝ),
            ((x : ℂ) ^ (s - 1) *
                (Complex.exp (-(k : ℂ) * x) / (Complex.exp (-(k : ℂ) * x) - 1)) *
                Complex.log (1 - Complex.exp (-x)) +
              (x : ℂ) ^ (s - 1) *
                (Complex.exp (-(k : ℂ) * x) / (1 - Complex.exp (-(k : ℂ) * x))) *
                Complex.log x) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
      have h1e : 0 < 1 - Real.exp (-x) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))
      have hlog : Complex.log ((1 - Complex.exp (-(x : ℂ))) / (x : ℂ)) =
          Complex.log (1 - Complex.exp (-(x : ℂ))) - Complex.log (x : ℂ) := by
        have hcast : (1 - Complex.exp (-(x : ℂ))) / (x : ℂ) =
            (((1 - Real.exp (-x)) / x : ℝ) : ℂ) := by push_cast [Complex.ofReal_exp]; rfl
        have hcast1 : (1 - Complex.exp (-(x : ℂ))) = ((1 - Real.exp (-x) : ℝ) : ℂ) := by
          push_cast [Complex.ofReal_exp]; rfl
        rw [hcast, ← Complex.ofReal_log (div_pos h1e hx).le, Real.log_div h1e.ne' hx.ne',
          Complex.ofReal_sub, Complex.ofReal_log h1e.le, Complex.ofReal_log hx.le, ← hcast1]
      have hneg_den : (Complex.exp (-(k : ℂ) * x) - 1)⁻¹ =
          -(1 - Complex.exp (-(k : ℂ) * x))⁻¹ := by
        rw [← inv_neg, neg_sub]
      rw [hlog, div_eq_mul_inv, div_eq_mul_inv, hneg_den]; ring
    rw [hcongr, integral_add (integrableOn_mellin_periodicHarmonic hk hs)
      (integrableOn_mellin_bose_log hk hs), integral_mellin_periodicHarmonic hk hs,
      integral_mellin_bose_log hk hs]
  have hzeta_eq :
      zetaA k s = ∑' n : ℕ, (periodicHarmonic k (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s := by
    rw [zetaA_def, hankelMellinTerm_def, ite_eq_left hs0, hsplit,
      gammaZetaLogDeriv_eq hs1 hsneg, Complex.digamma_def, logDeriv_apply]
    field_simp [hGamma_ne]
    ring
  rw [hzeta_eq]
  exact (summable_periodicHarmonic_div_cpow hk hs).hasSum

/-- Specialization of `hasSum_zetaA` at $k = 1$: for $\mathrm{Re}(s) > 1$,
$$\sum_{n=1}^\infty \frac{H_n}{n^s} = \zeta_{A(1)}(s).$$ -/
theorem zetaA_one_hasSum_harmonic {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ ↦ (Harmonic.genHarmonic (n + 1) 1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s)
      (zetaA 1 s) :=
  (hasSum_zetaA le_rfl hs).congr_fun fun n ↦ by rw [periodicHarmonic_one_eq_harmonic (n + 1)]

/-! ### 3. Analytic Continuation Theorem `mteo1` and Boundary Forms -/

/-- Theorem `mteo1` (`C_H_Zeta.tex`, Eq. `2`): for $k \ge 1$ and
$s \in \mathbb{C} \setminus (\{1\} \cup \mathbb{Z}_{\le 0} \cup \mathbb{Z}_{\ge 1})$,
$$\zeta_{A(k)}(s) = \Gamma(1 - s) I(s, k) + \zeta(s + 1) -
  k^{-s}\bigl(\psi(s)\zeta(s) + \zeta'(s) - \zeta(s)\log k\bigr).$$ -/
theorem theorem_mteo1 {k : ℕ} (hk : 1 ≤ k) {s : ℂ} (hs1 : s ≠ 1)
    (hsneg : ∀ m : ℕ, s ≠ -(m : ℂ)) (hspos : ∀ n : ℕ, 1 ≤ n → s ≠ (n : ℂ)) :
    zetaA k s =
      Complex.Gamma (1 - s) * hankelIntegral k s + riemannZeta (s + 1) -
        (k : ℂ) ^ (-s) *
          (Complex.digamma s * riemannZeta s + deriv riemannZeta s -
            riemannZeta s * Complex.log k) := by
  rw [zetaA_def, hankelMellinTerm_eq_Gamma_mul_hankelIntegral hk hspos,
    gammaZetaLogDeriv_eq hs1 hsneg]

/-- Punctured limit of $\Gamma(1 - z) I(z, k)$ at positive integers $n \ge 1$. -/
theorem tendsto_Gamma_one_sub_mul_hankelIntegral {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (hn : 1 ≤ n) :
    Tendsto (fun z : ℂ ↦ Complex.Gamma (1 - z) * hankelIntegral k z) (𝓝[≠] (n : ℂ))
      (𝓝 (hankelMellinTerm k (n : ℂ))) := by
  have htend : Tendsto (hankelMellinTerm k) (𝓝[≠] (n : ℂ)) (𝓝 (hankelMellinTerm k (n : ℂ))) :=
    (differentiable_hankelMellinTerm hk (n : ℂ)).continuousAt.continuousWithinAt.tendsto
  refine htend.congr' ?_
  have hball : ∀ᶠ z in 𝓝[≠] (n : ℂ), z ∈ Metric.ball (n : ℂ) (1 / 2) \ {(n : ℂ)} :=
    inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds (n : ℂ) (by norm_num)))
      self_mem_nhdsWithin
  filter_upwards [hball] with z ⟨hz_ball, hzn⟩
  refine hankelMellinTerm_eq_Gamma_mul_hankelIntegral hk fun m _ hzm ↦ ?_
  rcases eq_or_ne m n with rfl | hmn
  · exact hzn hzm
  · have hnorm : ‖z - (n : ℂ)‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz_ball
    have hdiff : ‖(m : ℂ) - (n : ℂ)‖ = |(m : ℝ) - (n : ℝ)| := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
    have hge1 : (1 : ℝ) ≤ |(m : ℝ) - (n : ℝ)| := by
      rcases lt_or_gt_of_ne hmn with hlt | hgt
      · have : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlt
        linarith [neg_le_abs ((m : ℝ) - (n : ℝ))]
      · have : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hgt
        linarith [le_abs_self ((m : ℝ) - (n : ℝ))]
    rw [hzm] at hnorm
    linarith [hdiff]

/-- Closed-form Hankel expression for $\zeta_{A(k)}(s)$ on the closed left half-plane
$\mathrm{Re}(s) \le 0$. -/
theorem zetaA_eq_hankelIntegral_of_re_nonpos (k : ℕ) {s : ℂ} (hs : s.re ≤ 0) :
    zetaA k s =
      Complex.Gamma (1 - s) * hankelIntegral k s + riemannZeta (s + 1) -
        (k : ℂ) ^ (-s) * (gammaZetaLogDeriv s - riemannZeta s * Complex.log k) := by
  rw [zetaA_def, hankelMellinTerm_def, ite_eq_right (not_lt.mpr hs)]

/-! ### 4. Meromorphicity, Poles, Residues, and Laurent Expansion at $s = 1$ -/

private lemma ofReal_inv_cpow_eq_cpow_neg {k : ℕ} (hk : 1 ≤ k) (z : ℂ) :
    (((k : ℝ)⁻¹ : ℝ) : ℂ) ^ z = (k : ℂ) ^ (-z) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk_pos.ne'
  have hpow_ne : (k : ℂ) ^ z ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hk_ne)
  have hmul : (((k : ℝ)⁻¹ : ℝ) : ℂ) ^ z * (k : ℂ) ^ z = 1 := by
    rw [← Complex.ofReal_natCast,
      ← Complex.mul_cpow_ofReal_nonneg (inv_nonneg.mpr hk_pos.le) hk_pos.le z,
      ← Complex.ofReal_mul, inv_mul_cancel₀ hk_pos.ne', Complex.ofReal_one, Complex.one_cpow]
  rw [Complex.cpow_neg]
  exact mul_right_cancel₀ hpow_ne (hmul.trans (inv_mul_cancel₀ hpow_ne).symm)

private lemma mem_compl_zetaA_poles_iff (s : ℂ) :
    s ∈ ({(1 : ℂ), 0} ∪ Set.range (fun j : ℕ ↦ 1 - 2 * ((j + 1 : ℕ) : ℂ)))ᶜ ↔
      s ≠ 1 ∧ s ≠ 0 ∧ ∀ j : ℕ, s ≠ -((2 * j + 1 : ℕ) : ℂ) := by
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_range, not_or, not_exists]
  refine ⟨fun ⟨⟨hs1, hs0⟩, hodd⟩ ↦ ⟨hs1, hs0, fun j heq ↦ hodd j ?_⟩,
      fun ⟨hs1, hs0, hodd⟩ ↦ ⟨⟨hs1, hs0⟩, fun j heq ↦ hodd j ?_⟩⟩
  · rw [heq]; push_cast; ring
  · rw [← heq]; push_cast; ring

/-- `zetaA k` is complex analytic away from $\{1, 0\} \cup \{1 - 2j : j \ge 1\}$ for $k \ge 1$. -/
theorem analyticOnNhd_zetaA {k : ℕ} (hk : 1 ≤ k) :
    AnalyticOnNhd ℂ (zetaA k)
      ({(1 : ℂ), 0} ∪ Set.range (fun j : ℕ ↦ 1 - 2 * ((j + 1 : ℕ) : ℂ)))ᶜ := by
  intro s hs
  obtain ⟨hs1, hs0, hsodd⟩ := (mem_compl_zetaA_poles_iff s).mp hs
  have hs_add : s + 1 ≠ 1 := fun h ↦ hs0 (by simpa using h)
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : AnalyticAt ℂ (hankelMellinTerm k) s :=
    analyticOnNhd_hankelMellinTerm hk s (Set.mem_univ _)
  have h2 : AnalyticAt ℂ (fun z : ℂ ↦ riemannZeta (z + 1)) s :=
    (analyticOn_riemannZeta (s + 1) hs_add).fun_comp_of_eq (by fun_prop) rfl
  have h3 : AnalyticAt ℂ (fun z : ℂ ↦ (k : ℂ) ^ (-z)) s :=
    (differentiable_id.neg.const_cpow (Or.inl hk_ne)).analyticAt s
  have h4 : AnalyticAt ℂ gammaZetaLogDeriv s := analyticAt_gammaZetaLogDeriv hs1 hs0 hsodd
  have h5 : AnalyticAt ℂ (fun z : ℂ ↦ riemannZeta z * Complex.log k) s :=
    (analyticOn_riemannZeta s hs1).mul analyticAt_const
  rw [show zetaA k = fun z : ℂ ↦ hankelMellinTerm k z + riemannZeta (z + 1) -
      (k : ℂ) ^ (-z) * (gammaZetaLogDeriv z - riemannZeta z * Complex.log k) from
    funext (zetaA_def k)]
  exact (h1.add h2).sub (h3.mul (h4.sub h5))

/-- Regularity decomposition of `zetaA k` at $s = 1$:
$\zeta_{A(k)}(s) - \frac{1}{k(s-1)^2} - \frac{\gamma}{k(s-1)}$ agrees on `𝓝[≠] 1` with an
analytic function at $1$. -/
theorem exists_analyticAt_zetaA_one {k : ℕ} (hk : 1 ≤ k) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h 1 ∧
      (fun s : ℂ ↦
        zetaA k s - (k : ℂ)⁻¹ / (s - 1) ^ 2 -
          ((Real.eulerMascheroniConstant : ℂ) / k) / (s - 1)) =ᶠ[𝓝[≠] (1 : ℂ)] h := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk_pos.ne'
  obtain ⟨hg_h, hg_an, hg_ev, _⟩ := exists_analyticAt_gammaZetaLogDeriv_one
  have hg_laur : ∃ h : ℂ → ℂ, AnalyticAt ℂ h 1 ∧
      (fun z : ℂ ↦ gammaZetaLogDeriv z - (-1 : ℂ) / (z - 1) ^ 2 - Complex.digamma 1 / (z - 1)) =ᶠ[
        𝓝[≠] (1 : ℂ)] h := by
    refine ⟨hg_h, hg_an, ?_⟩
    filter_upwards [hg_ev] with z hz
    rw [← hz, inv_pow]; ring
  have hzeta_laur : ∃ h : ℂ → ℂ, AnalyticAt ℂ h 1 ∧
      (fun z : ℂ ↦ riemannZeta z * Complex.log k - (0 : ℂ) / (z - 1) ^ 2 -
        Complex.log k / (z - 1)) =ᶠ[𝓝[≠] (1 : ℂ)] h := by
    refine ⟨fun z ↦ riemannZeta₀ z * Complex.log k,
      (differentiable_riemannZeta₀.analyticAt 1).mul analyticAt_const, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 1)
    rw [riemannZeta_eq_inv_sub_add hz]; ring
  have hdiff_laur := exists_analyticAt_laurent_sub hg_laur hzeta_laur
  have hcpow_laur := exists_analyticAt_laurent_cpow_mul
    (k := (((k : ℝ)⁻¹ : ℝ) : ℂ)) (Complex.ofReal_ne_zero.mpr (inv_ne_zero hk_pos.ne')) hdiff_laur
  have hleft_laur : ∃ h : ℂ → ℂ, AnalyticAt ℂ h 1 ∧
      (fun z : ℂ ↦ (hankelMellinTerm k z + riemannZeta (z + 1)) -
        (0 : ℂ) / (z - 1) ^ 2 - (0 : ℂ) / (z - 1)) =ᶠ[𝓝[≠] (1 : ℂ)] h := by
    refine ⟨fun z ↦ hankelMellinTerm k z + riemannZeta (z + 1),
      (analyticOnNhd_hankelMellinTerm hk 1 (Set.mem_univ _)).add
        ((analyticOn_riemannZeta (2 : ℂ) (by norm_num)).fun_comp_of_eq
          (by fun_prop) (by norm_num)), ?_⟩
    filter_upwards with z; simp
  obtain ⟨h, hh_an, hh_ev⟩ := exists_analyticAt_laurent_sub hleft_laur hcpow_laur
  refine ⟨h, hh_an, ?_⟩
  have hlog_inv : Complex.log (((k : ℝ)⁻¹ : ℝ) : ℂ) = -Complex.log (k : ℂ) := by
    rw [← Complex.ofReal_log (inv_nonneg.mpr hk_pos.le), Real.log_inv, Complex.ofReal_neg,
      Complex.ofReal_log hk_pos.le, Complex.ofReal_natCast]
  filter_upwards [hh_ev] with z hz
  rw [← hz, zetaA_def, ofReal_inv_cpow_eq_cpow_neg hk z, hlog_inv, Complex.digamma_one]
  push_cast
  field_simp [hk_ne]
  ring

/-- Residue at the double pole $s = 1$ (`C_H_Zeta.tex`, Eq. `res1`):
$$\lim_{s \to 1} \frac{d}{ds}\bigl((s - 1)^2 \zeta_{A(k)}(s)\bigr) = \frac{\gamma}{k}.$$ -/
theorem tendsto_zetaA_residue_one {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (deriv (fun s : ℂ ↦ (s - 1) ^ 2 * zetaA k s)) (𝓝[≠] 1)
      (𝓝 ((Real.eulerMascheroniConstant : ℂ) / k)) := by
  obtain ⟨h, hh_an, hh_ev⟩ := exists_analyticAt_zetaA_one hk
  let g : ℂ → ℂ := fun s ↦
    (k : ℂ)⁻¹ + ((Real.eulerMascheroniConstant : ℂ) / k) * (s - 1) + (s - 1) ^ 2 * h s
  have hg_an : AnalyticAt ℂ g 1 :=
    (analyticAt_const.add (analyticAt_const.mul (analyticAt_id.sub analyticAt_const))).add
      (((analyticAt_id.sub analyticAt_const).pow 2).mul hh_an)
  have hg_deriv_cont : ContinuousAt (deriv g) 1 := hg_an.deriv.continuousAt
  have hg_deriv_val : deriv g 1 = (Real.eulerMascheroniConstant : ℂ) / k := by
    have hd_lin : HasDerivAt
        (fun s : ℂ ↦ (k : ℂ)⁻¹ + ((Real.eulerMascheroniConstant : ℂ) / k) * (s - 1))
        ((Real.eulerMascheroniConstant : ℂ) / k) 1 := by
      simpa using ((hasDerivAt_id' (1 : ℂ)).sub_const 1).const_mul
        ((Real.eulerMascheroniConstant : ℂ) / k) |>.const_add (k : ℂ)⁻¹
    have hd_sq : HasDerivAt (fun s : ℂ ↦ (s - 1) ^ 2) 0 1 := by
      simpa using ((hasDerivAt_id' (1 : ℂ)).sub_const 1).fun_pow 2
    have hd_prod : HasDerivAt (fun s : ℂ ↦ (s - 1) ^ 2 * h s) 0 1 := by
      simpa using hd_sq.fun_mul hh_an.differentiableAt.hasDerivAt
    simpa [g] using (hd_lin.fun_add hd_prod).deriv
  have hev_deriv : deriv (fun s : ℂ ↦ (s - 1) ^ 2 * zetaA k s) =ᶠ[𝓝[≠] (1 : ℂ)] deriv g := by
    simp only [Filter.EventuallyEq, eventually_nhdsWithin_iff] at hh_ev ⊢
    obtain ⟨U, hU_eq, hU_open, h1U⟩ := eventually_nhds_iff.mp hh_ev
    refine eventually_nhds_iff.mpr ⟨U, fun s hsU hs1 ↦ ?_, hU_open, h1U⟩
    have hU_nhds : U \ {1} ∈ 𝓝 s := (hU_open.sdiff isClosed_singleton).mem_nhds ⟨hsU, hs1⟩
    refine Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem hU_nhds fun z ⟨hzU, hz1⟩ ↦ ?_)
    have hzw : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have hfz := hU_eq z hzU hz1
    dsimp only [g]
    have hdz : zetaA k z = h z + (k : ℂ)⁻¹ / (z - 1) ^ 2 +
        ((Real.eulerMascheroniConstant : ℂ) / k) / (z - 1) := by linear_combination hfz
    rw [hdz]
    field_simp [hzw]
    ring
  exact (hg_deriv_val ▸ hg_deriv_cont.continuousWithinAt.tendsto).congr' hev_deriv.symm

/-- Residue at the simple pole $s = 0$ (`C_H_Zeta.tex`, L797–798):
$\mathrm{Res}(\zeta_{A(k)}, s = 0) = 1 + \zeta(0)$. -/
theorem tendsto_zetaA_residue_zero {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun s : ℂ ↦ s * zetaA k s) (𝓝[≠] 0) (𝓝 (1 + riemannZeta 0)) := by
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ht1 : Tendsto (fun s : ℂ ↦ s * hankelMellinTerm k s) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left nhdsWithin_le_nhds).mul
      ((differentiable_hankelMellinTerm hk 0).continuousAt.continuousWithinAt.tendsto)
  have ht2 : Tendsto (fun s : ℂ ↦ s * riemannZeta (s + 1)) (𝓝[≠] 0) (𝓝 1) := by
    have hcomp : Tendsto (fun s : ℂ ↦ s + 1) (𝓝[≠] 0) (𝓝[≠] 1) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨((continuous_id.add continuous_const).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds).trans (by simp),
          eventually_nhdsWithin_of_forall fun s (hs : s ≠ 0) ↦ by simpa using hs⟩
    refine (riemannZeta_residue_one.comp hcomp).congr fun s ↦ ?_
    simp [Function.comp_apply]
  have ht3 : Tendsto (fun s : ℂ ↦ s * gammaZetaLogDeriv s) (𝓝[≠] 0) (𝓝 (1 / 2 : ℂ)) := by
    obtain ⟨h, hh_an, hh_ev, _⟩ := exists_analyticAt_gammaZetaLogDeriv_zero
    have hprod : Tendsto (fun s : ℂ ↦ (1 / 2 : ℂ) + s * h s) (𝓝[≠] 0) (𝓝 (1 / 2 : ℂ)) := by
      simpa using tendsto_const_nhds.add
        ((tendsto_id.mono_left nhdsWithin_le_nhds).mul
          hh_an.continuousAt.continuousWithinAt.tendsto)
    refine hprod.congr' ?_
    filter_upwards [hh_ev, self_mem_nhdsWithin] with s hzs (hs0 : s ≠ 0)
    have hgz : gammaZetaLogDeriv s = h s + (1 / 2 : ℂ) / s := by linear_combination hzs
    rw [hgz]
    field_simp [hs0]
    ring
  have ht4 : Tendsto (fun s : ℂ ↦ s * riemannZeta s * Complex.log k) (𝓝[≠] 0) (𝓝 0) := by
    have hzeta0 : ContinuousAt riemannZeta 0 :=
      (differentiableAt_riemannZeta (by norm_num)).continuousAt
    simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds).mul
      hzeta0.continuousWithinAt.tendsto).mul_const (Complex.log k)
  have hpow : Tendsto (fun s : ℂ ↦ (k : ℂ) ^ (-s)) (𝓝[≠] 0) (𝓝 1) := by
    have hdiff : ContinuousAt (fun s : ℂ ↦ (k : ℂ) ^ (-s)) 0 :=
      (differentiable_id.neg.const_cpow (Or.inl hk_ne) 0).continuousAt
    simpa using hdiff.continuousWithinAt.tendsto
  have hcomb := (ht1.add ht2).sub (hpow.mul (ht3.sub ht4))
  have hlim_eq : 0 + 1 - 1 * (1 / 2 - 0) = 1 + riemannZeta 0 := by
    rw [riemannZeta_zero]; ring
  rw [hlim_eq] at hcomb
  refine hcomb.congr' (eventually_nhdsWithin_of_forall fun s _ ↦ ?_)
  dsimp only; rw [zetaA_def]; ring

/-- Residue at the simple pole $s = 0$ evaluated as $1 / 2$. -/
theorem tendsto_zetaA_residue_zero_eq_half {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun s : ℂ ↦ s * zetaA k s) (𝓝[≠] 0) (𝓝 (1 / 2 : ℂ)) := by
  have h := tendsto_zetaA_residue_zero hk
  rwa [riemannZeta_zero, show (1 : ℂ) + (-1 / 2 : ℂ) = (1 / 2 : ℂ) by norm_num] at h

/-- Residue at the simple pole $s = 1 - 2j$ ($j \ge 1$) (`C_H_Zeta.tex`, L799):
$\mathrm{Res}(\zeta_{A(k)}, s = 1 - 2j) = k^{2j - 1} \zeta(1 - 2j)$. -/
theorem tendsto_zetaA_residue_one_sub_two_mul {k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) :
    Tendsto (fun s : ℂ ↦ (s - (1 - 2 * (j : ℂ))) * zetaA k s) (𝓝[≠] (1 - 2 * (j : ℂ)))
      (𝓝 ((k : ℂ) ^ (2 * j - 1) * riemannZeta (1 - 2 * (j : ℂ)))) := by
  let s₀ : ℂ := 1 - 2 * (j : ℂ)
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs₀1 : s₀ ≠ 1 := fun h ↦ by
    have hre := congrArg Complex.re h
    simp only [s₀, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero] at hre
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    linarith
  have hs₀_add : s₀ + 1 ≠ 1 := fun h ↦ by
    have hre := congrArg Complex.re h
    simp only [s₀, Complex.add_re, Complex.sub_re, Complex.one_re, Complex.mul_re,
      Complex.re_ofNat, Complex.im_ofNat, Complex.natCast_re, Complex.natCast_im, mul_zero,
      sub_zero] at hre
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    linarith
  have hsub_lim : Tendsto (fun s : ℂ ↦ s - s₀) (𝓝[≠] s₀) (𝓝 0) := by
    have hc : ContinuousAt (fun s : ℂ ↦ s - s₀) s₀ := by fun_prop
    simpa using hc.continuousWithinAt.tendsto
  have ht1 : Tendsto (fun s : ℂ ↦ (s - s₀) * hankelMellinTerm k s) (𝓝[≠] s₀) (𝓝 0) := by
    simpa using hsub_lim.mul
      ((differentiable_hankelMellinTerm hk s₀).continuousAt.continuousWithinAt.tendsto)
  have ht2 : Tendsto (fun s : ℂ ↦ (s - s₀) * riemannZeta (s + 1)) (𝓝[≠] s₀) (𝓝 0) := by
    have hz_add : ContinuousAt (fun s : ℂ ↦ riemannZeta (s + 1)) s₀ :=
      (differentiableAt_riemannZeta hs₀_add).comp s₀ (differentiableAt_id.add_const 1)
        |>.continuousAt
    simpa using hsub_lim.mul hz_add.continuousWithinAt.tendsto
  have ht3 : Tendsto (fun s : ℂ ↦ (s - s₀) * gammaZetaLogDeriv s) (𝓝[≠] s₀)
      (𝓝 (-riemannZeta s₀)) := by
    obtain ⟨h, hh_an, hh_ev, _⟩ := exists_analyticAt_gammaZetaLogDeriv_one_sub_two_mul hj
    have hprod : Tendsto (fun s : ℂ ↦ -riemannZeta s₀ + (s - s₀) * h s) (𝓝[≠] s₀)
        (𝓝 (-riemannZeta s₀)) := by
      simpa using tendsto_const_nhds.add
        (hsub_lim.mul hh_an.continuousAt.continuousWithinAt.tendsto)
    refine hprod.congr' ?_
    filter_upwards [hh_ev, self_mem_nhdsWithin] with s hzs (hss₀ : s ≠ s₀)
    have hgz : gammaZetaLogDeriv s = h s - riemannZeta s₀ / (s - s₀) := by linear_combination hzs
    rw [hgz]
    field_simp [sub_ne_zero.mpr hss₀]
    ring
  have ht4 : Tendsto (fun s : ℂ ↦ (s - s₀) * riemannZeta s * Complex.log k) (𝓝[≠] s₀) (𝓝 0) := by
    have hzeta_s₀ : ContinuousAt riemannZeta s₀ :=
      (differentiableAt_riemannZeta hs₀1).continuousAt
    simpa using (hsub_lim.mul hzeta_s₀.continuousWithinAt.tendsto).mul_const (Complex.log k)
  have hpow : Tendsto (fun s : ℂ ↦ (k : ℂ) ^ (-s)) (𝓝[≠] s₀) (𝓝 ((k : ℂ) ^ (2 * j - 1))) := by
    have hdiff : ContinuousAt (fun s : ℂ ↦ (k : ℂ) ^ (-s)) s₀ :=
      (differentiable_id.neg.const_cpow (Or.inl hk_ne) s₀).continuousAt
    have hval : (k : ℂ) ^ (-s₀) = (k : ℂ) ^ (2 * j - 1) := by
      have hexp : -s₀ = ((2 * j - 1 : ℕ) : ℂ) := by
        dsimp only [s₀]
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * j)]
        push_cast; ring
      rw [hexp, Complex.cpow_natCast]
    simpa [hval] using hdiff.continuousWithinAt.tendsto
  have hcomb := (ht1.add ht2).sub (hpow.mul (ht3.sub ht4))
  have hlim_eq : 0 + 0 - (k : ℂ) ^ (2 * j - 1) * (-riemannZeta s₀ - 0) =
      (k : ℂ) ^ (2 * j - 1) * riemannZeta s₀ := by ring
  rw [hlim_eq] at hcomb
  refine hcomb.congr' (eventually_nhdsWithin_of_forall fun s _ ↦ ?_)
  dsimp only; rw [zetaA_def]; ring

/-- Residue at the simple pole $s = 1 - 2j$ ($j \ge 1$) expressed via Bernoulli numbers
(`C_H_Zeta.tex`, L800):
$\mathrm{Res}(\zeta_{A(k)}, s = 1 - 2j) = -k^{2j - 1} \frac{B_{2j}}{2j}$. -/
theorem tendsto_zetaA_residue_one_sub_two_mul_eq_bernoulli {k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) :
    Tendsto (fun s : ℂ ↦ (s - (1 - 2 * (j : ℂ))) * zetaA k s) (𝓝[≠] (1 - 2 * (j : ℂ)))
      (𝓝 (-(k : ℂ) ^ (2 * j - 1) * ((bernoulli (2 * j) : ℚ) : ℂ) / (2 * (j : ℂ)))) := by
  have hbase := tendsto_zetaA_residue_one_sub_two_mul hk hj
  have hzeta :
      riemannZeta (1 - 2 * (j : ℂ)) = -((bernoulli (2 * j) : ℚ) : ℂ) / (2 * (j : ℂ)) := by
    have hneg := riemannZeta_neg_nat_eq_bernoulli (2 * j - 1)
    have harg : (-(2 * j - 1 : ℕ) : ℂ) = 1 - 2 * (j : ℂ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * j)]; push_cast; ring
    have hadd : (2 * j - 1) + 1 = 2 * j := by omega
    have hpow : (-1 : ℂ) ^ (2 * j - 1) = -1 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
      rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, pow_add, pow_mul, neg_one_sq, one_pow,
        one_mul, pow_one]
    rw [harg, hadd, hpow, Nat.cast_sub (by omega : 1 ≤ 2 * j)] at hneg
    push_cast at hneg ⊢
    rw [hneg]; ring
  rw [hzeta] at hbase
  convert hbase using 2
  ring

/-- Local Laurent series expansion of $\zeta_{A(k)}(s)$ around $s = 1$ (`C_H_Zeta.tex`,
Eq. `azetaL`): for $k \ge 1$ and $0 < \|s - 1\| < 1$,
$$\zeta_{A(k)}(s) - \frac{1}{k(s - 1)^2} - \frac{\gamma}{k(s - 1)}
  = \sum_{m=0}^\infty (-1)^m \frac{\gamma_{A(k)}(m)}{m!} (s - 1)^m.$$ -/
theorem hasSum_zetaA_laurent_at_one {k : ℕ} (hk : 1 ≤ k) {s : ℂ}
    (hs0 : 0 < ‖s - 1‖) (hs1 : ‖s - 1‖ < 1) :
    HasSum
      (fun m : ℕ ↦ (-1 : ℂ) ^ m * gammaA k m / (m.factorial : ℂ) * (s - 1) ^ m)
      (zetaA k s - (k : ℂ)⁻¹ / (s - 1) ^ 2 -
        ((Real.eulerMascheroniConstant : ℂ) / k) / (s - 1)) := by
  let F : ℂ → ℂ := fun z ↦
    zetaA k z - (k : ℂ)⁻¹ / (z - 1) ^ 2 - ((Real.eulerMascheroniConstant : ℂ) / k) / (z - 1)
  let h : ℂ → ℂ := fun z ↦ if z = 1 then limUnder (𝓝[≠] (1 : ℂ)) F else F z
  obtain ⟨h₀, hh₀_an, hh₀_ev⟩ := exists_analyticAt_zetaA_one hk
  have hlim_eq : limUnder (𝓝[≠] (1 : ℂ)) F = h₀ 1 :=
    (hh₀_an.continuousAt.continuousWithinAt.tendsto.congr' hh₀_ev.symm).limUnder_eq
  have hh_ev1 : h =ᶠ[𝓝 (1 : ℂ)] h₀ := by
    filter_upwards [eventually_nhdsWithin_iff.mp hh₀_ev] with z hz
    rcases eq_or_ne z 1 with rfl | hz1
    · simp [h, hlim_eq]
    · dsimp only [h]; rw [ite_eq_right hz1]; exact hz hz1
  have hh_diff : DifferentiableOn ℂ h (Metric.ball (1 : ℂ) 1) := by
    intro z hz
    rcases eq_or_ne z 1 with rfl | hz1
    · exact (hh₀_an.differentiableAt.congr_of_eventuallyEq hh_ev1).differentiableWithinAt
    · have hz_ball : z ∈ Metric.ball (1 : ℂ) 1 \ {(1 : ℂ)} := ⟨hz, hz1⟩
      have hopen : IsOpen (Metric.ball (1 : ℂ) 1 \ {(1 : ℂ)}) :=
        Metric.isOpen_ball.sdiff isClosed_singleton
      have hz_norm : ‖z - 1‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, zero_sub, norm_neg, norm_one] at hz_norm; linarith
      have hzodd : ∀ j : ℕ, z ≠ -((2 * j + 1 : ℕ) : ℂ) := fun j hzj ↦ by
        have hre : ‖z - 1‖ = 2 * ((j : ℝ) + 1) := by
          rw [hzj, show -((2 * j + 1 : ℕ) : ℂ) - 1 = ((-(2 * ((j : ℝ) + 1)) : ℝ) : ℂ) by
            push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_neg,
            abs_of_nonneg (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) j]
      have hz_dom : z ∈ ({(1 : ℂ), 0} ∪ Set.range (fun j : ℕ ↦ 1 - 2 * ((j + 1 : ℕ) : ℂ)))ᶜ :=
        (mem_compl_zetaA_poles_iff z).mpr ⟨hz1, hz0, hzodd⟩
      have hF_an : AnalyticAt ℂ F z :=
        ((analyticOnNhd_zetaA hk z hz_dom).sub
          (analyticAt_const.div ((analyticAt_id.sub analyticAt_const).pow 2)
            (pow_ne_zero 2 (sub_ne_zero.mpr hz1)))).sub
          (analyticAt_const.div (analyticAt_id.sub analyticAt_const)
            (sub_ne_zero.mpr hz1))
      have hev_z : h =ᶠ[𝓝 z] F :=
        Filter.eventually_of_mem (hopen.mem_nhds hz_ball) fun w hw ↦ ite_eq_right hw.2
      exact (hF_an.differentiableAt.congr_of_eventuallyEq hev_z).differentiableWithinAt
  have hs_mem : s ∈ Metric.ball (1 : ℂ) 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hs1
  have hs_ne : s ≠ 1 := fun h1 ↦ by simp [h1] at hs0
  have hts := Complex.hasSum_taylorSeries_on_ball hh_diff hs_mem
  have hh_an : AnalyticAt ℂ h 1 := hh₀_an.congr hh_ev1.symm
  have hh_ev' : (fun z : ℂ ↦ zetaA k z - (k : ℂ)⁻¹ / (z - 1) ^ 2 -
      ((Real.eulerMascheroniConstant : ℂ) / k) / (z - 1)) =ᶠ[𝓝[≠] (1 : ℂ)] h := by
    filter_upwards [self_mem_nhdsWithin] with z (hz1 : z ≠ 1)
    exact (ite_eq_right hz1).symm
  have hgammaA : ∀ m : ℕ, (-1 : ℂ) ^ m * gammaA k m = iteratedDeriv m h 1 := fun m ↦ by
    have hcoeff : gammaA k m = (-1 : ℂ) ^ m * iteratedDeriv m h 1 := by
      rw [gammaA_def, laurentCoeffAtOne_eq_of_analyticAt m hh_an hh_ev']
    have hsign : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    rw [hcoeff, ← mul_assoc, hsign, one_mul]
  rw [show h s = F s from ite_eq_right hs_ne] at hts
  refine hts.congr_fun fun m ↦ ?_
  rw [smul_eq_mul, smul_eq_mul, ← hgammaA m, div_eq_mul_inv]
  ring

end Papers.arxiv_2403_07123
