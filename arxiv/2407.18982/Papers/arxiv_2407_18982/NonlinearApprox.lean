module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Lin, Yasir Glani, Ping Luo, "Low-Latency
   Privacy-Preserving Deep Learning Design via Secure MPC", arXiv:2407.18982,
   https://arxiv.org/abs/2407.18982. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonlinear Function Approximations via Iterative MPC Operations (`arXiv:2407.18982`)

This module formalizes the four nonlinear approximation schemes from Section 4.3
(`\label{sec:nonlinear_approx}`, `main.tex:376-417`) of Ke Lin, Yasir Glani, and Ping Luo,
*"Low-Latency Privacy-Preserving Deep Learning Design via Secure MPC"* (`arXiv:2407.18982`):

1. **Exponentiation (`main.tex:380-386`):** iterative `d`-th powering computing
   `(1 + x / d^n)^(d^n)` in `n` rounds of `d`-ary multiplication, converging to `exp x` for `d ≥ 2`.
2. **Logarithm (`main.tex:388-396`):** Householder iteration `h_n = 1 - x e^{-y_n}`,
   `y_{n+1} = y_n - ∑_{k=1}^p h_n^k / k` (and its exact infinite-series limit `p → ∞`), with
   explicit order-`(p + 1)` single-step error bound and global convergence for `y₀ ≥ log x`.
3. **Reciprocal (`main.tex:398-405`):** Newton-Raphson iteration `y_{n+1} = y_n (2 - x y_n) =
   2 y_n - x y_n y_n` (realizable via a single ternary multiplication), with exact quadratic
   residual law `1 - x y_n = (1 - x y_0)^(2^n)` and convergence to `x⁻¹`.
4. **Trigonometry (`main.tex:407-415`):** `sin x = Im(e^{ix})` and `cos x = Re(e^{ix})`
   approximated via complex exponentiation with `d = 2`.

All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2407_18982

open Filter Topology

private theorem tendsto_pow_nat_atTop {d : ℕ} (hd : 2 ≤ d) :
    Tendsto (fun n : ℕ => d ^ n) atTop atTop :=
  tendsto_atTop_mono (fun n => (Nat.lt_pow_self (by omega : 1 < d)).le) tendsto_id

/-! ### Exponentiation (`main.tex:380-386`) -/

/-- One iteration step `u ↦ u^d` of the `d`-ary iterative exponentiation scheme
(Section 4.3, `main.tex:383-386`). -/
@[expose] def expApproxStep {M : Type*} [Monoid M] (d : ℕ) (u : M) : M :=
  u ^ d

/-- Real `n`-round `d`-ary exponentiation approximation `(1 + x / d^n)^(d^n)`
(Section 4.3, `main.tex:384`). -/
@[expose] noncomputable def expApproxReal (d n : ℕ) (x : ℝ) : ℝ :=
  (1 + x / (d : ℝ) ^ n) ^ (d ^ n)

/-- Complex `n`-round `d`-ary exponentiation approximation `(1 + z / d^n)^(d^n)`
(Section 4.3, `main.tex:384, 408-414`). -/
@[expose] noncomputable def expApproxComplex (d n : ℕ) (z : ℂ) : ℂ :=
  (1 + z / (d : ℂ) ^ n) ^ (d ^ n)

/-- Iterating `u ↦ u^d` for `n` rounds computes `u^(d^n)` (Section 4.3, `main.tex:386`). -/
theorem expApproxStep_iterate_eq {M : Type*} [Monoid M] (d n : ℕ) (u : M) :
    (expApproxStep d)^[n] u = u ^ (d ^ n) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, expApproxStep, ← pow_mul, ← pow_succ]

/-- Starting at `1 + x / d^n` and iterating `d`-th powering `n` times produces
`expApproxReal d n x` (Section 4.3, `main.tex:384-386`). -/
theorem expApproxStep_iterate_real (d n : ℕ) (x : ℝ) :
    (expApproxStep d)^[n] (1 + x / (d : ℝ) ^ n) = expApproxReal d n x :=
  expApproxStep_iterate_eq d n _

/-- Convergence of the iterative real exponentiation approximation: for `d ≥ 2`,
`(1 + x / d^n)^(d^n) → exp x` as `n → ∞` (Section 4.3, `main.tex:384`). -/
theorem tendsto_expApproxReal {d : ℕ} (hd : 2 ≤ d) (x : ℝ) :
    Tendsto (fun n : ℕ => expApproxReal d n x) atTop (𝓝 (Real.exp x)) := by
  have hcomp := (Real.tendsto_one_add_div_pow_exp x).comp (tendsto_pow_nat_atTop hd)
  refine hcomp.congr fun n => ?_
  simp only [Function.comp_apply, expApproxReal, Nat.cast_pow]

/-- Convergence of the iterative complex exponentiation approximation: for `d ≥ 2`,
`(1 + z / d^n)^(d^n) → exp z` as `n → ∞` (Section 4.3, `main.tex:384, 408-414`). -/
theorem tendsto_expApproxComplex {d : ℕ} (hd : 2 ≤ d) (z : ℂ) :
    Tendsto (fun n : ℕ => expApproxComplex d n z) atTop (𝓝 (Complex.exp z)) := by
  have hcomp := (Complex.tendsto_one_add_div_pow_exp z).comp (tendsto_pow_nat_atTop hd)
  refine hcomp.congr fun n => ?_
  simp only [Function.comp_apply, expApproxComplex, Nat.cast_pow]

/-! ### Logarithm via Householder iteration (`main.tex:388-396`) -/

/-- Householder residual `h = 1 - x e^{-y}` for approximating `log x`
(Section 4.3, `main.tex:392`). -/
@[expose] noncomputable def logHouseholderResidual (x y : ℝ) : ℝ :=
  1 - x * Real.exp (-y)

/-- One step of the degree-`p` truncated Householder iteration for `log x`:
`y' = y - ∑_{k=1}^p h^k / k` where `h = 1 - x e^{-y}` (Section 4.3, `main.tex:392-396`). -/
@[expose] noncomputable def logHouseholderStep (p : ℕ) (x y : ℝ) : ℝ :=
  y - ∑ k ∈ Finset.range p, (logHouseholderResidual x y) ^ (k + 1) / (k + 1 : ℝ)

/-- `n`-th iterate of the degree-`p` Householder method for `log x` starting at `y₀`
(Section 4.3, `main.tex:392-396`). -/
@[expose] noncomputable def logHouseholderIter (p : ℕ) (x y₀ : ℝ) (n : ℕ) : ℝ :=
  (logHouseholderStep p x)^[n] y₀

/-- Infinite-series identity for the Householder logarithm update: when `x > 0` and
`|1 - x e^{-y}| < 1`, the series `∑_{k=1}^∞ h^k / k` converges to `y - log x`
(Section 4.3, `main.tex:392-393`). -/
theorem logHouseholderSeries_hasSum {x y : ℝ} (hx : 0 < x)
    (hh : |logHouseholderResidual x y| < 1) :
    HasSum (fun k : ℕ => (logHouseholderResidual x y) ^ (k + 1) / (k + 1 : ℝ))
      (y - Real.log x) := by
  have hsum := Real.hasSum_pow_div_log_of_abs_lt_one hh
  have hlog : -Real.log (1 - logHouseholderResidual x y) = y - Real.log x := by
    have hsub : 1 - logHouseholderResidual x y = x * Real.exp (-y) := by
      simp only [logHouseholderResidual]
      ring
    rw [hsub, Real.log_mul (ne_of_gt hx) (ne_of_gt (Real.exp_pos (-y))), Real.log_exp]
    ring
  rwa [hlog] at hsum

/-- Exact one-step convergence of the full infinite Householder series
`y - ∑_{k=1}^∞ h^k / k = log x` when `x > 0` and `|1 - x e^{-y}| < 1`
(Section 4.3, `main.tex:392-393`). -/
theorem logHouseholderInfinite_eq_log {x y : ℝ} (hx : 0 < x)
    (hh : |logHouseholderResidual x y| < 1) :
    y - ∑' k : ℕ, (logHouseholderResidual x y) ^ (k + 1) / (k + 1 : ℝ) = Real.log x := by
  rw [(logHouseholderSeries_hasSum hx hh).tsum_eq]
  ring

/-- Exact tail-series representation of the degree-`p` truncated Householder step error:
`y_{n+1} - log x = ∑_{k=0}^∞ h^{k+p+1} / (k + p + 1)` (Section 4.3, `main.tex:393-396`). -/
theorem logHouseholderStep_sub_log_hasSum {x y : ℝ} (p : ℕ) (hx : 0 < x)
    (hh : |logHouseholderResidual x y| < 1) :
    HasSum (fun k : ℕ => (logHouseholderResidual x y) ^ (k + p + 1) / (k + p + 1 : ℝ))
      (logHouseholderStep p x y - Real.log x) := by
  have hfull := logHouseholderSeries_hasSum hx hh
  have htail := (hasSum_nat_add_iff' p).mpr hfull
  have hval : (y - Real.log x) -
      ∑ k ∈ Finset.range p, (logHouseholderResidual x y) ^ (k + 1) / (k + 1 : ℝ) =
      logHouseholderStep p x y - Real.log x := by
    simp only [logHouseholderStep]
    ring
  rw [hval] at htail
  exact htail.congr_fun fun k => by
    push_cast
    ring

/-- Order-`(p + 1)` single-step error bound for the degree-`p` truncated Householder logarithm
update (Section 4.3, `main.tex:393-396`):
`|logHouseholderStep p x y - log x| ≤ |h|^(p + 1) / ((p + 1) * (1 - |h|))`. -/
theorem logHouseholderStep_error_le {x y : ℝ} (p : ℕ) (hx : 0 < x)
    (hh : |logHouseholderResidual x y| < 1) :
    |logHouseholderStep p x y - Real.log x| ≤
      |logHouseholderResidual x y| ^ (p + 1) /
        ((p + 1 : ℝ) * (1 - |logHouseholderResidual x y|)) := by
  set h := logHouseholderResidual x y
  have htail := logHouseholderStep_sub_log_hasSum p hx hh
  have hgeom : HasSum (fun k : ℕ => |h| ^ (p + 1) / (p + 1 : ℝ) * |h| ^ k)
      (|h| ^ (p + 1) / (p + 1 : ℝ) * (1 - |h|)⁻¹) :=
    (hasSum_geometric_of_lt_one (abs_nonneg h) hh).mul_left _
  have hle_term : ∀ k : ℕ, ‖h ^ (k + p + 1) / (k + p + 1 : ℝ)‖ ≤
      |h| ^ (p + 1) / (p + 1 : ℝ) * |h| ^ k := by
    intro k
    rw [Real.norm_eq_abs, abs_div, abs_pow,
      abs_of_pos (by positivity : (0 : ℝ) < (k + p + 1 : ℝ))]
    have hpow : |h| ^ (k + p + 1) = |h| ^ (p + 1) * |h| ^ k := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hbound : ‖logHouseholderStep p x y - Real.log x‖ ≤
      |h| ^ (p + 1) / (p + 1 : ℝ) * (1 - |h|)⁻¹ := by
    rw [← htail.tsum_eq]
    have hsumm : Summable (fun k : ℕ => ‖h ^ (k + p + 1) / (k + p + 1 : ℝ)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle_term hgeom.summable
    calc ‖∑' k : ℕ, h ^ (k + p + 1) / (k + p + 1 : ℝ)‖
        ≤ ∑' k : ℕ, ‖h ^ (k + p + 1) / (k + p + 1 : ℝ)‖ := norm_tsum_le_tsum_norm hsumm
      _ ≤ ∑' k : ℕ, |h| ^ (p + 1) / (p + 1 : ℝ) * |h| ^ k :=
        hsumm.tsum_le_tsum hle_term hgeom.summable
      _ = |h| ^ (p + 1) / (p + 1 : ℝ) * (1 - |h|)⁻¹ := hgeom.tsum_eq
  rw [Real.norm_eq_abs] at hbound
  calc |logHouseholderStep p x y - Real.log x|
      ≤ |h| ^ (p + 1) / (p + 1 : ℝ) * (1 - |h|)⁻¹ := hbound
    _ = |h| ^ (p + 1) / ((p + 1 : ℝ) * (1 - |h|)) := by
      rw [← div_eq_mul_inv, div_div]

/-- One-step invariant and quadratic contraction of the degree-`p` Householder logarithm iteration
for `p ≥ 1`, `x > 0`, and `y ≥ log x`. -/
theorem logHouseholderStep_ge_log_and_residual_le_sq {p : ℕ} (hp : 1 ≤ p) {x y : ℝ}
    (hx : 0 < x) (hy : Real.log x ≤ y) :
    Real.log x ≤ logHouseholderStep p x y ∧
      0 ≤ logHouseholderResidual x (logHouseholderStep p x y) ∧
      logHouseholderResidual x (logHouseholderStep p x y) ≤
        (logHouseholderResidual x y) ^ 2 := by
  set h := logHouseholderResidual x y
  have hxe_pos : 0 < x * Real.exp (-y) := mul_pos hx (Real.exp_pos (-y))
  have hxe_le : x * Real.exp (-y) ≤ 1 := by
    have h1 : Real.log x - y ≤ 0 := sub_nonpos.mpr hy
    have h2 : Real.exp (Real.log x - y) ≤ 1 := Real.exp_le_one_iff.mpr h1
    rwa [Real.exp_sub, Real.exp_log hx, div_eq_mul_inv, ← Real.exp_neg] at h2
  have hh_nonneg : 0 ≤ h := sub_nonneg.mpr hxe_le
  have hh_lt_one : h < 1 := sub_lt_self 1 hxe_pos
  have hh_abs : |h| < 1 := by rwa [abs_of_nonneg hh_nonneg]
  have htail := logHouseholderStep_sub_log_hasSum p hx hh_abs
  have hy'_ge : Real.log x ≤ logHouseholderStep p x y := by
    have hnonneg : 0 ≤ logHouseholderStep p x y - Real.log x := by
      rw [← htail.tsum_eq]
      exact tsum_nonneg fun k => div_nonneg (pow_nonneg hh_nonneg _) (by positivity)
    linarith
  have hh'_nonneg : 0 ≤ logHouseholderResidual x (logHouseholderStep p x y) := by
    have h1 : Real.log x - logHouseholderStep p x y ≤ 0 := sub_nonpos.mpr hy'_ge
    have h2 : Real.exp (Real.log x - logHouseholderStep p x y) ≤ 1 := Real.exp_le_one_iff.mpr h1
    rw [Real.exp_sub, Real.exp_log hx, div_eq_mul_inv, ← Real.exp_neg] at h2
    exact sub_nonneg.mpr h2
  have hpoly_ge : h ≤ ∑ k ∈ Finset.range p, h ^ (k + 1) / (k + 1 : ℝ) := by
    have h0 : 0 ∈ Finset.range p := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun k : ℕ => h ^ (k + 1) / (k + 1 : ℝ))
      (fun k _ => div_nonneg (pow_nonneg hh_nonneg _) (by positivity)) h0
    simpa using hle
  have hexp_ge : 1 + h ≤ Real.exp (∑ k ∈ Finset.range p, h ^ (k + 1) / (k + 1 : ℝ)) := by
    calc 1 + h ≤ Real.exp h := by linarith [Real.add_one_le_exp h]
      _ ≤ Real.exp (∑ k ∈ Finset.range p, h ^ (k + 1) / (k + 1 : ℝ)) :=
        Real.exp_le_exp.mpr hpoly_ge
  have hxe'_ge : 1 - h ^ 2 ≤ x * Real.exp (-logHouseholderStep p x y) := by
    have h1h : 1 - h = x * Real.exp (-y) := by
      simp only [h, logHouseholderResidual]
      ring
    have hneg : -logHouseholderStep p x y =
        -y + ∑ k ∈ Finset.range p, h ^ (k + 1) / (k + 1 : ℝ) := by
      simp only [logHouseholderStep, h]
      ring
    have hfactor : x * Real.exp (-logHouseholderStep p x y) =
        (1 - h) * Real.exp (∑ k ∈ Finset.range p, h ^ (k + 1) / (k + 1 : ℝ)) := by
      rw [hneg, Real.exp_add, ← mul_assoc, ← h1h]
    rw [hfactor]
    calc 1 - h ^ 2 = (1 - h) * (1 + h) := by ring
      _ ≤ (1 - h) * Real.exp (∑ k ∈ Finset.range p, h ^ (k + 1) / (k + 1 : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp_ge (by linarith)
  refine ⟨hy'_ge, hh'_nonneg, ?_⟩
  simp only [logHouseholderResidual]
  linarith

/-- Global convergence of the degree-`p` Householder logarithm iteration for `p ≥ 1`, `x > 0`,
and any upper initial guess `y₀ ≥ log x` (Section 4.3, `main.tex:388-396`). -/
theorem tendsto_logHouseholderIter {p : ℕ} (hp : 1 ≤ p) {x y₀ : ℝ}
    (hx : 0 < x) (hy₀ : Real.log x ≤ y₀) :
    Tendsto (logHouseholderIter p x y₀) atTop (𝓝 (Real.log x)) := by
  set h₀ := logHouseholderResidual x y₀
  have hxe₀_pos : 0 < x * Real.exp (-y₀) := mul_pos hx (Real.exp_pos (-y₀))
  have hxe₀_le : x * Real.exp (-y₀) ≤ 1 := by
    have h2 : Real.exp (Real.log x - y₀) ≤ 1 := Real.exp_le_one_iff.mpr (sub_nonpos.mpr hy₀)
    rwa [Real.exp_sub, Real.exp_log hx, div_eq_mul_inv, ← Real.exp_neg] at h2
  have hh₀_nonneg : 0 ≤ h₀ := sub_nonneg.mpr hxe₀_le
  have hh₀_lt_one : h₀ < 1 := sub_lt_self 1 hxe₀_pos
  have hinv : ∀ n : ℕ, Real.log x ≤ logHouseholderIter p x y₀ n ∧
      0 ≤ logHouseholderResidual x (logHouseholderIter p x y₀ n) ∧
      logHouseholderResidual x (logHouseholderIter p x y₀ n) ≤ h₀ ^ (2 ^ n) := by
    intro n
    induction n with
    | zero =>
      simp only [logHouseholderIter, Function.iterate_zero, id_eq, pow_zero, pow_one]
      exact ⟨hy₀, hh₀_nonneg, le_rfl⟩
    | succ k ih =>
      rcases ih with ⟨hyk, hhk_nn, hhk_le⟩
      have hstep := logHouseholderStep_ge_log_and_residual_le_sq hp hx hyk
      refine ⟨?_, ?_, ?_⟩
      · simpa [logHouseholderIter, Function.iterate_succ_apply'] using hstep.1
      · simpa [logHouseholderIter, Function.iterate_succ_apply'] using hstep.2.1
      · have hsq : (logHouseholderResidual x (logHouseholderIter p x y₀ k)) ^ 2 ≤
            (h₀ ^ (2 ^ k)) ^ 2 :=
          pow_le_pow_left₀ hhk_nn hhk_le 2
        have hpow : (h₀ ^ (2 ^ k)) ^ 2 = h₀ ^ (2 ^ (k + 1)) := by
          rw [← pow_mul, pow_succ]
        simpa [logHouseholderIter, Function.iterate_succ_apply', hpow] using hstep.2.2.trans hsq
  have hh_tendsto : Tendsto (fun n => logHouseholderResidual x (logHouseholderIter p x y₀ n))
      atTop (𝓝 0) := by
    refine squeeze_zero (fun n => (hinv n).2.1) (fun n => (hinv n).2.2) ?_
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one hh₀_nonneg hh₀_lt_one).comp
      (tendsto_pow_nat_atTop (le_refl 2))
  have h1sub : Tendsto (fun n => 1 - logHouseholderResidual x (logHouseholderIter p x y₀ n))
      atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hh_tendsto
  have hlog_tendsto :
      Tendsto (fun n => Real.log (1 - logHouseholderResidual x (logHouseholderIter p x y₀ n)))
        atTop (𝓝 (Real.log 1)) :=
    (Real.continuousAt_log one_ne_zero).tendsto.comp h1sub
  rw [Real.log_one] at hlog_tendsto
  have hsub_tendsto : Tendsto (fun n => Real.log x - logHouseholderIter p x y₀ n)
      atTop (𝓝 0) := by
    refine hlog_tendsto.congr fun n => ?_
    have h1 : 1 - logHouseholderResidual x (logHouseholderIter p x y₀ n) =
        x * Real.exp (-logHouseholderIter p x y₀ n) := by
      simp only [logHouseholderResidual]
      ring
    rw [h1, Real.log_mul (ne_of_gt hx) (ne_of_gt (Real.exp_pos _)), Real.log_exp]
    ring
  have hlim : Tendsto (fun n => Real.log x - (Real.log x - logHouseholderIter p x y₀ n))
      atTop (𝓝 (Real.log x - 0)) :=
    (tendsto_const_nhds (x := Real.log x)).sub hsub_tendsto
  rw [sub_zero] at hlim
  exact hlim.congr fun n => by ring

/-! ### Reciprocal via Newton-Raphson iteration (`main.tex:398-405`) -/

/-- One Newton-Raphson step `y ↦ y * (2 - x * y)` for approximating `1 / x`
(Section 4.3, `main.tex:402`). -/
@[expose] def reciprocalNewtonStep {R : Type*} [Ring R] (x y : R) : R :=
  y * (2 - x * y)

/-- `n`-th Newton-Raphson iterate for `1 / x` starting from initial guess `y₀`
(Section 4.3, `main.tex:399-405`). -/
@[expose] def reciprocalNewtonIter {R : Type*} [Ring R] (x y₀ : R) (n : ℕ) : R :=
  (reciprocalNewtonStep x)^[n] y₀

/-- Ternary-multiplication form `y (2 - x y) = 2 y - x y y` enabling a single ternary
multivariate multiplication round per Newton-Raphson iteration (Section 4.3, `main.tex:402-403`). -/
theorem reciprocalNewtonStep_eq_ternary {R : Type*} [CommRing R] (x y : R) :
    reciprocalNewtonStep x y = 2 * y - x * y * y := by
  simp only [reciprocalNewtonStep]
  ring

/-- Quadratic residual identity `1 - x y_{n+1} = (1 - x y_n)^2` over any commutative ring `R`. -/
theorem reciprocalNewtonStep_residual {R : Type*} [CommRing R] (x y : R) :
    1 - x * reciprocalNewtonStep x y = (1 - x * y) ^ 2 := by
  simp only [reciprocalNewtonStep]
  ring

/-- Closed-form residual after `n` Newton-Raphson steps: `1 - x y_n = (1 - x y_0)^(2^n)`. -/
theorem reciprocalNewtonIter_residual {R : Type*} [CommRing R] (x y₀ : R) (n : ℕ) :
    1 - x * reciprocalNewtonIter x y₀ n = (1 - x * y₀) ^ (2 ^ n) := by
  induction n with
  | zero => simp [reciprocalNewtonIter]
  | succ k ih =>
    rw [reciprocalNewtonIter, Function.iterate_succ_apply', reciprocalNewtonStep_residual,
      ← reciprocalNewtonIter, ih, ← pow_mul, pow_succ]

/-- Quadratic convergence of Newton-Raphson reciprocal iteration: for `x ≠ 0` and
`|1 - x y₀| < 1`, `reciprocalNewtonIter x y₀ n → x⁻¹` as `n → ∞`
(Section 4.3, `main.tex:398-405`). -/
theorem tendsto_reciprocalNewtonIter {x y₀ : ℝ} (hx : x ≠ 0) (h0 : |1 - x * y₀| < 1) :
    Tendsto (reciprocalNewtonIter x y₀) atTop (𝓝 x⁻¹) := by
  have hres : Tendsto (fun n : ℕ => (1 - x * y₀) ^ (2 ^ n)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_abs_lt_one h0).comp (tendsto_pow_nat_atTop (le_refl 2))
  have hlim : Tendsto (fun n : ℕ => (1 - (1 - x * y₀) ^ (2 ^ n)) / x) atTop (𝓝 ((1 - 0) / x)) :=
    ((tendsto_const_nhds (x := (1 : ℝ))).sub hres).div_const x
  rw [sub_zero, one_div] at hlim
  refine hlim.congr fun n => ?_
  have hr := reciprocalNewtonIter_residual x y₀ n
  field_simp [hx]
  linarith

/-! ### Trigonometry via complex exponentiation with `d = 2` (`main.tex:407-415`) -/

/-- Iterative `d = 2` complex-exponentiation approximation to `sin x`
(Section 4.3, `main.tex:408-414`). -/
@[expose] noncomputable def sinApprox (n : ℕ) (x : ℝ) : ℝ :=
  (expApproxComplex 2 n (Complex.I * x)).im

/-- Iterative `d = 2` complex-exponentiation approximation to `cos x`
(Section 4.3, `main.tex:408-414`). -/
@[expose] noncomputable def cosApprox (n : ℕ) (x : ℝ) : ℝ :=
  (expApproxComplex 2 n (Complex.I * x)).re

/-- Euler identity `sin x = Im(e^{ix})` (Section 4.3, `main.tex:411`). -/
theorem sin_eq_im_exp_mul_I (x : ℝ) :
    Real.sin x = (Complex.exp (Complex.I * x)).im := by
  rw [mul_comm, Complex.exp_mul_I]
  simp [Complex.sin_ofReal_re]

/-- Euler identity `cos x = Re(e^{ix})` (Section 4.3, `main.tex:412`). -/
theorem cos_eq_re_exp_mul_I (x : ℝ) :
    Real.cos x = (Complex.exp (Complex.I * x)).re := by
  rw [mul_comm, Complex.exp_mul_I]
  simp [Complex.cos_ofReal_re]

/-- Convergence of the `d = 2` complex-exponentiation sine approximation
`Im((1 + i x / 2^n)^(2^n)) → sin x` (Section 4.3, `main.tex:408-414`). -/
theorem tendsto_sinApprox (x : ℝ) :
    Tendsto (fun n : ℕ => sinApprox n x) atTop (𝓝 (Real.sin x)) := by
  rw [sin_eq_im_exp_mul_I]
  exact Complex.continuous_im.continuousAt.tendsto.comp
    (tendsto_expApproxComplex (le_refl 2) (Complex.I * x))

/-- Convergence of the `d = 2` complex-exponentiation cosine approximation
`Re((1 + i x / 2^n)^(2^n)) → cos x` (Section 4.3, `main.tex:408-414`). -/
theorem tendsto_cosApprox (x : ℝ) :
    Tendsto (fun n : ℕ => cosApprox n x) atTop (𝓝 (Real.cos x)) := by
  rw [cos_eq_re_exp_mul_I]
  exact Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_expApproxComplex (le_refl 2) (Complex.I * x))

end Papers.arxiv_2407_18982
