module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Del Monte, Pietro Longhi,
   "Monodromies of Second Order $q$-difference Equations from the WKB Approximation",
   arXiv:2406.00175 (v1), https://arxiv.org/abs/2406.00175. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2406_00175.Basic
public import Papers.arxiv_2406_00175.StokesData

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Examples: The $q$-Airy, Ramanujan, and $q$-Airy$_\kappa$ Equations

This module formalizes the $q$-Airy equation, the Ramanujan function and quantum mirror curve
of $\mathbb{C}^3$, and the $q$-Airy$_\kappa$ deformation from Del Monte and Longhi,
*Monodromies of Second Order $q$-difference Equations from the WKB Approximation*
(`arXiv:2406.00175v1`), under standard Lean axioms:

1. **The $q$-Airy equation**: equivalence with the involutive $q$-difference form, the exact
   formal power-series solution built from `TauCeti.qPochhammer`, analytic convergence for
   $\|q\| < 1$, and the analytic universal-cover solution for $\mathrm{Re}\,\hbar < 0$.
2. **Birkhoff local monodromy and WKB monodromy of $q$-Airy**: the WKB spectral curve, the
   companion matrix $A_0$ and its eigenvalues $\pm i = e^{\pm i\pi/2}$, the semiclassical
   residue at $x = 0$, Birkhoff local monodromy, WKB monodromy over $\mathbb{C}$ and over
   $\mathbb{C}[T, T^{-1}]$ with constant trace $Y^{-2} + Y^2$, and the D0-brane identification.
3. **The Ramanujan function and $\mathbb{C}^3$ mirror curve**: the formal power-series and
   analytic $q$-difference equations for $\mathrm{A}_q(x)$, the exact involutive gauge reduction
   on the universal cover, and the identification with $1 - Y + x Y^2 = 0$.
4. **The $q$-Airy$_\kappa$ deformation**: companion matrix $A_0(\kappa)$ with eigenvalues
   $e^{\pm\mu}$ for $\kappa = \cosh\mu$, turning points at $x = -\kappa \pm 1$, residue and
   quantum period formulas, Birkhoff and WKB monodromies with constant trace
   $(Y_1 Y_2)^{-1} + Y_1 Y_2 = 2\cos(2\pi\mu/\hbar)$, D2-brane identification, and the
   degeneration limits $\kappa \in \{0, 1, -1\}$.
-/

namespace Papers.arxiv_2406_00175

public section

open Complex Matrix

/-! ### 1. The $q$-Airy Equation and Exact $q$-Series Solution -/

/-- A function `ψ : ℂ → ℂ` solves the $q$-Airy difference equation if
`ψ (q ^ 2 * x) - 2 * x * ψ (q * x) + ψ x = 0` for all `x : ℂ`. -/
def IsQAirySolution (q : ℂ) (ψ : ℂ → ℂ) : Prop :=
  ∀ x : ℂ, ψ (q ^ 2 * x) - 2 * x * ψ (q * x) + ψ x = 0

@[simp]
theorem isQAirySolution_iff (q : ℂ) (ψ : ℂ → ℂ) :
    IsQAirySolution q ψ ↔ ∀ x : ℂ, ψ (q ^ 2 * x) - 2 * x * ψ (q * x) + ψ x = 0 := by
  rfl

/-- For `q ≠ 0`, the $q$-Airy equation is equivalent to the involutive $q$-difference equation
with potential `T(x) = q⁻¹ * x`. -/
theorem isQAirySolution_iff_isInvolutiveQDE {q : ℂ} (hq : q ≠ 0) (ψ : ℂ → ℂ) :
    IsQAirySolution q ψ ↔ IsInvolutiveQDE q (fun x ↦ q⁻¹ * x) ψ := by
  simp only [isQAirySolution_iff, isInvolutiveQDE_iff]
  constructor
  · intro h x
    have hx := h (q⁻¹ * x)
    have hq2 : q ^ 2 * (q⁻¹ * x) = q * x := by
      rw [sq, mul_assoc, mul_inv_cancel_left₀ hq]
    have hq1 : q * (q⁻¹ * x) = x := mul_inv_cancel_left₀ hq x
    rw [hq2, hq1] at hx
    linear_combination hx
  · intro h x
    have hx := h (q * x)
    have hq2 : q * (q * x) = q ^ 2 * x := by ring
    have hq1 : q⁻¹ * (q * x) = x := inv_mul_cancel_left₀ hq x
    rw [hq2, hq1] at hx
    linear_combination hx

/-- For `q ≠ 0`, shifting the argument `x ↦ q * x` identifies solutions of the $q$-Airy equation
with solutions of the involutive equation `ψ̃(q * x) + ψ̃(q⁻¹ * x) = 2 * x * ψ̃(x)`. -/
theorem isQAirySolution_iff_isInvolutiveQDE_shift {q : ℂ} (hq : q ≠ 0) (ψ : ℂ → ℂ) :
    IsQAirySolution q ψ ↔ IsInvolutiveQDE q (fun x ↦ x) (fun x ↦ ψ (q * x)) := by
  simp only [isQAirySolution_iff, isInvolutiveQDE_iff]
  refine forall_congr' fun x ↦ ?_
  have hq2 : q * (q * x) = q ^ 2 * x := by ring
  have hq1 : q * (q⁻¹ * x) = x := mul_inv_cancel_left₀ hq x
  rw [hq2, hq1]
  constructor <;> intro h <;> linear_combination h

/-- Product identity `(q; q)_n (-q; q)_n = (q^2; q^2)_n` for finite $q$-Pochhammer symbols. -/
theorem qPochhammer_mul_neg (q : ℂ) (n : ℕ) :
    TauCeti.qPochhammer q q n * TauCeti.qPochhammer (-q) q n =
      TauCeti.qPochhammer (q ^ 2) (q ^ 2) n := by
  induction n with
  | zero =>
    simp [TauCeti.qPochhammer_zero]
  | succ m ih =>
    rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ]
    calc
      TauCeti.qPochhammer q q m * (1 - q * q ^ m) *
          (TauCeti.qPochhammer (-q) q m * (1 - -q * q ^ m)) =
        (TauCeti.qPochhammer q q m * TauCeti.qPochhammer (-q) q m) *
          ((1 - q * q ^ m) * (1 - -q * q ^ m)) := by ring
      _ = TauCeti.qPochhammer (q ^ 2) (q ^ 2) m * (1 - q ^ 2 * (q ^ 2) ^ m) := by
        rw [ih]
        congr 1
        rw [← pow_mul, mul_comm 2 m, pow_mul]
        ring

/-- Coefficient `q ^ (n * (n - 1) / 2) * (-2 * I) ^ n / ((q; q)_n * (-q; q)_n)` of the $q$-Airy
power series. -/
noncomputable def qAirySeriesCoeff (q : ℂ) (n : ℕ) : ℂ :=
  q ^ (n * (n - 1) / 2) * (-2 * Complex.I) ^ n /
    (TauCeti.qPochhammer q q n * TauCeti.qPochhammer (-q) q n)

theorem qAirySeriesCoeff_def (q : ℂ) :
    qAirySeriesCoeff q = fun n ↦
      q ^ (n * (n - 1) / 2) * (-2 * Complex.I) ^ n /
        (TauCeti.qPochhammer q q n * TauCeti.qPochhammer (-q) q n) := by
  rfl

@[simp]
theorem qAirySeriesCoeff_apply (q : ℂ) (n : ℕ) :
    qAirySeriesCoeff q n =
      q ^ (n * (n - 1) / 2) * (-2 * Complex.I) ^ n /
        (TauCeti.qPochhammer q q n * TauCeti.qPochhammer (-q) q n) := by
  rfl

/-- Constant term of the $q$-Airy power series is `1`. -/
theorem qAirySeriesCoeff_zero (q : ℂ) : qAirySeriesCoeff q 0 = 1 := by
  simp [TauCeti.qPochhammer_zero]

/-- Rewriting `qAirySeriesCoeff` with denominator `(q^2; q^2)_n`. -/
theorem qAirySeriesCoeff_eq_div_sq (q : ℂ) (n : ℕ) :
    qAirySeriesCoeff q n =
      q ^ (n * (n - 1) / 2) * (-2 * Complex.I) ^ n / TauCeti.qPochhammer (q ^ 2) (q ^ 2) n := by
  rw [qAirySeriesCoeff_apply, qPochhammer_mul_neg]

private theorem qAiry_tri_succ (n : ℕ) : (n + 1) * n / 2 = n * (n - 1) / 2 + n := by
  cases n with
  | zero => simp
  | succ m =>
    have hmul : (m + 2) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
    simp only [Nat.add_sub_cancel]
    rw [hmul, Nat.add_mul_div_left _ _ Nat.zero_lt_two]

/-- Two-term recurrence satisfied by the $q$-Airy series coefficients whenever `q^(2n) ≠ 1` for
all `n ≥ 1`. -/
theorem qAirySeriesCoeff_recurrence {q : ℂ} (hq : ∀ n : ℕ, 1 ≤ n → q ^ (2 * n) ≠ 1) (n : ℕ) :
    (1 - q ^ (2 * (n + 1))) * qAirySeriesCoeff q (n + 1) +
      2 * Complex.I * q ^ n * qAirySeriesCoeff q n = 0 := by
  rw [qAirySeriesCoeff_eq_div_sq, qAirySeriesCoeff_eq_div_sq]
  have h1ne : 1 - q ^ (2 * (n + 1)) ≠ 0 :=
    sub_ne_zero.mpr (hq (n + 1) (Nat.succ_le_succ (Nat.zero_le n))).symm
  have hpow : q ^ 2 * (q ^ 2) ^ n = q ^ (2 * (n + 1)) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  have hpoch :
      TauCeti.qPochhammer (q ^ 2) (q ^ 2) (n + 1) =
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) n * (1 - q ^ (2 * (n + 1))) := by
    rw [TauCeti.qPochhammer_succ, hpow]
  have htri : (n + 1) * (n + 1 - 1) / 2 = n * (n - 1) / 2 + n := by
    simpa [Nat.add_sub_cancel] using qAiry_tri_succ n
  have hcancel :
      (1 - q ^ (2 * (n + 1))) *
          (q ^ ((n + 1) * (n + 1 - 1) / 2) * (-2 * Complex.I) ^ (n + 1) /
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) (n + 1)) =
        -(2 * Complex.I * q ^ n *
          (q ^ (n * (n - 1) / 2) * (-2 * Complex.I) ^ n /
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) n)) := by
    rw [hpoch, mul_comm (1 - q ^ (2 * (n + 1))), div_mul_eq_mul_div, mul_div_mul_right _ _ h1ne,
      htri, pow_add, pow_succ]
    ring
  rw [hcancel, neg_add_cancel]

/-- The formal $q$-Airy power series $\mathrm{Ai}_q(-2ix)$ in
$\mathbb{C}\llbracket x\rrbracket$. -/
noncomputable def qAiryPowerSeries (q : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (qAirySeriesCoeff q)

theorem qAiryPowerSeries_def (q : ℂ) :
    qAiryPowerSeries q = PowerSeries.mk (qAirySeriesCoeff q) := by
  rfl

@[simp]
theorem coeff_qAiryPowerSeries (q : ℂ) (n : ℕ) :
    PowerSeries.coeff n (qAiryPowerSeries q) = qAirySeriesCoeff q n := by
  rw [qAiryPowerSeries_def, PowerSeries.coeff_mk]

/-- The formal $q$-Airy power series is nonzero (its constant term is `1`). -/
theorem qAiryPowerSeries_ne_zero (q : ℂ) : qAiryPowerSeries q ≠ 0 := by
  intro h
  have hc := congrArg (PowerSeries.coeff (R := ℂ) 0) h
  rw [coeff_qAiryPowerSeries, qAirySeriesCoeff_zero, map_zero] at hc
  exact one_ne_zero hc

/-- Exact formal $q$-difference equation solved by `qAiryPowerSeries q`:
`-f(q^2 x) + 2 i x f(q x) + f(x) = 0`. -/
theorem qAiryPowerSeries_solves {q : ℂ} (hq : ∀ n : ℕ, 1 ≤ n → q ^ (2 * n) ≠ 1) :
    -PowerSeries.rescale (q ^ 2) (qAiryPowerSeries q) +
      (2 * Complex.I) • (PowerSeries.X * PowerSeries.rescale q (qAiryPowerSeries q)) +
      qAiryPowerSeries q = 0 := by
  ext n
  cases n with
  | zero =>
    simp only [map_add, map_neg, map_smul, map_zero, PowerSeries.coeff_zero_X_mul,
      PowerSeries.coeff_rescale, pow_zero, one_mul, smul_eq_mul, mul_zero, add_zero,
      neg_add_cancel]
  | succ m =>
    simp only [map_add, map_neg, map_smul, map_zero, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_rescale, coeff_qAiryPowerSeries, smul_eq_mul]
    have hpow : (q ^ 2) ^ (m + 1) = q ^ (2 * (m + 1)) := by rw [← pow_mul]
    have hrec := qAirySeriesCoeff_recurrence hq m
    rw [hpow]
    linear_combination hrec

private theorem norm_qPochhammer_eventually_ge_half {a q : ℂ} (hq : ‖q‖ < 1) (ha : ‖a‖ < 1) :
    0 < ‖TauCeti.qPochhammerInf a q‖ ∧
      ∀ᶠ n in Filter.atTop,
        ‖TauCeti.qPochhammerInf a q‖ / 2 ≤ ‖TauCeti.qPochhammer a q n‖ := by
  have hne : TauCeti.qPochhammerInf a q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq ha
  have hpos : 0 < ‖TauCeti.qPochhammerInf a q‖ := norm_pos_iff.mpr hne
  refine ⟨hpos, ?_⟩
  have htend :
      Filter.Tendsto (fun n ↦ ‖TauCeti.qPochhammer a q n‖) Filter.atTop
        (nhds ‖TauCeti.qPochhammerInf a q‖) :=
    (TauCeti.tendsto_qPochhammer hq a).norm
  have hhalf : ‖TauCeti.qPochhammerInf a q‖ / 2 < ‖TauCeti.qPochhammerInf a q‖ := by linarith
  exact (htend.eventually (Ioi_mem_nhds hhalf)).mono fun _ h ↦ le_of_lt h

private theorem exists_pow_mul_le_half {r c : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ M : ℕ, r ^ M * c ≤ 1 / 2 := by
  have htend : Filter.Tendsto (fun m : ℕ ↦ r ^ m * c) Filter.atTop (nhds (0 * c)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const c
  rw [zero_mul] at htend
  have hev : ∀ᶠ m in Filter.atTop, r ^ m * c < 1 / 2 :=
    htend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  rcases Filter.eventually_atTop.mp hev with ⟨M, hM⟩
  exact ⟨M, le_of_lt (hM M le_rfl)⟩

/-- For `‖q‖ < 1`, the $q$-Airy power series converges absolutely everywhere on `ℂ`. -/
theorem summable_qAirySeries {q : ℂ} (hq : ‖q‖ < 1) (x : ℂ) :
    Summable (fun n ↦ qAirySeriesCoeff q n * x ^ n) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    nlinarith [norm_nonneg q]
  obtain ⟨hLpos, hevL⟩ := norm_qPochhammer_eventually_ge_half hq2 hq2
  set L : ℝ := ‖TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)‖
  obtain ⟨M, hM⟩ := exists_pow_mul_le_half (norm_nonneg q) hq (c := 2 * ‖x‖)
  have hgeom : Summable (fun n : ℕ ↦ (2 / L) * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (2 / L)
  refine Summable.of_norm_bounded_eventually (g := fun n ↦ (2 / L) * (1 / 2 : ℝ) ^ n) hgeom ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hevL, Filter.eventually_ge_atTop (2 * M + 1)] with n hLn hnM
  rw [qAirySeriesCoeff_eq_div_sq, norm_mul, norm_div, norm_mul, norm_pow, norm_pow, norm_pow]
  have h2I : ‖(-2 * Complex.I : ℂ)‖ = 2 := by
    rw [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one]
  rw [h2I]
  have hdiv_le :
      (‖TauCeti.qPochhammer (q ^ 2) (q ^ 2) n‖)⁻¹ ≤ 2 / L := by
    have hL2 : 0 < L / 2 := half_pos hLpos
    have hinv : (‖TauCeti.qPochhammer (q ^ 2) (q ^ 2) n‖)⁻¹ ≤ (L / 2)⁻¹ :=
      inv_anti₀ hL2 hLn
    simpa [inv_div] using hinv
  have hexp_le : n * M ≤ n * (n - 1) / 2 := by
    have h1 : 2 * (n * M) ≤ n * (n - 1) := by
      have : 2 * M ≤ n - 1 := by omega
      calc
        2 * (n * M) = n * (2 * M) := by ring
        _ ≤ n * (n - 1) := Nat.mul_le_mul_left n this
    exact (Nat.le_div_iff_mul_le Nat.zero_lt_two).mpr (by linarith)
  have hqpow : ‖q‖ ^ (n * (n - 1) / 2) ≤ (‖q‖ ^ M) ^ n := by
    rw [← pow_mul, mul_comm M n]
    exact pow_le_pow_of_le_one (norm_nonneg q) (le_of_lt hq) hexp_le
  have hnum_le : ‖q‖ ^ (n * (n - 1) / 2) * 2 ^ n * ‖x‖ ^ n ≤ (1 / 2 : ℝ) ^ n := by
    calc
      ‖q‖ ^ (n * (n - 1) / 2) * 2 ^ n * ‖x‖ ^ n
        ≤ (‖q‖ ^ M) ^ n * 2 ^ n * ‖x‖ ^ n := by
            gcongr
      _ = (‖q‖ ^ M * (2 * ‖x‖)) ^ n := by
            rw [mul_pow, mul_pow, mul_assoc]
      _ ≤ (1 / 2 : ℝ) ^ n := by
            gcongr
  calc
    ‖q‖ ^ (n * (n - 1) / 2) * 2 ^ n / ‖TauCeti.qPochhammer (q ^ 2) (q ^ 2) n‖ * ‖x‖ ^ n
      = (‖TauCeti.qPochhammer (q ^ 2) (q ^ 2) n‖)⁻¹ *
          (‖q‖ ^ (n * (n - 1) / 2) * 2 ^ n * ‖x‖ ^ n) := by ring
    _ ≤ (2 / L) * (1 / 2 : ℝ) ^ n := by
          gcongr

private theorem pow_ne_one_of_norm_lt_one {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    q ^ k ≠ 1 := by
  intro h
  have hnorm : ‖q ^ k‖ = 1 := by rw [h, norm_one]
  rw [norm_pow] at hnorm
  have hlt : ‖q‖ ^ k < 1 := pow_lt_one₀ (norm_nonneg q) hq (by omega)
  linarith

/-- Analytic $q$-difference equation solved by the summed $q$-Airy series for `‖q‖ < 1`. -/
theorem qAirySeries_tsum_solves {q : ℂ} (hq : ‖q‖ < 1) (x : ℂ) :
    -(∑' n : ℕ, qAirySeriesCoeff q n * (q ^ 2 * x) ^ n) +
      2 * Complex.I * x * (∑' n : ℕ, qAirySeriesCoeff q n * (q * x) ^ n) +
      (∑' n : ℕ, qAirySeriesCoeff q n * x ^ n) = 0 := by
  have hs0 : Summable (fun n ↦ qAirySeriesCoeff q n * x ^ n) := summable_qAirySeries hq x
  have hs2 : Summable (fun n ↦ qAirySeriesCoeff q n * (q ^ 2 * x) ^ n) :=
    summable_qAirySeries hq (q ^ 2 * x)
  have hdiff :
      (∑' n : ℕ, qAirySeriesCoeff q n * x ^ n) -
        (∑' n : ℕ, qAirySeriesCoeff q n * (q ^ 2 * x) ^ n) =
      ∑' n : ℕ, (1 - q ^ (2 * n)) * qAirySeriesCoeff q n * x ^ n := by
    rw [← hs0.tsum_sub hs2]
    congr 1
    ext n
    rw [mul_pow, ← pow_mul]
    ring
  have hsub_summable :
      Summable (fun n : ℕ ↦ (1 - q ^ (2 * n)) * qAirySeriesCoeff q n * x ^ n) := by
    have heq :
        (fun n : ℕ ↦ (1 - q ^ (2 * n)) * qAirySeriesCoeff q n * x ^ n) =
        fun n ↦ qAirySeriesCoeff q n * x ^ n - qAirySeriesCoeff q n * (q ^ 2 * x) ^ n := by
      ext n
      rw [mul_pow, ← pow_mul]
      ring
    rw [heq]
    exact hs0.sub hs2
  have hshift := hsub_summable.tsum_eq_zero_add
  have hq_ne : ∀ n : ℕ, 1 ≤ n → q ^ (2 * n) ≠ 1 := fun n hn ↦
    pow_ne_one_of_norm_lt_one hq (by omega)
  have htail :
      (∑' n : ℕ, (1 - q ^ (2 * (n + 1))) * qAirySeriesCoeff q (n + 1) * x ^ (n + 1)) =
      -(2 * Complex.I * x) * (∑' n : ℕ, qAirySeriesCoeff q n * (q * x) ^ n) := by
    rw [← tsum_mul_left]
    congr 1
    ext n
    have hrec := qAirySeriesCoeff_recurrence hq_ne n
    have hcoeff :
        (1 - q ^ (2 * (n + 1))) * qAirySeriesCoeff q (n + 1) =
          -(2 * Complex.I * q ^ n * qAirySeriesCoeff q n) := by
      linear_combination hrec
    rw [hcoeff, pow_succ, mul_pow]
    ring
  have hzero : (1 - q ^ (2 * 0)) * qAirySeriesCoeff q 0 * x ^ 0 = 0 := by simp
  rw [hzero, zero_add, htail] at hshift
  linear_combination hdiff.trans hshift

/-- The analytic $q$-Airy solution on the logarithmic universal cover (`x = e^u`, `q = e^ħ`):
$\psi(u) = e^{-\frac{i\pi}{2\hbar} u} \sum_{n \ge 0} c_n(e^\hbar) e^{nu}$. -/
noncomputable def qAiryAnalyticSol (ħ u : ℂ) : ℂ :=
  Complex.exp (-(Complex.I * Real.pi / (2 * ħ)) * u) *
    ∑' n : ℕ, qAirySeriesCoeff (Complex.exp ħ) n * (Complex.exp u) ^ n

theorem qAiryAnalyticSol_def (ħ : ℂ) :
    qAiryAnalyticSol ħ = fun u ↦
      Complex.exp (-(Complex.I * Real.pi / (2 * ħ)) * u) *
        ∑' n : ℕ, qAirySeriesCoeff (Complex.exp ħ) n * (Complex.exp u) ^ n := by
  rfl

@[simp]
theorem qAiryAnalyticSol_apply (ħ u : ℂ) :
    qAiryAnalyticSol ħ u =
      Complex.exp (-(Complex.I * Real.pi / (2 * ħ)) * u) *
        ∑' n : ℕ, qAirySeriesCoeff (Complex.exp ħ) n * (Complex.exp u) ^ n := by
  rfl

/-- For `Re ħ < 0`, the analytic $q$-Airy function on the universal cover solves the lifted
$q$-Airy equation `ψ(u + 2ħ) - 2 e^u ψ(u + ħ) + ψ(u) = 0` for all `u : ℂ`. -/
theorem qAiryAnalyticSol_solves {ħ : ℂ} (hħ : ħ.re < 0) (u : ℂ) :
    qAiryAnalyticSol ħ (u + 2 * ħ) -
      2 * Complex.exp u * qAiryAnalyticSol ħ (u + ħ) +
      qAiryAnalyticSol ħ u = 0 := by
  have hħ0 : ħ ≠ 0 := by
    intro h
    rw [h] at hħ
    simp at hħ
  have hq : ‖Complex.exp ħ‖ < 1 := by
    rw [Complex.norm_exp, Real.exp_lt_one_iff]
    exact hħ
  have hphase1 :
      Complex.exp (-(Complex.I * Real.pi / (2 * ħ)) * (u + ħ)) =
        -Complex.I * Complex.exp (-(Complex.I * Real.pi / (2 * ħ)) * u) := by
    have harg :
        -(Complex.I * Real.pi / (2 * ħ)) * (u + ħ) =
          -(Complex.I * Real.pi / 2) + -(Complex.I * Real.pi / (2 * ħ)) * u := by
      field_simp [hħ0]
      ring
    rw [harg, Complex.exp_add]
    have hexp : Complex.exp (-(Complex.I * Real.pi / 2)) = -Complex.I := by
      rw [Complex.exp_neg, show Complex.I * Real.pi / 2 = (Real.pi / 2 : ℂ) * Complex.I by ring,
        Complex.exp_pi_div_two_mul_I, inv_I]
    rw [hexp]
  have hphase2 :
      Complex.exp (-(Complex.I * Real.pi / (2 * ħ)) * (u + 2 * ħ)) =
        -Complex.exp (-(Complex.I * Real.pi / (2 * ħ)) * u) := by
    have harg :
        -(Complex.I * Real.pi / (2 * ħ)) * (u + 2 * ħ) =
          -(Real.pi * Complex.I) + -(Complex.I * Real.pi / (2 * ħ)) * u := by
      field_simp [hħ0]
      ring
    rw [harg, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
    ring
  have hexp1 : Complex.exp (u + ħ) = Complex.exp ħ * Complex.exp u := by
    rw [Complex.exp_add, mul_comm]
  have hexp2 : Complex.exp (u + 2 * ħ) = Complex.exp ħ ^ 2 * Complex.exp u := by
    rw [show u + 2 * ħ = ħ + ħ + u by ring, Complex.exp_add, Complex.exp_add, sq]
  simp only [qAiryAnalyticSol_apply, hphase1, hphase2, hexp1, hexp2]
  have htsum := qAirySeries_tsum_solves hq (Complex.exp u)
  linear_combination Complex.exp (-(Complex.I * Real.pi / (2 * ħ)) * u) * htsum

/-! ### 2. $q$-Airy WKB Curve, Birkhoff Local Monodromy, and WKB Monodromy -/

/-- The square-root branch points of the $q$-Airy WKB spectral curve $y + y^{-1} = 2x$ are
precisely $x = \pm 1$. -/
theorem qAiry_wkbCurve_branchPoint_iff {x y : ℂ} (h : (x, y) ∈ wkbCurve (fun z ↦ z)) :
    y = y⁻¹ ↔ x = 1 ∨ x = -1 :=
  wkbCurve_branchPoint_iff h

/-- At $x = 0$, the algebraic curve equation $y^2 - 2xy + 1 = 0$ reduces to $y^2 + 1 = 0$, with
solutions $y = \pm i$. -/
theorem qAiry_wkbCurve_fiber_zero_iff (y : ℂ) :
    y ^ 2 + 1 = 0 ↔ y = Complex.I ∨ y = -Complex.I := by
  have hfac : y ^ 2 + 1 = (y - Complex.I) * (y + Complex.I) := by
    linear_combination Complex.I_sq
  rw [hfac, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

/-- Asymptotic fiber of $y + y^{-1} = 2x$ at $x = 0$: the nonzero roots are $y = \pm i$. -/
theorem qAiry_wkbCurve_asymptotic_zero_iff (y : ℂ) :
    (y ≠ 0 ∧ y + y⁻¹ = 0) ↔ y = Complex.I ∨ y = -Complex.I := by
  constructor
  · rintro ⟨hy, heq⟩
    have hsq : y ^ 2 + 1 = 0 := by
      have h1 := congrArg (fun z : ℂ ↦ y * z) heq
      rw [mul_add, mul_inv_cancel₀ hy, mul_zero] at h1
      linear_combination h1
    exact (qAiry_wkbCurve_fiber_zero_iff y).mp hsq
  · rintro (rfl | rfl)
    · exact ⟨Complex.I_ne_zero, by rw [inv_I, add_neg_cancel]⟩
    · exact ⟨neg_ne_zero.mpr Complex.I_ne_zero, by rw [inv_neg, inv_I, neg_neg, neg_add_cancel]⟩

/-- The constant-term companion matrix $A_0 = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$ of
the $q$-Airy linear system at $x = 0$. -/
def qAiryA0 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then 0 else if i = 0 then 1 else -1

theorem qAiryA0_def :
    qAiryA0 = Matrix.of fun i j ↦ if i = j then 0 else if i = 0 then 1 else -1 := by
  rfl

@[simp]
theorem qAiryA0_apply (i j : Fin 2) :
    qAiryA0 i j = if i = j then 0 else if i = 0 then 1 else -1 := by
  rfl

/-- `qAiryA0` is the value at `x = 0` of the involutive companion matrix for `T(x) = x`. -/
theorem qAiryA0_eq_involutiveCompanionMatrix (q : ℂ) :
    qAiryA0 = involutiveCompanionMatrix q (fun x ↦ x) 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem det_qAiryA0 : qAiryA0.det = 1 := by
  simp [Matrix.det_fin_two]

theorem trace_qAiryA0 : qAiryA0.trace = 0 := by
  simp [Matrix.trace_fin_two]

/-- The characteristic polynomial of `qAiryA0` is $X^2 + 1$. -/
theorem charpoly_qAiryA0 : qAiryA0.charpoly = Polynomial.X ^ 2 + 1 := by
  rw [Matrix.charpoly_fin_two, trace_qAiryA0, det_qAiryA0]
  simp

/-- The eigenvalues of `qAiryA0` are precisely $\pm i$. -/
theorem qAiryA0_isRoot_charpoly_iff (r : ℂ) :
    qAiryA0.charpoly.IsRoot r ↔ r = Complex.I ∨ r = -Complex.I := by
  rw [Polynomial.IsRoot, charpoly_qAiryA0]
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  exact qAiry_wkbCurve_fiber_zero_iff r

/-- Exponential representation $\pm i = e^{\pm i\pi/2}$ of the eigenvalues of `qAiryA0`. -/
theorem qAiryA0_eigenvalues_exp :
    Complex.exp (Complex.I * Real.pi / 2) = Complex.I ∧
      Complex.exp (-(Complex.I * Real.pi / 2)) = -Complex.I := by
  have hpos : Complex.exp (Complex.I * Real.pi / 2) = Complex.I := by
    rw [show Complex.I * Real.pi / 2 = (Real.pi / 2 : ℂ) * Complex.I by ring,
      Complex.exp_pi_div_two_mul_I]
  refine ⟨hpos, ?_⟩
  rw [Complex.exp_neg, hpos, inv_I]

/-- Explicit eigenvectors of `qAiryA0` for the eigenvalues `I` and `-I`. -/
theorem qAiryA0_mulVec_eigen :
    qAiryA0.mulVec ![1, Complex.I] = Complex.I • ![1, Complex.I] ∧
      qAiryA0.mulVec ![1, -Complex.I] = (-Complex.I) • ![1, -Complex.I] := by
  constructor <;>
  · ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Semiclassical WKB residue at $x = 0$ for the $q$-Airy curve:
$\frac{2\pi i}{\hbar}(s \cdot \frac{i\pi}{2} + 2\pi i n) = -s\frac{\pi^2}{\hbar} -
\frac{4\pi^2}{\hbar} n$. -/
theorem qAiry_residue_formula {ħ : ℂ} (hħ : ħ ≠ 0) (s : ℂ) (n : ℤ) :
    2 * Real.pi * Complex.I / ħ * (s * (Complex.I * Real.pi / 2) + 2 * Real.pi * Complex.I * n) =
      -s * Real.pi ^ 2 / ħ - 4 * Real.pi ^ 2 / ħ * n := by
  field_simp [hħ]
  ring_nf
  simp
  ring

/-- Diagonal exponential matrix $\exp(\alpha\sigma_3) = \mathrm{diag}(e^\alpha, e^{-\alpha})$
entering Birkhoff's local monodromy formula. -/
noncomputable def birkhoffDiag (α : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then (if i = 0 then Complex.exp α else Complex.exp (-α)) else 0

theorem birkhoffDiag_def (α : ℂ) :
    birkhoffDiag α = Matrix.of fun i j ↦
      if i = j then (if i = 0 then Complex.exp α else Complex.exp (-α)) else 0 := by
  rfl

@[simp]
theorem birkhoffDiag_apply (α : ℂ) (i j : Fin 2) :
    birkhoffDiag α i j =
      if i = j then (if i = 0 then Complex.exp α else Complex.exp (-α)) else 0 := by
  rfl

theorem det_birkhoffDiag (α : ℂ) : (birkhoffDiag α).det = 1 := by
  simp [Matrix.det_fin_two, ← Complex.exp_add]

theorem trace_birkhoffDiag (α : ℂ) :
    (birkhoffDiag α).trace = Complex.exp α + Complex.exp (-α) := by
  simp [Matrix.trace_fin_two]

/-- Birkhoff local monodromy matrix at $x = 0$ for the $q$-Airy equation:
$M_0(x) = C(x)^{-1} e^{-\frac{\pi^2}{\hbar}\sigma_3} C(e^{2\pi i} x)$. -/
noncomputable def birkhoffMonodromy (ħ : ℂ) (C C_mon : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  C⁻¹ * birkhoffDiag (-Real.pi ^ 2 / ħ) * C_mon

theorem birkhoffMonodromy_def (ħ : ℂ) (C C_mon : Matrix (Fin 2) (Fin 2) ℂ) :
    birkhoffMonodromy ħ C C_mon = C⁻¹ * birkhoffDiag (-Real.pi ^ 2 / ħ) * C_mon := by
  rfl

/-- When the connection matrix is single-valued around $x = 0$ (`C_mon = C` with `C.det ≠ 0`),
the Birkhoff local monodromy has unit determinant. -/
theorem det_birkhoffMonodromy_self {ħ : ℂ} {C : Matrix (Fin 2) (Fin 2) ℂ} (hC : C.det ≠ 0) :
    (birkhoffMonodromy ħ C C).det = 1 := by
  rw [birkhoffMonodromy_def, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv,
    det_birkhoffDiag, mul_one, Ring.inverse_eq_inv', inv_mul_cancel₀ hC]

/-- When `C_mon = C` with `C.det ≠ 0`, the trace of the Birkhoff local monodromy is
$e^{-\pi^2/\hbar} + e^{\pi^2/\hbar}$. -/
theorem trace_birkhoffMonodromy_self {ħ : ℂ} {C : Matrix (Fin 2) (Fin 2) ℂ} (hC : C.det ≠ 0) :
    (birkhoffMonodromy ħ C C).trace =
      Complex.exp (-Real.pi ^ 2 / ħ) + Complex.exp (Real.pi ^ 2 / ħ) := by
  have hunit : IsUnit C.det := isUnit_iff_ne_zero.mpr hC
  rw [birkhoffMonodromy_def, Matrix.trace_mul_cycle, Matrix.mul_nonsing_inv _ hunit,
    Matrix.one_mul, trace_birkhoffDiag, neg_div, neg_neg]

/-- Off-diagonal WKB transport matrix
$T(Y) = \begin{pmatrix} 0 & iY \\ iY^{-1} & 0 \end{pmatrix}$ between branch-point regions of
opposite signature. -/
noncomputable def qAiryTransport (Y : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then 0 else if i = 0 then Complex.I * Y else Complex.I * Y⁻¹

theorem qAiryTransport_def (Y : ℂ) :
    qAiryTransport Y = Matrix.of fun i j ↦
      if i = j then 0 else if i = 0 then Complex.I * Y else Complex.I * Y⁻¹ := by
  rfl

@[simp]
theorem qAiryTransport_apply (Y : ℂ) (i j : Fin 2) :
    qAiryTransport Y i j =
      if i = j then 0 else if i = 0 then Complex.I * Y else Complex.I * Y⁻¹ := by
  rfl

theorem det_qAiryTransport {Y : ℂ} (hY : Y ≠ 0) : (qAiryTransport Y).det = 1 := by
  simp only [Matrix.det_fin_two, qAiryTransport_apply, Fin.isValue, ↓reduceIte, zero_ne_one,
    one_ne_zero, mul_zero, zero_sub]
  calc
    -(Complex.I * Y * (Complex.I * Y⁻¹)) = -(Complex.I ^ 2) * (Y * Y⁻¹) := by ring
    _ = 1 := by rw [Complex.I_sq, neg_neg, mul_inv_cancel₀ hY, one_mul]

/-- Laurent-polynomial version of the off-diagonal WKB transport matrix `qAiryTransport Y`. -/
noncomputable def qAiryTransportLaurent (Y : ℂ) :
    Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℂ) :=
  Matrix.of fun i j ↦
    if i = j then 0
    else if i = 0 then LaurentPolynomial.C (Complex.I * Y)
    else LaurentPolynomial.C (Complex.I * Y⁻¹)

theorem qAiryTransportLaurent_def (Y : ℂ) :
    qAiryTransportLaurent Y = Matrix.of fun i j ↦
      if i = j then 0
      else if i = 0 then LaurentPolynomial.C (Complex.I * Y)
      else LaurentPolynomial.C (Complex.I * Y⁻¹) := by
  rfl

@[simp]
theorem qAiryTransportLaurent_apply (Y : ℂ) (i j : Fin 2) :
    qAiryTransportLaurent Y i j =
      if i = j then 0
      else if i = 0 then LaurentPolynomial.C (Complex.I * Y)
      else LaurentPolynomial.C (Complex.I * Y⁻¹) := by
  rfl

theorem det_qAiryTransportLaurent {Y : ℂ} (hY : Y ≠ 0) :
    (qAiryTransportLaurent Y).det = 1 := by
  simp only [Matrix.det_fin_two, qAiryTransportLaurent_apply, Fin.isValue, ↓reduceIte,
    zero_ne_one, one_ne_zero, mul_zero, zero_sub, ← map_mul, ← map_neg]
  have h1 : -(Complex.I * Y * (Complex.I * Y⁻¹)) = 1 := by
    calc
      -(Complex.I * Y * (Complex.I * Y⁻¹)) = -(Complex.I ^ 2) * (Y * Y⁻¹) := by ring
      _ = 1 := by rw [Complex.I_sq, neg_neg, mul_inv_cancel₀ hY, one_mul]
  rw [h1, map_one]

/-- The WKB monodromy matrix around $x = 0$ for the $q$-Airy equation:
$M_{\mathcal{P}}(\xi, Y) = (S^{(-1)}(\xi))^{-1} T(Y) (S^{(0)})^{-1} T(Y)$. -/
noncomputable def qAiryMonodromy (ξ Y : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  stokesMatrixInv ξ (-1) * qAiryTransport Y * stokesMatrixInv 1 0 * qAiryTransport Y

theorem qAiryMonodromy_def (ξ Y : ℂ) :
    qAiryMonodromy ξ Y =
      stokesMatrixInv ξ (-1) * qAiryTransport Y * stokesMatrixInv 1 0 * qAiryTransport Y := by
  rfl

/-- Exact entry-by-entry evaluation of `qAiryMonodromy ξ Y` for `Y ≠ 0`:
$\begin{pmatrix} Y^{-2} & 0 \\ -i(\xi^{-1} Y^{-2} + 1) & Y^2 \end{pmatrix}$. -/
theorem qAiryMonodromy_eq (ξ : ℂ) {Y : ℂ} (hY : Y ≠ 0) :
    qAiryMonodromy ξ Y =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => Y⁻¹ ^ 2
        | 0, 1 => 0
        | 1, 0 => -Complex.I * (ξ⁻¹ * Y⁻¹ ^ 2 + 1)
        | 1, 1 => Y ^ 2 := by
  rw [qAiryMonodromy_def]
  refine Matrix.ext fun i j ↦ ?_
  match i, j with
  | 0, 0 =>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring_nf
    simp
  | 0, 1 =>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  | 1, 0 =>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, stokesMatrixInv_apply, qAiryTransport_apply,
      Matrix.of_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero,
      add_zero, zero_add, _root_.zpow_neg_one, zpow_zero]
    have hYY : Y * Y⁻¹ = 1 := mul_inv_cancel₀ hY
    linear_combination (Complex.I * (ξ⁻¹ * Y⁻¹ ^ 2 + Y * Y⁻¹)) * Complex.I_sq -
      Complex.I * hYY
  | 1, 1 =>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring_nf
    simp

theorem det_qAiryMonodromy (ξ : ℂ) {Y : ℂ} (hY : Y ≠ 0) :
    (qAiryMonodromy ξ Y).det = 1 := by
  rw [qAiryMonodromy_def, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, det_stokesMatrixInv,
    det_stokesMatrixInv, det_qAiryTransport hY]
  ring

/-- The trace of the $q$-Airy WKB monodromy matrix is `Y⁻¹ ^ 2 + Y ^ 2`, independent of `ξ`. -/
theorem trace_qAiryMonodromy (ξ Y : ℂ) :
    (qAiryMonodromy ξ Y).trace = Y⁻¹ ^ 2 + Y ^ 2 := by
  rw [qAiryMonodromy_def, Matrix.trace_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, stokesMatrixInv_apply, qAiryTransport_apply,
    Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero, zero_mul, add_zero, zero_add]
  linear_combination (Y⁻¹ ^ 2 * Complex.I ^ 2 + Y ^ 2 * Complex.I ^ 2) * Complex.I_sq -
    (Y⁻¹ ^ 2 + Y ^ 2) * Complex.I_sq

/-- Laurent-polynomial version of the $q$-Airy WKB monodromy matrix over `LaurentPolynomial ℂ`,
exhibiting exact independence of the trace from the formal shift variable `T`. -/
noncomputable def qAiryMonodromyLaurent (c Y : ℂ) :
    Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℂ) :=
  stokesMatrixLaurentInv c (-1) * qAiryTransportLaurent Y *
    stokesMatrixLaurentInv 1 0 * qAiryTransportLaurent Y

theorem qAiryMonodromyLaurent_def (c Y : ℂ) :
    qAiryMonodromyLaurent c Y =
      stokesMatrixLaurentInv c (-1) * qAiryTransportLaurent Y *
        stokesMatrixLaurentInv 1 0 * qAiryTransportLaurent Y := by
  rfl

theorem det_qAiryMonodromyLaurent (c : ℂ) {Y : ℂ} (hY : Y ≠ 0) :
    (qAiryMonodromyLaurent c Y).det = 1 := by
  rw [qAiryMonodromyLaurent_def, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul,
    det_stokesMatrixLaurentInv, det_stokesMatrixLaurentInv, det_qAiryTransportLaurent hY]
  ring

/-- The trace of `qAiryMonodromyLaurent c Y` is the constant Laurent polynomial
`C (Y⁻¹ ^ 2 + Y ^ 2)`, confirming complete $x$-independence. -/
theorem trace_qAiryMonodromyLaurent (c Y : ℂ) :
    (qAiryMonodromyLaurent c Y).trace = LaurentPolynomial.C (Y⁻¹ ^ 2 + Y ^ 2) := by
  rw [qAiryMonodromyLaurent_def, Matrix.trace_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, stokesMatrixLaurentInv_apply,
    qAiryTransportLaurent_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero,
    zero_mul, add_zero, zero_add, ← map_mul, ← map_add]
  congr 1
  linear_combination (Y⁻¹ ^ 2 * Complex.I ^ 2 + Y ^ 2 * Complex.I ^ 2) * Complex.I_sq -
    (Y⁻¹ ^ 2 + Y ^ 2) * Complex.I_sq

/-- D0-brane identification for the $q$-Airy Voros symbol: setting $Y^2 = e^{-\pi^2/\hbar}$
yields $(Y^2)^4 = e^{-4\pi^2/\hbar} = X_{D0}$ and matches the Birkhoff monodromy trace
$e^{\pi^2/\hbar} + e^{-\pi^2/\hbar}$. -/
theorem qAiry_d0_identification {ħ Y : ℂ} (hY : Y ^ 2 = Complex.exp (-Real.pi ^ 2 / ħ)) :
    (Y ^ 2) ^ 4 = Complex.exp (-4 * Real.pi ^ 2 / ħ) ∧
      Y⁻¹ ^ 2 + Y ^ 2 = Complex.exp (Real.pi ^ 2 / ħ) + Complex.exp (-Real.pi ^ 2 / ħ) := by
  constructor
  · rw [hY, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  · rw [inv_pow, hY, ← Complex.exp_neg, neg_div, neg_neg]

/-! ### 3. The Ramanujan Function and Quantum Mirror Curve of $\mathbb{C}^3$ -/

/-- Coefficient `q ^ (n ^ 2) * (-1) ^ n / (q; q)_n` of the Ramanujan $q$-Airy function
$\mathrm{A}_q(x)$. -/
noncomputable def ramanujanCoeff (q : ℂ) (n : ℕ) : ℂ :=
  q ^ (n ^ 2) * (-1 : ℂ) ^ n / TauCeti.qPochhammer q q n

theorem ramanujanCoeff_def (q : ℂ) :
    ramanujanCoeff q = fun n ↦ q ^ (n ^ 2) * (-1 : ℂ) ^ n / TauCeti.qPochhammer q q n := by
  rfl

@[simp]
theorem ramanujanCoeff_apply (q : ℂ) (n : ℕ) :
    ramanujanCoeff q n = q ^ (n ^ 2) * (-1 : ℂ) ^ n / TauCeti.qPochhammer q q n := by
  rfl

/-- Constant term of the Ramanujan power series is `1`. -/
theorem ramanujanCoeff_zero (q : ℂ) : ramanujanCoeff q 0 = 1 := by
  simp [TauCeti.qPochhammer_zero]

/-- Two-term recurrence satisfied by the Ramanujan series coefficients whenever `q^n ≠ 1` for
all `n ≥ 1`. -/
theorem ramanujanCoeff_recurrence {q : ℂ} (hq : ∀ n : ℕ, 1 ≤ n → q ^ n ≠ 1) (n : ℕ) :
    q ^ (2 * n + 1) * ramanujanCoeff q n + (1 - q ^ (n + 1)) * ramanujanCoeff q (n + 1) = 0 := by
  simp only [ramanujanCoeff_apply]
  have h1ne : 1 - q ^ (n + 1) ≠ 0 :=
    sub_ne_zero.mpr (hq (n + 1) (Nat.succ_le_succ (Nat.zero_le n))).symm
  have hpoch :
      TauCeti.qPochhammer q q (n + 1) = TauCeti.qPochhammer q q n * (1 - q ^ (n + 1)) := by
    rw [TauCeti.qPochhammer_succ, ← pow_succ']
  have hsq : (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) := by ring
  have hcancel :
      (1 - q ^ (n + 1)) *
          (q ^ ((n + 1) ^ 2) * (-1 : ℂ) ^ (n + 1) / TauCeti.qPochhammer q q (n + 1)) =
        -(q ^ (2 * n + 1) * (q ^ (n ^ 2) * (-1 : ℂ) ^ n / TauCeti.qPochhammer q q n)) := by
    rw [hpoch, mul_comm (1 - q ^ (n + 1)), div_mul_eq_mul_div, mul_div_mul_right _ _ h1ne, hsq,
      pow_add, pow_succ]
    ring
  rw [hcancel, add_neg_cancel]

/-- Formal power series $\mathrm{A}_q(x) = \sum_{n \ge 0} \frac{q^{n^2}}{(q;q)_n}(-x)^n$. -/
noncomputable def ramanujanPowerSeries (q : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (ramanujanCoeff q)

theorem ramanujanPowerSeries_def (q : ℂ) :
    ramanujanPowerSeries q = PowerSeries.mk (ramanujanCoeff q) := by
  rfl

@[simp]
theorem coeff_ramanujanPowerSeries (q : ℂ) (n : ℕ) :
    PowerSeries.coeff n (ramanujanPowerSeries q) = ramanujanCoeff q n := by
  rw [ramanujanPowerSeries_def, PowerSeries.coeff_mk]

/-- The formal Ramanujan power series is nonzero (its constant term is `1`). -/
theorem ramanujanPowerSeries_ne_zero (q : ℂ) : ramanujanPowerSeries q ≠ 0 := by
  intro h
  have hc := congrArg (PowerSeries.coeff (R := ℂ) 0) h
  rw [coeff_ramanujanPowerSeries, ramanujanCoeff_zero, map_zero] at hc
  exact one_ne_zero hc

/-- Exact formal $q$-difference equation solved by `ramanujanPowerSeries q`:
$q x \mathrm{A}_q(q^2 x) - \mathrm{A}_q(q x) + \mathrm{A}_q(x) = 0$. -/
theorem ramanujanPowerSeries_solves {q : ℂ} (hq : ∀ n : ℕ, 1 ≤ n → q ^ n ≠ 1) :
    q • (PowerSeries.X * PowerSeries.rescale (q ^ 2) (ramanujanPowerSeries q)) -
      PowerSeries.rescale q (ramanujanPowerSeries q) +
      ramanujanPowerSeries q = 0 := by
  ext n
  cases n with
  | zero =>
    simp only [map_add, map_sub, map_smul, map_zero, PowerSeries.coeff_zero_X_mul,
      PowerSeries.coeff_rescale, pow_zero, one_mul, mul_zero, smul_eq_mul, zero_sub,
      neg_add_cancel]
  | succ m =>
    simp only [map_add, map_sub, map_smul, map_zero, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_rescale, coeff_ramanujanPowerSeries, smul_eq_mul]
    have hpow : q * (q ^ 2) ^ m = q ^ (2 * m + 1) := by
      rw [← pow_mul, ← pow_succ']
    have hrec := ramanujanCoeff_recurrence hq m
    linear_combination hrec + ramanujanCoeff q m * hpow

/-- For `‖q‖ < 1`, the Ramanujan power series converges absolutely everywhere on `ℂ`. -/
theorem summable_ramanujanSeries {q : ℂ} (hq : ‖q‖ < 1) (x : ℂ) :
    Summable (fun n ↦ ramanujanCoeff q n * x ^ n) := by
  obtain ⟨hLpos, hevL⟩ := norm_qPochhammer_eventually_ge_half hq hq
  set L : ℝ := ‖TauCeti.qPochhammerInf q q‖
  obtain ⟨M, hM⟩ := exists_pow_mul_le_half (norm_nonneg q) hq (c := ‖x‖)
  have hgeom : Summable (fun n : ℕ ↦ (2 / L) * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (2 / L)
  refine Summable.of_norm_bounded_eventually (g := fun n ↦ (2 / L) * (1 / 2 : ℝ) ^ n) hgeom ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hevL, Filter.eventually_ge_atTop M] with n hLn hnM
  rw [ramanujanCoeff_apply, norm_mul, norm_div, norm_mul, norm_pow, norm_pow, norm_pow,
    norm_neg, norm_one, one_pow, mul_one]
  have hdiv_le : (‖TauCeti.qPochhammer q q n‖)⁻¹ ≤ 2 / L := by
    have hinv : (‖TauCeti.qPochhammer q q n‖)⁻¹ ≤ (L / 2)⁻¹ := inv_anti₀ (half_pos hLpos) hLn
    simpa [inv_div] using hinv
  have hexp_le : n * M ≤ n ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_left n hnM
  have hqpow : ‖q‖ ^ (n ^ 2) ≤ (‖q‖ ^ M) ^ n := by
    rw [← pow_mul, mul_comm M n]
    exact pow_le_pow_of_le_one (norm_nonneg q) (le_of_lt hq) hexp_le
  have hnum_le : ‖q‖ ^ (n ^ 2) * ‖x‖ ^ n ≤ (1 / 2 : ℝ) ^ n := by
    calc
      ‖q‖ ^ (n ^ 2) * ‖x‖ ^ n ≤ (‖q‖ ^ M) ^ n * ‖x‖ ^ n := by gcongr
      _ = (‖q‖ ^ M * ‖x‖) ^ n := by rw [mul_pow]
      _ ≤ (1 / 2 : ℝ) ^ n := by gcongr
  calc
    ‖q‖ ^ (n ^ 2) / ‖TauCeti.qPochhammer q q n‖ * ‖x‖ ^ n
      = (‖TauCeti.qPochhammer q q n‖)⁻¹ * (‖q‖ ^ (n ^ 2) * ‖x‖ ^ n) := by ring
    _ ≤ (2 / L) * (1 / 2 : ℝ) ^ n := by gcongr

/-- The analytic Ramanujan function
$\mathrm{A}_q(x) = \sum_{n \ge 0} \frac{q^{n^2}}{(q;q)_n}(-x)^n$. -/
noncomputable def ramanujanFunc (q x : ℂ) : ℂ :=
  ∑' n : ℕ, ramanujanCoeff q n * x ^ n

theorem ramanujanFunc_def (q : ℂ) :
    ramanujanFunc q = fun x ↦ ∑' n : ℕ, ramanujanCoeff q n * x ^ n := by
  rfl

@[simp]
theorem ramanujanFunc_apply (q x : ℂ) :
    ramanujanFunc q x = ∑' n : ℕ, ramanujanCoeff q n * x ^ n := by
  rfl

/-- At `x = 0`, the analytic Ramanujan function evaluates to `1` (so it is nontrivial). -/
theorem ramanujanFunc_zero (q : ℂ) : ramanujanFunc q 0 = 1 := by
  rw [ramanujanFunc_apply, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

/-- For `‖q‖ < 1`, the analytic Ramanujan function solves
$q x \mathrm{A}_q(q^2 x) - \mathrm{A}_q(q x) + \mathrm{A}_q(x) = 0$ for all `x : ℂ`. -/
theorem ramanujanFunc_solves {q : ℂ} (hq : ‖q‖ < 1) (x : ℂ) :
    q * x * ramanujanFunc q (q ^ 2 * x) - ramanujanFunc q (q * x) + ramanujanFunc q x = 0 := by
  simp only [ramanujanFunc_apply]
  have hs0 : Summable (fun n ↦ ramanujanCoeff q n * x ^ n) := summable_ramanujanSeries hq x
  have hs1 : Summable (fun n ↦ ramanujanCoeff q n * (q * x) ^ n) :=
    summable_ramanujanSeries hq (q * x)
  have hdiff :
      (∑' n : ℕ, ramanujanCoeff q n * x ^ n) - (∑' n : ℕ, ramanujanCoeff q n * (q * x) ^ n) =
      ∑' n : ℕ, (1 - q ^ n) * ramanujanCoeff q n * x ^ n := by
    rw [← hs0.tsum_sub hs1]
    congr 1
    ext n
    rw [mul_pow]
    ring
  have hsub_summable : Summable (fun n : ℕ ↦ (1 - q ^ n) * ramanujanCoeff q n * x ^ n) := by
    have heq :
        (fun n : ℕ ↦ (1 - q ^ n) * ramanujanCoeff q n * x ^ n) =
        fun n ↦ ramanujanCoeff q n * x ^ n - ramanujanCoeff q n * (q * x) ^ n := by
      ext n
      rw [mul_pow]
      ring
    rw [heq]
    exact hs0.sub hs1
  have hshift := hsub_summable.tsum_eq_zero_add
  have hq_ne : ∀ n : ℕ, 1 ≤ n → q ^ n ≠ 1 := fun n hn ↦ pow_ne_one_of_norm_lt_one hq hn
  have htail :
      (∑' n : ℕ, (1 - q ^ (n + 1)) * ramanujanCoeff q (n + 1) * x ^ (n + 1)) =
      -(q * x) * (∑' n : ℕ, ramanujanCoeff q n * (q ^ 2 * x) ^ n) := by
    rw [← tsum_mul_left]
    congr 1
    ext n
    have hrec := ramanujanCoeff_recurrence hq_ne n
    have hcoeff :
        (1 - q ^ (n + 1)) * ramanujanCoeff q (n + 1) =
          -(q ^ (2 * n + 1) * ramanujanCoeff q n) := by
      linear_combination hrec
    rw [hcoeff, pow_succ, mul_pow, ← pow_mul, pow_succ]
    ring
  have hzero : (1 - q ^ 0) * ramanujanCoeff q 0 * x ^ 0 = 0 := by simp
  rw [hzero, zero_add, htail] at hshift
  linear_combination hdiff.trans hshift

/-- Exact Gaussian gauge factor $F(u) = e^{-u^2 / (4\hbar)}$ on the universal cover reducing the
Ramanujan $q$-difference equation to involutive form. -/
noncomputable def ramanujanGaugeFactor (ħ u : ℂ) : ℂ :=
  Complex.exp (-u ^ 2 / (4 * ħ))

theorem ramanujanGaugeFactor_def (ħ : ℂ) :
    ramanujanGaugeFactor ħ = fun u ↦ Complex.exp (-u ^ 2 / (4 * ħ)) := by
  rfl

@[simp]
theorem ramanujanGaugeFactor_apply (ħ u : ℂ) :
    ramanujanGaugeFactor ħ u = Complex.exp (-u ^ 2 / (4 * ħ)) := by
  rfl

theorem ramanujanGaugeFactor_ne_zero (ħ u : ℂ) : ramanujanGaugeFactor ħ u ≠ 0 := by
  rw [ramanujanGaugeFactor_apply]
  exact Complex.exp_ne_zero _

/-- `ramanujanGaugeFactor` is the reciprocal of `zeroRootGaugeFactor` from `Basic.lean`. -/
theorem ramanujanGaugeFactor_eq_inv_zeroRootGaugeFactor (ħ u : ℂ) :
    ramanujanGaugeFactor ħ u = (zeroRootGaugeFactor ħ u)⁻¹ := by
  simp only [ramanujanGaugeFactor_apply, zeroRootGaugeFactor_apply, ← Complex.exp_neg, neg_div]

/-- Double-step shift identity $F(u + 2\hbar) = e^{-(u + \hbar)} F(u)$ for
`ramanujanGaugeFactor`. -/
theorem ramanujanGaugeFactor_shift {ħ : ℂ} (hħ : ħ ≠ 0) (u : ℂ) :
    ramanujanGaugeFactor ħ (u + 2 * ħ) = Complex.exp (-(u + ħ)) * ramanujanGaugeFactor ħ u := by
  simp only [ramanujanGaugeFactor_apply]
  have harg : -(u + 2 * ħ) ^ 2 / (4 * ħ) = -(u + ħ) + -u ^ 2 / (4 * ħ) := by
    field_simp [hħ]
    ring
  rw [harg, Complex.exp_add]

/-- Single-step shift identity $F(u + \hbar) = e^{-u/2 - \hbar/4} F(u)$ for
`ramanujanGaugeFactor`. -/
theorem ramanujanGaugeFactor_single_shift {ħ : ℂ} (hħ : ħ ≠ 0) (u : ℂ) :
    ramanujanGaugeFactor ħ (u + ħ) =
      Complex.exp (-(u / 2) - ħ / 4) * ramanujanGaugeFactor ħ u := by
  simp only [ramanujanGaugeFactor_apply]
  have harg : -(u + ħ) ^ 2 / (4 * ħ) = -(u / 2) - ħ / 4 + -u ^ 2 / (4 * ħ) := by
    field_simp [hħ]
    ring
  rw [harg, Complex.exp_add]

/-- Exact involutive reduction of the Ramanujan $q$-difference equation on the universal cover:
for `φ v = ramanujanGaugeFactor ħ v * ψ v`, the lifted Ramanujan equation is equivalent to
$\psi(u + \hbar) + \psi(u - \hbar) = e^{\hbar/4} e^{-u/2} \psi(u)$. -/
theorem ramanujan_involutive_reduction {ħ : ℂ} (hħ : ħ ≠ 0) {φ ψ : ℂ → ℂ}
    (hφ : ∀ v, φ v = ramanujanGaugeFactor ħ v * ψ v) :
    (∀ u : ℂ, Complex.exp (ħ + u) * φ (u + 2 * ħ) - φ (u + ħ) + φ u = 0) ↔
      (∀ u : ℂ, ψ (u + ħ) + ψ (u - ħ) = Complex.exp (ħ / 4) * Complex.exp (-u / 2) * ψ u) := by
  have hpt :
      ∀ u : ℂ,
        Complex.exp (ħ + u) * φ (u + 2 * ħ) - φ (u + ħ) + φ u = 0 ↔
          ψ (u + 2 * ħ) + ψ u = Complex.exp (-(u / 2) - ħ / 4) * ψ (u + ħ) := by
    intro u
    rw [hφ (u + 2 * ħ), hφ (u + ħ), hφ u, ramanujanGaugeFactor_shift hħ u,
      ramanujanGaugeFactor_single_shift hħ u]
    have hcancel : Complex.exp (ħ + u) * Complex.exp (-(u + ħ)) = 1 := by
      rw [← Complex.exp_add, show ħ + u + -(u + ħ) = 0 by ring, Complex.exp_zero]
    have hfac :
        Complex.exp (ħ + u) *
            (Complex.exp (-(u + ħ)) * ramanujanGaugeFactor ħ u * ψ (u + 2 * ħ)) -
          Complex.exp (-(u / 2) - ħ / 4) * ramanujanGaugeFactor ħ u * ψ (u + ħ) +
          ramanujanGaugeFactor ħ u * ψ u =
        ramanujanGaugeFactor ħ u *
          (ψ (u + 2 * ħ) + ψ u - Complex.exp (-(u / 2) - ħ / 4) * ψ (u + ħ)) := by
      linear_combination ramanujanGaugeFactor ħ u * ψ (u + 2 * ħ) * hcancel
    rw [hfac, mul_eq_zero, or_iff_right (ramanujanGaugeFactor_ne_zero ħ u), sub_eq_zero]
  constructor
  · intro h u
    have hu := (hpt (u - ħ)).mp (h (u - ħ))
    have h1 : u - ħ + 2 * ħ = u + ħ := by ring
    have h2 : u - ħ + ħ = u := sub_add_cancel u ħ
    have h3 : -((u - ħ) / 2) - ħ / 4 = ħ / 4 + -u / 2 := by ring
    rw [h1, h2, h3, Complex.exp_add] at hu
    exact hu
  · intro h u
    refine (hpt u).mpr ?_
    have hu := h (u + ħ)
    have h1 : u + ħ + ħ = u + 2 * ħ := by ring
    have h2 : u + ħ - ħ = u := add_sub_cancel_right u ħ
    have h3 : ħ / 4 + -(u + ħ) / 2 = -(u / 2) - ħ / 4 := by ring
    rw [h1, h2, ← Complex.exp_add, h3] at hu
    exact hu

/-- Concrete application of `ramanujan_involutive_reduction` to the analytic Ramanujan function:
for `Re ħ < 0`, `ψ u = (ramanujanGaugeFactor ħ u)⁻¹ * ramanujanFunc (exp ħ) (exp u)` solves
$\psi(u + \hbar) + \psi(u - \hbar) = e^{\hbar/4} e^{-u/2} \psi(u)$ for all `u : ℂ`. -/
theorem ramanujanFunc_involutive_solves {ħ : ℂ} (hħ : ħ.re < 0) (u : ℂ) :
    let ψ : ℂ → ℂ := fun v ↦
      (ramanujanGaugeFactor ħ v)⁻¹ * ramanujanFunc (Complex.exp ħ) (Complex.exp v)
    ψ (u + ħ) + ψ (u - ħ) = Complex.exp (ħ / 4) * Complex.exp (-u / 2) * ψ u := by
  intro ψ
  have hħ0 : ħ ≠ 0 := by
    intro h
    rw [h] at hħ
    simp at hħ
  have hq : ‖Complex.exp ħ‖ < 1 := by
    rw [Complex.norm_exp, Real.exp_lt_one_iff]
    exact hħ
  have hrel : ∀ v, ramanujanFunc (Complex.exp ħ) (Complex.exp v) =
      ramanujanGaugeFactor ħ v * ψ v := fun v ↦ by
    dsimp [ψ]
    rw [← mul_assoc, mul_inv_cancel₀ (ramanujanGaugeFactor_ne_zero ħ v), one_mul]
  refine (ramanujan_involutive_reduction hħ0 hrel).mp (fun v ↦ ?_) u
  have h1 : Complex.exp (v + ħ) = Complex.exp ħ * Complex.exp v := by
    rw [Complex.exp_add, mul_comm]
  have h2 : Complex.exp (v + 2 * ħ) = Complex.exp ħ ^ 2 * Complex.exp v := by
    rw [show v + 2 * ħ = ħ + ħ + v by ring, Complex.exp_add, Complex.exp_add, sq]
  rw [Complex.exp_add, h1, h2]
  exact ramanujanFunc_solves hq (Complex.exp v)

/-- Semiclassical ($\hbar = 0$) identification of the involutive curve $y + y^{-1} = s^{-1}$
(with $s = x^{1/2}$) with the quantum mirror curve $1 - Y + x Y^2 = 0$ of $\mathbb{C}^3$ under
$Y = s^{-1} y$. -/
theorem ramanujan_mirrorCurve_iff {s y : ℂ} (hs : s ≠ 0) (hy : y ≠ 0) :
    y + y⁻¹ = s⁻¹ ↔ 1 - s⁻¹ * y + s ^ 2 * (s⁻¹ * y) ^ 2 = 0 := by
  have hsq : s ^ 2 * (s⁻¹ * y) ^ 2 = y ^ 2 := by
    calc
      s ^ 2 * (s⁻¹ * y) ^ 2 = (s * s⁻¹) ^ 2 * y ^ 2 := by ring
      _ = y ^ 2 := by rw [mul_inv_cancel₀ hs, one_pow, one_mul]
  rw [hsq]
  constructor
  · intro h
    have h1 := congrArg (fun z : ℂ ↦ y * z) h
    rw [mul_add, mul_inv_cancel₀ hy] at h1
    linear_combination h1
  · intro h
    have h1 : y * (y + y⁻¹ - s⁻¹) = 0 := by
      rw [mul_sub, mul_add, mul_inv_cancel₀ hy]
      linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hy)

/-- Covering-map reduction: under $s = (2z)^{-1}$ ($x = (2z)^{-2}$) and $Y = 2zy$, the
$\mathbb{C}^3$ mirror curve $1 - Y + x Y^2 = 0$ maps directly onto the $q$-Airy WKB curve
`wkbCurve (fun w ↦ w)`. -/
theorem ramanujan_mirrorCurve_covering_qAiry {z y : ℂ} (hz : z ≠ 0) (hy : y ≠ 0) :
    (z, y) ∈ wkbCurve (fun w ↦ w) ↔ 1 - 2 * z * y + (2 * z)⁻¹ ^ 2 * (2 * z * y) ^ 2 = 0 := by
  have h2z : 2 * z ≠ 0 := mul_ne_zero two_ne_zero hz
  have hs : (2 * z)⁻¹ ≠ 0 := inv_ne_zero h2z
  rw [mem_wkbCurve]
  have hmir := ramanujan_mirrorCurve_iff (s := (2 * z)⁻¹) hs hy
  rw [inv_inv] at hmir
  simpa [hz, hy, mul_assoc] using hmir

/-! ### 4. The $q$-Airy$_\kappa$ Deformation -/

/-- Constant-term companion matrix
$A_0(\kappa) = \begin{pmatrix} 0 & 1 \\ -1 & 2\kappa \end{pmatrix}$ of the $q$-Airy$_\kappa$
linear system at $x = 0$. -/
def qAiryKappaA0 (κ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then -1 else 2 * κ)

theorem qAiryKappaA0_def (κ : ℂ) :
    qAiryKappaA0 κ = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then -1 else 2 * κ) := by
  rfl

@[simp]
theorem qAiryKappaA0_apply (κ : ℂ) (i j : Fin 2) :
    qAiryKappaA0 κ i j =
      if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then -1 else 2 * κ) := by
  rfl

/-- `qAiryKappaA0 κ` is the value at `x = 0` of the involutive companion matrix for
`T(x) = κ + x`. -/
theorem qAiryKappaA0_eq_involutiveCompanionMatrix (q κ : ℂ) :
    qAiryKappaA0 κ = involutiveCompanionMatrix q (fun x ↦ κ + x) 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem qAiryKappaA0_zero : qAiryKappaA0 0 = qAiryA0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem det_qAiryKappaA0 (κ : ℂ) : (qAiryKappaA0 κ).det = 1 := by
  simp [Matrix.det_fin_two]

theorem trace_qAiryKappaA0 (κ : ℂ) : (qAiryKappaA0 κ).trace = 2 * κ := by
  simp [Matrix.trace_fin_two]

/-- The characteristic polynomial of `qAiryKappaA0 κ` is $X^2 - 2\kappa X + 1$. -/
theorem charpoly_qAiryKappaA0 (κ : ℂ) :
    (qAiryKappaA0 κ).charpoly = Polynomial.X ^ 2 - Polynomial.C (2 * κ) * Polynomial.X + 1 := by
  rw [Matrix.charpoly_fin_two, trace_qAiryKappaA0, det_qAiryKappaA0, map_one]

/-- Roots of the characteristic polynomial of `qAiryKappaA0 κ` are $\kappa \pm \Delta$ whenever
$\Delta^2 = \kappa^2 - 1$. -/
theorem qAiryKappaA0_isRoot_of_sq {κ Δ r : ℂ} (hΔ : Δ ^ 2 = κ ^ 2 - 1) :
    (qAiryKappaA0 κ).charpoly.IsRoot r ↔ r = κ + Δ ∨ r = κ - Δ := by
  rw [Polynomial.IsRoot, charpoly_qAiryKappaA0]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
  have hfac : r ^ 2 - 2 * κ * r + 1 = (r - (κ + Δ)) * (r - (κ - Δ)) := by
    linear_combination hΔ
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Parameterizing $\kappa = \cosh \mu$ (equivalently $2\kappa = e^\mu + e^{-\mu}$), the
eigenvalues of `qAiryKappaA0 (Complex.cosh μ)` are precisely $e^\mu$ and $e^{-\mu}$. -/
theorem qAiryKappaA0_isRoot_cosh (μ r : ℂ) :
    (qAiryKappaA0 (Complex.cosh μ)).charpoly.IsRoot r ↔
      r = Complex.exp μ ∨ r = Complex.exp (-μ) := by
  have hΔ : Complex.sinh μ ^ 2 = Complex.cosh μ ^ 2 - 1 := by
    linear_combination -Complex.cosh_sq_sub_sinh_sq μ
  have hsum : Complex.cosh μ + Complex.sinh μ = Complex.exp μ := Complex.cosh_add_sinh μ
  have hsub : Complex.cosh μ - Complex.sinh μ = Complex.exp (-μ) := Complex.cosh_sub_sinh μ
  simpa [hsum, hsub] using qAiryKappaA0_isRoot_of_sq (κ := Complex.cosh μ) (r := r) hΔ

/-- Explicit eigenvectors of `qAiryKappaA0 (Complex.cosh μ)` for eigenvalues $e^\mu$ and
$e^{-\mu}$. -/
theorem qAiryKappaA0_mulVec_eigen (μ : ℂ) :
    (qAiryKappaA0 (Complex.cosh μ)).mulVec ![1, Complex.exp μ] =
        Complex.exp μ • ![1, Complex.exp μ] ∧
      (qAiryKappaA0 (Complex.cosh μ)).mulVec ![1, Complex.exp (-μ)] =
        Complex.exp (-μ) • ![1, Complex.exp (-μ)] := by
  have h2cosh : 2 * Complex.cosh μ = Complex.exp μ + Complex.exp (-μ) := by
    rw [Complex.cosh]
    ring
  have hprod : Complex.exp μ * Complex.exp (-μ) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  constructor
  · ext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h2cosh]
      linear_combination hprod
  · ext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h2cosh]
      linear_combination hprod

/-- The turning points of the $q$-Airy$_\kappa$ WKB curve $y + y^{-1} = 2(\kappa + x)$ are
precisely $x = -\kappa + 1$ and $x = -\kappa - 1$. -/
theorem qAiryKappa_wkbCurve_branchPoint_iff (κ : ℂ) {x y : ℂ}
    (h : (x, y) ∈ wkbCurve (fun z ↦ κ + z)) :
    y = y⁻¹ ↔ x = -κ + 1 ∨ x = -κ - 1 := by
  rw [wkbCurve_branchPoint_iff h]
  constructor <;> rintro (h1 | h2)
  · exact Or.inl (by linear_combination h1)
  · exact Or.inr (by linear_combination h2)
  · exact Or.inl (by linear_combination h1)
  · exact Or.inr (by linear_combination h2)

/-- Asymptotic fiber of $y + y^{-1} = 2(\kappa + x)$ at $x = 0$ for $\kappa = \cosh\mu$: the
nonzero roots are $y = e^{\pm\mu}$. -/
theorem qAiryKappa_wkbCurve_asymptotic_zero_iff (μ y : ℂ) :
    (y ≠ 0 ∧ y + y⁻¹ = 2 * Complex.cosh μ) ↔ y = Complex.exp μ ∨ y = Complex.exp (-μ) := by
  have h2cosh : 2 * Complex.cosh μ = Complex.exp μ + Complex.exp (-μ) := by
    rw [Complex.cosh]
    ring
  constructor
  · rintro ⟨hy, heq⟩
    have hq : y ^ 2 - 2 * Complex.cosh μ * y + 1 = 0 := by
      have h1 := congrArg (fun z : ℂ ↦ y * z) heq
      rw [mul_add, mul_inv_cancel₀ hy] at h1
      linear_combination h1
    have hroot : (qAiryKappaA0 (Complex.cosh μ)).charpoly.IsRoot y := by
      rw [Polynomial.IsRoot, charpoly_qAiryKappaA0]
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
      exact hq
    exact (qAiryKappaA0_isRoot_cosh μ y).mp hroot
  · rintro (rfl | rfl)
    · refine ⟨Complex.exp_ne_zero _, ?_⟩
      rw [← Complex.exp_neg, h2cosh]
    · refine ⟨Complex.exp_ne_zero _, ?_⟩
      rw [← Complex.exp_neg, neg_neg, add_comm, h2cosh]

/-- Semiclassical WKB residue at $x = 0$ for the $q$-Airy$_\kappa$ curve:
$\frac{2\pi i}{\hbar}(s\mu + 2\pi i n) = s\frac{2\pi i\mu}{\hbar} - \frac{4\pi^2}{\hbar} n$. -/
theorem qAiryKappa_residue_formula {ħ : ℂ} (hħ : ħ ≠ 0) (μ s : ℂ) (n : ℤ) :
    2 * Real.pi * Complex.I / ħ * (s * μ + 2 * Real.pi * Complex.I * n) =
      s * (2 * Real.pi * Complex.I * μ / ħ) - 4 * Real.pi ^ 2 / ħ * n := by
  field_simp [hħ]
  ring_nf
  simp
  ring

/-- Quantum period of an anti-invariant cycle around $x = 0$ on sheets $(+, n_1)$ and $(-, n_2)$:
$-(V^{(+, n_1)} - V^{(-, n_2)}) = \frac{2\pi}{\hbar}(-2i\mu + 2\pi(n_1 - n_2))$. -/
theorem qAiryKappa_quantumPeriod_formula {ħ : ℂ} (hħ : ħ ≠ 0) (μ : ℂ) (n₁ n₂ : ℤ) :
    -((2 * Real.pi * Complex.I * μ / ħ - 4 * Real.pi ^ 2 / ħ * n₁) -
        (-(2 * Real.pi * Complex.I * μ / ħ) - 4 * Real.pi ^ 2 / ħ * n₂)) =
      2 * Real.pi / ħ * (-2 * Complex.I * μ + 2 * Real.pi * ((n₁ : ℂ) - n₂)) := by
  field_simp [hħ]
  ring

/-- Birkhoff local monodromy matrix at $x = 0$ for the $q$-Airy$_\kappa$ equation:
$M_0(x) = C(x) e^{\frac{2\pi i\mu}{\hbar}\sigma_3} C(e^{2\pi i} x)^{-1}$. -/
noncomputable def birkhoffKappaMonodromy (ħ μ : ℂ) (C C_mon : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  C * birkhoffDiag (2 * Real.pi * Complex.I * μ / ħ) * C_mon⁻¹

theorem birkhoffKappaMonodromy_def (ħ μ : ℂ) (C C_mon : Matrix (Fin 2) (Fin 2) ℂ) :
    birkhoffKappaMonodromy ħ μ C C_mon =
      C * birkhoffDiag (2 * Real.pi * Complex.I * μ / ħ) * C_mon⁻¹ := by
  rfl

theorem det_birkhoffKappaMonodromy_self {ħ μ : ℂ} {C : Matrix (Fin 2) (Fin 2) ℂ}
    (hC : C.det ≠ 0) : (birkhoffKappaMonodromy ħ μ C C).det = 1 := by
  rw [birkhoffKappaMonodromy_def, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv,
    det_birkhoffDiag, mul_one, Ring.inverse_eq_inv', mul_inv_cancel₀ hC]

/-- When `C_mon = C` with `C.det ≠ 0`, the trace of the Birkhoff local monodromy for
$q$-Airy$_\kappa$ equals $2\cos(2\pi\mu/\hbar)$. -/
theorem trace_birkhoffKappaMonodromy_self {ħ μ : ℂ} {C : Matrix (Fin 2) (Fin 2) ℂ}
    (hC : C.det ≠ 0) :
    (birkhoffKappaMonodromy ħ μ C C).trace = 2 * Complex.cos (2 * Real.pi * μ / ħ) := by
  have hunit : IsUnit C.det := isUnit_iff_ne_zero.mpr hC
  rw [birkhoffKappaMonodromy_def, Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul _ hunit,
    Matrix.one_mul, trace_birkhoffDiag, Complex.cos]
  have harg1 : (2 * Real.pi * μ / ħ) * Complex.I = 2 * Real.pi * Complex.I * μ / ħ := by ring
  have harg2 : -(2 * Real.pi * μ / ħ) * Complex.I = -(2 * Real.pi * Complex.I * μ / ħ) := by ring
  rw [harg1, harg2]
  ring

/-- The WKB monodromy matrix around $x = 0$ for the $q$-Airy$_\kappa$ equation:
$M_{\mathcal{P}}(\xi, Y_1, Y_2) = (S^{(-1)}(\xi))^{-1} T(Y_1) (S^{(0)})^{-1} T(Y_2)$. -/
noncomputable def qAiryKappaMonodromy (ξ Y₁ Y₂ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  stokesMatrixInv ξ (-1) * qAiryTransport Y₁ * stokesMatrixInv 1 0 * qAiryTransport Y₂

theorem qAiryKappaMonodromy_def (ξ Y₁ Y₂ : ℂ) :
    qAiryKappaMonodromy ξ Y₁ Y₂ =
      stokesMatrixInv ξ (-1) * qAiryTransport Y₁ * stokesMatrixInv 1 0 * qAiryTransport Y₂ := by
  rfl

/-- At equal transport coordinates `Y₁ = Y₂ = Y`, `qAiryKappaMonodromy` recovers
`qAiryMonodromy`. -/
theorem qAiryKappaMonodromy_diag (ξ Y : ℂ) :
    qAiryKappaMonodromy ξ Y Y = qAiryMonodromy ξ Y := by
  rfl

/-- Exact entry-by-entry evaluation of `qAiryKappaMonodromy ξ Y₁ Y₂` for nonzero `ξ, Y₁, Y₂`,
with diagonal entries `(Y₁ * Y₂)⁻¹`, `Y₁ * Y₂` and lower-left entry
`-i * (1 + ξ * Y₁^2) / (ξ * Y₁ * Y₂)`. -/
theorem qAiryKappaMonodromy_eq {ξ Y₁ Y₂ : ℂ} (hξ : ξ ≠ 0) (hY₁ : Y₁ ≠ 0) (hY₂ : Y₂ ≠ 0) :
    qAiryKappaMonodromy ξ Y₁ Y₂ =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => (Y₁ * Y₂)⁻¹
        | 0, 1 => 0
        | 1, 0 => -Complex.I * (1 + ξ * Y₁ ^ 2) / (ξ * Y₁ * Y₂)
        | 1, 1 => Y₁ * Y₂ := by
  rw [qAiryKappaMonodromy_def]
  refine Matrix.ext fun i j ↦ ?_
  match i, j with
  | 0, 0 =>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring_nf
    simp
  | 0, 1 =>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  | 1, 0 =>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, stokesMatrixInv_apply, qAiryTransport_apply,
      Matrix.of_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero,
      add_zero, zero_add, _root_.zpow_neg_one, zpow_zero]
    field_simp [hξ, hY₁, hY₂]
    ring_nf
    simp
    ring
  | 1, 1 =>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring_nf
    simp

theorem det_qAiryKappaMonodromy (ξ : ℂ) {Y₁ Y₂ : ℂ} (hY₁ : Y₁ ≠ 0) (hY₂ : Y₂ ≠ 0) :
    (qAiryKappaMonodromy ξ Y₁ Y₂).det = 1 := by
  rw [qAiryKappaMonodromy_def, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul,
    det_stokesMatrixInv, det_stokesMatrixInv, det_qAiryTransport hY₁, det_qAiryTransport hY₂]
  ring

/-- The trace of the $q$-Airy$_\kappa$ WKB monodromy matrix is `(Y₁ * Y₂)⁻¹ + Y₁ * Y₂`,
independent of `ξ`. -/
theorem trace_qAiryKappaMonodromy (ξ Y₁ Y₂ : ℂ) :
    (qAiryKappaMonodromy ξ Y₁ Y₂).trace = (Y₁ * Y₂)⁻¹ + Y₁ * Y₂ := by
  rw [qAiryKappaMonodromy_def, Matrix.trace_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, stokesMatrixInv_apply, qAiryTransport_apply,
    Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero, zero_mul, add_zero, zero_add,
    mul_inv]
  linear_combination (Y₁⁻¹ * Y₂⁻¹ * Complex.I ^ 2 + Y₁ * Y₂ * Complex.I ^ 2) * Complex.I_sq -
    (Y₁⁻¹ * Y₂⁻¹ + Y₁ * Y₂) * Complex.I_sq

/-- Laurent-polynomial version of the $q$-Airy$_\kappa$ WKB monodromy matrix over
`LaurentPolynomial ℂ`. -/
noncomputable def qAiryKappaMonodromyLaurent (c Y₁ Y₂ : ℂ) :
    Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℂ) :=
  stokesMatrixLaurentInv c (-1) * qAiryTransportLaurent Y₁ *
    stokesMatrixLaurentInv 1 0 * qAiryTransportLaurent Y₂

theorem qAiryKappaMonodromyLaurent_def (c Y₁ Y₂ : ℂ) :
    qAiryKappaMonodromyLaurent c Y₁ Y₂ =
      stokesMatrixLaurentInv c (-1) * qAiryTransportLaurent Y₁ *
        stokesMatrixLaurentInv 1 0 * qAiryTransportLaurent Y₂ := by
  rfl

theorem det_qAiryKappaMonodromyLaurent (c : ℂ) {Y₁ Y₂ : ℂ} (hY₁ : Y₁ ≠ 0) (hY₂ : Y₂ ≠ 0) :
    (qAiryKappaMonodromyLaurent c Y₁ Y₂).det = 1 := by
  rw [qAiryKappaMonodromyLaurent_def, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul,
    det_stokesMatrixLaurentInv, det_stokesMatrixLaurentInv,
    det_qAiryTransportLaurent hY₁, det_qAiryTransportLaurent hY₂]
  ring

/-- The trace of `qAiryKappaMonodromyLaurent c Y₁ Y₂` is the constant Laurent polynomial
`C ((Y₁ * Y₂)⁻¹ + Y₁ * Y₂)`. -/
theorem trace_qAiryKappaMonodromyLaurent (c Y₁ Y₂ : ℂ) :
    (qAiryKappaMonodromyLaurent c Y₁ Y₂).trace =
      LaurentPolynomial.C ((Y₁ * Y₂)⁻¹ + Y₁ * Y₂) := by
  rw [qAiryKappaMonodromyLaurent_def, Matrix.trace_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, stokesMatrixLaurentInv_apply,
    qAiryTransportLaurent_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero,
    zero_mul, add_zero, zero_add, ← map_mul, ← map_add]
  congr 1
  rw [mul_inv]
  linear_combination (Y₁⁻¹ * Y₂⁻¹ * Complex.I ^ 2 + Y₁ * Y₂ * Complex.I ^ 2) * Complex.I_sq -
    (Y₁⁻¹ * Y₂⁻¹ + Y₁ * Y₂) * Complex.I_sq

/-- D2-brane and $SU(2)$ flavor-character identification for $q$-Airy$_\kappa$: with
$Y_1 Y_2 = e^{2\pi i\mu/\hbar}$, we have $(Y_1 Y_2)^2 = X_{D2} = e^{\frac{2\pi i}{\hbar}(2\mu)}$
and $(Y_1 Y_2)^{-1} + Y_1 Y_2 = 2\cos(2\pi\mu/\hbar)$. -/
theorem qAiryKappa_d2_identification {ħ μ Y₁ Y₂ : ℂ}
    (hY : Y₁ * Y₂ = Complex.exp (2 * Real.pi * Complex.I * μ / ħ)) :
    (Y₁ * Y₂) ^ 2 = Complex.exp (2 * Real.pi * Complex.I / ħ * (2 * μ)) ∧
      (Y₁ * Y₂)⁻¹ + Y₁ * Y₂ = 2 * Complex.cos (2 * Real.pi * μ / ħ) := by
  constructor
  · rw [hY, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  · rw [hY, ← Complex.exp_neg, Complex.cos]
    have harg1 : (2 * Real.pi * μ / ħ) * Complex.I = 2 * Real.pi * Complex.I * μ / ħ := by ring
    have harg2 : -(2 * Real.pi * μ / ħ) * Complex.I = -(2 * Real.pi * Complex.I * μ / ħ) := by
      ring
    rw [harg1, harg2]
    ring

/-- Degeneration limit $\kappa = 0$: reduces the $q$-Airy$_\kappa$ curve and companion matrix to
$q$-Airy, with $\mu = i\pi/2$ satisfying $\cosh \mu = 0$,
$e^{2\pi i\mu/\hbar} = e^{-\pi^2/\hbar}$, and
$2\cos(2\pi\mu/\hbar) = e^{\pi^2/\hbar} + e^{-\pi^2/\hbar}$. -/
theorem qAiryKappa_limit_zero (ħ : ℂ) :
    wkbCurve (fun x ↦ (0 : ℂ) + x) = wkbCurve (fun x ↦ x) ∧
      qAiryKappaA0 0 = qAiryA0 ∧
      Complex.cosh (Complex.I * Real.pi / 2) = 0 ∧
      Complex.exp (2 * Real.pi * Complex.I * (Complex.I * Real.pi / 2) / ħ) =
        Complex.exp (-Real.pi ^ 2 / ħ) ∧
      2 * Complex.cos (2 * Real.pi * (Complex.I * Real.pi / 2) / ħ) =
        Complex.exp (Real.pi ^ 2 / ħ) + Complex.exp (-Real.pi ^ 2 / ħ) := by
  have hcosh : Complex.cosh (Complex.I * Real.pi / 2) = 0 := by
    rw [Complex.cosh, qAiryA0_eigenvalues_exp.1, qAiryA0_eigenvalues_exp.2]
    ring
  have hexp_arg :
      2 * Real.pi * Complex.I * (Complex.I * Real.pi / 2) / ħ = -Real.pi ^ 2 / ħ := by
    have hnum :
        2 * (Real.pi : ℂ) * Complex.I * (Complex.I * Real.pi / 2) = -(Real.pi : ℂ) ^ 2 := by
      linear_combination (Real.pi : ℂ) ^ 2 * Complex.I_sq
    rw [hnum]
  refine ⟨by simp [zero_add], qAiryKappaA0_zero, hcosh, by rw [hexp_arg], ?_⟩
  rw [Complex.cos]
  have h1 : 2 * Real.pi * (Complex.I * Real.pi / 2) / ħ * Complex.I = -Real.pi ^ 2 / ħ := by
    have hnum :
        2 * (Real.pi : ℂ) * (Complex.I * Real.pi / 2) * Complex.I = -(Real.pi : ℂ) ^ 2 := by
      linear_combination (Real.pi : ℂ) ^ 2 * Complex.I_sq
    calc
      2 * Real.pi * (Complex.I * Real.pi / 2) / ħ * Complex.I
        = 2 * Real.pi * (Complex.I * Real.pi / 2) * Complex.I / ħ := by ring
      _ = -Real.pi ^ 2 / ħ := by rw [hnum]
  have h2 : -(2 * Real.pi * (Complex.I * Real.pi / 2) / ħ) * Complex.I = Real.pi ^ 2 / ħ := by
    rw [neg_mul, h1, neg_div, neg_neg]
  rw [h1, h2]
  ring

/-- Degeneration limit $\kappa = 1$: the branch point $-\kappa + 1$ collides with $x = 0$,
$\mu = 0$ satisfies $\cosh 0 = 1$ and $e^0 = 1$, and the quantum period vanishes for
$n_1 = n_2$. -/
theorem qAiryKappa_limit_one (ħ : ℂ) (n : ℤ) :
    -(1 : ℂ) + 1 = 0 ∧
      Complex.cosh 0 = 1 ∧
      Complex.exp 0 = 1 ∧
      2 * Real.pi / ħ * (-2 * Complex.I * 0 + 2 * Real.pi * ((n : ℂ) - n)) = 0 := by
  refine ⟨by ring, Complex.cosh_zero, Complex.exp_zero, ?_⟩
  ring

/-- Degeneration limit $\kappa = -1$: the branch point $-\kappa - 1$ collides with $x = 0$,
$\mu = i\pi$ satisfies $\cosh(i\pi) = -1$ and $e^{i\pi} = -1$, and the quantum period vanishes
for $n_2 = n_1 + 1$. -/
theorem qAiryKappa_limit_neg_one (ħ : ℂ) (n : ℤ) :
    -(-1 : ℂ) - 1 = 0 ∧
      Complex.cosh (Complex.I * Real.pi) = -1 ∧
      Complex.exp (Complex.I * Real.pi) = -1 ∧
      2 * Real.pi / ħ *
        (-2 * Complex.I * (Complex.I * Real.pi) + 2 * Real.pi * ((n : ℂ) - ((n + 1 : ℤ) : ℂ))) =
        0 := by
  have hexp : Complex.exp (Complex.I * Real.pi) = -1 := by
    rw [mul_comm, Complex.exp_pi_mul_I]
  have hcosh : Complex.cosh (Complex.I * Real.pi) = -1 := by
    rw [Complex.cosh, Complex.exp_neg, hexp]
    norm_num
  refine ⟨by ring, hcosh, hexp, ?_⟩
  push_cast
  have hinner :
      -2 * Complex.I * (Complex.I * Real.pi) + 2 * Real.pi * ((n : ℂ) - ((n : ℂ) + 1)) = 0 := by
    linear_combination -2 * (Real.pi : ℂ) * Complex.I_sq
  rw [hinner, mul_zero]

end

end Papers.arxiv_2406_00175
