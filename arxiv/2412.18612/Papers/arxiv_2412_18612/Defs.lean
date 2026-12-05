/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Awatif Muflih Alqahtani, Saleem Yousuf,
   Shahid Ahmad Wani, Roberto S. Costas-Santos, "Investigating Multidimensional Degenerate
   Hybrid Special Polynomials and Their Connection to Appell Sequences: Properties and
   Applications", arXiv:2412.18612 (v1), https://arxiv.org/abs/2412.18612. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2412.18612/README.md.
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.PowerSeries.Exp

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Choose.Sum

/-!
# Definitions and Generating Functions for Degenerate Multidimensional Hermite-Appell Polynomials

This module defines the real degenerate logarithmic scaling factor `\lambda(\kappa)`, classical
Appell polynomial sequences associated with a formal exponential generating series `A(X)`, the
`r`-variable degenerate Hermite (Gould–Hopper) polynomials, and the degenerate multidimensional
Hermite-based Appell polynomials (DMHAP), together with their formal and analytic generating
function identities.

## Main declarations

* `Papers.«arxiv-2412.18612».degLogScale`: the degenerate scaling factor `\log(1+\kappa)/\kappa`
  (extended continuously by `1` at `\kappa = 0`).
* `Papers.«arxiv-2412.18612».appellCoeff` and `Papers.«arxiv-2412.18612».appellPoly`: Appell
  numbers and polynomials determined by a formal exponential generating series `A`.
* `Papers.«arxiv-2412.18612».degHermiteGenSeries` and `Papers.«arxiv-2412.18612».degHermitePoly`:
  the `r`-variable degenerate Hermite generating series and polynomials.
* `Papers.«arxiv-2412.18612».dmhapGenSeries`, `Papers.«arxiv-2412.18612».dmhapPoly`,
  `Papers.«arxiv-2412.18612».dmhapEval`, `Papers.«arxiv-2412.18612».realDmhapPoly`, and
  `Papers.«arxiv-2412.18612».realDmhapEval`: the DMHAP generating series, multivariate
  polynomials, and point evaluations over general `\mathbb{Q}`-algebras and `\mathbb{R}`.
* `Papers.«arxiv-2412.18612».dmhapGenSeries_eq_prod`,
  `Papers.«arxiv-2412.18612».dmhapEval_eq_sum_appell`, and
  `Papers.«arxiv-2412.18612».hasSum_realDmhapEval`: formal and analytic generating function
  identities for DMHAP.

## Source correspondence

* `articlee.tex` (`arXiv:2412.18612v1`), Section 1 Eqs. (1)–(3), Section 2 Eqs. (12)–(13), and
  Theorem 2.1 (Eq. (14)).
-/

public section

namespace Papers.arxiv_2412_18612

open Finset MvPolynomial PowerSeries
open scoped Topology

/-! ### Real Degenerate Logarithmic Scaling -/

/-- The degenerate logarithmic scaling factor `\log(1 + \kappa) / \kappa`, extended by its
continuous limit `1` at `\kappa = 0`. -/
noncomputable def degLogScale (κ : ℝ) : ℝ :=
  if κ = 0 then 1 else Real.log (1 + κ) / κ

theorem degLogScale_def (κ : ℝ) :
    degLogScale κ = if κ = 0 then 1 else Real.log (1 + κ) / κ := by
  rfl

@[simp]
theorem degLogScale_zero : degLogScale 0 = 1 := by
  simp [degLogScale_def]

@[simp]
theorem degLogScale_of_ne_zero {κ : ℝ} (hκ : κ ≠ 0) :
    degLogScale κ = Real.log (1 + κ) / κ := by
  simp [degLogScale_def, hκ]

theorem degLogScale_pos {κ : ℝ} (hκ : -1 < κ) : 0 < degLogScale κ := by
  by_cases h0 : κ = 0
  · simp [h0]
  · rw [degLogScale_of_ne_zero h0]
    rcases lt_or_gt_of_ne h0 with hlt | hgt
    · have hlog : Real.log (1 + κ) < 0 := Real.log_neg (by linarith) (by linarith)
      exact div_pos_of_neg_of_neg hlog hlt
    · have hlog : 0 < Real.log (1 + κ) := Real.log_pos (by linarith)
      exact div_pos hlog hgt

theorem degLogScale_ne_zero {κ : ℝ} (hκ : -1 < κ) : degLogScale κ ≠ 0 :=
  (degLogScale_pos hκ).ne'

theorem tendsto_degLogScale_zero :
    Filter.Tendsto degLogScale (𝓝 0) (𝓝 1) := by
  have hderiv : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) 1 0 := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
    simpa using h1.log (by norm_num)
  have hslope : Filter.Tendsto (fun κ : ℝ ↦ Real.log (1 + κ) / κ) (𝓝[≠] 0) (𝓝 1) := by
    refine (hasDerivAt_iff_tendsto_slope.mp hderiv).congr fun κ ↦ ?_
    simp [slope_def_field]
  rw [Metric.tendsto_nhdsWithin_nhds] at hslope
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [Metric.eventually_nhds_iff]
  obtain ⟨δ, hδ, hball⟩ := hslope ε hε
  refine ⟨δ, hδ, fun {κ} hκ ↦ ?_⟩
  by_cases h0 : κ = 0
  · subst h0
    simpa using hε
  · rw [degLogScale_of_ne_zero h0]
    exact hball h0 hκ

theorem exp_degLogScale_mul_eq_rpow {κ : ℝ} (hκ : -1 < κ) (hκ0 : κ ≠ 0) (u : ℝ) :
    Real.exp (degLogScale κ * u) = (1 + κ) ^ (u / κ) := by
  rw [degLogScale_of_ne_zero hκ0, Real.rpow_def_of_pos (by linarith)]
  congr 1
  ring

/-! ### Classical Appell Polynomials from a Formal Power Series -/

section Appell

variable {R : Type*} [CommRing R]

/-- The `k`-th Appell coefficient `\mathbb{A}_k = k! [X^k] A(X)` of a formal exponential
generating series `A \in R⟦X⟧`. -/
noncomputable def appellCoeff (A : R⟦X⟧) (k : ℕ) : R :=
  (k.factorial : R) * PowerSeries.coeff k A

theorem appellCoeff_def (A : R⟦X⟧) (k : ℕ) :
    appellCoeff A k = (k.factorial : R) * PowerSeries.coeff k A := by
  rfl

@[simp]
theorem appellCoeff_zero (A : R⟦X⟧) :
    appellCoeff A 0 = PowerSeries.constantCoeff A := by
  simp [appellCoeff_def]

/-- The `n`-th classical Appell polynomial `\mathbb{A}_n(x) = \sum_{k=0}^n \binom{n}{k}
\mathbb{A}_k x^{n-k}` associated with `A \in R⟦X⟧`. -/
noncomputable def appellPoly (A : R⟦X⟧) (n : ℕ) : Polynomial R :=
  ∑ k ∈ range (n + 1), Polynomial.C ((n.choose k : R) * appellCoeff A k) * Polynomial.X ^ (n - k)

theorem appellPoly_def (A : R⟦X⟧) (n : ℕ) :
    appellPoly A n =
      ∑ k ∈ range (n + 1),
        Polynomial.C ((n.choose k : R) * appellCoeff A k) * Polynomial.X ^ (n - k) := by
  rfl

@[simp]
theorem appellPoly_zero (A : R⟦X⟧) :
    appellPoly A 0 = Polynomial.C (PowerSeries.constantCoeff A) := by
  simp [appellPoly_def]

theorem eval_appellPoly (A : R⟦X⟧) (n : ℕ) (x : R) :
    (appellPoly A n).eval x =
      ∑ k ∈ range (n + 1), (n.choose k : R) * appellCoeff A k * x ^ (n - k) := by
  rw [appellPoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  simp

@[simp]
theorem eval_zero_appellPoly (A : R⟦X⟧) (n : ℕ) :
    (appellPoly A n).eval 0 = appellCoeff A n := by
  rw [eval_appellPoly, sum_range_succ]
  have hzero : ∑ k ∈ range n, (n.choose k : R) * appellCoeff A k * (0 : R) ^ (n - k) = 0 := by
    refine sum_eq_zero fun k hk ↦ ?_
    have hpos : n - k ≠ 0 := Nat.sub_ne_zero_of_lt (mem_range.mp hk)
    simp [zero_pow hpos]
  simp [hzero]

private theorem sub_mul_choose_succ (n k : ℕ) (hle : k ≤ n) :
    (n + 1 - k) * (n + 1).choose k = (n + 1) * n.choose k := by
  induction n generalizing k with
  | zero =>
    have hk : k = 0 := Nat.eq_zero_of_le_zero hle
    subst hk; simp
  | succ n ih =>
    rcases k with _ | k
    · simp
    · have hle' : k ≤ n := Nat.succ_le_succ_iff.mp hle
      have h2 := ih k hle'
      by_cases hle2 : k + 1 ≤ n
      · have h1 := ih (k + 1) hle2
        simp only [Nat.succ_sub_succ_eq_sub] at h1
        have hsub : n + 1 - k = (n - k) + 1 := Nat.sub_add_comm hle'
        calc
          (n + 1 + 1 - (k + 1)) * (n + 1 + 1).choose (k + 1)
              = (n + 1 - k) * ((n + 1).choose k + (n + 1).choose (k + 1)) := by
                rw [Nat.succ_sub_succ_eq_sub, Nat.choose_succ_succ]
          _ = (n + 1 - k) * (n + 1).choose k + (n + 1 - k) * (n + 1).choose (k + 1) := by ring
          _ = (n + 1) * n.choose k + ((n - k) + 1) * (n + 1).choose (k + 1) := by
                rw [h2, hsub]
          _ = (n + 1) * n.choose k + (n - k) * (n + 1).choose (k + 1) +
                (n + 1).choose (k + 1) := by ring
          _ = (n + 1) * n.choose k + (n + 1) * n.choose (k + 1) +
                (n.choose k + n.choose (k + 1)) := by rw [h1, Nat.choose_succ_succ]
          _ = (n + 1 + 1) * (n.choose k + n.choose (k + 1)) := by ring
          _ = (n + 1 + 1) * (n + 1).choose (k + 1) := by rw [Nat.choose_succ_succ]
      · have hkn : k = n := by omega
        subst hkn
        simp

/-- Appell derivative identity `\frac{d}{dx} \mathbb{A}_{n+1}(x) = (n+1) \mathbb{A}_n(x)`
(eq. `(1.2)`). -/
theorem derivative_appellPoly_succ (A : R⟦X⟧) (n : ℕ) :
    Polynomial.derivative (appellPoly A (n + 1)) =
      Polynomial.C ((n + 1 : ℕ) : R) * appellPoly A n := by
  rw [appellPoly_def, map_sum, sum_range_succ, Nat.sub_self, pow_zero, mul_one,
    Polynomial.derivative_C, add_zero, appellPoly_def, Finset.mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hsub : n + 1 - k = (n - k) + 1 := Nat.sub_add_comm hle
  rw [hsub, Polynomial.derivative_C_mul_X_pow]
  simp only [Nat.add_sub_cancel, ← mul_assoc, ← Polynomial.C_mul]
  congr 2
  have hchooseR : (((n + 1).choose k : R) * ((n - k + 1 : ℕ) : R)) =
      ((n + 1 : ℕ) : R) * (n.choose k : R) := by
    have hchoose' : (n + 1).choose k * (n - k + 1) = (n + 1) * n.choose k := by
      simpa [hsub, mul_comm] using sub_mul_choose_succ n k hle
    rw [← Nat.cast_mul, ← Nat.cast_mul, hchoose']
  calc
    ((n + 1).choose k : R) * appellCoeff A k * ((n - k + 1 : ℕ) : R)
        = (((n + 1).choose k : R) * ((n - k + 1 : ℕ) : R)) * appellCoeff A k := by ring
    _ = ((n + 1 : ℕ) : R) * (n.choose k : R) * appellCoeff A k := by rw [hchooseR]

variable [Algebra ℚ R]

theorem coeff_eq_inv_factorial_mul_appellCoeff (A : R⟦X⟧) (k : ℕ) :
    PowerSeries.coeff k A = algebraMap ℚ R ((k.factorial : ℚ)⁻¹) * appellCoeff A k := by
  rw [appellCoeff_def, ← mul_assoc]
  have hcast : algebraMap ℚ R ((k.factorial : ℚ)⁻¹) * (k.factorial : R) = 1 := by
    have hq : ((k.factorial : ℚ)⁻¹) * (k.factorial : ℚ) = 1 :=
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
    calc
      algebraMap ℚ R ((k.factorial : ℚ)⁻¹) * (k.factorial : R)
          = algebraMap ℚ R ((k.factorial : ℚ)⁻¹ * (k.factorial : ℚ)) := by simp
      _ = 1 := by rw [hq, map_one]
  rw [hcast, one_mul]

/-- Exponential generating series of the classical Appell polynomial sequence:
`\sum_{n=0}^\infty \mathbb{A}_n(x) \frac{\xi^n}{n!} = A(\xi) e^{x\xi}` (eq. `(1.3)`). -/
theorem mk_appellPoly_eq_mul_exp (A : R⟦X⟧) (x : R) :
    PowerSeries.mk (fun n ↦ algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * (appellPoly A n).eval x) =
      A * PowerSeries.rescale x (PowerSeries.exp R) := by
  ext n
  rw [coeff_mk, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, eval_appellPoly,
    mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  simp only [PowerSeries.coeff_rescale]
  rw [coeff_eq_inv_factorial_mul_appellCoeff A k, coeff_exp, one_div]
  have hcomb : algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * (n.choose k : R) =
      algebraMap ℚ R ((k.factorial : ℚ)⁻¹) * algebraMap ℚ R (((n - k).factorial : ℚ)⁻¹) := by
    have hq : ((n.factorial : ℚ)⁻¹) * (n.choose k : ℚ) =
        ((k.factorial : ℚ)⁻¹) * (((n - k).factorial : ℚ)⁻¹) := by
      rw [Nat.choose_eq_factorial_div_factorial hle,
        Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial hle)
          (Nat.cast_ne_zero.mpr (mul_ne_zero (Nat.factorial_ne_zero k)
            (Nat.factorial_ne_zero (n - k))))]
      push_cast
      have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp
    calc
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * (n.choose k : R)
          = algebraMap ℚ R (((n.factorial : ℚ)⁻¹) * (n.choose k : ℚ)) := by simp
      _ = algebraMap ℚ R (((k.factorial : ℚ)⁻¹) * (((n - k).factorial : ℚ)⁻¹)) := by rw [hq]
      _ = algebraMap ℚ R ((k.factorial : ℚ)⁻¹) *
            algebraMap ℚ R (((n - k).factorial : ℚ)⁻¹) := by simp
  calc
    algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * ((n.choose k : R) * appellCoeff A k * x ^ (n - k))
        = (algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * (n.choose k : R)) *
            appellCoeff A k * x ^ (n - k) := by ring
    _ = algebraMap ℚ R ((k.factorial : ℚ)⁻¹) * appellCoeff A k *
          (x ^ (n - k) * algebraMap ℚ R (((n - k).factorial : ℚ)⁻¹)) := by rw [hcomb]; ring

end Appell

/-! ### Degenerate Multidimensional Hermite and Hermite-Appell Polynomials -/

section DMHAP

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The `j`-th exponential factor `\exp(\lambda l_{j+1} \xi^{j+1})` in the generating
product of `r`-variable degenerate Hermite polynomials. -/
noncomputable def degHermiteFactor (r : ℕ) (lam : R) (j : Fin r) :
    (MvPolynomial (Fin r) R)⟦X⟧ :=
  PowerSeries.subst (PowerSeries.C (MvPolynomial.C lam * MvPolynomial.X j) *
    (PowerSeries.X : (MvPolynomial (Fin r) R)⟦X⟧) ^ ((j : ℕ) + 1))
    (PowerSeries.exp (MvPolynomial (Fin r) R))

theorem degHermiteFactor_def (r : ℕ) (lam : R) (j : Fin r) :
    degHermiteFactor r lam j =
      PowerSeries.subst (PowerSeries.C (MvPolynomial.C lam * MvPolynomial.X j) *
        (PowerSeries.X : (MvPolynomial (Fin r) R)⟦X⟧) ^ ((j : ℕ) + 1))
        (PowerSeries.exp (MvPolynomial (Fin r) R)) := by
  rfl

/-- Generating power series `\prod_{j=1}^r \exp(\lambda l_j \xi^j)` for the `r`-variable
degenerate Hermite (Gould–Hopper) polynomials. -/
noncomputable def degHermiteGenSeries (r : ℕ) (lam : R) :
    (MvPolynomial (Fin r) R)⟦X⟧ :=
  ∏ j : Fin r, degHermiteFactor r lam j

theorem degHermiteGenSeries_def (r : ℕ) (lam : R) :
    degHermiteGenSeries r lam = ∏ j : Fin r, degHermiteFactor r lam j := by
  rfl

/-- The `n`-th `r`-variable degenerate Hermite (Gould–Hopper) polynomial
`{}_{\mathbb{H}}\mathcal{H}^{[r]}_n(l_1,\dots,l_r;\lambda)`. -/
noncomputable def degHermitePoly (r : ℕ) (lam : R) (n : ℕ) : MvPolynomial (Fin r) R :=
  (n.factorial : MvPolynomial (Fin r) R) * PowerSeries.coeff n (degHermiteGenSeries r lam)

theorem degHermitePoly_def (r : ℕ) (lam : R) (n : ℕ) :
    degHermitePoly r lam n =
      (n.factorial : MvPolynomial (Fin r) R) * PowerSeries.coeff n (degHermiteGenSeries r lam) := by
  rfl

/-- Generating power series `A(\xi) \prod_{j=1}^r \exp(\lambda l_j \xi^j)` for the
degenerate multidimensional Hermite-based Appell polynomials (DMHAP, eq. `(2.2)`). -/
noncomputable def dmhapGenSeries (A : R⟦X⟧) (r : ℕ) (lam : R) :
    (MvPolynomial (Fin r) R)⟦X⟧ :=
  PowerSeries.map MvPolynomial.C A * degHermiteGenSeries r lam

theorem dmhapGenSeries_def (A : R⟦X⟧) (r : ℕ) (lam : R) :
    dmhapGenSeries A r lam = PowerSeries.map MvPolynomial.C A * degHermiteGenSeries r lam := by
  rfl

/-- The `n`-th degenerate multidimensional Hermite-based Appell polynomial
`{}_{\mathbb{H}}\mathbb{A}^{[r]}_n(l_1,\dots,l_r;\lambda)` in `MvPolynomial (Fin r) R`. -/
noncomputable def dmhapPoly (A : R⟦X⟧) (r : ℕ) (lam : R) (n : ℕ) : MvPolynomial (Fin r) R :=
  (n.factorial : MvPolynomial (Fin r) R) * PowerSeries.coeff n (dmhapGenSeries A r lam)

theorem dmhapPoly_def (A : R⟦X⟧) (r : ℕ) (lam : R) (n : ℕ) :
    dmhapPoly A r lam n =
      (n.factorial : MvPolynomial (Fin r) R) * PowerSeries.coeff n (dmhapGenSeries A r lam) := by
  rfl

/-- Point evaluation of the `n`-th DMHAP at `(l_1,\dots,l_r) \in R^r`. -/
noncomputable def dmhapEval (A : R⟦X⟧) (r : ℕ) (lam : R) (n : ℕ) (l : Fin r → R) : R :=
  MvPolynomial.eval l (dmhapPoly A r lam n)

theorem dmhapEval_def (A : R⟦X⟧) (r : ℕ) (lam : R) (n : ℕ) (l : Fin r → R) :
    dmhapEval A r lam n l = MvPolynomial.eval l (dmhapPoly A r lam n) := by
  rfl

/-- Theorem 2.1 (`\label{2.4}`, formal generating function product identity): the exponential
generating series of `{}_{\mathbb{H}}\mathbb{A}^{[r]}_n` equals
`A(\xi) \prod_{j=1}^r \exp(\lambda l_j \xi^j)`. -/
theorem dmhapGenSeries_eq_prod (A : R⟦X⟧) (r : ℕ) (lam : R) :
    PowerSeries.mk (fun n ↦
        algebraMap ℚ (MvPolynomial (Fin r) R) ((n.factorial : ℚ)⁻¹) * dmhapPoly A r lam n) =
      PowerSeries.map MvPolynomial.C A *
        ∏ j : Fin r,
          PowerSeries.subst (PowerSeries.C (MvPolynomial.C lam * MvPolynomial.X j) *
            (PowerSeries.X : (MvPolynomial (Fin r) R)⟦X⟧) ^ ((j : ℕ) + 1))
            (PowerSeries.exp (MvPolynomial (Fin r) R)) := by
  ext n
  rw [coeff_mk, dmhapPoly_def, ← mul_assoc]
  have hcast : algebraMap ℚ (MvPolynomial (Fin r) R) ((n.factorial : ℚ)⁻¹) *
      (n.factorial : MvPolynomial (Fin r) R) = 1 := by
    have hq : ((n.factorial : ℚ)⁻¹) * (n.factorial : ℚ) = 1 :=
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    calc
      algebraMap ℚ (MvPolynomial (Fin r) R) ((n.factorial : ℚ)⁻¹) *
          (n.factorial : MvPolynomial (Fin r) R)
          = algebraMap ℚ (MvPolynomial (Fin r) R) (((n.factorial : ℚ)⁻¹) * (n.factorial : ℚ)) := by
            rw [map_mul, map_natCast]
      _ = 1 := by rw [hq, map_one]
  rw [hcast, one_mul, dmhapGenSeries_def, degHermiteGenSeries_def]
  rfl

/-- Explicit finite binomial convolution formula for DMHAP in terms of Appell coefficients and
`r`-variable degenerate Hermite polynomials (Theorem 2.1, `\label{2.4}`). -/
theorem dmhapPoly_eq_sum_appellCoeff (A : R⟦X⟧) (r : ℕ) (lam : R) (n : ℕ) :
    dmhapPoly A r lam n =
      ∑ k ∈ range (n + 1),
        (n.choose k : MvPolynomial (Fin r) R) * MvPolynomial.C (appellCoeff A k) *
          degHermitePoly r lam (n - k) := by
  rw [dmhapPoly_def, dmhapGenSeries_def, PowerSeries.coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [PowerSeries.coeff_map, coeff_eq_inv_factorial_mul_appellCoeff A k, map_mul,
    degHermitePoly_def]
  have hfact : (n.factorial : MvPolynomial (Fin r) R) *
      MvPolynomial.C (algebraMap ℚ R ((k.factorial : ℚ)⁻¹)) =
      (n.choose k : MvPolynomial (Fin r) R) * ((n - k).factorial : MvPolynomial (Fin r) R) := by
    have hq : (n.factorial : ℚ) * ((k.factorial : ℚ)⁻¹) =
        (n.choose k : ℚ) * ((n - k).factorial : ℚ) := by
      rw [Nat.choose_eq_factorial_div_factorial hle,
        Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial hle)
          (Nat.cast_ne_zero.mpr (mul_ne_zero (Nat.factorial_ne_zero k)
            (Nat.factorial_ne_zero (n - k))))]
      push_cast
      have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hnk0 : ((n - k).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
      field_simp
    have hR : algebraMap ℚ (MvPolynomial (Fin r) R) ((n.factorial : ℚ) * ((k.factorial : ℚ)⁻¹)) =
        algebraMap ℚ (MvPolynomial (Fin r) R) ((n.choose k : ℚ) * ((n - k).factorial : ℚ)) :=
      congrArg (algebraMap ℚ (MvPolynomial (Fin r) R)) hq
    simp only [map_mul, map_natCast] at hR
    rw [MvPolynomial.C_eq_algebraMap]
    exact hR
  calc
    (n.factorial : MvPolynomial (Fin r) R) *
        (MvPolynomial.C (algebraMap ℚ R ((k.factorial : ℚ)⁻¹)) *
          MvPolynomial.C (appellCoeff A k) * PowerSeries.coeff (n - k) (degHermiteGenSeries r lam))
        = ((n.factorial : MvPolynomial (Fin r) R) *
            MvPolynomial.C (algebraMap ℚ R ((k.factorial : ℚ)⁻¹))) *
          MvPolynomial.C (appellCoeff A k) *
            PowerSeries.coeff (n - k) (degHermiteGenSeries r lam) := by ring
    _ = ((n.choose k : MvPolynomial (Fin r) R) * ((n - k).factorial : MvPolynomial (Fin r) R)) *
          MvPolynomial.C (appellCoeff A k) *
            PowerSeries.coeff (n - k) (degHermiteGenSeries r lam) := by rw [hfact]
    _ = (n.choose k : MvPolynomial (Fin r) R) * MvPolynomial.C (appellCoeff A k) *
          (((n - k).factorial : MvPolynomial (Fin r) R) *
            PowerSeries.coeff (n - k) (degHermiteGenSeries r lam)) := by ring

/-- Point-evaluated binomial convolution formula for DMHAP (Theorem 2.1, `\label{2.4}`). -/
theorem dmhapEval_eq_sum_appellCoeff (A : R⟦X⟧) (r : ℕ) (lam : R) (n : ℕ) (l : Fin r → R) :
    dmhapEval A r lam n l =
      ∑ k ∈ range (n + 1),
        (n.choose k : R) * appellCoeff A k *
          MvPolynomial.eval l (degHermitePoly r lam (n - k)) := by
  rw [dmhapEval_def, dmhapPoly_eq_sum_appellCoeff, map_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  simp

end DMHAP

/-! ### Real DMHAP and Analytic Generating Function -/

section RealDMHAP

/-- The `n`-th real degenerate multidimensional Hermite-based Appell polynomial
`{}_{\mathbb{H}}\mathbb{A}^{[r]}_n(l_1,\dots,l_r;\kappa)` specialized at
`\lambda = \mathrm{degLogScale}(\kappa)`. -/
noncomputable def realDmhapPoly (A : ℝ⟦X⟧) (r : ℕ) (κ : ℝ) (n : ℕ) : MvPolynomial (Fin r) ℝ :=
  dmhapPoly A r (degLogScale κ) n

theorem realDmhapPoly_def (A : ℝ⟦X⟧) (r : ℕ) (κ : ℝ) (n : ℕ) :
    realDmhapPoly A r κ n = dmhapPoly A r (degLogScale κ) n := by
  rfl

/-- Point evaluation of the `n`-th real DMHAP `{}_{\mathbb{H}}\mathbb{A}^{[r]}_n(l;\kappa)`. -/
noncomputable def realDmhapEval (A : ℝ⟦X⟧) (r : ℕ) (κ : ℝ) (n : ℕ) (l : Fin r → ℝ) : ℝ :=
  dmhapEval A r (degLogScale κ) n l

theorem realDmhapEval_def (A : ℝ⟦X⟧) (r : ℕ) (κ : ℝ) (n : ℕ) (l : Fin r → ℝ) :
    realDmhapEval A r κ n l = dmhapEval A r (degLogScale κ) n l := by
  rfl

private theorem coeff_degHermiteFactor_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    (r : ℕ) (lam : R) (j : Fin r) (n : ℕ) :
    PowerSeries.coeff n (degHermiteFactor r lam j) =
      if ((j : ℕ) + 1) ∣ n then
        MvPolynomial.C (algebraMap ℚ R (((n / ((j : ℕ) + 1)).factorial : ℚ)⁻¹)) *
          (MvPolynomial.C lam * MvPolynomial.X j) ^ (n / ((j : ℕ) + 1))
      else 0 := by
  let d : ℕ := (j : ℕ) + 1
  have hd : 0 < d := Nat.succ_pos _
  let c : MvPolynomial (Fin r) R := MvPolynomial.C lam * MvPolynomial.X j
  have hsub : PowerSeries.HasSubst
      (PowerSeries.C c * (PowerSeries.X : (MvPolynomial (Fin r) R)⟦X⟧) ^ d) :=
    PowerSeries.HasSubst.mul_right (PowerSeries.HasSubst.X_pow hd.ne')
  rw [degHermiteFactor_def, PowerSeries.coeff_subst' hsub]
  have hfin : (∑ᶠ m : ℕ,
      PowerSeries.coeff m (PowerSeries.exp (MvPolynomial (Fin r) R)) •
        PowerSeries.coeff n
          ((PowerSeries.C c * (PowerSeries.X : (MvPolynomial (Fin r) R)⟦X⟧) ^ d) ^ m)) =
      ∑ m ∈ range (n + 1),
        PowerSeries.coeff m (PowerSeries.exp (MvPolynomial (Fin r) R)) •
          PowerSeries.coeff n
            ((PowerSeries.C c * (PowerSeries.X : (MvPolynomial (Fin r) R)⟦X⟧) ^ d) ^ m) := by
    refine finsum_eq_sum_of_support_subset _ fun m hm ↦ ?_
    rw [Function.mem_support] at hm
    rw [Finset.mem_coe, mem_range, Nat.lt_succ_iff]
    by_contra hlt
    push Not at hlt
    have hord : PowerSeries.coeff n
        ((PowerSeries.C c * (PowerSeries.X : (MvPolynomial (Fin r) R)⟦X⟧) ^ d) ^ m) = 0 := by
      rw [mul_pow, ← pow_mul, ← map_pow PowerSeries.C c m, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X_pow]
      have hne : n ≠ d * m := by
        have : d * m ≥ 1 * (n + 1) := Nat.mul_le_mul hd hlt
        omega
      rw [ite_eq_right (fun h ↦ absurd h hne), mul_zero]
    rw [hord] at hm
    exact hm (smul_zero _)
  have hterm_eq : ∀ m : ℕ,
      PowerSeries.coeff m (PowerSeries.exp (MvPolynomial (Fin r) R)) •
        PowerSeries.coeff n
          ((PowerSeries.C c * (PowerSeries.X : (MvPolynomial (Fin r) R)⟦X⟧) ^ d) ^ m) =
        algebraMap ℚ (MvPolynomial (Fin r) R) ((m.factorial : ℚ)⁻¹) *
          (c ^ m * if n = d * m then (1 : MvPolynomial (Fin r) R) else 0) := by
    intro m
    rw [mul_pow, ← pow_mul, ← map_pow PowerSeries.C c m, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow, coeff_exp, smul_eq_mul, one_div]
  rw [hfin, Finset.sum_congr rfl fun m _ ↦ hterm_eq m]
  by_cases hdvd : d ∣ n
  · rcases hdvd with ⟨q, rfl⟩
    have hdvd' : d ∣ d * q := dvd_mul_right d q
    dsimp only [d, c]
    split_ifs with hdvd''
    · rw [Nat.mul_div_cancel_left q hd]
      have huniq : ∀ m ∈ range (d * q + 1),
          (algebraMap ℚ (MvPolynomial (Fin r) R) ((m.factorial : ℚ)⁻¹) *
            ((MvPolynomial.C lam * MvPolynomial.X j) ^ m *
              if d * q = d * m then (1 : MvPolynomial (Fin r) R) else 0)) =
          if m = q then
            MvPolynomial.C (algebraMap ℚ R ((q.factorial : ℚ)⁻¹)) *
              (MvPolynomial.C lam * MvPolynomial.X j) ^ q
          else 0 := by
        intro m _
        have heq : d * q = d * m ↔ m = q := by
          rw [mul_right_inj' hd.ne', eq_comm]
        split_ifs with h1 h2 h2
        · subst h2
          rw [IsScalarTower.algebraMap_eq ℚ R (MvPolynomial (Fin r) R), RingHom.comp_apply,
            MvPolynomial.C_eq_algebraMap]
          ring
        · exact absurd (heq.mp h1) h2
        · exact absurd (heq.mpr h2) h1
        · ring
      rw [sum_congr rfl huniq, sum_ite_eq' (range (d * q + 1)) q]
      have hqmem : q ∈ range (d * q + 1) := by
        rw [mem_range]
        have : q ≤ d * q := Nat.le_mul_of_pos_left q hd
        omega
      split_ifs
      rfl
    · exact absurd hdvd' hdvd''
  · rw [ite_eq_right (fun h ↦ absurd h hdvd)]
    refine sum_eq_zero fun m _ ↦ ?_
    have hne : n ≠ d * m := fun h ↦ hdvd ⟨m, h⟩
    rw [ite_eq_right (fun h ↦ absurd h hne), mul_zero, mul_zero]

private theorem hasSum_eval_degHermiteFactor {r : ℕ} (κ : ℝ) (l : Fin r → ℝ)
    (j : Fin r) (ξ : ℝ) :
    HasSum
      (fun n : ℕ ↦
        MvPolynomial.eval l (PowerSeries.coeff n (degHermiteFactor r (degLogScale κ) j)) *
          ξ ^ n)
      (Real.exp (degLogScale κ * l j * ξ ^ ((j : ℕ) + 1))) ∧
    Summable
      (fun n : ℕ ↦
        ‖MvPolynomial.eval l (PowerSeries.coeff n (degHermiteFactor r (degLogScale κ) j)) *
          ξ ^ n‖) := by
  let d : ℕ := (j : ℕ) + 1
  have hd : 0 < d := Nat.succ_pos _
  let a : ℝ := degLogScale κ * l j
  have hcoeff : ∀ n : ℕ,
      MvPolynomial.eval l (PowerSeries.coeff n (degHermiteFactor r (degLogScale κ) j)) =
        if d ∣ n then a ^ (n / d) / ((n / d).factorial : ℝ) else 0 := by
    intro n
    rw [coeff_degHermiteFactor_eq]
    dsimp only [d, a]
    split_ifs with hdvd
    · rw [map_mul, map_pow, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_C, MvPolynomial.eval_X]
      have hq : algebraMap ℚ ℝ (((n / ((j : ℕ) + 1)).factorial : ℚ)⁻¹) =
          (((n / ((j : ℕ) + 1)).factorial : ℝ)⁻¹) := by simp
      rw [hq, mul_pow, div_eq_mul_inv]
      ring
    · rw [map_zero]
  have hexp : HasSum (fun q : ℕ ↦ (a * ξ ^ d) ^ q / (q.factorial : ℝ)) (Real.exp (a * ξ ^ d)) := by
    simpa [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div] using
      (NormedSpace.expSeries_div_hasSum_exp (a * ξ ^ d))
  have hexp_norm : Summable (fun q : ℕ ↦ ‖(a * ξ ^ d) ^ q / (q.factorial : ℝ)‖) := by
    have hexp2 : HasSum (fun q : ℕ ↦ (|a * ξ ^ d|) ^ q / (q.factorial : ℝ))
        (Real.exp (|a * ξ ^ d|)) := by
      simpa [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div] using
        (NormedSpace.expSeries_div_hasSum_exp (|a * ξ ^ d|))
    refine hexp2.summable.congr fun q ↦ ?_
    simp [Real.norm_eq_abs, abs_pow]
  have hinj : Function.Injective (fun q : ℕ ↦ d * q) := mul_right_injective₀ hd.ne'
  have hsupp : ∀ n ∉ Set.range (fun q : ℕ ↦ d * q),
      MvPolynomial.eval l
        (PowerSeries.coeff n (degHermiteFactor r (degLogScale κ) j)) * ξ ^ n = 0 := by
    intro n hn
    rw [hcoeff n]
    split_ifs with hdvd
    · obtain ⟨q, rfl⟩ := hdvd
      exact absurd ⟨q, rfl⟩ hn
    · simp
  refine ⟨?_, ?_⟩
  · rw [← hinj.hasSum_iff hsupp]
    refine hexp.congr_fun fun q ↦ ?_
    have hdvd : d ∣ d * q := dvd_mul_right d q
    simp only [Function.comp_apply, hcoeff (d * q), hdvd, ↓reduceIte,
      Nat.mul_div_cancel_left q hd, pow_mul, mul_pow]
    ring
  · rw [← hinj.summable_iff (fun n hn ↦ by simp [hsupp n hn])]
    refine hexp_norm.congr fun q ↦ ?_
    have hdvd : d ∣ d * q := dvd_mul_right d q
    simp only [Function.comp_apply, hcoeff (d * q), hdvd, ↓reduceIte,
      Nat.mul_div_cancel_left q hd, pow_mul, mul_pow]
    congr 1
    ring

private theorem hasSum_eval_degHermiteGenSeries {r : ℕ} (κ : ℝ) (l : Fin r → ℝ) (ξ : ℝ) :
    HasSum
      (fun n : ℕ ↦
        MvPolynomial.eval l (PowerSeries.coeff n (degHermiteGenSeries r (degLogScale κ))) *
          ξ ^ n)
      (∏ j : Fin r, Real.exp (degLogScale κ * l j * ξ ^ ((j : ℕ) + 1))) ∧
    Summable
      (fun n : ℕ ↦
        ‖MvPolynomial.eval l (PowerSeries.coeff n (degHermiteGenSeries r (degLogScale κ))) *
          ξ ^ n‖) := by
  induction r with
  | zero =>
    simp only [degHermiteGenSeries_def, univ_eq_empty, prod_empty, PowerSeries.coeff_one]
    have h0 : ∀ n : ℕ, MvPolynomial.eval l (if n = 0 then (1 : MvPolynomial (Fin 0) ℝ) else 0) *
        ξ ^ n = if n = 0 then (1 : ℝ) else 0 := by
      intro n
      split_ifs with hn <;> simp [hn]
    simp only [h0]
    refine ⟨hasSum_ite_eq 0 1, ?_⟩
    have h0n : ∀ n : ℕ, ‖if n = 0 then (1 : ℝ) else 0‖ = if n = 0 then (1 : ℝ) else 0 := by
      intro n
      split_ifs <;> simp
    simp only [h0n]
    exact (hasSum_ite_eq 0 (1 : ℝ)).summable
  | succ r ih =>
    let l' : Fin r → ℝ := fun j ↦ l j.castSucc
    have hfactor : ∀ (j : Fin r) (m : ℕ),
        PowerSeries.coeff m (degHermiteFactor (r + 1) (degLogScale κ) j.castSucc) =
          MvPolynomial.rename Fin.castSucc
            (PowerSeries.coeff m (degHermiteFactor r (degLogScale κ) j)) := by
      intro j m
      simp only [coeff_degHermiteFactor_eq, Fin.val_castSucc]
      split_ifs with hdvd
      · simp [map_mul, map_pow, MvPolynomial.rename_X]
      · simp
    have hmapProd : (∏ j : Fin r, degHermiteFactor (r + 1) (degLogScale κ) j.castSucc) =
        PowerSeries.map (MvPolynomial.rename Fin.castSucc).toRingHom
          (degHermiteGenSeries r (degLogScale κ)) := by
      rw [degHermiteGenSeries_def, map_prod]
      refine prod_congr rfl fun j _ ↦ ?_
      refine PowerSeries.ext fun m ↦ ?_
      rw [PowerSeries.coeff_map]
      exact hfactor j m
    have hprod : degHermiteGenSeries (r + 1) (degLogScale κ) =
        (∏ j : Fin r, degHermiteFactor (r + 1) (degLogScale κ) j.castSucc) *
          degHermiteFactor (r + 1) (degLogScale κ) (Fin.last r) := by
      rw [degHermiteGenSeries_def, Fin.prod_univ_castSucc]
    obtain ⟨hlast, hlast_norm⟩ := hasSum_eval_degHermiteFactor (r := r + 1) κ l (Fin.last r) ξ
    obtain ⟨hprev_ih, hprev_norm_ih⟩ := ih l'
    have hprev_eq : ∀ n : ℕ,
        MvPolynomial.eval l (PowerSeries.coeff n
          (∏ j : Fin r, degHermiteFactor (r + 1) (degLogScale κ) j.castSucc)) * ξ ^ n =
          MvPolynomial.eval l' (PowerSeries.coeff n (degHermiteGenSeries r (degLogScale κ))) *
            ξ ^ n := by
      intro n
      rw [hmapProd, PowerSeries.coeff_map]
      change MvPolynomial.eval l
        (MvPolynomial.rename Fin.castSucc
          (PowerSeries.coeff n (degHermiteGenSeries r (degLogScale κ)))) * ξ ^ n = _
      rw [MvPolynomial.eval_rename]
      rfl
    have hprev : HasSum
        (fun n : ℕ ↦
          MvPolynomial.eval l (PowerSeries.coeff n
            (∏ j : Fin r, degHermiteFactor (r + 1) (degLogScale κ) j.castSucc)) * ξ ^ n)
        (∏ j : Fin r, Real.exp (degLogScale κ * l j.castSucc * ξ ^ ((j : ℕ) + 1))) := by
      simp only [hprev_eq]
      exact hprev_ih
    have hprev_norm : Summable
        (fun n : ℕ ↦
          ‖MvPolynomial.eval l (PowerSeries.coeff n
            (∏ j : Fin r, degHermiteFactor (r + 1) (degLogScale κ) j.castSucc)) * ξ ^ n‖) := by
      simp only [hprev_eq]
      exact hprev_norm_ih
    have hcauchy := hasSum_sum_range_mul_of_summable_norm hprev_norm hlast_norm
    rw [hprev.tsum_eq, hlast.tsum_eq] at hcauchy
    have hterm : ∀ n : ℕ,
        MvPolynomial.eval l
            (PowerSeries.coeff n (degHermiteGenSeries (r + 1) (degLogScale κ))) * ξ ^ n =
          ∑ k ∈ range (n + 1),
            (MvPolynomial.eval l (PowerSeries.coeff k
              (∏ j : Fin r, degHermiteFactor (r + 1) (degLogScale κ) j.castSucc)) * ξ ^ k) *
            (MvPolynomial.eval l (PowerSeries.coeff (n - k)
              (degHermiteFactor (r + 1) (degLogScale κ) (Fin.last r))) * ξ ^ (n - k)) := by
      intro n
      rw [hprod, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_sum, sum_mul]
      refine sum_congr rfl fun k hk ↦ ?_
      have hle : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
      rw [map_mul, ← pow_sub_mul_pow ξ hle]
      ring
    refine ⟨?_, ?_⟩
    · rw [Fin.prod_univ_castSucc]
      exact hcauchy.congr_fun fun n ↦ hterm n
    · exact (summable_norm_sum_mul_range_of_summable_norm hprev_norm hlast_norm).congr fun n ↦
        congrArg norm (hterm n).symm

/-- Theorem 2.1 (`\label{2.4}`, analytic exponential generating function over `\mathbb{R}`):
whenever `A(\xi) = \sum_{k=0}^\infty \mathbb{A}_k \frac{\xi^k}{k!}` converges absolutely to
`f(\xi)`, the series
`\sum_{n=0}^\infty {}_{\mathbb{H}}\mathbb{A}^{[r]}_n(l;\kappa) \frac{\xi^n}{n!}`
converges to `f(\xi) \prod_{j=1}^r (1 + \kappa)^{l_j \xi^j / \kappa}` for `-1 < \kappa`,
`\kappa \ne 0`. -/
theorem hasSum_realDmhapEval {A : ℝ⟦X⟧} {r : ℕ} {κ : ℝ} (hκ : -1 < κ) (hκ0 : κ ≠ 0)
    (l : Fin r → ℝ) {ξ fξ : ℝ}
    (hA : HasSum (fun k : ℕ ↦ appellCoeff A k * ξ ^ k / (k.factorial : ℝ)) fξ)
    (hA_norm : Summable (fun k : ℕ ↦ ‖appellCoeff A k * ξ ^ k / (k.factorial : ℝ)‖)) :
    HasSum (fun n : ℕ ↦ realDmhapEval A r κ n l * ξ ^ n / (n.factorial : ℝ))
      (fξ * ∏ j : Fin r, (1 + κ) ^ (l j * ξ ^ ((j : ℕ) + 1) / κ)) := by
  obtain ⟨hB, hB_norm⟩ := hasSum_eval_degHermiteGenSeries κ l ξ
  have hcauchy := hasSum_sum_range_mul_of_summable_norm hA_norm hB_norm
  rw [hA.tsum_eq, hB.tsum_eq] at hcauchy
  have hprod : (∏ j : Fin r, Real.exp (degLogScale κ * l j * ξ ^ ((j : ℕ) + 1))) =
      ∏ j : Fin r, (1 + κ) ^ (l j * ξ ^ ((j : ℕ) + 1) / κ) := by
    refine prod_congr rfl fun j _ ↦ ?_
    rw [mul_assoc, exp_degLogScale_mul_eq_rpow hκ hκ0]
  rw [hprod] at hcauchy
  have hterm : ∀ n : ℕ, realDmhapEval A r κ n l * ξ ^ n / (n.factorial : ℝ) =
      ∑ k ∈ range (n + 1),
        (appellCoeff A k * ξ ^ k / (k.factorial : ℝ)) *
        (MvPolynomial.eval l (PowerSeries.coeff (n - k)
          (degHermiteGenSeries r (degLogScale κ))) * ξ ^ (n - k)) := by
    intro n
    rw [realDmhapEval_def, dmhapEval_def, dmhapPoly_def, dmhapGenSeries_def, map_mul,
      PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_sum, Finset.mul_sum,
      sum_mul, div_eq_mul_inv, Finset.sum_mul]
    refine sum_congr rfl fun k hk ↦ ?_
    have hle : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hfact0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hq : algebraMap ℚ ℝ ((k.factorial : ℚ)⁻¹) = ((k.factorial : ℝ)⁻¹) := by simp
    dsimp only
    rw [map_mul, map_natCast, PowerSeries.coeff_map, coeff_eq_inv_factorial_mul_appellCoeff A k,
      MvPolynomial.eval_C, hq, ← pow_sub_mul_pow ξ hle]
    field_simp
  exact hcauchy.congr_fun fun n ↦ hterm n

end RealDMHAP

end Papers.arxiv_2412_18612
