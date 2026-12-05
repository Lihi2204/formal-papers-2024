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

public import Papers.arxiv_2412_18612.Defs
public import Mathlib.NumberTheory.BernoulliPolynomials
public import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial
public import PaperLib.NumberTheory.BernoulliPolynomial.Genocchi

import PaperLib.NumberTheory.BernoulliPolynomial.GeneratingKernel
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Fin.VecNotation

/-!
# Applications of Degenerate Multidimensional Hermite-Appell Polynomials

This module formalizes the low-dimensional degenerate Hermite specializations from Section 1 and
the Appell family applications from Section 4 of `arXiv:2412.18612v1`:

1. **Two- and three-variable degenerate Hermite polynomials** (`\mathcal{J}_n(l_1, l_2; \kappa)`
   and `\mathcal{F}_n(l_1, l_2, l_3; \kappa)`), together with their analytic exponential generating
   functions (eqs. `(2)` and `(3)`).
2. **Table 1 Appell family members** (Bernoulli, Euler, and Genocchi polynomials and numbers),
   identifying their Appell coefficients, polynomials, formal generating relations, and analytic
   exponential generating functions on canonical `Mathlib` and `PaperLib` carriers.
3. **Multidimensional degenerate Hermite-based Bernoulli, Euler, and Genocchi polynomials**
   (`{}_{\mathbb{H}}\mathbb{B}^{[r]}_n`, `{}_{\mathbb{H}}\mathbb{E}^{[r]}_n`, and
   `{}_{\mathbb{H}}\mathbb{G}^{[r]}_n`), establishing their formal and analytic generating
   functions, explicit binomial-convolution formulas, and low-degree concrete evaluations.

## Main declarations

* `Papers.«arxiv-2412.18612».degHermite2VarPoly` and
  `Papers.«arxiv-2412.18612».degHermite3VarPoly`: two- and three-variable degenerate Hermite
  polynomials `\mathcal{J}_n` and `\mathcal{F}_n`, with generating functions
  `hasSum_eval_degHermite2VarPoly` and `hasSum_eval_degHermite3VarPoly`.
* `Papers.«arxiv-2412.18612».eulerGenSeries`: formal exponential generating series
  `2 / (e^X + 1)` of the Euler polynomials.
* `Papers.«arxiv-2412.18612».degHermiteBernoulliPoly`,
  `Papers.«arxiv-2412.18612».degHermiteEulerPoly`, and
  `Papers.«arxiv-2412.18612».degHermiteGenocchiPoly` (and their real point evaluations
  `realDegHermiteBernoulliEval`, `realDegHermiteEulerEval`, `realDegHermiteGenocchiEval`):
  multidimensional degenerate Hermite-based Bernoulli, Euler, and Genocchi polynomials.

## Source correspondence

* `articlee.tex` (`arXiv:2412.18612v1`), Section 1 Eqs. (10)–(11), and Section 4 Table 1 and
  Eqs. (52)–(54).
-/

public section

namespace Papers.arxiv_2412_18612

open Finset MvPolynomial PowerSeries
open scoped Topology

/-! ### Low-Dimensional Degenerate Hermite Specializations (Section 1, eqs. (2)–(3)) -/

section LowDimHermite

/-- Two-variable degenerate Hermite polynomial `\mathcal{J}_n(l_1, l_2; \kappa)`
(Section 1, eq. `(2)`). -/
noncomputable def degHermite2VarPoly (κ : ℝ) (n : ℕ) : MvPolynomial (Fin 2) ℝ :=
  degHermitePoly 2 (degLogScale κ) n

theorem degHermite2VarPoly_def (κ : ℝ) (n : ℕ) :
    degHermite2VarPoly κ n = degHermitePoly 2 (degLogScale κ) n := by
  rfl

theorem degHermite2VarPoly_eq_realDmhapPoly_one (κ : ℝ) (n : ℕ) :
    degHermite2VarPoly κ n = realDmhapPoly 1 2 κ n := by
  rw [degHermite2VarPoly_def, degHermitePoly_def, realDmhapPoly_def, dmhapPoly_def,
    dmhapGenSeries_def, map_one, one_mul]

/-- Analytic exponential generating function of the two-variable degenerate Hermite polynomials
`\mathcal{J}_n(l_1, l_2; \kappa)` for `-1 < \kappa`, `\kappa \ne 0` (Section 1, eq. `(2)`). -/
theorem hasSum_eval_degHermite2VarPoly {κ : ℝ} (hκ : -1 < κ) (hκ0 : κ ≠ 0)
    (l₁ l₂ ξ : ℝ) :
    HasSum
      (fun n : ℕ ↦
        MvPolynomial.eval ![l₁, l₂] (degHermite2VarPoly κ n) * ξ ^ n / (n.factorial : ℝ))
      ((1 + κ) ^ (ξ * ((l₁ + l₂ * ξ) / κ))) := by
  have h1 : ∀ k : ℕ, appellCoeff (1 : ℝ⟦X⟧) k * ξ ^ k / (k.factorial : ℝ) =
      if k = 0 then (1 : ℝ) else 0 := by
    intro k
    rw [appellCoeff_def, PowerSeries.coeff_one]
    split_ifs with hk
    · subst hk; simp
    · simp
  have hA : HasSum (fun k : ℕ ↦ appellCoeff (1 : ℝ⟦X⟧) k * ξ ^ k / (k.factorial : ℝ)) 1 := by
    simp only [h1]
    exact hasSum_ite_eq 0 (1 : ℝ)
  have hA_norm : Summable
      (fun k : ℕ ↦ ‖appellCoeff (1 : ℝ⟦X⟧) k * ξ ^ k / (k.factorial : ℝ)‖) := by
    have hnorm : ∀ k : ℕ, ‖appellCoeff (1 : ℝ⟦X⟧) k * ξ ^ k / (k.factorial : ℝ)‖ =
        if k = 0 then (1 : ℝ) else 0 := by
      intro k
      rw [h1 k]
      split_ifs <;> simp
    simp only [hnorm]
    exact (hasSum_ite_eq 0 (1 : ℝ)).summable
  have hmain := hasSum_realDmhapEval (A := 1) (r := 2) hκ hκ0 ![l₁, l₂] hA hA_norm
  have hlhs : ∀ n : ℕ, realDmhapEval (1 : ℝ⟦X⟧) 2 κ n ![l₁, l₂] * ξ ^ n / (n.factorial : ℝ) =
      MvPolynomial.eval ![l₁, l₂] (degHermite2VarPoly κ n) * ξ ^ n / (n.factorial : ℝ) := by
    intro n
    rw [realDmhapEval_def, dmhapEval_def, ← realDmhapPoly_def,
      ← degHermite2VarPoly_eq_realDmhapPoly_one]
  simp only [hlhs] at hmain
  have hrhs : (1 : ℝ) * ∏ j : Fin 2, (1 + κ) ^ (![l₁, l₂] j * ξ ^ ((j : ℕ) + 1) / κ) =
      (1 + κ) ^ (ξ * ((l₁ + l₂ * ξ) / κ)) := by
    rw [one_mul, Fin.prod_univ_two, ← Real.rpow_add (by linarith)]
    change (1 + κ) ^ (l₁ * ξ ^ 1 / κ + l₂ * ξ ^ 2 / κ) = (1 + κ) ^ (ξ * ((l₁ + l₂ * ξ) / κ))
    congr 1
    ring
  rwa [hrhs] at hmain

/-- Three-variable degenerate Hermite polynomial `\mathcal{F}_n(l_1, l_2, l_3; \kappa)`
(Section 1, eq. `(3)`). -/
noncomputable def degHermite3VarPoly (κ : ℝ) (n : ℕ) : MvPolynomial (Fin 3) ℝ :=
  degHermitePoly 3 (degLogScale κ) n

theorem degHermite3VarPoly_def (κ : ℝ) (n : ℕ) :
    degHermite3VarPoly κ n = degHermitePoly 3 (degLogScale κ) n := by
  rfl

theorem degHermite3VarPoly_eq_realDmhapPoly_one (κ : ℝ) (n : ℕ) :
    degHermite3VarPoly κ n = realDmhapPoly 1 3 κ n := by
  rw [degHermite3VarPoly_def, degHermitePoly_def, realDmhapPoly_def, dmhapPoly_def,
    dmhapGenSeries_def, map_one, one_mul]

/-- Analytic exponential generating function of the three-variable degenerate Hermite polynomials
`\mathcal{F}_n(l_1, l_2, l_3; \kappa)` for `-1 < \kappa`, `\kappa \ne 0` (Section 1, eq. `(3)`). -/
theorem hasSum_eval_degHermite3VarPoly {κ : ℝ} (hκ : -1 < κ) (hκ0 : κ ≠ 0)
    (l₁ l₂ l₃ ξ : ℝ) :
    HasSum
      (fun n : ℕ ↦
        MvPolynomial.eval ![l₁, l₂, l₃] (degHermite3VarPoly κ n) * ξ ^ n / (n.factorial : ℝ))
      ((1 + κ) ^ (ξ * ((l₁ + l₂ * ξ + l₃ * ξ ^ 2) / κ))) := by
  have h1 : ∀ k : ℕ, appellCoeff (1 : ℝ⟦X⟧) k * ξ ^ k / (k.factorial : ℝ) =
      if k = 0 then (1 : ℝ) else 0 := by
    intro k
    rw [appellCoeff_def, PowerSeries.coeff_one]
    split_ifs with hk
    · subst hk; simp
    · simp
  have hA : HasSum (fun k : ℕ ↦ appellCoeff (1 : ℝ⟦X⟧) k * ξ ^ k / (k.factorial : ℝ)) 1 := by
    simp only [h1]
    exact hasSum_ite_eq 0 (1 : ℝ)
  have hA_norm : Summable
      (fun k : ℕ ↦ ‖appellCoeff (1 : ℝ⟦X⟧) k * ξ ^ k / (k.factorial : ℝ)‖) := by
    have hnorm : ∀ k : ℕ, ‖appellCoeff (1 : ℝ⟦X⟧) k * ξ ^ k / (k.factorial : ℝ)‖ =
        if k = 0 then (1 : ℝ) else 0 := by
      intro k
      rw [h1 k]
      split_ifs <;> simp
    simp only [hnorm]
    exact (hasSum_ite_eq 0 (1 : ℝ)).summable
  have hmain := hasSum_realDmhapEval (A := 1) (r := 3) hκ hκ0 ![l₁, l₂, l₃] hA hA_norm
  have hlhs : ∀ n : ℕ,
      realDmhapEval (1 : ℝ⟦X⟧) 3 κ n ![l₁, l₂, l₃] * ξ ^ n / (n.factorial : ℝ) =
        MvPolynomial.eval ![l₁, l₂, l₃] (degHermite3VarPoly κ n) * ξ ^ n / (n.factorial : ℝ) := by
    intro n
    rw [realDmhapEval_def, dmhapEval_def, ← realDmhapPoly_def,
      ← degHermite3VarPoly_eq_realDmhapPoly_one]
  simp only [hlhs] at hmain
  have hrhs : (1 : ℝ) * ∏ j : Fin 3, (1 + κ) ^ (![l₁, l₂, l₃] j * ξ ^ ((j : ℕ) + 1) / κ) =
      (1 + κ) ^ (ξ * ((l₁ + l₂ * ξ + l₃ * ξ ^ 2) / κ)) := by
    rw [one_mul, Fin.prod_univ_three, ← Real.rpow_add (by linarith),
      ← Real.rpow_add (by linarith)]
    change (1 + κ) ^ (l₁ * ξ ^ 1 / κ + l₂ * ξ ^ 2 / κ + l₃ * ξ ^ 3 / κ) =
      (1 + κ) ^ (ξ * ((l₁ + l₂ * ξ + l₃ * ξ ^ 2) / κ))
    congr 1
    ring
  rwa [hrhs] at hmain

end LowDimHermite

/-! ### Classical Appell Family Members (Section 4, Table 1) -/

section TableOneAppell

private theorem natCast_factorial_mul_inv (R : Type*) [CommRing R] [Algebra ℚ R] (k : ℕ) :
    (k.factorial : R) * algebraMap ℚ R ((k.factorial : ℚ)⁻¹) = 1 := by
  have hq : (k.factorial : ℚ) * ((k.factorial : ℚ)⁻¹) = 1 :=
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  calc
    (k.factorial : R) * algebraMap ℚ R ((k.factorial : ℚ)⁻¹)
        = algebraMap ℚ R ((k.factorial : ℚ) * ((k.factorial : ℚ)⁻¹)) := by simp
    _ = 1 := by rw [hq, map_one]

/-- Table 1, Row II: formal exponential generating series `2 / (e^X + 1)` of the Euler
polynomials. -/
noncomputable def eulerGenSeries (R : Type*) [CommRing R] [Algebra ℚ R] : R⟦X⟧ :=
  PowerSeries.mk fun k ↦ algebraMap ℚ R ((Polynomial.euler k).eval 0 / (k.factorial : ℚ))

theorem eulerGenSeries_def (R : Type*) [CommRing R] [Algebra ℚ R] :
    eulerGenSeries R =
      PowerSeries.mk fun k ↦ algebraMap ℚ R ((Polynomial.euler k).eval 0 / (k.factorial : ℚ)) := by
  rfl

section Algebraic

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Table 1, Row I: the `k`-th Appell coefficient of `bernoulliPowerSeries R` is the `k`-th
Bernoulli number `_root_.bernoulli k`. -/
theorem appellCoeff_bernoulliPowerSeries (k : ℕ) :
    appellCoeff (bernoulliPowerSeries R) k = algebraMap ℚ R (_root_.bernoulli k) := by
  rw [appellCoeff_def]
  have hcoeff : PowerSeries.coeff k (bernoulliPowerSeries R) =
      algebraMap ℚ R (_root_.bernoulli k / (k.factorial : ℚ)) := by
    simp [bernoulliPowerSeries]
  rw [hcoeff, div_eq_mul_inv, map_mul, mul_comm (algebraMap ℚ R (_root_.bernoulli k)), ← mul_assoc,
    natCast_factorial_mul_inv, one_mul]

/-- Table 1, Row I: the `n`-th Appell polynomial of `bernoulliPowerSeries R` is the canonical
Bernoulli polynomial `Polynomial.bernoulli n`. -/
theorem appellPoly_bernoulliPowerSeries (n : ℕ) :
    appellPoly (bernoulliPowerSeries R) n = (Polynomial.bernoulli n).map (algebraMap ℚ R) := by
  rw [appellPoly_def, Polynomial.bernoulli_def, Polynomial.map_sum, ← Finset.sum_range_reflect]
  refine sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [Nat.add_sub_cancel n 1, appellCoeff_bernoulliPowerSeries, Polynomial.map_monomial,
    ← Polynomial.C_mul_X_pow_eq_monomial, Nat.sub_sub_self hle, Nat.choose_symm hle,
    mul_comm (_root_.bernoulli (n - k))]
  simp only [map_mul, map_natCast, Polynomial.C_eq_algebraMap]

/-- Table 1, Row II: the `k`-th Appell coefficient of `eulerGenSeries R` is
`(Polynomial.euler k).eval 0`. -/
theorem appellCoeff_eulerGenSeries (k : ℕ) :
    appellCoeff (eulerGenSeries R) k = algebraMap ℚ R ((Polynomial.euler k).eval 0) := by
  rw [appellCoeff_def, eulerGenSeries_def, coeff_mk, div_eq_mul_inv, map_mul,
    mul_comm (algebraMap ℚ R ((Polynomial.euler k).eval 0)), ← mul_assoc,
    natCast_factorial_mul_inv, one_mul]

/-- Table 1, Row II: the `n`-th Appell polynomial of `eulerGenSeries R` is the Euler polynomial
`Polynomial.euler n`. -/
theorem appellPoly_eulerGenSeries (n : ℕ) :
    appellPoly (eulerGenSeries R) n = (Polynomial.euler n).map (algebraMap ℚ R) := by
  have hadd := Polynomial.aeval_euler_add (R := Polynomial R) n 0 Polynomial.X
  rw [zero_add] at hadd
  have hmap : Polynomial.aeval Polynomial.X (Polynomial.euler n) =
      (Polynomial.euler n).map (algebraMap ℚ R) :=
    congrArg (fun g : ℚ →+* Polynomial R ↦ Polynomial.eval₂ g Polynomial.X (Polynomial.euler n))
      (RingHom.ext fun q ↦ IsScalarTower.algebraMap_apply ℚ R (Polynomial R) q)
  rw [← hmap, hadd, appellPoly_def]
  refine sum_congr rfl fun k _ ↦ ?_
  have hev : Polynomial.aeval (0 : Polynomial R) (Polynomial.euler k) =
      Polynomial.C (algebraMap ℚ R ((Polynomial.euler k).eval 0)) := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero,
      IsScalarTower.algebraMap_apply ℚ R (Polynomial R), Polynomial.C_eq_algebraMap]
  rw [hev, appellCoeff_eulerGenSeries, map_mul, Polynomial.C_eq_algebraMap, map_natCast]

/-- Table 1, Row II: formal functional identity `(e^X + 1) \cdot \mathrm{eulerGenSeries}(X) = 2`. -/
theorem exp_add_one_mul_eulerGenSeries :
    (PowerSeries.exp R + 1) * eulerGenSeries R = 2 := by
  ext n
  change PowerSeries.coeff n ((PowerSeries.exp R + 1) * eulerGenSeries R) =
    PowerSeries.coeff n (PowerSeries.C 2)
  rw [add_mul, one_mul, map_add, PowerSeries.coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ PowerSeries.coeff a (PowerSeries.exp R) * PowerSeries.coeff b (eulerGenSeries R)),
    ← Finset.sum_range_reflect]
  have hrefl : (∑ k ∈ range (n + 1),
      PowerSeries.coeff (n + 1 - 1 - k) (PowerSeries.exp R) *
        PowerSeries.coeff (n - (n + 1 - 1 - k)) (eulerGenSeries R)) =
      ∑ k ∈ range (n + 1),
        PowerSeries.coeff (n - k) (PowerSeries.exp R) *
          PowerSeries.coeff k (eulerGenSeries R) := by
    refine sum_congr rfl fun k hk ↦ ?_
    have hle : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [Nat.add_sub_cancel n 1, Nat.sub_sub_self hle]
  rw [hrefl, eulerGenSeries_def, coeff_mk]
  have hrel : (∑ k ∈ range (n + 1),
      (n.choose k : ℚ) * (Polynomial.euler k).eval 0) + (Polynomial.euler n).eval 0 =
      if n = 0 then (2 : ℚ) else 0 := by
    have h1 := congrArg (Polynomial.eval 0) (Polynomial.euler_comp_X_add_one_add n)
    have h2 := congrArg (Polynomial.eval 0) (Polynomial.euler_comp_X_add_C n 1)
    rw [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one, zero_add] at h1
    rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      zero_add] at h2
    have h2' : (Polynomial.euler n).eval 1 =
        ∑ k ∈ range (n + 1), (n.choose k : ℚ) * (Polynomial.euler k).eval 0 := by
      rw [h2, ← Polynomial.coe_evalRingHom, map_sum]
      simp
    rw [← h2', h1, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow,
      Polynomial.eval_X]
    rcases n with _ | n <;> simp
  have hsum : (∑ k ∈ range (n + 1),
      PowerSeries.coeff (n - k) (PowerSeries.exp R) *
        PowerSeries.coeff k (PowerSeries.mk fun m ↦
          algebraMap ℚ R ((Polynomial.euler m).eval 0 / (m.factorial : ℚ)))) +
      algebraMap ℚ R ((Polynomial.euler n).eval 0 / (n.factorial : ℚ)) =
      algebraMap ℚ R (((∑ k ∈ range (n + 1),
        (n.choose k : ℚ) * (Polynomial.euler k).eval 0) +
        (Polynomial.euler n).eval 0) / (n.factorial : ℚ)) := by
    rw [add_div, map_add, sum_div, map_sum]
    congr 1
    refine sum_congr rfl fun k hk ↦ ?_
    have hle : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [coeff_exp, coeff_mk, ← map_mul]
    congr 1
    rw [Nat.choose_eq_factorial_div_factorial hle,
      Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial hle)
        (Nat.cast_ne_zero.mpr (mul_ne_zero (Nat.factorial_ne_zero k)
          (Nat.factorial_ne_zero (n - k))))]
    push_cast
    have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hnk0 : ((n - k).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
    field_simp
  rw [hsum, hrel, PowerSeries.coeff_C]
  rcases n with _ | n
  · simp [map_ofNat (algebraMap ℚ R)]
  · simp

/-- Table 1, Row II: relation `\mathfrak{E}_k = 2^k \mathfrak{E}_k(1/2)` between Euler numbers
and Euler polynomials. -/
theorem algebraMap_eulerNumber_eq (k : ℕ) :
    algebraMap ℚ R (eulerNumber k) =
      (2 : R) ^ k * Polynomial.aeval (algebraMap ℚ R (1 / 2 : ℚ)) (Polynomial.euler k) := by
  rw [eulerNumber_def, map_mul, map_pow, map_ofNat, Polynomial.aeval_def,
    Polynomial.eval_eq_sum_range, Polynomial.eval₂_eq_sum_range, map_sum]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, map_pow]

/-- Table 1, Row II, column 5: expansion of Euler polynomials around `1/2` in terms of Euler
numbers `\mathfrak{E}_m`. -/
theorem aeval_euler_eq_sum_eulerNumber (k : ℕ) (x : R) :
    Polynomial.aeval x (Polynomial.euler k) =
      ∑ m ∈ range (k + 1),
        (k.choose m : R) *
          (algebraMap ℚ R (eulerNumber m) * algebraMap ℚ R ((1 / 2 : ℚ) ^ m)) *
          (x - algebraMap ℚ R (1 / 2 : ℚ)) ^ (k - m) := by
  have hadd := Polynomial.aeval_euler_add k (algebraMap ℚ R (1 / 2 : ℚ))
    (x - algebraMap ℚ R (1 / 2 : ℚ))
  rw [add_sub_cancel] at hadd
  rw [hadd]
  refine sum_congr rfl fun m _ ↦ ?_
  have heul : algebraMap ℚ R (eulerNumber m) * algebraMap ℚ R ((1 / 2 : ℚ) ^ m) =
      Polynomial.aeval (algebraMap ℚ R (1 / 2 : ℚ)) (Polynomial.euler m) := by
    rw [algebraMap_eulerNumber_eq]
    calc
      (2 : R) ^ m * Polynomial.aeval (algebraMap ℚ R (1 / 2 : ℚ)) (Polynomial.euler m) *
          algebraMap ℚ R ((1 / 2 : ℚ) ^ m)
          = (algebraMap ℚ R ((2 : ℚ) ^ m) * algebraMap ℚ R ((1 / 2 : ℚ) ^ m)) *
              Polynomial.aeval (algebraMap ℚ R (1 / 2 : ℚ)) (Polynomial.euler m) := by
            simp only [map_pow, map_ofNat]
            ring
      _ = algebraMap ℚ R (((2 : ℚ) ^ m) * ((1 / 2 : ℚ) ^ m)) *
            Polynomial.aeval (algebraMap ℚ R (1 / 2 : ℚ)) (Polynomial.euler m) := by
          rw [← map_mul]
      _ = Polynomial.aeval (algebraMap ℚ R (1 / 2 : ℚ)) (Polynomial.euler m) := by
          have hq : ((2 : ℚ) ^ m) * ((1 / 2 : ℚ) ^ m) = 1 := by
            rw [← mul_pow]
            norm_num
          rw [hq, map_one, one_mul]
  rw [heul]

/-- Table 1, Row III: the `k`-th Appell coefficient of `PowerSeries.genocchi R` is the `k`-th
Genocchi number `genocchiNumber k`. -/
theorem appellCoeff_genocchi (k : ℕ) :
    appellCoeff (PowerSeries.genocchi R) k = algebraMap ℚ R (genocchiNumber k) := by
  rw [appellCoeff_def, PowerSeries.coeff_genocchi, div_eq_mul_inv, map_mul,
    mul_comm (algebraMap ℚ R (genocchiNumber k)), ← mul_assoc, natCast_factorial_mul_inv, one_mul]

/-- Table 1, Row III: the `n`-th Appell polynomial of `PowerSeries.genocchi R` is the Genocchi
polynomial `Polynomial.genocchi n`. -/
theorem appellPoly_genocchi (n : ℕ) :
    appellPoly (PowerSeries.genocchi R) n = (Polynomial.genocchi n).map (algebraMap ℚ R) := by
  rw [appellPoly_def, Polynomial.genocchi_def, Polynomial.map_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [appellCoeff_genocchi, Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial]
  simp only [map_mul, map_natCast, Polynomial.C_eq_algebraMap]

/-- Table 1, Row III: formal functional identity `(e^X + 1) \cdot \mathrm{genocchi}(X) = 2X`. -/
private theorem exp_add_one_mul_genocchi_series :
    (PowerSeries.exp R + 1) * PowerSeries.genocchi R = 2 • PowerSeries.X :=
  PowerSeries.exp_add_one_mul_genocchi R

end Algebraic

/-! #### Analytic Exponential Generating Functions over `ℝ` for Table 1 Families -/

/-- Analytic exponential generating function of Bernoulli numbers:
`\sum_{k=0}^\infty \mathcal{S}_k \frac{\xi^k}{k!} = \frac{\xi}{e^\xi - 1}` for
`|\xi| < 2\pi`, `\xi \ne 0` (Table 1, Row I). -/
theorem hasSum_bernoulli_mul_pow_div_factorial {ξ : ℝ} (hξ : |ξ| < 2 * Real.pi) (hξ0 : ξ ≠ 0) :
    HasSum (fun k : ℕ ↦ (_root_.bernoulli k : ℝ) * ξ ^ k / (k.factorial : ℝ))
      (ξ / (Real.exp ξ - 1)) := by
  have hz : ‖(ξ : ℂ)‖ < 2 * Real.pi := by simpa [Complex.norm_real, Real.norm_eq_abs] using hξ
  have hc := Bernoulli.hasSum_aeval_bernoulli_mul_pow_div_factorial (0 : ℂ) hz
  have hre := Complex.reCLM.hasSum hc
  have hterm : ∀ k : ℕ,
      Complex.reCLM (Polynomial.aeval (0 : ℂ) (Polynomial.bernoulli k) * (ξ : ℂ) ^ k /
        (k.factorial : ℂ)) = (_root_.bernoulli k : ℝ) * ξ ^ k / (k.factorial : ℝ) := by
    intro k
    have haev : Polynomial.aeval (0 : ℂ) (Polynomial.bernoulli k) = (_root_.bernoulli k : ℂ) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero,
        Polynomial.bernoulli_eval_zero]
      simp
    rw [haev]
    norm_cast
  simp only [hterm] at hre
  have hz0 : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ0
  rw [Bernoulli.bernoulliGenKernel_of_ne_zero (0 : ℂ) hz0] at hre
  have hker : Complex.reCLM ((ξ : ℂ) * Complex.exp (0 * (ξ : ℂ)) / (Complex.exp (ξ : ℂ) - 1)) =
      ξ / (Real.exp ξ - 1) := by
    rw [zero_mul, Complex.exp_zero, mul_one, ← Complex.ofReal_exp]
    norm_cast
  rwa [hker] at hre

theorem summable_norm_bernoulli_mul_pow_div_factorial {ξ : ℝ} (hξ : |ξ| < 2 * Real.pi) :
    Summable (fun k : ℕ ↦ ‖(_root_.bernoulli k : ℝ) * ξ ^ k / (k.factorial : ℝ)‖) := by
  have hz : ‖(ξ : ℂ)‖ < 2 * Real.pi := by simpa [Complex.norm_real, Real.norm_eq_abs] using hξ
  refine (Bernoulli.summable_norm_aeval_bernoulli_mul_pow_div_factorial (0 : ℂ) hz).congr fun k ↦ ?_
  have haev : Polynomial.aeval (0 : ℂ) (Polynomial.bernoulli k) = (_root_.bernoulli k : ℂ) := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.bernoulli_eval_zero]
    simp
  rw [haev]
  norm_cast

private theorem hasSum_bernoulli_mul_pow_div_factorial_ite {ξ : ℝ} (hξ : |ξ| < 2 * Real.pi) :
    HasSum (fun k : ℕ ↦ (_root_.bernoulli k : ℝ) * ξ ^ k / (k.factorial : ℝ))
      (if ξ = 0 then 1 else ξ / (Real.exp ξ - 1)) := by
  by_cases hξ0 : ξ = 0
  · subst hξ0
    simp only [↓reduceIte]
    have h0 : ∀ k : ℕ, (_root_.bernoulli k : ℝ) * (0 : ℝ) ^ k / (k.factorial : ℝ) =
        if k = 0 then (1 : ℝ) else 0 := by
      intro k
      rcases k with _ | k <;> simp
    simp only [h0]
    exact hasSum_ite_eq 0 (1 : ℝ)
  · rw [ite_eq_right (fun h ↦ absurd h hξ0)]
    exact hasSum_bernoulli_mul_pow_div_factorial hξ hξ0

/-- Analytic exponential generating function of Euler polynomial constant terms:
`\sum_{k=0}^\infty \mathfrak{E}_k(0) \frac{\xi^k}{k!} = \frac{2}{e^\xi + 1}` for
`|\xi| < \pi` (Table 1, Row II). -/
theorem hasSum_eval_zero_euler_mul_pow_div_factorial {ξ : ℝ} (hξ : |ξ| < Real.pi) :
    HasSum (fun k : ℕ ↦ (((Polynomial.euler k).eval 0 : ℚ) : ℝ) * ξ ^ k / (k.factorial : ℝ))
      (2 / (Real.exp ξ + 1)) := by
  by_cases hξ0 : ξ = 0
  · subst hξ0
    have h0 : ∀ k : ℕ,
        (((Polynomial.euler k).eval 0 : ℚ) : ℝ) * (0 : ℝ) ^ k / (k.factorial : ℝ) =
          if k = 0 then (1 : ℝ) else 0 := by
      intro k
      rcases k with _ | k <;> simp [Polynomial.euler_zero]
    simp only [h0, Real.exp_zero]
    convert hasSum_ite_eq 0 (1 : ℝ) using 1
    norm_num
  · have hξ1 : |ξ| < 2 * Real.pi := by linarith [Real.pi_pos]
    have hξ2 : |2 * ξ| < 2 * Real.pi := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hB0 : HasSum (fun i : ℕ ↦ (_root_.bernoulli i : ℝ) * ξ ^ i / (i.factorial : ℝ))
        ((ξ / (Real.exp ξ - 1) - (_root_.bernoulli 0 : ℝ) * ξ ^ 0 / ((0 : ℕ).factorial : ℝ)) +
          ∑ i ∈ range 1, (_root_.bernoulli i : ℝ) * ξ ^ i / (i.factorial : ℝ)) := by
      rw [Finset.sum_range_one, sub_add_cancel]
      exact hasSum_bernoulli_mul_pow_div_factorial hξ1 hξ0
    have hB1 := (hasSum_nat_add_iff 1).mpr hB0
    have hB0' : HasSum
        (fun i : ℕ ↦ (_root_.bernoulli i : ℝ) * (2 * ξ) ^ i / (i.factorial : ℝ))
        (((2 * ξ) / (Real.exp (2 * ξ) - 1) -
          (_root_.bernoulli 0 : ℝ) * (2 * ξ) ^ 0 / ((0 : ℕ).factorial : ℝ)) +
          ∑ i ∈ range 1, (_root_.bernoulli i : ℝ) * (2 * ξ) ^ i / (i.factorial : ℝ)) := by
      rw [Finset.sum_range_one, sub_add_cancel]
      exact hasSum_bernoulli_mul_pow_div_factorial hξ2 (mul_ne_zero two_ne_zero hξ0)
    have hB2 := (hasSum_nat_add_iff 1).mpr hB0'
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one,
      div_one, bernoulli_zero, Rat.cast_one] at hB1 hB2
    have hsub := (hB1.sub hB2).mul_left (2 / ξ)
    have hterm : ∀ k : ℕ,
        (2 / ξ) * ((_root_.bernoulli (k + 1) : ℝ) * ξ ^ (k + 1) / ((k + 1).factorial : ℝ) -
          (_root_.bernoulli (k + 1) : ℝ) * (2 * ξ) ^ (k + 1) / ((k + 1).factorial : ℝ)) =
        (((Polynomial.euler k).eval 0 : ℚ) : ℝ) * ξ ^ k / (k.factorial : ℝ) := by
      intro k
      have heul : (((Polynomial.euler k).eval 0 : ℚ) : ℝ) =
          -(2 * ((2 : ℝ) ^ (k + 1) - 1) / ((k : ℝ) + 1)) * (_root_.bernoulli (k + 1) : ℝ) := by
        have hq := Polynomial.aeval_euler_zero (R := ℝ) k
        rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero]
          at hq
        simpa using hq
      rw [heul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ, mul_pow]
      have hk0 : ((k : ℝ) + 1) ≠ 0 := by positivity
      have hkf0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp
      ring
    simp only [hterm] at hsub
    have hsum_eq : (2 / ξ) *
        ((ξ / (Real.exp ξ - 1) - 1) - ((2 * ξ) / (Real.exp (2 * ξ) - 1) - 1)) =
        2 / (Real.exp ξ + 1) := by
      have hexp1 : Real.exp ξ - 1 ≠ 0 :=
        sub_ne_zero.mpr fun h ↦ hξ0 (Real.exp_injective (h.trans Real.exp_zero.symm))
      have hexp_pos : 0 < Real.exp ξ := Real.exp_pos ξ
      have hexp2 : Real.exp (2 * ξ) - 1 ≠ 0 :=
        sub_ne_zero.mpr fun h ↦
          mul_ne_zero two_ne_zero hξ0 (Real.exp_injective (h.trans Real.exp_zero.symm))
      have hexp_sq : Real.exp (2 * ξ) = Real.exp ξ ^ 2 := by
        rw [two_mul, Real.exp_add, sq]
      rw [hexp_sq] at hexp2 ⊢
      field_simp
      ring
    rwa [hsum_eq] at hsub

theorem summable_norm_eval_zero_euler_mul_pow_div_factorial {ξ : ℝ} (hξ : |ξ| < Real.pi) :
    Summable (fun k : ℕ ↦
      ‖(((Polynomial.euler k).eval 0 : ℚ) : ℝ) * ξ ^ k / (k.factorial : ℝ)‖) := by
  by_cases hξ0 : ξ = 0
  · subst hξ0
    have h0 : ∀ k : ℕ,
        ‖(((Polynomial.euler k).eval 0 : ℚ) : ℝ) * (0 : ℝ) ^ k / (k.factorial : ℝ)‖ =
          if k = 0 then (1 : ℝ) else 0 := by
      intro k
      rcases k with _ | k <;> simp [Polynomial.euler_zero]
    simp only [h0]
    exact (hasSum_ite_eq 0 (1 : ℝ)).summable
  · have hξ1 : |ξ| < 2 * Real.pi := by linarith [Real.pi_pos]
    have hξ2 : |2 * ξ| < 2 * Real.pi := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hS1 := (summable_nat_add_iff 1).mpr
      (summable_norm_bernoulli_mul_pow_div_factorial hξ1)
    have hS2 := (summable_nat_add_iff 1).mpr
      (summable_norm_bernoulli_mul_pow_div_factorial hξ2)
    refine ((hS1.add hS2).mul_left (|2 / ξ|)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    have heul : (((Polynomial.euler k).eval 0 : ℚ) : ℝ) =
        -(2 * ((2 : ℝ) ^ (k + 1) - 1) / ((k : ℝ) + 1)) * (_root_.bernoulli (k + 1) : ℝ) := by
      have hq := Polynomial.aeval_euler_zero (R := ℝ) k
      rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero]
        at hq
      simpa using hq
    have hdecomp : (((Polynomial.euler k).eval 0 : ℚ) : ℝ) * ξ ^ k / (k.factorial : ℝ) =
        (2 / ξ) * ((_root_.bernoulli (k + 1) : ℝ) * ξ ^ (k + 1) / ((k + 1).factorial : ℝ) -
          (_root_.bernoulli (k + 1) : ℝ) * (2 * ξ) ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
      rw [heul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ, mul_pow]
      have hk0 : ((k : ℝ) + 1) ≠ 0 := by positivity
      have hkf0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp
      ring
    rw [hdecomp, norm_mul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact norm_sub_le _ _

/-- Analytic exponential generating function of Genocchi numbers:
`\sum_{k=0}^\infty \mathfrak{G}_k \frac{\xi^k}{k!} = \frac{2\xi}{e^\xi + 1}` for
`|\xi| < \pi` (Table 1, Row III). -/
theorem hasSum_genocchiNumber_mul_pow_div_factorial {ξ : ℝ} (hξ : |ξ| < Real.pi) :
    HasSum (fun k : ℕ ↦ (genocchiNumber k : ℝ) * ξ ^ k / (k.factorial : ℝ))
      (2 * ξ / (Real.exp ξ + 1)) := by
  have hξ1 : |ξ| < 2 * Real.pi := by linarith [Real.pi_pos]
  have hξ2 : |2 * ξ| < 2 * Real.pi := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hB1 := hasSum_bernoulli_mul_pow_div_factorial_ite hξ1
  have hB2 := hasSum_bernoulli_mul_pow_div_factorial_ite hξ2
  have hsub := (hB1.sub hB2).mul_left (2 : ℝ)
  have hterm : ∀ k : ℕ,
      2 * ((_root_.bernoulli k : ℝ) * ξ ^ k / (k.factorial : ℝ) -
        (_root_.bernoulli k : ℝ) * (2 * ξ) ^ k / (k.factorial : ℝ)) =
      (genocchiNumber k : ℝ) * ξ ^ k / (k.factorial : ℝ) := by
    intro k
    have hgen : (genocchiNumber k : ℝ) =
        2 * (1 - (2 : ℝ) ^ k) * (_root_.bernoulli k : ℝ) := by
      exact_mod_cast genocchiNumber_eq_mul_bernoulli k
    rw [hgen, mul_pow]
    ring
  simp only [hterm] at hsub
  by_cases hξ0 : ξ = 0
  · subst hξ0
    simpa using hsub
  · have h2ξ0 : 2 * ξ ≠ 0 := mul_ne_zero two_ne_zero hξ0
    rw [ite_eq_right (fun h ↦ absurd h hξ0), ite_eq_right (fun h ↦ absurd h h2ξ0)] at hsub
    have hsum_eq : 2 * (ξ / (Real.exp ξ - 1) - (2 * ξ) / (Real.exp (2 * ξ) - 1)) =
        2 * ξ / (Real.exp ξ + 1) := by
      have hexp1 : Real.exp ξ - 1 ≠ 0 :=
        sub_ne_zero.mpr fun h ↦ hξ0 (Real.exp_injective (h.trans Real.exp_zero.symm))
      have hexp_pos : 0 < Real.exp ξ := Real.exp_pos ξ
      have hexp2 : Real.exp (2 * ξ) - 1 ≠ 0 :=
        sub_ne_zero.mpr fun h ↦ h2ξ0 (Real.exp_injective (h.trans Real.exp_zero.symm))
      have hexp_sq : Real.exp (2 * ξ) = Real.exp ξ ^ 2 := by
        rw [two_mul, Real.exp_add, sq]
      rw [hexp_sq] at hexp2 ⊢
      field_simp
      ring
    rwa [hsum_eq] at hsub

theorem summable_norm_genocchiNumber_mul_pow_div_factorial {ξ : ℝ} (hξ : |ξ| < Real.pi) :
    Summable (fun k : ℕ ↦ ‖(genocchiNumber k : ℝ) * ξ ^ k / (k.factorial : ℝ)‖) := by
  have hξ1 : |ξ| < 2 * Real.pi := by linarith [Real.pi_pos]
  have hξ2 : |2 * ξ| < 2 * Real.pi := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hS1 := summable_norm_bernoulli_mul_pow_div_factorial hξ1
  have hS2 := summable_norm_bernoulli_mul_pow_div_factorial hξ2
  refine ((hS1.add hS2).mul_left (2 : ℝ)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  have hdecomp : (genocchiNumber k : ℝ) * ξ ^ k / (k.factorial : ℝ) =
      2 * ((_root_.bernoulli k : ℝ) * ξ ^ k / (k.factorial : ℝ) -
        (_root_.bernoulli k : ℝ) * (2 * ξ) ^ k / (k.factorial : ℝ)) := by
    have hgen : (genocchiNumber k : ℝ) =
        2 * (1 - (2 : ℝ) ^ k) * (_root_.bernoulli k : ℝ) := by
      exact_mod_cast genocchiNumber_eq_mul_bernoulli k
    rw [hgen, mul_pow]
    ring
  rw [hdecomp, norm_mul, Real.norm_ofNat]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact norm_sub_le _ _

end TableOneAppell

/-! ### Multidimensional Degenerate Hermite-Based Bernoulli, Euler, and Genocchi Polynomials -/

section DegHermiteFamilies

section Algebraic

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private theorem prod_subst_eq_degHermiteGenSeries (r : ℕ) (lam : R) :
    (∏ j : Fin r,
      PowerSeries.subst (PowerSeries.C (MvPolynomial.C lam * MvPolynomial.X j) *
        (PowerSeries.X : (MvPolynomial (Fin r) R)⟦X⟧) ^ ((j : ℕ) + 1))
        (PowerSeries.exp (MvPolynomial (Fin r) R))) =
      degHermiteGenSeries r lam := by
  rw [degHermiteGenSeries_def]
  refine prod_congr rfl fun j _ ↦ ?_
  rw [degHermiteFactor_def]

/-- The `n`-th `r`-variable degenerate Hermite-based Bernoulli polynomial
`{}_{\mathbb{H}}\mathbb{B}^{[r]}_n(l_1, \dots, l_r; \lambda)` (Section 4). -/
noncomputable def degHermiteBernoulliPoly (r : ℕ) (lam : R) (n : ℕ) : MvPolynomial (Fin r) R :=
  dmhapPoly (bernoulliPowerSeries R) r lam n

theorem degHermiteBernoulliPoly_def (r : ℕ) (lam : R) (n : ℕ) :
    degHermiteBernoulliPoly r lam n = dmhapPoly (bernoulliPowerSeries R) r lam n := by
  rfl

/-- The `n`-th `r`-variable degenerate Hermite-based Euler polynomial
`{}_{\mathbb{H}}\mathbb{E}^{[r]}_n(l_1, \dots, l_r; \lambda)` (Section 4). -/
noncomputable def degHermiteEulerPoly (r : ℕ) (lam : R) (n : ℕ) : MvPolynomial (Fin r) R :=
  dmhapPoly (eulerGenSeries R) r lam n

theorem degHermiteEulerPoly_def (r : ℕ) (lam : R) (n : ℕ) :
    degHermiteEulerPoly r lam n = dmhapPoly (eulerGenSeries R) r lam n := by
  rfl

/-- The `n`-th `r`-variable degenerate Hermite-based Genocchi polynomial
`{}_{\mathbb{H}}\mathbb{G}^{[r]}_n(l_1, \dots, l_r; \lambda)` (Section 4). -/
noncomputable def degHermiteGenocchiPoly (r : ℕ) (lam : R) (n : ℕ) : MvPolynomial (Fin r) R :=
  dmhapPoly (PowerSeries.genocchi R) r lam n

theorem degHermiteGenocchiPoly_def (r : ℕ) (lam : R) (n : ℕ) :
    degHermiteGenocchiPoly r lam n = dmhapPoly (PowerSeries.genocchi R) r lam n := by
  rfl

/-- Formal generating series product identity for `{}_{\mathbb{H}}\mathbb{B}^{[r]}_n`. -/
theorem degHermiteBernoulliGenSeries_eq_prod (r : ℕ) (lam : R) :
    PowerSeries.mk (fun n ↦
        algebraMap ℚ (MvPolynomial (Fin r) R) ((n.factorial : ℚ)⁻¹) *
          degHermiteBernoulliPoly r lam n) =
      PowerSeries.map MvPolynomial.C (bernoulliPowerSeries R) *
        ∏ j : Fin r,
          PowerSeries.subst (PowerSeries.C (MvPolynomial.C lam * MvPolynomial.X j) *
            (PowerSeries.X : (MvPolynomial (Fin r) R)⟦X⟧) ^ ((j : ℕ) + 1))
            (PowerSeries.exp (MvPolynomial (Fin r) R)) := by
  simp only [degHermiteBernoulliPoly_def]
  exact dmhapGenSeries_eq_prod (bernoulliPowerSeries R) r lam

/-- Formal generating series product identity for `{}_{\mathbb{H}}\mathbb{E}^{[r]}_n`. -/
theorem degHermiteEulerGenSeries_eq_prod (r : ℕ) (lam : R) :
    PowerSeries.mk (fun n ↦
        algebraMap ℚ (MvPolynomial (Fin r) R) ((n.factorial : ℚ)⁻¹) *
          degHermiteEulerPoly r lam n) =
      PowerSeries.map MvPolynomial.C (eulerGenSeries R) *
        ∏ j : Fin r,
          PowerSeries.subst (PowerSeries.C (MvPolynomial.C lam * MvPolynomial.X j) *
            (PowerSeries.X : (MvPolynomial (Fin r) R)⟦X⟧) ^ ((j : ℕ) + 1))
            (PowerSeries.exp (MvPolynomial (Fin r) R)) := by
  simp only [degHermiteEulerPoly_def]
  exact dmhapGenSeries_eq_prod (eulerGenSeries R) r lam

/-- Formal generating series product identity for `{}_{\mathbb{H}}\mathbb{G}^{[r]}_n`. -/
theorem degHermiteGenocchiGenSeries_eq_prod (r : ℕ) (lam : R) :
    PowerSeries.mk (fun n ↦
        algebraMap ℚ (MvPolynomial (Fin r) R) ((n.factorial : ℚ)⁻¹) *
          degHermiteGenocchiPoly r lam n) =
      PowerSeries.map MvPolynomial.C (PowerSeries.genocchi R) *
        ∏ j : Fin r,
          PowerSeries.subst (PowerSeries.C (MvPolynomial.C lam * MvPolynomial.X j) *
            (PowerSeries.X : (MvPolynomial (Fin r) R)⟦X⟧) ^ ((j : ℕ) + 1))
            (PowerSeries.exp (MvPolynomial (Fin r) R)) := by
  simp only [degHermiteGenocchiPoly_def]
  exact dmhapGenSeries_eq_prod (PowerSeries.genocchi R) r lam

/-- Formal denominator-cleared functional relation for `{}_{\mathbb{H}}\mathbb{B}^{[r]}_n`. -/
theorem mul_degHermiteBernoulliGenSeries (r : ℕ) (lam : R) :
    PowerSeries.map MvPolynomial.C (PowerSeries.exp R - 1) *
      PowerSeries.mk (fun n ↦
        algebraMap ℚ (MvPolynomial (Fin r) R) ((n.factorial : ℚ)⁻¹) *
          degHermiteBernoulliPoly r lam n) =
      PowerSeries.X * degHermiteGenSeries r lam := by
  rw [degHermiteBernoulliGenSeries_eq_prod, prod_subst_eq_degHermiteGenSeries,
    ← mul_assoc, ← map_mul, mul_comm (PowerSeries.exp R - 1),
    bernoulliPowerSeries_mul_exp_sub_one, PowerSeries.map_X]

/-- Formal denominator-cleared functional relation for `{}_{\mathbb{H}}\mathbb{E}^{[r]}_n`. -/
theorem mul_degHermiteEulerGenSeries (r : ℕ) (lam : R) :
    PowerSeries.map MvPolynomial.C (PowerSeries.exp R + 1) *
      PowerSeries.mk (fun n ↦
        algebraMap ℚ (MvPolynomial (Fin r) R) ((n.factorial : ℚ)⁻¹) *
          degHermiteEulerPoly r lam n) =
      2 * degHermiteGenSeries r lam := by
  rw [degHermiteEulerGenSeries_eq_prod, prod_subst_eq_degHermiteGenSeries,
    ← mul_assoc, ← map_mul, exp_add_one_mul_eulerGenSeries, map_ofNat]

/-- Formal denominator-cleared functional relation for `{}_{\mathbb{H}}\mathbb{G}^{[r]}_n`. -/
theorem mul_degHermiteGenocchiGenSeries (r : ℕ) (lam : R) :
    PowerSeries.map MvPolynomial.C (PowerSeries.exp R + 1) *
      PowerSeries.mk (fun n ↦
        algebraMap ℚ (MvPolynomial (Fin r) R) ((n.factorial : ℚ)⁻¹) *
          degHermiteGenocchiPoly r lam n) =
      (2 • PowerSeries.X) * degHermiteGenSeries r lam := by
  rw [degHermiteGenocchiGenSeries_eq_prod, prod_subst_eq_degHermiteGenSeries,
    ← mul_assoc, ← map_mul, exp_add_one_mul_genocchi_series, map_nsmul, PowerSeries.map_X]

/-- Explicit binomial-convolution representation of `{}_{\mathbb{H}}\mathbb{B}^{[r]}_n`. -/
theorem degHermiteBernoulliPoly_eq_sum (r : ℕ) (lam : R) (n : ℕ) :
    degHermiteBernoulliPoly r lam n =
      ∑ k ∈ range (n + 1),
        (n.choose k : MvPolynomial (Fin r) R) *
          MvPolynomial.C (algebraMap ℚ R (_root_.bernoulli k)) *
          degHermitePoly r lam (n - k) := by
  rw [degHermiteBernoulliPoly_def, dmhapPoly_eq_sum_appellCoeff]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [appellCoeff_bernoulliPowerSeries]

/-- Explicit binomial-convolution representation of `{}_{\mathbb{H}}\mathbb{E}^{[r]}_n`. -/
theorem degHermiteEulerPoly_eq_sum (r : ℕ) (lam : R) (n : ℕ) :
    degHermiteEulerPoly r lam n =
      ∑ k ∈ range (n + 1),
        (n.choose k : MvPolynomial (Fin r) R) *
          MvPolynomial.C (algebraMap ℚ R ((Polynomial.euler k).eval 0)) *
          degHermitePoly r lam (n - k) := by
  rw [degHermiteEulerPoly_def, dmhapPoly_eq_sum_appellCoeff]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [appellCoeff_eulerGenSeries]

/-- Explicit binomial-convolution representation of `{}_{\mathbb{H}}\mathbb{G}^{[r]}_n`. -/
theorem degHermiteGenocchiPoly_eq_sum (r : ℕ) (lam : R) (n : ℕ) :
    degHermiteGenocchiPoly r lam n =
      ∑ k ∈ range (n + 1),
        (n.choose k : MvPolynomial (Fin r) R) *
          MvPolynomial.C (algebraMap ℚ R (genocchiNumber k)) *
          degHermitePoly r lam (n - k) := by
  rw [degHermiteGenocchiPoly_def, dmhapPoly_eq_sum_appellCoeff]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [appellCoeff_genocchi]

end Algebraic

section RealEval

/-- Point evaluation `{}_{\mathbb{H}}\mathbb{B}^{[r]}_n(l_1, \dots, l_r; \kappa)`
over `\mathbb{R}`. -/
noncomputable def realDegHermiteBernoulliEval (r : ℕ) (κ : ℝ) (n : ℕ) (l : Fin r → ℝ) : ℝ :=
  realDmhapEval (bernoulliPowerSeries ℝ) r κ n l

theorem realDegHermiteBernoulliEval_def (r : ℕ) (κ : ℝ) (n : ℕ) (l : Fin r → ℝ) :
    realDegHermiteBernoulliEval r κ n l = realDmhapEval (bernoulliPowerSeries ℝ) r κ n l := by
  rfl

theorem realDegHermiteBernoulliEval_eq_eval (r : ℕ) (κ : ℝ) (n : ℕ) (l : Fin r → ℝ) :
    realDegHermiteBernoulliEval r κ n l =
      MvPolynomial.eval l (degHermiteBernoulliPoly r (degLogScale κ) n) := by
  rw [realDegHermiteBernoulliEval_def, realDmhapEval_def, dmhapEval_def,
    degHermiteBernoulliPoly_def]

/-- Point evaluation `{}_{\mathbb{H}}\mathbb{E}^{[r]}_n(l_1, \dots, l_r; \kappa)`
over `\mathbb{R}`. -/
noncomputable def realDegHermiteEulerEval (r : ℕ) (κ : ℝ) (n : ℕ) (l : Fin r → ℝ) : ℝ :=
  realDmhapEval (eulerGenSeries ℝ) r κ n l

theorem realDegHermiteEulerEval_def (r : ℕ) (κ : ℝ) (n : ℕ) (l : Fin r → ℝ) :
    realDegHermiteEulerEval r κ n l = realDmhapEval (eulerGenSeries ℝ) r κ n l := by
  rfl

theorem realDegHermiteEulerEval_eq_eval (r : ℕ) (κ : ℝ) (n : ℕ) (l : Fin r → ℝ) :
    realDegHermiteEulerEval r κ n l =
      MvPolynomial.eval l (degHermiteEulerPoly r (degLogScale κ) n) := by
  rw [realDegHermiteEulerEval_def, realDmhapEval_def, dmhapEval_def, degHermiteEulerPoly_def]

/-- Point evaluation `{}_{\mathbb{H}}\mathbb{G}^{[r]}_n(l_1, \dots, l_r; \kappa)`
over `\mathbb{R}`. -/
noncomputable def realDegHermiteGenocchiEval (r : ℕ) (κ : ℝ) (n : ℕ) (l : Fin r → ℝ) : ℝ :=
  realDmhapEval (PowerSeries.genocchi ℝ) r κ n l

theorem realDegHermiteGenocchiEval_def (r : ℕ) (κ : ℝ) (n : ℕ) (l : Fin r → ℝ) :
    realDegHermiteGenocchiEval r κ n l = realDmhapEval (PowerSeries.genocchi ℝ) r κ n l := by
  rfl

theorem realDegHermiteGenocchiEval_eq_eval (r : ℕ) (κ : ℝ) (n : ℕ) (l : Fin r → ℝ) :
    realDegHermiteGenocchiEval r κ n l =
      MvPolynomial.eval l (degHermiteGenocchiPoly r (degLogScale κ) n) := by
  rw [realDegHermiteGenocchiEval_def, realDmhapEval_def, dmhapEval_def,
    degHermiteGenocchiPoly_def]

/-- Analytic exponential generating function of multidimensional degenerate Hermite-based
Bernoulli polynomials (Section 4, first unnumbered display equation). -/
theorem hasSum_realDegHermiteBernoulliEval {r : ℕ} {κ : ℝ} (hκ : -1 < κ) (hκ0 : κ ≠ 0)
    (l : Fin r → ℝ) {ξ : ℝ} (hξ : |ξ| < 2 * Real.pi) (hξ0 : ξ ≠ 0) :
    HasSum (fun n : ℕ ↦ realDegHermiteBernoulliEval r κ n l * ξ ^ n / (n.factorial : ℝ))
      ((ξ / (Real.exp ξ - 1)) * ∏ j : Fin r, (1 + κ) ^ (l j * ξ ^ ((j : ℕ) + 1) / κ)) := by
  have hA : HasSum
      (fun k : ℕ ↦ appellCoeff (bernoulliPowerSeries ℝ) k * ξ ^ k / (k.factorial : ℝ))
      (ξ / (Real.exp ξ - 1)) := by
    simpa [appellCoeff_bernoulliPowerSeries] using hasSum_bernoulli_mul_pow_div_factorial hξ hξ0
  have hA_norm : Summable
      (fun k : ℕ ↦ ‖appellCoeff (bernoulliPowerSeries ℝ) k * ξ ^ k / (k.factorial : ℝ)‖) := by
    simpa [appellCoeff_bernoulliPowerSeries] using
      summable_norm_bernoulli_mul_pow_div_factorial hξ
  simpa [realDegHermiteBernoulliEval_def] using
    hasSum_realDmhapEval (A := bernoulliPowerSeries ℝ) (r := r) hκ hκ0 l hA hA_norm

/-- Analytic exponential generating function of multidimensional degenerate Hermite-based
Euler polynomials (Section 4, second unnumbered display equation). -/
theorem hasSum_realDegHermiteEulerEval {r : ℕ} {κ : ℝ} (hκ : -1 < κ) (hκ0 : κ ≠ 0)
    (l : Fin r → ℝ) {ξ : ℝ} (hξ : |ξ| < Real.pi) :
    HasSum (fun n : ℕ ↦ realDegHermiteEulerEval r κ n l * ξ ^ n / (n.factorial : ℝ))
      ((2 / (Real.exp ξ + 1)) * ∏ j : Fin r, (1 + κ) ^ (l j * ξ ^ ((j : ℕ) + 1) / κ)) := by
  have hA : HasSum
      (fun k : ℕ ↦ appellCoeff (eulerGenSeries ℝ) k * ξ ^ k / (k.factorial : ℝ))
      (2 / (Real.exp ξ + 1)) := by
    simpa [appellCoeff_eulerGenSeries] using hasSum_eval_zero_euler_mul_pow_div_factorial hξ
  have hA_norm : Summable
      (fun k : ℕ ↦ ‖appellCoeff (eulerGenSeries ℝ) k * ξ ^ k / (k.factorial : ℝ)‖) := by
    simpa [appellCoeff_eulerGenSeries] using
      summable_norm_eval_zero_euler_mul_pow_div_factorial hξ
  simpa [realDegHermiteEulerEval_def] using
    hasSum_realDmhapEval (A := eulerGenSeries ℝ) (r := r) hκ hκ0 l hA hA_norm

/-- Analytic exponential generating function of multidimensional degenerate Hermite-based
Genocchi polynomials (Section 4, third unnumbered display equation). -/
theorem hasSum_realDegHermiteGenocchiEval {r : ℕ} {κ : ℝ} (hκ : -1 < κ) (hκ0 : κ ≠ 0)
    (l : Fin r → ℝ) {ξ : ℝ} (hξ : |ξ| < Real.pi) :
    HasSum (fun n : ℕ ↦ realDegHermiteGenocchiEval r κ n l * ξ ^ n / (n.factorial : ℝ))
      ((2 * ξ / (Real.exp ξ + 1)) * ∏ j : Fin r, (1 + κ) ^ (l j * ξ ^ ((j : ℕ) + 1) / κ)) := by
  have hA : HasSum
      (fun k : ℕ ↦ appellCoeff (PowerSeries.genocchi ℝ) k * ξ ^ k / (k.factorial : ℝ))
      (2 * ξ / (Real.exp ξ + 1)) := by
    simpa [appellCoeff_genocchi] using hasSum_genocchiNumber_mul_pow_div_factorial hξ
  have hA_norm : Summable
      (fun k : ℕ ↦ ‖appellCoeff (PowerSeries.genocchi ℝ) k * ξ ^ k / (k.factorial : ℝ)‖) := by
    simpa [appellCoeff_genocchi] using
      summable_norm_genocchiNumber_mul_pow_div_factorial hξ
  simpa [realDegHermiteGenocchiEval_def] using
    hasSum_realDmhapEval (A := PowerSeries.genocchi ℝ) (r := r) hκ hκ0 l hA hA_norm

end RealEval

end DegHermiteFamilies

/-! ### Low-Degree Concrete Evaluations (`r = 2`, `n = 0, 1, 2`) -/

section ConcreteEvaluations

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private theorem coeff_zero_degHermiteFactor (r : ℕ) (lam : R) (j : Fin r) :
    PowerSeries.coeff 0 (degHermiteFactor r lam j) = 1 := by
  let d : ℕ := (j : ℕ) + 1
  have hd : 0 < d := Nat.succ_pos _
  let c : MvPolynomial (Fin r) R := MvPolynomial.C lam * MvPolynomial.X j
  have hsub : PowerSeries.HasSubst
      (PowerSeries.C c * (PowerSeries.X : (MvPolynomial (Fin r) R)⟦X⟧) ^ d) :=
    PowerSeries.HasSubst.mul_right (PowerSeries.HasSubst.X_pow hd.ne')
  rw [degHermiteFactor_def, PowerSeries.coeff_subst' hsub]
  rw [finsum_eq_sum_of_support_subset _ (s := range 1)]
  · rw [Finset.sum_range_one]
    simp
  · intro m hm
    rw [Function.mem_support] at hm
    rw [Finset.mem_coe, mem_range]
    by_contra hlt
    push Not at hlt
    have h0 : PowerSeries.coeff 0
        ((PowerSeries.C c * (PowerSeries.X : (MvPolynomial (Fin r) R)⟦X⟧) ^ d) ^ m) = 0 := by
      rw [mul_pow, ← pow_mul, ← map_pow PowerSeries.C c m, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X_pow]
      have hne : (0 : ℕ) ≠ d * m := by
        have : d * m ≥ 1 * 1 := Nat.mul_le_mul hd hlt
        omega
      rw [ite_eq_right (fun h ↦ absurd h hne), mul_zero]
    rw [h0] at hm
    exact hm (smul_zero _)

private theorem coeff_one_degHermiteFactor_zero (lam : R) :
    PowerSeries.coeff 1 (degHermiteFactor 2 lam 0) = MvPolynomial.C lam * MvPolynomial.X 0 := by
  let c : MvPolynomial (Fin 2) R := MvPolynomial.C lam * MvPolynomial.X 0
  have hsub : PowerSeries.HasSubst
      (PowerSeries.C c * (PowerSeries.X : (MvPolynomial (Fin 2) R)⟦X⟧) ^ 1) :=
    PowerSeries.HasSubst.mul_right (PowerSeries.HasSubst.X_pow one_ne_zero)
  rw [degHermiteFactor_def]
  change PowerSeries.coeff 1 (PowerSeries.subst
    (PowerSeries.C c * (PowerSeries.X : (MvPolynomial (Fin 2) R)⟦X⟧) ^ 1)
    (PowerSeries.exp (MvPolynomial (Fin 2) R))) = c
  rw [PowerSeries.coeff_subst' hsub]
  rw [finsum_eq_sum_of_support_subset _ (s := range 2)]
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp
  · intro m hm
    rw [Function.mem_support] at hm
    rw [Finset.mem_coe, mem_range]
    by_contra hlt
    push Not at hlt
    have h0 : PowerSeries.coeff 1
        ((PowerSeries.C c * (PowerSeries.X : (MvPolynomial (Fin 2) R)⟦X⟧) ^ 1) ^ m) = 0 := by
      rw [mul_pow, ← pow_mul, ← map_pow PowerSeries.C c m, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X_pow]
      have hne : (1 : ℕ) ≠ 1 * m := by omega
      rw [ite_eq_right (fun h ↦ absurd h hne), mul_zero]
    rw [h0] at hm
    exact hm (smul_zero _)

private theorem coeff_two_degHermiteFactor_zero (lam : R) :
    PowerSeries.coeff 2 (degHermiteFactor 2 lam 0) =
      algebraMap ℚ (MvPolynomial (Fin 2) R) (1 / 2 : ℚ) *
        (MvPolynomial.C lam * MvPolynomial.X 0) ^ 2 := by
  let c : MvPolynomial (Fin 2) R := MvPolynomial.C lam * MvPolynomial.X 0
  have hsub : PowerSeries.HasSubst
      (PowerSeries.C c * (PowerSeries.X : (MvPolynomial (Fin 2) R)⟦X⟧) ^ 1) :=
    PowerSeries.HasSubst.mul_right (PowerSeries.HasSubst.X_pow one_ne_zero)
  rw [degHermiteFactor_def]
  change PowerSeries.coeff 2 (PowerSeries.subst
    (PowerSeries.C c * (PowerSeries.X : (MvPolynomial (Fin 2) R)⟦X⟧) ^ 1)
    (PowerSeries.exp (MvPolynomial (Fin 2) R))) = _
  rw [PowerSeries.coeff_subst' hsub]
  rw [finsum_eq_sum_of_support_subset _ (s := range 3)]
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, pow_one, mul_one, mul_pow, ← map_pow PowerSeries.C c 2,
      PowerSeries.coeff_one, OfNat.ofNat_ne_zero, ↓reduceIte, smul_eq_mul,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X, OfNat.ofNat_ne_one, PowerSeries.coeff_X_pow,
      coeff_exp, Nat.factorial_two, Nat.cast_ofNat, one_div]
    ring
  · intro m hm
    rw [Function.mem_support] at hm
    rw [Finset.mem_coe, mem_range]
    by_contra hlt
    push Not at hlt
    have h0 : PowerSeries.coeff 2
        ((PowerSeries.C c * (PowerSeries.X : (MvPolynomial (Fin 2) R)⟦X⟧) ^ 1) ^ m) = 0 := by
      rw [mul_pow, ← pow_mul, ← map_pow PowerSeries.C c m, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X_pow]
      have hne : (2 : ℕ) ≠ 1 * m := by omega
      rw [ite_eq_right (fun h ↦ absurd h hne), mul_zero]
    rw [h0] at hm
    exact hm (smul_zero _)

private theorem coeff_one_degHermiteFactor_one (lam : R) :
    PowerSeries.coeff 1 (degHermiteFactor 2 lam 1) = 0 := by
  let c : MvPolynomial (Fin 2) R := MvPolynomial.C lam * MvPolynomial.X 1
  have hsub : PowerSeries.HasSubst
      (PowerSeries.C c * (PowerSeries.X : (MvPolynomial (Fin 2) R)⟦X⟧) ^ 2) :=
    PowerSeries.HasSubst.mul_right (PowerSeries.HasSubst.X_pow (by norm_num))
  rw [degHermiteFactor_def]
  change PowerSeries.coeff 1 (PowerSeries.subst
    (PowerSeries.C c * (PowerSeries.X : (MvPolynomial (Fin 2) R)⟦X⟧) ^ 2)
    (PowerSeries.exp (MvPolynomial (Fin 2) R))) = 0
  rw [PowerSeries.coeff_subst' hsub]
  rw [finsum_eq_sum_of_support_subset _ (s := range 1)]
  · rw [Finset.sum_range_one]
    simp
  · intro m hm
    rw [Function.mem_support] at hm
    rw [Finset.mem_coe, mem_range]
    by_contra hlt
    push Not at hlt
    have h0 : PowerSeries.coeff 1
        ((PowerSeries.C c * (PowerSeries.X : (MvPolynomial (Fin 2) R)⟦X⟧) ^ 2) ^ m) = 0 := by
      rw [mul_pow, ← pow_mul, ← map_pow PowerSeries.C c m, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X_pow]
      have hne : (1 : ℕ) ≠ 2 * m := by omega
      rw [ite_eq_right (fun h ↦ absurd h hne), mul_zero]
    rw [h0] at hm
    exact hm (smul_zero _)

private theorem coeff_two_degHermiteFactor_one (lam : R) :
    PowerSeries.coeff 2 (degHermiteFactor 2 lam 1) = MvPolynomial.C lam * MvPolynomial.X 1 := by
  let c : MvPolynomial (Fin 2) R := MvPolynomial.C lam * MvPolynomial.X 1
  have hsub : PowerSeries.HasSubst
      (PowerSeries.C c * (PowerSeries.X : (MvPolynomial (Fin 2) R)⟦X⟧) ^ 2) :=
    PowerSeries.HasSubst.mul_right (PowerSeries.HasSubst.X_pow (by norm_num))
  rw [degHermiteFactor_def]
  change PowerSeries.coeff 2 (PowerSeries.subst
    (PowerSeries.C c * (PowerSeries.X : (MvPolynomial (Fin 2) R)⟦X⟧) ^ 2)
    (PowerSeries.exp (MvPolynomial (Fin 2) R))) = c
  rw [PowerSeries.coeff_subst' hsub]
  rw [finsum_eq_sum_of_support_subset _ (s := range 2)]
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp
  · intro m hm
    rw [Function.mem_support] at hm
    rw [Finset.mem_coe, mem_range]
    by_contra hlt
    push Not at hlt
    have h0 : PowerSeries.coeff 2
        ((PowerSeries.C c * (PowerSeries.X : (MvPolynomial (Fin 2) R)⟦X⟧) ^ 2) ^ m) = 0 := by
      rw [mul_pow, ← pow_mul, ← map_pow PowerSeries.C c m, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X_pow]
      have hne : (2 : ℕ) ≠ 2 * m := by omega
      rw [ite_eq_right (fun h ↦ absurd h hne), mul_zero]
    rw [h0] at hm
    exact hm (smul_zero _)

private theorem eval_degHermitePoly_two_zero (lam : R) (l : Fin 2 → R) :
    MvPolynomial.eval l (degHermitePoly 2 lam 0) = 1 := by
  rw [degHermitePoly_def, degHermiteGenSeries_def, Fin.prod_univ_two, PowerSeries.coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_one]
  dsimp only
  rw [coeff_zero_degHermiteFactor, coeff_zero_degHermiteFactor, mul_one, Nat.factorial_zero,
    Nat.cast_one, one_mul, map_one]

private theorem eval_degHermitePoly_two_one (lam : R) (l : Fin 2 → R) :
    MvPolynomial.eval l (degHermitePoly 2 lam 1) = lam * l 0 := by
  rw [degHermitePoly_def, degHermiteGenSeries_def, Fin.prod_univ_two, PowerSeries.coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Finset.sum_range_one]
  dsimp only
  rw [coeff_zero_degHermiteFactor, coeff_zero_degHermiteFactor, coeff_one_degHermiteFactor_zero,
    coeff_one_degHermiteFactor_one, mul_zero, mul_one, zero_add, Nat.factorial_one, Nat.cast_one,
    one_mul, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]

private theorem eval_degHermitePoly_two_two (lam : R) (l : Fin 2 → R) :
    MvPolynomial.eval l (degHermitePoly 2 lam 2) = (lam * l 0) ^ 2 + 2 * lam * l 1 := by
  rw [degHermitePoly_def, degHermiteGenSeries_def, Fin.prod_univ_two, PowerSeries.coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  dsimp only
  rw [coeff_zero_degHermiteFactor, coeff_zero_degHermiteFactor, coeff_one_degHermiteFactor_zero,
    coeff_one_degHermiteFactor_one, coeff_two_degHermiteFactor_zero,
    coeff_two_degHermiteFactor_one, Nat.factorial_two, Nat.cast_ofNat]
  simp only [map_add, map_mul, map_pow, map_one, map_zero, map_ofNat, MvPolynomial.eval_C,
    MvPolynomial.eval_X]
  rw [IsScalarTower.algebraMap_apply ℚ R (MvPolynomial (Fin 2) R), ← MvPolynomial.C_eq_algebraMap,
    MvPolynomial.eval_C]
  have hhalf : (2 : R) * algebraMap ℚ R (1 / 2 : ℚ) = 1 := by
    rw [← map_ofNat (algebraMap ℚ R), ← map_mul]
    norm_num
  linear_combination ((lam * l 0) ^ 2) * hhalf

/-- Concrete degree-0 evaluation of `{}_{\mathbb{H}}\mathbb{B}^{[2]}_0`. -/
theorem eval_degHermiteBernoulliPoly_two_zero (lam : R) (l : Fin 2 → R) :
    MvPolynomial.eval l (degHermiteBernoulliPoly 2 lam 0) = 1 := by
  rw [degHermiteBernoulliPoly_eq_sum, Finset.sum_range_one]
  simp only [Nat.choose_self, Nat.cast_one, bernoulli_zero, map_one, one_mul, tsub_self,
    eval_degHermitePoly_two_zero]

/-- Concrete degree-1 evaluation of `{}_{\mathbb{H}}\mathbb{B}^{[2]}_1`. -/
theorem eval_degHermiteBernoulliPoly_two_one (lam : R) (l : Fin 2 → R) :
    MvPolynomial.eval l (degHermiteBernoulliPoly 2 lam 1) =
      lam * l 0 + algebraMap ℚ R (-1 / 2 : ℚ) := by
  rw [degHermiteBernoulliPoly_eq_sum, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.cast_one, bernoulli_zero, map_one, one_mul, tsub_zero,
    Nat.choose_self, bernoulli_one, tsub_self, map_add, map_mul, MvPolynomial.eval_C,
    eval_degHermitePoly_two_one, eval_degHermitePoly_two_zero, mul_one]

/-- Concrete degree-2 evaluation of `{}_{\mathbb{H}}\mathbb{B}^{[2]}_2`. -/
theorem eval_degHermiteBernoulliPoly_two_two (lam : R) (l : Fin 2 → R) :
    MvPolynomial.eval l (degHermiteBernoulliPoly 2 lam 2) =
      (lam * l 0) ^ 2 + 2 * lam * l 1 - lam * l 0 + algebraMap ℚ R (1 / 6 : ℚ) := by
  rw [degHermiteBernoulliPoly_eq_sum, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.cast_one, bernoulli_zero, map_one, one_mul, tsub_zero,
    Nat.choose_one_right, Nat.cast_ofNat, bernoulli_one, Nat.reduceSubDiff, Nat.choose_self,
    bernoulli_two, one_div, tsub_self, map_add, map_mul, map_ofNat, MvPolynomial.eval_C,
    eval_degHermitePoly_two_two, eval_degHermitePoly_two_one, eval_degHermitePoly_two_zero, mul_one]
  have hhalf : (2 : R) * algebraMap ℚ R (-1 / 2 : ℚ) = -1 := by
    rw [← map_ofNat (algebraMap ℚ R), ← map_mul]
    norm_num
  have hsixth : algebraMap ℚ R ((6 : ℚ)⁻¹) = algebraMap ℚ R (1 / 6 : ℚ) := by norm_num
  rw [hsixth]
  linear_combination (lam * l 0) * hhalf

/-- Concrete degree-0 evaluation of `{}_{\mathbb{H}}\mathbb{E}^{[2]}_0`. -/
theorem eval_degHermiteEulerPoly_two_zero (lam : R) (l : Fin 2 → R) :
    MvPolynomial.eval l (degHermiteEulerPoly 2 lam 0) = 1 := by
  rw [degHermiteEulerPoly_eq_sum, Finset.sum_range_one]
  simp only [Nat.choose_self, Nat.cast_one, Polynomial.euler_zero, Polynomial.eval_one, map_one,
    one_mul, tsub_self, eval_degHermitePoly_two_zero]

/-- Concrete degree-1 evaluation of `{}_{\mathbb{H}}\mathbb{E}^{[2]}_1`. -/
theorem eval_degHermiteEulerPoly_two_one (lam : R) (l : Fin 2 → R) :
    MvPolynomial.eval l (degHermiteEulerPoly 2 lam 1) =
      lam * l 0 - algebraMap ℚ R (1 / 2 : ℚ) := by
  rw [degHermiteEulerPoly_eq_sum, Finset.sum_range_succ, Finset.sum_range_one,
    Polynomial.euler_one, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub]
  simp only [Nat.choose_zero_right, Nat.cast_one, Polynomial.euler_zero, Polynomial.eval_one,
    map_one, one_mul, tsub_zero, Nat.choose_self, tsub_self, map_add, map_mul,
    MvPolynomial.eval_C, eval_degHermitePoly_two_one, eval_degHermitePoly_two_zero, mul_one,
    map_neg, sub_eq_add_neg]

/-- Concrete degree-2 evaluation of `{}_{\mathbb{H}}\mathbb{E}^{[2]}_2`. -/
theorem eval_degHermiteEulerPoly_two_two (lam : R) (l : Fin 2 → R) :
    MvPolynomial.eval l (degHermiteEulerPoly 2 lam 2) =
      (lam * l 0) ^ 2 + 2 * lam * l 1 - lam * l 0 := by
  rw [degHermiteEulerPoly_eq_sum, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.cast_one, Polynomial.euler_zero, Polynomial.eval_one,
    map_one, one_mul, tsub_zero, Nat.choose_one_right, Nat.cast_ofNat, Polynomial.euler_one,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub, Nat.reduceSubDiff,
    Nat.choose_self, Polynomial.euler_two, Polynomial.eval_pow, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, sub_self, map_zero, tsub_self, map_add, map_mul, map_ofNat,
    MvPolynomial.eval_C, eval_degHermitePoly_two_two, eval_degHermitePoly_two_one,
    zero_mul, add_zero]
  have hhalf : (2 : R) * algebraMap ℚ R (-(1 / 2 : ℚ)) = -1 := by
    rw [← map_ofNat (algebraMap ℚ R), ← map_mul]
    norm_num
  linear_combination (lam * l 0) * hhalf

/-- Concrete degree-0 evaluation of `{}_{\mathbb{H}}\mathbb{G}^{[2]}_0`. -/
theorem eval_degHermiteGenocchiPoly_two_zero (lam : R) (l : Fin 2 → R) :
    MvPolynomial.eval l (degHermiteGenocchiPoly 2 lam 0) = 0 := by
  rw [degHermiteGenocchiPoly_eq_sum, Finset.sum_range_one]
  simp only [genocchiNumber_zero, map_zero, mul_zero, zero_mul]

/-- Concrete degree-1 evaluation of `{}_{\mathbb{H}}\mathbb{G}^{[2]}_1`. -/
theorem eval_degHermiteGenocchiPoly_two_one (lam : R) (l : Fin 2 → R) :
    MvPolynomial.eval l (degHermiteGenocchiPoly 2 lam 1) = 1 := by
  rw [degHermiteGenocchiPoly_eq_sum, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.cast_one, genocchiNumber_zero, map_zero, mul_zero,
    zero_mul, Nat.choose_self, genocchiNumber_one, map_one, one_mul, tsub_self,
    eval_degHermitePoly_two_zero, zero_add]

/-- Concrete degree-2 evaluation of `{}_{\mathbb{H}}\mathbb{G}^{[2]}_2`. -/
theorem eval_degHermiteGenocchiPoly_two_two (lam : R) (l : Fin 2 → R) :
    MvPolynomial.eval l (degHermiteGenocchiPoly 2 lam 2) = 2 * lam * l 0 - 1 := by
  rw [degHermiteGenocchiPoly_eq_sum, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.cast_one, genocchiNumber_zero, map_zero, mul_zero,
    zero_mul, Nat.choose_one_right, Nat.cast_ofNat, genocchiNumber_one, map_one, mul_one,
    Nat.reduceSubDiff, Nat.choose_self, genocchiNumber_two, map_neg, tsub_self, map_add, map_mul,
    map_ofNat, eval_degHermitePoly_two_one, eval_degHermitePoly_two_zero, zero_add]
  ring

end ConcreteEvaluations

end Papers.arxiv_2412_18612
