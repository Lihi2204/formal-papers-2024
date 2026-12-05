module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Projesh Kumar Roy, "Application of
   Haldane's statistical correlation theory in classical systems", arXiv:2406.14327 (v1),
   https://arxiv.org/abs/2406.14327v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2406_14327.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Papers.arxiv_2406_14327.SelfCorrelatingCFES

/-!
# Extended Non-Linear Statistical Correlation Models

Formalization of Section 4 (`sect:extended`) of Projesh Kumar Roy, *Application of Haldane's
statistical correlation theory in classical systems* (`arXiv:2406.14327v1`,
`CFES_part2.tex`), verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2406_14327.powerSeriesStateDegeneracy_eq_modified`: elimination of the
  degenerate-state sum in the power-series non-linear Haldane degeneracy under the equal-a-priori
  assumption for arbitrary `b : ℕ → ℝ` (`eqn:power_series_corr` to
  `eqn:power_series_corr_modified`, including $b_0 \ne 0$).
- `Papers.arxiv_2406_14327.powerSeriesDegeneracy_monomial`: reduction of the power-series
  degeneracy with a single nonzero coefficient `Pi.single m 1` to the monomial non-linear
  Haldane degeneracy (`eqn:nonlinear_haldane_modified`).
- `Papers.arxiv_2406_14327.powerSeriesNegStateDegeneracy_eq_modified` and
  `Papers.arxiv_2406_14327.powerSeriesNegDegeneracy_singular_at_zero`: analysis of the
  $l < 0$ power-series extension (`CFES_part2.tex`, line 198), showing algebraic reduction when
  $n_j \ne 0$ and pole divergence when $n_j \to 0^+$.
- `Papers.arxiv_2406_14327.hasDerivAt_powerSeriesGenerating`,
  `Papers.arxiv_2406_14327.hasDerivAt_powerSeriesMaxEntLagrangian_diag`, and
  `Papers.arxiv_2406_14327.powerSeries_maxEnt_dilute_eq`: term-by-term differentiation of
  `powerSeriesDegeneracy`, variational MaxEnt Lagrangian derivative, and derivation of the
  self-correlating power-series CFES distribution (`eqn:power_series_corr_distribution`).
- `Papers.arxiv_2406_14327.powerSeries_maxOccupancy_iff`,
  `Papers.arxiv_2406_14327.powerSeries_prefactor_nonneg_of_le_maxOccupancy`, and
  `Papers.arxiv_2406_14327.powerSeries_coeff_tendsto_zero`: maximum occupancy upper bound,
  connection to `IsPowerSeriesCFESSolution` on $[0, n_c]$, and decay $b_l \to 0$ when
  $1 \le n_c$ (`eqn:max_occupancy_power_series`).
- `Papers.arxiv_2406_14327.exponentialModel_iff_powerSeries`,
  `Papers.arxiv_2406_14327.exponentialDegeneracy_eq_powerSeries`,
  `Papers.arxiv_2406_14327.exponentialModel_dilute_algebra`,
  `Papers.arxiv_2406_14327.exponentialModel_dilute_approx`, and
  `Papers.arxiv_2406_14327.exponentialModel_dilute_gamma_lt_one`: exponential correlation
  specialization $b_l = 1/(l+1)!$, dilute linearization to the linear-exponent CFES model with
  quadratic Taylor remainder bound, and derivation of $\gamma (1 + n_i / g_i) < 1$ and
  $\gamma < 1$ from `IsExponentialCFESSolution` (`eqn:exponential_distribution`).

## Source correspondence

All theorems correspond 1-to-1 to compiled equations and derivations in Section 4 (`sect:extended`,
lines 180–222) of `CFES_part2.tex` (`arXiv:2406.14327v1`).

## Formalization Notes

See `README.md#formalization-notes` for compiled-source statement discrepancies in Section 4
(`eqn:power_series_corr` / `eqn:power_series_corr_modified` free-index collision, line 198
negative-power elimination vs zero-occupancy singularity, and line 212 $b_l \to 0$ condition
$n_c \ge 1$).
-/

public section

namespace Papers.arxiv_2406_14327

open scoped BigOperators
open Filter Topology

private lemma expCoeff_tsum_eq_exp (x : ℝ) :
    ∑' l : ℕ, ((l : ℝ) + 1) * (1 / (Nat.factorial (l + 1) : ℝ)) * x ^ l = Real.exp x := by
  have hterm : (fun l : ℕ ↦ ((l : ℝ) + 1) * (1 / (Nat.factorial (l + 1) : ℝ)) * x ^ l) =
      fun l : ℕ ↦ x ^ l / (Nat.factorial l : ℝ) := by
    ext l
    have hl : ((l : ℝ) + 1) ≠ 0 := by positivity
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp [hl]
  rw [hterm, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private lemma exp_sub_one_sub_le_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Real.exp x - (1 + x) ≤ x ^ 2 * Real.exp x / 2 := by
  have hsum : Summable (fun k : ℕ ↦ x ^ k / (Nat.factorial k : ℝ)) :=
    NormedSpace.expSeries_div_summable x
  have hsplit := hsum.sum_add_tsum_nat_add 2
  rw [← congr_fun NormedSpace.exp_eq_tsum_div x, ← congr_fun Real.exp_eq_exp_ℝ x] at hsplit
  have hhead : (∑ k ∈ Finset.range 2, x ^ k / (Nat.factorial k : ℝ)) = 1 + x := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hhead] at hsplit
  have htail_le : (∑' k : ℕ, x ^ (k + 2) / (Nat.factorial (k + 2) : ℝ)) ≤
      (x ^ 2 / 2) * ∑' k : ℕ, x ^ k / (Nat.factorial k : ℝ) := by
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun k ↦ ?_) ((summable_nat_add_iff 2).mpr hsum)
      (hsum.mul_left (x ^ 2 / 2))
    have hfac : (2 : ℝ) * (Nat.factorial k : ℝ) ≤ (Nat.factorial (k + 2) : ℝ) := by
      have hk1 : (2 : ℕ) ≤ (k + 2) * (k + 1) := by nlinarith
      have hnat : 2 * Nat.factorial k ≤ Nat.factorial (k + 2) := by
        rw [Nat.factorial_succ (k + 1), Nat.factorial_succ k, ← mul_assoc]
        exact Nat.mul_le_mul_right _ hk1
      exact_mod_cast hnat
    have hfac_pos : (0 : ℝ) < (Nat.factorial (k + 2) : ℝ) := by positivity
    rw [div_le_iff₀ hfac_pos]
    have hpow_nonneg : 0 ≤ x ^ k := pow_nonneg hx k
    have hk_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by positivity
    calc
      x ^ (k + 2) = x ^ 2 * x ^ k := by ring
      _ = (x ^ 2 / 2 * (x ^ k / (Nat.factorial k : ℝ))) * (2 * (Nat.factorial k : ℝ)) := by
          field_simp [hk_pos.ne']
      _ ≤ (x ^ 2 / 2 * (x ^ k / (Nat.factorial k : ℝ))) * (Nat.factorial (k + 2) : ℝ) := by
          gcongr
  rw [← congr_fun NormedSpace.exp_eq_tsum_div x, ← congr_fun Real.exp_eq_exp_ℝ x] at htail_le
  linarith

private lemma abs_exp_sub_one_sub_add_le (x : ℝ) :
    |Real.exp x - (1 + x)| ≤ x ^ 2 * Real.exp |x| / 2 := by
  by_cases hx : 0 ≤ x
  · have hge : 0 ≤ Real.exp x - (1 + x) := by linarith [Real.add_one_le_exp x]
    rw [abs_of_nonneg hge, abs_of_nonneg hx]
    exact exp_sub_one_sub_le_of_nonneg hx
  · push Not at hx
    set y := -x with hy_def
    have hy : 0 < y := neg_pos.mpr hx
    have hge : 0 ≤ Real.exp (-y) - (1 - y) := by linarith [Real.add_one_le_exp (-y)]
    have hquad_pos : 0 < 1 - y + y ^ 2 / 2 := by nlinarith
    have hsum4 : 1 + y + y ^ 2 / 2 + y ^ 3 / 6 ≤ Real.exp y := by
      have h4 := Real.sum_le_exp_of_nonneg hy.le 4
      rw [show (4 : ℕ) = 1 + 1 + 1 + 1 from rfl] at h4
      repeat rw [Finset.sum_range_succ] at h4
      simp only [Finset.range_zero, Finset.sum_empty, Nat.factorial, Nat.cast_one,
        Nat.cast_mul] at h4
      linarith
    have hid : (1 - y + y ^ 2 / 2) * (1 + y + y ^ 2 / 2 + y ^ 3 / 6) =
        1 + y ^ 3 / 6 + y ^ 4 / 12 + y ^ 5 / 12 := by ring
    have hrem : 0 ≤ y ^ 3 / 6 + y ^ 4 / 12 + y ^ 5 / 12 := by positivity
    have hprod : 1 ≤ (1 - y + y ^ 2 / 2) * Real.exp y := by
      calc
        (1 : ℝ) ≤ (1 - y + y ^ 2 / 2) * (1 + y + y ^ 2 / 2 + y ^ 3 / 6) := by linarith
        _ ≤ (1 - y + y ^ 2 / 2) * Real.exp y := by gcongr
    have hexp_neg_le : Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hprod (Real.exp_pos (-y)).le
      rw [mul_one, mul_left_comm (Real.exp (-y)), ← Real.exp_add, neg_add_cancel,
        Real.exp_zero, mul_one] at hmul
      exact hmul
    have hexp_ge_one : 1 ≤ Real.exp y := Real.one_le_exp hy.le
    have hx_eq : x = -y := (neg_neg x).symm
    rw [hx_eq, abs_neg, abs_of_pos hy]
    have hsub_eq : Real.exp (-y) - (1 + -y) = Real.exp (-y) - (1 - y) := by ring
    rw [hsub_eq, abs_of_nonneg hge]
    nlinarith [sq_nonneg y]

section PowerSeriesElimination

variable {ι : Type*} [Fintype ι]

private lemma gDeg_mul_term_eq (g : ℝ) (hg : g ≠ 0) (c n : ℝ) (l : ℕ) :
    g * (c * (n / g) ^ l) = c * (n ^ l / g ^ ((l : ℤ) - 1)) := by
  rw [div_pow, zpow_sub_one₀ hg (l : ℤ), zpow_natCast]
  field_simp [hg]

/-- Under the equal-a-priori state occupation assumption $n_{jk} = n_j / g_j$ with positive
degeneracies $g_j > 0$, summing the power-series correlation over the $g_j$ degenerate states
eliminates the inner $k$-sum and yields the reduced power-series effective degeneracy for all
coefficients `b : ℕ → ℝ` (including `b 0 ≠ 0`). -/
theorem powerSeriesStateDegeneracy_eq_modified (gDeg : ι → ℕ) (γ : ι → ι → ℝ) (b : ℕ → ℝ)
    (n : ι → ℝ) (nState : ∀ j : ι, Fin (gDeg j) → ℝ)
    (hEq : IsEqualAPriori gDeg n nState) (hg : ∀ j, 0 < gDeg j) (i : ι) :
    powerSeriesStateDegeneracy gDeg γ b nState i =
      powerSeriesDegeneracy (fun j ↦ (gDeg j : ℝ)) γ b n i := by
  rw [powerSeriesStateDegeneracy_apply, powerSeriesDegeneracy_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hgj : (gDeg j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hg j).ne'
  have hinner : ∀ k : Fin (gDeg j),
      γ i j * (∑' l : ℕ, b l * nState j k ^ l) =
        γ i j * (∑' l : ℕ, b l * (n j / (gDeg j : ℝ)) ^ l) := by
    intro k
    rw [(isEqualAPriori_iff gDeg n nState).mp hEq j k]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have htsum : (gDeg j : ℝ) * ∑' l : ℕ, b l * (n j / (gDeg j : ℝ)) ^ l =
      ∑' l : ℕ, (gDeg j : ℝ) * (b l * (n j / (gDeg j : ℝ)) ^ l) := tsum_mul_left.symm
  calc
    (gDeg j : ℝ) * (γ i j * ∑' l : ℕ, b l * (n j / (gDeg j : ℝ)) ^ l)
        = γ i j * ((gDeg j : ℝ) * ∑' l : ℕ, b l * (n j / (gDeg j : ℝ)) ^ l) := by ring
    _ = γ i j * ∑' l : ℕ, (gDeg j : ℝ) * (b l * (n j / (gDeg j : ℝ)) ^ l) := by rw [htsum]
    _ = γ i j * ∑' l : ℕ, b l * (n j ^ l / (gDeg j : ℝ) ^ ((l : ℤ) - 1)) := by
        congr 1
        refine congr_arg tsum (funext fun l ↦ gDeg_mul_term_eq (gDeg j : ℝ) hgj (b l) (n j) l)

/-- Specializing the power-series coefficients to a single unit weight `Pi.single m 1` at index
`m` recovers the monomial non-linear Haldane effective degeneracy. -/
theorem powerSeriesDegeneracy_monomial (g : ι → ℝ) (γ : ι → ι → ℝ) (n : ι → ℝ) (m : ℕ) (i : ι) :
    powerSeriesDegeneracy g γ (Pi.single m 1) n i = nonlinearHaldaneDegeneracy g γ n m i := by
  classical
  rw [powerSeriesDegeneracy_apply, nonlinearHaldaneDegeneracy_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsingle : (fun l : ℕ ↦ (Pi.single m (1 : ℝ) : ℕ → ℝ) l * (n j ^ l / g j ^ ((l : ℤ) - 1))) =
      (Pi.single m (n j ^ m / g j ^ ((m : ℤ) - 1)) : ℕ → ℝ) := by
    ext l
    by_cases hl : l = m <;> simp [hl]
  rw [hsingle, tsum_pi_single]

/-- Negative-exponent ($l < 0$) Laurent power-series analysis (`CFES_part2.tex`, line 198):
for strictly positive level populations $n_j \ne 0$ and $g_j > 0$, equal-a-priori state occupation
algebraically eliminates the $k$-summand term-by-term; hence the obstruction noted in Section 4
is the singularity at $n_j = 0$ rather than algebraic non-reduction at $n_j > 0$. -/
theorem powerSeriesNegStateDegeneracy_eq_modified (gDeg : ι → ℕ) (γ : ι → ι → ℝ) (cNeg : ℕ → ℝ)
    (n : ι → ℝ) (nState : ∀ j : ι, Fin (gDeg j) → ℝ)
    (hEq : IsEqualAPriori gDeg n nState) (hg : ∀ j, 0 < gDeg j) (hn : ∀ j, n j ≠ 0) (i : ι) :
    powerSeriesNegStateDegeneracy gDeg γ cNeg nState i =
      powerSeriesNegDegeneracy (fun j ↦ (gDeg j : ℝ)) γ cNeg n i := by
  rw [powerSeriesNegStateDegeneracy_apply, powerSeriesNegDegeneracy_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hgj : (gDeg j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hg j).ne'
  have hnj : n j ≠ 0 := hn j
  have hinner : ∀ k : Fin (gDeg j),
      γ i j * (∑' p : ℕ, cNeg (p + 1) * nState j k ^ (-(p + 1 : ℤ))) =
        γ i j * (∑' p : ℕ, cNeg (p + 1) * (n j / (gDeg j : ℝ)) ^ (-(p + 1 : ℤ))) := by
    intro k
    rw [(isEqualAPriori_iff gDeg n nState).mp hEq j k]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have htsum : (gDeg j : ℝ) * ∑' p : ℕ, cNeg (p + 1) * (n j / (gDeg j : ℝ)) ^ (-(p + 1 : ℤ)) =
      ∑' p : ℕ, (gDeg j : ℝ) * (cNeg (p + 1) * (n j / (gDeg j : ℝ)) ^ (-(p + 1 : ℤ))) :=
    tsum_mul_left.symm
  calc
    (gDeg j : ℝ) * (γ i j * ∑' p : ℕ, cNeg (p + 1) * (n j / (gDeg j : ℝ)) ^ (-(p + 1 : ℤ)))
        = γ i j * ((gDeg j : ℝ) *
            ∑' p : ℕ, cNeg (p + 1) * (n j / (gDeg j : ℝ)) ^ (-(p + 1 : ℤ))) := by ring
    _ = γ i j * ∑' p : ℕ,
          (gDeg j : ℝ) * (cNeg (p + 1) * (n j / (gDeg j : ℝ)) ^ (-(p + 1 : ℤ))) := by rw [htsum]
    _ = γ i j * ∑' p : ℕ,
          cNeg (p + 1) * (n j ^ (-(p + 1 : ℤ)) / (gDeg j : ℝ) ^ (-(p + 1 : ℤ) - 1)) := by
        congr 1
        refine congr_arg tsum (funext fun p ↦ ?_)
        rw [div_zpow, zpow_sub_one₀ hgj (-(p + 1 : ℤ))]
        field_simp [hgj, zpow_ne_zero (-(p + 1 : ℤ)) hnj]

/-- Singularity of the $l = -1$ negative-exponent Laurent correlation model as $n_i \to 0^+$
(`CFES_part2.tex`, line 198): for a single-pole $c_1 > 0$ (`cNeg 1 = c1`, $c_{p+1} = 0$ for
$p \ge 1$) with repulsive diagonal coupling $\gamma = c > 0$ and $g_i > 0$,
`powerSeriesNegDegeneracy` diverges to $-\infty$ as $x \to 0^+$. -/
theorem powerSeriesNegDegeneracy_singular_at_zero [DecidableEq ι]
    (g : ι → ℝ) (c c1 : ℝ) (i : ι) (hg : 0 < g i) (hc : 0 < c) (hc1 : 0 < c1) :
    let cNeg : ℕ → ℝ := fun k ↦ if k = 1 then c1 else 0
    Tendsto (fun x : ℝ ↦ powerSeriesNegDegeneracy g (diagCoupling c) cNeg (fun _ ↦ x) i)
      (nhdsWithin 0 (Set.Ioi 0)) atBot := by
  intro cNeg
  have hsingle : ∀ x : ℝ,
      (∑' p : ℕ, cNeg (p + 1) * (x ^ (-(p + 1 : ℤ)) / g i ^ (-(p + 1 : ℤ) - 1))) =
        c1 * (x⁻¹ / g i ^ (-2 : ℤ)) := by
    intro x
    rw [tsum_eq_single 0]
    · simp only [cNeg, ↓reduceIte, Nat.cast_zero, zero_add, zpow_neg_one]
      norm_num
    · intro p hp
      have hp1 : p + 1 ≠ 1 := by omega
      simp only [cNeg, hp1, ↓reduceIte, zero_mul]
  have heq : (fun x : ℝ ↦ powerSeriesNegDegeneracy g (diagCoupling c) cNeg (fun _ ↦ x) i) =
      fun x : ℝ ↦ g i + -((c * c1 * g i ^ 2) * x⁻¹) := by
    ext x
    simp only [powerSeriesNegDegeneracy_apply]
    have hsum : (∑ j : ι, diagCoupling c i j *
          ∑' p : ℕ, cNeg (p + 1) * (x ^ (-(p + 1 : ℤ)) / g j ^ (-(p + 1 : ℤ) - 1))) =
        c * (c1 * (x⁻¹ / g i ^ (-2 : ℤ))) := by
      rw [Finset.sum_eq_single i]
      · simp only [diagCoupling_self, hsingle]
      · intro j _ hji
        simp [diagCoupling_of_ne c hji.symm]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    rw [hsum]
    have hpow : g i ^ (-2 : ℤ) = (g i ^ 2)⁻¹ := by
      change g i ^ (-(2 : ℕ) : ℤ) = (g i ^ 2)⁻¹
      rw [zpow_neg, zpow_natCast]
    rw [hpow, div_inv_eq_mul]
    ring
  rw [heq]
  have hpos : 0 < c * c1 * g i ^ 2 := by positivity
  exact tendsto_const_nhds.add_atBot
    (tendsto_neg_atTop_atBot.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop hpos))

end PowerSeriesElimination

section PowerSeriesDifferentiation

private lemma summable_nat_add_one_mul_geom {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun l : ℕ ↦ ((l : ℝ) + 1) * q ^ l) := by
  have hgeom : Summable (fun l : ℕ ↦ q ^ l) := summable_geometric_of_lt_one hq0 hq1
  have hq_norm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0]
  have hlin : Summable (fun l : ℕ ↦ (l : ℝ) * q ^ l) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hq_norm
  have hsum : (fun l : ℕ ↦ ((l : ℝ) + 1) * q ^ l) =
      fun l : ℕ ↦ (l : ℝ) * q ^ l + q ^ l := by
    ext l
    ring
  rw [hsum]
  exact hlin.add hgeom

private lemma summable_maj_deriv {b : ℕ → ℝ} {R r : ℝ} (hR0 : 0 < R) (hr0 : 0 ≤ r) (hrR : r < R)
    (hR : Summable (fun l : ℕ ↦ |b l| * R ^ l)) :
    Summable (fun l : ℕ ↦ ((l : ℝ) + 1) * |b l| * r ^ l) := by
  have hq0 : 0 ≤ r / R := div_nonneg hr0 hR0.le
  have hq1 : r / R < 1 := (div_lt_one hR0).mpr hrR
  have hq_sum := summable_nat_add_one_mul_geom hq0 hq1
  have hq_bdd : ∃ C : ℝ, ∀ l : ℕ, ((l : ℝ) + 1) * (r / R) ^ l ≤ C :=
    ⟨∑' l : ℕ, ((l : ℝ) + 1) * (r / R) ^ l, fun l ↦
      hq_sum.le_tsum l (fun k _ ↦ by positivity)⟩
  obtain ⟨C, hC⟩ := hq_bdd
  have hC0 : 0 ≤ C := le_trans (by positivity) (hC 0)
  refine Summable.of_nonneg_of_le (fun l ↦ by positivity) (fun l ↦ ?_) (hR.mul_left C)
  have hR_ne : R ≠ 0 := hR0.ne'
  have hrew : ((l : ℝ) + 1) * |b l| * r ^ l =
      (|b l| * R ^ l) * (((l : ℝ) + 1) * (r / R) ^ l) := by
    rw [div_pow]
    field_simp [hR_ne]
  rw [hrew, mul_comm C]
  exact mul_le_mul_of_nonneg_left (hC l) (by positivity)

private lemma summable_maj_val {b : ℕ → ℝ} {R x : ℝ} (hx : |x| < R)
    (hR : Summable (fun l : ℕ ↦ |b l| * R ^ l)) :
    Summable (fun l : ℕ ↦ b l * x ^ l) := by
  refine Summable.of_norm_bounded hR fun l ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  gcongr

/-- Term-by-term differentiation of the generating power series $t \sum_{l=0}^{\infty} b_l t^l$
inside its disk of absolute convergence $|x| < R$: the series $\sum_{l=0}^{\infty} (l + 1) b_l x^l$
is summable and equals the derivative at $x$. -/
theorem hasDerivAt_powerSeriesGenerating {b : ℕ → ℝ} {R x : ℝ} (hR : 0 < R) (hx : |x| < R)
    (hb : Summable (fun l : ℕ ↦ |b l| * R ^ l)) :
    HasDerivAt (fun t : ℝ ↦ t * ∑' l : ℕ, b l * t ^ l)
      (∑' l : ℕ, ((l : ℝ) + 1) * b l * x ^ l) x ∧
      Summable (fun l : ℕ ↦ ((l : ℝ) + 1) * b l * x ^ l) := by
  set r := (|x| + R) / 2 with hr_def
  have hr0 : 0 < r := by linarith [abs_nonneg x]
  have hxr : |x| < r := by linarith
  have hrR : r < R := by linarith
  have hu : Summable (fun l : ℕ ↦ ((l : ℝ) + 1) * |b l| * r ^ l) :=
    summable_maj_deriv hR hr0.le hrR hb
  have h0 : Summable (fun l : ℕ ↦ b l * (0 : ℝ) ^ (l + 1)) := by
    simp [summable_zero]
  have hx_mem : x ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact hxr
  have hfun : ∀ t : ℝ, ∑' l : ℕ, b l * t ^ (l + 1) = t * ∑' l : ℕ, b l * t ^ l := by
    intro t
    rw [← tsum_mul_left]
    refine congr_arg tsum (funext fun l ↦ ?_)
    rw [pow_succ']
    ring
  have hd := hasDerivAt_tsum_of_isPreconnected
    (g := fun (l : ℕ) (y : ℝ) ↦ b l * y ^ (l + 1))
    (g' := fun (l : ℕ) (y : ℝ) ↦ ((l : ℝ) + 1) * b l * y ^ l) hu Metric.isOpen_ball
    (convex_ball (0 : ℝ) r).isPreconnected
    (fun (l : ℕ) (y : ℝ) _ ↦ ?_) (fun (l : ℕ) (y : ℝ) hy ↦ ?_)
    (Metric.mem_ball_self hr0) h0 hx_mem
  · refine ⟨hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ (hfun t).symm), ?_⟩
    refine Summable.of_norm_bounded hu fun l ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg (by positivity)]
    gcongr
  · convert (hasDerivAt_pow (l + 1) y).const_mul (b l) using 1
    push_cast
    ring
  · rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy
    have hyr : |y| ≤ r := hy.le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg (by positivity)]
    gcongr

private lemma hasDerivAt_powerSeries_ratio {b : ℕ → ℝ} {R g_i x : ℝ}
    (hR : 0 < R) (hg : 0 < g_i) (hx : |x / g_i| < R)
    (hb : Summable (fun l : ℕ ↦ |b l| * R ^ l)) :
    HasDerivAt (fun t : ℝ ↦ ∑' l : ℕ, b l * (t / g_i) ^ l)
      ((∑' l : ℕ, ((l : ℝ) + 1) * b (l + 1) * (x / g_i) ^ l) / g_i) x ∧
      (x / g_i) * (∑' l : ℕ, ((l : ℝ) + 1) * b (l + 1) * (x / g_i) ^ l) =
        ∑' l : ℕ, (l : ℝ) * b l * (x / g_i) ^ l := by
  set r := (|x / g_i| + R) / 2 with hr_def
  have hr0 : 0 < r := by linarith [abs_nonneg (x / g_i)]
  have hxr : |x / g_i| < r := by linarith
  have hrR : r < R := by linarith
  have hu_base : Summable (fun l : ℕ ↦ ((l : ℝ) + 1) * |b l| * r ^ l) :=
    summable_maj_deriv hR hr0.le hrR hb
  have hu_shift : Summable (fun l : ℕ ↦ ((l : ℝ) + 1) * |b (l + 1)| * r ^ l) := by
    have hmul : Summable (fun l : ℕ ↦ (((l : ℝ) + 1) * |b (l + 1)| * r ^ l) * r) := by
      refine Summable.of_nonneg_of_le (fun l ↦ by positivity) (fun l ↦ ?_)
        ((summable_nat_add_iff 1).mpr hu_base)
      have hl : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
      have h1 : (((l : ℝ) + 1) * |b (l + 1)| * r ^ l) * r =
          ((l : ℝ) + 1) * |b (l + 1)| * r ^ (l + 1) := by rw [pow_succ]; ring
      have h2 : (((l + 1 : ℕ) : ℝ) + 1) * |b (l + 1)| * r ^ (l + 1) =
          (((l : ℝ) + 1) + 1) * |b (l + 1)| * r ^ (l + 1) := by push_cast; ring
      rw [h1, h2]
      gcongr
      linarith
    exact (summable_mul_right_iff hr0.ne').mp hmul
  have h0 : Summable (fun l : ℕ ↦ b (l + 1) * (0 : ℝ) ^ (l + 1)) := by
    simp [summable_zero]
  have hx_mem : x / g_i ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact hxr
  have hd_u := hasDerivAt_tsum_of_isPreconnected
    (g := fun (l : ℕ) (u : ℝ) ↦ b (l + 1) * u ^ (l + 1))
    (g' := fun (l : ℕ) (u : ℝ) ↦ ((l : ℝ) + 1) * b (l + 1) * u ^ l)
    hu_shift Metric.isOpen_ball (convex_ball (0 : ℝ) r).isPreconnected
    (fun (l : ℕ) (u : ℝ) _ ↦ ?_) (fun (l : ℕ) (u : ℝ) hu ↦ ?_)
    (Metric.mem_ball_self hr0) h0 hx_mem
  · have hlin : HasDerivAt (fun t : ℝ ↦ t / g_i) (1 / g_i) x :=
      (hasDerivAt_id' x).div_const g_i
    have hcomp : HasDerivAt
        (fun t : ℝ ↦ b 0 + ∑' l : ℕ, b (l + 1) * (t / g_i) ^ (l + 1))
        ((∑' l : ℕ, ((l : ℝ) + 1) * b (l + 1) * (x / g_i) ^ l) / g_i) x := by
      have h1 := (hd_u.comp x hlin).const_add (b 0)
      refine h1.congr_deriv ?_
      ring
    set δ : ℝ := g_i * (r - |x / g_i|)
    have hδ : 0 < δ := mul_pos hg (sub_pos.mpr hxr)
    have hev : (fun t : ℝ ↦ ∑' l : ℕ, b l * (t / g_i) ^ l) =ᶠ[nhds x]
        fun t : ℝ ↦ b 0 + ∑' l : ℕ, b (l + 1) * (t / g_i) ^ (l + 1) := by
      refine Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds x hδ) fun t ht ↦ ?_
      rw [Metric.mem_ball, Real.dist_eq] at ht
      have ht_div : |t / g_i| < r := by
        have htri : |t / g_i| ≤ |x / g_i| + |(t - x) / g_i| := by
          have : t / g_i = x / g_i + (t - x) / g_i := by ring
          rw [this]
          exact abs_add_le _ _
        have hdiff : |(t - x) / g_i| < r - |x / g_i| := by
          rw [abs_div, abs_of_pos hg, div_lt_iff₀ hg]
          linarith
        linarith
      have hs : Summable (fun l : ℕ ↦ b l * (t / g_i) ^ l) :=
        summable_maj_val (lt_trans ht_div hrR) hb
      have hsplit := ((hasSum_nat_add_iff' 1).mpr hs.hasSum).tsum_eq
      simp only [Finset.sum_range_one, pow_zero, mul_one] at hsplit
      linarith
    refine ⟨hcomp.congr_of_eventuallyEq hev, ?_⟩
    have hsum_deriv : Summable (fun l : ℕ ↦ ((l : ℝ) + 1) * b (l + 1) * (x / g_i) ^ l) := by
      refine Summable.of_norm_bounded hu_shift fun l ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg (by positivity)]
      gcongr
    have hsum_shift : Summable (fun l : ℕ ↦ (l : ℝ) * b l * (x / g_i) ^ l) := by
      refine Summable.of_norm_bounded hu_base fun l ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg l)]
      have hl : (l : ℝ) ≤ (l : ℝ) + 1 := by linarith
      gcongr
    have hsplit_shift := ((hasSum_nat_add_iff' 1).mpr hsum_shift.hasSum).tsum_eq
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero] at hsplit_shift
    rw [← tsum_mul_left, ← hsplit_shift]
    refine congr_arg tsum (funext fun l ↦ ?_)
    push_cast
    rw [pow_succ']
    ring
  · have hp := (hasDerivAt_pow (l + 1) u).const_mul (b (l + 1))
    refine hp.congr_deriv ?_
    push_cast
    ring
  · rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hu
    have hur : |u| ≤ r := hu.le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg (by positivity)]
    gcongr

/-- Partial derivative of the diagonal power-series effective degeneracy
$\tilde{g}_i = g_i - \gamma_0 \sum_{l=0}^\infty b_l (n_i^l / g_i^{l - 1})$ with respect to $n_i$
inside the disk of convergence $|n_i / g_i| < R$. -/
theorem hasDerivAt_powerSeriesDegeneracy_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ι → ℝ) (γ₀ : ℝ) (b : ℕ → ℝ) (n : ι → ℝ) (i : ι) {R : ℝ}
    (hR : 0 < R) (hgi : 0 < g i) (hx : |n i / g i| < R)
    (hb : Summable (fun l : ℕ ↦ |b l| * R ^ l)) :
    HasDerivAt
      (fun x : ℝ ↦ powerSeriesDegeneracy g (diagCoupling γ₀) b (Function.update n i x) i)
      (-γ₀ * (∑' l : ℕ, ((l : ℝ) + 1) * b (l + 1) * (n i / g i) ^ l)) (n i) := by
  obtain ⟨hd, _⟩ := hasDerivAt_powerSeries_ratio hR hgi hx hb
  have hrew :
      (fun x : ℝ ↦ powerSeriesDegeneracy g (diagCoupling γ₀) b (Function.update n i x) i) =
        fun x : ℝ ↦ g i - γ₀ * (g i * ∑' l : ℕ, b l * (x / g i) ^ l) := by
    ext x
    simp only [powerSeriesDegeneracy_apply]
    rw [Finset.sum_eq_single i]
    · simp only [diagCoupling_self, Function.update_self]
      congr 1
      congr 1
      rw [← tsum_mul_left]
      exact tsum_congr fun l ↦ (gDeg_mul_term_eq (g i) hgi.ne' (b l) x l).symm
    · intro j _ hji
      simp [diagCoupling_of_ne γ₀ hji.symm]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  rw [hrew]
  have h1 := ((hd.const_mul (g i)).const_mul γ₀).const_sub (g i)
  refine h1.congr_deriv ?_
  field_simp [hgi.ne']

/-- Partial derivative of the power-series MaxEnt Lagrangian $\mathcal{L}_{\mathrm{ps}}(\nu)$ with
respect to $\nu_i$ for diagonal self-correlation $\gamma_{ij} = \gamma_0 \delta_{ij}$
(`sect:extended`, lines 198–203). -/
theorem hasDerivAt_powerSeriesMaxEntLagrangian_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g ε : ι → ℝ) (γ₀ : ℝ) (b : ℕ → ℝ) (α β : ℝ) (n : ι → ℝ) (i : ι) {R : ℝ}
    (hR : 0 < R) (hg : ∀ k, 0 < g k) (hni : 0 < n i)
    (hdeg : 0 < powerSeriesDegeneracy g (diagCoupling γ₀) b n i)
    (hx : |n i / g i| < R) (hb : Summable (fun l : ℕ ↦ |b l| * R ^ l)) :
    HasDerivAt
      (fun x : ℝ ↦
        powerSeriesMaxEntLagrangian g ε (diagCoupling γ₀) b α β (Function.update n i x))
      (Real.log (g i / n i) +
        Real.log (powerSeriesDegeneracy g (diagCoupling γ₀) b n i / g i) -
        (n i * γ₀ * ∑' l : ℕ, ((l : ℝ) + 1) * b (l + 1) * (n i / g i) ^ l) /
          powerSeriesDegeneracy g (diagCoupling γ₀) b n i - (α + β * ε i))
      (n i) := by
  have hWid := hasDerivAt_stirlingLogIdealMB g n i (hg i) hni
  have hdeg_i := hasDerivAt_powerSeriesDegeneracy_diag g γ₀ b n i hR (hg i) hx hb
  have hsum_ent :
      HasDerivAt
        (fun x : ℝ ↦
          ∑ k : ι, Function.update n i x k *
            Real.log (powerSeriesDegeneracy g (diagCoupling γ₀) b (Function.update n i x) k / g k))
        (Real.log (powerSeriesDegeneracy g (diagCoupling γ₀) b n i / g i) -
          (n i * γ₀ * ∑' l : ℕ, ((l : ℝ) + 1) * b (l + 1) * (n i / g i) ^ l) /
            powerSeriesDegeneracy g (diagCoupling γ₀) b n i)
        (n i) := by
    have hterm : ∀ k ∈ (Finset.univ : Finset ι),
        HasDerivAt
          (fun x : ℝ ↦
            Function.update n i x k *
              Real.log
                (powerSeriesDegeneracy g (diagCoupling γ₀) b (Function.update n i x) k / g k))
          (if k = i then
            Real.log (powerSeriesDegeneracy g (diagCoupling γ₀) b n i / g i) -
              (n i * γ₀ * ∑' l : ℕ, ((l : ℝ) + 1) * b (l + 1) * (n i / g i) ^ l) /
                powerSeriesDegeneracy g (diagCoupling γ₀) b n i
          else 0) (n i) := by
      intro k _
      by_cases hki : k = i
      · subst hki
        have hdiv : HasDerivAt
            (fun x : ℝ ↦
              powerSeriesDegeneracy g (diagCoupling γ₀) b (Function.update n k x) k / g k)
            ((-γ₀ * (∑' l : ℕ, ((l : ℝ) + 1) * b (l + 1) * (n k / g k) ^ l)) / g k) (n k) :=
          hdeg_i.div_const (g k)
        have hne : powerSeriesDegeneracy g (diagCoupling γ₀) b (Function.update n k (n k)) k / g k ≠
            0 := by
          rw [Function.update_eq_self]
          exact div_ne_zero hdeg.ne' (hg k).ne'
        have hlog := hdiv.log hne
        rw [Function.update_eq_self] at hlog
        have hid : HasDerivAt (fun x : ℝ ↦ Function.update n k x k) 1 (n k) := by
          simp only [Function.update_self]
          exact hasDerivAt_id' (n k)
        have hmul := hid.fun_mul hlog
        simp only [↓reduceIte]
        refine hmul.congr_deriv ?_
        simp only [Function.update_eq_self]
        have hgk : g k ≠ 0 := (hg k).ne'
        have hdk : powerSeriesDegeneracy g (diagCoupling γ₀) b n k ≠ 0 := hdeg.ne'
        field_simp [hgk, hdk]
        ring
      · have hconst :
            (fun x : ℝ ↦
              Function.update n i x k *
                Real.log
                  (powerSeriesDegeneracy g (diagCoupling γ₀) b (Function.update n i x) k / g k)) =
            fun _ : ℝ ↦ n k * Real.log (powerSeriesDegeneracy g (diagCoupling γ₀) b n k / g k) := by
          ext x
          have hdeg_k :
              powerSeriesDegeneracy g (diagCoupling γ₀) b (Function.update n i x) k =
                powerSeriesDegeneracy g (diagCoupling γ₀) b n k := by
            simp only [powerSeriesDegeneracy_apply]
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hji : j = i
            · subst hji
              simp [diagCoupling_of_ne γ₀ hki]
            · simp [Function.update_of_ne hji]
          rw [Function.update_of_ne hki, hdeg_k]
        rw [hconst]
        simpa [hki] using
          hasDerivAt_const (n i)
            (n k * Real.log (powerSeriesDegeneracy g (diagCoupling γ₀) b n k / g k))
    simpa using HasDerivAt.fun_sum hterm
  have hsumN : HasDerivAt (fun x ↦ α * ∑ k : ι, Function.update n i x k) α (n i) := by
    have hterm : ∀ k ∈ (Finset.univ : Finset ι),
        HasDerivAt (fun x ↦ Function.update n i x k) (if k = i then 1 else 0) (n i) := by
      intro k _
      by_cases hki : k = i
      · subst hki
        simp only [Function.update_self, ↓reduceIte]
        exact hasDerivAt_id' (n k)
      · simpa only [Function.update_of_ne hki, hki, ↓reduceIte] using hasDerivAt_const (n i) (n k)
    simpa only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one] using
      (HasDerivAt.fun_sum hterm).const_mul α
  have hsumE : HasDerivAt (fun x ↦ β * ∑ k : ι, ε k * Function.update n i x k) (β * ε i) (n i) := by
    have hterm : ∀ k ∈ (Finset.univ : Finset ι),
        HasDerivAt (fun x ↦ ε k * Function.update n i x k) (if k = i then ε i else 0) (n i) := by
      intro k _
      by_cases hki : k = i
      · subst hki
        simp only [Function.update_self, ↓reduceIte]
        simpa only [mul_one] using (hasDerivAt_id' (n k)).const_mul (ε k)
      · simpa only [Function.update_of_ne hki, hki, ↓reduceIte] using
          hasDerivAt_const (n i) (ε k * n k)
    simpa only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using
      (HasDerivAt.fun_sum hterm).const_mul β
  have htot := ((hWid.fun_add hsum_ent).sub hsumN).sub hsumE
  refine htot.congr_deriv ?_
  ring

/-- MaxEnt stationarity and dilute approximation error bound for the self-correlating power-series
CFES distribution (`eqn:power_series_corr_distribution`, lines 198–203): from
$\partial \mathcal{L}_{\mathrm{ps}} / \partial n_i = 0$ inside $|n_i / g_i| < R$, exponentiating
gives $n_i = \tilde{g}_i e^{-(\alpha + \beta \epsilon_i)} e^{-C_i}$ with
$C_i = n_i \gamma_0 \sum_{l=0}^\infty (l + 1) b_{l+1} (n_i / g_i)^l / \tilde{g}_i$, and the
linearized `IsPowerSeriesCFESSolution` expression approximates $n_i$ within
$\tilde{g}_i e^{-(\alpha + \beta \epsilon_i)} (C_i^2 e^{|C_i|} / 2)$. -/
theorem powerSeries_maxEnt_dilute_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g ε n : ι → ℝ) (γ₀ : ℝ) (b : ℕ → ℝ) (α β : ℝ) (i : ι) {R : ℝ}
    (hR : 0 < R) (hg : ∀ k, 0 < g k) (hni : 0 < n i)
    (hdeg : 0 < powerSeriesDegeneracy g (diagCoupling γ₀) b n i)
    (hx : |n i / g i| < R) (hb : Summable (fun l : ℕ ↦ |b l| * R ^ l))
    (hstat : deriv (fun x : ℝ ↦
      powerSeriesMaxEntLagrangian g ε (diagCoupling γ₀) b α β (Function.update n i x)) (n i) = 0) :
    let tildeG := powerSeriesDegeneracy g (diagCoupling γ₀) b n i
    let C := (n i * γ₀ * ∑' l : ℕ, ((l : ℝ) + 1) * b (l + 1) * (n i / g i) ^ l) / tildeG
    n i = tildeG * Real.exp (-(α + β * ε i)) * Real.exp (-C) ∧
      |n i - g i * Real.exp (-(α + β * ε i)) *
        (1 - γ₀ * (∑' l : ℕ, ((l : ℝ) + 1) * b l * (n i ^ l / g i ^ l)))| ≤
        tildeG * Real.exp (-(α + β * ε i)) * (C ^ 2 * Real.exp |C| / 2) := by
  intro tildeG C
  have hgi : 0 < g i := hg i
  have hd := hasDerivAt_powerSeriesMaxEntLagrangian_diag g ε γ₀ b α β n i hR hg hni hdeg hx hb
  rw [hd.deriv] at hstat
  have hlog : Real.log (g i / n i) = (α + β * ε i) - Real.log (tildeG / g i) + C := by
    dsimp only [tildeG, C]
    linarith
  have hexp : Real.exp (Real.log (g i / n i)) =
      Real.exp ((α + β * ε i) - Real.log (tildeG / g i) + C) := congrArg Real.exp hlog
  rw [Real.exp_log (div_pos hgi hni), Real.exp_add, Real.exp_sub,
    Real.exp_log (div_pos hdeg hgi)] at hexp
  have hni_eq : n i = tildeG * Real.exp (-(α + β * ε i)) * Real.exp (-C) := by
    rw [Real.exp_neg, Real.exp_neg]
    have hni' : n i ≠ 0 := hni.ne'
    have hgi' : g i ≠ 0 := hgi.ne'
    have hdi' : tildeG ≠ 0 := hdeg.ne'
    have hexp_pos : Real.exp (α + β * ε i) ≠ 0 := Real.exp_ne_zero _
    have hexpC_pos : Real.exp C ≠ 0 := Real.exp_ne_zero _
    calc
      n i = g i / (g i / n i) := by field_simp
      _ = g i / (Real.exp (α + β * ε i) / (tildeG / g i) * Real.exp C) := by rw [hexp]
      _ = tildeG * (Real.exp (α + β * ε i))⁻¹ * (Real.exp C)⁻¹ := by field_simp
  refine ⟨hni_eq, ?_⟩
  obtain ⟨_, hshift⟩ := hasDerivAt_powerSeries_ratio hR hgi hx hb
  have htilde_eq :
      tildeG / g i = 1 - γ₀ * (∑' l : ℕ, b l * (n i / g i) ^ l) := by
    dsimp only [tildeG]
    simp only [powerSeriesDegeneracy_apply]
    rw [Finset.sum_eq_single i]
    · simp only [diagCoupling_self]
      have hterm :
          (∑' l : ℕ, b l * (n i ^ l / g i ^ ((l : ℤ) - 1))) =
            g i * ∑' l : ℕ, b l * (n i / g i) ^ l := by
        rw [← tsum_mul_left]
        refine congr_arg tsum (funext fun l ↦ ?_)
        exact (gDeg_mul_term_eq (g i) hgi.ne' (b l) (n i) l).symm
      rw [hterm]
      field_simp [hgi.ne']
    · intro j _ hji
      simp [diagCoupling_of_ne γ₀ hji.symm]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  have hsum_all :
      (∑' l : ℕ, ((l : ℝ) + 1) * b l * (n i ^ l / g i ^ l)) =
        (∑' l : ℕ, b l * (n i / g i) ^ l) +
          (∑' l : ℕ, (l : ℝ) * b l * (n i / g i) ^ l) := by
    have hs1 : Summable (fun l : ℕ ↦ b l * (n i / g i) ^ l) := summable_maj_val hx hb
    have hr_R : (|n i / g i| + R) / 2 < R := by linarith
    have hle_mid : |n i / g i| ≤ (|n i / g i| + R) / 2 := by linarith
    have hu_mid := summable_maj_deriv hR (by positivity) hr_R hb
    have hs2 : Summable (fun l : ℕ ↦ (l : ℝ) * b l * (n i / g i) ^ l) := by
      refine Summable.of_norm_bounded hu_mid fun l ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg l)]
      have hl : (l : ℝ) ≤ (l : ℝ) + 1 := by linarith
      gcongr
    rw [← hs1.tsum_add hs2]
    refine congr_arg tsum (funext fun l ↦ ?_)
    rw [div_pow]
    ring
  have hrhs_eq :
      g i * Real.exp (-(α + β * ε i)) *
          (1 - γ₀ * (∑' l : ℕ, ((l : ℝ) + 1) * b l * (n i ^ l / g i ^ l))) =
        tildeG * Real.exp (-(α + β * ε i)) * (1 - C) := by
    have hfac :
        1 - γ₀ * (∑' l : ℕ, ((l : ℝ) + 1) * b l * (n i ^ l / g i ^ l)) =
          (tildeG / g i) * (1 - C) := by
      rw [hsum_all, ← hshift]
      have hC_prod : (tildeG / g i) * C =
          γ₀ * ((n i / g i) * (∑' l : ℕ, ((l : ℝ) + 1) * b (l + 1) * (n i / g i) ^ l)) := by
        dsimp only [C]
        have hgi' : g i ≠ 0 := hgi.ne'
        have hdi' : tildeG ≠ 0 := hdeg.ne'
        field_simp [hgi', hdi']
      calc
        1 - γ₀ * ((∑' l : ℕ, b l * (n i / g i) ^ l) +
            (n i / g i) * (∑' l : ℕ, ((l : ℝ) + 1) * b (l + 1) * (n i / g i) ^ l))
          = (1 - γ₀ * (∑' l : ℕ, b l * (n i / g i) ^ l)) -
              γ₀ * ((n i / g i) * (∑' l : ℕ, ((l : ℝ) + 1) * b (l + 1) * (n i / g i) ^ l)) := by
              ring
        _ = (tildeG / g i) - (tildeG / g i) * C := by rw [← htilde_eq, ← hC_prod]
        _ = (tildeG / g i) * (1 - C) := by ring
    rw [hfac]
    have hgi' : g i ≠ 0 := hgi.ne'
    field_simp [hgi']
  conv_lhs =>
    arg 1
    arg 1
    rw [hni_eq]
  conv_lhs =>
    arg 1
    arg 2
    rw [hrhs_eq]
  have hsub :
      tildeG * Real.exp (-(α + β * ε i)) * Real.exp (-C) -
          tildeG * Real.exp (-(α + β * ε i)) * (1 - C) =
        (tildeG * Real.exp (-(α + β * ε i))) * (Real.exp (-C) - (1 - C)) := by
    ring
  rw [hsub, abs_mul, abs_of_pos (mul_pos hdeg (Real.exp_pos _))]
  have hrem := abs_exp_sub_one_sub_add_le (-C)
  rw [neg_sq, abs_neg] at hrem
  exact mul_le_mul_of_nonneg_left hrem (mul_pos hdeg (Real.exp_pos _)).le

end PowerSeriesDifferentiation

section PowerSeriesOccupancyAndExponential

/-- Maximum occupancy characterization for the power-series correlation model when $\gamma > 0$
(`eqn:max_occupancy_power_series`, line 208): for a summable series, the prefactor
$1 - \gamma \sum_{l=0}^\infty (l + 1) b_l n_c^l$ is non-negative if and only if
$\sum_{l=0}^\infty (l + 1) b_l n_c^l \le 1 / \gamma$. -/
theorem powerSeries_maxOccupancy_iff (b : ℕ → ℝ) (γ n_c : ℝ) (hγ : 0 < γ)
    (_hSum : Summable (fun l : ℕ ↦ ((l : ℝ) + 1) * b l * n_c ^ l)) :
    0 ≤ 1 - γ * (∑' l : ℕ, ((l : ℝ) + 1) * b l * n_c ^ l) ↔
      (∑' l : ℕ, ((l : ℝ) + 1) * b l * n_c ^ l) ≤ 1 / γ := by
  rw [sub_nonneg, mul_comm γ, ← le_div_iff₀ hγ]

/-- Monotonicity below maximum occupancy (`eqn:max_occupancy_power_series` $\to$
`eqn:power_series_corr_distribution`): when $b_l \ge 0$, $\gamma > 0$, $0 \le n_i / g_i \le n_c$,
and $\sum_{l=0}^\infty (l + 1) b_l n_c^l \le 1 / \gamma$, the power-series series at $n_i / g_i$
converges and the `IsPowerSeriesCFESSolution` prefactor is non-negative. -/
theorem powerSeries_prefactor_nonneg_of_le_maxOccupancy (b : ℕ → ℝ) (γ g_i n_i n_c : ℝ)
    (hγ : 0 < γ) (hb : ∀ l : ℕ, 0 ≤ b l) (hgi : 0 < g_i) (hni0 : 0 ≤ n_i)
    (hnc : n_i / g_i ≤ n_c)
    (hSum : Summable (fun l : ℕ ↦ ((l : ℝ) + 1) * b l * n_c ^ l))
    (hMax : (∑' l : ℕ, ((l : ℝ) + 1) * b l * n_c ^ l) ≤ 1 / γ) :
    Summable (fun l : ℕ ↦ ((l : ℝ) + 1) * b l * (n_i ^ l / g_i ^ l)) ∧
      0 ≤ 1 - γ * (∑' l : ℕ, ((l : ℝ) + 1) * b l * (n_i ^ l / g_i ^ l)) := by
  have hy0 : 0 ≤ n_i / g_i := div_nonneg hni0 hgi.le
  have hle_term : ∀ l : ℕ,
      ((l : ℝ) + 1) * b l * (n_i ^ l / g_i ^ l) ≤ ((l : ℝ) + 1) * b l * n_c ^ l := by
    intro l
    rw [← div_pow]
    have hcoeff : 0 ≤ ((l : ℝ) + 1) * b l := mul_nonneg (by positivity) (hb l)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy0 hnc l) hcoeff
  have hSum_y : Summable (fun l : ℕ ↦ ((l : ℝ) + 1) * b l * (n_i ^ l / g_i ^ l)) :=
    Summable.of_nonneg_of_le
      (fun l ↦ mul_nonneg (mul_nonneg (by positivity) (hb l))
        (div_nonneg (pow_nonneg hni0 l) (pow_nonneg hgi.le l))) hle_term hSum
  refine ⟨hSum_y, ?_⟩
  have htsum_le :
      (∑' l : ℕ, ((l : ℝ) + 1) * b l * (n_i ^ l / g_i ^ l)) ≤
        ∑' l : ℕ, ((l : ℝ) + 1) * b l * n_c ^ l :=
    hSum_y.tsum_le_tsum hle_term hSum
  have hmul : γ * (∑' l : ℕ, ((l : ℝ) + 1) * b l * (n_i ^ l / g_i ^ l)) ≤ 1 := by
    calc
      γ * (∑' l : ℕ, ((l : ℝ) + 1) * b l * (n_i ^ l / g_i ^ l))
        ≤ γ * (∑' l : ℕ, ((l : ℝ) + 1) * b l * n_c ^ l) :=
            mul_le_mul_of_nonneg_left htsum_le hγ.le
      _ ≤ γ * (1 / γ) := mul_le_mul_of_nonneg_left hMax hγ.le
      _ = 1 := mul_one_div_cancel hγ.ne'
  linarith

/-- Decay of power-series coefficients (`CFES_part2.tex`, line 212): whenever the critical
occupancy satisfies $n_c \ge 1$ and $\sum_{l=0}^\infty (l + 1) b_l n_c^l$ converges, necessarily
$b_l \to 0$ as $l \to \infty$. -/
theorem powerSeries_coeff_tendsto_zero (b : ℕ → ℝ) (n_c : ℝ) (hnc : 1 ≤ n_c)
    (hSum : Summable (fun l : ℕ ↦ ((l : ℝ) + 1) * b l * n_c ^ l)) :
    Tendsto b atTop (nhds 0) := by
  have hterm : Tendsto (fun l : ℕ ↦ ‖((l : ℝ) + 1) * b l * n_c ^ l‖) atTop (nhds 0) := by
    simpa only [norm_zero] using hSum.tendsto_atTop_zero.norm
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  refine squeeze_zero (fun l ↦ norm_nonneg (b l)) (fun l ↦ ?_) hterm
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (l : ℝ) + 1),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ n_c)]
  have h1 : (1 : ℝ) ≤ (l : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) l]
  have h2 : (1 : ℝ) ≤ n_c ^ l := one_le_pow₀ hnc
  calc
    |b l| = 1 * |b l| * 1 := by ring
    _ ≤ ((l : ℝ) + 1) * |b l| * n_c ^ l := by gcongr

/-- Equivalence between the power-series CFES distribution with $b_l = 1/(l+1)!$ and the
exponential CFES distribution (`eqn:exponential_distribution`, lines 214–219). -/
theorem exponentialModel_iff_powerSeries {ι : Type*} (g ε n : ι → ℝ) (α β γ : ℝ) :
    IsPowerSeriesCFESSolution g ε n (fun l : ℕ ↦ 1 / (Nat.factorial (l + 1) : ℝ)) α β γ ↔
      IsExponentialCFESSolution g ε n α β γ := by
  simp only [isPowerSeriesCFESSolution_iff, isExponentialCFESSolution_iff]
  refine forall_congr' fun i ↦ ?_
  have hsum :
      (∑' l : ℕ, ((l : ℝ) + 1) * (1 / (Nat.factorial (l + 1) : ℝ)) * (n i ^ l / g i ^ l)) =
        Real.exp (n i / g i) := by
    simpa only [div_pow] using expCoeff_tsum_eq_exp (n i / g i)
  rw [hsum]

/-- Evaluation of the diagonal power-series effective degeneracy for the exponential coefficients
$b_l = 1/(l+1)!$ at $n_i = 0$ ($\tilde{g}_i = g_i(1 - \gamma)$) and for $n_i \ne 0$
($\tilde{g}_i = g_i - \gamma (g_i^2 / n_i) (e^{n_i / g_i} - 1)$). -/
theorem exponentialDegeneracy_eq_powerSeries {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g n : ι → ℝ) (γ : ℝ) (i : ι) (hg : 0 < g i) :
    let bExp : ℕ → ℝ := fun l ↦ 1 / (Nat.factorial (l + 1) : ℝ)
    (n i = 0 → powerSeriesDegeneracy g (diagCoupling γ) bExp n i = g i * (1 - γ)) ∧
      (n i ≠ 0 →
        powerSeriesDegeneracy g (diagCoupling γ) bExp n i =
          g i - γ * g i ^ 2 / n i * (Real.exp (n i / g i) - 1)) := by
  intro bExp
  have hdiag :
      powerSeriesDegeneracy g (diagCoupling γ) bExp n i =
        g i - γ * (g i * ∑' l : ℕ, bExp l * (n i / g i) ^ l) := by
    simp only [powerSeriesDegeneracy_apply]
    rw [Finset.sum_eq_single i]
    · simp only [diagCoupling_self]
      congr 1
      congr 1
      rw [← tsum_mul_left]
      exact tsum_congr fun l ↦ (gDeg_mul_term_eq (g i) hg.ne' (bExp l) (n i) l).symm
    · intro j _ hji
      simp [diagCoupling_of_ne γ hji.symm]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  refine ⟨fun hn0 ↦ ?_, fun hn0 ↦ ?_⟩
  · rw [hdiag, hn0, zero_div]
    have htsum0 : (∑' l : ℕ, bExp l * (0 : ℝ) ^ l) = 1 := by
      rw [tsum_eq_single 0]
      · simp [bExp]
      · intro l hl
        simp [hl]
    rw [htsum0]
    ring
  · set u : ℝ := n i / g i
    have hu : u ≠ 0 := div_ne_zero hn0 hg.ne'
    have hsplit :=
      ((hasSum_nat_add_iff' 1).mpr (NormedSpace.expSeries_div_summable u).hasSum).tsum_eq
    rw [← congr_fun NormedSpace.exp_eq_tsum_div u, ← congr_fun Real.exp_eq_exp_ℝ u] at hsplit
    simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hsplit
    have htsum_u : u * (∑' l : ℕ, bExp l * u ^ l) = Real.exp u - 1 := by
      rw [← tsum_mul_left]
      have hterm :
          (fun l : ℕ ↦ u * (bExp l * u ^ l)) =
            fun l : ℕ ↦ u ^ (l + 1) / (Nat.factorial (l + 1) : ℝ) := by
        ext l
        simp only [bExp]
        rw [pow_succ']
        ring
      rw [hterm]
      exact hsplit
    rw [hdiag]
    have hgi' : g i ≠ 0 := hg.ne'
    have hmul : u * (g i * ∑' l : ℕ, bExp l * u ^ l) = g i * (Real.exp u - 1) := by
      calc
        u * (g i * ∑' l : ℕ, bExp l * u ^ l) = g i * (u * ∑' l : ℕ, bExp l * u ^ l) := by ring
        _ = g i * (Real.exp u - 1) := by rw [htsum_u]
    have hseries : g i * ∑' l : ℕ, bExp l * u ^ l = g i * (Real.exp u - 1) / u := by
      exact eq_div_of_mul_eq hu (by simpa [mul_comm] using hmul)
    rw [hseries]
    dsimp only [u]
    field_simp [hgi', hn0]

/-- Algebraic equivalence between the dilute linearized exponential model (`1 - γ (1 + n_i / g_i)`)
and the self-correlating CFES equation (`eqn:CFES`) at $m = 1$ with shifted Lagrange parameter
$\alpha' = \alpha - \ln(1 - \gamma)$ and renormalized coupling $\gamma' = \gamma / (2(1 - \gamma))$
for $\gamma < 1$ (`CFES_part2.tex`, line 221). -/
theorem exponentialModel_dilute_algebra (g_i ε_i n_i α β γ : ℝ) (hγ : γ < 1) :
    g_i * Real.exp (-(α + β * ε_i)) * (1 - γ * (1 + n_i / g_i)) =
      g_i * Real.exp (-((α - Real.log (1 - γ)) + β * ε_i)) *
        (1 - 2 * (γ / (2 * (1 - γ))) * (n_i / g_i)) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ
  have hexp_split :
      Real.exp (-((α - Real.log (1 - γ)) + β * ε_i)) =
        Real.exp (-(α + β * ε_i)) * Real.exp (Real.log (1 - γ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp_split, Real.exp_log h1γ]
  field_simp [h1γ.ne']
  ring

/-- Quantitative dilute approximation bound for the exponential correlation model (`eqn:CFES` at
$m = 1$, line 221): every solution of `IsExponentialCFESSolution` with $g_i > 0$ and $\gamma < 1$
approximates the renormalized $m = 1$ self-correlating CFES formula within
$g_i e^{-(\alpha + \beta \epsilon_i)} |\gamma| ((n_i / g_i)^2 e^{|n_i / g_i|} / 2)$. -/
theorem exponentialModel_dilute_approx {ι : Type*} (g ε n : ι → ℝ) (α β γ : ℝ)
    (hExp : IsExponentialCFESSolution g ε n α β γ) (hγ : γ < 1) (i : ι) (hg : 0 < g i) :
    let α' := α - Real.log (1 - γ)
    let γ' := γ / (2 * (1 - γ))
    |n i - g i * Real.exp (-(α' + β * ε i)) * (1 - 2 * γ' * (n i / g i))| ≤
      g i * Real.exp (-(α + β * ε i)) * |γ| *
        ((n i / g i) ^ 2 * Real.exp |n i / g i| / 2) := by
  intro α' γ'
  have hsol : n i = g i * Real.exp (-(α + β * ε i)) * (1 - γ * Real.exp (n i / g i)) :=
    (isExponentialCFESSolution_iff g ε n α β γ).mp hExp i
  have halg :
      g i * Real.exp (-(α' + β * ε i)) * (1 - 2 * γ' * (n i / g i)) =
        g i * Real.exp (-(α + β * ε i)) * (1 - γ * (1 + n i / g i)) :=
    (exponentialModel_dilute_algebra (g i) (ε i) (n i) α β γ hγ).symm
  conv_lhs =>
    arg 1
    arg 1
    rw [hsol]
  conv_lhs =>
    arg 1
    arg 2
    rw [halg]
  have hdiff :
      g i * Real.exp (-(α + β * ε i)) * (1 - γ * Real.exp (n i / g i)) -
          g i * Real.exp (-(α + β * ε i)) * (1 - γ * (1 + n i / g i)) =
        (g i * Real.exp (-(α + β * ε i))) * (-γ) *
          (Real.exp (n i / g i) - (1 + n i / g i)) := by
    ring
  rw [hdiff, abs_mul, abs_mul, abs_neg, abs_of_pos (mul_pos hg (Real.exp_pos _))]
  have hrem := abs_exp_sub_one_sub_add_le (n i / g i)
  have hpref : 0 ≤ g i * Real.exp (-(α + β * ε i)) * |γ| := by positivity
  exact mul_le_mul_of_nonneg_left hrem hpref

/-- Positivity bound in the exponential correlation model (`CFES_part2.tex`, line 221): for any
positive equilibrium population $n_i > 0$ solving `IsExponentialCFESSolution` with $g_i > 0$ and
$\gamma > 0$, one has $\gamma (1 + n_i / g_i) < 1$ and consequently $\gamma < 1$. -/
theorem exponentialModel_dilute_gamma_lt_one {ι : Type*} (g ε n : ι → ℝ) (α β γ : ℝ)
    (hExp : IsExponentialCFESSolution g ε n α β γ) (hγ : 0 < γ) (i : ι)
    (hg : 0 < g i) (hni : 0 < n i) :
    γ * (1 + n i / g i) < 1 ∧ γ < 1 := by
  have hsol : n i = g i * Real.exp (-(α + β * ε i)) * (1 - γ * Real.exp (n i / g i)) :=
    (isExponentialCFESSolution_iff g ε n α β γ).mp hExp i
  have hpref : 0 < g i * Real.exp (-(α + β * ε i)) := mul_pos hg (Real.exp_pos _)
  have hfac : 0 < 1 - γ * Real.exp (n i / g i) := by
    by_contra hle
    push Not at hle
    have hnonpos : g i * Real.exp (-(α + β * ε i)) * (1 - γ * Real.exp (n i / g i)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hpref.le hle
    linarith
  have hexp_lt : γ * Real.exp (n i / g i) < 1 := sub_pos.mp hfac
  have hlin_le : 1 + n i / g i ≤ Real.exp (n i / g i) := by
    linarith [Real.add_one_le_exp (n i / g i)]
  have hbound : γ * (1 + n i / g i) < 1 := by
    calc
      γ * (1 + n i / g i) ≤ γ * Real.exp (n i / g i) :=
        mul_le_mul_of_nonneg_left hlin_le hγ.le
      _ < 1 := hexp_lt
  have hpos : 0 < n i / g i := div_pos hni hg
  refine ⟨hbound, ?_⟩
  nlinarith

end PowerSeriesOccupancyAndExponential

end Papers.arxiv_2406_14327
