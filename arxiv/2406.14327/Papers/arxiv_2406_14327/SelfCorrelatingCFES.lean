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
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Papers.arxiv_2406_14327.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.Pi
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Self-Correlating Classical Fractional Exclusion Statistics

Formalization of Section 3 (`sect:self_corr`, lines 118–178) of Projesh Kumar Roy,
*Application of Haldane's statistical correlation theory in classical systems*
(`arXiv:2406.14327v1`, `CFES_part2.tex`).

## Main declarations

- `Papers.arxiv_2406_14327.modifiedMBMicrostates_eq_effective_ideal` and
  `Papers.arxiv_2406_14327.modifiedMBMicrostates_nonneg`: equivalence of the correlation-modified
  Maxwell-Boltzmann microstate count (`eqn:microstates_modified`) with ideal distinguishable
  counting under effective Haldane degeneracies $\tilde{g}_i$, and non-negativity in the
  physically admissible domain $\tilde{g}_i \ge 0$.
- `Papers.arxiv_2406_14327.stirling_log_idealMB_asymptotic` and
  `Papers.arxiv_2406_14327.hasDerivAt_stirlingLogIdealMB`: Stirling asymptotic correspondence
  between $\ln W_{\mathrm{MB}}^{\mathrm{id}}$ and `stirlingLogIdealMB` via Mathlib's
  `Stirling.tendsto_stirlingSeq_sqrt_pi`, together with the partial derivative
  $\partial \ln W_{\mathrm{MB}}^{\mathrm{id}} / \partial \nu_i = \ln(g_i / \nu_i)$.
- `Papers.arxiv_2406_14327.hasDerivAt_stirlingLogModifiedMB_general`,
  `Papers.arxiv_2406_14327.hasDerivAt_stirlingLogModifiedMB_diag`, and
  `Papers.arxiv_2406_14327.hasDerivAt_maxEntLagrangian_diag`: exact partial derivative of
  $\ln W_{\mathrm{MB}}$ (`eqn:maxent`) and the constrained MaxEnt Lagrangian $\mathcal{L}(\nu)$
  along coordinate $\nu_i$.
- `Papers.arxiv_2406_14327.maxEnt_stationarity_eq_cfesModified`,
  `Papers.arxiv_2406_14327.diluteApprox_algebraic_eq`, and
  `Papers.arxiv_2406_14327.maxEnt_dilute_cfesModified_error_le`: derivation of exact
  stationarity from $\partial \mathcal{L} / \partial \nu_i = 0$ (`CFES_part2.tex`, lines 146–147),
  algebraic equivalence of lines 148–149 (`eqn:CFES_modified`), and quantitative dilute
  Taylor error bound $|n_i - n_i^{\mathrm{CFES-mod}}| \le \dots$ for arbitrary coupling signs.
- `Papers.arxiv_2406_14327.selfCorrelating_cfesModified_eq_cfes` and
  `Papers.arxiv_2406_14327.selfCorrelatingCFES_iff_origCFES`: specialization to diagonal
  self-correlation $\gamma_{ij} = \gamma \delta_{ij}$ (`eqn:CFES`) and equivalence with the
  original CFES distribution (`eqn:orig_CFES`) under the exponent shift $a = m + 1$.
- `Papers.arxiv_2406_14327.retrospectiveConstraint_eq_cfesConstraint`,
  `Papers.arxiv_2406_14327.hasDerivAt_retrospectiveConstraint`,
  `Papers.arxiv_2406_14327.hasDerivAt_retrospectiveMaxEntLagrangian`, and
  `Papers.arxiv_2406_14327.retrospectiveMaxEnt_dilute_cfes_error_le`: retrospective MaxEnt
  derivation of `eqn:CFES` from $S_m = \sum_i n_i^{m+1} / g_i^m$ (`eqn:constraint_new`).
- `Papers.arxiv_2406_14327.selfCorrelatingFactor_nonneg_iff`,
  `Papers.arxiv_2406_14327.selfCorrelatingFactor_maxOccupancy_eq_zero`,
  `Papers.arxiv_2406_14327.unphysical_m_zero_tendsto`,
  `Papers.arxiv_2406_14327.unphysical_m_neg_one_tendsto_atTop`,
  `Papers.arxiv_2406_14327.unphysical_m_neg_one_tendsto_atBot`,
  `Papers.arxiv_2406_14327.mb_limit_as_m_tendsto_atTop`,
  `Papers.arxiv_2406_14327.mb_recovery_m_zero`,
  `Papers.arxiv_2406_14327.mb_recovery_m_neg_one`, and
  `Papers.arxiv_2406_14327.specialCases_mb_fd_be`: maximum single-state occupancy $n_c$
  (`eqn:max_occupancy`), physicality limits excluding $m = 0$ and $m = -1$, recovery of
  Maxwell-Boltzmann statistics for $m \to \infty$, $m = 0$, and $m = -1$, and explicit MB/FD/BE
  specializations.

## Source correspondence

All results correspond 1-to-1 to Section 3 (`sect:self_corr`, lines 118–178, equations
`eqn:microstates_modified`, `eqn:maxent`, `eqn:CFES_modified`, `eqn:CFES`, `eqn:constraint_new`,
and `eqn:max_occupancy`) of `CFES_part2.tex` (`arXiv:2406.14327v1`).

## Formalization Notes

See `README.md#formalization-notes` for compiled-source statement discrepancies in
`eqn:maxent` (line 136) and `sect:self_corr` (line 175).
-/

public section

namespace Papers.arxiv_2406_14327

open scoped BigOperators
open Filter Topology

private lemma sum_diagCoupling_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (f : ι → ℝ) (i : ι) :
    ∑ j : ι, diagCoupling c i j * f j = c * f i := by
  rw [Finset.sum_eq_single i]
  · simp [diagCoupling_self]
  · intro j _ hji
    simp [diagCoupling_of_ne c hji.symm]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

private lemma exp_sub_one_sub_le_nonneg {x : ℝ} (hx : 0 ≤ x) :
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

private lemma abs_exp_neg_sub_one_sub_le (x : ℝ) :
    |Real.exp (-x) - (1 - x)| ≤ x ^ 2 * Real.exp |x| / 2 := by
  by_cases hx : 0 ≤ x
  · have hge : 0 ≤ Real.exp (-x) - (1 - x) := by linarith [Real.add_one_le_exp (-x)]
    have hsum4 : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
      have h4 := Real.sum_le_exp_of_nonneg hx 4
      rw [show (4 : ℕ) = 1 + 1 + 1 + 1 from rfl] at h4
      repeat rw [Finset.sum_range_succ] at h4
      simp only [Finset.range_zero, Finset.sum_empty, Nat.factorial, Nat.cast_one,
        Nat.cast_mul] at h4
      linarith
    have hid : (1 - x + x ^ 2 / 2) * (1 + x + x ^ 2 / 2 + x ^ 3 / 6) =
        1 + x ^ 3 / 6 + x ^ 4 / 12 + x ^ 5 / 12 := by ring
    have hrem : 0 ≤ x ^ 3 / 6 + x ^ 4 / 12 + x ^ 5 / 12 := by positivity
    have hquad_pos : 0 < 1 - x + x ^ 2 / 2 := by nlinarith
    have hprod : 1 ≤ (1 - x + x ^ 2 / 2) * Real.exp x := by
      calc
        (1 : ℝ) ≤ (1 - x + x ^ 2 / 2) * (1 + x + x ^ 2 / 2 + x ^ 3 / 6) := by linarith
        _ ≤ (1 - x + x ^ 2 / 2) * Real.exp x := by gcongr
    have hexp_neg_le : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hprod (Real.exp_pos (-x)).le
      rw [mul_one, mul_left_comm (Real.exp (-x)), ← Real.exp_add, neg_add_cancel,
        Real.exp_zero, mul_one] at hmul
      exact hmul
    have hexp_ge_one : 1 ≤ Real.exp |x| := Real.one_le_exp (abs_nonneg x)
    rw [abs_of_nonneg hge]
    nlinarith [sq_nonneg x]
  · push Not at hx
    set y := -x with hy_def
    have hy : 0 < y := neg_pos.mpr hx
    have hge : 0 ≤ Real.exp y - (1 + y) := by linarith [Real.add_one_le_exp y]
    have hsub : Real.exp (-x) - (1 - x) = Real.exp y - (1 + y) := by
      rw [hy_def]
      ring_nf
    have habs : |x| = y := abs_of_neg hx
    rw [hsub, abs_of_nonneg hge, habs]
    have hsq : x ^ 2 = y ^ 2 := by rw [hy_def]; ring
    rw [hsq]
    exact exp_sub_one_sub_le_nonneg hy.le

section Microstates

variable {ι : Type*} [Fintype ι]

/-- Rewriting the correlation-modified Maxwell-Boltzmann microstate count
(`eqn:microstates_modified`) as the ideal distinguishable microstate count evaluated at the
reduced non-linear Haldane degeneracies $\tilde{g}_i$. -/
theorem modifiedMBMicrostates_eq_effective_ideal (g : ι → ℝ) (γ : ι → ι → ℝ) (ν : ι → ℕ)
    (m : ℕ) (hg : ∀ i, g i ≠ 0) :
    modifiedMBMicrostates g γ ν m =
      idealMBMicrostates (nonlinearHaldaneDegeneracy g γ (fun j ↦ (ν j : ℝ)) m) ν := by
  simp only [modifiedMBMicrostates_apply, idealMBMicrostates_apply,
    nonlinearHaldaneDegeneracy_apply]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hgi : g i ≠ 0 := hg i
  have hfac :
      g i * (1 - (1 / g i) * ∑ j : ι, γ i j * ((ν j : ℝ) ^ m / g j ^ ((m : ℤ) - 1))) =
        g i - ∑ j : ι, γ i j * ((ν j : ℝ) ^ m / g j ^ ((m : ℤ) - 1)) := by
    field_simp
  rw [← hfac, mul_pow]
  ring

/-- Non-negativity of the correlation-modified Maxwell-Boltzmann microstate count whenever the
bare degeneracies are positive and the reduced Haldane degeneracies remain non-negative. -/
theorem modifiedMBMicrostates_nonneg (g : ι → ℝ) (γ : ι → ι → ℝ) (ν : ι → ℕ) (m : ℕ)
    (hg : ∀ i, 0 < g i)
    (hdeg : ∀ i, 0 ≤ nonlinearHaldaneDegeneracy g γ (fun j ↦ (ν j : ℝ)) m i) :
    0 ≤ modifiedMBMicrostates g γ ν m := by
  rw [modifiedMBMicrostates_eq_effective_ideal g γ ν m (fun i ↦ (hg i).ne')]
  simp only [idealMBMicrostates_apply]
  refine Finset.prod_nonneg fun i _ ↦ ?_
  exact div_nonneg (pow_nonneg (hdeg i) _) (Nat.cast_nonneg _)

end Microstates

section StirlingAndMaxEnt

variable {ι : Type*} [Fintype ι]

/-- Stirling's asymptotic log-factorial correspondence (`Stirling.tendsto_stirlingSeq_sqrt_pi`)
for ideal Maxwell-Boltzmann microstate counting on level occupancies `N * p i → ∞`
(`sect:self_corr`, lines 130–146): the per-level Stirling difference
$\ln W_{\mathrm{MB}}^{\mathrm{id}}(\nu) - \mathrm{stirlingLogIdealMB}(g, \nu)$ differs from
$-\frac{1}{2} \sum_i \ln(2\pi \nu_i)$ by an $o(1)$ term converging to $0$ as every
$\nu_i \to \infty$. -/
theorem stirling_log_idealMB_asymptotic (g : ι → ℝ) (hg : ∀ i, 0 < g i) :
    Tendsto
      (fun ν : ι → ℕ ↦
        Real.log (idealMBMicrostates g ν) - stirlingLogIdealMB g (fun i ↦ (ν i : ℝ)) +
          ∑ i : ι, (1 / 2 : ℝ) * Real.log (2 * Real.pi * (ν i : ℝ)))
      (Filter.pi fun _ : ι ↦ atTop) (nhds 0) := by
  have hsingle :
      Tendsto
        (fun n : ℕ ↦ Real.log (Nat.factorial n : ℝ) - ((n : ℝ) * Real.log n - n) -
          (1 / 2 : ℝ) * Real.log (2 * Real.pi * n))
        atTop (nhds 0) := by
    have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hlog : Tendsto (fun n : ℕ ↦ Real.log (Stirling.stirlingSeq n)) atTop
        (nhds (Real.log (Real.sqrt Real.pi))) :=
      Stirling.tendsto_stirlingSeq_sqrt_pi.log hpi.ne'
    have hsub : Tendsto
        (fun n : ℕ ↦ Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi))
        atTop (nhds 0) := by
      simpa using hlog.sub_const (Real.log (Real.sqrt Real.pi))
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Stirling.log_stirlingSeq_formula n, Real.log_div hn0 (Real.exp_ne_zero 1), Real.log_exp,
      Real.log_sqrt Real.pi_pos.le, Real.log_mul (by positivity) h0.ne',
      Real.log_mul (by positivity) h0.ne', Real.log_mul (by positivity) Real.pi_pos.ne']
    ring
  have hsum_single :
      Tendsto
        (fun ν : ι → ℕ ↦
          ∑ i : ι, (-(Real.log (Nat.factorial (ν i) : ℝ) -
            ((ν i : ℝ) * Real.log (ν i) - (ν i : ℝ)) -
            (1 / 2 : ℝ) * Real.log (2 * Real.pi * (ν i : ℝ)))))
        (Filter.pi fun _ : ι ↦ atTop) (nhds 0) := by
    have hterm : ∀ i : ι,
        Tendsto
          (fun ν : ι → ℕ ↦
            -(Real.log (Nat.factorial (ν i) : ℝ) -
              ((ν i : ℝ) * Real.log (ν i) - (ν i : ℝ)) -
              (1 / 2 : ℝ) * Real.log (2 * Real.pi * (ν i : ℝ))))
          (Filter.pi fun _ : ι ↦ atTop) (nhds 0) := by
      intro i
      have hcomp :
          Tendsto
            (fun ν : ι → ℕ ↦
              -(Real.log (Nat.factorial (ν i) : ℝ) -
                ((ν i : ℝ) * Real.log (ν i) - (ν i : ℝ)) -
                (1 / 2 : ℝ) * Real.log (2 * Real.pi * (ν i : ℝ))))
            (Filter.pi fun _ : ι ↦ atTop) (nhds (-0)) :=
        hsingle.neg.comp (Filter.tendsto_eval_pi (fun _ : ι ↦ (atTop : Filter ℕ)) i)
      rwa [neg_zero] at hcomp
    classical
    suffices hgen : ∀ s : Finset ι,
        Tendsto
          (fun ν : ι → ℕ ↦
            ∑ i ∈ s, (-(Real.log (Nat.factorial (ν i) : ℝ) -
              ((ν i : ℝ) * Real.log (ν i) - (ν i : ℝ)) -
              (1 / 2 : ℝ) * Real.log (2 * Real.pi * (ν i : ℝ)))))
          (Filter.pi fun _ : ι ↦ atTop) (nhds 0) from hgen Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      simpa only [add_zero] using (hterm a).add ih
  refine hsum_single.congr' ?_
  have hev : ∀ᶠ ν : ι → ℕ in (Filter.pi fun _ : ι ↦ atTop), ∀ i : ι, 1 ≤ ν i :=
    eventually_all.mpr fun i ↦
      (Filter.tendsto_eval_pi (fun _ : ι ↦ (atTop : Filter ℕ)) i).eventually
        (eventually_ge_atTop 1)
  filter_upwards [hev] with ν hν
  have hprod_ne : ∀ i ∈ (Finset.univ : Finset ι),
      g i ^ ν i / (Nat.factorial (ν i) : ℝ) ≠ 0 := by
    intro i _
    have hg0 := (hg i).ne'
    have hf0 : (Nat.factorial (ν i) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    exact div_ne_zero (pow_ne_zero _ hg0) hf0
  rw [idealMBMicrostates_apply, stirlingLogIdealMB_apply, Real.log_prod hprod_ne]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hg0 := (hg i).ne'
  have hf0 : (Nat.factorial (ν i) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [Real.log_div (pow_ne_zero _ hg0) hf0, Real.log_pow]
  ring

/-- Partial derivative of the continuous Stirling ideal log-microstate entropy with respect to
level population $\nu_i$:
$\partial \ln W_{\mathrm{MB}}^{\mathrm{id}} / \partial \nu_i = \ln(g_i / \nu_i)$
(`sect:self_corr`, lines 134–146). -/
theorem hasDerivAt_stirlingLogIdealMB [DecidableEq ι] (g ν : ι → ℝ) (i : ι)
    (hgi : 0 < g i) (hνi : 0 < ν i) :
    HasDerivAt (fun x ↦ stirlingLogIdealMB g (Function.update ν i x))
      (Real.log (g i / ν i)) (ν i) := by
  have hterm : ∀ k ∈ (Finset.univ : Finset ι),
      HasDerivAt
        (fun x ↦ Function.update ν i x k * Real.log (g k) -
          (Function.update ν i x k * Real.log (Function.update ν i x k) -
            Function.update ν i x k))
        (if k = i then Real.log (g i / ν i) else 0) (ν i) := by
    intro k _
    by_cases hki : k = i
    · subst hki
      have h1 : HasDerivAt (fun x : ℝ ↦ Function.update ν k x k * Real.log (g k))
          (Real.log (g k)) (ν k) := by
        simp only [Function.update_self]
        exact ((hasDerivAt_id' (ν k)).mul_const (Real.log (g k))).congr_deriv (one_mul _)
      have h2 : HasDerivAt
          (fun x : ℝ ↦ Function.update ν k x k * Real.log (Function.update ν k x k) -
            Function.update ν k x k)
          ((Real.log (ν k) + 1) - 1) (ν k) := by
        simp only [Function.update_self]
        exact (Real.hasDerivAt_mul_log hνi.ne').fun_sub (hasDerivAt_id' (ν k))
      have hsub := h1.fun_sub h2
      have heq : Real.log (g k) - (Real.log (ν k) + 1 - 1) = Real.log (g k / ν k) := by
        rw [Real.log_div hgi.ne' hνi.ne']
        ring
      simpa only [↓reduceIte, heq] using hsub
    · have hconst : HasDerivAt
          (fun x : ℝ ↦ Function.update ν i x k * Real.log (g k) -
            (Function.update ν i x k * Real.log (Function.update ν i x k) -
              Function.update ν i x k))
          0 (ν i) := by
        simpa only [Function.update_of_ne hki] using
          hasDerivAt_const (ν i) (ν k * Real.log (g k) - (ν k * Real.log (ν k) - ν k))
      simpa only [hki, ↓reduceIte] using hconst
  simpa only [stirlingLogIdealMB_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using
    HasDerivAt.fun_sum hterm

private lemma corrFactor_eval_eq (g : ι → ℝ) (γ : ι → ι → ℝ) (ν : ι → ℝ) (m : ℕ) (k : ι)
    (hgk : g k ≠ 0) :
    1 - (1 / g k) * ∑ j : ι, γ k j * (ν j ^ m / g j ^ ((m : ℤ) - 1)) =
      nonlinearHaldaneDegeneracy g γ ν m k / g k := by
  simp only [nonlinearHaldaneDegeneracy_apply]
  field_simp

private lemma hasDerivAt_corrFactor [DecidableEq ι] (g : ι → ℝ) (γ : ι → ι → ℝ) (ν : ι → ℝ)
    (m : ℕ) (i k : ι) :
    HasDerivAt
      (fun x ↦ 1 - (1 / g k) *
        ∑ j : ι, γ k j * ((Function.update ν i x j) ^ m / g j ^ ((m : ℤ) - 1)))
      (-(1 / g k) * ((m : ℝ) * γ k i * ν i ^ (m - 1) / g i ^ ((m : ℤ) - 1)))
      (ν i) := by
  have hterm : ∀ j ∈ (Finset.univ : Finset ι),
      HasDerivAt (fun x ↦ γ k j * ((Function.update ν i x j) ^ m / g j ^ ((m : ℤ) - 1)))
        (if j = i then (m : ℝ) * γ k i * ν i ^ (m - 1) / g i ^ ((m : ℤ) - 1) else 0) (ν i) := by
    intro j _
    by_cases hji : j = i
    · subst hji
      have hpow : HasDerivAt (fun x : ℝ ↦ (Function.update ν j x j) ^ m)
          ((m : ℝ) * ν j ^ (m - 1)) (ν j) := by
        simpa using hasDerivAt_pow m (ν j)
      have hdiv : HasDerivAt (fun x : ℝ ↦ (Function.update ν j x j) ^ m / g j ^ ((m : ℤ) - 1))
          (((m : ℝ) * ν j ^ (m - 1)) / g j ^ ((m : ℤ) - 1)) (ν j) :=
        hpow.div_const (g j ^ ((m : ℤ) - 1))
      simpa [mul_assoc, mul_left_comm, mul_comm, mul_div_assoc] using hdiv.const_mul (γ k j)
    · have hconst : HasDerivAt
          (fun x : ℝ ↦ γ k j * ((Function.update ν i x j) ^ m / g j ^ ((m : ℤ) - 1)))
          0 (ν i) := by
        simpa [Function.update_of_ne hji] using
          hasDerivAt_const (ν i) (γ k j * (ν j ^ m / g j ^ ((m : ℤ) - 1)))
      simpa [hji] using hconst
  have hsum : HasDerivAt
      (fun x ↦ ∑ j : ι, γ k j * ((Function.update ν i x j) ^ m / g j ^ ((m : ℤ) - 1)))
      ((m : ℝ) * γ k i * ν i ^ (m - 1) / g i ^ ((m : ℤ) - 1)) (ν i) := by
    simpa using HasDerivAt.fun_sum hterm
  have hmul := hsum.const_mul (1 / g k)
  simpa using (hasDerivAt_const (ν i) (1 : ℝ)).fun_sub hmul

/-- General variational MaxEnt partial derivative of $\ln W_{\mathrm{MB}}$ with respect to $\nu_i$
(`eqn:maxent` for arbitrary coupling matrices $\gamma_{kj}$). -/
theorem hasDerivAt_stirlingLogModifiedMB_general [DecidableEq ι]
    (g : ι → ℝ) (γ : ι → ι → ℝ) (ν : ι → ℝ) (m : ℕ) (i : ι)
    (hg : ∀ k, 0 < g k)
    (hν : 0 < ν i)
    (hdeg : ∀ k, 0 < nonlinearHaldaneDegeneracy g γ ν m k) :
    HasDerivAt (fun x ↦ stirlingLogModifiedMB g γ m (Function.update ν i x))
      (Real.log (g i / ν i) +
        Real.log (1 - (1 / g i) * ∑ j : ι, γ i j * (ν j ^ m / g j ^ ((m : ℤ) - 1))) -
        ∑ k : ι,
          ν k * (((m : ℝ) * γ k i * ν i ^ (m - 1) / g i ^ ((m : ℤ) - 1)) /
            nonlinearHaldaneDegeneracy g γ ν m k))
      (ν i) := by
  have hWid := hasDerivAt_stirlingLogIdealMB g ν i (hg i) hν
  have hsum : HasDerivAt
      (fun x ↦ ∑ k : ι, Function.update ν i x k *
        Real.log (1 - (1 / g k) *
          ∑ j : ι, γ k j * ((Function.update ν i x j) ^ m / g j ^ ((m : ℤ) - 1))))
      (Real.log (1 - (1 / g i) * ∑ j : ι, γ i j * (ν j ^ m / g j ^ ((m : ℤ) - 1))) -
        ∑ k : ι,
          ν k * (((m : ℝ) * γ k i * ν i ^ (m - 1) / g i ^ ((m : ℤ) - 1)) /
            nonlinearHaldaneDegeneracy g γ ν m k))
      (ν i) := by
    have hterm : ∀ k ∈ (Finset.univ : Finset ι),
        HasDerivAt
          (fun x ↦ Function.update ν i x k *
            Real.log (1 - (1 / g k) *
              ∑ j : ι, γ k j * ((Function.update ν i x j) ^ m / g j ^ ((m : ℤ) - 1))))
          ((if k = i then
              Real.log (1 - (1 / g i) * ∑ j : ι, γ i j * (ν j ^ m / g j ^ ((m : ℤ) - 1)))
            else 0) -
            ν k * (((m : ℝ) * γ k i * ν i ^ (m - 1) / g i ^ ((m : ℤ) - 1)) /
              nonlinearHaldaneDegeneracy g γ ν m k))
          (ν i) := by
      intro k _
      have hgk : g k ≠ 0 := (hg k).ne'
      have hdk : nonlinearHaldaneDegeneracy g γ ν m k ≠ 0 := (hdeg k).ne'
      have hf0 : 1 - (1 / g k) *
          ∑ j : ι, γ k j * ((Function.update ν i (ν i) j) ^ m / g j ^ ((m : ℤ) - 1)) ≠ 0 := by
        rw [Function.update_eq_self, corrFactor_eval_eq g γ ν m k hgk]
        exact div_ne_zero hdk hgk
      have hlog : HasDerivAt
          (fun x ↦ Real.log (1 - (1 / g k) *
            ∑ j : ι, γ k j * ((Function.update ν i x j) ^ m / g j ^ ((m : ℤ) - 1))))
          (-(((m : ℝ) * γ k i * ν i ^ (m - 1) / g i ^ ((m : ℤ) - 1)) /
            nonlinearHaldaneDegeneracy g γ ν m k))
          (ν i) := by
        have hraw := (hasDerivAt_corrFactor g γ ν m i k).log hf0
        rw [Function.update_eq_self] at hraw
        have heval :
            (-(1 / g k) * ((m : ℝ) * γ k i * ν i ^ (m - 1) / g i ^ ((m : ℤ) - 1))) /
              (1 - (1 / g k) * ∑ j : ι, γ k j * (ν j ^ m / g j ^ ((m : ℤ) - 1))) =
              -(((m : ℝ) * γ k i * ν i ^ (m - 1) / g i ^ ((m : ℤ) - 1)) /
                nonlinearHaldaneDegeneracy g γ ν m k) := by
          rw [corrFactor_eval_eq g γ ν m k hgk]
          field_simp
        rwa [heval] at hraw
      by_cases hki : k = i
      · subst hki
        have hid : HasDerivAt (fun x : ℝ ↦ Function.update ν k x k) 1 (ν k) := by
          simp only [Function.update_self]
          exact hasDerivAt_id (ν k)
        have hmul := hid.fun_mul hlog
        simpa [sub_eq_add_neg] using hmul
      · have hconst : HasDerivAt (fun x : ℝ ↦ Function.update ν i x k) 0 (ν i) := by
          simpa [Function.update_of_ne hki] using hasDerivAt_const (ν i) (ν k)
        have hmul := hconst.fun_mul hlog
        simpa [hki, Function.update_of_ne hki, sub_eq_add_neg] using hmul
    have hsum' := HasDerivAt.fun_sum hterm
    simpa [Finset.sum_sub_distrib] using hsum'
  simpa only [stirlingLogModifiedMB_apply, ← add_sub_assoc] using hWid.fun_add hsum

/-- Exact form of `eqn:maxent` when off-diagonal couplings into level `i` vanish
($\gamma_{ki} = 0$ for all $k \ne i$, in particular for diagonal self-correlation): the sum over
$k$ collapses to the single $k = i$ term. -/
theorem hasDerivAt_stirlingLogModifiedMB_diag [DecidableEq ι]
    (g : ι → ℝ) (γ : ι → ι → ℝ) (ν : ι → ℝ) (m : ℕ) (i : ι)
    (hm : 1 ≤ m)
    (hg : ∀ k, 0 < g k)
    (hν : 0 < ν i)
    (hdeg : ∀ k, 0 < nonlinearHaldaneDegeneracy g γ ν m k)
    (hoff : ∀ k, k ≠ i → γ k i = 0) :
    HasDerivAt (fun x ↦ stirlingLogModifiedMB g γ m (Function.update ν i x))
      (Real.log (g i / ν i) +
        Real.log (1 - (1 / g i) * ∑ j : ι, γ i j * (ν j ^ m / g j ^ ((m : ℤ) - 1))) -
        ((m : ℝ) * γ i i * ν i ^ m / g i ^ ((m : ℤ) - 1)) /
          nonlinearHaldaneDegeneracy g γ ν m i)
      (ν i) := by
  have hgen := hasDerivAt_stirlingLogModifiedMB_general g γ ν m i hg hν hdeg
  have hcollapse :
      (∑ k : ι,
        ν k * (((m : ℝ) * γ k i * ν i ^ (m - 1) / g i ^ ((m : ℤ) - 1)) /
          nonlinearHaldaneDegeneracy g γ ν m k)) =
        ((m : ℝ) * γ i i * ν i ^ m / g i ^ ((m : ℤ) - 1)) /
          nonlinearHaldaneDegeneracy g γ ν m i := by
    rw [Finset.sum_eq_single i]
    · have hpow : ν i * ν i ^ (m - 1) = ν i ^ m := by
        conv_rhs => rw [← Nat.sub_add_cancel hm, pow_succ']
      calc
        ν i * (((m : ℝ) * γ i i * ν i ^ (m - 1) / g i ^ ((m : ℤ) - 1)) /
            nonlinearHaldaneDegeneracy g γ ν m i)
          = ((m : ℝ) * γ i i * (ν i * ν i ^ (m - 1)) / g i ^ ((m : ℤ) - 1)) /
              nonlinearHaldaneDegeneracy g γ ν m i := by ring
        _ = ((m : ℝ) * γ i i * ν i ^ m / g i ^ ((m : ℤ) - 1)) /
              nonlinearHaldaneDegeneracy g γ ν m i := by rw [hpow]
    · intro k _ hki
      simp [hoff k hki]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  rwa [hcollapse] at hgen

/-- Partial derivative of the MaxEnt Lagrangian $\mathcal{L}(\nu)$ with respect to $\nu_i$ when
off-diagonal couplings $\gamma_{ki}$ vanish for $k \ne i$ (`sect:self_corr`, lines 134–146). -/
theorem hasDerivAt_maxEntLagrangian_diag [DecidableEq ι]
    (g ε : ι → ℝ) (γ : ι → ι → ℝ) (α β : ℝ) (m : ℕ) (ν : ι → ℝ) (i : ι)
    (hm : 1 ≤ m)
    (hg : ∀ k, 0 < g k)
    (hν : 0 < ν i)
    (hdeg : ∀ k, 0 < nonlinearHaldaneDegeneracy g γ ν m k)
    (hoff : ∀ k, k ≠ i → γ k i = 0) :
    HasDerivAt (fun x ↦ maxEntLagrangian g ε γ α β m (Function.update ν i x))
      (Real.log (g i / ν i) +
        Real.log (1 - (1 / g i) * ∑ j : ι, γ i j * (ν j ^ m / g j ^ ((m : ℤ) - 1))) -
        ((m : ℝ) * γ i i * ν i ^ m / g i ^ ((m : ℤ) - 1)) /
          nonlinearHaldaneDegeneracy g γ ν m i - (α + β * ε i))
      (ν i) := by
  have hlog := hasDerivAt_stirlingLogModifiedMB_diag g γ ν m i hm hg hν hdeg hoff
  have hsumN : HasDerivAt (fun x ↦ α * ∑ k : ι, Function.update ν i x k) α (ν i) := by
    have hterm : ∀ k ∈ (Finset.univ : Finset ι),
        HasDerivAt (fun x ↦ Function.update ν i x k) (if k = i then 1 else 0) (ν i) := by
      intro k _
      by_cases hki : k = i
      · subst hki
        simp only [Function.update_self, ↓reduceIte]
        exact hasDerivAt_id' (ν k)
      · simpa only [Function.update_of_ne hki, hki, ↓reduceIte] using hasDerivAt_const (ν i) (ν k)
    simpa only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one] using
      (HasDerivAt.fun_sum hterm).const_mul α
  have hsumE : HasDerivAt (fun x ↦ β * ∑ k : ι, ε k * Function.update ν i x k) (β * ε i) (ν i) := by
    have hterm : ∀ k ∈ (Finset.univ : Finset ι),
        HasDerivAt (fun x ↦ ε k * Function.update ν i x k) (if k = i then ε i else 0) (ν i) := by
      intro k _
      by_cases hki : k = i
      · subst hki
        simp only [Function.update_self, ↓reduceIte]
        simpa only [mul_one] using (hasDerivAt_id' (ν k)).const_mul (ε k)
      · simpa only [Function.update_of_ne hki, hki, ↓reduceIte] using
          hasDerivAt_const (ν i) (ε k * ν k)
    simpa only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using
      (HasDerivAt.fun_sum hterm).const_mul β
  have htot := (hlog.sub hsumN).sub hsumE
  refine htot.congr_deriv ?_
  ring

end StirlingAndMaxEnt

section StationarityAndDiluteLimit

variable {ι : Type*} [Fintype ι]

/-- Exact equilibrium population identity derived directly from stationarity of the MaxEnt
Lagrangian `deriv (fun x ↦ maxEntLagrangian g ε γ α β m (Function.update n i x)) (n i) = 0`
(`CFES_part2.tex`, lines 146–147). -/
theorem maxEnt_stationarity_eq_cfesModified [DecidableEq ι]
    (g ε n : ι → ℝ) (γ : ι → ι → ℝ) (α β : ℝ) (m : ℕ) (i : ι)
    (hm : 1 ≤ m)
    (hg : ∀ k, 0 < g k)
    (hni : 0 < n i)
    (hdeg : ∀ k, 0 < nonlinearHaldaneDegeneracy g γ n m k)
    (hoff : ∀ k, k ≠ i → γ k i = 0)
    (hstat : deriv (fun x ↦ maxEntLagrangian g ε γ α β m (Function.update n i x)) (n i) = 0) :
    n i = g i * Real.exp (-(α + β * ε i)) *
      (1 - (1 / g i) * ∑ j : ι, γ i j * (n j ^ m / g j ^ ((m : ℤ) - 1))) *
      Real.exp (-(((m : ℝ) * γ i i * (n i ^ m / g i ^ ((m : ℤ) - 1))) /
        nonlinearHaldaneDegeneracy g γ n m i)) := by
  have hd := hasDerivAt_maxEntLagrangian_diag g ε γ α β m n i hm hg hni hdeg hoff
  rw [hd.deriv] at hstat
  set D : ℝ := nonlinearHaldaneDegeneracy g γ n m i
  set C : ℝ := ((m : ℝ) * γ i i * (n i ^ m / g i ^ ((m : ℤ) - 1))) / D
  have hgi : 0 < g i := hg i
  have hfac : 1 - (1 / g i) * ∑ j : ι, γ i j * (n j ^ m / g j ^ ((m : ℤ) - 1)) = D / g i := by
    dsimp only [D]
    simp only [nonlinearHaldaneDegeneracy_apply]
    field_simp [hgi.ne']
  have hC_eq : ((m : ℝ) * γ i i * n i ^ m / g i ^ ((m : ℤ) - 1)) / D = C := by
    dsimp only [C]
    ring
  have hlog : Real.log (g i / n i) = (α + β * ε i) - Real.log (D / g i) + C := by
    rw [hfac, hC_eq] at hstat
    linarith
  have hexp : Real.exp (Real.log (g i / n i)) =
      Real.exp ((α + β * ε i) - Real.log (D / g i) + C) := congrArg Real.exp hlog
  rw [Real.exp_log (div_pos hgi hni), Real.exp_add, Real.exp_sub,
    Real.exp_log (div_pos (hdeg i) hgi)] at hexp
  rw [hfac, Real.exp_neg, Real.exp_neg]
  have hni' : n i ≠ 0 := hni.ne'
  have hgi' : g i ≠ 0 := hgi.ne'
  have hD' : D ≠ 0 := (hdeg i).ne'
  have hexp_pos : Real.exp (α + β * ε i) ≠ 0 := Real.exp_ne_zero _
  have hexpC_pos : Real.exp C ≠ 0 := Real.exp_ne_zero _
  calc
    n i = g i / (g i / n i) := by field_simp
    _ = g i / (Real.exp (α + β * ε i) / (D / g i) * Real.exp C) := by rw [hexp]
    _ = g i * (Real.exp (α + β * ε i))⁻¹ * (D / g i) * (Real.exp C)⁻¹ := by field_simp

/-- Exact algebraic equivalence between the two forms of the dilute modified CFES distribution
(`eqn:CFES_modified`, lines 148–149). -/
theorem diluteApprox_algebraic_eq (g ε n : ι → ℝ) (γ : ι → ι → ℝ) (α β : ℝ) (m : ℕ) (i : ι)
    (hm : 1 ≤ m)
    (hgi : g i ≠ 0)
    (hdeg : nonlinearHaldaneDegeneracy g γ n m i ≠ 0) :
    nonlinearHaldaneDegeneracy g γ n m i * Real.exp (-(α + β * ε i)) *
        (1 - (m : ℝ) * γ i i *
          (n i ^ m / (nonlinearHaldaneDegeneracy g γ n m i * g i ^ ((m : ℤ) - 1)))) =
      g i * Real.exp (-(α + β * ε i)) *
        (nonlinearHaldaneDegeneracy g γ n m i / g i - (m : ℝ) * γ i i * (n i ^ m / g i ^ m)) := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, m = d + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
  push_cast
  rw [add_sub_cancel_right, zpow_natCast, pow_succ]
  field_simp
  ring

/-- Quantitative first-order dilute approximation error bound connecting the exact MaxEnt
stationarity solution (`maxEnt_stationarity_eq_cfesModified`) to the dilute modified CFES formula
(`eqn:CFES_modified`, lines 148–149): setting
$C_i = m \gamma_{ii} n_i^m / (g_i^{m - 1} \tilde{g}_i)$, the difference between $n_i$ and the
right-hand side of `IsCFESModifiedSolution` is bounded by
$\tilde{g}_i e^{-(\alpha + \beta \epsilon_i)} (C_i^2 e^{|C_i|} / 2)$. -/
theorem maxEnt_dilute_cfesModified_error_le [DecidableEq ι]
    (g ε n : ι → ℝ) (γ : ι → ι → ℝ) (α β : ℝ) (m : ℕ) (i : ι)
    (hm : 1 ≤ m)
    (hg : ∀ k, 0 < g k)
    (hni : 0 < n i)
    (hdeg : ∀ k, 0 < nonlinearHaldaneDegeneracy g γ n m k)
    (hoff : ∀ k, k ≠ i → γ k i = 0)
    (hstat : deriv (fun x ↦ maxEntLagrangian g ε γ α β m (Function.update n i x)) (n i) = 0) :
    let tildeG := nonlinearHaldaneDegeneracy g γ n m i
    let C := ((m : ℝ) * γ i i * (n i ^ m / g i ^ ((m : ℤ) - 1))) / tildeG
    |n i - g i * Real.exp (-(α + β * ε i)) *
      (tildeG / g i - (m : ℝ) * γ i i * (n i ^ m / g i ^ m))| ≤
      tildeG * Real.exp (-(α + β * ε i)) * (C ^ 2 * Real.exp |C| / 2) := by
  intro tildeG C
  have hgi : 0 < g i := hg i
  have hdi : 0 < tildeG := hdeg i
  have hexact := maxEnt_stationarity_eq_cfesModified g ε n γ α β m i hm hg hni hdeg hoff hstat
  have hfac : 1 - (1 / g i) * ∑ j : ι, γ i j * (n j ^ m / g j ^ ((m : ℤ) - 1)) =
      tildeG / g i := by
    dsimp only [tildeG]
    simp only [nonlinearHaldaneDegeneracy_apply]
    field_simp [hgi.ne']
  rw [hfac] at hexact
  have hlhs :
      g i * Real.exp (-(α + β * ε i)) * (tildeG / g i) * Real.exp (-C) =
        tildeG * Real.exp (-(α + β * ε i)) * Real.exp (-C) := by
    field_simp [hgi.ne']
  have hrhs :
      g i * Real.exp (-(α + β * ε i)) *
          (tildeG / g i - (m : ℝ) * γ i i * (n i ^ m / g i ^ m)) =
        tildeG * Real.exp (-(α + β * ε i)) * (1 - C) := by
    rw [← diluteApprox_algebraic_eq g ε n γ α β m i hm hgi.ne' hdi.ne']
    dsimp only [tildeG, C]
    have hgi' : g i ≠ 0 := hgi.ne'
    have hdi' : nonlinearHaldaneDegeneracy g γ n m i ≠ 0 := hdi.ne'
    field_simp [hgi', hdi']
  conv_lhs =>
    arg 1
    arg 1
    rw [hexact, hlhs]
  conv_lhs =>
    arg 1
    arg 2
    rw [hrhs]
  have hsub :
      tildeG * Real.exp (-(α + β * ε i)) * Real.exp (-C) -
          tildeG * Real.exp (-(α + β * ε i)) * (1 - C) =
        (tildeG * Real.exp (-(α + β * ε i))) * (Real.exp (-C) - (1 - C)) := by
    ring
  rw [hsub, abs_mul, abs_of_pos (mul_pos hdi (Real.exp_pos _))]
  exact mul_le_mul_of_nonneg_left (abs_exp_neg_sub_one_sub_le C)
    (mul_pos hdi (Real.exp_pos _)).le

end StationarityAndDiluteLimit

section SelfCorrelatingEquivalence

/-- Under diagonal self-correlation $\gamma_{ij} = c \delta_{ij}$ and $1 \le m$, the dilute
modified CFES equation (`eqn:CFES_modified`) reduces identically to the self-correlating CFES
equation (`eqn:CFES`). -/
theorem selfCorrelating_cfesModified_eq_cfes {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g ε n : ι → ℝ) (α β c : ℝ) (m : ℕ)
    (hm : 1 ≤ m)
    (hg : ∀ i, g i ≠ 0) :
    IsCFESModifiedSolution g ε n (diagCoupling c) α β m ↔
      IsSelfCorrelatingCFESSolution g ε n α β c m := by
  simp only [isCFESModifiedSolution_iff, isSelfCorrelatingCFESSolution_iff]
  refine forall_congr' fun i ↦ ?_
  have hgi : g i ≠ 0 := hg i
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, m = d + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
  have hpow : ((d + 1 : ℕ) : ℤ) - 1 = (d : ℤ) := by omega
  have hdeg : nonlinearHaldaneDegeneracy g (diagCoupling c) n (d + 1) i =
      g i - c * (n i ^ (d + 1) / g i ^ d) := by
    simp only [nonlinearHaldaneDegeneracy_apply, sum_diagCoupling_mul, hpow, zpow_natCast]
  have hfactor :
      nonlinearHaldaneDegeneracy g (diagCoupling c) n (d + 1) i / g i -
        ((d + 1 : ℕ) : ℝ) * diagCoupling c i i * (n i ^ (d + 1) / g i ^ (d + 1)) =
      1 - (((d + 1 : ℕ) : ℝ) + 1) * c * (n i ^ (d + 1) / g i ^ (d + 1)) := by
    rw [hdeg, diagCoupling_self, pow_succ]
    field_simp
    ring
  rw [hfactor]

/-- Equivalence between the self-correlating CFES distribution (`eqn:CFES`) at exponent $m$
and the original CFES distribution (`eqn:orig_CFES`) at shifted exponent $a = m + 1$. -/
theorem selfCorrelatingCFES_iff_origCFES {ι : Type*} (g ε n : ι → ℝ) (α β c : ℝ) (m : ℕ) :
    IsSelfCorrelatingCFESSolution g ε n α β c m ↔
      IsOrigCFESSolution g ε n α β c (m + 1) := by
  simp only [isSelfCorrelatingCFESSolution_iff, isOrigCFESSolution_iff]
  refine forall_congr' fun i ↦ ?_
  simp [Nat.cast_add, div_pow]

end SelfCorrelatingEquivalence

section RetrospectiveConstraint

variable {ι : Type*} [Fintype ι]

/-- The retrospective special constraint $S_m = \sum_i n_i^{m+1} / g_i^m$ (`eqn:constraint_new`)
coincides with the original CFES constraint `cfesConstraint g n (m + 1)`. -/
theorem retrospectiveConstraint_eq_cfesConstraint (g n : ι → ℝ) (m : ℕ) :
    retrospectiveConstraint g n m = cfesConstraint g n (m + 1) := by
  simp [retrospectiveConstraint_apply, cfesConstraint_apply, zpow_natCast]

/-- Partial derivative of the retrospective constraint $S_m$ with respect to level population
$n_i$: $\partial S_m / \partial n_i = (m + 1)(n_i / g_i)^m$. -/
theorem hasDerivAt_retrospectiveConstraint [DecidableEq ι] (g n : ι → ℝ) (m : ℕ) (i : ι) :
    HasDerivAt (fun x ↦ retrospectiveConstraint g (Function.update n i x) m)
      (((m : ℝ) + 1) * (n i / g i) ^ m) (n i) := by
  simp only [retrospectiveConstraint_apply]
  have hterm : ∀ j ∈ (Finset.univ : Finset ι),
      HasDerivAt (fun x ↦ (Function.update n i x j) ^ (m + 1) / g j ^ m)
        (if j = i then ((m : ℝ) + 1) * (n i / g i) ^ m else 0) (n i) := by
    intro j _
    by_cases hji : j = i
    · subst hji
      have hpow : HasDerivAt (fun x : ℝ ↦ (Function.update n j x j) ^ (m + 1))
          (((m : ℝ) + 1) * n j ^ m) (n j) := by
        simpa [Nat.cast_add] using hasDerivAt_pow (m + 1) (n j)
      have hdiv := hpow.div_const (g j ^ m)
      simpa [div_pow, mul_div_assoc] using hdiv
    · have hconst : HasDerivAt
          (fun x : ℝ ↦ (Function.update n i x j) ^ (m + 1) / g j ^ m)
          0 (n i) := by
        simpa [Function.update_of_ne hji] using
          hasDerivAt_const (n i) (n j ^ (m + 1) / g j ^ m)
      simpa [hji] using hconst
  simpa using HasDerivAt.fun_sum hterm

/-- Partial derivative of the retrospective MaxEnt Lagrangian $\mathcal{L}_{\mathrm{ret}}(\nu)$
with respect to $\nu_i$ (`sect:self_corr`, lines 161–166). -/
theorem hasDerivAt_retrospectiveMaxEntLagrangian [DecidableEq ι]
    (g ε : ι → ℝ) (α β γ : ℝ) (m : ℕ) (ν : ι → ℝ) (i : ι)
    (hgi : 0 < g i) (hνi : 0 < ν i) :
    HasDerivAt (fun x ↦ retrospectiveMaxEntLagrangian g ε α β γ m (Function.update ν i x))
      (Real.log (g i / ν i) - (α + β * ε i) - γ * (((m : ℝ) + 1) * (ν i / g i) ^ m))
      (ν i) := by
  have hWid := hasDerivAt_stirlingLogIdealMB g ν i hgi hνi
  have hsumN : HasDerivAt (fun x ↦ α * ∑ k : ι, Function.update ν i x k) α (ν i) := by
    have hterm : ∀ k ∈ (Finset.univ : Finset ι),
        HasDerivAt (fun x ↦ Function.update ν i x k) (if k = i then 1 else 0) (ν i) := by
      intro k _
      by_cases hki : k = i
      · subst hki
        simp only [Function.update_self, ↓reduceIte]
        exact hasDerivAt_id' (ν k)
      · simpa only [Function.update_of_ne hki, hki, ↓reduceIte] using hasDerivAt_const (ν i) (ν k)
    simpa only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one] using
      (HasDerivAt.fun_sum hterm).const_mul α
  have hsumE : HasDerivAt (fun x ↦ β * ∑ k : ι, ε k * Function.update ν i x k) (β * ε i) (ν i) := by
    have hterm : ∀ k ∈ (Finset.univ : Finset ι),
        HasDerivAt (fun x ↦ ε k * Function.update ν i x k) (if k = i then ε i else 0) (ν i) := by
      intro k _
      by_cases hki : k = i
      · subst hki
        simp only [Function.update_self, ↓reduceIte]
        simpa only [mul_one] using (hasDerivAt_id' (ν k)).const_mul (ε k)
      · simpa only [Function.update_of_ne hki, hki, ↓reduceIte] using
          hasDerivAt_const (ν i) (ε k * ν k)
    simpa only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using
      (HasDerivAt.fun_sum hterm).const_mul β
  have hS : HasDerivAt (fun x ↦ γ * retrospectiveConstraint g (Function.update ν i x) m)
      (γ * (((m : ℝ) + 1) * (ν i / g i) ^ m)) (ν i) :=
    (hasDerivAt_retrospectiveConstraint g ν m i).const_mul γ
  have htot := ((hWid.sub hsumN).sub hsumE).sub hS
  refine htot.congr_deriv ?_
  ring

/-- Retrospective MaxEnt derivation of the self-correlating CFES distribution (`eqn:CFES`,
lines 161–166): from $\partial \mathcal{L}_{\mathrm{ret}} / \partial n_i = 0$ for the
$S_m$-constrained ideal MB Lagrangian, exponentiating yields
$n_i = g_i e^{-(\alpha + \beta \epsilon_i)} e^{-(m + 1) \gamma (n_i / g_i)^m}$, whose dilute linear
expansion is within $g_i e^{-(\alpha + \beta \epsilon_i)} (C_i^2 e^{|C_i|} / 2)$ of
`IsSelfCorrelatingCFESSolution` ($C_i = (m + 1)\gamma (n_i / g_i)^m$). -/
theorem retrospectiveMaxEnt_dilute_cfes_error_le [DecidableEq ι]
    (g ε n : ι → ℝ) (α β γ : ℝ) (m : ℕ) (i : ι)
    (hgi : 0 < g i) (hni : 0 < n i)
    (hstat : deriv (fun x ↦ retrospectiveMaxEntLagrangian g ε α β γ m (Function.update n i x))
      (n i) = 0) :
    let C := ((m : ℝ) + 1) * γ * (n i / g i) ^ m
    n i = g i * Real.exp (-(α + β * ε i)) * Real.exp (-C) ∧
      |n i - g i * Real.exp (-(α + β * ε i)) *
        (1 - ((m : ℝ) + 1) * γ * (n i ^ m / g i ^ m))| ≤
        g i * Real.exp (-(α + β * ε i)) * (C ^ 2 * Real.exp |C| / 2) := by
  intro C
  have hd := hasDerivAt_retrospectiveMaxEntLagrangian g ε α β γ m n i hgi hni
  rw [hd.deriv] at hstat
  have hlog : Real.log (g i / n i) = (α + β * ε i) + C := by
    dsimp only [C]
    linarith
  have hexp : Real.exp (Real.log (g i / n i)) = Real.exp ((α + β * ε i) + C) :=
    congrArg Real.exp hlog
  rw [Real.exp_log (div_pos hgi hni), Real.exp_add] at hexp
  have hni_eq : n i = g i * Real.exp (-(α + β * ε i)) * Real.exp (-C) := by
    rw [Real.exp_neg, Real.exp_neg]
    have hni' : n i ≠ 0 := hni.ne'
    have hgi' : g i ≠ 0 := hgi.ne'
    have hexp_pos : Real.exp (α + β * ε i) ≠ 0 := Real.exp_ne_zero _
    have hexpC_pos : Real.exp C ≠ 0 := Real.exp_ne_zero _
    calc
      n i = g i / (g i / n i) := by field_simp
      _ = g i / (Real.exp (α + β * ε i) * Real.exp C) := by rw [hexp]
      _ = g i * (Real.exp (α + β * ε i))⁻¹ * (Real.exp C)⁻¹ := by field_simp
  refine ⟨hni_eq, ?_⟩
  have hC_eq : 1 - ((m : ℝ) + 1) * γ * (n i ^ m / g i ^ m) = 1 - C := by
    dsimp only [C]
    rw [div_pow]
  rw [hC_eq]
  conv_lhs => rw [hni_eq]
  have hsub :
      g i * Real.exp (-(α + β * ε i)) * Real.exp (-C) -
          g i * Real.exp (-(α + β * ε i)) * (1 - C) =
        (g i * Real.exp (-(α + β * ε i))) * (Real.exp (-C) - (1 - C)) := by
    ring
  rw [hsub, abs_mul, abs_of_pos (mul_pos hgi (Real.exp_pos _))]
  exact mul_le_mul_of_nonneg_left (abs_exp_neg_sub_one_sub_le C)
    (mul_pos hgi (Real.exp_pos _)).le

end RetrospectiveConstraint

section OccupancyAndLimits

/-- Positivity characterization of the self-correlating CFES factor for $\gamma = c > 0$ and
$1 \le m$: $1 - (m + 1) c (n_i^m / g_i^m) \ge 0$ if and only if $n_i / g_i \le n_c$
(`eqn:max_occupancy`). -/
theorem selfCorrelatingFactor_nonneg_iff {c g_i n_i : ℝ} {m : ℕ}
    (hc : 0 < c)
    (hm : 1 ≤ m)
    (hg : 0 < g_i)
    (hn : 0 ≤ n_i) :
    0 ≤ 1 - ((m : ℝ) + 1) * c * (n_i ^ m / g_i ^ m) ↔
      n_i / g_i ≤ maxOccupancy c m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hK : 0 < ((m : ℝ) + 1) * c := by positivity
  have hK_nonneg : 0 ≤ 1 / (((m : ℝ) + 1) * c) := div_nonneg zero_le_one hK.le
  have hy_nonneg : 0 ≤ n_i / g_i := div_nonneg hn hg.le
  rw [maxOccupancy_apply, ← div_pow]
  calc
    0 ≤ 1 - ((m : ℝ) + 1) * c * (n_i / g_i) ^ m
      ↔ ((m : ℝ) + 1) * c * (n_i / g_i) ^ m ≤ 1 := sub_nonneg
    _ ↔ (n_i / g_i) ^ m ≤ 1 / (((m : ℝ) + 1) * c) := by
        rw [le_div_iff₀' hK]
    _ ↔ (n_i / g_i) ^ (m : ℝ) ≤
          ((1 / (((m : ℝ) + 1) * c)) ^ ((1 : ℝ) / (m : ℝ))) ^ (m : ℝ) := by
        rw [Real.rpow_natCast, ← Real.rpow_mul hK_nonneg, one_div_mul_cancel hm_ne, Real.rpow_one]
    _ ↔ n_i / g_i ≤ (1 / (((m : ℝ) + 1) * c)) ^ ((1 : ℝ) / (m : ℝ)) :=
        Real.rpow_le_rpow_iff hy_nonneg (Real.rpow_nonneg hK_nonneg _) hm_pos

/-- At the critical single-state occupancy $n_c = \{(m + 1)c\}^{-1/m}$ (`eqn:max_occupancy`),
the self-correlating CFES factor vanishes identically. -/
theorem selfCorrelatingFactor_maxOccupancy_eq_zero {c : ℝ} {m : ℕ}
    (hc : 0 < c)
    (hm : 1 ≤ m) :
    1 - ((m : ℝ) + 1) * c * maxOccupancy c m ^ m = 0 := by
  have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hm)).ne'
  have hK : 0 < ((m : ℝ) + 1) * c := by positivity
  have hK_nonneg : 0 ≤ 1 / (((m : ℝ) + 1) * c) := div_nonneg zero_le_one hK.le
  rw [maxOccupancy_apply, ← Real.rpow_natCast, ← Real.rpow_mul hK_nonneg,
    one_div_mul_cancel hm_ne, Real.rpow_one]
  field_simp
  ring

/-- At $m = 0$ with $g_i > 0$, the reduced Haldane degeneracy $\tilde{g}_i = g_i(1 - c)$ diverges
to $-\infty$ as $c \to +\infty$, excluding $m = 0$ from the physical self-correlating domain
(`sect:self_corr`, line 175). -/
theorem unphysical_m_zero_tendsto {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g n : ι → ℝ) (i : ι) (hg : 0 < g i) :
    Tendsto (fun c : ℝ ↦ nonlinearHaldaneDegeneracyZpow g (diagCoupling c) n 0 i)
      atTop atBot := by
  have heq : (fun c : ℝ ↦ nonlinearHaldaneDegeneracyZpow g (diagCoupling c) n 0 i) =
      fun c : ℝ ↦ g i + (-c * g i) := by
    ext c
    simp only [nonlinearHaldaneDegeneracyZpow_apply, zpow_zero, zero_sub, zpow_neg_one,
      div_inv_eq_mul, one_mul, sum_diagCoupling_mul]
    ring
  rw [heq]
  exact tendsto_const_nhds.add_atBot
    ((tendsto_neg_atTop_atBot.comp tendsto_id).atBot_mul_const hg)

/-- At $m = -1$ with attractive coupling $c < 0$ and $g_i > 0$, the integer-exponent Haldane
degeneracy diverges to $+\infty$ as the population $x \to 0^+$. -/
theorem unphysical_m_neg_one_tendsto_atTop {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ι → ℝ) (c : ℝ) (i : ι)
    (hg : 0 < g i)
    (hc : c < 0) :
    Tendsto (fun x : ℝ ↦ nonlinearHaldaneDegeneracyZpow g (diagCoupling c) (fun _ ↦ x) (-1) i)
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have heq : (fun x : ℝ ↦ nonlinearHaldaneDegeneracyZpow g (diagCoupling c) (fun _ ↦ x) (-1) i) =
      fun x : ℝ ↦ g i + ((-c) * g i ^ 2) * x⁻¹ := by
    ext x
    simp only [nonlinearHaldaneDegeneracyZpow_apply, sum_diagCoupling_mul, zpow_neg_one]
    have hgi : g i ≠ 0 := hg.ne'
    have hpow : g i ^ ((-1 : ℤ) - 1) = (g i ^ 2)⁻¹ := by
      have : (-1 : ℤ) - 1 = -(2 : ℕ) := by norm_num
      rw [this, zpow_neg, zpow_natCast]
    rw [hpow]
    field_simp
    ring
  rw [heq]
  have hpos : 0 < (-c) * g i ^ 2 := mul_pos (neg_pos.mpr hc) (sq_pos_of_pos hg)
  exact tendsto_const_nhds.add_atTop (tendsto_inv_nhdsGT_zero.const_mul_atTop hpos)

/-- At $m = -1$ with repulsive coupling $c > 0$ and $g_i > 0$, the integer-exponent Haldane
degeneracy diverges to $-\infty$ as the population $x \to 0^+$. -/
theorem unphysical_m_neg_one_tendsto_atBot {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ι → ℝ) (c : ℝ) (i : ι)
    (hg : 0 < g i)
    (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ nonlinearHaldaneDegeneracyZpow g (diagCoupling c) (fun _ ↦ x) (-1) i)
      (nhdsWithin 0 (Set.Ioi 0)) atBot := by
  have heq : (fun x : ℝ ↦ nonlinearHaldaneDegeneracyZpow g (diagCoupling c) (fun _ ↦ x) (-1) i) =
      fun x : ℝ ↦ g i + -((c * g i ^ 2) * x⁻¹) := by
    ext x
    simp only [nonlinearHaldaneDegeneracyZpow_apply, sum_diagCoupling_mul, zpow_neg_one]
    have hgi : g i ≠ 0 := hg.ne'
    have hpow : g i ^ ((-1 : ℤ) - 1) = (g i ^ 2)⁻¹ := by
      have : (-1 : ℤ) - 1 = -(2 : ℕ) := by norm_num
      rw [this, zpow_neg, zpow_natCast]
    rw [hpow]
    field_simp
    ring
  rw [heq]
  have hpos : 0 < c * g i ^ 2 := mul_pos hc (sq_pos_of_pos hg)
  exact tendsto_const_nhds.add_atBot
    (tendsto_neg_atTop_atBot.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop hpos))

/-- Recovery of classical Maxwell-Boltzmann statistics in the $m \to \infty$ limit whenever
$0 \le n_i < g_i$ (`sect:self_corr`, line 175). -/
theorem mb_limit_as_m_tendsto_atTop {ι : Type*} (g ε n : ι → ℝ) (α β c : ℝ) (i : ι)
    (hg : 0 < g i)
    (hn : 0 ≤ n i)
    (hng : n i < g i) :
    Tendsto
      (fun m : ℕ ↦ g i * Real.exp (-(α + β * ε i)) *
        (1 - ((m : ℝ) + 1) * c * (n i ^ m / g i ^ m)))
      atTop (nhds (g i * Real.exp (-(α + β * ε i)))) := by
  set r : ℝ := n i / g i
  have hr0 : 0 ≤ r := div_nonneg hn hg.le
  have hr1 : r < 1 := (div_lt_one hg).mpr hng
  have hr_abs : |r| < 1 := abs_lt.mpr ⟨by linarith, hr1⟩
  have hlim1 : Tendsto (fun m : ℕ ↦ (m : ℝ) * r ^ m) atTop (nhds 0) :=
    tendsto_self_mul_const_pow_of_abs_lt_one hr_abs
  have hlim2 : Tendsto (fun m : ℕ ↦ r ^ m) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  have hlim_sum : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) * c * r ^ m) atTop (nhds 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ c * ((m : ℝ) * r ^ m + r ^ m)) atTop (nhds (c * (0 + 0))) :=
      (hlim1.add hlim2).const_mul c
    simp only [add_zero, mul_zero] at h1
    refine h1.congr fun m ↦ ?_
    ring
  have hlim_fac :
      Tendsto (fun m : ℕ ↦ 1 - ((m : ℝ) + 1) * c * (n i ^ m / g i ^ m)) atTop (nhds 1) := by
    have h2 : Tendsto (fun m : ℕ ↦ 1 - ((m : ℝ) + 1) * c * r ^ m) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub hlim_sum
    rw [sub_zero] at h2
    refine h2.congr fun m ↦ ?_
    simp only [r, div_pow]
  simpa using hlim_fac.const_mul (g i * Real.exp (-(α + β * ε i)))

/-- Recovery of classical Maxwell-Boltzmann statistics from `eqn:CFES` at $m = 0$
(`sect:self_corr`, line 175): for $\gamma < 1$, shifting $\alpha \mapsto \alpha - \ln(1 - \gamma)$
converts `IsSelfCorrelatingCFESSolution ... 0` into exact Maxwell-Boltzmann statistics
$n_i = g_i e^{-(\alpha' + \beta \epsilon_i)}$. -/
theorem mb_recovery_m_zero {ι : Type*} (g ε n : ι → ℝ) (α β γ : ℝ) (hγ : γ < 1) :
    IsSelfCorrelatingCFESSolution g ε n α β γ 0 ↔
      ∀ i : ι, n i = g i * Real.exp (-((α - Real.log (1 - γ)) + β * ε i)) := by
  simp only [isSelfCorrelatingCFESSolution_iff, Nat.cast_zero, zero_add, one_mul, pow_zero,
    div_self (one_ne_zero : (1 : ℝ) ≠ 0), mul_one]
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ
  refine forall_congr' fun i ↦ ?_
  have hexp : Real.exp (-((α - Real.log (1 - γ)) + β * ε i)) =
      Real.exp (-(α + β * ε i)) * (1 - γ) := by
    have harg : -((α - Real.log (1 - γ)) + β * ε i) = -(α + β * ε i) + Real.log (1 - γ) := by
      ring
    rw [harg, Real.exp_add, Real.exp_log h1γ]
  rw [hexp]
  constructor <;> intro h <;> linarith

/-- Recovery of classical Maxwell-Boltzmann statistics from `eqn:CFES` at $m = -1$
(`sect:self_corr`, line 175): `IsSelfCorrelatingCFESSolutionZpow ... (-1)` collapses the factor
$(m + 1)\gamma$ to zero, yielding exact Maxwell-Boltzmann statistics
$n_i = g_i e^{-(\alpha + \beta \epsilon_i)}$ (and similarly `IsOrigCFESSolution ... 0`). -/
theorem mb_recovery_m_neg_one {ι : Type*} (g ε n : ι → ℝ) (α β γ : ℝ) :
    (IsSelfCorrelatingCFESSolutionZpow g ε n α β γ (-1) ↔
      ∀ i : ι, n i = g i * Real.exp (-(α + β * ε i))) ∧
    (IsOrigCFESSolution g ε n α β γ 0 ↔
      ∀ i : ι, n i = g i * Real.exp (-(α + β * ε i))) := by
  simp [isSelfCorrelatingCFESSolutionZpow_iff, isOrigCFESSolution_iff]

/-- Special-case evaluations of the self-correlating CFES equation (`eqn:CFES`):
(1) $c = 0$ yields exact Maxwell-Boltzmann statistics for every $m$;
(2) $m = 1, c = 1$ and $m = 1, c = -1$ give the unit-coupling branches $1 \mp 2(n_i / g_i)$
(`sect:self_corr`, line 175);
(3) $m = 1, c = 1/2$ and $m = 1, c = -1/2$ give the first-order dilute Fermi-Dirac and
Bose-Einstein expansions $n_i = g_i e^{-(\alpha + \beta \epsilon_i)}(1 \mp n_i / g_i)$
(`sect:zero_moment_theorem`, line 67). -/
theorem specialCases_mb_fd_be {ι : Type*} (g ε n : ι → ℝ) (α β : ℝ) (m : ℕ) :
    (IsSelfCorrelatingCFESSolution g ε n α β 0 m ↔
      ∀ i : ι, n i = g i * Real.exp (-(α + β * ε i))) ∧
    (IsSelfCorrelatingCFESSolution g ε n α β 1 1 ↔
      ∀ i : ι, n i = g i * Real.exp (-(α + β * ε i)) * (1 - 2 * (n i / g i))) ∧
    (IsSelfCorrelatingCFESSolution g ε n α β (-1) 1 ↔
      ∀ i : ι, n i = g i * Real.exp (-(α + β * ε i)) * (1 + 2 * (n i / g i))) ∧
    (IsSelfCorrelatingCFESSolution g ε n α β (1 / 2) 1 ↔
      ∀ i : ι, n i = g i * Real.exp (-(α + β * ε i)) * (1 - n i / g i)) ∧
    (IsSelfCorrelatingCFESSolution g ε n α β (-(1 / 2)) 1 ↔
      ∀ i : ι, n i = g i * Real.exp (-(α + β * ε i)) * (1 + n i / g i)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [isSelfCorrelatingCFESSolution_iff]
  · simp only [isSelfCorrelatingCFESSolution_iff, Nat.cast_one, pow_one]
    refine forall_congr' fun i ↦ ?_
    constructor <;> intro h <;> exact h.trans (by ring)
  · simp only [isSelfCorrelatingCFESSolution_iff, Nat.cast_one, pow_one]
    refine forall_congr' fun i ↦ ?_
    constructor <;> intro h <;> exact h.trans (by ring)
  · simp only [isSelfCorrelatingCFESSolution_iff, Nat.cast_one, pow_one]
    refine forall_congr' fun i ↦ ?_
    constructor <;> intro h <;> exact h.trans (by ring)
  · simp only [isSelfCorrelatingCFESSolution_iff, Nat.cast_one, pow_one]
    refine forall_congr' fun i ↦ ?_
    constructor <;> intro h <;> exact h.trans (by ring)

end OccupancyAndLimits

end Papers.arxiv_2406_14327
