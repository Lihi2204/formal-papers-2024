module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Padilla, Robert G. C. Smith,
   "Smoothed asymptotics: from number theory to QFT", arXiv:2401.10981 (v1),
   https://arxiv.org/abs/2401.10981. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.MinkowskiSpace
public import Papers.arxiv_2401_10981.Defs
public import Papers.arxiv_2401_10981.EnhancedRegulators
public import Papers.arxiv_2401_10981.GaugeInvariance
public import Papers.arxiv_2401_10981.IrreducibleLoopIntegrals
public import Papers.arxiv_2401_10981.SchwingerProperTime
public import Papers.arxiv_2401_10981.SchwingerRegulators
public import Papers.arxiv_2401_10981.SeriesAndEulerMaclaurin
public import Papers.arxiv_2401_10981.SmoothedAsymptotics
public import Papers.arxiv_2401_10981.VacuumPolarisation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Formalization Notes Counterexamples, Stability Failure, and Joint Pipeline Witness

This module formalizes all remaining Case-1 errata counterexamples, Hardy-stability failure, and
the unified joint non-vacuity witness for Padilla and Smith (`arXiv:2401.10981v1`):

1. **Line 156**: failure of Hardy's stability property for `ramanujanApprox` on the constant
   function `1` and on `id` at `a = 0` (`-1/12 ≠ 5/12`).
2. **Line 284**: the $n = 0$ summation index discrepancy at $z = 0$, giving limit `1/2` rather than
   $\mathrm{Re}\,\zeta(0) = -1/2$, witnessed by `laguerreRegulator 0`.
3. **Lines 304–306**: failure of `IsRegulator (lambdaIntegral n ρ)` (`0 ≠ 1`), together with the
   cutoff `expInvCutoff` satisfying every literal condition stated in the source while failing $C^2$
   regularity and `IsHalfLineSchwartz` at `x = 0` for `lambdaIntegral 1 expInvCutoff`.
4. **Appendix A (`\eqref{VacpolILI}`, `\eqref{VacpolILIreg}`, `\eqref{Vacpolarisationfunct}`)**:
   unphysical $\mathcal{O}(\Lambda^2)$ divergence when $I_0$ is misprinted as $I_2$, exact prefactor
   $-16 N_f C_2 g^2$ versus $-4 N_f C_2 g^2$, and counterexamples to the `-` sign in `line 598`
   ($\mathcal{M} = m^2 - x(1-x)p^2$) under mostly-positive signature.
5. **Joint non-vacuity witness**: simultaneous realization of `HasSchwingerDeriv`,
   `lambdaRegulator`, `spt_alpha_neg_one_enhanced_order_one`, `spt_wuCond_zero_holds`,
   `enhLambdaRegulator`, `wuCond1_rescaledSolution`, `wuCond2_rescaledSolution`,
   `IsDiracGamma`, and `vacPolFermionReg_ward_left` / `vacPolFermionReg_ward_right`.

## Source correspondence

- `QFT1PRDv1revised.tex` (`arXiv:2401.10981v1`):
  Section 2 (line 156), Section 2.2 (lines 284, 304–306), Section 3.1.2, Section 3.2.1, and
  Appendix A (`\eqref{Vacpolarisationfunct}`, `\eqref{VacpolILI}`, `line 598`,
  `\eqref{VacpolILIreg}`).
-/

public section

namespace Papers.arxiv_2401_10981

open MeasureTheory Filter Set Real
open scoped Topology ContDiff

/-! ### 1. Hardy Stability Failure of Ramanujan Summation (Line 156) -/

section HardyStability

private lemma iteratedDeriv_eq_zero_of_le' {f : ℝ → ℝ} {n m : ℕ} (hnm : n ≤ m)
    (hf : iteratedDeriv n f = 0) : iteratedDeriv m f = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  clear hnm
  induction d with
  | zero => simpa using hf
  | succ d ih => rw [← add_assoc, iteratedDeriv_succ, ih]; simp

/-- Failure of Hardy's stability property for `ramanujanApprox` (`line 156`) on `f(x) = 1`:
for every `m ≥ 2` and `a : ℝ`, `C_m(1, a)` differs from `1 + C_m(1, a)` by `1`. -/
theorem ramanujanApprox_not_stable {m : ℕ} (hm : 2 ≤ m) (a : ℝ) :
    let f : ℝ → ℝ := fun _ ↦ 1
    ramanujanApprox m f a ≠ f 1 + ramanujanApprox m (fun x ↦ f (x + 1)) a := by
  intro f
  have h0 := ramanujanApprox_monomial 0 (by omega : 0 + 1 ≤ m) a
  simp only [pow_zero] at h0
  have heq : (fun x : ℝ ↦ f (x + 1)) = f := rfl
  rw [heq, h0]
  intro h
  linarith

/-- Failure of Hardy's stability property for `ramanujanApprox` (`line 156`) on `f(x) = x` at
`a = 0`: `C_m(id, 0) = -1/12 ≠ 5/12 = 1 + C_m(x ↦ x + 1, 0)` for every `m ≥ 2`. -/
theorem ramanujanApprox_not_stable_id {m : ℕ} (hm : 2 ≤ m) :
    let f : ℝ → ℝ := fun x ↦ x
    ramanujanApprox m f 0 ≠ f 1 + ramanujanApprox m (fun x ↦ f (x + 1)) 0 := by
  intro f
  have hf0 : ramanujanApprox m f 0 = -1 / 12 := by
    have h := ramanujanApprox_monomial 1 (by omega : 1 + 1 ≤ m) 0
    simp only [pow_one, zero_pow (by decide : 2 ≠ 0), zero_div, zero_sub] at h
    rw [show f = (fun x : ℝ ↦ x) by rfl, h, show (1 + 1 : ℕ) = 2 by decide, bernoulli'_two]
    norm_num
  let g : ℝ → ℝ := fun x ↦ x + 1
  have hg1 : iteratedDeriv 1 g = fun _ ↦ 1 := by
    ext x
    rw [iteratedDeriv_one]
    exact ((hasDerivAt_id x).add_const (1 : ℝ)).deriv
  have hg2 : iteratedDeriv 2 g = 0 := by
    ext x
    rw [iteratedDeriv_succ, hg1]
    simp
  have hgm : iteratedDeriv m g = 0 := iteratedDeriv_eq_zero_of_le' hm hg2
  have hint : ∫ x in (0 : ℝ)..1, g x = 3 / 2 := by
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 + t) (g x) x := fun x _ ↦ by
      have h := ((hasDerivAt_pow 2 x).div_const 2).add (hasDerivAt_id x)
      rwa [show ((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2 + 1 = g x by dsimp [g]; ring] at h
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_id.add continuous_const).intervalIntegrable 0 1)]
    norm_num
  have hIcc : Finset.Icc 2 m = insert 2 (Finset.Icc 3 m) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hrest : ∑ k ∈ Finset.Icc 3 m,
      ((bernoulli' k : ℝ) / (k.factorial : ℝ)) * iteratedDeriv (k - 1) g 1 = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [iteratedDeriv_eq_zero_of_le' (by omega : 2 ≤ k - 1) hg2, Pi.zero_apply, mul_zero]
  have hg_val : ramanujanApprox m g 0 = -7 / 12 := by
    rw [ramanujanApprox_apply, hint, hgm]
    simp only [Pi.zero_apply, mul_zero, integral_zero, add_zero]
    rw [hIcc, Finset.sum_insert (by simp), hrest, add_zero, bernoulli'_two]
    have hg1_at1 : iteratedDeriv 1 g 1 = 1 := congrFun hg1 1
    rw [show (2 - 1 : ℕ) = 1 by decide, hg1_at1]
    dsimp only [g]
    norm_num
  have hshift : (fun x : ℝ ↦ f (x + 1)) = g := rfl
  rw [hf0, hshift, hg_val]
  dsimp only [f]
  norm_num

end HardyStability

/-! ### 2. Index-Zero Discrepancy at `z = 0` (Line 284) -/

section ZeroIndexDiscrepancy

private lemma re_riemannZeta_neg_zero :
    (riemannZeta (-(0 : ℕ) : ℂ)).re = -1 / 2 := by
  have h := riemannZeta_neg_nat_eq_bernoulli' 0
  rw [bernoulli'_one] at h
  have hre := congrArg Complex.re h
  norm_num at hre ⊢
  exact hre

/-- At `z = 0`, starting the smoothed sum at `n = 0` yields limit `1 / 2` rather than `-1 / 2`
for every enhanced regulator of order `0` (`line 284`). -/
theorem tendsto_smoothed_monomial_nat_zero_of_isEnhancedOrder {η : ℝ → ℝ}
    (hη : IsEnhancedOrder 0 η) :
    Tendsto (fun N : ℝ ↦ ∑' n : ℕ, (n : ℝ) ^ 0 * η ((n : ℝ) / N)) atTop (𝓝 (1 / 2)) := by
  obtain ⟨hreg, _⟩ := (isEnhancedOrder_iff 0 η).mp hη
  have hbase := tendsto_smoothed_monomial_of_isEnhancedOrder 0 hη
  rw [re_riemannZeta_neg_zero] at hbase
  have hlim : Tendsto (fun N : ℝ ↦ 1 + ∑' n : ℕ+, (n : ℝ) ^ 0 * η ((n : ℝ) / N))
      atTop (𝓝 (1 / 2)) := by
    convert (tendsto_const_nhds (x := (1 : ℝ))).add hbase using 2
    norm_num
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
  have hpnat : Summable (fun n : ℕ+ ↦ (n : ℝ) ^ 0 * η ((n : ℝ) / N)) :=
    (summable_pnat_of_isHalfLineSchwartz
      ((hreg.isHalfLineSchwartz.scale (inv_pos.mpr hN)).mul_pow 0)).congr
      fun n ↦ by simp [div_eq_inv_mul]
  have hnat_succ : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ 0 * η (((k + 1 : ℕ) : ℝ) / N)) :=
    (Equiv.pnatEquivNat.symm.summable_iff
      (f := fun n : ℕ+ ↦ (n : ℝ) ^ 0 * η ((n : ℝ) / N))).mpr hpnat
  rw [Summable.tsum_eq_zero_add ((summable_nat_add_iff 1).mp hnat_succ)]
  simp only [Nat.cast_zero, pow_zero, zero_div, hreg.eval_zero, mul_one]
  congr 1
  exact (Equiv.pnatEquivNat.symm.tsum_eq
    (f := fun n : ℕ+ ↦ (n : ℝ) ^ 0 * η ((n : ℝ) / N))).symm

/-- For any enhanced regulator of order `0`, the `n = 0`-indexed monomial sum at `z = 0` does
not converge to `Re ζ(0) = -1 / 2`. -/
theorem not_tendsto_smoothed_monomial_nat_zero_riemannZeta {η : ℝ → ℝ}
    (hη : IsEnhancedOrder 0 η) :
    ¬ Tendsto (fun N : ℝ ↦ ∑' n : ℕ, (n : ℝ) ^ 0 * η ((n : ℝ) / N))
        atTop (𝓝 (riemannZeta (-(0 : ℕ) : ℂ)).re) := by
  intro ht
  have heq := tendsto_nhds_unique (tendsto_smoothed_monomial_nat_zero_of_isEnhancedOrder hη) ht
  rw [re_riemannZeta_neg_zero] at heq
  linarith

/-- The Laguerre regulator `laguerreRegulator 0` is an enhanced regulator of order `0`. -/
theorem laguerreRegulator_zero_isEnhancedOrder : IsEnhancedOrder 0 (laguerreRegulator 0) := by
  obtain ⟨hreg, hm⟩ := (isEnhancedRange_iff 0 0 (laguerreRegulator 0)).mp
    (laguerreRegulator_isEnhancedRange 0)
  exact (isEnhancedOrder_iff 0 _).mpr ⟨hreg, hm 0 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)⟩

/-- Concrete `line 284` counterexample using `laguerreRegulator 0`. -/
theorem not_tendsto_smoothed_monomial_nat_zero_laguerre :
    ¬ Tendsto (fun N : ℝ ↦ ∑' n : ℕ, (n : ℝ) ^ 0 * laguerreRegulator 0 ((n : ℝ) / N))
        atTop (𝓝 (riemannZeta (-(0 : ℕ) : ℂ)).re) :=
  not_tendsto_smoothed_monomial_nat_zero_riemannZeta laguerreRegulator_zero_isEnhancedOrder

end ZeroIndexDiscrepancy

/-! ### 3. Schwinger Integral Vanishing at Zero and `expInvCutoff` Counterexample (Lines 304–306) -/

section SchwingerCutoffErrata

/-- Literal `\eqref{lambdan}` fails `IsRegulator` for every `n ≥ 1` and every `ρ`, because
`lambdaIntegral n ρ 0 = 0 ≠ 1`. -/
theorem not_isRegulator_lambdaIntegral {n : ℕ} (hn : 1 ≤ n) (ρ : ℝ → ℝ) :
    ¬ IsRegulator (lambdaIntegral n ρ) := fun h ↦ by
  have h0 := h.eval_zero
  rw [lambdaIntegral_zero hn ρ] at h0
  norm_num at h0

/-- Smooth Schwinger cutoff candidate `ρ(u) = e^{-1/u}` (`u > 0`) and `0` (`u ≤ 0`). -/
noncomputable def expInvCutoff (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else Real.exp (-1 / u)

theorem expInvCutoff_def :
    expInvCutoff = fun u : ℝ ↦ if u ≤ 0 then 0 else Real.exp (-1 / u) := by rfl

@[simp] theorem expInvCutoff_apply (u : ℝ) :
    expInvCutoff u = if u ≤ 0 then 0 else Real.exp (-1 / u) := by rfl

theorem expInvCutoff_of_pos {u : ℝ} (hu : 0 < u) :
    expInvCutoff u = Real.exp (-1 / u) := by
  simp [expInvCutoff_apply, not_le.mpr hu]

theorem expInvCutoff_of_nonpos {u : ℝ} (hu : u ≤ 0) :
    expInvCutoff u = 0 := by
  simp [expInvCutoff_apply, hu]

/-- `expInvCutoff` takes values in `[0, 1]` everywhere. -/
theorem expInvCutoff_bounds (u : ℝ) : 0 ≤ expInvCutoff u ∧ expInvCutoff u ≤ 1 := by
  by_cases hu : u ≤ 0
  · rw [expInvCutoff_of_nonpos hu]; norm_num
  · push Not at hu
    rw [expInvCutoff_of_pos hu]
    exact ⟨(Real.exp_pos _).le,
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) hu.le)⟩

/-- `expInvCutoff` is smooth (`ContDiff ℝ ∞`) on `(0, ∞)`. -/
theorem contDiffOn_expInvCutoff_Ioi : ContDiffOn ℝ ∞ expInvCutoff (Ioi 0) := by
  have hcd : ContDiffOn ℝ ∞ (fun u : ℝ ↦ Real.exp (-1 / u)) (Ioi 0) :=
    (contDiffOn_const.div contDiffOn_id fun _ hx ↦ ne_of_gt hx).exp
  exact hcd.congr fun _ hx ↦ expInvCutoff_of_pos hx

/-- `expInvCutoff u / u ^ k → 0` as `u → 0⁺` for every `k : ℕ`. -/
theorem tendsto_expInvCutoff_div_pow_zero (k : ℕ) :
    Tendsto (fun u : ℝ ↦ expInvCutoff u / u ^ k) (𝓝[>] 0) (𝓝 0) := by
  have hlim := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp tendsto_inv_nhdsGT_zero
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
  simp only [Function.comp_apply, expInvCutoff_of_pos hu, neg_div, one_div]
  rw [inv_pow, div_eq_mul_inv]
  ring

/-- `expInvCutoff` is continuous everywhere on `ℝ`. -/
theorem continuous_expInvCutoff : Continuous expInvCutoff := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : expInvCutoff =ᶠ[𝓝 x] 0 := by
      filter_upwards [isOpen_Iio.mem_nhds hx] with u (hu : u < 0)
      exact expInvCutoff_of_nonpos hu.le
    exact continuousAt_const.congr hev.symm
  · have hIic : ContinuousWithinAt expInvCutoff (Iic 0) 0 :=
      continuousWithinAt_const.congr (fun u hu ↦ expInvCutoff_of_nonpos hu)
        (expInvCutoff_of_nonpos le_rfl)
    have hIoi : ContinuousWithinAt expInvCutoff (Ioi 0) 0 := by
      rw [ContinuousWithinAt, expInvCutoff_of_nonpos le_rfl]
      simpa only [pow_zero, div_one] using tendsto_expInvCutoff_div_pow_zero 0
    have hunion := hIic.union hIoi
    rwa [Iic_union_Ioi, continuousWithinAt_univ] at hunion
  · have hev : expInvCutoff =ᶠ[𝓝 x] fun u ↦ Real.exp (-1 / u) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with u (hu : 0 < u)
      exact expInvCutoff_of_pos hu
    have hcont : ContinuousAt (fun u : ℝ ↦ Real.exp (-1 / u)) x :=
      Real.continuous_exp.continuousAt.comp (continuousAt_const.div continuousAt_id hx.ne')
    exact hcont.congr hev.symm

/-- `expInvCutoff u → 1` as `u → ∞`. -/
theorem tendsto_expInvCutoff_atTop : Tendsto expInvCutoff atTop (𝓝 1) := by
  have hexp : Tendsto (fun u : ℝ ↦ Real.exp (-1 / u)) atTop (𝓝 (Real.exp 0)) :=
    (Real.continuous_exp.tendsto 0).comp
      ((tendsto_const_nhds (x := (-1 : ℝ))).div_atTop tendsto_id)
  rw [Real.exp_zero] at hexp
  refine hexp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  exact (expInvCutoff_of_pos hu).symm

private lemma integrableOn_one_sub_expInvCutoff_mul_exp {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun u : ℝ ↦ (1 - expInvCutoff u) * Real.exp (-(u * x ^ 2))) (Ioi (0 : ℝ)) := by
  have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx
  have hcont : Continuous (fun u : ℝ ↦ (1 - expInvCutoff u) * Real.exp (-(u * x ^ 2))) :=
    (continuous_const.sub continuous_expInvCutoff).mul
      (Real.continuous_exp.comp (continuous_id.mul continuous_const).neg)
  refine (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 hx2).mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
  have hbd := expInvCutoff_bounds u
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith [hbd.2]),
    abs_of_pos (Real.exp_pos _), pow_zero, one_mul, mul_comm u (x ^ 2)]
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right (show 1 - expInvCutoff u ≤ 1 by linarith [hbd.1])
      (Real.exp_pos _).le

private lemma one_sub_lambdaIntegral_expInvCutoff_eq {x : ℝ} (hx : 0 < x) :
    1 - lambdaIntegral 1 expInvCutoff x =
      x ^ 2 * ∫ u in Ioi (0 : ℝ), (1 - expInvCutoff u) * Real.exp (-(u * x ^ 2)) := by
  have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx
  have hint_one : IntegrableOn (fun u : ℝ ↦ x ^ 2 * Real.exp (-(u * x ^ 2))) (Ioi (0 : ℝ)) :=
    ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 hx2).const_mul (x ^ 2)).congr
      (ae_of_all _ fun u ↦ by simp only [pow_zero, one_mul, mul_comm (x ^ 2) u])
  have hint_sub := (integrableOn_one_sub_expInvCutoff_mul_exp hx).const_mul (x ^ 2)
  have heq_one : ∫ u in Ioi (0 : ℝ), x ^ 2 * Real.exp (-(u * x ^ 2)) = 1 := by
    have h0 := TauCeti.integral_pow_mul_exp_neg_mul_Ioi 0 hx2
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one,
      one_div] at h0
    have hcongr : (∫ u in Ioi (0 : ℝ), x ^ 2 * Real.exp (-(u * x ^ 2))) =
        x ^ 2 * ∫ u in Ioi (0 : ℝ), Real.exp (-(x ^ 2 * u)) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by rw [mul_comm u (x ^ 2)]
    rw [hcongr, h0, mul_inv_cancel₀ hx2.ne']
  have hcongr_lam :
      (∫ u in Ioi (0 : ℝ), u⁻¹ * expInvCutoff u * (u * x ^ 2) ^ 1 * Real.exp (-(u * x ^ 2))) =
        ∫ u in Ioi (0 : ℝ),
          (x ^ 2 * Real.exp (-(u * x ^ 2)) -
            x ^ 2 * ((1 - expInvCutoff u) * Real.exp (-(u * x ^ 2)))) :=
    setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ by
      rw [pow_one]
      calc u⁻¹ * expInvCutoff u * (u * x ^ 2) * Real.exp (-(u * x ^ 2))
          = (u⁻¹ * u) * (expInvCutoff u * x ^ 2 * Real.exp (-(u * x ^ 2))) := by ring
        _ = _ := by rw [inv_mul_cancel₀ hu.ne', one_mul]; ring
  rw [lambdaIntegral_apply, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
    hcongr_lam, integral_sub hint_one hint_sub, heq_one, integral_const_mul]
  ring

private lemma one_sub_expInvCutoff_ge_half_div {u : ℝ} (hu : 1 ≤ u) :
    (1 / 2 : ℝ) * u⁻¹ ≤ 1 - expInvCutoff u := by
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have ht0 : 0 ≤ u⁻¹ := inv_nonneg.mpr hu0.le
  have ht1 : u⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hu
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
    (sub_nonneg.mpr ht1) ht0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_neg, mul_one, Real.exp_zero] at hconv
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexpm1 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) hexp1
  have hle : Real.exp (-u⁻¹) ≤ (1 - u⁻¹) + u⁻¹ * (1 / 2) :=
    hconv.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hexpm1 ht0))
  rw [expInvCutoff_of_pos hu0, show (-1 / u : ℝ) = -u⁻¹ by ring]
  linarith

/-- `(1 - lambdaIntegral 1 expInvCutoff x) / x ^ 2 → ∞` as `x → 0⁺`. -/
theorem tendsto_one_sub_lambdaIntegral_div_sq_expInvCutoff :
    Tendsto (fun x : ℝ ↦ (1 - lambdaIntegral 1 expInvCutoff x) / x ^ 2) (𝓝[>] 0) atTop := by
  have hlim : Tendsto (fun x : ℝ ↦ (Real.exp (-1) / 2) * (2 * -Real.log x)) (𝓝[>] 0) atTop :=
    ((tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).const_mul_atTop
      (by norm_num : (0 : ℝ) < 2)).const_mul_atTop (by positivity)
  refine tendsto_atTop_mono' _ ?_ hlim
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
  have hx0 : 0 < x := hx.1
  have hx1 : x < 1 := hx.2
  have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx0
  have hx2_inv : 1 < (x ^ 2)⁻¹ := (one_lt_inv₀ hx2).mpr (by nlinarith)
  rw [one_sub_lambdaIntegral_expInvCutoff_eq hx0, mul_div_cancel_left₀ _ hx2.ne']
  have hmono_set :
      ∫ u in Ioc 1 (x ^ 2)⁻¹, (1 - expInvCutoff u) * Real.exp (-(u * x ^ 2)) ≤
        ∫ u in Ioi (0 : ℝ), (1 - expInvCutoff u) * Real.exp (-(u * x ^ 2)) :=
    setIntegral_mono_set (integrableOn_one_sub_expInvCutoff_mul_exp hx0)
      (ae_of_all _ fun u ↦ mul_nonneg (by linarith [(expInvCutoff_bounds u).2])
        (Real.exp_pos _).le)
      (Eventually.of_forall (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi zero_le_one)))
  have hIoc_inv :
      ∫ u in Ioc 1 (x ^ 2)⁻¹, (Real.exp (-1) / 2) * u⁻¹ ≤
        ∫ u in Ioc 1 (x ^ 2)⁻¹, (1 - expInvCutoff u) * Real.exp (-(u * x ^ 2)) := by
    have hint_inv : IntegrableOn (fun u : ℝ ↦ (Real.exp (-1) / 2) * u⁻¹) (Ioc 1 (x ^ 2)⁻¹) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx2_inv.le).mp
        (intervalIntegral.intervalIntegrable_inv
          (fun u hu ↦ ne_of_mem_of_not_mem hu (notMem_uIcc_of_lt zero_lt_one
            (lt_trans zero_lt_one hx2_inv))) continuousOn_id)).const_mul _
    refine setIntegral_mono_on hint_inv
      ((integrableOn_one_sub_expInvCutoff_mul_exp hx0).mono_set
        (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi zero_le_one)))
      measurableSet_Ioc fun u hu ↦ ?_
    have hux2 : u * x ^ 2 ≤ 1 := calc
      u * x ^ 2 ≤ (x ^ 2)⁻¹ * x ^ 2 := mul_le_mul_of_nonneg_right hu.2 hx2.le
      _ = 1 := inv_mul_cancel₀ hx2.ne'
    have hexp_le : Real.exp (-1) ≤ Real.exp (-(u * x ^ 2)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hu_exp : (Real.exp (-1) / 2) * u⁻¹ = ((1 / 2 : ℝ) * u⁻¹) * Real.exp (-1) := by ring
    rw [hu_exp]
    exact mul_le_mul (one_sub_expInvCutoff_ge_half_div hu.1.le) hexp_le
      (Real.exp_pos _).le (by linarith [(expInvCutoff_bounds u).2])
  have heval :
      (∫ u in Ioc 1 (x ^ 2)⁻¹, (Real.exp (-1) / 2) * u⁻¹) =
        (Real.exp (-1) / 2) * (2 * -Real.log x) := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hx2_inv.le,
      integral_inv_of_pos zero_lt_one (lt_trans zero_lt_one hx2_inv),
      div_one, Real.log_inv, Real.log_pow]
    push_cast; ring
  exact le_trans heval.symm.le (hIoc_inv.trans hmono_set)

/-- `(1 - lambdaIntegral 1 expInvCutoff x) / x → 0` as `x → 0⁺`. -/
theorem tendsto_one_sub_lambdaIntegral_div_expInvCutoff :
    Tendsto (fun x : ℝ ↦ (1 - lambdaIntegral 1 expInvCutoff x) / x) (𝓝[>] 0) (𝓝 0) := by
  have hlim : Tendsto (fun x : ℝ ↦ 2 * x - 2 * (x * Real.log x)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun x : ℝ ↦ 2 * x - 2 * (x * Real.log x)) :=
      (continuous_const.mul continuous_id).sub (continuous_const.mul Real.continuous_mul_log)
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [self_mem_nhdsWithin] with x (hx0 : 0 < x)
    rw [one_sub_lambdaIntegral_expInvCutoff_eq hx0]
    refine div_nonneg (mul_nonneg (sq_nonneg x) (setIntegral_nonneg measurableSet_Ioi fun u _ ↦
      mul_nonneg (by linarith [(expInvCutoff_bounds u).2]) (Real.exp_pos _).le)) hx0.le
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    have hx0 : 0 < x := hx.1
    have hx1 : x < 1 := hx.2
    have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx0
    have hx2_inv : 1 < (x ^ 2)⁻¹ := (one_lt_inv₀ hx2).mpr (by nlinarith)
    let f : ℝ → ℝ := fun u ↦ (1 - expInvCutoff u) * Real.exp (-(u * x ^ 2))
    have hint : IntegrableOn f (Ioi (0 : ℝ)) := integrableOn_one_sub_expInvCutoff_mul_exp hx0
    have hsplit1 : ∫ u in Ioi (0 : ℝ), f u =
        (∫ u in Ioc (0 : ℝ) 1, f u) + ∫ u in Ioi (1 : ℝ), f u := by
      rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
      exact setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi zero_le_one))
    have hsplit2 : ∫ u in Ioi (1 : ℝ), f u =
        (∫ u in Ioc 1 (x ^ 2)⁻¹, f u) + ∫ u in Ioi (x ^ 2)⁻¹, f u := by
      rw [← Ioc_union_Ioi_eq_Ioi hx2_inv.le]
      exact setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi zero_le_one)))
        (hint.mono_set (Ioi_subset_Ioi (by positivity)))
    have hb1 : ∫ u in Ioc (0 : ℝ) 1, f u ≤ 1 := by
      have h1_int : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioc (0 : ℝ) 1) :=
        continuousOn_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hle : ∫ u in Ioc (0 : ℝ) 1, f u ≤ ∫ _ in Ioc (0 : ℝ) 1, (1 : ℝ) :=
        setIntegral_mono_on (hint.mono_set Ioc_subset_Ioi_self) h1_int measurableSet_Ioc
          fun u hu ↦ by
            have hbd := expInvCutoff_bounds u
            have hux2 : 0 ≤ u * x ^ 2 := mul_nonneg hu.1.le (sq_nonneg x)
            calc f u ≤ 1 * 1 := mul_le_mul (by linarith [hbd.1])
                  (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hux2)) (Real.exp_pos _).le zero_le_one
              _ = 1 := one_mul 1
      simpa using hle
    have h1_sub : ∀ {u : ℝ}, 0 < u → 1 - expInvCutoff u ≤ u⁻¹ := fun {u} hu ↦ by
      rw [expInvCutoff_of_pos hu, neg_div, one_div]
      linarith [Real.add_one_le_exp (-u⁻¹)]
    have hb2 : ∫ u in Ioc 1 (x ^ 2)⁻¹, f u ≤ -2 * Real.log x := by
      have hint_inv : IntegrableOn (fun u : ℝ ↦ u⁻¹) (Ioc 1 (x ^ 2)⁻¹) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hx2_inv.le).mp
          (intervalIntegral.intervalIntegrable_inv
            (fun u hu ↦ ne_of_mem_of_not_mem hu (notMem_uIcc_of_lt zero_lt_one
              (lt_trans zero_lt_one hx2_inv))) continuousOn_id)
      have hle := setIntegral_mono_on
        (hint.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi zero_le_one)))
        hint_inv measurableSet_Ioc fun u hu ↦ by
          have hu0 : 0 < u := lt_trans zero_lt_one hu.1
          calc f u ≤ u⁻¹ * 1 := mul_le_mul (h1_sub hu0)
                (Real.exp_le_one_iff.mpr (by nlinarith)) (Real.exp_pos _).le (by positivity)
            _ = u⁻¹ := mul_one _
      have heval_inv : ∫ u in Ioc 1 (x ^ 2)⁻¹, u⁻¹ = -2 * Real.log x := by
        rw [← intervalIntegral.integral_of_le hx2_inv.le,
          integral_inv_of_pos zero_lt_one (lt_trans zero_lt_one hx2_inv),
          div_one, Real.log_inv, Real.log_pow]
        push_cast; ring
      exact hle.trans heval_inv.le
    have hb3 : ∫ u in Ioi (x ^ 2)⁻¹, f u ≤ 1 := by
      have hint_exp0 :
          IntegrableOn (fun u : ℝ ↦ x ^ 2 * Real.exp (-(x ^ 2 * u))) (Ioi (0 : ℝ)) :=
        (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 hx2).const_mul (x ^ 2) |>.congr
          (ae_of_all _ fun _ ↦ by simp only [pow_zero, one_mul])
      have hint_exp : IntegrableOn (fun u : ℝ ↦ x ^ 2 * Real.exp (-(x ^ 2 * u)))
          (Ioi (x ^ 2)⁻¹) :=
        hint_exp0.mono_set (Ioi_subset_Ioi (by positivity))
      have heval_exp :
          ∫ u in Ioi (x ^ 2)⁻¹, x ^ 2 * Real.exp (-(x ^ 2 * u)) = Real.exp (-1) := by
        have hd : ∀ u ∈ Ici (x ^ 2)⁻¹,
            HasDerivAt (fun t : ℝ ↦ -Real.exp (-(x ^ 2 * t)))
              (x ^ 2 * Real.exp (-(x ^ 2 * u))) u := fun u _ ↦ by
          have h1 : HasDerivAt (fun t : ℝ ↦ -(x ^ 2) * t) (-(x ^ 2)) u := by
            simpa only [id_eq, mul_one] using (hasDerivAt_id u).const_mul (-(x ^ 2))
          have h2 := ((Real.hasDerivAt_exp (-(x ^ 2) * u)).comp u h1).neg
          convert h2 using 1
          · ext t; simp only [Function.comp_apply, Pi.neg_apply, neg_mul]
          · simp only [neg_mul]; ring
        have htop : Tendsto (fun t : ℝ ↦ -Real.exp (-(x ^ 2 * t))) atTop (𝓝 0) := by
          simpa only [Function.comp_apply, id_eq, neg_zero] using
            (Real.tendsto_exp_atBot.comp
              (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hx2))).neg
        rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hd hint_exp htop,
          mul_inv_cancel₀ hx2.ne']
        ring
      have hle := setIntegral_mono_on (hint.mono_set (Ioi_subset_Ioi (by positivity))) hint_exp
        measurableSet_Ioi fun u (hu : (x ^ 2)⁻¹ < u) ↦ by
          have hu0 : 0 < u := lt_trans (by positivity) hu
          have hu_inv : u⁻¹ ≤ x ^ 2 := (inv_le_comm₀ hu0 hx2).mpr hu.le
          dsimp only [f]
          rw [mul_comm u (x ^ 2)]
          exact mul_le_mul_of_nonneg_right ((h1_sub hu0).trans hu_inv) (Real.exp_pos _).le
      rw [heval_exp] at hle
      exact hle.trans (Real.exp_le_one_iff.mpr (by norm_num))
    rw [one_sub_lambdaIntegral_expInvCutoff_eq hx0,
      show x ^ 2 * (∫ u in Ioi (0 : ℝ), f u) / x = x * ∫ u in Ioi (0 : ℝ), f u by
        field_simp [hx0.ne'],
      hsplit1, hsplit2]
    have hsum : (∫ u in Ioc 0 1, f u) +
        ((∫ u in Ioc 1 (x ^ 2)⁻¹, f u) + ∫ u in Ioi (x ^ 2)⁻¹, f u) ≤
        2 - 2 * Real.log x := by linarith
    calc x * ((∫ u in Ioc 0 1, f u) +
          ((∫ u in Ioc 1 (x ^ 2)⁻¹, f u) + ∫ u in Ioi (x ^ 2)⁻¹, f u))
        ≤ x * (2 - 2 * Real.log x) := mul_le_mul_of_nonneg_left hsum hx0.le
      _ = 2 * x - 2 * (x * Real.log x) := by ring

/-- Any extension of `lambdaIntegral 1 expInvCutoff` to `ℝ` fails `ContDiff ℝ 2`
(`lines 304–306`). -/
theorem not_contDiff_two_extension_lambdaIntegral_expInvCutoff {f : ℝ → ℝ}
    (hf_eq : Set.EqOn f (lambdaIntegral 1 expInvCutoff) (Ioi 0)) :
    ¬ ContDiff ℝ 2 f := by
  intro hf
  have hf_diff : Differentiable ℝ f := hf.differentiable (by decide)
  have hf'_diff : Differentiable ℝ (deriv f) := hf.differentiable_deriv_two
  have hf_lim : Tendsto f (𝓝[>] 0) (𝓝 1) := by
    have hsub : Tendsto (fun x : ℝ ↦ x * ((1 - lambdaIntegral 1 expInvCutoff x) / x))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using (continuous_id.tendsto 0 |>.mono_left nhdsWithin_le_nhds).mul
        tendsto_one_sub_lambdaIntegral_div_expInvCutoff
    have h1 : Tendsto (fun x : ℝ ↦ 1 - x * ((1 - lambdaIntegral 1 expInvCutoff x) / x))
        (𝓝[>] 0) (𝓝 1) := by simpa using tendsto_const_nhds.sub hsub
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [hf_eq hx]; field_simp [hx.ne']; ring
  have hf0 : f 0 = 1 :=
    tendsto_nhds_unique (hf.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hf_lim
  have hf'0 : deriv f 0 = 0 := by
    have hsl := (hasDerivAt_iff_tendsto_slope.mp hf_diff.differentiableAt.hasDerivAt).mono_left
      (nhdsWithin_mono 0 (s := Ioi (0 : ℝ)) fun _ hx ↦ ne_of_gt hx)
    have hsl0 : Tendsto (slope f 0) (𝓝[>] 0) (𝓝 0) := by
      have hneg : Tendsto (fun x : ℝ ↦ -((1 - lambdaIntegral 1 expInvCutoff x) / x))
          (𝓝[>] 0) (𝓝 0) := by
        simpa only [neg_zero] using tendsto_one_sub_lambdaIntegral_div_expInvCutoff.neg
      refine hneg.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      simp only [slope_def_field, hf0, sub_zero, hf_eq hx]
      ring
    exact tendsto_nhds_unique hsl hsl0
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hf.continuous_iteratedDeriv 2 le_rfl).continuousOn (s := Icc (0 : ℝ) 1))
  have hbd : ∀ x ∈ Ioo (0 : ℝ) 1, (1 - f x) / x ^ 2 ≤ M := fun x hx ↦ by
    obtain ⟨c₁, hc₁, hslope1⟩ := exists_hasDerivAt_eq_slope f (deriv f) hx.1
      hf.continuous.continuousOn fun t _ ↦ hf_diff.differentiableAt.hasDerivAt
    obtain ⟨c₂, hc₂, hslope2⟩ := exists_hasDerivAt_eq_slope (deriv f) (deriv (deriv f)) hc₁.1
      hf'_diff.continuous.continuousOn fun t _ ↦ hf'_diff.differentiableAt.hasDerivAt
    rw [hf0, sub_zero] at hslope1
    rw [hf'0, sub_zero] at hslope2
    have hM2 : |iteratedDeriv 2 f c₂| ≤ M := by
      simpa [Real.norm_eq_abs] using hM c₂ ⟨hc₂.1.le, hc₂.2.le.trans (hc₁.2.le.trans hx.2.le)⟩
    have h2 : deriv (deriv f) c₂ = iteratedDeriv 2 f c₂ := by
      rw [show (2 : ℕ) = 1 + 1 by decide, iteratedDeriv_succ, iteratedDeriv_one]
    have hc₁_le : c₁ / x ≤ 1 := (div_le_one hx.1).mpr hc₁.2.le
    have habs : |(1 - f x) / x ^ 2| ≤ M := by
      have heq : (1 - f x) / x ^ 2 = -(deriv (deriv f) c₂ * (c₁ / x)) := by
        have hxne : x ≠ 0 := hx.1.ne'
        have hcne : c₁ ≠ 0 := hc₁.1.ne'
        calc (1 - f x) / x ^ 2 = -((f x - 1) / x) / x := by ring
          _ = -(deriv f c₁) / x := by rw [hslope1]
          _ = -((deriv f c₁ / c₁) * c₁) / x := by rw [div_mul_cancel₀ _ hcne]
          _ = -(deriv (deriv f) c₂ * (c₁ / x)) := by rw [hslope2]; ring
      rw [heq, abs_neg, abs_mul, h2, abs_of_nonneg (div_nonneg hc₁.1.le hx.1.le)]
      exact (mul_le_of_le_one_right (abs_nonneg _) hc₁_le).trans hM2
    exact (le_abs_self _).trans habs
  have hgt : ∀ᶠ x in 𝓝[>] 0, M + 1 < (1 - lambdaIntegral 1 expInvCutoff x) / x ^ 2 :=
    tendsto_one_sub_lambdaIntegral_div_sq_expInvCutoff.eventually (eventually_gt_atTop (M + 1))
  rcases (hgt.and (Ioo_mem_nhdsGT zero_lt_one)).exists with ⟨x, hx_gt, hx_Ioo⟩
  have hle := hbd x hx_Ioo
  rw [hf_eq hx_Ioo.1] at hle
  linarith

/-- No extension of `lambdaIntegral 1 expInvCutoff` to `ℝ` belongs to `IsHalfLineSchwartz`
or `IsRegulator`. -/
theorem not_isHalfLineSchwartz_extension_lambdaIntegral_expInvCutoff {f : ℝ → ℝ}
    (hf_eq : Set.EqOn f (lambdaIntegral 1 expInvCutoff) (Ioi 0)) :
    ¬ IsHalfLineSchwartz f := fun h ↦
  not_contDiff_two_extension_lambdaIntegral_expInvCutoff hf_eq (h.contDiff 2)

/-- No extension of `lambdaIntegral 1 expInvCutoff` to `ℝ` satisfies `IsRegulator`. -/
theorem not_isRegulator_extension_lambdaIntegral_expInvCutoff {f : ℝ → ℝ}
    (hf_eq : Set.EqOn f (lambdaIntegral 1 expInvCutoff) (Ioi 0)) :
    ¬ IsRegulator f := fun h ↦
  not_isHalfLineSchwartz_extension_lambdaIntegral_expInvCutoff hf_eq h.isHalfLineSchwartz

end SchwingerCutoffErrata

/-! ### 4. Appendix A: `\eqref{VacpolILI}` vs `\eqref{VacpolILIreg}` and Prefactor -/

section AppendixAErrata

/-- Integrand of literal misprinted `\eqref{VacpolILI}` (`line 597`) with `scalarILI (-1)` ($I_2$)
instead of `scalarILI 0` ($I_0$) in the third term. -/
noncomputable def vacPolFermionErratumIntegrand (η₂ θ₂ η₀ : ℝ → ℝ) (Λ m : ℝ) (p : Fin 4 → ℝ)
    (μ ν : Fin 4) (x : ℝ) : ℂ :=
  Complex.I *
    (((2 * tensorILI2 (-1) θ₂ Λ (feynmanMassSq m p x) μ ν -
        minkowskiMetricInv μ ν * scalarILI (-1) η₂ Λ (feynmanMassSq m p x) +
        2 * x * (1 - x) *
          (PseudoEuclidean.minkowskiInner p p * minkowskiMetricInv μ ν -
            minkowskiLower p μ * minkowskiLower p ν) *
          scalarILI (-1) η₀ Λ (feynmanMassSq m p x) : ℝ) : ℂ))

theorem vacPolFermionErratumIntegrand_def :
    vacPolFermionErratumIntegrand =
      fun (η₂ θ₂ η₀ : ℝ → ℝ) (Λ m : ℝ) (p : Fin 4 → ℝ) (μ ν : Fin 4) (x : ℝ) ↦
        Complex.I *
          (((2 * tensorILI2 (-1) θ₂ Λ (feynmanMassSq m p x) μ ν -
              minkowskiMetricInv μ ν * scalarILI (-1) η₂ Λ (feynmanMassSq m p x) +
              2 * x * (1 - x) *
                (PseudoEuclidean.minkowskiInner p p * minkowskiMetricInv μ ν -
                  minkowskiLower p μ * minkowskiLower p ν) *
                scalarILI (-1) η₀ Λ (feynmanMassSq m p x) : ℝ) : ℂ)) := by rfl

@[simp] theorem vacPolFermionErratumIntegrand_apply (η₂ θ₂ η₀ : ℝ → ℝ) (Λ m : ℝ) (p : Fin 4 → ℝ)
    (μ ν : Fin 4) (x : ℝ) :
    vacPolFermionErratumIntegrand η₂ θ₂ η₀ Λ m p μ ν x =
      Complex.I *
        (((2 * tensorILI2 (-1) θ₂ Λ (feynmanMassSq m p x) μ ν -
            minkowskiMetricInv μ ν * scalarILI (-1) η₂ Λ (feynmanMassSq m p x) +
            2 * x * (1 - x) *
              (PseudoEuclidean.minkowskiInner p p * minkowskiMetricInv μ ν -
                minkowskiLower p μ * minkowskiLower p ν) *
              scalarILI (-1) η₀ Λ (feynmanMassSq m p x) : ℝ) : ℂ)) := by rfl

/-- Regularized literal `\eqref{VacpolILI}` using the misprinted `I_2` third term. -/
noncomputable def vacPolFermionErratum (η₂ θ₂ η₀ : ℝ → ℝ) (Λ m : ℝ) (p : Fin 4 → ℝ)
    (μ ν : Fin 4) : ℂ :=
  ∫ x in (0 : ℝ)..1, vacPolFermionErratumIntegrand η₂ θ₂ η₀ Λ m p μ ν x

theorem vacPolFermionErratum_def :
    vacPolFermionErratum = fun (η₂ θ₂ η₀ : ℝ → ℝ) (Λ m : ℝ) (p : Fin 4 → ℝ) (μ ν : Fin 4) ↦
      ∫ x in (0 : ℝ)..1, vacPolFermionErratumIntegrand η₂ θ₂ η₀ Λ m p μ ν x := by rfl

@[simp] theorem vacPolFermionErratum_apply (η₂ θ₂ η₀ : ℝ → ℝ) (Λ m : ℝ) (p : Fin 4 → ℝ)
    (μ ν : Fin 4) :
    vacPolFermionErratum η₂ θ₂ η₀ Λ m p μ ν =
      ∫ x in (0 : ℝ)..1, vacPolFermionErratumIntegrand η₂ θ₂ η₀ Λ m p μ ν x := by rfl

private lemma tendsto_scalarILI_exp_neg_sub_atTop {M₁ M₂ : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) :
    Tendsto (fun Λ : ℝ ↦
      scalarILI (-1) (fun x ↦ Real.exp (-x)) Λ M₁ -
        scalarILI 0 (fun x ↦ Real.exp (-x)) Λ M₂) atTop atTop := by
  let η : ℝ → ℝ := fun x ↦ Real.exp (-x)
  have hη : IsRegulator η := isRegulator_exp_neg
  have hm1 : mellinMoment 1 η = 1 := by
    rw [mellinMoment_def]
    simpa [η, pow_one, one_mul] using TauCeti.integral_pow_mul_exp_neg_mul_Ioi 1 one_pos
  let r₁ := √M₁
  let r₂ := √M₂
  have hr₁ : r₁ ≠ 0 := (Real.sqrt_pos.mpr hM₁).ne'
  have hr₂ : r₂ ≠ 0 := (Real.sqrt_pos.mpr hM₂).ne'
  have hr₁_sq : r₁ ^ 2 = M₁ := Real.sq_sqrt hM₁.le
  have hr₂_sq : r₂ ^ 2 = M₂ := Real.sq_sqrt hM₂.le
  have h1 := (Asymptotics.isLittleO_one_iff ℝ).mp (scalarILI_neg_one_isLittleO hη hr₁)
  have h0 := (Asymptotics.isLittleO_one_iff ℝ).mp (scalarILI_zero_isLittleO hη hr₂)
  rw [hr₁_sq, hm1] at h1
  simp_rw [mul_one] at h1
  rw [hr₂_sq] at h0
  let c : ℝ := 1 / (8 * π ^ 2)
  have hc : 0 < c := by positivity
  let K : ℝ := -(c * ((M₁ + 1) * gammaFinitePart η - 1 / 2)) - 2
  let C : ℝ := c * (M₁ / r₁ + 1 / r₂)
  have hquad : Tendsto (fun Λ : ℝ ↦ Λ * (c * Λ - C) + K) atTop atTop :=
    tendsto_atTop_add_const_right atTop K
      (tendsto_id.atTop_mul_atTop₀
        ((tendsto_atTop_add_const_right atTop (-C) (tendsto_id.const_mul_atTop hc)).congr
          fun Λ ↦ by simp only [id_eq]; ring))
  refine tendsto_atTop_mono' _ ?_ hquad
  filter_upwards [h1.eventually (Metric.ball_mem_nhds 0 one_pos),
    h0.eventually (Metric.ball_mem_nhds 0 one_pos),
    eventually_ge_atTop (max r₁ (max r₂ 1))] with Λ h1_bd h0_bd hΛ
  rw [dist_zero_right, Real.norm_eq_abs, abs_lt] at h1_bd h0_bd
  have hΛr₁ : r₁ ≤ Λ := (le_max_left _ _).trans hΛ
  have hΛr₂ : r₂ ≤ Λ := ((le_max_left _ _).trans (le_max_right _ _)).trans hΛ
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (Real.sqrt_pos.mpr hM₁) hΛr₁
  have hlog₁ : Real.log (Λ / |r₁|) ≤ Λ / r₁ := by
    rw [abs_of_pos (Real.sqrt_pos.mpr hM₁)]
    linarith [Real.log_le_sub_one_of_pos (div_pos hΛ_pos (Real.sqrt_pos.mpr hM₁))]
  have hlog₂ : Real.log (Λ / |r₂|) ≤ Λ / r₂ := by
    rw [abs_of_pos (Real.sqrt_pos.mpr hM₂)]
    linarith [Real.log_le_sub_one_of_pos (div_pos hΛ_pos (Real.sqrt_pos.mpr hM₂))]
  have hmain :
      c * (Λ ^ 2 - M₁ * (Real.log (Λ / |r₁|) + gammaFinitePart η)) -
        c * (Real.log (Λ / |r₂|) + gammaFinitePart η - 1 / 2) - 2 ≥
      Λ * (c * Λ - C) + K := by
    have hlog_bd : c * (M₁ * Real.log (Λ / |r₁|) + Real.log (Λ / |r₂|)) ≤ C * Λ := by
      dsimp only [C]
      have h1' : M₁ * Real.log (Λ / |r₁|) + Real.log (Λ / |r₂|) ≤ (M₁ / r₁ + 1 / r₂) * Λ :=
        calc M₁ * Real.log (Λ / |r₁|) + Real.log (Λ / |r₂|)
            ≤ M₁ * (Λ / r₁) + Λ / r₂ := add_le_add (mul_le_mul_of_nonneg_left hlog₁ hM₁.le) hlog₂
          _ = (M₁ / r₁ + 1 / r₂) * Λ := by ring
      linarith [mul_le_mul_of_nonneg_left h1' hc.le]
    dsimp only [K]
    linarith
  linarith [h1_bd.1, h0_bd.2]

/-- Difference between `scalarILI (-1)` ($I_2$) and `scalarILI 0` ($I_0$) with `η = exp(-x)`
diverges quadratically to `+∞` for every `Msq > 0`. -/
theorem tendsto_scalarILI_neg_one_sub_zero_atTop {Msq : ℝ} (hM : 0 < Msq) :
    Tendsto (fun Λ : ℝ ↦
      scalarILI (-1) (fun x ↦ Real.exp (-x)) Λ Msq -
        scalarILI 0 (fun x ↦ Real.exp (-x)) Λ Msq) atTop atTop :=
  tendsto_scalarILI_exp_neg_sub_atTop hM hM

private lemma scalarILI_antitone_exp_neg {α : ℤ} (hα : -2 ≤ α) {Λ M₁ M₂ : ℝ}
    (hΛ : 0 < Λ) (hM₁ : 0 < M₁) (hM₁₂ : M₁ ≤ M₂) :
    scalarILI α (fun x ↦ Real.exp (-x)) Λ M₂ ≤ scalarILI α (fun x ↦ Real.exp (-x)) Λ M₁ := by
  have hM₂ : 0 < M₂ := lt_of_lt_of_le hM₁ hM₁₂
  rw [scalarILI_apply, scalarILI_apply]
  refine mul_le_mul_of_nonneg_left
    (integral_mono (integrable_scalarILI_integrand isHalfLineSchwartz_exp_neg hΛ hM₂ α)
      (integrable_scalarILI_integrand isHalfLineSchwartz_exp_neg hΛ hM₁ α) fun k ↦ ?_)
    (by positivity)
  rcases Int.eq_ofNat_of_zero_le (by omega : 0 ≤ 2 + α) with ⟨m, hm⟩
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  rw [hm, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  exact inv_anti₀ (pow_pos (by positivity) m)
    (pow_le_pow_left₀ (by positivity) (by linarith [sq_nonneg ‖k‖]) m)

private lemma continuousOn_scalarILI_exp_neg {α : ℤ} (hα : -2 ≤ α) {Λ : ℝ} (hΛ : 0 < Λ) :
    ContinuousOn (fun Msq : ℝ ↦ scalarILI α (fun x ↦ Real.exp (-x)) Λ Msq) (Icc 1 (5 / 4)) := by
  let η : ℝ → ℝ := fun x ↦ Real.exp (-x)
  have hη : IsHalfLineSchwartz η := isHalfLineSchwartz_exp_neg
  refine ContinuousOn.congr (continuousOn_const.mul ?_) fun Msq hMsq ↦
    scalarILI_eq_radial α hη hΛ (lt_of_lt_of_le zero_lt_one hMsq.1)
  have hηs : IsHalfLineSchwartz (fun r ↦ η (r / Λ)) := by
    simpa [div_eq_inv_mul] using hη.scale (inv_pos.mpr hΛ)
  refine MeasureTheory.continuousOn_of_dominated (μ := volume.restrict (Ioi (0 : ℝ))) ?_ ?_
    ((hηs.integrableOn_pow_mul 3).norm.const_mul (1 ^ (-(2 + α)))) ?_
  · intro Msq hMsq
    have hM := lt_of_lt_of_le zero_lt_one hMsq.1
    exact (((continuous_pow 3).mul (((continuous_pow 2).add continuous_const).zpow₀ _
      fun r ↦ Or.inl (by positivity : r ^ 2 + Msq ≠ 0))).mul hηs.continuous).aestronglyMeasurable
  · intro Msq hMsq
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rcases Int.eq_ofNat_of_zero_le (by omega : 0 ≤ 2 + α) with ⟨k, hk⟩
    have hpow : (r ^ 2 + Msq) ^ (-(2 + α)) ≤ (1 : ℝ) ^ (-(2 + α)) := by
      rw [hk, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, one_pow, inv_one]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [sq_nonneg r, hMsq.1]))
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hr.le 3),
      abs_of_nonneg (zpow_nonneg (by linarith [hMsq.1, sq_nonneg r]) _)]
    calc r ^ 3 * (r ^ 2 + Msq) ^ (-(2 + α)) * |η (r / Λ)|
        = (r ^ 2 + Msq) ^ (-(2 + α)) * |r ^ 3 * η (r / Λ)| := by
          rw [abs_mul, abs_of_nonneg (pow_nonneg hr.le 3)]; ring
      _ ≤ (1 : ℝ) ^ (-(2 + α)) * |r ^ 3 * η (r / Λ)| :=
          mul_le_mul_of_nonneg_right hpow (abs_nonneg _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r _
    exact (continuousOn_const.mul (ContinuousOn.zpow₀ (continuousOn_const.add continuousOn_id) _
      fun Msq hMsq ↦ Or.inl (ne_of_gt (by dsimp; linarith [hMsq.1, sq_nonneg r])))).mul
        continuousOn_const

/-- Unphysical quadratic divergence of literal `\eqref{VacpolILI}` (`vacPolFermionErratum`) vs
`\eqref{VacpolILIreg}` (`vacPolFermionReg`) when $I_0$ is misprinted as $I_2$ at
`η = exp(-x)`, `m = 1`, `p = ![0, 0, 1, 0]`, `μ = 1`, `ν = 1`. -/
theorem not_tendsto_vacPolFermionErratum_atTop :
    Tendsto (fun Λ : ℝ ↦
      (vacPolFermionErratum (fun x ↦ Real.exp (-x)) (fun x ↦ Real.exp (-x))
          (fun x ↦ Real.exp (-x)) Λ 1 ![0, 0, 1, 0] 1 1 -
        vacPolFermionReg (fun x ↦ Real.exp (-x)) (fun x ↦ Real.exp (-x))
          (fun x ↦ Real.exp (-x)) Λ 1 ![0, 0, 1, 0] 1 1).im) atTop atTop := by
  let η : ℝ → ℝ := fun x ↦ Real.exp (-x)
  let p : Fin 4 → ℝ := ![0, 0, 1, 0]
  have hp_sq : PseudoEuclidean.minkowskiInner p p = 1 := by
    simp [PseudoEuclidean.minkowskiInner_apply, p]
  have hp1 : minkowskiLower p 1 = 0 := by
    simp [minkowskiLower_apply, minkowskiMetricInv_apply, PseudoEuclidean.minkowski13Sign_def, p]
  have hg11 : minkowskiMetricInv 1 1 = 1 := by
    simp [minkowskiMetricInv_apply, PseudoEuclidean.minkowski13Sign_def]
  have hM_maps : Set.MapsTo (feynmanMassSq 1 p) (Icc 0 1) (Icc 1 (5 / 4)) := fun x hx ↦ by
    have hx0 : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
    have hx4 : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
    rw [feynmanMassSq_apply, hp_sq]
    exact ⟨by linarith, by linarith⟩
  have hM_cont : Continuous (feynmanMassSq 1 p) := by
    simp only [feynmanMassSq_def]
    exact continuous_const.add
      ((continuous_id.mul (continuous_const.sub continuous_id)).mul continuous_const)
  have hlim : Tendsto (fun Λ : ℝ ↦ (1 / 3 : ℝ) *
      (scalarILI (-1) η Λ (5 / 4) - scalarILI 0 η Λ 1)) atTop atTop :=
    (tendsto_scalarILI_exp_neg_sub_atTop (by norm_num : (0 : ℝ) < 5 / 4) one_pos).const_mul_atTop
      (by norm_num : (0 : ℝ) < 1 / 3)
  refine tendsto_atTop_mono' _ ?_ hlim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Λ hΛ
  have hc_m1 : ContinuousOn (fun x ↦ scalarILI (-1) η Λ (feynmanMassSq 1 p x)) (Icc 0 1) :=
    (continuousOn_scalarILI_exp_neg (by decide) hΛ).comp hM_cont.continuousOn hM_maps
  have hc_0 : ContinuousOn (fun x ↦ scalarILI 0 η Λ (feynmanMassSq 1 p x)) (Icc 0 1) :=
    (continuousOn_scalarILI_exp_neg (by decide) hΛ).comp hM_cont.continuousOn hM_maps
  have hc_diff : ContinuousOn
      (fun x ↦ 2 * x * (1 - x) *
        (scalarILI (-1) η Λ (feynmanMassSq 1 p x) - scalarILI 0 η Λ (feynmanMassSq 1 p x)))
      (Icc 0 1) :=
    ((continuousOn_const.mul continuousOn_id).mul (continuousOn_const.sub continuousOn_id)).mul
      (hc_m1.sub hc_0)
  have hc_t2 :
      ContinuousOn (fun x ↦ tensorILI2 (-1) η Λ (feynmanMassSq 1 p x) 1 1) (Icc 0 1) :=
    ContinuousOn.congr ((continuousOn_const (c := (1 / 4 : ℝ) * minkowskiMetricInv 1 1)).mul
      (hc_m1.sub (hM_cont.continuousOn.mul hc_0))) fun x hx ↦
        tensorILI2_eq_scalarILI (-1) isHalfLineSchwartz_exp_neg hΛ
          (lt_of_lt_of_le zero_lt_one (hM_maps hx).1) 1 1
  have hint_err : IntervalIntegrable
      (vacPolFermionErratumIntegrand η η η Λ 1 p 1 1) volume 0 1 := by
    have hc : ContinuousOn (vacPolFermionErratumIntegrand η η η Λ 1 p 1 1) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      exact continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
        (((continuousOn_const.mul hc_t2).sub (continuousOn_const.mul hc_m1)).add
          ((((continuousOn_const.mul continuousOn_id).mul
            (continuousOn_const.sub continuousOn_id)).mul continuousOn_const).mul hc_m1)))
    exact hc.intervalIntegrable
  have hint_reg : IntervalIntegrable (vacPolFermionIntegrand η η η Λ 1 p 1 1) volume 0 1 := by
    have hc_fun : ContinuousOn (fun x : ℝ ↦ Complex.I *
        (((2 * tensorILI2 (-1) η Λ (feynmanMassSq 1 p x) 1 1 -
            minkowskiMetricInv 1 1 * scalarILI (-1) η Λ (feynmanMassSq 1 p x) +
            2 * x * (1 - x) *
              (PseudoEuclidean.minkowskiInner p p * minkowskiMetricInv 1 1 -
                minkowskiLower p 1 * minkowskiLower p 1) *
              scalarILI 0 η Λ (feynmanMassSq 1 p x) : ℝ) : ℂ))) (Icc 0 1) :=
      continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
        (((continuousOn_const.mul hc_t2).sub (continuousOn_const.mul hc_m1)).add
          ((((continuousOn_const.mul continuousOn_id).mul
            (continuousOn_const.sub continuousOn_id)).mul continuousOn_const).mul hc_0)))
    have hc : ContinuousOn (vacPolFermionIntegrand η η η Λ 1 p 1 1) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      exact hc_fun.congr fun x _ ↦ vacPolFermionIntegrand_apply η η η Λ 1 p 1 1 x
    exact hc.intervalIntegrable
  have hdiff_eq :
      vacPolFermionErratum η η η Λ 1 p 1 1 - vacPolFermionReg η η η Λ 1 p 1 1 =
        Complex.I * ((∫ x in (0 : ℝ)..1, 2 * x * (1 - x) *
          (scalarILI (-1) η Λ (feynmanMassSq 1 p x) - scalarILI 0 η Λ (feynmanMassSq 1 p x)) :
            ℝ) : ℂ) := by
    rw [vacPolFermionErratum_apply, vacPolFermionReg_apply,
      ← intervalIntegral.integral_sub hint_err hint_reg]
    have hpt : ∀ x : ℝ,
        vacPolFermionErratumIntegrand η η η Λ 1 p 1 1 x -
            vacPolFermionIntegrand η η η Λ 1 p 1 1 x =
          Complex.I * ((2 * x * (1 - x) *
            (scalarILI (-1) η Λ (feynmanMassSq 1 p x) -
              scalarILI 0 η Λ (feynmanMassSq 1 p x)) : ℝ) : ℂ) := fun x ↦ by
      simp only [vacPolFermionErratumIntegrand_apply, vacPolFermionIntegrand_apply,
        hp_sq, hg11, hp1]
      push_cast; ring
    simp_rw [hpt, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  have him :
      (vacPolFermionErratum η η η Λ 1 p 1 1 - vacPolFermionReg η η η Λ 1 p 1 1).im =
        ∫ x in (0 : ℝ)..1, 2 * x * (1 - x) *
          (scalarILI (-1) η Λ (feynmanMassSq 1 p x) - scalarILI 0 η Λ (feynmanMassSq 1 p x)) := by
    rw [hdiff_eq]; simp
  rw [him]
  have hlhs_int : IntervalIntegrable
      (fun x : ℝ ↦ 2 * x * (1 - x) * (scalarILI (-1) η Λ (5 / 4) - scalarILI 0 η Λ 1))
      volume 0 1 :=
    ((continuous_const.mul continuous_id).mul (continuous_const.sub continuous_id)).mul
      continuous_const |>.intervalIntegrable 0 1
  have hrhs_int : IntervalIntegrable
      (fun x : ℝ ↦ 2 * x * (1 - x) *
        (scalarILI (-1) η Λ (feynmanMassSq 1 p x) - scalarILI 0 η Λ (feynmanMassSq 1 p x)))
      volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
    exact hc_diff.integrableOn_Icc
  have hmono := intervalIntegral.integral_mono_on zero_le_one hlhs_int hrhs_int fun x hx ↦ by
    have hm_bounds := hM_maps hx
    have h1 := scalarILI_antitone_exp_neg (α := -1) (by decide) hΛ
      (lt_of_lt_of_le zero_lt_one hm_bounds.1) hm_bounds.2
    have h2 := scalarILI_antitone_exp_neg (α := 0) (by decide) hΛ zero_lt_one hm_bounds.1
    exact mul_le_mul_of_nonneg_left (sub_le_sub h1 h2)
      (mul_nonneg (mul_nonneg (by norm_num) hx.1) (sub_nonneg.mpr hx.2))
  have hint_poly : ∫ x in (0 : ℝ)..1, 2 * x * (1 - x) = 1 / 3 := by
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ t ^ 2 - 2 / 3 * t ^ 3) (2 * x * (1 - x)) x := fun x _ ↦ by
      convert ((hasDerivAt_pow 2 x).sub ((hasDerivAt_pow 3 x).const_mul (2 / 3 : ℝ))) using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (((continuous_const.mul continuous_id).mul
        (continuous_const.sub continuous_id)).intervalIntegrable 0 1)]
    norm_num
  have hlhs_val :
      (∫ x in (0 : ℝ)..1, 2 * x * (1 - x) * (scalarILI (-1) η Λ (5 / 4) - scalarILI 0 η Λ 1)) =
        (1 / 3 : ℝ) * (scalarILI (-1) η Λ (5 / 4) - scalarILI 0 η Λ 1) := by
    rw [intervalIntegral.integral_mul_const, hint_poly]
  linarith

/-- Exact prefactor identity for `\eqref{Vacpolarisationfunct}` (`line 593`): the color-charge and
coupling prefactor times the Dirac trace equals `-16 * N_f * C_2 * g^2` times the normalized
tensor polynomial. -/
theorem vacPol_prefactor_eq_neg_sixteen {γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    (hγ : IsDiracGamma γ) (N_f C_2 g m : ℝ) (k p : Fin 4 → ℝ) (μ ν : Fin 4) :
    4 * (N_f : ℂ) * (C_2 : ℂ) * (Complex.I * (g : ℂ)) ^ 2 *
        Matrix.trace (γ μ * (diracSlash γ k + (m : ℂ) • 1) * γ ν *
          (diracSlash γ (k + p) + (m : ℂ) • 1)) =
      -16 * (N_f : ℂ) * (C_2 : ℂ) * (g : ℂ) ^ 2 *
        (((2 * minkowskiLower k μ * minkowskiLower k ν +
            minkowskiLower k μ * minkowskiLower p ν +
            minkowskiLower p μ * minkowskiLower k ν -
            minkowskiMetricInv μ ν *
              (PseudoEuclidean.minkowskiInner k k +
                PseudoEuclidean.minkowskiInner k p + m ^ 2) : ℝ) : ℂ)) := by
  rw [trace_diracVacuumNumerator hγ m k p μ ν, mul_pow, Complex.I_sq]
  ring

/-- Counterexample showing the literal prefactor `-4 * N_f * C_2 * g^2` printed in
`\eqref{VacpolILI}` differs from `\eqref{Vacpolarisationfunct}` at `N_f = C_2 = g = m = 1`,
`k = p = 0`, `μ = ν = 0`. -/
theorem not_eq_neg_four_vacPol_prefactor :
    ∃ γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ, IsDiracGamma γ ∧
      4 * (1 : ℂ) * 1 * (Complex.I * 1) ^ 2 *
          Matrix.trace (γ 0 * (diracSlash γ 0 + (1 : ℂ) • 1) * γ 0 *
            (diracSlash γ (0 + 0) + (1 : ℂ) • 1)) ≠
        -4 * (1 : ℂ) * 1 * (1 : ℂ) ^ 2 *
          (((2 * minkowskiLower 0 0 * minkowskiLower 0 0 +
              minkowskiLower 0 0 * minkowskiLower 0 0 +
              minkowskiLower 0 0 * minkowskiLower 0 0 -
              minkowskiMetricInv 0 0 *
                (PseudoEuclidean.minkowskiInner 0 0 +
                  PseudoEuclidean.minkowskiInner 0 0 + (1 : ℝ) ^ 2) : ℝ) : ℂ)) := by
  obtain ⟨γ, hγ⟩ := exists_isDiracGamma
  refine ⟨γ, hγ, ?_⟩
  have h16 := vacPol_prefactor_eq_neg_sixteen hγ 1 1 1 1 0 0 0 0
  simp only [Complex.ofReal_one, one_pow] at h16
  rw [h16]
  simp only [minkowskiLower_apply, PseudoEuclidean.minkowskiInner_apply, Pi.zero_apply,
    mul_zero, add_zero, zero_add, neg_zero, minkowskiMetricInv_zero_zero]
  norm_num

/-- Counterexample showing the literal minus sign `m^2 - x(1-x)p^2` printed at line 598 of
`QFT1PRDv1revised.tex` violates Feynman denominator square completion in mostly-positive signature
(witnessed at non-degenerate `m = 1`, `x = 1/2`, `q = 0`, `p = ![0, 0, 1, 0]`). -/
theorem not_feynman_denom_shift_minus :
    let m : ℝ := 1
    let x : ℝ := 1 / 2
    let q : Fin 4 → ℝ := 0
    let p : Fin 4 → ℝ := ![0, 0, 1, 0]
    m ≠ 0 ∧ p ≠ 0 ∧ x ∈ Ioo (0 : ℝ) 1 ∧
      (1 - x) * (PseudoEuclidean.minkowskiInner (q - x • p) (q - x • p) + m ^ 2) +
        x * (PseudoEuclidean.minkowskiInner (q - x • p + p) (q - x • p + p) + m ^ 2) ≠
        PseudoEuclidean.minkowskiInner q q +
          (m ^ 2 - x * (1 - x) * PseudoEuclidean.minkowskiInner p p) := by
  intro m x q p
  refine ⟨one_ne_zero, fun h ↦ by simpa [p] using congrFun h 2,
    ⟨by norm_num, by norm_num⟩, ?_⟩
  rw [feynman_denom_shift m x q p, feynmanMassSq_apply]
  have hp : PseudoEuclidean.minkowskiInner p p = 1 := by
    simp [PseudoEuclidean.minkowskiInner_apply, p]
  rw [hp]
  norm_num [m, x]

/-- At spacelike momentum `p = ![0, 0, 3, 0]`, `m = 1`, `x = 1/2`, the literal minus formula
`m^2 - x(1-x)p^2` printed at line 598 is negative (`-5/4 < 0`) whereas `feynmanMassSq m p x`
is strictly positive (`13/4 > 0`). -/
theorem exists_feynmanMassSq_minus_neg :
    let m : ℝ := 1
    let x : ℝ := 1 / 2
    let p : Fin 4 → ℝ := ![0, 0, 3, 0]
    m ≠ 0 ∧ p ≠ 0 ∧ x ∈ Ioo (0 : ℝ) 1 ∧
      m ^ 2 - x * (1 - x) * PseudoEuclidean.minkowskiInner p p < 0 ∧
      0 < feynmanMassSq m p x := by
  intro m x p
  have hp : PseudoEuclidean.minkowskiInner p p = 9 := by
    simp [PseudoEuclidean.minkowskiInner_apply, p]; norm_num
  refine ⟨one_ne_zero, fun h ↦ by simpa [p] using congrFun h 2,
    ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · rw [hp]; norm_num [m, x]
  · rw [feynmanMassSq_apply, hp]; norm_num [m, x]

end AppendixAErrata

/-! ### 5. Unified Pipeline Joint Non-Vacuity Witness -/

section JointWitness

/-- Joint non-vacuity witness simultaneously inhabiting all main constructions of the paper:
a smooth Schwinger cutoff `ρ`, proper-time regulators `lambdaRegulator n ρ` (`n ≥ 1`), order-1
enhancement of `tildeTheta (-1)` and `tildeKappa (-1)`, `WuCond1 0` / `WuCond2 0`, an enhanced
Schwinger linear combination `η₁`, rescaled solutions to `WuCond1 α` / `WuCond2 α` for all
`α ≥ -1`, a 4D Dirac Clifford representation `γ`, and the asymptotic Ward identities for
`vacPolFermionReg`. -/
theorem exists_joint_paper_pipeline_witness :
    ∃ (ρ η₁ : ℝ → ℝ) (γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (m : ℝ) (p : Fin 4 → ℝ),
      HasSchwingerDeriv ρ ∧
        (∀ n : ℕ, 1 ≤ n → IsRegulator (lambdaRegulator n ρ)) ∧
        IsEnhancedOrder 1 (tildeTheta (-1) (lambdaRegulator 1 ρ) (lambdaRegulator 2 ρ)) ∧
        IsEnhancedOrder 1 (tildeKappa (-1) (lambdaRegulator 1 ρ) (lambdaRegulator 3 ρ)) ∧
        WuCond1 0 (lambdaRegulator 2 ρ) (lambdaRegulator 3 ρ) ∧
        WuCond2 0 (lambdaRegulator 2 ρ) (lambdaRegulator 4 ρ) ∧
        IsEnhancedOrder 1 η₁ ∧
        (∀ α : ℤ, -1 ≤ α →
          WuCond1 α η₁ (rescaledRegulator η₁ (Real.exp (-1 / 4))) ∧
          WuCond2 α η₁ (rescaledRegulator η₁ (Real.exp (-5 / 12)))) ∧
        IsDiracGamma γ ∧ m ≠ 0 ∧ p ≠ 0 ∧ 0 ≤ PseudoEuclidean.minkowskiInner p p ∧
        (∀ ν : Fin 4, Tendsto (fun Λ : ℝ ↦ ∑ μ : Fin 4,
          (p μ : ℂ) * vacPolFermionReg η₁ (rescaledRegulator η₁ (Real.exp (-1 / 4)))
            (lambdaRegulator 2 ρ) Λ m p μ ν) atTop (𝓝 0)) ∧
        (∀ μ : Fin 4, Tendsto (fun Λ : ℝ ↦ ∑ ν : Fin 4,
          vacPolFermionReg η₁ (rescaledRegulator η₁ (Real.exp (-1 / 4)))
            (lambdaRegulator 2 ρ) Λ m p μ ν * (p ν : ℂ)) atTop (𝓝 0)) := by
  let ρ : ℝ → ℝ := fun u ↦ Real.smoothTransition (u - 1)
  have hρ : HasSchwingerDeriv ρ := hasSchwingerDeriv_smoothTransition
  let η₁ : ℝ → ℝ := enhLambdaRegulator 1 2 1 ρ
  have hη₁ : IsEnhancedOrder 1 η₁ :=
    enhLambdaRegulator_isEnhancedOrder (by decide) (by decide) (by decide) 1 hρ.cutoff
  obtain ⟨hreg_η₁, _⟩ := (isEnhancedOrder_iff 1 η₁).mp hη₁
  let θ₂ : ℝ → ℝ := rescaledRegulator η₁ (Real.exp (-1 / 4))
  have hθ₂ : IsRegulator θ₂ := isRegulator_rescaledRegulator hreg_η₁ (Real.exp_pos _)
  have hwu : WuCond1 (-1) η₁ θ₂ := wuCond1_rescaledSolution hη₁ (-1) le_rfl
  let η₀ : ℝ → ℝ := lambdaRegulator 2 ρ
  have hη₀ : IsRegulator η₀ := isRegulator_lambdaRegulator (by decide : 1 ≤ 2) hρ.cutoff
  obtain ⟨γ, hγ⟩ := exists_isDiracGamma
  let p : Fin 4 → ℝ := ![0, 1, 0, 0]
  have hp_ne : p ≠ 0 := fun h ↦ by simpa [p] using congrFun h 1
  have hp_nonneg : 0 ≤ PseudoEuclidean.minkowskiInner p p := by
    simp [PseudoEuclidean.minkowskiInner_apply, p]
  have hp_sub : 0 < (1 : ℝ) ^ 2 + (1 / 4 : ℝ) * PseudoEuclidean.minkowskiInner p p := by linarith
  exact ⟨ρ, η₁, γ, 1, p, hρ,
    fun n hn ↦ isRegulator_lambdaRegulator hn hρ.cutoff,
    (spt_alpha_neg_one_enhanced_order_one hρ.cutoff).1,
    (spt_alpha_neg_one_enhanced_order_one hρ.cutoff).2,
    (spt_wuCond_zero_holds hρ).1,
    (spt_wuCond_zero_holds hρ).2,
    hη₁,
    fun α hα ↦ ⟨wuCond1_rescaledSolution hη₁ α hα, wuCond2_rescaledSolution hη₁ α hα⟩,
    hγ, one_ne_zero, hp_ne, hp_nonneg,
    fun ν ↦ vacPolFermionReg_ward_left hreg_η₁ hθ₂ hη₀.isHalfLineSchwartz hwu one_ne_zero
      hp_sub ν,
    fun μ ↦ vacPolFermionReg_ward_right hreg_η₁ hθ₂ hη₀.isHalfLineSchwartz hwu one_ne_zero
      hp_sub μ⟩

end JointWitness

end Papers.arxiv_2401_10981
