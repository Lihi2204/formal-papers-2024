module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Sowa, J. Fransson, "Nonlocal coherent
   states in an infinite array of boson sites", arXiv:2412.05991 (v1),
   https://arxiv.org/abs/2412.05991. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2412_05991.GeneralizedNcsSpectrum

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Rayleigh Product Measure, Resolution of Identity, and Overcompleteness

Formalizes the Rayleigh measures, resolution of the identity, overcompleteness, and Remarks 1–2
from Section 6 and Subsection 6.1 of `arXiv:2412.05991v1` (lines 883–972) under standard Lean
axioms:

* Site Rayleigh measure `chiSiteMeasure`, product probability measure
  `chiMeasure` on $\mathbb{R}^\omega$, cylinder values, and factorial moment identities.
* Measure-zero discrepancy `chiMeasure_summable_eq_zero` for `\label{y_ps}` and literal
  null-integration counterexample `resolution_of_identity_literal_null_counterexample`.
* Rigorous finite-prime cutoff resolution of the identity (`resolution_of_identity_finset`,
  `resolution_of_identity`, `resolution_of_identity_z` for `\label{res_identity}` and
  `\label{res_identity_z}`), diagonal Parseval limit `tendsto_lintegral_cutoffPolarNcs_norm_sq`,
  and overcompleteness (`dense_span_polarNcs_pos`, `dense_span_genNcs`).
* Remark 2 impossibility (`remark2_no_halfplane_measure_ncs`,
  `remark2_no_halfplane_measure_ncsUnnorm`) of a half-plane resolution measure for $|s\rangle$.

## Formalization Notes

- The domain constraint `\label{y_ps}` ($\sum_p p^{-2\sigma} r_p^2 < \infty$) has
  `chiMeasure σ`-measure $0$ (`chiMeasure_summable_eq_zero`), so literal integration of the
  zero-totalized states `polarNcs` over $\mathbb{R}^\omega$ yields $0 \ne \langle 1 | 1 \rangle$
  (`resolution_of_identity_literal_null_counterexample`); the rigorous resolution holds via
  finite-prime cutoffs (`resolution_of_identity`) and diagonal Parseval convergence.
-/

public section
noncomputable section

open Complex Filter Finset MeasureTheory
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal Topology

namespace Papers.arxiv_2412_05991

/-! ### Rayleigh site measures and infinite-product measure $d\vec{\chi}$ -/

/-- Open positive half-line $\mathbb{R}_+ = (0, \infty)$. -/
def PosReal : Set ℝ := Set.Ioi (0 : ℝ)

/-- Positive prime-indexed orthant $\mathbb{R}_+^\omega = \prod_p (0, \infty)$. -/
abbrev PrimePosOrthant : Type := Nat.Primes → Set.Ioi (0 : ℝ)

/-- Rayleigh density $2 p^{-2\sigma} r \exp(-p^{-2\sigma} r^2) \mathbf{1}_{r > 0}$. -/
def chiSiteDensity (σ : ℝ) (p : Nat.Primes) (r : ℝ) : ℝ :=
  if 0 < r then 2 * (p : ℝ) ^ (-2 * σ) * r * Real.exp (-(p : ℝ) ^ (-2 * σ) * r ^ 2) else 0

theorem chiSiteDensity_def (σ : ℝ) (p : Nat.Primes) (r : ℝ) :
    chiSiteDensity σ p r = if 0 < r then
      2 * (p : ℝ) ^ (-2 * σ) * r * Real.exp (-(p : ℝ) ^ (-2 * σ) * r ^ 2) else 0 := by rfl

theorem chiSiteDensity_nonneg (σ : ℝ) (p : Nat.Primes) (r : ℝ) :
    0 ≤ chiSiteDensity σ p r := by
  rw [chiSiteDensity_def]; split_ifs with hr <;> positivity

theorem measurable_chiSiteDensity (σ : ℝ) (p : Nat.Primes) :
    Measurable (chiSiteDensity σ p) :=
  Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

/-- Site Rayleigh Borel measure $d\chi_p$ on $\mathbb{R}$ supported on $(0, \infty)$. -/
def chiSiteMeasure (σ : ℝ) (p : Nat.Primes) : Measure ℝ :=
  volume.withDensity (fun r ↦ ENNReal.ofReal (chiSiteDensity σ p r))

theorem chiSiteMeasure_def (σ : ℝ) (p : Nat.Primes) :
    chiSiteMeasure σ p = volume.withDensity (fun r ↦ ENNReal.ofReal (chiSiteDensity σ p r)) := by
  rfl

private lemma hasDerivAt_neg_exp_neg_mul_sq (c x : ℝ) :
    HasDerivAt (fun r : ℝ ↦ -Real.exp (-c * r ^ 2)) (2 * c * x * Real.exp (-c * x ^ 2)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -c * t ^ 2) (-2 * c * x) x :=
    ((hasDerivAt_pow 2 x).const_mul (-c)).congr_deriv (by ring)
  exact h1.exp.neg.congr_deriv (by ring)

private lemma rayleigh_base_integral {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun r : ℝ ↦ 2 * a * r * Real.exp (-a * r ^ 2)) (Set.Ioi 0) ∧
      ∫ r in Set.Ioi (0 : ℝ), 2 * a * r * Real.exp (-a * r ^ 2) = 1 := by
  let g : ℝ → ℝ := fun r ↦ -Real.exp (-a * r ^ 2)
  have hcont : ContinuousWithinAt g (Set.Ici 0) 0 := by fun_prop
  have hderiv : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt g (2 * a * r * Real.exp (-a * r ^ 2)) r :=
    fun r _ ↦ hasDerivAt_neg_exp_neg_mul_sq a r
  have hpos : ∀ r ∈ Set.Ioi (0 : ℝ), 0 ≤ 2 * a * r * Real.exp (-a * r ^ 2) :=
    fun r (hr : 0 < r) ↦ by positivity
  have hlim : Tendsto g atTop (𝓝 0) := by
    have hexp : Tendsto (fun r : ℝ ↦ Real.exp (-a * r ^ 2)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_pow_atTop two_ne_zero).const_mul_atTop ha)
    simpa [g] using hexp.neg
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hcont hderiv hpos hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hpos hlim]; simp [g]

/-- Normalization $\int_0^\infty d\chi_p = 1$. -/
theorem integral_chiSiteDensity_Ioi (σ : ℝ) (p : Nat.Primes) :
    ∫ r in Set.Ioi (0 : ℝ), 2 * (p : ℝ) ^ (-2 * σ) * r *
        Real.exp (-(p : ℝ) ^ (-2 * σ) * r ^ 2) = 1 :=
  (rayleigh_base_integral (Real.rpow_pos_of_pos (Nat.cast_pos.mpr p.prop.pos) _)).2

instance instIsProbabilityMeasureChiSiteMeasure (σ : ℝ) (p : Nat.Primes) :
    IsProbabilityMeasure (chiSiteMeasure σ p) := by
  constructor
  rw [chiSiteMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hsplit := lintegral_add_compl (μ := volume) (fun r ↦ ENNReal.ofReal (chiSiteDensity σ p r))
    (measurableSet_Ioi (a := (0 : ℝ)))
  have hzero : ∫⁻ r in (Set.Ioi (0 : ℝ))ᶜ, ENNReal.ofReal (chiSiteDensity σ p r) = 0 := by
    rw [setLIntegral_congr_fun (g := fun _ ↦ 0) measurableSet_Ioi.compl fun r hr ↦ by
      simp only [Set.mem_compl_iff, Set.mem_Ioi, not_lt] at hr
      rw [chiSiteDensity_def, ite_eq_right (not_lt.mpr hr), ENNReal.ofReal_zero], lintegral_zero]
  have ha : 0 < (p : ℝ) ^ (-2 * σ) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr p.prop.pos) _
  have hint := rayleigh_base_integral ha
  rw [← hsplit, hzero, add_zero, setLIntegral_congr_fun measurableSet_Ioi
      fun r (hr : 0 < r) ↦ by rw [chiSiteDensity_def, ite_eq_left hr],
    ← ofReal_integral_eq_lintegral_ofReal hint.1
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r (hr : 0 < r) ↦ by positivity),
    hint.2, ENNReal.ofReal_one]

theorem chiSiteMeasure_Iic_zero (σ : ℝ) (p : Nat.Primes) :
    chiSiteMeasure σ p (Set.Iic 0) = 0 := by
  rw [chiSiteMeasure_def, withDensity_apply _ measurableSet_Iic,
    setLIntegral_congr_fun (g := fun _ ↦ 0) measurableSet_Iic fun r (hr : r ≤ 0) ↦ by
      rw [chiSiteDensity_def, ite_eq_right (not_lt.mpr hr), ENNReal.ofReal_zero], lintegral_zero]

theorem chiSiteMeasure_Ioc (σ : ℝ) (p : Nat.Primes) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    chiSiteMeasure σ p (Set.Ioc a b) = ENNReal.ofReal
      (Real.exp (-(p : ℝ) ^ (-2 * σ) * a ^ 2) - Real.exp (-(p : ℝ) ^ (-2 * σ) * b ^ 2)) := by
  rw [chiSiteMeasure_def, withDensity_apply _ measurableSet_Ioc]
  set c : ℝ := (p : ℝ) ^ (-2 * σ)
  let f : ℝ → ℝ := fun r ↦ 2 * c * r * Real.exp (-c * r ^ 2)
  have hf_cont : Continuous f := by fun_prop
  have heq : Set.EqOn (chiSiteDensity σ p) f (Set.Ioc a b) := fun r hr ↦ by
    simp [chiSiteDensity_def, lt_of_le_of_lt ha hr.1, f, c]
  have hint : IntegrableOn (chiSiteDensity σ p) (Set.Ioc a b) :=
    (hf_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).congr_fun
      heq.symm measurableSet_Ioc
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall (chiSiteDensity_nonneg σ p)),
    setIntegral_congr_fun measurableSet_Ioc heq, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hasDerivAt_neg_exp_neg_mul_sq c x)
      (hf_cont.intervalIntegrable a b)]
  congr 1; ring

/-- Infinite-product Rayleigh probability measure $d\vec{\chi} = \bigotimes_p d\chi_p$ on
$\mathbb{R}^\omega$. -/
def chiMeasure (σ : ℝ) : Measure (Nat.Primes → ℝ) := Measure.infinitePi (chiSiteMeasure σ)

theorem chiMeasure_def (σ : ℝ) : chiMeasure σ = Measure.infinitePi (chiSiteMeasure σ) := by rfl

instance instIsProbabilityMeasureChiMeasure (σ : ℝ) : IsProbabilityMeasure (chiMeasure σ) := by
  rw [chiMeasure_def]; infer_instance

theorem chiMeasure_pi (σ : ℝ) {F : Finset Nat.Primes} {t : Nat.Primes → Set ℝ}
    (ht : ∀ p ∈ F, MeasurableSet (t p)) :
    chiMeasure σ (Set.pi F t) = ∏ p ∈ F, chiSiteMeasure σ p (t p) := by
  rw [chiMeasure_def]; exact Measure.infinitePi_pi (chiSiteMeasure σ) ht

theorem chiMeasure_cylinder_Ioc (σ : ℝ) (F : Finset Nat.Primes) (a b : Nat.Primes → ℝ)
    (ha : ∀ p ∈ F, 0 ≤ a p) (hab : ∀ p ∈ F, a p ≤ b p) :
    chiMeasure σ (Set.pi F fun p ↦ Set.Ioc (a p) (b p)) =
      ∏ p ∈ F, ENNReal.ofReal (Real.exp (-(p : ℝ) ^ (-2 * σ) * a p ^ 2) -
        Real.exp (-(p : ℝ) ^ (-2 * σ) * b p ^ 2)) := by
  rw [chiMeasure_pi σ (fun _ _ ↦ measurableSet_Ioc)]
  exact Finset.prod_congr rfl fun p hp ↦ chiSiteMeasure_Ioc σ p (ha p hp) (hab p hp)

theorem chiMeasure_ae_pos (σ : ℝ) :
    ∀ᵐ r ∂(chiMeasure σ), ∀ p : Nat.Primes, 0 < r p := by
  rw [ae_iff, show {r : Nat.Primes → ℝ | ¬ ∀ p : Nat.Primes, 0 < r p} =
      ⋃ p : Nat.Primes, Function.eval p ⁻¹' Set.Iic (0 : ℝ) by
    ext r; simp [not_lt]]
  refine measure_iUnion_null fun p ↦ ?_
  have hmp : MeasurePreserving (Function.eval p) (chiMeasure σ) (chiSiteMeasure σ p) := by
    rw [chiMeasure_def]; exact measurePreserving_eval_infinitePi (chiSiteMeasure σ) p
  rw [hmp.measure_preimage measurableSet_Iic.nullMeasurableSet]
  exact chiSiteMeasure_Iic_zero σ p

private lemma rayleigh_moment_integrable {a : ℝ} (ha : 0 < a) (m : ℕ) :
    IntegrableOn (fun r : ℝ ↦
      ((a * r ^ 2) ^ m / (m.factorial : ℝ)) * (2 * a * r * Real.exp (-a * r ^ 2)))
      (Set.Ioi 0) := by
  refine ((rayleigh_base_integral (half_pos ha)).1.const_mul ((2 : ℝ) ^ (m + 1))).mono'
    (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_)
  have hbound : (a * r ^ 2 / 2) ^ m / (m.factorial : ℝ) ≤ Real.exp (a * r ^ 2 / 2) :=
    (Finset.single_le_sum (fun _ _ ↦ by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_self m))).trans
      (Real.sum_le_exp_of_nonneg (by positivity) (m + 1))
  have hbound2 : (a * r ^ 2) ^ m / (m.factorial : ℝ) ≤
      (2 : ℝ) ^ m * Real.exp (a * r ^ 2 / 2) := by
    rw [div_pow, div_div, mul_comm ((2 : ℝ) ^ m), ← div_div] at hbound
    exact (div_le_iff₀' (by positivity)).mp hbound
  rw [Real.norm_of_nonneg (by positivity)]
  calc ((a * r ^ 2) ^ m / (m.factorial : ℝ)) * (2 * a * r * Real.exp (-a * r ^ 2))
      ≤ ((2 : ℝ) ^ m * Real.exp (a * r ^ 2 / 2)) * (2 * a * r * Real.exp (-a * r ^ 2)) :=
          mul_le_mul_of_nonneg_right hbound2 (by positivity)
    _ = (2 : ℝ) ^ (m + 1) *
          (2 * (a / 2) * r * (Real.exp (a * r ^ 2 / 2) * Real.exp (-a * r ^ 2))) := by
          rw [pow_succ]; ring
    _ = (2 : ℝ) ^ (m + 1) * (2 * (a / 2) * r * Real.exp (-(a / 2) * r ^ 2)) := by
          rw [← Real.exp_add, show a * r ^ 2 / 2 + -a * r ^ 2 = -(a / 2) * r ^ 2 by ring]

private lemma rayleigh_moment_integral {a : ℝ} (ha : 0 < a) (m : ℕ) :
    ∫ r in Set.Ioi (0 : ℝ),
      ((a * r ^ 2) ^ m / (m.factorial : ℝ)) * (2 * a * r * Real.exp (-a * r ^ 2)) = 1 := by
  induction m with
  | zero => simpa using (rayleigh_base_integral ha).2
  | succ m ih =>
      let F : ℝ → ℝ := fun r ↦ -((a * r ^ 2) ^ (m + 1) / ((m + 1).factorial : ℝ)) *
        Real.exp (-a * r ^ 2)
      let f' : ℝ → ℝ := fun r ↦
        ((a * r ^ 2) ^ (m + 1) / ((m + 1).factorial : ℝ)) * (2 * a * r * Real.exp (-a * r ^ 2)) -
          ((a * r ^ 2) ^ m / (m.factorial : ℝ)) * (2 * a * r * Real.exp (-a * r ^ 2))
      have hderiv : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt F (f' r) r := fun r _ ↦ by
        have hsq : HasDerivAt (fun x : ℝ ↦ a * x ^ 2) (2 * a * r) r :=
          ((hasDerivAt_pow 2 r).const_mul a).congr_deriv (by ring)
        have h1 : HasDerivAt (fun x : ℝ ↦ -((a * x ^ 2) ^ (m + 1) / ((m + 1).factorial : ℝ)))
            (-((a * r ^ 2) ^ m / (m.factorial : ℝ)) * (2 * a * r)) r := by
          refine ((hsq.pow (m + 1)).div_const ((m + 1).factorial : ℝ)).neg.congr_deriv ?_
          rw [Nat.factorial_succ]; push_cast
          field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]
        have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-a * x ^ 2))
            (Real.exp (-a * r ^ 2) * (-2 * a * r)) r :=
          (((hasDerivAt_pow 2 r).const_mul (-a)).congr_deriv (by ring)).exp
        exact (h1.mul h2).congr_deriv (by dsimp [f']; ring)
      have hlim : Tendsto F atTop (𝓝 0) := by
        have hpow := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (m + 1)).comp
          ((tendsto_pow_atTop two_ne_zero).const_mul_atTop ha)
        rw [show F = fun r ↦ -((1 / ((m + 1).factorial : ℝ)) *
          ((a * r ^ 2) ^ (m + 1) * Real.exp (-(a * r ^ 2)))) from by ext r; simp [F]; ring]
        simpa using (hpow.const_mul (1 / ((m + 1).factorial : ℝ))).neg
      have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto (by fun_prop) hderiv
        ((rayleigh_moment_integrable ha (m + 1)).sub (rayleigh_moment_integrable ha m)) hlim
      rw [show F 0 = 0 by simp [F], sub_zero,
        integral_sub (rayleigh_moment_integrable ha (m + 1)) (rayleigh_moment_integrable ha m),
        ih] at hFTC
      linarith

private lemma chiSite_moment_congr (σ : ℝ) (p : Nat.Primes) (m : ℕ) (r : ℝ) :
    (((p : ℝ) ^ (-σ) * max r 0) ^ (2 * m) / (m.factorial : ℝ)) *
      (ENNReal.ofReal (chiSiteDensity σ p r)).toReal =
    Set.indicator (Set.Ioi 0) (fun x : ℝ ↦
      (((p : ℝ) ^ (-2 * σ) * x ^ 2) ^ m / (m.factorial : ℝ)) *
        (2 * (p : ℝ) ^ (-2 * σ) * x * Real.exp (-(p : ℝ) ^ (-2 * σ) * x ^ 2))) r := by
  by_cases hr : 0 < r
  · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hr),
      ENNReal.toReal_ofReal (chiSiteDensity_nonneg σ p r), chiSiteDensity_def, ite_eq_left hr,
      max_eq_left hr.le, pow_mul, mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ (-σ)) 2,
      ← Real.rpow_mul (Nat.cast_nonneg _), show (-σ * ((2 : ℕ) : ℝ)) = -2 * σ by push_cast; ring]
  · rw [Set.indicator_of_notMem (Set.mem_Ioi.not.mpr hr), chiSiteDensity_def, ite_eq_right hr,
      ENNReal.ofReal_zero, ENNReal.toReal_zero, mul_zero]

private lemma chiSite_moment_integrable (σ : ℝ) (p : Nat.Primes) (m : ℕ) :
    Integrable (fun r : ℝ ↦ ((p : ℝ) ^ (-σ) * max r 0) ^ (2 * m) / (m.factorial : ℝ))
      (chiSiteMeasure σ p) := by
  have ha : 0 < (p : ℝ) ^ (-2 * σ) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr p.prop.pos) _
  rw [chiSiteMeasure_def, integrable_withDensity_iff
    (measurable_chiSiteDensity σ p).ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact ((integrable_indicator_iff measurableSet_Ioi).mpr (rayleigh_moment_integrable ha m)).congr
    (Eventually.of_forall fun r ↦ (chiSite_moment_congr σ p m r).symm)

/-- Radial factorial moment identity (lines 931--933):
$\int_0^\infty \frac{(p^{-\sigma} r_p)^{2m}}{m!} d\chi_p(r_p) = 1$. -/
theorem integral_chiSiteMeasure_moment (σ : ℝ) (p : Nat.Primes) (m : ℕ) :
    ∫ r : ℝ, ((p : ℝ) ^ (-σ) * max r 0) ^ (2 * m) / (m.factorial : ℝ) ∂(chiSiteMeasure σ p) =
      1 := by
  have ha : 0 < (p : ℝ) ^ (-2 * σ) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr p.prop.pos) _
  rw [chiSiteMeasure_def, integral_withDensity_eq_integral_toReal_smul
    (measurable_chiSiteDensity σ p).ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr : (fun r : ℝ ↦ (ENNReal.ofReal (chiSiteDensity σ p r)).toReal •
        (((p : ℝ) ^ (-σ) * max r 0) ^ (2 * m) / (m.factorial : ℝ))) =
      Set.indicator (Set.Ioi 0) (fun x : ℝ ↦
        (((p : ℝ) ^ (-2 * σ) * x ^ 2) ^ m / (m.factorial : ℝ)) *
          (2 * (p : ℝ) ^ (-2 * σ) * x * Real.exp (-(p : ℝ) ^ (-2 * σ) * x ^ 2))) :=
    funext fun r ↦ by rw [smul_eq_mul, mul_comm]; exact chiSite_moment_congr σ p m r
  rw [hcongr, integral_indicator measurableSet_Ioi]; exact rayleigh_moment_integral ha m

/-! ### Nullity counterexample on $\mathbb{R}^\omega$ and rigorous resolution of identity -/

theorem integral_chiSiteMeasure_exp_neg (σ : ℝ) (p : Nat.Primes) :
    ∫ x : ℝ, Real.exp (-(p : ℝ) ^ (-2 * σ) * x ^ 2) ∂(chiSiteMeasure σ p) = 1 / 2 := by
  rw [chiSiteMeasure_def, integral_withDensity_eq_integral_toReal_smul
    (measurable_chiSiteDensity σ p).ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have ha : 0 < (p : ℝ) ^ (-2 * σ) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr p.prop.pos) _
  have hcongr : (fun x : ℝ ↦ (ENNReal.ofReal (chiSiteDensity σ p x)).toReal •
        Real.exp (-(p : ℝ) ^ (-2 * σ) * x ^ 2)) =
      Set.indicator (Set.Ioi 0) (fun x : ℝ ↦ (1 / 2 : ℝ) *
        (2 * (2 * (p : ℝ) ^ (-2 * σ)) * x * Real.exp (-(2 * (p : ℝ) ^ (-2 * σ)) * x ^ 2))) := by
    ext x; by_cases hx : 0 < x
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hx), smul_eq_mul,
        ENNReal.toReal_ofReal (chiSiteDensity_nonneg σ p x), chiSiteDensity_def, ite_eq_left hx,
        mul_assoc (2 * (p : ℝ) ^ (-2 * σ) * x), ← Real.exp_add,
        show -(p : ℝ) ^ (-2 * σ) * x ^ 2 + -(p : ℝ) ^ (-2 * σ) * x ^ 2 =
          -(2 * (p : ℝ) ^ (-2 * σ)) * x ^ 2 by ring]; ring
    · rw [Set.indicator_of_notMem (Set.mem_Ioi.not.mpr hx), chiSiteDensity_def, ite_eq_right hx,
        ENNReal.ofReal_zero, ENNReal.toReal_zero, zero_smul]
  rw [hcongr, integral_indicator measurableSet_Ioi, integral_const_mul,
    (rayleigh_base_integral (mul_pos zero_lt_two ha)).2, mul_one]

theorem integral_chiMeasure_exp_neg (σ : ℝ) (p : Nat.Primes) :
    ∫ r : Nat.Primes → ℝ, Real.exp (-(p : ℝ) ^ (-2 * σ) * r p ^ 2) ∂(chiMeasure σ) = 1 / 2 := by
  have heval : (chiMeasure σ).map (fun r : Nat.Primes → ℝ ↦ r p) = chiSiteMeasure σ p := by
    rw [chiMeasure_def]; exact Measure.infinitePi_map_eval (chiSiteMeasure σ) p
  let f : ℝ → ℝ := fun x ↦ Real.exp (-(p : ℝ) ^ (-2 * σ) * x ^ 2)
  have hcomp : ∫ r : Nat.Primes → ℝ, f (r p) ∂(chiMeasure σ) =
      ∫ x : ℝ, f x ∂((chiMeasure σ).map fun r ↦ r p) :=
    (integral_map (Measurable.aemeasurable (measurable_pi_apply p))
      (Continuous.aestronglyMeasurable (by dsimp [f]; fun_prop))).symm
  change ∫ r : Nat.Primes → ℝ, f (r p) ∂(chiMeasure σ) = 1 / 2
  rw [hcomp, heval]; exact integral_chiSiteMeasure_exp_neg σ p

/-- Measure-zero discrepancy for `\label{y_ps}`: the prime-weighted summability locus has
`chiMeasure σ`-measure $0$ for every $\sigma \in \mathbb{R}$. -/
theorem chiMeasure_summable_eq_zero (σ : ℝ) :
    chiMeasure σ {r : Nat.Primes → ℝ |
      Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-2 * σ) * r p ^ 2)} = 0 := by
  let S : Set (Nat.Primes → ℝ) :=
    {r | Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-2 * σ) * r p ^ 2)}
  let A : ℕ → Set (Nat.Primes → ℝ) := fun M ↦
    {r ∈ S | ∑' p : Nat.Primes, (p : ℝ) ^ (-2 * σ) * r p ^ 2 ≤ (M : ℝ)}
  have hsub : S ⊆ ⋃ M : ℕ, A M := fun r hr ↦ by
    obtain ⟨M, hM⟩ := exists_nat_ge (∑' p : Nat.Primes, (p : ℝ) ^ (-2 * σ) * r p ^ 2)
    exact Set.mem_iUnion.mpr ⟨M, hr, hM⟩
  refine measure_mono_null hsub (measure_iUnion_null fun M ↦ ?_)
  have hA_le : ∀ F : Finset Nat.Primes,
      Real.exp (-(M : ℝ)) * (chiMeasure σ).real (A M) ≤ (1 / 2 : ℝ) ^ F.card := fun F ↦ by
    let g : (Nat.Primes → ℝ) → ℝ := fun r ↦ ∏ p ∈ F, Real.exp (-(p : ℝ) ^ (-2 * σ) * r p ^ 2)
    let gF : (F → ℝ) → ℝ := fun y ↦ ∏ p : F, Real.exp (-(p.1 : ℝ) ^ (-2 * σ) * y p ^ 2)
    have hge : ∀ r, g r = gF (F.restrict r) := fun r ↦
      (Finset.prod_attach F fun p ↦ Real.exp (-(p : ℝ) ^ (-2 * σ) * r p ^ 2)).symm
    have hgF_cont : Continuous gF := by fun_prop
    have hgF_int : Integrable gF (Measure.pi fun p : F ↦ chiSiteMeasure σ p.1) := by
      refine Integrable.fintype_prod_dep (f := fun p : F ↦ fun x : ℝ ↦
        Real.exp (-(p.1 : ℝ) ^ (-2 * σ) * x ^ 2)) fun p ↦ ?_
      exact Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
          exact mul_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (sq_nonneg x))
    have hmp : MeasurePreserving F.restrict (chiMeasure σ)
        (Measure.pi fun p : F ↦ chiSiteMeasure σ p.1) :=
      ⟨Finset.measurable_restrict F,
        by rw [chiMeasure_def]; exact Measure.infinitePi_map_restrict _⟩
    have hg_int : Integrable g (chiMeasure σ) :=
      (hmp.integrable_comp_of_integrable hgF_int).congr (Eventually.of_forall fun r ↦ (hge r).symm)
    have hg_nonneg : ∀ r, 0 ≤ g r := fun r ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le
    have hg_integral : ∫ r, g r ∂(chiMeasure σ) = (1 / 2 : ℝ) ^ F.card := by
      calc ∫ r, g r ∂(chiMeasure σ)
          = ∫ r, gF (F.restrict r) ∂(chiMeasure σ) := integral_congr_ae (Eventually.of_forall hge)
        _ = ∫ y, gF y ∂(Measure.pi fun p : F ↦ chiSiteMeasure σ p.1) := by
            rw [chiMeasure_def]
            exact integral_restrict_infinitePi (chiSiteMeasure σ) hgF_cont.aestronglyMeasurable
        _ = ∫ y : F → ℝ, ∏ p : F, Real.exp (-(p.1 : ℝ) ^ (-2 * σ) * y p ^ 2)
              ∂(Measure.pi fun p : F ↦ chiSiteMeasure σ p.1) := rfl
        _ = ∏ p : F, ∫ x : ℝ, Real.exp (-(p.1 : ℝ) ^ (-2 * σ) * x ^ 2) ∂(chiSiteMeasure σ p.1) :=
            integral_fintype_prod_eq_prod (fun p : F ↦ fun x : ℝ ↦
              Real.exp (-(p.1 : ℝ) ^ (-2 * σ) * x ^ 2))
        _ = ∏ _p : F, (1 / 2 : ℝ) :=
            Finset.prod_congr rfl fun p _ ↦ integral_chiSiteMeasure_exp_neg σ p.1
        _ = (1 / 2 : ℝ) ^ F.card := by simp
    have hsub_M : A M ⊆ {r | Real.exp (-(M : ℝ)) ≤ g r} := fun r ⟨hrS, hrM⟩ ↦ by
      change Real.exp (-(M : ℝ)) ≤ g r
      have hle : ∑ p ∈ F, (p : ℝ) ^ (-2 * σ) * r p ^ 2 ≤ (M : ℝ) :=
        (hrS.sum_le_tsum F fun _ _ ↦ by positivity).trans hrM
      have hneg : -(M : ℝ) ≤ ∑ p ∈ F, -(p : ℝ) ^ (-2 * σ) * r p ^ 2 := by
        simpa [Finset.sum_neg_distrib] using neg_le_neg hle
      simpa only [g, Real.exp_sum] using Real.exp_le_exp.mpr hneg
    have hmono : Real.exp (-(M : ℝ)) * (chiMeasure σ).real (A M) ≤
        Real.exp (-(M : ℝ)) * (chiMeasure σ).real {r | Real.exp (-(M : ℝ)) ≤ g r} :=
      mul_le_mul_of_nonneg_left (measureReal_mono hsub_M) (Real.exp_pos _).le
    exact hmono.trans ((mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hg_nonneg)
      hg_int (Real.exp (-(M : ℝ)))).trans_eq hg_integral)
  have hbound : ∀ N : ℕ, Real.exp (-(M : ℝ)) * (chiMeasure σ).real (A M) ≤ (1 / 2 : ℝ) ^ N :=
    fun N ↦ by
      obtain ⟨F, hF⟩ := Infinite.exists_subset_card_eq Nat.Primes N
      have hle := hA_le F; rwa [hF] at hle
  have hlim : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hle0 : Real.exp (-(M : ℝ)) * (chiMeasure σ).real (A M) ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hbound
  have hzero_real : (chiMeasure σ).real (A M) = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hle0 (Real.exp_pos _)) measureReal_nonneg
  exact (measureReal_eq_zero_iff).mp hzero_real

/-- Literal unregularized Bochner integration of the zero-totalized states `polarNcs s r μ`
against `chiMeasure s.re` yields `0`, witnessing the divergence of `\label{y_ps}` and
`\label{res_identity}` without finite-prime cutoffs (`0 ≠ 1 = ⟪ket 1, ket 1⟫_ℂ`). -/
theorem resolution_of_identity_literal_null_counterexample (s : ℂ) (u v : BosonFock) :
    (∫ r, (Real.exp (primeWeightedNormSq s.re (polarPrimeSeq r 0)) : ℂ) *
        (∫ μ, ⟪u, polarNcs s r μ⟫_ℂ * ⟪polarNcs s r μ, v⟫_ℂ ∂torusMeasure)
        ∂(chiMeasure s.re)) = 0 ∧
      ⟪ket (1 : ℕ+), ket 1⟫_ℂ = 1 := by
  refine ⟨?_, by simp⟩
  have hzero : (fun r : Nat.Primes → ℝ ↦
      (Real.exp (primeWeightedNormSq s.re (polarPrimeSeq r 0)) : ℂ) *
        (∫ μ, ⟪u, polarNcs s r μ⟫_ℂ * ⟪polarNcs s r μ, v⟫_ℂ ∂torusMeasure)) =ᵐ[chiMeasure s.re]
      fun _ ↦ (0 : ℂ) := by
    have hae : ∀ᵐ r ∂(chiMeasure s.re),
        ¬ Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-2 * s.re) * r p ^ 2) := by
      rw [ae_iff]; simp only [not_not]; exact chiMeasure_summable_eq_zero s.re
    filter_upwards [hae] with r hr
    have hnot : ∀ μ : PrimeTorus, ¬ IsPrimeWeightedL2 s.re (polarPrimeSeq r μ) := fun μ h ↦
      hr ((isPrimeWeightedL2_polarPrimeSeq_iff s.re r μ).mp h)
    have hpol : ∀ μ : PrimeTorus, polarNcs s r μ = 0 := fun μ ↦ by
      rw [polarNcs_def]; exact genNcs_eq_zero_of_not (hnot μ)
    simp [hpol]
  rw [integral_congr_ae hzero, integral_zero]

/-! ### Rigorous finite-prime cutoff resolution of the identity -/

/-- Positive cutoff radius sequence supported on a finite prime set $F$. -/
def cutoffRadius (F : Finset Nat.Primes) (r : Nat.Primes → ℝ) : Nat.Primes → ℝ :=
  fun p ↦ if p ∈ F then max (r p) 0 else 0

theorem cutoffRadius_apply (F : Finset Nat.Primes) (r : Nat.Primes → ℝ) (p : Nat.Primes) :
    cutoffRadius F r p = if p ∈ F then max (r p) 0 else 0 := by rfl

/-- Complex cutoff coordinate sequence supported on $F$. -/
def cutoffComplexSeq (F : Finset Nat.Primes) (z : Nat.Primes → ℂ) : Nat.Primes → ℂ :=
  fun p ↦ if p ∈ F then z p else 0

theorem polarPrimeSeq_cutoffRadius (F : Finset Nat.Primes) {r : Nat.Primes → ℝ}
    (hr : ∀ p, 0 ≤ r p) (μ : PrimeTorus) :
    polarPrimeSeq (cutoffRadius F r) μ = cutoffComplexSeq F (polarPrimeSeq r μ) := by
  ext p; rw [polarPrimeSeq_apply, cutoffRadius_apply, cutoffComplexSeq]
  split_ifs with hp
  · rw [max_eq_left (hr p), polarPrimeSeq_apply]
  · simp

/-- Finite-prime cutoff polar generalized NCS $|s, \vec{r}_F, \vec{\mu}\rangle$. -/
def cutoffPolarNcs (s : ℂ) (F : Finset Nat.Primes) (r : Nat.Primes → ℝ) (μ : PrimeTorus) :
    BosonFock :=
  polarNcs s (cutoffRadius F r) μ

/-- Finite-prime cutoff complex generalized NCS $|s, \vec{z}_F\rangle$. -/
def cutoffGenNcs (s : ℂ) (F : Finset Nat.Primes) (z : Nat.Primes → ℂ) : BosonFock :=
  genNcs s (cutoffComplexSeq F z)

theorem cutoffPolarNcs_eq_cutoffGenNcs (s : ℂ) (F : Finset Nat.Primes) {r : Nat.Primes → ℝ}
    (hr : ∀ p, 0 ≤ r p) (μ : PrimeTorus) :
    cutoffPolarNcs s F r μ = cutoffGenNcs s F (polarPrimeSeq r μ) := by
  rw [cutoffPolarNcs, polarNcs_def, polarPrimeSeq_cutoffRadius F hr μ, cutoffGenNcs]

/-- Compensating exponential cutoff factor $\exp(\sum_{p \in F} p^{-2\sigma} r_p^2)$ for Remark 1
and `\label{res_identity}`. -/
def cutoffWeight (σ : ℝ) (F : Finset Nat.Primes) (r : Nat.Primes → ℝ) : ℝ :=
  Real.exp (∑ p ∈ F, (p : ℝ) ^ (-2 * σ) * max (r p) 0 ^ 2)

private lemma summable_cutoffRadius (σ : ℝ) (F : Finset Nat.Primes) (r : Nat.Primes → ℝ) :
    Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-2 * σ) * cutoffRadius F r p ^ 2) :=
  summable_of_ne_finset_zero (s := F) fun p hp ↦ by simp [cutoffRadius_apply, hp]

private lemma tsum_cutoffRadius (σ : ℝ) (F : Finset Nat.Primes) (r : Nat.Primes → ℝ) :
    ∑' p : Nat.Primes, (p : ℝ) ^ (-2 * σ) * cutoffRadius F r p ^ 2 =
      ∑ p ∈ F, (p : ℝ) ^ (-2 * σ) * max (r p) 0 ^ 2 := by
  rw [tsum_eq_sum (s := F) fun p hp ↦ by simp [cutoffRadius_apply, hp]]
  exact Finset.sum_congr rfl fun p hp ↦ by simp [cutoffRadius_apply, hp]

private lemma pnatRealPrimeProd_cutoffRadius_of_not_subset {F : Finset Nat.Primes}
    {r : Nat.Primes → ℝ} {k : ℕ+} (hk : ¬ primeFactorFinset k ⊆ F) :
    pnatRealPrimeProd (cutoffRadius F r) k = 0 := by
  obtain ⟨p, hpk, hpF⟩ := Finset.not_subset.mp hk
  have hexp : 0 < primeExp p k := primeExp_pos_of_dvd (mem_primeFactorFinset_iff.mp hpk)
  rw [pnatRealPrimeProd_def]
  exact Finset.prod_eq_zero hpk (by simp [cutoffRadius_apply, hpF, hexp.ne'])

private lemma cutoff_moment_factor_eq (σ : ℝ) (F : Finset Nat.Primes) (r : Nat.Primes → ℝ)
    {k : ℕ+} (hk : primeFactorFinset k ⊆ F) :
    ((k : ℝ) ^ (-2 * σ) / (pnatFactSq k : ℝ)) * (pnatRealPrimeProd (cutoffRadius F r) k) ^ 2 =
      ∏ p ∈ F, ((p : ℝ) ^ (-σ) * max (r p) 0) ^ (2 * primeExp p k) /
        ((primeExp p k).factorial : ℝ) := by
  have hk_rpow : (k : ℝ) ^ (-2 * σ) = ∏ p ∈ F, ((p : ℝ) ^ (-σ)) ^ (2 * primeExp p k) := by
    have h1 := rpow_neg_mul_pnatRealPrimeProd σ (fun _ ↦ 1) k
    rw [pnatRealPrimeProd_const_one, mul_one] at h1
    have h2 : (k : ℝ) ^ (-2 * σ) = ((k : ℝ) ^ (-σ)) ^ 2 := by
      rw [← Real.rpow_natCast ((k : ℝ) ^ (-σ)) 2, ← Real.rpow_mul (Nat.cast_nonneg _)]
      ring_nf
    rw [h2, h1, pnatRealPrimeProd_eq_prod_of_subset _ hk, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun p _ ↦ by
      simp only [mul_one]; rw [← pow_mul, mul_comm (primeExp p k) 2]
  have hk_fact : (pnatFactSq k : ℝ) = ∏ p ∈ F, ((primeExp p k).factorial : ℝ) := by
    rw [pnatFactSq_def, Nat.cast_prod]
    exact Finset.prod_subset hk (f := fun p : Nat.Primes ↦ ((primeExp p k).factorial : ℝ))
      fun p _ hp ↦ by
        rw [primeExp_eq_zero_of_not_dvd (mem_primeFactorFinset_iff.not.mp hp), Nat.factorial_zero,
          Nat.cast_one]
  have hk_prod : (pnatRealPrimeProd (cutoffRadius F r) k) ^ 2 =
      ∏ p ∈ F, (max (r p) 0) ^ (2 * primeExp p k) := by
    rw [pnatRealPrimeProd_eq_prod_of_subset _ hk, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun p hp ↦ by
      rw [cutoffRadius_apply, ite_eq_left hp, ← pow_mul, mul_comm (primeExp p k) 2]
  rw [hk_rpow, hk_fact, hk_prod, div_mul_eq_mul_div, ← Finset.prod_mul_distrib,
    ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun p _ ↦ by rw [mul_pow]

theorem norm_sq_cutoffPolarNcs_apply (s : ℂ) (F : Finset Nat.Primes) (r : Nat.Primes → ℝ)
    (k : ℕ+) :
    cutoffWeight s.re F r * ‖cutoffPolarNcs s F r 0 k‖ ^ 2 =
      if primeFactorFinset k ⊆ F then
        ∏ p ∈ F, ((p : ℝ) ^ (-s.re) * max (r p) 0) ^ (2 * primeExp p k) /
          ((primeExp p k).factorial : ℝ)
      else 0 := by
  have hr := summable_cutoffRadius s.re F r
  have hts := tsum_cutoffRadius s.re F r
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr k.pos
  have hnorm : ‖cutoffPolarNcs s F r 0 k‖ ^ 2 =
      Real.exp (-(∑ p ∈ F, (p : ℝ) ^ (-2 * s.re) * max (r p) 0 ^ 2)) *
        (((k : ℝ) ^ (-2 * s.re) / (pnatFactSq k : ℝ)) *
          (pnatRealPrimeProd (cutoffRadius F r) k) ^ 2) := by
    rw [cutoffPolarNcs, polarNcs_apply hr k, torusChar_eval_zero, mul_one, hts]
    rw [norm_mul, norm_mul, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hk_pos, Complex.neg_re, Complex.norm_real,
      Real.norm_of_nonneg (factWeight_pos k).le, Complex.norm_real, mul_pow, mul_pow, div_pow,
      ← Real.exp_nat_mul, ← pnatFactSq_cast_real,
      ← Real.rpow_natCast ((k : ℝ) ^ (-s.re)) 2, ← Real.rpow_mul hk_pos.le,
      Real.norm_eq_abs, sq_abs, mul_assoc]
    congr 1; · congr 2; ring
    · congr 1; congr 2; ring_nf
  rw [cutoffWeight, hnorm, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  split_ifs with hk
  · exact cutoff_moment_factor_eq s.re F r hk
  · rw [pnatRealPrimeProd_cutoffRadius_of_not_subset hk]; simp

private lemma summable_lp_norm_mul {u v : BosonFock} :
    Summable (fun k : ℕ+ ↦ ‖u k‖ * ‖v k‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    (((summable_lp_norm_sq u).add (summable_lp_norm_sq v)).div_const 2)
  nlinarith [sq_nonneg (‖u k‖ - ‖v k‖)]

/-- Exact torus-averaged overlap identity for finite-prime cutoff polar states `cutoffPolarNcs`.
-/
theorem integral_torusMeasure_cutoffPolarNcs (s : ℂ) (F : Finset Nat.Primes)
    (r : Nat.Primes → ℝ) (u v : BosonFock) :
    (cutoffWeight s.re F r : ℂ) *
        (∫ μ, ⟪u, cutoffPolarNcs s F r μ⟫_ℂ * ⟪cutoffPolarNcs s F r μ, v⟫_ℂ ∂torusMeasure) =
      ∑' k : ℕ+, if primeFactorFinset k ⊆ F then
        star (u k) * v k * ((∏ p ∈ F, ((p : ℝ) ^ (-s.re) * max (r p) 0) ^ (2 * primeExp p k) /
          ((primeExp p k).factorial : ℝ) : ℝ) : ℂ)
      else 0 := by
  let w : BosonFock := cutoffPolarNcs s F r 0
  have hw : ∀ (μ : PrimeTorus) (k : ℕ+),
      cutoffPolarNcs s F r μ k = w k * torusChar (pnatToQPos k) μ := fun μ k ↦ by
    have hr := summable_cutoffRadius s.re F r
    rw [cutoffPolarNcs, polarNcs_apply hr k]
    simp only [w, cutoffPolarNcs, polarNcs_apply hr k, torusChar_eval_zero, mul_one]
  have hinner_u : ∀ μ : PrimeTorus, ⟪u, cutoffPolarNcs s F r μ⟫_ℂ =
      ∑' k : ℕ+, (w k * star (u k)) * torusChar (pnatToQPos k) μ := fun μ ↦ by
    rw [lp.inner_eq_tsum]; refine tsum_congr fun k ↦ ?_
    rw [RCLike.inner_apply, starRingEnd_apply, hw μ k]; ring
  have hinner_v : ∀ μ : PrimeTorus, ⟪cutoffPolarNcs s F r μ, v⟫_ℂ =
      ∑' l : ℕ+, (v l * star (w l)) * torusChar (pnatToQPos l)⁻¹ μ := fun μ ↦ by
    rw [lp.inner_eq_tsum]; refine tsum_congr fun l ↦ ?_
    rw [RCLike.inner_apply, starRingEnd_apply, hw μ l, star_mul, ← ContinuousMap.star_apply,
      ← torusChar_inv]; ring
  have hsum_u : Summable (fun k : ℕ+ ↦ ‖w k * star (u k)‖) :=
    summable_lp_norm_mul.congr fun k ↦ by rw [norm_mul, norm_star, mul_comm]
  have hsum_v : Summable (fun l : ℕ+ ↦ ‖v l * star (w l)‖) :=
    summable_lp_norm_mul.congr fun l ↦ by rw [norm_mul, norm_star]
  let term : (ℕ+ × ℕ+) → PrimeTorus → ℂ := fun kl μ ↦
    ((w kl.1 * star (u kl.1)) * torusChar (pnatToQPos kl.1) μ) *
      ((v kl.2 * star (w kl.2)) * torusChar (pnatToQPos kl.2)⁻¹ μ)
  have hprod_eq : ∀ μ : PrimeTorus,
      ⟪u, cutoffPolarNcs s F r μ⟫_ℂ * ⟪cutoffPolarNcs s F r μ, v⟫_ℂ =
        ∑' kl : ℕ+ × ℕ+, term kl μ := fun μ ↦ by
    rw [hinner_u μ, hinner_v μ]
    refine tsum_mul_tsum_of_summable_norm ?_ ?_
    · exact hsum_u.congr fun k ↦ by symm; rw [norm_mul _ (torusChar _ _), norm_torusChar_apply,
        mul_one]
    · exact hsum_v.congr fun l ↦ by symm; rw [norm_mul _ (torusChar _ _), norm_torusChar_apply,
        mul_one]
  have hterm_int : ∀ kl : ℕ+ × ℕ+, Integrable (term kl) torusMeasure := fun kl ↦
    Continuous.integrable_of_hasCompactSupport
      ((continuous_const.mul (torusChar (pnatToQPos kl.1)).continuous).mul
        (continuous_const.mul (torusChar (pnatToQPos kl.2)⁻¹).continuous))
      (HasCompactSupport.of_compactSpace _)
  have hterm_norm : ∀ kl : ℕ+ × ℕ+,
      ∫ μ, ‖term kl μ‖ ∂torusMeasure = ‖w kl.1 * star (u kl.1)‖ * ‖v kl.2 * star (w kl.2)‖ :=
    fun kl ↦ by
      have hconst : (fun μ ↦ ‖term kl μ‖) = fun _ ↦
          ‖w kl.1 * star (u kl.1)‖ * ‖v kl.2 * star (w kl.2)‖ := funext fun μ ↦ by
        simp only [term, norm_mul, norm_torusChar_apply, mul_one]
      rw [hconst, integral_const, smul_eq_mul]; simp
  have hsum_norm : Summable (fun kl : ℕ+ × ℕ+ ↦ ∫ μ, ‖term kl μ‖ ∂torusMeasure) := by
    simp_rw [hterm_norm]
    exact hsum_u.mul_of_nonneg hsum_v (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have hint_tsum := (integral_tsum_of_summable_integral_norm hterm_int hsum_norm).symm
  have hswap : ∫ μ, ⟪u, cutoffPolarNcs s F r μ⟫_ℂ * ⟪cutoffPolarNcs s F r μ, v⟫_ℂ ∂torusMeasure =
      ∑' kl : ℕ+ × ℕ+, if kl.1 = kl.2 then star (u kl.1) * v kl.1 * ((‖w kl.1‖ ^ 2 : ℝ) : ℂ)
      else 0 := by
    rw [integral_congr_ae (Eventually.of_forall hprod_eq), hint_tsum]
    refine tsum_congr fun kl ↦ ?_
    have hmul : term kl = fun μ ↦
        (star (u kl.1) * v kl.2 * (w kl.1 * star (w kl.2))) *
          torusChar (pnatToQPos kl.1 * (pnatToQPos kl.2)⁻¹) μ := funext fun μ ↦ by
      dsimp only [term]; rw [torusChar_mul, ContinuousMap.mul_apply]; ring
    rw [hmul, integral_const_mul, integral_torusChar]
    by_cases heq : kl.1 = kl.2
    · rw [heq, mul_inv_cancel, ite_eq_left rfl, mul_one]
      simp only [ite_true]
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_assoc]
    · have hne : pnatToQPos kl.1 * (pnatToQPos kl.2)⁻¹ ≠ 1 := fun h1 ↦
        heq (pnatToQPos_injective (mul_inv_eq_one.mp h1))
      rw [ite_eq_right hne, mul_zero, ite_eq_right heq]
  have hdiag : (∑' kl : ℕ+ × ℕ+, if kl.1 = kl.2 then
      star (u kl.1) * v kl.1 * ((‖w kl.1‖ ^ 2 : ℝ) : ℂ) else 0) =
      ∑' k : ℕ+, star (u k) * v k * ((‖w k‖ ^ 2 : ℝ) : ℂ) := by
    have hinj : Function.Injective (fun k : ℕ+ ↦ (k, k)) := fun _ _ h ↦ (Prod.ext_iff.mp h).1
    refine (hinj.tsum_eq (f := fun kl : ℕ+ × ℕ+ ↦
      if kl.1 = kl.2 then star (u kl.1) * v kl.1 * ((‖w kl.1‖ ^ 2 : ℝ) : ℂ) else 0)
      fun kl hkl ↦ ?_).symm.trans (tsum_congr fun k ↦ by simp)
    by_contra hmem; rw [Set.mem_range] at hmem; push Not at hmem
    have hne : kl.1 ≠ kl.2 := fun h ↦ hmem kl.1 (Prod.ext rfl h)
    rw [Function.mem_support, ne_eq, ite_eq_right hne] at hkl
    exact hkl rfl
  have hsum_diag : Summable (fun k : ℕ+ ↦ star (u k) * v k * ((‖w k‖ ^ 2 : ℝ) : ℂ)) :=
    Summable.of_norm_bounded (summable_lp_norm_mul (u := u) (v := v)) fun k ↦ by
      rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      have hle : ‖w k‖ ≤ 1 := by
        have hk := lp.norm_apply_le_norm (by simp : (2 : ℝ≥0∞) ≠ 0) w k
        have hnw : ‖w‖ = 1 := by
          have hw_eq : w = genNcs s (polarPrimeSeq (cutoffRadius F r) 0) := by
            dsimp only [w]; rw [cutoffPolarNcs, polarNcs_def]
          rw [hw_eq]
          exact norm_genNcs ((isPrimeWeightedL2_polarPrimeSeq_iff s.re (cutoffRadius F r) 0).mpr
            (summable_cutoffRadius s.re F r))
        simpa [hnw] using hk
      calc ‖u k‖ * ‖v k‖ * ‖w k‖ ^ 2 ≤ ‖u k‖ * ‖v k‖ * (1 ^ 2) := by gcongr
        _ = ‖u k‖ * ‖v k‖ := by ring
  rw [hswap, hdiag, ← hsum_diag.tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hsq := norm_sq_cutoffPolarNcs_apply s F r k
  have hcw : (cutoffWeight s.re F r : ℂ) * (star (u k) * v k * ((‖w k‖ ^ 2 : ℝ) : ℂ)) =
      star (u k) * v k * (((cutoffWeight s.re F r * ‖w k‖ ^ 2 : ℝ) : ℂ)) := by
    push_cast; ring
  rw [hcw, hsq]
  split_ifs with hk
  · rfl
  · simp

private lemma integrable_cutoff_prod (σ : ℝ) (F : Finset Nat.Primes) (k : ℕ+) :
    Integrable (fun r : Nat.Primes → ℝ ↦
      ∏ p ∈ F, ((p : ℝ) ^ (-σ) * max (r p) 0) ^ (2 * primeExp p k) /
        ((primeExp p k).factorial : ℝ)) (chiMeasure σ) := by
  let gF : (F → ℝ) → ℝ := fun y ↦
    ∏ p : F, ((p.1 : ℝ) ^ (-σ) * max (y p) 0) ^ (2 * primeExp p.1 k) /
      ((primeExp p.1 k).factorial : ℝ)
  have hgF_int : Integrable gF (Measure.pi fun p : F ↦ chiSiteMeasure σ p.1) :=
    Integrable.fintype_prod_dep (f := fun p : F ↦ fun x : ℝ ↦
      ((p.1 : ℝ) ^ (-σ) * max x 0) ^ (2 * primeExp p.1 k) /
        ((primeExp p.1 k).factorial : ℝ))
      fun p ↦ chiSite_moment_integrable σ p.1 (primeExp p.1 k)
  have hmp : MeasurePreserving F.restrict (chiMeasure σ)
      (Measure.pi fun p : F ↦ chiSiteMeasure σ p.1) :=
    ⟨Finset.measurable_restrict F,
      by rw [chiMeasure_def]; exact Measure.infinitePi_map_restrict _⟩
  have hge : ∀ r : Nat.Primes → ℝ, (∏ p ∈ F,
      ((p : ℝ) ^ (-σ) * max (r p) 0) ^ (2 * primeExp p k) /
        ((primeExp p k).factorial : ℝ)) = gF (F.restrict r) := fun r ↦
    (Finset.prod_attach F fun p ↦
      ((p : ℝ) ^ (-σ) * max (r p) 0) ^ (2 * primeExp p k) /
        ((primeExp p k).factorial : ℝ)).symm
  exact (hmp.integrable_comp_of_integrable hgF_int).congr
    (Eventually.of_forall fun r ↦ (hge r).symm)

private lemma integral_cutoff_prod (σ : ℝ) (F : Finset Nat.Primes) (k : ℕ+) :
    ∫ r : Nat.Primes → ℝ, (∏ p ∈ F, ((p : ℝ) ^ (-σ) * max (r p) 0) ^ (2 * primeExp p k) /
      ((primeExp p k).factorial : ℝ)) ∂(chiMeasure σ) = 1 := by
  let gF : (F → ℝ) → ℝ := fun y ↦
    ∏ p : F, ((p.1 : ℝ) ^ (-σ) * max (y p) 0) ^ (2 * primeExp p.1 k) /
      ((primeExp p.1 k).factorial : ℝ)
  have hgF_meas : AEStronglyMeasurable gF (Measure.pi fun p : F ↦ chiSiteMeasure σ p.1) :=
    (by fun_prop : Continuous gF).aestronglyMeasurable
  have hge : ∀ r : Nat.Primes → ℝ, (∏ p ∈ F,
      ((p : ℝ) ^ (-σ) * max (r p) 0) ^ (2 * primeExp p k) /
        ((primeExp p k).factorial : ℝ)) = gF (F.restrict r) := fun r ↦
    (Finset.prod_attach F fun p ↦
      ((p : ℝ) ^ (-σ) * max (r p) 0) ^ (2 * primeExp p k) /
        ((primeExp p k).factorial : ℝ)).symm
  calc ∫ r, (∏ p ∈ F, ((p : ℝ) ^ (-σ) * max (r p) 0) ^ (2 * primeExp p k) /
          ((primeExp p k).factorial : ℝ)) ∂(chiMeasure σ)
      = ∫ r, gF (F.restrict r) ∂(chiMeasure σ) :=
          integral_congr_ae (Eventually.of_forall hge)
    _ = ∫ y, gF y ∂(Measure.pi fun p : F ↦ chiSiteMeasure σ p.1) := by
          rw [chiMeasure_def]
          exact integral_restrict_infinitePi (chiSiteMeasure σ) hgF_meas
    _ = ∫ y : F → ℝ, ∏ p : F, ((p.1 : ℝ) ^ (-σ) * max (y p) 0) ^ (2 * primeExp p.1 k) /
          ((primeExp p.1 k).factorial : ℝ) ∂(Measure.pi fun p : F ↦ chiSiteMeasure σ p.1) := rfl
    _ = ∏ p : F, ∫ x : ℝ, ((p.1 : ℝ) ^ (-σ) * max x 0) ^ (2 * primeExp p.1 k) /
          ((primeExp p.1 k).factorial : ℝ) ∂(chiSiteMeasure σ p.1) :=
          integral_fintype_prod_eq_prod (fun p : F ↦ fun x : ℝ ↦
            ((p.1 : ℝ) ^ (-σ) * max x 0) ^ (2 * primeExp p.1 k) /
              ((primeExp p.1 k).factorial : ℝ))
    _ = ∏ _p : F, (1 : ℝ) :=
          Finset.prod_congr rfl fun p _ ↦ integral_chiSiteMeasure_moment σ p.1 (primeExp p.1 k)
    _ = 1 := Finset.prod_const_one

/-- Cutoff resolution of the identity at any finite prime set `F`. -/
theorem resolution_of_identity_finset (s : ℂ) (F : Finset Nat.Primes) (u v : BosonFock) :
    (∫ r, (cutoffWeight s.re F r : ℂ) *
        (∫ μ, ⟪u, cutoffPolarNcs s F r μ⟫_ℂ * ⟪cutoffPolarNcs s F r μ, v⟫_ℂ ∂torusMeasure)
        ∂(chiMeasure s.re)) =
      ∑' k : ℕ+, if primeFactorFinset k ⊆ F then star (u k) * v k else 0 := by
  simp_rw [integral_torusMeasure_cutoffPolarNcs]
  let Φ : ℕ+ → (Nat.Primes → ℝ) → ℂ := fun k r ↦
    if primeFactorFinset k ⊆ F then
      star (u k) * v k * ((∏ p ∈ F, ((p : ℝ) ^ (-s.re) * max (r p) 0) ^ (2 * primeExp p k) /
        ((primeExp p k).factorial : ℝ) : ℝ) : ℂ)
    else 0
  have hΦ_int : ∀ k : ℕ+, Integrable (Φ k) (chiMeasure s.re) := fun k ↦ by
    by_cases hk : primeFactorFinset k ⊆ F
    · have hΦ_eq : Φ k = fun x ↦ (star (u k) * v k) *
          ((∏ p ∈ F, ((p : ℝ) ^ (-s.re) * max (x p) 0) ^ (2 * primeExp p k) /
            ((primeExp p k).factorial : ℝ) : ℝ) : ℂ) := funext fun x ↦ ite_eq_left hk
      rw [hΦ_eq]
      exact ((integrable_cutoff_prod s.re F k).ofReal).const_mul (star (u k) * v k)
    · have hΦ_eq : Φ k = fun _ ↦ 0 := funext fun x ↦ ite_eq_right hk
      rw [hΦ_eq]; exact integrable_zero _ _ _
  have hΦ_norm : ∀ k : ℕ+,
      ∫ r, ‖Φ k r‖ ∂(chiMeasure s.re) = if primeFactorFinset k ⊆ F then ‖u k‖ * ‖v k‖ else 0 :=
    fun k ↦ by
      by_cases hk : primeFactorFinset k ⊆ F
      · have hnonneg : ∀ x : Nat.Primes → ℝ, 0 ≤ ∏ p ∈ F,
            ((p : ℝ) ^ (-s.re) * max (x p) 0) ^ (2 * primeExp p k) /
              ((primeExp p k).factorial : ℝ) := fun _ ↦
          Finset.prod_nonneg fun _ _ ↦ by positivity
        have hnorm_eq : (fun x ↦ ‖Φ k x‖) = fun x ↦ (‖u k‖ * ‖v k‖) *
            ∏ p ∈ F, ((p : ℝ) ^ (-s.re) * max (x p) 0) ^ (2 * primeExp p k) /
              ((primeExp p k).factorial : ℝ) := funext fun x ↦ by
          simp only [Φ, ite_eq_left hk, norm_mul, norm_star, Complex.norm_real,
            Real.norm_of_nonneg (hnonneg x)]
        rw [hnorm_eq, integral_const_mul, integral_cutoff_prod s.re F k, mul_one, ite_eq_left hk]
      · simp [Φ, hk]
  have hsum_norm : Summable (fun k : ℕ+ ↦ ∫ r, ‖Φ k r‖ ∂(chiMeasure s.re)) := by
    simp_rw [hΦ_norm]
    exact summable_lp_norm_mul.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      fun k ↦ by split_ifs <;> [exact le_rfl; positivity]
  rw [← integral_tsum_of_summable_integral_norm hΦ_int hsum_norm]
  refine tsum_congr fun k ↦ ?_
  by_cases hk : primeFactorFinset k ⊆ F
  · have hΦ_eq : Φ k = fun x ↦ (star (u k) * v k) *
        ((∏ p ∈ F, ((p : ℝ) ^ (-s.re) * max (x p) 0) ^ (2 * primeExp p k) /
          ((primeExp p k).factorial : ℝ) : ℝ) : ℂ) := funext fun x ↦ ite_eq_left hk
    have hint_real : (∫ x : Nat.Primes → ℝ, ((∏ p ∈ F, ((p : ℝ) ^ (-s.re) * max (x p) 0) ^
        (2 * primeExp p k) / ((primeExp p k).factorial : ℝ) : ℝ) : ℂ) ∂(chiMeasure s.re)) =
        ((∫ x : Nat.Primes → ℝ, ∏ p ∈ F, ((p : ℝ) ^ (-s.re) * max (x p) 0) ^
          (2 * primeExp p k) / ((primeExp p k).factorial : ℝ) ∂(chiMeasure s.re) : ℝ) : ℂ) :=
      _root_.integral_ofReal
    rw [hΦ_eq, integral_const_mul, hint_real, integral_cutoff_prod s.re F k, Complex.ofReal_one,
      mul_one, ite_eq_left hk]
  · simp [Φ, hk]

/-- Rigorous resolution of the identity: as the finite prime cutoff
$F \to \infty$, the regularized $d\vec{\chi} \otimes d\vec{\mu}$ outer-product integral converges
weakly to $\langle u | v\rangle$ for all $s \in \mathbb{C}$ and $u, v \in \ell^2(\mathbb{N}_+)$.
-/
theorem resolution_of_identity (s : ℂ) (u v : BosonFock) :
    Tendsto (fun F : Finset Nat.Primes ↦
      ∫ r, (cutoffWeight s.re F r : ℂ) *
        (∫ μ, ⟪u, cutoffPolarNcs s F r μ⟫_ℂ * ⟪cutoffPolarNcs s F r μ, v⟫_ℂ ∂torusMeasure)
        ∂(chiMeasure s.re)) atTop (𝓝 ⟪u, v⟫_ℂ) := by
  simp_rw [resolution_of_identity_finset]
  have hinner : ⟪u, v⟫_ℂ = ∑' k : ℕ+, star (u k) * v k := by
    rw [lp.inner_eq_tsum]; exact tsum_congr fun k ↦ by rw [RCLike.inner_apply, starRingEnd_apply,
      mul_comm]
  rw [hinner]
  refine tendsto_tsum_of_dominated_convergence (bound := fun k : ℕ+ ↦ ‖u k‖ * ‖v k‖)
    summable_lp_norm_mul (fun k ↦ ?_) (Eventually.of_forall fun F k ↦ ?_)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (primeFactorFinset k)] with F hF
    rw [ite_eq_left hF]
  · split_ifs
    · rw [norm_mul, norm_star]
    · rw [norm_zero]; positivity

/-- Complex-coordinate form of the resolution of the identity. -/
theorem resolution_of_identity_z (s : ℂ) (u v : BosonFock) :
    Tendsto (fun F : Finset Nat.Primes ↦
      ∫ r, (cutoffWeight s.re F r : ℂ) *
        (∫ μ, ⟪u, cutoffGenNcs s F (polarPrimeSeq (fun p ↦ max (r p) 0) μ)⟫_ℂ *
          ⟪cutoffGenNcs s F (polarPrimeSeq (fun p ↦ max (r p) 0) μ), v⟫_ℂ ∂torusMeasure)
        ∂(chiMeasure s.re)) atTop (𝓝 ⟪u, v⟫_ℂ) := by
  have heq : (fun F : Finset Nat.Primes ↦
      ∫ r, (cutoffWeight s.re F r : ℂ) *
        (∫ μ, ⟪u, cutoffGenNcs s F (polarPrimeSeq (fun p ↦ max (r p) 0) μ)⟫_ℂ *
          ⟪cutoffGenNcs s F (polarPrimeSeq (fun p ↦ max (r p) 0) μ), v⟫_ℂ ∂torusMeasure)
        ∂(chiMeasure s.re)) =
      fun F : Finset Nat.Primes ↦
        ∫ r, (cutoffWeight s.re F r : ℂ) *
          (∫ μ, ⟪u, cutoffPolarNcs s F r μ⟫_ℂ * ⟪cutoffPolarNcs s F r μ, v⟫_ℂ ∂torusMeasure)
          ∂(chiMeasure s.re) := by
    ext F; congr 1 with r; congr 2; congr 1 with μ
    have hst : cutoffGenNcs s F (polarPrimeSeq (fun p ↦ max (r p) 0) μ) =
        cutoffPolarNcs s F r μ := by
      rw [cutoffGenNcs, cutoffPolarNcs, polarNcs_def]; congr 1
      ext p; rw [cutoffComplexSeq, polarPrimeSeq_apply, polarPrimeSeq_apply, cutoffRadius_apply]
      split_ifs with hp
      · rfl
      · simp
    rw [hst]
  rw [heq]; exact resolution_of_identity s u v

/-- Global diagonal Tonelli/Parseval identity: the non-negative `ENNReal` energy integral converges
to `ENNReal.ofReal (‖u‖ ^ 2)` as $F \to \infty$. -/
theorem tendsto_lintegral_cutoffPolarNcs_norm_sq (s : ℂ) (u : BosonFock) :
    Tendsto (fun F : Finset Nat.Primes ↦
      ∫⁻ r, ENNReal.ofReal (cutoffWeight s.re F r *
        ∫ μ, ‖⟪cutoffPolarNcs s F r μ, u⟫_ℂ‖ ^ 2 ∂torusMeasure) ∂(chiMeasure s.re))
      atTop (𝓝 (ENNReal.ofReal (‖u‖ ^ 2))) := by
  have hnorm : ⟪u, u⟫_ℂ = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have hre := (Complex.continuous_re.tendsto _).comp (resolution_of_identity s u u)
  dsimp only [Function.comp_def] at hre
  rw [hnorm, Complex.ofReal_re] at hre
  have hre_eq : (fun F : Finset Nat.Primes ↦
      (∫ r, (cutoffWeight s.re F r : ℂ) *
        (∫ μ, ⟪u, cutoffPolarNcs s F r μ⟫_ℂ * ⟪cutoffPolarNcs s F r μ, u⟫_ℂ ∂torusMeasure)
        ∂(chiMeasure s.re)).re) =
      fun F : Finset Nat.Primes ↦
        ∑' k : ℕ+, if primeFactorFinset k ⊆ F then ‖u k‖ ^ 2 else 0 := by
    ext F; rw [resolution_of_identity_finset]
    have hsum_sq : Summable (fun k : ℕ+ ↦ if primeFactorFinset k ⊆ F then ‖u k‖ ^ 2 else 0) :=
      (summable_lp_norm_sq u).of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
        fun k ↦ by split_ifs <;> [exact le_rfl; positivity]
    have hsum_c : Summable (fun k : ℕ+ ↦
        if primeFactorFinset k ⊆ F then star (u k) * u k else 0) :=
      Summable.of_norm_bounded hsum_sq fun k ↦ by
        split_ifs
        · rw [norm_mul, norm_star, sq]
        · rw [norm_zero]
    rw [Complex.re_tsum hsum_c]; refine tsum_congr fun k ↦ ?_
    split_ifs
    · have hk : star (u k) * u k = ((‖u k‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hk, Complex.ofReal_re]
    · simp
  have hlin_eq : ∀ F : Finset Nat.Primes,
      (∫⁻ r, ENNReal.ofReal (cutoffWeight s.re F r *
        ∫ μ, ‖⟪cutoffPolarNcs s F r μ, u⟫_ℂ‖ ^ 2 ∂torusMeasure) ∂(chiMeasure s.re)) =
      ENNReal.ofReal (∑' k : ℕ+, if primeFactorFinset k ⊆ F then ‖u k‖ ^ 2 else 0) := fun F ↦ by
    let g : ℕ+ → (Nat.Primes → ℝ) → ℝ := fun k r ↦
      if primeFactorFinset k ⊆ F then
        ‖u k‖ ^ 2 * ∏ p ∈ F, ((p : ℝ) ^ (-s.re) * max (r p) 0) ^ (2 * primeExp p k) /
          ((primeExp p k).factorial : ℝ)
      else 0
    have hg_nonneg : ∀ k r, 0 ≤ g k r := fun k r ↦ by
      dsimp only [g]; split_ifs
      · exact mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ ↦ by positivity)
      · exact le_rfl
    have hg_meas : ∀ k, Measurable (fun r ↦ ENNReal.ofReal (g k r)) := fun k ↦ by
      dsimp only [g]; split_ifs
      · refine Measurable.ennreal_ofReal (Measurable.const_mul ?_ _)
        exact Finset.measurable_prod F fun p _ ↦
          ((measurable_const.mul
            ((measurable_pi_apply p).max measurable_const)).pow_const _).div_const _
      · exact measurable_const
    have hsum_g : ∀ r : Nat.Primes → ℝ, Summable (fun k : ℕ+ ↦ g k r) := fun r ↦ by
      have hsum_uw : Summable (fun k : ℕ+ ↦ ‖u k‖ ^ 2 * ‖cutoffPolarNcs s F r 0 k‖ ^ 2) :=
        (summable_lp_norm_sq u).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ by
          have hk := lp.norm_apply_le_norm (by simp : (2 : ℝ≥0∞) ≠ 0)
            (cutoffPolarNcs s F r 0) k
          have hnw : ‖cutoffPolarNcs s F r 0‖ = 1 := by
            rw [cutoffPolarNcs, polarNcs_def]
            exact norm_genNcs ((isPrimeWeightedL2_polarPrimeSeq_iff s.re (cutoffRadius F r) 0).mpr
              (summable_cutoffRadius s.re F r))
          have hc1 : ‖cutoffPolarNcs s F r 0 k‖ ≤ 1 := by simpa [hnw] using hk
          have hc2 : ‖cutoffPolarNcs s F r 0 k‖ ^ 2 ≤ 1 := by
            nlinarith [norm_nonneg (cutoffPolarNcs s F r 0 k)]
          calc ‖u k‖ ^ 2 * ‖cutoffPolarNcs s F r 0 k‖ ^ 2 ≤ ‖u k‖ ^ 2 * 1 := by gcongr
            _ = ‖u k‖ ^ 2 := mul_one _
      refine (hsum_uw.mul_left (cutoffWeight s.re F r)).congr fun k ↦ ?_
      have hle := norm_sq_cutoffPolarNcs_apply s F r k
      dsimp only [g]
      rw [show cutoffWeight s.re F r * (‖u k‖ ^ 2 * ‖cutoffPolarNcs s F r 0 k‖ ^ 2) =
          ‖u k‖ ^ 2 * (cutoffWeight s.re F r * ‖cutoffPolarNcs s F r 0 k‖ ^ 2) by ring, hle]
      split_ifs with hk <;> ring
    have hfun : ∀ r : Nat.Primes → ℝ,
        cutoffWeight s.re F r * ∫ μ, ‖⟪cutoffPolarNcs s F r μ, u⟫_ℂ‖ ^ 2 ∂torusMeasure =
          ∑' k : ℕ+, g k r := fun r ↦ by
      have hinner_eq : ∀ μ, ⟪u, cutoffPolarNcs s F r μ⟫_ℂ * ⟪cutoffPolarNcs s F r μ, u⟫_ℂ =
          ((‖⟪cutoffPolarNcs s F r μ, u⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := fun μ ↦ by
        calc ⟪u, cutoffPolarNcs s F r μ⟫_ℂ * ⟪cutoffPolarNcs s F r μ, u⟫_ℂ
            = star ⟪cutoffPolarNcs s F r μ, u⟫_ℂ * ⟪cutoffPolarNcs s F r μ, u⟫_ℂ := by
                rw [← inner_conj_symm u (cutoffPolarNcs s F r μ), starRingEnd_apply]
          _ = ((‖⟪cutoffPolarNcs s F r μ, u⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
                rw [← starRingEnd_apply, Complex.conj_mul']; push_cast; rfl
      have hint_real :
          (∫ μ, ((‖⟪cutoffPolarNcs s F r μ, u⟫_ℂ‖ ^ 2 : ℝ) : ℂ) ∂torusMeasure) =
            ((∫ μ, ‖⟪cutoffPolarNcs s F r μ, u⟫_ℂ‖ ^ 2 ∂torusMeasure : ℝ) : ℂ) :=
        _root_.integral_ofReal
      have hc := congrArg Complex.re (integral_torusMeasure_cutoffPolarNcs s F r u u)
      simp_rw [hinner_eq] at hc
      rw [hint_real, ← Complex.ofReal_mul, Complex.ofReal_re] at hc
      have hsum_c : Summable (fun k : ℕ+ ↦ if primeFactorFinset k ⊆ F then
          star (u k) * u k * ((∏ p ∈ F, ((p : ℝ) ^ (-s.re) * max (r p) 0) ^ (2 * primeExp p k) /
            ((primeExp p k).factorial : ℝ) : ℝ) : ℂ) else 0) :=
        Summable.of_norm_bounded (hsum_g r) fun k ↦ by
          dsimp only [g]; split_ifs with hk
          · have hst : star (u k) * u k = ((‖u k‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            rw [hst, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg]
            exact mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ ↦ by positivity)
          · simp
      rw [hc, Complex.re_tsum hsum_c]
      refine tsum_congr fun k ↦ ?_
      dsimp only [g]; split_ifs with hk
      · have hst : star (u k) * u k = ((‖u k‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [hst, ← Complex.ofReal_mul, Complex.ofReal_re]
      · simp
    have hsum_sq : Summable (fun k : ℕ+ ↦ if primeFactorFinset k ⊆ F then ‖u k‖ ^ 2 else 0) :=
      (summable_lp_norm_sq u).of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
        fun k ↦ by split_ifs <;> [exact le_rfl; positivity]
    calc (∫⁻ r, ENNReal.ofReal (cutoffWeight s.re F r *
            ∫ μ, ‖⟪cutoffPolarNcs s F r μ, u⟫_ℂ‖ ^ 2 ∂torusMeasure) ∂(chiMeasure s.re))
        = ∫⁻ r, ∑' k : ℕ+, ENNReal.ofReal (g k r) ∂(chiMeasure s.re) := by
            refine lintegral_congr fun r ↦ ?_
            rw [hfun r, ENNReal.ofReal_tsum_of_nonneg (fun k ↦ hg_nonneg k r) (hsum_g r)]
      _ = ∑' k : ℕ+, ∫⁻ r, ENNReal.ofReal (g k r) ∂(chiMeasure s.re) :=
            lintegral_tsum fun k ↦ (hg_meas k).aemeasurable
      _ = ∑' k : ℕ+, ENNReal.ofReal (if primeFactorFinset k ⊆ F then ‖u k‖ ^ 2 else 0) := by
            refine tsum_congr fun k ↦ ?_
            by_cases hk : primeFactorFinset k ⊆ F
            · have hg_eq : g k = fun r ↦ ‖u k‖ ^ 2 *
                  ∏ p ∈ F, ((p : ℝ) ^ (-s.re) * max (r p) 0) ^ (2 * primeExp p k) /
                    ((primeExp p k).factorial : ℝ) := funext fun r ↦ ite_eq_left hk
              rw [hg_eq, ← ofReal_integral_eq_lintegral_ofReal
                ((integrable_cutoff_prod s.re F k).const_mul (‖u k‖ ^ 2))
                (Eventually.of_forall fun r ↦ mul_nonneg (sq_nonneg _)
                  (Finset.prod_nonneg fun _ _ ↦ by positivity)),
                integral_const_mul, integral_cutoff_prod s.re F k, mul_one, ite_eq_left hk]
            · have hg_eq : g k = fun _ ↦ 0 := funext fun r ↦ ite_eq_right hk
              rw [hg_eq, ite_eq_right hk]; simp
      _ = ENNReal.ofReal (∑' k : ℕ+, if primeFactorFinset k ⊆ F then ‖u k‖ ^ 2 else 0) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by split_ifs <;> positivity) hsum_sq).symm
  rw [hre_eq] at hre
  simpa only [Function.comp_def, hlin_eq] using
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp hre

/-! ### Overcompleteness of generalized NCS (`dense_span_polarNcs_pos`, `dense_span_genNcs`) -/

/-- Overcompleteness of polar generalized NCS with strictly positive `r` and summable weights:
for every $s \in \mathbb{C}$, the closed linear span is all of `BosonFock`. -/
theorem dense_span_polarNcs_pos (s : ℂ) :
    (Submodule.span ℂ {v : BosonFock | ∃ (r : Nat.Primes → ℝ) (μ : PrimeTorus),
      (∀ p, 0 < r p) ∧ Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-2 * s.re) * r p ^ 2) ∧
        v = polarNcs s r μ}).topologicalClosure = ⊤ := by
  let S := Submodule.span ℂ {v : BosonFock | ∃ (r : Nat.Primes → ℝ) (μ : PrimeTorus),
    (∀ p, 0 < r p) ∧ Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-2 * s.re) * r p ^ 2) ∧
      v = polarNcs s r μ}
  rw [← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
  intro v hv
  let r₀ : Nat.Primes → ℝ := fun p ↦ (p : ℝ) ^ (s.re - 1)
  have hr₀_pos : ∀ p, 0 < r₀ p := fun p ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr p.prop.pos) _
  have hr₀_sum : Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-2 * s.re) * r₀ p ^ 2) := by
    refine (Real.summable_prime_rpow_neg_iff.mpr (by norm_num : (1 : ℝ) < 2)).congr fun p ↦ ?_
    have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr p.prop.pos
    dsimp [r₀]; rw [← Real.rpow_natCast ((p : ℝ) ^ (s.re - 1)) 2, ← Real.rpow_mul hp.le,
      ← Real.rpow_add hp]; congr 1; ring
  have hperp : ∀ μ : PrimeTorus, ⟪polarNcs s r₀ μ, v⟫_ℂ = 0 := fun μ ↦
    (S.topologicalClosure.mem_orthogonal v).mp hv _
      (Submodule.le_topologicalClosure S (Submodule.subset_span ⟨r₀, μ, hr₀_pos, hr₀_sum, rfl⟩))
  let w : BosonFock := polarNcs s r₀ 0
  have hw_eq : ∀ μ k, polarNcs s r₀ μ k = w k * torusChar (pnatToQPos k) μ := fun μ k ↦ by
    rw [polarNcs_apply hr₀_sum k]
    simp only [w, polarNcs_apply hr₀_sum k, torusChar_eval_zero, mul_one]
  have hv0 : ∀ k : ℕ+, v k = 0 := fun k ↦ by
    have hint0 : ∫ μ, torusChar (pnatToQPos k) μ * ⟪polarNcs s r₀ μ, v⟫_ℂ ∂torusMeasure = 0 := by
      simp [hperp]
    have hseries : ∀ μ : PrimeTorus, torusChar (pnatToQPos k) μ * ⟪polarNcs s r₀ μ, v⟫_ℂ =
        ∑' j : ℕ+, (v j * star (w j)) * torusChar (pnatToQPos k * (pnatToQPos j)⁻¹) μ := fun μ ↦ by
      rw [lp.inner_eq_tsum, ← tsum_mul_left]; refine tsum_congr fun j ↦ ?_
      rw [RCLike.inner_apply, starRingEnd_apply, hw_eq μ j, star_mul, ← ContinuousMap.star_apply,
        ← torusChar_inv, torusChar_mul, ContinuousMap.mul_apply]; ring
    have hsum_j : Summable (fun j : ℕ+ ↦ ‖v j * star (w j)‖) :=
      summable_lp_norm_mul.congr fun j ↦ by rw [norm_mul, norm_star]
    have hj_int : ∀ j : ℕ+, Integrable (fun μ ↦
        (v j * star (w j)) * torusChar (pnatToQPos k * (pnatToQPos j)⁻¹) μ) torusMeasure :=
      fun j ↦ Continuous.integrable_of_hasCompactSupport
        (continuous_const.mul (torusChar (pnatToQPos k * (pnatToQPos j)⁻¹)).continuous)
        (HasCompactSupport.of_compactSpace _)
    have hj_norm : Summable (fun j : ℕ+ ↦ ∫ μ,
        ‖(v j * star (w j)) * torusChar (pnatToQPos k * (pnatToQPos j)⁻¹) μ‖ ∂torusMeasure) := by
      refine hsum_j.congr fun j ↦ ?_
      have hconst : (fun μ ↦
          ‖(v j * star (w j)) * torusChar (pnatToQPos k * (pnatToQPos j)⁻¹) μ‖) =
          fun _ ↦ ‖v j * star (w j)‖ := funext fun μ ↦ by
        rw [norm_mul, norm_torusChar_apply, mul_one]
      rw [hconst, integral_const, smul_eq_mul]; simp
    rw [integral_congr_ae (Eventually.of_forall hseries),
      ← integral_tsum_of_summable_integral_norm hj_int hj_norm] at hint0
    have htsum : (∑' j : ℕ+, ∫ μ,
        (v j * star (w j)) * torusChar (pnatToQPos k * (pnatToQPos j)⁻¹) μ ∂torusMeasure) =
        v k * star (w k) := by
      rw [tsum_eq_single k fun j hj ↦ ?_]
      · rw [integral_const_mul, mul_inv_cancel, integral_torusChar, ite_eq_left rfl, mul_one]
      · have hne : pnatToQPos k * (pnatToQPos j)⁻¹ ≠ 1 := fun h1 ↦
          hj (pnatToQPos_injective (mul_inv_eq_one.mp h1)).symm
        rw [integral_const_mul, integral_torusChar, ite_eq_right hne, mul_zero]
    rw [htsum] at hint0
    have hwk_ne : star (w k) ≠ 0 := by
      rw [star_ne_zero]; dsimp only [w]
      rw [polarNcs_apply hr₀_sum k, torusChar_eval_zero, mul_one]
      refine mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
        (div_ne_zero (Complex.cpow_ne_zero_iff.mpr
          (Or.inl (Nat.cast_ne_zero.mpr k.ne_zero)))
          (Complex.ofReal_ne_zero.mpr (factWeight_ne_zero k)))) ?_
      rw [Complex.ofReal_ne_zero, pnatRealPrimeProd_def]
      exact Finset.prod_ne_zero_iff.mpr fun p _ ↦ pow_ne_zero _ (hr₀_pos p).ne'
    exact (mul_eq_zero.mp hint0).resolve_right hwk_ne
  exact (Submodule.mem_bot ℂ).mpr (lp.ext (funext hv0))

/-- Overcompleteness of `genNcs s z` (`IsPrimeWeightedL2 s.re z`, `∀ p, z p ≠ 0`) for every
$s \in \mathbb{C}$. -/
theorem dense_span_genNcs (s : ℂ) :
    (Submodule.span ℂ {v : BosonFock | ∃ z : Nat.Primes → ℂ,
      (∀ p, z p ≠ 0) ∧ IsPrimeWeightedL2 s.re z ∧ v = genNcs s z}).topologicalClosure = ⊤ := by
  refine top_unique ((dense_span_polarNcs_pos s).symm.trans_le (Submodule.topologicalClosure_mono
    (Submodule.span_mono ?_)))
  rintro v ⟨r, μ, hrpos, hrsum, rfl⟩
  refine ⟨polarPrimeSeq r μ, fun p ↦ ?_,
    (isPrimeWeightedL2_polarPrimeSeq_iff s.re r μ).mpr hrsum, polarNcs_def s r μ⟩
  rw [polarPrimeSeq_apply]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (hrpos p).ne') (by
    intro h0; have := congrArg norm h0; rw [norm_torusChar_apply, norm_zero] at this
    exact one_ne_zero this)

/-! ### Remark 2: Impossibility of a half-plane resolution measure for $|s\rangle$ -/

/-- Remark 2 (lines 951--953): no Borel measure `ν` supported on $\{s \in \mathbb{C} :
\mathrm{Re}(s) > 1/2\}$ can furnish a diagonal resolution of identity for $|s\rangle$, because
$\int (2^{-2\sigma} - 3^{-2\sigma}) e^{-P_1(2\sigma)} d\nu > 0$ whenever $\nu \ne 0$. -/
theorem remark2_no_halfplane_measure_ncs (ν : Measure ℂ)
    (hsupp : ∀ᵐ s ∂ν, 1 / 2 < s.re) :
    ¬ (Integrable (fun s ↦ ‖⟪ket (2 : ℕ+), ncs s⟫_ℂ‖ ^ 2) ν ∧
        Integrable (fun s ↦ ‖⟪ket (3 : ℕ+), ncs s⟫_ℂ‖ ^ 2) ν ∧
        ∫ s, ‖⟪ket (2 : ℕ+), ncs s⟫_ℂ‖ ^ 2 ∂ν = 1 ∧
        ∫ s, ‖⟪ket (3 : ℕ+), ncs s⟫_ℂ‖ ^ 2 ∂ν = 1) := by
  rintro ⟨hi2, hi3, h2, h3⟩
  have hne0 : ν ≠ 0 := by
    intro h0; subst h0; simp at h2
  have hformula : ∀ (p : ℕ+), p.1.Prime → ∀ s : ℂ, 1 / 2 < s.re →
      ‖⟪ket p, ncs s⟫_ℂ‖ ^ 2 = Real.exp (-Real.primeZeta (2 * s.re)) * (p : ℝ) ^ (-2 * s.re) := by
    intro p hp s hs
    have hinner : ⟪ket p, ncs s⟫_ℂ = ncs s p := by
      rw [lp.inner_eq_tsum, tsum_eq_single p fun j hj ↦ by
        rw [RCLike.inner_apply, ket_apply, ite_eq_right hj, map_zero, mul_zero]]
      rw [RCLike.inner_apply, ket_apply, ite_eq_left rfl, map_one, mul_one]
    let q : Nat.Primes := ⟨p, hp⟩
    have hq : (q : ℕ+) = p := Subtype.ext rfl
    have hfw : factWeight p = 1 := by
      rw [← hq, ← pow_one (q : ℕ+), factWeight_prime_pow, Nat.factorial_one, Nat.cast_one,
        Real.sqrt_one]
    have hp_pos : 0 < (p : ℝ) := Nat.cast_pos.mpr p.pos
    rw [hinner, ncs_apply hs p, hfw, Complex.ofReal_one, div_one, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, Complex.neg_re, mul_pow,
      ← Real.exp_nat_mul, ← Real.rpow_natCast ((p : ℝ) ^ (-s.re)) 2, ← Real.rpow_mul hp_pos.le]
    congr 1; · congr 1; ring
    · congr 1; ring
  let d : ℂ → ℝ := fun s ↦ ‖⟪ket (2 : ℕ+), ncs s⟫_ℂ‖ ^ 2 - ‖⟪ket (3 : ℕ+), ncs s⟫_ℂ‖ ^ 2
  have hpos_ae : ∀ᵐ s ∂ν, 0 < d s := by
    filter_upwards [hsupp] with s hs
    dsimp only [d]
    rw [hformula 2 Nat.prime_two s hs, hformula 3 Nat.prime_three s hs, ← mul_sub]
    refine mul_pos (Real.exp_pos _) (sub_pos.mpr ?_)
    have hneg : -2 * s.re < 0 := by linarith
    exact Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num : (2 : ℝ) < 3) hneg
  have hzero : ∫ s, d s ∂ν = 0 := by
    dsimp only [d]; rw [integral_sub hi2 hi3, h2, h3, sub_self]
  have hpos_int : 0 < ∫ s, d s ∂ν := by
    rw [integral_pos_iff_support_of_nonneg_ae (hpos_ae.mono fun _ h ↦ h.le) (hi2.sub hi3)]
    have hnull : ν (Function.support d)ᶜ = 0 :=
      ae_iff.mp (hpos_ae.mono fun s hs ↦ hs.ne')
    rw [pos_iff_ne_zero]
    intro hsup0
    have huniv : ν Set.univ = 0 := by
      rw [← Set.union_compl_self (Function.support d)]
      exact measure_union_null hsup0 hnull
    exact hne0 (Measure.measure_univ_eq_zero.mp huniv)
  linarith

/-- Remark 2 without the normalization factor (`ncsUnnorm`): even with an arbitrary positive weight
absorbed into `ν` on $\{s \in \mathbb{C} : \mathrm{Re}(s) > 1/2\}$, no measure `ν` integrates both
$2^{-2\sigma}$ and $3^{-2\sigma}$ to $1$. -/
theorem remark2_no_halfplane_measure_ncsUnnorm (ν : Measure ℂ)
    (hsupp : ∀ᵐ s ∂ν, 1 / 2 < s.re) :
    ¬ (Integrable (fun s ↦ ‖⟪ket (2 : ℕ+), ncsUnnorm s⟫_ℂ‖ ^ 2) ν ∧
        Integrable (fun s ↦ ‖⟪ket (3 : ℕ+), ncsUnnorm s⟫_ℂ‖ ^ 2) ν ∧
        ∫ s, ‖⟪ket (2 : ℕ+), ncsUnnorm s⟫_ℂ‖ ^ 2 ∂ν = 1 ∧
        ∫ s, ‖⟪ket (3 : ℕ+), ncsUnnorm s⟫_ℂ‖ ^ 2 ∂ν = 1) := by
  rintro ⟨hi2, hi3, h2, h3⟩
  have hne0 : ν ≠ 0 := by
    intro h0; subst h0; simp at h2
  have hformula : ∀ (p : ℕ+), p.1.Prime → ∀ s : ℂ, 1 / 2 < s.re →
      ‖⟪ket p, ncsUnnorm s⟫_ℂ‖ ^ 2 = (p : ℝ) ^ (-2 * s.re) := by
    intro p hp s hs
    have hinner : ⟪ket p, ncsUnnorm s⟫_ℂ = ncsUnnorm s p := by
      rw [lp.inner_eq_tsum, tsum_eq_single p fun j hj ↦ by
        rw [RCLike.inner_apply, ket_apply, ite_eq_right hj, map_zero, mul_zero]]
      rw [RCLike.inner_apply, ket_apply, ite_eq_left rfl, map_one, mul_one]
    let q : Nat.Primes := ⟨p, hp⟩
    have hq : (q : ℕ+) = p := Subtype.ext rfl
    have hfw : factWeight p = 1 := by
      rw [← hq, ← pow_one (q : ℕ+), factWeight_prime_pow, Nat.factorial_one, Nat.cast_one,
        Real.sqrt_one]
    have hp_pos : 0 < (p : ℝ) := Nat.cast_pos.mpr p.pos
    rw [hinner, ncsUnnorm_apply hs p, hfw, Complex.ofReal_one, div_one,
      ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, Complex.neg_re,
      ← Real.rpow_natCast ((p : ℝ) ^ (-s.re)) 2, ← Real.rpow_mul hp_pos.le]
    congr 1; ring
  let d : ℂ → ℝ := fun s ↦ ‖⟪ket (2 : ℕ+), ncsUnnorm s⟫_ℂ‖ ^ 2 - ‖⟪ket (3 : ℕ+), ncsUnnorm s⟫_ℂ‖ ^ 2
  have hpos_ae : ∀ᵐ s ∂ν, 0 < d s := by
    filter_upwards [hsupp] with s hs
    dsimp only [d]
    rw [hformula 2 Nat.prime_two s hs, hformula 3 Nat.prime_three s hs, sub_pos]
    exact Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num : (2 : ℝ) < 3) (by linarith)
  have hzero : ∫ s, d s ∂ν = 0 := by
    dsimp only [d]; rw [integral_sub hi2 hi3, h2, h3, sub_self]
  have hpos_int : 0 < ∫ s, d s ∂ν := by
    rw [integral_pos_iff_support_of_nonneg_ae (hpos_ae.mono fun _ h ↦ h.le) (hi2.sub hi3)]
    have hnull : ν (Function.support d)ᶜ = 0 :=
      ae_iff.mp (hpos_ae.mono fun s hs ↦ hs.ne')
    rw [pos_iff_ne_zero]
    intro hsup0
    have huniv : ν Set.univ = 0 := by
      rw [← Set.union_compl_self (Function.support d)]
      exact measure_union_null hsup0 hnull
    exact hne0 (Measure.measure_univ_eq_zero.mp huniv)
  linarith

end Papers.arxiv_2412_05991

end
