module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bernard Akwei, Bobita Atkins, Rachel Bailey, Ashka Dalal, Natalie Dinin, Jonathan Kerby-White,
Tess McGuinness, Tonya Patricks, Luke Rogers, Genevieve Romanelli, Yiheng Su, Alexander Teplyaev,
"Convergence, optimization and stability of singular eigenmaps", arXiv:2406.19510v2 (2024-08-06),
https://arxiv.org/abs/2406.19510. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Probability.Density
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2406_19510.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Density

/-!
# One-Dimensional Central Limit Theorem for Empirical Difference Operators

Formalization of the shared empirical-difference-operator CLT infrastructure and the
one-dimensional central limit theorem (`\label{thm1}` and Remark, L1042–1150) of Akwei et al.,
*Convergence, optimization and stability of singular eigenmaps* (`arXiv:2406.19510v2`), isolated in
`namespace Papers.arxiv_2406_19510` and proved under standard Lean axioms.

## Main declarations

- **Shared CLT & change-of-variables helpers**: `integral_comp_withDensity`,
  `integral_comp_neg_eq`, `integral_change_var_add`, `hasLaw_const_mul_gaussianReal`,
  `empiricalDiffOp_tendstoInDistribution_of_dominating`.
- **One-dimensional empirical difference operator CLT** (`\label{thm1}`, L1042–1150):
  `integral_sq_empiricalDiffOp_sub_le_of_deriv_eq_zero`,
  `empiricalDiffOp_tendstoInDistribution_real`,
  `empiricalDiffOp_tendstoInDistribution_real_pointKernel`.

## Source correspondence

- `\label{thm1}` (L1042–1146): `integral_sq_empiricalDiffOp_sub_le_of_deriv_eq_zero` (L1068–1089
  quadratic decay when `f'(p) = 0`) and `empiricalDiffOp_tendstoInDistribution_real` (full CLT;
  generalizes `f ∈ W^{2,∞}(ℝ)` to differentiable `f` with bounded derivative).
- Remark (L1148–1150): `empiricalDiffOp_tendstoInDistribution_real_pointKernel`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2406_19510

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

/-! ### 1. Shared Analytic, Measure-Theoretic, and Lyapunov CLT Helpers -/

section SharedHelpers

private lemma abs_sub_pow_four_le (a b : ℝ) : |a - b| ^ 4 ≤ 8 * (|a| ^ 4 + |b| ^ 4) := by
  have h4 : ∀ x : ℝ, |x| ^ 4 = x ^ 4 := fun x ↦ by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
  rw [h4, h4, h4]; nlinarith [sq_nonneg ((a + b) ^ 2), sq_nonneg (a ^ 2 - b ^ 2)]

private lemma integral_sub_const_sq_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Integrable Y P)
    (hY2 : Integrable (fun ω ↦ Y ω ^ 2) P) :
    ∫ ω, (Y ω - ∫ ω', Y ω' ∂P) ^ 2 ∂P = (∫ ω, Y ω ^ 2 ∂P) - (∫ ω, Y ω ∂P) ^ 2 := by
  set μ : ℝ := ∫ ω', Y ω' ∂P
  have h_eq : (fun ω ↦ (Y ω - μ) ^ 2) = fun ω ↦ (Y ω ^ 2 - (2 * μ) * Y ω) + μ ^ 2 :=
    funext fun ω ↦ by ring
  have h1 : Integrable (fun ω ↦ Y ω ^ 2 - (2 * μ) * Y ω) P := hY2.sub (hY.const_mul (2 * μ))
  rw [h_eq, integral_add h1 (integrable_const _),
    integral_sub hY2 (hY.const_mul (2 * μ)), integral_const_mul, integral_const, probReal_univ,
    one_smul]
  ring

private lemma integral_sub_const_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Integrable Y P)
    (hY2 : Integrable (fun ω ↦ Y ω ^ 2) P) :
    ∫ ω, (Y ω - ∫ ω', Y ω' ∂P) ^ 2 ∂P ≤ ∫ ω, Y ω ^ 2 ∂P := by
  rw [integral_sub_const_sq_eq hY hY2]; linarith [sq_nonneg (∫ ω, Y ω ∂P)]

private lemma integrable_comp_withDensity {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {P : Measure Ω} {μ : Measure E} {X : Ω → E} {g φ : E → ℝ}
    (hg_meas : AEMeasurable g μ) (hg_nn : ∀ x, 0 ≤ g x)
    (hX : HasLaw X (μ.withDensity fun x ↦ ENNReal.ofReal (g x)) P) (hφ : Measurable φ) :
    Integrable (fun ω ↦ φ (X ω)) P ↔ Integrable (fun x ↦ g x * φ x) μ := by
  change Integrable (φ ∘ X) P ↔ _
  have h1 := (integrable_map_measure hφ.aestronglyMeasurable hX.aemeasurable).symm
  rw [h1, hX.map_eq,
    TauCeti.Probability.integrable_withDensity_ofReal_iff hg_meas (.of_forall hg_nn)]
  rfl

/-- Expectation of `φ ∘ X` for a random variable `X` with nonnegative density `g` with respect to
`μ`. -/
lemma integral_comp_withDensity {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {P : Measure Ω} {μ : Measure E} {X : Ω → E} {g φ : E → ℝ}
    (hg_meas : AEMeasurable g μ) (hg_nn : ∀ x, 0 ≤ g x)
    (hX : HasLaw X (μ.withDensity fun x ↦ ENNReal.ofReal (g x)) P) (hφ : Measurable φ) :
    ∫ ω, φ (X ω) ∂P = ∫ x, g x * φ x ∂μ := by
  change ∫ ω, (φ ∘ X) ω ∂P = _
  rw [hX.integral_comp hφ.aestronglyMeasurable,
    TauCeti.Probability.integral_withDensity_ofReal hg_meas (.of_forall hg_nn)]
  rfl

private lemma integrable_comp_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] (h : E → ℝ) :
    Integrable (fun t : E ↦ h (-t)) volume ↔ Integrable h volume := by
  simpa only [neg_one_smul] using
    integrable_comp_smul_iff (volume : Measure E) h (by norm_num : (-1 : ℝ) ≠ 0)

/-- Sign-reflection invariance of Lebesgue/Haar integration on a finite-dimensional real normed
space. -/
lemma integral_comp_neg_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] (h : E → ℝ) :
    ∫ t : E, h (-t) ∂volume = ∫ t : E, h t ∂volume := by
  have hneg := Measure.integral_comp_smul (μ := (volume : Measure E)) h (-1 : ℝ)
  simp only [neg_one_smul, abs_inv, abs_pow, abs_neg, abs_one, one_pow, inv_one, one_smul] at hneg
  exact hneg

private lemma integrable_change_var_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] (p : E) {ε : ℝ} (hε : 0 < ε) (h : E → E → ℝ) :
    Integrable (fun x : E ↦ h (ε⁻¹ • (p - x)) x) volume ↔
      Integrable (fun t : E ↦ h t (p - ε • t)) volume := by
  have h1 : Integrable (fun x : E ↦ h (ε⁻¹ • (p - x)) x) volume ↔
      Integrable (fun y : E ↦ h (ε⁻¹ • y) (p - y)) volume := by
    simpa only [sub_sub_cancel] using
      (integrable_comp_sub_left (μ := (volume : Measure E))
        (fun x : E ↦ h (ε⁻¹ • (p - x)) x) p).symm
  rw [h1]
  simpa only [inv_smul_smul₀ hε.ne'] using
    (integrable_comp_smul_iff (volume : Measure E) (fun y : E ↦ h (ε⁻¹ • y) (p - y)) hε.ne').symm

private lemma integral_change_var_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] (p : E) {ε : ℝ} (hε : 0 < ε) (h : E → E → ℝ) :
    ∫ x : E, h (ε⁻¹ • (p - x)) x ∂volume =
      ε ^ Module.finrank ℝ E * ∫ t : E, h t (p - ε • t) ∂volume := by
  have hsub : (∫ x : E, h (ε⁻¹ • (p - x)) x ∂volume) =
      ∫ y : E, h (ε⁻¹ • y) (p - y) ∂volume := by
    simpa only [sub_sub_cancel] using
      (integral_sub_left_eq_self (fun x : E ↦ h (ε⁻¹ • (p - x)) x) (volume : Measure E) p).symm
  rw [hsub]
  have hsmul := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure E))
    (fun y : E ↦ h (ε⁻¹ • y) (p - y)) ε (hR := hε.le)
  simp only [inv_smul_smul₀ hε.ne', smul_eq_mul] at hsmul
  rw [hsmul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hε.ne'), one_mul]

private lemma integrable_change_var_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] (p : E) {ε : ℝ} (hε : 0 < ε) (h : E → E → ℝ) :
    Integrable (fun x : E ↦ h (ε⁻¹ • (p - x)) x) volume ↔
      Integrable (fun t : E ↦ h (-t) (p + ε • t)) volume := by
  rw [integrable_change_var_sub p hε h]
  simpa only [smul_neg, sub_neg_eq_add] using
    (integrable_comp_neg (fun t : E ↦ h t (p - ε • t))).symm

/-- Affine change of variables `x = p + ε • t` for Lebesgue/Haar integrals on a finite-dimensional
real normed space. -/
lemma integral_change_var_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] (p : E) {ε : ℝ} (hε : 0 < ε) (h : E → E → ℝ) :
    ∫ x : E, h (ε⁻¹ • (p - x)) x ∂volume =
      ε ^ Module.finrank ℝ E * ∫ t : E, h (-t) (p + ε • t) ∂volume := by
  rw [integral_change_var_sub p hε h]
  congr 1
  simpa only [smul_neg, sub_neg_eq_add] using
    (integral_comp_neg_eq (fun t : E ↦ h t (p - ε • t))).symm

private lemma scaled_empiricalDiffOp_sub_eq_sum {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (P : Measure Ω) (d n : ℕ) (K : E → ℝ)
    (X : ℕ → Ω → E) {ε : ℝ} (hε : 0 < ε) (f : E → ℝ) (p : E) (ω : Ω) :
    √((n : ℝ) * ε ^ (d + 2)) *
        (empiricalDiffOp d K (fun j : Fin n ↦ X j) ε f p ω -
          meanEmpiricalDiffOp P d K (X 0) ε f p) =
      ∑ j ∈ Finset.range n,
        (√((n : ℝ) * ε ^ (d + 2)))⁻¹ *
          (K (ε⁻¹ • (p - X j ω)) * (f (X j ω) - f p) -
            ∫ ω', K (ε⁻¹ • (p - X 0 ω')) * (f (X 0 ω') - f p) ∂P) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hεp_pos : 0 < ε ^ (d + 2) := pow_pos hε _
    have hprod_pos : 0 < (n : ℝ) * ε ^ (d + 2) := mul_pos hn_pos hεp_pos
    have hsq : √((n : ℝ) * ε ^ (d + 2)) * ((n : ℝ) * ε ^ (d + 2))⁻¹ =
        (√((n : ℝ) * ε ^ (d + 2)))⁻¹ := by
      have hrt : √((n : ℝ) * ε ^ (d + 2)) ≠ 0 := (Real.sqrt_pos.mpr hprod_pos).ne'
      field_simp [hprod_pos.ne', hrt]; exact Real.sq_sqrt hprod_pos.le
    have hsq2 : √((n : ℝ) * ε ^ (d + 2)) * (ε ^ (d + 2))⁻¹ =
        (n : ℝ) * (√((n : ℝ) * ε ^ (d + 2)))⁻¹ := by
      have h1 : (ε ^ (d + 2))⁻¹ = (n : ℝ) * ((n : ℝ) * ε ^ (d + 2))⁻¹ := by
        field_simp [hn_pos.ne', hεp_pos.ne']
      rw [h1, ← mul_assoc, mul_comm (√((n : ℝ) * ε ^ (d + 2))) (n : ℝ), mul_assoc, hsq]
    rw [empiricalDiffOp_apply, meanEmpiricalDiffOp_apply, mul_sub, ← mul_assoc, ← mul_assoc,
      hsq, hsq2, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, Finset.sum_range, mul_sub, mul_assoc]
    ring

private lemma iIndepFun_range_restrict_comp {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {P : Measure Ω} {X : ℕ → Ω → E} (hX : iIndepFun X P) (n : ℕ)
    {φ : E → ℝ} (hφ : Measurable φ) :
    iIndepFun ((Finset.range n).restrict fun j ω ↦ φ (X j ω)) P := by
  have hcomp : iIndepFun (fun j ω ↦ φ (X j ω)) P := hX.comp (fun _ ↦ φ) (fun _ ↦ hφ)
  change iIndepFun (fun i : Finset.range n ↦ (fun j ω ↦ φ (X j ω)) (Subtype.val i)) P
  exact hcomp.precomp Subtype.val_injective

/-- Scaling a standard Gaussian random variable by `s : ℝ` produces law `gaussianReal 0 ⟨s^2, _⟩`.
-/
lemma hasLaw_const_mul_gaussianReal {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') (s : ℝ) :
    HasLaw (fun ω' ↦ s * Z ω') (gaussianReal 0 ⟨s ^ 2, sq_nonneg s⟩) P' := by
  have h := gaussianReal_const_mul hZ s
  rwa [mul_zero, mul_one] at h

private lemma tendsto_div_mul_atTop_zero {ε : ℕ → ℝ} {d : ℕ}
    (h : Tendsto (fun (n : ℕ) ↦ (n : ℝ) * ε n ^ d) atTop atTop) (c : ℝ) :
    Tendsto (fun (n : ℕ) ↦ c * ((n : ℝ) * ε n ^ d)⁻¹) atTop (𝓝 0) := by
  simpa only [Function.comp_def, mul_zero] using (tendsto_inv_atTop_zero.comp h).const_mul c

private lemma tendsto_inv_nat_atTop_zero :
    Tendsto (fun (n : ℕ) ↦ ((n : ℝ))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

/-- Shared Lyapunov CLT engine for empirical difference operators on any finite-dimensional real
normed space of positive dimension `d`, driven by a dominating radial/polynomial profile `ψ`. -/
lemma empiricalDiffOp_tendstoInDistribution_of_dominating {Ω Ω' E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {d : ℕ} (hfin : Module.finrank ℝ E = d)
    (hd : d ≠ 0) {X : ℕ → Ω → E} {Z : Ω' → ℝ} {g K f ψ : E → ℝ} {ε : ℕ → ℝ} {p : E}
    (hg_nn : ∀ x, 0 ≤ g x) (hg_cont : Continuous g) (hg_bdd : ∃ Mg, ∀ x, g x ≤ Mg)
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ j, HasLaw (X j) (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) P)
    (hK_meas : Measurable K) (hf_cont : Continuous f) (hf_diff : DifferentiableAt ℝ f p)
    (hε_pos : ∀ n, 0 < ε n) (hε_zero : Tendsto ε atTop (𝓝 0))
    (hnε : Tendsto (fun (n : ℕ) ↦ (n : ℝ) * ε n ^ d) atTop atTop)
    (hZ : HasLaw Z (gaussianReal 0 1) P')
    (hdom_all : ∀ n, ∃ c ≥ 0, ∀ t, |f (p + ε n • t) - f p| ≤ c * ψ t)
    (hdom_ev : ∃ C ≥ 0, ∀ᶠ n in atTop, ∀ t, |f (p + ε n • t) - f p| ≤ C * ε n * ψ t)
    (hK1 : Integrable (fun t : E ↦ |K (-t)| * ψ t) volume)
    (hK2 : Integrable (fun t : E ↦ |K (-t)| ^ 2 * ψ t ^ 2) volume)
    (hK4 : Integrable (fun t : E ↦ |K (-t)| ^ 4 * ψ t ^ 4) volume) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √((n : ℝ) * ε n ^ (d + 2)) *
        (empiricalDiffOp d K (fun j : Fin n ↦ X j) (ε n) f p ω -
          meanEmpiricalDiffOp P d K (X 0) (ε n) f p))
      atTop
      (fun ω' ↦ √(g p * ∫ t : E, K (-t) ^ 2 * (fderiv ℝ f p t) ^ 2) * Z ω')
      (fun _ ↦ P) P' := by
  obtain ⟨Mg, hMg_le⟩ := hg_bdd
  have hMg : 0 ≤ Mg := (hg_nn p).trans (hMg_le p)
  obtain ⟨C, hC_nn, hC_ev⟩ := hdom_ev
  let ν : Measure E := volume.withDensity fun x ↦ ENNReal.ofReal (g x)
  let φ : ℕ → E → ℝ := fun n x ↦ K ((ε n)⁻¹ • (p - x)) * (f x - f p)
  have hφ_meas : ∀ n, Measurable (φ n) := fun n ↦
    (hK_meas.comp ((continuous_const_smul (ε n)⁻¹).comp
      (continuous_const.sub continuous_id)).measurable).mul
      (hf_cont.measurable.sub measurable_const)
  have hφ_int : ∀ n, Integrable (φ n) ν := fun n ↦ by
    obtain ⟨c, hc_nn, hc⟩ := hdom_all n
    rw [TauCeti.Probability.integrable_withDensity_ofReal_iff hg_cont.measurable.aemeasurable
      (.of_forall hg_nn)]
    refine (integrable_change_var_add p (hε_pos n) (fun t x ↦ g x * (K t * (f x - f p)))).mpr ?_
    have hmeas : Measurable (fun t : E ↦ g (p + ε n • t) * (K (-t) * (f (p + ε n • t) - f p))) :=
      (hg_cont.comp (continuous_const.add (continuous_const_smul (ε n)))).measurable.mul
        ((hK_meas.comp measurable_neg).mul
          ((hf_cont.comp (continuous_const.add (continuous_const_smul (ε n)))).measurable.sub
            measurable_const))
    refine (hK1.const_mul (Mg * c)).mono' hmeas.aestronglyMeasurable (.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hg_nn _)]
    calc g (p + ε n • t) * (|K (-t)| * |f (p + ε n • t) - f p|)
        ≤ Mg * (|K (-t)| * (c * ψ t)) :=
          mul_le_mul (hMg_le _) (mul_le_mul_of_nonneg_left (hc t) (abs_nonneg _))
            (by positivity) hMg
      _ = Mg * c * (|K (-t)| * ψ t) := by ring
  have hφ4_int : ∀ n, Integrable (fun x : E ↦ |φ n x| ^ 4) ν := fun n ↦ by
    obtain ⟨c, hc_nn, hc⟩ := hdom_all n
    rw [TauCeti.Probability.integrable_withDensity_ofReal_iff hg_cont.measurable.aemeasurable
      (.of_forall hg_nn)]
    refine (integrable_change_var_add p (hε_pos n)
      (fun t x ↦ g x * |K t * (f x - f p)| ^ 4)).mpr ?_
    have hmeas : Measurable (fun t : E ↦
        g (p + ε n • t) * |K (-t) * (f (p + ε n • t) - f p)| ^ 4) :=
      (hg_cont.comp (continuous_const.add (continuous_const_smul (ε n)))).measurable.mul
        ((continuous_abs.measurable.comp ((hK_meas.comp measurable_neg).mul
          ((hf_cont.comp (continuous_const.add (continuous_const_smul (ε n)))).measurable.sub
            measurable_const))).pow_const 4)
    refine (hK4.const_mul (Mg * c ^ 4)).mono' hmeas.aestronglyMeasurable (.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hg_nn _) (by positivity)), abs_mul, mul_pow]
    have h4 : |f (p + ε n • t) - f p| ^ 4 ≤ c ^ 4 * ψ t ^ 4 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (hc t) 4
    calc g (p + ε n • t) * (|K (-t)| ^ 4 * |f (p + ε n • t) - f p| ^ 4)
        ≤ Mg * (|K (-t)| ^ 4 * (c ^ 4 * ψ t ^ 4)) :=
          mul_le_mul (hMg_le _) (mul_le_mul_of_nonneg_left h4 (by positivity)) (by positivity) hMg
      _ = Mg * c ^ 4 * (|K (-t)| ^ 4 * ψ t ^ 4) := by ring
  have h_int_law : ∀ {χ : E → ℝ}, Measurable χ → ∀ j,
      Integrable (fun ω ↦ χ (X j ω)) P ↔ Integrable χ ν := fun hχ j ↦ by
    have h1 := (integrable_map_measure hχ.aestronglyMeasurable (hX_law j).aemeasurable).symm
    rwa [(hX_law j).map_eq] at h1
  have h_eq_law : ∀ {χ : E → ℝ}, Measurable χ → ∀ j,
      ∫ ω, χ (X j ω) ∂P = ∫ x, χ x ∂ν := fun hχ j ↦ (hX_law j).integral_comp hχ.aestronglyMeasurable
  have hφ_P : ∀ n j, Integrable (fun ω ↦ φ n (X j ω)) P := fun n j ↦
    (h_int_law (hφ_meas n) j).mpr (hφ_int n)
  have hφ4_P : ∀ n j, Integrable (fun ω ↦ |φ n (X j ω)| ^ 4) P := fun n j ↦
    (h_int_law ((continuous_abs.measurable.comp (hφ_meas n)).pow_const 4) j).mpr (hφ4_int n)
  have hφ2_P : ∀ n j, Integrable (fun ω ↦ φ n (X j ω) ^ 2) P := fun n j ↦ by
    refine ((hφ4_P n j).add (integrable_const (1 : ℝ))).mono'
      (((hφ_meas n).comp_aemeasurable (hX_law j).aemeasurable).pow_const 2).aestronglyMeasurable
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
    have h1 : |φ n (X j ω)| ^ 4 = (φ n (X j ω) ^ 2) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs]
    rw [h1]; nlinarith [sq_nonneg (φ n (X j ω) ^ 2 - 1)]
  let μ_seq : ℕ → ℝ := fun n ↦ ∫ x, φ n x ∂ν
  have hmean_eq : ∀ n j, ∫ ω, φ n (X j ω) ∂P = μ_seq n := fun n j ↦ h_eq_law (hφ_meas n) j
  have h2nd_lim : Tendsto (fun (n : ℕ) ↦ (ε n ^ (d + 2))⁻¹ * ∫ x, φ n x ^ 2 ∂ν) atTop
      (𝓝 (g p * ∫ t : E, K (-t) ^ 2 * (fderiv ℝ f p t) ^ 2)) := by
    have heq : ∀ n, (ε n ^ (d + 2))⁻¹ * ∫ x, φ n x ^ 2 ∂ν =
        ∫ t : E, K (-t) ^ 2 * ((f (p + ε n • t) - f p) / ε n) ^ 2 * g (p + ε n • t) := fun n ↦ by
      rw [TauCeti.Probability.integral_withDensity_ofReal hg_cont.measurable.aemeasurable
        (.of_forall hg_nn)]
      have hchg := integral_change_var_add p (hε_pos n) (fun t x ↦ g x * (K t * (f x - f p)) ^ 2)
      rw [hfin] at hchg
      change (ε n ^ (d + 2))⁻¹ * ∫ x : E, g x * (K ((ε n)⁻¹ • (p - x)) * (f x - f p)) ^ 2 ∂volume
        = _
      rw [hchg, ← mul_assoc, ← integral_const_mul]
      congr 1; funext t; rw [pow_add]; field_simp [(hε_pos n).ne']
    simp_rw [heq]
    have hv_eq : g p * ∫ t : E, K (-t) ^ 2 * (fderiv ℝ f p t) ^ 2 =
        ∫ t : E, K (-t) ^ 2 * (fderiv ℝ f p t) ^ 2 * g p := by
      rw [← integral_const_mul]; congr 1; funext t; ring
    rw [hv_eq]
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hC_ev
    rw [← Filter.tendsto_add_atTop_iff_nat N₀]
    refine tendsto_integral_of_dominated_convergence (fun t ↦ Mg * C ^ 2 * (|K (-t)| ^ 2 * ψ t ^ 2))
      ?_ (hK2.const_mul _) ?_ ?_
    · intro n
      exact (((hK_meas.comp measurable_neg).pow_const 2).mul
        ((((hf_cont.comp (continuous_const.add (continuous_const_smul (ε (n + N₀))))).measurable.sub
          measurable_const).div_const _).pow_const 2)).mul
        (hg_cont.comp (continuous_const.add (continuous_const_smul (ε (n + N₀))))).measurable
        |>.aestronglyMeasurable
    · intro n; refine .of_forall fun t ↦ ?_
      have hεn := hε_pos (n + N₀)
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (hg_nn _))]
      have habs : |(f (p + ε (n + N₀) • t) - f p) / ε (n + N₀)| ≤ C * ψ t := by
        rw [abs_div, abs_of_pos hεn, div_le_iff₀ hεn]
        linarith [hN₀ (n + N₀) (Nat.le_add_left N₀ n) t]
      have hq : ((f (p + ε (n + N₀) • t) - f p) / ε (n + N₀)) ^ 2 ≤ C ^ 2 * ψ t ^ 2 := by
        rw [← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      calc K (-t) ^ 2 * ((f (p + ε (n + N₀) • t) - f p) / ε (n + N₀)) ^ 2 * g (p + ε (n + N₀) • t)
          ≤ K (-t) ^ 2 * (C ^ 2 * ψ t ^ 2) * Mg :=
            mul_le_mul (mul_le_mul_of_nonneg_left hq (sq_nonneg _)) (hMg_le _)
              (hg_nn _) (by positivity)
        _ = Mg * C ^ 2 * (|K (-t)| ^ 2 * ψ t ^ 2) := by rw [sq_abs]; ring
    · refine .of_forall fun t ↦ ?_
      have hγ : HasDerivAt (fun r : ℝ ↦ p + r • t) t 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const t).const_add p
      have hf_at : HasFDerivAt f (fderiv ℝ f p) (p + (0 : ℝ) • t) := by
        simpa only [zero_smul, add_zero] using hf_diff.hasFDerivAt
      have hcomp : HasDerivAt (fun r : ℝ ↦ f (p + r • t)) (fderiv ℝ f p t) 0 :=
        hf_at.comp_hasDerivAt 0 hγ
      have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hcomp
      have hε_ne : Tendsto (fun n ↦ ε (n + N₀)) atTop (𝓝[≠] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        exact ⟨(Filter.tendsto_add_atTop_iff_nat N₀).mpr hε_zero,
          .of_forall fun n ↦ (hε_pos (n + N₀)).ne'⟩
      have hquot : Tendsto (fun n ↦ (f (p + ε (n + N₀) • t) - f p) / ε (n + N₀)) atTop
          (𝓝 (fderiv ℝ f p t)) := by
        simpa only [Function.comp_def, zero_add, zero_smul, add_zero, smul_eq_mul,
          ← div_eq_inv_mul] using hslope.comp hε_ne
      have hg_arg : Tendsto (fun n ↦ p + ε (n + N₀) • t) atTop (𝓝 p) := by
        simpa only [zero_smul, add_zero] using (tendsto_const_nhds (x := p)).add
          (((Filter.tendsto_add_atTop_iff_nat N₀).mpr hε_zero).smul_const t)
      have hg_lim : Tendsto (fun n ↦ g (p + ε (n + N₀) • t)) atTop (𝓝 (g p)) :=
        (hg_cont.tendsto p).comp hg_arg
      exact ((hquot.pow 2).const_mul (K (-t) ^ 2)).mul hg_lim
  have hmean_sq_lim : Tendsto (fun (n : ℕ) ↦ (ε n ^ (d + 2))⁻¹ * μ_seq n ^ 2) atTop (𝓝 0) := by
    set I₁ : ℝ := ∫ t : E, |K (-t)| * ψ t
    have hdom : Tendsto (fun (n : ℕ) ↦ (Mg * C * I₁) ^ 2 * ε n ^ d) atTop (𝓝 0) := by
      have hεd : Tendsto (fun (n : ℕ) ↦ ε n ^ d) atTop (𝓝 0) := by
        simpa only [zero_pow hd] using hε_zero.pow d
      simpa only [mul_zero] using hεd.const_mul _
    refine squeeze_zero' (.of_forall fun n ↦ by have := hε_pos n; positivity) ?_ hdom
    filter_upwards [hC_ev] with n hn
    have hεn := hε_pos n
    have hμ : |μ_seq n| ≤ (Mg * C * I₁) * ε n ^ (d + 1) := by
      dsimp only [μ_seq]
      rw [TauCeti.Probability.integral_withDensity_ofReal hg_cont.measurable.aemeasurable
        (.of_forall hg_nn)]
      have hchg := integral_change_var_add p hεn (fun t x ↦ g x * (K t * (f x - f p)))
      rw [hfin] at hchg
      change |∫ x : E, g x * (K ((ε n)⁻¹ • (p - x)) * (f x - f p)) ∂volume| ≤ _
      rw [hchg, abs_mul, abs_of_pos (pow_pos hεn d)]
      have h_int_t : Integrable (fun t : E ↦ g (p + ε n • t) * (K (-t) * (f (p + ε n • t) - f p)))
          volume :=
        (integrable_change_var_add p hεn (fun t x ↦ g x * (K t * (f x - f p)))).mp
          ((TauCeti.Probability.integrable_withDensity_ofReal_iff
            hg_cont.measurable.aemeasurable (.of_forall hg_nn)).mp (hφ_int n))
      have hnorm : |∫ t : E, g (p + ε n • t) * (K (-t) * (f (p + ε n • t) - f p)) ∂volume| ≤
          ∫ t : E, (Mg * (C * ε n)) * (|K (-t)| * ψ t) ∂volume :=
        calc |∫ t : E, g (p + ε n • t) * (K (-t) * (f (p + ε n • t) - f p)) ∂volume|
            = ‖∫ t : E, g (p + ε n • t) * (K (-t) * (f (p + ε n • t) - f p)) ∂volume‖ :=
              (Real.norm_eq_abs _).symm
          _ ≤ ∫ t : E, ‖g (p + ε n • t) * (K (-t) * (f (p + ε n • t) - f p))‖ ∂volume :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ t : E, (Mg * (C * ε n)) * (|K (-t)| * ψ t) ∂volume :=
              integral_mono h_int_t.norm (hK1.const_mul _) fun t ↦ by
                rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hg_nn _)]
                calc g (p + ε n • t) * (|K (-t)| * |f (p + ε n • t) - f p|)
                    ≤ Mg * (|K (-t)| * (C * ε n * ψ t)) :=
                      mul_le_mul (hMg_le _)
                        (mul_le_mul_of_nonneg_left (hn t) (abs_nonneg _)) (by positivity) hMg
                  _ = (Mg * (C * ε n)) * (|K (-t)| * ψ t) := by ring
      calc ε n ^ d * |∫ t : E, g (p + ε n • t) * (K (-t) * (f (p + ε n • t) - f p)) ∂volume|
          ≤ ε n ^ d * ∫ t : E, (Mg * (C * ε n)) * (|K (-t)| * ψ t) ∂volume :=
            mul_le_mul_of_nonneg_left hnorm (by positivity)
        _ = (Mg * C * I₁) * ε n ^ (d + 1) := by
            rw [integral_const_mul, pow_succ]; dsimp only [I₁]; ring
    have hsq : μ_seq n ^ 2 ≤ ((Mg * C * I₁) * ε n ^ (d + 1)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hμ 2
    calc (ε n ^ (d + 2))⁻¹ * μ_seq n ^ 2
        ≤ (ε n ^ (d + 2))⁻¹ * ((Mg * C * I₁) * ε n ^ (d + 1)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (Mg * C * I₁) ^ 2 * ε n ^ d := by
          rw [mul_pow, ← pow_mul, show (d + 1) * 2 = d + (d + 2) by omega, pow_add]
          field_simp [hεn.ne']; ring
  have h4_lim : Tendsto (fun (n : ℕ) ↦ ((n : ℝ) * ε n ^ (2 * d + 4))⁻¹ *
      ∫ x, |φ n x| ^ 4 ∂ν) atTop (𝓝 0) := by
    set I₄ : ℝ := ∫ t : E, |K (-t)| ^ 4 * ψ t ^ 4
    refine squeeze_zero' (.of_forall fun n ↦ by
        have := hε_pos n; exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity))
      ?_ (tendsto_div_mul_atTop_zero hnε (Mg * C ^ 4 * I₄))
    filter_upwards [eventually_ge_atTop 1, hC_ev] with n hn1 hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    have hεn := hε_pos n
    have h4 : ∫ x, |φ n x| ^ 4 ∂ν ≤ (Mg * C ^ 4 * I₄) * ε n ^ (d + 4) := by
      rw [TauCeti.Probability.integral_withDensity_ofReal hg_cont.measurable.aemeasurable
        (.of_forall hg_nn)]
      have hchg := integral_change_var_add p hεn (fun t x ↦ g x * |K t * (f x - f p)| ^ 4)
      rw [hfin] at hchg
      change ∫ x : E, g x * |K ((ε n)⁻¹ • (p - x)) * (f x - f p)| ^ 4 ∂volume ≤ _
      rw [hchg]
      have h_int_t : Integrable (fun t : E ↦
          g (p + ε n • t) * |K (-t) * (f (p + ε n • t) - f p)| ^ 4) volume :=
        (integrable_change_var_add p hεn (fun t x ↦ g x * |K t * (f x - f p)| ^ 4)).mp
          ((TauCeti.Probability.integrable_withDensity_ofReal_iff
            hg_cont.measurable.aemeasurable (.of_forall hg_nn)).mp (hφ4_int n))
      have hmono : ∫ t : E, g (p + ε n • t) * |K (-t) * (f (p + ε n • t) - f p)| ^ 4 ∂volume ≤
          ∫ t : E, (Mg * C ^ 4 * ε n ^ 4) * (|K (-t)| ^ 4 * ψ t ^ 4) ∂volume :=
        integral_mono h_int_t (hK4.const_mul _) fun t ↦ by
          rw [abs_mul, mul_pow]
          have hfx4 : |f (p + ε n • t) - f p| ^ 4 ≤ C ^ 4 * ε n ^ 4 * ψ t ^ 4 := by
            calc |f (p + ε n • t) - f p| ^ 4 ≤ (C * ε n * ψ t) ^ 4 :=
                  pow_le_pow_left₀ (abs_nonneg _) (hn t) 4
              _ = C ^ 4 * ε n ^ 4 * ψ t ^ 4 := by rw [mul_pow, mul_pow]
          calc g (p + ε n • t) * (|K (-t)| ^ 4 * |f (p + ε n • t) - f p| ^ 4)
              ≤ Mg * (|K (-t)| ^ 4 * (C ^ 4 * ε n ^ 4 * ψ t ^ 4)) :=
                mul_le_mul (hMg_le _) (mul_le_mul_of_nonneg_left hfx4 (by positivity))
                  (by positivity) hMg
            _ = (Mg * C ^ 4 * ε n ^ 4) * (|K (-t)| ^ 4 * ψ t ^ 4) := by ring
      calc ε n ^ d * ∫ t : E, g (p + ε n • t) * |K (-t) * (f (p + ε n • t) - f p)| ^ 4 ∂volume
          ≤ ε n ^ d * ∫ t : E, (Mg * C ^ 4 * ε n ^ 4) * (|K (-t)| ^ 4 * ψ t ^ 4) ∂volume :=
            mul_le_mul_of_nonneg_left hmono (by positivity)
        _ = (Mg * C ^ 4 * I₄) * ε n ^ (d + 4) := by
            rw [integral_const_mul, pow_add]; dsimp only [I₄]; ring
    calc ((n : ℝ) * ε n ^ (2 * d + 4))⁻¹ * ∫ x, |φ n x| ^ 4 ∂ν
        ≤ ((n : ℝ) * ε n ^ (2 * d + 4))⁻¹ * ((Mg * C ^ 4 * I₄) * ε n ^ (d + 4)) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = Mg * C ^ 4 * I₄ * ((n : ℝ) * ε n ^ d)⁻¹ := by
          rw [show 2 * d + 4 = d + (d + 4) by omega, pow_add]
          field_simp [hn_pos.ne', hεn.ne']
  let A : ℕ → ℕ → Ω → ℝ := fun n j ω ↦
    (√((n : ℝ) * ε n ^ (d + 2)))⁻¹ * (φ n (X j ω) - μ_seq n)
  have hsum_eq : (fun (n : ℕ) ω ↦ √((n : ℝ) * ε n ^ (d + 2)) *
      (empiricalDiffOp d K (fun j : Fin n ↦ X j) (ε n) f p ω -
        meanEmpiricalDiffOp P d K (X 0) (ε n) f p)) =
      fun n ω ↦ ∑ j ∈ Finset.range n, A n j ω := by
    funext n ω
    have h0 : ∫ ω', φ n (X 0 ω') ∂P = μ_seq n := hmean_eq n 0
    simpa only [A, φ, ← h0] using scaled_empiricalDiffOp_sub_eq_sum P d n K X (hε_pos n) f p ω
  rw [hsum_eq]
  set v_real : ℝ := g p * ∫ t : E, K (-t) ^ 2 * (fderiv ℝ f p t) ^ 2
  have hv_nn : 0 ≤ v_real := mul_nonneg (hg_nn p) (integral_nonneg fun _ ↦ by positivity)
  let v : ℝ≥0 := ⟨v_real, hv_nn⟩
  have hZ_law : HasLaw (fun ω' ↦ √v_real * Z ω') (gaussianReal 0 v) P' := by
    have hv_eq : (⟨√v_real ^ 2, sq_nonneg _⟩ : ℝ≥0) = v := NNReal.eq (Real.sq_sqrt hv_nn)
    simpa only [hv_eq] using hasLaw_const_mul_gaussianReal hZ (√v_real)
  refine tendstoInDistribution_sum_of_lyapunov (δ := 2) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ hZ_law
  · intro n j _
    exact ((((hφ_meas n).comp_aemeasurable (hX_law j).aemeasurable).sub
      aemeasurable_const).const_mul _).aestronglyMeasurable
  · intro n j _
    have hpow : (2 + (2 : ℝ)) = ((4 : ℕ) : ℝ) := by norm_num
    simp_rw [hpow, Real.rpow_natCast]
    refine ((((hφ4_P n j).add (integrable_const _)).const_mul 8).const_mul
      (|(√((n : ℝ) * ε n ^ (d + 2)))⁻¹| ^ 4)).mono'
      ((continuous_abs.measurable.comp_aemeasurable
        ((((hφ_meas n).comp_aemeasurable (hX_law j).aemeasurable).sub
          aemeasurable_const).const_mul _)).pow_const 4).aestronglyMeasurable
      (.of_forall fun ω ↦ by
        dsimp only [A]; rw [Real.norm_of_nonneg (by positivity), abs_mul, mul_pow]
        exact mul_le_mul_of_nonneg_left (abs_sub_pow_four_le _ _) (by positivity))
  · have hpow : (2 + (2 : ℝ)) = ((4 : ℕ) : ℝ) := by norm_num
    simp_rw [hpow, Real.rpow_natCast]
    have hdom_lim : Tendsto (fun (n : ℕ) ↦ 8 * (((n : ℝ) * ε n ^ (2 * d + 4))⁻¹ *
        ∫ x, |φ n x| ^ 4 ∂ν + ((n : ℝ))⁻¹ * ((ε n ^ (d + 2))⁻¹ * μ_seq n ^ 2) ^ 2))
        atTop (𝓝 0) := by
      have h2 : Tendsto (fun (n : ℕ) ↦ ((n : ℝ))⁻¹ * ((ε n ^ (d + 2))⁻¹ * μ_seq n ^ 2) ^ 2)
          atTop (𝓝 0) := by
        simpa only [zero_pow two_ne_zero, mul_zero] using
          tendsto_inv_nat_atTop_zero.mul (hmean_sq_lim.pow 2)
      simpa only [add_zero, mul_zero] using (h4_lim.add h2).const_mul 8
    refine squeeze_zero' (.of_forall fun n ↦
        Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ by positivity) ?_ hdom_lim
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    have hεn := hε_pos n
    have hcoeff : |(√((n : ℝ) * ε n ^ (d + 2)))⁻¹| ^ 4 =
        ((n : ℝ) ^ 2 * ε n ^ (2 * d + 4))⁻¹ := by
      rw [abs_of_nonneg (by positivity), inv_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul,
        Real.sq_sqrt (by positivity), mul_pow, ← pow_mul, show (d + 2) * 2 = 2 * d + 4 by omega]
    have hterm : ∀ j ∈ Finset.range n, ∫ ω, |A n j ω| ^ 4 ∂P ≤
        ((n : ℝ) ^ 2 * ε n ^ (2 * d + 4))⁻¹ *
          (8 * ((∫ x, |φ n x| ^ 4 ∂ν) + |μ_seq n| ^ 4)) := fun j _ ↦ by
      have heq : (fun ω ↦ |A n j ω| ^ 4) =
          fun ω ↦ ((n : ℝ) ^ 2 * ε n ^ (2 * d + 4))⁻¹ * |φ n (X j ω) - μ_seq n| ^ 4 :=
        funext fun ω ↦ by dsimp only [A]; rw [abs_mul, mul_pow, hcoeff]
      rw [heq, integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hdom4 : Integrable (fun ω ↦ 8 * (|φ n (X j ω)| ^ 4 + |μ_seq n| ^ 4)) P :=
        ((hφ4_P n j).add (integrable_const _)).const_mul 8
      have hsub4 : Integrable (fun ω ↦ |φ n (X j ω) - μ_seq n| ^ 4) P :=
        hdom4.mono' ((continuous_abs.measurable.comp_aemeasurable
          (((hφ_meas n).comp_aemeasurable (hX_law j).aemeasurable).sub
            aemeasurable_const)).pow_const 4).aestronglyMeasurable
          (.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (by positivity)]; exact abs_sub_pow_four_le _ _)
      calc ∫ ω, |φ n (X j ω) - μ_seq n| ^ 4 ∂P
          ≤ ∫ ω, 8 * (|φ n (X j ω)| ^ 4 + |μ_seq n| ^ 4) ∂P :=
            integral_mono hsub4 hdom4 fun ω ↦ abs_sub_pow_four_le _ _
        _ = 8 * ((∫ ω, |φ n (X j ω)| ^ 4 ∂P) + |μ_seq n| ^ 4) := by
            rw [integral_const_mul, integral_add (hφ4_P n j) (integrable_const _),
              integral_const, probReal_univ, one_smul]
        _ = 8 * ((∫ x, |φ n x| ^ 4 ∂ν) + |μ_seq n| ^ 4) := by
            have h4eq : ∫ ω, |φ n (X j ω)| ^ 4 ∂P = ∫ x, |φ n x| ^ 4 ∂ν :=
              h_eq_law ((continuous_abs.measurable.comp (hφ_meas n)).pow_const 4) j
            rw [h4eq]
    calc ∑ j ∈ Finset.range n, ∫ ω, |A n j ω| ^ 4 ∂P
        ≤ (n : ℝ) * (((n : ℝ) ^ 2 * ε n ^ (2 * d + 4))⁻¹ *
            (8 * ((∫ x, |φ n x| ^ 4 ∂ν) + |μ_seq n| ^ 4))) := by
          calc ∑ j ∈ Finset.range n, ∫ ω, |A n j ω| ^ 4 ∂P
              ≤ ∑ _j ∈ Finset.range n, (((n : ℝ) ^ 2 * ε n ^ (2 * d + 4))⁻¹ *
                  (8 * ((∫ x, |φ n x| ^ 4 ∂ν) + |μ_seq n| ^ 4))) := Finset.sum_le_sum hterm
            _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = 8 * (((n : ℝ) * ε n ^ (2 * d + 4))⁻¹ * ∫ x, |φ n x| ^ 4 ∂ν +
            ((n : ℝ))⁻¹ * ((ε n ^ (d + 2))⁻¹ * μ_seq n ^ 2) ^ 2) := by
          have h4abs : |μ_seq n| ^ 4 = (μ_seq n ^ 2) ^ 2 := by
            rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs]
          have hexp : ε n ^ (2 * d + 4) = (ε n ^ (d + 2)) ^ 2 := by
            rw [← pow_mul, show (d + 2) * 2 = 2 * d + 4 by omega]
          rw [h4abs, hexp]; field_simp [hn_pos.ne', hεn.ne']
  · intro n
    exact iIndepFun_range_restrict_comp hX_indep n
      (measurable_const.mul ((hφ_meas n).sub measurable_const))
  · intro n j _
    dsimp only [A]
    rw [integral_const_mul, integral_sub (hφ_P n j) (integrable_const _), integral_const,
      probReal_univ, one_smul, hmean_eq n j, sub_self, mul_zero]
  · have hdiff : Tendsto (fun (n : ℕ) ↦ (ε n ^ (d + 2))⁻¹ * ∫ x, φ n x ^ 2 ∂ν -
        (ε n ^ (d + 2))⁻¹ * μ_seq n ^ 2) atTop (𝓝 (v : ℝ)) := by
      change Tendsto _ atTop (𝓝 v_real)
      simpa only [sub_zero] using h2nd_lim.sub hmean_sq_lim
    refine hdiff.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    have hεn := hε_pos n
    have hterm : ∀ j ∈ Finset.range n, ∫ ω, A n j ω ^ 2 ∂P =
        ((n : ℝ) * ε n ^ (d + 2))⁻¹ * ((∫ x, φ n x ^ 2 ∂ν) - μ_seq n ^ 2) := fun j _ ↦ by
      have heq : (fun ω ↦ A n j ω ^ 2) =
          fun ω ↦ ((n : ℝ) * ε n ^ (d + 2))⁻¹ * (φ n (X j ω) - μ_seq n) ^ 2 :=
        funext fun ω ↦ by dsimp only [A]; rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
      rw [heq, integral_const_mul, ← hmean_eq n j,
        integral_sub_const_sq_eq (hφ_P n j) (hφ2_P n j), hmean_eq n j,
        h_eq_law ((hφ_meas n).pow_const 2) j]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hn_pos.ne', hεn.ne']

end SharedHelpers

/-! ### 2. One-Dimensional Empirical Difference Operator CLT (`\label{thm1}` and Remark) -/

section OneDimCLT

private lemma real_kernel_integrabilities {K : ℝ → ℝ} (hK_meas : Measurable K)
    (hK_int : Integrable K volume)
    (hK_mom : Integrable (fun t : ℝ ↦ (t ^ 4 + t ^ 2) * (K t ^ 4 + K t ^ 2)) volume) :
    Integrable (fun t : ℝ ↦ |t * K t|) volume ∧
      Integrable (fun t : ℝ ↦ K t ^ 2 * t ^ 2) volume ∧
      Integrable (fun t : ℝ ↦ K t ^ 2 * t ^ 4) volume ∧
      Integrable (fun t : ℝ ↦ K t ^ 4 * t ^ 4) volume := by
  have hK2t2 : Integrable (fun t : ℝ ↦ K t ^ 2 * t ^ 2) volume :=
    hK_mom.mono' ((hK_meas.pow_const 2).mul (measurable_id.pow_const 2)).aestronglyMeasurable
      (.of_forall fun t ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        nlinarith [sq_nonneg t, sq_nonneg (t ^ 2), sq_nonneg (K t), sq_nonneg (K t ^ 2)])
  have hK2t4 : Integrable (fun t : ℝ ↦ K t ^ 2 * t ^ 4) volume :=
    hK_mom.mono' ((hK_meas.pow_const 2).mul (measurable_id.pow_const 4)).aestronglyMeasurable
      (.of_forall fun t ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        nlinarith [sq_nonneg t, sq_nonneg (t ^ 2), sq_nonneg (K t), sq_nonneg (K t ^ 2)])
  have hK4t4 : Integrable (fun t : ℝ ↦ K t ^ 4 * t ^ 4) volume :=
    hK_mom.mono' ((hK_meas.pow_const 4).mul (measurable_id.pow_const 4)).aestronglyMeasurable
      (.of_forall fun t ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        nlinarith [sq_nonneg t, sq_nonneg (t ^ 2), sq_nonneg (K t), sq_nonneg (K t ^ 2)])
  have hjap : Integrable (fun t : ℝ ↦ (1 + ‖t‖) ^ (-2 : ℝ)) volume :=
    integrable_one_add_norm (μ := (volume : Measure ℝ)) (r := 2) (by simp)
  have htK : Integrable (fun t : ℝ ↦ |t * K t|) volume := by
    refine ((hK_int.norm.add (hjap.const_mul 2)).add (hK2t4.const_mul (1 / 2))).mono'
      (continuous_abs.measurable.comp (measurable_id.mul hK_meas)).aestronglyMeasurable
      (.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul]
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs]
    by_cases ht : |t| ≤ 1
    · have h1 : |t| * |K t| ≤ |K t| := by nlinarith [abs_nonneg (K t)]
      have h2 : 0 ≤ 2 * (1 + ‖t‖) ^ (-2 : ℝ) := by positivity
      have h3 : 0 ≤ (1 / 2 : ℝ) * (K t ^ 2 * t ^ 4) := by positivity
      linarith
    · push Not at ht
      have ht_pos : 0 < |t| := lt_trans zero_lt_one ht
      have ham : |t| * |K t| ≤ (1 / 2 : ℝ) * ((|t| ^ 2)⁻¹ + K t ^ 2 * t ^ 4) := by
        have hsq : 0 ≤ (|t|⁻¹ - |K t| * t ^ 2) ^ 2 := sq_nonneg _
        have hprod : |t|⁻¹ * (|K t| * t ^ 2) = |t| * |K t| := by
          rw [← sq_abs t, sq]; field_simp [ht_pos.ne']
        have hsq2 : (|K t| * t ^ 2) ^ 2 = K t ^ 2 * t ^ 4 := by rw [mul_pow, sq_abs]; ring
        have hsq1 : (|t|⁻¹) ^ 2 = (|t| ^ 2)⁻¹ := by rw [inv_pow]
        nlinarith
      have hinv : (|t| ^ 2)⁻¹ ≤ 4 * (1 + ‖t‖) ^ (-2 : ℝ) := by
        have hpow : (1 + |t|) ^ 2 ≤ 4 * |t| ^ 2 := by nlinarith
        have hdiv : (|t| ^ 2)⁻¹ ≤ 4 * ((1 + |t|) ^ 2)⁻¹ := by
          rw [← div_eq_mul_inv, inv_le_iff_one_le_mul₀ (by positivity), div_mul_eq_mul_div,
            one_le_div (by positivity)]
          linarith
        have hrpow : ((1 + |t|) ^ 2)⁻¹ = (1 + ‖t‖) ^ (-2 : ℝ) := by
          rw [Real.norm_eq_abs, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
            Real.rpow_neg (by positivity), Real.rpow_natCast]
        rwa [hrpow] at hdiv
      linarith [abs_nonneg (K t)]
  exact ⟨htK, hK2t2, hK2t4, hK4t4⟩

private lemma real_abs_sub_le_of_lipschitz_deriv {f : ℝ → ℝ} {M₂ p : ℝ}
    (hf : Differentiable ℝ f) (hf'0 : deriv f p = 0)
    (hlip : ∀ x y : ℝ, |deriv f x - deriv f y| ≤ M₂ * |x - y|) (x : ℝ) :
    |f x - f p| ≤ (M₂ / 2) * (x - p) ^ 2 := by
  have hM₂ : 0 ≤ M₂ := by
    have h0 := hlip 1 0; simp only [sub_zero, abs_one, mul_one] at h0
    exact (abs_nonneg _).trans h0
  have hcont_f' : Continuous (deriv f) := by
    rw [Metric.continuous_iff]
    intro a ε hε
    refine ⟨ε / (M₂ + 1), by positivity, fun b hb ↦ ?_⟩
    rw [Real.dist_eq] at hb ⊢
    calc |deriv f b - deriv f a| ≤ M₂ * |b - a| := hlip b a
      _ ≤ M₂ * (ε / (M₂ + 1)) := mul_le_mul_of_nonneg_left hb.le hM₂
      _ < (M₂ + 1) * (ε / (M₂ + 1)) := by
          nlinarith [div_pos hε (show (0 : ℝ) < M₂ + 1 by linarith)]
      _ = ε := mul_div_cancel₀ ε (by linarith)
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ ↦ f (p + u * (x - p))) (deriv f (p + s * (x - p)) * (x - p)) s :=
    fun s _ ↦ (hf _).hasDerivAt.comp s
      (by simpa using ((hasDerivAt_id s).mul_const (x - p)).const_add p)
  have hint : IntervalIntegrable (fun u : ℝ ↦ deriv f (p + u * (x - p)) * (x - p)) volume 0 1 :=
    ((hcont_f'.comp (continuous_const.add (continuous_id.mul continuous_const))).mul
      continuous_const).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [one_mul, add_sub_cancel, zero_mul, add_zero] at hftc
  rw [← hftc]
  calc |∫ u in (0 : ℝ)..1, deriv f (p + u * (x - p)) * (x - p)|
      = ‖∫ u in (0 : ℝ)..1, deriv f (p + u * (x - p)) * (x - p)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ u in (0 : ℝ)..1, ‖deriv f (p + u * (x - p)) * (x - p)‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ u in (0 : ℝ)..1, M₂ * (x - p) ^ 2 * u :=
        intervalIntegral.integral_mono_on zero_le_one hint.norm
          ((continuous_const.mul continuous_id).intervalIntegrable 0 1) fun u hu ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            have hdiff := hlip (p + u * (x - p)) p
            rw [hf'0, sub_zero, add_sub_cancel_left, abs_mul, abs_of_nonneg hu.1] at hdiff
            calc |deriv f (p + u * (x - p))| * |x - p|
                ≤ (M₂ * (u * |x - p|)) * |x - p| := mul_le_mul_of_nonneg_right hdiff (abs_nonneg _)
              _ = M₂ * (x - p) ^ 2 * u := by rw [mul_assoc, mul_assoc, ← sq, sq_abs]; ring
    _ = (M₂ / 2) * (x - p) ^ 2 := by rw [intervalIntegral.integral_const_mul, integral_id]; ring

private lemma integral_sq_sum_indep_zero_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {Y : Fin n → Ω → ℝ}
    (hindep : iIndepFun Y P) (hmeas : ∀ j, Measurable (Y j))
    (hsq : ∀ j, Integrable (fun ω ↦ Y j ω ^ 2) P) (hmean : ∀ j, ∫ ω, Y j ω ∂P = 0) :
    ∫ ω, (∑ j : Fin n, Y j ω) ^ 2 ∂P = ∑ j : Fin n, ∫ ω, Y j ω ^ 2 ∂P := by
  have hmem : ∀ j, Integrable (Y j) P := fun j ↦
    ((memLp_two_iff_integrable_sq (hmeas j).aestronglyMeasurable).mpr (hsq j)).integrable one_le_two
  have hprod_int : ∀ i j : Fin n, Integrable (fun ω ↦ Y i ω * Y j ω) P := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simpa only [sq] using hsq i
    · exact (hindep.indepFun hij).integrable_mul (hmem i) (hmem j)
  have hsq_eq : (fun ω ↦ (∑ j : Fin n, Y j ω) ^ 2) =
      fun ω ↦ ∑ i : Fin n, ∑ j : Fin n, Y i ω * Y j ω :=
    funext fun ω ↦ by rw [sq, Finset.sum_mul_sum]
  rw [hsq_eq, MeasureTheory.integral_finsetSum _ fun i _ ↦
    MeasureTheory.integrable_finsetSum _ fun j _ ↦ hprod_int i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ hprod_int i j, Finset.sum_eq_single i]
  · simp only [sq]
  · intro j _ hji
    rw [(hindep.indepFun hji.symm).integral_fun_mul_eq_mul_integral
      (hmeas i).aestronglyMeasurable (hmeas j).aestronglyMeasurable, hmean i, zero_mul]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Quantitative `L²` decay estimate for the rescaled empirical difference operator when
`deriv f p = 0` and `deriv f` is `M₂`-Lipschitz. -/
theorem integral_sq_empiricalDiffOp_sub_le_of_deriv_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {X : ℕ → Ω → ℝ} {g K f : ℝ → ℝ}
    {Mg M₂ ε p : ℝ} (hε : 0 < ε) (hg_nn : ∀ x, 0 ≤ g x) (hg_cont : Continuous g)
    (hg_bdd : ∀ x, g x ≤ Mg)
    (hX_indep : iIndepFun X P) (hX_meas : ∀ j, Measurable (X j))
    (hX_law : ∀ j, HasLaw (X j) (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) P)
    (hK_meas : Measurable K)
    (hK_t2 : Integrable (fun t : ℝ ↦ K t ^ 2 * t ^ 4) volume)
    (hf_diff : Differentiable ℝ f) (hf'0 : deriv f p = 0)
    (hf'_lip : ∀ x y : ℝ, |deriv f x - deriv f y| ≤ M₂ * |x - y|)
    (h_int_lin : Integrable (fun t : ℝ ↦ K t * (f (p - ε * t) - f p) * g (p - ε * t)) volume) :
    ∫ ω, (√((n : ℝ) * ε ^ 3) *
        (empiricalDiffOp 1 K (fun j : Fin n ↦ X j) ε f p ω -
          meanEmpiricalDiffOp P 1 K (X 0) ε f p)) ^ 2 ∂P ≤
      (M₂ ^ 2 * Mg / 4) * ε ^ 2 * ∫ t : ℝ, K t ^ 2 * t ^ 4 := by
  have hMg : 0 ≤ Mg := (hg_nn p).trans (hg_bdd p)
  have hM₂ : 0 ≤ M₂ := by
    have h0 := hf'_lip 1 0; simp only [sub_zero, abs_one, mul_one] at h0
    exact (abs_nonneg _).trans h0
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Nat.cast_zero, zero_mul, Real.sqrt_zero, zero_pow two_ne_zero, integral_zero]
    exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity)
  · set φ : ℝ → ℝ := fun x ↦ K (ε⁻¹ * (p - x)) * (f x - f p)
    have hφ_meas : Measurable φ :=
      (hK_meas.comp (measurable_const.mul (measurable_const.sub measurable_id))).mul
        (hf_diff.continuous.measurable.sub measurable_const)
    have hpt_bd : ∀ t : ℝ, g (p - ε * t) * (K t * (f (p - ε * t) - f p)) ^ 2 ≤
        (M₂ ^ 2 * Mg / 4) * ε ^ 4 * (K t ^ 2 * t ^ 4) := fun t ↦ by
      rw [mul_pow]
      have hfx := real_abs_sub_le_of_lipschitz_deriv hf_diff hf'0 hf'_lip (p - ε * t)
      rw [sub_sub_cancel_left, neg_sq, mul_pow] at hfx
      have hfx2 : (f (p - ε * t) - f p) ^ 2 ≤ (M₂ / 2) ^ 2 * ε ^ 4 * t ^ 4 :=
        calc (f (p - ε * t) - f p) ^ 2 = |f (p - ε * t) - f p| ^ 2 := (sq_abs _).symm
          _ ≤ ((M₂ / 2) * (ε ^ 2 * t ^ 2)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hfx 2
          _ = (M₂ / 2) ^ 2 * ε ^ 4 * t ^ 4 := by ring
      calc g (p - ε * t) * (K t ^ 2 * (f (p - ε * t) - f p) ^ 2)
          ≤ Mg * (K t ^ 2 * ((M₂ / 2) ^ 2 * ε ^ 4 * t ^ 4)) :=
            mul_le_mul (hg_bdd _) (mul_le_mul_of_nonneg_left hfx2 (sq_nonneg _))
              (by positivity) hMg
        _ = (M₂ ^ 2 * Mg / 4) * ε ^ 4 * (K t ^ 2 * t ^ 4) := by ring
    have hφ_int : ∀ j, Integrable (fun ω ↦ φ (X j ω)) P := fun j ↦ by
      rw [integrable_comp_withDensity hg_cont.measurable.aemeasurable hg_nn (hX_law j) hφ_meas]
      simpa only [φ, smul_eq_mul] using
        (integrable_change_var_sub p hε (fun t x ↦ g x * (K t * (f x - f p)))).mpr
          (by simpa [mul_comm, mul_left_comm, mul_assoc] using h_int_lin)
    have hφ2_int : ∀ j, Integrable (fun ω ↦ φ (X j ω) ^ 2) P := fun j ↦ by
      rw [integrable_comp_withDensity hg_cont.measurable.aemeasurable hg_nn (hX_law j)
        (hφ_meas.pow_const 2)]
      refine (integrable_change_var_sub p hε (fun t x ↦ g x * (K t * (f x - f p)) ^ 2)).mpr ?_
      refine (hK_t2.const_mul ((M₂ ^ 2 * Mg / 4) * ε ^ 4)).mono'
        ((hg_cont.measurable.comp (measurable_const.sub (measurable_const.mul measurable_id))).mul
          ((hK_meas.mul ((hf_diff.continuous.measurable.comp
            (measurable_const.sub (measurable_const.mul measurable_id))).sub
            measurable_const)).pow_const 2)).aestronglyMeasurable
        (.of_forall fun t ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (hg_nn _) (sq_nonneg _))]; exact hpt_bd t)
    set μ₀ : ℝ := ∫ ω', φ (X 0 ω') ∂P
    have hmean_eq : ∀ j, ∫ ω, φ (X j ω) ∂P = μ₀ := fun j ↦ by
      dsimp only [μ₀]
      rw [integral_comp_withDensity hg_cont.measurable.aemeasurable hg_nn (hX_law j) hφ_meas,
        integral_comp_withDensity hg_cont.measurable.aemeasurable hg_nn (hX_law 0) hφ_meas]
    set c : ℝ := (√((n : ℝ) * ε ^ 3))⁻¹
    let Y : Fin n → Ω → ℝ := fun j ω ↦ c * (φ (X j ω) - μ₀)
    have hY_eq : ∀ ω, √((n : ℝ) * ε ^ 3) *
        (empiricalDiffOp 1 K (fun j : Fin n ↦ X j) ε f p ω -
          meanEmpiricalDiffOp P 1 K (X 0) ε f p) = ∑ j : Fin n, Y j ω := fun ω ↦ by
      simpa only [Y, c, φ, μ₀, smul_eq_mul, Finset.sum_range] using
        scaled_empiricalDiffOp_sub_eq_sum P 1 n K X hε f p ω
    simp_rw [hY_eq]
    have hY_indep : iIndepFun Y P :=
      (hX_indep.comp (fun _ x ↦ c * (φ x - μ₀))
        (fun _ ↦ measurable_const.mul (hφ_meas.sub measurable_const))).precomp Fin.val_injective
    have hY_meas : ∀ j : Fin n, Measurable (Y j) := fun j ↦
      measurable_const.mul ((hφ_meas.comp (hX_meas j)).sub measurable_const)
    have hY_sq : ∀ j : Fin n, Integrable (fun ω ↦ Y j ω ^ 2) P := fun j ↦ by
      have heq : (fun ω ↦ Y j ω ^ 2) =
          fun ω ↦ c ^ 2 * ((φ (X j ω) ^ 2 - 2 * μ₀ * φ (X j ω)) + μ₀ ^ 2) :=
        funext fun ω ↦ by dsimp only [Y]; ring
      rw [heq]
      exact (((hφ2_int j).sub ((hφ_int j).const_mul _)).add (integrable_const _)).const_mul _
    have hY_mean : ∀ j : Fin n, ∫ ω, Y j ω ∂P = 0 := fun j ↦ by
      dsimp only [Y]
      rw [integral_const_mul, integral_sub (hφ_int j) (integrable_const _), integral_const,
        probReal_univ, one_smul, hmean_eq j, sub_self, mul_zero]
    rw [integral_sq_sum_indep_zero_mean hY_indep hY_meas hY_sq hY_mean]
    have hterm_le : ∀ j : Fin n, ∫ ω, Y j ω ^ 2 ∂P ≤
        c ^ 2 * ((M₂ ^ 2 * Mg / 4) * ε ^ 5 * ∫ t : ℝ, K t ^ 2 * t ^ 4) := fun j ↦ by
      have : (fun ω ↦ Y j ω ^ 2) = fun ω ↦ c ^ 2 * (φ (X j ω) - μ₀) ^ 2 :=
        funext fun ω ↦ by dsimp only [Y]; ring
      rw [this, integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg c)
      rw [← hmean_eq j]
      refine (integral_sub_const_sq_le (hφ_int j) (hφ2_int j)).trans ?_
      rw [integral_comp_withDensity hg_cont.measurable.aemeasurable hg_nn (hX_law j)
        (hφ_meas.pow_const 2)]
      have hchg := integral_change_var_sub p hε (fun t x ↦ g x * (K t * (f x - f p)) ^ 2)
      simp only [Module.finrank_self, pow_one, smul_eq_mul] at hchg
      change ∫ x, g x * (K (ε⁻¹ * (p - x)) * (f x - f p)) ^ 2 ∂volume ≤ _
      rw [hchg]
      have h_int_t : Integrable (fun t : ℝ ↦ g (p - ε * t) * (K t * (f (p - ε * t) - f p)) ^ 2)
          volume :=
        (integrable_change_var_sub p hε (fun t x ↦ g x * (K t * (f x - f p)) ^ 2)).mp
          ((integrable_comp_withDensity hg_cont.measurable.aemeasurable hg_nn (hX_law j)
            (hφ_meas.pow_const 2)).mp (hφ2_int j))
      calc ε * ∫ t : ℝ, g (p - ε * t) * (K t * (f (p - ε * t) - f p)) ^ 2 ∂volume
          ≤ ε * ∫ t : ℝ, (M₂ ^ 2 * Mg / 4) * ε ^ 4 * (K t ^ 2 * t ^ 4) ∂volume :=
            mul_le_mul_of_nonneg_left (integral_mono h_int_t (hK_t2.const_mul _) hpt_bd) hε.le
        _ = (M₂ ^ 2 * Mg / 4) * ε ^ 5 * ∫ t : ℝ, K t ^ 2 * t ^ 4 := by
            rw [integral_const_mul]; ring
    calc ∑ j : Fin n, ∫ ω, Y j ω ^ 2 ∂P
        ≤ (n : ℝ) * c ^ 2 * ((M₂ ^ 2 * Mg / 4) * ε ^ 5 * ∫ t : ℝ, K t ^ 2 * t ^ 4) := by
          calc ∑ j : Fin n, ∫ ω, Y j ω ^ 2 ∂P
              ≤ ∑ _j : Fin n, c ^ 2 * ((M₂ ^ 2 * Mg / 4) * ε ^ 5 * ∫ t : ℝ, K t ^ 2 * t ^ 4) :=
                Finset.sum_le_sum fun j _ ↦ hterm_le j
            _ = _ := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ = (M₂ ^ 2 * Mg / 4) * ε ^ 2 * ∫ t : ℝ, K t ^ 2 * t ^ 4 := by
          have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
          have hcsq : c ^ 2 = ((n : ℝ) * ε ^ 3)⁻¹ := by
            dsimp only [c]; rw [inv_pow, Real.sq_sqrt (by positivity)]
          rw [hcsq]; field_simp [hn_pos.ne', hε.ne']

/-- One-dimensional central limit theorem for empirical difference operators
`√(n ε(n)³) (D_{ε(n),n} f(p) - D_{ε(n)} f(p))`, proved for every differentiable `f : ℝ → ℝ` with
bounded derivative. -/
theorem empiricalDiffOp_tendstoInDistribution_real {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {g K f : ℝ → ℝ} {ε : ℕ → ℝ} {p : ℝ}
    (hg_nn : ∀ x, 0 ≤ g x) (hg_cont : Continuous g) (hg_bdd : ∃ Mg, ∀ x, g x ≤ Mg)
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ j, HasLaw (X j) (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) P)
    (hK_meas : Measurable K) (hK_int : Integrable K volume)
    (hK_mom : Integrable (fun t : ℝ ↦ (t ^ 4 + t ^ 2) * (K t ^ 4 + K t ^ 2)) volume)
    (hf_diff : Differentiable ℝ f) (hf'_bdd : ∃ M₁, ∀ x, |deriv f x| ≤ M₁)
    (hε_pos : ∀ n, 0 < ε n) (hε_zero : Tendsto ε atTop (𝓝 0))
    (hnε : Tendsto (fun (n : ℕ) ↦ (n : ℝ) * ε n) atTop atTop)
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √((n : ℝ) * ε n ^ 3) *
        (empiricalDiffOp 1 K (fun j : Fin n ↦ X j) (ε n) f p ω -
          meanEmpiricalDiffOp P 1 K (X 0) (ε n) f p))
      atTop
      (fun ω' ↦ √((deriv f p) ^ 2 * g p * ∫ t : ℝ, K t ^ 2 * t ^ 2) * Z ω')
      (fun _ ↦ P) P' := by
  obtain ⟨M₁, hM₁_le⟩ := hf'_bdd
  have hM₁ : 0 ≤ M₁ := (abs_nonneg (deriv f p)).trans (hM₁_le p)
  obtain ⟨htK, hK2t2, _, hK4t4⟩ := real_kernel_integrabilities hK_meas hK_int hK_mom
  have hf_lip : ∀ (n : ℕ) (t : ℝ), |f (p + ε n • t) - f p| ≤ M₁ * ε n * |t| := fun n t ↦ by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (fun y _ ↦ hf_diff y)
      (fun y _ ↦ by simpa only [Real.norm_eq_abs] using hM₁_le y)
      convex_univ (Set.mem_univ p) (Set.mem_univ (p + ε n • t))
    simp only [Real.norm_eq_abs, add_sub_cancel_left, smul_eq_mul, abs_mul,
      abs_of_pos (hε_pos n)] at h
    simp only [smul_eq_mul]; linarith
  have hK1 : Integrable (fun t : ℝ ↦ |K (-t)| * |t|) volume := by
    have h1 : (fun t : ℝ ↦ |K (-t)| * |t|) = fun t ↦ |(-t) * K (-t)| :=
      funext fun t ↦ by rw [abs_mul, abs_neg, mul_comm]
    rw [h1]; exact (integrable_comp_neg (fun t : ℝ ↦ |t * K t|)).mpr htK
  have hK2 : Integrable (fun t : ℝ ↦ |K (-t)| ^ 2 * |t| ^ 2) volume := by
    have h1 : (fun t : ℝ ↦ |K (-t)| ^ 2 * |t| ^ 2) = fun t ↦ K (-t) ^ 2 * (-t) ^ 2 :=
      funext fun t ↦ by rw [sq_abs, sq_abs, neg_sq]
    rw [h1]; exact (integrable_comp_neg (fun t : ℝ ↦ K t ^ 2 * t ^ 2)).mpr hK2t2
  have hK4 : Integrable (fun t : ℝ ↦ |K (-t)| ^ 4 * |t| ^ 4) volume := by
    have hpow4 : ∀ x : ℝ, |x| ^ 4 = x ^ 4 := fun x ↦ by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    have h1 : (fun t : ℝ ↦ |K (-t)| ^ 4 * |t| ^ 4) = fun t ↦ K (-t) ^ 4 * (-t) ^ 4 :=
      funext fun t ↦ by rw [hpow4, hpow4]; ring
    rw [h1]; exact (integrable_comp_neg (fun t : ℝ ↦ K t ^ 4 * t ^ 4)).mpr hK4t4
  have hvar : g p * ∫ t : ℝ, K (-t) ^ 2 * (fderiv ℝ f p t) ^ 2 =
      (deriv f p) ^ 2 * g p * ∫ t : ℝ, K t ^ 2 * t ^ 2 := by
    have hfd : ∀ t : ℝ, fderiv ℝ f p t = deriv f p * t := fun t ↦ by
      rw [(hf_diff p).hasDerivAt.hasFDerivAt.fderiv]; simp [mul_comm]
    have hfun : (fun t : ℝ ↦ K (-t) ^ 2 * (fderiv ℝ f p t) ^ 2) =
        fun t ↦ (deriv f p) ^ 2 * (K (-t) ^ 2 * (-t) ^ 2) :=
      funext fun t ↦ by rw [hfd t, neg_sq]; ring
    rw [hfun, integral_const_mul, integral_comp_neg_eq (fun t : ℝ ↦ K t ^ 2 * t ^ 2)]; ring
  simpa only [hvar] using empiricalDiffOp_tendstoInDistribution_of_dominating
    (E := ℝ) (d := 1) (Module.finrank_self ℝ) one_ne_zero hg_nn hg_cont hg_bdd hX_indep hX_law
    hK_meas hf_diff.continuous (hf_diff p) hε_pos hε_zero
    (by simpa only [pow_one] using hnε) hZ
    (fun n ↦ ⟨M₁ * ε n, mul_nonneg hM₁ (hε_pos n).le, hf_lip n⟩)
    ⟨M₁, hM₁, .of_forall hf_lip⟩ hK1 hK2 hK4

/-- Point-dependent kernel extension of `empiricalDiffOp_tendstoInDistribution_real`, allowing
`K(t, p)` to depend on the base point `p`. -/
theorem empiricalDiffOp_tendstoInDistribution_real_pointKernel {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {g f : ℝ → ℝ} {K : ℝ → ℝ → ℝ}
    {ε : ℕ → ℝ} {p : ℝ}
    (hg_nn : ∀ x, 0 ≤ g x) (hg_cont : Continuous g) (hg_bdd : ∃ Mg, ∀ x, g x ≤ Mg)
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ j, HasLaw (X j) (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) P)
    (hK_meas : Measurable (fun t : ℝ ↦ K t p)) (hK_int : Integrable (fun t : ℝ ↦ K t p) volume)
    (hK_mom : Integrable (fun t : ℝ ↦ (t ^ 4 + t ^ 2) * (K t p ^ 4 + K t p ^ 2)) volume)
    (hf_diff : Differentiable ℝ f) (hf'_bdd : ∃ M₁, ∀ x, |deriv f x| ≤ M₁)
    (hε_pos : ∀ n, 0 < ε n) (hε_zero : Tendsto ε atTop (𝓝 0))
    (hnε : Tendsto (fun (n : ℕ) ↦ (n : ℝ) * ε n) atTop atTop)
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √((n : ℝ) * ε n ^ 3) *
        (empiricalDiffOp 1 (fun t ↦ K t p) (fun j : Fin n ↦ X j) (ε n) f p ω -
          meanEmpiricalDiffOp P 1 (fun t ↦ K t p) (X 0) (ε n) f p))
      atTop
      (fun ω' ↦ √((deriv f p) ^ 2 * g p * ∫ t : ℝ, K t p ^ 2 * t ^ 2) * Z ω')
      (fun _ ↦ P) P' :=
  empiricalDiffOp_tendstoInDistribution_real hg_nn hg_cont hg_bdd hX_indep hX_law
    hK_meas hK_int hK_mom hf_diff hf'_bdd hε_pos hε_zero hnε hZ

end OneDimCLT

end Papers.arxiv_2406_19510

end
