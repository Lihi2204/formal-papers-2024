module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siying Li, Ming Mei, Kaijun Zhang, Guojing
   Zhang, "Optimal regularity of subsonic steady-states solution of Euler-Poisson equations for
   semiconductors with sonic boundary", arXiv:2409.00990, https://arxiv.org/abs/2409.00990.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.OneDimensionalHigher
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Papers.arxiv_2409_00990.Comparison
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.Analysis.Sobolev.W1p.Truncation
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Interior Sine Lower Bound and `W^{1,p}` / `W^{2,p}` Sobolev Regularity

This module formalizes the sine subsolution barrier, strict interior subsonicity, interior `C¹`
density regularity, weighted `L²(0, 1)` gradient estimates, and `W^{1,p}(0, 1)` / `W^{2,p}(0, 1)`
Sobolev regularity (`1 ≤ p < 2`) for interior subsonic steady-state solutions of the unipolar
isothermal Euler–Poisson equations with sonic boundary conditions from Sections 1 and 2 of Siying
Li, Ming Mei, Kaijun Zhang, and Guojing Zhang, `arXiv:2409.00990v1`, proved in Lean with standard
axioms.

## Main declarations

* `Papers.«arxiv-2409.00990».sineBarrier`, `Papers.«arxiv-2409.00990».sineBarrierResidual`,
  `Papers.«arxiv-2409.00990».subsonicSineConst`: smooth barrier `u(x) = 1 / 2 + γ sin²(π x)`,
  residual `g(γ, x) → 0` uniformly as `γ → 0⁺`, and explicit constant `m(τ, b̲) ∈ (0, b̲ - 1)`.
* `Papers.«arxiv-2409.00990».IsInteriorSubsonicSolution.sine_lower_bound`,
  `Papers.«arxiv-2409.00990».IsInteriorSubsonicSolution.sine_bounds`,
  `Papers.«arxiv-2409.00990».IsInteriorSubsonicSolution.one_lt_of_mem_Ioo`: comparison bound
  `1 + m sin(π x) ≤ ρ(x) ≤ b̄` on `[0, 1]` and strict interior subsonicity `1 < ρ(x)` on `(0, 1)`.
* `Papers.«arxiv-2409.00990».hasDerivAt_density_of_mem_Ioo`,
  `Papers.«arxiv-2409.00990».hasDerivAt_density_electricField_of_mem_Ioo`,
  `Papers.«arxiv-2409.00990».contDiffOn_density_Ioo`: interior `C¹(0, 1)` regularity of `ρ`.
* `Papers.«arxiv-2409.00990».memLp_rpow_sub_one_mul_deriv_density`: `(ρ - 1)^α ρ_x ∈ L²(0, 1)`
  for every `α > 0`.
* `Papers.«arxiv-2409.00990».two_mul_min_le_sin_pi_mul`,
  `Papers.«arxiv-2409.00990».integrableOn_sin_pi_mul_rpow_neg`,
  `Papers.«arxiv-2409.00990».memLp_deriv_density`, `Papers.«arxiv-2409.00990».exists_w1p_density`,
  `Papers.«arxiv-2409.00990».exists_wkp_two_transformedPotential`: `W^{1,p}(0, 1)` / `W^{2,p}(0, 1)`
  Sobolev regularity of `ρ` and `w = F(ρ)` for all `1 ≤ p < 2`.

## Source correspondence

* Lemma 1.1 (`\label{le4}`, `\eqref{y2}`) and Section 2, Sobolev Step 2
  (`\eqref{eq28}`–`\eqref{eq41}`): `sineBarrier`, `sineBarrier_def`, `sineBarrierResidual`,
  `sineBarrierResidual_def`, `hasDerivAt_inv_tau_potentialInv_sineBarrier`,
  `abs_deriv_inv_tau_potentialInv_sineBarrier_le`, `abs_sineBarrierResidual_le`,
  `tendstoUniformlyOn_sineBarrierResidual`, `tendsto_lpNorm_top_sineBarrierResidual`,
  `subsonicSineConst`, `subsonicSineConst_def`, `subsonicSineConst_pos`,
  `subsonicSineConst_lt_sub_one`, `subsonicSineConst_lt_dopingUpper_sub_one`,
  `IsInteriorSubsonicSolution.sine_lower_bound`, `IsInteriorSubsonicSolution.sine_bounds`,
  `IsInteriorSubsonicSolution.one_lt_of_mem_Ioo`.
* Section 1 (`\eqref{eq6}`) and Section 2 interior smoothness:
  `hasDerivAt_density_electricField_of_mem_Ioo`, `hasDerivAt_density_of_mem_Ioo`,
  `deriv_density_of_mem_Ioo`, `contDiffOn_density_Ioo`.
* Section 2, Sobolev Step 1 (`\eqref{eq18}`–`\eqref{eq27}`):
  `integrableOn_rpow_sub_one_mul_sq_deriv_density`, `memLp_rpow_sub_one_mul_deriv_density`.
* Theorem 1.1 (`\label{th1}`, `\eqref{eq12}`) and Section 2, Sobolev Step 3 (`\eqref{eq54}`):
  `two_mul_min_le_sin_pi_mul`, `integrableOn_sin_pi_mul_rpow_neg`, `memLp_deriv_density`,
  `exists_w1p_density`, `exists_wkp_two_transformedPotential`, `memLp_deriv_density_ofReal`,
  `exists_w1p_density_ofReal`, `exists_wkp_two_transformedPotential_ofReal`.

-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2409_00990

private theorem two_ne_top_sob : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num

local instance instIsFiniteMeasureIooSobolev {a d : ℝ} : IsFiniteMeasure (volume.restrict
    ((⟨Ioo a d, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) : Set ℝ)) := ⟨by simp⟩

/-! ### 0. Reusable 1D Sobolev Helpers -/

private theorem exists_w1p_of_continuousOn_Icc_hasDerivAt_Ioo {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f f' : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc (0 : ℝ) 1))
    (hf'_lp : MemLp f' p (volume.restrict (Ioo (0 : ℝ) 1)))
    (hf_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' x) x) :
    ∃ U : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ p,
      (∀ x (hx : x ∈ Icc (0 : ℝ) 1),
        f x = TauCeti.W1p.intervalRepresentativeL zero_lt_one U ⟨x, hx⟩) ∧
      (TauCeti.W1p.value U : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] f ∧
      (TauCeti.W1p.gradient U : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] f' := by
  have hf_lp : MemLp f p (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hf_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self p
  have hf_loc : LocallyIntegrableOn f (Ioo (0 : ℝ) 1) volume := fun _ _ ↦
    ⟨Ioo (0 : ℝ) 1, self_mem_nhdsWithin, hf_lp.integrable Fact.out⟩
  have hf'_loc : LocallyIntegrableOn f' (Ioo (0 : ℝ) 1) volume := fun _ _ ↦
    ⟨Ioo (0 : ℝ) 1, self_mem_nhdsWithin, hf'_lp.integrable Fact.out⟩
  have hweak_line : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ f f' 1 :=
    TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt hf_loc hf'_loc fun x hx ↦ by
      simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
        (hf_deriv x hx).hasFDerivAt.hasLineDerivAt (1 : ℝ)
  have hweak_fderiv : TauCeti.HasWeakFDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ f
      (fun x ↦ InnerProductSpace.toDual ℝ ℝ (f' x)) :=
    (Module.Basis.singleton Unit ℝ).hasWeakFDerivOn_of_forall hf_loc fun _ ↦ by
      simpa using hweak_line
  have hD_lp : MemLp (fun x ↦ InnerProductSpace.toDual ℝ ℝ (f' x)) p
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (InnerProductSpace.toDual ℝ ℝ).toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp' hf'_lp
  obtain ⟨U, hU_val, hU_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hf_lp hD_lp hweak_fderiv
  let fMap : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun t ↦ f t.1, hf_cont.domRestrict⟩
  have hU_rep : TauCeti.W1p.intervalRepresentativeL zero_lt_one U = fMap := by
    apply (TauCeti.W1p.intervalRepresentativeL_eq_iff zero_lt_one U fMap).2
    filter_upwards [hU_val, ae_restrict_mem measurableSet_Ioo] with x hx hmem
    rwa [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hmem)]
  refine ⟨U, fun x hx ↦ by rw [hU_rep]; rfl, hU_val, ?_⟩
  filter_upwards [hU_grad] with x hx
  simpa using hx

private theorem exists_w1p0_primitive_comp {g : ℝ → ℝ} {C : ℝ} (hg_cont : Continuous g)
    (hC0 : 0 ≤ C) (hg_bdd : ∀ t, ‖g t‖ ≤ C)
    {U : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2}
    (hU0 : U ∈ TauCeti.w1p0Submodule volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) :
    ∃ Φ : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
      Φ ∈ TauCeti.w1p0Submodule volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 ∧
      (TauCeti.W1p.value Φ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        (fun x ↦ ∫ r in (0 : ℝ)..(TauCeti.W1p.value U x), g r) ∧
      (TauCeti.W1p.gradient Φ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun x ↦ g (TauCeti.W1p.value U x) * TauCeti.W1p.gradient U x := by
  let G : ℝ → ℝ := fun t ↦ ∫ r in (0 : ℝ)..t, g r
  have hG_deriv : ∀ t, HasDerivAt G (g t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable _ _)
      (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
  have hG_cd : ContDiff ℝ 1 G := contDiff_one_iff_deriv.2
    ⟨fun t ↦ (hG_deriv t).differentiableAt,
      by simpa only [funext fun t ↦ (hG_deriv t).deriv] using hg_cont⟩
  have hG0 : G 0 = 0 := intervalIntegral.integral_same
  have hG_bdd : ∀ t, ‖deriv G t‖₊ ≤ C.toNNReal := fun t ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hC0, (hG_deriv t).deriv]
    exact hg_bdd t
  let Φ := TauCeti.W1p.contDiffComp two_ne_top_sob hG_cd hG_bdd hG0 U
  have hUtrace := TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule zero_lt_one hU0
  rw [TauCeti.W1p.intervalTraceL_apply] at hUtrace
  let vMap : C(Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun t ↦ G (TauCeti.W1p.intervalRepresentativeL zero_lt_one U t),
      hG_cd.continuous.comp (TauCeti.W1p.intervalRepresentativeL zero_lt_one U).continuous⟩
  have hΦ_rep : TauCeti.W1p.intervalRepresentativeL zero_lt_one Φ = vMap := by
    apply (TauCeti.W1p.intervalRepresentativeL_eq_iff zero_lt_one Φ vMap).2
    filter_upwards [TauCeti.W1p.value_contDiffComp_ae two_ne_top_sob hG_cd hG_bdd hG0 U,
      TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one U] with x hΦx hUx
    rw [hΦx, hUx]; rfl
  have hΦ0 : Φ ∈ TauCeti.w1p0Submodule volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 := by
    have hU0_l : TauCeti.W1p.intervalRepresentativeL zero_lt_one U
        ⟨0, left_mem_Icc.2 zero_le_one⟩ = 0 := congrArg Prod.fst hUtrace
    have hU0_r : TauCeti.W1p.intervalRepresentativeL zero_lt_one U
        ⟨1, right_mem_Icc.2 zero_le_one⟩ = 0 := congrArg Prod.snd hUtrace
    rw [TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero two_ne_top_sob zero_lt_one,
      TauCeti.W1p.intervalTraceL_apply, hΦ_rep]
    exact Prod.ext (by simp only [Prod.fst_zero, vMap, ContinuousMap.coe_mk, hU0_l, hG0])
      (by simp only [Prod.snd_zero, vMap, ContinuousMap.coe_mk, hU0_r, hG0])
  refine ⟨Φ, hΦ0, TauCeti.W1p.value_contDiffComp_ae two_ne_top_sob hG_cd hG_bdd hG0 U, ?_⟩
  filter_upwards [TauCeti.W1p.gradient_contDiffComp_ae two_ne_top_sob hG_cd hG_bdd hG0 U]
    with x hx
  rw [hx, (hG_deriv _).deriv, smul_eq_mul]

/-! ### 1. Sine Subsolution Barrier and Interior Strict Subsonicity -/

/-- Smooth sine subsolution barrier `u(x) = 1 / 2 + γ sin²(π x)` matching the sonic boundary
potential `1 / 2` at `x = 0` and `x = 1`. -/
def sineBarrier (γ x : ℝ) : ℝ := 1 / 2 + γ * Real.sin (Real.pi * x) ^ 2

/-- Unfolding identity for `sineBarrier`. -/
theorem sineBarrier_def (γ x : ℝ) :
    sineBarrier γ x = 1 / 2 + γ * Real.sin (Real.pi * x) ^ 2 := by rfl

/-- At `x = 0`, `sineBarrier γ 0 = 1 / 2`. -/
@[grind =] theorem sineBarrier_zero_right (γ : ℝ) : sineBarrier γ 0 = 1 / 2 := by
  simp [sineBarrier]

/-- At `x = 1`, `sineBarrier γ 1 = 1 / 2`. -/
@[grind =] theorem sineBarrier_one_right (γ : ℝ) : sineBarrier γ 1 = 1 / 2 := by
  simp [sineBarrier]

/-- At zero amplitude `γ = 0`, `sineBarrier 0 x = 1 / 2`. -/
@[grind =] theorem sineBarrier_zero_left (x : ℝ) : sineBarrier 0 x = 1 / 2 := by
  simp [sineBarrier]

/-- `sineBarrier γ` is smooth (`C^n` for every `n`) on `ℝ`. -/
theorem contDiff_sineBarrier (γ : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (sineBarrier γ) :=
  contDiff_const.add (contDiff_const.mul ((Real.contDiff_sin.comp
    (contDiff_const.mul contDiff_id)).pow 2))

/-- `sineBarrier γ` is continuous on `ℝ`. -/
theorem continuous_sineBarrier (γ : ℝ) : Continuous (sineBarrier γ) :=
  (contDiff_sineBarrier γ (n := 1)).continuous

/-- First derivative of `sineBarrier γ`: `u'(x) = 2 γ π sin(π x) cos(π x)`. -/
theorem hasDerivAt_sineBarrier (γ x : ℝ) :
    HasDerivAt (sineBarrier γ)
      (2 * γ * Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * x)) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ Real.pi * y) Real.pi x := by
    simpa only [mul_one, id_eq] using (hasDerivAt_id x).const_mul Real.pi
  have hsin : HasDerivAt (fun y : ℝ ↦ Real.sin (Real.pi * y))
      (Real.cos (Real.pi * x) * Real.pi) x := (Real.hasDerivAt_sin (Real.pi * x)).comp x hlin
  exact (((hsin.pow 2).const_mul γ).const_add (1 / 2)).congr_deriv (by ring)

/-- Classical first derivative formula for `sineBarrier γ`. -/
theorem deriv_sineBarrier (γ x : ℝ) :
    deriv (sineBarrier γ) x =
      2 * γ * Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * x) :=
  (hasDerivAt_sineBarrier γ x).deriv

/-- Second derivative of `sineBarrier γ`: `u''(x) = 2 γ π² cos(2 π x)`. -/
theorem hasDerivAt_deriv_sineBarrier (γ x : ℝ) :
    HasDerivAt (deriv (sineBarrier γ)) (2 * γ * Real.pi ^ 2 * Real.cos (2 * Real.pi * x)) x := by
  have hfun : deriv (sineBarrier γ) = fun y ↦ γ * Real.pi * Real.sin (2 * Real.pi * y) := by
    funext y
    rw [deriv_sineBarrier, show 2 * Real.pi * y = 2 * (Real.pi * y) by ring, Real.sin_two_mul]
    ring
  rw [hfun]
  have hlin : HasDerivAt (fun y : ℝ ↦ 2 * Real.pi * y) (2 * Real.pi) x := by
    simpa only [mul_one, id_eq] using (hasDerivAt_id x).const_mul (2 * Real.pi)
  have hsin : HasDerivAt (fun y : ℝ ↦ Real.sin (2 * Real.pi * y))
      (Real.cos (2 * Real.pi * x) * (2 * Real.pi)) x :=
    (Real.hasDerivAt_sin (2 * Real.pi * x)).comp x hlin
  exact (hsin.const_mul (γ * Real.pi)).congr_deriv (by ring)

/-- For `γ ≥ 0`, `1 / 2 ≤ sineBarrier γ x ≤ 1 / 2 + γ` for all `x ∈ ℝ`. -/
theorem sineBarrier_bounds {γ : ℝ} (hγ : 0 ≤ γ) (x : ℝ) :
    1 / 2 ≤ sineBarrier γ x ∧ sineBarrier γ x ≤ 1 / 2 + γ := by
  rw [sineBarrier_def]
  have h0 : 0 ≤ γ * Real.sin (Real.pi * x) ^ 2 := mul_nonneg hγ (sq_nonneg _)
  have h1 := mul_le_mul_of_nonneg_left (Real.sin_sq_le_one (Real.pi * x)) hγ
  exact ⟨by linarith, by linarith⟩

/-- Strict interior positivity `1 / 2 < sineBarrier γ x` on `(0, 1)` for `γ > 0`. -/
theorem half_lt_sineBarrier_of_mem_Ioo {γ x : ℝ} (hγ : 0 < γ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    1 / 2 < sineBarrier γ x := by
  rw [sineBarrier_def]
  have hsin := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1)
    (mul_lt_of_lt_one_right Real.pi_pos hx.2)
  linarith [mul_pos hγ (sq_pos_of_pos hsin)]

private theorem potentialF_two_sub_half_pos : 0 < potentialF 2 - 1 / 2 :=
  sub_pos.2 ((half_lt_potentialF_iff (by norm_num)).2 (by norm_num))

private theorem potentialF_two_sub_half_le_one : potentialF 2 - 1 / 2 ≤ 1 :=
  (potentialF_sub_half_le_sq (ρ := 2) (by norm_num)).trans_eq (by ring)

/-- Interior differentiability of `y ↦ 1 / (τ * potentialInv (sineBarrier γ y))` at every
`x ∈ (0, 1)` when `τ ≠ 0` and `γ > 0`. -/
theorem hasDerivAt_inv_tau_potentialInv_sineBarrier {τ γ x : ℝ} (hτ : τ ≠ 0) (hγ : 0 < γ)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun y ↦ 1 / (τ * potentialInv (sineBarrier γ y)))
      (-(deriv potentialInv (sineBarrier γ x) * deriv (sineBarrier γ) x) /
        (τ * potentialInv (sineBarrier γ x) ^ 2)) x := by
  have hu : 1 / 2 < sineBarrier γ x := half_lt_sineBarrier_of_mem_Ioo hγ hx
  have hf_at : HasDerivAt potentialInv (deriv potentialInv (sineBarrier γ x)) (sineBarrier γ x) :=
    (hasDerivAt_potentialInv hu).congr_deriv (deriv_potentialInv hu).symm
  have hcomp : HasDerivAt (fun y ↦ τ * potentialInv (sineBarrier γ y))
      (τ * (deriv potentialInv (sineBarrier γ x) * deriv (sineBarrier γ) x)) x :=
    (hf_at.comp x ((hasDerivAt_sineBarrier γ x).congr_deriv
      (deriv_sineBarrier γ x).symm)).const_mul τ
  have hinv := hcomp.fun_inv (mul_ne_zero hτ (zero_lt_one.trans_le (one_le_potentialInv _)).ne')
  rw [show (fun y ↦ (τ * potentialInv (sineBarrier γ y))⁻¹) =
      fun y ↦ 1 / (τ * potentialInv (sineBarrier γ y)) by funext y; simp [one_div]] at hinv
  exact hinv.congr_deriv (by field_simp)

/-- Uniform interior derivative bound on `(0, 1)` for `0 < τ` and
`0 < γ ≤ potentialF 2 - 1 / 2`:
`|(1 / (τ f(sineBarrier γ)))'(x)| ≤ (8 π / τ) √γ`. -/
theorem abs_deriv_inv_tau_potentialInv_sineBarrier_le {τ γ x : ℝ} (hτ : 0 < τ) (hγ : 0 < γ)
    (hγ2 : γ ≤ potentialF 2 - 1 / 2) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    |deriv (fun y ↦ 1 / (τ * potentialInv (sineBarrier γ y))) x| ≤
      (8 * Real.pi / τ) * Real.sqrt γ := by
  rw [(hasDerivAt_inv_tau_potentialInv_sineBarrier hτ.ne' hγ hx).deriv]
  have hu : 1 / 2 < sineBarrier γ x := half_lt_sineBarrier_of_mem_Ioo hγ hx
  have hu2 : sineBarrier γ x ≤ potentialF 2 := by linarith [(sineBarrier_bounds hγ.le x).2]
  have hρ1 : 1 < potentialInv (sineBarrier γ x) := one_lt_potentialInv_iff.2 hu
  have hf'_pos : 0 ≤ deriv potentialInv (sineBarrier γ x) := by
    rw [deriv_potentialInv hu]
    have : 0 < potentialInv (sineBarrier γ x) - 1 := sub_pos.2 hρ1
    positivity
  have hf'_le : deriv potentialInv (sineBarrier γ x) ≤
      4 / Real.sqrt (sineBarrier γ x - 1 / 2) :=
    (deriv_potentialInv_le hu (B := 2) (by norm_num) hu2).trans_eq (by ring)
  have hsin_pos : 0 < Real.sin (Real.pi * x) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1)
      (mul_lt_of_lt_one_right Real.pi_pos hx.2)
  have hsqrt_u : Real.sqrt (sineBarrier γ x - 1 / 2) =
      Real.sqrt γ * Real.sin (Real.pi * x) := by
    rw [sineBarrier_def, add_sub_cancel_left, Real.sqrt_mul hγ.le, Real.sqrt_sq hsin_pos.le]
  have hden_ge : τ ≤ τ * potentialInv (sineBarrier γ x) ^ 2 := by
    have : 1 ≤ potentialInv (sineBarrier γ x) ^ 2 := one_le_pow₀ hρ1.le
    nlinarith
  have habs_ux : |deriv (sineBarrier γ) x| ≤ 2 * γ * Real.pi * Real.sin (Real.pi * x) := by
    rw [deriv_sineBarrier,
      show 2 * γ * Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * x) =
        (2 * γ * Real.pi * Real.sin (Real.pi * x)) * Real.cos (Real.pi * x) by ring,
      abs_mul, abs_of_pos (by positivity)]
    exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)).trans_eq (mul_one _)
  rw [abs_div, abs_neg, abs_mul, abs_of_nonneg hf'_pos, abs_of_pos (lt_of_lt_of_le hτ hden_ge)]
  have hγ_div_sqrt : γ / Real.sqrt γ = Real.sqrt γ := by
    rw [div_eq_iff (Real.sqrt_pos.2 hγ).ne', Real.mul_self_sqrt hγ.le]
  have hprod_le : deriv potentialInv (sineBarrier γ x) * |deriv (sineBarrier γ) x| ≤
      8 * Real.pi * Real.sqrt γ := by
    calc deriv potentialInv (sineBarrier γ x) * |deriv (sineBarrier γ) x|
        ≤ (4 / (Real.sqrt γ * Real.sin (Real.pi * x))) *
            (2 * γ * Real.pi * Real.sin (Real.pi * x)) := by
          rw [← hsqrt_u]
          exact mul_le_mul hf'_le habs_ux (abs_nonneg _) (by rw [hsqrt_u]; positivity)
      _ = 8 * Real.pi * (γ / Real.sqrt γ) := by
          have := hsin_pos.ne'; have := (Real.sqrt_pos.2 hγ).ne'; field_simp; ring
      _ = 8 * Real.pi * Real.sqrt γ := by rw [hγ_div_sqrt]
  calc deriv potentialInv (sineBarrier γ x) * |deriv (sineBarrier γ) x| /
        (τ * potentialInv (sineBarrier γ x) ^ 2)
      ≤ (8 * Real.pi * Real.sqrt γ) / (τ * potentialInv (sineBarrier γ x) ^ 2) :=
        div_le_div_of_nonneg_right hprod_le (by positivity)
    _ ≤ (8 * Real.pi * Real.sqrt γ) / τ := div_le_div_of_nonneg_left (by positivity) hτ hden_ge
    _ = (8 * Real.pi / τ) * Real.sqrt γ := by ring

/-- Transformed elliptic residual `g(γ, x) = u''(x) - (f(u(x)) - 1) + (1 / (τ f(u(x))))'(x)`
of `u = sineBarrier γ`. -/
def sineBarrierResidual (τ γ x : ℝ) : ℝ :=
  2 * γ * Real.pi ^ 2 * Real.cos (2 * Real.pi * x) - (potentialInv (sineBarrier γ x) - 1) +
    deriv (fun y ↦ 1 / (τ * potentialInv (sineBarrier γ y))) x

/-- Unfolding identity for `sineBarrierResidual`. -/
theorem sineBarrierResidual_def (τ γ x : ℝ) :
    sineBarrierResidual τ γ x =
      2 * γ * Real.pi ^ 2 * Real.cos (2 * Real.pi * x) - (potentialInv (sineBarrier γ x) - 1) +
        deriv (fun y ↦ 1 / (τ * potentialInv (sineBarrier γ y))) x := by rfl

/-- Explicit quantitative uniform bound on `sineBarrierResidual τ γ x` across `(0, 1)` for
`0 < τ` and `0 < γ ≤ potentialF 2 - 1 / 2`:
`|g(γ, x)| ≤ (2 π² + 3 + 8 π / τ) √γ`. -/
theorem abs_sineBarrierResidual_le {τ γ x : ℝ} (hτ : 0 < τ) (hγ : 0 < γ)
    (hγ2 : γ ≤ potentialF 2 - 1 / 2) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    |sineBarrierResidual τ γ x| ≤ (2 * Real.pi ^ 2 + 3 + 8 * Real.pi / τ) * Real.sqrt γ := by
  have hγ_le_sqrt : γ ≤ Real.sqrt γ := by
    have h1 : Real.sqrt γ ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (hγ2.trans potentialF_two_sub_half_le_one)
    calc γ = Real.sqrt γ * Real.sqrt γ := (Real.mul_self_sqrt hγ.le).symm
      _ ≤ 1 * Real.sqrt γ := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
      _ = Real.sqrt γ := one_mul _
  have hterm1 : |2 * γ * Real.pi ^ 2 * Real.cos (2 * Real.pi * x)| ≤
      2 * Real.pi ^ 2 * Real.sqrt γ := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * γ * Real.pi ^ 2)]
    calc 2 * γ * Real.pi ^ 2 * |Real.cos (2 * Real.pi * x)|
        ≤ 2 * γ * Real.pi ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
      _ = 2 * Real.pi ^ 2 * γ := by ring
      _ ≤ 2 * Real.pi ^ 2 * Real.sqrt γ := mul_le_mul_of_nonneg_left hγ_le_sqrt (by positivity)
  have hu_bounds := sineBarrier_bounds hγ.le x
  have hterm2 : |potentialInv (sineBarrier γ x) - 1| ≤ 3 * Real.sqrt γ := by
    rw [abs_of_nonneg (sub_nonneg.2 (one_le_potentialInv _))]
    have hsq := potentialInv_sub_one_le_sqrt hu_bounds.1 (B := 2) (by norm_num)
      (by linarith [hu_bounds.2])
    have h16_3 : Real.sqrt (2 * (2 : ℝ) ^ 3 / (2 + 1)) ≤ 3 := by
      rw [show (3 : ℝ) = Real.sqrt (3 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_le_sqrt (by norm_num)
    exact hsq.trans (mul_le_mul h16_3 (Real.sqrt_le_sqrt (by linarith [hu_bounds.2]))
      (Real.sqrt_nonneg _) (by norm_num))
  have hterm3 := abs_deriv_inv_tau_potentialInv_sineBarrier_le hτ hγ hγ2 hx
  rw [sineBarrierResidual_def]
  linarith [abs_add_le
      (2 * γ * Real.pi ^ 2 * Real.cos (2 * Real.pi * x) - (potentialInv (sineBarrier γ x) - 1))
      (deriv (fun y ↦ 1 / (τ * potentialInv (sineBarrier γ y))) x),
    abs_sub (2 * γ * Real.pi ^ 2 * Real.cos (2 * Real.pi * x))
      (potentialInv (sineBarrier γ x) - 1)]

/-- Uniform convergence `g(γ, ·) → 0` on `(0, 1)` as `γ → 0⁺`. -/
theorem tendstoUniformlyOn_sineBarrierResidual {τ : ℝ} (hτ : 0 < τ) :
    TendstoUniformlyOn (fun γ x ↦ sineBarrierResidual τ γ x) 0
      (𝓝[>] (0 : ℝ)) (Set.Ioo (0 : ℝ) 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set C := 2 * Real.pi ^ 2 + 3 + 8 * Real.pi / τ
  have htend : Tendsto (fun γ : ℝ ↦ C * Real.sqrt γ) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds).const_mul C
  have hev1 : ∀ᶠ γ : ℝ in 𝓝[>] 0, 0 < γ ∧ γ ≤ potentialF 2 - 1 / 2 :=
    Filter.inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (Iic_mem_nhds potentialF_two_sub_half_pos))
  filter_upwards [hev1, htend.eventually (Iio_mem_nhds hε)] with γ ⟨hγ0, hγ2⟩ hγε x hx
  rw [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg]
  exact (abs_sineBarrierResidual_le hτ hγ0 hγ2 hx).trans_lt hγε

/-- Convergence in `L^∞(0, 1)` norm of `sineBarrierResidual τ γ` to `0` as `γ → 0⁺`. -/
theorem tendsto_lpNorm_top_sineBarrierResidual {τ : ℝ} (hτ : 0 < τ) :
    Filter.Tendsto
      (fun γ ↦ lpNorm (sineBarrierResidual τ γ) ⊤
        (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set C := 2 * Real.pi ^ 2 + 3 + 8 * Real.pi / τ
  have htend : Tendsto (fun γ : ℝ ↦ C * Real.sqrt γ) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds).const_mul C
  have hev1 : ∀ᶠ γ : ℝ in 𝓝[>] 0, 0 < γ ∧ γ ≤ potentialF 2 - 1 / 2 :=
    Filter.inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (Iic_mem_nhds potentialF_two_sub_half_pos))
  filter_upwards [hev1, htend.eventually (Iio_mem_nhds hε)] with γ ⟨hγ0, hγ2⟩ hγε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg lpNorm_nonneg]
  by_cases hm : AEStronglyMeasurable (sineBarrierResidual τ γ)
      (volume.restrict (Ioo (0 : ℝ) 1))
  · rw [← toReal_eLpNorm, eLpNorm_exponent_top hm]
    have hbd : eLpNormEssSup (sineBarrierResidual τ γ) (volume.restrict (Ioo (0 : ℝ) 1)) ≤
        ENNReal.ofReal (C * Real.sqrt γ) := by
      refine essSup_le_of_ae_le _ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (abs_sineBarrierResidual_le hτ hγ0 hγ2 hx)
    exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hbd).trans_eq
      (ENNReal.toReal_ofReal (by positivity))).trans_lt hγε
  · rw [lpNorm_of_not_aestronglyMeasurable hm]
    exact hε

/-- Explicit positive sine-barrier amplitude `m(τ, b̲)` depending only on `(τ, b̲)` such that
`u(x) = 1 / 2 + m(τ, b̲)² sin²(π x)` is a strict subsolution on `(0, 1)` whenever `τ > 0` and
`b̲ > 1`. -/
def subsonicSineConst (τ bLower : ℝ) : ℝ :=
  min (Real.sqrt (potentialF 2 - 1 / 2))
    ((bLower - 1) / (2 * Real.pi ^ 2 + 4 + 8 * Real.pi / τ))

/-- Unfolding identity for `subsonicSineConst`. -/
theorem subsonicSineConst_def (τ bLower : ℝ) :
    subsonicSineConst τ bLower =
      min (Real.sqrt (potentialF 2 - 1 / 2))
        ((bLower - 1) / (2 * Real.pi ^ 2 + 4 + 8 * Real.pi / τ)) := by rfl

/-- Positivity `0 < subsonicSineConst τ bLower` for `τ > 0` and `1 < bLower`. -/
theorem subsonicSineConst_pos {τ bLower : ℝ} (hτ : 0 < τ) (hb : 1 < bLower) :
    0 < subsonicSineConst τ bLower :=
  lt_min (Real.sqrt_pos.2 potentialF_two_sub_half_pos)
    (div_pos (sub_pos.2 hb) (by positivity))

/-- Strict upper bound `subsonicSineConst τ bLower < bLower - 1` for `τ > 0` and `1 < bLower`. -/
theorem subsonicSineConst_lt_sub_one {τ bLower : ℝ} (hτ : 0 < τ) (hb : 1 < bLower) :
    subsonicSineConst τ bLower < bLower - 1 := by
  have hden_gt : 1 < 2 * Real.pi ^ 2 + 4 + 8 * Real.pi / τ := by
    have : 0 < 2 * Real.pi ^ 2 + 8 * Real.pi / τ := by positivity
    linarith
  exact (min_le_right _ _).trans_lt (div_lt_self (sub_pos.2 hb) hden_gt)

/-- For any subsonic doping profile `b ∈ L^∞(0, 1)` with `1 < dopingLower b`,
`subsonicSineConst τ (dopingLower b) < dopingUpper b - 1`. -/
theorem subsonicSineConst_lt_dopingUpper_sub_one {τ : ℝ} {b : ℝ → ℝ}
    (hτ : 0 < τ) (hb : MemLp b ⊤ (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hsub : 1 < dopingLower b) :
    subsonicSineConst τ (dopingLower b) < dopingUpper b - 1 :=
  (subsonicSineConst_lt_sub_one hτ hsub).trans_le
    (sub_le_sub_right (dopingLower_le_dopingUpper hb) 1)

/-- **Interior sine lower bound**: for `τ > 0` and any subsonic doping profile `b ∈ L^∞(0, 1)`
with `1 < dopingLower b`, every interior subsonic weak solution `ρ` satisfies
`1 + subsonicSineConst τ (dopingLower b) * sin(π x) ≤ ρ(x)` for all `x ∈ [0, 1]`. -/
theorem IsInteriorSubsonicSolution.sine_lower_bound {τ : ℝ} {b ρ : ℝ → ℝ}
    (hτ : 0 < τ) (hb : MemLp b ⊤ (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hsub : 1 < dopingLower b) (hsol : IsInteriorSubsonicSolution τ b ρ) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1,
      1 + subsonicSineConst τ (dopingLower b) * Real.sin (Real.pi * x) ≤ ρ x := by
  set m := subsonicSineConst τ (dopingLower b)
  have hm_pos : 0 < m := subsonicSineConst_pos hτ hsub
  set γ₀ := m ^ 2
  have hγ₀_pos : 0 < γ₀ := sq_pos_of_pos hm_pos
  have hsqrt_γ₀ : Real.sqrt γ₀ = m := Real.sqrt_sq hm_pos.le
  have hγ₀_le : γ₀ ≤ potentialF 2 - 1 / 2 :=
    (pow_le_pow_left₀ hm_pos.le (min_le_left _ _) 2).trans_eq
      (Real.sq_sqrt potentialF_two_sub_half_pos.le)
  have hres_le_b : (2 * Real.pi ^ 2 + 3 + 8 * Real.pi / τ) * Real.sqrt γ₀ ≤
      dopingLower b - 1 := by
    rw [hsqrt_γ₀]
    set D := 2 * Real.pi ^ 2 + 4 + 8 * Real.pi / τ
    have hD_pos : 0 < D := by positivity
    calc (2 * Real.pi ^ 2 + 3 + 8 * Real.pi / τ) * m
        ≤ D * m := mul_le_mul_of_nonneg_right (by dsimp [D]; linarith) hm_pos.le
      _ ≤ D * ((dopingLower b - 1) / D) := mul_le_mul_of_nonneg_left (min_le_right _ _) hD_pos.le
      _ = dopingLower b - 1 := mul_div_cancel₀ _ hD_pos.ne'
  set u := sineBarrier γ₀
  set w := transformedPotential ρ
  have hw_sol : IsTransformedWeakSolution τ b w := hsol.isTransformedWeakSolution
  have hw_cont : ContinuousOn w (Icc (0 : ℝ) 1) := hw_sol.continuousOn
  obtain ⟨hw_half, hw0, hw1, W, _, hWrep, hweak⟩ := (isTransformedWeakSolution_def τ b w).mp hw_sol
  have hu_cont : ContinuousOn u (Icc (0 : ℝ) 1) := (continuous_sineBarrier γ₀).continuousOn
  have hu_half : ∀ x ∈ Icc (0 : ℝ) 1, 1 / 2 ≤ u x := fun x _ ↦ (sineBarrier_bounds hγ₀_pos.le x).1
  have hdu_cont : Continuous (deriv u) := by
    have hc : Continuous fun x ↦
        2 * γ₀ * Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * x) := by fun_prop
    dsimp only [u]
    rwa [funext (deriv_sineBarrier γ₀)]
  obtain ⟨U, hUrep, _, hUgrad⟩ := exists_w1p_of_continuousOn_Icc_hasDerivAt_Ioo (p := 2)
    (hu_cont.sub continuousOn_const)
    (hdu_cont.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2)
    (fun x _ ↦ ((hasDerivAt_sineBarrier γ₀ x).congr_deriv
      (deriv_sineBarrier γ₀ x).symm).sub_const (1 / 2))
  let flux : ℝ → ℝ := fun x ↦ deriv u x + 1 / (τ * potentialInv (u x))
  let flux' : ℝ → ℝ := fun x ↦
    2 * γ₀ * Real.pi ^ 2 * Real.cos (2 * Real.pi * x) +
      deriv (fun y ↦ 1 / (τ * potentialInv (u y))) x
  have hflux_cont : ContinuousOn flux (Icc (0 : ℝ) 1) := by
    have hc2 : Continuous fun x ↦ 1 / (τ * potentialInv (u x)) :=
      continuous_const.div (continuous_const.mul
        (continuous_potentialInv.comp (continuous_sineBarrier γ₀))) fun x ↦
        mul_ne_zero hτ.ne' (zero_lt_one.trans_le (one_le_potentialInv _)).ne'
    exact (hdu_cont.add hc2).continuousOn
  have hflux'_lp : MemLp flux' 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have hc1 : ContinuousOn (fun x : ℝ ↦ 2 * γ₀ * Real.pi ^ 2 * Real.cos (2 * Real.pi * x))
        (Ioo 0 1) := (by fun_prop : Continuous _).continuousOn
    have hcd_f : ContDiffOn ℝ 1 (fun y ↦ potentialInv (u y)) (Ioo 0 1) :=
      contDiffOn_potentialInv_Ioi.comp (contDiff_sineBarrier γ₀ (n := 1)).contDiffOn
        fun x hx ↦ half_lt_sineBarrier_of_mem_Ioo hγ₀_pos hx
    have hcd_inv : ContDiffOn ℝ 1 (fun y ↦ 1 / (τ * potentialInv (u y))) (Ioo 0 1) :=
      contDiffOn_const.div (contDiffOn_const.mul hcd_f) fun x _ ↦
        mul_ne_zero hτ.ne' (zero_lt_one.trans_le (one_le_potentialInv _)).ne'
    refine (memLp_const (2 * γ₀ * Real.pi ^ 2 + (8 * Real.pi / τ) * Real.sqrt γ₀)).mono'
      ((hc1.add (hcd_inv.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl)).aestronglyMeasurable
        measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_eq_abs]; dsimp [flux']
    have hb1 : |2 * γ₀ * Real.pi ^ 2 * Real.cos (2 * Real.pi * x)| ≤ 2 * γ₀ * Real.pi ^ 2 := by
      rw [abs_mul, abs_of_pos (by positivity)]
      exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)).trans_eq (mul_one _)
    exact (abs_add_le _ _).trans
      (add_le_add hb1 (abs_deriv_inv_tau_potentialInv_sineBarrier_le hτ hγ₀_pos hγ₀_le hx))
  obtain ⟨Flux, hFlux_rep, _, hFlux_grad⟩ :=
    exists_w1p_of_continuousOn_Icc_hasDerivAt_Ioo (p := 2) hflux_cont hflux'_lp fun x hx ↦ by
      have hd2 := hasDerivAt_inv_tau_potentialInv_sineBarrier hτ.ne' hγ₀_pos hx
      exact (hasDerivAt_deriv_sineBarrier γ₀ x).add (hd2.congr_deriv hd2.deriv.symm)
  have hu_le_w : ∀ x ∈ Icc (0 : ℝ) 1, u x ≤ w x := by
    refine degenerate_elliptic_comparison zero_lt_one hτ hu_cont hw_cont hu_half hw_half
      (by simp [u, sineBarrier_zero_right, hw0]) (by simp [u, sineBarrier_one_right, hw1]) (U - W)
      (fun x hx ↦ by
        rw [map_sub, ContinuousMap.sub_apply, ← hUrep x hx, ← hWrep x hx]
        dsimp only [Pi.sub_apply]; ring)
      fun φ hφ0 hφ_nonneg ↦ ?_
    have hibp := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub zero_lt_one Flux φ
    have hφtrace := TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule zero_lt_one hφ0
    rw [hφtrace, Prod.fst_zero, Prod.snd_zero, mul_zero, mul_zero, sub_self, zero_sub,
      intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at hibp
    have hU_sub : (∫ x in Ioo (0 : ℝ) 1,
        (TauCeti.W1p.gradient U x + 1 / (τ * potentialInv (u x))) * TauCeti.W1p.gradient φ x) =
        -∫ x in Ioo (0 : ℝ) 1, flux' x * TauCeti.W1p.value φ x := by
      have h1 : (∫ x in Ioo (0 : ℝ) 1,
          (TauCeti.W1p.gradient U x + 1 / (τ * potentialInv (u x))) * TauCeti.W1p.gradient φ x) =
          ∫ x in Ioo (0 : ℝ) 1,
            TauCeti.W1p.intervalRepresentativeL zero_lt_one Flux (projIcc 0 1 zero_le_one x) *
              TauCeti.W1p.gradient φ x := by
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards [hUgrad, ae_restrict_mem measurableSet_Ioo] with x hUg hmem
        have hxicc : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hmem
        rw [hUg, projIcc_of_mem zero_le_one hxicc, ← hFlux_rep x hxicc]
      have h2 : (∫ x in Ioo (0 : ℝ) 1,
          TauCeti.W1p.gradient Flux x *
            TauCeti.W1p.intervalRepresentativeL zero_lt_one φ (projIcc 0 1 zero_le_one x)) =
          ∫ x in Ioo (0 : ℝ) 1, flux' x * TauCeti.W1p.value φ x := by
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards [hFlux_grad,
          TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one φ] with x hFg hφv
        rw [hFg, ← hφv]
      rw [h1, hibp, h2]
    let μ₀ := volume.restrict (Ioo (0 : ℝ) 1)
    have hint_grad : ∀ (V : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) (v : ℝ → ℝ),
        ContinuousOn v (Icc (0 : ℝ) 1) → Integrable (fun x ↦
          (TauCeti.W1p.gradient V x + 1 / (τ * potentialInv (v x))) * TauCeti.W1p.gradient φ x)
            μ₀ := fun V v hv ↦ by
      have h1 := (Lp.memLp (TauCeti.W1p.gradient V)).integrable_mul
        (Lp.memLp (TauCeti.W1p.gradient φ))
      have hc : ContinuousOn (fun x ↦ 1 / (τ * potentialInv (v x))) (Icc 0 1) :=
        continuousOn_const.div
          (continuousOn_const.mul (continuous_potentialInv.comp_continuousOn hv))
          fun x _ ↦ mul_ne_zero hτ.ne' (zero_lt_one.trans_le (one_le_potentialInv _)).ne'
      exact (h1.add ((hc.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
        Ioo_subset_Icc_self 2).integrable_mul (Lp.memLp (TauCeti.W1p.gradient φ)))).congr
        (Eventually.of_forall fun x ↦ by dsimp; ring)
    have hint_reac : ∀ v : ℝ → ℝ, ContinuousOn v (Icc (0 : ℝ) 1) →
        Integrable (fun x ↦ (potentialInv (v x) - b x) * TauCeti.W1p.value φ x) μ₀ := fun v hv ↦
      (((continuous_potentialInv.comp_continuousOn hv).memLp_restrict_of_subset_isCompact
        isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2).sub
        (hb.mono_exponent (by norm_num))).integrable_mul (Lp.memLp (TauCeti.W1p.value φ))
    have hint_flux'φ : Integrable (fun x ↦ flux' x * TauCeti.W1p.value φ x) μ₀ :=
      hflux'_lp.integrable_mul (Lp.memLp (TauCeti.W1p.value φ))
    have hu_weak_le : (∫ x, (TauCeti.W1p.gradient U x + 1 / (τ * potentialInv (u x))) *
          TauCeti.W1p.gradient φ x ∂μ₀) +
        (∫ x, (potentialInv (u x) - b x) * TauCeti.W1p.value φ x ∂μ₀) ≤ 0 := by
      rw [hU_sub, ← MeasureTheory.integral_neg,
        ← integral_add hint_flux'φ.fun_neg (hint_reac u hu_cont)]
      refine integral_nonpos_of_ae ?_
      filter_upwards [ae_dopingLower_le hb, hφ_nonneg, ae_restrict_mem measurableSet_Ioo]
        with x hbx hφx hx
      have hge := (neg_le_neg hres_le_b).trans
        (neg_le_of_abs_le (abs_sineBarrierResidual_le hτ hγ₀_pos hγ₀_le hx))
      rw [show -(flux' x * TauCeti.W1p.value φ x) +
          (potentialInv (u x) - b x) * TauCeti.W1p.value φ x =
          -(sineBarrierResidual τ γ₀ x - 1 + b x) * TauCeti.W1p.value φ x by
        dsimp [flux', sineBarrierResidual, u]; ring]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by linarith)) hφx
    have hsplit1 : (∫ x, (TauCeti.W1p.gradient (U - W) x +
          (1 / (τ * potentialInv (u x)) - 1 / (τ * potentialInv (w x)))) *
          TauCeti.W1p.gradient φ x ∂μ₀) =
        (∫ x, (TauCeti.W1p.gradient U x + 1 / (τ * potentialInv (u x))) *
          TauCeti.W1p.gradient φ x ∂μ₀) -
        (∫ x, (TauCeti.W1p.gradient W x + 1 / (τ * potentialInv (w x))) *
          TauCeti.W1p.gradient φ x ∂μ₀) := by
      rw [← integral_sub (hint_grad U u hu_cont) (hint_grad W w hw_cont)]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [show (TauCeti.W1p.gradient (U - W) : ℝ → ℝ) =ᵐ[μ₀]
          ⇑(TauCeti.W1p.gradient U) - ⇑(TauCeti.W1p.gradient W) by
        rw [TauCeti.W1p.gradient_sub U W]; exact Lp.coeFn_sub _ _] with x hxg
      rw [hxg]; dsimp; ring
    have hsplit2 : (∫ x, (potentialInv (u x) - potentialInv (w x)) * TauCeti.W1p.value φ x ∂μ₀) =
        (∫ x, (potentialInv (u x) - b x) * TauCeti.W1p.value φ x ∂μ₀) -
        (∫ x, (potentialInv (w x) - b x) * TauCeti.W1p.value φ x ∂μ₀) := by
      rw [← integral_sub (hint_reac u hu_cont) (hint_reac w hw_cont)]
      exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
    change _ + _ ≤ 0
    rw [hsplit1, hsplit2]
    linarith [hweak φ hφ0, hu_weak_le]
  intro x hx
  obtain ⟨hρ1, _⟩ := hsol.bounds hτ hb hsub x hx
  have hfu_le : potentialInv (u x) ≤ ρ x := by
    simpa only [w, transformedPotential_apply, potentialInv_potentialF hρ1] using
      monotone_potentialInv (hu_le_w x hx)
  have hsqrt_le := sqrt_sub_half_le_potentialInv_sub_one (hu_half x hx)
  have hsin_nonneg := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hx.1)
    (mul_le_of_le_one_right Real.pi_pos.le hx.2)
  have hsqrt_eq : Real.sqrt (u x - 1 / 2) = m * Real.sin (Real.pi * x) := by
    dsimp [u, sineBarrier, γ₀]
    rw [add_sub_cancel_left, ← mul_pow, Real.sqrt_sq (mul_nonneg hm_pos.le hsin_nonneg)]
  linarith

/-- Two-sided density bounds `1 + subsonicSineConst τ (dopingLower b) * sin(π x) ≤ ρ(x) ≤ b̄` on
`[0, 1]`. -/
theorem IsInteriorSubsonicSolution.sine_bounds {τ : ℝ} {b ρ : ℝ → ℝ}
    (hτ : 0 < τ) (hb : MemLp b ⊤ (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hsub : 1 < dopingLower b) (hsol : IsInteriorSubsonicSolution τ b ρ) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1,
      1 + subsonicSineConst τ (dopingLower b) * Real.sin (Real.pi * x) ≤ ρ x ∧
      ρ x ≤ dopingUpper b :=
  fun x hx ↦ ⟨hsol.sine_lower_bound hτ hb hsub x hx, hsol.le_dopingUpper hτ hb hsub x hx⟩

/-- **Strict interior subsonicity**: for `τ > 0` and `1 < dopingLower b`, every interior subsonic
weak solution `ρ` satisfies `1 < ρ(x)` at every interior point `x ∈ (0, 1)`. -/
theorem IsInteriorSubsonicSolution.one_lt_of_mem_Ioo {τ : ℝ} {b ρ : ℝ → ℝ}
    (hτ : 0 < τ) (hb : MemLp b ⊤ (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hsub : 1 < dopingLower b) (hsol : IsInteriorSubsonicSolution τ b ρ) :
    ∀ x ∈ Set.Ioo (0 : ℝ) 1, 1 < ρ x := by
  intro x hx
  have hlow := hsol.sine_lower_bound hτ hb hsub x (Ioo_subset_Icc_self hx)
  have hprod : 0 < subsonicSineConst τ (dopingLower b) * Real.sin (Real.pi * x) :=
    mul_pos (subsonicSineConst_pos hτ hsub)
      (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1)
        (mul_lt_of_lt_one_right Real.pi_pos hx.2))
  linarith

/-! ### 2. Interior `C¹(0, 1)` Regularity of the Density `ρ` -/

/-- Classical interior derivative of `ρ` at every `x ∈ (0, 1)` in terms of `electricFieldFun`:
`ρ'(x) = (ρ(x)³ / ((ρ(x) + 1)(ρ(x) - 1))) (E(x) - 1 / (τ ρ(x)))`. -/
theorem hasDerivAt_density_electricField_of_mem_Ioo {τ : ℝ} {b ρ : ℝ → ℝ}
    (hτ : 0 < τ) (hb : MemLp b ⊤ (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hsub : 1 < dopingLower b) (hsol : IsInteriorSubsonicSolution τ b ρ)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt ρ
      (ρ x ^ 3 / ((ρ x + 1) * (ρ x - 1)) * (electricFieldFun τ b ρ x - 1 / (τ * ρ x))) x := by
  have hb2 : MemLp b 2 (volume.restrict (Ioo (0 : ℝ) 1)) := hb.mono_exponent (by norm_num)
  have hρ_gt1 : 1 < ρ x := hsol.one_lt_of_mem_Ioo hτ hb hsub x hx
  have hw_gt_half : 1 / 2 < transformedPotential ρ x := by
    rw [transformedPotential_apply]; exact (half_lt_potentialF_iff hρ_gt1.le).2 hρ_gt1
  have hinv_at : HasDerivAt potentialInv
      (ρ x ^ 3 / ((ρ x + 1) * (ρ x - 1))) (transformedPotential ρ x) := by
    simpa only [transformedPotential_apply, potentialInv_potentialF hρ_gt1.le] using
      hasDerivAt_potentialInv hw_gt_half
  obtain ⟨hρ1, _⟩ := (isInteriorSubsonicSolution_def τ b ρ).mp hsol
  refine (hinv_at.comp x
    (hasDerivAt_transformedPotential_of_mem_Ioo hτ hb2 hsol hx)).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy
  dsimp only [Function.comp_apply]
  rw [transformedPotential_apply, potentialInv_potentialF (hρ1 y hy)]

/-- Classical interior derivative of `ρ` at every `x ∈ (0, 1)` in terms of `w_x`:
`ρ'(x) = (ρ(x)³ / ((ρ(x) + 1)(ρ(x) - 1))) * derivWithin (transformedPotential ρ) [0, 1] x`. -/
theorem hasDerivAt_density_of_mem_Ioo {τ : ℝ} {b ρ : ℝ → ℝ}
    (hτ : 0 < τ) (hb : MemLp b ⊤ (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hsub : 1 < dopingLower b) (hsol : IsInteriorSubsonicSolution τ b ρ)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt ρ
      (ρ x ^ 3 / ((ρ x + 1) * (ρ x - 1)) *
        derivWithin (transformedPotential ρ) (Set.Icc (0 : ℝ) 1) x) x := by
  rw [derivWithin_transformedPotential hτ (hb.mono_exponent (by norm_num)) hsol
    (Ioo_subset_Icc_self hx)]
  exact hasDerivAt_density_electricField_of_mem_Ioo hτ hb hsub hsol hx

/-- Pointwise formula for `deriv ρ x` on `(0, 1)`. -/
theorem deriv_density_of_mem_Ioo {τ : ℝ} {b ρ : ℝ → ℝ}
    (hτ : 0 < τ) (hb : MemLp b ⊤ (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hsub : 1 < dopingLower b) (hsol : IsInteriorSubsonicSolution τ b ρ)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    deriv ρ x =
      ρ x ^ 3 / ((ρ x + 1) * (ρ x - 1)) *
        derivWithin (transformedPotential ρ) (Set.Icc (0 : ℝ) 1) x :=
  (hasDerivAt_density_of_mem_Ioo hτ hb hsub hsol hx).deriv

/-- Interior `C¹(0, 1)` regularity of every interior subsonic weak solution `ρ`. -/
theorem contDiffOn_density_Ioo {τ : ℝ} {b ρ : ℝ → ℝ}
    (hτ : 0 < τ) (hb : MemLp b ⊤ (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hsub : 1 < dopingLower b) (hsol : IsInteriorSubsonicSolution τ b ρ) :
    ContDiffOn ℝ 1 ρ (Set.Ioo (0 : ℝ) 1) := by
  have hw_cd : ContDiffOn ℝ 1 (transformedPotential ρ) (Ioo (0 : ℝ) 1) :=
    (contDiffOn_transformedPotential hτ (hb.mono_exponent (by norm_num)) hsol).mono
      Ioo_subset_Icc_self
  have hmaps : MapsTo (transformedPotential ρ) (Ioo (0 : ℝ) 1) (Ioi (1 / 2)) := fun x hx ↦ by
    have h1 := hsol.one_lt_of_mem_Ioo hτ hb hsub x hx
    rw [mem_Ioi, transformedPotential_apply]; exact (half_lt_potentialF_iff h1.le).2 h1
  refine (contDiffOn_potentialInv_Ioi.comp hw_cd hmaps).congr fun x hx ↦ ?_
  dsimp [Function.comp]
  rw [transformedPotential_apply,
    potentialInv_potentialF (hsol.one_lt_of_mem_Ioo hτ hb hsub x hx).le]

/-! ### 3. Weighted `L²(0, 1)` Gradient Estimate for `(ρ - 1)^α ρ_x` -/

private theorem gradient_sq_sub_one_ae {τ : ℝ} {b ρ : ℝ → ℝ}
    (hτ : 0 < τ) (hb : MemLp b ⊤ (volume.restrict (Ioo (0 : ℝ) 1)))
    (hsub : 1 < dopingLower b) (hsol : IsInteriorSubsonicSolution τ b ρ)
    {S : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2}
    (hSrep : ∀ x (hx : x ∈ Icc (0 : ℝ) 1),
      (ρ x - 1) ^ 2 = TauCeti.W1p.intervalRepresentativeL zero_lt_one S ⟨x, hx⟩) :
    (TauCeti.W1p.gradient S : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ 2 * (ρ x - 1) * deriv ρ x := by
  filter_upwards [ae_restrict_of_ae (s := Ioo (0 : ℝ) 1)
    (TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL zero_lt_one S),
    ae_restrict_mem measurableSet_Ioo] with x hd hx
  have hd1 : HasDerivAt (fun t ↦ (ρ t - 1) ^ 2) (TauCeti.W1p.gradient S x) x := by
    have hmem : x ∈ uIoc (0 : ℝ) 1 := by rw [uIoc_of_le zero_le_one]; exact Ioo_subset_Ioc_self hx
    refine (hd hmem).congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with t ht
    rw [projIcc_of_mem zero_le_one ht, ← hSrep t ht]
  have hρ_at : HasDerivAt ρ (deriv ρ x) x :=
    (hasDerivAt_density_of_mem_Ioo hτ hb hsub hsol hx).congr_deriv
      (deriv_density_of_mem_Ioo hτ hb hsub hsol hx).symm
  exact hd1.unique (((hρ_at.sub_const 1).pow 2).congr_deriv (by ring))

private theorem truncated_weighted_gradient_integral_le {τ : ℝ} {b ρ : ℝ → ℝ}
    (hτ : 0 < τ) (hb : MemLp b ⊤ (volume.restrict (Ioo (0 : ℝ) 1)))
    (hsub : 1 < dopingLower b) (hsol : IsInteriorSubsonicSolution τ b ρ)
    {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ) :
    let B := dopingUpper b
    let Ω_μ : Set ℝ := {y ∈ Ioo (0 : ℝ) 1 | μ < (ρ y - 1) ^ (2 * α)}
    let f_sq : ℝ → ℝ := fun y ↦ ((ρ y - 1) ^ α * deriv ρ y) ^ 2
    Integrable (Ω_μ.indicator f_sq) (volume.restrict (Ioo (0 : ℝ) 1)) ∧
    ∫ x in Ioo (0 : ℝ) 1, Ω_μ.indicator f_sq x ≤
      B ^ 4 * (B - 1) ^ (2 * α) / (4 * α) := by
  intro B Ω_μ f_sq
  have hB1 : 1 < B := one_lt_dopingUpper hb hsub
  have hB_pos : 0 < B := zero_lt_one.trans hB1
  obtain ⟨hρ1, _, _, S, hS0, hSrep, hweak⟩ := (isInteriorSubsonicSolution_def τ b ρ).mp hsol
  have hS_grad := gradient_sq_sub_one_ae hτ hb hsub hsol hSrep
  have hS_ae : (TauCeti.W1p.value S : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ (ρ x - 1) ^ 2 := by
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one S,
      ae_restrict_mem measurableSet_Ioo] with x hx hmem
    rw [hx, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hmem),
      ← hSrep x (Ioo_subset_Icc_self hmem)]
  set s₁ : ℝ := μ ^ (1 / α)
  have hs₁ : 0 < s₁ := Real.rpow_pos_of_pos hμ (1 / α)
  have hs₁_pow : s₁ ^ α = μ := by
    dsimp [s₁]; rw [← Real.rpow_mul hμ.le, one_div_mul_cancel hα.ne', Real.rpow_one]
  let S₁ := TauCeti.W1p.posPartAbove two_ne_top_sob hs₁.le S
  have hS₁0 : S₁ ∈ TauCeti.w1p0Submodule volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 :=
    TauCeti.W1p.posPartAbove_mem_w1p0Submodule two_ne_top_sob hs₁.le hS0
  have hS₁_val_ae : (TauCeti.W1p.value S₁ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ max ((ρ x - 1) ^ 2 - s₁) 0 := by
    filter_upwards [TauCeti.W1p.value_posPartAbove_ae two_ne_top_sob hs₁.le S, hS_ae]
      with x hx hSx; rw [hx, hSx]
  have hS₁_grad_ae : (TauCeti.W1p.gradient S₁ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ {y | s₁ < (ρ y - 1) ^ 2}.indicator (TauCeti.W1p.gradient S) x := by
    filter_upwards [TauCeti.W1p.gradient_posPartAbove_ae two_ne_top_sob hs₁.le S, hS_ae]
      with x hx hSx
    rw [hx]
    by_cases hgt : s₁ < TauCeti.W1p.value S x
    · have hgt' : x ∈ {y | s₁ < (ρ y - 1) ^ 2} := by simpa only [mem_ofPred_eq, ← hSx] using hgt
      rw [indicator_of_mem hgt, indicator_of_mem hgt']
    · have hgt' : x ∉ {y | s₁ < (ρ y - 1) ^ 2} := by simpa only [mem_ofPred_eq, ← hSx] using hgt
      rw [indicator_of_notMem hgt, indicator_of_notMem hgt']
  let topC : ℝ := (B - 1) ^ 2 + s₁ + 1
  let clampS : ℝ → ℝ := fun t ↦ min (max t 0 + s₁) topC
  have hclamp_cont : Continuous clampS := by fun_prop
  have hclamp_bounds : ∀ t : ℝ, s₁ ≤ clampS t ∧ clampS t ≤ topC := fun t ↦
    ⟨le_min (by linarith [le_max_right t 0]) (by dsimp [topC]; nlinarith [sq_nonneg (B - 1)]),
      min_le_right _ _⟩
  have hclamp_eq : ∀ t : ℝ, 0 ≤ t → t ≤ (B - 1) ^ 2 → clampS t = t + s₁ := fun t ht0 htB ↦ by
    dsimp [clampS, topC]; rw [max_eq_left ht0, min_eq_left (by linarith)]
  let ψ₁Deriv : ℝ → ℝ := fun t ↦ α * (clampS t) ^ (α - 1)
  have hψ₁Deriv_cont : Continuous ψ₁Deriv :=
    continuous_const.mul (hclamp_cont.rpow_const fun t ↦
      Or.inl (hs₁.trans_le (hclamp_bounds t).1).ne')
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_const.fun_mul (continuousOn_id.rpow_const fun u (hu : u ∈ Icc s₁ topC) ↦
      Or.inl (hs₁.trans_le hu.1).ne') : ContinuousOn (fun u : ℝ ↦ α * u ^ (α - 1)) (Icc s₁ topC))
  have hψ₁_norm : ∀ t, ‖ψ₁Deriv t‖ ≤ max 0 M₁ := fun t ↦
    (hM₁ (clampS t) (hclamp_bounds t)).trans (le_max_right 0 M₁)
  obtain ⟨φ_μ, hφ_μ0, hφ_val_raw, hφ_grad_ae⟩ :=
    exists_w1p0_primitive_comp hψ₁Deriv_cont (le_max_left 0 M₁) hψ₁_norm hS₁0
  have hψ₁_eq : ∀ t : ℝ, 0 ≤ t → t ≤ (B - 1) ^ 2 →
      (∫ r in (0 : ℝ)..t, ψ₁Deriv r) = (t + s₁) ^ α - μ := by
    intro t ht0 htB
    have hg : ∀ r ∈ uIcc 0 t, HasDerivAt (fun r ↦ (r + s₁) ^ α - μ) (ψ₁Deriv r) r := by
      intro r hr
      rw [uIcc_of_le ht0] at hr
      have hr_pos : 0 < r + s₁ := by linarith [hr.1]
      refine ((((hasDerivAt_id r).add_const s₁).rpow_const (p := α)
        (Or.inl hr_pos.ne')).sub_const μ).congr_deriv ?_
      dsimp [ψ₁Deriv]; rw [hclamp_eq r hr.1 (hr.2.trans htB)]; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg
      (hψ₁Deriv_cont.intervalIntegrable 0 t)
    rwa [zero_add, hs₁_pow, sub_self, sub_zero] at hftc
  let η₁Deriv : ℝ → ℝ := fun t ↦ (1 / (τ * (1 + Real.sqrt (clampS t)))) * ψ₁Deriv t
  have hη₁Deriv_cont : Continuous η₁Deriv := by
    have hden_c : Continuous fun t ↦ τ * (1 + Real.sqrt (clampS t)) := by fun_prop
    exact (continuous_const.div hden_c fun t ↦
      (mul_pos hτ (by linarith [Real.sqrt_nonneg (clampS t)])).ne').mul hψ₁Deriv_cont
  have hη₁_bdd : ∀ t, ‖η₁Deriv t‖ ≤ (1 / τ) * max 0 M₁ := fun t ↦ by
    dsimp only [η₁Deriv]
    have hden_pos : 0 < τ * (1 + Real.sqrt (clampS t)) :=
      mul_pos hτ (by linarith [Real.sqrt_nonneg (clampS t)])
    rw [norm_mul, Real.norm_of_nonneg (div_pos zero_lt_one hden_pos).le]
    exact mul_le_mul (div_le_div_of_nonneg_left zero_le_one hτ
      (by linarith [Real.sqrt_nonneg (clampS t), mul_nonneg hτ.le (Real.sqrt_nonneg (clampS t))]))
      (hψ₁_norm t) (norm_nonneg _) (by positivity)
  obtain ⟨H_μ, hH_μ0, _, hH_grad_ae⟩ :=
    exists_w1p0_primitive_comp hη₁Deriv_cont (by positivity) hη₁_bdd hS₁0
  have hφ_val_ae : (TauCeti.W1p.value φ_μ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ max ((ρ x - 1) ^ (2 * α) - μ) 0 := by
    filter_upwards [hφ_val_raw, hS₁_val_ae, ae_restrict_mem measurableSet_Ioo] with x hφv hS₁v hx
    obtain ⟨hρ_ge1, hρ_leB⟩ := hsol.bounds hτ hb hsub x (Ioo_subset_Icc_self hx)
    have hsq_le : (ρ x - 1) ^ 2 ≤ (B - 1) ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.2 hρ_ge1) (sub_le_sub_right hρ_leB 1) 2
    have hpow2 : ((ρ x - 1) ^ 2) ^ α = (ρ x - 1) ^ (2 * α) := by
      rw [← Real.rpow_natCast (ρ x - 1) 2, ← Real.rpow_mul (sub_nonneg.2 hρ_ge1)]; norm_num
    rw [hφv, hS₁v]
    by_cases hgt : s₁ < (ρ x - 1) ^ 2
    · have hμ_lt : μ < (ρ x - 1) ^ (2 * α) := by
        rw [← hs₁_pow, ← hpow2]; exact Real.rpow_lt_rpow hs₁.le hgt hα
      rw [max_eq_left (sub_nonneg.2 hgt.le), hψ₁_eq _ (sub_nonneg.2 hgt.le) (by linarith),
        sub_add_cancel, hpow2, max_eq_left (sub_nonneg.2 hμ_lt.le)]
    · have hle : (ρ x - 1) ^ 2 ≤ s₁ := not_lt.mp hgt
      have hμ_ge : (ρ x - 1) ^ (2 * α) ≤ μ := by
        rw [← hs₁_pow, ← hpow2]; exact Real.rpow_le_rpow (sq_nonneg _) hle hα.le
      rw [max_eq_right (sub_nonpos.2 hle), intervalIntegral.integral_same,
        max_eq_right (sub_nonpos.2 hμ_ge)]
  have hdrift_zero : ∫ x in Ioo (0 : ℝ) 1, 1 / (τ * ρ x) * TauCeti.W1p.gradient φ_μ x = 0 := by
    have hHint := TauCeti.W1p.intervalIntegral_gradient_eq_zero_of_mem_w1p0Submodule
      zero_le_one hH_μ0
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hHint
    refine (MeasureTheory.integral_congr_ae ?_).trans hHint
    filter_upwards [hH_grad_ae, hφ_grad_ae, hS₁_val_ae, hS₁_grad_ae,
      ae_restrict_mem measurableSet_Ioo] with x hHg hφg hS₁v hS₁g hx
    obtain ⟨hρ_ge1, hρ_leB⟩ := hsol.bounds hτ hb hsub x (Ioo_subset_Icc_self hx)
    rw [hHg, hφg]
    by_cases hgt : s₁ < (ρ x - 1) ^ 2
    · have hsq_le : (ρ x - 1) ^ 2 - s₁ ≤ (B - 1) ^ 2 := by
        have := pow_le_pow_left₀ (sub_nonneg.2 hρ_ge1) (sub_le_sub_right hρ_leB 1) 2; linarith
      rw [hS₁v, max_eq_left (sub_nonneg.2 hgt.le)]
      dsimp [η₁Deriv]
      rw [hclamp_eq _ (sub_nonneg.2 hgt.le) hsq_le, sub_add_cancel,
        Real.sqrt_sq (sub_nonneg.2 hρ_ge1), add_sub_cancel]; ring
    · have hnot : x ∉ {y | s₁ < (ρ y - 1) ^ 2} := hgt
      rw [hS₁g, indicator_of_notMem hnot, mul_zero, mul_zero, mul_zero]
  have htest := hweak φ_μ hφ_μ0
  have hint_ell : Integrable
      (fun x ↦ (ρ x + 1) / (2 * ρ x ^ 3) * TauCeti.W1p.gradient S x *
        TauCeti.W1p.gradient φ_μ x) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have hprod := (Lp.memLp (TauCeti.W1p.gradient S)).integrable_mul
      (Lp.memLp (TauCeti.W1p.gradient φ_μ))
    refine hprod.norm.mono' ?_ ?_
    · have hρc := hsol.continuousOn.mono Ioo_subset_Icc_self
      have hc : ContinuousOn (fun x ↦ (ρ x + 1) / (2 * ρ x ^ 3)) (Ioo (0 : ℝ) 1) :=
        (hρc.add continuousOn_const).div (continuousOn_const.mul (hρc.pow 3)) fun x hx ↦ by
          have : 1 ≤ ρ x := hρ1 x (Ioo_subset_Icc_self hx); positivity
      exact ((hc.aestronglyMeasurable measurableSet_Ioo).mul
        (Lp.aestronglyMeasurable _)).mul (Lp.aestronglyMeasurable _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hge1 : 1 ≤ ρ x := hρ1 x (Ioo_subset_Icc_self hx)
      have hcoef : |(ρ x + 1) / (2 * ρ x ^ 3)| ≤ 1 := by
        rw [abs_of_pos (by positivity), div_le_one (by positivity)]; nlinarith [sq_nonneg (ρ x - 1)]
      dsimp only [Pi.mul_apply]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)) (abs_nonneg _)).trans_eq (by ring)
  have hint_dr : Integrable
      (fun x ↦ 1 / (τ * ρ x) * TauCeti.W1p.gradient φ_μ x) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine (((Lp.memLp (TauCeti.W1p.gradient φ_μ)).integrable Fact.out).norm.const_mul
      (1 / τ)).mono' ?_ ?_
    · have hc : ContinuousOn (fun x ↦ 1 / (τ * ρ x)) (Ioo (0 : ℝ) 1) :=
        continuousOn_const.div (continuousOn_const.mul
          (hsol.continuousOn.mono Ioo_subset_Icc_self)) fun x hx ↦ by
          have : 1 ≤ ρ x := hρ1 x (Ioo_subset_Icc_self hx); positivity
      exact (hc.aestronglyMeasurable measurableSet_Ioo).mul (Lp.aestronglyMeasurable _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hge1 : 1 ≤ ρ x := hρ1 x (Ioo_subset_Icc_self hx)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left zero_le_one hτ (by nlinarith)) (abs_nonneg _)
  have hsplit_lhs : (∫ x in Ioo (0 : ℝ) 1,
      ((ρ x + 1) / (2 * ρ x ^ 3) * TauCeti.W1p.gradient S x + 1 / (τ * ρ x)) *
        TauCeti.W1p.gradient φ_μ x) =
      ∫ x in Ioo (0 : ℝ) 1,
        (ρ x + 1) / (2 * ρ x ^ 3) * TauCeti.W1p.gradient S x *
          TauCeti.W1p.gradient φ_μ x := by
    rw [show (∫ x in Ioo (0 : ℝ) 1,
          ((ρ x + 1) / (2 * ρ x ^ 3) * TauCeti.W1p.gradient S x + 1 / (τ * ρ x)) *
            TauCeti.W1p.gradient φ_μ x) =
        (∫ x in Ioo (0 : ℝ) 1,
          (ρ x + 1) / (2 * ρ x ^ 3) * TauCeti.W1p.gradient S x * TauCeti.W1p.gradient φ_μ x) +
        (∫ x in Ioo (0 : ℝ) 1, 1 / (τ * ρ x) * TauCeti.W1p.gradient φ_μ x) by
      rw [← integral_add hint_ell hint_dr]
      exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ by ring),
      hdrift_zero, add_zero]
  rw [hsplit_lhs] at htest
  let ell_ind : ℝ → ℝ := Ω_μ.indicator (fun y ↦ 2 * α * ((ρ y + 1) / ρ y ^ 3) * f_sq y)
  have hell_ae : (fun x ↦ (ρ x + 1) / (2 * ρ x ^ 3) * TauCeti.W1p.gradient S x *
      TauCeti.W1p.gradient φ_μ x) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] ell_ind := by
    filter_upwards [hφ_grad_ae, hS₁_val_ae, hS₁_grad_ae, hS_grad,
      ae_restrict_mem measurableSet_Ioo] with x hφg hS₁v hS₁g hSg hx
    obtain ⟨hρ_ge1, hρ_leB⟩ := hsol.bounds hτ hb hsub x (Ioo_subset_Icc_self hx)
    have hpow2 : ((ρ x - 1) ^ 2) ^ α = (ρ x - 1) ^ (2 * α) := by
      rw [← Real.rpow_natCast (ρ x - 1) 2, ← Real.rpow_mul (sub_nonneg.2 hρ_ge1)]; norm_num
    have hiff : s₁ < (ρ x - 1) ^ 2 ↔ x ∈ Ω_μ := by
      simp only [Ω_μ, mem_sep_iff, hx, true_and]
      rw [← hs₁_pow, ← hpow2]
      exact (Real.rpow_lt_rpow_iff hs₁.le (sq_nonneg _) hα).symm
    rw [hφg]
    dsimp only [ell_ind]
    by_cases hgt : s₁ < (ρ x - 1) ^ 2
    · have hxΩ : x ∈ Ω_μ := hiff.mp hgt
      have hxS : x ∈ {y | s₁ < (ρ y - 1) ^ 2} := hgt
      have hsq_le : (ρ x - 1) ^ 2 - s₁ ≤ (B - 1) ^ 2 := by
        have := pow_le_pow_left₀ (sub_nonneg.2 hρ_ge1) (sub_le_sub_right hρ_leB 1) 2; linarith
      rw [indicator_of_mem hxΩ, hS₁v, max_eq_left (sub_nonneg.2 hgt.le),
        hS₁g, indicator_of_mem hxS, hSg]
      dsimp [ψ₁Deriv, f_sq]
      rw [hclamp_eq _ (sub_nonneg.2 hgt.le) hsq_le, sub_add_cancel]
      set u := ρ x - 1
      have hu2_pos : 0 < u ^ 2 := hs₁.trans hgt
      have hpow_combine : u ^ 2 * (u ^ 2) ^ (α - 1) = (u ^ α) ^ 2 := by
        calc u ^ 2 * (u ^ 2) ^ (α - 1)
            = (u ^ 2) ^ (1 : ℝ) * (u ^ 2) ^ (α - 1) := by rw [Real.rpow_one]
          _ = (u ^ 2) ^ (1 + (α - 1)) := (Real.rpow_add hu2_pos 1 (α - 1)).symm
          _ = (u ^ 2) ^ α := by ring_nf
          _ = u ^ (2 * α) := hpow2
          _ = u ^ (α * 2) := by ring_nf
          _ = (u ^ α) ^ (2 : ℝ) := Real.rpow_mul (sub_nonneg.2 hρ_ge1) α 2
          _ = (u ^ α) ^ 2 := Real.rpow_two (u ^ α)
      have hρ_ne : ρ x ≠ 0 := (zero_lt_one.trans_le hρ_ge1).ne'
      calc (ρ x + 1) / (2 * ρ x ^ 3) * (2 * u * deriv ρ x) *
              (α * (u ^ 2) ^ (α - 1) * (2 * u * deriv ρ x))
          = 2 * α * ((ρ x + 1) / ρ x ^ 3) * (u ^ 2 * (u ^ 2) ^ (α - 1)) * (deriv ρ x) ^ 2 := by
            field_simp
        _ = 2 * α * ((ρ x + 1) / ρ x ^ 3) * (u ^ α * deriv ρ x) ^ 2 := by rw [hpow_combine]; ring
    · have hxΩ : x ∉ Ω_μ := fun h ↦ hgt (hiff.mpr h)
      have hxS : x ∉ {y | s₁ < (ρ y - 1) ^ 2} := hgt
      rw [indicator_of_notMem hxΩ, hS₁g, indicator_of_notMem hxS, mul_zero, mul_zero]
  have hint_ell_ind : Integrable ell_ind (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hint_ell.congr hell_ae
  have hΩ_open : IsOpen Ω_μ := by
    let ρ_ext : ℝ → ℝ := fun y ↦ ρ (projIcc 0 1 zero_le_one y)
    have hρ_ext_cont : Continuous ρ_ext :=
      hsol.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
        fun y ↦ (projIcc 0 1 zero_le_one y).2
    have hg_cont : Continuous (fun y ↦ (ρ_ext y - 1) ^ (2 * α)) :=
      (hρ_ext_cont.sub continuous_const).rpow_const fun _ ↦ Or.inr (by positivity)
    have heq_set : Ω_μ = Ioo (0 : ℝ) 1 ∩ (fun y ↦ (ρ_ext y - 1) ^ (2 * α)) ⁻¹' Ioi μ := by
      ext y; simp only [Ω_μ, mem_sep_iff, mem_inter_iff, mem_preimage, mem_Ioi]
      exact and_congr_right fun hy ↦ by
        simp only [ρ_ext, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hy)]
    rw [heq_set]
    exact isOpen_Ioo.inter (isOpen_Ioi.preimage hg_cont)
  have hρ_cd := contDiffOn_density_Ioo hτ hb hsub hsol
  have hf_sq_meas : AEStronglyMeasurable (Ω_μ.indicator f_sq) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ((((hρ_cd.continuousOn.sub continuousOn_const).rpow_const fun _ _ ↦ Or.inr hα.le).mul
      (hρ_cd.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl)).pow 2
      |>.aestronglyMeasurable measurableSet_Ioo).indicator hΩ_open.measurableSet
  have hptwise_le : ∀ x ∈ Ioo (0 : ℝ) 1,
      (4 * α / B ^ 3) * Ω_μ.indicator f_sq x ≤ ell_ind x := fun x hx ↦ by
    dsimp only [ell_ind]
    by_cases hxΩ : x ∈ Ω_μ
    · obtain ⟨hρ_ge1, hρ_leB⟩ := hsol.bounds hτ hb hsub x (Ioo_subset_Icc_self hx)
      rw [indicator_of_mem hxΩ, indicator_of_mem hxΩ]
      have hcoef_ge : 2 / B ^ 3 ≤ (ρ x + 1) / ρ x ^ 3 :=
        div_le_div₀ (by positivity) (by linarith) (by positivity)
          (pow_le_pow_left₀ (by linarith) hρ_leB 3)
      calc (4 * α / B ^ 3) * f_sq x = 2 * α * (2 / B ^ 3) * f_sq x := by ring
        _ ≤ 2 * α * ((ρ x + 1) / ρ x ^ 3) * f_sq x :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hcoef_ge (by positivity)) (sq_nonneg _)
    · rw [indicator_of_notMem hxΩ, indicator_of_notMem hxΩ, mul_zero]
  have hint_ind : Integrable (Ω_μ.indicator f_sq) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine (hint_ell_ind.const_mul (B ^ 3 / (4 * α))).mono' hf_sq_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun _ _ ↦ sq_nonneg _) x)]
    have hmul := mul_le_mul_of_nonneg_left (hptwise_le x hx) (by positivity : 0 ≤ B ^ 3 / (4 * α))
    rwa [show (B ^ 3 / (4 * α)) * ((4 * α / B ^ 3) * Ω_μ.indicator f_sq x) =
      Ω_μ.indicator f_sq x by field_simp] at hmul
  have hreac_int : Integrable (fun x ↦ (ρ x - b x) * TauCeti.W1p.value φ_μ x)
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ((hsol.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2).sub (hb.mono_exponent (by norm_num))).integrable_mul
      (Lp.memLp (TauCeti.W1p.value φ_μ))
  have hreac_le : -(∫ x in Ioo (0 : ℝ) 1, (ρ x - b x) * TauCeti.W1p.value φ_μ x) ≤
      B * (B - 1) ^ (2 * α) := by
    rw [← MeasureTheory.integral_neg]
    refine (setIntegral_mono_ae_restrict hreac_int.neg
      (integrableOn_const (C := B * (B - 1) ^ (2 * α)) (hs := measure_Ioo_lt_top.ne)) ?_).trans_eq
      (by simp [Measure.real, Real.volume_Ioo])
    filter_upwards [ae_le_dopingUpper hb, hφ_val_ae, ae_restrict_mem measurableSet_Ioo]
      with x hbu hφv hx
    obtain ⟨hρ_ge1, hρ_leB⟩ := hsol.bounds hτ hb hsub x (Ioo_subset_Icc_self hx)
    dsimp only [Pi.neg_apply]
    rw [hφv]
    have hval_le : max ((ρ x - 1) ^ (2 * α) - μ) 0 ≤ (B - 1) ^ (2 * α) := by
      refine max_le ?_ (Real.rpow_nonneg (sub_nonneg.2 hB1.le) _)
      have hp := Real.rpow_le_rpow (sub_nonneg.2 hρ_ge1) (sub_le_sub_right hρ_leB 1)
        (by positivity : 0 ≤ 2 * α)
      linarith
    calc -((ρ x - b x) * max ((ρ x - 1) ^ (2 * α) - μ) 0)
        = (b x - ρ x) * max ((ρ x - 1) ^ (2 * α) - μ) 0 := by ring
      _ ≤ B * (B - 1) ^ (2 * α) :=
        mul_le_mul (by linarith) hval_le (le_max_right _ _) hB_pos.le
  have hell_int_le : (4 * α / B ^ 3) * (∫ x in Ioo (0 : ℝ) 1, Ω_μ.indicator f_sq x) ≤
      B * (B - 1) ^ (2 * α) := by
    calc (4 * α / B ^ 3) * (∫ x in Ioo (0 : ℝ) 1, Ω_μ.indicator f_sq x)
        = ∫ x in Ioo (0 : ℝ) 1, (4 * α / B ^ 3) * Ω_μ.indicator f_sq x :=
          (MeasureTheory.integral_const_mul _ _).symm
      _ ≤ ∫ x in Ioo (0 : ℝ) 1, ell_ind x :=
          setIntegral_mono_on (hint_ind.const_mul _) hint_ell_ind measurableSet_Ioo hptwise_le
      _ = ∫ x in Ioo (0 : ℝ) 1,
            (ρ x + 1) / (2 * ρ x ^ 3) * TauCeti.W1p.gradient S x * TauCeti.W1p.gradient φ_μ x :=
          (MeasureTheory.integral_congr_ae hell_ae).symm
      _ = -(∫ x in Ioo (0 : ℝ) 1, (ρ x - b x) * TauCeti.W1p.value φ_μ x) := by linarith [htest]
      _ ≤ B * (B - 1) ^ (2 * α) := hreac_le
  refine ⟨hint_ind, ?_⟩
  have hmul := mul_le_mul_of_nonneg_left hell_int_le (by positivity : 0 ≤ B ^ 3 / (4 * α))
  rw [show (B ^ 3 / (4 * α)) * ((4 * α / B ^ 3) * ∫ x in Ioo (0 : ℝ) 1, Ω_μ.indicator f_sq x) =
    ∫ x in Ioo (0 : ℝ) 1, Ω_μ.indicator f_sq x by field_simp] at hmul
  exact hmul.trans_eq (by ring)

/-- Weighted square-gradient integrability: for `τ > 0`, `1 < dopingLower b`, and every `α > 0`,
`(ρ - 1)^{2 α} (ρ_x)²` is integrable on `(0, 1)`. -/
theorem integrableOn_rpow_sub_one_mul_sq_deriv_density {τ : ℝ} {b ρ : ℝ → ℝ}
    (hτ : 0 < τ) (hb : MemLp b ⊤ (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hsub : 1 < dopingLower b) (hsol : IsInteriorSubsonicSolution τ b ρ)
    {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun x ↦ (ρ x - 1) ^ (2 * α) * (deriv ρ x) ^ 2)
      (Set.Ioo (0 : ℝ) 1) MeasureTheory.volume := by
  set B := dopingUpper b
  set C_α : ℝ := B ^ 4 * (B - 1) ^ (2 * α) / (4 * α)
  let f_sq : ℝ → ℝ := fun x ↦ ((ρ x - 1) ^ α * deriv ρ x) ^ 2
  let Ω_n : ℕ → Set ℝ := fun n ↦
    {y ∈ Ioo (0 : ℝ) 1 | 1 / ((n : ℝ) + 1) < (ρ y - 1) ^ (2 * α)}
  let g_enn : ℕ → ℝ → ℝ≥0∞ := fun n x ↦ ENNReal.ofReal ((Ω_n n).indicator f_sq x)
  have hstep : ∀ n : ℕ, Integrable ((Ω_n n).indicator f_sq) (volume.restrict (Ioo (0 : ℝ) 1)) ∧
      ∫ x in Ioo (0 : ℝ) 1, (Ω_n n).indicator f_sq x ≤ C_α :=
    fun n ↦ truncated_weighted_gradient_integral_le hτ hb hsub hsol hα (by positivity)
  have hg_aemeas : ∀ n : ℕ, AEMeasurable (g_enn n) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    fun n ↦ ENNReal.measurable_ofReal.comp_aemeasurable (hstep n).1.aemeasurable
  have hg_mono : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), Monotone (fun n ↦ g_enn n x) := by
    refine Eventually.of_forall fun x m n hmn ↦ ENNReal.ofReal_le_ofReal ?_
    refine Set.indicator_le_indicator_of_subset (fun y hy ↦ ?_) (fun _ ↦ sq_nonneg _) x
    dsimp only [Ω_n, mem_sep_iff] at hy ⊢
    refine ⟨hy.1, ?_⟩
    have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by gcongr)
    exact hdiv.trans_lt hy.2
  have hg_sup : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
      (⨆ n : ℕ, g_enn n x) = ENNReal.ofReal (f_sq x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hpos : 0 < (ρ x - 1) ^ (2 * α) :=
      Real.rpow_pos_of_pos (sub_pos.2 (hsol.one_lt_of_mem_Ioo hτ hb hsub x hx)) _
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hpos
    have hxN : x ∈ Ω_n N := ⟨hx, hN⟩
    refine le_antisymm (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal ?_) ?_
    · by_cases hxn : x ∈ Ω_n n
      · rw [indicator_of_mem hxn]
      · rw [indicator_of_notMem hxn]; exact sq_nonneg _
    · have hN_eq : ENNReal.ofReal (f_sq x) = g_enn N x := by simp only [g_enn, indicator_of_mem hxN]
      exact hN_eq.trans_le (le_iSup (fun n ↦ g_enn n x) N)
  have hlint_le : ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (f_sq x) ≤ ENNReal.ofReal C_α := by
    rw [← lintegral_congr_ae hg_sup, lintegral_iSup' hg_aemeas hg_mono]
    refine iSup_le fun n ↦ ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hstep n).1
      (Eventually.of_forall fun x ↦ indicator_nonneg (fun _ _ ↦ sq_nonneg _) x)]
    exact ENNReal.ofReal_le_ofReal (hstep n).2
  have hρ_cd := contDiffOn_density_Ioo hτ hb hsub hsol
  have hf_sq_meas : AEStronglyMeasurable f_sq (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ((((hρ_cd.continuousOn.sub continuousOn_const).rpow_const fun _ _ ↦ Or.inr hα.le).mul
      (hρ_cd.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl)).pow 2).aestronglyMeasurable
      measurableSet_Ioo
  have hint_fsq : Integrable f_sq (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ⟨hf_sq_meas, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _)).2
      (hlint_le.trans_lt ENNReal.ofReal_lt_top)⟩
  refine hint_fsq.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hρ_gt1 : 1 < ρ x := hsol.one_lt_of_mem_Ioo hτ hb hsub x hx
  dsimp [f_sq]
  rw [mul_pow, ← Real.rpow_two ((ρ x - 1) ^ α), ← Real.rpow_mul (sub_nonneg.2 hρ_gt1.le),
    mul_comm α 2]

/-- **Weighted `L²(0, 1)` estimate**: for `τ > 0`, `b ∈ L^∞(0, 1)` with `1 < dopingLower b`,
every interior subsonic weak solution `ρ`, and every `α > 0`,
`(ρ - 1)^α ρ_x ∈ L²(0, 1)`. -/
theorem memLp_rpow_sub_one_mul_deriv_density {τ : ℝ} {b ρ : ℝ → ℝ}
    (hτ : 0 < τ) (hb : MemLp b ⊤ (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hsub : 1 < dopingLower b) (hsol : IsInteriorSubsonicSolution τ b ρ)
    {α : ℝ} (hα : 0 < α) :
    MemLp (fun x ↦ (ρ x - 1) ^ α * deriv ρ x) 2
      (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have hρ_cd := contDiffOn_density_Ioo hτ hb hsub hsol
  have hf_meas : AEStronglyMeasurable (fun x ↦ (ρ x - 1) ^ α * deriv ρ x)
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (((hρ_cd.continuousOn.sub continuousOn_const).rpow_const fun _ _ ↦ Or.inr hα.le).mul
      (hρ_cd.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl)).aestronglyMeasurable measurableSet_Ioo
  refine (memLp_two_iff_integrable_sq hf_meas).2
    ((integrableOn_rpow_sub_one_mul_sq_deriv_density hτ hb hsub hsol hα).congr ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hρ_gt1 : 1 < ρ x := hsol.one_lt_of_mem_Ioo hτ hb hsub x hx
  rw [mul_pow, ← Real.rpow_two ((ρ x - 1) ^ α), ← Real.rpow_mul (sub_nonneg.2 hρ_gt1.le),
    mul_comm α 2]

/-! ### 4. `W^{1,p}(0, 1)` Regularity of `ρ` and `W^{2,p}(0, 1)` Regularity of `w` (`1 ≤ p < 2`) -/

/-- Jordan's inequality on `[0, 1]`: `2 * min x (1 - x) ≤ sin(π x)` for all `x ∈ [0, 1]`. -/
theorem two_mul_min_le_sin_pi_mul {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    2 * min x (1 - x) ≤ Real.sin (Real.pi * x) := by
  rcases le_total x (1 - x) with hle | hge
  · have h := Real.mul_le_sin (x := Real.pi * x) (mul_nonneg Real.pi_pos.le hx.1)
      (by nlinarith [Real.pi_pos])
    have h2 : 2 / Real.pi * (Real.pi * x) = 2 * x := by have := Real.pi_ne_zero; field_simp
    rwa [min_eq_left hle, ← h2]
  · have h := Real.mul_le_sin (x := Real.pi * (1 - x))
      (mul_nonneg Real.pi_pos.le (sub_nonneg.2 hx.2)) (by nlinarith [Real.pi_pos])
    have h2 : 2 / Real.pi * (Real.pi * (1 - x)) = 2 * (1 - x) := by
      have := Real.pi_ne_zero; field_simp
    rw [min_eq_right hge, ← h2, ← show Real.sin (Real.pi * (1 - x)) = Real.sin (Real.pi * x) by
      rw [mul_sub, mul_one, Real.sin_pi_sub]]
    exact h

/-- Negative powers `sin(π x)^{-r}` are integrable on `(0, 1)` for every `0 < r < 1`. -/
theorem integrableOn_sin_pi_mul_rpow_neg {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    IntegrableOn (fun x ↦ Real.sin (Real.pi * x) ^ (-r))
      (Set.Ioo (0 : ℝ) 1) MeasureTheory.volume := by
  have hint_left : IntegrableOn (fun x : ℝ ↦ x ^ (-r)) (Ioo (0 : ℝ) 1) volume :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2 (by linarith)
  have hint_right : IntegrableOn (fun x : ℝ ↦ (1 - x) ^ (-r)) (Ioo (0 : ℝ) 1) volume := by
    let F : ℝ → ℝ := fun x ↦ -((1 - x) ^ (1 - r) / (1 - r))
    have hF_cont : ContinuousOn F (Icc (0 : ℝ) 1) :=
      (((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦
        Or.inr (by linarith)).div_const (1 - r)).neg
    have hF_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt F ((1 - x) ^ (-r)) x := fun x hx ↦ by
      have h1x : 0 < 1 - x := sub_pos.2 hx.2
      have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
        simpa only [zero_sub, id_eq] using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
      refine (((hsub.rpow_const (p := 1 - r) (Or.inl h1x.ne')).div_const
        (1 - r)).neg).congr_deriv ?_
      have hne : 1 - r ≠ 0 := by linarith
      rw [show (1 - r) - 1 = -r by ring]
      field_simp
    exact (intervalIntegral.integrableOn_deriv_of_nonneg hF_cont hF_deriv
      (fun x hx ↦ Real.rpow_nonneg (sub_pos.2 hx.2).le _)).mono_set Ioo_subset_Ioc_self
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ Real.sin (Real.pi * x) ^ (-r))
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have hc : ContinuousOn (fun x : ℝ ↦ Real.sin (Real.pi * x) ^ (-r)) (Ioo (0 : ℝ) 1) :=
      ((by fun_prop : Continuous fun x ↦ Real.sin (Real.pi * x)).continuousOn).rpow_const
        fun x hx ↦ Or.inl (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1)
          (mul_lt_of_lt_one_right Real.pi_pos hx.2)).ne'
    exact hc.aestronglyMeasurable measurableSet_Ioo
  refine ((hint_left.add hint_right).const_mul ((2 : ℝ) ^ (-r))).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hmin_pos : 0 < min x (1 - x) := lt_min hx.1 (sub_pos.2 hx.2)
  have hsin_pos : 0 < Real.sin (Real.pi * x) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1)
      (mul_lt_of_lt_one_right Real.pi_pos hx.2)
  rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hsin_pos _)]
  have h1 : Real.sin (Real.pi * x) ^ (-r) ≤ (2 * min x (1 - x)) ^ (-r) := by
    rw [Real.rpow_neg hsin_pos.le, Real.rpow_neg (by positivity)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_le_rpow (by positivity) (two_mul_min_le_sin_pi_mul (Ioo_subset_Icc_self hx))
        hr0.le)
  rw [Real.mul_rpow zero_le_two hmin_pos.le] at h1
  have h2 : (min x (1 - x)) ^ (-r) ≤ x ^ (-r) + (1 - x) ^ (-r) := by
    rcases min_cases x (1 - x) with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rw [hmin]; exact le_add_of_nonneg_right (Real.rpow_nonneg (sub_pos.2 hx.2).le _)
    · rw [hmin]; exact le_add_of_nonneg_left (Real.rpow_nonneg hx.1.le _)
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg zero_le_two _))

/-- **`L^p(0, 1)` integrability of `deriv ρ` for `1 ≤ p < 2`**: every interior subsonic weak
solution `ρ` has classical interior derivative `deriv ρ ∈ L^p(0, 1)` for all `1 ≤ p < 2`. -/
theorem memLp_deriv_density {τ : ℝ} {b ρ : ℝ → ℝ}
    (hτ : 0 < τ) (hb : MemLp b ⊤ (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hsub : 1 < dopingLower b) (hsol : IsInteriorSubsonicSolution τ b ρ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : p < 2) :
    MemLp (deriv ρ) p (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have hp1 : 1 ≤ p := Fact.out
  have hp_ne_top : p ≠ ⊤ := (hp2.trans ENNReal.coe_lt_top).ne
  set p₀ : ℝ := p.toReal
  have hp₀_ge1 : 1 ≤ p₀ := by simpa using ENNReal.toReal_mono hp_ne_top hp1
  have hp₀_lt2 : p₀ < 2 := by
    simpa using (ENNReal.toReal_lt_toReal hp_ne_top two_ne_top_sob).2 hp2
  have hp₀_pos : 0 < p₀ := zero_lt_one.trans_le hp₀_ge1
  set q₀ : ℝ := 2 * p₀ / (2 - p₀)
  have hq₀_pos : 0 < q₀ := div_pos (by positivity) (sub_pos.2 hp₀_lt2)
  set q : ℝ≥0∞ := ENNReal.ofReal q₀
  set α : ℝ := 1 / (2 * q₀)
  have hα_pos : 0 < α := by positivity
  set m := subsonicSineConst τ (dopingLower b)
  have hm_pos : 0 < m := subsonicSineConst_pos hτ hsub
  have hρ_cd := contDiffOn_density_Ioo hτ hb hsub hsol
  have hneg_meas : AEStronglyMeasurable (fun x ↦ (ρ x - 1) ^ (-α))
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ((hρ_cd.continuousOn.sub continuousOn_const).rpow_const fun x hx ↦
      Or.inl (sub_pos.2 (hsol.one_lt_of_mem_Ioo hτ hb hsub x hx)).ne').aestronglyMeasurable
      measurableSet_Ioo
  have hneg_memLp : MemLp (fun x ↦ (ρ x - 1) ^ (-α)) q (volume.restrict (Ioo (0 : ℝ) 1)) := by
    rw [← integrable_norm_rpow_iff hneg_meas (ENNReal.ofReal_pos.2 hq₀_pos).ne'
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq₀_pos.le]
    refine ((integrableOn_sin_pi_mul_rpow_neg (r := 1 / 2) (by norm_num) (by norm_num)).const_mul
      (m ^ (-(1 / 2 : ℝ)))).mono'
      ((hneg_meas.norm).aemeasurable.pow_const q₀).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hρ_low := hsol.sine_lower_bound hτ hb hsub x (Ioo_subset_Icc_self hx)
    have hsin_pos : 0 < Real.sin (Real.pi * x) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1)
        (mul_lt_of_lt_one_right Real.pi_pos hx.2)
    have hmsin_pos : 0 < m * Real.sin (Real.pi * x) := mul_pos hm_pos hsin_pos
    have hρ1_pos : 0 < ρ x - 1 := lt_of_lt_of_le hmsin_pos (by linarith)
    have hrpow_pos : 0 < (ρ x - 1) ^ (-α) := Real.rpow_pos_of_pos hρ1_pos _
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      Real.norm_of_nonneg hrpow_pos.le, ← Real.rpow_mul hρ1_pos.le,
      show -α * q₀ = -(1 / 2 : ℝ) by dsimp [α]; field_simp]
    have hle : (ρ x - 1) ^ (-(1 / 2 : ℝ)) ≤ (m * Real.sin (Real.pi * x)) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg hρ1_pos.le, Real.rpow_neg hmsin_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hmsin_pos _)
        (Real.rpow_le_rpow hmsin_pos.le (by linarith) (by norm_num))
    rwa [Real.mul_rpow hm_pos.le hsin_pos.le] at hle
  have htriple : ENNReal.HolderTriple q 2 p := by
    refine ⟨?_⟩
    rw [← ENNReal.ofReal_toReal hp_ne_top, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_inv_of_pos hq₀_pos, ← ENNReal.ofReal_inv_of_pos zero_lt_two,
      ← ENNReal.ofReal_inv_of_pos hp₀_pos,
      ← ENNReal.ofReal_add (inv_nonneg.2 hq₀_pos.le) (by positivity)]
    congr 1
    dsimp [q₀]
    have := (sub_pos.2 hp₀_lt2).ne'; have := hp₀_pos.ne'; field_simp; ring
  refine (hneg_memLp.fun_mul
    (memLp_rpow_sub_one_mul_deriv_density hτ hb hsub hsol hα_pos)).ae_eq ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hρ1_pos : 0 < ρ x - 1 := sub_pos.2 (hsol.one_lt_of_mem_Ioo hτ hb hsub x hx)
  rw [← mul_assoc, ← Real.rpow_add hρ1_pos, neg_add_cancel, Real.rpow_zero, one_mul]

/-- **`W^{1,p}(0, 1)` Sobolev regularity of `ρ` for `1 ≤ p < 2`**: every interior subsonic weak
solution `ρ` admits a genuine `TauCeti.W1p` representative on `(0, 1)` with value `ρ` and weak
gradient `deriv ρ`. -/
theorem exists_w1p_density {τ : ℝ} {b ρ : ℝ → ℝ}
    (hτ : 0 < τ) (hb : MemLp b ⊤ (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hsub : 1 < dopingLower b) (hsol : IsInteriorSubsonicSolution τ b ρ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : p < 2) :
    ∃ R : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ p,
      (TauCeti.W1p.value R : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)] ρ ∧
      (TauCeti.W1p.gradient R : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
        deriv ρ := by
  obtain ⟨R, _, hval, hgrad⟩ :=
    exists_w1p_of_continuousOn_Icc_hasDerivAt_Ioo (p := p) hsol.continuousOn
      (memLp_deriv_density hτ hb hsub hsol hp2) fun x hx ↦
      (hasDerivAt_density_of_mem_Ioo hτ hb hsub hsol hx).congr_deriv
        (deriv_density_of_mem_Ioo hτ hb hsub hsol hx).symm
  exact ⟨R, hval, hgrad⟩

/-- **`W^{2,p}(0, 1)` Sobolev regularity of `w = F(ρ)` for `1 ≤ p < 2`**: the transformed
potential `transformedPotential ρ` admits a genuine `TauCeti.Wkp` second-order Sobolev
representative on `(0, 1)` with value `w`, weak first derivative `deriv w`, and weak second
derivative `ρ - b + (deriv ρ) / (τ ρ²)`. -/
theorem exists_wkp_two_transformedPotential {τ : ℝ} {b ρ : ℝ → ℝ}
    (hτ : 0 < τ) (hb : MemLp b ⊤ (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hsub : 1 < dopingLower b) (hsol : IsInteriorSubsonicSolution τ b ρ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : p < 2) :
    ∃ W₂ : TauCeti.Wkp MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ p 2,
      (TauCeti.Wkp.value 2 W₂ : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
        transformedPotential ρ ∧
      (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 W₂) : ℝ → ℝ) =ᵐ[
        MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)] deriv (transformedPotential ρ) ∧
      (fun x ↦ TauCeti.Wkp.iteratedGradient 1 W₂ x 1) =ᵐ[
        MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
        fun x ↦ ρ x - b x + deriv ρ x / (τ * ρ x ^ 2) := by
  have hb2 : MemLp b 2 (volume.restrict (Ioo (0 : ℝ) 1)) := hb.mono_exponent (by norm_num)
  obtain ⟨hρ1, _⟩ := (isInteriorSubsonicSolution_def τ b ρ).mp hsol
  obtain ⟨E, hE, -⟩ := existsUnique_sonicSubsonicPair_of_solution hb2 hsol
  set w := transformedPotential ρ
  set w' := deriv w
  let w'' : ℝ → ℝ := fun x ↦ ρ x - b x + deriv ρ x / (τ * ρ x ^ 2)
  have hw_lp : MemLp w p (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hsol.isTransformedWeakSolution.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self p
  let g_cont : ℝ → ℝ := fun x ↦ electricFieldFun τ b ρ x - 1 / (τ * ρ x)
  have hg_cont_icc : ContinuousOn g_cont (Icc (0 : ℝ) 1) := by
    have hE_cont : ContinuousOn (electricFieldFun τ b ρ) (Icc (0 : ℝ) 1) :=
      (((TauCeti.W1p.intervalRepresentativeL zero_lt_one E).continuous.comp
        continuous_projIcc).continuousOn).congr fun x hx ↦ by
        dsimp; rw [electricFieldFun_eq_intervalRepresentativeL hE hx, projIcc_of_mem zero_le_one hx]
    exact hE_cont.sub (continuousOn_const.div (continuousOn_const.mul hsol.continuousOn) fun x hx ↦
      mul_ne_zero hτ.ne' (zero_lt_one.trans_le (hρ1 x hx)).ne')
  have hw'_ae_g : g_cont =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] w' := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (hasDerivAt_transformedPotential_of_mem_Ioo hτ hb2 hsol hx).deriv.symm
  have hw'_lp : MemLp w' p (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (hg_cont_icc.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self p).ae_eq hw'_ae_g
  have hρ_lp : MemLp ρ p (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hsol.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self p
  have hdρ_lp := memLp_deriv_density hτ hb hsub hsol hp2
  have hdr_deriv_lp : MemLp (fun x ↦ deriv ρ x / (τ * ρ x ^ 2)) p
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine ((hdρ_lp.norm).const_mul (1 / τ)).mono' ?_ ?_
    · have hc : ContinuousOn (fun x ↦ 1 / (τ * ρ x ^ 2)) (Ioo (0 : ℝ) 1) :=
        continuousOn_const.div (continuousOn_const.mul
          ((hsol.continuousOn.mono Ioo_subset_Icc_self).pow 2)) fun x hx ↦
          mul_ne_zero hτ.ne'
            (pow_ne_zero 2 (zero_lt_one.trans_le (hρ1 x (Ioo_subset_Icc_self hx))).ne')
      exact (hdρ_lp.aestronglyMeasurable.mul
        (hc.aestronglyMeasurable measurableSet_Ioo)).congr
        (Eventually.of_forall fun x ↦ by dsimp; ring)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hden : τ ≤ τ * ρ x ^ 2 := by
        have : 1 ≤ ρ x ^ 2 := one_le_pow₀ (hρ1 x (Ioo_subset_Icc_self hx)); nlinarith
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (lt_of_lt_of_le hτ hden)]
      exact (div_le_div_of_nonneg_left (abs_nonneg _) hτ hden).trans_eq
        (by rw [Real.norm_eq_abs]; ring)
  have hw''_lp : MemLp w'' p (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (hρ_lp.sub (hb.mono_exponent le_top)).add hdr_deriv_lp
  have hd₁ : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ w w' 1 :=
    TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      (fun _ _ ↦ ⟨Ioo (0 : ℝ) 1, self_mem_nhdsWithin, hw_lp.integrable Fact.out⟩)
      (fun _ _ ↦ ⟨Ioo (0 : ℝ) 1, self_mem_nhdsWithin, hw'_lp.integrable Fact.out⟩)
      fun x hx ↦ by
      have hd := (hasDerivAt_transformedPotential_of_mem_Ioo hτ hb2 hsol hx).congr_deriv
        (hasDerivAt_transformedPotential_of_mem_Ioo hτ hb2 hsol hx).deriv.symm
      simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
        hd.hasFDerivAt.hasLineDerivAt (1 : ℝ)
  obtain ⟨_, _, _, hEgrad, _⟩ := (isSonicSubsonicPair_def τ b ρ E).mp hE
  have hE_weak : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
      (electricFieldFun τ b ρ) (fun x ↦ ρ x - b x) 1 := by
    have h0 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
        (TauCeti.W1p.value E) (TauCeti.W1p.gradient E) 1 := by
      simpa using (TauCeti.W1p.hasWeakFDerivOn E).hasWeakLineDerivOn (1 : ℝ)
    refine (h0.congr_ae ?_).congr_ae_deriv hEgrad
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one E,
      ae_restrict_mem measurableSet_Ioo] with x hx hmem
    have hxicc : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hmem
    rw [hx, projIcc_of_mem zero_le_one hxicc,
      ← electricFieldFun_eq_intervalRepresentativeL hE hxicc]
  have hdr_weak : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
      (fun x ↦ -1 / (τ * ρ x)) (fun x ↦ deriv ρ x / (τ * ρ x ^ 2)) 1 := by
    have hc : ContinuousOn (fun x ↦ (-1 : ℝ) / (τ * ρ x)) (Icc (0 : ℝ) 1) :=
      continuousOn_const.div (continuousOn_const.mul hsol.continuousOn) fun x hx ↦
        mul_ne_zero hτ.ne' (zero_lt_one.trans_le (hρ1 x hx)).ne'
    have h1_lp := hc.memLp_restrict_of_subset_isCompact (μ := volume) isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self p
    refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      (fun _ _ ↦ ⟨Ioo (0 : ℝ) 1, self_mem_nhdsWithin, h1_lp.integrable Fact.out⟩)
      (fun _ _ ↦ ⟨Ioo (0 : ℝ) 1, self_mem_nhdsWithin, hdr_deriv_lp.integrable Fact.out⟩)
      fun x hx ↦ ?_
    have hρ_at : HasDerivAt ρ (deriv ρ x) x :=
      (hasDerivAt_density_of_mem_Ioo hτ hb hsub hsol hx).congr_deriv
        (deriv_density_of_mem_Ioo hτ hb hsub hsol hx).symm
    have hρ_pos : 0 < ρ x := zero_lt_one.trans (hsol.one_lt_of_mem_Ioo hτ hb hsub x hx)
    have hinv := ((hρ_at.const_mul τ).fun_inv (mul_ne_zero hτ.ne' hρ_pos.ne')).fun_neg
    rw [show (fun y ↦ -(τ * ρ y)⁻¹) = fun y ↦ -1 / (τ * ρ y) by funext y; ring] at hinv
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      (hinv.congr_deriv
        (by have := hτ.ne'; have := hρ_pos.ne'; field_simp)).hasFDerivAt.hasLineDerivAt (1 : ℝ)
  have hd₂ : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ w' w'' 1 :=
    (hE_weak.add hdr_weak).congr_ae (hw'_ae_g.mono fun x hx ↦ by rw [← hx]; dsimp [g_cont]; ring)
  exact TauCeti.Wkp.exists_two_of_hasWeakLineDerivOn hw_lp hw'_lp hw''_lp hd₁ hd₂

private theorem ofReal_lt_two {p : ℝ} (hp2 : p < 2) : ENNReal.ofReal p < 2 := by
  rw [← ENNReal.ofReal_ofNat 2]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_two).2 hp2

/-- Scalar-exponent `L^p(0, 1)` integrability of `deriv ρ` for real `1 ≤ p < 2`. -/
theorem memLp_deriv_density_ofReal {τ : ℝ} {b ρ : ℝ → ℝ}
    (hτ : 0 < τ) (hb : MemLp b ⊤ (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hsub : 1 < dopingLower b) (hsol : IsInteriorSubsonicSolution τ b ρ)
    {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2) :
    MemLp (deriv ρ) (ENNReal.ofReal p) (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp1⟩
  exact memLp_deriv_density hτ hb hsub hsol (ofReal_lt_two hp2)

/-- Scalar-exponent `W^{1,p}(0, 1)` Sobolev regularity of `ρ` for real `1 ≤ p < 2`. -/
theorem exists_w1p_density_ofReal {τ : ℝ} {b ρ : ℝ → ℝ}
    (hτ : 0 < τ) (hb : MemLp b ⊤ (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hsub : 1 < dopingLower b) (hsol : IsInteriorSubsonicSolution τ b ρ)
    {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2) :
    have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp1⟩
    ∃ R : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ (ENNReal.ofReal p),
      (TauCeti.W1p.value R : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)] ρ ∧
      (TauCeti.W1p.gradient R : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
        deriv ρ := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp1⟩
  exact exists_w1p_density hτ hb hsub hsol (ofReal_lt_two hp2)

/-- Scalar-exponent `W^{2,p}(0, 1)` Sobolev regularity of `w = F(ρ)` for real `1 ≤ p < 2`. -/
theorem exists_wkp_two_transformedPotential_ofReal {τ : ℝ} {b ρ : ℝ → ℝ}
    (hτ : 0 < τ) (hb : MemLp b ⊤ (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hsub : 1 < dopingLower b) (hsol : IsInteriorSubsonicSolution τ b ρ)
    {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2) :
    have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp1⟩
    ∃ W₂ : TauCeti.Wkp MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ (ENNReal.ofReal p) 2,
      (TauCeti.Wkp.value 2 W₂ : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
        transformedPotential ρ ∧
      (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 W₂) : ℝ → ℝ) =ᵐ[
        MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)] deriv (transformedPotential ρ) ∧
      (fun x ↦ TauCeti.Wkp.iteratedGradient 1 W₂ x 1) =ᵐ[
        MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
        fun x ↦ ρ x - b x + deriv ρ x / (τ * ρ x ^ 2) := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp1⟩
  exact exists_wkp_two_transformedPotential hτ hb hsub hsol (ofReal_lt_two hp2)

end Papers.arxiv_2409_00990
