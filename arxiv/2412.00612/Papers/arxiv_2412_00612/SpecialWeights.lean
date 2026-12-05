/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trevor Camper, "A Szeg\H{o} Limit Theorem
   for Radially-Compressed Toeplitz Operators", arXiv:2412.00612v1,
   https://arxiv.org/abs/2412.00612. Original paper copyright (c) 2024 Trevor Camper, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Papers.arxiv_2412_00612.ToeplitzCompression
public import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic

/-!
# Bergman Weight, Fock Weight, Gamma Ratio Asymptotics, and Section 4 Counterexamples

This module constructs the two classical `RadialMomentWeight` instances of Section 4:
1. `bergmanWeight` on `(0, 1)` with density `μ(r) = 2` and moments `c_n = 2 / (n + 1)` (`c_{2n+1} =
   (n + 1)⁻¹`), together with the radial argument symbol `σ(z) = ‖z‖ * arg(z)` on `𝔻(0, 1)`.
2. `fockWeight` on `(0, ∞)` with Gaussian density `μ(r) = 2 e^{-r^2}` and moments
   `c_n = Γ((n + 1) / 2)` (`c_{2n+1} = n!`), establishing `HasMomentRatioLimit fockWeight` from
   the Gamma ratio asymptotic `Γ(x + α) / (x^α Γ(x)) → 1` as `x → ∞`.
3. Compiling counterexamples on `bergmanWeight` demonstrating why the omitted `(N + 1)⁻¹` trace
   normalization factor in Section 4 (`main.tex` lines 535, 563) and the endpoint-boundary-measure
   hypothesis (`|(σ̃)⁻¹({α, β})| = 0` in Corollary 4.2, `main.tex` line 542) are required.

## Main declarations

- `Papers.arxiv_2412_00612.bergmanWeight`: the Bergman weight `μ(r) = 2` on `(0, 1)`.
- `Papers.arxiv_2412_00612.bergmanWeight_hasMomentRatioLimit`: proof of
  `bergmanWeight.HasMomentRatioLimit`.
- `Papers.arxiv_2412_00612.radialArgSymbol`: the symbol `σ(z) = ‖z‖ * Complex.arg z` on `𝔻(0, 1)`.
- `Papers.arxiv_2412_00612.hasRadialLimit_radialArgSymbol`: a.e. radial boundary limit of
  `radialArgSymbol` on `AddCircle (2 * π)`.
- `Papers.arxiv_2412_00612.tendsto_Gamma_add_div_rpow_mul_Gamma`: DLMF 5.11.12 asymptotic
  `Γ(x + α) / (x^α Γ(x)) → 1` as `x → ∞`.
- `Papers.arxiv_2412_00612.tendsto_Gamma_momentRatio`: Gamma moment-ratio limit
  `Γ(x + m / 2 + 1) / (√Γ(x + m + 1) √Γ(x + 1)) → 1` as `x → ∞`.
- `Papers.arxiv_2412_00612.fockWeight`: the Segal–Bargmann–Fock weight `μ(r) = 2 e^{-r^2}` on
  `(0, ∞)`.
- `Papers.arxiv_2412_00612.hasMomentRatioLimit_fockWeight`: proof of
  `fockWeight.HasMomentRatioLimit`.
- `Papers.arxiv_2412_00612.erratumCor42Symbol`: radial counterexample symbol on `𝔻(0, 1)` for
  the unguarded closed-interval spectral density formula in Corollary 4.2.
- `Papers.arxiv_2412_00612.erratumCor41_unnormalized_trace`: unnormalized trace growth
  `tr(P_N T_1 P_N) = N + 1` showing necessity of `(N + 1)⁻¹`.

## Source correspondence

- `main.tex` (`arXiv:2412.00612v1`, Section 4.1 lines 530–545,
  Section 4.2 lines 546–572).

## Formalization notes

- Section 4 (`main.tex` lines 535 and 563) omits the `(N + 1)⁻¹` normalization factor in the
  trace limit; `erratumCor41_unnormalized_trace` shows `tr(P_N T_1 P_N) = N + 1` diverges.
- Corollary 4.2 (`main.tex` line 542) omits the zero-boundary-measure condition
  `(haarAddCircle (T := 2 * π)).real {θ | σ̃ θ = α ∨ σ̃ θ = β} = 0` at endpoints;
  `erratumCor42Symbol` has constant radial limit `1 / 2` while all eigenvalues for `j ≥ 1` lie
  strictly below `1 / 2` (failing on `[1/2, β]` for `β ∈ (1/2, 1)`, as well as on `[1/2, 1/2]`).
-/

public section

noncomputable section

open scoped ENNReal NNReal Real Topology InnerProductSpace ComplexConjugate

open AddCircle Filter MeasureTheory Set

namespace Papers.arxiv_2412_00612

local instance instFactTwoPiPos'' : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### Section 4.1: Bergman Weight and Radial Argument Symbol -/

/-- The Bergman radial moment weight on `(0, 1)` with density `μ(r) = 2` (so `dν(z) = dz / π`)
and moments `c_n = 2 / (n + 1)`. -/
def bergmanWeight : RadialMomentWeight where
  density := fun _ ↦ 2
  radius := 1
  moment := fun n ↦ 2 / ((n : ℝ) + 1)
  radius_pos := zero_lt_one
  measurable_density := measurable_const
  density_nonneg := fun _ _ ↦ by norm_num
  support_pos := by
    intro R₁ hR₁
    rw [radialSet_of_ne_top ENNReal.one_ne_top, ENNReal.toReal_one]
    have hR₁_lt : R₁ < 1 := by
      rcases le_or_gt R₁ 0 with hle | hgt
      · linarith
      · simpa using (ENNReal.ofReal_lt_iff_lt_toReal hgt.le ENNReal.one_ne_top).mp hR₁
    have hinter : Ioo (0 : ℝ) 1 ∩ Ioi R₁ = Ioo (max 0 R₁) 1 := by
      ext r
      simp only [mem_inter_iff, mem_Ioo, mem_Ioi, max_lt_iff]
      tauto
    have hmax_lt : max 0 R₁ < 1 := max_lt zero_lt_one hR₁_lt
    rw [hinter, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hmax_lt.le)]
    have : 0 < 1 - max 0 R₁ := sub_pos.mpr hmax_lt
    positivity
  moment_pos := fun n ↦ by positivity
  ratio_monotone := by
    left
    intro m n hmn
    dsimp only
    have hm_nat : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    have hrew : ∀ k : ℕ, (2 / (((k + 1 : ℕ) : ℝ) + 1)) / (2 / ((k : ℝ) + 1)) =
        ((k : ℝ) + 1) / ((k : ℝ) + 2) := by
      intro k
      push_cast
      field_simp [show (k : ℝ) + 1 ≠ 0 by positivity, show (k : ℝ) + 2 ≠ 0 by positivity]
      ring
    rw [hrew m, hrew n, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  tendsto_ratio := by
    have hrew : (fun n : ℕ ↦ (2 / (((n + 1 : ℕ) : ℝ) + 1)) / (2 / ((n : ℝ) + 1))) =
        fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2) := by
      ext n
      push_cast
      field_simp [show (n : ℝ) + 1 ≠ 0 by positivity, show (n : ℝ) + 2 ≠ 0 by positivity]
      ring
    have hrew' : ∀ n : ℕ, (2 / (((n + 1 : ℕ) : ℝ) + 1)) / (2 / ((n : ℝ) + 1)) =
        1 - 1 / ((n : ℝ) + 2) := fun n ↦ congr_fun hrew n
    have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
    have hlim : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hden)
    simp_rw [hrew', ← ENNReal.ofReal_one]
    exact ENNReal.tendsto_ofReal hlim
  integrable_moment := by
    intro n
    rw [radialSet_of_ne_top ENNReal.one_ne_top, ENNReal.toReal_one]
    exact (by fun_prop : Continuous fun r : ℝ ↦ r ^ n * (2 : ℝ)).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  moment_eq := by
    intro n
    rw [radialSet_of_ne_top ENNReal.one_ne_top, ENNReal.toReal_one,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_mul_const, integral_pow]
    simp only [one_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]
    ring

@[simp]
lemma bergmanWeight_radius : bergmanWeight.radius = 1 := by
  dsimp [bergmanWeight]

@[simp]
lemma bergmanWeight_density (r : ℝ) : bergmanWeight.density r = 2 := by
  dsimp [bergmanWeight]

@[simp]
lemma bergmanWeight_moment (n : ℕ) : bergmanWeight.moment n = 2 / ((n : ℝ) + 1) := by
  dsimp [bergmanWeight]

/-- Odd moments `c_{2n+1} = (n + 1)⁻¹` of the Bergman weight (`main.tex` line 531). -/
lemma bergmanWeight_moment_odd (n : ℕ) :
    bergmanWeight.moment (2 * n + 1) = 1 / ((n : ℝ) + 1) := by
  simp only [bergmanWeight_moment, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
  ring

/-- The Bergman weight satisfies the diagonal moment-ratio limit condition. -/
theorem bergmanWeight_hasMomentRatioLimit : bergmanWeight.HasMomentRatioLimit := by
  refine bergmanWeight.hasMomentRatioLimit_of_ne_top ?_
  rw [bergmanWeight_radius]
  exact ENNReal.one_ne_top

/-- Radial argument symbol `σ(z) = ‖z‖ * arg(z)` on `𝔻(0, 1)` (`main.tex` line 545). -/
def radialArgSymbol (z : ℂ) : ℝ :=
  ‖z‖ * Complex.arg z

lemma measurable_radialArgSymbol : Measurable radialArgSymbol :=
  measurable_norm.mul Complex.measurable_arg

/-- Bound `|‖z‖ * arg(z)| ≤ π` on the closed unit disc `‖z‖ ≤ 1`. -/
lemma abs_radialArgSymbol_le {z : ℂ} (hz : ‖z‖ ≤ 1) : |radialArgSymbol z| ≤ π := by
  unfold radialArgSymbol
  rw [abs_mul, abs_norm]
  calc
    ‖z‖ * |Complex.arg z| ≤ 1 * π :=
      mul_le_mul hz (Complex.abs_arg_le_pi z) (abs_nonneg _) zero_le_one
    _ = π := one_mul π

private lemma radialFilter_one_eq : radialFilter 1 = 𝓝[<] 1 := by
  change (if (1 : ℝ≥0∞) = ⊤ then atTop else 𝓝[<] (1 : ℝ≥0∞).toReal) = 𝓝[<] 1
  simp [ENNReal.one_ne_top]

/-- The radial argument symbol `σ(z) = ‖z‖ * arg(z)` has a.e. radial boundary limit
`θ ↦ (AddCircle.equivIoc (2 * π) (-π) θ : ℝ)` on `AddCircle (2 * π)`. -/
theorem hasRadialLimit_radialArgSymbol :
    HasRadialLimit 1 radialArgSymbol
      (fun θ : AddCircle (2 * π) ↦ (AddCircle.equivIoc (2 * π) (-π) θ : ℝ)) := by
  have hae : ∀ᵐ θ ∂(haarAddCircle (T := 2 * π)), θ ≠ (π : AddCircle (2 * π)) := by
    rw [ae_iff]
    push Not
    have hzero : (haarAddCircle (T := 2 * π)).real {(π : AddCircle (2 * π))} = 0 := by
      rw [← integral_indicator_one (measurableSet_singleton _),
        AddCircle.integral_haarAddCircle,
        ← AddCircle.intervalIntegral_preimage (2 * π) (-π)]
      have hpi : -π + 2 * π = π := by ring
      rw [hpi, intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      have hcongr : EqOn
          (fun t : ℝ ↦
            ({(π : AddCircle (2 * π))} : Set (AddCircle (2 * π))).indicator
              (1 : AddCircle (2 * π) → ℝ) (t : AddCircle (2 * π)))
          (({π} : Set ℝ).indicator (1 : ℝ → ℝ)) (Ioc (-π) π) := by
        intro t ht
        have ht' : t ∈ Ioc (-π) (-π + 2 * π) := by rwa [hpi]
        have heq : (AddCircle.equivIoc (2 * π) (-π) (t : AddCircle (2 * π)) : ℝ) = t :=
          congr_arg Subtype.val (AddCircle.equivIoc_coe_eq (p := 2 * π) (a := -π) ht')
        by_cases htp : t = π
        · subst htp; simp
        · have hne : (t : AddCircle (2 * π)) ≠ (π : AddCircle (2 * π)) := by
            intro h; apply htp; rw [← heq, h]
            have hpi_mem : π ∈ Ioc (-π) (-π + 2 * π) := ⟨by linarith [Real.pi_pos], by linarith⟩
            exact congr_arg Subtype.val (AddCircle.equivIoc_coe_eq (p := 2 * π) (a := -π) hpi_mem)
          simp [htp, hne]
      rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
        integral_indicator (measurableSet_singleton π), setIntegral_measure_zero _ (by simp)]
      simp
    by_contra hne
    have hpos : 0 < (haarAddCircle (T := 2 * π)).real {(π : AddCircle (2 * π))} :=
      ENNReal.toReal_pos hne (measure_ne_top _ _)
    linarith
  filter_upwards [hae] with θ hθ_ne
  let tsub := AddCircle.equivIoc (2 * π) (-π) θ
  let t : ℝ := (tsub : ℝ)
  have ht_mem : t ∈ Ioc (-π) π := ⟨tsub.2.1, by linarith [tsub.2.2]⟩
  have ht_coe : (t : AddCircle (2 * π)) = θ :=
    AddCircle.coe_equivIoc (p := 2 * π) (a := -π)
  have ht_lt : t < π := by
    refine lt_of_le_of_ne ht_mem.2 fun hteq ↦ hθ_ne ?_
    rw [← ht_coe, hteq]
  have hr_pos : ∀ᶠ r in radialFilter 1, 0 < r :=
    (eventually_mem_radialSet_radialFilter zero_lt_one).mono fun _ hr ↦ hr.1
  have hlim : Tendsto (fun r : ℝ ↦ r * t) (radialFilter 1) (𝓝 (1 * t)) := by
    rw [radialFilter_one_eq]
    exact (tendsto_id.mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds
  rw [one_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [hr_pos] with r hr
  have hp_mem : (r, t) ∈ Complex.polarCoord.target := ⟨hr, ⟨ht_mem.1, ht_lt⟩⟩
  have hpeq : polarEval r θ = Complex.polarCoord.symm (r, t) := by
    rw [← ht_coe, polarEval_eq_polarCoord_symm]
  have harg : Complex.arg (polarEval r θ) = t := by
    rw [hpeq]
    exact congr_arg Prod.snd (Complex.polarCoord.right_inv hp_mem)
  unfold radialArgSymbol
  rw [norm_polarEval hr.le, harg]

/-- Uniform distribution of the boundary argument `(AddCircle.equivIoc (2 * π) (-π) θ : ℝ)`
on `(-π, π)` under `haarAddCircle (T := 2 * π)` (`main.tex` line 545). -/
theorem haarAddCircle_real_radialArgSymbol_Ioo {α β : ℝ}
    (hα : -π < α) (hαβ : α < β) (hβ : β < π) :
    (haarAddCircle (T := 2 * π)).real
      {θ : AddCircle (2 * π) |
        α < (AddCircle.equivIoc (2 * π) (-π) θ : ℝ) ∧
        (AddCircle.equivIoc (2 * π) (-π) θ : ℝ) < β} =
      (β - α) / (2 * π) := by
  let S : Set (AddCircle (2 * π)) :=
    {θ : AddCircle (2 * π) |
      α < (AddCircle.equivIoc (2 * π) (-π) θ : ℝ) ∧
      (AddCircle.equivIoc (2 * π) (-π) θ : ℝ) < β}
  change (haarAddCircle (T := 2 * π)).real S = (β - α) / (2 * π)
  have hmeas_eq : Measurable (fun θ : AddCircle (2 * π) ↦
      (AddCircle.equivIoc (2 * π) (-π) θ : ℝ)) :=
    continuous_subtype_val.measurable.comp
      (AddCircle.measurableEquivIoc (T := 2 * π) (-π)).measurable
  have hS_meas : MeasurableSet S :=
    (measurableSet_lt measurable_const hmeas_eq).inter
      (measurableSet_lt hmeas_eq measurable_const)
  rw [← integral_indicator_one hS_meas, AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage (2 * π) (-π)]
  have hpi : -π + 2 * π = π := by ring
  rw [hpi, intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have hcongr : EqOn (fun t : ℝ ↦ S.indicator (1 : AddCircle (2 * π) → ℝ) (t : AddCircle (2 * π)))
      ((Ioo α β).indicator (1 : ℝ → ℝ)) (Ioc (-π) π) := by
    intro t ht
    have ht' : t ∈ Ioc (-π) (-π + 2 * π) := by rwa [hpi]
    have heq : (AddCircle.equivIoc (2 * π) (-π) (t : AddCircle (2 * π)) : ℝ) = t :=
      congr_arg Subtype.val (AddCircle.equivIoc_coe_eq (p := 2 * π) (a := -π) ht')
    by_cases hmem : t ∈ Ioo α β
    · have hSmem : (t : AddCircle (2 * π)) ∈ S := by
        simp only [S, mem_ofPred_eq, heq]
        exact hmem
      simp [hmem, hSmem]
    · have hSmem : (t : AddCircle (2 * π)) ∉ S := by
        simp only [S, mem_ofPred_eq, heq]
        exact hmem
      simp [hmem, hSmem]
  rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
    integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo]
  have hinter : Ioo α β ∩ Ioc (-π) π = Ioo α β :=
    inter_eq_left.mpr fun x hx ↦ ⟨lt_trans hα hx.1, (lt_trans hx.2 hβ).le⟩
  rw [hinter]
  change (2 * π)⁻¹ • ∫ _ : ℝ in Ioo α β, (1 : ℝ) = (β - α) / (2 * π)
  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hαβ.le), smul_eq_mul]
  ring

/-! ### Section 4.2: Gamma Ratio Asymptotic and Segal–Bargmann–Fock Weight -/

private lemma abs_log_Gamma_sub_stirling_of_pos {y : ℝ} (hy : 0 < y) :
    |Real.log (Real.Gamma y) - ((y - 1 / 2) * Real.log y - y + Real.log (2 * π) / 2)| ≤
      2 / y := by
  have hst := TauCeti.abs_log_norm_Gamma_sub_stirling_le (s := (y : ℂ)) (δ := π / 2)
    (half_pos Real.pi_pos) (by linarith [Real.pi_pos])
    (by simp [Complex.arg_ofReal_of_nonneg hy.le]; linarith [Real.pi_pos])
    (Complex.ofReal_ne_zero.mpr hy.ne')
  have hnormG : ‖Complex.Gamma (y : ℂ)‖ = Real.Gamma y := by
    rw [Complex.Gamma_ofReal, Complex.norm_real, Real.norm_of_nonneg (Real.Gamma_pos_of_pos hy).le]
  have hnorms : ‖(y : ℂ)‖ = y := by
    rw [Complex.norm_real, Real.norm_of_nonneg hy.le]
  have hcos : (1 - Real.cos (π / 2)) ^ 3 * y = y := by simp
  simpa only [hnormG, Complex.ofReal_re, hnorms, Complex.ofReal_im, zero_mul, sub_zero, hcos]
    using hst

private lemma tendsto_mul_log_one_add_div (α : ℝ) :
    Tendsto (fun x : ℝ ↦ x * Real.log (1 + α / x)) atTop (𝓝 α) := by
  by_cases hα : α = 0
  · subst hα; simp
  · have hderiv : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) 1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).log (by norm_num)
    rw [hasDerivAt_iff_tendsto_slope_zero] at hderiv
    norm_num [smul_eq_mul] at hderiv
    have hdiv_tendsto : Tendsto (fun x : ℝ ↦ α / x) atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(tendsto_const_nhds (x := α)).div_atTop tendsto_id, ?_⟩
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact div_ne_zero hα hx.ne'
    have hcomp := (hderiv.comp hdiv_tendsto).const_mul α
    rw [mul_one] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp only [Function.comp_apply]
    field_simp [hα, hx.ne']

/-- Gamma ratio asymptotic (DLMF 5.11.12, `main.tex` line 549):
`lim_{x → ∞} Γ(x + α) / (x^α Γ(x)) = 1` for every `α : ℝ`. -/
theorem tendsto_Gamma_add_div_rpow_mul_Gamma (α : ℝ) :
    Tendsto (fun x : ℝ ↦ Real.Gamma (x + α) / (x ^ α * Real.Gamma x)) atTop (𝓝 1) := by
  let err : ℝ → ℝ := fun y ↦
    Real.log (Real.Gamma y) - ((y - 1 / 2) * Real.log y - y + Real.log (2 * π) / 2)
  have herr_tendsto : Tendsto err atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_id)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    dsimp only [err]
    simpa [Real.norm_eq_abs] using abs_log_Gamma_sub_stirling_of_pos hy
  have herr_shift : Tendsto (fun x : ℝ ↦ err (x + α)) atTop (𝓝 0) :=
    herr_tendsto.comp (tendsto_atTop_add_const_right atTop α tendsto_id)
  have hlog1p : Tendsto (fun x : ℝ ↦ Real.log (1 + α / x)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ 1 + α / x) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add ((tendsto_const_nhds (x := α)).div_atTop tendsto_id)
    have h2 := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    rw [Real.log_one] at h2
    exact h2
  have hlog_tendsto :
      Tendsto (fun x : ℝ ↦ Real.log (Real.Gamma (x + α) / (x ^ α * Real.Gamma x)))
        atTop (𝓝 0) := by
    have hcomb := ((herr_shift.sub herr_tendsto).add
      ((tendsto_mul_log_one_add_div α).sub (tendsto_const_nhds (x := α)))).add
      (hlog1p.const_mul (α - 1 / 2))
    have hzero : 0 - 0 + (α - α) + (α - 1 / 2) * 0 = (0 : ℝ) := by ring
    rw [hzero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_gt_atTop (max 1 (1 - α))] with x hx
    have hx_pos : 0 < x := by linarith [lt_of_le_of_lt (le_max_left _ _) hx]
    have hxa_pos : 0 < x + α := by linarith [lt_of_le_of_lt (le_max_right _ _) hx]
    have h1a_pos : 0 < 1 + α / x := by
      have : x + α = x * (1 + α / x) := by field_simp [hx_pos.ne']
      nlinarith
    have hlog_quot : Real.log (Real.Gamma (x + α) / (x ^ α * Real.Gamma x)) =
        Real.log (Real.Gamma (x + α)) - (α * Real.log x + Real.log (Real.Gamma x)) := by
      rw [Real.log_div (Real.Gamma_pos_of_pos hxa_pos).ne'
          (mul_pos (Real.rpow_pos_of_pos hx_pos α) (Real.Gamma_pos_of_pos hx_pos)).ne',
        Real.log_mul (Real.rpow_pos_of_pos hx_pos α).ne' (Real.Gamma_pos_of_pos hx_pos).ne',
        Real.log_rpow hx_pos]
    have hlog_xa : Real.log (x + α) = Real.log x + Real.log (1 + α / x) := by
      have hmul : x + α = x * (1 + α / x) := by field_simp [hx_pos.ne']
      rw [hmul, Real.log_mul hx_pos.ne' h1a_pos.ne']
    rw [hlog_quot]
    dsimp only [err]
    rw [hlog_xa]
    ring
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp hlog_tendsto
  rw [Real.exp_zero] at hexp
  refine hexp.congr' ?_
  filter_upwards [eventually_gt_atTop (max 1 (1 - α))] with x hx
  have hx_pos : 0 < x := by linarith [lt_of_le_of_lt (le_max_left _ _) hx]
  have hxa_pos : 0 < x + α := by linarith [lt_of_le_of_lt (le_max_right _ _) hx]
  dsimp only [Function.comp_apply]
  exact Real.exp_log (div_pos (Real.Gamma_pos_of_pos hxa_pos)
    (mul_pos (Real.rpow_pos_of_pos hx_pos α) (Real.Gamma_pos_of_pos hx_pos)))

/-- Gamma ratio limit for the Fock moment-ratio condition (`main.tex` lines 553–558):
`lim_{x → ∞} Γ(x + m / 2 + 1) / (√Γ(x + m + 1) √Γ(x + 1)) = 1`. -/
theorem tendsto_Gamma_momentRatio (m : ℕ) :
    Tendsto (fun x : ℝ ↦
      Real.Gamma (x + (m : ℝ) / 2 + 1) /
        (Real.sqrt (Real.Gamma (x + (m : ℝ) + 1)) * Real.sqrt (Real.Gamma (x + 1))))
      atTop (𝓝 1) := by
  let A : ℝ → ℝ := fun x ↦
    Real.Gamma (x + ((m : ℝ) / 2 + 1)) / (x ^ ((m : ℝ) / 2 + 1) * Real.Gamma x)
  let B : ℝ → ℝ := fun x ↦
    Real.Gamma (x + ((m : ℝ) + 1)) / (x ^ ((m : ℝ) + 1) * Real.Gamma x)
  let C : ℝ → ℝ := fun x ↦
    Real.Gamma (x + 1) / (x ^ (1 : ℝ) * Real.Gamma x)
  have hA := tendsto_Gamma_add_div_rpow_mul_Gamma ((m : ℝ) / 2 + 1)
  have hB := tendsto_Gamma_add_div_rpow_mul_Gamma ((m : ℝ) + 1)
  have hC := tendsto_Gamma_add_div_rpow_mul_Gamma 1
  have hcomb : Tendsto (fun x : ℝ ↦ A x / (Real.sqrt (B x) * Real.sqrt (C x))) atTop (𝓝 1) := by
    have hden := hB.sqrt.mul hC.sqrt
    rw [Real.sqrt_one, mul_one] at hden
    have hquot := hA.div hden one_ne_zero
    rw [div_one] at hquot
    exact hquot
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  dsimp only [A, B, C]
  have hGx_pos : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx
  have hGm1_pos : 0 < Real.Gamma (x + ((m : ℝ) + 1)) := Real.Gamma_pos_of_pos (by positivity)
  have hG1_pos : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hx1_pos : 0 < x ^ ((m : ℝ) + 1) * Real.Gamma x :=
    mul_pos (Real.rpow_pos_of_pos hx _) hGx_pos
  have hxhalf_pos : 0 < x ^ ((m : ℝ) / 2 + 1) * Real.Gamma x :=
    mul_pos (Real.rpow_pos_of_pos hx _) hGx_pos
  rw [Real.sqrt_div hGm1_pos.le, Real.sqrt_div hG1_pos.le]
  have hsq : Real.sqrt (x ^ ((m : ℝ) + 1) * Real.Gamma x) *
      Real.sqrt (x ^ (1 : ℝ) * Real.Gamma x) = x ^ ((m : ℝ) / 2 + 1) * Real.Gamma x := by
    rw [← Real.sqrt_mul hx1_pos.le]
    have hpow : (x ^ ((m : ℝ) + 1) * Real.Gamma x) * (x ^ (1 : ℝ) * Real.Gamma x) =
        (x ^ ((m : ℝ) / 2 + 1) * Real.Gamma x) ^ 2 := by
      calc
        (x ^ ((m : ℝ) + 1) * Real.Gamma x) * (x ^ (1 : ℝ) * Real.Gamma x)
            = (x ^ ((m : ℝ) + 1) * x ^ (1 : ℝ)) * (Real.Gamma x) ^ 2 := by ring
        _ = x ^ (((m : ℝ) + 1) + 1) * (Real.Gamma x) ^ 2 := by rw [← Real.rpow_add hx]
        _ = x ^ (((m : ℝ) / 2 + 1) * 2) * (Real.Gamma x) ^ 2 := by congr 2; ring
        _ = (x ^ ((m : ℝ) / 2 + 1)) ^ 2 * (Real.Gamma x) ^ 2 := by
            rw [Real.rpow_mul hx.le, Real.rpow_two]
        _ = (x ^ ((m : ℝ) / 2 + 1) * Real.Gamma x) ^ 2 := by ring
    rw [hpow, Real.sqrt_sq hxhalf_pos.le]
  have ha1 : x + ((m : ℝ) / 2 + 1) = x + (m : ℝ) / 2 + 1 := by ring
  have ha2 : x + ((m : ℝ) + 1) = x + (m : ℝ) + 1 := by ring
  rw [ha1, ha2, div_mul_div_comm, hsq]
  field_simp [(Real.sqrt_pos.mpr hGm1_pos).ne', (Real.sqrt_pos.mpr hG1_pos).ne', hxhalf_pos.ne']

private lemma fockMoment_integrable_and_eq (n : ℕ) :
    IntegrableOn (fun r : ℝ ↦ r ^ n * (2 * Real.exp (-r ^ 2))) (Ioi 0) volume ∧
      ∫ r in Ioi 0, r ^ n * (2 * Real.exp (-r ^ 2)) = Real.Gamma (((n : ℝ) + 1) / 2) := by
  let s : ℝ := ((n : ℝ) + 1) / 2
  have hs_pos : 0 < s := by positivity
  let g : ℝ → ℝ := fun u ↦ Real.exp (-u) * u ^ (s - 1)
  have hg_int : IntegrableOn g (Ioi 0) volume := Real.GammaIntegral_convergent hs_pos
  have himg : (fun r : ℝ ↦ r ^ 2) '' Ioi (0 : ℝ) = Ioi 0 := by
    ext u
    simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨r, hr, h⟩ ↦ h ▸ sq_pos_of_pos hr,
      fun hu ↦ ⟨Real.sqrt u, Real.sqrt_pos.mpr hu, Real.sq_sqrt hu.le⟩⟩
  have hderiv : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ ↦ x ^ 2) (2 * r) (Ioi 0) r :=
    fun r _ ↦ by simpa using (hasDerivAt_pow 2 r).hasDerivWithinAt
  have hinj : InjOn (fun x : ℝ ↦ x ^ 2) (Ioi (0 : ℝ)) :=
    fun _ hx _ hy hxy ↦ (sq_eq_sq₀ (le_of_lt hx) (le_of_lt hy)).mp hxy
  have hcongr : EqOn (fun r : ℝ ↦ |2 * r| • g (r ^ 2))
      (fun r : ℝ ↦ r ^ n * (2 * Real.exp (-r ^ 2))) (Ioi 0) := by
    intro r hr
    have hr_pos : 0 < r := hr
    dsimp only [g, smul_eq_mul]
    have hr2 : (r ^ 2) ^ (s - 1) = r ^ ((n : ℝ) - 1) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hr_pos.le]
      congr 1; dsimp [s]; ring
    rw [abs_of_pos (by positivity), hr2, ← Real.rpow_natCast r n]
    calc
      2 * r * (Real.exp (-r ^ 2) * r ^ ((n : ℝ) - 1))
          = 2 * (r ^ (1 : ℝ) * r ^ ((n : ℝ) - 1)) * Real.exp (-r ^ 2) := by
              rw [Real.rpow_one]; ring
      _ = 2 * r ^ (1 + ((n : ℝ) - 1)) * Real.exp (-r ^ 2) := by rw [← Real.rpow_add hr_pos]
      _ = r ^ (n : ℝ) * (2 * Real.exp (-r ^ 2)) := by ring_nf
  have hint_pull : IntegrableOn (fun r : ℝ ↦ |2 * r| • g (r ^ 2)) (Ioi 0) volume := by
    rw [← integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj, himg]
    exact hg_int
  refine ⟨hint_pull.congr_fun hcongr measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi hcongr,
    ← integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj g, himg,
    Real.Gamma_eq_integral hs_pos]

private lemma fockMoment_log_convex (n : ℕ) :
    (Real.Gamma ((((n + 1 : ℕ) : ℝ) + 1) / 2)) ^ 2 ≤
      Real.Gamma (((n : ℝ) + 1) / 2) * Real.Gamma ((((n + 2 : ℕ) : ℝ) + 1) / 2) := by
  let c : ℕ → ℝ := fun k ↦ Real.Gamma (((k : ℝ) + 1) / 2)
  have hc_pos : ∀ k : ℕ, 0 < c k := fun k ↦ Real.Gamma_pos_of_pos (by positivity)
  let A : ℝ := Real.sqrt (c (n + 2))
  let B : ℝ := Real.sqrt (c n)
  have hA_pos : 0 < A := Real.sqrt_pos.mpr (hc_pos (n + 2))
  have hB_pos : 0 < B := Real.sqrt_pos.mpr (hc_pos n)
  have hsq_nonneg : 0 ≤ ∫ r in Ioi (0 : ℝ),
      (A - B * r) ^ 2 * (r ^ n * (2 * Real.exp (-r ^ 2))) :=
    setIntegral_nonneg measurableSet_Ioi fun r hr ↦
      mul_nonneg (sq_nonneg _) (mul_nonneg (pow_nonneg hr.le _) (by positivity))
  have h1 := ((fockMoment_integrable_and_eq n).1).const_mul (A ^ 2)
  have h2 := ((fockMoment_integrable_and_eq (n + 1)).1).const_mul (2 * A * B)
  have h3 := ((fockMoment_integrable_and_eq (n + 2)).1).const_mul (B ^ 2)
  have h_expand : (fun r : ℝ ↦ (A - B * r) ^ 2 * (r ^ n * (2 * Real.exp (-r ^ 2)))) =
      fun x ↦ (A ^ 2 * (x ^ n * (2 * Real.exp (-x ^ 2))) -
        2 * A * B * (x ^ (n + 1) * (2 * Real.exp (-x ^ 2)))) +
        B ^ 2 * (x ^ (n + 2) * (2 * Real.exp (-x ^ 2))) := by
    ext r; ring
  rw [h_expand, integral_add
      (f := fun x ↦ A ^ 2 * (x ^ n * (2 * Real.exp (-x ^ 2))) -
        2 * A * B * (x ^ (n + 1) * (2 * Real.exp (-x ^ 2))))
      (g := fun x ↦ B ^ 2 * (x ^ (n + 2) * (2 * Real.exp (-x ^ 2)))) (h1.sub h2) h3,
    integral_sub h1 h2,
    integral_const_mul, integral_const_mul, integral_const_mul,
    (fockMoment_integrable_and_eq n).2,
    (fockMoment_integrable_and_eq (n + 1)).2,
    (fockMoment_integrable_and_eq (n + 2)).2] at hsq_nonneg
  have hA_sq : A ^ 2 = c (n + 2) := Real.sq_sqrt (hc_pos (n + 2)).le
  have hB_sq : B ^ 2 = c n := Real.sq_sqrt (hc_pos n).le
  change 0 ≤ A ^ 2 * c n - 2 * A * B * c (n + 1) + B ^ 2 * c (n + 2) at hsq_nonneg
  rw [hA_sq, hB_sq] at hsq_nonneg
  have hle : c (n + 1) ≤ A * B := by
    have hdiff : 0 ≤ 2 * A * B * (A * B - c (n + 1)) := by
      have : 2 * A * B * (A * B - c (n + 1)) =
          c (n + 2) * c n - 2 * A * B * c (n + 1) + c n * c (n + 2) := by
        calc
          2 * A * B * (A * B - c (n + 1))
              = 2 * (A ^ 2) * (B ^ 2) - 2 * A * B * c (n + 1) := by ring
          _ = 2 * c (n + 2) * c n - 2 * A * B * c (n + 1) := by rw [hA_sq, hB_sq]
          _ = c (n + 2) * c n - 2 * A * B * c (n + 1) + c n * c (n + 2) := by ring
      linarith
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hdiff (by positivity))
  have hsq_le : (c (n + 1)) ^ 2 ≤ (A * B) ^ 2 :=
    pow_le_pow_left₀ (hc_pos (n + 1)).le hle 2
  have hAB_sq : (A * B) ^ 2 = c n * c (n + 2) := by
    calc
      (A * B) ^ 2 = B ^ 2 * A ^ 2 := by ring
      _ = c n * c (n + 2) := by rw [hA_sq, hB_sq]
  dsimp only [c] at hsq_le hAB_sq
  linarith

/-- The Segal–Bargmann–Fock radial moment weight on `(0, ∞)` with Gaussian density
`μ(r) = 2 e^{-r^2}` (so `dν(z) = e^{-|z|^2} dz / π`) and moments `c_n = Γ((n + 1) / 2)`. -/
def fockWeight : RadialMomentWeight where
  density := fun r ↦ 2 * Real.exp (-r ^ 2)
  radius := ⊤
  moment := fun n ↦ Real.Gamma (((n : ℝ) + 1) / 2)
  radius_pos := ENNReal.zero_lt_top
  measurable_density :=
    measurable_const.mul (Real.measurable_exp.comp (measurable_id.pow_const 2).neg)
  density_nonneg := fun _ _ ↦ by positivity
  support_pos := by
    intro R₁ _
    rw [radialSet_top]
    have hinter : Ioi (0 : ℝ) ∩ Ioi R₁ = Ioi (max 0 R₁) := by
      ext r; simp [max_lt_iff]
    rw [hinter]
    have hint0 : IntegrableOn (fun r : ℝ ↦ 2 * Real.exp (-r ^ 2)) (Ioi 0) volume := by
      simpa using (fockMoment_integrable_and_eq 0).1
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ ↦ by positivity)
      (hint0.mono_set (Ioi_subset_Ioi (le_max_left 0 R₁)))]
    have hsupp : Function.support (fun r : ℝ ↦ 2 * Real.exp (-r ^ 2)) = univ := by
      ext r; simp
    rw [hsupp, univ_inter, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  moment_pos := fun n ↦ Real.Gamma_pos_of_pos (by positivity)
  ratio_monotone := by
    left
    refine monotone_nat_of_le_succ fun n ↦ ?_
    rw [div_le_div_iff₀ (Real.Gamma_pos_of_pos (by positivity))
      (Real.Gamma_pos_of_pos (by positivity))]
    linarith [fockMoment_log_convex n, sq (Real.Gamma ((((n + 1 : ℕ) : ℝ) + 1) / 2))]
  tendsto_ratio := by
    let q : ℕ → ℝ := fun n ↦
      Real.Gamma ((((n + 1 : ℕ) : ℝ) + 1) / 2) / Real.Gamma (((n : ℝ) + 1) / 2)
    have hq_mono : Monotone q := by
      refine monotone_nat_of_le_succ fun n ↦ ?_
      dsimp only [q]
      rw [div_le_div_iff₀ (Real.Gamma_pos_of_pos (by positivity))
        (Real.Gamma_pos_of_pos (by positivity))]
      linarith [fockMoment_log_convex n, sq (Real.Gamma ((((n + 1 : ℕ) : ℝ) + 1) / 2))]
    have hq_prod : ∀ n : ℕ, q n * q (n + 1) = ((n : ℝ) + 1) / 2 := by
      intro n
      dsimp only [q]
      have hc0 : Real.Gamma (((n : ℝ) + 1) / 2) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by positivity)).ne'
      have hc1 : Real.Gamma ((((n + 1 : ℕ) : ℝ) + 1) / 2) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by positivity)).ne'
      have hstep : (((n + 1 + 1 : ℕ) : ℝ) + 1) / 2 = ((n : ℝ) + 1) / 2 + 1 := by
        push_cast; ring
      rw [mul_comm, div_mul_div_cancel₀ hc1, hstep, Real.Gamma_add_one (by positivity)]
      field_simp [hc0]
    have hq_atTop : Tendsto q atTop atTop := by
      rw [tendsto_atTop]
      intro b
      rw [eventually_atTop]
      obtain ⟨N, hN⟩ := exists_nat_gt (2 * (max b 0) ^ 2)
      refine ⟨N + 1, fun m hm ↦ ?_⟩
      obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      have hpos : 0 ≤ q (n + 1) := div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le
        (Real.Gamma_pos_of_pos (by positivity)).le
      have hsq_lt : (max b 0) ^ 2 ≤ (q (n + 1)) ^ 2 := by
        have h1 : ((n : ℝ) + 1) / 2 = q n * q (n + 1) := (hq_prod n).symm
        have h2 : q n * q (n + 1) ≤ (q (n + 1)) ^ 2 := by nlinarith [hq_mono (Nat.le_succ n)]
        have h3 : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
        linarith
      have hle_max : max b 0 ≤ q (n + 1) := by nlinarith
      exact le_trans (le_max_left b 0) hle_max
    rw [ENNReal.tendsto_nhds_top_iff_nnreal]
    intro B
    have hev : ∀ᶠ n : ℕ in atTop, (B : ℝ) < q n :=
      hq_atTop.eventually (eventually_gt_atTop (B : ℝ))
    filter_upwards [hev] with n hn
    exact ENNReal.coe_lt_ofReal.mpr hn
  integrable_moment := by
    intro n
    rw [radialSet_top]
    exact (fockMoment_integrable_and_eq n).1
  moment_eq := by
    intro n
    rw [radialSet_top]
    exact ((fockMoment_integrable_and_eq n).2).symm

@[simp]
lemma fockWeight_radius : fockWeight.radius = ⊤ := by
  dsimp [fockWeight]

@[simp]
lemma fockWeight_density (r : ℝ) : fockWeight.density r = 2 * Real.exp (-r ^ 2) := by
  dsimp [fockWeight]

@[simp]
lemma fockWeight_moment (n : ℕ) : fockWeight.moment n = Real.Gamma (((n : ℝ) + 1) / 2) := by
  dsimp [fockWeight]

/-- Odd moments `c_{2n+1} = n!` of the Segal–Bargmann–Fock weight (`main.tex` line 547). -/
lemma fockWeight_moment_odd (n : ℕ) :
    fockWeight.moment (2 * n + 1) = (n.factorial : ℝ) := by
  simp only [fockWeight_moment]
  have harg : (((2 * n + 1 : ℕ) : ℝ) + 1) / 2 = (n : ℝ) + 1 := by push_cast; ring
  rw [harg, Real.Gamma_nat_eq_factorial]

/-- The Segal–Bargmann–Fock weight satisfies the diagonal moment-ratio limit condition
(`main.tex` lines 547–559). -/
theorem hasMomentRatioLimit_fockWeight : fockWeight.HasMomentRatioLimit := by
  intro m
  have hlim := (tendsto_Gamma_momentRatio m).comp tendsto_natCast_atTop_atTop
  refine hlim.congr fun l ↦ ?_
  dsimp only [Function.comp_apply]
  change Real.Gamma ((l : ℝ) + (m : ℝ) / 2 + 1) /
      (Real.sqrt (Real.Gamma ((l : ℝ) + (m : ℝ) + 1)) * Real.sqrt (Real.Gamma ((l : ℝ) + 1))) =
    fockWeight.moment (l + m + l + 1) /
      (Real.sqrt (fockWeight.moment (2 * (l + m) + 1)) * Real.sqrt (fockWeight.moment (2 * l + 1)))
  simp only [fockWeight_moment]
  have h1 : (((l + m + l + 1 : ℕ) : ℝ) + 1) / 2 = (l : ℝ) + (m : ℝ) / 2 + 1 := by
    push_cast; ring
  have h2 : (((2 * (l + m) + 1 : ℕ) : ℝ) + 1) / 2 = (l : ℝ) + (m : ℝ) + 1 := by
    push_cast; ring
  have h3 : (((2 * l + 1 : ℕ) : ℝ) + 1) / 2 = (l : ℝ) + 1 := by push_cast; ring
  rw [h1, h2, h3]

/-! ### Section 4 Compiling Errata Counterexamples on `bergmanWeight` -/

/-- Radial counterexample symbol `σ(z) = if ‖z‖ < 1/4 then 1 else ‖z‖^2 / 2` on `𝔻(0, 1)`
demonstrating that Corollary 4.2 (`main.tex` line 542) fails at the left endpoint `α = 1/2`
(on `[1/2, β]` for `β ∈ (1/2, 1)`, as well as on `[1/2, 1/2]`) unless
`(haarAddCircle (T := 2 * π)).real {θ | σ̃ θ = α ∨ σ̃ θ = β} = 0`. -/
def erratumCor42Symbol (z : ℂ) : ℝ :=
  if ‖z‖ < 1 / 4 then 1 else ‖z‖ ^ 2 / 2

lemma measurable_erratumCor42Symbol : Measurable erratumCor42Symbol :=
  Measurable.ite (measurableSet_lt measurable_norm measurable_const)
    measurable_const ((measurable_norm.pow_const 2).div_const 2)

/-- Bounds `1 / 32 ≤ erratumCor42Symbol z ≤ 1` on the open unit disc `‖z‖ < 1`. -/
lemma erratumCor42Symbol_bounds {z : ℂ} (hz : ‖z‖ < 1) :
    1 / 32 ≤ erratumCor42Symbol z ∧ erratumCor42Symbol z ≤ 1 := by
  unfold erratumCor42Symbol
  split_ifs with hlt
  · norm_num
  · push Not at hlt
    constructor <;> nlinarith [norm_nonneg z]

/-- The radial limit of `erratumCor42Symbol` as `r → 1⁻` is identically `1 / 2`. -/
theorem hasRadialLimit_erratumCor42Symbol :
    HasRadialLimit 1 erratumCor42Symbol (fun _ ↦ 1 / 2) := by
  refine hasRadialLimit_of_forall fun θ ↦ ?_
  have hev : ∀ᶠ r in radialFilter 1, (1 / 4 : ℝ) < r :=
    eventually_gt_radialFilter zero_lt_one (by norm_num)
  have hlim : Tendsto (fun r : ℝ ↦ r ^ 2 / 2) (radialFilter 1) (𝓝 ((1 : ℝ) ^ 2 / 2)) := by
    rw [radialFilter_one_eq]
    exact ((tendsto_id.mono_left nhdsWithin_le_nhds).pow 2).div_const 2
  have hval : (1 : ℝ) ^ 2 / 2 = 1 / 2 := by norm_num
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [hev] with r hr
  have hr_pos : 0 < r := by linarith
  unfold erratumCor42Symbol
  rw [norm_polarEval hr_pos.le, ite_eq_right_iff.mpr fun hlt ↦ (not_lt.mpr hr.le hlt).elim]

private lemma two_mul_add_two_lt_sixteen_pow {j : ℕ} (hj : 1 ≤ j) :
    2 * ((j : ℝ) + 2) < (16 : ℝ) ^ (j + 1) := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : (1 : ℝ) ≤ (16 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
    have hpow : (16 : ℝ) ^ (k + 2) = 16 * (16 : ℝ) ^ (k + 1) := by ring
    push_cast; linarith

private noncomputable def erratumCor42RadialTrunc (r : ℝ) : ℝ :=
  if r < 1 / 4 then 1 else if r < 1 then r ^ 2 / 2 else 0

private lemma measurable_erratumCor42RadialTrunc : Measurable erratumCor42RadialTrunc :=
  Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_id measurable_const)
      ((measurable_id.pow_const 2).div_const 2) measurable_const)

private lemma abs_erratumCor42RadialTrunc_le_one (r : ℝ) :
    |erratumCor42RadialTrunc r| ≤ 1 := by
  unfold erratumCor42RadialTrunc
  rw [abs_le]
  split_ifs with h1 h2 <;> constructor <;> nlinarith

private lemma bergman_radial_matrix_entry {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∀ r : ℝ, |f r| ≤ 1) (N : ℕ) (j l : Fin (N + 1)) :
    (bergmanWeight.compressedToeplitzMatrix (fun z ↦ f ‖z‖) N) j l =
      if j = l then
        ((∫ r in Ioo (0 : ℝ) 1, bergmanWeight.radialProbDensity j r * f r : ℝ) : ℂ)
      else 0 := by
  rw [bergmanWeight.compressedToeplitzMatrix_apply]
  have hint : Integrable (fun z : ℂ ↦ (f ‖z‖ : ℂ) *
      (bergmanWeight.monomialFun l z * star (bergmanWeight.monomialFun j z)))
      bergmanWeight.diskMeasure := by
    have hprod := (bergmanWeight.memLp_monomialFun l).norm.integrable_mul
      (bergmanWeight.memLp_monomialFun j).norm
    refine hprod.mono'
      (((Complex.measurable_ofReal.comp (hf_meas.comp measurable_norm)).mul
        ((bergmanWeight.measurable_monomialFun l).mul
          (Complex.continuous_conj.measurable.comp
            (bergmanWeight.measurable_monomialFun j)))).aestronglyMeasurable)
      (ae_of_all _ fun z ↦ ?_)
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star, Pi.mul_apply]
    have hnn : 0 ≤ ‖bergmanWeight.monomialFun l z‖ * ‖bergmanWeight.monomialFun j z‖ :=
      mul_nonneg (norm_nonneg _) (norm_nonneg _)
    nlinarith [hf_bdd ‖z‖]
  rw [bergmanWeight.integral_diskMeasure_eq_polar hint]
  have hrad : radialSet bergmanWeight.radius = Ioo (0 : ℝ) 1 := by
    rw [bergmanWeight_radius, radialSet_of_ne_top ENNReal.one_ne_top, ENNReal.toReal_one]
  rw [hrad]
  have hcongr : EqOn
      (fun r : ℝ ↦ (r * bergmanWeight.density r) •
        ∫ θ : AddCircle (2 * π),
          (f ‖polarEval r θ‖ : ℂ) *
            (bergmanWeight.monomialFun l (polarEval r θ) *
              star (bergmanWeight.monomialFun j (polarEval r θ)))
          ∂(haarAddCircle (T := 2 * π)))
      (fun r : ℝ ↦ if j = l then
        ((bergmanWeight.radialProbDensity j r * f r : ℝ) : ℂ) else 0)
      (Ioo (0 : ℝ) 1) := by
    intro r hr
    have heval : ∀ θ : AddCircle (2 * π),
        (f ‖polarEval r θ‖ : ℂ) *
          (bergmanWeight.monomialFun l (polarEval r θ) *
            star (bergmanWeight.monomialFun j (polarEval r θ))) =
        ((f r * (r ^ ((l : ℕ) + (j : ℕ)) /
          (Real.sqrt (bergmanWeight.moment (2 * (l : ℕ) + 1)) *
            Real.sqrt (bergmanWeight.moment (2 * (j : ℕ) + 1)))) : ℝ) : ℂ) *
        fourier (((l : ℕ) : ℤ) - ((j : ℕ) : ℤ)) θ := by
      intro θ
      have hc_inv : conj (AddCircle.toCircle θ : ℂ) = (AddCircle.toCircle θ : ℂ)⁻¹ := by
        have hmul : (AddCircle.toCircle θ : ℂ) * conj (AddCircle.toCircle θ : ℂ) = 1 := by
          rw [Complex.mul_conj, ← Complex.ofReal_one]
          congr 1; exact Circle.normSq_coe (AddCircle.toCircle θ)
        exact (mul_eq_one_iff_eq_inv₀ (Circle.coe_ne_zero _)).mp (by rw [mul_comm]; exact hmul)
      have hf : fourier (((l : ℕ) : ℤ) - ((j : ℕ) : ℤ)) θ =
          (AddCircle.toCircle θ : ℂ) ^ (l : ℕ) * (conj (AddCircle.toCircle θ : ℂ)) ^ (j : ℕ) := by
        rw [fourier_apply, sub_eq_add_neg, add_zsmul, toCircle_add, Circle.coe_mul,
          natCast_zsmul, toCircle_nsmul, Circle.coe_pow,
          neg_smul, toCircle_neg, Circle.coe_inv, natCast_zsmul, toCircle_nsmul,
          Circle.coe_pow, ← inv_pow, hc_inv]
      rw [norm_polarEval hr.1.le, polarEval_def, ← starRingEnd_apply]
      change ((f r : ℂ) *
          ((((r : ℂ) * (AddCircle.toCircle θ : ℂ)) ^ (l : ℕ) /
            (Real.sqrt (bergmanWeight.moment (2 * (l : ℕ) + 1)) : ℂ)) *
          starRingEnd ℂ (((r : ℂ) * (AddCircle.toCircle θ : ℂ)) ^ (j : ℕ) /
            (Real.sqrt (bergmanWeight.moment (2 * (j : ℕ) + 1)) : ℂ)))) = _
      simp only [mul_pow, map_div₀, map_mul, map_pow,
        Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow]
      rw [hf]
      ring
    simp_rw [heval]
    rw [integral_const_mul]
    have hfour : (∫ θ : AddCircle (2 * π),
        fourier (((l : ℕ) : ℤ) - ((j : ℕ) : ℤ)) θ ∂(haarAddCircle (T := 2 * π))) =
        if j = l then 1 else 0 := by
      by_cases hjl : j = l
      · subst hjl; simp
      · rw [ite_eq_right_iff.mpr fun h ↦ (hjl h).elim]
        have hne : ((l : ℕ) : ℤ) - ((j : ℕ) : ℤ) ≠ 0 :=
          sub_ne_zero.mpr (by exact_mod_cast Fin.val_ne_of_ne (Ne.symm hjl))
        have h0 : ⟪fourierLp (T := 2 * π) 2 (((l : ℕ) : ℤ) - ((j : ℕ) : ℤ)),
            fourierLp (T := 2 * π) 2 0⟫_ℂ = 0 :=
          (orthonormal_fourier (T := 2 * π)).2 hne
        rw [L2.inner_def] at h0
        have hae0 : (fun θ : AddCircle (2 * π) ↦
            ⟪(fourierLp (T := 2 * π) 2 (((l : ℕ) : ℤ) - ((j : ℕ) : ℤ))) θ,
              (fourierLp (T := 2 * π) 2 0) θ⟫_ℂ) =ᵐ[haarAddCircle (T := 2 * π)]
            fun θ : AddCircle (2 * π) ↦
              conj (fourier (((l : ℕ) : ℤ) - ((j : ℕ) : ℤ)) θ) := by
          filter_upwards [coeFn_fourierLp (T := 2 * π) 2 (((l : ℕ) : ℤ) - ((j : ℕ) : ℤ)),
            coeFn_fourierLp (T := 2 * π) 2 0] with θ h1 h2
          rw [h1, h2]; simp [RCLike.inner_apply]
        rw [integral_congr_ae hae0] at h0
        have hconj_int := congr_arg (starRingEnd ℂ) h0
        rw [← integral_conj] at hconj_int
        simpa using hconj_int
    rw [hfour]
    split_ifs with hjl
    · subst hjl
      rw [mul_one, Complex.real_smul, ← Complex.ofReal_mul]
      congr 1
      rw [RadialMomentWeight.radialProbDensity_def]
      have h2j : (j : ℕ) + (j : ℕ) = 2 * (j : ℕ) := by ring
      rw [h2j, Real.mul_self_sqrt (bergmanWeight.moment_pos _).le]
      field_simp [(bergmanWeight.moment_pos _).ne']
      ring
    · simp
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr]
  split_ifs with hjl
  · rw [integral_complex_ofReal]
  · simp

private lemma bergman_erratumCor42_matrix_eq (N : ℕ) (j l : Fin (N + 1)) :
    (bergmanWeight.compressedToeplitzMatrix erratumCor42Symbol N) j l =
      (bergmanWeight.compressedToeplitzMatrix
        (fun z ↦ erratumCor42RadialTrunc ‖z‖) N) j l := by
  classical
  simp only [RadialMomentWeight.compressedToeplitzMatrix_apply]
  refine integral_congr_ae ?_
  rw [Filter.EventuallyEq]
  change ∀ᵐ z ∂(volume.withDensity (ENNReal.ofReal ∘ bergmanWeight.diskDensity)), _
  rw [ae_withDensity_iff
    (ENNReal.measurable_ofReal.comp bergmanWeight.measurable_diskDensity)]
  refine ae_of_all _ fun z hdens ↦ ?_
  have hz_mem : ‖z‖ ∈ radialSet bergmanWeight.radius := by
    by_contra hnot
    apply hdens
    change ENNReal.ofReal
      (if ‖z‖ ∈ radialSet bergmanWeight.radius then
        bergmanWeight.density ‖z‖ / (2 * π) else 0) = 0
    rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim, ENNReal.ofReal_zero]
  have hz_lt1 : ‖z‖ < 1 := by
    rw [bergmanWeight_radius, radialSet_of_ne_top ENNReal.one_ne_top, ENNReal.toReal_one] at hz_mem
    exact hz_mem.2
  have heq : erratumCor42Symbol z = erratumCor42RadialTrunc ‖z‖ := by
    unfold erratumCor42Symbol erratumCor42RadialTrunc
    by_cases h1 : ‖z‖ < 1 / 4
    · rw [ite_eq_left_iff.mpr fun h ↦ (h h1).elim, ite_eq_left_iff.mpr fun h ↦ (h h1).elim]
    · rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim, ite_eq_right_iff.mpr fun h ↦ (h1 h).elim,
        ite_eq_left_iff.mpr fun h ↦ (h hz_lt1).elim]
  rw [heq]

/-- For every `j ≥ 1`, the `j`-th diagonal entry (eigenvalue) of the Bergman compression of
`erratumCor42Symbol` satisfies `(P_N T_σ P_N)_{j, j}.re < 1 / 2`. -/
theorem erratumCor42Symbol_diag_lt_half {N : ℕ} {j : Fin (N + 1)} (hj : 1 ≤ (j : ℕ)) :
    (bergmanWeight.compressedToeplitzMatrix erratumCor42Symbol N j j).re < 1 / 2 := by
  rw [bergman_erratumCor42_matrix_eq,
    bergman_radial_matrix_entry measurable_erratumCor42RadialTrunc
      abs_erratumCor42RadialTrunc_le_one N j j]
  simp only [↓reduceIte, Complex.ofReal_re]
  let idx : ℕ := (j : ℕ)
  have hdens : ∀ r : ℝ, bergmanWeight.radialProbDensity idx r =
      2 * ((idx : ℝ) + 1) * r ^ (2 * idx + 1) := by
    intro r
    rw [RadialMomentWeight.radialProbDensity_def, bergmanWeight_moment_odd, bergmanWeight_density]
    field_simp [show (idx : ℝ) + 1 ≠ 0 by positivity]
  have hdom : ∀ r ∈ Ioo (0 : ℝ) 1,
      bergmanWeight.radialProbDensity idx r * erratumCor42RadialTrunc r ≤
        ((idx : ℝ) + 1) * r ^ (2 * idx + 3) +
          (Ioo (0 : ℝ) (1 / 4)).indicator
            (fun x : ℝ ↦ 2 * ((idx : ℝ) + 1) * x ^ (2 * idx + 1)) r := by
    intro r hr
    unfold erratumCor42RadialTrunc
    rw [hdens r]
    by_cases hr4 : r < 1 / 4
    · have hmem4 : r ∈ Ioo (0 : ℝ) (1 / 4) := ⟨hr.1, hr4⟩
      rw [ite_eq_left_iff.mpr fun h ↦ (h hr4).elim, indicator_of_mem hmem4]
      have hnonneg : 0 ≤ ((idx : ℝ) + 1) * r ^ (2 * idx + 3) := by
        have := hr.1.le; positivity
      linarith
    · have hnot4 : r ∉ Ioo (0 : ℝ) (1 / 4) := fun h ↦ hr4 h.2
      rw [ite_eq_right_iff.mpr fun h ↦ (hr4 h).elim,
        ite_eq_left_iff.mpr fun h ↦ (h hr.2).elim, indicator_of_notMem hnot4]
      have hpow_eq : r ^ (2 * idx + 3) = r ^ (2 * idx + 1) * r ^ 2 := by ring
      linarith [show 2 * ((idx : ℝ) + 1) * r ^ (2 * idx + 1) * (r ^ 2 / 2) =
        ((idx : ℝ) + 1) * r ^ (2 * idx + 3) by rw [hpow_eq]; ring]
  have hrad : radialSet bergmanWeight.radius = Ioo (0 : ℝ) 1 := by
    rw [bergmanWeight_radius, radialSet_of_ne_top ENNReal.one_ne_top, ENNReal.toReal_one]
  have hint_lhs : IntegrableOn
      (fun r : ℝ ↦ bergmanWeight.radialProbDensity idx r * erratumCor42RadialTrunc r)
      (Ioo (0 : ℝ) 1) volume := by
    refine ((bergmanWeight.integrableOn_radialProbDensity idx).congr_set_ae
      (by rw [hrad])).mono'
      ((bergmanWeight.measurable_radialProbDensity idx).mul
        measurable_erratumCor42RadialTrunc).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ ?_)
    have hnn : 0 ≤ bergmanWeight.radialProbDensity idx r :=
      bergmanWeight.radialProbDensity_nonneg idx (by rwa [hrad])
    have hfnn : 0 ≤ erratumCor42RadialTrunc r := by
      unfold erratumCor42RadialTrunc; split_ifs <;> positivity
    rw [Real.norm_of_nonneg (mul_nonneg hnn hfnn)]
    have hle1 : erratumCor42RadialTrunc r ≤ 1 :=
      (abs_le.mp (abs_erratumCor42RadialTrunc_le_one r)).2
    nlinarith
  have hcont1 : Continuous fun r : ℝ ↦ ((idx : ℝ) + 1) * r ^ (2 * idx + 3) := by fun_prop
  have hcont2 : Continuous fun x : ℝ ↦ 2 * ((idx : ℝ) + 1) * x ^ (2 * idx + 1) := by
    fun_prop
  have hint_rhs1 : IntegrableOn (fun r : ℝ ↦ ((idx : ℝ) + 1) * r ^ (2 * idx + 3))
      (Ioo (0 : ℝ) 1) volume :=
    hcont1.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hint_rhs2 : IntegrableOn
      ((Ioo (0 : ℝ) (1 / 4)).indicator
        (fun x : ℝ ↦ 2 * ((idx : ℝ) + 1) * x ^ (2 * idx + 1)))
      (Ioo (0 : ℝ) 1) volume :=
    (hcont2.integrableOn_Icc.mono_set Ioo_subset_Icc_self).indicator measurableSet_Ioo
  have hmono :=
    setIntegral_mono_on hint_lhs (hint_rhs1.add hint_rhs2) measurableSet_Ioo hdom
  dsimp only [Pi.add_apply] at hmono
  rw [integral_add hint_rhs1 hint_rhs2, integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo] at hmono
  have hinter4 : Ioo (0 : ℝ) (1 / 4) ∩ Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) (1 / 4) :=
    inter_eq_left.mpr (Ioo_subset_Ioo_right (by norm_num))
  rw [hinter4] at hmono
  have hint1_val : ∫ r in Ioo (0 : ℝ) 1, ((idx : ℝ) + 1) * r ^ (2 * idx + 3) =
      ((idx : ℝ) + 1) / (2 * ((idx : ℝ) + 2)) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_const_mul, integral_pow]
    simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat]
    field_simp [show (idx : ℝ) + 2 ≠ 0 by positivity]
    ring
  have hint2_val : ∫ r in Ioo (0 : ℝ) (1 / 4), 2 * ((idx : ℝ) + 1) * r ^ (2 * idx + 1) =
      ((16 : ℝ) ^ (idx + 1))⁻¹ := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_const_mul, integral_pow]
    simp only [zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat]
    have hpow4 : ((1 / 4 : ℝ) ^ (2 * idx + 2)) = ((16 : ℝ) ^ (idx + 1))⁻¹ := by
      have h16 : (16 : ℝ) = 4 ^ 2 := by norm_num
      rw [one_div, inv_pow, h16, ← pow_mul]; congr 2
    have hexp : 2 * idx + 1 + 1 = 2 * idx + 2 := by ring
    rw [hexp, hpow4]
    field_simp [show (idx : ℝ) + 1 ≠ 0 by positivity]
    ring
  rw [hint1_val, hint2_val] at hmono
  have hlt_inv : ((16 : ℝ) ^ (idx + 1))⁻¹ < (2 * ((idx : ℝ) + 2))⁻¹ :=
    inv_strictAnti₀ (by positivity) (two_mul_add_two_lt_sixteen_pow hj)
  have hsum_half : ((idx : ℝ) + 1) / (2 * ((idx : ℝ) + 2)) + (2 * ((idx : ℝ) + 2))⁻¹ = 1 / 2 := by
    field_simp [show (idx : ℝ) + 2 ≠ 0 by positivity]; ring
  change ∫ r in Ioo (0 : ℝ) 1, bergmanWeight.radialProbDensity idx r *
    erratumCor42RadialTrunc r < 1 / 2
  linarith

/-- Off-diagonal entries of `bergmanWeight.compressedToeplitzMatrix erratumCor42Symbol N` vanish
because `erratumCor42Symbol` is radial. -/
theorem erratumCor42Symbol_offDiag {N : ℕ} {j l : Fin (N + 1)} (hjl : j ≠ l) :
    (bergmanWeight.compressedToeplitzMatrix erratumCor42Symbol N) j l = 0 := by
  rw [bergman_erratumCor42_matrix_eq,
    bergman_radial_matrix_entry measurable_erratumCor42RadialTrunc
      abs_erratumCor42RadialTrunc_le_one N j l,
    ite_eq_right_iff.mpr fun h ↦ (hjl h).elim]

/-- At most one diagonal eigenvalue (`j = 0`) of the Bergman compression of `erratumCor42Symbol`
lies in `[1/2, 1/2]`, whereas the boundary limit `σ̃ ≡ 1/2` takes value `1/2 ∈ [1/2, 1/2]`
with full measure `1`. -/
theorem erratumCor42Symbol_diag_count_le_one (N : ℕ) :
    (Finset.univ.filter fun j : Fin (N + 1) ↦
      1 / 2 ≤ (bergmanWeight.compressedToeplitzMatrix erratumCor42Symbol N j j).re ∧
      (bergmanWeight.compressedToeplitzMatrix erratumCor42Symbol N j j).re ≤ 1 / 2).card ≤ 1 := by
  have hsub : (Finset.univ.filter fun j : Fin (N + 1) ↦
      1 / 2 ≤ (bergmanWeight.compressedToeplitzMatrix erratumCor42Symbol N j j).re ∧
      (bergmanWeight.compressedToeplitzMatrix erratumCor42Symbol N j j).re ≤ 1 / 2) ⊆
      ({⟨0, Nat.succ_pos N⟩} : Finset (Fin (N + 1))) := by
    intro j hj
    rw [Finset.mem_filter] at hj
    rw [Finset.mem_singleton]
    ext
    by_contra hne
    have hge1 : 1 ≤ (j : ℕ) := Nat.one_le_iff_ne_zero.mpr hne
    exact lt_irrefl _ (lt_of_le_of_lt hj.2.1 (erratumCor42Symbol_diag_lt_half hge1))
  exact le_trans (Finset.card_le_card hsub) (by simp)

/-- The boundary limit `σ̃ ≡ 1/2` of `erratumCor42Symbol` has full measure `1` on `[1/2, 1/2]`. -/
theorem haarAddCircle_real_erratumCor42Symbol_Icc :
    (haarAddCircle (T := 2 * π)).real
      {θ : AddCircle (2 * π) |
        1 / 2 ≤ (fun _ : AddCircle (2 * π) ↦ (1 / 2 : ℝ)) θ ∧
        (fun _ : AddCircle (2 * π) ↦ (1 / 2 : ℝ)) θ ≤ 1 / 2} = 1 := by
  have huniv :
      {θ : AddCircle (2 * π) |
        1 / 2 ≤ (fun _ : AddCircle (2 * π) ↦ (1 / 2 : ℝ)) θ ∧
        (fun _ : AddCircle (2 * π) ↦ (1 / 2 : ℝ)) θ ≤ 1 / 2} = univ := by
    ext x
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    exact ⟨le_rfl, le_rfl⟩
  rw [huniv, probReal_univ]

/-- Unnormalized trace of the Bergman compression for constant symbol `σ ≡ 1`:
`tr(P_N T_1 P_N) = N + 1`, demonstrating why the `(N + 1)⁻¹` factor omitted in `main.tex` lines
535 and 563 is required. -/
theorem erratumCor41_unnormalized_trace (N : ℕ) :
    Matrix.trace (bergmanWeight.compressedToeplitzMatrix (fun _ : ℂ ↦ (1 : ℝ)) N) =
      (N + 1 : ℂ) := by
  have hdiag : ∀ j : Fin (N + 1),
      (bergmanWeight.compressedToeplitzMatrix (fun _ : ℂ ↦ (1 : ℝ)) N) j j = 1 := by
    intro j
    rw [bergmanWeight.compressedToeplitzMatrix_diag (M := 1) (measurable_const (α := ℝ))
      (fun _ ↦ by norm_num) N j]
    simp only [Complex.ofReal_one, integral_const, probReal_univ, one_smul]
  simp only [Matrix.trace, Matrix.diag, hdiag, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]

end Papers.arxiv_2412_00612
