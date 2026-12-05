module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy J. Healey, Roberto Paroni, Phoebus
   Rosakis, "Sharp-interface limits for brittle fracture via the inverse-deformation
   formulation", arXiv:2403.00838, https://arxiv.org/abs/2403.00838. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BoundedVariation.Helly.Selection
public import Papers.arxiv_2403_00838.SharpInterfaceDefs

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue

/-!
# Sharp-Interface $\Gamma$-Limit and Minimizers for the Free Bar (Section 3)

This module establishes Proposition 2 (`\label{prop2}`) and the sharp-interface minimization
analysis of `I[H]` (`\label{eq9}`) from Section 3 of Healey, Paroni, and Rosakis
(`arXiv:2403.00838`):

1. **Modica--Mortola primitive and BV characterization**: the primitive
   `Φ(t) = ∫_0^t √(2 W*(max τ 0)) dτ`, variation bounds `∫_0^λ |Φ(H)'| ≤ I_ε[H]`, and
   characterization of `{0, 1}`-valued functions of bounded variation on `(0, λ)` as step
   functions in `PC(0, λ)` with sharp jump count `#D(H)`.
2. **Proposition 2 (`\label{prop2}`)**: under the quadratic large-`H` growth condition
   `\label{eq8}` and `λ ≥ 1`, any sequence `{H_n}` with uniformly bounded `I_{ε_n}[H_n]`
   (`ε_n → 0⁺`) admits an `L¹(0, λ)`-convergent subsequence whose limit points lie in `PC(0, λ)`
   with values in `{0, 1}` a.e. (`proposition_2_compactness`), and `{I_ε}` $\Gamma$-converges in
   `L¹(0, λ)` to `I` (`proposition_2_gamma_convergence`).
3. **Minimizers of `I[H]` (`\label{eq9}`)**: for `λ = 1`, `H ≡ 1` uniquely minimizes `I` with
   `I[1] = 0` (`free_bar_limit_minimizer_eq_one`); for `λ > 1`, every finite-energy field has
   `#D(H) ≥ 1`, the minimum energy `C_{W*}` is attained by single-end-crack configurations
   `1_{(0,1)}` and `1_{(λ-1,λ)}`, and multi-crack configurations have `I[H] ≥ 2 C_{W*}`
   (`free_bar_limit_minimizer_gt_one`).

## Main declarations

* `Papers.«arxiv-2403.00838».mmPrimitive`: Modica--Mortola primitive `Φ(t)`.
* `Papers.«arxiv-2403.00838».proposition_2_compactness`: precompactness in `L¹(0, λ)` under
  uniform `I_{ε_n}` bounds (`\label{prop2}`).
* `Papers.«arxiv-2403.00838».proposition_2_gamma_convergence`: sequential $\Gamma$-convergence
  `I_ε → I` in `L¹(0, λ)` (`\label{prop2}`).
* `Papers.«arxiv-2403.00838».free_bar_limit_minimizer_eq_one`,
  `Papers.«arxiv-2403.00838».free_bar_limit_minimizer_gt_one`: global minimizers of `I[H]`
  for `λ = 1` and `λ > 1` (Section 3, lines 469–547).

## Source correspondence

In `paper_jmps_5.tex`:
* Section 3, `\label{prop2}` (lines 446–467): `proposition_2_compactness`,
  `proposition_2_gamma_convergence`.
* Section 3, minimization of `\label{eq9}` (lines 469–547, Figures 3–4):
  `free_bar_limit_minimizer_eq_one`, `free_bar_limit_minimizer_gt_one`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Interval Topology

namespace Papers.arxiv_2403_00838

/-! ### Modica--Mortola Primitive and Variation Bounds -/

/-- Modica--Mortola integrand `√(2 W*(max τ 0))` extended continuously to `ℝ`. -/
def mmIntegrand (W : ℝ → ℝ) (τ : ℝ) : ℝ :=
  Real.sqrt (2 * inverseStoredEnergy W (max τ 0))

/-- Modica--Mortola primitive `Φ(t) := ∫_0^t √(2 W*(max τ 0)) dτ` on `ℝ`. -/
def mmPrimitive (W : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, mmIntegrand W τ

private lemma continuous_mmIntegrand {W : ℝ → ℝ} (hW : IsStoredEnergy W) :
    Continuous (mmIntegrand W) := by
  refine Real.continuous_sqrt.comp (continuous_const.mul ?_)
  exact (continuousOn_inverseStoredEnergy hW).comp_continuous
    (continuous_id.max continuous_const) (fun x ↦ le_max_right x 0)

private lemma mmIntegrand_nonneg (W : ℝ → ℝ) (τ : ℝ) : 0 ≤ mmIntegrand W τ :=
  Real.sqrt_nonneg _

private lemma mmIntegrand_pos {W : ℝ → ℝ} (hW : IsStoredEnergy W) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ ≠ 1) : 0 < mmIntegrand W τ := by
  rw [mmIntegrand, max_eq_left hτ0.le]
  exact Real.sqrt_pos.mpr (mul_pos two_pos (inverseStoredEnergy_pos hW hτ0 hτ1))

private lemma hasDerivAt_mmPrimitive {W : ℝ → ℝ} (hW : IsStoredEnergy W) (t : ℝ) :
    HasDerivAt (mmPrimitive W) (mmIntegrand W t) t := by
  have hcont := continuous_mmIntegrand hW
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 t)) hcont.continuousAt

private lemma contDiff_mmPrimitive {W : ℝ → ℝ} (hW : IsStoredEnergy W) :
    ContDiff ℝ 1 (mmPrimitive W) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_mmPrimitive hW t).differentiableAt, ?_⟩
  have hderiv : deriv (mmPrimitive W) = mmIntegrand W :=
    funext fun t ↦ (hasDerivAt_mmPrimitive hW t).deriv
  rw [hderiv]
  exact continuous_mmIntegrand hW

@[simp]
private lemma mmPrimitive_zero (W : ℝ → ℝ) : mmPrimitive W 0 = 0 :=
  intervalIntegral.integral_same

private lemma mmPrimitive_one (W : ℝ → ℝ) : mmPrimitive W 1 = surfaceEnergyConst W := by
  rw [mmPrimitive, surfaceEnergyConst_def]
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [uIcc_of_le zero_le_one] at hτ
  rw [mmIntegrand, max_eq_left hτ.1]

private lemma strictMonoOn_mmPrimitive {W : ℝ → ℝ} (hW : IsStoredEnergy W) :
    StrictMonoOn (mmPrimitive W) (Ici 0) := by
  intro a ha b hb hab
  have hsub : mmPrimitive W b - mmPrimitive W a = ∫ τ in a..b, mmIntegrand W τ := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      ((continuous_mmIntegrand hW).intervalIntegrable (μ := volume) 0 a)
      ((continuous_mmIntegrand hW).intervalIntegrable (μ := volume) a b)
    dsimp [mmPrimitive]
    linarith
  refine sub_pos.mp ?_
  rw [hsub]
  have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith [hab], by linarith [hab]⟩
  obtain ⟨c, hcI, hc1⟩ : ∃ c ∈ Ioo a b, c ≠ 1 := by
    by_cases h1 : (a + b) / 2 = 1
    · refine ⟨(a + (a + b) / 2) / 2, ⟨by linarith [hab], by linarith [hab]⟩, by linarith [hab]⟩
    · exact ⟨(a + b) / 2, hmid, h1⟩
  refine intervalIntegral.integral_pos hab (continuous_mmIntegrand hW).continuousOn
    (fun τ _ ↦ mmIntegrand_nonneg W τ)
    ⟨c, Ioo_subset_Icc_self hcI, mmIntegrand_pos hW (lt_of_le_of_lt ha hcI.1) hc1⟩

private lemma tendsto_mmPrimitive_atTop {W : ℝ → ℝ} (hW : IsStoredEnergy W)
    {C M : ℝ} (hC : 0 < C) (hM : 1 < M)
    (hgrowth : ∀ H, M ≤ H → C * H ^ 2 ≤ inverseStoredEnergy W H) :
    Tendsto (mmPrimitive W) atTop atTop := by
  have hM0 : 0 ≤ M := zero_le_one.trans hM.le
  have hlow : ∀ t : ℝ, M ≤ t →
      mmPrimitive W M + (Real.sqrt (2 * C) / 2) * (t ^ 2 - M ^ 2) ≤ mmPrimitive W t := by
    intro t ht
    have hsplit : mmPrimitive W t = mmPrimitive W M + ∫ τ in M..t, mmIntegrand W τ := by
      rw [mmPrimitive, mmPrimitive,
        ← intervalIntegral.integral_add_adjacent_intervals
          ((continuous_mmIntegrand hW).intervalIntegrable (μ := volume) 0 M)
          ((continuous_mmIntegrand hW).intervalIntegrable (μ := volume) M t)]
    rw [hsplit]
    refine add_le_add_right ?_ (mmPrimitive W M)
    have hmono := intervalIntegral.integral_mono_on ht
      ((by fun_prop : Continuous fun τ : ℝ ↦ Real.sqrt (2 * C) * τ).intervalIntegrable
        (μ := volume) M t)
      ((continuous_mmIntegrand hW).intervalIntegrable (μ := volume) M t)
      (fun τ hτ ↦ ?_)
    · have hid : ∫ τ in M..t, τ = (t ^ 2 - M ^ 2) / 2 := by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun τ : ℝ ↦ τ ^ 2 / 2) (f' := fun τ : ℝ ↦ τ)
          (fun x _ ↦ by
            convert (((hasDerivAt_id x).mul (hasDerivAt_id x)).div_const (2 : ℝ)) using 1
            · ext y; simp [sq]
            · simp)
          (continuous_id.intervalIntegrable (μ := volume) M t)
        linarith
      have hint_lin : ∫ τ in M..t, Real.sqrt (2 * C) * τ =
          (Real.sqrt (2 * C) / 2) * (t ^ 2 - M ^ 2) := by
        rw [intervalIntegral.integral_const_mul, hid]
        ring
      rwa [hint_lin] at hmono
    · have hτ0 : 0 ≤ τ := hM0.trans hτ.1
      rw [mmIntegrand, max_eq_left hτ0]
      have hsq : Real.sqrt (2 * C) * τ = Real.sqrt (2 * (C * τ ^ 2)) := by
        calc
          Real.sqrt (2 * C) * τ = Real.sqrt (2 * C) * Real.sqrt (τ ^ 2) := by
            rw [Real.sqrt_sq hτ0]
          _ = Real.sqrt ((2 * C) * τ ^ 2) := (Real.sqrt_mul (by positivity) _).symm
          _ = Real.sqrt (2 * (C * τ ^ 2)) := by ring_nf
      rw [hsq]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hgrowth τ hτ.1) two_pos.le)
  have hquad : Tendsto (fun t : ℝ ↦ mmPrimitive W M + (Real.sqrt (2 * C) / 2) * (t ^ 2 - M ^ 2))
      atTop atTop := by
    have hsq : Tendsto (fun t : ℝ ↦ t ^ 2) atTop atTop :=
      tendsto_pow_atTop (by decide : 2 ≠ 0)
    have hsub : Tendsto (fun t : ℝ ↦ t ^ 2 - M ^ 2) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-M ^ 2) hsq
    have hmul : Tendsto (fun t : ℝ ↦ (Real.sqrt (2 * C) / 2) * (t ^ 2 - M ^ 2)) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) hsub
    exact tendsto_atTop_add_const_left atTop (mmPrimitive W M) hmul
  exact tendsto_atTop_mono' atTop (eventually_ge_atTop M |>.mono hlow) hquad

/-- Modica--Mortola chain-rule variation bound on `[0, λ]` for any `u ∈ H¹(0, λ)` with `u ≥ 0` a.e.,
`ε > 0`, and integrable Modica--Mortola density. -/
private lemma mmPrimitive_variation_le {W : ℝ → ℝ} (hW : IsStoredEnergy W) {eps lam : ℝ}
    (heps : 0 < eps) (hlam : 0 < lam) (u : H1Interval lam)
    (hu_nonneg : ∀ᵐ y ∂volume.restrict (Ioo 0 lam), 0 ≤ TauCeti.W1p.value u y)
    (hg_int : IntegrableOn
      (fun r ↦ (eps / 2) * (TauCeti.W1p.gradient u r) ^ 2 +
        (1 / eps) * inverseStoredEnergy W (TauCeti.W1p.value u r))
      (Ioo 0 lam) volume) :
    let uRep : ℝ → ℝ := fun t ↦
      TauCeti.W1p.intervalRepresentativeL hlam u (projIcc 0 lam hlam.le t)
    (∀ t : ℝ, 0 ≤ uRep t) ∧
    (∀ s t : ℝ, s ∈ Icc 0 lam → t ∈ Icc 0 lam → s ≤ t →
      |mmPrimitive W (uRep t) - mmPrimitive W (uRep s)| ≤
        ∫ r in Ioo 0 lam,
          ((eps / 2) * (TauCeti.W1p.gradient u r) ^ 2 +
            (1 / eps) * inverseStoredEnergy W (TauCeti.W1p.value u r))) ∧
    eVariationOn (fun t ↦ mmPrimitive W (uRep t)) (Icc 0 lam) ≤
      ∫⁻ r in Ioo 0 lam, ENNReal.ofReal
        ((eps / 2) * (TauCeti.W1p.gradient u r) ^ 2 +
          (1 / eps) * inverseStoredEnergy W (TauCeti.W1p.value u r)) := by
  intro uRep
  have hrep_nonneg_Icc : ∀ x : Icc 0 lam, 0 ≤ TauCeti.W1p.intervalRepresentativeL hlam u x := by
    have hae : (fun _ : ℝ ↦ (0 : ℝ)) ≤ᵐ[volume.restrict (Ioo 0 lam)] uRep := by
      filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hlam u, hu_nonneg]
        with t ht h0
      dsimp [uRep]
      rwa [← ht]
    have hcont : Continuous uRep :=
      (TauCeti.W1p.intervalRepresentativeL hlam u).continuous.comp continuous_projIcc
    have hnonneg_all : ∀ t ∈ Icc 0 lam, 0 ≤ uRep t := by
      intro t ht
      by_contra hlt
      push Not at hlt
      have hopen : IsOpen ({r : ℝ | uRep r < 0} ∩ Ioo 0 lam) :=
        (isOpen_lt hcont continuous_const).inter isOpen_Ioo
      have hne : ({r : ℝ | uRep r < 0} ∩ Ioo 0 lam).Nonempty := by
        obtain ⟨δ, hδ, hball⟩ :=
          Metric.mem_nhds_iff.mp ((isOpen_lt hcont continuous_const).mem_nhds hlt)
        have ht_cl : t ∈ closure (Ioo 0 lam) := by
          rw [closure_Ioo hlam.ne]
          exact ht
        obtain ⟨r₀, hr₀I, hr₀d⟩ := Metric.mem_closure_iff.mp ht_cl δ hδ
        exact ⟨r₀, hball (by simpa [Metric.mem_ball, dist_comm] using hr₀d), hr₀I⟩
      have hpos_vol : 0 < volume.restrict (Ioo 0 lam) ({r : ℝ | uRep r < 0} ∩ Ioo 0 lam) := by
        rw [Measure.restrict_apply hopen.measurableSet, Set.inter_assoc, Set.inter_self]
        exact hopen.measure_pos volume hne
      have hzero_vol : volume.restrict (Ioo 0 lam) ({r : ℝ | uRep r < 0} ∩ Ioo 0 lam) = 0 :=
        measure_mono_null (fun _ hr ↦ not_le.mpr (Set.mem_ofPred_eq.mp hr.1)) hae
      exact hpos_vol.ne' hzero_vol
    intro x
    simpa only [uRep, projIcc_of_mem hlam.le x.property] using hnonneg_all x.1 x.2
  have huRep_nonneg : ∀ t : ℝ, 0 ≤ uRep t := fun t ↦
    hrep_nonneg_Icc (projIcc 0 lam hlam.le t)
  have hAC : AbsolutelyContinuousOnInterval uRep 0 lam :=
    TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hlam u
  have hderiv : ∀ᵐ r, r ∈ uIoc 0 lam → HasDerivAt uRep (TauCeti.W1p.gradient u r) r :=
    TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL hlam u
  have hftc_sub : ∀ s t : ℝ, s ∈ Icc 0 lam → t ∈ Icc 0 lam → s ≤ t →
      mmPrimitive W (uRep t) - mmPrimitive W (uRep s) =
        ∫ r in s..t, mmIntegrand W (uRep r) * TauCeti.W1p.gradient u r := by
    intro s t hs ht hst
    have hsub_uIcc : uIcc s t ⊆ uIcc 0 lam := by
      rw [uIcc_of_le hst, uIcc_of_le hlam.le]
      exact Icc_subset_Icc hs.1 ht.2
    have hAC_st : AbsolutelyContinuousOnInterval uRep s t := hAC.mono hsub_uIcc
    have hderiv_st : ∀ᵐ r, r ∈ uIoc s t → HasDerivAt uRep (TauCeti.W1p.gradient u r) r := by
      filter_upwards [hderiv] with r hr hr_mem
      have hr0 : r ∈ uIoc 0 lam := by
        rw [uIoc_of_le hst] at hr_mem
        rw [uIoc_of_le hlam.le]
        exact ⟨lt_of_le_of_lt hs.1 hr_mem.1, hr_mem.2.trans ht.2⟩
      exact hr hr0
    have hchain := hAC_st.integral_fderiv_apply_eq_sub hderiv_st (contDiff_mmPrimitive hW)
    refine hchain.symm.trans (intervalIntegral.integral_congr fun r _ ↦ ?_)
    have hd : fderiv ℝ (mmPrimitive W) (uRep r) (TauCeti.W1p.gradient u r) =
        mmIntegrand W (uRep r) * TauCeti.W1p.gradient u r := by
      rw [(hasDerivAt_mmPrimitive hW (uRep r)).hasFDerivAt.fderiv]
      simp [mul_comm]
    exact hd
  let g : ℝ → ℝ := fun r ↦
    (eps / 2) * (TauCeti.W1p.gradient u r) ^ 2 +
      (1 / eps) * inverseStoredEnergy W (TauCeti.W1p.value u r)
  have hg_nonneg : ∀ r : ℝ, 0 ≤ g r := fun r ↦ by
    have h1 : 0 ≤ (eps / 2) * (TauCeti.W1p.gradient u r) ^ 2 := by positivity
    have h2 : 0 ≤ (1 / eps) * inverseStoredEnergy W (TauCeti.W1p.value u r) :=
      mul_nonneg (by positivity) (inverseStoredEnergy_nonneg hW _)
    exact add_nonneg h1 h2
  have hpointwise_ae : ∀ᵐ r ∂volume.restrict (Ioo 0 lam),
      |mmIntegrand W (uRep r) * TauCeti.W1p.gradient u r| ≤ g r := by
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hlam u, hu_nonneg]
      with r hr h0
    have huRep_eq : uRep r = TauCeti.W1p.value u r := hr.symm
    rw [abs_mul, abs_of_nonneg (mmIntegrand_nonneg W _), mmIntegrand, huRep_eq, max_eq_left h0]
    have hsq_nonneg : 0 ≤ 2 * inverseStoredEnergy W (TauCeti.W1p.value u r) :=
      mul_nonneg two_pos.le (inverseStoredEnergy_nonneg hW _)
    have hamgm : 0 ≤ (Real.sqrt (eps / 2) * |TauCeti.W1p.gradient u r| -
        Real.sqrt (1 / eps) * Real.sqrt (inverseStoredEnergy W (TauCeti.W1p.value u r))) ^ 2 :=
      sq_nonneg _
    have hsqrt_prod :
        Real.sqrt (2 * inverseStoredEnergy W (TauCeti.W1p.value u r)) * |TauCeti.W1p.gradient u r| =
          2 * (Real.sqrt (eps / 2) * |TauCeti.W1p.gradient u r|) *
            (Real.sqrt (1 / eps) * Real.sqrt (inverseStoredEnergy W (TauCeti.W1p.value u r))) := by
      have h2_const : Real.sqrt 2 = 2 * Real.sqrt (eps / 2) * Real.sqrt (1 / eps) := by
        rw [mul_assoc, ← Real.sqrt_mul (by positivity : 0 ≤ eps / 2)]
        have heps_eq : (eps / 2) * (1 / eps) = 2⁻¹ := by field_simp [heps.ne']
        rw [heps_eq]
        calc
          Real.sqrt 2 = Real.sqrt ((2 * Real.sqrt (2⁻¹)) ^ 2) := by
            congr 1; rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
          _ = 2 * Real.sqrt (2⁻¹) := Real.sqrt_sq (by positivity)
      rw [Real.sqrt_mul two_pos.le (inverseStoredEnergy W (TauCeti.W1p.value u r)), h2_const]
      ring
    have hsq1 : (Real.sqrt (eps / 2) * |TauCeti.W1p.gradient u r|) ^ 2 =
        (eps / 2) * (TauCeti.W1p.gradient u r) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), sq_abs]
    have hsq2 :
        (Real.sqrt (1 / eps) * Real.sqrt (inverseStoredEnergy W (TauCeti.W1p.value u r))) ^ 2 =
          (1 / eps) * inverseStoredEnergy W (TauCeti.W1p.value u r) := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (inverseStoredEnergy_nonneg hW _)]
    dsimp [g]
    nlinarith
  have hseg_bound : ∀ s t : ℝ, s ∈ Icc 0 lam → t ∈ Icc 0 lam → s ≤ t →
      ENNReal.ofReal |mmPrimitive W (uRep t) - mmPrimitive W (uRep s)| ≤
        ∫⁻ r in Ioc s t, ENNReal.ofReal (g r) := by
    intro s t hs ht hst
    have hsub_uIcc : uIcc s t ⊆ uIcc 0 lam := by
      rw [uIcc_of_le hst, uIcc_of_le hlam.le]
      exact Icc_subset_Icc hs.1 ht.2
    have hAC_st : AbsolutelyContinuousOnInterval uRep s t := hAC.mono hsub_uIcc
    have hderiv_st : ∀ᵐ r, r ∈ uIoc s t → HasDerivAt uRep (TauCeti.W1p.gradient u r) r := by
      filter_upwards [hderiv] with r hr hr_mem
      have hr0 : r ∈ uIoc 0 lam := by
        rw [uIoc_of_le hst] at hr_mem
        rw [uIoc_of_le hlam.le]
        exact ⟨lt_of_le_of_lt hs.1 hr_mem.1, hr_mem.2.trans ht.2⟩
      exact hr hr0
    have hint_st : IntervalIntegrable (fun r ↦ mmIntegrand W (uRep r) * TauCeti.W1p.gradient u r)
        volume s t := by
      refine (hAC_st.intervalIntegrable_of_ae_hasDerivAt hderiv_st).continuousOn_mul ?_
      exact ((continuous_mmIntegrand hW).comp
        ((TauCeti.W1p.intervalRepresentativeL hlam u).continuous.comp
          continuous_projIcc)).continuousOn
    have hint_abs : IntegrableOn (fun r ↦ |mmIntegrand W (uRep r) * TauCeti.W1p.gradient u r|)
        (Ioc s t) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mp hint_st.norm
    rw [hftc_sub s t hs ht hst, intervalIntegral.integral_of_le hst]
    have hsub_Ioo : Ioc s t ⊆ Icc 0 lam := fun r hr ↦
      ⟨hs.1.trans hr.1.le, hr.2.trans ht.2⟩
    have hpointwise_Ioc : ∀ᵐ r ∂volume.restrict (Ioc s t),
        |mmIntegrand W (uRep r) * TauCeti.W1p.gradient u r| ≤ g r := by
      have hae_Icc : ∀ᵐ r ∂volume.restrict (Icc 0 lam),
          |mmIntegrand W (uRep r) * TauCeti.W1p.gradient u r| ≤ g r := by
        rwa [← restrict_Ioo_eq_restrict_Icc]
      exact ae_restrict_of_ae_restrict_of_subset hsub_Ioo hae_Icc
    calc
      ENNReal.ofReal |∫ r in Ioc s t, mmIntegrand W (uRep r) * TauCeti.W1p.gradient u r|
          ≤ ENNReal.ofReal (∫ r in Ioc s t, |mmIntegrand W (uRep r) * TauCeti.W1p.gradient u r|) :=
            ENNReal.ofReal_le_ofReal (abs_integral_le_integral_abs)
      _ = ∫⁻ r in Ioc s t, ENNReal.ofReal |mmIntegrand W (uRep r) * TauCeti.W1p.gradient u r| :=
            ofReal_integral_eq_lintegral_ofReal hint_abs (Eventually.of_forall fun _ ↦ abs_nonneg _)
      _ ≤ ∫⁻ r in Ioc s t, ENNReal.ofReal (g r) :=
            lintegral_mono_ae (hpointwise_Ioc.mono fun r hr ↦ ENNReal.ofReal_le_ofReal hr)
  refine ⟨huRep_nonneg, ?_, ?_⟩
  · intro s t hs ht hst
    have hsub_Ioo : Ioc s t ⊆ Icc 0 lam := fun r hr ↦ ⟨hs.1.trans hr.1.le, hr.2.trans ht.2⟩
    have hmono_lint : (∫⁻ r in Ioc s t, ENNReal.ofReal (g r)) ≤
        ∫⁻ r in Ioo 0 lam, ENNReal.ofReal (g r) := by
      rw [restrict_Ioo_eq_restrict_Icc]
      exact lintegral_mono_set hsub_Ioo
    have hle_lint := (hseg_bound s t hs ht hst).trans hmono_lint
    rw [← ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall hg_nonneg)] at hle_lint
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hg_nonneg)).mp hle_lint
  · refine iSup_le fun ⟨n, x, hxmono, hxmem⟩ ↦ ?_
    have hdisj : (Finset.range n : Set ℕ).PairwiseDisjoint
        (fun i ↦ Ioc (x i) (x (i + 1))) := by
      intro i _ j _ hij
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · refine Set.disjoint_left.2 fun r hri hrj ↦ ?_
        have hmid : x (i + 1) ≤ x j := hxmono (Nat.succ_le_of_lt hlt)
        linarith [hri.2, hrj.1]
      · refine Set.disjoint_left.2 fun r hri hrj ↦ ?_
        have hmid : x (j + 1) ≤ x i := hxmono (Nat.succ_le_of_lt hgt)
        linarith [hrj.2, hri.1]
    have hsub : ∀ i ∈ Finset.range n, Ioc (x i) (x (i + 1)) ⊆ Icc 0 lam := fun i _ r hr ↦
      ⟨(hxmem i).1.trans hr.1.le, hr.2.trans (hxmem (i + 1)).2⟩
    calc
      ∑ i ∈ Finset.range n,
          edist (mmPrimitive W (uRep (x (i + 1)))) (mmPrimitive W (uRep (x i)))
          = ∑ i ∈ Finset.range n,
            ENNReal.ofReal |mmPrimitive W (uRep (x (i + 1))) - mmPrimitive W (uRep (x i))| := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [edist_dist, Real.dist_eq]
      _ ≤ ∑ i ∈ Finset.range n, ∫⁻ r in Ioc (x i) (x (i + 1)), ENNReal.ofReal (g r) :=
            Finset.sum_le_sum fun i _ ↦
              hseg_bound (x i) (x (i + 1)) (hxmem i) (hxmem (i + 1)) (hxmono (Nat.le_succ i))
      _ = ∫⁻ r in ⋃ i ∈ Finset.range n, Ioc (x i) (x (i + 1)), ENNReal.ofReal (g r) :=
            (lintegral_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ioc)
              (fun r ↦ ENNReal.ofReal (g r))).symm
      _ ≤ ∫⁻ r in Ioo 0 lam, ENNReal.ofReal (g r) := by
            rw [restrict_Ioo_eq_restrict_Icc]
            exact lintegral_mono_set fun r hr ↦ by
              obtain ⟨i, hi, hri⟩ := mem_iUnion₂.mp hr
              exact hsub i hi hri

/-! ### Bounded-Variation `{0, 1}`-Valued Step Function Characterization -/

/-- A function `w : ℝ → ℝ` on `(a, b)` (`a < b`) taking values in `{0, 1}` with at most `k`
alternations admits a strictly increasing partition `a = t₀ < t₁ < ⋯ < tₘ = b` on whose open cells
`w` is constant with values `c i ∈ {0, 1}`. -/
private lemma exists_raw_step_partition :
    ∀ (k : ℕ) {a b : ℝ}, a < b → ∀ {N : Set ℝ},
      (∀ u v : ℝ, u < v → (Ioo u v \ N).Nonempty) → ∀ {w : ℝ → ℝ},
      (∀ x ∈ Ioo a b \ N, w x = 0 ∨ w x = 1) →
      (¬∃ p : Fin (k + 2) → ℝ, StrictMono p ∧ (∀ j, p j ∈ Ioo a b \ N) ∧
        ∀ j : Fin (k + 1), w (p j.castSucc) ≠ w (p j.succ)) →
    ∃ (m : ℕ) (t : Fin (m + 1) → ℝ) (c : Fin m → ℝ),
      0 < m ∧ StrictMono t ∧ t 0 = a ∧ t (Fin.last m) = b ∧
      (∀ i : Fin m, c i = 0 ∨ c i = 1) ∧
      ∀ i : Fin m, ∀ x ∈ Ioo (t i.castSucc) (t i.succ) \ N, w x = c i
  | 0, a, b, hab, N, hdense, w, hw01, hno => by
    have hconst : ∀ x ∈ Ioo a b \ N, ∀ y ∈ Ioo a b \ N, w x = w y := by
      intro x hx y hy
      by_contra hne
      rcases lt_trichotomy x y with hxy | rfl | hyx
      · refine hno ⟨![x, y], ?_, ?_, ?_⟩
        · intro i j hij
          fin_cases i <;> fin_cases j <;>
            simp only [Nat.reduceAdd, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
              Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
              Fin.lt_def, Fin.val_zero, Fin.val_one, lt_self_iff_false, Nat.not_lt_zero] at hij ⊢
          exact hxy
        · intro j; fin_cases j <;> assumption
        · intro j; fin_cases j; exact hne
      · exact hne rfl
      · refine hno ⟨![y, x], ?_, ?_, ?_⟩
        · intro i j hij
          fin_cases i <;> fin_cases j <;>
            simp only [Nat.reduceAdd, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
              Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
              Fin.lt_def, Fin.val_zero, Fin.val_one, lt_self_iff_false, Nat.not_lt_zero] at hij ⊢
          exact hyx
        · intro j; fin_cases j <;> assumption
        · intro j; fin_cases j; exact Ne.symm hne
    obtain ⟨mid, hmid⟩ := hdense a b hab
    refine ⟨1, ![a, b], ![w mid], zero_lt_one, ?_, rfl, rfl,
      fun i ↦ by fin_cases i; exact hw01 mid hmid,
      fun i x hx ↦ by fin_cases i; exact hconst x hx mid hmid⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp only [Nat.reduceAdd, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
        Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.lt_def, Fin.val_zero, Fin.val_one, lt_self_iff_false, Nat.not_lt_zero] at hij ⊢
    exact hab
  | k + 1, a, b, hab, N, hdense, w, hw01, hno => by
    by_cases hconst : ∀ x ∈ Ioo a b \ N, ∀ y ∈ Ioo a b \ N, w x = w y
    · obtain ⟨m, t, c, hm0, ht, hta, htb, hc01, hcell⟩ :=
        exists_raw_step_partition 0 hab hdense hw01 fun ⟨p, hp_mono, hp_mem, hp_ne⟩ ↦
          hp_ne 0 (hconst (p 0) (hp_mem 0) (p 1) (hp_mem 1))
      exact ⟨m, t, c, hm0, ht, hta, htb, hc01, hcell⟩
    · have hex_init : ∃ s₀ ∈ Ioo a b, ∃ c₀ : ℝ, (c₀ = 0 ∨ c₀ = 1) ∧
          ∀ x ∈ Ioo a s₀ \ N, w x = c₀ := by
        by_contra hno_init
        have hex_next : ∀ r ∈ Ioo a b \ N, ∀ val : ℝ,
            ∃ r' ∈ Ioo a r \ N, w r' ≠ val := by
          intro r hr val
          by_contra hall
          push Not at hall
          obtain ⟨mid, hmid⟩ := hdense a r hr.1.1
          have hmid_ab : mid ∈ Ioo a b \ N := ⟨⟨hmid.1.1, hmid.1.2.trans hr.1.2⟩, hmid.2⟩
          have hval01 : val = 0 ∨ val = 1 := by
            rw [← hall mid hmid]
            exact hw01 mid hmid_ab
          exact hno_init ⟨r, hr.1, val, hval01, hall⟩
        obtain ⟨mid, hmid⟩ := hdense a b hab
        let step : { r : ℝ // r ∈ Ioo a b \ N } → { r : ℝ // r ∈ Ioo a b \ N } := fun r ↦
          let h := hex_next r.1 r.2 (w r.1)
          ⟨h.choose, ⟨⟨h.choose_spec.1.1.1, h.choose_spec.1.1.2.trans r.2.1.2⟩,
            h.choose_spec.1.2⟩⟩
        let q : ℕ → { r : ℝ // r ∈ Ioo a b \ N } := Nat.rec ⟨mid, hmid⟩ (fun _ cur ↦ step cur)
        have hq_anti : StrictAnti (fun n ↦ (q n).1) := by
          refine strictAnti_nat_of_succ_lt fun n ↦ ?_
          dsimp [q, step]
          exact (hex_next (q n).1 (q n).2 (w (q n).1)).choose_spec.1.1.2
        have hq_ne : ∀ n, w (q (n + 1)).1 ≠ w (q n).1 := fun n ↦ by
          dsimp [q, step]
          exact (hex_next (q n).1 (q n).2 (w (q n).1)).choose_spec.2
        let p : Fin (k + 3) → ℝ := fun j ↦ (q (k + 2 - j.1)).1
        refine hno ⟨p, ?_, fun j ↦ (q (k + 2 - j.1)).2, fun j ↦ ?_⟩
        · intro i j hij
          have hij' : k + 2 - j.1 < k + 2 - i.1 := by
            have := Fin.lt_def.mp hij
            omega
          exact hq_anti hij'
        · have heq_idx : k + 2 - j.castSucc.1 = (k + 2 - j.succ.1) + 1 := by
            simp [Fin.castSucc, Fin.succ]
            omega
          change w (q (k + 2 - j.castSucc.1)).1 ≠ w (q (k + 2 - j.succ.1)).1
          rw [heq_idx]
          exact hq_ne (k + 2 - j.succ.1)
      obtain ⟨s₀, hs₀, c₀, hc₀01, hs₀_const⟩ := hex_init
      let S : Set ℝ := { s ∈ Ioo a b | ∀ x ∈ Ioo a s \ N, w x = c₀ }
      have hS_ne : S.Nonempty := ⟨s₀, hs₀, hs₀_const⟩
      have hS_bdd : BddAbove S := ⟨b, fun _ hs ↦ hs.1.2.le⟩
      set t₁ : ℝ := sSup S
      have ht₁_ge : s₀ ≤ t₁ := le_csSup hS_bdd ⟨hs₀, hs₀_const⟩
      have ht₁_le : t₁ ≤ b := csSup_le hS_ne fun _ hs ↦ hs.1.2.le
      have ht₁_left : ∀ x ∈ Ioo a t₁ \ N, w x = c₀ := by
        intro x hx
        obtain ⟨s, hs, hxs⟩ := (lt_csSup_iff hS_bdd hS_ne).mp hx.1.2
        exact hs.2 x ⟨⟨hx.1.1, hxs⟩, hx.2⟩
      have ht₁_lt_b : t₁ < b := by
        refine lt_of_le_of_ne ht₁_le fun ht₁_eq ↦ hconst fun x hx y hy ↦ ?_
        rw [ht₁_eq] at ht₁_left
        rw [ht₁_left x hx, ht₁_left y hy]
      have ht₁_mem : t₁ ∈ Ioo a b := ⟨hs₀.1.trans_le ht₁_ge, ht₁_lt_b⟩
      have hno_right : ¬∃ p : Fin (k + 2) → ℝ, StrictMono p ∧ (∀ j, p j ∈ Ioo t₁ b \ N) ∧
          ∀ j : Fin (k + 1), w (p j.castSucc) ≠ w (p j.succ) := by
        rintro ⟨p, hp_mono, hp_mem, hp_ne⟩
        by_cases hp0 : w (p 0) = c₀
        · have hex_z : ∃ z ∈ Ioo a (p 0) \ N, w z ≠ c₀ := by
            by_contra hall
            push Not at hall
            have hp0_mem : p 0 ∈ S :=
              ⟨⟨ht₁_mem.1.trans (hp_mem 0).1.1, (hp_mem 0).1.2⟩, hall⟩
            linarith [le_csSup hS_bdd hp0_mem, (hp_mem 0).1.1]
          obtain ⟨z, hz_mem, hz_ne⟩ := hex_z
          have hz_ge : t₁ ≤ z := by
            by_contra hlt
            push Not at hlt
            exact hz_ne (ht₁_left z ⟨⟨hz_mem.1.1, hlt⟩, hz_mem.2⟩)
          obtain ⟨y₀, hy₀⟩ := hdense a t₁ ht₁_mem.1
          have hy₀_lt_z : y₀ < z := hy₀.1.2.trans_le hz_ge
          let p' : Fin (k + 4) → ℝ := Fin.cons y₀ (Fin.cons z p)
          have hp'_mono : StrictMono p' := by
            intro i j hij
            cases i using Fin.cases with
            | zero =>
              cases j using Fin.cases with
              | zero => exact absurd hij (lt_irrefl _)
              | succ j' =>
                cases j' using Fin.cases with
                | zero => exact hy₀_lt_z
                | succ j'' =>
                  exact hy₀_lt_z.trans
                    (lt_of_lt_of_le hz_mem.1.2 (hp_mono.monotone (Fin.zero_le j'')))
            | succ i' =>
              cases j using Fin.cases with
              | zero => exact absurd hij (Fin.not_lt_zero _)
              | succ j' =>
                have hij' : i' < j' := Fin.succ_lt_succ_iff.mp hij
                cases i' using Fin.cases with
                | zero =>
                  cases j' using Fin.cases with
                  | zero => exact absurd hij' (lt_irrefl _)
                  | succ j'' =>
                    exact lt_of_lt_of_le hz_mem.1.2 (hp_mono.monotone (Fin.zero_le j''))
                | succ i'' =>
                  cases j' using Fin.cases with
                  | zero => exact absurd hij' (Fin.not_lt_zero _)
                  | succ j'' => exact hp_mono (Fin.succ_lt_succ_iff.mp hij')
          have hp'_mem : ∀ j : Fin (k + 4), p' j ∈ Ioo a b \ N := by
            intro j
            cases j using Fin.cases with
            | zero => exact ⟨⟨hy₀.1.1, hy₀.1.2.trans ht₁_lt_b⟩, hy₀.2⟩
            | succ j' =>
              cases j' using Fin.cases with
              | zero => exact ⟨⟨hz_mem.1.1, hz_mem.1.2.trans (hp_mem 0).1.2⟩, hz_mem.2⟩
              | succ j'' =>
                exact ⟨⟨ht₁_mem.1.trans (hp_mem j'').1.1, (hp_mem j'').1.2⟩, (hp_mem j'').2⟩
          have hp'_ne : ∀ j : Fin (k + 3), w (p' j.castSucc) ≠ w (p' j.succ) := by
            intro j
            cases j using Fin.cases with
            | zero =>
              change w y₀ ≠ w z
              rw [ht₁_left y₀ hy₀]
              exact Ne.symm hz_ne
            | succ j' =>
              cases j' using Fin.cases with
              | zero =>
                change w z ≠ w (p 0)
                rw [hp0]
                exact hz_ne
              | succ j'' =>
                exact hp_ne j''
          exact hno ⟨fun j : Fin (k + 1 + 2) ↦ p' j.castSucc,
            fun _ _ h ↦ hp'_mono (Fin.castSucc_lt_castSucc_iff.mpr h),
            fun j ↦ hp'_mem j.castSucc, fun j ↦ hp'_ne j.castSucc⟩
        · obtain ⟨y₀, hy₀⟩ := hdense a t₁ ht₁_mem.1
          let p' : Fin (k + 1 + 2) → ℝ := Fin.cons y₀ p
          refine hno ⟨p', ?_, ?_, ?_⟩
          · intro i j hij
            cases i using Fin.cases with
            | zero =>
              cases j using Fin.cases with
              | zero => exact absurd hij (lt_irrefl _)
              | succ j' => exact hy₀.1.2.trans (hp_mem j').1.1
            | succ i' =>
              cases j using Fin.cases with
              | zero => exact absurd hij (Fin.not_lt_zero _)
              | succ j' => exact hp_mono (Fin.succ_lt_succ_iff.mp hij)
          · intro j
            cases j using Fin.cases with
            | zero => exact ⟨⟨hy₀.1.1, hy₀.1.2.trans ht₁_lt_b⟩, hy₀.2⟩
            | succ j' =>
              exact ⟨⟨ht₁_mem.1.trans (hp_mem j').1.1, (hp_mem j').1.2⟩, (hp_mem j').2⟩
          · intro j
            cases j using Fin.cases with
            | zero =>
              change w y₀ ≠ w (p 0)
              rw [ht₁_left y₀ hy₀]
              exact Ne.symm hp0
            | succ j' => exact hp_ne j'
      obtain ⟨mR, tR, cR, hmR0, htR, htR0, htRb, hcR01, hcellR⟩ :=
        exists_raw_step_partition k ht₁_lt_b hdense
          (fun x hx ↦ hw01 x ⟨⟨ht₁_mem.1.trans hx.1.1, hx.1.2⟩, hx.2⟩) hno_right
      refine ⟨mR + 1, Fin.cons a tR, Fin.cons c₀ cR, Nat.succ_pos mR, ?_, rfl, ?_, ?_, ?_⟩
      · intro i j hij
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => exact absurd hij (lt_irrefl _)
          | succ j' =>
            simp only [Fin.cons_zero, Fin.cons_succ]
            exact lt_of_lt_of_le ht₁_mem.1 (htR0 ▸ htR.monotone (Fin.zero_le j'))
        | succ i' =>
          cases j using Fin.cases with
          | zero => exact absurd hij (Fin.not_lt_zero _)
          | succ j' =>
            simp only [Fin.cons_succ]
            exact htR (Fin.succ_lt_succ_iff.mp hij)
      · have hlast : Fin.last (mR + 1) = (Fin.last mR).succ := rfl
        rw [hlast, Fin.cons_succ, htRb]
      · intro i
        cases i using Fin.cases with
        | zero => exact hc₀01
        | succ i' => exact hcR01 i'
      · intro i x hx
        cases i using Fin.cases with
        | zero =>
          change x ∈ Ioo a (tR 0) \ N at hx
          rw [htR0] at hx
          exact ht₁_left x hx
        | succ i' =>
          exact hcellR i' x hx

/-- Merge adjacent partition cells that share the same constant value (`c i = c (i + 1)`). -/
private lemma merge_adjacent_equal_cells :
    ∀ (m : ℕ) {a b : ℝ} {u : ℝ → ℝ} {t : Fin (m + 1) → ℝ} {c : Fin m → ℝ},
      0 < m → StrictMono t → t 0 = a → t (Fin.last m) = b →
      (∀ i : Fin m, c i = 0 ∨ c i = 1) →
      (∀ i : Fin m, u =ᵐ[volume.restrict (Ioo (t i.castSucc) (t i.succ))] fun _ ↦ c i) →
      ∃ (m' : ℕ) (t' : Fin (m' + 1) → ℝ) (c' : Fin m' → ℝ),
        0 < m' ∧ StrictMono t' ∧ t' 0 = a ∧ t' (Fin.last m') = b ∧
        (∀ i : Fin m', c' i = 0 ∨ c' i = 1) ∧
        (∀ i : Fin (m' - 1), c' ⟨i.1, by omega⟩ ≠ c' ⟨i.1 + 1, by omega⟩) ∧
        ∀ i : Fin m', u =ᵐ[volume.restrict (Ioo (t' i.castSucc) (t' i.succ))] fun _ ↦ c' i
  | 0, _, _, _, _, _, hm0, _, _, _, _, _ => absurd hm0 (lt_irrefl 0)
  | 1, a, b, u, t, c, _, ht, hta, htb, hc01, hu =>
    ⟨1, t, c, zero_lt_one, ht, hta, htb, hc01, fun i ↦ Fin.elim0 i, hu⟩
  | m' + 2, a, b, u, t, c, _, ht, hta, htb, hc01, hu => by
    by_cases halt : ∀ i : Fin (m' + 1), c ⟨i.1, by omega⟩ ≠ c ⟨i.1 + 1, by omega⟩
    · exact ⟨m' + 2, t, c, by omega, ht, hta, htb, hc01, halt, hu⟩
    · push Not at halt
      obtain ⟨idx, hidx_eq⟩ := halt
      let t₁ : Fin (m' + 2) → ℝ := fun j ↦
        if hj : j.1 ≤ idx.1 then t ⟨j.1, by omega⟩ else t ⟨j.1 + 1, by omega⟩
      let c₁ : Fin (m' + 1) → ℝ := fun i ↦
        if hi : i.1 ≤ idx.1 then c ⟨i.1, by omega⟩ else c ⟨i.1 + 1, by omega⟩
      have ht₁_mono : StrictMono t₁ := by
        intro i j hij
        have hij' : i.1 < j.1 := Fin.lt_def.mp hij
        dsimp [t₁]
        split_ifs with hi hj hj'
        · exact ht (Fin.mk_lt_mk.mpr hij')
        · exact ht (Fin.mk_lt_mk.mpr (by omega))
        · omega
        · exact ht (Fin.mk_lt_mk.mpr (by omega))
      have ht₁_0 : t₁ 0 = a := by
        have hle : (0 : Fin (m' + 2)).1 ≤ idx.1 := Nat.zero_le _
        simp only [t₁, hle, ↓reduceDIte]
        exact hta
      have ht₁_last : t₁ (Fin.last (m' + 1)) = b := by
        have hnot : ¬(Fin.last (m' + 1)).1 ≤ idx.1 := by dsimp [Fin.last]; omega
        simp only [t₁, hnot, ↓reduceDIte]
        exact htb
      have hc₁_01 : ∀ i : Fin (m' + 1), c₁ i = 0 ∨ c₁ i = 1 := by
        intro i; dsimp [c₁]; split_ifs <;> exact hc01 _
      have hu₁ : ∀ i : Fin (m' + 1),
          u =ᵐ[volume.restrict (Ioo (t₁ i.castSucc) (t₁ i.succ))] fun _ ↦ c₁ i := by
        intro i
        rcases lt_trichotomy i.1 idx.1 with hlt | heq | hgt
        · have hiL : i.1 ≤ idx.1 := hlt.le
          have hiR : i.1 + 1 ≤ idx.1 := by omega
          simp only [t₁, c₁, Fin.val_castSucc, Fin.val_succ, hiL, hiR, ↓reduceDIte]
          exact hu ⟨i.1, by omega⟩
        · have hiL : i.1 ≤ idx.1 := le_of_eq heq
          have hiR : ¬i.1 + 1 ≤ idx.1 := by omega
          simp only [t₁, c₁, Fin.val_castSucc, Fin.val_succ, hiL, hiR, ↓reduceDIte]
          let iL : Fin (m' + 2) := ⟨idx.1, by omega⟩
          let iR : Fin (m' + 2) := ⟨idx.1 + 1, by omega⟩
          have hL_eq : (⟨i.1, by omega⟩ : Fin (m' + 3)) = iL.castSucc := by
            ext; simp [Fin.castSucc, iL, heq]
          have hR_eq : (⟨i.1 + 1 + 1, by omega⟩ : Fin (m' + 3)) = iR.succ := by
            ext; simp [Fin.succ, iR, heq]
          have hc_eq : (⟨i.1, by omega⟩ : Fin (m' + 2)) = iL := by ext; exact heq
          rw [hL_eq, hR_eq, hc_eq]
          let mid : ℝ := t iL.succ
          have hmid_eq : mid = t iR.castSucc := rfl
          have huL := hu iL
          have huR := hu iR
          rw [← hidx_eq] at huR
          have hsplit : Ioo (t iL.castSucc) (t iR.succ) ⊆
              Ioo (t iL.castSucc) mid ∪ ({mid} ∪ Ioo mid (t iR.succ)) := by
            intro x hx
            rcases lt_trichotomy x mid with h1 | rfl | h2
            · exact Or.inl ⟨hx.1, h1⟩
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr ⟨h2, hx.2⟩)
          have hunion : u =ᵐ[volume.restrict
              (Ioo (t iL.castSucc) mid ∪ ({mid} ∪ Ioo mid (t iR.succ)))] fun _ ↦ c iL := by
            change ∀ᵐ x ∂volume.restrict
              (Ioo (t iL.castSucc) mid ∪ ({mid} ∪ Ioo mid (t iR.succ))), u x = c iL
            rw [ae_iff]
            have h1 : volume.restrict (Ioo (t iL.castSucc) mid) {x | ¬u x = c iL} = 0 :=
              ae_iff.mp huL
            have h2 : volume.restrict ({mid}) {x | ¬u x = c iL} = 0 := by simp
            have huR' : u =ᵐ[volume.restrict (Ioo mid (t iR.succ))] fun _ ↦ c iL := by
              rw [hmid_eq]; exact huR
            have h3 : volume.restrict (Ioo mid (t iR.succ)) {x | ¬u x = c iL} = 0 :=
              ae_iff.mp huR'
            have hsub2 : volume.restrict ({mid} ∪ Ioo mid (t iR.succ)) {x | ¬u x = c iL} = 0 := by
              refine le_antisymm ((Measure.restrict_union_le _ _ _).trans ?_) bot_le
              rw [FunLike.coe_add, Pi.add_apply, h2, h3, add_zero]
            refine le_antisymm ((Measure.restrict_union_le _ _ _).trans ?_) bot_le
            rw [FunLike.coe_add, Pi.add_apply, h1, hsub2, add_zero]
          exact ae_restrict_of_ae_restrict_of_subset hsplit hunion
        · have hiL : ¬i.1 ≤ idx.1 := not_le.mpr hgt
          have hiR : ¬i.1 + 1 ≤ idx.1 := by omega
          simp only [t₁, c₁, Fin.val_castSucc, Fin.val_succ, hiL, hiR, ↓reduceDIte]
          exact hu ⟨i.1 + 1, by omega⟩
      exact merge_adjacent_equal_cells (m' + 1) (Nat.succ_pos m') ht₁_mono ht₁_0 ht₁_last
        hc₁_01 hu₁

/-- Any `{0, 1}`-valued function `H` on `(0, λ)` whose Modica--Mortola image `Φ ∘ H` agrees a.e.
with a function `v` of total variation `≤ K` on `[0, λ]` belongs to `PC(0, λ)` and satisfies
`C_{W*} * #D(H) ≤ K`. -/
private lemma bv_zero_one_step_and_energy_bound {W : ℝ → ℝ} (hW : IsStoredEnergy W)
    {lam K : ℝ} (hlam : 0 < lam) (hK : 0 ≤ K) {v : ℝ → ℝ}
    (hv_var : eVariationOn v (Icc 0 lam) ≤ ENNReal.ofReal K)
    {H : ℝ → ℝ} (hH01 : ∀ᵐ y ∂volume.restrict (Ioo 0 lam), H y = 0 ∨ H y = 1)
    (hvH : v =ᵐ[volume.restrict (Ioo 0 lam)] fun y ↦ mmPrimitive W (H y)) :
    IsPiecewiseConstantOnInterval lam H ∧
      surfaceEnergyConst W * (jumpCount lam H : ℝ) ≤ K := by
  have hCW_pos : 0 < surfaceEnergyConst W := surfaceEnergyConst_pos hW
  let N : Set ℝ := { y ∈ Ioo 0 lam | ¬(v y = 0 ∨ v y = surfaceEnergyConst W) }
  have hN_zero : volume N = 0 := by
    have hae_v : ∀ᵐ y ∂volume.restrict (Ioo 0 lam),
        v y = 0 ∨ v y = surfaceEnergyConst W := by
      filter_upwards [hH01, hvH] with y hy01 hyv
      rcases hy01 with h0 | h1
      · exact Or.inl (by rw [hyv, h0, mmPrimitive_zero])
      · exact Or.inr (by rw [hyv, h1, mmPrimitive_one])
    rw [ae_restrict_iff' measurableSet_Ioo] at hae_v
    rw [ae_iff] at hae_v
    convert hae_v using 2
    ext y
    simp only [N, Set.mem_ofPred_eq, not_imp]
  have hdense : ∀ u v' : ℝ, u < v' → (Ioo u v' \ N).Nonempty := by
    intro u v' huv
    by_contra hall
    rw [Set.not_nonempty_iff_eq_empty] at hall
    have hsub : Ioo u v' ⊆ N := Set.sdiff_eq_empty.mp hall
    have hvol0 : volume (Ioo u v') = 0 := measure_mono_null hsub hN_zero
    rw [Real.volume_Ioo] at hvol0
    have hpos : 0 < v' - u := sub_pos.mpr huv
    simp [ENNReal.ofReal_eq_zero, not_le.mpr hpos] at hvol0
  let w : ℝ → ℝ := fun y ↦ if surfaceEnergyConst W / 2 ≤ v y then 1 else 0
  have hw01 : ∀ y ∈ Ioo 0 lam \ N, w y = 0 ∨ w y = 1 := by
    intro y _; dsimp [w]; split_ifs <;> simp
  have hwH : H =ᵐ[volume.restrict (Ioo 0 lam)] w := by
    filter_upwards [hH01, hvH] with y hy01 hyv
    rcases hy01 with h0 | h1
    · have hv0 : v y = 0 := by rw [hyv, h0, mmPrimitive_zero]
      have hnot : ¬surfaceEnergyConst W / 2 ≤ v y := by rw [hv0]; linarith [hCW_pos]
      change H y = if surfaceEnergyConst W / 2 ≤ v y then 1 else 0
      rw [h0]; split_ifs; rfl
    · have hv1 : v y = surfaceEnergyConst W := by rw [hyv, h1, mmPrimitive_one]
      have hle : surfaceEnergyConst W / 2 ≤ v y := by rw [hv1]; linarith [hCW_pos]
      change H y = if surfaceEnergyConst W / 2 ≤ v y then 1 else 0
      rw [h1]; split_ifs; rfl
  have hjump_dist : ∀ x ∈ Ioo 0 lam \ N, ∀ y ∈ Ioo 0 lam \ N,
      w x ≠ w y → surfaceEnergyConst W / 2 ≤ |v x - v y| := by
    intro x hx y hy hne
    have hvx : v x = 0 ∨ v x = surfaceEnergyConst W := by
      by_contra hnot; exact hx.2 ⟨hx.1, hnot⟩
    have hvy : v y = 0 ∨ v y = surfaceEnergyConst W := by
      by_contra hnot; exact hy.2 ⟨hy.1, hnot⟩
    rcases hvx with hx0 | hx1 <;> rcases hvy with hy0 | hy1
    · exfalso; apply hne; dsimp [w]; rw [hx0, hy0]
    · rw [hx0, hy1, zero_sub, abs_neg, abs_of_pos hCW_pos]; linarith
    · rw [hx1, hy0, sub_zero, abs_of_pos hCW_pos]; linarith
    · exfalso; apply hne; dsimp [w]; rw [hx1, hy1]
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * K / surfaceEnergyConst W)
  have hno_chain : ¬∃ p : Fin (k + 2) → ℝ, StrictMono p ∧ (∀ j, p j ∈ Ioo 0 lam \ N) ∧
      ∀ j : Fin (k + 1), w (p j.castSucc) ≠ w (p j.succ) := by
    rintro ⟨p, hp_mono, hp_mem, hp_ne⟩
    have hsum_le : ∑ j : Fin (k + 1), ENNReal.ofReal |v (p j.succ) - v (p j.castSucc)| ≤
        eVariationOn v (Icc 0 lam) := by
      rw [Finset.sum_fin_eq_sum_range]
      refine le_iSup_of_le ⟨k + 1, fun i ↦ if hi : i ≤ k + 1 then p ⟨i, by omega⟩
        else p (Fin.last (k + 1)), ?_, ?_⟩ ?_
      · intro i j hij
        by_cases hj : j ≤ k + 1
        · have hi : i ≤ k + 1 := hij.trans hj
          simp only [hi, hj, ↓reduceDIte]
          exact hp_mono.monotone (Fin.mk_le_mk.mpr hij)
        · simp only [hj, ↓reduceDIte]
          split_ifs with hi
          · exact hp_mono.monotone (Fin.le_last (⟨i, by omega⟩ : Fin (k + 2)))
          · exact le_rfl
      · intro i
        by_cases hi : i ≤ k + 1
        · simp only [hi, ↓reduceDIte]; exact Ioo_subset_Icc_self (hp_mem _).1
        · simp only [hi, ↓reduceDIte]; exact Ioo_subset_Icc_self (hp_mem _).1
      · refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi' : i < k + 1 := Finset.mem_range.mp hi
        have hi0 : i ≤ k + 1 := hi'.le
        have hi1 : i + 1 ≤ k + 1 := by omega
        simp only [hi', hi0, hi1, ↓reduceDIte, edist_dist, Real.dist_eq]; rfl
    have hlow_sum : ENNReal.ofReal (((k + 1 : ℕ) : ℝ) * (surfaceEnergyConst W / 2)) ≤
        ∑ j : Fin (k + 1), ENNReal.ofReal |v (p j.succ) - v (p j.castSucc)| := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc
        ((k + 1 : ℕ) : ℝ) * (surfaceEnergyConst W / 2)
            = ∑ _j : Fin (k + 1), (surfaceEnergyConst W / 2) := by
              simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j : Fin (k + 1), |v (p j.succ) - v (p j.castSucc)| :=
              Finset.sum_le_sum fun j _ ↦
                hjump_dist _ (hp_mem _) _ (hp_mem _) (Ne.symm (hp_ne j))
    have hreal_le : ((k + 1 : ℕ) : ℝ) * (surfaceEnergyConst W / 2) ≤ K :=
      (ENNReal.ofReal_le_ofReal_iff hK).mp (hlow_sum.trans (hsum_le.trans hv_var))
    have hlt_k : 2 * K / surfaceEnergyConst W < ((k + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    have hmul := (div_lt_iff₀ hCW_pos).mp hlt_k
    linarith
  obtain ⟨m₀, t₀, c₀, hm₀, ht₀, ht₀_0, ht₀_lam, hc₀_01, hcell₀⟩ :=
    exists_raw_step_partition k hlam hdense hw01 hno_chain
  have hu₀ : ∀ i : Fin m₀,
      H =ᵐ[volume.restrict (Ioo (t₀ i.castSucc) (t₀ i.succ))] fun _ ↦ c₀ i := by
    intro i
    have hsub : Ioo (t₀ i.castSucc) (t₀ i.succ) ⊆ Ioo 0 lam := fun x hx ↦
      ⟨lt_of_le_of_lt (ht₀_0 ▸ ht₀.monotone (Fin.zero_le _)) hx.1,
       lt_of_lt_of_le hx.2 (ht₀_lam ▸ ht₀.monotone (Fin.le_last _))⟩
    have hae_notN : ∀ᵐ x ∂volume.restrict (Ioo (t₀ i.castSucc) (t₀ i.succ)), x ∉ N := by
      rw [ae_iff]
      simp only [Classical.not_not]
      exact le_antisymm ((Measure.restrict_apply_le _ _).trans hN_zero.le) bot_le
    refine EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset hsub hwH) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_notN] with x hx hxN
    exact hcell₀ i x ⟨hx, hxN⟩
  obtain ⟨m, t, c, hm, ht, ht0, htm, hc01, hcalt, hu⟩ :=
    merge_adjacent_equal_cells m₀ hm₀ ht₀ ht₀_0 ht₀_lam hc₀_01 hu₀
  refine ⟨⟨m, t, c, hm, ht, ht0, htm, hu⟩, ?_⟩
  have hjump_sub := jumpSet_subset_interior_breakpoints ht ht0 htm hu
  have hjump_card : jumpCount lam H ≤ m - 1 := by
    rw [jumpCount]
    calc
      (jumpSet lam H).ncard
          ≤ (Set.range (fun i : Fin (m - 1) ↦ t ⟨i.1 + 1, by omega⟩)).ncard :=
            Set.ncard_le_ncard hjump_sub (Set.toFinite _)
      _ ≤ (Finset.univ.image (fun i : Fin (m - 1) ↦ t ⟨i.1 + 1, by omega⟩)).card := by
            rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image, Set.ncard_coe_finset]
      _ ≤ Fintype.card (Fin (m - 1)) := Finset.card_image_le
      _ = m - 1 := Fintype.card_fin (m - 1)
  rcases Nat.eq_zero_or_pos (m - 1) with hm1 | hm1
  · have hjc0 : jumpCount lam H = 0 := Nat.le_zero.mp (hm1 ▸ hjump_card)
    rw [hjc0, Nat.cast_zero, mul_zero]
    exact hK
  · have hex_pt : ∀ i : Fin m, ∃ s ∈ Ioo (t i.castSucc) (t i.succ),
        v s = mmPrimitive W (c i) := by
      intro i
      have hsub : Ioo (t i.castSucc) (t i.succ) ⊆ Ioo 0 lam := fun x hx ↦
        ⟨lt_of_le_of_lt (ht0 ▸ ht.monotone (Fin.zero_le _)) hx.1,
         lt_of_lt_of_le hx.2 (htm ▸ ht.monotone (Fin.le_last _))⟩
      have hv_cell : v =ᵐ[volume.restrict (Ioo (t i.castSucc) (t i.succ))]
          fun _ ↦ mmPrimitive W (c i) := by
        refine EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset hsub hvH) ?_
        filter_upwards [hu i] with x hx
        simp [hx]
      have hne : NeZero (volume.restrict (Ioo (t i.castSucc) (t i.succ))) := by
        refine ⟨fun h0 ↦ ?_⟩
        have hvol := congrArg (· Set.univ) h0
        simp [Real.volume_Ioo] at hvol
        linarith [ht i.castSucc_lt_succ]
      have hae_both : ∀ᵐ x ∂volume.restrict (Ioo (t i.castSucc) (t i.succ)),
          x ∈ Ioo (t i.castSucc) (t i.succ) ∧ v x = mmPrimitive W (c i) :=
        (ae_restrict_mem measurableSet_Ioo).and hv_cell
      obtain ⟨s, hsI, hsv⟩ := Filter.Eventually.exists hae_both
      exact ⟨s, hsI, hsv⟩
    choose s hsI hsv using hex_pt
    have hs_mono : StrictMono s := by
      intro i j hij
      have hle : t i.succ ≤ t j.castSucc :=
        ht.monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hij)))
      exact lt_of_lt_of_le (hsI i).2 (le_trans hle (hsI j).1.le)
    have hs_Icc : ∀ i : Fin m, s i ∈ Icc 0 lam := fun i ↦
      ⟨le_trans (ht0 ▸ ht.monotone (Fin.zero_le _)) (hsI i).1.le,
       le_trans (hsI i).2.le (htm ▸ ht.monotone (Fin.le_last _))⟩
    have hvar_pts : ∑ i : Fin (m - 1),
        ENNReal.ofReal |v (s ⟨i.1 + 1, by omega⟩) - v (s ⟨i.1, by omega⟩)| ≤
        eVariationOn v (Icc 0 lam) := by
      rw [Finset.sum_fin_eq_sum_range]
      refine le_iSup_of_le ⟨m - 1, fun r ↦ if hr : r < m then s ⟨r, hr⟩
        else s ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩, ?_, ?_⟩ ?_
      · intro i j hij
        by_cases hj : j < m
        · have hi : i < m := lt_of_le_of_lt hij hj
          simp only [hi, hj, ↓reduceDIte]
          exact hs_mono.monotone (Fin.mk_le_mk.mpr hij)
        · simp only [hj, ↓reduceDIte]
          split_ifs with hi
          · exact hs_mono.monotone (Fin.mk_le_mk.mpr (by omega))
          · exact le_rfl
      · intro r
        by_cases hr : r < m
        · simp only [hr, ↓reduceDIte]; exact hs_Icc _
        · simp only [hr, ↓reduceDIte]; exact hs_Icc _
      · refine Finset.sum_le_sum fun r hr ↦ ?_
        have hr' : r < m - 1 := Finset.mem_range.mp hr
        have hr0 : r < m := by omega
        have hr1 : r + 1 < m := by omega
        simp only [hr', hr0, hr1, ↓reduceDIte, edist_dist, Real.dist_eq]; rfl
    have hstep_val : ∀ i : Fin (m - 1),
        |v (s ⟨i.1 + 1, by omega⟩) - v (s ⟨i.1, by omega⟩)| = surfaceEnergyConst W := by
      intro i
      rw [hsv, hsv]
      have hne := hcalt i
      rcases hc01 ⟨i.1, by omega⟩ with h0 | h1 <;> rcases hc01 ⟨i.1 + 1, by omega⟩ with h0' | h1'
      · exact absurd (h0.trans h0'.symm) hne
      · rw [h0, h1', mmPrimitive_zero, mmPrimitive_one, sub_zero, abs_of_pos hCW_pos]
      · rw [h1, h0', mmPrimitive_one, mmPrimitive_zero, zero_sub, abs_neg, abs_of_pos hCW_pos]
      · exact absurd (h1.trans h1'.symm) hne
    have hsum_cw : ENNReal.ofReal (((m - 1 : ℕ) : ℝ) * surfaceEnergyConst W) ≤
        ENNReal.ofReal K := by
      calc
        ENNReal.ofReal (((m - 1 : ℕ) : ℝ) * surfaceEnergyConst W)
            = ∑ i : Fin (m - 1),
                ENNReal.ofReal |v (s ⟨i.1 + 1, by omega⟩) - v (s ⟨i.1, by omega⟩)| := by
              rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)]
              congr 1; simp [hstep_val, Finset.sum_const, nsmul_eq_mul]
        _ ≤ eVariationOn v (Icc 0 lam) := hvar_pts
        _ ≤ ENNReal.ofReal K := hv_var
    have hm1_le : ((m - 1 : ℕ) : ℝ) * surfaceEnergyConst W ≤ K :=
      (ENNReal.ofReal_le_ofReal_iff hK).mp hsum_cw
    calc
      surfaceEnergyConst W * (jumpCount lam H : ℝ)
          = (jumpCount lam H : ℝ) * surfaceEnergyConst W := mul_comm _ _
      _ ≤ ((m - 1 : ℕ) : ℝ) * surfaceEnergyConst W :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjump_card) hCW_pos.le
      _ ≤ K := hm1_le

/-! ### Compactness and $\Gamma$-`liminf` for `I_ε` (`\label{prop2}`) -/

/-- Uniformly bounded `I_{ε_n}[H_n]` (`ε_n → 0⁺`, `λ ≥ 1`) implies precompactness in `L¹(0, λ)`
(and in `L²(0, λ)`), and every subsequential limit point `H_*` belongs to `PC(0, λ)` with
`H_* ∈ {0, 1}` a.e. and `∫_0^λ H_* = 1`. -/
private lemma exists_subseq_tendsto_of_rescaledFreeBarEnergy_bdd {W : ℝ → ℝ}
    (hW : IsStoredEnergy W)
    (hgrowth : ∃ C M : ℝ, 0 < C ∧ 1 < M ∧ ∀ H, M ≤ H → C * H ^ 2 ≤ inverseStoredEnergy W H)
    {lam : ℝ} (hlam : 1 ≤ lam) {eps : ℕ → ℝ} (heps_pos : ∀ n, 0 < eps n)
    (heps_lim : Tendsto eps atTop (𝓝 0)) {HSeq : ℕ → L1Interval lam}
    {K : ℝ} (hK : 0 ≤ K) (hbdd : ∀ n, rescaledFreeBarEnergy W (eps n) lam (HSeq n) ≤ (K : EReal)) :
    ∃ (φ : ℕ → ℕ) (HStar : L1Interval lam),
      StrictMono φ ∧
      Tendsto (fun k ↦ HSeq (φ k)) atTop (𝓝 HStar) ∧
      IsPiecewiseConstantOnInterval lam HStar ∧
      (∀ᵐ y ∂volume.restrict (Ioo 0 lam), HStar y = 0 ∨ HStar y = 1) ∧
      (∫ y in (0 : ℝ)..lam, HStar y) = 1 ∧
      sharpFreeBarEnergy W lam HStar ≤ (K : EReal) := by
  classical
  have hlam0 : 0 < lam := zero_lt_one.trans_le hlam
  have hex_u : ∀ n, ∃ u : H1Interval lam,
      (TauCeti.W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 lam)] HSeq n ∧
      IsAdmissibleFreeBar lam u ∧
      (∫⁻ y in Ioo 0 lam, ENNReal.ofReal
        ((eps n / 2) * (TauCeti.W1p.gradient u y) ^ 2 +
          (1 / eps n) * inverseStoredEnergy W (TauCeti.W1p.value u y))) ≤ ENNReal.ofReal K := by
    intro n
    have hn := hbdd n
    rw [rescaledFreeBarEnergy_def] at hn
    split_ifs at hn with hcond
    · refine ⟨hcond.2.choose, hcond.2.choose_spec.1, hcond.2.choose_spec.2, ?_⟩
      rw [← max_eq_left hK, ← EReal.coe_ennreal_ofReal] at hn
      exact EReal.coe_ennreal_le_coe_ennreal_iff.mp hn
    · exact absurd hn (not_le_of_gt (EReal.coe_lt_top K))
  choose uSeq huH huAdm huEnergy using hex_u
  have huIntegrable : ∀ n, IntegrableOn
      (fun r ↦ (eps n / 2) * (TauCeti.W1p.gradient (uSeq n) r) ^ 2 +
        (1 / eps n) * inverseStoredEnergy W (TauCeti.W1p.value (uSeq n) r))
      (Ioo 0 lam) volume := by
    intro n
    have hg_nonneg : ∀ r : ℝ, 0 ≤
        (eps n / 2) * (TauCeti.W1p.gradient (uSeq n) r) ^ 2 +
          (1 / eps n) * inverseStoredEnergy W (TauCeti.W1p.value (uSeq n) r) := fun r ↦ by
      have heps_pos_n : 0 < eps n := heps_pos n
      exact add_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
        (mul_nonneg (by positivity) (inverseStoredEnergy_nonneg hW _))
    have hg_meas : AEStronglyMeasurable
        (fun r ↦ (eps n / 2) * (TauCeti.W1p.gradient (uSeq n) r) ^ 2 +
          (1 / eps n) * inverseStoredEnergy W (TauCeti.W1p.value (uSeq n) r))
        (volume.restrict (Ioo 0 lam)) := by
      have h1 : AEStronglyMeasurable
          (fun r ↦ (eps n / 2) * (TauCeti.W1p.gradient (uSeq n) r) ^ 2)
          (volume.restrict (Ioo 0 lam)) :=
        ((Lp.aestronglyMeasurable (TauCeti.W1p.gradient (uSeq n))).pow 2).const_mul (eps n / 2)
      have hcont_ext : Continuous (fun x : ℝ ↦ inverseStoredEnergy W (max x 0)) :=
        (continuousOn_inverseStoredEnergy hW).comp_continuous
          (continuous_id.max continuous_const) (fun x ↦ le_max_right x 0)
      have h2_ae :
          (fun r ↦ (1 / eps n) * inverseStoredEnergy W (TauCeti.W1p.value (uSeq n) r)) =ᵐ[
            volume.restrict (Ioo 0 lam)]
          fun r ↦ (1 / eps n) * inverseStoredEnergy W (max (TauCeti.W1p.value (uSeq n) r) 0) := by
        filter_upwards [(huAdm n).1] with r hr
        rw [max_eq_left hr]
      have h2 : AEStronglyMeasurable
          (fun r ↦ (1 / eps n) * inverseStoredEnergy W (TauCeti.W1p.value (uSeq n) r))
          (volume.restrict (Ioo 0 lam)) :=
        (((hcont_ext.measurable.comp_aemeasurable
          (Lp.aestronglyMeasurable (TauCeti.W1p.value (uSeq n))).aemeasurable
            ).aestronglyMeasurable).const_mul (1 / eps n)).congr h2_ae.symm
      exact h1.add h2
    exact ⟨hg_meas, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hg_nonneg)).mpr
      ((huEnergy n).trans_lt ENNReal.ofReal_lt_top)⟩
  let uRep : ℕ → ℝ → ℝ := fun n t ↦
    TauCeti.W1p.intervalRepresentativeL hlam0 (uSeq n) (projIcc 0 lam hlam0.le t)
  let f : ℕ → ℝ → ℝ := fun n t ↦ mmPrimitive W (uRep n t)
  have hf_var : ∀ n, eVariationOn (f n) (Icc 0 lam) ≤ ENNReal.ofReal K := fun n ↦
    ((mmPrimitive_variation_le hW (heps_pos n) hlam0 (uSeq n) (huAdm n).1
      (huIntegrable n)).2.2).trans (huEnergy n)
  have huRep_nonneg : ∀ n t, 0 ≤ uRep n t := fun n t ↦
    (mmPrimitive_variation_le hW (heps_pos n) hlam0 (uSeq n) (huAdm n).1
      (huIntegrable n)).1 t
  obtain ⟨C, M, hC, hM, hgr⟩ := hgrowth
  have htends := tendsto_mmPrimitive_atTop hW hC hM hgr
  obtain ⟨R₀, hR₀⟩ := (tendsto_atTop.mp htends (surfaceEnergyConst W + K + 1)).exists
  have hR₀_pos : 0 < R₀ := by
    by_contra hle0
    push Not at hle0
    have hPhiR₀ : mmPrimitive W R₀ ≤ 0 := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        ((continuous_mmIntegrand hW).intervalIntegrable (μ := volume) 0 R₀)
        ((continuous_mmIntegrand hW).intervalIntegrable (μ := volume) R₀ 0)
      rw [intervalIntegral.integral_same] at hadj
      have hnonneg_int : 0 ≤ ∫ τ in R₀..0, mmIntegrand W τ :=
        intervalIntegral.integral_nonneg hle0 (fun τ _ ↦ mmIntegrand_nonneg W τ)
      dsimp [mmPrimitive]
      linarith
    have hCW0 : 0 < surfaceEnergyConst W := surfaceEnergyConst_pos hW
    linarith
  set R : ℝ := max 1 R₀
  have hR_pos : 0 < R := zero_lt_one.trans_le (le_max_left 1 R₀)
  have hR_val : surfaceEnergyConst W + K < mmPrimitive W R := by
    have hmono := (strictMonoOn_mmPrimitive hW).monotoneOn hR₀_pos.le hR_pos.le (le_max_right 1 R₀)
    linarith
  have huRep_le_R : ∀ n, ∀ t ∈ Icc 0 lam, uRep n t ≤ R := by
    intro n t ht
    have hex_y₀ : ∃ y₀ ∈ Icc 0 lam, uRep n y₀ ≤ 1 := by
      by_contra hall
      push Not at hall
      have hint_eq : ∫ y in Ioo 0 lam, uRep n y = 1 := by
        have h1 := (huAdm n).2
        rw [intervalIntegral.integral_of_le hlam0.le,
          MeasureTheory.integral_Ioc_eq_integral_Ioo] at h1
        rw [← integral_congr_ae (TauCeti.W1p.value_ae_eq_intervalRepresentativeL hlam0 (uSeq n))]
        exact h1
      have hcont_u : Continuous (uRep n) :=
        (TauCeti.W1p.intervalRepresentativeL hlam0 (uSeq n)).continuous.comp continuous_projIcc
      have hint_gt : 1 < ∫ y in Ioo 0 lam, uRep n y := by
        have hmono : (∫ y in (0 : ℝ)..lam, (1 : ℝ)) < ∫ y in (0 : ℝ)..lam, uRep n y :=
          intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hlam0
            continuousOn_const hcont_u.continuousOn
            (fun y hy ↦ (hall y (Ioc_subset_Icc_self hy)).le)
            ⟨lam / 2, ⟨by linarith, by linarith⟩, hall (lam / 2) ⟨by linarith, by linarith⟩⟩
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one,
          intervalIntegral.integral_of_le hlam0.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
          at hmono
        exact hlam.trans_lt hmono
      linarith
    obtain ⟨y₀, hy₀, hy₀_le⟩ := hex_y₀
    have hy₀_nonneg : 0 ≤ uRep n y₀ := huRep_nonneg n y₀
    have hfy₀ : f n y₀ ≤ surfaceEnergyConst W := by
      dsimp [f]; rw [← mmPrimitive_one W]
      exact (strictMonoOn_mmPrimitive hW).monotoneOn hy₀_nonneg zero_le_one hy₀_le
    have hdiff : |f n t - f n y₀| ≤ K := by
      have h2 := (mmPrimitive_variation_le hW (heps_pos n) hlam0 (uSeq n) (huAdm n).1
        (huIntegrable n)).2.1
      have heps_pos_n : 0 < eps n := heps_pos n
      have hK_int : (∫ r in Ioo 0 lam,
          ((eps n / 2) * (TauCeti.W1p.gradient (uSeq n) r) ^ 2 +
            (1 / eps n) * inverseStoredEnergy W (TauCeti.W1p.value (uSeq n) r))) ≤ K := by
        have hg_nonneg : ∀ r : ℝ, 0 ≤
            (eps n / 2) * (TauCeti.W1p.gradient (uSeq n) r) ^ 2 +
              (1 / eps n) * inverseStoredEnergy W (TauCeti.W1p.value (uSeq n) r) := fun r ↦
          add_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
            (mul_nonneg (by positivity) (inverseStoredEnergy_nonneg hW _))
        have he := huEnergy n
        rw [← ofReal_integral_eq_lintegral_ofReal (huIntegrable n)
          (Eventually.of_forall hg_nonneg)] at he
        exact (ENNReal.ofReal_le_ofReal_iff hK).mp he
      rcases le_total y₀ t with hy₀t | hty₀
      · exact (h2 y₀ t hy₀ ht hy₀t).trans hK_int
      · rw [abs_sub_comm]; exact (h2 t y₀ ht hy₀ hty₀).trans hK_int
    have hf_lt : f n t < mmPrimitive W R := by
      have h1 : f n t ≤ f n y₀ + K := by linarith [(abs_le.mp hdiff).2]
      linarith
    by_contra hgt
    push Not at hgt
    have ht_nonneg : 0 ≤ uRep n t := huRep_nonneg n t
    have hmono := (strictMonoOn_mmPrimitive hW).monotoneOn hR_pos.le ht_nonneg hgt.le
    dsimp [f] at hf_lt
    linarith
  have hf_bound0 : ∀ n, ‖f n 0‖ ≤ surfaceEnergyConst W + K := by
    intro n
    have h0_mem : (0 : ℝ) ∈ Icc 0 lam := ⟨le_rfl, hlam0.le⟩
    have h0_nonneg : 0 ≤ uRep n 0 := huRep_nonneg n 0
    have hf0_nonneg : 0 ≤ f n 0 := by
      dsimp [f]
      conv_lhs => rw [← mmPrimitive_zero W]
      exact (strictMonoOn_mmPrimitive hW).monotoneOn
        (le_rfl : (0 : ℝ) ∈ Ici 0) (h0_nonneg : uRep n 0 ∈ Ici 0) h0_nonneg
    rw [Real.norm_eq_abs, abs_of_nonneg hf0_nonneg]
    have hex_y₀ : ∃ y₀ ∈ Icc 0 lam, uRep n y₀ ≤ 1 := by
      by_contra hall
      push Not at hall
      have hint_eq : ∫ y in Ioo 0 lam, uRep n y = 1 := by
        have h1 := (huAdm n).2
        rw [intervalIntegral.integral_of_le hlam0.le,
          MeasureTheory.integral_Ioc_eq_integral_Ioo] at h1
        rw [← integral_congr_ae (TauCeti.W1p.value_ae_eq_intervalRepresentativeL hlam0 (uSeq n))]
        exact h1
      have hcont_u : Continuous (uRep n) :=
        (TauCeti.W1p.intervalRepresentativeL hlam0 (uSeq n)).continuous.comp continuous_projIcc
      have hint_gt : 1 < ∫ y in Ioo 0 lam, uRep n y := by
        have hmono : (∫ y in (0 : ℝ)..lam, (1 : ℝ)) < ∫ y in (0 : ℝ)..lam, uRep n y :=
          intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hlam0
            continuousOn_const hcont_u.continuousOn
            (fun y hy ↦ (hall y (Ioc_subset_Icc_self hy)).le)
            ⟨lam / 2, ⟨by linarith, by linarith⟩, hall (lam / 2) ⟨by linarith, by linarith⟩⟩
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one,
          intervalIntegral.integral_of_le hlam0.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
          at hmono
        exact hlam.trans_lt hmono
      linarith
    obtain ⟨y₀, hy₀, hy₀_le⟩ := hex_y₀
    have hy₀_nonneg : 0 ≤ uRep n y₀ := huRep_nonneg n y₀
    have hfy₀ : f n y₀ ≤ surfaceEnergyConst W := by
      dsimp [f]; rw [← mmPrimitive_one W]
      exact (strictMonoOn_mmPrimitive hW).monotoneOn hy₀_nonneg zero_le_one hy₀_le
    have h2 := (mmPrimitive_variation_le hW (heps_pos n) hlam0 (uSeq n) (huAdm n).1
      (huIntegrable n)).2.1
    have heps_pos_n : 0 < eps n := heps_pos n
    have hK_int : (∫ r in Ioo 0 lam,
        ((eps n / 2) * (TauCeti.W1p.gradient (uSeq n) r) ^ 2 +
          (1 / eps n) * inverseStoredEnergy W (TauCeti.W1p.value (uSeq n) r))) ≤ K := by
      have hg_nonneg : ∀ r : ℝ, 0 ≤
          (eps n / 2) * (TauCeti.W1p.gradient (uSeq n) r) ^ 2 +
            (1 / eps n) * inverseStoredEnergy W (TauCeti.W1p.value (uSeq n) r) := fun r ↦
        add_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
          (mul_nonneg (by positivity) (inverseStoredEnergy_nonneg hW _))
      have he := huEnergy n
      rw [← ofReal_integral_eq_lintegral_ofReal (huIntegrable n)
        (Eventually.of_forall hg_nonneg)] at he
      exact (ENNReal.ofReal_le_ofReal_iff hK).mp he
    have hdiff := (h2 0 y₀ h0_mem hy₀ hy₀.1).trans hK_int
    linarith [(abs_le.mp hdiff).1]
  obtain ⟨φ, g, hφ, -, hg_conv, -, hg_var_le⟩ :=
    BoundedVariationOn.exists_subseq_tendsto_Icc (a := 0) (b := lam)
      (M := surfaceEnergyConst W + K) (V := ⟨K, hK⟩) hf_bound0
      (fun n ↦ (hf_var n).trans_eq (ENNReal.ofReal_eq_coe_nnreal hK))
  have hPhi_inj : InjOn (mmPrimitive W) (Icc 0 R) :=
    ((strictMonoOn_mmPrimitive hW).mono Icc_subset_Ici_self).injOn
  have hex_lim : ∀ x ∈ Icc 0 lam, ∃ y ∈ Icc 0 R, mmPrimitive W y = g x := by
    intro x hx
    obtain ⟨y, hyI, ψ, hψ_mono, hψ_lim⟩ := isCompact_Icc.isSeqCompact
      (fun k ↦ (⟨huRep_nonneg (φ k) x, huRep_le_R (φ k) x hx⟩ : uRep (φ k) x ∈ Icc 0 R))
    have hPhi_lim : Tendsto (fun m ↦ f (φ (ψ m)) x) atTop (𝓝 (mmPrimitive W y)) :=
      ((contDiff_mmPrimitive hW).continuous.tendsto y).comp hψ_lim
    have hg_sub : Tendsto (fun m ↦ f (φ (ψ m)) x) atTop (𝓝 (g x)) :=
      (hg_conv x hx).comp hψ_mono.tendsto_atTop
    exact ⟨y, hyI, tendsto_nhds_unique hPhi_lim hg_sub⟩
  let hStarFun : ℝ → ℝ := fun x ↦
    if hx : x ∈ Icc 0 lam then (hex_lim x hx).choose else 0
  have hhStar_mem : ∀ x ∈ Icc 0 lam, hStarFun x ∈ Icc 0 R := by
    intro x hx; dsimp [hStarFun]; split_ifs; exact (hex_lim x hx).choose_spec.1
  have hhStar_phi : ∀ x ∈ Icc 0 lam, mmPrimitive W (hStarFun x) = g x := by
    intro x hx; dsimp [hStarFun]; split_ifs; exact (hex_lim x hx).choose_spec.2
  have hhStar_pt : ∀ x ∈ Icc 0 lam, Tendsto (fun k ↦ uRep (φ k) x) atTop (𝓝 (hStarFun x)) := by
    intro x hx
    refine tendsto_of_subseq_tendsto fun α hα ↦ ?_
    obtain ⟨z, hzI, β, hβ, hβ_lim⟩ := isCompact_Icc.isSeqCompact
      (fun m ↦ (⟨huRep_nonneg (φ (α m)) x, huRep_le_R (φ (α m)) x hx⟩ :
        uRep (φ (α m)) x ∈ Icc 0 R))
    have hPhi_lim : Tendsto (fun m ↦ f (φ (α (β m))) x) atTop (𝓝 (mmPrimitive W z)) :=
      ((contDiff_mmPrimitive hW).continuous.tendsto z).comp hβ_lim
    have hg_sub : Tendsto (fun m ↦ f (φ (α (β m))) x) atTop (𝓝 (g x)) :=
      (hg_conv x hx).comp (hα.comp hβ.tendsto_atTop)
    have hz_eq : z = hStarFun x :=
      hPhi_inj hzI (hhStar_mem x hx)
        ((tendsto_nhds_unique hPhi_lim hg_sub).trans (hhStar_phi x hx).symm)
    exact ⟨β, hz_eq ▸ hβ_lim⟩
  have hhStar_bound : ∀ x, |hStarFun x| ≤ R := by
    intro x
    by_cases hx : x ∈ Icc 0 lam
    · have hmem := hhStar_mem x hx
      rw [abs_of_nonneg hmem.1]; exact hmem.2
    · dsimp [hStarFun]; split_ifs; rw [abs_zero]; exact hR_pos.le
  have hhStar_meas : AEStronglyMeasurable hStarFun (volume.restrict (Ioo 0 lam)) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun k ↦ uRep (φ k))
      (fun k ↦ ((TauCeti.W1p.intervalRepresentativeL hlam0 (uSeq (φ k))).continuous.comp
        (continuous_projIcc (h := hlam0.le))).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hhStar_pt x (Ioo_subset_Icc_self hx)
  have hhStar_memLp : MemLp hStarFun 1 (volume.restrict (Ioo 0 lam)) :=
    MemLp.of_bound hhStar_meas R (Eventually.of_forall hhStar_bound)
  let HStar : L1Interval lam := hhStar_memLp.toLp hStarFun
  have hHStar_L1 : Tendsto (fun k ↦ HSeq (φ k)) atTop (𝓝 HStar) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have hdom_lim : Tendsto (fun k ↦ ∫ y in Ioo 0 lam, |uRep (φ k) y - hStarFun y|)
        atTop (𝓝 (∫ _ in Ioo 0 lam, (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * R)
        (fun k ↦ ((((TauCeti.W1p.intervalRepresentativeL hlam0 (uSeq (φ k))).continuous.comp
          (continuous_projIcc (h := hlam0.le))).aestronglyMeasurable).sub hhStar_meas).norm)
        (integrableOn_const (hs := measure_Ioo_lt_top.ne))
        (fun k ↦ ?_) ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        have h1 : |uRep (φ k) x| ≤ R := by
          rw [abs_of_nonneg (huRep_nonneg (φ k) x)]
          exact huRep_le_R (φ k) x (Ioo_subset_Icc_self hx)
        have h2 : |hStarFun x| ≤ R := hhStar_bound x
        calc
          ‖|uRep (φ k) x - hStarFun x|‖ = |uRep (φ k) x - hStarFun x| := abs_abs _
          _ ≤ |uRep (φ k) x| + |hStarFun x| := abs_sub _ _
          _ ≤ 2 * R := by linarith
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        simpa [Real.norm_eq_abs] using
          (tendsto_iff_norm_sub_tendsto_zero.mp (hhStar_pt x (Ioo_subset_Icc_self hx))).norm
    simp only [integral_zero] at hdom_lim
    filter_upwards [Metric.tendsto_nhds.mp hdom_lim δ hδ] with k hk
    have hdist_eq : dist (HSeq (φ k)) HStar = ∫ y in Ioo 0 lam, |uRep (φ k) y - hStarFun y| := by
      rw [dist_eq_norm, L1.norm_eq_integral_norm]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (HSeq (φ k)) HStar, huH (φ k),
        TauCeti.W1p.value_ae_eq_intervalRepresentativeL hlam0 (uSeq (φ k)),
        MemLp.coeFn_toLp hhStar_memLp] with y hy_sub hyH hy_rep hy_star
      rw [hy_sub, Pi.sub_apply, Real.norm_eq_abs, ← hyH, hy_rep, hy_star]
    rw [hdist_eq]
    exact lt_of_le_of_lt (le_abs_self _) (by simpa [Real.dist_eq] using hk)
  have hW_int_lim : Tendsto (fun k ↦ ∫⁻ y in Ioo 0 lam, ENNReal.ofReal
      (inverseStoredEnergy W (TauCeti.W1p.value (uSeq (φ k)) y))) atTop (𝓝 0) := by
    have hzero_lim : Tendsto (fun k ↦ ENNReal.ofReal (eps (φ k) * K)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ eps (φ k) * K) atTop (𝓝 (0 * K)) :=
        (heps_lim.comp hφ.tendsto_atTop).mul_const K
      rw [zero_mul] at h1
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero_lim
      (fun _ ↦ bot_le) (fun k ↦ ?_)
    have hmul : (∫⁻ y in Ioo 0 lam, ENNReal.ofReal
        (inverseStoredEnergy W (TauCeti.W1p.value (uSeq (φ k)) y))) ≤
        ENNReal.ofReal (eps (φ k)) *
          ∫⁻ y in Ioo 0 lam, ENNReal.ofReal
            ((eps (φ k) / 2) * (TauCeti.W1p.gradient (uSeq (φ k)) y) ^ 2 +
              (1 / eps (φ k)) * inverseStoredEnergy W (TauCeti.W1p.value (uSeq (φ k)) y)) := by
      rw [← lintegral_const_mul' (ENNReal.ofReal (eps (φ k))) _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun y ↦ ?_
      rw [← ENNReal.ofReal_mul (heps_pos (φ k)).le]
      refine ENNReal.ofReal_le_ofReal ?_
      have heps_pos_k : 0 < eps (φ k) := heps_pos (φ k)
      have hgrad_sq : 0 ≤ (eps (φ k) / 2) * (TauCeti.W1p.gradient (uSeq (φ k)) y) ^ 2 := by
        positivity
      have heps_ne : eps (φ k) ≠ 0 := heps_pos_k.ne'
      calc
        inverseStoredEnergy W (TauCeti.W1p.value (uSeq (φ k)) y)
            = eps (φ k) * ((1 / eps (φ k)) *
                inverseStoredEnergy W (TauCeti.W1p.value (uSeq (φ k)) y)) := by
              field_simp [heps_ne]
        _ ≤ eps (φ k) * ((eps (φ k) / 2) * (TauCeti.W1p.gradient (uSeq (φ k)) y) ^ 2 +
              (1 / eps (φ k)) * inverseStoredEnergy W (TauCeti.W1p.value (uSeq (φ k)) y)) :=
              mul_le_mul_of_nonneg_left (by linarith) heps_pos_k.le
    calc
      ∫⁻ y in Ioo 0 lam, ENNReal.ofReal
          (inverseStoredEnergy W (TauCeti.W1p.value (uSeq (φ k)) y))
          ≤ ENNReal.ofReal (eps (φ k)) * ENNReal.ofReal K :=
            hmul.trans (mul_le_mul_of_nonneg_left (huEnergy (φ k)) bot_le)
      _ = ENNReal.ofReal (eps (φ k) * K) :=
            (ENNReal.ofReal_mul (heps_pos (φ k)).le).symm
  have hHStar01 : ∀ᵐ y ∂volume.restrict (Ioo 0 lam), HStar y = 0 ∨ HStar y = 1 := by
    have hcontW : Continuous (fun x : ℝ ↦ inverseStoredEnergy W (max x 0)) :=
      (continuousOn_inverseStoredEnergy hW).comp_continuous
        (continuous_id.max continuous_const) (fun x ↦ le_max_right x 0)
    have hcontW_meas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (inverseStoredEnergy W (max x 0))) :=
      ENNReal.measurable_ofReal.comp hcontW.measurable
    have hfatou : (∫⁻ y in Ioo 0 lam, ENNReal.ofReal (inverseStoredEnergy W (hStarFun y))) ≤ 0 := by
      have hlim_eq : liminf (fun k ↦ ∫⁻ y in Ioo 0 lam, ENNReal.ofReal
          (inverseStoredEnergy W (max (uRep (φ k) y) 0))) atTop = 0 := by
        refine hW_int_lim.liminf_eq.symm ▸ congrArg (liminf · atTop) (funext fun k ↦ ?_)
        refine lintegral_congr_ae ?_
        filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hlam0 (uSeq (φ k))]
          with y hy
        have h0 := huRep_nonneg (φ k) y
        have hy' : TauCeti.W1p.value (uSeq (φ k)) y = uRep (φ k) y := hy
        rw [hy', max_eq_left h0]
      rw [← hlim_eq]
      have hmeas_seq : ∀ k, Measurable (fun y : ℝ ↦
          ENNReal.ofReal (inverseStoredEnergy W (max (uRep (φ k) y) 0))) := fun k ↦
        hcontW_meas.comp ((TauCeti.W1p.intervalRepresentativeL hlam0 (uSeq (φ k))).continuous.comp
          (continuous_projIcc (h := hlam0.le))).measurable
      refine (lintegral_liminf_le hmeas_seq).trans' (le_of_eq ?_)
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      have hpt : Tendsto
          (fun k ↦ ENNReal.ofReal (inverseStoredEnergy W (max (uRep (φ k) y) 0)))
          atTop (𝓝 (ENNReal.ofReal (inverseStoredEnergy W (max (hStarFun y) 0)))) :=
        ((ENNReal.continuous_ofReal.comp hcontW).tendsto _).comp
          (hhStar_pt y (Ioo_subset_Icc_self hy))
      have hh0 : 0 ≤ hStarFun y := (hhStar_mem y (Ioo_subset_Icc_self hy)).1
      rw [hpt.liminf_eq, max_eq_left hh0]
    have hzero_ae : (fun y ↦ ENNReal.ofReal (inverseStoredEnergy W (hStarFun y))) =ᵐ[
        volume.restrict (Ioo 0 lam)] 0 := by
      rw [← lintegral_eq_zero_iff' ?_]
      · exact le_antisymm hfatou bot_le
      · have hae_max : (fun y ↦ ENNReal.ofReal (inverseStoredEnergy W (hStarFun y))) =ᵐ[
            volume.restrict (Ioo 0 lam)]
            fun y ↦ ENNReal.ofReal (inverseStoredEnergy W (max (hStarFun y) 0)) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
          rw [max_eq_left (hhStar_mem y (Ioo_subset_Icc_self hy)).1]
        exact (hcontW_meas.comp_aemeasurable hhStar_meas.aemeasurable).congr hae_max.symm
    filter_upwards [MemLp.coeFn_toLp hhStar_memLp, hzero_ae,
      ae_restrict_mem measurableSet_Ioo] with y hyH hy0 hyI
    rw [hyH]
    have hh0 : 0 ≤ hStarFun y := (hhStar_mem y (Ioo_subset_Icc_self hyI)).1
    have hW0 : inverseStoredEnergy W (hStarFun y) ≤ 0 :=
      ENNReal.ofReal_eq_zero.mp hy0
    by_contra hnot01
    push Not at hnot01
    have hpos_val : 0 < hStarFun y := lt_of_le_of_ne hh0 (Ne.symm hnot01.1)
    linarith [inverseStoredEnergy_pos hW hpos_val hnot01.2]
  have hHStar_mean : (∫ y in (0 : ℝ)..lam, HStar y) = 1 := by
    have hint_k : ∀ k, (∫ y in Ioo 0 lam, HSeq (φ k) y) = 1 := by
      intro k
      have h1 := (huAdm (φ k)).2
      rw [intervalIntegral.integral_of_le hlam0.le,
        MeasureTheory.integral_Ioc_eq_integral_Ioo] at h1
      rw [← integral_congr_ae (huH (φ k))]
      exact h1
    have hint_lim : Tendsto (fun k ↦ ∫ y in Ioo 0 lam, HSeq (φ k) y) atTop
        (𝓝 (∫ y in Ioo 0 lam, HStar y)) := by
      rw [Metric.tendsto_nhds]
      intro δ hδ
      filter_upwards [Metric.tendsto_nhds.mp hHStar_L1 δ hδ] with k hk
      rw [Real.dist_eq, ← integral_sub
        (memLp_one_iff_integrable.mp (Lp.memLp (HSeq (φ k))))
        (memLp_one_iff_integrable.mp (Lp.memLp HStar))]
      calc
        |∫ y in Ioo 0 lam, (HSeq (φ k) y - HStar y)|
            ≤ ∫ y in Ioo 0 lam, |HSeq (φ k) y - HStar y| := abs_integral_le_integral_abs
        _ = ‖HSeq (φ k) - HStar‖ := by
              rw [L1.norm_eq_integral_norm]
              refine integral_congr_ae ?_
              filter_upwards [Lp.coeFn_sub (HSeq (φ k)) HStar] with y hy
              rw [hy, Pi.sub_apply, Real.norm_eq_abs]
        _ < δ := by simpa [dist_eq_norm] using hk
    have hconst_lim : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 (∫ y in Ioo 0 lam, HStar y)) :=
      hint_lim.congr hint_k
    have heq1 : (∫ y in Ioo 0 lam, HStar y) = 1 :=
      tendsto_nhds_unique hconst_lim tendsto_const_nhds
    rwa [intervalIntegral.integral_of_le hlam0.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hg_ae : g =ᵐ[volume.restrict (Ioo 0 lam)] fun y ↦ mmPrimitive W (HStar y) := by
    filter_upwards [MemLp.coeFn_toLp hhStar_memLp, ae_restrict_mem measurableSet_Ioo]
      with y hyH hyI
    rw [hyH, hhStar_phi y (Ioo_subset_Icc_self hyI)]
  have hg_var_ofReal : eVariationOn g (Icc 0 lam) ≤ ENNReal.ofReal K :=
    hg_var_le.trans_eq (ENNReal.ofReal_eq_coe_nnreal hK).symm
  obtain ⟨hPC, hjump_le⟩ :=
    bv_zero_one_step_and_energy_bound hW hlam0 hK hg_var_ofReal hHStar01 hg_ae
  refine ⟨φ, HStar, hφ, hHStar_L1, hPC, hHStar01, hHStar_mean, ?_⟩
  have hcond : IsPiecewiseConstantOnInterval lam HStar ∧
      (∀ᵐ y ∂volume.restrict (Ioo 0 lam), HStar y = 0 ∨ HStar y = 1) ∧
      (∫ y in (0 : ℝ)..lam, HStar y) = 1 := ⟨hPC, hHStar01, hHStar_mean⟩
  rw [sharpFreeBarEnergy_def]
  split_ifs
  exact EReal.coe_le_coe_iff.mpr hjump_le

/-- **Proposition 2 (`\label{prop2}`, compactness)**: For `λ ≥ 1`, under the quadratic large-`H`
growth condition `\label{eq8}`, any sequence `{H_n}` in `L¹(0, λ)` with uniformly bounded
`I_{ε_n}[H_n]` (`ε_n → 0⁺`) admits an `L¹(0, λ)`-convergent subsequence, and every
subsequential limit point `H_*` belongs to `PC(0, λ)` with `H_* ∈ {0, 1}` a.e. on `(0, λ)` and
`∫_0^λ H_* dy = 1`. -/
theorem proposition_2_compactness {W : ℝ → ℝ} (hW : IsStoredEnergy W)
    (hgrowth : ∃ C M : ℝ, 0 < C ∧ 1 < M ∧ ∀ H, M ≤ H → C * H ^ 2 ≤ inverseStoredEnergy W H)
    {lam : ℝ} (hlam : 1 ≤ lam) {eps : ℕ → ℝ} (heps_pos : ∀ n, 0 < eps n)
    (heps_lim : Tendsto eps atTop (𝓝 0)) {HSeq : ℕ → L1Interval lam}
    {K : ℝ} (hbdd : ∀ n, rescaledFreeBarEnergy W (eps n) lam (HSeq n) ≤ (K : EReal)) :
    (∃ (φ : ℕ → ℕ) (HStar : L1Interval lam),
        StrictMono φ ∧ Tendsto (fun k ↦ HSeq (φ k)) atTop (𝓝 HStar)) ∧
      (∀ (φ : ℕ → ℕ) (HStar : L1Interval lam),
        StrictMono φ → Tendsto (fun k ↦ HSeq (φ k)) atTop (𝓝 HStar) →
          IsPiecewiseConstantOnInterval lam HStar ∧
          (∀ᵐ y ∂volume.restrict (Ioo 0 lam), HStar y = 0 ∨ HStar y = 1) ∧
          (∫ y in (0 : ℝ)..lam, HStar y) = 1) := by
  have hK : 0 ≤ K := by
    have h0 := hbdd 0
    rw [rescaledFreeBarEnergy_def] at h0
    split_ifs at h0
    · exact EReal.coe_nonneg.mp ((EReal.coe_ennreal_nonneg _).trans h0)
    · exact absurd h0 (not_le_of_gt (EReal.coe_lt_top K))
  obtain ⟨φ₀, H₀, hφ₀, hlim₀, hPC₀, h01₀, hmean₀, _⟩ :=
    exists_subseq_tendsto_of_rescaledFreeBarEnergy_bdd hW hgrowth hlam heps_pos heps_lim hK hbdd
  refine ⟨⟨φ₀, H₀, hφ₀, hlim₀⟩, fun φ HStar hφ hlim ↦ ?_⟩
  obtain ⟨ψ, H₁, hψ, hlim₁, hPC₁, h01₁, hmean₁, _⟩ :=
    exists_subseq_tendsto_of_rescaledFreeBarEnergy_bdd hW hgrowth hlam
      (fun k ↦ heps_pos (φ k)) (heps_lim.comp hφ.tendsto_atTop) hK (fun k ↦ hbdd (φ k))
  have heq : HStar = H₁ := tendsto_nhds_unique (hlim.comp hψ.tendsto_atTop) hlim₁
  rw [heq]
  exact ⟨hPC₁, h01₁, hmean₁⟩

/-- **Proposition 2 (`\label{prop2}`, $\Gamma$-`liminf` inequality)**: For `λ ≥ 1`, under the
growth condition `\label{eq8}`, `I[H] ≤ liminf_{n → ∞} I_{ε_n}[H_n]` whenever `ε_n → 0⁺` and
`H_n → H` in `L¹(0, λ)`. -/
theorem sharpFreeBarEnergy_le_liminf {W : ℝ → ℝ} (hW : IsStoredEnergy W)
    (hgrowth : ∃ C M : ℝ, 0 < C ∧ 1 < M ∧ ∀ H, M ≤ H → C * H ^ 2 ≤ inverseStoredEnergy W H)
    {lam : ℝ} (hlam : 1 ≤ lam) {eps : ℕ → ℝ} (heps_pos : ∀ n, 0 < eps n)
    (heps_lim : Tendsto eps atTop (𝓝 0)) {H : L1Interval lam} {HSeq : ℕ → L1Interval lam}
    (hH_lim : Tendsto HSeq atTop (𝓝 H)) :
    sharpFreeBarEnergy W lam H ≤
      liminf (fun n ↦ rescaledFreeBarEnergy W (eps n) lam (HSeq n)) atTop := by
  by_cases htop : liminf (fun n ↦ rescaledFreeBarEnergy W (eps n) lam (HSeq n)) atTop = ⊤
  · rw [htop]; exact le_top
  · refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
    induction y using EReal.rec with
    | bot => exact absurd hy (not_lt_of_ge bot_le)
    | top => exact le_top
    | coe K =>
      have hfreq : ∃ᶠ n in atTop, rescaledFreeBarEnergy W (eps n) lam (HSeq n) < (K : EReal) :=
        frequently_lt_of_liminf_lt
          (hu := isCoboundedUnder_ge_of_le atTop (x := (⊤ : EReal)) (fun _ ↦ le_top)) hy
      obtain ⟨φ, hφ_mono, hφ_lt⟩ := extraction_of_frequently_atTop hfreq
      have hK : 0 ≤ K := by
        have h0 := (hφ_lt 0).le
        rw [rescaledFreeBarEnergy_def] at h0
        split_ifs at h0
        · exact EReal.coe_nonneg.mp ((EReal.coe_ennreal_nonneg _).trans h0)
        · exact absurd h0 (not_le_of_gt (EReal.coe_lt_top K))
      obtain ⟨ψ, HStar, hψ_mono, hlim_sub, _, _, _, hI_le⟩ :=
        exists_subseq_tendsto_of_rescaledFreeBarEnergy_bdd hW hgrowth hlam
          (fun k ↦ heps_pos (φ k)) (heps_lim.comp hφ_mono.tendsto_atTop) hK
          (fun k ↦ (hφ_lt k).le)
      have heq : H = HStar :=
        tendsto_nhds_unique
          ((hH_lim.comp hφ_mono.tendsto_atTop).comp hψ_mono.tendsto_atTop) hlim_sub
      rwa [heq]

end Papers.arxiv_2403_00838
