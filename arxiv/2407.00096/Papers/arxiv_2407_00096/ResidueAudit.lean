module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Alonso-Marroquin, Yaoyue Tang,
   Fatemeh Gharari, M. N. Najafi, "Closed-form solutions for the Salpeter equation",
   arXiv:2407.00096 (v1), https://arxiv.org/abs/2407.00096. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_00096.Defs
public import Papers.arxiv_2407_00096.PropagatorBasic
public import Papers.arxiv_2407_00096.WaveFunctionAndResidues
public import TauCeti.Analysis.Contour.Residue.Basic
public import TauCeti.Analysis.Contour.Cauchy.PrincipalValue.Basic
public import TauCeti.Analysis.Contour.Cauchy.PrincipalValue.On
public import PaperLib.Analysis.Contour.HalfDiscResidue
public import PaperLib.Analysis.SpecialFunctions.ComplexBesselK

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Complex Contour, Residue Audit, and Appendix D Errata (`arXiv:2407.00096v1`)

Formalization of Appendix D (`src/appx6_theorem_of_residues.tex`) and the `Fig. 3` contour
analysis (`src/03_Salpeter_Hamiltonian.tex`, lines 282–294, 307–310): exact simple-pole
residues at `z = ±t`, lower-semicircle detour integrals in both the massless (`m = 0`) and
massive (`m > 0`) regimes, upper-semicircle decay, Cauchy principal value for upper-half-plane
analytic initial data, and verified refutations (`erratum_appx6_*`,
`erratum_avanti_contour_mismatch`) of `eq:Residues_1`, `eq:Residues_4`, `eq:Residues_4_1`,
`eq:Residues_9`, `eq:Residues_10`, and `eq:avantiwave`.

## Source correspondence

In `arXiv:2407.00096v1`:
* `src/appx6_theorem_of_residues.tex`: `eq:Residues_1`–`eq:Residues_10` (lines 45–145).
* `src/03_Salpeter_Hamiltonian.tex`: `eq:avantiwave` (lines 288–292) and `Fig. 3`
  (`Figures/complexPlaneAvanti.pdf`, line 307).
-/

public section

noncomputable section

namespace Papers.arxiv_2407_00096

open Complex Filter MeasureTheory Set Topology
open scoped Real

/-! ### Massless Poles and Residues (`appx6:87-94`, `eq:Residues_4_1`) -/

/-- Exact residue of `masslessPropagatorComplex t z * ψ₀_ext (x - z)` at `z = -t` (`t ≠ 0`):
$\mathrm{Res}_{z=-t} = +\frac{1}{2\pi\mathrm{i}}\psi_0(x + t)$. -/
theorem residue_masslessPropagatorComplex_neg_pole {t : ℝ} (ht : t ≠ 0) (x : ℝ)
    {ψ₀_ext : ℂ → ℂ} (hψ : AnalyticAt ℂ ψ₀_ext ((x : ℂ) + (t : ℂ))) :
    TauCeti.Contour.residue
        (fun z ↦ masslessPropagatorComplex (t : ℂ) z * ψ₀_ext ((x : ℂ) - z)) (-t : ℂ) =
      (1 / (2 * I * (Real.pi : ℂ))) * ψ₀_ext ((x : ℂ) + (t : ℂ)) := by
  let g : ℂ → ℂ :=
    fun z ↦ (I * (t : ℂ) / ((Real.pi : ℂ) * (z - (t : ℂ)))) * ψ₀_ext ((x : ℂ) - z)
  have hden : (-t : ℂ) - (t : ℂ) ≠ 0 := by
    rw [show (-t : ℂ) - (t : ℂ) = ((-2 * t : ℝ) : ℂ) by push_cast; ring]
    exact Complex.ofReal_ne_zero.mpr (by intro h0; apply ht; linarith)
  have hg_an : AnalyticAt ℂ g (-t : ℂ) := by
    have h1 : AnalyticAt ℂ (fun z : ℂ ↦ I * (t : ℂ) / ((Real.pi : ℂ) * (z - (t : ℂ)))) (-t : ℂ) :=
      analyticAt_const.div (analyticAt_const.mul (analyticAt_id.sub analyticAt_const))
        (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hden)
    have h2 : AnalyticAt ℂ (fun z : ℂ ↦ ψ₀_ext ((x : ℂ) - z)) (-t : ℂ) := by
      refine hψ.comp_of_eq (analyticAt_const.sub analyticAt_id) ?_; ring
    exact h1.mul h2
  have hcongr : (fun z ↦ masslessPropagatorComplex (t : ℂ) z * ψ₀_ext ((x : ℂ) - z))
      =ᶠ[𝓝[≠] (-t : ℂ)] fun z ↦ g z / (z - (-t : ℂ)) ^ (0 + 1) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hznt : z - (-t : ℂ) ≠ 0 := sub_ne_zero.mpr hz
    have hzpt : z + (t : ℂ) = z - (-t : ℂ) := by ring
    dsimp only [g]; rw [masslessPropagatorComplex_apply, pow_one]
    rw [show z ^ 2 - (t : ℂ) ^ 2 = (z - (t : ℂ)) * (z - (-t : ℂ)) by ring]
    by_cases hzt : z - (t : ℂ) = 0
    · simp [hzt]
    · have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [hpi, hzt, hznt]
  rw [TauCeti.Contour.residue_congr_nhdsNE hcongr,
    TauCeti.Contour.residue_div_sub_pow_of_analyticAt hg_an 0, iteratedDeriv_zero,
    Nat.factorial_zero, Nat.cast_one, div_one]
  dsimp only [g]
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show (x : ℂ) - (-t : ℂ) = (x : ℂ) + (t : ℂ) by ring]
  rw [show I * (t : ℂ) / ((Real.pi : ℂ) * ((-t : ℂ) - (t : ℂ))) =
      1 / (2 * I * (Real.pi : ℂ)) by
    field_simp [hpi, htC, I_ne_zero]; simp [Complex.I_sq]; ring]

/-- Exact residue of `masslessPropagatorComplex t z * ψ₀_ext (x - z)` at `z = +t` (`t ≠ 0`):
$\mathrm{Res}_{z=+t} = -\frac{1}{2\pi\mathrm{i}}\psi_0(x - t)$ (opposite sign to `eq:Residues_4_1`).
-/
theorem residue_masslessPropagatorComplex_pos_pole {t : ℝ} (ht : t ≠ 0) (x : ℝ)
    {ψ₀_ext : ℂ → ℂ} (hψ : AnalyticAt ℂ ψ₀_ext ((x : ℂ) - (t : ℂ))) :
    TauCeti.Contour.residue
        (fun z ↦ masslessPropagatorComplex (t : ℂ) z * ψ₀_ext ((x : ℂ) - z)) (t : ℂ) =
      -(1 / (2 * I * (Real.pi : ℂ))) * ψ₀_ext ((x : ℂ) - (t : ℂ)) := by
  let g : ℂ → ℂ :=
    fun z ↦ (I * (t : ℂ) / ((Real.pi : ℂ) * (z + (t : ℂ)))) * ψ₀_ext ((x : ℂ) - z)
  have hden : (t : ℂ) + (t : ℂ) ≠ 0 := by
    rw [show (t : ℂ) + (t : ℂ) = ((2 * t : ℝ) : ℂ) by push_cast; ring]
    exact Complex.ofReal_ne_zero.mpr (by intro h0; apply ht; linarith)
  have hg_an : AnalyticAt ℂ g (t : ℂ) := by
    have h1 : AnalyticAt ℂ (fun z : ℂ ↦ I * (t : ℂ) / ((Real.pi : ℂ) * (z + (t : ℂ)))) (t : ℂ) :=
      analyticAt_const.div (analyticAt_const.mul (analyticAt_id.add analyticAt_const))
        (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hden)
    have h2 : AnalyticAt ℂ (fun z : ℂ ↦ ψ₀_ext ((x : ℂ) - z)) (t : ℂ) :=
      hψ.comp_of_eq (analyticAt_const.sub analyticAt_id) rfl
    exact h1.mul h2
  have hcongr : (fun z ↦ masslessPropagatorComplex (t : ℂ) z * ψ₀_ext ((x : ℂ) - z))
      =ᶠ[𝓝[≠] (t : ℂ)] fun z ↦ g z / (z - (t : ℂ)) ^ (0 + 1) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hzt : z - (t : ℂ) ≠ 0 := sub_ne_zero.mpr hz
    dsimp only [g]; rw [masslessPropagatorComplex_apply, pow_one]
    rw [show z ^ 2 - (t : ℂ) ^ 2 = (z + (t : ℂ)) * (z - (t : ℂ)) by ring]
    by_cases hzpt : z + (t : ℂ) = 0
    · simp [hzpt]
    · have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [hpi, hzt, hzpt]
  rw [TauCeti.Contour.residue_congr_nhdsNE hcongr,
    TauCeti.Contour.residue_div_sub_pow_of_analyticAt hg_an 0, iteratedDeriv_zero,
    Nat.factorial_zero, Nat.cast_one, div_one]
  dsimp only [g]
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show I * (t : ℂ) / ((Real.pi : ℂ) * ((t : ℂ) + (t : ℂ))) =
      -(1 / (2 * I * (Real.pi : ℂ))) by
    field_simp [hpi, htC, I_ne_zero]; simp [Complex.I_sq]; ring]

/-- **Refuted source claim (`appx6:91-94`, `eq:Residues_4_1`)**: the claimed positive-sign residue
`+(1 / (2 * I * π)) * ψ₀(x - t)` at `z = +t` is false whenever `ψ₀_ext (x - t) ≠ 0`. -/
theorem erratum_appx6_residue_pos_pole {t x : ℝ} (ht : t ≠ 0) {ψ₀_ext : ℂ → ℂ}
    (hψ : AnalyticAt ℂ ψ₀_ext ((x : ℂ) - (t : ℂ))) (hne : ψ₀_ext ((x : ℂ) - (t : ℂ)) ≠ 0) :
    TauCeti.Contour.residue
        (fun z ↦ masslessPropagatorComplex (t : ℂ) z * ψ₀_ext ((x : ℂ) - z)) (t : ℂ) ≠
      (1 / (2 * I * (Real.pi : ℂ))) * ψ₀_ext ((x : ℂ) - (t : ℂ)) := by
  rw [residue_masslessPropagatorComplex_pos_pole ht x hψ]
  intro h
  have hc : -(1 / (2 * I * (Real.pi : ℂ))) = 1 / (2 * I * (Real.pi : ℂ)) :=
    mul_right_cancel₀ hne (by simpa [neg_mul] using h)
  have h0 : (2 : ℂ) * (1 / (2 * I * (Real.pi : ℂ))) = 0 := by linear_combination -hc
  have hne0 : (1 / (2 * I * (Real.pi : ℂ))) ≠ 0 :=
    one_div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  exact (mul_ne_zero two_ne_zero hne0) h0

/-! ### Massless Lower-Semicircle Detours (`appx6:59-77`, `eq:Residues_3` & `eq:Residues_4`) -/

/-- Counterclockwise lower semicircle integral (`θ ∈ [π, 2π]`, left-to-right below `c`) coincides
with `-lowerSemicircleIntegral c R f`. -/
theorem neg_lowerSemicircleIntegral_eq_pi_twoPi (c R : ℝ) (f : ℂ → ℂ) :
    -TauCeti.Contour.lowerSemicircleIntegral c R f =
      ∫ θ in Real.pi..(2 * Real.pi),
        f ((c : ℂ) + (R : ℂ) * exp (I * (θ : ℂ))) * (I * (R : ℂ) * exp (I * (θ : ℂ))) := by
  rw [TauCeti.Contour.lowerSemicircleIntegral_apply, ← intervalIntegral.integral_neg]
  have hcomp := intervalIntegral.integral_comp_sub_left (fun θ : ℝ ↦
    f ((c : ℂ) + (R : ℂ) * exp (I * (θ : ℂ))) * (I * (R : ℂ) * exp (I * (θ : ℂ)))) (2 * Real.pi)
      (a := 0) (b := Real.pi)
  rw [sub_zero, show 2 * Real.pi - Real.pi = Real.pi by ring] at hcomp
  rw [← hcomp]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hexp : exp (I * ((2 * Real.pi - θ : ℝ) : ℂ)) = exp (-(θ : ℂ) * I) := by
    rw [show I * ((2 * Real.pi - θ : ℝ) : ℂ) =
        (-(θ : ℂ) * I) + (2 * (Real.pi : ℂ) * I) by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [hexp]; ring

private lemma tendsto_lowerSemi_massless_core {c t : ℝ} (ht : t ≠ 0) (hc : c = -t ∨ c = t)
    (x : ℝ) {ψ₀_ext : ℂ → ℂ} (hψ : AnalyticAt ℂ ψ₀_ext ((x : ℂ) - (c : ℂ))) :
    Tendsto (fun eps : ℝ ↦ ∫ θ in Real.pi..(2 * Real.pi),
        masslessPropagatorComplex (t : ℂ) ((c : ℂ) + (eps : ℂ) * exp (I * (θ : ℂ))) *
          ψ₀_ext ((x : ℂ) - ((c : ℂ) + (eps : ℂ) * exp (I * (θ : ℂ)))) *
          (I * (eps : ℂ) * exp (I * (θ : ℂ))))
      (𝓝[>] 0) (𝓝 ((if c = -t then (1 / 2 : ℂ) else (-1 / 2 : ℂ)) *
        ψ₀_ext ((x : ℂ) - (c : ℂ)))) := by
  obtain ⟨δ₀, hδ₀, hψ_an⟩ := Metric.mem_nhds_iff.mp hψ.eventually_analyticAt
  obtain ⟨δ₁, hδ₁, hψ_bd⟩ := Metric.mem_nhds_iff.mp
    (hψ.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one ‖ψ₀_ext ((x : ℂ) - (c : ℂ))‖)))
  let M : ℝ := ‖ψ₀_ext ((x : ℂ) - (c : ℂ))‖ + 1
  let δ : ℝ := min (min δ₀ δ₁) |t|
  have hδ : 0 < δ := lt_min (lt_min hδ₀ hδ₁) (abs_pos.mpr ht)
  let L : ℂ := if c = -t then (1 / (2 * (Real.pi : ℂ))) * ψ₀_ext ((x : ℂ) - (c : ℂ))
    else -(1 / (2 * (Real.pi : ℂ))) * ψ₀_ext ((x : ℂ) - (c : ℂ))
  have h_int_L : ∫ _ in Real.pi..(2 * Real.pi), L =
      (if c = -t then (1 / 2 : ℂ) else (-1 / 2 : ℂ)) * ψ₀_ext ((x : ℂ) - (c : ℂ)) := by
    rw [intervalIntegral.integral_const, show 2 * Real.pi - Real.pi = Real.pi by ring,
      Complex.real_smul]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    dsimp only [L]; split_ifs <;> field_simp [hpi]
  rw [← h_int_L]
  have h_alg : ∀ (eps θ : ℝ), 0 < eps → eps < |t| →
      ((c : ℂ) + (eps : ℂ) * exp (I * (θ : ℂ))) ^ 2 - (t : ℂ) ^ 2 =
        ((eps : ℂ) * exp (I * (θ : ℂ))) * (2 * (c : ℂ) + (eps : ℂ) * exp (I * (θ : ℂ))) ∧
      |t| ≤ ‖2 * (c : ℂ) + (eps : ℂ) * exp (I * (θ : ℂ))‖ := fun eps θ he0 het ↦ by
    refine ⟨by rcases hc with rfl | rfl <;> push_cast <;> ring, ?_⟩
    have h2c : ‖2 * (c : ℂ)‖ = 2 * |t| := by
      rcases hc with rfl | rfl <;> simp [Complex.norm_real, Real.norm_eq_abs]
    have he_n : ‖(eps : ℂ) * exp (I * (θ : ℂ))‖ = eps := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos he0, mul_comm I _,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hrev := norm_sub_norm_le (2 * (c : ℂ)) (-((eps : ℂ) * exp (I * (θ : ℂ))))
    rw [sub_neg_eq_add, norm_neg, h2c, he_n] at hrev
    linarith
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ (1 / Real.pi) * M) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [Ioo_mem_nhdsGT hδ] with eps hε
    have het : eps < |t| := hε.2.trans_le (min_le_right _ _)
    have he0 : eps < δ₀ := (hε.2.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)
    refine Continuous.aestronglyMeasurable ?_
    refine Continuous.mul (Continuous.mul ?_ ?_) (by fun_prop)
    · simp_rw [masslessPropagatorComplex_apply]
      refine continuous_const.div (continuous_const.mul ?_) fun θ ↦ ?_
      · exact ((continuous_const.add (continuous_const.mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))).pow
            2).sub continuous_const
      · obtain ⟨hfac, hnorm⟩ := h_alg eps θ hε.1 het
        refine mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) ?_
        rw [hfac]
        refine mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hε.1.ne')
          (Complex.exp_ne_zero _)) fun h0 ↦ ?_
        have hpos : 0 < |t| := abs_pos.mpr ht
        rw [h0, norm_zero] at hnorm; linarith
    · refine continuous_iff_continuousAt.mpr fun θ ↦ ?_
      have hmem : (x : ℂ) - ((c : ℂ) + (eps : ℂ) * exp (I * (θ : ℂ))) ∈
          Metric.ball ((x : ℂ) - (c : ℂ)) δ₀ := by
        rw [Metric.mem_ball, dist_eq_norm, show ((x : ℂ) - ((c : ℂ) + (eps : ℂ) *
            exp (I * (θ : ℂ)))) - ((x : ℂ) - (c : ℂ)) =
            -((eps : ℂ) * exp (I * (θ : ℂ))) by ring, norm_neg, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hε.1, mul_comm I _, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact he0
      have harg : ContinuousAt (fun φ : ℝ ↦ (x : ℂ) - ((c : ℂ) + (eps : ℂ) * exp (I * (φ : ℂ))))
          θ :=
        continuousAt_const.sub (continuousAt_const.add (continuousAt_const.mul
          (Complex.continuous_exp.continuousAt.comp
            (continuousAt_const.mul Complex.continuous_ofReal.continuousAt))))
      exact ContinuousAt.comp
        (f := fun φ : ℝ ↦ (x : ℂ) - ((c : ℂ) + (eps : ℂ) * exp (I * (φ : ℂ))))
        (hψ_an hmem).continuousAt harg
  · refine eventually_of_mem (Ioo_mem_nhdsGT hδ) fun eps hε ↦ Eventually.of_forall fun θ _ ↦ ?_
    have het : eps < |t| := hε.2.trans_le (min_le_right _ _)
    have he1 : eps < δ₁ := (hε.2.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)
    obtain ⟨hfac, hnorm⟩ := h_alg eps θ hε.1 het
    have hden0 : 2 * (c : ℂ) + (eps : ℂ) * exp (I * (θ : ℂ)) ≠ 0 := fun h0 ↦ by
      have hpos : 0 < |t| := abs_pos.mpr ht; rw [h0, norm_zero] at hnorm; linarith
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hepsC : (eps : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.1.ne'
    have heC : (eps : ℂ) * exp (I * (θ : ℂ)) ≠ 0 :=
      mul_ne_zero hepsC (Complex.exp_ne_zero _)
    have hprod : masslessPropagatorComplex (t : ℂ) ((c : ℂ) + (eps : ℂ) * exp (I * (θ : ℂ))) *
        (I * (eps : ℂ) * exp (I * (θ : ℂ))) =
        -(t : ℂ) / ((Real.pi : ℂ) * (2 * (c : ℂ) + (eps : ℂ) * exp (I * (θ : ℂ)))) := by
      rw [masslessPropagatorComplex_apply, hfac]
      field_simp [hpi, hepsC, heC, hden0]; rw [Complex.I_sq]; ring
    rw [show masslessPropagatorComplex (t : ℂ) ((c : ℂ) + (eps : ℂ) * exp (I * (θ : ℂ))) *
          ψ₀_ext ((x : ℂ) - ((c : ℂ) + (eps : ℂ) * exp (I * (θ : ℂ)))) *
          (I * (eps : ℂ) * exp (I * (θ : ℂ))) =
        (masslessPropagatorComplex (t : ℂ) ((c : ℂ) + (eps : ℂ) * exp (I * (θ : ℂ))) *
          (I * (eps : ℂ) * exp (I * (θ : ℂ)))) *
          ψ₀_ext ((x : ℂ) - ((c : ℂ) + (eps : ℂ) * exp (I * (θ : ℂ)))) by ring,
      hprod, norm_mul]
    have hprop_bd : ‖-(t : ℂ) / ((Real.pi : ℂ) *
        (2 * (c : ℂ) + (eps : ℂ) * exp (I * (θ : ℂ))))‖ ≤ 1 / Real.pi := by
      rw [norm_div, norm_neg, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      calc |t| / (Real.pi * ‖2 * (c : ℂ) + (eps : ℂ) * exp (I * (θ : ℂ))‖)
          ≤ |t| / (Real.pi * |t|) := div_le_div_of_nonneg_left (abs_nonneg t)
            (mul_pos Real.pi_pos (abs_pos.mpr ht))
            (mul_le_mul_of_nonneg_left hnorm Real.pi_pos.le)
        _ = 1 / Real.pi := by field_simp [Real.pi_ne_zero, (abs_pos.mpr ht).ne']
    have hψ_mem : ‖ψ₀_ext ((x : ℂ) - ((c : ℂ) + (eps : ℂ) * exp (I * (θ : ℂ))))‖ ≤ M := by
      refine (hψ_bd ?_).le
      rw [Metric.mem_ball, dist_eq_norm, show ((x : ℂ) - ((c : ℂ) + (eps : ℂ) *
          exp (I * (θ : ℂ)))) - ((x : ℂ) - (c : ℂ)) =
          -((eps : ℂ) * exp (I * (θ : ℂ))) by ring, norm_neg, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hε.1, mul_comm I _, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact he1
    exact mul_le_mul hprop_bd hψ_mem (norm_nonneg _) (by positivity)
  · refine Eventually.of_forall fun θ _ ↦ ?_
    have hlim_arg : Tendsto (fun eps : ℝ ↦
        (x : ℂ) - ((c : ℂ) + (eps : ℂ) * exp (I * (θ : ℂ))))
        (𝓝[>] 0) (𝓝 ((x : ℂ) - (c : ℂ))) := by
      have hc0 : Continuous fun eps : ℝ ↦
          (x : ℂ) - ((c : ℂ) + (eps : ℂ) * exp (I * (θ : ℂ))) := by fun_prop
      simpa using (hc0.tendsto 0).mono_left nhdsWithin_le_nhds
    have hlim_ψ : Tendsto (fun eps : ℝ ↦
        ψ₀_ext ((x : ℂ) - ((c : ℂ) + (eps : ℂ) * exp (I * (θ : ℂ)))))
        (𝓝[>] 0) (𝓝 (ψ₀_ext ((x : ℂ) - (c : ℂ)))) :=
      hψ.continuousAt.tendsto.comp hlim_arg
    have hlim_f : Tendsto (fun eps : ℝ ↦
        -(t : ℂ) / ((Real.pi : ℂ) * (2 * (c : ℂ) + (eps : ℂ) * exp (I * (θ : ℂ)))))
        (𝓝[>] 0) (𝓝 (-(t : ℂ) / ((Real.pi : ℂ) * (2 * (c : ℂ))))) := by
      have hden0 : (Real.pi : ℂ) * (2 * (c : ℂ) + ((0 : ℝ) : ℂ) * exp (I * (θ : ℂ))) ≠ 0 := by
        simp only [Complex.ofReal_zero, zero_mul, add_zero]
        refine mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
          (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr ?_))
        rcases hc with rfl | rfl <;> [exact neg_ne_zero.mpr ht; exact ht]
      have hca : ContinuousAt (fun eps : ℝ ↦
          -(t : ℂ) / ((Real.pi : ℂ) * (2 * (c : ℂ) + (eps : ℂ) * exp (I * (θ : ℂ))))) 0 :=
        continuousAt_const.div (continuousAt_const.mul (continuousAt_const.add
          (Complex.continuous_ofReal.continuousAt.mul continuousAt_const))) hden0
      simpa using hca.tendsto.mono_left nhdsWithin_le_nhds
    have h_eq_L : -(t : ℂ) / ((Real.pi : ℂ) * (2 * (c : ℂ))) * ψ₀_ext ((x : ℂ) - (c : ℂ)) = L := by
      dsimp only [L]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
      rcases hc with rfl | rfl
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; push_cast; field_simp [hpi, htC]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (fun hc0 ↦ ht (by linarith))]
        field_simp [hpi, htC]
    have hev : (fun eps : ℝ ↦
        masslessPropagatorComplex (t : ℂ) ((c : ℂ) + (eps : ℂ) * exp (I * (θ : ℂ))) *
          ψ₀_ext ((x : ℂ) - ((c : ℂ) + (eps : ℂ) * exp (I * (θ : ℂ)))) *
          (I * (eps : ℂ) * exp (I * (θ : ℂ)))) =ᶠ[𝓝[>] 0]
        fun eps : ℝ ↦ -(t : ℂ) / ((Real.pi : ℂ) *
          (2 * (c : ℂ) + (eps : ℂ) * exp (I * (θ : ℂ)))) *
          ψ₀_ext ((x : ℂ) - ((c : ℂ) + (eps : ℂ) * exp (I * (θ : ℂ)))) := by
      filter_upwards [Ioo_mem_nhdsGT (abs_pos.mpr ht)] with eps hε
      obtain ⟨hfac, hnorm⟩ := h_alg eps θ hε.1 hε.2
      have hden0 : 2 * (c : ℂ) + (eps : ℂ) * exp (I * (θ : ℂ)) ≠ 0 := fun h0 ↦ by
        have hpos : 0 < |t| := abs_pos.mpr ht; rw [h0, norm_zero] at hnorm; linarith
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hepsC : (eps : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.1.ne'
      have heC : (eps : ℂ) * exp (I * (θ : ℂ)) ≠ 0 :=
        mul_ne_zero hepsC (Complex.exp_ne_zero _)
      rw [show masslessPropagatorComplex (t : ℂ) ((c : ℂ) + (eps : ℂ) * exp (I * (θ : ℂ))) *
          ψ₀_ext ((x : ℂ) - ((c : ℂ) + (eps : ℂ) * exp (I * (θ : ℂ)))) *
          (I * (eps : ℂ) * exp (I * (θ : ℂ))) =
        (masslessPropagatorComplex (t : ℂ) ((c : ℂ) + (eps : ℂ) * exp (I * (θ : ℂ))) *
          (I * (eps : ℂ) * exp (I * (θ : ℂ)))) *
          ψ₀_ext ((x : ℂ) - ((c : ℂ) + (eps : ℂ) * exp (I * (θ : ℂ)))) by ring,
        masslessPropagatorComplex_apply, hfac]
      congr 1; field_simp [hpi, hepsC, heC, hden0]; rw [Complex.I_sq]; ring
    exact (h_eq_L ▸ (hlim_f.mul hlim_ψ)).congr' hev.symm

/-- Massless lower-semicircle detour integral around `z = -t` (`appx6:59-69`, `eq:Residues_3`):
$\lim_{\varepsilon \to 0^+} \int_{C_\varepsilon^1} G(z, t)\psi_0(x - z)\,\mathrm{d}z =
+\frac{1}{2}\psi_0(x + t)$. -/
theorem tendsto_lowerSemi_masslessPropagator_neg {t : ℝ} (ht : t ≠ 0) (x : ℝ)
    {ψ₀_ext : ℂ → ℂ} (hψ : AnalyticAt ℂ ψ₀_ext ((x : ℂ) + (t : ℂ))) :
    Tendsto (fun eps : ℝ ↦ -TauCeti.Contour.lowerSemicircleIntegral (-t) eps
        (fun z ↦ masslessPropagatorComplex (t : ℂ) z * ψ₀_ext ((x : ℂ) - z)))
      (𝓝[>] 0) (𝓝 ((1 / 2 : ℂ) * ψ₀_ext ((x : ℂ) + (t : ℂ)))) := by
  simp_rw [neg_lowerSemicircleIntegral_eq_pi_twoPi]
  have hψ' : AnalyticAt ℂ ψ₀_ext ((x : ℂ) - ((-t : ℝ) : ℂ)) := by simpa [sub_neg_eq_add] using hψ
  simpa [sub_neg_eq_add] using tendsto_lowerSemi_massless_core ht (Or.inl rfl) x hψ'

/-- Massless lower-semicircle detour integral around `z = +t` (`appx6:70-77`, repaired `-` sign):
$\lim_{\varepsilon \to 0^+} \int_{C_\varepsilon^2} G(z, t)\psi_0(x - z)\,\mathrm{d}z =
-\frac{1}{2}\psi_0(x - t)$. -/
theorem tendsto_lowerSemi_masslessPropagator_pos {t : ℝ} (ht : t ≠ 0) (x : ℝ)
    {ψ₀_ext : ℂ → ℂ} (hψ : AnalyticAt ℂ ψ₀_ext ((x : ℂ) - (t : ℂ))) :
    Tendsto (fun eps : ℝ ↦ -TauCeti.Contour.lowerSemicircleIntegral t eps
        (fun z ↦ masslessPropagatorComplex (t : ℂ) z * ψ₀_ext ((x : ℂ) - z)))
      (𝓝[>] 0) (𝓝 (-(1 / 2 : ℂ) * ψ₀_ext ((x : ℂ) - (t : ℂ)))) := by
  simp_rw [neg_lowerSemicircleIntegral_eq_pi_twoPi]
  have hne : t ≠ -t := fun h ↦ ht (by linarith)
  simpa [hne, neg_div] using tendsto_lowerSemi_massless_core ht (Or.inr rfl) x hψ

/-- **Refuted source claim (`appx6:74-77`, `eq:Residues_4`)**: the lower-semicircle limit around
`+t`
equals `-(1/2) * ψ₀_ext (x - t)`, not `+(1/2) * ψ₀_ext (x - t)` when `ψ₀_ext (x - t) ≠ 0`. -/
theorem erratum_appx6_lowerSemi_pos_pole {t x : ℝ} (ht : t ≠ 0) {ψ₀_ext : ℂ → ℂ}
    (hψ : AnalyticAt ℂ ψ₀_ext ((x : ℂ) - (t : ℂ))) (hne : ψ₀_ext ((x : ℂ) - (t : ℂ)) ≠ 0) :
    ¬ Tendsto (fun eps : ℝ ↦ -TauCeti.Contour.lowerSemicircleIntegral t eps
        (fun z ↦ masslessPropagatorComplex (t : ℂ) z * ψ₀_ext ((x : ℂ) - z)))
      (𝓝[>] 0) (𝓝 ((1 / 2 : ℂ) * ψ₀_ext ((x : ℂ) - (t : ℂ)))) := by
  intro hbad
  have heq := tendsto_nhds_unique (tendsto_lowerSemi_masslessPropagator_pos ht x hψ) hbad
  have hc : -(1 / 2 : ℂ) = (1 / 2 : ℂ) := mul_right_cancel₀ hne (by simpa [neg_mul] using heq)
  norm_num at hc

/-! ### Upper Semicircle Decay, UHP Cauchy PV (`dslope`), and `Fig. 3` Contour Audit -/

/-- Upper-semicircle arc decay (`appx6:78-83`, `eq:Residues_5`): if `‖ψ₀_ext (x - z)‖ ≤ M` along
the upper half-plane, then `upperSemicircleIntegral 0 R (G(·, t) * ψ₀_ext (x - ·)) → 0`. -/
theorem tendsto_upperSemicircle_masslessPropagator (t x : ℝ) {ψ₀_ext : ℂ → ℂ} {M : ℝ}
    (hM : ∀ z : ℂ, 0 ≤ z.im → ‖ψ₀_ext ((x : ℂ) - z)‖ ≤ M) :
    Tendsto (fun R : ℝ ↦ TauCeti.Contour.upperSemicircleIntegral 0 R
        (fun z ↦ masslessPropagatorComplex (t : ℂ) z * ψ₀_ext ((x : ℂ) - z)))
      atTop (𝓝 0) := by
  let B : ℝ → ℝ := fun R ↦ (|t| / (Real.pi * (R ^ 2 - t ^ 2))) * max M 0
  refine TauCeti.Contour.tendsto_upperSemicircleIntegral_of_tendsto_mul_atTop (M := B)
    (eventually_ge_atTop 0) ?_ ?_
  · filter_upwards [eventually_gt_atTop (|t| + 1)] with R hR θ hθ
    have hRt : |t| < R := by linarith
    have hR0 : 0 < R := lt_of_le_of_lt (abs_nonneg t) hRt
    have hz_im : 0 ≤ ((0 : ℂ) + (R : ℂ) * exp ((θ : ℂ) * I)).im := by
      rw [zero_add, show (R : ℂ) * exp ((θ : ℂ) * I) =
        ((R : ℂ) * Real.cos θ) + I * ((R : ℂ) * Real.sin θ) by
        rw [Complex.exp_mul_I]; push_cast; ring]
      simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, mul_zero, add_zero,
        zero_add, sub_zero]
      exact mul_nonneg hR0.le (Real.sin_nonneg_of_mem_Icc ⟨hθ.1, hθ.2⟩)
    have hzn : ‖(0 : ℂ) + (R : ℂ) * exp ((θ : ℂ) * I)‖ = R := by
      rw [zero_add, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR0,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hsq_pos : 0 < R ^ 2 - t ^ 2 := by
      rw [sub_pos]; nlinarith [sq_abs t, abs_nonneg t]
    have hsq_le : R ^ 2 - t ^ 2 ≤ ‖((0 : ℂ) + (R : ℂ) * exp ((θ : ℂ) * I)) ^ 2 - (t : ℂ) ^ 2‖ := by
      have hrev := norm_sub_norm_le (((0 : ℂ) + (R : ℂ) * exp ((θ : ℂ) * I)) ^ 2) ((t : ℂ) ^ 2)
      rwa [norm_pow, hzn, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hrev
    rw [norm_mul, masslessPropagatorComplex_apply, norm_div, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    refine mul_le_mul (div_le_div_of_nonneg_left (abs_nonneg t)
      (mul_pos Real.pi_pos hsq_pos) (mul_le_mul_of_nonneg_left hsq_le Real.pi_pos.le))
      ((hM _ hz_im).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
  · have hlim : Tendsto (fun R : ℝ ↦ (|t| * max M 0 / Real.pi) * (R / (R ^ 2 - t ^ 2)))
        atTop (𝓝 ((|t| * max M 0 / Real.pi) * 0)) := by
      refine tendsto_const_nhds.mul ?_
      have heq : (fun R : ℝ ↦ R / (R ^ 2 - t ^ 2)) =ᶠ[atTop]
          fun R : ℝ ↦ R⁻¹ / (1 - (t / R) ^ 2) := by
        filter_upwards [eventually_gt_atTop (|t| + 1)] with R hR
        have hR0 : R ≠ 0 := by linarith [abs_nonneg t]
        field_simp [hR0]
      refine Tendsto.congr' heq.symm ?_
      rw [show (0 : ℝ) = 0 / (1 - 0 ^ 2) by ring]
      refine tendsto_inv_atTop_zero.div (tendsto_const_nhds.sub
        ((tendsto_const_nhds.div_atTop tendsto_id).pow 2)) (by norm_num)
    rw [mul_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with R _
    dsimp only [B]; field_simp [Real.pi_ne_zero]

/-- Exact principal value of `(z - c)⁻¹` along `[-R, R]` for `|c| < R`:
$\mathrm{PV}\int_{-R}^R \frac{\mathrm{d}y}{y - c} = \ln\frac{R - c}{R + c}$. -/
theorem hasCauchyPVAt_inv_sub_real {c R : ℝ} (hc : |c| < R) :
    TauCeti.Contour.HasCauchyPVAt (fun y : ℝ ↦ (y : ℂ)) (-R) R
      (fun z ↦ (z - (c : ℂ))⁻¹) (c : ℂ) ((Real.log ((R - c) / (R + c)) : ℝ) : ℂ) := by
  have hc_lt : -R < c ∧ c < R := abs_lt.mp hc
  have hRc : 0 < R - |c| := sub_pos.mpr hc
  have hder : ∀ y : ℝ, deriv (fun s : ℝ ↦ (s : ℂ)) y = 1 := fun y ↦
    Complex.ofRealCLM.hasDerivAt.deriv
  rw [TauCeti.Contour.hasCauchyPVAt_iff]
  simp_rw [hder, mul_one]
  let g : ℝ → ℝ → ℂ := fun eps y ↦
    if ‖(y : ℂ) - (c : ℂ)‖ > eps then ((y : ℂ) - (c : ℂ))⁻¹ else 0
  have hint_fn : ∀ eps : ℝ, 0 < eps → IntervalIntegrable (g eps) volume (-R) R :=
    fun eps heps ↦ by
      refine (intervalIntegrable_const (c := eps⁻¹)).mono_fun' ?_ (Eventually.of_forall fun y ↦ ?_)
      · have hm : Measurable fun y : ℝ ↦ ‖(y : ℂ) - (c : ℂ)‖ :=
          (Complex.continuous_ofReal.sub continuous_const).norm.measurable
        exact (Measurable.ite (measurableSet_lt measurable_const hm)
          ((Complex.continuous_ofReal.sub continuous_const).measurable.inv)
          measurable_const).aestronglyMeasurable
      · dsimp only [g]; split_ifs with hgt
        · rw [norm_inv]; exact inv_anti₀ heps hgt.le
        · rw [norm_zero]; exact (inv_pos.mpr heps).le
  refine ⟨eventually_nhdsWithin_of_forall fun eps heps ↦ hint_fn eps heps, ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hRc] with eps hε
  have heps : 0 < eps := hε.1
  have he_lt : eps < R - |c| := hε.2
  have hec : |c| + eps < R := by linarith
  have hc1 : -R < c - eps := by linarith [neg_abs_le c]
  have hc2 : c + eps < R := by linarith [le_abs_self c]
  have hR_le : -R ≤ R := by linarith [hc_lt.1, hc_lt.2]
  have hint : IntervalIntegrable (g eps) volume (-R) R := hint_fn eps heps
  have hi1 := hint.mono_set (uIcc_subset_uIcc_left (by
    rw [uIcc_of_le hR_le]; exact ⟨hc1.le, by linarith⟩))
  have hi2 := hint.mono_set (uIcc_subset_uIcc
    (by rw [uIcc_of_le hR_le]; exact ⟨hc1.le, by linarith⟩)
    (by rw [uIcc_of_le hR_le]; exact ⟨by linarith, hc2.le⟩))
  have hi3 := hint.mono_set (uIcc_subset_uIcc_right (by
    rw [uIcc_of_le hR_le]; exact ⟨by linarith, hc2.le⟩))
  have hsplit : ∫ y in (-R)..R, g eps y =
      (∫ y in (-R)..(c - eps), g eps y) + (∫ y in (c - eps)..(c + eps), g eps y) +
        ∫ y in (c + eps)..R, g eps y := by
    symm
    rw [intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
      intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3]
  have hnorm_yc : ∀ y : ℝ, ‖(y : ℂ) - (c : ℂ)‖ = |y - c| := fun y ↦ by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hmid : ∫ y in (c - eps)..(c + eps), g eps y = 0 := by
    trans ∫ _y in (c - eps)..(c + eps), (0 : ℂ)
    · refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [uIcc_of_le (by linarith : c - eps ≤ c + eps)] at hy
      dsimp only [g]
      rw [hnorm_yc, ite_eq_right
        (not_lt.mpr (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩))]
    · exact intervalIntegral.integral_zero
  have hleft : ∫ y in (-R)..(c - eps), g eps y = ((Real.log (eps / (R + c)) : ℝ) : ℂ) := by
    have hae : ∀ᵐ y ∂volume, y ∈ uIoc (-R) (c - eps) →
        g eps y = (((y - c : ℝ)⁻¹ : ℝ) : ℂ) := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (c - eps))] with y hy hmem
      rw [uIoc_of_le hc1.le] at hmem
      have hlt : y < c - eps := lt_of_le_of_ne hmem.2 hy
      dsimp only [g]; rw [hnorm_yc, ite_eq_left_iff.mpr fun h ↦ absurd (by
        rw [abs_of_neg (by linarith)]; linarith : eps < |y - c|) h]
      push_cast; rfl
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_ofReal]
    have hcomp := intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u⁻¹) c
      (a := -R) (b := c - eps)
    rw [show c - eps - c = -eps by ring] at hcomp
    rw [hcomp, integral_inv (fun h0 ↦ by
      rw [uIcc_of_le (by linarith : -R - c ≤ -eps)] at h0; linarith [h0.2])]
    have h1 : -R - c ≠ 0 := by linarith
    have h2 : R + c ≠ 0 := by linarith
    congr 2; field_simp [h1, h2]; ring
  have hright : ∫ y in (c + eps)..R, g eps y = ((Real.log ((R - c) / eps) : ℝ) : ℂ) := by
    have hae : ∀ᵐ y ∂volume, y ∈ uIoc (c + eps) R →
        g eps y = (((y - c : ℝ)⁻¹ : ℝ) : ℂ) := by
      filter_upwards with y hmem
      rw [uIoc_of_le hc2.le] at hmem
      have hgt : c + eps < y := hmem.1
      dsimp only [g]; rw [hnorm_yc, ite_eq_left_iff.mpr fun h ↦ absurd (by
        rw [abs_of_pos (by linarith)]; linarith : eps < |y - c|) h]
      push_cast; rfl
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_ofReal]
    have hcomp := intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u⁻¹) c
      (a := c + eps) (b := R)
    rw [show c + eps - c = eps by ring] at hcomp
    rw [hcomp, integral_inv (fun h0 ↦ by
      rw [uIcc_of_le (by linarith : eps ≤ R - c)] at h0; linarith [h0.1])]
  rw [hsplit, hmid, add_zero, hleft, hright, ← Complex.ofReal_add,
    ← Real.log_mul (div_pos heps (by linarith)).ne' (div_pos (by linarith) heps).ne']
  congr 2; field_simp

/-- Upper-semicircle limit of `(z - c)⁻¹` centered at `0` for `c : ℝ`:
$\lim_{R \to \infty} \int_{C_R^+} \frac{\mathrm{d}z}{z - c} = \mathrm{i}\pi$. -/
theorem tendsto_upperSemicircleIntegral_inv_sub_ofReal (c : ℝ) :
    Tendsto (fun R : ℝ ↦ TauCeti.Contour.upperSemicircleIntegral 0 R
        (fun z ↦ (z - (c : ℂ))⁻¹))
      atTop (𝓝 ((Real.pi : ℂ) * I)) := by
  have hdiff : Tendsto (fun R : ℝ ↦ TauCeti.Contour.upperSemicircleIntegral 0 R
      (fun z ↦ (z - (c : ℂ))⁻¹ - z⁻¹)) atTop (𝓝 0) := by
    refine TauCeti.Contour.tendsto_upperSemicircleIntegral_of_tendsto_mul_atTop
      (M := fun R ↦ |c| / (R * (R - |c|))) (eventually_ge_atTop 0) ?_ ?_
    · filter_upwards [eventually_gt_atTop (|c| + 1)] with R hR θ _
      have hRc : 0 < R - |c| := by linarith
      have hR0 : 0 < R := by linarith [abs_nonneg c]
      let z : ℂ := (0 : ℂ) + (R : ℂ) * exp ((θ : ℂ) * I)
      have hzn : ‖z‖ = R := by
        dsimp only [z]; rw [zero_add, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hR0, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hzn; linarith
      have hzc_le : R - |c| ≤ ‖z - (c : ℂ)‖ := by
        have hrev := norm_sub_norm_le z (c : ℂ)
        rwa [hzn, Complex.norm_real, Real.norm_eq_abs] at hrev
      have hzc0 : z - (c : ℂ) ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hzc_le; linarith
      change ‖(z - (c : ℂ))⁻¹ - z⁻¹‖ ≤ |c| / (R * (R - |c|))
      rw [show (z - (c : ℂ))⁻¹ - z⁻¹ = (c : ℂ) / (z * (z - (c : ℂ))) by
        field_simp [hz0, hzc0]; ring, norm_div, norm_mul, hzn, Complex.norm_real,
        Real.norm_eq_abs]
      exact div_le_div_of_nonneg_left (abs_nonneg c) (mul_pos hR0 hRc)
        (mul_le_mul_of_nonneg_left hzc_le hR0.le)
    · have heq : (fun R : ℝ ↦ R * (|c| / (R * (R - |c|)))) =ᶠ[atTop]
          fun R : ℝ ↦ |c| / (R - |c|) := by
        filter_upwards [eventually_gt_atTop (|c| + 1)] with R hR
        have hR0 : R ≠ 0 := by linarith [abs_nonneg c]
        field_simp [hR0]
      refine Tendsto.congr' heq.symm ?_
      have hsub : Tendsto (fun R : ℝ ↦ R - |c|) atTop atTop := by
        simpa [sub_eq_add_neg] using tendsto_id.atTop_add (tendsto_const_nhds (x := -|c|))
      exact tendsto_const_nhds.div_atTop hsub
  have hsub : (fun R : ℝ ↦ TauCeti.Contour.upperSemicircleIntegral 0 R
        (fun z ↦ (z - (c : ℂ))⁻¹)) =ᶠ[atTop]
      fun R : ℝ ↦ TauCeti.Contour.upperSemicircleIntegral 0 R
          (fun z ↦ (z - (c : ℂ))⁻¹ - z⁻¹) + (Real.pi : ℂ) * I := by
    filter_upwards [eventually_gt_atTop (|c| + 1)] with R hR
    have hR0 : 0 < R := by linarith [abs_nonneg c]
    have hc1 : Continuous fun θ : ℝ ↦
        (((0 : ℂ) + (R : ℂ) * exp ((θ : ℂ) * I) - (c : ℂ))⁻¹) *
          ((R : ℂ) * I * exp ((θ : ℂ) * I)) := by
      refine Continuous.mul (Continuous.inv₀ (by fun_prop) fun θ h0 ↦ ?_) (by fun_prop)
      have hrev := norm_sub_norm_le ((0 : ℂ) + (R : ℂ) * exp ((θ : ℂ) * I)) (c : ℂ)
      rw [h0, norm_zero, zero_add, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR0,
        Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at hrev
      linarith
    have hc2 : Continuous fun θ : ℝ ↦
        (((0 : ℂ) + (R : ℂ) * exp ((θ : ℂ) * I))⁻¹) * ((R : ℂ) * I * exp ((θ : ℂ) * I)) := by
      refine Continuous.mul (Continuous.inv₀ (by fun_prop) fun θ h0 ↦ ?_) (by fun_prop)
      have hzn : ‖(0 : ℂ) + (R : ℂ) * exp ((θ : ℂ) * I)‖ = R := by
        rw [zero_add, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR0,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [h0, norm_zero] at hzn; linarith
    have hpiI := TauCeti.Contour.upperSemicircleIntegral_inv_sub_eq_pi_mul_I 0 hR0
    simp only [Complex.ofReal_zero, sub_zero] at hpiI
    rw [← hpiI, TauCeti.Contour.upperSemicircleIntegral_apply,
      TauCeti.Contour.upperSemicircleIntegral_apply,
      TauCeti.Contour.upperSemicircleIntegral_apply]
    simp only [Complex.ofReal_zero, sub_mul]
    rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      sub_add_cancel]
  simpa using (hdiff.add tendsto_const_nhds).congr' hsub.symm

/-- Deformed open contour $C$ of `Fig. 3` (`appx6:51`, `eq:Residues_2`) along $[-R, R]$ avoiding
$\pm t$ via lower semicircles of radius $\varepsilon > 0$. -/
def avantiContourIntegral (t R eps : ℝ) (f : ℂ → ℂ) : ℂ :=
  (∫ y in (-R)..(-t - eps), f (y : ℂ)) +
    (-TauCeti.Contour.lowerSemicircleIntegral (-t) eps f) +
    (∫ y in (-t + eps)..(t - eps), f (y : ℂ)) +
    (-TauCeti.Contour.lowerSemicircleIntegral t eps f) +
    (∫ y in (t + eps)..R, f (y : ℂ))

theorem avantiContourIntegral_def :
    avantiContourIntegral = fun t R eps f ↦
      (∫ y in (-R)..(-t - eps), f (y : ℂ)) +
        (-TauCeti.Contour.lowerSemicircleIntegral (-t) eps f) +
        (∫ y in (-t + eps)..(t - eps), f (y : ℂ)) +
        (-TauCeti.Contour.lowerSemicircleIntegral t eps f) +
        (∫ y in (t + eps)..R, f (y : ℂ)) := by rfl

@[simp]
theorem avantiContourIntegral_apply (t R eps : ℝ) (f : ℂ → ℂ) :
    avantiContourIntegral t R eps f =
      (∫ y in (-R)..(-t - eps), f (y : ℂ)) +
        (-TauCeti.Contour.lowerSemicircleIntegral (-t) eps f) +
        (∫ y in (-t + eps)..(t - eps), f (y : ℂ)) +
        (-TauCeti.Contour.lowerSemicircleIntegral t eps f) +
        (∫ y in (t + eps)..R, f (y : ℂ)) := by rfl

private lemma uhp_dslope_split {t x : ℝ} (_ht : t ≠ 0) (ψ₀_ext : ℂ → ℂ) :
    let ψ : ℂ → ℂ := fun z ↦ ψ₀_ext ((x : ℂ) - z)
    let g : ℂ → ℂ := fun z ↦
      (I / (2 * (Real.pi : ℂ))) * (dslope ψ (t : ℂ) z - dslope ψ (-t : ℂ) z)
    let rPos : ℂ := -(1 / (2 * I * (Real.pi : ℂ))) * ψ₀_ext ((x : ℂ) - (t : ℂ))
    let rNeg : ℂ := (1 / (2 * I * (Real.pi : ℂ))) * ψ₀_ext ((x : ℂ) + (t : ℂ))
    ∀ z : ℂ, z ≠ (t : ℂ) → z ≠ (-t : ℂ) →
      masslessPropagatorComplex (t : ℂ) z * ψ z =
        g z + rPos * (z - (t : ℂ))⁻¹ + rNeg * (z - (-t : ℂ))⁻¹ := by
  intro ψ g rPos rNeg z hzt hznt
  have hz1 : z - (t : ℂ) ≠ 0 := sub_ne_zero.mpr hzt
  have hz2 : z - (-t : ℂ) ≠ 0 := sub_ne_zero.mpr hznt
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : (I / (2 * (Real.pi : ℂ))) = -(1 / (2 * I * (Real.pi : ℂ))) := by
    field_simp [hpi, I_ne_zero]; simp [Complex.I_sq]
  have h1 : dslope ψ (t : ℂ) z = (ψ z - ψ (t : ℂ)) * (z - (t : ℂ))⁻¹ := by
    rw [dslope_of_ne ψ hzt, slope_def_field, div_eq_mul_inv]
  have h2 : dslope ψ (-t : ℂ) z = (ψ z - ψ (-t : ℂ)) * (z - (-t : ℂ))⁻¹ := by
    rw [dslope_of_ne ψ hznt, slope_def_field, div_eq_mul_inv]
  dsimp only [g, rPos, rNeg]
  rw [h1, h2, masslessPropagatorComplex_apply]
  have hψt : ψ (t : ℂ) = ψ₀_ext ((x : ℂ) - (t : ℂ)) := rfl
  have hψnt : ψ (-t : ℂ) = ψ₀_ext ((x : ℂ) + (t : ℂ)) := by dsimp [ψ]; rw [sub_neg_eq_add]
  rw [hψt, hψnt, ← hI]
  have hzsq : z ^ 2 - (t : ℂ) ^ 2 = (z - (t : ℂ)) * (z - (-t : ℂ)) := by ring
  rw [hzsq]; field_simp [hpi, I_ne_zero, hz1, hz2]; simp only [Complex.I_sq]; ring

/-- Repaired upper-half-plane analytic Cauchy PV and `Fig. 3` contour theorem (`appx6:45-95`,
`eq:Residues_1`, `eq:avantiwave`): when `ψ₀_ext (x - z)` is holomorphic on an open set `U`
containing `{0 ≤ z.im}` and uniformly bounded on `{0 ≤ z.im}`,
(1) for every `R > t`, `CauchyPVExists` holds on `[-R, R]`,
(2) $\lim_{R \to \infty} \mathrm{PV}\int_{-R}^R G(y, t)\psi_0(x - y)\,\mathrm{d}y =
\frac{1}{2}(\psi_0(x + t) - \psi_0(x - t))$, and
(3) the `Fig. 3` open contour `avantiContourIntegral` converges to $\psi_0(x + t) - \psi_0(x - t)$.
-/
theorem pv_massless_uhp_analytic {t x : ℝ} (ht : 0 < t) {U : Set ℂ} (hU : IsOpen U)
    (hsub : {z : ℂ | 0 ≤ z.im} ⊆ U) {ψ₀_ext : ℂ → ℂ}
    (hψ : DifferentiableOn ℂ (fun z ↦ ψ₀_ext ((x : ℂ) - z)) U) {M : ℝ}
    (hM : ∀ z : ℂ, 0 ≤ z.im → ‖ψ₀_ext ((x : ℂ) - z)‖ ≤ M) :
    (∀ R : ℝ, t < R →
      TauCeti.Contour.CauchyPVExists (fun y : ℝ ↦ (y : ℂ)) (-R) R
        (fun z ↦ masslessPropagatorComplex (t : ℂ) z * ψ₀_ext ((x : ℂ) - z))) ∧
    Tendsto (fun R : ℝ ↦ TauCeti.Contour.cauchyPV (fun y : ℝ ↦ (y : ℂ)) (-R) R
        (fun z ↦ masslessPropagatorComplex (t : ℂ) z * ψ₀_ext ((x : ℂ) - z)))
      atTop (𝓝 ((1 / 2 : ℂ) * (ψ₀_ext ((x : ℂ) + (t : ℂ)) - ψ₀_ext ((x : ℂ) - (t : ℂ))))) ∧
    (∀ R : ℝ, t < R →
      Tendsto (fun eps : ℝ ↦ avantiContourIntegral t R eps
          (fun z ↦ masslessPropagatorComplex (t : ℂ) z * ψ₀_ext ((x : ℂ) - z)))
        (𝓝[>] 0)
        (𝓝 (TauCeti.Contour.cauchyPV (fun y : ℝ ↦ (y : ℂ)) (-R) R
            (fun z ↦ masslessPropagatorComplex (t : ℂ) z * ψ₀_ext ((x : ℂ) - z)) +
          (1 / 2 : ℂ) * ψ₀_ext ((x : ℂ) + (t : ℂ)) -
          (1 / 2 : ℂ) * ψ₀_ext ((x : ℂ) - (t : ℂ))))) ∧
    Tendsto (fun R : ℝ ↦ TauCeti.Contour.cauchyPV (fun y : ℝ ↦ (y : ℂ)) (-R) R
          (fun z ↦ masslessPropagatorComplex (t : ℂ) z * ψ₀_ext ((x : ℂ) - z)) +
        (1 / 2 : ℂ) * ψ₀_ext ((x : ℂ) + (t : ℂ)) -
        (1 / 2 : ℂ) * ψ₀_ext ((x : ℂ) - (t : ℂ)))
      atTop (𝓝 (ψ₀_ext ((x : ℂ) + (t : ℂ)) - ψ₀_ext ((x : ℂ) - (t : ℂ)))) := by
  let ψ : ℂ → ℂ := fun z ↦ ψ₀_ext ((x : ℂ) - z)
  let g : ℂ → ℂ := fun z ↦
    (I / (2 * (Real.pi : ℂ))) * (dslope ψ (t : ℂ) z - dslope ψ (-t : ℂ) z)
  let rPos : ℂ := -(1 / (2 * I * (Real.pi : ℂ))) * ψ₀_ext ((x : ℂ) - (t : ℂ))
  let rNeg : ℂ := (1 / (2 * I * (Real.pi : ℂ))) * ψ₀_ext ((x : ℂ) + (t : ℂ))
  let F : ℂ → ℂ := fun z ↦ masslessPropagatorComplex (t : ℂ) z * ψ₀_ext ((x : ℂ) - z)
  have htU : (t : ℂ) ∈ U := hsub (by simp)
  have hntU : (-t : ℂ) ∈ U := hsub (by simp)
  have hg_diff : DifferentiableOn ℂ g U := by
    have hd1 : DifferentiableOn ℂ (dslope ψ (t : ℂ)) U :=
      (Complex.differentiableOn_dslope (hU.mem_nhds htU)).mpr hψ
    have hd2 : DifferentiableOn ℂ (dslope ψ (-t : ℂ)) U :=
      (Complex.differentiableOn_dslope (hU.mem_nhds hntU)).mpr hψ
    exact (hd1.sub hd2).const_mul (I / (2 * (Real.pi : ℂ)))
  have hder : ∀ y : ℝ, deriv (fun s : ℝ ↦ (s : ℂ)) y = 1 := fun y ↦
    Complex.ofRealCLM.hasDerivAt.deriv
  have hpv_R : ∀ R : ℝ, t < R → TauCeti.Contour.HasCauchyPV (fun y : ℝ ↦ (y : ℂ)) (-R) R F
      (TauCeti.Contour.horizSegmentIntegral 0 R g +
        rPos * ((Real.log ((R - t) / (R + t)) : ℝ) : ℂ) +
        rNeg * ((Real.log ((R + t) / (R - t)) : ℝ) : ℂ)) := fun R hRt ↦ by
    have hg_cont : ContinuousOn (fun y : ℝ ↦ g (y : ℂ)) (uIcc (-R) R) :=
      hg_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn fun y _ ↦ hsub (by simp)
    have hg_int : IntervalIntegrable (fun y : ℝ ↦ g (y : ℂ) * deriv (fun s : ℝ ↦ (s : ℂ)) y)
        volume (-R) R := by
      simp_rw [hder, mul_one]; exact hg_cont.intervalIntegrable
    have hPVg : TauCeti.Contour.HasCauchyPV (fun y : ℝ ↦ (y : ℂ)) (-R) R g
        (TauCeti.Contour.horizSegmentIntegral 0 R g) := by
      simpa [TauCeti.Contour.horizSegmentIntegral_apply, hder, mul_one] using
        TauCeti.Contour.HasCauchyPV.of_integrable hg_int
    have hPV1 := ((hasCauchyPVAt_inv_sub_real (c := t) (R := R)
      (by rwa [abs_of_pos ht])).hasCauchyPV.const_mul rPos)
    have hPV2 := ((hasCauchyPVAt_inv_sub_real (c := -t) (R := R)
      (by rwa [abs_neg, abs_of_pos ht])).hasCauchyPV.const_mul rNeg)
    rw [show R - (-t) = R + t by ring, show R + (-t) = R - t by ring] at hPV2
    simp_rw [Complex.ofReal_neg] at hPV2
    have hsum := (hPVg.add hPV1).add hPV2
    refine hsum.congr_along_curve_off {(t : ℂ), (-t : ℂ)} fun y _ hy ↦ ?_
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    exact (uhp_dslope_split ht.ne' ψ₀_ext (y : ℂ) hy.1 hy.2).symm
  have hPV_val : ∀ R : ℝ, t < R →
      TauCeti.Contour.cauchyPV (fun y : ℝ ↦ (y : ℂ)) (-R) R F =
        TauCeti.Contour.horizSegmentIntegral 0 R g +
          rPos * ((Real.log ((R - t) / (R + t)) : ℝ) : ℂ) +
          rNeg * ((Real.log ((R + t) / (R - t)) : ℝ) : ℂ) :=
    fun R hRt ↦ (hpv_R R hRt).cauchyPV_eq
  have hlim_pv : Tendsto (fun R : ℝ ↦ TauCeti.Contour.cauchyPV (fun y : ℝ ↦ (y : ℂ)) (-R) R F)
      atTop (𝓝 ((1 / 2 : ℂ) * (ψ₀_ext ((x : ℂ) + (t : ℂ)) - ψ₀_ext ((x : ℂ) - (t : ℂ))))) := by
    have hlog1 : Tendsto (fun R : ℝ ↦ ((Real.log ((R - t) / (R + t)) : ℝ) : ℂ)) atTop (𝓝 0) := by
      have hratio : Tendsto (fun R : ℝ ↦ (R - t) / (R + t)) atTop (𝓝 1) := by
        have heq : (fun R : ℝ ↦ (R - t) / (R + t)) =ᶠ[atTop]
            fun R : ℝ ↦ (1 - t / R) / (1 + t / R) := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
          field_simp [hR.ne']
        refine Tendsto.congr' heq.symm ?_
        have hid : Tendsto (fun R : ℝ ↦ R) atTop atTop := tendsto_id
        have htR : Tendsto (fun R : ℝ ↦ t / R) atTop (𝓝 0) :=
          (tendsto_const_nhds (x := t)).div_atTop hid
        have hnum : Tendsto (fun R : ℝ ↦ (1 : ℝ) - t / R) atTop (𝓝 (1 - 0)) :=
          (tendsto_const_nhds (x := (1 : ℝ))).sub htR
        have hden : Tendsto (fun R : ℝ ↦ (1 : ℝ) + t / R) atTop (𝓝 (1 + 0)) :=
          (tendsto_const_nhds (x := (1 : ℝ))).add htR
        have hq := hnum.div hden (by norm_num)
        rwa [sub_zero, add_zero, div_one] at hq
      have hl : Tendsto (fun R : ℝ ↦ Real.log ((R - t) / (R + t))) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Real.log_one] using
          (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
      simpa only [Function.comp_def, Complex.ofReal_zero] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp hl
    have hlog2 : Tendsto (fun R : ℝ ↦ ((Real.log ((R + t) / (R - t)) : ℝ) : ℂ)) atTop (𝓝 0) := by
      have hratio : Tendsto (fun R : ℝ ↦ (R + t) / (R - t)) atTop (𝓝 1) := by
        have heq : (fun R : ℝ ↦ (R + t) / (R - t)) =ᶠ[atTop]
            fun R : ℝ ↦ (1 + t / R) / (1 - t / R) := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
          field_simp [hR.ne']
        refine Tendsto.congr' heq.symm ?_
        have hid : Tendsto (fun R : ℝ ↦ R) atTop atTop := tendsto_id
        have htR : Tendsto (fun R : ℝ ↦ t / R) atTop (𝓝 0) :=
          (tendsto_const_nhds (x := t)).div_atTop hid
        have hnum : Tendsto (fun R : ℝ ↦ (1 : ℝ) + t / R) atTop (𝓝 (1 + 0)) :=
          (tendsto_const_nhds (x := (1 : ℝ))).add htR
        have hden : Tendsto (fun R : ℝ ↦ (1 : ℝ) - t / R) atTop (𝓝 (1 - 0)) :=
          (tendsto_const_nhds (x := (1 : ℝ))).sub htR
        have hq := hnum.div hden (by norm_num)
        rwa [add_zero, sub_zero, div_one] at hq
      have hl : Tendsto (fun R : ℝ ↦ Real.log ((R + t) / (R - t))) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Real.log_one] using
          (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
      simpa only [Function.comp_def, Complex.ofReal_zero] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp hl
    have h_horiz : Tendsto (fun R : ℝ ↦ TauCeti.Contour.horizSegmentIntegral 0 R g) atTop
        (𝓝 ((Real.pi : ℂ) * I * (rPos + rNeg))) := by
      have h_eq : (fun R : ℝ ↦ TauCeti.Contour.horizSegmentIntegral 0 R g) =ᶠ[atTop]
          fun R : ℝ ↦ -(TauCeti.Contour.upperSemicircleIntegral 0 R F) +
            rPos * TauCeti.Contour.upperSemicircleIntegral 0 R (fun z ↦ (z - (t : ℂ))⁻¹) +
            rNeg * TauCeti.Contour.upperSemicircleIntegral 0 R (fun z ↦ (z - (-t : ℂ))⁻¹) := by
        filter_upwards [eventually_gt_atTop (t + 1)] with R hR
        have hR0 : 0 < R := by linarith
        have hsubR : TauCeti.Contour.closedUpperHalfDisc 0 R ⊆ U := fun z hz ↦
          hsub (TauCeti.Contour.mem_closedUpperHalfDisc.mp hz).1
        have h0 := TauCeti.Contour.upperSemicircular_contour_integral_eq_zero hR0 hU hsubR hg_diff
        have hhg : TauCeti.Contour.horizSegmentIntegral 0 R g =
            -TauCeti.Contour.upperSemicircleIntegral 0 R g := eq_neg_of_add_eq_zero_left h0
        have h_cont_arc : ∀ (h : ℂ → ℂ), (∀ θ : ℝ, θ ∈ uIcc (0 : ℝ) Real.pi →
            ContinuousAt h ((R : ℂ) * exp ((θ : ℂ) * I))) →
            IntervalIntegrable (fun θ : ℝ ↦
              h ((0 : ℂ) + (R : ℂ) * exp ((θ : ℂ) * I)) * ((R : ℂ) * I * exp ((θ : ℂ) * I)))
              volume 0 Real.pi := fun h hc ↦
          ContinuousOn.intervalIntegrable fun θ hθ ↦ by
            let g_arc : ℝ → ℂ := fun φ ↦ (0 : ℂ) + (R : ℂ) * exp ((φ : ℂ) * I)
            have hce : ContinuousAt g_arc θ :=
              continuousAt_const.add (continuousAt_const.mul
                (Complex.continuous_exp.continuousAt.comp
                  (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)))
            have hc' : ContinuousAt h (g_arc θ) := by
              dsimp only [g_arc]; rw [zero_add]; exact hc θ hθ
            have hjac : ContinuousAt (fun φ : ℝ ↦ (R : ℂ) * I * exp ((φ : ℂ) * I)) θ :=
              continuousAt_const.mul (Complex.continuous_exp.continuousAt.comp
                (Complex.continuous_ofReal.continuousAt.mul continuousAt_const))
            exact ContinuousAt.continuousWithinAt
              ((ContinuousAt.comp (f := g_arc) hc' hce).mul hjac)
        have hzne : ∀ θ : ℝ, (0 : ℂ) + (R : ℂ) * exp ((θ : ℂ) * I) ≠ (t : ℂ) ∧
            (0 : ℂ) + (R : ℂ) * exp ((θ : ℂ) * I) ≠ (-t : ℂ) := fun θ ↦ by
          have hzn : ‖(0 : ℂ) + (R : ℂ) * exp ((θ : ℂ) * I)‖ = R := by
            rw [zero_add, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR0,
              Complex.norm_exp_ofReal_mul_I, mul_one]
          constructor <;> intro h0 <;> rw [h0] at hzn <;>
            simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] at hzn <;> linarith
        have hz_im_arc : ∀ θ ∈ uIcc (0 : ℝ) Real.pi, 0 ≤ ((R : ℂ) * exp ((θ : ℂ) * I)).im :=
          fun θ hθ ↦ by
            rw [show (R : ℂ) * exp ((θ : ℂ) * I) =
              ((R : ℂ) * Real.cos θ) + I * ((R : ℂ) * Real.sin θ) by
              rw [Complex.exp_mul_I]; push_cast; ring]
            simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, mul_zero,
              add_zero, zero_add, sub_zero]
            rw [uIcc_of_le Real.pi_pos.le] at hθ
            exact mul_nonneg hR0.le (Real.sin_nonneg_of_mem_Icc hθ)
        have hcF : IntervalIntegrable (fun θ : ℝ ↦
            F ((0 : ℂ) + (R : ℂ) * exp ((θ : ℂ) * I)) * ((R : ℂ) * I * exp ((θ : ℂ) * I)))
            volume 0 Real.pi := by
          refine h_cont_arc F fun θ hθ ↦ ?_
          have hzU : (R : ℂ) * exp ((θ : ℂ) * I) ∈ U := hsub (hz_im_arc θ hθ)
          refine ContinuousAt.mul ?_ ((hψ.differentiableAt (hU.mem_nhds hzU)).continuousAt)
          have hne0 : ((R : ℂ) * exp ((θ : ℂ) * I)) ^ 2 - (t : ℂ) ^ 2 ≠ 0 := by
            rw [show ((R : ℂ) * exp ((θ : ℂ) * I)) ^ 2 - (t : ℂ) ^ 2 =
              ((R : ℂ) * exp ((θ : ℂ) * I) - (-t : ℂ)) *
                ((R : ℂ) * exp ((θ : ℂ) * I) - (t : ℂ)) by ring]
            have h1 := (hzne θ).1; have h2 := (hzne θ).2; rw [zero_add] at h1 h2
            exact mul_ne_zero (sub_ne_zero.mpr h2) (sub_ne_zero.mpr h1)
          rw [show masslessPropagatorComplex (t : ℂ) = fun z : ℂ ↦
              I * (t : ℂ) / ((Real.pi : ℂ) * (z ^ 2 - (t : ℂ) ^ 2)) by
            ext z; rw [masslessPropagatorComplex_apply]]
          exact continuousAt_const.div (continuousAt_const.mul ((continuousAt_id.pow 2).sub
            continuousAt_const)) (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hne0)
        have hcg : IntervalIntegrable (fun θ : ℝ ↦
            g ((0 : ℂ) + (R : ℂ) * exp ((θ : ℂ) * I)) * ((R : ℂ) * I * exp ((θ : ℂ) * I)))
            volume 0 Real.pi :=
          h_cont_arc g fun θ hθ ↦
            (hg_diff.differentiableAt (hU.mem_nhds (hsub (hz_im_arc θ hθ)))).continuousAt
        have hc1 : IntervalIntegrable (fun θ : ℝ ↦
            (rPos * ((0 : ℂ) + (R : ℂ) * exp ((θ : ℂ) * I) - (t : ℂ))⁻¹) *
              ((R : ℂ) * I * exp ((θ : ℂ) * I))) volume 0 Real.pi :=
          h_cont_arc _ fun θ _ ↦ continuousAt_const.mul ((continuousAt_id.sub
            continuousAt_const).inv₀ (sub_ne_zero.mpr (by simpa using (hzne θ).1)))
        have hc2 : IntervalIntegrable (fun θ : ℝ ↦
            (rNeg * ((0 : ℂ) + (R : ℂ) * exp ((θ : ℂ) * I) - (-t : ℂ))⁻¹) *
              ((R : ℂ) * I * exp ((θ : ℂ) * I))) volume 0 Real.pi :=
          h_cont_arc _ fun θ _ ↦ continuousAt_const.mul ((continuousAt_id.sub
            continuousAt_const).inv₀ (sub_ne_zero.mpr (by simpa using (hzne θ).2)))
        have h_arc_eq : TauCeti.Contour.upperSemicircleIntegral 0 R F =
            TauCeti.Contour.upperSemicircleIntegral 0 R g +
              rPos * TauCeti.Contour.upperSemicircleIntegral 0 R (fun z ↦ (z - (t : ℂ))⁻¹) +
              rNeg * TauCeti.Contour.upperSemicircleIntegral 0 R (fun z ↦ (z - (-t : ℂ))⁻¹) := by
          rw [← TauCeti.Contour.upperSemicircleIntegral_const_mul,
            ← TauCeti.Contour.upperSemicircleIntegral_const_mul,
            TauCeti.Contour.upperSemicircleIntegral_apply,
            TauCeti.Contour.upperSemicircleIntegral_apply,
            TauCeti.Contour.upperSemicircleIntegral_apply,
            TauCeti.Contour.upperSemicircleIntegral_apply]
          simp only [Complex.ofReal_zero]
          rw [← intervalIntegral.integral_add hcg hc1,
            ← intervalIntegral.integral_add (hcg.add hc1) hc2]
          refine intervalIntegral.integral_congr fun θ _ ↦ ?_
          rw [← add_mul, ← add_mul]
          congr 1
          exact uhp_dslope_split ht.ne' ψ₀_ext _ (hzne θ).1 (hzne θ).2
        rw [hhg, h_arc_eq]; ring
      have hlim := ((tendsto_upperSemicircle_masslessPropagator t x hM).neg.add
        ((tendsto_upperSemicircleIntegral_inv_sub_ofReal t).const_mul rPos)).add
        ((tendsto_upperSemicircleIntegral_inv_sub_ofReal (-t)).const_mul rNeg)
      simp_rw [Complex.ofReal_neg] at hlim
      rw [show -(0 : ℂ) + rPos * ((Real.pi : ℂ) * I) + rNeg * ((Real.pi : ℂ) * I) =
        (Real.pi : ℂ) * I * (rPos + rNeg) by ring] at hlim
      exact hlim.congr' h_eq.symm
    have hval : (Real.pi : ℂ) * I * (rPos + rNeg) + rPos * 0 + rNeg * 0 =
        (1 / 2 : ℂ) * (ψ₀_ext ((x : ℂ) + (t : ℂ)) - ψ₀_ext ((x : ℂ) - (t : ℂ))) := by
      dsimp only [rPos, rNeg]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [hpi, I_ne_zero]; ring
    rw [← hval]
    refine ((h_horiz.add (hlog1.const_mul rPos)).add (hlog2.const_mul rNeg)).congr' ?_
    filter_upwards [eventually_gt_atTop t] with R hRt
    exact (hPV_val R hRt).symm
  refine ⟨fun R hRt ↦ TauCeti.Contour.CauchyPVExists.intro (hpv_R R hRt), hlim_pv, ?_, ?_⟩
  · intro R hRt
    have hg_cont : ContinuousOn (fun y : ℝ ↦ g (y : ℂ)) (Icc (-R) R) :=
      hg_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn fun y _ ↦ hsub (by simp)
    obtain ⟨Mg, hMg⟩ := (isCompact_Icc.image_of_continuousOn hg_cont.norm).bddAbove
    have hMg_bd : ∀ y ∈ Icc (-R) R, ‖g (y : ℂ)‖ ≤ Mg := fun y hy ↦ hMg ⟨y, hy, rfl⟩
    have hMg_nn : 0 ≤ Mg := (norm_nonneg _).trans (hMg_bd 0 ⟨by linarith, by linarith⟩)
    let δ : ℝ := min t (R - t)
    have hδ : 0 < δ := lt_min ht (sub_pos.mpr hRt)
    have h_small_g : ∀ c : ℝ, (-R < c ∧ c < R) →
        Tendsto (fun eps : ℝ ↦ ∫ y in (c - eps)..(c + eps), g (y : ℂ)) (𝓝[>] 0) (𝓝 0) :=
      fun c ⟨hc1, hc2⟩ ↦ by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero_norm' ?_ (by simpa using ((by fun_prop : Continuous fun eps : ℝ ↦
          2 * Mg * eps).tendsto 0).mono_left nhdsWithin_le_nhds)
        filter_upwards [Ioo_mem_nhdsGT (lt_min (sub_pos.mpr hc2) (sub_pos.mpr hc1))] with eps hε
        have h1 : eps < R - c := hε.2.trans_le (min_le_left _ _)
        have h2 : eps < c + R := by linarith [hε.2.trans_le (min_le_right _ _)]
        have hle : ‖∫ y in (c - eps)..(c + eps), g (y : ℂ)‖ ≤ Mg * |c + eps - (c - eps)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ by
            rw [uIoc_of_le (by linarith [hε.1])] at hy
            exact hMg_bd y ⟨by linarith [hy.1], by linarith [hy.2]⟩
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        refine hle.trans_eq ?_
        rw [show c + eps - (c - eps) = 2 * eps by ring, abs_of_pos (mul_pos two_pos hε.1)]; ring
    have h_small_inv : ∀ c d : ℝ, c ≠ d →
        Tendsto (fun eps : ℝ ↦ ∫ y in (c - eps)..(c + eps), ((y : ℂ) - (d : ℂ))⁻¹)
          (𝓝[>] 0) (𝓝 0) := fun c d hcd ↦ by
      let r : ℝ := |c - d| / 2
      have hr : 0 < r := half_pos (abs_pos.mpr (sub_ne_zero.mpr hcd))
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero_norm' ?_ (by simpa using ((by fun_prop : Continuous fun eps : ℝ ↦
        2 * r⁻¹ * eps).tendsto 0).mono_left nhdsWithin_le_nhds)
      filter_upwards [Ioo_mem_nhdsGT hr] with eps hε
      have hle : ‖∫ y in (c - eps)..(c + eps), ((y : ℂ) - (d : ℂ))⁻¹‖ ≤
          r⁻¹ * |c + eps - (c - eps)| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ by
          rw [uIoc_of_le (by linarith [hε.1])] at hy
          have hyc : |y - c| ≤ eps := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
          have hrd : r ≤ |y - d| := by
            have := abs_sub_abs_le_abs_sub (c - d) (c - y)
            rw [show (c - d) - (c - y) = y - d by ring, abs_sub_comm c y] at this
            have hr_eq : r = |c - d| / 2 := rfl
            linarith [hε.2, hyc, hr_eq]
          rw [← Complex.ofReal_sub, norm_inv, Complex.norm_real, Real.norm_eq_abs]
          exact inv_anti₀ hr hrd
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      refine hle.trans_eq ?_
      rw [show c + eps - (c - eps) = 2 * eps by ring, abs_of_pos (mul_pos two_pos hε.1)]; ring
    have h_sum_eq : ∀ eps ∈ Ioo (0 : ℝ) δ,
        ((∫ y in (-R)..(-t - eps), F (y : ℂ)) + (∫ y in (-t + eps)..(t - eps), F (y : ℂ)) +
            (∫ y in (t + eps)..R, F (y : ℂ))) =
          (TauCeti.Contour.horizSegmentIntegral 0 R g -
            (∫ y in (-t - eps)..(-t + eps), g (y : ℂ)) -
            (∫ y in (t - eps)..(t + eps), g (y : ℂ))) +
          rPos * (((Real.log ((R - t) / (R + t)) : ℝ) : ℂ) -
            ∫ y in (-t - eps)..(-t + eps), ((y : ℂ) - (t : ℂ))⁻¹) +
          rNeg * (((Real.log ((R + t) / (R - t)) : ℝ) : ℂ) -
            ∫ y in (t - eps)..(t + eps), ((y : ℂ) - (-t : ℂ))⁻¹) := fun eps hε ↦ by
      have ht1 : eps < t := hε.2.trans_le (min_le_left _ _)
      have hRt1 : eps < R - t := hε.2.trans_le (min_le_right _ _)
      have hi_g : ∀ a b : ℝ, -R ≤ a → a ≤ b → b ≤ R →
          IntervalIntegrable (fun y : ℝ ↦ g (y : ℂ)) volume a b := fun a b ha hab hb ↦
        (hg_cont.mono (by rw [uIcc_of_le hab]; exact fun y hy ↦
          ⟨ha.trans hy.1, hy.2.trans hb⟩)).intervalIntegrable
      have h_avoid_inv : ∀ c a b : ℝ, a ≤ b → (c < a ∨ b < c) →
          IntervalIntegrable (fun y : ℝ ↦ ((y : ℂ) - (c : ℂ))⁻¹) volume a b :=
        fun c a b hab hdisj ↦
          ContinuousOn.intervalIntegrable fun y hy ↦ by
            rw [uIcc_of_le hab] at hy
            refine ((continuous_ofReal.sub continuous_const).continuousAt.inv₀
              ?_).continuousWithinAt
            change (y : ℂ) - (c : ℂ) ≠ 0
            rw [← Complex.ofReal_sub, Complex.ofReal_ne_zero]
            rcases hdisj with h | h <;> linarith [hy.1, hy.2]
      have hF_split : ∀ a b : ℝ, a ≤ b → (t < a ∨ b < t) → (-t < a ∨ b < -t) →
          ∫ y in a..b, F (y : ℂ) = (∫ y in a..b, g (y : ℂ)) +
            rPos * (∫ y in a..b, ((y : ℂ) - (t : ℂ))⁻¹) +
            rNeg * (∫ y in a..b, ((y : ℂ) - (-t : ℂ))⁻¹) := fun a b hab ht_out hnt_out ↦ by
        have haR : -R ≤ a ∨ True := Or.inr trivial
        have hI1 : ContinuousOn (fun y : ℝ ↦ F (y : ℂ)) (uIcc a b) := fun y hy ↦ by
          rw [uIcc_of_le hab] at hy
          have hne1 : y ≠ t := by rcases ht_out with h | h <;> linarith [hy.1, hy.2]
          have hne2 : y ≠ -t := by rcases hnt_out with h | h <;> linarith [hy.1, hy.2]
          have hne_sq : (y : ℂ) ^ 2 - (t : ℂ) ^ 2 ≠ 0 := by
            rw [sq_sub_sq, ← Complex.ofReal_add, ← Complex.ofReal_sub]
            exact mul_ne_zero (Complex.ofReal_ne_zero.mpr fun h0 ↦ hne2 (by linarith))
              (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne1))
          have hψc : ContinuousAt (fun s : ℝ ↦ ψ₀_ext ((x : ℂ) - (s : ℂ))) y :=
            (hψ.differentiableAt (hU.mem_nhds (hsub (by simp)))).continuousAt.comp
              Complex.continuous_ofReal.continuousAt
          have hm : ContinuousAt (fun s : ℝ ↦ masslessPropagatorComplex (t : ℂ) (s : ℂ)) y := by
            simp_rw [masslessPropagatorComplex_apply]
            exact (continuousAt_const.div (continuousAt_const.mul
              ((Complex.continuous_ofReal.continuousAt.pow 2).sub continuousAt_const))
              (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hne_sq))
          exact (hm.mul hψc).continuousWithinAt
        have h_eq_fn : ∀ y ∈ uIcc a b, F (y : ℂ) =
            g (y : ℂ) + rPos * ((y : ℂ) - (t : ℂ))⁻¹ + rNeg * ((y : ℂ) - (-t : ℂ))⁻¹ :=
          fun y hy ↦ by
            rw [uIcc_of_le hab] at hy
            refine uhp_dslope_split ht.ne' ψ₀_ext (y : ℂ) ?_ ?_
            · intro heq
              have := Complex.ofReal_inj.mp heq
              rcases ht_out with h | h <;> linarith [hy.1, hy.2]
            · intro heq
              have := congrArg Complex.re heq
              simp only [Complex.ofReal_re, Complex.neg_re] at this
              rcases hnt_out with h | h <;> linarith [hy.1, hy.2]
        have hg_i : ContinuousOn (fun y : ℝ ↦ g (y : ℂ)) (uIcc a b) :=
          hg_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn fun y _ ↦ hsub (by simp)
        have h1_i := (h_avoid_inv t a b hab ht_out).const_mul rPos
        have h2_i := (h_avoid_inv (-t) a b hab hnt_out).const_mul rNeg
        simp only [Complex.ofReal_neg] at h2_i
        have hc1_eq : ∫ y in a..b, rPos * ((y : ℂ) - (t : ℂ))⁻¹ =
            rPos * ∫ y in a..b, ((y : ℂ) - (t : ℂ))⁻¹ :=
          intervalIntegral.integral_const_mul rPos _
        have hc2_eq : ∫ y in a..b, rNeg * ((y : ℂ) - (-t : ℂ))⁻¹ =
            rNeg * ∫ y in a..b, ((y : ℂ) - (-t : ℂ))⁻¹ :=
          intervalIntegral.integral_const_mul rNeg _
        rw [intervalIntegral.integral_congr h_eq_fn,
          intervalIntegral.integral_add (hg_i.intervalIntegrable.add h1_i) h2_i,
          intervalIntegral.integral_add hg_i.intervalIntegrable h1_i, hc1_eq, hc2_eq]
      have heps0 : 0 < eps := hε.1
      rw [hF_split (-R) (-t - eps) (by linarith) (Or.inr (by linarith)) (Or.inr (by linarith)),
        hF_split (-t + eps) (t - eps) (by linarith) (Or.inr (by linarith)) (Or.inl (by linarith)),
        hF_split (t + eps) R (by linarith) (Or.inl (by linarith)) (Or.inl (by linarith))]
      have h_g_join : (∫ y in (-R)..(-t - eps), g (y : ℂ)) +
            (∫ y in (-t + eps)..(t - eps), g (y : ℂ)) + (∫ y in (t + eps)..R, g (y : ℂ)) =
          TauCeti.Contour.horizSegmentIntegral 0 R g -
            (∫ y in (-t - eps)..(-t + eps), g (y : ℂ)) -
            (∫ y in (t - eps)..(t + eps), g (y : ℂ)) := by
        have ha1 := intervalIntegral.integral_add_adjacent_intervals
          (hi_g (-R) (-t - eps) le_rfl (by linarith) (by linarith))
          (hi_g (-t - eps) (-t + eps) (by linarith) (by linarith) (by linarith))
        have ha2 := intervalIntegral.integral_add_adjacent_intervals
          (hi_g (-R) (-t + eps) le_rfl (by linarith) (by linarith))
          (hi_g (-t + eps) (t - eps) (by linarith) (by linarith) (by linarith))
        have ha3 := intervalIntegral.integral_add_adjacent_intervals
          (hi_g (-R) (t - eps) le_rfl (by linarith) (by linarith))
          (hi_g (t - eps) (t + eps) (by linarith) (by linarith) (by linarith))
        have ha4 := intervalIntegral.integral_add_adjacent_intervals
          (hi_g (-R) (t + eps) le_rfl (by linarith) (by linarith))
          (hi_g (t + eps) R (by linarith) (by linarith) le_rfl)
        rw [TauCeti.Contour.horizSegmentIntegral_apply]
        simp_rw [Complex.ofReal_zero, zero_add]
        linear_combination ha1 + ha2 + ha3 + ha4
      have h_pos_join : (∫ y in (-R)..(-t - eps), ((y : ℂ) - (t : ℂ))⁻¹) +
            (∫ y in (-t + eps)..(t - eps), ((y : ℂ) - (t : ℂ))⁻¹) +
            (∫ y in (t + eps)..R, ((y : ℂ) - (t : ℂ))⁻¹) =
          ((Real.log ((R - t) / (R + t)) : ℝ) : ℂ) -
            ∫ y in (-t - eps)..(-t + eps), ((y : ℂ) - (t : ℂ))⁻¹ := by
        have h12 := intervalIntegral.integral_add_adjacent_intervals
          (h_avoid_inv t (-R) (-t - eps) (by linarith) (Or.inr (by linarith)))
          (h_avoid_inv t (-t - eps) (-t + eps) (by linarith) (Or.inr (by linarith)))
        have h13 := intervalIntegral.integral_add_adjacent_intervals
          (h_avoid_inv t (-R) (-t + eps) (by linarith) (Or.inr (by linarith)))
          (h_avoid_inv t (-t + eps) (t - eps) (by linarith) (Or.inr (by linarith)))
        have hL_inv : ∫ y in (-R)..(t - eps), ((y : ℂ) - (t : ℂ))⁻¹ =
            ((Real.log (eps / (R + t)) : ℝ) : ℂ) := by
          rw [show (fun y : ℝ ↦ ((y : ℂ) - (t : ℂ))⁻¹) = fun y : ℝ ↦ (((y - t : ℝ)⁻¹ : ℝ) : ℂ) by
            ext y; push_cast; rfl, intervalIntegral.integral_ofReal]
          have hcomp := intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u⁻¹) t
            (a := -R) (b := t - eps)
          rw [show t - eps - t = -eps by ring] at hcomp
          rw [hcomp, integral_inv (fun h0 ↦ by
            rw [uIcc_of_le (by linarith : -R - t ≤ -eps)] at h0; linarith [h0.2])]
          have h1 : -R - t ≠ 0 := by linarith
          have h2 : R + t ≠ 0 := by linarith
          congr 2; field_simp [h1, h2]; ring
        have hR_inv : ∫ y in (t + eps)..R, ((y : ℂ) - (t : ℂ))⁻¹ =
            ((Real.log ((R - t) / eps) : ℝ) : ℂ) := by
          rw [show (fun y : ℝ ↦ ((y : ℂ) - (t : ℂ))⁻¹) = fun y : ℝ ↦ (((y - t : ℝ)⁻¹ : ℝ) : ℂ) by
            ext y; push_cast; rfl, intervalIntegral.integral_ofReal]
          have hcomp := intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u⁻¹) t
            (a := t + eps) (b := R)
          rw [show t + eps - t = eps by ring] at hcomp
          rw [hcomp, integral_inv (fun h0 ↦ by
            rw [uIcc_of_le (by linarith : eps ≤ R - t)] at h0; linarith [h0.1])]
        have hlog : ((Real.log (eps / (R + t)) : ℝ) : ℂ) +
            ((Real.log ((R - t) / eps) : ℝ) : ℂ) =
            ((Real.log ((R - t) / (R + t)) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_add, ← Real.log_mul (div_pos hε.1 (by linarith)).ne'
            (div_pos (by linarith) hε.1).ne']
          congr 2; field_simp [heps0.ne', show R + t ≠ 0 by linarith]
        linear_combination h12 + h13 + hL_inv + hR_inv + hlog
      have h_neg_join : (∫ y in (-R)..(-t - eps), ((y : ℂ) - (-t : ℂ))⁻¹) +
            (∫ y in (-t + eps)..(t - eps), ((y : ℂ) - (-t : ℂ))⁻¹) +
            (∫ y in (t + eps)..R, ((y : ℂ) - (-t : ℂ))⁻¹) =
          ((Real.log ((R + t) / (R - t)) : ℝ) : ℂ) -
            ∫ y in (t - eps)..(t + eps), ((y : ℂ) - (-t : ℂ))⁻¹ := by
        have h23 := intervalIntegral.integral_add_adjacent_intervals
          (h_avoid_inv (-t) (-t + eps) (t - eps) (by linarith) (Or.inl (by linarith)))
          (h_avoid_inv (-t) (t - eps) (t + eps) (by linarith) (Or.inl (by linarith)))
        have h24 := intervalIntegral.integral_add_adjacent_intervals
          (h_avoid_inv (-t) (-t + eps) (t + eps) (by linarith) (Or.inl (by linarith)))
          (h_avoid_inv (-t) (t + eps) R (by linarith) (Or.inl (by linarith)))
        have hL_inv : ∫ y in (-R)..(-t - eps), ((y : ℂ) - (-t : ℂ))⁻¹ =
            ((Real.log (eps / (R - t)) : ℝ) : ℂ) := by
          rw [show (fun y : ℝ ↦ ((y : ℂ) - (-t : ℂ))⁻¹) =
              fun y : ℝ ↦ (((y - (-t) : ℝ)⁻¹ : ℝ) : ℂ) by ext y; push_cast; rfl,
            intervalIntegral.integral_ofReal]
          have hcomp := intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u⁻¹) (-t)
            (a := -R) (b := -t - eps)
          rw [show -t - eps - (-t) = -eps by ring] at hcomp
          rw [hcomp, integral_inv (fun h0 ↦ by
            rw [uIcc_of_le (by linarith : -R - (-t) ≤ -eps)] at h0; linarith [h0.2])]
          have h1 : -R - (-t) ≠ 0 := by linarith
          have h2 : R - t ≠ 0 := by linarith
          congr 2; field_simp [h1, h2]; ring
        have hR_inv : ∫ y in (-t + eps)..R, ((y : ℂ) - (-t : ℂ))⁻¹ =
            ((Real.log ((R + t) / eps) : ℝ) : ℂ) := by
          rw [show (fun y : ℝ ↦ ((y : ℂ) - (-t : ℂ))⁻¹) =
              fun y : ℝ ↦ (((y - (-t) : ℝ)⁻¹ : ℝ) : ℂ) by ext y; push_cast; rfl,
            intervalIntegral.integral_ofReal]
          have hcomp := intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u⁻¹) (-t)
            (a := -t + eps) (b := R)
          rw [show -t + eps - (-t) = eps by ring, show R - (-t) = R + t by ring] at hcomp
          rw [hcomp, integral_inv (fun h0 ↦ by
            rw [uIcc_of_le (by linarith : eps ≤ R + t)] at h0; linarith [h0.1, hε.1])]
        have hlog : ((Real.log (eps / (R - t)) : ℝ) : ℂ) +
            ((Real.log ((R + t) / eps) : ℝ) : ℂ) =
            ((Real.log ((R + t) / (R - t)) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_add, ← Real.log_mul (div_pos hε.1 (by linarith)).ne'
            (div_pos (by linarith) hε.1).ne']
          congr 2; field_simp [hε.1.ne', show R - t ≠ 0 by linarith]
        simp only [Complex.ofReal_neg] at h23 h24
        linear_combination h23 + h24 + hL_inv + hR_inv + hlog
      linear_combination h_g_join + rPos * h_pos_join + rNeg * h_neg_join
    have hF_lim : Tendsto (fun eps : ℝ ↦
        (∫ y in (-R)..(-t - eps), F (y : ℂ)) + (∫ y in (-t + eps)..(t - eps), F (y : ℂ)) +
          (∫ y in (t + eps)..R, F (y : ℂ)))
        (𝓝[>] 0) (𝓝 (TauCeti.Contour.cauchyPV (fun y : ℝ ↦ (y : ℂ)) (-R) R F)) := by
      have hg_lim : Tendsto (fun eps : ℝ ↦ TauCeti.Contour.horizSegmentIntegral 0 R g -
          (∫ y in (-t - eps)..(-t + eps), g (y : ℂ)) -
          (∫ y in (t - eps)..(t + eps), g (y : ℂ))) (𝓝[>] 0)
          (𝓝 (TauCeti.Contour.horizSegmentIntegral 0 R g)) := by
        simpa using (tendsto_const_nhds.sub (h_small_g (-t) ⟨by linarith, by linarith⟩)).sub
          (h_small_g t ⟨by linarith, hRt⟩)
      have hp_lim : Tendsto (fun eps : ℝ ↦ rPos * (((Real.log ((R - t) / (R + t)) : ℝ) : ℂ) -
          ∫ y in (-t - eps)..(-t + eps), ((y : ℂ) - (t : ℂ))⁻¹)) (𝓝[>] 0)
          (𝓝 (rPos * ((Real.log ((R - t) / (R + t)) : ℝ) : ℂ))) := by
        simpa using (tendsto_const_nhds.sub (h_small_inv (-t) t (by linarith))).const_mul rPos
      have hn_lim : Tendsto (fun eps : ℝ ↦ rNeg * (((Real.log ((R + t) / (R - t)) : ℝ) : ℂ) -
          ∫ y in (t - eps)..(t + eps), ((y : ℂ) - (-t : ℂ))⁻¹)) (𝓝[>] 0)
          (𝓝 (rNeg * ((Real.log ((R + t) / (R - t)) : ℝ) : ℂ))) := by
        simpa using (tendsto_const_nhds.sub (h_small_inv t (-t) (by linarith))).const_mul rNeg
      rw [hPV_val R hRt]
      exact ((hg_lim.add hp_lim).add hn_lim).congr'
        (Filter.Eventually.mono (Ioo_mem_nhdsGT hδ) fun eps hε ↦ (h_sum_eq eps hε).symm)
    have hψ_nt : AnalyticAt ℂ ψ₀_ext ((x : ℂ) + (t : ℂ)) :=
      ((hψ.analyticAt (hU.mem_nhds hntU)).comp_of_eq (analyticAt_const.sub analyticAt_id)
        (by ring : (x : ℂ) - ((x : ℂ) + (t : ℂ)) = (-t : ℂ))).congr
        (Eventually.of_forall fun w ↦ by simp)
    have hψ_pt : AnalyticAt ℂ ψ₀_ext ((x : ℂ) - (t : ℂ)) :=
      ((hψ.analyticAt (hU.mem_nhds htU)).comp_of_eq (analyticAt_const.sub analyticAt_id)
        (by ring : (x : ℂ) - ((x : ℂ) - (t : ℂ)) = (t : ℂ))).congr
        (Eventually.of_forall fun w ↦ by simp)
    have hc1 := tendsto_lowerSemi_masslessPropagator_neg ht.ne' x hψ_nt
    have hc2 := tendsto_lowerSemi_masslessPropagator_pos ht.ne' x hψ_pt
    have heq_av : (fun eps : ℝ ↦ avantiContourIntegral t R eps F) = fun eps : ℝ ↦
        ((∫ y in (-R)..(-t - eps), F (y : ℂ)) + (∫ y in (-t + eps)..(t - eps), F (y : ℂ)) +
          (∫ y in (t + eps)..R, F (y : ℂ))) +
          (-TauCeti.Contour.lowerSemicircleIntegral (-t) eps F) +
          (-TauCeti.Contour.lowerSemicircleIntegral t eps F) := by
      funext eps; rw [avantiContourIntegral_apply]; ring
    rw [heq_av, show TauCeti.Contour.cauchyPV (fun y : ℝ ↦ (y : ℂ)) (-R) R F +
        (1 / 2 : ℂ) * ψ₀_ext ((x : ℂ) + (t : ℂ)) - (1 / 2 : ℂ) * ψ₀_ext ((x : ℂ) - (t : ℂ)) =
      TauCeti.Contour.cauchyPV (fun y : ℝ ↦ (y : ℂ)) (-R) R F +
        (1 / 2 : ℂ) * ψ₀_ext ((x : ℂ) + (t : ℂ)) + -(1 / 2 : ℂ) * ψ₀_ext ((x : ℂ) - (t : ℂ)) by
      ring]
    exact (hF_lim.add hc1).add hc2
  · have h_sum : (1 / 2 : ℂ) * (ψ₀_ext ((x : ℂ) + (t : ℂ)) - ψ₀_ext ((x : ℂ) - (t : ℂ))) +
        (1 / 2 : ℂ) * ψ₀_ext ((x : ℂ) + (t : ℂ)) -
        (1 / 2 : ℂ) * ψ₀_ext ((x : ℂ) - (t : ℂ)) =
        ψ₀_ext ((x : ℂ) + (t : ℂ)) - ψ₀_ext ((x : ℂ) - (t : ℂ)) := by ring
    rw [← h_sum]
    exact (hlim_pv.add tendsto_const_nhds).sub tendsto_const_nhds

/-- **Refuted source claim (`appx6:45`, `eq:Residues_1`)**: for any real-valued `ψ₀`, the Cauchy PV
$\mathrm{PV}\int_{-R}^R \frac{\mathrm{i}t}{\pi(y^2 - t^2)}\psi_0(x - y)\,\mathrm{d}y$ is purely
imaginary, so `eq:Residues_1` fails whenever $\psi_0(x - t) + \psi_0(x + t) \neq 0$; witnessed on
`harmonicInitialWave 1` at `x = 1/4`, `t = 1/4`, `R = 1`. -/
theorem erratum_appx6_pv_reality :
    let ψ₀ : ℝ → ℂ := harmonicInitialWave 1
    let ψ₀_ext : ℂ → ℂ := fun w ↦ ψ₀ w.re
    (TauCeti.Contour.cauchyPV (fun y : ℝ ↦ (y : ℂ)) (-1) 1
        (fun z ↦ masslessPropagatorComplex ((1 / 4 : ℝ) : ℂ) z * ψ₀_ext ((1 / 4 : ℝ) - z))).re =
      0 ∧
    TauCeti.Contour.cauchyPV (fun y : ℝ ↦ (y : ℂ)) (-1) 1
        (fun z ↦ masslessPropagatorComplex ((1 / 4 : ℝ) : ℂ) z * ψ₀_ext ((1 / 4 : ℝ) - z)) ≠
      (1 / 2 : ℂ) * (ψ₀ ((1 / 4 : ℝ) - (1 / 4 : ℝ)) + ψ₀ ((1 / 4 : ℝ) + (1 / 4 : ℝ))) := by
  intro ψ₀ ψ₀_ext
  have hPV : TauCeti.Contour.CauchyPVExists (fun y : ℝ ↦ (y : ℂ)) (-1) 1
      (fun z ↦ masslessPropagatorComplex ((1 / 4 : ℝ) : ℂ) z * ψ₀_ext ((1 / 4 : ℝ) - z)) :=
    hasCauchyPV_masslessPropagatorComplex_mul (ψ₀ := ψ₀) (R₀ := 1 / 2)
      (lipschitzWith_harmonicInitialWave one_pos)
      (fun u hu ↦ by
        dsimp only [ψ₀]; rw [harmonicInitialWave_apply, ite_eq_right_iff]
        exact fun h ↦ absurd hu (not_le.mpr h))
      (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : max (|(1 / 4 : ℝ)| + 1 / 2) (1 / 4) < 1)
      (fun u ↦ by simp [ψ₀_ext])
  obtain ⟨S, h_int, h_tend⟩ := TauCeti.Contour.hasCauchyPV_iff.mp hPV.hasCauchyPV_cauchyPV
  have h_re_zero : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      (∫ y in (-1 : ℝ)..1,
        if ∃ s ∈ S, ‖(y : ℂ) - s‖ ≤ eps then (0 : ℂ)
        else masslessPropagatorComplex ((1 / 4 : ℝ) : ℂ) (y : ℂ) *
          ψ₀_ext ((1 / 4 : ℝ) - (y : ℂ)) * deriv (fun s : ℝ ↦ (s : ℂ)) y).re = 0 := by
    filter_upwards [h_int] with eps heps
    rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm heps]
    simp_rw [Complex.reCLM_apply]
    rw [intervalIntegral.integral_congr (fun y _ ↦ ?_), intervalIntegral.integral_zero]
    split_ifs
    · simp
    · have hder : deriv (fun s : ℝ ↦ (s : ℂ)) y = 1 := Complex.ofRealCLM.hasDerivAt.deriv
      have hψ_re : ∃ r : ℝ, ψ₀_ext ((1 / 4 : ℝ) - (y : ℂ)) = (r : ℂ) := by
        dsimp only [ψ₀_ext, ψ₀]; rw [harmonicInitialWave_apply]
        split_ifs with h <;> [exact ⟨_, rfl⟩; exact ⟨0, rfl⟩]
      rcases hψ_re with ⟨r, hr⟩
      rw [hder, mul_one, hr, masslessPropagatorComplex_apply]
      rw [show I * ((1 / 4 : ℝ) : ℂ) /
          ((Real.pi : ℂ) * ((y : ℂ) ^ 2 - ((1 / 4 : ℝ) : ℂ) ^ 2)) * (r : ℂ) =
        I * (((1 / 4 : ℝ) * r / (Real.pi * (y ^ 2 - (1 / 4 : ℝ) ^ 2)) : ℝ) : ℂ) by
        push_cast; ring]
      rw [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]
      ring
  have h_pv_re : (TauCeti.Contour.cauchyPV (fun y : ℝ ↦ (y : ℂ)) (-1) 1
      (fun z ↦ masslessPropagatorComplex ((1 / 4 : ℝ) : ℂ) z * ψ₀_ext ((1 / 4 : ℝ) - z))).re =
      0 :=
    tendsto_nhds_unique (Complex.continuous_re.continuousAt.tendsto.comp h_tend)
      (tendsto_const_nhds.congr' (h_re_zero.mono fun _ h ↦ h.symm))
  refine ⟨h_pv_re, ?_⟩
  intro heq
  have hre := congrArg Complex.re heq
  rw [h_pv_re] at hre
  have h0 : ψ₀ ((1 / 4 : ℝ) - (1 / 4 : ℝ)) = ((Real.sqrt 2 : ℝ) : ℂ) := by
    dsimp only [ψ₀]; rw [sub_self, harmonicInitialWave_apply,
      ite_eq_left_iff.mpr (by norm_num)]
    simp
  have hhalf : ψ₀ ((1 / 4 : ℝ) + (1 / 4 : ℝ)) = 0 := by
    dsimp only [ψ₀]; rw [show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num, harmonicInitialWave_apply,
      ite_eq_right_iff.mpr (by norm_num)]
  rw [h0, hhalf, add_zero] at hre
  have hr : (((1 / 2 : ℂ) * (Real.sqrt 2 : ℂ)).re) = Real.sqrt 2 / 2 := by
    rw [show (1 / 2 : ℂ) * (Real.sqrt 2 : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re]
  rw [hr] at hre
  linarith [Real.sqrt_pos.mpr two_pos]

/-- **Refuted source claim (`appx6:45`, `eq:Residues_1`)**: even for upper-half-plane
holomorphic data
`ψ₀_ext w = (w - i)⁻¹` (`x = 1, t = 1`), the `R → ∞` Cauchy principal value is
$\frac{1}{2}(\psi_0(x + t) - \psi_0(x - t))$, strictly unequal to
$\frac{1}{2}(\psi_0(x - t) + \psi_0(x + t))$ (for large `R` as well as in the limit). -/
theorem erratum_appx6_pv_uhp_ne :
    let ψ₀_ext : ℂ → ℂ := fun w ↦ (w - I)⁻¹
    let F : ℂ → ℂ := fun z ↦ masslessPropagatorComplex ((1 : ℝ) : ℂ) z * ψ₀_ext ((1 : ℝ) - z)
    Tendsto (fun R : ℝ ↦ TauCeti.Contour.cauchyPV (fun y : ℝ ↦ (y : ℂ)) (-R) R F)
        atTop (𝓝 ((1 / 2 : ℂ) * (ψ₀_ext 2 - ψ₀_ext 0))) ∧
      (1 / 2 : ℂ) * (ψ₀_ext 2 - ψ₀_ext 0) ≠ (1 / 2 : ℂ) * (ψ₀_ext 0 + ψ₀_ext 2) ∧
      ∀ᶠ R in atTop, TauCeti.Contour.cauchyPV (fun y : ℝ ↦ (y : ℂ)) (-R) R F ≠
        (1 / 2 : ℂ) * (ψ₀_ext 0 + ψ₀_ext 2) := by
  intro ψ₀_ext F
  let U : Set ℂ := {z : ℂ | -1 / 2 < z.im}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hsub : {z : ℂ | 0 ≤ z.im} ⊆ U := fun z hz ↦ by dsimp [U] at hz ⊢; linarith
  have hneU : ∀ z ∈ U, (1 : ℂ) - z - I ≠ 0 := fun z hz h0 ↦ by
    have him := congrArg Complex.im h0
    simp only [Complex.sub_im, Complex.one_im, Complex.I_im, Complex.zero_im] at him
    dsimp [U] at hz; linarith
  have hψ : DifferentiableOn ℂ (fun z ↦ ψ₀_ext ((1 : ℝ) - z)) U := by
    refine DifferentiableOn.inv ?_ fun z hz ↦ hneU z hz
    exact (((differentiableOn_const (1 : ℂ)).sub differentiableOn_id).sub
      (differentiableOn_const I))
  have hM : ∀ z : ℂ, 0 ≤ z.im → ‖ψ₀_ext ((1 : ℝ) - z)‖ ≤ 1 := fun z hz ↦ by
    dsimp only [ψ₀_ext]
    have him_ge : 1 ≤ ‖(1 : ℂ) - z - I‖ := by
      have him := Complex.abs_im_le_norm ((1 : ℂ) - z - I)
      simp only [Complex.sub_im, Complex.one_im, Complex.I_im, zero_sub] at him
      have hle : 1 ≤ |(-z.im - 1)| := by
        rw [abs_of_neg (by linarith)]; linarith
      exact hle.trans him
    rw [Complex.ofReal_one, norm_inv]
    exact inv_le_one_of_one_le₀ him_ge
  have hmain := pv_massless_uhp_analytic (t := 1) (x := 1) one_pos hU hsub hψ hM
  have hlim : Tendsto (fun R : ℝ ↦ TauCeti.Contour.cauchyPV (fun y : ℝ ↦ (y : ℂ)) (-R) R F)
      atTop (𝓝 ((1 / 2 : ℂ) * (ψ₀_ext 2 - ψ₀_ext 0))) := by
    simpa [F, show ((1 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) = 2 by norm_num,
      show (1 : ℂ) + 1 = 2 by norm_num,
      show ((1 : ℝ) : ℂ) - ((1 : ℝ) : ℂ) = 0 by norm_num] using hmain.2.1
  have hne : (1 / 2 : ℂ) * (ψ₀_ext 2 - ψ₀_ext 0) ≠ (1 / 2 : ℂ) * (ψ₀_ext 0 + ψ₀_ext 2) := by
    intro h
    have hψ0 : ψ₀_ext 0 = 0 := by linear_combination -h
    have : ψ₀_ext 0 = I := by dsimp [ψ₀_ext]; simp [inv_neg, Complex.inv_I]
    rw [this] at hψ0
    exact I_ne_zero hψ0
  refine ⟨hlim, hne, ?_⟩
  have hev : {w : ℂ | w ≠ (1 / 2 : ℂ) * (ψ₀_ext 0 + ψ₀_ext 2)} ∈
      𝓝 ((1 / 2 : ℂ) * (ψ₀_ext 2 - ψ₀_ext 0)) :=
    (isOpen_ne.mem_nhds hne)
  exact hlim hev

/-- **Refuted source claim (`03:288-292`, `eq:avantiwave` & `Fig. 3`)**: the `Fig. 3` open contour
`avantiContourIntegral` converges (first `ε → 0⁺`, then `R → ∞`) to `ψ₀_ext 2 - ψ₀_ext 0`,
whereas combining the Cauchy PV with the claimed `+(1/2) ψ₀(x - t) + (1/2) ψ₀(x + t)` gives
`ψ₀_ext 2`, differing by `ψ₀_ext 0 = I ≠ 0`. -/
theorem erratum_avanti_contour_mismatch :
    let ψ₀_ext : ℂ → ℂ := fun w ↦ (w - I)⁻¹
    let F : ℂ → ℂ := fun z ↦ masslessPropagatorComplex ((1 : ℝ) : ℂ) z * ψ₀_ext ((1 : ℝ) - z)
    (∀ R : ℝ, 1 < R →
      Tendsto (fun eps : ℝ ↦ avantiContourIntegral 1 R eps F) (𝓝[>] 0)
        (𝓝 (TauCeti.Contour.cauchyPV (fun y : ℝ ↦ (y : ℂ)) (-R) R F +
          (1 / 2 : ℂ) * ψ₀_ext 2 - (1 / 2 : ℂ) * ψ₀_ext 0))) ∧
    Tendsto (fun R : ℝ ↦ TauCeti.Contour.cauchyPV (fun y : ℝ ↦ (y : ℂ)) (-R) R F +
        (1 / 2 : ℂ) * ψ₀_ext 2 - (1 / 2 : ℂ) * ψ₀_ext 0)
      atTop (𝓝 (ψ₀_ext 2 - ψ₀_ext 0)) ∧
    Tendsto (fun R : ℝ ↦ TauCeti.Contour.cauchyPV (fun y : ℝ ↦ (y : ℂ)) (-R) R F +
        (1 / 2 : ℂ) * ψ₀_ext 0 + (1 / 2 : ℂ) * ψ₀_ext 2)
      atTop (𝓝 (ψ₀_ext 2)) ∧
    ψ₀_ext 2 - ψ₀_ext 0 ≠ ψ₀_ext 2 := by
  intro ψ₀_ext F
  let U : Set ℂ := {z : ℂ | -1 / 2 < z.im}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hsub : {z : ℂ | 0 ≤ z.im} ⊆ U := fun z hz ↦ by dsimp [U] at hz ⊢; linarith
  have hneU : ∀ z ∈ U, (1 : ℂ) - z - I ≠ 0 := fun z hz h0 ↦ by
    have him := congrArg Complex.im h0
    simp only [Complex.sub_im, Complex.one_im, Complex.I_im, Complex.zero_im] at him
    dsimp [U] at hz; linarith
  have hψ : DifferentiableOn ℂ (fun z ↦ ψ₀_ext ((1 : ℝ) - z)) U := by
    refine DifferentiableOn.inv ?_ fun z hz ↦ hneU z hz
    exact (((differentiableOn_const (1 : ℂ)).sub differentiableOn_id).sub
      (differentiableOn_const I))
  have hM : ∀ z : ℂ, 0 ≤ z.im → ‖ψ₀_ext ((1 : ℝ) - z)‖ ≤ 1 := fun z hz ↦ by
    dsimp only [ψ₀_ext]
    have him_ge : 1 ≤ ‖(1 : ℂ) - z - I‖ := by
      have him := Complex.abs_im_le_norm ((1 : ℂ) - z - I)
      simp only [Complex.sub_im, Complex.one_im, Complex.I_im, zero_sub] at him
      have hle : 1 ≤ |(-z.im - 1)| := by
        rw [abs_of_neg (by linarith)]; linarith
      exact hle.trans him
    rw [Complex.ofReal_one, norm_inv]
    exact inv_le_one_of_one_le₀ him_ge
  have hmain := pv_massless_uhp_analytic (t := 1) (x := 1) one_pos hU hsub hψ hM
  have hsum_eq : (1 / 2 : ℂ) * (ψ₀_ext 2 - ψ₀_ext 0) +
      (1 / 2 : ℂ) * ψ₀_ext 0 + (1 / 2 : ℂ) * ψ₀_ext 2 = ψ₀_ext 2 := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [F, show ((1 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) = 2 by norm_num,
      show (1 : ℂ) + 1 = 2 by norm_num,
      show ((1 : ℝ) : ℂ) - ((1 : ℝ) : ℂ) = 0 by norm_num] using hmain.2.2.1
  · simpa [F, show ((1 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) = 2 by norm_num,
      show (1 : ℂ) + 1 = 2 by norm_num,
      show ((1 : ℝ) : ℂ) - ((1 : ℝ) : ℂ) = 0 by norm_num] using hmain.2.2.2
  · have hlim_pv : Tendsto (fun R : ℝ ↦
        TauCeti.Contour.cauchyPV (fun y : ℝ ↦ (y : ℂ)) (-R) R F)
        atTop (𝓝 ((1 / 2 : ℂ) * (ψ₀_ext 2 - ψ₀_ext 0))) := by
      simpa [F, show ((1 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) = 2 by norm_num,
        show (1 : ℂ) + 1 = 2 by norm_num,
        show ((1 : ℝ) : ℂ) - ((1 : ℝ) : ℂ) = 0 by norm_num] using hmain.2.1
    convert ((hlim_pv.add (tendsto_const_nhds (x := (1 / 2 : ℂ) * ψ₀_ext 0))).add
      (tendsto_const_nhds (x := (1 / 2 : ℂ) * ψ₀_ext 2))) using 2
    ring
  · intro h
    have hψ0 : ψ₀_ext 0 = 0 := by linear_combination -h
    have : ψ₀_ext 0 = I := by dsimp [ψ₀_ext]; simp [inv_neg, Complex.inv_I]
    rw [this] at hψ0
    exact I_ne_zero hψ0

end Papers.arxiv_2407_00096

end
