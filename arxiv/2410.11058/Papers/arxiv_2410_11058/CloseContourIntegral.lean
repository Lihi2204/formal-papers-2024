module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas S. Bridges, "Improving Cauchy's
   Theorem in Constructive Analysis", arXiv:2410.11058, https://arxiv.org/abs/2410.11058.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Papers.arxiv_2410_11058.Defs
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
import Mathlib.Analysis.Complex.Norm
import TauCeti.Analysis.Contour.Cycle.Basic
import TauCeti.Analysis.Contour.Cycle.HomologyCauchy
import TauCeti.Analysis.Contour.Winding.Proximity
import TauCeti.Topology.MetricSpace.Thickening

/-!
# Contour Integrals of Close Piecewise-`C¹` Closed Paths

Formalizes Lemma `\ref{oct10l1}` (Bishop's close-curve lemma [BB, p. 140, (3.10)]) from
Douglas S. Bridges, *Improving Cauchy's Integral Theorem in Constructive Analysis*
(`arXiv:2410.11058`, 2024-10-14), together with double-thickening well-containment helpers and
non-vacuity and sharpness witnesses under standard Lean axioms.

## Main declarations

- `WellContained.mono_left`, `wellContained_cthickening_mono`,
  `exists_cthickening_double_wellContained`: monotonicity and double-thickening helpers for
  `WellContained`.
- `contourIntegral_eq_of_close_in_compact_differentiableOn`: equality of contour integrals for
  two closed piecewise-`C¹` paths in `K` within `ε / 2` when `K_ε ⊂⊂ U` and `f` is complex
  differentiable on `U`.
- `contourIntegral_eq_of_close_in_compact`: the `AnalyticOnNhd ℂ f U` form matching
  Lemma `\ref{oct10l1}` (`main.tex:243-251`).
- `closeContourIntegral_nonvacuity` and `closeContourIntegral_sharpness`: concrete
  non-vacuity (with nonzero integral `2 * π * I`) and sharpness (showing `K ⊂⊂ U` without
  `K_ε ⊂⊂ U` fails for `f(z) = (z - 3 / 2)⁻¹`) examples.

## Source correspondence

- `main.tex:243-251` (Lemma `\ref{oct10l1}`):
  `contourIntegral_eq_of_close_in_compact` and
  `contourIntegral_eq_of_close_in_compact_differentiableOn`.
- `main.tex:269-270` (thickening selection in Theorem `\ref{oct14t1}`):
  `exists_cthickening_double_wellContained`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_11058

noncomputable section

open Metric Set Topology

section ThickeningHelpers

variable {E : Type*}

/-- Left monotonicity of `WellContained`: any subset of a set well contained in `U` is itself
well contained in `U`. -/
theorem WellContained.mono_left [PseudoMetricSpace E] {K K' U : Set E}
    (hK' : WellContained K' U) (hsub : K ⊆ K') : WellContained K U :=
  wellContained_def.mpr
    ⟨hK'.totallyBounded.subset hsub, hK'.isOpen, hK'.isWellContained.mono_left hsub⟩

/-- Monotonicity in radius for well-contained closed thickenings: shrinking the radius preserves
`WellContained`. -/
theorem wellContained_cthickening_mono [PseudoMetricSpace E] {K U : Set E} {r₁ r₂ : ℝ}
    (hr : r₁ ≤ r₂) (h : WellContained (Metric.cthickening r₂ K) U) :
    WellContained (Metric.cthickening r₁ K) U :=
  h.mono_left (Metric.cthickening_mono hr K)

/-- For any well-contained set `K ⊂⊂ U` in a proper metric space, there exists `ε > 0` such that
both `K_{ε / 6}` and its `ε`-thickening `(K_{ε / 6})_ε` remain well contained in `U`. -/
theorem exists_cthickening_double_wellContained [MetricSpace E] [ProperSpace E]
    {K U : Set E} (hKU : WellContained K U) :
    ∃ ε : ℝ, 0 < ε ∧ WellContained (Metric.cthickening (ε / 6) K) U ∧
      WellContained (Metric.cthickening ε (Metric.cthickening (ε / 6) K)) U := by
  obtain ⟨r, hr, hrU⟩ := hKU.exists_cthickening_wellContained
  refine ⟨r / 2, half_pos hr, ?_, ?_⟩
  · exact wellContained_cthickening_mono (by linarith) hrU
  · exact hrU.mono_left ((Metric.cthickening_cthickening_subset
      (half_pos hr).le (by linarith) K).trans (Metric.cthickening_mono (by linarith) K))

end ThickeningHelpers

section CloseContourIntegral

/-- **Bishop's close-curve lemma (`DifferentiableOn` form).** Let `U ⊆ ℂ` be open, `ε > 0`, and
`K ⊆ ℂ` compact with `Metric.cthickening ε K` well contained in `U`. If `γ₀, γ₁` are closed
piecewise-`C¹` paths in `K` on `[a, b]` satisfying `‖γ₀ t - γ₁ t‖ ≤ ε / 2` for all `t ∈ [a, b]`,
then `γ₀` and `γ₁` have equal contour integrals for every function `f : ℂ → ℂ` complex
differentiable on `U`. -/
theorem contourIntegral_eq_of_close_in_compact_differentiableOn
    {U K : Set ℂ} {ε : ℝ} {γ₀ γ₁ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ}
    (hU : IsOpen U) (hε : 0 < ε) (hK : IsCompact K)
    (hKεU : WellContained (Metric.cthickening ε K) U)
    (hγ₀ : PathIn γ₀ a b K) (hγ₁ : PathIn γ₁ a b K)
    (hγ₀_pc1 : TauCeti.IsPiecewiseC1On γ₀ a b) (hγ₁_pc1 : TauCeti.IsPiecewiseC1On γ₁ a b)
    (hγ₀_cl : γ₀ a = γ₀ b) (hγ₁_cl : γ₁ a = γ₁ b)
    (hclose : ∀ t ∈ Set.Icc a b, ‖γ₀ t - γ₁ t‖ ≤ ε / 2)
    (hf : DifferentiableOn ℂ f U) :
    (∫ t in a..b, deriv γ₀ t • f (γ₀ t)) = ∫ t in a..b, deriv γ₁ t • f (γ₁ t) := by
  have hab : a < b := hγ₀.lt
  have hγ₀_maps : Set.MapsTo γ₀ (Set.Icc a b) K := ((pathIn_compact_iff hK).mp hγ₀).2.2
  have hγ₁_maps : Set.MapsTo γ₁ (Set.Icc a b) K := ((pathIn_compact_iff hK).mp hγ₁).2.2
  have hKne : K.Nonempty := ⟨γ₀ a, hγ₀_maps (left_mem_Icc.mpr hab.le)⟩
  have hKU : K ⊆ U := (Metric.self_subset_cthickening K).trans hKεU.subset
  let C₀ : TauCeti.Contour.Cycle :=
    FreeAbelianGroup.of (TauCeti.Contour.PiecewiseC1ClosedCurve.of γ₀ hγ₀_pc1 hγ₀_cl)
  let C₁ : TauCeti.Contour.Cycle :=
    FreeAbelianGroup.of (TauCeti.Contour.PiecewiseC1ClosedCurve.of γ₁ hγ₁_pc1 hγ₁_cl)
  have hC₀_in : TauCeti.Contour.Cycle.IsIn C₀ U := by
    rw [TauCeti.Contour.Cycle.isIn_of_raw_iff, Set.uIcc_of_le hab.le]
    exact hγ₀_maps.mono_right hKU
  have hC₁_in : TauCeti.Contour.Cycle.IsIn C₁ U := by
    rw [TauCeti.Contour.Cycle.isIn_of_raw_iff, Set.uIcc_of_le hab.le]
    exact hγ₁_maps.mono_right hKU
  have hdiff_in : TauCeti.Contour.Cycle.IsIn (C₀ - C₁) U := by
    rw [sub_eq_add_neg]
    exact hC₀_in.add (TauCeti.Contour.Cycle.isIn_neg_iff.mpr hC₁_in)
  have hdiff_null : TauCeti.Contour.Cycle.IsNullHomologous (C₀ - C₁) U := by
    rw [TauCeti.Contour.Cycle.isNullHomologous_iff]
    intro w hwU
    have hw_not_thick : w ∉ Metric.cthickening ε K := fun hw ↦ hwU (hKεU.subset hw)
    have hw_dist : ε < Metric.infDist w K := by
      rw [TauCeti.mem_cthickening_iff_infDist_le hKne hε.le] at hw_not_thick
      exact lt_of_not_ge hw_not_thick
    have hlt : ∀ t ∈ Set.uIcc a b, dist (γ₁ t) (γ₀ t) < dist (γ₀ t) w := by
      intro t ht
      rw [Set.uIcc_of_le hab.le] at ht
      have h1 : dist (γ₁ t) (γ₀ t) ≤ ε / 2 := by
        rw [dist_comm, Complex.dist_eq]
        exact hclose t ht
      have h2 : ε < dist (γ₀ t) w := by
        rw [dist_comm]
        exact hw_dist.trans_le (Metric.infDist_le_dist_of_mem (hγ₀_maps ht))
      linarith
    have hw_eq : TauCeti.Contour.windingNumber γ₁ a b w =
        TauCeti.Contour.windingNumber γ₀ a b w :=
      hγ₀_pc1.windingNumber_eq_of_dist_lt_dist hγ₁_pc1 hγ₀_cl hγ₁_cl hlt
    rw [map_sub, sub_eq_zero,
      TauCeti.Contour.Cycle.windingNumber_of_raw γ₀ hγ₀_pc1 hγ₀_cl w,
      TauCeti.Contour.Cycle.windingNumber_of_raw γ₁ hγ₁_pc1 hγ₁_cl w, hw_eq]
  have hint_zero : TauCeti.Contour.Cycle.integral f (C₀ - C₁) = 0 :=
    TauCeti.Contour.Cycle.homologyCauchyTheorem hU hdiff_in hf hdiff_null
  rw [map_sub, sub_eq_zero,
    TauCeti.Contour.Cycle.integral_of_raw γ₀ hγ₀_pc1 hγ₀_cl f,
    TauCeti.Contour.Cycle.integral_of_raw γ₁ hγ₁_pc1 hγ₁_cl f] at hint_zero
  exact hint_zero

/-- **Bishop's close-curve lemma (`AnalyticOnNhd` form).** Let `U ⊆ ℂ` be open,
`ε > 0`, and `K ⊆ ℂ` compact with `Metric.cthickening ε K` well contained in `U`. If `γ₀, γ₁`
are closed piecewise-`C¹` paths in `K` on `[a, b]` satisfying `‖γ₀ t - γ₁ t‖ ≤ ε / 2` for all
`t ∈ [a, b]`, then `γ₀` and `γ₁` have equal contour integrals for every function `f : ℂ → ℂ`
analytic on `U`. -/
theorem contourIntegral_eq_of_close_in_compact
    {U K : Set ℂ} {ε : ℝ} {γ₀ γ₁ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ}
    (hU : IsOpen U) (hε : 0 < ε) (hK : IsCompact K)
    (hKεU : WellContained (Metric.cthickening ε K) U)
    (hγ₀ : PathIn γ₀ a b K) (hγ₁ : PathIn γ₁ a b K)
    (hγ₀_pc1 : TauCeti.IsPiecewiseC1On γ₀ a b) (hγ₁_pc1 : TauCeti.IsPiecewiseC1On γ₁ a b)
    (hγ₀_cl : γ₀ a = γ₀ b) (hγ₁_cl : γ₁ a = γ₁ b)
    (hclose : ∀ t ∈ Set.Icc a b, ‖γ₀ t - γ₁ t‖ ≤ ε / 2)
    (hf : AnalyticOnNhd ℂ f U) :
    (∫ t in a..b, deriv γ₀ t • f (γ₀ t)) = ∫ t in a..b, deriv γ₁ t • f (γ₁ t) :=
  contourIntegral_eq_of_close_in_compact_differentiableOn hU hε hK hKεU hγ₀ hγ₁
    hγ₀_pc1 hγ₁_pc1 hγ₀_cl hγ₁_cl hclose hf.differentiableOn

end CloseContourIntegral

section Examples

private theorem hasDerivAt_circle_shifted (c : ℂ) (r : ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c + (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * s))
      ((2 * Real.pi * Complex.I) * ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t))) t := by
  have harg : HasDerivAt (fun s : ℝ ↦ (2 * Real.pi * Complex.I) * (s : ℂ))
      (2 * Real.pi * Complex.I) t := by
    simpa using ((Complex.ofRealCLM.hasDerivAt).const_mul (2 * Real.pi * Complex.I))
  have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * s))
      (Complex.exp (2 * Real.pi * Complex.I * t) * (2 * Real.pi * Complex.I)) t :=
    harg.cexp
  have hmul := hexp.const_mul (r : ℂ)
  have hadd := hmul.const_add c
  convert hadd using 1
  ring

private theorem contDiff_circle_shifted (c : ℂ) (r : ℝ) :
    ContDiff ℝ 1 (fun t : ℝ ↦ c + (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t)) := by
  refine ContDiff.add contDiff_const (ContDiff.mul contDiff_const ?_)
  exact Complex.contDiff_exp.comp
    (contDiff_const.mul (Complex.ofRealCLM.contDiff))

private theorem integral_circle_shifted_inv (c : ℂ) {r : ℝ} (hr : r ≠ 0) :
    (∫ t in (0 : ℝ)..1,
      deriv (fun s : ℝ ↦ c + (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * s)) t •
        ((c + (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t)) - c)⁻¹) =
      2 * Real.pi * Complex.I := by
  have hcongr : Set.EqOn
      (fun t : ℝ ↦
        deriv (fun s : ℝ ↦ c + (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * s)) t •
          ((c + (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t)) - c)⁻¹)
      (fun _ : ℝ ↦ 2 * Real.pi * Complex.I) (Set.uIcc 0 1) := by
    intro t _
    dsimp only
    rw [(hasDerivAt_circle_shifted c r t).deriv, smul_eq_mul, add_sub_cancel_left]
    have hmul_ne : (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hr) (Complex.exp_ne_zero _)
    rw [mul_assoc, mul_inv_cancel₀ hmul_ne, mul_one]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const,
    sub_zero, one_smul]

/-- **Non-vacuity witness for `contourIntegral_eq_of_close_in_compact`:** in the punctured disk
`U = ball 0 3 \ {0}` with compact annulus `K = {z : ℂ | 3 / 4 ≤ ‖z‖ ∧ ‖z‖ ≤ 1}` and `ε = 1 / 2`,
the unit circle `γ₀(t) = exp (2πit)` and the distinct closed perturbation
`γ₁(t) = (1 / 8) + (7 / 8) * exp (2πit)` satisfy every hypothesis of
`contourIntegral_eq_of_close_in_compact` with `f(z) = z⁻¹` analytic on `U`, and both contour
integrals equal `2 * π * I ≠ 0`. -/
theorem closeContourIntegral_nonvacuity :
    ∃ (U K : Set ℂ) (ε : ℝ) (γ₀ γ₁ : ℝ → ℂ) (a b : ℝ) (f : ℂ → ℂ),
      IsOpen U ∧ 0 < ε ∧ IsCompact K ∧ WellContained (Metric.cthickening ε K) U ∧
      PathIn γ₀ a b K ∧ PathIn γ₁ a b K ∧
      TauCeti.IsPiecewiseC1On γ₀ a b ∧ TauCeti.IsPiecewiseC1On γ₁ a b ∧
      γ₀ a = γ₀ b ∧ γ₁ a = γ₁ b ∧
      (∀ t ∈ Set.Icc a b, ‖γ₀ t - γ₁ t‖ ≤ ε / 2) ∧
      AnalyticOnNhd ℂ f U ∧
      γ₀ ≠ γ₁ ∧
      (∫ t in a..b, deriv γ₀ t • f (γ₀ t)) = ∫ t in a..b, deriv γ₁ t • f (γ₁ t) ∧
      (∫ t in a..b, deriv γ₀ t • f (γ₀ t)) = 2 * Real.pi * Complex.I ∧
      (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
  let U : Set ℂ := Metric.ball (0 : ℂ) 3 \ {(0 : ℂ)}
  let K : Set ℂ := {z : ℂ | (3 / 4 : ℝ) ≤ ‖z‖ ∧ ‖z‖ ≤ 1}
  let ε : ℝ := 1 / 2
  let γ₀ : ℝ → ℂ := fun t ↦ 0 + ((1 : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t)
  let γ₁ : ℝ → ℂ :=
    fun t ↦ (1 / 8 : ℂ) + ((7 / 8 : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t)
  let f : ℂ → ℂ := fun z ↦ z⁻¹
  have hU : IsOpen U := Metric.isOpen_ball.sdiff isClosed_singleton
  have hε : (0 : ℝ) < ε := by norm_num [ε]
  have hK_closed : IsClosed K :=
    (isClosed_Icc (a := (3 / 4 : ℝ)) (b := 1)).preimage continuous_norm
  have hK_bdd : Bornology.IsBounded K :=
    (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset fun z hz ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using hz.2
  have hK : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  have hKne : K.Nonempty := ⟨1, by norm_num [K]⟩
  have hK_thick_compact : IsCompact (Metric.cthickening ε K) :=
    isCompact_cthickening_of_totallyBounded hK.totallyBounded ε
  have hK_thick_sub : Metric.cthickening ε K ⊆ U := by
    intro z hz
    rw [TauCeti.mem_cthickening_iff_infDist_le hKne hε.le] at hz
    have hlt : Metric.infDist z K < 5 / 8 := by norm_num [ε] at hz; linarith
    obtain ⟨w, hwK, hwdist⟩ := (Metric.infDist_lt_iff hKne).mp hlt
    have hwz_dist : ‖z - w‖ < 5 / 8 := by simpa [dist_eq_norm] using hwdist
    have hzw_dist : ‖w - z‖ < 5 / 8 := by simpa [norm_sub_rev] using hwz_dist
    have hlo : (1 / 8 : ℝ) < ‖z‖ := by
      have htri : ‖w‖ ≤ ‖z‖ + ‖w - z‖ := by
        simpa [add_sub_cancel] using norm_add_le z (w - z)
      linarith [hwK.1, htri, hzw_dist]
    have hhi : ‖z‖ < 3 := by
      have htri : ‖z‖ ≤ ‖w‖ + ‖z - w‖ := by
        simpa [add_sub_cancel] using norm_add_le w (z - w)
      linarith [hwK.2, htri, hwz_dist]
    refine ⟨?_, ?_⟩
    · simpa [Metric.mem_ball, dist_zero_right] using hhi
    · intro hz0
      rw [Set.mem_singleton_iff] at hz0
      rw [hz0, norm_zero] at hlo
      norm_num at hlo
  have hKεU : WellContained (Metric.cthickening ε K) U :=
    (wellContained_iff_subset_of_isCompact hK_thick_compact hU).mpr hK_thick_sub
  have hexp_norm : ∀ t : ℝ, ‖Complex.exp (2 * Real.pi * Complex.I * t)‖ = 1 := fun t ↦ by
    have h : (2 * Real.pi * Complex.I * (t : ℂ)) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h, Complex.norm_exp_ofReal_mul_I]
  have hγ₀_mem : ∀ t : ℝ, γ₀ t ∈ K := fun t ↦ by
    have hn : ‖γ₀ t‖ = 1 := by simpa [γ₀] using hexp_norm t
    exact ⟨by linarith, by linarith⟩
  have hγ₁_mem : ∀ t : ℝ, γ₁ t ∈ K := fun t ↦ by
    let u : ℂ := ((7 / 8 : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t)
    have hu : ‖u‖ = 7 / 8 := by
      dsimp [u]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num), hexp_norm, mul_one]
    have h8 : ‖(1 / 8 : ℂ)‖ = 1 / 8 := by norm_num
    have hlo : (3 / 4 : ℝ) ≤ ‖γ₁ t‖ := by
      have htri : ‖γ₁ t + -(1 / 8 : ℂ)‖ ≤ ‖γ₁ t‖ + ‖-(1 / 8 : ℂ)‖ :=
        norm_add_le (γ₁ t) (-(1 / 8 : ℂ))
      have heq : γ₁ t + -(1 / 8 : ℂ) = u := by simp [γ₁, u]
      rw [heq, norm_neg, h8, hu] at htri
      linarith
    have hhi : ‖γ₁ t‖ ≤ 1 := by
      have htri : ‖γ₁ t‖ ≤ ‖(1 / 8 : ℂ)‖ + ‖u‖ := norm_add_le (1 / 8 : ℂ) u
      rw [h8, hu] at htri
      linarith
    exact ⟨hlo, hhi⟩
  have hγ₀_pc1 : TauCeti.IsPiecewiseC1On γ₀ 0 1 :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn (contDiff_circle_shifted 0 1).contDiffOn
  have hγ₁_pc1 : TauCeti.IsPiecewiseC1On γ₁ 0 1 :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn (contDiff_circle_shifted (1 / 8) (7 / 8)).contDiffOn
  have hγ₀_path : PathIn γ₀ 0 1 K :=
    (pathIn_compact_iff hK).mpr ⟨zero_lt_one, hγ₀_pc1.continuousOn.mono
      (by rw [Set.uIcc_of_le zero_le_one]), fun t _ ↦ hγ₀_mem t⟩
  have hγ₁_path : PathIn γ₁ 0 1 K :=
    (pathIn_compact_iff hK).mpr ⟨zero_lt_one, hγ₁_pc1.continuousOn.mono
      (by rw [Set.uIcc_of_le zero_le_one]), fun t _ ↦ hγ₁_mem t⟩
  have hγ₀_cl : γ₀ 0 = γ₀ 1 := by
    simp [γ₀, Complex.exp_two_pi_mul_I]
  have hγ₁_cl : γ₁ 0 = γ₁ 1 := by
    simp [γ₁, Complex.exp_two_pi_mul_I]
  have hclose : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖γ₀ t - γ₁ t‖ ≤ ε / 2 := fun t _ ↦ by
    have hdiff : γ₀ t - γ₁ t =
        (1 / 8 : ℂ) * (Complex.exp (2 * Real.pi * Complex.I * t) - 1) := by
      simp [γ₀, γ₁]; ring
    rw [hdiff, norm_mul]
    have hnorm8 : ‖(1 / 8 : ℂ)‖ = 1 / 8 := by norm_num
    have hnorm_sub : ‖Complex.exp (2 * Real.pi * Complex.I * t) - 1‖ ≤ 2 := by
      calc ‖Complex.exp (2 * Real.pi * Complex.I * t) - 1‖
          ≤ ‖Complex.exp (2 * Real.pi * Complex.I * t)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [hexp_norm, norm_one]; norm_num
    rw [hnorm8]
    norm_num [ε]
    linarith
  have hf : AnalyticOnNhd ℂ f U := fun z hz ↦
    analyticAt_id.inv hz.2
  have hne : γ₀ ≠ γ₁ := by
    intro heq
    have hhalf := congrArg (fun g : ℝ → ℂ ↦ g (1 / 2)) heq
    have hexp_half : Complex.exp (2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ)) = -1 := by
      have : (2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ)) = Real.pi * Complex.I := by
        push_cast; ring
      rw [this, Complex.exp_pi_mul_I]
    simp only [γ₀, γ₁, Complex.ofReal_one, one_mul, zero_add, hexp_half] at hhalf
    norm_num at hhalf
  have heq := contourIntegral_eq_of_close_in_compact hU hε hK hKεU hγ₀_path hγ₁_path
    hγ₀_pc1 hγ₁_pc1 hγ₀_cl hγ₁_cl hclose hf
  have hint₀ : (∫ t in (0 : ℝ)..1, deriv γ₀ t • f (γ₀ t)) = 2 * Real.pi * Complex.I := by
    simpa [γ₀, f, sub_zero] using integral_circle_shifted_inv 0 one_ne_zero
  have hnz : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  exact ⟨U, K, ε, γ₀, γ₁, 0, 1, f, hU, hε, hK, hKεU, hγ₀_path, hγ₁_path, hγ₀_pc1, hγ₁_pc1,
    hγ₀_cl, hγ₁_cl, hclose, hf, hne, heq, hint₀, hnz⟩

/-- **Sharpness witness for `contourIntegral_eq_of_close_in_compact`:** retaining `K ⊂⊂ U`
(in particular `K ⊆ U`) and every other hypothesis of `contourIntegral_eq_of_close_in_compact`
while dropping `WellContained (Metric.cthickening ε K) U` allows the conclusion to fail.
Specifically, on `U = ball 0 4 \ {3 / 2}` with compact sphere `K = sphere (3 / 2) 1 ⊂⊂ U`,
`ε = 4`, `γ₀(t) = 3 / 2 + exp (2πit)`, `γ₁(t) = 5 / 2`, and `f(z) = (z - 3 / 2)⁻¹`, all
remaining hypotheses hold, `¬ WellContained (Metric.cthickening ε K) U`, and
`∫_{γ₀} f = 2 * π * I ≠ 0 = ∫_{γ₁} f`. -/
theorem closeContourIntegral_sharpness :
    ∃ (U K : Set ℂ) (ε : ℝ) (γ₀ γ₁ : ℝ → ℂ) (a b : ℝ) (f : ℂ → ℂ),
      IsOpen U ∧ 0 < ε ∧ IsCompact K ∧ WellContained K U ∧
      ¬ WellContained (Metric.cthickening ε K) U ∧
      PathIn γ₀ a b K ∧ PathIn γ₁ a b K ∧
      TauCeti.IsPiecewiseC1On γ₀ a b ∧ TauCeti.IsPiecewiseC1On γ₁ a b ∧
      γ₀ a = γ₀ b ∧ γ₁ a = γ₁ b ∧
      (∀ t ∈ Set.Icc a b, ‖γ₀ t - γ₁ t‖ ≤ ε / 2) ∧
      AnalyticOnNhd ℂ f U ∧
      (∫ t in a..b, deriv γ₀ t • f (γ₀ t)) ≠ ∫ t in a..b, deriv γ₁ t • f (γ₁ t) := by
  let U : Set ℂ := Metric.ball (0 : ℂ) 4 \ {(3 / 2 : ℂ)}
  let K : Set ℂ := Metric.sphere (3 / 2 : ℂ) 1
  let ε : ℝ := 4
  let γ₀ : ℝ → ℂ :=
    fun t ↦ (3 / 2 : ℂ) + ((1 : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t)
  let γ₁ : ℝ → ℂ := fun _ ↦ (5 / 2 : ℂ)
  let f : ℂ → ℂ := fun z ↦ (z - 3 / 2)⁻¹
  have hU : IsOpen U := Metric.isOpen_ball.sdiff isClosed_singleton
  have hε : (0 : ℝ) < ε := by norm_num [ε]
  have hK : IsCompact K := isCompact_sphere (3 / 2 : ℂ) 1
  have hK_sub : K ⊆ U := by
    intro z hz
    rw [Metric.mem_sphere, dist_eq_norm] at hz
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right]
      have htri := norm_add_le (3 / 2 : ℂ) (z - 3 / 2)
      have heq : (3 / 2 : ℂ) + (z - 3 / 2) = z := by ring
      have h32 : ‖(3 / 2 : ℂ)‖ = 3 / 2 := by norm_num
      rw [heq] at htri
      linarith
    · intro hz0
      rw [Set.mem_singleton_iff] at hz0
      rw [hz0, sub_self, norm_zero] at hz
      norm_num at hz
  have hKU : WellContained K U := (wellContained_iff_subset_of_isCompact hK hU).mpr hK_sub
  have h52_mem : (5 / 2 : ℂ) ∈ K := by
    rw [Metric.mem_sphere, dist_eq_norm]
    norm_num
  have hnot_thick : ¬ WellContained (Metric.cthickening ε K) U := by
    intro hwc
    have hmem : (3 / 2 : ℂ) ∈ Metric.cthickening ε K := by
      rw [TauCeti.mem_cthickening_iff_infDist_le ⟨5 / 2, h52_mem⟩ hε.le]
      calc Metric.infDist (3 / 2 : ℂ) K ≤ dist (3 / 2 : ℂ) (5 / 2 : ℂ) :=
            Metric.infDist_le_dist_of_mem h52_mem
        _ ≤ ε := by rw [dist_eq_norm]; norm_num [ε]
    exact (hwc.subset hmem).2 rfl
  have hexp_norm : ∀ t : ℝ, ‖Complex.exp (2 * Real.pi * Complex.I * t)‖ = 1 := fun t ↦ by
    have h : (2 * Real.pi * Complex.I * (t : ℂ)) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h, Complex.norm_exp_ofReal_mul_I]
  have hγ₀_pc1 : TauCeti.IsPiecewiseC1On γ₀ 0 1 :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn (contDiff_circle_shifted (3 / 2) 1).contDiffOn
  have hγ₁_pc1 : TauCeti.IsPiecewiseC1On γ₁ 0 1 :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn contDiffOn_const
  have hγ₀_path : PathIn γ₀ 0 1 K :=
    (pathIn_compact_iff hK).mpr ⟨zero_lt_one, hγ₀_pc1.continuousOn.mono
      (by rw [Set.uIcc_of_le zero_le_one]), fun t _ ↦ by
        simp [K, γ₀, hexp_norm]⟩
  have hγ₁_path : PathIn γ₁ 0 1 K :=
    (pathIn_compact_iff hK).mpr ⟨zero_lt_one, continuousOn_const, fun _ _ ↦ h52_mem⟩
  have hγ₀_cl : γ₀ 0 = γ₀ 1 := by
    simp [γ₀, Complex.exp_two_pi_mul_I]
  have hγ₁_cl : γ₁ 0 = γ₁ 1 := rfl
  have hclose : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖γ₀ t - γ₁ t‖ ≤ ε / 2 := fun t _ ↦ by
    have hdiff : γ₀ t - γ₁ t = Complex.exp (2 * Real.pi * Complex.I * t) - 1 := by
      simp [γ₀, γ₁]; ring
    rw [hdiff]
    calc ‖Complex.exp (2 * Real.pi * Complex.I * t) - 1‖
        ≤ ‖Complex.exp (2 * Real.pi * Complex.I * t)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ ε / 2 := by rw [hexp_norm, norm_one]; norm_num [ε]
  have hf : AnalyticOnNhd ℂ f U := fun z hz ↦
    (analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hz.2)
  have hint₀ : (∫ t in (0 : ℝ)..1, deriv γ₀ t • f (γ₀ t)) = 2 * Real.pi * Complex.I := by
    simpa [γ₀, f] using integral_circle_shifted_inv (3 / 2) one_ne_zero
  have hint₁ : (∫ t in (0 : ℝ)..1, deriv γ₁ t • f (γ₁ t)) = 0 := by
    simp [γ₁]
  have hne : (∫ t in (0 : ℝ)..1, deriv γ₀ t • f (γ₀ t)) ≠
      ∫ t in (0 : ℝ)..1, deriv γ₁ t • f (γ₁ t) := by
    rw [hint₀, hint₁]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  exact ⟨U, K, ε, γ₀, γ₁, 0, 1, f, hU, hε, hK, hKU, hnot_thick, hγ₀_path, hγ₁_path,
    hγ₀_pc1, hγ₁_pc1, hγ₀_cl, hγ₁_cl, hclose, hf, hne⟩

end Examples

end

end Papers.arxiv_2410_11058
