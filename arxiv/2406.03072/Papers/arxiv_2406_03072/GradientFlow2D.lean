module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashok Vardhan Makkuva, Marco Bondaschi,
   Chanakya Ekbote, Adway Girish, Alliot Nagle, Hyeji Kim, Michael Gastpar, "Local to Global:
   Learning Dynamics and Effect of Initialization for Transformers", arXiv:2406.03072 (v1),
   https://arxiv.org/abs/2406.03072v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03072.CanonicalLandscape
public import Papers.arxiv_2406_03072.EnergyFunction
public import PaperLib.Optimization.VariationalAnalysis.AnalyticGradientFlow

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.MeasureTheory.Function.MetricDerivative.Basic

/-!
# 2D Gradient Flow Existence, Energy Conservation, and Kurdyka-Lojasiewicz Convergence

This module formalizes, under standard Lean axioms, the continuous-time gradient flow of the
optimal-bias 2D canonical transformer loss `canonicalLoss` on `EuclideanSpace ℝ (Fin 2)` for
interior Markov switching probabilities `p, q ∈ (0, 1)` and context length `1 ≤ N`. It establishes
`C¹` regularity and coordinate ODE formulas, loss antitonicity, Grönwall half-plane and axis
invariance, conservation of `flowEnergy2D` off `yAxis2D`, compact a priori trapping, global forward
ODE existence and uniqueness for every initialization `θ₀ ∈ ℝ²`, finite-length Kurdyka-Łojasiewicz
convergence to a stationary point `θ_lim`, and limit-point energy conservation.

## Main declarations

- `IsGradientFlow2D`, `isGradientFlow2D_def`, `continuous_gradient_canonicalLoss`,
  `continuousOn_of_isGradientFlow2D`, `hasDerivAt_of_isGradientFlow2D`,
  `contDiffOn_of_isGradientFlow2D`, `isGradientFlow2D_iff_contDiffOn_and_derivWithin`:
  2D gradient-flow trajectory predicate and equivalence with `C¹` solutions on `[0, ∞)`.
- `hasDerivWithinAt_coord0_of_isGradientFlow2D`, `hasDerivWithinAt_coord1_of_isGradientFlow2D`,
  `hasDerivAt_coord0_of_isGradientFlow2D`, `hasDerivAt_coord1_of_isGradientFlow2D`,
  `hasDerivWithinAt_canonicalLoss_of_isGradientFlow2D`,
  `antitoneOn_canonicalLoss_of_isGradientFlow2D`, `canonicalLoss_le_init_of_isGradientFlow2D`,
  `effectiveScalar_le_eStar_of_isGradientFlow2D`,
  `eStar_le_effectiveScalar_of_isGradientFlow2D`: coordinate ODE derivatives, loss dissipation, and
  scalar barrier invariance relative to `eStar p q`.
- `coord1_eq_zero_of_isGradientFlow2D`, `coord1_pos_of_isGradientFlow2D`,
  `coord1_neg_of_isGradientFlow2D`, `mem_yAxis2D_of_isGradientFlow2D`,
  `not_mem_yAxis2D_of_isGradientFlow2D`, `coord0_eq_zero_of_isGradientFlow2D`,
  `coord0_pos_of_isGradientFlow2D`, `coord0_neg_of_isGradientFlow2D`,
  `mem_xAxis2D_of_isGradientFlow2D`, `not_mem_xAxis2D_of_isGradientFlow2D`,
  `flowEnergy2D_eq_init_of_isGradientFlow2D`, `flowEnergy2D_const_and_yAxis2D`: coordinate
  sign/axis invariance and conservation of `flowEnergy2D` along every trajectory starting off
  `yAxis2D`.
- `existsUnique_gradientFlow2D`, `gradientFlow2D_convergence`,
  `flowEnergy2D_lim_of_not_mem_yAxis2D`, `mem_yAxis2D_lim_of_mem_yAxis2D`,
  `flowEnergy2D_lim_and_yAxis2D`: global `[0, ∞)` existence and uniqueness, boundedness, finite
  metric length, convergence to a critical point, and limit energy / barrier invariance.

## Source correspondence

- `arXiv:2406.03072v1`, `learning_dynamics.tex`.
- `arXiv:2406.03072v1`, `gf_analysis.tex`.
- `arXiv:2406.03072v1`, `proofs_gf_analysis.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_03072

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Matrix RealInnerProductSpace InnerProductSpace

/-! ### Private Grönwall, scalar sublevel, and compact trapping helpers -/

section PrivateFlowHelpers

private lemma norm_coord_le_norm2D (θ : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |θ i| ≤ ‖θ‖ := by
  have hsq : |θ i| ^ 2 ≤ ‖θ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Real.norm_eq_abs] <;>
      nlinarith [sq_nonneg |θ 0|, sq_nonneg |θ 1|]
  nlinarith [abs_nonneg (θ i), norm_nonneg θ]

private lemma norm_le_abs_add_abs2D (θ : EuclideanSpace ℝ (Fin 2)) :
    ‖θ‖ ≤ |θ 0| + |θ 1| := by
  have hsq : ‖θ‖ ^ 2 ≤ (|θ 0| + |θ 1|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs]
    nlinarith [abs_nonneg (θ 0), abs_nonneg (θ 1)]
  nlinarith [norm_nonneg θ, abs_nonneg (θ 0), abs_nonneg (θ 1)]

private lemma vec2_eq_smul_single_add (a b : ℝ) :
    (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) =
      a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1 := by
  ext i
  fin_cases i <;> simp

private lemma vec2_zero_snd_eq_smul_single (e : ℝ) :
    (!₂[e, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) = e • EuclideanSpace.single 0 1 := by
  ext i
  fin_cases i <;> simp

/-- Scalar Grönwall sign-invariance on `[0, T]`: if `|u' s| ≤ C * |u s|` on `[0, T]`, then `u`
preserves `= 0`, `> 0`, and `< 0` from `0` to `T`. -/
private lemma gronwall_sign_on_Icc {u u' : ℝ → ℝ} {T C : ℝ} (hT : 0 ≤ T)
    (hu : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt u (u' s) (Set.Icc 0 T) s)
    (hbnd : ∀ s ∈ Set.Icc 0 T, |u' s| ≤ C * |u s|) :
    (u 0 = 0 → u T = 0) ∧ (0 < u 0 → 0 < u T) ∧ (u 0 < 0 → u T < 0) := by
  have hu_cont : ContinuousOn u (Set.Icc 0 T) := fun s hs ↦ (hu s hs).continuousWithinAt
  have hmul_le : ∀ s ∈ Set.Icc 0 T, |u s * u' s| ≤ C * u s ^ 2 := fun s hs ↦ by
    calc |u s * u' s| = |u s| * |u' s| := abs_mul (u s) (u' s)
      _ ≤ |u s| * (C * |u s|) := mul_le_mul_of_nonneg_left (hbnd s hs) (abs_nonneg _)
      _ = C * u s ^ 2 := by rw [← sq_abs]; ring
  let gPos : ℝ → ℝ := fun s ↦ Real.exp (-2 * C * s) * u s ^ 2
  have hgPos_deriv : ∀ s ∈ Set.Icc 0 T,
      HasDerivWithinAt gPos
        (2 * Real.exp (-2 * C * s) * (u s * u' s - C * u s ^ 2)) (Set.Icc 0 T) s := by
    intro s hs
    have hexp : HasDerivWithinAt (fun r ↦ Real.exp (-2 * C * r))
        (-2 * C * Real.exp (-2 * C * s)) (Set.Icc 0 T) s := by
      have hlin : HasDerivAt (fun r : ℝ ↦ -2 * C * r) (-2 * C) s := by
        simpa using (hasDerivAt_id s).const_mul (-2 * C)
      exact ((Real.hasDerivAt_exp (-2 * C * s)).comp s hlin).congr_deriv
        (by ring) |>.hasDerivWithinAt
    have hsq : HasDerivWithinAt (fun r ↦ u r ^ 2) (2 * u s * u' s) (Set.Icc 0 T) s :=
      ((hasDerivAt_pow 2 (u s)).comp_hasDerivWithinAt s (hu s hs)).congr_deriv (by ring)
    exact (hexp.mul hsq).congr_deriv (by ring)
  have hgPos_anti : AntitoneOn gPos (Set.Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (fun s hs ↦ (hgPos_deriv s hs).continuousWithinAt)
      (fun s hs ↦ (hgPos_deriv s (Ioo_subset_Icc_self (interior_Icc.subset hs))).mono
        interior_subset)
      fun s hs ↦ ?_
    have hs' : s ∈ Set.Icc 0 T := Ioo_subset_Icc_self (interior_Icc.subset hs)
    have hle : u s * u' s ≤ C * u s ^ 2 := (le_abs_self _).trans (hmul_le s hs')
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hle)
  let gNeg : ℝ → ℝ := fun s ↦ Real.exp (2 * C * s) * u s ^ 2
  have hgNeg_deriv : ∀ s ∈ Set.Icc 0 T,
      HasDerivWithinAt gNeg
        (2 * Real.exp (2 * C * s) * (u s * u' s + C * u s ^ 2)) (Set.Icc 0 T) s := by
    intro s hs
    have hexp : HasDerivWithinAt (fun r ↦ Real.exp (2 * C * r))
        (2 * C * Real.exp (2 * C * s)) (Set.Icc 0 T) s := by
      have hlin : HasDerivAt (fun r : ℝ ↦ 2 * C * r) (2 * C) s := by
        simpa using (hasDerivAt_id s).const_mul (2 * C)
      exact ((Real.hasDerivAt_exp (2 * C * s)).comp s hlin).congr_deriv
        (by ring) |>.hasDerivWithinAt
    have hsq : HasDerivWithinAt (fun r ↦ u r ^ 2) (2 * u s * u' s) (Set.Icc 0 T) s :=
      ((hasDerivAt_pow 2 (u s)).comp_hasDerivWithinAt s (hu s hs)).congr_deriv (by ring)
    exact (hexp.mul hsq).congr_deriv (by ring)
  have hgNeg_mono : MonotoneOn gNeg (Set.Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
      (fun s hs ↦ (hgNeg_deriv s hs).continuousWithinAt)
      (fun s hs ↦ (hgNeg_deriv s (Ioo_subset_Icc_self (interior_Icc.subset hs))).mono
        interior_subset)
      fun s hs ↦ ?_
    have hs' : s ∈ Set.Icc 0 T := Ioo_subset_Icc_self (interior_Icc.subset hs)
    have hge : -(C * u s ^ 2) ≤ u s * u' s :=
      (neg_le_neg (hmul_le s hs')).trans (neg_abs_le _)
    exact mul_nonneg (by positivity) (by linarith)
  have hzero : u 0 = 0 → u T = 0 := fun hu0 ↦ by
    have hle := hgPos_anti ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
    dsimp only [gPos] at hle
    rw [hu0, zero_pow two_ne_zero, mul_zero] at hle
    have hexp_pos : 0 < Real.exp (-2 * C * T) := Real.exp_pos _
    have hsq0 : u T ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle hexp_pos
    exact sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
  have hne_on : u 0 ≠ 0 → ∀ s ∈ Set.Icc 0 T, u s ≠ 0 := fun hu0 s hs hus ↦ by
    have hge := hgNeg_mono ⟨le_rfl, hT⟩ hs hs.1
    dsimp only [gNeg] at hge
    rw [mul_zero, Real.exp_zero, one_mul, hus, zero_pow two_ne_zero, mul_zero] at hge
    exact hu0 (sq_eq_zero_iff.mp (le_antisymm hge (sq_nonneg _)))
  refine ⟨hzero, fun hpos ↦ ?_, fun hneg ↦ ?_⟩
  · by_contra hle
    push Not at hle
    have hneT : u T ≠ 0 := hne_on hpos.ne' T ⟨hT, le_rfl⟩
    have hltT : u T < 0 := lt_of_le_of_ne hle hneT
    obtain ⟨s, hs, hus⟩ := intermediate_value_Icc' hT hu_cont ⟨hltT.le, hpos.le⟩
    exact hne_on hpos.ne' s hs hus
  · by_contra hge
    push Not at hge
    have hneT : u T ≠ 0 := hne_on hneg.ne T ⟨hT, le_rfl⟩
    have hgtT : 0 < u T := lt_of_le_of_ne hge hneT.symm
    obtain ⟨s, hs, hus⟩ := intermediate_value_Icc hT hu_cont ⟨hneg.le, hgtT.le⟩
    exact hne_on hneg.ne s hs hus

private lemma exists_abs_le_of_phi_le {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (C : ℝ) :
    ∃ M ≥ (1 : ℝ), ∀ E : ℝ, phi p q E ≤ C → |E| ≤ M := by
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp
    ((tendsto_phi_atTop hp hq).eventually (eventually_gt_atTop C))
  obtain ⟨M₂, hM₂⟩ := Filter.eventually_atBot.mp
    ((tendsto_phi_atBot hp hq).eventually (eventually_gt_atTop C))
  let M : ℝ := max (max |M₁| |M₂|) 1
  refine ⟨M, le_max_right _ _, fun E hE ↦ abs_le.mpr ⟨?_, ?_⟩⟩
  · by_contra hlt
    push Not at hlt
    have hle : E ≤ M₂ := by
      have h1 : |M₂| ≤ M := (le_max_right |M₁| |M₂|).trans (le_max_left _ _)
      linarith [neg_abs_le M₂]
    exact (hM₂ E hle).not_ge hE
  · by_contra hgt
    push Not at hgt
    have hge : M₁ ≤ E := by
      have h1 : |M₁| ≤ M := (le_max_left |M₁| |M₂|).trans (le_max_left _ _)
      linarith [le_abs_self M₁]
    exact (hM₁ E hge).not_ge hE

/-- Quantitative compact-trapping bounds on any constant-energy slice `flowEnergy2D e w = E₀`
with bounded scalar coordinate `|e ^ 2 * (1 + 2 * w * |w|)| ≤ M` (`M ≥ 1`, `w ≠ 0`). -/
private lemma energy_sublevel_bounds {E₀ M e w : ℝ} (hM : 1 ≤ M) (hw : w ≠ 0)
    (henergy : flowEnergy2D e w = E₀) (hscalar : |e ^ 2 * (1 + 2 * w * |w|)| ≤ M) :
    let Wmax := M + |E₀|
    let Emax := Real.sqrt (|E₀| + Wmax ^ 2 + 2 * Wmax)
    let δ := min (1 / 2) (Real.exp (-(2 * M + |E₀|)))
    δ ≤ |w| ∧ |w| ≤ Wmax ∧ |e| ≤ Emax := by
  intro Wmax Emax δ
  have hWmax_ge_one : 1 ≤ Wmax := by dsimp [Wmax]; linarith [abs_nonneg E₀]
  have hw_upper : |w| ≤ Wmax := by
    by_cases hw1 : 1 ≤ |w|
    · have h1w : 1 ≤ |(1 + 2 * w * |w|)| := by
        rcases lt_or_gt_of_ne hw with hlt | hgt
        · rw [abs_of_neg hlt] at hw1 ⊢
          have hneg : 1 + 2 * w * (-w) ≤ -1 := by nlinarith
          rw [abs_of_nonpos (by linarith)]
          linarith
        · rw [abs_of_pos hgt] at hw1 ⊢
          rw [abs_of_nonneg (by nlinarith)]
          nlinarith
      have he_sq_le : e ^ 2 ≤ M := by
        have hprod : e ^ 2 * 1 ≤ |e ^ 2 * (1 + 2 * w * |w|)| := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg e)]
          exact mul_le_mul_of_nonneg_left h1w (sq_nonneg e)
        linarith
      rcases lt_or_gt_of_ne hw with hlt | hgt
      · have hlog : Real.log (-w) ≤ -w - 1 := Real.log_le_sub_one_of_pos (neg_pos.mpr hlt)
        have hfe := flowEnergy2D_of_neg hlt e
        rw [henergy] at hfe
        rw [abs_of_neg hlt]
        have hsq_nonneg : 0 ≤ (-w - 1) ^ 2 := sq_nonneg (-w - 1)
        dsimp [Wmax]
        nlinarith [neg_abs_le E₀]
      · have hlog : 0 ≤ Real.log w := Real.log_nonneg (by rwa [abs_of_pos hgt] at hw1)
        have hfe := flowEnergy2D_of_pos hgt e
        rw [henergy] at hfe
        rw [abs_of_pos hgt] at hw1 ⊢
        dsimp [Wmax]
        nlinarith [neg_abs_le E₀]
    · push Not at hw1
      exact hw1.le.trans hWmax_ge_one
  have he_sq_small_w : |w| ≤ 1 / 2 → e ^ 2 ≤ 2 * M := fun hw_half ↦ by
    have h1w : 1 / 2 ≤ 1 + 2 * w * |w| := by
      have hmul : -w ^ 2 ≤ w * |w| := by
        rcases le_or_gt w 0 with hle | hgt
        · rw [abs_of_nonpos hle]; linarith
        · rw [abs_of_pos hgt]; nlinarith
      have hsq : w ^ 2 ≤ 1 / 4 := by
        have h := sq_abs w
        nlinarith [abs_nonneg w]
      linarith
    have hpos : 0 ≤ e ^ 2 * (1 + 2 * w * |w|) := mul_nonneg (sq_nonneg e) (by linarith)
    rw [abs_of_nonneg hpos] at hscalar
    nlinarith [sq_nonneg e]
  have hw_lower : δ ≤ |w| := by
    by_cases hw_half : |w| ≤ 1 / 2
    · have he2 := he_sq_small_w hw_half
      rcases lt_or_gt_of_ne hw with hlt | hgt
      · have hfe := flowEnergy2D_of_neg hlt e
        rw [henergy] at hfe
        have hlog_ge : -(2 * M + |E₀|) ≤ Real.log (-w) := by
          nlinarith [sq_nonneg w, neg_abs_le E₀]
        have hexp := Real.exp_le_exp.mpr hlog_ge
        rw [Real.exp_log (neg_pos.mpr hlt)] at hexp
        rw [abs_of_neg hlt]
        exact (min_le_right _ _).trans hexp
      · have hfe := flowEnergy2D_of_pos hgt e
        rw [henergy] at hfe
        have hw_sq : w ^ 2 ≤ 1 / 4 := by
          rw [abs_of_pos hgt] at hw_half
          nlinarith
        have hlog_ge : -(2 * M + |E₀|) ≤ Real.log w := by
          nlinarith [sq_nonneg e, le_abs_self E₀]
        have hexp := Real.exp_le_exp.mpr hlog_ge
        rw [Real.exp_log hgt] at hexp
        rw [abs_of_pos hgt]
        exact (min_le_right _ _).trans hexp
    · push Not at hw_half
      exact (min_le_left _ _).trans hw_half.le
  have he_upper : |e| ≤ Emax := by
    have he_sq_le : e ^ 2 ≤ |E₀| + Wmax ^ 2 + 2 * Wmax := by
      by_cases hw_half : |w| ≤ 1 / 2
      · have he2 := he_sq_small_w hw_half
        have hM_le : M ≤ Wmax := by dsimp [Wmax]; linarith [abs_nonneg E₀]
        nlinarith [abs_nonneg E₀, sq_nonneg Wmax]
      · push Not at hw_half
        have hlog_upper : Real.log |w| ≤ Wmax :=
          (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
        have hlog_lower : -Wmax ≤ Real.log |w| := by
          have hlog2 : Real.log 2 ≤ 1 := by
            linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hgt : Real.log (1 / 2) < Real.log |w| :=
            Real.log_lt_log (by norm_num) hw_half
          rw [one_div, Real.log_inv] at hgt
          linarith
        have hsign_log : |(Real.sign w * Real.log |w|)| ≤ Wmax := by
          rw [abs_mul]
          rcases lt_or_gt_of_ne hw with hlt | hgt
          · rw [Real.sign_of_neg hlt, abs_neg, abs_one, one_mul]
            exact abs_le.mpr ⟨hlog_lower, hlog_upper⟩
          · rw [Real.sign_of_pos hgt, abs_one, one_mul]
            exact abs_le.mpr ⟨hlog_lower, hlog_upper⟩
        have hfe := flowEnergy2D_def e w
        rw [henergy] at hfe
        have hw2 : w ^ 2 ≤ Wmax ^ 2 := by
          rw [← sq_abs]
          nlinarith [abs_nonneg w]
        nlinarith [le_abs_self E₀, le_abs_self (Real.sign w * Real.log |w|), hWmax_ge_one]
    calc |e| = Real.sqrt (e ^ 2) := (Real.sqrt_sq_eq_abs e).symm
      _ ≤ Real.sqrt (|E₀| + Wmax ^ 2 + 2 * Wmax) := Real.sqrt_le_sqrt he_sq_le
      _ = Emax := rfl
  exact ⟨hw_lower, hw_upper, he_upper⟩

/-- Local forward invariance, constant energy, and loss antitonicity on `[0, T)` (`T > 0`). -/
private lemma local_invariance_and_energy_on_Ico {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) {θ₀ : EuclideanSpace ℝ (Fin 2)} {T : ℝ}
    {θ : ℝ → EuclideanSpace ℝ (Fin 2)} (hθ0 : θ 0 = θ₀)
    (hθ : ∀ t ∈ Set.Ico 0 T,
      HasDerivWithinAt θ (-gradient (canonicalLoss p q hp hq N) (θ t)) (Set.Ici 0) t)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    ((θ₀ 1 = 0 → θ t 1 = 0) ∧ (0 < θ₀ 1 → 0 < θ t 1) ∧ (θ₀ 1 < 0 → θ t 1 < 0)) ∧
    ((θ₀ 0 = 0 → θ t 0 = 0) ∧ (0 < θ₀ 0 → 0 < θ t 0) ∧ (θ₀ 0 < 0 → θ t 0 < 0)) ∧
    canonicalLoss p q hp hq N (θ t) ≤ canonicalLoss p q hp hq N θ₀ ∧
    (θ₀ 1 ≠ 0 → flowEnergy2D (θ t 0) (θ t 1) = flowEnergy2D (θ₀ 0) (θ₀ 1)) := by
  have hsub : Set.Icc 0 t ⊆ Set.Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hθ_Icc : ∀ s ∈ Set.Icc 0 t,
      HasDerivWithinAt θ (-gradient (canonicalLoss p q hp hq N) (θ s)) (Set.Icc 0 t) s :=
    fun s hs ↦ (hθ s (hsub hs)).mono Set.Icc_subset_Ici_self
  have hθ_cont : ContinuousOn θ (Set.Icc 0 t) := fun s hs ↦ (hθ_Icc s hs).continuousWithinAt
  have hd_coord0 : ∀ s ∈ Set.Icc 0 t, HasDerivWithinAt (fun r ↦ θ r 0)
      ((-2 * deriv (phi p q) (θ s 0 ^ 2 * (1 + 2 * θ s 1 * |θ s 1|)) *
        (1 + 2 * θ s 1 * |θ s 1|)) * θ s 0) (Set.Icc 0 t) s := by
    intro s hs
    have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt.comp_hasDerivWithinAt s (hθ_Icc s hs)
    refine hp0.congr_deriv ?_
    change (-gradient (canonicalLoss p q hp hq N) (θ s)) 0 = _
    rw [PiLp.neg_apply, (hasGradientAt_canonicalLoss hp hq hN (θ s)).gradient]
    simp only [PiLp.smul_apply, smul_eq_mul]
    change -(deriv (phi p q) (θ s 0 ^ 2 * (1 + 2 * θ s 1 * |θ s 1|)) *
      (2 * (1 + 2 * θ s 1 * |θ s 1|) * θ s 0)) = _
    ring
  have hd_coord1 : ∀ s ∈ Set.Icc 0 t, HasDerivWithinAt (fun r ↦ θ r 1)
      ((-4 * deriv (phi p q) (θ s 0 ^ 2 * (1 + 2 * θ s 1 * |θ s 1|)) * θ s 0 ^ 2) * |θ s 1|)
      (Set.Icc 0 t) s := by
    intro s hs
    have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt.comp_hasDerivWithinAt s (hθ_Icc s hs)
    refine hp1.congr_deriv ?_
    change (-gradient (canonicalLoss p q hp hq N) (θ s)) 1 = _
    rw [PiLp.neg_apply, (hasGradientAt_canonicalLoss hp hq hN (θ s)).gradient]
    simp only [PiLp.smul_apply, smul_eq_mul]
    change -(deriv (phi p q) (θ s 0 ^ 2 * (1 + 2 * θ s 1 * |θ s 1|)) *
      (4 * θ s 0 ^ 2 * |θ s 1|)) = _
    ring
  have hcE : ContinuousOn (fun s ↦ θ s 0 ^ 2 * (1 + 2 * θ s 1 * |θ s 1|)) (Set.Icc 0 t) :=
    (((PiLp.continuous_apply 2 _ 0).comp_continuousOn hθ_cont).pow 2).mul
      (continuousOn_const.add ((continuousOn_const.mul
        ((PiLp.continuous_apply 2 _ 1).comp_continuousOn hθ_cont)).mul
          ((PiLp.continuous_apply 2 _ 1).comp_continuousOn hθ_cont).abs))
  have hc_dphi : ContinuousOn
      (fun s ↦ deriv (phi p q) (θ s 0 ^ 2 * (1 + 2 * θ s 1 * |θ s 1|))) (Set.Icc 0 t) :=
    (continuous_iff_continuousAt.mpr fun E ↦ (hasDerivAt_deriv_phi hp hq E).continuousAt)
      |>.comp_continuousOn hcE
  have hk0_cont : ContinuousOn (fun s ↦ -2 *
      deriv (phi p q) (θ s 0 ^ 2 * (1 + 2 * θ s 1 * |θ s 1|)) * (1 + 2 * θ s 1 * |θ s 1|))
      (Set.Icc 0 t) :=
    (continuousOn_const.mul hc_dphi).mul (continuousOn_const.add ((continuousOn_const.mul
      ((PiLp.continuous_apply 2 _ 1).comp_continuousOn hθ_cont)).mul
        ((PiLp.continuous_apply 2 _ 1).comp_continuousOn hθ_cont).abs))
  have hk1_cont : ContinuousOn (fun s ↦ -4 *
      deriv (phi p q) (θ s 0 ^ 2 * (1 + 2 * θ s 1 * |θ s 1|)) * θ s 0 ^ 2) (Set.Icc 0 t) :=
    (continuousOn_const.mul hc_dphi).mul
      (((PiLp.continuous_apply 2 _ 0).comp_continuousOn hθ_cont).pow 2)
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hk0_cont
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hk1_cont
  have hsign1 : (θ₀ 1 = 0 → θ t 1 = 0) ∧ (0 < θ₀ 1 → 0 < θ t 1) ∧ (θ₀ 1 < 0 → θ t 1 < 0) := by
    have hg := gronwall_sign_on_Icc (C := max C₁ 0) ht.1 hd_coord1
      fun s hs ↦ by
        rw [abs_mul, abs_abs]
        exact mul_le_mul_of_nonneg_right
          ((Real.norm_eq_abs _ ▸ hC₁ s hs).trans (le_max_left _ _)) (abs_nonneg _)
    simpa only [hθ0] using hg
  have hsign0 : (θ₀ 0 = 0 → θ t 0 = 0) ∧ (0 < θ₀ 0 → 0 < θ t 0) ∧ (θ₀ 0 < 0 → θ t 0 < 0) := by
    have hg := gronwall_sign_on_Icc (C := max C₀ 0) ht.1 hd_coord0
      fun s hs ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right
          ((Real.norm_eq_abs _ ▸ hC₀ s hs).trans (le_max_left _ _)) (abs_nonneg _)
    simpa only [hθ0] using hg
  have hloss_deriv : ∀ s ∈ Set.Icc 0 t,
      HasDerivWithinAt (fun r ↦ canonicalLoss p q hp hq N (θ r))
        (-‖gradient (canonicalLoss p q hp hq N) (θ s)‖ ^ 2) (Set.Icc 0 t) s := by
    intro s hs
    have hfd := hasGradientAt_iff_hasFDerivAt.mp
      (differentiable_canonicalLoss hp hq hN (θ s)).hasGradientAt
    refine (hfd.comp_hasDerivWithinAt s (hθ_Icc s hs)).congr_deriv ?_
    rw [InnerProductSpace.toDual_apply_apply, inner_neg_right, real_inner_self_eq_norm_sq]
  have hloss_anti : AntitoneOn (fun r ↦ canonicalLoss p q hp hq N (θ r)) (Set.Icc 0 t) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
      (fun s hs ↦ (hloss_deriv s hs).continuousWithinAt)
      (fun s hs ↦ (hloss_deriv s (Ioo_subset_Icc_self (interior_Icc.subset hs))).mono
        interior_subset)
      (fun s _ ↦ neg_nonpos.mpr (sq_nonneg _))
  have hloss_le : canonicalLoss p q hp hq N (θ t) ≤ canonicalLoss p q hp hq N θ₀ := by
    simpa only [hθ0] using hloss_anti ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
  refine ⟨hsign1, hsign0, hloss_le, fun hw0_ne ↦ ?_⟩
  rcases eq_or_lt_of_le ht.1 with h0t | h0t
  · rw [← h0t, hθ0]
  · have hw_ne_on : ∀ s ∈ Set.Icc 0 t, θ s 1 ≠ 0 := by
      intro s hs
      have hloc := gronwall_sign_on_Icc (T := s) (C := max C₁ 0) hs.1
        (fun r hr ↦ (hd_coord1 r ⟨hr.1, hr.2.trans hs.2⟩).mono (Set.Icc_subset_Icc_right hs.2))
        fun r hr ↦ by
          rw [abs_mul, abs_abs]
          exact mul_le_mul_of_nonneg_right
            ((Real.norm_eq_abs _ ▸ hC₁ r ⟨hr.1, hr.2.trans hs.2⟩).trans (le_max_left _ _))
            (abs_nonneg _)
      rcases lt_or_gt_of_ne hw0_ne with hlt | hgt
      · exact (hloc.2.2 (hθ0.symm ▸ hlt)).ne
      · exact (hloc.2.1 (hθ0.symm ▸ hgt)).ne'
    have henergy_deriv : ∀ s ∈ Set.Icc 0 t,
        HasDerivWithinAt (fun r ↦ flowEnergy2D (θ r 0) (θ r 1)) 0 (Set.Icc 0 t) s := by
      intro s hs
      have he2 : HasDerivWithinAt (fun r ↦ θ r 0 ^ 2)
          (2 * θ s 0 * ((-2 * deriv (phi p q) (θ s 0 ^ 2 * (1 + 2 * θ s 1 * |θ s 1|)) *
            (1 + 2 * θ s 1 * |θ s 1|)) * θ s 0)) (Set.Icc 0 t) s :=
        (HasDerivAt.comp_hasDerivWithinAt (h₂ := fun x : ℝ ↦ x ^ 2) (h := fun r : ℝ ↦ θ r 0) s
          (hasDerivAt_pow 2 (θ s 0)) (hd_coord0 s hs)).congr_deriv (by ring)
      have hw_term : HasDerivWithinAt (fun r ↦ θ r 1 ^ 2 + Real.sign (θ r 1) * Real.log |θ r 1|)
          (((1 + 2 * θ s 1 * |θ s 1|) / |θ s 1|) *
            ((-4 * deriv (phi p q) (θ s 0 ^ 2 * (1 + 2 * θ s 1 * |θ s 1|)) *
              θ s 0 ^ 2) * |θ s 1|))
          (Set.Icc 0 t) s :=
        HasDerivAt.comp_hasDerivWithinAt
          (h₂ := fun w : ℝ ↦ w ^ 2 + Real.sign w * Real.log |w|) (h := fun r : ℝ ↦ θ r 1) s
          (hasDerivAt_sq_add_sign_mul_log_abs (hw_ne_on s hs)) (hd_coord1 s hs)
      have habs_ne : |θ s 1| ≠ 0 := abs_ne_zero.mpr (hw_ne_on s hs)
      refine (he2.sub hw_term).congr_deriv ?_
      field_simp [habs_ne]
      ring
    have hconst := (convex_Icc (0 : ℝ) t).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (f := fun r ↦ flowEnergy2D (θ r 0) (θ r 1))
      (fun s hs ↦ (henergy_deriv s hs).differentiableWithinAt)
      (fun s hs ↦ by
        have hf := (henergy_deriv s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc h0t s hs)
        simpa only [ContinuousLinearMap.toSpanSingleton_zero] using hf)
      ⟨ht.1, le_rfl⟩ ⟨le_rfl, ht.1⟩
    simpa only [hθ0] using hconst

end PrivateFlowHelpers

/-! ### 2D gradient-flow predicate, `C¹` regularity, coordinate ODEs, and loss dissipation -/

section GradientFlowRegularity

/-- Forward `[0, ∞)` gradient-flow trajectory `dθ_t / dt = -∇L(θ_t)` of `canonicalLoss` starting
at `θ₀ ∈ EuclideanSpace ℝ (Fin 2)`. -/
def IsGradientFlow2D (p q : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (N : ℕ) (θ₀ : EuclideanSpace ℝ (Fin 2)) (θ : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  θ 0 = θ₀ ∧ ∀ t ≥ (0 : ℝ),
    HasDerivWithinAt θ (-gradient (canonicalLoss p q hp hq N) (θ t)) (Set.Ici 0) t

/-- Unfolding identity for `IsGradientFlow2D`. -/
theorem isGradientFlow2D_def (p q : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (N : ℕ) (θ₀ : EuclideanSpace ℝ (Fin 2))
    (θ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsGradientFlow2D p q hp hq N θ₀ θ ↔
      θ 0 = θ₀ ∧ ∀ t ≥ (0 : ℝ),
        HasDerivWithinAt θ (-gradient (canonicalLoss p q hp hq N) (θ t)) (Set.Ici 0) t :=
  Iff.rfl

/-- `gradient (canonicalLoss p q hp hq N)` is globally continuous on `EuclideanSpace ℝ (Fin 2)`
for `1 ≤ N`. -/
theorem continuous_gradient_canonicalLoss {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) :
    Continuous (gradient (canonicalLoss p q hp hq N)) := by
  have hfn : gradient (canonicalLoss p q hp hq N) = fun θ : EuclideanSpace ℝ (Fin 2) ↦
      (deriv (phi p q) (θ 0 ^ 2 * (1 + 2 * θ 1 * |θ 1|)) * (2 * (1 + 2 * θ 1 * |θ 1|) * θ 0)) •
        EuclideanSpace.single 0 1 +
      (deriv (phi p q) (θ 0 ^ 2 * (1 + 2 * θ 1 * |θ 1|)) * (4 * θ 0 ^ 2 * |θ 1|)) •
        EuclideanSpace.single 1 1 := by
    ext θ i
    rw [(hasGradientAt_canonicalLoss hp hq hN θ).gradient, vec2_eq_smul_single_add]
    fin_cases i <;> simp
  rw [hfn]
  have hc0 : Continuous (fun θ : EuclideanSpace ℝ (Fin 2) ↦ (θ 0 : ℝ)) :=
    PiLp.continuous_apply 2 _ 0
  have hc1 : Continuous (fun θ : EuclideanSpace ℝ (Fin 2) ↦ (θ 1 : ℝ)) :=
    PiLp.continuous_apply 2 _ 1
  have hcE : Continuous (fun θ : EuclideanSpace ℝ (Fin 2) ↦
      θ 0 ^ 2 * (1 + 2 * θ 1 * |θ 1|)) :=
    (hc0.pow 2).mul (continuous_const.add ((continuous_const.mul hc1).mul hc1.abs))
  have hcd : Continuous (fun θ : EuclideanSpace ℝ (Fin 2) ↦
      deriv (phi p q) (θ 0 ^ 2 * (1 + 2 * θ 1 * |θ 1|))) :=
    (continuous_iff_continuousAt.mpr fun E ↦ (hasDerivAt_deriv_phi hp hq E).continuousAt).comp hcE
  have hcoord0 : Continuous (fun θ : EuclideanSpace ℝ (Fin 2) ↦
      deriv (phi p q) (θ 0 ^ 2 * (1 + 2 * θ 1 * |θ 1|)) * (2 * (1 + 2 * θ 1 * |θ 1|) * θ 0)) :=
    hcd.mul ((continuous_const.mul
      (continuous_const.add ((continuous_const.mul hc1).mul hc1.abs))).mul hc0)
  have hcoord1 : Continuous (fun θ : EuclideanSpace ℝ (Fin 2) ↦
      deriv (phi p q) (θ 0 ^ 2 * (1 + 2 * θ 1 * |θ 1|)) * (4 * θ 0 ^ 2 * |θ 1|)) :=
    hcd.mul ((continuous_const.mul (hc0.pow 2)).mul hc1.abs)
  exact (hcoord0.smul continuous_const).add (hcoord1.smul continuous_const)

/-- Every `IsGradientFlow2D` trajectory is continuous on `[0, ∞)`. -/
theorem continuousOn_of_isGradientFlow2D {p q : ℝ} {hp : p ∈ Set.Ioo (0 : ℝ) 1}
    {hq : q ∈ Set.Ioo (0 : ℝ) 1} {N : ℕ} {θ₀ : EuclideanSpace ℝ (Fin 2)}
    {θ : ℝ → EuclideanSpace ℝ (Fin 2)} (hθ : IsGradientFlow2D p q hp hq N θ₀ θ) :
    ContinuousOn θ (Set.Ici 0) :=
  fun t ht ↦ (hθ.2 t ht).continuousWithinAt

/-- At every strictly positive time `0 < t`, an `IsGradientFlow2D` trajectory has two-sided
derivative `-gradient (canonicalLoss p q hp hq N) (θ t)`. -/
theorem hasDerivAt_of_isGradientFlow2D {p q : ℝ} {hp : p ∈ Set.Ioo (0 : ℝ) 1}
    {hq : q ∈ Set.Ioo (0 : ℝ) 1} {N : ℕ} {θ₀ : EuclideanSpace ℝ (Fin 2)}
    {θ : ℝ → EuclideanSpace ℝ (Fin 2)} (hθ : IsGradientFlow2D p q hp hq N θ₀ θ)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt θ (-gradient (canonicalLoss p q hp hq N) (θ t)) t :=
  (hθ.2 t ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Every `IsGradientFlow2D` trajectory for `1 ≤ N` is `C¹` (`ContDiffOn ℝ 1`) on `[0, ∞)`. -/
theorem contDiffOn_of_isGradientFlow2D {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) {θ₀ : EuclideanSpace ℝ (Fin 2)}
    {θ : ℝ → EuclideanSpace ℝ (Fin 2)} (hθ : IsGradientFlow2D p q hp hq N θ₀ θ) :
    ContDiffOn ℝ 1 θ (Set.Ici 0) := by
  refine contDiffOn_succ_of_fderivWithin (n := 0)
    (fun t ht ↦ (hθ.2 t ht).differentiableWithinAt) (by simp) ?_
  rw [contDiffOn_zero]
  let Lmap : EuclideanSpace ℝ (Fin 2) →L[ℝ] (ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    ContinuousLinearMap.smulRightL ℝ ℝ (EuclideanSpace ℝ (Fin 2)) (1 : ℝ →L[ℝ] ℝ)
  have hcont_rhs : ContinuousOn
      (fun t : ℝ ↦ Lmap (-gradient (canonicalLoss p q hp hq N) (θ t))) (Set.Ici 0) :=
    (Lmap.continuous.comp (continuous_gradient_canonicalLoss hp hq hN).neg).comp_continuousOn
      (continuousOn_of_isGradientFlow2D hθ)
  refine hcont_rhs.congr fun t ht ↦ ?_
  rw [((hθ.2 t ht).hasFDerivWithinAt).fderivWithin (uniqueDiffOn_Ici 0 t ht)]
  rfl

/-- Equivalence between `IsGradientFlow2D` and continuously differentiable (`ContDiffOn ℝ 1`)
curves on `[0, ∞)` satisfying `θ 0 = θ₀` and `derivWithin θ (Set.Ici 0) t = -∇L(θ t)` (`1 ≤ N`). -/
theorem isGradientFlow2D_iff_contDiffOn_and_derivWithin {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) (θ₀ : EuclideanSpace ℝ (Fin 2))
    (θ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsGradientFlow2D p q hp hq N θ₀ θ ↔
      ContDiffOn ℝ 1 θ (Set.Ici 0) ∧ θ 0 = θ₀ ∧ ∀ t ≥ (0 : ℝ),
        derivWithin θ (Set.Ici 0) t = -gradient (canonicalLoss p q hp hq N) (θ t) := by
  constructor
  · intro hθ
    exact ⟨contDiffOn_of_isGradientFlow2D hp hq hN hθ, hθ.1,
      fun t ht ↦ (hθ.2 t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)⟩
  · rintro ⟨hcd, h0, hderiv⟩
    refine ⟨h0, fun t ht ↦ ?_⟩
    rw [← hderiv t ht]
    exact (hcd.differentiableOn one_ne_zero t ht).hasDerivWithinAt

/-- Coordinate `0` (`e_t`) ODE along any `IsGradientFlow2D` trajectory (`1 ≤ N`):
`de_t / dt = -2 * deriv (phi p q) (e_t ^ 2 * (1 + 2 * w_t * |w_t|)) * (1 + 2 * w_t * |w_t|) * e_t`.
-/
theorem hasDerivWithinAt_coord0_of_isGradientFlow2D {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) {θ₀ : EuclideanSpace ℝ (Fin 2)}
    {θ : ℝ → EuclideanSpace ℝ (Fin 2)} (hθ : IsGradientFlow2D p q hp hq N θ₀ θ)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ θ s 0)
      (-2 * deriv (phi p q) (θ t 0 ^ 2 * (1 + 2 * θ t 1 * |θ t 1|)) *
        (1 + 2 * θ t 1 * |θ t 1|) * θ t 0) (Set.Ici 0) t := by
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt.comp_hasDerivWithinAt t (hθ.2 t ht)
  refine hp0.congr_deriv ?_
  change (-gradient (canonicalLoss p q hp hq N) (θ t)) 0 = _
  rw [PiLp.neg_apply, (hasGradientAt_canonicalLoss hp hq hN (θ t)).gradient]
  simp only [PiLp.smul_apply, smul_eq_mul]
  change -(deriv (phi p q) (θ t 0 ^ 2 * (1 + 2 * θ t 1 * |θ t 1|)) *
    (2 * (1 + 2 * θ t 1 * |θ t 1|) * θ t 0)) = _
  ring

/-- Coordinate `1` (`w_t`) ODE along any `IsGradientFlow2D` trajectory (`1 ≤ N`):
`dw_t / dt = -4 * deriv (phi p q) (e_t ^ 2 * (1 + 2 * w_t * |w_t|)) * e_t ^ 2 * |w_t|`. -/
theorem hasDerivWithinAt_coord1_of_isGradientFlow2D {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) {θ₀ : EuclideanSpace ℝ (Fin 2)}
    {θ : ℝ → EuclideanSpace ℝ (Fin 2)} (hθ : IsGradientFlow2D p q hp hq N θ₀ θ)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ θ s 1)
      (-4 * deriv (phi p q) (θ t 0 ^ 2 * (1 + 2 * θ t 1 * |θ t 1|)) * θ t 0 ^ 2 * |θ t 1|)
      (Set.Ici 0) t := by
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt.comp_hasDerivWithinAt t (hθ.2 t ht)
  refine hp1.congr_deriv ?_
  change (-gradient (canonicalLoss p q hp hq N) (θ t)) 1 = _
  rw [PiLp.neg_apply, (hasGradientAt_canonicalLoss hp hq hN (θ t)).gradient]
  simp only [PiLp.smul_apply, smul_eq_mul]
  change -(deriv (phi p q) (θ t 0 ^ 2 * (1 + 2 * θ t 1 * |θ t 1|)) *
    (4 * θ t 0 ^ 2 * |θ t 1|)) = _
  ring

/-- Two-sided derivative of `e_t = θ t 0` for `0 < t` (`1 ≤ N`). -/
theorem hasDerivAt_coord0_of_isGradientFlow2D {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) {θ₀ : EuclideanSpace ℝ (Fin 2)}
    {θ : ℝ → EuclideanSpace ℝ (Fin 2)} (hθ : IsGradientFlow2D p q hp hq N θ₀ θ)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ θ s 0)
      (-2 * deriv (phi p q) (θ t 0 ^ 2 * (1 + 2 * θ t 1 * |θ t 1|)) *
        (1 + 2 * θ t 1 * |θ t 1|) * θ t 0) t :=
  (hasDerivWithinAt_coord0_of_isGradientFlow2D hp hq hN hθ ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Two-sided derivative of `w_t = θ t 1` for `0 < t` (`1 ≤ N`). -/
theorem hasDerivAt_coord1_of_isGradientFlow2D {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) {θ₀ : EuclideanSpace ℝ (Fin 2)}
    {θ : ℝ → EuclideanSpace ℝ (Fin 2)} (hθ : IsGradientFlow2D p q hp hq N θ₀ θ)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ θ s 1)
      (-4 * deriv (phi p q) (θ t 0 ^ 2 * (1 + 2 * θ t 1 * |θ t 1|)) * θ t 0 ^ 2 * |θ t 1|) t :=
  (hasDerivWithinAt_coord1_of_isGradientFlow2D hp hq hN hθ ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Loss dissipation identity along `IsGradientFlow2D` (`1 ≤ N`):
`d/dt L(θ t) = -‖gradient L (θ t)‖ ^ 2`. -/
theorem hasDerivWithinAt_canonicalLoss_of_isGradientFlow2D {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) {θ₀ : EuclideanSpace ℝ (Fin 2)}
    {θ : ℝ → EuclideanSpace ℝ (Fin 2)} (hθ : IsGradientFlow2D p q hp hq N θ₀ θ)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ canonicalLoss p q hp hq N (θ s))
      (-‖gradient (canonicalLoss p q hp hq N) (θ t)‖ ^ 2) (Set.Ici 0) t := by
  have hfd := hasGradientAt_iff_hasFDerivAt.mp
    (differentiable_canonicalLoss hp hq hN (θ t)).hasGradientAt
  refine (hfd.comp_hasDerivWithinAt t (hθ.2 t ht)).congr_deriv ?_
  rw [InnerProductSpace.toDual_apply_apply, inner_neg_right, real_inner_self_eq_norm_sq]

/-- `canonicalLoss` is antitone (monotonically nonincreasing) along every `IsGradientFlow2D`
trajectory (`1 ≤ N`). -/
theorem antitoneOn_canonicalLoss_of_isGradientFlow2D {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) {θ₀ : EuclideanSpace ℝ (Fin 2)}
    {θ : ℝ → EuclideanSpace ℝ (Fin 2)} (hθ : IsGradientFlow2D p q hp hq N θ₀ θ) :
    AntitoneOn (fun t ↦ canonicalLoss p q hp hq N (θ t)) (Set.Ici 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun t ht ↦
      (hasDerivWithinAt_canonicalLoss_of_isGradientFlow2D hp hq hN hθ ht).continuousWithinAt)
    (fun t ht ↦ (hasDerivWithinAt_canonicalLoss_of_isGradientFlow2D hp hq hN hθ
      (Ioi_subset_Ici_self (interior_Ici.subset ht))).mono interior_subset)
    fun _ _ ↦ neg_nonpos.mpr (sq_nonneg _)

/-- At every `t ≥ 0`, `canonicalLoss p q hp hq N (θ t) ≤ canonicalLoss p q hp hq N θ₀`. -/
theorem canonicalLoss_le_init_of_isGradientFlow2D {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) {θ₀ : EuclideanSpace ℝ (Fin 2)}
    {θ : ℝ → EuclideanSpace ℝ (Fin 2)} (hθ : IsGradientFlow2D p q hp hq N θ₀ θ)
    {t : ℝ} (ht : 0 ≤ t) :
    canonicalLoss p q hp hq N (θ t) ≤ canonicalLoss p q hp hq N θ₀ := by
  simpa only [hθ.1] using
    antitoneOn_canonicalLoss_of_isGradientFlow2D hp hq hN hθ le_rfl ht ht

private lemma hasDerivWithinAt_effectiveScalar_of_isGradientFlow2D {p q : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N)
    {θ₀ : EuclideanSpace ℝ (Fin 2)} {θ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hθ : IsGradientFlow2D p q hp hq N θ₀ θ) {t : ℝ} (ht : 0 ≤ t) :
    let E := fun s : ℝ ↦ θ s 0 ^ 2 * (1 + 2 * θ s 1 * |θ s 1|)
    HasDerivWithinAt E
      (-deriv (phi p q) (E t) *
        ((2 * (1 + 2 * θ t 1 * |θ t 1|) * θ t 0) ^ 2 + (4 * θ t 0 ^ 2 * |θ t 1|) ^ 2))
      (Set.Ici 0) t := by
  intro E
  have he2 : HasDerivWithinAt (fun s ↦ θ s 0 ^ 2)
      (2 * θ t 0 * (-2 * deriv (phi p q) (E t) * (1 + 2 * θ t 1 * |θ t 1|) * θ t 0))
      (Set.Ici 0) t :=
    (HasDerivAt.comp_hasDerivWithinAt (h₂ := fun x : ℝ ↦ x ^ 2) (h := fun s : ℝ ↦ θ s 0) t
      (hasDerivAt_pow 2 (θ t 0))
      (hasDerivWithinAt_coord0_of_isGradientFlow2D hp hq hN hθ ht)).congr_deriv (by dsimp [E]; ring)
  have hw_mul : HasDerivAt (fun w : ℝ ↦ 1 + 2 * w * |w|) (4 * |θ t 1|) (θ t 1) := by
    have hmul : HasDerivAt (fun w : ℝ ↦ w * |w|) (2 * |θ t 1|) (θ t 1) := by
      rcases lt_trichotomy (θ t 1) 0 with hlt | heq | hgt
      · have hev : (fun w : ℝ ↦ w * |w|) =ᶠ[𝓝 (θ t 1)] (fun w ↦ -(w * w)) := by
          filter_upwards [eventually_lt_nhds hlt] with w hw
          rw [abs_of_neg hw]; ring
        exact (((hasDerivAt_id (θ t 1)).mul (hasDerivAt_id (θ t 1))).neg.congr_of_eventuallyEq hev)
          |>.congr_deriv (by simp only [id_eq, abs_of_neg hlt]; ring)
      · rw [heq, hasDerivAt_iff_isLittleO_nhds_zero]
        simp only [abs_zero, mul_zero, sub_zero, smul_eq_mul, zero_add]
        refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
        simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh ⊢
        rw [abs_mul, abs_abs]
        exact mul_le_mul_of_nonneg_right hh.le (abs_nonneg h)
      · have hev : (fun w : ℝ ↦ w * |w|) =ᶠ[𝓝 (θ t 1)] (fun w ↦ w * w) := by
          filter_upwards [eventually_gt_nhds hgt] with w hw
          rw [abs_of_pos hw]
        exact (((hasDerivAt_id (θ t 1)).mul (hasDerivAt_id (θ t 1))).congr_of_eventuallyEq hev)
          |>.congr_deriv (by simp only [id_eq, abs_of_pos hgt]; ring)
    exact ((hmul.const_mul 2).const_add 1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ by dsimp; ring) |>.congr_deriv (by ring)
  have hw_comp : HasDerivWithinAt (fun s ↦ 1 + 2 * θ s 1 * |θ s 1|)
      ((4 * |θ t 1|) * (-4 * deriv (phi p q) (E t) * θ t 0 ^ 2 * |θ t 1|)) (Set.Ici 0) t :=
    HasDerivAt.comp_hasDerivWithinAt (h₂ := fun w : ℝ ↦ 1 + 2 * w * |w|)
      (h := fun s : ℝ ↦ θ s 1) t hw_mul
      (hasDerivWithinAt_coord1_of_isGradientFlow2D hp hq hN hθ ht)
  exact (he2.mul hw_comp).congr_deriv (by ring)

/-- Sublevel barrier invariance for the scalar logit coordinate: if
`θ₀ 0 ^ 2 * (1 + 2 * θ₀ 1 * |θ₀ 1|) ≤ eStar p q`, then
`θ t 0 ^ 2 * (1 + 2 * θ t 1 * |θ t 1|) ≤ eStar p q` for all `t ≥ 0`. -/
theorem effectiveScalar_le_eStar_of_isGradientFlow2D {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) {θ₀ : EuclideanSpace ℝ (Fin 2)}
    {θ : ℝ → EuclideanSpace ℝ (Fin 2)} (hθ : IsGradientFlow2D p q hp hq N θ₀ θ)
    (hle : θ₀ 0 ^ 2 * (1 + 2 * θ₀ 1 * |θ₀ 1|) ≤ eStar p q) {t : ℝ} (ht : 0 ≤ t) :
    θ t 0 ^ 2 * (1 + 2 * θ t 1 * |θ t 1|) ≤ eStar p q := by
  let E : ℝ → ℝ := fun s ↦ θ s 0 ^ 2 * (1 + 2 * θ s 1 * |θ s 1|)
  have hd : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt E
      (-deriv (phi p q) (E s) *
        ((2 * (1 + 2 * θ s 1 * |θ s 1|) * θ s 0) ^ 2 + (4 * θ s 0 ^ 2 * |θ s 1|) ^ 2))
      (Set.Ici s) s := fun s hs ↦
    (hasDerivWithinAt_effectiveScalar_of_isGradientFlow2D hp hq hN hθ hs).mono
      (Set.Ici_subset_Ici.mpr hs)
  have hcont : ContinuousOn E (Set.Ici 0) := fun s hs ↦
    (hasDerivWithinAt_effectiveScalar_of_isGradientFlow2D hp hq hN hθ hs).continuousWithinAt
  exact ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici hcont hd (by simpa only [E, hθ.1] using hle)
    (fun s _ hgt ↦ by
      have hd_pos : 0 < deriv (phi p q) (E s) := (deriv_phi_pos_iff hp hq (E s)).mpr hgt
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd_pos.le) (by positivity))
    t ht

/-- Superlevel barrier invariance for the scalar logit coordinate: if
`eStar p q ≤ θ₀ 0 ^ 2 * (1 + 2 * θ₀ 1 * |θ₀ 1|)`, then
`eStar p q ≤ θ t 0 ^ 2 * (1 + 2 * θ t 1 * |θ t 1|)` for all `t ≥ 0`. -/
theorem eStar_le_effectiveScalar_of_isGradientFlow2D {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) {θ₀ : EuclideanSpace ℝ (Fin 2)}
    {θ : ℝ → EuclideanSpace ℝ (Fin 2)} (hθ : IsGradientFlow2D p q hp hq N θ₀ θ)
    (hge : eStar p q ≤ θ₀ 0 ^ 2 * (1 + 2 * θ₀ 1 * |θ₀ 1|)) {t : ℝ} (ht : 0 ≤ t) :
    eStar p q ≤ θ t 0 ^ 2 * (1 + 2 * θ t 1 * |θ t 1|) := by
  let E : ℝ → ℝ := fun s ↦ θ s 0 ^ 2 * (1 + 2 * θ s 1 * |θ s 1|)
  have hd : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (fun r ↦ -E r)
      (deriv (phi p q) (E s) *
        ((2 * (1 + 2 * θ s 1 * |θ s 1|) * θ s 0) ^ 2 + (4 * θ s 0 ^ 2 * |θ s 1|) ^ 2))
      (Set.Ici s) s := fun s hs ↦
    ((hasDerivWithinAt_effectiveScalar_of_isGradientFlow2D hp hq hN hθ hs).neg.congr_deriv
      (by ring)).mono (Set.Ici_subset_Ici.mpr hs)
  have hcont : ContinuousOn (fun r ↦ -E r) (Set.Ici 0) := fun s hs ↦
    (hasDerivWithinAt_effectiveScalar_of_isGradientFlow2D hp hq hN hθ hs).neg.continuousWithinAt
  have hneg := ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici (B := -eStar p q) hcont hd
    (by dsimp only [E]; rw [hθ.1]; linarith)
    (fun s _ hgt ↦ by
      have hlt : E s < eStar p q := by linarith
      have hd_neg : deriv (phi p q) (E s) < 0 := (deriv_phi_neg_iff hp hq (E s)).mpr hlt
      exact mul_nonpos_of_nonpos_of_nonneg hd_neg.le (by positivity))
    t ht
  dsimp only [E] at hneg
  linarith

end GradientFlowRegularity

/-! ### Axis/half-plane invariance and conservation of `flowEnergy2D` -/

section EnergyConservation

/-- Invariance of `w_t = 0` along `IsGradientFlow2D` (`1 ≤ N`). -/
theorem coord1_eq_zero_of_isGradientFlow2D {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) {θ₀ : EuclideanSpace ℝ (Fin 2)}
    {θ : ℝ → EuclideanSpace ℝ (Fin 2)} (hθ : IsGradientFlow2D p q hp hq N θ₀ θ)
    (hw0 : θ₀ 1 = 0) {t : ℝ} (ht : 0 ≤ t) :
    θ t 1 = 0 :=
  (local_invariance_and_energy_on_Ico hp hq hN hθ.1 (fun s hs ↦ hθ.2 s hs.1)
    (T := t + 1) ⟨ht, by linarith⟩).1.1 hw0

/-- Invariance of `0 < w_t` along `IsGradientFlow2D` (`1 ≤ N`). -/
theorem coord1_pos_of_isGradientFlow2D {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) {θ₀ : EuclideanSpace ℝ (Fin 2)}
    {θ : ℝ → EuclideanSpace ℝ (Fin 2)} (hθ : IsGradientFlow2D p q hp hq N θ₀ θ)
    (hw0 : 0 < θ₀ 1) {t : ℝ} (ht : 0 ≤ t) :
    0 < θ t 1 :=
  (local_invariance_and_energy_on_Ico hp hq hN hθ.1 (fun s hs ↦ hθ.2 s hs.1)
    (T := t + 1) ⟨ht, by linarith⟩).1.2.1 hw0

/-- Invariance of `w_t < 0` along `IsGradientFlow2D` (`1 ≤ N`). -/
theorem coord1_neg_of_isGradientFlow2D {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) {θ₀ : EuclideanSpace ℝ (Fin 2)}
    {θ : ℝ → EuclideanSpace ℝ (Fin 2)} (hθ : IsGradientFlow2D p q hp hq N θ₀ θ)
    (hw0 : θ₀ 1 < 0) {t : ℝ} (ht : 0 ≤ t) :
    θ t 1 < 0 :=
  (local_invariance_and_energy_on_Ico hp hq hN hθ.1 (fun s hs ↦ hθ.2 s hs.1)
    (T := t + 1) ⟨ht, by linarith⟩).1.2.2 hw0

/-- Forward invariance of `yAxis2D = {θ | θ 1 = 0}` under `IsGradientFlow2D` (`1 ≤ N`). -/
theorem mem_yAxis2D_of_isGradientFlow2D {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) {θ₀ : EuclideanSpace ℝ (Fin 2)}
    {θ : ℝ → EuclideanSpace ℝ (Fin 2)} (hθ : IsGradientFlow2D p q hp hq N θ₀ θ)
    (hθ₀ : θ₀ ∈ yAxis2D) {t : ℝ} (ht : 0 ≤ t) :
    θ t ∈ yAxis2D :=
  coord1_eq_zero_of_isGradientFlow2D hp hq hN hθ hθ₀ ht

/-- Forward invariance of `yAxis2Dᶜ = {θ | θ 1 ≠ 0}` under `IsGradientFlow2D` (`1 ≤ N`). -/
theorem not_mem_yAxis2D_of_isGradientFlow2D {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) {θ₀ : EuclideanSpace ℝ (Fin 2)}
    {θ : ℝ → EuclideanSpace ℝ (Fin 2)} (hθ : IsGradientFlow2D p q hp hq N θ₀ θ)
    (hθ₀ : θ₀ ∉ yAxis2D) {t : ℝ} (ht : 0 ≤ t) :
    θ t ∉ yAxis2D := by
  rw [mem_yAxis2D_iff] at hθ₀ ⊢
  rcases lt_or_gt_of_ne hθ₀ with hlt | hgt
  · exact (coord1_neg_of_isGradientFlow2D hp hq hN hθ hlt ht).ne
  · exact (coord1_pos_of_isGradientFlow2D hp hq hN hθ hgt ht).ne'

/-- Invariance of `e_t = 0` along `IsGradientFlow2D` (`1 ≤ N`). -/
theorem coord0_eq_zero_of_isGradientFlow2D {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) {θ₀ : EuclideanSpace ℝ (Fin 2)}
    {θ : ℝ → EuclideanSpace ℝ (Fin 2)} (hθ : IsGradientFlow2D p q hp hq N θ₀ θ)
    (he0 : θ₀ 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    θ t 0 = 0 :=
  (local_invariance_and_energy_on_Ico hp hq hN hθ.1 (fun s hs ↦ hθ.2 s hs.1)
    (T := t + 1) ⟨ht, by linarith⟩).2.1.1 he0

/-- Invariance of `0 < e_t` along `IsGradientFlow2D` (`1 ≤ N`). -/
theorem coord0_pos_of_isGradientFlow2D {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) {θ₀ : EuclideanSpace ℝ (Fin 2)}
    {θ : ℝ → EuclideanSpace ℝ (Fin 2)} (hθ : IsGradientFlow2D p q hp hq N θ₀ θ)
    (he0 : 0 < θ₀ 0) {t : ℝ} (ht : 0 ≤ t) :
    0 < θ t 0 :=
  (local_invariance_and_energy_on_Ico hp hq hN hθ.1 (fun s hs ↦ hθ.2 s hs.1)
    (T := t + 1) ⟨ht, by linarith⟩).2.1.2.1 he0

/-- Invariance of `e_t < 0` along `IsGradientFlow2D` (`1 ≤ N`). -/
theorem coord0_neg_of_isGradientFlow2D {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) {θ₀ : EuclideanSpace ℝ (Fin 2)}
    {θ : ℝ → EuclideanSpace ℝ (Fin 2)} (hθ : IsGradientFlow2D p q hp hq N θ₀ θ)
    (he0 : θ₀ 0 < 0) {t : ℝ} (ht : 0 ≤ t) :
    θ t 0 < 0 :=
  (local_invariance_and_energy_on_Ico hp hq hN hθ.1 (fun s hs ↦ hθ.2 s hs.1)
    (T := t + 1) ⟨ht, by linarith⟩).2.1.2.2 he0

/-- Forward invariance of `xAxis2D = {θ | θ 0 = 0}` under `IsGradientFlow2D` (`1 ≤ N`). -/
theorem mem_xAxis2D_of_isGradientFlow2D {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) {θ₀ : EuclideanSpace ℝ (Fin 2)}
    {θ : ℝ → EuclideanSpace ℝ (Fin 2)} (hθ : IsGradientFlow2D p q hp hq N θ₀ θ)
    (hθ₀ : θ₀ ∈ xAxis2D) {t : ℝ} (ht : 0 ≤ t) :
    θ t ∈ xAxis2D :=
  coord0_eq_zero_of_isGradientFlow2D hp hq hN hθ hθ₀ ht

/-- Forward invariance of `xAxis2Dᶜ = {θ | θ 0 ≠ 0}` under `IsGradientFlow2D` (`1 ≤ N`). -/
theorem not_mem_xAxis2D_of_isGradientFlow2D {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) {θ₀ : EuclideanSpace ℝ (Fin 2)}
    {θ : ℝ → EuclideanSpace ℝ (Fin 2)} (hθ : IsGradientFlow2D p q hp hq N θ₀ θ)
    (hθ₀ : θ₀ ∉ xAxis2D) {t : ℝ} (ht : 0 ≤ t) :
    θ t ∉ xAxis2D := by
  rw [mem_xAxis2D_iff] at hθ₀ ⊢
  rcases lt_or_gt_of_ne hθ₀ with hlt | hgt
  · exact (coord0_neg_of_isGradientFlow2D hp hq hN hθ hlt ht).ne
  · exact (coord0_pos_of_isGradientFlow2D hp hq hN hθ hgt ht).ne'

/-- Constant energy along the 2D gradient flow: for every initialization `θ₀ ∉ yAxis2D` (`1 ≤ N`),
`flowEnergy2D (θ t 0) (θ t 1) = flowEnergy2D (θ₀ 0) (θ₀ 1)` for all `t ≥ 0`, whereas if
`θ₀ ∈ yAxis2D`, then `θ t ∈ yAxis2D` for all `t ≥ 0`. -/
theorem flowEnergy2D_eq_init_of_isGradientFlow2D {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) {θ₀ : EuclideanSpace ℝ (Fin 2)}
    {θ : ℝ → EuclideanSpace ℝ (Fin 2)} (hθ : IsGradientFlow2D p q hp hq N θ₀ θ)
    (hθ₀ : θ₀ ∉ yAxis2D) {t : ℝ} (ht : 0 ≤ t) :
    flowEnergy2D (θ t 0) (θ t 1) = flowEnergy2D (θ₀ 0) (θ₀ 1) :=
  (local_invariance_and_energy_on_Ico hp hq hN hθ.1 (fun s hs ↦ hθ.2 s hs.1)
    (T := t + 1) ⟨ht, by linarith⟩).2.2.2 hθ₀

/-- Combined constant-energy and `yAxis2D` invariance theorem along the 2D gradient flow (`1 ≤ N`):
if `θ₀ ∉ yAxis2D`, then `flowEnergy2D (θ t 0) (θ t 1) = flowEnergy2D (θ₀ 0) (θ₀ 1)` for all
`t ≥ 0`; if `θ₀ ∈ yAxis2D`, then `θ t ∈ yAxis2D` (`θ t 1 = 0`) for all `t ≥ 0`. -/
theorem flowEnergy2D_const_and_yAxis2D {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) {θ₀ : EuclideanSpace ℝ (Fin 2)}
    {θ : ℝ → EuclideanSpace ℝ (Fin 2)} (hθ : IsGradientFlow2D p q hp hq N θ₀ θ) :
    (θ₀ ∉ yAxis2D → ∀ t ≥ (0 : ℝ),
      flowEnergy2D (θ t 0) (θ t 1) = flowEnergy2D (θ₀ 0) (θ₀ 1)) ∧
    (θ₀ ∈ yAxis2D → ∀ t ≥ (0 : ℝ), θ t ∈ yAxis2D ∧ θ t 1 = 0) :=
  ⟨fun hnot _ ht ↦ flowEnergy2D_eq_init_of_isGradientFlow2D hp hq hN hθ hnot ht,
    fun hmem _ ht ↦ ⟨mem_yAxis2D_of_isGradientFlow2D hp hq hN hθ hmem ht,
      coord1_eq_zero_of_isGradientFlow2D hp hq hN hθ hmem ht⟩⟩

end EnergyConservation

/-! ### Global ODE existence & uniqueness, Kurdyka-Lojasiewicz convergence, and limit energy -/

section GlobalExistenceAndConvergence

private lemma compact_trapping_off_yAxis2D {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) {θ₀ : EuclideanSpace ℝ (Fin 2)}
    (hθ₀ : θ₀ ∉ yAxis2D) :
    ∃ K : Set (EuclideanSpace ℝ (Fin 2)),
      IsCompact K ∧ K ⊆ yAxis2Dᶜ ∧
      ∀ (T : ℝ) (θ : ℝ → EuclideanSpace ℝ (Fin 2)), 0 < T → θ 0 = θ₀ →
        (∀ t ∈ Set.Ico 0 T,
          HasDerivWithinAt θ (-gradient (canonicalLoss p q hp hq N) (θ t)) (Set.Ici 0) t) →
        ∀ t ∈ Set.Ico 0 T, θ t ∈ K := by
  obtain ⟨M, hM, hM_phi⟩ := exists_abs_le_of_phi_le hp hq (canonicalLoss p q hp hq N θ₀)
  let E₀ : ℝ := flowEnergy2D (θ₀ 0) (θ₀ 1)
  let Wmax : ℝ := M + |E₀|
  let Emax : ℝ := Real.sqrt (|E₀| + Wmax ^ 2 + 2 * Wmax)
  let δ : ℝ := min (1 / 2) (Real.exp (-(2 * M + |E₀|)))
  let R : ℝ := Emax + Wmax
  let K : Set (EuclideanSpace ℝ (Fin 2)) :=
    Metric.closedBall 0 R ∩ {θ | δ ≤ |θ 1|}
  have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.exp_pos _)
  have hK_compact : IsCompact K :=
    (isCompact_closedBall 0 R).inter_right
      (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 1).abs)
  have hKU : K ⊆ yAxis2Dᶜ := fun θ hθK h0 ↦ by
    rw [mem_yAxis2D_iff] at h0
    have hle : δ ≤ |θ 1| := hθK.2
    rw [h0, abs_zero] at hle
    exact not_lt_of_ge hle hδ_pos
  refine ⟨K, hK_compact, hKU, fun T θ _ hθ0 hθ t ht ↦ ?_⟩
  obtain ⟨hsign1, -, hloss_le, henergy⟩ :=
    local_invariance_and_energy_on_Ico hp hq hN hθ0 hθ ht
  have hw_ne : θ t 1 ≠ 0 := by
    rcases lt_or_gt_of_ne (show θ₀ 1 ≠ 0 from hθ₀) with hlt | hgt
    · exact (hsign1.2.2 hlt).ne
    · exact (hsign1.2.1 hgt).ne'
  have hscalar : |θ t 0 ^ 2 * (1 + 2 * θ t 1 * |θ t 1|)| ≤ M := by
    apply hM_phi
    rwa [← canonicalLoss_eq_phi hp hq hN (θ t)]
  obtain ⟨hδ_le, hw_le, he_le⟩ := energy_sublevel_bounds hM hw_ne (henergy hθ₀) hscalar
  refine ⟨Metric.mem_closedBall.mpr ?_, hδ_le⟩
  rw [dist_zero_right]
  exact (norm_le_abs_add_abs2D (θ t)).trans (add_le_add he_le hw_le)

private lemma hasDerivAt_canonicalLoss_w_zero {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) (e : ℝ) :
    HasDerivAt (fun x : ℝ ↦ canonicalLoss p q hp hq N !₂[x, 0])
      (2 * deriv (phi p q) (e ^ 2) * e) e := by
  have hfn : (fun x : ℝ ↦ canonicalLoss p q hp hq N !₂[x, 0]) = fun x ↦ phi p q (x ^ 2) := by
    ext x
    rw [canonicalLoss_eq_phi hp hq hN]
    have h0 : (!₂[x, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) 0 = x := rfl
    have h1 : (!₂[x, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) 1 = 0 := rfl
    rw [h0, h1]
    simp
  rw [hfn]
  have hphi : HasDerivAt (phi p q) (deriv (phi p q) (e ^ 2)) (e ^ 2) := by
    rw [deriv_phi hp hq (e ^ 2)]
    exact hasDerivAt_phi hp hq (e ^ 2)
  have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * e) e := by
    simpa using hasDerivAt_pow 2 e
  exact (HasDerivAt.comp (h₂ := phi p q) (h := fun x : ℝ ↦ x ^ 2) e hphi hsq).congr_deriv (by ring)

private lemma gradient_canonicalLoss_w_zero {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) (e : ℝ) :
    gradient (fun x : ℝ ↦ canonicalLoss p q hp hq N !₂[x, 0]) e =
      2 * deriv (phi p q) (e ^ 2) * e := by
  rw [gradient_eq_deriv', (hasDerivAt_canonicalLoss_w_zero hp hq hN e).deriv]

private lemma neg_gradient_canonicalLoss_smul_single0 {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) (e : ℝ) :
    -gradient (canonicalLoss p q hp hq N) (e • EuclideanSpace.single 0 1) =
      (-gradient (fun x : ℝ ↦ canonicalLoss p q hp hq N !₂[x, 0]) e) •
        EuclideanSpace.single 0 1 := by
  rw [gradient_canonicalLoss_w_zero hp hq hN e,
    (hasGradientAt_canonicalLoss hp hq hN (e • EuclideanSpace.single 0 1)).gradient]
  ext i
  fin_cases i <;> simp [mul_assoc, mul_comm, mul_left_comm]

/-- Global forward `[0, ∞)` existence and uniqueness for the 2D gradient flow (`1 ≤ N`): for every
initial point `θ₀ : EuclideanSpace ℝ (Fin 2)`, there exists a trajectory `θ` satisfying
`IsGradientFlow2D p q hp hq N θ₀ θ`, and any two such trajectories agree on `Set.Ici 0`. -/
theorem existsUnique_gradientFlow2D {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) (θ₀ : EuclideanSpace ℝ (Fin 2)) :
    ∃ θ : ℝ → EuclideanSpace ℝ (Fin 2),
      IsGradientFlow2D p q hp hq N θ₀ θ ∧
      ∀ δ : ℝ → EuclideanSpace ℝ (Fin 2),
        IsGradientFlow2D p q hp hq N θ₀ δ → Set.EqOn δ θ (Set.Ici 0) := by
  by_cases hθ₀ : θ₀ ∈ yAxis2D
  · let f1D : ℝ → ℝ := fun x ↦ canonicalLoss p q hp hq N !₂[x, 0]
    have hf1D_an : AnalyticOnNhd ℝ f1D Set.univ := analyticOnNhd_canonicalLoss_w_zero hp hq hN
    have hv_c1 : ContDiffOn ℝ 1 (fun x : ℝ ↦ -gradient f1D x) Set.univ :=
      ((InnerProductSpace.toDual ℝ ℝ).symm.contDiff.comp_contDiffOn
        hf1D_an.fderiv.contDiffOn_of_completeSpace).neg
    obtain ⟨M, hM, hM_phi⟩ := exists_abs_le_of_phi_le hp hq (f1D (θ₀ 0))
    let K1 : Set ℝ := Metric.closedBall 0 (Real.sqrt M)
    have htrap1 : ∀ (T : ℝ) (u : ℝ → ℝ), 0 < T → u 0 = θ₀ 0 →
        (∀ t ∈ Set.Ico 0 T,
          u t ∈ (Set.univ : Set ℝ) ∧ HasDerivWithinAt u (-gradient f1D (u t)) (Set.Ici 0) t) →
        ∀ t ∈ Set.Ico 0 T, u t ∈ K1 := by
      intro T u _ hu0 hu t ht
      let θu : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ u s • EuclideanSpace.single 0 1
      have hθu0 : θu 0 = !₂[θ₀ 0, 0] := by
        rw [vec2_zero_snd_eq_smul_single]
        dsimp [θu]
        rw [hu0]
      have hθu_sol : ∀ s ∈ Set.Ico 0 T,
          HasDerivWithinAt θu (-gradient (canonicalLoss p q hp hq N) (θu s)) (Set.Ici 0) s := by
        intro s hs
        rw [neg_gradient_canonicalLoss_smul_single0 hp hq hN (u s)]
        exact (hu s hs).2.smul_const _
      have hloss_le := (local_invariance_and_energy_on_Ico hp hq hN hθu0 hθu_sol ht).2.2.1
      have hphi_le : phi p q (u t ^ 2) ≤ f1D (θ₀ 0) := by
        have h1 : canonicalLoss p q hp hq N (θu t) = phi p q (u t ^ 2) := by
          rw [canonicalLoss_eq_phi hp hq hN]
          simp [θu]
        rwa [h1] at hloss_le
      have hu_sq : |u t ^ 2| ≤ M := hM_phi (u t ^ 2) hphi_le
      rw [abs_of_nonneg (sq_nonneg _)] at hu_sq
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hu_sq
    obtain ⟨u, hu0, hu_sol, hu_uniq⟩ := ODE.existsUnique_globalForward_of_compactTrapping
      isOpen_univ hv_c1 (mem_univ (θ₀ 0)) (isCompact_closedBall 0 (Real.sqrt M)) (subset_univ _)
      htrap1
    let θ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ u t • EuclideanSpace.single 0 1
    have hθ0_eq : θ₀ = θ₀ 0 • EuclideanSpace.single 0 1 := by
      ext i
      fin_cases i
      · simp
      · simpa using (show θ₀ 1 = 0 from hθ₀)
    have hθ_gf : IsGradientFlow2D p q hp hq N θ₀ θ := by
      refine ⟨by dsimp [θ]; rw [hu0, ← hθ0_eq], fun t ht ↦ ?_⟩
      dsimp only [θ]
      rw [neg_gradient_canonicalLoss_smul_single0 hp hq hN (u t)]
      exact ((hu_sol t ht).2.2.smul_const _).hasDerivWithinAt
    refine ⟨θ, hθ_gf, fun δ hδ t ht ↦ ?_⟩
    have hδ_w0 : ∀ s ≥ (0 : ℝ), δ s 1 = 0 := fun s hs ↦
      mem_yAxis2D_of_isGradientFlow2D hp hq hN hδ hθ₀ hs
    have hδ_eq : ∀ s ≥ (0 : ℝ), δ s = δ s 0 • EuclideanSpace.single 0 1 := fun s hs ↦ by
      ext i
      fin_cases i
      · simp
      · simp [hδ_w0 s hs]
    have hδ0_sol : ∀ s ∈ Set.Ici (0 : ℝ),
        δ s 0 ∈ (Set.univ : Set ℝ) ∧
        HasDerivWithinAt (fun r ↦ δ r 0) (-gradient f1D (δ s 0)) (Set.Ici 0) s := by
      intro s hs
      refine ⟨mem_univ _, ?_⟩
      have hd := hasDerivWithinAt_coord0_of_isGradientFlow2D hp hq hN hδ hs
      rw [hδ_w0 s hs] at hd
      rw [show f1D = fun x ↦ canonicalLoss p q hp hq N !₂[x, 0] from rfl,
        gradient_canonicalLoss_w_zero hp hq hN (δ s 0)]
      exact hd.congr_deriv (by simp)
    have hu_eq : δ t 0 = u t := hu_uniq (fun r ↦ δ r 0) (by rw [hδ.1]) hδ0_sol ht
    rw [hδ_eq t ht, hu_eq]
  · obtain ⟨K, hK_compact, hKU, htrap⟩ := compact_trapping_off_yAxis2D hp hq hN hθ₀
    have hf_an : AnalyticOnNhd ℝ (canonicalLoss p q hp hq N) yAxis2Dᶜ :=
      analyticOnNhd_canonicalLoss_off_w_zero hp hq hN
    have hv_c1 : ContDiffOn ℝ 1 (fun x ↦ -gradient (canonicalLoss p q hp hq N) x) yAxis2Dᶜ :=
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.contDiff.comp_contDiffOn
        hf_an.fderiv.contDiffOn_of_completeSpace).neg
    obtain ⟨θ, hθ0, hθ_sol, hθ_uniq⟩ := ODE.existsUnique_globalForward_of_compactTrapping
      isOpen_compl_yAxis2D hv_c1 hθ₀ hK_compact hKU
      (fun T γ hT hγ0 hγ t ht ↦ htrap T γ hT hγ0 (fun s hs ↦ (hγ s hs).2) t ht)
    have hθ_gf : IsGradientFlow2D p q hp hq N θ₀ θ :=
      ⟨hθ0, fun t ht ↦ (hθ_sol t ht).2.2.hasDerivWithinAt⟩
    refine ⟨θ, hθ_gf, fun δ hδ ↦ hθ_uniq δ hδ.1 fun t ht ↦
      ⟨not_mem_yAxis2D_of_isGradientFlow2D hp hq hN hδ hθ₀ ht, hδ.2 t ht⟩⟩

/-- Global convergence of the 2D gradient flow (`1 ≤ N`): every `IsGradientFlow2D` trajectory `θ`
starting from any `θ₀ : EuclideanSpace ℝ (Fin 2)`
(i) has bounded forward orbit `θ '' Set.Ici 0`,
(ii) converges as `t → ∞` to a point `θ_lim : EuclideanSpace ℝ (Fin 2)` with finite metric length
`∫⁻ t in Set.Ioi 0, TauCeti.metricDerivative θ t < ⊤`, and
(iii) satisfies `‖gradient (canonicalLoss ...) (θ t)‖ → 0` and
`HasGradientAt (canonicalLoss ...) 0 θ_lim` (`gradient (canonicalLoss ...) θ_lim = 0`). -/
theorem gradientFlow2D_convergence {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) {θ₀ : EuclideanSpace ℝ (Fin 2)}
    {θ : ℝ → EuclideanSpace ℝ (Fin 2)} (hθ : IsGradientFlow2D p q hp hq N θ₀ θ) :
    Bornology.IsBounded (θ '' Set.Ici 0) ∧
    ∃ θ_lim : EuclideanSpace ℝ (Fin 2),
      Tendsto θ atTop (𝓝 θ_lim) ∧
      Tendsto (fun t ↦ ‖gradient (canonicalLoss p q hp hq N) (θ t)‖) atTop (𝓝 0) ∧
      gradient (canonicalLoss p q hp hq N) θ_lim = 0 ∧
      HasGradientAt (canonicalLoss p q hp hq N) 0 θ_lim ∧
      ∫⁻ t in Set.Ioi (0 : ℝ), TauCeti.metricDerivative θ t < ⊤ := by
  by_cases hθ₀ : θ₀ ∈ yAxis2D
  · let f1D : ℝ → ℝ := fun x ↦ canonicalLoss p q hp hq N !₂[x, 0]
    let u : ℝ → ℝ := fun t ↦ θ t 0
    have hw0 : ∀ t ≥ (0 : ℝ), θ t 1 = 0 := fun t ht ↦
      mem_yAxis2D_of_isGradientFlow2D hp hq hN hθ hθ₀ ht
    have hθ_eq : ∀ t ≥ (0 : ℝ), θ t = u t • EuclideanSpace.single 0 1 := fun t ht ↦ by
      ext i
      fin_cases i
      · simp [u]
      · simp [hw0 t ht]
    have hnorm1 : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by
      simp [EuclideanSpace.single]
    obtain ⟨M, _, hM_phi⟩ := exists_abs_le_of_phi_le hp hq (canonicalLoss p q hp hq N θ₀)
    have hu_bound : ∀ t ≥ (0 : ℝ), |u t| ≤ Real.sqrt M := fun t ht ↦ by
      have hle := canonicalLoss_le_init_of_isGradientFlow2D hp hq hN hθ ht
      rw [canonicalLoss_eq_phi hp hq hN (θ t), hw0 t ht] at hle
      simp only [abs_zero, mul_zero, add_zero, mul_one] at hle
      have hsq := hM_phi (u t ^ 2) hle
      rw [abs_of_nonneg (sq_nonneg _)] at hsq
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq
    have hbdd_θ : Bornology.IsBounded (θ '' Set.Ici 0) := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨Real.sqrt M, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, hθ_eq t ht, norm_smul, hnorm1, mul_one,
        Real.norm_eq_abs]
      exact hu_bound t ht
    have hbdd_u : Bornology.IsBounded (u '' Set.Ici 0) := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨Real.sqrt M, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      exact hu_bound t ht
    have hu_deriv : ∀ t ≥ (0 : ℝ), HasDerivWithinAt u (-gradient f1D (u t)) (Set.Ici 0) t := by
      intro t ht
      have hd := hasDerivWithinAt_coord0_of_isGradientFlow2D hp hq hN hθ ht
      rw [hw0 t ht] at hd
      rw [show f1D = fun x ↦ canonicalLoss p q hp hq N !₂[x, 0] from rfl,
        gradient_canonicalLoss_w_zero hp hq hN (u t)]
      exact hd.congr_deriv (by simp [u])
    obtain ⟨e_lim, he_lim, hgrad1_zero, hlen_u⟩ :=
      VariationalAnalysis.tendsto_of_hasDerivWithinAt_neg_gradient_univ_of_isBounded
        (analyticOnNhd_canonicalLoss_w_zero hp hq hN) hu_deriv hbdd_u
    let θ_lim : EuclideanSpace ℝ (Fin 2) := e_lim • EuclideanSpace.single 0 1
    have hlim_θ : Tendsto θ atTop (𝓝 θ_lim) :=
      (he_lim.smul_const (EuclideanSpace.single 0 1)).congr'
        ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hθ_eq t ht).symm)
    have hgrad_lim : gradient (canonicalLoss p q hp hq N) θ_lim = 0 := by
      have hneg := neg_gradient_canonicalLoss_smul_single0 hp hq hN e_lim
      dsimp only [θ_lim]
      rw [hgrad1_zero, neg_zero, zero_smul] at hneg
      exact neg_eq_zero.mp hneg
    have hhasGrad_lim : HasGradientAt (canonicalLoss p q hp hq N) 0 θ_lim := by
      rw [← hgrad_lim]
      exact (differentiable_canonicalLoss hp hq hN θ_lim).hasGradientAt
    have hgrad_tendsto :
        Tendsto (fun t ↦ ‖gradient (canonicalLoss p q hp hq N) (θ t)‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def, hgrad_lim, norm_zero] using
        ((continuous_gradient_canonicalLoss hp hq hN).norm.tendsto θ_lim).comp hlim_θ
    have hlen_eq : ∫⁻ t in Set.Ioi (0 : ℝ), TauCeti.metricDerivative θ t =
        ∫⁻ t in Set.Ioi (0 : ℝ), TauCeti.metricDerivative u t := by
      refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have ht_pos : 0 < t := ht
      have hd_θ := hasDerivAt_of_isGradientFlow2D hθ ht_pos
      have hd_u : HasDerivAt u (-gradient f1D (u t)) t :=
        (hu_deriv t ht_pos.le).hasDerivAt (Ici_mem_nhds ht_pos)
      rw [hd_θ.metricDerivative_eq, hd_u.metricDerivative_eq, hθ_eq t ht_pos.le,
        neg_gradient_canonicalLoss_smul_single0 hp hq hN (u t)]
      change ‖(-gradient f1D (u t)) • (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))‖ₑ =
        ‖-gradient f1D (u t)‖ₑ
      rw [eNorm_smul, show ‖(EuclideanSpace.single (0 : Fin 2) (1 : ℝ))‖ₑ = 1 by
        rw [← ofReal_norm, hnorm1, ENNReal.ofReal_one], mul_one]
    exact ⟨hbdd_θ, θ_lim, hlim_θ, hgrad_tendsto, hgrad_lim, hhasGrad_lim, hlen_eq ▸ hlen_u⟩
  · obtain ⟨K, hK_compact, hKU, htrap⟩ := compact_trapping_off_yAxis2D hp hq hN hθ₀
    have himg_sub : θ '' Set.Ici 0 ⊆ K := by
      rintro _ ⟨t, ht, rfl⟩
      exact htrap (t + 1) θ (by linarith [show 0 ≤ t from ht]) hθ.1
        (fun s hs ↦ hθ.2 s hs.1) t ⟨ht, by linarith⟩
    have hbdd_θ : Bornology.IsBounded (θ '' Set.Ici 0) :=
      hK_compact.isBounded.subset himg_sub
    have hclos_sub : closure (θ '' Set.Ici 0) ⊆ yAxis2Dᶜ :=
      (closure_minimal himg_sub hK_compact.isClosed).trans hKU
    obtain ⟨θ_lim, _, hlim_θ, hgrad_lim, hlen_θ⟩ :=
      VariationalAnalysis.tendsto_of_hasDerivWithinAt_neg_gradient_of_isBounded
        isOpen_compl_yAxis2D (analyticOnNhd_canonicalLoss_off_w_zero hp hq hN) hθ.2 hbdd_θ
        hclos_sub
    have hhasGrad_lim : HasGradientAt (canonicalLoss p q hp hq N) 0 θ_lim := by
      rw [← hgrad_lim]
      exact (differentiable_canonicalLoss hp hq hN θ_lim).hasGradientAt
    have hgrad_tendsto :
        Tendsto (fun t ↦ ‖gradient (canonicalLoss p q hp hq N) (θ t)‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def, hgrad_lim, norm_zero] using
        ((continuous_gradient_canonicalLoss hp hq hN).norm.tendsto θ_lim).comp hlim_θ
    exact ⟨hbdd_θ, θ_lim, hlim_θ, hgrad_tendsto, hgrad_lim, hhasGrad_lim, hlen_θ⟩

/-- Limit-point energy conservation off `yAxis2D` (`1 ≤ N`): if `θ₀ ∉ yAxis2D` and `θ` converges
to `θ_lim`, then `θ_lim ∉ yAxis2D` and
`flowEnergy2D (θ_lim 0) (θ_lim 1) = flowEnergy2D (θ₀ 0) (θ₀ 1)`. -/
theorem flowEnergy2D_lim_of_not_mem_yAxis2D {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) {θ₀ θ_lim : EuclideanSpace ℝ (Fin 2)}
    {θ : ℝ → EuclideanSpace ℝ (Fin 2)} (hθ : IsGradientFlow2D p q hp hq N θ₀ θ)
    (hθ₀ : θ₀ ∉ yAxis2D) (hlim : Tendsto θ atTop (𝓝 θ_lim)) :
    θ_lim ∉ yAxis2D ∧ flowEnergy2D (θ_lim 0) (θ_lim 1) = flowEnergy2D (θ₀ 0) (θ₀ 1) := by
  obtain ⟨K, hK_compact, hKU, htrap⟩ := compact_trapping_off_yAxis2D hp hq hN hθ₀
  have hmem_ev : ∀ᶠ t in atTop, θ t ∈ K :=
    (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
      htrap (t + 1) θ (by linarith) hθ.1 (fun s hs ↦ hθ.2 s hs.1) t ⟨ht, by linarith⟩
  have hlim_K : θ_lim ∈ K := hK_compact.isClosed.mem_of_tendsto hlim hmem_ev
  have hlim_not : θ_lim ∉ yAxis2D := hKU hlim_K
  have hcont_at : ContinuousAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ flowEnergy2D (v 0) (v 1))
      θ_lim :=
    continuousOn_flowEnergy2D.continuousAt (isOpen_compl_yAxis2D.mem_nhds hlim_not)
  have htend_E : Tendsto (fun t ↦ flowEnergy2D (θ t 0) (θ t 1)) atTop
      (𝓝 (flowEnergy2D (θ_lim 0) (θ_lim 1))) :=
    hcont_at.tendsto.comp hlim
  have htend_const : Tendsto (fun t ↦ flowEnergy2D (θ t 0) (θ t 1)) atTop
      (𝓝 (flowEnergy2D (θ₀ 0) (θ₀ 1))) :=
    tendsto_const_nhds.congr'
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
        (flowEnergy2D_eq_init_of_isGradientFlow2D hp hq hN hθ hθ₀ ht).symm)
  exact ⟨hlim_not, tendsto_nhds_unique htend_E htend_const⟩

/-- Limit-point barrier invariance on `yAxis2D` (`1 ≤ N`): if `θ₀ ∈ yAxis2D` and `θ` converges
to `θ_lim`, then `θ_lim ∈ yAxis2D`. -/
theorem mem_yAxis2D_lim_of_mem_yAxis2D {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) {θ₀ θ_lim : EuclideanSpace ℝ (Fin 2)}
    {θ : ℝ → EuclideanSpace ℝ (Fin 2)} (hθ : IsGradientFlow2D p q hp hq N θ₀ θ)
    (hθ₀ : θ₀ ∈ yAxis2D) (hlim : Tendsto θ atTop (𝓝 θ_lim)) :
    θ_lim ∈ yAxis2D :=
  isClosed_yAxis2D.mem_of_tendsto hlim
    ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦
      mem_yAxis2D_of_isGradientFlow2D hp hq hN hθ hθ₀ ht)

/-- Combined characterization of the limit point's energy and `yAxis2D` membership (`1 ≤ N`). -/
theorem flowEnergy2D_lim_and_yAxis2D {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) {θ₀ θ_lim : EuclideanSpace ℝ (Fin 2)}
    {θ : ℝ → EuclideanSpace ℝ (Fin 2)} (hθ : IsGradientFlow2D p q hp hq N θ₀ θ)
    (hlim : Tendsto θ atTop (𝓝 θ_lim)) :
    (θ₀ ∉ yAxis2D →
      θ_lim ∉ yAxis2D ∧ flowEnergy2D (θ_lim 0) (θ_lim 1) = flowEnergy2D (θ₀ 0) (θ₀ 1)) ∧
    (θ₀ ∈ yAxis2D → θ_lim ∈ yAxis2D) :=
  ⟨fun hnot ↦ flowEnergy2D_lim_of_not_mem_yAxis2D hp hq hN hθ hnot hlim,
    fun hmem ↦ mem_yAxis2D_lim_of_mem_yAxis2D hp hq hN hθ hmem hlim⟩

end GlobalExistenceAndConvergence

end Papers.arxiv_2406_03072
