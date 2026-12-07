module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kolade Adjibi, Allan Martinez, Miguel
   Mascorro, Carlos Montes, Tamer Oraby, Rita Sandoval, Erwin Suazo, "Exact Solutions of
   Stochastic Burgers-KdV Equation with variable coefficients", arXiv:2403.19959 (v1),
   https://arxiv.org/abs/2403.19959. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19959.Defs
public import Papers.arxiv_2403_19959.GaussianSDE
public import Papers.arxiv_2403_19959.TravelingWaves

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2403_19959.ItoChainRule
import Papers.arxiv_2403_19959.SpaceTimeIto
import TauCeti.MeasureTheory.Measure.NNReal

/-!
# Advection-Noise Stochastic KdV–Burgers Reduction

Formalization of Section 3, Lemma 3 part (1) (lines 312–331; proof Eq. (3.5), lines 354–381) for
the variable-coefficient advection-noise stochastic KdV–Burgers equation Eq. (1.1) (lines 125–129)
of Adjibi et al., *Exact Solutions of Stochastic Burgers-KdV Equation with Variable Coefficients*
(`arXiv:2403.19959v1`).

## Main declarations

* `Papers.arxiv_2403_19959.itoProcess_comp_detKdVBurgers_advection`
* `Papers.arxiv_2403_19959.advectionKdVBurgers_of_detKdVBurgers_itoProcess`
* `Papers.arxiv_2403_19959.advectionKdVBurgers_solution_zero`
* `Papers.arxiv_2403_19959.advectionKdVBurgers_solution_on_Icc`
* `Papers.arxiv_2403_19959.advectionKdVBurgers_solution_on_Icc_continuous`
* `Papers.arxiv_2403_19959.advectionKdVBurgers_initial_time_shift_discrepancy`

## Source correspondence

* `main.tex` (`arXiv:2403.19959v1`, Section 1 & Section 3):
  Eq. (1.1) (lines 125–129), Lemma 3 part (1) (lines 312–331), deterministic counterpart
  Eq. (3.1), characteristic SDE Eq. (3.2), and space-time Itô expansion Eq. (3.5) (lines 354–381).

## Formalization Notes

* For `0 < t₀`, Eq. (1.1) and Eq. (3.1) write initial data at `t = 0` (`u(0, z) = φ(z)`
  and `U(0, x) = φ(x)`) while solving on `[t₀, T]` with `X_{t₀} = z`. At the left endpoint
  `t = t₀`, `u(t₀, z) = U(t₀, z)` generally differs from `U(0, z)` (certified by
  `advectionKdVBurgers_initial_time_shift_discrepancy`), so the initial condition on `[t₀, T]`
  is `U(t₀, x) = φ(x)` (specializing to `U(0, x) = φ(x)` when `t₀ = 0`).
-/

public section

noncomputable section

namespace Papers.arxiv_2403_19959

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### Advection-Noise KdV–Burgers Reduction -/

section AdvectionReduction

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Space-time Itô expansion of `U(t, X_t(z))` for a spatially uniform shift `X_t(z) = z + ξ_t`
solving `dξ_t = α(t) dt + σ(t) dW_t`, yielding the space-time drift and diffusion terms before
substituting the deterministic PDE for `U`. -/
theorem itoProcess_comp_detKdVBurgers_advection {α σ : ℝ → ℝ} {ξ : ℝ≥0 → Ω → ℝ}
    (hξ : IsItoProcess ℱ W P ξ (fun t _ ↦ α (t : ℝ)) (fun t _ ↦ σ (t : ℝ)))
    {X : ℝ → ℝ≥0 → Ω → ℝ} (hX : ∀ z t ω, X z t ω = z + ξ t ω)
    {U : ℝ → ℝ → ℝ} (hU : ContDiff ℝ 2 (Function.uncurry U)) (z : ℝ) :
    IsItoProcess ℱ W P (fun t ω ↦ U (t : ℝ) (X z t ω))
      (fun t ω ↦
        deriv (fun s ↦ U s (X z t ω)) (t : ℝ) +
        α (t : ℝ) * deriv (U (t : ℝ)) (X z t ω) +
        (1 / 2) * (σ (t : ℝ)) ^ 2 * deriv (deriv (U (t : ℝ))) (X z t ω))
      (fun t ω ↦ σ (t : ℝ) * deriv (U (t : ℝ)) (X z t ω)) := by
  have hXz : IsItoProcess ℱ W P (fun t ω ↦ X z t ω)
      (fun t _ ↦ α (t : ℝ)) (fun t _ ↦ σ (t : ℝ)) := by
    have hadd := (IsItoProcess.const hξ.isFilteredPreBrownian hξ.ae_continuous_W
      (stronglyMeasurable_const (b := z))).add hξ
    exact isItoProcess_congr hadd (by ext t ω; simp [hX])
      (by ext t ω; simp) (by ext t ω; simp)
  exact isItoProcess_congr (isItoProcess_comp_spaceTime hU hXz) rfl rfl rfl

/-- Any continuous Brownian Itô shift `ξ` with drift `α` and diffusion `σ`, composed with a
classical solution `U` of the Itô-adjusted deterministic KdV–Burgers equation, solves the
advection-noise stochastic KdV–Burgers equation globally on `ℝ≥0`. -/
theorem advectionKdVBurgers_of_detKdVBurgers_itoProcess {δ μ β α γ σ : ℝ → ℝ}
    {ξ : ℝ≥0 → Ω → ℝ}
    (hξ : IsItoProcess ℱ W P ξ (fun t _ ↦ α (t : ℝ)) (fun t _ ↦ σ (t : ℝ)))
    {X : ℝ → ℝ≥0 → Ω → ℝ} (hX : ∀ z t ω, X z t ω = z + ξ t ω)
    {U : ℝ → ℝ → ℝ} (hU : SolvesDetKdVBurgers δ (fun t ↦ μ t - (1 / 2) * σ t ^ 2) β 0 γ U) :
    SolvesAdvectionKdVBurgersSPDE ℱ W P δ μ β α γ σ (fun t z ω ↦ U (t : ℝ) (X z t ω)) := by
  rw [solvesAdvectionKdVBurgersSPDE_iff]
  refine ⟨.of_forall fun ω t ↦ ?_, fun z ↦ ?_⟩
  · simpa only [hX] using contDiff_shift_add (hU.contDiff_space (t : ℝ)) (ξ t ω)
  · refine isItoProcess_congr
      (itoProcess_comp_detKdVBurgers_advection hξ hX hU.contDiff_uncurry z) rfl ?_ ?_
    · ext t ω
      have hsp : (fun y ↦ U (t : ℝ) (X y t ω)) = fun y ↦ U (t : ℝ) (y + ξ t ω) :=
        funext fun y ↦ by rw [hX]
      rw [hU.pde (t : ℝ) (X z t ω), kdvBurgersSpatialOp_apply, hsp,
        deriv_shift_add (U (t : ℝ)) (ξ t ω) z, deriv2_shift_add (U (t : ℝ)) (ξ t ω) z,
        deriv3_shift_add (U (t : ℝ)) (ξ t ω) z, ← hX z t ω]
      simp only [Pi.zero_apply]; ring
    · ext t ω
      have hsp : (fun y ↦ U (t : ℝ) (X y t ω)) = fun y ↦ U (t : ℝ) (y + ξ t ω) :=
        funext fun y ↦ by rw [hX]
      rw [hsp, deriv_shift_add (U (t : ℝ)) (ξ t ω) z, ← hX z t ω]

/-- Exact advection-noise KdV–Burgers SPDE solution starting at `t₀ = 0` constructed from
`linearAdditiveSDE` and a deterministic classical solution `U` with initial profile `φ`. -/
theorem advectionKdVBurgers_solution_zero (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {δ μ β α γ σ φ : ℝ → ℝ}
    (hα : Continuous (fun s : ℝ≥0 ↦ α (s : ℝ)))
    (hσ : Continuous (fun s : ℝ≥0 ↦ σ (s : ℝ)))
    {U : ℝ → ℝ → ℝ}
    (hU : SolvesDetKdVBurgers δ (fun t ↦ μ t - (1 / 2) * σ t ^ 2) β 0 γ U)
    (hinit : ∀ x : ℝ, U 0 x = φ x) :
    let u : ℝ≥0 → ℝ → Ω → ℝ := fun t z ω ↦
      U (t : ℝ) (linearAdditiveSDE hW (fun s ↦ α (s : ℝ)) (fun s ↦ σ (s : ℝ))
        (fun _ ↦ z) 0 t ω)
    SolvesAdvectionKdVBurgersSPDE ℱ W P δ μ β α γ σ u ∧ ∀ z ω, u 0 z ω = φ z := by
  dsimp only
  let ξ : ℝ≥0 → Ω → ℝ :=
    linearAdditiveSDE hW (fun s ↦ α (s : ℝ)) (fun s ↦ σ (s : ℝ)) 0 0
  have hξ : IsItoProcess ℱ W P ξ (fun t _ ↦ α (t : ℝ)) (fun t _ ↦ σ (t : ℝ)) :=
    isItoProcess_linearAdditiveSDE_zero hW hc hα.measurable (locallyBounded_of_continuous hα)
      hσ.measurable (locallyBounded_of_continuous hσ) stronglyMeasurable_const
  have hX : ∀ z t ω, linearAdditiveSDE hW (fun s ↦ α (s : ℝ)) (fun s ↦ σ (s : ℝ))
      (fun _ ↦ z) 0 t ω = z + ξ t ω := fun z t ω ↦ by
    simp only [ξ, linearAdditiveSDE_apply, Pi.zero_apply, zero_add]; ring
  refine ⟨advectionKdVBurgers_of_detKdVBurgers_itoProcess hξ hX hU, fun z ω ↦ ?_⟩
  simp only [linearAdditiveSDE_self, NNReal.coe_zero, hinit]

private lemma linearAdditiveSDE_shift_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (α₁ σ₁ : ℝ → ℝ) (t₀ s : ℝ≥0) (y : ℝ) (ω : Ω) :
    linearAdditiveSDE hW (fun r ↦ α₁ (r : ℝ)) (fun r ↦ σ₁ (r : ℝ)) (fun _ ↦ y) t₀ s ω =
      y + linearAdditiveSDE hW (fun r ↦ α₁ (r : ℝ)) (fun r ↦ σ₁ (r : ℝ)) 0 t₀ s ω := by
  simp only [linearAdditiveSDE_apply, Pi.zero_apply, zero_add]; ring

private lemma ae_continuous_linearAdditiveSDE (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (t₀ : ℝ≥0) {α₁ σ₁ : ℝ → ℝ}
    (hα₁ : Continuous α₁) (hσ₁ : Continuous σ₁) (z : ℝ) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦
      linearAdditiveSDE hW (fun s ↦ α₁ (s : ℝ)) (fun s ↦ σ₁ (s : ℝ)) (fun _ ↦ z) t₀ t ω) := by
  have hα_coe : Continuous (fun r : ℝ ↦ α₁ (r.toNNReal : ℝ)) :=
    hα₁.comp (NNReal.continuous_coe.comp continuous_real_toNNReal)
  have hc_det : Continuous (fun t : ℝ≥0 ↦ z + ∫ s in (t₀ : ℝ)..(t : ℝ), α₁ (s.toNNReal : ℝ)) :=
    continuous_const.add ((intervalIntegral.continuous_primitive
      (fun a b ↦ hα_coe.intervalIntegrable a b) (t₀ : ℝ)).comp NNReal.continuous_coe)
  have hσ_nn : Continuous (fun s : ℝ≥0 ↦ σ₁ (s : ℝ)) := hσ₁.comp NNReal.continuous_coe
  filter_upwards [ae_continuous_deterministicItoIntegral hW hc hσ_nn.measurable
    (locallyBounded_of_continuous hσ_nn) t₀] with ω hI
  have hfun : (fun t : ℝ≥0 ↦
      linearAdditiveSDE hW (fun s ↦ α₁ (s : ℝ)) (fun s ↦ σ₁ (s : ℝ)) (fun _ ↦ z) t₀ t ω) =
      fun t : ℝ≥0 ↦ (z + ∫ s in (t₀ : ℝ)..(t : ℝ), α₁ (s.toNNReal : ℝ)) +
        deterministicItoIntegral hW (fun s ↦ σ₁ (s : ℝ)) t₀ t ω := by
    ext t; simp only [linearAdditiveSDE_apply]
  rw [hfun]; exact hc_det.add hI

private lemma contDiff_comp_linearAdditiveSDE (hW : IsFilteredPreBrownianReal ℱ W P)
    (α₁ σ₁ : ℝ → ℝ) (t₀ t : ℝ≥0) {U : ℝ → ℝ → ℝ} (hU : ContDiff ℝ 3 (U (t : ℝ))) (ω : Ω) :
    ContDiff ℝ 3 (fun y ↦ U (t : ℝ) (linearAdditiveSDE hW (fun s ↦ α₁ (s : ℝ))
      (fun s ↦ σ₁ (s : ℝ)) (fun _ ↦ y) t₀ t ω)) := by
  simp_rw [linearAdditiveSDE_shift_eq]; exact contDiff_shift_add hU _

private lemma deriv_comp_linearAdditiveSDE (hW : IsFilteredPreBrownianReal ℱ W P)
    (α₁ σ₁ : ℝ → ℝ) (t₀ s : ℝ≥0) (U : ℝ → ℝ → ℝ) (z : ℝ) (ω : Ω) :
    deriv (fun y ↦ U (s : ℝ) (linearAdditiveSDE hW (fun r ↦ α₁ (r : ℝ))
      (fun r ↦ σ₁ (r : ℝ)) (fun _ ↦ y) t₀ s ω)) z =
      deriv (U (s : ℝ)) (linearAdditiveSDE hW (fun r ↦ α₁ (r : ℝ))
        (fun r ↦ σ₁ (r : ℝ)) (fun _ ↦ z) t₀ s ω) := by
  simp_rw [linearAdditiveSDE_shift_eq]; rw [deriv_shift_add]

private lemma isStronglyPredictable_linearAdditiveSDE_ite (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (t₀ T : ℝ≥0) {α₁ σ₁ : ℝ → ℝ}
    (hα₁ : Continuous α₁) (hσ₁ : Continuous σ₁) (z : ℝ) :
    IsStronglyPredictable ℱ (fun s ω ↦ if s ∈ Ioc t₀ T then
      linearAdditiveSDE hW (fun r ↦ α₁ (r : ℝ)) (fun r ↦ σ₁ (r : ℝ)) (fun _ ↦ z) t₀ s ω
      else 0) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let d (s : ℝ≥0) : ℝ := z + ∫ r in (t₀ : ℝ)..(s : ℝ), α₁ (r.toNNReal : ℝ)
  have hα_coe : Continuous (fun r : ℝ ↦ α₁ (r.toNNReal : ℝ)) :=
    hα₁.comp (NNReal.continuous_coe.comp continuous_real_toNNReal)
  have hd_c : Continuous d :=
    continuous_const.add ((intervalIntegral.continuous_primitive
      (fun a b ↦ hα_coe.intervalIntegrable a b) (t₀ : ℝ)).comp NNReal.continuous_coe)
  have hd_pred : IsStronglyPredictable ℱ (fun s (_ : Ω) ↦ if s ∈ Ioc t₀ T then d s else 0) :=
    isStronglyPredictable_ite_mem_Ioc (t₀ := t₀) (T := T)
      ((hd_c.measurable.comp ℱ.measurable_fst_predictable).stronglyMeasurable)
  have hbi_σ := brownianIntegrable_deterministic (ℱ := ℱ) (P := P)
    (hσ₁.comp NNReal.continuous_coe)
  have hI_s := isStronglyPredictable_ite_mem_Ioc (t₀ := t₀) (T := T)
    (hW.isStronglyPredictable_itoIntegral hc hbi_σ)
  have hI_t₀ := isStronglyPredictable_ite_mem_Ioc_const (t₀ := t₀) (T := T)
    ((hW.isStronglyPredictable_itoIntegral hc hbi_σ).stronglyAdapted t₀)
  have heq_ite : (fun s ω ↦ if s ∈ Ioc t₀ T then
        linearAdditiveSDE hW (fun r ↦ α₁ (r : ℝ)) (fun r ↦ σ₁ (r : ℝ)) (fun _ ↦ z) t₀ s ω
        else 0) =
      (fun s ω ↦ if s ∈ Ioc t₀ T then d s else 0) +
        ((fun s ω ↦ if s ∈ Ioc t₀ T then hW.itoIntegral (fun r _ ↦ σ₁ (r : ℝ)) s ω else 0) -
         (fun s ω ↦ if s ∈ Ioc t₀ T then hW.itoIntegral (fun r _ ↦ σ₁ (r : ℝ)) t₀ ω else 0)) := by
    ext s ω; by_cases hs : s ∈ Ioc t₀ T
    · simp only [hs, ↓reduceIte, Pi.add_apply, Pi.sub_apply, linearAdditiveSDE_apply,
        deterministicItoIntegral_apply, d]
    · simp only [hs, ↓reduceIte, Pi.add_apply, Pi.sub_apply, sub_self, Pi.zero_apply, add_zero]
  rw [heq_ite]; exact hd_pred.add (hI_s.sub hI_t₀)

private lemma linearAdditiveSDE_comp_regularity (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (t₀ T : ℝ≥0)
    {α₁ σ₁ σ : ℝ → ℝ} (hα₁ : Continuous α₁) (hσ₁ : Continuous σ₁)
    (hσ_eq : ∀ s ∈ Ioc t₀ T, σ (s : ℝ) = σ₁ (s : ℝ))
    {U U_ext : ℝ → ℝ → ℝ} (hU_ext : ContDiff ℝ 2 (Function.uncurry U_ext))
    (hU_eq : ∀ t ∈ Icc (t₀ : ℝ) (T : ℝ), ∀ x : ℝ, U_ext t x = U t x) (z : ℝ) :
    let u : ℝ≥0 → ℝ → Ω → ℝ := fun t y ω ↦
      U (t : ℝ) (linearAdditiveSDE hW (fun r ↦ α₁ (r : ℝ)) (fun r ↦ σ₁ (r : ℝ))
        (fun _ ↦ y) t₀ t ω)
    StronglyMeasurable[ℱ t₀] (fun ω ↦ u t₀ z ω) ∧
    IsStronglyPredictable ℱ (fun s ω ↦ if s ∈ Ioc t₀ T then u s z ω else 0) ∧
    (∀ᵐ ω ∂P, ContinuousOn (fun t : ℝ≥0 ↦ u t z ω) (Icc t₀ T)) ∧
    LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ if s ∈ Ioc t₀ T then σ (s : ℝ) * deriv (fun y ↦ u s y ω) z else 0) := by
  classical
  let X_sde (y : ℝ) (s : ℝ≥0) (ω : Ω) : ℝ :=
    linearAdditiveSDE hW (fun r ↦ α₁ (r : ℝ)) (fun r ↦ σ₁ (r : ℝ)) (fun _ ↦ y) t₀ s ω
  let u : ℝ≥0 → ℝ → Ω → ℝ := fun t y ω ↦ U (t : ℝ) (X_sde y t ω)
  let u_ext : ℝ≥0 → ℝ → Ω → ℝ := fun t y ω ↦ U_ext (t : ℝ) (X_sde y t ω)
  have hu_eq_on {s : ℝ≥0} (hs : s ∈ Icc t₀ T) (y : ℝ) (ω : Ω) : u_ext s y ω = u s y ω :=
    hU_eq (s : ℝ) ⟨NNReal.coe_le_coe.mpr hs.1, NNReal.coe_le_coe.mpr hs.2⟩ (X_sde y s ω)
  have hderiv_eq_on {s : ℝ≥0} (hs : s ∈ Icc t₀ T) (ω : Ω) :
      deriv (fun y ↦ u s y ω) z = deriv (fun y ↦ u_ext s y ω) z := by
    congr 1; ext y; exact (hu_eq_on hs y ω).symm
  obtain ⟨_, hUx_cd, _⟩ := contDiff_partials_two hU_ext
  have hX_cont := ae_continuous_linearAdditiveSDE hW hc t₀ hα₁ hσ₁ z
  have hX_pred := isStronglyPredictable_linearAdditiveSDE_ite hW hc t₀ T hα₁ hσ₁ z
  have hpath_pred : IsStronglyPredictable ℱ (fun s ω ↦
      ((s : ℝ), if s ∈ Ioc t₀ T then X_sde z s ω else 0)) :=
    ((NNReal.continuous_coe.measurable.comp ℱ.measurable_fst_predictable).prodMk
      hX_pred.measurable).stronglyMeasurable
  have hu_pred : IsStronglyPredictable ℱ (fun s ω ↦ if s ∈ Ioc t₀ T then u s z ω else 0) := by
    have heq : (fun s ω ↦ if s ∈ Ioc t₀ T then
          U_ext (s : ℝ) (if s ∈ Ioc t₀ T then X_sde z s ω else 0) else 0) =
        fun s ω ↦ if s ∈ Ioc t₀ T then u s z ω else 0 := by
      ext s ω; by_cases hs : s ∈ Ioc t₀ T
      · simp only [hs, ↓reduceIte]; exact hu_eq_on (Ioc_subset_Icc_self hs) z ω
      · simp only [hs, ↓reduceIte]
    rw [← heq]; exact isStronglyPredictable_ite_mem_Ioc (t₀ := t₀) (T := T)
      ((hU_ext.continuous.measurable.comp hpath_pred.measurable).stronglyMeasurable)
  have hdiff_pred : IsStronglyPredictable ℱ
      (fun s ω ↦ if s ∈ Ioc t₀ T then σ (s : ℝ) * deriv (fun y ↦ u s y ω) z else 0) := by
    have hcomp : IsStronglyPredictable ℱ (fun s ω ↦
        σ₁ (s : ℝ) * deriv (U_ext (s : ℝ)) (if s ∈ Ioc t₀ T then X_sde z s ω else 0)) :=
      (((hσ₁.comp NNReal.continuous_coe).measurable.comp
        ℱ.measurable_fst_predictable).stronglyMeasurable).mul
        ((hUx_cd.continuous.measurable.comp hpath_pred.measurable).stronglyMeasurable)
    have heq : (fun s ω ↦ if s ∈ Ioc t₀ T then
          σ₁ (s : ℝ) * deriv (U_ext (s : ℝ)) (if s ∈ Ioc t₀ T then X_sde z s ω else 0) else 0) =
        fun s ω ↦ if s ∈ Ioc t₀ T then σ (s : ℝ) * deriv (fun y ↦ u s y ω) z else 0 := by
      ext s ω; by_cases hs : s ∈ Ioc t₀ T
      · simp only [hs, ↓reduceIte]
        rw [hσ_eq s hs, hderiv_eq_on (Ioc_subset_Icc_self hs) ω, deriv_comp_linearAdditiveSDE]
      · simp only [hs, ↓reduceIte]
    rw [← heq]; exact isStronglyPredictable_ite_mem_Ioc (t₀ := t₀) (T := T) hcomp
  have hdiff_loc : LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ if s ∈ Ioc t₀ T then σ (s : ℝ) * deriv (fun y ↦ u s y ω) z else 0) := by
    refine ⟨hdiff_pred, ?_⟩
    filter_upwards [hX_cont] with ω hcX S
    rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
    have : IsFiniteMeasure (nnvolume.restrict (Ioc 0 S)) := ⟨by simp [nnvolume_Ioc]⟩
    let g (s : ℝ≥0) : ℝ := σ₁ (s : ℝ) * deriv (U_ext (s : ℝ)) (X_sde z s ω)
    have hg_c : Continuous g :=
      (hσ₁.comp NNReal.continuous_coe).mul
        (hUx_cd.continuous.comp (NNReal.continuous_coe.prodMk hcX))
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := S)).exists_bound_of_continuousOn
      hg_c.continuousOn
    refine (memLp_const (max M 0)).mono (((hdiff_pred.mono ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right M 0)]
    by_cases hmem : s ∈ Ioc t₀ T
    · simp only [hmem, ↓reduceIte]
      rw [hσ_eq s hmem, hderiv_eq_on (Ioc_subset_Icc_self hmem) ω, deriv_comp_linearAdditiveSDE]
      exact (by simpa [Real.norm_eq_abs, g] using hM s ⟨zero_le, hs.2⟩ : |g s| ≤ M).trans
        (le_max_left M 0)
    · simp only [hmem, ↓reduceIte, abs_zero]; exact le_max_right M 0
  have hu_init : StronglyMeasurable[ℱ t₀] (fun ω ↦ u t₀ z ω) := by
    rw [show (fun ω ↦ u t₀ z ω) = fun _ ↦ U (t₀ : ℝ) z from
      funext fun ω ↦ by simp [u, X_sde, linearAdditiveSDE_self]]
    exact stronglyMeasurable_const
  refine ⟨hu_init, hu_pred, hX_cont.mono fun ω hcX ↦ ?_, hdiff_loc⟩
  exact ((hU_ext.continuous.comp (NNReal.continuous_coe.prodMk hcX)).continuousOn).congr
    fun t ht' ↦ (hu_eq_on ht' z ω).symm

private lemma advectionSPDEOn_coord_of_ref (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {t₀ T : ℝ≥0} (ht : t₀ ≤ T)
    {δ μ β α γ σ : ℝ → ℝ} {u : ℝ≥0 → ℝ → Ω → ℝ} {z : ℝ}
    (hreg : StronglyMeasurable[ℱ t₀] (fun ω ↦ u t₀ z ω) ∧
      IsStronglyPredictable ℱ (fun s ω ↦ if s ∈ Ioc t₀ T then u s z ω else 0) ∧
      (∀ᵐ ω ∂P, ContinuousOn (fun t : ℝ≥0 ↦ u t z ω) (Icc t₀ T)) ∧
      LocallyBrownianIntegrable ℱ P
        (fun s ω ↦ if s ∈ Ioc t₀ T then σ (s : ℝ) * deriv (fun y ↦ u s y ω) z else 0))
    {u_ref μ_ref σ_ref : ℝ≥0 → Ω → ℝ}
    (hu_eq : ∀ᵐ ω ∂P, ∀ t ∈ Icc t₀ T, u_ref t ω = u t z ω)
    (hint_ref : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ μ_ref s ω) (Ioc t₀ T) nnvolume)
    (hloc_ref : LocallyBrownianIntegrable ℱ P (fun s ω ↦ if s ∈ Ioc t₀ T then σ_ref s ω else 0))
    (heq_ref : ∀ᵐ ω ∂P, ∀ t ∈ Icc t₀ T, u_ref t ω - u_ref t₀ ω =
      (∫ s in (t₀ : ℝ)..(t : ℝ), μ_ref s.toNNReal ω) +
        hW.localItoIntegral (fun s ω' ↦ if s ∈ Ioc t₀ T then σ_ref s ω' else 0) t ω)
    (hdrift_eq : ∀ᵐ ω ∂P, ∀ s ∈ Ioc t₀ T,
      kdvBurgersSpatialOp δ μ β α γ (fun y ↦ u s y ω) (s : ℝ) z = μ_ref s ω)
    (hdiff_eq : ∀ᵐ ω ∂P, ∀ s ∈ Ioc t₀ T, σ (s : ℝ) * deriv (fun y ↦ u s y ω) z = σ_ref s ω) :
    StronglyMeasurable[ℱ t₀] (fun ω ↦ u t₀ z ω) ∧
    IsStronglyPredictable ℱ (fun s ω ↦ if s ∈ Ioc t₀ T then u s z ω else 0) ∧
    (∀ᵐ ω ∂P, ContinuousOn (fun t : ℝ≥0 ↦ u t z ω) (Icc t₀ T)) ∧
    (∀ᵐ ω ∂P, IntegrableOn
      (fun s : ℝ≥0 ↦ kdvBurgersSpatialOp δ μ β α γ (fun y ↦ u s y ω) (s : ℝ) z)
      (Ioc t₀ T) nnvolume) ∧
    LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ if s ∈ Ioc t₀ T then σ (s : ℝ) * deriv (fun y ↦ u s y ω) z else 0) ∧
    ∀ᵐ ω ∂P, ∀ t ∈ Icc t₀ T, u t z ω - u t₀ z ω =
      (∫ s in (t₀ : ℝ)..(t : ℝ),
        kdvBurgersSpatialOp δ μ β α γ (fun y ↦ u s.toNNReal y ω) s z) +
      hW.localItoIntegral
        (fun s ω' ↦ if s ∈ Ioc t₀ T then σ (s : ℝ) * deriv (fun y ↦ u s y ω') z else 0) t ω := by
  obtain ⟨hu_init, hu_pred, hu_cont, hdiff_loc⟩ := hreg
  have hdiff_eq_ae : ∀ᵐ ω ∂P, ∀ s ∈ Ioc t₀ T,
      (if s ∈ Ioc t₀ T then σ (s : ℝ) * deriv (fun y ↦ u s y ω) z else 0) =
        (if s ∈ Ioc t₀ T then σ_ref s ω else 0) :=
    hdiff_eq.mono fun ω hω s hs ↦ by simp only [hs, ↓reduceIte, hω s hs]
  have hloc_eq := localItoIntegral_eq_on_Icc hW hc ht hdiff_loc hloc_ref hdiff_eq_ae
    (fun s hs ω ↦ by simp only [hs, ↓reduceIte]) (fun s hs ω ↦ by simp only [hs, ↓reduceIte])
  have hint_u : ∀ᵐ ω ∂P, IntegrableOn
      (fun s : ℝ≥0 ↦ kdvBurgersSpatialOp δ μ β α γ (fun y ↦ u s y ω) (s : ℝ) z)
      (Ioc t₀ T) nnvolume := by
    filter_upwards [hint_ref, hdrift_eq] with ω hi heq_ω
    exact hi.congr_fun (fun s hs ↦ (heq_ω s hs).symm) measurableSet_Ioc
  refine ⟨hu_init, hu_pred, hu_cont, hint_u, hdiff_loc, ?_⟩
  filter_upwards [hu_eq, heq_ref, hdrift_eq, hloc_eq] with ω hωu href hdeq hleq t ht'
  rw [← hωu t ht', ← hωu t₀ ⟨le_rfl, ht⟩, href t ht', hleq t ht']
  congr 1
  exact intervalIntegral_congr_Ioc ht' fun s hs ↦ by
    simp only [Real.toNNReal_coe]; exact (hdeq s hs).symm

/-- Exact advection-noise KdV–Burgers integral SPDE solution on `[t₀, T]` (`t₀ ≤ T`) under
`ContinuousOn` hypotheses on `α` and `σ` (requiring neither `0 < β` nor continuity of
`δ, μ, β, γ`), using clamped `restrictIcc` SDE coefficients on `[t₀, T]`. -/
theorem advectionKdVBurgers_solution_on_Icc (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {t₀ T : ℝ≥0} (ht : t₀ ≤ T)
    {δ μ β α γ σ φ : ℝ → ℝ}
    (hα : ContinuousOn α (Icc (t₀ : ℝ) (T : ℝ)))
    (hσ : ContinuousOn σ (Icc (t₀ : ℝ) (T : ℝ)))
    {U : ℝ → ℝ → ℝ}
    (hU : SolvesDetKdVBurgersOn (t₀ : ℝ) (T : ℝ) δ (fun t ↦ μ t - (1 / 2) * σ t ^ 2) β 0 γ U)
    (hinit : ∀ x : ℝ, U (t₀ : ℝ) x = φ x) :
    let α_ext := restrictIcc (t₀ : ℝ) (T : ℝ) α
    let σ_ext := restrictIcc (t₀ : ℝ) (T : ℝ) σ
    let u : ℝ≥0 → ℝ → Ω → ℝ := fun t z ω ↦
      U (t : ℝ) (linearAdditiveSDE hW (fun s ↦ α_ext (s : ℝ)) (fun s ↦ σ_ext (s : ℝ))
        (fun _ ↦ z) t₀ t ω)
    SolvesAdvectionKdVBurgersSPDEOn ℱ W P t₀ T δ μ β α γ σ u ∧ ∀ z ω, u t₀ z ω = φ z := by
  classical
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let α_ext := restrictIcc (t₀ : ℝ) (T : ℝ) α
  let σ_ext := restrictIcc (t₀ : ℝ) (T : ℝ) σ
  have hα_c : Continuous α_ext := continuous_restrictIcc (NNReal.coe_le_coe.mpr ht) hα
  have hσ_c : Continuous σ_ext := continuous_restrictIcc (NNReal.coe_le_coe.mpr ht) hσ
  let X_sde (z : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
    linearAdditiveSDE hW (fun s ↦ α_ext (s : ℝ)) (fun s ↦ σ_ext (s : ℝ)) (fun _ ↦ z) t₀ t ω
  let u : ℝ≥0 → ℝ → Ω → ℝ := fun t z ω ↦ U (t : ℝ) (X_sde z t ω)
  let α_on : ℝ≥0 → ℝ := fun s ↦ if s ∈ Ioc t₀ T then α (s : ℝ) else 0
  let σ_on : ℝ≥0 → ℝ := fun s ↦ if s ∈ Ioc t₀ T then σ (s : ℝ) else 0
  let ξ_fr (t : ℝ≥0) (ω : Ω) : ℝ :=
    (∫ s in Ioc 0 t, α_on s ∂nnvolume) + hW.itoIntegral (fun s _ ↦ σ_on s) t ω
  have hξ_fr : IsItoProcess ℱ W P ξ_fr (fun t _ ↦ α_on t) (fun t _ ↦ σ_on t) :=
    isItoProcess_congr ((isItoProcess_det_ite_mem_Ioc hW hc ht hα).add
      (isItoProcess_itoIntegral_det hW hc (brownianIntegrable_ite_mem_Ioc ht hσ)))
      rfl (by ext t ω; simp only [Pi.add_apply, Pi.zero_apply, add_zero]; rfl)
      (by ext t ω; simp only [Pi.add_apply, Pi.zero_apply, zero_add]; rfl)
  obtain ⟨U_ext, hU_ext_cd, hU_ext_eq, hU_ext_dt⟩ := hU.exists_contDiff_extension
  let u_fr : ℝ≥0 → ℝ → Ω → ℝ := fun t z ω ↦ U_ext (t : ℝ) (z + ξ_fr t ω)
  have hξ_eq : ∀ᵐ ω ∂P, ∀ t ∈ Icc t₀ T, ∀ z : ℝ, z + ξ_fr t ω = X_sde z t ω := by
    have hσ_c_coe : Continuous (fun s : ℝ≥0 ↦ σ_ext (s : ℝ)) := hσ_c.comp NNReal.continuous_coe
    filter_upwards [itoIntegral_ite_mem_Ioc_indist hW hc ht hσ_c_coe] with ω hω t ht' z
    dsimp only [ξ_fr, X_sde]; rw [linearAdditiveSDE_apply]
    have hσ_on_eq : hW.itoIntegral (fun s _ ↦ σ_on s) t ω =
        hW.itoIntegral (fun s _ ↦ if s ∈ Ioc t₀ T then σ_ext (s : ℝ) else 0) t ω := by
      congr 2; ext s _; by_cases hs : s ∈ Ioc t₀ T
      · simp only [σ_on, hs, ↓reduceIte]
        exact (restrictIcc_eq_self
          ⟨NNReal.coe_le_coe.mpr hs.1.le, NNReal.coe_le_coe.mpr hs.2⟩).symm
      · simp only [σ_on, hs, ↓reduceIte]
    have hint_eq : ∫ s in (t₀ : ℝ)..(t : ℝ), α s =
        ∫ s in (t₀ : ℝ)..(t : ℝ), α_ext (s.toNNReal : ℝ) :=
      intervalIntegral_congr_Ioc ht' fun s hs ↦ by
        simp only [Real.toNNReal_coe, α_ext]
        exact (restrictIcc_eq_self ⟨NNReal.coe_le_coe.mpr hs.1.le, NNReal.coe_le_coe.mpr hs.2⟩).symm
    rw [hσ_on_eq, hω t ht', integral_Ioc_ite_mem_Ioc_eq_real ht' α, hint_eq]; ring
  have hu_eq : ∀ᵐ ω ∂P, ∀ t ∈ Icc t₀ T, ∀ z : ℝ, u_fr t z ω = u t z ω :=
    hξ_eq.mono fun ω hω t ht' z ↦ by
      dsimp only [u_fr, u]
      rw [hω t ht' z, hU_ext_eq (t : ℝ) ⟨NNReal.coe_le_coe.mpr ht'.1, NNReal.coe_le_coe.mpr ht'.2⟩]
  have hsol : SolvesAdvectionKdVBurgersSPDEOn ℱ W P t₀ T δ μ β α γ σ u := by
    rw [solvesAdvectionKdVBurgersSPDEOn_iff]
    refine ⟨hW, hc, .of_forall fun ω t ht' ↦ contDiff_comp_linearAdditiveSDE hW α_ext σ_ext t₀ t
        (hU.contDiff_space ⟨NNReal.coe_le_coe.mpr ht'.1, NNReal.coe_le_coe.mpr ht'.2⟩) ω,
      fun z ↦ ?_⟩
    have hXz : IsItoProcess ℱ W P (fun t ω ↦ z + ξ_fr t ω)
        (fun t _ ↦ α_on t) (fun t _ ↦ σ_on t) :=
      isItoProcess_congr ((IsItoProcess.const hW hc (stronglyMeasurable_const (b := z))).add hξ_fr)
        rfl (by ext t ω; simp) (by ext t ω; simp)
    have hu_fr_ito := isItoProcess_comp_spaceTime hU_ext_cd hXz
    obtain ⟨_, hloc_fr, heq_fr⟩ := isItoProcess_to_interval_eq hu_fr_ito ht
    dsimp only [Function.uncurry] at hloc_fr heq_fr
    refine advectionSPDEOn_coord_of_ref hW hc ht
      (linearAdditiveSDE_comp_regularity hW hc t₀ T hα_c hσ_c
        (fun s hs ↦ (restrictIcc_eq_self
          ⟨NNReal.coe_le_coe.mpr hs.1.le, NNReal.coe_le_coe.mpr hs.2⟩).symm)
        hU_ext_cd hU_ext_eq z)
      (hu_eq.mono fun ω hω t ht' ↦ hω t ht' z)
      (hu_fr_ito.ae_integrableOn_drift.mono fun _ hi ↦
        (hi T).mono_set (Ioc_subset_Ioc_left zero_le))
      hloc_fr heq_fr ?_ ?_
    · filter_upwards [hu_eq, hξ_eq] with ω hωu hωξ s hs
      have hmem : (s : ℝ) ∈ Icc (t₀ : ℝ) (T : ℝ) :=
        ⟨NNReal.coe_le_coe.mpr hs.1.le, NNReal.coe_le_coe.mpr hs.2⟩
      have hsp : (fun y ↦ u s y ω) = fun y ↦ U (s : ℝ) (y + ξ_fr s ω) :=
        funext fun y ↦ by rw [← hωu s (Ioc_subset_Icc_self hs) y]; exact hU_ext_eq _ hmem _
      have hU_slice : U_ext (s : ℝ) = U (s : ℝ) := funext fun y ↦ hU_ext_eq (s : ℝ) hmem y
      dsimp only [Function.uncurry]
      rw [hsp, hU_slice, hU_ext_dt (s : ℝ) hmem (z + ξ_fr s ω),
        kdvBurgersSpatialOp_apply, deriv_shift_add (U (s : ℝ)) (ξ_fr s ω) z,
        deriv2_shift_add (U (s : ℝ)) (ξ_fr s ω) z,
        deriv3_shift_add (U (s : ℝ)) (ξ_fr s ω) z, hU.pde hmem (z + ξ_fr s ω)]
      dsimp only [α_on, σ_on]; simp only [hs, ↓reduceIte, Pi.zero_apply]; ring
    · filter_upwards [hu_eq] with ω hωu s hs
      have hmem : (s : ℝ) ∈ Icc (t₀ : ℝ) (T : ℝ) :=
        ⟨NNReal.coe_le_coe.mpr hs.1.le, NNReal.coe_le_coe.mpr hs.2⟩
      have hsp : (fun y ↦ u s y ω) = fun y ↦ U (s : ℝ) (y + ξ_fr s ω) :=
        funext fun y ↦ by rw [← hωu s (Ioc_subset_Icc_self hs) y]; exact hU_ext_eq _ hmem _
      have hU_slice : U_ext (s : ℝ) = U (s : ℝ) := funext fun y ↦ hU_ext_eq (s : ℝ) hmem y
      simp only [σ_on, hs, ↓reduceIte]
      rw [hsp, hU_slice, deriv_shift_add (U (s : ℝ)) (ξ_fr s ω) z]
  exact ⟨hsol, fun z ω ↦ by simp only [linearAdditiveSDE_self, hinit]⟩

/-- Exact advection-noise KdV–Burgers integral SPDE solution on `[t₀, T]` (`t₀ ≤ T`) using
globally continuous `α, σ` directly inside `linearAdditiveSDE`. -/
theorem advectionKdVBurgers_solution_on_Icc_continuous (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {t₀ T : ℝ≥0} (ht : t₀ ≤ T)
    {δ μ β α γ σ φ : ℝ → ℝ}
    (hα : Continuous α) (hσ : Continuous σ)
    {U : ℝ → ℝ → ℝ}
    (hU : SolvesDetKdVBurgersOn (t₀ : ℝ) (T : ℝ) δ (fun t ↦ μ t - (1 / 2) * σ t ^ 2) β 0 γ U)
    (hinit : ∀ x : ℝ, U (t₀ : ℝ) x = φ x) :
    let u : ℝ≥0 → ℝ → Ω → ℝ := fun t z ω ↦
      U (t : ℝ) (linearAdditiveSDE hW (fun s ↦ α (s : ℝ)) (fun s ↦ σ (s : ℝ))
        (fun _ ↦ z) t₀ t ω)
    SolvesAdvectionKdVBurgersSPDEOn ℱ W P t₀ T δ μ β α γ σ u ∧ ∀ z ω, u t₀ z ω = φ z := by
  classical
  let α_ext := restrictIcc (t₀ : ℝ) (T : ℝ) α
  let σ_ext := restrictIcc (t₀ : ℝ) (T : ℝ) σ
  obtain ⟨U_ext, hU_ext_cd, hU_ext_eq, _⟩ := hU.exists_contDiff_extension
  obtain ⟨hsol_ext, _⟩ := advectionKdVBurgers_solution_on_Icc hW hc ht
    hα.continuousOn hσ.continuousOn hU hinit
  let u_ext : ℝ≥0 → ℝ → Ω → ℝ := fun t z ω ↦
    U (t : ℝ) (linearAdditiveSDE hW (fun s ↦ α_ext (s : ℝ)) (fun s ↦ σ_ext (s : ℝ))
      (fun _ ↦ z) t₀ t ω)
  let u : ℝ≥0 → ℝ → Ω → ℝ := fun t z ω ↦
    U (t : ℝ) (linearAdditiveSDE hW (fun s ↦ α (s : ℝ)) (fun s ↦ σ (s : ℝ))
      (fun _ ↦ z) t₀ t ω)
  have hσ_ext_c : Continuous σ_ext := continuous_restrictIcc (NNReal.coe_le_coe.mpr ht)
    hσ.continuousOn
  have hind_diff : ∀ᵐ ω ∂P, ∀ t ∈ Icc t₀ T,
      deterministicItoIntegral hW (fun s ↦ σ_ext (s : ℝ)) t₀ t ω =
        deterministicItoIntegral hW (fun s ↦ σ (s : ℝ)) t₀ t ω := by
    have hσ_ext_coe : Continuous (fun s : ℝ≥0 ↦ σ_ext (s : ℝ)) :=
      hσ_ext_c.comp NNReal.continuous_coe
    have hσ_coe : Continuous (fun s : ℝ≥0 ↦ σ (s : ℝ)) := hσ.comp NNReal.continuous_coe
    filter_upwards [itoIntegral_ite_mem_Ioc_indist hW hc ht hσ_ext_coe,
      itoIntegral_ite_mem_Ioc_indist hW hc ht hσ_coe] with ω hω1 hω2 t ht'
    have heq_on : (fun s (_ : Ω) ↦ if s ∈ Ioc t₀ T then σ_ext (s : ℝ) else 0) =
        fun s _ ↦ if s ∈ Ioc t₀ T then σ (s : ℝ) else 0 := by
      ext s _; by_cases hs : s ∈ Ioc t₀ T
      · simp only [hs, ↓reduceIte]
        exact restrictIcc_eq_self ⟨NNReal.coe_le_coe.mpr hs.1.le, NNReal.coe_le_coe.mpr hs.2⟩
      · simp only [hs, ↓reduceIte]
    rw [← hω1 t ht', ← hω2 t ht', heq_on]
  have hu_eq : ∀ᵐ ω ∂P, ∀ t ∈ Icc t₀ T, ∀ z : ℝ, u_ext t z ω = u t z ω := by
    filter_upwards [hind_diff] with ω hω t ht' z
    dsimp only [u_ext, u]; rw [linearAdditiveSDE_apply, linearAdditiveSDE_apply]
    have hint_eq : (∫ s in (t₀ : ℝ)..(t : ℝ), α_ext (s.toNNReal : ℝ)) =
        ∫ s in (t₀ : ℝ)..(t : ℝ), α (s.toNNReal : ℝ) :=
      intervalIntegral_congr_Ioc ht' fun s hs ↦ by
        simp only [Real.toNNReal_coe]
        exact restrictIcc_eq_self ⟨NNReal.coe_le_coe.mpr hs.1.le, NNReal.coe_le_coe.mpr hs.2⟩
    rw [hint_eq, hω t ht']
  have hsol : SolvesAdvectionKdVBurgersSPDEOn ℱ W P t₀ T δ μ β α γ σ u := by
    rw [solvesAdvectionKdVBurgersSPDEOn_iff] at hsol_ext ⊢
    obtain ⟨hW', hc', _, hz_ext⟩ := hsol_ext
    refine ⟨hW', hc', .of_forall fun ω t ht' ↦ contDiff_comp_linearAdditiveSDE hW α σ t₀ t
        (hU.contDiff_space ⟨NNReal.coe_le_coe.mpr ht'.1, NNReal.coe_le_coe.mpr ht'.2⟩) ω,
      fun z ↦ ?_⟩
    obtain ⟨_, _, _, hint_ext, hloc_ext, heq_ext⟩ := hz_ext z
    refine advectionSPDEOn_coord_of_ref hW' hc' ht
      (linearAdditiveSDE_comp_regularity hW hc t₀ T hα hσ (fun _ _ ↦ rfl)
        hU_ext_cd hU_ext_eq z)
      (hu_eq.mono fun ω hω t ht' ↦ hω t ht' z) hint_ext hloc_ext
      (heq_ext.mono fun ω hω t ht' ↦ by
        rw [hω t ht']; congr 1
        exact intervalIntegral_congr_Ioc ht' fun s _ ↦ by simp only [Real.toNNReal_coe])
      (hu_eq.mono fun ω hω s hs ↦ by
        rw [show (fun y ↦ u s y ω) = fun y ↦ u_ext s y ω from
          funext fun y ↦ (hω s (Ioc_subset_Icc_self hs) y).symm])
      (hu_eq.mono fun ω hω s hs ↦ by
        rw [show (fun y ↦ u s y ω) = fun y ↦ u_ext s y ω from
          funext fun y ↦ (hω s (Ioc_subset_Icc_self hs) y).symm])
  exact ⟨hsol, fun z ω ↦ by simp only [linearAdditiveSDE_self, hinit]⟩

/-- Initial-time-shift discrepancy on `[t₀, T] = [1, 2]` (`0 < t₀`) with `δ = 0`,
`μ = β = Real.exp` (`0 < β`), `α = γ = σ = 0`, and `U = expBurgersWave`: although
`u(t, z) = U(t, X_t(z))` solves the advection-noise KdV–Burgers SPDE on `[1, 2]`, its left-endpoint
value `u(1, 0) = expBurgersWave 1 0` strictly exceeds `φ(0) := expBurgersWave 0 0`
(`u(1, 0) ≠ φ(0)`), showing why initial data for `t ∈ [t₀, T]` with `X_{t₀} = z` must be
prescribed at `t = t₀` (`U(t₀, x) = φ(x)`), specializing to `t = 0` only when `t₀ = 0`. -/
theorem advectionKdVBurgers_initial_time_shift_discrepancy
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) :
    let u : ℝ≥0 → ℝ → Ω → ℝ := fun t z ω ↦
      expBurgersWave (t : ℝ)
        (linearAdditiveSDE hW (fun _ ↦ (0 : ℝ)) (fun _ ↦ (0 : ℝ)) (fun _ ↦ z) 1 t ω)
    let φ : ℝ → ℝ := expBurgersWave 0
    SolvesAdvectionKdVBurgersSPDEOn ℱ W P 1 2 0 Real.exp Real.exp 0 0 0 u ∧
      (∀ z ω, u 1 z ω = expBurgersWave 1 z) ∧
      expBurgersWave 0 0 < expBurgersWave 1 0 ∧
      ∀ ω, φ 0 < u 1 0 ω ∧ u 1 0 ω ≠ φ 0 := by
  dsimp only
  have hU : SolvesDetKdVBurgersOn ((1 : ℝ≥0) : ℝ) ((2 : ℝ≥0) : ℝ)
      0 (fun t ↦ Real.exp t - (1 / 2) * (fun _ : ℝ ↦ (0 : ℝ)) t ^ 2)
      Real.exp 0 0 expBurgersWave := by
    rw [show (fun t ↦ Real.exp t - (1 / 2) * (fun _ : ℝ ↦ (0 : ℝ)) t ^ 2) = Real.exp from by
      ext t; simp]
    exact expBurgersWave_solvesDetKdVBurgers.solvesDetKdVBurgersOn 1 2
  obtain ⟨hsol, hinit⟩ := advectionKdVBurgers_solution_on_Icc_continuous hW hc
    (by norm_num : (1 : ℝ≥0) ≤ 2)
    (continuous_const : Continuous (fun _ : ℝ ↦ (0 : ℝ)))
    (continuous_const : Continuous (fun _ : ℝ ↦ (0 : ℝ)))
    hU (φ := expBurgersWave 1) (fun x ↦ by simp only [NNReal.coe_one])
  have hlt : expBurgersWave 0 0 < expBurgersWave 1 0 :=
    expBurgersWave_strictMono_time 0 zero_lt_one
  refine ⟨hsol, hinit, hlt, fun ω ↦ ?_⟩
  have h0 := hinit 0 ω; dsimp only at h0
  rw [NNReal.coe_one] at h0 ⊢; rw [h0]
  exact ⟨hlt, hlt.ne'⟩

end AdvectionReduction

end Papers.arxiv_2403_19959

end
end
