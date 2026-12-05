module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koondanibha Mitra, Qiyao Peng, Cordula
   Reisch, "Studying wildfire fronts using advection-diffusion-reaction models",
   arXiv:2401.17468, https://arxiv.org/abs/2401.17468, DOI:
   https://doi.org/10.1007/978-3-031-86169-7_19. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17468.Defs
public import Papers.arxiv_2401_17468.WaveDefs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Section 3 Proofs: Travelling Wave Reduction, Thermal Energy, and First Integral

Formalizes Section 3 of *Studying wildfire fronts using advection-diffusion-reaction models*
(`arXiv:2401.17468`) using standard Lean axioms:

1. Ignition indicator reduction to $\mathbbm{1}(\{\xi \le 0\})$ for $x \ge 0$ (`[0, t]` history)
   and all $x, t \in \mathbb{R}$ (`(-∞, t]` history), a counterexample on $x < 0$ for `[0, t]`,
   pointwise PDE-to-ODE reduction (Equations (7), (9)–(10)), and Equation (8) consistency.
2. Thermal energy $z(\xi) = \frac{1}{c} \int_\xi^\infty U(\tilde{\xi})\,d\tilde{\xi}$, the FTC
   equation $c \frac{dz}{d\xi} = -U$ (Equation (12)), and limits as $\xi \to \pm\infty$.
3. Split-domain conservation of the first integral across $\xi = 0$ (Equation (13)), evaluation
   $D = \frac{c}{\gamma}$, and $z(-\infty) = \frac{1}{\gamma h}(1 - r)$ (Equation (14)).
4. Two-way equivalence between Equations (10), (12) on $\mathbb{R} \setminus \{0\}$ and the
   split-domain dynamical system (Equation (15)), plus continuity of $K(U)U'$ across $\xi = 0$.
-/

public section

namespace Papers.arxiv_2401_17468

open Filter MeasureTheory Set Topology

/-! ### Equations (8)–(11): Ignition indicator reduction and PDE-to-ODE transformation -/

/-- Non-negativity of the wave-frame burning indicator $\mathbbm{1}(\{\xi \le 0\})$. -/
theorem waveBurningIndicator_nonneg (ξ : ℝ) : 0 ≤ waveBurningIndicator ξ := by
  by_cases h : ξ ≤ 0 <;> simp [h, lt_of_not_ge]

/-- Reduction of the `[0, t]` cumulative ignition indicator in Equation (7) to
$\mathbbm{1}(\{\xi \le 0\})$ under the travelling wave ansatz for $x \ge 0$ (`draft.tex:296`). -/
theorem dimensionlessIgnitedSet_indicator_eq_Iic_of_tw {c : ℝ} (hc : 0 < c)
    (U : ℝ → ℝ) (hU_ahead : ∀ ξ > 0, U ξ < 1) (hU0 : U 0 = 1) {x t : ℝ} (hx : 0 ≤ x) :
    (dimensionlessIgnitedSet (twAnsatz c U) t).indicator (fun _ ↦ (1 : ℝ)) x =
      waveBurningIndicator (waveCoord c x t) := by
  by_cases hξ : waveCoord c x t ≤ 0
  · have hmem : x ∈ dimensionlessIgnitedSet (twAnsatz c U) t := by
      rw [mem_dimensionlessIgnitedSet_iff]
      refine ⟨x / c, ⟨div_nonneg hx hc.le, ?_⟩, ?_⟩
      · rw [div_le_iff₀ hc]; rw [waveCoord_def] at hξ; linarith
      · rw [twAnsatz_def, waveCoord_def, mul_div_cancel₀ x hc.ne', sub_self, hU0]
    rw [Set.indicator_of_mem hmem, waveBurningIndicator_of_nonpos hξ]
  · have hξ_pos : 0 < waveCoord c x t := lt_of_not_ge hξ
    have hnotMem : x ∉ dimensionlessIgnitedSet (twAnsatz c U) t := by
      rw [mem_dimensionlessIgnitedSet_iff]
      rintro ⟨τ, ⟨_, hτt⟩, hUτ⟩
      rw [twAnsatz_def, waveCoord_def] at hUτ
      rw [waveCoord_def] at hξ_pos
      have hpos : 0 < x - c * τ := by
        have : c * τ ≤ c * t := mul_le_mul_of_nonneg_left hτt hc.le
        linarith
      exact not_lt_of_ge hUτ (hU_ahead (x - c * τ) hpos)
    rw [Set.indicator_of_notMem hnotMem, waveBurningIndicator_of_pos hξ_pos]

/-- Full-line reduction of the `(-∞, t]` cumulative ignition indicator to
$\mathbbm{1}(\{\xi \le 0\})$ for all $x, t \in \mathbb{R}$ when $c > 0$. -/
theorem fullTimeIgnitedSet_indicator_eq_Iic_of_tw {c : ℝ} (hc : 0 < c)
    (U : ℝ → ℝ) (hU_ahead : ∀ ξ > 0, U ξ < 1) (hU0 : U 0 = 1) (x t : ℝ) :
    (fullTimeIgnitedSet 1 (twAnsatz c U) t).indicator (fun _ ↦ (1 : ℝ)) x =
      waveBurningIndicator (waveCoord c x t) := by
  by_cases hξ : waveCoord c x t ≤ 0
  · have hmem : x ∈ fullTimeIgnitedSet 1 (twAnsatz c U) t := by
      rw [mem_fullTimeIgnitedSet_iff]
      refine ⟨x / c, ?_, ?_⟩
      · rw [div_le_iff₀ hc]; rw [waveCoord_def] at hξ; linarith
      · rw [twAnsatz_def, waveCoord_def, mul_div_cancel₀ x hc.ne', sub_self, hU0]
    rw [Set.indicator_of_mem hmem, waveBurningIndicator_of_nonpos hξ]
  · have hξ_pos : 0 < waveCoord c x t := lt_of_not_ge hξ
    have hnotMem : x ∉ fullTimeIgnitedSet 1 (twAnsatz c U) t := by
      rw [mem_fullTimeIgnitedSet_iff]
      rintro ⟨τ, hτt, hUτ⟩
      rw [twAnsatz_def, waveCoord_def] at hUτ
      rw [waveCoord_def] at hξ_pos
      have hpos : 0 < x - c * τ := by
        have : c * τ ≤ c * t := mul_le_mul_of_nonneg_left hτt hc.le
        linarith
      exact not_lt_of_ge hUτ (hU_ahead (x - c * τ) hpos)
    rw [Set.indicator_of_notMem hnotMem, waveBurningIndicator_of_pos hξ_pos]

/-- Counterexample showing that the `[0, t]` ignition indicator reduction can fail at $x < 0$
when the wave has already passed $x$ before $t = 0$. -/
theorem dimensionlessIgnitedSet_neg_x_counterexample :
    ∃ (c : ℝ) (U : ℝ → ℝ) (x t : ℝ),
      0 < c ∧ 0 ≤ t ∧
      Tendsto U atTop (𝓝 0) ∧ Tendsto U atBot (𝓝 0) ∧
      (∀ ξ > 0, U ξ < 1) ∧ U 0 = 1 ∧
      (dimensionlessIgnitedSet (twAnsatz c U) t).indicator (fun _ ↦ (1 : ℝ)) x ≠
        waveBurningIndicator (waveCoord c x t) := by
  refine ⟨1, fun ξ ↦ Real.exp (-ξ ^ 2), -1, 1, zero_lt_one, zero_le_one, ?_, ?_, ?_, ?_, ?_⟩
  · exact Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop two_ne_zero))
  · have hpos : Tendsto (fun ξ : ℝ ↦ ξ ^ 2) atBot atTop :=
      ((tendsto_pow_atTop two_ne_zero).comp tendsto_neg_atBot_atTop).congr (fun ξ ↦ neg_sq ξ)
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hpos)
  · intro ξ hξ
    rw [Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr (sq_pos_of_pos hξ)
  · simp
  · have hnotMem :
        (-1 : ℝ) ∉ dimensionlessIgnitedSet (twAnsatz 1 fun ξ ↦ Real.exp (-ξ ^ 2)) 1 := by
      rw [mem_dimensionlessIgnitedSet_iff]
      rintro ⟨τ, ⟨hτ0, _⟩, hUτ⟩
      rw [twAnsatz_def, waveCoord_def] at hUτ
      have harg : (-1 - 1 * τ) ^ 2 ≥ 1 := by nlinarith
      have hlt : Real.exp (-(-1 - 1 * τ) ^ 2) < 1 := by rw [Real.exp_lt_one_iff]; linarith
      linarith
    have hcoord : waveCoord 1 (-1) 1 ≤ 0 := by rw [waveCoord_def]; norm_num
    rw [Set.indicator_of_notMem hnotMem, waveBurningIndicator_of_nonpos hcoord]
    norm_num

/-- Pointwise travelling wave PDE-to-ODE equivalence (Equations (7), (9), and (10),
`draft.tex:278–296`): at $(x, t)$ where $V$ and $K(U)U'$ are differentiable at $\xi = x - ct$
and the cumulative ignition indicator equals $\mathbbm{1}(\{\xi \le 0\})$, the 1D dimensionless
ADR-PF PDE holds for the travelling wave ansatz if and only if the transformed ODE (Equation (10))
holds at $\xi$. -/
theorem dimensionlessADRPFPDE_iff_transformedTWODE (w c h γ : ℝ) (K U V : ℝ → ℝ) (x t : ℝ)
    (hU : ∀ ξ, DifferentiableAt ℝ U ξ)
    (hV : DifferentiableAt ℝ V (waveCoord c x t))
    (hflux : DifferentiableAt ℝ (fun η ↦ K (U η) * deriv U η) (waveCoord c x t))
    (hind : (dimensionlessIgnitedSet (twAnsatz c U) t).indicator (fun _ ↦ (1 : ℝ)) x =
      waveBurningIndicator (waveCoord c x t)) :
    DimensionlessADRPFPDE w h γ K (twAnsatz c U) (twAnsatz c V) x t ↔
      TransformedTWODE w c h γ K U V (waveCoord c x t) := by
  have hcoord_t : HasDerivAt (fun s ↦ waveCoord c x s) (-c) t := by
    rw [show (fun s ↦ waveCoord c x s) = fun s ↦ x - c * s from
      funext fun s ↦ waveCoord_def c x s]
    have h1 : HasDerivAt (fun s : ℝ ↦ c * s) (c * 1) t := (hasDerivAt_id t).const_mul c
    have h2 := (hasDerivAt_const t x).sub h1
    convert h2 using 1
    ring
  have hcoord_x : ∀ y, HasDerivAt (fun z ↦ waveCoord c z t) 1 y := fun y ↦ by
    rw [show (fun z ↦ waveCoord c z t) = fun z ↦ z - c * t from
      funext fun z ↦ waveCoord_def c z t]
    simpa using (hasDerivAt_id y).sub_const (c * t)
  have hUt : deriv (fun s ↦ twAnsatz c U x s) t = -c * deriv U (waveCoord c x t) := by
    rw [show (fun s ↦ twAnsatz c U x s) = fun s ↦ U (waveCoord c x s) from
      funext fun s ↦ twAnsatz_def c U x s]
    have hd : HasDerivAt (fun s ↦ U (waveCoord c x s))
        (deriv U (waveCoord c x t) * (-c)) t := by
      simpa [Function.comp_def] using (hU (waveCoord c x t)).hasDerivAt.comp t hcoord_t
    rw [hd.deriv]
    ring
  have hUx : ∀ y, deriv (fun z ↦ twAnsatz c U z t) y = deriv U (waveCoord c y t) := fun y ↦ by
    rw [show (fun z ↦ twAnsatz c U z t) = fun z ↦ U (waveCoord c z t) from
      funext fun z ↦ twAnsatz_def c U z t]
    have hd : HasDerivAt (fun z ↦ U (waveCoord c z t))
        (deriv U (waveCoord c y t) * 1) y := by
      simpa [Function.comp_def] using (hU (waveCoord c y t)).hasDerivAt.comp y (hcoord_x y)
    rw [hd.deriv, mul_one]
  have hDiff : deriv (fun y ↦ K (twAnsatz c U y t) * deriv (fun z ↦ twAnsatz c U z t) y) x =
      deriv (fun η ↦ K (U η) * deriv U η) (waveCoord c x t) := by
    rw [show (fun y ↦ K (twAnsatz c U y t) * deriv (fun z ↦ twAnsatz c U z t) y) =
        fun y ↦ K (U (waveCoord c y t)) * deriv U (waveCoord c y t) from
      funext fun y ↦ by rw [hUx y, twAnsatz_def]]
    have h1 : HasDerivAt (fun y ↦ K (U (waveCoord c y t)) * deriv U (waveCoord c y t))
        (deriv (fun η ↦ K (U η) * deriv U η) (waveCoord c x t) * 1) x := by
      simpa [Function.comp_def] using hflux.hasDerivAt.comp x (hcoord_x x)
    rw [h1.deriv, mul_one]
  have hVt : deriv (fun s ↦ twAnsatz c V x s) t = -c * deriv V (waveCoord c x t) := by
    rw [show (fun s ↦ twAnsatz c V x s) = fun s ↦ V (waveCoord c x s) from
      funext fun s ↦ twAnsatz_def c V x s]
    have hd : HasDerivAt (fun s ↦ V (waveCoord c x s))
        (deriv V (waveCoord c x t) * (-c)) t := by
      simpa [Function.comp_def] using hV.hasDerivAt.comp t hcoord_t
    rw [hd.deriv]
    ring
  rw [dimensionlessADRPFPDE_iff, transformedTWODE_iff, hUt, hUx x, hDiff, hVt, hind,
    twAnsatz_def, twAnsatz_def]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Pointwise travelling wave PDE-to-ODE transformation theorem (Equations (7), (9), and (10),
`draft.tex:278–296`): at $(x, t)$ where $V$ and $K(U)U'$ are differentiable at $\xi = x - ct$,
`TransformedTWODE` and indicator coincidence yield `DimensionlessADRPFPDE`. -/
theorem dimensionlessADRPFPDE_of_transformedTWODE (w c h γ : ℝ) (K U V : ℝ → ℝ) (x t : ℝ)
    (hU : ∀ ξ, DifferentiableAt ℝ U ξ)
    (hV : DifferentiableAt ℝ V (waveCoord c x t))
    (hflux : DifferentiableAt ℝ (fun η ↦ K (U η) * deriv U η) (waveCoord c x t))
    (hind : (dimensionlessIgnitedSet (twAnsatz c U) t).indicator (fun _ ↦ (1 : ℝ)) x =
      waveBurningIndicator (waveCoord c x t))
    (hode : TransformedTWODE w c h γ K U V (waveCoord c x t)) :
    DimensionlessADRPFPDE w h γ K (twAnsatz c U) (twAnsatz c V) x t :=
  (dimensionlessADRPFPDE_iff_transformedTWODE w c h γ K U V x t hU hV hflux hind).mpr hode

/-- Consistency of Equation (11) with the PDE initial conditions (Equation (8b),
`draft.tex:292–295`). -/
theorem transformedTWBoundary_implies_initialConditions (c : ℝ) {U V : ℝ → ℝ}
    (hbc : TransformedTWBoundary U V) :
    (∀ x > 0, twAnsatz c U x 0 < 1 ∧ twAnsatz c V x 0 = 1) ∧
    twAnsatz c U 0 0 = 1 := by
  rw [transformedTWBoundary_iff] at hbc
  rcases hbc with ⟨_, _, _, _, hahead, h0⟩
  exact ⟨fun x hx ↦ by simpa using hahead x hx, by simpa using h0⟩

/-- A differentiable profile $(U, V)$ satisfying Equation (11) yields a travelling wave ansatz
satisfying all initial and asymptotic boundary conditions (Equations (8a)–(8b)). -/
theorem transformedTWBoundary_implies_PDEInitialBoundaryConditions (c : ℝ) {U V : ℝ → ℝ}
    (hU : Differentiable ℝ U) (hbc : TransformedTWBoundary U V) :
    PDEInitialBoundaryConditions (twAnsatz c U) (twAnsatz c V) := by
  have hinit := transformedTWBoundary_implies_initialConditions c hbc
  rw [transformedTWBoundary_iff] at hbc
  rcases hbc with ⟨hU_top, hU_bot, hdU_top, hdU_bot, _, _⟩
  rw [pdeInitialBoundaryConditions_iff]
  refine ⟨fun t _ ↦ ?_, hinit⟩
  have hshift_top : Tendsto (fun x ↦ waveCoord c x t) atTop atTop := by
    rw [show (fun x ↦ waveCoord c x t) = fun x ↦ x + (-(c * t)) from
      funext fun x ↦ by rw [waveCoord_def]; ring]
    exact tendsto_atTop_add_const_right atTop (-(c * t)) tendsto_id
  have hshift_bot : Tendsto (fun x ↦ waveCoord c x t) atBot atBot := by
    rw [show (fun x ↦ waveCoord c x t) = fun x ↦ x + (-(c * t)) from
      funext fun x ↦ by rw [waveCoord_def]; ring]
    exact tendsto_atBot_add_const_right atBot (-(c * t)) tendsto_id
  have hderiv : ∀ x, deriv (fun y ↦ twAnsatz c U y t) x = deriv U (waveCoord c x t) := by
    intro x
    rw [show (fun y ↦ twAnsatz c U y t) = U ∘ fun y ↦ id y - c * t from
      funext fun y ↦ by rw [twAnsatz_def, waveCoord_def]; rfl]
    have hd := (hU (x - c * t)).hasDerivAt.comp x ((hasDerivAt_id x).sub_const (c * t))
    rw [hd.deriv, mul_one, waveCoord_def]
  have hdU_fun : (fun x ↦ deriv (fun y ↦ twAnsatz c U y t) x) =
      fun x ↦ deriv U (waveCoord c x t) := funext hderiv
  have hU_fun : (fun x ↦ twAnsatz c U x t) = fun x ↦ U (waveCoord c x t) :=
    funext fun x ↦ twAnsatz_def c U x t
  rw [hdU_fun, hU_fun]
  exact ⟨hU_top.comp hshift_top, hU_bot.comp hshift_bot,
    hdU_top.comp hshift_top, hdU_bot.comp hshift_bot⟩

/-! ### Equation (12): Total thermal energy and Fundamental Theorem of Calculus -/

/-- Fundamental Theorem of Calculus derivative for the integral representation of $z(\xi)$
(Equation (12), `draft.tex:300`). -/
theorem hasDerivAt_thermalEnergy_from_integral {c : ℝ} (z₀ : ℝ) (U : ℝ → ℝ)
    (hU : Continuous U) (ξ : ℝ) :
    HasDerivAt (fun η ↦ z₀ - c⁻¹ * ∫ x in (0 : ℝ)..η, U x) (-c⁻¹ * U ξ) ξ := by
  have hint : HasDerivAt (fun η ↦ ∫ x in (0 : ℝ)..η, U x) (U ξ) ξ :=
    intervalIntegral.integral_hasDerivAt_right
      (hU.intervalIntegrable 0 ξ) (hU.stronglyMeasurableAtFilter volume (𝓝 ξ)) hU.continuousAt
  convert (hasDerivAt_const ξ z₀).sub (hint.const_mul c⁻¹) using 1
  ring

/-- Differential equation $c z'(\xi) = -U(\xi)$ from the interval integral representation
(Equation (12), `draft.tex:300`). -/
theorem thermalEnergyRelation_of_integral {c : ℝ} (hc : c ≠ 0) (z₀ : ℝ) (U : ℝ → ℝ)
    (hU : Continuous U) (ξ : ℝ) :
    ThermalEnergyRelation c U (fun η ↦ z₀ - c⁻¹ * ∫ x in (0 : ℝ)..η, U x) ξ := by
  rw [thermalEnergyRelation_iff, (hasDerivAt_thermalEnergy_from_integral z₀ U hU ξ).deriv]
  field_simp [hc]

/-- Splitting identity $z(\xi) = z(0) - c^{-1} \int_0^\xi U(\tilde{\xi})\,d\tilde{\xi}$
for the improper thermal energy integral (Equation (12), `draft.tex:300`). -/
theorem thermalEnergy_eq_sub_intervalIntegral (c : ℝ) {U : ℝ → ℝ}
    (hint : ∀ ξ, IntegrableOn U (Ici ξ)) (ξ : ℝ) :
    thermalEnergy c U ξ = thermalEnergy c U 0 - c⁻¹ * ∫ x in (0 : ℝ)..ξ, U x := by
  rw [thermalEnergy_def, thermalEnergy_def,
    ← intervalIntegral.integral_Ici_sub_Ici' (hint 0) (hint ξ)]
  ring

/-- Derivative of $z(\xi) = \frac{1}{c} \int_\xi^\infty U(\tilde{\xi})\,d\tilde{\xi}$
(Equation (12), `draft.tex:300`). -/
theorem hasDerivAt_thermalEnergy (c : ℝ) {U : ℝ → ℝ}
    (hU : Continuous U) (hint : ∀ ξ, IntegrableOn U (Ici ξ)) (ξ : ℝ) :
    HasDerivAt (thermalEnergy c U) (-c⁻¹ * U ξ) ξ := by
  rw [show thermalEnergy c U = fun η ↦ thermalEnergy c U 0 - c⁻¹ * ∫ x in (0 : ℝ)..η, U x from
    funext fun η ↦ thermalEnergy_eq_sub_intervalIntegral c hint η]
  exact hasDerivAt_thermalEnergy_from_integral (thermalEnergy c U 0) U hU ξ

/-- Equation (12) (`draft.tex:300`): $z(\xi) = \frac{1}{c} \int_\xi^\infty U$ satisfies
$c \frac{dz}{d\xi}(\xi) = -U(\xi)$. -/
theorem thermalEnergyRelation_thermalEnergy {c : ℝ} (hc : c ≠ 0) {U : ℝ → ℝ}
    (hU : Continuous U) (hint : ∀ ξ, IntegrableOn U (Ici ξ)) (ξ : ℝ) :
    ThermalEnergyRelation c U (thermalEnergy c U) ξ := by
  rw [thermalEnergyRelation_iff, (hasDerivAt_thermalEnergy c hU hint ξ).deriv]
  field_simp [hc]

/-- Upstream asymptotic vanishing of the thermal energy $z(\xi) \to 0$ as $\xi \to +\infty$
when $U$ is integrable on $[0, \infty)$ (Equations (12) and (16)). -/
theorem tendsto_thermalEnergy_atTop (c : ℝ) {U : ℝ → ℝ}
    (hint : IntegrableOn U (Ici (0 : ℝ))) :
    Tendsto (thermalEnergy c U) atTop (𝓝 0) := by
  have hsub : ∀ᶠ ξ in atTop,
      (∫ η in Ici (0 : ℝ), U η) - ∫ η in Ico 0 ξ, U η = ∫ η in Ici ξ, U η := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with ξ hξ
    rw [← intervalIntegral.integral_Ici_sub_Ici hint hξ]
    ring
  have hIco : Tendsto (fun ξ ↦ ∫ η in Ico 0 ξ, U η) atTop (𝓝 (∫ η in Ici (0 : ℝ), U η)) :=
    MeasureTheory.tendsto_integral_Ico_integral_Ici 0 hint tendsto_id
  have hint_zero : Tendsto (fun ξ ↦ ∫ η in Ici ξ, U η) atTop (𝓝 0) := by
    rw [← sub_self (∫ η in Ici (0 : ℝ), U η)]
    exact Tendsto.congr' hsub
      ((tendsto_const_nhds (x := ∫ η in Ici (0 : ℝ), U η)).sub hIco)
  rw [show thermalEnergy c U = fun ξ ↦ c⁻¹ * ∫ η in Ici ξ, U η from
    funext fun ξ ↦ thermalEnergy_def c U ξ]
  simpa using hint_zero.const_mul c⁻¹

/-- Downstream limit $z(\xi) \to \frac{1}{c} \int_{\mathbb{R}} U(\tilde{\xi})\,d\tilde{\xi}$
as $\xi \to -\infty$ when $U \in L^1(\mathbb{R})$. -/
theorem tendsto_thermalEnergy_atBot (c : ℝ) {U : ℝ → ℝ} (hint : Integrable U) :
    Tendsto (thermalEnergy c U) atBot (𝓝 (c⁻¹ * ∫ η, U η)) := by
  have hsplit : ∀ ξ : ℝ, ∫ η in Ici ξ, U η = (∫ η, U η) - ∫ η in Iio ξ, U η := fun ξ ↦ by
    have hadd := integral_add_compl (measurableSet_Ici (a := ξ)) hint
    rw [compl_Ici] at hadd
    exact eq_sub_of_add_eq hadd
  have hIio : Tendsto (fun ξ ↦ ∫ η in Iio ξ, U η) atBot (𝓝 0) :=
    MeasureTheory.tendsto_integral_Iio_zero (a := id) tendsto_id
  have hint_bot : Tendsto (fun ξ ↦ ∫ η in Ici ξ, U η) atBot (𝓝 (∫ η, U η)) := by
    rw [funext hsplit]
    simpa using (tendsto_const_nhds (x := ∫ η, U η)).sub hIio
  rw [show thermalEnergy c U = fun ξ ↦ c⁻¹ * ∫ η in Ici ξ, U η from
    funext fun ξ ↦ thermalEnergy_def c U ξ]
  exact hint_bot.const_mul c⁻¹

/-! ### Equations (13)–(14): First integral conservation across $\xi = 0$ and asymptotic limits -/

/-- Pointwise conservation of the first integral (Equation (13), `draft.tex:302–305`):
where Equations (10) and (12) hold with $\gamma \ne 0$, the derivative of `firstIntegral`
vanishes. -/
theorem hasDerivAt_firstIntegral_zero (w c h γ : ℝ) (hγ : γ ≠ 0) (K U V z : ℝ → ℝ) (ξ : ℝ)
    (hU : DifferentiableAt ℝ U ξ)
    (hV : DifferentiableAt ℝ V ξ)
    (hz : DifferentiableAt ℝ z ξ)
    (hflux : DifferentiableAt ℝ (fun η ↦ K (U η) * deriv U η) ξ)
    (hode : TransformedTWODE w c h γ K U V ξ)
    (hz_rel : ThermalEnergyRelation c U z ξ) :
    HasDerivAt (firstIntegral w c h γ K U V z) 0 ξ := by
  rw [show firstIntegral w c h γ K U V z =
      fun η ↦ K (U η) * deriv U η + (c - w) * U η + c * h * z η + c / γ * V η from
    funext fun η ↦ firstIntegral_def w c h γ K U V z η]
  have hsum := (((hflux.hasDerivAt).add (hU.hasDerivAt.const_mul (c - w))).add
    (hz.hasDerivAt.const_mul (c * h))).add (hV.hasDerivAt.const_mul (c / γ))
  convert hsum using 1
  rw [transformedTWODE_iff] at hode
  rcases hode with ⟨hode1, hode2⟩
  rw [thermalEnergyRelation_iff] at hz_rel
  have hv_term : c / γ * deriv V ξ = U ξ * V ξ * waveBurningIndicator ξ := by
    calc c / γ * deriv V ξ = γ⁻¹ * (c * deriv V ξ) := by ring
      _ = γ⁻¹ * (γ * U ξ * V ξ * waveBurningIndicator ξ) := by rw [hode2]
      _ = U ξ * V ξ * waveBurningIndicator ξ := by field_simp [hγ]
  have hz_term : c * h * deriv z ξ = -h * U ξ := by
    calc c * h * deriv z ξ = h * (c * deriv z ξ) := by ring
      _ = h * (-U ξ) := by rw [hz_rel]
      _ = -h * U ξ := by ring
  linarith

/-- Continuity of `firstIntegral` given continuity of $U, V, z$ and $K(U)U'$. -/
theorem continuous_firstIntegral (w c h γ : ℝ) (K U V z : ℝ → ℝ)
    (hU : Continuous U) (hV : Continuous V) (hz : Continuous z)
    (hflux : Continuous (fun η ↦ K (U η) * deriv U η)) :
    Continuous (firstIntegral w c h γ K U V z) := by
  rw [show firstIntegral w c h γ K U V z =
      fun η ↦ K (U η) * deriv U η + (c - w) * U η + c * h * z η + c / γ * V η from
    funext fun η ↦ firstIntegral_def w c h γ K U V z η]
  exact ((hflux.add (continuous_const.mul hU)).add
    (continuous_const.mul hz)).add (continuous_const.mul hV)

/-- Split-domain global conservation of the first integral (Equation (13), `draft.tex:303–305`):
if `firstIntegral` is continuous across $\xi = 0$ and Equations (10) and (12) hold on
$\mathbb{R} \setminus \{0\}$ with $\gamma \ne 0$, then `firstIntegral` is constant on
$\mathbb{R}$. -/
theorem firstIntegral_eq_const (w c h γ : ℝ) (hγ : γ ≠ 0) (K U V z : ℝ → ℝ)
    (hcont : Continuous (firstIntegral w c h γ K U V z))
    (hU : ∀ ξ ≠ 0, DifferentiableAt ℝ U ξ)
    (hV : ∀ ξ ≠ 0, DifferentiableAt ℝ V ξ)
    (hz : ∀ ξ ≠ 0, DifferentiableAt ℝ z ξ)
    (hflux : ∀ ξ ≠ 0, DifferentiableAt ℝ (fun η ↦ K (U η) * deriv U η) ξ)
    (hode : ∀ ξ ≠ 0, TransformedTWODE w c h γ K U V ξ)
    (hz_rel : ∀ ξ ≠ 0, ThermalEnergyRelation c U z ξ) :
    ∃ D : ℝ, ∀ ξ : ℝ, firstIntegral w c h γ K U V z ξ = D := by
  let F := firstIntegral w c h γ K U V z
  have hderiv : ∀ ξ ≠ 0, HasDerivAt F 0 ξ := fun ξ hξ ↦
    hasDerivAt_firstIntegral_zero w c h γ hγ K U V z ξ
      (hU ξ hξ) (hV ξ hξ) (hz ξ hξ) (hflux ξ hξ) (hode ξ hξ) (hz_rel ξ hξ)
  have hpos_const : ∀ ξ > 0, F ξ = F 1 := fun ξ hξ ↦
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun η hη ↦ (hderiv η hη.ne').differentiableAt.differentiableWithinAt)
      (fun η hη ↦ (hderiv η hη.ne').deriv) hξ zero_lt_one
  have hneg_const : ∀ ξ < 0, F ξ = F (-1) := fun ξ hξ ↦
    isOpen_Iio.is_const_of_deriv_eq_zero isPreconnected_Iio
      (fun η hη ↦ (hderiv η hη.ne).differentiableAt.differentiableWithinAt)
      (fun η hη ↦ (hderiv η hη.ne).deriv) hξ (by norm_num)
  have hF1 : F 1 = F 0 := tendsto_nhds_unique
    (tendsto_const_nhds.congr'
      (eventually_nhdsWithin_of_forall (s := Ioi (0 : ℝ)) fun η hη ↦ (hpos_const η hη).symm))
    (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hFm1 : F (-1) = F 0 := tendsto_nhds_unique
    (tendsto_const_nhds.congr'
      (eventually_nhdsWithin_of_forall (s := Iio (0 : ℝ)) fun η hη ↦ (hneg_const η hη).symm))
    (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  refine ⟨F 0, fun ξ ↦ ?_⟩
  rcases lt_trichotomy ξ 0 with hlt | rfl | hgt
  · exact (hneg_const ξ hlt).trans hFm1
  · rfl
  · exact (hpos_const ξ hgt).trans hF1

/-- Passing to the limit $\xi \to +\infty$ in Equation (13) yields $D = \frac{c}{\gamma}$
(`draft.tex:306–310`). -/
theorem firstIntegral_const_eq_div {w c h γ D : ℝ} {K U V z : ℝ → ℝ}
    (hconst : ∀ ξ, firstIntegral w c h γ K U V z ξ = D)
    (hU_top : Tendsto U atTop (𝓝 0))
    (hflux_top : Tendsto (fun ξ ↦ K (U ξ) * deriv U ξ) atTop (𝓝 0))
    (hV_top : Tendsto V atTop (𝓝 1))
    (hz_top : Tendsto z atTop (𝓝 0)) :
    D = c / γ := by
  have htend : Tendsto (firstIntegral w c h γ K U V z) atTop
      (𝓝 (0 + (c - w) * 0 + c * h * 0 + c / γ * 1)) := by
    rw [show firstIntegral w c h γ K U V z =
        fun η ↦ K (U η) * deriv U η + (c - w) * U η + c * h * z η + c / γ * V η from
      funext fun η ↦ firstIntegral_def w c h γ K U V z η]
    exact ((hflux_top.add (hU_top.const_mul (c - w))).add
      (hz_top.const_mul (c * h))).add (hV_top.const_mul (c / γ))
  have hconst_tend : Tendsto (firstIntegral w c h γ K U V z) atTop (𝓝 D) :=
    tendsto_const_nhds.congr fun ξ ↦ (hconst ξ).symm
  linarith [tendsto_nhds_unique hconst_tend htend]

/-- Equation (14) (`draft.tex:306–310`): from `firstIntegral = c / γ` and downstream limits
$U(-\infty) = 0$, $(K(U)U')(-\infty) = 0$, $V(-\infty) = r$, it follows that
$z(\xi) \to \frac{1}{\gamma h}(1 - r)$ as $\xi \to -\infty$. -/
theorem thermalEnergy_limit_atBot {w c h γ r : ℝ} {K U V z : ℝ → ℝ}
    (hc : c ≠ 0) (hh : h ≠ 0) (hγ : γ ≠ 0)
    (hconst : ∀ ξ, firstIntegral w c h γ K U V z ξ = c / γ)
    (hU_bot : Tendsto U atBot (𝓝 0))
    (hflux_bot : Tendsto (fun ξ ↦ K (U ξ) * deriv U ξ) atBot (𝓝 0))
    (hV_bot : Tendsto V atBot (𝓝 r)) :
    Tendsto z atBot (𝓝 (1 / (γ * h) * (1 - r))) := by
  have hz_expr : z = fun ξ ↦ (c * h)⁻¹ *
      (c / γ - (K (U ξ) * deriv U ξ + (c - w) * U ξ + c / γ * V ξ)) := by
    ext ξ
    have hxi := hconst ξ
    rw [firstIntegral_def] at hxi
    have hch : c * h * z ξ =
        c / γ - (K (U ξ) * deriv U ξ + (c - w) * U ξ + c / γ * V ξ) := by linarith
    calc z ξ = (c * h)⁻¹ * (c * h * z ξ) := by field_simp [hc, hh]
      _ = _ := by rw [hch]
  have hlim : (c * h)⁻¹ * (c / γ - (0 + (c - w) * 0 + c / γ * r)) =
      1 / (γ * h) * (1 - r) := by field_simp [hc, hh, hγ]; ring
  rw [hz_expr, ← hlim]
  exact ((tendsto_const_nhds (x := c / γ)).sub
    ((hflux_bot.add (hU_bot.const_mul (c - w))).add
      (hV_bot.const_mul (c / γ)))).const_mul (c * h)⁻¹

/-- Uniqueness form of Equation (14): if additionally $z(\xi) \to z_{-\infty}$ as
$\xi \to -\infty$, then $z_{-\infty} = \frac{1}{\gamma h}(1 - r)$. -/
theorem thermalEnergy_limit_atBot_eq {w c h γ r z_bot : ℝ} {K U V z : ℝ → ℝ}
    (hc : c ≠ 0) (hh : h ≠ 0) (hγ : γ ≠ 0)
    (hconst : ∀ ξ, firstIntegral w c h γ K U V z ξ = c / γ)
    (hU_bot : Tendsto U atBot (𝓝 0))
    (hflux_bot : Tendsto (fun ξ ↦ K (U ξ) * deriv U ξ) atBot (𝓝 0))
    (hV_bot : Tendsto V atBot (𝓝 r))
    (hz_bot : Tendsto z atBot (𝓝 z_bot)) :
    z_bot = 1 / (γ * h) * (1 - r) :=
  tendsto_nhds_unique hz_bot (thermalEnergy_limit_atBot hc hh hγ hconst hU_bot hflux_bot hV_bot)

/-! ### Equation (15): Three-component ODE equivalence and flux continuity -/

/-- Derivation of System (15) from the first integral with $D = c/\gamma$, the biomass
equation (10b), and the thermal energy equation (12) (`draft.tex:310–320`). -/
theorem travellingWaveODESystem_of_firstIntegral (w c h γ : ℝ) (K U V z : ℝ → ℝ) (ξ : ℝ)
    (hfirst : firstIntegral w c h γ K U V z ξ = c / γ)
    (hv : c * deriv V ξ = γ * U ξ * V ξ * waveBurningIndicator ξ)
    (hz : ThermalEnergyRelation c U z ξ) :
    TravellingWaveODESystem w c h γ K U V z ξ := by
  rw [travellingWaveODESystem_iff]
  rw [firstIntegral_def] at hfirst
  rw [thermalEnergyRelation_iff] at hz
  exact ⟨by linarith, hv, hz⟩

/-- Any state satisfying System (15) at $\xi$ satisfies `firstIntegral ... ξ = c / γ`. -/
theorem firstIntegral_eq_div_of_travellingWaveODESystem {w c h γ : ℝ} {K U V z : ℝ → ℝ} {ξ : ℝ}
    (hsys : TravellingWaveODESystem w c h γ K U V z ξ) :
    firstIntegral w c h γ K U V z ξ = c / γ := by
  rw [travellingWaveODESystem_iff] at hsys
  rcases hsys with ⟨hu, _, _⟩
  rw [firstIntegral_def]
  linarith

/-- Pointwise converse equivalence on $\mathbb{R} \setminus \{0\}$: if $(U, V, z)$ satisfies
System (15) on $\mathbb{R} \setminus \{0\}$ and is differentiable at $\xi \ne 0$ with
$\gamma \ne 0$, then Equation (10) and Equation (12) hold at $\xi$. -/
theorem transformedTWODE_of_travellingWaveODESystem (w c h γ : ℝ) (hγ : γ ≠ 0)
    (K U V z : ℝ → ℝ) {ξ : ℝ} (hξ : ξ ≠ 0)
    (hU : DifferentiableAt ℝ U ξ)
    (hV : DifferentiableAt ℝ V ξ)
    (hz : DifferentiableAt ℝ z ξ)
    (hsys : ∀ η ≠ 0, TravellingWaveODESystem w c h γ K U V z η) :
    TransformedTWODE w c h γ K U V ξ ∧ ThermalEnergyRelation c U z ξ := by
  have hev : (fun η ↦ K (U η) * deriv U η) =ᶠ[𝓝 ξ]
      fun η ↦ (w - c) * U η - c * h * z η + c / γ * (1 - V η) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hξ] with η hη
    exact ((travellingWaveODESystem_iff w c h γ K U V z η).mp (hsys η hη)).1
  have hflux_deriv : HasDerivAt (fun η ↦ K (U η) * deriv U η)
      ((w - c) * deriv U ξ - c * h * deriv z ξ + c / γ * (0 - deriv V ξ)) ξ :=
    (((hU.hasDerivAt.const_mul (w - c)).sub (hz.hasDerivAt.const_mul (c * h))).add
      (((hasDerivAt_const ξ (1 : ℝ)).sub hV.hasDerivAt).const_mul (c / γ))).congr_of_eventuallyEq
      hev
  rcases (travellingWaveODESystem_iff w c h γ K U V z ξ).mp (hsys ξ hξ) with ⟨_, hv, hz_rel⟩
  rw [transformedTWODE_iff, thermalEnergyRelation_iff]
  refine ⟨⟨?_, hv⟩, hz_rel⟩
  rw [hflux_deriv.deriv]
  have hv_term : c / γ * (0 - deriv V ξ) = - (U ξ * V ξ * waveBurningIndicator ξ) := by
    calc c / γ * (0 - deriv V ξ) = - (γ⁻¹ * (c * deriv V ξ)) := by ring
      _ = - (γ⁻¹ * (γ * U ξ * V ξ * waveBurningIndicator ξ)) := by rw [hv]
      _ = - (U ξ * V ξ * waveBurningIndicator ξ) := by field_simp [hγ]
  have hz_term : c * h * deriv z ξ = -h * U ξ := by
    calc c * h * deriv z ξ = h * (c * deriv z ξ) := by ring
      _ = h * (-U ξ) := by rw [hz_rel]
      _ = -h * U ξ := by ring
  linarith

/-- Split-domain equivalence (`draft.tex:311–320`): for any `IsSplitTWODESolution` with
$\gamma \ne 0$, Equation (10) and Equation (12) hold at every $\xi \ne 0$. -/
theorem transformedTWODE_of_travellingWaveODESystem_of_ne (w c h γ : ℝ) (hγ : γ ≠ 0)
    (K U V z : ℝ → ℝ) {ξ : ℝ} (hξ : ξ ≠ 0)
    (hsol : IsSplitTWODESolution w c h γ K U V z) :
    TransformedTWODE w c h γ K U V ξ ∧ ThermalEnergyRelation c U z ξ := by
  rw [isSplitTWODESolution_iff] at hsol
  rcases hsol with ⟨_, _, _, hU, hz, hV, hu_eq, hv_eq, hz_eq⟩
  refine transformedTWODE_of_travellingWaveODESystem w c h γ hγ K U V z hξ
    (hU ξ) (hV ξ hξ) (hz ξ) fun η hη ↦ ?_
  rw [travellingWaveODESystem_iff]
  exact ⟨hu_eq η, hv_eq η hη, hz_eq η⟩

/-- Every `IsSplitTWODESolution` has globally continuous diffusive heat flux
$\xi \mapsto K(U(\xi)) U'(\xi)$ across the ignition front $\xi = 0$. -/
theorem flux_continuous_of_isSplitTWODESolution {w c h γ : ℝ} {K U V z : ℝ → ℝ}
    (hsol : IsSplitTWODESolution w c h γ K U V z) :
    Continuous (fun η ↦ K (U η) * deriv U η) := by
  rw [isSplitTWODESolution_iff] at hsol
  rcases hsol with ⟨hU_cont, hV_cont, hz_cont, _, _, _, hflux_eq, _, _⟩
  rw [funext hflux_eq]
  exact ((continuous_const.mul hU_cont).sub (continuous_const.mul hz_cont)).add
    (continuous_const.mul (continuous_const.sub hV_cont))

/-- For any `IsSplitTWODESolution`, the diffusive flux $\eta \mapsto K(U(\eta)) U'(\eta)$ is
differentiable at every $\xi \ne 0$. -/
theorem flux_differentiableAt_of_isSplitTWODESolution {w c h γ : ℝ} {K U V z : ℝ → ℝ}
    (hsol : IsSplitTWODESolution w c h γ K U V z) {ξ : ℝ} (hξ : ξ ≠ 0) :
    DifferentiableAt ℝ (fun η ↦ K (U η) * deriv U η) ξ := by
  rw [isSplitTWODESolution_iff] at hsol
  rcases hsol with ⟨_, _, _, hU, hz, hV, hflux_eq, _, _⟩
  rw [funext hflux_eq]
  exact (((hU ξ).const_mul (w - c)).sub ((hz ξ).const_mul (c * h))).add
    (((differentiableAt_const (1 : ℝ)).sub (hV ξ hξ)).const_mul (c / γ))

/-- Every `IsSplitTWODESolution` satisfies the 1D dimensionless ADR-PF PDE (Equation (7)) at
all $(x, t)$ with $x \ge 0$ and $x - ct \ne 0$ whenever $c > 0$, $\gamma \ne 0$, $U(0) = 1$,
and $U(\xi) < 1$ for $\xi > 0$. -/
theorem dimensionlessADRPFPDE_of_isSplitTWODESolution {w c h γ : ℝ} (hc : 0 < c) (hγ : γ ≠ 0)
    {K U V z : ℝ → ℝ} (hsol : IsSplitTWODESolution w c h γ K U V z)
    (hU_ahead : ∀ ξ > 0, U ξ < 1) (hU0 : U 0 = 1)
    {x t : ℝ} (hx : 0 ≤ x) (hξ : waveCoord c x t ≠ 0) :
    DimensionlessADRPFPDE w h γ K (twAnsatz c U) (twAnsatz c V) x t := by
  have hind := dimensionlessIgnitedSet_indicator_eq_Iic_of_tw hc U hU_ahead hU0 (t := t) hx
  have hode := (transformedTWODE_of_travellingWaveODESystem_of_ne w c h γ hγ K U V z hξ hsol).1
  have hflux := flux_differentiableAt_of_isSplitTWODESolution hsol hξ
  rw [isSplitTWODESolution_iff] at hsol
  rcases hsol with ⟨_, _, _, hU, _, hV, _, _, _⟩
  exact dimensionlessADRPFPDE_of_transformedTWODE w c h γ K U V x t
    hU (hV _ hξ) hflux hind hode

end Papers.arxiv_2401_17468
