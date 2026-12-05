module

public import Papers.arxiv_2412_16831.Contraction

/-!
# Reaction-Diffusion Pulse Persistence: Fixed-Point Existence and Leading-Order Asymptotics

This module completes the proof of pulse persistence and leading-order asymptotics from Section 2
of Vitali Vougalter, *Persistence of pulses for certain reaction-diffusion equations in dimensions
two and three* (`arXiv:2412.16831`).

Starting from the contraction estimates in `Papers.«arxiv-2412.16831».Contraction` on closed
Sobolev balls `B_ρ ⊂ H²(ℝᵈ)` (`d = 2, 3`), we select threshold parameters `ρ* > 0` and
`ε*(ρ) > 0` ensuring both the self-map bound `selfMapBound ... ≤ ρ` and the contraction factor
bound `contractionCoeff ... ≤ 1 / 2`. Applying the Banach fixed-point theorem
(`ContractingWith.fixedPoint`) on the closed nonempty complete metric subspace `B_ρ` produces a
unique solution `wₚ ∈ B_ρ` of `SolvesPerturbationEq` and hence a stationary solution
`w = w₀ + wₚ` of `SolvesPerturbedStationary`. For `ε > 0`, `wₚ ≠ 0` and `‖w‖_{H²} ≥ ‖w₀‖_{H²} - ρ
> 0`, while at `ε = 0` the unique small solution is `wₚ = 0`. Expanding `wₚ = L₀⁻¹(R(ε, wₚ)) -
ε L₀⁻¹(σ₁ w₀)` yields `‖wₚ‖_{H²} ≤ 2 ε ‖L₀⁻¹(σ₁ w₀)‖_{H²}` and the `O(ε²)` asymptotic bound
`‖wₚ - (-ε • L₀⁻¹(σ₁ w₀))‖_{H²} ≤ C ε²` with a constant `C > 0` independent of `ρ` and `ε`.

## Main declarations

- **Threshold parameter selection**: `Papers.arxiv_2412_16831.exists_threshold_radius_and_eps`.
- **Banach fixed point and uniqueness**: `Papers.arxiv_2412_16831.pertFixedPoint`,
  `Papers.arxiv_2412_16831.pertFixedPoint_mem_sobolevBall`,
  `Papers.arxiv_2412_16831.auxMap_pertFixedPoint`,
  `Papers.arxiv_2412_16831.solvesPerturbationEq_pertFixedPoint`,
  `Papers.arxiv_2412_16831.solvesPerturbedStationary_add_pertFixedPoint`,
  `Papers.arxiv_2412_16831.eq_pertFixedPoint_of_solvesPerturbationEq`,
  `Papers.arxiv_2412_16831.ne_zero_of_solvesPerturbationEq`,
  `Papers.arxiv_2412_16831.pertFixedPoint_ne_zero`,
  `Papers.arxiv_2412_16831.norm_unperturbedPulseH2_add_ge_of_mem_sobolevBall`,
  `Papers.arxiv_2412_16831.add_pertFixedPoint_ne_zero`,
  `Papers.arxiv_2412_16831.pertFixedPoint_zero_eps`.
- **Leading-order asymptotics**: `Papers.arxiv_2412_16831.norm_pertFixedPoint_le_linear_eps`,
  `Papers.arxiv_2412_16831.norm_pertFixedPoint_le_mul_eps`,
  `Papers.arxiv_2412_16831.pertFixedPoint_eq_sub_linearizedOpInv_add`,
  `Papers.arxiv_2412_16831.asymptoticErrorConst`,
  `Papers.arxiv_2412_16831.asymptoticErrorConst_def`,
  `Papers.arxiv_2412_16831.asymptoticErrorConst_pos`,
  `Papers.arxiv_2412_16831.norm_pertFixedPoint_add_eps_leading_le`.
- **Main pulse persistence theorem and companions**: `persistence_of_pulses`,
  `Papers.arxiv_2412_16831.exists_eps_zero_solution`,
  `Papers.arxiv_2412_16831.pertFixedPoint_radius_independent`.

## Source correspondence

Corresponds to Theorem 1.4 (`main.tex:244-255`) and the remainder of Section 2 (`main.tex:329-509`)
of `main.tex` (`arXiv:2412.16831`):
- Eq. `\label{ub5}`, `\label{ub9}`, `\label{ro}` (threshold parameters):
  `Papers.arxiv_2412_16831.exists_threshold_radius_and_eps`.
- Banach contraction fixed point, uniqueness, nontriviality (`\label{0p}`, `\label{pert}`,
  `\label{stp}`, `\label{ro}`, `\label{w}`, lines 430–432):
  `pertFixedPoint`, `pertFixedPoint_mem_sobolevBall`,
  `Papers.arxiv_2412_16831.auxMap_pertFixedPoint`,
  `Papers.arxiv_2412_16831.solvesPerturbationEq_pertFixedPoint`,
  `Papers.arxiv_2412_16831.solvesPerturbedStationary_add_pertFixedPoint`,
  `Papers.arxiv_2412_16831.eq_pertFixedPoint_of_solvesPerturbationEq`,
  `pertFixedPoint_ne_zero`, `add_pertFixedPoint_ne_zero`,
  `Papers.arxiv_2412_16831.pertFixedPoint_zero_eps`.
- Eq. `\label{pert-}`, `\label{l}`, `\label{ln}`, `\label{rub}`, `\label{rub1}`, `\label{rem}`,
  `\label{ass}` (leading-order asymptotics):
  `Papers.arxiv_2412_16831.norm_pertFixedPoint_le_linear_eps`,
  `Papers.arxiv_2412_16831.norm_pertFixedPoint_le_mul_eps`,
  `Papers.arxiv_2412_16831.pertFixedPoint_eq_sub_linearizedOpInv_add`,
  `Papers.arxiv_2412_16831.asymptoticErrorConst`,
  `Papers.arxiv_2412_16831.norm_pertFixedPoint_add_eps_leading_le`.
- Theorem 1.4 (`\label{ass}`, `\label{0p}`, `\label{pert}`, `\label{stp}`):
  `persistence_of_pulses`, `exists_eps_zero_solution`,
  `Papers.arxiv_2412_16831.pertFixedPoint_radius_independent`.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_16831

open Filter MeasureTheory TopologicalSpace
open scoped NNReal Topology

local notation "ℝ^[" d "]" => EuclideanSpace ℝ (Fin d)

/-! ### Threshold Parameter Selection -/

section ThresholdSelection

variable {d : ℕ}

/-- Existence of a threshold radius `ρstar > 0` bounded above by `‖w₀‖_{H²}` and, for every
`0 < ρ < ρstar`, a `ρ`-dependent threshold `εstar > 0` such that for all `0 ≤ ε < εstar` we have
`ε ≤ 1`, `selfMapBound ... ε ρ ≤ ρ`, and `contractionCoeff ... ε ρ ≤ 1 / 2`. -/
theorem exists_threshold_radius_and_eps {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ}
    (hd : d = 2 ∨ d = 3) (hbg : IsBackgroundPotential δ σ₀)
    (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    (hker : LinearMap.ker (linearizedOp hd hbg hw₀).toLinearMap = ⊥)
    {σ₁ : ℝ^[d] → ℝ} (hσ₁ : IsPerturbationPotential σ₁) :
    ∃ ρstar > 0, ρstar ≤ ‖unperturbedPulseH2 hd hbg hw₀‖ ∧
      ∀ ρ, 0 < ρ → ρ < ρstar →
        ∃ εstar > 0, ∀ ε, 0 ≤ ε → ε < εstar →
          ε ≤ 1 ∧
          selfMapBound hd hbg hw₀ hker hσ₁ ε ρ ≤ ρ ∧
          contractionCoeff hd hbg hw₀ hker hσ₁ ε ρ ≤ 1 / 2 := by
  let L : ℝ := ‖linearizedOpInv hd hbg hw₀ hker‖
  let c : ℝ := sobolevConst hd
  let W : ℝ := ‖unperturbedPulseH2 hd hbg hw₀‖
  let S : ℝ := ‖hσ₁.toZeroAtInfty‖
  let A : ℝ := a * c * (1 + 3 * c * W)
  let B : ℝ := a * c ^ 2
  let K : ℝ := L * (2 * A + 3 * B) + 1
  have hL0 : 0 ≤ L := norm_nonneg (linearizedOpInv hd hbg hw₀ hker)
  have hc0 : 0 ≤ c := (sobolevConst_pos hd).le
  have hW_pos : 0 < W := norm_unperturbedPulseH2_pos hd hbg hw₀
  have hW0 : 0 ≤ W := hW_pos.le
  have hS0 : 0 ≤ S := norm_nonneg _
  have ha0 : 0 ≤ a := hw₀.a_pos.le
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hK_pos : 0 < K := by positivity
  let ρstar : ℝ := min 1 (min W (1 / (4 * K)))
  have hρstar_pos : 0 < ρstar := lt_min zero_lt_one (lt_min hW_pos (by positivity))
  have hρstar_le_W : ρstar ≤ W := (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨ρstar, hρstar_pos, hρstar_le_W, fun ρ hρ_pos hρ_lt ↦ ?_⟩
  have hρ_lt_one : ρ < 1 := hρ_lt.trans_le (min_le_left _ _)
  have hρ_lt_K : ρ < 1 / (4 * K) :=
    hρ_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let D : ℝ := L * S * (ρ + W) + L * S + 1
  have hD_pos : 0 < D := by positivity
  let εstar : ℝ := min 1 (ρ / (4 * D))
  have hεstar_pos : 0 < εstar := lt_min zero_lt_one (by positivity)
  refine ⟨εstar, hεstar_pos, fun ε hε0 hε_lt ↦ ?_⟩
  have hε_le_one : ε ≤ 1 := (hε_lt.trans_le (min_le_left _ _)).le
  have hε_le_div : ε ≤ ρ / (4 * D) := (hε_lt.trans_le (min_le_right _ _)).le
  have hεD : ε * D ≤ ρ / 4 := by
    have hmul := (le_div_iff₀ (by positivity : 0 < 4 * D)).mp hε_le_div
    linarith
  have hLS_nonneg : 0 ≤ L * S := mul_nonneg hL0 hS0
  have hLSρW_nonneg : 0 ≤ L * S * (ρ + W) := mul_nonneg hLS_nonneg (by positivity)
  have hε_self : ε * (L * S * (ρ + W)) ≤ ρ / 4 := by
    have hle : L * S * (ρ + W) ≤ D := by linarith
    exact (mul_le_mul_of_nonneg_left hle hε0).trans hεD
  have hε_contr : ε * (L * S) ≤ 1 / 4 := by
    have hle : L * S ≤ D := by linarith
    have h1 : ε * (L * S) ≤ ρ / 4 := (mul_le_mul_of_nonneg_left hle hε0).trans hεD
    linarith
  have hρK : K * ρ ≤ 1 / 4 := by
    have hmul : ρ * (4 * K) < 1 := (lt_div_iff₀ (by positivity)).mp hρ_lt_K
    linarith
  have hρsq : ρ ^ 2 ≤ ρ := by nlinarith
  have hquad_le : L * (2 * A * ρ + 3 * B * ρ ^ 2) ≤ 1 / 4 := by
    have h1 : 2 * A * ρ + 3 * B * ρ ^ 2 ≤ (2 * A + 3 * B) * ρ := by
      have hBρ : 3 * B * ρ ^ 2 ≤ 3 * B * ρ :=
        mul_le_mul_of_nonneg_left hρsq (by positivity)
      linarith
    have h2 : L * (2 * A * ρ + 3 * B * ρ ^ 2) ≤ L * (2 * A + 3 * B) * ρ := by
      calc
        L * (2 * A * ρ + 3 * B * ρ ^ 2)
          ≤ L * ((2 * A + 3 * B) * ρ) := mul_le_mul_of_nonneg_left h1 hL0
        _ = L * (2 * A + 3 * B) * ρ := by ring
    have h3 : L * (2 * A + 3 * B) * ρ ≤ K * ρ := by
      have hLK : L * (2 * A + 3 * B) ≤ K := by dsimp [K]; linarith
      exact mul_le_mul_of_nonneg_right hLK hρ_pos.le
    exact h2.trans (h3.trans hρK)
  have hpoly_le : L * (A * ρ ^ 2 + B * ρ ^ 3) ≤ ρ / 4 := by
    have h1 : L * (A * ρ ^ 2 + B * ρ ^ 3) = ρ * (L * (A * ρ + B * ρ ^ 2)) := by ring
    have h2 : L * (A * ρ + B * ρ ^ 2) ≤ L * (2 * A * ρ + 3 * B * ρ ^ 2) := by
      refine mul_le_mul_of_nonneg_left ?_ hL0
      have hAρ : 0 ≤ A * ρ := mul_nonneg hA0 hρ_pos.le
      have hBρ : 0 ≤ B * ρ ^ 2 := mul_nonneg hB0 (sq_nonneg ρ)
      linarith
    have h3 : L * (A * ρ + B * ρ ^ 2) ≤ 1 / 4 := h2.trans hquad_le
    rw [h1]
    have h4 : ρ * (L * (A * ρ + B * ρ ^ 2)) ≤ ρ * (1 / 4) :=
      mul_le_mul_of_nonneg_left h3 hρ_pos.le
    linarith
  refine ⟨hε_le_one, ?_, ?_⟩
  · have hrew :
        selfMapBound hd hbg hw₀ hker hσ₁ ε ρ =
          L * (A * ρ ^ 2 + B * ρ ^ 3) + ε * (L * S * (ρ + W)) := by
      rw [selfMapBound_def]
      dsimp [L, A, B, S, c, W]
      ring
    rw [hrew]
    linarith
  · have hrew :
        contractionCoeff hd hbg hw₀ hker hσ₁ ε ρ =
          L * (2 * A * ρ + 3 * B * ρ ^ 2) + ε * (L * S) := by
      rw [contractionCoeff_def]
      dsimp [L, A, B, S, c, W]
      ring
    rw [hrew]
    linarith

end ThresholdSelection

/-! ### Banach Contraction Fixed Point on Closed Sobolev Balls -/

section BanachFixedPoint

variable {d : ℕ}

private def pertFixedPointSub {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ}
    (hd : d = 2 ∨ d = 3) (hbg : IsBackgroundPotential δ σ₀)
    (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    (hker : LinearMap.ker (linearizedOp hd hbg hw₀).toLinearMap = ⊥)
    {σ₁ : ℝ^[d] → ℝ} (hσ₁ : IsPerturbationPotential σ₁) {ε ρ : ℝ}
    (hε : 0 ≤ ε) (hρ : 0 ≤ ρ)
    (hmaps : Set.MapsTo (auxMap hd hbg hw₀ hker hσ₁ ε) (sobolevBall ρ) (sobolevBall ρ))
    (hk : contractionCoeff hd hbg hw₀ hker hσ₁ ε ρ < 1) :
    ↥(sobolevBall (d := d) ρ) :=
  have : Nonempty ↥(sobolevBall (d := d) ρ) := ⟨⟨0, zero_mem_sobolevBall hρ⟩⟩
  have : CompleteSpace ↥(sobolevBall (d := d) ρ) :=
    (isClosed_sobolevBall ρ).completeSpace_coe
  (contractingWith_auxMap_on_sobolevBall hd hbg hw₀ hker hσ₁ hε hρ hmaps hk).fixedPoint
    (hmaps.restrict _ _ _)

/-- The unique Banach fixed point `wₚ ∈ B_ρ ⊂ H²(ℝᵈ)` of `Papers.arxiv_2412_16831.auxMap` on the
closed nonempty complete ball `Papers.arxiv_2412_16831.sobolevBall ρ` under `0 ≤ ε`, `0 ≤ ρ`,
self-mapping `hmaps`, and contraction factor `hk : contractionCoeff ... < 1`. -/
def pertFixedPoint {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ}
    (hd : d = 2 ∨ d = 3) (hbg : IsBackgroundPotential δ σ₀)
    (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    (hker : LinearMap.ker (linearizedOp hd hbg hw₀).toLinearMap = ⊥)
    {σ₁ : ℝ^[d] → ℝ} (hσ₁ : IsPerturbationPotential σ₁) {ε ρ : ℝ}
    (hε : 0 ≤ ε) (hρ : 0 ≤ ρ)
    (hmaps : Set.MapsTo (auxMap hd hbg hw₀ hker hσ₁ ε) (sobolevBall ρ) (sobolevBall ρ))
    (hk : contractionCoeff hd hbg hw₀ hker hσ₁ ε ρ < 1) :
    TauCeti.LaplacianH2Space (ℝ^[d]) :=
  (pertFixedPointSub hd hbg hw₀ hker hσ₁ hε hρ hmaps hk).1

/-- The Banach fixed point `Papers.arxiv_2412_16831.pertFixedPoint` lies in the closed Sobolev ball
`Papers.arxiv_2412_16831.sobolevBall ρ`. -/
theorem pertFixedPoint_mem_sobolevBall {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ}
    (hd : d = 2 ∨ d = 3) (hbg : IsBackgroundPotential δ σ₀)
    (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    (hker : LinearMap.ker (linearizedOp hd hbg hw₀).toLinearMap = ⊥)
    {σ₁ : ℝ^[d] → ℝ} (hσ₁ : IsPerturbationPotential σ₁) {ε ρ : ℝ}
    (hε : 0 ≤ ε) (hρ : 0 ≤ ρ)
    (hmaps : Set.MapsTo (auxMap hd hbg hw₀ hker hσ₁ ε) (sobolevBall ρ) (sobolevBall ρ))
    (hk : contractionCoeff hd hbg hw₀ hker hσ₁ ε ρ < 1) :
    pertFixedPoint hd hbg hw₀ hker hσ₁ hε hρ hmaps hk ∈ sobolevBall ρ :=
  (pertFixedPointSub hd hbg hw₀ hker hσ₁ hε hρ hmaps hk).2

/-- `pertFixedPoint` is a fixed point of `auxMap`. -/
@[simp]
theorem auxMap_pertFixedPoint {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ}
    (hd : d = 2 ∨ d = 3) (hbg : IsBackgroundPotential δ σ₀)
    (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    (hker : LinearMap.ker (linearizedOp hd hbg hw₀).toLinearMap = ⊥)
    {σ₁ : ℝ^[d] → ℝ} (hσ₁ : IsPerturbationPotential σ₁) {ε ρ : ℝ}
    (hε : 0 ≤ ε) (hρ : 0 ≤ ρ)
    (hmaps : Set.MapsTo (auxMap hd hbg hw₀ hker hσ₁ ε) (sobolevBall ρ) (sobolevBall ρ))
    (hk : contractionCoeff hd hbg hw₀ hker hσ₁ ε ρ < 1) :
    auxMap hd hbg hw₀ hker hσ₁ ε (pertFixedPoint hd hbg hw₀ hker hσ₁ hε hρ hmaps hk) =
      pertFixedPoint hd hbg hw₀ hker hσ₁ hε hρ hmaps hk := by
  have : Nonempty ↥(sobolevBall (d := d) ρ) := ⟨⟨0, zero_mem_sobolevBall hρ⟩⟩
  have : CompleteSpace ↥(sobolevBall (d := d) ρ) :=
    (isClosed_sobolevBall ρ).completeSpace_coe
  have hfix := (contractingWith_auxMap_on_sobolevBall
    hd hbg hw₀ hker hσ₁ hε hρ hmaps hk).fixedPoint_isFixedPt
  exact congrArg Subtype.val hfix

/-- `Papers.arxiv_2412_16831.pertFixedPoint` solves the perturbation equation
`Papers.arxiv_2412_16831.SolvesPerturbationEq`. -/
theorem solvesPerturbationEq_pertFixedPoint {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ}
    (hd : d = 2 ∨ d = 3) (hbg : IsBackgroundPotential δ σ₀)
    (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    (hker : LinearMap.ker (linearizedOp hd hbg hw₀).toLinearMap = ⊥)
    {σ₁ : ℝ^[d] → ℝ} (hσ₁ : IsPerturbationPotential σ₁) {ε ρ : ℝ}
    (hε : 0 ≤ ε) (hρ : 0 ≤ ρ)
    (hmaps : Set.MapsTo (auxMap hd hbg hw₀ hker hσ₁ ε) (sobolevBall ρ) (sobolevBall ρ))
    (hk : contractionCoeff hd hbg hw₀ hker hσ₁ ε ρ < 1) :
    SolvesPerturbationEq hd hbg hw₀ σ₁ ε
      (pertFixedPoint hd hbg hw₀ hker hσ₁ hε hρ hmaps hk) :=
  (eq_auxMap_iff_solvesPerturbationEq hd hbg hw₀ hker hσ₁ ε _).mp
    (auxMap_pertFixedPoint hd hbg hw₀ hker hσ₁ hε hρ hmaps hk)

/-- Adding `Papers.arxiv_2412_16831.pertFixedPoint` to `unperturbedPulseH2` yields a solution of the
perturbed stationary PDE `Papers.arxiv_2412_16831.SolvesPerturbedStationary`. -/
theorem solvesPerturbedStationary_add_pertFixedPoint {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ}
    (hd : d = 2 ∨ d = 3) (hbg : IsBackgroundPotential δ σ₀)
    (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    (hker : LinearMap.ker (linearizedOp hd hbg hw₀).toLinearMap = ⊥)
    {σ₁ : ℝ^[d] → ℝ} (hσ₁ : IsPerturbationPotential σ₁) {ε ρ : ℝ}
    (hε : 0 ≤ ε) (hρ : 0 ≤ ρ)
    (hmaps : Set.MapsTo (auxMap hd hbg hw₀ hker hσ₁ ε) (sobolevBall ρ) (sobolevBall ρ))
    (hk : contractionCoeff hd hbg hw₀ hker hσ₁ ε ρ < 1) :
    SolvesPerturbedStationary hd a σ₀ σ₁ ε
      (unperturbedPulseH2 hd hbg hw₀ + pertFixedPoint hd hbg hw₀ hker hσ₁ hε hρ hmaps hk) :=
  (solvesPerturbedStationary_add_iff_solvesPerturbationEq hd hbg hw₀ σ₁ ε _).mpr
    (solvesPerturbationEq_pertFixedPoint hd hbg hw₀ hker hσ₁ hε hρ hmaps hk)

/-- Uniqueness in `Papers.arxiv_2412_16831.sobolevBall ρ`: any solution `wp ∈ sobolevBall ρ` of
`SolvesPerturbationEq` coincides with `pertFixedPoint`. -/
theorem eq_pertFixedPoint_of_solvesPerturbationEq {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ}
    (hd : d = 2 ∨ d = 3) (hbg : IsBackgroundPotential δ σ₀)
    (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    (hker : LinearMap.ker (linearizedOp hd hbg hw₀).toLinearMap = ⊥)
    {σ₁ : ℝ^[d] → ℝ} (hσ₁ : IsPerturbationPotential σ₁) {ε ρ : ℝ}
    (hε : 0 ≤ ε) (hρ : 0 ≤ ρ)
    (hmaps : Set.MapsTo (auxMap hd hbg hw₀ hker hσ₁ ε) (sobolevBall ρ) (sobolevBall ρ))
    (hk : contractionCoeff hd hbg hw₀ hker hσ₁ ε ρ < 1)
    {wp : TauCeti.LaplacianH2Space (ℝ^[d])}
    (hmem : wp ∈ sobolevBall ρ) (hsol : SolvesPerturbationEq hd hbg hw₀ σ₁ ε wp) :
    wp = pertFixedPoint hd hbg hw₀ hker hσ₁ hε hρ hmaps hk := by
  have : Nonempty ↥(sobolevBall (d := d) ρ) := ⟨⟨0, zero_mem_sobolevBall hρ⟩⟩
  have : CompleteSpace ↥(sobolevBall (d := d) ρ) :=
    (isClosed_sobolevBall ρ).completeSpace_coe
  have hfix_wp : auxMap hd hbg hw₀ hker hσ₁ ε wp = wp :=
    (eq_auxMap_iff_solvesPerturbationEq hd hbg hw₀ hker hσ₁ ε wp).mpr hsol
  have hfix_sub : Function.IsFixedPt (hmaps.restrict _ _ _) ⟨wp, hmem⟩ :=
    Subtype.ext hfix_wp
  have heq := (contractingWith_auxMap_on_sobolevBall
    hd hbg hw₀ hker hσ₁ hε hρ hmaps hk).fixedPoint_unique hfix_sub
  exact congrArg Subtype.val heq

/-- Any solution `wp` of `Papers.arxiv_2412_16831.SolvesPerturbationEq` for `ε > 0` is nonzero in
`H²(ℝᵈ)` under `ker L₀ = {0}` and nontrivial `σ₁`. -/
theorem ne_zero_of_solvesPerturbationEq {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ}
    (hd : d = 2 ∨ d = 3) (hbg : IsBackgroundPotential δ σ₀)
    (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    (hker : LinearMap.ker (linearizedOp hd hbg hw₀).toLinearMap = ⊥)
    {σ₁ : ℝ^[d] → ℝ} (hσ₁ : IsPerturbationPotential σ₁) {ε : ℝ} (hε_pos : 0 < ε)
    {wp : TauCeti.LaplacianH2Space (ℝ^[d])} (hsol : SolvesPerturbationEq hd hbg hw₀ σ₁ ε wp) :
    wp ≠ 0 := by
  intro hzero
  have hfix : auxMap hd hbg hw₀ hker hσ₁ ε wp = wp :=
    (eq_auxMap_iff_solvesPerturbationEq hd hbg hw₀ hker hσ₁ ε wp).mpr hsol
  rw [hzero, auxMap_zero, neg_smul, neg_eq_zero, smul_eq_zero] at hfix
  rcases hfix with hε0 | hlead
  · exact hε_pos.ne' hε0
  · exact linearizedOpInv_leadingPertTerm_ne_zero hd hbg hw₀ hker hσ₁ hlead

/-- When `ε > 0`, `Papers.arxiv_2412_16831.pertFixedPoint` is nonzero in `H²(ℝᵈ)`. -/
theorem pertFixedPoint_ne_zero {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ}
    (hd : d = 2 ∨ d = 3) (hbg : IsBackgroundPotential δ σ₀)
    (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    (hker : LinearMap.ker (linearizedOp hd hbg hw₀).toLinearMap = ⊥)
    {σ₁ : ℝ^[d] → ℝ} (hσ₁ : IsPerturbationPotential σ₁) {ε ρ : ℝ}
    (hε_pos : 0 < ε) (hρ : 0 ≤ ρ)
    (hmaps : Set.MapsTo (auxMap hd hbg hw₀ hker hσ₁ ε) (sobolevBall ρ) (sobolevBall ρ))
    (hk : contractionCoeff hd hbg hw₀ hker hσ₁ ε ρ < 1) :
    pertFixedPoint hd hbg hw₀ hker hσ₁ hε_pos.le hρ hmaps hk ≠ 0 :=
  ne_zero_of_solvesPerturbationEq hd hbg hw₀ hker hσ₁ hε_pos
    (solvesPerturbationEq_pertFixedPoint hd hbg hw₀ hker hσ₁ hε_pos.le hρ hmaps hk)

/-- If `wp ∈ sobolevBall ρ` and `ρ < ‖unperturbedPulseH2 hd hbg hw₀‖`, then `‖w₀ + wp‖_{H²}`
is bounded below by `‖w₀‖_{H²} - ρ > 0`, and in particular `w₀ + wp ≠ 0`. -/
theorem norm_unperturbedPulseH2_add_ge_of_mem_sobolevBall {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ}
    (hd : d = 2 ∨ d = 3) (hbg : IsBackgroundPotential δ σ₀)
    (hw₀ : IsUnperturbedPulse a σ₀ w₀) {ρ : ℝ}
    (hρ_lt : ρ < ‖unperturbedPulseH2 hd hbg hw₀‖)
    {wp : TauCeti.LaplacianH2Space (ℝ^[d])} (hmem : wp ∈ sobolevBall ρ) :
    0 < ‖unperturbedPulseH2 hd hbg hw₀‖ - ρ ∧
      ‖unperturbedPulseH2 hd hbg hw₀‖ - ρ ≤ ‖unperturbedPulseH2 hd hbg hw₀ + wp‖ ∧
      unperturbedPulseH2 hd hbg hw₀ + wp ≠ 0 := by
  have hwp_le : ‖wp‖ ≤ ρ := mem_sobolevBall_iff.mp hmem
  have hpos : 0 < ‖unperturbedPulseH2 hd hbg hw₀‖ - ρ := sub_pos.mpr hρ_lt
  have htri : ‖unperturbedPulseH2 hd hbg hw₀‖ ≤
      ‖unperturbedPulseH2 hd hbg hw₀ + wp‖ + ‖wp‖ := by
    simpa only [add_sub_cancel_right] using
      norm_sub_le (unperturbedPulseH2 hd hbg hw₀ + wp) wp
  have hge : ‖unperturbedPulseH2 hd hbg hw₀‖ - ρ ≤ ‖unperturbedPulseH2 hd hbg hw₀ + wp‖ := by
    linarith
  have hne : unperturbedPulseH2 hd hbg hw₀ + wp ≠ 0 :=
    norm_pos_iff.mp (hpos.trans_le hge)
  exact ⟨hpos, hge, hne⟩

/-- When `ρ < ‖unperturbedPulseH2 hd hbg hw₀‖`, the perturbed solution
`unperturbedPulseH2 + pertFixedPoint` is nontrivial and satisfies the reverse-triangle lower
bound `0 < ‖w₀‖_{H²} - ρ ≤ ‖w₀ + wₚ‖_{H²}`. -/
theorem add_pertFixedPoint_ne_zero {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ}
    (hd : d = 2 ∨ d = 3) (hbg : IsBackgroundPotential δ σ₀)
    (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    (hker : LinearMap.ker (linearizedOp hd hbg hw₀).toLinearMap = ⊥)
    {σ₁ : ℝ^[d] → ℝ} (hσ₁ : IsPerturbationPotential σ₁) {ε ρ : ℝ}
    (hε : 0 ≤ ε) (hρ : 0 ≤ ρ)
    (hmaps : Set.MapsTo (auxMap hd hbg hw₀ hker hσ₁ ε) (sobolevBall ρ) (sobolevBall ρ))
    (hk : contractionCoeff hd hbg hw₀ hker hσ₁ ε ρ < 1)
    (hρ_lt : ρ < ‖unperturbedPulseH2 hd hbg hw₀‖) :
    unperturbedPulseH2 hd hbg hw₀ + pertFixedPoint hd hbg hw₀ hker hσ₁ hε hρ hmaps hk ≠ 0 ∧
      0 < ‖unperturbedPulseH2 hd hbg hw₀‖ - ρ ∧
      ‖unperturbedPulseH2 hd hbg hw₀‖ - ρ ≤
        ‖unperturbedPulseH2 hd hbg hw₀ + pertFixedPoint hd hbg hw₀ hker hσ₁ hε hρ hmaps hk‖ := by
  have h := norm_unperturbedPulseH2_add_ge_of_mem_sobolevBall hd hbg hw₀ hρ_lt
    (pertFixedPoint_mem_sobolevBall hd hbg hw₀ hker hσ₁ hε hρ hmaps hk)
  exact ⟨h.2.2, h.1, h.2.1⟩

/-- When `ε = 0`, `Papers.arxiv_2412_16831.pertFixedPoint` vanishes identically. -/
theorem pertFixedPoint_zero_eps {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ}
    (hd : d = 2 ∨ d = 3) (hbg : IsBackgroundPotential δ σ₀)
    (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    (hker : LinearMap.ker (linearizedOp hd hbg hw₀).toLinearMap = ⊥)
    {σ₁ : ℝ^[d] → ℝ} (hσ₁ : IsPerturbationPotential σ₁) {ε ρ : ℝ}
    (hε : 0 ≤ ε) (hρ : 0 ≤ ρ)
    (hmaps : Set.MapsTo (auxMap hd hbg hw₀ hker hσ₁ ε) (sobolevBall ρ) (sobolevBall ρ))
    (hk : contractionCoeff hd hbg hw₀ hker hσ₁ ε ρ < 1) (hε0 : ε = 0) :
    pertFixedPoint hd hbg hw₀ hker hσ₁ hε hρ hmaps hk = 0 := by
  have haux0 : auxMap hd hbg hw₀ hker hσ₁ ε 0 = 0 := by
    rw [auxMap_zero, hε0, neg_zero, zero_smul]
  have hsol0 : SolvesPerturbationEq hd hbg hw₀ σ₁ ε 0 :=
    (eq_auxMap_iff_solvesPerturbationEq hd hbg hw₀ hker hσ₁ ε 0).mp haux0
  exact (eq_pertFixedPoint_of_solvesPerturbationEq hd hbg hw₀ hker hσ₁ hε hρ hmaps hk
    (zero_mem_sobolevBall hρ) hsol0).symm

end BanachFixedPoint

/-! ### Leading-Order Asymptotics -/

section LeadingOrderAsymptotics

variable {d : ℕ}

/-- Linear-order `H²` bound on `Papers.arxiv_2412_16831.pertFixedPoint` when
`contractionCoeff ... ε ρ ≤ 1 / 2`: `‖wₚ‖_{H²} ≤ 2 ε ‖L₀⁻¹(σ₁ w₀)‖_{H²}`. -/
theorem norm_pertFixedPoint_le_linear_eps {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ}
    (hd : d = 2 ∨ d = 3) (hbg : IsBackgroundPotential δ σ₀)
    (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    (hker : LinearMap.ker (linearizedOp hd hbg hw₀).toLinearMap = ⊥)
    {σ₁ : ℝ^[d] → ℝ} (hσ₁ : IsPerturbationPotential σ₁) {ε ρ : ℝ}
    (hε : 0 ≤ ε) (hρ : 0 ≤ ρ)
    (hmaps : Set.MapsTo (auxMap hd hbg hw₀ hker hσ₁ ε) (sobolevBall ρ) (sobolevBall ρ))
    (hk : contractionCoeff hd hbg hw₀ hker hσ₁ ε ρ < 1)
    (hk_half : contractionCoeff hd hbg hw₀ hker hσ₁ ε ρ ≤ 1 / 2) :
    ‖pertFixedPoint hd hbg hw₀ hker hσ₁ hε hρ hmaps hk‖ ≤
      2 * ε * ‖linearizedOpInv hd hbg hw₀ hker (leadingPertTerm hd hbg hw₀ hσ₁)‖ := by
  let wp := pertFixedPoint hd hbg hw₀ hker hσ₁ hε hρ hmaps hk
  have hwp_mem : wp ∈ sobolevBall ρ :=
    pertFixedPoint_mem_sobolevBall hd hbg hw₀ hker hσ₁ hε hρ hmaps hk
  have hwp_fix : auxMap hd hbg hw₀ hker hσ₁ ε wp = wp :=
    auxMap_pertFixedPoint hd hbg hw₀ hker hσ₁ hε hρ hmaps hk
  have hdiff :
      ‖wp - auxMap hd hbg hw₀ hker hσ₁ ε 0‖ ≤ (1 / 2 : ℝ) * ‖wp‖ := by
    calc
      ‖wp - auxMap hd hbg hw₀ hker hσ₁ ε 0‖
        = ‖auxMap hd hbg hw₀ hker hσ₁ ε wp - auxMap hd hbg hw₀ hker hσ₁ ε 0‖ := by
          rw [hwp_fix]
      _ ≤ contractionCoeff hd hbg hw₀ hker hσ₁ ε ρ * ‖wp - 0‖ :=
          norm_auxMap_sub_le_of_mem_sobolevBall hd hbg hw₀ hker hσ₁ hε hwp_mem
            (zero_mem_sobolevBall hρ)
      _ = contractionCoeff hd hbg hw₀ hker hσ₁ ε ρ * ‖wp‖ := by rw [sub_zero]
      _ ≤ (1 / 2 : ℝ) * ‖wp‖ := mul_le_mul_of_nonneg_right hk_half (norm_nonneg wp)
  have htri : ‖wp‖ ≤ ‖wp - auxMap hd hbg hw₀ hker hσ₁ ε 0‖ +
      ‖auxMap hd hbg hw₀ hker hσ₁ ε 0‖ := by
    simpa only [sub_add_cancel] using
      norm_add_le (wp - auxMap hd hbg hw₀ hker hσ₁ ε 0) (auxMap hd hbg hw₀ hker hσ₁ ε 0)
  have h0_norm : ‖auxMap hd hbg hw₀ hker hσ₁ ε 0‖ =
      ε * ‖linearizedOpInv hd hbg hw₀ hker (leadingPertTerm hd hbg hw₀ hσ₁)‖ := by
    rw [auxMap_zero, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hε]
  linarith

/-- Explicit operator-norm bound on `Papers.arxiv_2412_16831.pertFixedPoint` when
`contractionCoeff ... ε ρ ≤ 1 / 2`: `‖wₚ‖_{H²} ≤ 2 ε ‖L₀⁻¹‖ ‖σ₁‖_{∞} ‖w₀‖_{H²}`. -/
theorem norm_pertFixedPoint_le_mul_eps {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ}
    (hd : d = 2 ∨ d = 3) (hbg : IsBackgroundPotential δ σ₀)
    (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    (hker : LinearMap.ker (linearizedOp hd hbg hw₀).toLinearMap = ⊥)
    {σ₁ : ℝ^[d] → ℝ} (hσ₁ : IsPerturbationPotential σ₁) {ε ρ : ℝ}
    (hε : 0 ≤ ε) (hρ : 0 ≤ ρ)
    (hmaps : Set.MapsTo (auxMap hd hbg hw₀ hker hσ₁ ε) (sobolevBall ρ) (sobolevBall ρ))
    (hk : contractionCoeff hd hbg hw₀ hker hσ₁ ε ρ < 1)
    (hk_half : contractionCoeff hd hbg hw₀ hker hσ₁ ε ρ ≤ 1 / 2) :
    ‖pertFixedPoint hd hbg hw₀ hker hσ₁ hε hρ hmaps hk‖ ≤
      2 * ε * ‖linearizedOpInv hd hbg hw₀ hker‖ *
        ‖hσ₁.toZeroAtInfty‖ * ‖unperturbedPulseH2 hd hbg hw₀‖ := by
  have hlin := norm_pertFixedPoint_le_linear_eps hd hbg hw₀ hker hσ₁ hε hρ hmaps hk hk_half
  have hlead : ‖linearizedOpInv hd hbg hw₀ hker (leadingPertTerm hd hbg hw₀ hσ₁)‖ ≤
      ‖linearizedOpInv hd hbg hw₀ hker‖ *
        (‖hσ₁.toZeroAtInfty‖ * ‖unperturbedPulseH2 hd hbg hw₀‖) := by
    calc
      ‖linearizedOpInv hd hbg hw₀ hker (leadingPertTerm hd hbg hw₀ hσ₁)‖
        ≤ ‖linearizedOpInv hd hbg hw₀ hker‖ * ‖leadingPertTerm hd hbg hw₀ hσ₁‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖linearizedOpInv hd hbg hw₀ hker‖ *
            (‖hσ₁.toZeroAtInfty‖ * ‖unperturbedPulseH2 hd hbg hw₀‖) :=
          mul_le_mul_of_nonneg_left (norm_leadingPertTerm_le hd hbg hw₀ hσ₁)
            (norm_nonneg (linearizedOpInv hd hbg hw₀ hker))
  calc
    ‖pertFixedPoint hd hbg hw₀ hker hσ₁ hε hρ hmaps hk‖
      ≤ 2 * ε * ‖linearizedOpInv hd hbg hw₀ hker (leadingPertTerm hd hbg hw₀ hσ₁)‖ := hlin
    _ ≤ 2 * ε * (‖linearizedOpInv hd hbg hw₀ hker‖ *
          (‖hσ₁.toZeroAtInfty‖ * ‖unperturbedPulseH2 hd hbg hw₀‖)) :=
        mul_le_mul_of_nonneg_left hlead (by positivity)
    _ = 2 * ε * ‖linearizedOpInv hd hbg hw₀ hker‖ *
          ‖hσ₁.toZeroAtInfty‖ * ‖unperturbedPulseH2 hd hbg hw₀‖ := by ring

/-- Exact splitting of `Papers.arxiv_2412_16831.pertFixedPoint` into the nonlinear remainder image
`L₀⁻¹(pertRemainderRhs ... ε wₚ)` minus the leading linear term `ε • L₀⁻¹(σ₁ w₀)`. -/
theorem pertFixedPoint_eq_sub_linearizedOpInv_add {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ}
    (hd : d = 2 ∨ d = 3) (hbg : IsBackgroundPotential δ σ₀)
    (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    (hker : LinearMap.ker (linearizedOp hd hbg hw₀).toLinearMap = ⊥)
    {σ₁ : ℝ^[d] → ℝ} (hσ₁ : IsPerturbationPotential σ₁) {ε ρ : ℝ}
    (hε : 0 ≤ ε) (hρ : 0 ≤ ρ)
    (hmaps : Set.MapsTo (auxMap hd hbg hw₀ hker hσ₁ ε) (sobolevBall ρ) (sobolevBall ρ))
    (hk : contractionCoeff hd hbg hw₀ hker hσ₁ ε ρ < 1) :
    pertFixedPoint hd hbg hw₀ hker hσ₁ hε hρ hmaps hk =
      linearizedOpInv hd hbg hw₀ hker
        (pertRemainderRhs hd hw₀ hσ₁ ε
          (pertFixedPoint hd hbg hw₀ hker hσ₁ hε hρ hmaps hk)) -
      ε • linearizedOpInv hd hbg hw₀ hker (leadingPertTerm hd hbg hw₀ hσ₁) := by
  calc
    pertFixedPoint hd hbg hw₀ hker hσ₁ hε hρ hmaps hk
      = auxMap hd hbg hw₀ hker hσ₁ ε
          (pertFixedPoint hd hbg hw₀ hker hσ₁ hε hρ hmaps hk) :=
        (auxMap_pertFixedPoint hd hbg hw₀ hker hσ₁ hε hρ hmaps hk).symm
    _ = linearizedOpInv hd hbg hw₀ hker
          (pertRhs hd hbg hw₀ hσ₁ ε
            (pertFixedPoint hd hbg hw₀ hker hσ₁ hε hρ hmaps hk)) := by
        rw [auxMap_def]
    _ = linearizedOpInv hd hbg hw₀ hker
          (pertRemainderRhs hd hw₀ hσ₁ ε
            (pertFixedPoint hd hbg hw₀ hker hσ₁ hε hρ hmaps hk) -
          ε • leadingPertTerm hd hbg hw₀ hσ₁) := by
        rw [pertRhs_def]
    _ = linearizedOpInv hd hbg hw₀ hker
          (pertRemainderRhs hd hw₀ hσ₁ ε
            (pertFixedPoint hd hbg hw₀ hker hσ₁ hε hρ hmaps hk)) -
        ε • linearizedOpInv hd hbg hw₀ hker (leadingPertTerm hd hbg hw₀ hσ₁) := by
        rw [map_sub, map_smul]

/-- Explicit `O(ε²)` error constant depending only on `hd, hbg, hw₀, hker, hσ₁` (and not on
the ball radius `ρ` or perturbation parameter `ε`). -/
def asymptoticErrorConst {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ}
    (hd : d = 2 ∨ d = 3) (hbg : IsBackgroundPotential δ σ₀)
    (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    (hker : LinearMap.ker (linearizedOp hd hbg hw₀).toLinearMap = ⊥)
    {σ₁ : ℝ^[d] → ℝ} (hσ₁ : IsPerturbationPotential σ₁) : ℝ :=
  let L := ‖linearizedOpInv hd hbg hw₀ hker‖
  let c := sobolevConst hd
  let W := ‖unperturbedPulseH2 hd hbg hw₀‖
  let S := ‖hσ₁.toZeroAtInfty‖
  let K := 2 * L * S * W
  L * (a * (1 + 3 * c * W) * c * K ^ 2 + a * c ^ 2 * K ^ 3 + S * K) + 1

/-- Defining formula for `Papers.arxiv_2412_16831.asymptoticErrorConst`. -/
theorem asymptoticErrorConst_def {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ}
    (hd : d = 2 ∨ d = 3) (hbg : IsBackgroundPotential δ σ₀)
    (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    (hker : LinearMap.ker (linearizedOp hd hbg hw₀).toLinearMap = ⊥)
    {σ₁ : ℝ^[d] → ℝ} (hσ₁ : IsPerturbationPotential σ₁) :
    asymptoticErrorConst hd hbg hw₀ hker hσ₁ =
      ‖linearizedOpInv hd hbg hw₀ hker‖ *
        (a * (1 + 3 * sobolevConst hd * ‖unperturbedPulseH2 hd hbg hw₀‖) *
            sobolevConst hd *
            (2 * ‖linearizedOpInv hd hbg hw₀ hker‖ * ‖hσ₁.toZeroAtInfty‖ *
              ‖unperturbedPulseH2 hd hbg hw₀‖) ^ 2 +
          a * (sobolevConst hd) ^ 2 *
            (2 * ‖linearizedOpInv hd hbg hw₀ hker‖ * ‖hσ₁.toZeroAtInfty‖ *
              ‖unperturbedPulseH2 hd hbg hw₀‖) ^ 3 +
          ‖hσ₁.toZeroAtInfty‖ *
            (2 * ‖linearizedOpInv hd hbg hw₀ hker‖ * ‖hσ₁.toZeroAtInfty‖ *
              ‖unperturbedPulseH2 hd hbg hw₀‖)) + 1 := by rfl

/-- The explicit `O(ε²)` error constant `Papers.arxiv_2412_16831.asymptoticErrorConst` is strictly
positive. -/
theorem asymptoticErrorConst_pos {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ}
    (hd : d = 2 ∨ d = 3) (hbg : IsBackgroundPotential δ σ₀)
    (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    (hker : LinearMap.ker (linearizedOp hd hbg hw₀).toLinearMap = ⊥)
    {σ₁ : ℝ^[d] → ℝ} (hσ₁ : IsPerturbationPotential σ₁) :
    0 < asymptoticErrorConst hd hbg hw₀ hker hσ₁ := by
  rw [asymptoticErrorConst_def]
  have ha0 : 0 ≤ a := hw₀.a_pos.le
  have hc0 : 0 ≤ sobolevConst hd := (sobolevConst_pos hd).le
  positivity

/-- Explicit `O(ε²)` leading-order asymptotic estimate in `H²(ℝᵈ)` for `0 ≤ ε ≤ 1` and
`contractionCoeff ... ε ρ ≤ 1 / 2`:
`‖wₚ - (-ε • L₀⁻¹(σ₁ w₀))‖_{H²} ≤ asymptoticErrorConst ... * ε²`. -/
theorem norm_pertFixedPoint_add_eps_leading_le {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ}
    (hd : d = 2 ∨ d = 3) (hbg : IsBackgroundPotential δ σ₀)
    (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    (hker : LinearMap.ker (linearizedOp hd hbg hw₀).toLinearMap = ⊥)
    {σ₁ : ℝ^[d] → ℝ} (hσ₁ : IsPerturbationPotential σ₁) {ε ρ : ℝ}
    (hε : 0 ≤ ε) (hε_le : ε ≤ 1) (hρ : 0 ≤ ρ)
    (hmaps : Set.MapsTo (auxMap hd hbg hw₀ hker hσ₁ ε) (sobolevBall ρ) (sobolevBall ρ))
    (hk : contractionCoeff hd hbg hw₀ hker hσ₁ ε ρ < 1)
    (hk_half : contractionCoeff hd hbg hw₀ hker hσ₁ ε ρ ≤ 1 / 2) :
    ‖pertFixedPoint hd hbg hw₀ hker hσ₁ hε hρ hmaps hk -
        (-ε • linearizedOpInv hd hbg hw₀ hker (leadingPertTerm hd hbg hw₀ hσ₁))‖ ≤
      asymptoticErrorConst hd hbg hw₀ hker hσ₁ * ε ^ 2 := by
  let wp := pertFixedPoint hd hbg hw₀ hker hσ₁ hε hρ hmaps hk
  let L := ‖linearizedOpInv hd hbg hw₀ hker‖
  let c := sobolevConst hd
  let W := ‖unperturbedPulseH2 hd hbg hw₀‖
  let S := ‖hσ₁.toZeroAtInfty‖
  let K := 2 * L * S * W
  have ha0 : 0 ≤ a := hw₀.a_pos.le
  have hc0 : 0 ≤ c := (sobolevConst_pos hd).le
  have hL0 : 0 ≤ L := norm_nonneg (linearizedOpInv hd hbg hw₀ hker)
  have hW0 : 0 ≤ W := norm_nonneg _
  have hS0 : 0 ≤ S := norm_nonneg _
  have hK0 : 0 ≤ K := by positivity
  have hsplit : wp - (-ε • linearizedOpInv hd hbg hw₀ hker (leadingPertTerm hd hbg hw₀ hσ₁)) =
      linearizedOpInv hd hbg hw₀ hker (pertRemainderRhs hd hw₀ hσ₁ ε wp) := by
    rw [neg_smul, sub_neg_eq_add]
    exact eq_sub_iff_add_eq.mp
      (pertFixedPoint_eq_sub_linearizedOpInv_add hd hbg hw₀ hker hσ₁ hε hρ hmaps hk)
  have hwp_le : ‖wp‖ ≤ K * ε := by
    have hmul := norm_pertFixedPoint_le_mul_eps hd hbg hw₀ hker hσ₁ hε hρ hmaps hk hk_half
    change ‖wp‖ ≤ 2 * ε * L * S * W at hmul
    linarith
  have hrem : ‖pertRemainderRhs hd hw₀ hσ₁ ε wp‖ ≤
      (a * (1 + 3 * c * W) * c * ‖wp‖ + a * c ^ 2 * ‖wp‖ ^ 2 + ε * S) * ‖wp‖ := by
    simpa only [abs_of_nonneg hε] using norm_pertRemainderRhs_le hd hbg hw₀ hσ₁ ε wp
  have hrem_eps : ‖pertRemainderRhs hd hw₀ hσ₁ ε wp‖ ≤
      (a * (1 + 3 * c * W) * c * K ^ 2 + a * c ^ 2 * K ^ 3 + S * K) * ε ^ 2 := by
    have hsq : ‖wp‖ ^ 2 ≤ (K * ε) ^ 2 := pow_le_pow_left₀ (norm_nonneg wp) hwp_le 2
    have hmono :
        (a * (1 + 3 * c * W) * c * ‖wp‖ + a * c ^ 2 * ‖wp‖ ^ 2 + ε * S) * ‖wp‖ ≤
          (a * (1 + 3 * c * W) * c * (K * ε) + a * c ^ 2 * (K * ε) ^ 2 + ε * S) * (K * ε) := by
      gcongr
    have hε3 : ε ^ 3 ≤ ε ^ 2 := by
      calc
        ε ^ 3 = ε * ε ^ 2 := by ring
        _ ≤ 1 * ε ^ 2 := mul_le_mul_of_nonneg_right hε_le (sq_nonneg ε)
        _ = ε ^ 2 := one_mul _
    have hrew :
        (a * (1 + 3 * c * W) * c * (K * ε) + a * c ^ 2 * (K * ε) ^ 2 + ε * S) * (K * ε) =
          (a * (1 + 3 * c * W) * c * K ^ 2 + S * K) * ε ^ 2 + a * c ^ 2 * K ^ 3 * ε ^ 3 := by
      ring
    have hpoly :
        (a * (1 + 3 * c * W) * c * K ^ 2 + S * K) * ε ^ 2 + a * c ^ 2 * K ^ 3 * ε ^ 3 ≤
          (a * (1 + 3 * c * W) * c * K ^ 2 + a * c ^ 2 * K ^ 3 + S * K) * ε ^ 2 := by
      have hterm : a * c ^ 2 * K ^ 3 * ε ^ 3 ≤ a * c ^ 2 * K ^ 3 * ε ^ 2 :=
        mul_le_mul_of_nonneg_left hε3 (by positivity)
      linarith
    exact hrem.trans (hmono.trans (hrew ▸ hpoly))
  rw [hsplit]
  calc
    ‖linearizedOpInv hd hbg hw₀ hker (pertRemainderRhs hd hw₀ hσ₁ ε wp)‖
      ≤ L * ‖pertRemainderRhs hd hw₀ hσ₁ ε wp‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ L * ((a * (1 + 3 * c * W) * c * K ^ 2 + a * c ^ 2 * K ^ 3 + S * K) * ε ^ 2) :=
        mul_le_mul_of_nonneg_left hrem_eps hL0
    _ ≤ (L * (a * (1 + 3 * c * W) * c * K ^ 2 + a * c ^ 2 * K ^ 3 + S * K) + 1) * ε ^ 2 := by
        have hε2 : 0 ≤ ε ^ 2 := sq_nonneg ε
        linarith
    _ = asymptoticErrorConst hd hbg hw₀ hker hσ₁ * ε ^ 2 := by
        rw [asymptoticErrorConst_def]

end LeadingOrderAsymptotics

/-! ### Persistence of Pulses and Uniqueness Properties -/

section MainTheorem

variable {d : ℕ}

/-- **Persistence of pulses for stationary reaction-diffusion equations.** Under the standing
background-potential, unperturbed-pulse, perturbation-potential, and trivial-kernel hypotheses in
dimensions `d = 2, 3`, there exist `ρstar > 0` and `C > 0` such that for every `0 < ρ < ρstar`
there exists `εstar > 0` such that for every `0 < ε < εstar`, `Papers.arxiv_2412_16831.auxMap` maps
`sobolevBall ρ` into itself as a strict contraction, admits a unique fixed point `wₚ ∈ B_ρ`
solving `Papers.arxiv_2412_16831.SolvesPerturbationEq`, satisfies `wₚ ≠ 0` and `w₀ + wₚ ≠ 0`, solves
`Papers.arxiv_2412_16831.SolvesPerturbedStationary`, and obeys the uniform leading-order asymptotic
estimate `‖wₚ - (-ε • L₀⁻¹(σ₁ w₀))‖_{H²} ≤ C ε²`. -/
theorem persistence_of_pulses {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ}
    (hd : d = 2 ∨ d = 3) (hbg : IsBackgroundPotential δ σ₀)
    (hw₀ : IsUnperturbedPulse a σ₀ w₀) {σ₁ : ℝ^[d] → ℝ}
    (hσ₁ : IsPerturbationPotential σ₁)
    (hker : LinearMap.ker (linearizedOp hd hbg hw₀).toLinearMap = ⊥) :
    ∃ ρstar > 0, ∃ C > 0, ∀ ρ, 0 < ρ → ρ < ρstar →
      ∃ εstar > 0, ∀ ε, 0 < ε → ε < εstar →
        Set.MapsTo (auxMap hd hbg hw₀ hker hσ₁ ε) (sobolevBall ρ) (sobolevBall ρ) ∧
        (∃ k : ℝ≥0, k < 1 ∧
          (∀ hmaps : Set.MapsTo (auxMap hd hbg hw₀ hker hσ₁ ε)
              (sobolevBall ρ) (sobolevBall ρ),
            ContractingWith k
              (Set.MapsTo.restrict (auxMap hd hbg hw₀ hker hσ₁ ε)
                (sobolevBall ρ) (sobolevBall ρ) hmaps)) ∧
          ∀ v₁ ∈ sobolevBall ρ, ∀ v₂ ∈ sobolevBall ρ,
            ‖auxMap hd hbg hw₀ hker hσ₁ ε v₁ - auxMap hd hbg hw₀ hker hσ₁ ε v₂‖ ≤
              (k : ℝ) * ‖v₁ - v₂‖) ∧
        (∃! wp, wp ∈ sobolevBall ρ ∧ SolvesPerturbationEq hd hbg hw₀ σ₁ ε wp) ∧
        ∀ wp, wp ∈ sobolevBall ρ → SolvesPerturbationEq hd hbg hw₀ σ₁ ε wp →
          auxMap hd hbg hw₀ hker hσ₁ ε wp = wp ∧
          wp ≠ 0 ∧
          unperturbedPulseH2 hd hbg hw₀ + wp ≠ 0 ∧
          SolvesPerturbedStationary hd a σ₀ σ₁ ε (unperturbedPulseH2 hd hbg hw₀ + wp) ∧
          ‖wp - (-ε • linearizedOpInv hd hbg hw₀ hker
            (leadingPertTerm hd hbg hw₀ hσ₁))‖ ≤ C * ε ^ 2 := by
  obtain ⟨ρstar, hρstar_pos, hρstar_le, hthresh⟩ :=
    exists_threshold_radius_and_eps hd hbg hw₀ hker hσ₁
  refine ⟨ρstar, hρstar_pos, asymptoticErrorConst hd hbg hw₀ hker hσ₁,
    asymptoticErrorConst_pos hd hbg hw₀ hker hσ₁, fun ρ hρ_pos hρ_lt ↦ ?_⟩
  obtain ⟨εstar, hεstar_pos, hε_prop⟩ := hthresh ρ hρ_pos hρ_lt
  refine ⟨εstar, hεstar_pos, fun ε hε_pos hε_lt ↦ ?_⟩
  obtain ⟨hε_le, hself, hk_half⟩ := hε_prop ε hε_pos.le hε_lt
  have hmaps : Set.MapsTo (auxMap hd hbg hw₀ hker hσ₁ ε) (sobolevBall ρ) (sobolevBall ρ) :=
    mapsTo_auxMap_sobolevBall hd hbg hw₀ hker hσ₁ hε_pos.le hself
  have hk : contractionCoeff hd hbg hw₀ hker hσ₁ ε ρ < 1 :=
    lt_of_le_of_lt hk_half (by norm_num)
  let k : ℝ≥0 :=
    ⟨contractionCoeff hd hbg hw₀ hker hσ₁ ε ρ,
      contractionCoeff_nonneg hd hbg hw₀ hker hσ₁ hε_pos.le hρ_pos.le⟩
  let wp0 := pertFixedPoint hd hbg hw₀ hker hσ₁ hε_pos.le hρ_pos.le hmaps hk
  refine ⟨hmaps, ?_, ?_, ?_⟩
  · refine ⟨k, hk, fun hmaps' ↦ ?_, fun v₁ hv₁ v₂ hv₂ ↦ ?_⟩
    · exact contractingWith_auxMap_on_sobolevBall hd hbg hw₀ hker hσ₁
        hε_pos.le hρ_pos.le hmaps' hk
    · exact norm_auxMap_sub_le_of_mem_sobolevBall hd hbg hw₀ hker hσ₁ hε_pos.le hv₁ hv₂
  · refine ⟨wp0, ⟨pertFixedPoint_mem_sobolevBall hd hbg hw₀ hker hσ₁ hε_pos.le hρ_pos.le hmaps hk,
      solvesPerturbationEq_pertFixedPoint hd hbg hw₀ hker hσ₁ hε_pos.le hρ_pos.le hmaps hk⟩,
      fun wp hwp ↦ ?_⟩
    exact eq_pertFixedPoint_of_solvesPerturbationEq hd hbg hw₀ hker hσ₁
      hε_pos.le hρ_pos.le hmaps hk hwp.1 hwp.2
  · intro wp hmem hsol
    have hwp_eq : wp = wp0 :=
      eq_pertFixedPoint_of_solvesPerturbationEq hd hbg hw₀ hker hσ₁
        hε_pos.le hρ_pos.le hmaps hk hmem hsol
    have hfix : auxMap hd hbg hw₀ hker hσ₁ ε wp = wp :=
      (eq_auxMap_iff_solvesPerturbationEq hd hbg hw₀ hker hσ₁ ε wp).mpr hsol
    have hne : wp ≠ 0 := ne_zero_of_solvesPerturbationEq hd hbg hw₀ hker hσ₁ hε_pos hsol
    have hadd_ne : unperturbedPulseH2 hd hbg hw₀ + wp ≠ 0 :=
      (norm_unperturbedPulseH2_add_ge_of_mem_sobolevBall hd hbg hw₀
        (hρ_lt.trans_le hρstar_le) hmem).2.2
    have hpde : SolvesPerturbedStationary hd a σ₀ σ₁ ε (unperturbedPulseH2 hd hbg hw₀ + wp) :=
      (solvesPerturbedStationary_add_iff_solvesPerturbationEq hd hbg hw₀ σ₁ ε wp).mpr hsol
    have hasymp :
        ‖wp - (-ε • linearizedOpInv hd hbg hw₀ hker (leadingPertTerm hd hbg hw₀ hσ₁))‖ ≤
          asymptoticErrorConst hd hbg hw₀ hker hσ₁ * ε ^ 2 := by
      rw [hwp_eq]
      exact norm_pertFixedPoint_add_eps_leading_le hd hbg hw₀ hker hσ₁
        hε_pos.le hε_le hρ_pos.le hmaps hk hk_half
    exact ⟨hfix, hne, hadd_ne, hpde, hasymp⟩

/-- At `ε = 0`, for every sufficiently small radius `0 < ρ < ρstar`, `0` is the unique solution
of `Papers.arxiv_2412_16831.SolvesPerturbationEq` in `Papers.arxiv_2412_16831.sobolevBall ρ`. -/
theorem exists_eps_zero_solution {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ}
    (hd : d = 2 ∨ d = 3) (hbg : IsBackgroundPotential δ σ₀)
    (hw₀ : IsUnperturbedPulse a σ₀ w₀) {σ₁ : ℝ^[d] → ℝ}
    (hσ₁ : IsPerturbationPotential σ₁)
    (hker : LinearMap.ker (linearizedOp hd hbg hw₀).toLinearMap = ⊥) :
    ∃ ρstar > 0, ∀ ρ, 0 < ρ → ρ < ρstar →
      (0 : TauCeti.LaplacianH2Space (ℝ^[d])) ∈ sobolevBall ρ ∧
      SolvesPerturbationEq hd hbg hw₀ σ₁ 0 0 ∧
      (∃! wp, wp ∈ sobolevBall ρ ∧ SolvesPerturbationEq hd hbg hw₀ σ₁ 0 wp) ∧
      ∀ wp, wp ∈ sobolevBall ρ → SolvesPerturbationEq hd hbg hw₀ σ₁ 0 wp → wp = 0 := by
  obtain ⟨ρstar, hρstar_pos, _, hthresh⟩ :=
    exists_threshold_radius_and_eps hd hbg hw₀ hker hσ₁
  refine ⟨ρstar, hρstar_pos, fun ρ hρ_pos hρ_lt ↦ ?_⟩
  obtain ⟨εstar, hεstar_pos, hε_prop⟩ := hthresh ρ hρ_pos hρ_lt
  obtain ⟨_, hself, hk_half⟩ := hε_prop 0 le_rfl hεstar_pos
  have hmaps : Set.MapsTo (auxMap hd hbg hw₀ hker hσ₁ 0) (sobolevBall ρ) (sobolevBall ρ) :=
    mapsTo_auxMap_sobolevBall hd hbg hw₀ hker hσ₁ le_rfl hself
  have hk : contractionCoeff hd hbg hw₀ hker hσ₁ 0 ρ < 1 :=
    lt_of_le_of_lt hk_half (by norm_num)
  have hfp_zero :
      pertFixedPoint hd hbg hw₀ hker hσ₁ le_rfl hρ_pos.le hmaps hk = 0 :=
    pertFixedPoint_zero_eps hd hbg hw₀ hker hσ₁ le_rfl hρ_pos.le hmaps hk rfl
  have h0_mem : (0 : TauCeti.LaplacianH2Space (ℝ^[d])) ∈ sobolevBall ρ :=
    zero_mem_sobolevBall hρ_pos.le
  have h0_sol : SolvesPerturbationEq hd hbg hw₀ σ₁ 0 0 := by
    rw [← hfp_zero]
    exact solvesPerturbationEq_pertFixedPoint hd hbg hw₀ hker hσ₁ le_rfl hρ_pos.le hmaps hk
  refine ⟨h0_mem, h0_sol, ⟨0, ⟨h0_mem, h0_sol⟩, fun wp hwp ↦ ?_⟩, fun wp hmem hsol ↦ ?_⟩
  · exact (eq_pertFixedPoint_of_solvesPerturbationEq hd hbg hw₀ hker hσ₁
      le_rfl hρ_pos.le hmaps hk hwp.1 hwp.2).trans hfp_zero
  · exact (eq_pertFixedPoint_of_solvesPerturbationEq hd hbg hw₀ hker hσ₁
      le_rfl hρ_pos.le hmaps hk hmem hsol).trans hfp_zero

/-- Radius independence of solutions: if `w₁ ∈ sobolevBall ρ₁` and `w₂ ∈ sobolevBall ρ₂` both
solve `SolvesPerturbationEq` for `ε ≥ 0` and the contraction coefficient on the
enclosing ball `sobolevBall (max ρ₁ ρ₂)` satisfies `contractionCoeff ... ε (max ρ₁ ρ₂) < 1`, then
`w₁ = w₂`. -/
theorem pertFixedPoint_radius_independent {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ}
    (hd : d = 2 ∨ d = 3) (hbg : IsBackgroundPotential δ σ₀)
    (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    (hker : LinearMap.ker (linearizedOp hd hbg hw₀).toLinearMap = ⊥)
    {σ₁ : ℝ^[d] → ℝ} (hσ₁ : IsPerturbationPotential σ₁)
    {ε ρ₁ ρ₂ : ℝ} (hε : 0 ≤ ε)
    {w₁ w₂ : TauCeti.LaplacianH2Space (ℝ^[d])}
    (hw₁_mem : w₁ ∈ sobolevBall ρ₁) (hw₂_mem : w₂ ∈ sobolevBall ρ₂)
    (hw₁_sol : SolvesPerturbationEq hd hbg hw₀ σ₁ ε w₁)
    (hw₂_sol : SolvesPerturbationEq hd hbg hw₀ σ₁ ε w₂)
    (hk : contractionCoeff hd hbg hw₀ hker hσ₁ ε (max ρ₁ ρ₂) < 1) :
    w₁ = w₂ := by
  have hw₁_max : w₁ ∈ sobolevBall (max ρ₁ ρ₂) :=
    mem_sobolevBall_iff.mpr ((mem_sobolevBall_iff.mp hw₁_mem).trans (le_max_left ρ₁ ρ₂))
  have hw₂_max : w₂ ∈ sobolevBall (max ρ₁ ρ₂) :=
    mem_sobolevBall_iff.mpr ((mem_sobolevBall_iff.mp hw₂_mem).trans (le_max_right ρ₁ ρ₂))
  have hfix₁ : auxMap hd hbg hw₀ hker hσ₁ ε w₁ = w₁ :=
    (eq_auxMap_iff_solvesPerturbationEq hd hbg hw₀ hker hσ₁ ε w₁).mpr hw₁_sol
  have hfix₂ : auxMap hd hbg hw₀ hker hσ₁ ε w₂ = w₂ :=
    (eq_auxMap_iff_solvesPerturbationEq hd hbg hw₀ hker hσ₁ ε w₂).mpr hw₂_sol
  have hlip : ‖w₁ - w₂‖ ≤ contractionCoeff hd hbg hw₀ hker hσ₁ ε (max ρ₁ ρ₂) * ‖w₁ - w₂‖ := by
    calc
      ‖w₁ - w₂‖ = ‖auxMap hd hbg hw₀ hker hσ₁ ε w₁ - auxMap hd hbg hw₀ hker hσ₁ ε w₂‖ := by
          rw [hfix₁, hfix₂]
      _ ≤ contractionCoeff hd hbg hw₀ hker hσ₁ ε (max ρ₁ ρ₂) * ‖w₁ - w₂‖ :=
          norm_auxMap_sub_le_of_mem_sobolevBall hd hbg hw₀ hker hσ₁ hε hw₁_max hw₂_max
  have hpos : 0 < 1 - contractionCoeff hd hbg hw₀ hker hσ₁ ε (max ρ₁ ρ₂) := sub_pos.mpr hk
  have hprod : (1 - contractionCoeff hd hbg hw₀ hker hσ₁ ε (max ρ₁ ρ₂)) * ‖w₁ - w₂‖ ≤ 0 := by
    linarith
  have hle0 : ‖w₁ - w₂‖ ≤ 0 := nonpos_of_mul_nonpos_right hprod hpos
  have hnorm0 : ‖w₁ - w₂‖ = 0 := le_antisymm hle0 (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

end MainTheorem

end Papers.arxiv_2412_16831

end
