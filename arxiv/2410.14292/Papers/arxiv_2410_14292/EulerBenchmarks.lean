module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rémi Abgrall, Miaosen Jiao, Yongle Liu,
   Kailiang Wu, "Bound-preserving Point-Average-Moment PolynomiAl-interpreted (PAMPA) scheme:
   One-dimensional case", arXiv:2410.14292 (v2), https://arxiv.org/abs/2410.14292. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2410_14292.EulerSystem

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Dimensional Compressible Euler Benchmarks and End-to-End SSP-RK3 Positivity

Formalization of the one-dimensional ideal-gas compressible Euler numerical benchmark configurations
and unconditional positive time-step existence for the full three-stage Shu–Osher SSP-RK3 coupled
BP-PAMPA scheme (`eulerPampaRhs`) from `arXiv:2410.14292v2` under standard Lean axioms:

1. **Riemann problem states and single-step positivity (`Section 4.2`)**:
   Sod shock tube (`sodLeftState`, `sodRightState`), severe LeBlanc shock tube (`leBlancLeftState`,
   `leBlancRightState`), strong double rarefaction (`doubleRarefactionLeftState`,
   `doubleRarefactionRightState`), general single-step preservation
   (`riemannBenchmark_step_mem_eulerInvariantDomain`), and specializations
   (`sod_step_mem_eulerInvariantDomain`, `leBlanc_step_mem_eulerInvariantDomain`,
   `doubleRarefaction_step_mem_eulerInvariantDomain`).
2. **Unconditional positive time-step existence for 3-stage SSP-RK3 (`Sections 2, 3.4 & 4`)**:
   Uniform wave-speed and spatial-operator bounds on compact subsets of `eulerInvariantDomain`,
   proving `exists_pos_dt_shuOsherRK3_eulerPampa_mem`: for any $\gamma > 1$, $\Delta x > 0$, and
   initial coupled PAMPA state uniformly bounded and separated from vacuum ($\rho \ge \rho_{\min}
   > 0$) and zero internal energy ($e \ge e_{\min} > 0$), there exists $\Delta t_{\max} > 0$ such
   that for all $\Delta t \in [0, \Delta t_{\max}]$, every stage $0 \le i \le 3$ of
   `shuOsherStages` with `eulerPampaRhs γ dx` keeps all cell averages and interface point values
   strictly inside `eulerInvariantDomain`.
3. **End-to-end 3-stage SSP-RK3 Riemann and periodic density-wave benchmarks (`Section 4`)**:
   Piecewise-constant Riemann PAMPA initial-data constructor `riemannInitialData`, general 3-stage
   SSP-RK3 positivity theorem `riemannInitialData_shuOsherRK3_eulerPampa_mem` and specializations
   to Sod, LeBlanc, and double rarefaction, plus the non-constant periodic smooth extreme
   density-wave benchmark $\rho_0(x) = 1 + 0.99 \sin x, v_0 = 1, p_0 = 1, \gamma = 7/5$ on
   $[0, 2\pi]$ (`eulerDensityWaveData`, `eulerDensityWaveData_nonconstant`,
   `eulerDensityWave_shuOsherRK3_positivity_and_conserved`).

## Main declarations

- Benchmark states & single-step theorems: `sodLeftState`, `sodRightState`, `leBlancLeftState`,
  `leBlancRightState`, `doubleRarefactionLeftState`, `doubleRarefactionRightState`,
  `sodLeftState_mem`, `sodRightState_mem`, `leBlancLeftState_mem`, `leBlancRightState_mem`,
  `doubleRarefactionLeftState_mem`, `doubleRarefactionRightState_mem`,
  `riemannBenchmark_step_mem_eulerInvariantDomain`, `sod_step_mem_eulerInvariantDomain`,
  `leBlanc_step_mem_eulerInvariantDomain`, `doubleRarefaction_step_mem_eulerInvariantDomain`.
- Unconditional SSP-RK3 $\Delta t_{\max} > 0$ existence:
  `exists_pos_dt_shuOsherRK3_eulerPampa_mem`.
- End-to-end 3-stage SSP-RK3 benchmarks: `riemannInitialData`,
  `riemannInitialData_shuOsherRK3_eulerPampa_mem`,
  `sod_shuOsherRK3_eulerPampa_mem_eulerInvariantDomain`,
  `leBlanc_shuOsherRK3_eulerPampa_mem_eulerInvariantDomain`,
  `doubleRarefaction_shuOsherRK3_eulerPampa_mem_eulerInvariantDomain`,
  `eulerDensityWaveRho`, `eulerDensityWaveInitialState`, `eulerDensityWaveData`,
  `eulerDensityWaveData_nonconstant`, `eulerDensityWave_shuOsherRK3_positivity_and_conserved`.

## Source correspondence

- Sections 2, 3.4 & 4 (`lines 145, 599` of `PAMPA_blending.tex`, `arXiv:2410.14292v2`):
  `exists_pos_dt_shuOsherRK3_eulerPampa_mem`, `eulerDensityWaveRho`,
  `eulerDensityWaveInitialState`, `eulerDensityWaveData`, `eulerDensityWaveData_nonconstant`,
  `eulerDensityWave_shuOsherRK3_positivity_and_conserved`.
- Subsection 4.2 (`Examples 5, 7 & 8: Sod, LeBlanc, and Double-Rarefaction Riemann problems`,
  `lines 725, 776–785, 818–826, 850–858` of `PAMPA_blending.tex`, `arXiv:2410.14292v2`):
  `sodLeftState`, `sodRightState`, `leBlancLeftState`, `leBlancRightState`,
  `doubleRarefactionLeftState`, `doubleRarefactionRightState`,
  `riemannBenchmark_step_mem_eulerInvariantDomain`, `sod_step_mem_eulerInvariantDomain`,
  `leBlanc_step_mem_eulerInvariantDomain`, `doubleRarefaction_step_mem_eulerInvariantDomain`,
  `riemannInitialData`, `riemannInitialData_shuOsherRK3_eulerPampa_mem`,
  `sod_shuOsherRK3_eulerPampa_mem_eulerInvariantDomain`,
  `leBlanc_shuOsherRK3_eulerPampa_mem_eulerInvariantDomain`,
  `doubleRarefaction_shuOsherRK3_eulerPampa_mem_eulerInvariantDomain`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_14292

open Matrix

/-! ### 1. Riemann Benchmark States and Single-Step Positivity Preservation -/

/-- Left initial conservative state $(\rho, v, p) = (1, 0, 1)$ of the Sod shock-tube Riemann
problem ($\gamma = 7/5$). -/
noncomputable def sodLeftState : Fin 3 → ℝ := eulerStateOfPrimitive (7 / 5) 1 0 1

/-- Right initial conservative state $(\rho, v, p) = (1/8, 0, 1/10)$ of the Sod shock-tube Riemann
problem ($\gamma = 7/5$). -/
noncomputable def sodRightState : Fin 3 → ℝ := eulerStateOfPrimitive (7 / 5) (1 / 8) 0 (1 / 10)

/-- Left initial conservative state $(\rho, v, p) = (1, 0, \frac{1}{10}(\gamma - 1))$ of the
LeBlanc strong shock-tube problem ($\gamma = 7/5$). -/
noncomputable def leBlancLeftState : Fin 3 → ℝ :=
  eulerStateOfPrimitive (7 / 5) 1 0 ((1 / 10) * (7 / 5 - 1))

/-- Right initial conservative state $(\rho, v, p) = (10^{-3}, 0, 10^{-7}(\gamma - 1))$ of the
LeBlanc strong shock-tube problem ($\gamma = 7/5$). -/
noncomputable def leBlancRightState : Fin 3 → ℝ :=
  eulerStateOfPrimitive (7 / 5) (1 / 1000) 0 ((1 / 10000000) * (7 / 5 - 1))

/-- Left initial conservative state $(\rho, v, p) = (1, -2, 2/5)$ of the double-rarefaction
near-vacuum Riemann problem ($\gamma = 5/3$). -/
noncomputable def doubleRarefactionLeftState : Fin 3 → ℝ :=
  eulerStateOfPrimitive (5 / 3) 1 (-2) (2 / 5)

/-- Right initial conservative state $(\rho, v, p) = (1, 2, 2/5)$ of the double-rarefaction
near-vacuum Riemann problem ($\gamma = 5/3$). -/
noncomputable def doubleRarefactionRightState : Fin 3 → ℝ :=
  eulerStateOfPrimitive (5 / 3) 1 2 (2 / 5)

theorem sodLeftState_def : sodLeftState = eulerStateOfPrimitive (7 / 5) 1 0 1 := rfl
theorem sodRightState_def :
    sodRightState = eulerStateOfPrimitive (7 / 5) (1 / 8) 0 (1 / 10) := rfl
theorem leBlancLeftState_def :
    leBlancLeftState = eulerStateOfPrimitive (7 / 5) 1 0 ((1 / 10) * (7 / 5 - 1)) := rfl
theorem leBlancRightState_def :
    leBlancRightState = eulerStateOfPrimitive (7 / 5) (1 / 1000) 0 ((1 / 10000000) * (7 / 5 - 1)) :=
  rfl
theorem doubleRarefactionLeftState_def :
    doubleRarefactionLeftState = eulerStateOfPrimitive (5 / 3) 1 (-2) (2 / 5) := rfl
theorem doubleRarefactionRightState_def :
    doubleRarefactionRightState = eulerStateOfPrimitive (5 / 3) 1 2 (2 / 5) := rfl

/-- The Sod shock-tube left state belongs to `eulerInvariantDomain`. -/
theorem sodLeftState_mem : sodLeftState ∈ eulerInvariantDomain :=
  eulerStateOfPrimitive_mem_eulerInvariantDomain (by norm_num) (by norm_num) (by norm_num) 0

/-- The Sod shock-tube right state belongs to `eulerInvariantDomain`. -/
theorem sodRightState_mem : sodRightState ∈ eulerInvariantDomain :=
  eulerStateOfPrimitive_mem_eulerInvariantDomain (by norm_num) (by norm_num) (by norm_num) 0

/-- The LeBlanc shock-tube left state belongs to `eulerInvariantDomain`. -/
theorem leBlancLeftState_mem : leBlancLeftState ∈ eulerInvariantDomain :=
  eulerStateOfPrimitive_mem_eulerInvariantDomain (by norm_num) (by norm_num) (by norm_num) 0

/-- The LeBlanc shock-tube right state belongs to `eulerInvariantDomain`. -/
theorem leBlancRightState_mem : leBlancRightState ∈ eulerInvariantDomain :=
  eulerStateOfPrimitive_mem_eulerInvariantDomain (by norm_num) (by norm_num) (by norm_num) 0

/-- The double-rarefaction left state belongs to `eulerInvariantDomain`. -/
theorem doubleRarefactionLeftState_mem : doubleRarefactionLeftState ∈ eulerInvariantDomain :=
  eulerStateOfPrimitive_mem_eulerInvariantDomain (by norm_num) (by norm_num) (by norm_num) (-2)

/-- The double-rarefaction right state belongs to `eulerInvariantDomain`. -/
theorem doubleRarefactionRightState_mem : doubleRarefactionRightState ∈ eulerInvariantDomain :=
  eulerStateOfPrimitive_mem_eulerInvariantDomain (by norm_num) (by norm_num) (by norm_num) 2

/-- End-to-end Riemann-interface step positivity theorem for any $(u_L, u_R) \in \mathcal{D}^2$
at $\mathrm{CFL} = 0.2$: both cell-average and point-value updates under the exact Euler BP-PAMPA
scheme remain strictly inside `eulerInvariantDomain` at every $j \in \mathbb{Z}$. -/
theorem riemannBenchmark_step_mem_eulerInvariantDomain {γ : ℝ} (hγ : 1 < γ)
    {uL uR : Fin 3 → ℝ} (huL : uL ∈ eulerInvariantDomain) (huR : uR ∈ eulerInvariantDomain) :
    let u0 : ℤ → Fin 3 → ℝ := fun k ↦ if k < 0 then uL else uR
    let α : ℤ → ℝ := fun k ↦ eulerWaveSpeed γ (u0 (k - 1)) (u0 k)
    let βL : ℤ → ℝ := fun k ↦ eulerWaveSpeed γ (u0 (k - 1)) (u0 k)
    let βR : ℤ → ℝ := fun k ↦ eulerWaveSpeed γ (u0 k) (u0 k)
    let alphaMax := eulerWaveSpeed γ uL uR
    let lam := (1 / 5 : ℝ) / alphaMax
    have hAvg : ∀ k : ℤ, u0 k ∈ eulerInvariantDomain := fun k ↦ by
      dsimp only [u0]; split_ifs <;> assumption
    have hα : ∀ k : ℤ, eulerWaveSpeed γ (u0 (k - 1)) (u0 k) ≤ α k := fun _ ↦ le_rfl
    have hβL : ∀ k : ℤ, eulerWaveSpeed γ (u0 (k - 1)) (u0 k) ≤ βL k := fun _ ↦ le_rfl
    have hβR : ∀ k : ℤ, eulerWaveSpeed γ (u0 k) (u0 k) ≤ βR k := fun _ ↦ le_rfl
    ∀ j : ℤ,
      eulerBlendedAvgStep γ lam α (eulerAvgBlendSeq hγ α u0 u0 hAvg hα) u0 u0 j ∈
          eulerInvariantDomain ∧
        eulerBlendedPtStep γ lam βL βR
            (eulerPtBlendLeftSeq hγ βL u0 u0 hAvg hAvg hβL)
            (eulerPtBlendRightSeq hγ βR u0 u0 hAvg hAvg hβR) u0 u0 j ∈
          eulerInvariantDomain := by
  intro u0 α βL βR alphaMax lam hAvg hα hβL hβR j
  have hmax_pos : 0 < alphaMax := eulerWaveSpeed_pos hγ huL
  have hlam : 0 ≤ lam := div_nonneg (by norm_num) hmax_pos.le
  have hle_max : ∀ a b : ℤ, eulerWaveSpeed γ (u0 a) (u0 b) ≤ alphaMax := fun a b ↦ by
    dsimp only [u0, alphaMax]
    split_ifs
    · exact le_max_of_le_left (by simp [eulerWaveSpeed_def])
    · exact le_rfl
    · rw [eulerWaveSpeed_symm]
    · exact le_max_of_le_right (by simp [eulerWaveSpeed_def])
  have hcfl_avg : lam * (α j + α (j + 1)) < 1 := by
    have hsum : α j + α (j + 1) ≤ 2 * alphaMax := by
      have h1 := hle_max (j - 1) j
      have h2 := hle_max j (j + 1)
      change eulerWaveSpeed γ (u0 (j - 1)) (u0 j) +
          eulerWaveSpeed γ (u0 (j + 1 - 1)) (u0 (j + 1)) ≤ 2 * alphaMax
      rw [add_sub_cancel_right]
      linarith
    calc lam * (α j + α (j + 1)) ≤ ((1 / 5 : ℝ) / alphaMax) * (2 * alphaMax) :=
          mul_le_mul_of_nonneg_left hsum hlam
      _ = 2 / 5 := by field_simp [hmax_pos.ne']
      _ < 1 := by norm_num
  have hcfl_pt : 2 * lam * (βL j + βR j) < 1 := by
    have hsum : βL j + βR j ≤ 2 * alphaMax := by
      have h1 := hle_max (j - 1) j
      have h2 := hle_max j j
      change eulerWaveSpeed γ (u0 (j - 1)) (u0 j) + eulerWaveSpeed γ (u0 j) (u0 j) ≤ 2 * alphaMax
      linarith
    have hprod : 2 * lam * (βL j + βR j) ≤ 2 * ((1 / 5 : ℝ) / alphaMax) * (2 * alphaMax) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    have heq : 2 * ((1 / 5 : ℝ) / alphaMax) * (2 * alphaMax) = 4 / 5 := by
      field_simp [hmax_pos.ne']
      norm_num
    linarith
  exact ⟨eulerBlendedAvgStep_mem_eulerInvariantDomain hγ hAvg hα hlam hcfl_avg,
    eulerBlendedPtStep_mem_eulerInvariantDomain hγ hAvg hAvg hβL hβR hlam hcfl_pt⟩

/-- End-to-end invariant-domain preservation for the Sod shock-tube Riemann initial data at
`CFL = 0.2` ($\gamma = 7/5$). -/
theorem sod_step_mem_eulerInvariantDomain :
    let u0 : ℤ → Fin 3 → ℝ := fun k ↦ if k < 0 then sodLeftState else sodRightState
    let α : ℤ → ℝ := fun k ↦ eulerWaveSpeed (7 / 5) (u0 (k - 1)) (u0 k)
    let βL : ℤ → ℝ := fun k ↦ eulerWaveSpeed (7 / 5) (u0 (k - 1)) (u0 k)
    let βR : ℤ → ℝ := fun k ↦ eulerWaveSpeed (7 / 5) (u0 k) (u0 k)
    let lam := (1 / 5 : ℝ) / eulerWaveSpeed (7 / 5) sodLeftState sodRightState
    have hAvg : ∀ k : ℤ, u0 k ∈ eulerInvariantDomain := fun k ↦ by
      dsimp only [u0]; split_ifs
      · exact sodLeftState_mem
      · exact sodRightState_mem
    have hα : ∀ k : ℤ, eulerWaveSpeed (7 / 5) (u0 (k - 1)) (u0 k) ≤ α k := fun _ ↦ le_rfl
    have hβL : ∀ k : ℤ, eulerWaveSpeed (7 / 5) (u0 (k - 1)) (u0 k) ≤ βL k := fun _ ↦ le_rfl
    have hβR : ∀ k : ℤ, eulerWaveSpeed (7 / 5) (u0 k) (u0 k) ≤ βR k := fun _ ↦ le_rfl
    ∀ j : ℤ,
      eulerBlendedAvgStep (7 / 5) lam α
          (eulerAvgBlendSeq (by norm_num) α u0 u0 hAvg hα) u0 u0 j ∈ eulerInvariantDomain ∧
        eulerBlendedPtStep (7 / 5) lam βL βR
            (eulerPtBlendLeftSeq (by norm_num) βL u0 u0 hAvg hAvg hβL)
            (eulerPtBlendRightSeq (by norm_num) βR u0 u0 hAvg hAvg hβR) u0 u0 j ∈
          eulerInvariantDomain :=
  riemannBenchmark_step_mem_eulerInvariantDomain (by norm_num) sodLeftState_mem sodRightState_mem

/-- End-to-end invariant-domain preservation for the LeBlanc strong shock-tube initial data at
`CFL = 0.2` ($\gamma = 7/5$). -/
theorem leBlanc_step_mem_eulerInvariantDomain :
    let u0 : ℤ → Fin 3 → ℝ := fun k ↦ if k < 0 then leBlancLeftState else leBlancRightState
    let α : ℤ → ℝ := fun k ↦ eulerWaveSpeed (7 / 5) (u0 (k - 1)) (u0 k)
    let βL : ℤ → ℝ := fun k ↦ eulerWaveSpeed (7 / 5) (u0 (k - 1)) (u0 k)
    let βR : ℤ → ℝ := fun k ↦ eulerWaveSpeed (7 / 5) (u0 k) (u0 k)
    let lam := (1 / 5 : ℝ) / eulerWaveSpeed (7 / 5) leBlancLeftState leBlancRightState
    have hAvg : ∀ k : ℤ, u0 k ∈ eulerInvariantDomain := fun k ↦ by
      dsimp only [u0]; split_ifs
      · exact leBlancLeftState_mem
      · exact leBlancRightState_mem
    have hα : ∀ k : ℤ, eulerWaveSpeed (7 / 5) (u0 (k - 1)) (u0 k) ≤ α k := fun _ ↦ le_rfl
    have hβL : ∀ k : ℤ, eulerWaveSpeed (7 / 5) (u0 (k - 1)) (u0 k) ≤ βL k := fun _ ↦ le_rfl
    have hβR : ∀ k : ℤ, eulerWaveSpeed (7 / 5) (u0 k) (u0 k) ≤ βR k := fun _ ↦ le_rfl
    ∀ j : ℤ,
      eulerBlendedAvgStep (7 / 5) lam α
          (eulerAvgBlendSeq (by norm_num) α u0 u0 hAvg hα) u0 u0 j ∈ eulerInvariantDomain ∧
        eulerBlendedPtStep (7 / 5) lam βL βR
            (eulerPtBlendLeftSeq (by norm_num) βL u0 u0 hAvg hAvg hβL)
            (eulerPtBlendRightSeq (by norm_num) βR u0 u0 hAvg hAvg hβR) u0 u0 j ∈
          eulerInvariantDomain :=
  riemannBenchmark_step_mem_eulerInvariantDomain (by norm_num) leBlancLeftState_mem
    leBlancRightState_mem

/-- End-to-end invariant-domain preservation for the double-rarefaction near-vacuum initial data at
`CFL = 0.2` ($\gamma = 5/3$). -/
theorem doubleRarefaction_step_mem_eulerInvariantDomain :
    let u0 : ℤ → Fin 3 → ℝ :=
      fun k ↦ if k < 0 then doubleRarefactionLeftState else doubleRarefactionRightState
    let α : ℤ → ℝ := fun k ↦ eulerWaveSpeed (5 / 3) (u0 (k - 1)) (u0 k)
    let βL : ℤ → ℝ := fun k ↦ eulerWaveSpeed (5 / 3) (u0 (k - 1)) (u0 k)
    let βR : ℤ → ℝ := fun k ↦ eulerWaveSpeed (5 / 3) (u0 k) (u0 k)
    let lam := (1 / 5 : ℝ) / eulerWaveSpeed (5 / 3) doubleRarefactionLeftState
      doubleRarefactionRightState
    have hAvg : ∀ k : ℤ, u0 k ∈ eulerInvariantDomain := fun k ↦ by
      dsimp only [u0]; split_ifs
      · exact doubleRarefactionLeftState_mem
      · exact doubleRarefactionRightState_mem
    have hα : ∀ k : ℤ, eulerWaveSpeed (5 / 3) (u0 (k - 1)) (u0 k) ≤ α k := fun _ ↦ le_rfl
    have hβL : ∀ k : ℤ, eulerWaveSpeed (5 / 3) (u0 (k - 1)) (u0 k) ≤ βL k := fun _ ↦ le_rfl
    have hβR : ∀ k : ℤ, eulerWaveSpeed (5 / 3) (u0 k) (u0 k) ≤ βR k := fun _ ↦ le_rfl
    ∀ j : ℤ,
      eulerBlendedAvgStep (5 / 3) lam α
          (eulerAvgBlendSeq (by norm_num) α u0 u0 hAvg hα) u0 u0 j ∈ eulerInvariantDomain ∧
        eulerBlendedPtStep (5 / 3) lam βL βR
            (eulerPtBlendLeftSeq (by norm_num) βL u0 u0 hAvg hAvg hβL)
            (eulerPtBlendRightSeq (by norm_num) βR u0 u0 hAvg hAvg hβR) u0 u0 j ∈
          eulerInvariantDomain :=
  riemannBenchmark_step_mem_eulerInvariantDomain (by norm_num) doubleRarefactionLeftState_mem
    doubleRarefactionRightState_mem

/-! ### 2. Unconditional Positive Time-Step Existence for 3-Stage SSP-RK3 -/

private def InCompactEulerBox (r e B : ℝ) (w : Fin 3 → ℝ) : Prop :=
  r ≤ w 0 ∧ e ≤ eulerInternalEnergy w ∧ ∀ i : Fin 3, |w i| ≤ B

private def StateInBox (r e B : ℝ) (u : (ℤ → Fin 3 → ℝ) × (ℤ → Fin 3 → ℝ)) : Prop :=
  (∀ k : ℤ, InCompactEulerBox r e B (u.1 k)) ∧ (∀ k : ℤ, InCompactEulerBox r e B (u.2 k))

private theorem mem_of_inCompactEulerBox {r e B : ℝ} (hr : 0 < r) (he : 0 < e) {w : Fin 3 → ℝ}
    (hw : InCompactEulerBox r e B w) : w ∈ eulerInvariantDomain := by
  rw [mem_eulerInvariantDomain_iff]; exact ⟨lt_of_lt_of_le hr hw.1, lt_of_lt_of_le he hw.2.1⟩

private theorem sqrt_le_one_add {y : ℝ} (hy : 0 ≤ y) : Real.sqrt y ≤ 1 + y :=
  Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩

private theorem inCompactEulerBox_convex {r e B a b : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) {u v : Fin 3 → ℝ} (hu : InCompactEulerBox r e B u)
    (hv : InCompactEulerBox r e B v) : InCompactEulerBox r e B (a • u + b • v) := by
  have hw0 : r ≤ (a • u + b • v) 0 := by
    change r ≤ a * u 0 + b * v 0
    calc r = a * r + b * r := by rw [← add_mul, hab, one_mul]
      _ ≤ a * u 0 + b * v 0 :=
        add_le_add (mul_le_mul_of_nonneg_left hu.1 ha) (mul_le_mul_of_nonneg_left hv.1 hb)
  have hu0 : 0 < u 0 := lt_of_lt_of_le hr hu.1
  have hv0 : 0 < v 0 := lt_of_lt_of_le hr hv.1
  have hw0_pos : 0 < (a • u + b • v) 0 := lt_of_lt_of_le hr hw0
  refine ⟨hw0, ?_, fun i ↦ ?_⟩
  · set ν := eulerVelocity (a • u + b • v)
    have hgu : e ≤ u ⬝ᵥ gqlNormal ν := by
      rw [dotProduct_gqlNormal_eq_internalEnergy_add hu0.ne' ν]
      exact le_trans hu.2.1 (le_add_of_nonneg_right (mul_nonneg (by linarith) (sq_nonneg _)))
    have hgv : e ≤ v ⬝ᵥ gqlNormal ν := by
      rw [dotProduct_gqlNormal_eq_internalEnergy_add hv0.ne' ν]
      exact le_trans hv.2.1 (le_add_of_nonneg_right (mul_nonneg (by linarith) (sq_nonneg _)))
    have hgw := dotProduct_gqlNormal_eq_internalEnergy_add hw0_pos.ne' ν
    rw [sub_self, sq, mul_zero, mul_zero, add_zero] at hgw
    rw [← hgw, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    calc e = a * e + b * e := by rw [← add_mul, hab, one_mul]
      _ ≤ a * (u ⬝ᵥ gqlNormal ν) + b * (v ⬝ᵥ gqlNormal ν) :=
        add_le_add (mul_le_mul_of_nonneg_left hgu ha) (mul_le_mul_of_nonneg_left hgv hb)
  · change |a * u i + b * v i| ≤ B
    calc |a * u i + b * v i| ≤ |a * u i| + |b * v i| := abs_add_le _ _
      _ = a * |u i| + b * |v i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * B + b * B := add_le_add (mul_le_mul_of_nonneg_left (hu.2.2 i) ha)
          (mul_le_mul_of_nonneg_left (hv.2.2 i) hb)
      _ = B := by rw [← add_mul, hab, one_mul]

private noncomputable def boxWaveSpeedBound (γ r B : ℝ) : ℝ :=
  B / r + (1 + γ * ((γ - 1) * B) / r)

private theorem boxWaveSpeedBound_pos {γ r B : ℝ} (hγ : 1 < γ) (hr : 0 < r) (hB : 0 ≤ B) :
    0 < boxWaveSpeedBound γ r B := by
  unfold boxWaveSpeedBound
  have h1 : 0 ≤ B / r := div_nonneg hB hr.le
  have h2 : 0 ≤ γ * ((γ - 1) * B) / r := div_nonneg (mul_nonneg (by linarith)
    (mul_nonneg (by linarith) hB)) hr.le
  linarith

private theorem abs_vel_add_sound_le_boxWaveSpeedBound {γ r e B : ℝ} (hγ : 1 < γ) (hr : 0 < r)
    (he : 0 < e) {w : Fin 3 → ℝ} (hw : InCompactEulerBox r e B w) :
    |eulerVelocity w| + eulerSoundSpeed γ w ≤ boxWaveSpeedBound γ r B := by
  have hw0 : 0 < w 0 := lt_of_lt_of_le hr hw.1
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hw.2.2 0)
  have hv : |eulerVelocity w| ≤ B / r := by
    rw [eulerVelocity_def, abs_div, abs_of_pos hw0]
    exact div_le_div₀ hB (hw.2.2 1) hr hw.1
  have he_hi : eulerInternalEnergy w ≤ B := by
    rw [eulerInternalEnergy_def]
    have hsq : 0 ≤ w 1 ^ 2 / (2 * w 0) := div_nonneg (sq_nonneg _) (by linarith)
    linarith [le_abs_self (w 2), hw.2.2 2]
  have hp_nn : 0 ≤ eulerPressure γ w := by
    rw [eulerPressure_def]; exact mul_nonneg (by linarith) (le_trans he.le hw.2.1)
  have hp_hi : eulerPressure γ w ≤ (γ - 1) * B := by
    rw [eulerPressure_def]; exact mul_le_mul_of_nonneg_left he_hi (by linarith)
  have harg_nn : 0 ≤ γ * eulerPressure γ w / w 0 :=
    div_nonneg (mul_nonneg (by linarith) hp_nn) hw0.le
  have harg_hi : γ * eulerPressure γ w / w 0 ≤ γ * ((γ - 1) * B) / r :=
    div_le_div₀ (mul_nonneg (by linarith) (mul_nonneg (by linarith) hB))
      (mul_le_mul_of_nonneg_left hp_hi (by linarith)) hr hw.1
  have hc : eulerSoundSpeed γ w ≤ 1 + γ * ((γ - 1) * B) / r := by
    rw [eulerSoundSpeed_def]; exact le_trans (sqrt_le_one_add harg_nn) (by linarith)
  unfold boxWaveSpeedBound; linarith

private theorem eulerWaveSpeed_le_box {γ r e B : ℝ} (hγ : 1 < γ) (hr : 0 < r) (he : 0 < e)
    {uL uR : Fin 3 → ℝ} (huL : InCompactEulerBox r e B uL) (huR : InCompactEulerBox r e B uR) :
    eulerWaveSpeed γ uL uR ≤ boxWaveSpeedBound γ r B := by
  rw [eulerWaveSpeed_def]
  exact max_le (abs_vel_add_sound_le_boxWaveSpeedBound hγ hr he huL)
    (abs_vel_add_sound_le_boxWaveSpeedBound hγ hr he huR)

private noncomputable def boxFluxBound (γ r B : ℝ) : ℝ :=
  B + B ^ 2 / r + (γ - 1) * B + B * (γ * B) / r

private theorem abs_eulerFlux_le_box {γ r e B : ℝ} (hγ : 1 < γ) (hr : 0 < r) (he : 0 < e)
    {w : Fin 3 → ℝ} (hw : InCompactEulerBox r e B w) (i : Fin 3) :
    |eulerFlux γ w i| ≤ boxFluxBound γ r B := by
  have hw0 : 0 < w 0 := lt_of_lt_of_le hr hw.1
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hw.2.2 0)
  have he_hi : eulerInternalEnergy w ≤ B := by
    rw [eulerInternalEnergy_def]
    linarith [div_nonneg (sq_nonneg (w 1)) (show (0 : ℝ) ≤ 2 * w 0 by linarith),
      le_abs_self (w 2), hw.2.2 2]
  have hp_nn : 0 ≤ eulerPressure γ w := by
    rw [eulerPressure_def]; exact mul_nonneg (by linarith) (le_trans he.le hw.2.1)
  have hp_hi : eulerPressure γ w ≤ (γ - 1) * B := by
    rw [eulerPressure_def]; exact mul_le_mul_of_nonneg_left he_hi (by linarith)
  have h1_nn : 0 ≤ B ^ 2 / r := div_nonneg (sq_nonneg _) hr.le
  have h2_nn : 0 ≤ (γ - 1) * B := mul_nonneg (by linarith) hB
  have h3_nn : 0 ≤ B * (γ * B) / r :=
    div_nonneg (mul_nonneg hB (mul_nonneg (by linarith) hB)) hr.le
  unfold boxFluxBound
  fin_cases i <;> dsimp only [Fin.reduceFinMk]
  · rw [eulerFlux_zero]; linarith [hw.2.2 1]
  · rw [eulerFlux_one]
    have hq : w 1 ^ 2 / w 0 ≤ B ^ 2 / r := by
      have hsq : w 1 ^ 2 ≤ B ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hw.2.2 1) 2
      exact div_le_div₀ (sq_nonneg _) hsq hr hw.1
    calc |w 1 ^ 2 / w 0 + eulerPressure γ w|
        ≤ |w 1 ^ 2 / w 0| + |eulerPressure γ w| := abs_add_le _ _
      _ = w 1 ^ 2 / w 0 + eulerPressure γ w := by
          rw [abs_of_nonneg (div_nonneg (sq_nonneg _) hw0.le), abs_of_nonneg hp_nn]
      _ ≤ B + B ^ 2 / r + (γ - 1) * B + B * (γ * B) / r := by linarith
  · rw [eulerFlux_two, abs_div, abs_mul, abs_of_pos hw0]
    have hEp : |w 2 + eulerPressure γ w| ≤ γ * B := by
      calc |w 2 + eulerPressure γ w| ≤ |w 2| + |eulerPressure γ w| := abs_add_le _ _
        _ = |w 2| + eulerPressure γ w := by rw [abs_of_nonneg hp_nn]
        _ ≤ B + (γ - 1) * B := add_le_add (hw.2.2 2) hp_hi
        _ = γ * B := by ring
    have hnum : |w 1| * |w 2 + eulerPressure γ w| ≤ B * (γ * B) :=
      mul_le_mul (hw.2.2 1) hEp (abs_nonneg _) hB
    have hdiv : |w 1| * |w 2 + eulerPressure γ w| / w 0 ≤ B * (γ * B) / r :=
      div_le_div₀ (mul_nonneg hB (mul_nonneg (by linarith) hB)) hnum hr hw.1
    linarith

private noncomputable def boxRightEigBound (γ r B : ℝ) : ℝ :=
  1 + boxWaveSpeedBound γ r B + γ * B / r + (B / r) * boxWaveSpeedBound γ r B + (B / r) ^ 2

private theorem abs_rightEig_le_box {γ r e B : ℝ} (hγ : 1 < γ) (hr : 0 < r) (he : 0 < e)
    {w : Fin 3 → ℝ} (hw : InCompactEulerBox r e B w) (i m : Fin 3) :
    |eulerRightEigenvectors γ w i m| ≤ boxRightEigBound γ r B := by
  have hw0 : 0 < w 0 := lt_of_lt_of_le hr hw.1
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hw.2.2 0)
  have hvc := abs_vel_add_sound_le_boxWaveSpeedBound hγ hr he hw
  have hc_nn : 0 ≤ eulerSoundSpeed γ w := by rw [eulerSoundSpeed_def]; exact Real.sqrt_nonneg _
  have hv : |eulerVelocity w| ≤ B / r := by
    rw [eulerVelocity_def, abs_div, abs_of_pos hw0]; exact div_le_div₀ hB (hw.2.2 1) hr hw.1
  have he_hi : eulerInternalEnergy w ≤ B := by
    rw [eulerInternalEnergy_def]
    linarith [div_nonneg (sq_nonneg (w 1)) (show (0 : ℝ) ≤ 2 * w 0 by linarith),
      le_abs_self (w 2), hw.2.2 2]
  have hp_nn : 0 ≤ eulerPressure γ w := by
    rw [eulerPressure_def]; exact mul_nonneg (by linarith) (le_trans he.le hw.2.1)
  have hp_hi : eulerPressure γ w ≤ (γ - 1) * B := by
    rw [eulerPressure_def]; exact mul_le_mul_of_nonneg_left he_hi (by linarith)
  have hH : |eulerEnthalpy γ w| ≤ γ * B / r := by
    rw [eulerEnthalpy_def, abs_div, abs_of_pos hw0]
    have hEp : |w 2 + eulerPressure γ w| ≤ γ * B := by
      calc |w 2 + eulerPressure γ w| ≤ |w 2| + eulerPressure γ w := by
            simpa [abs_of_nonneg hp_nn] using abs_add_le (w 2) (eulerPressure γ w)
        _ ≤ B + (γ - 1) * B := add_le_add (hw.2.2 2) hp_hi
        _ = γ * B := by ring
    exact div_le_div₀ (mul_nonneg (by linarith) hB) hEp hr hw.1
  have hvmc : |eulerVelocity w * eulerSoundSpeed γ w| ≤ (B / r) * boxWaveSpeedBound γ r B := by
    rw [abs_mul, abs_of_nonneg hc_nn]
    exact mul_le_mul hv (by linarith [abs_nonneg (eulerVelocity w)]) hc_nn (div_nonneg hB hr.le)
  have hv2 : |eulerVelocity w ^ 2 / 2| ≤ (B / r) ^ 2 := by
    rw [abs_of_nonneg (by positivity), ← sq_abs]
    have hsq : |eulerVelocity w| ^ 2 ≤ (B / r) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hv 2
    linarith [sq_nonneg (B / r)]
  have hW_nn := (boxWaveSpeedBound_pos hγ hr hB).le
  have hH_nn : 0 ≤ γ * B / r := div_nonneg (mul_nonneg (by linarith) hB) hr.le
  have hP_nn : 0 ≤ (B / r) * boxWaveSpeedBound γ r B := mul_nonneg (div_nonneg hB hr.le) hW_nn
  have hS_nn : 0 ≤ (B / r) ^ 2 := sq_nonneg _
  rw [eulerRightEigenvectors_def]; unfold boxRightEigBound
  fin_cases i <;> fin_cases m <;> dsimp only [Fin.reduceFinMk]
  · change |(1 : ℝ)| ≤ _; rw [abs_one]; linarith
  · change |(1 : ℝ)| ≤ _; rw [abs_one]; linarith
  · change |(1 : ℝ)| ≤ _; rw [abs_one]; linarith
  · change |eulerVelocity w - eulerSoundSpeed γ w| ≤ _
    have : |eulerVelocity w - eulerSoundSpeed γ w| ≤ |eulerVelocity w| + eulerSoundSpeed γ w := by
      simpa [abs_of_nonneg hc_nn] using abs_sub (eulerVelocity w) (eulerSoundSpeed γ w)
    linarith
  · change |eulerVelocity w| ≤ _; linarith [abs_nonneg (eulerVelocity w)]
  · change |eulerVelocity w + eulerSoundSpeed γ w| ≤ _
    have : |eulerVelocity w + eulerSoundSpeed γ w| ≤ |eulerVelocity w| + eulerSoundSpeed γ w := by
      simpa [abs_of_nonneg hc_nn] using abs_add_le (eulerVelocity w) (eulerSoundSpeed γ w)
    linarith
  · change |eulerEnthalpy γ w - eulerVelocity w * eulerSoundSpeed γ w| ≤ _
    linarith [abs_sub (eulerEnthalpy γ w) (eulerVelocity w * eulerSoundSpeed γ w)]
  · change |eulerVelocity w ^ 2 / 2| ≤ _; linarith
  · change |eulerEnthalpy γ w + eulerVelocity w * eulerSoundSpeed γ w| ≤ _
    linarith [abs_add_le (eulerEnthalpy γ w) (eulerVelocity w * eulerSoundSpeed γ w)]

private noncomputable def boxLeftEigBound (γ r e B : ℝ) : ℝ :=
  let b1Max := B / (γ * e)
  let cInvMax := 1 + B / (γ * ((γ - 1) * e))
  1 + b1Max * (B / r) ^ 2 + (B / r) * cInvMax + b1Max * (B / r) + cInvMax + b1Max

private theorem abs_leftEig_le_box {γ r e B : ℝ} (hγ : 1 < γ) (hr : 0 < r) (he : 0 < e)
    {w : Fin 3 → ℝ} (hw : InCompactEulerBox r e B w) (i m : Fin 3) :
    |eulerLeftEigenvectors γ w i m| ≤ boxLeftEigBound γ r e B := by
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hγ_pos : 0 < γ := by linarith
  have hw0 : 0 < w 0 := lt_of_lt_of_le hr hw.1
  have hB_pos : 0 < B := lt_of_lt_of_le hw0 (le_trans (le_abs_self _) (hw.2.2 0))
  have hv : |eulerVelocity w| ≤ B / r := by
    rw [eulerVelocity_def, abs_div, abs_of_pos hw0]
    exact div_le_div₀ hB_pos.le (hw.2.2 1) hr hw.1
  have hw_mem := mem_of_inCompactEulerBox hr he hw
  have hc_pos := eulerSoundSpeed_pos hγ hw_mem
  have hc2_lo : γ * ((γ - 1) * e) / B ≤ eulerSoundSpeed γ w ^ 2 := by
    rw [sq_eulerSoundSpeed hγ hw_mem, eulerPressure_def]
    have he_w : 0 ≤ eulerInternalEnergy w := le_trans he.le hw.2.1
    have hnum : γ * ((γ - 1) * e) ≤ γ * ((γ - 1) * eulerInternalEnergy w) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw.2.1 hγ1.le) hγ_pos.le
    exact div_le_div₀ (by positivity) hnum hw0 (le_trans (le_abs_self _) (hw.2.2 0))
  have hlo_pos : 0 < γ * ((γ - 1) * e) / B := by positivity
  have hb1_nn : 0 ≤ (γ - 1) / eulerSoundSpeed γ w ^ 2 := div_nonneg hγ1.le (sq_nonneg _)
  have hb1_hi : (γ - 1) / eulerSoundSpeed γ w ^ 2 ≤ B / (γ * e) := by
    have h1 : (γ - 1) / eulerSoundSpeed γ w ^ 2 ≤ (γ - 1) / (γ * ((γ - 1) * e) / B) :=
      div_le_div_of_nonneg_left hγ1.le hlo_pos hc2_lo
    have h2 : (γ - 1) / (γ * ((γ - 1) * e) / B) = B / (γ * e) := by
      field_simp [hγ1.ne', hγ_pos.ne', he.ne', hB_pos.ne']
    linarith
  have hc_inv : 1 / eulerSoundSpeed γ w ≤ 1 + B / (γ * ((γ - 1) * e)) := by
    have hsq_inv : 1 / eulerSoundSpeed γ w ^ 2 ≤ B / (γ * ((γ - 1) * e)) := by
      have h1 := one_div_le_one_div_of_le hlo_pos hc2_lo
      rwa [one_div_div] at h1
    have hrw : 1 / eulerSoundSpeed γ w = Real.sqrt (1 / eulerSoundSpeed γ w ^ 2) := by
      rw [one_div, one_div, Real.sqrt_inv, Real.sqrt_sq hc_pos.le]
    rw [hrw]; exact le_trans (sqrt_le_one_add (by positivity)) (by linarith)
  set b1 := (γ - 1) / eulerSoundSpeed γ w ^ 2
  set b2 := b1 * eulerVelocity w ^ 2 / 2
  set b1Max := B / (γ * e)
  set cInvMax := 1 + B / (γ * ((γ - 1) * e))
  have hb1M_nn : 0 ≤ b1Max := by positivity
  have hcIM_nn : 0 ≤ cInvMax := by positivity
  have hb2_nn : 0 ≤ b2 := div_nonneg (mul_nonneg hb1_nn (sq_nonneg _)) (by norm_num)
  have hb2_hi : b2 ≤ b1Max * (B / r) ^ 2 := by
    have hv2 : eulerVelocity w ^ 2 ≤ (B / r) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hv 2
    have hm : b1 * eulerVelocity w ^ 2 ≤ b1Max * (B / r) ^ 2 :=
      mul_le_mul hb1_hi hv2 (sq_nonneg _) hb1M_nn
    dsimp only [b2]; linarith [mul_nonneg hb1M_nn (sq_nonneg (B / r))]
  have hvc_inv : |eulerVelocity w / eulerSoundSpeed γ w| ≤ (B / r) * cInvMax := by
    rw [div_eq_mul_one_div, abs_mul, abs_of_pos (one_div_pos.mpr hc_pos)]
    exact mul_le_mul hv hc_inv (by positivity) (div_nonneg hB_pos.le hr.le)
  have hb1v : |b1 * eulerVelocity w| ≤ b1Max * (B / r) := by
    rw [abs_mul, abs_of_nonneg hb1_nn]
    exact mul_le_mul hb1_hi hv (abs_nonneg _) hb1M_nn
  have h01 : 0 ≤ b1Max * (B / r) ^ 2 := mul_nonneg hb1M_nn (sq_nonneg _)
  have h02 : 0 ≤ (B / r) * cInvMax := mul_nonneg (div_nonneg hB_pos.le hr.le) hcIM_nn
  have h03 : 0 ≤ b1Max * (B / r) := mul_nonneg hb1M_nn (div_nonneg hB_pos.le hr.le)
  rw [eulerLeftEigenvectors_def]; unfold boxLeftEigBound
  fin_cases i <;> fin_cases m <;> dsimp only [Fin.reduceFinMk]
  · change |(b2 + eulerVelocity w / eulerSoundSpeed γ w) / 2| ≤ _
    rw [abs_div, abs_of_pos (zero_lt_two' ℝ)]
    have h := abs_add_le b2 (eulerVelocity w / eulerSoundSpeed γ w)
    rw [abs_of_nonneg hb2_nn] at h; linarith
  · change |-(b1 * eulerVelocity w + 1 / eulerSoundSpeed γ w) / 2| ≤ _
    rw [neg_div, abs_neg, abs_div, abs_of_pos (zero_lt_two' ℝ)]
    have h := abs_add_le (b1 * eulerVelocity w) (1 / eulerSoundSpeed γ w)
    rw [abs_of_pos (one_div_pos.mpr hc_pos)] at h; linarith
  · change |b1 / 2| ≤ _
    rw [abs_div, abs_of_nonneg hb1_nn, abs_of_pos (zero_lt_two' ℝ)]; linarith
  · change |1 - b2| ≤ _
    have h := abs_sub (1 : ℝ) b2; rw [abs_one, abs_of_nonneg hb2_nn] at h; linarith
  · change |b1 * eulerVelocity w| ≤ _; linarith
  · change |-b1| ≤ _; rw [abs_neg, abs_of_nonneg hb1_nn]; linarith
  · change |(b2 - eulerVelocity w / eulerSoundSpeed γ w) / 2| ≤ _
    rw [abs_div, abs_of_pos (zero_lt_two' ℝ)]
    have h := abs_sub b2 (eulerVelocity w / eulerSoundSpeed γ w)
    rw [abs_of_nonneg hb2_nn] at h; linarith
  · change |-(b1 * eulerVelocity w - 1 / eulerSoundSpeed γ w) / 2| ≤ _
    rw [neg_div, abs_neg, abs_div, abs_of_pos (zero_lt_two' ℝ)]
    have h := abs_sub (b1 * eulerVelocity w) (1 / eulerSoundSpeed γ w)
    rw [abs_of_pos (one_div_pos.mpr hc_pos)] at h; linarith
  · change |b1 / 2| ≤ _
    rw [abs_div, abs_of_nonneg hb1_nn, abs_of_pos (zero_lt_two' ℝ)]; linarith

private theorem abs_mulVec_le_of_entry_bound {M K : ℝ} (hM : 0 ≤ M)
    {A : Matrix (Fin 3) (Fin 3) ℝ} {z : Fin 3 → ℝ}
    (hA : ∀ i m : Fin 3, |A i m| ≤ M) (hz : ∀ m : Fin 3, |z m| ≤ K) (i : Fin 3) :
    |(A *ᵥ z) i| ≤ 3 * M * K := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hterm : ∀ m : Fin 3, |A i m * z m| ≤ M * K := fun m ↦ by
    rw [abs_mul]; exact mul_le_mul (hA i m) (hz m) (abs_nonneg _) hM
  have h01 := abs_add_le (A i 0 * z 0) (A i 1 * z 1)
  have h012 := abs_add_le (A i 0 * z 0 + A i 1 * z 1) (A i 2 * z 2)
  linarith [hterm 0, hterm 1, hterm 2]

private noncomputable def boxHoResBound (γ r e B : ℝ) : ℝ :=
  54 * boxRightEigBound γ r B * boxWaveSpeedBound γ r B * boxLeftEigBound γ r e B * B

private theorem abs_hoRes_le_box {γ r e B : ℝ} (hγ : 1 < γ) (hr : 0 < r) (he : 0 < e)
    {u : (ℤ → Fin 3 → ℝ) × (ℤ → Fin 3 → ℝ)} (hu : StateInBox r e B u) (j : ℤ) (i : Fin 3) :
    |eulerHoResRight γ u.1 u.2 j i| ≤ boxHoResBound γ r e B ∧
      |eulerHoResLeft γ u.1 u.2 j i| ≤ boxHoResBound γ r e B := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) ((hu.2 j).2.2 0)
  have hR_nn : 0 ≤ boxRightEigBound γ r B :=
    le_trans (abs_nonneg _) (abs_rightEig_le_box hγ hr he (hu.2 j) 0 0)
  have hL_nn : 0 ≤ boxLeftEigBound γ r e B :=
    le_trans (abs_nonneg _) (abs_leftEig_le_box hγ hr he (hu.2 j) 0 0)
  have hW_nn := (boxWaveSpeedBound_pos hγ hr hB).le
  have heig : ∀ m : Fin 3, |eulerEigenvalues γ (u.2 j) m| ≤ boxWaveSpeedBound γ r B := fun m ↦ by
    have hsup := abs_velocity_add_soundSpeed_eq_sup_eigenvalues hγ
      (mem_of_inCompactEulerBox hr he (hu.2 j))
    have hhi := abs_vel_add_sound_le_boxWaveSpeedBound hγ hr he (hu.2 j)
    rw [hsup] at hhi
    fin_cases m <;> dsimp only [Fin.reduceFinMk]
    · exact le_trans (le_max_left _ _) hhi
    · exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hhi
    · exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hhi
  have hzR : ∀ m : Fin 3, |(u.2 (j - 1) - (3 : ℝ) • u.1 (j - 1) + (2 : ℝ) • u.2 j) m| ≤ 6 * B :=
    fun m ↦ by
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have ha1 := abs_add_le (u.2 (j - 1) m - 3 * u.1 (j - 1) m) (2 * u.2 j m)
      have ha2 := abs_sub (u.2 (j - 1) m) (3 * u.1 (j - 1) m)
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at ha1
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)] at ha2
      linarith [(hu.2 (j - 1)).2.2 m, (hu.1 (j - 1)).2.2 m, (hu.2 j).2.2 m]
  have hzL : ∀ m : Fin 3, |(-(2 : ℝ) • u.2 j + (3 : ℝ) • u.1 j - u.2 (j + 1)) m| ≤ 6 * B :=
    fun m ↦ by
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have ha1 := abs_sub (-2 * u.2 j m + 3 * u.1 j m) (u.2 (j + 1) m)
      have ha2 := abs_add_le (-2 * u.2 j m) (3 * u.1 j m)
      rw [abs_mul, abs_mul, show |(-2 : ℝ)| = 2 by norm_num,
        show |(3 : ℝ)| = 3 by norm_num] at ha2
      linarith [(hu.2 j).2.2 m, (hu.1 j).2.2 m, (hu.2 (j + 1)).2.2 m]
  have hJp : ∀ p q : Fin 3, |eulerJacobianPos γ (u.2 j) p q| ≤
      3 * (boxRightEigBound γ r B * boxWaveSpeedBound γ r B) * boxLeftEigBound γ r e B := by
    intro p q; rw [eulerJacobianPos_def, Matrix.mul_apply, Fin.sum_univ_three]
    have hRD : ∀ m : Fin 3,
        |(eulerRightEigenvectors γ (u.2 j) *
            Matrix.diagonal (fun k ↦ posPart (eulerEigenvalues γ (u.2 j) k))) p m| ≤
          boxRightEigBound γ r B * boxWaveSpeedBound γ r B := fun m ↦ by
      rw [Matrix.mul_diagonal, abs_mul]
      have hp : |posPart (eulerEigenvalues γ (u.2 j) m)| ≤ boxWaveSpeedBound γ r B := by
        rw [posPart_def, abs_of_nonneg (le_max_right _ 0)]
        exact max_le (le_trans (le_abs_self _) (heig m)) hW_nn
      exact mul_le_mul (abs_rightEig_le_box hγ hr he (hu.2 j) p m) hp (abs_nonneg _) hR_nn
    have ht : ∀ m : Fin 3, |(eulerRightEigenvectors γ (u.2 j) *
          Matrix.diagonal (fun k ↦ posPart (eulerEigenvalues γ (u.2 j) k))) p m *
        eulerLeftEigenvectors γ (u.2 j) m q| ≤
        (boxRightEigBound γ r B * boxWaveSpeedBound γ r B) * boxLeftEigBound γ r e B := fun m ↦ by
      rw [abs_mul]
      exact mul_le_mul (hRD m) (abs_leftEig_le_box hγ hr he (hu.2 j) m q) (abs_nonneg _)
        (mul_nonneg hR_nn hW_nn)
    have ha1 := abs_add_le
      ((eulerRightEigenvectors γ (u.2 j) *
        Matrix.diagonal (fun k ↦ posPart (eulerEigenvalues γ (u.2 j) k))) p 0 *
        eulerLeftEigenvectors γ (u.2 j) 0 q)
      ((eulerRightEigenvectors γ (u.2 j) *
        Matrix.diagonal (fun k ↦ posPart (eulerEigenvalues γ (u.2 j) k))) p 1 *
        eulerLeftEigenvectors γ (u.2 j) 1 q)
    have ha2 := abs_add_le
      ((eulerRightEigenvectors γ (u.2 j) *
        Matrix.diagonal (fun k ↦ posPart (eulerEigenvalues γ (u.2 j) k))) p 0 *
        eulerLeftEigenvectors γ (u.2 j) 0 q +
      (eulerRightEigenvectors γ (u.2 j) *
        Matrix.diagonal (fun k ↦ posPart (eulerEigenvalues γ (u.2 j) k))) p 1 *
        eulerLeftEigenvectors γ (u.2 j) 1 q)
      ((eulerRightEigenvectors γ (u.2 j) *
        Matrix.diagonal (fun k ↦ posPart (eulerEigenvalues γ (u.2 j) k))) p 2 *
        eulerLeftEigenvectors γ (u.2 j) 2 q)
    linarith [ht 0, ht 1, ht 2]
  have hJn : ∀ p q : Fin 3, |eulerJacobianNeg γ (u.2 j) p q| ≤
      3 * (boxRightEigBound γ r B * boxWaveSpeedBound γ r B) * boxLeftEigBound γ r e B := by
    intro p q; rw [eulerJacobianNeg_def, Matrix.mul_apply, Fin.sum_univ_three]
    have hRD : ∀ m : Fin 3,
        |(eulerRightEigenvectors γ (u.2 j) *
            Matrix.diagonal (fun k ↦ negPart (eulerEigenvalues γ (u.2 j) k))) p m| ≤
          boxRightEigBound γ r B * boxWaveSpeedBound γ r B := fun m ↦ by
      rw [Matrix.mul_diagonal, abs_mul]
      have hn : |negPart (eulerEigenvalues γ (u.2 j) m)| ≤ boxWaveSpeedBound γ r B := by
        rw [negPart_def, abs_of_nonpos (min_le_right _ 0), neg_le]
        exact le_min (neg_le_of_abs_le (heig m)) (by linarith)
      exact mul_le_mul (abs_rightEig_le_box hγ hr he (hu.2 j) p m) hn (abs_nonneg _) hR_nn
    have ht : ∀ m : Fin 3, |(eulerRightEigenvectors γ (u.2 j) *
          Matrix.diagonal (fun k ↦ negPart (eulerEigenvalues γ (u.2 j) k))) p m *
        eulerLeftEigenvectors γ (u.2 j) m q| ≤
        (boxRightEigBound γ r B * boxWaveSpeedBound γ r B) * boxLeftEigBound γ r e B := fun m ↦ by
      rw [abs_mul]
      exact mul_le_mul (hRD m) (abs_leftEig_le_box hγ hr he (hu.2 j) m q) (abs_nonneg _)
        (mul_nonneg hR_nn hW_nn)
    have ha1 := abs_add_le
      ((eulerRightEigenvectors γ (u.2 j) *
        Matrix.diagonal (fun k ↦ negPart (eulerEigenvalues γ (u.2 j) k))) p 0 *
        eulerLeftEigenvectors γ (u.2 j) 0 q)
      ((eulerRightEigenvectors γ (u.2 j) *
        Matrix.diagonal (fun k ↦ negPart (eulerEigenvalues γ (u.2 j) k))) p 1 *
        eulerLeftEigenvectors γ (u.2 j) 1 q)
    have ha2 := abs_add_le
      ((eulerRightEigenvectors γ (u.2 j) *
        Matrix.diagonal (fun k ↦ negPart (eulerEigenvalues γ (u.2 j) k))) p 0 *
        eulerLeftEigenvectors γ (u.2 j) 0 q +
      (eulerRightEigenvectors γ (u.2 j) *
        Matrix.diagonal (fun k ↦ negPart (eulerEigenvalues γ (u.2 j) k))) p 1 *
        eulerLeftEigenvectors γ (u.2 j) 1 q)
      ((eulerRightEigenvectors γ (u.2 j) *
        Matrix.diagonal (fun k ↦ negPart (eulerEigenvalues γ (u.2 j) k))) p 2 *
        eulerLeftEigenvectors γ (u.2 j) 2 q)
    linarith [ht 0, ht 1, ht 2]
  refine ⟨?_, ?_⟩
  · rw [eulerHoResRight_def]
    have h := abs_mulVec_le_of_entry_bound (by positivity) hJp hzR i
    unfold boxHoResBound; linarith
  · rw [eulerHoResLeft_def]
    have h := abs_mulVec_le_of_entry_bound (by positivity) hJn hzL i
    unfold boxHoResBound; linarith

private noncomputable def boxPampaRhsBound (γ dx r e B : ℝ) : ℝ :=
  1 + (4 / dx) * (2 * boxFluxBound γ r B + boxWaveSpeedBound γ r B * B + boxHoResBound γ r e B)

private theorem boxPampaRhsBound_pos {γ dx r e B : ℝ} (hγ : 1 < γ) (hdx : 0 < dx)
    (hr : 0 < r) (he : 0 < e) {u : (ℤ → Fin 3 → ℝ) × (ℤ → Fin 3 → ℝ)} (hu : StateInBox r e B u) :
    0 < boxPampaRhsBound γ dx r e B := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) ((hu.1 0).2.2 0)
  have hF : 0 ≤ boxFluxBound γ r B :=
    le_trans (abs_nonneg _) (abs_eulerFlux_le_box hγ hr he (hu.1 0) 0)
  have hW := (boxWaveSpeedBound_pos hγ hr hB).le
  have hH : 0 ≤ boxHoResBound γ r e B :=
    le_trans (abs_nonneg _) (abs_hoRes_le_box hγ hr he hu 0 0).1
  unfold boxPampaRhsBound
  have : 0 ≤ (4 / dx) * (2 * boxFluxBound γ r B + boxWaveSpeedBound γ r B * B +
      boxHoResBound γ r e B) :=
    mul_nonneg (div_nonneg (by norm_num) hdx.le) (by positivity)
  linarith

private theorem abs_eulerPampaRhs_le_box {γ dx r e B : ℝ} (hγ : 1 < γ) (hdx : 0 < dx)
    (hr : 0 < r) (he : 0 < e) {u : (ℤ → Fin 3 → ℝ) × (ℤ → Fin 3 → ℝ)} (hu : StateInBox r e B u)
    (j : ℤ) (i : Fin 3) :
    |(eulerPampaRhs γ dx u).1 j i| ≤ boxPampaRhsBound γ dx r e B ∧
      |(eulerPampaRhs γ dx u).2 j i| ≤ boxPampaRhsBound γ dx r e B := by
  have hAvg : ∀ k : ℤ, u.1 k ∈ eulerInvariantDomain :=
    fun k ↦ mem_of_inCompactEulerBox hr he (hu.1 k)
  have hPt : ∀ k : ℤ, u.2 k ∈ eulerInvariantDomain :=
    fun k ↦ mem_of_inCompactEulerBox hr he (hu.2 k)
  have hB : 0 ≤ B := le_trans (abs_nonneg _) ((hu.1 0).2.2 0)
  have hF_nn : 0 ≤ boxFluxBound γ r B :=
    le_trans (abs_nonneg _) (abs_eulerFlux_le_box hγ hr he (hu.1 0) 0)
  have hW_nn := (boxWaveSpeedBound_pos hγ hr hB).le
  have hWB_nn : 0 ≤ boxWaveSpeedBound γ r B * B := mul_nonneg hW_nn hB
  have hH_nn : 0 ≤ boxHoResBound γ r e B :=
    le_trans (abs_nonneg _) (abs_hoRes_le_box hγ hr he hu 0 0).1
  have hconv_bound : ∀ {a b t M : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → |a| ≤ M → |b| ≤ M →
      |a + t * (b - a)| ≤ M := fun {a b t M} ht ha hb ↦ by
    have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    rw [show a + t * (b - a) = (1 - t) * a + t * b by ring]
    calc |(1 - t) * a + t * b| ≤ |(1 - t) * a| + |t * b| := abs_add_le _ _
      _ = (1 - t) * |a| + t * |b| := by
          rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg ht.1]
      _ ≤ (1 - t) * M + t * M := add_le_add (mul_le_mul_of_nonneg_left ha h1)
          (mul_le_mul_of_nonneg_left hb ht.1)
      _ = M := by ring
  have hllf : ∀ k : ℤ, |eulerLlfFlux γ (eulerStateAvgWaveSpeed γ u k)
      (u.1 (k - 1)) (u.1 k) i| ≤ boxFluxBound γ r B + boxWaveSpeedBound γ r B * B := fun k ↦ by
    rw [eulerLlfFlux_def]; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hα_hi : eulerStateAvgWaveSpeed γ u k ≤ boxWaveSpeedBound γ r B :=
      eulerWaveSpeed_le_box hγ hr he (hu.1 (k - 1)) (hu.1 k)
    have hα_nn : 0 ≤ eulerStateAvgWaveSpeed γ u k :=
      (eulerWaveSpeed_pos hγ (hAvg (k - 1))).le
    have hf1 := abs_eulerFlux_le_box hγ hr he (hu.1 (k - 1)) i
    have hf2 := abs_eulerFlux_le_box hγ hr he (hu.1 k) i
    have hu_diff : |u.1 k i - u.1 (k - 1) i| ≤ 2 * B := by
      linarith [abs_sub (u.1 k i) (u.1 (k - 1) i), (hu.1 k).2.2 i, (hu.1 (k - 1)).2.2 i]
    have hterm2 : |(eulerStateAvgWaveSpeed γ u k / 2) * (u.1 k i - u.1 (k - 1) i)| ≤
        boxWaveSpeedBound γ r B * B := by
      rw [abs_mul, abs_of_nonneg (by linarith)]
      linarith [mul_le_mul hα_hi hu_diff (abs_nonneg _) hW_nn]
    have hterm1 : |(1 / 2 : ℝ) * (eulerFlux γ (u.1 (k - 1)) i + eulerFlux γ (u.1 k) i)| ≤
        boxFluxBound γ r B := by
      rw [abs_mul, abs_of_nonneg (by norm_num)]
      linarith [abs_add_le (eulerFlux γ (u.1 (k - 1)) i) (eulerFlux γ (u.1 k) i)]
    linarith [abs_sub ((1 / 2 : ℝ) * (eulerFlux γ (u.1 (k - 1)) i + eulerFlux γ (u.1 k) i))
      ((eulerStateAvgWaveSpeed γ u k / 2) * (u.1 k i - u.1 (k - 1) i))]
  have hloR : |eulerLoResRight γ (eulerStatePtWaveSpeedLeft γ u j) (u.1 (j - 1)) (u.2 j) i| ≤
      boxFluxBound γ r B + boxWaveSpeedBound γ r B * B := by
    rw [eulerLoResRight_def]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hβ_hi : eulerStatePtWaveSpeedLeft γ u j ≤ boxWaveSpeedBound γ r B :=
      eulerWaveSpeed_le_box hγ hr he (hu.1 (j - 1)) (hu.2 j)
    have hβ_nn : 0 ≤ eulerStatePtWaveSpeedLeft γ u j := (eulerWaveSpeed_pos hγ (hAvg (j - 1))).le
    have hf1 := abs_eulerFlux_le_box hγ hr he (hu.2 j) i
    have hf2 := abs_eulerFlux_le_box hγ hr he (hu.1 (j - 1)) i
    have hu_diff : |u.1 (j - 1) i - u.2 j i| ≤ 2 * B := by
      linarith [abs_sub (u.1 (j - 1) i) (u.2 j i), (hu.1 (j - 1)).2.2 i, (hu.2 j).2.2 i]
    have ht2 : |(eulerStatePtWaveSpeedLeft γ u j / 2) * (u.1 (j - 1) i - u.2 j i)| ≤
        boxWaveSpeedBound γ r B * B := by
      rw [abs_mul, abs_of_nonneg (by linarith)]
      linarith [mul_le_mul hβ_hi hu_diff (abs_nonneg _) hW_nn]
    have ht1 : |(1 / 2 : ℝ) * (eulerFlux γ (u.2 j) i - eulerFlux γ (u.1 (j - 1)) i)| ≤
        boxFluxBound γ r B := by
      rw [abs_mul, abs_of_nonneg (by norm_num)]
      linarith [abs_sub (eulerFlux γ (u.2 j) i) (eulerFlux γ (u.1 (j - 1)) i)]
    linarith [abs_sub ((1 / 2 : ℝ) * (eulerFlux γ (u.2 j) i - eulerFlux γ (u.1 (j - 1)) i))
      ((eulerStatePtWaveSpeedLeft γ u j / 2) * (u.1 (j - 1) i - u.2 j i))]
  have hloL : |eulerLoResLeft γ (eulerStatePtWaveSpeedRight γ u j) (u.2 j) (u.1 j) i| ≤
      boxFluxBound γ r B + boxWaveSpeedBound γ r B * B := by
    rw [eulerLoResLeft_def]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hβ_hi : eulerStatePtWaveSpeedRight γ u j ≤ boxWaveSpeedBound γ r B :=
      eulerWaveSpeed_le_box hγ hr he (hu.2 j) (hu.1 j)
    have hβ_nn : 0 ≤ eulerStatePtWaveSpeedRight γ u j := (eulerWaveSpeed_pos hγ (hPt j)).le
    have hf1 := abs_eulerFlux_le_box hγ hr he (hu.1 j) i
    have hf2 := abs_eulerFlux_le_box hγ hr he (hu.2 j) i
    have hu_diff : |u.1 j i - u.2 j i| ≤ 2 * B := by
      linarith [abs_sub (u.1 j i) (u.2 j i), (hu.1 j).2.2 i, (hu.2 j).2.2 i]
    have ht2 : |(eulerStatePtWaveSpeedRight γ u j / 2) * (u.1 j i - u.2 j i)| ≤
        boxWaveSpeedBound γ r B * B := by
      rw [abs_mul, abs_of_nonneg (by linarith)]
      linarith [mul_le_mul hβ_hi hu_diff (abs_nonneg _) hW_nn]
    have ht1 : |(1 / 2 : ℝ) * (eulerFlux γ (u.1 j) i - eulerFlux γ (u.2 j) i)| ≤
        boxFluxBound γ r B := by
      rw [abs_mul, abs_of_nonneg (by norm_num)]
      linarith [abs_sub (eulerFlux γ (u.1 j) i) (eulerFlux γ (u.2 j) i)]
    linarith [abs_sub ((1 / 2 : ℝ) * (eulerFlux γ (u.1 j) i - eulerFlux γ (u.2 j) i))
      ((eulerStatePtWaveSpeedRight γ u j / 2) * (u.1 j i - u.2 j i))]
  rw [eulerPampaRhs_of_mem hγ dx hAvg hPt]; unfold boxPampaRhsBound
  let α := eulerStateAvgWaveSpeed γ u
  let βL := eulerStatePtWaveSpeedLeft γ u
  let βR := eulerStatePtWaveSpeedRight γ u
  let η := eulerRelaxedDensityLmpBlendSeq hγ dx α u.1 u.2 hAvg (fun _ ↦ le_rfl)
  let θL := eulerPtBlendLeftSeq hγ βL u.1 u.2 hAvg hPt (fun _ ↦ le_rfl)
  let θR := eulerPtBlendRightSeq hγ βR u.1 u.2 hAvg hPt (fun _ ↦ le_rfl)
  let K := 2 * boxFluxBound γ r B + boxWaveSpeedBound γ r B * B + boxHoResBound γ r e B
  have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨?_, ?_⟩
  · change |-(1 / dx) * (eulerBlendedFlux γ α η u.1 u.2 (j + 1) i -
        eulerBlendedFlux γ α η u.1 u.2 j i)| ≤ _
    have hbf : ∀ k : ℤ, |eulerBlendedFlux γ α η u.1 u.2 k i| ≤ K := fun k ↦ by
      rw [eulerBlendedFlux_def, eulerFluxDiff_def]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      exact hconv_bound (eulerRelaxedDensityLmpBlendSeq_mem_Icc hγ dx α u.1 u.2 hAvg _ k)
        (by dsimp only [K, α]; linarith [hllf k])
        (by dsimp only [K]; linarith [abs_eulerFlux_le_box hγ hr he (hu.2 k) i])
    rw [abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr hdx)]
    have hdiff : |eulerBlendedFlux γ α η u.1 u.2 (j + 1) i -
        eulerBlendedFlux γ α η u.1 u.2 j i| ≤ 2 * K := by
      linarith [abs_sub (eulerBlendedFlux γ α η u.1 u.2 (j + 1) i)
        (eulerBlendedFlux γ α η u.1 u.2 j i), hbf (j + 1), hbf j]
    have hm := mul_le_mul_of_nonneg_left hdiff (one_div_nonneg.mpr hdx.le)
    have h4 : (1 / dx) * (2 * K) ≤ (4 / dx) * K := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) hdx.le
    dsimp only [K] at hm h4; linarith
  · change |-(2 / dx) * (eulerBlendedResRight γ βL θL u.1 u.2 j i +
        eulerBlendedResLeft γ βR θR u.1 u.2 j i)| ≤ _
    have hbrR : |eulerBlendedResRight γ βL θL u.1 u.2 j i| ≤ K := by
      rw [eulerBlendedResRight_def, eulerResDiffRight_def]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      exact hconv_bound (eulerPtBlendLeftSeq_mem_Icc hγ βL u.1 u.2 hAvg hPt _ j)
        (by dsimp only [K, βL]; linarith [hloR])
        (by dsimp only [K]; linarith [(abs_hoRes_le_box hγ hr he hu j i).1])
    have hbrL : |eulerBlendedResLeft γ βR θR u.1 u.2 j i| ≤ K := by
      rw [eulerBlendedResLeft_def, eulerResDiffLeft_def]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      exact hconv_bound (eulerPtBlendRightSeq_mem_Icc hγ βR u.1 u.2 hAvg hPt _ j)
        (by dsimp only [K, βR]; linarith [hloL])
        (by dsimp only [K]; linarith [(abs_hoRes_le_box hγ hr he hu j i).2])
    rw [abs_mul, abs_neg, abs_of_pos (div_pos (zero_lt_two' ℝ) hdx)]
    have hsum : |eulerBlendedResRight γ βL θL u.1 u.2 j i +
        eulerBlendedResLeft γ βR θR u.1 u.2 j i| ≤ 2 * K := by
      linarith [abs_add_le (eulerBlendedResRight γ βL θL u.1 u.2 j i)
        (eulerBlendedResLeft γ βR θR u.1 u.2 j i)]
    have hm := mul_le_mul_of_nonneg_left hsum (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hdx.le)
    have h4 : (2 / dx) * (2 * K) = (4 / dx) * K := by ring
    dsimp only [K] at hm h4; linarith

private noncomputable def boxStepDtBound (r e B M : ℝ) : ℝ :=
  let V := 2 * (B + 1) / r
  min (min 1 (r / 2) / M) ((e / 2) / ((V ^ 2 / 2 + V + 1) * M))

private theorem boxStepDtBound_pos {r e B M : ℝ} (hr : 0 < r) (he : 0 < e) (hB : 0 ≤ B)
    (hM : 0 < M) : 0 < boxStepDtBound r e B M := by
  unfold boxStepDtBound
  have hV : 0 ≤ 2 * (B + 1) / r := div_nonneg (by linarith) hr.le
  exact lt_min (div_pos (lt_min zero_lt_one (half_pos hr)) hM)
    (div_pos (half_pos he) (mul_pos (by positivity) hM))

private theorem inCompactEulerBox_step {r e B M dt : ℝ} (hr : 0 < r) (hB : 0 ≤ B)
    (hM : 0 < M) (hdt0 : 0 ≤ dt) (hdt : dt ≤ boxStepDtBound r e B M)
    {w δ : Fin 3 → ℝ} (hw : InCompactEulerBox r e B w) (hδ : ∀ i : Fin 3, |δ i| ≤ M) :
    InCompactEulerBox (r / 2) (e / 2) (B + 1) (w + dt • δ) := by
  have hdtM1 : dt * M ≤ min 1 (r / 2) := by
    have hle : dt ≤ min 1 (r / 2) / M := le_trans hdt (min_le_left _ _)
    rwa [le_div_iff₀ hM] at hle
  set V := 2 * (B + 1) / r
  have hV_nn : 0 ≤ V := div_nonneg (by linarith) hr.le
  have hVM_pos : 0 < (V ^ 2 / 2 + V + 1) * M := mul_pos (by positivity) hM
  have hdtM2 : dt * ((V ^ 2 / 2 + V + 1) * M) ≤ e / 2 := by
    have hle : dt ≤ (e / 2) / ((V ^ 2 / 2 + V + 1) * M) := le_trans hdt (min_le_right _ _)
    rwa [le_div_iff₀ hVM_pos] at hle
  have hw0 : 0 < w 0 := lt_of_lt_of_le hr hw.1
  have hw'0 : r / 2 ≤ (w + dt • δ) 0 := by
    change r / 2 ≤ w 0 + dt * δ 0
    have h1 : |dt * δ 0| ≤ r / 2 := by
      rw [abs_mul, abs_of_nonneg hdt0]
      exact le_trans (mul_le_mul_of_nonneg_left (hδ 0) hdt0) (le_trans hdtM1 (min_le_right _ _))
    linarith [(abs_le.mp h1).1, hw.1]
  have hw'_abs : ∀ i : Fin 3, |(w + dt • δ) i| ≤ B + 1 := fun i ↦ by
    change |w i + dt * δ i| ≤ B + 1
    have h1 : |dt * δ i| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hdt0]
      exact le_trans (mul_le_mul_of_nonneg_left (hδ i) hdt0) (le_trans hdtM1 (min_le_left _ _))
    linarith [abs_add_le (w i) (dt * δ i), hw.2.2 i]
  refine ⟨hw'0, ?_, hw'_abs⟩
  have hw'0_pos : 0 < (w + dt • δ) 0 := lt_of_lt_of_le (half_pos hr) hw'0
  set ν := eulerVelocity (w + dt • δ)
  have hν_abs : |ν| ≤ V := by
    dsimp only [ν]; rw [eulerVelocity_def, abs_div, abs_of_pos hw'0_pos]
    have hdiv := div_le_div₀ (by linarith : (0 : ℝ) ≤ B + 1) (hw'_abs 1) (half_pos hr) hw'0
    have hid : (B + 1) / (r / 2) = V := by dsimp only [V]; ring
    linarith
  have hgw : e ≤ w ⬝ᵥ gqlNormal ν := by
    rw [dotProduct_gqlNormal_eq_internalEnergy_add hw0.ne' ν]
    exact le_trans hw.2.1 (le_add_of_nonneg_right (mul_nonneg (by linarith) (sq_nonneg _)))
  have hgδ : |δ ⬝ᵥ gqlNormal ν| ≤ (V ^ 2 / 2 + V + 1) * M := by
    rw [dotProduct_gqlNormal_eq]
    have hν2 : ν ^ 2 ≤ V ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hν_abs 2
    have hν2_div : ν ^ 2 / 2 ≤ V ^ 2 / 2 :=
      div_le_div_of_nonneg_right hν2 (by norm_num : (0 : ℝ) ≤ 2)
    have hν2_nn : 0 ≤ ν ^ 2 / 2 := div_nonneg (sq_nonneg ν) (by norm_num : (0 : ℝ) ≤ 2)
    have ht0 : |δ 0 * (ν ^ 2 / 2)| ≤ (V ^ 2 / 2) * M := by
      rw [abs_mul, abs_of_nonneg hν2_nn]
      linarith [mul_le_mul (hδ 0) hν2_div hν2_nn hM.le]
    have ht1 : |δ 1 * ν| ≤ V * M := by
      rw [abs_mul]; linarith [mul_le_mul (hδ 1) hν_abs (abs_nonneg _) hM.le]
    have ha1 := abs_add_le (δ 0 * (ν ^ 2 / 2) - δ 1 * ν) (δ 2)
    have ha2 := abs_sub (δ 0 * (ν ^ 2 / 2)) (δ 1 * ν)
    linarith [hδ 2]
  have hgw' := dotProduct_gqlNormal_eq_internalEnergy_add hw'0_pos.ne' ν
  rw [sub_self, sq, mul_zero, mul_zero, add_zero] at hgw'
  rw [← hgw', add_dotProduct, smul_dotProduct, smul_eq_mul]
  have hdt_δ : |dt * (δ ⬝ᵥ gqlNormal ν)| ≤ e / 2 := by
    rw [abs_mul, abs_of_nonneg hdt0]
    exact le_trans (mul_le_mul_of_nonneg_left hgδ hdt0) hdtM2
  linarith [(abs_le.mp hdt_δ).1]

private theorem exists_pos_dt_stage_cfl {γ dx ρ_min e_min U_max : ℝ}
    (hγ : 1 < γ) (hdx : 0 < dx) (hρ_lo : 0 < ρ_min) (he_lo : 0 < e_min) (hB : 0 ≤ U_max)
    {u₀ : (ℤ → Fin 3 → ℝ) × (ℤ → Fin 3 → ℝ)}
    (hAvg₀ : ∀ k : ℤ, ρ_min ≤ u₀.1 k 0 ∧ e_min ≤ eulerInternalEnergy (u₀.1 k) ∧
      ∀ i : Fin 3, |u₀.1 k i| ≤ U_max)
    (hPt₀ : ∀ k : ℤ, ρ_min ≤ u₀.2 k 0 ∧ e_min ≤ eulerInternalEnergy (u₀.2 k) ∧
      ∀ i : Fin 3, |u₀.2 k i| ≤ U_max) :
    ∃ dt_max > 0, ∀ dt ∈ Set.Icc 0 dt_max, ∀ s < 3,
      let us := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta (eulerPampaRhs γ dx) dt u₀ s
      ∀ j : ℤ,
        (dt / dx) * (eulerStateAvgWaveSpeed γ us j + eulerStateAvgWaveSpeed γ us (j + 1)) < 1 ∧
        2 * (dt / dx) *
          (eulerStatePtWaveSpeedLeft γ us j + eulerStatePtWaveSpeedRight γ us j) < 1 := by
  have hu₀_box : StateInBox ρ_min e_min U_max u₀ := ⟨hAvg₀, hPt₀⟩
  let r1 := ρ_min / 2; let e1 := e_min / 2; let B1 := U_max + 1
  let r2 := r1 / 2; let e2 := e1 / 2; let B2 := B1 + 1
  have hr1 : 0 < r1 := half_pos hρ_lo; have he1 : 0 < e1 := half_pos he_lo
  have hB1 : 0 ≤ B1 := by dsimp only [B1]; linarith
  have hr2 : 0 < r2 := half_pos hr1; have he2 : 0 < e2 := half_pos he1
  let M0 := boxPampaRhsBound γ dx ρ_min e_min U_max
  let M1 := boxPampaRhsBound γ dx r1 e1 B1
  have hM0 : 0 < M0 := boxPampaRhsBound_pos hγ hdx hρ_lo he_lo hu₀_box
  have hu₀_box1 : StateInBox r1 e1 B1 u₀ :=
    ⟨fun k ↦ ⟨by dsimp only [r1]; linarith [(hAvg₀ k).1],
        by dsimp only [e1]; linarith [(hAvg₀ k).2.1],
        fun i ↦ by dsimp only [B1]; linarith [(hAvg₀ k).2.2 i]⟩,
     fun k ↦ ⟨by dsimp only [r1]; linarith [(hPt₀ k).1],
        by dsimp only [e1]; linarith [(hPt₀ k).2.1],
        fun i ↦ by dsimp only [B1]; linarith [(hPt₀ k).2.2 i]⟩⟩
  have hM1 : 0 < M1 := boxPampaRhsBound_pos hγ hdx hr1 he1 hu₀_box1
  let W := max (boxWaveSpeedBound γ ρ_min U_max)
    (max (boxWaveSpeedBound γ r1 B1) (boxWaveSpeedBound γ r2 B2))
  have hW_pos : 0 < W := lt_of_lt_of_le (boxWaveSpeedBound_pos hγ hρ_lo hB) (le_max_left _ _)
  let dt_cfl := dx / (8 * W)
  have hdt_cfl_pos : 0 < dt_cfl := div_pos hdx (by positivity)
  let dt_max := min dt_cfl (min (boxStepDtBound ρ_min e_min U_max M0) (boxStepDtBound r1 e1 B1 M1))
  have hdt_max_pos : 0 < dt_max := lt_min hdt_cfl_pos
    (lt_min (boxStepDtBound_pos hρ_lo he_lo hB hM0) (boxStepDtBound_pos hr1 he1 hB1 hM1))
  refine ⟨dt_max, hdt_max_pos, fun dt hdt s hs ↦ ?_⟩
  have hdt_cfl : dt ≤ dt_cfl := le_trans hdt.2 (min_le_left _ _)
  have hdt_s0 : dt ≤ boxStepDtBound ρ_min e_min U_max M0 :=
    le_trans hdt.2 (le_trans (min_le_right _ _) (min_le_left _ _))
  have hdt_s1 : dt ≤ boxStepDtBound r1 e1 B1 M1 :=
    le_trans hdt.2 (le_trans (min_le_right _ _) (min_le_right _ _))
  let us := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta (eulerPampaRhs γ dx) dt u₀
  have hus1_eq : us 1 = forwardEulerStep (eulerPampaRhs γ dx) dt u₀ := by
    dsimp only [us]
    rw [shuOsherStages_succ (i := 0), Fin.sum_univ_one, Fin.val_zero, shuOsherStages_zero]
    change (1 : ℝ) • u₀ + (dt * 1) • eulerPampaRhs γ dx u₀ = _
    rw [one_smul, mul_one, forwardEulerStep_apply]
  have hus1_box : StateInBox r1 e1 B1 (us 1) := by
    rw [hus1_eq, forwardEulerStep_apply]
    exact ⟨fun k ↦ inCompactEulerBox_step hρ_lo hB hM0 hdt.1 hdt_s0 (hu₀_box.1 k)
        fun i ↦ (abs_eulerPampaRhs_le_box hγ hdx hρ_lo he_lo hu₀_box k i).1,
      fun k ↦ inCompactEulerBox_step hρ_lo hB hM0 hdt.1 hdt_s0 (hu₀_box.2 k)
        fun i ↦ (abs_eulerPampaRhs_le_box hγ hdx hρ_lo he_lo hu₀_box k i).2⟩
  have hus2_eq : us 2 = (3 / 4 : ℝ) • u₀ + (1 / 4 : ℝ) •
      forwardEulerStep (eulerPampaRhs γ dx) dt (us 1) := by
    dsimp only [us]
    rw [shuOsherStages_succ (i := 1), Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
      shuOsherStages_zero, forwardEulerStep_apply]
    change ((3 / 4 : ℝ) • u₀ + (dt * 0) • eulerPampaRhs γ dx u₀) +
        ((1 / 4 : ℝ) • us 1 + (dt * (1 / 4 : ℝ)) • eulerPampaRhs γ dx (us 1)) = _
    ext k i <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring
  have hu₀_box2 : StateInBox r2 e2 B2 u₀ :=
    ⟨fun k ↦ ⟨by dsimp only [r2, r1]; linarith [(hAvg₀ k).1],
        by dsimp only [e2, e1]; linarith [(hAvg₀ k).2.1],
        fun i ↦ by dsimp only [B2, B1]; linarith [(hAvg₀ k).2.2 i]⟩,
     fun k ↦ ⟨by dsimp only [r2, r1]; linarith [(hPt₀ k).1],
        by dsimp only [e2, e1]; linarith [(hPt₀ k).2.1],
        fun i ↦ by dsimp only [B2, B1]; linarith [(hPt₀ k).2.2 i]⟩⟩
  have hus2_box : StateInBox r2 e2 B2 (us 2) := by
    rw [hus2_eq]
    have hfe1 : StateInBox r2 e2 B2 (forwardEulerStep (eulerPampaRhs γ dx) dt (us 1)) := by
      rw [forwardEulerStep_apply]
      exact ⟨fun k ↦ inCompactEulerBox_step hr1 hB1 hM1 hdt.1 hdt_s1 (hus1_box.1 k)
          fun i ↦ (abs_eulerPampaRhs_le_box hγ hdx hr1 he1 hus1_box k i).1,
        fun k ↦ inCompactEulerBox_step hr1 hB1 hM1 hdt.1 hdt_s1 (hus1_box.2 k)
          fun i ↦ (abs_eulerPampaRhs_le_box hγ hdx hr1 he1 hus1_box k i).2⟩
    exact ⟨fun k ↦ inCompactEulerBox_convex hr2 (by norm_num) (by norm_num) (by norm_num)
        (hu₀_box2.1 k) (hfe1.1 k),
      fun k ↦ inCompactEulerBox_convex hr2 (by norm_num) (by norm_num) (by norm_num)
        (hu₀_box2.2 k) (hfe1.2 k)⟩
  have hcfl_bound : (dt / dx) * (2 * W) < 1 / 2 := by
    have h1 : dt / dx ≤ 1 / (8 * W) := by
      have hm := div_le_div_of_nonneg_right hdt_cfl hdx.le
      have hid : dt_cfl / dx = 1 / (8 * W) := by
        dsimp only [dt_cfl]; field_simp [hdx.ne', hW_pos.ne']
      linarith
    have hm := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * W)
    have hid : (1 / (8 * W)) * (2 * W) = 1 / 4 := by field_simp [hW_pos.ne']; ring
    linarith
  have hcfl_from_box : ∀ {r e B : ℝ} (hr : 0 < r) (he : 0 < e)
      {v : (ℤ → Fin 3 → ℝ) × (ℤ → Fin 3 → ℝ)}, StateInBox r e B v →
      boxWaveSpeedBound γ r B ≤ W → ∀ j : ℤ,
        (dt / dx) * (eulerStateAvgWaveSpeed γ v j + eulerStateAvgWaveSpeed γ v (j + 1)) < 1 ∧
        2 * (dt / dx) *
          (eulerStatePtWaveSpeedLeft γ v j + eulerStatePtWaveSpeedRight γ v j) < 1 := by
    intro r e B hr he v hv hW_le j
    have hlam : 0 ≤ dt / dx := div_nonneg hdt.1 hdx.le
    have hα1 : eulerStateAvgWaveSpeed γ v j ≤ W := by
      rw [eulerStateAvgWaveSpeed_def]
      exact le_trans (eulerWaveSpeed_le_box hγ hr he (hv.1 (j - 1)) (hv.1 j)) hW_le
    have hα2 : eulerStateAvgWaveSpeed γ v (j + 1) ≤ W := by
      rw [eulerStateAvgWaveSpeed_def]
      exact le_trans (eulerWaveSpeed_le_box hγ hr he (hv.1 (j + 1 - 1)) (hv.1 (j + 1))) hW_le
    have hβ1 : eulerStatePtWaveSpeedLeft γ v j ≤ W := by
      rw [eulerStatePtWaveSpeedLeft_def]
      exact le_trans (eulerWaveSpeed_le_box hγ hr he (hv.1 (j - 1)) (hv.2 j)) hW_le
    have hβ2 : eulerStatePtWaveSpeedRight γ v j ≤ W := by
      rw [eulerStatePtWaveSpeedRight_def]
      exact le_trans (eulerWaveSpeed_le_box hγ hr he (hv.2 j) (hv.1 j)) hW_le
    have hc1 : (dt / dx) * (eulerStateAvgWaveSpeed γ v j +
        eulerStateAvgWaveSpeed γ v (j + 1)) ≤ (dt / dx) * (2 * W) :=
      mul_le_mul_of_nonneg_left (by linarith) hlam
    have hc2 : 2 * (dt / dx) * (eulerStatePtWaveSpeedLeft γ v j +
        eulerStatePtWaveSpeedRight γ v j) ≤ 2 * ((dt / dx) * (2 * W)) := by
      have := mul_le_mul_of_nonneg_left (by linarith :
        eulerStatePtWaveSpeedLeft γ v j + eulerStatePtWaveSpeedRight γ v j ≤ 2 * W)
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hlam)
      linarith
    exact ⟨by linarith, by linarith⟩
  interval_cases s
  · dsimp only; rw [shuOsherStages_zero]
    exact hcfl_from_box hρ_lo he_lo hu₀_box (le_max_left _ _)
  · exact hcfl_from_box hr1 he1 hus1_box (le_trans (le_max_left _ _) (le_max_right _ _))
  · exact hcfl_from_box hr2 he2 hus2_box (le_trans (le_max_right _ _) (le_max_right _ _))

/-- **Unconditional Positive Time-Step Existence for 3-Stage SSP-RK3 Euler BP-PAMPA**:
for any $\gamma > 1$, $\Delta x > 0$, and initial coupled PAMPA state `u₀` uniformly bounded by
$U_{\max} \ge 0$ and uniformly separated from vacuum ($\rho \ge \rho_{\min} > 0$) and zero internal
energy ($e \ge e_{\min} > 0$), there exists $\Delta t_{\max} > 0$ such that for every
$\Delta t \in [0, \Delta t_{\max}]$, every stage $0 \le i \le 3$ of `shuOsherStages` with
`eulerPampaRhs γ dx` keeps all cell averages and interface point values strictly inside
`eulerInvariantDomain`. -/
theorem exists_pos_dt_shuOsherRK3_eulerPampa_mem {γ dx ρ_min e_min U_max : ℝ}
    (hγ : 1 < γ) (hdx : 0 < dx) (hρ_lo : 0 < ρ_min) (he_lo : 0 < e_min) (hB : 0 ≤ U_max)
    {u₀ : (ℤ → Fin 3 → ℝ) × (ℤ → Fin 3 → ℝ)}
    (hAvg₀ : ∀ k : ℤ, ρ_min ≤ u₀.1 k 0 ∧ e_min ≤ eulerInternalEnergy (u₀.1 k) ∧
      ∀ i : Fin 3, |u₀.1 k i| ≤ U_max)
    (hPt₀ : ∀ k : ℤ, ρ_min ≤ u₀.2 k 0 ∧ e_min ≤ eulerInternalEnergy (u₀.2 k) ∧
      ∀ i : Fin 3, |u₀.2 k i| ≤ U_max) :
    ∃ dt_max > 0, ∀ dt ∈ Set.Icc 0 dt_max, ∀ i ≤ 3, ∀ j : ℤ,
      (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta (eulerPampaRhs γ dx) dt u₀ i).1 j ∈
        eulerInvariantDomain ∧
      (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta (eulerPampaRhs γ dx) dt u₀ i).2 j ∈
        eulerInvariantDomain := by
  obtain ⟨dt_max, hpos, hcfl⟩ := exists_pos_dt_stage_cfl hγ hdx hρ_lo he_lo hB hAvg₀ hPt₀
  exact ⟨dt_max, hpos, fun dt hdt ↦ shuOsherRK3_eulerPampa_mem_eulerInvariantDomain hγ hdx hdt.1
    (fun k ↦ ⟨mem_of_inCompactEulerBox hρ_lo he_lo (hAvg₀ k),
      mem_of_inCompactEulerBox hρ_lo he_lo (hPt₀ k)⟩) (hcfl dt hdt)⟩

/-! ### 3. End-to-End 3-Stage SSP-RK3 Riemann and Periodic Density-Wave Benchmarks -/

/-- Piecewise-constant Riemann PAMPA initial data on cell averages (`uL` for `j < j0`, `uR` for
`j ≥ j0`) and interface point values (`uL` for `j < j0`, arithmetic midpoint `(1/2)(uL + uR)` at
interface `j = j0`, and `uR` for `j > j0`). -/
noncomputable def riemannInitialData (uL uR : Fin 3 → ℝ) (j0 : ℤ) :
    (ℤ → Fin 3 → ℝ) × (ℤ → Fin 3 → ℝ) :=
  (fun j ↦ if j < j0 then uL else uR,
   fun j ↦ if j < j0 then uL else if j = j0 then (1 / 2 : ℝ) • (uL + uR) else uR)

theorem riemannInitialData_def (uL uR : Fin 3 → ℝ) (j0 : ℤ) :
    riemannInitialData uL uR j0 =
      (fun j ↦ if j < j0 then uL else uR,
       fun j ↦ if j < j0 then uL else if j = j0 then (1 / 2 : ℝ) • (uL + uR) else uR) := rfl

/-- **End-to-End 3-Stage SSP-RK3 Positivity on Any Admissible Riemann Problem**: for any
$\gamma > 1$, $\Delta x > 0$, $\mathbf{u}_L, \mathbf{u}_R \in \mathcal{D}$, and discontinuity index
$j_0 \in \mathbb{Z}$, there exists $\Delta t_{\max} > 0$ such that for all
$\Delta t \in [0, \Delta t_{\max}]$, all stages $0 \le i \le 3$ of `shuOsherStages` with
`eulerPampaRhs γ dx` on `riemannInitialData uL uR j0` remain strictly inside
`eulerInvariantDomain`. -/
theorem riemannInitialData_shuOsherRK3_eulerPampa_mem {γ dx : ℝ} (hγ : 1 < γ) (hdx : 0 < dx)
    {uL uR : Fin 3 → ℝ} (huL : uL ∈ eulerInvariantDomain) (huR : uR ∈ eulerInvariantDomain)
    (j0 : ℤ) :
    ∃ dt_max > 0, ∀ dt ∈ Set.Icc 0 dt_max, ∀ i ≤ 3, ∀ j : ℤ,
      (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta (eulerPampaRhs γ dx) dt
        (riemannInitialData uL uR j0) i).1 j ∈ eulerInvariantDomain ∧
      (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta (eulerPampaRhs γ dx) dt
        (riemannInitialData uL uR j0) i).2 j ∈ eulerInvariantDomain := by
  let uM : Fin 3 → ℝ := (1 / 2 : ℝ) • (uL + uR)
  have huM_eq : uM = (1 / 2 : ℝ) • uL + (1 / 2 : ℝ) • uR := by
    ext i; simp only [uM, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have huM : uM ∈ eulerInvariantDomain := by
    rw [huM_eq]
    exact convex_eulerInvariantDomain huL huR (by norm_num) (by norm_num) (by norm_num)
  let ρ_min := min (uL 0) (min (uR 0) (uM 0))
  let e_min := min (eulerInternalEnergy uL)
    (min (eulerInternalEnergy uR) (eulerInternalEnergy uM))
  let vecNorm (v : Fin 3 → ℝ) : ℝ := max |v 0| (max |v 1| |v 2|)
  let U_max := max (vecNorm uL) (max (vecNorm uR) (vecNorm uM))
  have hvec : ∀ v : Fin 3 → ℝ, ∀ i : Fin 3, |v i| ≤ vecNorm v := fun v i ↦ by
    fin_cases i <;> dsimp only [Fin.reduceFinMk, vecNorm]
    · exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hρ : 0 < ρ_min := lt_min huL.1 (lt_min huR.1 huM.1)
  have he : 0 < e_min := lt_min huL.2 (lt_min huR.2 huM.2)
  have hB : 0 ≤ U_max :=
    le_trans (abs_nonneg (uL 0)) (le_trans (le_max_left _ _) (le_max_left _ _))
  refine exists_pos_dt_shuOsherRK3_eulerPampa_mem hγ hdx hρ he hB (fun k ↦ ?_) (fun k ↦ ?_)
  · dsimp only [riemannInitialData]; split_ifs
    · exact ⟨min_le_left _ _, min_le_left _ _,
        fun i ↦ le_trans (hvec uL i) (le_max_left _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) (min_le_left _ _),
        le_trans (min_le_right _ _) (min_le_left _ _),
        fun i ↦ le_trans (hvec uR i) (le_trans (le_max_left _ _) (le_max_right _ _))⟩
  · dsimp only [riemannInitialData]; split_ifs
    · exact ⟨min_le_left _ _, min_le_left _ _,
        fun i ↦ le_trans (hvec uL i) (le_max_left _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) (min_le_right _ _),
        le_trans (min_le_right _ _) (min_le_right _ _),
        fun i ↦ le_trans (hvec uM i) (le_trans (le_max_right _ _) (le_max_right _ _))⟩
    · exact ⟨le_trans (min_le_right _ _) (min_le_left _ _),
        le_trans (min_le_right _ _) (min_le_left _ _),
        fun i ↦ le_trans (hvec uR i) (le_trans (le_max_left _ _) (le_max_right _ _))⟩

/-- End-to-end 3-stage SSP-RK3 positivity preservation on the Sod shock-tube benchmark
($\gamma = 7/5$) with unconditional existence of $\Delta t_{\max} > 0$. -/
theorem sod_shuOsherRK3_eulerPampa_mem_eulerInvariantDomain {dx : ℝ} (hdx : 0 < dx) (j0 : ℤ) :
    ∃ dt_max > 0, ∀ dt ∈ Set.Icc 0 dt_max, ∀ i ≤ 3, ∀ j : ℤ,
      (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta (eulerPampaRhs (7 / 5) dx) dt
        (riemannInitialData sodLeftState sodRightState j0) i).1 j ∈ eulerInvariantDomain ∧
      (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta (eulerPampaRhs (7 / 5) dx) dt
        (riemannInitialData sodLeftState sodRightState j0) i).2 j ∈ eulerInvariantDomain :=
  riemannInitialData_shuOsherRK3_eulerPampa_mem (by norm_num) hdx sodLeftState_mem
    sodRightState_mem j0

/-- End-to-end 3-stage SSP-RK3 positivity preservation on the LeBlanc strong shock-tube benchmark
($\gamma = 7/5$, pressure ratio $10^6$, density ratio $10^3$) with unconditional existence of
$\Delta t_{\max} > 0$. -/
theorem leBlanc_shuOsherRK3_eulerPampa_mem_eulerInvariantDomain {dx : ℝ} (hdx : 0 < dx) (j0 : ℤ) :
    ∃ dt_max > 0, ∀ dt ∈ Set.Icc 0 dt_max, ∀ i ≤ 3, ∀ j : ℤ,
      (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta (eulerPampaRhs (7 / 5) dx) dt
        (riemannInitialData leBlancLeftState leBlancRightState j0) i).1 j ∈ eulerInvariantDomain ∧
      (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta (eulerPampaRhs (7 / 5) dx) dt
        (riemannInitialData leBlancLeftState leBlancRightState j0) i).2 j ∈ eulerInvariantDomain :=
  riemannInitialData_shuOsherRK3_eulerPampa_mem (by norm_num) hdx leBlancLeftState_mem
    leBlancRightState_mem j0

/-- End-to-end 3-stage SSP-RK3 positivity preservation on the double-rarefaction near-vacuum
benchmark ($\gamma = 5/3$) with unconditional existence of $\Delta t_{\max} > 0$. -/
theorem doubleRarefaction_shuOsherRK3_eulerPampa_mem_eulerInvariantDomain {dx : ℝ} (hdx : 0 < dx)
    (j0 : ℤ) :
    ∃ dt_max > 0, ∀ dt ∈ Set.Icc 0 dt_max, ∀ i ≤ 3, ∀ j : ℤ,
      (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta (eulerPampaRhs (5 / 3) dx) dt
        (riemannInitialData doubleRarefactionLeftState doubleRarefactionRightState j0) i).1 j ∈
          eulerInvariantDomain ∧
      (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta (eulerPampaRhs (5 / 3) dx) dt
        (riemannInitialData doubleRarefactionLeftState doubleRarefactionRightState j0) i).2 j ∈
          eulerInvariantDomain :=
  riemannInitialData_shuOsherRK3_eulerPampa_mem (by norm_num) hdx doubleRarefactionLeftState_mem
    doubleRarefactionRightState_mem j0

/-- Exact continuous near-vacuum density profile $\rho_0(x) = 1 + \frac{99}{100}\sin x$ on
$[0, 2\pi]$ for the periodic Euler density-wave advection benchmark. -/
noncomputable def eulerDensityWaveRho (x : ℝ) : ℝ :=
  1 + (99 / 100 : ℝ) * Real.sin x

/-- Exact conservative initial profile $\mathbf{u}_0(x)$ with $\rho_0(x) = 1 + 0.99\sin x$,
$v_0(x) = 1$, $p_0(x) = 1$, and $\gamma = 7/5$. -/
noncomputable def eulerDensityWaveInitialState (x : ℝ) : Fin 3 → ℝ :=
  eulerStateOfPrimitive (7 / 5) (eulerDensityWaveRho x) 1 1

/-- Coupled PAMPA initial data `(uAvg, uPt)` on a uniform $N$-cell periodic mesh of $[0, 2\pi]$
with spacing $\Delta x = 2\pi / N$, sampling exact cell-interval averages and interface point
values of `eulerDensityWaveInitialState`. -/
noncomputable def eulerDensityWaveData (N : ℕ) : (ℤ → Fin 3 → ℝ) × (ℤ → Fin 3 → ℝ) :=
  let dx := 2 * Real.pi / N
  (fun j i ↦ (∫ x in ((j : ℝ) * dx)..(((j : ℝ) + 1) * dx),
      eulerDensityWaveInitialState x i) / dx,
   fun j ↦ eulerDensityWaveInitialState ((j : ℝ) * dx))

theorem eulerDensityWaveRho_def (x : ℝ) :
    eulerDensityWaveRho x = 1 + (99 / 100 : ℝ) * Real.sin x := rfl

theorem eulerDensityWaveInitialState_def (x : ℝ) :
    eulerDensityWaveInitialState x =
      eulerStateOfPrimitive (7 / 5) (eulerDensityWaveRho x) 1 1 := rfl

theorem eulerDensityWaveData_def (N : ℕ) :
    eulerDensityWaveData N =
      let dx := 2 * Real.pi / N
      (fun (j : ℤ) i ↦
        (∫ x in ((j : ℝ) * dx)..(((j : ℝ) + 1) * dx), eulerDensityWaveInitialState x i) / dx,
       fun (j : ℤ) ↦ eulerDensityWaveInitialState ((j : ℝ) * dx)) := rfl

/-- Non-constancy witness: on a $4$-cell mesh of $[0, 2\pi]$, interface node $0$ has density $1$
whereas interface node $1$ ($x_1 = \pi/2$) has density $199/100 \neq 1$. -/
theorem eulerDensityWaveData_nonconstant :
    (eulerDensityWaveData 4).2 0 0 = 1 ∧
      (eulerDensityWaveData 4).2 1 0 = 199 / 100 ∧
      (eulerDensityWaveData 4).2 0 ≠ (eulerDensityWaveData 4).2 1 := by
  have hx0 : ((0 : ℤ) : ℝ) * (2 * Real.pi / (4 : ℕ)) = 0 := by norm_num
  have hx1 : ((1 : ℤ) : ℝ) * (2 * Real.pi / (4 : ℕ)) = Real.pi / 2 := by push_cast; ring
  have h0 : (eulerDensityWaveData 4).2 0 0 = 1 := by
    rw [eulerDensityWaveData_def]; dsimp only
    rw [hx0, eulerDensityWaveInitialState_def, eulerStateOfPrimitive_def, eulerDensityWaveRho_def]
    change 1 + (99 / 100 : ℝ) * Real.sin 0 = 1
    rw [Real.sin_zero]; norm_num
  have h1 : (eulerDensityWaveData 4).2 1 0 = 199 / 100 := by
    rw [eulerDensityWaveData_def]; dsimp only
    rw [hx1, eulerDensityWaveInitialState_def, eulerStateOfPrimitive_def, eulerDensityWaveRho_def]
    change 1 + (99 / 100 : ℝ) * Real.sin (Real.pi / 2) = 199 / 100
    rw [Real.sin_pi_div_two]; norm_num
  refine ⟨h0, h1, fun heq ↦ ?_⟩
  have := congr_fun heq 0; linarith

private theorem eulerDensityWaveRho_mem_Icc (x : ℝ) :
    eulerDensityWaveRho x ∈ Set.Icc (1 / 100 : ℝ) (199 / 100) := by
  rw [eulerDensityWaveRho_def]
  exact ⟨by linarith [Real.neg_one_le_sin x], by linarith [Real.sin_le_one x]⟩

private theorem integral_eulerDensityWaveRho (a b : ℝ) :
    (∫ x in a..b, eulerDensityWaveRho x) =
      (b - a) + (99 / 100 : ℝ) * (Real.cos a - Real.cos b) := by
  have hF : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t ↦ t - (99 / 100 : ℝ) * Real.cos t) (eulerDensityWaveRho x) x :=
    fun x _ ↦ by
      have hd := (hasDerivAt_id' x).sub ((Real.hasDerivAt_cos x).const_mul (99 / 100 : ℝ))
      exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by rw [eulerDensityWaveRho_def]; ring)
  have hc : Continuous eulerDensityWaveRho := by unfold eulerDensityWaveRho; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hc.intervalIntegrable a b)]; ring

private theorem eulerDensityWaveData_avg_eq_primitive {N : ℕ} (hN : 1 ≤ N) (j : ℤ) :
    let dx := 2 * Real.pi / N
    let barRho := (∫ x in ((j : ℝ) * dx)..(((j : ℝ) + 1) * dx), eulerDensityWaveRho x) / dx
    barRho ∈ Set.Icc (1 / 100 : ℝ) (199 / 100) ∧
      (eulerDensityWaveData N).1 j = eulerStateOfPrimitive (7 / 5) barRho 1 1 := by
  intro dx barRho
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hdx : 0 < dx := div_pos (mul_pos (zero_lt_two' ℝ) Real.pi_pos) hN_pos
  set a := (j : ℝ) * dx
  set b := ((j : ℝ) + 1) * dx
  have hab_sub : b - a = dx := by dsimp only [a, b]; ring
  have hab : a ≤ b := by linarith
  have hc_rho : Continuous eulerDensityWaveRho := by unfold eulerDensityWaveRho; fun_prop
  have hlo_int : (b - a) * (1 / 100 : ℝ) ≤ ∫ x in a..b, eulerDensityWaveRho x := by
    have hm := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hab
      (continuous_const.intervalIntegrable a b)
      (hc_rho.intervalIntegrable a b) (fun x _ ↦ (eulerDensityWaveRho_mem_Icc x).1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm; exact hm
  have hhi_int : (∫ x in a..b, eulerDensityWaveRho x) ≤ (b - a) * (199 / 100 : ℝ) := by
    have hm := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hab
      (hc_rho.intervalIntegrable a b)
      (continuous_const.intervalIntegrable a b) (fun x _ ↦ (eulerDensityWaveRho_mem_Icc x).2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm; exact hm
  rw [hab_sub] at hlo_int hhi_int
  have hbar_mem : barRho ∈ Set.Icc (1 / 100 : ℝ) (199 / 100) := by
    dsimp only [barRho]
    exact ⟨(le_div_iff₀ hdx).mpr (by linarith), (div_le_iff₀ hdx).mpr (by linarith)⟩
  refine ⟨hbar_mem, ?_⟩
  ext i; fin_cases i <;> dsimp only [Fin.reduceFinMk]
  · rw [eulerDensityWaveData_def, eulerStateOfPrimitive_def]
    change (∫ x in a..b, eulerDensityWaveInitialState x 0) / dx = barRho
    have h0 : (fun x ↦ eulerDensityWaveInitialState x 0) = eulerDensityWaveRho := by
      ext x; rw [eulerDensityWaveInitialState_def, eulerStateOfPrimitive_def]; rfl
    rw [h0]
  · rw [eulerDensityWaveData_def, eulerStateOfPrimitive_def]
    change (∫ x in a..b, eulerDensityWaveInitialState x 1) / dx = barRho * 1
    have h1 : (fun x ↦ eulerDensityWaveInitialState x 1) = eulerDensityWaveRho := by
      ext x; rw [eulerDensityWaveInitialState_def, eulerStateOfPrimitive_def]
      change _ * 1 = _; ring
    rw [h1, mul_one]
  · rw [eulerDensityWaveData_def, eulerStateOfPrimitive_def]
    change (∫ x in a..b, eulerDensityWaveInitialState x 2) / dx =
      1 / (7 / 5 - 1) + barRho * 1 ^ 2 / 2
    have h2 : (fun x ↦ eulerDensityWaveInitialState x 2) =
        fun x ↦ (5 / 2 : ℝ) + (1 / 2 : ℝ) * eulerDensityWaveRho x := by
      ext x; rw [eulerDensityWaveInitialState_def, eulerStateOfPrimitive_def]
      change 1 / (7 / 5 - 1) + eulerDensityWaveRho x * 1 ^ 2 / 2 = _; ring
    rw [h2]
    have hF2 : ∀ x ∈ Set.uIcc a b,
        HasDerivAt (fun t ↦ (5 / 2 : ℝ) * t + (1 / 2 : ℝ) * (t - (99 / 100 : ℝ) * Real.cos t))
          ((5 / 2 : ℝ) + (1 / 2 : ℝ) * eulerDensityWaveRho x) x := fun x _ ↦ by
      have hd1 := (hasDerivAt_id' x).const_mul (5 / 2 : ℝ)
      have hd2 := ((hasDerivAt_id' x).sub
        ((Real.hasDerivAt_cos x).const_mul (99 / 100 : ℝ))).const_mul (1 / 2 : ℝ)
      exact ((hd1.add hd2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by rw [eulerDensityWaveRho_def]; ring)
    have hc2 : Continuous (fun x ↦ (5 / 2 : ℝ) + (1 / 2 : ℝ) * eulerDensityWaveRho x) := by
      unfold eulerDensityWaveRho; fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF2 (hc2.intervalIntegrable a b)]
    dsimp only [barRho]
    rw [integral_eulerDensityWaveRho a b]
    have hb_eq : b = a + dx := by linarith
    rw [hb_eq]; field_simp [hdx.ne']; ring

/-- **End-to-End 3-Stage SSP-RK3 Positivity and Exact Periodic Conservation on the Near-Vacuum
Euler Density Wave**: for any mesh size $N \ge 1$ on $[0, 2\pi]$ ($\Delta x = 2\pi / N$) and any
starting cell index $a \in \mathbb{Z}$, there exists $\Delta t_{\max} > 0$ such that for all
$\Delta t \in [0, \Delta t_{\max}]$ and all stages $0 \le i \le 3$ of `shuOsherStages` with
`eulerPampaRhs (7 / 5) (2 * Real.pi / N)` on `eulerDensityWaveData N`:
1. every cell average and interface point value lies strictly in `eulerInvariantDomain`,
2. the coupled state remains $N$-periodic, and
3. discrete mass, momentum, and total energy over `Finset.Icc a (a + N - 1)` are exactly conserved.
-/
theorem eulerDensityWave_shuOsherRK3_positivity_and_conserved {N : ℕ} (hN : 1 ≤ N) (a : ℤ) :
    let dx := 2 * Real.pi / N
    let u₀ := eulerDensityWaveData N
    ∃ dt_max > 0, ∀ dt ∈ Set.Icc 0 dt_max, ∀ i ≤ 3,
      let ui := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta (eulerPampaRhs (7 / 5) dx) dt u₀ i
      (∀ j : ℤ, ui.1 j ∈ eulerInvariantDomain ∧ ui.2 j ∈ eulerInvariantDomain) ∧
      (∀ j : ℤ, ui.1 (j + N) = ui.1 j ∧ ui.2 (j + N) = ui.2 j) ∧
      ∑ j ∈ Finset.Icc a (a + N - 1), ui.1 j = ∑ j ∈ Finset.Icc a (a + N - 1), u₀.1 j := by
  intro dx u₀
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hdx : 0 < dx := div_pos (mul_pos (zero_lt_two' ℝ) Real.pi_pos) hN_pos
  have hγ : (1 : ℝ) < 7 / 5 := by norm_num
  have hprim_box : ∀ ρ : ℝ, ρ ∈ Set.Icc (1 / 100 : ℝ) (199 / 100) →
      (1 / 100 : ℝ) ≤ eulerStateOfPrimitive (7 / 5) ρ 1 1 0 ∧
        (5 / 2 : ℝ) ≤ eulerInternalEnergy (eulerStateOfPrimitive (7 / 5) ρ 1 1) ∧
        ∀ i : Fin 3, |eulerStateOfPrimitive (7 / 5) ρ 1 1 i| ≤ 4 := fun ρ hρ ↦ by
    have hρ_pos : 0 < ρ := by linarith [hρ.1]
    refine ⟨by rw [eulerStateOfPrimitive_def]; exact hρ.1, ?_, fun i ↦ ?_⟩
    · rw [eulerInternalEnergy_def, eulerStateOfPrimitive_def]
      change (5 / 2 : ℝ) ≤ (1 / (7 / 5 - 1) + ρ * 1 ^ 2 / 2) - (ρ * 1) ^ 2 / (2 * ρ)
      have hid : (1 / (7 / 5 - 1) + ρ * 1 ^ 2 / 2) - (ρ * 1) ^ 2 / (2 * ρ) = 5 / 2 := by
        field_simp [hρ_pos.ne']; ring
      linarith
    · rw [eulerStateOfPrimitive_def]
      fin_cases i <;> dsimp only [Fin.reduceFinMk]
      · change |ρ| ≤ 4; rw [abs_of_pos hρ_pos]; linarith [hρ.2]
      · change |ρ * 1| ≤ 4; rw [mul_one, abs_of_pos hρ_pos]; linarith [hρ.2]
      · change |1 / (7 / 5 - 1) + ρ * 1 ^ 2 / 2| ≤ 4
        rw [abs_of_pos (by linarith : (0 : ℝ) < 1 / (7 / 5 - 1) + ρ * 1 ^ 2 / 2)]
        linarith [hρ.2]
  have hAvg₀ : ∀ k : ℤ, (1 / 100 : ℝ) ≤ u₀.1 k 0 ∧ (5 / 2 : ℝ) ≤ eulerInternalEnergy (u₀.1 k) ∧
      ∀ i : Fin 3, |u₀.1 k i| ≤ 4 := fun k ↦ by
    obtain ⟨hm, heq⟩ := eulerDensityWaveData_avg_eq_primitive hN k
    dsimp only [u₀]; rw [heq]; exact hprim_box _ hm
  have hPt₀ : ∀ k : ℤ, (1 / 100 : ℝ) ≤ u₀.2 k 0 ∧ (5 / 2 : ℝ) ≤ eulerInternalEnergy (u₀.2 k) ∧
      ∀ i : Fin 3, |u₀.2 k i| ≤ 4 := fun k ↦
    hprim_box _ (eulerDensityWaveRho_mem_Icc ((k : ℝ) * dx))
  have hper₀ : ∀ j : ℤ, u₀.1 (j + N) = u₀.1 j ∧ u₀.2 (j + N) = u₀.2 j := fun j ↦ by
    have hshift : ∀ k : ℤ, ((k + (N : ℤ) : ℤ) : ℝ) * dx = (k : ℝ) * dx + 2 * Real.pi := fun k ↦ by
      dsimp only [dx]; push_cast; field_simp [hN_pos.ne']
    have hshift1 : (((j + (N : ℤ) : ℤ) : ℝ) + 1) * dx = ((j : ℝ) + 1) * dx + 2 * Real.pi := by
      dsimp only [dx]; push_cast; field_simp [hN_pos.ne']; ring
    refine ⟨?_, ?_⟩
    · obtain ⟨_, heq1⟩ := eulerDensityWaveData_avg_eq_primitive hN (j + N)
      obtain ⟨_, heq2⟩ := eulerDensityWaveData_avg_eq_primitive hN j
      dsimp only [u₀]; rw [heq1, heq2]
      have hbar_eq : (∫ x in (((j + (N : ℤ) : ℤ) : ℝ) * dx)..((((j + (N : ℤ) : ℤ) : ℝ) + 1) * dx),
          eulerDensityWaveRho x) / dx =
          (∫ x in ((j : ℝ) * dx)..(((j : ℝ) + 1) * dx), eulerDensityWaveRho x) / dx := by
        rw [integral_eulerDensityWaveRho, integral_eulerDensityWaveRho, hshift j, hshift1,
          Real.cos_add_two_pi, Real.cos_add_two_pi]
        ring
      rw [hbar_eq]
    · dsimp only [u₀, eulerDensityWaveData, eulerDensityWaveInitialState, eulerDensityWaveRho]
      rw [hshift j, Real.sin_add_two_pi]
  obtain ⟨dt_max, hpos, hcfl⟩ := exists_pos_dt_stage_cfl hγ hdx
    (by norm_num : (0 : ℝ) < 1 / 100) (by norm_num : (0 : ℝ) < 5 / 2)
    (by norm_num : (0 : ℝ) ≤ 4) hAvg₀ hPt₀
  exact ⟨dt_max, hpos, fun dt hdt ↦ shuOsherRK3_eulerPampa_conserved a (by omega) hγ hdx hdt.1
    (fun k ↦ ⟨mem_of_inCompactEulerBox (by norm_num) (by norm_num) (hAvg₀ k),
      mem_of_inCompactEulerBox (by norm_num) (by norm_num) (hPt₀ k)⟩) hper₀ (hcfl dt hdt)⟩

end Papers.arxiv_2410_14292
