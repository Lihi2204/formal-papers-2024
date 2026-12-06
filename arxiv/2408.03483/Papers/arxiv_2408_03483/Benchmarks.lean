module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa Engin Danis, Duc P. Truong, Derek
   DeSantis, Mark Petersen, Kim O. Rasmussen, Boian S. Alexandrov, "High-order Tensor-Train
   Finite Volume Method for Shallow Water Equations", arXiv:2408.03483 (v1),
   https://arxiv.org/abs/2408.03483v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_03483.ShallowWater
public import Papers.arxiv_2408_03483.FiniteVolumeNondim
public import Papers.arxiv_2408_03483.TensorTrainCore

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Analytical and Manufactured Benchmark Solutions for the 2D Shallow Water Equations

Formalization under standard Lean axioms of the analytical test suite and nonlinear manufactured
solution from Section 5 (Table 1, Sections 5.1–5.4) of `arXiv:2408.03483v1`:

1. **Standing physical parameters and scheme tuning table** (`SWEPhysicalParams`,
   `sweStandingParams`, `SchemeTuningParams`, `coastalKelvinTuning`, `inertiaGravityTuning`,
   `barotropicTideTuning`, `manufacturedTuning`).
2. **Coastal Kelvin wave (Section 5.1)**: general profile `kelvinWaveField` proved an
   exact classical solution of the linear SWEs for any differentiable waveform `ψ`, specialized to
   both the two-mode profile `coastalKelvinTwoModeField` and the literal printed formula
   `coastalKelvinPrintedField`, with `y`-periodicity and grid-independent rank-`1` tensor-train
   representation (`TensorTrain.AdmitsTTWithRanks ![1, 1, 1]`).
3. **Inertia-gravity wave (Section 5.2)**: single-mode `inertiaGravityModeField` with
   dispersion relation $\hat{\omega} = \sqrt{g H (k_x^2 + k_y^2) + f^2}$ proved an exact
   classical solution of the linear SWEs, two-mode superposition `inertiaGravityTwoModeField`
   proved a doubly periodic classical solution, and exact grid-independent TT rank bounds
   `![1, 2, 1]` (single mode) and `![1, 4, 1]` (two-mode superposition).
4. **Barotropic tide (Section 5.3)**: single-mode standing wave
   `barotropicTideModeField` proved an exact classical solution of the linear SWEs, resonant
   two-mode superposition `barotropicTideTwoModeField` proved a classical solution satisfying
   coastal/open-boundary resonance $u(t, 0, y) = 0$ and $\eta(t, L, y) = 0$, and exact rank-`1` TT
   representation (`![1, 1, 1]`).
5. **Nonlinear manufactured solution (Section 5.4)**: `manufacturedState` and exact
   closed-form `manufacturedSource` proved to satisfy the nonlinear SWE balance law identically,
   double periodicity, grid-independent TT rank bound `![1, 3, 1]` for $h$, strict depth positivity
   $999.99 \le h$, and geometric convergence of Algorithm 1 (`shallowWaterDepth_recip_error_le`
   with $\rho = 10^{-5}$).

## Source correspondence

- `arXiv:2408.03483v1`, Section 5, Table 1, Sections 5.1–5.4.

## Formalization Notes

- In Section 5.1 (`arXiv:2408.03483v1`, `text.tex`, lines 624–629), the displayed formulas for
  $\eta$ and $v$ print $k_y^{(1)}$ in the second sine term even though $k_y^{(2)} = 2 k_y^{(1)}$
  is defined on line 629. Both the intended two-mode wave (`coastalKelvinTwoModeWave`,
  `coastalKelvinTwoModeField`) and the literal printed waveform (`coastalKelvinPrintedWave`,
  `coastalKelvinPrintedField`) are formalized below.
-/

public section

namespace Papers.arxiv_2408_03483

open scoped Topology

/-! ### 1. Standing Physical Parameters & Scheme Tuning Table -/

/-- Physical parameters $(g, f, H, L, T_{\mathrm{final}})$ for a 2D shallow-water test case. -/
structure SWEPhysicalParams where
  /-- Gravitational acceleration $g$. -/
  g : ℝ
  /-- Coriolis parameter $f$. -/
  f : ℝ
  /-- Mean water depth $H$. -/
  H : ℝ
  /-- Horizontal domain side length $L$. -/
  L : ℝ
  /-- Final simulation time $T_{\mathrm{final}}$ in seconds. -/
  TFinal : ℝ

namespace SWEPhysicalParams

/-- Gravity-wave celerity $c = \sqrt{g H}$. -/
noncomputable def celerity (p : SWEPhysicalParams) : ℝ := Real.sqrt (p.g * p.H)

/-- Rossby radius of deformation $R = c / f$. -/
noncomputable def rossbyRadius (p : SWEPhysicalParams) : ℝ := p.celerity / p.f

theorem celerity_def (p : SWEPhysicalParams) : p.celerity = Real.sqrt (p.g * p.H) := by rfl

theorem rossbyRadius_def (p : SWEPhysicalParams) : p.rossbyRadius = p.celerity / p.f := by rfl

end SWEPhysicalParams

/-- Standing physical parameters $g = 10$, $f = 10^{-4}$, $H = 1000$ with domain length $L$ and
final time $T_{\mathrm{final}}$. -/
noncomputable def sweStandingParams (L TFinal : ℝ) : SWEPhysicalParams where
  g := 10
  f := 1 / 10000
  H := 1000
  L := L
  TFinal := TFinal

theorem sweStandingParams_def (L TFinal : ℝ) :
    sweStandingParams L TFinal =
      { g := 10, f := 1 / 10000, H := 1000, L := L, TFinal := TFinal } := by rfl

@[simp, grind =]
theorem sweStandingParams_celerity (L TFinal : ℝ) :
    (sweStandingParams L TFinal).celerity = 100 := by
  rw [SWEPhysicalParams.celerity_def, sweStandingParams]
  have h : (10 : ℝ) * 1000 = 100 ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]

@[simp, grind =]
theorem sweStandingParams_rossbyRadius (L TFinal : ℝ) :
    (sweStandingParams L TFinal).rossbyRadius = 10 ^ 6 := by
  rw [SWEPhysicalParams.rossbyRadius_def, sweStandingParams_celerity, sweStandingParams]
  norm_num

/-- Physical parameters for the Coastal Kelvin Wave test case ($L = 5 \times 10^6$, $T = 3$ hr). -/
noncomputable def coastalKelvinParams : SWEPhysicalParams :=
  sweStandingParams (5 * 10 ^ 6) (3 * 3600)

/-- Physical parameters for the Inertia-Gravity Wave test case ($L = 10^7$, $T = 3$ hr). -/
noncomputable def inertiaGravityParams : SWEPhysicalParams := sweStandingParams (10 ^ 7) (3 * 3600)

/-- Physical parameters for the Barotropic Tide test case ($H = 200$, $L = 25 \times 10^4$,
$T = 30$ min). -/
noncomputable def barotropicTideParams : SWEPhysicalParams where
  g := 10
  f := 1 / 10000
  H := 200
  L := 25 * 10 ^ 4
  TFinal := 30 * 60

/-- Physical parameters for the Nonlinear Manufactured Solution test case ($L = 10^7$,
$T = 3$ hr). -/
noncomputable def manufacturedParams : SWEPhysicalParams := sweStandingParams (10 ^ 7) (3 * 3600)

theorem coastalKelvinParams_def :
    coastalKelvinParams = sweStandingParams (5 * 10 ^ 6) (3 * 3600) := by rfl
theorem inertiaGravityParams_def :
    inertiaGravityParams = sweStandingParams (10 ^ 7) (3 * 3600) := by rfl
theorem barotropicTideParams_def :
    barotropicTideParams =
      { g := 10, f := 1 / 10000, H := 200, L := 25 * 10 ^ 4, TFinal := 30 * 60 } := by rfl
theorem manufacturedParams_def :
    manufacturedParams = sweStandingParams (10 ^ 7) (3 * 3600) := by rfl

theorem coastalKelvinParams_celerity_and_rossby :
    coastalKelvinParams.celerity = 100 ∧ coastalKelvinParams.rossbyRadius = 10 ^ 6 :=
  ⟨sweStandingParams_celerity _ _, sweStandingParams_rossbyRadius _ _⟩

theorem inertiaGravityParams_celerity_and_rossby :
    inertiaGravityParams.celerity = 100 ∧ inertiaGravityParams.rossbyRadius = 10 ^ 6 :=
  ⟨sweStandingParams_celerity _ _, sweStandingParams_rossbyRadius _ _⟩

theorem barotropicTideParams_celerity :
    barotropicTideParams.celerity = Real.sqrt 2000 := by
  rw [SWEPhysicalParams.celerity_def, barotropicTideParams]; norm_num

theorem manufacturedParams_celerity_and_rossby :
    manufacturedParams.celerity = 100 ∧ manufacturedParams.rossbyRadius = 10 ^ 6 :=
  ⟨sweStandingParams_celerity _ _, sweStandingParams_rossbyRadius _ _⟩

/-- Nondimensional time-step ratios and TT truncation constants $C_\varepsilon$ for Upwind3,
Upwind5, and WENO5. -/
structure SchemeTuningParams where
  /-- Time-step ratio $\Delta t / \Delta x$ for the 3rd-order upwind scheme. -/
  cflUpwind3 : ℝ
  /-- Time-step ratio $\Delta t / \Delta x^{5/3}$ for the 5th-order schemes. -/
  cfl5th : ℝ
  /-- TT truncation factor $C_\varepsilon$ for Upwind3. -/
  cepsUpwind3 : ℝ
  /-- TT truncation factor $C_\varepsilon$ for Upwind5. -/
  cepsUpwind5 : ℝ
  /-- TT truncation factor $C_\varepsilon$ for WENO5. -/
  cepsWENO5 : ℝ

/-- Nondimensional time-step and TT tolerance parameters for the Coastal Kelvin Wave. -/
noncomputable def coastalKelvinTuning : SchemeTuningParams where
  cflUpwind3 := 5 / 100000
  cfl5th := 25 / 100000
  cepsUpwind3 := 1
  cepsUpwind5 := 1
  cepsWENO5 := 1000

/-- Nondimensional time-step and TT tolerance parameters for the Inertia-Gravity Wave. -/
noncomputable def inertiaGravityTuning : SchemeTuningParams where
  cflUpwind3 := 1 / 10000
  cfl5th := 1 / 1000
  cepsUpwind3 := 1
  cepsUpwind5 := 1
  cepsWENO5 := 500

/-- Nondimensional time-step and TT tolerance parameters for the Barotropic Tide. -/
noncomputable def barotropicTideTuning : SchemeTuningParams where
  cflUpwind3 := 25 / 100000
  cfl5th := 5 / 10000
  cepsUpwind3 := 1
  cepsUpwind5 := 1
  cepsWENO5 := 1

/-- Nondimensional time-step and TT tolerance parameters for the Manufactured Solution. -/
noncomputable def manufacturedTuning : SchemeTuningParams where
  cflUpwind3 := 5 / 100000
  cfl5th := 5 / 1000
  cepsUpwind3 := 1 / 10000
  cepsUpwind5 := 1
  cepsWENO5 := 1

theorem coastalKelvinTuning_def :
    coastalKelvinTuning =
      { cflUpwind3 := 5 / 100000, cfl5th := 25 / 100000, cepsUpwind3 := 1, cepsUpwind5 := 1,
        cepsWENO5 := 1000 } := by rfl
theorem inertiaGravityTuning_def :
    inertiaGravityTuning =
      { cflUpwind3 := 1 / 10000, cfl5th := 1 / 1000, cepsUpwind3 := 1, cepsUpwind5 := 1,
        cepsWENO5 := 500 } := by rfl
theorem barotropicTideTuning_def :
    barotropicTideTuning =
      { cflUpwind3 := 25 / 100000, cfl5th := 5 / 10000, cepsUpwind3 := 1, cepsUpwind5 := 1,
        cepsWENO5 := 1 } := by rfl
theorem manufacturedTuning_def :
    manufacturedTuning =
      { cflUpwind3 := 5 / 100000, cfl5th := 5 / 1000, cepsUpwind3 := 1 / 10000, cepsUpwind5 := 1,
        cepsWENO5 := 1 } := by rfl

theorem coastalKelvinTuning_pos :
    0 < coastalKelvinTuning.cflUpwind3 ∧ 0 < coastalKelvinTuning.cfl5th ∧
      0 < coastalKelvinTuning.cepsUpwind3 ∧ 0 < coastalKelvinTuning.cepsUpwind5 ∧
      0 < coastalKelvinTuning.cepsWENO5 := by
  dsimp [coastalKelvinTuning]; norm_num

theorem inertiaGravityTuning_pos :
    0 < inertiaGravityTuning.cflUpwind3 ∧ 0 < inertiaGravityTuning.cfl5th ∧
      0 < inertiaGravityTuning.cepsUpwind3 ∧ 0 < inertiaGravityTuning.cepsUpwind5 ∧
      0 < inertiaGravityTuning.cepsWENO5 := by
  dsimp [inertiaGravityTuning]; norm_num

theorem barotropicTideTuning_pos :
    0 < barotropicTideTuning.cflUpwind3 ∧ 0 < barotropicTideTuning.cfl5th ∧
      0 < barotropicTideTuning.cepsUpwind3 ∧ 0 < barotropicTideTuning.cepsUpwind5 ∧
      0 < barotropicTideTuning.cepsWENO5 := by
  dsimp [barotropicTideTuning]; norm_num

theorem manufacturedTuning_pos :
    0 < manufacturedTuning.cflUpwind3 ∧ 0 < manufacturedTuning.cfl5th ∧
      0 < manufacturedTuning.cepsUpwind3 ∧ 0 < manufacturedTuning.cepsUpwind5 ∧
      0 < manufacturedTuning.cepsWENO5 := by
  dsimp [manufacturedTuning]; norm_num

/-! ### 2. Superposition Helper & Coastal Kelvin Wave -/

/-- Superposition principle for classical solutions of the linear Shallow Water Equations. -/
theorem isClassicalBalanceSolution_linearSWE_add (H g f : ℝ)
    {U₁ U₂ : ℝ → ℝ → ℝ → (Fin 3 → ℝ)}
    (h₁ : IsClassicalBalanceSolution (linearSWEFluxX H g) (linearSWEFluxY H g)
      (linearSWESource f) U₁)
    (h₂ : IsClassicalBalanceSolution (linearSWEFluxX H g) (linearSWEFluxY H g)
      (linearSWESource f) U₂) :
    IsClassicalBalanceSolution (linearSWEFluxX H g) (linearSWEFluxY H g)
      (linearSWESource f) (fun t x y ↦ U₁ t x y + U₂ t x y) := by
  rw [← show (fun t x y ↦ sweVec (U₁ t x y 0) (U₁ t x y 1) (U₁ t x y 2)) = U₁ by
      ext t x y; rw [sweVec_eta]] at h₁
  rw [← show (fun t x y ↦ sweVec (U₂ t x y 0) (U₂ t x y 1) (U₂ t x y 2)) = U₂ by
      ext t x y; rw [sweVec_eta]] at h₂
  rw [← show (fun t x y ↦ sweVec ((U₁ t x y + U₂ t x y) 0) ((U₁ t x y + U₂ t x y) 1)
      ((U₁ t x y + U₂ t x y) 2)) = fun t x y ↦ U₁ t x y + U₂ t x y by
      ext t x y; rw [sweVec_eta]]
  rw [isClassicalLinearSWESolution_iff] at h₁ h₂ ⊢
  obtain ⟨hdt₁, hdx₁, hdy₁, hpde₁⟩ := h₁
  obtain ⟨hdt₂, hdx₂, hdy₂, hpde₂⟩ := h₂
  refine ⟨fun t x y ↦ ⟨(hdt₁ t x y).1.add (hdt₂ t x y).1, (hdt₁ t x y).2.1.add (hdt₂ t x y).2.1,
      (hdt₁ t x y).2.2.add (hdt₂ t x y).2.2⟩,
    fun t x y ↦ ⟨(hdx₁ t x y).1.add (hdx₂ t x y).1, (hdx₁ t x y).2.1.add (hdx₂ t x y).2.1,
      (hdx₁ t x y).2.2.add (hdx₂ t x y).2.2⟩,
    fun t x y ↦ ⟨(hdy₁ t x y).1.add (hdy₂ t x y).1, (hdy₁ t x y).2.1.add (hdy₂ t x y).2.1,
      (hdy₁ t x y).2.2.add (hdy₂ t x y).2.2⟩, fun t x y ↦ ?_⟩
  obtain ⟨a₀, a₁, a₂⟩ := hpde₁ t x y
  obtain ⟨b₀, b₁, b₂⟩ := hpde₂ t x y
  refine ⟨?_, ?_, ?_⟩
  · change deriv ((fun τ ↦ U₁ τ x y 0) + (fun τ ↦ U₂ τ x y 0)) t +
        H * deriv ((fun ξ ↦ U₁ t ξ y 1) + (fun ξ ↦ U₂ t ξ y 1)) x +
        H * deriv ((fun ζ ↦ U₁ t x ζ 2) + (fun ζ ↦ U₂ t x ζ 2)) y = 0
    rw [deriv_add (hdt₁ t x y).1 (hdt₂ t x y).1, deriv_add (hdx₁ t x y).2.1 (hdx₂ t x y).2.1,
      deriv_add (hdy₁ t x y).2.2 (hdy₂ t x y).2.2]
    linear_combination a₀ + b₀
  · change deriv ((fun τ ↦ U₁ τ x y 1) + (fun τ ↦ U₂ τ x y 1)) t +
        g * deriv ((fun ξ ↦ U₁ t ξ y 0) + (fun ξ ↦ U₂ t ξ y 0)) x -
        f * (U₁ t x y 2 + U₂ t x y 2) = 0
    rw [deriv_add (hdt₁ t x y).2.1 (hdt₂ t x y).2.1, deriv_add (hdx₁ t x y).1 (hdx₂ t x y).1]
    linear_combination a₁ + b₁
  · change deriv ((fun τ ↦ U₁ τ x y 2) + (fun τ ↦ U₂ τ x y 2)) t +
        g * deriv ((fun ζ ↦ U₁ t x ζ 0) + (fun ζ ↦ U₂ t x ζ 0)) y +
        f * (U₁ t x y 1 + U₂ t x y 1) = 0
    rw [deriv_add (hdt₁ t x y).2.2 (hdt₂ t x y).2.2, deriv_add (hdy₁ t x y).1 (hdy₂ t x y).1]
    linear_combination a₂ + b₂

/-- General coastal Kelvin wave field $(\eta, u, v)^\top$ with waveform $\psi(y + c t)$ and
offshore exponential decay $\exp(-x / R)$, where $c = \sqrt{g H}$ and $R = c / f$. -/
noncomputable def kelvinWaveField (H g f : ℝ) (ψ : ℝ → ℝ) (t x y : ℝ) : Fin 3 → ℝ :=
  let c := Real.sqrt (g * H)
  let R := c / f
  sweVec (-H * ψ (y + c * t) * Real.exp (-x / R)) 0 (c * ψ (y + c * t) * Real.exp (-x / R))

theorem kelvinWaveField_def (H g f : ℝ) (ψ : ℝ → ℝ) (t x y : ℝ) :
    kelvinWaveField H g f ψ t x y =
      let c := Real.sqrt (g * H)
      let R := c / f
      sweVec (-H * ψ (y + c * t) * Real.exp (-x / R)) 0
        (c * ψ (y + c * t) * Real.exp (-x / R)) := by rfl

@[simp, grind =]
theorem kelvinWaveField_zero_idx (H g f : ℝ) (ψ : ℝ → ℝ) (t x y : ℝ) :
    kelvinWaveField H g f ψ t x y 0 =
      -H * ψ (y + Real.sqrt (g * H) * t) * Real.exp (-x / (Real.sqrt (g * H) / f)) := by
  simp only [kelvinWaveField_def, sweVec_zero]

@[simp, grind =]
theorem kelvinWaveField_one_idx (H g f : ℝ) (ψ : ℝ → ℝ) (t x y : ℝ) :
    kelvinWaveField H g f ψ t x y 1 = 0 := by
  simp only [kelvinWaveField_def, sweVec_one]

@[simp, grind =]
theorem kelvinWaveField_two_idx (H g f : ℝ) (ψ : ℝ → ℝ) (t x y : ℝ) :
    kelvinWaveField H g f ψ t x y 2 =
      Real.sqrt (g * H) * ψ (y + Real.sqrt (g * H) * t) *
        Real.exp (-x / (Real.sqrt (g * H) / f)) := by
  simp only [kelvinWaveField_def, sweVec_two]

/-- For any differentiable waveform $\psi : \mathbb{R} \to \mathbb{R}$, `kelvinWaveField H g f ψ`
is an exact classical solution of the linear Shallow Water Equations whenever $g > 0$, $H > 0$,
and $f \ne 0$. -/
theorem isClassicalLinearSWESolution_kelvinWaveField {H g f : ℝ}
    (hg : 0 < g) (hH : 0 < H) (hf : f ≠ 0) {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ) :
    IsClassicalBalanceSolution (linearSWEFluxX H g) (linearSWEFluxY H g) (linearSWESource f)
      (kelvinWaveField H g f ψ) := by
  set c := Real.sqrt (g * H)
  set R := c / f
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (mul_pos hg hH)
  have hc_sq : c ^ 2 = g * H := Real.sq_sqrt (mul_pos hg hH).le
  have hR_ne : R ≠ 0 := div_ne_zero hc_pos.ne' hf
  have harg_t : ∀ t y, HasDerivAt (fun τ ↦ y + c * τ) c t := fun t y ↦ by
    simpa using ((hasDerivAt_id t).const_mul c).const_add y
  have harg_y : ∀ t y, HasDerivAt (fun ζ ↦ ζ + c * t) 1 y := fun t y ↦ by
    simpa using (hasDerivAt_id y).add_const (c * t)
  have hexp_x : ∀ x, HasDerivAt (fun ξ ↦ Real.exp (-ξ / R)) (-(1 / R) * Real.exp (-x / R)) x :=
    fun x ↦ by
      have hlin : HasDerivAt (fun ξ ↦ -ξ / R) (-(1 / R)) x := by
        have h1 : HasDerivAt (fun ξ : ℝ ↦ -(1 / R) * ξ) (-(1 / R)) x := by
          simpa using (hasDerivAt_id x).const_mul (-(1 / R))
        have hfun : (fun ξ ↦ -ξ / R) = (fun ξ ↦ -(1 / R) * ξ) := by ext ξ; ring
        rwa [hfun]
      have hc := HasDerivAt.comp x (Real.hasDerivAt_exp (-x / R)) hlin
      have hfn : (Real.exp ∘ fun ξ ↦ -ξ / R) = fun ξ ↦ Real.exp (-ξ / R) := rfl
      have hval : Real.exp (-x / R) * -(1 / R) = -(1 / R) * Real.exp (-x / R) := by ring
      rw [hfn, hval] at hc; exact hc
  have hdη_t : ∀ t x y, HasDerivAt (fun τ ↦ kelvinWaveField H g f ψ τ x y 0)
      (-H * c * deriv ψ (y + c * t) * Real.exp (-x / R)) t := fun t x y ↦ by
    rw [show (fun τ ↦ kelvinWaveField H g f ψ τ x y 0) =
        fun τ ↦ -H * ψ (y + c * τ) * Real.exp (-x / R) by
      ext τ; simp only [kelvinWaveField_zero_idx, c, R]]
    have hcomp := (hψ (y + c * t)).hasDerivAt.comp t (harg_t t y)
    have hfn : (ψ ∘ fun τ ↦ y + c * τ) = fun τ ↦ ψ (y + c * τ) := rfl
    rw [hfn] at hcomp
    have hc := (hcomp.const_mul (-H)).mul_const (Real.exp (-x / R))
    have hval : -H * (deriv ψ (y + c * t) * c) * Real.exp (-x / R) =
        -H * c * deriv ψ (y + c * t) * Real.exp (-x / R) := by ring
    rwa [hval] at hc
  have hdη_x : ∀ t x y, HasDerivAt (fun ξ ↦ kelvinWaveField H g f ψ t ξ y 0)
      (-H * ψ (y + c * t) * (-(1 / R) * Real.exp (-x / R))) x := fun t x y ↦ by
    rw [show (fun ξ ↦ kelvinWaveField H g f ψ t ξ y 0) =
        fun ξ ↦ -H * ψ (y + c * t) * Real.exp (-ξ / R) by
      ext ξ; simp only [kelvinWaveField_zero_idx, c, R]]
    exact (hexp_x x).const_mul (-H * ψ (y + c * t))
  have hdη_y : ∀ t x y, HasDerivAt (fun ζ ↦ kelvinWaveField H g f ψ t x ζ 0)
      (-H * deriv ψ (y + c * t) * Real.exp (-x / R)) y := fun t x y ↦ by
    rw [show (fun ζ ↦ kelvinWaveField H g f ψ t x ζ 0) =
        fun ζ ↦ -H * ψ (ζ + c * t) * Real.exp (-x / R) by
      ext ζ; simp only [kelvinWaveField_zero_idx, c, R]]
    have hcomp := (hψ (y + c * t)).hasDerivAt.comp y (harg_y t y)
    have hfn : (ψ ∘ fun ζ ↦ ζ + c * t) = fun ζ ↦ ψ (ζ + c * t) := rfl
    rw [hfn] at hcomp
    have hc := (hcomp.const_mul (-H)).mul_const (Real.exp (-x / R))
    have hval : -H * (deriv ψ (y + c * t) * 1) * Real.exp (-x / R) =
        -H * deriv ψ (y + c * t) * Real.exp (-x / R) := by ring
    rwa [hval] at hc
  have hdv_t : ∀ t x y, HasDerivAt (fun τ ↦ kelvinWaveField H g f ψ τ x y 2)
      (c ^ 2 * deriv ψ (y + c * t) * Real.exp (-x / R)) t := fun t x y ↦ by
    rw [show (fun τ ↦ kelvinWaveField H g f ψ τ x y 2) =
        fun τ ↦ c * ψ (y + c * τ) * Real.exp (-x / R) by
      ext τ; simp only [kelvinWaveField_two_idx, c, R]]
    have hcomp := (hψ (y + c * t)).hasDerivAt.comp t (harg_t t y)
    have hfn : (ψ ∘ fun τ ↦ y + c * τ) = fun τ ↦ ψ (y + c * τ) := rfl
    rw [hfn] at hcomp
    have hc := (hcomp.const_mul c).mul_const (Real.exp (-x / R))
    have hval : c * (deriv ψ (y + c * t) * c) * Real.exp (-x / R) =
        c ^ 2 * deriv ψ (y + c * t) * Real.exp (-x / R) := by ring
    rwa [hval] at hc
  have hdv_x : ∀ t x y, HasDerivAt (fun ξ ↦ kelvinWaveField H g f ψ t ξ y 2)
      (c * ψ (y + c * t) * (-(1 / R) * Real.exp (-x / R))) x := fun t x y ↦ by
    rw [show (fun ξ ↦ kelvinWaveField H g f ψ t ξ y 2) =
        fun ξ ↦ c * ψ (y + c * t) * Real.exp (-ξ / R) by
      ext ξ; simp only [kelvinWaveField_two_idx, c, R]]
    exact (hexp_x x).const_mul (c * ψ (y + c * t))
  have hdv_y : ∀ t x y, HasDerivAt (fun ζ ↦ kelvinWaveField H g f ψ t x ζ 2)
      (c * deriv ψ (y + c * t) * Real.exp (-x / R)) y := fun t x y ↦ by
    rw [show (fun ζ ↦ kelvinWaveField H g f ψ t x ζ 2) =
        fun ζ ↦ c * ψ (ζ + c * t) * Real.exp (-x / R) by
      ext ζ; simp only [kelvinWaveField_two_idx, c, R]]
    have hcomp := (hψ (y + c * t)).hasDerivAt.comp y (harg_y t y)
    have hfn : (ψ ∘ fun ζ ↦ ζ + c * t) = fun ζ ↦ ψ (ζ + c * t) := rfl
    rw [hfn] at hcomp
    have hc := (hcomp.const_mul c).mul_const (Real.exp (-x / R))
    have hval : c * (deriv ψ (y + c * t) * 1) * Real.exp (-x / R) =
        c * deriv ψ (y + c * t) * Real.exp (-x / R) := by ring
    rwa [hval] at hc
  rw [← show (fun t x y ↦ sweVec (kelvinWaveField H g f ψ t x y 0)
      (kelvinWaveField H g f ψ t x y 1) (kelvinWaveField H g f ψ t x y 2)) =
      kelvinWaveField H g f ψ by ext t x y; rw [sweVec_eta]]
  rw [isClassicalLinearSWESolution_iff]
  refine ⟨fun t x y ↦ ⟨(hdη_t t x y).differentiableAt,
      by simp only [kelvinWaveField_one_idx, differentiableAt_const],
      (hdv_t t x y).differentiableAt⟩,
    fun t x y ↦ ⟨(hdη_x t x y).differentiableAt,
      by simp only [kelvinWaveField_one_idx, differentiableAt_const],
      (hdv_x t x y).differentiableAt⟩,
    fun t x y ↦ ⟨(hdη_y t x y).differentiableAt,
      by simp only [kelvinWaveField_one_idx, differentiableAt_const],
      (hdv_y t x y).differentiableAt⟩, fun t x y ↦ ?_⟩
  rw [(hdη_t t x y).deriv, (hdη_x t x y).deriv, (hdη_y t x y).deriv, (hdv_t t x y).deriv,
    (hdv_y t x y).deriv]
  have hkv2 : kelvinWaveField H g f ψ t x y 2 = c * ψ (y + c * t) * Real.exp (-x / R) := by
    simp only [kelvinWaveField_two_idx, c, R]
  simp only [kelvinWaveField_one_idx, hkv2, deriv_const]
  refine ⟨by ring, ?_, ?_⟩
  · have hcor : g * (-H * ψ (y + c * t) * (-(1 / R) * Real.exp (-x / R))) -
        f * (c * ψ (y + c * t) * Real.exp (-x / R)) =
        ψ (y + c * t) * Real.exp (-x / R) * (g * H - c ^ 2) / R := by
      simp only [R]; field_simp [hf, hc_pos.ne']
    rw [zero_add, hcor, hc_sq]; ring
  · calc c ^ 2 * deriv ψ (y + c * t) * Real.exp (-x / R) +
          g * (-H * deriv ψ (y + c * t) * Real.exp (-x / R)) + f * 0
        = deriv ψ (y + c * t) * Real.exp (-x / R) * (c ^ 2 - g * H) := by ring
      _ = 0 := by rw [hc_sq]; ring

/-- Two-mode Coastal Kelvin Wave waveform $\psi(s) = \hat{\eta}^{(1)} \sin(k_y^{(1)} s) +
\hat{\eta}^{(2)} \sin(k_y^{(2)} s)$ with $\hat{\eta}^{(1)} = 10^{-4}$,
$\hat{\eta}^{(2)} = 2 \times 10^{-4}$, $k_y^{(1)} = 2\pi / L$, and $k_y^{(2)} = 4\pi / L$. -/
noncomputable def coastalKelvinTwoModeWave (L s : ℝ) : ℝ :=
  (1 / 10000) * Real.sin ((2 * Real.pi / L) * s) +
    (2 / 10000) * Real.sin ((4 * Real.pi / L) * s)

/-- Literal printed Coastal Kelvin Wave waveform
$\psi_{\mathrm{lit}}(s) = \hat{\eta}^{(1)} \sin(k_y^{(1)} s) +
\hat{\eta}^{(2)} \sin(k_y^{(1)} s)$. -/
noncomputable def coastalKelvinPrintedWave (L s : ℝ) : ℝ :=
  (1 / 10000) * Real.sin ((2 * Real.pi / L) * s) +
    (2 / 10000) * Real.sin ((2 * Real.pi / L) * s)

/-- Two-mode Coastal Kelvin Wave solution field. -/
noncomputable def coastalKelvinTwoModeField (H g f L : ℝ) : ℝ → ℝ → ℝ → (Fin 3 → ℝ) :=
  kelvinWaveField H g f (coastalKelvinTwoModeWave L)

/-- Literal printed Coastal Kelvin Wave solution field. -/
noncomputable def coastalKelvinPrintedField (H g f L : ℝ) : ℝ → ℝ → ℝ → (Fin 3 → ℝ) :=
  kelvinWaveField H g f (coastalKelvinPrintedWave L)

theorem coastalKelvinTwoModeWave_def (L s : ℝ) :
    coastalKelvinTwoModeWave L s =
      (1 / 10000) * Real.sin ((2 * Real.pi / L) * s) +
        (2 / 10000) * Real.sin ((4 * Real.pi / L) * s) := by rfl

theorem coastalKelvinPrintedWave_def (L s : ℝ) :
    coastalKelvinPrintedWave L s =
      (1 / 10000) * Real.sin ((2 * Real.pi / L) * s) +
        (2 / 10000) * Real.sin ((2 * Real.pi / L) * s) := by rfl

theorem coastalKelvinTwoModeField_def (H g f L : ℝ) :
    coastalKelvinTwoModeField H g f L = kelvinWaveField H g f (coastalKelvinTwoModeWave L) := by rfl

theorem coastalKelvinPrintedField_def (H g f L : ℝ) :
    coastalKelvinPrintedField H g f L = kelvinWaveField H g f (coastalKelvinPrintedWave L) := by rfl

private lemma differentiable_coastalKelvinTwoModeWave (L : ℝ) :
    Differentiable ℝ (coastalKelvinTwoModeWave L) :=
  ((Real.differentiable_sin.comp (differentiable_id.const_mul _)).const_mul _).add
    ((Real.differentiable_sin.comp (differentiable_id.const_mul _)).const_mul _)

private lemma differentiable_coastalKelvinPrintedWave (L : ℝ) :
    Differentiable ℝ (coastalKelvinPrintedWave L) :=
  ((Real.differentiable_sin.comp (differentiable_id.const_mul _)).const_mul _).add
    ((Real.differentiable_sin.comp (differentiable_id.const_mul _)).const_mul _)

/-- The two-mode Coastal Kelvin Wave is an exact classical solution of the linear SWEs. -/
theorem isClassicalLinearSWESolution_coastalKelvinTwoMode {H g f : ℝ}
    (hg : 0 < g) (hH : 0 < H) (hf : f ≠ 0) (L : ℝ) :
    IsClassicalBalanceSolution (linearSWEFluxX H g) (linearSWEFluxY H g) (linearSWESource f)
      (coastalKelvinTwoModeField H g f L) :=
  isClassicalLinearSWESolution_kelvinWaveField hg hH hf (differentiable_coastalKelvinTwoModeWave L)

/-- The literal printed Coastal Kelvin Wave is also an exact classical solution of the linear
SWEs. -/
theorem isClassicalLinearSWESolution_coastalKelvinPrinted {H g f : ℝ}
    (hg : 0 < g) (hH : 0 < H) (hf : f ≠ 0) (L : ℝ) :
    IsClassicalBalanceSolution (linearSWEFluxX H g) (linearSWEFluxY H g) (linearSWESource f)
      (coastalKelvinPrintedField H g f L) :=
  isClassicalLinearSWESolution_kelvinWaveField hg hH hf (differentiable_coastalKelvinPrintedWave L)

/-- Periodicity of `coastalKelvinTwoModeField` in $y$ with period $L$ for $L \ne 0$. -/
theorem coastalKelvinTwoModeField_periodic_y {L : ℝ} (hL : L ≠ 0) (H g f t x y : ℝ) :
    coastalKelvinTwoModeField H g f L t x (y + L) = coastalKelvinTwoModeField H g f L t x y := by
  have h1 : (2 * Real.pi / L) * ((y + L) + Real.sqrt (g * H) * t) =
      (2 * Real.pi / L) * (y + Real.sqrt (g * H) * t) + 2 * Real.pi := by
    field_simp [hL]; ring
  have h2 : (4 * Real.pi / L) * ((y + L) + Real.sqrt (g * H) * t) =
      (4 * Real.pi / L) * (y + Real.sqrt (g * H) * t) + 2 * Real.pi + 2 * Real.pi := by
    field_simp [hL]; ring
  have hw : coastalKelvinTwoModeWave L ((y + L) + Real.sqrt (g * H) * t) =
      coastalKelvinTwoModeWave L (y + Real.sqrt (g * H) * t) := by
    simp only [coastalKelvinTwoModeWave_def, h1, h2, Real.sin_add_two_pi]
  simp only [coastalKelvinTwoModeField_def, kelvinWaveField_def, hw]

/-- Periodicity of `coastalKelvinPrintedField` in $y$ with period $L$ for $L \ne 0$. -/
theorem coastalKelvinPrintedField_periodic_y {L : ℝ} (hL : L ≠ 0) (H g f t x y : ℝ) :
    coastalKelvinPrintedField H g f L t x (y + L) = coastalKelvinPrintedField H g f L t x y := by
  have h1 : (2 * Real.pi / L) * ((y + L) + Real.sqrt (g * H) * t) =
      (2 * Real.pi / L) * (y + Real.sqrt (g * H) * t) + 2 * Real.pi := by
    field_simp [hL]; ring
  have hw : coastalKelvinPrintedWave L ((y + L) + Real.sqrt (g * H) * t) =
      coastalKelvinPrintedWave L (y + Real.sqrt (g * H) * t) := by
    simp only [coastalKelvinPrintedWave_def, h1, Real.sin_add_two_pi]
  simp only [coastalKelvinPrintedField_def, kelvinWaveField_def, hw]

/-- **Grid-independent rank-`1` TT representation of any Kelvin wave**: for every component
`comp : Fin 3`, `kelvinWaveField H g f ψ t (xGrid i) (yGrid j) comp` admits bond ranks
`![1, 1, 1]` on any $N_x \times N_y$ Cartesian grid. -/
theorem admitsTTWithRanks_kelvinWaveField (H g f : ℝ) (ψ : ℝ → ℝ) (t : ℝ)
    {Nx Ny : ℕ} (xGrid : Fin Nx → ℝ) (yGrid : Fin Ny → ℝ) (comp : Fin 3) :
    TensorTrain.AdmitsTTWithRanks ![1, 1, 1]
      (fun idx : (p : Fin 2) → Fin (![Nx, Ny] p) ↦
        kelvinWaveField H g f ψ t (xGrid (idx 0)) (yGrid (idx 1)) comp) := by
  set c := Real.sqrt (g * H)
  set R := c / f
  let a : Fin Nx → ℝ := fun i ↦ match comp with
    | 0 => -H * Real.exp (-xGrid i / R)
    | 1 => 0
    | 2 => c * Real.exp (-xGrid i / R)
  let b : Fin Ny → ℝ := fun j ↦ ψ (yGrid j + c * t)
  let G₁ : Matrix (Fin Nx) (Fin 1) ℝ := Matrix.of fun i _ ↦ a i
  let G₂ : Matrix (Fin 1) (Fin Ny) ℝ := Matrix.of fun _ j ↦ b j
  have hmul : ∀ (i : Fin Nx) (j : Fin Ny),
      kelvinWaveField H g f ψ t (xGrid i) (yGrid j) comp = (G₁ * G₂) i j := by
    intro i j
    rw [Matrix.mul_apply, Fin.sum_univ_one]
    fin_cases comp <;> simp [G₁, G₂, a, b, c, R] <;> ring
  have hfn : (fun idx : (p : Fin 2) → Fin (![Nx, Ny] p) ↦
      kelvinWaveField H g f ψ t (xGrid (idx 0)) (yGrid (idx 1)) comp) =
      fun idx ↦ (G₁ * G₂) (idx 0) (idx 1) := funext fun idx ↦ hmul (idx 0) (idx 1)
  rw [hfn]
  exact admitsTTWithRanks_tt2DOfMatrices G₁ G₂

/-- Grid-independent rank-`1` TT representation of `coastalKelvinTwoModeField`. -/
theorem admitsTTWithRanks_coastalKelvinTwoModeField (H g f L t : ℝ)
    {Nx Ny : ℕ} (xGrid : Fin Nx → ℝ) (yGrid : Fin Ny → ℝ) (comp : Fin 3) :
    TensorTrain.AdmitsTTWithRanks ![1, 1, 1]
      (fun idx : (p : Fin 2) → Fin (![Nx, Ny] p) ↦
        coastalKelvinTwoModeField H g f L t (xGrid (idx 0)) (yGrid (idx 1)) comp) :=
  admitsTTWithRanks_kelvinWaveField H g f (coastalKelvinTwoModeWave L) t xGrid yGrid comp

/-- Grid-independent rank-`1` TT representation of `coastalKelvinPrintedField`. -/
theorem admitsTTWithRanks_coastalKelvinPrintedField (H g f L t : ℝ)
    {Nx Ny : ℕ} (xGrid : Fin Nx → ℝ) (yGrid : Fin Ny → ℝ) (comp : Fin 3) :
    TensorTrain.AdmitsTTWithRanks ![1, 1, 1]
      (fun idx : (p : Fin 2) → Fin (![Nx, Ny] p) ↦
        coastalKelvinPrintedField H g f L t (xGrid (idx 0)) (yGrid (idx 1)) comp) :=
  admitsTTWithRanks_kelvinWaveField H g f (coastalKelvinPrintedWave L) t xGrid yGrid comp

/-! ### 3. Inertia-Gravity Wave -/

/-- Inertia-gravity wave dispersion frequency $\hat{\omega} = \sqrt{g H (k_x^2 + k_y^2) + f^2}$. -/
noncomputable def inertiaGravityFreq (H g f kx ky : ℝ) : ℝ :=
  Real.sqrt (g * H * (kx ^ 2 + ky ^ 2) + f ^ 2)

theorem inertiaGravityFreq_def (H g f kx ky : ℝ) :
    inertiaGravityFreq H g f kx ky = Real.sqrt (g * H * (kx ^ 2 + ky ^ 2) + f ^ 2) := by rfl

/-- Exact dispersion identity $\hat{\omega}^2 - f^2 = g H (k_x^2 + k_y^2)$ and positivity when
$g > 0$, $H > 0$, and $k_x^2 + k_y^2 \ne 0$. -/
theorem inertiaGravityFreq_sq_sub_sq {H g f kx ky : ℝ}
    (hg : 0 < g) (hH : 0 < H) (hk : kx ^ 2 + ky ^ 2 ≠ 0) :
    inertiaGravityFreq H g f kx ky ^ 2 - f ^ 2 = g * H * (kx ^ 2 + ky ^ 2) ∧
      0 < inertiaGravityFreq H g f kx ky ^ 2 - f ^ 2 := by
  have hk_pos : 0 < kx ^ 2 + ky ^ 2 :=
    lt_of_le_of_ne (add_nonneg (sq_nonneg kx) (sq_nonneg ky)) hk.symm
  have hghk_pos : 0 < g * H * (kx ^ 2 + ky ^ 2) := mul_pos (mul_pos hg hH) hk_pos
  have hsq : inertiaGravityFreq H g f kx ky ^ 2 = g * H * (kx ^ 2 + ky ^ 2) + f ^ 2 :=
    Real.sq_sqrt (by linarith [sq_nonneg f])
  exact ⟨by linarith, by linarith⟩

/-- Single-mode Inertia-Gravity Wave state vector $(\eta, u, v)^\top$. -/
noncomputable def inertiaGravityModeField (H g f ηHat kx ky : ℝ) (t x y : ℝ) : Fin 3 → ℝ :=
  let ωHat := inertiaGravityFreq H g f kx ky
  let θ := kx * x + ky * y - ωHat * t
  let amp := g * ηHat / (ωHat ^ 2 - f ^ 2)
  sweVec (ηHat * Real.cos θ)
    (amp * (ωHat * kx * Real.cos θ - f * ky * Real.sin θ))
    (amp * (ωHat * ky * Real.cos θ + f * kx * Real.sin θ))

theorem inertiaGravityModeField_def (H g f ηHat kx ky t x y : ℝ) :
    inertiaGravityModeField H g f ηHat kx ky t x y =
      let ωHat := inertiaGravityFreq H g f kx ky
      let θ := kx * x + ky * y - ωHat * t
      let amp := g * ηHat / (ωHat ^ 2 - f ^ 2)
      sweVec (ηHat * Real.cos θ)
        (amp * (ωHat * kx * Real.cos θ - f * ky * Real.sin θ))
        (amp * (ωHat * ky * Real.cos θ + f * kx * Real.sin θ)) := by rfl

private lemma hasDerivAt_cos_linear (a b s : ℝ) :
    HasDerivAt (fun z : ℝ ↦ Real.cos (a * z + b)) (-a * Real.sin (a * s + b)) s := by
  have h1 : HasDerivAt (fun z : ℝ ↦ a * z + b) a s := by
    simpa using ((hasDerivAt_id s).const_mul a).add_const b
  have hc := HasDerivAt.comp s (Real.hasDerivAt_cos (a * s + b)) h1
  have hfn : (Real.cos ∘ fun z : ℝ ↦ a * z + b) = fun z : ℝ ↦ Real.cos (a * z + b) := rfl
  rw [hfn] at hc
  convert hc using 1; ring

private lemma hasDerivAt_sin_linear (a b s : ℝ) :
    HasDerivAt (fun z : ℝ ↦ Real.sin (a * z + b)) (a * Real.cos (a * s + b)) s := by
  have h1 : HasDerivAt (fun z : ℝ ↦ a * z + b) a s := by
    simpa using ((hasDerivAt_id s).const_mul a).add_const b
  have hc := HasDerivAt.comp s (Real.hasDerivAt_sin (a * s + b)) h1
  have hfn : (Real.sin ∘ fun z : ℝ ↦ a * z + b) = fun z : ℝ ↦ Real.sin (a * z + b) := rfl
  rw [hfn] at hc
  convert hc using 1; ring

/-- Single-mode `inertiaGravityModeField` is an exact classical solution of the linear SWEs
whenever $g > 0$, $H > 0$, and $k_x^2 + k_y^2 \ne 0$. -/
theorem isClassicalLinearSWESolution_inertiaGravityMode {H g f : ℝ}
    (hg : 0 < g) (hH : 0 < H) (ηHat : ℝ) {kx ky : ℝ} (hk : kx ^ 2 + ky ^ 2 ≠ 0) :
    IsClassicalBalanceSolution (linearSWEFluxX H g) (linearSWEFluxY H g) (linearSWESource f)
      (inertiaGravityModeField H g f ηHat kx ky) := by
  set ω := inertiaGravityFreq H g f kx ky
  set A := g * ηHat / (ω ^ 2 - f ^ 2)
  obtain ⟨hdisp, hdisp_pos⟩ := inertiaGravityFreq_sq_sub_sq hg hH hk
  change ω ^ 2 - f ^ 2 = g * H * (kx ^ 2 + ky ^ 2) at hdisp
  have hA_rel : g * ηHat * (ω ^ 2 - f ^ 2)⁻¹ * (ω ^ 2 - f ^ 2) = g * ηHat :=
    div_mul_cancel₀ _ hdisp_pos.ne'
  let θ : ℝ → ℝ → ℝ → ℝ := fun t x y ↦ kx * x + ky * y - ω * t
  have hcos_t : ∀ t x y, HasDerivAt (fun τ ↦ Real.cos (θ τ x y)) (ω * Real.sin (θ t x y)) t :=
    fun t x y ↦ by
      have h := hasDerivAt_cos_linear (-ω) (kx * x + ky * y) t
      have h1 : (fun τ ↦ Real.cos (θ τ x y)) = fun τ ↦ Real.cos (-ω * τ + (kx * x + ky * y)) := by
        ext τ; dsimp only [θ]; congr 1; ring
      have h2 : -(-ω) * Real.sin (-ω * t + (kx * x + ky * y)) = ω * Real.sin (θ t x y) := by
        have harg : -ω * t + (kx * x + ky * y) = θ t x y := by dsimp only [θ]; ring
        rw [harg]; ring
      rw [h1, ← h2]; exact h
  have hsin_t : ∀ t x y, HasDerivAt (fun τ ↦ Real.sin (θ τ x y)) (-ω * Real.cos (θ t x y)) t :=
    fun t x y ↦ by
      have h := hasDerivAt_sin_linear (-ω) (kx * x + ky * y) t
      have h1 : (fun τ ↦ Real.sin (θ τ x y)) = fun τ ↦ Real.sin (-ω * τ + (kx * x + ky * y)) := by
        ext τ; dsimp only [θ]; congr 1; ring
      have h2 : (-ω) * Real.cos (-ω * t + (kx * x + ky * y)) = -ω * Real.cos (θ t x y) := by
        have harg : -ω * t + (kx * x + ky * y) = θ t x y := by dsimp only [θ]; ring
        rw [harg]
      rw [h1, ← h2]; exact h
  have hcos_x : ∀ t x y, HasDerivAt (fun ξ ↦ Real.cos (θ t ξ y)) (-kx * Real.sin (θ t x y)) x :=
    fun t x y ↦ by
      have h := hasDerivAt_cos_linear kx (ky * y - ω * t) x
      have h1 : (fun ξ ↦ Real.cos (θ t ξ y)) = fun ξ ↦ Real.cos (kx * ξ + (ky * y - ω * t)) := by
        ext ξ; dsimp only [θ]; congr 1; ring
      have h2 : -kx * Real.sin (kx * x + (ky * y - ω * t)) = -kx * Real.sin (θ t x y) := by
        have harg : kx * x + (ky * y - ω * t) = θ t x y := by dsimp only [θ]; ring
        rw [harg]
      rw [h1, ← h2]; exact h
  have hsin_x : ∀ t x y, HasDerivAt (fun ξ ↦ Real.sin (θ t ξ y)) (kx * Real.cos (θ t x y)) x :=
    fun t x y ↦ by
      have h := hasDerivAt_sin_linear kx (ky * y - ω * t) x
      have h1 : (fun ξ ↦ Real.sin (θ t ξ y)) = fun ξ ↦ Real.sin (kx * ξ + (ky * y - ω * t)) := by
        ext ξ; dsimp only [θ]; congr 1; ring
      have h2 : kx * Real.cos (kx * x + (ky * y - ω * t)) = kx * Real.cos (θ t x y) := by
        have harg : kx * x + (ky * y - ω * t) = θ t x y := by dsimp only [θ]; ring
        rw [harg]
      rw [h1, ← h2]; exact h
  have hcos_y : ∀ t x y, HasDerivAt (fun ζ ↦ Real.cos (θ t x ζ)) (-ky * Real.sin (θ t x y)) y :=
    fun t x y ↦ by
      have h := hasDerivAt_cos_linear ky (kx * x - ω * t) y
      have h1 : (fun ζ ↦ Real.cos (θ t x ζ)) = fun ζ ↦ Real.cos (ky * ζ + (kx * x - ω * t)) := by
        ext ζ; dsimp only [θ]; congr 1; ring
      have h2 : -ky * Real.sin (ky * y + (kx * x - ω * t)) = -ky * Real.sin (θ t x y) := by
        have harg : ky * y + (kx * x - ω * t) = θ t x y := by dsimp only [θ]; ring
        rw [harg]
      rw [h1, ← h2]; exact h
  have hsin_y : ∀ t x y, HasDerivAt (fun ζ ↦ Real.sin (θ t x ζ)) (ky * Real.cos (θ t x y)) y :=
    fun t x y ↦ by
      have h := hasDerivAt_sin_linear ky (kx * x - ω * t) y
      have h1 : (fun ζ ↦ Real.sin (θ t x ζ)) = fun ζ ↦ Real.sin (ky * ζ + (kx * x - ω * t)) := by
        ext ζ; dsimp only [θ]; congr 1; ring
      have h2 : ky * Real.cos (ky * y + (kx * x - ω * t)) = ky * Real.cos (θ t x y) := by
        have harg : ky * y + (kx * x - ω * t) = θ t x y := by dsimp only [θ]; ring
        rw [harg]
      rw [h1, ← h2]; exact h
  have hd0_t : ∀ t x y, HasDerivAt (fun τ ↦ inertiaGravityModeField H g f ηHat kx ky τ x y 0)
      (ηHat * (ω * Real.sin (θ t x y))) t := fun t x y ↦ by
    rw [show (fun τ ↦ inertiaGravityModeField H g f ηHat kx ky τ x y 0) =
        fun τ ↦ ηHat * Real.cos (θ τ x y) by
      ext τ; simp only [inertiaGravityModeField_def, ω, θ, sweVec_zero]]
    exact (hcos_t t x y).const_mul ηHat
  have hd1_t : ∀ t x y, HasDerivAt (fun τ ↦ inertiaGravityModeField H g f ηHat kx ky τ x y 1)
      (A * (ω * kx * (ω * Real.sin (θ t x y)) - f * ky * (-ω * Real.cos (θ t x y)))) t :=
    fun t x y ↦ by
      rw [show (fun τ ↦ inertiaGravityModeField H g f ηHat kx ky τ x y 1) =
          fun τ ↦ A * (ω * kx * Real.cos (θ τ x y) - f * ky * Real.sin (θ τ x y)) by
        ext τ; simp only [inertiaGravityModeField_def, ω, A, θ, sweVec_one]]
      exact (((hcos_t t x y).const_mul (ω * kx)).sub
        ((hsin_t t x y).const_mul (f * ky))).const_mul A
  have hd2_t : ∀ t x y, HasDerivAt (fun τ ↦ inertiaGravityModeField H g f ηHat kx ky τ x y 2)
      (A * (ω * ky * (ω * Real.sin (θ t x y)) + f * kx * (-ω * Real.cos (θ t x y)))) t :=
    fun t x y ↦ by
      rw [show (fun τ ↦ inertiaGravityModeField H g f ηHat kx ky τ x y 2) =
          fun τ ↦ A * (ω * ky * Real.cos (θ τ x y) + f * kx * Real.sin (θ τ x y)) by
        ext τ; simp only [inertiaGravityModeField_def, ω, A, θ, sweVec_two]]
      exact (((hcos_t t x y).const_mul (ω * ky)).add
        ((hsin_t t x y).const_mul (f * kx))).const_mul A
  have hd0_x : ∀ t x y, HasDerivAt (fun ξ ↦ inertiaGravityModeField H g f ηHat kx ky t ξ y 0)
      (ηHat * (-kx * Real.sin (θ t x y))) x := fun t x y ↦ by
    rw [show (fun ξ ↦ inertiaGravityModeField H g f ηHat kx ky t ξ y 0) =
        fun ξ ↦ ηHat * Real.cos (θ t ξ y) by
      ext ξ; simp only [inertiaGravityModeField_def, ω, θ, sweVec_zero]]
    exact (hcos_x t x y).const_mul ηHat
  have hd1_x : ∀ t x y, HasDerivAt (fun ξ ↦ inertiaGravityModeField H g f ηHat kx ky t ξ y 1)
      (A * (ω * kx * (-kx * Real.sin (θ t x y)) - f * ky * (kx * Real.cos (θ t x y)))) x :=
    fun t x y ↦ by
      rw [show (fun ξ ↦ inertiaGravityModeField H g f ηHat kx ky t ξ y 1) =
          fun ξ ↦ A * (ω * kx * Real.cos (θ t ξ y) - f * ky * Real.sin (θ t ξ y)) by
        ext ξ; simp only [inertiaGravityModeField_def, ω, A, θ, sweVec_one]]
      exact (((hcos_x t x y).const_mul (ω * kx)).sub
        ((hsin_x t x y).const_mul (f * ky))).const_mul A
  have hd2_x : ∀ t x y, HasDerivAt (fun ξ ↦ inertiaGravityModeField H g f ηHat kx ky t ξ y 2)
      (A * (ω * ky * (-kx * Real.sin (θ t x y)) + f * kx * (kx * Real.cos (θ t x y)))) x :=
    fun t x y ↦ by
      rw [show (fun ξ ↦ inertiaGravityModeField H g f ηHat kx ky t ξ y 2) =
          fun ξ ↦ A * (ω * ky * Real.cos (θ t ξ y) + f * kx * Real.sin (θ t ξ y)) by
        ext ξ; simp only [inertiaGravityModeField_def, ω, A, θ, sweVec_two]]
      exact (((hcos_x t x y).const_mul (ω * ky)).add
        ((hsin_x t x y).const_mul (f * kx))).const_mul A
  have hd0_y : ∀ t x y, HasDerivAt (fun ζ ↦ inertiaGravityModeField H g f ηHat kx ky t x ζ 0)
      (ηHat * (-ky * Real.sin (θ t x y))) y := fun t x y ↦ by
    rw [show (fun ζ ↦ inertiaGravityModeField H g f ηHat kx ky t x ζ 0) =
        fun ζ ↦ ηHat * Real.cos (θ t x ζ) by
      ext ζ; simp only [inertiaGravityModeField_def, ω, θ, sweVec_zero]]
    exact (hcos_y t x y).const_mul ηHat
  have hd1_y : ∀ t x y, HasDerivAt (fun ζ ↦ inertiaGravityModeField H g f ηHat kx ky t x ζ 1)
      (A * (ω * kx * (-ky * Real.sin (θ t x y)) - f * ky * (ky * Real.cos (θ t x y)))) y :=
    fun t x y ↦ by
      rw [show (fun ζ ↦ inertiaGravityModeField H g f ηHat kx ky t x ζ 1) =
          fun ζ ↦ A * (ω * kx * Real.cos (θ t x ζ) - f * ky * Real.sin (θ t x ζ)) by
        ext ζ; simp only [inertiaGravityModeField_def, ω, A, θ, sweVec_one]]
      exact (((hcos_y t x y).const_mul (ω * kx)).sub
        ((hsin_y t x y).const_mul (f * ky))).const_mul A
  have hd2_y : ∀ t x y, HasDerivAt (fun ζ ↦ inertiaGravityModeField H g f ηHat kx ky t x ζ 2)
      (A * (ω * ky * (-ky * Real.sin (θ t x y)) + f * kx * (ky * Real.cos (θ t x y)))) y :=
    fun t x y ↦ by
      rw [show (fun ζ ↦ inertiaGravityModeField H g f ηHat kx ky t x ζ 2) =
          fun ζ ↦ A * (ω * ky * Real.cos (θ t x ζ) + f * kx * Real.sin (θ t x ζ)) by
        ext ζ; simp only [inertiaGravityModeField_def, ω, A, θ, sweVec_two]]
      exact (((hcos_y t x y).const_mul (ω * ky)).add
        ((hsin_y t x y).const_mul (f * kx))).const_mul A
  rw [← show (fun t x y ↦ sweVec (inertiaGravityModeField H g f ηHat kx ky t x y 0)
      (inertiaGravityModeField H g f ηHat kx ky t x y 1)
      (inertiaGravityModeField H g f ηHat kx ky t x y 2)) =
      inertiaGravityModeField H g f ηHat kx ky by ext t x y; rw [sweVec_eta]]
  rw [isClassicalLinearSWESolution_iff]
  refine ⟨fun t x y ↦ ⟨(hd0_t t x y).differentiableAt, (hd1_t t x y).differentiableAt,
      (hd2_t t x y).differentiableAt⟩,
    fun t x y ↦ ⟨(hd0_x t x y).differentiableAt, (hd1_x t x y).differentiableAt,
      (hd2_x t x y).differentiableAt⟩,
    fun t x y ↦ ⟨(hd0_y t x y).differentiableAt, (hd1_y t x y).differentiableAt,
      (hd2_y t x y).differentiableAt⟩, fun t x y ↦ ?_⟩
  rw [(hd0_t t x y).deriv, (hd1_t t x y).deriv, (hd2_t t x y).deriv,
    (hd0_x t x y).deriv, (hd1_x t x y).deriv, (hd0_y t x y).deriv, (hd2_y t x y).deriv]
  simp only [inertiaGravityModeField_def, A, sweVec_one, sweVec_two, div_eq_mul_inv]
  have hmass : g * (ηHat - H * (g * ηHat * (ω ^ 2 - f ^ 2)⁻¹) * (kx ^ 2 + ky ^ 2)) = 0 := by
    linear_combination (-1 : ℝ) * hA_rel + (g * ηHat * (ω ^ 2 - f ^ 2)⁻¹) * hdisp
  have hmass' : ηHat - H * (g * ηHat * (ω ^ 2 - f ^ 2)⁻¹) * (kx ^ 2 + ky ^ 2) = 0 :=
    (mul_eq_zero.mp hmass).resolve_left hg.ne'
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (ω * Real.sin (θ t x y)) * hmass'
  · linear_combination (kx * Real.sin (θ t x y)) * hA_rel
  · linear_combination (ky * Real.sin (θ t x y)) * hA_rel

/-- Two-mode Inertia-Gravity Wave superposition with $\eta^{(1)} = 0.1$, $\eta^{(2)} = 0.2$,
$k_x^{(1)} = k_y^{(1)} = 2\pi / L$, and $k_x^{(2)} = k_y^{(2)} = 4\pi / L$. -/
noncomputable def inertiaGravityTwoModeField (H g f L : ℝ) (t x y : ℝ) : Fin 3 → ℝ :=
  inertiaGravityModeField H g f (1 / 10) (2 * Real.pi / L) (2 * Real.pi / L) t x y +
    inertiaGravityModeField H g f (2 / 10) (4 * Real.pi / L) (4 * Real.pi / L) t x y

theorem inertiaGravityTwoModeField_def (H g f L t x y : ℝ) :
    inertiaGravityTwoModeField H g f L t x y =
      inertiaGravityModeField H g f (1 / 10) (2 * Real.pi / L) (2 * Real.pi / L) t x y +
        inertiaGravityModeField H g f (2 / 10) (4 * Real.pi / L) (4 * Real.pi / L) t x y := by rfl

/-- The two-mode Inertia-Gravity Wave is an exact classical solution of the linear SWEs whenever
$g > 0$, $H > 0$, and $L \ne 0$. -/
theorem isClassicalLinearSWESolution_inertiaGravityTwoMode {H g f : ℝ}
    (hg : 0 < g) (hH : 0 < H) {L : ℝ} (hL : L ≠ 0) :
    IsClassicalBalanceSolution (linearSWEFluxX H g) (linearSWEFluxY H g) (linearSWESource f)
      (inertiaGravityTwoModeField H g f L) := by
  have hk1 : (2 * Real.pi / L) ^ 2 + (2 * Real.pi / L) ^ 2 ≠ 0 := by
    positivity [div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hL]
  have hk2 : (4 * Real.pi / L) ^ 2 + (4 * Real.pi / L) ^ 2 ≠ 0 := by
    positivity [div_ne_zero (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) Real.pi_ne_zero) hL]
  exact isClassicalBalanceSolution_linearSWE_add H g f
    (isClassicalLinearSWESolution_inertiaGravityMode hg hH (1 / 10) hk1)
    (isClassicalLinearSWESolution_inertiaGravityMode hg hH (2 / 10) hk2)

private lemma inertiaGravityModeField_periodic_shift (H g f ηHat kx ky t x y dx dy : ℝ)
    (hx : ∃ m : ℤ, kx * dx = m * (2 * Real.pi))
    (hy : ∃ n : ℤ, ky * dy = n * (2 * Real.pi)) :
    inertiaGravityModeField H g f ηHat kx ky t (x + dx) (y + dy) =
      inertiaGravityModeField H g f ηHat kx ky t x y := by
  obtain ⟨m, hm⟩ := hx
  obtain ⟨n, hn⟩ := hy
  have hθ : kx * (x + dx) + ky * (y + dy) - inertiaGravityFreq H g f kx ky * t =
      (kx * x + ky * y - inertiaGravityFreq H g f kx ky * t) +
        ((m + n : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast; linear_combination hm + hn
  simp only [inertiaGravityModeField_def, hθ, Real.cos_add_int_mul_two_pi,
    Real.sin_add_int_mul_two_pi]

/-- Double periodicity of `inertiaGravityTwoModeField` in $x$ and $y$ independently on $[0, L]^2$
for $L \ne 0$. -/
theorem inertiaGravityTwoModeField_periodic {L : ℝ} (hL : L ≠ 0) (H g f t x y : ℝ) :
    inertiaGravityTwoModeField H g f L t (x + L) y =
      inertiaGravityTwoModeField H g f L t x y ∧
    inertiaGravityTwoModeField H g f L t x (y + L) =
      inertiaGravityTwoModeField H g f L t x y := by
  have h1 : (2 * Real.pi / L) * L = ((1 : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast; field_simp [hL]
  have h2 : (4 * Real.pi / L) * L = ((2 : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast; field_simp [hL]; ring
  simp only [inertiaGravityTwoModeField_def]
  constructor
  · have hx1 := inertiaGravityModeField_periodic_shift H g f (1 / 10)
      (2 * Real.pi / L) (2 * Real.pi / L) t x y L 0 ⟨1, h1⟩ ⟨0, by simp⟩
    have hx2 := inertiaGravityModeField_periodic_shift H g f (2 / 10)
      (4 * Real.pi / L) (4 * Real.pi / L) t x y L 0 ⟨2, h2⟩ ⟨0, by simp⟩
    simp only [add_zero] at hx1 hx2
    rw [hx1, hx2]
  · have hy1 := inertiaGravityModeField_periodic_shift H g f (1 / 10)
      (2 * Real.pi / L) (2 * Real.pi / L) t x y 0 L ⟨0, by simp⟩ ⟨1, h1⟩
    have hy2 := inertiaGravityModeField_periodic_shift H g f (2 / 10)
      (4 * Real.pi / L) (4 * Real.pi / L) t x y 0 L ⟨0, by simp⟩ ⟨2, h2⟩
    simp only [add_zero] at hy1 hy2
    rw [hy1, hy2]

private theorem admitsTTWithRanks_cos_sin_phase (α β kx ky ω t : ℝ)
    {Nx Ny : ℕ} (xGrid : Fin Nx → ℝ) (yGrid : Fin Ny → ℝ) :
    TensorTrain.AdmitsTTWithRanks ![1, 2, 1]
      (fun idx : (p : Fin 2) → Fin (![Nx, Ny] p) ↦
        α * Real.cos (kx * xGrid (idx 0) + ky * yGrid (idx 1) - ω * t) +
          β * Real.sin (kx * xGrid (idx 0) + ky * yGrid (idx 1) - ω * t)) := by
  let G₁ : Matrix (Fin Nx) (Fin 2) ℝ :=
    Matrix.of fun i k ↦ if k = 0 then Real.cos (kx * xGrid i) else Real.sin (kx * xGrid i)
  let G₂ : Matrix (Fin 2) (Fin Ny) ℝ :=
    Matrix.of fun k j ↦
      if k = 0 then
        α * Real.cos (ky * yGrid j - ω * t) + β * Real.sin (ky * yGrid j - ω * t)
      else
        -α * Real.sin (ky * yGrid j - ω * t) + β * Real.cos (ky * yGrid j - ω * t)
  have hmul : ∀ (i : Fin Nx) (j : Fin Ny),
      α * Real.cos (kx * xGrid i + ky * yGrid j - ω * t) +
        β * Real.sin (kx * xGrid i + ky * yGrid j - ω * t) = (G₁ * G₂) i j := by
    intro i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    have hsplit : kx * xGrid i + ky * yGrid j - ω * t =
        kx * xGrid i + (ky * yGrid j - ω * t) := by ring
    rw [hsplit, Real.cos_add, Real.sin_add]
    simp only [G₁, G₂, Matrix.of_apply, ↓reduceIte, Fin.isValue, one_ne_zero]
    ring
  have hfn : (fun idx : (p : Fin 2) → Fin (![Nx, Ny] p) ↦
      α * Real.cos (kx * xGrid (idx 0) + ky * yGrid (idx 1) - ω * t) +
        β * Real.sin (kx * xGrid (idx 0) + ky * yGrid (idx 1) - ω * t)) =
      fun idx ↦ (G₁ * G₂) (idx 0) (idx 1) := funext fun idx ↦ hmul (idx 0) (idx 1)
  rw [hfn]
  exact admitsTTWithRanks_tt2DOfMatrices G₁ G₂

/-- **Grid-independent rank-`2` TT representation of a single inertia-gravity mode**: every
component `comp : Fin 3` admits bond ranks `![1, 2, 1]` on any $N_x \times N_y$ grid. -/
theorem admitsTTWithRanks_inertiaGravityModeField (H g f ηHat kx ky t : ℝ)
    {Nx Ny : ℕ} (xGrid : Fin Nx → ℝ) (yGrid : Fin Ny → ℝ) (comp : Fin 3) :
    TensorTrain.AdmitsTTWithRanks ![1, 2, 1]
      (fun idx : (p : Fin 2) → Fin (![Nx, Ny] p) ↦
        inertiaGravityModeField H g f ηHat kx ky t (xGrid (idx 0)) (yGrid (idx 1)) comp) := by
  set ω := inertiaGravityFreq H g f kx ky
  set A := g * ηHat / (ω ^ 2 - f ^ 2)
  fin_cases comp
  · change TensorTrain.AdmitsTTWithRanks ![1, 2, 1]
      (fun idx : (p : Fin 2) → Fin (![Nx, Ny] p) ↦
        inertiaGravityModeField H g f ηHat kx ky t (xGrid (idx 0)) (yGrid (idx 1)) 0)
    simpa [inertiaGravityModeField_def, ω] using
      admitsTTWithRanks_cos_sin_phase ηHat 0 kx ky ω t xGrid yGrid
  · change TensorTrain.AdmitsTTWithRanks ![1, 2, 1]
      (fun idx : (p : Fin 2) → Fin (![Nx, Ny] p) ↦
        inertiaGravityModeField H g f ηHat kx ky t (xGrid (idx 0)) (yGrid (idx 1)) 1)
    have h1 : (fun idx : (p : Fin 2) → Fin (![Nx, Ny] p) ↦
        inertiaGravityModeField H g f ηHat kx ky t (xGrid (idx 0)) (yGrid (idx 1)) 1) =
        fun idx ↦ (A * ω * kx) * Real.cos (kx * xGrid (idx 0) + ky * yGrid (idx 1) - ω * t) +
          (-A * f * ky) * Real.sin (kx * xGrid (idx 0) + ky * yGrid (idx 1) - ω * t) :=
      funext fun idx ↦ by simp only [inertiaGravityModeField_def, ω, A, sweVec_one]; ring
    rw [h1]
    exact admitsTTWithRanks_cos_sin_phase (A * ω * kx) (-A * f * ky) kx ky ω t xGrid yGrid
  · change TensorTrain.AdmitsTTWithRanks ![1, 2, 1]
      (fun idx : (p : Fin 2) → Fin (![Nx, Ny] p) ↦
        inertiaGravityModeField H g f ηHat kx ky t (xGrid (idx 0)) (yGrid (idx 1)) 2)
    have h2 : (fun idx : (p : Fin 2) → Fin (![Nx, Ny] p) ↦
        inertiaGravityModeField H g f ηHat kx ky t (xGrid (idx 0)) (yGrid (idx 1)) 2) =
        fun idx ↦ (A * ω * ky) * Real.cos (kx * xGrid (idx 0) + ky * yGrid (idx 1) - ω * t) +
          (A * f * kx) * Real.sin (kx * xGrid (idx 0) + ky * yGrid (idx 1) - ω * t) :=
      funext fun idx ↦ by simp only [inertiaGravityModeField_def, ω, A, sweVec_two]; ring
    rw [h2]
    exact admitsTTWithRanks_cos_sin_phase (A * ω * ky) (A * f * kx) kx ky ω t xGrid yGrid

/-- **Grid-independent rank-`4` TT representation of the two-mode inertia-gravity wave**: every
component `comp : Fin 3` admits bond ranks `![1, 4, 1]` on any $N_x \times N_y$ grid. -/
theorem admitsTTWithRanks_inertiaGravityTwoModeField (H g f L t : ℝ)
    {Nx Ny : ℕ} (xGrid : Fin Nx → ℝ) (yGrid : Fin Ny → ℝ) (comp : Fin 3) :
    TensorTrain.AdmitsTTWithRanks ![1, 4, 1]
      (fun idx : (p : Fin 2) → Fin (![Nx, Ny] p) ↦
        inertiaGravityTwoModeField H g f L t (xGrid (idx 0)) (yGrid (idx 1)) comp) := by
  have hr : TensorTrain.sumRank ![1, 2, 1] ![1, 2, 1] = ![1, 4, 1] := by
    ext k; fin_cases k <;> (rw [TensorTrain.sumRank_def]; simp)
  rw [← hr]
  exact TensorTrain.admitsTTWithRanks_add (by norm_num)
    (admitsTTWithRanks_inertiaGravityModeField H g f (1 / 10) (2 * Real.pi / L)
      (2 * Real.pi / L) t xGrid yGrid comp)
    (admitsTTWithRanks_inertiaGravityModeField H g f (2 / 10) (4 * Real.pi / L)
      (4 * Real.pi / L) t xGrid yGrid comp)

/-! ### 4. Barotropic Tide -/

/-- Barotropic tide dispersion frequency $\omega = \sqrt{g H k^2 + f^2}$. -/
noncomputable def barotropicTideFreq (H g f k : ℝ) : ℝ :=
  Real.sqrt (g * H * k ^ 2 + f ^ 2)

theorem barotropicTideFreq_def (H g f k : ℝ) :
    barotropicTideFreq H g f k = Real.sqrt (g * H * k ^ 2 + f ^ 2) := by rfl

/-- Single-mode standing-wave Barotropic Tide state vector $(\eta, u, v)^\top$. -/
noncomputable def barotropicTideModeField (H g f ηHat k : ℝ) (t x _y : ℝ) : Fin 3 → ℝ :=
  let ω := barotropicTideFreq H g f k
  let amp := g * ηHat * k / (ω ^ 2 - f ^ 2)
  sweVec (ηHat * Real.cos (k * x) * Real.cos (ω * t))
    (amp * ω * Real.sin (k * x) * Real.sin (ω * t))
    (amp * f * Real.sin (k * x) * Real.cos (ω * t))

theorem barotropicTideModeField_def (H g f ηHat k t x y : ℝ) :
    barotropicTideModeField H g f ηHat k t x y =
      let ω := barotropicTideFreq H g f k
      let amp := g * ηHat * k / (ω ^ 2 - f ^ 2)
      sweVec (ηHat * Real.cos (k * x) * Real.cos (ω * t))
        (amp * ω * Real.sin (k * x) * Real.sin (ω * t))
        (amp * f * Real.sin (k * x) * Real.cos (ω * t)) := by rfl

/-- Single-mode `barotropicTideModeField` is an exact classical solution of the linear SWEs
whenever $g > 0$, $H > 0$, and $k \ne 0$. -/
theorem isClassicalLinearSWESolution_barotropicTideMode {H g f : ℝ}
    (hg : 0 < g) (hH : 0 < H) (ηHat : ℝ) {k : ℝ} (hk : k ≠ 0) :
    IsClassicalBalanceSolution (linearSWEFluxX H g) (linearSWEFluxY H g) (linearSWESource f)
      (barotropicTideModeField H g f ηHat k) := by
  set ω := barotropicTideFreq H g f k
  set B := g * ηHat * k / (ω ^ 2 - f ^ 2)
  have hghk_pos : 0 < g * H * k ^ 2 := mul_pos (mul_pos hg hH) (sq_pos_of_ne_zero hk)
  have hω_sq : ω ^ 2 = g * H * k ^ 2 + f ^ 2 := Real.sq_sqrt (by linarith [sq_nonneg f])
  have hdisp : ω ^ 2 - f ^ 2 = g * H * k ^ 2 := by linarith
  have hB_rel : B * (ω ^ 2 - f ^ 2) = g * ηHat * k := div_mul_cancel₀ _ (by linarith)
  have hcos_t : ∀ t, HasDerivAt (fun τ ↦ Real.cos (ω * τ)) (-ω * Real.sin (ω * t)) t :=
    fun t ↦ by simpa using hasDerivAt_cos_linear ω 0 t
  have hsin_t : ∀ t, HasDerivAt (fun τ ↦ Real.sin (ω * τ)) (ω * Real.cos (ω * t)) t :=
    fun t ↦ by simpa using hasDerivAt_sin_linear ω 0 t
  have hcos_x : ∀ x, HasDerivAt (fun ξ ↦ Real.cos (k * ξ)) (-k * Real.sin (k * x)) x :=
    fun x ↦ by simpa using hasDerivAt_cos_linear k 0 x
  have hsin_x : ∀ x, HasDerivAt (fun ξ ↦ Real.sin (k * ξ)) (k * Real.cos (k * x)) x :=
    fun x ↦ by simpa using hasDerivAt_sin_linear k 0 x
  have hd0_t : ∀ t x y, HasDerivAt (fun τ ↦ barotropicTideModeField H g f ηHat k τ x y 0)
      (ηHat * Real.cos (k * x) * (-ω * Real.sin (ω * t))) t := fun t x y ↦ by
    rw [show (fun τ ↦ barotropicTideModeField H g f ηHat k τ x y 0) =
        fun τ ↦ ηHat * Real.cos (k * x) * Real.cos (ω * τ) by
      ext τ; simp only [barotropicTideModeField_def, ω, sweVec_zero]]
    exact (hcos_t t).const_mul (ηHat * Real.cos (k * x))
  have hd1_t : ∀ t x y, HasDerivAt (fun τ ↦ barotropicTideModeField H g f ηHat k τ x y 1)
      (B * ω * Real.sin (k * x) * (ω * Real.cos (ω * t))) t := fun t x y ↦ by
    rw [show (fun τ ↦ barotropicTideModeField H g f ηHat k τ x y 1) =
        fun τ ↦ B * ω * Real.sin (k * x) * Real.sin (ω * τ) by
      ext τ; simp only [barotropicTideModeField_def, ω, B, sweVec_one]]
    exact (hsin_t t).const_mul (B * ω * Real.sin (k * x))
  have hd2_t : ∀ t x y, HasDerivAt (fun τ ↦ barotropicTideModeField H g f ηHat k τ x y 2)
      (B * f * Real.sin (k * x) * (-ω * Real.sin (ω * t))) t := fun t x y ↦ by
    rw [show (fun τ ↦ barotropicTideModeField H g f ηHat k τ x y 2) =
        fun τ ↦ B * f * Real.sin (k * x) * Real.cos (ω * τ) by
      ext τ; simp only [barotropicTideModeField_def, ω, B, sweVec_two]]
    exact (hcos_t t).const_mul (B * f * Real.sin (k * x))
  have hd0_x : ∀ t x y, HasDerivAt (fun ξ ↦ barotropicTideModeField H g f ηHat k t ξ y 0)
      (ηHat * (-k * Real.sin (k * x)) * Real.cos (ω * t)) x := fun t x y ↦ by
    rw [show (fun ξ ↦ barotropicTideModeField H g f ηHat k t ξ y 0) =
        fun ξ ↦ ηHat * Real.cos (k * ξ) * Real.cos (ω * t) by
      ext ξ; simp only [barotropicTideModeField_def, ω, sweVec_zero]]
    exact ((hcos_x x).const_mul ηHat).mul_const (Real.cos (ω * t))
  have hd1_x : ∀ t x y, HasDerivAt (fun ξ ↦ barotropicTideModeField H g f ηHat k t ξ y 1)
      (B * ω * (k * Real.cos (k * x)) * Real.sin (ω * t)) x := fun t x y ↦ by
    rw [show (fun ξ ↦ barotropicTideModeField H g f ηHat k t ξ y 1) =
        fun ξ ↦ B * ω * Real.sin (k * ξ) * Real.sin (ω * t) by
      ext ξ; simp only [barotropicTideModeField_def, ω, B, sweVec_one]]
    exact ((hsin_x x).const_mul (B * ω)).mul_const (Real.sin (ω * t))
  have hd2_x : ∀ t x y, HasDerivAt (fun ξ ↦ barotropicTideModeField H g f ηHat k t ξ y 2)
      (B * f * (k * Real.cos (k * x)) * Real.cos (ω * t)) x := fun t x y ↦ by
    rw [show (fun ξ ↦ barotropicTideModeField H g f ηHat k t ξ y 2) =
        fun ξ ↦ B * f * Real.sin (k * ξ) * Real.cos (ω * t) by
      ext ξ; simp only [barotropicTideModeField_def, ω, B, sweVec_two]]
    exact ((hsin_x x).const_mul (B * f)).mul_const (Real.cos (ω * t))
  rw [← show (fun t x y ↦ sweVec (barotropicTideModeField H g f ηHat k t x y 0)
      (barotropicTideModeField H g f ηHat k t x y 1)
      (barotropicTideModeField H g f ηHat k t x y 2)) =
      barotropicTideModeField H g f ηHat k by ext t x y; rw [sweVec_eta]]
  rw [isClassicalLinearSWESolution_iff]
  refine ⟨fun t x y ↦ ⟨(hd0_t t x y).differentiableAt, (hd1_t t x y).differentiableAt,
      (hd2_t t x y).differentiableAt⟩,
    fun t x y ↦ ⟨(hd0_x t x y).differentiableAt, (hd1_x t x y).differentiableAt,
      (hd2_x t x y).differentiableAt⟩,
    fun t x y ↦ ⟨by simp only [barotropicTideModeField_def, sweVec_zero, differentiableAt_const],
      by simp only [barotropicTideModeField_def, sweVec_one, differentiableAt_const],
      by simp only [barotropicTideModeField_def, sweVec_two, differentiableAt_const]⟩,
    fun t x y ↦ ?_⟩
  rw [(hd0_t t x y).deriv, (hd1_t t x y).deriv, (hd2_t t x y).deriv,
    (hd0_x t x y).deriv, (hd1_x t x y).deriv]
  simp only [barotropicTideModeField_def, ω, sweVec_one, sweVec_two, deriv_const]
  have hmass : g * k * (ηHat - H * B * k) = 0 := by
    linear_combination (-1 : ℝ) * hB_rel + B * hdisp
  have hmass' : ηHat - H * B * k = 0 :=
    (mul_eq_zero.mp hmass).resolve_left (mul_ne_zero hg.ne' hk)
  refine ⟨?_, ?_, by ring⟩
  · linear_combination (-ω * Real.cos (k * x) * Real.sin (ω * t)) * hmass'
  · linear_combination (Real.sin (k * x) * Real.cos (ω * t)) * hB_rel

/-- Resonant two-mode Barotropic Tide superposition with $\eta^{(1)} = 0.2$, $\eta^{(2)} = 0.4$,
and quarter-wave resonant wavenumbers $k_1 = 5\pi / (2 L)$ and $k_2 = 9\pi / (2 L)$. -/
noncomputable def barotropicTideTwoModeField (H g f L : ℝ) (t x y : ℝ) : Fin 3 → ℝ :=
  barotropicTideModeField H g f (2 / 10) (5 * Real.pi / (2 * L)) t x y +
    barotropicTideModeField H g f (4 / 10) (9 * Real.pi / (2 * L)) t x y

theorem barotropicTideTwoModeField_def (H g f L t x y : ℝ) :
    barotropicTideTwoModeField H g f L t x y =
      barotropicTideModeField H g f (2 / 10) (5 * Real.pi / (2 * L)) t x y +
        barotropicTideModeField H g f (4 / 10) (9 * Real.pi / (2 * L)) t x y := by rfl

/-- The resonant two-mode Barotropic Tide is an exact classical solution of the linear SWEs
whenever $g > 0$, $H > 0$, and $L \ne 0$. -/
theorem isClassicalLinearSWESolution_barotropicTideTwoMode {H g f : ℝ}
    (hg : 0 < g) (hH : 0 < H) {L : ℝ} (hL : L ≠ 0) :
    IsClassicalBalanceSolution (linearSWEFluxX H g) (linearSWEFluxY H g) (linearSWESource f)
      (barotropicTideTwoModeField H g f L) := by
  have hk1 : 5 * Real.pi / (2 * L) ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (mul_ne_zero two_ne_zero hL)
  have hk2 : 9 * Real.pi / (2 * L) ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (mul_ne_zero two_ne_zero hL)
  exact isClassicalBalanceSolution_linearSWE_add H g f
    (isClassicalLinearSWESolution_barotropicTideMode hg hH (2 / 10) hk1)
    (isClassicalLinearSWESolution_barotropicTideMode hg hH (4 / 10) hk2)

/-- Coastal boundary condition $u(t, 0, y) = 0$ at $x = 0$ for `barotropicTideTwoModeField`. -/
theorem barotropicTideTwoModeField_u_zero_left (H g f L t y : ℝ) :
    barotropicTideTwoModeField H g f L t 0 y 1 = 0 := by
  simp [barotropicTideTwoModeField_def, barotropicTideModeField_def]

/-- Open-boundary tidal resonance condition $\eta(t, L, y) = 0$ at $x = L$ for $L \ne 0$. -/
theorem barotropicTideTwoModeField_eta_zero_right {L : ℝ} (hL : L ≠ 0) (H g f t y : ℝ) :
    barotropicTideTwoModeField H g f L t L y 0 = 0 := by
  have ha1 : 5 * Real.pi / (2 * L) * L = Real.pi / 2 + 2 * Real.pi := by field_simp [hL]; ring
  have ha2 : 9 * Real.pi / (2 * L) * L = Real.pi / 2 + 2 * Real.pi + 2 * Real.pi := by
    field_simp [hL]; ring
  simp only [barotropicTideTwoModeField_def, barotropicTideModeField_def, Pi.add_apply, sweVec_zero,
    ha1, ha2, Real.cos_add_two_pi, Real.cos_pi_div_two, mul_zero, zero_mul, add_zero]

/-- **Grid-independent rank-`1` TT representation of `barotropicTideTwoModeField`**: because the
solution is uniform in $y$, every component `comp : Fin 3` admits bond ranks `![1, 1, 1]` on any
$N_x \times N_y$ grid. -/
theorem admitsTTWithRanks_barotropicTideTwoModeField (H g f L t : ℝ)
    {Nx Ny : ℕ} (xGrid : Fin Nx → ℝ) (yGrid : Fin Ny → ℝ) (comp : Fin 3) :
    TensorTrain.AdmitsTTWithRanks ![1, 1, 1]
      (fun idx : (p : Fin 2) → Fin (![Nx, Ny] p) ↦
        barotropicTideTwoModeField H g f L t (xGrid (idx 0)) (yGrid (idx 1)) comp) := by
  let G₁ : Matrix (Fin Nx) (Fin 1) ℝ :=
    Matrix.of fun i _ ↦ barotropicTideTwoModeField H g f L t (xGrid i) 0 comp
  let G₂ : Matrix (Fin 1) (Fin Ny) ℝ := Matrix.of fun _ _ ↦ 1
  have hmul : ∀ (i : Fin Nx) (j : Fin Ny),
      barotropicTideTwoModeField H g f L t (xGrid i) (yGrid j) comp = (G₁ * G₂) i j := by
    intro i j
    rw [Matrix.mul_apply, Fin.sum_univ_one]
    simp [G₁, G₂, barotropicTideTwoModeField_def, barotropicTideModeField_def]
  have hfn : (fun idx : (p : Fin 2) → Fin (![Nx, Ny] p) ↦
      barotropicTideTwoModeField H g f L t (xGrid (idx 0)) (yGrid (idx 1)) comp) =
      fun idx ↦ (G₁ * G₂) (idx 0) (idx 1) :=
    funext fun idx ↦ hmul (idx 0) (idx 1)
  rw [hfn]
  exact admitsTTWithRanks_tt2DOfMatrices G₁ G₂

/-! ### 5. Nonlinear Manufactured Solution -/

/-- Manufactured surface elevation perturbation
$\eta(t, x, y) = \hat{\eta} \sin(k_x x + k_y y - \hat{\omega} t)$. -/
noncomputable def manufacturedEta (ηHat kx ky ωHat t x y : ℝ) : ℝ :=
  ηHat * Real.sin (kx * x + ky * y - ωHat * t)

/-- Manufactured total water depth $h(t, x, y) = H + \eta(t, x, y)$. -/
noncomputable def manufacturedH (H ηHat kx ky ωHat t x y : ℝ) : ℝ :=
  H + manufacturedEta ηHat kx ky ωHat t x y

/-- Manufactured zonal velocity $u(t, x, y) = \hat{u} \cos(k_x x + k_y y - \hat{\omega} t)$. -/
noncomputable def manufacturedU (uHat kx ky ωHat t x y : ℝ) : ℝ :=
  uHat * Real.cos (kx * x + ky * y - ωHat * t)

/-- Manufactured conserved state vector $\mathbf{U}(t, x, y) = (h, h u, 0)^\top$. -/
noncomputable def manufacturedState (H ηHat uHat kx ky ωHat t x y : ℝ) : Fin 3 → ℝ :=
  nonlinearSWEState (manufacturedH H ηHat kx ky ωHat t x y)
    (manufacturedU uHat kx ky ωHat t x y) 0

/-- Closed-form manufactured source vector
$\mathbf{S}_{\mathrm{MMS}} = \partial_t \mathbf{U} + \partial_x \mathbf{F}(\mathbf{U}) +
\partial_y \mathbf{G}(\mathbf{U}) - \mathbf{S}_{\mathrm{Cor}}(\mathbf{U})$ evaluated on
`manufacturedState`. -/
noncomputable def manufacturedSource (H g f ηHat uHat kx ky ωHat t x y : ℝ) : Fin 3 → ℝ :=
  let θ := kx * x + ky * y - ωHat * t
  let s := Real.sin θ
  let c := Real.cos θ
  let h := H + ηHat * s
  sweVec
    (-ηHat * ωHat * c + ηHat * uHat * kx * c ^ 2 - h * uHat * kx * s)
    (-ηHat * uHat * ωHat * c ^ 2 + h * uHat * ωHat * s + ηHat * uHat ^ 2 * kx * c ^ 3 -
      2 * h * uHat ^ 2 * kx * s * c + g * h * ηHat * kx * c)
    (g * h * ηHat * ky * c + f * h * uHat * c)

theorem manufacturedEta_def (ηHat kx ky ωHat t x y : ℝ) :
    manufacturedEta ηHat kx ky ωHat t x y = ηHat * Real.sin (kx * x + ky * y - ωHat * t) := by rfl
theorem manufacturedH_def (H ηHat kx ky ωHat t x y : ℝ) :
    manufacturedH H ηHat kx ky ωHat t x y = H + manufacturedEta ηHat kx ky ωHat t x y := by rfl
theorem manufacturedU_def (uHat kx ky ωHat t x y : ℝ) :
    manufacturedU uHat kx ky ωHat t x y = uHat * Real.cos (kx * x + ky * y - ωHat * t) := by rfl
theorem manufacturedState_def (H ηHat uHat kx ky ωHat t x y : ℝ) :
    manufacturedState H ηHat uHat kx ky ωHat t x y =
      nonlinearSWEState (manufacturedH H ηHat kx ky ωHat t x y)
        (manufacturedU uHat kx ky ωHat t x y) 0 := by rfl
theorem manufacturedSource_def (H g f ηHat uHat kx ky ωHat t x y : ℝ) :
    manufacturedSource H g f ηHat uHat kx ky ωHat t x y =
      let θ := kx * x + ky * y - ωHat * t
      let s := Real.sin θ
      let c := Real.cos θ
      let h := H + ηHat * s
      sweVec
        (-ηHat * ωHat * c + ηHat * uHat * kx * c ^ 2 - h * uHat * kx * s)
        (-ηHat * uHat * ωHat * c ^ 2 + h * uHat * ωHat * s + ηHat * uHat ^ 2 * kx * c ^ 3 -
          2 * h * uHat ^ 2 * kx * s * c + g * h * ηHat * kx * c)
        (g * h * ηHat * ky * c + f * h * uHat * c) := by rfl

/-- **Exact nonlinear manufactured balance identity**: wherever the manufactured depth $h$ is
nonvanishing, the nonlinear SWE residual of `manufacturedState` equals `manufacturedSource`
identically. -/
theorem balanceLawResidual_manufacturedState (H g f ηHat uHat kx ky ωHat : ℝ)
    (hh : ∀ t x y, manufacturedH H ηHat kx ky ωHat t x y ≠ 0) (t x y : ℝ) :
    balanceLawResidual (nonlinearSWEFluxX g) (nonlinearSWEFluxY g) (nonlinearSWESource f)
      (manufacturedState H ηHat uHat kx ky ωHat) t x y =
      manufacturedSource H g f ηHat uHat kx ky ωHat t x y := by
  let θ : ℝ → ℝ → ℝ → ℝ := fun τ ξ ζ ↦ kx * ξ + ky * ζ - ωHat * τ
  have hdh_t : HasDerivAt (fun τ ↦ manufacturedH H ηHat kx ky ωHat τ x y)
      (-ηHat * ωHat * Real.cos (θ t x y)) t := by
    have hc := ((hasDerivAt_sin_linear (-ωHat) (kx * x + ky * y) t).const_mul ηHat).const_add H
    have hfn : (fun τ ↦ H + ηHat * Real.sin (-ωHat * τ + (kx * x + ky * y))) =
        fun τ ↦ manufacturedH H ηHat kx ky ωHat τ x y := by
      ext τ; dsimp only [manufacturedH, manufacturedEta]; congr 3; ring
    have hval : ηHat * (-ωHat * Real.cos (-ωHat * t + (kx * x + ky * y))) =
        -ηHat * ωHat * Real.cos (θ t x y) := by
      have harg : -ωHat * t + (kx * x + ky * y) = θ t x y := by dsimp only [θ]; ring
      rw [harg]; ring
    rw [hfn, hval] at hc; exact hc
  have hdu_t : HasDerivAt (fun τ ↦ manufacturedU uHat kx ky ωHat τ x y)
      (uHat * ωHat * Real.sin (θ t x y)) t := by
    have hc := (hasDerivAt_cos_linear (-ωHat) (kx * x + ky * y) t).const_mul uHat
    have hfn : (fun τ ↦ uHat * Real.cos (-ωHat * τ + (kx * x + ky * y))) =
        fun τ ↦ manufacturedU uHat kx ky ωHat τ x y := by
      ext τ; dsimp only [manufacturedU]; congr 2; ring
    have hval : uHat * (-(-ωHat) * Real.sin (-ωHat * t + (kx * x + ky * y))) =
        uHat * ωHat * Real.sin (θ t x y) := by
      have harg : -ωHat * t + (kx * x + ky * y) = θ t x y := by dsimp only [θ]; ring
      rw [harg]; ring
    rw [hfn, hval] at hc; exact hc
  have hdh_x : HasDerivAt (fun ξ ↦ manufacturedH H ηHat kx ky ωHat t ξ y)
      (ηHat * kx * Real.cos (θ t x y)) x := by
    have hc := ((hasDerivAt_sin_linear kx (ky * y - ωHat * t) x).const_mul ηHat).const_add H
    have hfn : (fun ξ ↦ H + ηHat * Real.sin (kx * ξ + (ky * y - ωHat * t))) =
        fun ξ ↦ manufacturedH H ηHat kx ky ωHat t ξ y := by
      ext ξ; dsimp only [manufacturedH, manufacturedEta]; congr 3; ring
    have hval : ηHat * (kx * Real.cos (kx * x + (ky * y - ωHat * t))) =
        ηHat * kx * Real.cos (θ t x y) := by
      have harg : kx * x + (ky * y - ωHat * t) = θ t x y := by dsimp only [θ]; ring
      rw [harg]; ring
    rw [hfn, hval] at hc; exact hc
  have hdu_x : HasDerivAt (fun ξ ↦ manufacturedU uHat kx ky ωHat t ξ y)
      (-uHat * kx * Real.sin (θ t x y)) x := by
    have hc := (hasDerivAt_cos_linear kx (ky * y - ωHat * t) x).const_mul uHat
    have hfn : (fun ξ ↦ uHat * Real.cos (kx * ξ + (ky * y - ωHat * t))) =
        fun ξ ↦ manufacturedU uHat kx ky ωHat t ξ y := by
      ext ξ; dsimp only [manufacturedU]; congr 2; ring
    have hval : uHat * (-kx * Real.sin (kx * x + (ky * y - ωHat * t))) =
        -uHat * kx * Real.sin (θ t x y) := by
      have harg : kx * x + (ky * y - ωHat * t) = θ t x y := by dsimp only [θ]; ring
      rw [harg]; ring
    rw [hfn, hval] at hc; exact hc
  have hdh_y : HasDerivAt (fun ζ ↦ manufacturedH H ηHat kx ky ωHat t x ζ)
      (ηHat * ky * Real.cos (θ t x y)) y := by
    have hc := ((hasDerivAt_sin_linear ky (kx * x - ωHat * t) y).const_mul ηHat).const_add H
    have hfn : (fun ζ ↦ H + ηHat * Real.sin (ky * ζ + (kx * x - ωHat * t))) =
        fun ζ ↦ manufacturedH H ηHat kx ky ωHat t x ζ := by
      ext ζ; dsimp only [manufacturedH, manufacturedEta]; congr 3; ring
    have hval : ηHat * (ky * Real.cos (ky * y + (kx * x - ωHat * t))) =
        ηHat * ky * Real.cos (θ t x y) := by
      have harg : ky * y + (kx * x - ωHat * t) = θ t x y := by dsimp only [θ]; ring
      rw [harg]; ring
    rw [hfn, hval] at hc; exact hc
  have hFx0 : (fun ξ ↦ nonlinearSWEFluxX g (manufacturedState H ηHat uHat kx ky ωHat t ξ y) 0) =
      fun ξ ↦ manufacturedH H ηHat kx ky ωHat t ξ y * manufacturedU uHat kx ky ωHat t ξ y := by
    ext ξ; rw [manufacturedState_def, nonlinearSWEFluxX_state (hh t ξ y)]
    simp [nonlinearSWEPrimFluxX_def]
  have hFx1 : (fun ξ ↦ nonlinearSWEFluxX g (manufacturedState H ηHat uHat kx ky ωHat t ξ y) 1) =
      fun ξ ↦ manufacturedH H ηHat kx ky ωHat t ξ y *
          (manufacturedU uHat kx ky ωHat t ξ y * manufacturedU uHat kx ky ωHat t ξ y) +
        (1 / 2) * g *
          (manufacturedH H ηHat kx ky ωHat t ξ y * manufacturedH H ηHat kx ky ωHat t ξ y) := by
    ext ξ; rw [manufacturedState_def, nonlinearSWEFluxX_state (hh t ξ y)]
    simp [nonlinearSWEPrimFluxX_def, sq]
  have hFx2 : (fun ξ ↦ nonlinearSWEFluxX g (manufacturedState H ηHat uHat kx ky ωHat t ξ y) 2) =
      fun _ ↦ 0 := by
    ext ξ; rw [manufacturedState_def, nonlinearSWEFluxX_state (hh t ξ y)]
    simp [nonlinearSWEPrimFluxX_def]
  have hGy0 : (fun ζ ↦ nonlinearSWEFluxY g (manufacturedState H ηHat uHat kx ky ωHat t x ζ) 0) =
      fun _ ↦ 0 := by
    ext ζ; rw [manufacturedState_def, nonlinearSWEFluxY_state (hh t x ζ)]
    simp [nonlinearSWEPrimFluxY_def]
  have hGy1 : (fun ζ ↦ nonlinearSWEFluxY g (manufacturedState H ηHat uHat kx ky ωHat t x ζ) 1) =
      fun _ ↦ 0 := by
    ext ζ; rw [manufacturedState_def, nonlinearSWEFluxY_state (hh t x ζ)]
    simp [nonlinearSWEPrimFluxY_def]
  have hGy2 : (fun ζ ↦ nonlinearSWEFluxY g (manufacturedState H ηHat uHat kx ky ωHat t x ζ) 2) =
      fun ζ ↦ (1 / 2) * g *
        (manufacturedH H ηHat kx ky ωHat t x ζ * manufacturedH H ηHat kx ky ωHat t x ζ) := by
    ext ζ; rw [manufacturedState_def, nonlinearSWEFluxY_state (hh t x ζ)]
    simp [nonlinearSWEPrimFluxY_def, sq]
  have hd_hu_t := hdh_t.fun_mul hdu_t
  have hd_hu_x := hdh_x.fun_mul hdu_x
  have hd_mom_x :=
    (hdh_x.fun_mul (hdu_x.fun_mul hdu_x)).fun_add ((hdh_x.fun_mul hdh_x).const_mul ((1 / 2) * g))
  have hd_press_y := (hdh_y.fun_mul hdh_y).const_mul ((1 / 2) * g)
  rw [← sweVec_eta (balanceLawResidual _ _ _ _ t x y), manufacturedSource, sweVec_ext_iff]
  simp only [balanceLawResidual_apply]
  rw [hFx0, hFx1, hFx2, hGy0, hGy1, hGy2]
  simp only [manufacturedState_def, nonlinearSWEState_zero_idx, nonlinearSWEState_one_idx,
    nonlinearSWEState_two_idx, nonlinearSWESource_state, nonlinearSWEPrimSource_def, sweVec_zero,
    sweVec_one, sweVec_two, deriv_const]
  rw [hdh_t.deriv, hd_hu_t.deriv, hd_hu_x.deriv, hd_mom_x.deriv, hd_press_y.deriv,
    (hdh_t.mul_const (0 : ℝ)).deriv]
  simp only [manufacturedH_def, manufacturedEta_def, manufacturedU_def, θ]
  refine ⟨by ring, by ring, by ring⟩

/-- Manufactured dispersion frequency $\hat{\omega} = \sqrt{g H (k_x^2 + k_y^2)}$ for
$g = 10$, $H = 1000$, $k_x = k_y = 2\pi / L$. -/
noncomputable def manufacturedBenchmarkFreq (L : ℝ) : ℝ :=
  Real.sqrt (10 * 1000 * ((2 * Real.pi / L) ^ 2 + (2 * Real.pi / L) ^ 2))

/-- Benchmark manufactured state specialized to $H = 1000$, $\hat{\eta} = 10^{-2}$,
$\hat{u} = 10^{-2}$, $k_x = k_y = 2\pi / L$. -/
noncomputable def manufacturedBenchmarkState (L : ℝ) : ℝ → ℝ → ℝ → (Fin 3 → ℝ) :=
  manufacturedState 1000 (1 / 100) (1 / 100) (2 * Real.pi / L) (2 * Real.pi / L)
    (manufacturedBenchmarkFreq L)

/-- Benchmark manufactured source specialized to $H = 1000$, $g = 10$, $f = 10^{-4}$,
$\hat{\eta} = 10^{-2}$, $\hat{u} = 10^{-2}$, $k_x = k_y = 2\pi / L$. -/
noncomputable def manufacturedBenchmarkSource (L : ℝ) : ℝ → ℝ → ℝ → (Fin 3 → ℝ) :=
  manufacturedSource 1000 10 (1 / 10000) (1 / 100) (1 / 100) (2 * Real.pi / L) (2 * Real.pi / L)
    (manufacturedBenchmarkFreq L)

theorem manufacturedBenchmarkFreq_def (L : ℝ) :
    manufacturedBenchmarkFreq L =
      Real.sqrt (10 * 1000 * ((2 * Real.pi / L) ^ 2 + (2 * Real.pi / L) ^ 2)) := by rfl
theorem manufacturedBenchmarkState_def (L : ℝ) :
    manufacturedBenchmarkState L =
      manufacturedState 1000 (1 / 100) (1 / 100) (2 * Real.pi / L) (2 * Real.pi / L)
        (manufacturedBenchmarkFreq L) := by rfl
theorem manufacturedBenchmarkSource_def (L : ℝ) :
    manufacturedBenchmarkSource L =
      manufacturedSource 1000 10 (1 / 10000) (1 / 100) (1 / 100) (2 * Real.pi / L) (2 * Real.pi / L)
        (manufacturedBenchmarkFreq L) := by rfl

/-- Double periodicity of `manufacturedBenchmarkState L` in $x$ and $y$ independently on $[0, L]^2$
for $L \ne 0$. -/
theorem manufacturedBenchmarkState_periodic {L : ℝ} (hL : L ≠ 0) (t x y : ℝ) :
    manufacturedBenchmarkState L t (x + L) y = manufacturedBenchmarkState L t x y ∧
    manufacturedBenchmarkState L t x (y + L) = manufacturedBenchmarkState L t x y := by
  have hθx : (2 * Real.pi / L) * (x + L) + (2 * Real.pi / L) * y -
      manufacturedBenchmarkFreq L * t =
      ((2 * Real.pi / L) * x + (2 * Real.pi / L) * y - manufacturedBenchmarkFreq L * t) +
        (1 : ℤ) * (2 * Real.pi) := by
    push_cast; field_simp [hL]; ring
  have hθy : (2 * Real.pi / L) * x + (2 * Real.pi / L) * (y + L) -
      manufacturedBenchmarkFreq L * t =
      ((2 * Real.pi / L) * x + (2 * Real.pi / L) * y - manufacturedBenchmarkFreq L * t) +
        (1 : ℤ) * (2 * Real.pi) := by
    push_cast; field_simp [hL]; ring
  constructor
  · simp only [manufacturedBenchmarkState, manufacturedState_def, manufacturedH_def,
      manufacturedEta_def, manufacturedU_def, hθx, Real.sin_add_int_mul_two_pi,
      Real.cos_add_int_mul_two_pi]
  · simp only [manufacturedBenchmarkState, manufacturedState_def, manufacturedH_def,
      manufacturedEta_def, manufacturedU_def, hθy, Real.sin_add_int_mul_two_pi,
      Real.cos_add_int_mul_two_pi]

/-- Strict depth positivity $999.99 \le h(t, x, y)$ and relative oscillation bound
$|\eta(t, x, y)| \le 10^{-5} H$ for the benchmark manufactured layer thickness. -/
theorem manufacturedBenchmarkH_bounds (L t x y : ℝ) :
    (99999 / 100 : ℝ) ≤ manufacturedH 1000 (1 / 100) (2 * Real.pi / L) (2 * Real.pi / L)
      (manufacturedBenchmarkFreq L) t x y ∧
    |manufacturedEta (1 / 100) (2 * Real.pi / L) (2 * Real.pi / L)
      (manufacturedBenchmarkFreq L) t x y| ≤ (1 / 100000 : ℝ) * 1000 := by
  have habs : |manufacturedEta (1 / 100) (2 * Real.pi / L) (2 * Real.pi / L)
      (manufacturedBenchmarkFreq L) t x y| ≤ 1 / 100 := by
    rw [manufacturedEta_def, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100)]
    exact mul_le_of_le_one_right (by norm_num) (Real.abs_sin_le_one _)
  have hlow := neg_le_of_abs_le habs
  rw [manufacturedH_def]
  exact ⟨by linarith, by linarith⟩

/-- Unconditional residual identity for `manufacturedBenchmarkState` across all $(t, x, y)$. -/
theorem balanceLawResidual_manufacturedBenchmarkState (L t x y : ℝ) :
    balanceLawResidual (nonlinearSWEFluxX 10) (nonlinearSWEFluxY 10)
      (nonlinearSWESource (1 / 10000)) (manufacturedBenchmarkState L) t x y =
      manufacturedBenchmarkSource L t x y :=
  balanceLawResidual_manufacturedState 1000 10 (1 / 10000) (1 / 100) (1 / 100)
    (2 * Real.pi / L) (2 * Real.pi / L) (manufacturedBenchmarkFreq L)
    (fun τ ξ ζ ↦ by linarith [(manufacturedBenchmarkH_bounds L τ ξ ζ).1]) t x y

/-- **Grid-independent rank-`3` TT representation of the manufactured layer thickness**:
$h(t, x_i, y_j) = H + \hat{\eta}\sin(k_x x_i + k_y y_j - \hat{\omega} t)$ admits bond ranks
`![1, 3, 1]` on any $N_x \times N_y$ grid. -/
theorem admitsTTWithRanks_manufacturedH (H ηHat kx ky ωHat t : ℝ)
    {Nx Ny : ℕ} (xGrid : Fin Nx → ℝ) (yGrid : Fin Ny → ℝ) :
    TensorTrain.AdmitsTTWithRanks ![1, 3, 1]
      (fun idx : (p : Fin 2) → Fin (![Nx, Ny] p) ↦
        manufacturedH H ηHat kx ky ωHat t (xGrid (idx 0)) (yGrid (idx 1))) := by
  let G₁ : Matrix (Fin Nx) (Fin 3) ℝ :=
    Matrix.of fun i k ↦
      ![H, ηHat * Real.sin (kx * xGrid i), ηHat * Real.cos (kx * xGrid i)] k
  let G₂ : Matrix (Fin 3) (Fin Ny) ℝ :=
    Matrix.of fun k j ↦
      ![1, Real.cos (ky * yGrid j - ωHat * t), Real.sin (ky * yGrid j - ωHat * t)] k
  have hmul : ∀ (i : Fin Nx) (j : Fin Ny),
      manufacturedH H ηHat kx ky ωHat t (xGrid i) (yGrid j) = (G₁ * G₂) i j := by
    intro i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    have hsplit : kx * xGrid i + ky * yGrid j - ωHat * t =
        kx * xGrid i + (ky * yGrid j - ωHat * t) := by ring
    dsimp only [G₁, G₂, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    rw [manufacturedH_def, manufacturedEta_def, hsplit, Real.sin_add]
    ring
  have hfn : (fun idx : (p : Fin 2) → Fin (![Nx, Ny] p) ↦
      manufacturedH H ηHat kx ky ωHat t (xGrid (idx 0)) (yGrid (idx 1))) =
      fun idx ↦ (G₁ * G₂) (idx 0) (idx 1) := funext fun idx ↦ hmul (idx 0) (idx 1)
  rw [hfn]
  exact admitsTTWithRanks_tt2DOfMatrices G₁ G₂

/-- Rapid geometric convergence $(1 - 10^{-5})^{-1} H^{-1} (10^{-5})^{K + 1}$ of the Taylor
reciprocal series on any zero-mean grid discretization of the manufactured shallow-water layer
thickness ($H = 1000$, $\rho = 10^{-5}$). -/
theorem manufacturedBenchmark_recip_error_le {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (L t : ℝ) (xGrid : Fin Nx → ℝ) (yGrid : Fin Ny → ℝ)
    (hη_sum : ∑ idx : (p : Fin 2) → Fin (![Nx, Ny] p),
      manufacturedEta (1 / 100) (2 * Real.pi / L) (2 * Real.pi / L)
        (manufacturedBenchmarkFreq L) t (xGrid (idx 0)) (yGrid (idx 1)) = 0)
    (K : ℕ) (idx : (p : Fin 2) → Fin (![Nx, Ny] p)) :
    let hGrid : ((p : Fin 2) → Fin (![Nx, Ny] p)) → ℝ :=
      fun j ↦ manufacturedH 1000 (1 / 100) (2 * Real.pi / L) (2 * Real.pi / L)
        (manufacturedBenchmarkFreq L) t (xGrid (j 0)) (yGrid (j 1))
    |(hGrid idx)⁻¹ - taylorRecipApprox hGrid K idx| ≤
      ((1 - (1 / 100000 : ℝ)) * 1000)⁻¹ * (1 / 100000 : ℝ) ^ (K + 1) ∧
    Filter.Tendsto (fun M : ℕ ↦ taylorRecipApprox hGrid M idx)
      Filter.atTop (𝓝 (hGrid idx)⁻¹) := by
  have : Nonempty ((p : Fin 2) → Fin (![Nx, Ny] p)) := ⟨idx2D 0 0⟩
  have hamp : ∀ j : (p : Fin 2) → Fin (![Nx, Ny] p),
      |manufacturedEta (1 / 100) (2 * Real.pi / L) (2 * Real.pi / L)
        (manufacturedBenchmarkFreq L) t (xGrid (j 0)) (yGrid (j 1))| ≤
        (1 / 100000 : ℝ) * 1000 :=
    fun j ↦ (manufacturedBenchmarkH_bounds L t (xGrid (j 0)) (yGrid (j 1))).2
  simpa only [manufacturedH_def] using
    shallowWaterDepth_recip_error_le (by norm_num : (0 : ℝ) < 1000) hη_sum
      (by norm_num : (0 : ℝ) ≤ 1 / 100000) (by norm_num : (1 / 100000 : ℝ) < 1) hamp K idx

/-- Concrete instantiation of `manufacturedBenchmark_recip_error_le` on the half-period grid
$\{0, L / 2\}^2$ ($L = 10^7$), where zero mean holds automatically by
$\sin(\theta + \pi) = -\sin\theta$. -/
theorem manufacturedPaper_recip_error_le_halfPeriod (t : ℝ) (K : ℕ)
    (idx : (p : Fin 2) → Fin (![2, 2] p)) :
    let L : ℝ := 10 ^ 7
    let xGrid : Fin 2 → ℝ := ![0, L / 2]
    let hGrid : ((p : Fin 2) → Fin (![2, 2] p)) → ℝ :=
      fun j ↦ manufacturedH 1000 (1 / 100) (2 * Real.pi / L) (2 * Real.pi / L)
        (manufacturedBenchmarkFreq L) t (xGrid (j 0)) (xGrid (j 1))
    |(hGrid idx)⁻¹ - taylorRecipApprox hGrid K idx| ≤
      ((1 - (1 / 100000 : ℝ)) * 1000)⁻¹ * (1 / 100000 : ℝ) ^ (K + 1) ∧
    Filter.Tendsto (fun M : ℕ ↦ taylorRecipApprox hGrid M idx)
      Filter.atTop (𝓝 (hGrid idx)⁻¹) := by
  let L : ℝ := 10 ^ 7
  let xGrid : Fin 2 → ℝ := ![0, L / 2]
  have hL : L ≠ 0 := by norm_num [L]
  have hx0 : xGrid 0 = 0 := rfl
  have hx1 : xGrid 1 = L / 2 := rfl
  let e : Fin (![2, 2] 0) × Fin (![2, 2] 1) ≃ ((p : Fin 2) → Fin (![2, 2] p)) :=
    { toFun := fun pq ↦ Fin.cases (motive := fun p : Fin 2 ↦ Fin (![2, 2] p)) pq.1
        (fun q ↦ (Fin.eq_zero q).symm ▸ pq.2)
      invFun := fun j ↦ (j 0, j 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun j ↦ funext fun p ↦ Fin.cases rfl (fun q ↦ by fin_cases q; rfl) p }
  have he0 : ∀ pq : Fin (![2, 2] 0) × Fin (![2, 2] 1), e pq 0 = pq.1 := fun _ ↦ rfl
  have he1 : ∀ pq : Fin (![2, 2] 0) × Fin (![2, 2] 1), e pq 1 = pq.2 := fun _ ↦ rfl
  have hη_sum : ∑ j : (p : Fin 2) → Fin (![2, 2] p),
      manufacturedEta (1 / 100) (2 * Real.pi / L) (2 * Real.pi / L)
        (manufacturedBenchmarkFreq L) t (xGrid (j 0)) (xGrid (j 1)) = 0 := by
    rw [← e.sum_comp, Fintype.sum_prod_type]
    simp_rw [he0, he1]
    have hsum0 : ∀ xVal : ℝ,
        ∑ j : Fin (![2, 2] 1),
          manufacturedEta (1 / 100) (2 * Real.pi / L) (2 * Real.pi / L)
            (manufacturedBenchmarkFreq L) t xVal (xGrid j) = 0 := by
      intro xVal
      change ∑ j : Fin 2, _ = 0
      rw [Fin.sum_univ_two, hx0, hx1]
      have hshift :
          (2 * Real.pi / L) * xVal + (2 * Real.pi / L) * (L / 2) -
            manufacturedBenchmarkFreq L * t =
          ((2 * Real.pi / L) * xVal + (2 * Real.pi / L) * 0 -
            manufacturedBenchmarkFreq L * t) + Real.pi := by
        field_simp [hL]; ring
      simp only [manufacturedEta_def, hshift, Real.sin_add_pi]
      ring
    exact Finset.sum_eq_zero fun x _ ↦ hsum0 (xGrid x)
  exact manufacturedBenchmark_recip_error_le L t xGrid xGrid hη_sum K idx

end Papers.arxiv_2408_03483
