module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clarissa Astuto, "High order multiscale
   methods for advection-diffusion equation in highly oscillatory regimes: application to
   surfactant diffusion and generalization to arbitrary domains", arXiv:2401.12226 (v1),
   https://arxiv.org/abs/2401.12226. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_12226.SpatialDiscretization

/-!
# Crank–Nicolson Manufactured-Solution Residuals and Forcing Notes

This module formalizes the Section 3 manufactured exact solution (`manufacturedExactSol`), grid
sampling (`sampleToGridState`), stationary cubic spatial velocity (`cubicSpatialTestVelocity`),
the literal unparenthesized Crank–Nicolson manufactured forcing formulas from Eqs. (3.1) and
(3.5) (`paperCrankNicolsonConstResidual`, `paperCrankNicolsonVarResidual`) together with the
`O(1)` inconsistency counterexample (`paperCrankNicolson_errata_counterexample`), and the
repaired symmetric Crank–Nicolson residuals (`crankNicolsonConstResidual`,
`crankNicolsonVarResidual`) with exact linear-in-time consistency theorems
(`arXiv:2401.12226v1`).

## Main declarations

- **Manufactured test helpers**: `manufacturedExactSol`, `manufacturedExactSol_zero`,
  `sampleToGridState`, `cubicSpatialTestVelocity`.
- **Literal vs. repaired Crank–Nicolson residuals**: `paperCrankNicolsonConstResidual`,
  `paperCrankNicolsonVarResidual`, `crankNicolsonConstResidual`, `crankNicolsonVarResidual`.
- **Consistency and discrepancy counterexample**: `paperCrankNicolson_errata_counterexample`,
  `crankNicolsonConstResidual_zero_of_linear_time`,
  `crankNicolsonVarResidual_zero_of_linear_time`.

## Source correspondence

- Section 3 (`arXiv:2401.12226v1`, lines 919–960, Eqs. (3.1)–(3.7)). See `README.md`
  (`## Formalization Notes`) for details on the unparenthesized forcing term in Eqs. (3.1) and
  (3.5).
-/

public section

namespace Papers.arxiv_2401_12226

/-! ### Manufactured Exact Solution and Stationary Benchmark Sampling -/

/-- Manufactured exact two-Gaussian spatial accuracy benchmark solution `c^{exa}(t, x, y)`. -/
noncomputable def manufacturedExactSol (m₁ m₂ : ℝ × ℝ) (σ t : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.cos t * Real.exp (-((p.1 - m₁.1) ^ 2 + (p.2 - m₁.2) ^ 2) / (2 * σ ^ 2)) +
    Real.sin t * Real.exp (-((p.1 - m₂.1) ^ 2 + (p.2 - m₂.2) ^ 2) / (2 * σ ^ 2))

theorem manufacturedExactSol_def : manufacturedExactSol = fun m₁ m₂ σ t p ↦
    Real.cos t * Real.exp (-((p.1 - m₁.1) ^ 2 + (p.2 - m₁.2) ^ 2) / (2 * σ ^ 2)) +
      Real.sin t * Real.exp (-((p.1 - m₂.1) ^ 2 + (p.2 - m₂.2) ^ 2) / (2 * σ ^ 2)) := by rfl

theorem manufacturedExactSol_apply (m₁ m₂ : ℝ × ℝ) (σ t : ℝ) (p : ℝ × ℝ) :
    manufacturedExactSol m₁ m₂ σ t p =
      Real.cos t * Real.exp (-((p.1 - m₁.1) ^ 2 + (p.2 - m₁.2) ^ 2) / (2 * σ ^ 2)) +
        Real.sin t * Real.exp (-((p.1 - m₂.1) ^ 2 + (p.2 - m₂.2) ^ 2) / (2 * σ ^ 2)) := by rfl

/-- Initial value `c^{exa}(0, x, y)` coinciding with the Gaussian benchmark initial condition. -/
@[simp] theorem manufacturedExactSol_zero (m₁ m₂ : ℝ × ℝ) (σ : ℝ) (p : ℝ × ℝ) :
    manufacturedExactSol m₁ m₂ σ 0 p =
      Real.exp (-((p.1 - m₁.1) ^ 2 + (p.2 - m₁.2) ^ 2) / (2 * σ ^ 2)) := by
  simp [manufacturedExactSol_apply]

/-- Sampling of a continuous spatial profile `f : ℝ × ℝ → ℝ` onto `GridState N`. -/
noncomputable def sampleToGridState (a h : ℝ) (N : ℕ) (f : ℝ × ℝ → ℝ) : GridState N :=
  WithLp.toLp 2 fun p ↦ f (gridCoord a h p)

theorem sampleToGridState_def (a h : ℝ) (N : ℕ) :
    sampleToGridState a h N = fun f ↦ WithLp.toLp 2 fun p ↦ f (gridCoord a h p) := by rfl

@[simp] theorem sampleToGridState_apply_ofLp (a h : ℝ) (N : ℕ) (f : ℝ × ℝ → ℝ) (p : GridIdx N) :
    (sampleToGridState a h N f).ofLp p = f (gridCoord a h p) := by rfl

/-- Stationary cubic test velocity `(u^x, u^y) = (x^3, y^3)` sampled on `GridVelocity N`. -/
noncomputable def cubicSpatialTestVelocity (a h : ℝ) (N : ℕ) : GridVelocity N :=
  WithLp.toLp 2 fun q ↦
    if q.2 = 0 then (gridCoord a h q.1).1 ^ 3 else (gridCoord a h q.1).2 ^ 3

theorem cubicSpatialTestVelocity_def (a h : ℝ) (N : ℕ) :
    cubicSpatialTestVelocity a h N = WithLp.toLp 2 fun q ↦
      if q.2 = 0 then (gridCoord a h q.1).1 ^ 3 else (gridCoord a h q.1).2 ^ 3 := by rfl

@[simp] theorem cubicSpatialTestVelocity_apply_ofLp (a h : ℝ) (N : ℕ) (p : GridIdx N)
    (k : Fin 2) :
    (cubicSpatialTestVelocity a h N).ofLp (p, k) =
      if k = 0 then (gridCoord a h p).1 ^ 3 else (gridCoord a h p).2 ^ 3 := by rfl

/-! ### Crank–Nicolson Residuals and Source Forcing Erratum -/

/-- Literal displayed Crank–Nicolson step residual from Eq. (3.1) for the constant-velocity
fourth-order scheme, omitting parentheses around `srcCurr + srcNext` (`(1 / 2) srcCurr + srcNext`;
Eq. (3.5) prints the same unparenthesized forcing form in the variable-velocity setting). -/
noncomputable def paperCrankNicolsonConstResidual (D u h dt : ℝ) (N : ℕ)
    (cCurr cNext srcCurr srcNext : GridState N) : GridState N :=
  dt⁻¹ • (cNext - cCurr) -
    (1 / 2 : ℝ) • ((fourthOrderLaplacianOp D h N + fourthOrderConstAdvectionOp u h N)
      (cCurr + cNext)) -
    ((1 / 2 : ℝ) • srcCurr + srcNext)

theorem paperCrankNicolsonConstResidual_def : paperCrankNicolsonConstResidual =
    fun D u h dt N cCurr cNext srcCurr srcNext ↦
      dt⁻¹ • (cNext - cCurr) -
        (1 / 2 : ℝ) • ((fourthOrderLaplacianOp D h N + fourthOrderConstAdvectionOp u h N)
          (cCurr + cNext)) -
        ((1 / 2 : ℝ) • srcCurr + srcNext) := by rfl

@[simp] theorem paperCrankNicolsonConstResidual_apply (D u h dt : ℝ) (N : ℕ)
    (cCurr cNext srcCurr srcNext : GridState N) :
    paperCrankNicolsonConstResidual D u h dt N cCurr cNext srcCurr srcNext =
      dt⁻¹ • (cNext - cCurr) -
        (1 / 2 : ℝ) • ((fourthOrderLaplacianOp D h N + fourthOrderConstAdvectionOp u h N)
          (cCurr + cNext)) -
        ((1 / 2 : ℝ) • srcCurr + srcNext) := by rfl

/-- Literal displayed Crank–Nicolson step residual from Eq. (3.5) for the variable-coefficient
fourth-order scheme with velocity field `uGrid`, omitting parentheses around `srcCurr + srcNext`. -/
noncomputable def paperCrankNicolsonVarResidual (D h dt : ℝ) (N : ℕ) (uGrid : GridVelocity N)
    (cCurr cNext srcCurr srcNext : GridState N) : GridState N :=
  dt⁻¹ • (cNext - cCurr) -
    (1 / 2 : ℝ) • ((fourthOrderLaplacianOp D h N + fourthOrderAdvectionOp h N uGrid)
      (cCurr + cNext)) -
    ((1 / 2 : ℝ) • srcCurr + srcNext)

theorem paperCrankNicolsonVarResidual_def : paperCrankNicolsonVarResidual =
    fun D h dt N uGrid cCurr cNext srcCurr srcNext ↦
      dt⁻¹ • (cNext - cCurr) -
        (1 / 2 : ℝ) • ((fourthOrderLaplacianOp D h N + fourthOrderAdvectionOp h N uGrid)
          (cCurr + cNext)) -
        ((1 / 2 : ℝ) • srcCurr + srcNext) := by rfl

@[simp] theorem paperCrankNicolsonVarResidual_apply (D h dt : ℝ) (N : ℕ) (uGrid : GridVelocity N)
    (cCurr cNext srcCurr srcNext : GridState N) :
    paperCrankNicolsonVarResidual D h dt N uGrid cCurr cNext srcCurr srcNext =
      dt⁻¹ • (cNext - cCurr) -
        (1 / 2 : ℝ) • ((fourthOrderLaplacianOp D h N + fourthOrderAdvectionOp h N uGrid)
          (cCurr + cNext)) -
        ((1 / 2 : ℝ) • srcCurr + srcNext) := by rfl

/-- Repaired symmetric Crank–Nicolson step residual for the fourth-order constant-coefficient
spatial scheme with forcing average `(1 / 2 : ℝ) • (srcCurr + srcNext)`. -/
noncomputable def crankNicolsonConstResidual (D u h dt : ℝ) (N : ℕ)
    (cCurr cNext srcCurr srcNext : GridState N) : GridState N :=
  dt⁻¹ • (cNext - cCurr) -
    (1 / 2 : ℝ) • ((fourthOrderLaplacianOp D h N + fourthOrderConstAdvectionOp u h N)
      (cCurr + cNext)) -
    (1 / 2 : ℝ) • (srcCurr + srcNext)

theorem crankNicolsonConstResidual_def : crankNicolsonConstResidual =
    fun D u h dt N cCurr cNext srcCurr srcNext ↦
      dt⁻¹ • (cNext - cCurr) -
        (1 / 2 : ℝ) • ((fourthOrderLaplacianOp D h N + fourthOrderConstAdvectionOp u h N)
          (cCurr + cNext)) -
        (1 / 2 : ℝ) • (srcCurr + srcNext) := by rfl

@[simp] theorem crankNicolsonConstResidual_apply (D u h dt : ℝ) (N : ℕ)
    (cCurr cNext srcCurr srcNext : GridState N) :
    crankNicolsonConstResidual D u h dt N cCurr cNext srcCurr srcNext =
      dt⁻¹ • (cNext - cCurr) -
        (1 / 2 : ℝ) • ((fourthOrderLaplacianOp D h N + fourthOrderConstAdvectionOp u h N)
          (cCurr + cNext)) -
        (1 / 2 : ℝ) • (srcCurr + srcNext) := by rfl

/-- Repaired symmetric Crank–Nicolson step residual for the fourth-order variable-coefficient
spatial scheme with velocity field `uGrid` and forcing average
`(1 / 2 : ℝ) • (srcCurr + srcNext)`. -/
noncomputable def crankNicolsonVarResidual (D h dt : ℝ) (N : ℕ) (uGrid : GridVelocity N)
    (cCurr cNext srcCurr srcNext : GridState N) : GridState N :=
  dt⁻¹ • (cNext - cCurr) -
    (1 / 2 : ℝ) • ((fourthOrderLaplacianOp D h N + fourthOrderAdvectionOp h N uGrid)
      (cCurr + cNext)) -
    (1 / 2 : ℝ) • (srcCurr + srcNext)

theorem crankNicolsonVarResidual_def : crankNicolsonVarResidual =
    fun D h dt N uGrid cCurr cNext srcCurr srcNext ↦
      dt⁻¹ • (cNext - cCurr) -
        (1 / 2 : ℝ) • ((fourthOrderLaplacianOp D h N + fourthOrderAdvectionOp h N uGrid)
          (cCurr + cNext)) -
        (1 / 2 : ℝ) • (srcCurr + srcNext) := by rfl

@[simp] theorem crankNicolsonVarResidual_apply (D h dt : ℝ) (N : ℕ) (uGrid : GridVelocity N)
    (cCurr cNext srcCurr srcNext : GridState N) :
    crankNicolsonVarResidual D h dt N uGrid cCurr cNext srcCurr srcNext =
      dt⁻¹ • (cNext - cCurr) -
        (1 / 2 : ℝ) • ((fourthOrderLaplacianOp D h N + fourthOrderAdvectionOp h N uGrid)
          (cCurr + cNext)) -
        (1 / 2 : ℝ) • (srcCurr + srcNext) := by rfl

private lemma deepInterior22_const_laplacian (D h α : ℝ) :
    let p₀ : GridIdx 4 := (⟨2, by omega⟩, ⟨2, by omega⟩)
    (fourthOrderLaplacianOp D h 4 (WithLp.toLp 2 fun _ ↦ α)).ofLp p₀ = 0 := by
  intro p₀
  have hdi : IsDeepInteriorIdx p₀ := by simp [p₀, isDeepInteriorIdx_iff]
  have hp1 : p₀.1.1 = 2 := rfl
  have hp2 : p₀.2.1 = 2 := rfl
  rw [fourthOrderLaplacianOp_of_isDeepInteriorIdx D h _ hdi, fourthOrderLaplacianStencil_apply]
  have hmem : ∀ q : ℤ × ℤ, 0 ≤ q.1 → q.1 ≤ 4 → 0 ≤ q.2 → q.2 ≤ 4 →
      gridExtendZero (WithLp.toLp 2 fun _ : GridIdx 4 ↦ α) q = α := by
    intro q hx1 hx2 hy1 hy2
    simp [gridExtendZero_def, hx1, hx2, hy1, hy2]
  rw [hmem ((p₀.1.1 : ℤ), (p₀.2.1 : ℤ)) (by omega) (by omega) (by omega) (by omega),
    hmem ((p₀.1.1 : ℤ), (p₀.2.1 : ℤ) - 2) (by omega) (by omega) (by omega) (by omega),
    hmem ((p₀.1.1 : ℤ), (p₀.2.1 : ℤ) - 1) (by omega) (by omega) (by omega) (by omega),
    hmem ((p₀.1.1 : ℤ), (p₀.2.1 : ℤ) + 1) (by omega) (by omega) (by omega) (by omega),
    hmem ((p₀.1.1 : ℤ), (p₀.2.1 : ℤ) + 2) (by omega) (by omega) (by omega) (by omega),
    hmem ((p₀.1.1 : ℤ) - 2, (p₀.2.1 : ℤ)) (by omega) (by omega) (by omega) (by omega),
    hmem ((p₀.1.1 : ℤ) - 1, (p₀.2.1 : ℤ)) (by omega) (by omega) (by omega) (by omega),
    hmem ((p₀.1.1 : ℤ) + 1, (p₀.2.1 : ℤ)) (by omega) (by omega) (by omega) (by omega),
    hmem ((p₀.1.1 : ℤ) + 2, (p₀.2.1 : ℤ)) (by omega) (by omega) (by omega) (by omega)]
  ring

private lemma deepInterior22_const_advection (u h α : ℝ) :
    let p₀ : GridIdx 4 := (⟨2, by omega⟩, ⟨2, by omega⟩)
    (fourthOrderConstAdvectionOp u h 4 (WithLp.toLp 2 fun _ ↦ α)).ofLp p₀ = 0 := by
  intro p₀
  have hnb : ¬ IsBoundaryIdx p₀ := by simp [p₀, isBoundaryIdx_iff]
  have hp1 : p₀.1.1 = 2 := rfl
  have hp2 : p₀.2.1 = 2 := rfl
  rw [fourthOrderConstAdvectionOp_apply_ofLp, ite_eq_right_iff.mpr fun hb ↦ absurd hb hnb,
    fourthOrderAdvectionConstStencil_apply]
  have hmem : ∀ q : ℤ × ℤ, 0 ≤ q.1 → q.1 ≤ 4 → 0 ≤ q.2 → q.2 ≤ 4 →
      gridExtendZero (WithLp.toLp 2 fun _ : GridIdx 4 ↦ α) q = α := by
    intro q hx1 hx2 hy1 hy2
    simp [gridExtendZero_def, hx1, hx2, hy1, hy2]
  rw [hmem ((p₀.1.1 : ℤ), (p₀.2.1 : ℤ) - 2) (by omega) (by omega) (by omega) (by omega),
    hmem ((p₀.1.1 : ℤ), (p₀.2.1 : ℤ) - 1) (by omega) (by omega) (by omega) (by omega),
    hmem ((p₀.1.1 : ℤ), (p₀.2.1 : ℤ) + 1) (by omega) (by omega) (by omega) (by omega),
    hmem ((p₀.1.1 : ℤ), (p₀.2.1 : ℤ) + 2) (by omega) (by omega) (by omega) (by omega),
    hmem ((p₀.1.1 : ℤ) - 2, (p₀.2.1 : ℤ)) (by omega) (by omega) (by omega) (by omega),
    hmem ((p₀.1.1 : ℤ) - 1, (p₀.2.1 : ℤ)) (by omega) (by omega) (by omega) (by omega),
    hmem ((p₀.1.1 : ℤ) + 1, (p₀.2.1 : ℤ)) (by omega) (by omega) (by omega) (by omega),
    hmem ((p₀.1.1 : ℤ) + 2, (p₀.2.1 : ℤ)) (by omega) (by omega) (by omega) (by omega)]
  ring

/-- Consistency on the spatially constant manufactured solution `c^{exa}(x, y, t) = t`:
the repaired Crank–Nicolson residuals vanish identically at the deep interior node `(2, 2)`
for every `D, u, h : ℝ` and `dt ≠ 0`, whereas the literal unparenthesized paper expressions
`paperCrankNicolsonConstResidual` and `paperCrankNicolsonVarResidual` incur an `O(1)` error
`-1 / 2 ≠ 0` regardless of `dt` and `h`. -/
theorem paperCrankNicolson_errata_counterexample (D u h a : ℝ) {dt : ℝ} (hdt : dt ≠ 0) :
    let p₀ : GridIdx 4 := (⟨2, by omega⟩, ⟨2, by omega⟩)
    let cCurr : GridState 4 := sampleToGridState a h 4 (fun _ ↦ 0)
    let cNext : GridState 4 := sampleToGridState a h 4 (fun _ ↦ dt)
    let src : GridState 4 := sampleToGridState a h 4 (fun _ ↦ 1)
    IsDeepInteriorIdx p₀ ∧
      (crankNicolsonConstResidual D u h dt 4 cCurr cNext src src).ofLp p₀ = 0 ∧
      (crankNicolsonVarResidual D h dt 4 0 cCurr cNext src src).ofLp p₀ = 0 ∧
      (paperCrankNicolsonConstResidual D u h dt 4 cCurr cNext src src).ofLp p₀ = -(1 / 2) ∧
      (paperCrankNicolsonVarResidual D h dt 4 0 cCurr cNext src src).ofLp p₀ = -(1 / 2) ∧
      (paperCrankNicolsonConstResidual D u h dt 4 cCurr cNext src src).ofLp p₀ ≠ 0 ∧
      (paperCrankNicolsonVarResidual D h dt 4 0 cCurr cNext src src).ofLp p₀ ≠ 0 := by
  intro p₀ cCurr cNext src
  have hdi : IsDeepInteriorIdx p₀ := by simp [p₀, isDeepInteriorIdx_iff]
  have hsum : cCurr + cNext = WithLp.toLp 2 fun _ : GridIdx 4 ↦ dt := by
    ext q; simp [cCurr, cNext]
  have hsub : (cNext - cCurr).ofLp p₀ = dt := by simp [cCurr, cNext]
  have hsrc : src.ofLp p₀ = 1 := by simp [src]
  have hL : (fourthOrderLaplacianOp D h 4 (cCurr + cNext)).ofLp p₀ = 0 := by
    rw [hsum]; exact deepInterior22_const_laplacian D h dt
  have hC : (fourthOrderConstAdvectionOp u h 4 (cCurr + cNext)).ofLp p₀ = 0 := by
    rw [hsum]; exact deepInterior22_const_advection u h dt
  have hV : ((fourthOrderAdvectionOp h 4 0) (cCurr + cNext)).ofLp p₀ = 0 := by simp
  have hrepC : (crankNicolsonConstResidual D u h dt 4 cCurr cNext src src).ofLp p₀ = 0 := by
    rw [crankNicolsonConstResidual_apply]
    change dt⁻¹ * (cNext - cCurr).ofLp p₀ -
        (1 / 2 : ℝ) * ((fourthOrderLaplacianOp D h 4 (cCurr + cNext)).ofLp p₀ +
          (fourthOrderConstAdvectionOp u h 4 (cCurr + cNext)).ofLp p₀) -
        (1 / 2 : ℝ) * (src.ofLp p₀ + src.ofLp p₀) = 0
    rw [hsub, hL, hC, hsrc]; field_simp; ring
  have hrepV : (crankNicolsonVarResidual D h dt 4 0 cCurr cNext src src).ofLp p₀ = 0 := by
    rw [crankNicolsonVarResidual_apply]
    change dt⁻¹ * (cNext - cCurr).ofLp p₀ -
        (1 / 2 : ℝ) * ((fourthOrderLaplacianOp D h 4 (cCurr + cNext)).ofLp p₀ +
          ((fourthOrderAdvectionOp h 4 0) (cCurr + cNext)).ofLp p₀) -
        (1 / 2 : ℝ) * (src.ofLp p₀ + src.ofLp p₀) = 0
    rw [hsub, hL, hV, hsrc]; field_simp; ring
  have hpapC :
      (paperCrankNicolsonConstResidual D u h dt 4 cCurr cNext src src).ofLp p₀ = -(1 / 2) := by
    rw [paperCrankNicolsonConstResidual_apply]
    change dt⁻¹ * (cNext - cCurr).ofLp p₀ -
        (1 / 2 : ℝ) * ((fourthOrderLaplacianOp D h 4 (cCurr + cNext)).ofLp p₀ +
          (fourthOrderConstAdvectionOp u h 4 (cCurr + cNext)).ofLp p₀) -
        ((1 / 2 : ℝ) * src.ofLp p₀ + src.ofLp p₀) = -(1 / 2)
    rw [hsub, hL, hC, hsrc]; field_simp; ring
  have hpapV :
      (paperCrankNicolsonVarResidual D h dt 4 0 cCurr cNext src src).ofLp p₀ = -(1 / 2) := by
    rw [paperCrankNicolsonVarResidual_apply]
    change dt⁻¹ * (cNext - cCurr).ofLp p₀ -
        (1 / 2 : ℝ) * ((fourthOrderLaplacianOp D h 4 (cCurr + cNext)).ofLp p₀ +
          ((fourthOrderAdvectionOp h 4 0) (cCurr + cNext)).ofLp p₀) -
        ((1 / 2 : ℝ) * src.ofLp p₀ + src.ofLp p₀) = -(1 / 2)
    rw [hsub, hL, hV, hsrc]; field_simp; ring
  refine ⟨hdi, hrepC, hrepV, hpapC, hpapV, ?_, ?_⟩
  · rw [hpapC]; norm_num
  · rw [hpapV]; norm_num

/-- Exact Crank–Nicolson residual vanishing for `crankNicolsonConstResidual` on any
linear-in-time profile `(t, p) ↦ c₀ p + t • r p` paired with exact spatial operator
`L = fourthOrderLaplacianOp D h N + fourthOrderConstAdvectionOp u h N`. -/
theorem crankNicolsonConstResidual_zero_of_linear_time (D u h : ℝ) {dt : ℝ} (hdt : dt ≠ 0)
    (N : ℕ) (c₀ r : GridState N) (t : ℝ) :
    let L := fourthOrderLaplacianOp D h N + fourthOrderConstAdvectionOp u h N
    let c := fun s : ℝ ↦ c₀ + s • r
    let F := fun s : ℝ ↦ r - L (c s)
    crankNicolsonConstResidual D u h dt N (c t) (c (t + dt)) (F t) (F (t + dt)) = 0 := by
  intro L c F
  ext p
  rw [crankNicolsonConstResidual_apply]
  have hsub : (c (t + dt) - c t).ofLp p = dt * r.ofLp p := by
    change (c₀ + (t + dt) • r - (c₀ + t • r)).ofLp p = dt * r.ofLp p
    simp; ring
  have haddL : (L (c t + c (t + dt))).ofLp p = (L (c t)).ofLp p + (L (c (t + dt))).ofLp p := by
    rw [map_add]; rfl
  have hrhs : (F t + F (t + dt)).ofLp p =
      2 * r.ofLp p - ((L (c t)).ofLp p + (L (c (t + dt))).ofLp p) := by
    change (r - L (c t) + (r - L (c (t + dt)))).ofLp p = _
    simp; ring
  change dt⁻¹ * (c (t + dt) - c t).ofLp p - (1 / 2 : ℝ) * (L (c t + c (t + dt))).ofLp p -
      (1 / 2 : ℝ) * (F t + F (t + dt)).ofLp p = 0
  rw [hsub, haddL, hrhs]; field_simp; ring

/-- Exact Crank–Nicolson residual vanishing for `crankNicolsonVarResidual` on any
linear-in-time profile `(t, p) ↦ c₀ p + t • r p` paired with variable-velocity spatial operator
`L = fourthOrderLaplacianOp D h N + fourthOrderAdvectionOp h N uGrid`. -/
theorem crankNicolsonVarResidual_zero_of_linear_time (D h : ℝ) {dt : ℝ} (hdt : dt ≠ 0)
    (N : ℕ) (uGrid : GridVelocity N) (c₀ r : GridState N) (t : ℝ) :
    let L := fourthOrderLaplacianOp D h N + fourthOrderAdvectionOp h N uGrid
    let c := fun s : ℝ ↦ c₀ + s • r
    let F := fun s : ℝ ↦ r - L (c s)
    crankNicolsonVarResidual D h dt N uGrid (c t) (c (t + dt)) (F t) (F (t + dt)) = 0 := by
  intro L c F
  ext p
  rw [crankNicolsonVarResidual_apply]
  have hsub : (c (t + dt) - c t).ofLp p = dt * r.ofLp p := by
    change (c₀ + (t + dt) • r - (c₀ + t • r)).ofLp p = dt * r.ofLp p
    simp; ring
  have haddL : (L (c t + c (t + dt))).ofLp p = (L (c t)).ofLp p + (L (c (t + dt))).ofLp p := by
    rw [map_add]; rfl
  have hrhs : (F t + F (t + dt)).ofLp p =
      2 * r.ofLp p - ((L (c t)).ofLp p + (L (c (t + dt))).ofLp p) := by
    change (r - L (c t) + (r - L (c (t + dt)))).ofLp p = _
    simp; ring
  change dt⁻¹ * (c (t + dt) - c t).ofLp p - (1 / 2 : ℝ) * (L (c t + c (t + dt))).ofLp p -
      (1 / 2 : ℝ) * (F t + F (t + dt)).ofLp p = 0
  rw [hsub, haddL, hrhs]; field_simp; ring

end Papers.arxiv_2401_12226
