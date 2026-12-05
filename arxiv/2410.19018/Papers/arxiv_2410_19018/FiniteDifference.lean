module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermo Federico Umbricht, Diana Rubio,
   Domingo Alberto Tarzia, "Bilayer one-dimensional Convection-Diffusion-Reaction-Source
   problem. Analytical and numerical solution", arXiv:2410.19018 (v1),
   https://arxiv.org/abs/2410.19018, DOI: https://doi.org/10.1016/j.ijthermalsci.2024.109471.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_19018.Model
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit Finite-Difference Scheme, CFL Analysis, and Numerical Example

Formalization of Sections 7 and 8 of Guillermo Federico Umbricht, Diana Rubio, and
Domingo Alberto Tarzia, *Bilayer one-dimensional Convection-Diffusion-Reaction-Source problem.
Analytical and numerical solution*, `arXiv:2410.19018v1`
(DOI: `10.1016/j.ijthermalsci.2024.109471`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_19018.GridParams`, `Papers.arxiv_2410_19018.GridParams.gridX`,
  `Papers.arxiv_2410_19018.GridParams.gridT`: uniform 2D space-time grid partitions
  (`\eqref{particion1}`--`\eqref{particion3}`).
- `Papers.arxiv_2410_19018.zeta11`--`Papers.arxiv_2410_19018.upsilon22`: finite-difference
  stencil weights and algebraic boundary/interface elimination coefficients (`\eqref{OtroAux}`).
- `Papers.arxiv_2410_19018.fd_left_bc_iff`, `Papers.arxiv_2410_19018.fd_right_bc_iff`,
  `Papers.arxiv_2410_19018.fd_interface_elim_iff`: algebraic equivalence between discrete Robin
  boundary / interfacial jump-flux conditions and the explicit update weights.
- `Papers.arxiv_2410_19018.fdSolve1`, `Papers.arxiv_2410_19018.fdSolve2`,
  `Papers.arxiv_2410_19018.fdSolve_satisfies_discret`: explicit time-stepping scheme solving the
  algebraic system `\eqref{Discret}`.
- `Papers.arxiv_2410_19018.zeta1_nonneg_of_cfl`,
  `Papers.arxiv_2410_19018.zeta2_nonneg_of_cfl`,
  `Papers.arxiv_2410_19018.fd_interior_max_principle`: stencil positivity and discrete interior
  maximum principle.
- `Papers.arxiv_2410_19018.erratum_cond_est_cfl_counterexample`: counterexample showing that the
  printed inequality `\eqref{cond_est}` fails to ensure stencil nonnegativity or Lax--Richtmyer /
  Morton--Mayers stability.
- `Papers.arxiv_2410_19018.MaterialProps`, `Papers.arxiv_2410_19018.matPb`--
  `Papers.arxiv_2410_19018.matAg`, `Papers.arxiv_2410_19018.bilayerOfMaterials`,
  `Papers.arxiv_2410_19018.agCuExampleParams`, `Papers.arxiv_2410_19018.example1Source1`,
  `Papers.arxiv_2410_19018.example1Source2`,
  `Papers.arxiv_2410_19018.erratum_example1_max_source1`: Section 8 materials table, Example 1
  parabolic heat source analysis, and source peak discrepancy witness.

## Source correspondence

- `Paper_GUDRDT_23Oct2024.tex`:
  - Section 7 (`\eqref{Disct_Interf}`--`\eqref{cond_est}`, lines 898--990): grid partition,
    algebraic elimination, explicit finite-difference solver, CFL analysis, and `\eqref{cond_est}`
    discrepancy witness.
  - Section 8 (Table `Prop_Termicas`, `Example 1`, `\eqref{fuente}`, lines 991--1126): material
    properties, `Ag-Cu` setup, and sharp heat source bounds.

## Formalization notes

- In `\eqref{cond_est}` (`Paper_GUDRDT_23Oct2024.tex`, lines 982--986), the printed condition
  `(βₘ Δt / (2 Δx))² < 2 (αₘ Δt / Δx²) < 1` replaces `(βₘ Δt / Δx)²` with `(βₘ Δt / (2 Δx))²`
  (off by a factor of `4`) and omits `νₘ`; see `erratum_cond_est_cfl_counterexample`.
- In line 1043 (`Paper_GUDRDT_23Oct2024.tex`), the peak value of `s₁` in Example 1
  (`\eqref{fuente}`) is stated as `0.5 °C/s`, whereas `s₁(0.2, 36000) = 5/8 = 0.625 °C/s`; see
  `example1Source1_peak` and `erratum_example1_max_source1`.
-/

namespace Papers.arxiv_2410_19018

public section

/-! ### Uniform Space-Time Partition (`\eqref{particion1}`--`\eqref{particion3}`) -/

/-- Uniform 2D space-time discretization parameters (`\eqref{particion1}`--`\eqref{particion3}`). -/
@[ext]
structure GridParams where
  /-- Spatial mesh step `Δx > 0` `[m]`. -/
  dx : ℝ
  /-- Time step `Δt > 0` `[s]`. -/
  dt : ℝ
  /-- 1-based interface spatial index `n_l ≥ 2`. -/
  nl : ℕ
  /-- 1-based right-boundary spatial index `n_L > n_l`. -/
  nL : ℕ
  /-- Number of time levels `J ≥ 2`. -/
  J : ℕ
  /-- Positivity of spatial step `Δx`. -/
  hdx : 0 < dx
  /-- Positivity of time step `Δt`. -/
  hdt : 0 < dt
  /-- Layer 1 has at least left boundary and interface nodes (`n_l ≥ 2`). -/
  hnl : 2 ≤ nl
  /-- Layer 2 extends strictly past the interface (`n_L > n_l`). -/
  hnL : nl < nL
  /-- At least two time levels are present (`J ≥ 2`). -/
  hJ : 2 ≤ J

namespace GridParams

/-- Uniform spatial grid coordinate `x_i = (i - 1) Δx` (`\eqref{particion2}`). -/
@[expose] noncomputable def gridX (g : GridParams) (i : ℕ) : ℝ := ((i : ℝ) - 1) * g.dx

/-- Uniform temporal grid coordinate `t_j = (j - 1) Δt` (`\eqref{particion3}`). -/
@[expose] noncomputable def gridT (g : GridParams) (j : ℕ) : ℝ := ((j : ℝ) - 1) * g.dt

/-- Unapplied definition lemma for `gridX`. -/
theorem gridX_def (g : GridParams) (i : ℕ) : g.gridX i = ((i : ℝ) - 1) * g.dx := rfl

/-- Unapplied definition lemma for `gridT`. -/
theorem gridT_def (g : GridParams) (j : ℕ) : g.gridT j = ((j : ℝ) - 1) * g.dt := rfl

/-- Left spatial boundary `x₁ = 0`. -/
@[simp]
theorem gridX_one (g : GridParams) : g.gridX 1 = 0 := by
  simp [gridX]

/-- Initial temporal coordinate `t₁ = 0`. -/
@[simp]
theorem gridT_one (g : GridParams) : g.gridT 1 = 0 := by
  simp [gridT]

/-- Uniform spatial step relation `x_{i+1} - x_i = Δx`. -/
theorem gridX_step (g : GridParams) (i : ℕ) : g.gridX (i + 1) - g.gridX i = g.dx := by
  simp only [gridX, Nat.cast_add, Nat.cast_one]
  ring

/-- Uniform temporal step relation `t_{j+1} - t_j = Δt`. -/
theorem gridT_step (g : GridParams) (j : ℕ) : g.gridT (j + 1) - g.gridT j = g.dt := by
  simp only [gridT, Nat.cast_add, Nat.cast_one]
  ring

/-- Spatial grid coordinates `x_i` are strictly increasing with `i`. -/
theorem gridX_strictMono (g : GridParams) : StrictMono g.gridX := by
  intro a b hab
  simp only [gridX]
  exact mul_lt_mul_of_pos_right (sub_lt_sub_right (Nat.cast_lt.mpr hab) 1) g.hdx

/-- Temporal grid coordinates `t_j` are strictly increasing with `j`. -/
theorem gridT_strictMono (g : GridParams) : StrictMono g.gridT := by
  intro a b hab
  simp only [gridT]
  exact mul_lt_mul_of_pos_right (sub_lt_sub_right (Nat.cast_lt.mpr hab) 1) g.hdt

/-- Non-vacuity witness showing `GridParams` is inhabited. -/
theorem gridParams_nonempty : Nonempty GridParams := by
  refine ⟨{
    dx := 1 / 10, dt := 1, nl := 5, nL := 11, J := 10,
    hdx := by norm_num, hdt := by norm_num,
    hnl := by norm_num, hnL := by norm_num, hJ := by norm_num
  }⟩

end GridParams

/-! ### Finite-Difference Stencil & Elimination Coefficients (`\eqref{OtroAux}`) -/

/-- Layer-1 forward spatial stencil weight `ζ₁₁` (`\eqref{OtroAux}`). -/
@[expose] noncomputable def zeta11 (p : PhysicalParams) (g : GridParams) : ℝ :=
  p.α₁ * g.dt / g.dx ^ 2 - p.β₁ * g.dt / (2 * g.dx)

/-- Layer-1 central temporal-reaction stencil weight `ζ₁₂` (`\eqref{OtroAux}`). -/
@[expose] noncomputable def zeta12 (p : PhysicalParams) (g : GridParams) : ℝ :=
  1 - 2 * (p.α₁ * g.dt / g.dx ^ 2) + p.ν₁ * g.dt

/-- Layer-1 backward spatial stencil weight `ζ₁₃` (`\eqref{OtroAux}`). -/
@[expose] noncomputable def zeta13 (p : PhysicalParams) (g : GridParams) : ℝ :=
  p.α₁ * g.dt / g.dx ^ 2 + p.β₁ * g.dt / (2 * g.dx)

/-- Layer-2 forward spatial stencil weight `ζ₂₁` (`\eqref{OtroAux}`). -/
@[expose] noncomputable def zeta21 (p : PhysicalParams) (g : GridParams) : ℝ :=
  p.α₂ * g.dt / g.dx ^ 2 - p.β₂ * g.dt / (2 * g.dx)

/-- Layer-2 central temporal-reaction stencil weight `ζ₂₂` (`\eqref{OtroAux}`). -/
@[expose] noncomputable def zeta22 (p : PhysicalParams) (g : GridParams) : ℝ :=
  1 - 2 * (p.α₂ * g.dt / g.dx ^ 2) + p.ν₂ * g.dt

/-- Layer-2 backward spatial stencil weight `ζ₂₃` (`\eqref{OtroAux}`). -/
@[expose] noncomputable def zeta23 (p : PhysicalParams) (g : GridParams) : ℝ :=
  p.α₂ * g.dt / g.dx ^ 2 + p.β₂ * g.dt / (2 * g.dx)

/-- Left boundary coefficient `Π₁ = β₁ / α₁ + h₁ / κ₁` (`\eqref{OtroAux}`). -/
@[expose] noncomputable def pi1 (p : PhysicalParams) : ℝ :=
  p.β₁ / p.α₁ + p.h₁ / p.κ₁

/-- Right boundary coefficient `Π₂ = β₂ / α₂ - h₂ / κ₂` (`\eqref{OtroAux}`). -/
@[expose] noncomputable def pi2 (p : PhysicalParams) : ℝ :=
  p.β₂ / p.α₂ - p.h₂ / p.κ₂

/-- Left boundary elimination multiplier `ε₁ = 1 / (1 + Δx Π₁)` (`\eqref{OtroAux}`). -/
@[expose] noncomputable def eps1 (p : PhysicalParams) (g : GridParams) : ℝ :=
  1 / (1 + g.dx * pi1 p)

/-- Right boundary elimination multiplier `ε₂ = 1 / (1 - Δx Π₂)` (`\eqref{OtroAux}`). -/
@[expose] noncomputable def eps2 (p : PhysicalParams) (g : GridParams) : ℝ :=
  1 / (1 - g.dx * pi2 p)

/-- Dimensionless discrete contact resistance `Ω = R / Δx` (`\eqref{OtroAux}`). -/
@[expose] noncomputable def omegaFD (p : PhysicalParams) (g : GridParams) : ℝ :=
  p.R / g.dx

/-- Interface auxiliary coefficient `Z₁ = 1 - (β₁ / α₁) Δx` (`\eqref{OtroAux}`). -/
@[expose] noncomputable def z1 (p : PhysicalParams) (g : GridParams) : ℝ :=
  1 - (p.β₁ / p.α₁) * g.dx

/-- Interface auxiliary coefficient `Z₂ = 1 + (β₂ / α₂) Δx` (`\eqref{OtroAux}`). -/
@[expose] noncomputable def z2 (p : PhysicalParams) (g : GridParams) : ℝ :=
  1 + (p.β₂ / p.α₂) * g.dx

/-- Interface determinant `Λ = κ₁ Z₁ + κ₂ Z₂ (Ω + 1)` (`\eqref{OtroAux}`). -/
@[expose] noncomputable def lambdaFD (p : PhysicalParams) (g : GridParams) : ℝ :=
  p.κ₁ * z1 p g + p.κ₂ * z2 p g * (omegaFD p g + 1)

/-- Interface layer-1 left-neighbor coefficient `υ₁₁` (`\eqref{OtroAux}`). -/
@[expose] noncomputable def upsilon11 (p : PhysicalParams) (g : GridParams) : ℝ :=
  (p.κ₁ + p.κ₂ * omegaFD p g * z2 p g) / lambdaFD p g

/-- Interface layer-1 right-neighbor coefficient `υ₁₂` (`\eqref{OtroAux}`). -/
@[expose] noncomputable def upsilon12 (p : PhysicalParams) (g : GridParams) : ℝ :=
  p.κ₂ / lambdaFD p g

/-- Interface layer-2 left-neighbor coefficient `υ₂₁` (`\eqref{OtroAux}`). -/
@[expose] noncomputable def upsilon21 (p : PhysicalParams) (g : GridParams) : ℝ :=
  (p.κ₁ * (omegaFD p g + 1) - p.κ₁ * omegaFD p g * z1 p g) / lambdaFD p g

/-- Interface layer-2 right-neighbor coefficient `υ₂₂` (`\eqref{OtroAux}`). -/
@[expose] noncomputable def upsilon22 (p : PhysicalParams) (g : GridParams) : ℝ :=
  (p.κ₂ * (omegaFD p g + 1)) / lambdaFD p g

/-- Definition lemma for `zeta11`. -/
theorem zeta11_def (p : PhysicalParams) (g : GridParams) :
    zeta11 p g = p.α₁ * g.dt / g.dx ^ 2 - p.β₁ * g.dt / (2 * g.dx) := rfl

/-- Definition lemma for `zeta12`. -/
theorem zeta12_def (p : PhysicalParams) (g : GridParams) :
    zeta12 p g = 1 - 2 * (p.α₁ * g.dt / g.dx ^ 2) + p.ν₁ * g.dt := rfl

/-- Definition lemma for `zeta13`. -/
theorem zeta13_def (p : PhysicalParams) (g : GridParams) :
    zeta13 p g = p.α₁ * g.dt / g.dx ^ 2 + p.β₁ * g.dt / (2 * g.dx) := rfl

/-- Definition lemma for `zeta21`. -/
theorem zeta21_def (p : PhysicalParams) (g : GridParams) :
    zeta21 p g = p.α₂ * g.dt / g.dx ^ 2 - p.β₂ * g.dt / (2 * g.dx) := rfl

/-- Definition lemma for `zeta22`. -/
theorem zeta22_def (p : PhysicalParams) (g : GridParams) :
    zeta22 p g = 1 - 2 * (p.α₂ * g.dt / g.dx ^ 2) + p.ν₂ * g.dt := rfl

/-- Definition lemma for `zeta23`. -/
theorem zeta23_def (p : PhysicalParams) (g : GridParams) :
    zeta23 p g = p.α₂ * g.dt / g.dx ^ 2 + p.β₂ * g.dt / (2 * g.dx) := rfl

/-- Definition lemma for `pi1`. -/
theorem pi1_def (p : PhysicalParams) : pi1 p = p.β₁ / p.α₁ + p.h₁ / p.κ₁ := rfl

/-- Definition lemma for `pi2`. -/
theorem pi2_def (p : PhysicalParams) : pi2 p = p.β₂ / p.α₂ - p.h₂ / p.κ₂ := rfl

/-- Definition lemma for `eps1`. -/
theorem eps1_def (p : PhysicalParams) (g : GridParams) :
    eps1 p g = 1 / (1 + g.dx * pi1 p) := rfl

/-- Definition lemma for `eps2`. -/
theorem eps2_def (p : PhysicalParams) (g : GridParams) :
    eps2 p g = 1 / (1 - g.dx * pi2 p) := rfl

/-- Definition lemma for `omegaFD`. -/
theorem omegaFD_def (p : PhysicalParams) (g : GridParams) :
    omegaFD p g = p.R / g.dx := rfl

/-- Definition lemma for `z1`. -/
theorem z1_def (p : PhysicalParams) (g : GridParams) :
    z1 p g = 1 - (p.β₁ / p.α₁) * g.dx := rfl

/-- Definition lemma for `z2`. -/
theorem z2_def (p : PhysicalParams) (g : GridParams) :
    z2 p g = 1 + (p.β₂ / p.α₂) * g.dx := rfl

/-- Definition lemma for `lambdaFD`. -/
theorem lambdaFD_def (p : PhysicalParams) (g : GridParams) :
    lambdaFD p g = p.κ₁ * z1 p g + p.κ₂ * z2 p g * (omegaFD p g + 1) := rfl

/-- Definition lemma for `upsilon11`. -/
theorem upsilon11_def (p : PhysicalParams) (g : GridParams) :
    upsilon11 p g = (p.κ₁ + p.κ₂ * omegaFD p g * z2 p g) / lambdaFD p g := rfl

/-- Definition lemma for `upsilon12`. -/
theorem upsilon12_def (p : PhysicalParams) (g : GridParams) :
    upsilon12 p g = p.κ₂ / lambdaFD p g := rfl

/-- Definition lemma for `upsilon21`. -/
theorem upsilon21_def (p : PhysicalParams) (g : GridParams) :
    upsilon21 p g =
      (p.κ₁ * (omegaFD p g + 1) - p.κ₁ * omegaFD p g * z1 p g) / lambdaFD p g := rfl

/-- Definition lemma for `upsilon22`. -/
theorem upsilon22_def (p : PhysicalParams) (g : GridParams) :
    upsilon22 p g = (p.κ₂ * (omegaFD p g + 1)) / lambdaFD p g := rfl

/-! ### Algebraic Elimination Equivalence at Boundaries and Interface -/

/-- Left boundary forward-difference discretization of `\eqref{Cond_Borde}` is equivalent to
`T¹₁ = ε₁ T¹₂` whenever `1 + Δx Π₁ ≠ 0`. -/
theorem fd_left_bc_iff (p : PhysicalParams) (g : GridParams) (T1_1 T1_2 : ℝ)
    (hden : 1 + g.dx * pi1 p ≠ 0) :
    p.κ₁ * ((T1_2 - T1_1) / g.dx) = p.h₁ * T1_1 + p.ρ₁ * p.C₁ * p.β₁ * T1_1 ↔
      T1_1 = eps1 p g * T1_2 := by
  have hdx : g.dx ≠ 0 := ne_of_gt g.hdx
  have hα₁ : p.α₁ ≠ 0 := ne_of_gt p.hα₁
  have hκ₁ : p.κ₁ ≠ 0 := ne_of_gt p.hκ₁
  have hρC : p.ρ₁ * p.C₁ = p.κ₁ / p.α₁ := eq_div_of_mul_eq hα₁ (by linarith [p.hdiff₁])
  have hfactor :
      p.κ₁ * ((T1_2 - T1_1) / g.dx) - (p.h₁ * T1_1 + p.ρ₁ * p.C₁ * p.β₁ * T1_1) =
        (p.κ₁ / g.dx) * (T1_2 - T1_1 * (1 + g.dx * pi1 p)) := by
    rw [hρC, pi1_def]
    field_simp
    ring
  rw [← sub_eq_zero, hfactor, mul_eq_zero, or_iff_right (div_ne_zero hκ₁ hdx), sub_eq_zero,
    eq_comm, eps1_def, one_div_mul_eq_div, eq_div_iff hden]

/-- Right boundary backward-difference discretization of `\eqref{Cond_Borde}` is equivalent to
`T²_{n_L} = ε₂ T²_{n_L - 1}` whenever `1 - Δx Π₂ ≠ 0`. -/
theorem fd_right_bc_iff (p : PhysicalParams) (g : GridParams) (T2_nLm1 T2_nL : ℝ)
    (hden : 1 - g.dx * pi2 p ≠ 0) :
    p.κ₂ * ((T2_nL - T2_nLm1) / g.dx) = -p.h₂ * T2_nL + p.ρ₂ * p.C₂ * p.β₂ * T2_nL ↔
      T2_nL = eps2 p g * T2_nLm1 := by
  have hdx : g.dx ≠ 0 := ne_of_gt g.hdx
  have hα₂ : p.α₂ ≠ 0 := ne_of_gt p.hα₂
  have hκ₂ : p.κ₂ ≠ 0 := ne_of_gt p.hκ₂
  have hρC : p.ρ₂ * p.C₂ = p.κ₂ / p.α₂ := eq_div_of_mul_eq hα₂ (by linarith [p.hdiff₂])
  have hfactor :
      p.κ₂ * ((T2_nL - T2_nLm1) / g.dx) - (-p.h₂ * T2_nL + p.ρ₂ * p.C₂ * p.β₂ * T2_nL) =
        (p.κ₂ / g.dx) * (T2_nL * (1 - g.dx * pi2 p) - T2_nLm1) := by
    rw [hρC, pi2_def]
    field_simp
    ring
  rw [← sub_eq_zero, hfactor, mul_eq_zero, or_iff_right (div_ne_zero hκ₂ hdx), sub_eq_zero,
    eps2_def, one_div_mul_eq_div, eq_div_iff hden]

/-- Discrete interface jump and flux balance (`\eqref{Disct_Interf}` and `\eqref{Cond_Interf}`)
are equivalent to the explicit interface update equations in `\eqref{Discret}` whenever `Λ ≠ 0`. -/
theorem fd_interface_elim_iff (p : PhysicalParams) (g : GridParams)
    (T1_nlm1 T1_nl T2_nl T2_nlp1 : ℝ) (hlam : lambdaFD p g ≠ 0) :
    (T2_nl = T1_nl + p.R * ((T1_nl - T1_nlm1) / g.dx) ∧
      p.κ₂ * ((T2_nlp1 - T2_nl) / g.dx) - p.ρ₂ * p.C₂ * p.β₂ * T2_nl =
        p.κ₁ * ((T1_nl - T1_nlm1) / g.dx) - p.ρ₁ * p.C₁ * p.β₁ * T1_nl) ↔
    (T1_nl = upsilon11 p g * T1_nlm1 + upsilon12 p g * T2_nlp1 ∧
      T2_nl = upsilon21 p g * T1_nlm1 + upsilon22 p g * T2_nlp1) := by
  have hdx : g.dx ≠ 0 := ne_of_gt g.hdx
  have hα₁ : p.α₁ ≠ 0 := ne_of_gt p.hα₁
  have hα₂ : p.α₂ ≠ 0 := ne_of_gt p.hα₂
  have hρC1 : p.ρ₁ * p.C₁ = p.κ₁ / p.α₁ := eq_div_of_mul_eq hα₁ (by linarith [p.hdiff₁])
  have hρC2 : p.ρ₂ * p.C₂ = p.κ₂ / p.α₂ := eq_div_of_mul_eq hα₂ (by linarith [p.hdiff₂])
  constructor
  · rintro ⟨hjump, hflux⟩
    have hT2 : T2_nl = (omegaFD p g + 1) * T1_nl - omegaFD p g * T1_nlm1 := by
      rw [hjump, omegaFD_def]
      field_simp
      ring
    have hsys :
        lambdaFD p g * T1_nl =
          (p.κ₁ + p.κ₂ * omegaFD p g * z2 p g) * T1_nlm1 + p.κ₂ * T2_nlp1 := by
      have hflux' := congr_arg (fun z ↦ z * g.dx) hflux
      rw [hρC1, hρC2, hT2] at hflux'
      rw [lambdaFD_def, z1_def, z2_def, omegaFD_def]
      have hlin :
          (p.κ₂ * ((T2_nlp1 - ((p.R / g.dx + 1) * T1_nl - p.R / g.dx * T1_nlm1)) / g.dx) -
              p.κ₂ / p.α₂ * p.β₂ * ((p.R / g.dx + 1) * T1_nl - p.R / g.dx * T1_nlm1)) * g.dx =
            (p.κ₁ * ((T1_nl - T1_nlm1) / g.dx) - p.κ₁ / p.α₁ * p.β₁ * T1_nl) * g.dx := hflux'
      field_simp at hlin ⊢
      linarith
    have hT1 : T1_nl = upsilon11 p g * T1_nlm1 + upsilon12 p g * T2_nlp1 := by
      rw [upsilon11_def, upsilon12_def]
      apply (mul_right_inj' hlam).mp
      have hd1 : lambdaFD p g *
          ((p.κ₁ + p.κ₂ * omegaFD p g * z2 p g) / lambdaFD p g * T1_nlm1) =
          (p.κ₁ + p.κ₂ * omegaFD p g * z2 p g) * T1_nlm1 := by
        rw [← mul_assoc, mul_div_cancel₀ _ hlam]
      have hd2 : lambdaFD p g * (p.κ₂ / lambdaFD p g * T2_nlp1) = p.κ₂ * T2_nlp1 := by
        rw [← mul_assoc, mul_div_cancel₀ _ hlam]
      rw [hsys, mul_add, hd1, hd2]
    refine ⟨hT1, ?_⟩
    apply (mul_right_inj' hlam).mp
    rw [hT2, hT1, upsilon11_def, upsilon12_def, upsilon21_def, upsilon22_def]
    have hd1 : lambdaFD p g *
        ((p.κ₁ + p.κ₂ * omegaFD p g * z2 p g) / lambdaFD p g * T1_nlm1) =
        (p.κ₁ + p.κ₂ * omegaFD p g * z2 p g) * T1_nlm1 := by
      rw [← mul_assoc, mul_div_cancel₀ _ hlam]
    have hd2 : lambdaFD p g * (p.κ₂ / lambdaFD p g * T2_nlp1) = p.κ₂ * T2_nlp1 := by
      rw [← mul_assoc, mul_div_cancel₀ _ hlam]
    have hd3 : lambdaFD p g *
        ((p.κ₁ * (omegaFD p g + 1) - p.κ₁ * omegaFD p g * z1 p g) / lambdaFD p g * T1_nlm1) =
        (p.κ₁ * (omegaFD p g + 1) - p.κ₁ * omegaFD p g * z1 p g) * T1_nlm1 := by
      rw [← mul_assoc, mul_div_cancel₀ _ hlam]
    have hd4 : lambdaFD p g * (p.κ₂ * (omegaFD p g + 1) / lambdaFD p g * T2_nlp1) =
        p.κ₂ * (omegaFD p g + 1) * T2_nlp1 := by
      rw [← mul_assoc, mul_div_cancel₀ _ hlam]
    have hL :
        lambdaFD p g * ((omegaFD p g + 1) *
          ((p.κ₁ + p.κ₂ * omegaFD p g * z2 p g) / lambdaFD p g * T1_nlm1 +
            p.κ₂ / lambdaFD p g * T2_nlp1) - omegaFD p g * T1_nlm1) =
        (omegaFD p g + 1) * ((p.κ₁ + p.κ₂ * omegaFD p g * z2 p g) * T1_nlm1 +
          p.κ₂ * T2_nlp1) - lambdaFD p g * (omegaFD p g * T1_nlm1) := by
      calc
        _ = (omegaFD p g + 1) * (lambdaFD p g *
              ((p.κ₁ + p.κ₂ * omegaFD p g * z2 p g) / lambdaFD p g * T1_nlm1 +
                p.κ₂ / lambdaFD p g * T2_nlp1)) - lambdaFD p g * (omegaFD p g * T1_nlm1) := by
            ring
        _ = _ := by rw [mul_add, hd1, hd2]
    rw [hL, mul_add (lambdaFD p g), hd3, hd4, lambdaFD_def, omegaFD_def, z1_def, z2_def]
    ring
  · rintro ⟨h1, h2⟩
    constructor
    · apply (mul_right_inj' hlam).mp
      rw [h1, h2, upsilon11_def, upsilon12_def, upsilon21_def, upsilon22_def, omegaFD_def]
      have hd1 : lambdaFD p g *
          ((p.κ₁ + p.κ₂ * (p.R / g.dx) * z2 p g) / lambdaFD p g * T1_nlm1) =
          (p.κ₁ + p.κ₂ * (p.R / g.dx) * z2 p g) * T1_nlm1 := by
        rw [← mul_assoc, mul_div_cancel₀ _ hlam]
      have hd2 : lambdaFD p g * (p.κ₂ / lambdaFD p g * T2_nlp1) = p.κ₂ * T2_nlp1 := by
        rw [← mul_assoc, mul_div_cancel₀ _ hlam]
      have hd3 : lambdaFD p g *
          ((p.κ₁ * (p.R / g.dx + 1) - p.κ₁ * (p.R / g.dx) * z1 p g) / lambdaFD p g * T1_nlm1) =
          (p.κ₁ * (p.R / g.dx + 1) - p.κ₁ * (p.R / g.dx) * z1 p g) * T1_nlm1 := by
        rw [← mul_assoc, mul_div_cancel₀ _ hlam]
      have hd4 : lambdaFD p g * (p.κ₂ * (p.R / g.dx + 1) / lambdaFD p g * T2_nlp1) =
          p.κ₂ * (p.R / g.dx + 1) * T2_nlp1 := by
        rw [← mul_assoc, mul_div_cancel₀ _ hlam]
      have hR :
          lambdaFD p g *
            (((p.κ₁ + p.κ₂ * (p.R / g.dx) * z2 p g) / lambdaFD p g * T1_nlm1 +
              p.κ₂ / lambdaFD p g * T2_nlp1) +
              p.R * (((p.κ₁ + p.κ₂ * (p.R / g.dx) * z2 p g) / lambdaFD p g * T1_nlm1 +
                p.κ₂ / lambdaFD p g * T2_nlp1 - T1_nlm1) / g.dx)) =
          ((p.κ₁ + p.κ₂ * (p.R / g.dx) * z2 p g) * T1_nlm1 + p.κ₂ * T2_nlp1) +
            p.R * (((p.κ₁ + p.κ₂ * (p.R / g.dx) * z2 p g) * T1_nlm1 + p.κ₂ * T2_nlp1 -
              lambdaFD p g * T1_nlm1) / g.dx) := by
        calc
          _ = (lambdaFD p g *
                ((p.κ₁ + p.κ₂ * (p.R / g.dx) * z2 p g) / lambdaFD p g * T1_nlm1 +
                  p.κ₂ / lambdaFD p g * T2_nlp1)) +
              p.R * ((lambdaFD p g *
                ((p.κ₁ + p.κ₂ * (p.R / g.dx) * z2 p g) / lambdaFD p g * T1_nlm1 +
                  p.κ₂ / lambdaFD p g * T2_nlp1) - lambdaFD p g * T1_nlm1) / g.dx) := by
              ring
          _ = _ := by rw [mul_add, hd1, hd2]
      rw [mul_add, hd3, hd4, hR, lambdaFD_def, omegaFD_def, z1_def, z2_def]
      field_simp
      ring
    · apply (mul_right_inj' hlam).mp
      rw [h1, h2, upsilon11_def, upsilon12_def, upsilon21_def, upsilon22_def, hρC1, hρC2]
      have hd1 : lambdaFD p g *
          ((p.κ₁ + p.κ₂ * omegaFD p g * z2 p g) / lambdaFD p g * T1_nlm1) =
          (p.κ₁ + p.κ₂ * omegaFD p g * z2 p g) * T1_nlm1 := by
        rw [← mul_assoc, mul_div_cancel₀ _ hlam]
      have hd2 : lambdaFD p g * (p.κ₂ / lambdaFD p g * T2_nlp1) = p.κ₂ * T2_nlp1 := by
        rw [← mul_assoc, mul_div_cancel₀ _ hlam]
      have hd3 : lambdaFD p g *
          ((p.κ₁ * (omegaFD p g + 1) - p.κ₁ * omegaFD p g * z1 p g) / lambdaFD p g * T1_nlm1) =
          (p.κ₁ * (omegaFD p g + 1) - p.κ₁ * omegaFD p g * z1 p g) * T1_nlm1 := by
        rw [← mul_assoc, mul_div_cancel₀ _ hlam]
      have hd4 : lambdaFD p g * (p.κ₂ * (omegaFD p g + 1) / lambdaFD p g * T2_nlp1) =
          p.κ₂ * (omegaFD p g + 1) * T2_nlp1 := by
        rw [← mul_assoc, mul_div_cancel₀ _ hlam]
      have hL :
          lambdaFD p g *
            (p.κ₂ * ((T2_nlp1 - ((p.κ₁ * (omegaFD p g + 1) - p.κ₁ * omegaFD p g * z1 p g) /
                lambdaFD p g * T1_nlm1 +
                p.κ₂ * (omegaFD p g + 1) / lambdaFD p g * T2_nlp1)) / g.dx) -
              p.κ₂ / p.α₂ * p.β₂ * ((p.κ₁ * (omegaFD p g + 1) - p.κ₁ * omegaFD p g * z1 p g) /
                lambdaFD p g * T1_nlm1 +
                p.κ₂ * (omegaFD p g + 1) / lambdaFD p g * T2_nlp1)) =
          p.κ₂ * ((lambdaFD p g * T2_nlp1 -
              ((p.κ₁ * (omegaFD p g + 1) - p.κ₁ * omegaFD p g * z1 p g) * T1_nlm1 +
              p.κ₂ * (omegaFD p g + 1) * T2_nlp1)) / g.dx) -
            p.κ₂ / p.α₂ * p.β₂ * ((p.κ₁ * (omegaFD p g + 1) - p.κ₁ * omegaFD p g * z1 p g) *
              T1_nlm1 + p.κ₂ * (omegaFD p g + 1) * T2_nlp1) := by
        calc
          _ = p.κ₂ * (((lambdaFD p g * T2_nlp1 - lambdaFD p g *
                ((p.κ₁ * (omegaFD p g + 1) - p.κ₁ * omegaFD p g * z1 p g) /
                  lambdaFD p g * T1_nlm1 +
                  p.κ₂ * (omegaFD p g + 1) / lambdaFD p g * T2_nlp1))) / g.dx) -
              p.κ₂ / p.α₂ * p.β₂ * (lambdaFD p g *
                ((p.κ₁ * (omegaFD p g + 1) - p.κ₁ * omegaFD p g * z1 p g) /
                  lambdaFD p g * T1_nlm1 +
                  p.κ₂ * (omegaFD p g + 1) / lambdaFD p g * T2_nlp1)) := by
              ring
          _ = _ := by rw [mul_add, hd3, hd4]
      have hR :
          lambdaFD p g *
            (p.κ₁ * (((p.κ₁ + p.κ₂ * omegaFD p g * z2 p g) / lambdaFD p g * T1_nlm1 +
                p.κ₂ / lambdaFD p g * T2_nlp1 - T1_nlm1) / g.dx) -
              p.κ₁ / p.α₁ * p.β₁ * ((p.κ₁ + p.κ₂ * omegaFD p g * z2 p g) / lambdaFD p g * T1_nlm1 +
                p.κ₂ / lambdaFD p g * T2_nlp1)) =
          p.κ₁ * ((((p.κ₁ + p.κ₂ * omegaFD p g * z2 p g) * T1_nlm1 +
              p.κ₂ * T2_nlp1) - lambdaFD p g * T1_nlm1) / g.dx) -
            p.κ₁ / p.α₁ * p.β₁ * ((p.κ₁ + p.κ₂ * omegaFD p g * z2 p g) * T1_nlm1 +
              p.κ₂ * T2_nlp1) := by
        calc
          _ = p.κ₁ * (((lambdaFD p g *
                ((p.κ₁ + p.κ₂ * omegaFD p g * z2 p g) / lambdaFD p g * T1_nlm1 +
                  p.κ₂ / lambdaFD p g * T2_nlp1) - lambdaFD p g * T1_nlm1)) / g.dx) -
              p.κ₁ / p.α₁ * p.β₁ * (lambdaFD p g *
                ((p.κ₁ + p.κ₂ * omegaFD p g * z2 p g) / lambdaFD p g * T1_nlm1 +
                  p.κ₂ / lambdaFD p g * T2_nlp1)) := by
              ring
          _ = _ := by rw [mul_add, hd1, hd2]
      rw [hL, hR, lambdaFD_def, omegaFD_def, z1_def, z2_def]
      field_simp
      ring

/-- Positivity of the interface elimination determinant `Λ` when `Δx β₁ < α₁` and `0 ≤ β₂`. -/
theorem lambdaFD_pos (p : PhysicalParams) (g : GridParams) (h1 : g.dx * p.β₁ < p.α₁)
    (h2 : 0 ≤ p.β₂) : 0 < lambdaFD p g := by
  have hz1 : 0 < z1 p g := by
    rw [z1_def, sub_pos]
    calc
      p.β₁ / p.α₁ * g.dx = g.dx * p.β₁ / p.α₁ := by ring
      _ < 1 := (div_lt_one p.hα₁).mpr h1
  have hz2 : 0 < z2 p g := by
    rw [z2_def]
    have hterm : 0 ≤ (p.β₂ / p.α₂) * g.dx :=
      mul_nonneg (div_nonneg h2 (le_of_lt p.hα₂)) (le_of_lt g.hdx)
    linarith
  have hω : 0 < omegaFD p g + 1 := by
    rw [omegaFD_def]
    have hRdx : 0 ≤ p.R / g.dx := div_nonneg p.hR (le_of_lt g.hdx)
    linarith
  rw [lambdaFD_def]
  exact add_pos (mul_pos p.hκ₁ hz1) (mul_pos (mul_pos p.hκ₂ hz2) hω)

/-- Positivity of `Λ` in the zero-advection case `β₁ = 0` and `β₂ = 0`. -/
theorem lambdaFD_pos_of_zero_vel (p : PhysicalParams) (g : GridParams) (hβ₁ : p.β₁ = 0)
    (hβ₂ : p.β₂ = 0) : 0 < lambdaFD p g := by
  apply lambdaFD_pos p g
  · rw [hβ₁, mul_zero]; exact p.hα₁
  · rw [hβ₂]

/-- Partition of unity `υ₁₁ + υ₁₂ = 1` in the pure diffusion-resistance case `β₁ = β₂ = 0`. -/
theorem upsilon1_sum_eq_one (p : PhysicalParams) (g : GridParams) (hβ₁ : p.β₁ = 0)
    (hβ₂ : p.β₂ = 0) : upsilon11 p g + upsilon12 p g = 1 := by
  have hlam : lambdaFD p g ≠ 0 := ne_of_gt (lambdaFD_pos_of_zero_vel p g hβ₁ hβ₂)
  rw [upsilon11_def, upsilon12_def, ← add_div, div_eq_one_iff_eq hlam,
    lambdaFD_def, z1_def, z2_def, hβ₁, hβ₂]
  ring

/-- Partition of unity `υ₂₁ + υ₂₂ = 1` in the pure diffusion-resistance case `β₁ = β₂ = 0`. -/
theorem upsilon2_sum_eq_one (p : PhysicalParams) (g : GridParams) (hβ₁ : p.β₁ = 0)
    (hβ₂ : p.β₂ = 0) : upsilon21 p g + upsilon22 p g = 1 := by
  have hlam : lambdaFD p g ≠ 0 := ne_of_gt (lambdaFD_pos_of_zero_vel p g hβ₁ hβ₂)
  rw [upsilon21_def, upsilon22_def, ← add_div, div_eq_one_iff_eq hlam,
    lambdaFD_def, z1_def, z2_def, hβ₁, hβ₂]
  ring

/-- Nonnegativity of all four interface weights `υ_{mn}` when `0 ≤ β₁`, `Δx β₁ < α₁`,
and `0 ≤ β₂`. -/
theorem upsilon_nonneg (p : PhysicalParams) (g : GridParams) (hβ₁ : 0 ≤ p.β₁)
    (h1 : g.dx * p.β₁ < p.α₁) (hβ₂ : 0 ≤ p.β₂) :
    0 ≤ upsilon11 p g ∧ 0 ≤ upsilon12 p g ∧ 0 ≤ upsilon21 p g ∧ 0 ≤ upsilon22 p g := by
  have hlam : 0 < lambdaFD p g := lambdaFD_pos p g h1 hβ₂
  have hω : 0 ≤ omegaFD p g := div_nonneg p.hR (le_of_lt g.hdx)
  have hz2 : 0 ≤ z2 p g := by
    rw [z2_def]
    linarith [mul_nonneg (div_nonneg hβ₂ (le_of_lt p.hα₂)) (le_of_lt g.hdx)]
  have hz1le : z1 p g ≤ 1 := by
    rw [z1_def]
    linarith [mul_nonneg (div_nonneg hβ₁ (le_of_lt p.hα₁)) (le_of_lt g.hdx)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [upsilon11_def]
    exact div_nonneg (add_nonneg (le_of_lt p.hκ₁)
      (mul_nonneg (mul_nonneg (le_of_lt p.hκ₂) hω) hz2)) (le_of_lt hlam)
  · rw [upsilon12_def]
    exact div_nonneg (le_of_lt p.hκ₂) (le_of_lt hlam)
  · rw [upsilon21_def]
    have hnum : p.κ₁ * (omegaFD p g + 1) - p.κ₁ * omegaFD p g * z1 p g =
        p.κ₁ + p.κ₁ * omegaFD p g * (1 - z1 p g) := by ring
    rw [hnum]
    exact div_nonneg (add_nonneg (le_of_lt p.hκ₁)
      (mul_nonneg (mul_nonneg (le_of_lt p.hκ₁) hω) (by linarith))) (le_of_lt hlam)
  · rw [upsilon22_def]
    exact div_nonneg (mul_nonneg (le_of_lt p.hκ₂) (by linarith)) (le_of_lt hlam)

/-! ### Explicit Finite-Difference Solver (`\eqref{Discret}`) -/

private noncomputable def fdInterior1 (p : PhysicalParams) (g : GridParams) (prev1 : ℕ → ℝ)
    (s₁ : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  zeta11 p g * prev1 (i + 1) + zeta12 p g * prev1 i + zeta13 p g * prev1 (i - 1) +
    s₁ i j * g.dt

private noncomputable def fdInterior2 (p : PhysicalParams) (g : GridParams) (prev2 : ℕ → ℝ)
    (s₂ : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  zeta21 p g * prev2 (i + 1) + zeta22 p g * prev2 i + zeta23 p g * prev2 (i - 1) +
    s₂ i j * g.dt

private noncomputable def fdSolvePair (p : PhysicalParams) (g : GridParams)
    (T₁₀ T₂₀ : ℕ → ℝ) (s₁ s₂ : ℕ → ℕ → ℝ) : ℕ → (ℕ → ℝ) × (ℕ → ℝ)
  | 0 => (fun _ ↦ 0, fun _ ↦ 0)
  | 1 => (T₁₀, T₂₀)
  | k + 2 =>
    let prev := fdSolvePair p g T₁₀ T₂₀ s₁ s₂ (k + 1)
    let int1 := fun i ↦ fdInterior1 p g prev.1 s₁ i (k + 1)
    let int2 := fun i ↦ fdInterior2 p g prev.2 s₂ i (k + 1)
    let next1 : ℕ → ℝ := fun i ↦
      if i = 1 then eps1 p g * int1 2
      else if 2 ≤ i ∧ i < g.nl then int1 i
      else if i = g.nl then upsilon11 p g * int1 (g.nl - 1) + upsilon12 p g * int2 (g.nl + 1)
      else 0
    let next2 : ℕ → ℝ := fun i ↦
      if i = g.nl then upsilon21 p g * int1 (g.nl - 1) + upsilon22 p g * int2 (g.nl + 1)
      else if g.nl < i ∧ i < g.nL then int2 i
      else if i = g.nL then eps2 p g * int2 (g.nL - 1)
      else 0
    (next1, next2)

/-- Layer-1 numerical temperature field `T¹_{i,j}` produced by the explicit finite-difference
scheme `\eqref{Discret}` (`j = 1` initial condition, `j ≥ 2` time-stepped states). -/
noncomputable def fdSolve1 (p : PhysicalParams) (g : GridParams) (T₁₀ T₂₀ : ℕ → ℝ)
    (s₁ s₂ : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  (fdSolvePair p g T₁₀ T₂₀ s₁ s₂ j).1 i

/-- Layer-2 numerical temperature field `T²_{i,j}` produced by the explicit finite-difference
scheme `\eqref{Discret}` (`j = 1` initial condition, `j ≥ 2` time-stepped states). -/
noncomputable def fdSolve2 (p : PhysicalParams) (g : GridParams) (T₁₀ T₂₀ : ℕ → ℝ)
    (s₁ s₂ : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  (fdSolvePair p g T₁₀ T₂₀ s₁ s₂ j).2 i

/-- Initial-time value of `fdSolve1` at `j = 1`. -/
@[simp]
theorem fdSolve1_init (p : PhysicalParams) (g : GridParams) (T₁₀ T₂₀ : ℕ → ℝ)
    (s₁ s₂ : ℕ → ℕ → ℝ) (i : ℕ) :
    fdSolve1 p g T₁₀ T₂₀ s₁ s₂ i 1 = T₁₀ i := by
  simp [fdSolve1, fdSolvePair]

/-- Initial-time value of `fdSolve2` at `j = 1`. -/
@[simp]
theorem fdSolve2_init (p : PhysicalParams) (g : GridParams) (T₁₀ T₂₀ : ℕ → ℝ)
    (s₁ s₂ : ℕ → ℕ → ℝ) (i : ℕ) :
    fdSolve2 p g T₁₀ T₂₀ s₁ s₂ i 1 = T₂₀ i := by
  simp [fdSolve2, fdSolvePair]

/-- Interior update equation of `fdSolve1` for `2 ≤ i ≤ n_l - 1` and `j ≥ 1`. -/
theorem fdSolve1_interior (p : PhysicalParams) (g : GridParams) (T₁₀ T₂₀ : ℕ → ℝ)
    (s₁ s₂ : ℕ → ℕ → ℝ) {i j : ℕ} (hi1 : 2 ≤ i) (hi2 : i ≤ g.nl - 1) (hj : 1 ≤ j) :
    fdSolve1 p g T₁₀ T₂₀ s₁ s₂ i (j + 1) =
      zeta11 p g * fdSolve1 p g T₁₀ T₂₀ s₁ s₂ (i + 1) j +
      zeta12 p g * fdSolve1 p g T₁₀ T₂₀ s₁ s₂ i j +
      zeta13 p g * fdSolve1 p g T₁₀ T₂₀ s₁ s₂ (i - 1) j +
      s₁ i j * g.dt := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have hnl := g.hnl
  simp only [fdSolve1, fdSolvePair, fdInterior1]
  split_ifs with h1 h2 h3
  · omega
  · rfl
  · omega
  · omega

/-- Interior update equation of `fdSolve2` for `n_l + 1 ≤ i ≤ n_L - 1` and `j ≥ 1`. -/
theorem fdSolve2_interior (p : PhysicalParams) (g : GridParams) (T₁₀ T₂₀ : ℕ → ℝ)
    (s₁ s₂ : ℕ → ℕ → ℝ) {i j : ℕ} (hi1 : g.nl + 1 ≤ i) (hi2 : i ≤ g.nL - 1) (hj : 1 ≤ j) :
    fdSolve2 p g T₁₀ T₂₀ s₁ s₂ i (j + 1) =
      zeta21 p g * fdSolve2 p g T₁₀ T₂₀ s₁ s₂ (i + 1) j +
      zeta22 p g * fdSolve2 p g T₁₀ T₂₀ s₁ s₂ i j +
      zeta23 p g * fdSolve2 p g T₁₀ T₂₀ s₁ s₂ (i - 1) j +
      s₂ i j * g.dt := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have hnL := g.hnL
  simp only [fdSolve2, fdSolvePair, fdInterior2]
  split_ifs with h1 h2 h3
  · omega
  · rfl
  · omega
  · omega

/-- Left boundary update equation of `fdSolve1` at `i = 1` for `j ≥ 2` when layer 1 has an
interior node (`3 ≤ n_l`). -/
theorem fdSolve1_left (p : PhysicalParams) (g : GridParams) (T₁₀ T₂₀ : ℕ → ℝ)
    (s₁ s₂ : ℕ → ℕ → ℝ) {j : ℕ} (hnl : 3 ≤ g.nl) (hj : 2 ≤ j) :
    fdSolve1 p g T₁₀ T₂₀ s₁ s₂ 1 j = eps1 p g * fdSolve1 p g T₁₀ T₂₀ s₁ s₂ 2 j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have h2 : fdSolve1 p g T₁₀ T₂₀ s₁ s₂ 2 (k + 1 + 1) =
      fdInterior1 p g (fdSolvePair p g T₁₀ T₂₀ s₁ s₂ (k + 1)).1 s₁ 2 (k + 1) :=
    fdSolve1_interior p g T₁₀ T₂₀ s₁ s₂ (by omega) (by omega) (by omega)
  rw [h2]
  simp only [fdSolve1, fdSolvePair]
  rfl

/-- Right boundary update equation of `fdSolve2` at `i = n_L` for `j ≥ 2` when layer 2 has an
interior node (`n_l + 1 < n_L`). -/
theorem fdSolve2_right (p : PhysicalParams) (g : GridParams) (T₁₀ T₂₀ : ℕ → ℝ)
    (s₁ s₂ : ℕ → ℕ → ℝ) {j : ℕ} (hnL : g.nl + 1 < g.nL) (hj : 2 ≤ j) :
    fdSolve2 p g T₁₀ T₂₀ s₁ s₂ g.nL j =
      eps2 p g * fdSolve2 p g T₁₀ T₂₀ s₁ s₂ (g.nL - 1) j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have hm1 : fdSolve2 p g T₁₀ T₂₀ s₁ s₂ (g.nL - 1) (k + 1 + 1) =
      fdInterior2 p g (fdSolvePair p g T₁₀ T₂₀ s₁ s₂ (k + 1)).2 s₂ (g.nL - 1) (k + 1) :=
    fdSolve2_interior p g T₁₀ T₂₀ s₁ s₂ (by omega) (by omega) (by omega)
  rw [hm1]
  have := g.hnL
  simp only [fdSolve2, fdSolvePair]
  split_ifs with h1 h2
  · omega
  · omega
  · rfl

/-- Interface layer-1 update equation of `fdSolve1` at `i = n_l` for `j ≥ 2` when both layers have
interior nodes (`3 ≤ n_l` and `n_l + 1 < n_L`). -/
theorem fdSolve1_interface (p : PhysicalParams) (g : GridParams) (T₁₀ T₂₀ : ℕ → ℝ)
    (s₁ s₂ : ℕ → ℕ → ℝ) {j : ℕ} (hnl : 3 ≤ g.nl) (hnL : g.nl + 1 < g.nL) (hj : 2 ≤ j) :
    fdSolve1 p g T₁₀ T₂₀ s₁ s₂ g.nl j =
      upsilon11 p g * fdSolve1 p g T₁₀ T₂₀ s₁ s₂ (g.nl - 1) j +
      upsilon12 p g * fdSolve2 p g T₁₀ T₂₀ s₁ s₂ (g.nl + 1) j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have hl : fdSolve1 p g T₁₀ T₂₀ s₁ s₂ (g.nl - 1) (k + 1 + 1) =
      fdInterior1 p g (fdSolvePair p g T₁₀ T₂₀ s₁ s₂ (k + 1)).1 s₁ (g.nl - 1) (k + 1) :=
    fdSolve1_interior p g T₁₀ T₂₀ s₁ s₂ (by omega) (by omega) (by omega)
  have hr : fdSolve2 p g T₁₀ T₂₀ s₁ s₂ (g.nl + 1) (k + 1 + 1) =
      fdInterior2 p g (fdSolvePair p g T₁₀ T₂₀ s₁ s₂ (k + 1)).2 s₂ (g.nl + 1) (k + 1) :=
    fdSolve2_interior p g T₁₀ T₂₀ s₁ s₂ (by omega) (by omega) (by omega)
  rw [hl, hr]
  simp only [fdSolve1, fdSolvePair]
  split_ifs with h1 h2
  · omega
  · omega
  · rfl

/-- Interface layer-2 update equation of `fdSolve2` at `i = n_l` for `j ≥ 2` when both layers have
interior nodes (`3 ≤ n_l` and `n_l + 1 < n_L`). -/
theorem fdSolve2_interface (p : PhysicalParams) (g : GridParams) (T₁₀ T₂₀ : ℕ → ℝ)
    (s₁ s₂ : ℕ → ℕ → ℝ) {j : ℕ} (hnl : 3 ≤ g.nl) (hnL : g.nl + 1 < g.nL) (hj : 2 ≤ j) :
    fdSolve2 p g T₁₀ T₂₀ s₁ s₂ g.nl j =
      upsilon21 p g * fdSolve1 p g T₁₀ T₂₀ s₁ s₂ (g.nl - 1) j +
      upsilon22 p g * fdSolve2 p g T₁₀ T₂₀ s₁ s₂ (g.nl + 1) j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have hl : fdSolve1 p g T₁₀ T₂₀ s₁ s₂ (g.nl - 1) (k + 1 + 1) =
      fdInterior1 p g (fdSolvePair p g T₁₀ T₂₀ s₁ s₂ (k + 1)).1 s₁ (g.nl - 1) (k + 1) :=
    fdSolve1_interior p g T₁₀ T₂₀ s₁ s₂ (by omega) (by omega) (by omega)
  have hr : fdSolve2 p g T₁₀ T₂₀ s₁ s₂ (g.nl + 1) (k + 1 + 1) =
      fdInterior2 p g (fdSolvePair p g T₁₀ T₂₀ s₁ s₂ (k + 1)).2 s₂ (g.nl + 1) (k + 1) :=
    fdSolve2_interior p g T₁₀ T₂₀ s₁ s₂ (by omega) (by omega) (by omega)
  rw [hl, hr]
  simp only [fdSolve2, fdSolvePair]
  rfl

/-- **Section 7 Discrete System Satisfaction (`\eqref{Discret}`)**:
When each layer has at least one interior grid node (`3 ≤ n_l` and `n_l + 1 < n_L`),
`(fdSolve1, fdSolve2)` satisfies all eight equations of `\eqref{Discret}`. -/
theorem fdSolve_satisfies_discret (p : PhysicalParams) (g : GridParams)
    (T₁₀ T₂₀ : ℕ → ℝ) (s₁ s₂ : ℕ → ℕ → ℝ) (hnl : 3 ≤ g.nl) (hnL : g.nl + 1 < g.nL) :
    (∀ j, 1 ≤ j → ∀ i, 2 ≤ i → i ≤ g.nl - 1 →
      fdSolve1 p g T₁₀ T₂₀ s₁ s₂ i (j + 1) =
        zeta11 p g * fdSolve1 p g T₁₀ T₂₀ s₁ s₂ (i + 1) j +
        zeta12 p g * fdSolve1 p g T₁₀ T₂₀ s₁ s₂ i j +
        zeta13 p g * fdSolve1 p g T₁₀ T₂₀ s₁ s₂ (i - 1) j + s₁ i j * g.dt) ∧
    (∀ j, 1 ≤ j → ∀ i, g.nl + 1 ≤ i → i ≤ g.nL - 1 →
      fdSolve2 p g T₁₀ T₂₀ s₁ s₂ i (j + 1) =
        zeta21 p g * fdSolve2 p g T₁₀ T₂₀ s₁ s₂ (i + 1) j +
        zeta22 p g * fdSolve2 p g T₁₀ T₂₀ s₁ s₂ i j +
        zeta23 p g * fdSolve2 p g T₁₀ T₂₀ s₁ s₂ (i - 1) j + s₂ i j * g.dt) ∧
    (∀ i, 1 ≤ i → i ≤ g.nl → fdSolve1 p g T₁₀ T₂₀ s₁ s₂ i 1 = T₁₀ i) ∧
    (∀ i, g.nl ≤ i → i ≤ g.nL → fdSolve2 p g T₁₀ T₂₀ s₁ s₂ i 1 = T₂₀ i) ∧
    (∀ j, 2 ≤ j →
      fdSolve1 p g T₁₀ T₂₀ s₁ s₂ 1 j = eps1 p g * fdSolve1 p g T₁₀ T₂₀ s₁ s₂ 2 j) ∧
    (∀ j, 2 ≤ j →
      fdSolve2 p g T₁₀ T₂₀ s₁ s₂ g.nL j = eps2 p g * fdSolve2 p g T₁₀ T₂₀ s₁ s₂ (g.nL - 1) j) ∧
    (∀ j, 2 ≤ j →
      fdSolve1 p g T₁₀ T₂₀ s₁ s₂ g.nl j =
        upsilon11 p g * fdSolve1 p g T₁₀ T₂₀ s₁ s₂ (g.nl - 1) j +
        upsilon12 p g * fdSolve2 p g T₁₀ T₂₀ s₁ s₂ (g.nl + 1) j) ∧
    (∀ j, 2 ≤ j →
      fdSolve2 p g T₁₀ T₂₀ s₁ s₂ g.nl j =
        upsilon21 p g * fdSolve1 p g T₁₀ T₂₀ s₁ s₂ (g.nl - 1) j +
        upsilon22 p g * fdSolve2 p g T₁₀ T₂₀ s₁ s₂ (g.nl + 1) j) :=
  ⟨fun _ hj _ hi1 hi2 ↦ fdSolve1_interior p g T₁₀ T₂₀ s₁ s₂ hi1 hi2 hj,
   fun _ hj _ hi1 hi2 ↦ fdSolve2_interior p g T₁₀ T₂₀ s₁ s₂ hi1 hi2 hj,
   fun i _ _ ↦ fdSolve1_init p g T₁₀ T₂₀ s₁ s₂ i,
   fun i _ _ ↦ fdSolve2_init p g T₁₀ T₂₀ s₁ s₂ i,
   fun _ hj ↦ fdSolve1_left p g T₁₀ T₂₀ s₁ s₂ hnl hj,
   fun _ hj ↦ fdSolve2_right p g T₁₀ T₂₀ s₁ s₂ hnL hj,
   fun _ hj ↦ fdSolve1_interface p g T₁₀ T₂₀ s₁ s₂ hnl hnL hj,
   fun _ hj ↦ fdSolve2_interface p g T₁₀ T₂₀ s₁ s₂ hnl hnL hj⟩

/-- Equivalence corollary: at every time level `j ≥ 2`, `(fdSolve1, fdSolve2)` satisfies the
original discrete Robin boundary conditions and discrete interface jump/flux equations. -/
theorem fdSolve_satisfies_discret_bcs (p : PhysicalParams) (g : GridParams)
    (T₁₀ T₂₀ : ℕ → ℝ) (s₁ s₂ : ℕ → ℕ → ℝ) (hnl : 3 ≤ g.nl) (hnL : g.nl + 1 < g.nL)
    (h1 : 1 + g.dx * pi1 p ≠ 0) (h2 : 1 - g.dx * pi2 p ≠ 0) (hlam : lambdaFD p g ≠ 0)
    {j : ℕ} (hj : 2 ≤ j) :
    p.κ₁ * ((fdSolve1 p g T₁₀ T₂₀ s₁ s₂ 2 j - fdSolve1 p g T₁₀ T₂₀ s₁ s₂ 1 j) / g.dx) =
      p.h₁ * fdSolve1 p g T₁₀ T₂₀ s₁ s₂ 1 j +
        p.ρ₁ * p.C₁ * p.β₁ * fdSolve1 p g T₁₀ T₂₀ s₁ s₂ 1 j ∧
    p.κ₂ * ((fdSolve2 p g T₁₀ T₂₀ s₁ s₂ g.nL j -
        fdSolve2 p g T₁₀ T₂₀ s₁ s₂ (g.nL - 1) j) / g.dx) =
      -p.h₂ * fdSolve2 p g T₁₀ T₂₀ s₁ s₂ g.nL j +
        p.ρ₂ * p.C₂ * p.β₂ * fdSolve2 p g T₁₀ T₂₀ s₁ s₂ g.nL j ∧
    fdSolve2 p g T₁₀ T₂₀ s₁ s₂ g.nl j =
      fdSolve1 p g T₁₀ T₂₀ s₁ s₂ g.nl j +
        p.R * ((fdSolve1 p g T₁₀ T₂₀ s₁ s₂ g.nl j -
          fdSolve1 p g T₁₀ T₂₀ s₁ s₂ (g.nl - 1) j) / g.dx) ∧
    p.κ₂ * ((fdSolve2 p g T₁₀ T₂₀ s₁ s₂ (g.nl + 1) j -
        fdSolve2 p g T₁₀ T₂₀ s₁ s₂ g.nl j) / g.dx) -
      p.ρ₂ * p.C₂ * p.β₂ * fdSolve2 p g T₁₀ T₂₀ s₁ s₂ g.nl j =
        p.κ₁ * ((fdSolve1 p g T₁₀ T₂₀ s₁ s₂ g.nl j -
          fdSolve1 p g T₁₀ T₂₀ s₁ s₂ (g.nl - 1) j) / g.dx) -
          p.ρ₁ * p.C₁ * p.β₁ * fdSolve1 p g T₁₀ T₂₀ s₁ s₂ g.nl j := by
  have hl := (fd_left_bc_iff p g _ _ h1).mpr (fdSolve1_left p g T₁₀ T₂₀ s₁ s₂ hnl hj)
  have hr := (fd_right_bc_iff p g _ _ h2).mpr (fdSolve2_right p g T₁₀ T₂₀ s₁ s₂ hnL hj)
  have hi := (fd_interface_elim_iff p g _ _ _ _ hlam).mpr
    ⟨fdSolve1_interface p g T₁₀ T₂₀ s₁ s₂ hnl hnL hj,
     fdSolve2_interface p g T₁₀ T₂₀ s₁ s₂ hnl hnL hj⟩
  exact ⟨hl, hr, hi.1, hi.2⟩

/-! ### CFL Stencil Positivity, Discrete Maximum Principle & `\eqref{cond_est}` Erratum -/

/-- Sum of the interior stencil weights in each layer equals `1 + νₘ Δt`. -/
theorem zeta_sum_eq (p : PhysicalParams) (g : GridParams) :
    zeta11 p g + zeta12 p g + zeta13 p g = 1 + p.ν₁ * g.dt ∧
      zeta21 p g + zeta22 p g + zeta23 p g = 1 + p.ν₂ * g.dt := by
  rw [zeta11_def, zeta12_def, zeta13_def, zeta21_def, zeta22_def, zeta23_def]
  constructor <;> ring

/-- Layer-1 stencil nonnegativity under the true positivity/CFL conditions
`|β₁| Δt / (2 Δx) ≤ α₁ Δt / Δx²` and `2 α₁ Δt / Δx² - ν₁ Δt ≤ 1`. -/
theorem zeta1_nonneg_of_cfl (p : PhysicalParams) (g : GridParams)
    (hadv : |p.β₁| * g.dt / (2 * g.dx) ≤ p.α₁ * g.dt / g.dx ^ 2)
    (hdiff : 2 * p.α₁ * g.dt / g.dx ^ 2 - p.ν₁ * g.dt ≤ 1) :
    0 ≤ zeta11 p g ∧ 0 ≤ zeta12 p g ∧ 0 ≤ zeta13 p g := by
  have hfac : 0 ≤ g.dt / (2 * g.dx) :=
    div_nonneg (le_of_lt g.hdt) (mul_nonneg (by norm_num) (le_of_lt g.hdx))
  have hpos : p.β₁ * g.dt / (2 * g.dx) ≤ |p.β₁| * g.dt / (2 * g.dx) := by
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (le_abs_self p.β₁) hfac
  have hneg : -(p.β₁ * g.dt / (2 * g.dx)) ≤ |p.β₁| * g.dt / (2 * g.dx) := by
    rw [mul_div_assoc, mul_div_assoc, ← neg_mul]
    exact mul_le_mul_of_nonneg_right (neg_le_abs p.β₁) hfac
  refine ⟨?_, ?_, ?_⟩
  · rw [zeta11_def]; linarith
  · rw [zeta12_def, ← mul_div_assoc, ← mul_assoc]; linarith
  · rw [zeta13_def]; linarith

/-- Layer-2 stencil nonnegativity under the true positivity/CFL conditions
`|β₂| Δt / (2 Δx) ≤ α₂ Δt / Δx²` and `2 α₂ Δt / Δx² - ν₂ Δt ≤ 1`. -/
theorem zeta2_nonneg_of_cfl (p : PhysicalParams) (g : GridParams)
    (hadv : |p.β₂| * g.dt / (2 * g.dx) ≤ p.α₂ * g.dt / g.dx ^ 2)
    (hdiff : 2 * p.α₂ * g.dt / g.dx ^ 2 - p.ν₂ * g.dt ≤ 1) :
    0 ≤ zeta21 p g ∧ 0 ≤ zeta22 p g ∧ 0 ≤ zeta23 p g := by
  have hfac : 0 ≤ g.dt / (2 * g.dx) :=
    div_nonneg (le_of_lt g.hdt) (mul_nonneg (by norm_num) (le_of_lt g.hdx))
  have hpos : p.β₂ * g.dt / (2 * g.dx) ≤ |p.β₂| * g.dt / (2 * g.dx) := by
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (le_abs_self p.β₂) hfac
  have hneg : -(p.β₂ * g.dt / (2 * g.dx)) ≤ |p.β₂| * g.dt / (2 * g.dx) := by
    rw [mul_div_assoc, mul_div_assoc, ← neg_mul]
    exact mul_le_mul_of_nonneg_right (neg_le_abs p.β₂) hfac
  refine ⟨?_, ?_, ?_⟩
  · rw [zeta21_def]; linarith
  · rw [zeta22_def, ← mul_div_assoc, ← mul_assoc]; linarith
  · rw [zeta23_def]; linarith

/-- **Layer-1 Discrete Interior Maximum Principle**:
When the layer-1 stencil weights are nonnegative, `ν₁ ≤ 0`, and the source vanishes at `(i, j)`,
`|T¹_{i, j+1}|` is bounded by `max(|T¹_{i+1, j}|, |T¹_{i, j}|, |T¹_{i-1, j}|)`. -/
theorem fd_interior_max_principle (p : PhysicalParams) (g : GridParams)
    (T₁₀ T₂₀ : ℕ → ℝ) (s₁ s₂ : ℕ → ℕ → ℝ) {i j : ℕ}
    (hz1 : 0 ≤ zeta11 p g) (hz2 : 0 ≤ zeta12 p g) (hz3 : 0 ≤ zeta13 p g)
    (hnu : p.ν₁ ≤ 0) (hs : s₁ i j = 0)
    (hi1 : 2 ≤ i) (hi2 : i ≤ g.nl - 1) (hj : 1 ≤ j) :
    |fdSolve1 p g T₁₀ T₂₀ s₁ s₂ i (j + 1)| ≤
      max |fdSolve1 p g T₁₀ T₂₀ s₁ s₂ (i + 1) j|
        (max |fdSolve1 p g T₁₀ T₂₀ s₁ s₂ i j|
          |fdSolve1 p g T₁₀ T₂₀ s₁ s₂ (i - 1) j|) := by
  let M := max |fdSolve1 p g T₁₀ T₂₀ s₁ s₂ (i + 1) j|
    (max |fdSolve1 p g T₁₀ T₂₀ s₁ s₂ i j| |fdSolve1 p g T₁₀ T₂₀ s₁ s₂ (i - 1) j|)
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (le_max_left _ _)
  have hMp : |fdSolve1 p g T₁₀ T₂₀ s₁ s₂ (i + 1) j| ≤ M := le_max_left _ _
  have hM0' : |fdSolve1 p g T₁₀ T₂₀ s₁ s₂ i j| ≤ M :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hMm : |fdSolve1 p g T₁₀ T₂₀ s₁ s₂ (i - 1) j| ≤ M :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hstep := fdSolve1_interior p g T₁₀ T₂₀ s₁ s₂ hi1 hi2 hj
  rw [hs, zero_mul, add_zero] at hstep
  have htri : |fdSolve1 p g T₁₀ T₂₀ s₁ s₂ i (j + 1)| ≤
      zeta11 p g * |fdSolve1 p g T₁₀ T₂₀ s₁ s₂ (i + 1) j| +
      zeta12 p g * |fdSolve1 p g T₁₀ T₂₀ s₁ s₂ i j| +
      zeta13 p g * |fdSolve1 p g T₁₀ T₂₀ s₁ s₂ (i - 1) j| := by
    rw [hstep]
    calc
      |zeta11 p g * fdSolve1 p g T₁₀ T₂₀ s₁ s₂ (i + 1) j +
          zeta12 p g * fdSolve1 p g T₁₀ T₂₀ s₁ s₂ i j +
          zeta13 p g * fdSolve1 p g T₁₀ T₂₀ s₁ s₂ (i - 1) j|
      _ ≤ |zeta11 p g * fdSolve1 p g T₁₀ T₂₀ s₁ s₂ (i + 1) j +
            zeta12 p g * fdSolve1 p g T₁₀ T₂₀ s₁ s₂ i j| +
          |zeta13 p g * fdSolve1 p g T₁₀ T₂₀ s₁ s₂ (i - 1) j| := abs_add_le _ _
      _ ≤ (|zeta11 p g * fdSolve1 p g T₁₀ T₂₀ s₁ s₂ (i + 1) j| +
            |zeta12 p g * fdSolve1 p g T₁₀ T₂₀ s₁ s₂ i j|) +
          |zeta13 p g * fdSolve1 p g T₁₀ T₂₀ s₁ s₂ (i - 1) j| :=
          add_le_add_left (abs_add_le _ _) _
      _ = zeta11 p g * |fdSolve1 p g T₁₀ T₂₀ s₁ s₂ (i + 1) j| +
          zeta12 p g * |fdSolve1 p g T₁₀ T₂₀ s₁ s₂ i j| +
          zeta13 p g * |fdSolve1 p g T₁₀ T₂₀ s₁ s₂ (i - 1) j| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hz1, abs_of_nonneg hz2,
            abs_of_nonneg hz3]
  have hbound :
      zeta11 p g * |fdSolve1 p g T₁₀ T₂₀ s₁ s₂ (i + 1) j| +
      zeta12 p g * |fdSolve1 p g T₁₀ T₂₀ s₁ s₂ i j| +
      zeta13 p g * |fdSolve1 p g T₁₀ T₂₀ s₁ s₂ (i - 1) j| ≤
        (zeta11 p g + zeta12 p g + zeta13 p g) * M := by
    have h1 := mul_le_mul_of_nonneg_left hMp hz1
    have h2 := mul_le_mul_of_nonneg_left hM0' hz2
    have h3 := mul_le_mul_of_nonneg_left hMm hz3
    linarith
  have hsum : zeta11 p g + zeta12 p g + zeta13 p g ≤ 1 := by
    rw [(zeta_sum_eq p g).1]
    have hνdt : p.ν₁ * g.dt ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hnu (le_of_lt g.hdt)
    linarith
  exact le_trans htri (le_trans hbound (by nlinarith))

/-- **Layer-2 Discrete Interior Maximum Principle**:
When the layer-2 stencil weights are nonnegative, `ν₂ ≤ 0`, and the source vanishes at `(i, j)`,
`|T²_{i, j+1}|` is bounded by `max(|T²_{i+1, j}|, |T²_{i, j}|, |T²_{i-1, j}|)`. -/
theorem fd_interior2_max_principle (p : PhysicalParams) (g : GridParams)
    (T₁₀ T₂₀ : ℕ → ℝ) (s₁ s₂ : ℕ → ℕ → ℝ) {i j : ℕ}
    (hz1 : 0 ≤ zeta21 p g) (hz2 : 0 ≤ zeta22 p g) (hz3 : 0 ≤ zeta23 p g)
    (hnu : p.ν₂ ≤ 0) (hs : s₂ i j = 0)
    (hi1 : g.nl + 1 ≤ i) (hi2 : i ≤ g.nL - 1) (hj : 1 ≤ j) :
    |fdSolve2 p g T₁₀ T₂₀ s₁ s₂ i (j + 1)| ≤
      max |fdSolve2 p g T₁₀ T₂₀ s₁ s₂ (i + 1) j|
        (max |fdSolve2 p g T₁₀ T₂₀ s₁ s₂ i j|
          |fdSolve2 p g T₁₀ T₂₀ s₁ s₂ (i - 1) j|) := by
  let M := max |fdSolve2 p g T₁₀ T₂₀ s₁ s₂ (i + 1) j|
    (max |fdSolve2 p g T₁₀ T₂₀ s₁ s₂ i j| |fdSolve2 p g T₁₀ T₂₀ s₁ s₂ (i - 1) j|)
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (le_max_left _ _)
  have hMp : |fdSolve2 p g T₁₀ T₂₀ s₁ s₂ (i + 1) j| ≤ M := le_max_left _ _
  have hM0' : |fdSolve2 p g T₁₀ T₂₀ s₁ s₂ i j| ≤ M :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hMm : |fdSolve2 p g T₁₀ T₂₀ s₁ s₂ (i - 1) j| ≤ M :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hstep := fdSolve2_interior p g T₁₀ T₂₀ s₁ s₂ hi1 hi2 hj
  rw [hs, zero_mul, add_zero] at hstep
  have htri : |fdSolve2 p g T₁₀ T₂₀ s₁ s₂ i (j + 1)| ≤
      zeta21 p g * |fdSolve2 p g T₁₀ T₂₀ s₁ s₂ (i + 1) j| +
      zeta22 p g * |fdSolve2 p g T₁₀ T₂₀ s₁ s₂ i j| +
      zeta23 p g * |fdSolve2 p g T₁₀ T₂₀ s₁ s₂ (i - 1) j| := by
    rw [hstep]
    calc
      |zeta21 p g * fdSolve2 p g T₁₀ T₂₀ s₁ s₂ (i + 1) j +
          zeta22 p g * fdSolve2 p g T₁₀ T₂₀ s₁ s₂ i j +
          zeta23 p g * fdSolve2 p g T₁₀ T₂₀ s₁ s₂ (i - 1) j|
      _ ≤ |zeta21 p g * fdSolve2 p g T₁₀ T₂₀ s₁ s₂ (i + 1) j +
            zeta22 p g * fdSolve2 p g T₁₀ T₂₀ s₁ s₂ i j| +
          |zeta23 p g * fdSolve2 p g T₁₀ T₂₀ s₁ s₂ (i - 1) j| := abs_add_le _ _
      _ ≤ (|zeta21 p g * fdSolve2 p g T₁₀ T₂₀ s₁ s₂ (i + 1) j| +
            |zeta22 p g * fdSolve2 p g T₁₀ T₂₀ s₁ s₂ i j|) +
          |zeta23 p g * fdSolve2 p g T₁₀ T₂₀ s₁ s₂ (i - 1) j| :=
          add_le_add_left (abs_add_le _ _) _
      _ = zeta21 p g * |fdSolve2 p g T₁₀ T₂₀ s₁ s₂ (i + 1) j| +
          zeta22 p g * |fdSolve2 p g T₁₀ T₂₀ s₁ s₂ i j| +
          zeta23 p g * |fdSolve2 p g T₁₀ T₂₀ s₁ s₂ (i - 1) j| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hz1, abs_of_nonneg hz2,
            abs_of_nonneg hz3]
  have hbound :
      zeta21 p g * |fdSolve2 p g T₁₀ T₂₀ s₁ s₂ (i + 1) j| +
      zeta22 p g * |fdSolve2 p g T₁₀ T₂₀ s₁ s₂ i j| +
      zeta23 p g * |fdSolve2 p g T₁₀ T₂₀ s₁ s₂ (i - 1) j| ≤
        (zeta21 p g + zeta22 p g + zeta23 p g) * M := by
    have h1 := mul_le_mul_of_nonneg_left hMp hz1
    have h2 := mul_le_mul_of_nonneg_left hM0' hz2
    have h3 := mul_le_mul_of_nonneg_left hMm hz3
    linarith
  have hsum : zeta21 p g + zeta22 p g + zeta23 p g ≤ 1 := by
    rw [(zeta_sum_eq p g).2]
    have hνdt : p.ν₂ * g.dt ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hnu (le_of_lt g.hdt)
    linarith
  exact le_trans htri (le_trans hbound (by nlinarith))

/-- **Source Discrepancy Counterexample (`\eqref{cond_est}`)**:
With `α₁ = 1`, `β₁ = 3`, `Δx = 1`, `Δt = 1 / 4` (and `α₂ = 1`, `β₂ = 1`), the paper's printed
condition `\eqref{cond_est}` holds strictly in both layers (`9 / 64 < 1 / 2 < 1` and
`1 / 64 < 1 / 2 < 1`), yet `ζ₁₁ = -1 / 8 < 0` and the Lax--Richtmyer / Morton--Mayers stability
condition `(β₁ Δt / Δx)² ≤ 2 α₁ Δt / Δx²` fails (`9 / 16 > 1 / 2`). -/
theorem erratum_cond_est_cfl_counterexample :
    ∃ (p : PhysicalParams) (g : GridParams),
      g.gridX g.nl = p.l ∧ g.gridX g.nL = p.L ∧
      3 ≤ g.nl ∧ g.nl + 1 < g.nL ∧ 0 ≤ p.β₁ ∧ 0 ≤ p.β₂ ∧
      1 + g.dx * pi1 p ≠ 0 ∧ 1 - g.dx * pi2 p ≠ 0 ∧ lambdaFD p g ≠ 0 ∧
      p.α₁ = 1 ∧ p.β₁ = 3 ∧ g.dx = 1 ∧ g.dt = 1 / 4 ∧
      (p.β₁ * g.dt / (2 * g.dx)) ^ 2 < 2 * (p.α₁ * g.dt / g.dx ^ 2) ∧
      2 * (p.α₁ * g.dt / g.dx ^ 2) < 1 ∧
      (p.β₂ * g.dt / (2 * g.dx)) ^ 2 < 2 * (p.α₂ * g.dt / g.dx ^ 2) ∧
      2 * (p.α₂ * g.dt / g.dx ^ 2) < 1 ∧
      zeta11 p g = -1 / 8 ∧ zeta11 p g < 0 ∧
      2 * (p.α₁ * g.dt / g.dx ^ 2) < (p.β₁ * g.dt / g.dx) ^ 2 := by
  refine ⟨{
    L := 10, l := 5, α₁ := 1, α₂ := 1, β₁ := 3, β₂ := 1, ν₁ := 0, ν₂ := 0,
    κ₁ := 2, κ₂ := 3, h₁ := 1, h₂ := 1, ρ₁ := 2, ρ₂ := 3, C₁ := 1, C₂ := 1,
    R := 1 / 20, T_r := 1,
    hL := by norm_num, hl₀ := by norm_num, hlL := by norm_num,
    hα₁ := by norm_num, hα₂ := by norm_num,
    hκ₁ := by norm_num, hκ₂ := by norm_num,
    hρ₁ := by norm_num, hρ₂ := by norm_num,
    hC₁ := by norm_num, hC₂ := by norm_num,
    hR := by norm_num, hTr := by norm_num,
    hdiff₁ := by norm_num, hdiff₂ := by norm_num
  }, {
    dx := 1, dt := 1 / 4, nl := 6, nL := 11, J := 10,
    hdx := by norm_num, hdt := by norm_num,
    hnl := by norm_num, hnL := by norm_num, hJ := by norm_num
  }, ?_⟩
  rw [GridParams.gridX_def, GridParams.gridX_def, pi1_def, pi2_def, lambdaFD_def, z1_def, z2_def,
    omegaFD_def, zeta11_def]
  norm_num

/-! ### Section 8 Numerical Example (`Example 1`, Table `Prop_Termicas`, `\eqref{fuente}`) -/

/-- Thermal material properties from Table `Prop_Termicas`: thermal diffusivity `α > 0`
`[m²/s]` and thermal conductivity `κ > 0` `[W/(m·°C)]`. -/
@[ext]
structure MaterialProps where
  /-- Thermal diffusivity `α > 0` `[m²/s]`. -/
  α : ℝ
  /-- Thermal conductivity `κ > 0` `[W/(m·°C)]`. -/
  κ : ℝ
  /-- Positivity of thermal diffusivity `α`. -/
  hα : 0 < α
  /-- Positivity of thermal conductivity `κ`. -/
  hκ : 0 < κ

/-- Lead (`Pb`) thermal properties from Table `Prop_Termicas`. -/
@[expose] noncomputable def matPb : MaterialProps := ⟨0.23673e-4, 35, by norm_num, by norm_num⟩

/-- Iron (`Fe`) thermal properties from Table `Prop_Termicas`. -/
@[expose] noncomputable def matFe : MaterialProps := ⟨0.20451e-4, 73, by norm_num, by norm_num⟩

/-- Nickel (`Ni`) thermal properties from Table `Prop_Termicas`. -/
@[expose] noncomputable def matNi : MaterialProps := ⟨0.22663e-4, 90, by norm_num, by norm_num⟩

/-- Aluminium (`Al`) thermal properties from Table `Prop_Termicas`. -/
@[expose] noncomputable def matAl : MaterialProps := ⟨0.84010e-4, 204, by norm_num, by norm_num⟩

/-- Copper (`Cu`) thermal properties from Table `Prop_Termicas`. -/
@[expose] noncomputable def matCu : MaterialProps := ⟨1.12530e-4, 386, by norm_num, by norm_num⟩

/-- Silver (`Ag`) thermal properties from Table `Prop_Termicas`. -/
@[expose] noncomputable def matAg : MaterialProps := ⟨1.70140e-4, 419, by norm_num, by norm_num⟩

/-- Definition lemma for `matPb` diffusivity. -/
@[simp] theorem matPb_α : matPb.α = 0.23673e-4 := rfl
/-- Definition lemma for `matPb` conductivity. -/
@[simp] theorem matPb_κ : matPb.κ = 35 := rfl
/-- Definition lemma for `matFe` diffusivity. -/
@[simp] theorem matFe_α : matFe.α = 0.20451e-4 := rfl
/-- Definition lemma for `matFe` conductivity. -/
@[simp] theorem matFe_κ : matFe.κ = 73 := rfl
/-- Definition lemma for `matNi` diffusivity. -/
@[simp] theorem matNi_α : matNi.α = 0.22663e-4 := rfl
/-- Definition lemma for `matNi` conductivity. -/
@[simp] theorem matNi_κ : matNi.κ = 90 := rfl
/-- Definition lemma for `matAl` diffusivity. -/
@[simp] theorem matAl_α : matAl.α = 0.84010e-4 := rfl
/-- Definition lemma for `matAl` conductivity. -/
@[simp] theorem matAl_κ : matAl.κ = 204 := rfl
/-- Definition lemma for `matCu` diffusivity. -/
@[simp] theorem matCu_α : matCu.α = 1.12530e-4 := rfl
/-- Definition lemma for `matCu` conductivity. -/
@[simp] theorem matCu_κ : matCu.κ = 386 := rfl
/-- Definition lemma for `matAg` diffusivity. -/
@[simp] theorem matAg_α : matAg.α = 1.70140e-4 := rfl
/-- Definition lemma for `matAg` conductivity. -/
@[simp] theorem matAg_κ : matAg.κ = 419 := rfl

/-- Construct Example 1 bilayer `PhysicalParams` from materials `(m₁, m₂)` and convective heat
transfer coefficients `(h₁, h₂)` (unspecified in Section 8), using `L = 1`, `l = 0.4`,
`β₁ = β₂ = 0.02`, `ν₁ = ν₂ = -0.0003`, `R = 0.05`, and `T_r = 1`. -/
@[expose] noncomputable def bilayerOfMaterials (m₁ m₂ : MaterialProps) (h₁ h₂ : ℝ) :
    PhysicalParams where
  L := 1
  l := 2 / 5
  α₁ := m₁.α
  α₂ := m₂.α
  β₁ := 1 / 50
  β₂ := 1 / 50
  ν₁ := -3 / 10000
  ν₂ := -3 / 10000
  κ₁ := m₁.κ
  κ₂ := m₂.κ
  h₁ := h₁
  h₂ := h₂
  ρ₁ := m₁.κ / m₁.α
  ρ₂ := m₂.κ / m₂.α
  C₁ := 1
  C₂ := 1
  R := 1 / 20
  T_r := 1
  hL := one_pos
  hl₀ := by norm_num
  hlL := by norm_num
  hα₁ := m₁.hα
  hα₂ := m₂.hα
  hκ₁ := m₁.hκ
  hκ₂ := m₂.hκ
  hρ₁ := div_pos m₁.hκ m₁.hα
  hρ₂ := div_pos m₂.hκ m₂.hα
  hC₁ := one_pos
  hC₂ := one_pos
  hR := by norm_num
  hTr := one_pos
  hdiff₁ := by rw [mul_one]; exact mul_div_cancel₀ m₁.κ (ne_of_gt m₁.hα)
  hdiff₂ := by rw [mul_one]; exact mul_div_cancel₀ m₂.κ (ne_of_gt m₂.hα)

/-- Layer-1 diffusivity of `bilayerOfMaterials m₁ m₂ h₁ h₂`. -/
@[simp] theorem bilayerOfMaterials_α₁ (m₁ m₂ : MaterialProps) (h₁ h₂ : ℝ) :
    (bilayerOfMaterials m₁ m₂ h₁ h₂).α₁ = m₁.α := rfl

/-- Layer-2 diffusivity of `bilayerOfMaterials m₁ m₂ h₁ h₂`. -/
@[simp] theorem bilayerOfMaterials_α₂ (m₁ m₂ : MaterialProps) (h₁ h₂ : ℝ) :
    (bilayerOfMaterials m₁ m₂ h₁ h₂).α₂ = m₂.α := rfl

/-- Layer-1 conductivity of `bilayerOfMaterials m₁ m₂ h₁ h₂`. -/
@[simp] theorem bilayerOfMaterials_κ₁ (m₁ m₂ : MaterialProps) (h₁ h₂ : ℝ) :
    (bilayerOfMaterials m₁ m₂ h₁ h₂).κ₁ = m₁.κ := rfl

/-- Layer-2 conductivity of `bilayerOfMaterials m₁ m₂ h₁ h₂`. -/
@[simp] theorem bilayerOfMaterials_κ₂ (m₁ m₂ : MaterialProps) (h₁ h₂ : ℝ) :
    (bilayerOfMaterials m₁ m₂ h₁ h₂).κ₂ = m₂.κ := rfl

/-- Left convective heat transfer coefficient of `bilayerOfMaterials m₁ m₂ h₁ h₂`. -/
@[simp] theorem bilayerOfMaterials_h₁ (m₁ m₂ : MaterialProps) (h₁ h₂ : ℝ) :
    (bilayerOfMaterials m₁ m₂ h₁ h₂).h₁ = h₁ := rfl

/-- Right convective heat transfer coefficient of `bilayerOfMaterials m₁ m₂ h₁ h₂`. -/
@[simp] theorem bilayerOfMaterials_h₂ (m₁ m₂ : MaterialProps) (h₁ h₂ : ℝ) :
    (bilayerOfMaterials m₁ m₂ h₁ h₂).h₂ = h₂ := rfl

/-- Silver--Copper (`Ag-Cu`) parameter configuration for Figure `Esp_Tem_Ag_Cu`, parameterized
by convective heat transfer coefficients `(h₁, h₂)` (unspecified in Example 1). -/
@[expose] noncomputable def agCuExampleParams (h₁ h₂ : ℝ) : PhysicalParams :=
  bilayerOfMaterials matAg matCu h₁ h₂

/-- Definition lemma for `agCuExampleParams`. -/
theorem agCuExampleParams_def (h₁ h₂ : ℝ) :
    agCuExampleParams h₁ h₂ = bilayerOfMaterials matAg matCu h₁ h₂ := rfl

/-- External parabolic heat source `s₁(x, t)` in layer 1 (`\eqref{fuente}` with `L = 1`,
`l = 0.4`, `t_∞ = 72000`). -/
@[expose] noncomputable def example1Source1 (x t : ℝ) : ℝ :=
  (25 / ((2 / 5 : ℝ) * (72000 : ℝ) ^ 2)) * x * (x - 2 / 5) * t * (t - 72000)

/-- External parabolic heat source `s₂(x, t)` in layer 2 (`\eqref{fuente}` with `L = 1`,
`l = 0.4`, `t_∞ = 72000`). -/
@[expose] noncomputable def example1Source2 (x t : ℝ) : ℝ :=
  (25 / ((3 / 5 : ℝ) * (72000 : ℝ) ^ 2)) * (x - 2 / 5) * (x - 1) * t * (t - 72000)

/-- Definition lemma for `example1Source1`. -/
theorem example1Source1_def (x t : ℝ) :
    example1Source1 x t =
      (25 / ((2 / 5 : ℝ) * (72000 : ℝ) ^ 2)) * x * (x - 2 / 5) * t * (t - 72000) := rfl

/-- Definition lemma for `example1Source2`. -/
theorem example1Source2_def (x t : ℝ) :
    example1Source2 x t =
      (25 / ((3 / 5 : ℝ) * (72000 : ℝ) ^ 2)) * (x - 2 / 5) * (x - 1) * t * (t - 72000) := rfl

/-- Layer-1 source vanishes at the left boundary `x = 0`. -/
@[simp] theorem example1Source1_left (t : ℝ) : example1Source1 0 t = 0 := by
  rw [example1Source1_def]; ring

/-- Layer-1 source vanishes at the interface `x = 0.4`. -/
@[simp] theorem example1Source1_interface (t : ℝ) : example1Source1 (2 / 5) t = 0 := by
  rw [example1Source1_def]; ring

/-- Layer-2 source vanishes at the interface `x = 0.4`. -/
@[simp] theorem example1Source2_interface (t : ℝ) : example1Source2 (2 / 5) t = 0 := by
  rw [example1Source2_def]; ring

/-- Layer-2 source vanishes at the right boundary `x = 1`. -/
@[simp] theorem example1Source2_right (t : ℝ) : example1Source2 1 t = 0 := by
  rw [example1Source2_def]; ring

/-- Layer-1 source vanishes at `t = 0`. -/
@[simp] theorem example1Source1_time_zero (x : ℝ) : example1Source1 x 0 = 0 := by
  rw [example1Source1_def]; ring

/-- Layer-1 source vanishes at `t = 72000`. -/
@[simp] theorem example1Source1_time_end (x : ℝ) : example1Source1 x 72000 = 0 := by
  rw [example1Source1_def]; ring

/-- Layer-2 source vanishes at `t = 0`. -/
@[simp] theorem example1Source2_time_zero (x : ℝ) : example1Source2 x 0 = 0 := by
  rw [example1Source2_def]; ring

/-- Layer-2 source vanishes at `t = 72000`. -/
@[simp] theorem example1Source2_time_end (x : ℝ) : example1Source2 x 72000 = 0 := by
  rw [example1Source2_def]; ring

/-- Nonnegativity and sharp global upper bound `0 ≤ s₁(x, t) ≤ 5 / 8` on
`[0, 0.4] × [0, 72000]`. -/
theorem example1Source1_bounds {x t : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (2 / 5))
    (ht : t ∈ Set.Icc (0 : ℝ) 72000) :
    0 ≤ example1Source1 x t ∧ example1Source1 x t ≤ 5 / 8 := by
  rw [example1Source1_def]
  have hx1 : 0 ≤ x * (2 / 5 - x) := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  have hx2 : x * (2 / 5 - x) ≤ 1 / 25 := by nlinarith [sq_nonneg (x - 1 / 5)]
  have ht1 : 0 ≤ t * (72000 - t) := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  have ht2 : t * (72000 - t) ≤ 36000 ^ 2 := by nlinarith [sq_nonneg (t - 36000)]
  have hprod_nonneg : 0 ≤ x * (2 / 5 - x) * (t * (72000 - t)) := mul_nonneg hx1 ht1
  have hprod_le : x * (2 / 5 - x) * (t * (72000 - t)) ≤ (1 / 25) * 36000 ^ 2 :=
    mul_le_mul hx2 ht2 ht1 (by norm_num)
  have hrew :
      (25 / ((2 / 5 : ℝ) * (72000 : ℝ) ^ 2)) * x * (x - 2 / 5) * t * (t - 72000) =
        (25 / ((2 / 5 : ℝ) * (72000 : ℝ) ^ 2)) * (x * (2 / 5 - x) * (t * (72000 - t))) := by
    ring
  rw [hrew]
  have hc : 0 ≤ (25 / ((2 / 5 : ℝ) * (72000 : ℝ) ^ 2)) := by norm_num
  constructor
  · exact mul_nonneg hc hprod_nonneg
  · calc
      (25 / ((2 / 5 : ℝ) * (72000 : ℝ) ^ 2)) * (x * (2 / 5 - x) * (t * (72000 - t)))
      _ ≤ (25 / ((2 / 5 : ℝ) * (72000 : ℝ) ^ 2)) * ((1 / 25) * 36000 ^ 2) :=
          mul_le_mul_of_nonneg_left hprod_le hc
      _ = 5 / 8 := by norm_num

/-- Nonnegativity and sharp global upper bound `0 ≤ s₂(x, t) ≤ 15 / 16` on
`[0.4, 1] × [0, 72000]`. -/
theorem example1Source2_bounds {x t : ℝ} (hx : x ∈ Set.Icc (2 / 5 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 72000) :
    0 ≤ example1Source2 x t ∧ example1Source2 x t ≤ 15 / 16 := by
  rw [example1Source2_def]
  have hx1 : 0 ≤ (x - 2 / 5) * (1 - x) := mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)
  have hx2 : (x - 2 / 5) * (1 - x) ≤ 9 / 100 := by nlinarith [sq_nonneg (x - 7 / 10)]
  have ht1 : 0 ≤ t * (72000 - t) := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  have ht2 : t * (72000 - t) ≤ 36000 ^ 2 := by nlinarith [sq_nonneg (t - 36000)]
  have hprod_nonneg : 0 ≤ (x - 2 / 5) * (1 - x) * (t * (72000 - t)) := mul_nonneg hx1 ht1
  have hprod_le : (x - 2 / 5) * (1 - x) * (t * (72000 - t)) ≤ (9 / 100) * 36000 ^ 2 :=
    mul_le_mul hx2 ht2 ht1 (by norm_num)
  have hrew :
      (25 / ((3 / 5 : ℝ) * (72000 : ℝ) ^ 2)) * (x - 2 / 5) * (x - 1) * t * (t - 72000) =
        (25 / ((3 / 5 : ℝ) * (72000 : ℝ) ^ 2)) * ((x - 2 / 5) * (1 - x) * (t * (72000 - t))) := by
    ring
  rw [hrew]
  have hc : 0 ≤ (25 / ((3 / 5 : ℝ) * (72000 : ℝ) ^ 2)) := by norm_num
  constructor
  · exact mul_nonneg hc hprod_nonneg
  · calc
      (25 / ((3 / 5 : ℝ) * (72000 : ℝ) ^ 2)) * ((x - 2 / 5) * (1 - x) * (t * (72000 - t)))
      _ ≤ (25 / ((3 / 5 : ℝ) * (72000 : ℝ) ^ 2)) * ((9 / 100) * 36000 ^ 2) :=
          mul_le_mul_of_nonneg_left hprod_le hc
      _ = 15 / 16 := by norm_num

/-- Exact peak evaluation `s₁(0.2, 36000) = 5 / 8 = 0.625 °C/s`. -/
theorem example1Source1_peak : example1Source1 (1 / 5) 36000 = 5 / 8 := by
  rw [example1Source1_def]
  norm_num

/-- Exact peak evaluation `s₂(0.7, 36000) = 15 / 16 = 0.9375 °C/s`. -/
theorem example1Source2_peak : example1Source2 (7 / 10) 36000 = 15 / 16 := by
  rw [example1Source2_def]
  norm_num

/-- **Source Discrepancy Verification (Example 1 peak heating rate)**:
Line 1043 of `Paper_GUDRDT_23Oct2024.tex` states that the maximum heating rate of `s₁` in
`\eqref{fuente}` is `0.5 °C/s`, whereas the exact peak at `(x, t) = (0.2, 36000)` is
`5 / 8 = 0.625 °C/s`. -/
theorem erratum_example1_max_source1 : example1Source1 (1 / 5) 36000 ≠ 1 / 2 := by
  rw [example1Source1_peak]
  norm_num

end

end Papers.arxiv_2410_19018
