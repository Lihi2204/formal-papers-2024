module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yuta Tanabe, Kentaro Yaji, and Kuniharu Ushijima, "Adjoint lattice kinetic scheme for topology
optimization in fluid problems", arXiv:2411.03090 (v1), https://arxiv.org/abs/2411.03090.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2411_03090.LatticeBoltzmann
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# LBM Collision-Streaming, LKS Updates, and Discrete-Velocity Boltzmann Equations

Formalization of Sections 2.3–2.4 and the forward discrete-velocity Boltzmann equations of
Appendix A in Tanabe, Yaji, and Ushijima, *Adjoint lattice kinetic scheme for topology optimization
in fluid problems* (`arXiv:2411.03090v1`).

## Main declarations

* `Papers.arxiv_2411_03090.lbmHydroCollide`, `Papers.arxiv_2411_03090.lbmThermalCollide`,
  `Papers.arxiv_2411_03090.lbmHydroCollide_one`,
  `Papers.arxiv_2411_03090.lbmThermalCollide_one`,
  `Papers.arxiv_2411_03090.lks_streaming_reduction`,
  `Papers.arxiv_2411_03090.lks_thermal_streaming_reduction`: BGK collision operators and
  streaming reduction at unit relaxation time `τ = 1`.
* `Papers.arxiv_2411_03090.lbmHydroForceTerm`, `Papers.arxiv_2411_03090.lbmHydroExtStep`,
  `Papers.arxiv_2411_03090.macroDensity_lbmHydroExtStep`,
  `Papers.arxiv_2411_03090.macroVelocity_lbmHydroExtStep`,
  `Papers.arxiv_2411_03090.macroVelocity_lbmHydroExtStep_implicit_iff`,
  `Papers.arxiv_2411_03090.lbmThermalExtStep`,
  `Papers.arxiv_2411_03090.macroTemp_lbmThermalExtStep`: Brinkman and body-force updates,
  weighted thermal source updates, macroscopic moment identities, and the implicit Brinkman velocity
  update relation.
* `Papers.arxiv_2411_03090.erratum_lbef2_shift_mismatch`,
  `Papers.arxiv_2411_03090.paperLiteralThermalExtStep`,
  `Papers.arxiv_2411_03090.erratum_lbeg_ex_missing_weight`,
  `Papers.arxiv_2411_03090.erratum_lbeg_ex_counterexample`,
  `Papers.arxiv_2411_03090.paperLiteralLksThermalEq`,
  `Papers.arxiv_2411_03090.sum_paperLiteralLksThermalEq`,
  `Papers.arxiv_2411_03090.sum_vel_mul_paperLiteralLksThermalEq`,
  `Papers.arxiv_2411_03090.deriv_paperLiteralLksThermalEq_pairing`,
  `Papers.arxiv_2411_03090.erratum_geq2_nonlinear_flux_mismatch`: source discrepancy proofs and
  `d2q9` counterexamples for Eqs. `eq:lbef2`–`eq:lbeg2`, `eq:lbeg_ex`, and `eq:geq2`.
* `Papers.arxiv_2411_03090.lksUpdateDensity`, `Papers.arxiv_2411_03090.lksUpdateVelocity`,
  `Papers.arxiv_2411_03090.lksUpdateTemp`, `Papers.arxiv_2411_03090.lksUpdateDensity_const`,
  `Papers.arxiv_2411_03090.lksUpdateVelocity_const`,
  `Papers.arxiv_2411_03090.lksUpdateTemp_const`,
  `Papers.arxiv_2411_03090.lksUpdateDensity_affine`,
  `Papers.arxiv_2411_03090.lksUpdateDensity_affine_eq_of_trace_eq_zero`,
  `Papers.arxiv_2411_03090.lksUpdateDensity_shearFlow2D`,
  `Papers.arxiv_2411_03090.lksUpdateDensity_rotation2D`,
  `Papers.arxiv_2411_03090.d2q9_weights_paper`: LKS macroscopic updates, constant-field fixed
  points, affine and shear-flow density invariance, rotational sharpness witness, and D2Q9 weights.
* `Papers.arxiv_2411_03090.SatisfiesDVBEHydroAt`,
  `Papers.arxiv_2411_03090.SatisfiesDVBEThermalAt`,
  `Papers.arxiv_2411_03090.tau_eq_eps_div_dx_one_iff`,
  `Papers.arxiv_2411_03090.satisfiesDVBEHydroAt_const_lksHydroEq`,
  `Papers.arxiv_2411_03090.satisfiesDVBEThermalAt_const_lksThermalEq`,
  `Papers.arxiv_2411_03090.macroDensity_dvbe_balance`,
  `Papers.arxiv_2411_03090.macroTemp_dvbe_balance`: discrete-velocity Boltzmann equations,
  relaxation-parameter characterization, equilibrium solutions, and moment balance laws.

## Source correspondence

* `main.tex` (`arXiv:2411.03090v1`):
  * Section 2.3: Eqs. `\eqref{eq:lbmp}`–`\eqref{eq:D2Q9w}`.
  * Section 2.4: Eqs. `\eqref{eq:lbef2}`–`\eqref{eq:B}`.
  * Appendix A: Eqs. `\eqref{eq:boltzmanf}`–`\eqref{eq:boltzmang}` and
    relaxation relations (line 982).

## Formalization Notes

Three typographical discrepancies in `arXiv:2411.03090v1` (compiled `main.tex`) are documented and
proved on `d2q9`:
1. Eqs. `\eqref{eq:lbef2}`–`\eqref{eq:lbeg2}` omit `c_i` in the spatial shift (`x - Δx` instead of
   `x - c_i Δx`), whereas Eqs. `\eqref{eq:rho}`–`\eqref{eq:T}` use `x - c_i Δx`
   (`erratum_lbef2_shift_mismatch`).
2. Eq. `\eqref{eq:lbeg_ex}` omits `w_i` in `+ Δx Q`, whereas Eq. `\eqref{eq:boltzmang}` and
   Eq. `\eqref{eq:Lagrangian}` include `w_i`, scaling the temperature increment on `d2q9` by `9`
   (`erratum_lbeg_ex_missing_weight`).
3. Eq. `\eqref{eq:geq2}` multiplies `Δx B_γ (∂T/∂x_α) c_{iα}` by `T`, whereas linear thermal
   diffusivity (Eq. `\eqref{eq:B}`) and Eq. `\eqref{eq:ageq}` require the additive form
   `lksThermalEq` (`erratum_geq2_nonlinear_flux_mismatch`).
-/

@[expose] public section

namespace Papers.arxiv_2411_03090

open NumericalAnalysis.LatticeBoltzmann
open scoped InnerProductSpace

/-! ### 1. LBM Collision, Streaming Reduction, and External Force Steps -/

section CollisionAndForcing

/-- Hydrodynamic BGK collision operator `f - (1 / τ_f) (f - f^{eq})` from Eq. `eq:lbef`. -/
noncomputable def lbmHydroCollide (τf f feq : ℝ) : ℝ := f - (1 / τf) * (f - feq)

theorem lbmHydroCollide_def (τf f feq : ℝ) :
    lbmHydroCollide τf f feq = f - (1 / τf) * (f - feq) := rfl

/-- Thermal BGK collision operator `g - (1 / τ_g) (g - g^{eq})` from Eq. `eq:lbeg`. -/
noncomputable def lbmThermalCollide (τg g geq : ℝ) : ℝ := g - (1 / τg) * (g - geq)

theorem lbmThermalCollide_def (τg g geq : ℝ) :
    lbmThermalCollide τg g geq = g - (1 / τg) * (g - geq) := rfl

@[simp] theorem lbmHydroCollide_one (f feq : ℝ) : lbmHydroCollide 1 f feq = feq := by
  rw [lbmHydroCollide_def]; ring

@[simp] theorem lbmThermalCollide_one (g geq : ℝ) : lbmThermalCollide 1 g geq = geq := by
  rw [lbmThermalCollide_def]; ring

/-- Spatial-shift reduction for LKS hydrodynamic streaming: setting `τ_f = 1` in Eq. `eq:lbef`
and evaluating at `x - Δx • c` yields `f^*(x, t + Δt) = f^{eq}(x - Δx • c, t)`. -/
theorem lks_streaming_reduction {d : ℕ} {fStar f feq : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {c : EuclideanSpace ℝ (Fin d)} {dx dt : ℝ}
    (h : ∀ x t, fStar (x + dx • c) (t + dt) = lbmHydroCollide 1 (f x t) (feq x t)) :
    ∀ x t, fStar x (t + dt) = feq (x - dx • c) t := fun x t ↦ by
  have hx := h (x - dx • c) t
  rwa [sub_add_cancel, lbmHydroCollide_one] at hx

/-- Spatial-shift reduction for LKS thermal streaming: setting `τ_g = 1` in Eq. `eq:lbeg`
and evaluating at `x - Δx • c` yields `g^*(x, t + Δt) = g^{eq}(x - Δx • c, t)`. -/
theorem lks_thermal_streaming_reduction {d : ℕ} {gStar g geq : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {c : EuclideanSpace ℝ (Fin d)} {dx dt : ℝ}
    (h : ∀ x t, gStar (x + dx • c) (t + dt) = lbmThermalCollide 1 (g x t) (geq x t)) :
    ∀ x t, gStar x (t + dt) = geq (x - dx • c) t := fun x t ↦ by
  have hx := h (x - dx • c) t
  rwa [sub_add_cancel, lbmThermalCollide_one] at hx

private lemma d2q9_vel_zero : d2q9.vel 0 = 0 := by
  ext α; fin_cases α <;> simp [d2q9_vel_apply]

/-- Erratum 1 (`eq:lbef2`–`eq:lbeg2`): on `d2q9`, the velocity-dependent shift `x - Δx • c_i`
cancels `+ Δx • c_i` for every `i`, whereas the velocity-independent shift `x - Δx • (1, 1)`
fails to cancel `x + Δx • c_0` whenever `Δx ≠ 0`. -/
theorem erratum_lbef2_shift_mismatch (x : EuclideanSpace ℝ (Fin 2)) {dx : ℝ} (hdx : dx ≠ 0) :
    (∀ i : Fin 9, (x - dx • d2q9.vel i) + dx • d2q9.vel i = x) ∧
    (x - dx • WithLp.toLp 2 ![1, 1]) + dx • d2q9.vel 0 ≠ x := by
  refine ⟨fun i ↦ sub_add_cancel x (dx • d2q9.vel i), fun heq ↦ hdx ?_⟩
  rw [d2q9_vel_zero, smul_zero, add_zero, sub_eq_self] at heq
  simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq

/-- No velocity-independent spatial shift `x ↦ x - s` can invert `x ↦ x + Δx • d2q9.vel i`
uniformly across all `i : Fin 9` when `Δx ≠ 0`. -/
theorem erratum_lbef2_no_vel_indep_shift (x s : EuclideanSpace ℝ (Fin 2)) {dx : ℝ}
    (hdx : dx ≠ 0) : ¬ ∀ i : Fin 9, (x - s) + dx • d2q9.vel i = x := by
  intro h
  have h0 := h 0; rw [d2q9_vel_zero, smul_zero, add_zero, sub_eq_self] at h0
  have h1 := h 1; rw [h0, sub_zero, add_eq_left] at h1
  have h10 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h1
  have hc10 : d2q9.vel 1 0 = 1 := by norm_num [d2q9_vel_apply]
  simp only [PiLp.smul_apply, smul_eq_mul, hc10, mul_one, PiLp.zero_apply] at h10
  exact hdx h10

/-- Hydrodynamic external force term in Eq. `eq:lbef_ex` combining Brinkman drag `-α_γ u` and
body force `G`: `-3 Δx w_i ⟨c_i, α • u⟩ + 3 Δx w_i ⟨c_i, G⟩`. -/
noncomputable def lbmHydroForceTerm {d Q : ℕ} (S : LatticeStencil d Q) (dx α : ℝ)
    (u G : EuclideanSpace ℝ (Fin d)) (i : Fin Q) : ℝ :=
  -3 * dx * S.weight i * ⟪S.vel i, α • u⟫_ℝ + 3 * dx * S.weight i * ⟪S.vel i, G⟫_ℝ

theorem lbmHydroForceTerm_def {d Q : ℕ} (S : LatticeStencil d Q) (dx α : ℝ)
    (u G : EuclideanSpace ℝ (Fin d)) (i : Fin Q) : lbmHydroForceTerm S dx α u G i =
      -3 * dx * S.weight i * ⟪S.vel i, α • u⟫_ℝ + 3 * dx * S.weight i * ⟪S.vel i, G⟫_ℝ := rfl

@[simp] theorem lbmHydroForceTerm_zero_dx {d Q : ℕ} (S : LatticeStencil d Q) (α : ℝ)
    (u G : EuclideanSpace ℝ (Fin d)) (i : Fin Q) : lbmHydroForceTerm S 0 α u G i = 0 := by
  simp [lbmHydroForceTerm_def]

/-- Post-streaming hydrodynamic external-force step `f_i = f_i^* + F_i` from Eq. `eq:lbef_ex`. -/
noncomputable def lbmHydroExtStep {d Q : ℕ} (S : LatticeStencil d Q) (fStar : Fin Q → ℝ)
    (dx α : ℝ) (u G : EuclideanSpace ℝ (Fin d)) (i : Fin Q) : ℝ :=
  fStar i + lbmHydroForceTerm S dx α u G i

theorem lbmHydroExtStep_def {d Q : ℕ} (S : LatticeStencil d Q) (fStar : Fin Q → ℝ)
    (dx α : ℝ) (u G : EuclideanSpace ℝ (Fin d)) (i : Fin Q) :
    lbmHydroExtStep S fStar dx α u G i = fStar i + lbmHydroForceTerm S dx α u G i := rfl

@[simp] theorem lbmHydroExtStep_zero_dx {d Q : ℕ} (S : LatticeStencil d Q) (fStar : Fin Q → ℝ)
    (α : ℝ) (u G : EuclideanSpace ℝ (Fin d)) (i : Fin Q) :
    lbmHydroExtStep S fStar 0 α u G i = fStar i := by simp [lbmHydroExtStep_def]

private lemma inner_euclid_eq_sum {d : ℕ} (v u : EuclideanSpace ℝ (Fin d)) :
    ⟪v, u⟫_ℝ = ∑ β : Fin d, v β * u β := by
  rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun β _ ↦ ?_; simp [mul_comm]

private lemma sum_weight_mul_inner_iso {d Q : ℕ} (S : LatticeStencil d Q)
    [IsIsotropicStencil S] (v : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin Q, S.weight i * ⟪S.vel i, v⟫_ℝ = 0 := by
  simp_rw [inner_euclid_eq_sum, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun β _ ↦ ?_
  simp_rw [← mul_assoc, ← Finset.sum_mul, sum_weight_mul_vel, zero_mul]

private lemma sum_weight_mul_vel_mul_inner_iso {d Q : ℕ} (S : LatticeStencil d Q)
    [IsIsotropicStencil S] (β : Fin d) (v : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin Q, S.weight i * S.vel i β * ⟪S.vel i, v⟫_ℝ = (1 / 3) * v β := by
  simp_rw [inner_euclid_eq_sum, Finset.mul_sum]; rw [Finset.sum_comm]
  simp_rw [← mul_assoc, ← Finset.sum_mul, sum_weight_mul_vel_mul_vel]; simp

/-- The hydrodynamic external force step preserves discrete macroscopic density `ρ`. -/
@[simp] theorem macroDensity_lbmHydroExtStep {d Q : ℕ} (S : LatticeStencil d Q)
    [IsIsotropicStencil S] (fStar : Fin Q → ℝ) (dx α : ℝ) (u G : EuclideanSpace ℝ (Fin d)) :
    macroDensity (lbmHydroExtStep S fStar dx α u G) = macroDensity fStar := by
  rw [macroDensity_def, macroDensity_def]
  have hexp : ∀ i : Fin Q, lbmHydroExtStep S fStar dx α u G i =
      fStar i + (-3 * dx) * (S.weight i * ⟪S.vel i, α • u⟫_ℝ) +
        (3 * dx) * (S.weight i * ⟪S.vel i, G⟫_ℝ) := fun i ↦ by
    rw [lbmHydroExtStep_def, lbmHydroForceTerm_def]; ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, sum_weight_mul_inner_iso]; ring

/-- The hydrodynamic external force step shifts macroscopic velocity by `-(Δx α) • u + Δx • G`. -/
@[simp] theorem macroVelocity_lbmHydroExtStep {d Q : ℕ} (S : LatticeStencil d Q)
    [IsIsotropicStencil S] (fStar : Fin Q → ℝ) (dx α : ℝ) (u G : EuclideanSpace ℝ (Fin d)) :
    macroVelocity S (lbmHydroExtStep S fStar dx α u G) =
      macroVelocity S fStar - (dx * α) • u + dx • G := by
  ext β
  simp only [macroVelocity_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  have hexp : ∀ i : Fin Q, S.vel i β * lbmHydroExtStep S fStar dx α u G i =
      S.vel i β * fStar i + (-3 * dx) * (S.weight i * S.vel i β * ⟪S.vel i, α • u⟫_ℝ) +
        (3 * dx) * (S.weight i * S.vel i β * ⟪S.vel i, G⟫_ℝ) := fun i ↦ by
    rw [lbmHydroExtStep_def, lbmHydroForceTerm_def]; ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, sum_weight_mul_vel_mul_inner_iso,
    PiLp.smul_apply, smul_eq_mul]
  ring

/-- Implicit Brinkman velocity update characterization: when `1 + Δx α ≠ 0`, the fixed-point
equation `u = u(f^* + F(u, G))` is equivalent to `u = (1 / (1 + Δx α)) • (u^* + Δx • G)`. -/
theorem macroVelocity_lbmHydroExtStep_implicit_iff {d Q : ℕ} (S : LatticeStencil d Q)
    [IsIsotropicStencil S] (fStar : Fin Q → ℝ) {dx α : ℝ} (hden : 1 + dx * α ≠ 0)
    (u G : EuclideanSpace ℝ (Fin d)) :
    u = macroVelocity S (lbmHydroExtStep S fStar dx α u G) ↔
      u = (1 / (1 + dx * α)) • (macroVelocity S fStar + dx • G) := by
  rw [macroVelocity_lbmHydroExtStep]
  constructor <;> intro h <;> ext β <;>
    have hβ := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v β) h <;>
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hβ ⊢
  · field_simp [hden]; linarith
  · rw [hβ]; field_simp [hden]; ring

/-- Weighted thermal source step `g_i = g_i^* + Δx w_i Q` consistent with Eq. `eq:boltzmang`
and the Lagrangian Eq. `eq:Lagrangian`. -/
noncomputable def lbmThermalExtStep {d Q : ℕ} (S : LatticeStencil d Q) (gStar : Fin Q → ℝ)
    (dx Qsrc : ℝ) (i : Fin Q) : ℝ := gStar i + dx * S.weight i * Qsrc

theorem lbmThermalExtStep_def {d Q : ℕ} (S : LatticeStencil d Q) (gStar : Fin Q → ℝ)
    (dx Qsrc : ℝ) (i : Fin Q) :
    lbmThermalExtStep S gStar dx Qsrc i = gStar i + dx * S.weight i * Qsrc := rfl

@[simp] theorem lbmThermalExtStep_zero_dx {d Q : ℕ} (S : LatticeStencil d Q) (gStar : Fin Q → ℝ)
    (Qsrc : ℝ) (i : Fin Q) : lbmThermalExtStep S gStar 0 Qsrc i = gStar i := by
  simp [lbmThermalExtStep_def]

@[simp] theorem lbmThermalExtStep_zero_src {d Q : ℕ} (S : LatticeStencil d Q) (gStar : Fin Q → ℝ)
    (dx : ℝ) (i : Fin Q) : lbmThermalExtStep S gStar dx 0 i = gStar i := by
  simp [lbmThermalExtStep_def]

/-- Literal thermal source step `g_i^* + Δx Q` from Eq. `eq:lbeg_ex` omitting `w_i`. -/
noncomputable def paperLiteralThermalExtStep {Q : ℕ} (gStar : Fin Q → ℝ)
    (dx Qsrc : ℝ) (i : Fin Q) : ℝ := gStar i + dx * Qsrc

theorem paperLiteralThermalExtStep_def {Q : ℕ} (gStar : Fin Q → ℝ) (dx Qsrc : ℝ) (i : Fin Q) :
    paperLiteralThermalExtStep gStar dx Qsrc i = gStar i + dx * Qsrc := rfl

/-- The weighted thermal source step increments macroscopic temperature by `Δx Q`. -/
@[simp] theorem macroTemp_lbmThermalExtStep {d Q : ℕ} (S : LatticeStencil d Q)
    [IsIsotropicStencil S] (gStar : Fin Q → ℝ) (dx Qsrc : ℝ) :
    macroTemp (lbmThermalExtStep S gStar dx Qsrc) = macroTemp gStar + dx * Qsrc := by
  rw [macroTemp_def, macroTemp_def]
  have hexp : ∀ i : Fin Q, lbmThermalExtStep S gStar dx Qsrc i =
      gStar i + (dx * Qsrc) * S.weight i := fun i ↦ by rw [lbmThermalExtStep_def]; ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, sum_weight, mul_one]

/-- Erratum 2 (`eq:lbeg_ex`): omitting `w_i` scales the macroscopic temperature source by `Q = 9`
on `d2q9`, giving `T(g^*) + 9 Δx Q` instead of `T(g^*) + Δx Q` whenever `Δx ≠ 0` and `Q ≠ 0`. -/
theorem erratum_lbeg_ex_missing_weight (gStar : Fin 9 → ℝ) (dx Qsrc : ℝ) :
    macroTemp (paperLiteralThermalExtStep gStar dx Qsrc) = macroTemp gStar + 9 * dx * Qsrc ∧
    (dx ≠ 0 → Qsrc ≠ 0 →
      macroTemp (paperLiteralThermalExtStep gStar dx Qsrc) ≠
        macroTemp (lbmThermalExtStep d2q9 gStar dx Qsrc)) := by
  have hsum : macroTemp (paperLiteralThermalExtStep gStar dx Qsrc) =
      macroTemp gStar + 9 * dx * Qsrc := by
    rw [macroTemp_def, macroTemp_def]
    simp_rw [paperLiteralThermalExtStep_def, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  refine ⟨hsum, fun hdx hq heq ↦ ?_⟩
  rw [hsum, macroTemp_lbmThermalExtStep] at heq
  have hzero : 8 * dx * Qsrc = 0 := by linarith
  rcases mul_eq_zero.mp hzero with h8 | hq0
  · rcases mul_eq_zero.mp h8 with hnum | hdx0
    · norm_num at hnum
    · exact hdx hdx0
  · exact hq hq0

/-- Concrete `d2q9` witness at `Δx = 1` and `Q = 1` for Erratum 2 (`9 ≠ 1`). -/
theorem erratum_lbeg_ex_counterexample :
    macroTemp (paperLiteralThermalExtStep (0 : Fin 9 → ℝ) 1 1) = 9 ∧
    macroTemp (lbmThermalExtStep d2q9 0 1 1) = 1 ∧
    macroTemp (paperLiteralThermalExtStep (0 : Fin 9 → ℝ) 1 1) ≠
      macroTemp (lbmThermalExtStep d2q9 0 1 1) := by
  have h1 := (erratum_lbeg_ex_missing_weight 0 1 1).1; rw [macroTemp_zero] at h1
  have h2 : macroTemp (lbmThermalExtStep d2q9 0 1 1) = 1 := by
    rw [macroTemp_lbmThermalExtStep, macroTemp_zero]; ring
  exact ⟨by linarith, h2, by linarith⟩

end CollisionAndForcing

/-! ### 2. Erratum 3: Printed Thermal Equilibrium Eq. `eq:geq2` -/

section ThermalEqErratum

/-- Literal thermal equilibrium printed in Eq. `eq:geq2`
(`w_i T (1 + 3 ⟨c_i, u⟩ + Δx B ⟨c_i, ∇T⟩)`), where `T` multiplies the gradient term. -/
noncomputable def paperLiteralLksThermalEq {d Q : ℕ} (S : LatticeStencil d Q) (T : ℝ)
    (u gradT : EuclideanSpace ℝ (Fin d)) (dx B : ℝ) (i : Fin Q) : ℝ :=
  S.weight i * T * (1 + 3 * ⟪S.vel i, u⟫_ℝ + dx * B * ⟪S.vel i, gradT⟫_ℝ)

theorem paperLiteralLksThermalEq_def {d Q : ℕ} (S : LatticeStencil d Q) (T : ℝ)
    (u gradT : EuclideanSpace ℝ (Fin d)) (dx B : ℝ) (i : Fin Q) :
    paperLiteralLksThermalEq S T u gradT dx B i =
      S.weight i * T * (1 + 3 * ⟪S.vel i, u⟫_ℝ + dx * B * ⟪S.vel i, gradT⟫_ℝ) := rfl

@[simp] theorem paperLiteralLksThermalEq_zero_temp {d Q : ℕ} (S : LatticeStencil d Q)
    (u gradT : EuclideanSpace ℝ (Fin d)) (dx B : ℝ) (i : Fin Q) :
    paperLiteralLksThermalEq S 0 u gradT dx B i = 0 := by simp [paperLiteralLksThermalEq_def]

/-- Zeroth moment of `paperLiteralLksThermalEq` recovers `T` on any isotropic stencil. -/
@[simp] theorem sum_paperLiteralLksThermalEq {d Q : ℕ} (S : LatticeStencil d Q)
    [IsIsotropicStencil S] (T : ℝ) (u gradT : EuclideanSpace ℝ (Fin d)) (dx B : ℝ) :
    ∑ i : Fin Q, paperLiteralLksThermalEq S T u gradT dx B i = T := by
  have hexp : ∀ i : Fin Q, paperLiteralLksThermalEq S T u gradT dx B i =
      S.weight i * T + (3 * T) * (S.weight i * ⟪S.vel i, u⟫_ℝ) +
        (dx * B * T) * (S.weight i * ⟪S.vel i, gradT⟫_ℝ) := fun i ↦ by
    rw [paperLiteralLksThermalEq_def]; ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, sum_weight,
    sum_weight_mul_inner_iso]; ring

/-- First moment of `paperLiteralLksThermalEq` yields `T u_α + (1 / 3) Δx B T (∇T)_α`. -/
@[simp] theorem sum_vel_mul_paperLiteralLksThermalEq {d Q : ℕ} (S : LatticeStencil d Q)
    [IsIsotropicStencil S] (T : ℝ) (u gradT : EuclideanSpace ℝ (Fin d)) (dx B : ℝ)
    (α : Fin d) :
    ∑ i : Fin Q, S.vel i α * paperLiteralLksThermalEq S T u gradT dx B i =
      T * u α + (1 / 3) * dx * B * T * gradT α := by
  have hexp : ∀ i : Fin Q, S.vel i α * paperLiteralLksThermalEq S T u gradT dx B i =
      T * (S.weight i * S.vel i α) + (3 * T) * (S.weight i * S.vel i α * ⟪S.vel i, u⟫_ℝ) +
        (dx * B * T) * (S.weight i * S.vel i α * ⟪S.vel i, gradT⟫_ℝ) := fun i ↦ by
    rw [paperLiteralLksThermalEq_def]; ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, sum_weight_mul_vel,
    sum_weight_mul_vel_mul_inner_iso]; ring

private lemma deriv_lksThermalEq_at {d Q : ℕ} (S : LatticeStencil d Q) (T : ℝ)
    (u gradT : EuclideanSpace ℝ (Fin d)) (dx B : ℝ) (i : Fin Q) :
    deriv (fun τ ↦ lksThermalEq S τ u gradT dx B i) T =
      S.weight i * (1 + 3 * ⟪S.vel i, u⟫_ℝ) := by
  have hfun : (fun τ ↦ lksThermalEq S τ u gradT dx B i) =
      fun τ ↦ (S.weight i * (1 + 3 * ⟪S.vel i, u⟫_ℝ)) * τ +
        S.weight i * dx * B * ⟪S.vel i, gradT⟫_ℝ := by
    ext τ; rw [lksThermalEq_def, lbmThermalEq_def]; ring
  rw [hfun, deriv_add_const]; exact (hasDerivAt_const_mul _).deriv

private lemma deriv_paperLiteralLksThermalEq_at {d Q : ℕ} (S : LatticeStencil d Q) (T : ℝ)
    (u gradT : EuclideanSpace ℝ (Fin d)) (dx B : ℝ) (i : Fin Q) :
    deriv (fun τ ↦ paperLiteralLksThermalEq S τ u gradT dx B i) T =
      S.weight i * (1 + 3 * ⟪S.vel i, u⟫_ℝ + dx * B * ⟪S.vel i, gradT⟫_ℝ) := by
  have hfun : (fun τ ↦ paperLiteralLksThermalEq S τ u gradT dx B i) =
      fun τ ↦ (S.weight i * (1 + 3 * ⟪S.vel i, u⟫_ℝ + dx * B * ⟪S.vel i, gradT⟫_ℝ)) * τ := by
    ext τ; rw [paperLiteralLksThermalEq_def]; ring
  rw [hfun]; exact (hasDerivAt_const_mul _).deriv

private lemma sum_gTilde_weight_inner {d Q : ℕ} (S : LatticeStencil d Q)
    (gTilde : Fin Q → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin Q, S.weight i * gTilde i * ⟪S.vel i, v⟫_ℝ =
      ⟪WithLp.toLp 2 (fun α ↦ ∑ i : Fin Q, S.weight i * S.vel i α * gTilde i), v⟫_ℝ := by
  rw [inner_euclid_eq_sum]
  have hinner : ∀ i : Fin Q, S.weight i * gTilde i * ⟪S.vel i, v⟫_ℝ =
      ∑ α : Fin d, (S.weight i * S.vel i α * gTilde i) * v α := fun i ↦ by
    rw [inner_euclid_eq_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ ↦ by ring
  simp_rw [hinner]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [← Finset.sum_mul]

/-- Adjoint pairing of the `T`-derivative of `lksThermalEq` recovers `T̃ + 3 ⟨q̃, u⟩` (the linear
terms in Eq. `eq:ageq`). -/
theorem deriv_lksThermalEq_pairing {d Q : ℕ} (S : LatticeStencil d Q) (T : ℝ)
    (u gradT : EuclideanSpace ℝ (Fin d)) (dx B : ℝ) (gTilde : Fin Q → ℝ) :
    let qTilde : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (fun α ↦ ∑ i : Fin Q, S.weight i * S.vel i α * gTilde i)
    ∑ i : Fin Q, gTilde i * deriv (fun τ ↦ lksThermalEq S τ u gradT dx B i) T =
      (∑ i : Fin Q, S.weight i * gTilde i) + 3 * ⟪qTilde, u⟫_ℝ := by
  intro qTilde; simp_rw [deriv_lksThermalEq_at]
  have hexp : ∀ i : Fin Q, gTilde i * (S.weight i * (1 + 3 * ⟪S.vel i, u⟫_ℝ)) =
      S.weight i * gTilde i + 3 * (S.weight i * gTilde i * ⟪S.vel i, u⟫_ℝ) := fun i ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, sum_gTilde_weight_inner]; rfl

/-- Adjoint pairing of the `T`-derivative of `paperLiteralLksThermalEq` adds an extra
`Δx B ⟨q̃, ∇T⟩` term absent from Eq. `eq:ageq`. -/
theorem deriv_paperLiteralLksThermalEq_pairing {d Q : ℕ} (S : LatticeStencil d Q) (T : ℝ)
    (u gradT : EuclideanSpace ℝ (Fin d)) (dx B : ℝ) (gTilde : Fin Q → ℝ) :
    let qTilde : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (fun α ↦ ∑ i : Fin Q, S.weight i * S.vel i α * gTilde i)
    ∑ i : Fin Q, gTilde i * deriv (fun τ ↦ paperLiteralLksThermalEq S τ u gradT dx B i) T =
      (∑ i : Fin Q, gTilde i * deriv (fun τ ↦ lksThermalEq S τ u gradT dx B i) T) +
        dx * B * ⟪qTilde, gradT⟫_ℝ := by
  intro qTilde; simp_rw [deriv_paperLiteralLksThermalEq_at, deriv_lksThermalEq_at]
  have hexp : ∀ i : Fin Q,
      gTilde i * (S.weight i * (1 + 3 * ⟪S.vel i, u⟫_ℝ + dx * B * ⟪S.vel i, gradT⟫_ℝ)) =
        gTilde i * (S.weight i * (1 + 3 * ⟪S.vel i, u⟫_ℝ)) +
          dx * B * (S.weight i * gTilde i * ⟪S.vel i, gradT⟫_ℝ) := fun i ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, sum_gTilde_weight_inner]; rfl

/-- Erratum 3 (`eq:geq2`): concrete `d2q9` witness at `T = 2`, `Δx = 1`, `B = 1`, `∇T = (1, 0)`,
and `u = 0`, where the printed formula produces diffusive flux `2 / 3` instead of `1 / 3` and
its `T`-derivative introduces a nonzero extra `Δx B ⟨q̃, ∇T⟩` term absent from Eq. `eq:ageq`. -/
theorem erratum_geq2_nonlinear_flux_mismatch :
    let gradT : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let gTilde : Fin 9 → ℝ := fun i ↦ d2q9.vel i 0
    let qTilde : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (fun α ↦ ∑ i : Fin 9, d2q9.weight i * d2q9.vel i α * gTilde i)
    (∑ i : Fin 9, d2q9.vel i 0 * paperLiteralLksThermalEq d2q9 2 0 gradT 1 1 i = 2 / 3) ∧
    (∑ i : Fin 9, d2q9.vel i 0 * lksThermalEq d2q9 2 0 gradT 1 1 i = 1 / 3) ∧
    (∑ i : Fin 9, d2q9.vel i 0 * paperLiteralLksThermalEq d2q9 2 0 gradT 1 1 i ≠
      ∑ i : Fin 9, d2q9.vel i 0 * lksThermalEq d2q9 2 0 gradT 1 1 i) ∧
    (∑ i : Fin 9,
        gTilde i * deriv (fun τ ↦ paperLiteralLksThermalEq d2q9 τ 0 gradT 1 1 i) 2 =
      (∑ i : Fin 9, gTilde i * deriv (fun τ ↦ lksThermalEq d2q9 τ 0 gradT 1 1 i) 2) +
        (1 : ℝ) * 1 * ⟪qTilde, gradT⟫_ℝ) ∧
    ((1 : ℝ) * 1 * ⟪qTilde, gradT⟫_ℝ ≠ 0) := by
  intro gradT gTilde qTilde
  have hf1 : ∑ i : Fin 9, d2q9.vel i 0 * paperLiteralLksThermalEq d2q9 2 0 gradT 1 1 i = 2 / 3 := by
    rw [sum_vel_mul_paperLiteralLksThermalEq]; simp [gradT]; norm_num
  have hf2 : ∑ i : Fin 9, d2q9.vel i 0 * lksThermalEq d2q9 2 0 gradT 1 1 i = 1 / 3 := by
    rw [sum_vel_mul_lksThermalEq]; simp [gradT]
  have hderiv := deriv_paperLiteralLksThermalEq_pairing d2q9 2 0 gradT 1 1 gTilde
  have hq : ⟪qTilde, gradT⟫_ℝ = 1 / 3 := by
    rw [inner_euclid_eq_sum, Fin.sum_univ_two]
    have hq0 : qTilde 0 = 1 / 3 := by
      have h0 : qTilde 0 = ∑ i : Fin 9, d2q9.weight i * d2q9.vel i 0 * d2q9.vel i 0 := rfl
      rw [h0, sum_weight_mul_vel_mul_vel]; simp
    simp only [qTilde, gradT, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_one, mul_zero, add_zero] at hq0 ⊢
    exact hq0
  refine ⟨hf1, hf2, by linarith, hderiv, ?_⟩; rw [hq]; norm_num

end ThermalEqErratum

/-! ### 3. LKS Macroscopic Update Equations and D2Q9 Weights -/

section LKSUpdate

/-- LKS macroscopic density update `ρ(x, t) = ∑ i, f_i^{eq}(x - c_i Δx, t - Δt)` (Eq. `eq:rho`). -/
noncomputable def lksUpdateDensity {d Q : ℕ} (S : LatticeStencil d Q)
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (dx dt A : ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  macroDensity fun i ↦
    lksHydroEq S (ρ (x - dx • S.vel i) (t - dt)) (u (x - dx • S.vel i) (t - dt))
      (symVelGrad (fun z ↦ u z (t - dt)) (x - dx • S.vel i)) dx A i

theorem lksUpdateDensity_def {d Q : ℕ} (S : LatticeStencil d Q)
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (dx dt A : ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    lksUpdateDensity S ρ u dx dt A x t =
      ∑ i : Fin Q,
        lksHydroEq S (ρ (x - dx • S.vel i) (t - dt)) (u (x - dx • S.vel i) (t - dt))
          (symVelGrad (fun z ↦ u z (t - dt)) (x - dx • S.vel i)) dx A i := rfl

/-- LKS macroscopic velocity update `u(x, t) = ∑ i, c_i f_i^{eq}(x - c_i Δx, t - Δt)`
(Eq. `eq:u`). -/
noncomputable def lksUpdateVelocity {d Q : ℕ} (S : LatticeStencil d Q)
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (dx dt A : ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  macroVelocity S fun i ↦
    lksHydroEq S (ρ (x - dx • S.vel i) (t - dt)) (u (x - dx • S.vel i) (t - dt))
      (symVelGrad (fun z ↦ u z (t - dt)) (x - dx • S.vel i)) dx A i

theorem lksUpdateVelocity_def {d Q : ℕ} (S : LatticeStencil d Q)
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (dx dt A : ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    lksUpdateVelocity S ρ u dx dt A x t =
      macroVelocity S fun i ↦
        lksHydroEq S (ρ (x - dx • S.vel i) (t - dt)) (u (x - dx • S.vel i) (t - dt))
          (symVelGrad (fun z ↦ u z (t - dt)) (x - dx • S.vel i)) dx A i := rfl

/-- LKS macroscopic temperature update `T(x, t) = ∑ i, g_i^{eq}(x - c_i Δx, t - Δt)`
(Eq. `eq:T`). -/
noncomputable def lksUpdateTemp {d Q : ℕ} (S : LatticeStencil d Q)
    (T : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (dx dt B : ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  macroTemp fun i ↦
    lksThermalEq S (T (x - dx • S.vel i) (t - dt)) (u (x - dx • S.vel i) (t - dt))
      (spatialGrad (fun z ↦ T z (t - dt)) (x - dx • S.vel i)) dx B i

theorem lksUpdateTemp_def {d Q : ℕ} (S : LatticeStencil d Q)
    (T : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (dx dt B : ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    lksUpdateTemp S T u dx dt B x t =
      ∑ i : Fin Q,
        lksThermalEq S (T (x - dx • S.vel i) (t - dt)) (u (x - dx • S.vel i) (t - dt))
          (spatialGrad (fun z ↦ T z (t - dt)) (x - dx • S.vel i)) dx B i := rfl

private lemma symVelGrad_const_zero {d : ℕ} (c x : EuclideanSpace ℝ (Fin d)) :
    symVelGrad (fun _ ↦ c) x = 0 := by ext α β; exact symVelGrad_const c x α β

/-- Constant fields `(ρ₀, u₀)` are fixed points of `lksUpdateDensity` on any isotropic stencil. -/
@[simp] theorem lksUpdateDensity_const {d Q : ℕ} (S : LatticeStencil d Q) [IsIsotropicStencil S]
    (ρ₀ : ℝ) (u₀ : EuclideanSpace ℝ (Fin d)) (dx dt A : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    lksUpdateDensity S (fun _ _ ↦ ρ₀) (fun _ _ ↦ u₀) dx dt A x t = ρ₀ := by
  rw [lksUpdateDensity_def]; simp_rw [symVelGrad_const_zero, lksHydroEq_zero_grad, sum_lbmHydroEq]

/-- Constant fields `(ρ₀, u₀)` are fixed points of `lksUpdateVelocity` on any isotropic stencil. -/
@[simp] theorem lksUpdateVelocity_const {d Q : ℕ} (S : LatticeStencil d Q) [IsIsotropicStencil S]
    (ρ₀ : ℝ) (u₀ : EuclideanSpace ℝ (Fin d)) (dx dt A : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    lksUpdateVelocity S (fun _ _ ↦ ρ₀) (fun _ _ ↦ u₀) dx dt A x t = u₀ := by
  rw [lksUpdateVelocity_def]; simp_rw [symVelGrad_const_zero, lksHydroEq_zero_grad]
  exact macroVelocity_lbmHydroEq S ρ₀ u₀

/-- Constant fields `(T₀, u₀)` are fixed points of `lksUpdateTemp` on any isotropic stencil. -/
@[simp] theorem lksUpdateTemp_const {d Q : ℕ} (S : LatticeStencil d Q) [IsIsotropicStencil S]
    (T₀ : ℝ) (u₀ : EuclideanSpace ℝ (Fin d)) (dx dt B : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    lksUpdateTemp S (fun _ _ ↦ T₀) (fun _ _ ↦ u₀) dx dt B x t = T₀ := by
  rw [lksUpdateTemp_def]; simp_rw [spatialGrad_const, lksThermalEq_zero_grad, sum_lbmThermalEq]

private lemma linearMap_apply_eq_sum {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) (α : Fin d) :
    L y α = ∑ β : Fin d, L (EuclideanSpace.single β 1) α * y β := by
  have hy : y = ∑ β : Fin d, y β • EuclideanSpace.single β 1 := by
    ext γ; simp [Pi.single_apply]
  conv_lhs => rw [hy, map_sum]
  simp [Finset.sum_apply, smul_eq_mul, mul_comm]

private lemma coordPartial_affine {d : ℕ} (u₀ : EuclideanSpace ℝ (Fin d))
    (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (α γ : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    coordPartial (fun y ↦ (u₀ + L y) α) γ x = L (EuclideanSpace.single γ 1) α := by
  have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ (u₀ + L y) α) =
      fun y ↦ u₀ α + ∑ β : Fin d, L (EuclideanSpace.single β 1) α * y β := by
    ext y; rw [PiLp.add_apply, linearMap_apply_eq_sum]
  rw [hfun]
  have hp : ∀ β : Fin d, DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ y β) x :=
    fun β ↦ (EuclideanSpace.proj β : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).differentiableAt
  have hdiff : ∀ β ∈ (Finset.univ : Finset (Fin d)), DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin d) ↦ L (EuclideanSpace.single β 1) α * y β) x :=
    fun β _ ↦ (hp β).const_mul _
  rw [coordPartial_add γ (differentiableAt_const _) (DifferentiableAt.fun_sum hdiff),
    coordPartial_const, zero_add, coordPartial_finset_sum _ _ γ hdiff]
  have hterm : ∀ β : Fin d, coordPartial (fun y : EuclideanSpace ℝ (Fin d) ↦
      L (EuclideanSpace.single β 1) α * y β) γ x =
      if γ = β then L (EuclideanSpace.single γ 1) α else 0 := fun β ↦ by
    rw [coordPartial_const_mul _ γ (hp β), coordPartial_coord]; split_ifs with h <;> simp [h]
  simp [hterm]

private def affinePert {d Q : ℕ} (S : LatticeStencil d Q) (M : Fin d → Fin d → ℝ)
    (dx : ℝ) (i : Fin Q) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun α ↦ -dx * ∑ β : Fin d, M α β * S.vel i β)

private lemma sum_affine_linear_term {d Q : ℕ} (S : LatticeStencil d Q) [IsIsotropicStencil S]
    (M : Fin d → Fin d → ℝ) (dx : ℝ) :
    ∑ i : Fin Q, S.weight i * ⟪S.vel i, affinePert S M dx i⟫_ℝ =
      (-dx / 3) * ∑ α : Fin d, M α α := by
  have hexp : ∀ i : Fin Q, S.weight i * ⟪S.vel i, affinePert S M dx i⟫_ℝ =
      (-dx) * ∑ α : Fin d, ∑ β : Fin d, M α β * (S.weight i * S.vel i α * S.vel i β) :=
    fun i ↦ by
      rw [inner_euclid_eq_sum]; simp only [affinePert, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring
  simp_rw [hexp, ← Finset.mul_sum]
  have hinner : (∑ i : Fin Q, ∑ α : Fin d, ∑ β : Fin d,
      M α β * (S.weight i * S.vel i α * S.vel i β)) = (1 / 3) * ∑ α : Fin d, M α α := by
    rw [Finset.sum_comm]
    have hswap : ∀ α : Fin d,
        (∑ i : Fin Q, ∑ β : Fin d, M α β * (S.weight i * S.vel i α * S.vel i β)) =
        ∑ β : Fin d, M α β * (∑ i : Fin Q, S.weight i * S.vel i α * S.vel i β) := fun α ↦ by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ ↦ by rw [← Finset.mul_sum]
    simp_rw [hswap, sum_weight_mul_vel_mul_vel]
    simp [Finset.mul_sum, mul_comm]
  rw [hinner]; ring

private lemma sum_affine_cross_inner_zero {d Q : ℕ} (S : LatticeStencil d Q)
    [IsIsotropicStencil S] (M : Fin d → Fin d → ℝ) (v : EuclideanSpace ℝ (Fin d)) (dx : ℝ) :
    ∑ i : Fin Q, S.weight i * ⟪S.vel i, v⟫_ℝ * ⟪S.vel i, affinePert S M dx i⟫_ℝ = 0 := by
  have hexp : ∀ i : Fin Q, S.weight i * ⟪S.vel i, v⟫_ℝ * ⟪S.vel i, affinePert S M dx i⟫_ℝ =
      (-dx) * ∑ γ : Fin d, ∑ α : Fin d, ∑ β : Fin d,
        (v γ * M α β) * (S.weight i * S.vel i γ * S.vel i α * S.vel i β) := fun i ↦ by
    rw [inner_euclid_eq_sum, inner_euclid_eq_sum]; simp only [affinePert]
    have hleft : S.weight i * (∑ γ : Fin d, S.vel i γ * v γ) =
        ∑ γ : Fin d, S.weight i * S.vel i γ * v γ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun γ _ ↦ by ring
    calc S.weight i * (∑ γ : Fin d, S.vel i γ * v γ) *
            (∑ α : Fin d, S.vel i α * (-dx * ∑ β : Fin d, M α β * S.vel i β))
        = (∑ γ : Fin d, S.weight i * S.vel i γ * v γ) *
            (∑ α : Fin d, S.vel i α * (-dx * ∑ β : Fin d, M α β * S.vel i β)) := by
          rw [hleft]
      _ = ∑ γ : Fin d, (S.weight i * S.vel i γ * v γ) *
            (∑ α : Fin d, S.vel i α * (-dx * ∑ β : Fin d, M α β * S.vel i β)) :=
          Finset.sum_mul ..
      _ = ∑ γ : Fin d, ∑ α : Fin d, ∑ β : Fin d,
            (S.weight i * S.vel i γ * v γ) * (S.vel i α * (-dx * (M α β * S.vel i β))) := by
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          simp only [Finset.mul_sum]
      _ = (-dx) * ∑ γ : Fin d, ∑ α : Fin d, ∑ β : Fin d,
            (v γ * M α β) * (S.weight i * S.vel i γ * S.vel i α * S.vel i β) := by
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun α _ ↦
            Finset.sum_congr rfl fun β _ ↦ by ring
  simp_rw [hexp, ← Finset.mul_sum]; rw [Finset.sum_comm]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun γ _ ↦ ?_)
  rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun α _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun β _ ↦ ?_
  rw [← Finset.mul_sum, sum_weight_mul_vel_three, mul_zero]

private lemma sum_affine_quad_inner_sq {d Q : ℕ} (S : LatticeStencil d Q) [IsIsotropicStencil S]
    (M : Fin d → Fin d → ℝ) (dx : ℝ) :
    ∑ i : Fin Q, S.weight i * ⟪S.vel i, affinePert S M dx i⟫_ℝ ^ 2 =
      (1 / 9) * dx ^ 2 *
        ((∑ α : Fin d, M α α) ^ 2 + (∑ α : Fin d, ∑ β : Fin d, M α β ^ 2) +
          ∑ α : Fin d, ∑ β : Fin d, M α β * M β α) := by
  have h1 : ∀ i : Fin Q, ⟪S.vel i, affinePert S M dx i⟫_ℝ =
      (-dx) * ∑ α : Fin d, ∑ β : Fin d, M α β * (S.vel i α * S.vel i β) := fun i ↦ by
    rw [inner_euclid_eq_sum]; simp only [affinePert, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring
  have hexp : ∀ i : Fin Q, S.weight i * ⟪S.vel i, affinePert S M dx i⟫_ℝ ^ 2 =
      dx ^ 2 * ∑ α : Fin d, ∑ β : Fin d, ∑ γ : Fin d, ∑ η : Fin d,
        (M α β * M γ η) *
          (S.weight i * S.vel i α * S.vel i β * S.vel i γ * S.vel i η) := fun i ↦ by
    rw [h1 i, sq]; simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦
      Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun η _ ↦ by ring
  simp_rw [hexp, ← Finset.mul_sum]
  have hswap1 : ∀ α : Fin d,
      (∑ i : Fin Q, ∑ β : Fin d, ∑ γ : Fin d, ∑ η : Fin d,
        (M α β * M γ η) * (S.weight i * S.vel i α * S.vel i β * S.vel i γ * S.vel i η)) =
      ∑ β : Fin d, ∑ γ : Fin d, ∑ η : Fin d, (M α β * M γ η) *
        (∑ i : Fin Q, S.weight i * S.vel i α * S.vel i β * S.vel i γ * S.vel i η) := fun α ↦ by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun η _ ↦ by rw [← Finset.mul_sum]
  have hsplit : ∀ α β γ η : Fin d,
      (M α β * M γ η) * (((if α = β ∧ γ = η then (1 : ℝ) else 0) +
        (if α = γ ∧ β = η then 1 else 0) + (if α = η ∧ β = γ then 1 else 0)) / 9) =
      (1 / 9) * ((if α = β ∧ γ = η then M α β * M γ η else 0) +
        (if α = γ ∧ β = η then M α β * M γ η else 0) +
        (if α = η ∧ β = γ then M α β * M γ η else 0)) := fun _ _ _ _ ↦ by split_ifs <;> ring
  have hA : (∑ α : Fin d, ∑ β : Fin d, ∑ γ : Fin d, ∑ η : Fin d,
      if α = β ∧ γ = η then M α β * M γ η else 0) = (∑ α : Fin d, M α α) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.sum_eq_single α (fun β _ hne ↦ by simp [hne.symm]) (by simp)]
    simp only [true_and]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [Finset.sum_eq_single γ (fun η _ hne ↦ by simp [hne.symm]) (by simp)]; simp
  have hB : (∑ α : Fin d, ∑ β : Fin d, ∑ γ : Fin d, ∑ η : Fin d,
      if α = γ ∧ β = η then M α β * M γ η else 0) = ∑ α : Fin d, ∑ β : Fin d, M α β ^ 2 := by
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Finset.sum_eq_single α (fun γ _ hne ↦ by simp [hne.symm]) (by simp),
      Finset.sum_eq_single β (fun η _ hne ↦ by simp [hne.symm]) (by simp)]; simp [sq]
  have hC : (∑ α : Fin d, ∑ β : Fin d, ∑ γ : Fin d, ∑ η : Fin d,
      if α = η ∧ β = γ then M α β * M γ η else 0) =
      ∑ α : Fin d, ∑ β : Fin d, M α β * M β α := by
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Finset.sum_eq_single β (fun γ _ hne ↦ by simp [hne.symm]) (by simp),
      Finset.sum_eq_single α (fun η _ hne ↦ by simp [hne.symm]) (by simp)]; simp
  have hmain : (∑ i : Fin Q, ∑ α : Fin d, ∑ β : Fin d, ∑ γ : Fin d, ∑ η : Fin d,
      (M α β * M γ η) * (S.weight i * S.vel i α * S.vel i β * S.vel i γ * S.vel i η)) =
      (1 / 9) * ((∑ α : Fin d, M α α) ^ 2 + (∑ α : Fin d, ∑ β : Fin d, M α β ^ 2) +
        ∑ α : Fin d, ∑ β : Fin d, M α β * M β α) := by
    rw [Finset.sum_comm]
    simp_rw [hswap1, sum_weight_mul_vel_four, hsplit, ← Finset.mul_sum, Finset.sum_add_distrib,
      hA, hB, hC]
  rw [hmain]; ring

private lemma sum_affine_norm_sq {d Q : ℕ} (S : LatticeStencil d Q) [IsIsotropicStencil S]
    (M : Fin d → Fin d → ℝ) (dx : ℝ) :
    ∑ i : Fin Q, S.weight i * ‖affinePert S M dx i‖ ^ 2 =
      (1 / 3) * dx ^ 2 * ∑ α : Fin d, ∑ β : Fin d, M α β ^ 2 := by
  have hexp : ∀ i : Fin Q, S.weight i * ‖affinePert S M dx i‖ ^ 2 =
      dx ^ 2 * ∑ α : Fin d, ∑ β : Fin d, ∑ γ : Fin d,
        (M α β * M α γ) * (S.weight i * S.vel i β * S.vel i γ) := fun i ↦ by
    rw [← real_inner_self_eq_norm_sq, inner_euclid_eq_sum]
    simp only [affinePert, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦
      Finset.sum_congr rfl fun γ _ ↦ by ring
  simp_rw [hexp, ← Finset.mul_sum]
  have hswap : ∀ α : Fin d,
      (∑ i : Fin Q, ∑ β : Fin d, ∑ γ : Fin d,
        (M α β * M α γ) * (S.weight i * S.vel i β * S.vel i γ)) =
      ∑ β : Fin d, ∑ γ : Fin d,
        (M α β * M α γ) * (∑ i : Fin Q, S.weight i * S.vel i β * S.vel i γ) := fun α ↦ by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun γ _ ↦ by rw [← Finset.mul_sum]
  have hmain : (∑ i : Fin Q, ∑ α : Fin d, ∑ β : Fin d, ∑ γ : Fin d,
      (M α β * M α γ) * (S.weight i * S.vel i β * S.vel i γ)) =
      (1 / 3) * ∑ α : Fin d, ∑ β : Fin d, M α β ^ 2 := by
    rw [Finset.sum_comm]
    simp_rw [hswap, sum_weight_mul_vel_mul_vel]
    simp [Finset.mul_sum, sq, mul_comm]
  rw [hmain]; ring

private lemma sum_affine_vel_pert_zero {d Q : ℕ} (S : LatticeStencil d Q) [IsIsotropicStencil S]
    (M : Fin d → Fin d → ℝ) (v : EuclideanSpace ℝ (Fin d)) (dx : ℝ) :
    ∑ i : Fin Q, S.weight i * ⟪v, affinePert S M dx i⟫_ℝ = 0 := by
  have hexp : ∀ i : Fin Q, S.weight i * ⟪v, affinePert S M dx i⟫_ℝ =
      (-dx) * ∑ α : Fin d, ∑ β : Fin d, (v α * M α β) * (S.weight i * S.vel i β) := fun i ↦ by
    rw [inner_euclid_eq_sum]; simp only [affinePert, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring
  simp_rw [hexp, ← Finset.mul_sum]; rw [Finset.sum_comm]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun α _ ↦ ?_)
  rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun β _ ↦ ?_
  rw [← Finset.mul_sum, sum_weight_mul_vel, mul_zero]

/-- Exact LKS density update formula for spatially uniform density `ρ₀` and any affine velocity
field `u(y, s) = u₀ + L y`:
`ρ_next(x, t) = ρ₀ + ((2/3) Δx A - Δx) tr(M) + (1/2) Δx² (tr(M)² + tr(M²))`,
where `M_{αβ} = (L e_β)_α`. -/
theorem lksUpdateDensity_affine {d Q : ℕ} (S : LatticeStencil d Q) [IsIsotropicStencil S]
    (ρ₀ : ℝ) (u₀ : EuclideanSpace ℝ (Fin d))
    (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (dx dt A : ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    let M : Fin d → Fin d → ℝ := fun α β ↦ L (EuclideanSpace.single β 1) α
    lksUpdateDensity S (fun _ _ ↦ ρ₀) (fun y _ ↦ u₀ + L y) dx dt A x t =
      ρ₀ + ((2 / 3) * dx * A - dx) * (∑ α : Fin d, M α α) +
        (1 / 2) * dx ^ 2 *
          ((∑ α : Fin d, M α α) ^ 2 + ∑ α : Fin d, ∑ β : Fin d, M α β * M β α) := by
  intro M
  let v : EuclideanSpace ℝ (Fin d) := u₀ + L x
  have huShift : ∀ i : Fin Q, u₀ + L (x - dx • S.vel i) = v + affinePert S M dx i := fun i ↦ by
    ext α
    simp only [v, affinePert, PiLp.add_apply, map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul]
    rw [linearMap_apply_eq_sum, linearMap_apply_eq_sum]; ring
  have hexp : ∀ i : Fin Q,
      lksHydroEq S ρ₀ (u₀ + L (x - dx • S.vel i))
        (symVelGrad (fun z ↦ u₀ + L z) (x - dx • S.vel i)) dx A i =
      lksHydroEq S ρ₀ v (fun α β ↦ M α β + M β α) dx A i +
        3 * (S.weight i * ⟪S.vel i, affinePert S M dx i⟫_ℝ) +
        9 * (S.weight i * ⟪S.vel i, v⟫_ℝ * ⟪S.vel i, affinePert S M dx i⟫_ℝ) -
        3 * (S.weight i * ⟪v, affinePert S M dx i⟫_ℝ) +
        (9 / 2) * (S.weight i * ⟪S.vel i, affinePert S M dx i⟫_ℝ ^ 2) -
        (3 / 2) * (S.weight i * ‖affinePert S M dx i‖ ^ 2) := fun i ↦ by
    have hgrad : symVelGrad (fun z ↦ u₀ + L z) (x - dx • S.vel i) =
        fun α β ↦ M α β + M β α := by
      ext α β; rw [symVelGrad_def, coordPartial_affine, coordPartial_affine]
    rw [huShift i, hgrad, lksHydroEq_def, lksHydroEq_def, lbmHydroEq_def, lbmHydroEq_def,
      inner_add_right, norm_add_sq_real]; ring
  rw [lksUpdateDensity_def]
  simp only [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_lksHydroEq, sum_affine_linear_term, sum_affine_cross_inner_zero,
    sum_affine_vel_pert_zero, sum_affine_quad_inner_sq, sum_affine_norm_sq]
  simp only [← two_mul]; ring

/-- For spatially uniform density `ρ₀` and any affine velocity field `u(y) = u₀ + L y` with
`tr(M) = 0` and `tr(M²) = 0` (such as any shear flow), `lksUpdateDensity` equals `ρ₀`. -/
theorem lksUpdateDensity_affine_eq_of_trace_eq_zero {d Q : ℕ} (S : LatticeStencil d Q)
    [IsIsotropicStencil S] (ρ₀ : ℝ) (u₀ : EuclideanSpace ℝ (Fin d))
    (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (hdiv : ∑ α : Fin d, L (EuclideanSpace.single α 1) α = 0)
    (htr2 : ∑ α : Fin d, ∑ β : Fin d,
      L (EuclideanSpace.single β 1) α * L (EuclideanSpace.single α 1) β = 0)
    (dx dt A : ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    lksUpdateDensity S (fun _ _ ↦ ρ₀) (fun y _ ↦ u₀ + L y) dx dt A x t = ρ₀ := by
  rw [lksUpdateDensity_affine]; simp [hdiv, htr2]

private lemma lksUpdateDensity_linear2D {Q : ℕ} (S : LatticeStencil 2 Q) [IsIsotropicStencil S]
    (ρ₀ a b c e dx dt A : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    lksUpdateDensity S (fun _ _ ↦ ρ₀)
      (fun y _ ↦ WithLp.toLp 2 ![a * y 0 + b * y 1, c * y 0 + e * y 1]) dx dt A x t =
      ρ₀ + ((2 / 3) * dx * A - dx) * (a + e) +
        (1 / 2) * dx ^ 2 * ((a + e) ^ 2 + (a * a + b * c + c * b + e * e)) := by
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun y ↦ WithLp.toLp 2 ![a * y 0 + b * y 1, c * y 0 + e * y 1]
      map_add' := fun y z ↦ by ext α; fin_cases α <;> simp <;> ring
      map_smul' := fun s y ↦ by ext α; fin_cases α <;> simp <;> ring }
  have hfun : (fun (y : EuclideanSpace ℝ (Fin 2)) (_ : ℝ) ↦
      (WithLp.toLp 2 ![a * y 0 + b * y 1, c * y 0 + e * y 1] : EuclideanSpace ℝ (Fin 2))) =
      fun y _ ↦ (0 : EuclideanSpace ℝ (Fin 2)) + L y := by ext y s α; simp [L]
  rw [hfun, lksUpdateDensity_affine]
  have h1 : ∑ α : Fin 2, L (EuclideanSpace.single α 1) α = a + e := by
    rw [Fin.sum_univ_two]; simp [L]
  have h2 : ∑ α : Fin 2, ∑ β : Fin 2,
      L (EuclideanSpace.single β 1) α * L (EuclideanSpace.single α 1) β =
      a * a + b * c + c * b + e * e := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; simp [L]; ring
  rw [h1, h2]

/-- Uniform 2D shear flow `u(x, y) = (k y, 0)` with spatially uniform density `ρ₀` leaves
`lksUpdateDensity` equal to `ρ₀` identically for every fourth-order isotropic 2D stencil. -/
theorem lksUpdateDensity_shearFlow2D {Q : ℕ} (S : LatticeStencil 2 Q) [IsIsotropicStencil S]
    (ρ₀ k dx dt A : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    lksUpdateDensity S (fun _ _ ↦ ρ₀) (fun y _ ↦ WithLp.toLp 2 ![k * y 1, 0]) dx dt A x t =
      ρ₀ := by
  have hfun : (fun (y : EuclideanSpace ℝ (Fin 2)) (_ : ℝ) ↦
      (WithLp.toLp 2 ![k * y 1, 0] : EuclideanSpace ℝ (Fin 2))) =
      fun y _ ↦ WithLp.toLp 2 ![0 * y 0 + k * y 1, 0 * y 0 + 0 * y 1] := by
    ext y s α; fin_cases α <;> simp
  rw [hfun, lksUpdateDensity_linear2D]; ring

/-- Sharpness witness for `lksUpdateDensity_affine`: 2D solid-body rotation `u(x, y) = (-y, x)`
is divergence-free (`tr(M) = 0`) yet has `tr(M²) = -2`, yielding `ρ₀ - Δx²`. -/
theorem lksUpdateDensity_rotation2D {Q : ℕ} (S : LatticeStencil 2 Q) [IsIsotropicStencil S]
    (ρ₀ dx dt A : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    lksUpdateDensity S (fun _ _ ↦ ρ₀) (fun y _ ↦ WithLp.toLp 2 ![-y 1, y 0]) dx dt A x t =
      ρ₀ - dx ^ 2 := by
  have hfun : (fun (y : EuclideanSpace ℝ (Fin 2)) (_ : ℝ) ↦
      (WithLp.toLp 2 ![-y 1, y 0] : EuclideanSpace ℝ (Fin 2))) =
      fun y _ ↦ WithLp.toLp 2 ![0 * y 0 + (-1) * y 1, 1 * y 0 + 0 * y 1] := by
    ext y s α; fin_cases α <;> simp
  rw [hfun, lksUpdateDensity_linear2D]; ring

/-- D2Q9 lattice weights matching Eq. `eq:D2Q9w`: `4/9` for `i = 0`, `1/9` for `i ∈ {1,2,3,4}`,
and `1/36` for `i ∈ {5,6,7,8}`. -/
theorem d2q9_weights_paper (i : Fin 9) :
    d2q9.weight i =
      if i = 0 then 4 / 9
      else if i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 then 1 / 9 else 1 / 36 := by
  fin_cases i <;> simp [d2q9_weight_apply]

end LKSUpdate

/-! ### 4. Discrete-Velocity Boltzmann Equations (Appendix A) -/

section DiscreteVelocityBoltzmann

/-- Hydrodynamic discrete-velocity Boltzmann equation (Eq. `eq:boltzmanf`) at `(x, t)`:
`ε_f ≠ 0`, `f_i` is differentiable in time and space, and
`Sh ∂_t f_i + ∑ α, c_{iα} ∂_α f_i = -(1 / ε_f)(f_i - f_i^{eq}) + F_i`. -/
def SatisfiesDVBEHydroAt {d Q : ℕ} (S : LatticeStencil d Q)
    (f feq : Fin Q → EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (α : EuclideanSpace ℝ (Fin d) → ℝ)
    (u G : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (Sh εf dx : ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : Prop :=
  εf ≠ 0 ∧ ∀ i : Fin Q,
    DifferentiableAt ℝ (fun s ↦ f i x s) t ∧ DifferentiableAt ℝ (fun y ↦ f i y t) x ∧
    Sh * deriv (fun s ↦ f i x s) t +
        ∑ β : Fin d, S.vel i β * coordPartial (fun y ↦ f i y t) β x =
      -(1 / εf) * (f i x t - feq i x t) + lbmHydroForceTerm S dx (α x) (u x t) (G x t) i

theorem satisfiesDVBEHydroAt_def {d Q : ℕ} (S : LatticeStencil d Q)
    (f feq : Fin Q → EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (α : EuclideanSpace ℝ (Fin d) → ℝ)
    (u G : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (Sh εf dx : ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    SatisfiesDVBEHydroAt S f feq α u G Sh εf dx x t ↔
      εf ≠ 0 ∧ ∀ i : Fin Q,
        DifferentiableAt ℝ (fun s ↦ f i x s) t ∧ DifferentiableAt ℝ (fun y ↦ f i y t) x ∧
        Sh * deriv (fun s ↦ f i x s) t +
            ∑ β : Fin d, S.vel i β * coordPartial (fun y ↦ f i y t) β x =
          -(1 / εf) * (f i x t - feq i x t) +
            lbmHydroForceTerm S dx (α x) (u x t) (G x t) i := Iff.rfl

/-- Thermal discrete-velocity Boltzmann equation (Eq. `eq:boltzmang`) at `(x, t)`:
`ε_g ≠ 0`, `g_i` is differentiable in time and space, and
`Sh ∂_t g_i + ∑ α, c_{iα} ∂_α g_i = -(1 / ε_g)(g_i - g_i^{eq}) + Δx w_i Q`. -/
def SatisfiesDVBEThermalAt {d Q : ℕ} (S : LatticeStencil d Q)
    (g geq : Fin Q → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (Qsrc : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (Sh εg dx : ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : Prop :=
  εg ≠ 0 ∧ ∀ i : Fin Q,
    DifferentiableAt ℝ (fun s ↦ g i x s) t ∧ DifferentiableAt ℝ (fun y ↦ g i y t) x ∧
    Sh * deriv (fun s ↦ g i x s) t +
        ∑ β : Fin d, S.vel i β * coordPartial (fun y ↦ g i y t) β x =
      -(1 / εg) * (g i x t - geq i x t) + dx * S.weight i * Qsrc x t

theorem satisfiesDVBEThermalAt_def {d Q : ℕ} (S : LatticeStencil d Q)
    (g geq : Fin Q → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (Qsrc : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (Sh εg dx : ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    SatisfiesDVBEThermalAt S g geq Qsrc Sh εg dx x t ↔
      εg ≠ 0 ∧ ∀ i : Fin Q,
        DifferentiableAt ℝ (fun s ↦ g i x s) t ∧ DifferentiableAt ℝ (fun y ↦ g i y t) x ∧
        Sh * deriv (fun s ↦ g i x s) t +
            ∑ β : Fin d, S.vel i β * coordPartial (fun y ↦ g i y t) β x =
          -(1 / εg) * (g i x t - geq i x t) + dx * S.weight i * Qsrc x t := Iff.rfl

/-- Relaxation parameter equivalence (Appendix A, line 982): for `Δx ≠ 0`, `τ = ε / Δx = 1`
if and only if `ε = Δx`. -/
theorem tau_eq_eps_div_dx_one_iff {dx : ℝ} (hdx : dx ≠ 0) (ε : ℝ) :
    ε / dx = 1 ↔ ε = dx := div_eq_one_iff_eq hdx

/-- Constant LKS equilibrium distributions satisfy `SatisfiesDVBEHydroAt` whenever the Brinkman
drag balances the body force (`α(x) • u₀ = G(x, t)`) and `ε_f ≠ 0`. -/
theorem satisfiesDVBEHydroAt_const_lksHydroEq {d Q : ℕ} (S : LatticeStencil d Q)
    (ρ₀ : ℝ) (u₀ : EuclideanSpace ℝ (Fin d)) (α : EuclideanSpace ℝ (Fin d) → ℝ)
    (G : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (Sh : ℝ) {εf : ℝ} (hε : εf ≠ 0) (dx A : ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (hbal : α x • u₀ = G x t) :
    let feq : Fin Q → EuclideanSpace ℝ (Fin d) → ℝ → ℝ :=
      fun i _ _ ↦ lksHydroEq S ρ₀ u₀ 0 dx A i
    SatisfiesDVBEHydroAt S feq feq α (fun _ _ ↦ u₀) G Sh εf dx x t := by
  intro feq; refine ⟨hε, fun i ↦ ⟨differentiableAt_const _, differentiableAt_const _, ?_⟩⟩
  simp [feq, lbmHydroForceTerm_def, hbal]

/-- Constant LKS thermal equilibrium distributions satisfy `SatisfiesDVBEThermalAt` when the
heat source vanishes (`Q(x, t) = 0`) and `ε_g ≠ 0`. -/
theorem satisfiesDVBEThermalAt_const_lksThermalEq {d Q : ℕ} (S : LatticeStencil d Q)
    (T₀ : ℝ) (u₀ : EuclideanSpace ℝ (Fin d)) (Sh : ℝ) {εg : ℝ} (hε : εg ≠ 0) (dx B : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    let geq : Fin Q → EuclideanSpace ℝ (Fin d) → ℝ → ℝ :=
      fun i _ _ ↦ lksThermalEq S T₀ u₀ 0 dx B i
    SatisfiesDVBEThermalAt S geq geq (fun _ _ ↦ 0) Sh εg dx x t := by
  intro geq; refine ⟨hε, fun i ↦ ⟨differentiableAt_const _, differentiableAt_const _, ?_⟩⟩
  simp [geq]

/-- Summing `SatisfiesDVBEHydroAt` over `i : Fin Q` when `∑ i, f_i^{eq} = ∑ i, f_i` eliminates
collision and forcing terms on any isotropic stencil, yielding discrete mass conservation. -/
theorem macroDensity_dvbe_balance {d Q : ℕ} (S : LatticeStencil d Q) [IsIsotropicStencil S]
    {f feq : Fin Q → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {α : EuclideanSpace ℝ (Fin d) → ℝ}
    {u G : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {Sh εf dx : ℝ} {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hdvbe : SatisfiesDVBEHydroAt S f feq α u G Sh εf dx x t)
    (hcons : ∑ i : Fin Q, feq i x t = ∑ i : Fin Q, f i x t) :
    Sh * (∑ i : Fin Q, deriv (fun s ↦ f i x s) t) +
      ∑ β : Fin d, ∑ i : Fin Q, S.vel i β * coordPartial (fun y ↦ f i y t) β x = 0 := by
  have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ (hdvbe.2 i).2.2
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm (s := Finset.univ)
    (t := Finset.univ)] at hsum
  rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcol : ∑ i : Fin Q, (f i x t - feq i x t) = 0 := by
    rw [Finset.sum_sub_distrib, hcons, sub_self]
  have hfrc : ∑ i : Fin Q, lbmHydroForceTerm S dx (α x) (u x t) (G x t) i = 0 := by
    have hexp : ∀ i : Fin Q, lbmHydroForceTerm S dx (α x) (u x t) (G x t) i =
        (-3 * dx) * (S.weight i * ⟪S.vel i, α x • u x t⟫_ℝ) +
          (3 * dx) * (S.weight i * ⟪S.vel i, G x t⟫_ℝ) := fun i ↦ by
      rw [lbmHydroForceTerm_def]; ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, sum_weight_mul_inner_iso]; ring
  rw [hcol, mul_zero, hfrc, add_zero]

/-- Summing `SatisfiesDVBEThermalAt` over `i : Fin Q` when `∑ i, g_i^{eq} = ∑ i, g_i` yields the
exact weighted heat-source balance `Δx Q(x, t)` on any isotropic stencil. -/
theorem macroTemp_dvbe_balance {d Q : ℕ} (S : LatticeStencil d Q) [IsIsotropicStencil S]
    {g geq : Fin Q → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {Qsrc : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {Sh εg dx : ℝ} {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hdvbe : SatisfiesDVBEThermalAt S g geq Qsrc Sh εg dx x t)
    (hcons : ∑ i : Fin Q, geq i x t = ∑ i : Fin Q, g i x t) :
    Sh * (∑ i : Fin Q, deriv (fun s ↦ g i x s) t) +
      ∑ β : Fin d, ∑ i : Fin Q, S.vel i β * coordPartial (fun y ↦ g i y t) β x =
        dx * Qsrc x t := by
  have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ (hdvbe.2 i).2.2
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm (s := Finset.univ)
    (t := Finset.univ)] at hsum
  rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcol : ∑ i : Fin Q, (g i x t - geq i x t) = 0 := by
    rw [Finset.sum_sub_distrib, hcons, sub_self]
  have hsrc : ∑ i : Fin Q, dx * S.weight i * Qsrc x t = dx * Qsrc x t := by
    have hexp : ∀ i : Fin Q, dx * S.weight i * Qsrc x t = (dx * Qsrc x t) * S.weight i :=
      fun i ↦ by ring
    simp_rw [hexp, ← Finset.mul_sum, sum_weight, mul_one]
  rw [hcol, mul_zero, zero_add, hsrc]

end DiscreteVelocityBoltzmann

end Papers.arxiv_2411_03090

end
