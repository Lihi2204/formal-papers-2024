module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Lampert, Hendrik Ranocha,
   "Structure-Preserving Numerical Methods for Two Nonlinear Systems of Dispersive Wave
   Equations", arXiv:2402.16669, https://arxiv.org/abs/2402.16669, DOI:
   https://doi.org/10.1007/s44207-025-00006-3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Continuous Dispersive Shallow Water Models

Formalization of Section 2 (`sect:dispersive-swe-models`) of Joshua Lampert and Hendrik Ranocha,
*Structure-Preserving Numerical Methods for Two Nonlinear Systems of Dispersive Wave Equations*
(`arXiv:2402.16669v2`, DOI `10.1007/s44207-025-00006-3`), under standard Lean axioms.

## Main declarations

- **Classical 1D SWEs (Section 2)**:
  `IsAdmissibleSweState`, `sweDepth`, `sweDischarge`, `sweVelocity`, `sweTotalHeight`,
  `sweFlux`, `sweSourceCoeff`, `sweSource`, `sweEntropy`, `sweEntropyFlux`,
  `swePrimitiveEntropy`, `sweEntropyVars`, `sweEntropy_sub_primitiveEntropy`,
  `swe_entropy_flux_compatibility`, `swe_entropy_source_vanishes`,
  `swe_smooth_entropy_balance_law`, `swe_lake_at_rest`.
- **BBM-BBM system with variable topography (Section 2.1)**:
  `bbmBbmFlux1`, `bbmBbmFlux2`, `bbmBbmMassResidual`, `bbmBbmMomentumResidual`,
  `bbmBbmEnergyDensity`, `bbmBbmEnergyFlux`, `bbmBbm_energy_conservation_law`,
  `sech`, `bbmBbmSolitonSpeed`, `bbmBbmSolitonPhase`, `bbmBbmSolitonEta`,
  `bbmBbmSolitonVel`, `bbmBbmSoliton_solves_bbmBbm`,
  `bbmBbmDispersionFreq`, `bbmBbmNormalizedPhaseSpeed`, `eulerNormalizedPhaseSpeed`,
  `bbmBbmNormalizedPhaseSpeed_pos`, `bbmBbmNormalizedPhaseSpeed_le_one`.
- **Svärd-Kalisch dispersive model (Section 2.2)**:
  `skParamSet1`, `skParamSet2`, `skParamSet3`, `skParamSet4`, `skParamSet5`,
  `skDimCoeffAlpha`, `skDimCoeffBeta`, `skDimCoeffGamma`,
  `IsSkVarCoeffAlpha`, `skVarCoeffBeta`, `skVarCoeffGamma`,
  `skModifiedEntropy`, `skDispersiveFluxAlpha`, `skDispersiveFluxBeta`,
  `skDispersiveFluxGamma`, `skModifiedEntropyFlux`,
  `skDispersiveSourceAlpha`, `skDispersiveSourceBeta`, `skDispersiveSourceGamma`,
  `svaerd_kalisch_entropy_balance_law`, `skDispersiveSourceAlphaLiteral`,
  `not_svaerd_kalisch_entropy_balance_law_literal_paper_formula`.

## Source correspondence

- Equations `(2.1)`–`(2.9)` (Section 2): classical 1D shallow water equations in conservative
  and primitive variables, partial entropy pair `(U, F)`, entropy variables, and lake-at-rest.
- Equations `(2.10)`–`(2.16)` (Section 2.1): constant- and variable-bathymetry BBM-BBM
  equations, analytical solitary wave solution, total energy conservation, and dispersion
  relations compared with the Euler dispersion relation.
- Equations `(2.17)`–`(2.25)` and Theorem `2.1` (`th:entropy-cons-SK`, Section 2.2):
  Svärd-Kalisch dispersive model, parameter sets 1–5, variable-depth coefficients, entropy
  balance law, and modified entropy conservation.

## Formalization Notes

- In Theorem `th:entropy-cons-SK` (`dispersive_SWE.tex`, line 333) and in the definition of
  $F_\alpha$ (line 351), the middle term of $M_\alpha$ (respectively $F_\alpha$) is printed as
  $-\frac{1}{2} g (\hat{\alpha} (h + b)_x^2)_x$ (respectively
  $-\frac{1}{2} g \hat{\alpha} (h + b)_x^2$), missing the square on $\hat{\alpha}$ and
  parentheses around $(h + b)_x$; the true identity uses
  $-\frac{1}{2} g ((\hat{\alpha} (h + b)_x)^2)_x$. Both the corrected theorem
  (`svaerd_kalisch_entropy_balance_law`) and a genuine smooth solution counterexample to the
  unparenthesized literal formula (`not_svaerd_kalisch_entropy_balance_law_literal_paper_formula`)
  are formalized below.
-/

public section

namespace Papers.arxiv_2402_16669

noncomputable section

private theorem hasDerivAt_const_add_id (a x : ℝ) : HasDerivAt (fun y : ℝ ↦ a + y) 1 x := by
  simpa using (hasDerivAt_const x a).fun_add (hasDerivAt_id x)

private theorem hasDerivAt_affine (a b x : ℝ) : HasDerivAt (fun y : ℝ ↦ a * y + b) a x := by
  simpa using ((hasDerivAt_id x).const_mul a).add_const b

/-! ### Classical 1D Shallow Water Equations -/

/-- Admissible state set $\mathcal{U} = \{(u_1, u_2)^T \in \mathbb{R}^2 \mid u_1 > 0\}$. -/
@[expose] def IsAdmissibleSweState (u : ℝ × ℝ) : Prop := 0 < u.1
theorem IsAdmissibleSweState_def : IsAdmissibleSweState = fun u ↦ 0 < u.1 := rfl
@[simp, grind =]
theorem IsAdmissibleSweState_iff (u : ℝ × ℝ) : IsAdmissibleSweState u ↔ 0 < u.1 := Iff.rfl

/-- Water height $h = u_1$. -/
@[expose] def sweDepth (u : ℝ × ℝ) : ℝ := u.1
theorem sweDepth_def : sweDepth = fun u ↦ u.1 := rfl
@[simp, grind =] theorem sweDepth_apply (u : ℝ × ℝ) : sweDepth u = u.1 := rfl

/-- Discharge (momentum) $P = u_2 = h v$. -/
@[expose] def sweDischarge (u : ℝ × ℝ) : ℝ := u.2
theorem sweDischarge_def : sweDischarge = fun u ↦ u.2 := rfl
@[simp, grind =] theorem sweDischarge_apply (u : ℝ × ℝ) : sweDischarge u = u.2 := rfl

/-- Fluid velocity $v = P / h = u_2 / u_1$. -/
@[expose] def sweVelocity (u : ℝ × ℝ) : ℝ := u.2 / u.1
theorem sweVelocity_def : sweVelocity = fun u ↦ u.2 / u.1 := rfl
@[simp, grind =] theorem sweVelocity_apply (u : ℝ × ℝ) : sweVelocity u = u.2 / u.1 := rfl

/-- Total water height $\eta = h + b = u_1 + b$. -/
@[expose] def sweTotalHeight (b : ℝ) (u : ℝ × ℝ) : ℝ := u.1 + b
theorem sweTotalHeight_def : sweTotalHeight = fun b u ↦ u.1 + b := rfl
@[simp, grind =] theorem sweTotalHeight_apply (b : ℝ) (u : ℝ × ℝ) :
    sweTotalHeight b u = u.1 + b := rfl

/-- Conservative flux $\bm{f}(\bm{u}) = (u_2, \frac{1}{2} g u_1^2 + u_2^2 / u_1)^T$. -/
@[expose] def sweFlux (g : ℝ) (u : ℝ × ℝ) : ℝ × ℝ := (u.2, g * u.1 ^ 2 / 2 + u.2 ^ 2 / u.1)
theorem sweFlux_def : sweFlux = fun g u ↦ (u.2, g * u.1 ^ 2 / 2 + u.2 ^ 2 / u.1) := rfl
@[simp, grind =] theorem sweFlux_apply (g : ℝ) (u : ℝ × ℝ) :
    sweFlux g u = (u.2, g * u.1 ^ 2 / 2 + u.2 ^ 2 / u.1) := rfl

/-- Bathymetry coupling vector $\bm{g}(\bm{u}, z) = (0, u_1)^T$ with $z = g b$. -/
@[expose] def sweSourceCoeff (u : ℝ × ℝ) : ℝ × ℝ := (0, u.1)
theorem sweSourceCoeff_def : sweSourceCoeff = fun u ↦ (0, u.1) := rfl
@[simp, grind =] theorem sweSourceCoeff_apply (u : ℝ × ℝ) : sweSourceCoeff u = (0, u.1) := rfl

/-- Bathymetry source term $\bm{s}(\bm{u}, z) = (0, -g u_1 b_x)^T$. -/
@[expose] def sweSource (g : ℝ) (u : ℝ × ℝ) (bx : ℝ) : ℝ × ℝ := (0, -g * u.1 * bx)
theorem sweSource_def : sweSource = fun g u bx ↦ (0, -g * u.1 * bx) := rfl
@[simp, grind =] theorem sweSource_apply (g : ℝ) (u : ℝ × ℝ) (bx : ℝ) :
    sweSource g u bx = (0, -g * u.1 * bx) := rfl

/-- Partial mathematical entropy $U(\bm{u}, z) = \frac{1}{2}(u_2^2 / u_1 + g u_1^2) + g u_1 b$. -/
@[expose] def sweEntropy (g b : ℝ) (u : ℝ × ℝ) : ℝ :=
  (u.2 ^ 2 / u.1 + g * u.1 ^ 2) / 2 + g * u.1 * b
theorem sweEntropy_def :
    sweEntropy = fun g b u ↦ (u.2 ^ 2 / u.1 + g * u.1 ^ 2) / 2 + g * u.1 * b := rfl
@[simp, grind =] theorem sweEntropy_apply (g b : ℝ) (u : ℝ × ℝ) :
    sweEntropy g b u = (u.2 ^ 2 / u.1 + g * u.1 ^ 2) / 2 + g * u.1 * b := rfl

/-- Partial entropy flux $F(\bm{u}, z) = \frac{1}{2} u_2^3 / u_1^2 + g u_1 u_2 + g b u_2$. -/
@[expose] def sweEntropyFlux (g b : ℝ) (u : ℝ × ℝ) : ℝ :=
  u.2 ^ 3 / (2 * u.1 ^ 2) + g * u.1 * u.2 + g * b * u.2
theorem sweEntropyFlux_def :
    sweEntropyFlux = fun g b u ↦ u.2 ^ 3 / (2 * u.1 ^ 2) + g * u.1 * u.2 + g * b * u.2 := rfl
@[simp, grind =] theorem sweEntropyFlux_apply (g b : ℝ) (u : ℝ × ℝ) :
    sweEntropyFlux g b u = u.2 ^ 3 / (2 * u.1 ^ 2) + g * u.1 * u.2 + g * b * u.2 := rfl

/-- Primitive energy $U_{\mathrm{prim}}(\bm{q}, z) =
\frac{1}{2}(g \eta^2 + (\eta + (\eta_0 - b) - \eta_0) v^2)$. -/
@[expose] def swePrimitiveEntropy (g b η₀ : ℝ) (q : ℝ × ℝ) : ℝ :=
  (g * q.1 ^ 2 + (q.1 + (η₀ - b) - η₀) * q.2 ^ 2) / 2
theorem swePrimitiveEntropy_def :
    swePrimitiveEntropy =
      fun g b η₀ q ↦ (g * q.1 ^ 2 + (q.1 + (η₀ - b) - η₀) * q.2 ^ 2) / 2 := rfl
@[simp, grind =] theorem swePrimitiveEntropy_apply (g b η₀ : ℝ) (q : ℝ × ℝ) :
    swePrimitiveEntropy g b η₀ q = (g * q.1 ^ 2 + (q.1 + (η₀ - b) - η₀) * q.2 ^ 2) / 2 := rfl

/-- Entropy variables $\bm{w}(\bm{u}, z) = \nabla_u U(\bm{u}, z)$. -/
@[expose] def sweEntropyVars (g b : ℝ) (u : ℝ × ℝ) : ℝ × ℝ :=
  (g * (u.1 + b) - (u.2 / u.1) ^ 2 / 2, u.2 / u.1)
theorem sweEntropyVars_def :
    sweEntropyVars = fun g b u ↦ (g * (u.1 + b) - (u.2 / u.1) ^ 2 / 2, u.2 / u.1) := rfl
@[simp, grind =] theorem sweEntropyVars_apply (g b : ℝ) (u : ℝ × ℝ) :
    sweEntropyVars g b u = (g * (u.1 + b) - (u.2 / u.1) ^ 2 / 2, u.2 / u.1) := rfl

/-- Conservative and primitive SWE entropies differ by $\frac{1}{2} g b^2$. -/
theorem sweEntropy_sub_primitiveEntropy (g b η₀ : ℝ) {u : ℝ × ℝ} (hu : IsAdmissibleSweState u) :
    sweEntropy g b u =
      swePrimitiveEntropy g b η₀ (sweTotalHeight b u, sweVelocity u) - g * b ^ 2 / 2 := by
  have hne : u.1 ≠ 0 := hu.ne'
  simp only [sweEntropy_apply, swePrimitiveEntropy_apply, sweTotalHeight_apply, sweVelocity_apply]
  field_simp; ring

/-- Entropy-entropy flux compatibility $U_u(\bm{u}, z) \cdot \bm{f}'(\bm{u}) = F_u(\bm{u}, z)$. -/
theorem swe_entropy_flux_compatibility (g b : ℝ) {u : ℝ × ℝ} (hu : IsAdmissibleSweState u) :
    (sweEntropyVars g b u).1 * 0 +
      (sweEntropyVars g b u).2 * (g * u.1 - u.2 ^ 2 / u.1 ^ 2) =
      -(u.2 ^ 3 / u.1 ^ 3) + g * u.2 ∧
    (sweEntropyVars g b u).1 * 1 +
      (sweEntropyVars g b u).2 * (2 * u.2 / u.1) =
      3 * u.2 ^ 2 / (2 * u.1 ^ 2) + g * u.1 + g * b := by
  have hne : u.1 ≠ 0 := hu.ne'
  simp only [sweEntropyVars_apply]
  constructor <;> · field_simp; ring

/-- Vanishing of the entropy source residual $m(\bm{u}, z) = \bm{w} \cdot \bm{g} - F_z = 0$. -/
theorem swe_entropy_source_vanishes (g b : ℝ) {u : ℝ × ℝ} (hu : IsAdmissibleSweState u) :
    (sweEntropyVars g b u).1 * (sweSourceCoeff u).1 +
      (sweEntropyVars g b u).2 * (sweSourceCoeff u).2 - u.2 = 0 := by
  have hne : u.1 ≠ 0 := hu.ne'
  simp only [sweEntropyVars_apply, sweSourceCoeff_apply]
  field_simp; ring

/-- Smooth solutions of the 1D SWE balance law satisfy $U(\bm{u}, z)_t + F(\bm{u}, z)_x = 0$. -/
theorem swe_smooth_entropy_balance_law {h P : ℝ → ℝ → ℝ} {b : ℝ → ℝ} {g t x : ℝ}
    (hh : IsAdmissibleSweState (h t x, P t x))
    (hht : DifferentiableAt ℝ (fun τ ↦ h τ x) t) (hPt : DifferentiableAt ℝ (fun τ ↦ P τ x) t)
    (hhx : DifferentiableAt ℝ (fun ξ ↦ h t ξ) x) (hPx : DifferentiableAt ℝ (fun ξ ↦ P t ξ) x)
    (hbx : DifferentiableAt ℝ b x)
    (hmass : deriv (fun τ ↦ h τ x) t + deriv (fun ξ ↦ P t ξ) x = 0)
    (hmom : deriv (fun τ ↦ P τ x) t +
      deriv (fun ξ ↦ (sweFlux g (h t ξ, P t ξ)).2) x = -g * h t x * deriv b x) :
    deriv (fun τ ↦ sweEntropy g (b x) (h τ x, P τ x)) t +
      deriv (fun ξ ↦ sweEntropyFlux g (b ξ) (h t ξ, P t ξ)) x = 0 := by
  have hne : h t x ≠ 0 := hh.ne'
  have h2ne : 2 * h t x ^ 2 ≠ 0 := by positivity
  set ht := deriv (fun τ ↦ h τ x) t; set Pt := deriv (fun τ ↦ P τ x) t
  set hx := deriv (fun ξ ↦ h t ξ) x; set Px := deriv (fun ξ ↦ P t ξ) x
  set bx := deriv b x
  have hd_Ut : HasDerivAt (fun τ ↦ sweEntropy g (b x) (h τ x, P τ x))
      (((2 * P t x ^ 1 * Pt * h t x - P t x ^ 2 * ht) / h t x ^ 2 +
        g * (2 * h t x ^ 1 * ht)) / 2 + g * ht * b x) t :=
    ((((hPt.hasDerivAt.fun_pow 2).fun_div hht.hasDerivAt hne).fun_add
      ((hht.hasDerivAt.fun_pow 2).const_mul g)).div_const 2).fun_add
      ((hht.hasDerivAt.const_mul g).mul_const (b x))
  have hd_Fx : HasDerivAt (fun ξ ↦ sweEntropyFlux g (b ξ) (h t ξ, P t ξ))
      ((3 * P t x ^ 2 * Px * (2 * h t x ^ 2) -
        P t x ^ 3 * (2 * (2 * h t x ^ 1 * hx))) / (2 * h t x ^ 2) ^ 2 +
        (g * hx * P t x + g * h t x * Px) + (g * bx * P t x + g * b x * Px)) x :=
    ((((hPx.hasDerivAt.fun_pow 3).fun_div ((hhx.hasDerivAt.fun_pow 2).const_mul 2) h2ne).fun_add
      ((hhx.hasDerivAt.const_mul g).fun_mul hPx.hasDerivAt)).fun_add
      ((hbx.hasDerivAt.const_mul g).fun_mul hPx.hasDerivAt))
  have hd_f2x : HasDerivAt (fun ξ ↦ (sweFlux g (h t ξ, P t ξ)).2)
      (g * (2 * h t x ^ 1 * hx) / 2 +
        (2 * P t x ^ 1 * Px * h t x - P t x ^ 2 * hx) / h t x ^ 2) x :=
    (((hhx.hasDerivAt.fun_pow 2).const_mul g).div_const 2).fun_add
      ((hPx.hasDerivAt.fun_pow 2).fun_div hhx.hasDerivAt hne)
  rw [hd_Ut.deriv, hd_Fx.deriv]
  have hPt_eq : Pt = -(g * (2 * h t x ^ 1 * hx) / 2 +
      (2 * P t x ^ 1 * Px * h t x - P t x ^ 2 * hx) / h t x ^ 2) - g * h t x * bx := by
    have hmom' := hmom; rw [hd_f2x.deriv] at hmom'; linarith
  have hht_eq : ht = -Px := by linarith
  rw [hPt_eq, hht_eq]; field_simp; ring

/-- Lake-at-rest steady state: when $v = 0$ and $(h + b)_x = 0$, the SWE momentum flux
gradient balances the bathymetry source term. -/
theorem swe_lake_at_rest {h b : ℝ → ℝ} {g x : ℝ}
    (hhx : DifferentiableAt ℝ h x) (hbx : DifferentiableAt ℝ b x)
    (hstat : deriv (fun ξ ↦ h ξ + b ξ) x = 0) :
    deriv (fun ξ ↦ (sweFlux g (h ξ, 0)).2) x -
      (sweSource g (h x, 0) (deriv b x)).2 = 0 := by
  have hhb : deriv h x + deriv b x = 0 := by
    rw [← (hhx.hasDerivAt.fun_add hbx.hasDerivAt).deriv]; exact hstat
  have hd_f2 : HasDerivAt (fun ξ ↦ (sweFlux g (h ξ, 0)).2)
      (g * (2 * h x ^ 1 * deriv h x) / 2 + 0) x := by
    have h0 : HasDerivAt (fun ξ ↦ (0 : ℝ) ^ 2 / h ξ) 0 x := by
      have hconst : (fun ξ ↦ (0 : ℝ) ^ 2 / h ξ) = fun _ ↦ (0 : ℝ) := by ext; simp
      rw [hconst]; exact hasDerivAt_const x (0 : ℝ)
    exact (((hhx.hasDerivAt.fun_pow 2).const_mul g).div_const 2).fun_add h0
  rw [hd_f2.deriv, sweSource_apply]
  have hhx_eq : deriv h x = -deriv b x := by linarith
  rw [hhx_eq]; ring

/-! ### BBM-BBM Equations with Variable Topography -/

/-- First conservative flux $F_1 = (\eta + D) v - \frac{1}{6} D^2 \eta_{xt}$. -/
@[expose] def bbmBbmFlux1 (D η v ηxt : ℝ) : ℝ := (η + D) * v - D ^ 2 * ηxt / 6
theorem bbmBbmFlux1_def : bbmBbmFlux1 = fun D η v ηxt ↦ (η + D) * v - D ^ 2 * ηxt / 6 := rfl
@[simp, grind =] theorem bbmBbmFlux1_apply (D η v ηxt : ℝ) :
    bbmBbmFlux1 D η v ηxt = (η + D) * v - D ^ 2 * ηxt / 6 := rfl

/-- Second conservative flux $F_2 = g \eta + \frac{1}{2} v^2 - \frac{1}{6} (D^2 v_t)_x$. -/
@[expose] def bbmBbmFlux2 (g η v D2vt_x : ℝ) : ℝ := g * η + v ^ 2 / 2 - D2vt_x / 6
theorem bbmBbmFlux2_def : bbmBbmFlux2 = fun g η v D2vt_x ↦ g * η + v ^ 2 / 2 - D2vt_x / 6 := rfl
@[simp, grind =] theorem bbmBbmFlux2_apply (g η v D2vt_x : ℝ) :
    bbmBbmFlux2 g η v D2vt_x = g * η + v ^ 2 / 2 - D2vt_x / 6 := rfl

/-- Mass equation residual $\eta_t + (F_1)_x$ for the BBM-BBM system. -/
@[expose] def bbmBbmMassResidual (D : ℝ → ℝ) (η v : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun τ ↦ η τ x) t + deriv (fun ξ ↦ bbmBbmFlux1 (D ξ) (η t ξ) (v t ξ)
    (deriv (fun ζ ↦ deriv (fun τ ↦ η τ ζ) t) ξ)) x
theorem bbmBbmMassResidual_def : bbmBbmMassResidual = fun D η v t x ↦
    deriv (fun τ ↦ η τ x) t + deriv (fun ξ ↦ bbmBbmFlux1 (D ξ) (η t ξ) (v t ξ)
      (deriv (fun ζ ↦ deriv (fun τ ↦ η τ ζ) t) ξ)) x := rfl
@[simp, grind =] theorem bbmBbmMassResidual_apply (D : ℝ → ℝ) (η v : ℝ → ℝ → ℝ) (t x : ℝ) :
    bbmBbmMassResidual D η v t x = deriv (fun τ ↦ η τ x) t +
      deriv (fun ξ ↦ bbmBbmFlux1 (D ξ) (η t ξ) (v t ξ)
        (deriv (fun ζ ↦ deriv (fun τ ↦ η τ ζ) t) ξ)) x := rfl

/-- Momentum equation residual $v_t + (F_2)_x$ for the BBM-BBM system. -/
@[expose] def bbmBbmMomentumResidual (g : ℝ) (D : ℝ → ℝ) (η v : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun τ ↦ v τ x) t + deriv (fun ξ ↦ bbmBbmFlux2 g (η t ξ) (v t ξ)
    (deriv (fun ζ ↦ D ζ ^ 2 * deriv (fun τ ↦ v τ ζ) t) ξ)) x
theorem bbmBbmMomentumResidual_def : bbmBbmMomentumResidual = fun g D η v t x ↦
    deriv (fun τ ↦ v τ x) t + deriv (fun ξ ↦ bbmBbmFlux2 g (η t ξ) (v t ξ)
      (deriv (fun ζ ↦ D ζ ^ 2 * deriv (fun τ ↦ v τ ζ) t) ξ)) x := rfl
@[simp, grind =] theorem bbmBbmMomentumResidual_apply
    (g : ℝ) (D : ℝ → ℝ) (η v : ℝ → ℝ → ℝ) (t x : ℝ) :
    bbmBbmMomentumResidual g D η v t x = deriv (fun τ ↦ v τ x) t +
      deriv (fun ξ ↦ bbmBbmFlux2 g (η t ξ) (v t ξ)
        (deriv (fun ζ ↦ D ζ ^ 2 * deriv (fun τ ↦ v τ ζ) t) ξ)) x := rfl

/-- Primitive energy density $\frac{1}{2}(g \eta^2 + (\eta + D) v^2)$. -/
@[expose] def bbmBbmEnergyDensity (g D η v : ℝ) : ℝ := (g * η ^ 2 + (η + D) * v ^ 2) / 2
theorem bbmBbmEnergyDensity_def :
    bbmBbmEnergyDensity = fun g D η v ↦ (g * η ^ 2 + (η + D) * v ^ 2) / 2 := rfl
@[simp, grind =] theorem bbmBbmEnergyDensity_apply (g D η v : ℝ) :
    bbmBbmEnergyDensity g D η v = (g * η ^ 2 + (η + D) * v ^ 2) / 2 := rfl

/-- Energy flux $F_1 F_2 - \frac{1}{6} D^2 \eta_t v_t$ for the BBM-BBM energy density. -/
@[expose] def bbmBbmEnergyFlux (g D η v ηt vt ηxt D2vt_x : ℝ) : ℝ :=
  bbmBbmFlux1 D η v ηxt * bbmBbmFlux2 g η v D2vt_x - D ^ 2 * ηt * vt / 6
theorem bbmBbmEnergyFlux_def : bbmBbmEnergyFlux = fun g D η v ηt vt ηxt D2vt_x ↦
    bbmBbmFlux1 D η v ηxt * bbmBbmFlux2 g η v D2vt_x - D ^ 2 * ηt * vt / 6 := rfl
@[simp, grind =] theorem bbmBbmEnergyFlux_apply (g D η v ηt vt ηxt D2vt_x : ℝ) :
    bbmBbmEnergyFlux g D η v ηt vt ηxt D2vt_x =
      bbmBbmFlux1 D η v ηxt * bbmBbmFlux2 g η v D2vt_x - D ^ 2 * ηt * vt / 6 := rfl

/-- Smooth solutions of the variable-bathymetry BBM-BBM system satisfy the local energy
conservation law $\partial_t (\frac{1}{2} g \eta^2 + \frac{1}{2} (\eta + D) v^2) +
\partial_x (F_1 F_2 - \frac{1}{6} D^2 \eta_t v_t) = 0$. -/
theorem bbmBbm_energy_conservation_law {D : ℝ → ℝ} {η v : ℝ → ℝ → ℝ} {g t x : ℝ}
    (hηt : DifferentiableAt ℝ (fun τ ↦ η τ x) t) (hvt : DifferentiableAt ℝ (fun τ ↦ v τ x) t)
    (hF1x : DifferentiableAt ℝ (fun ξ ↦ bbmBbmFlux1 (D ξ) (η t ξ) (v t ξ)
      (deriv (fun ζ ↦ deriv (fun τ ↦ η τ ζ) t) ξ)) x)
    (hF2x : DifferentiableAt ℝ (fun ξ ↦ bbmBbmFlux2 g (η t ξ) (v t ξ)
      (deriv (fun ζ ↦ D ζ ^ 2 * deriv (fun τ ↦ v τ ζ) t) ξ)) x)
    (hηtx : DifferentiableAt ℝ (fun ξ ↦ deriv (fun τ ↦ η τ ξ) t) x)
    (hD2vtx : DifferentiableAt ℝ (fun ξ ↦ D ξ ^ 2 * deriv (fun τ ↦ v τ ξ) t) x)
    (hmixed : deriv (fun ξ ↦ deriv (fun τ ↦ η τ ξ) t) x =
      deriv (fun ζ ↦ deriv (fun τ ↦ η τ ζ) t) x)
    (hmass : bbmBbmMassResidual D η v t x = 0)
    (hmom : bbmBbmMomentumResidual g D η v t x = 0) :
    deriv (fun τ ↦ bbmBbmEnergyDensity g (D x) (η τ x) (v τ x)) t +
      deriv (fun ξ ↦ bbmBbmEnergyFlux g (D ξ) (η t ξ) (v t ξ)
        (deriv (fun τ ↦ η τ ξ) t) (deriv (fun τ ↦ v τ ξ) t)
        (deriv (fun ζ ↦ deriv (fun τ ↦ η τ ζ) t) ξ)
        (deriv (fun ζ ↦ D ζ ^ 2 * deriv (fun τ ↦ v τ ζ) t) ξ)) x = 0 := by
  set ηt := deriv (fun τ ↦ η τ x) t; set vt := deriv (fun τ ↦ v τ x) t
  set F1x := deriv (fun ξ ↦ bbmBbmFlux1 (D ξ) (η t ξ) (v t ξ)
    (deriv (fun ζ ↦ deriv (fun τ ↦ η τ ζ) t) ξ)) x
  set F2x := deriv (fun ξ ↦ bbmBbmFlux2 g (η t ξ) (v t ξ)
    (deriv (fun ζ ↦ D ζ ^ 2 * deriv (fun τ ↦ v τ ζ) t) ξ)) x
  set ηtx := deriv (fun ξ ↦ deriv (fun τ ↦ η τ ξ) t) x
  set D2vt_x := deriv (fun ξ ↦ D ξ ^ 2 * deriv (fun τ ↦ v τ ξ) t) x
  have hd_Et : HasDerivAt (fun τ ↦ bbmBbmEnergyDensity g (D x) (η τ x) (v τ x))
      ((g * (2 * η t x ^ 1 * ηt) +
        (ηt * v t x ^ 2 + (η t x + D x) * (2 * v t x ^ 1 * vt))) / 2) t :=
    (((hηt.hasDerivAt.fun_pow 2).const_mul g).fun_add
      ((hηt.hasDerivAt.add_const (D x)).fun_mul (hvt.hasDerivAt.fun_pow 2))).div_const 2
  have hd_Fx : HasDerivAt (fun ξ ↦ bbmBbmEnergyFlux g (D ξ) (η t ξ) (v t ξ)
        (deriv (fun τ ↦ η τ ξ) t) (deriv (fun τ ↦ v τ ξ) t)
        (deriv (fun ζ ↦ deriv (fun τ ↦ η τ ζ) t) ξ)
        (deriv (fun ζ ↦ D ζ ^ 2 * deriv (fun τ ↦ v τ ζ) t) ξ))
      (F1x * bbmBbmFlux2 g (η t x) (v t x) D2vt_x +
        bbmBbmFlux1 (D x) (η t x) (v t x)
          (deriv (fun ζ ↦ deriv (fun τ ↦ η τ ζ) t) x) * F2x -
        (D2vt_x * ηt + D x ^ 2 * vt * ηtx) / 6) x := by
    have hrew : (fun ξ ↦ bbmBbmEnergyFlux g (D ξ) (η t ξ) (v t ξ)
        (deriv (fun τ ↦ η τ ξ) t) (deriv (fun τ ↦ v τ ξ) t)
        (deriv (fun ζ ↦ deriv (fun τ ↦ η τ ζ) t) ξ)
        (deriv (fun ζ ↦ D ζ ^ 2 * deriv (fun τ ↦ v τ ζ) t) ξ)) =
        fun ξ ↦ bbmBbmFlux1 (D ξ) (η t ξ) (v t ξ)
          (deriv (fun ζ ↦ deriv (fun τ ↦ η τ ζ) t) ξ) *
          bbmBbmFlux2 g (η t ξ) (v t ξ)
            (deriv (fun ζ ↦ D ζ ^ 2 * deriv (fun τ ↦ v τ ζ) t) ξ) -
          (D ξ ^ 2 * deriv (fun τ ↦ v τ ξ) t) * deriv (fun τ ↦ η τ ξ) t / 6 := by
      ext ξ; simp only [bbmBbmEnergyFlux_apply]; ring
    rw [hrew]
    exact (hF1x.hasDerivAt.fun_mul hF2x.hasDerivAt).fun_sub
      ((hD2vtx.hasDerivAt.fun_mul hηtx.hasDerivAt).div_const 6)
  rw [hd_Et.deriv, hd_Fx.deriv]
  have hηt_eq : ηt = -F1x := by have hm : ηt + F1x = 0 := hmass; linarith
  have hvt_eq : vt = -F2x := by have hm : vt + F2x = 0 := hmom; linarith
  simp only [bbmBbmFlux1_apply, bbmBbmFlux2_apply]
  rw [← hmixed, hηt_eq, hvt_eq]; ring

/-- Hyperbolic secant $\mathrm{sech}(\theta) = (\cosh \theta)^{-1}$. -/
@[expose] def sech (θ : ℝ) : ℝ := (Real.cosh θ)⁻¹
theorem sech_def : sech = fun θ ↦ (Real.cosh θ)⁻¹ := rfl
@[simp, grind =] theorem sech_apply (θ : ℝ) : sech θ = (Real.cosh θ)⁻¹ := rfl

/-- Solitary wave propagation speed $c = \frac{5}{2} \sqrt{g D}$. -/
@[expose] def bbmBbmSolitonSpeed (g D : ℝ) : ℝ := 5 / 2 * Real.sqrt (g * D)
theorem bbmBbmSolitonSpeed_def : bbmBbmSolitonSpeed = fun g D ↦ 5 / 2 * Real.sqrt (g * D) := rfl
@[simp, grind =] theorem bbmBbmSolitonSpeed_apply (g D : ℝ) :
    bbmBbmSolitonSpeed g D = 5 / 2 * Real.sqrt (g * D) := rfl

/-- Solitary wave phase $\theta(t, x) = \frac{1}{2} \sqrt{18 / 5} \frac{x - c t - x_0}{D}$. -/
@[expose] def bbmBbmSolitonPhase (g D x₀ t x : ℝ) : ℝ :=
  Real.sqrt (18 / 5) / 2 * ((x - bbmBbmSolitonSpeed g D * t - x₀) / D)
theorem bbmBbmSolitonPhase_def : bbmBbmSolitonPhase = fun g D x₀ t x ↦
    Real.sqrt (18 / 5) / 2 * ((x - bbmBbmSolitonSpeed g D * t - x₀) / D) := rfl
@[simp, grind =] theorem bbmBbmSolitonPhase_apply (g D x₀ t x : ℝ) :
    bbmBbmSolitonPhase g D x₀ t x =
      Real.sqrt (18 / 5) / 2 * ((x - bbmBbmSolitonSpeed g D * t - x₀) / D) := rfl

/-- Analytical solitary wave surface elevation
$\eta(t, x) = \frac{15}{4} D (2 \mathrm{sech}^2(\theta) -
3 \mathrm{sech}^4(\theta))$. -/
@[expose] def bbmBbmSolitonEta (g D x₀ t x : ℝ) : ℝ :=
  15 / 4 * D * (2 * sech (bbmBbmSolitonPhase g D x₀ t x) ^ 2 -
    3 * sech (bbmBbmSolitonPhase g D x₀ t x) ^ 4)
theorem bbmBbmSolitonEta_def : bbmBbmSolitonEta = fun g D x₀ t x ↦
    15 / 4 * D * (2 * sech (bbmBbmSolitonPhase g D x₀ t x) ^ 2 -
      3 * sech (bbmBbmSolitonPhase g D x₀ t x) ^ 4) := rfl
@[simp, grind =] theorem bbmBbmSolitonEta_apply (g D x₀ t x : ℝ) :
    bbmBbmSolitonEta g D x₀ t x = 15 / 4 * D * (2 * sech (bbmBbmSolitonPhase g D x₀ t x) ^ 2 -
      3 * sech (bbmBbmSolitonPhase g D x₀ t x) ^ 4) := rfl

/-- Analytical solitary wave velocity
$v(t, x) = \frac{15}{2} \sqrt{g D} \mathrm{sech}^2(\theta)$. -/
@[expose] def bbmBbmSolitonVel (g D x₀ t x : ℝ) : ℝ :=
  15 / 2 * Real.sqrt (g * D) * sech (bbmBbmSolitonPhase g D x₀ t x) ^ 2
theorem bbmBbmSolitonVel_def : bbmBbmSolitonVel = fun g D x₀ t x ↦
    15 / 2 * Real.sqrt (g * D) * sech (bbmBbmSolitonPhase g D x₀ t x) ^ 2 := rfl
@[simp, grind =] theorem bbmBbmSolitonVel_apply (g D x₀ t x : ℝ) :
    bbmBbmSolitonVel g D x₀ t x =
      15 / 2 * Real.sqrt (g * D) * sech (bbmBbmSolitonPhase g D x₀ t x) ^ 2 := rfl

private theorem hasDerivAt_sech (θ : ℝ) : HasDerivAt sech (-sech θ * Real.tanh θ) θ := by
  have hd := (Real.hasDerivAt_cosh θ).inv (Real.cosh_pos θ).ne'
  have hcosh : Real.cosh θ ≠ 0 := (Real.cosh_pos θ).ne'
  have heq : -Real.sinh θ / Real.cosh θ ^ 2 = -sech θ * Real.tanh θ := by
    rw [sech_apply, Real.tanh_eq_sinh_div_cosh]; field_simp
  rwa [heq] at hd

private theorem hasDerivAt_tanh_eq_sech_sq (θ : ℝ) : HasDerivAt Real.tanh (sech θ ^ 2) θ := by
  have hrew : Real.tanh = fun x ↦ Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
  have hcosh : Real.cosh θ ≠ 0 := (Real.cosh_pos θ).ne'
  have hd := (Real.hasDerivAt_sinh θ).fun_div (Real.hasDerivAt_cosh θ) hcosh
  have heq : (Real.cosh θ * Real.cosh θ - Real.sinh θ * Real.sinh θ) / Real.cosh θ ^ 2 =
      sech θ ^ 2 := by
    rw [sech_apply]
    have hid : Real.cosh θ * Real.cosh θ - Real.sinh θ * Real.sinh θ = 1 := by
      linear_combination Real.cosh_sq_sub_sinh_sq θ
    rw [hid]; field_simp
  rw [hrew, ← heq]; exact hd

private theorem sech_sq_add_tanh_sq (θ : ℝ) : sech θ ^ 2 + Real.tanh θ ^ 2 = 1 := by
  rw [sech_apply, Real.tanh_eq_sinh_div_cosh]
  have hcosh : Real.cosh θ ≠ 0 := (Real.cosh_pos θ).ne'
  have hid : Real.cosh θ ^ 2 = Real.sinh θ ^ 2 + 1 := by
    linear_combination Real.cosh_sq_sub_sinh_sq θ
  field_simp; rw [hid]; ring

private theorem hasDerivAt_sech_sq (θ : ℝ) :
    HasDerivAt (fun x ↦ sech x ^ 2) (-2 * sech θ ^ 2 * Real.tanh θ) θ := by
  convert (hasDerivAt_sech θ).fun_pow 2 using 1; ring

private theorem hasDerivAt_sech_sq_mul_tanh (θ : ℝ) :
    HasDerivAt (fun x ↦ sech x ^ 2 * Real.tanh x) (3 * sech θ ^ 4 - 2 * sech θ ^ 2) θ := by
  have hd := (hasDerivAt_sech_sq θ).fun_mul (hasDerivAt_tanh_eq_sech_sq θ)
  have htau : Real.tanh θ ^ 2 = 1 - sech θ ^ 2 := by linear_combination sech_sq_add_tanh_sq θ
  have heq : -2 * sech θ ^ 2 * Real.tanh θ * Real.tanh θ + sech θ ^ 2 * sech θ ^ 2 =
      3 * sech θ ^ 4 - 2 * sech θ ^ 2 := by
    calc -2 * sech θ ^ 2 * Real.tanh θ * Real.tanh θ + sech θ ^ 2 * sech θ ^ 2
        = -2 * sech θ ^ 2 * Real.tanh θ ^ 2 + sech θ ^ 4 := by ring
      _ = -2 * sech θ ^ 2 * (1 - sech θ ^ 2) + sech θ ^ 4 := by rw [htau]
      _ = 3 * sech θ ^ 4 - 2 * sech θ ^ 2 := by ring
  rwa [heq] at hd

private theorem hasDerivAt_sech_pow_four (θ : ℝ) :
    HasDerivAt (fun x ↦ sech x ^ 4) (-4 * sech θ ^ 4 * Real.tanh θ) θ := by
  convert (hasDerivAt_sech θ).fun_pow 4 using 1; ring

private theorem hasDerivAt_sech_pow_four_mul_tanh (θ : ℝ) :
    HasDerivAt (fun x ↦ sech x ^ 4 * Real.tanh x) (5 * sech θ ^ 6 - 4 * sech θ ^ 4) θ := by
  have hd := (hasDerivAt_sech_pow_four θ).fun_mul (hasDerivAt_tanh_eq_sech_sq θ)
  have htau : Real.tanh θ ^ 2 = 1 - sech θ ^ 2 := by linear_combination sech_sq_add_tanh_sq θ
  have heq : -4 * sech θ ^ 4 * Real.tanh θ * Real.tanh θ + sech θ ^ 4 * sech θ ^ 2 =
      5 * sech θ ^ 6 - 4 * sech θ ^ 4 := by
    calc -4 * sech θ ^ 4 * Real.tanh θ * Real.tanh θ + sech θ ^ 4 * sech θ ^ 2
        = -4 * sech θ ^ 4 * Real.tanh θ ^ 2 + sech θ ^ 6 := by ring
      _ = -4 * sech θ ^ 4 * (1 - sech θ ^ 2) + sech θ ^ 6 := by rw [htau]
      _ = 5 * sech θ ^ 6 - 4 * sech θ ^ 4 := by ring
  rwa [heq] at hd

/-- Exact solitary wave solution of the constant-bathymetry BBM-BBM equations
(both in expanded form and in conservative form with constant depth $D$). -/
theorem bbmBbmSoliton_solves_bbmBbm {g D : ℝ} (hg : 0 < g) (hD : 0 < D) (x₀ t x : ℝ) :
    let η := bbmBbmSolitonEta g D x₀
    let v := bbmBbmSolitonVel g D x₀
    (deriv (fun τ ↦ η τ x) t + deriv (fun ξ ↦ (η t ξ + D) * v t ξ) x -
      D ^ 2 * deriv (fun ζ ↦ deriv (fun ξ ↦ deriv (fun τ ↦ η τ ξ) t) ζ) x / 6 = 0) ∧
    (deriv (fun τ ↦ v τ x) t + g * deriv (fun ξ ↦ η t ξ) x +
      v t x * deriv (fun ξ ↦ v t ξ) x -
      D ^ 2 * deriv (fun ζ ↦ deriv (fun ξ ↦ deriv (fun τ ↦ v τ ξ) t) ζ) x / 6 = 0) ∧
    bbmBbmMassResidual (fun _ ↦ D) η v t x = 0 ∧
    bbmBbmMomentumResidual g (fun _ ↦ D) η v t x = 0 := by
  intro η v
  have hDne : D ≠ 0 := hD.ne'
  set c := bbmBbmSolitonSpeed g D; set A := Real.sqrt (18 / 5) / (2 * D)
  set η₀ : ℝ → ℝ := fun θ ↦ 15 / 4 * D * (2 * sech θ ^ 2 - 3 * sech θ ^ 4)
  set v₀ : ℝ → ℝ := fun θ ↦ 15 / 2 * Real.sqrt (g * D) * sech θ ^ 2
  set dη₀ : ℝ → ℝ := fun θ ↦ 15 * D * (-sech θ ^ 2 + 3 * sech θ ^ 4) * Real.tanh θ
  set ddη₀ : ℝ → ℝ := fun θ ↦ 15 * D * (2 * sech θ ^ 2 - 15 * sech θ ^ 4 + 15 * sech θ ^ 6)
  set dddη₀ : ℝ → ℝ := fun θ ↦
    15 * D * (-4 * sech θ ^ 2 + 60 * sech θ ^ 4 - 90 * sech θ ^ 6) * Real.tanh θ
  set dv₀ : ℝ → ℝ := fun θ ↦ -15 * Real.sqrt (g * D) * sech θ ^ 2 * Real.tanh θ
  set ddv₀ : ℝ → ℝ := fun θ ↦ 15 * Real.sqrt (g * D) * (2 * sech θ ^ 2 - 3 * sech θ ^ 4)
  set dddv₀ : ℝ → ℝ := fun θ ↦
    60 * Real.sqrt (g * D) * (-sech θ ^ 2 + 3 * sech θ ^ 4) * Real.tanh θ
  have hd_η₀ : ∀ θ, HasDerivAt η₀ (dη₀ θ) θ := by
    intro θ
    have hd := (((hasDerivAt_sech_sq θ).const_mul 2).fun_sub
      ((hasDerivAt_sech_pow_four θ).const_mul 3)).const_mul (15 / 4 * D)
    have heq : 15 / 4 * D * (2 * (-2 * sech θ ^ 2 * Real.tanh θ) -
        3 * (-4 * sech θ ^ 4 * Real.tanh θ)) = dη₀ θ := by simp only [dη₀]; ring
    rwa [heq] at hd
  have hd_dη₀ : ∀ θ, HasDerivAt dη₀ (ddη₀ θ) θ := by
    intro θ
    have hrew : dη₀ = fun y ↦ 15 * D *
        (-(sech y ^ 2 * Real.tanh y) + 3 * (sech y ^ 4 * Real.tanh y)) := by
      ext y; simp only [dη₀]; ring
    have hd := ((hasDerivAt_sech_sq_mul_tanh θ).fun_neg.fun_add
      ((hasDerivAt_sech_pow_four_mul_tanh θ).const_mul 3)).const_mul (15 * D)
    have heq : 15 * D * (-(3 * sech θ ^ 4 - 2 * sech θ ^ 2) +
        3 * (5 * sech θ ^ 6 - 4 * sech θ ^ 4)) = ddη₀ θ := by simp only [ddη₀]; ring
    rw [hrew, ← heq]; exact hd
  have hd_ddη₀ : ∀ θ, HasDerivAt ddη₀ (dddη₀ θ) θ := by
    intro θ
    have h6 : HasDerivAt (fun y ↦ sech y ^ 6) (-6 * sech θ ^ 6 * Real.tanh θ) θ := by
      convert (hasDerivAt_sech θ).fun_pow 6 using 1; ring
    have hd := ((((hasDerivAt_sech_sq θ).const_mul 2).fun_sub
      ((hasDerivAt_sech_pow_four θ).const_mul 15)).fun_add (h6.const_mul 15)).const_mul (15 * D)
    have heq : 15 * D * (2 * (-2 * sech θ ^ 2 * Real.tanh θ) -
        15 * (-4 * sech θ ^ 4 * Real.tanh θ) + 15 * (-6 * sech θ ^ 6 * Real.tanh θ)) =
        dddη₀ θ := by simp only [dddη₀]; ring
    rwa [heq] at hd
  have hd_v₀ : ∀ θ, HasDerivAt v₀ (dv₀ θ) θ := by
    intro θ
    have hd := (hasDerivAt_sech_sq θ).const_mul (15 / 2 * Real.sqrt (g * D))
    have heq : 15 / 2 * Real.sqrt (g * D) * (-2 * sech θ ^ 2 * Real.tanh θ) = dv₀ θ := by
      simp only [dv₀]; ring
    rwa [heq] at hd
  have hd_dv₀ : ∀ θ, HasDerivAt dv₀ (ddv₀ θ) θ := by
    intro θ
    have hrew : dv₀ = fun y ↦ -15 * Real.sqrt (g * D) * (sech y ^ 2 * Real.tanh y) := by
      ext y; simp only [dv₀]; ring
    have hd := (hasDerivAt_sech_sq_mul_tanh θ).const_mul (-15 * Real.sqrt (g * D))
    have heq : -15 * Real.sqrt (g * D) * (3 * sech θ ^ 4 - 2 * sech θ ^ 2) = ddv₀ θ := by
      simp only [ddv₀]; ring
    rw [hrew, ← heq]; exact hd
  have hd_ddv₀ : ∀ θ, HasDerivAt ddv₀ (dddv₀ θ) θ := by
    intro θ
    have hd := (((hasDerivAt_sech_sq θ).const_mul 2).fun_sub
      ((hasDerivAt_sech_pow_four θ).const_mul 3)).const_mul (15 * Real.sqrt (g * D))
    have heq : 15 * Real.sqrt (g * D) * (2 * (-2 * sech θ ^ 2 * Real.tanh θ) -
        3 * (-4 * sech θ ^ 4 * Real.tanh θ)) = dddv₀ θ := by simp only [dddv₀]; ring
    rwa [heq] at hd
  have hd_θt : ∀ τ ξ, HasDerivAt (fun s ↦ bbmBbmSolitonPhase g D x₀ s ξ) (-c * A) τ := by
    intro τ ξ
    have hrew : (fun s ↦ bbmBbmSolitonPhase g D x₀ s ξ) =
        fun s ↦ (-c * A) * s + Real.sqrt (18 / 5) / 2 * ((ξ - x₀) / D) := by
      ext s; simp only [bbmBbmSolitonPhase_apply, c, A]; field_simp; ring
    rw [hrew]; exact hasDerivAt_affine (-c * A) _ τ
  have hd_θx : ∀ τ ξ, HasDerivAt (fun y ↦ bbmBbmSolitonPhase g D x₀ τ y) A ξ := by
    intro τ ξ
    have hrew : (fun y ↦ bbmBbmSolitonPhase g D x₀ τ y) =
        fun y ↦ A * y + Real.sqrt (18 / 5) / 2 * ((-c * τ - x₀) / D) := by
      ext y; simp only [bbmBbmSolitonPhase_apply, c, A]; field_simp; ring
    rw [hrew]; exact hasDerivAt_affine A _ ξ
  have chain_t : ∀ {f df : ℝ → ℝ}, (∀ θ, HasDerivAt f (df θ) θ) → ∀ τ ξ,
      deriv (fun s ↦ f (bbmBbmSolitonPhase g D x₀ s ξ)) τ =
        -c * A * df (bbmBbmSolitonPhase g D x₀ τ ξ) := by
    intro f df hdf τ ξ
    rw [← Function.comp_def, ((hdf _).comp τ (hd_θt τ ξ)).deriv]; ring
  have chain_x : ∀ {f df : ℝ → ℝ}, (∀ θ, HasDerivAt f (df θ) θ) → ∀ τ ξ,
      deriv (fun y ↦ f (bbmBbmSolitonPhase g D x₀ τ y)) ξ =
        A * df (bbmBbmSolitonPhase g D x₀ τ ξ) := by
    intro f df hdf τ ξ
    rw [← Function.comp_def, ((hdf _).comp ξ (hd_θx τ ξ)).deriv]; ring
  have hηt_val : ∀ τ ξ, deriv (fun s ↦ η s ξ) τ = -c * A * dη₀ (bbmBbmSolitonPhase g D x₀ τ ξ) :=
    chain_t hd_η₀
  have hvt_val : ∀ τ ξ, deriv (fun s ↦ v s ξ) τ = -c * A * dv₀ (bbmBbmSolitonPhase g D x₀ τ ξ) :=
    chain_t hd_v₀
  have hηx_val : ∀ τ ξ, deriv (fun y ↦ η τ y) ξ = A * dη₀ (bbmBbmSolitonPhase g D x₀ τ ξ) :=
    chain_x hd_η₀
  have hvx_val : ∀ τ ξ, deriv (fun y ↦ v τ y) ξ = A * dv₀ (bbmBbmSolitonPhase g D x₀ τ ξ) :=
    chain_x hd_v₀
  have hηxt_val : ∀ τ ξ, deriv (fun y ↦ deriv (fun s ↦ η s y) τ) ξ =
      -c * A ^ 2 * ddη₀ (bbmBbmSolitonPhase g D x₀ τ ξ) := by
    intro τ ξ
    have hfun : (fun y ↦ deriv (fun s ↦ η s y) τ) =
        fun y ↦ -c * A * dη₀ (bbmBbmSolitonPhase g D x₀ τ y) := funext (hηt_val τ)
    rw [hfun, deriv_const_mul_field (-c * A), chain_x hd_dη₀]; ring
  have hvxt_val : ∀ τ ξ, deriv (fun y ↦ deriv (fun s ↦ v s y) τ) ξ =
      -c * A ^ 2 * ddv₀ (bbmBbmSolitonPhase g D x₀ τ ξ) := by
    intro τ ξ
    have hfun : (fun y ↦ deriv (fun s ↦ v s y) τ) =
        fun y ↦ -c * A * dv₀ (bbmBbmSolitonPhase g D x₀ τ y) := funext (hvt_val τ)
    rw [hfun, deriv_const_mul_field (-c * A), chain_x hd_dv₀]; ring
  have hηxxt_val : deriv (fun ζ ↦ deriv (fun ξ ↦ deriv (fun τ ↦ η τ ξ) t) ζ) x =
      -c * A ^ 3 * dddη₀ (bbmBbmSolitonPhase g D x₀ t x) := by
    have hfun : (fun ζ ↦ deriv (fun ξ ↦ deriv (fun τ ↦ η τ ξ) t) ζ) =
        fun ζ ↦ -c * A ^ 2 * ddη₀ (bbmBbmSolitonPhase g D x₀ t ζ) := funext (hηxt_val t)
    rw [hfun, deriv_const_mul_field (-c * A ^ 2), chain_x hd_ddη₀]; ring
  have hvxxt_val : deriv (fun ζ ↦ deriv (fun ξ ↦ deriv (fun τ ↦ v τ ξ) t) ζ) x =
      -c * A ^ 3 * dddv₀ (bbmBbmSolitonPhase g D x₀ t x) := by
    have hfun : (fun ζ ↦ deriv (fun ξ ↦ deriv (fun τ ↦ v τ ξ) t) ζ) =
        fun ζ ↦ -c * A ^ 2 * ddv₀ (bbmBbmSolitonPhase g D x₀ t ζ) := funext (hvxt_val t)
    rw [hfun, deriv_const_mul_field (-c * A ^ 2), chain_x hd_ddv₀]; ring
  have hd_ηx : HasDerivAt (fun ξ ↦ η t ξ) (A * dη₀ (bbmBbmSolitonPhase g D x₀ t x)) x := by
    have hd := (hd_η₀ _).comp x (hd_θx t x)
    have heq : dη₀ (bbmBbmSolitonPhase g D x₀ t x) * A =
        A * dη₀ (bbmBbmSolitonPhase g D x₀ t x) := mul_comm _ _
    rwa [heq] at hd
  have hd_vx : HasDerivAt (fun ξ ↦ v t ξ) (A * dv₀ (bbmBbmSolitonPhase g D x₀ t x)) x := by
    have hd := (hd_v₀ _).comp x (hd_θx t x)
    have heq : dv₀ (bbmBbmSolitonPhase g D x₀ t x) * A =
        A * dv₀ (bbmBbmSolitonPhase g D x₀ t x) := mul_comm _ _
    rwa [heq] at hd
  have hflux_conv_x : deriv (fun ξ ↦ (η t ξ + D) * v t ξ) x =
      A * dη₀ (bbmBbmSolitonPhase g D x₀ t x) * v t x +
        (η t x + D) * (A * dv₀ (bbmBbmSolitonPhase g D x₀ t x)) :=
    ((hd_ηx.add_const D).fun_mul hd_vx).deriv
  have hA2 : D ^ 2 * A ^ 2 = 9 / 10 := by
    have hsq : Real.sqrt (18 / 5) ^ 2 = 18 / 5 := Real.sq_sqrt (by norm_num)
    simp only [A]; field_simp; nlinarith
  have hc2 : Real.sqrt (g * D) ^ 2 = g * D := Real.sq_sqrt (mul_nonneg hg.le hD.le)
  set s := sech (bbmBbmSolitonPhase g D x₀ t x)
  set τ := Real.tanh (bbmBbmSolitonPhase g D x₀ t x)
  have heq_const1 : deriv (fun τ ↦ η τ x) t + deriv (fun ξ ↦ (η t ξ + D) * v t ξ) x -
      D ^ 2 * deriv (fun ζ ↦ deriv (fun ξ ↦ deriv (fun τ ↦ η τ ξ) t) ζ) x / 6 = 0 := by
    rw [hηt_val, hflux_conv_x, hηxxt_val]
    have h1 : -c * A * dη₀ (bbmBbmSolitonPhase g D x₀ t x) +
        (A * dη₀ (bbmBbmSolitonPhase g D x₀ t x) * v t x +
          (η t x + D) * (A * dv₀ (bbmBbmSolitonPhase g D x₀ t x))) -
        D ^ 2 * (-c * A ^ 3 * dddη₀ (bbmBbmSolitonPhase g D x₀ t x)) / 6 =
        A * (-c * (15 * D * (-s ^ 2 + 3 * s ^ 4) * τ) +
          (15 * D * (-s ^ 2 + 3 * s ^ 4) * τ) * (15 / 2 * Real.sqrt (g * D) * s ^ 2) +
          (15 / 4 * D * (2 * s ^ 2 - 3 * s ^ 4) + D) * (-15 * Real.sqrt (g * D) * s ^ 2 * τ) +
          (D ^ 2 * A ^ 2) * c *
            (15 * D * (-4 * s ^ 2 + 60 * s ^ 4 - 90 * s ^ 6) * τ) / 6) := by
      simp only [η, v, bbmBbmSolitonEta_apply, bbmBbmSolitonVel_apply, dη₀, dddη₀, s, τ]; ring
    rw [h1, hA2]
    simp only [c, bbmBbmSolitonSpeed_apply]
    ring
  have heq_const2 : deriv (fun τ ↦ v τ x) t + g * deriv (fun ξ ↦ η t ξ) x +
      v t x * deriv (fun ξ ↦ v t ξ) x -
      D ^ 2 * deriv (fun ζ ↦ deriv (fun ξ ↦ deriv (fun τ ↦ v τ ξ) t) ζ) x / 6 = 0 := by
    rw [hvt_val, hηx_val, hvx_val, hvxxt_val]
    have h1 : -c * A * dv₀ (bbmBbmSolitonPhase g D x₀ t x) +
        g * (A * dη₀ (bbmBbmSolitonPhase g D x₀ t x)) +
        v t x * (A * dv₀ (bbmBbmSolitonPhase g D x₀ t x)) -
        D ^ 2 * (-c * A ^ 3 * dddv₀ (bbmBbmSolitonPhase g D x₀ t x)) / 6 =
        A * (-c * (-15 * Real.sqrt (g * D) * s ^ 2 * τ) +
          g * (15 * D * (-s ^ 2 + 3 * s ^ 4) * τ) +
          (15 / 2 * Real.sqrt (g * D) * s ^ 2) * (-15 * Real.sqrt (g * D) * s ^ 2 * τ) +
          (D ^ 2 * A ^ 2) * c *
            (60 * Real.sqrt (g * D) * (-s ^ 2 + 3 * s ^ 4) * τ) / 6) := by
      simp only [v, bbmBbmSolitonVel_apply, dη₀, dv₀, dddv₀, s, τ]; ring
    rw [h1, hA2]
    have h2 : A * (-c * (-15 * Real.sqrt (g * D) * s ^ 2 * τ) +
          g * (15 * D * (-s ^ 2 + 3 * s ^ 4) * τ) +
          (15 / 2 * Real.sqrt (g * D) * s ^ 2) * (-15 * Real.sqrt (g * D) * s ^ 2 * τ) +
          9 / 10 * c * (60 * Real.sqrt (g * D) * (-s ^ 2 + 3 * s ^ 4) * τ) / 6) =
        A * τ * (15 * s ^ 2 + 135 / 2 * s ^ 4 - 225 / 2 * s ^ 4) *
          (Real.sqrt (g * D) ^ 2 - g * D) := by
      simp only [c, bbmBbmSolitonSpeed_apply]; ring
    rw [h2, hc2]; ring
  have hcons1 : bbmBbmMassResidual (fun _ ↦ D) η v t x = 0 := by
    simp only [bbmBbmMassResidual_apply, bbmBbmFlux1_apply]
    have hrew : (fun ξ ↦ D ^ 2 * deriv (fun ζ ↦ deriv (fun τ ↦ η τ ζ) t) ξ / 6) =
        fun ξ ↦ (D ^ 2 / 6) * (-c * A ^ 2 * ddη₀ (bbmBbmSolitonPhase g D x₀ t ξ)) := by
      ext ξ; rw [hηxt_val]; ring
    have hd_disp : HasDerivAt (fun ξ ↦ D ^ 2 * deriv (fun ζ ↦ deriv (fun τ ↦ η τ ζ) t) ξ / 6)
        (D ^ 2 * deriv (fun ζ ↦ deriv (fun ξ ↦ deriv (fun τ ↦ η τ ξ) t) ζ) x / 6) x := by
      rw [hrew, hηxxt_val]
      have hd := (((hd_ddη₀ _).comp x (hd_θx t x)).const_mul (-c * A ^ 2)).const_mul (D ^ 2 / 6)
      have heq : D ^ 2 / 6 * (-c * A ^ 2 * (dddη₀ (bbmBbmSolitonPhase g D x₀ t x) * A)) =
          D ^ 2 * (-c * A ^ 3 * dddη₀ (bbmBbmSolitonPhase g D x₀ t x)) / 6 := by ring
      rwa [heq] at hd
    rw [((hd_ηx.add_const D).fun_mul hd_vx |>.fun_sub hd_disp).deriv]; linarith
  have hcons2 : bbmBbmMomentumResidual g (fun _ ↦ D) η v t x = 0 := by
    simp only [bbmBbmMomentumResidual_apply, bbmBbmFlux2_apply]
    have hd_v2 : HasDerivAt (fun ξ ↦ v t ξ ^ 2 / 2)
        (v t x * (A * dv₀ (bbmBbmSolitonPhase g D x₀ t x))) x := by
      have hd := (hd_vx.fun_pow 2).div_const 2
      have heq : (↑(2 : ℕ) : ℝ) * v t x ^ (2 - 1) *
          (A * dv₀ (bbmBbmSolitonPhase g D x₀ t x)) / 2 =
          v t x * (A * dv₀ (bbmBbmSolitonPhase g D x₀ t x)) := by norm_num; ring
      rwa [heq] at hd
    have hrew : (fun ξ ↦ deriv (fun ζ ↦ D ^ 2 * deriv (fun τ ↦ v τ ζ) t) ξ / 6) =
        fun ξ ↦ (D ^ 2 / 6) * (-c * A ^ 2 * ddv₀ (bbmBbmSolitonPhase g D x₀ t ξ)) := by
      ext ξ; rw [deriv_const_mul_field (D ^ 2), hvxt_val]; ring
    have hd_disp : HasDerivAt (fun ξ ↦ deriv (fun ζ ↦ D ^ 2 * deriv (fun τ ↦ v τ ζ) t) ξ / 6)
        (D ^ 2 * deriv (fun ζ ↦ deriv (fun ξ ↦ deriv (fun τ ↦ v τ ξ) t) ζ) x / 6) x := by
      rw [hrew, hvxxt_val]
      have hd := (((hd_ddv₀ _).comp x (hd_θx t x)).const_mul (-c * A ^ 2)).const_mul (D ^ 2 / 6)
      have heq : D ^ 2 / 6 * (-c * A ^ 2 * (dddv₀ (bbmBbmSolitonPhase g D x₀ t x) * A)) =
          D ^ 2 * (-c * A ^ 3 * dddv₀ (bbmBbmSolitonPhase g D x₀ t x)) / 6 := by ring
      rwa [heq] at hd
    rw [(((hd_ηx.const_mul g).fun_add hd_v2).fun_sub hd_disp).deriv]
    rw [hηx_val, hvx_val] at heq_const2; linarith
  exact ⟨heq_const1, heq_const2, hcons1, hcons2⟩

/-- Angular frequency $\omega = \frac{\sqrt{g h_0} k}{1 + \frac{1}{6}(h_0 k)^2}$. -/
@[expose] def bbmBbmDispersionFreq (g h₀ k : ℝ) : ℝ :=
  Real.sqrt (g * h₀) * k / (1 + (h₀ * k) ^ 2 / 6)
theorem bbmBbmDispersionFreq_def :
    bbmBbmDispersionFreq = fun g h₀ k ↦ Real.sqrt (g * h₀) * k / (1 + (h₀ * k) ^ 2 / 6) := rfl
@[simp, grind =] theorem bbmBbmDispersionFreq_apply (g h₀ k : ℝ) :
    bbmBbmDispersionFreq g h₀ k = Real.sqrt (g * h₀) * k / (1 + (h₀ * k) ^ 2 / 6) := rfl

/-- Normalized phase speed $\frac{c_{\mathrm{BBM\text{-}BBM}}}{\sqrt{g h_0}} =
\frac{1}{1 + \frac{1}{6}(h_0 k)^2}$. -/
@[expose] def bbmBbmNormalizedPhaseSpeed (h₀ k : ℝ) : ℝ := 1 / (1 + (h₀ * k) ^ 2 / 6)
theorem bbmBbmNormalizedPhaseSpeed_def :
    bbmBbmNormalizedPhaseSpeed = fun h₀ k ↦ 1 / (1 + (h₀ * k) ^ 2 / 6) := rfl
@[simp, grind =] theorem bbmBbmNormalizedPhaseSpeed_apply (h₀ k : ℝ) :
    bbmBbmNormalizedPhaseSpeed h₀ k = 1 / (1 + (h₀ * k) ^ 2 / 6) := rfl

/-- Normalized phase speed $\frac{c_{\mathrm{Euler}}}{\sqrt{g h_0}} =
\sqrt{\frac{\tanh(h_0 k)}{h_0 k}}$. -/
@[expose] def eulerNormalizedPhaseSpeed (h₀ k : ℝ) : ℝ :=
  Real.sqrt (Real.tanh (h₀ * k) / (h₀ * k))
theorem eulerNormalizedPhaseSpeed_def :
    eulerNormalizedPhaseSpeed = fun h₀ k ↦ Real.sqrt (Real.tanh (h₀ * k) / (h₀ * k)) := rfl
@[simp, grind =] theorem eulerNormalizedPhaseSpeed_apply (h₀ k : ℝ) :
    eulerNormalizedPhaseSpeed h₀ k = Real.sqrt (Real.tanh (h₀ * k) / (h₀ * k)) := rfl

/-- Positivity of the normalized BBM-BBM phase speed. -/
theorem bbmBbmNormalizedPhaseSpeed_pos (h₀ k : ℝ) : 0 < bbmBbmNormalizedPhaseSpeed h₀ k := by
  simp only [bbmBbmNormalizedPhaseSpeed_apply]; positivity

/-- The normalized BBM-BBM phase speed is bounded above by $1$. -/
theorem bbmBbmNormalizedPhaseSpeed_le_one (h₀ k : ℝ) : bbmBbmNormalizedPhaseSpeed h₀ k ≤ 1 := by
  simp only [bbmBbmNormalizedPhaseSpeed_apply]
  have hden : 1 ≤ 1 + (h₀ * k) ^ 2 / 6 := by
    have hsq : 0 ≤ (h₀ * k) ^ 2 / 6 := by positivity
    linarith
  exact div_le_one_of_le₀ hden (by positivity)

/-! ### Dispersive Model of Svärd and Kalisch -/

/-- Svärd-Kalisch dimensionless parameter set 1 (Taylor series matching). -/
@[expose] def skParamSet1 : ℝ × ℝ × ℝ := (-1 / 3, 0, 0)
theorem skParamSet1_def : skParamSet1 = (-1 / 3, 0, 0) := rfl
@[simp, grind =] theorem skParamSet1_fst : skParamSet1.1 = -1 / 3 := rfl
@[simp, grind =] theorem skParamSet1_snd_fst : skParamSet1.2.1 = 0 := rfl
@[simp, grind =] theorem skParamSet1_snd_snd : skParamSet1.2.2 = 0 := rfl

/-- Svärd-Kalisch dimensionless parameter set 2 (relative error on $(0, 2\pi)$). -/
@[expose] def skParamSet2 : ℝ × ℝ × ℝ :=
  (0.0004040404040404049, 0.49292929292929294, 0.15707070707070708)
theorem skParamSet2_def :
    skParamSet2 = (0.0004040404040404049, 0.49292929292929294, 0.15707070707070708) := rfl

/-- Svärd-Kalisch dimensionless parameter set 3 (relative error on $(0, 8\pi)$). -/
@[expose] def skParamSet3 : ℝ × ℝ × ℝ := (0, 0.27946992481203003, 0.0521077694235589)
theorem skParamSet3_def : skParamSet3 = (0, 0.27946992481203003, 0.0521077694235589) := rfl

/-- Svärd-Kalisch dimensionless parameter set 4 (absolute error on $(0, 2\pi)$). -/
@[expose] def skParamSet4 : ℝ × ℝ × ℝ := (0, 0.2308939393939394, 0.04034343434343434)
theorem skParamSet4_def : skParamSet4 = (0, 0.2308939393939394, 0.04034343434343434) := rfl

/-- Svärd-Kalisch dimensionless parameter set 5 (isotropic simplified model). -/
@[expose] def skParamSet5 : ℝ × ℝ × ℝ := (0, 1 / 3, 0)
theorem skParamSet5_def : skParamSet5 = (0, 1 / 3, 0) := rfl
@[simp, grind =] theorem skParamSet5_fst : skParamSet5.1 = 0 := rfl
@[simp, grind =] theorem skParamSet5_snd_fst : skParamSet5.2.1 = 1 / 3 := rfl
@[simp, grind =] theorem skParamSet5_snd_snd : skParamSet5.2.2 = 0 := rfl

/-- Dimensional constant coefficient $\alpha = \tilde{\alpha} \sqrt{g h_0} h_0^2$. -/
@[expose] def skDimCoeffAlpha (g h₀ αtilde : ℝ) : ℝ := αtilde * Real.sqrt (g * h₀) * h₀ ^ 2
theorem skDimCoeffAlpha_def :
    skDimCoeffAlpha = fun g h₀ αtilde ↦ αtilde * Real.sqrt (g * h₀) * h₀ ^ 2 := rfl
@[simp, grind =] theorem skDimCoeffAlpha_apply (g h₀ αtilde : ℝ) :
    skDimCoeffAlpha g h₀ αtilde = αtilde * Real.sqrt (g * h₀) * h₀ ^ 2 := rfl

/-- Dimensional constant coefficient $\beta = \tilde{\beta} h_0^3$. -/
@[expose] def skDimCoeffBeta (h₀ βtilde : ℝ) : ℝ := βtilde * h₀ ^ 3
theorem skDimCoeffBeta_def : skDimCoeffBeta = fun h₀ βtilde ↦ βtilde * h₀ ^ 3 := rfl
@[simp, grind =] theorem skDimCoeffBeta_apply (h₀ βtilde : ℝ) :
    skDimCoeffBeta h₀ βtilde = βtilde * h₀ ^ 3 := rfl

/-- Dimensional constant coefficient $\gamma = \tilde{\gamma} \sqrt{g h_0} h_0^3$. -/
@[expose] def skDimCoeffGamma (g h₀ γtilde : ℝ) : ℝ := γtilde * Real.sqrt (g * h₀) * h₀ ^ 3
theorem skDimCoeffGamma_def :
    skDimCoeffGamma = fun g h₀ γtilde ↦ γtilde * Real.sqrt (g * h₀) * h₀ ^ 3 := rfl
@[simp, grind =] theorem skDimCoeffGamma_apply (g h₀ γtilde : ℝ) :
    skDimCoeffGamma g h₀ γtilde = γtilde * Real.sqrt (g * h₀) * h₀ ^ 3 := rfl

/-- Variable-bathymetry relation $\hat{\alpha}^2(x) = \tilde{\alpha} \sqrt{g D} D^2$. -/
@[expose] def IsSkVarCoeffAlpha (g D αtilde αhat : ℝ) : Prop :=
  αhat ^ 2 = αtilde * Real.sqrt (g * D) * D ^ 2
theorem IsSkVarCoeffAlpha_def :
    IsSkVarCoeffAlpha = fun g D αtilde αhat ↦ αhat ^ 2 = αtilde * Real.sqrt (g * D) * D ^ 2 := rfl
@[simp, grind =] theorem IsSkVarCoeffAlpha_iff (g D αtilde αhat : ℝ) :
    IsSkVarCoeffAlpha g D αtilde αhat ↔ αhat ^ 2 = αtilde * Real.sqrt (g * D) * D ^ 2 := Iff.rfl

/-- Variable-bathymetry coefficient $\hat{\beta}(x) = \tilde{\beta} D^3$. -/
@[expose] def skVarCoeffBeta (D βtilde : ℝ) : ℝ := βtilde * D ^ 3
theorem skVarCoeffBeta_def : skVarCoeffBeta = fun D βtilde ↦ βtilde * D ^ 3 := rfl
@[simp, grind =] theorem skVarCoeffBeta_apply (D βtilde : ℝ) :
    skVarCoeffBeta D βtilde = βtilde * D ^ 3 := rfl

/-- Variable-bathymetry coefficient $\hat{\gamma}(x) = \tilde{\gamma} \sqrt{g D} D^3$. -/
@[expose] def skVarCoeffGamma (g D γtilde : ℝ) : ℝ := γtilde * Real.sqrt (g * D) * D ^ 3
theorem skVarCoeffGamma_def :
    skVarCoeffGamma = fun g D γtilde ↦ γtilde * Real.sqrt (g * D) * D ^ 3 := rfl
@[simp, grind =] theorem skVarCoeffGamma_apply (g D γtilde : ℝ) :
    skVarCoeffGamma g D γtilde = γtilde * Real.sqrt (g * D) * D ^ 3 := rfl

/-- Modified entropy $\hat{U}(\bm{u}) = U(\bm{u}) + \frac{1}{2} \hat{\beta} v_x^2$. -/
@[expose] def skModifiedEntropy (g b βhat : ℝ) (u : ℝ × ℝ) (vx : ℝ) : ℝ :=
  sweEntropy g b u + βhat * vx ^ 2 / 2
theorem skModifiedEntropy_def :
    skModifiedEntropy = fun g b βhat u vx ↦ sweEntropy g b u + βhat * vx ^ 2 / 2 := rfl
@[simp, grind =] theorem skModifiedEntropy_apply (g b βhat : ℝ) (u : ℝ × ℝ) (vx : ℝ) :
    skModifiedEntropy g b βhat u vx = sweEntropy g b u + βhat * vx ^ 2 / 2 := rfl

/-- Dispersive entropy flux contribution $F_\alpha$. -/
@[expose] def skDispersiveFluxAlpha (g η v αhat ηx αhat_ηxx : ℝ) : ℝ :=
  g * η * αhat * αhat_ηxx - g * (αhat * ηx) ^ 2 / 2 + v ^ 2 * αhat * αhat_ηxx / 2
theorem skDispersiveFluxAlpha_def : skDispersiveFluxAlpha = fun g η v αhat ηx αhat_ηxx ↦
    g * η * αhat * αhat_ηxx - g * (αhat * ηx) ^ 2 / 2 + v ^ 2 * αhat * αhat_ηxx / 2 := rfl
@[simp, grind =] theorem skDispersiveFluxAlpha_apply (g η v αhat ηx αhat_ηxx : ℝ) :
    skDispersiveFluxAlpha g η v αhat ηx αhat_ηxx =
      g * η * αhat * αhat_ηxx - g * (αhat * ηx) ^ 2 / 2 + v ^ 2 * αhat * αhat_ηxx / 2 := rfl

/-- Dispersive entropy flux contribution $F_\beta = \hat{\beta} v v_{xt}$. -/
@[expose] def skDispersiveFluxBeta (βhat v vxt : ℝ) : ℝ := βhat * v * vxt
theorem skDispersiveFluxBeta_def : skDispersiveFluxBeta = fun βhat v vxt ↦ βhat * v * vxt := rfl
@[simp, grind =] theorem skDispersiveFluxBeta_apply (βhat v vxt : ℝ) :
    skDispersiveFluxBeta βhat v vxt = βhat * v * vxt := rfl

/-- Dispersive entropy flux contribution $F_\gamma$. -/
@[expose] def skDispersiveFluxGamma (γhat v vx vxx γhat_vx_x : ℝ) : ℝ :=
  (v * γhat_vx_x + v * γhat * vxx - γhat * vx ^ 2) / 2
theorem skDispersiveFluxGamma_def : skDispersiveFluxGamma = fun γhat v vx vxx γhat_vx_x ↦
    (v * γhat_vx_x + v * γhat * vxx - γhat * vx ^ 2) / 2 := rfl
@[simp, grind =] theorem skDispersiveFluxGamma_apply (γhat v vx vxx γhat_vx_x : ℝ) :
    skDispersiveFluxGamma γhat v vx vxx γhat_vx_x =
      (v * γhat_vx_x + v * γhat * vxx - γhat * vx ^ 2) / 2 := rfl

/-- Modified entropy flux $\hat{F}(\bm{u}) = F(\bm{u}) - F_\alpha - F_\beta - F_\gamma$. -/
@[expose] def skModifiedEntropyFlux (g b αhat βhat γhat : ℝ) (u : ℝ × ℝ)
    (ηx vx vxx vxt αhat_ηxx γhat_vx_x : ℝ) : ℝ :=
  sweEntropyFlux g b u -
    skDispersiveFluxAlpha g (u.1 + b) (u.2 / u.1) αhat ηx αhat_ηxx -
    skDispersiveFluxBeta βhat (u.2 / u.1) vxt -
    skDispersiveFluxGamma γhat (u.2 / u.1) vx vxx γhat_vx_x
theorem skModifiedEntropyFlux_def :
    skModifiedEntropyFlux = fun g b αhat βhat γhat u ηx vx vxx vxt αhat_ηxx γhat_vx_x ↦
      sweEntropyFlux g b u -
        skDispersiveFluxAlpha g (u.1 + b) (u.2 / u.1) αhat ηx αhat_ηxx -
        skDispersiveFluxBeta βhat (u.2 / u.1) vxt -
        skDispersiveFluxGamma γhat (u.2 / u.1) vx vxx γhat_vx_x := rfl
@[simp, grind =] theorem skModifiedEntropyFlux_apply (g b αhat βhat γhat : ℝ) (u : ℝ × ℝ)
    (ηx vx vxx vxt αhat_ηxx γhat_vx_x : ℝ) :
    skModifiedEntropyFlux g b αhat βhat γhat u ηx vx vxx vxt αhat_ηxx γhat_vx_x =
      sweEntropyFlux g b u -
        skDispersiveFluxAlpha g (u.1 + b) (u.2 / u.1) αhat ηx αhat_ηxx -
        skDispersiveFluxBeta βhat (u.2 / u.1) vxt -
        skDispersiveFluxGamma γhat (u.2 / u.1) vx vxx γhat_vx_x := rfl

/-- Dispersive entropy source contribution $M_\alpha = (F_\alpha)_x$. -/
@[expose] def skDispersiveSourceAlpha (g : ℝ) (b αhat : ℝ → ℝ) (h v : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun ξ ↦ skDispersiveFluxAlpha g (h t ξ + b ξ) (v t ξ) (αhat ξ)
    (deriv (fun ζ ↦ h t ζ + b ζ) ξ)
    (deriv (fun ζ ↦ αhat ζ * deriv (fun y ↦ h t y + b y) ζ) ξ)) x
theorem skDispersiveSourceAlpha_def : skDispersiveSourceAlpha = fun g b αhat h v t x ↦
    deriv (fun ξ ↦ skDispersiveFluxAlpha g (h t ξ + b ξ) (v t ξ) (αhat ξ)
      (deriv (fun ζ ↦ h t ζ + b ζ) ξ)
      (deriv (fun ζ ↦ αhat ζ * deriv (fun y ↦ h t y + b y) ζ) ξ)) x := rfl
@[simp, grind =] theorem skDispersiveSourceAlpha_apply
    (g : ℝ) (b αhat : ℝ → ℝ) (h v : ℝ → ℝ → ℝ) (t x : ℝ) :
    skDispersiveSourceAlpha g b αhat h v t x =
      deriv (fun ξ ↦ skDispersiveFluxAlpha g (h t ξ + b ξ) (v t ξ) (αhat ξ)
        (deriv (fun ζ ↦ h t ζ + b ζ) ξ)
        (deriv (fun ζ ↦ αhat ζ * deriv (fun y ↦ h t y + b y) ζ) ξ)) x := rfl

/-- Literal (unparenthesized) formula for $M_\alpha$ printed in line 333 of
`dispersive_SWE.tex`, using $\hat{\alpha} (h + b)_x^2$ instead of $(\hat{\alpha} (h + b)_x)^2$. -/
@[expose] def skDispersiveSourceAlphaLiteral (g : ℝ) (b αhat : ℝ → ℝ)
    (h v : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun ξ ↦ g * (h t ξ + b ξ) * αhat ξ *
      deriv (fun ζ ↦ αhat ζ * deriv (fun y ↦ h t y + b y) ζ) ξ -
    g * (αhat ξ * deriv (fun ζ ↦ h t ζ + b ζ) ξ ^ 2) / 2 +
    v t ξ ^ 2 * αhat ξ * deriv (fun ζ ↦ αhat ζ * deriv (fun y ↦ h t y + b y) ζ) ξ / 2) x
theorem skDispersiveSourceAlphaLiteral_def :
    skDispersiveSourceAlphaLiteral = fun g b αhat h v t x ↦
      deriv (fun ξ ↦ g * (h t ξ + b ξ) * αhat ξ *
          deriv (fun ζ ↦ αhat ζ * deriv (fun y ↦ h t y + b y) ζ) ξ -
        g * (αhat ξ * deriv (fun ζ ↦ h t ζ + b ζ) ξ ^ 2) / 2 +
        v t ξ ^ 2 * αhat ξ * deriv (fun ζ ↦ αhat ζ * deriv (fun y ↦ h t y + b y) ζ) ξ / 2) x := rfl
@[simp, grind =] theorem skDispersiveSourceAlphaLiteral_apply
    (g : ℝ) (b αhat : ℝ → ℝ) (h v : ℝ → ℝ → ℝ) (t x : ℝ) :
    skDispersiveSourceAlphaLiteral g b αhat h v t x =
      deriv (fun ξ ↦ g * (h t ξ + b ξ) * αhat ξ *
          deriv (fun ζ ↦ αhat ζ * deriv (fun y ↦ h t y + b y) ζ) ξ -
        g * (αhat ξ * deriv (fun ζ ↦ h t ζ + b ζ) ξ ^ 2) / 2 +
        v t ξ ^ 2 * αhat ξ * deriv (fun ζ ↦ αhat ζ * deriv (fun y ↦ h t y + b y) ζ) ξ / 2) x := rfl

/-- Dispersive entropy source contribution
$M_\beta = (\hat{\beta} v v_{xt})_x - \frac{1}{2}(\hat{\beta} v_x^2)_t$. -/
@[expose] def skDispersiveSourceBeta (βhat : ℝ → ℝ) (v : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun ξ ↦ skDispersiveFluxBeta (βhat ξ) (v t ξ)
    (deriv (fun ζ ↦ deriv (fun τ ↦ v τ ζ) t) ξ)) x -
    deriv (fun τ ↦ βhat x * deriv (fun ξ ↦ v τ ξ) x ^ 2 / 2) t
theorem skDispersiveSourceBeta_def : skDispersiveSourceBeta = fun βhat v t x ↦
    deriv (fun ξ ↦ skDispersiveFluxBeta (βhat ξ) (v t ξ)
      (deriv (fun ζ ↦ deriv (fun τ ↦ v τ ζ) t) ξ)) x -
      deriv (fun τ ↦ βhat x * deriv (fun ξ ↦ v τ ξ) x ^ 2 / 2) t := rfl
@[simp, grind =] theorem skDispersiveSourceBeta_apply (βhat : ℝ → ℝ) (v : ℝ → ℝ → ℝ) (t x : ℝ) :
    skDispersiveSourceBeta βhat v t x =
      deriv (fun ξ ↦ skDispersiveFluxBeta (βhat ξ) (v t ξ)
        (deriv (fun ζ ↦ deriv (fun τ ↦ v τ ζ) t) ξ)) x -
        deriv (fun τ ↦ βhat x * deriv (fun ξ ↦ v τ ξ) x ^ 2 / 2) t := rfl

/-- Dispersive entropy source contribution $M_\gamma = (F_\gamma)_x$. -/
@[expose] def skDispersiveSourceGamma (γhat : ℝ → ℝ) (v : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun ξ ↦ skDispersiveFluxGamma (γhat ξ) (v t ξ) (deriv (fun ζ ↦ v t ζ) ξ)
    (deriv (fun ζ ↦ deriv (fun y ↦ v t y) ζ) ξ)
    (deriv (fun ζ ↦ γhat ζ * deriv (fun y ↦ v t y) ζ) ξ)) x
theorem skDispersiveSourceGamma_def : skDispersiveSourceGamma = fun γhat v t x ↦
    deriv (fun ξ ↦ skDispersiveFluxGamma (γhat ξ) (v t ξ) (deriv (fun ζ ↦ v t ζ) ξ)
      (deriv (fun ζ ↦ deriv (fun y ↦ v t y) ζ) ξ)
      (deriv (fun ζ ↦ γhat ζ * deriv (fun y ↦ v t y) ζ) ξ)) x := rfl
@[simp, grind =] theorem skDispersiveSourceGamma_apply (γhat : ℝ → ℝ) (v : ℝ → ℝ → ℝ) (t x : ℝ) :
    skDispersiveSourceGamma γhat v t x =
      deriv (fun ξ ↦ skDispersiveFluxGamma (γhat ξ) (v t ξ) (deriv (fun ζ ↦ v t ζ) ξ)
        (deriv (fun ζ ↦ deriv (fun y ↦ v t y) ζ) ξ)
        (deriv (fun ζ ↦ γhat ζ * deriv (fun y ↦ v t y) ζ) ξ)) x := rfl

/-- **Theorem `th:entropy-cons-SK` (Svärd and Kalisch 2023)**: any smooth solution
$\bm{u} = (h, h v)^T \in \mathcal{U}$ of the variable-bathymetry Svärd-Kalisch system
satisfies $U(\bm{u})_t + F(\bm{u})_x = M_\alpha + M_\beta + M_\gamma$ and consequently
conserves the modified entropy: $\hat{U}(\bm{u})_t + \hat{F}(\bm{u})_x = 0$. -/
theorem svaerd_kalisch_entropy_balance_law
    {b αhat βhat γhat : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {g t x : ℝ}
    (hh : IsAdmissibleSweState (h t x, h t x * v t x))
    (hht : DifferentiableAt ℝ (fun τ ↦ h τ x) t) (hvt : DifferentiableAt ℝ (fun τ ↦ v τ x) t)
    (hhx : DifferentiableAt ℝ (fun ξ ↦ h t ξ) x) (hvx : DifferentiableAt ℝ (fun ξ ↦ v t ξ) x)
    (hbx : DifferentiableAt ℝ b x)
    (hα_ηx_diff : DifferentiableAt ℝ (fun ξ ↦ αhat ξ * deriv (fun ζ ↦ h t ζ + b ζ) ξ) x)
    (hα_qα_diff : DifferentiableAt ℝ
      (fun ξ ↦ αhat ξ * deriv (fun ζ ↦ αhat ζ * deriv (fun y ↦ h t y + b y) ζ) ξ) x)
    (hβ_vxt_diff : DifferentiableAt ℝ
      (fun ξ ↦ βhat ξ * deriv (fun ζ ↦ deriv (fun τ ↦ v τ ζ) t) ξ) x)
    (hvxt_t : DifferentiableAt ℝ (fun τ ↦ deriv (fun ξ ↦ v τ ξ) x) t)
    (hvxx_diff : DifferentiableAt ℝ (fun ξ ↦ deriv (fun ζ ↦ v t ζ) ξ) x)
    (hγ_vx_diff : DifferentiableAt ℝ (fun ξ ↦ γhat ξ * deriv (fun y ↦ v t y) ξ) x)
    (hγ_vxx_diff : DifferentiableAt ℝ
      (fun ξ ↦ γhat ξ * deriv (fun ζ ↦ deriv (fun y ↦ v t y) ζ) ξ) x)
    (hgvx_xx_diff : DifferentiableAt ℝ
      (fun ξ ↦ deriv (fun ζ ↦ γhat ζ * deriv (fun y ↦ v t y) ζ) ξ) x)
    (hFα_diff : DifferentiableAt ℝ (fun ξ ↦ skDispersiveFluxAlpha g (h t ξ + b ξ) (v t ξ)
      (αhat ξ) (deriv (fun ζ ↦ h t ζ + b ζ) ξ)
      (deriv (fun ζ ↦ αhat ζ * deriv (fun y ↦ h t y + b y) ζ) ξ)) x)
    (hFβ_diff : DifferentiableAt ℝ (fun ξ ↦ skDispersiveFluxBeta (βhat ξ) (v t ξ)
      (deriv (fun ζ ↦ deriv (fun τ ↦ v τ ζ) t) ξ)) x)
    (hFγ_diff : DifferentiableAt ℝ (fun ξ ↦ skDispersiveFluxGamma (γhat ξ) (v t ξ)
      (deriv (fun ζ ↦ v t ζ) ξ) (deriv (fun ζ ↦ deriv (fun y ↦ v t y) ζ) ξ)
      (deriv (fun ζ ↦ γhat ζ * deriv (fun y ↦ v t y) ζ) ξ)) x)
    (hmixed_v : deriv (fun τ ↦ deriv (fun ξ ↦ v τ ξ) x) t =
      deriv (fun ζ ↦ deriv (fun τ ↦ v τ ζ) t) x)
    (hmass : deriv (fun τ ↦ h τ x) t + deriv (fun ξ ↦ h t ξ * v t ξ) x =
      deriv (fun ξ ↦ αhat ξ * deriv (fun ζ ↦ αhat ζ * deriv (fun y ↦ h t y + b y) ζ) ξ) x)
    (hmom : deriv (fun τ ↦ h τ x * v τ x) t + deriv (fun ξ ↦ h t ξ * v t ξ ^ 2) x +
      g * h t x * deriv (fun ξ ↦ h t ξ + b ξ) x =
      deriv (fun ξ ↦ αhat ξ * v t ξ *
        deriv (fun ζ ↦ αhat ζ * deriv (fun y ↦ h t y + b y) ζ) ξ) x +
      deriv (fun ξ ↦ βhat ξ * deriv (fun ζ ↦ deriv (fun τ ↦ v τ ζ) t) ξ) x +
      (deriv (fun ξ ↦ deriv (fun ζ ↦ γhat ζ * deriv (fun y ↦ v t y) ζ) ξ) x +
        deriv (fun ξ ↦ γhat ξ * deriv (fun ζ ↦ deriv (fun y ↦ v t y) ζ) ξ) x) / 2) :
    (deriv (fun τ ↦ sweEntropy g (b x) (h τ x, h τ x * v τ x)) t +
      deriv (fun ξ ↦ sweEntropyFlux g (b ξ) (h t ξ, h t ξ * v t ξ)) x =
      skDispersiveSourceAlpha g b αhat h v t x +
        skDispersiveSourceBeta βhat v t x + skDispersiveSourceGamma γhat v t x) ∧
    (deriv (fun τ ↦ skModifiedEntropy g (b x) (βhat x)
        (h τ x, h τ x * v τ x) (deriv (fun ξ ↦ v τ ξ) x)) t +
      deriv (fun ξ ↦ skModifiedEntropyFlux g (b ξ) (αhat ξ) (βhat ξ) (γhat ξ)
        (h t ξ, h t ξ * v t ξ) (deriv (fun ζ ↦ h t ζ + b ζ) ξ) (deriv (fun ζ ↦ v t ζ) ξ)
        (deriv (fun ζ ↦ deriv (fun y ↦ v t y) ζ) ξ) (deriv (fun ζ ↦ deriv (fun τ ↦ v τ ζ) t) ξ)
        (deriv (fun ζ ↦ αhat ζ * deriv (fun y ↦ h t y + b y) ζ) ξ)
        (deriv (fun ζ ↦ γhat ζ * deriv (fun y ↦ v t y) ζ) ξ)) x = 0) := by
  have hne : h t x ≠ 0 := hh.ne'
  set ht := deriv (fun τ ↦ h τ x) t; set vt := deriv (fun τ ↦ v τ x) t
  set hx := deriv (fun ξ ↦ h t ξ) x; set vx := deriv (fun ξ ↦ v t ξ) x
  set bx := deriv b x; set ηx := deriv (fun ζ ↦ h t ζ + b ζ) x
  set qα := deriv (fun ζ ↦ αhat ζ * deriv (fun y ↦ h t y + b y) ζ) x
  set rhsα_m := deriv (fun ξ ↦ αhat ξ *
    deriv (fun ζ ↦ αhat ζ * deriv (fun y ↦ h t y + b y) ζ) ξ) x
  set vxt := deriv (fun ζ ↦ deriv (fun τ ↦ v τ ζ) t) x
  set rhsβ := deriv (fun ξ ↦ βhat ξ * deriv (fun ζ ↦ deriv (fun τ ↦ v τ ζ) t) ξ) x
  set vxx := deriv (fun ζ ↦ v t ζ) x
  set gvx_x := deriv (fun ζ ↦ γhat ζ * deriv (fun y ↦ v t y) ζ) x
  set gvx_xx := deriv (fun ξ ↦ deriv (fun ζ ↦ γhat ζ * deriv (fun y ↦ v t y) ζ) ξ) x
  set gvxx_x := deriv (fun ξ ↦ γhat ξ * deriv (fun ζ ↦ deriv (fun y ↦ v t y) ζ) ξ) x
  have hηx_eq : ηx = hx + bx := (hhx.hasDerivAt.fun_add hbx.hasDerivAt).deriv
  have hd_U_t : HasDerivAt (fun τ ↦ sweEntropy g (b x) (h τ x, h τ x * v τ x))
      (((ht * v t x ^ 2 + h t x * (2 * v t x ^ 1 * vt)) +
        g * (2 * h t x ^ 1 * ht)) / 2 + g * ht * b x) t := by
    have hfun : (fun τ ↦ sweEntropy g (b x) (h τ x, h τ x * v τ x)) =
        fun τ ↦ (h τ x * v τ x ^ 2 + g * h τ x ^ 2) / 2 + g * h τ x * b x := by
      ext τ; simp only [sweEntropy_apply]
      by_cases h0 : h τ x = 0 <;> simp [h0]; field_simp
    rw [hfun]
    exact (((hht.hasDerivAt.fun_mul (hvt.hasDerivAt.fun_pow 2)).fun_add
      ((hht.hasDerivAt.fun_pow 2).const_mul g)).div_const 2).fun_add
      ((hht.hasDerivAt.const_mul g).mul_const (b x))
  have hd_F_x : HasDerivAt (fun ξ ↦ sweEntropyFlux g (b ξ) (h t ξ, h t ξ * v t ξ))
      ((g * (hx + bx) + (2 * v t x ^ 1 * vx) / 2) * (h t x * v t x) +
        (g * (h t x + b x) + v t x ^ 2 / 2) * (hx * v t x + h t x * vx)) x := by
    have hfun : (fun ξ ↦ sweEntropyFlux g (b ξ) (h t ξ, h t ξ * v t ξ)) =
        fun ξ ↦ (g * (h t ξ + b ξ) + v t ξ ^ 2 / 2) * (h t ξ * v t ξ) := by
      ext ξ; simp only [sweEntropyFlux_apply]
      by_cases h0 : h t ξ = 0
      · simp [h0]
      · field_simp; ring
    rw [hfun]
    exact (((hhx.hasDerivAt.fun_add hbx.hasDerivAt).const_mul g).fun_add
      ((hvx.hasDerivAt.fun_pow 2).div_const 2)).fun_mul (hhx.hasDerivAt.fun_mul hvx.hasDerivAt)
  have hα_mom : deriv (fun ξ ↦ αhat ξ * v t ξ *
      deriv (fun ζ ↦ αhat ζ * deriv (fun y ↦ h t y + b y) ζ) ξ) x =
      vx * (αhat x * qα) + v t x * rhsα_m := by
    have hfun : (fun ξ ↦ αhat ξ * v t ξ *
        deriv (fun ζ ↦ αhat ζ * deriv (fun y ↦ h t y + b y) ζ) ξ) =
        fun ξ ↦ v t ξ * (αhat ξ * deriv (fun ζ ↦ αhat ζ * deriv (fun y ↦ h t y + b y) ζ) ξ) := by
      ext ξ; ring
    rw [hfun, (hvx.hasDerivAt.fun_mul hα_qα_diff.hasDerivAt).deriv]
  have hMα : skDispersiveSourceAlpha g b αhat h v t x =
      (g * (h t x + b x) + v t x ^ 2 / 2) * rhsα_m + v t x * (vx * (αhat x * qα)) := by
    have hfun : (fun ξ ↦ g * (h t ξ + b ξ) * αhat ξ *
          deriv (fun ζ ↦ αhat ζ * deriv (fun y ↦ h t y + b y) ζ) ξ -
        g * (αhat ξ * deriv (fun ζ ↦ h t ζ + b ζ) ξ) ^ 2 / 2 +
        v t ξ ^ 2 * αhat ξ * deriv (fun ζ ↦ αhat ζ * deriv (fun y ↦ h t y + b y) ζ) ξ / 2) =
        fun ξ ↦ g * ((h t ξ + b ξ) *
            (αhat ξ * deriv (fun ζ ↦ αhat ζ * deriv (fun y ↦ h t y + b y) ζ) ξ)) -
          g * (αhat ξ * deriv (fun ζ ↦ h t ζ + b ζ) ξ) ^ 2 / 2 +
          (v t ξ ^ 2 *
            (αhat ξ * deriv (fun ζ ↦ αhat ζ * deriv (fun y ↦ h t y + b y) ζ) ξ)) / 2 := by
      ext ξ; ring
    change deriv (fun ξ ↦ g * (h t ξ + b ξ) * αhat ξ *
          deriv (fun ζ ↦ αhat ζ * deriv (fun y ↦ h t y + b y) ζ) ξ -
        g * (αhat ξ * deriv (fun ζ ↦ h t ζ + b ζ) ξ) ^ 2 / 2 +
        v t ξ ^ 2 * αhat ξ * deriv (fun ζ ↦ αhat ζ * deriv (fun y ↦ h t y + b y) ζ) ξ / 2) x = _
    rw [hfun]
    have hd1 :=
      ((hhx.hasDerivAt.fun_add hbx.hasDerivAt).fun_mul hα_qα_diff.hasDerivAt).const_mul g
    have hd2 := ((hα_ηx_diff.hasDerivAt.fun_pow 2).const_mul g).div_const 2
    have hd3 := ((hvx.hasDerivAt.fun_pow 2).fun_mul hα_qα_diff.hasDerivAt).div_const 2
    rw [((hd1.fun_sub hd2).fun_add hd3).deriv]
    have heq : g * ((hx + bx) * (αhat x * qα) + (h t x + b x) * rhsα_m) -
        g * (2 * (αhat x * ηx) ^ 1 * qα) / 2 +
        ((2 * v t x ^ 1 * vx) * (αhat x * qα) + v t x ^ 2 * rhsα_m) / 2 =
        (g * (h t x + b x) + v t x ^ 2 / 2) * rhsα_m + v t x * (vx * (αhat x * qα)) := by
      rw [hηx_eq]; ring
    exact heq
  have hMβ : skDispersiveSourceBeta βhat v t x = v t x * rhsβ := by
    simp only [skDispersiveSourceBeta_apply, skDispersiveFluxBeta_apply]
    have hfun : (fun ξ ↦ βhat ξ * v t ξ * deriv (fun ζ ↦ deriv (fun τ ↦ v τ ζ) t) ξ) =
        fun ξ ↦ (βhat ξ * deriv (fun ζ ↦ deriv (fun τ ↦ v τ ζ) t) ξ) * v t ξ := by ext ξ; ring
    rw [hfun, (hβ_vxt_diff.hasDerivAt.fun_mul hvx.hasDerivAt).deriv,
      (((hvxt_t.hasDerivAt.fun_pow 2).const_mul (βhat x)).div_const 2).deriv]
    have heq : rhsβ * v t x + βhat x * vxt * vx -
        βhat x * (2 * vx ^ 1 * deriv (fun τ ↦ deriv (fun ξ ↦ v τ ξ) x) t) / 2 = v t x * rhsβ := by
      rw [hmixed_v]; ring
    exact heq
  have hMγ : skDispersiveSourceGamma γhat v t x = v t x * (gvx_xx + gvxx_x) / 2 := by
    simp only [skDispersiveSourceGamma_apply, skDispersiveFluxGamma_apply]
    have hfun : (fun ξ ↦ (v t ξ * deriv (fun ζ ↦ γhat ζ * deriv (fun y ↦ v t y) ζ) ξ +
          v t ξ * γhat ξ * deriv (fun ζ ↦ deriv (fun y ↦ v t y) ζ) ξ -
          γhat ξ * deriv (fun ζ ↦ v t ζ) ξ ^ 2) / 2) =
        fun ξ ↦ (v t ξ * deriv (fun ζ ↦ γhat ζ * deriv (fun y ↦ v t y) ζ) ξ +
          v t ξ * (γhat ξ * deriv (fun ζ ↦ deriv (fun y ↦ v t y) ζ) ξ) -
          (γhat ξ * deriv (fun ζ ↦ v t ζ) ξ) * deriv (fun ζ ↦ v t ζ) ξ) / 2 := by
      ext ξ; ring
    rw [hfun, (((hvx.hasDerivAt.fun_mul hgvx_xx_diff.hasDerivAt).fun_add
      (hvx.hasDerivAt.fun_mul hγ_vxx_diff.hasDerivAt)).fun_sub
      (hγ_vx_diff.hasDerivAt.fun_mul hvxx_diff.hasDerivAt)).div_const 2 |>.deriv]
    ring
  have hbal : deriv (fun τ ↦ sweEntropy g (b x) (h τ x, h τ x * v τ x)) t +
      deriv (fun ξ ↦ sweEntropyFlux g (b ξ) (h t ξ, h t ξ * v t ξ)) x =
      skDispersiveSourceAlpha g b αhat h v t x +
        skDispersiveSourceBeta βhat v t x + skDispersiveSourceGamma γhat v t x := by
    rw [hd_U_t.deriv, hd_F_x.deriv, hMα, hMβ, hMγ]
    have hmass' : ht + (hx * v t x + h t x * vx) = rhsα_m := by
      have hm := hmass; rw [(hhx.hasDerivAt.fun_mul hvx.hasDerivAt).deriv] at hm; exact hm
    have hmom' : (ht * v t x + h t x * vt) +
        (hx * v t x ^ 2 + h t x * (2 * v t x ^ 1 * vx)) + g * h t x * (hx + bx) =
        (vx * (αhat x * qα) + v t x * rhsα_m) + rhsβ + (gvx_xx + gvxx_x) / 2 := by
      have hm := hmom
      rw [(hht.hasDerivAt.fun_mul hvt.hasDerivAt).deriv,
        (hhx.hasDerivAt.fun_mul (hvx.hasDerivAt.fun_pow 2)).deriv, hηx_eq, hα_mom] at hm
      exact hm
    calc (((ht * v t x ^ 2 + h t x * (2 * v t x ^ 1 * vt)) + g * (2 * h t x ^ 1 * ht)) / 2 +
            g * ht * b x) +
          ((g * (hx + bx) + (2 * v t x ^ 1 * vx) / 2) * (h t x * v t x) +
            (g * (h t x + b x) + v t x ^ 2 / 2) * (hx * v t x + h t x * vx))
        = (g * (h t x + b x) - v t x ^ 2 / 2) * (ht + (hx * v t x + h t x * vx)) +
            v t x * ((ht * v t x + h t x * vt) +
              (hx * v t x ^ 2 + h t x * (2 * v t x ^ 1 * vx)) + g * h t x * (hx + bx)) := by ring
      _ = (g * (h t x + b x) - v t x ^ 2 / 2) * rhsα_m +
            v t x * ((vx * (αhat x * qα) + v t x * rhsα_m) + rhsβ + (gvx_xx + gvxx_x) / 2) := by
          rw [hmass', hmom']
      _ = ((g * (h t x + b x) + v t x ^ 2 / 2) * rhsα_m + v t x * (vx * (αhat x * qα))) +
            v t x * rhsβ + v t x * (gvx_xx + gvxx_x) / 2 := by ring
  refine ⟨hbal, ?_⟩
  have hd_mod_t : deriv (fun τ ↦ skModifiedEntropy g (b x) (βhat x)
      (h τ x, h τ x * v τ x) (deriv (fun ξ ↦ v τ ξ) x)) t =
      deriv (fun τ ↦ sweEntropy g (b x) (h τ x, h τ x * v τ x)) t +
        deriv (fun τ ↦ βhat x * deriv (fun ξ ↦ v τ ξ) x ^ 2 / 2) t := by
    simp only [skModifiedEntropy_apply]
    have hd2 := ((hvxt_t.hasDerivAt.fun_pow 2).const_mul (βhat x)).div_const 2
    rw [(hd_U_t.fun_add hd2).deriv, hd_U_t.deriv, hd2.deriv]
  have hd_mod_x : deriv (fun ξ ↦ skModifiedEntropyFlux g (b ξ) (αhat ξ) (βhat ξ) (γhat ξ)
      (h t ξ, h t ξ * v t ξ) (deriv (fun ζ ↦ h t ζ + b ζ) ξ) (deriv (fun ζ ↦ v t ζ) ξ)
      (deriv (fun ζ ↦ deriv (fun y ↦ v t y) ζ) ξ) (deriv (fun ζ ↦ deriv (fun τ ↦ v τ ζ) t) ξ)
      (deriv (fun ζ ↦ αhat ζ * deriv (fun y ↦ h t y + b y) ζ) ξ)
      (deriv (fun ζ ↦ γhat ζ * deriv (fun y ↦ v t y) ζ) ξ)) x =
      deriv (fun ξ ↦ sweEntropyFlux g (b ξ) (h t ξ, h t ξ * v t ξ)) x -
        skDispersiveSourceAlpha g b αhat h v t x -
        deriv (fun ξ ↦ skDispersiveFluxBeta (βhat ξ) (v t ξ)
          (deriv (fun ζ ↦ deriv (fun τ ↦ v τ ζ) t) ξ)) x -
        skDispersiveSourceGamma γhat v t x := by
    have hev : (fun ξ ↦ skModifiedEntropyFlux g (b ξ) (αhat ξ) (βhat ξ) (γhat ξ)
          (h t ξ, h t ξ * v t ξ) (deriv (fun ζ ↦ h t ζ + b ζ) ξ) (deriv (fun ζ ↦ v t ζ) ξ)
          (deriv (fun ζ ↦ deriv (fun y ↦ v t y) ζ) ξ) (deriv (fun ζ ↦ deriv (fun τ ↦ v τ ζ) t) ξ)
          (deriv (fun ζ ↦ αhat ζ * deriv (fun y ↦ h t y + b y) ζ) ξ)
          (deriv (fun ζ ↦ γhat ζ * deriv (fun y ↦ v t y) ζ) ξ)) =ᶠ[nhds x]
        fun ξ ↦ sweEntropyFlux g (b ξ) (h t ξ, h t ξ * v t ξ) -
          skDispersiveFluxAlpha g (h t ξ + b ξ) (v t ξ) (αhat ξ)
            (deriv (fun ζ ↦ h t ζ + b ζ) ξ)
            (deriv (fun ζ ↦ αhat ζ * deriv (fun y ↦ h t y + b y) ζ) ξ) -
          skDispersiveFluxBeta (βhat ξ) (v t ξ)
            (deriv (fun ζ ↦ deriv (fun τ ↦ v τ ζ) t) ξ) -
          skDispersiveFluxGamma (γhat ξ) (v t ξ) (deriv (fun ζ ↦ v t ζ) ξ)
            (deriv (fun ζ ↦ deriv (fun y ↦ v t y) ζ) ξ)
            (deriv (fun ζ ↦ γhat ζ * deriv (fun y ↦ v t y) ζ) ξ) := by
      filter_upwards [hhx.continuousAt.eventually_ne hne] with ξ h0
      simp only [skModifiedEntropyFlux_apply, mul_div_cancel_left₀ _ h0]
    rw [hev.deriv_eq]
    have hd_all := ((hd_F_x.fun_sub hFα_diff.hasDerivAt).fun_sub hFβ_diff.hasDerivAt).fun_sub
      hFγ_diff.hasDerivAt
    rw [hd_all.deriv, hd_F_x.deriv, hFα_diff.hasDerivAt.deriv, hFβ_diff.hasDerivAt.deriv,
      hFγ_diff.hasDerivAt.deriv]; rfl
  rw [hd_mod_t, hd_mod_x]
  simp only [skDispersiveSourceBeta_apply] at hbal
  linarith

/-- Explicit smooth solution counterexample demonstrating that the literal unparenthesized
expression $-\frac{1}{2} g (\hat{\alpha} (h + b)_x^2)_x$ printed in line 333 of
`dispersive_SWE.tex` fails the Svärd-Kalisch entropy balance law ($5/2 \ne 1$ at
$(t, x) = (0, 0)$ for $g = 1$, $h(t, x) = 1 + t$, $v(t, x) = -t$, $b(x) = x$,
$\hat{\alpha}(x) = 2 + x$, $\hat{\beta} = \hat{\gamma} = 0$). -/
theorem not_svaerd_kalisch_entropy_balance_law_literal_paper_formula :
    let g : ℝ := 1; let b : ℝ → ℝ := fun x ↦ x; let αhat : ℝ → ℝ := fun x ↦ 2 + x
    let βhat : ℝ → ℝ := fun _ ↦ 0; let γhat : ℝ → ℝ := fun _ ↦ 0
    let h : ℝ → ℝ → ℝ := fun t _ ↦ 1 + t; let v : ℝ → ℝ → ℝ := fun t _ ↦ -t
    IsAdmissibleSweState (h 0 0, h 0 0 * v 0 0) ∧
    (∀ t x, deriv (fun τ ↦ h τ x) t + deriv (fun ξ ↦ h t ξ * v t ξ) x =
      deriv (fun ξ ↦ αhat ξ * deriv (fun ζ ↦ αhat ζ * deriv (fun y ↦ h t y + b y) ζ) ξ) x) ∧
    (∀ t x, deriv (fun τ ↦ h τ x * v τ x) t + deriv (fun ξ ↦ h t ξ * v t ξ ^ 2) x +
      g * h t x * deriv (fun ξ ↦ h t ξ + b ξ) x =
      deriv (fun ξ ↦ αhat ξ * v t ξ *
        deriv (fun ζ ↦ αhat ζ * deriv (fun y ↦ h t y + b y) ζ) ξ) x +
      deriv (fun ξ ↦ βhat ξ * deriv (fun ζ ↦ deriv (fun τ ↦ v τ ζ) t) ξ) x +
      (deriv (fun ξ ↦ deriv (fun ζ ↦ γhat ζ * deriv (fun y ↦ v t y) ζ) ξ) x +
        deriv (fun ξ ↦ γhat ξ * deriv (fun ζ ↦ deriv (fun y ↦ v t y) ζ) ξ) x) / 2) ∧
    deriv (fun τ ↦ sweEntropy g (b 0) (h τ 0, h τ 0 * v τ 0)) 0 +
      deriv (fun ξ ↦ sweEntropyFlux g (b ξ) (h 0 ξ, h 0 ξ * v 0 ξ)) 0 ≠
      skDispersiveSourceAlphaLiteral g b αhat h v 0 0 +
        skDispersiveSourceBeta βhat v 0 0 + skDispersiveSourceGamma γhat v 0 0 := by
  intro g b αhat βhat γhat h v
  have hadm : IsAdmissibleSweState (h 0 0, h 0 0 * v 0 0) := by simp [IsAdmissibleSweState, h]
  have hηx : ∀ t ζ, deriv (fun y ↦ h t y + b y) ζ = 1 := fun t ζ ↦
    (hasDerivAt_const_add_id (1 + t) ζ).deriv
  have hqα : ∀ t ζ, deriv (fun y ↦ αhat y * deriv (fun z ↦ h t z + b z) y) ζ = 1 := by
    intro t ζ
    have hfun : (fun y ↦ αhat y * deriv (fun z ↦ h t z + b z) y) = fun y ↦ (2 : ℝ) + y := by
      ext y; rw [hηx]; simp [αhat]
    rw [hfun, (hasDerivAt_const_add_id (2 : ℝ) ζ).deriv]
  have hrhsα_m : ∀ t x, deriv (fun ξ ↦ αhat ξ *
      deriv (fun ζ ↦ αhat ζ * deriv (fun y ↦ h t y + b y) ζ) ξ) x = 1 := by
    intro t x
    have hfun : (fun ξ ↦ αhat ξ *
        deriv (fun ζ ↦ αhat ζ * deriv (fun y ↦ h t y + b y) ζ) ξ) = fun ξ ↦ (2 : ℝ) + ξ := by
      ext ξ; rw [hqα]; simp [αhat]
    rw [hfun, (hasDerivAt_const_add_id (2 : ℝ) x).deriv]
  refine ⟨hadm, fun t x ↦ ?_, fun t x ↦ ?_, ?_⟩
  · rw [hrhsα_m]
    change deriv (fun τ : ℝ ↦ (1 : ℝ) + τ) t + deriv (fun _ : ℝ ↦ (1 + t) * (-t)) x = 1
    rw [(hasDerivAt_const_add_id (1 : ℝ) t).deriv, deriv_const]; norm_num
  · rw [hηx]
    have hd_hvt : HasDerivAt (fun τ : ℝ ↦ ((1 : ℝ) + τ) * (-τ))
        (1 * (-t) + (1 + t) * (-1)) t :=
      (hasDerivAt_const_add_id (1 : ℝ) t).fun_mul (hasDerivAt_id t).fun_neg
    have hα_fun : (fun ξ ↦ αhat ξ * v t ξ *
        deriv (fun ζ ↦ αhat ζ * deriv (fun y ↦ h t y + b y) ζ) ξ) =
        fun ξ : ℝ ↦ (-t) * ξ + 2 * (-t) := by ext ξ; rw [hqα]; simp only [αhat, v]; ring
    have hβ_zero : (fun ξ ↦ βhat ξ * deriv (fun ζ ↦ deriv (fun τ ↦ v τ ζ) t) ξ) =
        fun _ ↦ 0 := by ext; simp [βhat]
    have hγ1_zero : (fun ξ ↦ deriv (fun ζ ↦ γhat ζ * deriv (fun y ↦ v t y) ζ) ξ) =
        fun _ ↦ 0 := by ext; simp [γhat]
    have hγ2_zero : (fun ξ ↦ γhat ξ * deriv (fun ζ ↦ deriv (fun y ↦ v t y) ζ) ξ) =
        fun _ ↦ 0 := by ext; simp [γhat]
    rw [hα_fun, hβ_zero, hγ1_zero, hγ2_zero]
    change deriv (fun τ : ℝ ↦ ((1 : ℝ) + τ) * (-τ)) t +
      deriv (fun _ : ℝ ↦ (1 + t) * (-t) ^ 2) x + 1 * (1 + t) * 1 =
      deriv (fun ξ : ℝ ↦ (-t) * ξ + 2 * (-t)) x + deriv (fun _ : ℝ ↦ (0 : ℝ)) x +
        (deriv (fun _ : ℝ ↦ (0 : ℝ)) x + deriv (fun _ : ℝ ↦ (0 : ℝ)) x) / 2
    rw [hd_hvt.deriv, (hasDerivAt_affine (-t) (2 * (-t)) x).deriv]
    simp only [deriv_const]
    ring
  · have hUt_fun : (fun τ ↦ sweEntropy g (b 0) (h τ 0, h τ 0 * v τ 0)) =
        fun τ : ℝ ↦ (((1 : ℝ) + τ) * (-τ)) ^ 2 / ((1 : ℝ) + τ) / 2 +
          ((1 : ℝ) + τ) ^ 2 / 2 := by ext τ; simp [sweEntropy_apply, g, b, h, v]; ring
    have hd_Ut : HasDerivAt (fun τ : ℝ ↦ (((1 : ℝ) + τ) * (-τ)) ^ 2 / ((1 : ℝ) + τ) / 2 +
        ((1 : ℝ) + τ) ^ 2 / 2) 1 0 := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ (1 : ℝ) + τ) 1 0 := hasDerivAt_const_add_id 1 0
      have h2 : HasDerivAt (fun τ : ℝ ↦ ((1 : ℝ) + τ) * (-τ)) (1 * (-0) + (1 + 0) * (-1)) 0 :=
        h1.fun_mul (hasDerivAt_id (0 : ℝ)).fun_neg
      have hd := (((h2.fun_pow 2).fun_div h1 (by norm_num)).div_const 2).fun_add
        ((h1.fun_pow 2).div_const 2)
      convert hd using 1
      norm_num
    have hFx_fun : (fun ξ ↦ sweEntropyFlux g (b ξ) (h 0 ξ, h 0 ξ * v 0 ξ)) = fun _ ↦ 0 := by
      ext ξ; simp [sweEntropyFlux_apply, g, b, h, v]
    have hMα_lit_fun : (fun ξ ↦ g * (h 0 ξ + b ξ) * αhat ξ *
          deriv (fun ζ ↦ αhat ζ * deriv (fun y ↦ h 0 y + b y) ζ) ξ -
        g * (αhat ξ * deriv (fun ζ ↦ h 0 ζ + b ζ) ξ ^ 2) / 2 +
        v 0 ξ ^ 2 * αhat ξ * deriv (fun ζ ↦ αhat ζ * deriv (fun y ↦ h 0 y + b y) ζ) ξ / 2) =
        fun ξ : ℝ ↦ ((1 : ℝ) + ξ) * ((2 : ℝ) + ξ) - ((2 : ℝ) + ξ) / 2 := by
      ext ξ; rw [hηx, hqα]; simp only [g, b, h, v, αhat]; ring
    have hd_Mα_lit : HasDerivAt
        (fun ξ : ℝ ↦ ((1 : ℝ) + ξ) * ((2 : ℝ) + ξ) - ((2 : ℝ) + ξ) / 2) (5 / 2) 0 := by
      have hd := ((hasDerivAt_const_add_id 1 0).fun_mul (hasDerivAt_const_add_id 2 0)).fun_sub
        ((hasDerivAt_const_add_id 2 0).div_const 2)
      have heq : (1 * ((2 : ℝ) + 0) + ((1 : ℝ) + 0) * 1) - (1 : ℝ) / 2 = (5 / 2 : ℝ) := by
        norm_num
      rwa [heq] at hd
    have hMβ_zero : skDispersiveSourceBeta βhat v 0 0 = 0 := by
      simp [skDispersiveSourceBeta_apply, skDispersiveFluxBeta_apply, βhat]
    have hMγ_zero : skDispersiveSourceGamma γhat v 0 0 = 0 := by
      simp [skDispersiveSourceGamma_apply, skDispersiveFluxGamma_apply, γhat]
    rw [hUt_fun, hFx_fun, hd_Ut.deriv, deriv_const,
      skDispersiveSourceAlphaLiteral_apply, hMα_lit_fun, hd_Mα_lit.deriv, hMβ_zero, hMγ_zero]
    norm_num

end

end Papers.arxiv_2402_16669
end
