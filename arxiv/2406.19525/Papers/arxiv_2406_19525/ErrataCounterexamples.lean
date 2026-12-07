module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Nordström, Arnaud. G. Malan, "An Energy
   Stable Nonlinear Incompressible Multi-Phase Flow Formulation", arXiv:2406.19525v2,
   https://arxiv.org/abs/2406.19525, DOI: https://doi.org/10.1016/j.jcp.2024.113685. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_19525.BoundaryMatrix
public import Papers.arxiv_2406_19525.Reformulation

/-!
# Smooth VOF Solution Counterexamples and Repairs for Statement Discrepancies

Formalization under standard Lean axioms of smooth two-phase volume-of-fluid (VOF) counterexamples
and repaired identities for the three formula discrepancies in Section 3 of Jan Nordström and
Arnaud G. Malan, *An Energy Stable Nonlinear Incompressible Multi-Phase Flow Formulation*
(`arXiv:2406.19525v2`, `VOF.v21_clean.tex` lines 1–522 up to `\end{document}`). Every
counterexample is instantiated on an exact smooth solution of both the classical one-fluid VOF
system (`IsClassicalVOFSolutionOn`) and the skew-symmetric square-root-density system
(`IsSkewSymmetricVOFSolutionOn`) on `EuclideanSpace ℝ (Fin 2)` satisfying strict phase-density
and phase-viscosity ordering (`0 < ρG < ρL`, `0 < μG < μL`), admissible volume fraction
`α ∈ [0, 1]`, strictly positive mixture density and viscosity, divergence-free velocity, and unit
boundary normal `‖n‖ = 1`.

## Main declarations

- **Viscous dissipation formula (Section 3, line 248)**:
  - `discrepancy1_isClassicalVOF_and_skewSymmetric`
  - `discrepancy1_dissipation_eq_eight`
  - `discrepancy1_ne_einstein_trace_sq`
  - `discrepancy1_ne_unweighted_diag_sum_sq`
  - `discrepancy1_repaired_identity`
  - `discrepancy1_repaired_nonneg`
  - `discrepancy1_counterexample_vof_solution`
- **Weak inflow-outflow outgoing characteristic term (Section 3.1.1, Eqs. (3.15)–(3.17),
  lines 355–370)**:
  - `discrepancy2_inflow_state`
  - `discrepancy2_printedBTSAT3_values`
  - `discrepancy2_not_le_printedBTSAT3`
  - `discrepancy2_counterexample_vof_inflow`
- **Solid-wall traction operator entry in $R_2 = P_e T_r S_c$ (Section 3.1.2, Eq. (3.23),
  line 415)**:
  - `discrepancy3_poiseuille_solid_wall`
  - `discrepancy3_boundaryStatePhi2_eq`
  - `discrepancy3_traceOpR2Rep_eq`
  - `discrepancy3_traceOpR2Printed_eq_and_ne`
  - `discrepancy3_counterexample_vof_solid_wall`

## Source correspondence

- `VOF.v21_clean.tex`:
  - Section 3, Eq. (3.4) and line 248: viscous dissipation integrand $u_{i,j} \tau^*_{ij}$.
  - Section 3.1.1, Eqs. (3.15)–(3.17) (lines 355–370): weak Simultaneous Approximation Term (SAT)
    inflow-outflow boundary estimate.
  - Section 3.1.2, Eq. (3.23) (line 415): solid-wall boundary trace operator $R_2 = P_e T_r S_c$.

## Formalization Notes

1. Section 3, line 248 prints $u_{i,j} \tau^*_{ij} = 2 u_{i,i}^2 + (u_{1,2} + u_{2,1})^2 \ge 0$;
   under Einstein summation $u_{i,i} = u_{1,1} + u_{2,2} = 0$ for incompressible flow, and the
   viscosity factor $\mu$ is omitted. The repaired identity is
   $u_{i,j} \tau^*_{ij} = \mu [2 (u_{1,1}^2 + u_{2,2}^2) + (u_{1,2} + u_{2,1})^2] \ge 0$.
2. Section 3.1.1, Eqs. (3.15)–(3.17) (lines 355–370) print $(W^+)^T \Lambda^+ W^-$ in place of
   $(W^+)^T \Lambda^+ W^+$; with the printed cross-term, the lower bound $\ge -\mathbf{G}^T
   \mathbf{G}$ in Eq. (3.17) does not hold at inflow.
3. Section 3.1.2, Eq. (3.23) (line 415) prints the $(1, 3)$ entry of the $3 \times 4$ matrix
   operator $T_r$ as $T_{r_{11}}$ rather than $T_{r_{12}}$, so $P_e T_r S_c \Phi$ differs from
   $\Phi_2 = (p, \tau_n, \tau_t)^T$ on smooth no-slip Poiseuille channel flow.
-/

public section

namespace Papers.arxiv_2406_19525

open ContinuousLinearMap PaperLib.Analysis.PDE Set
open scoped Matrix

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

section Helpers

private lemma partialDeriv_comp_coord_aux {g : ℝ → ℝ} {g' : ℝ} {x : E₂}
    (k j : Fin 2) (hg : HasDerivAt g g' (x k)) :
    partialDeriv j (fun y : E₂ ↦ g (y k)) x = if j = k then g' else 0 := by
  have hf : HasFDerivAt (fun y : E₂ ↦ g (y k)) (g' • EuclideanSpace.proj (𝕜 := ℝ) k) x :=
    hg.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
  rw [partialDeriv_apply, hf.fderiv, smul_apply, smul_eq_mul]
  change g' * (Pi.single (M := fun _ ↦ ℝ) j (1 : ℝ) k) = if j = k then g' else 0
  by_cases hjk : j = k <;> simp [hjk]

private lemma partialDeriv_stagnation_zero (c a : ℝ) (j : Fin 2) (x : E₂) :
    partialDeriv j (fun y ↦ stagnationVel c a y 0) x = if j = 0 then a else 0 := by
  have hfun : (fun y : E₂ ↦ stagnationVel c a y 0) = fun y ↦ c + a * y 0 :=
    funext (stagnationVel_zero c a)
  have hd : HasDerivAt (fun s : ℝ ↦ c + a * s) a (x 0) := by
    convert ((hasDerivAt_id' (x 0)).const_mul a).const_add c using 1
    ring
  rw [hfun]
  exact partialDeriv_comp_coord_aux 0 j hd

private lemma partialDeriv_stagnation_one (c a : ℝ) (j : Fin 2) (x : E₂) :
    partialDeriv j (fun y ↦ stagnationVel c a y 1) x = if j = 1 then -a else 0 := by
  have hfun : (fun y : E₂ ↦ stagnationVel c a y 1) = fun y ↦ -a * y 1 :=
    funext (stagnationVel_one c a)
  have hd : HasDerivAt (fun s : ℝ ↦ -a * s) (-a) (x 1) := by
    simpa only [mul_one] using (hasDerivAt_id' (x 1)).const_mul (-a)
  rw [hfun]
  exact partialDeriv_comp_coord_aux 1 j hd

private lemma partialDeriv_poiseuille_one (κ : ℝ) (j : Fin 2) (x : E₂) :
    partialDeriv j (fun y ↦ poiseuilleVel κ y 1) x = if j = 0 then κ * (1 - 2 * x 0) else 0 := by
  have hfun : (fun y : E₂ ↦ poiseuilleVel κ y 1) = fun y ↦ κ * y 0 * (1 - y 0) :=
    funext (poiseuilleVel_one κ)
  have hsub : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) (x 0) := by
    convert ((hasDerivAt_id' (x 0)).const_mul (-1)).const_add (1 : ℝ) using 1
    · ext r; ring
    · ring
  have hd : HasDerivAt (fun r : ℝ ↦ κ * r * (1 - r)) (κ * (1 - 2 * x 0)) (x 0) := by
    have hmul : HasDerivAt (fun r : ℝ ↦ κ * r) κ (x 0) := by
      simpa only [mul_one] using (hasDerivAt_id' (x 0)).const_mul κ
    convert hmul.mul hsub using 1
    ring
  rw [hfun]
  exact partialDeriv_comp_coord_aux 0 j hd

private lemma norm_toLp_unit_of_sq_sum {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    ‖(WithLp.toLp 2 ![a, b] : E₂)‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hval : ‖(WithLp.toLp 2 ![a, b] : E₂) 0‖ ^ 2 +
      ‖(WithLp.toLp 2 ![a, b] : E₂) 1‖ ^ 2 = 1 := by
    change ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, hab]
  rw [hval, Real.sqrt_one]

end Helpers

/-! ### 1. Discrepancy 1: Viscous Dissipation Formula (Section 3, line 248) -/

section Discrepancy1

/-- Stationary hyperbolic stagnation flow with `ρL = 2`, `ρG = 1`, `μL = 2`, `μG = 1`, `α ≡ 1`,
`u = stagnationVel 0 1`, and `p = stagnationPressure 0 2 0 1` is a global smooth solution of both
the classical one-fluid VOF equations and the skew-symmetric VOF system on `ℝ² × ℝ` with admissible
volume fraction, strictly positive mixture density and viscosity, and zero spatial divergence. -/
theorem discrepancy1_isClassicalVOF_and_skewSymmetric :
    IsClassicalVOFSolutionOn 2 1 2 1 (fun _ _ ↦ 1) (fun x _ ↦ stagnationVel 0 1 x)
      (fun x _ ↦ stagnationPressure 0 2 0 1 x) univ univ ∧
    IsSkewSymmetricVOFSolutionOn (fun _ _ ↦ mixtureViscosity 2 1 1)
      (fun x _ ↦ transformedState (mixtureDensity 2 1 1) (stagnationVel 0 1 x)
        (stagnationPressure 0 2 0 1 x)) univ univ ∧
    (∀ x : E₂, ∀ t : ℝ, (fun _ _ ↦ (1 : ℝ)) x t ∈ Icc (0 : ℝ) 1) ∧
    0 < mixtureDensity 2 1 1 ∧
    0 < mixtureViscosity 2 1 1 ∧
    ∀ x : E₂, spatialDiv (stagnationVel 0 1) x = 0 := by
  have hρ_eq : mixtureDensity 2 1 1 = 2 := mixtureDensity_one 2 1
  have hρ_pos : 0 < mixtureDensity 2 1 1 := by rw [hρ_eq]; norm_num
  have hμ_pos : 0 < mixtureViscosity 2 1 1 := by rw [mixtureViscosity_one]; norm_num
  refine ⟨?_, ?_, fun _ _ ↦ ⟨by norm_num, by norm_num⟩, hρ_pos, hμ_pos,
    spatialDiv_stagnationVel 0 1⟩
  · simpa only [hρ_eq] using isClassicalVOFSolutionOn_stagnation 2 1 0 0 1 hρ_pos univ univ
  · have hskew := isSkewSymmetricVOFSolutionOn_stagnation 2 1 0 0 1 hρ_pos univ univ
    simpa only [hρ_eq] using
      (hρ_eq.symm ▸ hskew : IsSkewSymmetricVOFSolutionOn (fun _ _ ↦ mixtureViscosity 2 1 1)
        (fun x _ ↦ transformedState (mixtureDensity 2 1 1) (stagnationVel 0 1 x)
          (stagnationPressure 0 2 0 1 x)) univ univ)

/-- At every point `x ∈ ℝ²`, the viscous dissipation `∑ i, ∑ j, u_{i,j} τ*_{ij}` of the stagnation
VOF solution (`u = stagnationVel 0 1`, `μ ≡ 2`) equals `8`. -/
theorem discrepancy1_dissipation_eq_eight (x : E₂) :
    (∑ i : Fin 2, ∑ j : Fin 2,
      partialDeriv j (fun y ↦ stagnationVel 0 1 y i) x *
        viscousStress (fun _ ↦ 2) (stagnationVel 0 1) x i j) = 8 := by
  rw [viscousStress_stagnationVel 2 0 1 x, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
    partialDeriv_stagnation_zero, partialDeriv_stagnation_zero,
    partialDeriv_stagnation_one, partialDeriv_stagnation_one]
  simp only [↓reduceIte, Fin.isValue, one_ne_zero, zero_ne_one, Matrix.diagonal_apply_eq,
    Matrix.diagonal_apply_ne, ne_eq, not_false_eq_true, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- Under Einstein summation (`u_{i,i} = ∑ i, ∂_i u_i`), the printed right-hand side
`2 u_{i,i}^2 + (u_{1,2} + u_{2,1})^2` vanishes identically on `stagnationVel 0 1`, hence does not
equal the viscous dissipation `∑ i, ∑ j, u_{i,j} τ*_{ij} = 8` for `μ ≡ 2`. -/
theorem discrepancy1_ne_einstein_trace_sq (x : E₂) :
    2 * (∑ i : Fin 2, partialDeriv i (fun y ↦ stagnationVel 0 1 y i) x) ^ 2 +
      (partialDeriv 1 (fun y ↦ stagnationVel 0 1 y 0) x +
        partialDeriv 0 (fun y ↦ stagnationVel 0 1 y 1) x) ^ 2 = 0 ∧
    (∑ i : Fin 2, ∑ j : Fin 2,
      partialDeriv j (fun y ↦ stagnationVel 0 1 y i) x *
        viscousStress (fun _ ↦ 2) (stagnationVel 0 1) x i j) ≠
      2 * (∑ i : Fin 2, partialDeriv i (fun y ↦ stagnationVel 0 1 y i) x) ^ 2 +
        (partialDeriv 1 (fun y ↦ stagnationVel 0 1 y 0) x +
          partialDeriv 0 (fun y ↦ stagnationVel 0 1 y 1) x) ^ 2 := by
  have hrhs : 2 * (∑ i : Fin 2, partialDeriv i (fun y ↦ stagnationVel 0 1 y i) x) ^ 2 +
      (partialDeriv 1 (fun y ↦ stagnationVel 0 1 y 0) x +
        partialDeriv 0 (fun y ↦ stagnationVel 0 1 y 1) x) ^ 2 = 0 := by
    rw [Fin.sum_univ_two, partialDeriv_stagnation_zero, partialDeriv_stagnation_one,
      partialDeriv_stagnation_zero, partialDeriv_stagnation_one]
    simp
  refine ⟨hrhs, ?_⟩
  rw [discrepancy1_dissipation_eq_eight x, hrhs]
  norm_num

/-- Even when `u_{i,i}^2` is interpreted as the diagonal sum of squares `∑ i, (∂_i u_i)^2`,
omitting the dynamic viscosity factor `μ` yields `4` rather than `8` on `stagnationVel 0 1` with
`μ ≡ 2`. -/
theorem discrepancy1_ne_unweighted_diag_sum_sq (x : E₂) :
    2 * (∑ i : Fin 2, partialDeriv i (fun y ↦ stagnationVel 0 1 y i) x ^ 2) +
      (partialDeriv 1 (fun y ↦ stagnationVel 0 1 y 0) x +
        partialDeriv 0 (fun y ↦ stagnationVel 0 1 y 1) x) ^ 2 = 4 ∧
    (∑ i : Fin 2, ∑ j : Fin 2,
      partialDeriv j (fun y ↦ stagnationVel 0 1 y i) x *
        viscousStress (fun _ ↦ 2) (stagnationVel 0 1) x i j) ≠
      2 * (∑ i : Fin 2, partialDeriv i (fun y ↦ stagnationVel 0 1 y i) x ^ 2) +
        (partialDeriv 1 (fun y ↦ stagnationVel 0 1 y 0) x +
          partialDeriv 0 (fun y ↦ stagnationVel 0 1 y 1) x) ^ 2 := by
  have hrhs : 2 * (∑ i : Fin 2, partialDeriv i (fun y ↦ stagnationVel 0 1 y i) x ^ 2) +
      (partialDeriv 1 (fun y ↦ stagnationVel 0 1 y 0) x +
        partialDeriv 0 (fun y ↦ stagnationVel 0 1 y 1) x) ^ 2 = 4 := by
    rw [Fin.sum_univ_two, partialDeriv_stagnation_zero, partialDeriv_stagnation_one,
      partialDeriv_stagnation_zero, partialDeriv_stagnation_one]
    norm_num
  refine ⟨hrhs, ?_⟩
  rw [discrepancy1_dissipation_eq_eight x, hrhs]
  norm_num

/-- Repaired pointwise viscous dissipation identity: for any viscosity field `μ : ℝ² → ℝ` and
velocity field `u : ℝ² → ℝ²`,
`∑ i, ∑ j, u_{i,j} τ*_{ij} = μ(x) [2 (u_{0,0}^2 + u_{1,1}^2) + (u_{0,1} + u_{1,0})^2]`. -/
theorem discrepancy1_repaired_identity (μ : E₂ → ℝ) (u : E₂ → E₂) (x : E₂) :
    (∑ i : Fin 2, ∑ j : Fin 2,
      partialDeriv j (fun y ↦ u y i) x * viscousStress μ u x i j) =
      μ x * (2 * (partialDeriv 0 (fun y ↦ u y 0) x ^ 2 +
          partialDeriv 1 (fun y ↦ u y 1) x ^ 2) +
        (partialDeriv 1 (fun y ↦ u y 0) x + partialDeriv 0 (fun y ↦ u y 1) x) ^ 2) := by
  simp only [Fin.sum_univ_two, viscousStress_apply]
  ring

/-- Nonnegativity of the viscous dissipation density `∑ i, ∑ j, u_{i,j} τ*_{ij}` whenever
`0 ≤ μ x`. -/
theorem discrepancy1_repaired_nonneg {μ : E₂ → ℝ} (u : E₂ → E₂) {x : E₂} (hμ : 0 ≤ μ x) :
    0 ≤ ∑ i : Fin 2, ∑ j : Fin 2,
      partialDeriv j (fun y ↦ u y i) x * viscousStress μ u x i j := by
  rw [discrepancy1_repaired_identity]
  positivity

/-- Bundled smooth two-phase VOF PDE counterexample witnessing that a genuine classical and
skew-symmetric VOF solution satisfying all physical phase assumptions disagrees everywhere on
`ℝ² × ℝ` with both the Einstein-trace reading and the unweighted diagonal-sum reading of the
printed viscous dissipation formula. -/
theorem discrepancy1_counterexample_vof_solution :
    ∃ (ρL ρG μL μG : ℝ) (α : E₂ → ℝ → ℝ) (u : E₂ → ℝ → E₂) (p : E₂ → ℝ → ℝ),
      0 < ρG ∧ ρG < ρL ∧
      0 < μG ∧ μG < μL ∧
      (∀ x t, α x t ∈ Icc (0 : ℝ) 1) ∧
      (∀ x t, 0 < mixtureDensity ρL ρG (α x t)) ∧
      (∀ x t, 0 < mixtureViscosity μL μG (α x t)) ∧
      (∀ x t, spatialDiv (fun y ↦ u y t) x = 0) ∧
      IsClassicalVOFSolutionOn ρL ρG μL μG α u p univ univ ∧
      IsSkewSymmetricVOFSolutionOn (fun x t ↦ mixtureViscosity μL μG (α x t))
        (fun x t ↦ transformedState (mixtureDensity ρL ρG (α x t)) (u x t) (p x t)) univ univ ∧
      ∀ x t,
        (∑ i : Fin 2, ∑ j : Fin 2,
          partialDeriv j (fun y ↦ u y t i) x *
            viscousStress (fun z ↦ mixtureViscosity μL μG (α z t)) (fun z ↦ u z t) x i j) ≠
          2 * (∑ i : Fin 2, partialDeriv i (fun y ↦ u y t i) x) ^ 2 +
            (partialDeriv 1 (fun y ↦ u y t 0) x + partialDeriv 0 (fun y ↦ u y t 1) x) ^ 2 ∧
        (∑ i : Fin 2, ∑ j : Fin 2,
          partialDeriv j (fun y ↦ u y t i) x *
            viscousStress (fun z ↦ mixtureViscosity μL μG (α z t)) (fun z ↦ u z t) x i j) ≠
          2 * (∑ i : Fin 2, partialDeriv i (fun y ↦ u y t i) x ^ 2) +
            (partialDeriv 1 (fun y ↦ u y t 0) x + partialDeriv 0 (fun y ↦ u y t 1) x) ^ 2 := by
  obtain ⟨hcl, hskew, hα, hρ, hμ, hdiv⟩ := discrepancy1_isClassicalVOF_and_skewSymmetric
  refine ⟨2, 1, 2, 1, fun _ _ ↦ 1, fun x _ ↦ stagnationVel 0 1 x,
    fun x _ ↦ stagnationPressure 0 2 0 1 x, by norm_num, by norm_num, by norm_num, by norm_num,
    hα, fun _ _ ↦ hρ, fun _ _ ↦ hμ, fun x _ ↦ hdiv x, hcl, hskew, fun x _ ↦ ?_⟩
  have hμ_fun : (fun _ : E₂ ↦ mixtureViscosity 2 1 1) = fun _ ↦ (2 : ℝ) :=
    funext fun _ ↦ mixtureViscosity_one 2 1
  rw [hμ_fun]
  exact ⟨(discrepancy1_ne_einstein_trace_sq x).2, (discrepancy1_ne_unweighted_diag_sum_sq x).2⟩

end Discrepancy1

/-! ### 2. Discrepancy 2: Weak Inflow–Outflow SAT Outgoing Term (Section 3.1.1, lines 355–370) -/

section Discrepancy2

/-- Smooth inflow-shifted stagnation VOF solution (`ρL = 1`, `ρG = 1 / 2`, `μL = 1`, `μG = 1 / 2`,
`α ≡ 1`, `u = stagnationVel 1 (1 / 4)`, `p = stagnationPressure (1 / 2) 1 1 (1 / 4)`) evaluated at
`x₀ = 0` with outward unit normal `n = (-1, 0)`: satisfies both VOF formulations globally, has
strict inflow normal velocity `un = -1 < 0`, rotated boundary states `Φ₁ = [1, -1, 0]ᵀ` and
`Φ₂ = [0, 1 / 2, 0]ᵀ`, incoming characteristic `W⁻ = [-1, 1 / 2, 0]ᵀ`, and outgoing characteristic
`W⁺ = [0, -1 / 2, 0]ᵀ`. -/
theorem discrepancy2_inflow_state :
    let n : E₂ := WithLp.toLp 2 ![-1, 0]
    let u₀ : E₂ := stagnationVel 1 (1 / 4) 0
    let p₀ : ℝ := stagnationPressure (1 / 2) 1 1 (1 / 4) 0
    let Φ₁ : Fin 3 → ℝ := rotatedStatePhi1 n (transformedState 1 u₀ p₀)
    let Φ₂ : Fin 3 → ℝ := boundaryStatePhi2 p₀
      (viscousStress (fun _ ↦ 1) (stagnationVel 1 (1 / 4)) 0) n
    let un : ℝ := normalVel n u₀
    IsClassicalVOFSolutionOn 1 (1 / 2) 1 (1 / 2) (fun _ _ ↦ 1)
      (fun x _ ↦ stagnationVel 1 (1 / 4) x)
      (fun x _ ↦ stagnationPressure (1 / 2) 1 1 (1 / 4) x) univ univ ∧
    IsSkewSymmetricVOFSolutionOn (fun _ _ ↦ mixtureViscosity 1 (1 / 2) 1)
      (fun x _ ↦ transformedState (mixtureDensity 1 (1 / 2) 1) (stagnationVel 1 (1 / 4) x)
        (stagnationPressure (1 / 2) 1 1 (1 / 4) x)) univ univ ∧
    ‖n‖ = 1 ∧
    un = -1 ∧
    un < 0 ∧
    Φ₁ = ![1, -1, 0] ∧
    Φ₂ = ![0, 1 / 2, 0] ∧
    incomingW un 1 Φ₁ Φ₂ = ![-1, 1 / 2, 0] ∧
    outgoingW un 1 Φ₁ Φ₂ = ![0, -1 / 2, 0] := by
  intro n u₀ p₀ Φ₁ Φ₂ un
  have hρ_eq : mixtureDensity 1 (1 / 2) 1 = 1 := mixtureDensity_one 1 (1 / 2)
  have hρ_pos : 0 < mixtureDensity 1 (1 / 2) 1 := by rw [hρ_eq]; norm_num
  have hcl : IsClassicalVOFSolutionOn 1 (1 / 2) 1 (1 / 2) (fun _ _ ↦ 1)
      (fun x _ ↦ stagnationVel 1 (1 / 4) x)
      (fun x _ ↦ stagnationPressure (1 / 2) 1 1 (1 / 4) x) univ univ := by
    simpa only [hρ_eq] using
      isClassicalVOFSolutionOn_stagnation 1 (1 / 2) (1 / 2) 1 (1 / 4) hρ_pos univ univ
  have hskew : IsSkewSymmetricVOFSolutionOn (fun _ _ ↦ mixtureViscosity 1 (1 / 2) 1)
      (fun x _ ↦ transformedState (mixtureDensity 1 (1 / 2) 1) (stagnationVel 1 (1 / 4) x)
        (stagnationPressure (1 / 2) 1 1 (1 / 4) x)) univ univ := by
    have hs := isSkewSymmetricVOFSolutionOn_stagnation 1 (1 / 2) (1 / 2) 1 (1 / 4) hρ_pos univ univ
    simpa only [hρ_eq] using
      (hρ_eq.symm ▸ hs : IsSkewSymmetricVOFSolutionOn (fun _ _ ↦ mixtureViscosity 1 (1 / 2) 1)
        (fun x _ ↦ transformedState (mixtureDensity 1 (1 / 2) 1) (stagnationVel 1 (1 / 4) x)
          (stagnationPressure (1 / 2) 1 1 (1 / 4) x)) univ univ)
  have hn_norm : ‖n‖ = 1 := norm_toLp_unit_of_sq_sum (by norm_num)
  have hu₀_zero : u₀ 0 = 1 := by simp [u₀]
  have hu₀_one : u₀ 1 = 0 := by simp [u₀]
  have hp₀_eq : p₀ = 0 := by
    dsimp only [p₀]
    rw [stagnationPressure_def]
    simp only [PiLp.zero_apply]
    norm_num
  have hun_eq : un = -1 := by
    dsimp only [un]
    rw [normalVel_def, hu₀_zero, hu₀_one]
    change (-1 : ℝ) * 1 + 0 * 0 = -1
    norm_num
  have hut_eq : tangentialVel n u₀ = 0 := by
    rw [tangentialVel_def, hu₀_zero, hu₀_one]
    change -(0 : ℝ) * 1 + (-1) * 0 = 0
    norm_num
  have hΦ₁_eq : Φ₁ = ![1, -1, 0] := by
    dsimp only [Φ₁]
    rw [transformedState_def, Real.sqrt_one, rotatedStatePhi1_transformed,
      show normalVel n u₀ = un from rfl, hun_eq, hut_eq]
    ext i
    fin_cases i <;> norm_num
  have hΦ₂_eq : Φ₂ = ![0, 1 / 2, 0] := by
    dsimp only [Φ₂]
    rw [hp₀_eq, viscousStress_stagnationVel 1 1 (1 / 4) 0, boundaryStatePhi2_def]
    ext i
    fin_cases i <;> dsimp only
    · rfl
    · simp only [rotatedTractionVec_zero]
      change (-1 : ℝ) * (Matrix.diagonal ![2 * 1 * (1 / 4), -2 * 1 * (1 / 4)] 0 0 * (-1) +
          Matrix.diagonal ![2 * 1 * (1 / 4), -2 * 1 * (1 / 4)] 0 1 * 0) + 0 * _ = 1 / 2
      simp only [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, zero_ne_one,
        not_false_eq_true, Matrix.cons_val_zero]
      norm_num
    · simp only [rotatedTractionVec_one]
      change -(0 : ℝ) * _ + (-1) *
          (Matrix.diagonal ![2 * 1 * (1 / 4), -2 * 1 * (1 / 4)] 1 0 * (-1) +
            Matrix.diagonal ![2 * 1 * (1 / 4), -2 * 1 * (1 / 4)] 1 1 * 0) = 0
      simp only [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, one_ne_zero,
        not_false_eq_true]
      norm_num
  have hun_neg : un < 0 := by linarith
  have hWminus : incomingW un 1 Φ₁ Φ₂ = ![-1, 1 / 2, 0] := by
    rw [incomingW_of_neg _ _ _ hun_neg, hun_eq, hΦ₁_eq, hΦ₂_eq]
    ext i
    fin_cases i
    · change charVecW1 (-1) 1 ![1, -1, 0] ![0, 1 / 2, 0] 0 = -1
      rw [charVecW1_zero]; norm_num
    · change charVecW1 (-1) 1 ![1, -1, 0] ![0, 1 / 2, 0] 1 = 1 / 2
      rw [charVecW1_one]; norm_num
    · change charVecW1 (-1) 1 ![1, -1, 0] ![0, 1 / 2, 0] 2 = 0
      rw [charVecW1_two]; norm_num
  have hWplus : outgoingW un 1 Φ₁ Φ₂ = ![0, -1 / 2, 0] := by
    rw [outgoingW_of_neg _ _ _ hun_neg, hΦ₂_eq]
    ext i
    fin_cases i
    · change charVecW2 1 ![0, 1 / 2, 0] 0 = 0
      rw [charVecW2_zero]
    · change charVecW2 1 ![0, 1 / 2, 0] 1 = -1 / 2
      rw [charVecW2_one]; norm_num
    · change charVecW2 1 ![0, 1 / 2, 0] 2 = 0
      rw [charVecW2_two]; norm_num
  exact ⟨hcl, hskew, hn_norm, hun_eq, hun_neg, hΦ₁_eq, hΦ₂_eq, hWminus, hWplus⟩

/-- Explicit evaluation on the inflow state `un = -1`, `W⁺ = [0, -1 / 2, 0]ᵀ`,
`W⁻ = [-1, 1 / 2, 0]ᵀ`, and exact boundary data `G = √|Λ⁻| W⁻ = [-1, 1 / 2, 0]ᵀ`: the printed
expression `printedBTSAT3` equals `-3 / 2`, the external data bound `-Gᵀ G` equals `-5 / 4`, and
the repaired SAT functional `augmentedBoundaryTerm` at `σ₀ = 1` equals `-1`. -/
theorem discrepancy2_printedBTSAT3_values :
    let Wplus : Fin 3 → ℝ := ![0, -1 / 2, 0]
    let Wminus : Fin 3 → ℝ := ![-1, 1 / 2, 0]
    let G : Fin 3 → ℝ := sqrtAbsIncomingLambda (-1) *ᵥ Wminus
    G = ![-1, 1 / 2, 0] ∧
    inflowOutflowBC (-1) Wminus G = 0 ∧
    printedBTSAT3 (-1) Wplus Wminus G = -3 / 2 ∧
    -(G ⬝ᵥ G) = -5 / 4 ∧
    augmentedBoundaryTerm (-1) 1 Wplus Wminus G = -1 := by
  intro Wplus Wminus G
  have hG : G = ![-1, 1 / 2, 0] := by
    dsimp only [G]
    rw [sqrtAbsIncomingLambda_mulVec]
    norm_num [Wminus]
  have hBC : inflowOutflowBC (-1) Wminus G = 0 := by
    rw [inflowOutflowBC_def, sub_self]
  have hGdot : -(G ⬝ᵥ G) = -5 / 4 := by
    rw [hG]
    simp only [dotProduct, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hprinted : printedBTSAT3 (-1) Wplus Wminus G = -3 / 2 := by
    rw [printedBTSAT3_apply, hBC, outgoingLambda_mulVec, hG]
    simp only [dotProduct, Fin.sum_univ_three, Fin.isValue, Pi.zero_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Wplus, Wminus]
    norm_num
  have hrep : augmentedBoundaryTerm (-1) 1 Wplus Wminus G = -1 := by
    rw [augmentedBoundaryTerm_one_eq_sat3, hBC, outgoingLambda_mulVec, hG]
    simp only [dotProduct, Fin.sum_univ_three, Fin.isValue, Pi.zero_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Wplus]
    norm_num
  exact ⟨hG, hBC, hprinted, hGdot, hrep⟩

/-- For the inflow stagnation VOF boundary state at `x₀ = 0` with `G = √|Λ⁻| W⁻`, the printed
expression `printedBTSAT3` is strictly less than `-Gᵀ G` (refuting the printed lower bound
`≥ -Gᵀ G` and differing from `augmentedBoundaryTerm`), while the repaired `augmentedBoundaryTerm`
satisfies `-Gᵀ G ≤ augmentedBoundaryTerm`. -/
theorem discrepancy2_not_le_printedBTSAT3 :
    let n : E₂ := WithLp.toLp 2 ![-1, 0]
    let u₀ : E₂ := stagnationVel 1 (1 / 4) 0
    let p₀ : ℝ := stagnationPressure (1 / 2) 1 1 (1 / 4) 0
    let Φ₁ : Fin 3 → ℝ := rotatedStatePhi1 n (transformedState 1 u₀ p₀)
    let Φ₂ : Fin 3 → ℝ := boundaryStatePhi2 p₀
      (viscousStress (fun _ ↦ 1) (stagnationVel 1 (1 / 4)) 0) n
    let un : ℝ := normalVel n u₀
    let Wminus : Fin 3 → ℝ := incomingW un 1 Φ₁ Φ₂
    let Wplus : Fin 3 → ℝ := outgoingW un 1 Φ₁ Φ₂
    let G : Fin 3 → ℝ := sqrtAbsIncomingLambda un *ᵥ Wminus
    inflowOutflowBC un Wminus G = 0 ∧
    printedBTSAT3 un Wplus Wminus G < -(G ⬝ᵥ G) ∧
    ¬ (-(G ⬝ᵥ G) ≤ printedBTSAT3 un Wplus Wminus G) ∧
    printedBTSAT3 un Wplus Wminus G ≠ augmentedBoundaryTerm un 1 Wplus Wminus G ∧
    -(G ⬝ᵥ G) ≤ augmentedBoundaryTerm un 1 Wplus Wminus G := by
  intro n u₀ p₀ Φ₁ Φ₂ un Wminus Wplus G
  obtain ⟨_, _, _, hun_eq, _, _, _, hWm, hWp⟩ := discrepancy2_inflow_state
  obtain ⟨_, hBC, hpr, hGd, hrep⟩ := discrepancy2_printedBTSAT3_values
  dsimp only [G, Wminus, Wplus, un, Φ₁, Φ₂, u₀, p₀, n] at hun_eq hWm hWp hBC hpr hGd hrep ⊢
  rw [hWm, hWp, hun_eq]
  refine ⟨hBC, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Bundled smooth two-phase VOF inflow counterexample: there exist physical two-phase parameters
(`0 < ρG < ρL`, `0 < μG < μL`), a global smooth VOF solution `(α, u, p)` of both the classical and
skew-symmetric systems, a boundary point `x₀`, a unit normal `n`, and external inflow data `G` with
vanishing characteristic boundary residual `inflowOutflowBC = 0` such that `printedBTSAT3 < -Gᵀ G`,
whereas the repaired `augmentedBoundaryTerm` satisfies `-Gᵀ G ≤ augmentedBoundaryTerm`. -/
theorem discrepancy2_counterexample_vof_inflow :
    ∃ (ρL ρG μL μG : ℝ) (α : E₂ → ℝ → ℝ) (u : E₂ → ℝ → E₂) (p : E₂ → ℝ → ℝ)
      (x₀ n : E₂) (G : Fin 3 → ℝ),
      0 < ρG ∧ ρG < ρL ∧
      0 < μG ∧ μG < μL ∧
      (∀ x t, α x t ∈ Icc (0 : ℝ) 1) ∧
      (∀ x t, 0 < mixtureDensity ρL ρG (α x t)) ∧
      (∀ x t, 0 < mixtureViscosity μL μG (α x t)) ∧
      (∀ x t, spatialDiv (fun y ↦ u y t) x = 0) ∧
      IsClassicalVOFSolutionOn ρL ρG μL μG α u p univ univ ∧
      IsSkewSymmetricVOFSolutionOn (fun x t ↦ mixtureViscosity μL μG (α x t))
        (fun x t ↦ transformedState (mixtureDensity ρL ρG (α x t)) (u x t) (p x t)) univ univ ∧
      ‖n‖ = 1 ∧
      let ρ₀ := mixtureDensity ρL ρG (α x₀ 0)
      let φ₀ := Real.sqrt ρ₀
      let un := normalVel n (u x₀ 0)
      let Φ₁ := rotatedStatePhi1 n (transformedState ρ₀ (u x₀ 0) (p x₀ 0))
      let Φ₂ := boundaryStatePhi2 (p x₀ 0)
        (viscousStress (fun z ↦ mixtureViscosity μL μG (α z 0)) (fun z ↦ u z 0) x₀) n
      let Wminus := incomingW un φ₀ Φ₁ Φ₂
      let Wplus := outgoingW un φ₀ Φ₁ Φ₂
      un < 0 ∧
      inflowOutflowBC un Wminus G = 0 ∧
      printedBTSAT3 un Wplus Wminus G < -(G ⬝ᵥ G) ∧
      ¬ (-(G ⬝ᵥ G) ≤ printedBTSAT3 un Wplus Wminus G) ∧
      printedBTSAT3 un Wplus Wminus G ≠ augmentedBoundaryTerm un 1 Wplus Wminus G ∧
      -(G ⬝ᵥ G) ≤ augmentedBoundaryTerm un 1 Wplus Wminus G := by
  obtain ⟨hcl, hskew, hn, _, hun_neg, _, _, _, _⟩ := discrepancy2_inflow_state
  obtain ⟨hBC, hlt, hnotle, hne, hle⟩ := discrepancy2_not_le_printedBTSAT3
  dsimp only at hn hun_neg hBC hlt hnotle hne hle
  have hρ_eq : mixtureDensity 1 (1 / 2) 1 = 1 := mixtureDensity_one 1 (1 / 2)
  have hμ_fun : (fun _ : E₂ ↦ mixtureViscosity 1 (1 / 2) 1) = fun _ ↦ (1 : ℝ) :=
    funext fun _ ↦ mixtureViscosity_one 1 (1 / 2)
  refine ⟨1, 1 / 2, 1, 1 / 2, fun _ _ ↦ 1, fun x _ ↦ stagnationVel 1 (1 / 4) x,
    fun x _ ↦ stagnationPressure (1 / 2) 1 1 (1 / 4) x, 0, WithLp.toLp 2 ![-1, 0],
    sqrtAbsIncomingLambda (-1) *ᵥ ![-1, 1 / 2, 0],
    by norm_num, by norm_num, by norm_num, by norm_num,
    fun _ _ ↦ ⟨by norm_num, by norm_num⟩,
    fun _ _ ↦ by rw [hρ_eq]; norm_num,
    fun _ _ ↦ by rw [mixtureViscosity_one]; norm_num,
    fun x _ ↦ spatialDiv_stagnationVel 1 (1 / 4) x,
    hcl, hskew, hn, ?_⟩
  dsimp only
  rw [hρ_eq, Real.sqrt_one, hμ_fun]
  obtain ⟨_, _, _, hun_eq, _, _, _, hWm, _⟩ := discrepancy2_inflow_state
  dsimp only at hun_eq hWm
  have hG_match : sqrtAbsIncomingLambda (-1) *ᵥ ![-1, (1 / 2 : ℝ), 0] =
      sqrtAbsIncomingLambda (normalVel (WithLp.toLp 2 ![-1, 0]) (stagnationVel 1 (1 / 4) 0)) *ᵥ
        incomingW (normalVel (WithLp.toLp 2 ![-1, 0]) (stagnationVel 1 (1 / 4) 0)) 1
          (rotatedStatePhi1 (WithLp.toLp 2 ![-1, 0])
            (transformedState 1 (stagnationVel 1 (1 / 4) 0)
              (stagnationPressure (1 / 2) 1 1 (1 / 4) 0)))
          (boundaryStatePhi2 (stagnationPressure (1 / 2) 1 1 (1 / 4) 0)
            (viscousStress (fun _ ↦ 1) (stagnationVel 1 (1 / 4)) 0)
            (WithLp.toLp 2 ![-1, 0])) := by
    rw [hWm, hun_eq]
  rw [hG_match]
  exact ⟨hun_neg, hBC, hlt, hnotle, hne, hle⟩

end Discrepancy2

/-! ### 3. Discrepancy 3: Solid-Wall Traction Operator Entry (Section 3.1.2, line 415) -/

section Discrepancy3

/-- Planar Poiseuille two-phase VOF solution (`ρL = 2`, `ρG = 1`, `μL = 1`, `μG = 1 / 2`, `α ≡ 1`,
`u = poiseuilleVel 1`, `p = poiseuillePressure 1 1`) evaluated at the right vertical wall point
`xw = (1, 0)` with outward unit normal `n = (1, 0)`: satisfies both the classical and
skew-symmetric VOF PDE systems globally and obeys exact no-slip boundary conditions `u_n = 0` and
`u_t = 0`. -/
theorem discrepancy3_poiseuille_solid_wall :
    let xw : E₂ := WithLp.toLp 2 ![1, 0]
    let n : E₂ := WithLp.toLp 2 ![1, 0]
    IsClassicalVOFSolutionOn 2 1 1 (1 / 2) (fun _ _ ↦ 1) (fun x _ ↦ poiseuilleVel 1 x)
      (fun x _ ↦ poiseuillePressure 1 1 x) univ univ ∧
    IsSkewSymmetricVOFSolutionOn (fun _ _ ↦ mixtureViscosity 1 (1 / 2) 1)
      (fun x _ ↦ transformedState (mixtureDensity 2 1 1) (poiseuilleVel 1 x)
        (poiseuillePressure 1 1 x)) univ univ ∧
    ‖n‖ = 1 ∧
    normalVel n (poiseuilleVel 1 xw) = 0 ∧
    tangentialVel n (poiseuilleVel 1 xw) = 0 := by
  intro xw n
  have hρ_eq : mixtureDensity 2 1 1 = 2 := mixtureDensity_one 2 1
  have hμ_eq : mixtureViscosity 1 (1 / 2) 1 = 1 := mixtureViscosity_one 1 (1 / 2)
  have hρ_pos : 0 < mixtureDensity 2 1 1 := by rw [hρ_eq]; norm_num
  have hcl : IsClassicalVOFSolutionOn 2 1 1 (1 / 2) (fun _ _ ↦ 1) (fun x _ ↦ poiseuilleVel 1 x)
      (fun x _ ↦ poiseuillePressure 1 1 x) univ univ := by
    simpa only [hμ_eq] using isClassicalVOFSolutionOn_poiseuille 2 1 1 (1 / 2) 1 1 univ univ
  have hskew : IsSkewSymmetricVOFSolutionOn (fun _ _ ↦ mixtureViscosity 1 (1 / 2) 1)
      (fun x _ ↦ transformedState (mixtureDensity 2 1 1) (poiseuilleVel 1 x)
        (poiseuillePressure 1 1 x)) univ univ := by
    have hs := isSkewSymmetricVOFSolutionOn_poiseuille 1 (1 / 2) 1 hρ_pos univ univ
    simpa only [hμ_eq] using
      (hμ_eq.symm ▸ hs : IsSkewSymmetricVOFSolutionOn (fun _ _ ↦ mixtureViscosity 1 (1 / 2) 1)
        (fun x _ ↦ transformedState (mixtureDensity 2 1 1) (poiseuilleVel 1 x)
          (poiseuillePressure 1 1 x)) univ univ)
  have hn_norm : ‖n‖ = 1 := norm_toLp_unit_of_sq_sum (by norm_num)
  have hu_xw : poiseuilleVel 1 xw = 0 := by
    ext i
    fin_cases i
    · simp
    · simp only [Fin.mk_one, poiseuilleVel_one, PiLp.zero_apply]
      change 1 * (1 : ℝ) * (1 - 1) = 0
      norm_num
  rw [hu_xw, normalVel_zero_right, tangentialVel_zero_right]
  exact ⟨hcl, hskew, hn_norm, rfl, rfl⟩

/-- At the wall point `xw = (1, 0)` with outward unit normal `n = (1, 0)`, the boundary
pressure-traction vector `Φ₂ = [p, τ_n, τ_t]ᵀ` of Poiseuille flow (`μ ≡ 1`, `κ = 1`) equals
`[0, 0, -1]ᵀ`. -/
theorem discrepancy3_boundaryStatePhi2_eq :
    let xw : E₂ := WithLp.toLp 2 ![1, 0]
    let n : E₂ := WithLp.toLp 2 ![1, 0]
    boundaryStatePhi2 (poiseuillePressure 1 1 xw)
      (viscousStress (fun _ ↦ 1) (poiseuilleVel 1) xw) n = ![0, 0, -1] := by
  intro xw n
  have hp : poiseuillePressure 1 1 xw = 0 := by
    rw [poiseuillePressure_def]
    change -2 * 1 * 1 * (0 : ℝ) = 0
    norm_num
  rw [hp, viscousStress_poiseuilleVel 1 1 xw, boundaryStatePhi2_def]
  ext i
  fin_cases i <;> dsimp only
  · rfl
  · simp only [rotatedTractionVec_zero, Matrix.of_apply, ↓reduceIte, Fin.isValue, zero_ne_one,
      one_ne_zero]
    change (1 : ℝ) * (0 * 1 + 1 * 1 * (1 - 2 * 1) * 0) + 0 * _ = 0
    norm_num
  · simp only [rotatedTractionVec_one, Matrix.of_apply, ↓reduceIte, Fin.isValue, zero_ne_one,
      one_ne_zero]
    change -(0 : ℝ) * _ + 1 * (1 * 1 * (1 - 2 * 1) * 1 + 0 * 0) = -1
    norm_num

/-- Applying the repaired solid-wall trace operator `traceOpR2Rep` (`(1, 3)` entry `T_{r_{12}}`)
to the transformed Poiseuille state `Φ(y) = transformedState 2 (poiseuilleVel 1 y)
(poiseuillePressure 1 1 y)` at `xw = (1, 0)` recovers `[0, 0, -1]ᵀ = Φ₂`. -/
theorem discrepancy3_traceOpR2Rep_eq :
    let xw : E₂ := WithLp.toLp 2 ![1, 0]
    let n : E₂ := WithLp.toLp 2 ![1, 0]
    traceOpR2Rep (fun _ ↦ 1) n
      (fun y ↦ transformedState 2 (poiseuilleVel 1 y) (poiseuillePressure 1 1 y)) xw =
      ![0, 0, -1] := by
  intro xw n
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hΦ_eq : (fun y ↦ transformedState 2 (poiseuilleVel 1 y) (poiseuillePressure 1 1 y)) =
      fun y ↦ ![Real.sqrt 2, Real.sqrt 2 * poiseuilleVel 1 y 0,
        Real.sqrt 2 * poiseuilleVel 1 y 1, poiseuillePressure 1 1 y] :=
    funext fun y ↦ transformedState_def 2 (poiseuilleVel 1 y) (poiseuillePressure 1 1 y)
  have hrep := traceOpR2Rep_eq_boundaryStatePhi2_of_continuousAt (fun _ ↦ 1) n
    (fun _ ↦ Real.sqrt 2) (poiseuillePressure 1 1) (poiseuilleVel 1)
    (x := xw) continuousAt_const hsqrt_ne
  dsimp only at hrep
  rw [hΦ_eq, hrep, ← viscousStress_def (fun _ ↦ 1) (poiseuilleVel 1) xw]
  exact discrepancy3_boundaryStatePhi2_eq

/-- Applying the printed solid-wall trace operator `traceOpR2Printed` (repeating `T_{r_{11}}` in
entry `(1, 3)`) to the transformed Poiseuille state at `xw = (1, 0)` yields `[0, -2, -1]ᵀ`, which
differs from the physical boundary traction vector `Φ₂ = [0, 0, -1]ᵀ`. -/
theorem discrepancy3_traceOpR2Printed_eq_and_ne :
    let xw : E₂ := WithLp.toLp 2 ![1, 0]
    let n : E₂ := WithLp.toLp 2 ![1, 0]
    let Φ : E₂ → Fin 4 → ℝ :=
      fun y ↦ transformedState 2 (poiseuilleVel 1 y) (poiseuillePressure 1 1 y)
    traceOpR2Printed (fun _ ↦ 1) n Φ xw = ![0, -2, -1] ∧
    traceOpR2Printed (fun _ ↦ 1) n Φ xw ≠
      boundaryStatePhi2 (poiseuillePressure 1 1 xw)
        (viscousStress (fun _ ↦ 1) (poiseuilleVel 1) xw) n := by
  intro xw n Φ
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hcomp1 : (fun y ↦ (1 / Φ y 0) * Φ y 1) = fun _ ↦ 0 := by
    funext y
    simp [Φ]
  have hcomp2 : (fun y ↦ (1 / Φ y 0) * Φ y 2) = fun y ↦ poiseuilleVel 1 y 1 := by
    funext y
    simp only [Φ, transformedState_zero, transformedState_two]
    field_simp [hsqrt_ne]
  have heval : traceOpR2Printed (fun _ ↦ 1) n Φ xw = ![0, -2, -1] := by
    ext i
    fin_cases i
    · change traceOpR2Printed (fun _ ↦ 1) n Φ xw 0 = 0
      rw [traceOpR2Printed_zero]
      simp only [Φ, transformedState_three, poiseuillePressure_def]
      change -2 * 1 * 1 * (0 : ℝ) = 0
      norm_num
    · change traceOpR2Printed (fun _ ↦ 1) n Φ xw 1 = -2
      rw [traceOpR2Printed_one, hcomp1, hcomp2, tractionEntryOp_zero_zero,
        tractionEntryOp_zero_zero, partialDeriv_poiseuille_one, partialDeriv_poiseuille_one]
      simp only [partialDeriv_const, mul_zero, add_zero, zero_add, ↓reduceIte, Fin.isValue,
        one_ne_zero]
      change 1 * (2 * (1 : ℝ) ^ 2 * (1 * (1 - 2 * 1))) = -2
      norm_num
    · change traceOpR2Printed (fun _ ↦ 1) n Φ xw 2 = -1
      rw [traceOpR2Printed_two, hcomp1, hcomp2, tractionEntryOp_one_zero,
        tractionEntryOp_one_one, partialDeriv_poiseuille_one, partialDeriv_poiseuille_one]
      simp only [partialDeriv_const, mul_zero, add_zero, zero_add, ↓reduceIte, Fin.isValue,
        one_ne_zero]
      change 1 * (((1 : ℝ) ^ 2 - 0 ^ 2) * (1 * (1 - 2 * 1))) = -1
      norm_num
  refine ⟨heval, ?_⟩
  rw [heval, discrepancy3_boundaryStatePhi2_eq]
  intro hcontra
  have h1 := congr_fun hcontra 1
  norm_num at h1

/-- Bundled smooth two-phase VOF solid-wall counterexample: there exist physical two-phase
parameters (`0 < ρG < ρL`, `0 < μG < μL`), a global smooth VOF solution `(α, u, p)` of both the
classical and skew-symmetric systems, a wall point `xw`, and a unit normal `n` satisfying the exact
no-slip wall conditions `u_n = 0` and `u_t = 0` such that `traceOpR2Rep` equals `Φ₂ = [p, τ_n,
τ_t]ᵀ` whereas `traceOpR2Printed` does not. -/
theorem discrepancy3_counterexample_vof_solid_wall :
    ∃ (ρL ρG μL μG : ℝ) (α : E₂ → ℝ → ℝ) (u : E₂ → ℝ → E₂) (p : E₂ → ℝ → ℝ) (xw n : E₂),
      0 < ρG ∧ ρG < ρL ∧
      0 < μG ∧ μG < μL ∧
      (∀ x t, α x t ∈ Icc (0 : ℝ) 1) ∧
      (∀ x t, 0 < mixtureDensity ρL ρG (α x t)) ∧
      (∀ x t, 0 < mixtureViscosity μL μG (α x t)) ∧
      (∀ x t, spatialDiv (fun y ↦ u y t) x = 0) ∧
      IsClassicalVOFSolutionOn ρL ρG μL μG α u p univ univ ∧
      IsSkewSymmetricVOFSolutionOn (fun x t ↦ mixtureViscosity μL μG (α x t))
        (fun x t ↦ transformedState (mixtureDensity ρL ρG (α x t)) (u x t) (p x t)) univ univ ∧
      ‖n‖ = 1 ∧
      normalVel n (u xw 0) = 0 ∧
      tangentialVel n (u xw 0) = 0 ∧
      traceOpR2Rep (fun y ↦ mixtureViscosity μL μG (α y 0)) n
        (fun y ↦ transformedState (mixtureDensity ρL ρG (α y 0)) (u y 0) (p y 0)) xw =
        boundaryStatePhi2 (p xw 0)
          (viscousStress (fun y ↦ mixtureViscosity μL μG (α y 0)) (fun y ↦ u y 0) xw) n ∧
      traceOpR2Printed (fun y ↦ mixtureViscosity μL μG (α y 0)) n
        (fun y ↦ transformedState (mixtureDensity ρL ρG (α y 0)) (u y 0) (p y 0)) xw ≠
        boundaryStatePhi2 (p xw 0)
          (viscousStress (fun y ↦ mixtureViscosity μL μG (α y 0)) (fun y ↦ u y 0) xw) n := by
  obtain ⟨hcl, hskew, hn, hun0, hut0⟩ := discrepancy3_poiseuille_solid_wall
  dsimp only at hn hun0 hut0
  have hρ_eq : mixtureDensity 2 1 1 = 2 := mixtureDensity_one 2 1
  have hμ_fun : (fun _ : E₂ ↦ mixtureViscosity 1 (1 / 2) 1) = fun _ ↦ (1 : ℝ) :=
    funext fun _ ↦ mixtureViscosity_one 1 (1 / 2)
  refine ⟨2, 1, 1, 1 / 2, fun _ _ ↦ 1, fun x _ ↦ poiseuilleVel 1 x,
    fun x _ ↦ poiseuillePressure 1 1 x, WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, 0],
    by norm_num, by norm_num, by norm_num, by norm_num,
    fun _ _ ↦ ⟨by norm_num, by norm_num⟩,
    fun _ _ ↦ by rw [hρ_eq]; norm_num,
    fun _ _ ↦ by rw [mixtureViscosity_one]; norm_num,
    fun x _ ↦ spatialDiv_poiseuilleVel 1 x,
    hcl, hskew, hn, hun0, hut0, ?_, ?_⟩
  · dsimp only
    rw [hρ_eq, hμ_fun]
    exact discrepancy3_traceOpR2Rep_eq.trans discrepancy3_boundaryStatePhi2_eq.symm
  · dsimp only
    rw [hρ_eq, hμ_fun]
    exact discrepancy3_traceOpR2Printed_eq_and_ne.2

end Discrepancy3

end Papers.arxiv_2406_19525
