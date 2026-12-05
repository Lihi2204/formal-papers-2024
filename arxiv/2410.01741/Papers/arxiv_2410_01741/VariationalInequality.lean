module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiwei Wu, Xun Li, Qingxin Meng,
   "Discrete-Time LQ Stochastic Two-Person Nonzero-Sum Difference Games with Random
   Coefficients: Open-Loop Nash Equilibrium", arXiv:2410.01741,
   https://arxiv.org/abs/2410.01741. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_01741/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2410_01741.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Variational Inequality for Open-Loop Nash Equilibrium

This module formalizes Section 3 of Yiwei Wu, Xun Li, and Qingxin Meng,
*Discrete-Time LQ Stochastic Two-Person Non-zero-Sum Difference Games with Random Coefficients:
Open-Loop Nash Equilibrium* (`arXiv:2410.01741`, compiled source
`Manuscript-Modified-Version20250620.tex`):

- The Gâteaux derivative functionals (`gateauxDeriv1`, `gateauxDeriv2`), their integrability under
  `UnitCondVarNoise` and Assumptions 2.1–2.2, and homogeneity/negation in the perturbation
  direction.
- Exact quadratic perturbation expansions (`cost1_add_smul_u`, `cost2_add_smul_v`) of the two cost
  functionals along affine control perturbations, correcting the redundant factor `1 / 2` before
  `ε² 𝒥ᵢ⁰` in `\label{eq:3.8}` (since `homCost1` and `homCost2` already carry the `1 / 2` factor).
- Gâteaux differentiability of both cost functionals (`hasDerivAt_cost1`, `tendsto_cost1_gateaux`,
  `hasDerivAt_cost2`, `tendsto_cost2_gateaux`), established directly under `UnitCondVarNoise` and
  Assumptions 2.1–2.2 without needing Assumption 2.3.
- Nonnegativity of the homogeneous quadratic cost functionals (`homCost1_nonneg`,
  `homCost2_nonneg`) under Assumption 2.3 via the Schur-complement completion of squares.
- Necessary and sufficient variational-inequality characterization of open-loop Nash equilibria
  (`isOpenLoopNashEquilibrium_iff_gateauxDeriv_zero`).

## Main declarations

- `Papers.arxiv_2410_01741.gateauxDeriv1Integrand`,
  `Papers.arxiv_2410_01741.gateauxDeriv1`,
  `Papers.arxiv_2410_01741.gateauxDeriv2Integrand`,
  `Papers.arxiv_2410_01741.gateauxDeriv2`
- `Papers.arxiv_2410_01741.gateauxDeriv1Integrand_integrable`,
  `Papers.arxiv_2410_01741.gateauxDeriv2Integrand_integrable`
- `Papers.arxiv_2410_01741.gateauxDeriv1_add_dir`,
  `Papers.arxiv_2410_01741.gateauxDeriv1_smul_dir`,
  `Papers.arxiv_2410_01741.gateauxDeriv1_neg_dir`,
  `Papers.arxiv_2410_01741.gateauxDeriv2_add_dir`,
  `Papers.arxiv_2410_01741.gateauxDeriv2_smul_dir`,
  `Papers.arxiv_2410_01741.gateauxDeriv2_neg_dir`
- `Papers.arxiv_2410_01741.cost1_add_smul_u`,
  `Papers.arxiv_2410_01741.cost2_add_smul_v`
- `Papers.arxiv_2410_01741.hasDerivAt_cost1`,
  `Papers.arxiv_2410_01741.tendsto_cost1_gateaux`,
  `Papers.arxiv_2410_01741.hasDerivAt_cost2`,
  `Papers.arxiv_2410_01741.tendsto_cost2_gateaux`
- `Papers.arxiv_2410_01741.homCost1_nonneg`,
  `Papers.arxiv_2410_01741.homCost2_nonneg`
- `Papers.arxiv_2410_01741.IsOpenLoopNashEquilibrium.gateauxDeriv1_eq_zero`,
  `Papers.arxiv_2410_01741.IsOpenLoopNashEquilibrium.gateauxDeriv2_eq_zero`,
  `Papers.arxiv_2410_01741.isOpenLoopNashEquilibrium_of_gateauxDeriv_zero`,
  `Papers.arxiv_2410_01741.isOpenLoopNashEquilibrium_iff_gateauxDeriv_zero`

## Source correspondence

- `Manuscript-Modified-Version20250620.tex`:
  - `\label{eq:3.1}`: `gateauxDeriv1Integrand`, `gateauxDeriv1`.
  - `\label{eq:3.8}`: `cost1_add_smul_u` (and symmetrically `cost2_add_smul_v`).
  - `\label{lem:3.1}`, `\label{eq:3.9}`: `hasDerivAt_cost1`, `tendsto_cost1_gateaux`.
  - `\label{lem:3.2}`, `\label{eq:3.10}`: `gateauxDeriv2Integrand`, `gateauxDeriv2`,
    `hasDerivAt_cost2`, `tendsto_cost2_gateaux`.
  - `\label{thm:3.3}`, `\label{eq:3.12}`:
    `IsOpenLoopNashEquilibrium.gateauxDeriv1_eq_zero`,
    `IsOpenLoopNashEquilibrium.gateauxDeriv2_eq_zero`,
    `isOpenLoopNashEquilibrium_of_gateauxDeriv_zero`,
    `isOpenLoopNashEquilibrium_iff_gateauxDeriv_zero`.

## Formalization Notes

In `\label{eq:3.8}` and `\label{eq:3.14}`, the coefficient of the quadratic remainder is written
as $\frac{1}{2} \epsilon^2 \mathcal{J}_1^0(0, 0; \mathbf{w}, \mathbf{0})$, whereas
$\mathcal{J}_1^0$ in `\label{eq:2.9}` already includes the factor $\frac{1}{2}$; the exact
coefficient is $\epsilon^2$, which leaves the derivative limit and nonnegativity unchanged.
-/

public section

open MeasureTheory
open scoped ENNReal Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2410_01741

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N n m l : ℕ}

/-! ### Section 1: Gâteaux derivative functionals -/

section GateauxFunctionals

/-- Pointwise integrand of Player 1's Gâteaux derivative functional evaluated at control pair
`(u, v)` in direction `w`. -/
def gateauxDeriv1Integrand (G : LinearQuadraticGame Ω mΩ N n m l) (ξ : Fin n → ℝ)
    (u : Fin N → Ω → (Fin m → ℝ)) (v : Fin N → Ω → (Fin l → ℝ))
    (w : Fin N → Ω → (Fin m → ℝ)) (ω : Ω) : ℝ :=
  let x := stateProcess G ξ u v
  let xw := homStateProcess G w 0
  (G.G_N ω *ᵥ x (Fin.last N) ω + G.g_N ω) ⬝ᵥ xw (Fin.last N) ω +
    ∑ k : Fin N,
      ((G.Q k ω *ᵥ x k.castSucc ω + (G.L k ω)ᵀ *ᵥ u k ω + G.q k ω) ⬝ᵥ xw k.castSucc ω +
        (G.L k ω *ᵥ x k.castSucc ω + G.R k ω *ᵥ u k ω + G.ρ k ω) ⬝ᵥ w k ω)

/-- Definitional unfolding of `gateauxDeriv1Integrand`. -/
theorem gateauxDeriv1Integrand_def (G : LinearQuadraticGame Ω mΩ N n m l) (ξ : Fin n → ℝ)
    (u : Fin N → Ω → (Fin m → ℝ)) (v : Fin N → Ω → (Fin l → ℝ))
    (w : Fin N → Ω → (Fin m → ℝ)) (ω : Ω) :
    gateauxDeriv1Integrand G ξ u v w ω =
      let x := stateProcess G ξ u v
      let xw := homStateProcess G w 0
      (G.G_N ω *ᵥ x (Fin.last N) ω + G.g_N ω) ⬝ᵥ xw (Fin.last N) ω +
        ∑ k : Fin N,
          ((G.Q k ω *ᵥ x k.castSucc ω + (G.L k ω)ᵀ *ᵥ u k ω + G.q k ω) ⬝ᵥ xw k.castSucc ω +
            (G.L k ω *ᵥ x k.castSucc ω + G.R k ω *ᵥ u k ω + G.ρ k ω) ⬝ᵥ w k ω) := by
  rfl

/-- Player 1's Gâteaux derivative functional evaluated at `(u, v)` in direction `w`. -/
noncomputable def gateauxDeriv1 (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (ξ : Fin n → ℝ) (u : Fin N → Ω → (Fin m → ℝ)) (v : Fin N → Ω → (Fin l → ℝ))
    (w : Fin N → Ω → (Fin m → ℝ)) : ℝ :=
  ∫ ω, gateauxDeriv1Integrand G ξ u v w ω ∂μ

/-- Definitional unfolding of `gateauxDeriv1`. -/
theorem gateauxDeriv1_def (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω) (ξ : Fin n → ℝ)
    (u : Fin N → Ω → (Fin m → ℝ)) (v : Fin N → Ω → (Fin l → ℝ))
    (w : Fin N → Ω → (Fin m → ℝ)) :
    gateauxDeriv1 G μ ξ u v w = ∫ ω, gateauxDeriv1Integrand G ξ u v w ω ∂μ := by
  rfl

/-- Pointwise integrand of Player 2's Gâteaux derivative functional evaluated at control pair
`(u, v)` in direction `z`. -/
def gateauxDeriv2Integrand (G : LinearQuadraticGame Ω mΩ N n m l) (ξ : Fin n → ℝ)
    (u : Fin N → Ω → (Fin m → ℝ)) (v : Fin N → Ω → (Fin l → ℝ))
    (z : Fin N → Ω → (Fin l → ℝ)) (ω : Ω) : ℝ :=
  let x := stateProcess G ξ u v
  let xz := homStateProcess G 0 z
  (G.H_N ω *ᵥ x (Fin.last N) ω + G.h_N ω) ⬝ᵥ xz (Fin.last N) ω +
    ∑ k : Fin N,
      ((G.P k ω *ᵥ x k.castSucc ω + (G.M k ω)ᵀ *ᵥ v k ω + G.p k ω) ⬝ᵥ xz k.castSucc ω +
        (G.M k ω *ᵥ x k.castSucc ω + G.S k ω *ᵥ v k ω + G.θ k ω) ⬝ᵥ z k ω)

/-- Definitional unfolding of `gateauxDeriv2Integrand`. -/
theorem gateauxDeriv2Integrand_def (G : LinearQuadraticGame Ω mΩ N n m l) (ξ : Fin n → ℝ)
    (u : Fin N → Ω → (Fin m → ℝ)) (v : Fin N → Ω → (Fin l → ℝ))
    (z : Fin N → Ω → (Fin l → ℝ)) (ω : Ω) :
    gateauxDeriv2Integrand G ξ u v z ω =
      let x := stateProcess G ξ u v
      let xz := homStateProcess G 0 z
      (G.H_N ω *ᵥ x (Fin.last N) ω + G.h_N ω) ⬝ᵥ xz (Fin.last N) ω +
        ∑ k : Fin N,
          ((G.P k ω *ᵥ x k.castSucc ω + (G.M k ω)ᵀ *ᵥ v k ω + G.p k ω) ⬝ᵥ xz k.castSucc ω +
            (G.M k ω *ᵥ x k.castSucc ω + G.S k ω *ᵥ v k ω + G.θ k ω) ⬝ᵥ z k ω) := by
  rfl

/-- Player 2's Gâteaux derivative functional evaluated at `(u, v)` in direction `z`. -/
noncomputable def gateauxDeriv2 (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (ξ : Fin n → ℝ) (u : Fin N → Ω → (Fin m → ℝ)) (v : Fin N → Ω → (Fin l → ℝ))
    (z : Fin N → Ω → (Fin l → ℝ)) : ℝ :=
  ∫ ω, gateauxDeriv2Integrand G ξ u v z ω ∂μ

/-- Definitional unfolding of `gateauxDeriv2`. -/
theorem gateauxDeriv2_def (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω) (ξ : Fin n → ℝ)
    (u : Fin N → Ω → (Fin m → ℝ)) (v : Fin N → Ω → (Fin l → ℝ))
    (z : Fin N → Ω → (Fin l → ℝ)) :
    gateauxDeriv2 G μ ξ u v z = ∫ ω, gateauxDeriv2Integrand G ξ u v z ω ∂μ := by
  rfl

/-- Under `UnitCondVarNoise` and admissible state and cost coefficients, Player 1's Gâteaux
derivative integrand is integrable for all admissible controls `u, v, w`. -/
theorem gateauxDeriv1Integrand_integrable {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : LinearQuadraticGame Ω mΩ N n m l}
    (hw : UnitCondVarNoise μ G) (h21 : AdmissibleStateCoeffs μ G) (h22 : AdmissibleCostCoeffs μ G)
    (ξ : Fin n → ℝ) {u w : Fin N → Ω → (Fin m → ℝ)} {v : Fin N → Ω → (Fin l → ℝ)}
    (hu : IsAdmissibleU G μ u) (hv : IsAdmissibleV G μ v) (hw_adm : IsAdmissibleU G μ w) :
    Integrable (gateauxDeriv1Integrand G ξ u v w) μ := by
  have hx := isAdmissibleState_iff.mp (stateProcess_admissible hw h21 ξ hu hv)
  have hv0 : IsAdmissibleV G μ 0 := (isAdmissibleV_def G μ 0).mpr (isAdmissibleProcess_zero _ _)
  have hxw := isAdmissibleState_iff.mp (homStateProcess_admissible hw h21 hw_adm hv0)
  have hu' := isAdmissibleU_iff.mp hu
  have hw' := isAdmissibleU_iff.mp hw_adm
  have ⟨hGN, _, hgN, _, hrun⟩ := admissibleCostCoeffs_iff.mp h22
  have hterm : Integrable
      (fun ω ↦ (G.G_N ω *ᵥ stateProcess G ξ u v (Fin.last N) ω + G.g_N ω) ⬝ᵥ
        homStateProcess G w 0 (Fin.last N) ω) μ :=
    ((hGN.2.1.mulVec_of_memLp_top_memLp_two (hx (Fin.last N)).2).add
      hgN.2).integrable_dotProduct_of_memLp_two (hxw (Fin.last N)).2
  refine hterm.add (integrable_finsetSum Finset.univ fun k _ ↦ ?_)
  have ⟨hQ, _, hL, _, hR, _, hq, _, hρ, _⟩ := hrun k
  have h1 : Integrable
      (fun ω ↦ (G.Q k ω *ᵥ stateProcess G ξ u v k.castSucc ω + (G.L k ω)ᵀ *ᵥ u k ω + G.q k ω) ⬝ᵥ
        homStateProcess G w 0 k.castSucc ω) μ :=
    (((hQ.2.1.mulVec_of_memLp_top_memLp_two (hx k.castSucc).2).add
      (hL.2.transpose_matrix.mulVec_of_memLp_top_memLp_two (hu' k).2)).add
        hq.2).integrable_dotProduct_of_memLp_two (hxw k.castSucc).2
  have h2 : Integrable
      (fun ω ↦ (G.L k ω *ᵥ stateProcess G ξ u v k.castSucc ω + G.R k ω *ᵥ u k ω + G.ρ k ω) ⬝ᵥ
        w k ω) μ :=
    (((hL.2.mulVec_of_memLp_top_memLp_two (hx k.castSucc).2).add
      (hR.2.1.mulVec_of_memLp_top_memLp_two (hu' k).2)).add
        hρ.2).integrable_dotProduct_of_memLp_two (hw' k).2
  exact h1.add h2

/-- Under `UnitCondVarNoise` and admissible state and cost coefficients, Player 2's Gâteaux
derivative integrand is integrable for all admissible controls `u, v, z`. -/
theorem gateauxDeriv2Integrand_integrable {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : LinearQuadraticGame Ω mΩ N n m l}
    (hw : UnitCondVarNoise μ G) (h21 : AdmissibleStateCoeffs μ G) (h22 : AdmissibleCostCoeffs μ G)
    (ξ : Fin n → ℝ) {u : Fin N → Ω → (Fin m → ℝ)} {v z : Fin N → Ω → (Fin l → ℝ)}
    (hu : IsAdmissibleU G μ u) (hv : IsAdmissibleV G μ v) (hz_adm : IsAdmissibleV G μ z) :
    Integrable (gateauxDeriv2Integrand G ξ u v z) μ := by
  have hx := isAdmissibleState_iff.mp (stateProcess_admissible hw h21 ξ hu hv)
  have hu0 : IsAdmissibleU G μ 0 := (isAdmissibleU_def G μ 0).mpr (isAdmissibleProcess_zero _ _)
  have hxz := isAdmissibleState_iff.mp (homStateProcess_admissible hw h21 hu0 hz_adm)
  have hv' := isAdmissibleV_iff.mp hv
  have hz' := isAdmissibleV_iff.mp hz_adm
  have ⟨_, hHN, _, hhN, hrun⟩ := admissibleCostCoeffs_iff.mp h22
  have hterm : Integrable
      (fun ω ↦ (G.H_N ω *ᵥ stateProcess G ξ u v (Fin.last N) ω + G.h_N ω) ⬝ᵥ
        homStateProcess G 0 z (Fin.last N) ω) μ :=
    ((hHN.2.1.mulVec_of_memLp_top_memLp_two (hx (Fin.last N)).2).add
      hhN.2).integrable_dotProduct_of_memLp_two (hxz (Fin.last N)).2
  refine hterm.add (integrable_finsetSum Finset.univ fun k _ ↦ ?_)
  have ⟨_, hP, _, hM, _, hS, _, hp, _, hθ⟩ := hrun k
  have h1 : Integrable
      (fun ω ↦ (G.P k ω *ᵥ stateProcess G ξ u v k.castSucc ω + (G.M k ω)ᵀ *ᵥ v k ω + G.p k ω) ⬝ᵥ
        homStateProcess G 0 z k.castSucc ω) μ :=
    (((hP.2.1.mulVec_of_memLp_top_memLp_two (hx k.castSucc).2).add
      (hM.2.transpose_matrix.mulVec_of_memLp_top_memLp_two (hv' k).2)).add
        hp.2).integrable_dotProduct_of_memLp_two (hxz k.castSucc).2
  have h2 : Integrable
      (fun ω ↦ (G.M k ω *ᵥ stateProcess G ξ u v k.castSucc ω + G.S k ω *ᵥ v k ω + G.θ k ω) ⬝ᵥ
        z k ω) μ :=
    (((hM.2.mulVec_of_memLp_top_memLp_two (hx k.castSucc).2).add
      (hS.2.1.mulVec_of_memLp_top_memLp_two (hv' k).2)).add
        hθ.2).integrable_dotProduct_of_memLp_two (hz' k).2
  exact h1.add h2

/-- Additivity of Player 1's Gâteaux derivative functional in the perturbation direction. -/
theorem gateauxDeriv1_add_dir {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : LinearQuadraticGame Ω mΩ N n m l}
    (hw : UnitCondVarNoise μ G) (h21 : AdmissibleStateCoeffs μ G) (h22 : AdmissibleCostCoeffs μ G)
    (ξ : Fin n → ℝ) {u w₁ w₂ : Fin N → Ω → (Fin m → ℝ)} {v : Fin N → Ω → (Fin l → ℝ)}
    (hu : IsAdmissibleU G μ u) (hv : IsAdmissibleV G μ v)
    (hw₁ : IsAdmissibleU G μ w₁) (hw₂ : IsAdmissibleU G μ w₂) :
    gateauxDeriv1 G μ ξ u v (fun k ω ↦ w₁ k ω + w₂ k ω) =
      gateauxDeriv1 G μ ξ u v w₁ + gateauxDeriv1 G μ ξ u v w₂ := by
  have hi₁ := gateauxDeriv1Integrand_integrable hw h21 h22 ξ hu hv hw₁
  have hi₂ := gateauxDeriv1Integrand_integrable hw h21 h22 ξ hu hv hw₂
  rw [gateauxDeriv1_def, gateauxDeriv1_def, gateauxDeriv1_def, ← integral_add hi₁ hi₂]
  congr 1 with ω
  rw [gateauxDeriv1Integrand_def, gateauxDeriv1Integrand_def, gateauxDeriv1Integrand_def]
  simp only [homStateProcess_add_u, dotProduct_add, Finset.sum_add_distrib]
  ring

/-- Homogeneity of Player 1's Gâteaux derivative functional under scalar multiplication of the
perturbation direction. -/
theorem gateauxDeriv1_smul_dir (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (ξ : Fin n → ℝ) (u : Fin N → Ω → (Fin m → ℝ)) (v : Fin N → Ω → (Fin l → ℝ))
    (w : Fin N → Ω → (Fin m → ℝ)) (c : ℝ) :
    gateauxDeriv1 G μ ξ u v (fun k ω ↦ c • w k ω) = c * gateauxDeriv1 G μ ξ u v w := by
  rw [gateauxDeriv1_def, gateauxDeriv1_def, ← integral_const_mul]
  congr 1 with ω
  rw [gateauxDeriv1Integrand_def, gateauxDeriv1Integrand_def]
  simp only [homStateProcess_smul_u, dotProduct_smul, smul_eq_mul, Finset.mul_sum, mul_add]

/-- Negating the perturbation direction negates Player 1's Gâteaux derivative functional. -/
theorem gateauxDeriv1_neg_dir (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (ξ : Fin n → ℝ) (u : Fin N → Ω → (Fin m → ℝ)) (v : Fin N → Ω → (Fin l → ℝ))
    (w : Fin N → Ω → (Fin m → ℝ)) :
    gateauxDeriv1 G μ ξ u v (-w) = -gateauxDeriv1 G μ ξ u v w := by
  have hneg : (-w) = fun k ω ↦ (-1 : ℝ) • w k ω := by
    funext k ω; simp
  rw [hneg, gateauxDeriv1_smul_dir]
  ring

/-- Additivity of Player 2's Gâteaux derivative functional in the perturbation direction. -/
theorem gateauxDeriv2_add_dir {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : LinearQuadraticGame Ω mΩ N n m l}
    (hw : UnitCondVarNoise μ G) (h21 : AdmissibleStateCoeffs μ G) (h22 : AdmissibleCostCoeffs μ G)
    (ξ : Fin n → ℝ) {u : Fin N → Ω → (Fin m → ℝ)} {v z₁ z₂ : Fin N → Ω → (Fin l → ℝ)}
    (hu : IsAdmissibleU G μ u) (hv : IsAdmissibleV G μ v)
    (hz₁ : IsAdmissibleV G μ z₁) (hz₂ : IsAdmissibleV G μ z₂) :
    gateauxDeriv2 G μ ξ u v (fun k ω ↦ z₁ k ω + z₂ k ω) =
      gateauxDeriv2 G μ ξ u v z₁ + gateauxDeriv2 G μ ξ u v z₂ := by
  have hi₁ := gateauxDeriv2Integrand_integrable hw h21 h22 ξ hu hv hz₁
  have hi₂ := gateauxDeriv2Integrand_integrable hw h21 h22 ξ hu hv hz₂
  rw [gateauxDeriv2_def, gateauxDeriv2_def, gateauxDeriv2_def, ← integral_add hi₁ hi₂]
  congr 1 with ω
  rw [gateauxDeriv2Integrand_def, gateauxDeriv2Integrand_def, gateauxDeriv2Integrand_def]
  simp only [homStateProcess_add_v, dotProduct_add, Finset.sum_add_distrib]
  ring

/-- Homogeneity of Player 2's Gâteaux derivative functional under scalar multiplication of the
perturbation direction. -/
theorem gateauxDeriv2_smul_dir (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (ξ : Fin n → ℝ) (u : Fin N → Ω → (Fin m → ℝ)) (v : Fin N → Ω → (Fin l → ℝ))
    (z : Fin N → Ω → (Fin l → ℝ)) (c : ℝ) :
    gateauxDeriv2 G μ ξ u v (fun k ω ↦ c • z k ω) = c * gateauxDeriv2 G μ ξ u v z := by
  rw [gateauxDeriv2_def, gateauxDeriv2_def, ← integral_const_mul]
  congr 1 with ω
  rw [gateauxDeriv2Integrand_def, gateauxDeriv2Integrand_def]
  simp only [homStateProcess_smul_v, dotProduct_smul, smul_eq_mul, Finset.mul_sum, mul_add]

/-- Negating the perturbation direction negates Player 2's Gâteaux derivative functional. -/
theorem gateauxDeriv2_neg_dir (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (ξ : Fin n → ℝ) (u : Fin N → Ω → (Fin m → ℝ)) (v : Fin N → Ω → (Fin l → ℝ))
    (z : Fin N → Ω → (Fin l → ℝ)) :
    gateauxDeriv2 G μ ξ u v (-z) = -gateauxDeriv2 G μ ξ u v z := by
  have hneg : (-z) = fun k ω ↦ (-1 : ℝ) • z k ω := by
    funext k ω; simp
  rw [hneg, gateauxDeriv2_smul_dir]
  ring

end GateauxFunctionals

/-! ### Section 2: Exact quadratic expansion of cost functionals -/

section QuadraticExpansion

private theorem quadForm_add_smul {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : Aᵀ = A) (a b : Fin d → ℝ) (ε : ℝ) :
    (A *ᵥ (a + ε • b)) ⬝ᵥ (a + ε • b) =
      (A *ᵥ a) ⬝ᵥ a + 2 * ε * ((A *ᵥ a) ⬝ᵥ b) + ε ^ 2 * ((A *ᵥ b) ⬝ᵥ b) := by
  have hsymm : (A *ᵥ b) ⬝ᵥ a = (A *ᵥ a) ⬝ᵥ b := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, hsymm]
  ring

private theorem crossForm_add_smul {d₁ d₂ : ℕ} (L : Matrix (Fin d₁) (Fin d₂) ℝ)
    (u w : Fin d₁ → ℝ) (x xw : Fin d₂ → ℝ) (ε : ℝ) :
    2 * ((Lᵀ *ᵥ (u + ε • w)) ⬝ᵥ (x + ε • xw)) =
      2 * ((Lᵀ *ᵥ u) ⬝ᵥ x) +
        2 * ε * ((Lᵀ *ᵥ u) ⬝ᵥ xw + (L *ᵥ x) ⬝ᵥ w) +
        ε ^ 2 * (2 * ((Lᵀ *ᵥ w) ⬝ᵥ xw)) := by
  have htrans : (Lᵀ *ᵥ w) ⬝ᵥ x = (L *ᵥ x) ⬝ᵥ w := by
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, dotProduct_comm]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, htrans]
  ring

private theorem termQuad_add_smul {d : ℕ} {G_N : Matrix (Fin d) (Fin d) ℝ}
    (hG : G_Nᵀ = G_N) (g x xw : Fin d → ℝ) (ε : ℝ) :
    (G_N *ᵥ (x + ε • xw)) ⬝ᵥ (x + ε • xw) + 2 * (g ⬝ᵥ (x + ε • xw)) =
      ((G_N *ᵥ x) ⬝ᵥ x + 2 * (g ⬝ᵥ x)) +
        2 * ε * ((G_N *ᵥ x + g) ⬝ᵥ xw) +
        ε ^ 2 * ((G_N *ᵥ xw) ⬝ᵥ xw) := by
  rw [quadForm_add_smul hG]
  simp only [add_dotProduct, dotProduct_add, dotProduct_smul, smul_eq_mul]
  ring

private theorem stageQuad_add_smul {d₁ d₂ : ℕ} {Q : Matrix (Fin d₂) (Fin d₂) ℝ}
    {R : Matrix (Fin d₁) (Fin d₁) ℝ} (hQ : Qᵀ = Q) (hR : Rᵀ = R)
    (L : Matrix (Fin d₁) (Fin d₂) ℝ) (q x xw : Fin d₂ → ℝ) (ρ u w : Fin d₁ → ℝ) (ε : ℝ) :
    (Q *ᵥ (x + ε • xw)) ⬝ᵥ (x + ε • xw) + 2 * ((Lᵀ *ᵥ (u + ε • w)) ⬝ᵥ (x + ε • xw)) +
        (R *ᵥ (u + ε • w)) ⬝ᵥ (u + ε • w) + 2 * (q ⬝ᵥ (x + ε • xw)) + 2 * (ρ ⬝ᵥ (u + ε • w)) =
      ((Q *ᵥ x) ⬝ᵥ x + 2 * ((Lᵀ *ᵥ u) ⬝ᵥ x) + (R *ᵥ u) ⬝ᵥ u + 2 * (q ⬝ᵥ x) + 2 * (ρ ⬝ᵥ u)) +
        2 * ε * ((Q *ᵥ x + Lᵀ *ᵥ u + q) ⬝ᵥ xw + (L *ᵥ x + R *ᵥ u + ρ) ⬝ᵥ w) +
        ε ^ 2 * ((Q *ᵥ xw) ⬝ᵥ xw + 2 * ((Lᵀ *ᵥ w) ⬝ᵥ xw) + (R *ᵥ w) ⬝ᵥ w) := by
  rw [quadForm_add_smul hQ, crossForm_add_smul L, quadForm_add_smul hR]
  simp only [add_dotProduct, dotProduct_add, dotProduct_smul, smul_eq_mul]
  ring

/-- Pointwise quadratic expansion of Player 1's cost integrand along an affine control
perturbation `u + ε • w`, given pointwise symmetry of the weight matrices `G_N, Q_k, R_k`. -/
theorem cost1Integrand_add_smul_u (G : LinearQuadraticGame Ω mΩ N n m l) (ξ : Fin n → ℝ)
    (u w : Fin N → Ω → (Fin m → ℝ)) (v : Fin N → Ω → (Fin l → ℝ)) (ε : ℝ) (ω : Ω)
    (hGN : (G.G_N ω)ᵀ = G.G_N ω) (hQ : ∀ k : Fin N, (G.Q k ω)ᵀ = G.Q k ω)
    (hR : ∀ k : Fin N, (G.R k ω)ᵀ = G.R k ω) :
    cost1Integrand G ξ (fun k ω' ↦ u k ω' + ε • w k ω') v ω =
      cost1Integrand G ξ u v ω +
        2 * ε * gateauxDeriv1Integrand G ξ u v w ω +
        ε ^ 2 * homCost1Integrand G w 0 ω := by
  rw [cost1Integrand_def, cost1Integrand_def, gateauxDeriv1Integrand_def, homCost1Integrand_def]
  simp only [stateProcess_add_smul_u, termQuad_add_smul hGN,
    stageQuad_add_smul (hQ _) (hR _), Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Pointwise quadratic expansion of Player 2's cost integrand along an affine control
perturbation `v + ε • z`, given pointwise symmetry of the weight matrices `H_N, P_k, S_k`. -/
theorem cost2Integrand_add_smul_v (G : LinearQuadraticGame Ω mΩ N n m l) (ξ : Fin n → ℝ)
    (u : Fin N → Ω → (Fin m → ℝ)) (v z : Fin N → Ω → (Fin l → ℝ)) (ε : ℝ) (ω : Ω)
    (hHN : (G.H_N ω)ᵀ = G.H_N ω) (hP : ∀ k : Fin N, (G.P k ω)ᵀ = G.P k ω)
    (hS : ∀ k : Fin N, (G.S k ω)ᵀ = G.S k ω) :
    cost2Integrand G ξ u (fun k ω' ↦ v k ω' + ε • z k ω') ω =
      cost2Integrand G ξ u v ω +
        2 * ε * gateauxDeriv2Integrand G ξ u v z ω +
        ε ^ 2 * homCost2Integrand G 0 z ω := by
  rw [cost2Integrand_def, cost2Integrand_def, gateauxDeriv2Integrand_def, homCost2Integrand_def]
  simp only [stateProcess_add_smul_v, termQuad_add_smul hHN,
    stageQuad_add_smul (hP _) (hS _), Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Exact quadratic expansion of Player 1's cost functional under an affine perturbation
`u + ε • w`. -/
theorem cost1_add_smul_u {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : LinearQuadraticGame Ω mΩ N n m l}
    (hw : UnitCondVarNoise μ G) (h21 : AdmissibleStateCoeffs μ G) (h22 : AdmissibleCostCoeffs μ G)
    (ξ : Fin n → ℝ) {u w : Fin N → Ω → (Fin m → ℝ)} {v : Fin N → Ω → (Fin l → ℝ)}
    (hu : IsAdmissibleU G μ u) (hv : IsAdmissibleV G μ v) (hw_adm : IsAdmissibleU G μ w)
    (ε : ℝ) :
    cost1 G μ ξ (fun k ω ↦ u k ω + ε • w k ω) v =
      cost1 G μ ξ u v + ε * gateauxDeriv1 G μ ξ u v w + ε ^ 2 * homCost1 G μ w 0 := by
  have ⟨hGN, _, _, _, hrun⟩ := admissibleCostCoeffs_iff.mp h22
  have h1 := cost1Integrand_integrable hw h21 h22 ξ hu hv
  have h2 := gateauxDeriv1Integrand_integrable hw h21 h22 ξ hu hv hw_adm
  have hv0 : IsAdmissibleV G μ 0 := (isAdmissibleV_def G μ 0).mpr (isAdmissibleProcess_zero _ _)
  have h3 := homCost1Integrand_integrable hw h21 h22 hw_adm hv0
  have hfun : ∀ ω, cost1Integrand G ξ (fun k ω' ↦ u k ω' + ε • w k ω') v ω =
      (cost1Integrand G ξ u v ω + 2 * ε * gateauxDeriv1Integrand G ξ u v w ω) +
        ε ^ 2 * homCost1Integrand G w 0 ω := fun ω ↦
    cost1Integrand_add_smul_u G ξ u w v ε ω (hGN.2.2 ω) (fun k ↦ (hrun k).1.2.2 ω)
      (fun k ↦ (hrun k).2.2.2.2.1.2.2 ω)
  have h12 : Integrable
      (fun ω ↦ cost1Integrand G ξ u v ω + 2 * ε * gateauxDeriv1Integrand G ξ u v w ω) μ :=
    h1.add (h2.const_mul (2 * ε))
  rw [cost1_def, cost1_def, gateauxDeriv1_def, homCost1_def]
  simp_rw [hfun]
  rw [integral_add h12 (h3.const_mul (ε ^ 2)), integral_add h1 (h2.const_mul (2 * ε)),
    integral_const_mul, integral_const_mul]
  ring

/-- Exact quadratic expansion of Player 2's cost functional under an affine perturbation
`v + ε • z`. -/
theorem cost2_add_smul_v {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : LinearQuadraticGame Ω mΩ N n m l}
    (hw : UnitCondVarNoise μ G) (h21 : AdmissibleStateCoeffs μ G) (h22 : AdmissibleCostCoeffs μ G)
    (ξ : Fin n → ℝ) {u : Fin N → Ω → (Fin m → ℝ)} {v z : Fin N → Ω → (Fin l → ℝ)}
    (hu : IsAdmissibleU G μ u) (hv : IsAdmissibleV G μ v) (hz_adm : IsAdmissibleV G μ z)
    (ε : ℝ) :
    cost2 G μ ξ u (fun k ω ↦ v k ω + ε • z k ω) =
      cost2 G μ ξ u v + ε * gateauxDeriv2 G μ ξ u v z + ε ^ 2 * homCost2 G μ 0 z := by
  have ⟨_, hHN, _, _, hrun⟩ := admissibleCostCoeffs_iff.mp h22
  have h1 := cost2Integrand_integrable hw h21 h22 ξ hu hv
  have h2 := gateauxDeriv2Integrand_integrable hw h21 h22 ξ hu hv hz_adm
  have hu0 : IsAdmissibleU G μ 0 := (isAdmissibleU_def G μ 0).mpr (isAdmissibleProcess_zero _ _)
  have h3 := homCost2Integrand_integrable hw h21 h22 hu0 hz_adm
  have hfun : ∀ ω, cost2Integrand G ξ u (fun k ω' ↦ v k ω' + ε • z k ω') ω =
      (cost2Integrand G ξ u v ω + 2 * ε * gateauxDeriv2Integrand G ξ u v z ω) +
        ε ^ 2 * homCost2Integrand G 0 z ω := fun ω ↦
    cost2Integrand_add_smul_v G ξ u v z ε ω (hHN.2.2 ω) (fun k ↦ (hrun k).2.1.2.2 ω)
      (fun k ↦ (hrun k).2.2.2.2.2.1.2.2 ω)
  have h12 : Integrable
      (fun ω ↦ cost2Integrand G ξ u v ω + 2 * ε * gateauxDeriv2Integrand G ξ u v z ω) μ :=
    h1.add (h2.const_mul (2 * ε))
  rw [cost2_def, cost2_def, gateauxDeriv2_def, homCost2_def]
  simp_rw [hfun]
  rw [integral_add h12 (h3.const_mul (ε ^ 2)), integral_add h1 (h2.const_mul (2 * ε)),
    integral_const_mul, integral_const_mul]
  ring

end QuadraticExpansion

/-! ### Section 3: Gâteaux differentiability of cost functionals -/

section GateauxDifferentiability

/-- Player 1's cost functional is differentiable along every admissible direction `w` at `ε = 0`,
with derivative `gateauxDeriv1 G μ ξ u v w`. -/
theorem hasDerivAt_cost1 {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : LinearQuadraticGame Ω mΩ N n m l}
    (hw : UnitCondVarNoise μ G) (h21 : AdmissibleStateCoeffs μ G) (h22 : AdmissibleCostCoeffs μ G)
    (ξ : Fin n → ℝ) {u w : Fin N → Ω → (Fin m → ℝ)} {v : Fin N → Ω → (Fin l → ℝ)}
    (hu : IsAdmissibleU G μ u) (hv : IsAdmissibleV G μ v) (hw_adm : IsAdmissibleU G μ w) :
    HasDerivAt (fun ε : ℝ ↦ cost1 G μ ξ (fun k ω ↦ u k ω + ε • w k ω) v)
      (gateauxDeriv1 G μ ξ u v w) 0 := by
  have heq : (fun ε : ℝ ↦ cost1 G μ ξ (fun k ω ↦ u k ω + ε • w k ω) v) =
      fun ε : ℝ ↦ cost1 G μ ξ u v + ε * gateauxDeriv1 G μ ξ u v w +
        ε ^ 2 * homCost1 G μ w 0 := by
    funext ε; exact cost1_add_smul_u hw h21 h22 ξ hu hv hw_adm ε
  rw [heq]
  have hd := (((hasDerivAt_const (0 : ℝ) (cost1 G μ ξ u v)).fun_add
    ((hasDerivAt_id (0 : ℝ)).mul_const (gateauxDeriv1 G μ ξ u v w))).fun_add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (homCost1 G μ w 0)))
  simpa using hd

/-- Right-hand difference quotient convergence for Player 1's Gâteaux derivative. -/
theorem tendsto_cost1_gateaux {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : LinearQuadraticGame Ω mΩ N n m l}
    (hw : UnitCondVarNoise μ G) (h21 : AdmissibleStateCoeffs μ G) (h22 : AdmissibleCostCoeffs μ G)
    (ξ : Fin n → ℝ) {u w : Fin N → Ω → (Fin m → ℝ)} {v : Fin N → Ω → (Fin l → ℝ)}
    (hu : IsAdmissibleU G μ u) (hv : IsAdmissibleV G μ v) (hw_adm : IsAdmissibleU G μ w) :
    Filter.Tendsto
      (fun ε : ℝ ↦
        (cost1 G μ ξ (fun k ω ↦ u k ω + ε • w k ω) v - cost1 G μ ξ u v) / ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (gateauxDeriv1 G μ ξ u v w)) := by
  have hcont : Filter.Tendsto
      (fun ε : ℝ ↦ gateauxDeriv1 G μ ξ u v w + ε * homCost1 G μ w 0)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (gateauxDeriv1 G μ ξ u v w)) := by
    have h : Continuous (fun ε : ℝ ↦ gateauxDeriv1 G μ ξ u v w + ε * homCost1 G μ w 0) :=
      continuous_const.add (continuous_id.mul continuous_const)
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  refine hcont.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε0 : ε ≠ 0 := ne_of_gt hε
  rw [cost1_add_smul_u hw h21 h22 ξ hu hv hw_adm ε]
  field_simp [hε0]
  ring

/-- Player 2's cost functional is differentiable along every admissible direction `z` at `ε = 0`,
with derivative `gateauxDeriv2 G μ ξ u v z`. -/
theorem hasDerivAt_cost2 {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : LinearQuadraticGame Ω mΩ N n m l}
    (hw : UnitCondVarNoise μ G) (h21 : AdmissibleStateCoeffs μ G) (h22 : AdmissibleCostCoeffs μ G)
    (ξ : Fin n → ℝ) {u : Fin N → Ω → (Fin m → ℝ)} {v z : Fin N → Ω → (Fin l → ℝ)}
    (hu : IsAdmissibleU G μ u) (hv : IsAdmissibleV G μ v) (hz_adm : IsAdmissibleV G μ z) :
    HasDerivAt (fun ε : ℝ ↦ cost2 G μ ξ u (fun k ω ↦ v k ω + ε • z k ω))
      (gateauxDeriv2 G μ ξ u v z) 0 := by
  have heq : (fun ε : ℝ ↦ cost2 G μ ξ u (fun k ω ↦ v k ω + ε • z k ω)) =
      fun ε : ℝ ↦ cost2 G μ ξ u v + ε * gateauxDeriv2 G μ ξ u v z +
        ε ^ 2 * homCost2 G μ 0 z := by
    funext ε; exact cost2_add_smul_v hw h21 h22 ξ hu hv hz_adm ε
  rw [heq]
  have hd := (((hasDerivAt_const (0 : ℝ) (cost2 G μ ξ u v)).fun_add
    ((hasDerivAt_id (0 : ℝ)).mul_const (gateauxDeriv2 G μ ξ u v z))).fun_add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (homCost2 G μ 0 z)))
  simpa using hd

/-- Right-hand difference quotient convergence for Player 2's Gâteaux derivative. -/
theorem tendsto_cost2_gateaux {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : LinearQuadraticGame Ω mΩ N n m l}
    (hw : UnitCondVarNoise μ G) (h21 : AdmissibleStateCoeffs μ G) (h22 : AdmissibleCostCoeffs μ G)
    (ξ : Fin n → ℝ) {u : Fin N → Ω → (Fin m → ℝ)} {v z : Fin N → Ω → (Fin l → ℝ)}
    (hu : IsAdmissibleU G μ u) (hv : IsAdmissibleV G μ v) (hz_adm : IsAdmissibleV G μ z) :
    Filter.Tendsto
      (fun ε : ℝ ↦
        (cost2 G μ ξ u (fun k ω ↦ v k ω + ε • z k ω) - cost2 G μ ξ u v) / ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (gateauxDeriv2 G μ ξ u v z)) := by
  have hcont : Filter.Tendsto
      (fun ε : ℝ ↦ gateauxDeriv2 G μ ξ u v z + ε * homCost2 G μ 0 z)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (gateauxDeriv2 G μ ξ u v z)) := by
    have h : Continuous (fun ε : ℝ ↦ gateauxDeriv2 G μ ξ u v z + ε * homCost2 G μ 0 z) :=
      continuous_const.add (continuous_id.mul continuous_const)
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  refine hcont.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε0 : ε ≠ 0 := ne_of_gt hε
  rw [cost2_add_smul_v hw h21 h22 ξ hu hv hz_adm ε]
  field_simp [hε0]
  ring

end GateauxDifferentiability

/-! ### Section 4: Nonnegativity of homogeneous quadratic costs -/

section HomogeneousCostNonneg

/-- Under uniform convexity of the cost weights, Player 1's homogeneous quadratic cost integrand
is pointwise nonnegative. -/
theorem homCost1Integrand_nonneg {G : LinearQuadraticGame Ω mΩ N n m l}
    (h23 : UniformConvexity G) (u : Fin N → Ω → (Fin m → ℝ)) (v : Fin N → Ω → (Fin l → ℝ))
    (ω : Ω) :
    0 ≤ homCost1Integrand G u v ω := by
  rcases uniformConvexity_iff.mp h23 with ⟨δ, hδ, hterm, hrun⟩
  rw [homCost1Integrand_def]
  dsimp only
  refine add_nonneg ?_ (Finset.sum_nonneg fun k _ ↦ ?_)
  · rw [dotProduct_comm]
    simpa using (hterm ω).1.dotProduct_mulVec_nonneg (homStateProcess G u v (Fin.last N) ω)
  · have hq := Matrix.quadForm_nonneg_of_schur hδ (hrun k ω).1 (hrun k ω).2.2.1
      (homStateProcess G u v k.castSucc ω) (u k ω)
    simpa only [dotProduct_comm] using hq

/-- Under uniform convexity of the cost weights, Player 1's homogeneous quadratic cost functional
is nonnegative. -/
theorem homCost1_nonneg {μ : Measure Ω} {G : LinearQuadraticGame Ω mΩ N n m l}
    (h23 : UniformConvexity G) (u : Fin N → Ω → (Fin m → ℝ)) (v : Fin N → Ω → (Fin l → ℝ)) :
    0 ≤ homCost1 G μ u v := by
  rw [homCost1_def]
  exact mul_nonneg (by norm_num) (integral_nonneg (homCost1Integrand_nonneg h23 u v))

/-- Under uniform convexity of the cost weights, Player 2's homogeneous quadratic cost integrand
is pointwise nonnegative. -/
theorem homCost2Integrand_nonneg {G : LinearQuadraticGame Ω mΩ N n m l}
    (h23 : UniformConvexity G) (u : Fin N → Ω → (Fin m → ℝ)) (v : Fin N → Ω → (Fin l → ℝ))
    (ω : Ω) :
    0 ≤ homCost2Integrand G u v ω := by
  rcases uniformConvexity_iff.mp h23 with ⟨δ, hδ, hterm, hrun⟩
  rw [homCost2Integrand_def]
  dsimp only
  refine add_nonneg ?_ (Finset.sum_nonneg fun k _ ↦ ?_)
  · rw [dotProduct_comm]
    simpa using (hterm ω).2.dotProduct_mulVec_nonneg (homStateProcess G u v (Fin.last N) ω)
  · have hq := Matrix.quadForm_nonneg_of_schur hδ (hrun k ω).2.1 (hrun k ω).2.2.2
      (homStateProcess G u v k.castSucc ω) (v k ω)
    simpa only [dotProduct_comm] using hq

/-- Under uniform convexity of the cost weights, Player 2's homogeneous quadratic cost functional
is nonnegative. -/
theorem homCost2_nonneg {μ : Measure Ω} {G : LinearQuadraticGame Ω mΩ N n m l}
    (h23 : UniformConvexity G) (u : Fin N → Ω → (Fin m → ℝ)) (v : Fin N → Ω → (Fin l → ℝ)) :
    0 ≤ homCost2 G μ u v := by
  rw [homCost2_def]
  exact mul_nonneg (by norm_num) (integral_nonneg (homCost2Integrand_nonneg h23 u v))

end HomogeneousCostNonneg

/-! ### Section 5: Variational inequality characterization of open-loop Nash equilibria -/

section VariationalInequality

private theorem isAdmissibleU_add_smul {μ : Measure Ω} {G : LinearQuadraticGame Ω mΩ N n m l}
    {u w : Fin N → Ω → (Fin m → ℝ)} (hu : IsAdmissibleU G μ u) (hw : IsAdmissibleU G μ w)
    (ε : ℝ) :
    IsAdmissibleU G μ (fun k ω ↦ u k ω + ε • w k ω) :=
  (isAdmissibleU_def G μ _).mpr
    (((isAdmissibleU_def G μ u).mp hu).add (((isAdmissibleU_def G μ w).mp hw).smul ε))

private theorem isAdmissibleV_add_smul {μ : Measure Ω} {G : LinearQuadraticGame Ω mΩ N n m l}
    {v z : Fin N → Ω → (Fin l → ℝ)} (hv : IsAdmissibleV G μ v) (hz : IsAdmissibleV G μ z)
    (ε : ℝ) :
    IsAdmissibleV G μ (fun k ω ↦ v k ω + ε • z k ω) :=
  (isAdmissibleV_def G μ _).mpr
    (((isAdmissibleV_def G μ v).mp hv).add (((isAdmissibleV_def G μ z).mp hz).smul ε))

private theorem isAdmissibleU_neg {μ : Measure Ω} {G : LinearQuadraticGame Ω mΩ N n m l}
    {w : Fin N → Ω → (Fin m → ℝ)} (hw : IsAdmissibleU G μ w) :
    IsAdmissibleU G μ (-w) := by
  have hneg : (-w) = fun k ω ↦ (-1 : ℝ) • w k ω := by
    funext k ω; simp
  rw [hneg]
  exact (isAdmissibleU_def G μ _).mpr (((isAdmissibleU_def G μ w).mp hw).smul (-1))

private theorem isAdmissibleV_neg {μ : Measure Ω} {G : LinearQuadraticGame Ω mΩ N n m l}
    {z : Fin N → Ω → (Fin l → ℝ)} (hz : IsAdmissibleV G μ z) :
    IsAdmissibleV G μ (-z) := by
  have hneg : (-z) = fun k ω ↦ (-1 : ℝ) • z k ω := by
    funext k ω; simp
  rw [hneg]
  exact (isAdmissibleV_def G μ _).mpr (((isAdmissibleV_def G μ z).mp hz).smul (-1))

private theorem gateauxDeriv1_nonneg_of_nash {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : LinearQuadraticGame Ω mΩ N n m l}
    (hw : UnitCondVarNoise μ G) (h21 : AdmissibleStateCoeffs μ G) (h22 : AdmissibleCostCoeffs μ G)
    (ξ : Fin n → ℝ) {u w : Fin N → Ω → (Fin m → ℝ)} {v : Fin N → Ω → (Fin l → ℝ)}
    (hNash : IsOpenLoopNashEquilibrium G μ ξ u v) (hw_adm : IsAdmissibleU G μ w) :
    0 ≤ gateauxDeriv1 G μ ξ u v w := by
  rcases isOpenLoopNashEquilibrium_iff.mp hNash with ⟨hu, hv, hmin1, _⟩
  have htend := tendsto_cost1_gateaux hw h21 h22 ξ hu hv hw_adm
  refine ge_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hle := hmin1 (fun k ω ↦ u k ω + ε • w k ω) (isAdmissibleU_add_smul hu hw_adm ε)
  exact div_nonneg (sub_nonneg.mpr hle) (le_of_lt hε)

private theorem gateauxDeriv2_nonneg_of_nash {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : LinearQuadraticGame Ω mΩ N n m l}
    (hw : UnitCondVarNoise μ G) (h21 : AdmissibleStateCoeffs μ G) (h22 : AdmissibleCostCoeffs μ G)
    (ξ : Fin n → ℝ) {u : Fin N → Ω → (Fin m → ℝ)} {v z : Fin N → Ω → (Fin l → ℝ)}
    (hNash : IsOpenLoopNashEquilibrium G μ ξ u v) (hz_adm : IsAdmissibleV G μ z) :
    0 ≤ gateauxDeriv2 G μ ξ u v z := by
  rcases isOpenLoopNashEquilibrium_iff.mp hNash with ⟨hu, hv, _, hmin2⟩
  have htend := tendsto_cost2_gateaux hw h21 h22 ξ hu hv hz_adm
  refine ge_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hle := hmin2 (fun k ω ↦ v k ω + ε • z k ω) (isAdmissibleV_add_smul hv hz_adm ε)
  exact div_nonneg (sub_nonneg.mpr hle) (le_of_lt hε)

/-- First-order necessary condition for Player 1 at an open-loop Nash equilibrium: Player 1's
Gâteaux derivative vanishes in every admissible direction. -/
theorem IsOpenLoopNashEquilibrium.gateauxDeriv1_eq_zero {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : LinearQuadraticGame Ω mΩ N n m l}
    (hw : UnitCondVarNoise μ G) (h21 : AdmissibleStateCoeffs μ G) (h22 : AdmissibleCostCoeffs μ G)
    {ξ : Fin n → ℝ} {u : Fin N → Ω → (Fin m → ℝ)} {v : Fin N → Ω → (Fin l → ℝ)}
    (hNash : IsOpenLoopNashEquilibrium G μ ξ u v)
    (w : Fin N → Ω → (Fin m → ℝ)) (hw_adm : IsAdmissibleU G μ w) :
    gateauxDeriv1 G μ ξ u v w = 0 := by
  have hpos := gateauxDeriv1_nonneg_of_nash hw h21 h22 ξ hNash hw_adm
  have hneg := gateauxDeriv1_nonneg_of_nash hw h21 h22 ξ hNash (isAdmissibleU_neg hw_adm)
  rw [gateauxDeriv1_neg_dir] at hneg
  linarith

/-- First-order necessary condition for Player 2 at an open-loop Nash equilibrium: Player 2's
Gâteaux derivative vanishes in every admissible direction. -/
theorem IsOpenLoopNashEquilibrium.gateauxDeriv2_eq_zero {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : LinearQuadraticGame Ω mΩ N n m l}
    (hw : UnitCondVarNoise μ G) (h21 : AdmissibleStateCoeffs μ G) (h22 : AdmissibleCostCoeffs μ G)
    {ξ : Fin n → ℝ} {u : Fin N → Ω → (Fin m → ℝ)} {v : Fin N → Ω → (Fin l → ℝ)}
    (hNash : IsOpenLoopNashEquilibrium G μ ξ u v)
    (z : Fin N → Ω → (Fin l → ℝ)) (hz_adm : IsAdmissibleV G μ z) :
    gateauxDeriv2 G μ ξ u v z = 0 := by
  have hpos := gateauxDeriv2_nonneg_of_nash hw h21 h22 ξ hNash hz_adm
  have hneg := gateauxDeriv2_nonneg_of_nash hw h21 h22 ξ hNash (isAdmissibleV_neg hz_adm)
  rw [gateauxDeriv2_neg_dir] at hneg
  linarith

/-- Sufficient condition for an open-loop Nash equilibrium under uniform convexity: vanishing of
both players' Gâteaux derivatives on all admissible perturbations implies Nash optimality. -/
theorem isOpenLoopNashEquilibrium_of_gateauxDeriv_zero {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : LinearQuadraticGame Ω mΩ N n m l}
    (hw : UnitCondVarNoise μ G) (h21 : AdmissibleStateCoeffs μ G) (h22 : AdmissibleCostCoeffs μ G)
    (h23 : UniformConvexity G) (ξ : Fin n → ℝ)
    {u : Fin N → Ω → (Fin m → ℝ)} {v : Fin N → Ω → (Fin l → ℝ)}
    (hu : IsAdmissibleU G μ u) (hv : IsAdmissibleV G μ v)
    (h1 : ∀ w, IsAdmissibleU G μ w → gateauxDeriv1 G μ ξ u v w = 0)
    (h2 : ∀ z, IsAdmissibleV G μ z → gateauxDeriv2 G μ ξ u v z = 0) :
    IsOpenLoopNashEquilibrium G μ ξ u v := by
  refine isOpenLoopNashEquilibrium_iff.mpr ⟨hu, hv, ?_, ?_⟩
  · intro u' hu'
    let w : Fin N → Ω → (Fin m → ℝ) := fun k ω ↦ u' k ω - u k ω
    have hw_adm : IsAdmissibleU G μ w :=
      (isAdmissibleU_def G μ w).mpr
        (((isAdmissibleU_def G μ u').mp hu').sub ((isAdmissibleU_def G μ u).mp hu))
    have hshift : (fun k ω ↦ u k ω + (1 : ℝ) • w k ω) = u' := by
      funext k ω; simp [w]
    have hexp := cost1_add_smul_u hw h21 h22 ξ hu hv hw_adm 1
    rw [hshift, h1 w hw_adm] at hexp
    have hnonneg : 0 ≤ homCost1 G μ w 0 := homCost1_nonneg h23 w 0
    linarith
  · intro v' hv'
    let z : Fin N → Ω → (Fin l → ℝ) := fun k ω ↦ v' k ω - v k ω
    have hz_adm : IsAdmissibleV G μ z :=
      (isAdmissibleV_def G μ z).mpr
        (((isAdmissibleV_def G μ v').mp hv').sub ((isAdmissibleV_def G μ v).mp hv))
    have hshift : (fun k ω ↦ v k ω + (1 : ℝ) • z k ω) = v' := by
      funext k ω; simp [z]
    have hexp := cost2_add_smul_v hw h21 h22 ξ hu hv hz_adm 1
    rw [hshift, h2 z hz_adm] at hexp
    have hnonneg : 0 ≤ homCost2 G μ 0 z := homCost2_nonneg h23 0 z
    linarith

/-- Variational inequality characterization of open-loop Nash equilibria: under unit conditional
variance noise, admissible state and cost coefficients, and uniform convexity, an admissible
control pair `(u, v)` is an open-loop Nash equilibrium if and only if both Gâteaux derivatives
vanish on all admissible perturbation directions. -/
theorem isOpenLoopNashEquilibrium_iff_gateauxDeriv_zero {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : LinearQuadraticGame Ω mΩ N n m l}
    (hw : UnitCondVarNoise μ G) (h21 : AdmissibleStateCoeffs μ G) (h22 : AdmissibleCostCoeffs μ G)
    (h23 : UniformConvexity G) (ξ : Fin n → ℝ)
    {u : Fin N → Ω → (Fin m → ℝ)} {v : Fin N → Ω → (Fin l → ℝ)}
    (hu : IsAdmissibleU G μ u) (hv : IsAdmissibleV G μ v) :
    IsOpenLoopNashEquilibrium G μ ξ u v ↔
      (∀ w, IsAdmissibleU G μ w → gateauxDeriv1 G μ ξ u v w = 0) ∧
      (∀ z, IsAdmissibleV G μ z → gateauxDeriv2 G μ ξ u v z = 0) :=
  ⟨fun hNash ↦
    ⟨hNash.gateauxDeriv1_eq_zero hw h21 h22, hNash.gateauxDeriv2_eq_zero hw h21 h22⟩,
   fun ⟨h1, h2⟩ ↦ isOpenLoopNashEquilibrium_of_gateauxDeriv_zero hw h21 h22 h23 ξ hu hv h1 h2⟩

end VariationalInequality

end Papers.arxiv_2410_01741
