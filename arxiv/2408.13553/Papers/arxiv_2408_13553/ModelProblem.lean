module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr N. Vabishchevich, "Decoupling
   technology for systems of evolutionary equations", arXiv:2408.13553v1,
   https://arxiv.org/abs/2408.13553. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.UniformPlanar
public import PaperLib.NumericalAnalysis.TimeIntegration.AdditiveSplitting
public import PaperLib.NumericalAnalysis.TimeIntegration.OperatorDifference
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2408_13553.Basic
public import TauCeti.Analysis.InnerProductSpace.Dual

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Dimensional Cross-Diffusion Model Problem on Piecewise Linear Finite Elements

Formalization of the Section 5 continuous and discrete `P₁` finite-element cross-diffusion model
problem of Petr N. Vabishchevich, *"Decoupling technology for systems of evolutionary equations"*
(`arXiv:2408.13553v1`):
1. Pointwise `2 × 2` cross-diffusion ellipticity criterion `(5.6)` and automatic `γ = 2` diagonal
   domination bound `A ≤ 2 D` for symmetric cross-diffusion.
2. Weighted gradient finite-element bilinear form `weightedGradBilin` and Riesz-lifted continuous
   linear operator `weightedGradOp` on the genuine conforming `P₁` Lagrange finite-element space
   `V_h = ConformingScalarFE (isConformingMesh_uniformTriMesh m hm) 1` over `Ω = (0, 1)²` and its
   zero-mean subspace `V_{h,0} = zeroMeanScalarSubmodule (isConformingMesh_uniformTriMesh m hm) 1`.
3. `L²(Ω)` Riesz projection `scalarFEL2Proj` (and `zeroMeanScalarFEL2Proj`) onto `V_h` (and
   `V_{h,0}`), and the exact `↔` equivalence between the semi-discrete Galerkin variational Cauchy
   problem `(5.4)`--`(5.5)` and the operator-matrix Cauchy system `(2.1)`--`(2.2)` /
   `(2.3)`--`(2.4)` with initial data `u_α⁰ = P w_α⁰`.
4. Discontinuous diffusion coefficients `diffCoeff11`, `diffCoeff12`, `diffCoeff21`, `diffCoeff22`
   across the interface `x₂ = 1 / 2` and the resulting `2 × 2` cross-diffusion Galerkin operators
   `modelDiffusionOp` (on `V_h²`) and `modelDiffusionZeroMeanOp` (on `V_{h,0}²`).
5. Proofs that `modelDiffusionOp` is symmetric, positive semidefinite (`0 ≤ modelDiffusionOp`), and
   satisfies `FormLe modelDiffusionOp ((2 : ℝ) • diagBlockOp modelDiffusionOp)` (`γ = 2`), while
   `modelDiffusionZeroMeanOp` is strictly positive definite (`IsPosDefOp modelDiffusionZeroMeanOp`)
   and satisfies `γ = 2`, together with a nonzero witness constructed from
   `unitSquareZeroMeanLinearPressure`.

## Formalization Notes: None.
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap FiniteElement FiniteElement.TaylorHood MeasureTheory NumericalAnalysis
open PaperLib.FiniteElement.TaylorHood
open scoped InnerProductSpace

namespace Papers.arxiv_2408_13553

/-! ### Pointwise Ellipticity and Automatic γ = 2 Quadratic Bounds -/

section Ellipticity2x2

/-- Pointwise `2 × 2` cross-diffusion ellipticity implies uniform quadratic-form coercivity:
if `0 < d11`, `0 < d22`, and `(d12 + d21) ^ 2 < 4 * d11 * d22`, there exists `0 < μ` such that
`μ * (g1 ^ 2 + g2 ^ 2) ≤ d11 * g1 ^ 2 + (d12 + d21) * g1 * g2 + d22 * g2 ^ 2` for all `g1, g2`. -/
theorem ellipticity2x2_quadratic_ge {d11 d12 d21 d22 : ℝ}
    (hd11 : 0 < d11) (hd22 : 0 < d22) (hdet : (d12 + d21) ^ 2 < 4 * d11 * d22) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ g1 g2 : ℝ,
      μ * (g1 ^ 2 + g2 ^ 2) ≤ d11 * g1 ^ 2 + (d12 + d21) * g1 * g2 + d22 * g2 ^ 2 := by
  set s : ℝ := d12 + d21
  set μ : ℝ := min (d11 / 2) (min (d22 / 2) ((4 * d11 * d22 - s ^ 2) / (4 * (d11 + d22))))
  have hnum : 0 < 4 * d11 * d22 - s ^ 2 := sub_pos.mpr hdet
  have hden : 0 < 4 * (d11 + d22) := by positivity
  have hμ_pos : 0 < μ := lt_min (by positivity) (lt_min (by positivity) (div_pos hnum hden))
  refine ⟨μ, hμ_pos, fun g1 g2 ↦ ?_⟩
  have hμ1 : μ ≤ d11 / 2 := min_le_left _ _
  have hμ2 : μ ≤ d22 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hμ3 : μ ≤ (4 * d11 * d22 - s ^ 2) / (4 * (d11 + d22)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have ha : 0 < d11 - μ := by linarith
  have h4μ : 4 * μ * (d11 + d22) ≤ 4 * d11 * d22 - s ^ 2 := by
    have hmul : μ * (4 * (d11 + d22)) ≤ 4 * d11 * d22 - s ^ 2 := (le_div_iff₀ hden).mp hμ3
    linarith
  have hdisc : s ^ 2 ≤ 4 * (d11 - μ) * (d22 - μ) := by nlinarith [sq_nonneg μ]
  have hid :
      4 * (d11 - μ) * ((d11 - μ) * g1 ^ 2 + s * g1 * g2 + (d22 - μ) * g2 ^ 2) =
        (2 * (d11 - μ) * g1 + s * g2) ^ 2 + (4 * (d11 - μ) * (d22 - μ) - s ^ 2) * g2 ^ 2 := by
    ring
  have hnonneg : 0 ≤ (d11 - μ) * g1 ^ 2 + s * g1 * g2 + (d22 - μ) * g2 ^ 2 := by
    by_contra hlt
    push Not at hlt
    have hneg : 4 * (d11 - μ) * ((d11 - μ) * g1 ^ 2 + s * g1 * g2 + (d22 - μ) * g2 ^ 2) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) hlt
    have hrhs : 0 ≤ (2 * (d11 - μ) * g1 + s * g2) ^ 2 +
        (4 * (d11 - μ) * (d22 - μ) - s ^ 2) * g2 ^ 2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hdisc) (sq_nonneg _))
    linarith
  linarith

/-- Automatic `γ = 2` diagonal domination bound for symmetric elliptic `2 × 2` cross-diffusion:
when `0 < d11`, `0 < d22`, `(d12 + d21) ^ 2 < 4 * d11 * d22`, and `d12 = d21`, we have
`d11 * g1 ^ 2 + 2 * d12 * g1 * g2 + d22 * g2 ^ 2 ≤ 2 * (d11 * g1 ^ 2 + d22 * g2 ^ 2)`. -/
theorem ellipticity2x2_quadratic_le_two_diag {d11 d12 d21 d22 : ℝ}
    (hd11 : 0 < d11) (hd22 : 0 < d22) (hdet : (d12 + d21) ^ 2 < 4 * d11 * d22)
    (hsym : d12 = d21) :
    ∀ g1 g2 : ℝ,
      d11 * g1 ^ 2 + 2 * d12 * g1 * g2 + d22 * g2 ^ 2 ≤ 2 * (d11 * g1 ^ 2 + d22 * g2 ^ 2) := by
  intro g1 g2
  subst hsym
  have hprod : 0 < d11 * d22 := mul_pos hd11 hd22
  have hdet' : d12 ^ 2 < d11 * d22 := by linarith
  have hid :
      d11 * (d11 * g1 ^ 2 - 2 * d12 * g1 * g2 + d22 * g2 ^ 2) =
        (d11 * g1 - d12 * g2) ^ 2 + (d11 * d22 - d12 ^ 2) * g2 ^ 2 := by
    ring
  have hnonneg : 0 ≤ d11 * g1 ^ 2 - 2 * d12 * g1 * g2 + d22 * g2 ^ 2 := by
    by_contra hlt
    push Not at hlt
    have hneg : d11 * (d11 * g1 ^ 2 - 2 * d12 * g1 * g2 + d22 * g2 ^ 2) < 0 :=
      mul_neg_of_pos_of_neg hd11 hlt
    have hrhs : 0 ≤ (d11 * g1 - d12 * g2) ^ 2 + (d11 * d22 - d12 ^ 2) * g2 ^ 2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg (by linarith [hprod]) (sq_nonneg _))
    linarith
  linarith

/-- Self-diffusion coefficient `d₁₁(x)` for the discontinuous `2 × 2` test problem on `(0, 1)²`:
equals `5` for `x 1 > 1 / 2` and `1` for `x 1 ≤ 1 / 2`. -/
def diffCoeff11 (x : Vec2) : ℝ := if 1 / 2 < x 1 then 5 else 1

/-- Cross-diffusion coefficient `d₁₂(x)` for the discontinuous `2 × 2` test problem on `(0, 1)²`:
equals `-2` for `x 1 > 1 / 2` and `2` for `x 1 ≤ 1 / 2`. -/
def diffCoeff12 (x : Vec2) : ℝ := if 1 / 2 < x 1 then -2 else 2

/-- Cross-diffusion coefficient `d₂₁(x)` for the discontinuous `2 × 2` test problem on `(0, 1)²`:
equals `-2` for `x 1 > 1 / 2` and `2` for `x 1 ≤ 1 / 2`. -/
def diffCoeff21 (x : Vec2) : ℝ := if 1 / 2 < x 1 then -2 else 2

/-- Self-diffusion coefficient `d₂₂(x)` for the discontinuous `2 × 2` test problem on `(0, 1)²`:
equals `1` for `x 1 > 1 / 2` and `5` for `x 1 ≤ 1 / 2`. -/
def diffCoeff22 (x : Vec2) : ℝ := if 1 / 2 < x 1 then 1 else 5

/-- Pointwise verification of the cross-diffusion ellipticity criterion `(5.6)` at every
`x : Vec2` for the discontinuous test problem. -/
theorem testProblem_ellipticity (x : Vec2) :
    0 < diffCoeff11 x ∧ 0 < diffCoeff22 x ∧
      (diffCoeff12 x + diffCoeff21 x) ^ 2 < 4 * diffCoeff11 x * diffCoeff22 x := by
  dsimp only [diffCoeff11, diffCoeff12, diffCoeff21, diffCoeff22]
  split_ifs <;> norm_num

end Ellipticity2x2

/-! ### Conforming P₁ Finite-Element Weighted Gradient Operators on `(0, 1)²` -/

section FiniteElementDiffusion

private lemma integrableOn_weightedGrad {Ω : Set Vec2} {mesh : Finset (Affine.Simplex ℝ Vec2 2)}
    {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (d : Vec2 → ℝ) (hd_meas : AEStronglyMeasurable d (volume.restrict Ω))
    {C : ℝ} (hd_bdd : ∀ x ∈ Ω, |d x| ≤ C)
    (u v : ConformingScalarFE hmesh k) :
    IntegrableOn (fun x ↦ d x * ⟪u.grad x, v.grad x⟫_ℝ) Ω volume := by
  have hu : MemLp u.grad 2 (volume.restrict Ω) :=
    memLp_piecewiseGrad hmesh (ConformingFE.toSubmoduleLM u)
  have hv : MemLp v.grad 2 (volume.restrict Ω) :=
    memLp_piecewiseGrad hmesh (ConformingFE.toSubmoduleLM v)
  have huv : IntegrableOn (fun x ↦ ⟪u.grad x, v.grad x⟫_ℝ) Ω volume :=
    (hu.norm.integrable_mul hv.norm).mono'
      (hu.aestronglyMeasurable.inner hv.aestronglyMeasurable)
      (.of_forall fun x ↦ norm_inner_le_norm (u.grad x) (v.grad x))
  have hae : ∀ᵐ x ∂(volume.restrict Ω), ‖d x‖ ≤ C :=
    (ae_restrict_iff' hmesh.isOpen.measurableSet).mpr
      (.of_forall fun x hx ↦ by rw [Real.norm_eq_abs]; exact hd_bdd x hx)
  exact MeasureTheory.Integrable.bdd_mul huv hd_meas hae

private lemma grad_add_apply {Ω : Set Vec2} {mesh : Finset (Affine.Simplex ℝ Vec2 2)}
    {σ Q : ℝ} {hmesh : IsConformingMesh Ω mesh σ Q} {k : ℕ}
    (u₁ u₂ : ConformingScalarFE hmesh k) (x : Vec2) :
    (u₁ + u₂).grad x = u₁.grad x + u₂.grad x := by
  change ConformingFE.gradLM (u₁ + u₂) x = u₁.grad x + u₂.grad x
  rw [map_add, Pi.add_apply]; rfl

private lemma grad_smul_apply {Ω : Set Vec2} {mesh : Finset (Affine.Simplex ℝ Vec2 2)}
    {σ Q : ℝ} {hmesh : IsConformingMesh Ω mesh σ Q} {k : ℕ}
    (r : ℝ) (u : ConformingScalarFE hmesh k) (x : Vec2) :
    (r • u).grad x = r • u.grad x := by
  change ConformingFE.gradLM (r • u) x = r • u.grad x
  rw [map_smul, Pi.smul_apply]; rfl

/-- Weighted gradient bilinear form `∫ x in Ω, d x * ⟪u.grad x, v.grad x⟫_ℝ` on the conforming
finite-element space `ConformingScalarFE hmesh k`. -/
def weightedGradBilin {Ω : Set Vec2} {mesh : Finset (Affine.Simplex ℝ Vec2 2)}
    {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (d : Vec2 → ℝ) (hd_meas : AEStronglyMeasurable d (volume.restrict Ω))
    {C : ℝ} (hd_bdd : ∀ x ∈ Ω, |d x| ≤ C) :
    ConformingScalarFE hmesh k →L[ℝ] ConformingScalarFE hmesh k →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ ∫ x in Ω, d x * ⟪u.grad x, v.grad x⟫_ℝ
          map_add' := fun v₁ v₂ ↦ by
            have hpt : (fun x ↦ d x * ⟪u.grad x, (v₁ + v₂).grad x⟫_ℝ) =
                fun x ↦ d x * ⟪u.grad x, v₁.grad x⟫_ℝ + d x * ⟪u.grad x, v₂.grad x⟫_ℝ := by
              ext x; rw [grad_add_apply, inner_add_right, mul_add]
            rw [hpt, integral_add (integrableOn_weightedGrad hmesh d hd_meas hd_bdd u v₁)
              (integrableOn_weightedGrad hmesh d hd_meas hd_bdd u v₂)]
          map_smul' := fun r v ↦ by
            have hpt : (fun x ↦ d x * ⟪u.grad x, (r • v).grad x⟫_ℝ) =
                fun x ↦ r * (d x * ⟪u.grad x, v.grad x⟫_ℝ) := by
              ext x; rw [grad_smul_apply, real_inner_smul_right]; ring
            simp only [RingHom.id_apply, smul_eq_mul, hpt, integral_const_mul] }
      map_add' := fun u₁ u₂ ↦ by
        ext v
        have hpt : (fun x ↦ d x * ⟪(u₁ + u₂).grad x, v.grad x⟫_ℝ) =
            fun x ↦ d x * ⟪u₁.grad x, v.grad x⟫_ℝ + d x * ⟪u₂.grad x, v.grad x⟫_ℝ := by
          ext x; rw [grad_add_apply, inner_add_left, mul_add]
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          add_apply, hpt, integral_add (integrableOn_weightedGrad hmesh d hd_meas hd_bdd u₁ v)
          (integrableOn_weightedGrad hmesh d hd_meas hd_bdd u₂ v)]
      map_smul' := fun r u ↦ by
        ext v
        have hpt : (fun x ↦ d x * ⟪(r • u).grad x, v.grad x⟫_ℝ) =
            fun x ↦ r * (d x * ⟪u.grad x, v.grad x⟫_ℝ) := by
          ext x; rw [grad_smul_apply, real_inner_smul_left]; ring
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          smul_apply, RingHom.id_apply, smul_eq_mul, hpt, integral_const_mul] }

theorem weightedGradBilin_apply {Ω : Set Vec2} {mesh : Finset (Affine.Simplex ℝ Vec2 2)}
    {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (d : Vec2 → ℝ) (hd_meas : AEStronglyMeasurable d (volume.restrict Ω))
    {C : ℝ} (hd_bdd : ∀ x ∈ Ω, |d x| ≤ C)
    (u v : ConformingScalarFE hmesh k) :
    weightedGradBilin hmesh k d hd_meas hd_bdd u v =
      ∫ x in Ω, d x * ⟪u.grad x, v.grad x⟫_ℝ := rfl

/-- Riesz-represented continuous linear operator `ConformingScalarFE hmesh k →L[ℝ]
ConformingScalarFE hmesh k` associated with `weightedGradBilin`. -/
def weightedGradOp {Ω : Set Vec2} {mesh : Finset (Affine.Simplex ℝ Vec2 2)}
    {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (d : Vec2 → ℝ) (hd_meas : AEStronglyMeasurable d (volume.restrict Ω))
    {C : ℝ} (hd_bdd : ∀ x ∈ Ω, |d x| ≤ C) :
    ConformingScalarFE hmesh k →L[ℝ] ConformingScalarFE hmesh k :=
  InnerProductSpace.continuousLinearMapOfBilin (weightedGradBilin hmesh k d hd_meas hd_bdd)

theorem inner_weightedGradOp {Ω : Set Vec2} {mesh : Finset (Affine.Simplex ℝ Vec2 2)}
    {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (d : Vec2 → ℝ) (hd_meas : AEStronglyMeasurable d (volume.restrict Ω))
    {C : ℝ} (hd_bdd : ∀ x ∈ Ω, |d x| ≤ C)
    (u v : ConformingScalarFE hmesh k) :
    ⟪weightedGradOp hmesh k d hd_meas hd_bdd u, v⟫_ℝ =
      ∫ x in Ω, d x * ⟪u.grad x, v.grad x⟫_ℝ :=
  InnerProductSpace.continuousLinearMapOfBilin_apply
    (weightedGradBilin hmesh k d hd_meas hd_bdd) u v

/-- Restriction of `weightedGradBilin` to the zero-mean subspace
`zeroMeanScalarSubmodule hmesh k`. -/
def weightedGradZeroMeanBilin {Ω : Set Vec2} {mesh : Finset (Affine.Simplex ℝ Vec2 2)}
    {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (d : Vec2 → ℝ) (hd_meas : AEStronglyMeasurable d (volume.restrict Ω))
    {C : ℝ} (hd_bdd : ∀ x ∈ Ω, |d x| ≤ C) :
    zeroMeanScalarSubmodule hmesh k →L[ℝ] zeroMeanScalarSubmodule hmesh k →L[ℝ] ℝ :=
  (weightedGradBilin hmesh k d hd_meas hd_bdd).bilinearComp
    ((zeroMeanScalarSubmodule hmesh k).subtypeL)
    ((zeroMeanScalarSubmodule hmesh k).subtypeL)

theorem weightedGradZeroMeanBilin_apply {Ω : Set Vec2}
    {mesh : Finset (Affine.Simplex ℝ Vec2 2)} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    (k : ℕ) (d : Vec2 → ℝ) (hd_meas : AEStronglyMeasurable d (volume.restrict Ω))
    {C : ℝ} (hd_bdd : ∀ x ∈ Ω, |d x| ≤ C)
    (u v : zeroMeanScalarSubmodule hmesh k) :
    weightedGradZeroMeanBilin hmesh k d hd_meas hd_bdd u v =
      ∫ x in Ω, d x * ⟪(u : ConformingScalarFE hmesh k).grad x,
        (v : ConformingScalarFE hmesh k).grad x⟫_ℝ := rfl

/-- Riesz-represented continuous linear operator on `zeroMeanScalarSubmodule hmesh k` associated
with `weightedGradZeroMeanBilin`. -/
def weightedGradZeroMeanOp {Ω : Set Vec2} {mesh : Finset (Affine.Simplex ℝ Vec2 2)}
    {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (d : Vec2 → ℝ) (hd_meas : AEStronglyMeasurable d (volume.restrict Ω))
    {C : ℝ} (hd_bdd : ∀ x ∈ Ω, |d x| ≤ C) :
    zeroMeanScalarSubmodule hmesh k →L[ℝ] zeroMeanScalarSubmodule hmesh k :=
  @InnerProductSpace.continuousLinearMapOfBilin ℝ (zeroMeanScalarSubmodule hmesh k) _ _ _ _
    (weightedGradZeroMeanBilin hmesh k d hd_meas hd_bdd)

theorem inner_weightedGradZeroMeanOp {Ω : Set Vec2}
    {mesh : Finset (Affine.Simplex ℝ Vec2 2)} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    (k : ℕ) (d : Vec2 → ℝ) (hd_meas : AEStronglyMeasurable d (volume.restrict Ω))
    {C : ℝ} (hd_bdd : ∀ x ∈ Ω, |d x| ≤ C)
    (u v : zeroMeanScalarSubmodule hmesh k) :
    ⟪weightedGradZeroMeanOp hmesh k d hd_meas hd_bdd u, v⟫_ℝ =
      ∫ x in Ω, d x * ⟪(u : ConformingScalarFE hmesh k).grad x,
        (v : ConformingScalarFE hmesh k).grad x⟫_ℝ :=
  @InnerProductSpace.continuousLinearMapOfBilin_apply ℝ (zeroMeanScalarSubmodule hmesh k) _ _ _ _
    (weightedGradZeroMeanBilin hmesh k d hd_meas hd_bdd) u v

section CrossDiffusionSystem

variable {Ω : Set Vec2} {mesh : Finset (Affine.Simplex ℝ Vec2 2)}
  {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ)
  (d : Fin 2 → Fin 2 → Vec2 → ℝ)
  (hd_meas : ∀ α β, AEStronglyMeasurable (d α β) (volume.restrict Ω))
  {C : ℝ} (hd_bdd : ∀ α β, ∀ x ∈ Ω, |d α β x| ≤ C)

/-- `2 × 2` finite-element cross-diffusion block operator on
`PiLp 2 (fun _ : Fin 2 ↦ ConformingScalarFE hmesh k)`. -/
def crossDiffusionBlockOp :
    PiLp 2 (fun _ : Fin 2 ↦ ConformingScalarFE hmesh k) →L[ℝ]
      PiLp 2 (fun _ : Fin 2 ↦ ConformingScalarFE hmesh k) :=
  blockMatrixOp fun α β ↦ weightedGradOp hmesh k (d α β) (hd_meas α β) (hd_bdd α β)

/-- `2 × 2` finite-element cross-diffusion block operator on the zero-mean subspace
`PiLp 2 (fun _ : Fin 2 ↦ zeroMeanScalarSubmodule hmesh k)`. -/
def crossDiffusionZeroMeanBlockOp :
    PiLp 2 (fun _ : Fin 2 ↦ zeroMeanScalarSubmodule hmesh k) →L[ℝ]
      PiLp 2 (fun _ : Fin 2 ↦ zeroMeanScalarSubmodule hmesh k) :=
  blockMatrixOp fun α β ↦ weightedGradZeroMeanOp hmesh k (d α β) (hd_meas α β) (hd_bdd α β)

private lemma integrableOn_grad_norm_sq {Ω : Set Vec2}
    {mesh : Finset (Affine.Simplex ℝ Vec2 2)} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    {k : ℕ} (u : ConformingScalarFE hmesh k) :
    IntegrableOn (fun x ↦ ⟪u.grad x, u.grad x⟫_ℝ) Ω volume := by
  simpa only [one_mul] using
    integrableOn_weightedGrad hmesh (fun _ ↦ (1 : ℝ)) aestronglyMeasurable_const
      (C := 1) (fun _ _ ↦ by norm_num) u u

private lemma crossDiffusion_inner_eq
    (u v : PiLp 2 (fun _ : Fin 2 ↦ ConformingScalarFE hmesh k)) :
    ⟪crossDiffusionBlockOp hmesh k d hd_meas hd_bdd u, v⟫_ℝ =
      ∫ x in Ω,
        (d 0 0 x * ⟪(u 0).grad x, (v 0).grad x⟫_ℝ + d 0 1 x * ⟪(u 1).grad x, (v 0).grad x⟫_ℝ +
         d 1 0 x * ⟪(u 0).grad x, (v 1).grad x⟫_ℝ + d 1 1 x * ⟪(u 1).grad x, (v 1).grad x⟫_ℝ) := by
  rw [crossDiffusionBlockOp, inner_apply_eq_sum_blockEntry]
  simp only [blockEntry_blockMatrixOp, inner_weightedGradOp, Fin.sum_univ_two, Fin.isValue]
  have h00 := integrableOn_weightedGrad hmesh (d 0 0) (hd_meas 0 0) (hd_bdd 0 0) (u 0) (v 0)
  have h01 := integrableOn_weightedGrad hmesh (d 0 1) (hd_meas 0 1) (hd_bdd 0 1) (u 1) (v 0)
  have h10 := integrableOn_weightedGrad hmesh (d 1 0) (hd_meas 1 0) (hd_bdd 1 0) (u 0) (v 1)
  have h11 := integrableOn_weightedGrad hmesh (d 1 1) (hd_meas 1 1) (hd_bdd 1 1) (u 1) (v 1)
  have h001 : IntegrableOn (fun x ↦
      d 0 0 x * ⟪(u 0).grad x, (v 0).grad x⟫_ℝ + d 0 1 x * ⟪(u 1).grad x, (v 0).grad x⟫_ℝ)
      Ω volume := h00.add h01
  have h101 : IntegrableOn (fun x ↦
      d 1 0 x * ⟪(u 0).grad x, (v 1).grad x⟫_ℝ + d 1 1 x * ⟪(u 1).grad x, (v 1).grad x⟫_ℝ)
      Ω volume := h10.add h11
  rw [← integral_add h00 h01, ← integral_add h10 h11, ← integral_add h001 h101]
  refine setIntegral_congr_fun hmesh.isOpen.measurableSet fun x _ ↦ ?_
  dsimp only [Fin.isValue]; ring

private lemma crossDiffusionZeroMean_inner_eq
    (u v : PiLp 2 (fun _ : Fin 2 ↦ zeroMeanScalarSubmodule hmesh k)) :
    ⟪crossDiffusionZeroMeanBlockOp hmesh k d hd_meas hd_bdd u, v⟫_ℝ =
      ∫ x in Ω,
        (d 0 0 x * ⟪(u 0 : ConformingScalarFE hmesh k).grad x,
          (v 0 : ConformingScalarFE hmesh k).grad x⟫_ℝ +
         d 0 1 x * ⟪(u 1 : ConformingScalarFE hmesh k).grad x,
          (v 0 : ConformingScalarFE hmesh k).grad x⟫_ℝ +
         d 1 0 x * ⟪(u 0 : ConformingScalarFE hmesh k).grad x,
          (v 1 : ConformingScalarFE hmesh k).grad x⟫_ℝ +
         d 1 1 x * ⟪(u 1 : ConformingScalarFE hmesh k).grad x,
          (v 1 : ConformingScalarFE hmesh k).grad x⟫_ℝ) := by
  rw [crossDiffusionZeroMeanBlockOp, inner_apply_eq_sum_blockEntry]
  simp only [blockEntry_blockMatrixOp, inner_weightedGradZeroMeanOp, Fin.sum_univ_two, Fin.isValue]
  have h00 := integrableOn_weightedGrad hmesh (d 0 0) (hd_meas 0 0) (hd_bdd 0 0)
    (u 0 : ConformingScalarFE hmesh k) (v 0 : ConformingScalarFE hmesh k)
  have h01 := integrableOn_weightedGrad hmesh (d 0 1) (hd_meas 0 1) (hd_bdd 0 1)
    (u 1 : ConformingScalarFE hmesh k) (v 0 : ConformingScalarFE hmesh k)
  have h10 := integrableOn_weightedGrad hmesh (d 1 0) (hd_meas 1 0) (hd_bdd 1 0)
    (u 0 : ConformingScalarFE hmesh k) (v 1 : ConformingScalarFE hmesh k)
  have h11 := integrableOn_weightedGrad hmesh (d 1 1) (hd_meas 1 1) (hd_bdd 1 1)
    (u 1 : ConformingScalarFE hmesh k) (v 1 : ConformingScalarFE hmesh k)
  have h001 : IntegrableOn (fun x ↦
      d 0 0 x * ⟪(u 0 : ConformingScalarFE hmesh k).grad x,
        (v 0 : ConformingScalarFE hmesh k).grad x⟫_ℝ +
      d 0 1 x * ⟪(u 1 : ConformingScalarFE hmesh k).grad x,
        (v 0 : ConformingScalarFE hmesh k).grad x⟫_ℝ) Ω volume := h00.add h01
  have h101 : IntegrableOn (fun x ↦
      d 1 0 x * ⟪(u 0 : ConformingScalarFE hmesh k).grad x,
        (v 1 : ConformingScalarFE hmesh k).grad x⟫_ℝ +
      d 1 1 x * ⟪(u 1 : ConformingScalarFE hmesh k).grad x,
        (v 1 : ConformingScalarFE hmesh k).grad x⟫_ℝ) Ω volume := h10.add h11
  rw [← integral_add h00 h01, ← integral_add h10 h11, ← integral_add h001 h101]
  refine setIntegral_congr_fun hmesh.isOpen.measurableSet fun x _ ↦ ?_
  dsimp only [Fin.isValue]; ring

private lemma grad_pair_elliptic_nonneg {d11 d12 d21 d22 : ℝ} (hd11 : 0 < d11) (hd22 : 0 < d22)
    (hdet : (d12 + d21) ^ 2 < 4 * d11 * d22) (g1 g2 : Vec2) :
    0 ≤ d11 * ⟪g1, g1⟫_ℝ + d12 * ⟪g2, g1⟫_ℝ + d21 * ⟪g1, g2⟫_ℝ + d22 * ⟪g2, g2⟫_ℝ := by
  obtain ⟨μ, hμ, hquad⟩ := ellipticity2x2_quadratic_ge hd11 hd22 hdet
  have h0 := hquad (g1 0) (g2 0)
  have h1 := hquad (g1 1) (g2 1)
  have hid :
      d11 * ⟪g1, g1⟫_ℝ + d12 * ⟪g2, g1⟫_ℝ + d21 * ⟪g1, g2⟫_ℝ + d22 * ⟪g2, g2⟫_ℝ =
        (d11 * g1 0 ^ 2 + (d12 + d21) * g1 0 * g2 0 + d22 * g2 0 ^ 2) +
          (d11 * g1 1 ^ 2 + (d12 + d21) * g1 1 * g2 1 + d22 * g2 1 ^ 2) := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
    ring
  rw [hid]
  have hnonneg : 0 ≤ μ * (g1 0 ^ 2 + g2 0 ^ 2) + μ * (g1 1 ^ 2 + g2 1 ^ 2) := by positivity
  linarith

private lemma grad_pair_elliptic_le_two_diag {d11 d12 d21 d22 : ℝ} (hd11 : 0 < d11) (hd22 : 0 < d22)
    (hdet : (d12 + d21) ^ 2 < 4 * d11 * d22) (hsym : d12 = d21) (g1 g2 : Vec2) :
    d11 * ⟪g1, g1⟫_ℝ + d12 * ⟪g2, g1⟫_ℝ + d21 * ⟪g1, g2⟫_ℝ + d22 * ⟪g2, g2⟫_ℝ ≤
      2 * (d11 * ⟪g1, g1⟫_ℝ + d22 * ⟪g2, g2⟫_ℝ) := by
  have hle := ellipticity2x2_quadratic_le_two_diag hd11 hd22 hdet hsym
  have h0 := hle (g1 0) (g2 0)
  have h1 := hle (g1 1) (g2 1)
  have hsym' : d21 = d12 := hsym.symm
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, hsym'] at h0 h1 ⊢
  linarith

private lemma crossDiffusion_integrand_eq_sum {g1 g2 : Vec2} {d11 d12 d21 d22 : ℝ} :
    d11 * ⟪g1, g1⟫_ℝ + d12 * ⟪g2, g1⟫_ℝ + d21 * ⟪g1, g2⟫_ℝ + d22 * ⟪g2, g2⟫_ℝ =
      (d11 * g1 0 ^ 2 + (d12 + d21) * g1 0 * g2 0 + d22 * g2 0 ^ 2) +
        (d11 * g1 1 ^ 2 + (d12 + d21) * g1 1 * g2 1 + d22 * g2 1 ^ 2) := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
  ring

/-- Symmetry and positive semidefiniteness (`0 ≤ A`) of `crossDiffusionBlockOp` on the full `P₁`
Neumann finite-element space `ConformingScalarFE hmesh k` under symmetric
cross-diffusion `(5.6)`. -/
theorem crossDiffusionBlockOp_nonneg
    (hsym : ∀ x ∈ Ω, d 0 1 x = d 1 0 x)
    (hell : ∀ x ∈ Ω,
      0 < d 0 0 x ∧ 0 < d 1 1 x ∧ (d 0 1 x + d 1 0 x) ^ 2 < 4 * d 0 0 x * d 1 1 x) :
    0 ≤ crossDiffusionBlockOp hmesh k d hd_meas hd_bdd := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  refine ⟨fun u v ↦ ?_, fun u ↦ ?_⟩
  · change ⟪crossDiffusionBlockOp hmesh k d hd_meas hd_bdd u, v⟫_ℝ =
      ⟪u, crossDiffusionBlockOp hmesh k d hd_meas hd_bdd v⟫_ℝ
    rw [crossDiffusion_inner_eq]
    conv_rhs => rw [real_inner_comm, crossDiffusion_inner_eq]
    refine setIntegral_congr_fun hmesh.isOpen.measurableSet fun x hx ↦ ?_
    rw [hsym x hx, real_inner_comm ((u 0).grad x) ((v 0).grad x),
      real_inner_comm ((u 1).grad x) ((v 0).grad x),
      real_inner_comm ((u 0).grad x) ((v 1).grad x),
      real_inner_comm ((u 1).grad x) ((v 1).grad x)]
    ring
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real, crossDiffusion_inner_eq]
    refine setIntegral_nonneg hmesh.isOpen.measurableSet fun x hx ↦ ?_
    have hpt := hell x hx
    exact grad_pair_elliptic_nonneg hpt.1 hpt.2.1 hpt.2.2 ((u 0).grad x) ((u 1).grad x)

/-- Automatic `γ = 2` diagonal domination (`FormLe A (2 • diagBlockOp A)`) for
`crossDiffusionBlockOp` on `ConformingScalarFE hmesh k` under symmetric cross-diffusion `(5.6)`. -/
theorem crossDiffusionBlockOp_gamma_two
    (hsym : ∀ x ∈ Ω, d 0 1 x = d 1 0 x)
    (hell : ∀ x ∈ Ω,
      0 < d 0 0 x ∧ 0 < d 1 1 x ∧ (d 0 1 x + d 1 0 x) ^ 2 < 4 * d 0 0 x * d 1 1 x) :
    FormLe (crossDiffusionBlockOp hmesh k d hd_meas hd_bdd)
      ((2 : ℝ) • diagBlockOp (crossDiffusionBlockOp hmesh k d hd_meas hd_bdd)) := by
  intro u
  rw [smul_apply, inner_smul_left, RCLike.conj_to_real, crossDiffusion_inner_eq]
  have h00 := integrableOn_weightedGrad hmesh (d 0 0) (hd_meas 0 0) (hd_bdd 0 0) (u 0) (u 0)
  have h01 := integrableOn_weightedGrad hmesh (d 0 1) (hd_meas 0 1) (hd_bdd 0 1) (u 1) (u 0)
  have h10 := integrableOn_weightedGrad hmesh (d 1 0) (hd_meas 1 0) (hd_bdd 1 0) (u 0) (u 1)
  have h11 := integrableOn_weightedGrad hmesh (d 1 1) (hd_meas 1 1) (hd_bdd 1 1) (u 1) (u 1)
  have hdiag :
      ⟪diagBlockOp (crossDiffusionBlockOp hmesh k d hd_meas hd_bdd) u, u⟫_ℝ =
        ∫ x in Ω, (d 0 0 x * ⟪(u 0).grad x, (u 0).grad x⟫_ℝ +
          d 1 1 x * ⟪(u 1).grad x, (u 1).grad x⟫_ℝ) := by
    rw [inner_diagBlockOp_apply, crossDiffusionBlockOp]
    simp only [blockEntry_blockMatrixOp, inner_weightedGradOp, Fin.sum_univ_two, Fin.isValue]
    rw [← integral_add h00 h11]
  rw [hdiag, ← integral_const_mul]
  have hint_lhs : IntegrableOn (fun x ↦
      d 0 0 x * ⟪(u 0).grad x, (u 0).grad x⟫_ℝ + d 0 1 x * ⟪(u 1).grad x, (u 0).grad x⟫_ℝ +
      d 1 0 x * ⟪(u 0).grad x, (u 1).grad x⟫_ℝ + d 1 1 x * ⟪(u 1).grad x, (u 1).grad x⟫_ℝ)
      Ω volume := ((h00.add h01).add h10).add h11
  have hint_rhs : IntegrableOn (fun x ↦
      2 * (d 0 0 x * ⟪(u 0).grad x, (u 0).grad x⟫_ℝ + d 1 1 x * ⟪(u 1).grad x, (u 1).grad x⟫_ℝ))
      Ω volume := (h00.add h11).const_mul 2
  refine setIntegral_mono_on hint_lhs hint_rhs hmesh.isOpen.measurableSet fun x hx ↦ ?_
  have hpt := hell x hx
  exact grad_pair_elliptic_le_two_diag hpt.1 hpt.2.1 hpt.2.2 (hsym x hx)
    ((u 0).grad x) ((u 1).grad x)

/-- Strict positive definiteness (`IsPosDefOp`) of `crossDiffusionZeroMeanBlockOp` on the
zero-mean finite-element subspace `zeroMeanScalarSubmodule hmesh k` when `Ω` is preconnected and
the diffusion matrix satisfies uniform coercivity `0 < μ₀` (`μ₀ ≤ μ(x)`). -/
theorem crossDiffusionZeroMeanBlockOp_isPosDefOp (hconn : IsPreconnected Ω)
    (hsym : ∀ x ∈ Ω, d 0 1 x = d 1 0 x)
    {μ₀ : ℝ} (hμ₀ : 0 < μ₀)
    (hcoerc : ∀ x ∈ Ω, ∀ g1 g2 : ℝ,
      μ₀ * (g1 ^ 2 + g2 ^ 2) ≤
        d 0 0 x * g1 ^ 2 + (d 0 1 x + d 1 0 x) * g1 * g2 + d 1 1 x * g2 ^ 2) :
    IsPosDefOp (crossDiffusionZeroMeanBlockOp hmesh k d hd_meas hd_bdd) := by
  refine ⟨fun u v ↦ ?_, fun u hu ↦ ?_⟩
  · change ⟪crossDiffusionZeroMeanBlockOp hmesh k d hd_meas hd_bdd u, v⟫_ℝ =
      ⟪u, crossDiffusionZeroMeanBlockOp hmesh k d hd_meas hd_bdd v⟫_ℝ
    rw [crossDiffusionZeroMean_inner_eq]
    conv_rhs => rw [real_inner_comm, crossDiffusionZeroMean_inner_eq]
    refine setIntegral_congr_fun hmesh.isOpen.measurableSet fun x hx ↦ ?_
    rw [hsym x hx,
      real_inner_comm ((u 0 : ConformingScalarFE hmesh k).grad x)
        ((v 0 : ConformingScalarFE hmesh k).grad x),
      real_inner_comm ((u 1 : ConformingScalarFE hmesh k).grad x)
        ((v 0 : ConformingScalarFE hmesh k).grad x),
      real_inner_comm ((u 0 : ConformingScalarFE hmesh k).grad x)
        ((v 1 : ConformingScalarFE hmesh k).grad x),
      real_inner_comm ((u 1 : ConformingScalarFE hmesh k).grad x)
        ((v 1 : ConformingScalarFE hmesh k).grad x)]
    ring
  · rw [crossDiffusionZeroMean_inner_eq]
    set u0 : ConformingScalarFE hmesh k := (u 0 : zeroMeanScalarSubmodule hmesh k).1
    set u1 : ConformingScalarFE hmesh k := (u 1 : zeroMeanScalarSubmodule hmesh k).1
    have hi0 : IntegrableOn (fun x ↦ ⟪u0.grad x, u0.grad x⟫_ℝ) Ω volume :=
      integrableOn_grad_norm_sq hmesh u0
    have hi1 : IntegrableOn (fun x ↦ ⟪u1.grad x, u1.grad x⟫_ℝ) Ω volume :=
      integrableOn_grad_norm_sq hmesh u1
    have hint_lhs : IntegrableOn (fun x ↦
        μ₀ * (⟪u0.grad x, u0.grad x⟫_ℝ + ⟪u1.grad x, u1.grad x⟫_ℝ)) Ω volume :=
      (hi0.add hi1).const_mul μ₀
    have h00 := integrableOn_weightedGrad hmesh (d 0 0) (hd_meas 0 0) (hd_bdd 0 0) u0 u0
    have h01 := integrableOn_weightedGrad hmesh (d 0 1) (hd_meas 0 1) (hd_bdd 0 1) u1 u0
    have h10 := integrableOn_weightedGrad hmesh (d 1 0) (hd_meas 1 0) (hd_bdd 1 0) u0 u1
    have h11 := integrableOn_weightedGrad hmesh (d 1 1) (hd_meas 1 1) (hd_bdd 1 1) u1 u1
    have hint_rhs : IntegrableOn (fun x ↦
        d 0 0 x * ⟪u0.grad x, u0.grad x⟫_ℝ + d 0 1 x * ⟪u1.grad x, u0.grad x⟫_ℝ +
        d 1 0 x * ⟪u0.grad x, u1.grad x⟫_ℝ + d 1 1 x * ⟪u1.grad x, u1.grad x⟫_ℝ)
        Ω volume := ((h00.add h01).add h10).add h11
    have hlow : μ₀ * (pressureGradNormSq hmesh k u0 + pressureGradNormSq hmesh k u1) ≤
        ∫ x in Ω, (d 0 0 x * ⟪u0.grad x, u0.grad x⟫_ℝ + d 0 1 x * ⟪u1.grad x, u0.grad x⟫_ℝ +
          d 1 0 x * ⟪u0.grad x, u1.grad x⟫_ℝ + d 1 1 x * ⟪u1.grad x, u1.grad x⟫_ℝ) := by
      rw [pressureGradNormSq_def, pressureGradNormSq_def, pressureGradInner_def,
        pressureGradInner_def, ← integral_add hi0 hi1, ← integral_const_mul]
      refine setIntegral_mono_on hint_lhs hint_rhs hmesh.isOpen.measurableSet fun x hx ↦ ?_
      rw [crossDiffusion_integrand_eq_sum]
      have h0 := hcoerc x hx (u0.grad x 0) (u1.grad x 0)
      have h1 := hcoerc x hx (u0.grad x 1) (u1.grad x 1)
      have hsum :
          μ₀ * (⟪u0.grad x, u0.grad x⟫_ℝ + ⟪u1.grad x, u1.grad x⟫_ℝ) =
            μ₀ * (u0.grad x 0 ^ 2 + u1.grad x 0 ^ 2) +
              μ₀ * (u0.grad x 1 ^ 2 + u1.grad x 1 ^ 2) := by
        simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
        ring
      rw [hsum]
      exact add_le_add h0 h1
    have hne : u0 ≠ 0 ∨ u1 ≠ 0 := by
      by_contra hzero
      push Not at hzero
      apply hu
      refine PiLp.ext fun i ↦ ?_
      fin_cases i
      · exact Subtype.ext hzero.1
      · exact Subtype.ext hzero.2
    have hsum_pos : 0 < pressureGradNormSq hmesh k u0 + pressureGradNormSq hmesh k u1 := by
      have h0nn := pressureGradNormSq_nonneg hmesh u0
      have h1nn := pressureGradNormSq_nonneg hmesh u1
      rcases hne with h0 | h1
      · have h0pos : 0 < pressureGradNormSq hmesh k u0 := lt_of_le_of_ne h0nn fun h ↦ h0
          ((pressureGradNormSq_eq_zero_iff_of_mem_zeroMean hmesh hconn (u 0).2).mp h.symm)
        linarith
      · have h1pos : 0 < pressureGradNormSq hmesh k u1 := lt_of_le_of_ne h1nn fun h ↦ h1
          ((pressureGradNormSq_eq_zero_iff_of_mem_zeroMean hmesh hconn (u 1).2).mp h.symm)
        linarith
    exact lt_of_lt_of_le (mul_pos hμ₀ hsum_pos) hlow

/-- Automatic `γ = 2` diagonal domination (`FormLe A (2 • diagBlockOp A)`) for
`crossDiffusionZeroMeanBlockOp` on `zeroMeanScalarSubmodule hmesh k`. -/
theorem crossDiffusionZeroMeanBlockOp_gamma_two
    (hsym : ∀ x ∈ Ω, d 0 1 x = d 1 0 x)
    (hell : ∀ x ∈ Ω,
      0 < d 0 0 x ∧ 0 < d 1 1 x ∧ (d 0 1 x + d 1 0 x) ^ 2 < 4 * d 0 0 x * d 1 1 x) :
    FormLe (crossDiffusionZeroMeanBlockOp hmesh k d hd_meas hd_bdd)
      ((2 : ℝ) • diagBlockOp (crossDiffusionZeroMeanBlockOp hmesh k d hd_meas hd_bdd)) := by
  intro u
  rw [smul_apply, inner_smul_left, RCLike.conj_to_real, crossDiffusionZeroMean_inner_eq]
  have h00 := integrableOn_weightedGrad hmesh (d 0 0) (hd_meas 0 0) (hd_bdd 0 0)
    (u 0 : ConformingScalarFE hmesh k) (u 0 : ConformingScalarFE hmesh k)
  have h01 := integrableOn_weightedGrad hmesh (d 0 1) (hd_meas 0 1) (hd_bdd 0 1)
    (u 1 : ConformingScalarFE hmesh k) (u 0 : ConformingScalarFE hmesh k)
  have h10 := integrableOn_weightedGrad hmesh (d 1 0) (hd_meas 1 0) (hd_bdd 1 0)
    (u 0 : ConformingScalarFE hmesh k) (u 1 : ConformingScalarFE hmesh k)
  have h11 := integrableOn_weightedGrad hmesh (d 1 1) (hd_meas 1 1) (hd_bdd 1 1)
    (u 1 : ConformingScalarFE hmesh k) (u 1 : ConformingScalarFE hmesh k)
  have hdiag :
      ⟪diagBlockOp (crossDiffusionZeroMeanBlockOp hmesh k d hd_meas hd_bdd) u, u⟫_ℝ =
        ∫ x in Ω,
          (d 0 0 x * ⟪(u 0 : ConformingScalarFE hmesh k).grad x,
            (u 0 : ConformingScalarFE hmesh k).grad x⟫_ℝ +
          d 1 1 x * ⟪(u 1 : ConformingScalarFE hmesh k).grad x,
            (u 1 : ConformingScalarFE hmesh k).grad x⟫_ℝ) := by
    rw [inner_diagBlockOp_apply, crossDiffusionZeroMeanBlockOp]
    simp only [blockEntry_blockMatrixOp, inner_weightedGradZeroMeanOp, Fin.sum_univ_two,
      Fin.isValue]
    rw [← integral_add h00 h11]
  rw [hdiag, ← integral_const_mul]
  have hint_lhs : IntegrableOn (fun x ↦
      d 0 0 x * ⟪(u 0 : ConformingScalarFE hmesh k).grad x,
        (u 0 : ConformingScalarFE hmesh k).grad x⟫_ℝ +
      d 0 1 x * ⟪(u 1 : ConformingScalarFE hmesh k).grad x,
        (u 0 : ConformingScalarFE hmesh k).grad x⟫_ℝ +
      d 1 0 x * ⟪(u 0 : ConformingScalarFE hmesh k).grad x,
        (u 1 : ConformingScalarFE hmesh k).grad x⟫_ℝ +
      d 1 1 x * ⟪(u 1 : ConformingScalarFE hmesh k).grad x,
        (u 1 : ConformingScalarFE hmesh k).grad x⟫_ℝ)
      Ω volume := ((h00.add h01).add h10).add h11
  have hint_rhs : IntegrableOn (fun x ↦
      2 * (d 0 0 x * ⟪(u 0 : ConformingScalarFE hmesh k).grad x,
        (u 0 : ConformingScalarFE hmesh k).grad x⟫_ℝ +
        d 1 1 x * ⟪(u 1 : ConformingScalarFE hmesh k).grad x,
        (u 1 : ConformingScalarFE hmesh k).grad x⟫_ℝ))
      Ω volume := (h00.add h11).const_mul 2
  refine setIntegral_mono_on hint_lhs hint_rhs hmesh.isOpen.measurableSet fun x hx ↦ ?_
  have hpt := hell x hx
  exact grad_pair_elliptic_le_two_diag hpt.1 hpt.2.1 hpt.2.2 (hsym x hx)
    ((u 0 : ConformingScalarFE hmesh k).grad x) ((u 1 : ConformingScalarFE hmesh k).grad x)

end CrossDiffusionSystem

/-! ### Semi-Discrete Galerkin Variational Cauchy Problem `(5.4)`--`(5.5)` and `L²(Ω)` Projection -/

section GalerkinVariationalCauchy

variable {Ω : Set Vec2} {mesh : Finset (Affine.Simplex ℝ Vec2 2)}
  {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ)

/-- Canonical isometric linear embedding
`ConformingScalarFE hmesh k →ₗ[ℝ] Lp ℝ 2 (volume.restrict Ω)`. -/
def scalarFEToL2 :
    ConformingScalarFE hmesh k →ₗ[ℝ] Lp ℝ 2 (volume.restrict Ω) where
  toFun u := (memLp_scalarFE_value hmesh u).toLp u
  map_add' u₁ u₂ := by
    rw [← (memLp_scalarFE_value hmesh u₁).toLp_add (memLp_scalarFE_value hmesh u₂),
      MemLp.toLp_eq_toLp_iff]
    rfl
  map_smul' r u := by
    rw [RingHom.id_apply, ← (memLp_scalarFE_value hmesh u).toLp_const_smul r,
      MemLp.toLp_eq_toLp_iff]
    rfl

theorem inner_scalarFEToL2 (u v : ConformingScalarFE hmesh k) :
    ⟪scalarFEToL2 hmesh k u, scalarFEToL2 hmesh k v⟫_ℝ = ⟪u, v⟫_ℝ := by
  rw [L2.inner_def, ConformingFE.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_scalarFE_value hmesh u).coeFn_toLp,
    (memLp_scalarFE_value hmesh v).coeFn_toLp] with x hu hv
  dsimp only [scalarFEToL2, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hu, hv]

/-- `L²(Ω)` orthogonal Riesz projection `P : L²(Ω) → V_h = ConformingScalarFE hmesh k` characterized
by `⟪scalarFEL2Proj hmesh k w, v⟫_ℝ = ⟪w, scalarFEToL2 hmesh k v⟫_ℝ` for all `v ∈ V_h`. -/
def scalarFEL2Proj (w : Lp ℝ 2 (volume.restrict Ω)) : ConformingScalarFE hmesh k :=
  (InnerProductSpace.toDual ℝ (ConformingScalarFE hmesh k)).symm <|
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ ⟪w, scalarFEToL2 hmesh k v⟫_ℝ
        map_add' := fun v₁ v₂ ↦ by rw [map_add, inner_add_right]
        map_smul' := fun r v ↦ by rw [map_smul, real_inner_smul_right]; rfl }

/-- Defining `L²(Ω)` Galerkin orthogonality of `scalarFEL2Proj`:
`⟪scalarFEL2Proj hmesh k w, v⟫_ℝ = ⟪w, scalarFEToL2 hmesh k v⟫_ℝ`. -/
@[simp, grind =]
theorem inner_scalarFEL2Proj (w : Lp ℝ 2 (volume.restrict Ω)) (v : ConformingScalarFE hmesh k) :
    ⟪scalarFEL2Proj hmesh k w, v⟫_ℝ = ⟪w, scalarFEToL2 hmesh k v⟫_ℝ := by
  dsimp only [scalarFEL2Proj]
  rw [InnerProductSpace.toDual_symm_apply]
  rfl

/-- `L²(Ω)` orthogonal Riesz projection onto the zero-mean conforming subspace
`V_{h,0} = zeroMeanScalarSubmodule hmesh k`. -/
def zeroMeanScalarFEL2Proj (w : Lp ℝ 2 (volume.restrict Ω)) :
    zeroMeanScalarSubmodule hmesh k :=
  (@InnerProductSpace.toDual ℝ (zeroMeanScalarSubmodule hmesh k) _ _ _).symm <|
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ ⟪w, scalarFEToL2 hmesh k v.1⟫_ℝ
        map_add' := fun v₁ v₂ ↦ by
          change ⟪w, scalarFEToL2 hmesh k (v₁.1 + v₂.1)⟫_ℝ = _
          rw [map_add, inner_add_right]
        map_smul' := fun r v ↦ by
          change ⟪w, scalarFEToL2 hmesh k (r • v.1)⟫_ℝ = _
          rw [map_smul, real_inner_smul_right]; rfl }

/-- Defining `L²(Ω)` Galerkin orthogonality of `zeroMeanScalarFEL2Proj`:
`⟪zeroMeanScalarFEL2Proj hmesh k w, v⟫_ℝ = ⟪w, scalarFEToL2 hmesh k v.1⟫_ℝ`. -/
theorem inner_zeroMeanScalarFEL2Proj (w : Lp ℝ 2 (volume.restrict Ω))
    (v : zeroMeanScalarSubmodule hmesh k) :
    ⟪zeroMeanScalarFEL2Proj hmesh k w, v⟫_ℝ = ⟪w, scalarFEToL2 hmesh k v.1⟫_ℝ := by
  dsimp only [zeroMeanScalarFEL2Proj]
  rw [InnerProductSpace.toDual_symm_apply]
  rfl

private lemma hasDerivAt_eq_of_inner_add_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : ℝ → E} {t : ℝ} {z : E} :
    (∀ v : E, HasDerivAt (fun s ↦ ⟪f s, v⟫_ℝ) (-⟪z, v⟫_ℝ) t) ↔ HasDerivAt f (-z) t := by
  constructor
  · intro h
    let b := stdOrthonormalBasis ℝ E
    have hcoord : ∀ i, HasDerivAt (fun s ↦ ⟪b i, f s⟫_ℝ) (⟪b i, -z⟫_ℝ) t := fun i ↦ by
      simpa only [real_inner_comm (b i), inner_neg_right] using h (b i)
    have hsum : HasDerivAt (fun s ↦ ∑ i, ⟪b i, f s⟫_ℝ • b i) (∑ i, ⟪b i, -z⟫_ℝ • b i) t :=
      HasDerivAt.fun_sum fun i _ ↦ (hcoord i).smul_const (b i)
    have hrepr : ∀ x : E, ∑ i, ⟪b i, x⟫_ℝ • b i = x := fun x ↦ by
      simpa only [b.repr_apply_apply] using b.sum_repr x
    have hfun : (fun s ↦ ∑ i, ⟪b i, f s⟫_ℝ • b i) = f := funext fun s ↦ hrepr (f s)
    rw [hfun, hrepr (-z)] at hsum
    exact hsum
  · intro hf v
    have h := (innerSL ℝ v).hasFDerivAt.comp t hf
    have hfun : (⇑(innerSL ℝ v) ∘ f) = (fun s ↦ ⟪f s, v⟫_ℝ) :=
      funext fun s ↦ real_inner_comm (f s) v
    have hval : (innerSL ℝ v).comp (ContinuousLinearMap.toSpanSingleton ℝ (-z)) =
        ContinuousLinearMap.toSpanSingleton ℝ (-⟪z, v⟫_ℝ) := by
      ext
      simp [real_inner_comm]
    rw [hfun, hval] at h
    exact h

/-- Semi-discrete Galerkin variational Cauchy problem `(5.4)`--`(5.5)` on `V_h²` for `2 × 2`
cross-diffusion bilinear forms `a_{α,β}` and `L²(Ω)` initial data `w⁰ : Fin 2 → L²(Ω)`:
for all test functions `v : ConformingScalarFE hmesh k`,
`(∂u_α/∂t, v) + a_{α,1}(u₁, v) + a_{α,2}(u₂, v) = 0` on `(0, T]`, `u_α` continuous on `[0, T]`,
and `(u_α(0), v) = (w_α⁰, v)` in `L²(Ω)`. -/
def IsGalerkinCrossDiffusionCauchy
    (d : Fin 2 → Fin 2 → Vec2 → ℝ)
    (hd_meas : ∀ α β, AEStronglyMeasurable (d α β) (volume.restrict Ω))
    {C : ℝ} (hd_bdd : ∀ α β, ∀ x ∈ Ω, |d α β x| ≤ C)
    (T : ℝ) (u : ℝ → PiLp 2 (fun _ : Fin 2 ↦ ConformingScalarFE hmesh k))
    (w₀ : Fin 2 → Lp ℝ 2 (volume.restrict Ω)) : Prop :=
  (∀ α : Fin 2, ContinuousOn (fun s ↦ u s α) (Set.Icc 0 T)) ∧
    (∀ t ∈ Set.Ioc 0 T, ∀ α : Fin 2, ∀ v : ConformingScalarFE hmesh k,
      HasDerivAt (fun s ↦ ⟪u s α, v⟫_ℝ)
        (-(weightedGradBilin hmesh k (d α 0) (hd_meas α 0) (hd_bdd α 0) (u t 0) v +
            weightedGradBilin hmesh k (d α 1) (hd_meas α 1) (hd_bdd α 1) (u t 1) v)) t) ∧
    (∀ α : Fin 2, ∀ v : ConformingScalarFE hmesh k,
      ⟪u 0 α, v⟫_ℝ = ⟪w₀ α, scalarFEToL2 hmesh k v⟫_ℝ)

/-- Exact equivalence (`DC-sys.tex`, eqs. `(5.4)`--`(5.5)` ↔ `(2.1)`--`(2.2)`) between the
semi-discrete Galerkin variational Cauchy problem on `V_h²` and the componentwise operator-matrix
Cauchy system with `L²(Ω)`-projected initial data `u_α⁰ = P w_α⁰`. -/
theorem isGalerkinCrossDiffusionCauchy_iff_isComponentwiseCauchy
    (d : Fin 2 → Fin 2 → Vec2 → ℝ)
    (hd_meas : ∀ α β, AEStronglyMeasurable (d α β) (volume.restrict Ω))
    {C : ℝ} (hd_bdd : ∀ α β, ∀ x ∈ Ω, |d α β x| ≤ C)
    (T : ℝ) (u : ℝ → PiLp 2 (fun _ : Fin 2 ↦ ConformingScalarFE hmesh k))
    (w₀ : Fin 2 → Lp ℝ 2 (volume.restrict Ω)) :
    IsGalerkinCrossDiffusionCauchy hmesh k d hd_meas hd_bdd T u w₀ ↔
      IsComponentwiseCauchy
        (fun α β ↦ weightedGradOp hmesh k (d α β) (hd_meas α β) (hd_bdd α β)) T u
        (WithLp.toLp 2 (fun α ↦ scalarFEL2Proj hmesh k (w₀ α))) := by
  rw [IsGalerkinCrossDiffusionCauchy, isComponentwiseCauchy_iff]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · refine forall_congr' fun t ↦ imp_congr_right fun _ ↦ forall_congr' fun α ↦ ?_
    have hsum :
        ∀ v : ConformingScalarFE hmesh k,
          weightedGradBilin hmesh k (d α 0) (hd_meas α 0) (hd_bdd α 0) (u t 0) v +
              weightedGradBilin hmesh k (d α 1) (hd_meas α 1) (hd_bdd α 1) (u t 1) v =
            ⟪∑ β : Fin 2, weightedGradOp hmesh k (d α β) (hd_meas α β) (hd_bdd α β) (u t β),
              v⟫_ℝ := fun v ↦ by
      rw [Fin.sum_univ_two, inner_add_left, inner_weightedGradOp, inner_weightedGradOp,
        weightedGradBilin_apply, weightedGradBilin_apply]
    simp_rw [hsum]
    exact hasDerivAt_eq_of_inner_add_eq_zero
  · refine forall_congr' fun α ↦ ?_
    constructor
    · intro h
      refine ext_inner_right ℝ fun v ↦ ?_
      rw [h v, ← inner_scalarFEL2Proj]
    · intro h v
      rw [h, ← inner_scalarFEL2Proj]

/-- Direct equivalence between the semi-discrete Galerkin variational Cauchy problem
`(5.4)`--`(5.5)` on `V_h²` and the vector Cauchy problem `(2.3)`--`(2.4)` for
`crossDiffusionBlockOp` with `L²(Ω)`-projected initial data `u⁰ = (P w₁⁰, P w₂⁰)`. -/
theorem isGalerkinCrossDiffusionCauchy_iff_isVectorCauchy
    (d : Fin 2 → Fin 2 → Vec2 → ℝ)
    (hd_meas : ∀ α β, AEStronglyMeasurable (d α β) (volume.restrict Ω))
    {C : ℝ} (hd_bdd : ∀ α β, ∀ x ∈ Ω, |d α β x| ≤ C)
    (T : ℝ) (u : ℝ → PiLp 2 (fun _ : Fin 2 ↦ ConformingScalarFE hmesh k))
    (w₀ : Fin 2 → Lp ℝ 2 (volume.restrict Ω)) :
    IsGalerkinCrossDiffusionCauchy hmesh k d hd_meas hd_bdd T u w₀ ↔
      IsVectorCauchy (crossDiffusionBlockOp hmesh k d hd_meas hd_bdd) T u
        (WithLp.toLp 2 (fun α ↦ scalarFEL2Proj hmesh k (w₀ α))) :=
  (isGalerkinCrossDiffusionCauchy_iff_isComponentwiseCauchy hmesh k d hd_meas hd_bdd T u w₀).trans
    (isComponentwiseCauchy_iff_isVectorCauchy _ T u _)

/-- Semi-discrete Galerkin variational Cauchy problem `(5.4)`--`(5.5)` restricted to the zero-mean
conforming subspace `V_{h,0}²`. -/
def IsGalerkinZeroMeanCrossDiffusionCauchy
    (d : Fin 2 → Fin 2 → Vec2 → ℝ)
    (hd_meas : ∀ α β, AEStronglyMeasurable (d α β) (volume.restrict Ω))
    {C : ℝ} (hd_bdd : ∀ α β, ∀ x ∈ Ω, |d α β x| ≤ C)
    (T : ℝ) (u : ℝ → PiLp 2 (fun _ : Fin 2 ↦ zeroMeanScalarSubmodule hmesh k))
    (w₀ : Fin 2 → Lp ℝ 2 (volume.restrict Ω)) : Prop :=
  (∀ α : Fin 2, ContinuousOn (fun s ↦ u s α) (Set.Icc 0 T)) ∧
    (∀ t ∈ Set.Ioc 0 T, ∀ α : Fin 2, ∀ v : zeroMeanScalarSubmodule hmesh k,
      HasDerivAt (fun s ↦ ⟪u s α, v⟫_ℝ)
        (-(weightedGradZeroMeanBilin hmesh k (d α 0) (hd_meas α 0) (hd_bdd α 0) (u t 0) v +
            weightedGradZeroMeanBilin hmesh k (d α 1) (hd_meas α 1) (hd_bdd α 1) (u t 1) v)) t) ∧
    (∀ α : Fin 2, ∀ v : zeroMeanScalarSubmodule hmesh k,
      ⟪u 0 α, v⟫_ℝ = ⟪w₀ α, scalarFEToL2 hmesh k v.1⟫_ℝ)

/-- Exact equivalence between the zero-mean semi-discrete Galerkin variational Cauchy problem
`(5.4)`--`(5.5)` on `V_{h,0}²` and the vector Cauchy problem `(2.3)`--`(2.4)` for
`crossDiffusionZeroMeanBlockOp` with zero-mean `L²(Ω)`-projected initial data. -/
theorem isGalerkinZeroMeanCrossDiffusionCauchy_iff_isVectorCauchy
    (d : Fin 2 → Fin 2 → Vec2 → ℝ)
    (hd_meas : ∀ α β, AEStronglyMeasurable (d α β) (volume.restrict Ω))
    {C : ℝ} (hd_bdd : ∀ α β, ∀ x ∈ Ω, |d α β x| ≤ C)
    (T : ℝ) (u : ℝ → PiLp 2 (fun _ : Fin 2 ↦ zeroMeanScalarSubmodule hmesh k))
    (w₀ : Fin 2 → Lp ℝ 2 (volume.restrict Ω)) :
    IsGalerkinZeroMeanCrossDiffusionCauchy hmesh k d hd_meas hd_bdd T u w₀ ↔
      IsVectorCauchy (crossDiffusionZeroMeanBlockOp hmesh k d hd_meas hd_bdd) T u
        (WithLp.toLp 2 (fun α ↦ zeroMeanScalarFEL2Proj hmesh k (w₀ α))) := by
  rw [crossDiffusionZeroMeanBlockOp, ← isComponentwiseCauchy_iff_isVectorCauchy,
    IsGalerkinZeroMeanCrossDiffusionCauchy, isComponentwiseCauchy_iff]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · refine forall_congr' fun t ↦ imp_congr_right fun _ ↦ forall_congr' fun α ↦ ?_
    have hsum :
        ∀ v : zeroMeanScalarSubmodule hmesh k,
          weightedGradZeroMeanBilin hmesh k (d α 0) (hd_meas α 0) (hd_bdd α 0) (u t 0) v +
              weightedGradZeroMeanBilin hmesh k (d α 1) (hd_meas α 1) (hd_bdd α 1) (u t 1) v =
            ⟪∑ β : Fin 2,
                weightedGradZeroMeanOp hmesh k (d α β) (hd_meas α β) (hd_bdd α β) (u t β),
              v⟫_ℝ := fun v ↦ by
      rw [Fin.sum_univ_two, inner_add_left, inner_weightedGradZeroMeanOp,
        inner_weightedGradZeroMeanOp, weightedGradZeroMeanBilin_apply,
        weightedGradZeroMeanBilin_apply]
    simp_rw [hsum]
    exact hasDerivAt_eq_of_inner_add_eq_zero
  · refine forall_congr' fun α ↦ ?_
    constructor
    · intro h
      refine ext_inner_right ℝ fun v ↦ ?_
      rw [h v, ← inner_zeroMeanScalarFEL2Proj]
    · intro h v
      rw [h, ← inner_zeroMeanScalarFEL2Proj]

end GalerkinVariationalCauchy

/-! ### Discontinuous Cross-Diffusion Model Operator on `(0, 1)²` -/

/-- `2 × 2` coefficient matrix for the discontinuous cross-diffusion test problem on `(0, 1)²`. -/
def testProblemCoeff : Fin 2 → Fin 2 → Vec2 → ℝ
  | ⟨0, _⟩, ⟨0, _⟩ => diffCoeff11
  | ⟨0, _⟩, ⟨1, _⟩ => diffCoeff12
  | ⟨1, _⟩, ⟨0, _⟩ => diffCoeff21
  | ⟨1, _⟩, ⟨1, _⟩ => diffCoeff22

/-- Measurability of `testProblemCoeff α β` on `unitSquareOpen`. -/
theorem testProblemCoeff_aestronglyMeasurable (α β : Fin 2) :
    AEStronglyMeasurable (testProblemCoeff α β) (volume.restrict unitSquareOpen) := by
  have hs : MeasurableSet {x : Vec2 | (1 / 2 : ℝ) < x 1} :=
    isOpen_lt continuous_const (PiLp.continuous_apply 2 _ (1 : Fin 2)) |>.measurableSet
  refine (?_ : Measurable (testProblemCoeff α β)).aestronglyMeasurable
  fin_cases α <;> fin_cases β <;> exact Measurable.ite hs measurable_const measurable_const

/-- Uniform pointwise bound `|testProblemCoeff α β x| ≤ 5` for every `x : Vec2`. -/
theorem testProblemCoeff_bdd (α β : Fin 2) (x : Vec2) :
    |testProblemCoeff α β x| ≤ 5 := by
  fin_cases α <;> fin_cases β <;>
    dsimp [testProblemCoeff, diffCoeff11, diffCoeff12, diffCoeff21, diffCoeff22] <;>
    split_ifs <;> norm_num

private lemma testProblemCoeff_symm (x : Vec2) :
    testProblemCoeff 0 1 x = testProblemCoeff 1 0 x := rfl

private lemma testProblemCoeff_ell (x : Vec2) :
    0 < testProblemCoeff 0 0 x ∧ 0 < testProblemCoeff 1 1 x ∧
      (testProblemCoeff 0 1 x + testProblemCoeff 1 0 x) ^ 2 <
        4 * testProblemCoeff 0 0 x * testProblemCoeff 1 1 x :=
  testProblem_ellipticity x

private lemma testProblemCoeff_coercive (x : Vec2) (g1 g2 : ℝ) :
    (1 / 10 : ℝ) * (g1 ^ 2 + g2 ^ 2) ≤
      testProblemCoeff 0 0 x * g1 ^ 2 +
        (testProblemCoeff 0 1 x + testProblemCoeff 1 0 x) * g1 * g2 +
        testProblemCoeff 1 1 x * g2 ^ 2 := by
  dsimp only [testProblemCoeff, diffCoeff11, diffCoeff12, diffCoeff21, diffCoeff22]
  split_ifs
  · nlinarith [sq_nonneg (2 * g1 - g2)]
  · nlinarith [sq_nonneg (g1 + 2 * g2)]

/-- Discontinuous `2 × 2` cross-diffusion `P₁` Galerkin finite-element operator on `(0, 1)²`
over `PiLp 2 (fun _ : Fin 2 ↦ ConformingScalarFE (isConformingMesh_uniformTriMesh m hm) 1)`. -/
def modelDiffusionOp (m : ℕ) (hm : 0 < m) :
    PiLp 2 (fun _ : Fin 2 ↦ ConformingScalarFE (isConformingMesh_uniformTriMesh m hm) 1) →L[ℝ]
      PiLp 2 (fun _ : Fin 2 ↦ ConformingScalarFE (isConformingMesh_uniformTriMesh m hm) 1) :=
  crossDiffusionBlockOp (isConformingMesh_uniformTriMesh m hm) 1 testProblemCoeff
    testProblemCoeff_aestronglyMeasurable (fun α β x _ ↦ testProblemCoeff_bdd α β x)

/-- Discontinuous `2 × 2` cross-diffusion `P₁` Galerkin finite-element operator on the zero-mean
subspace `PiLp 2 (fun _ : Fin 2 ↦ zeroMeanScalarSubmodule (isConformingMesh_uniformTriMesh m hm) 1)`
over `(0, 1)²`. -/
def modelDiffusionZeroMeanOp (m : ℕ) (hm : 0 < m) :
    PiLp 2 (fun _ : Fin 2 ↦ zeroMeanScalarSubmodule (isConformingMesh_uniformTriMesh m hm) 1) →L[ℝ]
      PiLp 2 (fun _ : Fin 2 ↦
        zeroMeanScalarSubmodule (isConformingMesh_uniformTriMesh m hm) 1) :=
  crossDiffusionZeroMeanBlockOp (isConformingMesh_uniformTriMesh m hm) 1 testProblemCoeff
    testProblemCoeff_aestronglyMeasurable (fun α β x _ ↦ testProblemCoeff_bdd α β x)

/-- Symmetry and positive semidefiniteness (`0 ≤ modelDiffusionOp m hm`) on the full `P₁`
Neumann finite-element space over `(0, 1)²`. -/
theorem modelDiffusionOp_nonneg (m : ℕ) (hm : 0 < m) : 0 ≤ modelDiffusionOp m hm :=
  crossDiffusionBlockOp_nonneg (isConformingMesh_uniformTriMesh m hm) 1 testProblemCoeff
    testProblemCoeff_aestronglyMeasurable (fun α β x _ ↦ testProblemCoeff_bdd α β x)
    (fun x _ ↦ testProblemCoeff_symm x) (fun x _ ↦ testProblemCoeff_ell x)

/-- Automatic `γ = 2` diagonal domination (`modelDiffusionOp ≤ 2 • diagBlockOp modelDiffusionOp`)
for the discontinuous `2 × 2` cross-diffusion `P₁` operator on `(0, 1)²`. -/
theorem modelDiffusionOp_gamma_two (m : ℕ) (hm : 0 < m) :
    FormLe (modelDiffusionOp m hm) ((2 : ℝ) • diagBlockOp (modelDiffusionOp m hm)) :=
  crossDiffusionBlockOp_gamma_two (isConformingMesh_uniformTriMesh m hm) 1 testProblemCoeff
    testProblemCoeff_aestronglyMeasurable (fun α β x _ ↦ testProblemCoeff_bdd α β x)
    (fun x _ ↦ testProblemCoeff_symm x) (fun x _ ↦ testProblemCoeff_ell x)

/-- Strict positive definiteness (`IsPosDefOp (modelDiffusionZeroMeanOp m hm)`) on the zero-mean
`P₁` finite-element space over `(0, 1)²`. -/
theorem modelDiffusionZeroMeanOp_isPosDefOp (m : ℕ) (hm : 0 < m) :
    IsPosDefOp (modelDiffusionZeroMeanOp m hm) :=
  crossDiffusionZeroMeanBlockOp_isPosDefOp (isConformingMesh_uniformTriMesh m hm) 1 testProblemCoeff
    testProblemCoeff_aestronglyMeasurable (fun α β x _ ↦ testProblemCoeff_bdd α β x)
    isPreconnected_unitSquareOpen (fun x _ ↦ testProblemCoeff_symm x) (by norm_num)
    (fun x _ g1 g2 ↦ testProblemCoeff_coercive x g1 g2)

/-- Automatic `γ = 2` diagonal domination on the zero-mean `P₁` finite-element space over
`(0, 1)²`. -/
theorem modelDiffusionZeroMeanOp_gamma_two (m : ℕ) (hm : 0 < m) :
    FormLe (modelDiffusionZeroMeanOp m hm)
      ((2 : ℝ) • diagBlockOp (modelDiffusionZeroMeanOp m hm)) :=
  crossDiffusionZeroMeanBlockOp_gamma_two (isConformingMesh_uniformTriMesh m hm) 1 testProblemCoeff
    testProblemCoeff_aestronglyMeasurable (fun α β x _ ↦ testProblemCoeff_bdd α β x)
    (fun x _ ↦ testProblemCoeff_symm x) (fun x _ ↦ testProblemCoeff_ell x)

/-- Nontriviality / non-vacuity witness for `modelDiffusionZeroMeanOp m hm`:
the zero-mean linear pressure mode `x₁ - 1 / 2` in the first component gives a nonzero element
`u` with strictly positive energy `0 < ⟪modelDiffusionZeroMeanOp m hm u, u⟫_ℝ`. -/
theorem modelDiffusionZeroMeanOp_nontrivial (m : ℕ) (hm : 0 < m) :
    ∃ u : PiLp 2 (fun _ : Fin 2 ↦
        zeroMeanScalarSubmodule (isConformingMesh_uniformTriMesh m hm) 1),
      u ≠ 0 ∧ 0 < ⟪modelDiffusionZeroMeanOp m hm u, u⟫_ℝ := by
  let q : zeroMeanScalarSubmodule (isConformingMesh_uniformTriMesh m hm) 1 :=
    ⟨unitSquareZeroMeanLinearPressure m hm 1 le_rfl,
      unitSquareZeroMeanLinearPressure_mem_zeroMean m hm 1 le_rfl⟩
  let u : PiLp 2 (fun _ : Fin 2 ↦
      zeroMeanScalarSubmodule (isConformingMesh_uniformTriMesh m hm) 1) :=
    WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then q else 0)
  have hq_ne : q ≠ 0 := fun h ↦
    unitSquareZeroMeanLinearPressure_ne_zero m hm 1 le_rfl (congrArg Subtype.val h)
  have hu_ne : u ≠ 0 := fun h ↦
    hq_ne (by simpa [u] using congrArg (fun z : PiLp 2 _ ↦ z 0) h)
  exact ⟨u, hu_ne, (modelDiffusionZeroMeanOp_isPosDefOp m hm).inner_pos hu_ne⟩

end FiniteElementDiffusion

end Papers.arxiv_2408_13553
