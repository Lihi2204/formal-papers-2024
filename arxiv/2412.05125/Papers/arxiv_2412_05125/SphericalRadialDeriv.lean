module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rene Henrion, Georg Stadler, Florian
   Wechsung, "Optimal control under uncertainty with joint chance state constraints:
   almost-everywhere bounds, variance reduction, and application to (bi-)linear elliptic PDEs",
   arXiv:2412.05125, https://arxiv.org/abs/2412.05125. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Probability.Distributions.Chi.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Geometry.Sphere.CapMeasure
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

/-!
# Spherical-Radial Probability Derivatives and Rank-2 Constraint Qualification

This module formalizes the differentiability theory, gradient formulas, and Rank-2 Constraint
Qualification (R2CQ) for the spherical-radial decomposition (SRD) approximation of joint chance
constraints from Henrion, Stadler, and Wechsung (`arXiv:2412.05125`, Section 3.3).

## Main declarations

- `affineConstraint`, `jointMaxConstraint`, `radialRadius`, `chiCDFExt`, `chiPDFExt`, `srdApprox`,
  `radialDerivTerm`, `SatisfiesSampleCQ`, `SatisfiesR2CQ` (in `Papers.arxiv_2412_05125`).
- `contDiffAt_chiCDFExt_radialRadius_single`, `hasFDerivAt_chiCDFExt_radialRadius_single`,
  `derivFormula_hasFDerivAt`, `derivFormula_contDiffAt`, `derivFormula_contDiffAt_of_jointAffine`,
  `exists_not_contDiffAt_srdApprox_of_affineInZ`.
- `uniformSphereMeasure_cq_single_eq_one`, `pi_uniformSphereMeasure_satisfiesSampleCQ_eq_one`,
  `ae_pi_uniformSphereMeasure_hasFDerivAt_srdApprox`.

## Source correspondence

- `chance-notes.tex`, Section 3.3 (`gmaxdef`–`rhomax`,
  `derivformula`, `cq`, `gradform`, `single`, `single2`, `r2cq`).
- `derivFormula_contDiffAt_of_jointAffine` establishes $C^1$ regularity for jointly continuous
  affine constraints, `derivFormula_hasFDerivAt` generalizes Fréchet differentiability to
  $C^1$-in-$u$, affine-in-$z$ constraints, and `exists_not_contDiffAt_srdApprox_of_affineInZ`
  shows sharpness of the joint-affinity hypothesis for $C^1$ regularity.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2412_05125

/-! ### Affine Constraints, Joint Maximum, and Radial Feasibility Radius -/

section Definitions

variable {U : Type*} {n p N : ℕ}

/-- An affine-in-$z$ constraint function $g(u, z) = a(u) + \langle b(u), z\rangle$. -/
def affineConstraint (a : U → ℝ) (b : U → EuclideanSpace ℝ (Fin n)) (u : U)
    (z : EuclideanSpace ℝ (Fin n)) : ℝ := a u + ⟪b u, z⟫_ℝ

/-- Defining formula for `affineConstraint`. -/
theorem affineConstraint_def (a : U → ℝ) (b : U → EuclideanSpace ℝ (Fin n)) (u : U)
    (z : EuclideanSpace ℝ (Fin n)) : affineConstraint a b u z = a u + ⟪b u, z⟫_ℝ := rfl

/-- Ray evaluation of an affine-in-$z$ constraint. -/
@[simp] theorem affineConstraint_add_smul (a : U → ℝ) (b : U → EuclideanSpace ℝ (Fin n)) (u : U)
    (m w : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    affineConstraint a b u (m + r • w) = affineConstraint a b u m + r * ⟪b u, w⟫_ℝ := by
  simp only [affineConstraint, inner_add_right, inner_smul_right]; ring

/-- The spatial gradient of `z ↦ a u + ⟪b u, z⟫` is `b u`. -/
theorem hasGradientAt_affineConstraint (a : U → ℝ) (b : U → EuclideanSpace ℝ (Fin n)) (u : U)
    (z : EuclideanSpace ℝ (Fin n)) : HasGradientAt (affineConstraint a b u) (b u) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let dual := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (b u)
  have h := (hasFDerivAt_const (a u) z).add dual.hasFDerivAt
  rw [zero_add] at h
  exact h

/-- Explicit spatial gradient `gradient (affineConstraint a b u) z = b u`. -/
@[simp] theorem gradient_affineConstraint (a : U → ℝ) (b : U → EuclideanSpace ℝ (Fin n)) (u : U)
    (z : EuclideanSpace ℝ (Fin n)) : gradient (affineConstraint a b u) z = b u :=
  (hasGradientAt_affineConstraint a b u z).gradient

/-- Fréchet differentiability of `affineConstraint` in the control variable `u`. -/
theorem hasFDerivAt_affineConstraint_left [NormedAddCommGroup U] [NormedSpace ℝ U]
    {a : U → ℝ} {b : U → EuclideanSpace ℝ (Fin n)} {u : U}
    (ha : DifferentiableAt ℝ a u) (hb : DifferentiableAt ℝ b u) (z : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun u' ↦ affineConstraint a b u' z) (fderiv ℝ a u +
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) z).comp (fderiv ℝ b u)) u :=
  ha.hasFDerivAt.add (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) z).hasFDerivAt.comp
    u hb.hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [real_inner_comm]))

/-- Explicit control-variable Fréchet derivative of `affineConstraint`. -/
theorem fderiv_affineConstraint_left [NormedAddCommGroup U] [NormedSpace ℝ U]
    {a : U → ℝ} {b : U → EuclideanSpace ℝ (Fin n)} {u : U}
    (ha : DifferentiableAt ℝ a u) (hb : DifferentiableAt ℝ b u) (z : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun u' ↦ affineConstraint a b u' z) u = fderiv ℝ a u +
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) z).comp (fderiv ℝ b u) :=
  (hasFDerivAt_affineConstraint_left ha hb z).fderiv

/-- Joint constraint maximum $g(u, z) = \max_{j \in \mathrm{Fin}\, p} g_j(u, z)$. -/
def jointMaxConstraint [NeZero p] (g : Fin p → U → EuclideanSpace ℝ (Fin n) → ℝ)
    (u : U) (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j ↦ g j u z

/-- Defining formula for `jointMaxConstraint`. -/
theorem jointMaxConstraint_def [NeZero p] (g : Fin p → U → EuclideanSpace ℝ (Fin n) → ℝ)
    (u : U) (z : EuclideanSpace ℝ (Fin n)) :
    jointMaxConstraint g u z = Finset.univ.sup' Finset.univ_nonempty fun j ↦ g j u z := rfl

/-- Each component constraint is bounded above by `jointMaxConstraint`. -/
theorem le_jointMaxConstraint [NeZero p] (g : Fin p → U → EuclideanSpace ℝ (Fin n) → ℝ)
    (u : U) (z : EuclideanSpace ℝ (Fin n)) (j : Fin p) : g j u z ≤ jointMaxConstraint g u z :=
  Finset.le_sup' (fun k ↦ g k u z) (Finset.mem_univ j)

/-- Upper bound equivalence for `jointMaxConstraint`. -/
@[simp, grind =] theorem jointMaxConstraint_le_iff [NeZero p]
    (g : Fin p → U → EuclideanSpace ℝ (Fin n) → ℝ) (u : U) (z : EuclideanSpace ℝ (Fin n))
    (c : ℝ) : jointMaxConstraint g u z ≤ c ↔ ∀ j : Fin p, g j u z ≤ c := by
  simp only [jointMaxConstraint, Finset.sup'_le_iff, Finset.mem_univ, forall_true_left]

/-- Strict upper bound equivalence for `jointMaxConstraint`. -/
@[simp, grind =] theorem jointMaxConstraint_lt_iff [NeZero p]
    (g : Fin p → U → EuclideanSpace ℝ (Fin n) → ℝ) (u : U) (z : EuclideanSpace ℝ (Fin n))
    (c : ℝ) : jointMaxConstraint g u z < c ↔ ∀ j : Fin p, g j u z < c := by
  simp only [jointMaxConstraint, Finset.sup'_lt_iff, Finset.mem_univ, forall_true_left]

/-- Radial feasibility limit $\rho(u, v) = \sup\{r \ge 0 : g(u, m + r L v) \le 0\}$. -/
def radialRadius (g : U → EuclideanSpace ℝ (Fin n) → ℝ) (m : EuclideanSpace ℝ (Fin n))
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (u : U) (v : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ⨆ (r : ℝ≥0) (_ : g u (m + (r : ℝ) • L v) ≤ 0), (r : ℝ≥0∞)

/-- Defining formula for `radialRadius`. -/
theorem radialRadius_def (g : U → EuclideanSpace ℝ (Fin n) → ℝ) (m : EuclideanSpace ℝ (Fin n))
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (u : U) (v : EuclideanSpace ℝ (Fin n)) :
    radialRadius g m L u v = ⨆ (r : ℝ≥0) (_ : g u (m + (r : ℝ) • L v) ≤ 0), (r : ℝ≥0∞) := rfl

/-- Under strict Slater at `m`, nonpositive directional slope gives `radialRadius = ⊤`. -/
theorem radialRadius_affine_eq_top {a : U → ℝ} {b : U → EuclideanSpace ℝ (Fin n)}
    {m : EuclideanSpace ℝ (Fin n)} {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {u : U} {v : EuclideanSpace ℝ (Fin n)}
    (hm : affineConstraint a b u m < 0) (hv : ⟪b u, L v⟫_ℝ ≤ 0) :
    radialRadius (affineConstraint a b) m L u v = ⊤ := by
  rw [radialRadius, iSup_eq_top]
  intro c hc
  let r₀ : ℝ≥0 := c.toNNReal + 1
  have hr₀ : affineConstraint a b u (m + (r₀ : ℝ) • L v) ≤ 0 := by
    rw [affineConstraint_add_smul]
    linarith [mul_nonpos_of_nonneg_of_nonpos r₀.coe_nonneg hv]
  have hlt : c < (r₀ : ℝ≥0∞) := by
    have hcoe : (c.toNNReal : ℝ≥0∞) = c := ENNReal.coe_toNNReal hc.ne
    rw [← hcoe]
    exact_mod_cast lt_add_one c.toNNReal
  have hle : (r₀ : ℝ≥0∞) ≤
      ⨆ (_ : affineConstraint a b u (m + (r₀ : ℝ) • L v) ≤ 0), (r₀ : ℝ≥0∞) :=
    le_iSup (fun _ : affineConstraint a b u (m + (r₀ : ℝ) • L v) ≤ 0 ↦ (r₀ : ℝ≥0∞)) hr₀
  exact ⟨r₀, lt_of_lt_of_le hlt hle⟩

/-- Under strict Slater at `m`, positive directional slope gives
`radialRadius = ENNReal.ofReal (-g(u, m) / ⟪b u, L v⟫)`. -/
theorem radialRadius_affine_eq_ofReal {a : U → ℝ} {b : U → EuclideanSpace ℝ (Fin n)}
    {m : EuclideanSpace ℝ (Fin n)} {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {u : U} {v : EuclideanSpace ℝ (Fin n)}
    (hm : affineConstraint a b u m < 0) (hv : 0 < ⟪b u, L v⟫_ℝ) :
    radialRadius (affineConstraint a b) m L u v =
      ENNReal.ofReal ((-affineConstraint a b u m) / ⟪b u, L v⟫_ℝ) := by
  set R : ℝ := (-affineConstraint a b u m) / ⟪b u, L v⟫_ℝ
  have hR : 0 < R := div_pos (neg_pos.mpr hm) hv
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun r hr ↦ ENNReal.ofReal_coe_nnreal.symm.le.trans
      (ENNReal.ofReal_le_ofReal ((le_div_iff₀ hv).mpr ?_))
    rw [affineConstraint_add_smul] at hr
    linarith
  · let r₀ : ℝ≥0 := ⟨R, hR.le⟩
    have hr₀ : affineConstraint a b u (m + (r₀ : ℝ) • L v) ≤ 0 := by
      rw [affineConstraint_add_smul]
      change affineConstraint a b u m + R * ⟪b u, L v⟫_ℝ ≤ 0
      have hmul : R * ⟪b u, L v⟫_ℝ = -affineConstraint a b u m := by
        dsimp [R]
        exact div_mul_cancel₀ _ hv.ne'
      linarith
    have h1 : (r₀ : ℝ≥0∞) ≤
        ⨆ (_ : affineConstraint a b u (m + (r₀ : ℝ) • L v) ≤ 0), (r₀ : ℝ≥0∞) :=
      le_iSup (fun _ : affineConstraint a b u (m + (r₀ : ℝ) • L v) ≤ 0 ↦ (r₀ : ℝ≥0∞)) hr₀
    have h2 : (⨆ (_ : affineConstraint a b u (m + (r₀ : ℝ) • L v) ≤ 0), (r₀ : ℝ≥0∞)) ≤
        radialRadius (affineConstraint a b) m L u v :=
      le_iSup (fun r : ℝ≥0 ↦ ⨆ (_ : affineConstraint a b u (m + (r : ℝ) • L v) ≤ 0),
        (r : ℝ≥0∞)) r₀
    exact (ENNReal.ofReal_eq_coe_nnreal hR.le).le.trans (h1.trans h2)

/-- Feasibility along ray `v` is equivalent to `r ≤ radialRadius`. -/
theorem affineConstraint_ray_le_zero_iff {a : U → ℝ} {b : U → EuclideanSpace ℝ (Fin n)}
    {m : EuclideanSpace ℝ (Fin n)} {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {u : U} {v : EuclideanSpace ℝ (Fin n)} (hm : affineConstraint a b u m < 0) (r : ℝ≥0) :
    affineConstraint a b u (m + (r : ℝ) • L v) ≤ 0 ↔
      (r : ℝ≥0∞) ≤ radialRadius (affineConstraint a b) m L u v := by
  by_cases hv : 0 < ⟪b u, L v⟫_ℝ
  · rw [radialRadius_affine_eq_ofReal hm hv, affineConstraint_add_smul, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_le_ofReal_iff (div_pos (neg_pos.mpr hm) hv).le, le_div_iff₀ hv]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · rw [radialRadius_affine_eq_top hm (not_lt.mp hv), affineConstraint_add_smul]
    simp only [le_top, iff_true]
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos r.coe_nonneg
      (not_lt.mp hv))).trans hm.le

/-- Finiteness of `radialRadius` is equivalent to `0 < ⟪b u, L v⟫` under Slater. -/
theorem radialRadius_affine_lt_top_iff {a : U → ℝ} {b : U → EuclideanSpace ℝ (Fin n)}
    {m : EuclideanSpace ℝ (Fin n)} {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {u : U} {v : EuclideanSpace ℝ (Fin n)} (hm : affineConstraint a b u m < 0) :
    radialRadius (affineConstraint a b) m L u v < ⊤ ↔ 0 < ⟪b u, L v⟫_ℝ := by
  by_cases hv : 0 < ⟪b u, L v⟫_ℝ
  · simp [radialRadius_affine_eq_ofReal, hm, hv]
  · simp [radialRadius_affine_eq_top hm (not_lt.mp hv), hv]

/-- Real value of `radialRadius` when the directional slope is positive. -/
theorem toReal_radialRadius_affine {a : U → ℝ} {b : U → EuclideanSpace ℝ (Fin n)}
    {m : EuclideanSpace ℝ (Fin n)} {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {u : U} {v : EuclideanSpace ℝ (Fin n)} (hm : affineConstraint a b u m < 0)
    (hv : 0 < ⟪b u, L v⟫_ℝ) : (radialRadius (affineConstraint a b) m L u v).toReal =
      (-affineConstraint a b u m) / ⟪b u, L v⟫_ℝ := by
  rw [radialRadius_affine_eq_ofReal hm hv, ENNReal.toReal_ofReal (div_pos (neg_pos.mpr hm) hv).le]

/-- Under componentwise strict Slater at `m`, `radialRadius` of `jointMaxConstraint` is the
minimum of the component radial radii. -/
theorem radialRadius_jointMax_affine [NeZero p]
    {a : Fin p → U → ℝ} {b : Fin p → U → EuclideanSpace ℝ (Fin n)} {m : EuclideanSpace ℝ (Fin n)}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} {u : U}
    (hm : ∀ j : Fin p, affineConstraint (a j) (b j) u m < 0) (v : EuclideanSpace ℝ (Fin n)) :
    radialRadius (jointMaxConstraint fun j ↦ affineConstraint (a j) (b j)) m L u v =
      Finset.univ.inf' Finset.univ_nonempty
        fun j ↦ radialRadius (affineConstraint (a j) (b j)) m L u v := by
  set rhoInf := Finset.univ.inf' Finset.univ_nonempty
    fun j ↦ radialRadius (affineConstraint (a j) (b j)) m L u v
  refine le_antisymm (iSup₂_le fun r hr ↦ Finset.le_inf' _ _ fun j _ ↦
    (affineConstraint_ray_le_zero_iff (hm j) r).mp ((jointMaxConstraint_le_iff _ _ _ _).mp hr j)) ?_
  by_cases htop : rhoInf = ⊤
  · rw [htop, top_le_iff, radialRadius, iSup_eq_top]
    intro c hc
    let r₁ : ℝ≥0 := c.toNNReal + 1
    have hr₁ : jointMaxConstraint (fun j ↦ affineConstraint (a j) (b j)) u
        (m + (r₁ : ℝ) • L v) ≤ 0 := (jointMaxConstraint_le_iff _ _ _ _).mpr fun j ↦
      (affineConstraint_ray_le_zero_iff (hm j) r₁).mpr (by
        have hj_top : radialRadius (affineConstraint (a j) (b j)) m L u v = ⊤ :=
          top_le_iff.mp (htop ▸ Finset.inf'_le
            (fun k ↦ radialRadius (affineConstraint (a k) (b k)) m L u v) (Finset.mem_univ j))
        rw [hj_top]; exact le_top)
    have hlt : c < (r₁ : ℝ≥0∞) := by
      have hcoe : (c.toNNReal : ℝ≥0∞) = c := ENNReal.coe_toNNReal hc.ne
      rw [← hcoe]
      exact_mod_cast lt_add_one c.toNNReal
    have hle : (r₁ : ℝ≥0∞) ≤
        ⨆ (_ : jointMaxConstraint (fun j ↦ affineConstraint (a j) (b j)) u
          (m + (r₁ : ℝ) • L v) ≤ 0), (r₁ : ℝ≥0∞) :=
      le_iSup (fun _ : jointMaxConstraint (fun j ↦ affineConstraint (a j) (b j)) u
        (m + (r₁ : ℝ) • L v) ≤ 0 ↦ (r₁ : ℝ≥0∞)) hr₁
    exact ⟨r₁, lt_of_lt_of_le hlt hle⟩
  · let r₀ : ℝ≥0 := rhoInf.toNNReal
    have hr₀ : (r₀ : ℝ≥0∞) = rhoInf := ENNReal.coe_toNNReal htop
    have hle₀ : jointMaxConstraint (fun j ↦ affineConstraint (a j) (b j)) u
        (m + (r₀ : ℝ) • L v) ≤ 0 := (jointMaxConstraint_le_iff _ _ _ _).mpr fun j ↦
      (affineConstraint_ray_le_zero_iff (hm j) r₀).mpr
        (hr₀ ▸ Finset.inf'_le _ (Finset.mem_univ j))
    have h1 : (r₀ : ℝ≥0∞) ≤
        ⨆ (_ : jointMaxConstraint (fun j ↦ affineConstraint (a j) (b j)) u
          (m + (r₀ : ℝ) • L v) ≤ 0), (r₀ : ℝ≥0∞) :=
      le_iSup (fun _ : jointMaxConstraint (fun j ↦ affineConstraint (a j) (b j)) u
        (m + (r₀ : ℝ) • L v) ≤ 0 ↦ (r₀ : ℝ≥0∞)) hle₀
    have h2 : (⨆ (_ : jointMaxConstraint (fun j ↦ affineConstraint (a j) (b j)) u
        (m + (r₀ : ℝ) • L v) ≤ 0), (r₀ : ℝ≥0∞)) ≤
        radialRadius (jointMaxConstraint fun j ↦ affineConstraint (a j) (b j)) m L u v :=
      le_iSup (fun r : ℝ≥0 ↦ ⨆ (_ : jointMaxConstraint
        (fun j ↦ affineConstraint (a j) (b j)) u (m + (r : ℝ) • L v) ≤ 0), (r : ℝ≥0∞)) r₀
    exact hr₀ ▸ (h1.trans h2)

/-! ### Extended Chi Distribution, SRD Estimator, and Constraint Qualifications -/

/-- Extended chi CDF $F_\chi : \mathbb{R}_{\ge 0}^\infty \to [0, 1]$ with $F_\chi(\infty) = 1$. -/
def chiCDFExt (n : ℕ) (r : ℝ≥0∞) : ℝ :=
  if r = ⊤ then 1 else cdf (TauCeti.Probability.chiMeasure n 1) r.toReal

/-- Defining formula for `chiCDFExt`. -/
theorem chiCDFExt_def (n : ℕ) (r : ℝ≥0∞) : chiCDFExt n r =
    if r = ⊤ then 1 else cdf (TauCeti.Probability.chiMeasure n 1) r.toReal := rfl

/-- At infinite radius, `chiCDFExt n ⊤ = 1`. -/
@[simp] theorem chiCDFExt_top (n : ℕ) : chiCDFExt n ⊤ = 1 := ite_eq_left rfl

/-- At finite radius, `chiCDFExt` equals the chi cumulative distribution function. -/
theorem chiCDFExt_of_ne_top (n : ℕ) {r : ℝ≥0∞} (hr : r ≠ ⊤) :
    chiCDFExt n r = cdf (TauCeti.Probability.chiMeasure n 1) r.toReal := ite_eq_right hr

/-- Closed-form regularized incomplete gamma expression for `chiCDFExt` at finite radius. -/
theorem chiCDFExt_eq_regularizedGamma [NeZero n] {r : ℝ≥0∞} (hr : r ≠ ⊤) :
    chiCDFExt n r = TauCeti.regularizedGamma ((n : ℝ) / 2) (r.toReal ^ 2 / 2) := by
  rw [chiCDFExt_of_ne_top n hr,
    TauCeti.Probability.cdf_chiMeasure_eq (Nat.cast_pos.2 (NeZero.pos n)) one_pos r.toReal,
    ite_eq_right (not_lt.mpr ENNReal.toReal_nonneg), div_one]

/-- Closed-form regularized incomplete gamma expression for `chiCDFExt` at a nonnegative real. -/
@[simp] theorem chiCDFExt_ofReal [NeZero n] {r : ℝ} (hr : 0 ≤ r) :
    chiCDFExt n (ENNReal.ofReal r) = TauCeti.regularizedGamma ((n : ℝ) / 2) (r ^ 2 / 2) := by
  rw [chiCDFExt_eq_regularizedGamma ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr]

/-- Extended chi density $f_\chi : \mathbb{R}_{\ge 0}^\infty \to [0, \infty)$ with
$f_\chi(\infty) = 0$. -/
def chiPDFExt (n : ℕ) (r : ℝ≥0∞) : ℝ :=
  if r = ⊤ then 0 else TauCeti.Probability.chiPDFReal n 1 r.toReal

/-- Defining formula for `chiPDFExt`. -/
theorem chiPDFExt_def (n : ℕ) (r : ℝ≥0∞) : chiPDFExt n r =
    if r = ⊤ then 0 else TauCeti.Probability.chiPDFReal n 1 r.toReal := rfl

/-- At infinite radius, `chiPDFExt n ⊤ = 0`. -/
@[simp] theorem chiPDFExt_top (n : ℕ) : chiPDFExt n ⊤ = 0 := ite_eq_left rfl

/-- At finite radius, `chiPDFExt` equals `chiPDFReal`. -/
theorem chiPDFExt_of_ne_top (n : ℕ) {r : ℝ≥0∞} (hr : r ≠ ⊤) :
    chiPDFExt n r = TauCeti.Probability.chiPDFReal n 1 r.toReal := ite_eq_right hr

/-- `chiCDFExt n` is bounded above by `1`. -/
theorem chiCDFExt_le_one [NeZero n] (r : ℝ≥0∞) : chiCDFExt n r ≤ 1 := by
  by_cases hr : r = ⊤ <;> [simp [hr];
    (rw [chiCDFExt_eq_regularizedGamma hr]; exact TauCeti.regularizedGamma_le_one _ _)]

/-- `chiCDFExt n` is nonnegative. -/
theorem chiCDFExt_nonneg [NeZero n] (r : ℝ≥0∞) : 0 ≤ chiCDFExt n r := by
  by_cases hr : r = ⊤ <;> [simp [hr];
    (rw [chiCDFExt_eq_regularizedGamma hr]; exact TauCeti.regularizedGamma_nonneg _ _)]

/-- `chiCDFExt n` is monotone on `ℝ≥0∞`. -/
theorem chiCDFExt_monotone [NeZero n] : Monotone (chiCDFExt n) := fun r₁ r₂ hle ↦ by
  by_cases hr₂ : r₂ = ⊤
  · rw [hr₂, chiCDFExt_top]; exact chiCDFExt_le_one r₁
  · have hr₁ : r₁ ≠ ⊤ := fun h ↦ hr₂ (top_le_iff.mp (h ▸ hle))
    rw [chiCDFExt_eq_regularizedGamma hr₁, chiCDFExt_eq_regularizedGamma hr₂]
    refine TauCeti.regularizedGamma_monotone _ ?_
    have htr := ENNReal.toReal_mono hr₂ hle; have hnn : 0 ≤ r₁.toReal := ENNReal.toReal_nonneg
    nlinarith

/-- Commutation of `chiCDFExt n` with finite nonempty infima. -/
theorem chiCDFExt_inf' [NeZero n] {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ≥0∞) :
    chiCDFExt n (s.inf' hs f) = s.inf' hs (fun j ↦ chiCDFExt n (f j)) :=
  map_finset_inf' (OrderHom.mk (chiCDFExt n) (chiCDFExt_monotone (n := n))) hs f

/-- Spherical-radial probability approximation $\tilde\varphi(u) = N^{-1} \sum_{i=1}^N
F_\chi(\rho(u, v_i))$. -/
def srdApprox (n : ℕ) (g : U → EuclideanSpace ℝ (Fin n) → ℝ)
    (m : EuclideanSpace ℝ (Fin n)) (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (v : Fin N → EuclideanSpace ℝ (Fin n)) (u : U) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, chiCDFExt n (radialRadius g m L u (v i))

/-- Defining formula for `srdApprox`. -/
theorem srdApprox_def (n : ℕ) (g : U → EuclideanSpace ℝ (Fin n) → ℝ)
    (m : EuclideanSpace ℝ (Fin n)) (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (v : Fin N → EuclideanSpace ℝ (Fin n)) (u : U) : srdApprox n g m L v u =
    (N : ℝ)⁻¹ * ∑ i : Fin N, chiCDFExt n (radialRadius g m L u (v i)) := rfl

/-- Ray-wise derivative contribution returning `0` when $\rho(u, v) = \infty$. -/
def radialDerivTerm [NormedAddCommGroup U] [NormedSpace ℝ U]
    (n : ℕ) (g : U → EuclideanSpace ℝ (Fin n) → ℝ)
    (m : EuclideanSpace ℝ (Fin n)) (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (u : U) (v : EuclideanSpace ℝ (Fin n)) : U →L[ℝ] ℝ :=
  let r := radialRadius g m L u v; let z := m + r.toReal • L v
  (-(chiPDFExt n r / ⟪gradient (g u) z, L v⟫_ℝ)) • fderiv ℝ (fun u' ↦ g u' z) u

/-- Defining formula for `radialDerivTerm`. -/
theorem radialDerivTerm_def [NormedAddCommGroup U] [NormedSpace ℝ U]
    (n : ℕ) (g : U → EuclideanSpace ℝ (Fin n) → ℝ)
    (m : EuclideanSpace ℝ (Fin n)) (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (u : U) (v : EuclideanSpace ℝ (Fin n)) : radialDerivTerm n g m L u v =
      (-(chiPDFExt n (radialRadius g m L u v) /
        ⟪gradient (g u) (m + (radialRadius g m L u v).toReal • L v), L v⟫_ℝ)) •
        fderiv ℝ (fun u' ↦ g u' (m + (radialRadius g m L u v).toReal • L v)) u := rfl

/-- `radialDerivTerm` vanishes whenever the radial limit is infinite. -/
@[simp] theorem radialDerivTerm_eq_zero_of_eq_top [NormedAddCommGroup U] [NormedSpace ℝ U]
    {n : ℕ} {g : U → EuclideanSpace ℝ (Fin n) → ℝ}
    {m : EuclideanSpace ℝ (Fin n)} {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {u : U} {v : EuclideanSpace ℝ (Fin n)} (hr : radialRadius g m L u v = ⊤) :
    radialDerivTerm n g m L u v = 0 := by simp [radialDerivTerm, hr]

/-- Unique-active-constraint qualification on $\{v_i\}_{i=1}^N$: for every $i$ with
$\rho(u, v_i) < \infty$, a unique $j$ achieves $\rho(u, v_i) = \rho_j(u, v_i)$. -/
def SatisfiesSampleCQ [NeZero p] (g : Fin p → U → EuclideanSpace ℝ (Fin n) → ℝ)
    (m : EuclideanSpace ℝ (Fin n)) (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (u : U) (v : Fin N → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ i : Fin N, radialRadius (jointMaxConstraint g) m L u (v i) < ⊤ →
    (Finset.univ.filter fun j : Fin p ↦
      radialRadius (jointMaxConstraint g) m L u (v i) = radialRadius (g j) m L u (v i)).card = 1

/-- Defining characterization of `SatisfiesSampleCQ`. -/
@[simp, grind =] theorem satisfiesSampleCQ_iff [NeZero p]
    (g : Fin p → U → EuclideanSpace ℝ (Fin n) → ℝ)
    (m : EuclideanSpace ℝ (Fin n)) (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (u : U) (v : Fin N → EuclideanSpace ℝ (Fin n)) : SatisfiesSampleCQ g m L u v ↔
      ∀ i : Fin N, radialRadius (jointMaxConstraint g) m L u (v i) < ⊤ →
        (Finset.univ.filter fun j : Fin p ↦ radialRadius (jointMaxConstraint g) m L u (v i) =
          radialRadius (g j) m L u (v i)).card = 1 := Iff.rfl

/-- Rank-2 Constraint Qualification at $u$: whenever $0 = g(u, z) = g_i(u, z) = g_j(u, z)$ for
$i \neq j$, the spatial gradients $\nabla_z g_i(u, z)$ and $\nabla_z g_j(u, z)$ have rank $2$. -/
def SatisfiesR2CQ [NeZero p] (g : Fin p → U → EuclideanSpace ℝ (Fin n) → ℝ) (u : U) : Prop :=
  ∀ z : EuclideanSpace ℝ (Fin n), ∀ i j : Fin p, i ≠ j →
    0 = jointMaxConstraint g u z → jointMaxConstraint g u z = g i u z → g i u z = g j u z →
    Module.finrank ℝ (Submodule.span ℝ ({gradient (g i u) z, gradient (g j u) z} :
      Set (EuclideanSpace ℝ (Fin n)))) = 2

/-- Defining characterization of `SatisfiesR2CQ`. -/
@[simp, grind =] theorem satisfiesR2CQ_iff [NeZero p]
    (g : Fin p → U → EuclideanSpace ℝ (Fin n) → ℝ) (u : U) : SatisfiesR2CQ g u ↔
      ∀ z : EuclideanSpace ℝ (Fin n), ∀ i j : Fin p, i ≠ j →
        0 = jointMaxConstraint g u z → jointMaxConstraint g u z = g i u z → g i u z = g j u z →
        Module.finrank ℝ (Submodule.span ℝ ({gradient (g i u) z, gradient (g j u) z} :
          Set (EuclideanSpace ℝ (Fin n)))) = 2 := Iff.rfl

end Definitions

/-! ### Gamma Tail Decay and Single-Constraint Smoothness -/

section SingleBranch

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {n : ℕ}

/-- Derivative of $t \mapsto P(n/2, t^2/2)$ on $(0, \infty)$ equals `chiPDFReal n 1 t`. -/
theorem hasDerivAt_regularizedGamma_half_sq_div_two [NeZero n] {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ ↦ TauCeti.regularizedGamma ((n : ℝ) / 2) (x ^ 2 / 2))
      (TauCeti.Probability.chiPDFReal n 1 t) t := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hcomp := (TauCeti.hasDerivAt_regularizedGamma (half_pos hn)
    (div_pos (sq_pos_of_pos ht) two_pos)).comp t
    (by simpa [mul_comm] using (hasDerivAt_pow 2 t).div_const 2 :
      HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) t t)
  change HasDerivAt (fun x : ℝ ↦ TauCeti.regularizedGamma ((n : ℝ) / 2) (x ^ 2 / 2))
    (((t ^ 2 / 2) ^ ((n : ℝ) / 2 - 1) * Real.exp (-(t ^ 2 / 2)) / Real.Gamma ((n : ℝ) / 2)) * t)
    t at hcomp
  convert hcomp using 1
  rw [TauCeti.Probability.chiPDFReal_of_pos hn one_pos ht, div_one, div_one]
  have h2 : (t ^ 2 / 2) ^ ((n : ℝ) / 2 - 1) =
      (2 : ℝ) ^ (1 - (n : ℝ) / 2) * (t ^ 2) ^ ((n : ℝ) / 2 - 1) := by
    rw [Real.div_rpow (sq_nonneg t) two_pos.le, div_eq_mul_inv,
      ← Real.rpow_neg two_pos.le, mul_comm]; ring_nf
  have hpow : (t ^ 2) ^ ((n : ℝ) / 2 - 1) * t = t ^ ((n : ℝ) - 1) := by
    rw [← Real.rpow_two t, ← Real.rpow_mul ht.le]
    nth_rw 2 [← Real.rpow_one t]
    rw [← Real.rpow_add ht]; ring_nf
  rw [h2, ← hpow, neg_div]; ring

private lemma contDiffAt_regularizedGamma {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ContDiffAt ℝ 1 (TauCeti.regularizedGamma s) t := by
  rw [contDiffAt_one_iff]
  refine ⟨fun x ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
    (x ^ (s - 1) * Real.exp (-x) / Real.Gamma s), Ioi 0, isOpen_Ioi.mem_nhds ht,
    continuousOn_iff_continuous_domRestrict.mpr
      (((ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).continuous.comp_continuousOn fun x hx ↦
        (((Real.continuousAt_rpow_const x (s - 1) (Or.inl (ne_of_gt hx))).mul
          (Real.continuous_exp.comp continuous_neg).continuousAt).div_const
            _).continuousWithinAt).domRestrict),
    fun x hx ↦ (TauCeti.hasDerivAt_regularizedGamma hs hx).hasFDerivAt⟩

private lemma one_sub_regularizedGamma_le_div {s : ℝ} (hs : 0 < s) :
    ∃ C > 0, ∀ x : ℝ, 1 ≤ x → 1 - TauCeti.regularizedGamma s x ≤ C / x := by
  let m : ℕ := Nat.ceil (max (s - 1) 0); let C₀ : ℝ := (2 : ℝ) ^ m * (m.factorial : ℝ)
  have hGamma : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hs
  refine ⟨4 * C₀ / Real.Gamma s, by positivity, fun x hx ↦ ?_⟩
  have hle_exp : 1 - TauCeti.regularizedGamma s x ≤
      (2 * C₀ / Real.Gamma s) * Real.exp (-x / 2) := by
    refine le_of_tendsto ((TauCeti.tendsto_regularizedGamma_atTop hs).sub_const _)
      (eventually_atTop.mpr ⟨x, fun y hxy ↦ ?_⟩)
    rw [TauCeti.regularizedGamma_eq_div, TauCeti.regularizedGamma_eq_div,
      TauCeti.lowerIncompleteGamma_eq_integral (by linarith),
      TauCeti.lowerIncompleteGamma_eq_integral (by linarith), ← sub_div,
      ← intervalIntegral.integral_add_adjacent_intervals
        (TauCeti.intervalIntegrable_rpow_mul_exp_neg (p := s - 1) (by linarith) 0 x)
        (TauCeti.intervalIntegrable_rpow_mul_exp_neg (p := s - 1) (by linarith) x y),
      show (∫ t in 0..x, _) + (∫ t in x..y, _) - ∫ t in 0..x, _ =
        ∫ t in x..y, t ^ (s - 1) * Real.exp (-t) by ring, div_le_iff₀ hGamma]
    have hmono : ∫ t in x..y, t ^ (s - 1) * Real.exp (-t) ≤
        ∫ t in x..y, C₀ * Real.exp (-t / 2) :=
      intervalIntegral.integral_mono_on hxy
        (TauCeti.intervalIntegrable_rpow_mul_exp_neg (p := s - 1) (by linarith) x y)
        (((Real.continuous_exp.comp (continuous_neg.div_const 2)).const_mul C₀).intervalIntegrable
          x y) fun t ht ↦ by
        have hbd := Real.pow_div_factorial_le_exp (x := t / 2) (by linarith [ht.1]) m
        have hexp : t ^ m ≤ C₀ * Real.exp (t / 2) := (show t ^ m = C₀ * ((t / 2) ^ m /
          (m.factorial : ℝ)) by simp only [C₀, div_pow]; field_simp).trans_le
          (mul_le_mul_of_nonneg_left hbd (by positivity))
        exact (mul_le_mul_of_nonneg_right (((Real.rpow_le_rpow_of_exponent_le (hx.trans ht.1)
          ((le_max_left (s - 1) 0).trans (Nat.le_ceil _))).trans_eq (Real.rpow_natCast t m)).trans
            hexp) (Real.exp_pos _).le).trans_eq (by rw [mul_assoc, ← Real.exp_add]; ring_nf)
    have hprim : ∫ t in x..y, C₀ * Real.exp (-t / 2) =
        2 * C₀ * (Real.exp (-x / 2) - Real.exp (-y / 2)) := by
      have hderiv : ∀ t ∈ uIcc x y,
          HasDerivAt (fun t : ℝ ↦ -2 * Real.exp (-t / 2)) (Real.exp (-t / 2)) t := by
        intro t _
        have hd : HasDerivAt (fun t : ℝ ↦ -t / 2) (-(1 : ℝ) / 2) t := by
          convert (hasDerivAt_id t).neg.div_const 2 using 1
          ext s
          simp [neg_div]
        convert hd.exp.const_mul (-2) using 1
        ring
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
        hderiv (Real.continuous_exp.comp
          (continuous_neg.div_const 2)).continuousOn.intervalIntegrable]
      ring
    exact (hmono.trans_eq hprim).trans ((mul_le_mul_of_nonneg_left
      (sub_le_self _ (Real.exp_pos _).le) (by positivity)).trans_eq (by field_simp [hGamma.ne']))
  have hexp : Real.exp (-x / 2) ≤ 2 / x := by
    rw [show -x / 2 = -(x / 2) by ring, Real.exp_neg]
    have hbd : x / 2 ≤ Real.exp (x / 2) := by linarith [Real.add_one_le_exp (x / 2)]
    exact (inv_anti₀ (by positivity) hbd).trans_eq (by ring)
  exact hle_exp.trans ((mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq (by ring))

private lemma exp_neg_sq_div_two_le {m : ℕ} {t : ℝ} (ht : 0 < t) :
    Real.exp (-t ^ 2 / 2) ≤ (2 ^ m * (m.factorial : ℝ)) / t ^ (2 * m) := by
  have hbd := Real.pow_div_factorial_le_exp (x := t ^ 2 / 2) (by positivity) m
  rw [div_pow, ← pow_mul, div_div] at hbd
  rw [show -t ^ 2 / 2 = -(t ^ 2 / 2) by ring, Real.exp_neg, le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hbd) (by positivity)).trans_eq
    (by field_simp)

/-- The unit-scale chi density decays to `0` at `+∞` (supporting $f_\chi(\infty) = 0$). -/
theorem tendsto_chiPDFReal_atTop [NeZero n] :
    Tendsto (TauCeti.Probability.chiPDFReal n 1) atTop (𝓝 0) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  let K : ℝ := (2 : ℝ) ^ (1 - (n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2) * (2 ^ n * (n.factorial : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := K)).div_atTop tendsto_id)
    (eventually_atTop.mpr ⟨1, fun _ _ ↦ TauCeti.Probability.chiPDFReal_nonneg _ _ _⟩)
    (eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩)
  have ht0 : 0 < t := by linarith
  rw [TauCeti.Probability.chiPDFReal_of_pos hn one_pos ht0, div_one, div_one]
  have hpow2 : t ^ n / t ^ (2 * n) ≤ 1 / t := by
    rw [div_le_div_iff₀ (by positivity) ht0, one_mul, two_mul, pow_add]
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ ht (NeZero.ne n)) (by positivity)
  have hterm : (2 : ℝ) ^ (1 - (n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2) * t ^ ((n : ℝ) - 1) *
      Real.exp (-t ^ 2 / 2) ≤ K * (t ^ n / t ^ (2 * n)) := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le ht
      (by linarith : (n : ℝ) - 1 ≤ n)).trans_eq (Real.rpow_natCast t n)) (by positivity))
      (exp_neg_sq_div_two_le (m := n) ht0) (Real.exp_pos _).le (by positivity)).trans_eq ?_
    dsimp [K]; ring
  exact hterm.trans ((mul_le_mul_of_nonneg_left hpow2 (by positivity)).trans_eq (by
    dsimp [id]; ring))

private lemma chiPDFReal_mul_sq_bound [NeZero n] :
    ∃ K > 0, ∀ r : ℝ, 1 ≤ r → TauCeti.Probability.chiPDFReal n 1 r * r * (1 + r) ≤ K / r := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  let c₀ : ℝ := (2 : ℝ) ^ (1 - (n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)
  let m : ℕ := n + 1; let K : ℝ := 2 * c₀ * (2 ^ m * (m.factorial : ℝ))
  refine ⟨K, by positivity, fun r hr ↦ ?_⟩; have hr0 : 0 < r := by linarith
  rw [TauCeti.Probability.chiPDFReal_of_pos hn one_pos hr0, div_one, div_one]
  have hn_pos : 1 ≤ n := NeZero.pos n
  have hpow_div : r ^ (n + 2) / r ^ (2 * m) ≤ 1 / r := by
    rw [div_le_div_iff₀ (by positivity) hr0, one_mul]
    exact (pow_succ r (n + 2)).symm.le.trans (pow_le_pow_right₀ hr (by simp [m]; omega))
  have hterm : (2 : ℝ) ^ (1 - (n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2) * r ^ ((n : ℝ) - 1) *
      Real.exp (-r ^ 2 / 2) * r * (1 + r) ≤ K * (r ^ (n + 2) / r ^ (2 * m)) := by
    have hpow : r ^ ((n : ℝ) - 1) ≤ r ^ n :=
      (Real.rpow_le_rpow_of_exponent_le hr (by linarith : (n : ℝ) - 1 ≤ n)).trans_eq
        (Real.rpow_natCast r n)
    have hexp := exp_neg_sq_div_two_le (m := m) hr0
    have h1r : 1 + r ≤ 2 * r := by linarith
    refine (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hpow
      (by positivity)) hexp (Real.exp_pos _).le (by positivity)) hr0.le) h1r (by linarith)
      (by positivity)).trans_eq ?_
    simp only [K, c₀]; ring
  exact hterm.trans ((mul_le_mul_of_nonneg_left hpow_div (by positivity)).trans_eq (by ring))

omit [NormedAddCommGroup U] [NormedSpace ℝ U] in
private lemma chiCDFExt_radialRadius_affine_eq_gamma [NeZero n]
    {a : U → ℝ} {b : U → EuclideanSpace ℝ (Fin n)} {m : EuclideanSpace ℝ (Fin n)}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} {u : U}
    {v : EuclideanSpace ℝ (Fin n)} (hm : affineConstraint a b u m < 0) (hv : 0 < ⟪b u, L v⟫_ℝ) :
    chiCDFExt n (radialRadius (affineConstraint a b) m L u v) = TauCeti.regularizedGamma
      ((n : ℝ) / 2) (((-affineConstraint a b u m) / ⟪b u, L v⟫_ℝ) ^ 2 / 2) := by
  rw [radialRadius_affine_eq_ofReal hm hv, chiCDFExt_ofReal (div_pos (neg_pos.mpr hm) hv).le]

omit [NormedAddCommGroup U] [NormedSpace ℝ U] in
private lemma contDiffAt_inner_const_right {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {b : U → EuclideanSpace ℝ (Fin n)} {u : U} (hb : ContDiffAt ℝ 1 b u)
    (w : EuclideanSpace ℝ (Fin n)) : ContDiffAt ℝ 1 (fun u' ↦ ⟪b u', w⟫_ℝ) u :=
  hb.inner ℝ contDiffAt_const

omit [NormedAddCommGroup U] [NormedSpace ℝ U] in
private lemma continuousAt_inner_const_right {U : Type*} [TopologicalSpace U]
    {b : U → EuclideanSpace ℝ (Fin n)} {u : U} (hb : ContinuousAt b u)
    (w : EuclideanSpace ℝ (Fin n)) : ContinuousAt (fun u' ↦ ⟪b u', w⟫_ℝ) u :=
  hb.inner continuousAt_const

omit [NormedAddCommGroup U] [NormedSpace ℝ U] in
private lemma eventuallyEq_one_of_neg_slope {U : Type*} [TopologicalSpace U]
    {n : ℕ} {a : U → ℝ} {b : U → EuclideanSpace ℝ (Fin n)} {m : EuclideanSpace ℝ (Fin n)}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {u : U} {v : EuclideanSpace ℝ (Fin n)} (ha : ContinuousAt a u) (hb : ContinuousAt b u)
    (hm : affineConstraint a b u m < 0) (hv : ⟪b u, L v⟫_ℝ < 0) :
    (fun u' ↦ chiCDFExt n (radialRadius (affineConstraint a b) m L u' v)) =ᶠ[𝓝 u]
      fun _ ↦ (1 : ℝ) := by
  filter_upwards [(ha.add (continuousAt_inner_const_right hb m)).eventually (gt_mem_nhds hm),
    (continuousAt_inner_const_right hb (L v)).eventually (gt_mem_nhds hv)] with u' hu'm hu'v
  rw [radialRadius_affine_eq_top hu'm hu'v.le, chiCDFExt_top]

private lemma single_branch_of_pos [NeZero n]
    {a : U → ℝ} {b : U → EuclideanSpace ℝ (Fin n)} {m : EuclideanSpace ℝ (Fin n)}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} {u : U}
    {v : EuclideanSpace ℝ (Fin n)} (ha : ContDiffAt ℝ 1 a u) (hb : ContDiffAt ℝ 1 b u)
    (hm : affineConstraint a b u m < 0) (hv : 0 < ⟪b u, L v⟫_ℝ) :
    ContDiffAt ℝ 1 (fun u' ↦ chiCDFExt n (radialRadius (affineConstraint a b) m L u' v)) u ∧
      HasFDerivAt (fun u' ↦ chiCDFExt n (radialRadius (affineConstraint a b) m L u' v))
        (radialDerivTerm n (affineConstraint a b) m L u v) u := by
  let g := affineConstraint a b; let φ : U → ℝ := fun u' ↦ g u' m
  let ψ : U → ℝ := fun u' ↦ ⟪b u', L v⟫_ℝ; let rfun : U → ℝ := fun u' ↦ (-φ u') / ψ u'
  have hφ_cd := ha.add (contDiffAt_inner_const_right hb m)
  have hψ_cd := contDiffAt_inner_const_right hb (L v)
  have hrfun_pos : 0 < rfun u := div_pos (neg_pos.mpr hm) hv
  have hev_eq : (fun u' ↦ chiCDFExt n (radialRadius g m L u' v)) =ᶠ[𝓝 u]
      fun u' ↦ TauCeti.regularizedGamma ((n : ℝ) / 2) (rfun u' ^ 2 / 2) := by
    filter_upwards [hφ_cd.continuousAt.eventually (gt_mem_nhds hm),
      hψ_cd.continuousAt.eventually (lt_mem_nhds hv)] with u' hu'm hu'v
    exact chiCDFExt_radialRadius_affine_eq_gamma hu'm hu'v
  have ha_diff := ha.differentiableAt one_ne_zero; have hb_diff := hb.differentiableAt one_ne_zero
  have hφ_fd := hasFDerivAt_affineConstraint_left ha_diff hb_diff m
  have hψ_fd : HasFDerivAt ψ
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (L v)).comp (fderiv ℝ b u)) u :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (L v)).hasFDerivAt.comp u
      hb_diff.hasFDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by simp [ψ, real_inner_comm])
  have hrfun_fd :
      HasFDerivAt rfun (-(ψ u)⁻¹ • fderiv ℝ (fun u' ↦ g u' (m + rfun u • L v)) u) u := by
    have hmul : HasFDerivAt (fun u' ↦ (-φ u') * (ψ u')⁻¹)
        ((-φ u) • (-(ψ u ^ 2)⁻¹ • fderiv ℝ ψ u) + (ψ u)⁻¹ • (-fderiv ℝ φ u)) u :=
      (hφ_fd.fderiv ▸ hφ_fd).neg.fun_mul
        (((hasDerivAt_inv hv.ne').comp_hasFDerivAt u (hψ_fd.fderiv ▸ hψ_fd)))
    have hmul_eq : (fun u' ↦ (-φ u') * (ψ u')⁻¹) = rfun := by
      ext u'; simp [rfun, div_eq_mul_inv]
    rw [hmul_eq] at hmul
    convert hmul using 1
    ext h; rw [fderiv_affineConstraint_left ha_diff hb_diff (m + rfun u • L v),
      hφ_fd.fderiv, hψ_fd.fderiv]
    simp only [add_apply, smul_apply, neg_apply, ContinuousLinearMap.comp_apply,
      InnerProductSpace.toDual_apply_apply, map_add, map_smul, smul_eq_mul, rfun]
    rw [div_eq_mul_inv, sq (ψ u), mul_inv]
    ring
  refine ⟨(((contDiffAt_regularizedGamma (half_pos (Nat.cast_pos.2 (NeZero.pos n)))
    (div_pos (sq_pos_of_pos hrfun_pos) two_pos)).comp (rfun u)
      (by fun_prop : ContDiffAt ℝ 1 (fun t : ℝ ↦ t ^ 2 / 2) (rfun u))).comp u
        ((hφ_cd.neg).div hψ_cd hv.ne')).congr_of_eventuallyEq hev_eq, ?_⟩
  convert ((hasDerivAt_regularizedGamma_half_sq_div_two hrfun_pos).comp_hasFDerivAt u
    hrfun_fd).congr_of_eventuallyEq hev_eq using 1
  rw [radialDerivTerm_def, chiPDFExt_of_ne_top n ((radialRadius_affine_lt_top_iff hm).mpr hv).ne,
    toReal_radialRadius_affine hm hv, gradient_affineConstraint, smul_smul]
  congr 1; simp only [ψ]; ring

private lemma single_branch_full [NeZero n]
    {a : U → ℝ} {b : U → EuclideanSpace ℝ (Fin n)} {m : EuclideanSpace ℝ (Fin n)}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} {ubar : U}
    {v : EuclideanSpace ℝ (Fin n)} (ha : ContDiffAt ℝ 1 a ubar) (hb : ContDiffAt ℝ 1 b ubar)
    (hm : affineConstraint a b ubar m < 0) :
    ContDiffAt ℝ 1 (fun u ↦ chiCDFExt n (radialRadius (affineConstraint a b) m L u v)) ubar ∧
      HasFDerivAt (fun u ↦ chiCDFExt n (radialRadius (affineConstraint a b) m L u v))
        (radialDerivTerm n (affineConstraint a b) m L ubar v) ubar := by
  let g := affineConstraint a b; let ψ : U → ℝ := fun u ↦ ⟪b u, L v⟫_ℝ
  rcases lt_trichotomy 0 (ψ ubar) with hv | hv | hv
  · exact single_branch_of_pos ha hb hm hv
  · let f : U → ℝ := fun u ↦ chiCDFExt n (radialRadius g m L u v); let c : ℝ := -g ubar m / 2
    have hc : 0 < c := by dsimp [c]; linarith
    let M_a : ℝ := ‖fderiv ℝ a ubar‖ + 1; let M_b : ℝ := ‖fderiv ℝ b ubar‖ + 1
    have h1_ev : ∀ᶠ u in 𝓝 ubar, g u m < -c :=
      ((ha.continuousAt.fun_add (continuousAt_inner_const_right hb.continuousAt m)).eventually
        (gt_mem_nhds (by change affineConstraint a b ubar m < -c; dsimp [c, g]; linarith)))
    have h2_ev : ∀ᶠ u in 𝓝 ubar, ContDiffAt ℝ 1 a u := ha.eventually (by simp)
    have h3_ev : ∀ᶠ u in 𝓝 ubar, ContDiffAt ℝ 1 b u := hb.eventually (by simp)
    have h4_ev : ∀ᶠ u in 𝓝 ubar, ‖fderiv ℝ a u‖ ≤ M_a :=
      ((ha.fderiv_right (m := 0) le_rfl).continuousAt.norm.eventually
        (gt_mem_nhds (lt_add_one ‖fderiv ℝ a ubar‖))).mono fun _ hu ↦ hu.le
    have h5_ev : ∀ᶠ u in 𝓝 ubar, ‖fderiv ℝ b u‖ ≤ M_b :=
      ((hb.fderiv_right (m := 0) le_rfl).continuousAt.norm.eventually
        (gt_mem_nhds (lt_add_one ‖fderiv ℝ b ubar‖))).mono fun _ hu ↦ hu.le
    have hev_ball : ∀ᶠ u in 𝓝 ubar, g u m < -c ∧
        ContDiffAt ℝ 1 a u ∧ ContDiffAt ℝ 1 b u ∧ ‖fderiv ℝ a u‖ ≤ M_a ∧ ‖fderiv ℝ b u‖ ≤ M_b :=
      h1_ev.and (h2_ev.and (h3_ev.and (h4_ev.and h5_ev)))
    obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev_ball
    let B : Set U := Metric.ball ubar r₀; let M_ψ : ℝ := ‖L v‖ * M_b
    have hψ_diff : ∀ u ∈ B, DifferentiableAt ℝ ψ u := fun u hu ↦
      (contDiffAt_inner_const_right (hball u hu).2.2.1 (L v)).differentiableAt one_ne_zero
    have hψ_lip : ∀ u ∈ B, ∀ u' ∈ B, |ψ u' - ψ u| ≤ M_ψ * ‖u' - u‖ := fun u hu u' hu' ↦ by
      have hle : ∀ w ∈ B, ‖fderiv ℝ ψ w‖ ≤ M_ψ := fun w hw ↦ by
        rw [(((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (L v)).hasFDerivAt.comp w
          ((hball w hw).2.2.1.differentiableAt one_ne_zero).hasFDerivAt).congr_of_eventuallyEq
            (Eventually.of_forall fun _ ↦ by simp [ψ, real_inner_comm])).fderiv]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (by simpa using mul_le_mul_of_nonneg_left (hball w hw).2.2.2.2 (norm_nonneg (L v)))
      simpa [Real.norm_eq_abs] using
        (convex_ball ubar r₀).norm_image_sub_le_of_norm_fderiv_le hψ_diff hle hu hu'
    obtain ⟨C_tail, hC_tail, htail_bd⟩ :=
      one_sub_regularizedGamma_le_div (half_pos (Nat.cast_pos.2 (NeZero.pos n)))
    obtain ⟨K_pdf, hK_pdf, hpdf_bd⟩ := chiPDFReal_mul_sq_bound (n := n)
    have hderiv_at_zero : ∀ u ∈ B, ψ u = 0 → HasFDerivAt f (0 : U →L[ℝ] ℝ) u := fun u hu hψu ↦ by
      have hfu1 : f u = 1 := by
        simp only [f]
        rw [radialRadius_affine_eq_top (by linarith [(hball u hu).1]) hψu.le, chiCDFExt_top]
      let C_q : ℝ := (2 * C_tail) * (M_ψ / c) ^ 2 + 1; have hCq : 0 < C_q := by positivity
      have hquad : ∀ᶠ u' in 𝓝 u, ‖f u' - f u - (0 : U →L[ℝ] ℝ) (u' - u)‖ ≤ C_q * ‖u' - u‖ ^ 2 := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hu, (hψ_diff u hu).continuousAt.eventually
          (gt_mem_nhds (by rw [hψu]; positivity : ψ u < c / Real.sqrt 2))] with u' hu'B hu'ψ
        simp only [zero_apply, sub_zero, Real.norm_eq_abs, hfu1]
        by_cases hpos : 0 < ψ u'
        · have hm' : g u' m < 0 := by linarith [(hball u' hu'B).1]
          let r' : ℝ := (-g u' m) / ψ u'
          have hr'_lb : c / ψ u' ≤ r' :=
            div_le_div_of_nonneg_right (by linarith [(hball u' hu'B).1]) hpos.le
          have hr'_rt2 : Real.sqrt 2 < r' := ((div_lt_div_of_pos_left hc hpos hu'ψ).trans_le
            hr'_lb).trans_eq' (by field_simp [hc.ne'])
          have h1sub : |f u' - 1| = 1 - TauCeti.regularizedGamma ((n : ℝ) / 2) (r' ^ 2 / 2) := by
            rw [show f u' = _ from chiCDFExt_radialRadius_affine_eq_gamma hm' hpos, abs_sub_comm,
              abs_of_nonneg]; linarith [TauCeti.regularizedGamma_le_one ((n : ℝ) / 2) (r' ^ 2 / 2)]
          have hψ_bd : ψ u' ≤ M_ψ * ‖u' - u‖ := by
            have h := hψ_lip u hu u' hu'B
            rwa [hψu, sub_zero, abs_of_pos hpos] at h
          have hr'_pos : 0 < r' := lt_trans (Real.sqrt_pos.mpr zero_lt_two) hr'_rt2
          have hr'_norm : c ≤ r' * (M_ψ * ‖u' - u‖) := by
            have hc1 : c ≤ r' * ψ u' := by
              have h1 := (div_le_iff₀ hpos).mp hr'_lb
              simpa [mul_comm] using h1
            exact hc1.trans (mul_le_mul_of_nonneg_left hψ_bd hr'_pos.le)
          have hinv_r : 1 / r' ^ 2 ≤ (M_ψ / c) ^ 2 * ‖u' - u‖ ^ 2 := by
            have hsq : c ^ 2 ≤ r' ^ 2 * ((M_ψ * ‖u' - u‖) ^ 2) := by
              nlinarith [hc.le, sq_nonneg (r' * (M_ψ * ‖u' - u‖) - c)]
            rw [div_le_iff₀ (sq_pos_of_pos hr'_pos)]
            calc (1 : ℝ) ≤ (M_ψ * ‖u' - u‖) ^ 2 * r' ^ 2 / c ^ 2 := by
                  rw [le_div_iff₀ (sq_pos_of_pos hc)]
                  nlinarith
              _ = (M_ψ / c) ^ 2 * ‖u' - u‖ ^ 2 * r' ^ 2 := by ring
          refine h1sub.trans_le ((htail_bd _ (by
            nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2])).trans ?_)
          rw [div_div_eq_mul_div]
          calc C_tail * 2 / r' ^ 2
              = (2 * C_tail) * (1 / r' ^ 2) := by ring
            _ ≤ (2 * C_tail) * ((M_ψ / c) ^ 2 * ‖u' - u‖ ^ 2) :=
                mul_le_mul_of_nonneg_left hinv_r (by positivity)
            _ = (2 * C_tail * (M_ψ / c) ^ 2) * ‖u' - u‖ ^ 2 := by ring
            _ ≤ C_q * ‖u' - u‖ ^ 2 :=
                mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)
        · rw [show f u' = 1 by simp only [f]; rw [radialRadius_affine_eq_top
            (by linarith [(hball u' hu'B).1]) (not_lt.mp hpos), chiCDFExt_top], sub_self, abs_zero]
          exact mul_nonneg hCq.le (sq_nonneg _)
      have hquad0 : ∀ᶠ y in 𝓝 (0 : U),
          ‖f (u + y) - f u - (0 : U →L[ℝ] ℝ) y‖ ≤ C_q * ‖y‖ ^ 2 := by
        have ht : Tendsto (fun y : U ↦ u + y) (𝓝 (0 : U)) (𝓝 u) := by
          have h1 : Tendsto (fun y : U ↦ u + id y) (𝓝 (0 : U)) (𝓝 (u + 0)) :=
            (tendsto_const_nhds (x := u) (f := 𝓝 (0 : U))).add (tendsto_id (x := 𝓝 (0 : U)))
          rw [add_zero] at h1
          exact h1
        refine (ht.eventually hquad).mono fun y hy ↦ ?_
        rwa [add_sub_cancel_left] at hy
      rw [hasFDerivAt_iff_isLittleO_nhds_zero]
      have ho_target : (fun y : U ↦ f (u + y) - f u - (0 : U →L[ℝ] ℝ) y) =o[𝓝 (0 : U)]
          (fun y : U ↦ y) := by
        rw [Asymptotics.isLittleO_iff]
        intro ε hε
        filter_upwards [hquad0, Metric.ball_mem_nhds (0 : U) (div_pos hε hCq)] with y hy hball_y
        rw [Metric.mem_ball, dist_zero_right] at hball_y
        have hy_le : C_q * ‖y‖ ≤ ε := ((lt_div_iff₀' hCq).mp hball_y).le
        calc ‖f (u + y) - f u - (0 : U →L[ℝ] ℝ) y‖
            ≤ C_q * ‖y‖ ^ 2 := hy
          _ = (C_q * ‖y‖) * ‖y‖ := by ring
          _ ≤ ε * ‖y‖ := mul_le_mul_of_nonneg_right hy_le (norm_nonneg y)
      exact ho_target
    have hB_diff : ∀ u ∈ B, DifferentiableAt ℝ f u := fun u hu ↦ by
      rcases lt_trichotomy 0 (ψ u) with hpu | hpu | hpu
      · exact (single_branch_of_pos (hball u hu).2.1 (hball u hu).2.2.1
          (by linarith [(hball u hu).1]) hpu).2.differentiableAt
      · exact (hderiv_at_zero u hu hpu.symm).differentiableAt
      · exact ((hasFDerivAt_const (1 : ℝ) u).congr_of_eventuallyEq (eventuallyEq_one_of_neg_slope
          (hball u hu).2.1.continuousAt (hball u hu).2.2.1.continuousAt
          (by linarith [(hball u hu).1]) hpu)).differentiableAt
    let M_g : ℝ := max M_a (max (‖m‖ * M_b) (‖L v‖ * M_b)); let C_fd : ℝ := 2 * M_g * K_pdf / c ^ 2
    have hnorm_fd_pos : ∀ u ∈ B, 0 < ψ u → ψ u < c → ‖fderiv ℝ f u‖ ≤ C_fd * ψ u := by
      intro u hu hψ_pos hψ_lt; have hm_u : g u m < 0 := by linarith [(hball u hu).1]
      rw [(single_branch_of_pos (hball u hu).2.1 (hball u hu).2.2.1 hm_u hψ_pos).2.fderiv,
        radialDerivTerm_def, chiPDFExt_of_ne_top n
        ((radialRadius_affine_lt_top_iff hm_u).mpr hψ_pos).ne,
        toReal_radialRadius_affine hm_u hψ_pos, gradient_affineConstraint]
      set r := (-g u m) / ψ u
      have hc_lt_neg : c < -g u m := by linarith [(hball u hu).1]
      have hc_le_neg : c ≤ -g u m := hc_lt_neg.le
      have hr_ge1 : 1 ≤ r := (le_div_iff₀ hψ_pos).mpr (by linarith)
      have h1 : c ≤ r * ψ u := by
        have hdiv := div_le_div_of_nonneg_right hc_le_neg hψ_pos.le
        have hdiv' : c / ψ u ≤ r := hdiv
        simpa [mul_comm] using (div_le_iff₀ hψ_pos).mp hdiv'
      have hψ_inv : (ψ u)⁻¹ ≤ r / c := by
        rw [le_div_iff₀ hc]
        calc (ψ u)⁻¹ * c ≤ (ψ u)⁻¹ * (r * ψ u) :=
              mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hψ_pos).le
          _ = r := by field_simp [hψ_pos.ne']
      have hinv_r : 1 / r ≤ ψ u / c := by
        rw [div_le_div_iff₀ (by linarith) hc, one_mul]
        linarith
      have hder_g : ‖fderiv ℝ (fun u' ↦ g u' (m + r • L v)) u‖ ≤ 2 * M_g * (1 + r) := by
        rw [fderiv_affineConstraint_left ((hball u hu).2.1.differentiableAt one_ne_zero)
          ((hball u hu).2.2.1.differentiableAt one_ne_zero) (m + r • L v)]
        have ha1 : M_a ≤ M_g := le_max_left _ _
        have hm1 : ‖m‖ * M_b ≤ M_g := (le_max_left _ _).trans (le_max_right _ _)
        have hl1 : ‖L v‖ * M_b ≤ M_g := (le_max_right _ _).trans (le_max_right _ _)
        have hmul : ‖m + r • L v‖ * ‖fderiv ℝ b u‖ ≤ (‖m‖ + r * ‖L v‖) * M_b := mul_le_mul
          ((norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_of_nonneg (by positivity)]))
          (hball u hu).2.2.2.2 (norm_nonneg _) (by positivity)
        have hcomp : ‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (m + r • L v)).comp
            (fderiv ℝ b u)‖ ≤ ‖m + r • L v‖ * ‖fderiv ℝ b u‖ := by
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans_eq ?_
          rw [LinearIsometryEquiv.norm_map]
        have h1 : ‖fderiv ℝ a u‖ + ‖m + r • L v‖ * ‖fderiv ℝ b u‖ ≤ M_g * (2 + r) := by
          rw [show M_g * (2 + r) = M_g + (M_g + r * M_g) by ring]
          nlinarith [(hball u hu).2.2.2.1, show 0 ≤ r from by positivity]
        exact ((norm_add_le _ _).trans (add_le_add le_rfl hcomp)).trans (h1.trans (by
            nlinarith [show 0 ≤ M_g from ((norm_nonneg _).trans
              (hball ubar (Metric.mem_ball_self hr₀)).2.2.2.1).trans ha1]))
      change ‖-(TauCeti.Probability.chiPDFReal n 1 r / ψ u) •
          fderiv ℝ (fun u' ↦ g u' (m + r • L v)) u‖ ≤ C_fd * ψ u
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_div, div_eq_mul_inv,
        abs_of_nonneg (TauCeti.Probability.chiPDFReal_nonneg _ _ _), abs_of_pos hψ_pos]
      have hMg0 : 0 ≤ M_g := ((norm_nonneg _).trans
        (hball ubar (Metric.mem_ball_self hr₀)).2.2.2.1).trans (le_max_left _ _)
      have h_step1 : TauCeti.Probability.chiPDFReal n 1 r * (ψ u)⁻¹ *
          ‖fderiv ℝ (fun u' ↦ g u' (m + r • L v)) u‖ ≤
          (2 * M_g / c) * (TauCeti.Probability.chiPDFReal n 1 r * r * (1 + r)) :=
        (mul_le_mul (mul_le_mul_of_nonneg_left hψ_inv (TauCeti.Probability.chiPDFReal_nonneg _ _ _))
          hder_g (norm_nonneg _) (by
            have h0 : 0 ≤ TauCeti.Probability.chiPDFReal n 1 r :=
              TauCeti.Probability.chiPDFReal_nonneg _ _ _
            have h1 : 0 ≤ r := by linarith
            positivity)).trans_eq (by ring)
      have h_step2 : (2 * M_g / c) * (TauCeti.Probability.chiPDFReal n 1 r * r * (1 + r)) ≤
          (2 * M_g / c) * (K_pdf / r) :=
        mul_le_mul_of_nonneg_left (hpdf_bd r hr_ge1) (by
          have ha1 : M_a ≤ M_g := le_max_left _ _
          have hMg0 : 0 ≤ M_g := ((norm_nonneg _).trans
            (hball ubar (Metric.mem_ball_self hr₀)).2.2.2.1).trans ha1
          positivity)
      have h_step3 : (2 * M_g / c) * (K_pdf / r) ≤ C_fd * ψ u := by
        have hMg0 : 0 ≤ M_g := ((norm_nonneg _).trans
          (hball ubar (Metric.mem_ball_self hr₀)).2.2.2.1).trans (le_max_left _ _)
        calc (2 * M_g / c) * (K_pdf / r)
            = (2 * M_g * K_pdf / c) * (1 / r) := by ring
          _ ≤ (2 * M_g * K_pdf / c) * (ψ u / c) :=
              mul_le_mul_of_nonneg_left hinv_r (by positivity)
          _ = C_fd * ψ u := by dsimp [C_fd]; ring
      exact h_step1.trans (h_step2.trans h_step3)
    let V : Set U := B ∩ ψ ⁻¹' Iio c
    have hV_nhds : V ∈ 𝓝 ubar := inter_mem (Metric.ball_mem_nhds ubar hr₀)
      ((continuousAt_inner_const_right hb.continuousAt (L v)).eventually
        (gt_mem_nhds (show ⟪b ubar, L v⟫_ℝ < c by change ψ ubar < c; rw [← hv]; exact hc)))
    have hcont_V : ContinuousOn (fderiv ℝ f) V := fun u hu ↦ ContinuousAt.continuousWithinAt <| by
      have hV_u : V ∈ 𝓝 u := inter_mem (Metric.isOpen_ball.mem_nhds hu.1)
        ((continuousAt_inner_const_right (hball u hu.1).2.2.1.continuousAt (L v)).eventually
          (gt_mem_nhds hu.2))
      rcases lt_trichotomy 0 (ψ u) with hpu | hpu | hpu
      · exact ((single_branch_of_pos (hball u hu.1).2.1 (hball u hu.1).2.2.1
          (by linarith [(hball u hu.1).1]) hpu).1.fderiv_right (m := 0) le_rfl).continuousAt
      · rw [ContinuousAt, (hderiv_at_zero u hu.1 hpu.symm).fderiv]
        have hψ_tend : Tendsto (fun u' ↦ C_fd * |ψ u' - ψ u|) (𝓝 u) (𝓝 0) := by
          have hc : Tendsto (fun u' ↦ C_fd * |ψ u' - ψ u|) (𝓝 u) (𝓝 (C_fd * |ψ u - ψ u|)) :=
            (((hψ_diff u hu.1).continuousAt.sub continuousAt_const).abs.const_mul C_fd).tendsto
          simpa only [sub_self, abs_zero, mul_zero] using hc
        have hbd_ev : ∀ᶠ u' in 𝓝 u, ‖fderiv ℝ f u'‖ ≤ C_fd * |ψ u' - ψ u| :=
          Eventually.mono hV_u fun u' hu' ↦ by
            rcases lt_trichotomy 0 (ψ u') with hpu' | hpu' | hpu'
            · exact (hnorm_fd_pos u' hu'.1 hpu' hu'.2).trans_eq
                (by rw [← hpu, sub_zero, abs_of_pos hpu'])
            · rw [(hderiv_at_zero u' hu'.1 hpu'.symm).fderiv, norm_zero]; positivity
            · rw [((hasFDerivAt_const (1 : ℝ) u').congr_of_eventuallyEq
                (eventuallyEq_one_of_neg_slope (hball u' hu'.1).2.1.continuousAt
                  (hball u' hu'.1).2.2.1.continuousAt (by linarith [(hball u' hu'.1).1])
                  hpu')).fderiv, norm_zero]; positivity
        exact tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
          tendsto_const_nhds hψ_tend (Eventually.of_forall fun _ ↦ norm_nonneg _) hbd_ev)
      · exact (((contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
          (eventuallyEq_one_of_neg_slope (hball u hu.1).2.1.continuousAt
            (hball u hu.1).2.2.1.continuousAt (by linarith [(hball u hu.1).1]) hpu)).fderiv_right
              (m := 0) le_rfl).continuousAt
    rw [radialDerivTerm_eq_zero_of_eq_top (radialRadius_affine_eq_top hm hv.symm.le)]
    exact ⟨contDiffAt_one_iff.mpr ⟨fderiv ℝ f, V, hV_nhds, hcont_V, fun u hu ↦
      (hB_diff u hu.1).hasFDerivAt⟩, hderiv_at_zero ubar (Metric.mem_ball_self hr₀) hv.symm⟩
  · have hev_one := eventuallyEq_one_of_neg_slope ha.continuousAt hb.continuousAt hm hv
    rw [radialDerivTerm_eq_zero_of_eq_top (radialRadius_affine_eq_top hm hv.le)]
    exact ⟨(contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq hev_one,
      (hasFDerivAt_const (1 : ℝ) ubar).congr_of_eventuallyEq hev_one⟩

/-- Single-branch continuous differentiability of $u \mapsto F_\chi(\rho_j(u, v))$ at $\bar{u}$. -/
theorem contDiffAt_chiCDFExt_radialRadius_single [NeZero n]
    {a : U → ℝ} {b : U → EuclideanSpace ℝ (Fin n)} {m : EuclideanSpace ℝ (Fin n)}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} {ubar : U}
    {v : EuclideanSpace ℝ (Fin n)} (ha : ContDiffAt ℝ 1 a ubar) (hb : ContDiffAt ℝ 1 b ubar)
    (hm : affineConstraint a b ubar m < 0) :
    ContDiffAt ℝ 1 (fun u ↦ chiCDFExt n (radialRadius (affineConstraint a b) m L u v)) ubar :=
  (single_branch_full ha hb hm).1

/-- Single-branch Fréchet derivative formula for $u \mapsto F_\chi(\rho_j(u, v))$ at $\bar{u}$. -/
theorem hasFDerivAt_chiCDFExt_radialRadius_single [NeZero n]
    {a : U → ℝ} {b : U → EuclideanSpace ℝ (Fin n)} {m : EuclideanSpace ℝ (Fin n)}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} {ubar : U}
    {v : EuclideanSpace ℝ (Fin n)} (ha : ContDiffAt ℝ 1 a ubar) (hb : ContDiffAt ℝ 1 b ubar)
    (hm : affineConstraint a b ubar m < 0) :
    HasFDerivAt (fun u ↦ chiCDFExt n (radialRadius (affineConstraint a b) m L u v))
      (radialDerivTerm n (affineConstraint a b) m L ubar v) ubar :=
  (single_branch_full ha hb hm).2

end SingleBranch

/-! ### Joint Estimator Derivative Formula and Boundary Regularity -/

section JointDerivative

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {n p N : ℕ}

/-- Local active-constraint equality on a neighborhood of $\bar{u}$ when $\rho(\bar{u}, v) < \infty$
and the minimizing index `j₀` is unique. -/
theorem eventuallyEq_radialRadius_jointMax_of_unique [NeZero p]
    {a : Fin p → U → ℝ} {b : Fin p → U → EuclideanSpace ℝ (Fin n)} {m : EuclideanSpace ℝ (Fin n)}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} {ubar : U}
    {v : EuclideanSpace ℝ (Fin n)}
    (ha : ∀ j : Fin p, ContDiffAt ℝ 1 (a j) ubar) (hb : ∀ j : Fin p, ContDiffAt ℝ 1 (b j) ubar)
    (hm : ∀ j : Fin p, affineConstraint (a j) (b j) ubar m < 0)
    (hfin : radialRadius (jointMaxConstraint fun j ↦ affineConstraint (a j) (b j))
      m L ubar v < ⊤)
    (hcq : (Finset.univ.filter fun j : Fin p ↦
      radialRadius (jointMaxConstraint fun j ↦ affineConstraint (a j) (b j)) m L ubar v =
        radialRadius (affineConstraint (a j) (b j)) m L ubar v).card = 1)
    {j₀ : Fin p}
    (hj₀ : radialRadius (jointMaxConstraint fun j ↦ affineConstraint (a j) (b j)) m L ubar v =
      radialRadius (affineConstraint (a j₀) (b j₀)) m L ubar v) :
    ∀ᶠ u in 𝓝 ubar,
      radialRadius (jointMaxConstraint fun j ↦ affineConstraint (a j) (b j)) m L u v =
        radialRadius (affineConstraint (a j₀) (b j₀)) m L u v := by
  let g := fun j ↦ affineConstraint (a j) (b j)
  have hslope₀ : 0 < ⟪b j₀ ubar, L v⟫_ℝ := (radialRadius_affine_lt_top_iff (hm j₀)).mp (hj₀ ▸ hfin)
  let r₀ : ℝ := (radialRadius (g j₀) m L ubar v).toReal; let R : ℝ := r₀ + 1
  have hR_pos : 0 < R := by
    have : 0 < r₀ := by
      dsimp [r₀]; rw [toReal_radialRadius_affine (hm j₀) hslope₀]
      exact div_pos (neg_pos.mpr (hm j₀)) hslope₀
    linarith
  have hgm_ev : ∀ᶠ u in 𝓝 ubar, ∀ j : Fin p, g j u m < -(-g j ubar m / 2) :=
    eventually_all.mpr fun j ↦ ((ha j).continuousAt.fun_add (continuousAt_inner_const_right
      (hb j).continuousAt m)).eventually (gt_mem_nhds (by
        have hmj : g j ubar m < 0 := hm j
        change a j ubar + ⟪b j ubar, m⟫_ℝ < -(-g j ubar m / 2)
        have heq : a j ubar + ⟪b j ubar, m⟫_ℝ = g j ubar m := rfl
        rw [heq]
        linarith))
  have hslope₀_ev : ∀ᶠ u in 𝓝 ubar, 0 < ⟪b j₀ u, L v⟫_ℝ :=
    (continuousAt_inner_const_right (hb j₀).continuousAt (L v)).eventually (lt_mem_nhds hslope₀)
  have hcont₀ : ContinuousAt (fun u ↦ (-g j₀ u m) / ⟪b j₀ u, L v⟫_ℝ) ubar :=
    ((ha j₀).continuousAt.fun_add (continuousAt_inner_const_right
      (hb j₀).continuousAt m)).fun_neg.div
      (continuousAt_inner_const_right (hb j₀).continuousAt (L v)) hslope₀.ne'
  have hj₀_lt_R : ∀ᶠ u in 𝓝 ubar, (-g j₀ u m) / ⟪b j₀ u, L v⟫_ℝ < R := hcont₀.eventually
    (gt_mem_nhds (by dsimp [g, R, r₀]; rw [← toReal_radialRadius_affine (hm j₀) hslope₀];
                      exact lt_add_one r₀))
  have hj_ge : ∀ j : Fin p, ∀ᶠ u in 𝓝 ubar,
      radialRadius (g j₀) m L u v ≤ radialRadius (g j) m L u v := fun j ↦ by
    by_cases hij : j = j₀
    · subst hij; exact Eventually.of_forall fun _ ↦ le_rfl
    · have hlt_j : radialRadius (g j₀) m L ubar v < radialRadius (g j) m L ubar v := by
        refine lt_of_le_of_ne ?_ fun heq ↦ ?_
        · rw [← hj₀, radialRadius_jointMax_affine hm]
          exact Finset.inf'_le _ (Finset.mem_univ j)
        · exact absurd hcq (Finset.one_lt_card.mpr ⟨j,
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj₀.trans heq⟩, j₀,
            Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩, hij⟩).ne'
      by_cases hslopej : 0 < ⟪b j ubar, L v⟫_ℝ
      · have hcontj : ContinuousAt (fun u ↦ (-g j u m) / ⟪b j u, L v⟫_ℝ) ubar :=
          ((ha j).continuousAt.fun_add (continuousAt_inner_const_right
            (hb j).continuousAt m)).fun_neg.div
            (continuousAt_inner_const_right (hb j).continuousAt (L v)) hslopej.ne'
        have hval_lt : (-g j₀ ubar m) / ⟪b j₀ ubar, L v⟫_ℝ < (-g j ubar m) / ⟪b j ubar, L v⟫_ℝ := by
          dsimp [g]; rw [← toReal_radialRadius_affine (hm j₀) hslope₀,
            ← toReal_radialRadius_affine (hm j) hslopej]
          exact ENNReal.toReal_strict_mono
            ((radialRadius_affine_lt_top_iff (hm j)).mpr hslopej).ne hlt_j
        filter_upwards [hgm_ev, hslope₀_ev, (continuousAt_inner_const_right (hb j).continuousAt
          (L v)).eventually (lt_mem_nhds hslopej), ((hcontj.fun_sub hcont₀).eventually
          (lt_mem_nhds (sub_pos.mpr hval_lt))).mono fun _ hu ↦ sub_pos.mp hu] with
          u hugm hus₀ husj hult
        rw [radialRadius_affine_eq_ofReal (by
            have h0 := hugm j₀
            dsimp [g] at h0
            linarith [hm j₀]) hus₀,
          radialRadius_affine_eq_ofReal (by
            have hj1 := hugm j
            dsimp [g] at hj1
            linarith [hm j]) husj]
        exact ENNReal.ofReal_le_ofReal hult.le
      · let cj : ℝ := -g j ubar m / 2; have hcj : 0 < cj := by dsimp [cj]; linarith [hm j]
        filter_upwards [hgm_ev, hslope₀_ev, hj₀_lt_R, (continuousAt_inner_const_right
          (hb j).continuousAt (L v)).eventually (gt_mem_nhds (lt_of_le_of_lt (not_lt.mp hslopej)
          (div_pos hcj hR_pos)))] with u hugm hus₀ hR₀ husj
        rw [radialRadius_affine_eq_ofReal (by
          have h0 := hugm j₀; dsimp [g] at h0; linarith [hm j₀]) hus₀]
        by_cases hposj : 0 < ⟪b j u, L v⟫_ℝ
        · rw [radialRadius_affine_eq_ofReal (by
            have hj1 := hugm j; dsimp [g] at hj1; linarith [hm j]) hposj]
          have hmul_j : R * ⟪b j u, L v⟫_ℝ < cj := by
            have h1 : ⟪b j u, L v⟫_ℝ * R < cj := (lt_div_iff₀ hR_pos).mp husj
            linarith
          have hj1 : affineConstraint (a j) (b j) u m < -cj := by
            have hj1' := hugm j
            simpa [g, cj] using hj1'
          have hcj_le : R ≤ cj / ⟪b j u, L v⟫_ℝ := (le_div_iff₀ hposj).mpr hmul_j.le
          have hdiv_le : cj / ⟪b j u, L v⟫_ℝ ≤
              (-affineConstraint (a j) (b j) u m) / ⟪b j u, L v⟫_ℝ :=
            div_le_div_of_nonneg_right (by linarith) hposj.le
          exact ENNReal.ofReal_le_ofReal (hR₀.le.trans (hcj_le.trans hdiv_le))
        · rw [radialRadius_affine_eq_top (by
            have hj1 := hugm j; dsimp [g] at hj1; linarith [hm j]) (not_lt.mp hposj)]
          exact le_top
  filter_upwards [hgm_ev, eventually_all.mpr hj_ge] with u hugm hle_all
  rw [radialRadius_jointMax_affine (fun j ↦ by
    have hj1 := hugm j; dsimp [g] at hj1; linarith [hm j])]
  exact le_antisymm (Finset.inf'_le _ (Finset.mem_univ j₀)) (Finset.le_inf' _ _ fun j _ ↦ hle_all j)

/-- On an infinite ray $\rho(\bar{u}, v) = \infty$, $u \mapsto F_\chi(\rho(u, v))$ is Fréchet
differentiable at $\bar{u}$ with zero derivative, and every branch term vanishes. -/
theorem hasFDerivAt_chiCDFExt_radialRadius_jointMax_of_top [NeZero n] [NeZero p]
    {a : Fin p → U → ℝ} {b : Fin p → U → EuclideanSpace ℝ (Fin n)} {m : EuclideanSpace ℝ (Fin n)}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} {ubar : U}
    {v : EuclideanSpace ℝ (Fin n)}
    (ha : ∀ j : Fin p, ContDiffAt ℝ 1 (a j) ubar) (hb : ∀ j : Fin p, ContDiffAt ℝ 1 (b j) ubar)
    (hm : ∀ j : Fin p, affineConstraint (a j) (b j) ubar m < 0)
    (htop : radialRadius (jointMaxConstraint fun j ↦ affineConstraint (a j) (b j))
      m L ubar v = ⊤) :
    HasFDerivAt (fun u : U ↦ chiCDFExt n (radialRadius
      (jointMaxConstraint fun j ↦ affineConstraint (a j) (b j)) m L u v))
      (0 : U →L[ℝ] ℝ) ubar ∧
      ∀ j : Fin p, radialDerivTerm n (affineConstraint (a j) (b j)) m L ubar v = 0 := by
  let g := fun j ↦ affineConstraint (a j) (b j); let gMax := jointMaxConstraint g
  have hj_top : ∀ j : Fin p, radialRadius (g j) m L ubar v = ⊤ := fun j ↦ top_le_iff.mp
    (htop ▸ (radialRadius_jointMax_affine hm v ▸ Finset.inf'_le _ (Finset.mem_univ j)))
  have hterm0 : ∀ j : Fin p, radialDerivTerm n (g j) m L ubar v = 0 :=
    fun j ↦ radialDerivTerm_eq_zero_of_eq_top (hj_top j)
  have hterm_o : ∀ j : Fin p,
      (fun y : U ↦ 1 - chiCDFExt n (radialRadius (g j) m L (ubar + y) v)) =o[𝓝 (0 : U)]
        fun y : U ↦ y := fun j ↦ by
    have hd := hasFDerivAt_chiCDFExt_radialRadius_single (L := L) (v := v) (ha j) (hb j) (hm j)
    rw [hterm0 j] at hd
    have hneg := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hd).neg_left
    refine hneg.congr' (Eventually.of_forall fun y ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    simp [g, hj_top j]
  have hsum_o : (fun y : U ↦ ∑ j : Fin p,
      (1 - chiCDFExt n (radialRadius (g j) m L (ubar + y) v))) =o[𝓝 (0 : U)] fun y : U ↦ y := by
    have hsum := Asymptotics.IsLittleO.sum (s := (Finset.univ : Finset (Fin p)))
      fun j _ ↦ hterm_o j
    exact hsum.congr_left fun y ↦ Finset.sum_apply y Finset.univ
      (fun j (y : U) ↦ 1 - chiCDFExt n (radialRadius (g j) m L (ubar + y) v))
  have hbound : ∀ᶠ y in 𝓝 (0 : U),
      ‖chiCDFExt n (radialRadius gMax m L (ubar + y) v) -
          chiCDFExt n (radialRadius gMax m L ubar v) - (0 : U →L[ℝ] ℝ) y‖ ≤
        ‖∑ j : Fin p, (1 - chiCDFExt n (radialRadius (g j) m L (ubar + y) v))‖ := by
    have ht_add : Tendsto (fun y : U ↦ ubar + y) (𝓝 0) (𝓝 ubar) := by
      have hc : ContinuousAt (fun y : U ↦ ubar + y) 0 := continuousAt_const.add continuousAt_id
      simpa [add_zero] using hc.tendsto
    filter_upwards [ht_add.eventually (eventually_all.mpr fun j ↦
      ((ha j).continuousAt.fun_add (continuousAt_inner_const_right
        (hb j).continuousAt m)).eventually (gt_mem_nhds (hm j)))] with y hy
    have hgmax_top : radialRadius gMax m L ubar v = ⊤ := htop
    simp only [hgmax_top, chiCDFExt_top, zero_apply, sub_zero, Real.norm_eq_abs]
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (chiCDFExt_le_one _)),
      show chiCDFExt n (radialRadius gMax m L (ubar + y) v) = Finset.univ.inf' Finset.univ_nonempty
        (fun j ↦ chiCDFExt n (radialRadius (g j) m L (ubar + y) v)) by
        rw [radialRadius_jointMax_affine hy, chiCDFExt_inf']]
    obtain ⟨j₁, _, hj₁⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun j ↦ chiCDFExt n (radialRadius (g j) m L (ubar + y) v))
    rw [hj₁]
    exact (Finset.single_le_sum (f := fun j ↦ 1 - chiCDFExt n (radialRadius (g j) m L (ubar + y) v))
      (fun j _ ↦ sub_nonneg.mpr (chiCDFExt_le_one _)) (Finset.mem_univ j₁)).trans (le_abs_self _)
  exact ⟨hasFDerivAt_iff_isLittleO_nhds_zero.mpr ((Asymptotics.IsBigO.of_bound 1 (hbound.mono
    fun _ hy ↦ by simpa only [one_mul, norm_norm] using hy)).trans_isLittleO hsum_o), hterm0⟩

/-- **Derivative formula for the SRD approximation** (`HasFDerivAt` form). -/
theorem derivFormula_hasFDerivAt [NeZero n] [NeZero p]
    {a : Fin p → U → ℝ} {b : Fin p → U → EuclideanSpace ℝ (Fin n)} {m : EuclideanSpace ℝ (Fin n)}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} {ubar : U}
    {v : Fin N → EuclideanSpace ℝ (Fin n)}
    (ha : ∀ j : Fin p, ContDiffAt ℝ 1 (a j) ubar) (hb : ∀ j : Fin p, ContDiffAt ℝ 1 (b j) ubar)
    (hm : ∀ j : Fin p, affineConstraint (a j) (b j) ubar m < 0)
    (hcq : SatisfiesSampleCQ (fun j ↦ affineConstraint (a j) (b j)) m L ubar v)
    (j_sel : Fin N → Fin p)
    (hj_sel : ∀ i : Fin N,
      radialRadius (jointMaxConstraint fun j ↦ affineConstraint (a j) (b j)) m L ubar (v i) =
        radialRadius (affineConstraint (a (j_sel i)) (b (j_sel i))) m L ubar (v i)) :
    HasFDerivAt (srdApprox n (jointMaxConstraint fun j ↦ affineConstraint (a j) (b j)) m L v)
      ((N : ℝ)⁻¹ • ∑ i : Fin N,
        radialDerivTerm n (affineConstraint (a (j_sel i)) (b (j_sel i))) m L ubar (v i)) ubar := by
  let g := fun j ↦ affineConstraint (a j) (b j); let gMax := jointMaxConstraint g
  refine (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ ?_).const_mul (N : ℝ)⁻¹
  by_cases htop : radialRadius gMax m L ubar (v i) = ⊤
  · obtain ⟨hfd, hzero⟩ := hasFDerivAt_chiCDFExt_radialRadius_jointMax_of_top ha hb hm htop
    simpa [hzero (j_sel i)] using hfd
  · have hlt := lt_top_iff_ne_top.mpr htop
    exact (hasFDerivAt_chiCDFExt_radialRadius_single (ha (j_sel i)) (hb (j_sel i))
      (hm (j_sel i))).congr_of_eventuallyEq ((eventuallyEq_radialRadius_jointMax_of_unique
        ha hb hm hlt (hcq i hlt) (hj_sel i)).mono fun u hu ↦ congrArg (chiCDFExt n) hu)

/-- Explicit expanded gradient formula matching `\eqref{gradform}`. -/
theorem derivFormula_hasFDerivAt_explicit [NeZero n] [NeZero p]
    {a : Fin p → U → ℝ} {b : Fin p → U → EuclideanSpace ℝ (Fin n)} {m : EuclideanSpace ℝ (Fin n)}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} {ubar : U}
    {v : Fin N → EuclideanSpace ℝ (Fin n)}
    (ha : ∀ j : Fin p, ContDiffAt ℝ 1 (a j) ubar) (hb : ∀ j : Fin p, ContDiffAt ℝ 1 (b j) ubar)
    (hm : ∀ j : Fin p, affineConstraint (a j) (b j) ubar m < 0)
    (hcq : SatisfiesSampleCQ (fun j ↦ affineConstraint (a j) (b j)) m L ubar v)
    (j_sel : Fin N → Fin p)
    (hj_sel : ∀ i : Fin N,
      radialRadius (jointMaxConstraint fun j ↦ affineConstraint (a j) (b j)) m L ubar (v i) =
        radialRadius (affineConstraint (a (j_sel i)) (b (j_sel i))) m L ubar (v i)) :
    HasFDerivAt (srdApprox n (jointMaxConstraint fun j ↦ affineConstraint (a j) (b j)) m L v)
      (-(N : ℝ)⁻¹ • ∑ i : Fin N,
        (chiPDFExt n
            (radialRadius (affineConstraint (a (j_sel i)) (b (j_sel i))) m L ubar (v i)) /
          ⟪gradient (affineConstraint (a (j_sel i)) (b (j_sel i)) ubar)
              (m + (radialRadius (affineConstraint (a (j_sel i)) (b (j_sel i)))
                m L ubar (v i)).toReal • L (v i)),
            L (v i)⟫_ℝ) •
          fderiv ℝ (fun u' ↦ affineConstraint (a (j_sel i)) (b (j_sel i)) u'
            (m + (radialRadius (affineConstraint (a (j_sel i)) (b (j_sel i)))
              m L ubar (v i)).toReal • L (v i))) ubar) ubar := by
  convert derivFormula_hasFDerivAt ha hb hm hcq j_sel hj_sel using 1
  simp only [radialDerivTerm_def, neg_smul, Finset.sum_neg_distrib, smul_neg]

/-- **Continuous differentiability (`ContDiffAt ℝ 1`) of the SRD approximation** under the sharp
local regularity condition on $\infty$-rays. -/
theorem derivFormula_contDiffAt [NeZero n] [NeZero p]
    {a : Fin p → U → ℝ} {b : Fin p → U → EuclideanSpace ℝ (Fin n)} {m : EuclideanSpace ℝ (Fin n)}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} {ubar : U}
    {v : Fin N → EuclideanSpace ℝ (Fin n)}
    (ha : ∀ j : Fin p, ContDiffAt ℝ 1 (a j) ubar) (hb : ∀ j : Fin p, ContDiffAt ℝ 1 (b j) ubar)
    (hm : ∀ j : Fin p, affineConstraint (a j) (b j) ubar m < 0)
    (hcq : SatisfiesSampleCQ (fun j ↦ affineConstraint (a j) (b j)) m L ubar v)
    (hreg : ∀ i : Fin N,
      radialRadius (jointMaxConstraint fun j ↦ affineConstraint (a j) (b j)) m L ubar (v i) = ⊤ →
        (∀ j : Fin p, ⟪b j ubar, L (v i)⟫_ℝ < 0) ∨
        (∀ j : Fin p, ∀ᶠ u in 𝓝 ubar, b j u = b j ubar) ∨ p = 1)
    (j_sel : Fin N → Fin p)
    (hj_sel : ∀ i : Fin N,
      radialRadius (jointMaxConstraint fun j ↦ affineConstraint (a j) (b j)) m L ubar (v i) =
        radialRadius (affineConstraint (a (j_sel i)) (b (j_sel i))) m L ubar (v i)) :
    ContDiffAt ℝ 1
        (srdApprox n (jointMaxConstraint fun j ↦ affineConstraint (a j) (b j)) m L v) ubar ∧
      HasFDerivAt (srdApprox n (jointMaxConstraint fun j ↦ affineConstraint (a j) (b j)) m L v)
        ((N : ℝ)⁻¹ • ∑ i : Fin N,
          radialDerivTerm n (affineConstraint (a (j_sel i)) (b (j_sel i))) m L ubar (v i))
        ubar := by
  refine ⟨contDiffAt_const.mul (ContDiffAt.sum fun i _ ↦ ?_),
    derivFormula_hasFDerivAt ha hb hm hcq j_sel hj_sel⟩
  let g := fun j ↦ affineConstraint (a j) (b j); let gMax := jointMaxConstraint g
  by_cases htop : radialRadius gMax m L ubar (v i) = ⊤
  · have hgm_ev : ∀ᶠ u in 𝓝 ubar, ∀ j : Fin p, g j u m < 0 := eventually_all.mpr fun j ↦
      ((ha j).continuousAt.fun_add
        (continuousAt_inner_const_right (hb j).continuousAt m)).eventually (gt_mem_nhds (hm j))
    have hslope_le : ∀ j : Fin p, ⟪b j ubar, L (v i)⟫_ℝ ≤ 0 := fun j ↦ not_lt.mp fun hgt ↦
      absurd ((top_le_iff.mp (htop ▸ radialRadius_jointMax_affine hm (v i) ▸
        Finset.inf'_le _ (Finset.mem_univ j))) ▸ (radialRadius_affine_lt_top_iff (hm j)).mpr hgt)
        (lt_irrefl ⊤)
    rcases hreg i htop with hstrict | hconst | hp1
    · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hgm_ev, eventually_all.mpr fun j ↦ (continuousAt_inner_const_right
        (hb j).continuousAt (L (v i))).eventually (gt_mem_nhds (hstrict j))] with u hum hus
      rw [radialRadius_jointMax_affine hum, show (Finset.univ.inf' Finset.univ_nonempty
        fun j ↦ radialRadius (g j) m L u (v i)) = ⊤ from top_le_iff.mp (Finset.le_inf' _ _
          fun j _ ↦ (radialRadius_affine_eq_top (hum j) (hus j).le).ge), chiCDFExt_top]
    · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hgm_ev, eventually_all.mpr hconst] with u hum hub
      rw [radialRadius_jointMax_affine hum, show (Finset.univ.inf' Finset.univ_nonempty
        fun j ↦ radialRadius (g j) m L u (v i)) = ⊤ from top_le_iff.mp (Finset.le_inf' _ _
          fun j _ ↦ (radialRadius_affine_eq_top (hum j) (hub j ▸ hslope_le j)).ge), chiCDFExt_top]
    · have : Subsingleton (Fin p) := by rw [hp1]; infer_instance
      refine (contDiffAt_chiCDFExt_radialRadius_single (L := L) (v := v i)
        (ha (j_sel i)) (hb (j_sel i)) (hm (j_sel i))).congr_of_eventuallyEq
        (hgm_ev.mono fun u hum ↦ by
          dsimp only [gMax]
          rw [radialRadius_jointMax_affine hum]; congr 1
          exact le_antisymm (Finset.inf'_le _ (Finset.mem_univ (j_sel i)))
            (Finset.le_inf' _ _ fun j _ ↦ by rw [Subsingleton.elim j (j_sel i)]))
  · have hlt := lt_top_iff_ne_top.mpr htop
    exact (contDiffAt_chiCDFExt_radialRadius_single (ha (j_sel i)) (hb (j_sel i))
      (hm (j_sel i))).congr_of_eventuallyEq ((eventuallyEq_radialRadius_jointMax_of_unique
        ha hb hm hlt (hcq i hlt) (hj_sel i)).mono fun u hu ↦ congrArg (chiCDFExt n) hu)

/-- **Jointly continuous affine specialization of the derivative formula**: when $g_j(u, z) =
c_j + \ell_j(u) + \langle \beta_j, z\rangle$ is jointly continuous affine, $\tilde\varphi$ is
unconditionally $C^1$ (`ContDiffAt ℝ 1`) at $\bar{u}$. -/
theorem derivFormula_contDiffAt_of_jointAffine [NeZero n] [NeZero p]
    {c₀ : Fin p → ℝ} {ℓ : Fin p → U →L[ℝ] ℝ} {β : Fin p → EuclideanSpace ℝ (Fin n)}
    {m : EuclideanSpace ℝ (Fin n)} {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {ubar : U} {v : Fin N → EuclideanSpace ℝ (Fin n)}
    (hm : ∀ j : Fin p, affineConstraint (fun u ↦ c₀ j + ℓ j u) (fun _ ↦ β j) ubar m < 0)
    (hcq : SatisfiesSampleCQ (fun j ↦ affineConstraint (fun u ↦ c₀ j + ℓ j u) (fun _ ↦ β j))
      m L ubar v)
    (j_sel : Fin N → Fin p)
    (hj_sel : ∀ i : Fin N,
      radialRadius (jointMaxConstraint
        fun j ↦ affineConstraint (fun u ↦ c₀ j + ℓ j u) (fun _ ↦ β j)) m L ubar (v i) =
      radialRadius (affineConstraint (fun u ↦ c₀ (j_sel i) + ℓ (j_sel i) u)
        (fun _ ↦ β (j_sel i))) m L ubar (v i)) :
    ContDiffAt ℝ 1 (srdApprox n (jointMaxConstraint
        fun j ↦ affineConstraint (fun u ↦ c₀ j + ℓ j u) (fun _ ↦ β j)) m L v) ubar ∧
      HasFDerivAt (srdApprox n (jointMaxConstraint
          fun j ↦ affineConstraint (fun u ↦ c₀ j + ℓ j u) (fun _ ↦ β j)) m L v)
        ((N : ℝ)⁻¹ • ∑ i : Fin N,
          radialDerivTerm n (affineConstraint (fun u ↦ c₀ (j_sel i) + ℓ (j_sel i) u)
            (fun _ ↦ β (j_sel i))) m L ubar (v i)) ubar :=
  derivFormula_contDiffAt (fun j ↦ (contDiff_const.add (ℓ j).contDiff).contDiffAt)
    (fun _ ↦ contDiff_const.contDiffAt) hm hcq
    (fun _ _ ↦ Or.inr (Or.inl fun _ ↦ Eventually.of_forall fun _ ↦ rfl)) j_sel hj_sel

/-- **Boundary kink counterexample for $C^1$-in-$u$, affine-in-$z$ constraints**: on
$U = \mathbb{R}^2$, $n = 1$, $p = 2$, $N = 1$, $g_0((t, s), z) = -1 + t z_0$ and
$g_1((t, s), z) = -(1 + s) + t z_0$ satisfy all Slater, smoothness, and CQ assumptions at $0$,
yet $\tilde\varphi$ fails to be differentiable at $(t, 0)$ for $t \in (0, 1)$, hence is not
$C^1$ at $0$ (though Fréchet differentiable at $0$). -/
theorem exists_not_contDiffAt_srdApprox_of_affineInZ :
    ∃ (a : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (b : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1))
      (m : EuclideanSpace ℝ (Fin 1)) (L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))
      (v : Fin 1 → EuclideanSpace ℝ (Fin 1)),
      (∀ j : Fin 2, ContDiff ℝ ⊤ (a j)) ∧ (∀ j : Fin 2, ContDiff ℝ ⊤ (b j)) ∧
      (∀ j : Fin 2, affineConstraint (a j) (b j) 0 m < 0) ∧
      SatisfiesSampleCQ (fun j ↦ affineConstraint (a j) (b j)) m L 0 v ∧
      HasFDerivAt (srdApprox 1 (jointMaxConstraint fun j ↦ affineConstraint (a j) (b j)) m L v)
        (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 ∧
      ¬ ContDiffAt ℝ 1
        (srdApprox 1 (jointMaxConstraint fun j ↦ affineConstraint (a j) (b j)) m L v) 0 := by
  let a : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun j u ↦ if j = 0 then -1 else -(1 + u 1)
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let b : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) := fun _ u ↦ (u 0) • e₀
  let m : EuclideanSpace ℝ (Fin 1) := 0; let v : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ e₀
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) := ContinuousLinearMap.id ℝ _
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).toContinuousLinearMap
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) 1).toContinuousLinearMap
  have ha_cd : ∀ j : Fin 2, ContDiff ℝ ⊤ (a j) := fun j ↦ by
    fin_cases j
    · exact contDiff_const
    · simpa [a, p1] using (contDiff_const.add p1.contDiff).neg
  have hb_cd : ∀ j : Fin 2, ContDiff ℝ ⊤ (b j) := fun _ ↦ by
    change ContDiff ℝ ⊤ (fun u : EuclideanSpace ℝ (Fin 2) ↦ p0 u • e₀)
    exact p0.contDiff.smul contDiff_const
  have hslater : ∀ j : Fin 2, affineConstraint (a j) (b j) 0 m < 0 := fun j ↦ by
    fin_cases j <;> simp [a, b, m, affineConstraint]
  have htop0 : radialRadius (jointMaxConstraint fun j ↦ affineConstraint (a j) (b j))
      m L 0 (v 0) = ⊤ := by
    rw [radialRadius_jointMax_affine hslater]; exact top_le_iff.mp (Finset.le_inf' _ _ fun j _ ↦ by
      fin_cases j <;> simp [radialRadius_affine_eq_top (hslater _) (by simp [b])])
  have hcq : SatisfiesSampleCQ (fun j ↦ affineConstraint (a j) (b j)) m L 0 v := fun i hi ↦ by
    fin_cases i; exact absurd (htop0 ▸ hi) (lt_irrefl ⊤)
  have hfd0 : HasFDerivAt
      (srdApprox 1 (jointMaxConstraint fun j ↦ affineConstraint (a j) (b j)) m L v)
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
    simpa [radialDerivTerm_eq_zero_of_eq_top (radialRadius_affine_eq_top (hslater 0) (by simp [b]))]
      using derivFormula_hasFDerivAt (fun j ↦ ((ha_cd j).of_le le_top).contDiffAt)
        (fun j ↦ ((hb_cd j).of_le le_top).contDiffAt)
        hslater hcq (fun _ ↦ 0) fun i ↦ by
          fin_cases i; rw [htop0, radialRadius_affine_eq_top (hslater 0) (by simp [b])]
  refine ⟨a, b, m, L, v, ha_cd, hb_cd, hslater, hcq, hfd0, fun hcd ↦ ?_⟩
  let f := srdApprox 1 (jointMaxConstraint fun j ↦ affineConstraint (a j) (b j)) m L v
  obtain ⟨δ, _, hball_diff⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hcd.eventually (by simp)).mono fun _ hu ↦ hu.differentiableAt one_ne_zero)
  let t : ℝ := min (δ / 2) (1 / 2); have ht_pos : 0 < t := lt_min (by positivity) (by norm_num)
  let u_t : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, 0]
  have hu_t_mem : u_t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ := by
    rw [Metric.mem_ball, dist_zero_right]
    have hsq : ‖u_t‖ ^ 2 = t ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]; simp [u_t, Fin.sum_univ_two]
    exact lt_of_le_of_lt (by nlinarith [norm_nonneg u_t])
      (lt_of_le_of_lt (min_le_left _ _) (by linarith))
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ u_t + s • EuclideanSpace.single 1 1
  have hγ_d : HasDerivAt γ (EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 2) 1) 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ u_t + s • EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 2) 1)
        ((1 : ℝ) • EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 2) 1) 0 :=
      ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 2) 1)).const_add u_t
    simpa [γ] using h1
  have hfγ_diff : DifferentiableAt ℝ (f ∘ γ) 0 := by
    have h1 := (hball_diff u_t hu_t_mem).hasFDerivAt
    have hγ0 : γ 0 = u_t := by simp [γ]
    rw [← hγ0] at h1
    exact (h1.comp_hasDerivAt 0 hγ_d).differentiableAt
  have he₀ : ⟪e₀, e₀⟫_ℝ = 1 := by simp [e₀]
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by simpa [real_inner_self_eq_norm_sq] using he₀
    nlinarith [norm_nonneg e₀]
  have hf_val : ∀ s : ℝ, -1 / 2 < s →
      f (γ s) = TauCeti.regularizedGamma ((1 : ℝ) / 2) ((min 1 (1 + s) / t) ^ 2 / 2) :=
    fun s hs ↦ by
    have hu0 : (γ s) 0 = t := by simp [γ, u_t, PiLp.add_apply, PiLp.smul_apply]
    have hu1 : (γ s) 1 = s := by simp [γ, u_t, PiLp.add_apply, PiLp.smul_apply]
    have hms : ∀ j : Fin 2, affineConstraint (a j) (b j) (γ s) m < 0 := fun j ↦ by
      fin_cases j <;> [simp [a, b, m, affineConstraint];
        (simp [a, b, m, affineConstraint, hu1]; linarith)]
    have hsl : ∀ j : Fin 2, 0 < ⟪b j (γ s), L (v 0)⟫_ℝ := fun _ ↦ by
      simpa [b, L, v, hu0, inner_smul_left, he₀_norm] using ht_pos
    have hr0 : radialRadius (affineConstraint (a 0) (b 0)) m L (γ s) (v 0) =
        ENNReal.ofReal (1 / t) := by
      rw [radialRadius_affine_eq_ofReal (hms 0) (hsl 0)]
      simp [a, b, m, L, v, affineConstraint, hu0, inner_smul_left, he₀_norm]
    have hr1 : radialRadius (affineConstraint (a 1) (b 1)) m L (γ s) (v 0) =
        ENNReal.ofReal ((1 + s) / t) := by
      rw [radialRadius_affine_eq_ofReal (hms 1) (hsl 1)]
      simp [a, b, m, L, v, affineConstraint, hu0, hu1, inner_smul_left, he₀_norm]
    have hr_j : radialRadius (jointMaxConstraint fun j ↦ affineConstraint (a j) (b j))
        m L (γ s) (v 0) = ENNReal.ofReal (min 1 (1 + s) / t) := by
      rw [radialRadius_jointMax_affine hms]
      have h0_le : Finset.univ.inf' Finset.univ_nonempty
          (fun j ↦ radialRadius (affineConstraint (a j) (b j)) m L (γ s) (v 0)) ≤
          ENNReal.ofReal (1 / t) :=
        (Finset.inf'_le (fun j : Fin 2 ↦
          radialRadius (affineConstraint (a j) (b j)) m L (γ s) (v 0)) (Finset.mem_univ 0)).trans_eq
          hr0
      have h1_le : Finset.univ.inf' Finset.univ_nonempty
          (fun j ↦ radialRadius (affineConstraint (a j) (b j)) m L (γ s) (v 0)) ≤
          ENNReal.ofReal ((1 + s) / t) :=
        (Finset.inf'_le (fun j : Fin 2 ↦
          radialRadius (affineConstraint (a j) (b j)) m L (γ s) (v 0)) (Finset.mem_univ 1)).trans_eq
          hr1
      refine le_antisymm ((le_min h0_le h1_le).trans_eq (by
        rw [← ENNReal.ofReal_min, min_div_div_right ht_pos.le])) (Finset.le_inf' _ _ fun j _ ↦ ?_)
      fin_cases j
      · exact (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (min_le_left _ _)
          ht_pos.le)).trans_eq hr0.symm
      · exact (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (min_le_right _ _)
          ht_pos.le)).trans_eq hr1.symm
    simp only [f, srdApprox_def, Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one]
    rw [hr_j, chiCDFExt_ofReal (div_nonneg (le_min zero_le_one (by linarith)) ht_pos.le)]
    norm_num
  have hright : HasDerivWithinAt (f ∘ γ) 0 (Ici 0) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Ici 0) _).congr_of_eventuallyEq
      (Eventually.mono self_mem_nhdsWithin fun s (hs : 0 ≤ s) ↦ by
        simp only [Function.comp_apply]; rw [hf_val s (by linarith), min_eq_left (by linarith)])
      (by simp [hf_val 0 (by norm_num)])
  have hleft : HasDerivWithinAt (f ∘ γ)
      (TauCeti.Probability.chiPDFReal 1 1 (1 / t) * (1 / t)) (Iic 0) 0 := by
    let φ : ℝ → ℝ := fun s ↦ TauCeti.regularizedGamma ((1 : ℝ) / 2) (((1 + s) / t) ^ 2 / 2)
    have hφ_d : HasDerivAt φ (TauCeti.Probability.chiPDFReal 1 1 (1 / t) * (1 / t)) 0 := by
      have h_lin : HasDerivAt (fun s : ℝ ↦ (1 + s) / t) (1 / t) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).div_const t
      have h_outer : HasDerivAt (fun x : ℝ ↦ TauCeti.regularizedGamma ((1 : ℝ) / 2) (x ^ 2 / 2))
          (TauCeti.Probability.chiPDFReal 1 1 (1 / t)) ((1 + 0) / t) := by
        simpa using hasDerivAt_regularizedGamma_half_sq_div_two (n := 1) (div_pos one_pos ht_pos)
      change HasDerivAt ((fun x : ℝ ↦ TauCeti.regularizedGamma ((1 : ℝ) / 2) (x ^ 2 / 2)) ∘
        fun s : ℝ ↦ (1 + s) / t) (TauCeti.Probability.chiPDFReal 1 1 (1 / t) * (1 / t)) 0
      exact h_outer.comp (0 : ℝ) h_lin
    exact hφ_d.hasDerivWithinAt.congr_of_eventuallyEq (by
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds (by norm_num : (0 : ℝ) ∈
        Ioo (-1 / 2) 1)), self_mem_nhdsWithin] with s hs (_ : s ≤ 0)
      simp only [Function.comp_apply, φ]; rw [hf_val s hs.1, min_eq_right (by linarith)])
      (by simp [φ, hf_val 0 (by norm_num)])
  have hdeq : (0 : ℝ) = TauCeti.Probability.chiPDFReal 1 1 (1 / t) * (1 / t) := by
    have h0 := (hasDerivWithinAt_iff_hasFDerivWithinAt.mp hright).fderivWithin
      (uniqueDiffWithinAt_Ici (0 : ℝ))
    have h0' := (hasDerivWithinAt_iff_hasFDerivWithinAt.mp
      hfγ_diff.hasDerivAt.hasDerivWithinAt).fderivWithin (uniqueDiffWithinAt_Ici (0 : ℝ))
    have h1 := (hasDerivWithinAt_iff_hasFDerivWithinAt.mp hleft).fderivWithin
      (uniqueDiffWithinAt_Iic (0 : ℝ))
    have h1' := (hasDerivWithinAt_iff_hasFDerivWithinAt.mp
      hfγ_diff.hasDerivAt.hasDerivWithinAt).fderivWithin (uniqueDiffWithinAt_Iic (0 : ℝ))
    have h01 := h0.symm.trans h0'
    have h11 := h1.symm.trans h1'
    have h2 : ContinuousLinearMap.toSpanSingleton ℝ (0 : ℝ) =
        ContinuousLinearMap.toSpanSingleton ℝ
          (TauCeti.Probability.chiPDFReal 1 1 (1 / t) * (1 / t)) :=
      h01.trans h11.symm
    have h3 := ContinuousLinearMap.ext_iff.mp h2 1
    simpa using h3
  have hpos : 0 < TauCeti.Probability.chiPDFReal 1 1 (1 / t) * (1 / t) := mul_pos
    ((TauCeti.Probability.chiPDFReal_pos_iff (hk := one_pos) (hs := one_pos)).mpr
      (div_pos one_pos ht_pos)) (div_pos one_pos ht_pos)
  linarith

end JointDerivative

end Papers.arxiv_2412_05125

end
