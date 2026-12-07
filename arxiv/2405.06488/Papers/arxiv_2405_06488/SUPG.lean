module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Novo, Eduardo Terrés, "Can Neural
   Networks learn Finite Elements?", arXiv:2405.06488 (v2), https://arxiv.org/abs/2405.06488.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06488.FiniteElement
public import PaperLib.NumericalAnalysis.FiniteElement.Galerkin

import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Streamline-Upwind Petrov–Galerkin (SUPG) Stabilization on the Unit Interval

This module formalizes the Brooks–Hughes SUPG stabilized linear finite element approximation
`u_h^s ∈ V_h` and the associated upwind tridiagonal linear system `A^{SUPG} u = f^{SUPG}` on
a strict subdivision `0 = x_0 < x_1 < ... < x_N = 1` from Novo and Terrés (`arXiv:2405.06488v2`),
together with uniform-mesh equivalence and non-uniform-mesh comparison against the upwind-Galerkin
system under standard Lean axioms.

## Main declarations

- **SUPG variational formulation**: `supgParam`, `cellGradInnerBilin`, `supgBilin`,
  `cellGradFunctional`, `supgRhsFunctional`, `isCoercive_supgBilin`, `IsSupgFESolution`,
  `supgFESolution`, `existsUnique_isSupgFESolution`, `supgCoeffVec`, `supgFEFun`.
- **Upwind tridiagonal matrix & assembly**: `upwindConvectionMatrix`, `supgSystemMatrix`,
  `supgLoadVector`, `supgBilin_nodalHatH10`, `supgRhsFunctional_nodalHatH10`,
  `isSupgFESolution_nodalHatExpansionH10_iff`, `dotProduct_upwindConvectionMatrix_mulVec_nonneg`,
  `isUnit_supgSystemMatrix`, `supgSystemMatrix_mulVec_supgCoeffVec`,
  `existsUnique_mulVec_supgSystemMatrix_eq_supgLoadVector`.
- **Upwind-Galerkin bridge & non-uniform discrepancy**: `supgLoadVector_uniformPartition`,
  `upwindGalerkinCoeffVec`, `upwindGalerkinFEFun`,
  `upwindGalerkinCoeffVec_uniformPartition_eq_supgCoeffVec`,
  `upwindGalerkinFEFun_uniformPartition_eq_supgFEFun`, `nonuniformPartitionTwo`,
  `supgLoadVector_nonuniformTwo_ne_loadVector`,
  `supgCoeffVec_nonuniformTwo_ne_upwindGalerkinCoeffVec`.

## Source correspondence

From `NN_fem_v_final_3.tex` (`arXiv:2405.06488v2`):
- SUPG stabilization and upwind linear system (lines 108–109, 245–253): `supgParam`, `supgBilin`,
  `supgRhsFunctional`, `IsSupgFESolution`, `upwindConvectionMatrix`, `supgSystemMatrix`,
  `supgLoadVector`, `supgFESolution`, `supgCoeffVec`, `supgSystemMatrix_mulVec_supgCoeffVec`,
  `supgLoadVector_uniformPartition`.

## Formalization Notes

- For a non-uniform mesh (`h_{i-1} ≠ h_i`), the SUPG right-hand side assembled with consistent
  residual stabilization `δ_k = h_k / 2` evaluates on `φ_i` to `h_{i-1}` (`supgLoadVector`),
  whereas replacing `C` by the upwind matrix in `\eqref{cost_2}` preserves the standard Galerkin
  load `(h_{i-1} + h_i) / 2` (`loadVector`); these two vectors and their linear-system solutions
  coincide on `uniformPartition N` (`supgLoadVector_uniformPartition`,
  `upwindGalerkinCoeffVec_uniformPartition_eq_supgCoeffVec`) and differ on non-uniform partitions
  such as `![0, 1/3, 1]` (`supgLoadVector_nonuniformTwo_ne_loadVector`).
-/

public section

noncomputable section

namespace Papers.arxiv_2405_06488

open MeasureTheory Set Filter TopologicalSpace intervalIntegral
open scoped ENNReal NNReal Gradient InnerProductSpace Topology Matrix

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup
  TauCeti.W1p0.instInnerProductSpace

local instance instIsFiniteMeasureRestrictUnitOpenIntervalSUPG :
    IsFiniteMeasure (volume.restrict (unitOpenInterval : Set ℝ)) :=
  Real.isFiniteMeasure_restrict_Ioo 0 1

/-! ### 1. Brooks–Hughes SUPG Bilinear Form and Linear Functional -/

section SUPG

/-- Cellwise Brooks–Hughes SUPG stabilization parameter `δ_k = h_k / 2` on
`(x k.castSucc, x k.succ)`. -/
def supgParam {N : ℕ} (x : Fin (N + 1) → ℝ) (k : Fin N) : ℝ := meshStep x k / 2

theorem supgParam_def {N : ℕ} (x : Fin (N + 1) → ℝ) :
    supgParam x = fun k : Fin N ↦ meshStep x k / 2 := by rfl

@[simp, grind =]
theorem supgParam_apply {N : ℕ} (x : Fin (N + 1) → ℝ) (k : Fin N) :
    supgParam x k = meshStep x k / 2 := by rfl

private lemma cellGrad_integrableOn {N : ℕ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (k : Fin N) (u v : H10UnitInterval) :
    IntegrableOn (fun t ↦ h10GradL u t * h10GradL v t)
      (Ioo (x k.castSucc) (x k.succ)) volume := by
  have hsub : Ioo (x k.castSucc) (x k.succ) ⊆ (unitOpenInterval : Set ℝ) := by
    rw [coe_unitOpenInterval]
    exact Ioo_subset_Ioo (hx.isIntervalSubdivision.mem_Icc k.castSucc).1
      (hx.isIntervalSubdivision.mem_Icc k.succ).2
  have hint : IntegrableOn (fun t ↦ h10GradL u t * h10GradL v t)
      (unitOpenInterval : Set ℝ) volume :=
    ((Lp.memLp (h10GradL v)).integrable_mul (Lp.memLp (h10GradL u))).congr
      (Eventually.of_forall fun t ↦ mul_comm _ _)
  exact hint.mono_set hsub

private lemma cellGrad_intervalIntegrable {N : ℕ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (k : Fin N) (u v : H10UnitInterval) :
    IntervalIntegrable (fun t ↦ h10GradL u t * h10GradL v t) volume (x k.castSucc) (x k.succ) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le (hx.apply_castSucc_lt_succ k).le).mpr
    (cellGrad_integrableOn hx k u v)

private lemma cellGrad_integral_abs_le {N : ℕ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (k : Fin N) (u v : H10UnitInterval) :
    |∫ t in x k.castSucc..x k.succ, h10GradL u t * h10GradL v t| ≤ ‖u‖ * ‖v‖ := by
  have hle : x k.castSucc ≤ x k.succ := (hx.apply_castSucc_lt_succ k).le
  have hsub : Ioo (x k.castSucc) (x k.succ) ⊆ (unitOpenInterval : Set ℝ) := by
    rw [coe_unitOpenInterval]
    exact Ioo_subset_Ioo (hx.isIntervalSubdivision.mem_Icc k.castSucc).1
      (hx.isIntervalSubdivision.mem_Icc k.succ).2
  have h1 : |∫ t in x k.castSucc..x k.succ, h10GradL u t * h10GradL v t| ≤
      ∫ t in x k.castSucc..x k.succ, |h10GradL u t * h10GradL v t| :=
    intervalIntegral.abs_integral_le_integral_abs hle
  have hint01 : IntegrableOn (fun t ↦ |h10GradL u t * h10GradL v t|) (Ioo (0 : ℝ) 1) volume :=
    (((Lp.memLp (h10GradL v)).integrable_mul (Lp.memLp (h10GradL u))).abs).congr
      (Eventually.of_forall fun t ↦ by change |h10GradL v t * h10GradL u t| = _; rw [mul_comm])
  have h2 : ∫ t in x k.castSucc..x k.succ, |h10GradL u t * h10GradL v t| ≤
      ∫ t in (0 : ℝ)..1, |h10GradL u t * h10GradL v t| := by
    rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_mono_set hint01 (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Eventually.of_forall fun _ h ↦ hsub h)
  have h3 : ∫ t in (0 : ℝ)..1, |h10GradL u t * h10GradL v t| ≤ ‖h10GradL u‖ * ‖h10GradL v‖ := by
    have habs : ∫ t in (0 : ℝ)..1, |h10GradL u t * h10GradL v t| =
        ⟪abs (h10GradL u), abs (h10GradL v)⟫_ℝ := by
      rw [inner_unitL2_eq_intervalIntegral, intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_abs (h10GradL u), Lp.coeFn_abs (h10GradL v)] with t hu hv
      rw [abs_mul, hu, hv]
    rw [habs]
    have hcs := real_inner_le_norm (abs (h10GradL u)) (abs (h10GradL v))
    have hnu : ‖abs (h10GradL u)‖ = ‖h10GradL u‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq, inner_unitL2_eq_intervalIntegral,
        inner_unitL2_eq_intervalIntegral, intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_abs (h10GradL u)] with t ht
      rw [ht, abs_mul_abs_self]
    have hnv : ‖abs (h10GradL v)‖ = ‖h10GradL v‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq, inner_unitL2_eq_intervalIntegral,
        inner_unitL2_eq_intervalIntegral, intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_abs (h10GradL v)] with t ht
      rw [ht, abs_mul_abs_self]
    simpa only [hnu, hnv] using hcs
  have hgu : ‖h10GradL u‖ ≤ ‖u‖ := h10GradL_apply u ▸ TauCeti.W1p.norm_gradient_le u.1
  have hgv : ‖h10GradL v‖ ≤ ‖v‖ := h10GradL_apply v ▸ TauCeti.W1p.norm_gradient_le v.1
  exact (h1.trans (h2.trans h3)).trans (mul_le_mul hgu hgv (norm_nonneg _) (norm_nonneg _))

private lemma cellGrad_add_left {N : ℕ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (k : Fin N) (u₁ u₂ v : H10UnitInterval) :
    (∫ t in x k.castSucc..x k.succ, h10GradL (u₁ + u₂) t * h10GradL v t) =
      (∫ t in x k.castSucc..x k.succ, h10GradL u₁ t * h10GradL v t) +
        ∫ t in x k.castSucc..x k.succ, h10GradL u₂ t * h10GradL v t := by
  have hsub : Ioo (x k.castSucc) (x k.succ) ⊆ (unitOpenInterval : Set ℝ) := by
    rw [coe_unitOpenInterval]
    exact Ioo_subset_Ioo (hx.isIntervalSubdivision.mem_Icc k.castSucc).1
      (hx.isIntervalSubdivision.mem_Icc k.succ).2
  have hadd := ae_restrict_of_ae_restrict_of_subset hsub (Lp.coeFn_add (h10GradL u₁) (h10GradL u₂))
  have hcongr :
      (fun t ↦ h10GradL (u₁ + u₂) t * h10GradL v t)
          =ᵐ[volume.restrict (Ioo (x k.castSucc) (x k.succ))]
        fun t ↦ h10GradL u₁ t * h10GradL v t + h10GradL u₂ t * h10GradL v t := by
    filter_upwards [hadd] with t ht
    rw [map_add, ht, Pi.add_apply, add_mul]
  rw [intervalIntegral_cell_congr_ae hx k hcongr,
    intervalIntegral.integral_add (cellGrad_intervalIntegrable hx k u₁ v)
      (cellGrad_intervalIntegrable hx k u₂ v)]

private lemma cellGrad_smul_left {N : ℕ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (k : Fin N) (c : ℝ) (u v : H10UnitInterval) :
    (∫ t in x k.castSucc..x k.succ, h10GradL (c • u) t * h10GradL v t) =
      c * ∫ t in x k.castSucc..x k.succ, h10GradL u t * h10GradL v t := by
  have hsub : Ioo (x k.castSucc) (x k.succ) ⊆ (unitOpenInterval : Set ℝ) := by
    rw [coe_unitOpenInterval]
    exact Ioo_subset_Ioo (hx.isIntervalSubdivision.mem_Icc k.castSucc).1
      (hx.isIntervalSubdivision.mem_Icc k.succ).2
  have hsmul := ae_restrict_of_ae_restrict_of_subset hsub (Lp.coeFn_smul c (h10GradL u))
  have hcongr :
      (fun t ↦ h10GradL (c • u) t * h10GradL v t)
          =ᵐ[volume.restrict (Ioo (x k.castSucc) (x k.succ))]
        fun t ↦ c * (h10GradL u t * h10GradL v t) := by
    filter_upwards [hsmul] with t ht
    rw [map_smul, ht, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [intervalIntegral_cell_congr_ae hx k hcongr, intervalIntegral.integral_const_mul]

private lemma cellGrad_add_right {N : ℕ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (k : Fin N) (u v₁ v₂ : H10UnitInterval) :
    (∫ t in x k.castSucc..x k.succ, h10GradL u t * h10GradL (v₁ + v₂) t) =
      (∫ t in x k.castSucc..x k.succ, h10GradL u t * h10GradL v₁ t) +
        ∫ t in x k.castSucc..x k.succ, h10GradL u t * h10GradL v₂ t := by
  have hcomm (w : H10UnitInterval) :
      (∫ t in x k.castSucc..x k.succ, h10GradL u t * h10GradL w t) =
        ∫ t in x k.castSucc..x k.succ, h10GradL w t * h10GradL u t :=
    intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  rw [hcomm (v₁ + v₂), hcomm v₁, hcomm v₂]
  exact cellGrad_add_left hx k v₁ v₂ u

private lemma cellGrad_smul_right {N : ℕ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (k : Fin N) (c : ℝ) (u v : H10UnitInterval) :
    (∫ t in x k.castSucc..x k.succ, h10GradL u t * h10GradL (c • v) t) =
      c * ∫ t in x k.castSucc..x k.succ, h10GradL u t * h10GradL v t := by
  have hcomm (w : H10UnitInterval) :
      (∫ t in x k.castSucc..x k.succ, h10GradL u t * h10GradL w t) =
        ∫ t in x k.castSucc..x k.succ, h10GradL w t * h10GradL u t :=
    intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  rw [hcomm (c • v), hcomm v]
  exact cellGrad_smul_left hx k c v u

/-- Cellwise `L²` gradient inner-product bilinear form `(u, v) ↦ ∫_{x_k}^{x_{k+1}} u' v'` on
`H_0^1(0, 1)`. -/
def cellGradInnerBilin {N : ℕ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (k : Fin N) :
    H10UnitInterval →L[ℝ] H10UnitInterval →L[ℝ] ℝ :=
  IsBoundedBilinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := H10UnitInterval) (F := H10UnitInterval)
    (G := ℝ) (f := fun p ↦ ∫ t in x k.castSucc..x k.succ, h10GradL p.1 t * h10GradL p.2 t)
    { add_left := cellGrad_add_left hx k
      smul_left := cellGrad_smul_left hx k
      add_right := cellGrad_add_right hx k
      smul_right := cellGrad_smul_right hx k
      bound := ⟨1, zero_lt_one, fun u v ↦ by
        simpa [Real.norm_eq_abs, one_mul] using cellGrad_integral_abs_le hx k u v⟩ }

private lemma cellGradInnerBilin_apply {N : ℕ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (k : Fin N) (u v : H10UnitInterval) :
    cellGradInnerBilin hx k u v = ∫ t in x k.castSucc..x k.succ, h10GradL u t * h10GradL v t :=
  rfl

/-- Streamline-upwind Petrov–Galerkin (SUPG) continuous bilinear form on `H_0^1(0, 1)` for
`P_1` elements (`u'' = 0` on each element interior):
`a_h^{SUPG}(u, v) = a_ε(u, v) + ∑_k δ_k ∫_{x_k}^{x_{k+1}} u'(t) v'(t) dt`. -/
def supgBilin {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x 0 1)
    (ε : ℝ) : H10UnitInterval →L[ℝ] H10UnitInterval →L[ℝ] ℝ :=
  convectionDiffusionBilin ε + ∑ k : Fin N, supgParam x k • cellGradInnerBilin hx k

theorem supgBilin_def {N : ℕ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (ε : ℝ) :
    supgBilin hx ε =
      convectionDiffusionBilin ε + ∑ k : Fin N, supgParam x k • cellGradInnerBilin hx k := by rfl

@[simp, grind =]
theorem supgBilin_apply {N : ℕ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (ε : ℝ) (u v : H10UnitInterval) :
    supgBilin hx ε u v = convectionDiffusionBilin ε u v +
      ∑ k : Fin N, supgParam x k *
        ∫ t in x k.castSucc..x k.succ, h10GradL u t * h10GradL v t := by
  simp only [supgBilin, add_apply, sum_apply, smul_apply, smul_eq_mul, cellGradInnerBilin_apply]

private lemma cellGrad_linear_integrableOn {N : ℕ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (k : Fin N) (v : H10UnitInterval) :
    IntegrableOn (fun t ↦ (h10GradL v : ℝ → ℝ) t) (Ioo (x k.castSucc) (x k.succ)) volume := by
  have hsub : Ioo (x k.castSucc) (x k.succ) ⊆ (unitOpenInterval : Set ℝ) := by
    rw [coe_unitOpenInterval]
    exact Ioo_subset_Ioo (hx.isIntervalSubdivision.mem_Icc k.castSucc).1
      (hx.isIntervalSubdivision.mem_Icc k.succ).2
  have hint : IntegrableOn (fun t ↦ (h10GradL v : ℝ → ℝ) t) (unitOpenInterval : Set ℝ) volume :=
    (Lp.memLp (h10GradL v)).integrable (by norm_num)
  exact hint.mono_set hsub

private lemma cellGrad_linear_intervalIntegrable {N : ℕ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (k : Fin N) (v : H10UnitInterval) :
    IntervalIntegrable (fun t ↦ (h10GradL v : ℝ → ℝ) t) volume (x k.castSucc) (x k.succ) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le (hx.apply_castSucc_lt_succ k).le).mpr
    (cellGrad_linear_integrableOn hx k v)

/-- Cellwise gradient functional `v ↦ ∫_{x_k}^{x_{k+1}} v'(t) dt` on `H_0^1(0, 1)`. -/
def cellGradFunctional {N : ℕ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (k : Fin N) : StrongDual ℝ H10UnitInterval :=
  let φ : H10UnitInterval →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ ∫ t in x k.castSucc..x k.succ, h10GradL v t
      map_add' := fun u v ↦ by
        have hsub : Ioo (x k.castSucc) (x k.succ) ⊆ (unitOpenInterval : Set ℝ) := by
          rw [coe_unitOpenInterval]
          exact Ioo_subset_Ioo (hx.isIntervalSubdivision.mem_Icc k.castSucc).1
            (hx.isIntervalSubdivision.mem_Icc k.succ).2
        have hadd := ae_restrict_of_ae_restrict_of_subset hsub
          (Lp.coeFn_add (h10GradL u) (h10GradL v))
        have hcongr : (fun t ↦ h10GradL (u + v) t)
            =ᵐ[volume.restrict (Ioo (x k.castSucc) (x k.succ))]
            fun t ↦ h10GradL u t + h10GradL v t := by
          filter_upwards [hadd] with t ht
          rw [map_add, ht, Pi.add_apply]
        rw [intervalIntegral_cell_congr_ae hx k hcongr,
          intervalIntegral.integral_add (cellGrad_linear_intervalIntegrable hx k u)
            (cellGrad_linear_intervalIntegrable hx k v)]
      map_smul' := fun c v ↦ by
        have hsub : Ioo (x k.castSucc) (x k.succ) ⊆ (unitOpenInterval : Set ℝ) := by
          rw [coe_unitOpenInterval]
          exact Ioo_subset_Ioo (hx.isIntervalSubdivision.mem_Icc k.castSucc).1
            (hx.isIntervalSubdivision.mem_Icc k.succ).2
        have hsmul := ae_restrict_of_ae_restrict_of_subset hsub (Lp.coeFn_smul c (h10GradL v))
        have hcongr : (fun t ↦ h10GradL (c • v) t)
            =ᵐ[volume.restrict (Ioo (x k.castSucc) (x k.succ))]
            fun t ↦ c * h10GradL v t := by
          filter_upwards [hsmul] with t ht
          rw [map_smul, ht, Pi.smul_apply, smul_eq_mul]
        rw [intervalIntegral_cell_congr_ae hx k hcongr, intervalIntegral.integral_const_mul]
        rfl }
  φ.mkContinuous 1 fun v ↦ by
    have hle : x k.castSucc ≤ x k.succ := (hx.apply_castSucc_lt_succ k).le
    have hsub : Ioo (x k.castSucc) (x k.succ) ⊆ (unitOpenInterval : Set ℝ) := by
      rw [coe_unitOpenInterval]
      exact Ioo_subset_Ioo (hx.isIntervalSubdivision.mem_Icc k.castSucc).1
        (hx.isIntervalSubdivision.mem_Icc k.succ).2
    have h1 : ‖φ v‖ ≤ ∫ t in x k.castSucc..x k.succ, |h10GradL v t| := by
      simpa only [φ, LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs] using
        intervalIntegral.abs_integral_le_integral_abs hle
    have hint01 : IntegrableOn (fun t ↦ |h10GradL v t|) (Ioo (0 : ℝ) 1) volume :=
      ((Lp.memLp (h10GradL v)).integrable (by norm_num)).abs
    have h2 : ∫ t in x k.castSucc..x k.succ, |h10GradL v t| ≤
        ∫ t in (0 : ℝ)..1, |h10GradL v t| := by
      rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo,
        intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_mono_set hint01 (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Eventually.of_forall fun _ h ↦ hsub h)
    have h3 : ∫ t in (0 : ℝ)..1, |h10GradL v t| ≤ ‖h10GradL v‖ := by
      have habs : ∫ t in (0 : ℝ)..1, |h10GradL v t| = ⟪unitConstOneL2, abs (h10GradL v)⟫_ℝ := by
        rw [inner_unitConstOneL2_eq_integral, intervalIntegral.integral_of_le zero_le_one,
          integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le zero_le_one,
          integral_Ioc_eq_integral_Ioo]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_abs (h10GradL v)] with t ht
        exact ht.symm
      rw [habs]
      have hcs := real_inner_le_norm unitConstOneL2 (abs (h10GradL v))
      have h1_norm : ‖unitConstOneL2‖ = 1 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← real_inner_self_eq_norm_sq,
          inner_unitConstOneL2_eq_integral, intervalIntegral.integral_of_le zero_le_one,
          integral_Ioc_eq_integral_Ioo]
        have heq : ∫ x in Ioo (0 : ℝ) 1, (unitConstOneL2 x) = ∫ _ in Ioo (0 : ℝ) 1, (1 : ℝ) :=
          integral_congr_ae <| by
            filter_upwards [unitConstOneL2_ae] with t ht
            exact ht
        rw [heq]
        simp
      have hnv : ‖abs (h10GradL v)‖ = ‖h10GradL v‖ := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
          ← real_inner_self_eq_norm_sq, inner_unitL2_eq_intervalIntegral,
          inner_unitL2_eq_intervalIntegral, intervalIntegral.integral_of_le zero_le_one,
          integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le zero_le_one,
          integral_Ioc_eq_integral_Ioo]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_abs (h10GradL v)] with t ht
        rw [ht, abs_mul_abs_self]
      simpa only [h1_norm, one_mul, hnv] using hcs
    have hgv : ‖h10GradL v‖ ≤ ‖v‖ := h10GradL_apply v ▸ TauCeti.W1p.norm_gradient_le v.1
    simpa only [one_mul] using (h1.trans (h2.trans h3)).trans hgv

private lemma cellGradFunctional_apply {N : ℕ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (k : Fin N) (v : H10UnitInterval) :
    cellGradFunctional hx k v = ∫ t in x k.castSucc..x k.succ, h10GradL v t := rfl

/-- SUPG right-hand-side functional on `H_0^1(0, 1)`:
`ℓ_h^{SUPG}(v) = (1, v)_{L²(0,1)} + ∑_k δ_k ∫_{x_k}^{x_{k+1}} v'(t) dt`. -/
def supgRhsFunctional {N : ℕ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) : StrongDual ℝ H10UnitInterval :=
  modelRhsFunctional + ∑ k : Fin N, supgParam x k • cellGradFunctional hx k

theorem supgRhsFunctional_def {N : ℕ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) :
    supgRhsFunctional hx =
      modelRhsFunctional + ∑ k : Fin N, supgParam x k • cellGradFunctional hx k := by rfl

@[simp, grind =]
theorem supgRhsFunctional_apply {N : ℕ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (v : H10UnitInterval) :
    supgRhsFunctional hx v = modelRhsFunctional v +
      ∑ k : Fin N, supgParam x k * ∫ t in x k.castSucc..x k.succ, h10GradL v t := by
  simp only [supgRhsFunctional, add_apply, sum_apply, smul_apply, smul_eq_mul,
    cellGradFunctional_apply]

/-- Diagonal lower bound `a_ε(v, v) ≤ a_h^{SUPG}(v, v)`. -/
theorem convectionDiffusionBilin_le_supgBilin_self {N : ℕ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (ε : ℝ) (v : H10UnitInterval) :
    convectionDiffusionBilin ε v v ≤ supgBilin hx ε v v := by
  rw [supgBilin_apply]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦ ?_)
  refine mul_nonneg (half_pos (meshStep_pos hx k)).le ?_
  have hle : x k.castSucc ≤ x k.succ := (hx.apply_castSucc_lt_succ k).le
  exact intervalIntegral.integral_nonneg hle fun t _ ↦ mul_self_nonneg (h10GradL v t)

/-- Quantitative coercivity lower bound `(ε / 2) * ‖v‖ ^ 2 ≤ supgBilin hx ε v v` for `ε > 0`. -/
theorem half_mul_norm_sq_le_supgBilin_self {N : ℕ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) (v : H10UnitInterval) :
    (ε / 2) * ‖v‖ ^ 2 ≤ supgBilin hx ε v v :=
  (half_mul_norm_sq_le_convectionDiffusionBilin_self hε v).trans
    (convectionDiffusionBilin_le_supgBilin_self hx ε v)

/-- Coercivity of `supgBilin hx ε` on `H_0^1(0, 1)` for every `ε > 0`. -/
theorem isCoercive_supgBilin {N : ℕ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) :
    IsCoercive (supgBilin hx ε) :=
  ⟨ε / 2, half_pos hε, fun v ↦ by
    simpa only [sq, mul_assoc] using half_mul_norm_sq_le_supgBilin_self hx hε v⟩

/-- SUPG finite element variational solution predicate on `V_h = feSubspace hN hx`:
`u_h^s ∈ V_h` solves `supgBilin hx ε u_h^s v_h = supgRhsFunctional hx v_h` for all `v_h ∈ V_h`.
-/
def IsSupgFESolution {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (ε : ℝ) (u_h : H10UnitInterval) : Prop :=
  u_h ∈ feSubspace hN hx ∧
    ∀ v_h ∈ feSubspace hN hx, supgBilin hx ε u_h v_h = supgRhsFunctional hx v_h

theorem isSupgFESolution_def {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (ε : ℝ) (u_h : H10UnitInterval) :
    IsSupgFESolution hN hx ε u_h = (u_h ∈ feSubspace hN hx ∧
      ∀ v_h ∈ feSubspace hN hx, supgBilin hx ε u_h v_h = supgRhsFunctional hx v_h) := by rfl

@[simp, grind =]
theorem isSupgFESolution_iff {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (ε : ℝ) (u_h : H10UnitInterval) :
    IsSupgFESolution hN hx ε u_h ↔ u_h ∈ feSubspace hN hx ∧
      ∀ v_h ∈ feSubspace hN hx, supgBilin hx ε u_h v_h = supgRhsFunctional hx v_h := by rfl

/-- Unique SUPG finite element solution `u_h^s ∈ V_h` for `ε > 0`. -/
def supgFESolution {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) : H10UnitInterval :=
  ((isCoercive_supgBilin hx hε).galerkinSolution (feSubspace hN hx) (supgRhsFunctional hx) :
    H10UnitInterval)

theorem supgFESolution_def {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) :
    supgFESolution hN hx hε = ((isCoercive_supgBilin hx hε).galerkinSolution (feSubspace hN hx)
      (supgRhsFunctional hx) : H10UnitInterval) := by rfl

theorem supgFESolution_mem_feSubspace {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) :
    supgFESolution hN hx hε ∈ feSubspace hN hx :=
  ((isCoercive_supgBilin hx hε).galerkinSolution (feSubspace hN hx) (supgRhsFunctional hx)).2

theorem supgBilin_supgFESolution {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) {v_h : H10UnitInterval}
    (hv : v_h ∈ feSubspace hN hx) :
    supgBilin hx ε (supgFESolution hN hx hε) v_h = supgRhsFunctional hx v_h :=
  (isCoercive_supgBilin hx hε).apply_galerkinSolution_eq (feSubspace hN hx) (supgRhsFunctional hx)
    hv

theorem isSupgFESolution_supgFESolution {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) :
    IsSupgFESolution hN hx ε (supgFESolution hN hx hε) :=
  ⟨supgFESolution_mem_feSubspace hN hx hε,
    fun _ hv ↦ supgBilin_supgFESolution hN hx hε hv⟩

theorem eq_supgFESolution_of_isSupgFESolution {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε)
    {u_h : H10UnitInterval} (hu : IsSupgFESolution hN hx ε u_h) :
    u_h = supgFESolution hN hx hε :=
  congrArg Subtype.val ((isCoercive_supgBilin hx hε).eq_galerkinSolution (feSubspace hN hx)
    (u_W := ⟨u_h, hu.1⟩) hu.2)

/-- Existence and uniqueness of the SUPG finite element solution `u_h^s ∈ V_h` for `ε > 0`. -/
theorem existsUnique_isSupgFESolution {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) :
    ∃! u_h : H10UnitInterval, IsSupgFESolution hN hx ε u_h :=
  ⟨supgFESolution hN hx hε, isSupgFESolution_supgFESolution hN hx hε,
    fun _ hu ↦ eq_supgFESolution_of_isSupgFESolution hN hx hε hu⟩

/-- Interior nodal coefficient vector `[u_h^s(x_1), ..., u_h^s(x_{N-1})]^T` of `supgFESolution`. -/
def supgCoeffVec {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) : Fin (N - 1) → ℝ :=
  fun i ↦ h10RepL (supgFESolution hN hx hε)
    ⟨x ⟨i.val + 1, by omega⟩, hx.isIntervalSubdivision.mem_Icc ⟨i.val + 1, by omega⟩⟩

theorem supgCoeffVec_def {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) :
    supgCoeffVec hN hx hε =
      fun i ↦ h10RepL (supgFESolution hN hx hε) ⟨x ⟨i.val + 1, by omega⟩,
        hx.isIntervalSubdivision.mem_Icc ⟨i.val + 1, by omega⟩⟩ := by rfl

@[simp, grind =]
theorem supgCoeffVec_apply {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) (i : Fin (N - 1)) :
    supgCoeffVec hN hx hε i = h10RepL (supgFESolution hN hx hε)
      ⟨x ⟨i.val + 1, by omega⟩, hx.isIntervalSubdivision.mem_Icc ⟨i.val + 1, by omega⟩⟩ := by rfl

/-- Pointwise hat-basis expansion function `u_h^s(t) = ∑ i, u_h^s(x_{i+1}) φ_i(t)` on `ℝ`. -/
def supgFEFun {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) : ℝ → ℝ :=
  nodalHatExpansion hN x (supgCoeffVec hN hx hε)

theorem supgFEFun_def {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) :
    supgFEFun hN hx hε = nodalHatExpansion hN x (supgCoeffVec hN hx hε) := by rfl

@[simp, grind =]
theorem supgFEFun_apply {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    supgFEFun hN hx hε t = nodalHatExpansion hN x (supgCoeffVec hN hx hε) t := by rfl

theorem supgFESolution_eq_nodalHatExpansionH10 {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) :
    supgFESolution hN hx hε = nodalHatExpansionH10 hN hx (supgCoeffVec hN hx hε) :=
  eq_nodalHatExpansionH10_of_mem_feSubspace hN hx (supgFESolution_mem_feSubspace hN hx hε)

theorem h10RepL_supgFESolution_apply {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) (t : Icc (0 : ℝ) 1) :
    h10RepL (supgFESolution hN hx hε) t = supgFEFun hN hx hε t.1 := by
  rw [supgFESolution_eq_nodalHatExpansionH10 hN hx hε, h10RepL_nodalHatExpansionH10_apply,
    supgFEFun_apply]

/-! ### 2. Upwind Tridiagonal System, Assembly, and Non-Uniform Mesh Comparison -/

/-- Upwind backward-difference convection matrix `C_up ∈ ℝ^{(N-1)×(N-1)}` with entries
`(C_up)_{i,i} = 1` and `(C_up)_{i,i-1} = -1`. -/
def upwindConvectionMatrix (N : ℕ) : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  Matrix.of fun i j ↦
    if i = j then (1 : ℝ)
    else if j.val + 1 = i.val then (-1 : ℝ)
    else 0

theorem upwindConvectionMatrix_def (N : ℕ) :
    upwindConvectionMatrix N = Matrix.of fun i j ↦
      if i = j then (1 : ℝ)
      else if j.val + 1 = i.val then (-1 : ℝ)
      else 0 := by rfl

@[simp, grind =]
theorem upwindConvectionMatrix_apply (N : ℕ) (i j : Fin (N - 1)) :
    upwindConvectionMatrix N i j =
      if i = j then (1 : ℝ)
      else if j.val + 1 = i.val then (-1 : ℝ)
      else 0 := by rfl

/-- Consistent Brooks–Hughes SUPG system matrix `A^{SUPG} = ε K + C_up`. -/
def supgSystemMatrix {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ) (ε : ℝ) :
    Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  ε • stiffnessMatrix hN x + upwindConvectionMatrix N

theorem supgSystemMatrix_def {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ) (ε : ℝ) :
    supgSystemMatrix hN x ε = ε • stiffnessMatrix hN x + upwindConvectionMatrix N := by rfl

@[simp, grind =]
theorem supgSystemMatrix_apply {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ) (ε : ℝ)
    (i j : Fin (N - 1)) :
    supgSystemMatrix hN x ε i j = ε * stiffnessMatrix hN x i j + upwindConvectionMatrix N i j := by
  rfl

/-- Consistent Brooks–Hughes SUPG load vector `f_i^{SUPG} = h_{i-1}`. -/
def supgLoadVector {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ) : Fin (N - 1) → ℝ :=
  fun i ↦ meshStep x ⟨i.val, by omega⟩

theorem supgLoadVector_def {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ) :
    supgLoadVector hN x = fun i ↦ meshStep x ⟨i.val, by omega⟩ := by rfl

@[simp, grind =]
theorem supgLoadVector_apply {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ) (i : Fin (N - 1)) :
    supgLoadVector hN x i = meshStep x ⟨i.val, by omega⟩ := by rfl

/-- Uniform-mesh identity
`supgLoadVector hN (uniformPartition N) = loadVector hN (uniformPartition N)`. -/
theorem supgLoadVector_uniformPartition {N : ℕ} (hN : 0 < N) :
    supgLoadVector hN (uniformPartition N) = loadVector hN (uniformPartition N) := by
  ext i
  simp only [supgLoadVector_apply, loadVector_apply]
  rw [meshStep_uniformPartition hN ⟨i.val, by omega⟩,
    meshStep_uniformPartition hN ⟨i.val + 1, by omega⟩]
  ring

private lemma sum_two_cells_fin_supg {N : ℕ} (kL kR : Fin N) (hkLR : kL ≠ kR)
    (g : Fin N → ℝ) (hzero : ∀ k : Fin N, k ≠ kL → k ≠ kR → g k = 0) :
    ∑ k : Fin N, g k = g kL + g kR := by
  rw [← Finset.sum_subset (Finset.subset_univ ({kL, kR} : Finset (Fin N)))]
  · rw [Finset.sum_pair hkLR]
  · intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    exact hzero k hk.1 hk.2

private lemma sum_supgParam_mul_slope_mul_slope_mul_meshStep {N : ℕ} (hN : 0 < N)
    {x : Fin (N + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x 0 1) (i j : Fin (N - 1)) :
    convectionMatrix N i j +
        ∑ k : Fin N, supgParam x k * (nodalHatSlope x i k * nodalHatSlope x j k * meshStep x k) =
      upwindConvectionMatrix N i j := by
  let kL : Fin N := ⟨i.val, by omega⟩
  let kR : Fin N := ⟨i.val + 1, by omega⟩
  have hkLR : kL ≠ kR := fun h ↦ by have := congrArg Fin.val h; dsimp [kL, kR] at this; omega
  have hzero : ∀ k : Fin N, k ≠ kL → k ≠ kR →
      supgParam x k * (nodalHatSlope x i k * nodalHatSlope x j k * meshStep x k) = 0 := by
    intro k h1 h2
    have h1' : k.val ≠ i.val := fun h ↦ h1 (Fin.ext h)
    have h2' : k.val ≠ i.val + 1 := fun h ↦ h2 (Fin.ext h)
    simp [nodalHatSlope_apply, h1', h2']
  rw [sum_two_cells_fin_supg kL kR hkLR _ hzero]
  have hhL : meshStep x kL ≠ 0 := meshStep_ne_zero hx kL
  have hhR : meshStep x kR ≠ 0 := meshStep_ne_zero hx kR
  have hL1 : (1 / meshStep x kL) * meshStep x kL = 1 := one_div_mul_cancel hhL
  have hR1 : (1 / meshStep x kR) * meshStep x kR = 1 := one_div_mul_cancel hhR
  rw [convectionMatrix_apply, upwindConvectionMatrix_apply]
  simp only [supgParam_apply]
  rcases eq_or_ne i j with rfl | hij
  · rw [ite_eq_left rfl]
    simp only [nodalHatSlope_apply, kL, kR]
    split_ifs with h
    · exact absurd h (by omega)
    · simp only [kL, kR] at hL1 hR1
      calc (0 : ℝ) +
            (meshStep x ⟨i.val, by omega⟩ / 2 *
                ((1 / meshStep x ⟨i.val, by omega⟩) * (1 / meshStep x ⟨i.val, by omega⟩) *
                  meshStep x ⟨i.val, by omega⟩) +
              meshStep x ⟨i.val + 1, by omega⟩ / 2 *
                (-(1 / meshStep x ⟨i.val + 1, by omega⟩) *
                    -(1 / meshStep x ⟨i.val + 1, by omega⟩) *
                  meshStep x ⟨i.val + 1, by omega⟩))
          = (meshStep x ⟨i.val, by omega⟩ * (1 / meshStep x ⟨i.val, by omega⟩)) *
                ((1 / meshStep x ⟨i.val, by omega⟩) * meshStep x ⟨i.val, by omega⟩) / 2 +
              (meshStep x ⟨i.val + 1, by omega⟩ * (1 / meshStep x ⟨i.val + 1, by omega⟩)) *
                ((1 / meshStep x ⟨i.val + 1, by omega⟩) *
                  meshStep x ⟨i.val + 1, by omega⟩) / 2 := by
              ring
        _ = 1 * 1 / 2 + 1 * 1 / 2 := by
            rw [mul_one_div_cancel hhL, hL1, mul_one_div_cancel hhR, hR1]
        _ = 1 := by norm_num
  · rw [ite_eq_right hij]
    by_cases hji1 : j.val + 1 = i.val
    · rw [ite_eq_left hji1, ite_eq_left hji1]
      simp only [nodalHatSlope_apply, kL, kR]
      split_ifs <;> first | contradiction | omega |
        (have hL1' : (1 / meshStep x ⟨i.val, by omega⟩) * meshStep x ⟨i.val, by omega⟩ = 1 := hL1
         have hhL' : meshStep x ⟨i.val, by omega⟩ ≠ 0 := hhL
         rw [mul_zero, zero_mul, mul_zero, add_zero]
         calc -(1 / 2 : ℝ) +
               meshStep x ⟨i.val, by omega⟩ / 2 *
                 ((1 / meshStep x ⟨i.val, by omega⟩) * -(1 / meshStep x ⟨i.val, by omega⟩) *
                   meshStep x ⟨i.val, by omega⟩)
             = -(1 / 2 : ℝ) -
                 (meshStep x ⟨i.val, by omega⟩ * (1 / meshStep x ⟨i.val, by omega⟩)) *
                   ((1 / meshStep x ⟨i.val, by omega⟩) * meshStep x ⟨i.val, by omega⟩) / 2 := by
               ring
           _ = -(1 / 2 : ℝ) - 1 * 1 / 2 := by rw [mul_one_div_cancel hhL', hL1']
           _ = -1 := by norm_num)
    · rw [ite_eq_right hji1, ite_eq_right hji1]
      by_cases hij1 : i.val + 1 = j.val
      · rw [ite_eq_left hij1]
        simp only [nodalHatSlope_apply, kL, kR]
        split_ifs <;> first | contradiction | omega |
          (have hR1' : (1 / meshStep x ⟨i.val + 1, by omega⟩) *
              meshStep x ⟨i.val + 1, by omega⟩ = 1 := hR1
           have hhR' : meshStep x ⟨i.val + 1, by omega⟩ ≠ 0 := hhR
           rw [mul_zero, zero_mul, mul_zero, zero_add]
           calc (1 / 2 : ℝ) +
                 meshStep x ⟨i.val + 1, by omega⟩ / 2 *
                   (-(1 / meshStep x ⟨i.val + 1, by omega⟩) *
                       (1 / meshStep x ⟨i.val + 1, by omega⟩) *
                     meshStep x ⟨i.val + 1, by omega⟩)
               = (1 / 2 : ℝ) -
                   (meshStep x ⟨i.val + 1, by omega⟩ * (1 / meshStep x ⟨i.val + 1, by omega⟩)) *
                     ((1 / meshStep x ⟨i.val + 1, by omega⟩) *
                       meshStep x ⟨i.val + 1, by omega⟩) / 2 := by ring
             _ = (1 / 2 : ℝ) - 1 * 1 / 2 := by rw [mul_one_div_cancel hhR', hR1']
             _ = 0 := by norm_num)
      · rw [ite_eq_right hij1]
        simp only [nodalHatSlope_apply, kL, kR]
        split_ifs <;> first | contradiction | omega | ring

/-- Exact assembly identity for `supgBilin` on nodal basis functions:
`supgBilin hx ε (nodalHatH10 hN hx j) (nodalHatH10 hN hx i) = supgSystemMatrix hN x ε i j`. -/
theorem supgBilin_nodalHatH10 {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (ε : ℝ) (i j : Fin (N - 1)) :
    supgBilin hx ε (nodalHatH10 hN hx j) (nodalHatH10 hN hx i) =
      supgSystemMatrix hN x ε i j := by
  rw [supgBilin_apply, convectionDiffusionBilin_apply, inner_h10GradL_nodalHatH10 hN hx i j,
    inner_h10GradL_h10ValueL_nodalHatH10 hN hx i j, supgSystemMatrix_apply]
  simp_rw [integral_h10GradL_mul_cell_nodalHatH10 hN hx i j]
  rw [add_assoc, sum_supgParam_mul_slope_mul_slope_mul_meshStep hN hx i j]

/-- Exact assembly identity for the SUPG right-hand-side functional:
`supgRhsFunctional hx (nodalHatH10 hN hx i) = supgLoadVector hN x i`. -/
theorem supgRhsFunctional_nodalHatH10 {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (i : Fin (N - 1)) :
    supgRhsFunctional hx (nodalHatH10 hN hx i) = supgLoadVector hN x i := by
  rw [supgRhsFunctional_apply, modelRhsFunctional_nodalHatH10 hN hx i]
  simp_rw [integral_h10GradL_cell_nodalHatH10 hN hx i]
  let kL : Fin N := ⟨i.val, by omega⟩
  let kR : Fin N := ⟨i.val + 1, by omega⟩
  have hkLR : kL ≠ kR := fun h ↦ by have := congrArg Fin.val h; dsimp [kL, kR] at this; omega
  rw [sum_two_cells_fin_supg kL kR hkLR _ fun k h1 h2 ↦ by
    have h1' : k.val ≠ i.val := fun h ↦ h1 (Fin.ext h)
    have h2' : k.val ≠ i.val + 1 := fun h ↦ h2 (Fin.ext h)
    simp [nodalHatSlope_apply, h1', h2']]
  simp only [supgParam_apply, nodalHatSlope_apply, kL, kR, ite_true]
  have hne : i.val + 1 ≠ i.val := by omega
  simp only [hne, ↓reduceIte, loadVector_apply, supgLoadVector_apply]
  have hhL : meshStep x kL ≠ 0 := meshStep_ne_zero hx kL
  have hhR : meshStep x kR ≠ 0 := meshStep_ne_zero hx kR
  field_simp [hhL, hhR]
  ring

/-- Evaluation of `supgBilin hx ε` on a nodal expansion and a nodal basis element yields
`(supgSystemMatrix hN x ε *ᵥ u) i`. -/
theorem supgBilin_nodalHatExpansionH10_nodalHatH10 {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (ε : ℝ) (u : Fin (N - 1) → ℝ)
    (i : Fin (N - 1)) :
    supgBilin hx ε (nodalHatExpansionH10 hN hx u) (nodalHatH10 hN hx i) =
      (supgSystemMatrix hN x ε *ᵥ u) i := by
  rw [nodalHatExpansionH10_def, map_sum, sum_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_apply, smul_eq_mul, supgBilin_nodalHatH10 hN hx ε i j]
  ring

/-- Quadratic-form lower bound `v ⬝ᵥ (upwindConvectionMatrix N *ᵥ v) ≥ 0` on `ℝ^{N-1}`: the
upwind matrix contributes nonnegative numerical diffusion
`(1/2)(v₁² + ∑ (v_{k+1} - v_k)² + v_{N-1}²)`. -/
theorem dotProduct_upwindConvectionMatrix_mulVec_nonneg (N : ℕ) (v : Fin (N - 1) → ℝ) :
    0 ≤ v ⬝ᵥ (upwindConvectionMatrix N *ᵥ v) := by
  have hsq : ∀ i : Fin (N - 1),
      v i * ((upwindConvectionMatrix N *ᵥ v) i) =
        v i ^ 2 - (if h : 0 < i.val then v i * v ⟨i.val - 1, by omega⟩ else 0) := by
    intro i
    rw [Matrix.mulVec, dotProduct]
    have hdiag : (∑ j : Fin (N - 1), upwindConvectionMatrix N i j * v j) =
        v i - if h : 0 < i.val then v ⟨i.val - 1, by omega⟩ else 0 := by
      by_cases hi : 0 < i.val
      · rw [dite_eq_left hi]
        let jP : Fin (N - 1) := ⟨i.val - 1, by omega⟩
        have hij : i ≠ jP := fun h ↦ by have := congrArg Fin.val h; dsimp [jP] at this; omega
        rw [sum_two_cells_fin_supg i jP hij _ fun j h1 h2 ↦ by
          have h1' : i ≠ j := h1.symm
          have h2' : j.val + 1 ≠ i.val := fun h ↦ h2 (Fin.ext (by dsimp [jP]; omega))
          simp [upwindConvectionMatrix_apply, h1', h2']]
        have hjp : jP.val + 1 = i.val := by dsimp [jP]; omega
        simp only [upwindConvectionMatrix_apply, ite_true, one_mul, ite_eq_right hij,
          ite_eq_left hjp]
        ring
      · rw [dite_eq_right hi]
        rw [Finset.sum_eq_single i]
        · simp [upwindConvectionMatrix_apply]
        · intro j _ hji
          have h1' : i ≠ j := hji.symm
          have h2' : j.val + 1 ≠ i.val := by omega
          simp [upwindConvectionMatrix_apply, h1', h2']
        · intro hni; exact absurd (Finset.mem_univ i) hni
    rw [hdiag]
    split_ifs <;> ring
  have hsum : v ⬝ᵥ (upwindConvectionMatrix N *ᵥ v) =
      ∑ i : Fin (N - 1), (v i ^ 2 - if h : 0 < i.val then v i * v ⟨i.val - 1, by omega⟩ else 0) :=
    Finset.sum_congr rfl fun i _ ↦ hsq i
  rw [hsum]
  rcases Nat.eq_zero_or_pos (N - 1) with h0 | hpos
  · have : IsEmpty (Fin (N - 1)) := ⟨fun i ↦ by have := i.isLt; omega⟩
    simp [Finset.univ_eq_empty]
  · obtain ⟨M, hM⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hsplit : ∀ w : Fin (M + 1) → ℝ,
        (∑ i : Fin (M + 1),
          (w i ^ 2 - if h : 0 < i.val then w i * w ⟨i.val - 1, by omega⟩ else 0)) =
          w 0 ^ 2 + ∑ i : Fin M, (w i.succ ^ 2 - w i.succ * w i.castSucc) := by
      intro w
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, sub_zero]
      congr 1
    have hid : ∀ k : ℕ, ∀ w : Fin (k + 1) → ℝ,
        2 * (w 0 ^ 2 + ∑ i : Fin k, (w i.succ ^ 2 - w i.succ * w i.castSucc)) =
          w 0 ^ 2 + w (Fin.last k) ^ 2 + ∑ i : Fin k, (w i.succ - w i.castSucc) ^ 2 := by
      intro k
      induction k with
      | zero => intro w; simp; ring
      | succ k ih =>
        intro w
        have hih := ih (fun j ↦ w j.castSucc)
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        have hl : w (Fin.last (k + 1)) = w (Fin.last k).succ := rfl
        have hc0 : w (0 : Fin (k + 1)).castSucc = w 0 := rfl
        have hsq_id : (w (Fin.last k).succ - w (Fin.last k).castSucc) ^ 2 =
            w (Fin.last k).succ ^ 2 - 2 * (w (Fin.last k).succ * w (Fin.last k).castSucc) +
              w (Fin.last k).castSucc ^ 2 := by ring
        have hsum1 : ∑ i : Fin k,
            (w i.castSucc.succ ^ 2 - w i.castSucc.succ * w i.castSucc.castSucc) =
            ∑ i : Fin k, (w i.succ.castSucc ^ 2 - w i.succ.castSucc * w i.castSucc.castSucc) :=
          Finset.sum_congr rfl fun _ _ ↦ rfl
        have hsum2 : ∑ i : Fin k, (w i.castSucc.succ - w i.castSucc.castSucc) ^ 2 =
            ∑ i : Fin k, (w i.succ.castSucc - w i.castSucc.castSucc) ^ 2 :=
          Finset.sum_congr rfl fun _ _ ↦ rfl
        rw [hsum1, hsum2, hl]
        rw [hc0] at hih
        linarith
    let e : Fin (N - 1) ≃ Fin (M + 1) := (Fin.castOrderIso hM).toEquiv
    have hreindex : (∑ i : Fin (N - 1),
        (v i ^ 2 - if h : 0 < i.val then v i * v ⟨i.val - 1, by omega⟩ else 0)) =
        ∑ i : Fin (M + 1), (v (e.symm i) ^ 2 -
          if h : 0 < i.val then v (e.symm i) * v (e.symm ⟨i.val - 1, by omega⟩) else 0) := by
      refine Fintype.sum_equiv e _ _ fun i ↦ ?_
      simp only [Equiv.symm_apply_apply]
      by_cases hi : 0 < i.val
      · have hi' : 0 < (e i).val := by simpa [e] using hi
        simp only [hi, hi', ↓reduceDIte]
        have hidx : e.symm ⟨(e i).val - 1, by omega⟩ = ⟨i.val - 1, by omega⟩ :=
          Fin.ext (by simp [e])
        rw [hidx]
      · have hi' : ¬ (0 < (e i).val) := by simpa [e] using hi
        simp [hi, hi']
    rw [hreindex, hsplit (fun i : Fin (M + 1) ↦ v (e.symm i))]
    have hidM := hid M (fun i : Fin (M + 1) ↦ v (e.symm i))
    have hnonneg : 0 ≤ v (e.symm 0) ^ 2 + v (e.symm (Fin.last M)) ^ 2 +
        ∑ i : Fin M, (v (e.symm i.succ) - v (e.symm i.castSucc)) ^ 2 := by positivity
    linarith

/-- Lower bound `ε * (v ⬝ᵥ (K *ᵥ v)) ≤ v ⬝ᵥ (supgSystemMatrix hN x ε *ᵥ v)` for `ε ≥ 0`. -/
theorem mul_dotProduct_stiffnessMatrix_le_supgSystemMatrix {N : ℕ} (hN : 0 < N)
    (x : Fin (N + 1) → ℝ) (ε : ℝ) (v : Fin (N - 1) → ℝ) :
    ε * (v ⬝ᵥ (stiffnessMatrix hN x *ᵥ v)) ≤ v ⬝ᵥ (supgSystemMatrix hN x ε *ᵥ v) := by
  rw [supgSystemMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul]
  exact le_add_of_nonneg_right (dotProduct_upwindConvectionMatrix_mulVec_nonneg N v)

/-- Injectivity of `(supgSystemMatrix hN x ε).mulVec` for `ε > 0`. -/
theorem mulVec_injective_supgSystemMatrix {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) :
    Function.Injective (supgSystemMatrix hN x ε).mulVec := by
  intro u v huv
  by_contra hne
  have hdiff : (supgSystemMatrix hN x ε).mulVec (u - v) = 0 := by
    rw [Matrix.mulVec_sub, huv, sub_self]
  have hpos := (mul_pos hε (by simpa [star_trivial] using
    (posDef_stiffnessMatrix hN hx).dotProduct_mulVec_pos (sub_ne_zero.mpr hne))).trans_le
    (mul_dotProduct_stiffnessMatrix_le_supgSystemMatrix hN x ε (u - v))
  rw [hdiff, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Invertibility (`IsUnit`) of the SUPG system matrix `supgSystemMatrix hN x ε` for `ε > 0`. -/
theorem isUnit_supgSystemMatrix {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) :
    IsUnit (supgSystemMatrix hN x ε) :=
  Matrix.mulVec_injective_iff_isUnit.mp (mulVec_injective_supgSystemMatrix hN hx hε)

private lemma clm_map_sum_eval_supg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (u : E) {ι : Type*} (s : Finset ι) (c : ι → ℝ) (v : ι → E) :
    B u (∑ i ∈ s, c i • v i) = ∑ i ∈ s, c i * B u (v i) := by
  have h1 : B u (∑ i ∈ s, c i • v i) = ∑ i ∈ s, B u (c i • v i) := map_sum (B u) _ s
  rw [h1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul]

private lemma strongDual_map_sum_eval_supg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : StrongDual ℝ E) {ι : Type*} (s : Finset ι) (c : ι → ℝ) (v : ι → E) :
    L (∑ i ∈ s, c i • v i) = ∑ i ∈ s, c i * L (v i) := by
  have h1 : L (∑ i ∈ s, c i • v i) = ∑ i ∈ s, L (c i • v i) := map_sum L _ s
  rw [h1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul]

/-- Equivalence between the SUPG variational condition on `nodalHatExpansionH10 hN hx u` and
the algebraic system `supgSystemMatrix hN x ε *ᵥ u = supgLoadVector hN x`. -/
theorem isSupgFESolution_nodalHatExpansionH10_iff {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (ε : ℝ) (u : Fin (N - 1) → ℝ) :
    IsSupgFESolution hN hx ε (nodalHatExpansionH10 hN hx u) ↔
      supgSystemMatrix hN x ε *ᵥ u = supgLoadVector hN x := by
  constructor
  · rintro ⟨_, hvar⟩
    ext i
    rw [← supgBilin_nodalHatExpansionH10_nodalHatH10 hN hx ε u i,
      ← supgRhsFunctional_nodalHatH10 hN hx i]
    exact hvar (nodalHatH10 hN hx i) (nodalHatH10_mem_feSubspace hN hx i)
  · intro hsys
    refine ⟨nodalHatExpansionH10_mem_feSubspace hN hx u, fun v_h hv_h ↦ ?_⟩
    rw [eq_nodalHatExpansionH10_of_mem_feSubspace hN hx hv_h]
    let c0 : Fin (N - 1) → ℝ := fun i ↦ h10RepL v_h ⟨x ⟨i.val + 1, by omega⟩,
      hx.isIntervalSubdivision.mem_Icc ⟨i.val + 1, by omega⟩⟩
    change (supgBilin hx ε) (nodalHatExpansionH10 hN hx u) (nodalHatExpansionH10 hN hx c0) =
      (supgRhsFunctional hx) (nodalHatExpansionH10 hN hx c0)
    rw [nodalHatExpansionH10_def hN hx c0, clm_map_sum_eval_supg, strongDual_map_sum_eval_supg]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    rw [supgBilin_nodalHatExpansionH10_nodalHatH10 hN hx ε u i,
      supgRhsFunctional_nodalHatH10 hN hx i]
    exact congrFun hsys i

/-- The SUPG nodal coefficient vector `supgCoeffVec hN hx hε` solves
`supgSystemMatrix hN x ε *ᵥ u = supgLoadVector hN x`. -/
theorem supgSystemMatrix_mulVec_supgCoeffVec {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) :
    supgSystemMatrix hN x ε *ᵥ supgCoeffVec hN hx hε = supgLoadVector hN x := by
  rw [← isSupgFESolution_nodalHatExpansionH10_iff hN hx ε,
    ← supgFESolution_eq_nodalHatExpansionH10 hN hx hε]
  exact isSupgFESolution_supgFESolution hN hx hε

/-- Existence and uniqueness of the solution to
`supgSystemMatrix hN x ε *ᵥ u = supgLoadVector hN x`. -/
theorem existsUnique_mulVec_supgSystemMatrix_eq_supgLoadVector {N : ℕ} (hN : 0 < N)
    {x : Fin (N + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) :
    ∃! u : Fin (N - 1) → ℝ, supgSystemMatrix hN x ε *ᵥ u = supgLoadVector hN x :=
  ⟨supgCoeffVec hN hx hε, supgSystemMatrix_mulVec_supgCoeffVec hN hx hε,
    fun _ hu ↦ mulVec_injective_supgSystemMatrix hN hx hε
      (hu.trans (supgSystemMatrix_mulVec_supgCoeffVec hN hx hε).symm)⟩

/-- Upwind-Galerkin nodal coefficient vector solving `(ε K + C_up) u = f` (`loadVector`), matching
the linear system whose quadratic residual defines `\eqref{cost_2}` on general meshes. -/
def upwindGalerkinCoeffVec {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ) (ε : ℝ) :
    Fin (N - 1) → ℝ :=
  (supgSystemMatrix hN x ε)⁻¹ *ᵥ loadVector hN x

theorem upwindGalerkinCoeffVec_def {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ) (ε : ℝ) :
    upwindGalerkinCoeffVec hN x ε = (supgSystemMatrix hN x ε)⁻¹ *ᵥ loadVector hN x := by rfl

/-- `upwindGalerkinCoeffVec hN x ε` satisfies `(ε K + C_up) u = loadVector hN x`. -/
theorem supgSystemMatrix_mulVec_upwindGalerkinCoeffVec {N : ℕ} (hN : 0 < N)
    {x : Fin (N + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) :
    supgSystemMatrix hN x ε *ᵥ upwindGalerkinCoeffVec hN x ε = loadVector hN x := by
  have hdet : IsUnit (supgSystemMatrix hN x ε).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_supgSystemMatrix hN hx hε)
  rw [upwindGalerkinCoeffVec_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
    Matrix.one_mulVec]

/-- Upwind-Galerkin piecewise linear finite element function `∑ i, u_i^{up} φ_i` on `ℝ`. -/
def upwindGalerkinFEFun {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ) (ε : ℝ) : ℝ → ℝ :=
  nodalHatExpansion hN x (upwindGalerkinCoeffVec hN x ε)

theorem upwindGalerkinFEFun_def {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ) (ε : ℝ) :
    upwindGalerkinFEFun hN x ε = nodalHatExpansion hN x (upwindGalerkinCoeffVec hN x ε) := by rfl

@[simp, grind =]
theorem upwindGalerkinFEFun_apply {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ) (ε t : ℝ) :
    upwindGalerkinFEFun hN x ε t = nodalHatExpansion hN x (upwindGalerkinCoeffVec hN x ε) t := by
  rfl

/-- Uniform-mesh equivalence: on `uniformPartition N`, `upwindGalerkinCoeffVec` and `supgCoeffVec`
coincide identically. -/
theorem upwindGalerkinCoeffVec_uniformPartition_eq_supgCoeffVec {N : ℕ} (hN : 0 < N)
    {ε : ℝ} (hε : 0 < ε) :
    upwindGalerkinCoeffVec hN (uniformPartition N) ε =
      supgCoeffVec hN (isStrictIntervalSubdivision_uniformPartition hN) hε := by
  apply mulVec_injective_supgSystemMatrix hN (isStrictIntervalSubdivision_uniformPartition hN) hε
  rw [supgSystemMatrix_mulVec_upwindGalerkinCoeffVec hN
      (isStrictIntervalSubdivision_uniformPartition hN) hε,
    supgSystemMatrix_mulVec_supgCoeffVec, supgLoadVector_uniformPartition hN]

/-- Uniform-mesh equivalence for finite element functions: on `uniformPartition N`,
`upwindGalerkinFEFun` and `supgFEFun` coincide everywhere on `ℝ`. -/
theorem upwindGalerkinFEFun_uniformPartition_eq_supgFEFun {N : ℕ} (hN : 0 < N)
    {ε : ℝ} (hε : 0 < ε) :
    upwindGalerkinFEFun hN (uniformPartition N) ε =
      supgFEFun hN (isStrictIntervalSubdivision_uniformPartition hN) hε := by
  rw [upwindGalerkinFEFun_def, supgFEFun_def,
    upwindGalerkinCoeffVec_uniformPartition_eq_supgCoeffVec]

/-- Non-uniform 2-cell partition `![0, 1/3, 1]` with `h_0 = 1/3 ≠ h_1 = 2/3`. -/
def nonuniformPartitionTwo : Fin 3 → ℝ := ![0, 1 / 3, 1]

theorem nonuniformPartitionTwo_def : nonuniformPartitionTwo = ![0, 1 / 3, 1] := by rfl

@[simp, grind =]
theorem nonuniformPartitionTwo_apply (j : Fin 3) :
    nonuniformPartitionTwo j = ![(0 : ℝ), 1 / 3, 1] j := by rfl

/-- Proof that `nonuniformPartitionTwo` is a strict interval subdivision of `[0, 1]`. -/
theorem isStrictIntervalSubdivision_nonuniformTwo :
    Order.IsStrictIntervalSubdivision nonuniformPartitionTwo 0 1 := by
  refine Order.isStrictIntervalSubdivision_iff.mpr ⟨?_, rfl, rfl⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [nonuniformPartitionTwo] at hij ⊢; norm_num

/-- Non-uniform mesh discrepancy (load vectors): on `![0, 1/3, 1]`, the consistent SUPG load
vector (`h_0 = 1/3`) differs from the standard Galerkin load vector (`(h_0 + h_1)/2 = 1/2`). -/
theorem supgLoadVector_nonuniformTwo_ne_loadVector :
    supgLoadVector (by decide : 0 < 2) nonuniformPartitionTwo ≠
      loadVector (by decide : 0 < 2) nonuniformPartitionTwo := by
  intro hEq
  have h0 := congrFun hEq (0 : Fin 1)
  simp only [supgLoadVector_apply, loadVector_apply, meshStep_apply, nonuniformPartitionTwo,
    Fin.castSucc_mk, Fin.succ_mk, Fin.isValue] at h0
  norm_num at h0

/-- Non-uniform mesh discrepancy (coefficient vectors): on `![0, 1/3, 1]` for every `ε > 0`, the
consistent SUPG nodal solution differs from the upwind-Galerkin solution using `loadVector`. -/
theorem supgCoeffVec_nonuniformTwo_ne_upwindGalerkinCoeffVec {ε : ℝ} (hε : 0 < ε) :
    supgCoeffVec (by decide : 0 < 2) isStrictIntervalSubdivision_nonuniformTwo hε ≠
      upwindGalerkinCoeffVec (by decide : 0 < 2) nonuniformPartitionTwo ε := by
  intro hEq
  apply supgLoadVector_nonuniformTwo_ne_loadVector
  rw [← supgSystemMatrix_mulVec_supgCoeffVec (by decide : 0 < 2)
      isStrictIntervalSubdivision_nonuniformTwo hε,
    ← supgSystemMatrix_mulVec_upwindGalerkinCoeffVec (by decide : 0 < 2)
      isStrictIntervalSubdivision_nonuniformTwo hε, hEq]

end SUPG

end Papers.arxiv_2405_06488

end
