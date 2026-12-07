module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Krishnendu De, Uday Chand De, and Aydin Gezer, "Investigations on a Riemannian manifold with a
semi-symmetric non-metric connection and gradient solitons", arXiv:2402.15846,
https://arxiv.org/abs/2402.15846 (Kragujevac J. Math. 49(3) (2025), 387–400). Original paper
copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2402_15846.EinsteinSolitons
public import Papers.arxiv_2402_15846.Example1
public import Papers.arxiv_2402_15846.QuasiEinsteinSolitons
public import Papers.arxiv_2402_15846.RicciYamabeSolitons

import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ConformallyFlat.Chart
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ConformallyFlat.WeylSchouten
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace

/-!
# Counterexamples and Non-Vacuity Witnesses on Genuine Three-Dimensional Manifolds

This module provides explicit counterexamples on genuine three-dimensional smooth Riemannian
manifolds satisfying all standing and local hypotheses of De–De–Gezer (`arXiv:2402.15846`),
alongside non-trivial (`df ≠ 0`) non-vacuity witnesses for the soliton equations.

## Main declarations

* `Papers.arxiv_2402_15846.euclid3FrameVec`, `Papers.arxiv_2402_15846.euclid3UnitXi`,
  `Papers.arxiv_2402_15846.isUnitParallel_euclid3UnitXi`,
  `Papers.arxiv_2402_15846.instContMDiffCovariantDerivativeEuclid3UnitXi`: the unit parallel
  coordinate vector field `ξ = e₀` on Euclidean three-space `EuclideanSpace ℝ (Fin 3)` and
  smoothness of its Agashe–Chafle semi-symmetric non-metric connection `∇̂`.
* `Papers.arxiv_2402_15846.counterexample_b10_b17_euclid3`,
  `Papers.arxiv_2402_15846.counterexample_b10_example1`: disproofs of the scalar curvature relation
  `r̂ = r - 2` (`b10`) and Ricci operator formula `b17` on Euclidean three-space (with unit parallel
  `ξ = e₀`) and on `Example1Manifold`.
* `Papers.arxiv_2402_15846.counterexample_b22_euclid3`: disproof of the conformal curvature
  difference formula `b22` at `(e₀, e₁, e₁)` on Euclidean three-space.
* `Papers.arxiv_2402_15846.counterexample_gradientRicciSoliton_tensor_euclid3`,
  `Papers.arxiv_2402_15846.witness_gradientRicciSolitonOp_euclid3`: non-trivial
  (`f(x) = 2 x₀`) tensor gradient Ricci soliton (`a4`) on Euclidean three-space with unit parallel
  `ξ = e₀`, disproving equivalence of `a4` with `c1` and showing that `R̂` need not have constant
  sectional curvature (Theorem 4.1, label `tc1`), plus a non-trivial operator-form witness.
* `Papers.arxiv_2402_15846.counterexample_gradientYamabeSoliton_op_euclid3`,
  `Papers.arxiv_2402_15846.witness_gradientYamabeSolitonTensor_euclid3`: non-trivial
  (`f(x) = 2 x₀`) operator gradient Yamabe soliton (`4.1`) on Euclidean three-space with `r̂ = 2`,
  disproving Corollary 5.1 (label `tccc1`) and equivalence of `4.1` with `a6`, plus a tensor-form
  witness.
* `Papers.arxiv_2402_15846.counterexample_gradientEinsteinSoliton_tensor_euclid3`,
  `Papers.arxiv_2402_15846.witness_gradientEinsteinSolitonOp_euclid3`: non-trivial
  (`f(x) = 2 x₀`, `λ = 1`) tensor gradient Einstein soliton (`a7`) on Euclidean three-space with
  unit parallel `ξ = e₀`, disproving equivalence of `a7` with `5.1` and showing that `R̂` need not
  have constant sectional curvature (Theorem 6.1, label `thm5.1`), plus a non-trivial
  operator-form witness.
* `Papers.arxiv_2402_15846.counterexample_gradientMQuasiEinsteinSoliton_op_euclid3`,
  `Papers.arxiv_2402_15846.witness_gradientMQuasiEinsteinSolitonTensor_euclid3`: shrinking
  (`m = 2, λ = -2`) solution of `6.2` on Euclidean three-space with `2 m + r̂ - 2 λ + 2 = 12 ≠ 0`,
  disproving Lemma 7.1 (label `lem1`, eq. `6.1`), Theorem 7.1 (label `thm6.2`), and equivalence of
  `6.2` with `a8`, plus a non-trivial (`m = 1, λ = 0, f(x) = x₀`) tensor-form witness.

## Source correspondence

* `main.tex`, Sections 1–2 (`a4`–`a8`, `b10`, `b17`, `b22`),
  Section 3 (`Example 1`), Section 4 (`c1`, `c3`, `c11`, Theorem 4.1 label `tc1`), Section 5 (`4.1`,
  `4.3`, Corollary 5.1 label `tccc1`), Section 6 (`5.1`, `5.3`, Theorem 6.1 label `thm5.1`), and
  Section 7 (`6.1`, `6.2`, Lemma 7.1 label `lem1`, Theorem 7.1 label `thm6.2`). See
  `README.md#formalization-notes` for full mathematical explanations of the source discrepancies
  witnessed here.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold Module TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold

noncomputable section

namespace Papers.arxiv_2402_15846

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Unit parallel coordinate generator `ξ = e₀` on Euclidean three-space -/

section Euclid3Setup

/-- Standard unit coordinate tangent vector `eᵢ` at `x` in `EuclideanSpace ℝ (Fin 3)`. -/
def euclid3FrameVec (x : E3) (i : Fin 3) : TangentSpace 𝓘(ℝ, E3) x :=
  (tangentSpaceCastModel 𝓘(ℝ, E3) x).symm (EuclideanSpace.single i (1 : ℝ))

/-- Unfolding identity for `Papers.arxiv_2402_15846.euclid3FrameVec`. -/
theorem euclid3FrameVec_def (x : E3) (i : Fin 3) :
    euclid3FrameVec x i =
      (tangentSpaceCastModel 𝓘(ℝ, E3) x).symm (EuclideanSpace.single i (1 : ℝ)) :=
  (rfl)

/-- The standard unit coordinate vector field `ξ = e₀` on Euclidean three-space
`EuclideanSpace ℝ (Fin 3)`. -/
def euclid3UnitXi : Π x : E3, TangentSpace 𝓘(ℝ, E3) x :=
  fun x ↦ euclid3FrameVec x 0

/-- Unfolding identity for `Papers.arxiv_2402_15846.euclid3UnitXi`. -/
theorem euclid3UnitXi_def (x : E3) : euclid3UnitXi x = euclid3FrameVec x 0 :=
  (rfl)

private lemma inner_euclid3FrameVec (x : E3) (i j : Fin 3) :
    ⟪euclid3FrameVec x i, euclid3FrameVec x j⟫_ℝ = if i = j then 1 else 0 := by
  change ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫_ℝ = _
  rw [EuclideanSpace.inner_single_left]
  simp [PiLp.single_apply]

private lemma euclid3FrameVec_ne_zero (x : E3) (i : Fin 3) :
    euclid3FrameVec x i ≠ 0 := by
  intro h0
  have h1 := inner_euclid3FrameVec x i i
  rw [h0, inner_zero_left] at h1
  simp at h1

private lemma contMDiff_euclid3UnitXi : CMDiff ∞ (T% euclid3UnitXi) :=
  (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const

private lemma leviCivita_euclid3UnitXi (x : E3) :
    leviCivitaConnection 𝓘(ℝ, E3) E3 euclid3UnitXi x = 0 :=
  leviCivitaConnection_const_model_space (EuclideanSpace.single (0 : Fin 3) 1) x

/-- `Papers.arxiv_2402_15846.euclid3UnitXi` is a smooth unit parallel vector field on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem isUnitParallel_euclid3UnitXi : IsUnitParallel 𝓘(ℝ, E3) euclid3UnitXi := by
  rw [isUnitParallel_iff]
  exact ⟨contMDiff_euclid3UnitXi,
    fun x ↦ by simpa [euclid3UnitXi_def] using inner_euclid3FrameVec x 0 0,
    leviCivita_euclid3UnitXi⟩

/-- The Agashe–Chafle semi-symmetric non-metric connection on `EuclideanSpace ℝ (Fin 3)`
generated by `Papers.arxiv_2402_15846.euclid3UnitXi` is a `C^∞` covariant derivative. -/
instance instContMDiffCovariantDerivativeEuclid3UnitXi :
    ContMDiffCovariantDerivative
      (semiSymmetricNonMetricConnection 𝓘(ℝ, E3) E3 euclid3UnitXi) ∞ :=
  contMDiffCovariantDerivative_semiSymmetricNonMetricConnection contMDiff_euclid3UnitXi

private lemma finrank_euclid3_ce : Module.finrank ℝ E3 = 3 := by simp

private lemma ssnmc_scalarCurvature_euclid3 (x : E3) :
    (semiSymmetricNonMetricConnection 𝓘(ℝ, E3) E3 euclid3UnitXi).scalarCurvature x = 2 := by
  rw [scalarCurvature_ssnmc_dim_three finrank_euclid3_ce isUnitParallel_euclid3UnitXi x,
    scalarCurvature_leviCivitaConnection_model_space]
  norm_num

private lemma ssnmc_ricciOperator_euclid3 (x : E3) (u : TangentSpace 𝓘(ℝ, E3) x) :
    (semiSymmetricNonMetricConnection 𝓘(ℝ, E3) E3 euclid3UnitXi).ricciOperator x u =
      (2 * ⟪u, euclid3FrameVec x 0⟫_ℝ) • euclid3FrameVec x 0 := by
  rw [ricciOperator_ssnmc_dim_three_eq finrank_euclid3_ce isUnitParallel_euclid3UnitXi x u,
    scalarCurvature_leviCivitaConnection_model_space, euclid3UnitXi_def]
  simp only [zero_div, zero_smul, sub_zero, zero_add, smul_smul]

private lemma ssnmc_ricciTensor_euclid3 (x : E3) (u v : TangentSpace 𝓘(ℝ, E3) x) :
    (semiSymmetricNonMetricConnection 𝓘(ℝ, E3) E3 euclid3UnitXi).ricciTensor x u v =
      2 * (⟪u, euclid3FrameVec x 0⟫_ℝ * ⟪v, euclid3FrameVec x 0⟫_ℝ) := by
  rw [ricciTensor_ssnmc_dim_three_explicit finrank_euclid3_ce isUnitParallel_euclid3UnitXi x u v,
    scalarCurvature_leviCivitaConnection_model_space, euclid3UnitXi_def]
  simp

private lemma ssnmc_curvatureTensor_euclid3 (x : E3) (u v w : TangentSpace 𝓘(ℝ, E3) x) :
    (semiSymmetricNonMetricConnection 𝓘(ℝ, E3) E3 euclid3UnitXi).curvatureTensor x u v w =
      ⟪w, euclid3FrameVec x 0⟫_ℝ •
        (⟪v, euclid3FrameVec x 0⟫_ℝ • u - ⟪u, euclid3FrameVec x 0⟫_ℝ • v) := by
  rw [curvatureTensor_ssnmc_dim_three isUnitParallel_euclid3UnitXi x u v w,
    curvatureTensor_leviCivitaConnection_model_space, euclid3UnitXi_def]
  simp

private lemma not_const_curv_ssnmc_euclid3 (x : E3) :
    ¬ ∃ κ : ℝ, ∀ u v w : TangentSpace 𝓘(ℝ, E3) x,
      (semiSymmetricNonMetricConnection 𝓘(ℝ, E3) E3 euclid3UnitXi).curvatureTensor x u v w =
        κ • (⟪v, w⟫_ℝ • u - ⟪u, w⟫_ℝ • v) :=
  not_constantCurvature_semiSymmetricNonMetricConnection_of_parallel
    contMDiff_euclid3UnitXi leviCivita_euclid3UnitXi
    (by rw [finrank_euclid3_ce]; decide)
    (by rw [euclid3UnitXi_def]; exact euclid3FrameVec_ne_zero x 0)

/-! ### 2. Linear coordinate potential `f(x) = c * x 0` on Euclidean three-space -/

/-- The smooth coordinate-linear function `x ↦ c * x 0` on `EuclideanSpace ℝ (Fin 3)`. -/
def euclid3CoordZeroMul (c : ℝ) : E3 → ℝ :=
  fun x ↦ c * x 0

/-- Unfolding identity for `Papers.arxiv_2402_15846.euclid3CoordZeroMul`. -/
theorem euclid3CoordZeroMul_def (c : ℝ) (x : E3) : euclid3CoordZeroMul c x = c * x 0 :=
  (rfl)

private lemma contMDiff_euclid3CoordZeroMul (c : ℝ) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ) ∞ (euclid3CoordZeroMul c) := by
  let L : E3 →L[ℝ] ℝ := c • EuclideanSpace.proj (0 : Fin 3)
  have hfun : euclid3CoordZeroMul c = L := by
    ext y
    simp [euclid3CoordZeroMul, L]
  rw [hfun]
  exact L.contDiff.contMDiff

private lemma mvfderiv_euclid3CoordZeroMul (c : ℝ) (x : E3) (v : TangentSpace 𝓘(ℝ, E3) x) :
    mvfderiv 𝓘(ℝ, E3) (euclid3CoordZeroMul c) x v = c * ⟪v, euclid3FrameVec x 0⟫_ℝ := by
  let L : E3 →L[ℝ] ℝ := c • EuclideanSpace.proj (0 : Fin 3)
  have hfun : euclid3CoordZeroMul c = L := by
    ext y
    simp [euclid3CoordZeroMul, L]
  have hinner : ⟪v, euclid3FrameVec x 0⟫_ℝ = (NormedSpace.fromTangentSpace x v) 0 := by
    change ⟪NormedSpace.fromTangentSpace x v, EuclideanSpace.single (0 : Fin 3) (1 : ℝ)⟫_ℝ = _
    rw [EuclideanSpace.inner_single_right]
    simp
  rw [hfun, mvfderiv_eq_fderiv, L.fderiv, hinner]
  simp [L]

private lemma mgradient_euclid3CoordZeroMul (c : ℝ) (x : E3) :
    mgradient 𝓘(ℝ, E3) (euclid3CoordZeroMul c) x = c • euclid3FrameVec x 0 := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_mgradient, mvfderiv_euclid3CoordZeroMul, real_inner_smul_left,
    real_inner_comm (euclid3FrameVec x 0) v]

private lemma hessian_euclid3CoordZeroMul (c : ℝ) (x : E3) (u v : TangentSpace 𝓘(ℝ, E3) x) :
    hessian 𝓘(ℝ, E3) (euclid3CoordZeroMul c) x u v = 0 := by
  have hmgrad : mgradient 𝓘(ℝ, E3) (euclid3CoordZeroMul c) =
      fun _ : E3 ↦ (c • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) := by
    ext y
    exact mgradient_euclid3CoordZeroMul c y
  rw [hessian_def, hmgrad, leviCivitaConnection_const_model_space]
  simp

private lemma ssnmcHessian_euclid3CoordZeroMul (c : ℝ) (x : E3)
    (u v : TangentSpace 𝓘(ℝ, E3) x) :
    ssnmcHessian 𝓘(ℝ, E3) euclid3UnitXi (euclid3CoordZeroMul c) x u v =
      -(c * (⟪u, euclid3FrameVec x 0⟫_ℝ * ⟪v, euclid3FrameVec x 0⟫_ℝ)) := by
  rw [ssnmcHessian_apply, hessian_euclid3CoordZeroMul, mvfderiv_euclid3CoordZeroMul,
    euclid3UnitXi_def]
  ring

private lemma ssnmc_mgradient_euclid3CoordZeroMul (c : ℝ) (x : E3)
    (u : TangentSpace 𝓘(ℝ, E3) x) :
    semiSymmetricNonMetricConnection 𝓘(ℝ, E3) E3 euclid3UnitXi
        (mgradient 𝓘(ℝ, E3) (euclid3CoordZeroMul c)) x u = c • u := by
  rw [ssnmc_mgradient_apply]
  have hmgrad : mgradient 𝓘(ℝ, E3) (euclid3CoordZeroMul c) =
      fun _ : E3 ↦ (c • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) := by
    ext y
    exact mgradient_euclid3CoordZeroMul c y
  rw [hmgrad, leviCivitaConnection_const_model_space, zero_apply, zero_add,
    mvfderiv_euclid3CoordZeroMul, euclid3UnitXi_def, inner_euclid3FrameVec]
  simp

/-- Smooth quadratic-plus-linear potential `x ↦ c * x 0 + (x 1 ^ 2 + x 2 ^ 2)` on
`EuclideanSpace ℝ (Fin 3)` for constructing operator-form soliton witnesses. -/
def euclid3QuadSolitonPot (c : ℝ) (x : E3) : ℝ :=
  c * x 0 + (x 1 ^ 2 + x 2 ^ 2)

/-- Unfolding identity for `Papers.arxiv_2402_15846.euclid3QuadSolitonPot`. -/
theorem euclid3QuadSolitonPot_def (c : ℝ) (x : E3) :
    euclid3QuadSolitonPot c x = c * x 0 + (x 1 ^ 2 + x 2 ^ 2) :=
  (rfl)

private lemma contMDiff_euclid3QuadSolitonPot (c : ℝ) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ) ∞ (euclid3QuadSolitonPot c) := by
  have hc : ContDiff ℝ ∞ (euclid3QuadSolitonPot c) := by
    have h0 : ContDiff ℝ ∞ (fun x : E3 ↦ c * x 0) :=
      contDiff_const.mul (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).contDiff
    have h1 : ContDiff ℝ ∞ (fun x : E3 ↦ x 1 ^ 2) :=
      (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).contDiff.pow 2
    have h2 : ContDiff ℝ ∞ (fun x : E3 ↦ x 2 ^ 2) :=
      (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).contDiff.pow 2
    exact h0.add (h1.add h2)
  exact hc.contMDiff

private lemma hasFDerivAt_euclid3QuadSolitonPot (c : ℝ) (x : E3) :
    HasFDerivAt (euclid3QuadSolitonPot c)
      (c • (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ) +
        (2 * x 1) • (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ) +
        (2 * x 2) • (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ)) x := by
  have h0 : HasFDerivAt (fun y : E3 ↦ c * y 0)
      (c • (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ)) x := by
    simpa [smul_eq_mul] using (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt.const_mul c
  have h1 : HasFDerivAt (fun y : E3 ↦ y 1 ^ 2)
      ((2 * x 1) • (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ)) x := by
    have hp := (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt (x := x)
    exact ((hp.fun_mul hp).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ pow_two (y 1))).congr_fderiv
      (by ext v; simp; ring)
  have h2 : HasFDerivAt (fun y : E3 ↦ y 2 ^ 2)
      ((2 * x 2) • (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ)) x := by
    have hp := (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt (x := x)
    exact ((hp.fun_mul hp).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ pow_two (y 2))).congr_fderiv
      (by ext v; simp; ring)
  rw [add_assoc]
  exact h0.fun_add (h1.fun_add h2)

private lemma mvfderiv_euclid3QuadSolitonPot (c : ℝ) (x : E3) (v : TangentSpace 𝓘(ℝ, E3) x) :
    mvfderiv 𝓘(ℝ, E3) (euclid3QuadSolitonPot c) x v =
      c * ⟪v, euclid3FrameVec x 0⟫_ℝ +
        (2 * x 1) * ⟪v, euclid3FrameVec x 1⟫_ℝ +
        (2 * x 2) * ⟪v, euclid3FrameVec x 2⟫_ℝ := by
  have hinner (i : Fin 3) :
      ⟪v, euclid3FrameVec x i⟫_ℝ = (NormedSpace.fromTangentSpace x v) i := by
    change ⟪NormedSpace.fromTangentSpace x v, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = _
    rw [EuclideanSpace.inner_single_right]
    simp
  rw [mvfderiv_eq_fderiv, (hasFDerivAt_euclid3QuadSolitonPot c x).fderiv]
  simp [hinner]

private lemma mgradient_euclid3QuadSolitonPot (c : ℝ) (x : E3) :
    mgradient 𝓘(ℝ, E3) (euclid3QuadSolitonPot c) x =
      c • euclid3FrameVec x 0 + (2 * x 1) • euclid3FrameVec x 1 +
        (2 * x 2) • euclid3FrameVec x 2 := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_mgradient, mvfderiv_euclid3QuadSolitonPot]
  simp only [inner_add_left, real_inner_smul_left,
    real_inner_comm (euclid3FrameVec x 0) v,
    real_inner_comm (euclid3FrameVec x 1) v,
    real_inner_comm (euclid3FrameVec x 2) v]

private lemma ssnmc_mgradient_euclid3QuadSolitonPot (c : ℝ) (x : E3)
    (u : TangentSpace 𝓘(ℝ, E3) x) :
    semiSymmetricNonMetricConnection 𝓘(ℝ, E3) E3 euclid3UnitXi
        (mgradient 𝓘(ℝ, E3) (euclid3QuadSolitonPot c)) x u =
      (2 + c) • u - (2 * ⟪u, euclid3FrameVec x 0⟫_ℝ) • euclid3FrameVec x 0 := by
  rw [ssnmc_mgradient_apply, mvfderiv_euclid3QuadSolitonPot, euclid3UnitXi_def,
    inner_euclid3FrameVec, inner_euclid3FrameVec, inner_euclid3FrameVec]
  simp only [Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero]
  let G : E3 → E3 := fun y ↦
    c • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      (2 * y 1) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
      (2 * y 2) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  have hG_eq : mgradient 𝓘(ℝ, E3) (euclid3QuadSolitonPot c) = G := by
    ext y
    exact mgradient_euclid3QuadSolitonPot c y
  let P1 : E3 →L[ℝ] ℝ := (2 : ℝ) • (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ)
  let P2 : E3 →L[ℝ] ℝ := (2 : ℝ) • (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ)
  let L : E3 →L[ℝ] E3 :=
    P1.smulRight (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) +
      P2.smulRight (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  have hG_fderiv : HasFDerivAt G L x := by
    have hc : HasFDerivAt (fun _ : E3 ↦ c • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
        (0 : E3 →L[ℝ] E3) x :=
      hasFDerivAt_const _ _
    have h1 : HasFDerivAt (fun y : E3 ↦ (2 * y 1) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
        (P1.smulRight (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) x :=
      (P1.hasFDerivAt).smul_const _
    have h2 : HasFDerivAt (fun y : E3 ↦ (2 * y 2) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
        (P2.smulRight (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) x :=
      (P2.hasFDerivAt).smul_const _
    simpa [G, L] using (hc.fun_add h1).fun_add h2
  have hLC : leviCivitaConnection 𝓘(ℝ, E3) E3 (mgradient 𝓘(ℝ, E3) (euclid3QuadSolitonPot c)) x u =
      (2 : ℝ) • u - (2 * ⟪u, euclid3FrameVec x 0⟫_ℝ) • euclid3FrameVec x 0 := by
    have h1 := leviCivitaConnection_eq_fderiv_model_space (V := G) hG_fderiv.differentiableAt
      (tangentSpaceCastModel 𝓘(ℝ, E3) x u)
    rw [hG_fderiv.fderiv] at h1
    change tangentSpaceCastModel 𝓘(ℝ, E3) x
        (leviCivitaConnection 𝓘(ℝ, E3) E3 G x u) = L (tangentSpaceCastModel 𝓘(ℝ, E3) x u) at h1
    rw [hG_eq]
    refine ext_inner_right ℝ fun w ↦ ?_
    have hw : ⟪leviCivitaConnection 𝓘(ℝ, E3) E3 G x u, w⟫_ℝ =
        ⟪L (tangentSpaceCastModel 𝓘(ℝ, E3) x u), tangentSpaceCastModel 𝓘(ℝ, E3) x w⟫_ℝ := by
      rw [← h1]; rfl
    rw [hw, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
    have hproj (i : Fin 3) :
        (tangentSpaceCastModel 𝓘(ℝ, E3) x u) i = ⟪u, euclid3FrameVec x i⟫_ℝ := by
      change (tangentSpaceCastModel 𝓘(ℝ, E3) x u) i =
        ⟪tangentSpaceCastModel 𝓘(ℝ, E3) x u, EuclideanSpace.single i (1 : ℝ)⟫_ℝ
      rw [EuclideanSpace.inner_single_right]; simp
    have hbasis : L (tangentSpaceCastModel 𝓘(ℝ, E3) x u) =
        (2 * ⟪u, euclid3FrameVec x 1⟫_ℝ) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
          (2 * ⟪u, euclid3FrameVec x 2⟫_ℝ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
      simp [L, P1, P2, hproj]
    rw [hbasis, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have hframe (i : Fin 3) :
        ⟪EuclideanSpace.single i (1 : ℝ), tangentSpaceCastModel 𝓘(ℝ, E3) x w⟫_ℝ =
          ⟪euclid3FrameVec x i, w⟫_ℝ := by
      rfl
    rw [hframe 1, hframe 2]
    have hexp : u = ⟪u, euclid3FrameVec x 0⟫_ℝ • euclid3FrameVec x 0 +
        ⟪u, euclid3FrameVec x 1⟫_ℝ • euclid3FrameVec x 1 +
        ⟪u, euclid3FrameVec x 2⟫_ℝ • euclid3FrameVec x 2 := by
      apply (tangentSpaceCastModel 𝓘(ℝ, E3) x).injective
      ext i
      fin_cases i <;>
        simp [hproj 0, hproj 1, hproj 2, euclid3FrameVec_def, PiLp.add_apply, PiLp.smul_apply]
    have huw : ⟪u, w⟫_ℝ = ⟪u, euclid3FrameVec x 0⟫_ℝ * ⟪euclid3FrameVec x 0, w⟫_ℝ +
        ⟪u, euclid3FrameVec x 1⟫_ℝ * ⟪euclid3FrameVec x 1, w⟫_ℝ +
        ⟪u, euclid3FrameVec x 2⟫_ℝ * ⟪euclid3FrameVec x 2, w⟫_ℝ := by
      conv_lhs => rw [hexp]
      simp only [inner_add_left, real_inner_smul_left]
    rw [huw]
    ring
  rw [hLC]
  module

end Euclid3Setup

/-! ### 3. Counterexamples to Sections 2 and 4–7 and tensor-form witnesses -/

section CounterexamplesAndWitnesses

/-- **Counterexample to Section 2 equations `b10` and `b17`**: on Euclidean three-space
`EuclideanSpace ℝ (Fin 3)` with unit parallel `ξ = e₀`, `r̂(0) = 2 ≠ -2 = r(0) - 2` (disproving
`b10`), and `Q̂_0(e₁) = 0 ≠ 2 • e₁ = (r̂(0)/2 + 1) e₁ - (r̂(0)/2 - 1) ⟪e₁, ξ(0)⟫ ξ(0)`
(disproving `b17`). -/
theorem counterexample_b10_b17_euclid3 :
    let cov := semiSymmetricNonMetricConnection 𝓘(ℝ, E3) E3 euclid3UnitXi
    let x₀ : E3 := 0
    cov.scalarCurvature x₀ ≠
        (leviCivitaConnection 𝓘(ℝ, E3) E3).scalarCurvature x₀ - 2 ∧
      cov.ricciOperator x₀ (euclid3FrameVec x₀ 1) ≠
        (cov.scalarCurvature x₀ / 2 + 1) • euclid3FrameVec x₀ 1 -
          (cov.scalarCurvature x₀ / 2 - 1) •
            (⟪euclid3FrameVec x₀ 1, euclid3UnitXi x₀⟫_ℝ • euclid3UnitXi x₀) := by
  intro cov x₀
  refine ⟨?_, ?_⟩
  · have hrHat : cov.scalarCurvature x₀ = 2 := ssnmc_scalarCurvature_euclid3 x₀
    rw [hrHat, scalarCurvature_leviCivitaConnection_model_space]
    norm_num
  · intro heq
    have hQ : cov.ricciOperator x₀ (euclid3FrameVec x₀ 1) = 0 := by
      rw [ssnmc_ricciOperator_euclid3, inner_euclid3FrameVec]
      simp
    have hrHat : cov.scalarCurvature x₀ = 2 := ssnmc_scalarCurvature_euclid3 x₀
    rw [hQ, hrHat, euclid3UnitXi_def, inner_euclid3FrameVec] at heq
    simp only [Fin.reduceEq, ↓reduceIte, zero_smul] at heq
    have h2 : (2 : ℝ) • euclid3FrameVec x₀ 1 = 0 := by
      convert heq.symm using 2
      norm_num
    exact euclid3FrameVec_ne_zero x₀ 1 ((smul_eq_zero.mp h2).resolve_left two_ne_zero)

/-- **Additional check for equation `b10` on Section 3's `Example1Manifold`**: on `(N³, g)`
from Example 1 (where `ξ = k₃` is not Levi-Civita parallel), `r(x) = -6` and
`r̂(x) = 0 ≠ -8 = r(x) - 2`. (See `counterexample_b10_b17_euclid3` for a counterexample
satisfying all Section 2 parallel-`ξ` hypotheses.) -/
theorem counterexample_b10_example1 (x : Example1Manifold) :
    example1SSNMConnection.scalarCurvature x = 0 ∧
      example1SSNMConnection.scalarCurvature x ≠
        (leviCivitaConnection 𝓘(ℝ, E3) Example1Manifold).scalarCurvature x - 2 := by
  have hdiv : TauCeti.Manifold.divergence 𝓘(ℝ, E3) example1Xi x = -2 := by
    rw [TauCeti.Manifold.divergence_eq_sum_inner 𝓘(ℝ, E3) example1Xi x (example1FrameBasis x),
      Fin.sum_univ_three]
    simp only [example1FrameBasis_zero, example1FrameBasis_one, example1FrameBasis_two,
      example1Xi_def, example1_leviCivita_k1_k3, example1_leviCivita_k2_k3,
      example1_leviCivita_k3_k3, inner_neg_left, inner_zero_left,
      example1_inner_k1_k1, example1_inner_k2_k2]
    norm_num
  have hnorm : ‖example1Xi x‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, example1Xi_def, example1_inner_k3_k3]
  have hcont_xi : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, E3).tangent ∞ (T% example1Xi) := by
    rw [example1Xi_def]
    exact contMDiff_k3
  have hrHat : example1SSNMConnection.scalarCurvature x = 0 := by
    let _ : ContMDiffCovariantDerivative
        (semiSymmetricNonMetricConnection 𝓘(ℝ, E3) Example1Manifold example1Xi) ∞ :=
      contMDiffCovariantDerivative_semiSymmetricNonMetricConnection hcont_xi
    have hcov :
        example1SSNMConnection.scalarCurvature x =
          (semiSymmetricNonMetricConnection 𝓘(ℝ, E3) Example1Manifold example1Xi).scalarCurvature
            x := by
      simp only [example1SSNMConnection_def]
    rw [hcov, scalarCurvature_semiSymmetricNonMetricConnection hcont_xi x,
      example1_scalarCurvature, hdiv, hnorm]
    have hdim : Module.finrank ℝ E3 = 3 := finrank_euclid3_ce
    rw [hdim]
    norm_num
  refine ⟨hrHat, ?_⟩
  rw [hrHat, example1_scalarCurvature]
  norm_num

/-- **Counterexample to Section 2 equation `b22`**: on Euclidean three-space with unit parallel
`ξ = e₀`, evaluating `Ĉ(e₀, e₁) e₁` yields `-e₀`, whereas the formula stated in `b22` yields
`3 • e₀`. -/
theorem counterexample_b22_euclid3 :
    let cov := semiSymmetricNonMetricConnection 𝓘(ℝ, E3) E3 euclid3UnitXi
    let x₀ : E3 := 0
    let u := euclid3FrameVec x₀ 0
    let v := euclid3FrameVec x₀ 1
    let w := euclid3FrameVec x₀ 1
    cov.conformalCurvature x₀ u v w ≠
      (leviCivitaConnection 𝓘(ℝ, E3) E3).conformalCurvature x₀ u v w -
        (⟪v, euclid3UnitXi x₀⟫_ℝ * ⟪w, euclid3UnitXi x₀⟫_ℝ) • u +
        (⟪u, euclid3UnitXi x₀⟫_ℝ * ⟪w, euclid3UnitXi x₀⟫_ℝ) • v +
        (2 * ⟪v, w⟫_ℝ * ⟪u, euclid3UnitXi x₀⟫_ℝ) • euclid3UnitXi x₀ -
        (2 * ⟪u, w⟫_ℝ * ⟪v, euclid3UnitXi x₀⟫_ℝ) • euclid3UnitXi x₀ +
        ⟪v, w⟫_ℝ • u - ⟪u, w⟫_ℝ • v := by
  intro cov x₀ u v w heq
  have hLHS : cov.conformalCurvature x₀ u v w = -(euclid3FrameVec x₀ 0) := by
    rw [conformalCurvature_ssnmc_dim_three finrank_euclid3_ce isUnitParallel_euclid3UnitXi x₀ u v w,
      conformalCurvature_leviCivita_eq_zero_of_finrank_eq_three finrank_euclid3_ce x₀]
    simp only [u, v, w, euclid3UnitXi_def, inner_euclid3FrameVec, Fin.reduceEq, ↓reduceIte,
      LinearMap.zero_apply]
    module
  rw [hLHS, conformalCurvature_leviCivita_eq_zero_of_finrank_eq_three finrank_euclid3_ce x₀] at heq
  simp only [u, v, w, euclid3UnitXi_def, inner_euclid3FrameVec, Fin.reduceEq, ↓reduceIte,
    LinearMap.zero_apply, mul_zero, mul_one, zero_smul, one_smul, sub_zero, zero_add] at heq
  have hsub := sub_eq_zero.mpr heq
  have hneg : -(4 : ℝ) • euclid3FrameVec x₀ 0 = 0 := by
    convert hsub using 1
    module
  have h4 : (4 : ℝ) • euclid3FrameVec x₀ 0 = 0 := by
    simpa [neg_smul] using congrArg Neg.neg hneg
  exact euclid3FrameVec_ne_zero x₀ 0 ((smul_eq_zero.mp h4).resolve_left (by norm_num))

/-- **Counterexample to Section 4 (`a4` vs `c1`, eq. `c11`, and Theorem 4.1, label `tc1`)**: on
Euclidean three-space with unit parallel `ξ = e₀`, `f(x) = 2 x₀`, and `λ = 0`, the tensor
gradient Ricci soliton equation `a4` holds everywhere, yet:
1. the operator gradient Ricci soliton equation `c1` fails;
2. `f` is non-constant (`df_0(ξ(0)) = 2 ≠ 0`);
3. `∇̂` is not Einstein and `R̂` does not have constant sectional curvature. -/
theorem counterexample_gradientRicciSoliton_tensor_euclid3 :
    let f := euclid3CoordZeroMul 2
    let x₀ : E3 := 0
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ) ∞ f ∧
      IsGradientRicciSolitonTensor 𝓘(ℝ, E3) euclid3UnitXi f 0 ∧
      ¬ IsGradientRicciSolitonOp 𝓘(ℝ, E3) euclid3UnitXi f 0 ∧
      mvfderiv 𝓘(ℝ, E3) f x₀ (euclid3UnitXi x₀) ≠ 0 ∧
      ¬ (semiSymmetricNonMetricConnection 𝓘(ℝ, E3) E3 euclid3UnitXi).IsEinstein ∧
      ¬ ∃ κ : ℝ, ∀ u v w : TangentSpace 𝓘(ℝ, E3) x₀,
        (semiSymmetricNonMetricConnection 𝓘(ℝ, E3) E3 euclid3UnitXi).curvatureTensor x₀ u v w =
          κ • (⟪v, w⟫_ℝ • u - ⟪u, w⟫_ℝ • v) := by
  intro f x₀
  refine ⟨contMDiff_euclid3CoordZeroMul 2, ?_, ?_, ?_, ?_, not_const_curv_ssnmc_euclid3 x₀⟩
  · rw [isGradientRicciSolitonTensor_iff]
    intro x u v
    rw [ssnmcHessian_euclid3CoordZeroMul, ssnmc_ricciTensor_euclid3]
    ring
  · intro hop
    have h1 := (isGradientRicciSolitonOp_iff 𝓘(ℝ, E3) euclid3UnitXi f 0).mp hop x₀
      (euclid3FrameVec x₀ 1)
    rw [ssnmc_mgradient_euclid3CoordZeroMul, ssnmc_ricciOperator_euclid3,
      inner_euclid3FrameVec] at h1
    simp only [Fin.reduceEq, ↓reduceIte, mul_zero, zero_smul, neg_zero, zero_sub] at h1
    exact euclid3FrameVec_ne_zero x₀ 1 ((smul_eq_zero.mp h1).resolve_left two_ne_zero)
  · rw [mvfderiv_euclid3CoordZeroMul, euclid3UnitXi_def, inner_euclid3FrameVec]
    simp
  · intro heinst
    have h4 := (isEinsteinAt_ssnmc_iff_scalarCurvature_eq_four finrank_euclid3_ce
      isUnitParallel_euclid3UnitXi x₀).mp (heinst.isEinsteinAt x₀)
    rw [scalarCurvature_leviCivitaConnection_model_space] at h4
    norm_num at h4

/-- Non-trivial (`f(x) = -2 x₀ + x₁² + x₂²`, `λ = 0`) witness for the operator gradient Ricci
soliton equation `c1` on Euclidean three-space with unit parallel `ξ = e₀`. -/
theorem witness_gradientRicciSolitonOp_euclid3 :
    let f := euclid3QuadSolitonPot (-2)
    let x₀ : E3 := 0
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ) ∞ f ∧
      IsGradientRicciSolitonOp 𝓘(ℝ, E3) euclid3UnitXi f 0 ∧
      mvfderiv 𝓘(ℝ, E3) f x₀ (euclid3UnitXi x₀) ≠ 0 := by
  intro f x₀
  refine ⟨contMDiff_euclid3QuadSolitonPot (-2), ?_, ?_⟩
  · rw [isGradientRicciSolitonOp_iff]
    intro x u
    rw [ssnmc_mgradient_euclid3QuadSolitonPot, ssnmc_ricciOperator_euclid3]
    module
  · rw [mvfderiv_euclid3QuadSolitonPot, euclid3UnitXi_def, inner_euclid3FrameVec,
      inner_euclid3FrameVec, inner_euclid3FrameVec]
    simp

/-- **Counterexample to Section 5 (`4.1` vs `a6`, eq. `4.3`, and Corollary 5.1, label `tccc1`)**:
on Euclidean three-space with unit parallel `ξ = e₀`, `f(x) = 2 x₀`, and `λ = 0`, the operator
gradient Yamabe soliton equation `4.1` holds everywhere with `r̂ = 2`, yet:
1. the tensor gradient Yamabe soliton equation `a6` fails;
2. `f` is non-constant (`df_0(ξ(0)) = 2 ≠ 0`, so the soliton is non-trivial);
3. `R̂` does not have constant sectional curvature (disproving Corollary 5.1, label `tccc1`). -/
theorem counterexample_gradientYamabeSoliton_op_euclid3 :
    let f := euclid3CoordZeroMul 2
    let x₀ : E3 := 0
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ) ∞ f ∧
      IsGradientYamabeSolitonOp 𝓘(ℝ, E3) euclid3UnitXi f 0 ∧
      ¬ IsGradientYamabeSolitonTensor 𝓘(ℝ, E3) euclid3UnitXi f 0 ∧
      mvfderiv 𝓘(ℝ, E3) f x₀ (euclid3UnitXi x₀) ≠ 0 ∧
      ¬ ∃ κ : ℝ, ∀ u v w : TangentSpace 𝓘(ℝ, E3) x₀,
        (semiSymmetricNonMetricConnection 𝓘(ℝ, E3) E3 euclid3UnitXi).curvatureTensor x₀ u v w =
          κ • (⟪v, w⟫_ℝ • u - ⟪u, w⟫_ℝ • v) := by
  intro f x₀
  refine ⟨contMDiff_euclid3CoordZeroMul 2, ?_, ?_, ?_, not_const_curv_ssnmc_euclid3 x₀⟩
  · rw [isGradientYamabeSolitonOp_iff]
    intro x u
    rw [ssnmc_mgradient_euclid3CoordZeroMul, ssnmc_scalarCurvature_euclid3, sub_zero]
  · intro hten
    have h1 := (isGradientYamabeSolitonTensor_iff 𝓘(ℝ, E3) euclid3UnitXi f 0).mp hten x₀
      (euclid3FrameVec x₀ 1) (euclid3FrameVec x₀ 1)
    rw [ssnmcHessian_euclid3CoordZeroMul, ssnmc_scalarCurvature_euclid3,
      inner_euclid3FrameVec, inner_euclid3FrameVec] at h1
    simp only [Fin.reduceEq, ↓reduceIte, mul_zero, neg_zero, zero_sub] at h1
    norm_num at h1
  · rw [mvfderiv_euclid3CoordZeroMul, euclid3UnitXi_def, inner_euclid3FrameVec]
    simp

/-- Non-vacuity witness for the tensor gradient Yamabe soliton equation `a6` on Euclidean
three-space (`f = 0`, `λ = 2`). -/
theorem witness_gradientYamabeSolitonTensor_euclid3 :
    IsGradientYamabeSolitonTensor 𝓘(ℝ, E3) euclid3UnitXi (fun _ : E3 ↦ (0 : ℝ)) 2 := by
  rw [isGradientYamabeSolitonTensor_iff]
  intro x u v
  rw [ssnmcHessian_const, ssnmc_scalarCurvature_euclid3]
  ring

/-- **Counterexample to Section 6 (`a7` vs `5.1`, eq. `5.3`, and Theorem 6.1, label `thm5.1`)**: on
Euclidean three-space with unit parallel `ξ = e₀`, `f(x) = 2 x₀`, and `λ = 1`, the tensor
gradient Einstein soliton equation `a7` holds everywhere, yet:
1. the operator gradient Einstein soliton equation `5.1` fails;
2. `f` is non-constant (`df_0(ξ(0)) = 2 ≠ 0`);
3. `R̂` does not have constant sectional curvature (disproving the constant
   `∇̂`-sectional-curvature conclusion of Theorem 6.1, label `thm5.1`). -/
theorem counterexample_gradientEinsteinSoliton_tensor_euclid3 :
    let f := euclid3CoordZeroMul 2
    let x₀ : E3 := 0
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ) ∞ f ∧
      IsGradientEinsteinSolitonTensor 𝓘(ℝ, E3) euclid3UnitXi f 1 ∧
      ¬ IsGradientEinsteinSolitonOp 𝓘(ℝ, E3) euclid3UnitXi f 1 ∧
      mvfderiv 𝓘(ℝ, E3) f x₀ (euclid3UnitXi x₀) ≠ 0 ∧
      ¬ ∃ κ : ℝ, ∀ u v w : TangentSpace 𝓘(ℝ, E3) x₀,
        (semiSymmetricNonMetricConnection 𝓘(ℝ, E3) E3 euclid3UnitXi).curvatureTensor x₀ u v w =
          κ • (⟪v, w⟫_ℝ • u - ⟪u, w⟫_ℝ • v) := by
  intro f x₀
  refine ⟨contMDiff_euclid3CoordZeroMul 2, ?_, ?_, ?_, not_const_curv_ssnmc_euclid3 x₀⟩
  · rw [isGradientEinsteinSolitonTensor_iff]
    intro x u v
    rw [ssnmc_ricciTensor_euclid3, ssnmc_scalarCurvature_euclid3, ssnmcHessian_euclid3CoordZeroMul]
    ring
  · intro hop
    have h1 := (isGradientEinsteinSolitonOp_iff 𝓘(ℝ, E3) euclid3UnitXi f 1).mp hop x₀
      (euclid3FrameVec x₀ 1)
    rw [ssnmc_mgradient_euclid3CoordZeroMul, ssnmc_ricciOperator_euclid3,
      ssnmc_scalarCurvature_euclid3, inner_euclid3FrameVec] at h1
    simp only [Fin.reduceEq, ↓reduceIte, mul_zero, zero_smul, neg_zero] at h1
    have h2 : (2 : ℝ) • euclid3FrameVec x₀ 1 = 0 := by
      convert h1 using 1
      module
    exact euclid3FrameVec_ne_zero x₀ 1 ((smul_eq_zero.mp h2).resolve_left two_ne_zero)
  · rw [mvfderiv_euclid3CoordZeroMul, euclid3UnitXi_def, inner_euclid3FrameVec]
    simp

/-- Non-trivial (`f(x) = -x₀ + x₁² + x₂²`, `λ = 0`) witness for the operator gradient Einstein
soliton equation `5.1` on Euclidean three-space with unit parallel `ξ = e₀`. -/
theorem witness_gradientEinsteinSolitonOp_euclid3 :
    let f := euclid3QuadSolitonPot (-1)
    let x₀ : E3 := 0
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ) ∞ f ∧
      IsGradientEinsteinSolitonOp 𝓘(ℝ, E3) euclid3UnitXi f 0 ∧
      mvfderiv 𝓘(ℝ, E3) f x₀ (euclid3UnitXi x₀) ≠ 0 := by
  intro f x₀
  refine ⟨contMDiff_euclid3QuadSolitonPot (-1), ?_, ?_⟩
  · rw [isGradientEinsteinSolitonOp_iff]
    intro x u
    rw [ssnmc_mgradient_euclid3QuadSolitonPot, ssnmc_ricciOperator_euclid3,
      ssnmc_scalarCurvature_euclid3]
    module
  · rw [mvfderiv_euclid3QuadSolitonPot, euclid3UnitXi_def, inner_euclid3FrameVec,
      inner_euclid3FrameVec, inner_euclid3FrameVec]
    simp

/-- **Counterexample to Section 7 (Lemma 7.1, label `lem1`, eq. `6.1`; Theorem 7.1, label
`thm6.2`; and `6.2` vs `a8`)**: on Euclidean three-space with unit parallel `ξ = e₀`,
`m = 2 ∈ ℤ \ {0}`, `λ = -2 < 0`, and `f(x) = -2 x₀`, the operator gradient `m`-quasi Einstein
soliton equation `6.2` holds everywhere with `2 m + r̂ - 2 λ + 2 = 12 ≠ 0`, yet:
1. the soliton is shrinking (`λ = -2 < 0`, not expanding) and `R̂` does not have constant sectional
   curvature (disproving Theorem 7.1, label `thm6.2`);
2. for `U = e₀, V = e₁`, `R̂_0(U, V)(grad f(0)) = 2 • e₁ ≠ 0` while the right-hand side of `6.1`
   evaluates to `0` (`(∇̂_V Q̂)U - (∇̂_U Q̂)V = 2 • e₁` cancels `-2 • e₁`), disproving Lemma 7.1
   (label `lem1`, eq. `6.1`);
3. the tensor gradient `m`-quasi Einstein soliton equation `a8` fails. -/
theorem counterexample_gradientMQuasiEinsteinSoliton_op_euclid3 :
    let f := euclid3CoordZeroMul (-2)
    let cov := semiSymmetricNonMetricConnection 𝓘(ℝ, E3) E3 euclid3UnitXi
    let U : Π y : E3, TangentSpace 𝓘(ℝ, E3) y := fun y ↦ euclid3FrameVec y 0
    let V : Π y : E3, TangentSpace 𝓘(ℝ, E3) y := fun y ↦ euclid3FrameVec y 1
    let QHat := cov.ricciOperator
    let derivQ (X Y : Π y : E3, TangentSpace 𝓘(ℝ, E3) y) (y : E3) :=
      cov (fun z ↦ QHat z (Y z)) y (X y) - QHat y (cov Y y (X y))
    let x₀ : E3 := 0
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ) ∞ f ∧
      IsGradientMQuasiEinsteinSolitonOp 𝓘(ℝ, E3) euclid3UnitXi f (-2) 2 ∧
      2 * (2 : ℝ) + cov.scalarCurvature x₀ - 2 * (-2 : ℝ) + 2 ≠ 0 ∧
      ¬ (0 < (-2 : ℝ)) ∧
      ¬ IsGradientMQuasiEinsteinSolitonTensor 𝓘(ℝ, E3) euclid3UnitXi f (-2) 2 ∧
      cov.curvatureTensor x₀ (U x₀) (V x₀) (mgradient 𝓘(ℝ, E3) f x₀) ≠
        derivQ V U x₀ - derivQ U V x₀ +
          ((-2 : ℝ) / 2) •
              (mvfderiv 𝓘(ℝ, E3) f x₀ (V x₀) • U x₀ -
                mvfderiv 𝓘(ℝ, E3) f x₀ (U x₀) • V x₀) +
            (1 / (2 : ℝ)) •
              (mvfderiv 𝓘(ℝ, E3) f x₀ (U x₀) • QHat x₀ (V x₀) -
                mvfderiv 𝓘(ℝ, E3) f x₀ (V x₀) • QHat x₀ (U x₀)) ∧
      ¬ ∃ κ : ℝ, ∀ u v w : TangentSpace 𝓘(ℝ, E3) x₀,
        cov.curvatureTensor x₀ u v w = κ • (⟪v, w⟫_ℝ • u - ⟪u, w⟫_ℝ • v) := by
  intro f cov U V QHat derivQ x₀
  refine ⟨contMDiff_euclid3CoordZeroMul (-2), ?_, ?_, by norm_num, ?_, ?_,
    not_const_curv_ssnmc_euclid3 x₀⟩
  · rw [isGradientMQuasiEinsteinSolitonOp_iff]
    intro x u
    rw [ssnmc_mgradient_euclid3CoordZeroMul, ssnmc_ricciOperator_euclid3,
      mgradient_euclid3CoordZeroMul, real_inner_smul_right]
    module
  · rw [ssnmc_scalarCurvature_euclid3]
    norm_num
  · intro hten
    have h1 := (isGradientMQuasiEinsteinSolitonTensor_iff 𝓘(ℝ, E3) euclid3UnitXi f (-2) 2).mp
      hten x₀ (euclid3FrameVec x₀ 1) (euclid3FrameVec x₀ 1)
    rw [ssnmc_ricciTensor_euclid3, ssnmcHessian_euclid3CoordZeroMul,
      mvfderiv_euclid3CoordZeroMul, inner_euclid3FrameVec, inner_euclid3FrameVec] at h1
    simp only [Fin.reduceEq, ↓reduceIte, mul_zero, neg_zero, add_zero, sub_zero] at h1
    norm_num at h1
  · intro heq
    have hLHS :
        cov.curvatureTensor x₀ (U x₀) (V x₀) (mgradient 𝓘(ℝ, E3) f x₀) =
          (2 : ℝ) • euclid3FrameVec x₀ 1 := by
      rw [mgradient_euclid3CoordZeroMul, map_smul, ssnmc_curvatureTensor_euclid3]
      dsimp only [U, V]
      rw [inner_euclid3FrameVec, inner_euclid3FrameVec]
      simp only [Fin.reduceEq, ↓reduceIte, one_smul]
      module
    have hQU : (fun z ↦ QHat z (U z)) =
        fun _ : E3 ↦ (2 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
      ext z
      dsimp only [QHat, U]
      rw [ssnmc_ricciOperator_euclid3, inner_euclid3FrameVec]
      simp only [↓reduceIte, mul_one]
      rfl
    have hQV : (fun z ↦ QHat z (V z)) = fun _ : E3 ↦ (0 : E3) := by
      ext z
      dsimp only [QHat, V]
      rw [ssnmc_ricciOperator_euclid3, inner_euclid3FrameVec]
      simp only [Fin.reduceEq, ↓reduceIte, mul_zero, zero_smul]
      rfl
    have hUconst : U = fun _ : E3 ↦ EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
      ext z; rfl
    have hVconst : V = fun _ : E3 ↦ EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
      ext z; rfl
    have hdVU : derivQ V U x₀ = (2 : ℝ) • euclid3FrameVec x₀ 1 := by
      dsimp only [derivQ]
      rw [semiSymmetricNonMetricConnection_apply, semiSymmetricNonMetricConnection_apply]
      have hlc1 : leviCivitaConnection 𝓘(ℝ, E3) E3 (fun z ↦ QHat z (U z)) x₀ (V x₀) = 0 := by
        rw [hQU, leviCivitaConnection_const_model_space]; rfl
      have hlc2 : leviCivitaConnection 𝓘(ℝ, E3) E3 U x₀ (V x₀) = 0 := by
        rw [hUconst, leviCivitaConnection_const_model_space]; rfl
      rw [hlc1, hlc2, zero_add, zero_add]
      have hQ0 : QHat x₀ (U x₀) = (2 : ℝ) • euclid3FrameVec x₀ 0 := by
        dsimp only [QHat, U]
        rw [ssnmc_ricciOperator_euclid3, inner_euclid3FrameVec]
        simp
      have hQ1 : QHat x₀ (V x₀) = 0 := by
        dsimp only [QHat, V]
        rw [ssnmc_ricciOperator_euclid3, inner_euclid3FrameVec]
        simp
      rw [hQ0, real_inner_smul_left, euclid3UnitXi_def, inner_euclid3FrameVec]
      simp only [↓reduceIte, mul_one, one_smul, hQ1, sub_zero]
      rfl
    have hdUV : derivQ U V x₀ = 0 := by
      dsimp only [derivQ]
      rw [semiSymmetricNonMetricConnection_apply, semiSymmetricNonMetricConnection_apply]
      have hlc1 : leviCivitaConnection 𝓘(ℝ, E3) E3 (fun z ↦ QHat z (V z)) x₀ (U x₀) = 0 := by
        rw [hQV, leviCivitaConnection_const_model_space]; rfl
      have hlc2 : leviCivitaConnection 𝓘(ℝ, E3) E3 V x₀ (U x₀) = 0 := by
        rw [hVconst, leviCivitaConnection_const_model_space]; rfl
      rw [hlc1, hlc2, zero_add, zero_add]
      have hQ1 : QHat x₀ (V x₀) = 0 := by
        dsimp only [QHat, V]
        rw [ssnmc_ricciOperator_euclid3, inner_euclid3FrameVec]
        simp
      have hV0 : ⟪V x₀, euclid3UnitXi x₀⟫_ℝ = 0 := by
        dsimp only [V]; rw [euclid3UnitXi_def, inner_euclid3FrameVec]; simp
      rw [hQ1, inner_zero_left, zero_smul, hV0, zero_smul, map_zero, sub_zero]
    rw [hLHS, hdVU, hdUV] at heq
    dsimp only [QHat, U, V] at heq
    rw [mvfderiv_euclid3CoordZeroMul, mvfderiv_euclid3CoordZeroMul,
      ssnmc_ricciOperator_euclid3, ssnmc_ricciOperator_euclid3,
      inner_euclid3FrameVec, inner_euclid3FrameVec] at heq
    simp only [Fin.reduceEq, ↓reduceIte, mul_zero, mul_one, zero_smul, sub_zero, smul_zero,
      add_zero] at heq
    have h2 : (2 : ℝ) • euclid3FrameVec x₀ 1 = 0 := by
      convert heq using 1
      module
    exact euclid3FrameVec_ne_zero x₀ 1 ((smul_eq_zero.mp h2).resolve_left two_ne_zero)

/-- Non-trivial (`m = 1, λ = 0, f(x) = x₀`) witness for the tensor gradient `m`-quasi Einstein
soliton equation `a8` on Euclidean three-space with unit parallel `ξ = e₀`. -/
theorem witness_gradientMQuasiEinsteinSolitonTensor_euclid3 :
    let f := euclid3CoordZeroMul 1
    let x₀ : E3 := 0
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ) ∞ f ∧
      IsGradientMQuasiEinsteinSolitonTensor 𝓘(ℝ, E3) euclid3UnitXi f 0 1 ∧
      mvfderiv 𝓘(ℝ, E3) f x₀ (euclid3UnitXi x₀) ≠ 0 := by
  intro f x₀
  refine ⟨contMDiff_euclid3CoordZeroMul 1, ?_, ?_⟩
  · rw [isGradientMQuasiEinsteinSolitonTensor_iff]
    intro x u v
    rw [ssnmc_ricciTensor_euclid3, ssnmcHessian_euclid3CoordZeroMul,
      mvfderiv_euclid3CoordZeroMul, mvfderiv_euclid3CoordZeroMul]
    ring
  · rw [mvfderiv_euclid3CoordZeroMul, euclid3UnitXi_def, inner_euclid3FrameVec]
    simp

end CounterexamplesAndWitnesses

end Papers.arxiv_2402_15846

end
