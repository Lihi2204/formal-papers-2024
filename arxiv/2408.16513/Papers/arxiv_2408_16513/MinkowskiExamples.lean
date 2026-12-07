module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Blixt, Alejandro Jiménez Cano, Aneta
   Wojnar, "Foliation-generating observers under Lorentz transformations", arXiv:2408.16513
   (v2), https://arxiv.org/abs/2408.16513, DOI: https://doi.org/10.3390/sym16101384. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_16513.ChartMetrics
public import Papers.arxiv_2408_16513.Kinematics
public import Papers.arxiv_2408_16513.LorentzTransform

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Minkowski Spacetime Observers and Foliation Examples

This module formalizes the Nijenhuis-tensor foliation characterization of Section 2.2.3 and the
flat-spacetime constant, global splitting, trivial-tetrad, and Rindler observer examples of
Sections 2.2.1, 2.2.3, and 4.1 of Blixt, Jiménez Cano, and Wojnar, *Foliation-generating observers
under Lorentz transformations* (`arXiv:2408.16513v2`), on open chart domains of `(m + 1)`- and
`4`-dimensional Minkowski spacetime under standard Lean axioms.

## Main declarations

* `AlmostProductStructure.nijenhuis`, `AlmostProductStructure.nijenhuis_apply_mlieBracket`,
  `ObserverField.nijenhuis_eq_eight_vorticity`,
  `ObserverField.nijenhuis_eq_zero_iff_vorticity_eq_zero`: tensorial Nijenhuis tensor of an
  almost-product structure `P` and equivalence of `N_P = 0` with `ω = 0` (Sec. 2.2.3).
* `minkowskiMetric`, `minkowskiConstObserver`, `minkowskiConstObserver4`: the `(m + 1)`-dimensional
  and `4`-dimensional constant observer fields `u = (1, 0, ..., 0)` with vanishing kinematic
  tensors and totally geodesic spatial foliations.
* `minkowskiGlobalSplit`, `minkowskiTimeFiber`, `minkowskiSpaceSlice`: the global smooth `(3 + 1)`
  product splitting `ℝ⁴ ≃ ℝ × ℝ³` whose fibers integrate `timelikeDist` and `spatialDist`.
* `minkowskiTrivialTetrad4`, `minkowskiTrivialOrthonormalTetrad4`, `minkowskiLorentzTetrad4`,
  `minkowskiLorentzObserver4`: the trivial Cartesian tetrad `e_A^μ = δ_A^μ`, its bundled
  `OrthonormalTetrad 3 (minkowskiMetric4 U)`, and the coordinate Lorentz action
  `\tilde{e}_A^μ = ξ^μ_ν e_A^ν`.
* `rindlerWedge4`, `rindlerObserver4`: the right Rindler wedge `{x | |x₀| < x₁}` and unit Rindler
  observer `u = (x₁, x₀, 0, 0) / √(x₁² - x₀²)`, with nonzero acceleration, vanishing vorticity,
  expansion, and shear, and totally geodesic spatial foliation.

## Source correspondence

* `mainv2.tex` (`arXiv:2408.16513v2`):
  - Sec. 2.2.3 (line 226): `AlmostProductStructure.nijenhuis`,
    `AlmostProductStructure.nijenhuis_apply_mlieBracket`,
    `ObserverField.nijenhuis_eq_eight_vorticity`,
    `ObserverField.nijenhuis_eq_zero_iff_vorticity_eq_zero`.
  - Sec. 2.2.1, Eqs. `\eqref{constant}`, `\eqref{global}`, `\eqref{rindler}` (lines 145–159) &
    Sec. 2.2.3 (lines 228–231): `minkowskiConstObserver`, `minkowskiConstObserver4`,
    `minkowskiGlobalSplit`, `rindlerWedge4`, `rindlerObserver4`.
  - Sec. 4.1, Eq. `\eqref{eq:MinktrivialOb}` & Eqs. (367)–(371) (lines 350–373):
    `minkowskiTrivialTetrad4`, `minkowskiTrivialOrthonormalTetrad4`, `minkowskiLorentzTetrad4`,
    `minkowskiLorentzObserver4`.

## Formalization notes

* Sec. 2.2.1, Eq. `\eqref{rindler}` (line 156): the printed formula
  `u^μ = (x / (x² - t²), t / (x² - t²), 0, ..., 0)` has `η_{μν} u^μ u^ν = -(x² - t²)⁻¹ ≠ -1` off
  the unit hyperbola (`rindlerUnnormalized_norm_ne_neg_one`); normalizing to unit timelike length
  gives `rindlerObserver4` with denominator `√(x² - t²)` on `rindlerWedge4`.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter LinearMap Manifold Module Set TauCeti
  TauCeti.Manifold Topology VectorField
open scoped Bundle ContDiff Manifold Matrix

namespace Papers.arxiv_2408_16513

/-! ### 1. Nijenhuis Tensor Equivalence for Almost-Product Structures and Observers -/

section Nijenhuis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)} [FiniteDimensional ℝ E]

/-- The pointwise **Nijenhuis tensor** `N_P` of an almost-product structure `P`, defined
tensorially as `8 • (A_P + A_{-P})` (`8 • (P.configAntisym x + P.neg.configAntisym x)`). -/
def AlmostProductStructure.nijenhuis (P : AlmostProductStructure g) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  (8 : ℝ) • (P.configAntisym x + P.neg.configAntisym x)

/-- Definition lemma for `AlmostProductStructure.nijenhuis`. -/
theorem AlmostProductStructure.nijenhuis_def (P : AlmostProductStructure g) (x : M) :
    P.nijenhuis x = (8 : ℝ) • (P.configAntisym x + P.neg.configAntisym x) := by
  unfold AlmostProductStructure.nijenhuis; rfl

/-- Pointwise evaluation of `AlmostProductStructure.nijenhuis`. -/
@[simp] theorem AlmostProductStructure.nijenhuis_apply (P : AlmostProductStructure g) (x : M)
    (v w : TangentSpace I x) :
    P.nijenhuis x v w = (8 : ℝ) • (P.configAntisym x v w + P.neg.configAntisym x v w) := by
  rw [AlmostProductStructure.nijenhuis_def]; rfl

private theorem AlmostProductStructure.nijenhuis_apply_pos (P : AlmostProductStructure g)
    {X Y : Π y : M, TangentSpace I y} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    let Xpos : Π y : M, TangentSpace I y := fun y ↦ P.proj y (X y)
    let Ypos : Π y : M, TangentSpace I y := fun y ↦ P.proj y (Y y)
    mlieBracket I Xpos Ypos x + P x (P x (mlieBracket I Xpos Ypos x)) -
        P x (mlieBracket I Xpos Ypos x) - P x (mlieBracket I Xpos Ypos x) =
      (8 : ℝ) • P.configAntisym x (X x) (Y x) := by
  intro Xpos Ypos
  have ht : g.leviCivitaConnection.IsTorsionFree :=
    (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).2
      g.isLeviCivitaConnection_leviCivitaConnection.torsion
  have hXp : MDiffAt (T% Xpos) x := P.mdifferentiableAt_proj hX
  have hYp : MDiffAt (T% Ypos) x := P.mdifferentiableAt_proj hY
  have hbr : mlieBracket I Xpos Ypos x =
      g.leviCivitaConnection Ypos x (Xpos x) - g.leviCivitaConnection Xpos x (Ypos x) :=
    ((CovariantDerivative.isTorsionFree_iff _).mp ht hXp hYp).symm
  have hA : (8 : ℝ) • P.configAntisym x (X x) (Y x) =
      (4 : ℝ) • P.perpProj x (mlieBracket I Xpos Ypos x) := by
    rw [AlmostProductStructure.configAntisym_apply, P.configTensor_apply_eq_perpProj_cov hY,
      P.configTensor_apply_eq_perpProj_cov hX, ← map_sub, ← hbr, smul_smul]; norm_num
  rw [hA, P.apply_apply, P.perpProj_apply, smul_smul]; norm_num; module

private theorem AlmostProductStructure.nijenhuis_apply_neg (P : AlmostProductStructure g)
    {X Y : Π y : M, TangentSpace I y} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    let Xneg : Π y : M, TangentSpace I y := fun y ↦ P.perpProj y (X y)
    let Yneg : Π y : M, TangentSpace I y := fun y ↦ P.perpProj y (Y y)
    mlieBracket I Xneg Yneg x + P x (P x (mlieBracket I Xneg Yneg x)) +
        P x (mlieBracket I Xneg Yneg x) + P x (mlieBracket I Xneg Yneg x) =
      (8 : ℝ) • P.neg.configAntisym x (X x) (Y x) := by
  intro Xneg Yneg
  have ht : g.leviCivitaConnection.IsTorsionFree :=
    (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).2
      g.isLeviCivitaConnection_leviCivitaConnection.torsion
  have hXn : MDiffAt (T% Xneg) x := by
    simpa only [Xneg, ← P.neg_proj] using P.neg.mdifferentiableAt_proj hX
  have hYn : MDiffAt (T% Yneg) x := by
    simpa only [Yneg, ← P.neg_proj] using P.neg.mdifferentiableAt_proj hY
  have hbr : mlieBracket I Xneg Yneg x =
      g.leviCivitaConnection Yneg x (Xneg x) - g.leviCivitaConnection Xneg x (Yneg x) :=
    ((CovariantDerivative.isTorsionFree_iff _).mp ht hXn hYn).symm
  have hA : (8 : ℝ) • P.neg.configAntisym x (X x) (Y x) =
      (4 : ℝ) • P.proj x (mlieBracket I Xneg Yneg x) := by
    rw [AlmostProductStructure.configAntisym_apply,
      P.neg.configTensor_apply_eq_perpProj_cov hY,
      P.neg.configTensor_apply_eq_perpProj_cov hX, P.neg_perpProj, P.neg_perpProj]
    have hY' : (fun y ↦ P.neg.proj y (Y y)) = Yneg := funext fun y ↦ P.neg_proj y (Y y)
    have hX' : (fun y ↦ P.neg.proj y (X y)) = Xneg := funext fun y ↦ P.neg_proj y (X y)
    rw [hY', hX', P.neg_proj, P.neg_proj]
    change (8 : ℝ) • (2⁻¹ : ℝ) • (P.proj x (g.leviCivitaConnection Yneg x (Xneg x)) -
      P.proj x (g.leviCivitaConnection Xneg x (Yneg x))) = _
    rw [← map_sub, ← hbr, smul_smul]; norm_num
  rw [hA, P.apply_apply, P.proj_apply, smul_smul]; norm_num; module

/-- Lie-bracket characterization of the Nijenhuis tensor of an almost-product structure `P`:
for any vector fields `X, Y` differentiable at `x`,
`N_P(X, Y) = [PX, PY] + P²[X, Y] - P[PX, Y] - P[X, PY]`. -/
theorem AlmostProductStructure.nijenhuis_apply_mlieBracket (P : AlmostProductStructure g)
    {X Y : Π y : M, TangentSpace I y} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    P.nijenhuis x (X x) (Y x) =
      mlieBracket I (fun y ↦ P y (X y)) (fun y ↦ P y (Y y)) x +
        P x (P x (mlieBracket I X Y x)) -
        P x (mlieBracket I (fun y ↦ P y (X y)) Y x) -
        P x (mlieBracket I X (fun y ↦ P y (Y y)) x) := by
  let Xpos : Π y : M, TangentSpace I y := fun y ↦ P.proj y (X y)
  let Xneg : Π y : M, TangentSpace I y := fun y ↦ P.perpProj y (X y)
  let Ypos : Π y : M, TangentSpace I y := fun y ↦ P.proj y (Y y)
  let Yneg : Π y : M, TangentSpace I y := fun y ↦ P.perpProj y (Y y)
  have hXp : MDiffAt (T% Xpos) x := P.mdifferentiableAt_proj hX
  have hYp : MDiffAt (T% Ypos) x := P.mdifferentiableAt_proj hY
  have hXn : MDiffAt (T% Xneg) x := by
    simpa only [Xneg, ← P.neg_proj] using P.neg.mdifferentiableAt_proj hX
  have hYn : MDiffAt (T% Yneg) x := by
    simpa only [Yneg, ← P.neg_proj] using P.neg.mdifferentiableAt_proj hY
  have hXeq : X = Xpos + Xneg := funext fun y ↦ (P.proj_add_perpProj y (X y)).symm
  have hYeq : Y = Ypos + Yneg := funext fun y ↦ (P.proj_add_perpProj y (Y y)).symm
  have hPXeq : (fun y ↦ P y (X y)) = Xpos - Xneg :=
    funext fun y ↦ (P.proj_sub_perpProj y (X y)).symm
  have hPYeq : (fun y ↦ P y (Y y)) = Ypos - Yneg :=
    funext fun y ↦ (P.proj_sub_perpProj y (Y y)).symm
  have hXp_neg : MDiffAt (T% (-Xneg)) x := mdifferentiableAt_neg_section hXn
  have hYp_neg : MDiffAt (T% (-Yneg)) x := mdifferentiableAt_neg_section hYn
  have h1 : mlieBracket I (fun y ↦ P y (X y)) (fun y ↦ P y (Y y)) x =
      mlieBracket I Xpos Ypos x - mlieBracket I Xpos Yneg x -
        mlieBracket I Xneg Ypos x + mlieBracket I Xneg Yneg x := by
    rw [hPXeq, hPYeq, sub_eq_add_neg Xpos, sub_eq_add_neg Ypos, mlieBracket_add_left hXp hXp_neg,
      mlieBracket_add_right hYp hYp_neg, mlieBracket_add_right hYp hYp_neg]
    simp only [VectorField.mlieBracket_neg_right, VectorField.mlieBracket_neg_left]; abel
  have h2 : mlieBracket I X Y x = mlieBracket I Xpos Ypos x + mlieBracket I Xpos Yneg x +
      mlieBracket I Xneg Ypos x + mlieBracket I Xneg Yneg x := by
    rw [hXeq, hYeq, mlieBracket_add_left hXp hXn, mlieBracket_add_right hYp hYn,
      mlieBracket_add_right hYp hYn]; abel
  have h3 : mlieBracket I (fun y ↦ P y (X y)) Y x =
      mlieBracket I Xpos Ypos x + mlieBracket I Xpos Yneg x -
        mlieBracket I Xneg Ypos x - mlieBracket I Xneg Yneg x := by
    rw [hPXeq, hYeq, sub_eq_add_neg Xpos, mlieBracket_add_left hXp hXp_neg,
      mlieBracket_add_right hYp hYn, mlieBracket_add_right hYp hYn]
    simp only [VectorField.mlieBracket_neg_left]; abel
  have h4 : mlieBracket I X (fun y ↦ P y (Y y)) x =
      mlieBracket I Xpos Ypos x - mlieBracket I Xpos Yneg x +
        mlieBracket I Xneg Ypos x - mlieBracket I Xneg Yneg x := by
    rw [hXeq, hPYeq, sub_eq_add_neg Ypos, mlieBracket_add_left hXp hXn,
      mlieBracket_add_right hYp hYp_neg, mlieBracket_add_right hYp hYp_neg]
    simp only [VectorField.mlieBracket_neg_right]; abel
  have hpos := P.nijenhuis_apply_pos hX hY
  have hneg := P.nijenhuis_apply_neg hX hY
  dsimp only [Xpos, Xneg, Ypos, Yneg] at hpos hneg h1 h2 h3 h4 ⊢
  rw [P.nijenhuis_apply, smul_add, ← hpos, ← hneg, h1, h2, h3, h4]
  simp only [map_add, map_sub, P.apply_apply]; abel

/-- For any observer field `u`, the Nijenhuis tensor of `u.almostProduct` equals `-8 • ω ⊗ u`
because the timelike `1`-distribution is always involutive (`A_⊥ = 0`). -/
theorem ObserverField.nijenhuis_eq_eight_vorticity (u : ObserverField g) (x : M)
    (v w : TangentSpace I x) :
    u.almostProduct.nijenhuis x v w = (-8 * u.vorticity x v w) • u x := by
  have hneg : u.almostProduct.neg.configAntisym x = 0 :=
    (AlmostProductStructure.isDistFoliation_def _).mp u.timelikeDist_isDistFoliation x
  rw [AlmostProductStructure.nijenhuis_apply, hneg, LinearMap.zero_apply,
    LinearMap.zero_apply, add_zero, u.almostProduct_configAntisym_apply, smul_smul]; congr 1; ring

/-- For any observer field `u`, the spatial distribution is vorticity-free (`ω = 0`) if and only if
the Nijenhuis tensor of `u.almostProduct` vanishes everywhere. -/
theorem ObserverField.nijenhuis_eq_zero_iff_vorticity_eq_zero (u : ObserverField g) :
    (∀ x : M, u.almostProduct.nijenhuis x = 0) ↔ ∀ x : M, u.vorticity x = 0 := by
  refine forall_congr' fun x ↦ ?_
  constructor
  · intro h; ext v w; have h0 := congrArg (fun N ↦ N v w) h
    rw [u.nijenhuis_eq_eight_vorticity, LinearMap.zero_apply, LinearMap.zero_apply,
      smul_eq_zero] at h0
    have h8 : -8 * u.vorticity x v w = 0 := h0.resolve_right (u.apply_ne_zero x)
    change u.vorticity x v w = 0; linarith
  · intro h; ext v w; simp [u.nijenhuis_eq_eight_vorticity, h]

end Nijenhuis

/-! ### Internal Coordinate Calculus Helpers -/

/-- Vanishing of a bilinear form on `TangentSpace` follows from vanishing on all pairs of
coordinate basis vectors `chartCoordBasis U x`. -/
theorem bilinear_eq_zero_of_chartCoordBasis {n : ℕ}
    {U : TopologicalSpace.Opens (Fin n → ℝ)} {x : U}
    (B : LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, Fin n → ℝ) x))
    (h : ∀ μ ν : Fin n, B (chartCoordBasis U x μ) (chartCoordBasis U x ν) = 0) :
    B = 0 := by
  ext v w
  rw [tangent_eq_sum_chartCoordBasis U x v, tangent_eq_sum_chartCoordBasis U x w]
  simp [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, h]

/-- Matrix representation `diag(-1, 1, 1, 1)` of `minkowskiMatrix4`. -/
theorem minkowskiMatrix4_eq : minkowskiMatrix4 = Matrix.diagonal ![-1, 1, 1, 1] := by
  let x₀ : (⊤ : TopologicalSpace.Opens (Fin 4 → ℝ)) := ⟨0, trivial⟩
  ext μ ν
  rw [← minkowskiMetric4_apply_basis ⊤ x₀ μ ν, minkowskiMetric4_apply,
    chartTangentEquiv_chartCoordBasis, chartTangentEquiv_chartCoordBasis]
  fin_cases μ <;> fin_cases ν <;> simp [Matrix.diagonal]

/-- Pairing any tangent vector `w` with the `μ`-th coordinate basis vector under `minkowskiMetric4`.
-/
theorem minkowskiMetric4_apply_basis_right (U : TopologicalSpace.Opens (Fin 4 → ℝ))
    (x : U) (w : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) (μ : Fin 4) :
    minkowskiMetric4 U x w (chartCoordBasis U x μ) =
      minkowskiMatrix4 μ μ * chartTangentEquiv U x w μ := by
  rw [minkowskiMetric4_apply, chartTangentEquiv_chartCoordBasis, minkowskiMatrix4_eq]
  fin_cases μ <;> simp [Matrix.diagonal]

/-- Coordinate formula for the `μ`-th component of the Levi-Civita covariant derivative of a smooth
vector field `V` in 4D Minkowski spacetime. -/
theorem minkowskiMetric4_covDeriv_coord (U : TopologicalSpace.Opens (Fin 4 → ℝ))
    (V : (Fin 4 → ℝ) → (Fin 4 → ℝ))
    (hV : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ V x i) U)
    (x : U) (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) (μ : Fin 4) :
    chartTangentEquiv U x
        ((minkowskiMetric4 U).leviCivitaConnection (chartVecSection U V hV) x v) μ =
      ∑ ν : Fin 4, chartTangentEquiv U x v ν * partialDeriv (fun y ↦ V y μ) ν x.1 := by
  have hV_diff : DifferentiableAt ℝ V x.1 :=
    ((contDiffOn_pi.mpr hV).contDiffAt (U.isOpen.mem_nhds x.2)).differentiableAt (by simp)
  have hproj (ν : Fin 4) :
      fderiv ℝ V x.1 (Pi.single ν (1 : ℝ)) μ = partialDeriv (fun y ↦ V y μ) ν x.1 := by
    have hp : fderiv ℝ (fun y ↦ V y μ) x.1 =
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) μ).comp (fderiv ℝ V x.1) :=
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) μ).hasFDerivAt).comp
        x.1 hV_diff.hasFDerivAt).fderiv
    simp [partialDeriv_def, hp]
  rw [minkowskiMetric4_covDeriv]
  have hw : chartTangentEquiv U x v =
      ∑ ν : Fin 4, chartTangentEquiv U x v ν • Pi.single ν (1 : ℝ) := by
    ext i; simp [Pi.single_apply]
  conv_lhs => rw [hw, map_sum]
  simp [hproj]

/-- Coordinate components `∇_ν u_μ + \dot{u}_μ u_ν` used to compute vorticity, extrinsic
curvature, and shear in 4D Minkowski spacetime. -/
def covAccel4 {U : TopologicalSpace.Opens (Fin 4 → ℝ)}
    (u : ObserverField (minkowskiMetric4 U)) (x : U) (μ ν : Fin 4) : ℝ :=
  minkowskiMetric4 U x
      ((minkowskiMetric4 U).leviCivitaConnection u x (chartCoordBasis U x ν))
      (chartCoordBasis U x μ) +
    minkowskiMetric4 U x (u.accel x) (chartCoordBasis U x μ) *
      minkowskiMetric4 U x (u x) (chartCoordBasis U x ν)

/-- Definition lemma for `covAccel4`. -/
theorem covAccel4_def {U : TopologicalSpace.Opens (Fin 4 → ℝ)}
    (u : ObserverField (minkowskiMetric4 U)) (x : U) (μ ν : Fin 4) :
    covAccel4 u x μ ν =
      minkowskiMetric4 U x
          ((minkowskiMetric4 U).leviCivitaConnection u x (chartCoordBasis U x ν))
          (chartCoordBasis U x μ) +
        minkowskiMetric4 U x (u.accel x) (chartCoordBasis U x μ) *
          minkowskiMetric4 U x (u x) (chartCoordBasis U x ν) := by
  unfold covAccel4; rfl

/-- Basis evaluation of `u.vorticity` in terms of `covAccel4`. -/
theorem vorticity_basis_eq_covAccel4 {U : TopologicalSpace.Opens (Fin 4 → ℝ)}
    (u : ObserverField (minkowskiMetric4 U)) (x : U) (μ ν : Fin 4) :
    u.vorticity x (chartCoordBasis U x μ) (chartCoordBasis U x ν) =
      (2⁻¹ : ℝ) * (covAccel4 u x μ ν - covAccel4 u x ν μ) := by
  rw [ObserverField.vorticity_apply, covAccel4_def, covAccel4_def]; ring

/-- Basis evaluation of `u.extrinsicCurv` in terms of `covAccel4`. -/
theorem extrinsicCurv_basis_eq_covAccel4 {U : TopologicalSpace.Opens (Fin 4 → ℝ)}
    (u : ObserverField (minkowskiMetric4 U)) (x : U) (μ ν : Fin 4) :
    u.extrinsicCurv x (chartCoordBasis U x μ) (chartCoordBasis U x ν) =
      (2⁻¹ : ℝ) * (covAccel4 u x μ ν + covAccel4 u x ν μ) := by
  rw [ObserverField.extrinsicCurv_apply, covAccel4_def, covAccel4_def]; ring

/-- Expression for `u.shear` in 4D Minkowski spacetime in terms of `extrinsicCurv`, `expansion`,
and `spatialProj`. -/
theorem shear_apply_eq_extrinsicCurv_sub {U : TopologicalSpace.Opens (Fin 4 → ℝ)}
    (u : ObserverField (minkowskiMetric4 U)) (x : U)
    (v w : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    u.shear x v w = u.extrinsicCurv x v w - (1 / 3 : ℝ) * u.expansion x * u.spatialProj x v w := by
  have h := u.extrinsicCurv_eq_shear_add x v w
  rw [Module.finrank_pi, Fintype.card_fin] at h; linarith

/-- Smoothness of the `i`-th coordinate projection on `Fin 4 → ℝ`. -/
theorem contDiff_coord4 (i : Fin 4) : ContDiff ℝ ∞ (fun x : Fin 4 → ℝ ↦ x i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).contDiff

/-- Partial-derivative quotient rule for `f / √s` at a point where `0 < s x`. -/
theorem partialDeriv_div_sqrt {n : ℕ} {f s : (Fin n → ℝ) → ℝ} {μ : Fin n}
    {x : Fin n → ℝ} (hf : DifferentiableAt ℝ f x) (hs : DifferentiableAt ℝ s x)
    (hs_pos : 0 < s x) :
    partialDeriv (fun y ↦ f y / √(s y)) μ x =
      (2 * s x * partialDeriv f μ x - f x * partialDeriv s μ x) / (2 * √(s x) ^ 3) := by
  have hs_ne : s x ≠ 0 := hs_pos.ne'
  have hsqrt_ne : √(s x) ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
  have hsq : √(s x) ^ 2 = s x := Real.sq_sqrt hs_pos.le
  let φ : ℝ → ℝ := fun t ↦ (√t)⁻¹
  have hinv_diff : DifferentiableAt ℝ φ (s x) :=
    (Real.hasDerivAt_sqrt hs_ne).differentiableAt.inv hsqrt_ne
  have hinv_deriv : deriv φ (s x) = -(1 / (2 * √(s x) ^ 3)) := by
    have hd : HasDerivAt φ (-(1 / (2 * √(s x))) / √(s x) ^ 2) (s x) :=
      (Real.hasDerivAt_sqrt hs_ne).inv hsqrt_ne
    rw [hd.deriv]; field_simp [hsqrt_ne]
  have hdiv_eq : (fun y ↦ f y / √(s y)) = fun y ↦ f y * φ (s y) := by
    funext y; exact div_eq_mul_inv _ _
  have hmul : partialDeriv (fun y ↦ f y * φ (s y)) μ x =
      partialDeriv f μ x * φ (s x) + f x * partialDeriv (fun y ↦ φ (s y)) μ x :=
    partialDeriv_mul hf (hinv_diff.comp x hs)
  have hcomp : partialDeriv (fun y ↦ φ (s y)) μ x = deriv φ (s x) * partialDeriv s μ x :=
    partialDeriv_comp_scalar (φ := φ) hinv_diff hs
  have hφ : φ (s x) = (√(s x))⁻¹ := rfl
  rw [hdiv_eq, hmul, hcomp, hφ, hinv_deriv]
  have hval : partialDeriv f μ x * (√(s x))⁻¹ +
      f x * (-(1 / (2 * √(s x) ^ 3)) * partialDeriv s μ x) =
      (2 * √(s x) ^ 2 * partialDeriv f μ x - f x * partialDeriv s μ x) /
        (2 * √(s x) ^ 3) := by
    field_simp [hsqrt_ne]; ring
  rw [hval, hsq]

/-! ### 2. Constant Observer, Trivial Tetrad, and Global `(3 + 1)` Splitting -/

section ConstantObserver

private theorem minkowskiDiag_ne_zero (m : ℕ) (j : Fin (m + 1)) : minkowskiDiag m j ≠ 0 := by
  refine Fin.cases ?_ ?_ j <;> simp

/-- The `(m + 1)`-dimensional Minkowski metric `diag(-1, 1, ..., 1)` on an open chart domain
`U ⊆ ℝ^{m+1}`. -/
def minkowskiMetric (m : ℕ) (U : TopologicalSpace.Opens (Fin (m + 1) → ℝ)) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin (m + 1) → ℝ)) (M := U) :=
  chartMetricOfDiag U (fun _ ↦ minkowskiDiag m) (fun _ ↦ contDiffOn_const)
    (fun _ _ j ↦ minkowskiDiag_ne_zero m j)

/-- Coordinate evaluation of `minkowskiMetric m U`. -/
@[simp]
theorem minkowskiMetric_apply (m : ℕ) (U : TopologicalSpace.Opens (Fin (m + 1) → ℝ))
    (x : U) (v w : TangentSpace 𝓘(ℝ, Fin (m + 1) → ℝ) x) :
    minkowskiMetric m U x v w =
      ∑ i : Fin (m + 1), minkowskiDiag m i *
        chartTangentEquiv U x v i * chartTangentEquiv U x w i :=
  chartMetricOfDiag_apply U (fun _ ↦ minkowskiDiag m) _ _ x v w

/-- Basis evaluation of `minkowskiMetric m U`. -/
theorem minkowskiMetric_apply_basis (m : ℕ) (U : TopologicalSpace.Opens (Fin (m + 1) → ℝ))
    (x : U) (μ ν : Fin (m + 1)) :
    minkowskiMetric m U x (chartCoordBasis U x μ) (chartCoordBasis U x ν) =
      if μ = ν then minkowskiDiag m μ else 0 :=
  chartMetricOfDiag_apply_basis U (fun _ ↦ minkowskiDiag m) _ _ x μ ν

/-- The `(m + 1)`-dimensional Minkowski metric has Lorentzian signature `(m, 1)`. -/
theorem isLorentzianMetric_minkowskiMetric (m : ℕ)
    (U : TopologicalSpace.Opens (Fin (m + 1) → ℝ)) :
    IsLorentzianMetric m (minkowskiMetric m U) :=
  isLorentzianMetric_chartMetricOfDiag U (fun _ ↦ minkowskiDiag m)
    (fun _ ↦ contDiffOn_const) (fun _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

/-- The constant observer `u = ∂_0 = (1, 0, ..., 0)` on an open subset `U` of `(m + 1)`-dimensional
Minkowski spacetime. -/
def minkowskiConstObserver (m : ℕ) (U : TopologicalSpace.Opens (Fin (m + 1) → ℝ)) :
    ObserverField (minkowskiMetric m U) where
  toContMDiffSection := chartCoordSection U 0
  norm_sq x := by rw [chartCoordSection_apply, minkowskiMetric_apply_basis]; simp

/-- Coordinate evaluation of `minkowskiConstObserver`. -/
@[simp]
theorem chartTangentEquiv_minkowskiConstObserver (m : ℕ)
    (U : TopologicalSpace.Opens (Fin (m + 1) → ℝ)) (x : U) :
    chartTangentEquiv U x (minkowskiConstObserver m U x) = Pi.single 0 (1 : ℝ) := by
  change chartTangentEquiv U x (chartCoordSection U 0 x) = Pi.single 0 (1 : ℝ); simp

/-- The Levi-Civita covariant derivative of `minkowskiConstObserver` vanishes identically. -/
@[simp] theorem minkowskiConstObserver_covDeriv (m : ℕ)
    (U : TopologicalSpace.Opens (Fin (m + 1) → ℝ)) (x : U)
    (v : TangentSpace 𝓘(ℝ, Fin (m + 1) → ℝ) x) :
    (minkowskiMetric m U).leviCivitaConnection (minkowskiConstObserver m U) x v = 0 := by
  let V₀ : (Fin (m + 1) → ℝ) → Fin (m + 1) → ℝ := fun _ ↦ Pi.single 0 (1 : ℝ)
  have hV₀ : ∀ i, ContDiffOn ℝ ∞ (fun y ↦ V₀ y i) U := fun _ ↦ contDiffOn_const
  have hsec : (⇑(minkowskiConstObserver m U) : Π y : U, TangentSpace 𝓘(ℝ, Fin (m + 1) → ℝ) y) =
      ⇑(chartVecSection U V₀ hV₀) := by
    funext y; apply (chartTangentEquiv U y).injective
    rw [chartTangentEquiv_chartVecSection]; exact chartTangentEquiv_minkowskiConstObserver m U y
  rw [hsec]
  refine ((minkowskiMetric m U).nondegenerate x).1 _ fun w ↦ ?_
  have hpair (ν μ : Fin (m + 1)) : minkowskiMetric m U x ((minkowskiMetric m U).leviCivitaConnection
      (chartVecSection U V₀ hV₀) x (chartCoordBasis U x ν)) (chartCoordBasis U x μ) = 0 := by
    have hb := chartMetricOfDiag_covDeriv_basis U (fun _ ↦ minkowskiDiag m)
      (fun _ ↦ contDiffOn_const) (fun _ _ j ↦ minkowskiDiag_ne_zero m j) V₀ hV₀ x ν μ
    simp only [V₀, partialDeriv_const, mul_zero, zero_mul, Finset.sum_const_zero, ite_self,
      add_zero, sub_zero] at hb
    unfold minkowskiMetric; exact hb
  change minkowskiMetric m U x ((minkowskiMetric m U).leviCivitaConnection
    (chartVecSection U V₀ hV₀) x v) w = 0
  rw [tangent_eq_sum_chartCoordBasis U x v, tangent_eq_sum_chartCoordBasis U x w]
  simp [map_sum, map_smul, hpair]

/-- The acceleration of `minkowskiConstObserver` vanishes everywhere. -/
@[simp] theorem minkowskiConstObserver_accel (m : ℕ)
    (U : TopologicalSpace.Opens (Fin (m + 1) → ℝ)) (x : U) :
    (minkowskiConstObserver m U).accel x = 0 := by
  rw [ObserverField.accel_def, minkowskiConstObserver_covDeriv]

/-- The extrinsic curvature of `minkowskiConstObserver` vanishes everywhere. -/
@[simp] theorem minkowskiConstObserver_extrinsicCurv (m : ℕ)
    (U : TopologicalSpace.Opens (Fin (m + 1) → ℝ)) (x : U) :
    (minkowskiConstObserver m U).extrinsicCurv x = 0 := by
  ext v w; simp [ObserverField.extrinsicCurv_apply]

/-- The expansion scalar of `minkowskiConstObserver` vanishes everywhere. -/
@[simp] theorem minkowskiConstObserver_expansion (m : ℕ)
    (U : TopologicalSpace.Opens (Fin (m + 1) → ℝ)) (x : U) :
    (minkowskiConstObserver m U).expansion x = 0 := by
  rw [← (minkowskiConstObserver m U).metricTrace_extrinsicCurv x,
    minkowskiConstObserver_extrinsicCurv, LinearMap.BilinForm.metricTrace_zero]

/-- The vorticity tensor of `minkowskiConstObserver` vanishes everywhere. -/
@[simp] theorem minkowskiConstObserver_vorticity (m : ℕ)
    (U : TopologicalSpace.Opens (Fin (m + 1) → ℝ)) (x : U) :
    (minkowskiConstObserver m U).vorticity x = 0 := by
  ext v w; simp [ObserverField.vorticity_apply]

/-- The shear tensor of `minkowskiConstObserver` vanishes everywhere. -/
@[simp] theorem minkowskiConstObserver_shear (m : ℕ)
    (U : TopologicalSpace.Opens (Fin (m + 1) → ℝ)) (x : U) :
    (minkowskiConstObserver m U).shear x = 0 := by
  ext v w; simp [ObserverField.shear_apply]

/-- The spatial distribution of `minkowskiConstObserver` is a totally geodesic foliation. -/
theorem minkowskiConstObserver_totallyGeodesicFoliation (m : ℕ)
    (U : TopologicalSpace.Opens (Fin (m + 1) → ℝ)) :
    (minkowskiConstObserver m U).almostProduct.IsDistFoliation ∧
      (minkowskiConstObserver m U).almostProduct.IsDistGeodesic := by
  rw [(minkowskiConstObserver m U).spatialDist_totallyGeodesicFoliation_iff]; simp

/-- The spatial distribution of `minkowskiConstObserver` is Frobenius involutive. -/
theorem minkowskiConstObserver_isInvolutiveDistribution (m : ℕ)
    (U : TopologicalSpace.Opens (Fin (m + 1) → ℝ)) :
    IsInvolutiveDistribution 𝓘(ℝ, Fin (m + 1) → ℝ) (minkowskiConstObserver m U).spatialDist := by
  rw [(minkowskiConstObserver m U).spatialDist_isInvolutiveDistribution_iff]; simp

/-- The constant observer `u = ∂_0 = (1, 0, 0, 0)` on an open subset `U` of 4D Minkowski
spacetime `minkowskiMetric4 U`. -/
def minkowskiConstObserver4 (U : TopologicalSpace.Opens (Fin 4 → ℝ)) :
    ObserverField (minkowskiMetric4 U) where
  toContMDiffSection := chartCoordSection U 0
  norm_sq x := by
    rw [chartCoordSection_apply, minkowskiMetric4_apply_basis, minkowskiMatrix4_eq]; simp

/-- Evaluation of `minkowskiConstObserver4` at a point `x : U`. -/
theorem minkowskiConstObserver4_apply (U : TopologicalSpace.Opens (Fin 4 → ℝ)) (x : U) :
    minkowskiConstObserver4 U x = chartCoordSection U 0 x := by
  unfold minkowskiConstObserver4; rfl

/-- Coordinate components of `minkowskiConstObserver4` are `(1, 0, 0, 0)`. -/
@[simp] theorem chartTangentEquiv_minkowskiConstObserver4
    (U : TopologicalSpace.Opens (Fin 4 → ℝ)) (x : U) :
    chartTangentEquiv U x (minkowskiConstObserver4 U x) = ![1, 0, 0, 0] := by
  rw [minkowskiConstObserver4_apply, chartCoordSection_apply, chartTangentEquiv_chartCoordBasis]
  ext i; fin_cases i <;> simp

/-- The Levi-Civita covariant derivative of `minkowskiConstObserver4` vanishes identically. -/
@[simp] theorem minkowskiConstObserver4_covDeriv (U : TopologicalSpace.Opens (Fin 4 → ℝ)) (x : U)
    (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    (minkowskiMetric4 U).leviCivitaConnection (minkowskiConstObserver4 U) x v = 0 := by
  let V₀ : (Fin 4 → ℝ) → Fin 4 → ℝ := fun _ ↦ ![1, 0, 0, 0]
  have hV₀ : ∀ i, ContDiffOn ℝ ∞ (fun y ↦ V₀ y i) U := fun _ ↦ contDiffOn_const
  have hsec : (⇑(minkowskiConstObserver4 U) : Π y : U, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y) =
      ⇑(chartVecSection U V₀ hV₀) := by
    funext y; apply (chartTangentEquiv U y).injective
    rw [chartTangentEquiv_chartVecSection]; exact chartTangentEquiv_minkowskiConstObserver4 U y
  apply (chartTangentEquiv U x).injective
  rw [hsec, map_zero, minkowskiMetric4_covDeriv]; simp [V₀]

/-- The acceleration of `minkowskiConstObserver4` vanishes everywhere. -/
@[simp] theorem minkowskiConstObserver4_accel (U : TopologicalSpace.Opens (Fin 4 → ℝ)) (x : U) :
    (minkowskiConstObserver4 U).accel x = 0 := by
  rw [ObserverField.accel_def, minkowskiConstObserver4_covDeriv]

/-- The extrinsic curvature of `minkowskiConstObserver4` vanishes everywhere. -/
@[simp] theorem minkowskiConstObserver4_extrinsicCurv (U : TopologicalSpace.Opens (Fin 4 → ℝ))
    (x : U) : (minkowskiConstObserver4 U).extrinsicCurv x = 0 := by
  ext v w; simp [ObserverField.extrinsicCurv_apply]

/-- The expansion scalar of `minkowskiConstObserver4` vanishes everywhere. -/
@[simp] theorem minkowskiConstObserver4_expansion (U : TopologicalSpace.Opens (Fin 4 → ℝ))
    (x : U) : (minkowskiConstObserver4 U).expansion x = 0 := by
  rw [← (minkowskiConstObserver4 U).metricTrace_extrinsicCurv x,
    minkowskiConstObserver4_extrinsicCurv, LinearMap.BilinForm.metricTrace_zero]

/-- The vorticity tensor of `minkowskiConstObserver4` vanishes everywhere. -/
@[simp] theorem minkowskiConstObserver4_vorticity (U : TopologicalSpace.Opens (Fin 4 → ℝ))
    (x : U) : (minkowskiConstObserver4 U).vorticity x = 0 := by
  ext v w; simp [ObserverField.vorticity_apply]

/-- The shear tensor of `minkowskiConstObserver4` vanishes everywhere. -/
@[simp] theorem minkowskiConstObserver4_shear (U : TopologicalSpace.Opens (Fin 4 → ℝ)) (x : U) :
    (minkowskiConstObserver4 U).shear x = 0 := by
  ext v w; simp [ObserverField.shear_apply]

/-- The spatial distribution of `minkowskiConstObserver4` is a totally geodesic foliation. -/
theorem minkowskiConstObserver4_totallyGeodesicFoliation
    (U : TopologicalSpace.Opens (Fin 4 → ℝ)) :
    (minkowskiConstObserver4 U).almostProduct.IsDistFoliation ∧
      (minkowskiConstObserver4 U).almostProduct.IsDistGeodesic := by
  rw [(minkowskiConstObserver4 U).spatialDist_totallyGeodesicFoliation_iff]; simp

/-- The spatial distribution of `minkowskiConstObserver4` is Frobenius involutive. -/
theorem minkowskiConstObserver4_isInvolutiveDistribution
    (U : TopologicalSpace.Opens (Fin 4 → ℝ)) :
    IsInvolutiveDistribution 𝓘(ℝ, Fin 4 → ℝ) (minkowskiConstObserver4 U).spatialDist := by
  rw [(minkowskiConstObserver4 U).spatialDist_isInvolutiveDistribution_iff]; simp

/-- The timelike `1`-distribution of `minkowskiConstObserver4` is a totally geodesic foliation. -/
theorem minkowskiConstObserver4_timelike_totallyGeodesic
    (U : TopologicalSpace.Opens (Fin 4 → ℝ)) :
    (minkowskiConstObserver4 U).almostProduct.neg.IsDistFoliation ∧
      (minkowskiConstObserver4 U).almostProduct.neg.IsDistGeodesic :=
  (minkowskiConstObserver4 U).timelikeDist_totallyGeodesic_of_accel_eq_zero (by simp)

/-- In the Cartesian coordinate basis, the spatial projector `h_{μν} = η_{μν} + u_μ u_ν` of
`minkowskiConstObserver4` has matrix `diag(0, 1, 1, 1)`. -/
theorem minkowskiConstObserver4_spatialProj_basis (U : TopologicalSpace.Opens (Fin 4 → ℝ))
    (x : U) (μ ν : Fin 4) :
    (minkowskiConstObserver4 U).spatialProj x (chartCoordBasis U x μ) (chartCoordBasis U x ν) =
      Matrix.diagonal ![0, 1, 1, 1] μ ν := by
  rw [ObserverField.spatialProj_apply, minkowskiMetric4_apply_basis,
    minkowskiMetric4_apply_basis_right, minkowskiMetric4_apply_basis_right,
    chartTangentEquiv_minkowskiConstObserver4, minkowskiMatrix4_eq]
  fin_cases μ <;> fin_cases ν <;> simp [Matrix.diagonal]

/-- Global `(3 + 1)` product splitting `ℝ⁴ ≃ ℝ × ℝ³` separating the time coordinate `t = x₀` from
the spatial coordinates `(x₁, x₂, x₃)`. -/
def minkowskiGlobalSplit :
    (⊤ : TopologicalSpace.Opens (Fin 4 → ℝ)) ≃ ℝ × (Fin 3 → ℝ) where
  toFun x := (x.1 0, fun i ↦ x.1 i.succ)
  invFun p := ⟨Fin.cons p.1 p.2, trivial⟩
  left_inv x := Subtype.ext (Fin.cons_self_tail x.1)
  right_inv := fun ⟨t, σ⟩ ↦ by ext <;> simp

/-- Forward evaluation of `minkowskiGlobalSplit`. -/
@[simp] theorem minkowskiGlobalSplit_apply (x : (⊤ : TopologicalSpace.Opens (Fin 4 → ℝ))) :
    minkowskiGlobalSplit x = (x.1 0, fun i ↦ x.1 i.succ) := by
  unfold minkowskiGlobalSplit; rfl

/-- Coordinate evaluation of `minkowskiGlobalSplit.symm`. -/
@[simp] theorem minkowskiGlobalSplit_symm_apply (p : ℝ × (Fin 3 → ℝ)) :
    (minkowskiGlobalSplit.symm p).1 = Fin.cons p.1 p.2 := by
  unfold minkowskiGlobalSplit; rfl

/-- The forward map of `minkowskiGlobalSplit` is smooth. -/
theorem contMDiff_minkowskiGlobalSplit :
    ContMDiff 𝓘(ℝ, Fin 4 → ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) ∞ minkowskiGlobalSplit := by
  have hval : ContMDiff 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) ∞
      (Subtype.val : (⊤ : TopologicalSpace.Opens (Fin 4 → ℝ)) → Fin 4 → ℝ) :=
    contMDiff_subtype_val
  rw [contMDiff_prod_iff]
  refine ⟨((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).contDiff.contMDiff).comp
      hval, ?_⟩
  rw [contMDiff_pi_module_iff]
  intro i
  exact ((ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin 4 ↦ ℝ) i.succ).contDiff.contMDiff).comp hval

/-- The inverse map of `minkowskiGlobalSplit` is smooth. -/
theorem contMDiff_minkowskiGlobalSplit_symm :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) 𝓘(ℝ, Fin 4 → ℝ) ∞ minkowskiGlobalSplit.symm := by
  rw [← ContMDiff.subtypeVal_comp_iff, contMDiff_pi_module_iff]
  intro j
  refine Fin.cases ?_ ?_ j
  · simpa [Function.comp_def] using
      (contMDiff_fst : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) 𝓘(ℝ, ℝ) ∞ Prod.fst)
  · intro i
    have hi : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, ℝ) ∞ (fun σ : Fin 3 → ℝ ↦ σ i) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).contDiff.contMDiff
    simpa [Function.comp_def] using hi.comp
      (contMDiff_snd : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) 𝓘(ℝ, Fin 3 → ℝ) ∞ Prod.snd)

/-- Time-fiber curve `t ↦ (t, σ)` of `minkowskiGlobalSplit` at fixed spatial point `σ ∈ ℝ³`. -/
def minkowskiTimeFiber (σ : Fin 3 → ℝ) (t : ℝ) : (⊤ : TopologicalSpace.Opens (Fin 4 → ℝ)) :=
  minkowskiGlobalSplit.symm (t, σ)

/-- Coordinate value of `minkowskiTimeFiber σ t`. -/
theorem minkowskiTimeFiber_val (σ : Fin 3 → ℝ) (t : ℝ) :
    (minkowskiTimeFiber σ t).1 = Fin.cons t σ := by
  unfold minkowskiTimeFiber; rw [minkowskiGlobalSplit_symm_apply]

/-- Every time-fiber `minkowskiTimeFiber σ` is smooth. -/
theorem contMDiff_minkowskiTimeFiber (σ : Fin 3 → ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 4 → ℝ) ∞ (minkowskiTimeFiber σ) :=
  contMDiff_minkowskiGlobalSplit_symm.comp (contMDiff_id.prodMk contMDiff_const)

private theorem chartTangentEquiv_mfderiv_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ : E → (⊤ : TopologicalSpace.Opens (Fin 4 → ℝ)))
    (hγ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Fin 4 → ℝ) ∞ γ) (p : E) (w : E) :
    chartTangentEquiv ⊤ (γ p) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 4 → ℝ) γ p w) =
      fderiv ℝ (Subtype.val ∘ γ) p w := by
  have hmd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Fin 4 → ℝ) γ p :=
    (hγ.mdifferentiable (by simp)).mdifferentiableAt
  have hsub : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ)
      (Subtype.val : (⊤ : TopologicalSpace.Opens (Fin 4 → ℝ)) → Fin 4 → ℝ) (γ p) :=
    ((contMDiff_subtype_val (I := 𝓘(ℝ, Fin 4 → ℝ)) (U := ⊤) (n := ∞)).mdifferentiable
      (by simp)).mdifferentiableAt
  rw [← mvfderiv_subtype_val_eq_chartTangentEquiv, mvfderiv_apply_eq_mfderiv_apply,
    ← mfderiv_comp_apply p hsub hmd w, mfderiv_eq_fderiv]; rfl

/-- The unit tangent vector along `minkowskiTimeFiber σ` equals `minkowskiConstObserver4 ⊤`. -/
theorem mfderiv_minkowskiTimeFiber_one (σ : Fin 3 → ℝ) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 4 → ℝ) (minkowskiTimeFiber σ) t (1 : ℝ) =
      minkowskiConstObserver4 ⊤ (minkowskiTimeFiber σ t) := by
  apply (chartTangentEquiv ⊤ (minkowskiTimeFiber σ t)).injective
  rw [chartTangentEquiv_minkowskiConstObserver4,
    chartTangentEquiv_mfderiv_open (minkowskiTimeFiber σ) (contMDiff_minkowskiTimeFiber σ) t 1]
  have hpi : Subtype.val ∘ minkowskiTimeFiber σ = fun s : ℝ ↦ ![s, σ 0, σ 1, σ 2] := by
    funext s; rw [Function.comp_apply, minkowskiTimeFiber_val]; ext j; fin_cases j <;> rfl
  let φ' : Fin 4 → ℝ →L[ℝ] ℝ := ![ContinuousLinearMap.id ℝ ℝ, 0, 0, 0]
  have hcomp : ∀ j : Fin 4, HasFDerivAt (fun s : ℝ ↦ ![s, σ 0, σ 1, σ 2] j) (φ' j) t := by
    intro j; fin_cases j <;> [exact hasFDerivAt_id t; exact hasFDerivAt_const (σ 0) t;
      exact hasFDerivAt_const (σ 1) t; exact hasFDerivAt_const (σ 2) t]
  have hfd : HasFDerivAt (Subtype.val ∘ minkowskiTimeFiber σ) (ContinuousLinearMap.pi φ') t := by
    rw [hpi]; exact hasFDerivAt_pi.mpr hcomp
  rw [hfd.fderiv]; ext j; fin_cases j <;> simp [φ']

/-- The tangent space to `minkowskiTimeFiber σ` at `t` equals `timelikeDist` of
`minkowskiConstObserver4 ⊤`. -/
theorem range_mfderiv_minkowskiTimeFiber (σ : Fin 3 → ℝ) (t : ℝ) :
    LinearMap.range (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 4 → ℝ) (minkowskiTimeFiber σ) t).toLinearMap =
      (minkowskiConstObserver4 ⊤).timelikeDist (minkowskiTimeFiber σ t) := by
  ext v; rw [LinearMap.mem_range, ObserverField.mem_timelikeDist_iff]
  let e : TangentSpace 𝓘(ℝ, ℝ) t ≃L[ℝ] ℝ := NormedSpace.fromTangentSpace (𝕜 := ℝ) t
  have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 4 → ℝ) (minkowskiTimeFiber σ) t (e.symm (1 : ℝ)) =
      minkowskiConstObserver4 ⊤ (minkowskiTimeFiber σ t) := mfderiv_minkowskiTimeFiber_one σ t
  have hlin (c : TangentSpace 𝓘(ℝ, ℝ) t) :
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 4 → ℝ) (minkowskiTimeFiber σ) t c =
        e c • minkowskiConstObserver4 ⊤ (minkowskiTimeFiber σ t) := by
    have hc : c = e c • e.symm (1 : ℝ) := by
      apply e.injective; rw [map_smul, e.apply_symm_apply, smul_eq_mul, mul_one]
    conv_lhs => rw [hc, map_smul, h1]
  exact ⟨fun ⟨c, hv⟩ ↦ ⟨e c, hv.symm.trans (hlin c)⟩,
    fun ⟨r, hv⟩ ↦ ⟨e.symm r, (hlin (e.symm r)).trans (by rw [e.apply_symm_apply, hv])⟩⟩

/-- Constant-time spatial slice `σ ↦ (t, σ)` of `minkowskiGlobalSplit` at fixed `t ∈ ℝ`. -/
def minkowskiSpaceSlice (t : ℝ) (σ : Fin 3 → ℝ) : (⊤ : TopologicalSpace.Opens (Fin 4 → ℝ)) :=
  minkowskiGlobalSplit.symm (t, σ)

/-- Coordinate value of `minkowskiSpaceSlice t σ`. -/
theorem minkowskiSpaceSlice_val (t : ℝ) (σ : Fin 3 → ℝ) :
    (minkowskiSpaceSlice t σ).1 = Fin.cons t σ := by
  unfold minkowskiSpaceSlice; rw [minkowskiGlobalSplit_symm_apply]

/-- Every spatial slice `minkowskiSpaceSlice t` is smooth. -/
theorem contMDiff_minkowskiSpaceSlice (t : ℝ) :
    ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) ∞ (minkowskiSpaceSlice t) :=
  contMDiff_minkowskiGlobalSplit_symm.comp (contMDiff_const.prodMk contMDiff_id)

/-- The image of `minkowskiSpaceSlice t` is the level hypersurface `{x | t(x) = t}`. -/
theorem minkowskiSpaceSlice_range_eq_constTime (t : ℝ) :
    Set.range (minkowskiSpaceSlice t) =
      {x : (⊤ : TopologicalSpace.Opens (Fin 4 → ℝ)) | (minkowskiGlobalSplit x).1 = t} := by
  ext x; refine ⟨?_, fun hx ↦ ⟨(minkowskiGlobalSplit x).2, ?_⟩⟩
  · rintro ⟨σ, rfl⟩; simp [minkowskiSpaceSlice]
  · have hpair : (t, (minkowskiGlobalSplit x).2) = minkowskiGlobalSplit x :=
      Prod.ext hx.symm rfl
    rw [minkowskiSpaceSlice, hpair, minkowskiGlobalSplit.symm_apply_apply]

/-- The tangent space to `minkowskiSpaceSlice t` at `σ` equals `spatialDist` of
`minkowskiConstObserver4 ⊤`. -/
theorem range_mfderiv_minkowskiSpaceSlice (t : ℝ) (σ : Fin 3 → ℝ) :
    LinearMap.range (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 4 → ℝ)
        (minkowskiSpaceSlice t) σ).toLinearMap =
      (minkowskiConstObserver4 ⊤).spatialDist (minkowskiSpaceSlice t σ) := by
  let x := minkowskiSpaceSlice t σ
  let p0 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0
  let p1 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1
  let p2 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2
  let φ' : Fin 4 → (Fin 3 → ℝ) →L[ℝ] ℝ := ![0, p0, p1, p2]
  have hpi : Subtype.val ∘ minkowskiSpaceSlice t =
      fun τ : Fin 3 → ℝ ↦ ![t, τ 0, τ 1, τ 2] := by
    funext τ; rw [Function.comp_apply, minkowskiSpaceSlice_val]; ext j; fin_cases j <;> rfl
  have hcomp : ∀ j : Fin 4, HasFDerivAt (fun τ : Fin 3 → ℝ ↦ ![t, τ 0, τ 1, τ 2] j) (φ' j) σ := by
    intro j; fin_cases j <;> [exact hasFDerivAt_const t σ; exact p0.hasFDerivAt;
      exact p1.hasFDerivAt; exact p2.hasFDerivAt]
  have hfd : HasFDerivAt (Subtype.val ∘ minkowskiSpaceSlice t) (ContinuousLinearMap.pi φ') σ := by
    rw [hpi]; exact hasFDerivAt_pi.mpr hcomp
  have hchart (w : Fin 3 → ℝ) :
      chartTangentEquiv ⊤ x (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 4 → ℝ)
        (minkowskiSpaceSlice t) σ w) = Fin.cons 0 w := by
    rw [chartTangentEquiv_mfderiv_open (minkowskiSpaceSlice t)
      (contMDiff_minkowskiSpaceSlice t) σ w, hfd.fderiv]
    ext j; refine Fin.cases (by rw [Fin.cons_zero]; simp [φ']) (fun i ↦ ?_) j
    rw [Fin.cons_succ]; fin_cases i <;> simp [φ', p0, p1, p2]
  ext v
  rw [LinearMap.mem_range, ObserverField.mem_spatialDist_iff, minkowskiMetric4_apply,
    chartTangentEquiv_minkowskiConstObserver4]
  have hortho : (-![1, 0, 0, 0] 0 * chartTangentEquiv ⊤ x v 0 +
      ![1, 0, 0, 0] 1 * chartTangentEquiv ⊤ x v 1 +
      ![1, 0, 0, 0] 2 * chartTangentEquiv ⊤ x v 2 +
      ![1, 0, 0, 0] 3 * chartTangentEquiv ⊤ x v 3 = 0) ↔ chartTangentEquiv ⊤ x v 0 = 0 := by simp
  rw [hortho]
  refine ⟨?_, fun hv0 ↦ ⟨(NormedSpace.fromTangentSpace (𝕜 := ℝ) σ).symm
      (fun i ↦ chartTangentEquiv ⊤ x v i.succ), ?_⟩⟩
  · rintro ⟨w, rfl⟩
    let w' : Fin 3 → ℝ := NormedSpace.fromTangentSpace (𝕜 := ℝ) σ w
    change chartTangentEquiv ⊤ x (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 4 → ℝ)
      (minkowskiSpaceSlice t) σ w') 0 = 0
    rw [hchart w', Fin.cons_zero]
  · apply (chartTangentEquiv ⊤ x).injective
    let w' : Fin 3 → ℝ := fun i ↦ chartTangentEquiv ⊤ x v i.succ
    change chartTangentEquiv ⊤ x (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 4 → ℝ)
      (minkowskiSpaceSlice t) σ w') = _
    rw [hchart w']; ext j; refine Fin.cases ?_ ?_ j <;> simp [w', hv0]

/-- The trivial Cartesian tetrad `e_A = ∂_A` (`e_A^μ = δ_A^μ`) on an open subset `U` of 4D
Minkowski spacetime. -/
def minkowskiTrivialTetrad4 (U : TopologicalSpace.Opens (Fin 4 → ℝ)) (A : Fin 4) :
    Cₛ^∞⟮𝓘(ℝ, Fin 4 → ℝ); Fin 4 → ℝ, fun x : U ↦ TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x⟯ :=
  chartCoordSection U A

/-- Coordinate components of `minkowskiTrivialTetrad4` form the `4 × 4` identity matrix. -/
theorem minkowskiTrivialTetrad4_coords (U : TopologicalSpace.Opens (Fin 4 → ℝ)) (x : U)
    (A μ : Fin 4) :
    chartTangentEquiv U x (minkowskiTrivialTetrad4 U A x) μ =
      (1 : Matrix (Fin 4) (Fin 4) ℝ) A μ := by
  simp [minkowskiTrivialTetrad4, Pi.single_apply, Matrix.one_apply, eq_comm]

/-- The timelike leg `e_0` of `minkowskiTrivialTetrad4` is `minkowskiConstObserver4`. -/
@[simp] theorem minkowskiTrivialTetrad4_zero (U : TopologicalSpace.Opens (Fin 4 → ℝ)) (x : U) :
    minkowskiTrivialTetrad4 U 0 x = minkowskiConstObserver4 U x := by
  unfold minkowskiTrivialTetrad4; rw [minkowskiConstObserver4_apply]

/-- `minkowskiTrivialTetrad4` is `minkowskiMatrix4`-orthonormal at every point of `U`. -/
theorem minkowskiTrivialTetrad4_orthonormal (U : TopologicalSpace.Opens (Fin 4 → ℝ)) (x : U)
    (A B : Fin 4) :
    minkowskiMetric4 U x (minkowskiTrivialTetrad4 U A x) (minkowskiTrivialTetrad4 U B x) =
      minkowskiMatrix4 A B := by
  rw [minkowskiTrivialTetrad4, minkowskiTrivialTetrad4, chartCoordSection_apply,
    chartCoordSection_apply, minkowskiMetric4_apply_basis]

/-- The trivial Cartesian tetrad on `U ⊆ ℝ⁴` packaged as an `OrthonormalTetrad 3` for
`minkowskiMetric4 U`. -/
def minkowskiTrivialOrthonormalTetrad4 (U : TopologicalSpace.Opens (Fin 4 → ℝ)) :
    OrthonormalTetrad 3 (minkowskiMetric4 U) where
  vec := minkowskiTrivialTetrad4 U
  ortho x A B := by rw [minkowskiTrivialTetrad4_orthonormal U x A B, minkowskiEta_three_eq]

/-- Smooth tetrad `\tilde{e}_A^μ = ξ^μ_A` obtained by applying a smooth `4 × 4` matrix field `ξ`
to `minkowskiTrivialTetrad4`. -/
def minkowskiLorentzTetrad4 (U : TopologicalSpace.Opens (Fin 4 → ℝ))
    (ξ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (hξ : ∀ μ ν, ContDiffOn ℝ ∞ (fun x ↦ ξ x μ ν) U) (A : Fin 4) :
    Cₛ^∞⟮𝓘(ℝ, Fin 4 → ℝ); Fin 4 → ℝ, fun x : U ↦ TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x⟯ :=
  chartVecSection U (fun x μ ↦ ξ x μ A) (fun μ ↦ hξ μ A)

/-- For the trivial tetrad `e_A^μ = δ_A^μ`, the tetrad Lorentz action `∑ B, ξ^B_A e_B^μ` coincides
with the coordinate matrix action `∑ ν, ξ^μ_ν e_A^ν = ξ^μ_A`. -/
theorem minkowskiLorentzTetrad4_coords_eq_action (U : TopologicalSpace.Opens (Fin 4 → ℝ))
    (ξ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (hξ : ∀ μ ν, ContDiffOn ℝ ∞ (fun x ↦ ξ x μ ν) U) (x : U) (A μ : Fin 4) :
    chartTangentEquiv U x (minkowskiLorentzTetrad4 U ξ hξ A x) μ =
      ∑ ν : Fin 4, ξ x.1 μ ν * chartTangentEquiv U x (minkowskiTrivialTetrad4 U A x) ν ∧
    (∑ B : Fin 4, ξ x.1 B A * chartTangentEquiv U x (minkowskiTrivialTetrad4 U B x) μ) =
      ∑ ν : Fin 4, ξ x.1 μ ν * chartTangentEquiv U x (minkowskiTrivialTetrad4 U A x) ν := by
  simp [minkowskiLorentzTetrad4, minkowskiTrivialTetrad4, Pi.single_apply]

/-- When `ξ` preserves `minkowskiMatrix4` (`ξᵀ * η * ξ = η`), `minkowskiLorentzTetrad4` is
`minkowskiMatrix4`-orthonormal. -/
theorem minkowskiLorentzTetrad4_orthonormal (U : TopologicalSpace.Opens (Fin 4 → ℝ))
    (ξ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (hξ : ∀ μ ν, ContDiffOn ℝ ∞ (fun x ↦ ξ x μ ν) U)
    (hLor : ∀ y ∈ U, (ξ y)ᵀ * minkowskiMatrix4 * ξ y = minkowskiMatrix4)
    (x : U) (A B : Fin 4) :
    minkowskiMetric4 U x
        (minkowskiLorentzTetrad4 U ξ hξ A x) (minkowskiLorentzTetrad4 U ξ hξ B x) =
      minkowskiMatrix4 A B := by
  have hentry := congrFun (congrFun (hLor x.1 x.2) A) B
  rw [minkowskiMetric4_apply, ← hentry]
  simp only [minkowskiLorentzTetrad4, chartTangentEquiv_chartVecSection,
    Matrix.mul_apply, Matrix.transpose_apply, minkowskiMatrix4_eq, Matrix.diagonal,
    Fin.sum_univ_four]
  norm_num

/-- Observer field `\tilde{u}^μ = ξ^μ_ν u^ν = ξ^μ_0` generated by a smooth Lorentz matrix field
`ξ` acting on `minkowskiConstObserver4 U`. -/
def minkowskiLorentzObserver4 (U : TopologicalSpace.Opens (Fin 4 → ℝ))
    (ξ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (hξ : ∀ μ ν, ContDiffOn ℝ ∞ (fun x ↦ ξ x μ ν) U)
    (hLor : ∀ y ∈ U, (ξ y)ᵀ * minkowskiMatrix4 * ξ y = minkowskiMatrix4) :
    ObserverField (minkowskiMetric4 U) where
  toContMDiffSection := minkowskiLorentzTetrad4 U ξ hξ 0
  norm_sq x := by
    rw [minkowskiLorentzTetrad4_orthonormal U ξ hξ hLor x 0 0, minkowskiMatrix4_eq]; simp

/-- Direct coordinate relation `\tilde{u}^μ = (ξ *ᵥ u)^μ` between `minkowskiLorentzObserver4` and
`minkowskiConstObserver4`. -/
theorem minkowskiLorentzObserver4_eq_mulVec (U : TopologicalSpace.Opens (Fin 4 → ℝ))
    (ξ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (hξ : ∀ μ ν, ContDiffOn ℝ ∞ (fun x ↦ ξ x μ ν) U)
    (hLor : ∀ y ∈ U, (ξ y)ᵀ * minkowskiMatrix4 * ξ y = minkowskiMatrix4) (x : U) :
    chartTangentEquiv U x (minkowskiLorentzObserver4 U ξ hξ hLor x) =
      (ξ x.1).mulVec (chartTangentEquiv U x (minkowskiConstObserver4 U x)) := by
  ext μ; rw [chartTangentEquiv_minkowskiConstObserver4]
  change chartTangentEquiv U x (minkowskiLorentzTetrad4 U ξ hξ 0 x) μ = _
  simp [minkowskiLorentzTetrad4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

end ConstantObserver

/-! ### 3. Rindler Observer on the Right Rindler Wedge -/

section RindlerObserver

/-- The right Rindler wedge `{x ∈ ℝ⁴ | |x₀| < x₁}`, an open quarter-space of 4D Minkowski
spacetime. -/
def rindlerWedge4 : TopologicalSpace.Opens (Fin 4 → ℝ) where
  carrier := {x : Fin 4 → ℝ | |x 0| < x 1}
  is_open' := isOpen_lt ((continuous_apply 0).abs) (continuous_apply 1)

/-- Membership characterization for `rindlerWedge4`. -/
@[simp] theorem mem_rindlerWedge4_iff {x : Fin 4 → ℝ} : x ∈ rindlerWedge4 ↔ |x 0| < x 1 := Iff.rfl

/-- Sample interior point `(0, 2, 0, 0)` witnessing that `rindlerWedge4` is nonempty. -/
theorem mem_rindlerWedge4_sample : (![0, 2, 0, 0] : Fin 4 → ℝ) ∈ rindlerWedge4 := by
  rw [mem_rindlerWedge4_iff]; norm_num

instance : Nonempty rindlerWedge4 := ⟨⟨![0, 2, 0, 0], mem_rindlerWedge4_sample⟩⟩

/-- Every point of `rindlerWedge4` has strictly positive spatial coordinate `x₁ > 0`. -/
theorem rindlerWedge4_pos_coord {x : Fin 4 → ℝ} (hx : x ∈ rindlerWedge4) : 0 < x 1 :=
  lt_of_le_of_lt (abs_nonneg (x 0)) hx

/-- Every point of `rindlerWedge4` satisfies `0 < x₁² - x₀²`. -/
theorem rindlerWedge4_interval_pos {x : Fin 4 → ℝ} (hx : x ∈ rindlerWedge4) :
    0 < x 1 ^ 2 - x 0 ^ 2 := by
  have hsq : x 0 ^ 2 < x 1 ^ 2 := sq_lt_sq.mpr (lt_of_lt_of_le hx (le_abs_self (x 1)))
  linarith

/-- Points in the left wedge (`x₁ ≤ 0`) and in the future interior (`|x₀| > x₁`) lie outside
`rindlerWedge4`, confirming that `rindlerWedge4` is a strict open subset of `ℝ⁴`. -/
theorem not_mem_rindlerWedge4_witnesses :
    (![0, -1, 0, 0] : Fin 4 → ℝ) ∉ rindlerWedge4 ∧
      (![2, 1, 0, 0] : Fin 4 → ℝ) ∉ rindlerWedge4 := by
  simp [mem_rindlerWedge4_iff]

/-- At `(0, 2, 0, 0) ∈ rindlerWedge4`, the unnormalized coordinate tuple
`(x₁ / (x₁² - x₀²), x₀ / (x₁² - x₀²), 0, 0)` has Minkowski norm squared `-1/4 ≠ -1`. -/
theorem rindlerUnnormalized_norm_ne_neg_one :
    let x : rindlerWedge4 := ⟨![0, 2, 0, 0], mem_rindlerWedge4_sample⟩
    let v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x :=
      (chartTangentEquiv rindlerWedge4 x).symm
        ![x.1 1 / (x.1 1 ^ 2 - x.1 0 ^ 2), x.1 0 / (x.1 1 ^ 2 - x.1 0 ^ 2), 0, 0]
    minkowskiMetric4 rindlerWedge4 x v v = -1 / 4 ∧
      minkowskiMetric4 rindlerWedge4 x v v ≠ -1 := by
  intro x v
  have hv : minkowskiMetric4 rindlerWedge4 x v v = -1 / 4 := by
    rw [minkowskiMetric4_apply, (chartTangentEquiv rindlerWedge4 x).apply_symm_apply]; norm_num [x]
  exact ⟨hv, by linarith⟩

/-- Coordinate components `(x₁ / √(x₁² - x₀²), x₀ / √(x₁² - x₀²), 0, 0)` of the unit Rindler
observer. -/
def rindlerVec (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![x 1 / √(x 1 ^ 2 - x 0 ^ 2), x 0 / √(x 1 ^ 2 - x 0 ^ 2), 0, 0]

private theorem contDiffOn_rindlerSqrt :
    ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ √(x 1 ^ 2 - x 0 ^ 2)) rindlerWedge4 :=
  (((contDiff_coord4 1).pow 2).sub ((contDiff_coord4 0).pow 2)).contDiffOn.sqrt
    fun _ hx ↦ (rindlerWedge4_interval_pos hx).ne'

private theorem contDiffOn_rindlerVec (i : Fin 4) :
    ContDiffOn ℝ ∞ (fun x ↦ rindlerVec x i) rindlerWedge4 := by
  have hne : ∀ x ∈ (rindlerWedge4 : Set (Fin 4 → ℝ)), √(x 1 ^ 2 - x 0 ^ 2) ≠ 0 :=
    fun _ hx ↦ (Real.sqrt_pos.mpr (rindlerWedge4_interval_pos hx)).ne'
  fin_cases i <;> [exact (contDiff_coord4 1).contDiffOn.div contDiffOn_rindlerSqrt hne;
    exact (contDiff_coord4 0).contDiffOn.div contDiffOn_rindlerSqrt hne;
    exact contDiffOn_const; exact contDiffOn_const]

/-- The normalized **Rindler observer** `u = (x₁ / √(x₁² - x₀²), x₀ / √(x₁² - x₀²), 0, 0)` on the
right Rindler wedge `rindlerWedge4`. -/
def rindlerObserver4 : ObserverField (minkowskiMetric4 rindlerWedge4) where
  toContMDiffSection := chartVecSection rindlerWedge4 rindlerVec contDiffOn_rindlerVec
  norm_sq x := by
    have hs : 0 < x.1 1 ^ 2 - x.1 0 ^ 2 := rindlerWedge4_interval_pos x.2
    have hsq : √(x.1 1 ^ 2 - x.1 0 ^ 2) ^ 2 = x.1 1 ^ 2 - x.1 0 ^ 2 := Real.sq_sqrt hs.le
    have hne : √(x.1 1 ^ 2 - x.1 0 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
    change minkowskiMetric4 rindlerWedge4 x
      (chartVecSection rindlerWedge4 rindlerVec contDiffOn_rindlerVec x)
      (chartVecSection rindlerWedge4 rindlerVec contDiffOn_rindlerVec x) = -1
    rw [minkowskiMetric4_apply, chartTangentEquiv_chartVecSection]
    simp only [rindlerVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hne]; linarith [hsq]

/-- Coordinate components of `rindlerObserver4`. -/
@[simp] theorem chartTangentEquiv_rindlerObserver4 (x : rindlerWedge4) :
    chartTangentEquiv rindlerWedge4 x (rindlerObserver4 x) = rindlerVec x.1 :=
  chartTangentEquiv_chartVecSection rindlerWedge4 rindlerVec contDiffOn_rindlerVec x

private theorem partialDeriv_rindlerInterval (μ : Fin 4) (x : Fin 4 → ℝ) :
    partialDeriv (fun y : Fin 4 → ℝ ↦ y 1 ^ 2 - y 0 ^ 2) μ x =
      if μ = 0 then -2 * x 0 else if μ = 1 then 2 * x 1 else 0 := by
  have hd0 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ y 0) x :=
    differentiableAt_pi.mp differentiableAt_id 0
  have hd1 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ y 1) x :=
    differentiableAt_pi.mp differentiableAt_id 1
  have hsq : (fun y : Fin 4 → ℝ ↦ y 1 ^ 2 - y 0 ^ 2) = fun y ↦ y 1 * y 1 - y 0 * y 0 := by
    funext y; ring
  rw [hsq, partialDeriv_sub (f := fun y ↦ y 1 * y 1) (g := fun y ↦ y 0 * y 0)
      (hd1.mul hd1) (hd0.mul hd0),
    partialDeriv_mul (f := fun y ↦ y 1) (g := fun y ↦ y 1) hd1 hd1,
    partialDeriv_mul (f := fun y ↦ y 0) (g := fun y ↦ y 0) hd0 hd0,
    partialDeriv_proj, partialDeriv_proj]
  fin_cases μ <;> simp <;> ring

private theorem partialDeriv_rindlerVec (x : rindlerWedge4) (μ ν : Fin 4) :
    let r := √(x.1 1 ^ 2 - x.1 0 ^ 2)
    partialDeriv (fun y ↦ rindlerVec y μ) ν x.1 =
      Matrix.of ![![x.1 0 * x.1 1 / r ^ 3, -x.1 0 ^ 2 / r ^ 3, 0, 0],
        ![x.1 1 ^ 2 / r ^ 3, -x.1 0 * x.1 1 / r ^ 3, 0, 0],
        ![0, 0, 0, 0], ![0, 0, 0, 0]] μ ν := by
  intro r
  have hs_pos : 0 < x.1 1 ^ 2 - x.1 0 ^ 2 := rindlerWedge4_interval_pos x.2
  have hr_ne : r ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
  have hs_diff : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ y 1 ^ 2 - y 0 ^ 2) x.1 :=
    ((differentiableAt_pi.mp differentiableAt_id 1).pow 2).sub
      ((differentiableAt_pi.mp differentiableAt_id 0).pow 2)
  have hd0 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ y 0) x.1 :=
    differentiableAt_pi.mp differentiableAt_id 0
  have hd1 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ y 1) x.1 :=
    differentiableAt_pi.mp differentiableAt_id 1
  fin_cases μ
  · change partialDeriv (fun y : Fin 4 → ℝ ↦ y 1 / √(y 1 ^ 2 - y 0 ^ 2)) ν x.1 = _
    rw [partialDeriv_div_sqrt hd1 hs_diff hs_pos, partialDeriv_proj, partialDeriv_rindlerInterval]
    fin_cases ν <;> simp [r]
    · ring
    · field_simp [hr_ne]; ring
  · change partialDeriv (fun y : Fin 4 → ℝ ↦ y 0 / √(y 1 ^ 2 - y 0 ^ 2)) ν x.1 = _
    rw [partialDeriv_div_sqrt hd0 hs_diff hs_pos, partialDeriv_proj, partialDeriv_rindlerInterval]
    fin_cases ν <;> simp [r]
    · field_simp [hr_ne]; ring
    · ring
  · fin_cases ν <;> simp [rindlerVec]
  · fin_cases ν <;> simp [rindlerVec]

/-- Coordinate formula for the acceleration of `rindlerObserver4`:
`\dot{u}^μ = (x₀ / (x₁² - x₀²), x₁ / (x₁² - x₀²), 0, 0)`. -/
theorem rindlerObserver4_accel (x : rindlerWedge4) :
    chartTangentEquiv rindlerWedge4 x (rindlerObserver4.accel x) =
      ![x.1 0 / (x.1 1 ^ 2 - x.1 0 ^ 2), x.1 1 / (x.1 1 ^ 2 - x.1 0 ^ 2), 0, 0] := by
  have hs_pos : 0 < x.1 1 ^ 2 - x.1 0 ^ 2 := rindlerWedge4_interval_pos x.2
  have hs_ne : x.1 1 ^ 2 - x.1 0 ^ 2 ≠ 0 := hs_pos.ne'
  have hr_ne : √(x.1 1 ^ 2 - x.1 0 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
  have hr_sq : √(x.1 1 ^ 2 - x.1 0 ^ 2) ^ 2 = x.1 1 ^ 2 - x.1 0 ^ 2 := Real.sq_sqrt hs_pos.le
  ext μ; rw [ObserverField.accel_def]
  change chartTangentEquiv rindlerWedge4 x
    ((minkowskiMetric4 rindlerWedge4).leviCivitaConnection
      (chartVecSection rindlerWedge4 rindlerVec contDiffOn_rindlerVec) x (rindlerObserver4 x)) μ = _
  rw [minkowskiMetric4_covDeriv_coord, chartTangentEquiv_rindlerObserver4, Fin.sum_univ_four]
  simp only [partialDeriv_rindlerVec x μ]
  fin_cases μ
  · simp [rindlerVec]; field_simp [hr_ne, hs_ne]; linear_combination
      x.1 0 * (x.1 1 ^ 2 - x.1 0 ^ 2 + √(x.1 1 ^ 2 - x.1 0 ^ 2) ^ 2) * (-hr_sq)
  · simp [rindlerVec]; field_simp [hr_ne, hs_ne]; linear_combination
      x.1 1 * (x.1 1 ^ 2 - x.1 0 ^ 2 + √(x.1 1 ^ 2 - x.1 0 ^ 2) ^ 2) * (-hr_sq)
  · simp [rindlerVec]
  · simp [rindlerVec]

/-- The Rindler observer has strictly nonzero acceleration at every point of `rindlerWedge4`. -/
theorem rindlerObserver4_accel_ne_zero (x : rindlerWedge4) : rindlerObserver4.accel x ≠ 0 := by
  intro ha; have h1 := congrFun (congrArg (chartTangentEquiv rindlerWedge4 x) ha) 1
  rw [rindlerObserver4_accel, map_zero] at h1
  have hpos : 0 < x.1 1 / (x.1 1 ^ 2 - x.1 0 ^ 2) :=
    div_pos (rindlerWedge4_pos_coord x.2) (rindlerWedge4_interval_pos x.2)
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply] at h1; linarith

private theorem rindlerObserver4_covAccel4 (x : rindlerWedge4) (μ ν : Fin 4) :
    covAccel4 rindlerObserver4 x μ ν = 0 := by
  have hs_pos : 0 < x.1 1 ^ 2 - x.1 0 ^ 2 := rindlerWedge4_interval_pos x.2
  have hs_ne : x.1 1 ^ 2 - x.1 0 ^ 2 ≠ 0 := hs_pos.ne'
  have hr_ne : √(x.1 1 ^ 2 - x.1 0 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
  have hr_sq : √(x.1 1 ^ 2 - x.1 0 ^ 2) ^ 2 = x.1 1 ^ 2 - x.1 0 ^ 2 := Real.sq_sqrt hs_pos.le
  rw [covAccel4_def]
  change minkowskiMetric4 rindlerWedge4 x ((minkowskiMetric4 rindlerWedge4).leviCivitaConnection
    (chartVecSection rindlerWedge4 rindlerVec contDiffOn_rindlerVec) x
    (chartCoordBasis rindlerWedge4 x ν)) (chartCoordBasis rindlerWedge4 x μ) + _ = 0
  rw [minkowskiMetric4_covDeriv_basis, partialDeriv_rindlerVec,
    minkowskiMetric4_apply_basis_right, minkowskiMetric4_apply_basis_right,
    rindlerObserver4_accel, chartTangentEquiv_rindlerObserver4, minkowskiMatrix4_eq]
  fin_cases μ <;> fin_cases ν <;> simp [rindlerVec, Matrix.diagonal]
  all_goals field_simp [hr_ne, hs_ne]
  · linear_combination x.1 0 * x.1 1 * hr_sq
  · linear_combination -(x.1 0 ^ 2) * hr_sq
  · linear_combination -(x.1 1 ^ 2) * hr_sq
  · linear_combination x.1 0 * x.1 1 * hr_sq

/-- The expansion scalar of `rindlerObserver4` vanishes on `rindlerWedge4`. -/
@[simp] theorem rindlerObserver4_expansion (x : rindlerWedge4) :
    rindlerObserver4.expansion x = 0 := by
  rw [ObserverField.expansion_def]
  change divVec (minkowskiMetric4 rindlerWedge4).leviCivitaConnection
    (chartVecSection rindlerWedge4 rindlerVec contDiffOn_rindlerVec) x = 0
  rw [minkowskiMetric4_divVec, Fin.sum_univ_four]; simp [partialDeriv_rindlerVec]; ring

/-- The vorticity tensor of `rindlerObserver4` vanishes on `rindlerWedge4`. -/
@[simp] theorem rindlerObserver4_vorticity (x : rindlerWedge4) :
    rindlerObserver4.vorticity x = 0 := by
  refine bilinear_eq_zero_of_chartCoordBasis _ fun μ ν ↦ ?_
  rw [vorticity_basis_eq_covAccel4, rindlerObserver4_covAccel4, rindlerObserver4_covAccel4]; ring

/-- The extrinsic curvature tensor of `rindlerObserver4` vanishes on `rindlerWedge4`. -/
@[simp] theorem rindlerObserver4_extrinsicCurv (x : rindlerWedge4) :
    rindlerObserver4.extrinsicCurv x = 0 := by
  refine bilinear_eq_zero_of_chartCoordBasis _ fun μ ν ↦ ?_
  rw [extrinsicCurv_basis_eq_covAccel4, rindlerObserver4_covAccel4, rindlerObserver4_covAccel4]
  ring

/-- The shear tensor of `rindlerObserver4` vanishes on `rindlerWedge4`. -/
@[simp] theorem rindlerObserver4_shear (x : rindlerWedge4) : rindlerObserver4.shear x = 0 := by
  ext v w
  rw [shear_apply_eq_extrinsicCurv_sub, rindlerObserver4_extrinsicCurv, rindlerObserver4_expansion]
  simp

/-- `rindlerObserver4` generates a totally geodesic spatial foliation on `rindlerWedge4`. -/
theorem rindlerObserver4_totallyGeodesicFoliation :
    rindlerObserver4.almostProduct.IsDistFoliation ∧
      rindlerObserver4.almostProduct.IsDistGeodesic := by
  rw [rindlerObserver4.spatialDist_totallyGeodesicFoliation_iff]; simp

/-- `rindlerObserver4` defines a spatial foliation on `rindlerWedge4`. -/
theorem rindlerObserver4_isDistFoliation : rindlerObserver4.almostProduct.IsDistFoliation :=
  rindlerObserver4_totallyGeodesicFoliation.1

/-- The spatial distribution of `rindlerObserver4` is Frobenius involutive on `rindlerWedge4`. -/
theorem rindlerObserver4_isInvolutiveDistribution :
    IsInvolutiveDistribution 𝓘(ℝ, Fin 4 → ℝ) rindlerObserver4.spatialDist := by
  rw [rindlerObserver4.spatialDist_isInvolutiveDistribution_iff]; simp

end RindlerObserver

end Papers.arxiv_2408_16513

