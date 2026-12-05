module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jukka Tuomela, "On the restriction of
   various Laplace operators on submanifolds", arXiv:2405.11562v1,
   https://arxiv.org/abs/2405.11562v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.EllipsoidGeometry
public import Papers.arxiv_2405_11562.AdaptedFrame
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ConnectionForm

import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Connection 1-Forms, Curvature 2-Forms, and Cartan Structure Equations

Formalization (in Lean under standard Lean axioms) of the ambient and intrinsic connection
`1`-forms `ω_{ij}`, `ω^z_{ij}`, curvature `2`-forms `Ω_{ij}`, `Ω^z_{ij}`, skew-symmetry, covariant
derivative expansions, and Cartan's first and second structure equations for an adapted orthonormal
frame along a smooth isometric immersion `M² → M₀³`, from Section 2.1 of Jukka Tuomela, *"On the
restriction of various Laplace operators on submanifolds"* (`arXiv:2405.11562`).

## Main declarations

- `Papers.arxiv_2405_11562.AdaptedOrthonormalFrameOn.omega`,
  `Papers.arxiv_2405_11562.AdaptedOrthonormalFrameOn.omegaz`: ambient and intrinsic connection
  `1`-forms `ω_{ij}(X) = ⟪b^i, \overline{\nabla}_X b^j⟫` and `ω^z_{ij}(X) = ⟪b_z^i, ∇_X b_z^j⟫`,
  with smoothness, skew-symmetry, and frame covariant derivative formulas (Eq. (1)).
- `Papers.arxiv_2405_11562.AdaptedOrthonormalFrameOn.mextDeriv_theta`,
  `Papers.arxiv_2405_11562.AdaptedOrthonormalFrameOn.mextDeriv_thetaz`: Cartan's first
  structure equations `dθ^i = -∑_k ω_{ik} ∧ θ^k` and `dθ_z^i = -∑_k ω^z_{ik} ∧ θ_z^k`.
- `Papers.arxiv_2405_11562.AdaptedOrthonormalFrameOn.mextDeriv_oneForm_apply`: exterior
  derivative formula `dα(X, Y) = X(α(Y)) - Y(α(X)) - α([X, Y])` (Eq. (7)).
- `Papers.arxiv_2405_11562.AdaptedOrthonormalFrameOn.curvatureForm`,
  `Papers.arxiv_2405_11562.AdaptedOrthonormalFrameOn.curvatureFormz`,
  `Papers.arxiv_2405_11562.AdaptedOrthonormalFrameOn.mextDeriv_omega`,
  `Papers.arxiv_2405_11562.AdaptedOrthonormalFrameOn.mextDeriv_omegaz_eq_surfVol`: curvature
  `2`-forms, Cartan's second structure equation (Eq. (2)), and `dω^z_{12} = κ Ξ`.

## Source correspondence

- `laplace.tex`, Section 2.1: connection forms `ω_{ij}`, `ω^z_{ij}`,
  Eq. (1), Eq. (2), Eq. (7), and `dω^z_{12} = Ω^z_{12} = κ Ξ`.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Metric Module Set TauCeti
open scoped ContDiff InnerProductSpace Manifold Matrix TauCeti Topology

noncomputable section

namespace Papers.arxiv_2405_11562

namespace AdaptedOrthonormalFrameOn

section AmbientConnection

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ ∞ M₀]
  [RiemannianBundle (fun y : M₀ ↦ TangentSpace I₀ y)]
  [IsContMDiffRiemannianBundle I₀ ∞ E₀ (fun y : M₀ ↦ TangentSpace I₀ y)]
  {f : M → M₀} {U : Set M} {U₀ : Set M₀}
  (F : AdaptedOrthonormalFrameOn I I₀ f U U₀)

/-- The ambient connection `1`-form `ω_{ij}`, defined so that `ω_{ij}(X) = ⟪b^i, ∇_X b^j⟫`,
matching `\overline{\nabla}_{b^k} b^j = ∑_i ω_{ij}(b^k) b^i`. -/
def omega (i j : Fin 3) : RoughForm I₀ M₀ ℝ 1 :=
  F.isLocalFrameOn_b_two.connectionForm (leviCivitaConnection I₀ M₀) j i

theorem omega_def (i j : Fin 3) :
    F.omega i j = F.isLocalFrameOn_b_two.connectionForm (leviCivitaConnection I₀ M₀) j i := by
  rfl

@[simp]
theorem omega_apply {y : M₀} (hy : y ∈ U₀) (i j : Fin 3) (v : Fin 1 → TangentSpace I₀ y) :
    F.omega i j y v = inner ℝ (F.b i y) (leviCivitaConnection I₀ M₀ (F.b j) y (v 0)) := by
  rw [omega, IsLocalFrameOn.connectionForm_apply]
  exact F.isLocalFrameOn_b_two.coeff_eq_inner hy (F.orthonormal_b y hy) i _

theorem contMDiffAt_omega_one {y : M₀} (hy : y ∈ U₀) (i j : Fin 3) :
    ContMDiffAt I₀ (I₀.prod 𝓘(ℝ, E₀ [⋀^Fin 1]→L[ℝ] ℝ)) 1
      (fun z ↦ TotalSpace.mk' (E₀ [⋀^Fin 1]→L[ℝ] ℝ) z (F.omega i j z)) y := by
  let _ : ContMDiffCovariantDerivativeOn E₀ 1 (leviCivitaConnection I₀ M₀).toFun U₀ :=
    CovariantDerivative.contMDiffCovariantDerivativeOn_leviCivitaConnection
      (m := ∞) (k := ∞) F.isOpen_cod (by norm_num) (by norm_num)
  let _ : IsManifold I₀ 2 M₀ := IsManifold.of_le (n := ∞) (by norm_num)
  exact F.isLocalFrameOn_b_two.contMDiffAt_connectionForm (leviCivitaConnection I₀ M₀)
    le_rfl F.isOpen_cod hy j i

/-- Skew-symmetry of the ambient connection `1`-forms: `ω_{ij} = -ω_{ji}` on `U₀`. -/
theorem omega_skew {y : M₀} (hy : y ∈ U₀) (i j : Fin 3) :
    F.omega i j y = -F.omega j i y := by
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  simp only [ContinuousAlternatingMap.neg_apply, F.omega_apply hy]
  have hconst : (fun z ↦ inner ℝ (F.b i z) (F.b j z)) =ᶠ[𝓝 y]
      fun _ ↦ if i = j then (1 : ℝ) else 0 := by
    filter_upwards [F.isOpen_cod.mem_nhds hy] with z hz
    exact F.b_inner hz i j
  have hmetric := (isMetricCompatible_leviCivitaConnection I₀).mvfderiv_inner_eq
    (FiberBundle.extend E₀ (v 0)) (F.b_mdifferentiableAt hy i) (F.b_mdifferentiableAt hy j)
  rw [hconst.mvfderiv_eq, mvfderiv_const, zero_apply] at hmetric
  simp only [FiberBundle.extend_apply_self] at hmetric
  linarith [real_inner_comm (leviCivitaConnection I₀ M₀ (F.b i) y (v 0)) (F.b j y)]

@[simp]
theorem omega_diag {y : M₀} (hy : y ∈ U₀) (i : Fin 3) :
    F.omega i i y = 0 := by
  have h := F.omega_skew hy i i
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  have hv := congrArg (fun α ↦ α v) h
  simp only [ContinuousAlternatingMap.neg_apply] at hv
  rw [ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
  linarith

/-- Covariant derivative of the ambient frame (`\label{kova}`):
`\overline{\nabla}_v b^j = ∑_i ω_{ij}(v) b^i`. -/
theorem ambientCov_b_eq_sum {y : M₀} (hy : y ∈ U₀) (j : Fin 3) (v : TangentSpace I₀ y) :
    leviCivitaConnection I₀ M₀ (F.b j) y v = ∑ i : Fin 3, F.omega i j y ![v] • F.b i y := by
  rw [F.b_repr hy (leviCivitaConnection I₀ M₀ (F.b j) y v)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [F.omega_apply hy]
  rfl

/-- **Cartan's first structure equation**: `dθ^i = -∑_k ω_{ik} ∧ θ^k` on `U₀`. -/
theorem mextDeriv_theta {y : M₀} (hy : y ∈ U₀) (i : Fin 3) :
    mextDeriv (F.theta i) y = -∑ k : Fin 3, (F.omega i k).wedge (F.theta k) y := by
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  have hv : v = ![v 0, v 1] := by ext a; fin_cases a <;> rfl
  rw [hv]
  let X := FiberBundle.extend E₀ (v 0)
  let Y := FiberBundle.extend E₀ (v 1)
  have hX : MDiffAt (T% X) y := FiberBundle.mdifferentiableAt_extend I₀ E₀ (v 0)
  have hY : MDiffAt (T% Y) y := FiberBundle.mdifferentiableAt_extend I₀ E₀ (v 1)
  have hθ : MDifferentiableAt I₀ (I₀.prod 𝓘(ℝ, E₀ [⋀^Fin 1]→L[ℝ] ℝ))
      (fun z ↦ TotalSpace.mk' (E₀ [⋀^Fin 1]→L[ℝ] ℝ) z (F.theta i z)) y :=
    (F.contMDiffAt_theta hy i).mdifferentiableAt (by simp)
  have hd := TauCeti.mextDeriv_apply_one hθ hX hY
  simp only [X, Y, FiberBundle.extend_apply_self, F.theta_apply, Matrix.cons_val_zero] at hd
  have h1 := (isMetricCompatible_leviCivitaConnection I₀).mvfderiv_inner_eq
    X (F.b_mdifferentiableAt hy i) hY
  have h2 := (isMetricCompatible_leviCivitaConnection I₀).mvfderiv_inner_eq
    Y (F.b_mdifferentiableAt hy i) hX
  have hbr := ((leviCivitaConnection I₀ M₀).torsion_eq_zero_iff.mp
    (torsion_leviCivitaConnection_eq_zero I₀)) hX hY
  simp only [X, Y, FiberBundle.extend_apply_self] at h1 h2 hbr
  have hcancel (a b c d : ℝ) : (a + c) - (b + d) - (c - d) = a - b := by ring
  rw [hd, h1, h2, ← hbr, inner_sub_right, hcancel,
    F.ambientCov_b_eq_sum hy i (v 0), F.ambientCov_b_eq_sum hy i (v 1)]
  simp only [sum_inner, real_inner_smul_left, ContinuousAlternatingMap.neg_apply,
    ContinuousAlternatingMap.sum_apply, RoughForm.wedge_apply_one_one, F.theta_apply]
  have hswap (k : Fin 3) : F.omega k i y ![v 0] = -F.omega i k y ![v 0] := by
    rw [F.omega_skew hy k i]; rfl
  have hswap' (k : Fin 3) : F.omega k i y ![v 1] = -F.omega i k y ![v 1] := by
    rw [F.omega_skew hy k i]; rfl
  simp only [hswap, hswap', neg_mul, Finset.sum_neg_distrib, Matrix.cons_val_zero]
  have hneg (a b : ℝ) : -a - -b = -(a - b) := by ring
  rw [hneg, ← Finset.sum_sub_distrib]

section AmbientCurvature

variable [T2Space M₀]

/-- The ambient curvature `2`-form `Ω_{ij}(u, v) = ⟪b^i, R^{M₀}(u, v) b^j⟫`. -/
def curvatureForm (i j : Fin 3) : RoughForm I₀ M₀ ℝ 2 := fun y ↦
  AlternatingMap.toContinuousAlternatingMap
    { toFun := fun v ↦
        inner ℝ (F.b i y) ((leviCivitaConnection I₀ M₀).curvatureTensor y (v 0) (v 1) (F.b j y))
      map_update_add' := fun v k a b ↦ by fin_cases k <;> simp [inner_add_right]
      map_update_smul' := fun v k c a ↦ by fin_cases k <;> simp [real_inner_smul_right]
      map_eq_zero_of_eq' := fun v {k l} hkl hne ↦ by
        have h01 : v 0 = v 1 := by
          fin_cases k <;> fin_cases l
          · exact False.elim (hne rfl)
          · exact hkl
          · exact hkl.symm
          · exact False.elim (hne rfl)
        rw [h01]
        simp }

@[simp]
theorem curvatureForm_apply (i j : Fin 3) (y : M₀) (v : Fin 2 → TangentSpace I₀ y) :
    F.curvatureForm i j y v =
      inner ℝ (F.b i y) ((leviCivitaConnection I₀ M₀).curvatureTensor y (v 0) (v 1) (F.b j y)) := by
  rw [curvatureForm, AlternatingMap.coe_toContinuousAlternatingMap]
  rfl

/-- On a flat ambient manifold (`R^{M₀} = 0`), all curvature `2`-forms `Ω_{ij}` vanish. -/
theorem curvatureForm_eq_zero_of_flat {y : M₀}
    (hflat : (leviCivitaConnection I₀ M₀).curvatureTensor y = 0) (i j : Fin 3) :
    F.curvatureForm i j y = 0 := by
  ext v
  rw [curvatureForm_apply, hflat]
  simp

/-- **Cartan's second structure equation** (`\label{kaare}`):
`dω_{ij} = -∑_k ω_{ik} ∧ ω_{kj} + Ω_{ij}` on `U₀`. -/
theorem mextDeriv_omega {y : M₀} (hy : y ∈ U₀) (i j : Fin 3) :
    mextDeriv (F.omega i j) y =
      -∑ k : Fin 3, (F.omega i k).wedge (F.omega k j) y + F.curvatureForm i j y := by
  let _ : ContMDiffCovariantDerivativeOn E₀ 1 (leviCivitaConnection I₀ M₀).toFun U₀ :=
    CovariantDerivative.contMDiffCovariantDerivativeOn_leviCivitaConnection
      (m := ∞) (k := ∞) F.isOpen_cod (by norm_num) (by norm_num)
  let _ : IsManifold I₀ 2 M₀ := IsManifold.of_le (n := ∞) (by norm_num)
  let _ : IsManifold I₀ (∞ + 1) M₀ := by simpa using (inferInstance : IsManifold I₀ ∞ M₀)
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  have hv : v = ![v 0, v 1] := by ext a; fin_cases a <;> rfl
  rw [hv]
  obtain ⟨X, hX_cmd, hX0⟩ := FiberBundle.exists_contMDiff_section_eq I₀ E₀ ∞ (v 0)
  obtain ⟨Y, hY_cmd, hY0⟩ := FiberBundle.exists_contMDiff_section_eq I₀ E₀ ∞ (v 1)
  have hX : CMDiff[U₀] 1 (T% X) := (hX_cmd.of_le (by simp)).contMDiffOn
  have hY : CMDiff[U₀] 1 (T% Y) := (hY_cmd.of_le (by simp)).contMDiffOn
  have hcartan := F.isLocalFrameOn_b_two.coeff_curvatureOperator_eq_mextDeriv_add_wedge
    (leviCivitaConnection I₀ M₀) le_rfl F.isOpen_cod hy hX hY j i
  have hcurv :
      (leviCivitaConnection I₀ M₀).curvatureTensor y (v 0) (v 1) (F.b j y) =
        (leviCivitaConnection I₀ M₀).curvatureOperator X Y (F.b j) y := by
    rw [← hX0, ← hY0]
    exact (leviCivitaConnection I₀ M₀).curvatureTensor_apply_of_contMDiffOn
      y F.isOpen_cod hy hX_cmd.contMDiffOn hY_cmd.contMDiffOn (F.isLocalFrameOn_b.contMDiffOn j)
  have hcoeff : F.isLocalFrameOn_b_two.coeff i y
      ((leviCivitaConnection I₀ M₀).curvatureOperator X Y (F.b j) y) =
      F.curvatureForm i j y ![v 0, v 1] := by
    rw [← hcurv, F.isLocalFrameOn_b_two.coeff_eq_inner hy (F.orthonormal_b y hy) i,
      curvatureForm_apply]
    rfl
  simp only [hX0, hY0] at hcartan
  rw [hcoeff] at hcartan
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.neg_apply,
    ContinuousAlternatingMap.sum_apply, ← F.omega_def] at hcartan ⊢
  linarith

end AmbientCurvature

end AmbientConnection

section IntrinsicConnection

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ ∞ M₀]
  [RiemannianBundle (fun y : M₀ ↦ TangentSpace I₀ y)]
  {f : M → M₀} {U : Set M} {U₀ : Set M₀}
  (F : AdaptedOrthonormalFrameOn I I₀ f U U₀)

/-- The intrinsic connection `1`-form `ω^z_{ij}` on `M`, defined so that
`ω^z_{ij}(X) = ⟪b_z^i, ∇_X b_z^j⟫`. -/
def omegaz (i j : Fin 2) : RoughForm I M ℝ 1 :=
  F.isLocalFrameOn_bz_two.connectionForm (leviCivitaConnection I M) j i

theorem omegaz_def (i j : Fin 2) :
    F.omegaz i j = F.isLocalFrameOn_bz_two.connectionForm (leviCivitaConnection I M) j i := by
  rfl

@[simp]
theorem omegaz_apply {x : M} (hx : x ∈ U) (i j : Fin 2) (v : Fin 1 → TangentSpace I x) :
    F.omegaz i j x v = inner ℝ (F.bz i x) (leviCivitaConnection I M (F.bz j) x (v 0)) := by
  rw [omegaz, IsLocalFrameOn.connectionForm_apply]
  exact F.isLocalFrameOn_bz_two.coeff_eq_inner hx (F.orthonormal_bz x hx) i _

theorem contMDiffAt_omegaz_one {x : M} (hx : x ∈ U) (i j : Fin 2) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 1
      (fun z ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) z (F.omegaz i j z)) x := by
  let _ : ContMDiffCovariantDerivativeOn E 1 (leviCivitaConnection I M).toFun U :=
    CovariantDerivative.contMDiffCovariantDerivativeOn_leviCivitaConnection
      (m := ∞) (k := ∞) F.isOpen_dom (by norm_num) (by norm_num)
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by norm_num)
  exact F.isLocalFrameOn_bz_two.contMDiffAt_connectionForm (leviCivitaConnection I M)
    le_rfl F.isOpen_dom hx j i

/-- Skew-symmetry of the intrinsic connection `1`-forms: `ω^z_{ij} = -ω^z_{ji}` on `U`. -/
theorem omegaz_skew {x : M} (hx : x ∈ U) (i j : Fin 2) :
    F.omegaz i j x = -F.omegaz j i x := by
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  simp only [ContinuousAlternatingMap.neg_apply, F.omegaz_apply hx]
  have hconst : (fun z ↦ inner ℝ (F.bz i z) (F.bz j z)) =ᶠ[𝓝 x]
      fun _ ↦ if i = j then (1 : ℝ) else 0 := by
    filter_upwards [F.isOpen_dom.mem_nhds hx] with z hz
    exact F.bz_inner hz i j
  have hmetric := (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq
    (FiberBundle.extend E (v 0)) (F.bz_mdifferentiableAt hx i) (F.bz_mdifferentiableAt hx j)
  rw [hconst.mvfderiv_eq, mvfderiv_const, zero_apply] at hmetric
  simp only [FiberBundle.extend_apply_self] at hmetric
  linarith [real_inner_comm (leviCivitaConnection I M (F.bz i) x (v 0)) (F.bz j x)]

@[simp]
theorem omegaz_diag {x : M} (hx : x ∈ U) (i : Fin 2) :
    F.omegaz i i x = 0 := by
  have h := F.omegaz_skew hx i i
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  have hv := congrArg (fun α ↦ α v) h
  simp only [ContinuousAlternatingMap.neg_apply] at hv
  rw [ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
  linarith

/-- Intrinsic covariant derivative of `b_z`: `\nabla_v b_z^j = ∑_i ω^z_{ij}(v) b_z^i`. -/
theorem intrinsicCov_bz_eq_sum {x : M} (hx : x ∈ U) (j : Fin 2) (v : TangentSpace I x) :
    leviCivitaConnection I M (F.bz j) x v = ∑ i : Fin 2, F.omegaz i j x ![v] • F.bz i x := by
  rw [F.bz_repr hx (leviCivitaConnection I M (F.bz j) x v)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [F.omegaz_apply hx]
  rfl

/-- Intrinsic Cartan's first structure equation: `dθ_z^i = -∑_k ω^z_{ik} ∧ θ_z^k` on `U`. -/
theorem mextDeriv_thetaz {x : M} (hx : x ∈ U) (i : Fin 2) :
    mextDeriv (F.thetaz i) x = -∑ k : Fin 2, (F.omegaz i k).wedge (F.thetaz k) x := by
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  have hv : v = ![v 0, v 1] := by ext a; fin_cases a <;> rfl
  rw [hv]
  let X := FiberBundle.extend E (v 0)
  let Y := FiberBundle.extend E (v 1)
  have hX : MDiffAt (T% X) x := FiberBundle.mdifferentiableAt_extend I E (v 0)
  have hY : MDiffAt (T% Y) x := FiberBundle.mdifferentiableAt_extend I E (v 1)
  have hθ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
      (fun z ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) z (F.thetaz i z)) x :=
    (F.contMDiffAt_thetaz hx i).mdifferentiableAt (by simp)
  have hd := TauCeti.mextDeriv_apply_one hθ hX hY
  simp only [X, Y, FiberBundle.extend_apply_self, F.thetaz_apply, Matrix.cons_val_zero] at hd
  have h1 := (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq
    X (F.bz_mdifferentiableAt hx i) hY
  have h2 := (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq
    Y (F.bz_mdifferentiableAt hx i) hX
  have hbr := ((leviCivitaConnection I M).torsion_eq_zero_iff.mp
    (torsion_leviCivitaConnection_eq_zero I)) hX hY
  simp only [X, Y, FiberBundle.extend_apply_self] at h1 h2 hbr
  have hcancel (a b c d : ℝ) : (a + c) - (b + d) - (c - d) = a - b := by ring
  rw [hd, h1, h2, ← hbr, inner_sub_right, hcancel,
    F.intrinsicCov_bz_eq_sum hx i (v 0), F.intrinsicCov_bz_eq_sum hx i (v 1)]
  simp only [sum_inner, real_inner_smul_left, ContinuousAlternatingMap.neg_apply,
    ContinuousAlternatingMap.sum_apply, RoughForm.wedge_apply_one_one, F.thetaz_apply]
  have hswap (k : Fin 2) : F.omegaz k i x ![v 0] = -F.omegaz i k x ![v 0] := by
    rw [F.omegaz_skew hx k i]; rfl
  have hswap' (k : Fin 2) : F.omegaz k i x ![v 1] = -F.omegaz i k x ![v 1] := by
    rw [F.omegaz_skew hx k i]; rfl
  simp only [hswap, hswap', neg_mul, Finset.sum_neg_distrib, Matrix.cons_val_zero]
  have hneg (a b : ℝ) : -a - -b = -(a - b) := by ring
  rw [hneg, ← Finset.sum_sub_distrib]

section IntrinsicCurvature

variable [T2Space M]

/-- The intrinsic curvature `2`-form `Ω^z_{ij}(u, v) = ⟪b_z^i, R^M(u, v) b_z^j⟫`. -/
def curvatureFormz (i j : Fin 2) : RoughForm I M ℝ 2 := fun x ↦
  AlternatingMap.toContinuousAlternatingMap
    { toFun := fun v ↦
        inner ℝ (F.bz i x) ((leviCivitaConnection I M).curvatureTensor x (v 0) (v 1) (F.bz j x))
      map_update_add' := fun v k a b ↦ by fin_cases k <;> simp [inner_add_right]
      map_update_smul' := fun v k c a ↦ by fin_cases k <;> simp [real_inner_smul_right]
      map_eq_zero_of_eq' := fun v {k l} hkl hne ↦ by
        have h01 : v 0 = v 1 := by
          fin_cases k <;> fin_cases l
          · exact False.elim (hne rfl)
          · exact hkl
          · exact hkl.symm
          · exact False.elim (hne rfl)
        rw [h01]
        simp }

@[simp]
theorem curvatureFormz_apply (i j : Fin 2) (x : M) (v : Fin 2 → TangentSpace I x) :
    F.curvatureFormz i j x v =
      inner ℝ (F.bz i x) ((leviCivitaConnection I M).curvatureTensor x (v 0) (v 1) (F.bz j x)) := by
  rw [curvatureFormz, AlternatingMap.coe_toContinuousAlternatingMap]
  rfl

/-- Intrinsic Cartan's second structure equation on `M`: `dω^z_{01} = Ω^z_{01}` on `U`. -/
theorem mextDeriv_omegaz_zero_one {x : M} (hx : x ∈ U) :
    mextDeriv (F.omegaz 0 1) x = F.curvatureFormz 0 1 x := by
  let _ : ContMDiffCovariantDerivativeOn E 1 (leviCivitaConnection I M).toFun U :=
    CovariantDerivative.contMDiffCovariantDerivativeOn_leviCivitaConnection
      (m := ∞) (k := ∞) F.isOpen_dom (by norm_num) (by norm_num)
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by norm_num)
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  have hv : v = ![v 0, v 1] := by ext a; fin_cases a <;> rfl
  rw [hv]
  obtain ⟨X, hX_cmd, hX0⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ (v 0)
  obtain ⟨Y, hY_cmd, hY0⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ (v 1)
  have hX : CMDiff[U] 1 (T% X) := (hX_cmd.of_le (by simp)).contMDiffOn
  have hY : CMDiff[U] 1 (T% Y) := (hY_cmd.of_le (by simp)).contMDiffOn
  have hcartan := F.isLocalFrameOn_bz_two.coeff_curvatureOperator_eq_mextDeriv_add_wedge
    (leviCivitaConnection I M) le_rfl F.isOpen_dom hx hX hY 1 0
  have hcurv :
      (leviCivitaConnection I M).curvatureTensor x (v 0) (v 1) (F.bz 1 x) =
        (leviCivitaConnection I M).curvatureOperator X Y (F.bz 1) x := by
    rw [← hX0, ← hY0]
    exact (leviCivitaConnection I M).curvatureTensor_apply_of_contMDiffOn
      x F.isOpen_dom hx hX_cmd.contMDiffOn hY_cmd.contMDiffOn (F.isLocalFrameOn_bz.contMDiffOn 1)
  have hcoeff : F.isLocalFrameOn_bz_two.coeff 0 x
      ((leviCivitaConnection I M).curvatureOperator X Y (F.bz 1) x) =
      F.curvatureFormz 0 1 x ![v 0, v 1] := by
    rw [← hcurv, F.isLocalFrameOn_bz_two.coeff_eq_inner hx (F.orthonormal_bz x hx) 0,
      curvatureFormz_apply]
    rfl
  simp only [hX0, hY0] at hcartan
  rw [hcoeff, Fin.sum_univ_two] at hcartan
  change _ = mextDeriv (F.omegaz 0 1) x ![v 0, v 1] +
    ((F.omegaz 0 0).wedge (F.omegaz 0 1) x ![v 0, v 1] +
      (F.omegaz 0 1).wedge (F.omegaz 1 1) x ![v 0, v 1]) at hcartan
  simp only [RoughForm.wedge_apply_one_one, F.omegaz_diag hx 0, F.omegaz_diag hx 1,
    ContinuousAlternatingMap.coe_zero, Pi.zero_apply, zero_mul, mul_zero, sub_self,
    add_zero] at hcartan
  exact hcartan.symm

/-- Intrinsic curvature `2`-form evaluated on `{b_z^1, b_z^2}` is the Gaussian curvature:
`Ω^z_{12}(b_z^1, b_z^2) = κ`. -/
theorem curvatureFormz_apply_bz {x : M} (hx : x ∈ U) :
    F.curvatureFormz 0 1 x ![F.bz 0 x, F.bz 1 x] = TauCeti.Manifold.gaussianCurvature I M x := by
  let e : OrthonormalBasis (Fin 2) ℝ (TangentSpace I x) :=
    (F.isLocalFrameOn_bz.toBasisAt hx).toOrthonormalBasis (by
      rw [orthonormal_iff_ite]
      intro i j
      simpa using F.bz_inner hx i j)
  have he (i : Fin 2) : e i = F.bz i x := by simp [e]
  have hcov := isMetricCompatible_leviCivitaConnection I (M := M)
  rw [TauCeti.Manifold.gaussianCurvature_def,
    (leviCivitaConnection I M).scalarCurvature_eq_sum x e, Fin.sum_univ_two,
    (leviCivitaConnection I M).ricciTensor_eq_sum_inner x e,
    (leviCivitaConnection I M).ricciTensor_eq_sum_inner x e, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [he, (leviCivitaConnection I M).curvatureTensor_self, LinearMap.zero_apply,
    inner_zero_right, zero_add, add_zero, curvatureFormz_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hswap : inner ℝ ((leviCivitaConnection I M).curvatureTensor x (F.bz 1 x) (F.bz 0 x)
      (F.bz 0 x)) (F.bz 1 x) =
      inner ℝ (F.bz 0 x) ((leviCivitaConnection I M).curvatureTensor x (F.bz 0 x) (F.bz 1 x)
        (F.bz 1 x)) := by
    rw [(leviCivitaConnection I M).curvatureTensor_antisymm x (F.bz 1 x) (F.bz 0 x),
      LinearMap.neg_apply, inner_neg_left,
      hcov.inner_curvatureTensor_eq_neg x (F.bz 0 x) (F.bz 1 x) (F.bz 0 x) (F.bz 1 x),
      neg_neg, real_inner_comm]
  rw [real_inner_comm _ (F.bz 1 x), hswap]
  ring

/-- `dω^z_{12} = κ Ξ` on `U`. -/
theorem mextDeriv_omegaz_eq_surfVol {x : M} (hx : x ∈ U) :
    mextDeriv (F.omegaz 0 1) x = TauCeti.Manifold.gaussianCurvature I M x • F.surfVol x := by
  rw [F.mextDeriv_omegaz_zero_one hx]
  let e : OrthonormalBasis (Fin 2) ℝ (TangentSpace I x) :=
    (F.isLocalFrameOn_bz.toBasisAt hx).toOrthonormalBasis (by
      rw [orthonormal_iff_ite]
      intro i j
      simpa using F.bz_inner hx i j)
  have he : (⇑e : Fin 2 → TangentSpace I x) = fun i ↦ F.bz i x := funext fun i ↦ by simp [e]
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  rw [ContinuousAlternatingMap.apply_eq_det_mul _ e.toBasis,
    ContinuousAlternatingMap.apply_eq_det_mul
      (TauCeti.Manifold.gaussianCurvature I M x • F.surfVol x) e.toBasis,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  simp only [OrthonormalBasis.coe_toBasis] at *
  rw [he, F.surfVol_apply_bz hx, mul_one, show (fun i ↦ F.bz i x) = ![F.bz 0 x, F.bz 1 x] by
    ext i; fin_cases i <;> rfl, F.curvatureFormz_apply_bz hx]

end IntrinsicCurvature

end IntrinsicConnection

/-- Exterior derivative formula (`\label{omega-kaava}`): for a differentiable `1`-form `α` and
differentiable vector fields `X, Y`, `dα(X, Y) = X(α(Y)) - Y(α(X)) - α([X, Y])`. -/
theorem mextDeriv_oneForm_apply {E' H' M' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 2 M']
    {α : RoughForm I' M' ℝ 1} {X Y : Π z : M', TangentSpace I' z} {z : M'}
    (hα : MDifferentiableAt I' (I'.prod 𝓘(ℝ, E' [⋀^Fin 1]→L[ℝ] ℝ))
      (fun p ↦ TotalSpace.mk' (E' [⋀^Fin 1]→L[ℝ] ℝ) p (α p)) z)
    (hX : MDiffAt (T% X) z) (hY : MDiffAt (T% Y) z) :
    mextDeriv α z ![X z, Y z] =
      mvfderiv I' (fun p ↦ α p ![Y p]) z (X z) -
        mvfderiv I' (fun p ↦ α p ![X p]) z (Y z) - α z ![VectorField.mlieBracket I' X Y z] :=
  TauCeti.mextDeriv_apply_one hα hX hY

end AdaptedOrthonormalFrameOn

end Papers.arxiv_2405_11562
