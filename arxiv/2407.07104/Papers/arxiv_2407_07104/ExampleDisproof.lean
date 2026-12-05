module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnendu De, Uday Chand De, "Pseudo
   generalized Ricci-recurrent spacetimes and modified gravity", arXiv:2407.07104 (v1),
   https://arxiv.org/abs/2407.07104, DOI: https://doi.org/10.1142/S0217732324500627. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.TorseForming.DiagonalMetric
public import Papers.arxiv_2407_07104.Defs

import Mathlib.LinearAlgebra.Basis.SMul
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci

/-!
# Section 2 Counterexample Disproof and Non-Vacuity Witness for $P(GR_4)$ Spacetimes

Formalization and Case-2 refutation of Section 2 (`\label{2.1}`–`\label{2.14}`, line 220) of
`arXiv:2407.07104v1`, plus a standard-axioms positive `P(GR_4)` witness on `flatDeSitterMetric 3 1`.
-/

public section

open Bundle Bundle.ContMDiffRiemannianMetric CovariantDerivative FiberBundle
open Manifold TauCeti.Manifold TopologicalSpace VectorField
open scoped ContDiff Manifold

noncomputable section

namespace Papers.arxiv_2407_07104

local notation "E[" d "]" => EuclideanSpace ℝ (Fin d)

/-! ### 1. Bilinear Form (2.1) and Coordinate Degeneracy on `ℝ × E[3]` -/

/-- Symmetric bilinear form `(2.1)` on `ℝ × E[3]` (`y¹ = p.2 0`, `y² = p.2 1`, `y⁴ = p.1`):
`ds² = (dy¹)² + (y¹)²(dy²)² + (y²)²(dy³)² - (dy⁴)²`. -/
def metric21Bilin (p : ℝ × E[3]) : LinearMap.BilinForm ℝ (ℝ × E[3]) :=
  LinearMap.mk₂ ℝ (fun u v ↦ u.2 0 * v.2 0 + (p.2 0) ^ 2 * (u.2 1 * v.2 1) +
    (p.2 1) ^ 2 * (u.2 2 * v.2 2) - u.1 * v.1)
    (fun _ _ _ ↦ by simp [PiLp.add_apply]; ring) (fun _ _ _ ↦ by simp [PiLp.smul_apply]; ring)
    (fun _ _ _ ↦ by simp [PiLp.add_apply]; ring) (fun _ _ _ ↦ by simp [PiLp.smul_apply]; ring)
/-- Propositional unfolding of `metric21Bilin`. -/
lemma metric21Bilin_def (p : ℝ × E[3]) : metric21Bilin p = LinearMap.mk₂ ℝ (fun u v ↦
    u.2 0 * v.2 0 + (p.2 0) ^ 2 * (u.2 1 * v.2 1) + (p.2 1) ^ 2 * (u.2 2 * v.2 2) - u.1 * v.1)
    (fun _ _ _ ↦ by simp [PiLp.add_apply]; ring) (fun _ _ _ ↦ by simp [PiLp.smul_apply]; ring)
    (fun _ _ _ ↦ by simp [PiLp.add_apply]; ring) (fun _ _ _ ↦ by simp [PiLp.smul_apply]; ring) :=
  by rfl
/-- Pointwise evaluation of `metric21Bilin`. -/
@[simp, grind =] lemma metric21Bilin_apply (p u v : ℝ × E[3]) :
    metric21Bilin p u v = u.2 0 * v.2 0 + (p.2 0) ^ 2 * (u.2 1 * v.2 1) +
      (p.2 1) ^ 2 * (u.2 2 * v.2 2) - u.1 * v.1 := by rfl
/-- Symmetry of `metric21Bilin`. -/
lemma metric21Bilin_isSymm (p : ℝ × E[3]) : (metric21Bilin p).IsSymm :=
  ⟨fun _ _ ↦ by simp only [metric21Bilin_apply]; ring⟩

/-- Refutation of line 130: `(2.1)` degenerates whenever `y¹ = 0` or `y² = 0`. -/
theorem metric21Bilin_degenerate_of_coord_zero {p : ℝ × E[3]} (hp : p.2 0 = 0 ∨ p.2 1 = 0) :
    ¬ (metric21Bilin p).Nondegenerate := by
  intro hnd; rcases hp with h0 | h1
  · let v : ℝ × E[3] := (0, EuclideanSpace.single 1 1)
    have hc := congrArg (fun x : ℝ × E[3] ↦ x.2 1) (hnd.1 v fun w ↦ by simp [v, h0]); simp [v] at hc
  · let v : ℝ × E[3] := (0, EuclideanSpace.single 2 1)
    have hc := congrArg (fun x : ℝ × E[3] ↦ x.2 2) (hnd.1 v fun w ↦ by simp [v, h1]); simp [v] at hc

/-! ### 2. Honest Lorentzian Open Domain and Static Warped Metric `example21Metric` -/

/-- Open spatial fiber `{y ∈ ℝ³ | y 0 ≠ 0 ∧ y 1 ≠ 0}` where `(2.1)` is nondegenerate. -/
def example21OpenFiber : Opens E[3] := ⟨{y : E[3] | y 0 ≠ 0 ∧ y 1 ≠ 0},
  ((EuclideanSpace.proj (0 : Fin 3) : E[3] →L[ℝ] ℝ).continuous.isOpen_preimage _
    isOpen_compl_singleton).inter ((EuclideanSpace.proj (1 : Fin 3) :
      E[3] →L[ℝ] ℝ).continuous.isOpen_preimage _ isOpen_compl_singleton)⟩

/-- Base point `(0, (1, 1, 0))` witnessing nonemptiness of `↥(⊤ : Opens ℝ) × example21OpenFiber`. -/
def example21BasePoint : ↥(⊤ : Opens ℝ) × example21OpenFiber :=
  (⟨0, trivial⟩, ⟨WithLp.toLp 2 ![1, 1, 0], ⟨by norm_num, by norm_num⟩⟩)
/-- Nonemptiness of `↥(⊤ : Opens ℝ) × example21OpenFiber`. -/
theorem nonempty_example21Domain : Nonempty (↥(⊤ : Opens ℝ) × example21OpenFiber) :=
  ⟨example21BasePoint⟩

/-- Diagonal spatial scale functions `(1, y¹, y²)` of `(2.1)` on `example21OpenFiber`. -/
def example21Scale : Fin 3 → example21OpenFiber → ℝ := ![fun _ ↦ 1, fun y ↦ y.1 0, fun y ↦ y.1 1]
@[simp] private lemma example21Scale_zero : example21Scale 0 = fun _ ↦ 1 := rfl
@[simp] private lemma example21Scale_one : example21Scale 1 = fun y ↦ y.1 0 := rfl
@[simp] private lemma example21Scale_two : example21Scale 2 = fun y ↦ y.1 1 := rfl
private lemma contMDiff_example21Scale (i : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (example21Scale i) := by
  fin_cases i; exacts [contMDiff_const,
    (EuclideanSpace.proj (0 : Fin 3) : E[3] →L[ℝ] ℝ).contDiff.contMDiff.comp contMDiff_subtype_val,
    (EuclideanSpace.proj (1 : Fin 3) : E[3] →L[ℝ] ℝ).contDiff.contMDiff.comp contMDiff_subtype_val]
private lemma example21Scale_ne_zero (i : Fin 3) (y : example21OpenFiber) :
    example21Scale i y ≠ 0 := by fin_cases i; exacts [one_ne_zero, y.2.1, y.2.2]
private lemma mdiff_y (k : Fin 3) (y : example21OpenFiber) :
    MDiffAt (fun z : example21OpenFiber ↦ z.1 k) y :=
  (((EuclideanSpace.proj k : E[3] →L[ℝ] ℝ).contDiff.contMDiff.comp
    (contMDiff_subtype_val (n := ∞))) y).mdifferentiableAt (by simp)

/-- Smooth spatial metric `(dy¹)² + (y¹)²(dy²)² + (y²)²(dy³)²` on `example21OpenFiber`. -/
def example21FiberMetric :
    ContMDiffRiemannianMetric (𝓡 3) ∞ E[3] (fun y : example21OpenFiber ↦ TangentSpace (𝓡 3) y) :=
  openDiagonalRiemannianMetric example21OpenFiber example21Scale
    contMDiff_example21Scale example21Scale_ne_zero
/-- Smooth Lorentzian static warped metric `(2.1)` on `↥(⊤ : Opens ℝ) × example21OpenFiber`. -/
def example21Metric : ContMDiffNondegenerateMetric
    (I := 𝓘(ℝ, ℝ).prod (𝓡 3)) (M := ↥(⊤ : Opens ℝ) × example21OpenFiber) :=
  grwWarpedMetric (⊤ : Opens ℝ) (fun _ ↦ 1) contMDiff_const (fun _ ↦ zero_lt_one)
    example21FiberMetric
/-- `example21Metric` is a genuine 4-dimensional Lorentzian metric of signature `(3, 1)`. -/
theorem isLorentzianMetric_example21Metric : IsLorentzianMetric 3 example21Metric := by
  simpa only [example21Metric, finrank_euclideanSpace_fin] using isLorentzianMetric_grwWarpedMetric
    (⊤ : Opens ℝ) (fun _ ↦ 1) contMDiff_const (fun _ ↦ zero_lt_one) example21FiberMetric

/-- `example21Metric` agrees pointwise with `metric21Bilin` under coordinate identification. -/
theorem example21Metric_eq_metric21Bilin (p : ↥(⊤ : Opens ℝ) × example21OpenFiber)
    (u v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p) : example21Metric p u v =
      metric21Bilin (p.1.1, p.2.1)
        (NormedSpace.fromTangentSpace p.1.1
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 (tangentSpaceProdEquiv p u).1),
          tangentSpaceCastModel (𝓡 3) p.2 (tangentSpaceProdEquiv p u).2)
        (NormedSpace.fromTangentSpace p.1.1
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 (tangentSpaceProdEquiv p v).1),
          tangentSpaceCastModel (𝓡 3) p.2 (tangentSpaceProdEquiv p v).2) := by
  rw [example21Metric, grwWarpedMetric_apply, one_pow, one_mul, example21FiberMetric,
    openDiagonalRiemannianMetric_inner, Fin.sum_univ_three]
  simp only [Fin.isValue, example21Scale_zero, example21Scale_one, example21Scale_two,
    one_pow, one_mul, metric21Bilin_apply]; ring

private def example21FiberCoordField (i : Fin 3) (y : example21OpenFiber) :
    TangentSpace (𝓡 3) y := (tangentSpaceCastModel (𝓡 3) y).symm (EuclideanSpace.single i 1)
private abbrev XF := example21FiberCoordField
private abbrev covF := example21FiberMetric.toNondegenerateMetric.leviCivitaConnection
local notation "ocp" => openCoordPartial example21OpenFiber
private lemma castModel_XF (y : example21OpenFiber) (a b : Fin 3) :
    (tangentSpaceCastModel (𝓡 3) y (XF a y)) b = if a = b then 1 else 0 := by
  simp [XF, example21FiberCoordField, PiLp.single_apply, eq_comm]
private lemma example21FiberCoordField_eq_smul_frame (i : Fin 3) (y : example21OpenFiber) :
    XF i y = example21Scale i y • openDiagonalFrame example21OpenFiber example21Scale i y := by
  rw [XF, example21FiberCoordField, openDiagonalFrame_def, ← map_smul, smul_smul,
    mul_inv_cancel₀ (example21Scale_ne_zero i y), one_smul]
private lemma contMDiff_example21FiberCoordField (i : Fin 3) : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
    (fun y : example21OpenFiber ↦ (⟨y, XF i y⟩ : TangentBundle (𝓡 3) example21OpenFiber)) := by
  rw [show XF i = example21Scale i • openDiagonalFrame example21OpenFiber example21Scale i from
    funext (example21FiberCoordField_eq_smul_frame i)]
  exact (contMDiff_example21Scale i).smul_section (contMDiff_openDiagonalFrame
    example21OpenFiber contMDiff_example21Scale example21Scale_ne_zero i)
private lemma mdifferentiableAt_example21FiberCoordField (i : Fin 3) (y : example21OpenFiber) :
    MDiffAt (T% (XF i)) y := ((contMDiff_example21FiberCoordField i) y).mdifferentiableAt (by simp)

/-- Spatial coordinate vector field `∂_{y^{i+1}}` (`i : Fin 3`) on `example21Metric` domain. -/
def example21CoordField (i : Fin 3) (p : ↥(⊤ : Opens ℝ) × example21OpenFiber) :
    TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p :=
  prodVectorField (0 : Π _ : ↥(⊤ : Opens ℝ), TangentSpace 𝓘(ℝ, ℝ) _) (XF i) p
/-- Smoothness of `example21CoordField i`. -/
theorem contMDiff_example21CoordField (i : Fin 3) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)).tangent ∞
      (fun p ↦ (⟨p, example21CoordField i p⟩ : TangentBundle _ _)) :=
  contMDiff_prodVectorField (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ)))
    (contMDiff_example21FiberCoordField i)
/-- Timelike coordinate vector field `∂_{y⁴}` on the domain of `example21Metric`. -/
def example21TimeField (p : ↥(⊤ : Opens ℝ) × example21OpenFiber) :
    TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p := grwUnitTimeField (⊤ : Opens ℝ) example21OpenFiber p
/-- Smoothness of `example21TimeField`. -/
theorem contMDiff_example21TimeField :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)).tangent ∞
      (fun p ↦ (⟨p, example21TimeField p⟩ : TangentBundle _ _)) :=
  contMDiff_grwUnitTimeField (⊤ : Opens ℝ)
private lemma tangentSpaceProdEquiv_example21CoordField (i : Fin 3)
    (p : ↥(⊤ : Opens ℝ) × example21OpenFiber) :
    tangentSpaceProdEquiv p (example21CoordField i p) = (0, XF i p.2) :=
  tangentSpaceProdEquiv_prodVectorField _ _ p
private lemma tangentSpaceProdEquiv_example21TimeField
    (p : ↥(⊤ : Opens ℝ) × example21OpenFiber) :
    tangentSpaceProdEquiv p (example21TimeField p) = (openRealUnitField (⊤ : Opens ℝ) p.1, 0) :=
  tangentSpaceProdEquiv_grwUnitTimeField (⊤ : Opens ℝ) p

/-- Metric component formula `(2.2)` on spatial coordinate vector fields `example21CoordField`. -/
@[simp, grind =] theorem example21Metric_coord (i j : Fin 3)
    (p : ↥(⊤ : Opens ℝ) × example21OpenFiber) : example21Metric p (example21CoordField i p)
      (example21CoordField j p) = if i = j then example21Scale i p.2 ^ 2 else 0 := by
  rw [example21Metric, grwWarpedMetric_apply, tangentSpaceProdEquiv_example21CoordField,
    tangentSpaceProdEquiv_example21CoordField]
  simp only [map_zero, mul_zero, neg_zero, one_pow, one_mul, zero_add,
    example21FiberCoordField_eq_smul_frame, map_smul, smul_apply, smul_eq_mul, example21FiberMetric,
    openDiagonalRiemannianMetric_inner_openDiagonalFrame]
  split_ifs with hij <;> (try subst hij) <;> ring

/-- `g₁₁ = 1` from `(2.2)`. -/
theorem example21Metric_coord_zero_zero (p : ↥(⊤ : Opens ℝ) × example21OpenFiber) :
    example21Metric p (example21CoordField 0 p) (example21CoordField 0 p) = 1 := by simp
/-- `g₂₂ = (y¹)²` from `(2.2)`. -/
theorem example21Metric_coord_one_one (p : ↥(⊤ : Opens ℝ) × example21OpenFiber) :
    example21Metric p (example21CoordField 1 p) (example21CoordField 1 p) = (p.2.1 0) ^ 2 := by simp
/-- `g₃₃ = (y²)²` from `(2.2)`. -/
theorem example21Metric_coord_two_two (p : ↥(⊤ : Opens ℝ) × example21OpenFiber) :
    example21Metric p (example21CoordField 2 p) (example21CoordField 2 p) = (p.2.1 1) ^ 2 := by simp
/-- `g₄₄ = -1` from `(2.2)`. -/
@[simp, grind =] theorem example21Metric_time_time (p : ↥(⊤ : Opens ℝ) × example21OpenFiber) :
    example21Metric p (example21TimeField p) (example21TimeField p) = -1 :=
  grwWarpedMetric_grwUnitTimeField_self (⊤ : Opens ℝ) (fun _ ↦ 1) contMDiff_const
    (fun _ ↦ zero_lt_one) example21FiberMetric p
/-- Orthogonality `g(∂_i, ∂_4) = 0`. -/
@[simp, grind =] theorem example21Metric_coord_time (i : Fin 3)
    (p : ↥(⊤ : Opens ℝ) × example21OpenFiber) :
    example21Metric p (example21CoordField i p) (example21TimeField p) = 0 := by
  rw [example21Metric, grwWarpedMetric_apply, tangentSpaceProdEquiv_example21CoordField,
    tangentSpaceProdEquiv_example21TimeField]; simp [map_zero]
/-- Orthogonality `g(∂_4, ∂_i) = 0`. -/
@[simp, grind =] theorem example21Metric_time_coord (i : Fin 3)
    (p : ↥(⊤ : Opens ℝ) × example21OpenFiber) :
    example21Metric p (example21TimeField p) (example21CoordField i p) = 0 := by
  rw [example21Metric.apply_comm, example21Metric_coord_time]

/-! ### 3. Levi-Civita Connection and Christoffel Identities (2.4) -/

private lemma ocp_scale (i k : Fin 3) (y : example21OpenFiber) : ocp k (example21Scale i) y =
    if i = 1 ∧ k = 0 then 1 else if i = 2 ∧ k = 1 then 1 else 0 := by
  fin_cases i <;> fin_cases k <;> simp [example21Scale_zero, example21Scale_one,
    example21Scale_two, openCoordPartial_const, openCoordPartial_coord]

private lemma leviCivita_fiber_coord (i j : Fin 3) (y : example21OpenFiber) :
    covF (XF j) y (XF i y) =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then (y.1 0)⁻¹ • XF 1 y
      else if i = 1 ∧ j = 1 then (-y.1 0) • XF 0 y
      else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then (y.1 1)⁻¹ • XF 2 y
      else if i = 2 ∧ j = 2 then (-(y.1 1 / y.1 0 ^ 2)) • XF 1 y else 0 := by
  let _ : RiemannianBundle (fun z : example21OpenFiber ↦ TangentSpace (𝓡 3) z) :=
    ⟨example21FiberMetric.toRiemannianMetric⟩
  rw [covF, leviCivitaConnection_toNondegenerateMetric_apply_eq_of_inner_eq example21FiberMetric
      (fun _ _ _ ↦ rfl) (mdifferentiableAt_example21FiberCoordField j y),
    show XF j = fun z ↦ example21Scale j z • openDiagonalFrame example21OpenFiber example21Scale j z
      from funext (example21FiberCoordField_eq_smul_frame j),
    example21FiberCoordField_eq_smul_frame i y, map_smul]
  have hc : MDiffAt (example21Scale j) y :=
    ((contMDiff_example21Scale j) y).mdifferentiableAt (by simp)
  have hy0 := y.2.1; have hy1 := y.2.2
  rcases eq_or_ne i j with rfl | hij
  · erw [leviCivitaConnection_smul_openDiagonalFrame_self example21OpenFiber
      contMDiff_example21Scale example21Scale_ne_zero hc i]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · simp [example21Scale_zero]
    · rw [show (Finset.univ.erase (1 : Fin 3)) = {0, 2} by decide,
        Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2), ocp_scale, ocp_scale, ocp_scale]
      simp [example21FiberCoordField_eq_smul_frame, smul_smul, hy0]
    · rw [show (Finset.univ.erase (2 : Fin 3)) = {0, 1} by decide,
        Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), ocp_scale, ocp_scale, ocp_scale]
      simp [example21FiberCoordField_eq_smul_frame, smul_smul]; field_simp [hy0, hy1]
  · erw [leviCivitaConnection_smul_openDiagonalFrame_of_ne example21OpenFiber
      contMDiff_example21Scale example21Scale_ne_zero hc hij]
    rw [ocp_scale, ocp_scale]
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      first | exact absurd rfl hij |
        (simp [example21FiberCoordField_eq_smul_frame, hy0, hy1]; done) |
        (simp [example21FiberCoordField_eq_smul_frame, smul_smul]; congr 1; field_simp [hy0, hy1])

private lemma mlieBracket_fiber_coord (i j : Fin 3) (y : example21OpenFiber) :
    mlieBracket (𝓡 3) (XF i) (XF j) y = 0 := by
  have : IsManifold (𝓡 3) 2 example21OpenFiber := IsManifold.of_le (n := ∞) (by simp)
  have htf := (CovariantDerivative.torsion_eq_zero_iff covF |>.mp
    example21FiberMetric.toNondegenerateMetric.isLeviCivitaConnection_leviCivitaConnection.torsion)
    (mdifferentiableAt_example21FiberCoordField i y)
    (mdifferentiableAt_example21FiberCoordField j y)
  rw [show covF (XF j) y (XF i y) = covF (XF i) y (XF j y) by
      fin_cases i <;> fin_cases j <;> simp [leviCivita_fiber_coord], sub_self] at htf
  exact htf.symm

/-- Full Levi-Civita derivative table `(2.4)` on `example21Metric` for spatial coordinate fields. -/
theorem leviCivitaConnection_example21CoordField (i j : Fin 3)
    (p : ↥(⊤ : Opens ℝ) × example21OpenFiber) :
    example21Metric.leviCivitaConnection (example21CoordField j) p (example21CoordField i p) =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then (p.2.1 0)⁻¹ • example21CoordField 1 p
      else if i = 1 ∧ j = 1 then (-p.2.1 0) • example21CoordField 0 p
      else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then (p.2.1 1)⁻¹ • example21CoordField 2 p
      else if i = 2 ∧ j = 2 then (-(p.2.1 1 / p.2.1 0 ^ 2)) • example21CoordField 1 p else 0 := by
  apply (tangentSpaceProdEquiv p).injective; rw [example21Metric]; unfold example21CoordField
  rw [leviCivitaConnection_grwWarpedMetric_vertical (⊤ : Opens ℝ) (fun _ ↦ 1) contMDiff_const
      (fun _ ↦ zero_lt_one) example21FiberMetric (XF i)
      (mdifferentiableAt_example21FiberCoordField j p.2), show timeDeriv (⊤ : Opens ℝ)
      (fun _ ↦ (1 : ℝ)) p.1 = 0 by rw [timeDeriv_def, mvfderiv_const, _root_.zero_apply],
    mul_zero, zero_mul, zero_smul, leviCivita_fiber_coord i j p.2]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Fin.isValue, Fin.reduceEq, one_ne_zero, zero_ne_one, and_self, and_false, false_and, or_self,
    ↓reduceIte, or_true, true_or, map_zero, map_smul, tangentSpaceProdEquiv_prodVectorField,
    Prod.smul_mk, Pi.zero_apply, smul_zero] <;> rfl

/-- `∇_{∂_1} ∂_1 = -y¹ ∂_0`, matching `Γ¹₂₂ = -y¹` in `(2.4)`. -/
theorem leviCivitaConnection_example21CoordField_one_one (p : ↥(⊤ : Opens ℝ) × example21OpenFiber) :
    example21Metric.leviCivitaConnection (example21CoordField 1) p (example21CoordField 1 p) =
      (-p.2.1 0) • example21CoordField 0 p := by simp [leviCivitaConnection_example21CoordField]
/-- `∇_{∂_0} ∂_1 = (1/y¹) ∂_1`, matching `Γ²₁₂ = 1/y¹` in `(2.4)`. -/
theorem leviCivitaConnection_example21CoordField_zero_one
    (p : ↥(⊤ : Opens ℝ) × example21OpenFiber) : example21Metric.leviCivitaConnection
      (example21CoordField 1) p (example21CoordField 0 p) =
      (p.2.1 0)⁻¹ • example21CoordField 1 p := by simp [leviCivitaConnection_example21CoordField]
/-- `∇_{∂_2} ∂_2 = -(y²/(y¹)²) ∂_1`, matching `Γ²₃₃ = -y²/(y¹)²` in `(2.4)`. -/
theorem leviCivitaConnection_example21CoordField_two_two (p : ↥(⊤ : Opens ℝ) × example21OpenFiber) :
    example21Metric.leviCivitaConnection (example21CoordField 2) p (example21CoordField 2 p) =
      (-(p.2.1 1 / p.2.1 0 ^ 2)) • example21CoordField 1 p := by
  simp [leviCivitaConnection_example21CoordField]
/-- `∇_{∂_1} ∂_2 = (1/y²) ∂_2`, matching `Γ³₂₃ = 1/y²` in `(2.4)`. -/
theorem leviCivitaConnection_example21CoordField_one_two (p : ↥(⊤ : Opens ℝ) × example21OpenFiber) :
    example21Metric.leviCivitaConnection (example21CoordField 2) p (example21CoordField 1 p) =
      (p.2.1 1)⁻¹ • example21CoordField 2 p := by simp [leviCivitaConnection_example21CoordField]
/-- All covariant derivatives of `example21TimeField` vanish on `example21Metric`. -/
@[simp, grind =] theorem leviCivitaConnection_example21TimeField_any
    (p : ↥(⊤ : Opens ℝ) × example21OpenFiber) (u : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p) :
    example21Metric.leviCivitaConnection example21TimeField p u = 0 := by
  apply (tangentSpaceProdEquiv p).injective
  rw [example21Metric, show example21TimeField = grwUnitTimeField (⊤ : Opens ℝ) _ from rfl,
    leviCivitaConnection_grwUnitTimeField, map_zero, show timeDeriv (⊤ : Opens ℝ) (fun _ ↦
      (1 : ℝ)) p.1 = 0 by rw [timeDeriv_def, mvfderiv_const, _root_.zero_apply],
    zero_div, zero_smul]; rfl
/-- All covariant derivatives `∇_{∂_4} ∂_i` along `example21TimeField` vanish. -/
@[simp, grind =] theorem leviCivitaConnection_example21CoordField_time (i : Fin 3)
    (p : ↥(⊤ : Opens ℝ) × example21OpenFiber) :
    example21Metric.leviCivitaConnection (example21CoordField i) p (example21TimeField p) = 0 := by
  apply (tangentSpaceProdEquiv p).injective
  rw [example21Metric, show example21CoordField i = prodVectorField
      (fun t : ↥(⊤ : Opens ℝ) ↦ (0 : TangentSpace 𝓘(ℝ, ℝ) t)) (XF i) from rfl,
    leviCivitaConnection_grwWarpedMetric_prodVectorField (⊤ : Opens ℝ) (fun _ ↦ 1) contMDiff_const
      (fun _ ↦ zero_lt_one) example21FiberMetric ((contMDiff_zeroSection (B := ↥(⊤ : Opens ℝ)) ℝ
        (TangentSpace 𝓘(ℝ, ℝ))).mdifferentiableAt one_ne_zero)
      (mdifferentiableAt_example21FiberCoordField i p.2) (example21TimeField p),
    tangentSpaceProdEquiv_example21TimeField,
    show (fun t : ↥(⊤ : Opens ℝ) ↦ (0 : TangentSpace 𝓘(ℝ, ℝ) t)) = 0 from rfl,
    (negTimeMetric (⊤ : Opens ℝ)).leviCivitaConnection.isCovariantDerivativeOnUniv.zero,
    mvfderiv_const, map_zero]
  simp only [_root_.zero_apply, timeDeriv_def, mvfderiv_const, zero_div, mul_zero,
    zero_smul, add_zero, map_zero]; rfl

/-! ### 4. Curvature, Ricci Tensor, Scalar Curvature, and Covariant Ricci Derivative -/

private lemma mdiff_inv (k : Fin 3) {y : example21OpenFiber} (hy : y.1 k ≠ 0) :
    MDiffAt (fun z : example21OpenFiber ↦ (z.1 k)⁻¹) y := (mdiff_y k y).inv hy
private lemma mdiff_neg_y0 (y : example21OpenFiber) :
    MDiffAt (fun z : example21OpenFiber ↦ -z.1 0) y := (mdiff_y 0 y).neg
private lemma mdiff_ratio (y : example21OpenFiber) :
    MDiffAt (fun z : example21OpenFiber ↦ -(z.1 1 / z.1 0 ^ 2)) y :=
  ((mdiff_y 1 y).div ((mdiff_y 0 y).pow 2) (pow_ne_zero 2 y.2.1)).neg
private lemma ocp_coord_inv (j k : Fin 3) {y : example21OpenFiber} (hy : y.1 j ≠ 0) :
    ocp k (fun z : example21OpenFiber ↦ (z.1 j)⁻¹) y = if k = j then -(y.1 j ^ 2)⁻¹ else 0 := by
  rw [openCoordPartial_inv example21OpenFiber (mdiff_y j y) hy, openCoordPartial_coord]
  split_ifs <;> simp [div_eq_mul_inv]
private lemma ocp_neg_y0 (k : Fin 3) (y : example21OpenFiber) :
    ocp k (fun z : example21OpenFiber ↦ -z.1 0) y = if k = 0 then -1 else 0 := by
  rw [show (fun z : example21OpenFiber ↦ -z.1 0) = fun z ↦ (-1 : ℝ) * z.1 0 from
      funext fun _ ↦ by ring, openCoordPartial_const_mul, openCoordPartial_coord]
  fin_cases k <;> simp
private lemma ocp_ratio (k : Fin 3) (y : example21OpenFiber) :
    ocp k (fun z : example21OpenFiber ↦ -(z.1 1 / z.1 0 ^ 2)) y =
      if k = 0 then 2 * y.1 1 / y.1 0 ^ 3 else if k = 1 then -(y.1 0 ^ 2)⁻¹ else 0 := by
  have hy0 := y.2.1
  have hsq : MDiffAt (fun z : example21OpenFiber ↦ z.1 0 ^ 2) y := (mdiff_y 0 y).pow 2
  have hm1 : MDiffAt (fun z : example21OpenFiber ↦ -z.1 1) y := (mdiff_y 1 y).neg
  have hm2 : MDiffAt (fun z : example21OpenFiber ↦ (z.1 0 ^ 2)⁻¹) y := hsq.inv (pow_ne_zero 2 hy0)
  rw [show (fun z : example21OpenFiber ↦ -(z.1 1 / z.1 0 ^ 2)) = fun z ↦ (-z.1 1) * (z.1 0 ^ 2)⁻¹
      from funext fun _ ↦ by ring, openCoordPartial_mul example21OpenFiber hm1 hm2,
    show (fun z : example21OpenFiber ↦ -z.1 1) = fun z ↦ (-1 : ℝ) * z.1 1 from
      funext fun _ ↦ by ring, openCoordPartial_const_mul, openCoordPartial_coord,
    openCoordPartial_inv example21OpenFiber hsq (pow_ne_zero 2 hy0),
    show (fun z : example21OpenFiber ↦ z.1 0 ^ 2) = fun z ↦ z.1 0 * z.1 0 from
      funext fun z ↦ sq (z.1 0),
    openCoordPartial_mul example21OpenFiber (mdiff_y 0 y) (mdiff_y 0 y), openCoordPartial_coord]
  fin_cases k <;> simp; field_simp [hy0]; ring
private lemma ocp_inv_y0_mul_y1 (k : Fin 3) (y : example21OpenFiber) :
    ocp k (fun z : example21OpenFiber ↦ 1 / (z.1 0 * z.1 1)) y = if k = 0 then
      -1 / (y.1 0 ^ 2 * y.1 1) else if k = 1 then -1 / (y.1 0 * y.1 1 ^ 2) else 0 := by
  have hm : MDiffAt (fun z : example21OpenFiber ↦ z.1 0 * z.1 1) y :=
    (mdiff_y 0 y).mul (mdiff_y 1 y)
  rw [show (fun z : example21OpenFiber ↦ 1 / (z.1 0 * z.1 1)) = fun z ↦ (z.1 0 * z.1 1)⁻¹
      from funext fun _ ↦ one_div _,
    openCoordPartial_inv example21OpenFiber hm (mul_ne_zero y.2.1 y.2.2),
    openCoordPartial_mul example21OpenFiber (mdiff_y 0 y) (mdiff_y 1 y),
    openCoordPartial_coord, openCoordPartial_coord]
  fin_cases k <;> simp <;> field_simp [y.2.1, y.2.2]
private lemma leviCivita_fiber_smul_coord {s : example21OpenFiber → ℝ} {y : example21OpenFiber}
    (hs : MDiffAt s y) (a k : Fin 3) :
    covF (fun z ↦ s z • XF k z) y (XF a y) = ocp a s y • XF k y + s y • covF (XF k) y (XF a y) := by
  have happ := DFunLike.congr_fun ((CovariantDerivative.isCovariantDerivativeOnUniv covF).leibniz
    (mdifferentiableAt_example21FiberCoordField k y) hs trivial) (XF a y)
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] at happ
  rw [show (fun z ↦ s z • XF k z) = s • XF k from rfl, happ, add_comm]
  congr 2; exact (openCoordPartial_def example21OpenFiber a s y).symm
private lemma covF_zero (j i : Fin 3) (h : (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0)) :
    (fun z ↦ covF (XF j) z (XF i z)) = 0 := funext fun z ↦ by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [leviCivita_fiber_coord]
private lemma covF_01' (j i : Fin 3) (h : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) :
    (fun z ↦ covF (XF j) z (XF i z)) = fun z ↦ (z.1 0)⁻¹ • XF 1 z := funext fun z ↦ by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [leviCivita_fiber_coord]
private lemma covF_12' (j i : Fin 3) (h : (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)) :
    (fun z ↦ covF (XF j) z (XF i z)) = fun z ↦ (z.1 1)⁻¹ • XF 2 z := funext fun z ↦ by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [leviCivita_fiber_coord]
private lemma covF_11 : (fun z ↦ covF (XF 1) z (XF 1 z)) = fun z ↦ (-z.1 0) • XF 0 z :=
  funext fun z ↦ by simp [leviCivita_fiber_coord]
private lemma covF_22 :
    (fun z ↦ covF (XF 2) z (XF 2 z)) = fun z ↦ (-(z.1 1 / z.1 0 ^ 2)) • XF 1 z :=
  funext fun z ↦ by simp [leviCivita_fiber_coord]
private lemma curvature_fiber_apply (a b c : Fin 3) (y : example21OpenFiber) :
    CovariantDerivative.curvatureTensor covF y (XF a y) (XF b y) (XF c y) =
      covF (fun z ↦ covF (XF c) z (XF b z)) y (XF a y) -
        covF (fun z ↦ covF (XF c) z (XF a z)) y (XF b y) := by
  rw [CovariantDerivative.curvatureTensor_apply covF y (contMDiff_example21FiberCoordField a)
      (contMDiff_example21FiberCoordField b) (contMDiff_example21FiberCoordField c),
    curvatureOperator_apply, mlieBracket_fiber_coord, map_zero, sub_zero]
private lemma curvature_fiber_zero_one (c : Fin 3) (y : example21OpenFiber) :
    CovariantDerivative.curvatureTensor covF y (XF 0 y) (XF 1 y) (XF c y) = 0 := by
  have hy0 := y.2.1; have hy1 := y.2.2
  rw [curvature_fiber_apply]; fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [covF_01' 0 1 (by decide), covF_zero 0 0 (by decide),
      (CovariantDerivative.isCovariantDerivativeOnUniv covF).zero, _root_.zero_apply, sub_zero,
      leviCivita_fiber_smul_coord (mdiff_inv 0 hy0) 0 1, ocp_coord_inv 0 0 hy0,
      congrFun (covF_01' 1 0 (by decide)) y]
    simp only [Fin.isValue, ↓reduceIte, smul_smul]; rw [← add_smul,
      show -(y.1 0 ^ 2)⁻¹ + (y.1 0)⁻¹ * (y.1 0)⁻¹ = 0 by field_simp [hy0]; ring, zero_smul]
  · rw [covF_11, covF_01' 1 0 (by decide), leviCivita_fiber_smul_coord (mdiff_neg_y0 y) 0 0,
      leviCivita_fiber_smul_coord (mdiff_inv 0 hy0) 1 1, ocp_neg_y0, ocp_coord_inv 0 1 hy0,
      congrFun (covF_zero 0 0 (by decide)) y, congrFun covF_11 y]
    simp [smul_smul, inv_mul_cancel₀ hy0]
  · rw [covF_12' 2 1 (by decide), covF_zero 2 0 (by decide),
      (CovariantDerivative.isCovariantDerivativeOnUniv covF).zero, _root_.zero_apply, sub_zero,
      leviCivita_fiber_smul_coord (mdiff_inv 1 hy1) 0 2, ocp_coord_inv 1 0 hy1,
      congrFun (covF_zero 2 0 (by decide)) y]; simp
private lemma curvature_fiber_zero_two (c : Fin 3) (y : example21OpenFiber) :
    CovariantDerivative.curvatureTensor covF y (XF 0 y) (XF 2 y) (XF c y) =
      if c = 1 then (-(y.1 0 * y.1 1)⁻¹) • XF 2 y
      else if c = 2 then (y.1 1 / y.1 0 ^ 3) • XF 1 y else 0 := by
  have hy0 := y.2.1; have hy1 := y.2.2
  rw [curvature_fiber_apply]; fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [covF_zero 0 2 (by decide), covF_zero 0 0 (by decide),
      (CovariantDerivative.isCovariantDerivativeOnUniv covF).zero]; simp
  · rw [covF_12' 1 2 (by decide), covF_01' 1 0 (by decide), leviCivita_fiber_smul_coord
      (mdiff_inv 1 hy1) 0 2, leviCivita_fiber_smul_coord (mdiff_inv 0 hy0) 2 1,
      ocp_coord_inv 1 0 hy1, ocp_coord_inv 0 2 hy0, congrFun (covF_zero 2 0 (by decide)) y,
      congrFun (covF_12' 1 2 (by decide)) y]; simp [Fin.reduceEq, smul_smul, mul_comm (y.1 0)⁻¹]
  · rw [covF_22, covF_zero 2 0 (by decide), (CovariantDerivative.isCovariantDerivativeOnUniv
      covF).zero, _root_.zero_apply, sub_zero, leviCivita_fiber_smul_coord (mdiff_ratio y) 0 1,
      ocp_ratio, congrFun (covF_01' 1 0 (by decide)) y]
    simp only [Fin.isValue, ↓reduceIte, smul_smul, ← add_smul]; congr 1; field_simp [hy0]; ring
private lemma curvature_fiber_one_two (c : Fin 3) (y : example21OpenFiber) :
    CovariantDerivative.curvatureTensor covF y (XF 1 y) (XF 2 y) (XF c y) =
      if c = 0 then (-(y.1 0 * y.1 1)⁻¹) • XF 2 y
      else if c = 2 then (y.1 1 / y.1 0) • XF 0 y else 0 := by
  have hy0 := y.2.1; have hy1 := y.2.2
  rw [curvature_fiber_apply]; fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [covF_zero 0 2 (by decide), covF_01' 0 1 (by decide),
      (CovariantDerivative.isCovariantDerivativeOnUniv covF).zero, _root_.zero_apply, zero_sub,
      leviCivita_fiber_smul_coord (mdiff_inv 0 hy0) 2 1, ocp_coord_inv 0 2 hy0,
      congrFun (covF_12' 1 2 (by decide)) y]; simp [Fin.reduceEq, smul_smul, mul_comm (y.1 0)⁻¹]
  · rw [covF_12' 1 2 (by decide), covF_11, leviCivita_fiber_smul_coord (mdiff_inv 1 hy1) 1 2,
      leviCivita_fiber_smul_coord (mdiff_neg_y0 y) 2 0, ocp_coord_inv 1 1 hy1, ocp_neg_y0,
      congrFun (covF_12' 2 1 (by decide)) y, congrFun (covF_zero 0 2 (by decide)) y]
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, zero_smul, Pi.zero_apply, smul_zero,
      add_zero, sub_zero, one_ne_zero, smul_smul]; rw [← add_smul,
      show -(y.1 1 ^ 2)⁻¹ + (y.1 1)⁻¹ * (y.1 1)⁻¹ = 0 by field_simp [hy1]; ring, zero_smul]
  · rw [covF_22, covF_12' 2 1 (by decide), leviCivita_fiber_smul_coord (mdiff_ratio y) 1 1,
      leviCivita_fiber_smul_coord (mdiff_inv 1 hy1) 2 2, ocp_ratio, ocp_coord_inv 1 2 hy1,
      congrFun covF_11 y, congrFun covF_22 y]
    simp only [Fin.isValue, one_ne_zero, ↓reduceIte, neg_smul, smul_neg, Fin.reduceEq,
      zero_smul, zero_add, sub_neg_eq_add, smul_smul]
    rw [show -((-(y.1 1 / y.1 0 ^ 2) * y.1 0) • XF 0 y) = (y.1 1 / y.1 0) • XF 0 y by
        rw [neg_mul, neg_smul, neg_neg]; congr 1; field_simp [hy0],
      show (y.1 1)⁻¹ * (y.1 1 / y.1 0 ^ 2) = (y.1 0 ^ 2)⁻¹ by field_simp [hy0, hy1]]; abel

/-- The `(0, 4)` Riemann tensor component `Rm(∂_0, ∂_2, ∂_2, ∂_1) = y² / y¹`, carrying opposite sign
to `(2.5)` (`-y² / y¹`) under Lee's curvature sign convention. -/
theorem riemannTensor_example21Metric_coord_zero_two_two_one
    (p : ↥(⊤ : Opens ℝ) × example21OpenFiber) : example21Metric.riemannTensor
      example21Metric.leviCivitaConnection p (example21CoordField 0 p) (example21CoordField 2 p)
      (example21CoordField 2 p) (example21CoordField 1 p) = p.2.1 1 / p.2.1 0 := by
  have hv := curvatureTensor_grwWarpedMetric_vertical (⊤ : Opens ℝ) (fun _ ↦ 1) contMDiff_const
    (fun _ ↦ zero_lt_one) example21FiberMetric p (XF 0 p.2) (XF 2 p.2) (XF 2 p.2)
  have hpf (a : Fin 3) : (tangentSpaceProdEquiv p).symm (0, XF a p.2) = example21CoordField a p :=
    (tangentSpaceProdEquiv p).symm_apply_eq.mpr (tangentSpaceProdEquiv_example21CoordField a p).symm
  rw [show timeDeriv (⊤ : Opens ℝ) (fun _ ↦ (1 : ℝ)) p.1 = 0 by
      rw [timeDeriv_def, mvfderiv_const, _root_.zero_apply],
    zero_pow two_ne_zero, zero_smul, add_zero, hpf 0, hpf 2] at hv
  change tangentSpaceProdEquiv p (example21Metric.leviCivitaConnection.curvatureTensor p
    (example21CoordField 0 p) (example21CoordField 2 p) (example21CoordField 2 p)) = _ at hv
  have hcurv' : example21Metric.leviCivitaConnection.curvatureTensor p (example21CoordField 0 p)
      (example21CoordField 2 p) (example21CoordField 2 p) =
      (p.2.1 1 / p.2.1 0 ^ 3) • example21CoordField 1 p := by
    apply (tangentSpaceProdEquiv p).injective; rw [hv, curvature_fiber_zero_two 2 p.2]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, map_smul,
      tangentSpaceProdEquiv_example21CoordField, Prod.smul_mk, smul_zero]
  rw [example21Metric.riemannTensor_apply, hcurv', map_smul, smul_apply, smul_eq_mul,
    example21Metric_coord_one_one]; field_simp [p.2.2.1]

private def example21FiberCoordBasis (y : example21OpenFiber) :
    Module.Basis (Fin 3) ℝ (TangentSpace (𝓡 3) y) :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map (tangentSpaceCastModel (𝓡 3) y).symm.toLinearEquiv
private lemma example21FiberCoordBasis_apply (y : example21OpenFiber) (k : Fin 3) :
    example21FiberCoordBasis y k = XF k y := by
  simp [example21FiberCoordBasis, XF, example21FiberCoordField, EuclideanSpace.basisFun_apply]
private lemma example21FiberCoordBasis_repr (y : example21OpenFiber) (v : TangentSpace (𝓡 3) y)
    (k : Fin 3) : (example21FiberCoordBasis y).repr v k = (tangentSpaceCastModel (𝓡 3) y v) k := by
  simp [example21FiberCoordBasis]
private lemma castModel_curvature_zero (i j : Fin 3) (y : example21OpenFiber) :
    (tangentSpaceCastModel (𝓡 3) y (CovariantDerivative.curvatureTensor covF y
      (XF 0 y) (XF i y) (XF j y))) 0 = 0 := by
  fin_cases i <;> fin_cases j <;> simp [CovariantDerivative.curvatureTensor_self,
    curvature_fiber_zero_one, curvature_fiber_zero_two, castModel_XF]
private lemma castModel_curvature_one (i j : Fin 3) (y : example21OpenFiber) :
    (tangentSpaceCastModel (𝓡 3) y (CovariantDerivative.curvatureTensor covF y
      (XF 1 y) (XF i y) (XF j y))) 1 = 0 := by
  fin_cases i
  · rw [CovariantDerivative.curvatureTensor_antisymm covF]; simp [curvature_fiber_zero_one]
  · simp [CovariantDerivative.curvatureTensor_self]
  · fin_cases j <;> simp [curvature_fiber_one_two, castModel_XF]
private lemma castModel_curvature_two (i j : Fin 3) (y : example21OpenFiber) :
    (tangentSpaceCastModel (𝓡 3) y (CovariantDerivative.curvatureTensor covF y
      (XF 2 y) (XF i y) (XF j y))) 2 =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 / (y.1 0 * y.1 1) else 0 := by
  fin_cases i
  · rw [CovariantDerivative.curvatureTensor_antisymm covF]
    fin_cases j <;> simp [curvature_fiber_zero_two, castModel_XF, one_div]
  · rw [CovariantDerivative.curvatureTensor_antisymm covF]
    fin_cases j <;> simp [curvature_fiber_one_two, castModel_XF, one_div]
  · simp [CovariantDerivative.curvatureTensor_self]
private lemma ricci_fiber_coord (i j : Fin 3) (y : example21OpenFiber) :
    CovariantDerivative.ricciTensor covF y (XF i y) (XF j y) =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 / (y.1 0 * y.1 1) else 0 := by
  rw [CovariantDerivative.ricciTensor_eq_sum covF y (example21FiberCoordBasis y)]
  simp only [Fin.sum_univ_three, example21FiberCoordBasis_apply, example21FiberCoordBasis_repr]
  rw [castModel_curvature_zero, castModel_curvature_one, castModel_curvature_two, zero_add,
    zero_add]

/-- Coordinate Ricci tensor table on `example21Metric`: only `(0, 1)` and `(1, 0)` are nonzero,
equal to `1 / (y¹ y²)` (opposite sign to `(2.5)` `-1/(y¹ y²)` under Lee's sign convention). -/
@[grind =] theorem ricciTensor_example21Metric_coord (i j : Fin 3)
    (p : ↥(⊤ : Opens ℝ) × example21OpenFiber) : example21Metric.leviCivitaConnection.ricciTensor p
      (example21CoordField i p) (example21CoordField j p) =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 / (p.2.1 0 * p.2.1 1) else 0 := by
  rw [example21Metric, ricciTensor_grwWarpedMetric_const_one,
    tangentSpaceProdEquiv_example21CoordField, tangentSpaceProdEquiv_example21CoordField]
  exact ricci_fiber_coord i j p.2
/-- Nonzero Ricci entry `Ric(∂_0, ∂_1) = 1 / (y¹ y²)` (opposite sign to `(2.5)`). -/
theorem ricciTensor_example21Metric_coord_zero_one (p : ↥(⊤ : Opens ℝ) × example21OpenFiber) :
    example21Metric.leviCivitaConnection.ricciTensor p (example21CoordField 0 p)
      (example21CoordField 1 p) = 1 / (p.2.1 0 * p.2.1 1) := by
  rw [ricciTensor_example21Metric_coord]; simp
/-- Time-coordinate Ricci entries `Ric(∂_4, ·)` vanish. -/
@[grind =] theorem ricciTensor_example21Metric_time_left
    (p : ↥(⊤ : Opens ℝ) × example21OpenFiber) (v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p) :
    example21Metric.leviCivitaConnection.ricciTensor p (example21TimeField p) v = 0 := by
  rw [example21Metric, ricciTensor_grwWarpedMetric_const_one,
    tangentSpaceProdEquiv_example21TimeField, map_zero, LinearMap.zero_apply]
/-- Time-coordinate Ricci entries `Ric(·, ∂_4)` vanish. -/
@[grind =] theorem ricciTensor_example21Metric_time_right
    (p : ↥(⊤ : Opens ℝ) × example21OpenFiber) (u : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p) :
    example21Metric.leviCivitaConnection.ricciTensor p u (example21TimeField p) = 0 := by
  rw [example21Metric.isLeviCivitaConnection_leviCivitaConnection.ricciTensor_comm,
    ricciTensor_example21Metric_time_left]

/-- **Vanishing scalar curvature**: `example21Metric` is scalar-flat everywhere. -/
@[simp, grind =] theorem scalarCurvature_example21Metric_eq_zero
    (p : ↥(⊤ : Opens ℝ) × example21OpenFiber) :
    example21Metric.scalarCurvature example21Metric.leviCivitaConnection p = 0 := by
  rw [example21Metric, scalarCurvature_grwWarpedMetric_const_one]
  let bO : Module.Basis (Fin 3) ℝ (TangentSpace (𝓡 3) p.2) :=
    (example21FiberCoordBasis p.2).unitsSMul (fun k ↦ Units.mk0 (example21Scale k p.2)⁻¹
      (inv_ne_zero (example21Scale_ne_zero k p.2)))
  have hbO_eq (k : Fin 3) : bO k = openDiagonalFrame example21OpenFiber example21Scale k p.2 := by
    simp [bO, Module.Basis.unitsSMul_apply, Units.smul_def, example21FiberCoordBasis_apply, XF,
      example21FiberCoordField, openDiagonalFrame_def]
  rw [example21FiberMetric.toNondegenerateMetric.scalarCurvature_eq_sum_pseudoOrthonormal covF p.2
    bO (fun _ ↦ 1) (fun _ ↦ one_pow 2) (fun i j ↦ by
      rw [toNondegenerateMetric_apply, hbO_eq i, hbO_eq j, example21FiberMetric]
      exact openDiagonalRiemannianMetric_inner_openDiagonalFrame example21OpenFiber
        example21Scale contMDiff_example21Scale example21Scale_ne_zero p.2 i j)]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  simp only [hbO_eq, openDiagonalFrame_def, show (tangentSpaceCastModel (𝓡 3) p.2).symm
    ((example21Scale k p.2)⁻¹ • EuclideanSpace.single k 1) = (example21Scale k p.2)⁻¹ • XF k p.2
    by simp [XF, example21FiberCoordField], one_mul, map_smul, LinearMap.smul_apply, smul_eq_mul,
    ricci_fiber_coord]; fin_cases k <;> simp

private lemma derivRicciTensor_example21Metric_coord (i j k : Fin 3)
    (p : ↥(⊤ : Opens ℝ) × example21OpenFiber) :
    example21Metric.leviCivitaConnection.derivRicciTensor p
        (example21CoordField i p) (example21CoordField j p) (example21CoordField k p) =
      ocp k (fun y ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 / (y.1 0 * y.1 1) else 0) p.2 -
        example21Metric.leviCivitaConnection.ricciTensor p (example21Metric.leviCivitaConnection
          (example21CoordField i) p (example21CoordField k p)) (example21CoordField j p) -
        example21Metric.leviCivitaConnection.ricciTensor p (example21CoordField i p)
          (example21Metric.leviCivitaConnection (example21CoordField j) p
            (example21CoordField k p)) := by
  have hd : mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun q ↦ example21Metric.leviCivitaConnection.ricciTensor
      q (example21CoordField i q) (example21CoordField j q)) p (example21CoordField k p) =
      ocp k (fun y ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 / (y.1 0 * y.1 1) else 0) p.2 := by
    rw [show (fun q ↦ example21Metric.leviCivitaConnection.ricciTensor q (example21CoordField i q)
          (example21CoordField j q)) = (fun y : example21OpenFiber ↦ if (i = 0 ∧ j = 1) ∨
          (i = 1 ∧ j = 0) then 1 / (y.1 0 * y.1 1) else 0) ∘ Prod.snd from funext fun q ↦
          ricciTensor_example21Metric_coord i j q, TauCeti.mvfderiv_comp_snd_apply]
    unfold example21CoordField; rw [prodVectorField_snd, openCoordPartial_def]; rfl
  rw [example21Metric.leviCivitaConnection.derivRicciTensor_apply
    ((contMDiff_example21CoordField i p).mdifferentiableAt (by simp))
    ((contMDiff_example21CoordField j p).mdifferentiableAt (by simp)), hd]
/-- True value `(∇_{∂_0} Ric)(∂_0, ∂_1) = -2 / ((y¹)² y²)`, exposing the factor-2 error in
`(2.6)` (omitting `-Γ²₁₂ R₁₂`). -/
theorem derivRicciTensor_example21Metric_coord_zero_one_zero
    (p : ↥(⊤ : Opens ℝ) × example21OpenFiber) :
    example21Metric.leviCivitaConnection.derivRicciTensor p
        (example21CoordField 0 p) (example21CoordField 1 p) (example21CoordField 0 p) =
      -2 / (p.2.1 0 ^ 2 * p.2.1 1) := by
  rw [derivRicciTensor_example21Metric_coord, leviCivitaConnection_example21CoordField,
    leviCivitaConnection_example21CoordField]
  simp only [↓reduceIte, Fin.isValue, Fin.reduceEq, one_ne_zero, and_false, false_and, or_self,
    ocp_inv_y0_mul_y1, map_zero, LinearMap.zero_apply, map_smul, smul_eq_mul,
    ricciTensor_example21Metric_coord, and_self, or_false, sub_zero]
  field_simp [p.2.2.1, p.2.2.2]; ring
/-- Value `(∇_{∂_1} Ric)(∂_0, ∂_1) = -1 / (y¹ (y²)²)`. -/
theorem derivRicciTensor_example21Metric_coord_zero_one_one
    (p : ↥(⊤ : Opens ℝ) × example21OpenFiber) :
    example21Metric.leviCivitaConnection.derivRicciTensor p
        (example21CoordField 0 p) (example21CoordField 1 p) (example21CoordField 1 p) =
      -1 / (p.2.1 0 * p.2.1 1 ^ 2) := by
  rw [derivRicciTensor_example21Metric_coord, leviCivitaConnection_example21CoordField,
    leviCivitaConnection_example21CoordField]
  simp only [↓reduceIte, Fin.isValue, Fin.reduceEq, one_ne_zero, and_false, false_and, or_self,
    ocp_inv_y0_mul_y1, map_smul, LinearMap.smul_apply, smul_eq_mul,
    ricciTensor_example21Metric_coord, and_self, or_true, or_false, mul_zero, sub_zero]
/-- **Refutation of line 200** (`(∇_{∂_2} Ric)(∂_0, ∂_2) = 1 / (y¹)³ ≠ 0`). -/
theorem derivRicciTensor_example21Metric_coord_zero_two_two
    (p : ↥(⊤ : Opens ℝ) × example21OpenFiber) :
    example21Metric.leviCivitaConnection.derivRicciTensor p
        (example21CoordField 0 p) (example21CoordField 2 p) (example21CoordField 2 p) =
      1 / p.2.1 0 ^ 3 := by
  rw [derivRicciTensor_example21Metric_coord, leviCivitaConnection_example21CoordField,
    leviCivitaConnection_example21CoordField]
  simp only [Fin.isValue, Fin.reduceEq, and_false, false_and, or_self, ↓reduceIte,
    openCoordPartial_const, map_zero, LinearMap.zero_apply, map_smul, smul_eq_mul,
    ricciTensor_example21Metric_coord, and_self, or_false]; field_simp [p.2.2.1, p.2.2.2]; ring
/-- Nonvanishing of `(∇_{∂_2} Ric)(∂_0, ∂_2)` everywhere on the open domain. -/
theorem derivRicciTensor_example21Metric_coord_zero_two_two_ne_zero
    (p : ↥(⊤ : Opens ℝ) × example21OpenFiber) :
    example21Metric.leviCivitaConnection.derivRicciTensor p
        (example21CoordField 0 p) (example21CoordField 2 p) (example21CoordField 2 p) ≠ 0 := by
  rw [derivRicciTensor_example21Metric_coord_zero_two_two]
  exact div_ne_zero one_ne_zero (pow_ne_zero 3 p.2.2.1)

/-! ### 5. Paper (2.10) Asymmetry and Complete Impossibility Theorem -/

/-- The paper's candidate structure tensor `(2.10)` with `D(∂_0, ∂_1) = ((y¹)² (y²)²)⁻¹` and all
other coordinate entries zero. -/
def paper21StructureD (p : ↥(⊤ : Opens ℝ) × example21OpenFiber) :
    LinearMap.BilinForm ℝ (TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p) :=
  LinearMap.mk₂ ℝ (fun a b ↦ ((p.2.1 0) ^ 2 * (p.2.1 1) ^ 2)⁻¹ *
    ((tangentSpaceCastModel (𝓡 3) p.2 (tangentSpaceProdEquiv p a).2) 0 *
      (tangentSpaceCastModel (𝓡 3) p.2 (tangentSpaceProdEquiv p b).2) 1))
    (fun _ _ _ ↦ by simp only [map_add, Prod.snd_add, PiLp.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [map_smul, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [map_add, Prod.snd_add, PiLp.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [map_smul, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul]; ring)
/-- Propositional unfolding of `paper21StructureD`. -/
lemma paper21StructureD_def (p : ↥(⊤ : Opens ℝ) × example21OpenFiber) : paper21StructureD p =
    LinearMap.mk₂ ℝ (fun a b ↦ ((p.2.1 0) ^ 2 * (p.2.1 1) ^ 2)⁻¹ *
      ((tangentSpaceCastModel (𝓡 3) p.2 (tangentSpaceProdEquiv p a).2) 0 *
        (tangentSpaceCastModel (𝓡 3) p.2 (tangentSpaceProdEquiv p b).2) 1))
      (fun _ _ _ ↦ by simp only [map_add, Prod.snd_add, PiLp.add_apply]; ring)
      (fun _ _ _ ↦ by simp only [map_smul, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul]; ring)
      (fun _ _ _ ↦ by simp only [map_add, Prod.snd_add, PiLp.add_apply]; ring)
      (fun _ _ _ ↦ by simp only [map_smul, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul]; ring) :=
  by rfl
/-- Pointwise evaluation of `paper21StructureD`. -/
@[simp, grind =] lemma paper21StructureD_apply (p : ↥(⊤ : Opens ℝ) × example21OpenFiber)
    (a b : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p) : paper21StructureD p a b =
      ((p.2.1 0) ^ 2 * (p.2.1 1) ^ 2)⁻¹ * ((tangentSpaceCastModel (𝓡 3) p.2
        (tangentSpaceProdEquiv p a).2) 0 * (tangentSpaceCastModel (𝓡 3) p.2
          (tangentSpaceProdEquiv p b).2) 1) := by rfl

/-- Refutation of `(2.10)` satisfying `(1.8)`: `paper21StructureD` is asymmetric
(`D(∂_0, ∂_1) ≠ 0 = D(∂_1, ∂_0)`), so it is not a structure tensor for any `u`. -/
theorem paper21StructureD_not_isStructureTensor (u : (p : ↥(⊤ : Opens ℝ) × example21OpenFiber) →
      TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p →L[ℝ] ℝ) :
    ¬ IsStructureTensor example21Metric u paper21StructureD := by
  intro hD; have hsym := hD.comm example21BasePoint
    (example21CoordField 0 example21BasePoint) (example21CoordField 1 example21BasePoint)
  simp only [paper21StructureD_apply, tangentSpaceProdEquiv_example21CoordField,
    castModel_XF, show example21BasePoint.2.1 0 = 1 from rfl,
    show example21BasePoint.2.1 1 = 1 from rfl] at hsym; norm_num at hsym

/-- **Complete Case-2 impossibility theorem for `example21Metric` as a $P(GR_4)$ manifold**:
for **any** `(u, v, w, D)`, `example21Metric` is NOT pseudo generalized Ricci-recurrent, because
`Scal = 0` with `(1.7)` and `tr_g(D) = 0` forces `4 v = 0`, contradicting `v x ≠ 0`. -/
theorem example21_not_isPseudoGenRicciRecurrent
    (u v w : (p : ↥(⊤ : Opens ℝ) × example21OpenFiber) →
      TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p →L[ℝ] ℝ)
    (D : (p : ↥(⊤ : Opens ℝ) × example21OpenFiber) →
      LinearMap.BilinForm ℝ (TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p)) :
    ¬ IsPseudoGenRicciRecurrent example21Metric u v w D := by
  intro h; rw [isPseudoGenRicciRecurrent_iff] at h
  rcases h with ⟨_, hv_ne, _, hD, hRec⟩; rw [satisfiesRicciRecurrenceEq_iff] at hRec
  let p₀ := example21BasePoint; refine hv_ne p₀ (ContinuousLinearMap.ext fun i ↦ ?_)
  have htr := PseudoRiemannian.Conformal.mvfderiv_scalarCurvature_eq_metricTrace
    example21Metric.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible p₀ i
  rw [show example21Metric.scalarCurvature example21Metric.leviCivitaConnection = fun _ ↦ 0 from
    funext scalarCurvature_example21Metric_eq_zero, mvfderiv_const, _root_.zero_apply] at htr
  have hlin : LinearMap.mk₂ ℝ (fun a b ↦ example21Metric.leviCivitaConnection.derivRicciTensor p₀
      a b i) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ by simp) = u p₀ i • example21Metric.leviCivitaConnection.ricciTensor p₀ +
        v p₀ i • (example21Metric p₀).toBilinForm + w p₀ i • D p₀ := by
    ext a b; simpa only [LinearMap.mk₂_apply, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, ContinuousLinearMap.toBilinForm_apply] using hRec p₀ a b i
  open LinearMap.BilinForm in rw [hlin, metricTrace_add, metricTrace_add, metricTrace_smul,
    metricTrace_smul, metricTrace_smul, ← example21Metric.scalarCurvature_def
      example21Metric.leviCivitaConnection p₀, scalarCurvature_example21Metric_eq_zero p₀,
    metricTrace_self, TauCeti.finrank_tangentSpace, show Module.finrank ℝ (ℝ × E[3]) = 4 by
      rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin],
    hD.metricTrace_eq_zero p₀] at htr; norm_num at htr; exact htr
/-- **Complete Case-2 impossibility theorem for `example21Metric` as a $P(GR_4)$ spacetime**:
for **any** `(u, v, w, D)`, `¬ IsPseudoGenRicciRecurrentSpacetime example21Metric u v w D`. -/
theorem example21_not_isPseudoGenRicciRecurrentSpacetime
    (u v w : (p : ↥(⊤ : Opens ℝ) × example21OpenFiber) →
      TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p →L[ℝ] ℝ)
    (D : (p : ↥(⊤ : Opens ℝ) × example21OpenFiber) →
      LinearMap.BilinForm ℝ (TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p)) :
    ¬ IsPseudoGenRicciRecurrentSpacetime example21Metric u v w D := fun h ↦
  example21_not_isPseudoGenRicciRecurrent u v w D
    ((isPseudoGenRicciRecurrentSpacetime_iff _ _ _ _ _).mp h).2.2.2

/-! ### 6. Positive Non-Vacuity Witness on 4D Flat-Sliced de Sitter Spacetime -/

/-- **Non-vacuity positive $P(GR_4)$ spacetime witness**: 4-dimensional flat-sliced exponential de
Sitter spacetime `flatDeSitterMetric 3 1` satisfies `IsPseudoGenRicciRecurrentSpacetime` with unit
timelike velocity `1`-form `u = g(∂_t, ·)`, `v = -3 • u`, `w = u`, and `D = 0`. -/
theorem flatDeSitterMetric_isPseudoGenRicciRecurrentSpacetime :
    let g := flatDeSitterMetric 3 1
    let u := lowerVectorField g (grwUnitTimeField (JF := 𝓘(ℝ, E[3])) (⊤ : Opens ℝ) E[3])
    IsPseudoGenRicciRecurrentSpacetime g u ((-3 : ℝ) • u) u 0 := by
  intro g u; let warp : (⊤ : Opens ℝ) → ℝ := fun t ↦ Real.exp ((1 : ℝ) * t.1)
  have hw := contMDiff_exp_warping (⊤ : Opens ℝ) 1
  have hu : IsUnitTimelikeForm g u := by
    rw [isUnitTimelikeForm_iff]; intro p; rw [sharp_lowerVectorField]
    exact grwWarpedMetric_grwUnitTimeField_self (⊤ : Opens ℝ) warp hw (fun t ↦ Real.exp_pos _)
      ((riemannianMetricVectorSpace E[3]).ofLE le_top) p
  have heinst : g.IsEinsteinWith g.leviCivitaConnection 3 := by
    rw [ContMDiffNondegenerateMetric.isEinsteinWith_iff]
    exact ricciTensor_flatDeSitterMetric_three_one
  rw [isPseudoGenRicciRecurrentSpacetime_iff, isPseudoGenRicciRecurrent_iff]
  refine ⟨by rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin], ?_, hu,
    hu.ne_zero, fun p h ↦ smul_ne_zero (by norm_num : (-3 : ℝ) ≠ 0) (hu.ne_zero p) h, hu.ne_zero,
    by rw [isStructureTensor_iff]; exact ⟨fun _ _ _ ↦ rfl, fun _ ↦ by simp, fun _ _ ↦ rfl⟩, ?_⟩
  · rw [show g = flatDeSitterMetric 3 1 from rfl, flatDeSitterMetric_def]
    simpa only [finrank_euclideanSpace_fin] using isLorentzianMetric_grwWarpedMetric (⊤ : Opens ℝ)
      warp hw (fun t ↦ Real.exp_pos _) ((riemannianMetricVectorSpace E[3]).ofLE le_top)
  · rw [satisfiesRicciRecurrenceEq_iff]; intro p l k i
    have hd0 :=
      ContMDiffNondegenerateMetric.IsMetricCompatible.derivRicciTensor_eq_zero_of_isEinsteinWith
        g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible heinst p
    rw [hd0, _root_.zero_apply, _root_.zero_apply, _root_.zero_apply,
      ricciTensor_flatDeSitterMetric_three_one_apply]
    simp only [Pi.smul_apply, smul_apply, smul_eq_mul, Pi.zero_apply, LinearMap.zero_apply,
      mul_zero, add_zero]; ring
end Papers.arxiv_2407_07104
