module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rhoslyn Coles, Myfanwy E. Evans, "Can
   solvents tie knots? Helical folds of biopolymers in liquid environments", arXiv:2412.20181
   (v2), https://arxiv.org/abs/2412.20181. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Integral.MorphometricValuations3D
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.Geometry.Convex.Tomography.ConstantWidthApprox

/-!
# Morphometric Solvation Model and Simple-Tube Definitions (`arXiv:2412.20181v2`)

Core definitions and structural valuation API (under standard Lean axioms) for the morphometric
approach to solvation of open equilateral tubular solutes in `EuclideanSpace ℝ (Fin 3)`:

- The four rigid-motion-invariant morphometric valuations `morphometricV`, `morphometricA`,
  `morphometricC`, and `morphometricX` (`\mathrm{V}, \mathrm{A}, \mathrm{C}, \mathrm{X}` with
  `\mathrm{X} = 4\pi \chi`, `main.tex:72-79`), and the morphometric solvation free energy
  `solvationFreeEnergy` (`\eqref{eq:free_energy_solvation}`, `main.tex:74-76`).
- The explicit hard-sphere solvent thermodynamic coefficients `hardSpherePressure`,
  `hardSphereSurfaceTension`, `hardSphereKappa`, `hardSphereKappaBar` (`main.tex:321-326`) and
  the resulting `hardSphereSolvationFreeEnergy`.
- Open equilateral polygonal curves `IsOpenEquilateralCurve`, tubular solute and solvent-accessible
  bodies `tubularBody` / `solventAccessibleBody`, the simple-tube property `IsSimpleTube`
  (`\eqref{cond:simple_tube_property}`, `main.tex:278-281`), `IsPhysicalArrangement`
  (`main.tex:284-286`), `IsFullySolvated` (`main.tex:288-290`), and `scaleInvariantLength`
  (`main.tex:272`).

Note on ball convention: in `\eqref{cond:simple_tube_property}` and the tubular body
`\mathcal{B} = \bigcup_{i=1}^n \mathrm{B}_r(v_i)`, balls are formalized as closed balls
`Metric.closedBall (v i) r`, which ensures `\mathcal{B}` lies in the 3D convex ring
`IsConvexRing` so all four Hadwiger valuations are well-defined and rules out boundary-touching
self-contact loops whose Euler characteristic drops below `1`.
-/

public section

namespace Papers.arxiv_2412_20181

open MeasureTheory Metric Set
open scoped Pointwise

/-! ### Section 1: Morphometric Valuations and Solvation Free Energy -/

/-- Volume valuation `\mathrm{V}(B)` on subsets of `ℝ³` (`main.tex:72-76`). -/
noncomputable def morphometricV (B : Set (EuclideanSpace ℝ (Fin 3))) : ℝ :=
  volume.real B

/-- Definitional unfolding of `morphometricV`. -/
theorem morphometricV_def (B : Set (EuclideanSpace ℝ (Fin 3))) :
    morphometricV B = volume.real B := by rfl

/-- Surface-area valuation `\mathrm{A}(B)` on subsets of `ℝ³` (`main.tex:72-76`), realized via the
3D Crofton surface area `IntegralGeometry.croftonSurfaceArea3D`. -/
noncomputable def morphometricA (B : Set (EuclideanSpace ℝ (Fin 3))) : ℝ :=
  IntegralGeometry.croftonSurfaceArea3D B

/-- Definitional unfolding of `morphometricA`. -/
theorem morphometricA_def (B : Set (EuclideanSpace ℝ (Fin 3))) :
    morphometricA B = IntegralGeometry.croftonSurfaceArea3D B := by rfl

/-- Integrated mean-curvature valuation `\mathrm{C}(B)` on subsets of `ℝ³` (`main.tex:72-79`),
realized via `IntegralGeometry.croftonMeanCurvature3D`. -/
noncomputable def morphometricC (B : Set (EuclideanSpace ℝ (Fin 3))) : ℝ :=
  IntegralGeometry.croftonMeanCurvature3D B

/-- Definitional unfolding of `morphometricC`. -/
theorem morphometricC_def (B : Set (EuclideanSpace ℝ (Fin 3))) :
    morphometricC B = IntegralGeometry.croftonMeanCurvature3D B := by rfl

/-- Integrated Gaussian-curvature valuation `\mathrm{X}(B) = 4\pi \chi(B)` on subsets of `ℝ³`
(`main.tex:72-79`), realized via `IntegralGeometry.hadwigerEuler3D`. -/
noncomputable def morphometricX (B : Set (EuclideanSpace ℝ (Fin 3))) : ℝ :=
  4 * Real.pi * (IntegralGeometry.hadwigerEuler3D B : ℝ)

/-- Definitional unfolding of `morphometricX`. -/
theorem morphometricX_def (B : Set (EuclideanSpace ℝ (Fin 3))) :
    morphometricX B = 4 * Real.pi * (IntegralGeometry.hadwigerEuler3D B : ℝ) := by rfl

/-- Morphometric solvation free energy `\eqref{eq:free_energy_solvation}` (`main.tex:74-76`):
`\mathbf{F}_{\mathrm{sol}}(B) = p V(B) + \sigma A(B) + \kappa C(B) + \bar{\kappa} X(B)`. -/
noncomputable def solvationFreeEnergy (p σ κ κBar : ℝ)
    (B : Set (EuclideanSpace ℝ (Fin 3))) : ℝ :=
  p * morphometricV B + σ * morphometricA B + κ * morphometricC B + κBar * morphometricX B

/-- Definitional unfolding of `solvationFreeEnergy`. -/
theorem solvationFreeEnergy_def (p σ κ κBar : ℝ)
    (B : Set (EuclideanSpace ℝ (Fin 3))) :
    solvationFreeEnergy p σ κ κBar B =
      p * morphometricV B + σ * morphometricA B + κ * morphometricC B + κBar * morphometricX B := by
  rfl

/-- Exact volume of a closed ball of radius `r ≥ 0` in `ℝ³`. -/
theorem morphometricV_closedBall (x : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 ≤ r) :
    morphometricV (Metric.closedBall x r) = (4 * Real.pi / 3) * r ^ 3 :=
  ConvexBody.volume_real_closedBall_fin_three x hr

/-- Exact surface area of a closed ball of radius `r ≥ 0` in `ℝ³`. -/
theorem morphometricA_closedBall (x : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 ≤ r) :
    morphometricA (Metric.closedBall x r) = 4 * Real.pi * r ^ 2 :=
  IntegralGeometry.croftonSurfaceArea3D_closedBall x hr

/-- Exact integrated mean curvature of a closed ball of radius `r ≥ 0` in `ℝ³`. -/
theorem morphometricC_closedBall (x : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 ≤ r) :
    morphometricC (Metric.closedBall x r) = 4 * Real.pi * r :=
  IntegralGeometry.croftonMeanCurvature3D_closedBall x hr

/-- Exact integrated Gaussian curvature of a closed ball of radius `r ≥ 0` in `ℝ³`. -/
theorem morphometricX_closedBall (x : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 ≤ r) :
    morphometricX (Metric.closedBall x r) = 4 * Real.pi := by
  rw [morphometricX_def, IntegralGeometry.hadwigerEuler3D_closedBall x hr]
  simp

/-- Valuation additivity of `morphometricV` on `IsConvexRing`. -/
theorem morphometricV_union_add_inter {A B : Set (EuclideanSpace ℝ (Fin 3))}
    (hA : IsConvexRing A) (hB : IsConvexRing B) :
    morphometricV (A ∪ B) + morphometricV (A ∩ B) = morphometricV A + morphometricV B :=
  IntegralGeometry.volume_real_union_add_inter hA hB

/-- Valuation additivity of `morphometricA` on `IsConvexRing`. -/
theorem morphometricA_union_add_inter {A B : Set (EuclideanSpace ℝ (Fin 3))}
    (hA : IsConvexRing A) (hB : IsConvexRing B) :
    morphometricA (A ∪ B) + morphometricA (A ∩ B) = morphometricA A + morphometricA B :=
  IntegralGeometry.croftonSurfaceArea3D_union_add_inter hA hB

/-- Valuation additivity of `morphometricC` on `IsConvexRing`. -/
theorem morphometricC_union_add_inter {A B : Set (EuclideanSpace ℝ (Fin 3))}
    (hA : IsConvexRing A) (hB : IsConvexRing B) :
    morphometricC (A ∪ B) + morphometricC (A ∩ B) = morphometricC A + morphometricC B :=
  IntegralGeometry.croftonMeanCurvature3D_union_add_inter hA hB

/-- Valuation additivity of `morphometricX` on `IsConvexRing`. -/
theorem morphometricX_union_add_inter {A B : Set (EuclideanSpace ℝ (Fin 3))}
    (hA : IsConvexRing A) (hB : IsConvexRing B) :
    morphometricX (A ∪ B) + morphometricX (A ∩ B) = morphometricX A + morphometricX B := by
  simp only [morphometricX_def]
  have h : ((IntegralGeometry.hadwigerEuler3D (A ∪ B) : ℝ) +
      (IntegralGeometry.hadwigerEuler3D (A ∩ B) : ℝ)) =
      (IntegralGeometry.hadwigerEuler3D A : ℝ) + (IntegralGeometry.hadwigerEuler3D B : ℝ) := by
    exact_mod_cast IntegralGeometry.hadwigerEuler3D_union_add_inter hA hB
  linear_combination (4 * Real.pi) * h

/-- Rigid-motion invariance of `morphometricV` on `IsConvexRing`. -/
theorem morphometricV_image_affineIsometryEquiv {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hK : IsConvexRing K)
    (T : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    morphometricV (T '' K) = morphometricV K :=
  IntegralGeometry.volume_real_image_affineIsometryEquiv hK T

/-- Rigid-motion invariance of `morphometricA` on `IsConvexRing`. -/
theorem morphometricA_image_affineIsometryEquiv {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hK : IsConvexRing K)
    (T : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    morphometricA (T '' K) = morphometricA K :=
  IntegralGeometry.croftonSurfaceArea3D_image_affineIsometryEquiv hK T

/-- Rigid-motion invariance of `morphometricC` on `IsConvexRing`. -/
theorem morphometricC_image_affineIsometryEquiv {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hK : IsConvexRing K)
    (T : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    morphometricC (T '' K) = morphometricC K :=
  IntegralGeometry.croftonMeanCurvature3D_image_affineIsometryEquiv hK T

/-- Rigid-motion invariance of `morphometricX` on `IsConvexRing`. -/
theorem morphometricX_image_affineIsometryEquiv {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hK : IsConvexRing K)
    (T : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    morphometricX (T '' K) = morphometricX K := by
  simp only [morphometricX_def, IntegralGeometry.hadwigerEuler3D_image_affineIsometryEquiv hK T]

/-- Rigid-motion invariance of the morphometric solvation free energy on `IsConvexRing`. -/
theorem solvationFreeEnergy_image_affineIsometryEquiv (p σ κ κBar : ℝ)
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsConvexRing K)
    (T : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    solvationFreeEnergy p σ κ κBar (T '' K) = solvationFreeEnergy p σ κ κBar K := by
  simp only [solvationFreeEnergy_def, morphometricV_image_affineIsometryEquiv hK T,
    morphometricA_image_affineIsometryEquiv hK T, morphometricC_image_affineIsometryEquiv hK T,
    morphometricX_image_affineIsometryEquiv hK T]

/-- Simple-tube chain telescoping for `morphometricV`. -/
theorem morphometricV_chain_telescoping {n : ℕ} (hn : 1 ≤ n)
    (B : Fin n → Set (EuclideanSpace ℝ (Fin 3))) (hB : ∀ i : Fin n, IsConvexRing (B i))
    (htube : ∀ i j k : Fin n, i < k → k < j → B i ∩ B j ⊆ B k) :
    morphometricV (⋃ i : Fin n, B i) =
      ∑ i : Fin n, morphometricV (B i) -
        ∑ i : Fin (n - 1), morphometricV (B ⟨i.1, by omega⟩ ∩ B ⟨i.1 + 1, by omega⟩) :=
  IntegralGeometry.volume_real_chain_telescoping hn B hB htube

/-- Simple-tube chain telescoping for `morphometricA`. -/
theorem morphometricA_chain_telescoping {n : ℕ} (hn : 1 ≤ n)
    (B : Fin n → Set (EuclideanSpace ℝ (Fin 3))) (hB : ∀ i : Fin n, IsConvexRing (B i))
    (htube : ∀ i j k : Fin n, i < k → k < j → B i ∩ B j ⊆ B k) :
    morphometricA (⋃ i : Fin n, B i) =
      ∑ i : Fin n, morphometricA (B i) -
        ∑ i : Fin (n - 1), morphometricA (B ⟨i.1, by omega⟩ ∩ B ⟨i.1 + 1, by omega⟩) :=
  IntegralGeometry.croftonSurfaceArea3D_chain_telescoping hn B hB htube

/-- Simple-tube chain telescoping for `morphometricC`. -/
theorem morphometricC_chain_telescoping {n : ℕ} (hn : 1 ≤ n)
    (B : Fin n → Set (EuclideanSpace ℝ (Fin 3))) (hB : ∀ i : Fin n, IsConvexRing (B i))
    (htube : ∀ i j k : Fin n, i < k → k < j → B i ∩ B j ⊆ B k) :
    morphometricC (⋃ i : Fin n, B i) =
      ∑ i : Fin n, morphometricC (B i) -
        ∑ i : Fin (n - 1), morphometricC (B ⟨i.1, by omega⟩ ∩ B ⟨i.1 + 1, by omega⟩) :=
  IntegralGeometry.croftonMeanCurvature3D_chain_telescoping hn B hB htube

/-- Simple-tube chain telescoping for `morphometricX`. -/
theorem morphometricX_chain_telescoping {n : ℕ} (hn : 1 ≤ n)
    (B : Fin n → Set (EuclideanSpace ℝ (Fin 3))) (hB : ∀ i : Fin n, IsConvexRing (B i))
    (htube : ∀ i j k : Fin n, i < k → k < j → B i ∩ B j ⊆ B k) :
    morphometricX (⋃ i : Fin n, B i) =
      ∑ i : Fin n, morphometricX (B i) -
        ∑ i : Fin (n - 1), morphometricX (B ⟨i.1, by omega⟩ ∩ B ⟨i.1 + 1, by omega⟩) :=
  IntegralGeometry.valuation_chain_telescoping IsConvexRing IsConvexRing.union morphometricX
    morphometricX_union_add_inter hn B hB htube

/-! ### Section 2: Hard-Sphere Solvent Thermodynamic Coefficients -/

/-- Hard-sphere fluid pressure coefficient `\mathrm{p}(\eta, r_s)` (`main.tex:322`). -/
noncomputable def hardSpherePressure (η rₛ : ℝ) : ℝ :=
  (3 / (4 * Real.pi) * (1 / rₛ ^ 3)) * η * ((1 + η + η ^ 2 - η ^ 3) / (1 - η) ^ 3)

/-- Definitional unfolding of `hardSpherePressure`. -/
theorem hardSpherePressure_def (η rₛ : ℝ) :
    hardSpherePressure η rₛ =
      (3 / (4 * Real.pi) * (1 / rₛ ^ 3)) * η * ((1 + η + η ^ 2 - η ^ 3) / (1 - η) ^ 3) := by
  rfl

/-- Hard-sphere fluid planar surface tension `\sigma(\eta, r_s)` (`main.tex:323`). -/
noncomputable def hardSphereSurfaceTension (η rₛ : ℝ) : ℝ :=
  -(3 / (4 * Real.pi) * (1 / rₛ ^ 2)) * η *
    ((1 + 2 * η + 8 * η ^ 2 - 5 * η ^ 3) / (3 * (1 - η) ^ 3) + Real.log (1 - η) / (3 * η))

/-- Definitional unfolding of `hardSphereSurfaceTension`. -/
theorem hardSphereSurfaceTension_def (η rₛ : ℝ) :
    hardSphereSurfaceTension η rₛ =
      -(3 / (4 * Real.pi) * (1 / rₛ ^ 2)) * η *
        ((1 + 2 * η + 8 * η ^ 2 - 5 * η ^ 3) / (3 * (1 - η) ^ 3) +
          Real.log (1 - η) / (3 * η)) := by
  rfl

/-- Hard-sphere mean-curvature coupling coefficient `\kappa(\eta, r_s)` (`main.tex:324`). -/
noncomputable def hardSphereKappa (η rₛ : ℝ) : ℝ :=
  (3 / (4 * Real.pi) * (1 / rₛ)) * η *
    ((4 - 10 * η + 20 * η ^ 2 - 8 * η ^ 3) / (3 * (1 - η) ^ 3) +
      4 * Real.log (1 - η) / (3 * η))

/-- Definitional unfolding of `hardSphereKappa`. -/
theorem hardSphereKappa_def (η rₛ : ℝ) :
    hardSphereKappa η rₛ =
      (3 / (4 * Real.pi) * (1 / rₛ)) * η *
        ((4 - 10 * η + 20 * η ^ 2 - 8 * η ^ 3) / (3 * (1 - η) ^ 3) +
          4 * Real.log (1 - η) / (3 * η)) := by
  rfl

/-- Hard-sphere Gaussian-curvature coupling coefficient `\bar{\kappa}(\eta)` (`main.tex:325`). -/
noncomputable def hardSphereKappaBar (η : ℝ) : ℝ :=
  (3 / (4 * Real.pi)) * η *
    ((-4 + 11 * η - 13 * η ^ 2 + 4 * η ^ 3) / (3 * (1 - η) ^ 3) -
      4 * Real.log (1 - η) / (3 * η))

/-- Definitional unfolding of `hardSphereKappaBar`. -/
theorem hardSphereKappaBar_def (η : ℝ) :
    hardSphereKappaBar η =
      (3 / (4 * Real.pi)) * η *
        ((-4 + 11 * η - 13 * η ^ 2 + 4 * η ^ 3) / (3 * (1 - η) ^ 3) -
          4 * Real.log (1 - η) / (3 * η)) := by
  rfl

/-- Simplified form of `hardSphereSurfaceTension` when `η ≠ 0`. -/
theorem hardSphereSurfaceTension_eq_simplified {η : ℝ} (hη : η ≠ 0) (rₛ : ℝ) :
    hardSphereSurfaceTension η rₛ =
      -(1 / (4 * Real.pi * rₛ ^ 2)) *
        (η * (1 + 2 * η + 8 * η ^ 2 - 5 * η ^ 3) / (1 - η) ^ 3 + Real.log (1 - η)) := by
  rw [hardSphereSurfaceTension_def]
  field_simp [hη]

/-- Simplified form of `hardSphereKappa` when `η ≠ 0`. -/
theorem hardSphereKappa_eq_simplified {η : ℝ} (hη : η ≠ 0) (rₛ : ℝ) :
    hardSphereKappa η rₛ =
      (1 / (4 * Real.pi * rₛ)) *
        (η * (4 - 10 * η + 20 * η ^ 2 - 8 * η ^ 3) / (1 - η) ^ 3 + 4 * Real.log (1 - η)) := by
  rw [hardSphereKappa_def]
  field_simp [hη]

/-- Simplified form of `hardSphereKappaBar` when `η ≠ 0`. -/
theorem hardSphereKappaBar_eq_simplified {η : ℝ} (hη : η ≠ 0) :
    hardSphereKappaBar η =
      (1 / (4 * Real.pi)) *
        (η * (-4 + 11 * η - 13 * η ^ 2 + 4 * η ^ 3) / (1 - η) ^ 3 - 4 * Real.log (1 - η)) := by
  rw [hardSphereKappaBar_def]
  field_simp [hη]

/-- Solvation free energy evaluated with the hard-sphere fluid coefficients
(`main.tex:147, 317`). -/
noncomputable def hardSphereSolvationFreeEnergy (η rₛ : ℝ)
    (B : Set (EuclideanSpace ℝ (Fin 3))) : ℝ :=
  solvationFreeEnergy (hardSpherePressure η rₛ) (hardSphereSurfaceTension η rₛ)
    (hardSphereKappa η rₛ) (hardSphereKappaBar η) B

/-- Definitional unfolding of `hardSphereSolvationFreeEnergy`. -/
theorem hardSphereSolvationFreeEnergy_def (η rₛ : ℝ)
    (B : Set (EuclideanSpace ℝ (Fin 3))) :
    hardSphereSolvationFreeEnergy η rₛ B =
      solvationFreeEnergy (hardSpherePressure η rₛ) (hardSphereSurfaceTension η rₛ)
        (hardSphereKappa η rₛ) (hardSphereKappaBar η) B := by
  rfl

/-! ### Section 3: Open Equilateral Curves, Tubular Bodies, and Simple-Tube Property -/

/-- An open equilateral polygonal curve `{v_1, ..., v_n}` in `ℝ³` with edge length `e ≥ 0`
(`main.tex:271-273`, `suppliementary_material.tex:48, 59`). -/
def IsOpenEquilateralCurve {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin 3)) (e : ℝ) : Prop :=
  0 ≤ e ∧ ∀ i : Fin (n - 1), dist (v ⟨i.1, by omega⟩) (v ⟨i.1 + 1, by omega⟩) = e

/-- Definitional unfolding of `IsOpenEquilateralCurve`. -/
theorem isOpenEquilateralCurve_def {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin 3)) (e : ℝ) :
    IsOpenEquilateralCurve v e ↔
      0 ≤ e ∧ ∀ i : Fin (n - 1), dist (v ⟨i.1, by omega⟩) (v ⟨i.1 + 1, by omega⟩) = e :=
  Iff.rfl

/-- Edge length of an open equilateral curve is nonnegative. -/
theorem IsOpenEquilateralCurve.edge_nonneg {n : ℕ} {v : Fin n → EuclideanSpace ℝ (Fin 3)}
    {e : ℝ} (h : IsOpenEquilateralCurve v e) : 0 ≤ e := h.1

/-- Adjacent vertices of an open equilateral curve lie at Euclidean distance `e`. -/
theorem IsOpenEquilateralCurve.dist_succ {n : ℕ} {v : Fin n → EuclideanSpace ℝ (Fin 3)}
    {e : ℝ} (h : IsOpenEquilateralCurve v e) (i : Fin (n - 1)) :
    dist (v ⟨i.1, by omega⟩) (v ⟨i.1 + 1, by omega⟩) = e := h.2 i

/-- Tubular body `\bigcup_{i=1}^n \overline{B}_r(v_i)` around a polygonal curve
(`main.tex:268-270`, `suppliementary_material.tex:49, 62-65`). -/
noncomputable def tubularBody {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  ⋃ i : Fin n, Metric.closedBall (v i) r

/-- Definitional unfolding of `tubularBody`. -/
theorem tubularBody_def {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    tubularBody v r = ⋃ i : Fin n, Metric.closedBall (v i) r := by rfl

@[simp, grind =]
theorem mem_tubularBody {n : ℕ} {v : Fin n → EuclideanSpace ℝ (Fin 3)} {r : ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ tubularBody v r ↔ ∃ i : Fin n, x ∈ Metric.closedBall (v i) r := by
  simp [tubularBody_def]

/-- Every tubular body is a finite union of closed balls and thus lies in the 3D convex ring. -/
theorem isConvexRing_tubularBody {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    IsConvexRing (tubularBody v r) := by
  have heq : tubularBody v r = ⋃ i ∈ (Finset.univ : Finset (Fin n)), Metric.closedBall (v i) r := by
    ext x; simp [tubularBody_def]
  rw [heq]
  exact isConvexRing_biUnion Finset.univ (fun i ↦ Metric.closedBall (v i) r) fun i _ ↦
    isConvexRing_closedBall (v i) r

/-- Rigid motions map `tubularBody v r` to `tubularBody (T ∘ v) r`. -/
theorem tubularBody_image_affineIsometryEquiv {n : ℕ}
    (v : Fin n → EuclideanSpace ℝ (Fin 3)) (r : ℝ)
    (T : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    T '' tubularBody v r = tubularBody (T ∘ v) r := by
  rw [tubularBody_def, tubularBody_def, Set.image_iUnion]
  refine Set.iUnion_congr fun i ↦ ?_
  simpa [Function.comp_apply] using T.toIsometryEquiv.image_closedBall (v i) r

/-- Solvent-accessible body `\mathcal{B} = \bigcup_{i=1}^n \overline{B}_{r_t + r_s}(v_i)`
(`main.tex:268-271`, `suppliementary_material.tex:49`). -/
noncomputable def solventAccessibleBody {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin 3)) (rₜ rₛ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  tubularBody v (rₜ + rₛ)

/-- Definitional unfolding of `solventAccessibleBody`. -/
theorem solventAccessibleBody_def {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin 3)) (rₜ rₛ : ℝ) :
    solventAccessibleBody v rₜ rₛ = tubularBody v (rₜ + rₛ) := by rfl

/-- Simple-tube property `\eqref{cond:simple_tube_property}` (`main.tex:278-281`): for all
`i < k < j`, `\overline{B}_r(v_i) \cap \overline{B}_r(v_j) \subseteq \overline{B}_r(v_k)`. -/
def IsSimpleTube {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin 3)) (r : ℝ) : Prop :=
  ∀ i k j : Fin n, i < k → k < j →
    Metric.closedBall (v i) r ∩ Metric.closedBall (v j) r ⊆ Metric.closedBall (v k) r

/-- Definitional unfolding of `IsSimpleTube`. -/
theorem isSimpleTube_def {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    IsSimpleTube v r ↔
      ∀ i k j : Fin n, i < k → k < j →
        Metric.closedBall (v i) r ∩ Metric.closedBall (v j) r ⊆ Metric.closedBall (v k) r :=
  Iff.rfl

/-- Rigid-motion invariance of the simple-tube property. -/
theorem isSimpleTube_comp_affineIsometryEquiv {n : ℕ}
    (v : Fin n → EuclideanSpace ℝ (Fin 3)) (r : ℝ)
    (T : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    IsSimpleTube (T ∘ v) r ↔ IsSimpleTube v r := by
  simp only [isSimpleTube_def, Set.subset_def, Set.mem_inter_iff, Metric.mem_closedBall,
    Function.comp_apply]
  constructor
  · intro h i k j hik hkj x ⟨hxi, hxj⟩
    have hT := h i k j hik hkj (T x)
      ⟨by simpa [T.dist_map] using hxi, by simpa [T.dist_map] using hxj⟩
    simpa [T.dist_map] using hT
  · intro h i k j hik hkj y ⟨hyi, hyj⟩
    have h1 : dist (T.symm y) (v i) ≤ r := by
      rw [← T.dist_map, T.apply_symm_apply]; exact hyi
    have h2 : dist (T.symm y) (v j) ≤ r := by
      rw [← T.dist_map, T.apply_symm_apply]; exact hyj
    have hk := h i k j hik hkj (T.symm y) ⟨h1, h2⟩
    rw [← T.dist_map, T.apply_symm_apply] at hk
    exact hk

/-- Physical (re)arrangement of the solute: satisfies the simple-tube property for the tube radius
`rₜ` (`main.tex:284-286`). -/
def IsPhysicalArrangement {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin 3)) (rₜ : ℝ) : Prop :=
  IsSimpleTube v rₜ

/-- Definitional unfolding of `IsPhysicalArrangement`. -/
theorem isPhysicalArrangement_def {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin 3)) (rₜ : ℝ) :
    IsPhysicalArrangement v rₜ ↔ IsSimpleTube v rₜ := Iff.rfl

/-- Fully solvated configuration: satisfies the simple-tube property for the expanded radius
`rₜ + rₛ` (`main.tex:288-290`, `suppliementary_material.tex:51`). -/
def IsFullySolvated {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin 3)) (rₜ rₛ : ℝ) : Prop :=
  IsSimpleTube v (rₜ + rₛ)

/-- Definitional unfolding of `IsFullySolvated`. -/
theorem isFullySolvated_def {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin 3)) (rₜ rₛ : ℝ) :
    IsFullySolvated v rₜ rₛ ↔ IsSimpleTube v (rₜ + rₛ) := Iff.rfl

/-- Scale-invariant polygonal length `\ell = (n - 1) e / r_t` (`main.tex:272`). -/
noncomputable def scaleInvariantLength (n : ℕ) (e rₜ : ℝ) : ℝ :=
  ((n - 1 : ℕ) : ℝ) * e / rₜ

/-- Definitional unfolding of `scaleInvariantLength`. -/
theorem scaleInvariantLength_def (n : ℕ) (e rₜ : ℝ) :
    scaleInvariantLength n e rₜ = ((n - 1 : ℕ) : ℝ) * e / rₜ := by rfl

end Papers.arxiv_2412_20181
