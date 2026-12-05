module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victoria Bencheva, Velichka Milousheva,
   "Fundamental Theorems for Timelike Surfaces in the Minkowski 4-Space", arXiv:2403.06721,
   https://arxiv.org/abs/2403.06721, DOI: https://doi.org/10.7546/CRABS.2024.02.01. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_06721.MinkowskiFrame

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Deriv


/-!
# Timelike Surfaces in Isotropic Parameters, Geometric Frame, and Integrability Conditions

Local geometry of smooth timelike surfaces in four-dimensional Minkowski space $\mathbb{R}^4_1$
parametrized by isotropic coordinates $(u, v) \in \mathcal{D} \subset \mathbb{R}^2$:

1. Isotropic timelike parametrizations `IsIsotropicTimelikeParam`, unit lightlike tangent vector
   fields `isotropicUnitX`, `isotropicUnitY`, and adapted pseudo-orthonormal geometric frames
   `IsAdaptedGeomFrame`.
2. Smooth scalar invariant functions `(ν, λ₁, λ₂, μ₁, μ₂, γ₁, γ₂, β₁, β₂)` and complete
   derivative formulas `du_isotropicUnitX`, `dv_isotropicUnitX`, `du_isotropicUnitY`,
   `dv_isotropicUnitY`, `du_normal1`, `dv_normal1`, `du_normal2`, `dv_normal2`.
3. Generator matrices `genMatA`, `genMatB` for the moving-frame PDE system `W_u = A W`,
   `W_v = B W`, equivalence `isMatrixPDECompatible_genMat_iff` with the six
   Gauss--Codazzi--Ricci integrability equations `IntegrabilityConds6`, and necessity
   `integrabilityConds6_of_geomFrame` for every timelike surface in $\mathbb{R}^4_1$.

## Main declarations

- `Papers.arxiv_2403_06721.IsIsotropicTimelikeParam`,
  `Papers.arxiv_2403_06721.isotropicUnitX`, `Papers.arxiv_2403_06721.isotropicUnitY`,
  `Papers.arxiv_2403_06721.IsAdaptedGeomFrame`,
  `Papers.arxiv_2403_06721.meanCurvVec`.
- `Papers.arxiv_2403_06721.invNu`, `Papers.arxiv_2403_06721.invLambda1`,
  `Papers.arxiv_2403_06721.invMu1`, `Papers.arxiv_2403_06721.invLambda2`,
  `Papers.arxiv_2403_06721.invMu2`, `Papers.arxiv_2403_06721.invGamma1`,
  `Papers.arxiv_2403_06721.invGamma2`, `Papers.arxiv_2403_06721.invBeta1`,
  `Papers.arxiv_2403_06721.invBeta2`.
- `Papers.arxiv_2403_06721.du_isotropicUnitX`, `Papers.arxiv_2403_06721.dv_isotropicUnitX`,
  `Papers.arxiv_2403_06721.du_isotropicUnitY`, `Papers.arxiv_2403_06721.dv_isotropicUnitY`,
  `Papers.arxiv_2403_06721.du_normal1`, `Papers.arxiv_2403_06721.dv_normal1`,
  `Papers.arxiv_2403_06721.du_normal2`, `Papers.arxiv_2403_06721.dv_normal2`.
- `Papers.arxiv_2403_06721.genMatA`, `Papers.arxiv_2403_06721.genMatB`,
  `Papers.arxiv_2403_06721.isGeomFrameGenerator_genMatA`,
  `Papers.arxiv_2403_06721.isGeomFrameGenerator_genMatB`,
  `Papers.arxiv_2403_06721.IntegrabilityConds6`,
  `Papers.arxiv_2403_06721.isMatrixPDECompatible_genMat_iff`,
  `Papers.arxiv_2403_06721.integrabilityConds6_of_geomFrame`.

## Source correspondence

- `main.tex` (`arXiv:2403.06721`): Section 2 and Section 3 (`\label{E:Eq-3}`,
  `\label{E:integrCondIsotr1_2}`--`\label{E:integrCondIsotr6_2}`).

## Formalization Notes

None in this module.
-/

@[expose] public section

open scoped BigOperators Topology
open Filter Metric Set

namespace Papers.arxiv_2403_06721

/-! ### 1. Isotropic Timelike Parametrizations and Adapted Geometric Frames -/

section IsotropicParam

/-- A smooth map `z : ℝ × ℝ → ℝ⁴₁` on `D` is an isotropic timelike surface parametrization with
positive conformal factor `f : ℝ × ℝ → ℝ` if `f > 0`, `⟨z_u, z_u⟩ = ⟨z_v, z_v⟩ = 0`, and
`⟨z_u, z_v⟩ = -f²` on `D`. -/
def IsIsotropicTimelikeParam (D : Set (ℝ × ℝ)) (z : ℝ × ℝ → R41) (f : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) z D ∧
  ContDiffOn ℝ (⊤ : ℕ∞) f D ∧
  (∀ p ∈ D, 0 < f p) ∧
  (∀ p ∈ D, minkowskiInner (du z p) (du z p) = 0) ∧
  (∀ p ∈ D, minkowskiInner (du z p) (dv z p) = -(f p ^ 2)) ∧
  (∀ p ∈ D, minkowskiInner (dv z p) (dv z p) = 0)

theorem isIsotropicTimelikeParam_def (D : Set (ℝ × ℝ)) (z : ℝ × ℝ → R41)
    (f : ℝ × ℝ → ℝ) :
    IsIsotropicTimelikeParam D z f =
      (ContDiffOn ℝ (⊤ : ℕ∞) z D ∧
        ContDiffOn ℝ (⊤ : ℕ∞) f D ∧
        (∀ p ∈ D, 0 < f p) ∧
        (∀ p ∈ D, minkowskiInner (du z p) (du z p) = 0) ∧
        (∀ p ∈ D, minkowskiInner (du z p) (dv z p) = -(f p ^ 2)) ∧
        (∀ p ∈ D, minkowskiInner (dv z p) (dv z p) = 0)) :=
  rfl

/-- Normalized null tangent vector field `x = f⁻¹ • z_u`. -/
noncomputable def isotropicUnitX (z : ℝ × ℝ → R41) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : R41 :=
  (f p)⁻¹ • du z p

/-- Normalized null tangent vector field `y = f⁻¹ • z_v`. -/
noncomputable def isotropicUnitY (z : ℝ × ℝ → R41) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : R41 :=
  (f p)⁻¹ • dv z p

theorem isotropicUnitX_def (z : ℝ × ℝ → R41) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    isotropicUnitX z f p = (f p)⁻¹ • du z p := rfl

theorem isotropicUnitY_def (z : ℝ × ℝ → R41) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    isotropicUnitY z f p = (f p)⁻¹ • dv z p := rfl

lemma du_eq_smul_isotropicUnitX {z : ℝ × ℝ → R41} {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : f p ≠ 0) : du z p = f p • isotropicUnitX z f p := by
  rw [isotropicUnitX_def, smul_smul, mul_inv_cancel₀ hf, one_smul]

lemma dv_eq_smul_isotropicUnitY {z : ℝ × ℝ → R41} {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : f p ≠ 0) : dv z p = f p • isotropicUnitY z f p := by
  rw [isotropicUnitY_def, smul_smul, mul_inv_cancel₀ hf, one_smul]

private lemma contDiffOn_du {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : Set (ℝ × ℝ)} (hD : IsOpen D) {g : ℝ × ℝ → F} (hg : ContDiffOn ℝ (⊤ : ℕ∞) g D) :
    ContDiffOn ℝ (⊤ : ℕ∞) (du g) D :=
  (hg.fderiv_of_isOpen hD (by simp)).clm_apply contDiffOn_const

private lemma contDiffOn_dv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : Set (ℝ × ℝ)} (hD : IsOpen D) {g : ℝ × ℝ → F} (hg : ContDiffOn ℝ (⊤ : ℕ∞) g D) :
    ContDiffOn ℝ (⊤ : ℕ∞) (dv g) D :=
  (hg.fderiv_of_isOpen hD (by simp)).clm_apply contDiffOn_const

lemma contDiffOn_isotropicUnitX {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {z : ℝ × ℝ → R41} {f : ℝ × ℝ → ℝ} (hz : ContDiffOn ℝ (⊤ : ℕ∞) z D)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f D) (hf0 : ∀ p ∈ D, f p ≠ 0) :
    ContDiffOn ℝ (⊤ : ℕ∞) (isotropicUnitX z f) D :=
  (hf.inv hf0).smul (contDiffOn_du hD hz)

lemma contDiffOn_isotropicUnitY {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {z : ℝ × ℝ → R41} {f : ℝ × ℝ → ℝ} (hz : ContDiffOn ℝ (⊤ : ℕ∞) z D)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f D) (hf0 : ∀ p ∈ D, f p ≠ 0) :
    ContDiffOn ℝ (⊤ : ℕ∞) (isotropicUnitY z f) D :=
  (hf.inv hf0).smul (contDiffOn_dv hD hz)

/-- Mean curvature vector `H = -f⁻² • z_uv = -σ(x, y)` of an isotropic timelike surface. -/
noncomputable def meanCurvVec (z : ℝ × ℝ → R41) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : R41 :=
  -(f p ^ 2)⁻¹ • du (dv z) p

theorem meanCurvVec_def (z : ℝ × ℝ → R41) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    meanCurvVec z f p = -(f p ^ 2)⁻¹ • du (dv z) p := rfl

/-- Smooth normal vector fields `(n₁, n₂)` form an adapted geometric frame along an isotropic
timelike surface `(z, f)` on `D` if `(x, y, n₁, n₂)` is a Minkowski geometric frame at every point
and `n₂` is orthogonal to `z_uv = -f² H`. -/
def IsAdaptedGeomFrame (D : Set (ℝ × ℝ)) (z : ℝ × ℝ → R41) (f : ℝ × ℝ → ℝ)
    (n₁ n₂ : ℝ × ℝ → R41) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) n₁ D ∧
  ContDiffOn ℝ (⊤ : ℕ∞) n₂ D ∧
  (∀ p ∈ D, IsMinkowskiGeomFrame (isotropicUnitX z f p) (isotropicUnitY z f p) (n₁ p) (n₂ p)) ∧
  (∀ p ∈ D, minkowskiInner (du (dv z) p) (n₂ p) = 0)

theorem isAdaptedGeomFrame_def (D : Set (ℝ × ℝ)) (z : ℝ × ℝ → R41) (f : ℝ × ℝ → ℝ)
    (n₁ n₂ : ℝ × ℝ → R41) :
    IsAdaptedGeomFrame D z f n₁ n₂ =
      (ContDiffOn ℝ (⊤ : ℕ∞) n₁ D ∧
        ContDiffOn ℝ (⊤ : ℕ∞) n₂ D ∧
        (∀ p ∈ D,
          IsMinkowskiGeomFrame (isotropicUnitX z f p) (isotropicUnitY z f p) (n₁ p) (n₂ p)) ∧
        (∀ p ∈ D, minkowskiInner (du (dv z) p) (n₂ p) = 0)) :=
  rfl

lemma minkowskiInner_du_dv_unitX {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {z : ℝ × ℝ → R41} {f : ℝ × ℝ → ℝ} (hiso : IsIsotropicTimelikeParam D z f)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    minkowskiInner (du (dv z) p) (isotropicUnitX z f p) = 0 := by
  rcases hiso with ⟨hz, _, hf_pos, hxx, _, _⟩
  have hfne : f p ≠ 0 := ne_of_gt (hf_pos p hp)
  have hdu_diff : DifferentiableOn ℝ (du z) D := (contDiffOn_du hD hz).differentiableOn (by simp)
  have hzero_on : ∀ q ∈ D, minkowskiInner (du z q) (du z q) = 0 := hxx
  have hd_zero : dv (fun q ↦ minkowskiInner (du z q) (du z q)) p = 0 := by
    have hfun : (fun q ↦ minkowskiInner (du z q) (du z q)) =ᶠ[𝓝 p] fun _ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (hD.mem_nhds hp) fun q hq ↦ hzero_on q hq
    rw [dv_congr_of_eventuallyEq hfun, dv_const]
  have hdu_at : DifferentiableAt ℝ (du z) p := hdu_diff.differentiableAt (hD.mem_nhds hp)
  have hderiv : dv (fun q ↦ minkowskiInner (du z q) (du z q)) p =
      minkowskiInner (dv (du z) p) (du z p) + minkowskiInner (du z p) (dv (du z) p) :=
    dv_minkowskiInner hdu_at hdu_at
  have hsch := du_dv_eq_dv_du hD hz le_top hp
  rw [hd_zero, minkowskiInner_comm (du z p) (dv (du z) p), ← two_mul, ← hsch] at hderiv
  have hzw : minkowskiInner (du (dv z) p) (du z p) = 0 := by linarith
  rw [isotropicUnitX_def, minkowskiInner_smul_right, hzw, mul_zero]

lemma minkowskiInner_du_dv_unitY {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {z : ℝ × ℝ → R41} {f : ℝ × ℝ → ℝ} (hiso : IsIsotropicTimelikeParam D z f)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    minkowskiInner (du (dv z) p) (isotropicUnitY z f p) = 0 := by
  rcases hiso with ⟨hz, _, _, _, _, hyy⟩
  have hdv_diff : DifferentiableOn ℝ (dv z) D := (contDiffOn_dv hD hz).differentiableOn (by simp)
  have hd_zero : du (fun q ↦ minkowskiInner (dv z q) (dv z q)) p = 0 := by
    have hfun : (fun q ↦ minkowskiInner (dv z q) (dv z q)) =ᶠ[𝓝 p] fun _ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (hD.mem_nhds hp) fun q hq ↦ hyy q hq
    rw [du_congr_of_eventuallyEq hfun, du_const]
  have hdv_at : DifferentiableAt ℝ (dv z) p := hdv_diff.differentiableAt (hD.mem_nhds hp)
  have hderiv : du (fun q ↦ minkowskiInner (dv z q) (dv z q)) p =
      minkowskiInner (du (dv z) p) (dv z p) + minkowskiInner (dv z p) (du (dv z) p) :=
    du_minkowskiInner hdv_at hdv_at
  rw [hd_zero, minkowskiInner_comm (dv z p) (du (dv z) p), ← two_mul] at hderiv
  have hzw : minkowskiInner (du (dv z) p) (dv z p) = 0 := by linarith
  rw [isotropicUnitY_def, minkowskiInner_smul_right, hzw, mul_zero]

lemma minkowskiInner_du_du_unitX {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {z : ℝ × ℝ → R41} {f : ℝ × ℝ → ℝ} (hiso : IsIsotropicTimelikeParam D z f)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    minkowskiInner (du (du z) p) (isotropicUnitX z f p) = 0 := by
  rcases hiso with ⟨hz, _, _, hxx, _, _⟩
  have hdu_diff : DifferentiableOn ℝ (du z) D := (contDiffOn_du hD hz).differentiableOn (by simp)
  have hd_zero : du (fun q ↦ minkowskiInner (du z q) (du z q)) p = 0 := by
    have hfun : (fun q ↦ minkowskiInner (du z q) (du z q)) =ᶠ[𝓝 p] fun _ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (hD.mem_nhds hp) fun q hq ↦ hxx q hq
    rw [du_congr_of_eventuallyEq hfun, du_const]
  have hdu_at : DifferentiableAt ℝ (du z) p := hdu_diff.differentiableAt (hD.mem_nhds hp)
  have hderiv := du_minkowskiInner hdu_at hdu_at
  rw [hd_zero, minkowskiInner_comm (du z p) (du (du z) p), ← two_mul] at hderiv
  have hzw : minkowskiInner (du (du z) p) (du z p) = 0 := by linarith
  rw [isotropicUnitX_def, minkowskiInner_smul_right, hzw, mul_zero]

lemma minkowskiInner_du_du_unitY {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {z : ℝ × ℝ → R41} {f : ℝ × ℝ → ℝ} (hiso : IsIsotropicTimelikeParam D z f)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    minkowskiInner (du (du z) p) (isotropicUnitY z f p) = -2 * du f p := by
  have hiso' := hiso
  rcases hiso with ⟨hz, hf, hf_pos, _, hxy, _⟩
  have hfne : f p ≠ 0 := ne_of_gt (hf_pos p hp)
  have hdu_diff : DifferentiableOn ℝ (du z) D := (contDiffOn_du hD hz).differentiableOn (by simp)
  have hdv_diff : DifferentiableOn ℝ (dv z) D := (contDiffOn_dv hD hz).differentiableOn (by simp)
  have hdu_at : DifferentiableAt ℝ (du z) p := hdu_diff.differentiableAt (hD.mem_nhds hp)
  have hdv_at : DifferentiableAt ℝ (dv z) p := hdv_diff.differentiableAt (hD.mem_nhds hp)
  have hf_at : DifferentiableAt ℝ f p := (hf.differentiableOn (by simp)).differentiableAt
    (hD.mem_nhds hp)
  have h_lhs : du (fun q ↦ minkowskiInner (du z q) (dv z q)) p =
      minkowskiInner (du (du z) p) (dv z p) := by
    rw [du_minkowskiInner hdu_at hdv_at, minkowskiInner_comm (du z p) (du (dv z) p)]
    have h0 : minkowskiInner (du (dv z) p) (du z p) = 0 := by
      have hx := minkowskiInner_du_dv_unitX hD hiso' hp
      rw [isotropicUnitX_def, minkowskiInner_smul_right] at hx
      exact (mul_eq_zero.mp hx).resolve_left (inv_ne_zero hfne)
    rw [h0, add_zero]
  have h_rhs : du (fun q ↦ minkowskiInner (du z q) (dv z q)) p = -2 * f p * du f p := by
    have hfun : (fun q ↦ minkowskiInner (du z q) (dv z q)) =ᶠ[𝓝 p] fun q ↦ -(f q ^ 2) :=
      Filter.eventuallyEq_of_mem (hD.mem_nhds hp) fun q hq ↦ hxy q hq
    rw [du_congr_of_eventuallyEq hfun, du_neg, du_pow hf_at 2]
    ring
  have hzw : minkowskiInner (du (du z) p) (dv z p) = -2 * f p * du f p := h_lhs.symm.trans h_rhs
  rw [isotropicUnitY_def, minkowskiInner_smul_right, hzw]
  field_simp [hfne]

lemma minkowskiInner_dv_dv_unitY {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {z : ℝ × ℝ → R41} {f : ℝ × ℝ → ℝ} (hiso : IsIsotropicTimelikeParam D z f)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    minkowskiInner (dv (dv z) p) (isotropicUnitY z f p) = 0 := by
  rcases hiso with ⟨hz, _, _, _, _, hyy⟩
  have hdv_diff : DifferentiableOn ℝ (dv z) D := (contDiffOn_dv hD hz).differentiableOn (by simp)
  have hd_zero : dv (fun q ↦ minkowskiInner (dv z q) (dv z q)) p = 0 := by
    have hfun : (fun q ↦ minkowskiInner (dv z q) (dv z q)) =ᶠ[𝓝 p] fun _ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (hD.mem_nhds hp) fun q hq ↦ hyy q hq
    rw [dv_congr_of_eventuallyEq hfun, dv_const]
  have hdv_at : DifferentiableAt ℝ (dv z) p := hdv_diff.differentiableAt (hD.mem_nhds hp)
  have hderiv := dv_minkowskiInner hdv_at hdv_at
  rw [hd_zero, minkowskiInner_comm (dv z p) (dv (dv z) p), ← two_mul] at hderiv
  have hzw : minkowskiInner (dv (dv z) p) (dv z p) = 0 := by linarith
  rw [isotropicUnitY_def, minkowskiInner_smul_right, hzw, mul_zero]

lemma minkowskiInner_dv_dv_unitX {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {z : ℝ × ℝ → R41} {f : ℝ × ℝ → ℝ} (hiso : IsIsotropicTimelikeParam D z f)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    minkowskiInner (dv (dv z) p) (isotropicUnitX z f p) = -2 * dv f p := by
  have hiso' := hiso
  rcases hiso with ⟨hz, hf, hf_pos, _, hxy, _⟩
  have hfne : f p ≠ 0 := ne_of_gt (hf_pos p hp)
  have hdu_diff : DifferentiableOn ℝ (du z) D := (contDiffOn_du hD hz).differentiableOn (by simp)
  have hdv_diff : DifferentiableOn ℝ (dv z) D := (contDiffOn_dv hD hz).differentiableOn (by simp)
  have hdu_at : DifferentiableAt ℝ (du z) p := hdu_diff.differentiableAt (hD.mem_nhds hp)
  have hdv_at : DifferentiableAt ℝ (dv z) p := hdv_diff.differentiableAt (hD.mem_nhds hp)
  have hf_at : DifferentiableAt ℝ f p := (hf.differentiableOn (by simp)).differentiableAt
    (hD.mem_nhds hp)
  have h_lhs : dv (fun q ↦ minkowskiInner (du z q) (dv z q)) p =
      minkowskiInner (du z p) (dv (dv z) p) := by
    rw [dv_minkowskiInner hdu_at hdv_at, ← du_dv_eq_dv_du hD hz le_top hp]
    have h0 : minkowskiInner (du (dv z) p) (dv z p) = 0 := by
      have hy := minkowskiInner_du_dv_unitY hD hiso' hp
      rw [isotropicUnitY_def, minkowskiInner_smul_right] at hy
      exact (mul_eq_zero.mp hy).resolve_left (inv_ne_zero hfne)
    rw [h0, zero_add]
  have h_rhs : dv (fun q ↦ minkowskiInner (du z q) (dv z q)) p = -2 * f p * dv f p := by
    have hfun : (fun q ↦ minkowskiInner (du z q) (dv z q)) =ᶠ[𝓝 p] fun q ↦ -(f q ^ 2) :=
      Filter.eventuallyEq_of_mem (hD.mem_nhds hp) fun q hq ↦ hxy q hq
    rw [dv_congr_of_eventuallyEq hfun, dv_neg, dv_pow hf_at 2]
    ring
  have hzw : minkowskiInner (du z p) (dv (dv z) p) = -2 * f p * dv f p := h_lhs.symm.trans h_rhs
  rw [isotropicUnitX_def, minkowskiInner_smul_right, minkowskiInner_comm, hzw]
  field_simp [hfne]

end IsotropicParam

/-! ### 2. Invariant Functions and Derivative Formulas -/

section DerivativeFormulas

/-- Normal mean curvature scalar function `ν = -f⁻² ⟨z_uv, n₁⟩`. -/
noncomputable def invNu (z : ℝ × ℝ → R41) (f : ℝ × ℝ → ℝ) (n₁ : ℝ × ℝ → R41)
    (p : ℝ × ℝ) : ℝ :=
  -(f p ^ 2)⁻¹ * minkowskiInner (du (dv z) p) (n₁ p)

/-- Second fundamental form coefficient `λ₁ = f⁻¹ ⟨x_u, n₁⟩`. -/
noncomputable def invLambda1 (z : ℝ × ℝ → R41) (f : ℝ × ℝ → ℝ) (n₁ : ℝ × ℝ → R41)
    (p : ℝ × ℝ) : ℝ :=
  (f p)⁻¹ * minkowskiInner (du (isotropicUnitX z f) p) (n₁ p)

/-- Second fundamental form coefficient `μ₁ = f⁻¹ ⟨x_u, n₂⟩`. -/
noncomputable def invMu1 (z : ℝ × ℝ → R41) (f : ℝ × ℝ → ℝ) (n₂ : ℝ × ℝ → R41)
    (p : ℝ × ℝ) : ℝ :=
  (f p)⁻¹ * minkowskiInner (du (isotropicUnitX z f) p) (n₂ p)

/-- Second fundamental form coefficient `λ₂ = f⁻¹ ⟨y_v, n₁⟩`. -/
noncomputable def invLambda2 (z : ℝ × ℝ → R41) (f : ℝ × ℝ → ℝ) (n₁ : ℝ × ℝ → R41)
    (p : ℝ × ℝ) : ℝ :=
  (f p)⁻¹ * minkowskiInner (dv (isotropicUnitY z f) p) (n₁ p)

/-- Second fundamental form coefficient `μ₂ = f⁻¹ ⟨y_v, n₂⟩`. -/
noncomputable def invMu2 (z : ℝ × ℝ → R41) (f : ℝ × ℝ → ℝ) (n₂ : ℝ × ℝ → R41)
    (p : ℝ × ℝ) : ℝ :=
  (f p)⁻¹ * minkowskiInner (dv (isotropicUnitY z f) p) (n₂ p)

/-- Tangent connection coefficient `γ₁ = f_u / f²`. -/
noncomputable def invGamma1 (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  du f p / f p ^ 2

/-- Tangent connection coefficient `γ₂ = f_v / f²`. -/
noncomputable def invGamma2 (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  dv f p / f p ^ 2

/-- Normal connection coefficient `β₁ = f⁻¹ ⟨(n₁)_u, n₂⟩`. -/
noncomputable def invBeta1 (f : ℝ × ℝ → ℝ) (n₁ n₂ : ℝ × ℝ → R41) (p : ℝ × ℝ) : ℝ :=
  (f p)⁻¹ * minkowskiInner (du n₁ p) (n₂ p)

/-- Normal connection coefficient `β₂ = f⁻¹ ⟨(n₁)_v, n₂⟩`. -/
noncomputable def invBeta2 (f : ℝ × ℝ → ℝ) (n₁ n₂ : ℝ × ℝ → R41) (p : ℝ × ℝ) : ℝ :=
  (f p)⁻¹ * minkowskiInner (dv n₁ p) (n₂ p)

theorem invNu_def (z : ℝ × ℝ → R41) (f : ℝ × ℝ → ℝ) (n₁ : ℝ × ℝ → R41) (p : ℝ × ℝ) :
    invNu z f n₁ p = -(f p ^ 2)⁻¹ * minkowskiInner (du (dv z) p) (n₁ p) := rfl

theorem invLambda1_def (z : ℝ × ℝ → R41) (f : ℝ × ℝ → ℝ) (n₁ : ℝ × ℝ → R41) (p : ℝ × ℝ) :
    invLambda1 z f n₁ p = (f p)⁻¹ * minkowskiInner (du (isotropicUnitX z f) p) (n₁ p) := rfl

theorem invMu1_def (z : ℝ × ℝ → R41) (f : ℝ × ℝ → ℝ) (n₂ : ℝ × ℝ → R41) (p : ℝ × ℝ) :
    invMu1 z f n₂ p = (f p)⁻¹ * minkowskiInner (du (isotropicUnitX z f) p) (n₂ p) := rfl

theorem invLambda2_def (z : ℝ × ℝ → R41) (f : ℝ × ℝ → ℝ) (n₁ : ℝ × ℝ → R41) (p : ℝ × ℝ) :
    invLambda2 z f n₁ p = (f p)⁻¹ * minkowskiInner (dv (isotropicUnitY z f) p) (n₁ p) := rfl

theorem invMu2_def (z : ℝ × ℝ → R41) (f : ℝ × ℝ → ℝ) (n₂ : ℝ × ℝ → R41) (p : ℝ × ℝ) :
    invMu2 z f n₂ p = (f p)⁻¹ * minkowskiInner (dv (isotropicUnitY z f) p) (n₂ p) := rfl

theorem invGamma1_def (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : invGamma1 f p = du f p / f p ^ 2 := rfl

theorem invGamma2_def (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : invGamma2 f p = dv f p / f p ^ 2 := rfl

theorem invBeta1_def (f : ℝ × ℝ → ℝ) (n₁ n₂ : ℝ × ℝ → R41) (p : ℝ × ℝ) :
    invBeta1 f n₁ n₂ p = (f p)⁻¹ * minkowskiInner (du n₁ p) (n₂ p) := rfl

theorem invBeta2_def (f : ℝ × ℝ → ℝ) (n₁ n₂ : ℝ × ℝ → R41) (p : ℝ × ℝ) :
    invBeta2 f n₁ n₂ p = (f p)⁻¹ * minkowskiInner (dv n₁ p) (n₂ p) := rfl

private lemma contDiffOn_minkowskiInner {D : Set (ℝ × ℝ)} {u v : ℝ × ℝ → R41}
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u D) (hv : ContDiffOn ℝ (⊤ : ℕ∞) v D) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p ↦ minkowskiInner (u p) (v p)) D := by
  simp only [minkowskiInner_apply]
  exact (((((contDiffOn_pi.mp hu 0).mul (contDiffOn_pi.mp hv 0)).add
    ((contDiffOn_pi.mp hu 1).mul (contDiffOn_pi.mp hv 1))).add
    ((contDiffOn_pi.mp hu 2).mul (contDiffOn_pi.mp hv 2))).sub
    ((contDiffOn_pi.mp hu 3).mul (contDiffOn_pi.mp hv 3)))

lemma contDiffOn_invariants {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {z : ℝ × ℝ → R41} {f : ℝ × ℝ → ℝ} {n₁ n₂ : ℝ × ℝ → R41}
    (hiso : IsIsotropicTimelikeParam D z f) (hfr : IsAdaptedGeomFrame D z f n₁ n₂) :
    ContDiffOn ℝ (⊤ : ℕ∞) (invNu z f n₁) D ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (invLambda1 z f n₁) D ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (invMu1 z f n₂) D ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (invLambda2 z f n₁) D ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (invMu2 z f n₂) D ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (invGamma1 f) D ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (invGamma2 f) D ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (invBeta1 f n₁ n₂) D ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (invBeta2 f n₁ n₂) D := by
  rcases hiso with ⟨hz, hf, hf_pos, _, _, _⟩
  rcases hfr with ⟨hn₁, hn₂, _, _⟩
  have hfne : ∀ p ∈ D, f p ≠ 0 := fun p hp ↦ ne_of_gt (hf_pos p hp)
  have hf2ne : ∀ p ∈ D, f p ^ 2 ≠ 0 := fun p hp ↦ pow_ne_zero 2 (hfne p hp)
  have hx : ContDiffOn ℝ (⊤ : ℕ∞) (isotropicUnitX z f) D :=
    contDiffOn_isotropicUnitX hD hz hf hfne
  have hy : ContDiffOn ℝ (⊤ : ℕ∞) (isotropicUnitY z f) D :=
    contDiffOn_isotropicUnitY hD hz hf hfne
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((hf.pow 2).inv hf2ne).neg.mul
      (contDiffOn_minkowskiInner (contDiffOn_du hD (contDiffOn_dv hD hz)) hn₁)
  · exact (hf.inv hfne).mul (contDiffOn_minkowskiInner (contDiffOn_du hD hx) hn₁)
  · exact (hf.inv hfne).mul (contDiffOn_minkowskiInner (contDiffOn_du hD hx) hn₂)
  · exact (hf.inv hfne).mul (contDiffOn_minkowskiInner (contDiffOn_dv hD hy) hn₁)
  · exact (hf.inv hfne).mul (contDiffOn_minkowskiInner (contDiffOn_dv hD hy) hn₂)
  · exact (contDiffOn_du hD hf).div (hf.pow 2) hf2ne
  · exact (contDiffOn_dv hD hf).div (hf.pow 2) hf2ne
  · exact (hf.inv hfne).mul (contDiffOn_minkowskiInner (contDiffOn_du hD hn₁) hn₂)
  · exact (hf.inv hfne).mul (contDiffOn_minkowskiInner (contDiffOn_dv hD hn₁) hn₂)

/-- The mean curvature vector field equals `ν • n₁` along an adapted geometric frame. -/
theorem meanCurvVec_eq {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {z : ℝ × ℝ → R41} {f : ℝ × ℝ → ℝ} {n₁ n₂ : ℝ × ℝ → R41}
    (hiso : IsIsotropicTimelikeParam D z f) (hfr : IsAdaptedGeomFrame D z f n₁ n₂)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    meanCurvVec z f p = invNu z f n₁ p • n₁ p := by
  have hx := minkowskiInner_du_dv_unitX hD hiso hp
  have hy := minkowskiInner_du_dv_unitY hD hiso hp
  have hn2 := hfr.2.2.2 p hp
  have hexp := eq_geomFrame_expansion (hfr.2.2.1 p hp) (du (dv z) p)
  rw [hx, hy, hn2] at hexp
  simp only [neg_zero, zero_smul, zero_add, add_zero] at hexp
  rw [meanCurvVec_def, invNu]
  conv_lhs => rw [hexp]
  rw [smul_smul]

/-- Derivative formula for `x_u = f (γ₁ x + λ₁ n₁ + μ₁ n₂)`. -/
theorem du_isotropicUnitX {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {z : ℝ × ℝ → R41} {f : ℝ × ℝ → ℝ} {n₁ n₂ : ℝ × ℝ → R41}
    (hiso : IsIsotropicTimelikeParam D z f) (hfr : IsAdaptedGeomFrame D z f n₁ n₂)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    du (isotropicUnitX z f) p = f p • (invGamma1 f p • isotropicUnitX z f p +
      invLambda1 z f n₁ p • n₁ p + invMu1 z f n₂ p • n₂ p) := by
  have hiso' := hiso
  rcases hiso with ⟨hz, hf, hf_pos, _, _, _⟩
  have hfne : f p ≠ 0 := ne_of_gt (hf_pos p hp)
  have hfrp := hfr.2.2.1 p hp
  have hxx := hfrp.1
  have hxy := hfrp.2.1
  have hf_at : DifferentiableAt ℝ f p := (hf.differentiableOn (by simp)).differentiableAt
    (hD.mem_nhds hp)
  have hduz_at : DifferentiableAt ℝ (du z) p :=
    ((contDiffOn_du hD hz).differentiableOn (by simp)).differentiableAt (hD.mem_nhds hp)
  have hdux_eq : du (isotropicUnitX z f) p =
      du (fun q ↦ (f q)⁻¹) p • du z p + (f p)⁻¹ • du (du z) p :=
    du_smul (hf_at.inv hfne) hduz_at
  rw [du_inv hf_at hfne, du_eq_smul_isotropicUnitX (z := z) hfne, smul_smul] at hdux_eq
  have h_in_x : minkowskiInner (du (isotropicUnitX z f) p) (isotropicUnitX z f p) = 0 := by
    rw [hdux_eq, minkowskiInner_add_left, minkowskiInner_smul_left, minkowskiInner_smul_left,
      hxx, minkowskiInner_du_du_unitX hD hiso' hp]
    ring
  have h_in_y : minkowskiInner (du (isotropicUnitX z f) p) (isotropicUnitY z f p) =
      -(du f p / f p) := by
    rw [hdux_eq, minkowskiInner_add_left, minkowskiInner_smul_left, minkowskiInner_smul_left,
      hxy, minkowskiInner_du_du_unitY hD hiso' hp]
    field_simp [hfne]
    ring
  have hexp := eq_geomFrame_expansion hfrp (du (isotropicUnitX z f) p)
  rw [h_in_x, h_in_y] at hexp
  have hl1 : minkowskiInner (du (isotropicUnitX z f) p) (n₁ p) = f p * invLambda1 z f n₁ p := by
    rw [invLambda1]
    field_simp [hfne]
  have hm1 : minkowskiInner (du (isotropicUnitX z f) p) (n₂ p) = f p * invMu1 z f n₂ p := by
    rw [invMu1]
    field_simp [hfne]
  have hg1 : -(-(du f p / f p)) = f p * invGamma1 f p := by
    rw [invGamma1]
    field_simp [hfne]
  rw [hl1, hm1, hg1] at hexp
  simp only [neg_zero, zero_smul, add_zero] at hexp
  conv_lhs => rw [hexp]
  simp only [smul_add, smul_smul]

/-- Derivative formula for `x_v = f (-γ₂ x - ν n₁)`. -/
theorem dv_isotropicUnitX {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {z : ℝ × ℝ → R41} {f : ℝ × ℝ → ℝ} {n₁ n₂ : ℝ × ℝ → R41}
    (hiso : IsIsotropicTimelikeParam D z f) (hfr : IsAdaptedGeomFrame D z f n₁ n₂)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    dv (isotropicUnitX z f) p =
      f p • (-invGamma2 f p • isotropicUnitX z f p - invNu z f n₁ p • n₁ p) := by
  have hiso' := hiso
  rcases hiso with ⟨hz, hf, hf_pos, _, _, _⟩
  have hfne : f p ≠ 0 := ne_of_gt (hf_pos p hp)
  have hf_at : DifferentiableAt ℝ f p := (hf.differentiableOn (by simp)).differentiableAt
    (hD.mem_nhds hp)
  have hduz_at : DifferentiableAt ℝ (du z) p :=
    ((contDiffOn_du hD hz).differentiableOn (by simp)).differentiableAt (hD.mem_nhds hp)
  have hdvx_eq : dv (isotropicUnitX z f) p =
      dv (fun q ↦ (f q)⁻¹) p • du z p + (f p)⁻¹ • dv (du z) p :=
    dv_smul (hf_at.inv hfne) hduz_at
  rw [dv_inv hf_at hfne, du_eq_smul_isotropicUnitX (z := z) hfne, smul_smul,
    ← du_dv_eq_dv_du hD hz le_top hp] at hdvx_eq
  have h_zuv : du (dv z) p = -(f p ^ 2) • meanCurvVec z f p := by
    rw [meanCurvVec_def, smul_smul]
    have h2 : f p ^ 2 ≠ 0 := pow_ne_zero 2 hfne
    field_simp [h2]
    simp
  rw [h_zuv, meanCurvVec_eq hD hiso' hfr hp, smul_smul, smul_smul] at hdvx_eq
  rw [hdvx_eq, invGamma2]
  have c1 : -dv f p / f p ^ 2 * f p = f p * -(dv f p / f p ^ 2) := by
    field_simp [hfne]
  have c2 : (f p)⁻¹ * -f p ^ 2 * invNu z f n₁ p = f p * -invNu z f n₁ p := by
    field_simp [hfne]
  rw [c1, c2, ← smul_smul, ← smul_smul, ← smul_add]
  congr 1
  simp [neg_smul, sub_eq_add_neg]

/-- Derivative formula for `y_u = f (-γ₁ y - ν n₁)`. -/
theorem du_isotropicUnitY {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {z : ℝ × ℝ → R41} {f : ℝ × ℝ → ℝ} {n₁ n₂ : ℝ × ℝ → R41}
    (hiso : IsIsotropicTimelikeParam D z f) (hfr : IsAdaptedGeomFrame D z f n₁ n₂)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    du (isotropicUnitY z f) p =
      f p • (-invGamma1 f p • isotropicUnitY z f p - invNu z f n₁ p • n₁ p) := by
  have hiso' := hiso
  rcases hiso with ⟨hz, hf, hf_pos, _, _, _⟩
  have hfne : f p ≠ 0 := ne_of_gt (hf_pos p hp)
  have hf_at : DifferentiableAt ℝ f p := (hf.differentiableOn (by simp)).differentiableAt
    (hD.mem_nhds hp)
  have hdvz_at : DifferentiableAt ℝ (dv z) p :=
    ((contDiffOn_dv hD hz).differentiableOn (by simp)).differentiableAt (hD.mem_nhds hp)
  have hduy_eq : du (isotropicUnitY z f) p =
      du (fun q ↦ (f q)⁻¹) p • dv z p + (f p)⁻¹ • du (dv z) p :=
    du_smul (hf_at.inv hfne) hdvz_at
  rw [du_inv hf_at hfne, dv_eq_smul_isotropicUnitY (z := z) hfne, smul_smul] at hduy_eq
  have h_zuv : du (dv z) p = -(f p ^ 2) • meanCurvVec z f p := by
    rw [meanCurvVec_def, smul_smul]
    have h2 : f p ^ 2 ≠ 0 := pow_ne_zero 2 hfne
    field_simp [h2]
    simp
  rw [h_zuv, meanCurvVec_eq hD hiso' hfr hp, smul_smul, smul_smul] at hduy_eq
  rw [hduy_eq, invGamma1]
  have c1 : -du f p / f p ^ 2 * f p = f p * -(du f p / f p ^ 2) := by
    field_simp [hfne]
  have c2 : (f p)⁻¹ * -f p ^ 2 * invNu z f n₁ p = f p * -invNu z f n₁ p := by
    field_simp [hfne]
  rw [c1, c2, ← smul_smul, ← smul_smul, ← smul_add]
  congr 1
  simp [neg_smul, sub_eq_add_neg]

/-- Derivative formula for `y_v = f (γ₂ y + λ₂ n₁ + μ₂ n₂)`. -/
theorem dv_isotropicUnitY {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {z : ℝ × ℝ → R41} {f : ℝ × ℝ → ℝ} {n₁ n₂ : ℝ × ℝ → R41}
    (hiso : IsIsotropicTimelikeParam D z f) (hfr : IsAdaptedGeomFrame D z f n₁ n₂)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    dv (isotropicUnitY z f) p = f p • (invGamma2 f p • isotropicUnitY z f p +
      invLambda2 z f n₁ p • n₁ p + invMu2 z f n₂ p • n₂ p) := by
  have hiso' := hiso
  rcases hiso with ⟨hz, hf, hf_pos, _, _, _⟩
  have hfne : f p ≠ 0 := ne_of_gt (hf_pos p hp)
  have hfrp := hfr.2.2.1 p hp
  have hxy := hfrp.2.1
  have hyy := hfrp.2.2.1
  have hf_at : DifferentiableAt ℝ f p := (hf.differentiableOn (by simp)).differentiableAt
    (hD.mem_nhds hp)
  have hdvz_at : DifferentiableAt ℝ (dv z) p :=
    ((contDiffOn_dv hD hz).differentiableOn (by simp)).differentiableAt (hD.mem_nhds hp)
  have hdvy_eq : dv (isotropicUnitY z f) p =
      dv (fun q ↦ (f q)⁻¹) p • dv z p + (f p)⁻¹ • dv (dv z) p :=
    dv_smul (hf_at.inv hfne) hdvz_at
  rw [dv_inv hf_at hfne, dv_eq_smul_isotropicUnitY (z := z) hfne, smul_smul] at hdvy_eq
  have h_in_y : minkowskiInner (dv (isotropicUnitY z f) p) (isotropicUnitY z f p) = 0 := by
    rw [hdvy_eq, minkowskiInner_add_left, minkowskiInner_smul_left, minkowskiInner_smul_left,
      hyy, minkowskiInner_dv_dv_unitY hD hiso' hp]
    ring
  have h_in_x : minkowskiInner (dv (isotropicUnitY z f) p) (isotropicUnitX z f p) =
      -(dv f p / f p) := by
    rw [hdvy_eq, minkowskiInner_add_left, minkowskiInner_smul_left, minkowskiInner_smul_left,
      minkowskiInner_comm (isotropicUnitY z f p) (isotropicUnitX z f p), hxy,
      minkowskiInner_dv_dv_unitX hD hiso' hp]
    field_simp [hfne]
    ring
  have hexp := eq_geomFrame_expansion hfrp (dv (isotropicUnitY z f) p)
  rw [h_in_x, h_in_y] at hexp
  have hl2 : minkowskiInner (dv (isotropicUnitY z f) p) (n₁ p) = f p * invLambda2 z f n₁ p := by
    rw [invLambda2]
    field_simp [hfne]
  have hm2 : minkowskiInner (dv (isotropicUnitY z f) p) (n₂ p) = f p * invMu2 z f n₂ p := by
    rw [invMu2]
    field_simp [hfne]
  have hg2 : -(-(dv f p / f p)) = f p * invGamma2 f p := by
    rw [invGamma2]
    field_simp [hfne]
  rw [hl2, hm2, hg2] at hexp
  simp only [neg_zero, zero_smul, zero_add] at hexp
  conv_lhs => rw [hexp]
  simp only [smul_add, smul_smul]

private lemma inner_deriv_eq_neg {u v : ℝ × ℝ → R41} {p : ℝ × ℝ}
    (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) (c : ℝ)
    (hconst : (fun q ↦ minkowskiInner (u q) (v q)) =ᶠ[𝓝 p] fun _ ↦ c) :
    minkowskiInner (du u p) (v p) = -minkowskiInner (u p) (du v p) ∧
    minkowskiInner (dv u p) (v p) = -minkowskiInner (u p) (dv v p) := by
  have hdu0 : du (fun q ↦ minkowskiInner (u q) (v q)) p = 0 := by
    rw [du_congr_of_eventuallyEq hconst, du_const]
  have hdv0 : dv (fun q ↦ minkowskiInner (u q) (v q)) p = 0 := by
    rw [dv_congr_of_eventuallyEq hconst, dv_const]
  have h1 := du_minkowskiInner hu hv
  have h2 := dv_minkowskiInner hu hv
  rw [hdu0] at h1
  rw [hdv0] at h2
  exact ⟨by linarith, by linarith⟩

private lemma adaptedGeomFrame_diffAt {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {z : ℝ × ℝ → R41} {f : ℝ × ℝ → ℝ} {n₁ n₂ : ℝ × ℝ → R41}
    (hiso : IsIsotropicTimelikeParam D z f) (hfr : IsAdaptedGeomFrame D z f n₁ n₂)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    DifferentiableAt ℝ (isotropicUnitX z f) p ∧
    DifferentiableAt ℝ (isotropicUnitY z f) p ∧
    DifferentiableAt ℝ n₁ p ∧
    DifferentiableAt ℝ n₂ p := by
  rcases hiso with ⟨hz, hf, hf_pos, _, _, _⟩
  rcases hfr with ⟨hn₁, hn₂, _, _⟩
  have hfne : ∀ q ∈ D, f q ≠ 0 := fun q hq ↦ ne_of_gt (hf_pos q hq)
  exact ⟨((contDiffOn_isotropicUnitX hD hz hf hfne).differentiableOn (by simp)).differentiableAt
      (hD.mem_nhds hp),
    ((contDiffOn_isotropicUnitY hD hz hf hfne).differentiableOn (by simp)).differentiableAt
      (hD.mem_nhds hp),
    (hn₁.differentiableOn (by simp)).differentiableAt (hD.mem_nhds hp),
    (hn₂.differentiableOn (by simp)).differentiableAt (hD.mem_nhds hp)⟩

/-- Derivative formula for `(n₁)_u = f (-ν x + λ₁ y + β₁ n₂)`. -/
theorem du_normal1 {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {z : ℝ × ℝ → R41} {f : ℝ × ℝ → ℝ} {n₁ n₂ : ℝ × ℝ → R41}
    (hiso : IsIsotropicTimelikeParam D z f) (hfr : IsAdaptedGeomFrame D z f n₁ n₂)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    du n₁ p = f p • (-invNu z f n₁ p • isotropicUnitX z f p +
      invLambda1 z f n₁ p • isotropicUnitY z f p + invBeta1 f n₁ n₂ p • n₂ p) := by
  have hfne : f p ≠ 0 := ne_of_gt (hiso.2.2.1 p hp)
  have hfr_all := hfr.2.2.1
  have hfrp := hfr_all p hp
  have hn11 := hfrp.2.2.2.1
  have hn21 : minkowskiInner (n₂ p) (n₁ p) = 0 :=
    (minkowskiInner_comm _ _).trans hfrp.2.2.2.2.2.1
  have hxn1 := hfrp.2.2.2.2.2.2.1
  have hyn1 := hfrp.2.2.2.2.2.2.2.2.1
  obtain ⟨hx_at, hy_at, hn1_at, -⟩ := adaptedGeomFrame_diffAt hD hiso hfr hp
  have hn1_n1 : minkowskiInner (du n₁ p) (n₁ p) = 0 := by
    have h0 := (inner_deriv_eq_neg hn1_at hn1_at 1
      (Filter.eventuallyEq_of_mem (hD.mem_nhds hp) fun q hq ↦ (hfr_all q hq).2.2.2.1)).1
    rw [minkowskiInner_comm (n₁ p) (du n₁ p)] at h0
    linarith
  have hn1_x : minkowskiInner (du n₁ p) (isotropicUnitX z f p) =
      -minkowskiInner (du (isotropicUnitX z f) p) (n₁ p) := by
    have h0 := (inner_deriv_eq_neg hn1_at hx_at 0 (Filter.eventuallyEq_of_mem (hD.mem_nhds hp)
      fun q hq ↦ (minkowskiInner_comm _ _).trans (hfr_all q hq).2.2.2.2.2.2.1)).1
    rw [minkowskiInner_comm (n₁ p) (du (isotropicUnitX z f) p)] at h0
    exact h0
  have hn1_y : minkowskiInner (du n₁ p) (isotropicUnitY z f p) =
      -minkowskiInner (du (isotropicUnitY z f) p) (n₁ p) := by
    have h0 := (inner_deriv_eq_neg hn1_at hy_at 0 (Filter.eventuallyEq_of_mem (hD.mem_nhds hp)
      fun q hq ↦ (minkowskiInner_comm _ _).trans (hfr_all q hq).2.2.2.2.2.2.2.2.1)).1
    rw [minkowskiInner_comm (n₁ p) (du (isotropicUnitY z f) p)] at h0
    exact h0
  rw [du_isotropicUnitX hD hiso hfr hp, minkowskiInner_smul_left, minkowskiInner_add_left,
    minkowskiInner_add_left, minkowskiInner_smul_left, minkowskiInner_smul_left,
    minkowskiInner_smul_left, hxn1, hn11, hn21] at hn1_x
  rw [du_isotropicUnitY hD hiso hfr hp, minkowskiInner_smul_left, minkowskiInner_sub_left,
    minkowskiInner_smul_left, minkowskiInner_smul_left, hyn1, hn11] at hn1_y
  have hx_val : -minkowskiInner (du n₁ p) (isotropicUnitY z f p) = -f p * invNu z f n₁ p := by
    rw [hn1_y]; ring
  have hy_val : -minkowskiInner (du n₁ p) (isotropicUnitX z f p) = f p * invLambda1 z f n₁ p := by
    rw [hn1_x]; ring
  have hb1 : minkowskiInner (du n₁ p) (n₂ p) = f p * invBeta1 f n₁ n₂ p := by
    rw [invBeta1]; field_simp [hfne]
  have hexp := eq_geomFrame_expansion hfrp (du n₁ p)
  rw [hx_val, hy_val, hn1_n1, hb1] at hexp
  simp only [zero_smul, add_zero] at hexp
  conv_lhs => rw [hexp]
  simp only [smul_add, smul_smul]
  module

/-- Derivative formula for `(n₁)_v = f (λ₂ x - ν y + β₂ n₂)`. -/
theorem dv_normal1 {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {z : ℝ × ℝ → R41} {f : ℝ × ℝ → ℝ} {n₁ n₂ : ℝ × ℝ → R41}
    (hiso : IsIsotropicTimelikeParam D z f) (hfr : IsAdaptedGeomFrame D z f n₁ n₂)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    dv n₁ p = f p • (invLambda2 z f n₁ p • isotropicUnitX z f p -
      invNu z f n₁ p • isotropicUnitY z f p + invBeta2 f n₁ n₂ p • n₂ p) := by
  have hfne : f p ≠ 0 := ne_of_gt (hiso.2.2.1 p hp)
  have hfr_all := hfr.2.2.1
  have hfrp := hfr_all p hp
  have hn11 := hfrp.2.2.2.1
  have hn21 : minkowskiInner (n₂ p) (n₁ p) = 0 :=
    (minkowskiInner_comm _ _).trans hfrp.2.2.2.2.2.1
  have hxn1 := hfrp.2.2.2.2.2.2.1
  have hyn1 := hfrp.2.2.2.2.2.2.2.2.1
  obtain ⟨hx_at, hy_at, hn1_at, -⟩ := adaptedGeomFrame_diffAt hD hiso hfr hp
  have hn1_n1 : minkowskiInner (dv n₁ p) (n₁ p) = 0 := by
    have h0 := (inner_deriv_eq_neg hn1_at hn1_at 1
      (Filter.eventuallyEq_of_mem (hD.mem_nhds hp) fun q hq ↦ (hfr_all q hq).2.2.2.1)).2
    rw [minkowskiInner_comm (n₁ p) (dv n₁ p)] at h0
    linarith
  have hn1_x : minkowskiInner (dv n₁ p) (isotropicUnitX z f p) =
      -minkowskiInner (dv (isotropicUnitX z f) p) (n₁ p) := by
    have h0 := (inner_deriv_eq_neg hn1_at hx_at 0 (Filter.eventuallyEq_of_mem (hD.mem_nhds hp)
      fun q hq ↦ (minkowskiInner_comm _ _).trans (hfr_all q hq).2.2.2.2.2.2.1)).2
    rw [minkowskiInner_comm (n₁ p) (dv (isotropicUnitX z f) p)] at h0
    exact h0
  have hn1_y : minkowskiInner (dv n₁ p) (isotropicUnitY z f p) =
      -minkowskiInner (dv (isotropicUnitY z f) p) (n₁ p) := by
    have h0 := (inner_deriv_eq_neg hn1_at hy_at 0 (Filter.eventuallyEq_of_mem (hD.mem_nhds hp)
      fun q hq ↦ (minkowskiInner_comm _ _).trans (hfr_all q hq).2.2.2.2.2.2.2.2.1)).2
    rw [minkowskiInner_comm (n₁ p) (dv (isotropicUnitY z f) p)] at h0
    exact h0
  rw [dv_isotropicUnitX hD hiso hfr hp, minkowskiInner_smul_left, minkowskiInner_sub_left,
    minkowskiInner_smul_left, minkowskiInner_smul_left, hxn1, hn11] at hn1_x
  rw [dv_isotropicUnitY hD hiso hfr hp, minkowskiInner_smul_left, minkowskiInner_add_left,
    minkowskiInner_add_left, minkowskiInner_smul_left, minkowskiInner_smul_left,
    minkowskiInner_smul_left, hyn1, hn11, hn21] at hn1_y
  have hx_val : -minkowskiInner (dv n₁ p) (isotropicUnitY z f p) = f p * invLambda2 z f n₁ p := by
    rw [hn1_y]; ring
  have hy_val : -minkowskiInner (dv n₁ p) (isotropicUnitX z f p) = -f p * invNu z f n₁ p := by
    rw [hn1_x]; ring
  have hb2 : minkowskiInner (dv n₁ p) (n₂ p) = f p * invBeta2 f n₁ n₂ p := by
    rw [invBeta2]; field_simp [hfne]
  have hexp := eq_geomFrame_expansion hfrp (dv n₁ p)
  rw [hx_val, hy_val, hn1_n1, hb2] at hexp
  simp only [zero_smul, add_zero] at hexp
  conv_lhs => rw [hexp]
  simp only [smul_add, smul_sub, smul_smul]
  module

/-- Derivative formula for `(n₂)_u = f (μ₁ y - β₁ n₁)`. -/
theorem du_normal2 {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {z : ℝ × ℝ → R41} {f : ℝ × ℝ → ℝ} {n₁ n₂ : ℝ × ℝ → R41}
    (hiso : IsIsotropicTimelikeParam D z f) (hfr : IsAdaptedGeomFrame D z f n₁ n₂)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    du n₂ p = f p • (invMu1 z f n₂ p • isotropicUnitY z f p - invBeta1 f n₁ n₂ p • n₁ p) := by
  have hfne : f p ≠ 0 := ne_of_gt (hiso.2.2.1 p hp)
  have hfr_all := hfr.2.2.1
  have hfrp := hfr_all p hp
  have hn22 := hfrp.2.2.2.2.1
  have hn12 := hfrp.2.2.2.2.2.1
  have hxn2 := hfrp.2.2.2.2.2.2.2.1
  have hyn2 := hfrp.2.2.2.2.2.2.2.2.2
  have hn21 : minkowskiInner (n₂ p) (n₁ p) = 0 := (minkowskiInner_comm _ _).trans hn12
  obtain ⟨hx_at, hy_at, hn1_at, hn2_at⟩ := adaptedGeomFrame_diffAt hD hiso hfr hp
  have hn2_n2 : minkowskiInner (du n₂ p) (n₂ p) = 0 := by
    have h0 := (inner_deriv_eq_neg hn2_at hn2_at 1
      (Filter.eventuallyEq_of_mem (hD.mem_nhds hp) fun q hq ↦ (hfr_all q hq).2.2.2.2.1)).1
    rw [minkowskiInner_comm (n₂ p) (du n₂ p)] at h0
    linarith
  have hn2_n1 : minkowskiInner (du n₂ p) (n₁ p) = -minkowskiInner (du n₁ p) (n₂ p) := by
    have h0 := (inner_deriv_eq_neg hn2_at hn1_at 0 (Filter.eventuallyEq_of_mem (hD.mem_nhds hp)
      fun q hq ↦ (minkowskiInner_comm _ _).trans (hfr_all q hq).2.2.2.2.2.1)).1
    rw [minkowskiInner_comm (n₂ p) (du n₁ p)] at h0
    exact h0
  have hn2_x : minkowskiInner (du n₂ p) (isotropicUnitX z f p) =
      -minkowskiInner (du (isotropicUnitX z f) p) (n₂ p) := by
    have h0 := (inner_deriv_eq_neg hn2_at hx_at 0 (Filter.eventuallyEq_of_mem (hD.mem_nhds hp)
      fun q hq ↦ (minkowskiInner_comm _ _).trans (hfr_all q hq).2.2.2.2.2.2.2.1)).1
    rw [minkowskiInner_comm (n₂ p) (du (isotropicUnitX z f) p)] at h0
    exact h0
  have hn2_y : minkowskiInner (du n₂ p) (isotropicUnitY z f p) =
      -minkowskiInner (du (isotropicUnitY z f) p) (n₂ p) := by
    have h0 := (inner_deriv_eq_neg hn2_at hy_at 0 (Filter.eventuallyEq_of_mem (hD.mem_nhds hp)
      fun q hq ↦ (minkowskiInner_comm _ _).trans (hfr_all q hq).2.2.2.2.2.2.2.2.2)).1
    rw [minkowskiInner_comm (n₂ p) (du (isotropicUnitY z f) p)] at h0
    exact h0
  rw [du_isotropicUnitX hD hiso hfr hp, minkowskiInner_smul_left, minkowskiInner_add_left,
    minkowskiInner_add_left, minkowskiInner_smul_left, minkowskiInner_smul_left,
    minkowskiInner_smul_left, hxn2, hn12, hn22] at hn2_x
  rw [du_isotropicUnitY hD hiso hfr hp, minkowskiInner_smul_left, minkowskiInner_sub_left,
    minkowskiInner_smul_left, minkowskiInner_smul_left, hyn2, hn12] at hn2_y
  rw [du_normal1 hD hiso hfr hp, minkowskiInner_smul_left, minkowskiInner_add_left,
    minkowskiInner_add_left, minkowskiInner_smul_left, minkowskiInner_smul_left,
    minkowskiInner_smul_left, hxn2, hyn2, hn22] at hn2_n1
  have hx_val : -minkowskiInner (du n₂ p) (isotropicUnitY z f p) = 0 := by rw [hn2_y]; ring
  have hy_val : -minkowskiInner (du n₂ p) (isotropicUnitX z f p) = f p * invMu1 z f n₂ p := by
    rw [hn2_x]; ring
  have hn1_val : minkowskiInner (du n₂ p) (n₁ p) = -f p * invBeta1 f n₁ n₂ p := by
    rw [hn2_n1]; ring
  have hexp := eq_geomFrame_expansion hfrp (du n₂ p)
  rw [hx_val, hy_val, hn1_val, hn2_n2] at hexp
  simp only [zero_smul, zero_add, add_zero] at hexp
  conv_lhs => rw [hexp]
  simp only [smul_sub, smul_smul]
  module

/-- Derivative formula for `(n₂)_v = f (μ₂ x - β₂ n₁)`. -/
theorem dv_normal2 {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {z : ℝ × ℝ → R41} {f : ℝ × ℝ → ℝ} {n₁ n₂ : ℝ × ℝ → R41}
    (hiso : IsIsotropicTimelikeParam D z f) (hfr : IsAdaptedGeomFrame D z f n₁ n₂)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    dv n₂ p = f p • (invMu2 z f n₂ p • isotropicUnitX z f p - invBeta2 f n₁ n₂ p • n₁ p) := by
  have hfne : f p ≠ 0 := ne_of_gt (hiso.2.2.1 p hp)
  have hfr_all := hfr.2.2.1
  have hfrp := hfr_all p hp
  have hn22 := hfrp.2.2.2.2.1
  have hn12 := hfrp.2.2.2.2.2.1
  have hxn2 := hfrp.2.2.2.2.2.2.2.1
  have hyn2 := hfrp.2.2.2.2.2.2.2.2.2
  have hn21 : minkowskiInner (n₂ p) (n₁ p) = 0 := (minkowskiInner_comm _ _).trans hn12
  obtain ⟨hx_at, hy_at, hn1_at, hn2_at⟩ := adaptedGeomFrame_diffAt hD hiso hfr hp
  have hn2_n2 : minkowskiInner (dv n₂ p) (n₂ p) = 0 := by
    have h0 := (inner_deriv_eq_neg hn2_at hn2_at 1
      (Filter.eventuallyEq_of_mem (hD.mem_nhds hp) fun q hq ↦ (hfr_all q hq).2.2.2.2.1)).2
    rw [minkowskiInner_comm (n₂ p) (dv n₂ p)] at h0
    linarith
  have hn2_n1 : minkowskiInner (dv n₂ p) (n₁ p) = -minkowskiInner (dv n₁ p) (n₂ p) := by
    have h0 := (inner_deriv_eq_neg hn2_at hn1_at 0 (Filter.eventuallyEq_of_mem (hD.mem_nhds hp)
      fun q hq ↦ (minkowskiInner_comm _ _).trans (hfr_all q hq).2.2.2.2.2.1)).2
    rw [minkowskiInner_comm (n₂ p) (dv n₁ p)] at h0
    exact h0
  have hn2_x : minkowskiInner (dv n₂ p) (isotropicUnitX z f p) =
      -minkowskiInner (dv (isotropicUnitX z f) p) (n₂ p) := by
    have h0 := (inner_deriv_eq_neg hn2_at hx_at 0 (Filter.eventuallyEq_of_mem (hD.mem_nhds hp)
      fun q hq ↦ (minkowskiInner_comm _ _).trans (hfr_all q hq).2.2.2.2.2.2.2.1)).2
    rw [minkowskiInner_comm (n₂ p) (dv (isotropicUnitX z f) p)] at h0
    exact h0
  have hn2_y : minkowskiInner (dv n₂ p) (isotropicUnitY z f p) =
      -minkowskiInner (dv (isotropicUnitY z f) p) (n₂ p) := by
    have h0 := (inner_deriv_eq_neg hn2_at hy_at 0 (Filter.eventuallyEq_of_mem (hD.mem_nhds hp)
      fun q hq ↦ (minkowskiInner_comm _ _).trans (hfr_all q hq).2.2.2.2.2.2.2.2.2)).2
    rw [minkowskiInner_comm (n₂ p) (dv (isotropicUnitY z f) p)] at h0
    exact h0
  rw [dv_isotropicUnitX hD hiso hfr hp, minkowskiInner_smul_left, minkowskiInner_sub_left,
    minkowskiInner_smul_left, minkowskiInner_smul_left, hxn2, hn12] at hn2_x
  rw [dv_isotropicUnitY hD hiso hfr hp, minkowskiInner_smul_left, minkowskiInner_add_left,
    minkowskiInner_add_left, minkowskiInner_smul_left, minkowskiInner_smul_left,
    minkowskiInner_smul_left, hyn2, hn12, hn22] at hn2_y
  rw [dv_normal1 hD hiso hfr hp, minkowskiInner_smul_left, minkowskiInner_add_left,
    minkowskiInner_sub_left, minkowskiInner_smul_left, minkowskiInner_smul_left,
    minkowskiInner_smul_left, hxn2, hyn2, hn22] at hn2_n1
  have hx_val : -minkowskiInner (dv n₂ p) (isotropicUnitY z f p) = f p * invMu2 z f n₂ p := by
    rw [hn2_y]; ring
  have hy_val : -minkowskiInner (dv n₂ p) (isotropicUnitX z f p) = 0 := by rw [hn2_x]; ring
  have hn1_val : minkowskiInner (dv n₂ p) (n₁ p) = -f p * invBeta2 f n₁ n₂ p := by
    rw [hn2_n1]; ring
  have hexp := eq_geomFrame_expansion hfrp (dv n₂ p)
  rw [hx_val, hy_val, hn1_val, hn2_n2] at hexp
  simp only [zero_smul, add_zero] at hexp
  conv_lhs => rw [hexp]
  simp only [smul_sub, smul_smul]
  module

end DerivativeFormulas

/-! ### 3. Moving-Frame Generator Matrices and Gauss--Codazzi--Ricci Equations -/

section IntegrabilityConditions

/-- First `4 × 4` generator matrix `A` in `W_u = A W`. -/
noncomputable def genMatA (f ν lam₁ μ₁ β₁ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Mat4 :=
  ![![f p * invGamma1 f p, 0, f p * lam₁ p, f p * μ₁ p],
    ![0, -f p * invGamma1 f p, -f p * ν p, 0],
    ![-f p * ν p, f p * lam₁ p, 0, f p * β₁ p],
    ![0, f p * μ₁ p, -f p * β₁ p, 0]]

/-- Second `4 × 4` generator matrix `B` in `W_v = B W`. -/
noncomputable def genMatB (f ν lam₂ μ₂ β₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Mat4 :=
  ![![-f p * invGamma2 f p, 0, -f p * ν p, 0],
    ![0, f p * invGamma2 f p, f p * lam₂ p, f p * μ₂ p],
    ![f p * lam₂ p, -f p * ν p, 0, f p * β₂ p],
    ![f p * μ₂ p, 0, -f p * β₂ p, 0]]

theorem genMatA_def (f ν lam₁ μ₁ β₁ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    genMatA f ν lam₁ μ₁ β₁ p =
      ![![f p * invGamma1 f p, 0, f p * lam₁ p, f p * μ₁ p],
        ![0, -f p * invGamma1 f p, -f p * ν p, 0],
        ![-f p * ν p, f p * lam₁ p, 0, f p * β₁ p],
        ![0, f p * μ₁ p, -f p * β₁ p, 0]] := rfl

theorem genMatB_def (f ν lam₂ μ₂ β₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    genMatB f ν lam₂ μ₂ β₂ p =
      ![![-f p * invGamma2 f p, 0, -f p * ν p, 0],
        ![0, f p * invGamma2 f p, f p * lam₂ p, f p * μ₂ p],
        ![f p * lam₂ p, -f p * ν p, 0, f p * β₂ p],
        ![f p * μ₂ p, 0, -f p * β₂ p, 0]] := rfl

/-- The generator matrix `genMatA` is skew-adjoint with respect to the geometric Minkowski frame
metric at every point. -/
theorem isGeomFrameGenerator_genMatA (f ν lam₁ μ₁ β₁ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    IsGeomFrameGenerator (genMatA f ν lam₁ μ₁ β₁ p) := by
  rw [isGeomFrameGenerator_iff]
  simp [genMatA]

/-- The generator matrix `genMatB` is skew-adjoint with respect to the geometric Minkowski frame
metric at every point. -/
theorem isGeomFrameGenerator_genMatB (f ν lam₂ μ₂ β₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    IsGeomFrameGenerator (genMatB f ν lam₂ μ₂ β₂ p) := by
  rw [isGeomFrameGenerator_iff]
  simp [genMatB]

private lemma contDiffOn_vec4 {D : Set (ℝ × ℝ)} {g₀ g₁ g₂ g₃ : ℝ × ℝ → ℝ}
    (h₀ : ContDiffOn ℝ (⊤ : ℕ∞) g₀ D) (h₁ : ContDiffOn ℝ (⊤ : ℕ∞) g₁ D)
    (h₂ : ContDiffOn ℝ (⊤ : ℕ∞) g₂ D) (h₃ : ContDiffOn ℝ (⊤ : ℕ∞) g₃ D) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p ↦ ![g₀ p, g₁ p, g₂ p, g₃ p]) D := by
  refine contDiffOn_pi.mpr fun j ↦ ?_
  fin_cases j
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃

lemma contDiffOn_genMatA {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {f ν lam₁ μ₁ β₁ : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f D) (hf0 : ∀ p ∈ D, f p ≠ 0)
    (hν : ContDiffOn ℝ (⊤ : ℕ∞) ν D) (hlam₁ : ContDiffOn ℝ (⊤ : ℕ∞) lam₁ D)
    (hμ₁ : ContDiffOn ℝ (⊤ : ℕ∞) μ₁ D) (hβ₁ : ContDiffOn ℝ (⊤ : ℕ∞) β₁ D) :
    ContDiffOn ℝ (⊤ : ℕ∞) (genMatA f ν lam₁ μ₁ β₁) D := by
  have hγ₁ : ContDiffOn ℝ (⊤ : ℕ∞) (invGamma1 f) D :=
    (contDiffOn_du hD hf).div (hf.pow 2) (fun p hp ↦ pow_ne_zero 2 (hf0 p hp))
  refine contDiffOn_pi.mpr fun i ↦ ?_
  fin_cases i
  · exact contDiffOn_vec4 (hf.mul hγ₁) contDiffOn_const (hf.mul hlam₁) (hf.mul hμ₁)
  · exact contDiffOn_vec4 contDiffOn_const (hf.neg.mul hγ₁) (hf.neg.mul hν) contDiffOn_const
  · exact contDiffOn_vec4 (hf.neg.mul hν) (hf.mul hlam₁) contDiffOn_const (hf.mul hβ₁)
  · exact contDiffOn_vec4 contDiffOn_const (hf.mul hμ₁) (hf.neg.mul hβ₁) contDiffOn_const

lemma contDiffOn_genMatB {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {f ν lam₂ μ₂ β₂ : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f D) (hf0 : ∀ p ∈ D, f p ≠ 0)
    (hν : ContDiffOn ℝ (⊤ : ℕ∞) ν D) (hlam₂ : ContDiffOn ℝ (⊤ : ℕ∞) lam₂ D)
    (hμ₂ : ContDiffOn ℝ (⊤ : ℕ∞) μ₂ D) (hβ₂ : ContDiffOn ℝ (⊤ : ℕ∞) β₂ D) :
    ContDiffOn ℝ (⊤ : ℕ∞) (genMatB f ν lam₂ μ₂ β₂) D := by
  have hγ₂ : ContDiffOn ℝ (⊤ : ℕ∞) (invGamma2 f) D :=
    (contDiffOn_dv hD hf).div (hf.pow 2) (fun p hp ↦ pow_ne_zero 2 (hf0 p hp))
  refine contDiffOn_pi.mpr fun i ↦ ?_
  fin_cases i
  · exact contDiffOn_vec4 (hf.neg.mul hγ₂) contDiffOn_const (hf.neg.mul hν) contDiffOn_const
  · exact contDiffOn_vec4 contDiffOn_const (hf.mul hγ₂) (hf.mul hlam₂) (hf.mul hμ₂)
  · exact contDiffOn_vec4 (hf.mul hlam₂) (hf.neg.mul hν) contDiffOn_const (hf.mul hβ₂)
  · exact contDiffOn_vec4 (hf.mul hμ₂) contDiffOn_const (hf.neg.mul hβ₂) contDiffOn_const

/-- The six Gauss--Codazzi--Ricci integrability equations for a timelike surface in `ℝ⁴₁`
with respect to its geometric pseudo-orthonormal frame at point `p`. -/
def IntegrabilityConds6 (f ν lam₁ lam₂ μ₁ μ₂ β₁ β₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  let γ₁ := invGamma1 f p
  let γ₂ := invGamma2 f p
  (du lam₂ p / f p + dv ν p / f p + 2 * γ₁ * lam₂ p - μ₂ p * β₁ p = 0) ∧
  (du ν p / f p + dv lam₁ p / f p + 2 * γ₂ * lam₁ p - μ₁ p * β₂ p = 0) ∧
  (du μ₂ p / f p + 2 * γ₁ * μ₂ p + ν p * β₂ p + lam₂ p * β₁ p = 0) ∧
  (dv μ₁ p / f p + 2 * γ₂ * μ₁ p + ν p * β₁ p + lam₁ p * β₂ p = 0) ∧
  (du (invGamma2 f) p / f p + dv (invGamma1 f) p / f p +
    2 * γ₁ * γ₂ - ν p ^ 2 + lam₁ p * lam₂ p + μ₁ p * μ₂ p = 0) ∧
  (du β₂ p / f p - dv β₁ p / f p + μ₁ p * lam₂ p - lam₁ p * μ₂ p +
    γ₁ * β₂ p - γ₂ * β₁ p = 0)

theorem integrabilityConds6_def (f ν lam₁ lam₂ μ₁ μ₂ β₁ β₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    IntegrabilityConds6 f ν lam₁ lam₂ μ₁ μ₂ β₁ β₂ p =
      ((du lam₂ p / f p + dv ν p / f p + 2 * invGamma1 f p * lam₂ p - μ₂ p * β₁ p = 0) ∧
        (du ν p / f p + dv lam₁ p / f p + 2 * invGamma2 f p * lam₁ p - μ₁ p * β₂ p = 0) ∧
        (du μ₂ p / f p + 2 * invGamma1 f p * μ₂ p + ν p * β₂ p + lam₂ p * β₁ p = 0) ∧
        (dv μ₁ p / f p + 2 * invGamma2 f p * μ₁ p + ν p * β₁ p + lam₁ p * β₂ p = 0) ∧
        (du (invGamma2 f) p / f p + dv (invGamma1 f) p / f p +
          2 * invGamma1 f p * invGamma2 f p - ν p ^ 2 +
          lam₁ p * lam₂ p + μ₁ p * μ₂ p = 0) ∧
        (du β₂ p / f p - dv β₁ p / f p + μ₁ p * lam₂ p - lam₁ p * μ₂ p +
          invGamma1 f p * β₂ p - invGamma2 f p * β₁ p = 0)) :=
  rfl

/-- Master zero-curvature compatibility equivalence: for `C²` data with `f p ≠ 0`, the zero
curvature condition `∂_v A - ∂_u B + A B - B A = 0` holds at `p` if and only if the six
Gauss--Codazzi--Ricci equations `IntegrabilityConds6` hold at `p`. -/
theorem isMatrixPDECompatible_genMat_iff
    {f ν lam₁ lam₂ μ₁ μ₂ β₁ β₂ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (hf0 : f p ≠ 0)
    (hγ₁ : DifferentiableAt ℝ (invGamma1 f) p)
    (hγ₂ : DifferentiableAt ℝ (invGamma2 f) p)
    (hν : DifferentiableAt ℝ ν p)
    (hlam₁ : DifferentiableAt ℝ lam₁ p) (hlam₂ : DifferentiableAt ℝ lam₂ p)
    (hμ₁ : DifferentiableAt ℝ μ₁ p) (hμ₂ : DifferentiableAt ℝ μ₂ p)
    (hβ₁ : DifferentiableAt ℝ β₁ p) (hβ₂ : DifferentiableAt ℝ β₂ p) :
    IsMatrixPDECompatible (genMatA f ν lam₁ μ₁ β₁) (genMatB f ν lam₂ μ₂ β₂) p ↔
      IntegrabilityConds6 f ν lam₁ lam₂ μ₁ μ₂ β₁ β₂ p := by
  have hdv_const0 : dv (fun _ : ℝ × ℝ ↦ (0 : ℝ)) p = 0 := dv_const 0 p
  have hdu_const0 : du (fun _ : ℝ × ℝ ↦ (0 : ℝ)) p = 0 := du_const 0 p
  have hdvA00 : dv (fun q ↦ genMatA f ν lam₁ μ₁ β₁ q 0 0) p =
      dv f p * invGamma1 f p + f p * dv (invGamma1 f) p := dv_mul hf hγ₁
  have hdvA02 : dv (fun q ↦ genMatA f ν lam₁ μ₁ β₁ q 0 2) p =
      dv f p * lam₁ p + f p * dv lam₁ p := dv_mul hf hlam₁
  have hdvA03 : dv (fun q ↦ genMatA f ν lam₁ μ₁ β₁ q 0 3) p =
      dv f p * μ₁ p + f p * dv μ₁ p := dv_mul hf hμ₁
  have hdvA11 : dv (fun q ↦ genMatA f ν lam₁ μ₁ β₁ q 1 1) p =
      -(dv f p * invGamma1 f p + f p * dv (invGamma1 f) p) := by
    have hfun : (fun q ↦ genMatA f ν lam₁ μ₁ β₁ q 1 1) = fun q ↦ -(f q * invGamma1 f q) := by
      ext q; simp [genMatA]
    rw [hfun, dv_neg, dv_mul hf hγ₁]
  have hdvA12 : dv (fun q ↦ genMatA f ν lam₁ μ₁ β₁ q 1 2) p =
      -(dv f p * ν p + f p * dv ν p) := by
    have hfun : (fun q ↦ genMatA f ν lam₁ μ₁ β₁ q 1 2) = fun q ↦ -(f q * ν q) := by
      ext q; simp [genMatA]
    rw [hfun, dv_neg, dv_mul hf hν]
  have hdvA20 : dv (fun q ↦ genMatA f ν lam₁ μ₁ β₁ q 2 0) p =
      -(dv f p * ν p + f p * dv ν p) := hdvA12
  have hdvA21 : dv (fun q ↦ genMatA f ν lam₁ μ₁ β₁ q 2 1) p =
      dv f p * lam₁ p + f p * dv lam₁ p := hdvA02
  have hdvA23 : dv (fun q ↦ genMatA f ν lam₁ μ₁ β₁ q 2 3) p =
      dv f p * β₁ p + f p * dv β₁ p := dv_mul hf hβ₁
  have hdvA31 : dv (fun q ↦ genMatA f ν lam₁ μ₁ β₁ q 3 1) p =
      dv f p * μ₁ p + f p * dv μ₁ p := hdvA03
  have hdvA32 : dv (fun q ↦ genMatA f ν lam₁ μ₁ β₁ q 3 2) p =
      -(dv f p * β₁ p + f p * dv β₁ p) := by
    have hfun : (fun q ↦ genMatA f ν lam₁ μ₁ β₁ q 3 2) = fun q ↦ -(f q * β₁ q) := by
      ext q; simp [genMatA]
    rw [hfun, dv_neg, dv_mul hf hβ₁]
  have hduB00 : du (fun q ↦ genMatB f ν lam₂ μ₂ β₂ q 0 0) p =
      -(du f p * invGamma2 f p + f p * du (invGamma2 f) p) := by
    have hfun : (fun q ↦ genMatB f ν lam₂ μ₂ β₂ q 0 0) = fun q ↦ -(f q * invGamma2 f q) := by
      ext q; simp [genMatB]
    rw [hfun, du_neg, du_mul hf hγ₂]
  have hduB02 : du (fun q ↦ genMatB f ν lam₂ μ₂ β₂ q 0 2) p =
      -(du f p * ν p + f p * du ν p) := by
    have hfun : (fun q ↦ genMatB f ν lam₂ μ₂ β₂ q 0 2) = fun q ↦ -(f q * ν q) := by
      ext q; simp [genMatB]
    rw [hfun, du_neg, du_mul hf hν]
  have hduB11 : du (fun q ↦ genMatB f ν lam₂ μ₂ β₂ q 1 1) p =
      du f p * invGamma2 f p + f p * du (invGamma2 f) p := du_mul hf hγ₂
  have hduB12 : du (fun q ↦ genMatB f ν lam₂ μ₂ β₂ q 1 2) p =
      du f p * lam₂ p + f p * du lam₂ p := du_mul hf hlam₂
  have hduB13 : du (fun q ↦ genMatB f ν lam₂ μ₂ β₂ q 1 3) p =
      du f p * μ₂ p + f p * du μ₂ p := du_mul hf hμ₂
  have hduB20 : du (fun q ↦ genMatB f ν lam₂ μ₂ β₂ q 2 0) p =
      du f p * lam₂ p + f p * du lam₂ p := hduB12
  have hduB21 : du (fun q ↦ genMatB f ν lam₂ μ₂ β₂ q 2 1) p =
      -(du f p * ν p + f p * du ν p) := hduB02
  have hduB23 : du (fun q ↦ genMatB f ν lam₂ μ₂ β₂ q 2 3) p =
      du f p * β₂ p + f p * du β₂ p := du_mul hf hβ₂
  have hduB30 : du (fun q ↦ genMatB f ν lam₂ μ₂ β₂ q 3 0) p =
      du f p * μ₂ p + f p * du μ₂ p := hduB13
  have hduB32 : du (fun q ↦ genMatB f ν lam₂ μ₂ β₂ q 3 2) p =
      -(du f p * β₂ p + f p * du β₂ p) := by
    have hfun : (fun q ↦ genMatB f ν lam₂ μ₂ β₂ q 3 2) = fun q ↦ -(f q * β₂ q) := by
      ext q; simp [genMatB]
    rw [hfun, du_neg, du_mul hf hβ₂]
  let e₁ := du lam₂ p / f p + dv ν p / f p + 2 * invGamma1 f p * lam₂ p - μ₂ p * β₁ p
  let e₂ := du ν p / f p + dv lam₁ p / f p + 2 * invGamma2 f p * lam₁ p - μ₁ p * β₂ p
  let e₃ := du μ₂ p / f p + 2 * invGamma1 f p * μ₂ p + ν p * β₂ p + lam₂ p * β₁ p
  let e₄ := dv μ₁ p / f p + 2 * invGamma2 f p * μ₁ p + ν p * β₁ p + lam₁ p * β₂ p
  let e₅ := du (invGamma2 f) p / f p + dv (invGamma1 f) p / f p +
    2 * invGamma1 f p * invGamma2 f p - ν p ^ 2 + lam₁ p * lam₂ p + μ₁ p * μ₂ p
  let e₆ := du β₂ p / f p - dv β₁ p / f p + μ₁ p * lam₂ p - lam₁ p * μ₂ p +
    invGamma1 f p * β₂ p - invGamma2 f p * β₁ p
  have hc00 : dv (fun q ↦ genMatA f ν lam₁ μ₁ β₁ q 0 0) p -
      du (fun q ↦ genMatB f ν lam₂ μ₂ β₂ q 0 0) p +
      ∑ j : Fin 4, (genMatA f ν lam₁ μ₁ β₁ p 0 j * genMatB f ν lam₂ μ₂ β₂ p j 0 -
        genMatB f ν lam₂ μ₂ β₂ p 0 j * genMatA f ν lam₁ μ₁ β₁ p j 0) = f p ^ 2 * e₅ := by
    rw [hdvA00, hduB00]
    simp only [Fin.sum_univ_four, genMatA, genMatB, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    dsimp [e₅, invGamma1, invGamma2]
    field_simp [hf0]
    ring
  have hc02 : dv (fun q ↦ genMatA f ν lam₁ μ₁ β₁ q 0 2) p -
      du (fun q ↦ genMatB f ν lam₂ μ₂ β₂ q 0 2) p +
      ∑ j : Fin 4, (genMatA f ν lam₁ μ₁ β₁ p 0 j * genMatB f ν lam₂ μ₂ β₂ p j 2 -
        genMatB f ν lam₂ μ₂ β₂ p 0 j * genMatA f ν lam₁ μ₁ β₁ p j 2) = f p ^ 2 * e₂ := by
    rw [hdvA02, hduB02]
    simp only [Fin.sum_univ_four, genMatA, genMatB, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    dsimp [e₂, invGamma1, invGamma2]
    field_simp [hf0]
    ring
  have hc03 : dv (fun q ↦ genMatA f ν lam₁ μ₁ β₁ q 0 3) p -
      du (fun q ↦ genMatB f ν lam₂ μ₂ β₂ q 0 3) p +
      ∑ j : Fin 4, (genMatA f ν lam₁ μ₁ β₁ p 0 j * genMatB f ν lam₂ μ₂ β₂ p j 3 -
        genMatB f ν lam₂ μ₂ β₂ p 0 j * genMatA f ν lam₁ μ₁ β₁ p j 3) = f p ^ 2 * e₄ := by
    rw [hdvA03]
    simp only [Fin.sum_univ_four, genMatA, genMatB, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, hdu_const0]
    dsimp [e₄, invGamma1, invGamma2]
    field_simp [hf0]
    ring
  have hc12 : dv (fun q ↦ genMatA f ν lam₁ μ₁ β₁ q 1 2) p -
      du (fun q ↦ genMatB f ν lam₂ μ₂ β₂ q 1 2) p +
      ∑ j : Fin 4, (genMatA f ν lam₁ μ₁ β₁ p 1 j * genMatB f ν lam₂ μ₂ β₂ p j 2 -
        genMatB f ν lam₂ μ₂ β₂ p 1 j * genMatA f ν lam₁ μ₁ β₁ p j 2) = -(f p ^ 2 * e₁) := by
    rw [hdvA12, hduB12]
    simp only [Fin.sum_univ_four, genMatA, genMatB, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    dsimp [e₁, invGamma1, invGamma2]
    field_simp [hf0]
    ring
  have hc13 : dv (fun q ↦ genMatA f ν lam₁ μ₁ β₁ q 1 3) p -
      du (fun q ↦ genMatB f ν lam₂ μ₂ β₂ q 1 3) p +
      ∑ j : Fin 4, (genMatA f ν lam₁ μ₁ β₁ p 1 j * genMatB f ν lam₂ μ₂ β₂ p j 3 -
        genMatB f ν lam₂ μ₂ β₂ p 1 j * genMatA f ν lam₁ μ₁ β₁ p j 3) = -(f p ^ 2 * e₃) := by
    rw [hduB13]
    simp only [Fin.sum_univ_four, genMatA, genMatB, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, hdv_const0]
    dsimp [e₃, invGamma1, invGamma2]
    field_simp [hf0]
    ring
  have hc23 : dv (fun q ↦ genMatA f ν lam₁ μ₁ β₁ q 2 3) p -
      du (fun q ↦ genMatB f ν lam₂ μ₂ β₂ q 2 3) p +
      ∑ j : Fin 4, (genMatA f ν lam₁ μ₁ β₁ p 2 j * genMatB f ν lam₂ μ₂ β₂ p j 3 -
        genMatB f ν lam₂ μ₂ β₂ p 2 j * genMatA f ν lam₁ μ₁ β₁ p j 3) = -(f p ^ 2 * e₆) := by
    rw [hdvA23, hduB23]
    simp only [Fin.sum_univ_four, genMatA, genMatB, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    dsimp [e₆, invGamma1, invGamma2]
    field_simp [hf0]
    ring
  have hc11 : dv (fun q ↦ genMatA f ν lam₁ μ₁ β₁ q 1 1) p -
      du (fun q ↦ genMatB f ν lam₂ μ₂ β₂ q 1 1) p +
      ∑ j : Fin 4, (genMatA f ν lam₁ μ₁ β₁ p 1 j * genMatB f ν lam₂ μ₂ β₂ p j 1 -
        genMatB f ν lam₂ μ₂ β₂ p 1 j * genMatA f ν lam₁ μ₁ β₁ p j 1) = -(f p ^ 2 * e₅) := by
    rw [hdvA11, hduB11]
    simp only [Fin.sum_univ_four, genMatA, genMatB, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    dsimp [e₅, invGamma1, invGamma2]
    field_simp [hf0]
    ring
  have hc20 : dv (fun q ↦ genMatA f ν lam₁ μ₁ β₁ q 2 0) p -
      du (fun q ↦ genMatB f ν lam₂ μ₂ β₂ q 2 0) p +
      ∑ j : Fin 4, (genMatA f ν lam₁ μ₁ β₁ p 2 j * genMatB f ν lam₂ μ₂ β₂ p j 0 -
        genMatB f ν lam₂ μ₂ β₂ p 2 j * genMatA f ν lam₁ μ₁ β₁ p j 0) = -(f p ^ 2 * e₁) := by
    rw [hdvA20, hduB20]
    simp only [Fin.sum_univ_four, genMatA, genMatB, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    dsimp [e₁, invGamma1, invGamma2]
    field_simp [hf0]
    ring
  have hc21 : dv (fun q ↦ genMatA f ν lam₁ μ₁ β₁ q 2 1) p -
      du (fun q ↦ genMatB f ν lam₂ μ₂ β₂ q 2 1) p +
      ∑ j : Fin 4, (genMatA f ν lam₁ μ₁ β₁ p 2 j * genMatB f ν lam₂ μ₂ β₂ p j 1 -
        genMatB f ν lam₂ μ₂ β₂ p 2 j * genMatA f ν lam₁ μ₁ β₁ p j 1) = f p ^ 2 * e₂ := by
    rw [hdvA21, hduB21]
    simp only [Fin.sum_univ_four, genMatA, genMatB, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    dsimp [e₂, invGamma1, invGamma2]
    field_simp [hf0]
    ring
  have hc30 : dv (fun q ↦ genMatA f ν lam₁ μ₁ β₁ q 3 0) p -
      du (fun q ↦ genMatB f ν lam₂ μ₂ β₂ q 3 0) p +
      ∑ j : Fin 4, (genMatA f ν lam₁ μ₁ β₁ p 3 j * genMatB f ν lam₂ μ₂ β₂ p j 0 -
        genMatB f ν lam₂ μ₂ β₂ p 3 j * genMatA f ν lam₁ μ₁ β₁ p j 0) = -(f p ^ 2 * e₃) := by
    rw [hduB30]
    simp only [Fin.sum_univ_four, genMatA, genMatB, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, hdv_const0]
    dsimp [e₃, invGamma1, invGamma2]
    field_simp [hf0]
    ring
  have hc31 : dv (fun q ↦ genMatA f ν lam₁ μ₁ β₁ q 3 1) p -
      du (fun q ↦ genMatB f ν lam₂ μ₂ β₂ q 3 1) p +
      ∑ j : Fin 4, (genMatA f ν lam₁ μ₁ β₁ p 3 j * genMatB f ν lam₂ μ₂ β₂ p j 1 -
        genMatB f ν lam₂ μ₂ β₂ p 3 j * genMatA f ν lam₁ μ₁ β₁ p j 1) = f p ^ 2 * e₄ := by
    rw [hdvA31]
    simp only [Fin.sum_univ_four, genMatA, genMatB, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, hdu_const0]
    dsimp [e₄, invGamma1, invGamma2]
    field_simp [hf0]
    ring
  have hc32 : dv (fun q ↦ genMatA f ν lam₁ μ₁ β₁ q 3 2) p -
      du (fun q ↦ genMatB f ν lam₂ μ₂ β₂ q 3 2) p +
      ∑ j : Fin 4, (genMatA f ν lam₁ μ₁ β₁ p 3 j * genMatB f ν lam₂ μ₂ β₂ p j 2 -
        genMatB f ν lam₂ μ₂ β₂ p 3 j * genMatA f ν lam₁ μ₁ β₁ p j 2) = f p ^ 2 * e₆ := by
    rw [hdvA32, hduB32]
    simp only [Fin.sum_univ_four, genMatA, genMatB, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    dsimp [e₆, invGamma1, invGamma2]
    field_simp [hf0]
    ring
  have hf2 : f p ^ 2 ≠ 0 := pow_ne_zero 2 hf0
  change (∀ i k : Fin 4, _) ↔ (e₁ = 0 ∧ e₂ = 0 ∧ e₃ = 0 ∧ e₄ = 0 ∧ e₅ = 0 ∧ e₆ = 0)
  constructor
  · intro h
    have h12 := h 1 2; rw [hc12, neg_eq_zero, mul_eq_zero] at h12
    have h02 := h 0 2; rw [hc02, mul_eq_zero] at h02
    have h13 := h 1 3; rw [hc13, neg_eq_zero, mul_eq_zero] at h13
    have h03 := h 0 3; rw [hc03, mul_eq_zero] at h03
    have h00 := h 0 0; rw [hc00, mul_eq_zero] at h00
    have h23 := h 2 3; rw [hc23, neg_eq_zero, mul_eq_zero] at h23
    exact ⟨h12.resolve_left hf2, h02.resolve_left hf2, h13.resolve_left hf2,
      h03.resolve_left hf2, h00.resolve_left hf2, h23.resolve_left hf2⟩
  · rintro ⟨he₁, he₂, he₃, he₄, he₅, he₆⟩ i k
    fin_cases i <;> fin_cases k <;> dsimp [Fin.reduceFinMk]
    · rw [hc00, he₅, mul_zero]
    · simp only [Fin.sum_univ_four, genMatA, genMatB, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, hdv_const0, hdu_const0]; ring
    · rw [hc02, he₂, mul_zero]
    · rw [hc03, he₄, mul_zero]
    · simp only [Fin.sum_univ_four, genMatA, genMatB, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, hdv_const0, hdu_const0]; ring
    · rw [hc11, he₅, mul_zero, neg_zero]
    · rw [hc12, he₁, mul_zero, neg_zero]
    · rw [hc13, he₃, mul_zero, neg_zero]
    · rw [hc20, he₁, mul_zero, neg_zero]
    · rw [hc21, he₂, mul_zero]
    · simp only [Fin.sum_univ_four, genMatA, genMatB, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, hdv_const0, hdu_const0]; ring
    · rw [hc23, he₆, mul_zero, neg_zero]
    · rw [hc30, he₃, mul_zero, neg_zero]
    · rw [hc31, he₄, mul_zero]
    · rw [hc32, he₆, mul_zero]
    · simp only [Fin.sum_univ_four, genMatA, genMatB, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, hdv_const0, hdu_const0]; ring

/-- The moving frame `W = (x, y, n₁, n₂)` of any isotropic timelike surface satisfies the linear
matrix PDE system `W_u = A W, W_v = B W`. -/
theorem frame_eq_pde_of_geomFrame {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {z : ℝ × ℝ → R41} {f : ℝ × ℝ → ℝ} {n₁ n₂ : ℝ × ℝ → R41}
    (hiso : IsIsotropicTimelikeParam D z f) (hfr : IsAdaptedGeomFrame D z f n₁ n₂)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    let W : ℝ × ℝ → Frame4 := fun q ↦ ![isotropicUnitX z f q, isotropicUnitY z f q, n₁ q, n₂ q]
    du W p = frameAction (genMatA f (invNu z f n₁) (invLambda1 z f n₁)
      (invMu1 z f n₂) (invBeta1 f n₁ n₂) p) (W p) ∧
    dv W p = frameAction (genMatB f (invNu z f n₁) (invLambda2 z f n₁)
      (invMu2 z f n₂) (invBeta2 f n₁ n₂) p) (W p) := by
  intro W
  have hiso' := hiso
  have hfr' := hfr
  rcases hiso with ⟨hz, hf, hf_pos, _, _, _⟩
  rcases hfr with ⟨hn₁, hn₂, _, _⟩
  have hfne : ∀ q ∈ D, f q ≠ 0 := fun q hq ↦ ne_of_gt (hf_pos q hq)
  have hx_sm : ContDiffOn ℝ (⊤ : ℕ∞) (isotropicUnitX z f) D :=
    contDiffOn_isotropicUnitX hD hz hf hfne
  have hy_sm : ContDiffOn ℝ (⊤ : ℕ∞) (isotropicUnitY z f) D :=
    contDiffOn_isotropicUnitY hD hz hf hfne
  have hW_sm : ContDiffOn ℝ (⊤ : ℕ∞) W D := by
    refine contDiffOn_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact hx_sm
    · exact hy_sm
    · exact hn₁
    · exact hn₂
  have hWp : DifferentiableAt ℝ W p :=
    (hW_sm.differentiableOn (by simp)).differentiableAt (hD.mem_nhds hp)
  have hWi : ∀ i : Fin 4,
      du (fun q ↦ W q i) p = du W p i ∧ dv (fun q ↦ W q i) p = dv W p i := fun i ↦ by
    have hi : DifferentiableAt ℝ (fun q ↦ W q i) p := (differentiableAt_pi.mp hWp) i
    exact ⟨(du_eq_deriv hi).trans ((hasDerivAt_pi.mp (hasDerivAt_du hWp)) i).deriv,
      (dv_eq_deriv hi).trans ((hasDerivAt_pi.mp (hasDerivAt_dv hWp)) i).deriv⟩
  have hdu0 := du_isotropicUnitX hD hiso' hfr' hp
  have hdu1 := du_isotropicUnitY hD hiso' hfr' hp
  have hdu2 := du_normal1 hD hiso' hfr' hp
  have hdu3 := du_normal2 hD hiso' hfr' hp
  have hdv0 := dv_isotropicUnitX hD hiso' hfr' hp
  have hdv1 := dv_isotropicUnitY hD hiso' hfr' hp
  have hdv2 := dv_normal1 hD hiso' hfr' hp
  have hdv3 := dv_normal2 hD hiso' hfr' hp
  constructor
  · ext i k
    rw [← (hWi i).1]
    fin_cases i
    · change du (isotropicUnitX z f) p k = _
      rw [hdu0]
      simp [frameAction_apply, Fin.sum_univ_four, genMatA, W]
      ring
    · change du (isotropicUnitY z f) p k = _
      rw [hdu1]
      simp [frameAction_apply, Fin.sum_univ_four, genMatA, W]
      ring
    · change du n₁ p k = _
      rw [hdu2]
      simp [frameAction_apply, Fin.sum_univ_four, genMatA, W]
      ring
    · change du n₂ p k = _
      rw [hdu3]
      simp [frameAction_apply, Fin.sum_univ_four, genMatA, W]
      ring
  · ext i k
    rw [← (hWi i).2]
    fin_cases i
    · change dv (isotropicUnitX z f) p k = _
      rw [hdv0]
      simp [frameAction_apply, Fin.sum_univ_four, genMatB, W]
      ring
    · change dv (isotropicUnitY z f) p k = _
      rw [hdv1]
      simp [frameAction_apply, Fin.sum_univ_four, genMatB, W]
      ring
    · change dv n₁ p k = _
      rw [hdv2]
      simp [frameAction_apply, Fin.sum_univ_four, genMatB, W]
      ring
    · change dv n₂ p k = _
      rw [hdv3]
      simp [frameAction_apply, Fin.sum_univ_four, genMatB, W]
      ring

/-- Every smooth timelike surface in `ℝ⁴₁` with an adapted geometric frame satisfies all six
Gauss--Codazzi--Ricci integrability equations `IntegrabilityConds6`. -/
theorem integrabilityConds6_of_geomFrame {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {z : ℝ × ℝ → R41} {f : ℝ × ℝ → ℝ} {n₁ n₂ : ℝ × ℝ → R41}
    (hiso : IsIsotropicTimelikeParam D z f) (hfr : IsAdaptedGeomFrame D z f n₁ n₂)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    IntegrabilityConds6 f (invNu z f n₁) (invLambda1 z f n₁) (invLambda2 z f n₁)
      (invMu1 z f n₂) (invMu2 z f n₂) (invBeta1 f n₁ n₂) (invBeta2 f n₁ n₂) p := by
  have hiso' := hiso
  have hfr' := hfr
  rcases hiso with ⟨hz, hf, hf_pos, _, _, _⟩
  rcases hfr with ⟨hn₁, hn₂, hfr_all, _⟩
  have hfne : ∀ q ∈ D, f q ≠ 0 := fun q hq ↦ ne_of_gt (hf_pos q hq)
  have hfne' : f p ≠ 0 := hfne p hp
  obtain ⟨hν, hlam₁, hm₁, hlam₂, hm₂, hγ₁, hγ₂, hβ₁, hβ₂⟩ :=
    contDiffOn_invariants hD hiso' hfr'
  rw [← isMatrixPDECompatible_genMat_iff
    ((hf.differentiableOn (by simp)).differentiableAt (hD.mem_nhds hp)) hfne'
    ((hγ₁.differentiableOn (by simp)).differentiableAt (hD.mem_nhds hp))
    ((hγ₂.differentiableOn (by simp)).differentiableAt (hD.mem_nhds hp))
    ((hν.differentiableOn (by simp)).differentiableAt (hD.mem_nhds hp))
    ((hlam₁.differentiableOn (by simp)).differentiableAt (hD.mem_nhds hp))
    ((hlam₂.differentiableOn (by simp)).differentiableAt (hD.mem_nhds hp))
    ((hm₁.differentiableOn (by simp)).differentiableAt (hD.mem_nhds hp))
    ((hm₂.differentiableOn (by simp)).differentiableAt (hD.mem_nhds hp))
    ((hβ₁.differentiableOn (by simp)).differentiableAt (hD.mem_nhds hp))
    ((hβ₂.differentiableOn (by simp)).differentiableAt (hD.mem_nhds hp))]
  let A := genMatA f (invNu z f n₁) (invLambda1 z f n₁) (invMu1 z f n₂) (invBeta1 f n₁ n₂)
  let B := genMatB f (invNu z f n₁) (invLambda2 z f n₁) (invMu2 z f n₂) (invBeta2 f n₁ n₂)
  let W : ℝ × ℝ → Frame4 := fun q ↦ ![isotropicUnitX z f q, isotropicUnitY z f q, n₁ q, n₂ q]
  have hW_sm : ContDiffOn ℝ (⊤ : ℕ∞) W D := by
    refine contDiffOn_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact contDiffOn_isotropicUnitX hD hz hf hfne
    · exact contDiffOn_isotropicUnitY hD hz hf hfne
    · exact hn₁
    · exact hn₂
  have hA_sm : ContDiffOn ℝ (⊤ : ℕ∞) A D :=
    contDiffOn_genMatA hD hf hfne hν hlam₁ hm₁ hβ₁
  have hB_sm : ContDiffOn ℝ (⊤ : ℕ∞) B D :=
    contDiffOn_genMatB hD hf hfne hν hlam₂ hm₂ hβ₂
  have hpde_on : ∀ q ∈ D, du W q = frameAction (A q) (W q) ∧
      dv W q = frameAction (B q) (W q) :=
    fun q hq ↦ frame_eq_pde_of_geomFrame hD hiso' hfr' hq
  have hschwarz : du (dv W) p = dv (du W) p := du_dv_eq_dv_du hD hW_sm le_top hp
  have hAp : DifferentiableAt ℝ A p :=
    (hA_sm.differentiableOn (by simp)).differentiableAt (hD.mem_nhds hp)
  have hBp : DifferentiableAt ℝ B p :=
    (hB_sm.differentiableOn (by simp)).differentiableAt (hD.mem_nhds hp)
  have hWp : DifferentiableAt ℝ W p :=
    (hW_sm.differentiableOn (by simp)).differentiableAt (hD.mem_nhds hp)
  have hli : LinearIndependent ℝ (W p) := by
    have h1 := geomFrame_linearIndependent (hfr_all p hp)
    convert h1 using 1
  rw [Fintype.linearIndependent_iff] at hli
  have hAp' := fun a ↦ differentiableAt_pi.mp ((differentiableAt_pi.mp hAp) a)
  have hBp' := fun a ↦ differentiableAt_pi.mp ((differentiableAt_pi.mp hBp) a)
  have hWp' := fun a ↦ differentiableAt_pi.mp ((differentiableAt_pi.mp hWp) a)
  have hduW_eq : ∀ m k, du (fun q ↦ W q m k) p = ∑ j : Fin 4, A p m j * W p j k := fun m k ↦ by
    have h1 : HasDerivAt (fun s ↦ W (s, p.2) m k) (du W p m k) p.1 :=
      (hasDerivAt_pi.mp ((hasDerivAt_pi.mp (hasDerivAt_du hWp)) m)) k
    have h2 : du (fun q ↦ W q m k) p = du W p m k :=
      (du_eq_deriv (hWp' m k)).trans h1.deriv
    rw [h2, (hpde_on p hp).1, frameAction_apply]
  have hdvW_eq : ∀ m k, dv (fun q ↦ W q m k) p = ∑ j : Fin 4, B p m j * W p j k := fun m k ↦ by
    have h1 : HasDerivAt (fun t ↦ W (p.1, t) m k) (dv W p m k) p.2 :=
      (hasDerivAt_pi.mp ((hasDerivAt_pi.mp (hasDerivAt_dv hWp)) m)) k
    have h2 : dv (fun q ↦ W q m k) p = dv W p m k :=
      (dv_eq_deriv (hWp' m k)).trans h1.deriv
    rw [h2, (hpde_on p hp).2, frameAction_apply]
  intro i
  have hzero_vec : ∑ m : Fin 4, (dv (fun q ↦ A q i m) p - du (fun q ↦ B q i m) p +
      ∑ j : Fin 4, (A p i j * B p j m - B p i j * A p j m)) • W p m = 0 := by
    ext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hdvW_sm := contDiffOn_dv hD hW_sm
    have hduW_sm := contDiffOn_du hD hW_sm
    have h1 : HasDerivAt (fun s ↦ dv W (s, p.2) i k) (du (dv W) p i k) p.1 :=
      (hasDerivAt_pi.mp ((hasDerivAt_pi.mp (hasDerivAt_du
        ((hdvW_sm.differentiableOn (by simp)).differentiableAt (hD.mem_nhds hp)))) i)) k
    have h2 : HasDerivAt (fun t ↦ du W (p.1, t) i k) (dv (du W) p i k) p.2 :=
      (hasDerivAt_pi.mp ((hasDerivAt_pi.mp (hasDerivAt_dv
        ((hduW_sm.differentiableOn (by simp)).differentiableAt (hD.mem_nhds hp)))) i)) k
    have h1' : du (fun q ↦ frameAction (B q) (W q) i k) p = du (dv W) p i k := by
      have ha : (fun q ↦ frameAction (B q) (W q) i k) =ᶠ[𝓝 p] fun q ↦ dv W q i k := by
        filter_upwards [hD.mem_nhds hp] with q hq
        rw [(hpde_on q hq).2]
      rw [du_congr_of_eventuallyEq ha]
      exact (du_eq_deriv ((differentiableAt_pi.mp ((differentiableAt_pi.mp
        ((hdvW_sm.differentiableOn (by simp)).differentiableAt (hD.mem_nhds hp))) i)) k)).trans
        h1.deriv
    have h2' : dv (fun q ↦ frameAction (A q) (W q) i k) p = dv (du W) p i k := by
      have ha : (fun q ↦ frameAction (A q) (W q) i k) =ᶠ[𝓝 p] fun q ↦ du W q i k := by
        filter_upwards [hD.mem_nhds hp] with q hq
        rw [(hpde_on q hq).1]
      rw [dv_congr_of_eventuallyEq ha]
      exact (dv_eq_deriv ((differentiableAt_pi.mp ((differentiableAt_pi.mp
        ((hduW_sm.differentiableOn (by simp)).differentiableAt (hD.mem_nhds hp))) i)) k)).trans
        h2.deriv
    have hdu_BW : du (fun q ↦ frameAction (B q) (W q) i k) p =
        ∑ m : Fin 4, (du (fun q ↦ B q i m) p * W p m k +
          B p i m * ∑ j : Fin 4, A p m j * W p j k) := by
      simp_rw [frameAction_apply]
      rw [du_sum Finset.univ (g := fun m q ↦ B q i m * W q m k)
        fun m _ ↦ (hBp' i m).mul (hWp' m k)]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [du_mul (hBp' i m) (hWp' m k), hduW_eq m k]
    have hdv_AW : dv (fun q ↦ frameAction (A q) (W q) i k) p =
        ∑ m : Fin 4, (dv (fun q ↦ A q i m) p * W p m k +
          A p i m * ∑ j : Fin 4, B p m j * W p j k) := by
      simp_rw [frameAction_apply]
      rw [dv_sum Finset.univ (g := fun m q ↦ A q i m * W q m k)
        fun m _ ↦ (hAp' i m).mul (hWp' m k)]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [dv_mul (hAp' i m) (hWp' m k), hdvW_eq m k]
    have hsch : dv (fun q ↦ frameAction (A q) (W q) i k) p -
        du (fun q ↦ frameAction (B q) (W q) i k) p = 0 := by
      rw [h2', h1', hschwarz, sub_self]
    rw [hdv_AW, hdu_BW] at hsch
    have hswap1 : ∑ m : Fin 4, A p i m * ∑ j : Fin 4, B p m j * W p j k =
        ∑ m : Fin 4, (∑ j : Fin 4, A p i j * B p j m) * W p m k := by
      simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    have hswap2 : ∑ m : Fin 4, B p i m * ∑ j : Fin 4, A p m j * W p j k =
        ∑ m : Fin 4, (∑ j : Fin 4, B p i j * A p j m) * W p m k := by
      simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hswap1, hswap2] at hsch
    have h_lhs : ∑ m : Fin 4, (dv (fun q ↦ A q i m) p - du (fun q ↦ B q i m) p +
        ∑ j : Fin 4, (A p i j * B p j m - B p i j * A p j m)) * W p m k =
        (∑ m : Fin 4, dv (fun q ↦ A q i m) p * W p m k +
          ∑ m : Fin 4, (∑ j : Fin 4, A p i j * B p j m) * W p m k) -
        (∑ m : Fin 4, du (fun q ↦ B q i m) p * W p m k +
          ∑ m : Fin 4, (∑ j : Fin 4, B p i j * A p j m) * W p m k) := by
      simp only [add_mul, sub_mul, Finset.sum_mul]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring
    exact h_lhs.trans hsch
  exact hli _ hzero_vec

end IntegrabilityConditions

end Papers.arxiv_2403_06721
