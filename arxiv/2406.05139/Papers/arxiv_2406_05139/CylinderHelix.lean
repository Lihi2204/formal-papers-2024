module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmet Kazan, Mustafa Altın, "A Geometric
   Application of Soliton Surfaces associated with the Betchov-Da Rios Equation using an
   Extended Darboux Frame Field in $E^{4}$", arXiv:2406.05139 (v1),
   https://arxiv.org/abs/2406.05139. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2406_05139.DarbouxFrame

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Cylindrical-Helix Betchov–Da Rios Soliton Surface and Coordinate Projections

This module formalizes under standard Lean axioms the explicit cylindrical-helix Betchov–Da Rios
soliton surface $\Omega(u, v)$ in $\mathbb{R}^4$, its regular elliptic-cylinder ambient
hypersurface $M : (x_0 + x_1)^2 + 2 x_2^2 - 1 = 0$ (as both a regular level set and a global
oriented smooth immersion), its extended Darboux frame $\{T, E, D, N\}$ and constant curvatures
$(\kappa_n, \kappa_g^2, \tau_g^1) = (-1/\sqrt{2}, 0, 1/\sqrt{2})$, the Betchov–Da Rios equation,
and the four 3D coordinate projections from Section 6 of Ahmet Kazan and Mustafa Altın,
arXiv:2406.05139v1.

## Main declarations & source correspondence (Section 6, lines 1557–1661)

* `exampleSoliton`, `exampleHypersurfaceFun`, `exampleHypersurfaceNormal`,
  `fderiv_exampleHypersurfaceFun_eq_inner`, `surjective_fderiv_exampleHypersurfaceFun_of_mem`,
  `exampleCylinderImmersion`, `exampleCylinderLift`,
  `isOrientedHypersurfaceNormalOn_exampleCylinder`.
* `exampleT`, `exampleE`, `exampleD`, `exampleN`, `exampleKappaN`, `exampleKappaG2`,
  `exampleTauG1`, `orthonormal_exampleFrame`, `partialU_exampleSoliton`,
  `partialUU_exampleSoliton`, `partialUUU_exampleSoliton`, `partialV_exampleSoliton`,
  `not_linearIndependent_example_accel`, `linearIndependent_example_jerk`,
  `exampleE_eq_gramSchmidt`, `exampleD_eq_tripleCross4`, `exampleSoliton_isBetchovDaRios`.
* `exampleProjXYZ`, `exampleProjXYW`, `exampleProjXZW`, `exampleProjYZW`,
  `exampleProjXYZ_cylinder_and_unitSpeed`, `contDiff_exampleProjections`.
-/

public section

open Matrix WithLp
open scoped ContDiff Matrix Real RealInnerProductSpace

noncomputable section
namespace Papers.arxiv_2406_05139

/-! ### Private Euclidean calculus and coordinate helpers -/

private lemma sq_sqrt_two : (√2) ^ 2 = 2 := Real.sq_sqrt (by positivity)
private lemma sqrt_two_ne_zero : (√2 : ℝ) ≠ 0 := by positivity
private abbrev cylUnit4 (i : Fin 4) : EuclideanSpace ℝ (Fin 4) := PiLp.single 2 i (1 : ℝ)
private lemma eq_sum_single_fin4 (x₀ x₁ x₂ x₃ : ℝ) :
    (toLp 2 ![x₀, x₁, x₂, x₃] : EuclideanSpace ℝ (Fin 4)) =
      x₀ • PiLp.single 2 0 1 + x₁ • PiLp.single 2 1 1 +
        x₂ • PiLp.single 2 2 1 + x₃ • PiLp.single 2 3 1 := by ext i; fin_cases i <;> simp
private lemma eq_sum_single_fin3 (x₀ x₁ x₂ : ℝ) :
    (toLp 2 ![x₀, x₁, x₂] : EuclideanSpace ℝ (Fin 3)) =
      x₀ • PiLp.single 2 0 1 + x₁ • PiLp.single 2 1 1 + x₂ • PiLp.single 2 2 1 := by
  ext i; fin_cases i <;> simp
private lemma hasDerivAt_toLp_fin4 {f₀ f₁ f₂ f₃ : ℝ → ℝ} {d₀ d₁ d₂ d₃ t : ℝ}
    (h₀ : HasDerivAt f₀ d₀ t) (h₁ : HasDerivAt f₁ d₁ t)
    (h₂ : HasDerivAt f₂ d₂ t) (h₃ : HasDerivAt f₃ d₃ t) :
    HasDerivAt (fun s ↦ (toLp 2 ![f₀ s, f₁ s, f₂ s, f₃ s] : EuclideanSpace ℝ (Fin 4)))
      (toLp 2 ![d₀, d₁, d₂, d₃]) t := by
  rw [funext fun s ↦ eq_sum_single_fin4 (f₀ s) (f₁ s) (f₂ s) (f₃ s), eq_sum_single_fin4]
  exact (((h₀.smul_const _).add (h₁.smul_const _)).add (h₂.smul_const _)).add (h₃.smul_const _)
private lemma hasDerivAt_toLp_fin3 {f₀ f₁ f₂ : ℝ → ℝ} {d₀ d₁ d₂ t : ℝ}
    (h₀ : HasDerivAt f₀ d₀ t) (h₁ : HasDerivAt f₁ d₁ t) (h₂ : HasDerivAt f₂ d₂ t) :
    HasDerivAt (fun s ↦ (toLp 2 ![f₀ s, f₁ s, f₂ s] : EuclideanSpace ℝ (Fin 3)))
      (toLp 2 ![d₀, d₁, d₂]) t := by
  rw [funext fun s ↦ eq_sum_single_fin3 (f₀ s) (f₁ s) (f₂ s), eq_sum_single_fin3]
  exact ((h₀.smul_const _).add (h₁.smul_const _)).add (h₂.smul_const _)
private lemma contDiff_toLp_fin4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₀ f₁ f₂ f₃ : E → ℝ} (h₀ : ContDiff ℝ ∞ f₀) (h₁ : ContDiff ℝ ∞ f₁)
    (h₂ : ContDiff ℝ ∞ f₂) (h₃ : ContDiff ℝ ∞ f₃) :
    ContDiff ℝ ∞ (fun x ↦ (toLp 2 ![f₀ x, f₁ x, f₂ x, f₃ x] : EuclideanSpace ℝ (Fin 4))) := by
  rw [funext fun x ↦ eq_sum_single_fin4 (f₀ x) (f₁ x) (f₂ x) (f₃ x)]
  exact (((h₀.smul contDiff_const).add (h₁.smul contDiff_const)).add
    (h₂.smul contDiff_const)).add (h₃.smul contDiff_const)
private lemma contDiff_toLp_fin3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₀ f₁ f₂ : E → ℝ} (h₀ : ContDiff ℝ ∞ f₀) (h₁ : ContDiff ℝ ∞ f₁) (h₂ : ContDiff ℝ ∞ f₂) :
    ContDiff ℝ ∞ (fun x ↦ (toLp 2 ![f₀ x, f₁ x, f₂ x] : EuclideanSpace ℝ (Fin 3))) := by
  rw [funext fun x ↦ eq_sum_single_fin3 (f₀ x) (f₁ x) (f₂ x)]
  exact ((h₀.smul contDiff_const).add (h₁.smul contDiff_const)).add (h₂.smul contDiff_const)
private lemma contDiff_coord_fin2 (i : Fin 2) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p i) :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) i).contDiff
private lemma contDiff_coord_fin3 (i : Fin 3) :
    ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y i) :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) i).contDiff
private lemma contDiff_coord_fin4 (i : Fin 4) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 4) ↦ x i) :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 4 ↦ ℝ) i).contDiff
private lemma inner_fin4_eq (x y : EuclideanSpace ℝ (Fin 4)) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]; simp only [RCLike.inner_apply, conj_trivial]; ring
private lemma norm_eq_one_of_sq_eq_one {x : EuclideanSpace ℝ (Fin 4)}
    (h : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 1) : ‖x‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg x) zero_le_one).mp
    (by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, h, one_pow])
private lemma norm_fin3_eq_one_of_sq_eq_one {x : EuclideanSpace ℝ (Fin 3)}
    (h : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1) : ‖x‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg x) zero_le_one).mp
    (by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, h, one_pow])
private lemma det3_fn (a b c : Fin 3 → ℝ) :
    Matrix.det ![a, b, c] = a 0 * b 1 * c 2 - a 0 * b 2 * c 1 - a 1 * b 0 * c 2 +
      a 1 * b 2 * c 0 + a 2 * b 0 * c 1 - a 2 * b 1 * c 0 :=
  Matrix.det_fin_three (Matrix.of ![a, b, c])
private lemma partialV_of_u_only {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EuclideanSpace ℝ (Fin 2) → F} (hf : ∀ u v₁ v₂, f (pt2 u v₁) = f (pt2 u v₂))
    (p : EuclideanSpace ℝ (Fin 2)) : partialV f p = 0 := by
  rw [partialV_def, show (fun v ↦ f (pt2 (p 0) v)) = fun _ ↦ f (pt2 (p 0) 0) from
    funext fun v ↦ hf (p 0) v 0, deriv_const]

/-! ### 1. Soliton Surface and Regular Ambient Cylinder Hypersurface -/

/-- The explicit cylindrical-helix Betchov–Da Rios soliton surface in $\mathbb{R}^4$, mapping
$(u, v)$ to $((\cos u - u)/2, (\cos u + u)/2, (\sin u)/\sqrt{2}, v/(2\sqrt{2}))$. -/
def exampleSoliton (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) :=
  toLp 2 ![(Real.cos (p 0) - p 0) / 2, (Real.cos (p 0) + p 0) / 2,
    Real.sin (p 0) / √2, p 1 / (2 * √2)]
section SolitonCoords
variable (p : EuclideanSpace ℝ (Fin 2))
theorem exampleSoliton_def : exampleSoliton p = toLp 2 ![(Real.cos (p 0) - p 0) / 2,
    (Real.cos (p 0) + p 0) / 2, Real.sin (p 0) / √2, p 1 / (2 * √2)] := by rfl
@[simp, grind =] theorem exampleSoliton_zero :
    exampleSoliton p 0 = (Real.cos (p 0) - p 0) / 2 := by rfl
@[simp, grind =] theorem exampleSoliton_one :
    exampleSoliton p 1 = (Real.cos (p 0) + p 0) / 2 := by rfl
@[simp, grind =] theorem exampleSoliton_two : exampleSoliton p 2 = Real.sin (p 0) / √2 := by rfl
@[simp, grind =] theorem exampleSoliton_three : exampleSoliton p 3 = p 1 / (2 * √2) := by rfl
end SolitonCoords
theorem contDiff_exampleSoliton : ContDiff ℝ ∞ exampleSoliton := by
  have hu := contDiff_coord_fin2 0; have hv := contDiff_coord_fin2 1
  exact contDiff_toLp_fin4 (((Real.contDiff_cos.comp hu).sub hu).div_const 2)
    (((Real.contDiff_cos.comp hu).add hu).div_const 2)
    ((Real.contDiff_sin.comp hu).div_const √2) (hv.div_const (2 * √2))

/-- The ambient elliptic-cylinder hypersurface level function
$f(x_0, x_1, x_2, x_3) = (x_0 + x_1)^2 + 2 x_2^2 - 1$ in $\mathbb{R}^4$. -/
def exampleHypersurfaceFun (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (x 0 + x 1) ^ 2 + 2 * x 2 ^ 2 - 1
theorem exampleHypersurfaceFun_def :
    exampleHypersurfaceFun = fun x ↦ (x 0 + x 1) ^ 2 + 2 * x 2 ^ 2 - 1 := by rfl
@[simp, grind =] theorem exampleHypersurfaceFun_apply (x : EuclideanSpace ℝ (Fin 4)) :
    exampleHypersurfaceFun x = (x 0 + x 1) ^ 2 + 2 * x 2 ^ 2 - 1 := by rfl

/-- The ambient unit normal vector field
$\mathcal{N}(x) = \frac{1}{\sqrt{2}}(x_0 + x_1, x_0 + x_1, 2 x_2, 0)$ of the hypersurface
`exampleHypersurfaceFun x = 0`. -/
def exampleHypersurfaceNormal (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  (1 / √2 : ℝ) • toLp 2 ![x 0 + x 1, x 0 + x 1, 2 * x 2, 0]
section HypersurfaceNormalCoords
variable (x : EuclideanSpace ℝ (Fin 4))
theorem exampleHypersurfaceNormal_def : exampleHypersurfaceNormal x =
    (1 / √2 : ℝ) • toLp 2 ![x 0 + x 1, x 0 + x 1, 2 * x 2, 0] := by rfl
@[simp, grind =] theorem exampleHypersurfaceNormal_zero :
    exampleHypersurfaceNormal x 0 = 1 / √2 * (x 0 + x 1) := by rfl
@[simp, grind =] theorem exampleHypersurfaceNormal_one :
    exampleHypersurfaceNormal x 1 = 1 / √2 * (x 0 + x 1) := by rfl
@[simp, grind =] theorem exampleHypersurfaceNormal_two :
    exampleHypersurfaceNormal x 2 = 1 / √2 * (2 * x 2) := by rfl
@[simp, grind =] theorem exampleHypersurfaceNormal_three :
    exampleHypersurfaceNormal x 3 = 0 := by simp [exampleHypersurfaceNormal]
end HypersurfaceNormalCoords
theorem contDiff_exampleHypersurfaceFun : ContDiff ℝ ∞ exampleHypersurfaceFun :=
  ((((contDiff_coord_fin4 0).add (contDiff_coord_fin4 1)).pow 2).add
    (contDiff_const.mul ((contDiff_coord_fin4 2).pow 2))).sub contDiff_const
theorem contDiff_exampleHypersurfaceNormal : ContDiff ℝ ∞ exampleHypersurfaceNormal := by
  have h01 := (contDiff_coord_fin4 0).add (contDiff_coord_fin4 1)
  exact (contDiff_const (c := (1 / √2 : ℝ))).smul (contDiff_toLp_fin4 h01 h01
    (contDiff_const.mul (contDiff_coord_fin4 2)) contDiff_const)
/-- `exampleSoliton` lies identically on the cylinder $(x_0 + x_1)^2 + 2 x_2^2 - 1 = 0$. -/
theorem exampleSoliton_mem_hypersurface (p : EuclideanSpace ℝ (Fin 2)) :
    exampleHypersurfaceFun (exampleSoliton p) = 0 := by
  rw [exampleHypersurfaceFun_apply, exampleSoliton_zero, exampleSoliton_one, exampleSoliton_two,
    div_pow, sq_sqrt_two]; linarith [Real.cos_sq_add_sin_sq (p 0)]
/-- On `exampleHypersurfaceFun x = 0`, `exampleHypersurfaceNormal x` has unit Euclidean norm. -/
theorem norm_exampleHypersurfaceNormal_of_mem {x : EuclideanSpace ℝ (Fin 4)}
    (hx : exampleHypersurfaceFun x = 0) : ‖exampleHypersurfaceNormal x‖ = 1 := by
  apply norm_eq_one_of_sq_eq_one
  rw [exampleHypersurfaceNormal_zero, exampleHypersurfaceNormal_one,
    exampleHypersurfaceNormal_two, exampleHypersurfaceNormal_three]
  have h2 : (1 / √2 : ℝ) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, sq_sqrt_two]
  have hfun : (x 0 + x 1) ^ 2 + 2 * x 2 ^ 2 = 1 := by
    rw [exampleHypersurfaceFun_apply] at hx; linarith
  calc (1 / √2 * (x 0 + x 1)) ^ 2 + (1 / √2 * (x 0 + x 1)) ^ 2 +
        (1 / √2 * (2 * x 2)) ^ 2 + (0 : ℝ) ^ 2
      = (1 / √2) ^ 2 * (2 * ((x 0 + x 1) ^ 2 + 2 * x 2 ^ 2)) := by ring
    _ = 1 := by rw [h2, hfun]; ring
/-- Fréchet derivative identity $df_x(w) = 2\sqrt{2}\,\langle w, \mathcal{N}(x) \rangle$. -/
theorem fderiv_exampleHypersurfaceFun_eq_inner (x w : EuclideanSpace ℝ (Fin 4)) :
    fderiv ℝ exampleHypersurfaceFun x w = 2 * √2 * ⟪w, exampleHypersurfaceNormal x⟫ := by
  let proj (i : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
    PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 4 ↦ ℝ) i
  have hs : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 0 + z 1) (proj 0 + proj 1) x :=
    ((proj 0).hasFDerivAt (x := x)).add ((proj 1).hasFDerivAt (x := x))
  have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 2 * z 2)
      (x 2 • proj 2 + x 2 • proj 2) x :=
    ((proj 2).hasFDerivAt (x := x)).mul ((proj 2).hasFDerivAt (x := x))
  have hf : HasFDerivAt exampleHypersurfaceFun
      (((x 0 + x 1) • (proj 0 + proj 1) + (x 0 + x 1) • (proj 0 + proj 1)) +
        (2 : ℝ) • (x 2 • proj 2 + x 2 • proj 2)) x :=
    (((hs.mul hs).add (h2.const_mul 2)).sub_const 1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ by simp [exampleHypersurfaceFun_apply, sq])
  rw [hf.fderiv, inner_fin4_eq, exampleHypersurfaceNormal_zero, exampleHypersurfaceNormal_one,
    exampleHypersurfaceNormal_two, exampleHypersurfaceNormal_three]
  simp only [add_apply, smul_apply, proj, PiLp.proj_apply, smul_eq_mul]
  field_simp [sqrt_two_ne_zero]; ring
/-- Regular level-set submersion property on `exampleHypersurfaceFun x = 0`. -/
theorem surjective_fderiv_exampleHypersurfaceFun_of_mem {x : EuclideanSpace ℝ (Fin 4)}
    (hx : exampleHypersurfaceFun x = 0) :
    Function.Surjective (fderiv ℝ exampleHypersurfaceFun x) := fun c ↦ by
  refine ⟨(c / (2 * √2)) • exampleHypersurfaceNormal x, ?_⟩
  have hN : ⟪exampleHypersurfaceNormal x, exampleHypersurfaceNormal x⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_exampleHypersurfaceNormal_of_mem hx, one_pow]
  rw [ContinuousLinearMap.map_smul, fderiv_exampleHypersurfaceFun_eq_inner, hN, smul_eq_mul]
  field_simp [sqrt_two_ne_zero]

/-- Smooth global immersion parametrization
$\Phi(\theta, s, w) = ((\cos \theta - s)/2, (\cos \theta + s)/2, (\sin \theta)/\sqrt{2}, w)$ of
the elliptic-cylinder hypersurface in $\mathbb{R}^4$. -/
def exampleCylinderImmersion (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  toLp 2 ![(Real.cos (y 0) - y 1) / 2, (Real.cos (y 0) + y 1) / 2, Real.sin (y 0) / √2, y 2]
section CylinderImmersionCoords
variable (y : EuclideanSpace ℝ (Fin 3))
theorem exampleCylinderImmersion_def : exampleCylinderImmersion y =
    toLp 2 ![(Real.cos (y 0) - y 1) / 2, (Real.cos (y 0) + y 1) / 2,
      Real.sin (y 0) / √2, y 2] := by rfl
@[simp, grind =] theorem exampleCylinderImmersion_zero :
    exampleCylinderImmersion y 0 = (Real.cos (y 0) - y 1) / 2 := by rfl
@[simp, grind =] theorem exampleCylinderImmersion_one :
    exampleCylinderImmersion y 1 = (Real.cos (y 0) + y 1) / 2 := by rfl
@[simp, grind =] theorem exampleCylinderImmersion_two :
    exampleCylinderImmersion y 2 = Real.sin (y 0) / √2 := by rfl
@[simp, grind =] theorem exampleCylinderImmersion_three :
    exampleCylinderImmersion y 3 = y 2 := by rfl
end CylinderImmersionCoords
theorem contDiff_exampleCylinderImmersion : ContDiff ℝ ∞ exampleCylinderImmersion := by
  have h0 := contDiff_coord_fin3 0; have h1 := contDiff_coord_fin3 1
  exact contDiff_toLp_fin4 (((Real.contDiff_cos.comp h0).sub h1).div_const 2)
    (((Real.contDiff_cos.comp h0).add h1).div_const 2)
    ((Real.contDiff_sin.comp h0).div_const √2) (contDiff_coord_fin3 2)
theorem exampleCylinderImmersion_mem_hypersurface (y : EuclideanSpace ℝ (Fin 3)) :
    exampleHypersurfaceFun (exampleCylinderImmersion y) = 0 := by
  rw [exampleHypersurfaceFun_apply, exampleCylinderImmersion_zero, exampleCylinderImmersion_one,
    exampleCylinderImmersion_two, div_pow, sq_sqrt_two]; linarith [Real.cos_sq_add_sin_sq (y 0)]

/-- Smooth parameter lift $\sigma(u, v) = (u, u, v / (2\sqrt{2}))$ of `exampleSoliton` into the
parameter space of `exampleCylinderImmersion`. -/
def exampleCylinderLift (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  toLp 2 ![p 0, p 0, p 1 / (2 * √2)]
section CylinderLiftCoords
variable (p : EuclideanSpace ℝ (Fin 2))
theorem exampleCylinderLift_def :
    exampleCylinderLift p = toLp 2 ![p 0, p 0, p 1 / (2 * √2)] := by rfl
@[simp, grind =] theorem exampleCylinderLift_zero : exampleCylinderLift p 0 = p 0 := by rfl
@[simp, grind =] theorem exampleCylinderLift_one : exampleCylinderLift p 1 = p 0 := by rfl
@[simp, grind =] theorem exampleCylinderLift_two :
    exampleCylinderLift p 2 = p 1 / (2 * √2) := by rfl
@[simp] theorem exampleCylinderImmersion_lift :
    exampleCylinderImmersion (toLp 2 ![p 0, p 0, p 1 / (2 * √2)]) = exampleSoliton p := by
  ext i; fin_cases i <;> rfl
@[simp] theorem exampleCylinderImmersion_comp_lift :
    exampleCylinderImmersion (exampleCylinderLift p) = exampleSoliton p := by
  ext i; fin_cases i <;> rfl
end CylinderLiftCoords
theorem contDiff_exampleCylinderLift : ContDiff ℝ ∞ exampleCylinderLift :=
  contDiff_toLp_fin3 (contDiff_coord_fin2 0) (contDiff_coord_fin2 0)
    ((contDiff_coord_fin2 1).div_const (2 * √2))

/-- Global oriented-hypersurface immersion structure of `exampleCylinderImmersion`. -/
theorem isOrientedHypersurfaceNormalOn_exampleCylinder :
    IsOrientedHypersurfaceNormalOn exampleCylinderImmersion Set.univ
      exampleHypersurfaceNormal := by
  let p3 := fun i : Fin 3 ↦ PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) i
  refine ⟨isOpen_univ, contDiff_exampleCylinderImmersion.contDiffOn, ?_,
    fun _ _ ↦ contDiff_exampleHypersurfaceNormal.contDiffAt,
    fun y _ ↦ norm_exampleHypersurfaceNormal_of_mem (exampleCylinderImmersion_mem_hypersurface y),
    ?_⟩
  · intro y _ w₁ w₂ hw
    have hp (i : Fin 3) := (p3 i).hasFDerivAt (x := y)
    have hdf' : HasFDerivAt exampleCylinderImmersion _ y :=
      (((((((hp 0).cos.sub (hp 1)).const_mul (1 / 2 : ℝ)).smul_const (cylUnit4 0)).fun_add
        ((((hp 0).cos.add (hp 1)).const_mul (1 / 2 : ℝ)).smul_const (cylUnit4 1))).fun_add
        (((hp 0).sin.const_mul (1 / √2 : ℝ)).smul_const (cylUnit4 2))).fun_add
        ((hp 2).smul_const (cylUnit4 3))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ by
          ext i; fin_cases i <;> simp [p3, cylUnit4, div_eq_inv_mul])
    have hv0 : fderiv ℝ exampleCylinderImmersion y (w₁ - w₂) = 0 := by
      rw [ContinuousLinearMap.map_sub, hw, sub_self]
    rw [hdf'.fderiv] at hv0
    set v := w₁ - w₂
    have hc0 : (1 / 2 : ℝ) * (-Real.sin (y 0) * v 0 - v 1) = 0 := by
      simpa [p3, cylUnit4] using congrArg (fun u : EuclideanSpace ℝ (Fin 4) ↦ u 0) hv0
    have hc1 : -(2⁻¹ * (Real.sin (y 0) * v 0)) + 2⁻¹ * v 1 = 0 := by
      simpa [p3, cylUnit4] using congrArg (fun u : EuclideanSpace ℝ (Fin 4) ↦ u 1) hv0
    have hc2 : (1 / √2 : ℝ) * (Real.cos (y 0) * v 0) = 0 := by
      simpa [p3, cylUnit4] using congrArg (fun u : EuclideanSpace ℝ (Fin 4) ↦ u 2) hv0
    have hc3 : v 2 = 0 := by
      simpa [p3, cylUnit4] using congrArg (fun u : EuclideanSpace ℝ (Fin 4) ↦ u 3) hv0
    have hsin : Real.sin (y 0) * v 0 = 0 := by linarith
    have hv1 : v 1 = 0 := by linarith
    have hcos : Real.cos (y 0) * v 0 = 0 :=
      (mul_eq_zero.mp hc2).resolve_left (one_div_ne_zero sqrt_two_ne_zero)
    have hv0_sq : v 0 ^ 2 = 0 := by
      linear_combination -v 0 ^ 2 * Real.sin_sq_add_cos_sq (y 0) +
        (Real.sin (y 0) * v 0) * hsin + (Real.cos (y 0) * v 0) * hcos
    refine sub_eq_zero.mp ?_
    ext i; fin_cases i
    · exact sq_eq_zero_iff.mp hv0_sq
    · exact hv1
    · exact hc3
  · intro y _ w
    have hzero : exampleHypersurfaceFun ∘ exampleCylinderImmersion = fun _ ↦ (0 : ℝ) :=
      funext exampleCylinderImmersion_mem_hypersurface
    have hcomp : fderiv ℝ (exampleHypersurfaceFun ∘ exampleCylinderImmersion) y w = 0 := by
      rw [hzero]; simp
    rw [fderiv_comp y (contDiff_exampleHypersurfaceFun.differentiable (by simp) _)
      (contDiff_exampleCylinderImmersion.differentiable (by simp) y),
      ContinuousLinearMap.comp_apply, fderiv_exampleHypersurfaceFun_eq_inner] at hcomp
    exact (mul_eq_zero.mp hcomp).resolve_left (mul_ne_zero two_ne_zero sqrt_two_ne_zero)

/-! ### 2. Extended Darboux Frame `{exampleT, exampleE, exampleD, exampleN}` and Curvatures -/

/-- Unit tangent vector field $T(u, v)$ of the $u$-parameter curves of `exampleSoliton`. -/
def exampleT (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) :=
  toLp 2 ![(-1 - Real.sin (p 0)) / 2, (1 - Real.sin (p 0)) / 2, Real.cos (p 0) / √2, 0]
/-- First normal-plane extended Darboux vector field $E(u, v)$ along `exampleSoliton`. -/
def exampleE (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) :=
  toLp 2 ![(-1 + Real.sin (p 0)) / 2, (1 + Real.sin (p 0)) / 2, -Real.cos (p 0) / √2, 0]
/-- Ternary-cross-product extended Darboux vector field $D(u, v) = (0, 0, 0, 1)$. -/
def exampleD : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4) := fun _ ↦ toLp 2 ![0, 0, 0, 1]
/-- Hypersurface unit normal vector field $N(u, v)$ along `exampleSoliton`. -/
def exampleN (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) :=
  toLp 2 ![Real.cos (p 0) / √2, Real.cos (p 0) / √2, Real.sin (p 0), 0]
/-- Constant normal curvature $\kappa_n(u, v) = -1/\sqrt{2}$ of `exampleSoliton`. -/
def exampleKappaN : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ -1 / √2
/-- Constant second-order geodesic curvature $\kappa_g^2(u, v) = 0$ of `exampleSoliton`. -/
def exampleKappaG2 : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
/-- Constant first-order geodesic torsion $\tau_g^1(u, v) = 1/\sqrt{2}$ of `exampleSoliton`. -/
def exampleTauG1 : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1 / √2

section FrameCoords
variable (p : EuclideanSpace ℝ (Fin 2))
theorem exampleT_def : exampleT p = toLp 2 ![(-1 - Real.sin (p 0)) / 2,
    (1 - Real.sin (p 0)) / 2, Real.cos (p 0) / √2, 0] := by rfl
@[simp, grind =] theorem exampleT_zero : exampleT p 0 = (-1 - Real.sin (p 0)) / 2 := by rfl
@[simp, grind =] theorem exampleT_one : exampleT p 1 = (1 - Real.sin (p 0)) / 2 := by rfl
@[simp, grind =] theorem exampleT_two : exampleT p 2 = Real.cos (p 0) / √2 := by rfl
@[simp, grind =] theorem exampleT_three : exampleT p 3 = 0 := by rfl
theorem exampleE_def : exampleE p = toLp 2 ![(-1 + Real.sin (p 0)) / 2,
    (1 + Real.sin (p 0)) / 2, -Real.cos (p 0) / √2, 0] := by rfl
@[simp, grind =] theorem exampleE_zero : exampleE p 0 = (-1 + Real.sin (p 0)) / 2 := by rfl
@[simp, grind =] theorem exampleE_one : exampleE p 1 = (1 + Real.sin (p 0)) / 2 := by rfl
@[simp, grind =] theorem exampleE_two : exampleE p 2 = -Real.cos (p 0) / √2 := by rfl
@[simp, grind =] theorem exampleE_three : exampleE p 3 = 0 := by rfl
theorem exampleD_def : exampleD p = toLp 2 ![0, 0, 0, 1] := by rfl
@[simp, grind =] theorem exampleD_zero : exampleD p 0 = 0 := by rfl
@[simp, grind =] theorem exampleD_one : exampleD p 1 = 0 := by rfl
@[simp, grind =] theorem exampleD_two : exampleD p 2 = 0 := by rfl
@[simp, grind =] theorem exampleD_three : exampleD p 3 = 1 := by rfl
theorem exampleN_def :
    exampleN p = toLp 2 ![Real.cos (p 0) / √2, Real.cos (p 0) / √2, Real.sin (p 0), 0] := by rfl
@[simp, grind =] theorem exampleN_zero : exampleN p 0 = Real.cos (p 0) / √2 := by rfl
@[simp, grind =] theorem exampleN_one : exampleN p 1 = Real.cos (p 0) / √2 := by rfl
@[simp, grind =] theorem exampleN_two : exampleN p 2 = Real.sin (p 0) := by rfl
@[simp, grind =] theorem exampleN_three : exampleN p 3 = 0 := by rfl
@[simp, grind =] theorem exampleKappaN_apply : exampleKappaN p = -1 / √2 := by rfl
@[simp, grind =] theorem exampleKappaG2_apply : exampleKappaG2 p = 0 := by rfl
@[simp, grind =] theorem exampleTauG1_apply : exampleTauG1 p = 1 / √2 := by rfl
theorem exampleKappaN_ne_zero : exampleKappaN p ≠ 0 :=
  exampleKappaN_apply p ▸ div_ne_zero (by norm_num) sqrt_two_ne_zero
theorem exampleTauG1_ne_zero : exampleTauG1 p ≠ 0 :=
  exampleTauG1_apply p ▸ div_ne_zero one_ne_zero sqrt_two_ne_zero
end FrameCoords

theorem exampleKappaN_def : exampleKappaN = fun _ ↦ -1 / √2 := by rfl
theorem exampleKappaG2_def : exampleKappaG2 = fun _ ↦ 0 := by rfl
theorem exampleTauG1_def : exampleTauG1 = fun _ ↦ 1 / √2 := by rfl
theorem contDiff_exampleT : ContDiff ℝ ∞ exampleT := by
  have hu := contDiff_coord_fin2 0
  exact contDiff_toLp_fin4 ((contDiff_const.sub (Real.contDiff_sin.comp hu)).div_const 2)
    ((contDiff_const.sub (Real.contDiff_sin.comp hu)).div_const 2)
    ((Real.contDiff_cos.comp hu).div_const √2) contDiff_const
theorem contDiff_exampleE : ContDiff ℝ ∞ exampleE := by
  have hu := contDiff_coord_fin2 0
  exact contDiff_toLp_fin4 ((contDiff_const.add (Real.contDiff_sin.comp hu)).div_const 2)
    ((contDiff_const.add (Real.contDiff_sin.comp hu)).div_const 2)
    ((Real.contDiff_cos.comp hu).neg.div_const √2) contDiff_const
theorem contDiff_exampleD : ContDiff ℝ ∞ exampleD := contDiff_const
theorem contDiff_exampleN : ContDiff ℝ ∞ exampleN := by
  have hu := contDiff_coord_fin2 0
  exact contDiff_toLp_fin4 ((Real.contDiff_cos.comp hu).div_const √2)
    ((Real.contDiff_cos.comp hu).div_const √2) (Real.contDiff_sin.comp hu) contDiff_const

/-- Restricting `exampleHypersurfaceNormal` to `exampleSoliton` recovers `exampleN`. -/
theorem exampleN_eq_hypersurfaceNormal (p : EuclideanSpace ℝ (Fin 2)) :
    exampleN p = exampleHypersurfaceNormal (exampleSoliton p) := by
  ext i; fin_cases i
  · dsimp; rw [exampleN_zero, exampleHypersurfaceNormal_zero, exampleSoliton_zero,
      exampleSoliton_one]; ring
  · dsimp; rw [exampleN_one, exampleHypersurfaceNormal_one, exampleSoliton_zero,
      exampleSoliton_one]; ring
  · dsimp; rw [exampleN_two, exampleHypersurfaceNormal_two, exampleSoliton_two]
    field_simp [sqrt_two_ne_zero]; rw [sq_sqrt_two]
  · simp

section FrameOrthonormal
variable (p : EuclideanSpace ℝ (Fin 2))
@[simp] theorem norm_exampleT : ‖exampleT p‖ = 1 := by
  apply norm_eq_one_of_sq_eq_one
  rw [exampleT_zero, exampleT_one, exampleT_two, exampleT_three]
  have hc : (Real.cos (p 0) / √2) ^ 2 = Real.cos (p 0) ^ 2 / 2 := by rw [div_pow, sq_sqrt_two]
  rw [hc]; linarith [Real.cos_sq_add_sin_sq (p 0)]
@[simp] theorem norm_exampleE : ‖exampleE p‖ = 1 := by
  apply norm_eq_one_of_sq_eq_one
  rw [exampleE_zero, exampleE_one, exampleE_two, exampleE_three]
  have hc : (-Real.cos (p 0) / √2) ^ 2 = Real.cos (p 0) ^ 2 / 2 := by
    rw [div_pow, neg_sq, sq_sqrt_two]
  rw [hc]; linarith [Real.cos_sq_add_sin_sq (p 0)]
@[simp] theorem norm_exampleD : ‖exampleD p‖ = 1 := norm_eq_one_of_sq_eq_one (by simp)
@[simp] theorem norm_exampleN : ‖exampleN p‖ = 1 :=
  exampleN_eq_hypersurfaceNormal p ▸
    norm_exampleHypersurfaceNormal_of_mem (exampleSoliton_mem_hypersurface p)
@[simp] theorem inner_exampleT_exampleE : ⟪exampleT p, exampleE p⟫ = 0 := by
  rw [inner_fin4_eq, exampleT_zero, exampleT_one, exampleT_two, exampleT_three,
    exampleE_zero, exampleE_one, exampleE_two, exampleE_three]
  have hc : Real.cos (p 0) / √2 * (-Real.cos (p 0) / √2) = -Real.cos (p 0) ^ 2 / 2 := by
    rw [show Real.cos (p 0) / √2 * (-Real.cos (p 0) / √2) =
      -(Real.cos (p 0) ^ 2) / (√2) ^ 2 by ring, sq_sqrt_two]
  rw [hc]; linarith [Real.cos_sq_add_sin_sq (p 0)]
@[simp] theorem inner_exampleT_exampleD : ⟪exampleT p, exampleD p⟫ = 0 := by
  rw [inner_fin4_eq]; simp
@[simp] theorem inner_exampleT_exampleN : ⟪exampleT p, exampleN p⟫ = 0 := by
  rw [inner_fin4_eq]; simp; ring
@[simp] theorem inner_exampleE_exampleD : ⟪exampleE p, exampleD p⟫ = 0 := by
  rw [inner_fin4_eq]; simp
@[simp] theorem inner_exampleE_exampleN : ⟪exampleE p, exampleN p⟫ = 0 := by
  rw [inner_fin4_eq]; simp; ring
@[simp] theorem inner_exampleD_exampleN : ⟪exampleD p, exampleN p⟫ = 0 := by
  rw [inner_fin4_eq]; simp
/-- Pointwise `Orthonormal` property of `![exampleT p, exampleE p, exampleD p, exampleN p]`. -/
theorem orthonormal_exampleFrame :
    Orthonormal ℝ ![exampleT p, exampleE p, exampleD p, exampleN p] := by
  refine ⟨fun i ↦ by fin_cases i <;> simp, fun {i j} hij ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals simp [real_inner_comm (exampleT p) (exampleE p),
    real_inner_comm (exampleT p) (exampleD p), real_inner_comm (exampleT p) (exampleN p),
    real_inner_comm (exampleE p) (exampleD p), real_inner_comm (exampleE p) (exampleN p),
    real_inner_comm (exampleD p) (exampleN p)]
end FrameOrthonormal

/-! ### 3. Partial Derivatives, Gram–Schmidt Frame, and Betchov–Da Rios Equation -/

section PartialsAndBDR
variable (p : EuclideanSpace ℝ (Fin 2))
/-- First `u`-partial derivative of `exampleSoliton`: $\Omega_u = T$. -/
theorem partialU_exampleSoliton : partialU exampleSoliton p = exampleT p := by
  rw [partialU_def, exampleT_def]
  exact (hasDerivAt_toLp_fin4
    (((Real.hasDerivAt_cos (p 0)).sub (hasDerivAt_id' (p 0))).div_const 2
      |>.congr_deriv (by ring))
    (((Real.hasDerivAt_cos (p 0)).add (hasDerivAt_id' (p 0))).div_const 2
      |>.congr_deriv (by ring))
    ((Real.hasDerivAt_sin (p 0)).div_const √2)
    (hasDerivAt_const (p 0) (p 1 / (2 * √2)))).deriv
/-- First `u`-partial derivative of `exampleT`: $T_u = (-1/\sqrt{2}) N$. -/
theorem partialU_exampleT : partialU exampleT p = (-1 / √2 : ℝ) • exampleN p := by
  rw [partialU_def]
  have hvec : ((-1 / √2 : ℝ) • exampleN p) =
      toLp 2 ![-Real.cos (p 0) / 2, -Real.cos (p 0) / 2, -Real.sin (p 0) / √2, 0] := by
    ext i; fin_cases i <;> dsimp [exampleN] <;> field_simp [sqrt_two_ne_zero]
    all_goals try rw [sq_sqrt_two]
    all_goals ring
  rw [hvec]
  exact (hasDerivAt_toLp_fin4
    (((hasDerivAt_const (p 0) (-1 : ℝ)).sub (Real.hasDerivAt_sin (p 0))).div_const 2
      |>.congr_deriv (by ring))
    (((hasDerivAt_const (p 0) (1 : ℝ)).sub (Real.hasDerivAt_sin (p 0))).div_const 2
      |>.congr_deriv (by ring))
    ((Real.hasDerivAt_cos (p 0)).div_const √2) (hasDerivAt_const (p 0) 0)).deriv
/-- First `u`-partial derivative of `exampleE`: $E_u = (1/\sqrt{2}) N$. -/
theorem partialU_exampleE : partialU exampleE p = (1 / √2 : ℝ) • exampleN p := by
  rw [partialU_def]
  have hvec : ((1 / √2 : ℝ) • exampleN p) =
      toLp 2 ![Real.cos (p 0) / 2, Real.cos (p 0) / 2, Real.sin (p 0) / √2, 0] := by
    ext i; fin_cases i <;> dsimp [exampleN] <;> field_simp [sqrt_two_ne_zero]
    all_goals try rw [sq_sqrt_two]
    all_goals ring
  rw [hvec]
  exact (hasDerivAt_toLp_fin4
    (((hasDerivAt_const (p 0) (-1 : ℝ)).add (Real.hasDerivAt_sin (p 0))).div_const 2
      |>.congr_deriv (by ring))
    (((hasDerivAt_const (p 0) (1 : ℝ)).add (Real.hasDerivAt_sin (p 0))).div_const 2
      |>.congr_deriv (by ring))
    ((Real.hasDerivAt_cos (p 0)).neg.div_const √2 |>.congr_deriv (by ring))
    (hasDerivAt_const (p 0) 0)).deriv
@[simp] theorem partialU_exampleD : partialU exampleD p = 0 := partialU_const _ p
/-- First `u`-partial derivative of `exampleN`: $N_u = (1/\sqrt{2}) T - (1/\sqrt{2}) E$. -/
theorem partialU_exampleN :
    partialU exampleN p = (1 / √2 : ℝ) • exampleT p - (1 / √2 : ℝ) • exampleE p := by
  rw [partialU_def]
  have hvec : ((1 / √2 : ℝ) • exampleT p - (1 / √2 : ℝ) • exampleE p) =
      toLp 2 ![-Real.sin (p 0) / √2, -Real.sin (p 0) / √2, Real.cos (p 0), 0] := by
    ext i; fin_cases i <;> dsimp [exampleT, exampleE] <;> field_simp [sqrt_two_ne_zero]
    all_goals try rw [sq_sqrt_two]
    all_goals ring
  rw [hvec]
  exact (hasDerivAt_toLp_fin4 ((Real.hasDerivAt_cos (p 0)).div_const √2)
    ((Real.hasDerivAt_cos (p 0)).div_const √2) (Real.hasDerivAt_sin (p 0))
    (hasDerivAt_const (p 0) 0)).deriv
/-- Extended Darboux `u`-derivative equations along `exampleSoliton`. -/
theorem ed2_deriv_u_exampleFrame :
    partialU exampleT p = exampleKappaN p • exampleN p ∧
    partialU exampleE p = exampleKappaG2 p • exampleD p + exampleTauG1 p • exampleN p ∧
    partialU exampleD p = -exampleKappaG2 p • exampleE p ∧
    partialU exampleN p = -exampleKappaN p • exampleT p - exampleTauG1 p • exampleE p := by
  refine ⟨by rw [partialU_exampleT, exampleKappaN_apply],
    by rw [partialU_exampleE, exampleKappaG2_apply, exampleTauG1_apply, zero_smul, zero_add],
    by simp, ?_⟩
  rw [partialU_exampleN, exampleKappaN_apply, exampleTauG1_apply]
  ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
/-- Second `u`-partial derivative of `exampleSoliton`: $\Omega_{uu} = (-1/\sqrt{2}) N$. -/
theorem partialUU_exampleSoliton : partialUU exampleSoliton p = (-1 / √2 : ℝ) • exampleN p := by
  rw [partialUU_def, funext partialU_exampleSoliton, partialU_exampleT]
/-- Third `u`-partial derivative of `exampleSoliton`: $\Omega_{uuu} = (-1/2) T + (1/2) E$. -/
theorem partialUUU_exampleSoliton :
    partialUUU exampleSoliton p = (-1 / 2 : ℝ) • exampleT p + (1 / 2 : ℝ) • exampleE p := by
  rw [partialUUU_def, funext partialUU_exampleSoliton,
    partialU_const_smul (-1 / √2 : ℝ) (contDiff_exampleN.differentiable (by simp) p),
    partialU_exampleN]
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [sqrt_two_ne_zero]; rw [sq_sqrt_two]; ring
/-- First `v`-partial derivative of `exampleSoliton`: $\Omega_v = (1/(2\sqrt{2})) D$. -/
theorem partialV_exampleSoliton :
    partialV exampleSoliton p = (1 / (2 * √2) : ℝ) • exampleD p := by
  rw [partialV_def]
  have hvec : ((1 / (2 * √2) : ℝ) • exampleD p) = toLp 2 ![0, 0, 0, 1 / (2 * √2)] := by
    ext i; fin_cases i <;> simp [exampleD_def]
  rw [hvec]
  exact (hasDerivAt_toLp_fin4 (hasDerivAt_const (p 1) ((Real.cos (p 0) - p 0) / 2))
    (hasDerivAt_const (p 1) ((Real.cos (p 0) + p 0) / 2))
    (hasDerivAt_const (p 1) (Real.sin (p 0) / √2))
    ((hasDerivAt_id' (p 1)).div_const (2 * √2))).deriv
@[simp] theorem partialV_exampleT : partialV exampleT p = 0 :=
  partialV_of_u_only (fun _ _ _ ↦ by ext i; fin_cases i <;> rfl) p
@[simp] theorem partialV_exampleE : partialV exampleE p = 0 :=
  partialV_of_u_only (fun _ _ _ ↦ by ext i; fin_cases i <;> rfl) p
@[simp] theorem partialV_exampleD : partialV exampleD p = 0 := partialV_const _ p
@[simp] theorem partialV_exampleN : partialV exampleN p = 0 :=
  partialV_of_u_only (fun _ _ _ ↦ by ext i; fin_cases i <;> rfl) p
/-- Ternary cross product identity $N \times T \times E = D$ along `exampleSoliton`. -/
@[simp] theorem exampleD_eq_tripleCross4 :
    tripleCross4 (exampleN p) (exampleT p) (exampleE p) = exampleD p := by
  ext i; fin_cases i
  · change Matrix.tripleCross _ _ _ 0 = _; rw [Matrix.tripleCross_zero, det3_fn]; simp
  · change Matrix.tripleCross _ _ _ 1 = _; rw [Matrix.tripleCross_one, det3_fn]; simp
  · change Matrix.tripleCross _ _ _ 2 = _; rw [Matrix.tripleCross_two, det3_fn]; simp
  · change Matrix.tripleCross _ _ _ 3 = exampleD p 3; rw [Matrix.tripleCross_three, det3_fn]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      exampleN_zero, exampleN_one, exampleN_two, exampleT_zero, exampleT_one, exampleT_two,
      exampleE_zero, exampleE_one, exampleE_two, exampleD_three]
    field_simp [sqrt_two_ne_zero]; rw [sq_sqrt_two]; linarith [Real.cos_sq_add_sin_sq (p 0)]
/-- Linear dependence of $\{N, \Omega_u, \Omega_{uu}\}$ at every point of `exampleSoliton`. -/
theorem not_linearIndependent_example_accel :
    ¬ LinearIndependent ℝ
      ![exampleN p, partialU exampleSoliton p, partialUU exampleSoliton p] := by
  rw [← tripleCross4_eq_zero_iff_not_linearIndependent, partialU_exampleSoliton,
    partialUU_exampleSoliton, tripleCross4_smul_right, tripleCross4_self_outer, smul_zero]
/-- Linear independence of $\{N, \Omega_u, \Omega_{uuu}\}$ at every point of `exampleSoliton`. -/
theorem linearIndependent_example_jerk :
    LinearIndependent ℝ
      ![exampleN p, partialU exampleSoliton p, partialUUU exampleSoliton p] := by
  rw [← tripleCross4_ne_zero_iff_linearIndependent, partialU_exampleSoliton,
    partialUUU_exampleSoliton, tripleCross4_add_right, tripleCross4_smul_right,
    tripleCross4_self_right, smul_zero, zero_add, tripleCross4_smul_right,
    exampleD_eq_tripleCross4]
  intro h0; have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 3) h0; simp at h3
/-- Unnormalized Gram–Schmidt residual of $\Omega_{uuu}$ orthogonal to $N$ and $\Omega_u$. -/
theorem gramSchmidtED2Raw_exampleSoliton :
    gramSchmidtED2Raw (exampleN p) (partialU exampleSoliton p) (partialUUU exampleSoliton p) =
      (1 / 2 : ℝ) • exampleE p := by
  rw [gramSchmidtED2Raw_def, partialU_exampleSoliton, partialUUU_exampleSoliton,
    inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_exampleT_exampleN,
    inner_exampleE_exampleN, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, norm_exampleT, real_inner_comm (exampleT p) (exampleE p),
    inner_exampleT_exampleE]
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
/-- Exact Gram–Schmidt identity for `exampleE` from `exampleN`, `partialU`, and `partialUUU`. -/
theorem exampleE_eq_gramSchmidt :
    exampleE p =
      gramSchmidtED2E (exampleN p) (partialU exampleSoliton p) (partialUUU exampleSoliton p) := by
  rw [gramSchmidtED2E_def, gramSchmidtED2Raw_exampleSoliton, norm_smul, norm_exampleE, mul_one,
    Real.norm_of_nonneg (by positivity), smul_smul]; norm_num
/-- Pointwise Betchov–Da Rios PDE identity along `exampleSoliton`. -/
theorem exampleSoliton_betchovDaRios :
    partialV exampleSoliton p =
      tripleCross4 (partialU exampleSoliton p) (partialUU exampleSoliton p)
        (partialUUU exampleSoliton p) := by
  rw [partialV_exampleSoliton, partialU_exampleSoliton, partialUU_exampleSoliton,
    partialUUU_exampleSoliton, tripleCross4_add_right, tripleCross4_smul_mid,
    tripleCross4_smul_right, tripleCross4_self_outer, smul_zero, smul_zero, zero_add,
    tripleCross4_smul_mid, tripleCross4_smul_right, tripleCross4_swap_left,
    exampleD_eq_tripleCross4]
  ext i; simp only [PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]; ring
end PartialsAndBDR

/-- `exampleSoliton` is a global solution of the Betchov–Da Rios equation on `Set.univ`. -/
theorem exampleSoliton_isBetchovDaRios :
    IsBetchovDaRiosSolutionOn exampleSoliton Set.univ :=
  fun p _ ↦ exampleSoliton_betchovDaRios p

/-! ### 4. Three-Dimensional Coordinate Projections -/

/-- Projection of `exampleSoliton` into $xyz$-space (`(x₀, x₁, x₂)`). -/
def exampleProjXYZ (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  toLp 2 ![exampleSoliton p 0, exampleSoliton p 1, exampleSoliton p 2]
/-- Projection of `exampleSoliton` into $xyw$-space (`(x₀, x₁, x₃)`). -/
def exampleProjXYW (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  toLp 2 ![exampleSoliton p 0, exampleSoliton p 1, exampleSoliton p 3]
/-- Projection of `exampleSoliton` into $xzw$-space (`(x₀, x₂, x₃)`). -/
def exampleProjXZW (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  toLp 2 ![exampleSoliton p 0, exampleSoliton p 2, exampleSoliton p 3]
/-- Projection of `exampleSoliton` into $yzw$-space (`(x₁, x₂, x₃)`). -/
def exampleProjYZW (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  toLp 2 ![exampleSoliton p 1, exampleSoliton p 2, exampleSoliton p 3]

section Projections
variable (p : EuclideanSpace ℝ (Fin 2))
theorem exampleProjXYZ_def : exampleProjXYZ p =
    toLp 2 ![exampleSoliton p 0, exampleSoliton p 1, exampleSoliton p 2] := by rfl
theorem exampleProjXYW_def : exampleProjXYW p =
    toLp 2 ![exampleSoliton p 0, exampleSoliton p 1, exampleSoliton p 3] := by rfl
theorem exampleProjXZW_def : exampleProjXZW p =
    toLp 2 ![exampleSoliton p 0, exampleSoliton p 2, exampleSoliton p 3] := by rfl
theorem exampleProjYZW_def : exampleProjYZW p =
    toLp 2 ![exampleSoliton p 1, exampleSoliton p 2, exampleSoliton p 3] := by rfl
@[simp, grind =] theorem exampleProjXYZ_apply :
    exampleProjXYZ p = toLp 2 ![(Real.cos (p 0) - p 0) / 2, (Real.cos (p 0) + p 0) / 2,
      Real.sin (p 0) / √2] := by rfl
@[simp, grind =] theorem exampleProjXYW_apply : exampleProjXYW p =
    toLp 2 ![(Real.cos (p 0) - p 0) / 2, (Real.cos (p 0) + p 0) / 2, p 1 / (2 * √2)] := by rfl
@[simp, grind =] theorem exampleProjXZW_apply :
    exampleProjXZW p = toLp 2 ![(Real.cos (p 0) - p 0) / 2, Real.sin (p 0) / √2,
      p 1 / (2 * √2)] := by rfl
@[simp, grind =] theorem exampleProjYZW_apply :
    exampleProjYZW p = toLp 2 ![(Real.cos (p 0) + p 0) / 2, Real.sin (p 0) / √2,
      p 1 / (2 * √2)] := by rfl
@[simp] theorem partialV_exampleProjXYZ : partialV exampleProjXYZ p = 0 :=
  partialV_of_u_only (fun _ _ _ ↦ by ext i; fin_cases i <;> rfl) p
/-- The $xyz$-projection of `exampleSoliton` lies on $(x + y)^2 + 2 z^2 = 1$ with unit speed. -/
theorem exampleProjXYZ_cylinder_and_unitSpeed :
    (exampleProjXYZ p 0 + exampleProjXYZ p 1) ^ 2 + 2 * exampleProjXYZ p 2 ^ 2 = 1 ∧
      ‖partialU exampleProjXYZ p‖ = 1 := by
  refine ⟨?_, ?_⟩
  · have h := exampleSoliton_mem_hypersurface p
    rw [exampleHypersurfaceFun_apply] at h
    change (exampleSoliton p 0 + exampleSoliton p 1) ^ 2 + 2 * exampleSoliton p 2 ^ 2 = 1
    linarith
  · rw [partialU_def]
    have hd : HasDerivAt (fun s ↦ exampleProjXYZ (pt2 s (p 1)))
        (toLp 2 ![(-1 - Real.sin (p 0)) / 2, (1 - Real.sin (p 0)) / 2, Real.cos (p 0) / √2])
        (p 0) := hasDerivAt_toLp_fin3
      (((Real.hasDerivAt_cos (p 0)).sub (hasDerivAt_id' (p 0))).div_const 2
        |>.congr_deriv (by ring))
      (((Real.hasDerivAt_cos (p 0)).add (hasDerivAt_id' (p 0))).div_const 2
        |>.congr_deriv (by ring))
      ((Real.hasDerivAt_sin (p 0)).div_const √2)
    rw [hd.deriv]; apply norm_fin3_eq_one_of_sq_eq_one
    change ((-1 - Real.sin (p 0)) / 2) ^ 2 + ((1 - Real.sin (p 0)) / 2) ^ 2 +
      (Real.cos (p 0) / √2) ^ 2 = 1
    have hc : (Real.cos (p 0) / √2) ^ 2 = Real.cos (p 0) ^ 2 / 2 := by rw [div_pow, sq_sqrt_two]
    rw [hc]; linarith [Real.cos_sq_add_sin_sq (p 0)]
end Projections

/-- Smoothness (`ContDiff ℝ ∞`) of all four 3D coordinate projections of `exampleSoliton`. -/
theorem contDiff_exampleProjections :
    ContDiff ℝ ∞ exampleProjXYZ ∧ ContDiff ℝ ∞ exampleProjXYW ∧
      ContDiff ℝ ∞ exampleProjXZW ∧ ContDiff ℝ ∞ exampleProjYZW := by
  have hc (i : Fin 4) : ContDiff ℝ ∞ (fun p ↦ exampleSoliton p i) :=
    (contDiff_coord_fin4 i).comp contDiff_exampleSoliton
  exact ⟨contDiff_toLp_fin3 (hc 0) (hc 1) (hc 2), contDiff_toLp_fin3 (hc 0) (hc 1) (hc 3),
    contDiff_toLp_fin3 (hc 0) (hc 2) (hc 3), contDiff_toLp_fin3 (hc 1) (hc 2) (hc 3)⟩

end Papers.arxiv_2406_05139
end
