module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Bryukhov, "Potential Vector Fields
   in $\mathbb R^3$ and $\alpha$-Meridional Mappings of the Second Kind $(\alpha \in \mathbb R)$",
   arXiv:2412.19536v2, https://arxiv.org/abs/2412.19536. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Quaternion
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Preliminaries: Euclidean Spaces, Quaternions, and Differential Operators

This module provides the foundational Euclidean spaces, cylindrical and spherical coordinate
identities, full and reduced quaternion embeddings in $\mathbb{H}$, and canonical coordinate
differential operators for Dmitry Bryukhov, *"Potential Vector Fields in $\mathbb{R}^3$ and
$\alpha$-Meridional Mappings of the Second Kind $(\alpha \in \mathbb{R})$"* (`arXiv:2412.19536v2`,
`Bryukhov-arXiv-15Sep26-3D.tex` Section 2.1, lines 237–341, and Section 2.2, lines 342–393; note
line 275 prints $j u_3$ for $k u_3$, matching conjugation at line 280), under standard Lean
axioms.

## Main declarations

* `SpaceN`, `Vec2`, `Vec3`, `Vec4`, `vec2`, `vec3`, `vec4`, `cylRho`, `cylTheta`, `cylPhi`,
  `cylRho4`, `realArccot`: Euclidean spaces and cylindrical/spherical coordinate functions.
* `quatOfVec4`, `quatImagRho`, `quatImagUnit`, `re_mul_star_quat`, `quatOfVec4_cylindrical_decomp`,
  `reducedQuat`, `vec3OfQuat`, `radialImagUnit`, `IsReducedQuatC1On`, `conjField3`: full and
  reduced quaternion embeddings in $\mathbb{H}$, polar imaginary-unit decompositions ($I^2 = -1$,
  $x = x_0 + I \rho$), reduced quaternion-valued $C^1$-functions on open sets (Definition 1), and
  field conjugation $(V_0, V_1, V_2) \mapsto (V_0, -V_1, -V_2)$.
* `partialDeriv`, `divN`, `div3`, `curl3`, `jacobianMatrix`, `hessianMatrix`: canonical
  differential operators built on `TauCeti.coordinateDeriv`, `TauCeti`'s gradient/Laplacian API,
  and `Mathlib`'s `gradient` and `Laplacian.laplacian`.
-/

public section
noncomputable section

open Matrix Set
open scoped Gradient Quaternion RealInnerProductSpace Topology

namespace Papers.arxiv_2412_19536

/-! ### 1. Euclidean Spaces and Cylindrical/Spherical Coordinates -/

/-- The $n$-dimensional real Euclidean space $\mathbb{R}^n$. -/
abbrev SpaceN (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)
/-- The two-dimensional real Euclidean plane $\mathbb{R}^2$. -/
abbrev Vec2 : Type := EuclideanSpace ℝ (Fin 2)
/-- The three-dimensional real Euclidean space $\mathbb{R}^3 = \{(x_0, x_1, x_2)\}$. -/
abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)
/-- The four-dimensional real Euclidean space $\mathbb{R}^4 = \{(x_0, x_1, x_2, x_3)\}$. -/
abbrev Vec4 : Type := EuclideanSpace ℝ (Fin 4)

private def coordCLM {n : ℕ} (i : Fin n) : SpaceN n →L[ℝ] ℝ := EuclideanSpace.proj i

/-- Explicit coordinate constructor for `Vec2`. -/
@[expose] def vec2 (x₀ x₁ : ℝ) : Vec2 := !₂[x₀, x₁]
/-- Explicit coordinate constructor for `Vec3`. -/
@[expose] def vec3 (x₀ x₁ x₂ : ℝ) : Vec3 := !₂[x₀, x₁, x₂]
/-- Explicit coordinate constructor for `Vec4`. -/
@[expose] def vec4 (x₀ x₁ x₂ x₃ : ℝ) : Vec4 := !₂[x₀, x₁, x₂, x₃]
/-- Zeroth coordinate of `vec2`. -/
@[simp, grind =] theorem vec2_apply_zero (x₀ x₁ : ℝ) : vec2 x₀ x₁ 0 = x₀ := rfl
/-- First coordinate of `vec2`. -/
@[simp, grind =] theorem vec2_apply_one (x₀ x₁ : ℝ) : vec2 x₀ x₁ 1 = x₁ := rfl
/-- Coordinate extensionality for `Vec2`. -/
@[scoped ext] theorem ext_vec2 {x y : Vec2} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i <;> assumption
/-- Zeroth coordinate of `vec3`. -/
@[simp, grind =] theorem vec3_apply_zero (x₀ x₁ x₂ : ℝ) : vec3 x₀ x₁ x₂ 0 = x₀ := rfl
/-- First coordinate of `vec3`. -/
@[simp, grind =] theorem vec3_apply_one (x₀ x₁ x₂ : ℝ) : vec3 x₀ x₁ x₂ 1 = x₁ := rfl
/-- Second coordinate of `vec3`. -/
@[simp, grind =] theorem vec3_apply_two (x₀ x₁ x₂ : ℝ) : vec3 x₀ x₁ x₂ 2 = x₂ := rfl
/-- Coordinate extensionality for `Vec3`. -/
@[scoped ext] theorem ext_vec3 {x y : Vec3} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) :
    x = y := by ext i; fin_cases i <;> assumption
/-- Reconstructing a `Vec3` from its three coordinates. -/
@[simp, grind =] theorem vec3_eta (x : Vec3) : vec3 (x 0) (x 1) (x 2) = x := by ext <;> rfl
/-- The zero vector in `Vec3` via `vec3`. -/
@[simp, grind =] theorem vec3_zero : vec3 0 0 0 = 0 := by ext <;> rfl
/-- Addition of `vec3` triples. -/
@[simp, grind =] theorem vec3_add (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    vec3 a₀ a₁ a₂ + vec3 b₀ b₁ b₂ = vec3 (a₀ + b₀) (a₁ + b₁) (a₂ + b₂) := by ext <;> rfl
/-- Negation of a `vec3` triple. -/
@[simp, grind =] theorem vec3_neg (a₀ a₁ a₂ : ℝ) : -vec3 a₀ a₁ a₂ = vec3 (-a₀) (-a₁) (-a₂) := by
  ext <;> rfl
/-- Scalar multiplication of a `vec3` triple. -/
@[simp, grind =] theorem vec3_smul (c a₀ a₁ a₂ : ℝ) :
    c • vec3 a₀ a₁ a₂ = vec3 (c * a₀) (c * a₁) (c * a₂) := by apply ext_vec3 <;> simp
/-- Euclidean inner product on `Vec3` in coordinates. -/
theorem inner_vec3 (x y : Vec3) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]
/-- Squared Euclidean norm on `Vec3` in coordinates. -/
theorem norm_sq_vec3 (x : Vec3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_vec3]; ring
/-- Zeroth coordinate of `vec4`. -/
@[simp, grind =] theorem vec4_apply_zero (x₀ x₁ x₂ x₃ : ℝ) : vec4 x₀ x₁ x₂ x₃ 0 = x₀ := rfl
/-- First coordinate of `vec4`. -/
@[simp, grind =] theorem vec4_apply_one (x₀ x₁ x₂ x₃ : ℝ) : vec4 x₀ x₁ x₂ x₃ 1 = x₁ := rfl
/-- Second coordinate of `vec4`. -/
@[simp, grind =] theorem vec4_apply_two (x₀ x₁ x₂ x₃ : ℝ) : vec4 x₀ x₁ x₂ x₃ 2 = x₂ := rfl
/-- Third coordinate of `vec4`. -/
@[simp, grind =] theorem vec4_apply_three (x₀ x₁ x₂ x₃ : ℝ) : vec4 x₀ x₁ x₂ x₃ 3 = x₃ := rfl
/-- Coordinate extensionality for `Vec4`. -/
@[scoped ext] theorem ext_vec4 {x y : Vec4} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2)
    (h3 : x 3 = y 3) : x = y := by ext i; fin_cases i <;> assumption
/-- Squared Euclidean norm on `Vec4` in coordinates. -/
theorem norm_sq_vec4 (x : Vec4) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_four]; simp [sq]

/-- Cylindrical radial coordinate $\rho = \sqrt{x_1^2 + x_2^2}$ on $\mathbb{R}^3$. -/
@[expose] def cylRho (x : Vec3) : ℝ := Real.sqrt (x 1 ^ 2 + x 2 ^ 2)
/-- Unfolding lemma for `cylRho`. -/
theorem cylRho_def (x : Vec3) : cylRho x = Real.sqrt (x 1 ^ 2 + x 2 ^ 2) := rfl
/-- Cylindrical radius evaluated on `vec3`. -/
@[simp, grind =] theorem cylRho_vec3 (x₀ x₁ x₂ : ℝ) :
    cylRho (vec3 x₀ x₁ x₂) = Real.sqrt (x₁ ^ 2 + x₂ ^ 2) := rfl
/-- Nonnegativity of the cylindrical radius `cylRho`. -/
theorem cylRho_nonneg (x : Vec3) : 0 ≤ cylRho x := Real.sqrt_nonneg _
/-- Square of the cylindrical radius `cylRho`. -/
@[simp, grind =] theorem cylRho_sq (x : Vec3) : cylRho x ^ 2 = x 1 ^ 2 + x 2 ^ 2 :=
  Real.sq_sqrt (by positivity)
/-- Vanishing of `cylRho` iff `x` lies on the longitudinal $x_0$-axis. -/
theorem cylRho_eq_zero_iff (x : Vec3) : cylRho x = 0 ↔ x 1 = 0 ∧ x 2 = 0 := by
  rw [cylRho_def, Real.sqrt_eq_zero (by positivity)]
  exact ⟨fun h ↦ ⟨by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)],
    by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]⟩, fun ⟨h1, h2⟩ ↦ by simp [h1, h2]⟩
/-- Strict positivity of `cylRho` iff at least one transverse coordinate is nonzero. -/
theorem cylRho_pos_iff (x : Vec3) : 0 < cylRho x ↔ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
  rw [(cylRho_nonneg x).lt_iff_ne', ne_eq, cylRho_eq_zero_iff, not_and_or]
/-- Decomposition $\|x\|^2 = x_0^2 + \rho^2$ on `Vec3`. -/
theorem norm_sq_eq_sq_add_cylRho_sq (x : Vec3) : ‖x‖ ^ 2 = x 0 ^ 2 + cylRho x ^ 2 := by
  rw [norm_sq_vec3, cylRho_sq, add_assoc]

/-- Principal azimuthal angle $\theta = \arccos(x_1 / \rho)$ on $\mathbb{R}^3$. -/
def cylTheta (x : Vec3) : ℝ := Real.arccos (x 1 / cylRho x)
/-- Unfolding lemma for `cylTheta`. -/
theorem cylTheta_def (x : Vec3) : cylTheta x = Real.arccos (x 1 / cylRho x) := by rfl
/-- Polar angle $\varphi = \arccos(x_0 / \|x\|)$ on $\mathbb{R}^3$. -/
@[expose] def cylPhi (x : Vec3) : ℝ := Real.arccos (x 0 / ‖x‖)
/-- Principal inverse cotangent $\mathrm{arccot}(t) = \pi / 2 - \arctan(t) \in (0, \pi)$. -/
@[expose] def realArccot (t : ℝ) : ℝ := Real.pi / 2 - Real.arctan t

private theorem cos_sin_realArccot (t : ℝ) :
    realArccot t ∈ Ioo 0 Real.pi ∧ Real.cos (realArccot t) = t / Real.sqrt (1 + t ^ 2) ∧
      Real.sin (realArccot t) = 1 / Real.sqrt (1 + t ^ 2) := by
  have h := mem_Ioo.mp (Real.arctan_mem_Ioo t)
  exact ⟨⟨by rw [realArccot]; linarith, by rw [realArccot]; linarith⟩,
    by rw [realArccot, Real.cos_pi_div_two_sub, Real.sin_arctan],
    by rw [realArccot, Real.sin_pi_div_two_sub, Real.cos_arctan]⟩

/-- Off the $x_0$-axis, $\varphi = \mathrm{arccot}(x_0 / \rho)$ and $\varphi \in (0, \pi)$. -/
theorem cylPhi_eq_realArccot {x : Vec3} (hx : 0 < cylRho x) :
    cylPhi x = realArccot (x 0 / cylRho x) ∧ cylPhi x ∈ Ioo 0 Real.pi := by
  obtain ⟨hmem, hcos_cot, _⟩ := cos_sin_realArccot (x 0 / cylRho x)
  have h1 : 1 + (x 0 / cylRho x) ^ 2 = (‖x‖ / cylRho x) ^ 2 := by
    rw [div_pow, div_pow, norm_sq_eq_sq_add_cylRho_sq]; field_simp [hx.ne']; ring
  have hcos : Real.cos (realArccot (x 0 / cylRho x)) = x 0 / ‖x‖ := by
    rw [hcos_cot, h1, Real.sqrt_sq (by positivity), div_div_div_cancel_right₀ hx.ne']
  have heq : cylPhi x = realArccot (x 0 / cylRho x) := by
    rw [cylPhi, ← hcos, Real.arccos_cos hmem.1.le hmem.2.le]
  exact ⟨heq, heq ▸ hmem⟩

/-- Cosine of `cylTheta` equals $x_1 / \rho$ whenever $\rho > 0$. -/
theorem cos_cylTheta {x : Vec3} (hx : 0 < cylRho x) : Real.cos (cylTheta x) = x 1 / cylRho x := by
  have habs : |x 1 / cylRho x| ≤ 1 := by
    rw [abs_div, abs_of_pos hx, div_le_one hx, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (x 2)])
  exact Real.cos_arccos (abs_le.mp habs).1 (abs_le.mp habs).2
/-- Sine of `cylTheta` equals $|x_2| / \rho$ whenever $\rho > 0$. -/
theorem sin_cylTheta {x : Vec3} (hx : 0 < cylRho x) :
    Real.sin (cylTheta x) = |x 2| / cylRho x := by
  rw [cylTheta, Real.sin_arccos]
  have h1 : 1 - (x 1 / cylRho x) ^ 2 = (x 2 / cylRho x) ^ 2 := by
    rw [div_pow, div_pow]; have hsq := cylRho_sq x; field_simp [hx.ne']; linarith
  rw [h1, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hx]

/-- Four-dimensional cylindrical radius $\rho = \sqrt{x_1^2 + x_2^2 + x_3^2}$ on $\mathbb{R}^4$. -/
@[expose] def cylRho4 (x : Vec4) : ℝ := Real.sqrt (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)
/-- Square of `cylRho4`. -/
@[simp, grind =] theorem cylRho4_sq (x : Vec4) : cylRho4 x ^ 2 = x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 :=
  Real.sq_sqrt (by positivity)
/-- Positivity of `cylRho4` iff at least one imaginary coordinate is nonzero. -/
theorem cylRho4_pos_iff (x : Vec4) : 0 < cylRho4 x ↔ x 1 ≠ 0 ∨ x 2 ≠ 0 ∨ x 3 ≠ 0 := by
  rw [cylRho4, Real.sqrt_pos]
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra! hc; rcases hc with ⟨h1, h2, h3⟩; simp [h1, h2, h3] at h
  · rintro (h | h | h) <;>
      [have := sq_pos_of_ne_zero h; have := sq_pos_of_ne_zero h; have := sq_pos_of_ne_zero h] <;>
      positivity

/-! ### 2. Full and Reduced Quaternions in $\mathbb{H}$ -/

/-- Quaternion representation $x_0 + i x_1 + j x_2 + k x_3$ of a vector in `Vec4`. -/
@[expose] def quatOfVec4 (x : Vec4) : Quaternion ℝ := ⟨x 0, x 1, x 2, x 3⟩
/-- Unfolding lemma for `quatOfVec4`. -/
theorem quatOfVec4_def (x : Vec4) : quatOfVec4 x = ⟨x 0, x 1, x 2, x 3⟩ := rfl
/-- Norm of the imaginary part $\rho = \sqrt{x_1^2 + x_2^2 + x_3^2}$ of a quaternion. -/
def quatImagRho (q : Quaternion ℝ) : ℝ := Real.sqrt (q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2)
/-- Unfolding lemma for `quatImagRho`. -/
theorem quatImagRho_def (q : Quaternion ℝ) :
    quatImagRho q = Real.sqrt (q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2) := by rfl
/-- Pure imaginary unit quaternion $I = (i x_1 + j x_2 + k x_3) / \rho$ of a quaternion. -/
def quatImagUnit (q : Quaternion ℝ) : Quaternion ℝ :=
  ⟨0, q.imI / quatImagRho q, q.imJ / quatImagRho q, q.imK / quatImagRho q⟩
/-- Unfolding lemma for `quatImagUnit`. -/
theorem quatImagUnit_def (q : Quaternion ℝ) :
    quatImagUnit q =
      ⟨0, q.imI / quatImagRho q, q.imJ / quatImagRho q, q.imK / quatImagRho q⟩ := by rfl
/-- Norm-squared identity $(q \overline{q}).\mathrm{re} = q_0^2 + q_1^2 + q_2^2 + q_3^2$. -/
theorem re_mul_star_quat (q : Quaternion ℝ) :
    (q * star q).re = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by simp [sq]

/-- For any quaternion with positive imaginary radius, $I^2 = -1$ and $q = q_0 + I \rho$. -/
theorem quatImagUnit_sq_and_decomp {q : Quaternion ℝ} (hq : 0 < quatImagRho q) :
    quatImagUnit q ^ 2 = -1 ∧
      q = (q.re : Quaternion ℝ) + quatImagUnit q * (quatImagRho q : Quaternion ℝ) := by
  have hsq : quatImagRho q ^ 2 = q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := Real.sq_sqrt (by positivity)
  refine ⟨?_, by ext <;> simp [quatImagUnit, div_mul_cancel₀ _ hq.ne']⟩
  ext
  · simp [sq, quatImagUnit]; field_simp [hq.ne']; linarith
  · simp [sq, quatImagUnit]; ring
  · simp [sq, quatImagUnit]; ring
  · simp [sq, quatImagUnit]; ring

private theorem abs_div_le_one_and_arccos_mem_Ioo {a b : ℝ} (hb : 0 < b) (hab : a ^ 2 < b ^ 2) :
    |a / b| ≤ 1 ∧ Real.arccos (a / b) ∈ Ioo 0 Real.pi := by
  have hlt : |a / b| < 1 := by
    rw [abs_div, abs_of_pos hb, div_lt_one hb, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hb.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg a) hab
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hlt
  exact ⟨hlt.le, Real.arccos_one ▸ Real.arccos_lt_arccos (by linarith) hhi le_rfl,
    Real.arccos_neg_one ▸ Real.arccos_lt_arccos le_rfl hlo (by linarith)⟩

/-- Four-dimensional cylindrical representation of $x \in \mathbb{R}^4$ when $x_3 > 0$, with polar
angle $\varphi \in (0, \pi)$, azimuthal angle $\theta \in (0, \pi)$, and $\psi \in (0, \pi)$. -/
theorem quatOfVec4_cylindrical_decomp {x : Vec4} (hx3 : 0 < x 3) :
    let ρ := cylRho4 x
    let φ := Real.arccos (x 0 / ‖x‖)
    let θ := Real.arccos (x 1 / ρ)
    let ψ := realArccot (x 2 / x 3)
    φ ∈ Ioo 0 Real.pi ∧ θ ∈ Ioo 0 Real.pi ∧ ψ ∈ Ioo 0 Real.pi ∧
      x 1 = ρ * Real.cos θ ∧ x 2 = ρ * Real.sin θ * Real.cos ψ ∧
      x 3 = ρ * Real.sin θ * Real.sin ψ ∧
      quatOfVec4 x = (x 0 : Quaternion ℝ) +
        (ρ : Quaternion ℝ) * ⟨0, Real.cos θ, Real.sin θ * Real.cos ψ, Real.sin θ * Real.sin ψ⟩ := by
  intro ρ φ θ ψ
  have hρ_pos : 0 < ρ := (cylRho4_pos_iff x).mpr (Or.inr (Or.inr hx3.ne'))
  have hnorm_pos : 0 < ‖x‖ := by
    have hsq : 0 < ‖x‖ ^ 2 := by rw [norm_sq_vec4]; have := sq_pos_of_pos hx3; positivity
    nlinarith [norm_nonneg x]
  obtain ⟨_, hφ_mem⟩ := abs_div_le_one_and_arccos_mem_Ioo (a := x 0) hnorm_pos (by
    rw [norm_sq_vec4]; have := sq_pos_of_pos hx3; linarith [sq_nonneg (x 1), sq_nonneg (x 2)])
  obtain ⟨habs1, hθ_mem⟩ := abs_div_le_one_and_arccos_mem_Ioo (a := x 1) hρ_pos (by
    rw [cylRho4_sq]; have := sq_pos_of_pos hx3; linarith [sq_nonneg (x 2)])
  have h23_pos : 0 < Real.sqrt (x 2 ^ 2 + x 3 ^ 2) :=
    Real.sqrt_pos.mpr (by have := sq_pos_of_pos hx3; positivity)
  have hcosθ : Real.cos θ = x 1 / ρ := Real.cos_arccos (abs_le.mp habs1).1 (abs_le.mp habs1).2
  have hsinθ : Real.sin θ = Real.sqrt (x 2 ^ 2 + x 3 ^ 2) / ρ := by
    rw [Real.sin_arccos]
    have hsub : 1 - (x 1 / ρ) ^ 2 = (Real.sqrt (x 2 ^ 2 + x 3 ^ 2) / ρ) ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt (by positivity), cylRho4_sq]; field_simp [hρ_pos.ne']; ring
    rw [hsub, Real.sqrt_sq (by positivity)]
  obtain ⟨hψ_mem, hcosψ, hsinψ⟩ := cos_sin_realArccot (x 2 / x 3)
  have hsqrt_psi : Real.sqrt (1 + (x 2 / x 3) ^ 2) = Real.sqrt (x 2 ^ 2 + x 3 ^ 2) / x 3 := by
    have h1 : 1 + (x 2 / x 3) ^ 2 = (Real.sqrt (x 2 ^ 2 + x 3 ^ 2) / x 3) ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt (by positivity)]; field_simp [hx3.ne']; ring
    rw [h1, Real.sqrt_sq (by positivity)]
  have hx1 : x 1 = ρ * Real.cos θ := by rw [hcosθ, mul_div_cancel₀ _ hρ_pos.ne']
  have hx2 : x 2 = ρ * Real.sin θ * Real.cos ψ := by
    rw [hsinθ, hcosψ, hsqrt_psi]; field_simp [hρ_pos.ne', h23_pos.ne', hx3.ne']
  have hx3' : x 3 = ρ * Real.sin θ * Real.sin ψ := by
    rw [hsinθ, hsinψ, hsqrt_psi]; field_simp [hρ_pos.ne', h23_pos.ne', hx3.ne']
  refine ⟨hφ_mem, hθ_mem, hψ_mem, hx1, hx2, hx3', ?_⟩
  ext <;> simp [quatOfVec4] <;> linarith

/-- Reduced quaternion embedding $x_0 + i x_1 + j x_2 \in \mathbb{H}$ of $x \in \mathbb{R}^3$. -/
@[expose] def reducedQuat (x : Vec3) : Quaternion ℝ := ⟨x 0, x 1, x 2, 0⟩
/-- Real part of `reducedQuat`. -/
@[simp, grind =] theorem reducedQuat_re (x : Vec3) : (reducedQuat x).re = x 0 := rfl
/-- First imaginary component of `reducedQuat`. -/
@[simp, grind =] theorem reducedQuat_imI (x : Vec3) : (reducedQuat x).imI = x 1 := rfl
/-- Second imaginary component of `reducedQuat`. -/
@[simp, grind =] theorem reducedQuat_imJ (x : Vec3) : (reducedQuat x).imJ = x 2 := rfl
/-- Vanishing $k$-component of `reducedQuat`. -/
@[simp, grind =] theorem reducedQuat_imK (x : Vec3) : (reducedQuat x).imK = 0 := rfl
/-- Projection from $\mathbb{H}$ onto `Vec3` forgetting the $k$-component. -/
@[expose] def vec3OfQuat (q : Quaternion ℝ) : Vec3 := vec3 q.re q.imI q.imJ
/-- Unfolding lemma for `reducedQuat`. -/
theorem reducedQuat_def (x : Vec3) : reducedQuat x = ⟨x 0, x 1, x 2, 0⟩ := rfl
/-- Unfolding lemma for `vec3OfQuat`. -/
theorem vec3OfQuat_def (q : Quaternion ℝ) : vec3OfQuat q = vec3 q.re q.imI q.imJ := rfl
/-- Zeroth component of `vec3OfQuat`. -/
@[simp, grind =] theorem vec3OfQuat_apply_zero (q : Quaternion ℝ) : vec3OfQuat q 0 = q.re := rfl
/-- First component of `vec3OfQuat`. -/
@[simp, grind =] theorem vec3OfQuat_apply_one (q : Quaternion ℝ) : vec3OfQuat q 1 = q.imI := rfl
/-- Second component of `vec3OfQuat`. -/
@[simp, grind =] theorem vec3OfQuat_apply_two (q : Quaternion ℝ) : vec3OfQuat q 2 = q.imJ := rfl
/-- Left inverse property `vec3OfQuat (reducedQuat x) = x`. -/
@[simp, grind =] theorem vec3OfQuat_reducedQuat (x : Vec3) : vec3OfQuat (reducedQuat x) = x := by
  ext <;> rfl
/-- Right inverse property `reducedQuat (vec3OfQuat q) = q` when `q.imK = 0`. -/
theorem reducedQuat_vec3OfQuat {q : Quaternion ℝ} (hq : q.imK = 0) :
    reducedQuat (vec3OfQuat q) = q := by ext <;> simp [reducedQuat, vec3OfQuat, hq]
/-- Quaternion conjugate of a reduced quaternion. -/
@[simp, grind =] theorem star_reducedQuat (x : Vec3) :
    star (reducedQuat x) = ⟨x 0, -x 1, -x 2, 0⟩ := by ext <;> simp [reducedQuat]
/-- Norm-squared identity $(x \overline{x}).\mathrm{re} = x_0^2 + x_1^2 + x_2^2$. -/
theorem re_reducedQuat_mul_star (x : Vec3) :
    (reducedQuat x * star (reducedQuat x)).re = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [re_mul_star_quat]; simp
/-- Norm preservation `‖reducedQuat x‖ = ‖x‖`. -/
@[simp, grind =] theorem norm_reducedQuat (x : Vec3) : ‖reducedQuat x‖ = ‖x‖ := by
  have hsq : ‖reducedQuat x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, ← Quaternion.inner_self, Quaternion.inner_def,
      re_reducedQuat_mul_star, norm_sq_vec3]
  nlinarith [norm_nonneg (reducedQuat x), norm_nonneg x]

private def reducedQuatCLM : Vec3 →L[ℝ] Quaternion ℝ :=
  LinearMap.mkContinuous
    { toFun := reducedQuat
      map_add' := fun x y ↦ by ext <;> simp [reducedQuat]
      map_smul' := fun c x ↦ by ext <;> simp [reducedQuat] }
    1 (fun x ↦ by change ‖reducedQuat x‖ ≤ 1 * ‖x‖; simp [norm_reducedQuat])

private def vec3OfQuatCLM : Quaternion ℝ →L[ℝ] Vec3 :=
  LinearMap.mkContinuous
    { toFun := vec3OfQuat
      map_add' := fun p q ↦ by ext <;> simp [vec3OfQuat]
      map_smul' := fun c q ↦ by ext <;> simp [vec3OfQuat] }
    1 (fun q ↦ by
      change ‖vec3OfQuat q‖ ≤ 1 * ‖q‖
      have hle : ‖vec3OfQuat q‖ ^ 2 ≤ ‖q‖ ^ 2 := by
        rw [norm_sq_vec3, sq (‖q‖), ← Quaternion.normSq_eq_norm_mul_self,
          ← Quaternion.inner_self, Quaternion.inner_def, re_mul_star_quat]
        simp only [vec3OfQuat, vec3_apply_zero, vec3_apply_one, vec3_apply_two]
        linarith [sq_nonneg q.imK]
      rw [one_mul]; nlinarith [norm_nonneg (vec3OfQuat q), norm_nonneg q])

/-- Radial imaginary unit $I(x) = (i x_1 + j x_2) / \rho$ for reduced quaternions. -/
@[expose] def radialImagUnit (x : Vec3) : Quaternion ℝ := ⟨0, x 1 / cylRho x, x 2 / cylRho x, 0⟩
/-- Unfolding lemma for `radialImagUnit`. -/
theorem radialImagUnit_def (x : Vec3) :
    radialImagUnit x = ⟨0, x 1 / cylRho x, x 2 / cylRho x, 0⟩ := rfl
/-- Real part of `radialImagUnit`. -/
@[simp, grind =] theorem radialImagUnit_re (x : Vec3) : (radialImagUnit x).re = 0 := rfl
/-- `i`-component of `radialImagUnit`. -/
@[simp, grind =] theorem radialImagUnit_imI (x : Vec3) :
    (radialImagUnit x).imI = x 1 / cylRho x := rfl
/-- `j`-component of `radialImagUnit`. -/
@[simp, grind =] theorem radialImagUnit_imJ (x : Vec3) :
    (radialImagUnit x).imJ = x 2 / cylRho x := rfl
/-- `k`-component of `radialImagUnit`. -/
@[simp, grind =] theorem radialImagUnit_imK (x : Vec3) : (radialImagUnit x).imK = 0 := rfl
/-- Conjugate of `radialImagUnit` is its negation. -/
@[simp, grind =] theorem star_radialImagUnit (x : Vec3) :
    star (radialImagUnit x) = -radialImagUnit x := by ext <;> simp [radialImagUnit]
/-- Square identity $I(x)^2 = -1$ off the $x_0$-axis ($\rho > 0$). -/
theorem radialImagUnit_sq {x : Vec3} (hx : 0 < cylRho x) : radialImagUnit x ^ 2 = -1 := by
  have hρ : quatImagRho (reducedQuat x) = cylRho x := by simp [quatImagRho, cylRho]
  have heq : radialImagUnit x = quatImagUnit (reducedQuat x) := by
    ext <;> simp [radialImagUnit, quatImagUnit, hρ]
  rw [heq]; exact (quatImagUnit_sq_and_decomp (hρ.symm ▸ hx)).1
/-- Polar decomposition $x = x_0 + I(x) \rho$ for reduced quaternions when $\rho > 0$. -/
theorem reducedQuat_eq_re_add_radialImagUnit {x : Vec3} (hx : 0 < cylRho x) :
    reducedQuat x = (x 0 : Quaternion ℝ) + radialImagUnit x * (cylRho x : Quaternion ℝ) := by
  ext <;> simp [reducedQuat, radialImagUnit, div_mul_cancel₀ _ hx.ne']

/-- Cylindrical decomposition $x = x_0 + \rho (i \cos \theta + j \sin \theta)$ for reduced
quaternions off the $x_0$-axis, with $\theta \in [0, 2\pi]$. -/
theorem exists_cylAngle_reducedQuat {x : Vec3} (hx : 0 < cylRho x) :
    ∃ θ ∈ Icc 0 (2 * Real.pi), x 1 = cylRho x * Real.cos θ ∧ x 2 = cylRho x * Real.sin θ ∧
      reducedQuat x =
        (x 0 : Quaternion ℝ) + (cylRho x : Quaternion ℝ) * ⟨0, Real.cos θ, Real.sin θ, 0⟩ := by
  have htheta_mem : cylTheta x ∈ Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  by_cases hx2 : 0 ≤ x 2
  · have hx1 : x 1 = cylRho x * Real.cos (cylTheta x) := by
      rw [cos_cylTheta hx, mul_div_cancel₀ _ hx.ne']
    have hx2' : x 2 = cylRho x * Real.sin (cylTheta x) := by
      rw [sin_cylTheta hx, abs_of_nonneg hx2, mul_div_cancel₀ _ hx.ne']
    refine ⟨cylTheta x, ⟨htheta_mem.1, by linarith [Real.pi_pos, htheta_mem.2]⟩, hx1, hx2', ?_⟩
    change (⟨x 0, x 1, x 2, 0⟩ : Quaternion ℝ) = _; rw [hx1, hx2']; ext <;> simp
  · push Not at hx2
    have hx1 : x 1 = cylRho x * Real.cos (2 * Real.pi - cylTheta x) := by
      rw [Real.cos_two_pi_sub, cos_cylTheta hx, mul_div_cancel₀ _ hx.ne']
    have hx2' : x 2 = cylRho x * Real.sin (2 * Real.pi - cylTheta x) := by
      rw [Real.sin_two_pi_sub, sin_cylTheta hx, abs_of_neg hx2]; field_simp [hx.ne']
    refine ⟨2 * Real.pi - cylTheta x,
      ⟨by linarith [Real.pi_pos, htheta_mem.2], by linarith [htheta_mem.1]⟩, hx1, hx2', ?_⟩
    change (⟨x 0, x 1, x 2, 0⟩ : Quaternion ℝ) = _; rw [hx1, hx2']; ext <;> simp

/-- Reduced quaternion-valued $C^1$-function on an open set $\Omega \subset \mathbb{R}^3$. -/
def IsReducedQuatC1On (u : Vec3 → Quaternion ℝ) (Ω : Set Vec3) : Prop :=
  IsOpen Ω ∧ (∀ x ∈ Ω, (u x).imK = 0) ∧ ContDiffOn ℝ 1 u Ω
/-- Equivalence between `IsReducedQuatC1On u Ω` and $u(x) = \mathrm{reducedQuat}(v(x))$ on open
$\Omega$ for a $C^1$ vector field $v : \mathbb{R}^3 \to \mathbb{R}^3$. -/
theorem isReducedQuatC1On_iff_exists_vec3 (u : Vec3 → Quaternion ℝ) (Ω : Set Vec3) :
    IsReducedQuatC1On u Ω ↔
      IsOpen Ω ∧ ∃ v : Vec3 → Vec3, ContDiffOn ℝ 1 v Ω ∧ ∀ x ∈ Ω, u x = reducedQuat (v x) :=
  ⟨fun ⟨hΩ, himK, hu⟩ ↦ ⟨hΩ, fun x ↦ vec3OfQuat (u x),
    (vec3OfQuatCLM.contDiff.comp_contDiffOn hu).congr (fun _ _ ↦ rfl),
    fun x hx ↦ (reducedQuat_vec3OfQuat (himK x hx)).symm⟩,
   fun ⟨hΩ, v, hv, huv⟩ ↦ ⟨hΩ, fun x hx ↦ by simp [huv x hx],
    (reducedQuatCLM.contDiff.comp_contDiffOn hv).congr fun x hx ↦ huv x hx⟩⟩

/-- Sign-conjugation map $(V_0, V_1, V_2) \mapsto (V_0, -V_1, -V_2)$ on 3D vector fields. -/
@[expose] def conjField3 (V : Vec3 → Vec3) (x : Vec3) : Vec3 := vec3 (V x 0) (-V x 1) (-V x 2)
/-- Zeroth component of `conjField3`. -/
@[simp, grind =] theorem conjField3_apply_zero (V : Vec3 → Vec3) (x : Vec3) :
    conjField3 V x 0 = V x 0 := rfl
/-- First component of `conjField3`. -/
@[simp, grind =] theorem conjField3_apply_one (V : Vec3 → Vec3) (x : Vec3) :
    conjField3 V x 1 = -V x 1 := rfl
/-- Second component of `conjField3`. -/
@[simp, grind =] theorem conjField3_apply_two (V : Vec3 → Vec3) (x : Vec3) :
    conjField3 V x 2 = -V x 2 := rfl
/-- Involution property `conjField3 (conjField3 V) = V`. -/
@[simp, grind =] theorem conjField3_conjField3 (V : Vec3 → Vec3) :
    conjField3 (conjField3 V) = V := by funext x; ext <;> simp
/-- Reduced quaternion of `conjField3 V x` is `star (reducedQuat (V x))`. -/
@[simp, grind =] theorem reducedQuat_conjField3 (V : Vec3 → Vec3) (x : Vec3) :
    reducedQuat (conjField3 V x) = star (reducedQuat (V x)) := by ext <;> simp [reducedQuat]

/-! ### 3. Canonical Differential Operators: Partial Derivatives, Gradient, Laplacian, Div, Curl -/

/-- Coordinate partial derivative $\partial f / \partial x_i$ on `SpaceN n`. -/
@[expose] def partialDeriv {n : ℕ} (i : Fin n) (f : SpaceN n → ℝ) (x : SpaceN n) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)
/-- Unfolding lemma for `partialDeriv`. -/
theorem partialDeriv_def {n : ℕ} (i : Fin n) (f : SpaceN n → ℝ) (x : SpaceN n) :
    partialDeriv i f x = fderiv ℝ f x (EuclideanSpace.single i 1) := rfl
/-- Equivalence with `TauCeti.coordinateDeriv [i]`. -/
theorem partialDeriv_eq_coordinateDeriv {n : ℕ} (i : Fin n) (f : SpaceN n → ℝ) (x : SpaceN n) :
    partialDeriv i f x = TauCeti.coordinateDeriv [i] f x := by
  rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]; rfl
/-- Partial derivative of a constant function is zero. -/
@[scoped simp] theorem partialDeriv_const {n : ℕ} (i : Fin n) (c : ℝ) (x : SpaceN n) :
    partialDeriv i (fun _ ↦ c) x = 0 := by
  simp [partialDeriv_def, show (fun _ : SpaceN n ↦ c) = Function.const (SpaceN n) c from rfl]
/-- Partial derivative of the $j$-th coordinate projection with respect to $x_i$. -/
theorem partialDeriv_coord {n : ℕ} (i j : Fin n) (x : SpaceN n) :
    partialDeriv i (fun y : SpaceN n ↦ y j) x = if j = i then 1 else 0 := by
  have hclm : HasFDerivAt (fun y : SpaceN n ↦ y j) (coordCLM j) x := (coordCLM j).hasFDerivAt
  rw [partialDeriv_def, hclm.fderiv]
  simp [coordCLM, EuclideanSpace.proj, PiLp.single_apply, eq_comm]
/-- Partial derivative $\partial x_i / \partial x_i = 1$. -/
@[scoped simp, scoped grind =] theorem partialDeriv_coord_same {n : ℕ} (i : Fin n) (x : SpaceN n) :
    partialDeriv i (fun y : SpaceN n ↦ y i) x = 1 := by simp [partialDeriv_coord]
/-- Partial derivative $\partial x_j / \partial x_i = 0$ for $j \ne i$. -/
theorem partialDeriv_coord_ne {n : ℕ} {i j : Fin n} (h : j ≠ i) (x : SpaceN n) :
    partialDeriv i (fun y : SpaceN n ↦ y j) x = 0 := by simp [partialDeriv_coord, h]
/-- Local congruence of `partialDeriv` on a neighborhood. -/
theorem partialDeriv_congr_nhds {n : ℕ} (i : Fin n) {f₁ f₂ : SpaceN n → ℝ} {x : SpaceN n}
    (h : f₁ =ᶠ[𝓝 x] f₂) : partialDeriv i f₁ x = partialDeriv i f₂ x := by
  rw [partialDeriv_def, partialDeriv_def, h.fderiv_eq]
/-- Negation rule for `partialDeriv`. -/
theorem partialDeriv_neg {n : ℕ} (i : Fin n) (f : SpaceN n → ℝ) (x : SpaceN n) :
    partialDeriv i (fun y ↦ -f y) x = -partialDeriv i f x := by
  rw [partialDeriv_def, partialDeriv_def, show (fun y ↦ -f y) = -f from rfl, fderiv_neg,
    neg_apply]
/-- Addition rule for `partialDeriv`. -/
theorem partialDeriv_add {n : ℕ} (i : Fin n) {f g : SpaceN n → ℝ} {x : SpaceN n}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y ↦ f y + g y) x = partialDeriv i f x + partialDeriv i g x := by
  rw [partialDeriv_def, partialDeriv_def, partialDeriv_def,
    show (fun y ↦ f y + g y) = f + g from rfl, fderiv_add hf hg, add_apply]
/-- Subtraction rule for `partialDeriv`. -/
theorem partialDeriv_sub {n : ℕ} (i : Fin n) {f g : SpaceN n → ℝ} {x : SpaceN n}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y ↦ f y - g y) x = partialDeriv i f x - partialDeriv i g x := by
  rw [partialDeriv_def, partialDeriv_def, partialDeriv_def,
    show (fun y ↦ f y - g y) = f - g from rfl, fderiv_sub hf hg, sub_apply]
/-- Constant scalar multiple rule for `partialDeriv`. -/
theorem partialDeriv_const_mul {n : ℕ} (i : Fin n) (c : ℝ) {f : SpaceN n → ℝ} {x : SpaceN n}
    (hf : DifferentiableAt ℝ f x) :
    partialDeriv i (fun y ↦ c * f y) x = c * partialDeriv i f x := by
  rw [partialDeriv_def, partialDeriv_def, show (fun y ↦ c * f y) = c • f from rfl,
    fderiv_const_smul hf, smul_apply, smul_eq_mul]
/-- Leibniz product rule for `partialDeriv`. -/
theorem partialDeriv_mul {n : ℕ} (i : Fin n) {f g : SpaceN n → ℝ} {x : SpaceN n}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y ↦ f y * g y) x =
      partialDeriv i f x * g x + f x * partialDeriv i g x := by
  have h := hf.hasFDerivAt.fun_mul hg.hasFDerivAt
  rw [partialDeriv_def, h.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, partialDeriv_def]
  ring
/-- Quotient rule for `partialDeriv`. -/
theorem partialDeriv_div {n : ℕ} (i : Fin n) {f g : SpaceN n → ℝ} {x : SpaceN n}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hgz : g x ≠ 0) :
    partialDeriv i (fun y ↦ f y / g y) x =
      (partialDeriv i f x * g x - f x * partialDeriv i g x) / g x ^ 2 := by
  have hinv : HasFDerivAt (fun y ↦ (g y)⁻¹) (-(g x ^ 2)⁻¹ • fderiv ℝ g x) x :=
    (hasDerivAt_inv hgz).comp_hasFDerivAt x hg.hasFDerivAt
  have hdiv : HasFDerivAt (fun y ↦ f y * (g y)⁻¹)
      (f x • -(g x ^ 2)⁻¹ • fderiv ℝ g x + (g x)⁻¹ • fderiv ℝ f x) x := hf.hasFDerivAt.mul hinv
  simp only [div_eq_mul_inv]; rw [partialDeriv_def, hdiv.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, partialDeriv_def]; field_simp [hgz]; ring
/-- Scalar chain rule for `partialDeriv` of $g \circ f$. -/
theorem partialDeriv_comp_real {n : ℕ} (i : Fin n) {g : ℝ → ℝ} {f : SpaceN n → ℝ} {x : SpaceN n}
    (hg : DifferentiableAt ℝ g (f x)) (hf : DifferentiableAt ℝ f x) :
    partialDeriv i (fun y ↦ g (f y)) x = deriv g (f x) * partialDeriv i f x := by
  have h : HasFDerivAt (fun y ↦ g (f y)) (deriv g (f x) • fderiv ℝ f x) x :=
    hg.hasDerivAt.comp_hasFDerivAt x hf.hasFDerivAt
  rw [partialDeriv_def, h.fderiv]; simp [partialDeriv_def]
/-- The $i$-th coordinate of `gradient f x` equals `partialDeriv i f x`. -/
@[scoped simp, scoped grind =] theorem gradient_apply_eq_partialDeriv {n : ℕ} (f : SpaceN n → ℝ)
    (x : SpaceN n) (i : Fin n) : gradient f x i = partialDeriv i f x := by
  have h1 : gradient f x i = inner ℝ (EuclideanSpace.single i (1 : ℝ)) (gradient f x) := by
    rw [EuclideanSpace.inner_single_left]; simp
  rw [h1, real_inner_comm, TauCeti.gradient_eq_toDual_symm_comp_fderiv, Function.comp_apply,
    InnerProductSpace.toDual_symm_apply, partialDeriv_def]
/-- Negation commutes with `gradient` ($+ \nabla h$ vs $- \nabla(-h)$). -/
theorem gradient_neg {n : ℕ} (h : SpaceN n → ℝ) (x : SpaceN n) :
    gradient (-h) x = -gradient h x := by
  ext i; simp only [PiLp.neg_apply, gradient_apply_eq_partialDeriv]; exact partialDeriv_neg i h x
private lemma partialDeriv_partialDeriv_eq_fderiv2 {n : ℕ} {f : SpaceN n → ℝ} {x : SpaceN n}
    (hf : ContDiffAt ℝ 2 f x) (i j : Fin n) :
    partialDeriv i (partialDeriv j f) x =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  have hfd1 : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (le_refl (1 + 1 : WithTop ℕ∞))
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x := hfd1.differentiableAt one_ne_zero
  let ev : (SpaceN n →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)
  have hcomp : HasFDerivAt (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1))
      (ev.comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    ev.hasFDerivAt.comp x hfd.hasFDerivAt
  rw [partialDeriv_def]
  change fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1) =
    _
  rw [hcomp.fderiv]
  rfl
/-- Schwarz symmetry of mixed second partial derivatives for $C^2$ functions on `SpaceN n`. -/
theorem partialDeriv_comm {n : ℕ} {f : SpaceN n → ℝ} {x : SpaceN n}
    (hf : ContDiffAt ℝ 2 f x) (i j : Fin n) :
    partialDeriv i (partialDeriv j f) x = partialDeriv j (partialDeriv i f) x := by
  rw [partialDeriv_partialDeriv_eq_fderiv2 hf i j, partialDeriv_partialDeriv_eq_fderiv2 hf j i]
  exact (hf.isSymmSndFDerivAt (by norm_num)).eq _ _
/-- The Laplacian $\Delta h(x)$ on `SpaceN n` equals the sum of pure second partial derivatives. -/
theorem laplacian_eq_sum_second_partialDeriv {n : ℕ} {h : SpaceN n → ℝ} {x : SpaceN n}
    (hh : ContDiffAt ℝ 2 h x) :
    (Laplacian.laplacian h) x = ∑ i : Fin n, partialDeriv i (partialDeriv i h) x := by
  have hfd1 : ContDiffAt ℝ 1 (fderiv ℝ h) x := hh.fderiv_right (le_refl (1 + 1 : WithTop ℕ∞))
  have hdiff : DifferentiableAt ℝ (fderiv ℝ h) x := hfd1.differentiableAt one_ne_zero
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin n) ℝ) hdiff]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.basisFun_apply]
  rfl
/-- Three-dimensional Laplacian $\Delta h = \partial_0^2 h + \partial_1^2 h + \partial_2^2 h$. -/
theorem laplacian_vec3_eq_add_second_partialDeriv {h : Vec3 → ℝ} {x : Vec3}
    (hh : ContDiffAt ℝ 2 h x) :
    (Laplacian.laplacian h) x = partialDeriv 0 (partialDeriv 0 h) x +
      partialDeriv 1 (partialDeriv 1 h) x + partialDeriv 2 (partialDeriv 2 h) x := by
  rw [laplacian_eq_sum_second_partialDeriv hh, Fin.sum_univ_three]

/-- Coordinate divergence $\sum_{i} \partial_i V_i$ on `SpaceN n`. -/
@[expose] def divN {n : ℕ} (V : SpaceN n → SpaceN n) (x : SpaceN n) : ℝ :=
  ∑ i : Fin n, partialDeriv i (fun y ↦ V y i) x
/-- Unfolding lemma for `divN`. -/
theorem divN_def {n : ℕ} (V : SpaceN n → SpaceN n) (x : SpaceN n) :
    divN V x = ∑ i : Fin n, partialDeriv i (fun y ↦ V y i) x := rfl
/-- Product rule $\mathrm{div}(\phi V) = \phi\,\mathrm{div}\,V + \sum_i (\partial_i \phi) V_i$. -/
theorem divN_smul {n : ℕ} {ϕ : SpaceN n → ℝ} {V : SpaceN n → SpaceN n} {x : SpaceN n}
    (hϕ : DifferentiableAt ℝ ϕ x) (hV : DifferentiableAt ℝ V x) :
    divN (fun y ↦ ϕ y • V y) x =
      ϕ x * divN V x + ∑ i : Fin n, partialDeriv i ϕ x * V x i := by
  simp only [divN_def, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hVi : DifferentiableAt ℝ (fun y ↦ V y i) x := (coordCLM i).differentiableAt.comp x hV
  rw [partialDeriv_mul i hϕ hVi]
  ring

/-- Three-dimensional divergence $\partial_0 V_0 + \partial_1 V_1 + \partial_2 V_2$. -/
abbrev div3 (V : Vec3 → Vec3) (x : Vec3) : ℝ := divN V x
/-- Unfolding lemma for `div3`. -/
theorem div3_def (V : Vec3 → Vec3) (x : Vec3) :
    div3 V x = partialDeriv 0 (fun y ↦ V y 0) x + partialDeriv 1 (fun y ↦ V y 1) x +
      partialDeriv 2 (fun y ↦ V y 2) x := by
  rw [div3, divN_def, Fin.sum_univ_three]
/-- Product rule $\mathrm{div}(\phi \vec{V}) = \phi\,\mathrm{div}\,\vec{V} +
\nabla \phi \cdot \vec{V}$. -/
theorem div3_smul {ϕ : Vec3 → ℝ} {V : Vec3 → Vec3} {x : Vec3}
    (hϕ : DifferentiableAt ℝ ϕ x) (hV : DifferentiableAt ℝ V x) :
    div3 (fun y ↦ ϕ y • V y) x = ϕ x * div3 V x + partialDeriv 0 ϕ x * V x 0 +
      partialDeriv 1 ϕ x * V x 1 + partialDeriv 2 ϕ x * V x 2 := by
  rw [div3, divN_smul hϕ hV, Fin.sum_univ_three]; ring

/-- Three-dimensional curl $(\partial_1 V_2 - \partial_2 V_1, \partial_2 V_0 - \partial_0 V_2,
\partial_0 V_1 - \partial_1 V_0)$. -/
@[expose] def curl3 (V : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  vec3 (partialDeriv 1 (fun y ↦ V y 2) x - partialDeriv 2 (fun y ↦ V y 1) x)
    (partialDeriv 2 (fun y ↦ V y 0) x - partialDeriv 0 (fun y ↦ V y 2) x)
    (partialDeriv 0 (fun y ↦ V y 1) x - partialDeriv 1 (fun y ↦ V y 0) x)
/-- Unfolding lemma for `curl3`. -/
theorem curl3_def (V : Vec3 → Vec3) (x : Vec3) :
    curl3 V x = vec3 (partialDeriv 1 (fun y ↦ V y 2) x - partialDeriv 2 (fun y ↦ V y 1) x)
      (partialDeriv 2 (fun y ↦ V y 0) x - partialDeriv 0 (fun y ↦ V y 2) x)
      (partialDeriv 0 (fun y ↦ V y 1) x - partialDeriv 1 (fun y ↦ V y 0) x) := rfl
/-- Characterization of irrotational fields `curl3 V x = 0` by equality of cross partials. -/
theorem curl3_eq_zero_iff (V : Vec3 → Vec3) (x : Vec3) :
    curl3 V x = 0 ↔ partialDeriv 0 (fun y ↦ V y 1) x = partialDeriv 1 (fun y ↦ V y 0) x ∧
      partialDeriv 0 (fun y ↦ V y 2) x = partialDeriv 2 (fun y ↦ V y 0) x ∧
      partialDeriv 1 (fun y ↦ V y 2) x = partialDeriv 2 (fun y ↦ V y 1) x := by
  rw [curl3_def, ← vec3_zero]
  refine ⟨fun h ↦ ?_, fun ⟨h01, h02, h12⟩ ↦ by ext <;> simp [h01, h02, h12]⟩
  have h0 := congr_arg (fun v : Vec3 ↦ v 0) h
  have h1 := congr_arg (fun v : Vec3 ↦ v 1) h
  have h2 := congr_arg (fun v : Vec3 ↦ v 2) h
  simp only [vec3_apply_zero, vec3_apply_one, vec3_apply_two] at h0 h1 h2
  exact ⟨sub_eq_zero.mp h2, (sub_eq_zero.mp h1).symm, sub_eq_zero.mp h0⟩
/-- The curl of the gradient of a $C^2$ potential vanishes: $\mathrm{curl}(\nabla h) = 0$. -/
theorem curl3_gradient_eq_zero {h : Vec3 → ℝ} {x : Vec3} (hh : ContDiffAt ℝ 2 h x) :
    curl3 (gradient h) x = 0 := by rw [curl3_eq_zero_iff]; simp [partialDeriv_comm hh]
/-- The divergence of the gradient of a $C^2$ potential equals $\Delta h$. -/
theorem div3_gradient_eq_laplacian {h : Vec3 → ℝ} {x : Vec3} (hh : ContDiffAt ℝ 2 h x) :
    div3 (gradient h) x = (Laplacian.laplacian h) x := by
  rw [div3_def, laplacian_vec3_eq_add_second_partialDeriv hh]; simp

/-- Jacobian matrix $\mathbf{J}(\vec{Q})(x)$ with entries $J_{lm} = \partial Q_l / \partial x_m$. -/
@[expose] def jacobianMatrix {n : ℕ} (Q : SpaceN n → SpaceN n) (x : SpaceN n) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun l m ↦ partialDeriv m (fun y ↦ Q y l) x
/-- Entry of `jacobianMatrix`. -/
@[simp, grind =] theorem jacobianMatrix_apply {n : ℕ} (Q : SpaceN n → SpaceN n) (x : SpaceN n)
    (l m : Fin n) : jacobianMatrix Q x l m = partialDeriv m (fun y ↦ Q y l) x := rfl
/-- Hessian matrix $\mathbf{H}(h)(x) = \mathbf{J}(\nabla h)(x)$ of a scalar potential $h$. -/
abbrev hessianMatrix {n : ℕ} (h : SpaceN n → ℝ) (x : SpaceN n) : Matrix (Fin n) (Fin n) ℝ :=
  jacobianMatrix (gradient h) x
/-- Entry of `hessianMatrix` as a second partial derivative. -/
theorem hessianMatrix_apply {n : ℕ} (h : SpaceN n → ℝ) (x : SpaceN n)
    (l m : Fin n) : hessianMatrix h x l m = partialDeriv m (partialDeriv l h) x := by
  simp [jacobianMatrix_apply]
/-- Symmetry of the Hessian matrix for a $C^2$ scalar potential. -/
theorem hessianMatrix_isSymm {n : ℕ} {h : SpaceN n → ℝ} {x : SpaceN n} (hh : ContDiffAt ℝ 2 h x) :
    (hessianMatrix h x).IsSymm := by ext l m; simp [partialDeriv_comm hh]
/-- Hermitian property of the real Hessian matrix for a $C^2$ scalar potential. -/
theorem hessianMatrix_isHermitian {n : ℕ} {h : SpaceN n → ℝ} {x : SpaceN n}
    (hh : ContDiffAt ℝ 2 h x) : (hessianMatrix h x).IsHermitian := by
  ext l m; simp [Matrix.conjTranspose_apply, partialDeriv_comm hh]
/-- On `Vec3`, $\mathbf{J}(\vec{V})(x)$ is symmetric iff $\mathrm{curl}\,\vec{V}(x) = 0$. -/
theorem jacobianMatrix_isSymm_iff_curl3_eq_zero (V : Vec3 → Vec3) (x : Vec3) :
    (jacobianMatrix V x).IsSymm ↔ curl3 V x = 0 := by
  rw [Matrix.IsSymm.ext_iff, curl3_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun ⟨h01, h02, h12⟩ l m ↦ by
    fin_cases l <;> fin_cases m <;> simp [h01, h02, h12]⟩
  have h01 := h 0 1; have h02 := h 0 2; have h12 := h 1 2
  simp only [jacobianMatrix_apply] at h01 h02 h12; exact ⟨h01, h02, h12⟩
/-- Representation of $\mathbf{J}(\vec{V})$ via $u = \mathrm{conjField3}(\vec{V})$. -/
theorem jacobianMatrix_eq_of_conjField3 (V : Vec3 → Vec3) (x : Vec3) (m : Fin 3) :
    jacobianMatrix V x 0 m = partialDeriv m (fun y ↦ conjField3 V y 0) x ∧
      jacobianMatrix V x 1 m = -partialDeriv m (fun y ↦ conjField3 V y 1) x ∧
      jacobianMatrix V x 2 m = -partialDeriv m (fun y ↦ conjField3 V y 2) x := by
  simp [conjField3, partialDeriv_neg]

end Papers.arxiv_2412_19536
