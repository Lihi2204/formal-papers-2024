module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Petraszczuk, "Prescribing
   singularities of weak solutions of a nonlinear elliptic system in the plane",
   arXiv:2402.09224, https://arxiv.org/abs/2402.09224, DOI:
   https://doi.org/10.1007/s00209-025-03851-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# Frehse's Planar Nonlinear Elliptic System and Weak Formulation

This file sets up the planar nonlinear elliptic system `Δ u = F(u, Du)` studied by Frehse (1973)
and Petraszczuk (`arXiv:2402.09224`), together with its `W^{1,2}` weak formulation and Green's
identity bridges between classical `C²` solutions and distributional weak solutions.

In two spatial dimensions, the quadratic gradient factor `|∇ u|^2 = |∇ u_1|^2 + |∇ u_2|^2` of a
vector-valued map `u : ℝ² → ℝ²` is the squared Hilbert–Schmidt norm `(Du x).hilbertSchmidtNorm ^ 2`
of its Fréchet derivative `Du x : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)` rather
than the squared operator norm `‖Du x‖ ^ 2`.

## Main declarations

* `Papers.«arxiv-2402.09224».sq_hilbertSchmidtNorm_plane`,
  `Papers.«arxiv-2402.09224».sq_hilbertSchmidtNorm_plane_eq_sum_sum`,
  `Papers.«arxiv-2402.09224».norm_le_hilbertSchmidtNorm_plane`,
  `Papers.«arxiv-2402.09224».sq_hilbertSchmidtNorm_le_two_mul_sq_norm`,
  `Papers.«arxiv-2402.09224».hilbertSchmidtNorm_le_sqrt_two_mul_norm`,
  `Papers.«arxiv-2402.09224».continuous_sq_hilbertSchmidtNorm_plane`,
  `Papers.«arxiv-2402.09224».continuous_hilbertSchmidtNorm_plane`: basis expansions, operator-norm
  comparisons, and continuity of the Hilbert–Schmidt norm on `EuclideanSpace ℝ (Fin 2)`.
* `Papers.«arxiv-2402.09224».frehseNonlinearity`: the quadratic-gradient right-hand side `F(u, Du)`
  of Frehse's planar elliptic system, together with continuity and quadratic Hilbert–Schmidt norm
  bounds.
* `Papers.«arxiv-2402.09224».IsWeakFrehseSolution`: weak `W^{1,2}(Ω, ℝ²)` solution predicate for
  `Δ u = F(u, Du)` on an open planar domain `Ω`, with `L¹(Ω)` integrability of `F(u, Du)`,
  almost-everywhere invariance, constant solutions, distributional Laplacian identity
  `IsWeakFrehseSolution.integral_laplacian_smul_eq`, and classical-to-weak Green bridge
  `integral_fderiv_grad_eq_of_contDiffOn_of_laplacian_eq`.

## Source correspondence

* `\label{2-dimensional general equation}` (`main.tex`, line 75) and `\label{Frehse diff equation}`
  (`main.tex`, line 82): `Papers.«arxiv-2402.09224».frehseNonlinearity`.
* `\label{Frehse diff equation 2}` (`main.tex`, line 94) and `\label{weak equation for our u}`
  (`main.tex`, lines 286–289): `Papers.«arxiv-2402.09224».IsWeakFrehseSolution`,
  `Papers.«arxiv-2402.09224».IsWeakFrehseSolution.integral_laplacian_smul_eq`.

## Formalization notes

* Statement discrepancy in Equation (3.10) (`main.tex`, line 287) and
  `\label{helper 1}` (`main.tex`, line 360): for the classical system `Δ u = F(u, ∇ u)` of
  `\label{Frehse diff equation 2}`, Green's first identity against `φ ∈ C^∞_c(B_r)` yields a minus
  sign, `∫_{B_r} Du(∇ φ) dx = -∫_{B_r} φ • F(u, Du) dx`, which was omitted when integrating by parts
  in line 349. `IsWeakFrehseSolution` includes this minus sign so that weak solutions satisfy the
  distributional identity `∫_Ω Δ φ • u = ∫_Ω φ • F(u, Du)`
  (`IsWeakFrehseSolution.integral_laplacian_smul_eq`), matching classical solutions of
  `Δ u = F(u, Du)` via Green's second identity
  (`integral_fderiv_grad_eq_of_contDiffOn_of_laplacian_eq`).
-/

public section

noncomputable section

open InnerProductSpace Laplacian MeasureTheory TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Topology

namespace Papers.arxiv_2402_09224

/-! ### Plane Hilbert–Schmidt norm helpers -/

/-- On `EuclideanSpace ℝ (Fin 2)`, the squared Hilbert–Schmidt norm of a continuous linear map is
the sum of the squared norms of its values on the standard basis vectors `e₀, e₁`. -/
theorem sq_hilbertSchmidtNorm_plane
    (T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    T.hilbertSchmidtNorm ^ 2 = ∑ i : Fin 2, ‖T (EuclideanSpace.single i 1)‖ ^ 2 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toHilbertBasis
  rw [T.sq_hilbertSchmidtNorm b, T.hilbertSchmidtEnergy_def b, tsum_fintype,
    ENNReal.toReal_sum fun i _ ↦ by simp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [b, ENNReal.toReal_pow]

/-- Double-coordinate expansion of the squared Hilbert–Schmidt norm on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem sq_hilbertSchmidtNorm_plane_eq_sum_sum
    (T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    T.hilbertSchmidtNorm ^ 2 =
      ∑ i : Fin 2, ∑ j : Fin 2, T (EuclideanSpace.single i 1) j ^ 2 := by
  rw [sq_hilbertSchmidtNorm_plane]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.norm_sq_eq_of_L2]
  simp

/-- On `EuclideanSpace ℝ (Fin 2)`, the operator norm is bounded by the Hilbert–Schmidt norm. -/
theorem norm_le_hilbertSchmidtNorm_plane
    (T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    ‖T‖ ≤ T.hilbertSchmidtNorm := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toHilbertBasis
  refine T.norm_le_hilbertSchmidtNorm b ?_
  rw [T.hilbertSchmidtEnergy_def b, tsum_fintype]
  exact ENNReal.sum_ne_top.2 fun i _ ↦ by simp

/-- On `EuclideanSpace ℝ (Fin 2)`, the squared Hilbert–Schmidt norm is at most twice the squared
operator norm. -/
theorem sq_hilbertSchmidtNorm_le_two_mul_sq_norm
    (T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    T.hilbertSchmidtNorm ^ 2 ≤ 2 * ‖T‖ ^ 2 := by
  rw [sq_hilbertSchmidtNorm_plane, Fin.sum_univ_two, two_mul]
  have hle (i : Fin 2) : ‖T (EuclideanSpace.single i 1)‖ ^ 2 ≤ ‖T‖ ^ 2 := by
    have hi : ‖T (EuclideanSpace.single i 1)‖ ≤ ‖T‖ := by
      simpa [EuclideanSpace.single, PiLp.norm_single] using
        T.le_opNorm (EuclideanSpace.single i (1 : ℝ))
    exact pow_le_pow_left₀ (norm_nonneg _) hi 2
  exact add_le_add (hle 0) (hle 1)

/-- On `EuclideanSpace ℝ (Fin 2)`, the Hilbert–Schmidt norm is at most `√2` times the operator
norm. -/
theorem hilbertSchmidtNorm_le_sqrt_two_mul_norm
    (T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    T.hilbertSchmidtNorm ≤ √2 * ‖T‖ := by
  rw [← Real.sqrt_sq T.hilbertSchmidtNorm_nonneg,
    ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg T))]
  refine Real.sqrt_le_sqrt ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact sq_hilbertSchmidtNorm_le_two_mul_sq_norm T

/-- The squared Hilbert–Schmidt norm `T ↦ T.hilbertSchmidtNorm ^ 2` is continuous on
`EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_sq_hilbertSchmidtNorm_plane :
    Continuous fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
      T.hilbertSchmidtNorm ^ 2 := by
  simp_rw [sq_hilbertSchmidtNorm_plane, Fin.sum_univ_two]
  exact (((continuous_eval_const (EuclideanSpace.single 0 1)).norm).pow 2).add
    (((continuous_eval_const (EuclideanSpace.single 1 1)).norm).pow 2)

/-- The Hilbert–Schmidt norm `T ↦ T.hilbertSchmidtNorm` is continuous on
`EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_hilbertSchmidtNorm_plane :
    Continuous fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
      T.hilbertSchmidtNorm := by
  have heq : (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
      T.hilbertSchmidtNorm) = fun T ↦ √(T.hilbertSchmidtNorm ^ 2) :=
    funext fun T ↦ (Real.sqrt_sq T.hilbertSchmidtNorm_nonneg).symm
  rw [heq]
  exact Real.continuous_sqrt.comp continuous_sq_hilbertSchmidtNorm_plane

/-! ### The Frehse nonlinearity -/

/-- The quadratic-gradient nonlinearity `F(u, Du)` of Frehse's planar elliptic system
`Δ u = F(u, Du)`, given in coordinates by
`(-2 ‖Du‖_HS² (u₀ + u₁) / (1 + ‖u‖²), 2 ‖Du‖_HS² (u₀ - u₁) / (1 + ‖u‖²))`. -/
def frehseNonlinearity (u : EuclideanSpace ℝ (Fin 2))
    (Du : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-2 * Du.hilbertSchmidtNorm ^ 2 * (u 0 + u 1) / (1 + ‖u‖ ^ 2),
    2 * Du.hilbertSchmidtNorm ^ 2 * (u 0 - u 1) / (1 + ‖u‖ ^ 2)]

/-- Explicit vector formula for `frehseNonlinearity`. -/
theorem frehseNonlinearity_def (u : EuclideanSpace ℝ (Fin 2))
    (Du : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    frehseNonlinearity u Du =
      WithLp.toLp 2 ![-2 * Du.hilbertSchmidtNorm ^ 2 * (u 0 + u 1) / (1 + ‖u‖ ^ 2),
        2 * Du.hilbertSchmidtNorm ^ 2 * (u 0 - u 1) / (1 + ‖u‖ ^ 2)] := by
  rfl

@[simp, grind =]
theorem frehseNonlinearity_apply_zero (u : EuclideanSpace ℝ (Fin 2))
    (Du : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    frehseNonlinearity u Du 0 =
      -2 * Du.hilbertSchmidtNorm ^ 2 * (u 0 + u 1) / (1 + ‖u‖ ^ 2) := by
  rfl

@[simp, grind =]
theorem frehseNonlinearity_apply_one (u : EuclideanSpace ℝ (Fin 2))
    (Du : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    frehseNonlinearity u Du 1 =
      2 * Du.hilbertSchmidtNorm ^ 2 * (u 0 - u 1) / (1 + ‖u‖ ^ 2) := by
  rfl

@[simp, grind =]
theorem frehseNonlinearity_zero_right (u : EuclideanSpace ℝ (Fin 2)) :
    frehseNonlinearity u 0 = 0 := by
  ext i
  fin_cases i <;> simp

/-- The Frehse nonlinearity `(u, Du) ↦ frehseNonlinearity u Du` is jointly continuous. -/
theorem continuous_frehseNonlinearity :
    Continuous fun p : EuclideanSpace ℝ (Fin 2) ×
        (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) ↦
      frehseNonlinearity p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  intro p
  have hden : 1 + ‖p.1‖ ^ 2 ≠ 0 := by positivity
  have hu0 : Continuous fun q : EuclideanSpace ℝ (Fin 2) ×
      (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) ↦ q.1 0 :=
    (EuclideanSpace.proj 0).continuous.comp continuous_fst
  have hu1 : Continuous fun q : EuclideanSpace ℝ (Fin 2) ×
      (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) ↦ q.1 1 :=
    (EuclideanSpace.proj 1).continuous.comp continuous_fst
  have hhs : Continuous fun q : EuclideanSpace ℝ (Fin 2) ×
      (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) ↦ q.2.hilbertSchmidtNorm ^ 2 :=
    continuous_sq_hilbertSchmidtNorm_plane.comp continuous_snd
  have hd : Continuous fun q : EuclideanSpace ℝ (Fin 2) ×
      (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) ↦ 1 + ‖q.1‖ ^ 2 :=
    continuous_const.add ((continuous_fst.norm).pow 2)
  refine ((PiLp.continuous_toLp 2 _).continuousAt.comp ?_)
  rw [continuousAt_pi]
  intro i
  fin_cases i
  · exact (((continuous_const.mul hhs).mul (hu0.add hu1)).continuousAt).div hd.continuousAt hden
  · exact (((continuous_const.mul hhs).mul (hu0.sub hu1)).continuousAt).div hd.continuousAt hden

/-- Exact squared Euclidean norm of `frehseNonlinearity u Du`: by the parallelogram identity
`(u₀ + u₁)² + (u₀ - u₁)² = 2 ‖u‖²`, one has
`‖F(u, Du)‖² = 8 ‖u‖² / (1 + ‖u‖²)² * ‖Du‖_HS⁴`. -/
theorem norm_frehseNonlinearity_sq (u : EuclideanSpace ℝ (Fin 2))
    (Du : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    ‖frehseNonlinearity u Du‖ ^ 2 =
      8 * ‖u‖ ^ 2 / (1 + ‖u‖ ^ 2) ^ 2 * Du.hilbertSchmidtNorm ^ 4 := by
  have hu : u 0 ^ 2 + u 1 ^ 2 = ‖u‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp
  have hden : 1 + ‖u‖ ^ 2 ≠ 0 := by positivity
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp only [Fin.isValue, Real.norm_eq_abs, sq_abs, frehseNonlinearity_apply_zero,
    frehseNonlinearity_apply_one]
  rw [← hu]
  field_simp [hden]
  ring

/-- Sharp global quadratic gradient bound `‖F(u, Du)‖ ≤ √2 * ‖Du‖_HS²`. -/
theorem norm_frehseNonlinearity_le (u : EuclideanSpace ℝ (Fin 2))
    (Du : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    ‖frehseNonlinearity u Du‖ ≤ √2 * Du.hilbertSchmidtNorm ^ 2 := by
  rw [← Real.sqrt_sq (norm_nonneg _),
    ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg 2) (sq_nonneg _))]
  refine Real.sqrt_le_sqrt ?_
  rw [norm_frehseNonlinearity_sq, mul_pow, Real.sq_sqrt (by positivity), ← pow_mul]
  have hfrac : 8 * ‖u‖ ^ 2 / (1 + ‖u‖ ^ 2) ^ 2 ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hsq : 0 ≤ (1 - ‖u‖ ^ 2) ^ 2 := sq_nonneg _
    nlinarith
  exact mul_le_mul_of_nonneg_right hfrac (by positivity)

/-- Convenient rational-constant bound `‖F(u, Du)‖ ≤ 2 * ‖Du‖_HS²`. -/
theorem norm_frehseNonlinearity_le_two_mul (u : EuclideanSpace ℝ (Fin 2))
    (Du : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    ‖frehseNonlinearity u Du‖ ≤ 2 * Du.hilbertSchmidtNorm ^ 2 := by
  refine (norm_frehseNonlinearity_le u Du).trans ?_
  have hsqrt : √2 ≤ 2 := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by norm_num)
  exact mul_le_mul_of_nonneg_right hsqrt (sq_nonneg _)

/-- When `u` lies on the unit circle (`‖u‖ = 1`), `‖F(u, Du)‖² = 2 * ‖Du‖_HS⁴`. -/
theorem norm_frehseNonlinearity_sq_of_norm_eq_one {u : EuclideanSpace ℝ (Fin 2)}
    {Du : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    ‖frehseNonlinearity u Du‖ ^ 2 = 2 * Du.hilbertSchmidtNorm ^ 4 := by
  rw [norm_frehseNonlinearity_sq, hu]
  ring

/-- When `u` lies on the unit circle (`‖u‖ = 1`), `‖F(u, Du)‖ = √2 * ‖Du‖_HS²`. -/
theorem norm_frehseNonlinearity_of_norm_eq_one {u : EuclideanSpace ℝ (Fin 2)}
    {Du : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    ‖frehseNonlinearity u Du‖ = √2 * Du.hilbertSchmidtNorm ^ 2 := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_frehseNonlinearity_sq_of_norm_eq_one hu,
    Real.sqrt_mul (by positivity),
    show Du.hilbertSchmidtNorm ^ 4 = (Du.hilbertSchmidtNorm ^ 2) ^ 2 by ring,
    Real.sqrt_sq (sq_nonneg _)]

/-! ### Weak `W^{1,2}` solutions of Frehse's elliptic system -/

/-- `IsWeakFrehseSolution Ω u Du` states that `u : ℝ² → ℝ²` belongs to `W^{1,2}(Ω, ℝ²)` with weak
Fréchet derivative `Du` and solves `Δ u = F(u, Du)` weakly on the open planar set `Ω`:
`∫_Ω Du(∇ φ) = -∫_Ω φ • F(u, Du)` for every test function `φ ∈ 𝓓(Ω, ℝ)`. -/
def IsWeakFrehseSolution (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (Du : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    Prop :=
  HasWeakFDerivOn volume Ω u Du ∧
    MemLp u 2 (volume.restrict Ω) ∧
    MemLp Du 2 (volume.restrict Ω) ∧
    ∀ φ : 𝓓(Ω, ℝ),
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          Du x (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x) =
        -∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x • frehseNonlinearity (u x) (Du x)

/-- Propositional unfolding equality for `IsWeakFrehseSolution`. -/
theorem isWeakFrehseSolution_def (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (Du : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    IsWeakFrehseSolution Ω u Du =
      (HasWeakFDerivOn volume Ω u Du ∧
        MemLp u 2 (volume.restrict Ω) ∧
        MemLp Du 2 (volume.restrict Ω) ∧
        ∀ φ : 𝓓(Ω, ℝ),
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
              Du x (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x) =
            -∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
              (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x • frehseNonlinearity (u x) (Du x)) := by
  rfl

@[simp, grind =]
theorem isWeakFrehseSolution_iff {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {Du : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)} :
    IsWeakFrehseSolution Ω u Du ↔
      HasWeakFDerivOn volume Ω u Du ∧
        MemLp u 2 (volume.restrict Ω) ∧
        MemLp Du 2 (volume.restrict Ω) ∧
        ∀ φ : 𝓓(Ω, ℝ),
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
              Du x (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x) =
            -∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
              (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x • frehseNonlinearity (u x) (Du x) := by
  rfl

/-- A weak Frehse solution has `Du` as its weak Fréchet derivative on `Ω`. -/
theorem IsWeakFrehseSolution.hasWeakFDerivOn {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {Du : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (h : IsWeakFrehseSolution Ω u Du) :
    HasWeakFDerivOn volume Ω u Du :=
  h.1

/-- A weak Frehse solution belongs to `L²(Ω)`. -/
theorem IsWeakFrehseSolution.memLp {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {Du : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (h : IsWeakFrehseSolution Ω u Du) :
    MemLp u 2 (volume.restrict Ω) :=
  h.2.1

/-- The weak derivative of a weak Frehse solution belongs to `L²(Ω)`. -/
theorem IsWeakFrehseSolution.memLp_deriv {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {Du : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (h : IsWeakFrehseSolution Ω u Du) :
    MemLp Du 2 (volume.restrict Ω) :=
  h.2.2.1

/-- Weak PDE identity against any test function `φ ∈ 𝓓(Ω, ℝ)`. -/
theorem IsWeakFrehseSolution.integral_deriv_grad_eq {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {Du : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (h : IsWeakFrehseSolution Ω u Du) (φ : 𝓓(Ω, ℝ)) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        Du x (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x) =
      -∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x • frehseNonlinearity (u x) (Du x) :=
  h.2.2.2 φ

/-- For any weak Frehse solution on `Ω`, the quadratic gradient nonlinearity
`x ↦ frehseNonlinearity (u x) (Du x)` is integrable on `Ω`. -/
theorem IsWeakFrehseSolution.integrableOn_frehseNonlinearity
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {Du : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (h : IsWeakFrehseSolution Ω u Du) :
    IntegrableOn (fun x ↦ frehseNonlinearity (u x) (Du x)) Ω volume := by
  have hu0 : AEStronglyMeasurable (fun x ↦ u x 0) (volume.restrict Ω) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).continuous.comp_aestronglyMeasurable
      h.memLp.aestronglyMeasurable
  have hu1 : AEStronglyMeasurable (fun x ↦ u x 1) (volume.restrict Ω) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).continuous.comp_aestronglyMeasurable
      h.memLp.aestronglyMeasurable
  have hden_cont : Continuous (fun r : ℝ ↦ (1 + r ^ 2)⁻¹) :=
    (continuous_const.add (continuous_pow 2)).inv₀ fun r ↦ by
      have hpos : 0 < 1 + r ^ 2 := by positivity
      exact hpos.ne'
  have hinv : AEStronglyMeasurable (fun x ↦ (1 + ‖u x‖ ^ 2)⁻¹) (volume.restrict Ω) :=
    hden_cont.comp_aestronglyMeasurable h.memLp.aestronglyMeasurable.norm
  have hhs : AEStronglyMeasurable (fun x ↦ (Du x).hilbertSchmidtNorm ^ 2) (volume.restrict Ω) :=
    continuous_sq_hilbertSchmidtNorm_plane.comp_aestronglyMeasurable
      h.memLp_deriv.aestronglyMeasurable
  have hc0 : AEStronglyMeasurable
      (fun x ↦ -2 * (Du x).hilbertSchmidtNorm ^ 2 * (u x 0 + u x 1) / (1 + ‖u x‖ ^ 2))
      (volume.restrict Ω) := by
    simpa only [div_eq_mul_inv, Pi.mul_def, Pi.add_def] using
      ((hhs.const_mul (-2)).mul (hu0.add hu1)).mul hinv
  have hc1 : AEStronglyMeasurable
      (fun x ↦ 2 * (Du x).hilbertSchmidtNorm ^ 2 * (u x 0 - u x 1) / (1 + ‖u x‖ ^ 2))
      (volume.restrict Ω) := by
    simpa only [div_eq_mul_inv, Pi.mul_def, Pi.sub_def] using
      ((hhs.const_mul 2).mul (hu0.sub hu1)).mul hinv
  have hmeas : AEStronglyMeasurable (fun x ↦ frehseNonlinearity (u x) (Du x))
      (volume.restrict Ω) := by
    refine ((hc0.smul_const (EuclideanSpace.single 0 1)).add
      (hc1.smul_const (EuclideanSpace.single 1 1))).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    ext i
    fin_cases i <;> simp
  have hdom : Integrable (fun x ↦ 4 * ‖Du x‖ ^ 2) (volume.restrict Ω) :=
    (h.memLp_deriv.integrable_norm_pow (by norm_num)).const_mul 4
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
  calc ‖frehseNonlinearity (u x) (Du x)‖
      ≤ 2 * (Du x).hilbertSchmidtNorm ^ 2 := norm_frehseNonlinearity_le_two_mul (u x) (Du x)
    _ ≤ 2 * (2 * ‖Du x‖ ^ 2) := by
        gcongr
        exact sq_hilbertSchmidtNorm_le_two_mul_sq_norm (Du x)
    _ = 4 * ‖Du x‖ ^ 2 := by ring

/-- `IsWeakFrehseSolution` depends on `u` and `Du` only up to almost-everywhere equality on `Ω`. -/
theorem IsWeakFrehseSolution.congr_ae {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {u₁ u₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {Du₁ Du₂ :
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (h : IsWeakFrehseSolution Ω u₁ Du₁)
    (hu : u₁ =ᵐ[volume.restrict Ω] u₂) (hDu : Du₁ =ᵐ[volume.restrict Ω] Du₂) :
    IsWeakFrehseSolution Ω u₂ Du₂ := by
  refine ⟨(h.hasWeakFDerivOn.congr_ae hu).congr_ae_deriv hDu, h.memLp.ae_eq hu,
    h.memLp_deriv.ae_eq hDu, fun φ ↦ ?_⟩
  have hlhs : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      Du₂ x (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        Du₁ x (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x) := by
    refine integral_congr_ae ?_
    filter_upwards [hDu] with x hx
    rw [hx]
  have hrhs : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x • frehseNonlinearity (u₂ x) (Du₂ x) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x • frehseNonlinearity (u₁ x) (Du₁ x) := by
    refine integral_congr_ae ?_
    filter_upwards [hu, hDu] with x hux hDux
    rw [hux, hDux]
  rw [hlhs, hrhs, h.integral_deriv_grad_eq φ]

/-- The zero map with zero weak derivative is a weak solution of Frehse's system on every open
planar set `Ω`. -/
theorem isWeakFrehseSolution_zero (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    IsWeakFrehseSolution Ω 0 0 :=
  ⟨hasWeakFDerivOn_zero, MemLp.zero, MemLp.zero, fun _ ↦ by simp⟩

/-- Every constant map `fun _ ↦ c` with zero weak derivative is a weak solution of Frehse's system
on any finite-measure open planar set `Ω`. -/
theorem isWeakFrehseSolution_const (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))]
    (c : EuclideanSpace ℝ (Fin 2)) :
    IsWeakFrehseSolution Ω (fun _ ↦ c) 0 := by
  refine ⟨?_, memLp_const c, MemLp.zero, fun _ ↦ by simp⟩
  exact (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.hasWeakFDerivOn_of_forall
    (locallyIntegrableOn_const c) fun _ ↦ hasWeakLineDerivOn_const _

private lemma gradient_testFunction_eq_zero_of_notMem {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (φ : 𝓓(Ω, ℝ)) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∉ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0 := by
  have hnot : x ∉ tsupport (φ : EuclideanSpace ℝ (Fin 2) → ℝ) :=
    fun hmem ↦ hx (φ.tsupport_subset hmem)
  apply (toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
  rw [toDual_gradient, map_zero]
  ext v
  rw [zero_apply, ← (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
  exact lineDeriv_of_notMem_tsupport hnot v

private lemma integrable_deriv_grad_testFunction {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {Du : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hw : HasWeakFDerivOn volume Ω u Du) (φ : 𝓓(Ω, ℝ)) :
    Integrable (fun x ↦ Du x (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x)) volume := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hexp : (fun x ↦ Du x (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x)) =
      fun x ↦ ∑ j : Fin 2, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x (b j) •
        Du x (b j) := by
    funext x
    conv_lhs => rw [← b.sum_repr (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x), map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, b.repr_apply_apply, real_inner_comm, inner_gradient_left,
      (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
  have hj (j : Fin 2) : Integrable
      (fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x (b j) • Du x (b j)) volume :=
    integrable_lineDeriv_smul_of_locallyIntegrableOn
      (hw.hasWeakLineDerivOn (b j)).locallyIntegrableOn_deriv φ (b j)
  rw [hexp]
  simp_rw [Fin.sum_univ_two]
  exact (hj 0).add (hj 1)

private lemma integral_laplacian_smul_eq_neg_integral_deriv_grad
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {Du : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hw : HasWeakFDerivOn volume Ω u Du) (φ : 𝓓(Ω, ℝ)) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        Δ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x • u x =
      -∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        Du x (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x) := by
  let ψ : 𝓓(Ω, ℝ) :=
    ⟨Δ (φ : EuclideanSpace ℝ (Fin 2) → ℝ),
      φ.contDiff.laplacian (by simp),
      φ.hasCompactSupport.laplacian,
      (tsupport_laplacian_subset _).trans φ.tsupport_subset⟩
  have hψ_int : Integrable (fun x ↦ Δ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x • u x) volume :=
    ψ.integrable_smul hw.locallyIntegrableOn
  have hψ_set : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      Δ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x • u x =
      ∫ x, Δ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x • u x :=
    setIntegral_smul_eq_integral_smul ψ
  have hDu_set : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      Du x (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x) =
      ∫ x, Du x (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [gradient_testFunction_eq_zero_of_notMem φ hx]
  have hDu_int := integrable_deriv_grad_testFunction hw φ
  rw [hψ_set, hDu_set]
  ext i
  let π : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj i
  have h1 := ContinuousLinearMap.integral_comp_comm π hψ_int
  have h2 := ContinuousLinearMap.integral_comp_comm π hDu_int
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦
    (toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm (π.comp (Du x))
  have hw_proj : HasWeakFDerivOn volume Ω (fun x ↦ π (u x))
      (fun x ↦ innerSL ℝ (g x)) := by
    convert hw.clm_comp π using 2 with x
    ext v
    rw [innerSL_apply_apply, ← toDual_apply_apply]
    simp [g]
  have hlap := hw_proj.integral_laplacian_smul_eq_neg_integral_inner φ
  have hinner : ∀ x, ⟪∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x, g x⟫_ℝ =
      π (Du x (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x)) := fun x ↦ by
    rw [real_inner_comm, ← toDual_apply_apply]
    simp [g]
  simp_rw [hinner] at hlap
  change π (∫ x, Δ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x • u x) =
    π (-∫ x, Du x (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x))
  rw [map_neg, ← h1, ← h2]
  simpa [Function.comp_def] using hlap

/-- Distributional Laplacian form of `IsWeakFrehseSolution`: for every test function `φ ∈ 𝓓(Ω, ℝ)`,
`∫_Ω Δ φ • u = ∫_Ω φ • F(u, Du)`. -/
theorem IsWeakFrehseSolution.integral_laplacian_smul_eq {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {Du : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (h : IsWeakFrehseSolution Ω u Du) (φ : 𝓓(Ω, ℝ)) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        Δ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x • u x =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x • frehseNonlinearity (u x) (Du x) := by
  rw [integral_laplacian_smul_eq_neg_integral_deriv_grad h.hasWeakFDerivOn φ,
    h.integral_deriv_grad_eq φ, neg_neg]

/-- Any `C²` classical solution of `Δ u = F(u, fderiv ℝ u)` on an open planar set `Ω` satisfies
the weak integration-by-parts PDE identity against every test function `φ ∈ 𝓓(Ω, ℝ)`. -/
theorem integral_fderiv_grad_eq_of_contDiffOn_of_laplacian_eq
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hu : ContDiffOn ℝ 2 u Ω)
    (hΔ : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      Δ u x = frehseNonlinearity (u x) (fderiv ℝ u x))
    (φ : 𝓓(Ω, ℝ)) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        fderiv ℝ u x (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x) =
      -∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x • frehseNonlinearity (u x) (fderiv ℝ u x) := by
  have hw : HasWeakFDerivOn volume Ω u (fderiv ℝ u) :=
    hasWeakFDerivOn_of_differentiableOn
      ((hu.continuousOn_fderiv_of_isOpen Ω.isOpen (by norm_num)).locallyIntegrableOn
        Ω.isOpen.measurableSet)
      fun x hx ↦ (hu.differentiableOn (by norm_num)).differentiableAt (Ω.isOpen.mem_nhds hx)
  let ψ : 𝓓(Ω, ℝ) :=
    ⟨Δ (φ : EuclideanSpace ℝ (Fin 2) → ℝ),
      φ.contDiff.laplacian (by simp),
      φ.hasCompactSupport.laplacian,
      (tsupport_laplacian_subset _).trans φ.tsupport_subset⟩
  have hgreen := hu.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) φ
  have hψ_set : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      Δ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x • u x =
      ∫ x, Δ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x • u x :=
    setIntegral_smul_eq_integral_smul ψ
  have hrhs_set : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x • frehseNonlinearity (u x) (fderiv ℝ u x) =
      ∫ x, (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x • Δ u x := by
    calc ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
            (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x • frehseNonlinearity (u x) (fderiv ℝ u x)
        = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
            (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x • Δ u x :=
          setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ by rw [hΔ x hx]
      _ = ∫ x, (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x • Δ u x :=
          setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
            simp [φ.zero_on_compl hx]
  have hibp := integral_laplacian_smul_eq_neg_integral_deriv_grad hw φ
  rw [hψ_set, hgreen, ← hrhs_set] at hibp
  exact neg_eq_iff_eq_neg.mp hibp.symm

end Papers.arxiv_2402_09224
