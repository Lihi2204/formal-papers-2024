module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kelvin Kiprono, János Tóth, "Symbolic
   Solution of Systems of Polynomial Differential Equations Via The Cauchy-Riemann Equations.
   Applications to Kinetic Differential Equations", arXiv:2402.09842 (v1),
   https://arxiv.org/abs/2402.09842. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_09842.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic

/-!
# Applications: Reaction-Diffusion PDEs, Peano--Grönwall Bounds, and Calogero--Payandeh Comparison

This module formalizes Section 5 of Kiprono and Tóth, *Symbolic Solution of Systems of Polynomial
Differential Equations Via The Cauchy-Riemann Equations. Applications to Kinetic Differential
Equations* (`arXiv:2402.09842v1`):

1. **Section 5.1.1 (Reaction-diffusion PDE reduction)**: reduction of coupled equal-diffusion
   reaction-diffusion equations on any finite-dimensional real inner product space `E` to a single
   complex reaction-diffusion PDE `∂z/∂t = f(z) + D Δ z`, with polynomial specialization and a
   linear diffusing-wave witness.
2. **Sections 5.1.2 & 5.2 (Peano--Grönwall approximation bound)**: trajectory comparison via
   `dist_le_of_approx_trajectories_ODE_of_mem`, applied to `(eq:epsilon)` vs `(eq:second01)` on
   closed balls `Metric.closedBall 0 R`, proving uniform smallness on `[0, T]` as `ε → 0`.
3. **Section 5.2 (Calogero--Payandeh comparison and non-CR example)**: the four compatibility
   equations `(eq:CPequ1)`--`(eq:CPequ4)`, the implication from quadratic Cauchy--Riemann systems,
   and the explicit non-CR system `(eq:ex1)`--`(eq:ex2)` with its verified closed-form solution.

## Main declarations

- `Papers.arxiv_2402_09842.laplacian_complex_pair`,
  `Papers.arxiv_2402_09842.reactionDiffusion_complex_reduction_iff`,
  `Papers.arxiv_2402_09842.reactionDiffusion_complex_reduction`,
  `Papers.arxiv_2402_09842.reactionDiffusion_poly_complex_reduction`,
  `Papers.arxiv_2402_09842.reactionDiffusion_linearWave_witness`
- `Papers.arxiv_2402_09842.peano_gronwall_ode_approx`,
  `Papers.arxiv_2402_09842.peano_gronwall_ode_approx_of_hasDerivAt`,
  `Papers.arxiv_2402_09842.peano_gronwall_ode_approx_sharp`,
  `Papers.arxiv_2402_09842.secondExField`, `Papers.arxiv_2402_09842.perturbedSecondExField`,
  `Papers.arxiv_2402_09842.lipschitzOnWith_secondExField`,
  `Papers.arxiv_2402_09842.dist_perturbedSecondExField_le`,
  `Papers.arxiv_2402_09842.peano_gronwall_perturbed_secondEx`,
  `Papers.arxiv_2402_09842.peano_gronwall_perturbed_secondEx_arbitrarily_small`
- `Papers.arxiv_2402_09842.cpPolyU`, `Papers.arxiv_2402_09842.cpPolyV`,
  `Papers.arxiv_2402_09842.SatisfiesCPConditions`,
  `Papers.arxiv_2402_09842.satisfiesCauchyRiemann2_cpPoly_iff`,
  `Papers.arxiv_2402_09842.satisfiesCPConditions_of_cauchyRiemann`,
  `Papers.arxiv_2402_09842.cpExPolyU`, `Papers.arxiv_2402_09842.cpExPolyV`,
  `Papers.arxiv_2402_09842.not_satisfiesCauchyRiemann2_cpEx`,
  `Papers.arxiv_2402_09842.satisfiesCPConditions_cpEx`,
  `Papers.arxiv_2402_09842.cpExDenom`, `Papers.arxiv_2402_09842.cpExX`,
  `Papers.arxiv_2402_09842.cpExY`, `Papers.arxiv_2402_09842.hasDerivAt_cpEx`

## Source correspondence

- `_main.tex` (`arXiv:2402.09842v1`):
  - Section 5.1.1 (L842--853): `laplacian_complex_pair`, `reactionDiffusion_complex_reduction`,
    `reactionDiffusion_poly_complex_reduction`.
  - Sections 5.1.2 (L900--925) & 5.2 (L1001--1002): `peano_gronwall_ode_approx`,
    `peano_gronwall_perturbed_secondEx`, `peano_gronwall_perturbed_secondEx_arbitrarily_small`.
  - Section 5.2 (L927--984, `(eq:CP1)`--`(eq:CPequ4)`, `(eq:ex1)`--`(eq:ex2)`):
    `SatisfiesCPConditions`, `satisfiesCPConditions_of_cauchyRiemann`, `cpExPolyU`, `cpExPolyV`,
    `not_satisfiesCauchyRiemann2_cpEx`, `satisfiesCPConditions_cpEx`, `hasDerivAt_cpEx`.
-/

public section

namespace Papers.arxiv_2402_09842

open Complex MvPolynomial Set
open scoped Laplacian NNReal

/-! ## Section 5.1.1: Reaction-Diffusion PDE Reduction -/

/-- On any finite-dimensional real inner product space `E`, the Laplacian of a `C²` complex-valued
function `u + i v` splits into real and imaginary parts as `Δ u + i Δ v`. -/
theorem laplacian_complex_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {u v : E → ℝ} {r : E}
    (hu : ContDiffAt ℝ 2 u r) (hv : ContDiffAt ℝ 2 v r) :
    Δ (fun p ↦ (u p : ℂ) + (v p : ℂ) * I) r = (Δ u r : ℂ) + (Δ v r : ℂ) * I := by
  let l₁ : ℝ →L[ℝ] ℂ := Complex.ofRealCLM
  let l₂ : ℝ →L[ℝ] ℂ := (ContinuousLinearMap.id ℝ ℝ).smulRight I
  have hfun : (fun p ↦ (u p : ℂ) + (v p : ℂ) * I) = (l₁ ∘ u) + (l₂ ∘ v) := by
    ext p; simp [l₁, l₂, Complex.real_smul]
  have h1 : ContDiffAt ℝ 2 (l₁ ∘ u) r := l₁.contDiff.contDiffAt.comp r hu
  have h2 : ContDiffAt ℝ 2 (l₂ ∘ v) r := l₂.contDiff.contDiffAt.comp r hv
  rw [hfun, h1.laplacian_add h2, hu.laplacian_CLM_comp_left, hv.laplacian_CLM_comp_left]
  simp [l₁, l₂, Complex.real_smul]

/-- Equivalence between the coupled equal-diffusion real reaction-diffusion PDE (Section 5.1.1)
and the complex PDE `∂z/∂t = f(z) + D Δ z` for `z = x + i y`. -/
theorem reactionDiffusion_complex_reduction_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {x y : ℝ → E → ℝ} {u v : ℝ → ℝ → ℝ} {f : ℂ → ℂ}
    (hf : ∀ a b : ℝ, f ((a : ℂ) + (b : ℂ) * I) = (u a b : ℂ) + (v a b : ℂ) * I)
    {D t : ℝ} {r : E} (hx_cd : ContDiffAt ℝ 2 (x t) r) (hy_cd : ContDiffAt ℝ 2 (y t) r) :
    HasDerivAt (fun s ↦ (x s r : ℂ) + (y s r : ℂ) * I)
        (f ((x t r : ℂ) + (y t r : ℂ) * I) +
          (D : ℂ) * Δ (fun p ↦ (x t p : ℂ) + (y t p : ℂ) * I) r) t ↔
      HasDerivAt (fun s ↦ x s r) (u (x t r) (y t r) + D * Δ (x t) r) t ∧
      HasDerivAt (fun s ↦ y s r) (v (x t r) (y t r) + D * Δ (y t) r) t := by
  rw [hf (x t r) (y t r), laplacian_complex_pair hx_cd hy_cd]
  have hrhs :
      ((u (x t r) (y t r) : ℂ) + (v (x t r) (y t r) : ℂ) * I) +
          (D : ℂ) * ((Δ (x t) r : ℂ) + (Δ (y t) r : ℂ) * I) =
        (((u (x t r) (y t r) + D * Δ (x t) r : ℝ) : ℂ)) +
          (((v (x t r) (y t r) + D * Δ (y t) r : ℝ) : ℂ)) * I := by
    push_cast; ring
  rw [hrhs]
  exact hasDerivAt_complex_of_real_pair

/-- **Section 5.1.1 (Reaction-diffusion PDE reduction)**: if `x, y : ℝ → E → ℝ` are spatially `C²`
at `(t, r)` and satisfy `∂x/∂t = u(x, y) + D Δ x` and `∂y/∂t = v(x, y) + D Δ y` with
`f(a + i b) = u(a, b) + i v(a, b)`, then `z = x + i y` satisfies `∂z/∂t = f(z) + D Δ z`. -/
theorem reactionDiffusion_complex_reduction {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {x y : ℝ → E → ℝ} {u v : ℝ → ℝ → ℝ} {f : ℂ → ℂ}
    (hf : ∀ a b : ℝ, f ((a : ℂ) + (b : ℂ) * I) = (u a b : ℂ) + (v a b : ℂ) * I)
    {D t : ℝ} {r : E} (hx_cd : ContDiffAt ℝ 2 (x t) r) (hy_cd : ContDiffAt ℝ 2 (y t) r)
    (hx : HasDerivAt (fun s ↦ x s r) (u (x t r) (y t r) + D * Δ (x t) r) t)
    (hy : HasDerivAt (fun s ↦ y s r) (v (x t r) (y t r) + D * Δ (y t) r) t) :
    HasDerivAt (fun s ↦ (x s r : ℂ) + (y s r : ℂ) * I)
      (f ((x t r : ℂ) + (y t r : ℂ) * I) +
        (D : ℂ) * Δ (fun p ↦ (x t p : ℂ) + (y t p : ℂ) * I) r) t :=
  (reactionDiffusion_complex_reduction_iff hf hx_cd hy_cd).mpr ⟨hx, hy⟩

/-- Polynomial specialization of `reactionDiffusion_complex_reduction` for `u, v ∈ ℝ[X₀, X₁]`. -/
theorem reactionDiffusion_poly_complex_reduction {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {x y : ℝ → E → ℝ} {u v : MvPolynomial (Fin 2) ℝ} {f : ℂ → ℂ}
    (hf : ∀ a b : ℝ, f ((a : ℂ) + (b : ℂ) * I) =
      (MvPolynomial.eval ![a, b] u : ℂ) + (MvPolynomial.eval ![a, b] v : ℂ) * I)
    {D t : ℝ} {r : E} (hx_cd : ContDiffAt ℝ 2 (x t) r) (hy_cd : ContDiffAt ℝ 2 (y t) r)
    (hx : HasDerivAt (fun s ↦ x s r) (MvPolynomial.eval ![x t r, y t r] u + D * Δ (x t) r) t)
    (hy : HasDerivAt (fun s ↦ y s r) (MvPolynomial.eval ![x t r, y t r] v + D * Δ (y t) r) t) :
    HasDerivAt (fun s ↦ (x s r : ℂ) + (y s r : ℂ) * I)
      (f ((x t r : ℂ) + (y t r : ℂ) * I) +
        (D : ℂ) * Δ (fun p ↦ (x t p : ℂ) + (y t p : ℂ) * I) r) t :=
  reactionDiffusion_complex_reduction (u := fun a b ↦ MvPolynomial.eval ![a, b] u)
    (v := fun a b ↦ MvPolynomial.eval ![a, b] v) hf hx_cd hy_cd hx hy

private lemma laplacian_const_mul_sin (a r : ℝ) :
    Δ (fun p : ℝ ↦ a * Real.sin p) r = -(a * Real.sin r) := by
  rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ, iteratedDeriv_one]
  have h1 : deriv (fun p : ℝ ↦ a * Real.sin p) = fun p ↦ a * Real.cos p :=
    funext fun p ↦ ((Real.hasDerivAt_sin p).const_mul a).deriv
  rw [h1]
  have h2 : HasDerivAt (fun p : ℝ ↦ a * Real.cos p) (-(a * Real.sin r)) r := by
    convert (Real.hasDerivAt_cos r).const_mul a using 1; ring
  exact h2.deriv

/-- Intended-domain witness for `reactionDiffusion_poly_complex_reduction` on `E = ℝ`: for any
`b, c, D ∈ ℝ`, the linear Cauchy--Riemann reaction `u = b x - c y`, `v = c x + b y`
(`f(z) = (b + i c) z`) admits the diffusing wave `z(t, r) = e^{(b - D) t + i c t} sin r`. -/
theorem reactionDiffusion_linearWave_witness (b c D : ℝ) :
    let u : MvPolynomial (Fin 2) ℝ := C b * X 0 - C c * X 1
    let v : MvPolynomial (Fin 2) ℝ := C c * X 0 + C b * X 1
    let f : ℂ → ℂ := fun z ↦ ((b : ℂ) + (c : ℂ) * I) * z
    let x : ℝ → ℝ → ℝ := fun t r ↦ Real.exp ((b - D) * t) * Real.cos (c * t) * Real.sin r
    let y : ℝ → ℝ → ℝ := fun t r ↦ Real.exp ((b - D) * t) * Real.sin (c * t) * Real.sin r
    SatisfiesCauchyRiemann2 u v ∧
      ∀ t r : ℝ,
        HasDerivAt (fun s ↦ (x s r : ℂ) + (y s r : ℂ) * I)
          (f ((x t r : ℂ) + (y t r : ℂ) * I) +
            (D : ℂ) * Δ (fun p ↦ (x t p : ℂ) + (y t p : ℂ) * I) r) t := by
  intro u v f x y
  refine ⟨?_, ?_⟩
  · rw [satisfiesCauchyRiemann2_iff]
    constructor <;> simp [u, v, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
      pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  · intro t r
    have hf : ∀ a₁ b₁ : ℝ, f ((a₁ : ℂ) + (b₁ : ℂ) * I) =
        (MvPolynomial.eval ![a₁, b₁] u : ℂ) + (MvPolynomial.eval ![a₁, b₁] v : ℂ) * I := by
      intro a₁ b₁
      simp only [f, u, v, map_sub, map_add, map_mul, eval_C, eval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      apply Complex.ext <;> simp; ring
    have hx_cd : ContDiffAt ℝ 2 (x t) r := contDiffAt_const.mul Real.contDiff_sin.contDiffAt
    have hy_cd : ContDiffAt ℝ 2 (y t) r := contDiffAt_const.mul Real.contDiff_sin.contDiffAt
    have hΔx : Δ (x t) r = -x t r := laplacian_const_mul_sin _ r
    have hΔy : Δ (y t) r = -y t r := laplacian_const_mul_sin _ r
    have hexp : HasDerivAt (fun s ↦ Real.exp ((b - D) * s))
        ((b - D) * Real.exp ((b - D) * t)) t := by
      convert ((hasDerivAt_id' t).const_mul (b - D)).exp using 1; ring
    have hcos : HasDerivAt (fun s ↦ Real.cos (c * s)) (-c * Real.sin (c * t)) t := by
      convert ((hasDerivAt_id' t).const_mul c).cos using 1; ring
    have hsin : HasDerivAt (fun s ↦ Real.sin (c * s)) (c * Real.cos (c * t)) t := by
      convert ((hasDerivAt_id' t).const_mul c).sin using 1; ring
    have hx : HasDerivAt (fun s ↦ x s r)
        (MvPolynomial.eval ![x t r, y t r] u + D * Δ (x t) r) t := by
      rw [hΔx]
      convert (hexp.mul hcos).mul_const (Real.sin r) using 1
      simp only [u, x, y, map_sub, map_mul, eval_C, eval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one]; ring
    have hy : HasDerivAt (fun s ↦ y s r)
        (MvPolynomial.eval ![x t r, y t r] v + D * Δ (y t) r) t := by
      rw [hΔy]
      convert (hexp.mul hsin).mul_const (Real.sin r) using 1
      simp only [v, x, y, map_add, map_mul, eval_C, eval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one]; ring
    exact reactionDiffusion_poly_complex_reduction hf hx_cd hy_cd hx hy

/-! ## Sections 5.1.2 & 5.2: Peano--Grönwall Approximation Estimates -/

/-- **Peano--Grönwall ODE approximation bound** (Sections 5.1.2 and 5.2): if `F : ℝ × ℝ → ℝ × ℝ`
is `K`-Lipschitz on `s`, `g` solves `g' = F(g)` and `f` solves `f' = G(f)` on `[a, b]` while both
trajectories remain in `s`, with `dist (G p) (F p) ≤ δ` on `s` and `dist (f a) (g a) ≤ ε₀`, then
`dist (f t) (g t) ≤ gronwallBound ε₀ K δ (t - a)` for all `t ∈ [a, b]`. -/
theorem peano_gronwall_ode_approx {F G : ℝ × ℝ → ℝ × ℝ} {s : Set (ℝ × ℝ)} {K : ℝ≥0}
    {f g : ℝ → ℝ × ℝ} {a b δ ε₀ : ℝ}
    (hF : LipschitzOnWith K F s)
    (hf : ContinuousOn f (Icc a b))
    (hf' : ∀ t ∈ Ico a b, HasDerivWithinAt f (G (f t)) (Ici t) t)
    (hg : ContinuousOn g (Icc a b))
    (hg' : ∀ t ∈ Ico a b, HasDerivWithinAt g (F (g t)) (Ici t) t)
    (hmem : ∀ t ∈ Icc a b, f t ∈ s ∧ g t ∈ s)
    (hGF : ∀ p ∈ s, dist (G p) (F p) ≤ δ)
    (hinit : dist (f a) (g a) ≤ ε₀) :
    ∀ t ∈ Icc a b, dist (f t) (g t) ≤ gronwallBound ε₀ K δ (t - a) := by
  intro t ht
  have h := dist_le_of_approx_trajectories_ODE_of_mem
    (v := fun _ ↦ F) (s := fun _ ↦ s) (K := K) (f := f) (g := g)
    (f' := fun τ ↦ G (f τ)) (g' := fun τ ↦ F (g τ)) (a := a) (b := b)
    (εf := δ) (εg := 0) (δ := ε₀)
    (fun _ _ ↦ hF) hf hf'
    (fun τ hτ ↦ hGF (f τ) (hmem τ (Ico_subset_Icc_self hτ)).1)
    (fun τ hτ ↦ (hmem τ (Ico_subset_Icc_self hτ)).1)
    hg hg' (fun τ _ ↦ by rw [dist_self])
    (fun τ hτ ↦ (hmem τ (Ico_subset_Icc_self hτ)).2)
    hinit t ht
  simpa only [add_zero] using h

/-- `HasDerivAt` version of `peano_gronwall_ode_approx` on `[a, b]`. -/
theorem peano_gronwall_ode_approx_of_hasDerivAt {F G : ℝ × ℝ → ℝ × ℝ} {s : Set (ℝ × ℝ)} {K : ℝ≥0}
    {f g : ℝ → ℝ × ℝ} {a b δ ε₀ : ℝ}
    (hF : LipschitzOnWith K F s)
    (hf' : ∀ t ∈ Icc a b, HasDerivAt f (G (f t)) t)
    (hg' : ∀ t ∈ Icc a b, HasDerivAt g (F (g t)) t)
    (hmem : ∀ t ∈ Icc a b, f t ∈ s ∧ g t ∈ s)
    (hGF : ∀ p ∈ s, dist (G p) (F p) ≤ δ)
    (hinit : dist (f a) (g a) ≤ ε₀) :
    ∀ t ∈ Icc a b, dist (f t) (g t) ≤ gronwallBound ε₀ K δ (t - a) :=
  peano_gronwall_ode_approx hF
    (fun t ht ↦ (hf' t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hf' t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht ↦ (hg' t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hg' t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    hmem hGF hinit

/-- Sharpness witness for `peano_gronwall_ode_approx`: the Cauchy--Riemann field `F(x, y) = (x, y)`
perturbed by `G(x, y) = (x + δ, y)` (`δ ≥ 0`) attains equality
`dist (f t) (g t) = gronwallBound 0 1 δ t` on `[0, T]`. -/
theorem peano_gronwall_ode_approx_sharp {δ T : ℝ} (hδ : 0 ≤ δ) :
    let F : ℝ × ℝ → ℝ × ℝ := id
    let G : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1 + δ, p.2)
    let f : ℝ → ℝ × ℝ := fun t ↦ ((1 + δ) * Real.exp t - δ, Real.exp t)
    let g : ℝ → ℝ × ℝ := fun t ↦ (Real.exp t, Real.exp t)
    (∀ t : ℝ, HasDerivAt f (G (f t)) t ∧ HasDerivAt g (F (g t)) t) ∧
      (∀ t ∈ Icc 0 T, dist (f t) (g t) ≤ gronwallBound 0 (1 : ℝ≥0) δ (t - 0)) ∧
      ∀ t ∈ Icc 0 T, dist (f t) (g t) = gronwallBound 0 (1 : ℝ≥0) δ t := by
  intro F G f g
  have hderiv : ∀ t : ℝ, HasDerivAt f (G (f t)) t ∧ HasDerivAt g (F (g t)) t := by
    intro t
    refine ⟨?_, (Real.hasDerivAt_exp t).prodMk (Real.hasDerivAt_exp t)⟩
    refine HasDerivAt.prodMk ?_ (Real.hasDerivAt_exp t)
    convert ((Real.hasDerivAt_exp t).const_mul (1 + δ)).sub_const δ using 1
    simp only [f]; ring
  have hbound : ∀ t ∈ Icc 0 T, dist (f t) (g t) ≤ gronwallBound 0 (1 : ℝ≥0) δ (t - 0) := by
    refine peano_gronwall_ode_approx_of_hasDerivAt (s := Set.univ) (F := F) (G := G)
      LipschitzWith.id.lipschitzOnWith (fun t _ ↦ (hderiv t).1) (fun t _ ↦ (hderiv t).2)
      (fun _ _ ↦ ⟨trivial, trivial⟩) ?_ ?_
    · intro p _
      simp [F, G, Prod.dist_eq, abs_of_nonneg hδ, hδ]
    · simp [f, g]
  refine ⟨hderiv, hbound, fun t ht ↦ ?_⟩
  rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
  have he : 0 ≤ Real.exp t - 1 := sub_nonneg.mpr (Real.one_le_exp ht.1)
  have h1 : (1 + δ) * Real.exp t - δ - Real.exp t = δ * (Real.exp t - 1) := by ring
  rw [h1, abs_of_nonneg (mul_nonneg hδ he), NNReal.coe_one,
    gronwallBound_of_K_ne_0 (by norm_num : (1 : ℝ) ≠ 0)]
  simp

/-- Right-hand side of the exact Cauchy--Riemann second-degree system `(eq:second01)`
(Section 5.1.2): `(1 - x² - 2 x y + y², 1 + x² - 2 x y - y²)`. -/
def secondExField (p : ℝ × ℝ) : ℝ × ℝ :=
  (1 - p.1 ^ 2 - 2 * p.1 * p.2 + p.2 ^ 2, 1 + p.1 ^ 2 - 2 * p.1 * p.2 - p.2 ^ 2)

/-- Definitional unfolding of `secondExField`. -/
theorem secondExField_def :
    secondExField = fun p : ℝ × ℝ ↦
      (1 - p.1 ^ 2 - 2 * p.1 * p.2 + p.2 ^ 2, 1 + p.1 ^ 2 - 2 * p.1 * p.2 - p.2 ^ 2) := by rfl

/-- Evaluation of `secondExField` at `(x, y)`. -/
@[simp]
theorem secondExField_apply (x y : ℝ) :
    secondExField (x, y) = (1 - x ^ 2 - 2 * x * y + y ^ 2, 1 + x ^ 2 - 2 * x * y - y ^ 2) := by
  rfl

/-- Right-hand side of the perturbed second-degree system `(eq:epsilon)` (Section 5.1.2):
`(1 - (1 + ε) x² - 2 x y + y², 1 + x² - 2 x y - y²)`. -/
def perturbedSecondExField (ε : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (1 - (1 + ε) * p.1 ^ 2 - 2 * p.1 * p.2 + p.2 ^ 2, 1 + p.1 ^ 2 - 2 * p.1 * p.2 - p.2 ^ 2)

/-- Definitional unfolding of `perturbedSecondExField`. -/
theorem perturbedSecondExField_def (ε : ℝ) :
    perturbedSecondExField ε = fun p : ℝ × ℝ ↦
      (1 - (1 + ε) * p.1 ^ 2 - 2 * p.1 * p.2 + p.2 ^ 2,
        1 + p.1 ^ 2 - 2 * p.1 * p.2 - p.2 ^ 2) := by rfl

/-- Evaluation of `perturbedSecondExField ε` at `(x, y)`. -/
@[simp]
theorem perturbedSecondExField_apply (ε x y : ℝ) :
    perturbedSecondExField ε (x, y) =
      (1 - (1 + ε) * x ^ 2 - 2 * x * y + y ^ 2, 1 + x ^ 2 - 2 * x * y - y ^ 2) := by rfl

/-- At `ε = 0`, `perturbedSecondExField 0` equals `secondExField`. -/
@[simp]
theorem perturbedSecondExField_zero : perturbedSecondExField 0 = secondExField := by
  ext p <;> simp [perturbedSecondExField_def, secondExField_def]

private lemma abs_fst_le_of_mem_closedBall {p : ℝ × ℝ} {R : ℝ}
    (hp : p ∈ Metric.closedBall (0 : ℝ × ℝ) R) : |p.1| ≤ R := by
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hp
  exact le_trans (le_max_left _ _) hp

private lemma abs_snd_le_of_mem_closedBall {p : ℝ × ℝ} {R : ℝ}
    (hp : p ∈ Metric.closedBall (0 : ℝ × ℝ) R) : |p.2| ≤ R := by
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hp
  exact le_trans (le_max_right _ _) hp

private lemma abs_four_sum_le (a b c d B : ℝ)
    (ha : |a| ≤ B) (hb : |b| ≤ B) (hc : |c| ≤ B) (hd : |d| ≤ B) :
    |a + b + c + d| ≤ 4 * B := by
  calc |a + b + c + d|
      ≤ |a + b + c| + |d| := abs_add_le _ _
    _ ≤ |a + b| + |c| + |d| := by gcongr; exact abs_add_le _ _
    _ ≤ |a| + |b| + |c| + |d| := by gcongr; exact abs_add_le _ _
    _ ≤ 4 * B := by linarith

/-- On the closed ball of radius `R ≥ 0` in `ℝ × ℝ`, `secondExField` is Lipschitz with explicit
constant `Real.toNNReal (8 * R)` (numerically `8 * R`). -/
theorem lipschitzOnWith_secondExField {R : ℝ} (hR : 0 ≤ R) :
    LipschitzOnWith (Real.toNNReal (8 * R)) secondExField (Metric.closedBall (0 : ℝ × ℝ) R) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro p hp q hq
  rw [Real.coe_toNNReal _ (by positivity)]
  have hx₁ : |p.1| ≤ R := abs_fst_le_of_mem_closedBall hp
  have hy₁ : |p.2| ≤ R := abs_snd_le_of_mem_closedBall hp
  have hx₂ : |q.1| ≤ R := abs_fst_le_of_mem_closedBall hq
  have hy₂ : |q.2| ≤ R := abs_snd_le_of_mem_closedBall hq
  have hdx : |p.1 - q.1| ≤ dist p q := by rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
  have hdy : |p.2 - q.2| ≤ dist p q := by rw [Prod.dist_eq, Real.dist_eq]; exact le_max_right _ _
  have ha : |(p.1 - q.1) * (p.1 + q.1)| ≤ 2 * R * dist p q := by
    rw [abs_mul]
    calc |p.1 - q.1| * |p.1 + q.1|
        ≤ dist p q * (|p.1| + |q.1|) := mul_le_mul hdx (abs_add_le _ _) (abs_nonneg _) dist_nonneg
      _ ≤ dist p q * (R + R) := by gcongr
      _ = 2 * R * dist p q := by ring
  have hb : |-(2 * (p.1 - q.1) * p.2)| ≤ 2 * R * dist p q := by
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith [abs_nonneg (p.1 - q.1), abs_nonneg p.2]
  have hc : |-(2 * q.1 * (p.2 - q.2))| ≤ 2 * R * dist p q := by
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith [abs_nonneg (p.2 - q.2), abs_nonneg q.1]
  have hd : |(p.2 - q.2) * (p.2 + q.2)| ≤ 2 * R * dist p q := by
    rw [abs_mul]
    calc |p.2 - q.2| * |p.2 + q.2|
        ≤ dist p q * (|p.2| + |q.2|) := mul_le_mul hdy (abs_add_le _ _) (abs_nonneg _) dist_nonneg
      _ ≤ dist p q * (R + R) := by gcongr
      _ = 2 * R * dist p q := by ring
  have hna : |-((p.1 - q.1) * (p.1 + q.1))| ≤ 2 * R * dist p q := by rwa [abs_neg]
  have hnd : |-((p.2 - q.2) * (p.2 + q.2))| ≤ 2 * R * dist p q := by rwa [abs_neg]
  rw [Prod.dist_eq, secondExField_def, Real.dist_eq, Real.dist_eq]
  refine max_le ?_ ?_
  · have heq :
        (1 - p.1 ^ 2 - 2 * p.1 * p.2 + p.2 ^ 2) - (1 - q.1 ^ 2 - 2 * q.1 * q.2 + q.2 ^ 2) =
          -((p.1 - q.1) * (p.1 + q.1)) + -(2 * (p.1 - q.1) * p.2) +
            -(2 * q.1 * (p.2 - q.2)) + (p.2 - q.2) * (p.2 + q.2) := by ring
    rw [heq]
    linarith [abs_four_sum_le _ _ _ _ (2 * R * dist p q) hna hb hc hd]
  · have heq :
        (1 + p.1 ^ 2 - 2 * p.1 * p.2 - p.2 ^ 2) - (1 + q.1 ^ 2 - 2 * q.1 * q.2 - q.2 ^ 2) =
          (p.1 - q.1) * (p.1 + q.1) + -(2 * (p.1 - q.1) * p.2) +
            -(2 * q.1 * (p.2 - q.2)) + -((p.2 - q.2) * (p.2 + q.2)) := by ring
    rw [heq]
    linarith [abs_four_sum_le _ _ _ _ (2 * R * dist p q) ha hb hc hnd]

/-- Pointwise perturbation bound on `Metric.closedBall 0 R` (`R ≥ 0`):
`dist (perturbedSecondExField ε p) (secondExField p) ≤ |ε| * R²`. -/
theorem dist_perturbedSecondExField_le {ε R : ℝ} (hR : 0 ≤ R) {p : ℝ × ℝ}
    (hp : p ∈ Metric.closedBall (0 : ℝ × ℝ) R) :
    dist (perturbedSecondExField ε p) (secondExField p) ≤ |ε| * R ^ 2 := by
  have hx : |p.1| ≤ R := abs_fst_le_of_mem_closedBall hp
  rw [Prod.dist_eq, perturbedSecondExField_def, secondExField_def, dist_self,
    max_eq_left dist_nonneg, Real.dist_eq]
  have heq :
      (1 - (1 + ε) * p.1 ^ 2 - 2 * p.1 * p.2 + p.2 ^ 2) -
        (1 - p.1 ^ 2 - 2 * p.1 * p.2 + p.2 ^ 2) = -(ε * p.1 ^ 2) := by ring
  rw [heq, abs_neg, abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg p.1]) (abs_nonneg ε)

/-- **Section 5.1.2 Peano--Grönwall bound for `(eq:epsilon)`**: trajectories `f` of `(eq:epsilon)`
and `g` of `(eq:second01)` staying in `Metric.closedBall 0 R` (`R ≥ 0`) on `[0, T]` with
`dist (f 0) (g 0) ≤ ε₀` satisfy `dist (f t) (g t) ≤ gronwallBound ε₀ (8 * R) (|ε| * R²) t`. -/
theorem peano_gronwall_perturbed_secondEx {ε R T ε₀ : ℝ} (hR : 0 ≤ R) {f g : ℝ → ℝ × ℝ}
    (hf : ContinuousOn f (Icc 0 T))
    (hf' : ∀ t ∈ Ico 0 T, HasDerivWithinAt f (perturbedSecondExField ε (f t)) (Ici t) t)
    (hg : ContinuousOn g (Icc 0 T))
    (hg' : ∀ t ∈ Ico 0 T, HasDerivWithinAt g (secondExField (g t)) (Ici t) t)
    (hmem : ∀ t ∈ Icc 0 T,
      f t ∈ Metric.closedBall (0 : ℝ × ℝ) R ∧ g t ∈ Metric.closedBall (0 : ℝ × ℝ) R)
    (hinit : dist (f 0) (g 0) ≤ ε₀) :
    ∀ t ∈ Icc 0 T, dist (f t) (g t) ≤ gronwallBound ε₀ (8 * R) (|ε| * R ^ 2) t := by
  intro t ht
  have h := peano_gronwall_ode_approx (lipschitzOnWith_secondExField hR)
    hf hf' hg hg' hmem (fun p hp ↦ dist_perturbedSecondExField_le hR hp) hinit t ht
  simpa only [sub_zero, Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ 8 * R)] using h

/-- Elementary upper bound `gronwallBound 0 K δ τ ≤ δ * τ * exp (K * τ)` for `K, δ ≥ 0`. -/
theorem gronwallBound_zero_le_mul_exp {K δ τ : ℝ} (hK : 0 ≤ K) (hδ : 0 ≤ δ) :
    gronwallBound 0 K δ τ ≤ δ * τ * Real.exp (K * τ) := by
  by_cases hK0 : K = 0
  · subst hK0; rw [gronwallBound_K0]; simp
  · have hKpos : 0 < K := lt_of_le_of_ne hK (Ne.symm hK0)
    rw [gronwallBound_of_K_ne_0 hK0]
    simp only [zero_mul, zero_add]
    have hexp : 1 - K * τ ≤ Real.exp (-(K * τ)) := by linarith [Real.add_one_le_exp (-(K * τ))]
    have hmul : (1 - K * τ) * Real.exp (K * τ) ≤ 1 := by
      calc (1 - K * τ) * Real.exp (K * τ)
          ≤ Real.exp (-(K * τ)) * Real.exp (K * τ) :=
            mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hdiv : (Real.exp (K * τ) - 1) / K ≤ τ * Real.exp (K * τ) := by
      rw [div_le_iff₀ hKpos]; linarith
    calc δ / K * (Real.exp (K * τ) - 1)
        = δ * ((Real.exp (K * τ) - 1) / K) := by ring
      _ ≤ δ * (τ * Real.exp (K * τ)) := mul_le_mul_of_nonneg_left hdiv hδ
      _ = δ * τ * Real.exp (K * τ) := by ring

/-- **Section 5.2 uniform approximation on `[0, T]`** (`_main.tex`, L1001--1002): for any `T ≥ 0`,
`R ≥ 0`, and `η > 0`, there exists `ε₀ > 0` such that whenever `|ε| ≤ ε₀`, any solutions `f` of
`(eq:epsilon)` and `g` of `(eq:second01)` with `f 0 = g 0` staying in `Metric.closedBall 0 R`
satisfy `dist (f t) (g t) < η` for all `t ∈ [0, T]`. -/
theorem peano_gronwall_perturbed_secondEx_arbitrarily_small {T R η : ℝ}
    (hT : 0 ≤ T) (hR : 0 ≤ R) (hη : 0 < η) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {ε : ℝ}, |ε| ≤ ε₀ →
        ∀ {f g : ℝ → ℝ × ℝ},
          ContinuousOn f (Icc 0 T) →
          (∀ t ∈ Ico 0 T, HasDerivWithinAt f (perturbedSecondExField ε (f t)) (Ici t) t) →
          ContinuousOn g (Icc 0 T) →
          (∀ t ∈ Ico 0 T, HasDerivWithinAt g (secondExField (g t)) (Ici t) t) →
          (∀ t ∈ Icc 0 T,
            f t ∈ Metric.closedBall (0 : ℝ × ℝ) R ∧ g t ∈ Metric.closedBall (0 : ℝ × ℝ) R) →
          f 0 = g 0 →
          ∀ t ∈ Icc 0 T, dist (f t) (g t) < η := by
  let M : ℝ := (R ^ 2 + 1) * (T + 1) * Real.exp (8 * R * T)
  have hMpos : 0 < M := by positivity
  refine ⟨η / M, div_pos hη hMpos, fun {ε} hε {f g} hf hf' hg hg' hmem h0 t ht ↦ ?_⟩
  have hgron : dist (f t) (g t) ≤ gronwallBound 0 (8 * R) (|ε| * R ^ 2) t :=
    peano_gronwall_perturbed_secondEx hR hf hf' hg hg' hmem (by rw [h0, dist_self]) t ht
  have hmono : gronwallBound 0 (8 * R) (|ε| * R ^ 2) t ≤
      gronwallBound 0 (8 * R) (|ε| * R ^ 2) T :=
    gronwallBound_mono le_rfl (by positivity) (by positivity) ht.2
  have hupper : gronwallBound 0 (8 * R) (|ε| * R ^ 2) T ≤
      |ε| * R ^ 2 * T * Real.exp (8 * R * T) :=
    gronwallBound_zero_le_mul_exp (by positivity) (by positivity)
  have hlt : R ^ 2 * T * Real.exp (8 * R * T) < M :=
    mul_lt_mul_of_pos_right (by nlinarith) (Real.exp_pos _)
  have hprod : |ε| * (R ^ 2 * T * Real.exp (8 * R * T)) < η := by
    by_cases hε0 : |ε| = 0
    · rw [hε0, zero_mul]; exact hη
    · have hεpos : 0 < |ε| := lt_of_le_of_ne (abs_nonneg ε) (Ne.symm hε0)
      calc |ε| * (R ^ 2 * T * Real.exp (8 * R * T))
          < |ε| * M := mul_lt_mul_of_pos_left hlt hεpos
        _ ≤ (η / M) * M := mul_le_mul_of_nonneg_right hε hMpos.le
        _ = η := div_mul_cancel₀ η hMpos.ne'
  calc dist (f t) (g t)
      ≤ gronwallBound 0 (8 * R) (|ε| * R ^ 2) t := hgron
    _ ≤ gronwallBound 0 (8 * R) (|ε| * R ^ 2) T := hmono
    _ ≤ |ε| * R ^ 2 * T * Real.exp (8 * R * T) := hupper
    _ = |ε| * (R ^ 2 * T * Real.exp (8 * R * T)) := by ring
    _ < η := hprod

/-! ## Section 5.2: Calogero--Payandeh Comparison and Explicit Non-CR Example -/

/-- First quadratic right-hand side `(eq:CP1)` of Calogero--Payandeh:
`c₁₁ x₁² + c₁₂ x₁ x₂ + c₁₃ x₂² + c₁₄ x₁ + c₁₅ x₂ + c₁₆`. -/
noncomputable def cpPolyU (c₁₁ c₁₂ c₁₃ c₁₄ c₁₅ c₁₆ : ℝ) : MvPolynomial (Fin 2) ℝ :=
  C c₁₁ * X 0 ^ 2 + C c₁₂ * X 0 * X 1 + C c₁₃ * X 1 ^ 2 + C c₁₄ * X 0 + C c₁₅ * X 1 + C c₁₆

/-- Definitional unfolding of `cpPolyU`. -/
theorem cpPolyU_def (c₁₁ c₁₂ c₁₃ c₁₄ c₁₅ c₁₆ : ℝ) :
    cpPolyU c₁₁ c₁₂ c₁₃ c₁₄ c₁₅ c₁₆ =
      C c₁₁ * X 0 ^ 2 + C c₁₂ * X 0 * X 1 + C c₁₃ * X 1 ^ 2 +
        C c₁₄ * X 0 + C c₁₅ * X 1 + C c₁₆ := by rfl

/-- Evaluation of `cpPolyU` at `![x, y]`. -/
@[simp]
theorem eval_cpPolyU (c₁₁ c₁₂ c₁₃ c₁₄ c₁₅ c₁₆ x y : ℝ) :
    MvPolynomial.eval ![x, y] (cpPolyU c₁₁ c₁₂ c₁₃ c₁₄ c₁₅ c₁₆) =
      c₁₁ * x ^ 2 + c₁₂ * x * y + c₁₃ * y ^ 2 + c₁₄ * x + c₁₅ * y + c₁₆ := by
  simp [cpPolyU_def]

/-- Second quadratic right-hand side `(eq:CP2)` of Calogero--Payandeh:
`c₂₁ x₁² + c₂₂ x₁ x₂ + c₂₃ x₂² + c₂₄ x₁ + c₂₅ x₂ + c₂₆`. -/
noncomputable def cpPolyV (c₂₁ c₂₂ c₂₃ c₂₄ c₂₅ c₂₆ : ℝ) : MvPolynomial (Fin 2) ℝ :=
  C c₂₁ * X 0 ^ 2 + C c₂₂ * X 0 * X 1 + C c₂₃ * X 1 ^ 2 + C c₂₄ * X 0 + C c₂₅ * X 1 + C c₂₆

/-- Definitional unfolding of `cpPolyV`. -/
theorem cpPolyV_def (c₂₁ c₂₂ c₂₃ c₂₄ c₂₅ c₂₆ : ℝ) :
    cpPolyV c₂₁ c₂₂ c₂₃ c₂₄ c₂₅ c₂₆ =
      C c₂₁ * X 0 ^ 2 + C c₂₂ * X 0 * X 1 + C c₂₃ * X 1 ^ 2 +
        C c₂₄ * X 0 + C c₂₅ * X 1 + C c₂₆ := by rfl

/-- Evaluation of `cpPolyV` at `![x, y]`. -/
@[simp]
theorem eval_cpPolyV (c₂₁ c₂₂ c₂₃ c₂₄ c₂₅ c₂₆ x y : ℝ) :
    MvPolynomial.eval ![x, y] (cpPolyV c₂₁ c₂₂ c₂₃ c₂₄ c₂₅ c₂₆) =
      c₂₁ * x ^ 2 + c₂₂ * x * y + c₂₃ * y ^ 2 + c₂₄ * x + c₂₅ * y + c₂₆ := by
  simp [cpPolyV_def]

/-- The four algebraic compatibility equations `(eq:CPequ1)`--`(eq:CPequ4)` of the
Calogero--Payandeh solvability criterion (Section 5.2, L940--943). -/
def SatisfiesCPConditions (c₁₁ c₁₂ c₁₃ c₁₄ c₁₅ c₂₁ c₂₂ c₂₃ c₂₄ c₂₅ : ℝ) : Prop :=
  4 * c₁₃ * c₂₁ - c₁₂ * c₂₂ = 0 ∧
  2 * (-c₁₂ + 2 * c₂₃) * c₂₁ + (2 * c₁₁ - c₂₂) * c₂₂ = 0 ∧
  c₂₄ * (2 * c₁₁ - c₂₂) + 2 * c₂₁ * (c₂₅ - c₁₄) = 0 ∧
  c₁₂ * c₂₄ - 2 * c₁₅ * c₂₁ = 0

/-- Definitional unfolding of `SatisfiesCPConditions`. -/
theorem satisfiesCPConditions_def (c₁₁ c₁₂ c₁₃ c₁₄ c₁₅ c₂₁ c₂₂ c₂₃ c₂₄ c₂₅ : ℝ) :
    SatisfiesCPConditions c₁₁ c₁₂ c₁₃ c₁₄ c₁₅ c₂₁ c₂₂ c₂₃ c₂₄ c₂₅ =
      (4 * c₁₃ * c₂₁ - c₁₂ * c₂₂ = 0 ∧
       2 * (-c₁₂ + 2 * c₂₃) * c₂₁ + (2 * c₁₁ - c₂₂) * c₂₂ = 0 ∧
       c₂₄ * (2 * c₁₁ - c₂₂) + 2 * c₂₁ * (c₂₅ - c₁₄) = 0 ∧
       c₁₂ * c₂₄ - 2 * c₁₅ * c₂₁ = 0) := by rfl

/-- Equational characterization of `SatisfiesCPConditions`. -/
@[simp]
theorem satisfiesCPConditions_iff {c₁₁ c₁₂ c₁₃ c₁₄ c₁₅ c₂₁ c₂₂ c₂₃ c₂₄ c₂₅ : ℝ} :
    SatisfiesCPConditions c₁₁ c₁₂ c₁₃ c₁₄ c₁₅ c₂₁ c₂₂ c₂₃ c₂₄ c₂₅ ↔
      4 * c₁₃ * c₂₁ - c₁₂ * c₂₂ = 0 ∧
      2 * (-c₁₂ + 2 * c₂₃) * c₂₁ + (2 * c₁₁ - c₂₂) * c₂₂ = 0 ∧
      c₂₄ * (2 * c₁₁ - c₂₂) + 2 * c₂₁ * (c₂₅ - c₁₄) = 0 ∧
      c₁₂ * c₂₄ - 2 * c₁₅ * c₂₁ = 0 := by rfl

private lemma pderiv_zero_cpPoly (a b c d e f : ℝ) :
    pderiv 0 (C a * X 0 ^ 2 + C b * X 0 * X 1 + C c * X 1 ^ 2 +
        C d * X 0 + C e * X 1 + C f : MvPolynomial (Fin 2) ℝ) =
      2 * C a * X 0 + C b * X 1 + C d := by
  simp only [map_add, pderiv_mul, pderiv_C, pderiv_pow, pderiv_X_self,
    pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), Nat.cast_ofNat]; ring

private lemma pderiv_one_cpPoly (a b c d e f : ℝ) :
    pderiv 1 (C a * X 0 ^ 2 + C b * X 0 * X 1 + C c * X 1 ^ 2 +
        C d * X 0 + C e * X 1 + C f : MvPolynomial (Fin 2) ℝ) =
      C b * X 0 + 2 * C c * X 1 + C e := by
  simp only [map_add, pderiv_mul, pderiv_C, pderiv_pow, pderiv_X_self,
    pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), Nat.cast_ofNat]; ring

/-- Exact Cauchy--Riemann coefficient relations on `(eq:CP1)`--`(eq:CP2)` (Section 5.2,
L956--961): `2 c₁₁ - c₂₂ = 0`, `2 c₂₃ - c₁₂ = 0`, `c₁₄ - c₂₅ = 0`, `2 c₂₁ = -c₁₂`,
`2 c₁₃ = -c₂₂`, `c₁₅ = -c₂₄`. -/
theorem satisfiesCauchyRiemann2_cpPoly_iff
    (c₁₁ c₁₂ c₁₃ c₁₄ c₁₅ c₁₆ c₂₁ c₂₂ c₂₃ c₂₄ c₂₅ c₂₆ : ℝ) :
    SatisfiesCauchyRiemann2 (cpPolyU c₁₁ c₁₂ c₁₃ c₁₄ c₁₅ c₁₆)
        (cpPolyV c₂₁ c₂₂ c₂₃ c₂₄ c₂₅ c₂₆) ↔
      2 * c₁₁ - c₂₂ = 0 ∧ 2 * c₂₃ - c₁₂ = 0 ∧ c₁₄ - c₂₅ = 0 ∧
      2 * c₂₁ = -c₁₂ ∧ 2 * c₁₃ = -c₂₂ ∧ c₁₅ = -c₂₄ := by
  rw [satisfiesCauchyRiemann2_iff, cpPolyU_def, cpPolyV_def, pderiv_zero_cpPoly,
    pderiv_one_cpPoly, pderiv_one_cpPoly, pderiv_zero_cpPoly]
  constructor
  · rintro ⟨h1, h2⟩
    have h1_00 := congrArg (MvPolynomial.eval (![0, 0] : Fin 2 → ℝ)) h1
    have h1_10 := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → ℝ)) h1
    have h1_01 := congrArg (MvPolynomial.eval (![0, 1] : Fin 2 → ℝ)) h1
    have h2_00 := congrArg (MvPolynomial.eval (![0, 0] : Fin 2 → ℝ)) h2
    have h2_10 := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → ℝ)) h2
    have h2_01 := congrArg (MvPolynomial.eval (![0, 1] : Fin 2 → ℝ)) h2
    simp only [map_add, map_mul, map_ofNat, eval_C, eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, mul_one, zero_add, add_zero] at h1_00 h1_10 h1_01
    simp only [map_add, map_mul, map_neg, map_ofNat, eval_C, eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, mul_one, zero_add, add_zero] at h2_00 h2_10 h2_01
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    have hc₁ : (2 * C c₁₁ : MvPolynomial (Fin 2) ℝ) = C c₂₂ := by
      rw [← map_ofNat C 2, ← map_mul]; congr 1; linarith
    have hc₂ : (C c₁₂ : MvPolynomial (Fin 2) ℝ) = 2 * C c₂₃ := by
      rw [← map_ofNat C 2, ← map_mul]; congr 1; linarith
    have hc₃ : (C c₁₄ : MvPolynomial (Fin 2) ℝ) = C c₂₅ := by congr 1; linarith
    have hc₄ : (C c₁₂ : MvPolynomial (Fin 2) ℝ) = -(2 * C c₂₁) := by
      rw [← map_ofNat C 2, ← map_mul, ← map_neg]; congr 1; linarith
    have hc₅ : (2 * C c₁₃ : MvPolynomial (Fin 2) ℝ) = -C c₂₂ := by
      rw [← map_ofNat C 2, ← map_mul, ← map_neg, h5]
    have hc₆ : (C c₁₅ : MvPolynomial (Fin 2) ℝ) = -C c₂₄ := by
      rw [← map_neg, h6]
    exact ⟨by rw [hc₁, hc₂, hc₃], by rw [hc₄, hc₅, hc₆]; ring⟩

/-- **Section 5.2 comparison theorem** (`_main.tex`, L950--963): every quadratic system
`(eq:CP1)`--`(eq:CP2)` satisfying `SatisfiesCauchyRiemann2` satisfies `SatisfiesCPConditions`. -/
theorem satisfiesCPConditions_of_cauchyRiemann
    {c₁₁ c₁₂ c₁₃ c₁₄ c₁₅ c₁₆ c₂₁ c₂₂ c₂₃ c₂₄ c₂₅ c₂₆ : ℝ}
    (hcr : SatisfiesCauchyRiemann2 (cpPolyU c₁₁ c₁₂ c₁₃ c₁₄ c₁₅ c₁₆)
      (cpPolyV c₂₁ c₂₂ c₂₃ c₂₄ c₂₅ c₂₆)) :
    SatisfiesCPConditions c₁₁ c₁₂ c₁₃ c₁₄ c₁₅ c₂₁ c₂₂ c₂₃ c₂₄ c₂₅ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
    (satisfiesCauchyRiemann2_cpPoly_iff c₁₁ c₁₂ c₁₃ c₁₄ c₁₅ c₁₆
      c₂₁ c₂₂ c₂₃ c₂₄ c₂₅ c₂₆).mp hcr
  rw [satisfiesCPConditions_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination 2 * c₂₁ * h5 - c₂₂ * h4
  · linear_combination 2 * c₂₁ * h2 + c₂₂ * h1
  · linear_combination c₂₄ * h1 - 2 * c₂₁ * h3
  · linear_combination -c₁₅ * h4 + c₁₂ * h6

/-- First right-hand-side polynomial `1 + 2 x + 2 x² + y + 2 x y + 2 y²` of `(eq:ex1)`. -/
noncomputable def cpExPolyU : MvPolynomial (Fin 2) ℝ :=
  1 + 2 * X 0 + 2 * X 0 ^ 2 + X 1 + 2 * X 0 * X 1 + 2 * X 1 ^ 2

/-- Definitional unfolding of `cpExPolyU`. -/
theorem cpExPolyU_def :
    cpExPolyU = 1 + 2 * X 0 + 2 * X 0 ^ 2 + X 1 + 2 * X 0 * X 1 + 2 * X 1 ^ 2 := by rfl

/-- Evaluation of `cpExPolyU` at `![x, y]`. -/
@[simp]
theorem eval_cpExPolyU (x y : ℝ) :
    MvPolynomial.eval ![x, y] cpExPolyU =
      1 + 2 * x + 2 * x ^ 2 + y + 2 * x * y + 2 * y ^ 2 := by
  simp [cpExPolyU_def]

/-- `cpExPolyU` equals `cpPolyU 2 2 2 2 1 1`. -/
theorem cpExPolyU_eq_cpPolyU : cpExPolyU = cpPolyU 2 2 2 2 1 1 := by
  rw [cpExPolyU_def, cpPolyU_def]; simp only [map_ofNat, map_one, one_mul]; ring

/-- Second right-hand-side polynomial `1 + x + x² + 2 y + 4 x y + y²` of `(eq:ex2)`. -/
noncomputable def cpExPolyV : MvPolynomial (Fin 2) ℝ :=
  1 + X 0 + X 0 ^ 2 + 2 * X 1 + 4 * X 0 * X 1 + X 1 ^ 2

/-- Definitional unfolding of `cpExPolyV`. -/
theorem cpExPolyV_def :
    cpExPolyV = 1 + X 0 + X 0 ^ 2 + 2 * X 1 + 4 * X 0 * X 1 + X 1 ^ 2 := by rfl

/-- Evaluation of `cpExPolyV` at `![x, y]`. -/
@[simp]
theorem eval_cpExPolyV (x y : ℝ) :
    MvPolynomial.eval ![x, y] cpExPolyV =
      1 + x + x ^ 2 + 2 * y + 4 * x * y + y ^ 2 := by
  simp [cpExPolyV_def]

/-- `cpExPolyV` equals `cpPolyV 1 4 1 1 2 1`. -/
theorem cpExPolyV_eq_cpPolyV : cpExPolyV = cpPolyV 1 4 1 1 2 1 := by
  rw [cpExPolyV_def, cpPolyV_def]; simp only [map_ofNat, map_one, one_mul]; ring

/-- The system `(eq:ex1)`--`(eq:ex2)` does not satisfy `SatisfiesCauchyRiemann2` (L975). -/
theorem not_satisfiesCauchyRiemann2_cpEx : ¬ SatisfiesCauchyRiemann2 cpExPolyU cpExPolyV := by
  rw [cpExPolyU_eq_cpPolyU, cpExPolyV_eq_cpPolyV, satisfiesCauchyRiemann2_cpPoly_iff]; norm_num

/-- The system `(eq:ex1)`--`(eq:ex2)` satisfies `SatisfiesCPConditions` (L975). -/
theorem satisfiesCPConditions_cpEx : SatisfiesCPConditions 2 2 2 2 1 1 4 1 1 2 := by
  rw [satisfiesCPConditions_iff]; norm_num

/-- Common denominator of the closed-form solution `(x(t), y(t))` to `(eq:ex1)`--`(eq:ex2)`
(Section 5.2, L978--982). -/
noncomputable def cpExDenom (t : ℝ) : ℝ :=
  3 * (Real.exp t - 2) *
    (7 * Real.sqrt 15 * Real.sin (Real.sqrt 15 * t) + 71 * Real.cos (Real.sqrt 15 * t) - 76)

/-- Definitional unfolding of `cpExDenom`. -/
theorem cpExDenom_def (t : ℝ) :
    cpExDenom t =
      3 * (Real.exp t - 2) *
        (7 * Real.sqrt 15 * Real.sin (Real.sqrt 15 * t) +
          71 * Real.cos (Real.sqrt 15 * t) - 76) := by rfl

/-- First coordinate `x(t)` of the closed-form solution to `(eq:ex1)`--`(eq:ex2)` (L977--979). -/
noncomputable def cpExX (t : ℝ) : ℝ :=
  (57 * (3 * Real.exp t - 2) +
      Real.sqrt 15 * (2 * Real.exp t - 25) * Real.sin (Real.sqrt 15 * t) -
      3 * (62 * Real.exp t - 53) * Real.cos (Real.sqrt 15 * t)) /
    cpExDenom t

/-- Definitional unfolding of `cpExX`. -/
theorem cpExX_def (t : ℝ) :
    cpExX t =
      (57 * (3 * Real.exp t - 2) +
          Real.sqrt 15 * (2 * Real.exp t - 25) * Real.sin (Real.sqrt 15 * t) -
          3 * (62 * Real.exp t - 53) * Real.cos (Real.sqrt 15 * t)) /
        cpExDenom t := by rfl

/-- Second coordinate `y(t)` of the closed-form solution to `(eq:ex1)`--`(eq:ex2)` (L980--982). -/
noncomputable def cpExY (t : ℝ) : ℝ :=
  (-57 * (Real.exp t + 2) +
      Real.sqrt 15 * (23 * Real.exp t - 25) * Real.sin (Real.sqrt 15 * t) +
      3 * (9 * Real.exp t + 53) * Real.cos (Real.sqrt 15 * t)) /
    cpExDenom t

/-- Definitional unfolding of `cpExY`. -/
theorem cpExY_def (t : ℝ) :
    cpExY t =
      (-57 * (Real.exp t + 2) +
          Real.sqrt 15 * (23 * Real.exp t - 25) * Real.sin (Real.sqrt 15 * t) +
          3 * (9 * Real.exp t + 53) * Real.cos (Real.sqrt 15 * t)) /
        cpExDenom t := by rfl

/-- At `t = 0`, `cpExDenom 0 = 15`. -/
theorem cpExDenom_zero : cpExDenom 0 = 15 := by
  simp only [cpExDenom_def, Real.exp_zero, mul_zero, Real.sin_zero, Real.cos_zero]; norm_num

/-- At `t = 0`, `cpExX 0 = 2`. -/
theorem cpExX_zero : cpExX 0 = 2 := by
  rw [cpExX_def, cpExDenom_zero]
  simp only [Real.exp_zero, mul_zero, Real.sin_zero, Real.cos_zero]; norm_num

/-- At `t = 0`, `cpExY 0 = 1`. -/
theorem cpExY_zero : cpExY 0 = 1 := by
  rw [cpExY_def, cpExDenom_zero]
  simp only [Real.exp_zero, mul_zero, Real.sin_zero, Real.cos_zero]; norm_num

private lemma hasDerivAt_sqrt15_mul (t : ℝ) :
    HasDerivAt (fun s ↦ Real.sqrt 15 * s) (Real.sqrt 15) t := by
  simpa using (hasDerivAt_id t).const_mul (Real.sqrt 15)

private lemma hasDerivAt_cpExDenom (t : ℝ) :
    HasDerivAt cpExDenom
      (3 * Real.exp t *
          (7 * Real.sqrt 15 * Real.sin (Real.sqrt 15 * t) +
            71 * Real.cos (Real.sqrt 15 * t) - 76) +
        3 * (Real.exp t - 2) *
          (7 * Real.sqrt 15 * (Real.cos (Real.sqrt 15 * t) * Real.sqrt 15) +
            71 * (-Real.sin (Real.sqrt 15 * t) * Real.sqrt 15))) t := by
  have he : HasDerivAt (fun s ↦ 3 * (Real.exp s - 2)) (3 * Real.exp t) t :=
    ((Real.hasDerivAt_exp t).sub_const 2).const_mul 3
  have harg := hasDerivAt_sqrt15_mul t
  exact he.mul (((harg.sin.const_mul (7 * Real.sqrt 15)).add
    (harg.cos.const_mul 71)).sub_const 76)

private lemma hasDerivAt_cpExNumX (t : ℝ) :
    HasDerivAt
      (fun s ↦ 57 * (3 * Real.exp s - 2) +
        Real.sqrt 15 * (2 * Real.exp s - 25) * Real.sin (Real.sqrt 15 * s) -
        3 * (62 * Real.exp s - 53) * Real.cos (Real.sqrt 15 * s))
      (57 * (3 * Real.exp t) +
        (Real.sqrt 15 * (2 * Real.exp t) * Real.sin (Real.sqrt 15 * t) +
          Real.sqrt 15 * (2 * Real.exp t - 25) * (Real.cos (Real.sqrt 15 * t) * Real.sqrt 15)) -
        (3 * (62 * Real.exp t) * Real.cos (Real.sqrt 15 * t) +
          3 * (62 * Real.exp t - 53) * (-Real.sin (Real.sqrt 15 * t) * Real.sqrt 15))) t := by
  have harg := hasDerivAt_sqrt15_mul t
  have h1 := (((Real.hasDerivAt_exp t).const_mul 3).sub_const 2).const_mul 57
  have h2 := (((Real.hasDerivAt_exp t).const_mul 2).sub_const 25).const_mul (Real.sqrt 15)
  have h3 := (((Real.hasDerivAt_exp t).const_mul 62).sub_const 53).const_mul 3
  exact (h1.add (h2.mul harg.sin)).sub (h3.mul harg.cos)

private lemma hasDerivAt_cpExNumY (t : ℝ) :
    HasDerivAt
      (fun s ↦ -57 * (Real.exp s + 2) +
        Real.sqrt 15 * (23 * Real.exp s - 25) * Real.sin (Real.sqrt 15 * s) +
        3 * (9 * Real.exp s + 53) * Real.cos (Real.sqrt 15 * s))
      (-57 * Real.exp t +
        (Real.sqrt 15 * (23 * Real.exp t) * Real.sin (Real.sqrt 15 * t) +
          Real.sqrt 15 * (23 * Real.exp t - 25) * (Real.cos (Real.sqrt 15 * t) * Real.sqrt 15)) +
        (3 * (9 * Real.exp t) * Real.cos (Real.sqrt 15 * t) +
          3 * (9 * Real.exp t + 53) * (-Real.sin (Real.sqrt 15 * t) * Real.sqrt 15))) t := by
  have harg := hasDerivAt_sqrt15_mul t
  have h1 := ((Real.hasDerivAt_exp t).add_const 2).const_mul (-57)
  have h2 := (((Real.hasDerivAt_exp t).const_mul 23).sub_const 25).const_mul (Real.sqrt 15)
  have h3 := (((Real.hasDerivAt_exp t).const_mul 9).add_const 53).const_mul 3
  exact (h1.add (h2.mul harg.sin)).add (h3.mul harg.cos)

/-- **Section 5.2 explicit non-CR solution verification**: at every `t ∈ ℝ` where `cpExDenom t ≠ 0`
(in particular at `t = 0`, where `cpExDenom 0 = 15`), `(cpExX, cpExY)` solves the non-CR
Calogero--Payandeh system `(eq:ex1)`--`(eq:ex2)`. -/
theorem hasDerivAt_cpEx {t : ℝ} (hd : cpExDenom t ≠ 0) :
    HasDerivAt cpExX (MvPolynomial.eval ![cpExX t, cpExY t] cpExPolyU) t ∧
    HasDerivAt cpExY (MvPolynomial.eval ![cpExX t, cpExY t] cpExPolyV) t := by
  have hD := hasDerivAt_cpExDenom t
  have hNX := hasDerivAt_cpExNumX t
  have hNY := hasDerivAt_cpExNumY t
  constructor
  · refine (hNX.div hD hd).congr_deriv ?_
    simp only [eval_cpExPolyU, cpExX_def, cpExY_def]
    field_simp [hd]
    rw [cpExDenom_def]
    set E : ℝ := Real.exp t
    set r : ℝ := Real.sqrt 15
    set S : ℝ := Real.sin (r * t)
    set C : ℝ := Real.cos (r * t)
    have hr2 : r ^ 2 = 15 := Real.sq_sqrt (by norm_num)
    have hSC : S ^ 2 + C ^ 2 = 1 := Real.sin_sq_add_cos_sq (r * t)
    linear_combination
      (57 * (E - 2) ^ 2 * (-71 * C + 76 * C ^ 2 + 38 * S ^ 2)) * hr2 +
        (32490 * (E - 2) ^ 2) * hSC
  · refine (hNY.div hD hd).congr_deriv ?_
    simp only [eval_cpExPolyV, cpExX_def, cpExY_def]
    field_simp [hd]
    rw [cpExDenom_def]
    set E : ℝ := Real.exp t
    set r : ℝ := Real.sqrt 15
    set S : ℝ := Real.sin (r * t)
    set C : ℝ := Real.cos (r * t)
    have hr2 : r ^ 2 = 15 := Real.sq_sqrt (by norm_num)
    have hSC : S ^ 2 + C ^ 2 = 1 := Real.sin_sq_add_cos_sq (r * t)
    linear_combination
      (57 * (E - 2) ^ 2 * (-71 * C + 76 * C ^ 2 + 38 * S ^ 2)) * hr2 +
        (32490 * (E - 2) ^ 2) * hSC

end Papers.arxiv_2402_09842
