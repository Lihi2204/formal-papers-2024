module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. V. Kaptsov, "Representation of Linear
   Waves in Inhomogeneous Media", arXiv:2410.13197 (v1), https://arxiv.org/abs/2410.13197v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_13197/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# Core Operators and Wave Equation Predicates for Inhomogeneous Media

Foundational differential operators, Laplace cascade operators, characteristic coordinates,
finite-rank cascade representations, and local PDE solution predicates for O. V. Kaptsov,
*Representation of Linear Waves in Inhomogeneous Media* (`arXiv:2410.13197v1`).

## Main declarations

* `Papers.arxiv_2410_13197.timeDeriv`, `Papers.arxiv_2410_13197.timeDeriv2`: first and second
  partial derivatives with respect to time $t \in \mathbb{R}$.
* `Papers.arxiv_2410_13197.spaceDeriv`, `Papers.arxiv_2410_13197.spaceDeriv2`,
  `Papers.arxiv_2410_13197.mixedDerivTX`: one-dimensional spatial and mixed partial derivatives,
  together with Clairaut mixed-partial symmetry `deriv_timeDeriv_eq_mixedDerivTX`.
* `Papers.arxiv_2410_13197.IsAcousticWaveSolutionOn`: local $C^2$ solution predicate for the
  multidimensional acoustic wave equation $p_{tt} = c^2(x)\Delta p$.
* `Papers.arxiv_2410_13197.IsOneDimWaveSolutionOn`,
  `Papers.arxiv_2410_13197.IsDampedWaveSolutionOn`,
  `Papers.arxiv_2410_13197.IsSphericalWaveSolutionOn`,
  `Papers.arxiv_2410_13197.IsCylindricalWaveSolutionOn`: local $C^2$ solution predicates for
  one-dimensional, first-order damped, spherical, and cylindrical acoustic wave equations.
* `Papers.arxiv_2410_13197.principalSymbol`, `Papers.arxiv_2410_13197.charDeriv`,
  `Papers.arxiv_2410_13197.shiftedCharDeriv`, `Papers.arxiv_2410_13197.hyperbolicOp`,
  `Papers.arxiv_2410_13197.IsHyperbolicSolutionOn`,
  `Papers.arxiv_2410_13197.laplaceInvariant`,
  `waveLaplaceInvariant`: second-order linear hyperbolic operator and Laplace cascade invariants.
* `Papers.arxiv_2410_13197.charCoordPlus`, `Papers.arxiv_2410_13197.charCoordMinus`,
  `Papers.arxiv_2410_13197.rankZeroAnsatz`, `Papers.arxiv_2410_13197.rankOneAnsatz`,
  `Papers.arxiv_2410_13197.rankTwoAnsatz`,
  `IsRiccatiCascadeSolutionOn`: characteristic coordinates, finite-rank cascade representations,
  and the
  associated Riccati ODE.

## Source correspondence

* `main.tex`,
  `\label{cylindr}` (`arXiv:2410.13197v1`).

## Formalization Notes

None in this foundational definitions module (see `README.md#formalization-notes` for statement
repairs in downstream
modules).
-/

public section

namespace Papers.arxiv_2410_13197

open InnerProductSpace Laplacian Set

/-! ### 1. Partial Derivatives and Clairaut Symmetry -/

section PartialDerivatives

/-- First partial derivative $\partial_t u(t, x)$ of a time-dependent field
$u : \mathbb{R} \to E \to \mathbb{R}$. -/
noncomputable def timeDeriv {E : Type*} (u : ℝ → E → ℝ) (t : ℝ) (x : E) : ℝ :=
  deriv (fun τ ↦ u τ x) t

lemma timeDeriv_def {E : Type*} (u : ℝ → E → ℝ) :
    timeDeriv u = fun t x ↦ deriv (fun τ ↦ u τ x) t := by
  rfl

@[simp]
theorem timeDeriv_apply {E : Type*} (u : ℝ → E → ℝ) (t : ℝ) (x : E) :
    timeDeriv u t x = deriv (fun τ ↦ u τ x) t := by
  rfl

/-- Second partial derivative $\partial_{tt} u(t, x)$ of a time-dependent field
$u : \mathbb{R} \to E \to \mathbb{R}$. -/
noncomputable def timeDeriv2 {E : Type*} (u : ℝ → E → ℝ) (t : ℝ) (x : E) : ℝ :=
  deriv (fun s ↦ deriv (fun τ ↦ u τ x) s) t

lemma timeDeriv2_def {E : Type*} (u : ℝ → E → ℝ) :
    timeDeriv2 u = fun t x ↦ deriv (fun s ↦ deriv (fun τ ↦ u τ x) s) t := by
  rfl

@[simp]
theorem timeDeriv2_apply {E : Type*} (u : ℝ → E → ℝ) (t : ℝ) (x : E) :
    timeDeriv2 u t x = deriv (fun s ↦ deriv (fun τ ↦ u τ x) s) t := by
  rfl

/-- Compatibility of `timeDeriv2` with `iteratedDeriv 2`. -/
theorem timeDeriv2_eq_iteratedDeriv {E : Type*} (u : ℝ → E → ℝ) (t : ℝ) (x : E) :
    timeDeriv2 u t x = iteratedDeriv 2 (fun τ ↦ u τ x) t := by
  rw [timeDeriv2_apply, iteratedDeriv_succ, iteratedDeriv_one]

/-- First spatial partial derivative $\partial_x u(t, x)$ for $u : \mathbb{R} \to \mathbb{R} \to
\mathbb{R}$. -/
noncomputable def spaceDeriv (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (u t) x

lemma spaceDeriv_def (u : ℝ → ℝ → ℝ) :
    spaceDeriv u = fun t x ↦ deriv (u t) x := by
  rfl

@[simp]
theorem spaceDeriv_apply (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    spaceDeriv u t x = deriv (u t) x := by
  rfl

/-- Second spatial partial derivative $\partial_{xx} u(t, x)$ for $u : \mathbb{R} \to \mathbb{R}
\to \mathbb{R}$. -/
noncomputable def spaceDeriv2 (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (deriv (u t)) x

lemma spaceDeriv2_def (u : ℝ → ℝ → ℝ) :
    spaceDeriv2 u = fun t x ↦ deriv (deriv (u t)) x := by
  rfl

@[simp]
theorem spaceDeriv2_apply (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    spaceDeriv2 u t x = deriv (deriv (u t)) x := by
  rfl

/-- Compatibility of `spaceDeriv2` with `iteratedDeriv 2`. -/
theorem spaceDeriv2_eq_iteratedDeriv (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    spaceDeriv2 u t x = iteratedDeriv 2 (u t) x := by
  rw [spaceDeriv2_apply, iteratedDeriv_succ, iteratedDeriv_one]

/-- Compatibility of `spaceDeriv2` with the canonical one-dimensional Euclidean Laplacian $\Delta$.
-/
theorem spaceDeriv2_eq_laplacian (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    spaceDeriv2 u t x = Δ (u t) x := by
  rw [laplacian_eq_iteratedDeriv_real, spaceDeriv2_eq_iteratedDeriv]

/-- Mixed spacetime partial derivative $u_{tx}(t, x) = \partial_t (\partial_x u)(t, x)$ for
$u : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$. -/
noncomputable def mixedDerivTX (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun τ ↦ deriv (u τ) x) t

lemma mixedDerivTX_def (u : ℝ → ℝ → ℝ) :
    mixedDerivTX u = fun t x ↦ deriv (fun τ ↦ deriv (u τ) x) t := by
  rfl

@[simp]
theorem mixedDerivTX_apply (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    mixedDerivTX u t x = deriv (fun τ ↦ deriv (u τ) x) t := by
  rfl

/-- First-order time slice regularity extracted from joint $C^2$ regularity at $(t, x)$. -/
theorem contDiffAt_time_of_uncurry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → E → ℝ} {t : ℝ} {x : E} (hu : ContDiffAt ℝ 2 (Function.uncurry u) (t, x)) :
    ContDiffAt ℝ 2 (fun τ ↦ u τ x) t :=
  hu.comp t (contDiffAt_id.prodMk contDiffAt_const)

/-- Spatial slice $C^2$ regularity extracted from joint $C^2$ regularity at $(t, x)$. -/
theorem contDiffAt_space_of_uncurry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → E → ℝ} {t : ℝ} {x : E} (hu : ContDiffAt ℝ 2 (Function.uncurry u) (t, x)) :
    ContDiffAt ℝ 2 (u t) x :=
  hu.comp x (contDiffAt_const.prodMk contDiffAt_id)

/-- Pointwise expression of `timeDeriv` via `fderiv` of `Function.uncurry u`. -/
theorem timeDeriv_eq_fderiv_uncurry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → E → ℝ} {t : ℝ} {x : E}
    (hu : DifferentiableAt ℝ (Function.uncurry u) (t, x)) :
    timeDeriv u t x = fderiv ℝ (Function.uncurry u) (t, x) (1, 0) := by
  have hslice : HasDerivAt (fun τ ↦ (τ, x)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  rw [timeDeriv_apply]
  exact (hu.hasFDerivAt.comp_hasDerivAt t hslice).deriv

/-- Pointwise expression of `spaceDeriv` via `fderiv` of `Function.uncurry u`. -/
theorem spaceDeriv_eq_fderiv_uncurry {u : ℝ → ℝ → ℝ} {t x : ℝ}
    (hu : DifferentiableAt ℝ (Function.uncurry u) (t, x)) :
    spaceDeriv u t x = fderiv ℝ (Function.uncurry u) (t, x) (0, 1) := by
  have hslice : HasDerivAt (fun y : ℝ ↦ (t, y)) (0, 1) x :=
    (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
  rw [spaceDeriv_apply]
  exact (hu.hasFDerivAt.comp_hasDerivAt x hslice).deriv

/-- Clairaut's symmetry of mixed second partial derivatives: if `Function.uncurry u` is $C^2$ at
$(t, x) \in \mathbb{R} \times \mathbb{R}$, then $\partial_x (\partial_t u)(t, x) =
\partial_t (\partial_x u)(t, x)$, and both mixed derivatives are differentiable at $(t, x)$. -/
theorem deriv_timeDeriv_eq_mixedDerivTX {u : ℝ → ℝ → ℝ} {t x : ℝ}
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) (t, x)) :
    DifferentiableAt ℝ (fun y ↦ timeDeriv u t y) x ∧
      DifferentiableAt ℝ (fun τ ↦ spaceDeriv u τ x) t ∧
      deriv (fun y ↦ timeDeriv u t y) x = mixedDerivTX u t x := by
  set U := Function.uncurry u
  have hU' : ContDiffAt ℝ 1 (fderiv ℝ U) (t, x) := hu.fderiv_right (by norm_num)
  have hdU' : DifferentiableAt ℝ (fderiv ℝ U) (t, x) := hU'.differentiableAt (by norm_num)
  have hnhd : ∀ᶠ q in nhds (t, x), DifferentiableAt ℝ U q :=
    (hu.eventually (by simp)).mono fun q hq ↦ hq.differentiableAt (by norm_num)
  have heq₁ : (fun y ↦ timeDeriv u t y) =ᶠ[nhds x] fun y ↦ fderiv ℝ U (t, y) (1, 0) := by
    have hcont : ContinuousAt (fun y : ℝ ↦ (t, y)) x :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [hcont.eventually hnhd] with y hy
    exact timeDeriv_eq_fderiv_uncurry hy
  have heq₂ : (fun τ ↦ spaceDeriv u τ x) =ᶠ[nhds t] fun τ ↦ fderiv ℝ U (τ, x) (0, 1) := by
    have hcont : ContinuousAt (fun τ : ℝ ↦ (τ, x)) t :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hcont.eventually hnhd] with τ hτ
    exact spaceDeriv_eq_fderiv_uncurry hτ
  have hslice₁ : HasDerivAt (fun y : ℝ ↦ (t, y)) (0, 1) x :=
    (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
  have hstep₁ : HasDerivAt (fun y ↦ fderiv ℝ U (t, y))
      (fderiv ℝ (fderiv ℝ U) (t, x) (0, 1)) x :=
    hdU'.hasFDerivAt.comp_hasDerivAt x hslice₁
  have hd₁ : HasDerivAt (fun y ↦ fderiv ℝ U (t, y) (1, 0))
      (fderiv ℝ (fderiv ℝ U) (t, x) (0, 1) (1, 0)) x := by
    simpa using hstep₁.clm_apply (hasDerivAt_const x ((1 : ℝ), (0 : ℝ)))
  have hslice₂ : HasDerivAt (fun τ : ℝ ↦ (τ, x)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have hstep₂ : HasDerivAt (fun τ ↦ fderiv ℝ U (τ, x))
      (fderiv ℝ (fderiv ℝ U) (t, x) (1, 0)) t :=
    hdU'.hasFDerivAt.comp_hasDerivAt t hslice₂
  have hd₂ : HasDerivAt (fun τ ↦ fderiv ℝ U (τ, x) (0, 1))
      (fderiv ℝ (fderiv ℝ U) (t, x) (1, 0) (0, 1)) t := by
    simpa using hstep₂.clm_apply (hasDerivAt_const t ((0 : ℝ), (1 : ℝ)))
  have hsymm : fderiv ℝ (fderiv ℝ U) (t, x) (0, 1) (1, 0) =
      fderiv ℝ (fderiv ℝ U) (t, x) (1, 0) (0, 1) :=
    (hu.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)
  have hd₁' : HasDerivAt (fun y ↦ timeDeriv u t y)
      (fderiv ℝ (fderiv ℝ U) (t, x) (0, 1) (1, 0)) x := hd₁.congr_of_eventuallyEq heq₁
  have hd₂' : HasDerivAt (fun τ ↦ spaceDeriv u τ x)
      (fderiv ℝ (fderiv ℝ U) (t, x) (1, 0) (0, 1)) t := hd₂.congr_of_eventuallyEq heq₂
  refine ⟨hd₁'.differentiableAt, hd₂'.differentiableAt, ?_⟩
  have hmx : mixedDerivTX u t x = deriv (fun τ ↦ spaceDeriv u τ x) t := by
    simp only [mixedDerivTX_apply, spaceDeriv_apply]
  rw [hd₁'.deriv, hmx, hd₂'.deriv, hsymm]

end PartialDerivatives

/-! ### 2. Acoustic and Wave Equation Solution Predicates -/

section WavePredicates

/-- Local $C^2$ solution predicate for the multidimensional inhomogeneous acoustic wave equation
$p_{tt} = c^2(x)\Delta p$ on a
spacetime domain $\Omega \subseteq \mathbb{R} \times E$, where $\Delta$ is the canonical Euclidean
Laplacian on the finite-dimensional real inner product space $E$. -/
def IsAcousticWaveSolutionOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (cSq : E → ℝ) (p : ℝ → E → ℝ) (Ω : Set (ℝ × E)) : Prop :=
  ContDiffOn ℝ 2 (Function.uncurry p) Ω ∧
    ∀ q ∈ Ω, timeDeriv2 p q.1 q.2 = cSq q.2 * Δ (p q.1) q.2

lemma isAcousticWaveSolutionOn_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (cSq : E → ℝ) (p : ℝ → E → ℝ) (Ω : Set (ℝ × E)) :
    IsAcousticWaveSolutionOn cSq p Ω =
      (ContDiffOn ℝ 2 (Function.uncurry p) Ω ∧
        ∀ q ∈ Ω, timeDeriv2 p q.1 q.2 = cSq q.2 * Δ (p q.1) q.2) := by
  rfl

@[simp]
theorem isAcousticWaveSolutionOn_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {cSq : E → ℝ} {p : ℝ → E → ℝ} {Ω : Set (ℝ × E)} :
    IsAcousticWaveSolutionOn cSq p Ω ↔
      ContDiffOn ℝ 2 (Function.uncurry p) Ω ∧
        ∀ q ∈ Ω, timeDeriv2 p q.1 q.2 = cSq q.2 * Δ (p q.1) q.2 := by
  rfl

/-- Local $C^2$ solution predicate for the one-dimensional inhomogeneous acoustic wave equation
$u_{tt} = c^2(x) u_{xx}$ on a
spacetime domain $\Omega \subseteq \mathbb{R} \times \mathbb{R}$. -/
def IsOneDimWaveSolutionOn (cSq : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ContDiffOn ℝ 2 (Function.uncurry u) Ω ∧
    ∀ q ∈ Ω, timeDeriv2 u q.1 q.2 = cSq q.2 * spaceDeriv2 u q.1 q.2

lemma isOneDimWaveSolutionOn_def (cSq : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) :
    IsOneDimWaveSolutionOn cSq u Ω =
      (ContDiffOn ℝ 2 (Function.uncurry u) Ω ∧
        ∀ q ∈ Ω, timeDeriv2 u q.1 q.2 = cSq q.2 * spaceDeriv2 u q.1 q.2) := by
  rfl

@[simp]
theorem isOneDimWaveSolutionOn_iff {cSq : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} :
    IsOneDimWaveSolutionOn cSq u Ω ↔
      ContDiffOn ℝ 2 (Function.uncurry u) Ω ∧
        ∀ q ∈ Ω, timeDeriv2 u q.1 q.2 = cSq q.2 * spaceDeriv2 u q.1 q.2 := by
  rfl

/-- In one spatial dimension ($E = \mathbb{R}$), `IsAcousticWaveSolutionOn` coincides with
`IsOneDimWaveSolutionOn`. -/
theorem isAcousticWaveSolutionOn_real_iff {cSq : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} :
    IsAcousticWaveSolutionOn cSq u Ω ↔ IsOneDimWaveSolutionOn cSq u Ω := by
  rw [isAcousticWaveSolutionOn_iff, isOneDimWaveSolutionOn_iff]
  simp_rw [spaceDeriv2_eq_laplacian]

/-- Local $C^2$ solution predicate for the reduced wave equation with first-order spatial drift
$v_{tt} = v_{yy} + s(y) v_y$. -/
def IsDampedWaveSolutionOn (s : ℝ → ℝ) (v : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ContDiffOn ℝ 2 (Function.uncurry v) Ω ∧
    ∀ q ∈ Ω, timeDeriv2 v q.1 q.2 = spaceDeriv2 v q.1 q.2 + s q.2 * spaceDeriv v q.1 q.2

lemma isDampedWaveSolutionOn_def (s : ℝ → ℝ) (v : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) :
    IsDampedWaveSolutionOn s v Ω =
      (ContDiffOn ℝ 2 (Function.uncurry v) Ω ∧
        ∀ q ∈ Ω, timeDeriv2 v q.1 q.2 =
          spaceDeriv2 v q.1 q.2 + s q.2 * spaceDeriv v q.1 q.2) := by
  rfl

@[simp]
theorem isDampedWaveSolutionOn_iff {s : ℝ → ℝ} {v : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} :
    IsDampedWaveSolutionOn s v Ω ↔
      ContDiffOn ℝ 2 (Function.uncurry v) Ω ∧
        ∀ q ∈ Ω, timeDeriv2 v q.1 q.2 =
          spaceDeriv2 v q.1 q.2 + s q.2 * spaceDeriv v q.1 q.2 := by
  rfl

/-- Local $C^2$ solution predicate for spherical acoustic waves in an inhomogeneous medium,
$p_{tt} = c^2(r)(p_{rr} + \frac{2}{r} p_r)$. -/
def IsSphericalWaveSolutionOn (cSq : ℝ → ℝ) (p : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ContDiffOn ℝ 2 (Function.uncurry p) Ω ∧
    ∀ q ∈ Ω, timeDeriv2 p q.1 q.2 =
      cSq q.2 * (spaceDeriv2 p q.1 q.2 + 2 / q.2 * spaceDeriv p q.1 q.2)

lemma isSphericalWaveSolutionOn_def (cSq : ℝ → ℝ) (p : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) :
    IsSphericalWaveSolutionOn cSq p Ω =
      (ContDiffOn ℝ 2 (Function.uncurry p) Ω ∧
        ∀ q ∈ Ω, timeDeriv2 p q.1 q.2 =
          cSq q.2 * (spaceDeriv2 p q.1 q.2 + 2 / q.2 * spaceDeriv p q.1 q.2)) := by
  rfl

@[simp]
theorem isSphericalWaveSolutionOn_iff {cSq : ℝ → ℝ} {p : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} :
    IsSphericalWaveSolutionOn cSq p Ω ↔
      ContDiffOn ℝ 2 (Function.uncurry p) Ω ∧
        ∀ q ∈ Ω, timeDeriv2 p q.1 q.2 =
          cSq q.2 * (spaceDeriv2 p q.1 q.2 + 2 / q.2 * spaceDeriv p q.1 q.2) := by
  rfl

/-- Local $C^2$ solution predicate for cylindrical acoustic waves in an inhomogeneous medium,
$p_{tt} = c^2(r)(p_{rr} + \frac{1}{r} p_r)$. -/
def IsCylindricalWaveSolutionOn (cSq : ℝ → ℝ) (p : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ContDiffOn ℝ 2 (Function.uncurry p) Ω ∧
    ∀ q ∈ Ω, timeDeriv2 p q.1 q.2 =
      cSq q.2 * (spaceDeriv2 p q.1 q.2 + 1 / q.2 * spaceDeriv p q.1 q.2)

lemma isCylindricalWaveSolutionOn_def (cSq : ℝ → ℝ) (p : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) :
    IsCylindricalWaveSolutionOn cSq p Ω =
      (ContDiffOn ℝ 2 (Function.uncurry p) Ω ∧
        ∀ q ∈ Ω, timeDeriv2 p q.1 q.2 =
          cSq q.2 * (spaceDeriv2 p q.1 q.2 + 1 / q.2 * spaceDeriv p q.1 q.2)) := by
  rfl

@[simp]
theorem isCylindricalWaveSolutionOn_iff {cSq : ℝ → ℝ} {p : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} :
    IsCylindricalWaveSolutionOn cSq p Ω ↔
      ContDiffOn ℝ 2 (Function.uncurry p) Ω ∧
        ∀ q ∈ Ω, timeDeriv2 p q.1 q.2 =
          cSq q.2 * (spaceDeriv2 p q.1 q.2 + 1 / q.2 * spaceDeriv p q.1 q.2) := by
  rfl

end WavePredicates

/-! ### 3. Laplace Cascade Operators and Invariants -/

section CascadeOperators

/-- Principal symbol $S(t, x, \xi_1, \xi_2) = \xi_1^2 + a_{11}(t, x)\xi_1\xi_2 +
a_{02}(t, x)\xi_2^2$ of a second-order hyperbolic operator in $(t, x)$. -/
def principalSymbol (a₁₁ a₀₂ : ℝ → ℝ → ℝ) (t x ξ₁ ξ₂ : ℝ) : ℝ :=
  ξ₁ ^ 2 + a₁₁ t x * ξ₁ * ξ₂ + a₀₂ t x * ξ₂ ^ 2

lemma principalSymbol_def (a₁₁ a₀₂ : ℝ → ℝ → ℝ) :
    principalSymbol a₁₁ a₀₂ =
      fun t x ξ₁ ξ₂ ↦ ξ₁ ^ 2 + a₁₁ t x * ξ₁ * ξ₂ + a₀₂ t x * ξ₂ ^ 2 := by
  rfl

@[simp]
theorem principalSymbol_apply (a₁₁ a₀₂ : ℝ → ℝ → ℝ) (t x ξ₁ ξ₂ : ℝ) :
    principalSymbol a₁₁ a₀₂ t x ξ₁ ξ₂ = ξ₁ ^ 2 + a₁₁ t x * ξ₁ * ξ₂ + a₀₂ t x * ξ₂ ^ 2 := by
  rfl

/-- Characteristic directional derivative operator $(\mathcal{D}_\lambda u)(t, x) = u_t(t, x) +
\lambda(t, x) u_x(t, x)$. -/
noncomputable def charDeriv (lam u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  timeDeriv u t x + lam t x * spaceDeriv u t x

lemma charDeriv_def (lam u : ℝ → ℝ → ℝ) :
    charDeriv lam u = fun t x ↦ timeDeriv u t x + lam t x * spaceDeriv u t x := by
  rfl

@[simp]
theorem charDeriv_apply (lam u : ℝ → ℝ → ℝ) (t x : ℝ) :
    charDeriv lam u t x = timeDeriv u t x + lam t x * spaceDeriv u t x := by
  rfl

/-- Shifted first-order characteristic operator $((\mathcal{D}_\lambda + s) u)(t, x) =
(\mathcal{D}_\lambda u)(t, x) + s(t, x) u(t, x)$ appearing in the factorized equations
`\label{D1D2}`, and `\label{FirstIn}`. -/
noncomputable def shiftedCharDeriv (lam s u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  charDeriv lam u t x + s t x * u t x

lemma shiftedCharDeriv_def (lam s u : ℝ → ℝ → ℝ) :
    shiftedCharDeriv lam s u = fun t x ↦ charDeriv lam u t x + s t x * u t x := by
  rfl

@[simp]
theorem shiftedCharDeriv_apply (lam s u : ℝ → ℝ → ℝ) (t x : ℝ) :
    shiftedCharDeriv lam s u t x = charDeriv lam u t x + s t x * u t x := by
  rfl

/-- General second-order linear PDE operator in two independent variables $(t, x)$,
$L u = u_{tt} + a_{11} u_{tx} + a_{02} u_{xx} + a_1 u_t + a_2 u_x + a_0 u$. -/
noncomputable def hyperbolicOp (a₁₁ a₀₂ a₁ a₂ a₀ u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  timeDeriv2 u t x + a₁₁ t x * mixedDerivTX u t x + a₀₂ t x * spaceDeriv2 u t x +
    a₁ t x * timeDeriv u t x + a₂ t x * spaceDeriv u t x + a₀ t x * u t x

lemma hyperbolicOp_def (a₁₁ a₀₂ a₁ a₂ a₀ u : ℝ → ℝ → ℝ) :
    hyperbolicOp a₁₁ a₀₂ a₁ a₂ a₀ u = fun t x ↦
      timeDeriv2 u t x + a₁₁ t x * mixedDerivTX u t x + a₀₂ t x * spaceDeriv2 u t x +
        a₁ t x * timeDeriv u t x + a₂ t x * spaceDeriv u t x + a₀ t x * u t x := by
  rfl

@[simp]
theorem hyperbolicOp_apply (a₁₁ a₀₂ a₁ a₂ a₀ u : ℝ → ℝ → ℝ) (t x : ℝ) :
    hyperbolicOp a₁₁ a₀₂ a₁ a₂ a₀ u t x =
      timeDeriv2 u t x + a₁₁ t x * mixedDerivTX u t x + a₀₂ t x * spaceDeriv2 u t x +
        a₁ t x * timeDeriv u t x + a₂ t x * spaceDeriv u t x + a₀ t x * u t x := by
  rfl

/-- Local $C^2$ solution predicate for the second-order linear hyperbolic PDE `\label{utt}` on
$\Omega \subseteq \mathbb{R} \times \mathbb{R}$. -/
def IsHyperbolicSolutionOn (a₁₁ a₀₂ a₁ a₂ a₀ u : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ContDiffOn ℝ 2 (Function.uncurry u) Ω ∧
    ∀ q ∈ Ω, hyperbolicOp a₁₁ a₀₂ a₁ a₂ a₀ u q.1 q.2 = 0

lemma isHyperbolicSolutionOn_def (a₁₁ a₀₂ a₁ a₂ a₀ u : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) :
    IsHyperbolicSolutionOn a₁₁ a₀₂ a₁ a₂ a₀ u Ω =
      (ContDiffOn ℝ 2 (Function.uncurry u) Ω ∧
        ∀ q ∈ Ω, hyperbolicOp a₁₁ a₀₂ a₁ a₂ a₀ u q.1 q.2 = 0) := by
  rfl

@[simp]
theorem isHyperbolicSolutionOn_iff {a₁₁ a₀₂ a₁ a₂ a₀ u : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} :
    IsHyperbolicSolutionOn a₁₁ a₀₂ a₁ a₂ a₀ u Ω ↔
      ContDiffOn ℝ 2 (Function.uncurry u) Ω ∧
        ∀ q ∈ Ω, hyperbolicOp a₁₁ a₀₂ a₁ a₂ a₀ u q.1 q.2 = 0 := by
  rfl

/-- Laplace invariant $h = \mathcal{D}_\lambda(s) + s q - c$ associated to a characteristic
factorization $(\mathcal{D}_\lambda + q)(\mathcal{D}_\mu + s) u - h u = 0$. -/
noncomputable def laplaceInvariant (lam s q c : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  charDeriv lam s t x + s t x * q t x - c t x

lemma laplaceInvariant_def (lam s q c : ℝ → ℝ → ℝ) :
    laplaceInvariant lam s q c = fun t x ↦ charDeriv lam s t x + s t x * q t x - c t x := by
  rfl

@[simp]
theorem laplaceInvariant_apply (lam s q c : ℝ → ℝ → ℝ) (t x : ℝ) :
    laplaceInvariant lam s q c t x = charDeriv lam s t x + s t x * q t x - c t x := by
  rfl

/-- Common Laplace invariant $h(x) = k(x) = \frac{1}{2} K(x) K''(x) - \frac{1}{4} (K'(x))^2$ of
the one-dimensional inhomogeneous wave equation $u_{tt} = K^2(x) u_{xx}$. -/
noncomputable def waveLaplaceInvariant (K : ℝ → ℝ) (x : ℝ) : ℝ :=
  K x * deriv (deriv K) x / 2 - (deriv K x / 2) ^ 2

lemma waveLaplaceInvariant_def (K : ℝ → ℝ) :
    waveLaplaceInvariant K = fun x ↦ K x * deriv (deriv K) x / 2 - (deriv K x / 2) ^ 2 := by
  rfl

@[simp]
theorem waveLaplaceInvariant_apply (K : ℝ → ℝ) (x : ℝ) :
    waveLaplaceInvariant K x = K x * deriv (deriv K) x / 2 - (deriv K x / 2) ^ 2 := by
  rfl

end CascadeOperators

/-! ### 4. Characteristic Coordinates, Finite-Rank Representations, and Riccati ODE -/

section FiniteRankAnsatze

/-- Forward characteristic coordinate $I_1(t, x) = t + a(x)$. -/
def charCoordPlus (a : ℝ → ℝ) (t x : ℝ) : ℝ := t + a x

lemma charCoordPlus_def (a : ℝ → ℝ) : charCoordPlus a = fun t x ↦ t + a x := by
  rfl

@[simp]
theorem charCoordPlus_apply (a : ℝ → ℝ) (t x : ℝ) : charCoordPlus a t x = t + a x := by
  rfl

/-- Backward characteristic coordinate $I_2(t, x) = t - a(x)$. -/
def charCoordMinus (a : ℝ → ℝ) (t x : ℝ) : ℝ := t - a x

lemma charCoordMinus_def (a : ℝ → ℝ) : charCoordMinus a = fun t x ↦ t - a x := by
  rfl

@[simp]
theorem charCoordMinus_apply (a : ℝ → ℝ) (t x : ℝ) : charCoordMinus a t x = t - a x := by
  rfl

/-- Zeroth-rank cascade representation $u(t, x) = A(t, x) T(I_1(t, x)) + B(t, x) X(I_2(t, x))$ for
hyperbolic equations with vanishing Laplace invariants. -/
def rankZeroAnsatz (A B I₁ I₂ : ℝ → ℝ → ℝ) (T X : ℝ → ℝ) (t x : ℝ) : ℝ :=
  A t x * T (I₁ t x) + B t x * X (I₂ t x)

lemma rankZeroAnsatz_def (A B I₁ I₂ : ℝ → ℝ → ℝ) (T X : ℝ → ℝ) :
    rankZeroAnsatz A B I₁ I₂ T X =
      fun t x ↦ A t x * T (I₁ t x) + B t x * X (I₂ t x) := by
  rfl

@[simp]
theorem rankZeroAnsatz_apply (A B I₁ I₂ : ℝ → ℝ → ℝ) (T X : ℝ → ℝ) (t x : ℝ) :
    rankZeroAnsatz A B I₁ I₂ T X t x = A t x * T (I₁ t x) + B t x * X (I₂ t x) := by
  rfl

/-- First-rank cascade representation
$u(t, x) = A(x) T(t + a(x)) + B(x) X(t - a(x)) + A_1(x) T'(t + a(x)) + B_1(x) X'(t - a(x))$. -/
noncomputable def rankOneAnsatz (a A B A₁ B₁ T X : ℝ → ℝ) (t x : ℝ) : ℝ :=
  A x * T (t + a x) + B x * X (t - a x) +
    A₁ x * deriv T (t + a x) + B₁ x * deriv X (t - a x)

lemma rankOneAnsatz_def (a A B A₁ B₁ T X : ℝ → ℝ) :
    rankOneAnsatz a A B A₁ B₁ T X = fun t x ↦
      A x * T (t + a x) + B x * X (t - a x) +
        A₁ x * deriv T (t + a x) + B₁ x * deriv X (t - a x) := by
  rfl

@[simp]
theorem rankOneAnsatz_apply (a A B A₁ B₁ T X : ℝ → ℝ) (t x : ℝ) :
    rankOneAnsatz a A B A₁ B₁ T X t x =
      A x * T (t + a x) + B x * X (t - a x) +
        A₁ x * deriv T (t + a x) + B₁ x * deriv X (t - a x) := by
  rfl

/-- Second-rank symmetric cascade representation
$u(t, x) = A(x)(T(I_1) + X(I_2)) + A_1(x)(T'(I_1) - X'(I_2)) + A_2(x)(T''(I_1) + X''(I_2))$. -/
noncomputable def rankTwoAnsatz (a A A₁ A₂ T X : ℝ → ℝ) (t x : ℝ) : ℝ :=
  A x * (T (t + a x) + X (t - a x)) +
    A₁ x * (deriv T (t + a x) - deriv X (t - a x)) +
    A₂ x * (deriv (deriv T) (t + a x) + deriv (deriv X) (t - a x))

lemma rankTwoAnsatz_def (a A A₁ A₂ T X : ℝ → ℝ) :
    rankTwoAnsatz a A A₁ A₂ T X = fun t x ↦
      A x * (T (t + a x) + X (t - a x)) +
        A₁ x * (deriv T (t + a x) - deriv X (t - a x)) +
        A₂ x * (deriv (deriv T) (t + a x) + deriv (deriv X) (t - a x)) := by
  rfl

@[simp]
theorem rankTwoAnsatz_apply (a A A₁ A₂ T X : ℝ → ℝ) (t x : ℝ) :
    rankTwoAnsatz a A A₁ A₂ T X t x =
      A x * (T (t + a x) + X (t - a x)) +
        A₁ x * (deriv T (t + a x) - deriv X (t - a x)) +
        A₂ x * (deriv (deriv T) (t + a x) + deriv (deriv X) (t - a x)) := by
  rfl

/-- Local differentiable solution predicate for the Riccati equation
$\frac{dx}{dy} = \frac{(m x + m_1 - (c_1 x + c_2) y)^2}{r}$ on a set $V \subseteq \mathbb{R}$. -/
def IsRiccatiCascadeSolutionOn (r c₁ c₂ m m₁ : ℝ) (xFn : ℝ → ℝ) (V : Set ℝ) : Prop :=
  DifferentiableOn ℝ xFn V ∧
    ∀ y ∈ V, deriv xFn y = (m * xFn y + m₁ - (c₁ * xFn y + c₂) * y) ^ 2 / r

lemma isRiccatiCascadeSolutionOn_def (r c₁ c₂ m m₁ : ℝ) (xFn : ℝ → ℝ) (V : Set ℝ) :
    IsRiccatiCascadeSolutionOn r c₁ c₂ m m₁ xFn V =
      (DifferentiableOn ℝ xFn V ∧
        ∀ y ∈ V, deriv xFn y = (m * xFn y + m₁ - (c₁ * xFn y + c₂) * y) ^ 2 / r) := by
  rfl

@[simp]
theorem isRiccatiCascadeSolutionOn_iff {r c₁ c₂ m m₁ : ℝ} {xFn : ℝ → ℝ} {V : Set ℝ} :
    IsRiccatiCascadeSolutionOn r c₁ c₂ m m₁ xFn V ↔
      DifferentiableOn ℝ xFn V ∧
        ∀ y ∈ V, deriv xFn y = (m * xFn y + m₁ - (c₁ * xFn y + c₂) * y) ^ 2 / r := by
  rfl

end FiniteRankAnsatze

end Papers.arxiv_2410_13197
