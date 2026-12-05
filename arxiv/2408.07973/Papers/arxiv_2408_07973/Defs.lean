module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Willy Hereman, Ünal Göktaş, "Using
   Symmetries to Investigate the Complete Integrability, Solitary Wave Solutions and Solitons of
   the Gardner Equation", arXiv:2408.07973 (v1), https://arxiv.org/abs/2408.07973v1, DOI:
   https://doi.org/10.3390/mca29050091. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Derivation.VariationalCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Core Definitions, Symmetries, and Jet-Space Bridge for the Gardner Equation

This module establishes the shared analytic and differential-algebraic definitions for the
formalization of Hereman and Göktaş (*Using Symmetries to Investigate the Complete Integrability,
Solitary Wave Solutions and Solitons of the Gardner Equation*, `arXiv:2408.07973v1`), covering
Sections 2 and 4 and the smooth-to-jet evaluation bridge used throughout Sections 5–14.

## Main declarations

- `Papers.arxiv_2408_07973.gardnerResidual`: pointwise Gardner PDE residual
  $u_t + \alpha u u_x + \beta u^2 u_x + u_{3x}$ for `u : ℝ → ℝ → 𝕜` (`u t x` taking time first and
  space second).
- `Papers.arxiv_2408_07973.IsGardnerSolutionAt`, `IsGardnerSolutionOn`, `IsGardnerSolution`,
  `IsKdVSolution`, `IsMKdVSolution`: classical solution predicates for Gardner, KdV ($\beta = 0$),
  and mKdV ($\alpha = 0$).
- Discrete symmetries: `IsGardnerSolution.neg_param` ($u \mapsto -u$ flips $\alpha$),
  `IsMKdVSolution.neg` ($u \mapsto -u$), `IsGardnerSolution.polarity`
  ($u \mapsto -(u + \alpha/\beta)$), `IsGardnerSolution.neg_time_space`,
  `gardnerResidual_signFlip`, `IsGardnerSolution.signFlip`, and
  `gardner_beta_sign_invariant_of_signFlip` (no discrete sign symmetry of $x, t, u$ flips $\beta$).
- Scaling symmetries (Section 4): `kdv_scaling_residual`, `IsKdVSolution.scale`,
  `IsMKdVSolution.scale`, `IsGardnerSolution.scale`, plus the weight-equation characterizations
  `kdv_weight_equations_iff`, `mkdv_weight_equations_iff`, `gardner_weight_equations_iff` and
  weighted homogeneity of the Gardner polynomial in `MvPolynomial.IsWeightedHomogeneous`.
- Jet-space bridge: `gardnerF`, `jetEval`, `hasDerivAt_jetEval_x`, and `hasDerivAt_jetEval_t`.

## Source correspondence

- `arXiv:2408.07973v1`, Section 2 (`gardner`, `kdv`, `mkdv`, discrete symmetry $u \mapsto -u$ and
  sign-flip invariance of $\beta$), Section 4 (`kdvscale`, `kdvscalingtest`, `kdvweightequations`,
  `mkdvscale`, `gardnerweightequations`, `gardnerweights`, `gardnerscale`), Section 6 (`gardnerF`),
  Section 13 (`gardnerinvariance`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2408_07973

open MvPolynomial PaperLib.MvPolynomial

private lemma deriv_const_smul_real {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    (a : ℝ) (f : ℝ → 𝕜) (x : ℝ) :
    deriv (fun y ↦ a • f y) x = a • deriv f x := by
  by_cases hf : DifferentiableAt ℝ f x
  · exact (hf.hasDerivAt.const_smul a).deriv
  · by_cases ha : a = 0
    · subst ha; simp
    · have hnd : ¬ DifferentiableAt ℝ (fun y ↦ a • f y) x := by
        intro h
        have h1 : DifferentiableAt ℝ (fun y ↦ a⁻¹ • (a • f y)) x := h.const_smul a⁻¹
        have heq : (fun y ↦ a⁻¹ • (a • f y)) = f := by
          funext y; rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
        rw [heq] at h1
        exact hf h1
      rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hnd, smul_zero]

private lemma iteratedDeriv_comp_mul {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    (n : ℕ) (c : ℝ) (f : ℝ → 𝕜) (x : ℝ) :
    iteratedDeriv n (fun y ↦ f (c * y)) x = (c ^ n : ℝ) • iteratedDeriv n f (c * x) := by
  induction n generalizing x with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv m (fun y ↦ f (c * y)) =
        fun y ↦ (c ^ m : ℝ) • iteratedDeriv m f (c * y) := funext fun y ↦ ih y
    rw [hfun, deriv_const_smul_real]
    have hcomp : deriv (fun y ↦ iteratedDeriv m f (c * y)) x =
        c • deriv (iteratedDeriv m f) (c * x) := by
      by_cases hdiff : DifferentiableAt ℝ (iteratedDeriv m f) (c * x)
      · have hd : HasDerivAt (fun y ↦ iteratedDeriv m f (c * y))
            (c • deriv (iteratedDeriv m f) (c * x)) x := by
          have h1 := hdiff.hasDerivAt.scomp x ((hasDerivAt_id x).const_mul c)
          simpa [Function.comp_def, mul_one, smul_eq_mul] using h1
        exact hd.deriv
      · by_cases hc : c = 0
        · subst hc; simp
        · have hnd : ¬ DifferentiableAt ℝ (fun y ↦ iteratedDeriv m f (c * y)) x := by
            intro h
            have h' : DifferentiableAt ℝ (fun y ↦ iteratedDeriv m f (c * y)) (c⁻¹ * (c * x)) := by
              rwa [inv_mul_cancel_left₀ hc]
            have hinv : DifferentiableAt ℝ (fun y ↦ (fun z ↦ iteratedDeriv m f (c * z)) (c⁻¹ * y))
                (c * x) :=
              h'.comp (c * x) ((differentiableAt_id).const_mul c⁻¹)
            have heq : (fun y ↦ iteratedDeriv m f (c * (c⁻¹ * y))) = iteratedDeriv m f := by
              funext y; rw [mul_inv_cancel_left₀ hc]
            rw [heq] at hinv
            exact hdiff hinv
          rw [deriv_zero_of_not_differentiableAt hdiff, deriv_zero_of_not_differentiableAt hnd,
            smul_zero]
    rw [hcomp, smul_smul, pow_succ]

/-! ### 1. Classical PDE solutions for the Gardner, KdV, and mKdV equations -/

section ClassicalPDE

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]

/-- Pointwise residual of the Gardner equation
$u_t + \alpha u u_x + \beta u^2 u_x + u_{3x}$ at `(t, x)` for `u : ℝ → ℝ → 𝕜`
(with time `t` as the first argument and space `x` as the second argument). -/
noncomputable def gardnerResidual (α β : 𝕜) (u : ℝ → ℝ → 𝕜) (t x : ℝ) : 𝕜 :=
  deriv (fun s ↦ u s x) t + α * u t x * deriv (u t) x +
    β * u t x ^ 2 * deriv (u t) x + iteratedDeriv 3 (u t) x

/-- Definitional characterization of `gardnerResidual`. -/
lemma gardnerResidual_def (α β : 𝕜) (u : ℝ → ℝ → 𝕜) (t x : ℝ) :
    gardnerResidual α β u t x =
      deriv (fun s ↦ u s x) t + α * u t x * deriv (u t) x +
        β * u t x ^ 2 * deriv (u t) x + iteratedDeriv 3 (u t) x := by
  rfl

/-- Pointwise classical solution of the Gardner equation at `(t, x)` with regularity guards. -/
def IsGardnerSolutionAt (α β : 𝕜) (u : ℝ → ℝ → 𝕜) (t x : ℝ) : Prop :=
  DifferentiableAt ℝ (fun s ↦ u s x) t ∧ ContDiffAt ℝ 3 (u t) x ∧
    gardnerResidual α β u t x = 0

/-- Definitional characterization of `IsGardnerSolutionAt`. -/
lemma isGardnerSolutionAt_def (α β : 𝕜) (u : ℝ → ℝ → 𝕜) (t x : ℝ) :
    IsGardnerSolutionAt α β u t x =
      (DifferentiableAt ℝ (fun s ↦ u s x) t ∧ ContDiffAt ℝ 3 (u t) x ∧
        gardnerResidual α β u t x = 0) := by
  rfl

/-- Logical characterization of `IsGardnerSolutionAt`. -/
@[simp, grind =]
lemma isGardnerSolutionAt_iff {α β : 𝕜} {u : ℝ → ℝ → 𝕜} {t x : ℝ} :
    IsGardnerSolutionAt α β u t x ↔
      DifferentiableAt ℝ (fun s ↦ u s x) t ∧ ContDiffAt ℝ 3 (u t) x ∧
        gardnerResidual α β u t x = 0 := by
  rfl

/-- Classical solution of the Gardner equation on a subset `Ω ⊆ ℝ × ℝ`. -/
def IsGardnerSolutionOn (α β : 𝕜) (u : ℝ → ℝ → 𝕜) (Ω : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ Ω, IsGardnerSolutionAt α β u p.1 p.2

/-- Definitional characterization of `IsGardnerSolutionOn`. -/
lemma isGardnerSolutionOn_def (α β : 𝕜) (u : ℝ → ℝ → 𝕜) (Ω : Set (ℝ × ℝ)) :
    IsGardnerSolutionOn α β u Ω = ∀ p ∈ Ω, IsGardnerSolutionAt α β u p.1 p.2 := by
  rfl

/-- Logical characterization of `IsGardnerSolutionOn`. -/
@[simp, grind =]
lemma isGardnerSolutionOn_iff {α β : 𝕜} {u : ℝ → ℝ → 𝕜} {Ω : Set (ℝ × ℝ)} :
    IsGardnerSolutionOn α β u Ω ↔ ∀ p ∈ Ω, IsGardnerSolutionAt α β u p.1 p.2 := by
  rfl

/-- Global classical solution of the Gardner equation
$u_t + \alpha u u_x + \beta u^2 u_x + u_{3x} = 0$ on `ℝ × ℝ`. -/
def IsGardnerSolution (α β : 𝕜) (u : ℝ → ℝ → 𝕜) : Prop :=
  (∀ t x : ℝ, DifferentiableAt ℝ (fun s ↦ u s x) t) ∧
    (∀ t : ℝ, ContDiff ℝ 3 (u t)) ∧
    (∀ t x : ℝ, gardnerResidual α β u t x = 0)

/-- Definitional characterization of `IsGardnerSolution`. -/
lemma isGardnerSolution_def (α β : 𝕜) (u : ℝ → ℝ → 𝕜) :
    IsGardnerSolution α β u =
      ((∀ t x : ℝ, DifferentiableAt ℝ (fun s ↦ u s x) t) ∧
        (∀ t : ℝ, ContDiff ℝ 3 (u t)) ∧
        (∀ t x : ℝ, gardnerResidual α β u t x = 0)) := by
  rfl

/-- Logical characterization of `IsGardnerSolution`. -/
@[simp, grind =]
lemma isGardnerSolution_iff {α β : 𝕜} {u : ℝ → ℝ → 𝕜} :
    IsGardnerSolution α β u ↔
      (∀ t x : ℝ, DifferentiableAt ℝ (fun s ↦ u s x) t) ∧
        (∀ t : ℝ, ContDiff ℝ 3 (u t)) ∧
        (∀ t x : ℝ, gardnerResidual α β u t x = 0) := by
  rfl

/-- A global Gardner solution is a pointwise Gardner solution at every `(t, x)`. -/
lemma IsGardnerSolution.at {α β : 𝕜} {u : ℝ → ℝ → 𝕜} (h : IsGardnerSolution α β u) (t x : ℝ) :
    IsGardnerSolutionAt α β u t x :=
  ⟨h.1 t x, (h.2.1 t).contDiffAt, h.2.2 t x⟩

/-- Global classical solution of the KdV equation $u_t + \alpha u u_x + u_{3x} = 0$
(the $\beta = 0$ specialization of the Gardner equation). -/
def IsKdVSolution (α : 𝕜) (u : ℝ → ℝ → 𝕜) : Prop :=
  IsGardnerSolution α 0 u

/-- Definitional characterization of `IsKdVSolution`. -/
lemma isKdVSolution_def (α : 𝕜) (u : ℝ → ℝ → 𝕜) :
    IsKdVSolution α u = IsGardnerSolution α 0 u := by
  rfl

/-- Logical characterization of `IsKdVSolution`. -/
@[simp, grind =]
lemma isKdVSolution_iff {α : 𝕜} {u : ℝ → ℝ → 𝕜} :
    IsKdVSolution α u ↔
      (∀ t x : ℝ, DifferentiableAt ℝ (fun s ↦ u s x) t) ∧
        (∀ t : ℝ, ContDiff ℝ 3 (u t)) ∧
        (∀ t x : ℝ, deriv (fun s ↦ u s x) t + α * u t x * deriv (u t) x +
          iteratedDeriv 3 (u t) x = 0) := by
  simp [isKdVSolution_def, gardnerResidual_def]

/-- Global classical solution of the mKdV equation $u_t + \beta u^2 u_x + u_{3x} = 0$
(the $\alpha = 0$ specialization of the Gardner equation). -/
def IsMKdVSolution (β : 𝕜) (u : ℝ → ℝ → 𝕜) : Prop :=
  IsGardnerSolution 0 β u

/-- Definitional characterization of `IsMKdVSolution`. -/
lemma isMKdVSolution_def (β : 𝕜) (u : ℝ → ℝ → 𝕜) :
    IsMKdVSolution β u = IsGardnerSolution 0 β u := by
  rfl

/-- Logical characterization of `IsMKdVSolution`. -/
@[simp, grind =]
lemma isMKdVSolution_iff {β : 𝕜} {u : ℝ → ℝ → 𝕜} :
    IsMKdVSolution β u ↔
      (∀ t x : ℝ, DifferentiableAt ℝ (fun s ↦ u s x) t) ∧
        (∀ t : ℝ, ContDiff ℝ 3 (u t)) ∧
        (∀ t x : ℝ, deriv (fun s ↦ u s x) t + β * u t x ^ 2 * deriv (u t) x +
          iteratedDeriv 3 (u t) x = 0) := by
  simp [isMKdVSolution_def, gardnerResidual_def]

/-- Every spatially and temporally constant field solves the Gardner equation. -/
theorem isGardnerSolution_const (α β c : 𝕜) :
    IsGardnerSolution α β (fun _ _ ↦ c) := by
  refine isGardnerSolution_iff.mpr ⟨fun _ _ ↦ differentiableAt_const c, fun _ ↦ contDiff_const, ?_⟩
  intro t x
  rw [gardnerResidual_def, iteratedDeriv_succ']
  simp

/-! ### 2. Discrete symmetries of the Gardner and mKdV equations -/

/-- Negating $u \mapsto -u$ flips the sign of the quadratic coefficient $\alpha$ while preserving
the cubic coefficient $\beta$ (allowing $\alpha \ge 0$ without loss of generality). -/
theorem IsGardnerSolution.neg_param {α β : 𝕜} {u : ℝ → ℝ → 𝕜}
    (h : IsGardnerSolution α β u) :
    IsGardnerSolution (-α) β (fun t x ↦ -u t x) := by
  refine isGardnerSolution_iff.mpr ⟨fun t x ↦ (h.1 t x).neg, fun t ↦ (h.2.1 t).neg, ?_⟩
  intro t x
  have ht : deriv (fun s ↦ -u s x) t = -deriv (fun s ↦ u s x) t := deriv.neg
  have hx : deriv (fun y ↦ -u t y) x = -deriv (u t) x := deriv.neg
  have h3 : iteratedDeriv 3 (fun y ↦ -u t y) x = -iteratedDeriv 3 (u t) x := by
    have hfun : (fun y ↦ -u t y) = -(u t) := rfl
    rw [hfun, iteratedDeriv_neg]
  have hres := h.2.2 t x
  rw [gardnerResidual_def] at hres ⊢
  rw [ht, hx, h3]
  linear_combination -hres

/-- The mKdV equation ($\alpha = 0$) is invariant under $u \mapsto -u$. -/
theorem IsMKdVSolution.neg {β : 𝕜} {u : ℝ → ℝ → 𝕜} (h : IsMKdVSolution β u) :
    IsMKdVSolution β (fun t x ↦ -u t x) := by
  rw [isMKdVSolution_def] at h ⊢
  have hneg := IsGardnerSolution.neg_param h
  rwa [neg_zero] at hneg

/-- Polarity invariance of the Gardner equation for $\beta \ne 0$: if $u$ solves the Gardner
equation, then so does $v(t, x) = -(u(t, x) + \alpha / \beta)$. -/
theorem IsGardnerSolution.polarity {α β : 𝕜} (hβ : β ≠ 0) {u : ℝ → ℝ → 𝕜}
    (h : IsGardnerSolution α β u) :
    IsGardnerSolution α β (fun t x ↦ -(u t x + α / β)) := by
  refine isGardnerSolution_iff.mpr
    ⟨fun t x ↦ ((h.1 t x).add (differentiableAt_const _)).neg,
      fun t ↦ ((h.2.1 t).add contDiff_const).neg, ?_⟩
  intro t x
  have ht : deriv (fun s ↦ -(u s x + α / β)) t = -deriv (fun s ↦ u s x) t := by
    have hd : HasDerivAt (fun s ↦ -(u s x + α / β)) (-deriv (fun s ↦ u s x) t) t :=
      ((h.1 t x).hasDerivAt.add_const (α / β)).neg
    exact hd.deriv
  have hx : deriv (fun y ↦ -(u t y + α / β)) x = -deriv (u t) x := by
    have hd : HasDerivAt (fun y ↦ -(u t y + α / β)) (-deriv (u t) x) x :=
      (((h.2.1 t).differentiable (by norm_num) x).hasDerivAt.add_const (α / β)).neg
    exact hd.deriv
  have h3 : iteratedDeriv 3 (fun y ↦ -(u t y + α / β)) x = -iteratedDeriv 3 (u t) x := by
    have hfun : (fun y ↦ -(u t y + α / β)) = -(u t + fun _ ↦ α / β) := rfl
    rw [hfun, iteratedDeriv_neg, iteratedDeriv_add (h.2.1 t).contDiffAt contDiffAt_const,
      iteratedDeriv_const]
    simp
  have hres := h.2.2 t x
  rw [gardnerResidual_def] at hres ⊢
  rw [ht, hx, h3]
  have halg :
      α * (-(u t x + α / β)) * -deriv (u t) x +
          β * (-(u t x + α / β)) ^ 2 * -deriv (u t) x =
        -(α * u t x * deriv (u t) x + β * u t x ^ 2 * deriv (u t) x) := by
    field_simp [hβ]
    ring
  linear_combination halg - hres

/-- Simultaneous time and space reflection $(t, x) \mapsto (-t, -x)$ leaves the Gardner
equation invariant. -/
theorem IsGardnerSolution.neg_time_space {α β : 𝕜} {u : ℝ → ℝ → 𝕜}
    (h : IsGardnerSolution α β u) :
    IsGardnerSolution α β (fun t x ↦ u (-t) (-x)) := by
  refine isGardnerSolution_iff.mpr ⟨?_, ?_, ?_⟩
  · intro t x
    exact (h.1 (-t) (-x)).comp t (differentiableAt_id.neg)
  · intro t
    exact (h.2.1 (-t)).comp contDiff_neg
  · intro t x
    have ht : deriv (fun s ↦ u (-s) (-x)) t = -deriv (fun s ↦ u s (-x)) (-t) := by
      have hd := (h.1 (-t) (-x)).hasDerivAt.scomp t (hasDerivAt_id t).neg
      simpa [Function.comp_def] using hd.deriv
    have hx : deriv (fun y ↦ u (-t) (-y)) x = -deriv (u (-t)) (-x) := by
      have h1 := iteratedDeriv_comp_mul 1 (-1 : ℝ) (u (-t)) x
      simpa [iteratedDeriv_one, neg_one_mul, neg_one_smul] using h1
    have h3 : iteratedDeriv 3 (fun y ↦ u (-t) (-y)) x = -iteratedDeriv 3 (u (-t)) (-x) := by
      have h1 := iteratedDeriv_comp_mul 3 (-1 : ℝ) (u (-t)) x
      have hpow : ((-1 : ℝ) ^ 3 : ℝ) = -1 := by norm_num
      simpa [neg_one_mul, hpow, neg_one_smul] using h1
    have hres := h.2.2 (-t) (-x)
    rw [gardnerResidual_def] at hres ⊢
    rw [ht, hx, h3]
    linear_combination -hres

/-- Under any discrete sign reflection $(t, x, u) \mapsto (s_t t, s_x x, s_u u)$ with
$s_t, s_x, s_u \in \{-1, 1\}$ and $s_t = s_x$, the Gardner residual transforms covariantly with
quadratic coefficient $s_u \alpha$ and unchanged cubic coefficient $\beta$. -/
theorem gardnerResidual_signFlip {α β s_t s_x s_u : ℝ}
    (hsx : s_x ^ 2 = 1) (hsu : s_u ^ 2 = 1) (heq : s_t = s_x)
    {u : ℝ → ℝ → ℝ} {t x : ℝ}
    (ht : DifferentiableAt ℝ (fun s ↦ u s (s_x * x)) (s_t * t)) :
    gardnerResidual (s_u * α) β (fun t' x' ↦ s_u * u (s_t * t') (s_x * x')) t x =
      s_u * s_x * gardnerResidual α β u (s_t * t) (s_x * x) := by
  have hd_t : deriv (fun s ↦ s_u * u (s_t * s) (s_x * x)) t =
      s_u * s_t * deriv (fun s ↦ u s (s_x * x)) (s_t * t) := by
    have hd1 : HasDerivAt (fun s ↦ u (s_t * s) (s_x * x))
        (deriv (fun s ↦ u s (s_x * x)) (s_t * t) * (s_t * 1)) t :=
      ht.hasDerivAt.comp t ((hasDerivAt_id t).const_mul s_t)
    rw [(hd1.const_mul s_u).deriv]
    ring
  have hd_x : deriv (fun y ↦ s_u * u (s_t * t) (s_x * y)) x =
      s_u * s_x * deriv (u (s_t * t)) (s_x * x) := by
    rw [deriv_const_mul_field]
    have h1 := iteratedDeriv_comp_mul 1 s_x (u (s_t * t)) x
    rw [iteratedDeriv_one, iteratedDeriv_one, pow_one, smul_eq_mul] at h1
    rw [h1]
    ring
  have hd_3x : iteratedDeriv 3 (fun y ↦ s_u * u (s_t * t) (s_x * y)) x =
      s_u * s_x ^ 3 * iteratedDeriv 3 (u (s_t * t)) (s_x * x) := by
    have hfun : (fun y ↦ s_u * u (s_t * t) (s_x * y)) =
        s_u • fun y ↦ u (s_t * t) (s_x * y) := by
      funext y; simp [smul_eq_mul]
    rw [hfun, iteratedDeriv_const_smul_field, iteratedDeriv_comp_mul 3 s_x (u (s_t * t)) x,
      smul_eq_mul, smul_eq_mul]
    ring
  rw [gardnerResidual_def, gardnerResidual_def, hd_t, hd_x, hd_3x]
  linear_combination
    (s_u * deriv (fun s ↦ u s (s_x * x)) (s_t * t)) * heq +
    (s_u * s_x * (α * u (s_t * t) (s_x * x) * deriv (u (s_t * t)) (s_x * x) +
      β * u (s_t * t) (s_x * x) ^ 2 * deriv (u (s_t * t)) (s_x * x))) * hsu +
    (s_u * s_x * iteratedDeriv 3 (u (s_t * t)) (s_x * x)) * hsx

/-- Every discrete sign-flip symmetry $(t, x, u) \mapsto (s_t t, s_x x, s_u u)$ with
$s_t, s_x, s_u \in \{-1, 1\}$ and $s_t = s_x$ sends a Gardner solution with parameters
$(\alpha, \beta)$ to a Gardner solution with parameters $(s_u \alpha, \beta)$, leaving $\beta$
invariant. -/
theorem IsGardnerSolution.signFlip {α β s_t s_x s_u : ℝ}
    (hsx : s_x ^ 2 = 1) (hsu : s_u ^ 2 = 1) (heq : s_t = s_x)
    {u : ℝ → ℝ → ℝ} (h : IsGardnerSolution α β u) :
    IsGardnerSolution (s_u * α) β (fun t x ↦ s_u * u (s_t * t) (s_x * x)) := by
  refine isGardnerSolution_iff.mpr ⟨?_, ?_, ?_⟩
  · intro t x
    exact (((h.1 (s_t * t) (s_x * x)).comp t
      ((differentiableAt_id).const_mul s_t)).const_mul s_u)
  · intro t
    exact contDiff_const.mul ((h.2.1 (s_t * t)).comp (contDiff_const.mul contDiff_id))
  · intro t x
    rw [gardnerResidual_signFlip hsx hsu heq (h.1 (s_t * t) (s_x * x)),
      h.2.2 (s_t * t) (s_x * x),
      mul_zero]

/-- No discrete sign-flip symmetry $(t, x, u) \mapsto (s_t t, s_x x, s_u u)$ with
$s_x, s_u \in \{-1, 1\}$ can change the cubic coefficient $\beta$ of the Gardner equation:
if the sign-flipped Gardner residual with parameters $(\alpha', \beta')$ is a scalar multiple $c$
of the original residual with parameters $(\alpha, \beta)$ for all smooth test functions $u$, then
necessarily $s_t = s_x$, $\alpha' = s_u \alpha$, $\beta' = \beta$, and $c = s_u s_x$. -/
theorem gardner_beta_sign_invariant_of_signFlip
    {s_t s_x s_u α β α' β' c : ℝ}
    (hsx : s_x ^ 2 = 1) (hsu : s_u ^ 2 = 1)
    (hres : ∀ u : ℝ → ℝ → ℝ,
      ContDiff ℝ ⊤ (Function.uncurry u) →
      ∀ t x : ℝ,
        gardnerResidual α' β' (fun t' x' ↦ s_u * u (s_t * t') (s_x * x')) t x =
          c * gardnerResidual α β u (s_t * t) (s_x * x)) :
    s_t = s_x ∧ α' = s_u * α ∧ β' = β ∧ c = s_u * s_x := by
  have h1 : s_u * s_t = c := by
    have h := hres (fun t _ ↦ t) contDiff_fst 0 0
    have hdt1 : deriv (fun s : ℝ ↦ s_u * (s_t * s)) 0 = s_u * s_t := by
      simp
    have hdt0 : deriv (fun s : ℝ ↦ s) 0 = 1 := (hasDerivAt_id (0 : ℝ)).deriv
    have h3c : iteratedDeriv 3 (fun _ : ℝ ↦ (0 : ℝ)) 0 = 0 := by
      rw [iteratedDeriv_succ']
      simp
    rw [gardnerResidual_def, gardnerResidual_def] at h
    simpa [hdt1, hdt0, h3c] using h
  have h2 : s_u * s_x = c := by
    have h := hres (fun _ x ↦ x ^ 3) (contDiff_snd.pow 3) 0 0
    have h3 : iteratedDeriv 3 (fun y : ℝ ↦ y ^ 3) 0 = 6 := by
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
      have hd1 : deriv (fun y : ℝ ↦ y ^ 3) = fun y ↦ 3 * y ^ 2 := by
        funext y
        simp
      have hd2 : deriv (fun y : ℝ ↦ 3 * y ^ 2) = fun y ↦ 6 * y := by
        funext y
        have hd := ((hasDerivAt_pow 2 y).const_mul 3).deriv
        rw [hd]
        norm_num
        ring
      rw [hd1, hd2]
      simp
    have h3_scaled : iteratedDeriv 3 (fun y : ℝ ↦ s_u * (s_x * y) ^ 3) 0 =
        s_u * s_x ^ 3 * 6 := by
      have hfun : (fun y : ℝ ↦ s_u * (s_x * y) ^ 3) = s_u • fun y ↦ (s_x * y) ^ 3 := by
        funext y; simp [smul_eq_mul]
      rw [hfun, iteratedDeriv_const_smul_field,
        iteratedDeriv_comp_mul 3 s_x (fun y : ℝ ↦ y ^ 3) 0, mul_zero, h3, smul_eq_mul,
        smul_eq_mul]
      ring
    have hd_cub : deriv (fun y : ℝ ↦ y ^ 3) 0 = 0 := by
      simp
    have hd_cub_scaled : deriv (fun y : ℝ ↦ s_u * (s_x * y) ^ 3) 0 = 0 := by
      rw [deriv_const_mul_field]
      have h1' := iteratedDeriv_comp_mul 1 s_x (fun y : ℝ ↦ y ^ 3) 0
      rw [iteratedDeriv_one, iteratedDeriv_one, mul_zero, hd_cub, smul_zero] at h1'
      simp [h1']
    rw [gardnerResidual_def, gardnerResidual_def] at h
    simp only [mul_zero, zero_pow (by norm_num : 3 ≠ 0), deriv_const', zero_add, mul_zero,
      hd_cub_scaled, hd_cub, h3_scaled, h3] at h
    have hsx3 : s_x ^ 3 = s_x := by linear_combination s_x * hsx
    rw [hsx3] at h
    linarith
  have hstx : s_t = s_x := by
    linear_combination s_u * h1 - s_u * h2 - (s_t - s_x) * hsu
  have hlin : ∀ a : ℝ,
      α' * (s_u * a) * (s_u * s_x) + β' * (s_u * a) ^ 2 * (s_u * s_x) =
        c * (α * a + β * a ^ 2) := by
    intro a
    have h := hres (fun _ x ↦ a + x) (contDiff_const.add contDiff_snd) 0 0
    have hd_a : deriv (fun y : ℝ ↦ a + y) 0 = 1 := by
      simp
    have hd_a_fun : deriv (fun y : ℝ ↦ a + y) = fun _ ↦ 1 := by
      funext y
      simp
    have h3_a : iteratedDeriv 3 (fun y : ℝ ↦ a + y) 0 = 0 := by
      rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_one, hd_a_fun]
      simp
    have hd_sa : deriv (fun y : ℝ ↦ s_u * (a + s_x * y)) 0 = s_u * s_x := by
      simp
    have hd_sa_fun : deriv (fun y : ℝ ↦ s_u * (a + s_x * y)) = fun _ ↦ s_u * s_x := by
      funext y
      simp
    have h3_sa : iteratedDeriv 3 (fun y : ℝ ↦ s_u * (a + s_x * y)) 0 = 0 := by
      rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_one, hd_sa_fun]
      simp
    rw [gardnerResidual_def, gardnerResidual_def] at h
    simp only [mul_zero, add_zero, deriv_const', zero_add, hd_sa, h3_sa, hd_a, h3_a] at h
    linarith
  have ha1 := hlin 1
  have ha2 := hlin 2
  have hbeta : β' = β := by
    have hdiff : 2 * β' * s_u ^ 3 * s_x = 2 * c * β := by
      linear_combination ha2 - 2 * ha1
    rw [← h2] at hdiff
    have hdiff2 : 2 * s_u * s_x * (β' - β) = 0 := by
      linear_combination hdiff - (2 * β' * s_u * s_x) * hsu
    have hsx_eq : s_x * (β' - β) = 0 := by
      linear_combination (1 / 2 : ℝ) * s_u * hdiff2 - (s_x * (β' - β)) * hsu
    linear_combination s_x * hsx_eq - (β' - β) * hsx
  have halpha : α' = s_u * α := by
    rw [hbeta, ← h2] at ha1
    have ha1' : s_x * (α' - s_u * α) = 0 := by
      linear_combination ha1 - (α' * s_x) * hsu - (β * s_u * s_x) * hsu
    linear_combination s_x * ha1' - (α' - s_u * α) * hsx
  exact ⟨hstx, halpha, hbeta, h2.symm⟩

end ClassicalPDE

/-! ### 3. Scaling symmetries and uniformity in rank (Section 4) -/

section ScalingSymmetry

/-- Explicit scaling covariance of the KdV residual under
$(x, t, u) \mapsto (\kappa^{-1} x, \kappa^{-3} t, \kappa^2 u)$: setting
$\tilde{u}(\tilde{t}, \tilde{x}) = \kappa^2 u(\kappa^3 \tilde{t}, \kappa \tilde{x})$,
the original residual scales by $\kappa^{-5}$. -/
theorem kdv_scaling_residual {α κ : ℝ} (hκ : κ ≠ 0) {u : ℝ → ℝ → ℝ} {t x : ℝ}
    (ht : DifferentiableAt ℝ (fun s ↦ u s x) t) :
    let uTilde : ℝ → ℝ → ℝ := fun t' x' ↦ κ ^ 2 * u (κ ^ 3 * t') (κ * x')
    gardnerResidual α 0 u t x =
      κ ^ (-5 : ℤ) * gardnerResidual α 0 uTilde (κ⁻¹ ^ 3 * t) (κ⁻¹ * x) := by
  intro uTilde
  have hkx : κ * (κ⁻¹ * x) = x := mul_inv_cancel_left₀ hκ x
  have hkt : κ ^ 3 * (κ⁻¹ ^ 3 * t) = t := by
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hκ, one_pow, one_mul]
  have hd_t : deriv (fun s ↦ uTilde s (κ⁻¹ * x)) (κ⁻¹ ^ 3 * t) =
      κ ^ 5 * deriv (fun s ↦ u s x) t := by
    have hd1 : HasDerivAt (fun s ↦ u (κ ^ 3 * s) x)
        (deriv (fun s ↦ u s x) t * (κ ^ 3 * 1)) (κ⁻¹ ^ 3 * t) := by
      have h0 := ht.hasDerivAt
      rw [← hkt] at h0
      have hc := h0.comp (κ⁻¹ ^ 3 * t) ((hasDerivAt_id _).const_mul (κ ^ 3))
      simpa only [Function.comp_def, hkt] using hc
    have hd2 : HasDerivAt (fun s ↦ uTilde s (κ⁻¹ * x))
        (κ ^ 2 * (deriv (fun s ↦ u s x) t * (κ ^ 3 * 1))) (κ⁻¹ ^ 3 * t) := by
      simpa [uTilde, hkx] using hd1.const_mul (κ ^ 2)
    rw [hd2.deriv]
    ring
  have hd_x : deriv (uTilde (κ⁻¹ ^ 3 * t)) (κ⁻¹ * x) = κ ^ 3 * deriv (u t) x := by
    have hfun : uTilde (κ⁻¹ ^ 3 * t) = fun y ↦ κ ^ 2 * u t (κ * y) := by
      funext y; dsimp only [uTilde]; rw [hkt]
    rw [hfun, deriv_const_mul_field]
    have h1 := iteratedDeriv_comp_mul 1 κ (u t) (κ⁻¹ * x)
    rw [iteratedDeriv_one, iteratedDeriv_one, pow_one, smul_eq_mul, hkx] at h1
    rw [h1]
    ring
  have hd_3x : iteratedDeriv 3 (uTilde (κ⁻¹ ^ 3 * t)) (κ⁻¹ * x) =
      κ ^ 5 * iteratedDeriv 3 (u t) x := by
    have hfun : uTilde (κ⁻¹ ^ 3 * t) = (κ ^ 2 : ℝ) • fun y ↦ u t (κ * y) := by
      funext y; dsimp only [uTilde, Pi.smul_apply]; rw [hkt, smul_eq_mul]
    rw [hfun, iteratedDeriv_const_smul_field, iteratedDeriv_comp_mul 3 κ (u t) (κ⁻¹ * x),
      hkx, smul_eq_mul, smul_eq_mul]
    ring
  rw [gardnerResidual_def, gardnerResidual_def, hd_t, hd_x, hd_3x]
  have huval : uTilde (κ⁻¹ ^ 3 * t) (κ⁻¹ * x) = κ ^ 2 * u t x := by
    dsimp only [uTilde]; rw [hkt, hkx]
  rw [huval, zpow_neg, show (κ ^ (5 : ℤ)) = κ ^ 5 by norm_cast]
  field_simp [hκ]
  ring

/-- Scaling invariance of the KdV equation under
$(x, t, u) \mapsto (\kappa^{-1} x, \kappa^{-3} t, \kappa^2 u)$. -/
theorem IsKdVSolution.scale {α : ℝ} (κ : ℝ) {u : ℝ → ℝ → ℝ} (h : IsKdVSolution α u) :
    IsKdVSolution α (fun t x ↦ κ ^ 2 * u (κ ^ 3 * t) (κ * x)) := by
  by_cases hκ : κ = 0
  · subst hκ
    rw [isKdVSolution_def]
    simpa using isGardnerSolution_const α 0 (0 : ℝ)
  · refine isKdVSolution_iff.mpr ⟨?_, ?_, ?_⟩
    · intro t x
      exact (((h.1 (κ ^ 3 * t) (κ * x)).comp t
        ((differentiableAt_id).const_mul (κ ^ 3))).const_mul (κ ^ 2))
    · intro t
      exact contDiff_const.mul ((h.2.1 (κ ^ 3 * t)).comp (contDiff_const.mul contDiff_id))
    · intro t x
      have hres := kdv_scaling_residual (α := α) hκ (h.1 (κ ^ 3 * t) (κ * x))
      have hzero : gardnerResidual α 0 u (κ ^ 3 * t) (κ * x) = 0 := h.2.2 _ _
      rw [hzero] at hres
      have hinv1 : κ⁻¹ ^ 3 * (κ ^ 3 * t) = t := by
        rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hκ, one_pow, one_mul]
      have hinv2 : κ⁻¹ * (κ * x) = x := inv_mul_cancel_left₀ hκ x
      rw [hinv1, hinv2] at hres
      have hpow_ne : κ ^ (-5 : ℤ) ≠ 0 := zpow_ne_zero (-5) hκ
      have h0 : gardnerResidual α 0 (fun t' x' ↦ κ ^ 2 * u (κ ^ 3 * t') (κ * x')) t x = 0 :=
        (mul_eq_zero.mp hres.symm).resolve_left hpow_ne
      simpa [gardnerResidual_def] using h0

/-- Scaling invariance of the mKdV equation under
$(x, t, u) \mapsto (\kappa^{-1} x, \kappa^{-3} t, \kappa u)$. -/
theorem IsMKdVSolution.scale {β : ℝ} (κ : ℝ) {u : ℝ → ℝ → ℝ} (h : IsMKdVSolution β u) :
    IsMKdVSolution β (fun t x ↦ κ * u (κ ^ 3 * t) (κ * x)) := by
  refine isMKdVSolution_iff.mpr ⟨?_, ?_, ?_⟩
  · intro t x
    exact (((h.1 (κ ^ 3 * t) (κ * x)).comp t
      ((differentiableAt_id).const_mul (κ ^ 3))).const_mul κ)
  · intro t
    exact contDiff_const.mul ((h.2.1 (κ ^ 3 * t)).comp (contDiff_const.mul contDiff_id))
  · intro t x
    have hd_t : deriv (fun s ↦ κ * u (κ ^ 3 * s) (κ * x)) t =
        κ ^ 4 * deriv (fun s ↦ u s (κ * x)) (κ ^ 3 * t) := by
      have hd1 : HasDerivAt (fun s ↦ u (κ ^ 3 * s) (κ * x))
          (deriv (fun s ↦ u s (κ * x)) (κ ^ 3 * t) * (κ ^ 3 * 1)) t :=
        (h.1 (κ ^ 3 * t) (κ * x)).hasDerivAt.comp t ((hasDerivAt_id t).const_mul (κ ^ 3))
      rw [(hd1.const_mul κ).deriv]
      ring
    have hd_x : deriv (fun y ↦ κ * u (κ ^ 3 * t) (κ * y)) x =
        κ ^ 2 * deriv (u (κ ^ 3 * t)) (κ * x) := by
      rw [deriv_const_mul_field]
      have h1 := iteratedDeriv_comp_mul 1 κ (u (κ ^ 3 * t)) x
      rw [iteratedDeriv_one, iteratedDeriv_one, pow_one, smul_eq_mul] at h1
      rw [h1]; ring
    have hd_3x : iteratedDeriv 3 (fun y ↦ κ * u (κ ^ 3 * t) (κ * y)) x =
        κ ^ 4 * iteratedDeriv 3 (u (κ ^ 3 * t)) (κ * x) := by
      have hfun : (fun y ↦ κ * u (κ ^ 3 * t) (κ * y)) = κ • fun y ↦ u (κ ^ 3 * t) (κ * y) := by
        funext y; simp [smul_eq_mul]
      rw [hfun, iteratedDeriv_const_smul_field, iteratedDeriv_comp_mul 3 κ (u (κ ^ 3 * t)) x,
        smul_eq_mul, smul_eq_mul]
      ring
    have hres := h.2.2 (κ ^ 3 * t) (κ * x)
    rw [gardnerResidual_def] at hres
    rw [hd_t, hd_x, hd_3x]
    linear_combination κ ^ 4 * hres

/-- Scaling symmetry of the Gardner equation under
$(x, t, u, \alpha) \mapsto (\kappa^{-1} x, \kappa^{-3} t, \kappa u, \kappa \alpha)$. -/
theorem IsGardnerSolution.scale {α β : ℝ} (κ : ℝ) {u : ℝ → ℝ → ℝ} (h : IsGardnerSolution α β u) :
    IsGardnerSolution (κ * α) β (fun t x ↦ κ * u (κ ^ 3 * t) (κ * x)) := by
  refine isGardnerSolution_iff.mpr ⟨?_, ?_, ?_⟩
  · intro t x
    exact (((h.1 (κ ^ 3 * t) (κ * x)).comp t
      ((differentiableAt_id).const_mul (κ ^ 3))).const_mul κ)
  · intro t
    exact contDiff_const.mul ((h.2.1 (κ ^ 3 * t)).comp (contDiff_const.mul contDiff_id))
  · intro t x
    have hd_t : deriv (fun s ↦ κ * u (κ ^ 3 * s) (κ * x)) t =
        κ ^ 4 * deriv (fun s ↦ u s (κ * x)) (κ ^ 3 * t) := by
      have hd1 : HasDerivAt (fun s ↦ u (κ ^ 3 * s) (κ * x))
          (deriv (fun s ↦ u s (κ * x)) (κ ^ 3 * t) * (κ ^ 3 * 1)) t :=
        (h.1 (κ ^ 3 * t) (κ * x)).hasDerivAt.comp t ((hasDerivAt_id t).const_mul (κ ^ 3))
      rw [(hd1.const_mul κ).deriv]
      ring
    have hd_x : deriv (fun y ↦ κ * u (κ ^ 3 * t) (κ * y)) x =
        κ ^ 2 * deriv (u (κ ^ 3 * t)) (κ * x) := by
      rw [deriv_const_mul_field]
      have h1 := iteratedDeriv_comp_mul 1 κ (u (κ ^ 3 * t)) x
      rw [iteratedDeriv_one, iteratedDeriv_one, pow_one, smul_eq_mul] at h1
      rw [h1]; ring
    have hd_3x : iteratedDeriv 3 (fun y ↦ κ * u (κ ^ 3 * t) (κ * y)) x =
        κ ^ 4 * iteratedDeriv 3 (u (κ ^ 3 * t)) (κ * x) := by
      have hfun : (fun y ↦ κ * u (κ ^ 3 * t) (κ * y)) = κ • fun y ↦ u (κ ^ 3 * t) (κ * y) := by
        funext y; simp [smul_eq_mul]
      rw [hfun, iteratedDeriv_const_smul_field, iteratedDeriv_comp_mul 3 κ (u (κ ^ 3 * t)) x,
        smul_eq_mul, smul_eq_mul]
      ring
    have hres := h.2.2 (κ ^ 3 * t) (κ * x)
    rw [gardnerResidual_def] at hres ⊢
    rw [hd_t, hd_x, hd_3x]
    linear_combination κ ^ 4 * hres

/-- Linear weight system enforcing uniformity in rank of the KdV equation. -/
theorem kdv_weight_equations_iff (wU wDx wDt : ℤ) :
    (wU + wDt = 2 * wU + wDx ∧ 2 * wU + wDx = wU + 3 * wDx) ↔
      (wDt = 3 * wDx ∧ wU = 2 * wDx) := by
  omega

/-- Linear weight system enforcing uniformity in rank of the mKdV equation. -/
theorem mkdv_weight_equations_iff (wU wDx wDt : ℤ) :
    (wU + wDt = 3 * wU + wDx ∧ 3 * wU + wDx = wU + 3 * wDx) ↔
      (wDt = 3 * wDx ∧ wU = wDx) := by
  omega

/-- Linear weight system enforcing uniformity in rank of the Gardner equation when the quadratic
parameter $\alpha$ carries a scaling weight $W(\alpha)$. -/
theorem gardner_weight_equations_iff (wU wDx wDt wAlpha : ℤ) :
    (wU + wDt = wAlpha + 2 * wU + wDx ∧
        wAlpha + 2 * wU + wDx = 3 * wU + wDx ∧
        3 * wU + wDx = wU + 3 * wDx) ↔
      (wDt = 3 * wDx ∧ wU = wDx ∧ wAlpha = wDx) := by
  omega

/-- Canonical Gardner scaling weights on `Option ℕ`, where `none` represents $\alpha$ with weight
$1$ and `some k` represents $u_{kx}$ with weight $k + 1$ (normalizing $W(\partial_x) = 1$). -/
def gardnerJetWeight : Option ℕ → ℕ
  | none => 1
  | some k => k + 1

/-- Definitional characterization of `gardnerJetWeight` on $\alpha$. -/
@[simp]
lemma gardnerJetWeight_none : gardnerJetWeight none = 1 := by rfl

/-- Definitional characterization of `gardnerJetWeight` on $u_{kx}$. -/
@[simp]
lemma gardnerJetWeight_some (k : ℕ) : gardnerJetWeight (some k) = k + 1 := by rfl

/-- The Gardner spatial flux polynomial $\alpha u u_x + \beta u^2 u_x + u_{3x}$ viewed in
`MvPolynomial (Option ℕ) R` (with `X none = α` and `X (some k) = u_{kx}`) is uniform of rank 4
under `gardnerJetWeight`. -/
theorem isWeightedHomogeneous_gardner_rhs {R : Type*} [CommRing R] (β : R) :
    IsWeightedHomogeneous gardnerJetWeight
      (X none * X (some 0) * X (some 1) + C β * X (some 0) ^ 2 * X (some 1) +
        X (some 3) : MvPolynomial (Option ℕ) R) 4 := by
  have h1 : IsWeightedHomogeneous gardnerJetWeight
      (X none * X (some 0) * X (some 1) : MvPolynomial (Option ℕ) R) 4 := by
    have ha : IsWeightedHomogeneous gardnerJetWeight (X none : MvPolynomial (Option ℕ) R) 1 :=
      isWeightedHomogeneous_X _ _ _
    have h0 : IsWeightedHomogeneous gardnerJetWeight (X (some 0) : MvPolynomial (Option ℕ) R) 1 :=
      isWeightedHomogeneous_X _ _ _
    have h1' : IsWeightedHomogeneous gardnerJetWeight (X (some 1) : MvPolynomial (Option ℕ) R) 2 :=
      isWeightedHomogeneous_X _ _ _
    simpa using (ha.mul h0).mul h1'
  have h2 : IsWeightedHomogeneous gardnerJetWeight
      (C β * X (some 0) ^ 2 * X (some 1) : MvPolynomial (Option ℕ) R) 4 := by
    have hc : IsWeightedHomogeneous gardnerJetWeight (C β : MvPolynomial (Option ℕ) R) 0 :=
      isWeightedHomogeneous_C _ _
    have h0 : IsWeightedHomogeneous gardnerJetWeight (X (some 0) : MvPolynomial (Option ℕ) R) 1 :=
      isWeightedHomogeneous_X _ _ _
    have h1' : IsWeightedHomogeneous gardnerJetWeight (X (some 1) : MvPolynomial (Option ℕ) R) 2 :=
      isWeightedHomogeneous_X _ _ _
    simpa using (hc.mul (h0.pow 2)).mul h1'
  have h3 : IsWeightedHomogeneous gardnerJetWeight (X (some 3) : MvPolynomial (Option ℕ) R) 4 :=
    isWeightedHomogeneous_X _ _ _
  exact (h1.add h2).add h3

end ScalingSymmetry

/-! ### 4. Jet-space polynomial for Gardner and smooth evaluation bridge -/

section JetBridge

/-- The Gardner evolution polynomial
$F = -(\alpha u u_x + \beta u^2 u_x + u_{3x}) \in R[X_n : n \in \mathbb{N}]$. -/
noncomputable def gardnerF {R : Type*} [CommRing R] (α β : R) : MvPolynomial ℕ R :=
  -(C α * X 0 * X 1 + C β * X 0 ^ 2 * X 1 + X 3)

/-- Definitional characterization of `gardnerF`. -/
lemma gardnerF_def {R : Type*} [CommRing R] (α β : R) :
    gardnerF α β = -(C α * X 0 * X 1 + C β * X 0 ^ 2 * X 1 + X 3) := by
  rfl

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]

/-- Algebra homomorphism evaluating a differential polynomial $P \in \mathbb{k}[X_n : n \in
\mathbb{N}]$ on the spatial jet of a function `u : ℝ → ℝ → 𝕜` at `(t, x)`, sending
$X_k \mapsto \partial_x^k u(t, x)$. -/
noncomputable def jetEval (u : ℝ → ℝ → 𝕜) (t x : ℝ) : MvPolynomial ℕ 𝕜 →ₐ[𝕜] 𝕜 :=
  MvPolynomial.aeval fun k : ℕ ↦ iteratedDeriv k (u t) x

/-- Definitional characterization of `jetEval`. -/
lemma jetEval_def (u : ℝ → ℝ → 𝕜) (t x : ℝ) :
    jetEval u t x = MvPolynomial.aeval fun k : ℕ ↦ iteratedDeriv k (u t) x := by
  rfl

/-- Evaluation of `jetEval` on a jet indeterminate $X_k$. -/
@[simp, grind =]
lemma jetEval_X (u : ℝ → ℝ → 𝕜) (t x : ℝ) (k : ℕ) :
    jetEval u t x (X k) = iteratedDeriv k (u t) x := by
  rw [jetEval_def, aeval_X]

/-- Evaluation of `jetEval` on a constant. -/
lemma jetEval_C (u : ℝ → ℝ → 𝕜) (t x : ℝ) (c : 𝕜) :
    jetEval u t x (C c) = c := by
  rw [jetEval_def, aeval_C, Algebra.algebraMap_self, RingHom.id_apply]

/-- Evaluation of `gardnerF` along `jetEval`. -/
lemma jetEval_gardnerF (α β : 𝕜) (u : ℝ → ℝ → 𝕜) (t x : ℝ) :
    jetEval u t x (gardnerF α β) =
      -(α * u t x * deriv (u t) x + β * u t x ^ 2 * deriv (u t) x +
        iteratedDeriv 3 (u t) x) := by
  simp [gardnerF_def]

private lemma contDiff_iteratedDeriv_top {f : ℝ → 𝕜} (hf : ContDiff ℝ ⊤ f) (k : ℕ) :
    ContDiff ℝ ⊤ (iteratedDeriv k f) := by
  induction k with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hfun : deriv (iteratedDeriv k f) = fun x ↦ fderiv ℝ (iteratedDeriv k f) x 1 := by
      funext x
      exact ((ih.differentiable (by norm_num) x).hasFDerivAt.hasDerivAt).deriv
    rw [hfun]
    exact (ih.fderiv_right (m := ⊤) (by norm_num)).clm_apply contDiff_const

/-- Analytic spatial differentiation of `jetEval`: for any spatially smooth profile `u t`,
$\frac{\partial}{\partial x} \mathrm{jetEval}(u, t, x)(P) =
\mathrm{jetEval}(u, t, x)(D_x P)$. -/
theorem hasDerivAt_jetEval_x {u : ℝ → ℝ → 𝕜} {t : ℝ} (hu : ContDiff ℝ ⊤ (u t))
    (P : MvPolynomial ℕ 𝕜) (x : ℝ) :
    HasDerivAt (fun y ↦ jetEval u t y P)
      (jetEval u t x (natShiftDerivation 𝕜 P)) x := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [← algebraMap_eq, Derivation.map_algebraMap, map_zero]
    simpa [algebraMap_eq] using hasDerivAt_const x c
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p k hp =>
    simp only [map_mul, jetEval_X, Derivation.leibniz, natShiftDerivation_X, smul_eq_mul, map_add]
    have hxk : HasDerivAt (fun y ↦ iteratedDeriv k (u t) y) (iteratedDeriv (k + 1) (u t) x) x := by
      have hcd : ContDiff ℝ 1 (iteratedDeriv k (u t)) :=
        (contDiff_iteratedDeriv_top hu k).of_le le_top
      have hd := (hcd.differentiable (by norm_num) x).hasDerivAt
      rwa [← iteratedDeriv_succ] at hd
    convert hp.mul hxk using 1
    ring

/-- Spatial smoothness of `y ↦ jetEval u t y P` for a smooth profile `u t`. -/
theorem contDiff_jetEval_x {u : ℝ → ℝ → 𝕜} {t : ℝ} (hu : ContDiff ℝ ⊤ (u t))
    (P : MvPolynomial ℕ 𝕜) :
    ContDiff ℝ ⊤ (fun y ↦ jetEval u t y P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [jetEval_C]
    exact contDiff_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p k hp =>
    simp only [map_mul, jetEval_X]
    exact hp.mul (contDiff_iteratedDeriv_top hu k)

/-- Time differentiation of the $k$-th spatial derivative along a jointly smooth evolution PDE
$u_t = F(u, u_x, \dots)$: $\partial_t (\partial_x^k u) = \partial_x^k (\partial_t u) =
\mathrm{jetEval}(u, t, x)(D_x^k F)$. -/
theorem hasDerivAt_iteratedDeriv_t
    {u : ℝ → ℝ → 𝕜} (hu : ContDiff ℝ ⊤ (Function.uncurry u))
    {F : MvPolynomial ℕ 𝕜}
    (hevo : ∀ s y, deriv (fun τ ↦ u τ y) s = jetEval u s y F)
    (k : ℕ) (t x : ℝ) :
    HasDerivAt (fun s ↦ iteratedDeriv k (u s) x)
      (jetEval u t x ((⇑(natShiftDerivation 𝕜))^[k] F)) t := by
  have hspatial : ∀ s : ℝ, ContDiff ℝ ⊤ (u s) := fun s ↦
    hu.comp (contDiff_const.prodMk contDiff_id)
  have hdt_k : ∀ (m : ℕ) (s y : ℝ),
      HasDerivAt (fun τ ↦ iteratedDeriv m (u τ) y)
        (iteratedDeriv m (fun z ↦ deriv (fun τ ↦ u τ z) s) y) s := by
    intro m
    induction m with
    | zero =>
      intro s y
      simp only [iteratedDeriv_zero]
      have hcd_t : ContDiff ℝ ⊤ (fun τ ↦ u τ y) :=
        hu.comp (contDiff_id.prodMk contDiff_const)
      exact (hcd_t.differentiable (by norm_num) s).hasDerivAt
    | succ m ih =>
      intro s y
      have hcd_m : ContDiff ℝ ⊤ (Function.uncurry fun τ z ↦ iteratedDeriv m (u τ) z) := by
        have hstep : ∀ n : ℕ,
            ContDiff ℝ ⊤ (Function.uncurry fun τ z ↦ iteratedDeriv n (u τ) z) := by
          intro n
          induction n with
          | zero => simpa [iteratedDeriv_zero] using hu
          | succ n ihn =>
            have hderiv_eq : (Function.uncurry fun τ z ↦ iteratedDeriv (n + 1) (u τ) z) =
                fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry fun τ z ↦ iteratedDeriv n (u τ) z) p
                  (0, 1) := by
              funext ⟨τ, z⟩
              rw [Function.uncurry_apply_pair, iteratedDeriv_succ]
              have hd : HasDerivAt (fun w ↦ iteratedDeriv n (u τ) w)
                  (fderiv ℝ (Function.uncurry fun τ' z' ↦ iteratedDeriv n (u τ') z') (τ, z)
                    (0, 1)) z := by
                have hf := (ihn.differentiable (by norm_num) (τ, z)).hasFDerivAt
                have hg : HasDerivAt (fun w : ℝ ↦ (τ, w)) (0, 1) z :=
                  (hasDerivAt_const z τ).prodMk (hasDerivAt_id z)
                exact hf.comp_hasDerivAt z hg
              exact hd.deriv
            rw [hderiv_eq]
            exact (ihn.fderiv_right (m := ⊤) (by norm_num)).clm_apply contDiff_const
        exact hstep m
      have hcd_fd : ContDiff ℝ ⊤
          (fderiv ℝ (Function.uncurry fun τ z ↦ iteratedDeriv m (u τ) z)) :=
        hcd_m.fderiv_right (m := ⊤) (by norm_num)
      have hschwarz :
          fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ
            (Function.uncurry fun τ z ↦ iteratedDeriv m (u τ) z) p (0, 1)) (s, y) (1, 0) =
          fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ
            (Function.uncurry fun τ z ↦ iteratedDeriv m (u τ) z) p (1, 0)) (s, y) (0, 1) := by
        have hsym := hcd_m.contDiffAt.isSymmSndFDerivAt (by norm_num) (x := (s, y))
        have hfd := (hcd_fd.differentiable (by norm_num) (s, y)).hasFDerivAt
        have hl := ((ContinuousLinearMap.apply ℝ 𝕜 ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp
          (s, y) hfd).fderiv
        have hr := ((ContinuousLinearMap.apply ℝ 𝕜 ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp
          (s, y) hfd).fderiv
        change fderiv ℝ ((ContinuousLinearMap.apply ℝ 𝕜 ((0 : ℝ), (1 : ℝ))) ∘
            fderiv ℝ (Function.uncurry fun τ z ↦ iteratedDeriv m (u τ) z)) (s, y) (1, 0) =
          fderiv ℝ ((ContinuousLinearMap.apply ℝ 𝕜 ((1 : ℝ), (0 : ℝ))) ∘
            fderiv ℝ (Function.uncurry fun τ z ↦ iteratedDeriv m (u τ) z)) (s, y) (0, 1)
        rw [hl, hr]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
        exact (hsym (0, 1) (1, 0)).symm
      have hl_eq :
          HasDerivAt (fun τ ↦ iteratedDeriv (m + 1) (u τ) y)
            (fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ
              (Function.uncurry fun τ z ↦ iteratedDeriv m (u τ) z) p (0, 1)) (s, y) (1, 0)) s := by
        have hfun : (fun τ ↦ iteratedDeriv (m + 1) (u τ) y) =
            fun τ ↦ fderiv ℝ (Function.uncurry fun τ' z' ↦ iteratedDeriv m (u τ') z') (τ, y)
              (0, 1) := by
          funext τ
          rw [iteratedDeriv_succ]
          have hf := (hcd_m.differentiable (by norm_num) (τ, y)).hasFDerivAt
          have hg : HasDerivAt (fun w : ℝ ↦ (τ, w)) (0, 1) y :=
            (hasDerivAt_const y τ).prodMk (hasDerivAt_id y)
          exact (hf.comp_hasDerivAt y hg).deriv
        rw [hfun]
        have hcd1 : ContDiff ℝ ⊤
            (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry fun τ' z' ↦ iteratedDeriv m (u τ') z') p
              (0, 1)) :=
          hcd_fd.clm_apply contDiff_const
        have hf := (hcd1.differentiable (by norm_num) (s, y)).hasFDerivAt
        have hg : HasDerivAt (fun τ : ℝ ↦ (τ, y)) (1, 0) s :=
          (hasDerivAt_id s).prodMk (hasDerivAt_const s y)
        exact hf.comp_hasDerivAt s hg
      have hr_eq :
          fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ
            (Function.uncurry fun τ z ↦ iteratedDeriv m (u τ) z) p (1, 0)) (s, y) (0, 1) =
          iteratedDeriv (m + 1) (fun z ↦ deriv (fun τ ↦ u τ z) s) y := by
        have hfun : (fun z ↦ fderiv ℝ (Function.uncurry fun τ' z' ↦ iteratedDeriv m (u τ') z')
              (s, z) (1, 0)) =
            fun z ↦ iteratedDeriv m (fun w ↦ deriv (fun τ ↦ u τ w) s) z := by
          funext z
          have hf := (hcd_m.differentiable (by norm_num) (s, z)).hasFDerivAt
          have hg : HasDerivAt (fun τ : ℝ ↦ (τ, z)) (1, 0) s :=
            (hasDerivAt_id s).prodMk (hasDerivAt_const s z)
          have hd0 : HasDerivAt (fun τ ↦ iteratedDeriv m (u τ) z)
              (fderiv ℝ (Function.uncurry fun τ' z' ↦ iteratedDeriv m (u τ') z') (s, z) (1, 0))
              s := by
            simpa [Function.comp_def] using hf.comp_hasDerivAt s hg
          exact hd0.unique (ih s z)
        have hcd2 : ContDiff ℝ ⊤
            (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry fun τ' z' ↦ iteratedDeriv m (u τ') z') p
              (1, 0)) :=
          hcd_fd.clm_apply contDiff_const
        have hf := (hcd2.differentiable (by norm_num) (s, y)).hasFDerivAt
        have hg : HasDerivAt (fun w : ℝ ↦ (s, w)) (0, 1) y :=
          (hasDerivAt_const y s).prodMk (hasDerivAt_id y)
        have hd := hf.comp_hasDerivAt y hg
        change HasDerivAt (fun w ↦ fderiv ℝ
          (Function.uncurry fun τ' z' ↦ iteratedDeriv m (u τ') z') (s, w) (1, 0)) _ y at hd
        rw [hfun] at hd
        rw [iteratedDeriv_succ, hd.deriv]
      rw [hschwarz, hr_eq] at hl_eq
      exact hl_eq
  have hiter_jet : ∀ (m : ℕ) (y : ℝ),
      iteratedDeriv m (fun z ↦ jetEval u t z F) y =
        jetEval u t y ((⇑(natShiftDerivation 𝕜))^[m] F) := by
    intro m
    induction m with
    | zero => intro y; simp
    | succ m ih =>
      intro y
      rw [iteratedDeriv_succ]
      have hfun : iteratedDeriv m (fun z ↦ jetEval u t z F) =
          fun z ↦ jetEval u t z ((⇑(natShiftDerivation 𝕜))^[m] F) := funext ih
      rw [hfun, (hasDerivAt_jetEval_x (hspatial t) _ y).deriv, Function.iterate_succ_apply']
  have heq_f : (fun z ↦ deriv (fun τ ↦ u τ z) t) = fun z ↦ jetEval u t z F :=
    funext fun z ↦ hevo t z
  have hd := hdt_k k t x
  rw [heq_f, hiter_jet k x] at hd
  exact hd

/-- Analytic time differentiation of `jetEval` along a jointly smooth evolution PDE
$u_t = F(u, u_x, \dots)$:
$\frac{\partial}{\partial t} \mathrm{jetEval}(u, t, x)(P) =
\mathrm{jetEval}(u, t, x)(D_F P)$. -/
theorem hasDerivAt_jetEval_t
    {u : ℝ → ℝ → 𝕜} (hu : ContDiff ℝ ⊤ (Function.uncurry u))
    {F : MvPolynomial ℕ 𝕜}
    (hevo : ∀ s y, deriv (fun τ ↦ u τ y) s = jetEval u s y F)
    (P : MvPolynomial ℕ 𝕜) (t x : ℝ) :
    HasDerivAt (fun s ↦ jetEval u s x P)
      (jetEval u t x (evolutionDeriv F P)) t := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [← algebraMap_eq, Derivation.map_algebraMap, map_zero]
    simpa [algebraMap_eq] using hasDerivAt_const t c
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p k hp =>
    simp only [map_mul, jetEval_X, Derivation.leibniz, evolutionDeriv_X, smul_eq_mul, map_add]
    have hxk := hasDerivAt_iteratedDeriv_t hu hevo k t x
    convert hp.mul hxk using 1
    ring

/-- A jointly smooth Gardner solution satisfies the evolution condition
$u_t = \mathrm{jetEval}(u, t, x)(\mathrm{gardnerF}\; \alpha\; \beta)$. -/
lemma IsGardnerSolution.evolution_eq {α β : 𝕜} {u : ℝ → ℝ → 𝕜}
    (h : IsGardnerSolution α β u) (t x : ℝ) :
    deriv (fun s ↦ u s x) t = jetEval u t x (gardnerF α β) := by
  have hres := h.2.2 t x
  rw [gardnerResidual_def] at hres
  rw [jetEval_gardnerF]
  exact eq_neg_of_add_eq_zero_left (by
    have hassoc :
        deriv (fun s ↦ u s x) t +
          (α * u t x * deriv (u t) x + β * u t x ^ 2 * deriv (u t) x +
            iteratedDeriv 3 (u t) x) = 0 := by
      simpa [add_assoc] using hres
    exact hassoc)

end JetBridge

end Papers.arxiv_2408_07973
