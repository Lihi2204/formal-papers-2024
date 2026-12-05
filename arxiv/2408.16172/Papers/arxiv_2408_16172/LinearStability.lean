module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Carter, Arjen Doelman, Peter van
   Heijster, Daniel Levy, Philip Maini, Erin Okey, Paige Yeung, "Deformations of acid-mediated
   invasive tumors in a model with Allee effect", arXiv:2408.16172,
   https://arxiv.org/abs/2408.16172. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Papers.arxiv_2408_16172.Model

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comoving Frame PDE, Linearized Operator, Adjoint, and Long-Wavelength Criterion

This module formalizes Section 3.1 ("Long wavelength (in)stability") of `arXiv:2408.16172`:

- `SatisfiesComovingGGPDE`, `comovingGGSpatialRHS`, and `satisfiesGGPDE_iff_comoving`: the
  comoving-frame reaction-diffusion PDE `\eqref{eq:GGsco}` in coordinates `(\xi, y, \tau)` with
  `\xi = x + c \tau` and its equivalence with `SatisfiesGGPDE` for `C^2` space-time functions.
- `linearOpL`, `adjointOpLA`, and `transverseMultiplier`: the linearized spatial operator
  `\mathbb{L}`, its formal `L^2`-adjoint `\mathbb{L}^A`, and the transverse diffusion multiplier
  appearing in `\eqref{eq:GGseval_mat}` and `\eqref{eq:adjointequation}`.
- `linearization_comovingGGPDE` and `linearOpL_deriv_eq_zero`: linearization of the comoving
  spatial-reaction operator along transverse cosine modes `cos(l y)` and the translation-invariance
  kernel `(u_h', v_h', w_h')` for `\nu = 0` traveling wave profiles.
- `integral_linearOpL_dot_eq_dot_adjointOpLA`, `linearOpL_solvability_of_expansion`,
  `lambdaC2Formula`, and `eq_lambdaC2Formula_of_solvability`: the formal `L^2`-adjoint identity,
  the `O(l^2)` expansion of `\eqref{eq:GGseval_mat}`, and the Fredholm solvability formula
  `\eqref{eq:lambda2c_expression}` for `\lambda_{c,2}`.

## Source correspondence

- `main.tex` (`arXiv:2408.16172`, Section 3.1, equations
  `\eqref{eq:GGsco}`--`\eqref{eq:lambda2c_expression}`).

## Formalization Notes

None for Section 3.1.
-/

namespace Papers.arxiv_2408_16172

open MeasureTheory Filter
open scoped Topology

@[expose] public section

/-! ### 1. Comoving Frame Reaction-Diffusion PDE -/

section ComovingPDE

/-- Spatial-reaction right-hand side of the comoving-frame Gatenby-Gawlinski system
`\eqref{eq:GGsco}` evaluated on spatial profiles `(U, V, W)` at `(xi, y)`. -/
noncomputable def comovingGGSpatialRHS (a κ δ₁ δ₂ δ₃ ρ ε c_h : ℝ)
    (U V W : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (reactionF δ₁ (U p) (W p) - c_h * PaperLib.PDE.planarPartialX U p.1 p.2,
   reactionG a δ₂ ρ (V p) (W p) +
     (PaperLib.PDE.planarPartialX
       (fun q : ℝ × ℝ ↦ (1 + κ - U q) * PaperLib.PDE.planarPartialX V q.1 q.2) p.1 p.2 +
      PaperLib.PDE.planarPartialY
       (fun q : ℝ × ℝ ↦ (1 + κ - U q) * PaperLib.PDE.planarPartialY V q.1 q.2) p.1 p.2) -
     c_h * PaperLib.PDE.planarPartialX V p.1 p.2,
   reactionH δ₃ (V p) (W p) +
     (1 / ε ^ 2) * PaperLib.PDE.planarLaplacian W p -
     c_h * PaperLib.PDE.planarPartialX W p.1 p.2)

theorem comovingGGSpatialRHS_def (a κ δ₁ δ₂ δ₃ ρ ε c_h : ℝ) (U V W : ℝ × ℝ → ℝ) :
    comovingGGSpatialRHS a κ δ₁ δ₂ δ₃ ρ ε c_h U V W = fun p ↦
      (reactionF δ₁ (U p) (W p) - c_h * PaperLib.PDE.planarPartialX U p.1 p.2,
       reactionG a δ₂ ρ (V p) (W p) +
         (PaperLib.PDE.planarPartialX
           (fun q : ℝ × ℝ ↦ (1 + κ - U q) * PaperLib.PDE.planarPartialX V q.1 q.2) p.1 p.2 +
          PaperLib.PDE.planarPartialY
           (fun q : ℝ × ℝ ↦ (1 + κ - U q) * PaperLib.PDE.planarPartialY V q.1 q.2) p.1 p.2) -
         c_h * PaperLib.PDE.planarPartialX V p.1 p.2,
       reactionH δ₃ (V p) (W p) +
         (1 / ε ^ 2) * PaperLib.PDE.planarLaplacian W p -
         c_h * PaperLib.PDE.planarPartialX W p.1 p.2) := rfl

@[simp, grind =]
theorem comovingGGSpatialRHS_apply (a κ δ₁ δ₂ δ₃ ρ ε c_h : ℝ) (U V W : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) :
    comovingGGSpatialRHS a κ δ₁ δ₂ δ₃ ρ ε c_h U V W p =
      (reactionF δ₁ (U p) (W p) - c_h * PaperLib.PDE.planarPartialX U p.1 p.2,
       reactionG a δ₂ ρ (V p) (W p) +
         (PaperLib.PDE.planarPartialX
           (fun q : ℝ × ℝ ↦ (1 + κ - U q) * PaperLib.PDE.planarPartialX V q.1 q.2) p.1 p.2 +
          PaperLib.PDE.planarPartialY
           (fun q : ℝ × ℝ ↦ (1 + κ - U q) * PaperLib.PDE.planarPartialY V q.1 q.2) p.1 p.2) -
         c_h * PaperLib.PDE.planarPartialX V p.1 p.2,
       reactionH δ₃ (V p) (W p) +
         (1 / ε ^ 2) * PaperLib.PDE.planarLaplacian W p -
         c_h * PaperLib.PDE.planarPartialX W p.1 p.2) := rfl

/-- Classical comoving-frame reaction-diffusion system `\eqref{eq:GGsco}` for
`(U, V, W)` in coordinates `(\xi, y, \tau) ∈ ℝ × ℝ × ℝ`. -/
def SatisfiesComovingGGPDE (a κ δ₁ δ₂ δ₃ ρ ε c : ℝ) (U V W : ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ τ : ℝ,
    ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ U p.1 p.2 τ) ∧
    ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ V p.1 p.2 τ) ∧
    ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ W p.1 p.2 τ)) ∧
  (∀ ξ y : ℝ,
    Differentiable ℝ (fun τ ↦ U ξ y τ) ∧
    Differentiable ℝ (fun τ ↦ V ξ y τ) ∧
    Differentiable ℝ (fun τ ↦ W ξ y τ)) ∧
  (∀ ξ y τ : ℝ,
    deriv (fun t ↦ U ξ y t) τ =
      reactionF δ₁ (U ξ y τ) (W ξ y τ) -
      c * PaperLib.PDE.planarPartialX (fun p : ℝ × ℝ ↦ U p.1 p.2 τ) ξ y ∧
    deriv (fun t ↦ V ξ y t) τ =
      reactionG a δ₂ ρ (V ξ y τ) (W ξ y τ) +
      (PaperLib.PDE.planarPartialX
        (fun p : ℝ × ℝ ↦ (1 + κ - U p.1 p.2 τ) *
          PaperLib.PDE.planarPartialX (fun q : ℝ × ℝ ↦ V q.1 q.2 τ) p.1 p.2) ξ y +
       PaperLib.PDE.planarPartialY
        (fun p : ℝ × ℝ ↦ (1 + κ - U p.1 p.2 τ) *
          PaperLib.PDE.planarPartialY (fun q : ℝ × ℝ ↦ V q.1 q.2 τ) p.1 p.2) ξ y) -
      c * PaperLib.PDE.planarPartialX (fun p : ℝ × ℝ ↦ V p.1 p.2 τ) ξ y ∧
    deriv (fun t ↦ W ξ y t) τ =
      reactionH δ₃ (V ξ y τ) (W ξ y τ) +
      (1 / ε ^ 2) * PaperLib.PDE.planarLaplacian (fun p : ℝ × ℝ ↦ W p.1 p.2 τ) (ξ, y) -
      c * PaperLib.PDE.planarPartialX (fun p : ℝ × ℝ ↦ W p.1 p.2 τ) ξ y)

theorem satisfiesComovingGGPDE_def (a κ δ₁ δ₂ δ₃ ρ ε c : ℝ) (U V W : ℝ → ℝ → ℝ → ℝ) :
    SatisfiesComovingGGPDE a κ δ₁ δ₂ δ₃ ρ ε c U V W =
      ((∀ τ : ℝ,
        ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ U p.1 p.2 τ) ∧
        ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ V p.1 p.2 τ) ∧
        ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ W p.1 p.2 τ)) ∧
      (∀ ξ y : ℝ,
        Differentiable ℝ (fun τ ↦ U ξ y τ) ∧
        Differentiable ℝ (fun τ ↦ V ξ y τ) ∧
        Differentiable ℝ (fun τ ↦ W ξ y τ)) ∧
      (∀ ξ y τ : ℝ,
        deriv (fun t ↦ U ξ y t) τ =
          reactionF δ₁ (U ξ y τ) (W ξ y τ) -
          c * PaperLib.PDE.planarPartialX (fun p : ℝ × ℝ ↦ U p.1 p.2 τ) ξ y ∧
        deriv (fun t ↦ V ξ y t) τ =
          reactionG a δ₂ ρ (V ξ y τ) (W ξ y τ) +
          (PaperLib.PDE.planarPartialX
            (fun p : ℝ × ℝ ↦ (1 + κ - U p.1 p.2 τ) *
              PaperLib.PDE.planarPartialX (fun q : ℝ × ℝ ↦ V q.1 q.2 τ) p.1 p.2) ξ y +
           PaperLib.PDE.planarPartialY
            (fun p : ℝ × ℝ ↦ (1 + κ - U p.1 p.2 τ) *
              PaperLib.PDE.planarPartialY (fun q : ℝ × ℝ ↦ V q.1 q.2 τ) p.1 p.2) ξ y) -
          c * PaperLib.PDE.planarPartialX (fun p : ℝ × ℝ ↦ V p.1 p.2 τ) ξ y ∧
        deriv (fun t ↦ W ξ y t) τ =
          reactionH δ₃ (V ξ y τ) (W ξ y τ) +
          (1 / ε ^ 2) *
            PaperLib.PDE.planarLaplacian (fun p : ℝ × ℝ ↦ W p.1 p.2 τ) (ξ, y) -
          c * PaperLib.PDE.planarPartialX (fun p : ℝ × ℝ ↦ W p.1 p.2 τ) ξ y)) := rfl

private lemma iteratedDeriv_two_comp_sub_const (f : ℝ → ℝ) (d x : ℝ) :
    iteratedDeriv 2 (fun t ↦ f (t - d)) x = iteratedDeriv 2 f (x - d) := by
  simp only [iteratedDeriv_succ', iteratedDeriv_zero]
  have hfn : deriv (fun t ↦ f (t - d)) = fun t ↦ deriv f (t - d) := by
    ext t; exact deriv_comp_sub_const f d t
  rw [hfn]
  exact deriv_comp_sub_const (deriv f) d x

private lemma planarPartialX_shift (u : ℝ × ℝ → ℝ) (d ξ y : ℝ) :
    PaperLib.PDE.planarPartialX (fun p ↦ u (p.1 - d, p.2)) ξ y =
      PaperLib.PDE.planarPartialX u (ξ - d) y := by
  rw [PaperLib.PDE.planarPartialX_def, PaperLib.PDE.planarPartialX_def]
  exact deriv_comp_sub_const (fun t ↦ u (t, y)) d ξ

private lemma planarPartialY_shift (u : ℝ × ℝ → ℝ) (d ξ y : ℝ) :
    PaperLib.PDE.planarPartialY (fun p ↦ u (p.1 - d, p.2)) ξ y =
      PaperLib.PDE.planarPartialY u (ξ - d) y := by
  rw [PaperLib.PDE.planarPartialY_def, PaperLib.PDE.planarPartialY_def]

private lemma planarLaplacian_shift (u : ℝ × ℝ → ℝ) (d ξ y : ℝ) :
    PaperLib.PDE.planarLaplacian (fun p ↦ u (p.1 - d, p.2)) (ξ, y) =
      PaperLib.PDE.planarLaplacian u (ξ - d, y) := by
  simp only [PaperLib.PDE.planarLaplacian_def, PaperLib.PDE.planarIteratedPartial_def,
    iteratedDeriv_zero]
  rw [iteratedDeriv_two_comp_sub_const (fun s ↦ u (s, y)) d ξ]

private lemma hasDerivAt_comoving_time {U : ℝ → ℝ → ℝ → ℝ}
    (hU : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ U q.1 q.2.1 q.2.2))
    (c ξ y τ : ℝ) :
    HasDerivAt (fun t ↦ U (ξ - c * t) y t)
      (deriv (fun t ↦ U (ξ - c * τ) y t) τ -
        c * PaperLib.PDE.planarPartialX (fun p : ℝ × ℝ ↦ U p.1 p.2 τ) (ξ - c * τ) y) τ := by
  let Uhat : ℝ × ℝ × ℝ → ℝ := fun q ↦ U q.1 q.2.1 q.2.2
  let q₀ : ℝ × ℝ × ℝ := (ξ - c * τ, y, τ)
  have hUdiff : DifferentiableAt ℝ Uhat q₀ :=
    (hU.differentiable (by decide)).differentiableAt
  have hγ₁ : HasDerivAt (fun t ↦ ξ - c * t) (-c) τ := by
    simpa using (hasDerivAt_const τ ξ).fun_sub ((hasDerivAt_id τ).const_mul c)
  have hγ : HasDerivAt (fun t ↦ (ξ - c * t, y, t)) (-c, (0, 1)) τ :=
    hγ₁.prodMk ((hasDerivAt_const τ y).prodMk (hasDerivAt_id τ))
  have hcomp : HasDerivAt (fun t ↦ U (ξ - c * t) y t) (fderiv ℝ Uhat q₀ (-c, (0, 1))) τ := by
    simpa only [Function.comp_def, Uhat] using hUdiff.hasFDerivAt.comp_hasDerivAt τ hγ
  have hx : HasDerivAt (fun t ↦ U t y τ) (fderiv ℝ Uhat q₀ (1, (0, 0))) (ξ - c * τ) := by
    simpa only [Function.comp_def, Uhat, id_eq] using
      hUdiff.hasFDerivAt.comp_hasDerivAt (ξ - c * τ)
        ((hasDerivAt_id (ξ - c * τ)).prodMk
          ((hasDerivAt_const _ y).prodMk (hasDerivAt_const _ τ)))
  have ht : HasDerivAt (fun t ↦ U (ξ - c * τ) y t) (fderiv ℝ Uhat q₀ (0, (0, 1))) τ := by
    simpa only [Function.comp_def, Uhat, id_eq] using
      hUdiff.hasFDerivAt.comp_hasDerivAt τ
        ((hasDerivAt_const τ (ξ - c * τ)).prodMk
          ((hasDerivAt_const τ y).prodMk (hasDerivAt_id τ)))
  have hdecomp : ((-c, (0, 1)) : ℝ × ℝ × ℝ) = (-c) • (1, (0, 0)) + (0, (0, 1)) := by
    ext <;> simp
  have hfval : fderiv ℝ Uhat q₀ (-c, (0, 1)) =
      deriv (fun t ↦ U (ξ - c * τ) y t) τ -
        c * PaperLib.PDE.planarPartialX (fun p : ℝ × ℝ ↦ U p.1 p.2 τ) (ξ - c * τ) y := by
    rw [hdecomp, map_add, map_smul, smul_eq_mul, ← hx.deriv, ← ht.deriv,
      PaperLib.PDE.planarPartialX_def]
    dsimp only
    ring
  rwa [hfval] at hcomp

private lemma contDiff_spatial_of_spaceTime {U : ℝ → ℝ → ℝ → ℝ}
    (hU : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ U q.1 q.2.1 q.2.2)) (τ : ℝ) :
    ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ U p.1 p.2 τ) :=
  hU.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))

private lemma contDiff_comoving_of_spaceTime {U : ℝ → ℝ → ℝ → ℝ}
    (hU : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ U q.1 q.2.1 q.2.2)) (c : ℝ) :
    ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ U (q.1 - c * q.2.2) q.2.1 q.2.2) :=
  hU.comp ((contDiff_fst.sub (contDiff_const.mul contDiff_snd.snd)).prodMk
    (contDiff_snd.fst.prodMk contDiff_snd.snd))

private lemma differentiable_time_of_spaceTime {U : ℝ → ℝ → ℝ → ℝ}
    (hU : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ U q.1 q.2.1 q.2.2)) (x y : ℝ) :
    Differentiable ℝ (fun τ ↦ U x y τ) :=
  (hU.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).differentiable (by decide)

/-- Equivalence between the physical-frame PDE `SatisfiesGGPDE` and the comoving-frame PDE
`SatisfiesComovingGGPDE` under `(ξ, y, τ) ↦ (ξ - c τ, y, τ)` for `C²` space-time fields. -/
theorem satisfiesGGPDE_iff_comoving {a κ δ₁ δ₂ δ₃ ρ ε c : ℝ} {U V W : ℝ → ℝ → ℝ → ℝ}
    (hU : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ U q.1 q.2.1 q.2.2))
    (hV : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ V q.1 q.2.1 q.2.2))
    (hW : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ W q.1 q.2.1 q.2.2)) :
    SatisfiesGGPDE a κ δ₁ δ₂ δ₃ ρ ε U V W ↔
      SatisfiesComovingGGPDE a κ δ₁ δ₂ δ₃ ρ ε c
        (fun ξ y τ ↦ U (ξ - c * τ) y τ)
        (fun ξ y τ ↦ V (ξ - c * τ) y τ)
        (fun ξ y τ ↦ W (ξ - c * τ) y τ) := by
  let Uc : ℝ → ℝ → ℝ → ℝ := fun ξ y τ ↦ U (ξ - c * τ) y τ
  let Vc : ℝ → ℝ → ℝ → ℝ := fun ξ y τ ↦ V (ξ - c * τ) y τ
  let Wc : ℝ → ℝ → ℝ → ℝ := fun ξ y τ ↦ W (ξ - c * τ) y τ
  have hUc : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ Uc q.1 q.2.1 q.2.2) :=
    contDiff_comoving_of_spaceTime hU c
  have hVc : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ Vc q.1 q.2.1 q.2.2) :=
    contDiff_comoving_of_spaceTime hV c
  have hWc : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ Wc q.1 q.2.1 q.2.2) :=
    contDiff_comoving_of_spaceTime hW c
  have hX_U (ξ y τ : ℝ) := planarPartialX_shift (fun p ↦ U p.1 p.2 τ) (c * τ) ξ y
  have hX_V (ξ y τ : ℝ) := planarPartialX_shift (fun p ↦ V p.1 p.2 τ) (c * τ) ξ y
  have hX_W (ξ y τ : ℝ) := planarPartialX_shift (fun p ↦ W p.1 p.2 τ) (c * τ) ξ y
  have hDivX (ξ y τ : ℝ) :
      PaperLib.PDE.planarPartialX
        (fun p : ℝ × ℝ ↦ (1 + κ - Uc p.1 p.2 τ) *
          PaperLib.PDE.planarPartialX (fun q : ℝ × ℝ ↦ Vc q.1 q.2 τ) p.1 p.2) ξ y =
      PaperLib.PDE.planarPartialX
        (fun p : ℝ × ℝ ↦ (1 + κ - U p.1 p.2 τ) *
          PaperLib.PDE.planarPartialX (fun q : ℝ × ℝ ↦ V q.1 q.2 τ) p.1 p.2) (ξ - c * τ) y := by
    have hfun :
        (fun p : ℝ × ℝ ↦ (1 + κ - Uc p.1 p.2 τ) *
          PaperLib.PDE.planarPartialX (fun q : ℝ × ℝ ↦ Vc q.1 q.2 τ) p.1 p.2) =
        fun p : ℝ × ℝ ↦ (1 + κ - U (p.1 - c * τ) p.2 τ) *
          PaperLib.PDE.planarPartialX (fun q : ℝ × ℝ ↦ V q.1 q.2 τ) (p.1 - c * τ) p.2 := by
      ext p; rw [hX_V p.1 p.2 τ]
    rw [hfun]
    exact planarPartialX_shift
      (fun p ↦ (1 + κ - U p.1 p.2 τ) *
        PaperLib.PDE.planarPartialX (fun q : ℝ × ℝ ↦ V q.1 q.2 τ) p.1 p.2) (c * τ) ξ y
  have hDivY (ξ y τ : ℝ) :
      PaperLib.PDE.planarPartialY
        (fun p : ℝ × ℝ ↦ (1 + κ - Uc p.1 p.2 τ) *
          PaperLib.PDE.planarPartialY (fun q : ℝ × ℝ ↦ Vc q.1 q.2 τ) p.1 p.2) ξ y =
      PaperLib.PDE.planarPartialY
        (fun p : ℝ × ℝ ↦ (1 + κ - U p.1 p.2 τ) *
          PaperLib.PDE.planarPartialY (fun q : ℝ × ℝ ↦ V q.1 q.2 τ) p.1 p.2) (ξ - c * τ) y := by
    have hfun :
        (fun p : ℝ × ℝ ↦ (1 + κ - Uc p.1 p.2 τ) *
          PaperLib.PDE.planarPartialY (fun q : ℝ × ℝ ↦ Vc q.1 q.2 τ) p.1 p.2) =
        fun p : ℝ × ℝ ↦ (1 + κ - U (p.1 - c * τ) p.2 τ) *
          PaperLib.PDE.planarPartialY (fun q : ℝ × ℝ ↦ V q.1 q.2 τ) (p.1 - c * τ) p.2 := by
      ext p; rw [planarPartialY_shift (fun q ↦ V q.1 q.2 τ) (c * τ) p.1 p.2]
    rw [hfun]
    exact planarPartialY_shift
      (fun p ↦ (1 + κ - U p.1 p.2 τ) *
        PaperLib.PDE.planarPartialY (fun q : ℝ × ℝ ↦ V q.1 q.2 τ) p.1 p.2) (c * τ) ξ y
  have hLapW (ξ y τ : ℝ) := planarLaplacian_shift (fun p ↦ W p.1 p.2 τ) (c * τ) ξ y
  have hdt_U (ξ y τ : ℝ) := (hasDerivAt_comoving_time hU c ξ y τ).deriv
  have hdt_V (ξ y τ : ℝ) := (hasDerivAt_comoving_time hV c ξ y τ).deriv
  have hdt_W (ξ y τ : ℝ) := (hasDerivAt_comoving_time hW c ξ y τ).deriv
  rw [satisfiesGGPDE_def, satisfiesComovingGGPDE_def]
  constructor
  · rintro ⟨_, _, hpde⟩
    refine ⟨fun τ ↦ ⟨contDiff_spatial_of_spaceTime (U := Uc) hUc τ,
        contDiff_spatial_of_spaceTime (U := Vc) hVc τ,
        contDiff_spatial_of_spaceTime (U := Wc) hWc τ⟩,
      fun ξ y ↦ ⟨differentiable_time_of_spaceTime (U := Uc) hUc ξ y,
        differentiable_time_of_spaceTime (U := Vc) hVc ξ y,
        differentiable_time_of_spaceTime (U := Wc) hWc ξ y⟩,
      fun ξ y τ ↦ ?_⟩
    obtain ⟨h1, h2, h3⟩ := hpde (ξ - c * τ) y τ
    refine ⟨?_, ?_, ?_⟩
    · rw [hdt_U, hX_U, h1]
    · rw [hdt_V, hX_V, hDivX, hDivY, h2]
    · rw [hdt_W, hX_W, hLapW, h3]
  · rintro ⟨_, _, hpdec⟩
    refine ⟨fun τ ↦ ⟨contDiff_spatial_of_spaceTime hU τ,
        contDiff_spatial_of_spaceTime hV τ, contDiff_spatial_of_spaceTime hW τ⟩,
      fun x y ↦ ⟨differentiable_time_of_spaceTime hU x y,
        differentiable_time_of_spaceTime hV x y, differentiable_time_of_spaceTime hW x y⟩,
      fun x y τ ↦ ?_⟩
    obtain ⟨hc1, hc2, hc3⟩ := hpdec (x + c * τ) y τ
    have hx : x + c * τ - c * τ = x := by ring
    rw [hdt_U, hX_U, hx] at hc1
    rw [hdt_V, hX_V, hDivX, hDivY, hx] at hc2
    rw [hdt_W, hX_W, hLapW, hx] at hc3
    exact ⟨by linarith, by linarith, by linarith⟩

end ComovingPDE

/-! ### 2. Linearized Operator `L`, Adjoint `L^A`, and Transverse Multiplier -/

section LinearAndAdjointOperators

/-- Linearized differential operator `\mathbb{L}(\xi)` from `\eqref{eq:GGseval_mat}` around a
traveling front `(u_h, v_h, w_h)` with speed `c_h`. -/
noncomputable def linearOpL (a κ δ₁ δ₂ δ₃ ρ ε c_h : ℝ) (u_h v_h w_h u v w : ℝ → ℝ)
    (ξ : ℝ) : ℝ × ℝ × ℝ :=
  (-c_h * deriv u ξ + reactionFu δ₁ (u_h ξ) (w_h ξ) * u ξ + reactionFw δ₁ (u_h ξ) * w ξ,
   -deriv (deriv v_h) ξ * u ξ - deriv v_h ξ * deriv u ξ +
     (1 + κ - u_h ξ) * deriv (deriv v) ξ - c_h * deriv v ξ +
     reactionGv a δ₂ ρ (v_h ξ) (w_h ξ) * v ξ - deriv u_h ξ * deriv v ξ +
     reactionGw δ₂ (v_h ξ) * w ξ,
   δ₃ * v ξ + (1 / ε ^ 2) * deriv (deriv w) ξ - c_h * deriv w ξ - δ₃ * w ξ)

theorem linearOpL_def (a κ δ₁ δ₂ δ₃ ρ ε c_h : ℝ) (u_h v_h w_h u v w : ℝ → ℝ) :
    linearOpL a κ δ₁ δ₂ δ₃ ρ ε c_h u_h v_h w_h u v w = fun ξ ↦
      (-c_h * deriv u ξ + reactionFu δ₁ (u_h ξ) (w_h ξ) * u ξ + reactionFw δ₁ (u_h ξ) * w ξ,
       -deriv (deriv v_h) ξ * u ξ - deriv v_h ξ * deriv u ξ +
         (1 + κ - u_h ξ) * deriv (deriv v) ξ - c_h * deriv v ξ +
         reactionGv a δ₂ ρ (v_h ξ) (w_h ξ) * v ξ - deriv u_h ξ * deriv v ξ +
         reactionGw δ₂ (v_h ξ) * w ξ,
       δ₃ * v ξ + (1 / ε ^ 2) * deriv (deriv w) ξ - c_h * deriv w ξ - δ₃ * w ξ) := rfl

@[simp, grind =]
theorem linearOpL_apply (a κ δ₁ δ₂ δ₃ ρ ε c_h : ℝ) (u_h v_h w_h u v w : ℝ → ℝ) (ξ : ℝ) :
    linearOpL a κ δ₁ δ₂ δ₃ ρ ε c_h u_h v_h w_h u v w ξ =
      (-c_h * deriv u ξ + reactionFu δ₁ (u_h ξ) (w_h ξ) * u ξ + reactionFw δ₁ (u_h ξ) * w ξ,
       -deriv (deriv v_h) ξ * u ξ - deriv v_h ξ * deriv u ξ +
         (1 + κ - u_h ξ) * deriv (deriv v) ξ - c_h * deriv v ξ +
         reactionGv a δ₂ ρ (v_h ξ) (w_h ξ) * v ξ - deriv u_h ξ * deriv v ξ +
         reactionGw δ₂ (v_h ξ) * w ξ,
       δ₃ * v ξ + (1 / ε ^ 2) * deriv (deriv w) ξ - c_h * deriv w ξ - δ₃ * w ξ) := rfl

/-- Formal `L^2`-adjoint operator `\mathbb{L}^A(\xi)` from `\eqref{eq:adjointequation}`. -/
noncomputable def adjointOpLA (a κ δ₁ δ₂ δ₃ ρ ε c_h : ℝ) (u_h v_h w_h u v w : ℝ → ℝ)
    (ξ : ℝ) : ℝ × ℝ × ℝ :=
  (c_h * deriv u ξ + reactionFu δ₁ (u_h ξ) (w_h ξ) * u ξ + deriv v_h ξ * deriv v ξ,
   (1 + κ - u_h ξ) * deriv (deriv v) ξ + c_h * deriv v ξ +
     reactionGv a δ₂ ρ (v_h ξ) (w_h ξ) * v ξ - deriv u_h ξ * deriv v ξ + δ₃ * w ξ,
   reactionFw δ₁ (u_h ξ) * u ξ + reactionGw δ₂ (v_h ξ) * v ξ +
     (1 / ε ^ 2) * deriv (deriv w) ξ + c_h * deriv w ξ - δ₃ * w ξ)

theorem adjointOpLA_def (a κ δ₁ δ₂ δ₃ ρ ε c_h : ℝ) (u_h v_h w_h u v w : ℝ → ℝ) :
    adjointOpLA a κ δ₁ δ₂ δ₃ ρ ε c_h u_h v_h w_h u v w = fun ξ ↦
      (c_h * deriv u ξ + reactionFu δ₁ (u_h ξ) (w_h ξ) * u ξ + deriv v_h ξ * deriv v ξ,
       (1 + κ - u_h ξ) * deriv (deriv v) ξ + c_h * deriv v ξ +
         reactionGv a δ₂ ρ (v_h ξ) (w_h ξ) * v ξ - deriv u_h ξ * deriv v ξ + δ₃ * w ξ,
       reactionFw δ₁ (u_h ξ) * u ξ + reactionGw δ₂ (v_h ξ) * v ξ +
         (1 / ε ^ 2) * deriv (deriv w) ξ + c_h * deriv w ξ - δ₃ * w ξ) := rfl

@[simp, grind =]
theorem adjointOpLA_apply (a κ δ₁ δ₂ δ₃ ρ ε c_h : ℝ) (u_h v_h w_h u v w : ℝ → ℝ) (ξ : ℝ) :
    adjointOpLA a κ δ₁ δ₂ δ₃ ρ ε c_h u_h v_h w_h u v w ξ =
      (c_h * deriv u ξ + reactionFu δ₁ (u_h ξ) (w_h ξ) * u ξ + deriv v_h ξ * deriv v ξ,
       (1 + κ - u_h ξ) * deriv (deriv v) ξ + c_h * deriv v ξ +
         reactionGv a δ₂ ρ (v_h ξ) (w_h ξ) * v ξ - deriv u_h ξ * deriv v ξ + δ₃ * w ξ,
       reactionFw δ₁ (u_h ξ) * u ξ + reactionGw δ₂ (v_h ξ) * v ξ +
         (1 / ε ^ 2) * deriv (deriv w) ξ + c_h * deriv w ξ - δ₃ * w ξ) := rfl

/-- Transverse diffusion multiplier `(0, (1 + κ - u_h(\xi)) v(\xi), (1/\varepsilon^2) w(\xi))`
multiplying `\ell^2` in `\eqref{eq:GGseval_mat}`. -/
noncomputable def transverseMultiplier (κ ε : ℝ) (u_h v w : ℝ → ℝ) (ξ : ℝ) : ℝ × ℝ × ℝ :=
  (0, (1 + κ - u_h ξ) * v ξ, (1 / ε ^ 2) * w ξ)

theorem transverseMultiplier_def (κ ε : ℝ) (u_h v w : ℝ → ℝ) :
    transverseMultiplier κ ε u_h v w = fun ξ ↦
      (0, (1 + κ - u_h ξ) * v ξ, (1 / ε ^ 2) * w ξ) := rfl

@[simp, grind =]
theorem transverseMultiplier_apply (κ ε : ℝ) (u_h v w : ℝ → ℝ) (ξ : ℝ) :
    transverseMultiplier κ ε u_h v w ξ =
      (0, (1 + κ - u_h ξ) * v ξ, (1 / ε ^ 2) * w ξ) := rfl

theorem linearOpL_add (a κ δ₁ δ₂ δ₃ ρ ε c_h : ℝ) (u_h v_h w_h : ℝ → ℝ)
    {u₁ v₁ w₁ u₂ v₂ w₂ : ℝ → ℝ}
    (hu₁ : ContDiff ℝ 2 u₁) (hv₁ : ContDiff ℝ 2 v₁) (hw₁ : ContDiff ℝ 2 w₁)
    (hu₂ : ContDiff ℝ 2 u₂) (hv₂ : ContDiff ℝ 2 v₂) (hw₂ : ContDiff ℝ 2 w₂) (ξ : ℝ) :
    linearOpL a κ δ₁ δ₂ δ₃ ρ ε c_h u_h v_h w_h (u₁ + u₂) (v₁ + v₂) (w₁ + w₂) ξ =
      linearOpL a κ δ₁ δ₂ δ₃ ρ ε c_h u_h v_h w_h u₁ v₁ w₁ ξ +
        linearOpL a κ δ₁ δ₂ δ₃ ρ ε c_h u_h v_h w_h u₂ v₂ w₂ ξ := by
  have hdu₁ := (hu₁.differentiable (by decide)).differentiableAt (x := ξ)
  have hdu₂ := (hu₂.differentiable (by decide)).differentiableAt (x := ξ)
  have hdv₁ := (hv₁.differentiable (by decide)).differentiableAt (x := ξ)
  have hdv₂ := (hv₂.differentiable (by decide)).differentiableAt (x := ξ)
  have hdw₁ := (hw₁.differentiable (by decide)).differentiableAt (x := ξ)
  have hdw₂ := (hw₂.differentiable (by decide)).differentiableAt (x := ξ)
  have hdv₁' := hv₁.differentiable_deriv_two ξ
  have hdv₂' := hv₂.differentiable_deriv_two ξ
  have hdw₁' := hw₁.differentiable_deriv_two ξ
  have hdw₂' := hw₂.differentiable_deriv_two ξ
  have hdv_fn : deriv (v₁ + v₂) = deriv v₁ + deriv v₂ := by
    ext t
    exact deriv_add ((hv₁.differentiable (by decide)) t) ((hv₂.differentiable (by decide)) t)
  have hdw_fn : deriv (w₁ + w₂) = deriv w₁ + deriv w₂ := by
    ext t
    exact deriv_add ((hw₁.differentiable (by decide)) t) ((hw₂.differentiable (by decide)) t)
  simp only [linearOpL_apply, Prod.mk_add_mk, Pi.add_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [deriv_add hdu₁ hdu₂]; ring
  · rw [deriv_add hdu₁ hdu₂, deriv_add hdv₁ hdv₂, hdv_fn, deriv_add hdv₁' hdv₂']; ring
  · rw [deriv_add hdw₁ hdw₂, hdw_fn, deriv_add hdw₁' hdw₂']; ring

theorem linearOpL_smul (a κ δ₁ δ₂ δ₃ ρ ε c_h : ℝ) (u_h v_h w_h u v w : ℝ → ℝ) (s ξ : ℝ) :
    linearOpL a κ δ₁ δ₂ δ₃ ρ ε c_h u_h v_h w_h (s • u) (s • v) (s • w) ξ =
      s • linearOpL a κ δ₁ δ₂ δ₃ ρ ε c_h u_h v_h w_h u v w ξ := by
  have hdu : deriv (s • u) ξ = s * deriv u ξ := deriv_const_smul_field s u
  have hdv : deriv (s • v) = s • deriv v := by
    ext t; exact deriv_const_smul_field s v
  have hddv : deriv (deriv (s • v)) ξ = s * deriv (deriv v) ξ := by
    rw [hdv]; exact deriv_const_smul_field s (deriv v)
  have hdw : deriv (s • w) = s • deriv w := by
    ext t; exact deriv_const_smul_field s w
  have hddw : deriv (deriv (s • w)) ξ = s * deriv (deriv w) ξ := by
    rw [hdw]; exact deriv_const_smul_field s (deriv w)
  have hdv_pt : deriv (s • v) ξ = s * deriv v ξ := by rw [hdv]; rfl
  have hdw_pt : deriv (s • w) ξ = s * deriv w ξ := by rw [hdw]; rfl
  simp only [linearOpL_apply, Prod.smul_mk, smul_eq_mul, Pi.smul_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [hdu]; ring
  · rw [hdu, hdv_pt, hddv]; ring
  · rw [hdw_pt, hddw]; ring

end LinearAndAdjointOperators

/-! ### 3. Linearization Derivation and Translation Kernel -/

section LinearizationAndKernel

private lemma planarPartialX_cos_pert {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (s ℓ ξ y : ℝ) :
    PaperLib.PDE.planarPartialX (fun p : ℝ × ℝ ↦ f p.1 + s * g p.1 * Real.cos (ℓ * p.2)) ξ y =
      deriv f ξ + s * deriv g ξ * Real.cos (ℓ * y) := by
  rw [PaperLib.PDE.planarPartialX_def]
  have hdf := ((hf.differentiable (by decide)).differentiableAt (x := ξ)).hasDerivAt
  have hdg := ((hg.differentiable (by decide)).differentiableAt (x := ξ)).hasDerivAt
  have h := hdf.fun_add ((hdg.const_mul s).mul_const (Real.cos (ℓ * y)))
  simpa [mul_assoc] using h.deriv

private lemma planarPartialY_cos_pert {f g : ℝ → ℝ} (s ℓ ξ y : ℝ) :
    PaperLib.PDE.planarPartialY (fun p : ℝ × ℝ ↦ f p.1 + s * g p.1 * Real.cos (ℓ * p.2)) ξ y =
      -(s * ℓ * g ξ * Real.sin (ℓ * y)) := by
  rw [PaperLib.PDE.planarPartialY_def]
  have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (ℓ * t)) (-Real.sin (ℓ * y) * ℓ) y := by
    simpa [Function.comp_def, mul_one] using
      (Real.hasDerivAt_cos (ℓ * y)).comp y ((hasDerivAt_id y).const_mul ℓ)
  have h := (hasDerivAt_const y (f ξ)).fun_add (hcos.const_mul (s * g ξ))
  have h' : HasDerivAt (fun t : ℝ ↦ f ξ + s * g ξ * Real.cos (ℓ * t))
      (-(s * ℓ * g ξ * Real.sin (ℓ * y))) y := by
    simpa [mul_assoc] using h.congr_deriv (by ring)
  exact h'.deriv

private lemma planarLaplacian_cos_pert {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (s ℓ ξ y : ℝ) :
    PaperLib.PDE.planarLaplacian (fun p : ℝ × ℝ ↦ f p.1 + s * g p.1 * Real.cos (ℓ * p.2)) (ξ, y) =
      deriv (deriv f) ξ + s * deriv (deriv g) ξ * Real.cos (ℓ * y) -
        ℓ ^ 2 * (s * g ξ * Real.cos (ℓ * y)) := by
  rw [PaperLib.PDE.planarLaplacian_def, PaperLib.PDE.planarIteratedPartial_def,
    PaperLib.PDE.planarIteratedPartial_def]
  simp only [iteratedDeriv_zero]
  have hx : iteratedDeriv 2 (fun t ↦ f t + s * g t * Real.cos (ℓ * y)) ξ =
      deriv (deriv f) ξ + s * deriv (deriv g) ξ * Real.cos (ℓ * y) := by
    rw [iteratedDeriv_succ', iteratedDeriv_one]
    have hfn : deriv (fun t ↦ f t + s * g t * Real.cos (ℓ * y)) =
        fun t ↦ deriv f t + s * deriv g t * Real.cos (ℓ * y) := by
      ext t
      have hdf := ((hf.differentiable (by decide)).differentiableAt (x := t)).hasDerivAt
      have hdg := ((hg.differentiable (by decide)).differentiableAt (x := t)).hasDerivAt
      simpa [mul_assoc] using (hdf.fun_add ((hdg.const_mul s).mul_const (Real.cos (ℓ * y)))).deriv
    rw [hfn]
    have hdf' := (hf.differentiable_deriv_two ξ).hasDerivAt
    have hdg' := (hg.differentiable_deriv_two ξ).hasDerivAt
    simpa [mul_assoc] using (hdf'.fun_add ((hdg'.const_mul s).mul_const (Real.cos (ℓ * y)))).deriv
  have hy : iteratedDeriv 2 (fun t ↦ f ξ + s * g ξ * Real.cos (ℓ * t)) y =
      -(ℓ ^ 2 * (s * g ξ * Real.cos (ℓ * y))) := by
    rw [iteratedDeriv_succ', iteratedDeriv_one]
    have hfn : deriv (fun t ↦ f ξ + s * g ξ * Real.cos (ℓ * t)) =
        fun t ↦ -(s * ℓ * g ξ) * Real.sin (ℓ * t) := by
      ext t
      have hcos : HasDerivAt (fun z : ℝ ↦ Real.cos (ℓ * z)) (-Real.sin (ℓ * t) * ℓ) t := by
        simpa [Function.comp_def, mul_one] using
          (Real.hasDerivAt_cos (ℓ * t)).comp t ((hasDerivAt_id t).const_mul ℓ)
      have h := (hasDerivAt_const t (f ξ)).fun_add (hcos.const_mul (s * g ξ))
      rw [h.deriv]
      ring
    rw [hfn]
    have hsin : HasDerivAt (fun z : ℝ ↦ Real.sin (ℓ * z)) (Real.cos (ℓ * y) * ℓ) y := by
      simpa [Function.comp_def, mul_one] using
        (Real.hasDerivAt_sin (ℓ * y)).comp y ((hasDerivAt_id y).const_mul ℓ)
    have h := hsin.const_mul (-(s * ℓ * g ξ))
    rw [h.deriv]
    ring
  rw [hx, hy]; ring

private lemma planarPartialX_flux_cos_pert {κ : ℝ} {u_h v_h u v : ℝ → ℝ}
    (huh : ContDiff ℝ 2 u_h) (hvh : ContDiff ℝ 2 v_h)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (s ℓ ξ y : ℝ) :
    PaperLib.PDE.planarPartialX
        (fun p : ℝ × ℝ ↦
          (1 + κ - (u_h p.1 + s * u p.1 * Real.cos (ℓ * p.2))) *
            PaperLib.PDE.planarPartialX
              (fun q : ℝ × ℝ ↦ v_h q.1 + s * v q.1 * Real.cos (ℓ * q.2)) p.1 p.2) ξ y =
      deriv (fun t ↦ (1 + κ - u_h t) * deriv v_h t) ξ +
        s * Real.cos (ℓ * y) *
          (-deriv (deriv v_h) ξ * u ξ - deriv v_h ξ * deriv u ξ +
            (1 + κ - u_h ξ) * deriv (deriv v) ξ - deriv u_h ξ * deriv v ξ) +
        s ^ 2 * (Real.cos (ℓ * y) ^ 2 * (-deriv u ξ * deriv v ξ - u ξ * deriv (deriv v) ξ)) := by
  rw [PaperLib.PDE.planarPartialX_def]
  have hfn :
      (fun t ↦ (1 + κ - (u_h t + s * u t * Real.cos (ℓ * y))) *
        PaperLib.PDE.planarPartialX
          (fun q : ℝ × ℝ ↦ v_h q.1 + s * v q.1 * Real.cos (ℓ * q.2)) t y) =
      fun t ↦
        (1 + κ - u_h t) * deriv v_h t +
        s * Real.cos (ℓ * y) * ((1 + κ - u_h t) * deriv v t - u t * deriv v_h t) -
        s ^ 2 * Real.cos (ℓ * y) ^ 2 * (u t * deriv v t) := by
    ext t; rw [planarPartialX_cos_pert hvh hv s ℓ t y]; ring
  rw [hfn]
  have hduh := ((huh.differentiable (by decide)).differentiableAt (x := ξ)).hasDerivAt
  have hdu := ((hu.differentiable (by decide)).differentiableAt (x := ξ)).hasDerivAt
  have hdvh' := (hvh.differentiable_deriv_two ξ).hasDerivAt
  have hdv' := (hv.differentiable_deriv_two ξ).hasDerivAt
  have hA := ((hasDerivAt_const ξ (1 + κ)).fun_sub hduh).fun_mul hdvh'
  have hB := (((hasDerivAt_const ξ (1 + κ)).fun_sub hduh).fun_mul hdv').fun_sub
    (hdu.fun_mul hdvh')
  have hC := hdu.fun_mul hdv'
  have htot := (hA.fun_add (hB.const_mul (s * Real.cos (ℓ * y)))).fun_sub
    (hC.const_mul (s ^ 2 * Real.cos (ℓ * y) ^ 2))
  rw [hA.deriv]
  linear_combination htot.deriv

private lemma planarPartialY_flux_cos_pert {κ : ℝ} {u_h v_h u v : ℝ → ℝ} (s ℓ ξ y : ℝ) :
    PaperLib.PDE.planarPartialY
        (fun p : ℝ × ℝ ↦
          (1 + κ - (u_h p.1 + s * u p.1 * Real.cos (ℓ * p.2))) *
            PaperLib.PDE.planarPartialY
              (fun q : ℝ × ℝ ↦ v_h q.1 + s * v q.1 * Real.cos (ℓ * q.2)) p.1 p.2) ξ y =
      s * Real.cos (ℓ * y) * (-(ℓ ^ 2 * ((1 + κ - u_h ξ) * v ξ))) +
        s ^ 2 * (ℓ ^ 2 * u ξ * v ξ * (Real.cos (ℓ * y) ^ 2 - Real.sin (ℓ * y) ^ 2)) := by
  rw [PaperLib.PDE.planarPartialY_def]
  have hfn :
      (fun t ↦ (1 + κ - (u_h ξ + s * u ξ * Real.cos (ℓ * t))) *
        PaperLib.PDE.planarPartialY
          (fun q : ℝ × ℝ ↦ v_h q.1 + s * v q.1 * Real.cos (ℓ * q.2)) ξ t) =
      fun t ↦
        (-s * ℓ * (1 + κ - u_h ξ) * v ξ) * Real.sin (ℓ * t) +
        (s ^ 2 * ℓ * u ξ * v ξ) * (Real.cos (ℓ * t) * Real.sin (ℓ * t)) := by
    ext t; rw [planarPartialY_cos_pert (f := v_h) (g := v) s ℓ ξ t]; ring
  rw [hfn]
  have hsin : HasDerivAt (fun t ↦ Real.sin (ℓ * t)) (Real.cos (ℓ * y) * ℓ) y := by
    simpa [Function.comp_def, mul_one] using
      (Real.hasDerivAt_sin (ℓ * y)).comp y ((hasDerivAt_id y).const_mul ℓ)
  have hcos : HasDerivAt (fun t ↦ Real.cos (ℓ * t)) (-Real.sin (ℓ * y) * ℓ) y := by
    simpa [Function.comp_def, mul_one] using
      (Real.hasDerivAt_cos (ℓ * y)).comp y ((hasDerivAt_id y).const_mul ℓ)
  have htot := (hsin.const_mul (-s * ℓ * (1 + κ - u_h ξ) * v ξ)).fun_add
    ((hcos.fun_mul hsin).const_mul (s ^ 2 * ℓ * u ξ * v ξ))
  linear_combination htot.deriv

/-- Derivative at `s = 0` of the comoving-frame spatial-reaction operator evaluated along a
transverse cosine perturbation `(u_h, v_h, w_h)(\xi) + s (u, v, w)(\xi) \cos(\ell y)` equals
`\cos(\ell y) (\mathbb{L}(u, v, w)(\xi) - \ell^2 \cdot \mathrm{transverseMultiplier})`. -/
theorem hasDerivAt_comovingGGSpatialRHS_perturbation
    {a κ δ₁ δ₂ δ₃ ρ ε c_h : ℝ} {u_h v_h w_h u v w : ℝ → ℝ}
    (huh : ContDiff ℝ 2 u_h) (hvh : ContDiff ℝ 2 v_h) (hwh : ContDiff ℝ 2 w_h)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w)
    (ξ y ℓ : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ comovingGGSpatialRHS a κ δ₁ δ₂ δ₃ ρ ε c_h
        (fun p : ℝ × ℝ ↦ u_h p.1 + s * u p.1 * Real.cos (ℓ * p.2))
        (fun p : ℝ × ℝ ↦ v_h p.1 + s * v p.1 * Real.cos (ℓ * p.2))
        (fun p : ℝ × ℝ ↦ w_h p.1 + s * w p.1 * Real.cos (ℓ * p.2)) (ξ, y))
      (Real.cos (ℓ * y) •
        (linearOpL a κ δ₁ δ₂ δ₃ ρ ε c_h u_h v_h w_h u v w ξ -
          ℓ ^ 2 • transverseMultiplier κ ε u_h v w ξ)) 0 := by
  let Upert : ℝ → ℝ × ℝ → ℝ := fun s p ↦ u_h p.1 + s * u p.1 * Real.cos (ℓ * p.2)
  let Vpert : ℝ → ℝ × ℝ → ℝ := fun s p ↦ v_h p.1 + s * v p.1 * Real.cos (ℓ * p.2)
  let Wpert : ℝ → ℝ × ℝ → ℝ := fun s p ↦ w_h p.1 + s * w p.1 * Real.cos (ℓ * p.2)
  have hid := hasDerivAt_id (0 : ℝ)
  have hU_pt : HasDerivAt (fun s ↦ Upert s (ξ, y)) (u ξ * Real.cos (ℓ * y)) 0 := by
    simpa [Upert, mul_assoc] using
      (hasDerivAt_const 0 (u_h ξ)).fun_add (hid.mul_const (u ξ * Real.cos (ℓ * y)))
  have hV_pt : HasDerivAt (fun s ↦ Vpert s (ξ, y)) (v ξ * Real.cos (ℓ * y)) 0 := by
    simpa [Vpert, mul_assoc] using
      (hasDerivAt_const 0 (v_h ξ)).fun_add (hid.mul_const (v ξ * Real.cos (ℓ * y)))
  have hW_pt : HasDerivAt (fun s ↦ Wpert s (ξ, y)) (w ξ * Real.cos (ℓ * y)) 0 := by
    simpa [Wpert, mul_assoc] using
      (hasDerivAt_const 0 (w_h ξ)).fun_add (hid.mul_const (w ξ * Real.cos (ℓ * y)))
  have h1 : HasDerivAt
      (fun s ↦ (comovingGGSpatialRHS a κ δ₁ δ₂ δ₃ ρ ε c_h (Upert s) (Vpert s) (Wpert s) (ξ, y)).1)
      (Real.cos (ℓ * y) *
        (-c_h * deriv u ξ + reactionFu δ₁ (u_h ξ) (w_h ξ) * u ξ + reactionFw δ₁ (u_h ξ) * w ξ))
      0 := by
    have hfun : (fun s ↦
        (comovingGGSpatialRHS a κ δ₁ δ₂ δ₃ ρ ε c_h (Upert s) (Vpert s) (Wpert s) (ξ, y)).1) =
        fun s ↦ reactionF δ₁ (Upert s (ξ, y)) (Wpert s (ξ, y)) -
          c_h * (deriv u_h ξ + s * deriv u ξ * Real.cos (ℓ * y)) := by
      ext s; simp only [comovingGGSpatialRHS_apply]; rw [planarPartialX_cos_pert huh hu s ℓ ξ y]
    rw [hfun]
    have hF : HasDerivAt (fun s ↦ reactionF δ₁ (Upert s (ξ, y)) (Wpert s (ξ, y)))
        (reactionFu δ₁ (u_h ξ) (w_h ξ) * (u ξ * Real.cos (ℓ * y)) +
          reactionFw δ₁ (u_h ξ) * (w ξ * Real.cos (ℓ * y))) 0 := by
      have hF1 := hU_pt.fun_mul ((hasDerivAt_const 0 (1 : ℝ)).fun_sub hU_pt)
      have hF2 := (hU_pt.const_mul δ₁).fun_mul hW_pt
      simp only [reactionF_apply, reactionFu_apply, reactionFw_apply]
      refine (hF1.fun_sub hF2).congr_deriv ?_
      simp only [Upert, Wpert, zero_mul, add_zero]
      ring
    have hlin : HasDerivAt (fun s ↦ c_h * (deriv u_h ξ + s * deriv u ξ * Real.cos (ℓ * y)))
        (c_h * (deriv u ξ * Real.cos (ℓ * y))) 0 := by
      simpa [mul_assoc] using ((hasDerivAt_const 0 (deriv u_h ξ)).fun_add
        (hid.mul_const (deriv u ξ * Real.cos (ℓ * y)))).const_mul c_h
    exact (hF.fun_sub hlin).congr_deriv (by ring)
  have h2 : HasDerivAt
      (fun s ↦
        (comovingGGSpatialRHS a κ δ₁ δ₂ δ₃ ρ ε c_h (Upert s) (Vpert s) (Wpert s) (ξ, y)).2.1)
      (Real.cos (ℓ * y) *
        (-deriv (deriv v_h) ξ * u ξ - deriv v_h ξ * deriv u ξ +
          (1 + κ - u_h ξ) * deriv (deriv v) ξ - c_h * deriv v ξ +
          reactionGv a δ₂ ρ (v_h ξ) (w_h ξ) * v ξ - deriv u_h ξ * deriv v ξ +
          reactionGw δ₂ (v_h ξ) * w ξ - ℓ ^ 2 * ((1 + κ - u_h ξ) * v ξ))) 0 := by
    have hfun : (fun s ↦
        (comovingGGSpatialRHS a κ δ₁ δ₂ δ₃ ρ ε c_h (Upert s) (Vpert s) (Wpert s) (ξ, y)).2.1) =
        fun s ↦
          reactionG a δ₂ ρ (Vpert s (ξ, y)) (Wpert s (ξ, y)) +
          ((deriv (fun t ↦ (1 + κ - u_h t) * deriv v_h t) ξ +
            s * Real.cos (ℓ * y) *
              (-deriv (deriv v_h) ξ * u ξ - deriv v_h ξ * deriv u ξ +
                (1 + κ - u_h ξ) * deriv (deriv v) ξ - deriv u_h ξ * deriv v ξ) +
            s ^ 2 * (Real.cos (ℓ * y) ^ 2 * (-deriv u ξ * deriv v ξ - u ξ * deriv (deriv v) ξ))) +
           (s * Real.cos (ℓ * y) * (-(ℓ ^ 2 * ((1 + κ - u_h ξ) * v ξ))) +
            s ^ 2 * (ℓ ^ 2 * u ξ * v ξ * (Real.cos (ℓ * y) ^ 2 - Real.sin (ℓ * y) ^ 2)))) -
          c_h * (deriv v_h ξ + s * deriv v ξ * Real.cos (ℓ * y)) := by
      ext s
      simp only [comovingGGSpatialRHS_apply]
      rw [planarPartialX_flux_cos_pert huh hvh hu hv s ℓ ξ y,
        planarPartialY_flux_cos_pert (u_h := u_h) (v_h := v_h) (u := u) (v := v) s ℓ ξ y,
        planarPartialX_cos_pert hvh hv s ℓ ξ y]
    rw [hfun]
    have hG : HasDerivAt (fun s ↦ reactionG a δ₂ ρ (Vpert s (ξ, y)) (Wpert s (ξ, y)))
        (reactionGv a δ₂ ρ (v_h ξ) (w_h ξ) * (v ξ * Real.cos (ℓ * y)) +
          reactionGw δ₂ (v_h ξ) * (w ξ * Real.cos (ℓ * y))) 0 := by
      have hG1 := ((hV_pt.const_mul ρ).fun_mul
        ((hasDerivAt_const 0 (1 : ℝ)).fun_sub hV_pt)).fun_mul (hV_pt.sub_const a)
      have hG2 := (hV_pt.const_mul δ₂).fun_mul hW_pt
      simp only [reactionG_apply, reactionGv_apply, reactionGw_apply]
      refine (hG1.fun_sub hG2).congr_deriv ?_
      simp only [Vpert, Wpert, zero_mul, add_zero]
      ring
    have hsq0 : HasDerivAt (fun s : ℝ ↦ s ^ 2) 0 0 := by simpa using hasDerivAt_pow 2 (0 : ℝ)
    have hDx : HasDerivAt
        (fun s ↦ deriv (fun t ↦ (1 + κ - u_h t) * deriv v_h t) ξ +
          s * Real.cos (ℓ * y) *
            (-deriv (deriv v_h) ξ * u ξ - deriv v_h ξ * deriv u ξ +
              (1 + κ - u_h ξ) * deriv (deriv v) ξ - deriv u_h ξ * deriv v ξ) +
          s ^ 2 * (Real.cos (ℓ * y) ^ 2 * (-deriv u ξ * deriv v ξ - u ξ * deriv (deriv v) ξ)))
        (Real.cos (ℓ * y) *
          (-deriv (deriv v_h) ξ * u ξ - deriv v_h ξ * deriv u ξ +
            (1 + κ - u_h ξ) * deriv (deriv v) ξ - deriv u_h ξ * deriv v ξ)) 0 := by
      have hA := (hasDerivAt_const 0 (deriv (fun t ↦ (1 + κ - u_h t) * deriv v_h t) ξ)).fun_add
        ((hid.mul_const (Real.cos (ℓ * y))).mul_const
          (-deriv (deriv v_h) ξ * u ξ - deriv v_h ξ * deriv u ξ +
            (1 + κ - u_h ξ) * deriv (deriv v) ξ - deriv u_h ξ * deriv v ξ))
      have hB := hsq0.mul_const
        (Real.cos (ℓ * y) ^ 2 * (-deriv u ξ * deriv v ξ - u ξ * deriv (deriv v) ξ))
      simpa [mul_assoc] using hA.fun_add hB
    have hDy : HasDerivAt
        (fun s ↦ s * Real.cos (ℓ * y) * (-(ℓ ^ 2 * ((1 + κ - u_h ξ) * v ξ))) +
          s ^ 2 * (ℓ ^ 2 * u ξ * v ξ * (Real.cos (ℓ * y) ^ 2 - Real.sin (ℓ * y) ^ 2)))
        (Real.cos (ℓ * y) * (-(ℓ ^ 2 * ((1 + κ - u_h ξ) * v ξ)))) 0 := by
      have hA := (hid.mul_const (Real.cos (ℓ * y))).mul_const (-(ℓ ^ 2 * ((1 + κ - u_h ξ) * v ξ)))
      have hB := hsq0.mul_const (ℓ ^ 2 * u ξ * v ξ * (Real.cos (ℓ * y) ^ 2 - Real.sin (ℓ * y) ^ 2))
      simpa [mul_assoc] using hA.fun_add hB
    have hcv : HasDerivAt (fun s ↦ c_h * (deriv v_h ξ + s * deriv v ξ * Real.cos (ℓ * y)))
        (c_h * (deriv v ξ * Real.cos (ℓ * y))) 0 := by
      simpa [mul_assoc] using ((hasDerivAt_const 0 (deriv v_h ξ)).fun_add
        (hid.mul_const (deriv v ξ * Real.cos (ℓ * y)))).const_mul c_h
    exact ((hG.fun_add (hDx.fun_add hDy)).fun_sub hcv).congr_deriv (by ring)
  have h3 : HasDerivAt
      (fun s ↦
        (comovingGGSpatialRHS a κ δ₁ δ₂ δ₃ ρ ε c_h (Upert s) (Vpert s) (Wpert s) (ξ, y)).2.2)
      (Real.cos (ℓ * y) *
        (δ₃ * v ξ + (1 / ε ^ 2) * deriv (deriv w) ξ - c_h * deriv w ξ - δ₃ * w ξ -
          ℓ ^ 2 * ((1 / ε ^ 2) * w ξ))) 0 := by
    have hfun : (fun s ↦
        (comovingGGSpatialRHS a κ δ₁ δ₂ δ₃ ρ ε c_h (Upert s) (Vpert s) (Wpert s) (ξ, y)).2.2) =
        fun s ↦
          δ₃ * (Vpert s (ξ, y) - Wpert s (ξ, y)) +
          (1 / ε ^ 2) * (deriv (deriv w_h) ξ + s * deriv (deriv w) ξ * Real.cos (ℓ * y) -
            ℓ ^ 2 * (s * w ξ * Real.cos (ℓ * y))) -
          c_h * (deriv w_h ξ + s * deriv w ξ * Real.cos (ℓ * y)) := by
      ext s; simp only [comovingGGSpatialRHS_apply, reactionH_apply]
      rw [planarLaplacian_cos_pert hwh hw s ℓ ξ y, planarPartialX_cos_pert hwh hw s ℓ ξ y]
    rw [hfun]
    have hH := (hV_pt.fun_sub hW_pt).const_mul δ₃
    have hLap : HasDerivAt
        (fun s ↦ (1 / ε ^ 2) * (deriv (deriv w_h) ξ + s * deriv (deriv w) ξ * Real.cos (ℓ * y) -
          ℓ ^ 2 * (s * w ξ * Real.cos (ℓ * y))))
        ((1 / ε ^ 2) * (deriv (deriv w) ξ * Real.cos (ℓ * y) -
          ℓ ^ 2 * (w ξ * Real.cos (ℓ * y)))) 0 := by
      have hA := (hasDerivAt_const 0 (deriv (deriv w_h) ξ)).fun_add
        (hid.mul_const (deriv (deriv w) ξ * Real.cos (ℓ * y)))
      have hB := (hid.mul_const (w ξ * Real.cos (ℓ * y))).const_mul (ℓ ^ 2)
      simpa only [zero_add, one_mul, mul_assoc, id_eq] using
        (hA.fun_sub hB).const_mul (1 / ε ^ 2)
    have hcw : HasDerivAt (fun s ↦ c_h * (deriv w_h ξ + s * deriv w ξ * Real.cos (ℓ * y)))
        (c_h * (deriv w ξ * Real.cos (ℓ * y))) 0 := by
      simpa [mul_assoc] using ((hasDerivAt_const 0 (deriv w_h ξ)).fun_add
        (hid.mul_const (deriv w ξ * Real.cos (ℓ * y)))).const_mul c_h
    exact ((hH.fun_add hLap).fun_sub hcw).congr_deriv (by ring)
  simpa [linearOpL_apply, transverseMultiplier_apply, smul_eq_mul, mul_sub] using
    h1.prodMk (h2.prodMk h3)

/-- Pointwise derivative form of `hasDerivAt_comovingGGSpatialRHS_perturbation`, establishing
`\eqref{eq:GGseval}`--`\eqref{eq:GGseval_mat}`. -/
theorem linearization_comovingGGPDE
    {a κ δ₁ δ₂ δ₃ ρ ε c_h : ℝ} {u_h v_h w_h u v w : ℝ → ℝ}
    (huh : ContDiff ℝ 2 u_h) (hvh : ContDiff ℝ 2 v_h) (hwh : ContDiff ℝ 2 w_h)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w)
    (ξ y ℓ : ℝ) :
    deriv
      (fun s : ℝ ↦ comovingGGSpatialRHS a κ δ₁ δ₂ δ₃ ρ ε c_h
        (fun p : ℝ × ℝ ↦ u_h p.1 + s * u p.1 * Real.cos (ℓ * p.2))
        (fun p : ℝ × ℝ ↦ v_h p.1 + s * v p.1 * Real.cos (ℓ * p.2))
        (fun p : ℝ × ℝ ↦ w_h p.1 + s * w p.1 * Real.cos (ℓ * p.2)) (ξ, y)) 0 =
      Real.cos (ℓ * y) •
        (linearOpL a κ δ₁ δ₂ δ₃ ρ ε c_h u_h v_h w_h u v w ξ -
          ℓ ^ 2 • transverseMultiplier κ ε u_h v w ξ) :=
  (hasDerivAt_comovingGGSpatialRHS_perturbation huh hvh hwh hu hv hw ξ y ℓ).deriv

/-- Translation invariance of the `\nu = 0` traveling wave ODE: the derivative
`(u_h', v_h', w_h')` lies in the kernel of `\mathbb{L}` for all `\xi : ℝ`. -/
theorem linearOpL_deriv_eq_zero {a κ δ₁ δ₂ δ₃ ρ ε c_h : ℝ} {u_h v_h w_h : ℝ → ℝ}
    (huh : ContDiff ℝ 3 u_h) (hvh : ContDiff ℝ 3 v_h) (hwh : ContDiff ℝ 3 w_h)
    (h1 : ∀ s : ℝ, c_h * deriv u_h s = reactionF δ₁ (u_h s) (w_h s))
    (h2 : ∀ s : ℝ, c_h * deriv v_h s =
      reactionG a δ₂ ρ (v_h s) (w_h s) + deriv (fun t ↦ (1 + κ - u_h t) * deriv v_h t) s)
    (h3 : ∀ s : ℝ, c_h * deriv w_h s =
      reactionH δ₃ (v_h s) (w_h s) + (1 / ε ^ 2) * deriv (deriv w_h) s)
    (ξ : ℝ) :
    linearOpL a κ δ₁ δ₂ δ₃ ρ ε c_h u_h v_h w_h (deriv u_h) (deriv v_h) (deriv w_h) ξ =
      (0, 0, 0) := by
  have huh1 : Differentiable ℝ u_h := huh.differentiable (by decide)
  have hvh1 : Differentiable ℝ v_h := hvh.differentiable (by decide)
  have hwh1 : Differentiable ℝ w_h := hwh.differentiable (by decide)
  have huh2 : ContDiff ℝ 2 (deriv u_h) := huh.deriv' (n := 2)
  have hvh2 : ContDiff ℝ 2 (deriv v_h) := hvh.deriv' (n := 2)
  have hwh2 : ContDiff ℝ 2 (deriv w_h) := hwh.deriv' (n := 2)
  have hduh := (huh1 ξ).hasDerivAt
  have hdvh := (hvh1 ξ).hasDerivAt
  have hdwh := (hwh1 ξ).hasDerivAt
  have hdduh := ((huh2.differentiable (by decide)) ξ).hasDerivAt
  have hddvh := ((hvh2.differentiable (by decide)) ξ).hasDerivAt
  have hddwh := ((hwh2.differentiable (by decide)) ξ).hasDerivAt
  have hdddvh := (hvh2.differentiable_deriv_two ξ).hasDerivAt
  have hdddwh := (hwh2.differentiable_deriv_two ξ).hasDerivAt
  have hL1 : HasDerivAt (fun s ↦ c_h * deriv u_h s) (c_h * deriv (deriv u_h) ξ) ξ :=
    hdduh.const_mul c_h
  have hR1 : HasDerivAt (fun s ↦ reactionF δ₁ (u_h s) (w_h s))
      (reactionFu δ₁ (u_h ξ) (w_h ξ) * deriv u_h ξ + reactionFw δ₁ (u_h ξ) * deriv w_h ξ) ξ := by
    have hF1 := hduh.fun_mul ((hasDerivAt_const ξ (1 : ℝ)).fun_sub hduh)
    have hF2 := (hduh.const_mul δ₁).fun_mul hdwh
    simp only [reactionF_apply, reactionFu_apply, reactionFw_apply]
    refine (hF1.fun_sub hF2).congr_deriv ?_
    ring
  rw [show (fun s ↦ c_h * deriv u_h s) = fun s ↦ reactionF δ₁ (u_h s) (w_h s) from funext h1]
    at hL1
  have hc1 : -c_h * deriv (deriv u_h) ξ + reactionFu δ₁ (u_h ξ) (w_h ξ) * deriv u_h ξ +
      reactionFw δ₁ (u_h ξ) * deriv w_h ξ = 0 := by
    have := hL1.unique hR1; linarith
  have hL2 : HasDerivAt (fun s ↦ c_h * deriv v_h s) (c_h * deriv (deriv v_h) ξ) ξ :=
    hddvh.const_mul c_h
  have hflux_fn : (fun s ↦ deriv (fun t ↦ (1 + κ - u_h t) * deriv v_h t) s) =
      fun s ↦ -deriv u_h s * deriv v_h s + (1 + κ - u_h s) * deriv (deriv v_h) s := by
    ext s
    have h1s := ((hasDerivAt_const s (1 + κ)).fun_sub (huh1 s).hasDerivAt).fun_mul
      ((hvh2.differentiable (by decide)) s).hasDerivAt
    simpa using h1s.deriv
  have hG : HasDerivAt (fun s ↦ reactionG a δ₂ ρ (v_h s) (w_h s))
      (reactionGv a δ₂ ρ (v_h ξ) (w_h ξ) * deriv v_h ξ +
        reactionGw δ₂ (v_h ξ) * deriv w_h ξ) ξ := by
    have hG1 := ((hdvh.const_mul ρ).fun_mul
      ((hasDerivAt_const ξ (1 : ℝ)).fun_sub hdvh)).fun_mul (hdvh.sub_const a)
    have hG2 := (hdvh.const_mul δ₂).fun_mul hdwh
    simp only [reactionG_apply, reactionGv_apply, reactionGw_apply]
    refine (hG1.fun_sub hG2).congr_deriv ?_
    ring
  have hflux : HasDerivAt (fun s ↦ deriv (fun t ↦ (1 + κ - u_h t) * deriv v_h t) s)
      ((-deriv (deriv u_h) ξ * deriv v_h ξ - deriv u_h ξ * deriv (deriv v_h) ξ) +
        (-deriv u_h ξ * deriv (deriv v_h) ξ +
          (1 + κ - u_h ξ) * deriv (deriv (deriv v_h)) ξ)) ξ := by
    rw [hflux_fn]
    have hA := hdduh.neg.fun_mul hddvh
    have hB := ((hasDerivAt_const ξ (1 + κ)).fun_sub hduh).fun_mul hdddvh
    refine (hA.fun_add hB).congr_deriv ?_
    simp only [Pi.neg_apply]
    ring
  rw [show (fun s ↦ c_h * deriv v_h s) = fun s ↦ reactionG a δ₂ ρ (v_h s) (w_h s) +
      deriv (fun t ↦ (1 + κ - u_h t) * deriv v_h t) s from funext h2] at hL2
  have hc2 : -deriv (deriv v_h) ξ * deriv u_h ξ - deriv v_h ξ * deriv (deriv u_h) ξ +
      (1 + κ - u_h ξ) * deriv (deriv (deriv v_h)) ξ - c_h * deriv (deriv v_h) ξ +
      reactionGv a δ₂ ρ (v_h ξ) (w_h ξ) * deriv v_h ξ - deriv u_h ξ * deriv (deriv v_h) ξ +
      reactionGw δ₂ (v_h ξ) * deriv w_h ξ = 0 := by
    have := hL2.unique (hG.fun_add hflux); linarith
  have hL3 : HasDerivAt (fun s ↦ c_h * deriv w_h s) (c_h * deriv (deriv w_h) ξ) ξ :=
    hddwh.const_mul c_h
  have hR3 : HasDerivAt
      (fun s ↦ reactionH δ₃ (v_h s) (w_h s) + (1 / ε ^ 2) * deriv (deriv w_h) s)
      (δ₃ * deriv v_h ξ - δ₃ * deriv w_h ξ + (1 / ε ^ 2) * deriv (deriv (deriv w_h)) ξ) ξ := by
    have hH : HasDerivAt (fun s ↦ reactionH δ₃ (v_h s) (w_h s))
        (δ₃ * deriv v_h ξ - δ₃ * deriv w_h ξ) ξ := by
      simpa only [reactionH_apply, mul_sub] using (hdvh.fun_sub hdwh).const_mul δ₃
    exact hH.fun_add (hdddwh.const_mul (1 / ε ^ 2))
  rw [show (fun s ↦ c_h * deriv w_h s) = fun s ↦ reactionH δ₃ (v_h s) (w_h s) +
      (1 / ε ^ 2) * deriv (deriv w_h) s from funext h3] at hL3
  have hc3 : δ₃ * deriv v_h ξ + (1 / ε ^ 2) * deriv (deriv (deriv w_h)) ξ -
      c_h * deriv (deriv w_h) ξ - δ₃ * deriv w_h ξ = 0 := by
    have := hL3.unique hR3; linarith
  simp only [linearOpL_apply]
  exact Prod.ext hc1 (Prod.ext hc2 hc3)

end LinearizationAndKernel

/-! ### 4. Formal `L²`-Adjoint Identity, Small-`ℓ` Expansion, and `λ_{c,2}` Solvability -/

section AdjointAndSolvability

/-- Formal `L²(ℝ)`-adjoint identity `\langle \mathbb{L} U, U^A \rangle_{L^2} =
\langle U, \mathbb{L}^A U^A \rangle_{L^2}` proved by integration by parts via
`MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable`. -/
theorem integral_linearOpL_dot_eq_dot_adjointOpLA
    {a κ δ₁ δ₂ δ₃ ρ ε c_h : ℝ} {u_h v_h w_h u v w uA vA wA : ℝ → ℝ}
    (huh : ContDiff ℝ 2 u_h) (hvh : ContDiff ℝ 2 v_h)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w)
    (huA : ContDiff ℝ 2 uA) (hvA : ContDiff ℝ 2 vA) (hwA : ContDiff ℝ 2 wA)
    (hu_uA : Integrable (fun ξ ↦ u ξ * uA ξ))
    (hu_vh_vA : Integrable (fun ξ ↦ u ξ * (deriv v_h ξ * vA ξ)))
    (hdv_vA : Integrable (fun ξ ↦ (1 + κ - u_h ξ) * deriv v ξ * vA ξ))
    (hv_dvA : Integrable (fun ξ ↦ (1 + κ - u_h ξ) * v ξ * deriv vA ξ))
    (hv_vA : Integrable (fun ξ ↦ v ξ * vA ξ))
    (hdw_wA : Integrable (fun ξ ↦ deriv w ξ * wA ξ))
    (hw_dwA : Integrable (fun ξ ↦ w ξ * deriv wA ξ))
    (hw_wA : Integrable (fun ξ ↦ w ξ * wA ξ))
    (hdv_dvA : Integrable (fun ξ ↦ (1 + κ - u_h ξ) * deriv v ξ * deriv vA ξ))
    (hdw_dwA : Integrable (fun ξ ↦ deriv w ξ * deriv wA ξ))
    (hdu_uA : Integrable (fun ξ ↦ deriv u ξ * uA ξ))
    (hdu_vh_vA : Integrable
      (fun ξ ↦ (deriv (deriv v_h) ξ * u ξ + deriv v_h ξ * deriv u ξ) * vA ξ))
    (hddv_vA : Integrable
      (fun ξ ↦ ((1 + κ - u_h ξ) * deriv (deriv v) ξ - deriv u_h ξ * deriv v ξ) * vA ξ))
    (hdv_vA' : Integrable (fun ξ ↦ deriv v ξ * vA ξ))
    (hddw_wA : Integrable (fun ξ ↦ deriv (deriv w) ξ * wA ξ))
    (hu_duA : Integrable (fun ξ ↦ u ξ * deriv uA ξ))
    (hu_dvh_dvA : Integrable (fun ξ ↦ u ξ * (deriv v_h ξ * deriv vA ξ)))
    (hv_ddvA : Integrable
      (fun ξ ↦ v ξ * ((1 + κ - u_h ξ) * deriv (deriv vA) ξ - deriv u_h ξ * deriv vA ξ)))
    (hv_dvA' : Integrable (fun ξ ↦ v ξ * deriv vA ξ))
    (hw_ddwA : Integrable (fun ξ ↦ w ξ * deriv (deriv wA) ξ))
    (hFu : Integrable (fun ξ ↦ reactionFu δ₁ (u_h ξ) (w_h ξ) * u ξ * uA ξ))
    (hFw : Integrable (fun ξ ↦ reactionFw δ₁ (u_h ξ) * w ξ * uA ξ))
    (hGv : Integrable (fun ξ ↦ reactionGv a δ₂ ρ (v_h ξ) (w_h ξ) * v ξ * vA ξ))
    (hGw : Integrable (fun ξ ↦ reactionGw δ₂ (v_h ξ) * w ξ * vA ξ))
    (hv_wA : Integrable (fun ξ ↦ v ξ * wA ξ)) :
    ∫ ξ : ℝ,
        ((linearOpL a κ δ₁ δ₂ δ₃ ρ ε c_h u_h v_h w_h u v w ξ).1 * uA ξ +
         (linearOpL a κ δ₁ δ₂ δ₃ ρ ε c_h u_h v_h w_h u v w ξ).2.1 * vA ξ +
         (linearOpL a κ δ₁ δ₂ δ₃ ρ ε c_h u_h v_h w_h u v w ξ).2.2 * wA ξ) =
      ∫ ξ : ℝ,
        (u ξ * (adjointOpLA a κ δ₁ δ₂ δ₃ ρ ε c_h u_h v_h w_h uA vA wA ξ).1 +
         v ξ * (adjointOpLA a κ δ₁ δ₂ δ₃ ρ ε c_h u_h v_h w_h uA vA wA ξ).2.1 +
         w ξ * (adjointOpLA a κ δ₁ δ₂ δ₃ ρ ε c_h u_h v_h w_h uA vA wA ξ).2.2) := by
  have ibp_u : (∫ ξ : ℝ, u ξ * deriv uA ξ) = -∫ ξ : ℝ, deriv u ξ * uA ξ :=
    integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun x _ ↦ ((hu.differentiable (by decide)) x).hasDerivAt)
      (fun x _ ↦ ((huA.differentiable (by decide)) x).hasDerivAt)
      hu_duA hdu_uA hu_uA
  have ibp_uvh :
      (∫ ξ : ℝ, u ξ * (deriv v_h ξ * deriv vA ξ)) =
        -∫ ξ : ℝ, (deriv (deriv v_h) ξ * u ξ + deriv v_h ξ * deriv u ξ) * vA ξ := by
    have h := integral_mul_deriv_eq_deriv_mul_of_integrable
      (u := fun ξ ↦ deriv v_h ξ * u ξ)
      (u' := fun ξ ↦ deriv (deriv v_h) ξ * u ξ + deriv v_h ξ * deriv u ξ)
      (v := vA) (v' := deriv vA)
      (fun x _ ↦ (hvh.differentiable_deriv_two x).hasDerivAt.fun_mul
        ((hu.differentiable (by decide)) x).hasDerivAt)
      (fun x _ ↦ ((hvA.differentiable (by decide)) x).hasDerivAt)
      (by convert hu_dvh_dvA using 1; ext ξ; simp only [Pi.mul_apply]; ring)
      hdu_vh_vA
      (by convert hu_vh_vA using 1; ext ξ; simp only [Pi.mul_apply]; ring)
    simpa [mul_assoc, mul_left_comm, mul_comm] using h
  have ibp_v1 :
      (∫ ξ : ℝ, (1 + κ - u_h ξ) * deriv v ξ * deriv vA ξ) =
        -∫ ξ : ℝ, ((1 + κ - u_h ξ) * deriv (deriv v) ξ - deriv u_h ξ * deriv v ξ) * vA ξ := by
    exact integral_mul_deriv_eq_deriv_mul_of_integrable
      (u := fun ξ ↦ (1 + κ - u_h ξ) * deriv v ξ)
      (u' := fun ξ ↦ (1 + κ - u_h ξ) * deriv (deriv v) ξ - deriv u_h ξ * deriv v ξ)
      (v := vA) (v' := deriv vA)
      (fun x _ ↦ by
        have h1 := (hasDerivAt_const x (1 + κ)).fun_sub
          ((huh.differentiable (by decide)) x).hasDerivAt
        have h2 := (hv.differentiable_deriv_two x).hasDerivAt
        exact (h1.fun_mul h2).congr_deriv (by ring))
      (fun x _ ↦ ((hvA.differentiable (by decide)) x).hasDerivAt)
      hdv_dvA hddv_vA hdv_vA
  have ibp_v2 :
      (∫ ξ : ℝ, v ξ * ((1 + κ - u_h ξ) * deriv (deriv vA) ξ - deriv u_h ξ * deriv vA ξ)) =
        -∫ ξ : ℝ, (1 + κ - u_h ξ) * deriv v ξ * deriv vA ξ := by
    have h := integral_mul_deriv_eq_deriv_mul_of_integrable
      (u := v) (u' := deriv v)
      (v := fun ξ ↦ (1 + κ - u_h ξ) * deriv vA ξ)
      (v' := fun ξ ↦ (1 + κ - u_h ξ) * deriv (deriv vA) ξ - deriv u_h ξ * deriv vA ξ)
      (fun x _ ↦ ((hv.differentiable (by decide)) x).hasDerivAt)
      (fun x _ ↦ by
        have h1 := (hasDerivAt_const x (1 + κ)).fun_sub
          ((huh.differentiable (by decide)) x).hasDerivAt
        have h2 := (hvA.differentiable_deriv_two x).hasDerivAt
        exact (h1.fun_mul h2).congr_deriv (by ring))
      hv_ddvA
      (by convert hdv_dvA using 1; ext ξ; simp only [Pi.mul_apply]; ring)
      (by convert hv_dvA using 1; ext ξ; simp only [Pi.mul_apply]; ring)
    simpa [mul_assoc, mul_left_comm, mul_comm] using h
  have ibp_v : (∫ ξ : ℝ, v ξ * deriv vA ξ) = -∫ ξ : ℝ, deriv v ξ * vA ξ :=
    integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun x _ ↦ ((hv.differentiable (by decide)) x).hasDerivAt)
      (fun x _ ↦ ((hvA.differentiable (by decide)) x).hasDerivAt)
      hv_dvA' hdv_vA' hv_vA
  have ibp_w1 : (∫ ξ : ℝ, deriv w ξ * deriv wA ξ) = -∫ ξ : ℝ, deriv (deriv w) ξ * wA ξ :=
    integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun x _ ↦ (hw.differentiable_deriv_two x).hasDerivAt)
      (fun x _ ↦ ((hwA.differentiable (by decide)) x).hasDerivAt)
      hdw_dwA hddw_wA hdw_wA
  have ibp_w2 : (∫ ξ : ℝ, w ξ * deriv (deriv wA) ξ) = -∫ ξ : ℝ, deriv w ξ * deriv wA ξ :=
    integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun x _ ↦ ((hw.differentiable (by decide)) x).hasDerivAt)
      (fun x _ ↦ (hwA.differentiable_deriv_two x).hasDerivAt)
      hw_ddwA hdw_dwA hw_dwA
  have ibp_w : (∫ ξ : ℝ, w ξ * deriv wA ξ) = -∫ ξ : ℝ, deriv w ξ * wA ξ :=
    integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun x _ ↦ ((hw.differentiable (by decide)) x).hasDerivAt)
      (fun x _ ↦ ((hwA.differentiable (by decide)) x).hasDerivAt)
      hw_dwA hdw_wA hw_wA
  let L1a := fun ξ ↦ -c_h * (deriv u ξ * uA ξ)
  let L1b := fun ξ ↦ reactionFu δ₁ (u_h ξ) (w_h ξ) * u ξ * uA ξ
  let L1c := fun ξ ↦ reactionFw δ₁ (u_h ξ) * w ξ * uA ξ
  let L2a := fun ξ ↦ -((deriv (deriv v_h) ξ * u ξ + deriv v_h ξ * deriv u ξ) * vA ξ)
  let L2b := fun ξ ↦ ((1 + κ - u_h ξ) * deriv (deriv v) ξ - deriv u_h ξ * deriv v ξ) * vA ξ
  let L2c := fun ξ ↦ -c_h * (deriv v ξ * vA ξ)
  let L2d := fun ξ ↦ reactionGv a δ₂ ρ (v_h ξ) (w_h ξ) * v ξ * vA ξ
  let L2e := fun ξ ↦ reactionGw δ₂ (v_h ξ) * w ξ * vA ξ
  let L3a := fun ξ ↦ δ₃ * (v ξ * wA ξ)
  let L3b := fun ξ ↦ (1 / ε ^ 2) * (deriv (deriv w) ξ * wA ξ)
  let L3c := fun ξ ↦ -c_h * (deriv w ξ * wA ξ)
  let L3d := fun ξ ↦ -δ₃ * (w ξ * wA ξ)
  have iL1a : Integrable L1a := hdu_uA.const_mul (-c_h)
  have iL2a : Integrable L2a := hdu_vh_vA.neg
  have iL2c : Integrable L2c := hdv_vA'.const_mul (-c_h)
  have iL3a : Integrable L3a := hv_wA.const_mul δ₃
  have iL3b : Integrable L3b := hddw_wA.const_mul (1 / ε ^ 2)
  have iL3c : Integrable L3c := hdw_wA.const_mul (-c_h)
  have iL3d : Integrable L3d := hw_wA.const_mul (-δ₃)
  have hLHS_int :
      (∫ ξ : ℝ,
        ((linearOpL a κ δ₁ δ₂ δ₃ ρ ε c_h u_h v_h w_h u v w ξ).1 * uA ξ +
         (linearOpL a κ δ₁ δ₂ δ₃ ρ ε c_h u_h v_h w_h u v w ξ).2.1 * vA ξ +
         (linearOpL a κ δ₁ δ₂ δ₃ ρ ε c_h u_h v_h w_h u v w ξ).2.2 * wA ξ)) =
      (∫ ξ, L1a ξ) + (∫ ξ, L1b ξ) + (∫ ξ, L1c ξ) + (∫ ξ, L2a ξ) + (∫ ξ, L2b ξ) +
        (∫ ξ, L2c ξ) + (∫ ξ, L2d ξ) + (∫ ξ, L2e ξ) + (∫ ξ, L3a ξ) + (∫ ξ, L3b ξ) +
        (∫ ξ, L3c ξ) + (∫ ξ, L3d ξ) := by
    have hfn :
        (fun ξ : ℝ ↦
          ((linearOpL a κ δ₁ δ₂ δ₃ ρ ε c_h u_h v_h w_h u v w ξ).1 * uA ξ +
           (linearOpL a κ δ₁ δ₂ δ₃ ρ ε c_h u_h v_h w_h u v w ξ).2.1 * vA ξ +
           (linearOpL a κ δ₁ δ₂ δ₃ ρ ε c_h u_h v_h w_h u v w ξ).2.2 * wA ξ)) =
        fun ξ ↦ L1a ξ + L1b ξ + L1c ξ + L2a ξ + L2b ξ + L2c ξ + L2d ξ + L2e ξ +
          L3a ξ + L3b ξ + L3c ξ + L3d ξ := by
      ext ξ
      simp only [linearOpL_apply, L1a, L1b, L1c, L2a, L2b, L2c, L2d, L2e, L3a, L3b, L3c, L3d]
      ring
    have j2 : Integrable (fun ξ ↦ L1a ξ + L1b ξ) := iL1a.add hFu
    have j3 : Integrable (fun ξ ↦ L1a ξ + L1b ξ + L1c ξ) := j2.add hFw
    have j4 : Integrable (fun ξ ↦ L1a ξ + L1b ξ + L1c ξ + L2a ξ) := j3.add iL2a
    have j5 : Integrable (fun ξ ↦ L1a ξ + L1b ξ + L1c ξ + L2a ξ + L2b ξ) := j4.add hddv_vA
    have j6 : Integrable (fun ξ ↦ L1a ξ + L1b ξ + L1c ξ + L2a ξ + L2b ξ + L2c ξ) := j5.add iL2c
    have j7 : Integrable (fun ξ ↦ L1a ξ + L1b ξ + L1c ξ + L2a ξ + L2b ξ + L2c ξ + L2d ξ) :=
      j6.add hGv
    have j8 : Integrable
        (fun ξ ↦ L1a ξ + L1b ξ + L1c ξ + L2a ξ + L2b ξ + L2c ξ + L2d ξ + L2e ξ) := j7.add hGw
    have j9 : Integrable
        (fun ξ ↦ L1a ξ + L1b ξ + L1c ξ + L2a ξ + L2b ξ + L2c ξ + L2d ξ + L2e ξ + L3a ξ) :=
      j8.add iL3a
    have j10 : Integrable (fun ξ ↦ L1a ξ + L1b ξ + L1c ξ + L2a ξ + L2b ξ + L2c ξ + L2d ξ +
        L2e ξ + L3a ξ + L3b ξ) := j9.add iL3b
    have j11 : Integrable (fun ξ ↦ L1a ξ + L1b ξ + L1c ξ + L2a ξ + L2b ξ + L2c ξ + L2d ξ +
        L2e ξ + L3a ξ + L3b ξ + L3c ξ) := j10.add iL3c
    rw [hfn, integral_add j11 iL3d, integral_add j10 iL3c, integral_add j9 iL3b,
      integral_add j8 iL3a, integral_add j7 hGw, integral_add j6 hGv, integral_add j5 iL2c,
      integral_add j4 hddv_vA, integral_add j3 iL2a, integral_add j2 hFw, integral_add iL1a hFu]
  let R1a := fun ξ ↦ c_h * (u ξ * deriv uA ξ)
  let R1c := fun ξ ↦ u ξ * (deriv v_h ξ * deriv vA ξ)
  let R2a := fun ξ ↦ v ξ * ((1 + κ - u_h ξ) * deriv (deriv vA) ξ - deriv u_h ξ * deriv vA ξ)
  let R2b := fun ξ ↦ c_h * (v ξ * deriv vA ξ)
  let R3c := fun ξ ↦ (1 / ε ^ 2) * (w ξ * deriv (deriv wA) ξ)
  let R3d := fun ξ ↦ c_h * (w ξ * deriv wA ξ)
  have iR1a : Integrable R1a := hu_duA.const_mul c_h
  have iR2b : Integrable R2b := hv_dvA'.const_mul c_h
  have iR3c : Integrable R3c := hw_ddwA.const_mul (1 / ε ^ 2)
  have iR3d : Integrable R3d := hw_dwA.const_mul c_h
  have hRHS_int :
      (∫ ξ : ℝ,
        (u ξ * (adjointOpLA a κ δ₁ δ₂ δ₃ ρ ε c_h u_h v_h w_h uA vA wA ξ).1 +
         v ξ * (adjointOpLA a κ δ₁ δ₂ δ₃ ρ ε c_h u_h v_h w_h uA vA wA ξ).2.1 +
         w ξ * (adjointOpLA a κ δ₁ δ₂ δ₃ ρ ε c_h u_h v_h w_h uA vA wA ξ).2.2)) =
      (∫ ξ, R1a ξ) + (∫ ξ, L1b ξ) + (∫ ξ, R1c ξ) + (∫ ξ, R2a ξ) + (∫ ξ, R2b ξ) +
        (∫ ξ, L2d ξ) + (∫ ξ, L3a ξ) + (∫ ξ, L1c ξ) + (∫ ξ, L2e ξ) + (∫ ξ, R3c ξ) +
        (∫ ξ, R3d ξ) + (∫ ξ, L3d ξ) := by
    have hfn :
        (fun ξ : ℝ ↦
          (u ξ * (adjointOpLA a κ δ₁ δ₂ δ₃ ρ ε c_h u_h v_h w_h uA vA wA ξ).1 +
           v ξ * (adjointOpLA a κ δ₁ δ₂ δ₃ ρ ε c_h u_h v_h w_h uA vA wA ξ).2.1 +
           w ξ * (adjointOpLA a κ δ₁ δ₂ δ₃ ρ ε c_h u_h v_h w_h uA vA wA ξ).2.2)) =
        fun ξ ↦ R1a ξ + L1b ξ + R1c ξ + R2a ξ + R2b ξ + L2d ξ + L3a ξ + L1c ξ +
          L2e ξ + R3c ξ + R3d ξ + L3d ξ := by
      ext ξ
      simp only [adjointOpLA_apply, R1a, L1b, R1c, R2a, R2b, L2d, L3a, L1c, L2e, R3c, R3d, L3d]
      ring
    have k2 : Integrable (fun ξ ↦ R1a ξ + L1b ξ) := iR1a.add hFu
    have k3 : Integrable (fun ξ ↦ R1a ξ + L1b ξ + R1c ξ) := k2.add hu_dvh_dvA
    have k4 : Integrable (fun ξ ↦ R1a ξ + L1b ξ + R1c ξ + R2a ξ) := k3.add hv_ddvA
    have k5 : Integrable (fun ξ ↦ R1a ξ + L1b ξ + R1c ξ + R2a ξ + R2b ξ) := k4.add iR2b
    have k6 : Integrable (fun ξ ↦ R1a ξ + L1b ξ + R1c ξ + R2a ξ + R2b ξ + L2d ξ) := k5.add hGv
    have k7 : Integrable (fun ξ ↦ R1a ξ + L1b ξ + R1c ξ + R2a ξ + R2b ξ + L2d ξ + L3a ξ) :=
      k6.add iL3a
    have k8 : Integrable
        (fun ξ ↦ R1a ξ + L1b ξ + R1c ξ + R2a ξ + R2b ξ + L2d ξ + L3a ξ + L1c ξ) := k7.add hFw
    have k9 : Integrable
        (fun ξ ↦ R1a ξ + L1b ξ + R1c ξ + R2a ξ + R2b ξ + L2d ξ + L3a ξ + L1c ξ + L2e ξ) :=
      k8.add hGw
    have k10 : Integrable (fun ξ ↦ R1a ξ + L1b ξ + R1c ξ + R2a ξ + R2b ξ + L2d ξ + L3a ξ +
        L1c ξ + L2e ξ + R3c ξ) := k9.add iR3c
    have k11 : Integrable (fun ξ ↦ R1a ξ + L1b ξ + R1c ξ + R2a ξ + R2b ξ + L2d ξ + L3a ξ +
        L1c ξ + L2e ξ + R3c ξ + R3d ξ) := k10.add iR3d
    rw [hfn, integral_add k11 iL3d, integral_add k10 iR3d, integral_add k9 iR3c,
      integral_add k8 hGw, integral_add k7 hFw, integral_add k6 iL3a, integral_add k5 hGv,
      integral_add k4 iR2b, integral_add k3 hv_ddvA, integral_add k2 hu_dvh_dvA,
      integral_add iR1a hFu]
  rw [hLHS_int, hRHS_int]
  simp only [L1a, L2a, L2c, L3b, L3c, R1a, R1c, R2a, R2b, R3c, R3d, integral_neg,
    integral_const_mul, ibp_u, ibp_uvh, ibp_v2, ibp_v1, ibp_v, ibp_w2, ibp_w1, ibp_w]
  ring

private lemma hasDerivAt_s_partialX_of_contDiff2 {F : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ 2 F) (s₀ ξ : ℝ) :
    HasDerivAt (fun s ↦ deriv (fun y ↦ F (s, y)) ξ)
      (deriv (fun y ↦ deriv (fun s ↦ F (s, y)) s₀) ξ) s₀ := by
  let F₁ : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ F p (0, 1)
  have hF_df : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  have hF₁_cd : ContDiff ℝ 1 F₁ :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp hF_df
  have hF₁_diff : DifferentiableAt ℝ F₁ (s₀, ξ) :=
    (hF₁_cd.differentiable (by decide)).differentiableAt
  have hline : HasDerivAt (fun s : ℝ ↦ (s, ξ)) (1, 0) s₀ :=
    (hasDerivAt_id s₀).prodMk (hasDerivAt_const s₀ ξ)
  have hcomp : HasDerivAt (fun s ↦ F₁ (s, ξ)) (fderiv ℝ F₁ (s₀, ξ) (1, 0)) s₀ := by
    simpa [Function.comp_def] using hF₁_diff.hasFDerivAt.comp_hasDerivAt s₀ hline
  have hF₁_eq (s x : ℝ) : F₁ (s, x) = deriv (fun y ↦ F (s, y)) x := by
    have hF_diff : DifferentiableAt ℝ F (s, x) :=
      (hF.differentiable (by decide)).differentiableAt
    have hy : HasDerivAt (fun y ↦ (s, y)) (0, 1) x :=
      (hasDerivAt_const x s).prodMk (hasDerivAt_id x)
    exact (hF_diff.hasFDerivAt.comp_hasDerivAt x hy).deriv.symm
  let F_s : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ F p (1, 0)
  have hF_s_cd : ContDiff ℝ 1 F_s :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp hF_df
  have hF_s_eq (x : ℝ) : F_s (s₀, x) = deriv (fun s ↦ F (s, x)) s₀ := by
    have hF_diff : DifferentiableAt ℝ F (s₀, x) :=
      (hF.differentiable (by decide)).differentiableAt
    have hs : HasDerivAt (fun s ↦ (s, x)) (1, 0) s₀ :=
      (hasDerivAt_id s₀).prodMk (hasDerivAt_const s₀ x)
    exact (hF_diff.hasFDerivAt.comp_hasDerivAt s₀ hs).deriv.symm
  have hF_s_deriv : fderiv ℝ F_s (s₀, ξ) (0, 1) =
      deriv (fun y ↦ deriv (fun s ↦ F (s, y)) s₀) ξ := by
    have hF_s_diff : DifferentiableAt ℝ F_s (s₀, ξ) :=
      (hF_s_cd.differentiable (by decide)).differentiableAt
    have hy : HasDerivAt (fun y ↦ (s₀, y)) (0, 1) ξ :=
      (hasDerivAt_const ξ s₀).prodMk (hasDerivAt_id ξ)
    have hd := (hF_s_diff.hasFDerivAt.comp_hasDerivAt ξ hy).deriv
    have hfun : F_s ∘ Prod.mk s₀ = fun y ↦ deriv (fun s ↦ F (s, y)) s₀ := by
      ext y; exact hF_s_eq y
    rw [hfun] at hd
    exact hd.symm
  have hsymm := (hF.contDiffAt (x := (s₀, ξ))).isSymmSndFDerivAt (by simp)
  have hclm₁ : fderiv ℝ F₁ (s₀, ξ) =
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).comp (fderiv ℝ (fderiv ℝ F) (s₀, ξ)) :=
    ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp (s₀, ξ)
      ((hF_df.differentiable (by decide)).differentiableAt.hasFDerivAt)).fderiv
  have hclm₂ : fderiv ℝ F_s (s₀, ξ) =
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).comp (fderiv ℝ (fderiv ℝ F) (s₀, ξ)) :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp (s₀, ξ)
      ((hF_df.differentiable (by decide)).differentiableAt.hasFDerivAt)).fderiv
  have hderiv_eq :
      fderiv ℝ F₁ (s₀, ξ) (1, 0) = deriv (fun y ↦ deriv (fun s ↦ F (s, y)) s₀) ξ := by
    rw [hclm₁, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, hsymm.eq,
      ← hF_s_deriv, hclm₂, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  have hfun₁ : (fun s ↦ F₁ (s, ξ)) = fun s ↦ deriv (fun y ↦ F (s, y)) ξ := by
    ext s; exact hF₁_eq s ξ
  rwa [hfun₁, hderiv_eq] at hcomp

private lemma hasDerivAt_s_partialXX_of_contDiff3 {F : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ 3 F) (ξ : ℝ) :
    HasDerivAt (fun s ↦ deriv (deriv (fun y ↦ F (s, y))) ξ)
      (deriv (deriv (fun y ↦ deriv (fun s ↦ F (s, y)) 0)) ξ) 0 := by
  let F₁ : ℝ × ℝ → ℝ := fun p ↦ deriv (fun y ↦ F (p.1, y)) p.2
  have hF₁_eq : F₁ = fun p ↦ fderiv ℝ F p (0, 1) := by
    ext p
    have hF_diff : DifferentiableAt ℝ F p := (hF.differentiable (by decide)).differentiableAt
    have hy : HasDerivAt (fun y ↦ (p.1, y)) (0, 1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    exact (hF_diff.hasFDerivAt.comp_hasDerivAt p.2 hy).deriv
  have hF₁_cd : ContDiff ℝ 2 F₁ := by
    rw [hF₁_eq]
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp
      (hF.fderiv_right (by norm_num))
  have h := hasDerivAt_s_partialX_of_contDiff2 hF₁_cd 0 ξ
  have hfun : (fun y ↦ deriv (fun s ↦ F₁ (s, y)) 0) =
      deriv (fun y ↦ deriv (fun s ↦ F (s, y)) 0) := by
    ext y
    exact (hasDerivAt_s_partialX_of_contDiff2 (hF.of_le (by norm_num)) 0 y).deriv
  rwa [hfun] at h

/-- Matching the `O(\ell^2)` coefficient in the smooth `\ell^2`-expansion of
`\eqref{eq:GGseval_mat}` around `(u_h', v_h', w_h')` with
`\lambda_c(\ell) = \lambda_{c,2} \ell^2 + O(\ell^4)` yields the Fredholm solvability equation for
`(\tilde{u}, \tilde{v}, \tilde{w})`. -/
theorem linearOpL_solvability_of_expansion
    {a κ δ₁ δ₂ δ₃ ρ ε c_h lam2 : ℝ} {u_h v_h w_h : ℝ → ℝ}
    {uFam vFam wFam : ℝ → ℝ → ℝ} {lam : ℝ → ℝ}
    (huFam : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ uFam p.1 p.2))
    (hvFam : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ vFam p.1 p.2))
    (hwFam : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ wFam p.1 p.2))
    (hlam : (fun ℓ : ℝ ↦ lam ℓ - lam2 * ℓ ^ 2) =O[𝓝 0] (fun ℓ : ℝ ↦ ℓ ^ 4))
    (hu0 : uFam 0 = deriv u_h) (hv0 : vFam 0 = deriv v_h) (hw0 : wFam 0 = deriv w_h)
    (ξ : ℝ)
    (heval : ∀ᶠ ℓ in 𝓝 (0 : ℝ),
      linearOpL a κ δ₁ δ₂ δ₃ ρ ε c_h u_h v_h w_h
        (uFam (ℓ ^ 2)) (vFam (ℓ ^ 2)) (wFam (ℓ ^ 2)) ξ =
      lam ℓ • (uFam (ℓ ^ 2) ξ, vFam (ℓ ^ 2) ξ, wFam (ℓ ^ 2) ξ) +
        ℓ ^ 2 • transverseMultiplier κ ε u_h (vFam (ℓ ^ 2)) (wFam (ℓ ^ 2)) ξ) :
    linearOpL a κ δ₁ δ₂ δ₃ ρ ε c_h u_h v_h w_h
      (fun x ↦ deriv (fun s ↦ uFam s x) 0)
      (fun x ↦ deriv (fun s ↦ vFam s x) 0)
      (fun x ↦ deriv (fun s ↦ wFam s x) 0) ξ =
      (lam2 * deriv u_h ξ,
       lam2 * deriv v_h ξ + (1 + κ - u_h ξ) * deriv v_h ξ,
       lam2 * deriv w_h ξ + (1 / ε ^ 2) * deriv w_h ξ) := by
  let uTilde : ℝ → ℝ := fun x ↦ deriv (fun s ↦ uFam s x) 0
  let vTilde : ℝ → ℝ := fun x ↦ deriv (fun s ↦ vFam s x) 0
  let wTilde : ℝ → ℝ := fun x ↦ deriv (fun s ↦ wFam s x) 0
  let Lfam : ℝ → ℝ × ℝ × ℝ := fun s ↦
    linearOpL a κ δ₁ δ₂ δ₃ ρ ε c_h u_h v_h w_h (uFam s) (vFam s) (wFam s) ξ
  have hdiff_s (F : ℝ × ℝ → ℝ) (hF : ContDiff ℝ 3 F) :
      HasDerivAt (fun s ↦ F (s, ξ)) (deriv (fun s ↦ F (s, ξ)) 0) 0 :=
    ((hF.differentiable (by decide)).comp
      (differentiable_id.prodMk (differentiable_const ξ)) 0).hasDerivAt
  have hu_s := hdiff_s _ huFam
  have hv_s := hdiff_s _ hvFam
  have hw_s := hdiff_s _ hwFam
  have hdu_s := hasDerivAt_s_partialX_of_contDiff2 (huFam.of_le (by norm_num)) 0 ξ
  have hdv_s := hasDerivAt_s_partialX_of_contDiff2 (hvFam.of_le (by norm_num)) 0 ξ
  have hdw_s := hasDerivAt_s_partialX_of_contDiff2 (hwFam.of_le (by norm_num)) 0 ξ
  have hddv_s := hasDerivAt_s_partialXX_of_contDiff3 hvFam ξ
  have hddw_s := hasDerivAt_s_partialXX_of_contDiff3 hwFam ξ
  have hL_deriv : HasDerivAt Lfam (linearOpL a κ δ₁ δ₂ δ₃ ρ ε c_h u_h v_h w_h
      uTilde vTilde wTilde ξ) 0 := by
    have h1 : HasDerivAt (fun s ↦ (Lfam s).1)
        (-c_h * deriv uTilde ξ + reactionFu δ₁ (u_h ξ) (w_h ξ) * uTilde ξ +
          reactionFw δ₁ (u_h ξ) * wTilde ξ) 0 := by
      refine (((hdu_s.const_mul (-c_h)).fun_add
        (hu_s.const_mul (reactionFu δ₁ (u_h ξ) (w_h ξ)))).fun_add
        (hw_s.const_mul (reactionFw δ₁ (u_h ξ)))).congr_deriv ?_
      ring
    have h2 : HasDerivAt (fun s ↦ (Lfam s).2.1)
        (-deriv (deriv v_h) ξ * uTilde ξ - deriv v_h ξ * deriv uTilde ξ +
          (1 + κ - u_h ξ) * deriv (deriv vTilde) ξ - c_h * deriv vTilde ξ +
          reactionGv a δ₂ ρ (v_h ξ) (w_h ξ) * vTilde ξ - deriv u_h ξ * deriv vTilde ξ +
          reactionGw δ₂ (v_h ξ) * wTilde ξ) 0 := by
      have h2a := (hu_s.const_mul (-deriv (deriv v_h) ξ)).fun_sub (hdu_s.const_mul (deriv v_h ξ))
      have h2b := h2a.fun_add (hddv_s.const_mul (1 + κ - u_h ξ))
      have h2c := h2b.fun_sub (hdv_s.const_mul c_h)
      have h2d := h2c.fun_add (hv_s.const_mul (reactionGv a δ₂ ρ (v_h ξ) (w_h ξ)))
      have h2e := h2d.fun_sub (hdv_s.const_mul (deriv u_h ξ))
      have h2f := h2e.fun_add (hw_s.const_mul (reactionGw δ₂ (v_h ξ)))
      refine h2f.congr_deriv ?_
      ring
    have h3 := (((hv_s.const_mul δ₃).fun_add (hddw_s.const_mul (1 / ε ^ 2))).fun_sub
      (hdw_s.const_mul c_h)).fun_sub (hw_s.const_mul δ₃)
    exact h1.prodMk (h2.prodMk (h3.congr_deriv (by ring)))
  obtain ⟨C, hC⟩ := hlam.bound
  have hC_ev : ∀ᶠ ℓ in 𝓝 (0 : ℝ), |lam ℓ - lam2 * ℓ ^ 2| ≤ C * ℓ ^ 4 := by
    filter_upwards [hC] with ℓ hℓ
    have hpow : |ℓ| ^ 4 = ℓ ^ 4 := by
      calc |ℓ| ^ 4 = (|ℓ| ^ 2) ^ 2 := by ring
      _ = (ℓ ^ 2) ^ 2 := by rw [sq_abs]
      _ = ℓ ^ 4 := by ring
    simpa [Real.norm_eq_abs, abs_pow, hpow] using hℓ
  have hlam0 : lam 0 = 0 := by
    have hle : |lam 0| ≤ 0 := by simpa using hC_ev.self_of_nhds
    exact abs_nonpos_iff.mp hle
  have hL0 : Lfam 0 = (0, 0, 0) := by
    simpa [Lfam, hlam0] using heval.self_of_nhds
  have hslope_LHS : Tendsto (fun s : ℝ ↦ s⁻¹ • Lfam s) (𝓝[>] 0)
      (𝓝 (linearOpL a κ δ₁ δ₂ δ₃ ρ ε c_h u_h v_h w_h uTilde vTilde wTilde ξ)) := by
    have ht := hL_deriv.tendsto_slope_zero.mono_left
      (nhdsWithin_mono 0 (s := Set.Ioi 0) (t := {0}ᶜ) fun _ hx ↦ ne_of_gt hx)
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s _
    rw [hL0]
    simp only [zero_add]
    ext <;> simp
  have hsqrt_tendsto : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlam_div : Tendsto (fun s : ℝ ↦ lam (Real.sqrt s) / s) (𝓝[>] 0) (𝓝 lam2) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have hs_small : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Set.Ioo 0 (δ / (|C| + 1)) :=
      Ioo_mem_nhdsGT (by positivity)
    filter_upwards [hsqrt_tendsto.eventually hC_ev, self_mem_nhdsWithin, hs_small] with
        s hsC (hs : 0 < s) hs_bnd
    have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
    have hpow4 : Real.sqrt s ^ 4 = s ^ 2 := by
      calc Real.sqrt s ^ 4 = (Real.sqrt s ^ 2) ^ 2 := by ring
      _ = s ^ 2 := by rw [hsq]
    rw [hsq, hpow4] at hsC
    rw [Real.dist_eq, show |lam (Real.sqrt s) / s - lam2| =
        |lam (Real.sqrt s) - lam2 * s| / s by
      rw [show lam (Real.sqrt s) / s - lam2 = (lam (Real.sqrt s) - lam2 * s) / s by
        field_simp [hs.ne'], abs_div, abs_of_pos hs]]
    calc |lam (Real.sqrt s) - lam2 * s| / s ≤ (C * s ^ 2) / s :=
          div_le_div_of_nonneg_right hsC hs.le
    _ = C * s := by field_simp [hs.ne']
    _ ≤ |C| * s := mul_le_mul_of_nonneg_right (le_abs_self C) hs.le
    _ < (|C| + 1) * (δ / (|C| + 1)) :=
          (by nlinarith : |C| * s < (|C| + 1) * s).trans
            (mul_lt_mul_of_pos_left hs_bnd.2 (by positivity))
    _ = δ := by field_simp
  have hu_tend : Tendsto (fun s ↦ uFam s ξ) (𝓝[>] 0) (𝓝 (deriv u_h ξ)) := by
    rw [← hu0]; exact hu_s.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hv_tend : Tendsto (fun s ↦ vFam s ξ) (𝓝[>] 0) (𝓝 (deriv v_h ξ)) := by
    rw [← hv0]; exact hv_s.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hw_tend : Tendsto (fun s ↦ wFam s ξ) (𝓝[>] 0) (𝓝 (deriv w_h ξ)) := by
    rw [← hw0]; exact hw_s.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have htm_tend : Tendsto (fun s ↦ transverseMultiplier κ ε u_h (vFam s) (wFam s) ξ) (𝓝[>] 0)
      (𝓝 (transverseMultiplier κ ε u_h (deriv v_h) (deriv w_h) ξ)) := by
    simp only [transverseMultiplier_apply]
    exact tendsto_const_nhds.prodMk_nhds
      ((tendsto_const_nhds.mul hv_tend).prodMk_nhds (tendsto_const_nhds.mul hw_tend))
  have hvec_tend : Tendsto (fun s ↦ (uFam s ξ, vFam s ξ, wFam s ξ)) (𝓝[>] 0)
      (𝓝 (deriv u_h ξ, deriv v_h ξ, deriv w_h ξ)) :=
    hu_tend.prodMk_nhds (hv_tend.prodMk_nhds hw_tend)
  have hRHS_tend : Tendsto
      (fun s : ℝ ↦ (lam (Real.sqrt s) / s) • (uFam s ξ, vFam s ξ, wFam s ξ) +
        transverseMultiplier κ ε u_h (vFam s) (wFam s) ξ) (𝓝[>] 0)
      (𝓝 (lam2 • (deriv u_h ξ, deriv v_h ξ, deriv w_h ξ) +
        transverseMultiplier κ ε u_h (deriv v_h) (deriv w_h) ξ)) :=
    (hlam_div.smul hvec_tend).add htm_tend
  have hslope_RHS : Tendsto (fun s : ℝ ↦ s⁻¹ • Lfam s) (𝓝[>] 0)
      (𝓝 (lam2 • (deriv u_h ξ, deriv v_h ξ, deriv w_h ξ) +
        transverseMultiplier κ ε u_h (deriv v_h) (deriv w_h) ξ)) := by
    refine hRHS_tend.congr' ?_
    filter_upwards [hsqrt_tendsto.eventually heval, self_mem_nhdsWithin] with s hs_eq (hs : 0 < s)
    have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
    have hLs : Lfam s = lam (Real.sqrt s) • (uFam s ξ, vFam s ξ, wFam s ξ) +
        s • transverseMultiplier κ ε u_h (vFam s) (wFam s) ξ := by
      simpa [Lfam, hsq] using hs_eq
    rw [hLs, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
    simp only [inv_mul_eq_div]
  simpa [uTilde, vTilde, wTilde, transverseMultiplier_apply, Prod.smul_mk, Prod.mk_add_mk,
    smul_eq_mul] using tendsto_nhds_unique hslope_LHS hslope_RHS

/-- Closed-form expression `\eqref{eq:lambda2c_expression}` for the second-order long-wavelength
curvature coefficient `\lambda_{c,2}`. -/
noncomputable def lambdaC2Formula (κ ε : ℝ) (u_h v_h w_h uA vA wA : ℝ → ℝ) : ℝ :=
  -(∫ ξ : ℝ, ((1 + κ - u_h ξ) * deriv v_h ξ * vA ξ + (1 / ε ^ 2) * deriv w_h ξ * wA ξ)) /
    (∫ ξ : ℝ, (deriv u_h ξ * uA ξ + deriv v_h ξ * vA ξ + deriv w_h ξ * wA ξ))

theorem lambdaC2Formula_def (κ ε : ℝ) (u_h v_h w_h uA vA wA : ℝ → ℝ) :
    lambdaC2Formula κ ε u_h v_h w_h uA vA wA =
      -(∫ ξ : ℝ, ((1 + κ - u_h ξ) * deriv v_h ξ * vA ξ + (1 / ε ^ 2) * deriv w_h ξ * wA ξ)) /
        (∫ ξ : ℝ, (deriv u_h ξ * uA ξ + deriv v_h ξ * vA ξ + deriv w_h ξ * wA ξ)) := rfl

@[simp, grind =]
theorem lambdaC2Formula_apply (κ ε : ℝ) (u_h v_h w_h uA vA wA : ℝ → ℝ) :
    lambdaC2Formula κ ε u_h v_h w_h uA vA wA =
      -(∫ ξ : ℝ, ((1 + κ - u_h ξ) * deriv v_h ξ * vA ξ + (1 / ε ^ 2) * deriv w_h ξ * wA ξ)) /
        (∫ ξ : ℝ, (deriv u_h ξ * uA ξ + deriv v_h ξ * vA ξ + deriv w_h ξ * wA ξ)) := rfl

/-- Fredholm solvability derivation of `\eqref{eq:lambda2c_expression}` from
`\eqref{eq:solvability}` and `\eqref{eq:adjointequation}` via the formal `L²`-adjoint identity. -/
theorem eq_lambdaC2Formula_of_solvability
    {a κ δ₁ δ₂ δ₃ ρ ε c_h lam : ℝ} {u_h v_h w_h uTilde vTilde wTilde uA vA wA : ℝ → ℝ}
    (huh : ContDiff ℝ 2 u_h) (hvh : ContDiff ℝ 2 v_h)
    (huT : ContDiff ℝ 2 uTilde) (hvT : ContDiff ℝ 2 vTilde) (hwT : ContDiff ℝ 2 wTilde)
    (huA : ContDiff ℝ 2 uA) (hvA : ContDiff ℝ 2 vA) (hwA : ContDiff ℝ 2 wA)
    (hadj : ∀ ξ : ℝ, adjointOpLA a κ δ₁ δ₂ δ₃ ρ ε c_h u_h v_h w_h uA vA wA ξ = (0, 0, 0))
    (hsolv : ∀ ξ : ℝ,
      linearOpL a κ δ₁ δ₂ δ₃ ρ ε c_h u_h v_h w_h uTilde vTilde wTilde ξ =
        (lam * deriv u_h ξ,
         lam * deriv v_h ξ + (1 + κ - u_h ξ) * deriv v_h ξ,
         lam * deriv w_h ξ + (1 / ε ^ 2) * deriv w_h ξ))
    (hu_uA : Integrable (fun ξ ↦ uTilde ξ * uA ξ))
    (hu_vh_vA : Integrable (fun ξ ↦ uTilde ξ * (deriv v_h ξ * vA ξ)))
    (hdv_vA : Integrable (fun ξ ↦ (1 + κ - u_h ξ) * deriv vTilde ξ * vA ξ))
    (hv_dvA : Integrable (fun ξ ↦ (1 + κ - u_h ξ) * vTilde ξ * deriv vA ξ))
    (hv_vA : Integrable (fun ξ ↦ vTilde ξ * vA ξ))
    (hdw_wA : Integrable (fun ξ ↦ deriv wTilde ξ * wA ξ))
    (hw_dwA : Integrable (fun ξ ↦ wTilde ξ * deriv wA ξ))
    (hw_wA : Integrable (fun ξ ↦ wTilde ξ * wA ξ))
    (hdv_dvA : Integrable (fun ξ ↦ (1 + κ - u_h ξ) * deriv vTilde ξ * deriv vA ξ))
    (hdw_dwA : Integrable (fun ξ ↦ deriv wTilde ξ * deriv wA ξ))
    (hdu_uA : Integrable (fun ξ ↦ deriv uTilde ξ * uA ξ))
    (hdu_vh_vA :
      Integrable (fun ξ ↦ (deriv (deriv v_h) ξ * uTilde ξ + deriv v_h ξ * deriv uTilde ξ) * vA ξ))
    (hddv_vA : Integrable
      (fun ξ ↦ ((1 + κ - u_h ξ) * deriv (deriv vTilde) ξ - deriv u_h ξ * deriv vTilde ξ) * vA ξ))
    (hdv_vA' : Integrable (fun ξ ↦ deriv vTilde ξ * vA ξ))
    (hddw_wA : Integrable (fun ξ ↦ deriv (deriv wTilde) ξ * wA ξ))
    (hu_duA : Integrable (fun ξ ↦ uTilde ξ * deriv uA ξ))
    (hu_dvh_dvA : Integrable (fun ξ ↦ uTilde ξ * (deriv v_h ξ * deriv vA ξ)))
    (hv_ddvA : Integrable
      (fun ξ ↦ vTilde ξ * ((1 + κ - u_h ξ) * deriv (deriv vA) ξ - deriv u_h ξ * deriv vA ξ)))
    (hv_dvA' : Integrable (fun ξ ↦ vTilde ξ * deriv vA ξ))
    (hw_ddwA : Integrable (fun ξ ↦ wTilde ξ * deriv (deriv wA) ξ))
    (hFu : Integrable (fun ξ ↦ reactionFu δ₁ (u_h ξ) (w_h ξ) * uTilde ξ * uA ξ))
    (hFw : Integrable (fun ξ ↦ reactionFw δ₁ (u_h ξ) * wTilde ξ * uA ξ))
    (hGv : Integrable (fun ξ ↦ reactionGv a δ₂ ρ (v_h ξ) (w_h ξ) * vTilde ξ * vA ξ))
    (hGw : Integrable (fun ξ ↦ reactionGw δ₂ (v_h ξ) * wTilde ξ * vA ξ))
    (hv_wA : Integrable (fun ξ ↦ vTilde ξ * wA ξ))
    (hnum : Integrable
      (fun ξ ↦ (1 + κ - u_h ξ) * deriv v_h ξ * vA ξ + (1 / ε ^ 2) * deriv w_h ξ * wA ξ))
    (hden : Integrable (fun ξ ↦ deriv u_h ξ * uA ξ + deriv v_h ξ * vA ξ + deriv w_h ξ * wA ξ))
    (hden_ne : ∫ ξ : ℝ, (deriv u_h ξ * uA ξ + deriv v_h ξ * vA ξ + deriv w_h ξ * wA ξ) ≠ 0) :
    lam = lambdaC2Formula κ ε u_h v_h w_h uA vA wA := by
  have hibp := integral_linearOpL_dot_eq_dot_adjointOpLA
    (a := a) (κ := κ) (δ₁ := δ₁) (δ₂ := δ₂) (δ₃ := δ₃) (ρ := ρ) (ε := ε) (c_h := c_h)
    huh hvh huT hvT hwT huA hvA hwA
    hu_uA hu_vh_vA hdv_vA hv_dvA hv_vA hdw_wA hw_dwA hw_wA hdv_dvA hdw_dwA
    hdu_uA hdu_vh_vA hddv_vA hdv_vA' hddw_wA hu_duA hu_dvh_dvA hv_ddvA hv_dvA' hw_ddwA
    hFu hFw hGv hGw hv_wA
  have hRHS0 :
      (∫ ξ : ℝ,
        (uTilde ξ * (adjointOpLA a κ δ₁ δ₂ δ₃ ρ ε c_h u_h v_h w_h uA vA wA ξ).1 +
         vTilde ξ * (adjointOpLA a κ δ₁ δ₂ δ₃ ρ ε c_h u_h v_h w_h uA vA wA ξ).2.1 +
         wTilde ξ * (adjointOpLA a κ δ₁ δ₂ δ₃ ρ ε c_h u_h v_h w_h uA vA wA ξ).2.2)) = 0 := by
    have hfun : (fun ξ : ℝ ↦
        uTilde ξ * (adjointOpLA a κ δ₁ δ₂ δ₃ ρ ε c_h u_h v_h w_h uA vA wA ξ).1 +
        vTilde ξ * (adjointOpLA a κ δ₁ δ₂ δ₃ ρ ε c_h u_h v_h w_h uA vA wA ξ).2.1 +
        wTilde ξ * (adjointOpLA a κ δ₁ δ₂ δ₃ ρ ε c_h u_h v_h w_h uA vA wA ξ).2.2) =
        fun _ ↦ 0 := by
      ext ξ; rw [hadj ξ]; ring
    rw [hfun, integral_zero]
  have hLHS0 :
      (∫ ξ : ℝ,
        ((linearOpL a κ δ₁ δ₂ δ₃ ρ ε c_h u_h v_h w_h uTilde vTilde wTilde ξ).1 * uA ξ +
         (linearOpL a κ δ₁ δ₂ δ₃ ρ ε c_h u_h v_h w_h uTilde vTilde wTilde ξ).2.1 * vA ξ +
         (linearOpL a κ δ₁ δ₂ δ₃ ρ ε c_h u_h v_h w_h uTilde vTilde wTilde ξ).2.2 * wA ξ)) =
        0 := by
    rw [hibp, hRHS0]
  have hLHS_eq :
      (fun ξ : ℝ ↦
        ((linearOpL a κ δ₁ δ₂ δ₃ ρ ε c_h u_h v_h w_h uTilde vTilde wTilde ξ).1 * uA ξ +
         (linearOpL a κ δ₁ δ₂ δ₃ ρ ε c_h u_h v_h w_h uTilde vTilde wTilde ξ).2.1 * vA ξ +
         (linearOpL a κ δ₁ δ₂ δ₃ ρ ε c_h u_h v_h w_h uTilde vTilde wTilde ξ).2.2 * wA ξ)) =
      fun ξ : ℝ ↦
        lam * (deriv u_h ξ * uA ξ + deriv v_h ξ * vA ξ + deriv w_h ξ * wA ξ) +
        ((1 + κ - u_h ξ) * deriv v_h ξ * vA ξ + (1 / ε ^ 2) * deriv w_h ξ * wA ξ) := by
    ext ξ; rw [hsolv ξ]; ring
  rw [hLHS_eq, integral_add (hden.const_mul lam) hnum, integral_const_mul] at hLHS0
  simp only [lambdaC2Formula_apply]
  exact eq_div_of_mul_eq hden_ne (by linarith)

end AdjointAndSolvability

end

end Papers.arxiv_2408_16172
