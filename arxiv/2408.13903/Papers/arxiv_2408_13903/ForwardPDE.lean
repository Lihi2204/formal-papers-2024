module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Ghafouri, George Biros, "Inverse
   Problem Regularization for 3D Multi-Species Tumor Growth Models", arXiv:2408.13903 (v1),
   https://arxiv.org/abs/2408.13903v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_13903.Model
public import Papers.arxiv_2408_13903.PeriodicCalculus

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-!
# Forward Multi-Species Tumor Growth PDEs (3D and 1D) and Mass Conservation

Formalizes the 3D multi-species forward tumor growth system (`eq:forward_problem`) and its
white-matter-only periodic 1D specialization (`eq:forward_problem_1D`), together with exact
cancellation of the transition terms `(α, β, γ)` in the total tumor concentration `c = p + i + n`,
mass conservation laws (`p + i + n + w + g` in 3D, `p + i + n + w = 1` in 1D), and periodic
integral conservation `d/dt ∫_Ω c = ∫_Ω (R p + R i)`.

## Main declarations

* `ForwardState3D`, `IsForwardSolution3D`: 3D state fields `(p, i, n, o, w, g, f)` and strong
  classical PDE + initial-condition solution predicate for `eq:forward_problem` on
  `[0, 2π]^3 × [0, 1]`.
* `ForwardState1D`, `IsForwardSolution1D`: 1D periodic white-matter state fields `(p, i, n, o, w)`
  and strong classical PDE + periodicity + initial-condition predicate for `eq:forward_problem_1D`.
* `totalTumor_pde_3D`, `mass_sum_deriv_3D`, `mass_conservation_3D`,
  `totalTumor_integral_eq_1D`, `mass_conservation_1D`: exact transition cancellations and
  conservation identities.

## Source correspondence

* `methods.tex` (Eq. (1) `eq:forward_problem`, Eqs. (1a)–(1g) `eq:p_pde`–`eq:p_init`,
  Eq. (16) `eq:forward_problem_1D`).

## Formalization notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2408_13903

open MeasureTheory Set PaperLib.Analysis.PDE
open scoped ContDiff NNReal Topology

noncomputable section

/-! ### 3D Forward Problem (`eq:forward_problem`) -/

/-- State fields `(p, i, n, o, w, g, f)` for the 3D multi-species forward model on
`ℝ × EuclideanSpace ℝ (Fin 3)`. -/
@[ext]
structure ForwardState3D where
  /-- Proliferative tumor cell concentration `p(t, x)`. -/
  p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ
  /-- Infiltrative tumor cell concentration `i(t, x)`. -/
  i : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ
  /-- Necrotic tumor cell concentration `n(t, x)`. -/
  n : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ
  /-- Oxygen concentration `o(t, x)`. -/
  o : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ
  /-- White matter concentration `w(t, x)`. -/
  w : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ
  /-- Gray matter concentration `g(t, x)`. -/
  g : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ
  /-- CSF/ventricles concentration `f(t, x)`. -/
  f : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ

namespace ForwardState3D

/-- Total tumor cell concentration `c(t, x) = p(t, x) + i(t, x) + n(t, x)`. -/
def c (s : ForwardState3D) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  s.p t x + s.i t x + s.n t x

@[simp, grind =]
theorem c_apply (s : ForwardState3D) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    s.c t x = s.p t x + s.i t x + s.n t x := rfl

end ForwardState3D

/-- Strong classical solution predicate for the 3D forward system (`eq:forward_problem`) on
`[0, 1] × [0, 2π]^3`, recording time derivatives `(pt, it, nt, ot, wt, gt)` explicitly and
requiring nonvanishing healthy tissue `w + g ≠ 0`. -/
structure IsForwardSolution3D (q : ModelParams) (p₀ w₀ g₀ f₀ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (s : ForwardState3D)
    (pt it nt ot wt gt : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) : Prop where
  /-- Time differentiability of all dynamic state fields on `[0, 1]`. -/
  hasDeriv_p : ∀ x ∈ omegaBox 3, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    HasDerivWithinAt (fun τ ↦ s.p τ x) (pt t x) (Set.Icc (0 : ℝ) 1) t
  hasDeriv_i : ∀ x ∈ omegaBox 3, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    HasDerivWithinAt (fun τ ↦ s.i τ x) (it t x) (Set.Icc (0 : ℝ) 1) t
  hasDeriv_n : ∀ x ∈ omegaBox 3, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    HasDerivWithinAt (fun τ ↦ s.n τ x) (nt t x) (Set.Icc (0 : ℝ) 1) t
  hasDeriv_o : ∀ x ∈ omegaBox 3, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    HasDerivWithinAt (fun τ ↦ s.o τ x) (ot t x) (Set.Icc (0 : ℝ) 1) t
  hasDeriv_w : ∀ x ∈ omegaBox 3, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    HasDerivWithinAt (fun τ ↦ s.w τ x) (wt t x) (Set.Icc (0 : ℝ) 1) t
  hasDeriv_g : ∀ x ∈ omegaBox 3, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    HasDerivWithinAt (fun τ ↦ s.g τ x) (gt t x) (Set.Icc (0 : ℝ) 1) t
  /-- Spatial regularity and `2π`-periodicity of `i, w, g` for `div(k ∇i)`. -/
  contDiff_i : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiff ℝ 2 (s.i t)
  contDiff_w : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiff ℝ 1 (s.w t)
  contDiff_g : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiff ℝ 1 (s.g t)
  periodic_p : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsPeriodicBox 3 (s.p t)
  periodic_i : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsPeriodicBox 3 (s.i t)
  periodic_n : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsPeriodicBox 3 (s.n t)
  periodic_o : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsPeriodicBox 3 (s.o t)
  periodic_w : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsPeriodicBox 3 (s.w t)
  periodic_g : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsPeriodicBox 3 (s.g t)
  /-- Nonvanishing white+gray tissue weight `w + g ≠ 0` in `eq:w_pde`, `eq:g_pde`. -/
  wg_ne_zero : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ omegaBox 3, s.w t x + s.g t x ≠ 0
  /-- `eq:p_pde`. -/
  pde_p : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ omegaBox 3,
    pt t x - reacOp q (s.w t x) (s.g t x) (s.c t x) (s.o t x) (s.p t x) +
      alphaFn q (s.o t x) * s.p t x * (1 - s.i t x) -
      betaFn q (s.o t x) * s.i t x * (1 - s.p t x) +
      gammaFn q (s.o t x) * s.p t x * (1 - s.n t x) = 0
  /-- `eq:i_pde`. -/
  pde_i : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ omegaBox 3,
    it t x - diffOp (fun y ↦ diffCoeff q (s.w t y) (s.g t y)) (s.i t) x -
      reacOp q (s.w t x) (s.g t x) (s.c t x) (s.o t x) (s.i t x) -
      alphaFn q (s.o t x) * s.p t x * (1 - s.i t x) +
      betaFn q (s.o t x) * s.i t x * (1 - s.p t x) +
      gammaFn q (s.o t x) * s.i t x * (1 - s.n t x) = 0
  /-- `eq:n_pde`. -/
  pde_n : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ omegaBox 3,
    nt t x - gammaFn q (s.o t x) * (s.i t x + s.p t x) * (1 - s.n t x) = 0
  /-- `eq:o_pde`. -/
  pde_o : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ omegaBox 3,
    ot t x + q.δc * s.o t x * s.p t x -
      q.δs * (1 - s.o t x) * (s.w t x + s.g t x) = 0
  /-- `eq:w_pde`. -/
  pde_w : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ omegaBox 3,
    wt t x + (s.w t x / (s.w t x + s.g t x)) *
      (diffOp (fun y ↦ diffCoeff q (s.w t y) (s.g t y)) (s.i t) x +
        reacOp q (s.w t x) (s.g t x) (s.c t x) (s.o t x) (s.p t x) +
        reacOp q (s.w t x) (s.g t x) (s.c t x) (s.o t x) (s.i t x)) = 0
  /-- `eq:g_pde`. -/
  pde_g : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ omegaBox 3,
    gt t x + (s.g t x / (s.w t x + s.g t x)) *
      (diffOp (fun y ↦ diffCoeff q (s.w t y) (s.g t y)) (s.i t) x +
        reacOp q (s.w t x) (s.g t x) (s.c t x) (s.o t x) (s.p t x) +
        reacOp q (s.w t x) (s.g t x) (s.c t x) (s.o t x) (s.i t x)) = 0
  /-- Initial conditions at `t = 0`. -/
  init_p : ∀ x ∈ omegaBox 3, s.p 0 x = p₀ x
  init_i : ∀ x ∈ omegaBox 3, s.i 0 x = 0
  init_n : ∀ x ∈ omegaBox 3, s.n 0 x = 0
  init_o : ∀ x ∈ omegaBox 3, s.o 0 x = 1
  init_w : ∀ x ∈ omegaBox 3, s.w 0 x = w₀ x
  init_g : ∀ x ∈ omegaBox 3, s.g 0 x = g₀ x
  init_f : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ omegaBox 3, s.f t x = f₀ x

/-- Exact cancellation of the species transition terms `α, β, γ` in 3D:
`∂_t c = D i + R p + R i`. -/
theorem totalTumor_pde_3D {q : ModelParams} {p₀ w₀ g₀ f₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {s : ForwardState3D} {pt it nt ot wt gt : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hsol : IsForwardSolution3D q p₀ w₀ g₀ f₀ s pt it nt ot wt gt)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ omegaBox 3) :
    HasDerivWithinAt (fun τ ↦ s.c τ x)
      (diffOp (fun y ↦ diffCoeff q (s.w t y) (s.g t y)) (s.i t) x +
        reacOp q (s.w t x) (s.g t x) (s.c t x) (s.o t x) (s.p t x) +
        reacOp q (s.w t x) (s.g t x) (s.c t x) (s.o t x) (s.i t x))
      (Set.Icc (0 : ℝ) 1) t := by
  have hd := ((hsol.hasDeriv_p x hx t ht).fun_add (hsol.hasDeriv_i x hx t ht)).fun_add
    (hsol.hasDeriv_n x hx t ht)
  have hp := hsol.pde_p t ht x hx
  have hi := hsol.pde_i t ht x hx
  have hn := hsol.pde_n t ht x hx
  have hsum : pt t x + it t x + nt t x =
      diffOp (fun y ↦ diffCoeff q (s.w t y) (s.g t y)) (s.i t) x +
        reacOp q (s.w t x) (s.g t x) (s.c t x) (s.o t x) (s.p t x) +
        reacOp q (s.w t x) (s.g t x) (s.c t x) (s.o t x) (s.i t x) := by
    linarith
  exact hd.congr_deriv hsum

/-- Pointwise mass-balance derivative `∂_t (p + i + n + w + g) = 0` in 3D. -/
theorem mass_sum_deriv_3D {q : ModelParams} {p₀ w₀ g₀ f₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {s : ForwardState3D} {pt it nt ot wt gt : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hsol : IsForwardSolution3D q p₀ w₀ g₀ f₀ s pt it nt ot wt gt)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ omegaBox 3) :
    HasDerivWithinAt (fun τ ↦ s.c τ x + s.w τ x + s.g τ x) 0 (Set.Icc (0 : ℝ) 1) t := by
  have hc := totalTumor_pde_3D hsol ht hx
  have hw := hsol.hasDeriv_w x hx t ht
  have hg := hsol.hasDeriv_g x hx t ht
  have hpw := hsol.pde_w t ht x hx
  have hpg := hsol.pde_g t ht x hx
  have hne := hsol.wg_ne_zero t ht x hx
  set D_tot := diffOp (fun y ↦ diffCoeff q (s.w t y) (s.g t y)) (s.i t) x +
    reacOp q (s.w t x) (s.g t x) (s.c t x) (s.o t x) (s.p t x) +
    reacOp q (s.w t x) (s.g t x) (s.c t x) (s.o t x) (s.i t x)
  have hadd : D_tot + wt t x + gt t x = 0 := by
    have hsplit : s.w t x / (s.w t x + s.g t x) * D_tot +
        s.g t x / (s.w t x + s.g t x) * D_tot = D_tot := by
      field_simp [hne]
    linarith
  exact ((hc.fun_add hw).fun_add hg).congr_deriv hadd

/-- Pointwise conservation law `p + i + n + w + g = p₀ + w₀ + g₀` on `[0, 1]` in 3D. -/
theorem mass_conservation_3D {q : ModelParams} {p₀ w₀ g₀ f₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {s : ForwardState3D} {pt it nt ot wt gt : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hsol : IsForwardSolution3D q p₀ w₀ g₀ f₀ s pt it nt ot wt gt)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ omegaBox 3) :
    s.c t x + s.w t x + s.g t x = p₀ x + w₀ x + g₀ x := by
  have hconst := constant_of_has_deriv_right_zero
    (fun τ hτ ↦ (mass_sum_deriv_3D hsol hτ hx).continuousWithinAt)
    (fun τ hτ ↦ (mass_sum_deriv_3D hsol (mem_Icc_of_Ico hτ) hx).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hτ))
    t ht
  rw [hconst, ForwardState3D.c, hsol.init_p x hx, hsol.init_i x hx, hsol.init_n x hx,
    hsol.init_w x hx, hsol.init_g x hx, add_zero, add_zero]

/-! ### 1D Periodic White-Matter Forward Problem (`eq:forward_problem_1D`) -/

/-- State fields `(p, i, n, o, w)` for the 1D periodic white-matter forward model on
`ℝ × EuclideanSpace ℝ (Fin 1)`. -/
@[ext]
structure ForwardState1D where
  /-- Proliferative tumor cell concentration `p(t, x)`. -/
  p : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ
  /-- Infiltrative tumor cell concentration `i(t, x)`. -/
  i : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ
  /-- Necrotic tumor cell concentration `n(t, x)`. -/
  n : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ
  /-- Oxygen concentration `o(t, x)`. -/
  o : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ
  /-- White matter concentration `w(t, x)`. -/
  w : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ

namespace ForwardState1D

/-- Total tumor cell concentration `c(t, x) = p(t, x) + i(t, x) + n(t, x)`. -/
def c (s : ForwardState1D) (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  s.p t x + s.i t x + s.n t x

@[simp, grind =]
theorem c_apply (s : ForwardState1D) (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    s.c t x = s.p t x + s.i t x + s.n t x := rfl

end ForwardState1D

/-- Strong classical solution predicate for the 1D forward system (`eq:forward_problem_1D`) on
`[0, 1] × [0, 2π]` with periodic boundary conditions and `w(0, x) = 1 - p₀(x)`. -/
structure IsForwardSolution1D (q : ModelParams) (p₀ : EuclideanSpace ℝ (Fin 1) → ℝ)
    (s : ForwardState1D)
    (pt it nt ot wt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ) : Prop where
  /-- Time differentiability of all 5 dynamic fields on `[0, 1]`. -/
  hasDeriv_p : ∀ x ∈ omegaBox 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    HasDerivWithinAt (fun τ ↦ s.p τ x) (pt t x) (Set.Icc (0 : ℝ) 1) t
  hasDeriv_i : ∀ x ∈ omegaBox 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    HasDerivWithinAt (fun τ ↦ s.i τ x) (it t x) (Set.Icc (0 : ℝ) 1) t
  hasDeriv_n : ∀ x ∈ omegaBox 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    HasDerivWithinAt (fun τ ↦ s.n τ x) (nt t x) (Set.Icc (0 : ℝ) 1) t
  hasDeriv_o : ∀ x ∈ omegaBox 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    HasDerivWithinAt (fun τ ↦ s.o τ x) (ot t x) (Set.Icc (0 : ℝ) 1) t
  hasDeriv_w : ∀ x ∈ omegaBox 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    HasDerivWithinAt (fun τ ↦ s.w τ x) (wt t x) (Set.Icc (0 : ℝ) 1) t
  /-- Spatial regularity and `2π`-periodicity. -/
  contDiff_i : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiff ℝ 2 (s.i t)
  contDiff_w : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiff ℝ 1 (s.w t)
  periodic_p : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsPeriodicBox 1 (s.p t)
  periodic_i : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsPeriodicBox 1 (s.i t)
  periodic_n : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsPeriodicBox 1 (s.n t)
  periodic_o : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsPeriodicBox 1 (s.o t)
  periodic_w : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsPeriodicBox 1 (s.w t)
  /-- `eq:forward_problem_1D` `p`-equation. -/
  pde_p : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ omegaBox 1,
    pt t x - reacOp q (s.w t x) 0 (s.c t x) (s.o t x) (s.p t x) +
      alphaFn q (s.o t x) * s.p t x * (1 - s.i t x) -
      betaFn q (s.o t x) * s.i t x * (1 - s.p t x) +
      gammaFn q (s.o t x) * s.p t x * (1 - s.n t x) = 0
  /-- `eq:forward_problem_1D` `i`-equation (`k = κ w`). -/
  pde_i : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ omegaBox 1,
    it t x - diffOp (fun y ↦ q.κ * s.w t y) (s.i t) x -
      reacOp q (s.w t x) 0 (s.c t x) (s.o t x) (s.i t x) -
      alphaFn q (s.o t x) * s.p t x * (1 - s.i t x) +
      betaFn q (s.o t x) * s.i t x * (1 - s.p t x) +
      gammaFn q (s.o t x) * s.i t x * (1 - s.n t x) = 0
  /-- `eq:forward_problem_1D` `n`-equation. -/
  pde_n : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ omegaBox 1,
    nt t x - gammaFn q (s.o t x) * (s.i t x + s.p t x) * (1 - s.n t x) = 0
  /-- `eq:forward_problem_1D` `o`-equation. -/
  pde_o : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ omegaBox 1,
    ot t x + q.δc * s.o t x * s.p t x - q.δs * (1 - s.o t x) * s.w t x = 0
  /-- `eq:forward_problem_1D` `w`-equation. -/
  pde_w : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ omegaBox 1,
    wt t x + diffOp (fun y ↦ q.κ * s.w t y) (s.i t) x +
      reacOp q (s.w t x) 0 (s.c t x) (s.o t x) (s.p t x) +
      reacOp q (s.w t x) 0 (s.c t x) (s.o t x) (s.i t x) = 0
  /-- Initial conditions at `t = 0`. -/
  init_p : ∀ x ∈ omegaBox 1, s.p 0 x = p₀ x
  init_i : ∀ x ∈ omegaBox 1, s.i 0 x = 0
  init_n : ∀ x ∈ omegaBox 1, s.n 0 x = 0
  init_o : ∀ x ∈ omegaBox 1, s.o 0 x = 1
  init_w : ∀ x ∈ omegaBox 1, s.w 0 x = 1 - p₀ x

/-- Exact cancellation of species transition terms `α, β, γ` in 1D:
`∂_t c = D i + R p + R i`. -/
theorem totalTumor_pde_1D {q : ModelParams} {p₀ : EuclideanSpace ℝ (Fin 1) → ℝ}
    {s : ForwardState1D} {pt it nt ot wt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hsol : IsForwardSolution1D q p₀ s pt it nt ot wt)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {x : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ omegaBox 1) :
    HasDerivWithinAt (fun τ ↦ s.c τ x)
      (diffOp (fun y ↦ q.κ * s.w t y) (s.i t) x +
        reacOp q (s.w t x) 0 (s.c t x) (s.o t x) (s.p t x) +
        reacOp q (s.w t x) 0 (s.c t x) (s.o t x) (s.i t x))
      (Set.Icc (0 : ℝ) 1) t := by
  have hd := ((hsol.hasDeriv_p x hx t ht).fun_add (hsol.hasDeriv_i x hx t ht)).fun_add
    (hsol.hasDeriv_n x hx t ht)
  have hp := hsol.pde_p t ht x hx
  have hi := hsol.pde_i t ht x hx
  have hn := hsol.pde_n t ht x hx
  have hsum : pt t x + it t x + nt t x =
      diffOp (fun y ↦ q.κ * s.w t y) (s.i t) x +
        reacOp q (s.w t x) 0 (s.c t x) (s.o t x) (s.p t x) +
        reacOp q (s.w t x) 0 (s.c t x) (s.o t x) (s.i t x) := by
    linarith
  exact hd.congr_deriv hsum

/-- Total tissue conservation in 1D: `p(t, x) + i(t, x) + n(t, x) + w(t, x) = 1`. -/
theorem mass_conservation_1D {q : ModelParams} {p₀ : EuclideanSpace ℝ (Fin 1) → ℝ}
    {s : ForwardState1D} {pt it nt ot wt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hsol : IsForwardSolution1D q p₀ s pt it nt ot wt)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {x : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ omegaBox 1) :
    s.c t x + s.w t x = 1 := by
  have hderiv : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun u ↦ s.c u x + s.w u x) 0 (Set.Icc (0 : ℝ) 1) τ := fun τ hτ ↦ by
    have hc := totalTumor_pde_1D hsol hτ hx
    have hw := hsol.hasDeriv_w x hx τ hτ
    have hpw := hsol.pde_w τ hτ x hx
    have hsum : diffOp (fun y ↦ q.κ * s.w τ y) (s.i τ) x +
        reacOp q (s.w τ x) 0 (s.c τ x) (s.o τ x) (s.p τ x) +
        reacOp q (s.w τ x) 0 (s.c τ x) (s.o τ x) (s.i τ x) + wt τ x = 0 := by linarith
    exact (hc.fun_add hw).congr_deriv hsum
  have hconst := constant_of_has_deriv_right_zero
    (fun τ hτ ↦ (hderiv τ hτ).continuousWithinAt)
    (fun τ hτ ↦ (hderiv τ (mem_Icc_of_Ico hτ)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hτ))
    t ht
  rw [hconst, ForwardState1D.c, hsol.init_p x hx, hsol.init_i x hx, hsol.init_n x hx,
    hsol.init_w x hx]
  ring

/-- Integrated 1D mass conservation for the total tumor burden:
`∫_Ω ∂_t c = ∫_Ω (R p + R i)` since `∫_Ω div(κ w ∇ i) = 0`. -/
theorem totalTumor_integral_eq_1D {q : ModelParams} {p₀ : EuclideanSpace ℝ (Fin 1) → ℝ}
    {s : ForwardState1D} {pt it nt ot wt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hsol : IsForwardSolution1D q p₀ s pt it nt ot wt)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hpt : Continuous (pt t)) (hit : Continuous (it t)) (hnt : Continuous (nt t)) :
    ∫ x in omegaBox 1, (pt t x + it t x + nt t x) =
      ∫ x in omegaBox 1,
        (reacOp q (s.w t x) 0 (s.c t x) (s.o t x) (s.p t x) +
          reacOp q (s.w t x) 0 (s.c t x) (s.o t x) (s.i t x)) := by
  have hk_cd : ContDiff ℝ 1 (fun y ↦ q.κ * s.w t y) := contDiff_const.mul (hsol.contDiff_w t ht)
  have hk_per : IsPeriodicBox 1 (fun y ↦ q.κ * s.w t y) := (hsol.periodic_w t ht).comp (q.κ * ·)
  have hdiff0 : ∫ x in omegaBox 1, diffOp (fun y ↦ q.κ * s.w t y) (s.i t) x = 0 :=
    integral_diffOp_eq_zero hk_cd (hsol.contDiff_i t ht) hk_per (hsol.periodic_i t ht)
  have hcongr : ∫ x in omegaBox 1, (pt t x + it t x + nt t x) =
      ∫ x in omegaBox 1, (diffOp (fun y ↦ q.κ * s.w t y) (s.i t) x +
        (reacOp q (s.w t x) 0 (s.c t x) (s.o t x) (s.p t x) +
          reacOp q (s.w t x) 0 (s.c t x) (s.o t x) (s.i t x))) := by
    refine setIntegral_congr_fun (measurableSet_omegaBox 1) fun x hx ↦ ?_
    have hp := hsol.pde_p t ht x hx
    have hi := hsol.pde_i t ht x hx
    have hn := hsol.pde_n t ht x hx
    linarith
  have hdiff_cont : Continuous (diffOp (fun y ↦ q.κ * s.w t y) (s.i t)) :=
    continuous_diffOp hk_cd (hsol.contDiff_i t ht)
  have hint1 : IntegrableOn (diffOp (fun y ↦ q.κ * s.w t y) (s.i t)) (omegaBox 1) volume :=
    hdiff_cont.continuousOn.integrableOn_compact (isCompact_omegaBox 1)
  have hr_cont : Continuous (fun x ↦ pt t x + it t x + nt t x -
      diffOp (fun y ↦ q.κ * s.w t y) (s.i t) x) :=
    ((hpt.add hit).add hnt).sub hdiff_cont
  have hint2' : IntegrableOn (fun x ↦ pt t x + it t x + nt t x -
      diffOp (fun y ↦ q.κ * s.w t y) (s.i t) x) (omegaBox 1) volume :=
    hr_cont.continuousOn.integrableOn_compact (isCompact_omegaBox 1)
  have hint2 : IntegrableOn (fun x ↦
      reacOp q (s.w t x) 0 (s.c t x) (s.o t x) (s.p t x) +
        reacOp q (s.w t x) 0 (s.c t x) (s.o t x) (s.i t x)) (omegaBox 1) volume := by
    refine hint2'.congr_fun (fun x hx ↦ ?_) (measurableSet_omegaBox 1)
    have hp := hsol.pde_p t ht x hx
    have hi := hsol.pde_i t ht x hx
    have hn := hsol.pde_n t ht x hx
    linarith
  rw [hcongr, integral_add hint1 hint2, hdiff0, zero_add]

end

end Papers.arxiv_2408_13903
