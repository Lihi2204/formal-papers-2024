module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuki Haruyama, Takiko Sasaki, Hiroyuki
   Takamura, "Note on the existence of classical solutions of derivative semilinear models for
   one dimensional wave equation", arXiv:2409.06378, https://arxiv.org/abs/2409.06378. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.PlanarPartial
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.PDE.Wave.DAlembert

import PaperLib.Analysis.PDE.NonlinearGoursat.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod

/-!
# Free Wave Solution and Duhamel Integral Operators in One Space Dimension

This module formalizes the classical solution predicate, the free wave solution `u^0` and its
first and second partial derivatives, and the Duhamel integral operators `L`, `L'`, and
`\overline{L'}` for the one-dimensional derivative semilinear wave Cauchy problem
$$
  u_{tt} - u_{xx} = |u_t|^p |u_x|^q \quad \text{in } \mathbb{R} \times (0, T), \qquad
  u(x, 0) = \varepsilon f(x), \quad u_t(x, 0) = \varepsilon g(x), \quad x \in \mathbb{R}.
$$

## Main declarations

* `Papers.arxiv_2409_06378.IsClassicalWaveSol`: classical `C^2` solution predicate on
  `ℝ × [0, T]` with `isClassicalWaveSol_def` and `isClassicalWaveSol_iff`.
* `Papers.arxiv_2409_06378.uZero`, `Papers.arxiv_2409_06378.uZeroT`,
  `Papers.arxiv_2409_06378.uZeroX`, `Papers.arxiv_2409_06378.uZeroTX`,
  `Papers.arxiv_2409_06378.uZeroTT`, `Papers.arxiv_2409_06378.uZeroXX`: d'Alembert free
  wave solution `u^0` and its partial derivatives, together with evaluation, regularity, and
  wave-equation identities (`partialSnd_uZero`, `partialFst_uZero`, `partialFst_uZeroT`,
  `partialSnd_uZeroT`, `partialFst_uZeroX`, `partialSnd_uZeroX`, `contDiff_uZero`).
* `Papers.arxiv_2409_06378.duhamelOp`, `Papers.arxiv_2409_06378.duhamelDerivOp`,
  `Papers.arxiv_2409_06378.duhamelConjDerivOp`: the Duhamel integral operators `L`, `L'`, and
  `\overline{L'}`, together with their `C^1` and `C^2` differentiation formulas and the
  inhomogeneous wave equation `partialSnd_partialSnd_sub_partialFst_partialFst_duhamelOp`.

## Source correspondence

* `main.tex` (Section 2, `arXiv:2409.06378`):
  * `\label{IVP}`: `IsClassicalWaveSol`.
  * `\label{u^0}`, `\label{u^0_xx}`:
    `uZero`, `uZeroT`, `uZeroX`, `uZeroTX`, `uZeroTT`, `uZeroXX`.
  * `\label{nonlinear}`,
    `\label{nonlinear_derivative_conjugate}`: `duhamelOp`, `duhamelDerivOp`, `duhamelConjDerivOp`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2409_06378

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval

/-! ### Classical solution predicate -/

/-- A function `u : ℝ × ℝ → ℝ` is a classical (`C^2`) solution of the derivative semilinear
one-dimensional wave initial value problem
`u_{tt} - u_{xx} = |u_t|^p |u_x|^q` on `ℝ × (0, T)` with Cauchy data
`u(x, 0) = ε * f x` and `u_t(x, 0^+) = ε * g x`. -/
def IsClassicalWaveSol (p q ε T : ℝ) (f g : ℝ → ℝ) (u : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 u (Set.univ ×ˢ Set.Icc 0 T) ∧
    (∀ x : ℝ, ∀ t ∈ Set.Ioo 0 T,
      partialSnd (partialSnd u) (x, t) - partialFst (partialFst u) (x, t) =
        |partialSnd u (x, t)| ^ p * |partialFst u (x, t)| ^ q) ∧
    (∀ x : ℝ, u (x, 0) = ε * f x ∧
      HasDerivWithinAt (fun t ↦ u (x, t)) (ε * g x) (Set.Ici 0) 0)

/-- Definitional unfolding of `IsClassicalWaveSol`. -/
theorem isClassicalWaveSol_def (p q ε T : ℝ) (f g : ℝ → ℝ) (u : ℝ × ℝ → ℝ) :
    IsClassicalWaveSol p q ε T f g u =
      (ContDiffOn ℝ 2 u (Set.univ ×ˢ Set.Icc 0 T) ∧
        (∀ x : ℝ, ∀ t ∈ Set.Ioo 0 T,
          partialSnd (partialSnd u) (x, t) - partialFst (partialFst u) (x, t) =
            |partialSnd u (x, t)| ^ p * |partialFst u (x, t)| ^ q) ∧
        (∀ x : ℝ, u (x, 0) = ε * f x ∧
          HasDerivWithinAt (fun t ↦ u (x, t)) (ε * g x) (Set.Ici 0) 0)) :=
  rfl

/-- Characterization of `IsClassicalWaveSol`. -/
@[simp, grind =]
theorem isClassicalWaveSol_iff {p q ε T : ℝ} {f g : ℝ → ℝ} {u : ℝ × ℝ → ℝ} :
    IsClassicalWaveSol p q ε T f g u ↔
      ContDiffOn ℝ 2 u (Set.univ ×ˢ Set.Icc 0 T) ∧
        (∀ x : ℝ, ∀ t ∈ Set.Ioo 0 T,
          partialSnd (partialSnd u) (x, t) - partialFst (partialFst u) (x, t) =
            |partialSnd u (x, t)| ^ p * |partialFst u (x, t)| ^ q) ∧
        (∀ x : ℝ, u (x, 0) = ε * f x ∧
          HasDerivWithinAt (fun t ↦ u (x, t)) (ε * g x) (Set.Ici 0) 0) :=
  Iff.rfl

/-- When `t ↦ u (x, t)` is differentiable at `0` on `ℝ`, the initial velocity condition gives
`partialSnd u (x, 0) = ε * g x`. -/
theorem IsClassicalWaveSol.partialSnd_time_zero {p q ε T : ℝ} {f g : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsClassicalWaveSol p q ε T f g u) (x : ℝ)
    (hdiff : DifferentiableAt ℝ (fun t ↦ u (x, t)) 0) :
    partialSnd u (x, 0) = ε * g x := by
  have h1 :=
    (hdiff.hasDerivAt.hasDerivWithinAt (s := Set.Ici 0)).derivWithin (uniqueDiffWithinAt_Ici 0)
  have h2 := (hu.2.2 x).2.derivWithin (uniqueDiffWithinAt_Ici 0)
  rw [partialSnd_def, ← hdiff.hasDerivAt.deriv, ← h1, h2]

/-! ### Free wave solution `u^0` and its partial derivatives -/

/-- The free one-dimensional wave solution `u^0(x, t)` with Cauchy data `(f, g)`, given by
d'Alembert's formula `(f(x + t) + f(x - t)) / 2 + (1 / 2) ∫_{x - t}^{x + t} g(y) dy`. -/
def uZero (f g : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  TauCeti.PDE.dAlembert f g p.2 p.1

/-- Definitional unfolding of `uZero`. -/
theorem uZero_def (f g : ℝ → ℝ) (p : ℝ × ℝ) :
    uZero f g p = TauCeti.PDE.dAlembert f g p.2 p.1 :=
  rfl

/-- Explicit d'Alembert expansion of `uZero`. -/
theorem uZero_apply (f g : ℝ → ℝ) (x t : ℝ) :
    uZero f g (x, t) =
      (1 / 2 : ℝ) * (f (x + t) + f (x - t)) + (1 / 2 : ℝ) * ∫ y in x - t..x + t, g y := by
  simp only [uZero_def, TauCeti.PDE.dAlembert_def, smul_eq_mul, one_div]

/-- At `t = 0`, `uZero f g (x, 0) = f x`. -/
@[simp]
theorem uZero_time_zero (f g : ℝ → ℝ) (x : ℝ) : uZero f g (x, 0) = f x :=
  TauCeti.PDE.dAlembert_time_zero f g x

/-- Explicit formula for the time derivative `u_t^0(x, t)` of `u^0`:
`(1 / 2) * (f'(x + t) - f'(x - t) + g(x + t) + g(x - t))`. -/
def uZeroT (f g : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (deriv f (p.1 + p.2) - deriv f (p.1 - p.2) + g (p.1 + p.2) + g (p.1 - p.2))

/-- Definitional unfolding of `uZeroT`. -/
theorem uZeroT_def (f g : ℝ → ℝ) (p : ℝ × ℝ) :
    uZeroT f g p =
      (1 / 2 : ℝ) *
        (deriv f (p.1 + p.2) - deriv f (p.1 - p.2) + g (p.1 + p.2) + g (p.1 - p.2)) :=
  rfl

/-- Explicit formula for the space derivative `u_x^0(x, t)` of `u^0`:
`(1 / 2) * (f'(x + t) + f'(x - t) + g(x + t) - g(x - t))`. -/
def uZeroX (f g : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (deriv f (p.1 + p.2) + deriv f (p.1 - p.2) + g (p.1 + p.2) - g (p.1 - p.2))

/-- Definitional unfolding of `uZeroX`. -/
theorem uZeroX_def (f g : ℝ → ℝ) (p : ℝ × ℝ) :
    uZeroX f g p =
      (1 / 2 : ℝ) *
        (deriv f (p.1 + p.2) + deriv f (p.1 - p.2) + g (p.1 + p.2) - g (p.1 - p.2)) :=
  rfl

/-- Explicit formula for the mixed derivative `u_{tx}^0(x, t)` of `u^0`:
`(1 / 2) * (f''(x + t) - f''(x - t) + g'(x + t) + g'(x - t))`. -/
def uZeroTX (f g : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (deriv (deriv f) (p.1 + p.2) - deriv (deriv f) (p.1 - p.2) +
      deriv g (p.1 + p.2) + deriv g (p.1 - p.2))

/-- Definitional unfolding of `uZeroTX`. -/
theorem uZeroTX_def (f g : ℝ → ℝ) (p : ℝ × ℝ) :
    uZeroTX f g p =
      (1 / 2 : ℝ) *
        (deriv (deriv f) (p.1 + p.2) - deriv (deriv f) (p.1 - p.2) +
          deriv g (p.1 + p.2) + deriv g (p.1 - p.2)) :=
  rfl

/-- Explicit formula for the second time derivative `u_{tt}^0(x, t)` of `u^0`:
`(1 / 2) * (f''(x + t) + f''(x - t) + g'(x + t) - g'(x - t))`. -/
def uZeroTT (f g : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (deriv (deriv f) (p.1 + p.2) + deriv (deriv f) (p.1 - p.2) +
      deriv g (p.1 + p.2) - deriv g (p.1 - p.2))

/-- Definitional unfolding of `uZeroTT`. -/
theorem uZeroTT_def (f g : ℝ → ℝ) (p : ℝ × ℝ) :
    uZeroTT f g p =
      (1 / 2 : ℝ) *
        (deriv (deriv f) (p.1 + p.2) + deriv (deriv f) (p.1 - p.2) +
          deriv g (p.1 + p.2) - deriv g (p.1 - p.2)) :=
  rfl

/-- Explicit formula for the second space derivative `u_{xx}^0(x, t)` of `u^0`, equal to
`u_{tt}^0(x, t)`. -/
def uZeroXX (f g : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  uZeroTT f g p

/-- Definitional equality `u_{xx}^0 = u_{tt}^0`. -/
theorem uZeroXX_eq_uZeroTT (f g : ℝ → ℝ) (p : ℝ × ℝ) :
    uZeroXX f g p = uZeroTT f g p :=
  rfl

/-- At `t = 0`, `uZeroT f g (x, 0) = g x`. -/
@[simp]
theorem uZeroT_time_zero (f g : ℝ → ℝ) (x : ℝ) : uZeroT f g (x, 0) = g x := by
  simp only [uZeroT_def, add_zero, sub_zero]
  ring

/-- Regularity of the free wave solution: `u^0 ∈ C^2(ℝ × ℝ)` when `f ∈ C^2(ℝ)` and `g ∈ C^1(ℝ)`. -/
theorem contDiff_uZero {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 2 (uZero f g) := by
  have h : uZero f g = Function.uncurry (TauCeti.PDE.dAlembert f g) ∘ Prod.swap := rfl
  rw [h]
  exact (TauCeti.PDE.contDiff_dAlembert hf hg).comp (contDiff_snd.prodMk contDiff_fst)

/-- Regularity of `u_t^0`: `u_t^0 ∈ C^1(ℝ × ℝ)` when `f ∈ C^2(ℝ)` and `g ∈ C^1(ℝ)`. -/
theorem contDiff_uZeroT {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (uZeroT f g) := by
  have hf' : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have hplus : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ p.1 + p.2) := contDiff_fst.add contDiff_snd
  have hminus : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ p.1 - p.2) := contDiff_fst.sub contDiff_snd
  exact contDiff_const.mul
    ((((hf'.comp hplus).sub (hf'.comp hminus)).add (hg.comp hplus)).add (hg.comp hminus))

/-- Regularity of `u_x^0`: `u_x^0 ∈ C^1(ℝ × ℝ)` when `f ∈ C^2(ℝ)` and `g ∈ C^1(ℝ)`. -/
theorem contDiff_uZeroX {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (uZeroX f g) := by
  have hf' : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have hplus : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ p.1 + p.2) := contDiff_fst.add contDiff_snd
  have hminus : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ p.1 - p.2) := contDiff_fst.sub contDiff_snd
  exact contDiff_const.mul
    ((((hf'.comp hplus).add (hf'.comp hminus)).add (hg.comp hplus)).sub (hg.comp hminus))

/-- Time derivative of `u^0`: `∂_t u^0(x, t) = u_t^0(x, t)`. -/
theorem partialSnd_uZero {f g : ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Continuous g) (p : ℝ × ℝ) :
    partialSnd (uZero f g) p = uZeroT f g p := by
  have heq : (fun y ↦ uZero f g (p.1, y)) = fun y ↦ TauCeti.PDE.dAlembert f g y p.1 := rfl
  rw [partialSnd_def, heq, (TauCeti.PDE.hasDerivAt_dAlembert_time hf hg p.2 p.1).deriv, uZeroT_def]
  simp only [smul_eq_mul, one_div]
  ring

/-- Space derivative of `u^0`: `∂_x u^0(x, t) = u_x^0(x, t)`. -/
theorem partialFst_uZero {f g : ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Continuous g) (p : ℝ × ℝ) :
    partialFst (uZero f g) p = uZeroX f g p := by
  have heq : (fun x ↦ uZero f g (x, p.2)) = fun x ↦ TauCeti.PDE.dAlembert f g p.2 x := rfl
  rw [partialFst_def, heq, (TauCeti.PDE.hasDerivAt_dAlembert_space hf hg p.2 p.1).deriv, uZeroX_def]
  simp only [smul_eq_mul, one_div]
  ring

private lemma hasDerivAt_linear_comb_pm {a b : ℝ → ℝ}
    (ha : Differentiable ℝ a) (hb : Differentiable ℝ b) (c₁ c₂ c₃ c₄ x t : ℝ) :
    HasDerivAt (fun y ↦ c₁ * a (y + t) + c₂ * a (y - t) + c₃ * b (y + t) + c₄ * b (y - t))
      (c₁ * deriv a (x + t) + c₂ * deriv a (x - t) + c₃ * deriv b (x + t) + c₄ * deriv b (x - t))
      x ∧
    HasDerivAt (fun s ↦ c₁ * a (x + s) + c₂ * a (x - s) + c₃ * b (x + s) + c₄ * b (x - s))
      (c₁ * deriv a (x + t) - c₂ * deriv a (x - t) + c₃ * deriv b (x + t) - c₄ * deriv b (x - t))
      t := by
  have ha1 := (ha (x + t)).hasDerivAt
  have ha2 := (ha (x - t)).hasDerivAt
  have hb1 := (hb (x + t)).hasDerivAt
  have hb2 := (hb (x - t)).hasDerivAt
  refine ⟨?_, ?_⟩
  · convert (((ha1.comp_add_const x t).const_mul c₁).add
      ((ha2.comp_sub_const x t).const_mul c₂)).add
      (((hb1.comp_add_const x t).const_mul c₃).add
        ((hb2.comp_sub_const x t).const_mul c₄)) using 1
    · ext y; simp only [Pi.add_apply]; ring
    · ring
  · convert (((ha1.comp_const_add x t).const_mul c₁).add
      ((ha2.comp_const_sub x t).const_mul c₂)).add
      (((hb1.comp_const_add x t).const_mul c₃).add
        ((hb2.comp_const_sub x t).const_mul c₄)) using 1
    · ext s; simp only [Pi.add_apply]; ring
    · ring

/-- Mixed derivative `∂_x u_t^0 = u_{tx}^0`. -/
theorem partialFst_uZeroT {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) (p : ℝ × ℝ) :
    partialFst (uZeroT f g) p = uZeroTX f g p := by
  have h := (hasDerivAt_linear_comb_pm
    (hf.deriv'.differentiable one_ne_zero) (hg.differentiable one_ne_zero)
    (1 / 2) (-(1 / 2)) (1 / 2) (1 / 2) p.1 p.2).1
  have hfun : (fun y ↦ uZeroT f g (y, p.2)) =
      fun y ↦ (1 / 2) * deriv f (y + p.2) + -(1 / 2) * deriv f (y - p.2) +
        (1 / 2) * g (y + p.2) + (1 / 2) * g (y - p.2) := by
    ext y; simp only [uZeroT_def]; ring
  rw [partialFst_def, hfun, h.deriv, uZeroTX_def]
  ring

/-- Second time derivative `∂_t u_t^0 = u_{tt}^0`. -/
theorem partialSnd_uZeroT {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) (p : ℝ × ℝ) :
    partialSnd (uZeroT f g) p = uZeroTT f g p := by
  have h := (hasDerivAt_linear_comb_pm
    (hf.deriv'.differentiable one_ne_zero) (hg.differentiable one_ne_zero)
    (1 / 2) (-(1 / 2)) (1 / 2) (1 / 2) p.1 p.2).2
  have hfun : (fun s ↦ uZeroT f g (p.1, s)) =
      fun s ↦ (1 / 2) * deriv f (p.1 + s) + -(1 / 2) * deriv f (p.1 - s) +
        (1 / 2) * g (p.1 + s) + (1 / 2) * g (p.1 - s) := by
    ext s; simp only [uZeroT_def]; ring
  rw [partialSnd_def, hfun, h.deriv, uZeroTT_def]
  ring

/-- Second space derivative `∂_x u_x^0 = u_{xx}^0`. -/
theorem partialFst_uZeroX {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) (p : ℝ × ℝ) :
    partialFst (uZeroX f g) p = uZeroXX f g p := by
  have h := (hasDerivAt_linear_comb_pm
    (hf.deriv'.differentiable one_ne_zero) (hg.differentiable one_ne_zero)
    (1 / 2) (1 / 2) (1 / 2) (-(1 / 2)) p.1 p.2).1
  have hfun : (fun y ↦ uZeroX f g (y, p.2)) =
      fun y ↦ (1 / 2) * deriv f (y + p.2) + (1 / 2) * deriv f (y - p.2) +
        (1 / 2) * g (y + p.2) + -(1 / 2) * g (y - p.2) := by
    ext y; simp only [uZeroX_def]; ring
  rw [partialFst_def, hfun, h.deriv, uZeroXX_eq_uZeroTT, uZeroTT_def]
  ring

/-- Mixed derivative `∂_t u_x^0 = u_{tx}^0`. -/
theorem partialSnd_uZeroX {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) (p : ℝ × ℝ) :
    partialSnd (uZeroX f g) p = uZeroTX f g p := by
  have h := (hasDerivAt_linear_comb_pm
    (hf.deriv'.differentiable one_ne_zero) (hg.differentiable one_ne_zero)
    (1 / 2) (1 / 2) (1 / 2) (-(1 / 2)) p.1 p.2).2
  have hfun : (fun s ↦ uZeroX f g (p.1, s)) =
      fun s ↦ (1 / 2) * deriv f (p.1 + s) + (1 / 2) * deriv f (p.1 - s) +
        (1 / 2) * g (p.1 + s) + -(1 / 2) * g (p.1 - s) := by
    ext s; simp only [uZeroX_def]; ring
  rw [partialSnd_def, hfun, h.deriv, uZeroTX_def]
  ring

/-- The free wave solution satisfies `∂_t^2 u^0 - ∂_x^2 u^0 = 0` everywhere. -/
theorem partialSnd_partialSnd_sub_partialFst_partialFst_uZero {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) (p : ℝ × ℝ) :
    partialSnd (partialSnd (uZero f g)) p - partialFst (partialFst (uZero f g)) p = 0 := by
  have h1 : partialSnd (uZero f g) = uZeroT f g :=
    funext fun q ↦ partialSnd_uZero (hf.differentiable two_ne_zero) hg.continuous q
  have h2 : partialFst (uZero f g) = uZeroX f g :=
    funext fun q ↦ partialFst_uZero (hf.differentiable two_ne_zero) hg.continuous q
  rw [h1, h2, partialSnd_uZeroT hf hg p, partialFst_uZeroX hf hg p, uZeroXX_eq_uZeroTT, sub_self]

/-! ### Duhamel integral operators `L`, `L'`, and `\overline{L'}` -/

/-- The Duhamel integral operator
`L(U)(x, t) = (1 / 2) ∫_0^t ∫_{x - t + s}^{x + t - s} U(y, s) dy ds`
for the one-dimensional wave operator `∂_t^2 - ∂_x^2`. -/
def duhamelOp (U : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..p.2, ∫ y in p.1 - p.2 + s..p.1 + p.2 - s, U (y, s)

/-- Definitional unfolding of `duhamelOp`. -/
theorem duhamelOp_def (U : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    duhamelOp U p =
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..p.2, ∫ y in p.1 - p.2 + s..p.1 + p.2 - s, U (y, s) :=
  rfl

/-- The time-derivative Duhamel operator
`L'(U)(x, t) = (1 / 2) ∫_0^t (U(x + t - s, s) + U(x - t + s, s)) ds`. -/
def duhamelDerivOp (U : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..p.2, (U (p.1 + p.2 - s, s) + U (p.1 - p.2 + s, s))

/-- Definitional unfolding of `duhamelDerivOp`. -/
theorem duhamelDerivOp_def (U : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    duhamelDerivOp U p =
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..p.2, (U (p.1 + p.2 - s, s) + U (p.1 - p.2 + s, s)) :=
  rfl

/-- The space-derivative (conjugate) Duhamel operator
`\overline{L'}(U)(x, t) = (1 / 2) ∫_0^t (U(x + t - s, s) - U(x - t + s, s)) ds`. -/
def duhamelConjDerivOp (U : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..p.2, (U (p.1 + p.2 - s, s) - U (p.1 - p.2 + s, s))

/-- Definitional unfolding of `duhamelConjDerivOp`. -/
theorem duhamelConjDerivOp_def (U : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    duhamelConjDerivOp U p =
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..p.2, (U (p.1 + p.2 - s, s) - U (p.1 - p.2 + s, s)) :=
  rfl

/-- At `t = 0`, `L(U)(x, 0) = 0`. -/
@[simp]
theorem duhamelOp_time_zero (U : ℝ × ℝ → ℝ) (x : ℝ) : duhamelOp U (x, 0) = 0 := by
  simp [duhamelOp_def]

/-- At `t = 0`, `L'(U)(x, 0) = 0`. -/
@[simp]
theorem duhamelDerivOp_time_zero (U : ℝ × ℝ → ℝ) (x : ℝ) : duhamelDerivOp U (x, 0) = 0 := by
  simp [duhamelDerivOp_def]

/-- At `t = 0`, `\overline{L'}(U)(x, 0) = 0`. -/
@[simp]
theorem duhamelConjDerivOp_time_zero (U : ℝ × ℝ → ℝ) (x : ℝ) : duhamelConjDerivOp U (x, 0) = 0 := by
  simp [duhamelConjDerivOp_def]

/-! ### Differentiation under parametric interval integrals -/

private lemma hasDerivAt_integral_fixed_limits {K K₁ : ℝ × ℝ → ℝ}
    (hK : Continuous K) (hK₁ : Continuous K₁)
    (hdiff : ∀ r s : ℝ, HasDerivAt (fun y ↦ K (y, s)) (K₁ (r, s)) r) (r₀ τ : ℝ) :
    HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..τ, K (r, s))
      (∫ s in (0 : ℝ)..τ, K₁ (r₀, s)) r₀ := by
  have hfderiv_eq : ∀ r s : ℝ,
      fderiv ℝ (fun y ↦ K (y, s)) r = K₁ (r, s) • ContinuousLinearMap.id ℝ ℝ := by
    intro r s
    ext
    simp [(hdiff r s).hasFDerivAt.fderiv]
  have h1 : ContinuousOn (Function.uncurry fun r s ↦ K (r, s))
      (Set.univ ×ˢ [[(0 : ℝ), τ]]) :=
    hK.continuousOn
  have h2 : ∀ s ∈ [[(0 : ℝ), τ]], DifferentiableOn ℝ (fun r ↦ K (r, s)) Set.univ :=
    fun s _ ↦ fun r _ ↦ (hdiff r s).differentiableAt.differentiableWithinAt
  have h3 : ContinuousOn (fun p : ℝ × ℝ ↦ fderiv ℝ (fun y ↦ K (y, p.2)) p.1)
      (Set.univ ×ˢ [[(0 : ℝ), τ]]) := by
    have heq : (fun p : ℝ × ℝ ↦ fderiv ℝ (fun y ↦ K (y, p.2)) p.1) =
        fun p ↦ K₁ p • ContinuousLinearMap.id ℝ ℝ :=
      funext fun p ↦ hfderiv_eq p.1 p.2
    rw [heq]
    exact (hK₁.smul continuous_const).continuousOn
  have hF := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
    (μ := volume) (x₀ := r₀) Filter.univ_mem h1 h2 h3
  have hF1 := hF.hasDerivAt
  convert hF1 using 2
  simp_rw [hfderiv_eq, intervalIntegral.integral_smul_const, smul_apply,
    ContinuousLinearMap.coe_id', id_eq, smul_eq_mul, mul_one]

private lemma continuous_param_intervalIntegral_zero {K : ℝ × ℝ → ℝ} (hK : Continuous K) :
    Continuous (fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..p.1, K (p.2, s)) := by
  let Φ : ℝ × ℝ → ℝ := fun p ↦ ∫ s in (0 : ℝ)..p.1, K (p.2, s)
  rw [continuous_iff_continuousAt]
  rintro ⟨τ₀, r₀⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  let rect := Set.Icc (r₀ - 1) (r₀ + 1) ×ˢ Set.Icc (-|τ₀| - 1) (|τ₀| + 1)
  have hK_rect : ContinuousOn K rect := hK.continuousOn
  have hcomp : IsCompact rect := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hK_rect
  let M' := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  let η := ε / (2 * (|τ₀| + 1))
  have hη_pos : 0 < η := div_pos hε (mul_pos two_pos (by linarith [abs_nonneg τ₀]))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp
    (hcomp.uniformContinuousOn_of_continuous hK_rect) η hη_pos
  let δ := min 1 (min δ₁ (ε / (2 * M')))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (lt_min hδ₁_pos (div_pos hε (mul_pos two_pos hM'_pos)))
  refine ⟨δ, hδ_pos, ?_⟩
  rintro ⟨τ, r⟩ hp
  have hτ_dist : |τ - τ₀| < δ := by
    simpa [Prod.dist_eq, Real.dist_eq] using lt_of_le_of_lt (le_max_left _ _) hp
  have hr_dist : |r - r₀| < δ := by
    simpa [Prod.dist_eq, Real.dist_eq] using lt_of_le_of_lt (le_max_right _ _) hp
  have hr_le_one : |r - r₀| ≤ 1 := (hr_dist.trans_le (min_le_left _ _)).le
  have hτ_le_one : |τ - τ₀| ≤ 1 := (hτ_dist.trans_le (min_le_left _ _)).le
  have hsplit : Φ (τ, r) - Φ (τ₀, r) = ∫ s in τ₀..τ, K (r, s) := by
    dsimp [Φ]
    have hi1 : IntervalIntegrable (fun s ↦ K (r, s)) volume 0 τ₀ :=
      (hK.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 τ₀
    have hi2 : IntervalIntegrable (fun s ↦ K (r, s)) volume τ₀ τ :=
      (hK.comp (continuous_const.prodMk continuous_id)).intervalIntegrable τ₀ τ
    linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hbound_int : |Φ (τ, r) - Φ (τ₀, r)| ≤ M' * |τ - τ₀| := by
    rw [hsplit, ← Real.norm_eq_abs]
    have hle : ‖∫ s in τ₀..τ, K (r, s)‖ ≤ M' * |τ - τ₀| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    · exact hle
    have hs_mem : (r, s) ∈ rect := by
      rw [Set.uIoc_eq_union] at hs
      refine ⟨⟨by linarith [(abs_le.mp hr_le_one).1], by linarith [(abs_le.mp hr_le_one).2]⟩, ?_⟩
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · constructor
        · linarith [neg_abs_le τ₀]
        · linarith [(abs_le.mp hτ_le_one).2, le_abs_self τ₀]
      · constructor
        · linarith [(abs_le.mp hτ_le_one).1, neg_abs_le τ₀]
        · linarith [le_abs_self τ₀]
    exact (hM (r, s) hs_mem).trans (le_max_left M 1)
  have h1 : |Φ (τ, r) - Φ (τ₀, r)| < ε / 2 := by
    have hτ_lt : |τ - τ₀| < ε / (2 * M') :=
      hτ_dist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    calc |Φ (τ, r) - Φ (τ₀, r)| ≤ M' * |τ - τ₀| := hbound_int
      _ < M' * (ε / (2 * M')) := mul_lt_mul_of_pos_left hτ_lt hM'_pos
      _ = ε / 2 := by field_simp
  have h2 : |Φ (τ₀, r) - Φ (τ₀, r₀)| < ε / 2 := by
    have hdiff_int : Φ (τ₀, r) - Φ (τ₀, r₀) = ∫ s in (0 : ℝ)..τ₀, (K (r, s) - K (r₀, s)) := by
      dsimp [Φ]
      exact (intervalIntegral.integral_sub
        ((hK.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 τ₀)
        ((hK.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 τ₀)).symm
    rw [hdiff_int, ← Real.norm_eq_abs]
    have hle : ‖∫ s in (0 : ℝ)..τ₀, (K (r, s) - K (r₀, s))‖ ≤ η * |τ₀ - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    · calc ‖∫ s in (0 : ℝ)..τ₀, (K (r, s) - K (r₀, s))‖ ≤ η * |τ₀ - 0| := hle
        _ = η * |τ₀| := by simp
        _ < η * (|τ₀| + 1) := mul_lt_mul_of_pos_left (by linarith) hη_pos
        _ = ε / 2 := by dsimp [η]; field_simp
    have hs_mem : s ∈ Set.Icc (-|τ₀| - 1) (|τ₀| + 1) := by
      rw [Set.uIoc_eq_union] at hs
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by linarith [abs_nonneg τ₀], by linarith [le_abs_self τ₀]⟩
      · exact ⟨by linarith [neg_abs_le τ₀], by linarith [abs_nonneg τ₀]⟩
    have hr1 : (r, s) ∈ rect :=
      ⟨⟨by linarith [(abs_le.mp hr_le_one).1], by linarith [(abs_le.mp hr_le_one).2]⟩, hs_mem⟩
    have hr0 : (r₀, s) ∈ rect :=
      ⟨⟨by linarith, by linarith⟩, hs_mem⟩
    have hdist_pt : dist (r, s) (r₀, s) < δ₁ := by
      have hr_lt : |r - r₀| < δ₁ :=
        hr_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      simpa [Prod.dist_eq, Real.dist_eq] using hr_lt
    exact (hδ₁ (r, s) hr1 (r₀, s) hr0 hdist_pt).le
  change dist (Φ (τ, r)) (Φ (τ₀, r₀)) < ε
  rw [Real.dist_eq]
  calc |Φ (τ, r) - Φ (τ₀, r₀)|
      = |(Φ (τ, r) - Φ (τ₀, r)) + (Φ (τ₀, r) - Φ (τ₀, r₀))| := by ring_nf
    _ ≤ |Φ (τ, r) - Φ (τ₀, r)| + |Φ (τ₀, r) - Φ (τ₀, r₀)| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

private lemma hasDerivAt_integral_zero_to_self {K K₁ : ℝ × ℝ → ℝ}
    (hK : Continuous K) (hK₁ : Continuous K₁)
    (hdiff : ∀ r s : ℝ, HasDerivAt (fun y ↦ K (y, s)) (K₁ (r, s)) r) (t : ℝ) :
    HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..r, K (r, s))
      (K (t, t) + ∫ s in (0 : ℝ)..t, K₁ (t, s)) t := by
  let Φ : ℝ × ℝ → ℝ := fun p ↦ ∫ s in (0 : ℝ)..p.1, K (p.2, s)
  have hP : ContDiffOn ℝ (0 : ℕ) (fun p : ℝ × ℝ ↦ K (p.2, p.1)) Set.univ :=
    contDiffOn_zero.mpr (hK.comp (continuous_snd.prodMk continuous_fst)).continuousOn
  have hQ : ContDiffOn ℝ (0 : ℕ) (fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..p.1, K₁ (p.2, s)) Set.univ :=
    contDiffOn_zero.mpr (continuous_param_intervalIntegral_zero hK₁).continuousOn
  have hΦ_fst : ∀ p ∈ (Set.univ : Set (ℝ × ℝ)),
      HasDerivAt (fun τ ↦ Φ (τ, p.2)) (K (p.2, p.1)) p.1 := fun p _ ↦
    ((hK.comp (continuous_const.prodMk continuous_id)).integral_hasStrictDerivAt 0
      p.1).hasDerivAt
  have hΦ_snd : ∀ p ∈ (Set.univ : Set (ℝ × ℝ)),
      HasDerivAt (fun r ↦ Φ (p.1, r)) (∫ s in (0 : ℝ)..p.1, K₁ (p.2, s)) p.2 := fun p _ ↦
    hasDerivAt_integral_fixed_limits hK hK₁ hdiff p.2 p.1
  have hΦ_c1 : ContDiff ℝ 1 Φ :=
    contDiffOn_univ.mp (TauCeti.PDE.contDiffOn_succ_of_hasDerivAt_slices_banach
      isOpen_univ hP hQ hΦ_fst hΦ_snd)
  let diag : ℝ → ℝ × ℝ := fun r ↦ (r, r)
  have hΦ_fderiv : HasFDerivAt Φ (fderiv ℝ Φ (diag t)) (diag t) :=
    (hΦ_c1.differentiable one_ne_zero (t, t)).hasFDerivAt
  have hdiag : HasDerivAt diag ((1 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_id t)
  have hcomp := hΦ_fderiv.comp_hasDerivAt t hdiag
  have hp1 : partialFst Φ (t, t) = K (t, t) := (hΦ_fst (t, t) trivial).deriv
  have hp2 : partialSnd Φ (t, t) = ∫ s in (0 : ℝ)..t, K₁ (t, s) :=
    (hΦ_snd (t, t) trivial).deriv
  have heq : fderiv ℝ Φ (t, t) (1, 1) = K (t, t) + ∫ s in (0 : ℝ)..t, K₁ (t, s) := by
    have hsplit : ((1 : ℝ), (1 : ℝ)) = (1, 0) + (0, 1) := by simp
    rw [hsplit, map_add, ← hΦ_fderiv.partialFst_eq, ← hΦ_fderiv.partialSnd_eq, hp1, hp2]
  rwa [heq] at hcomp

/-- Continuity of `L'(U)` when `U` is continuous on `ℝ × ℝ`. -/
theorem continuous_duhamelDerivOp {U : ℝ × ℝ → ℝ} (hU : Continuous U) :
    Continuous (duhamelDerivOp U) := by
  have heq : duhamelDerivOp U = fun p : ℝ × ℝ ↦
      (1 / 2 : ℝ) * (∫ s in (0 : ℝ)..p.2, U (p.1 + p.2 - s, s)) +
        (1 / 2 : ℝ) * (∫ s in (0 : ℝ)..p.2, U (p.1 - p.2 + s, s)) := by
    ext p
    simp only [duhamelDerivOp_def]
    have hi1 : IntervalIntegrable (fun s ↦ U (p.1 + p.2 - s, s)) volume 0 p.2 :=
      (hU.comp ((continuous_const.sub continuous_id).prodMk continuous_id)).intervalIntegrable 0 p.2
    have hi2 : IntervalIntegrable (fun s ↦ U (p.1 - p.2 + s, s)) volume 0 p.2 :=
      (hU.comp ((continuous_const.add continuous_id).prodMk continuous_id)).intervalIntegrable 0 p.2
    rw [intervalIntegral.integral_add hi1 hi2]
    ring
  rw [heq]
  let Φ : ℝ × ℝ → ℝ := fun z ↦ ∫ s in (0 : ℝ)..z.1, U (z.2 - s, s)
  let Ψ : ℝ × ℝ → ℝ := fun z ↦ ∫ s in (0 : ℝ)..z.1, U (z.2 + s, s)
  have hΦ : Continuous Φ := continuous_param_intervalIntegral_zero
    (hU.comp ((continuous_fst.sub continuous_snd).prodMk continuous_snd))
  have hΨ : Continuous Ψ := continuous_param_intervalIntegral_zero
    (hU.comp ((continuous_fst.add continuous_snd).prodMk continuous_snd))
  exact (continuous_const.mul
      (hΦ.comp (continuous_snd.prodMk (continuous_fst.add continuous_snd)))).add
    (continuous_const.mul
      (hΨ.comp (continuous_snd.prodMk (continuous_fst.sub continuous_snd))))

/-- Continuity of `\overline{L'}(U)` when `U` is continuous on `ℝ × ℝ`. -/
theorem continuous_duhamelConjDerivOp {U : ℝ × ℝ → ℝ} (hU : Continuous U) :
    Continuous (duhamelConjDerivOp U) := by
  have heq : duhamelConjDerivOp U = fun p : ℝ × ℝ ↦
      (1 / 2 : ℝ) * (∫ s in (0 : ℝ)..p.2, U (p.1 + p.2 - s, s)) -
        (1 / 2 : ℝ) * (∫ s in (0 : ℝ)..p.2, U (p.1 - p.2 + s, s)) := by
    ext p
    simp only [duhamelConjDerivOp_def]
    have hi1 : IntervalIntegrable (fun s ↦ U (p.1 + p.2 - s, s)) volume 0 p.2 :=
      (hU.comp ((continuous_const.sub continuous_id).prodMk continuous_id)).intervalIntegrable 0 p.2
    have hi2 : IntervalIntegrable (fun s ↦ U (p.1 - p.2 + s, s)) volume 0 p.2 :=
      (hU.comp ((continuous_const.add continuous_id).prodMk continuous_id)).intervalIntegrable 0 p.2
    rw [intervalIntegral.integral_sub hi1 hi2]
    ring
  rw [heq]
  let Φ : ℝ × ℝ → ℝ := fun z ↦ ∫ s in (0 : ℝ)..z.1, U (z.2 - s, s)
  let Ψ : ℝ × ℝ → ℝ := fun z ↦ ∫ s in (0 : ℝ)..z.1, U (z.2 + s, s)
  have hΦ : Continuous Φ := continuous_param_intervalIntegral_zero
    (hU.comp ((continuous_fst.sub continuous_snd).prodMk continuous_snd))
  have hΨ : Continuous Ψ := continuous_param_intervalIntegral_zero
    (hU.comp ((continuous_fst.add continuous_snd).prodMk continuous_snd))
  exact (continuous_const.mul
      (hΦ.comp (continuous_snd.prodMk (continuous_fst.add continuous_snd)))).sub
    (continuous_const.mul
      (hΨ.comp (continuous_snd.prodMk (continuous_fst.sub continuous_snd))))

/-- Horizontal `HasDerivAt` for `L(U)`. -/
theorem hasDerivAt_duhamelOp_fst {U : ℝ × ℝ → ℝ} (hU : Continuous U) (p : ℝ × ℝ) :
    HasDerivAt (fun x ↦ duhamelOp U (x, p.2)) (duhamelConjDerivOp U p) p.1 := by
  let K : ℝ × ℝ → ℝ := fun q ↦ ∫ y in q.1 - p.2 + q.2..q.1 + p.2 - q.2, U (y, q.2)
  let K₁ : ℝ × ℝ → ℝ := fun q ↦ U (q.1 + p.2 - q.2, q.2) - U (q.1 - p.2 + q.2, q.2)
  have hK : Continuous K := by
    let J : ℝ × ℝ → ℝ := fun z ↦ ∫ y in (0 : ℝ)..z.1, U (y, z.2)
    have hJ : Continuous J :=
      continuous_param_intervalIntegral_zero (hU.comp (continuous_snd.prodMk continuous_fst))
    have heq : K = fun q ↦ J (q.1 + p.2 - q.2, q.2) - J (q.1 - p.2 + q.2, q.2) := by
      ext q
      dsimp [K, J]
      have hi1 : IntervalIntegrable (fun y ↦ U (y, q.2)) volume 0 (q.1 - p.2 + q.2) :=
        (hU.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun y ↦ U (y, q.2)) volume 0 (q.1 + p.2 - q.2) :=
        (hU.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
      exact (intervalIntegral.integral_interval_sub_left hi2 hi1).symm
    rw [heq]
    exact (hJ.comp (((continuous_fst.add continuous_const).sub continuous_snd).prodMk
      continuous_snd)).sub
      (hJ.comp (((continuous_fst.sub continuous_const).add continuous_snd).prodMk
        continuous_snd))
  have hK₁ : Continuous K₁ :=
    (hU.comp (((continuous_fst.add continuous_const).sub continuous_snd).prodMk
      continuous_snd)).sub
      (hU.comp (((continuous_fst.sub continuous_const).add continuous_snd).prodMk
        continuous_snd))
  have hdiff : ∀ r s : ℝ, HasDerivAt (fun y ↦ K (y, s)) (K₁ (r, s)) r := fun r s ↦ by
    have hUs : Continuous (fun y ↦ U (y, s)) := hU.comp (continuous_id.prodMk continuous_const)
    have hint_eq : (fun y ↦ K (y, s)) =
        fun y ↦ (∫ z in (0 : ℝ)..y + p.2 - s, U (z, s)) -
          ∫ z in (0 : ℝ)..y - p.2 + s, U (z, s) := by
      ext y; dsimp [K]
      exact (intervalIntegral.integral_interval_sub_left
        (hUs.intervalIntegrable _ _) (hUs.intervalIntegrable _ _)).symm
    rw [hint_eq]
    have hd1 := (hUs.integral_hasStrictDerivAt 0 (r + p.2 - s)).hasDerivAt.comp r
      (((hasDerivAt_id r).add_const p.2).sub_const s)
    have hd2 := (hUs.integral_hasStrictDerivAt 0 (r - p.2 + s)).hasDerivAt.comp r
      (((hasDerivAt_id r).sub_const p.2).add_const s)
    convert hd1.sub hd2 using 1
    · ext y; simp only [Pi.sub_apply, Function.comp_apply, id_eq]
    · dsimp [K₁]; ring
  exact (hasDerivAt_integral_fixed_limits hK hK₁ hdiff p.1 p.2).const_mul (1 / 2 : ℝ)

/-- Vertical `HasDerivAt` for `L(U)`. -/
theorem hasDerivAt_duhamelOp_snd {U : ℝ × ℝ → ℝ} (hU : Continuous U) (p : ℝ × ℝ) :
    HasDerivAt (fun t ↦ duhamelOp U (p.1, t)) (duhamelDerivOp U p) p.2 := by
  let K : ℝ × ℝ → ℝ := fun q ↦ ∫ y in p.1 - q.1 + q.2..p.1 + q.1 - q.2, U (y, q.2)
  let K₁ : ℝ × ℝ → ℝ := fun q ↦ U (p.1 + q.1 - q.2, q.2) + U (p.1 - q.1 + q.2, q.2)
  have hK : Continuous K := by
    let J : ℝ × ℝ → ℝ := fun z ↦ ∫ y in (0 : ℝ)..z.1, U (y, z.2)
    have hJ : Continuous J :=
      continuous_param_intervalIntegral_zero (hU.comp (continuous_snd.prodMk continuous_fst))
    have heq : K = fun q ↦ J (p.1 + q.1 - q.2, q.2) - J (p.1 - q.1 + q.2, q.2) := by
      ext q; dsimp [K, J]
      have hi1 : IntervalIntegrable (fun y ↦ U (y, q.2)) volume 0 (p.1 - q.1 + q.2) :=
        (hU.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun y ↦ U (y, q.2)) volume 0 (p.1 + q.1 - q.2) :=
        (hU.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
      exact (intervalIntegral.integral_interval_sub_left hi2 hi1).symm
    rw [heq]
    exact (hJ.comp (((continuous_const.add continuous_fst).sub continuous_snd).prodMk
      continuous_snd)).sub
      (hJ.comp (((continuous_const.sub continuous_fst).add continuous_snd).prodMk
        continuous_snd))
  have hK₁ : Continuous K₁ :=
    (hU.comp (((continuous_const.add continuous_fst).sub continuous_snd).prodMk
      continuous_snd)).add
      (hU.comp (((continuous_const.sub continuous_fst).add continuous_snd).prodMk
        continuous_snd))
  have hdiff : ∀ r s : ℝ, HasDerivAt (fun τ ↦ K (τ, s)) (K₁ (r, s)) r := fun r s ↦ by
    have hUs : Continuous (fun y ↦ U (y, s)) := hU.comp (continuous_id.prodMk continuous_const)
    have hint_eq : (fun τ ↦ K (τ, s)) =
        fun τ ↦ (∫ z in (0 : ℝ)..p.1 + τ - s, U (z, s)) -
          ∫ z in (0 : ℝ)..p.1 - τ + s, U (z, s) := by
      ext τ; dsimp [K]
      exact (intervalIntegral.integral_interval_sub_left
        (hUs.intervalIntegrable _ _) (hUs.intervalIntegrable _ _)).symm
    rw [hint_eq]
    have hd1 := (hUs.integral_hasStrictDerivAt 0 (p.1 + r - s)).hasDerivAt.comp r
      (((hasDerivAt_id r).const_add p.1).sub_const s)
    have hd2 := (hUs.integral_hasStrictDerivAt 0 (p.1 - r + s)).hasDerivAt.comp r
      (((hasDerivAt_id r).const_sub p.1).add_const s)
    convert hd1.sub hd2 using 1
    · ext τ; simp only [Pi.sub_apply, Function.comp_apply, id_eq]
    · dsimp [K₁]; ring
  have hd := (hasDerivAt_integral_zero_to_self hK hK₁ hdiff p.2).const_mul (1 / 2 : ℝ)
  have hKtt : K (p.2, p.2) = 0 := by
    dsimp [K]
    have h1 : p.1 - p.2 + p.2 = p.1 := by ring
    have h2 : p.1 + p.2 - p.2 = p.1 := by ring
    rw [h1, h2, intervalIntegral.integral_same]
  rw [hKtt, zero_add] at hd
  convert hd using 1
  · rfl
  · rw [duhamelDerivOp_def]

/-- Space derivative of `L(U)`: `∂_x L(U)(x, t) = \overline{L'}(U)(x, t)` for continuous `U`. -/
theorem partialFst_duhamelOp {U : ℝ × ℝ → ℝ} (hU : Continuous U) (p : ℝ × ℝ) :
    partialFst (duhamelOp U) p = duhamelConjDerivOp U p :=
  (hasDerivAt_duhamelOp_fst hU p).deriv

/-- Time derivative of `L(U)`: `∂_t L(U)(x, t) = L'(U)(x, t)` for continuous `U`. -/
theorem partialSnd_duhamelOp {U : ℝ × ℝ → ℝ} (hU : Continuous U) (p : ℝ × ℝ) :
    partialSnd (duhamelOp U) p = duhamelDerivOp U p :=
  (hasDerivAt_duhamelOp_snd hU p).deriv

private lemma continuous_partialFst_of_contDiff {U : ℝ × ℝ → ℝ} (hU : ContDiff ℝ 1 U) :
    Continuous (partialFst U) := by
  have hU' : ContDiffOn ℝ ((0 : ℕ∞) + 1) U Set.univ := by simpa using contDiffOn_univ.mpr hU
  exact (contDiffOn_univ.mp (hU'.partialFst isOpen_univ)).continuous

/-- Horizontal `HasDerivAt` for `L'(U)`. -/
theorem hasDerivAt_duhamelDerivOp_fst {U : ℝ × ℝ → ℝ} (hU : ContDiff ℝ 1 U) (p : ℝ × ℝ) :
    HasDerivAt (fun x ↦ duhamelDerivOp U (x, p.2)) (duhamelDerivOp (partialFst U) p) p.1 := by
  have hU_cont : Continuous U := hU.continuous
  have hUx_cont : Continuous (partialFst U) := continuous_partialFst_of_contDiff hU
  let K : ℝ × ℝ → ℝ := fun q ↦ U (q.1 + p.2 - q.2, q.2) + U (q.1 - p.2 + q.2, q.2)
  let K₁ : ℝ × ℝ → ℝ := fun q ↦
    partialFst U (q.1 + p.2 - q.2, q.2) + partialFst U (q.1 - p.2 + q.2, q.2)
  have hK : Continuous K :=
    (hU_cont.comp (((continuous_fst.add continuous_const).sub continuous_snd).prodMk
      continuous_snd)).add
      (hU_cont.comp (((continuous_fst.sub continuous_const).add continuous_snd).prodMk
        continuous_snd))
  have hK₁ : Continuous K₁ :=
    (hUx_cont.comp (((continuous_fst.add continuous_const).sub continuous_snd).prodMk
      continuous_snd)).add
      (hUx_cont.comp (((continuous_fst.sub continuous_const).add continuous_snd).prodMk
        continuous_snd))
  have hdiff : ∀ r s : ℝ, HasDerivAt (fun y ↦ K (y, s)) (K₁ (r, s)) r := fun r s ↦ by
    have hd1 := (hU.differentiable one_ne_zero (r + p.2 - s, s)).hasFDerivAt.hasDerivAt_fst
    have hd2 := (hU.differentiable one_ne_zero (r - p.2 + s, s)).hasFDerivAt.hasDerivAt_fst
    have hU1 := hd1.comp r (((hasDerivAt_id r).add_const p.2).sub_const s)
    have hU2 := hd2.comp r (((hasDerivAt_id r).sub_const p.2).add_const s)
    convert hU1.add hU2 using 1
    · ext y; simp only [K, Pi.add_apply, Function.comp_apply, id_eq]
    · dsimp [K₁]; rw [partialFst_def, partialFst_def, hd1.deriv, hd2.deriv]; ring
  exact (hasDerivAt_integral_fixed_limits hK hK₁ hdiff p.1 p.2).const_mul (1 / 2 : ℝ)

/-- Vertical `HasDerivAt` for `L'(U)`. -/
theorem hasDerivAt_duhamelDerivOp_snd {U : ℝ × ℝ → ℝ} (hU : ContDiff ℝ 1 U) (p : ℝ × ℝ) :
    HasDerivAt (fun t ↦ duhamelDerivOp U (p.1, t))
      (U p + duhamelConjDerivOp (partialFst U) p) p.2 := by
  have hU_cont : Continuous U := hU.continuous
  have hUx_cont : Continuous (partialFst U) := continuous_partialFst_of_contDiff hU
  let K : ℝ × ℝ → ℝ := fun q ↦ U (p.1 + q.1 - q.2, q.2) + U (p.1 - q.1 + q.2, q.2)
  let K₁ : ℝ × ℝ → ℝ := fun q ↦
    partialFst U (p.1 + q.1 - q.2, q.2) - partialFst U (p.1 - q.1 + q.2, q.2)
  have hK : Continuous K :=
    (hU_cont.comp (((continuous_const.add continuous_fst).sub continuous_snd).prodMk
      continuous_snd)).add
      (hU_cont.comp (((continuous_const.sub continuous_fst).add continuous_snd).prodMk
        continuous_snd))
  have hK₁ : Continuous K₁ :=
    (hUx_cont.comp (((continuous_const.add continuous_fst).sub continuous_snd).prodMk
      continuous_snd)).sub
      (hUx_cont.comp (((continuous_const.sub continuous_fst).add continuous_snd).prodMk
        continuous_snd))
  have hdiff : ∀ r s : ℝ, HasDerivAt (fun τ ↦ K (τ, s)) (K₁ (r, s)) r := fun r s ↦ by
    have hd1 := (hU.differentiable one_ne_zero (p.1 + r - s, s)).hasFDerivAt.hasDerivAt_fst
    have hd2 := (hU.differentiable one_ne_zero (p.1 - r + s, s)).hasFDerivAt.hasDerivAt_fst
    have hU1 := hd1.comp r (((hasDerivAt_id r).const_add p.1).sub_const s)
    have hU2 := hd2.comp r (((hasDerivAt_id r).const_sub p.1).add_const s)
    convert hU1.add hU2 using 1
    · ext τ; simp only [K, Pi.add_apply, Function.comp_apply, id_eq]
    · dsimp [K₁]; rw [partialFst_def, partialFst_def, hd1.deriv, hd2.deriv]; ring
  have hd := (hasDerivAt_integral_zero_to_self hK hK₁ hdiff p.2).const_mul (1 / 2 : ℝ)
  have hKtt : K (p.2, p.2) = 2 * U p := by
    dsimp [K]
    have h1 : p.1 + p.2 - p.2 = p.1 := by ring
    have h2 : p.1 - p.2 + p.2 = p.1 := by ring
    rw [h1, h2]; ring
  rw [hKtt] at hd
  convert hd using 1
  · rfl
  · rw [duhamelConjDerivOp_def]; ring

/-- Space derivative of `L'(U)`: `∂_x L'(U)(x, t) = L'(∂_x U)(x, t)` for `U ∈ C^1`. -/
theorem partialFst_duhamelDerivOp {U : ℝ × ℝ → ℝ} (hU : ContDiff ℝ 1 U) (p : ℝ × ℝ) :
    partialFst (duhamelDerivOp U) p = duhamelDerivOp (partialFst U) p :=
  (hasDerivAt_duhamelDerivOp_fst hU p).deriv

/-- Time derivative of `L'(U)`: `∂_t L'(U)(x, t) = U(x, t) + \overline{L'}(∂_x U)(x, t)`
for `U ∈ C^1`. -/
theorem partialSnd_duhamelDerivOp {U : ℝ × ℝ → ℝ} (hU : ContDiff ℝ 1 U) (p : ℝ × ℝ) :
    partialSnd (duhamelDerivOp U) p = U p + duhamelConjDerivOp (partialFst U) p :=
  (hasDerivAt_duhamelDerivOp_snd hU p).deriv

/-- Horizontal `HasDerivAt` for `\overline{L'}(U)`. -/
theorem hasDerivAt_duhamelConjDerivOp_fst {U : ℝ × ℝ → ℝ} (hU : ContDiff ℝ 1 U) (p : ℝ × ℝ) :
    HasDerivAt (fun x ↦ duhamelConjDerivOp U (x, p.2))
      (duhamelConjDerivOp (partialFst U) p) p.1 := by
  have hU_cont : Continuous U := hU.continuous
  have hUx_cont : Continuous (partialFst U) := continuous_partialFst_of_contDiff hU
  let K : ℝ × ℝ → ℝ := fun q ↦ U (q.1 + p.2 - q.2, q.2) - U (q.1 - p.2 + q.2, q.2)
  let K₁ : ℝ × ℝ → ℝ := fun q ↦
    partialFst U (q.1 + p.2 - q.2, q.2) - partialFst U (q.1 - p.2 + q.2, q.2)
  have hK : Continuous K :=
    (hU_cont.comp (((continuous_fst.add continuous_const).sub continuous_snd).prodMk
      continuous_snd)).sub
      (hU_cont.comp (((continuous_fst.sub continuous_const).add continuous_snd).prodMk
        continuous_snd))
  have hK₁ : Continuous K₁ :=
    (hUx_cont.comp (((continuous_fst.add continuous_const).sub continuous_snd).prodMk
      continuous_snd)).sub
      (hUx_cont.comp (((continuous_fst.sub continuous_const).add continuous_snd).prodMk
        continuous_snd))
  have hdiff : ∀ r s : ℝ, HasDerivAt (fun y ↦ K (y, s)) (K₁ (r, s)) r := fun r s ↦ by
    have hd1 := (hU.differentiable one_ne_zero (r + p.2 - s, s)).hasFDerivAt.hasDerivAt_fst
    have hd2 := (hU.differentiable one_ne_zero (r - p.2 + s, s)).hasFDerivAt.hasDerivAt_fst
    have hU1 := hd1.comp r (((hasDerivAt_id r).add_const p.2).sub_const s)
    have hU2 := hd2.comp r (((hasDerivAt_id r).sub_const p.2).add_const s)
    convert hU1.sub hU2 using 1
    · ext y; simp only [K, Pi.sub_apply, Function.comp_apply, id_eq]
    · dsimp [K₁]; rw [partialFst_def, partialFst_def, hd1.deriv, hd2.deriv]; ring
  exact (hasDerivAt_integral_fixed_limits hK hK₁ hdiff p.1 p.2).const_mul (1 / 2 : ℝ)

/-- Vertical `HasDerivAt` for `\overline{L'}(U)`. -/
theorem hasDerivAt_duhamelConjDerivOp_snd {U : ℝ × ℝ → ℝ} (hU : ContDiff ℝ 1 U) (p : ℝ × ℝ) :
    HasDerivAt (fun t ↦ duhamelConjDerivOp U (p.1, t))
      (duhamelDerivOp (partialFst U) p) p.2 := by
  have hU_cont : Continuous U := hU.continuous
  have hUx_cont : Continuous (partialFst U) := continuous_partialFst_of_contDiff hU
  let K : ℝ × ℝ → ℝ := fun q ↦ U (p.1 + q.1 - q.2, q.2) - U (p.1 - q.1 + q.2, q.2)
  let K₁ : ℝ × ℝ → ℝ := fun q ↦
    partialFst U (p.1 + q.1 - q.2, q.2) + partialFst U (p.1 - q.1 + q.2, q.2)
  have hK : Continuous K :=
    (hU_cont.comp (((continuous_const.add continuous_fst).sub continuous_snd).prodMk
      continuous_snd)).sub
      (hU_cont.comp (((continuous_const.sub continuous_fst).add continuous_snd).prodMk
        continuous_snd))
  have hK₁ : Continuous K₁ :=
    (hUx_cont.comp (((continuous_const.add continuous_fst).sub continuous_snd).prodMk
      continuous_snd)).add
      (hUx_cont.comp (((continuous_const.sub continuous_fst).add continuous_snd).prodMk
        continuous_snd))
  have hdiff : ∀ r s : ℝ, HasDerivAt (fun τ ↦ K (τ, s)) (K₁ (r, s)) r := fun r s ↦ by
    have hd1 := (hU.differentiable one_ne_zero (p.1 + r - s, s)).hasFDerivAt.hasDerivAt_fst
    have hd2 := (hU.differentiable one_ne_zero (p.1 - r + s, s)).hasFDerivAt.hasDerivAt_fst
    have hU1 := hd1.comp r (((hasDerivAt_id r).const_add p.1).sub_const s)
    have hU2 := hd2.comp r (((hasDerivAt_id r).const_sub p.1).add_const s)
    convert hU1.sub hU2 using 1
    · ext τ; simp only [K, Pi.sub_apply, Function.comp_apply, id_eq]
    · dsimp [K₁]; rw [partialFst_def, partialFst_def, hd1.deriv, hd2.deriv]; ring
  have hd := (hasDerivAt_integral_zero_to_self hK hK₁ hdiff p.2).const_mul (1 / 2 : ℝ)
  have hKtt : K (p.2, p.2) = 0 := by
    dsimp [K]
    have h1 : p.1 + p.2 - p.2 = p.1 := by ring
    have h2 : p.1 - p.2 + p.2 = p.1 := by ring
    rw [h1, h2, sub_self]
  rw [hKtt, zero_add] at hd
  convert hd using 1
  · rfl
  · rw [duhamelDerivOp_def]

/-- Space derivative of `\overline{L'}(U)`:
`∂_x \overline{L'}(U)(x, t) = \overline{L'}(∂_x U)(x, t)` for `U ∈ C^1`. -/
theorem partialFst_duhamelConjDerivOp {U : ℝ × ℝ → ℝ} (hU : ContDiff ℝ 1 U) (p : ℝ × ℝ) :
    partialFst (duhamelConjDerivOp U) p = duhamelConjDerivOp (partialFst U) p :=
  (hasDerivAt_duhamelConjDerivOp_fst hU p).deriv

/-- Time derivative of `\overline{L'}(U)`:
`∂_t \overline{L'}(U)(x, t) = L'(∂_x U)(x, t)` for `U ∈ C^1`. -/
theorem partialSnd_duhamelConjDerivOp {U : ℝ × ℝ → ℝ} (hU : ContDiff ℝ 1 U) (p : ℝ × ℝ) :
    partialSnd (duhamelConjDerivOp U) p = duhamelDerivOp (partialFst U) p :=
  (hasDerivAt_duhamelConjDerivOp_snd hU p).deriv

/-- `C^1` regularity of `L'(U)` when `U ∈ C^1(ℝ × ℝ)`. -/
theorem contDiff_duhamelDerivOp {U : ℝ × ℝ → ℝ} (hU : ContDiff ℝ 1 U) :
    ContDiff ℝ 1 (duhamelDerivOp U) := by
  have hUx_cont : Continuous (partialFst U) := continuous_partialFst_of_contDiff hU
  refine contDiffOn_univ.mp (TauCeti.PDE.contDiffOn_succ_of_hasDerivAt_slices_banach
    isOpen_univ (contDiffOn_zero.mpr (continuous_duhamelDerivOp hUx_cont).continuousOn)
    (contDiffOn_zero.mpr (hU.continuous.add (continuous_duhamelConjDerivOp hUx_cont)).continuousOn)
    (fun p _ ↦ hasDerivAt_duhamelDerivOp_fst hU p)
    (fun p _ ↦ hasDerivAt_duhamelDerivOp_snd hU p))

/-- `C^1` regularity of `\overline{L'}(U)` when `U ∈ C^1(ℝ × ℝ)`. -/
theorem contDiff_duhamelConjDerivOp {U : ℝ × ℝ → ℝ} (hU : ContDiff ℝ 1 U) :
    ContDiff ℝ 1 (duhamelConjDerivOp U) := by
  have hUx_cont : Continuous (partialFst U) := continuous_partialFst_of_contDiff hU
  refine contDiffOn_univ.mp (TauCeti.PDE.contDiffOn_succ_of_hasDerivAt_slices_banach
    isOpen_univ (contDiffOn_zero.mpr (continuous_duhamelConjDerivOp hUx_cont).continuousOn)
    (contDiffOn_zero.mpr (continuous_duhamelDerivOp hUx_cont).continuousOn)
    (fun p _ ↦ hasDerivAt_duhamelConjDerivOp_fst hU p)
    (fun p _ ↦ hasDerivAt_duhamelConjDerivOp_snd hU p))

/-- `C^2` regularity of `L(U)` when `U ∈ C^1(ℝ × ℝ)`. -/
theorem contDiff_duhamelOp {U : ℝ × ℝ → ℝ} (hU : ContDiff ℝ 1 U) :
    ContDiff ℝ 2 (duhamelOp U) := by
  have h1 : (1 : WithTop ℕ∞) + 1 = 2 := one_add_one_eq_two
  rw [← h1]
  refine contDiffOn_univ.mp (TauCeti.PDE.contDiffOn_succ_of_hasDerivAt_slices_banach
    isOpen_univ (contDiffOn_univ.mpr (contDiff_duhamelConjDerivOp hU))
    (contDiffOn_univ.mpr (contDiff_duhamelDerivOp hU))
    (fun p _ ↦ hasDerivAt_duhamelOp_fst hU.continuous p)
    (fun p _ ↦ hasDerivAt_duhamelOp_snd hU.continuous p))

/-- Inhomogeneous wave equation: `∂_t^2 L(U) - ∂_x^2 L(U) = U` everywhere for `U ∈ C^1(ℝ × ℝ)`. -/
theorem partialSnd_partialSnd_sub_partialFst_partialFst_duhamelOp {U : ℝ × ℝ → ℝ}
    (hU : ContDiff ℝ 1 U) (p : ℝ × ℝ) :
    partialSnd (partialSnd (duhamelOp U)) p - partialFst (partialFst (duhamelOp U)) p = U p := by
  have h1 : partialSnd (duhamelOp U) = duhamelDerivOp U :=
    funext fun q ↦ partialSnd_duhamelOp hU.continuous q
  have h2 : partialFst (duhamelOp U) = duhamelConjDerivOp U :=
    funext fun q ↦ partialFst_duhamelOp hU.continuous q
  rw [h1, h2, partialSnd_duhamelDerivOp hU p, partialFst_duhamelConjDerivOp hU p,
    add_sub_cancel_right]

end Papers.arxiv_2409_06378
