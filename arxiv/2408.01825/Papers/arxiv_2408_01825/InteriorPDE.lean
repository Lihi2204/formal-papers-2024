module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manfred Marvin Marchione, Enzo Orsingher,
   "On a planar random motion with asymptotically correlated components", arXiv:2408.01825,
   https://arxiv.org/abs/2408.01825. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.LinearCombination

/-!
# Section 2 Forward Kolmogorov System and Fourth-Order Hyperbolic PDE

Formalization of the first-order directional PDE system and its elimination
to the fourth-order hyperbolic PDE in Section 2 of Marchione and Orsingher,
*On a planar random motion with asymptotically correlated components* (`arXiv:2408.01825`):

* Coordinate partial derivatives `partialX`, `partialY`, `partialT`, bivariate Laplacian
  `laplacianXY`, and damped time-derivative iterates `dampDtIter`;
* Equivalence between the first-order forward Kolmogorov system for the
  directional densities `f_0, f_1, f_2, f_3` and the fourth-order hyperbolic PDE for `f = f_0 +
  f_1 + f_2 + f_3`.

## Main declarations

* `Papers.arxiv_2408_01825.partialX`, `Papers.arxiv_2408_01825.partialY`,
  `Papers.arxiv_2408_01825.partialT`, `Papers.arxiv_2408_01825.laplacianXY`:
  coordinate partial derivatives and bivariate Laplacian on `ℝ × ℝ × ℝ`.
* `Papers.arxiv_2408_01825.SatisfiesDirSystem`: first-order PDE system.
* `Papers.arxiv_2408_01825.dampDt`, `Papers.arxiv_2408_01825.dampDtIter`,
  `Papers.arxiv_2408_01825.fourthOrderPdeOp`,
  `Papers.arxiv_2408_01825.satisfiesDirSystem_imp_fourthOrderPde`: elimination from
  `\label{fsystem}` to `\label{fourthpde}`.

## Source correspondence

* `MarchioneOrsingher_-_Arxiv.tex` (`arXiv:2408.01825`, Section 2):
  - Eq. `\label{fsystem}`: `SatisfiesDirSystem`.
  - Eq. `\label{fourthpde}`: `fourthOrderPdeOp`, `satisfiesDirSystem_imp_fourthOrderPde`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace Papers.arxiv_2408_01825

/-! ### 1. Coordinate partial derivatives and first-order system -/

/-- Partial derivative with respect to `x` of a scalar field `(x, y, t) ↦ u (x, y, t)`. -/
def partialX (u : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  deriv (fun x ↦ u (x, p.2.1, p.2.2)) p.1

/-- Definitional unfolding of `partialX`. -/
theorem partialX_def (u : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    partialX u p = deriv (fun x ↦ u (x, p.2.1, p.2.2)) p.1 := rfl

/-- Partial derivative with respect to `y` of a scalar field `(x, y, t) ↦ u (x, y, t)`. -/
def partialY (u : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  deriv (fun y ↦ u (p.1, y, p.2.2)) p.2.1

/-- Definitional unfolding of `partialY`. -/
theorem partialY_def (u : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    partialY u p = deriv (fun y ↦ u (p.1, y, p.2.2)) p.2.1 := rfl

/-- Partial derivative with respect to `t` of a scalar field `(x, y, t) ↦ u (x, y, t)`. -/
def partialT (u : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  deriv (fun t ↦ u (p.1, p.2.1, t)) p.2.2

/-- Definitional unfolding of `partialT`. -/
theorem partialT_def (u : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    partialT u p = deriv (fun t ↦ u (p.1, p.2.1, t)) p.2.2 := rfl

/-- Bivariate Laplacian `Δ u = ∂²u/∂x² + ∂²u/∂y²`. -/
def laplacianXY (u : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  partialX (partialX u) p + partialY (partialY u) p

/-- Definitional unfolding of `laplacianXY`. -/
theorem laplacianXY_def (u : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    laplacianXY u p = partialX (partialX u) p + partialY (partialY u) p := rfl

private lemma hasDerivAt_partialX {u : ℝ × ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u) (p : ℝ × ℝ × ℝ) :
    HasDerivAt (fun x ↦ u (x, p.2.1, p.2.2)) (partialX u p) p.1 := by
  have hpath : ContDiff ℝ 1 (fun x : ℝ ↦ (x, p.2.1, p.2.2)) :=
    contDiff_id.prodMk (contDiff_const.prodMk contDiff_const)
  exact ((hu.comp hpath).differentiable one_ne_zero).differentiableAt.hasDerivAt

private lemma hasDerivAt_partialY {u : ℝ × ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u) (p : ℝ × ℝ × ℝ) :
    HasDerivAt (fun y : ℝ ↦ u (p.1, y, p.2.2)) (partialY u p) p.2.1 := by
  have hpath : ContDiff ℝ 1 (fun y : ℝ ↦ (p.1, y, p.2.2)) :=
    contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)
  exact ((hu.comp hpath).differentiable one_ne_zero).differentiableAt.hasDerivAt

private lemma hasDerivAt_partialT {u : ℝ × ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u) (p : ℝ × ℝ × ℝ) :
    HasDerivAt (fun t : ℝ ↦ u (p.1, p.2.1, t)) (partialT u p) p.2.2 := by
  have hpath : ContDiff ℝ 1 (fun t : ℝ ↦ (p.1, p.2.1, t)) :=
    contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)
  exact ((hu.comp hpath).differentiable one_ne_zero).differentiableAt.hasDerivAt

private lemma contDiff_partialX (n : ℕ∞ω) {u : ℝ × ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ (n + 1) u) : ContDiff ℝ n (partialX u) := by
  have heq : partialX u = fun p ↦ fderiv ℝ u p (1, 0, 0) := by
    ext p
    have hpath : HasDerivAt (fun x : ℝ ↦ (x, p.2.1, p.2.2)) (1, 0, 0) p.1 :=
      (hasDerivAt_id p.1).prodMk
        ((hasDerivAt_const p.1 p.2.1).prodMk (hasDerivAt_const p.1 p.2.2))
    exact (((hu.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt
      p.1 hpath).deriv
  rw [heq]
  exact ((hu.fderiv_right le_rfl).clm_apply contDiff_const)

private lemma contDiff_partialY (n : ℕ∞ω) {u : ℝ × ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ (n + 1) u) : ContDiff ℝ n (partialY u) := by
  have heq : partialY u = fun p ↦ fderiv ℝ u p (0, 1, 0) := by
    ext p
    have hpath : HasDerivAt (fun y : ℝ ↦ (p.1, y, p.2.2)) (0, 1, 0) p.2.1 :=
      (hasDerivAt_const p.2.1 p.1).prodMk
        ((hasDerivAt_id p.2.1).prodMk (hasDerivAt_const p.2.1 p.2.2))
    exact (((hu.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt
      p.2.1 hpath).deriv
  rw [heq]
  exact ((hu.fderiv_right le_rfl).clm_apply contDiff_const)

private lemma contDiff_partialT (n : ℕ∞ω) {u : ℝ × ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ (n + 1) u) : ContDiff ℝ n (partialT u) := by
  have heq : partialT u = fun p ↦ fderiv ℝ u p (0, 0, 1) := by
    ext p
    have hpath : HasDerivAt (fun t : ℝ ↦ (p.1, p.2.1, t)) (0, 0, 1) p.2.2 :=
      (hasDerivAt_const p.2.2 p.1).prodMk
        ((hasDerivAt_const p.2.2 p.2.1).prodMk (hasDerivAt_id p.2.2))
    exact (((hu.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt
      p.2.2 hpath).deriv
  rw [heq]
  exact ((hu.fderiv_right le_rfl).clm_apply contDiff_const)

private lemma partialX_add {u v : ℝ × ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (p : ℝ × ℝ × ℝ) : partialX (fun q ↦ u q + v q) p = partialX u p + partialX v p :=
  ((hasDerivAt_partialX hu p).add (hasDerivAt_partialX hv p)).deriv

private lemma partialY_add {u v : ℝ × ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (p : ℝ × ℝ × ℝ) : partialY (fun q ↦ u q + v q) p = partialY u p + partialY v p :=
  ((hasDerivAt_partialY hu p).add (hasDerivAt_partialY hv p)).deriv

private lemma partialT_add {u v : ℝ × ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (p : ℝ × ℝ × ℝ) : partialT (fun q ↦ u q + v q) p = partialT u p + partialT v p :=
  ((hasDerivAt_partialT hu p).add (hasDerivAt_partialT hv p)).deriv

private lemma partialX_sub {u v : ℝ × ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (p : ℝ × ℝ × ℝ) : partialX (fun q ↦ u q - v q) p = partialX u p - partialX v p :=
  ((hasDerivAt_partialX hu p).sub (hasDerivAt_partialX hv p)).deriv

private lemma partialY_sub {u v : ℝ × ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (p : ℝ × ℝ × ℝ) : partialY (fun q ↦ u q - v q) p = partialY u p - partialY v p :=
  ((hasDerivAt_partialY hu p).sub (hasDerivAt_partialY hv p)).deriv

private lemma partialT_sub {u v : ℝ × ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (p : ℝ × ℝ × ℝ) : partialT (fun q ↦ u q - v q) p = partialT u p - partialT v p :=
  ((hasDerivAt_partialT hu p).sub (hasDerivAt_partialT hv p)).deriv

private lemma partialX_const_mul {u : ℝ × ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u) (a : ℝ)
    (p : ℝ × ℝ × ℝ) : partialX (fun q ↦ a * u q) p = a * partialX u p :=
  ((hasDerivAt_partialX hu p).const_mul a).deriv

private lemma partialY_const_mul {u : ℝ × ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u) (a : ℝ)
    (p : ℝ × ℝ × ℝ) : partialY (fun q ↦ a * u q) p = a * partialY u p :=
  ((hasDerivAt_partialY hu p).const_mul a).deriv

private lemma partialT_const_mul {u : ℝ × ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u) (a : ℝ)
    (p : ℝ × ℝ × ℝ) : partialT (fun q ↦ a * u q) p = a * partialT u p :=
  ((hasDerivAt_partialT hu p).const_mul a).deriv

private lemma partialX_partialY_comm {u : ℝ × ℝ × ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    (p : ℝ × ℝ × ℝ) : partialX (partialY u) p = partialY (partialX u) p := by
  have h1 : partialX (partialY u) p = fderiv ℝ (fderiv ℝ u) p (1, 0, 0) (0, 1, 0) := by
    have heq : partialY u = fun q ↦ fderiv ℝ u q (0, 1, 0) := by
      ext q
      have hpath : HasDerivAt (fun y : ℝ ↦ (q.1, y, q.2.2)) (0, 1, 0) q.2.1 :=
        (hasDerivAt_const q.2.1 q.1).prodMk
          ((hasDerivAt_id q.2.1).prodMk (hasDerivAt_const q.2.1 q.2.2))
      exact (((hu.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt
        q.2.1 hpath).deriv
    rw [partialX, heq]
    have hpath : HasDerivAt (fun x : ℝ ↦ (x, p.2.1, p.2.2)) (1, 0, 0) p.1 :=
      (hasDerivAt_id p.1).prodMk
        ((hasDerivAt_const p.1 p.2.1).prodMk (hasDerivAt_const p.1 p.2.2))
    have hdf : DifferentiableAt ℝ (fun q ↦ fderiv ℝ u q (0, 1, 0)) p :=
      (((hu.fderiv_right (by decide)).clm_apply contDiff_const).differentiable
        one_ne_zero).differentiableAt
    have hcomp := hdf.hasFDerivAt.comp_hasDerivAt p.1 hpath
    change deriv ((fun q ↦ fderiv ℝ u q (0, 1, 0)) ∘ fun x : ℝ ↦ (x, p.2.1, p.2.2)) p.1 = _
    rw [hcomp.deriv, fderiv_clm_apply
      ((hu.fderiv_right (by decide)).differentiable one_ne_zero).differentiableAt
      (differentiableAt_const _)]
    simp
  have h2 : partialY (partialX u) p = fderiv ℝ (fderiv ℝ u) p (0, 1, 0) (1, 0, 0) := by
    have heq : partialX u = fun q ↦ fderiv ℝ u q (1, 0, 0) := by
      ext q
      have hpath : HasDerivAt (fun x : ℝ ↦ (x, q.2.1, q.2.2)) (1, 0, 0) q.1 :=
        (hasDerivAt_id q.1).prodMk
          ((hasDerivAt_const q.1 q.2.1).prodMk (hasDerivAt_const q.1 q.2.2))
      exact (((hu.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt
        q.1 hpath).deriv
    rw [partialY, heq]
    have hpath : HasDerivAt (fun y : ℝ ↦ (p.1, y, p.2.2)) (0, 1, 0) p.2.1 :=
      (hasDerivAt_const p.2.1 p.1).prodMk
        ((hasDerivAt_id p.2.1).prodMk (hasDerivAt_const p.2.1 p.2.2))
    have hdf : DifferentiableAt ℝ (fun q ↦ fderiv ℝ u q (1, 0, 0)) p :=
      (((hu.fderiv_right (by decide)).clm_apply contDiff_const).differentiable
        one_ne_zero).differentiableAt
    have hcomp := hdf.hasFDerivAt.comp_hasDerivAt p.2.1 hpath
    change deriv ((fun q ↦ fderiv ℝ u q (1, 0, 0)) ∘ fun y : ℝ ↦ (p.1, y, p.2.2)) p.2.1 = _
    rw [hcomp.deriv, fderiv_clm_apply
      ((hu.fderiv_right (by decide)).differentiable one_ne_zero).differentiableAt
      (differentiableAt_const _)]
    simp
  rw [h1, h2, (hu.contDiffAt.isSymmSndFDerivAt (by simp)).eq]

private lemma partialX_partialT_comm {u : ℝ × ℝ × ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    (p : ℝ × ℝ × ℝ) : partialX (partialT u) p = partialT (partialX u) p := by
  have h1 : partialX (partialT u) p = fderiv ℝ (fderiv ℝ u) p (1, 0, 0) (0, 0, 1) := by
    have heq : partialT u = fun q ↦ fderiv ℝ u q (0, 0, 1) := by
      ext q
      have hpath : HasDerivAt (fun t : ℝ ↦ (q.1, q.2.1, t)) (0, 0, 1) q.2.2 :=
        (hasDerivAt_const q.2.2 q.1).prodMk
          ((hasDerivAt_const q.2.2 q.2.1).prodMk (hasDerivAt_id q.2.2))
      exact (((hu.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt
        q.2.2 hpath).deriv
    rw [partialX, heq]
    have hpath : HasDerivAt (fun x : ℝ ↦ (x, p.2.1, p.2.2)) (1, 0, 0) p.1 :=
      (hasDerivAt_id p.1).prodMk
        ((hasDerivAt_const p.1 p.2.1).prodMk (hasDerivAt_const p.1 p.2.2))
    have hdf : DifferentiableAt ℝ (fun q ↦ fderiv ℝ u q (0, 0, 1)) p :=
      (((hu.fderiv_right (by decide)).clm_apply contDiff_const).differentiable
        one_ne_zero).differentiableAt
    have hcomp := hdf.hasFDerivAt.comp_hasDerivAt p.1 hpath
    change deriv ((fun q ↦ fderiv ℝ u q (0, 0, 1)) ∘ fun x : ℝ ↦ (x, p.2.1, p.2.2)) p.1 = _
    rw [hcomp.deriv, fderiv_clm_apply
      ((hu.fderiv_right (by decide)).differentiable one_ne_zero).differentiableAt
      (differentiableAt_const _)]
    simp
  have h2 : partialT (partialX u) p = fderiv ℝ (fderiv ℝ u) p (0, 0, 1) (1, 0, 0) := by
    have heq : partialX u = fun q ↦ fderiv ℝ u q (1, 0, 0) := by
      ext q
      have hpath : HasDerivAt (fun x : ℝ ↦ (x, q.2.1, q.2.2)) (1, 0, 0) q.1 :=
        (hasDerivAt_id q.1).prodMk
          ((hasDerivAt_const q.1 q.2.1).prodMk (hasDerivAt_const q.1 q.2.2))
      exact (((hu.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt
        q.1 hpath).deriv
    rw [partialT, heq]
    have hpath : HasDerivAt (fun t : ℝ ↦ (p.1, p.2.1, t)) (0, 0, 1) p.2.2 :=
      (hasDerivAt_const p.2.2 p.1).prodMk
        ((hasDerivAt_const p.2.2 p.2.1).prodMk (hasDerivAt_id p.2.2))
    have hdf : DifferentiableAt ℝ (fun q ↦ fderiv ℝ u q (1, 0, 0)) p :=
      (((hu.fderiv_right (by decide)).clm_apply contDiff_const).differentiable
        one_ne_zero).differentiableAt
    have hcomp := hdf.hasFDerivAt.comp_hasDerivAt p.2.2 hpath
    change deriv ((fun q ↦ fderiv ℝ u q (1, 0, 0)) ∘ fun t : ℝ ↦ (p.1, p.2.1, t)) p.2.2 = _
    rw [hcomp.deriv, fderiv_clm_apply
      ((hu.fderiv_right (by decide)).differentiable one_ne_zero).differentiableAt
      (differentiableAt_const _)]
    simp
  rw [h1, h2, (hu.contDiffAt.isSymmSndFDerivAt (by simp)).eq]

private lemma partialY_partialT_comm {u : ℝ × ℝ × ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    (p : ℝ × ℝ × ℝ) : partialY (partialT u) p = partialT (partialY u) p := by
  have h1 : partialY (partialT u) p = fderiv ℝ (fderiv ℝ u) p (0, 1, 0) (0, 0, 1) := by
    have heq : partialT u = fun q ↦ fderiv ℝ u q (0, 0, 1) := by
      ext q
      have hpath : HasDerivAt (fun t : ℝ ↦ (q.1, q.2.1, t)) (0, 0, 1) q.2.2 :=
        (hasDerivAt_const q.2.2 q.1).prodMk
          ((hasDerivAt_const q.2.2 q.2.1).prodMk (hasDerivAt_id q.2.2))
      exact (((hu.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt
        q.2.2 hpath).deriv
    rw [partialY, heq]
    have hpath : HasDerivAt (fun y : ℝ ↦ (p.1, y, p.2.2)) (0, 1, 0) p.2.1 :=
      (hasDerivAt_const p.2.1 p.1).prodMk
        ((hasDerivAt_id p.2.1).prodMk (hasDerivAt_const p.2.1 p.2.2))
    have hdf : DifferentiableAt ℝ (fun q ↦ fderiv ℝ u q (0, 0, 1)) p :=
      (((hu.fderiv_right (by decide)).clm_apply contDiff_const).differentiable
        one_ne_zero).differentiableAt
    have hcomp := hdf.hasFDerivAt.comp_hasDerivAt p.2.1 hpath
    change deriv ((fun q ↦ fderiv ℝ u q (0, 0, 1)) ∘ fun y : ℝ ↦ (p.1, y, p.2.2)) p.2.1 = _
    rw [hcomp.deriv, fderiv_clm_apply
      ((hu.fderiv_right (by decide)).differentiable one_ne_zero).differentiableAt
      (differentiableAt_const _)]
    simp
  have h2 : partialT (partialY u) p = fderiv ℝ (fderiv ℝ u) p (0, 0, 1) (0, 1, 0) := by
    have heq : partialY u = fun q ↦ fderiv ℝ u q (0, 1, 0) := by
      ext q
      have hpath : HasDerivAt (fun y : ℝ ↦ (q.1, y, q.2.2)) (0, 1, 0) q.2.1 :=
        (hasDerivAt_const q.2.1 q.1).prodMk
          ((hasDerivAt_id q.2.1).prodMk (hasDerivAt_const q.2.1 q.2.2))
      exact (((hu.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt
        q.2.1 hpath).deriv
    rw [partialT, heq]
    have hpath : HasDerivAt (fun t : ℝ ↦ (p.1, p.2.1, t)) (0, 0, 1) p.2.2 :=
      (hasDerivAt_const p.2.2 p.1).prodMk
        ((hasDerivAt_const p.2.2 p.2.1).prodMk (hasDerivAt_id p.2.2))
    have hdf : DifferentiableAt ℝ (fun q ↦ fderiv ℝ u q (0, 1, 0)) p :=
      (((hu.fderiv_right (by decide)).clm_apply contDiff_const).differentiable
        one_ne_zero).differentiableAt
    have hcomp := hdf.hasFDerivAt.comp_hasDerivAt p.2.2 hpath
    change deriv ((fun q ↦ fderiv ℝ u q (0, 1, 0)) ∘ fun t : ℝ ↦ (p.1, p.2.1, t)) p.2.2 = _
    rw [hcomp.deriv, fderiv_clm_apply
      ((hu.fderiv_right (by decide)).differentiable one_ne_zero).differentiableAt
      (differentiableAt_const _)]
    simp
  rw [h1, h2, (hu.contDiffAt.isSymmSndFDerivAt (by simp)).eq]

/-- First-order forward Kolmogorov PDE system satisfied by the four
directional probability densities `f_0, f_1, f_2, f_3` on an open set `U ⊆ ℝ × ℝ × ℝ`. -/
def SatisfiesDirSystem (lam p c : ℝ) (U : Set (ℝ × ℝ × ℝ))
    (f0 f1 f2 f3 : ℝ × ℝ × ℝ → ℝ) : Prop :=
  ∀ q ∈ U,
    partialT f0 q = -c * partialX f0 q + lam * p * f1 q + lam * (1 - p) * f3 q - lam * f0 q ∧
    partialT f1 q = -c * partialY f1 q + lam * p * f0 q + lam * (1 - p) * f2 q - lam * f1 q ∧
    partialT f2 q = c * partialX f2 q + lam * (1 - p) * f1 q + lam * p * f3 q - lam * f2 q ∧
    partialT f3 q = c * partialY f3 q + lam * (1 - p) * f0 q + lam * p * f2 q - lam * f3 q

/-- Damped time derivative `(∂/∂t + λ) u`. -/
def dampDt (lam : ℝ) (u : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  partialT u q + lam * u q

/-- Definitional unfolding of `dampDt`. -/
theorem dampDt_def (lam : ℝ) (u : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) :
    dampDt lam u q = partialT u q + lam * u q := rfl

/-- Iterated damped time derivative `(∂/∂t + λ)^n u`. -/
def dampDtIter (lam : ℝ) : ℕ → (ℝ × ℝ × ℝ → ℝ) → ℝ × ℝ × ℝ → ℝ
  | 0, u => u
  | n + 1, u => dampDt lam (dampDtIter lam n u)

@[simp]
theorem dampDtIter_zero (lam : ℝ) (u : ℝ × ℝ × ℝ → ℝ) :
    dampDtIter lam 0 u = u := rfl

@[simp]
theorem dampDtIter_succ (lam : ℝ) (n : ℕ) (u : ℝ × ℝ × ℝ → ℝ) :
    dampDtIter lam (n + 1) u = dampDt lam (dampDtIter lam n u) := rfl

/-- Fourth-order hyperbolic differential operator:
`((∂/∂t + λ)^4 - (c² Δ + 2 λ² (p² + (1 - p)²))(∂/∂t + λ)^2 + c⁴ ∂⁴/(∂x²∂y²)
  + 2 λ² c² (1 - 2p) ∂²/(∂x∂y) + λ⁴ (1 - 2p)²) f`. -/
def fourthOrderPdeOp (lam p c : ℝ) (f : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  dampDtIter lam 4 f q -
    (c ^ 2 * laplacianXY (dampDtIter lam 2 f) q +
      2 * lam ^ 2 * (p ^ 2 + (1 - p) ^ 2) * dampDtIter lam 2 f q) +
    c ^ 4 * partialX (partialX (partialY (partialY f))) q +
    2 * lam ^ 2 * c ^ 2 * (1 - 2 * p) * partialX (partialY f) q +
    lam ^ 4 * (1 - 2 * p) ^ 2 * f q

/-- Definitional unfolding of `fourthOrderPdeOp`. -/
theorem fourthOrderPdeOp_def (lam p c : ℝ) (f : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) :
    fourthOrderPdeOp lam p c f q =
      dampDtIter lam 4 f q -
        (c ^ 2 * laplacianXY (dampDtIter lam 2 f) q +
          2 * lam ^ 2 * (p ^ 2 + (1 - p) ^ 2) * dampDtIter lam 2 f q) +
        c ^ 4 * partialX (partialX (partialY (partialY f))) q +
        2 * lam ^ 2 * c ^ 2 * (1 - 2 * p) * partialX (partialY f) q +
        lam ^ 4 * (1 - 2 * p) ^ 2 * f q := rfl

private lemma fourthOrderPdeOp_add (lam p c : ℝ) {u v : ℝ × ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ 4 u) (hv : ContDiff ℝ 4 v) (q : ℝ × ℝ × ℝ) :
    fourthOrderPdeOp lam p c (fun r ↦ u r + v r) q =
      fourthOrderPdeOp lam p c u q + fourthOrderPdeOp lam p c v q := by
  have hu1 := contDiff_partialT 3 hu
  have hv1 := contDiff_partialT 3 hv
  have hd1u : ContDiff ℝ 3 (dampDtIter lam 1 u) :=
    hu1.add (contDiff_const.mul (hu.of_le (by decide)))
  have hd1v : ContDiff ℝ 3 (dampDtIter lam 1 v) :=
    hv1.add (contDiff_const.mul (hv.of_le (by decide)))
  have hd2u : ContDiff ℝ 2 (dampDtIter lam 2 u) :=
    (contDiff_partialT 2 hd1u).add (contDiff_const.mul (hd1u.of_le (by decide)))
  have hd2v : ContDiff ℝ 2 (dampDtIter lam 2 v) :=
    (contDiff_partialT 2 hd1v).add (contDiff_const.mul (hd1v.of_le (by decide)))
  have hd3u : ContDiff ℝ 1 (dampDtIter lam 3 u) :=
    (contDiff_partialT 1 hd2u).add (contDiff_const.mul (hd2u.of_le (by decide)))
  have hd3v : ContDiff ℝ 1 (dampDtIter lam 3 v) :=
    (contDiff_partialT 1 hd2v).add (contDiff_const.mul (hd2v.of_le (by decide)))
  have hd1_eq : dampDtIter lam 1 (fun r ↦ u r + v r) =
      fun r ↦ dampDtIter lam 1 u r + dampDtIter lam 1 v r := by
    ext r; dsimp only [dampDtIter, dampDt]
    rw [partialT_add (hu.of_le (by decide)) (hv.of_le (by decide)) r]; ring
  have hd2_eq : dampDtIter lam 2 (fun r ↦ u r + v r) =
      fun r ↦ dampDtIter lam 2 u r + dampDtIter lam 2 v r := by
    ext r
    change dampDt lam (dampDtIter lam 1 (fun s ↦ u s + v s)) r =
      dampDt lam (dampDtIter lam 1 u) r + dampDt lam (dampDtIter lam 1 v) r
    rw [hd1_eq]; dsimp only [dampDt]
    rw [partialT_add (hd1u.of_le (by decide)) (hd1v.of_le (by decide)) r]; ring
  have hd3_eq : dampDtIter lam 3 (fun r ↦ u r + v r) =
      fun r ↦ dampDtIter lam 3 u r + dampDtIter lam 3 v r := by
    ext r
    change dampDt lam (dampDtIter lam 2 (fun s ↦ u s + v s)) r =
      dampDt lam (dampDtIter lam 2 u) r + dampDt lam (dampDtIter lam 2 v) r
    rw [hd2_eq]; dsimp only [dampDt]
    rw [partialT_add (hd2u.of_le (by decide)) (hd2v.of_le (by decide)) r]; ring
  have hd4_eq : dampDtIter lam 4 (fun r ↦ u r + v r) =
      fun r ↦ dampDtIter lam 4 u r + dampDtIter lam 4 v r := by
    ext r
    change dampDt lam (dampDtIter lam 3 (fun s ↦ u s + v s)) r =
      dampDt lam (dampDtIter lam 3 u) r + dampDt lam (dampDtIter lam 3 v) r
    rw [hd3_eq]; dsimp only [dampDt]; rw [partialT_add hd3u hd3v r]; ring
  have hx1_d2 : partialX (fun r ↦ dampDtIter lam 2 u r + dampDtIter lam 2 v r) =
      fun r ↦ partialX (dampDtIter lam 2 u) r + partialX (dampDtIter lam 2 v) r :=
    funext (partialX_add (hd2u.of_le (by decide)) (hd2v.of_le (by decide)))
  have hy1_d2 : partialY (fun r ↦ dampDtIter lam 2 u r + dampDtIter lam 2 v r) =
      fun r ↦ partialY (dampDtIter lam 2 u) r + partialY (dampDtIter lam 2 v) r :=
    funext (partialY_add (hd2u.of_le (by decide)) (hd2v.of_le (by decide)))
  have hy1_eq : partialY (fun r ↦ u r + v r) = fun r ↦ partialY u r + partialY v r :=
    funext (partialY_add (hu.of_le (by decide)) (hv.of_le (by decide)))
  have hy2_eq : partialY (partialY (fun r ↦ u r + v r)) =
      fun r ↦ partialY (partialY u) r + partialY (partialY v) r := by
    rw [hy1_eq]
    exact funext (partialY_add ((contDiff_partialY 3 hu).of_le (by decide))
      ((contDiff_partialY 3 hv).of_le (by decide)))
  have hxy2_eq : partialX (partialY (partialY (fun r ↦ u r + v r))) =
      fun r ↦ partialX (partialY (partialY u)) r + partialX (partialY (partialY v)) r := by
    rw [hy2_eq]
    exact funext (partialX_add ((contDiff_partialY 2 (contDiff_partialY 3 hu)).of_le (by decide))
      ((contDiff_partialY 2 (contDiff_partialY 3 hv)).of_le (by decide)))
  dsimp only [fourthOrderPdeOp, laplacianXY]
  rw [hd4_eq, hd2_eq, hx1_d2, hy1_d2,
    partialX_add (contDiff_partialX 1 hd2u) (contDiff_partialX 1 hd2v) q,
    partialY_add (contDiff_partialY 1 hd2u) (contDiff_partialY 1 hd2v) q,
    hxy2_eq,
    partialX_add (contDiff_partialX 1 (contDiff_partialY 2 (contDiff_partialY 3 hu)))
      (contDiff_partialX 1 (contDiff_partialY 2 (contDiff_partialY 3 hv))) q,
    hy1_eq,
    partialX_add ((contDiff_partialY 3 hu).of_le (by decide))
      ((contDiff_partialY 3 hv).of_le (by decide)) q]
  ring

private lemma fourthOrderPdeOp_component_zero {lam p c : ℝ}
    {f0 f1 f2 f3 : ℝ × ℝ × ℝ → ℝ}
    (h0 : ContDiff ℝ 4 f0) (h1 : ContDiff ℝ 4 f1)
    (h2 : ContDiff ℝ 4 f2) (h3 : ContDiff ℝ 4 f3)
    (hsys : SatisfiesDirSystem lam p c Set.univ f0 f1 f2 f3)
    (q : ℝ × ℝ × ℝ) :
    fourthOrderPdeOp lam p c f0 q = 0 := by
  let opXp : (ℝ × ℝ × ℝ → ℝ) → ℝ × ℝ × ℝ → ℝ := fun u r ↦ dampDt lam u r + c * partialX u r
  let opXm : (ℝ × ℝ × ℝ → ℝ) → ℝ × ℝ × ℝ → ℝ := fun u r ↦ dampDt lam u r - c * partialX u r
  let opYp : (ℝ × ℝ × ℝ → ℝ) → ℝ × ℝ × ℝ → ℝ := fun u r ↦ dampDt lam u r + c * partialY u r
  let opYm : (ℝ × ℝ × ℝ → ℝ) → ℝ × ℝ × ℝ → ℝ := fun u r ↦ dampDt lam u r - c * partialY u r
  have cd_Xp : ∀ {n : ℕ∞ω} {u : ℝ × ℝ × ℝ → ℝ}, ContDiff ℝ (n + 1) u → ContDiff ℝ n (opXp u) :=
    fun hu ↦ ((contDiff_partialT _ hu).add (contDiff_const.mul (hu.of_le le_self_add))).add
      (contDiff_const.mul (contDiff_partialX _ hu))
  have cd_Xm : ∀ {n : ℕ∞ω} {u : ℝ × ℝ × ℝ → ℝ}, ContDiff ℝ (n + 1) u → ContDiff ℝ n (opXm u) :=
    fun hu ↦ ((contDiff_partialT _ hu).add (contDiff_const.mul (hu.of_le le_self_add))).sub
      (contDiff_const.mul (contDiff_partialX _ hu))
  have cd_Yp : ∀ {n : ℕ∞ω} {u : ℝ × ℝ × ℝ → ℝ}, ContDiff ℝ (n + 1) u → ContDiff ℝ n (opYp u) :=
    fun hu ↦ ((contDiff_partialT _ hu).add (contDiff_const.mul (hu.of_le le_self_add))).add
      (contDiff_const.mul (contDiff_partialY _ hu))
  have cd_Ym : ∀ {n : ℕ∞ω} {u : ℝ × ℝ × ℝ → ℝ}, ContDiff ℝ (n + 1) u → ContDiff ℝ n (opYm u) :=
    fun hu ↦ ((contDiff_partialT _ hu).add (contDiff_const.mul (hu.of_le le_self_add))).sub
      (contDiff_const.mul (contDiff_partialY _ hu))
  have Xp_sub : ∀ {u v : ℝ × ℝ × ℝ → ℝ}, ContDiff ℝ 1 u → ContDiff ℝ 1 v →
      ∀ r, opXp (fun s ↦ u s - v s) r = opXp u r - opXp v r := by
    intro u v hu hv r
    simp only [opXp, dampDt, partialT_sub hu hv r, partialX_sub hu hv r]; ring
  have Xp_cmul : ∀ {u : ℝ × ℝ × ℝ → ℝ}, ContDiff ℝ 1 u → ∀ (a : ℝ) r,
      opXp (fun s ↦ a * u s) r = a * opXp u r := by
    intro u hu a r
    simp only [opXp, dampDt, partialT_const_mul hu a r, partialX_const_mul hu a r]; ring
  have Xm_sub : ∀ {u v : ℝ × ℝ × ℝ → ℝ}, ContDiff ℝ 1 u → ContDiff ℝ 1 v →
      ∀ r, opXm (fun s ↦ u s - v s) r = opXm u r - opXm v r := by
    intro u v hu hv r
    simp only [opXm, dampDt, partialT_sub hu hv r, partialX_sub hu hv r]; ring
  have Xm_cmul : ∀ {u : ℝ × ℝ × ℝ → ℝ}, ContDiff ℝ 1 u → ∀ (a : ℝ) r,
      opXm (fun s ↦ a * u s) r = a * opXm u r := by
    intro u hu a r
    simp only [opXm, dampDt, partialT_const_mul hu a r, partialX_const_mul hu a r]; ring
  have Yp_sub : ∀ {u v : ℝ × ℝ × ℝ → ℝ}, ContDiff ℝ 1 u → ContDiff ℝ 1 v →
      ∀ r, opYp (fun s ↦ u s - v s) r = opYp u r - opYp v r := by
    intro u v hu hv r
    simp only [opYp, dampDt, partialT_sub hu hv r, partialY_sub hu hv r]; ring
  have Yp_cmul : ∀ {u : ℝ × ℝ × ℝ → ℝ}, ContDiff ℝ 1 u → ∀ (a : ℝ) r,
      opYp (fun s ↦ a * u s) r = a * opYp u r := by
    intro u hu a r
    simp only [opYp, dampDt, partialT_const_mul hu a r, partialY_const_mul hu a r]; ring
  have Ym_sub : ∀ {u v : ℝ × ℝ × ℝ → ℝ}, ContDiff ℝ 1 u → ContDiff ℝ 1 v →
      ∀ r, opYm (fun s ↦ u s - v s) r = opYm u r - opYm v r := by
    intro u v hu hv r
    simp only [opYm, dampDt, partialT_sub hu hv r, partialY_sub hu hv r]; ring
  have Ym_cmul : ∀ {u : ℝ × ℝ × ℝ → ℝ}, ContDiff ℝ 1 u → ∀ (a : ℝ) r,
      opYm (fun s ↦ a * u s) r = a * opYm u r := by
    intro u hu a r
    simp only [opYm, dampDt, partialT_const_mul hu a r, partialY_const_mul hu a r]; ring
  have dt_add : ∀ {u v : ℝ × ℝ × ℝ → ℝ}, ContDiff ℝ 1 u → ContDiff ℝ 1 v →
      ∀ r, dampDt lam (fun s ↦ u s + v s) r = dampDt lam u r + dampDt lam v r := by
    intro u v hu hv r; simp only [dampDt, partialT_add hu hv r]; ring
  have dt_sub : ∀ {u v : ℝ × ℝ × ℝ → ℝ}, ContDiff ℝ 1 u → ContDiff ℝ 1 v →
      ∀ r, dampDt lam (fun s ↦ u s - v s) r = dampDt lam u r - dampDt lam v r := by
    intro u v hu hv r; simp only [dampDt, partialT_sub hu hv r]; ring
  have dt_cmul : ∀ {u : ℝ × ℝ × ℝ → ℝ}, ContDiff ℝ 1 u → ∀ (a : ℝ) r,
      dampDt lam (fun s ↦ a * u s) r = a * dampDt lam u r := by
    intro u hu a r; simp only [dampDt, partialT_const_mul hu a r]; ring
  have damp_px : ∀ {u : ℝ × ℝ × ℝ → ℝ}, ContDiff ℝ 2 u → ∀ r,
      dampDt lam (partialX u) r = partialX (dampDt lam u) r := by
    intro u hu r
    have hu1 : ContDiff ℝ 1 u := hu.of_le (by decide)
    have htu : ContDiff ℝ 1 (partialT u) := contDiff_partialT 1 hu
    have hdef : dampDt lam u = fun s ↦ partialT u s + lam * u s := rfl
    dsimp only [dampDt]
    rw [hdef, (partialX_partialT_comm hu r).symm,
      partialX_add htu (contDiff_const.mul hu1) r, partialX_const_mul hu1 lam r]
  have damp_py : ∀ {u : ℝ × ℝ × ℝ → ℝ}, ContDiff ℝ 2 u → ∀ r,
      dampDt lam (partialY u) r = partialY (dampDt lam u) r := by
    intro u hu r
    have hu1 : ContDiff ℝ 1 u := hu.of_le (by decide)
    have htu : ContDiff ℝ 1 (partialT u) := contDiff_partialT 1 hu
    have hdef : dampDt lam u = fun s ↦ partialT u s + lam * u s := rfl
    dsimp only [dampDt]
    rw [hdef, (partialY_partialT_comm hu r).symm,
      partialY_add htu (contDiff_const.mul hu1) r, partialY_const_mul hu1 lam r]
  have comm_Xp_Yp : ∀ {u : ℝ × ℝ × ℝ → ℝ}, ContDiff ℝ 2 u → ∀ r,
      opXp (opYp u) r = opYp (opXp u) r := by
    intro u hu r
    have hyu : ContDiff ℝ 1 (partialY u) := contDiff_partialY 1 hu
    have hxu : ContDiff ℝ 1 (partialX u) := contDiff_partialX 1 hu
    have hdtu : ContDiff ℝ 1 (dampDt lam u) :=
      (contDiff_partialT 1 hu).add (contDiff_const.mul (hu.of_le (by decide)))
    dsimp only [opXp, opYp]
    rw [dt_add hdtu (contDiff_const.mul hyu) r, dt_cmul hyu c r,
      dt_add hdtu (contDiff_const.mul hxu) r, dt_cmul hxu c r,
      damp_px hu r, damp_py hu r,
      partialX_add hdtu (contDiff_const.mul hyu) r, partialX_const_mul hyu c r,
      partialY_add hdtu (contDiff_const.mul hxu) r, partialY_const_mul hxu c r,
      partialX_partialY_comm hu r]
    ring
  have comm_Xp_Ym : ∀ {u : ℝ × ℝ × ℝ → ℝ}, ContDiff ℝ 2 u → ∀ r,
      opXp (opYm u) r = opYm (opXp u) r := by
    intro u hu r
    have hyu : ContDiff ℝ 1 (partialY u) := contDiff_partialY 1 hu
    have hxu : ContDiff ℝ 1 (partialX u) := contDiff_partialX 1 hu
    have hdtu : ContDiff ℝ 1 (dampDt lam u) :=
      (contDiff_partialT 1 hu).add (contDiff_const.mul (hu.of_le (by decide)))
    dsimp only [opXp, opYm]
    rw [dt_sub hdtu (contDiff_const.mul hyu) r, dt_cmul hyu c r,
      dt_add hdtu (contDiff_const.mul hxu) r, dt_cmul hxu c r,
      damp_px hu r, damp_py hu r,
      partialX_sub hdtu (contDiff_const.mul hyu) r, partialX_const_mul hyu c r,
      partialY_add hdtu (contDiff_const.mul hxu) r, partialY_const_mul hxu c r,
      partialX_partialY_comm hu r]
    ring
  have comm_Xm_Yp : ∀ {u : ℝ × ℝ × ℝ → ℝ}, ContDiff ℝ 2 u → ∀ r,
      opXm (opYp u) r = opYp (opXm u) r := by
    intro u hu r
    have hyu : ContDiff ℝ 1 (partialY u) := contDiff_partialY 1 hu
    have hxu : ContDiff ℝ 1 (partialX u) := contDiff_partialX 1 hu
    have hdtu : ContDiff ℝ 1 (dampDt lam u) :=
      (contDiff_partialT 1 hu).add (contDiff_const.mul (hu.of_le (by decide)))
    dsimp only [opXm, opYp]
    rw [dt_add hdtu (contDiff_const.mul hyu) r, dt_cmul hyu c r,
      dt_sub hdtu (contDiff_const.mul hxu) r, dt_cmul hxu c r,
      damp_px hu r, damp_py hu r,
      partialX_add hdtu (contDiff_const.mul hyu) r, partialX_const_mul hyu c r,
      partialY_sub hdtu (contDiff_const.mul hxu) r, partialY_const_mul hxu c r,
      partialX_partialY_comm hu r]
    ring
  have comm_Xm_Ym : ∀ {u : ℝ × ℝ × ℝ → ℝ}, ContDiff ℝ 2 u → ∀ r,
      opXm (opYm u) r = opYm (opXm u) r := by
    intro u hu r
    have hyu : ContDiff ℝ 1 (partialY u) := contDiff_partialY 1 hu
    have hxu : ContDiff ℝ 1 (partialX u) := contDiff_partialX 1 hu
    have hdtu : ContDiff ℝ 1 (dampDt lam u) :=
      (contDiff_partialT 1 hu).add (contDiff_const.mul (hu.of_le (by decide)))
    dsimp only [opXm, opYm]
    rw [dt_sub hdtu (contDiff_const.mul hyu) r, dt_cmul hyu c r,
      dt_sub hdtu (contDiff_const.mul hxu) r, dt_cmul hxu c r,
      damp_px hu r, damp_py hu r,
      partialX_sub hdtu (contDiff_const.mul hyu) r, partialX_const_mul hyu c r,
      partialY_sub hdtu (contDiff_const.mul hxu) r, partialY_const_mul hxu c r,
      partialX_partialY_comm hu r]
    ring
  have comm_Ym_Yp : ∀ {u : ℝ × ℝ × ℝ → ℝ}, ContDiff ℝ 2 u → ∀ r,
      opYm (opYp u) r = opYp (opYm u) r := by
    intro u hu r
    have hyu : ContDiff ℝ 1 (partialY u) := contDiff_partialY 1 hu
    have hdtu : ContDiff ℝ 1 (dampDt lam u) :=
      (contDiff_partialT 1 hu).add (contDiff_const.mul (hu.of_le (by decide)))
    dsimp only [opYm, opYp]
    rw [dt_add hdtu (contDiff_const.mul hyu) r,
      dt_sub hdtu (contDiff_const.mul hyu) r,
      dt_cmul hyu c r, damp_py hu r,
      partialY_add hdtu (contDiff_const.mul hyu) r,
      partialY_sub hdtu (contDiff_const.mul hyu) r,
      partialY_const_mul hyu c r]
    ring
  -- First-order transport residuals `eq0, eq1, eq2, eq3` vanish identically
  let a : ℝ := lam * p
  let b : ℝ := lam * (1 - p)
  let eq0 : ℝ × ℝ × ℝ → ℝ := fun r ↦ opXp f0 r - a * f1 r - b * f3 r
  let eq1 : ℝ × ℝ × ℝ → ℝ := fun r ↦ opYp f1 r - a * f0 r - b * f2 r
  let eq2 : ℝ × ℝ × ℝ → ℝ := fun r ↦ opXm f2 r - b * f1 r - a * f3 r
  let eq3 : ℝ × ℝ × ℝ → ℝ := fun r ↦ opYm f3 r - b * f0 r - a * f2 r
  have heq0 : eq0 = fun _ ↦ 0 := by
    ext r; have h := (hsys r trivial).1; dsimp [eq0, opXp, dampDt, a, b]; linarith
  have heq1 : eq1 = fun _ ↦ 0 := by
    ext r; have h := (hsys r trivial).2.1; dsimp [eq1, opYp, dampDt, a, b]; linarith
  have heq2 : eq2 = fun _ ↦ 0 := by
    ext r; have h := (hsys r trivial).2.2.1; dsimp [eq2, opXm, dampDt, a, b]; linarith
  have heq3 : eq3 = fun _ ↦ 0 := by
    ext r; have h := (hsys r trivial).2.2.2; dsimp [eq3, opYm, dampDt, a, b]; linarith
  -- Cofactor operators of column 0 of the 4x4 transport matrix
  let P0 : (ℝ × ℝ × ℝ → ℝ) → ℝ × ℝ × ℝ → ℝ := fun w r ↦
    opYm (opXm (opYp w)) r - a ^ 2 * opYp w r - b ^ 2 * opYm w r
  let P1 : (ℝ × ℝ × ℝ → ℝ) → ℝ × ℝ × ℝ → ℝ := fun w r ↦
    a * opYm (opXm w) r + a * (b ^ 2 - a ^ 2) * w r
  let P2 : (ℝ × ℝ × ℝ → ℝ) → ℝ × ℝ × ℝ → ℝ := fun w r ↦
    2 * a * b * dampDt lam w r
  let P3 : (ℝ × ℝ × ℝ → ℝ) → ℝ × ℝ × ℝ → ℝ := fun w r ↦
    b * opYp (opXm w) r + b * (a ^ 2 - b ^ 2) * w r
  have hP0_zero : P0 eq0 q = 0 := by
    rw [heq0]; simp [P0, opYm, opXm, opYp, dampDt, partialX, partialY, partialT]
  have hP1_zero : P1 eq1 q = 0 := by
    rw [heq1]; simp [P1, opYm, opXm, dampDt, partialX, partialY, partialT]
  have hP2_zero : P2 eq2 q = 0 := by
    rw [heq2]; simp [P2, dampDt, partialT]
  have hP3_zero : P3 eq3 q = 0 := by
    rw [heq3]; simp [P3, opYp, opXm, dampDt, partialX, partialY, partialT]
  have h0_3 : ContDiff ℝ 3 f0 := h0.of_le (by decide)
  have h1_3 : ContDiff ℝ 3 f1 := h1.of_le (by decide)
  have h2_3 : ContDiff ℝ 3 f2 := h2.of_le (by decide)
  have h3_3 : ContDiff ℝ 3 f3 := h3.of_le (by decide)
  have h0_2 : ContDiff ℝ 2 f0 := h0.of_le (by decide)
  have h1_2 : ContDiff ℝ 2 f1 := h1.of_le (by decide)
  have h2_2 : ContDiff ℝ 2 f2 := h2.of_le (by decide)
  have h3_2 : ContDiff ℝ 2 f3 := h3.of_le (by decide)
  have h0_1 : ContDiff ℝ 1 f0 := h0.of_le (by decide)
  have h1_1 : ContDiff ℝ 1 f1 := h1.of_le (by decide)
  have h2_1 : ContDiff ℝ 1 f2 := h2.of_le (by decide)
  have h3_1 : ContDiff ℝ 1 f3 := h3.of_le (by decide)
  have hXp0_3 : ContDiff ℝ 3 (opXp f0) := cd_Xp (n := 3) h0
  have hYp1_3 : ContDiff ℝ 3 (opYp f1) := cd_Yp (n := 3) h1
  have hXm2_3 : ContDiff ℝ 3 (opXm f2) := cd_Xm (n := 3) h2
  have hYm3_3 : ContDiff ℝ 3 (opYm f3) := cd_Ym (n := 3) h3
  have hP0_lin : ∀ {u v : ℝ × ℝ × ℝ → ℝ}, ContDiff ℝ 3 u → ContDiff ℝ 3 v →
      P0 (fun r ↦ u r - v r) q = P0 u q - P0 v q := by
    intro u v hu hv
    have hu2 : ContDiff ℝ 2 u := hu.of_le (by decide)
    have hv2 : ContDiff ℝ 2 v := hv.of_le (by decide)
    have hu1 : ContDiff ℝ 1 u := hu.of_le (by decide)
    have hv1 : ContDiff ℝ 1 v := hv.of_le (by decide)
    have hY : opYp (fun r ↦ u r - v r) = fun r ↦ opYp u r - opYp v r := funext (Yp_sub hu1 hv1)
    have hXY : opXm (opYp (fun r ↦ u r - v r)) = fun r ↦ opXm (opYp u) r - opXm (opYp v) r := by
      rw [hY]; exact funext (Xm_sub (cd_Yp (n := 1) hu2) (cd_Yp (n := 1) hv2))
    dsimp [P0]
    rw [hXY, Ym_sub (cd_Xm (n := 1) (cd_Yp (n := 2) hu)) (cd_Xm (n := 1) (cd_Yp (n := 2) hv)) q,
      Yp_sub hu1 hv1 q, Ym_sub hu1 hv1 q]
    ring
  have hP0_cmul : ∀ {u : ℝ × ℝ × ℝ → ℝ}, ContDiff ℝ 3 u → ∀ (k : ℝ),
      P0 (fun r ↦ k * u r) q = k * P0 u q := by
    intro u hu k
    have hu2 : ContDiff ℝ 2 u := hu.of_le (by decide)
    have hu1 : ContDiff ℝ 1 u := hu.of_le (by decide)
    have hY : opYp (fun r ↦ k * u r) = fun r ↦ k * opYp u r := funext (Yp_cmul hu1 k)
    have hXY : opXm (opYp (fun r ↦ k * u r)) = fun r ↦ k * opXm (opYp u) r := by
      rw [hY]; exact funext (Xm_cmul (cd_Yp (n := 1) hu2) k)
    dsimp [P0]
    rw [hXY, Ym_cmul (cd_Xm (n := 1) (cd_Yp (n := 2) hu)) k q, Yp_cmul hu1 k q, Ym_cmul hu1 k q]
    ring
  have hP1_lin : ∀ {u v : ℝ × ℝ × ℝ → ℝ}, ContDiff ℝ 2 u → ContDiff ℝ 2 v →
      P1 (fun r ↦ u r - v r) q = P1 u q - P1 v q := by
    intro u v hu hv
    have hX : opXm (fun r ↦ u r - v r) = fun r ↦ opXm u r - opXm v r :=
      funext (Xm_sub (hu.of_le (by decide)) (hv.of_le (by decide)))
    dsimp [P1]
    rw [hX, Ym_sub (cd_Xm (n := 1) hu) (cd_Xm (n := 1) hv) q]
    ring
  have hP1_cmul : ∀ {u : ℝ × ℝ × ℝ → ℝ}, ContDiff ℝ 2 u → ∀ (k : ℝ),
      P1 (fun r ↦ k * u r) q = k * P1 u q := by
    intro u hu k
    have hX : opXm (fun r ↦ k * u r) = fun r ↦ k * opXm u r :=
      funext (Xm_cmul (hu.of_le (by decide)) k)
    dsimp [P1]
    rw [hX, Ym_cmul (cd_Xm (n := 1) hu) k q]
    ring
  have hP2_lin : ∀ {u v : ℝ × ℝ × ℝ → ℝ}, ContDiff ℝ 1 u → ContDiff ℝ 1 v →
      P2 (fun r ↦ u r - v r) q = P2 u q - P2 v q := by
    intro u v hu hv; dsimp [P2]; rw [dt_sub hu hv q]; ring
  have hP2_cmul : ∀ {u : ℝ × ℝ × ℝ → ℝ}, ContDiff ℝ 1 u → ∀ (k : ℝ),
      P2 (fun r ↦ k * u r) q = k * P2 u q := by
    intro u hu k; dsimp [P2]; rw [dt_cmul hu k q]; ring
  have hP3_lin : ∀ {u v : ℝ × ℝ × ℝ → ℝ}, ContDiff ℝ 2 u → ContDiff ℝ 2 v →
      P3 (fun r ↦ u r - v r) q = P3 u q - P3 v q := by
    intro u v hu hv
    have hX : opXm (fun r ↦ u r - v r) = fun r ↦ opXm u r - opXm v r :=
      funext (Xm_sub (hu.of_le (by decide)) (hv.of_le (by decide)))
    dsimp [P3]
    rw [hX, Yp_sub (cd_Xm (n := 1) hu) (cd_Xm (n := 1) hv) q]
    ring
  have hP3_cmul : ∀ {u : ℝ × ℝ × ℝ → ℝ}, ContDiff ℝ 2 u → ∀ (k : ℝ),
      P3 (fun r ↦ k * u r) q = k * P3 u q := by
    intro u hu k
    have hX : opXm (fun r ↦ k * u r) = fun r ↦ k * opXm u r :=
      funext (Xm_cmul (hu.of_le (by decide)) k)
    dsimp [P3]
    rw [hX, Yp_cmul (cd_Xm (n := 1) hu) k q]
    ring
  have hP0_exp : P0 (opXp f0) q - a * P0 f1 q - b * P0 f3 q = 0 := by
    have h := hP0_zero
    dsimp [eq0] at h
    rw [hP0_lin (hXp0_3.sub (contDiff_const.mul h1_3)) (contDiff_const.mul h3_3),
      hP0_lin hXp0_3 (contDiff_const.mul h1_3), hP0_cmul h1_3 a, hP0_cmul h3_3 b] at h
    exact h
  have hP1_exp : P1 (opYp f1) q - a * P1 f0 q - b * P1 f2 q = 0 := by
    have h := hP1_zero
    dsimp [eq1] at h
    rw [hP1_lin ((hYp1_3.of_le (by decide)).sub (contDiff_const.mul h0_2))
        (contDiff_const.mul h2_2),
      hP1_lin (hYp1_3.of_le (by decide)) (contDiff_const.mul h0_2),
      hP1_cmul h0_2 a, hP1_cmul h2_2 b] at h
    exact h
  have hP2_exp : P2 (opXm f2) q - b * P2 f1 q - a * P2 f3 q = 0 := by
    have h := hP2_zero
    dsimp [eq2] at h
    rw [hP2_lin ((hXm2_3.of_le (by decide)).sub (contDiff_const.mul h1_1))
        (contDiff_const.mul h3_1),
      hP2_lin (hXm2_3.of_le (by decide)) (contDiff_const.mul h1_1),
      hP2_cmul h1_1 b, hP2_cmul h3_1 a] at h
    exact h
  have hP3_exp : P3 (opYm f3) q - b * P3 f0 q - a * P3 f2 q = 0 := by
    have h := hP3_zero
    dsimp [eq3] at h
    rw [hP3_lin ((hYm3_3.of_le (by decide)).sub (contDiff_const.mul h0_2))
        (contDiff_const.mul h2_2),
      hP3_lin (hYm3_3.of_le (by decide)) (contDiff_const.mul h0_2),
      hP3_cmul h0_2 b, hP3_cmul h2_2 a] at h
    exact h
  -- Commute operators in `P0 (opXp f0) q` and `P0 f3 q`
  have h_comm_f3 : opYm (opXm (opYp f3)) q = opYp (opXm (opYm f3)) q := by
    have h1' : opXm (opYp f3) = opYp (opXm f3) := funext (comm_Xm_Yp h3_2)
    have h2' : opYm (opXm f3) = opXm (opYm f3) := funext fun r ↦ (comm_Xm_Ym h3_2 r).symm
    rw [h1', comm_Ym_Yp (cd_Xm (n := 2) h3_3) q, h2']
  have h_comm_f0_lead : opYm (opXm (opYp (opXp f0))) q = opYm (opYp (opXm (opXp f0))) q := by
    have h_in : opXm (opYp (opXp f0)) = opYp (opXm (opXp f0)) :=
      funext (comm_Xm_Yp (cd_Xp (n := 2) h0_3))
    rw [h_in]
  -- Expand `(opXm (opXp f0))` and `(opYm (opYp _))` into `dampDt`, `partialX`, `partialY`
  have h_XX0 : opXm (opXp f0) = fun r ↦
      dampDt lam (dampDt lam f0) r - c ^ 2 * partialX (partialX f0) r := by
    ext r
    have hxu : ContDiff ℝ 1 (partialX f0) := contDiff_partialX 1 h0_2
    have hdtu : ContDiff ℝ 1 (dampDt lam f0) :=
      (contDiff_partialT 1 h0_2).add (contDiff_const.mul h0_1)
    dsimp only [opXm, opXp]
    rw [dt_add hdtu (contDiff_const.mul hxu) r, dt_cmul hxu c r, damp_px h0_2 r,
      partialX_add hdtu (contDiff_const.mul hxu) r, partialX_const_mul hxu c r]
    ring
  have h_YY : ∀ {u : ℝ × ℝ × ℝ → ℝ}, ContDiff ℝ 2 u →
      opYm (opYp u) = fun r ↦ dampDt lam (dampDt lam u) r - c ^ 2 * partialY (partialY u) r := by
    intro u hu
    ext r
    have hyu : ContDiff ℝ 1 (partialY u) := contDiff_partialY 1 hu
    have hdtu : ContDiff ℝ 1 (dampDt lam u) :=
      (contDiff_partialT 1 hu).add (contDiff_const.mul (hu.of_le (by decide)))
    dsimp only [opYm, opYp]
    rw [dt_add hdtu (contDiff_const.mul hyu) r, dt_cmul hyu c r, damp_py hu r,
      partialY_add hdtu (contDiff_const.mul hyu) r, partialY_const_mul hyu c r]
    ring
  have h_XXYY0 : opYm (opYp (opXm (opXp f0))) q =
      dampDtIter lam 4 f0 q -
        c ^ 2 * (partialX (partialX (dampDt lam (dampDt lam f0))) q +
          partialY (partialY (dampDt lam (dampDt lam f0))) q) +
        c ^ 4 * partialX (partialX (partialY (partialY f0))) q := by
    have hXX0_cd : ContDiff ℝ 2 (opXm (opXp f0)) := cd_Xm (n := 2) hXp0_3
    have hd0_3 : ContDiff ℝ 3 (dampDt lam f0) :=
      (contDiff_partialT 3 h0).add (contDiff_const.mul h0_3)
    have hd0_2 : ContDiff ℝ 2 (dampDt lam f0) := hd0_3.of_le (by decide)
    have hdd0_2 : ContDiff ℝ 2 (dampDt lam (dampDt lam f0)) :=
      (contDiff_partialT 2 hd0_3).add (contDiff_const.mul hd0_2)
    have hxx0_2 : ContDiff ℝ 2 (partialX (partialX f0)) :=
      contDiff_partialX 2 (contDiff_partialX 3 h0)
    have hxx0_1 : ContDiff ℝ 1 (partialX (partialX f0)) := hxx0_2.of_le (by decide)
    have hyy_xx0_1 : ContDiff ℝ 1 (partialY (partialX (partialX f0))) :=
      contDiff_partialY 1 hxx0_2
    have h_yy_XX0 : partialY (partialY (opXm (opXp f0))) q =
        partialY (partialY (dampDt lam (dampDt lam f0))) q -
          c ^ 2 * partialY (partialY (partialX (partialX f0))) q := by
      rw [h_XX0]
      have h1_y : partialY (fun r ↦ dampDt lam (dampDt lam f0) r -
          c ^ 2 * partialX (partialX f0) r) =
          fun r ↦ partialY (dampDt lam (dampDt lam f0)) r -
            c ^ 2 * partialY (partialX (partialX f0)) r := by
        ext r
        rw [partialY_sub (hdd0_2.of_le (by decide)) (contDiff_const.mul hxx0_1) r,
          partialY_const_mul hxx0_1 (c ^ 2) r]
      rw [h1_y, partialY_sub (contDiff_partialY 1 hdd0_2) (contDiff_const.mul hyy_xx0_1) q,
        partialY_const_mul hyy_xx0_1 (c ^ 2) q]
    have h_comm_4 : partialY (partialY (partialX (partialX f0))) q =
        partialX (partialX (partialY (partialY f0))) q := by
      have h1' : partialY (partialX (partialX f0)) = partialX (partialY (partialX f0)) :=
        funext fun r ↦ (partialX_partialY_comm ((contDiff_partialX 3 h0).of_le (by decide)) r).symm
      have h2' : partialY (partialX f0) = partialX (partialY f0) :=
        funext fun r ↦ (partialX_partialY_comm h0_2 r).symm
      have h3' : partialY (partialX (partialY f0)) = partialX (partialY (partialY f0)) :=
        funext fun r ↦ (partialX_partialY_comm ((contDiff_partialY 3 h0).of_le (by decide)) r).symm
      rw [h1', h2',
        (partialX_partialY_comm (contDiff_partialX 2 (contDiff_partialY 3 h0)) q).symm, h3']
    have hdt_sub1 : dampDt lam (fun r ↦ dampDt lam (dampDt lam f0) r -
        c ^ 2 * partialX (partialX f0) r) =
        fun r ↦ dampDt lam (dampDt lam (dampDt lam f0)) r -
          c ^ 2 * dampDt lam (partialX (partialX f0)) r := by
      ext r
      rw [dt_sub (hdd0_2.of_le (by decide)) (contDiff_const.mul hxx0_1) r,
        dt_cmul hxx0_1 (c ^ 2) r]
    have hdd0_1 : ContDiff ℝ 1 (dampDt lam (dampDt lam (dampDt lam f0))) :=
      (contDiff_partialT 1 hdd0_2).add (contDiff_const.mul (hdd0_2.of_le (by decide)))
    have hdt_xx0_1 : ContDiff ℝ 1 (dampDt lam (partialX (partialX f0))) :=
      (contDiff_partialT 1 hxx0_2).add (contDiff_const.mul hxx0_1)
    have h_dpx : dampDt lam (partialX (partialX f0)) = partialX (partialX (dampDt lam f0)) :=
      funext fun r ↦ by
        rw [damp_px (contDiff_partialX 2 h0_3) r]
        exact congrFun (congrArg partialX (funext fun s ↦ damp_px h0_2 s)) r
    have h_ddpx : dampDt lam (partialX (partialX (dampDt lam f0))) q =
        partialX (partialX (dampDt lam (dampDt lam f0))) q := by
      rw [damp_px (contDiff_partialX 2 hd0_3) q]
      exact congrFun (congrArg partialX (funext fun s ↦ damp_px hd0_2 s)) q
    rw [h_YY hXX0_cd]
    dsimp only
    rw [h_yy_XX0, h_comm_4, h_XX0, hdt_sub1, dt_sub hdd0_1 (contDiff_const.mul hdt_xx0_1) q,
      dt_cmul hdt_xx0_1 (c ^ 2) q, h_dpx, h_ddpx]
    simp only [dampDtIter]
    ring
  have h_XY0 : opYp (opXp f0) q =
      dampDt lam (dampDt lam f0) q + c * partialX (dampDt lam f0) q +
        c * partialY (dampDt lam f0) q + c ^ 2 * partialX (partialY f0) q := by
    have hxu : ContDiff ℝ 1 (partialX f0) := contDiff_partialX 1 h0_2
    have hdtu : ContDiff ℝ 1 (dampDt lam f0) :=
      (contDiff_partialT 1 h0_2).add (contDiff_const.mul h0_1)
    dsimp only [opYp, opXp]
    rw [dt_add hdtu (contDiff_const.mul hxu) q, dt_cmul hxu c q, damp_px h0_2 q,
      partialY_add hdtu (contDiff_const.mul hxu) q,
      partialY_const_mul hxu c q, (partialX_partialY_comm h0_2 q).symm]
    ring
  have h_YmXp0 : opYm (opXp f0) q =
      dampDt lam (dampDt lam f0) q + c * partialX (dampDt lam f0) q -
        c * partialY (dampDt lam f0) q - c ^ 2 * partialX (partialY f0) q := by
    have hxu : ContDiff ℝ 1 (partialX f0) := contDiff_partialX 1 h0_2
    have hdtu : ContDiff ℝ 1 (dampDt lam f0) :=
      (contDiff_partialT 1 h0_2).add (contDiff_const.mul h0_1)
    dsimp only [opYm, opXp]
    rw [dt_add hdtu (contDiff_const.mul hxu) q, dt_cmul hxu c q, damp_px h0_2 q,
      partialY_add hdtu (contDiff_const.mul hxu) q,
      partialY_const_mul hxu c q, (partialX_partialY_comm h0_2 q).symm]
    ring
  have h_YmXm0 : opYm (opXm f0) q =
      dampDt lam (dampDt lam f0) q - c * partialX (dampDt lam f0) q -
        c * partialY (dampDt lam f0) q + c ^ 2 * partialX (partialY f0) q := by
    have hxu : ContDiff ℝ 1 (partialX f0) := contDiff_partialX 1 h0_2
    have hdtu : ContDiff ℝ 1 (dampDt lam f0) :=
      (contDiff_partialT 1 h0_2).add (contDiff_const.mul h0_1)
    dsimp only [opYm, opXm]
    rw [dt_sub hdtu (contDiff_const.mul hxu) q, dt_cmul hxu c q, damp_px h0_2 q,
      partialY_sub hdtu (contDiff_const.mul hxu) q,
      partialY_const_mul hxu c q, (partialX_partialY_comm h0_2 q).symm]
    ring
  have h_YpXm0 : opYp (opXm f0) q =
      dampDt lam (dampDt lam f0) q - c * partialX (dampDt lam f0) q +
        c * partialY (dampDt lam f0) q - c ^ 2 * partialX (partialY f0) q := by
    have hxu : ContDiff ℝ 1 (partialX f0) := contDiff_partialX 1 h0_2
    have hdtu : ContDiff ℝ 1 (dampDt lam f0) :=
      (contDiff_partialT 1 h0_2).add (contDiff_const.mul h0_1)
    dsimp only [opYp, opXm]
    rw [dt_sub hdtu (contDiff_const.mul hxu) q, dt_cmul hxu c q, damp_px h0_2 q,
      partialY_sub hdtu (contDiff_const.mul hxu) q,
      partialY_const_mul hxu c q, (partialX_partialY_comm h0_2 q).symm]
    ring
  -- Sum the four cofactor identities: `f1, f2, f3` cancel and `f0` yields `fourthOrderPdeOp`!
  have hsum : (P0 (opXp f0) q - a * P0 f1 q - b * P0 f3 q) +
      (P1 (opYp f1) q - a * P1 f0 q - b * P1 f2 q) +
      (P2 (opXm f2) q - b * P2 f1 q - a * P2 f3 q) +
      (P3 (opYm f3) q - b * P3 f0 q - a * P3 f2 q) = 0 := by
    rw [hP0_exp, hP1_exp, hP2_exp, hP3_exp]; ring
  dsimp [P0, P1, P2, P3] at hsum
  rw [h_comm_f3, h_comm_f0_lead, h_XXYY0, h_XY0, h_YmXp0, h_YmXm0, h_YpXm0] at hsum
  dsimp [opYp, opYm, a, b] at hsum ⊢
  unfold fourthOrderPdeOp laplacianXY
  simp only [dampDtIter] at hsum ⊢
  linear_combination hsum

private def spatialParity (r : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (-r.1, -r.2.1, r.2.2)

private def spatialSwap (r : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (r.2.1, r.1, r.2.2)

private lemma contDiff_spatialParity : ContDiff ℝ ⊤ spatialParity :=
  contDiff_fst.neg.prodMk (contDiff_snd.fst.neg.prodMk contDiff_snd.snd)

private lemma contDiff_spatialSwap : ContDiff ℝ ⊤ spatialSwap :=
  contDiff_snd.fst.prodMk (contDiff_fst.prodMk contDiff_snd.snd)

private lemma deriv_neg_arg (g : ℝ → ℝ) (a : ℝ) :
    deriv (fun x ↦ g (-x)) a = -deriv g (-a) := by
  by_cases hg : DifferentiableAt ℝ g (-a)
  · have hcomp : HasDerivAt (g ∘ fun x : ℝ ↦ -x) (deriv g (-a) * (-1)) a :=
      hg.hasDerivAt.comp a (hasDerivAt_neg a)
    change deriv (g ∘ fun x : ℝ ↦ -x) a = -deriv g (-a)
    rw [hcomp.deriv]
    ring
  · have hcomp : ¬DifferentiableAt ℝ (fun x ↦ g (-x)) a := by
      intro h1
      have h2 : DifferentiableAt ℝ ((fun x ↦ g (-x)) ∘ fun y : ℝ ↦ -y) (-a) :=
        (by simpa using h1 : DifferentiableAt ℝ (fun x ↦ g (-x)) (-(-a))).comp (-a)
          (differentiableAt_id.neg)
      have h3 : ((fun x ↦ g (-x)) ∘ fun y : ℝ ↦ -y) = g := by ext y; simp
      rw [h3] at h2
      exact hg h2
    rw [deriv_zero_of_not_differentiableAt hcomp, deriv_zero_of_not_differentiableAt hg, neg_zero]

private lemma partialX_comp_parity (u : ℝ × ℝ × ℝ → ℝ) (r : ℝ × ℝ × ℝ) :
    partialX (u ∘ spatialParity) r = -partialX u (spatialParity r) := by
  have heq : (fun x ↦ (u ∘ spatialParity) (x, r.2.1, r.2.2)) =
      fun x ↦ u (-x, -r.2.1, r.2.2) := rfl
  rw [partialX, heq, deriv_neg_arg (fun x ↦ u (x, -r.2.1, r.2.2)) r.1]
  rfl

private lemma partialY_comp_parity (u : ℝ × ℝ × ℝ → ℝ) (r : ℝ × ℝ × ℝ) :
    partialY (u ∘ spatialParity) r = -partialY u (spatialParity r) := by
  have heq : (fun y ↦ (u ∘ spatialParity) (r.1, y, r.2.2)) =
      fun y ↦ u (-r.1, -y, r.2.2) := rfl
  rw [partialY, heq, deriv_neg_arg (fun y ↦ u (-r.1, y, r.2.2)) r.2.1]
  rfl

private lemma partialT_comp_parity (u : ℝ × ℝ × ℝ → ℝ) (r : ℝ × ℝ × ℝ) :
    partialT (u ∘ spatialParity) r = partialT u (spatialParity r) := rfl

private lemma dampDtIter_comp_parity (lam : ℝ) (n : ℕ) (u : ℝ × ℝ × ℝ → ℝ) :
    dampDtIter lam n (u ∘ spatialParity) = dampDtIter lam n u ∘ spatialParity := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext s
    simp only [dampDtIter, dampDt, ih, Function.comp_apply, partialT_comp_parity]

private lemma fourthOrderPdeOp_comp_parity (lam p c : ℝ) (u : ℝ × ℝ × ℝ → ℝ)
    (r : ℝ × ℝ × ℝ) :
    fourthOrderPdeOp lam p c (u ∘ spatialParity) r =
      fourthOrderPdeOp lam p c u (spatialParity r) := by
  have hpx : ∀ w : ℝ × ℝ × ℝ → ℝ, partialX (w ∘ spatialParity) =
      fun s ↦ -partialX w (spatialParity s) := fun w ↦ funext (partialX_comp_parity w)
  have hpy : ∀ w : ℝ × ℝ × ℝ → ℝ, partialY (w ∘ spatialParity) =
      fun s ↦ -partialY w (spatialParity s) := fun w ↦ funext (partialY_comp_parity w)
  have hpxx : ∀ w : ℝ × ℝ × ℝ → ℝ, partialX (partialX (w ∘ spatialParity)) =
      partialX (partialX w) ∘ spatialParity := by
    intro w; ext s
    have hneg : (fun x ↦ -partialX w (spatialParity (x, s.2.1, s.2.2))) =
        -fun x ↦ (partialX w ∘ spatialParity) (x, s.2.1, s.2.2) := rfl
    rw [hpx, partialX, hneg, deriv.neg, ← partialX, partialX_comp_parity, neg_neg]
    rfl
  have hpyy : ∀ w : ℝ × ℝ × ℝ → ℝ, partialY (partialY (w ∘ spatialParity)) =
      partialY (partialY w) ∘ spatialParity := by
    intro w; ext s
    have hneg : (fun y ↦ -partialY w (spatialParity (s.1, y, s.2.2))) =
        -fun y ↦ (partialY w ∘ spatialParity) (s.1, y, s.2.2) := rfl
    rw [hpy, partialY, hneg, deriv.neg, ← partialY, partialY_comp_parity, neg_neg]
    rfl
  have hpxy : ∀ w : ℝ × ℝ × ℝ → ℝ, partialX (partialY (w ∘ spatialParity)) =
      partialX (partialY w) ∘ spatialParity := by
    intro w; ext s
    have hneg : (fun x ↦ -partialY w (spatialParity (x, s.2.1, s.2.2))) =
        -fun x ↦ (partialY w ∘ spatialParity) (x, s.2.1, s.2.2) := rfl
    rw [hpy, partialX, hneg, deriv.neg, ← partialX, partialX_comp_parity, neg_neg]
    rfl
  have hxxyy : partialX (partialX (partialY (partialY (u ∘ spatialParity)))) =
      partialX (partialX (partialY (partialY u))) ∘ spatialParity := by
    rw [hpyy, hpxx]
  unfold fourthOrderPdeOp laplacianXY
  rw [dampDtIter_comp_parity, dampDtIter_comp_parity, hpxx, hpyy, hxxyy, hpxy]
  simp only [Function.comp_apply]

private lemma fourthOrderPdeOp_component_two {lam p c : ℝ}
    {f0 f1 f2 f3 : ℝ × ℝ × ℝ → ℝ}
    (h0 : ContDiff ℝ 4 f0) (h1 : ContDiff ℝ 4 f1)
    (h2 : ContDiff ℝ 4 f2) (h3 : ContDiff ℝ 4 f3)
    (hsys : SatisfiesDirSystem lam p c Set.univ f0 f1 f2 f3)
    (q : ℝ × ℝ × ℝ) :
    fourthOrderPdeOp lam p c f2 q = 0 := by
  have hP := contDiff_spatialParity.of_le (le_top : (4 : ℕ∞ω) ≤ ⊤)
  have hsysP : SatisfiesDirSystem lam p c Set.univ
      (f2 ∘ spatialParity) (f3 ∘ spatialParity) (f0 ∘ spatialParity) (f1 ∘ spatialParity) := by
    intro r _
    have hs := hsys (spatialParity r) trivial
    simp only [Function.comp_apply, partialT_comp_parity, partialX_comp_parity,
      partialY_comp_parity]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2]
  have hz := fourthOrderPdeOp_component_zero (h2.comp hP) (h3.comp hP) (h0.comp hP) (h1.comp hP)
    hsysP (spatialParity q)
  rw [fourthOrderPdeOp_comp_parity] at hz
  simpa [spatialParity] using hz

private lemma partialX_comp_swap (u : ℝ × ℝ × ℝ → ℝ) (r : ℝ × ℝ × ℝ) :
    partialX (u ∘ spatialSwap) r = partialY u (spatialSwap r) := rfl

private lemma partialY_comp_swap (u : ℝ × ℝ × ℝ → ℝ) (r : ℝ × ℝ × ℝ) :
    partialY (u ∘ spatialSwap) r = partialX u (spatialSwap r) := rfl

private lemma partialT_comp_swap (u : ℝ × ℝ × ℝ → ℝ) (r : ℝ × ℝ × ℝ) :
    partialT (u ∘ spatialSwap) r = partialT u (spatialSwap r) := rfl

private lemma dampDtIter_comp_swap (lam : ℝ) (n : ℕ) (u : ℝ × ℝ × ℝ → ℝ) :
    dampDtIter lam n (u ∘ spatialSwap) = dampDtIter lam n u ∘ spatialSwap := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext s
    simp only [dampDtIter, dampDt, ih, Function.comp_apply, partialT_comp_swap]

private lemma fourthOrderPdeOp_comp_swap (lam p c : ℝ) {u : ℝ × ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ 4 u) (r : ℝ × ℝ × ℝ) :
    fourthOrderPdeOp lam p c (u ∘ spatialSwap) r = fourthOrderPdeOp lam p c u (spatialSwap r) := by
  have hpxx : ∀ w : ℝ × ℝ × ℝ → ℝ, partialX (partialX (w ∘ spatialSwap)) =
      partialY (partialY w) ∘ spatialSwap := fun _ ↦ rfl
  have hpyy : ∀ w : ℝ × ℝ × ℝ → ℝ, partialY (partialY (w ∘ spatialSwap)) =
      partialX (partialX w) ∘ spatialSwap := fun _ ↦ rfl
  have hpxy : partialX (partialY (u ∘ spatialSwap)) = partialY (partialX u) ∘ spatialSwap := rfl
  have hxxyy : partialX (partialX (partialY (partialY (u ∘ spatialSwap)))) =
      partialY (partialY (partialX (partialX u))) ∘ spatialSwap := rfl
  unfold fourthOrderPdeOp laplacianXY
  rw [dampDtIter_comp_swap, dampDtIter_comp_swap, hpxx, hpyy, hxxyy, hpxy]
  simp only [Function.comp_apply]
  have hcomm1 : partialY (partialX u) (spatialSwap r) = partialX (partialY u) (spatialSwap r) :=
    (partialX_partialY_comm (hu.of_le (by decide)) (spatialSwap r)).symm
  have hcomm2 : partialY (partialY (partialX (partialX u))) (spatialSwap r) =
      partialX (partialX (partialY (partialY u))) (spatialSwap r) := by
    have h1' : partialY (partialX (partialX u)) = partialX (partialY (partialX u)) :=
      funext fun s ↦ (partialX_partialY_comm ((contDiff_partialX 3 hu).of_le (by decide)) s).symm
    have h2' : partialY (partialX u) = partialX (partialY u) :=
      funext fun s ↦ (partialX_partialY_comm (hu.of_le (by decide)) s).symm
    have h3' : partialY (partialX (partialY u)) = partialX (partialY (partialY u)) :=
      funext fun s ↦ (partialX_partialY_comm ((contDiff_partialY 3 hu).of_le (by decide)) s).symm
    rw [h1', h2',
      (partialX_partialY_comm (contDiff_partialX 2 (contDiff_partialY 3 hu))
        (spatialSwap r)).symm, h3']
  rw [hcomm1, hcomm2]
  ring

private lemma fourthOrderPdeOp_component_one {lam p c : ℝ}
    {f0 f1 f2 f3 : ℝ × ℝ × ℝ → ℝ}
    (h0 : ContDiff ℝ 4 f0) (h1 : ContDiff ℝ 4 f1)
    (h2 : ContDiff ℝ 4 f2) (h3 : ContDiff ℝ 4 f3)
    (hsys : SatisfiesDirSystem lam p c Set.univ f0 f1 f2 f3)
    (q : ℝ × ℝ × ℝ) :
    fourthOrderPdeOp lam p c f1 q = 0 := by
  have hS := contDiff_spatialSwap.of_le (le_top : (4 : ℕ∞ω) ≤ ⊤)
  have hsysS : SatisfiesDirSystem lam p c Set.univ
      (f1 ∘ spatialSwap) (f0 ∘ spatialSwap) (f3 ∘ spatialSwap) (f2 ∘ spatialSwap) := by
    intro r _
    have hs := hsys (spatialSwap r) trivial
    simp only [Function.comp_apply, partialT_comp_swap, partialX_comp_swap, partialY_comp_swap]
    exact ⟨hs.2.1, hs.1, hs.2.2.2, hs.2.2.1⟩
  have hz := fourthOrderPdeOp_component_zero (h1.comp hS) (h0.comp hS) (h3.comp hS) (h2.comp hS)
    hsysS (spatialSwap q)
  rw [fourthOrderPdeOp_comp_swap lam p c h1] at hz
  simpa [spatialSwap] using hz

private lemma fourthOrderPdeOp_component_three {lam p c : ℝ}
    {f0 f1 f2 f3 : ℝ × ℝ × ℝ → ℝ}
    (h0 : ContDiff ℝ 4 f0) (h1 : ContDiff ℝ 4 f1)
    (h2 : ContDiff ℝ 4 f2) (h3 : ContDiff ℝ 4 f3)
    (hsys : SatisfiesDirSystem lam p c Set.univ f0 f1 f2 f3)
    (q : ℝ × ℝ × ℝ) :
    fourthOrderPdeOp lam p c f3 q = 0 := by
  have hS := contDiff_spatialSwap.of_le (le_top : (4 : ℕ∞ω) ≤ ⊤)
  have hsysS : SatisfiesDirSystem lam p c Set.univ
      (f1 ∘ spatialSwap) (f0 ∘ spatialSwap) (f3 ∘ spatialSwap) (f2 ∘ spatialSwap) := by
    intro r _
    have hs := hsys (spatialSwap r) trivial
    simp only [Function.comp_apply, partialT_comp_swap, partialX_comp_swap, partialY_comp_swap]
    exact ⟨hs.2.1, hs.1, hs.2.2.2, hs.2.2.1⟩
  have hz := fourthOrderPdeOp_component_two (h1.comp hS) (h0.comp hS) (h3.comp hS) (h2.comp hS)
    hsysS (spatialSwap q)
  rw [fourthOrderPdeOp_comp_swap lam p c h3] at hz
  simpa [spatialSwap] using hz

/-- Elimination theorem (`\label{fsystem}` implies `\label{fourthpde}`): if `(f_0, f_1, f_2, f_3)`
is a `C^4` solution to the first-order system `\label{fsystem}` on `ℝ × ℝ × ℝ`, then the total
density `f = f_0 + f_1 + f_2 + f_3` satisfies the fourth-order hyperbolic PDE
`\label{fourthpde}`. -/
theorem satisfiesDirSystem_imp_fourthOrderPde {lam p c : ℝ}
    {f0 f1 f2 f3 : ℝ × ℝ × ℝ → ℝ}
    (h0 : ContDiff ℝ 4 f0) (h1 : ContDiff ℝ 4 f1)
    (h2 : ContDiff ℝ 4 f2) (h3 : ContDiff ℝ 4 f3)
    (hsys : SatisfiesDirSystem lam p c Set.univ f0 f1 f2 f3)
    (q : ℝ × ℝ × ℝ) :
    fourthOrderPdeOp lam p c (fun r ↦ f0 r + f1 r + f2 r + f3 r) q = 0 := by
  have heq : (fun r ↦ f0 r + f1 r + f2 r + f3 r) =
      fun r ↦ ((f0 r + f1 r) + f2 r) + f3 r := rfl
  rw [heq,
    fourthOrderPdeOp_add lam p c ((h0.add h1).add h2) h3 q,
    fourthOrderPdeOp_add lam p c (h0.add h1) h2 q,
    fourthOrderPdeOp_add lam p c h0 h1 q,
    fourthOrderPdeOp_component_zero h0 h1 h2 h3 hsys q,
    fourthOrderPdeOp_component_one h0 h1 h2 h3 hsys q,
    fourthOrderPdeOp_component_two h0 h1 h2 h3 hsys q,
    fourthOrderPdeOp_component_three h0 h1 h2 h3 hsys q]
  ring

end Papers.arxiv_2408_01825

end
