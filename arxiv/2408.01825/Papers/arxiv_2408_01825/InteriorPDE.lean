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
  Eq. (7) to Eq. (8).

## Source correspondence

* `MarchioneOrsingher_-_Arxiv.tex` (`arXiv:2408.01825`, Section 2):
  - Eq. (7): `SatisfiesDirSystem`.
  - Eq. (8): `fourthOrderPdeOp`, `satisfiesDirSystem_imp_fourthOrderPde`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ContDiff

namespace Papers.arxiv_2408_01825

/-! ### 1. Coordinate partial derivatives and first-order system -/

/-- Partial derivative with respect to `x` of a scalar field `(x, y, t) ↦ u (x, y, t)`. -/
def partialX (u : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  deriv (fun x ↦ u (x, p.2.1, p.2.2)) p.1

/-- Definitional unfolding of `partialX`. -/
theorem partialX_def (u : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    partialX u p = deriv (fun x ↦ u (x, p.2.1, p.2.2)) p.1 := by rfl

/-- Partial derivative with respect to `y` of a scalar field `(x, y, t) ↦ u (x, y, t)`. -/
def partialY (u : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  deriv (fun y ↦ u (p.1, y, p.2.2)) p.2.1

/-- Definitional unfolding of `partialY`. -/
theorem partialY_def (u : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    partialY u p = deriv (fun y ↦ u (p.1, y, p.2.2)) p.2.1 := by rfl

/-- Partial derivative with respect to `t` of a scalar field `(x, y, t) ↦ u (x, y, t)`. -/
def partialT (u : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  deriv (fun t ↦ u (p.1, p.2.1, t)) p.2.2

/-- Definitional unfolding of `partialT`. -/
theorem partialT_def (u : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    partialT u p = deriv (fun t ↦ u (p.1, p.2.1, t)) p.2.2 := by rfl

/-- Bivariate Laplacian `Δ u = ∂²u/∂x² + ∂²u/∂y²`. -/
def laplacianXY (u : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  partialX (partialX u) p + partialY (partialY u) p

/-- Definitional unfolding of `laplacianXY`. -/
theorem laplacianXY_def (u : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    laplacianXY u p = partialX (partialX u) p + partialY (partialY u) p := by rfl

private lemma partialX_congrOn {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    {u v : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ} (hp : p ∈ U) (h : Set.EqOn u v U) :
    partialX u p = partialX v p := by
  refine Filter.EventuallyEq.deriv_eq ?_
  have hcont : Continuous (fun x : ℝ ↦ (x, p.2.1, p.2.2)) :=
    continuous_id.prodMk continuous_const
  filter_upwards [(hU.preimage hcont).mem_nhds hp] with x hx
  exact h hx

private lemma partialY_congrOn {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    {u v : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ} (hp : p ∈ U) (h : Set.EqOn u v U) :
    partialY u p = partialY v p := by
  refine Filter.EventuallyEq.deriv_eq ?_
  have hcont : Continuous (fun y : ℝ ↦ (p.1, y, p.2.2)) :=
    continuous_const.prodMk (continuous_id.prodMk continuous_const)
  filter_upwards [(hU.preimage hcont).mem_nhds hp] with y hy
  exact h hy

private lemma partialT_congrOn {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    {u v : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ} (hp : p ∈ U) (h : Set.EqOn u v U) :
    partialT u p = partialT v p := by
  refine Filter.EventuallyEq.deriv_eq ?_
  have hcont : Continuous (fun t : ℝ ↦ (p.1, p.2.1, t)) :=
    continuous_const.prodMk (continuous_const.prodMk continuous_id)
  filter_upwards [(hU.preimage hcont).mem_nhds hp] with t ht
  exact h ht

private lemma hasDerivAt_partialX {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    {u : ℝ × ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 1 u U) {p : ℝ × ℝ × ℝ} (hp : p ∈ U) :
    HasDerivAt (fun x ↦ u (x, p.2.1, p.2.2)) (partialX u p) p.1 := by
  have hpath : ContDiff ℝ 1 (fun x : ℝ ↦ (x, p.2.1, p.2.2)) :=
    contDiff_id.prodMk (contDiff_const.prodMk contDiff_const)
  have hcat : ContDiffAt ℝ 1 (fun x ↦ u (x, p.2.1, p.2.2)) p.1 :=
    (hu.contDiffAt (hU.mem_nhds hp)).comp p.1 hpath.contDiffAt
  exact (hcat.differentiableAt one_ne_zero).hasDerivAt

private lemma hasDerivAt_partialY {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    {u : ℝ × ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 1 u U) {p : ℝ × ℝ × ℝ} (hp : p ∈ U) :
    HasDerivAt (fun y ↦ u (p.1, y, p.2.2)) (partialY u p) p.2.1 := by
  have hpath : ContDiff ℝ 1 (fun y : ℝ ↦ (p.1, y, p.2.2)) :=
    contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)
  have hcat : ContDiffAt ℝ 1 (fun y ↦ u (p.1, y, p.2.2)) p.2.1 :=
    (hu.contDiffAt (hU.mem_nhds hp)).comp p.2.1 hpath.contDiffAt
  exact (hcat.differentiableAt one_ne_zero).hasDerivAt

private lemma hasDerivAt_partialT {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    {u : ℝ × ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 1 u U) {p : ℝ × ℝ × ℝ} (hp : p ∈ U) :
    HasDerivAt (fun t ↦ u (p.1, p.2.1, t)) (partialT u p) p.2.2 := by
  have hpath : ContDiff ℝ 1 (fun t : ℝ ↦ (p.1, p.2.1, t)) :=
    contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)
  have hcat : ContDiffAt ℝ 1 (fun t ↦ u (p.1, p.2.1, t)) p.2.2 :=
    (hu.contDiffAt (hU.mem_nhds hp)).comp p.2.2 hpath.contDiffAt
  exact (hcat.differentiableAt one_ne_zero).hasDerivAt

private lemma contDiffOn_partialX (n : ℕ∞ω) {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    {u : ℝ × ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ (n + 1) u U) : ContDiffOn ℝ n (partialX u) U := by
  have heq : Set.EqOn (partialX u) (fun p ↦ fderiv ℝ u p (1, 0, 0)) U := by
    intro p hp
    have hpath : HasDerivAt (fun x : ℝ ↦ (x, p.2.1, p.2.2)) (1, 0, 0) p.1 :=
      (hasDerivAt_id p.1).prodMk
        ((hasDerivAt_const p.1 p.2.1).prodMk (hasDerivAt_const p.1 p.2.2))
    have hdiff : DifferentiableAt ℝ u p :=
      (hu.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
    exact (hdiff.hasFDerivAt.comp_hasDerivAt p.1 hpath).deriv
  exact ((hu.fderiv_of_isOpen hU le_rfl).clm_apply contDiffOn_const).congr heq

private lemma contDiffOn_partialY (n : ℕ∞ω) {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    {u : ℝ × ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ (n + 1) u U) : ContDiffOn ℝ n (partialY u) U := by
  have heq : Set.EqOn (partialY u) (fun p ↦ fderiv ℝ u p (0, 1, 0)) U := by
    intro p hp
    have hpath : HasDerivAt (fun y : ℝ ↦ (p.1, y, p.2.2)) (0, 1, 0) p.2.1 :=
      (hasDerivAt_const p.2.1 p.1).prodMk
        ((hasDerivAt_id p.2.1).prodMk (hasDerivAt_const p.2.1 p.2.2))
    have hdiff : DifferentiableAt ℝ u p :=
      (hu.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
    exact (hdiff.hasFDerivAt.comp_hasDerivAt p.2.1 hpath).deriv
  exact ((hu.fderiv_of_isOpen hU le_rfl).clm_apply contDiffOn_const).congr heq

private lemma contDiffOn_partialT (n : ℕ∞ω) {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    {u : ℝ × ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ (n + 1) u U) : ContDiffOn ℝ n (partialT u) U := by
  have heq : Set.EqOn (partialT u) (fun p ↦ fderiv ℝ u p (0, 0, 1)) U := by
    intro p hp
    have hpath : HasDerivAt (fun t : ℝ ↦ (p.1, p.2.1, t)) (0, 0, 1) p.2.2 :=
      (hasDerivAt_const p.2.2 p.1).prodMk
        ((hasDerivAt_const p.2.2 p.2.1).prodMk (hasDerivAt_id p.2.2))
    have hdiff : DifferentiableAt ℝ u p :=
      (hu.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
    exact (hdiff.hasFDerivAt.comp_hasDerivAt p.2.2 hpath).deriv
  exact ((hu.fderiv_of_isOpen hU le_rfl).clm_apply contDiffOn_const).congr heq

private lemma partialX_add {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    {u v : ℝ × ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 1 u U) (hv : ContDiffOn ℝ 1 v U)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ U) :
    partialX (fun q ↦ u q + v q) p = partialX u p + partialX v p :=
  ((hasDerivAt_partialX hU hu hp).add (hasDerivAt_partialX hU hv hp)).deriv

private lemma partialY_add {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    {u v : ℝ × ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 1 u U) (hv : ContDiffOn ℝ 1 v U)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ U) :
    partialY (fun q ↦ u q + v q) p = partialY u p + partialY v p :=
  ((hasDerivAt_partialY hU hu hp).add (hasDerivAt_partialY hU hv hp)).deriv

private lemma partialT_add {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    {u v : ℝ × ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 1 u U) (hv : ContDiffOn ℝ 1 v U)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ U) :
    partialT (fun q ↦ u q + v q) p = partialT u p + partialT v p :=
  ((hasDerivAt_partialT hU hu hp).add (hasDerivAt_partialT hU hv hp)).deriv

private lemma partialX_sub {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    {u v : ℝ × ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 1 u U) (hv : ContDiffOn ℝ 1 v U)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ U) :
    partialX (fun q ↦ u q - v q) p = partialX u p - partialX v p :=
  ((hasDerivAt_partialX hU hu hp).sub (hasDerivAt_partialX hU hv hp)).deriv

private lemma partialY_sub {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    {u v : ℝ × ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 1 u U) (hv : ContDiffOn ℝ 1 v U)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ U) :
    partialY (fun q ↦ u q - v q) p = partialY u p - partialY v p :=
  ((hasDerivAt_partialY hU hu hp).sub (hasDerivAt_partialY hU hv hp)).deriv

private lemma partialT_sub {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    {u v : ℝ × ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 1 u U) (hv : ContDiffOn ℝ 1 v U)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ U) :
    partialT (fun q ↦ u q - v q) p = partialT u p - partialT v p :=
  ((hasDerivAt_partialT hU hu hp).sub (hasDerivAt_partialT hU hv hp)).deriv

private lemma partialX_const_mul {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    {u : ℝ × ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 1 u U) (a : ℝ)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ U) : partialX (fun q ↦ a * u q) p = a * partialX u p :=
  ((hasDerivAt_partialX hU hu hp).const_mul a).deriv

private lemma partialY_const_mul {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    {u : ℝ × ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 1 u U) (a : ℝ)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ U) : partialY (fun q ↦ a * u q) p = a * partialY u p :=
  ((hasDerivAt_partialY hU hu hp).const_mul a).deriv

private lemma partialT_const_mul {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    {u : ℝ × ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 1 u U) (a : ℝ)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ U) : partialT (fun q ↦ a * u q) p = a * partialT u p :=
  ((hasDerivAt_partialT hU hu hp).const_mul a).deriv

private lemma partialX_partialY_comm {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    {u : ℝ × ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 2 u U) {p : ℝ × ℝ × ℝ} (hp : p ∈ U) :
    partialX (partialY u) p = partialY (partialX u) p := by
  have h12 : (1 : ℕ∞ω) ≤ 2 := by decide
  have hsymm : IsSymmSndFDerivAt ℝ u p :=
    (hu.contDiffAt (hU.mem_nhds hp)).isSymmSndFDerivAt (by simp)
  have hdf : DifferentiableAt ℝ (fderiv ℝ u) p :=
    ((hu.fderiv_of_isOpen hU (by decide)).contDiffAt (hU.mem_nhds hp)).differentiableAt
      one_ne_zero
  have hY_eq : Set.EqOn (partialY u) (fun q ↦ fderiv ℝ u q (0, 1, 0)) U := by
    intro q hq
    have hpath : HasDerivAt (fun y : ℝ ↦ (q.1, y, q.2.2)) (0, 1, 0) q.2.1 :=
      (hasDerivAt_const q.2.1 q.1).prodMk
        ((hasDerivAt_id q.2.1).prodMk (hasDerivAt_const q.2.1 q.2.2))
    have hdiff : DifferentiableAt ℝ u q :=
      (hu.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)
    exact (hdiff.hasFDerivAt.comp_hasDerivAt q.2.1 hpath).deriv
  have hX_eq : Set.EqOn (partialX u) (fun q ↦ fderiv ℝ u q (1, 0, 0)) U := by
    intro q hq
    have hpath : HasDerivAt (fun x : ℝ ↦ (x, q.2.1, q.2.2)) (1, 0, 0) q.1 :=
      (hasDerivAt_id q.1).prodMk
        ((hasDerivAt_const q.1 q.2.1).prodMk (hasDerivAt_const q.1 q.2.2))
    have hdiff : DifferentiableAt ℝ u q :=
      (hu.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)
    exact (hdiff.hasFDerivAt.comp_hasDerivAt q.1 hpath).deriv
  have h1 : partialX (partialY u) p = fderiv ℝ (fderiv ℝ u) p (1, 0, 0) (0, 1, 0) := by
    rw [partialX_congrOn hU hp hY_eq, partialX]
    have hpath : HasDerivAt (fun x : ℝ ↦ (x, p.2.1, p.2.2)) (1, 0, 0) p.1 :=
      (hasDerivAt_id p.1).prodMk
        ((hasDerivAt_const p.1 p.2.1).prodMk (hasDerivAt_const p.1 p.2.2))
    have hconst : DifferentiableAt ℝ (fun _ : ℝ × ℝ × ℝ ↦ ((0, 1, 0) : ℝ × ℝ × ℝ)) p :=
      differentiableAt_const _
    have hcomp := (hdf.clm_apply hconst).hasFDerivAt.comp_hasDerivAt p.1 hpath
    change deriv ((fun q ↦ fderiv ℝ u q (0, 1, 0)) ∘ fun x : ℝ ↦ (x, p.2.1, p.2.2)) p.1 = _
    rw [hcomp.deriv, fderiv_clm_apply hdf hconst]
    simp
  have h2 : partialY (partialX u) p = fderiv ℝ (fderiv ℝ u) p (0, 1, 0) (1, 0, 0) := by
    rw [partialY_congrOn hU hp hX_eq, partialY]
    have hpath : HasDerivAt (fun y : ℝ ↦ (p.1, y, p.2.2)) (0, 1, 0) p.2.1 :=
      (hasDerivAt_const p.2.1 p.1).prodMk
        ((hasDerivAt_id p.2.1).prodMk (hasDerivAt_const p.2.1 p.2.2))
    have hconst : DifferentiableAt ℝ (fun _ : ℝ × ℝ × ℝ ↦ ((1, 0, 0) : ℝ × ℝ × ℝ)) p :=
      differentiableAt_const _
    have hcomp := (hdf.clm_apply hconst).hasFDerivAt.comp_hasDerivAt p.2.1 hpath
    change deriv ((fun q ↦ fderiv ℝ u q (1, 0, 0)) ∘ fun y : ℝ ↦ (p.1, y, p.2.2)) p.2.1 = _
    rw [hcomp.deriv, fderiv_clm_apply hdf hconst]
    simp
  rw [h1, h2, hsymm.eq]

private lemma partialX_partialT_comm {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    {u : ℝ × ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 2 u U) {p : ℝ × ℝ × ℝ} (hp : p ∈ U) :
    partialX (partialT u) p = partialT (partialX u) p := by
  have hsymm : IsSymmSndFDerivAt ℝ u p :=
    (hu.contDiffAt (hU.mem_nhds hp)).isSymmSndFDerivAt (by simp)
  have hdf : DifferentiableAt ℝ (fderiv ℝ u) p :=
    ((hu.fderiv_of_isOpen hU (by decide)).contDiffAt (hU.mem_nhds hp)).differentiableAt
      one_ne_zero
  have hT_eq : Set.EqOn (partialT u) (fun q ↦ fderiv ℝ u q (0, 0, 1)) U := by
    intro q hq
    have hpath : HasDerivAt (fun t : ℝ ↦ (q.1, q.2.1, t)) (0, 0, 1) q.2.2 :=
      (hasDerivAt_const q.2.2 q.1).prodMk
        ((hasDerivAt_const q.2.2 q.2.1).prodMk (hasDerivAt_id q.2.2))
    have hdiff : DifferentiableAt ℝ u q :=
      (hu.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)
    exact (hdiff.hasFDerivAt.comp_hasDerivAt q.2.2 hpath).deriv
  have hX_eq : Set.EqOn (partialX u) (fun q ↦ fderiv ℝ u q (1, 0, 0)) U := by
    intro q hq
    have hpath : HasDerivAt (fun x : ℝ ↦ (x, q.2.1, q.2.2)) (1, 0, 0) q.1 :=
      (hasDerivAt_id q.1).prodMk
        ((hasDerivAt_const q.1 q.2.1).prodMk (hasDerivAt_const q.1 q.2.2))
    have hdiff : DifferentiableAt ℝ u q :=
      (hu.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)
    exact (hdiff.hasFDerivAt.comp_hasDerivAt q.1 hpath).deriv
  have h1 : partialX (partialT u) p = fderiv ℝ (fderiv ℝ u) p (1, 0, 0) (0, 0, 1) := by
    rw [partialX_congrOn hU hp hT_eq, partialX]
    have hpath : HasDerivAt (fun x : ℝ ↦ (x, p.2.1, p.2.2)) (1, 0, 0) p.1 :=
      (hasDerivAt_id p.1).prodMk
        ((hasDerivAt_const p.1 p.2.1).prodMk (hasDerivAt_const p.1 p.2.2))
    have hconst : DifferentiableAt ℝ (fun _ : ℝ × ℝ × ℝ ↦ ((0, 0, 1) : ℝ × ℝ × ℝ)) p :=
      differentiableAt_const _
    have hcomp := (hdf.clm_apply hconst).hasFDerivAt.comp_hasDerivAt p.1 hpath
    change deriv ((fun q ↦ fderiv ℝ u q (0, 0, 1)) ∘ fun x : ℝ ↦ (x, p.2.1, p.2.2)) p.1 = _
    rw [hcomp.deriv, fderiv_clm_apply hdf hconst]
    simp
  have h2 : partialT (partialX u) p = fderiv ℝ (fderiv ℝ u) p (0, 0, 1) (1, 0, 0) := by
    rw [partialT_congrOn hU hp hX_eq, partialT]
    have hpath : HasDerivAt (fun t : ℝ ↦ (p.1, p.2.1, t)) (0, 0, 1) p.2.2 :=
      (hasDerivAt_const p.2.2 p.1).prodMk
        ((hasDerivAt_const p.2.2 p.2.1).prodMk (hasDerivAt_id p.2.2))
    have hconst : DifferentiableAt ℝ (fun _ : ℝ × ℝ × ℝ ↦ ((1, 0, 0) : ℝ × ℝ × ℝ)) p :=
      differentiableAt_const _
    have hcomp := (hdf.clm_apply hconst).hasFDerivAt.comp_hasDerivAt p.2.2 hpath
    change deriv ((fun q ↦ fderiv ℝ u q (1, 0, 0)) ∘ fun t : ℝ ↦ (p.1, p.2.1, t)) p.2.2 = _
    rw [hcomp.deriv, fderiv_clm_apply hdf hconst]
    simp
  rw [h1, h2, hsymm.eq]

private lemma partialY_partialT_comm {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    {u : ℝ × ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 2 u U) {p : ℝ × ℝ × ℝ} (hp : p ∈ U) :
    partialY (partialT u) p = partialT (partialY u) p := by
  have hsymm : IsSymmSndFDerivAt ℝ u p :=
    (hu.contDiffAt (hU.mem_nhds hp)).isSymmSndFDerivAt (by simp)
  have hdf : DifferentiableAt ℝ (fderiv ℝ u) p :=
    ((hu.fderiv_of_isOpen hU (by decide)).contDiffAt (hU.mem_nhds hp)).differentiableAt
      one_ne_zero
  have hT_eq : Set.EqOn (partialT u) (fun q ↦ fderiv ℝ u q (0, 0, 1)) U := by
    intro q hq
    have hpath : HasDerivAt (fun t : ℝ ↦ (q.1, q.2.1, t)) (0, 0, 1) q.2.2 :=
      (hasDerivAt_const q.2.2 q.1).prodMk
        ((hasDerivAt_const q.2.2 q.2.1).prodMk (hasDerivAt_id q.2.2))
    have hdiff : DifferentiableAt ℝ u q :=
      (hu.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)
    exact (hdiff.hasFDerivAt.comp_hasDerivAt q.2.2 hpath).deriv
  have hY_eq : Set.EqOn (partialY u) (fun q ↦ fderiv ℝ u q (0, 1, 0)) U := by
    intro q hq
    have hpath : HasDerivAt (fun y : ℝ ↦ (q.1, y, q.2.2)) (0, 1, 0) q.2.1 :=
      (hasDerivAt_const q.2.1 q.1).prodMk
        ((hasDerivAt_id q.2.1).prodMk (hasDerivAt_const q.2.1 q.2.2))
    have hdiff : DifferentiableAt ℝ u q :=
      (hu.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)
    exact (hdiff.hasFDerivAt.comp_hasDerivAt q.2.1 hpath).deriv
  have h1 : partialY (partialT u) p = fderiv ℝ (fderiv ℝ u) p (0, 1, 0) (0, 0, 1) := by
    rw [partialY_congrOn hU hp hT_eq, partialY]
    have hpath : HasDerivAt (fun y : ℝ ↦ (p.1, y, p.2.2)) (0, 1, 0) p.2.1 :=
      (hasDerivAt_const p.2.1 p.1).prodMk
        ((hasDerivAt_id p.2.1).prodMk (hasDerivAt_const p.2.1 p.2.2))
    have hconst : DifferentiableAt ℝ (fun _ : ℝ × ℝ × ℝ ↦ ((0, 0, 1) : ℝ × ℝ × ℝ)) p :=
      differentiableAt_const _
    have hcomp := (hdf.clm_apply hconst).hasFDerivAt.comp_hasDerivAt p.2.1 hpath
    change deriv ((fun q ↦ fderiv ℝ u q (0, 0, 1)) ∘ fun y : ℝ ↦ (p.1, y, p.2.2)) p.2.1 = _
    rw [hcomp.deriv, fderiv_clm_apply hdf hconst]
    simp
  have h2 : partialT (partialY u) p = fderiv ℝ (fderiv ℝ u) p (0, 0, 1) (0, 1, 0) := by
    rw [partialT_congrOn hU hp hY_eq, partialT]
    have hpath : HasDerivAt (fun t : ℝ ↦ (p.1, p.2.1, t)) (0, 0, 1) p.2.2 :=
      (hasDerivAt_const p.2.2 p.1).prodMk
        ((hasDerivAt_const p.2.2 p.2.1).prodMk (hasDerivAt_id p.2.2))
    have hconst : DifferentiableAt ℝ (fun _ : ℝ × ℝ × ℝ ↦ ((0, 1, 0) : ℝ × ℝ × ℝ)) p :=
      differentiableAt_const _
    have hcomp := (hdf.clm_apply hconst).hasFDerivAt.comp_hasDerivAt p.2.2 hpath
    change deriv ((fun q ↦ fderiv ℝ u q (0, 1, 0)) ∘ fun t : ℝ ↦ (p.1, p.2.1, t)) p.2.2 = _
    rw [hcomp.deriv, fderiv_clm_apply hdf hconst]
    simp
  rw [h1, h2, hsymm.eq]

/-- First-order forward Kolmogorov PDE system satisfied by the four
directional probability densities `f_0, f_1, f_2, f_3` on an open set `U ⊆ ℝ × ℝ × ℝ`. -/
def SatisfiesDirSystem (lam p c : ℝ) (U : Set (ℝ × ℝ × ℝ))
    (f0 f1 f2 f3 : ℝ × ℝ × ℝ → ℝ) : Prop :=
  ∀ q ∈ U,
    partialT f0 q = -c * partialX f0 q + lam * p * f1 q + lam * (1 - p) * f3 q - lam * f0 q ∧
    partialT f1 q = -c * partialY f1 q + lam * p * f0 q + lam * (1 - p) * f2 q - lam * f1 q ∧
    partialT f2 q = c * partialX f2 q + lam * (1 - p) * f1 q + lam * p * f3 q - lam * f2 q ∧
    partialT f3 q = c * partialY f3 q + lam * (1 - p) * f0 q + lam * p * f2 q - lam * f3 q

/-- Definitional unfolding of `SatisfiesDirSystem`. -/
theorem satisfiesDirSystem_def (lam p c : ℝ) (U : Set (ℝ × ℝ × ℝ))
    (f0 f1 f2 f3 : ℝ × ℝ × ℝ → ℝ) :
    SatisfiesDirSystem lam p c U f0 f1 f2 f3 ↔
      ∀ q ∈ U,
        partialT f0 q =
          -c * partialX f0 q + lam * p * f1 q + lam * (1 - p) * f3 q - lam * f0 q ∧
        partialT f1 q =
          -c * partialY f1 q + lam * p * f0 q + lam * (1 - p) * f2 q - lam * f1 q ∧
        partialT f2 q =
          c * partialX f2 q + lam * (1 - p) * f1 q + lam * p * f3 q - lam * f2 q ∧
        partialT f3 q =
          c * partialY f3 q + lam * (1 - p) * f0 q + lam * p * f2 q - lam * f3 q := by
  exact Iff.rfl

/-- Damped time derivative `(∂/∂t + λ) u`. -/
def dampDt (lam : ℝ) (u : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  partialT u q + lam * u q

/-- Definitional unfolding of `dampDt`. -/
theorem dampDt_def (lam : ℝ) (u : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) :
    dampDt lam u q = partialT u q + lam * u q := by rfl

private lemma dampDt_congrOn (lam : ℝ) {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    {u v : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ} (hp : p ∈ U) (h : Set.EqOn u v U) :
    dampDt lam u p = dampDt lam v p := by
  simp only [dampDt, partialT_congrOn hU hp h, h hp]

/-- Iterated damped time derivative `(∂/∂t + λ)^n u`. -/
def dampDtIter (lam : ℝ) : ℕ → (ℝ × ℝ × ℝ → ℝ) → ℝ × ℝ × ℝ → ℝ
  | 0, u => u
  | n + 1, u => dampDt lam (dampDtIter lam n u)

@[simp]
theorem dampDtIter_zero (lam : ℝ) (u : ℝ × ℝ × ℝ → ℝ) :
    dampDtIter lam 0 u = u := by rfl

@[simp]
theorem dampDtIter_succ (lam : ℝ) (n : ℕ) (u : ℝ × ℝ × ℝ → ℝ) :
    dampDtIter lam (n + 1) u = dampDt lam (dampDtIter lam n u) := by rfl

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
        lam ^ 4 * (1 - 2 * p) ^ 2 * f q := by rfl

private lemma fourthOrderPdeOp_add (lam p c : ℝ) {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    {u v : ℝ × ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 4 u U) (hv : ContDiffOn ℝ 4 v U)
    {q : ℝ × ℝ × ℝ} (hq : q ∈ U) :
    fourthOrderPdeOp lam p c (fun r ↦ u r + v r) q =
      fourthOrderPdeOp lam p c u q + fourthOrderPdeOp lam p c v q := by
  have hu1 := contDiffOn_partialT 3 hU hu
  have hv1 := contDiffOn_partialT 3 hU hv
  have hd1u : ContDiffOn ℝ 3 (dampDtIter lam 1 u) U :=
    hu1.add (contDiffOn_const.mul (hu.of_le (by decide)))
  have hd1v : ContDiffOn ℝ 3 (dampDtIter lam 1 v) U :=
    hv1.add (contDiffOn_const.mul (hv.of_le (by decide)))
  have hd2u : ContDiffOn ℝ 2 (dampDtIter lam 2 u) U :=
    (contDiffOn_partialT 2 hU hd1u).add (contDiffOn_const.mul (hd1u.of_le (by decide)))
  have hd2v : ContDiffOn ℝ 2 (dampDtIter lam 2 v) U :=
    (contDiffOn_partialT 2 hU hd1v).add (contDiffOn_const.mul (hd1v.of_le (by decide)))
  have hd3u : ContDiffOn ℝ 1 (dampDtIter lam 3 u) U :=
    (contDiffOn_partialT 1 hU hd2u).add (contDiffOn_const.mul (hd2u.of_le (by decide)))
  have hd3v : ContDiffOn ℝ 1 (dampDtIter lam 3 v) U :=
    (contDiffOn_partialT 1 hU hd2v).add (contDiffOn_const.mul (hd2v.of_le (by decide)))
  have hd1_eq : Set.EqOn (dampDtIter lam 1 (fun r ↦ u r + v r))
      (fun r ↦ dampDtIter lam 1 u r + dampDtIter lam 1 v r) U := by
    intro r hr; dsimp only [dampDtIter, dampDt]
    rw [partialT_add hU (hu.of_le (by decide)) (hv.of_le (by decide)) hr]; ring
  have hd2_eq : Set.EqOn (dampDtIter lam 2 (fun r ↦ u r + v r))
      (fun r ↦ dampDtIter lam 2 u r + dampDtIter lam 2 v r) U := by
    intro r hr
    change dampDt lam (dampDtIter lam 1 (fun s ↦ u s + v s)) r =
      dampDt lam (dampDtIter lam 1 u) r + dampDt lam (dampDtIter lam 1 v) r
    rw [dampDt_congrOn lam hU hr hd1_eq]; dsimp only [dampDt]
    rw [partialT_add hU (hd1u.of_le (by decide)) (hd1v.of_le (by decide)) hr]; ring
  have hd3_eq : Set.EqOn (dampDtIter lam 3 (fun r ↦ u r + v r))
      (fun r ↦ dampDtIter lam 3 u r + dampDtIter lam 3 v r) U := by
    intro r hr
    change dampDt lam (dampDtIter lam 2 (fun s ↦ u s + v s)) r =
      dampDt lam (dampDtIter lam 2 u) r + dampDt lam (dampDtIter lam 2 v) r
    rw [dampDt_congrOn lam hU hr hd2_eq]; dsimp only [dampDt]
    rw [partialT_add hU (hd2u.of_le (by decide)) (hd2v.of_le (by decide)) hr]; ring
  have hd4_eq : dampDtIter lam 4 (fun r ↦ u r + v r) q =
      dampDtIter lam 4 u q + dampDtIter lam 4 v q := by
    change dampDt lam (dampDtIter lam 3 (fun s ↦ u s + v s)) q =
      dampDt lam (dampDtIter lam 3 u) q + dampDt lam (dampDtIter lam 3 v) q
    rw [dampDt_congrOn lam hU hq hd3_eq]; dsimp only [dampDt]
    rw [partialT_add hU hd3u hd3v hq]; ring
  have hx1_d2 : Set.EqOn (partialX (dampDtIter lam 2 (fun r ↦ u r + v r)))
      (fun r ↦ partialX (dampDtIter lam 2 u) r + partialX (dampDtIter lam 2 v) r) U := by
    intro r hr
    rw [partialX_congrOn hU hr hd2_eq,
      partialX_add hU (hd2u.of_le (by decide)) (hd2v.of_le (by decide)) hr]
  have hy1_d2 : Set.EqOn (partialY (dampDtIter lam 2 (fun r ↦ u r + v r)))
      (fun r ↦ partialY (dampDtIter lam 2 u) r + partialY (dampDtIter lam 2 v) r) U := by
    intro r hr
    rw [partialY_congrOn hU hr hd2_eq,
      partialY_add hU (hd2u.of_le (by decide)) (hd2v.of_le (by decide)) hr]
  have hy1_eq : Set.EqOn (partialY (fun r ↦ u r + v r))
      (fun r ↦ partialY u r + partialY v r) U :=
    fun r hr ↦ partialY_add hU (hu.of_le (by decide)) (hv.of_le (by decide)) hr
  have hy2_eq : Set.EqOn (partialY (partialY (fun r ↦ u r + v r)))
      (fun r ↦ partialY (partialY u) r + partialY (partialY v) r) U := by
    intro r hr
    rw [partialY_congrOn hU hr hy1_eq]
    exact partialY_add hU ((contDiffOn_partialY 3 hU hu).of_le (by decide))
      ((contDiffOn_partialY 3 hU hv).of_le (by decide)) hr
  have hxy2_eq : Set.EqOn (partialX (partialY (partialY (fun r ↦ u r + v r))))
      (fun r ↦ partialX (partialY (partialY u)) r + partialX (partialY (partialY v)) r) U := by
    intro r hr
    rw [partialX_congrOn hU hr hy2_eq]
    exact partialX_add hU
      ((contDiffOn_partialY 2 hU (contDiffOn_partialY 3 hU hu)).of_le (by decide))
      ((contDiffOn_partialY 2 hU (contDiffOn_partialY 3 hU hv)).of_le (by decide)) hr
  dsimp only [fourthOrderPdeOp, laplacianXY]
  rw [hd4_eq, hd2_eq hq,
    partialX_congrOn hU hq hx1_d2,
    partialX_add hU (contDiffOn_partialX 1 hU hd2u) (contDiffOn_partialX 1 hU hd2v) hq,
    partialY_congrOn hU hq hy1_d2,
    partialY_add hU (contDiffOn_partialY 1 hU hd2u) (contDiffOn_partialY 1 hU hd2v) hq,
    partialX_congrOn hU hq hxy2_eq,
    partialX_add hU
      (contDiffOn_partialX 1 hU (contDiffOn_partialY 2 hU (contDiffOn_partialY 3 hU hu)))
      (contDiffOn_partialX 1 hU (contDiffOn_partialY 2 hU (contDiffOn_partialY 3 hU hv))) hq,
    partialX_congrOn hU hq hy1_eq,
    partialX_add hU ((contDiffOn_partialY 3 hU hu).of_le (by decide))
      ((contDiffOn_partialY 3 hU hv).of_le (by decide)) hq]
  ring

private lemma fourthOrderPdeOp_component_zero {lam p c : ℝ} {U : Set (ℝ × ℝ × ℝ)}
    (hU : IsOpen U) {f0 f1 f2 f3 : ℝ × ℝ × ℝ → ℝ}
    (h0 : ContDiffOn ℝ 4 f0 U) (h1 : ContDiffOn ℝ 4 f1 U)
    (h2 : ContDiffOn ℝ 4 f2 U) (h3 : ContDiffOn ℝ 4 f3 U)
    (hsys : SatisfiesDirSystem lam p c U f0 f1 f2 f3)
    {q : ℝ × ℝ × ℝ} (hq : q ∈ U) :
    fourthOrderPdeOp lam p c f0 q = 0 := by
  let opXp : (ℝ × ℝ × ℝ → ℝ) → ℝ × ℝ × ℝ → ℝ := fun u r ↦ dampDt lam u r + c * partialX u r
  let opXm : (ℝ × ℝ × ℝ → ℝ) → ℝ × ℝ × ℝ → ℝ := fun u r ↦ dampDt lam u r - c * partialX u r
  let opYp : (ℝ × ℝ × ℝ → ℝ) → ℝ × ℝ × ℝ → ℝ := fun u r ↦ dampDt lam u r + c * partialY u r
  let opYm : (ℝ × ℝ × ℝ → ℝ) → ℝ × ℝ × ℝ → ℝ := fun u r ↦ dampDt lam u r - c * partialY u r
  have opXp_congrOn : ∀ {u v : ℝ × ℝ × ℝ → ℝ} {r : ℝ × ℝ × ℝ}, r ∈ U →
      Set.EqOn u v U → opXp u r = opXp v r := fun hr h ↦ by
    simp only [opXp, dampDt_congrOn lam hU hr h, partialX_congrOn hU hr h]
  have opXm_congrOn : ∀ {u v : ℝ × ℝ × ℝ → ℝ} {r : ℝ × ℝ × ℝ}, r ∈ U →
      Set.EqOn u v U → opXm u r = opXm v r := fun hr h ↦ by
    simp only [opXm, dampDt_congrOn lam hU hr h, partialX_congrOn hU hr h]
  have opYp_congrOn : ∀ {u v : ℝ × ℝ × ℝ → ℝ} {r : ℝ × ℝ × ℝ}, r ∈ U →
      Set.EqOn u v U → opYp u r = opYp v r := fun hr h ↦ by
    simp only [opYp, dampDt_congrOn lam hU hr h, partialY_congrOn hU hr h]
  have opYm_congrOn : ∀ {u v : ℝ × ℝ × ℝ → ℝ} {r : ℝ × ℝ × ℝ}, r ∈ U →
      Set.EqOn u v U → opYm u r = opYm v r := fun hr h ↦ by
    simp only [opYm, dampDt_congrOn lam hU hr h, partialY_congrOn hU hr h]
  have cd_Xp : ∀ {n : ℕ∞ω} {u : ℝ × ℝ × ℝ → ℝ},
      ContDiffOn ℝ (n + 1) u U → ContDiffOn ℝ n (opXp u) U :=
    fun hu ↦ ((contDiffOn_partialT _ hU hu).add
      (contDiffOn_const.mul (hu.of_le le_self_add))).add
      (contDiffOn_const.mul (contDiffOn_partialX _ hU hu))
  have cd_Xm : ∀ {n : ℕ∞ω} {u : ℝ × ℝ × ℝ → ℝ},
      ContDiffOn ℝ (n + 1) u U → ContDiffOn ℝ n (opXm u) U :=
    fun hu ↦ ((contDiffOn_partialT _ hU hu).add
      (contDiffOn_const.mul (hu.of_le le_self_add))).sub
      (contDiffOn_const.mul (contDiffOn_partialX _ hU hu))
  have cd_Yp : ∀ {n : ℕ∞ω} {u : ℝ × ℝ × ℝ → ℝ},
      ContDiffOn ℝ (n + 1) u U → ContDiffOn ℝ n (opYp u) U :=
    fun hu ↦ ((contDiffOn_partialT _ hU hu).add
      (contDiffOn_const.mul (hu.of_le le_self_add))).add
      (contDiffOn_const.mul (contDiffOn_partialY _ hU hu))
  have cd_Ym : ∀ {n : ℕ∞ω} {u : ℝ × ℝ × ℝ → ℝ},
      ContDiffOn ℝ (n + 1) u U → ContDiffOn ℝ n (opYm u) U :=
    fun hu ↦ ((contDiffOn_partialT _ hU hu).add
      (contDiffOn_const.mul (hu.of_le le_self_add))).sub
      (contDiffOn_const.mul (contDiffOn_partialY _ hU hu))
  have Xp_sub : ∀ {u v : ℝ × ℝ × ℝ → ℝ}, ContDiffOn ℝ 1 u U → ContDiffOn ℝ 1 v U →
      ∀ {r}, r ∈ U → opXp (fun s ↦ u s - v s) r = opXp u r - opXp v r := by
    intro u v hu hv r hr
    simp only [opXp, dampDt, partialT_sub hU hu hv hr, partialX_sub hU hu hv hr]; ring
  have Xp_cmul : ∀ {u : ℝ × ℝ × ℝ → ℝ}, ContDiffOn ℝ 1 u U → ∀ (a : ℝ) {r}, r ∈ U →
      opXp (fun s ↦ a * u s) r = a * opXp u r := by
    intro u hu a r hr
    simp only [opXp, dampDt, partialT_const_mul hU hu a hr, partialX_const_mul hU hu a hr]; ring
  have Xm_sub : ∀ {u v : ℝ × ℝ × ℝ → ℝ}, ContDiffOn ℝ 1 u U → ContDiffOn ℝ 1 v U →
      ∀ {r}, r ∈ U → opXm (fun s ↦ u s - v s) r = opXm u r - opXm v r := by
    intro u v hu hv r hr
    simp only [opXm, dampDt, partialT_sub hU hu hv hr, partialX_sub hU hu hv hr]; ring
  have Xm_cmul : ∀ {u : ℝ × ℝ × ℝ → ℝ}, ContDiffOn ℝ 1 u U → ∀ (a : ℝ) {r}, r ∈ U →
      opXm (fun s ↦ a * u s) r = a * opXm u r := by
    intro u hu a r hr
    simp only [opXm, dampDt, partialT_const_mul hU hu a hr, partialX_const_mul hU hu a hr]; ring
  have Yp_sub : ∀ {u v : ℝ × ℝ × ℝ → ℝ}, ContDiffOn ℝ 1 u U → ContDiffOn ℝ 1 v U →
      ∀ {r}, r ∈ U → opYp (fun s ↦ u s - v s) r = opYp u r - opYp v r := by
    intro u v hu hv r hr
    simp only [opYp, dampDt, partialT_sub hU hu hv hr, partialY_sub hU hu hv hr]; ring
  have Yp_cmul : ∀ {u : ℝ × ℝ × ℝ → ℝ}, ContDiffOn ℝ 1 u U → ∀ (a : ℝ) {r}, r ∈ U →
      opYp (fun s ↦ a * u s) r = a * opYp u r := by
    intro u hu a r hr
    simp only [opYp, dampDt, partialT_const_mul hU hu a hr, partialY_const_mul hU hu a hr]; ring
  have Ym_sub : ∀ {u v : ℝ × ℝ × ℝ → ℝ}, ContDiffOn ℝ 1 u U → ContDiffOn ℝ 1 v U →
      ∀ {r}, r ∈ U → opYm (fun s ↦ u s - v s) r = opYm u r - opYm v r := by
    intro u v hu hv r hr
    simp only [opYm, dampDt, partialT_sub hU hu hv hr, partialY_sub hU hu hv hr]; ring
  have Ym_cmul : ∀ {u : ℝ × ℝ × ℝ → ℝ}, ContDiffOn ℝ 1 u U → ∀ (a : ℝ) {r}, r ∈ U →
      opYm (fun s ↦ a * u s) r = a * opYm u r := by
    intro u hu a r hr
    simp only [opYm, dampDt, partialT_const_mul hU hu a hr, partialY_const_mul hU hu a hr]; ring
  have dt_add : ∀ {u v : ℝ × ℝ × ℝ → ℝ}, ContDiffOn ℝ 1 u U → ContDiffOn ℝ 1 v U →
      ∀ {r}, r ∈ U → dampDt lam (fun s ↦ u s + v s) r = dampDt lam u r + dampDt lam v r := by
    intro u v hu hv r hr; simp only [dampDt, partialT_add hU hu hv hr]; ring
  have dt_sub : ∀ {u v : ℝ × ℝ × ℝ → ℝ}, ContDiffOn ℝ 1 u U → ContDiffOn ℝ 1 v U →
      ∀ {r}, r ∈ U → dampDt lam (fun s ↦ u s - v s) r = dampDt lam u r - dampDt lam v r := by
    intro u v hu hv r hr; simp only [dampDt, partialT_sub hU hu hv hr]; ring
  have dt_cmul : ∀ {u : ℝ × ℝ × ℝ → ℝ}, ContDiffOn ℝ 1 u U → ∀ (a : ℝ) {r}, r ∈ U →
      dampDt lam (fun s ↦ a * u s) r = a * dampDt lam u r := by
    intro u hu a r hr; simp only [dampDt, partialT_const_mul hU hu a hr]; ring
  have damp_px : ∀ {u : ℝ × ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 u U → ∀ {r}, r ∈ U →
      dampDt lam (partialX u) r = partialX (dampDt lam u) r := by
    intro u hu r hr
    have hu1 : ContDiffOn ℝ 1 u U := hu.of_le (by decide)
    have htu : ContDiffOn ℝ 1 (partialT u) U := contDiffOn_partialT 1 hU hu
    have hdef : dampDt lam u = fun s ↦ partialT u s + lam * u s := rfl
    dsimp only [dampDt]
    rw [hdef, (partialX_partialT_comm hU hu hr).symm,
      partialX_add hU htu (contDiffOn_const.mul hu1) hr, partialX_const_mul hU hu1 lam hr]
  have damp_py : ∀ {u : ℝ × ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 u U → ∀ {r}, r ∈ U →
      dampDt lam (partialY u) r = partialY (dampDt lam u) r := by
    intro u hu r hr
    have hu1 : ContDiffOn ℝ 1 u U := hu.of_le (by decide)
    have htu : ContDiffOn ℝ 1 (partialT u) U := contDiffOn_partialT 1 hU hu
    have hdef : dampDt lam u = fun s ↦ partialT u s + lam * u s := rfl
    dsimp only [dampDt]
    rw [hdef, (partialY_partialT_comm hU hu hr).symm,
      partialY_add hU htu (contDiffOn_const.mul hu1) hr, partialY_const_mul hU hu1 lam hr]
  have comm_Xp_Yp : ∀ {u : ℝ × ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 u U → ∀ {r}, r ∈ U →
      opXp (opYp u) r = opYp (opXp u) r := by
    intro u hu r hr
    have hyu : ContDiffOn ℝ 1 (partialY u) U := contDiffOn_partialY 1 hU hu
    have hxu : ContDiffOn ℝ 1 (partialX u) U := contDiffOn_partialX 1 hU hu
    have hdtu : ContDiffOn ℝ 1 (dampDt lam u) U :=
      (contDiffOn_partialT 1 hU hu).add (contDiffOn_const.mul (hu.of_le (by decide)))
    dsimp only [opXp, opYp]
    rw [dt_add hdtu (contDiffOn_const.mul hyu) hr, dt_cmul hyu c hr,
      dt_add hdtu (contDiffOn_const.mul hxu) hr, dt_cmul hxu c hr,
      damp_px hu hr, damp_py hu hr,
      partialX_add hU hdtu (contDiffOn_const.mul hyu) hr, partialX_const_mul hU hyu c hr,
      partialY_add hU hdtu (contDiffOn_const.mul hxu) hr, partialY_const_mul hU hxu c hr,
      partialX_partialY_comm hU hu hr]
    ring
  have comm_Xp_Ym : ∀ {u : ℝ × ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 u U → ∀ {r}, r ∈ U →
      opXp (opYm u) r = opYm (opXp u) r := by
    intro u hu r hr
    have hyu : ContDiffOn ℝ 1 (partialY u) U := contDiffOn_partialY 1 hU hu
    have hxu : ContDiffOn ℝ 1 (partialX u) U := contDiffOn_partialX 1 hU hu
    have hdtu : ContDiffOn ℝ 1 (dampDt lam u) U :=
      (contDiffOn_partialT 1 hU hu).add (contDiffOn_const.mul (hu.of_le (by decide)))
    dsimp only [opXp, opYm]
    rw [dt_sub hdtu (contDiffOn_const.mul hyu) hr, dt_cmul hyu c hr,
      dt_add hdtu (contDiffOn_const.mul hxu) hr, dt_cmul hxu c hr,
      damp_px hu hr, damp_py hu hr,
      partialX_sub hU hdtu (contDiffOn_const.mul hyu) hr, partialX_const_mul hU hyu c hr,
      partialY_add hU hdtu (contDiffOn_const.mul hxu) hr, partialY_const_mul hU hxu c hr,
      partialX_partialY_comm hU hu hr]
    ring
  have comm_Xm_Yp : ∀ {u : ℝ × ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 u U → ∀ {r}, r ∈ U →
      opXm (opYp u) r = opYp (opXm u) r := by
    intro u hu r hr
    have hyu : ContDiffOn ℝ 1 (partialY u) U := contDiffOn_partialY 1 hU hu
    have hxu : ContDiffOn ℝ 1 (partialX u) U := contDiffOn_partialX 1 hU hu
    have hdtu : ContDiffOn ℝ 1 (dampDt lam u) U :=
      (contDiffOn_partialT 1 hU hu).add (contDiffOn_const.mul (hu.of_le (by decide)))
    dsimp only [opXm, opYp]
    rw [dt_add hdtu (contDiffOn_const.mul hyu) hr, dt_cmul hyu c hr,
      dt_sub hdtu (contDiffOn_const.mul hxu) hr, dt_cmul hxu c hr,
      damp_px hu hr, damp_py hu hr,
      partialX_add hU hdtu (contDiffOn_const.mul hyu) hr, partialX_const_mul hU hyu c hr,
      partialY_sub hU hdtu (contDiffOn_const.mul hxu) hr, partialY_const_mul hU hxu c hr,
      partialX_partialY_comm hU hu hr]
    ring
  have comm_Xm_Ym : ∀ {u : ℝ × ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 u U → ∀ {r}, r ∈ U →
      opXm (opYm u) r = opYm (opXm u) r := by
    intro u hu r hr
    have hyu : ContDiffOn ℝ 1 (partialY u) U := contDiffOn_partialY 1 hU hu
    have hxu : ContDiffOn ℝ 1 (partialX u) U := contDiffOn_partialX 1 hU hu
    have hdtu : ContDiffOn ℝ 1 (dampDt lam u) U :=
      (contDiffOn_partialT 1 hU hu).add (contDiffOn_const.mul (hu.of_le (by decide)))
    dsimp only [opXm, opYm]
    rw [dt_sub hdtu (contDiffOn_const.mul hyu) hr, dt_cmul hyu c hr,
      dt_sub hdtu (contDiffOn_const.mul hxu) hr, dt_cmul hxu c hr,
      damp_px hu hr, damp_py hu hr,
      partialX_sub hU hdtu (contDiffOn_const.mul hyu) hr, partialX_const_mul hU hyu c hr,
      partialY_sub hU hdtu (contDiffOn_const.mul hxu) hr, partialY_const_mul hU hxu c hr,
      partialX_partialY_comm hU hu hr]
    ring
  have comm_Ym_Yp : ∀ {u : ℝ × ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 u U → ∀ {r}, r ∈ U →
      opYm (opYp u) r = opYp (opYm u) r := by
    intro u hu r hr
    have hyu : ContDiffOn ℝ 1 (partialY u) U := contDiffOn_partialY 1 hU hu
    have hdtu : ContDiffOn ℝ 1 (dampDt lam u) U :=
      (contDiffOn_partialT 1 hU hu).add (contDiffOn_const.mul (hu.of_le (by decide)))
    dsimp only [opYm, opYp]
    rw [dt_add hdtu (contDiffOn_const.mul hyu) hr,
      dt_sub hdtu (contDiffOn_const.mul hyu) hr,
      dt_cmul hyu c hr, damp_py hu hr,
      partialY_add hU hdtu (contDiffOn_const.mul hyu) hr,
      partialY_sub hU hdtu (contDiffOn_const.mul hyu) hr,
      partialY_const_mul hU hyu c hr]
    ring
  -- First-order transport residuals `eq0, eq1, eq2, eq3` vanish identically on `U`
  let a : ℝ := lam * p
  let b : ℝ := lam * (1 - p)
  let eq0 : ℝ × ℝ × ℝ → ℝ := fun r ↦ opXp f0 r - a * f1 r - b * f3 r
  let eq1 : ℝ × ℝ × ℝ → ℝ := fun r ↦ opYp f1 r - a * f0 r - b * f2 r
  let eq2 : ℝ × ℝ × ℝ → ℝ := fun r ↦ opXm f2 r - b * f1 r - a * f3 r
  let eq3 : ℝ × ℝ × ℝ → ℝ := fun r ↦ opYm f3 r - b * f0 r - a * f2 r
  have heq0 : Set.EqOn eq0 (fun _ ↦ 0) U := by
    intro r hr; have h := (hsys r hr).1; dsimp [eq0, opXp, dampDt, a, b]; linarith
  have heq1 : Set.EqOn eq1 (fun _ ↦ 0) U := by
    intro r hr; have h := (hsys r hr).2.1; dsimp [eq1, opYp, dampDt, a, b]; linarith
  have heq2 : Set.EqOn eq2 (fun _ ↦ 0) U := by
    intro r hr; have h := (hsys r hr).2.2.1; dsimp [eq2, opXm, dampDt, a, b]; linarith
  have heq3 : Set.EqOn eq3 (fun _ ↦ 0) U := by
    intro r hr; have h := (hsys r hr).2.2.2; dsimp [eq3, opYm, dampDt, a, b]; linarith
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
    have hY : Set.EqOn (opYp eq0) (opYp fun _ ↦ 0) U := fun r hr ↦ opYp_congrOn hr heq0
    have hXY : Set.EqOn (opXm (opYp eq0)) (opXm (opYp fun _ ↦ 0)) U :=
      fun r hr ↦ opXm_congrOn hr hY
    dsimp [P0]
    rw [opYm_congrOn hq hXY, opYp_congrOn hq heq0, opYm_congrOn hq heq0]
    simp [opYm, opXm, opYp, dampDt, partialX, partialY, partialT]
  have hP1_zero : P1 eq1 q = 0 := by
    have hX : Set.EqOn (opXm eq1) (opXm fun _ ↦ 0) U := fun r hr ↦ opXm_congrOn hr heq1
    dsimp [P1]
    rw [opYm_congrOn hq hX, heq1 hq]
    simp [opYm, opXm, dampDt, partialX, partialY, partialT]
  have hP2_zero : P2 eq2 q = 0 := by
    dsimp [P2]
    rw [dampDt_congrOn lam hU hq heq2]
    simp [dampDt, partialT]
  have hP3_zero : P3 eq3 q = 0 := by
    have hX : Set.EqOn (opXm eq3) (opXm fun _ ↦ 0) U := fun r hr ↦ opXm_congrOn hr heq3
    dsimp [P3]
    rw [opYp_congrOn hq hX, heq3 hq]
    simp [opYp, opXm, dampDt, partialX, partialY, partialT]
  have h0_3 : ContDiffOn ℝ 3 f0 U := h0.of_le (by decide)
  have h1_3 : ContDiffOn ℝ 3 f1 U := h1.of_le (by decide)
  have h2_3 : ContDiffOn ℝ 3 f2 U := h2.of_le (by decide)
  have h3_3 : ContDiffOn ℝ 3 f3 U := h3.of_le (by decide)
  have h0_2 : ContDiffOn ℝ 2 f0 U := h0.of_le (by decide)
  have h1_2 : ContDiffOn ℝ 2 f1 U := h1.of_le (by decide)
  have h2_2 : ContDiffOn ℝ 2 f2 U := h2.of_le (by decide)
  have h3_2 : ContDiffOn ℝ 2 f3 U := h3.of_le (by decide)
  have h0_1 : ContDiffOn ℝ 1 f0 U := h0.of_le (by decide)
  have h1_1 : ContDiffOn ℝ 1 f1 U := h1.of_le (by decide)
  have h2_1 : ContDiffOn ℝ 1 f2 U := h2.of_le (by decide)
  have h3_1 : ContDiffOn ℝ 1 f3 U := h3.of_le (by decide)
  have hXp0_3 : ContDiffOn ℝ 3 (opXp f0) U := cd_Xp (n := 3) h0
  have hYp1_3 : ContDiffOn ℝ 3 (opYp f1) U := cd_Yp (n := 3) h1
  have hXm2_3 : ContDiffOn ℝ 3 (opXm f2) U := cd_Xm (n := 3) h2
  have hYm3_3 : ContDiffOn ℝ 3 (opYm f3) U := cd_Ym (n := 3) h3
  have hP0_lin : ∀ {u v : ℝ × ℝ × ℝ → ℝ}, ContDiffOn ℝ 3 u U → ContDiffOn ℝ 3 v U →
      P0 (fun r ↦ u r - v r) q = P0 u q - P0 v q := by
    intro u v hu hv
    have hu2 : ContDiffOn ℝ 2 u U := hu.of_le (by decide)
    have hv2 : ContDiffOn ℝ 2 v U := hv.of_le (by decide)
    have hu1 : ContDiffOn ℝ 1 u U := hu.of_le (by decide)
    have hv1 : ContDiffOn ℝ 1 v U := hv.of_le (by decide)
    have hY : Set.EqOn (opYp (fun r ↦ u r - v r)) (fun r ↦ opYp u r - opYp v r) U :=
      fun r hr ↦ Yp_sub hu1 hv1 hr
    have hXY : Set.EqOn (opXm (opYp (fun r ↦ u r - v r)))
        (fun r ↦ opXm (opYp u) r - opXm (opYp v) r) U := by
      intro r hr
      rw [opXm_congrOn hr hY]
      exact Xm_sub (cd_Yp (n := 1) hu2) (cd_Yp (n := 1) hv2) hr
    dsimp [P0]
    rw [opYm_congrOn hq hXY,
      Ym_sub (cd_Xm (n := 1) (cd_Yp (n := 2) hu)) (cd_Xm (n := 1) (cd_Yp (n := 2) hv)) hq,
      Yp_sub hu1 hv1 hq, Ym_sub hu1 hv1 hq]
    ring
  have hP0_cmul : ∀ {u : ℝ × ℝ × ℝ → ℝ}, ContDiffOn ℝ 3 u U → ∀ (k : ℝ),
      P0 (fun r ↦ k * u r) q = k * P0 u q := by
    intro u hu k
    have hu2 : ContDiffOn ℝ 2 u U := hu.of_le (by decide)
    have hu1 : ContDiffOn ℝ 1 u U := hu.of_le (by decide)
    have hY : Set.EqOn (opYp (fun r ↦ k * u r)) (fun r ↦ k * opYp u r) U :=
      fun r hr ↦ Yp_cmul hu1 k hr
    have hXY : Set.EqOn (opXm (opYp (fun r ↦ k * u r)))
        (fun r ↦ k * opXm (opYp u) r) U := by
      intro r hr
      rw [opXm_congrOn hr hY]
      exact Xm_cmul (cd_Yp (n := 1) hu2) k hr
    dsimp [P0]
    rw [opYm_congrOn hq hXY,
      Ym_cmul (cd_Xm (n := 1) (cd_Yp (n := 2) hu)) k hq, Yp_cmul hu1 k hq, Ym_cmul hu1 k hq]
    ring
  have hP1_lin : ∀ {u v : ℝ × ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 u U → ContDiffOn ℝ 2 v U →
      P1 (fun r ↦ u r - v r) q = P1 u q - P1 v q := by
    intro u v hu hv
    have hX : Set.EqOn (opXm (fun r ↦ u r - v r)) (fun r ↦ opXm u r - opXm v r) U :=
      fun r hr ↦ Xm_sub (hu.of_le (by decide)) (hv.of_le (by decide)) hr
    dsimp [P1]
    rw [opYm_congrOn hq hX, Ym_sub (cd_Xm (n := 1) hu) (cd_Xm (n := 1) hv) hq]
    ring
  have hP1_cmul : ∀ {u : ℝ × ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 u U → ∀ (k : ℝ),
      P1 (fun r ↦ k * u r) q = k * P1 u q := by
    intro u hu k
    have hX : Set.EqOn (opXm (fun r ↦ k * u r)) (fun r ↦ k * opXm u r) U :=
      fun r hr ↦ Xm_cmul (hu.of_le (by decide)) k hr
    dsimp [P1]
    rw [opYm_congrOn hq hX, Ym_cmul (cd_Xm (n := 1) hu) k hq]
    ring
  have hP2_lin : ∀ {u v : ℝ × ℝ × ℝ → ℝ}, ContDiffOn ℝ 1 u U → ContDiffOn ℝ 1 v U →
      P2 (fun r ↦ u r - v r) q = P2 u q - P2 v q := by
    intro u v hu hv; dsimp [P2]; rw [dt_sub hu hv hq]; ring
  have hP2_cmul : ∀ {u : ℝ × ℝ × ℝ → ℝ}, ContDiffOn ℝ 1 u U → ∀ (k : ℝ),
      P2 (fun r ↦ k * u r) q = k * P2 u q := by
    intro u hu k; dsimp [P2]; rw [dt_cmul hu k hq]; ring
  have hP3_lin : ∀ {u v : ℝ × ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 u U → ContDiffOn ℝ 2 v U →
      P3 (fun r ↦ u r - v r) q = P3 u q - P3 v q := by
    intro u v hu hv
    have hX : Set.EqOn (opXm (fun r ↦ u r - v r)) (fun r ↦ opXm u r - opXm v r) U :=
      fun r hr ↦ Xm_sub (hu.of_le (by decide)) (hv.of_le (by decide)) hr
    dsimp [P3]
    rw [opYp_congrOn hq hX, Yp_sub (cd_Xm (n := 1) hu) (cd_Xm (n := 1) hv) hq]
    ring
  have hP3_cmul : ∀ {u : ℝ × ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 u U → ∀ (k : ℝ),
      P3 (fun r ↦ k * u r) q = k * P3 u q := by
    intro u hu k
    have hX : Set.EqOn (opXm (fun r ↦ k * u r)) (fun r ↦ k * opXm u r) U :=
      fun r hr ↦ Xm_cmul (hu.of_le (by decide)) k hr
    dsimp [P3]
    rw [opYp_congrOn hq hX, Yp_cmul (cd_Xm (n := 1) hu) k hq]
    ring
  have hP0_exp : P0 (opXp f0) q - a * P0 f1 q - b * P0 f3 q = 0 := by
    have h := hP0_zero
    dsimp [eq0] at h
    rw [hP0_lin (hXp0_3.sub (contDiffOn_const.mul h1_3)) (contDiffOn_const.mul h3_3),
      hP0_lin hXp0_3 (contDiffOn_const.mul h1_3), hP0_cmul h1_3 a, hP0_cmul h3_3 b] at h
    exact h
  have hP1_exp : P1 (opYp f1) q - a * P1 f0 q - b * P1 f2 q = 0 := by
    have h := hP1_zero
    dsimp [eq1] at h
    rw [hP1_lin ((hYp1_3.of_le (by decide)).sub (contDiffOn_const.mul h0_2))
        (contDiffOn_const.mul h2_2),
      hP1_lin (hYp1_3.of_le (by decide)) (contDiffOn_const.mul h0_2),
      hP1_cmul h0_2 a, hP1_cmul h2_2 b] at h
    exact h
  have hP2_exp : P2 (opXm f2) q - b * P2 f1 q - a * P2 f3 q = 0 := by
    have h := hP2_zero
    dsimp [eq2] at h
    rw [hP2_lin ((hXm2_3.of_le (by decide)).sub (contDiffOn_const.mul h1_1))
        (contDiffOn_const.mul h3_1),
      hP2_lin (hXm2_3.of_le (by decide)) (contDiffOn_const.mul h1_1),
      hP2_cmul h1_1 b, hP2_cmul h3_1 a] at h
    exact h
  have hP3_exp : P3 (opYm f3) q - b * P3 f0 q - a * P3 f2 q = 0 := by
    have h := hP3_zero
    dsimp [eq3] at h
    rw [hP3_lin ((hYm3_3.of_le (by decide)).sub (contDiffOn_const.mul h0_2))
        (contDiffOn_const.mul h2_2),
      hP3_lin (hYm3_3.of_le (by decide)) (contDiffOn_const.mul h0_2),
      hP3_cmul h0_2 b, hP3_cmul h2_2 a] at h
    exact h
  -- Commute operators in `P0 (opXp f0) q` and `P0 f3 q`
  have h_comm_f3 : opYm (opXm (opYp f3)) q = opYp (opXm (opYm f3)) q := by
    have h1' : Set.EqOn (opXm (opYp f3)) (opYp (opXm f3)) U := fun r hr ↦ comm_Xm_Yp h3_2 hr
    have h2' : Set.EqOn (opYm (opXm f3)) (opXm (opYm f3)) U :=
      fun r hr ↦ (comm_Xm_Ym h3_2 hr).symm
    rw [opYm_congrOn hq h1', comm_Ym_Yp (cd_Xm (n := 2) h3_3) hq, opYp_congrOn hq h2']
  have h_comm_f0_lead : opYm (opXm (opYp (opXp f0))) q = opYm (opYp (opXm (opXp f0))) q := by
    have h_in : Set.EqOn (opXm (opYp (opXp f0))) (opYp (opXm (opXp f0))) U :=
      fun r hr ↦ comm_Xm_Yp (cd_Xp (n := 2) h0_3) hr
    rw [opYm_congrOn hq h_in]
  -- Expand `(opXm (opXp f0))` and `(opYm (opYp _))` into `dampDt`, `partialX`, `partialY`
  have h_XX0 : Set.EqOn (opXm (opXp f0))
      (fun r ↦ dampDt lam (dampDt lam f0) r - c ^ 2 * partialX (partialX f0) r) U := by
    intro r hr
    have hxu : ContDiffOn ℝ 1 (partialX f0) U := contDiffOn_partialX 1 hU h0_2
    have hdtu : ContDiffOn ℝ 1 (dampDt lam f0) U :=
      (contDiffOn_partialT 1 hU h0_2).add (contDiffOn_const.mul h0_1)
    dsimp only [opXm, opXp]
    rw [dt_add hdtu (contDiffOn_const.mul hxu) hr, dt_cmul hxu c hr, damp_px h0_2 hr,
      partialX_add hU hdtu (contDiffOn_const.mul hxu) hr, partialX_const_mul hU hxu c hr]
    ring
  have h_YY : ∀ {u : ℝ × ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 u U →
      Set.EqOn (opYm (opYp u))
        (fun r ↦ dampDt lam (dampDt lam u) r - c ^ 2 * partialY (partialY u) r) U := by
    intro u hu r hr
    have hyu : ContDiffOn ℝ 1 (partialY u) U := contDiffOn_partialY 1 hU hu
    have hdtu : ContDiffOn ℝ 1 (dampDt lam u) U :=
      (contDiffOn_partialT 1 hU hu).add (contDiffOn_const.mul (hu.of_le (by decide)))
    dsimp only [opYm, opYp]
    rw [dt_add hdtu (contDiffOn_const.mul hyu) hr, dt_cmul hyu c hr, damp_py hu hr,
      partialY_add hU hdtu (contDiffOn_const.mul hyu) hr, partialY_const_mul hU hyu c hr]
    ring
  have h_XXYY0 : opYm (opYp (opXm (opXp f0))) q =
      dampDtIter lam 4 f0 q -
        c ^ 2 * (partialX (partialX (dampDt lam (dampDt lam f0))) q +
          partialY (partialY (dampDt lam (dampDt lam f0))) q) +
        c ^ 4 * partialX (partialX (partialY (partialY f0))) q := by
    have hXX0_cd : ContDiffOn ℝ 2 (opXm (opXp f0)) U := cd_Xm (n := 2) hXp0_3
    have hd0_3 : ContDiffOn ℝ 3 (dampDt lam f0) U :=
      (contDiffOn_partialT 3 hU h0).add (contDiffOn_const.mul h0_3)
    have hd0_2 : ContDiffOn ℝ 2 (dampDt lam f0) U := hd0_3.of_le (by decide)
    have hdd0_2 : ContDiffOn ℝ 2 (dampDt lam (dampDt lam f0)) U :=
      (contDiffOn_partialT 2 hU hd0_3).add (contDiffOn_const.mul hd0_2)
    have hxx0_2 : ContDiffOn ℝ 2 (partialX (partialX f0)) U :=
      contDiffOn_partialX 2 hU (contDiffOn_partialX 3 hU h0)
    have hxx0_1 : ContDiffOn ℝ 1 (partialX (partialX f0)) U := hxx0_2.of_le (by decide)
    have hyy_xx0_1 : ContDiffOn ℝ 1 (partialY (partialX (partialX f0))) U :=
      contDiffOn_partialY 1 hU hxx0_2
    have h_yy_XX0 : partialY (partialY (opXm (opXp f0))) q =
        partialY (partialY (dampDt lam (dampDt lam f0))) q -
          c ^ 2 * partialY (partialY (partialX (partialX f0))) q := by
      have h_y1 : Set.EqOn (partialY (opXm (opXp f0)))
          (partialY fun r ↦ dampDt lam (dampDt lam f0) r -
            c ^ 2 * partialX (partialX f0) r) U :=
        fun r hr ↦ partialY_congrOn hU hr h_XX0
      have h1_y : Set.EqOn
          (partialY fun r ↦ dampDt lam (dampDt lam f0) r - c ^ 2 * partialX (partialX f0) r)
          (fun r ↦ partialY (dampDt lam (dampDt lam f0)) r -
            c ^ 2 * partialY (partialX (partialX f0)) r) U := by
        intro r hr
        rw [partialY_sub hU (hdd0_2.of_le (by decide)) (contDiffOn_const.mul hxx0_1) hr,
          partialY_const_mul hU hxx0_1 (c ^ 2) hr]
      rw [partialY_congrOn hU hq h_y1, partialY_congrOn hU hq h1_y,
        partialY_sub hU (contDiffOn_partialY 1 hU hdd0_2) (contDiffOn_const.mul hyy_xx0_1) hq,
        partialY_const_mul hU hyy_xx0_1 (c ^ 2) hq]
    have h_comm_4 : partialY (partialY (partialX (partialX f0))) q =
        partialX (partialX (partialY (partialY f0))) q := by
      have h1' : Set.EqOn (partialY (partialX (partialX f0)))
          (partialX (partialY (partialX f0))) U := fun r hr ↦
        (partialX_partialY_comm hU ((contDiffOn_partialX 3 hU h0).of_le (by decide)) hr).symm
      have h2' : Set.EqOn (partialY (partialX f0)) (partialX (partialY f0)) U :=
        fun r hr ↦ (partialX_partialY_comm hU h0_2 hr).symm
      have h21' : Set.EqOn (partialX (partialY (partialX f0)))
          (partialX (partialX (partialY f0))) U := fun r hr ↦ partialX_congrOn hU hr h2'
      have h3' : Set.EqOn (partialY (partialX (partialY f0)))
          (partialX (partialY (partialY f0))) U := fun r hr ↦
        (partialX_partialY_comm hU ((contDiffOn_partialY 3 hU h0).of_le (by decide)) hr).symm
      rw [partialY_congrOn hU hq h1', partialY_congrOn hU hq h21',
        (partialX_partialY_comm hU (contDiffOn_partialX 2 hU (contDiffOn_partialY 3 hU h0))
          hq).symm,
        partialX_congrOn hU hq h3']
    have hdt_sub1 : Set.EqOn
        (dampDt lam fun r ↦ dampDt lam (dampDt lam f0) r - c ^ 2 * partialX (partialX f0) r)
        (fun r ↦ dampDt lam (dampDt lam (dampDt lam f0)) r -
          c ^ 2 * dampDt lam (partialX (partialX f0)) r) U := by
      intro r hr
      rw [dt_sub (hdd0_2.of_le (by decide)) (contDiffOn_const.mul hxx0_1) hr,
        dt_cmul hxx0_1 (c ^ 2) hr]
    have hdd0_1 : ContDiffOn ℝ 1 (dampDt lam (dampDt lam (dampDt lam f0))) U :=
      (contDiffOn_partialT 1 hU hdd0_2).add (contDiffOn_const.mul (hdd0_2.of_le (by decide)))
    have hdt_xx0_1 : ContDiffOn ℝ 1 (dampDt lam (partialX (partialX f0))) U :=
      (contDiffOn_partialT 1 hU hxx0_2).add (contDiffOn_const.mul hxx0_1)
    have h_dpx1 : Set.EqOn (dampDt lam (partialX f0)) (partialX (dampDt lam f0)) U :=
      fun s hs ↦ damp_px h0_2 hs
    have h_dpx : Set.EqOn (dampDt lam (partialX (partialX f0)))
        (partialX (partialX (dampDt lam f0))) U := by
      intro r hr
      rw [damp_px (contDiffOn_partialX 2 hU h0_3) hr, partialX_congrOn hU hr h_dpx1]
    have h_ddpx : dampDt lam (partialX (partialX (dampDt lam f0))) q =
        partialX (partialX (dampDt lam (dampDt lam f0))) q := by
      have h_dpx2 : Set.EqOn (dampDt lam (partialX (dampDt lam f0)))
          (partialX (dampDt lam (dampDt lam f0))) U := fun s hs ↦ damp_px hd0_2 hs
      rw [damp_px (contDiffOn_partialX 2 hU hd0_3) hq, partialX_congrOn hU hq h_dpx2]
    have hdt_XX0 : Set.EqOn (dampDt lam (opXm (opXp f0)))
        (dampDt lam fun r ↦ dampDt lam (dampDt lam f0) r -
          c ^ 2 * partialX (partialX f0) r) U :=
      fun r hr ↦ dampDt_congrOn lam hU hr h_XX0
    rw [h_YY hXX0_cd hq]
    dsimp only
    rw [h_yy_XX0, h_comm_4, dampDt_congrOn lam hU hq hdt_XX0,
      dampDt_congrOn lam hU hq hdt_sub1,
      dt_sub hdd0_1 (contDiffOn_const.mul hdt_xx0_1) hq,
      dt_cmul hdt_xx0_1 (c ^ 2) hq, dampDt_congrOn lam hU hq h_dpx, h_ddpx]
    simp only [dampDtIter]
    ring
  have h_XY0 : opYp (opXp f0) q =
      dampDt lam (dampDt lam f0) q + c * partialX (dampDt lam f0) q +
        c * partialY (dampDt lam f0) q + c ^ 2 * partialX (partialY f0) q := by
    have hxu : ContDiffOn ℝ 1 (partialX f0) U := contDiffOn_partialX 1 hU h0_2
    have hdtu : ContDiffOn ℝ 1 (dampDt lam f0) U :=
      (contDiffOn_partialT 1 hU h0_2).add (contDiffOn_const.mul h0_1)
    dsimp only [opYp, opXp]
    rw [dt_add hdtu (contDiffOn_const.mul hxu) hq, dt_cmul hxu c hq, damp_px h0_2 hq,
      partialY_add hU hdtu (contDiffOn_const.mul hxu) hq,
      partialY_const_mul hU hxu c hq, (partialX_partialY_comm hU h0_2 hq).symm]
    ring
  have h_YmXp0 : opYm (opXp f0) q =
      dampDt lam (dampDt lam f0) q + c * partialX (dampDt lam f0) q -
        c * partialY (dampDt lam f0) q - c ^ 2 * partialX (partialY f0) q := by
    have hxu : ContDiffOn ℝ 1 (partialX f0) U := contDiffOn_partialX 1 hU h0_2
    have hdtu : ContDiffOn ℝ 1 (dampDt lam f0) U :=
      (contDiffOn_partialT 1 hU h0_2).add (contDiffOn_const.mul h0_1)
    dsimp only [opYm, opXp]
    rw [dt_add hdtu (contDiffOn_const.mul hxu) hq, dt_cmul hxu c hq, damp_px h0_2 hq,
      partialY_add hU hdtu (contDiffOn_const.mul hxu) hq,
      partialY_const_mul hU hxu c hq, (partialX_partialY_comm hU h0_2 hq).symm]
    ring
  have h_YmXm0 : opYm (opXm f0) q =
      dampDt lam (dampDt lam f0) q - c * partialX (dampDt lam f0) q -
        c * partialY (dampDt lam f0) q + c ^ 2 * partialX (partialY f0) q := by
    have hxu : ContDiffOn ℝ 1 (partialX f0) U := contDiffOn_partialX 1 hU h0_2
    have hdtu : ContDiffOn ℝ 1 (dampDt lam f0) U :=
      (contDiffOn_partialT 1 hU h0_2).add (contDiffOn_const.mul h0_1)
    dsimp only [opYm, opXm]
    rw [dt_sub hdtu (contDiffOn_const.mul hxu) hq, dt_cmul hxu c hq, damp_px h0_2 hq,
      partialY_sub hU hdtu (contDiffOn_const.mul hxu) hq,
      partialY_const_mul hU hxu c hq, (partialX_partialY_comm hU h0_2 hq).symm]
    ring
  have h_YpXm0 : opYp (opXm f0) q =
      dampDt lam (dampDt lam f0) q - c * partialX (dampDt lam f0) q +
        c * partialY (dampDt lam f0) q - c ^ 2 * partialX (partialY f0) q := by
    have hxu : ContDiffOn ℝ 1 (partialX f0) U := contDiffOn_partialX 1 hU h0_2
    have hdtu : ContDiffOn ℝ 1 (dampDt lam f0) U :=
      (contDiffOn_partialT 1 hU h0_2).add (contDiffOn_const.mul h0_1)
    dsimp only [opYp, opXm]
    rw [dt_sub hdtu (contDiffOn_const.mul hxu) hq, dt_cmul hxu c hq, damp_px h0_2 hq,
      partialY_sub hU hdtu (contDiffOn_const.mul hxu) hq,
      partialY_const_mul hU hxu c hq, (partialX_partialY_comm hU h0_2 hq).symm]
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

private lemma fourthOrderPdeOp_component_two {lam p c : ℝ} {U : Set (ℝ × ℝ × ℝ)}
    (hU : IsOpen U) {f0 f1 f2 f3 : ℝ × ℝ × ℝ → ℝ}
    (h0 : ContDiffOn ℝ 4 f0 U) (h1 : ContDiffOn ℝ 4 f1 U)
    (h2 : ContDiffOn ℝ 4 f2 U) (h3 : ContDiffOn ℝ 4 f3 U)
    (hsys : SatisfiesDirSystem lam p c U f0 f1 f2 f3)
    {q : ℝ × ℝ × ℝ} (hq : q ∈ U) :
    fourthOrderPdeOp lam p c f2 q = 0 := by
  let U' : Set (ℝ × ℝ × ℝ) := spatialParity ⁻¹' U
  have hU' : IsOpen U' := hU.preimage contDiff_spatialParity.continuous
  have hP : ContDiff ℝ 4 spatialParity := contDiff_spatialParity.of_le (le_top : (4 : ℕ∞ω) ≤ ⊤)
  have hsysP : SatisfiesDirSystem lam p c U'
      (f2 ∘ spatialParity) (f3 ∘ spatialParity) (f0 ∘ spatialParity) (f1 ∘ spatialParity) := by
    intro r hr
    have hs := hsys (spatialParity r) hr
    simp only [Function.comp_apply, partialT_comp_parity, partialX_comp_parity,
      partialY_comp_parity]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2]
  have hq' : spatialParity q ∈ U' := by simpa [U', spatialParity] using hq
  have hz := fourthOrderPdeOp_component_zero hU'
    (h2.comp hP.contDiffOn (Set.mapsTo_preimage _ _))
    (h3.comp hP.contDiffOn (Set.mapsTo_preimage _ _))
    (h0.comp hP.contDiffOn (Set.mapsTo_preimage _ _))
    (h1.comp hP.contDiffOn (Set.mapsTo_preimage _ _))
    hsysP hq'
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

private lemma fourthOrderPdeOp_comp_swap (lam p c : ℝ) {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    {u : ℝ × ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 4 u U) {r : ℝ × ℝ × ℝ} (hr : spatialSwap r ∈ U) :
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
    (partialX_partialY_comm hU (hu.of_le (by decide)) hr).symm
  have hcomm2 : partialY (partialY (partialX (partialX u))) (spatialSwap r) =
      partialX (partialX (partialY (partialY u))) (spatialSwap r) := by
    have h1' : Set.EqOn (partialY (partialX (partialX u)))
        (partialX (partialY (partialX u))) U := fun s hs ↦
      (partialX_partialY_comm hU ((contDiffOn_partialX 3 hU hu).of_le (by decide)) hs).symm
    have h2' : Set.EqOn (partialY (partialX u)) (partialX (partialY u)) U :=
      fun s hs ↦ (partialX_partialY_comm hU (hu.of_le (by decide)) hs).symm
    have h21' : Set.EqOn (partialX (partialY (partialX u)))
        (partialX (partialX (partialY u))) U := fun s hs ↦ partialX_congrOn hU hs h2'
    have h3' : Set.EqOn (partialY (partialX (partialY u)))
        (partialX (partialY (partialY u))) U := fun s hs ↦
      (partialX_partialY_comm hU ((contDiffOn_partialY 3 hU hu).of_le (by decide)) hs).symm
    rw [partialY_congrOn hU hr h1', partialY_congrOn hU hr h21',
      (partialX_partialY_comm hU (contDiffOn_partialX 2 hU (contDiffOn_partialY 3 hU hu))
        hr).symm,
      partialX_congrOn hU hr h3']
  rw [hcomm1, hcomm2]
  ring

private lemma fourthOrderPdeOp_component_one {lam p c : ℝ} {U : Set (ℝ × ℝ × ℝ)}
    (hU : IsOpen U) {f0 f1 f2 f3 : ℝ × ℝ × ℝ → ℝ}
    (h0 : ContDiffOn ℝ 4 f0 U) (h1 : ContDiffOn ℝ 4 f1 U)
    (h2 : ContDiffOn ℝ 4 f2 U) (h3 : ContDiffOn ℝ 4 f3 U)
    (hsys : SatisfiesDirSystem lam p c U f0 f1 f2 f3)
    {q : ℝ × ℝ × ℝ} (hq : q ∈ U) :
    fourthOrderPdeOp lam p c f1 q = 0 := by
  let U' : Set (ℝ × ℝ × ℝ) := spatialSwap ⁻¹' U
  have hU' : IsOpen U' := hU.preimage contDiff_spatialSwap.continuous
  have hS : ContDiff ℝ 4 spatialSwap := contDiff_spatialSwap.of_le (le_top : (4 : ℕ∞ω) ≤ ⊤)
  have hsysS : SatisfiesDirSystem lam p c U'
      (f1 ∘ spatialSwap) (f0 ∘ spatialSwap) (f3 ∘ spatialSwap) (f2 ∘ spatialSwap) := by
    intro r hr
    have hs := hsys (spatialSwap r) hr
    simp only [Function.comp_apply, partialT_comp_swap, partialX_comp_swap, partialY_comp_swap]
    exact ⟨hs.2.1, hs.1, hs.2.2.2, hs.2.2.1⟩
  have hq' : spatialSwap q ∈ U' := by simpa [U', spatialSwap] using hq
  have hz := fourthOrderPdeOp_component_zero hU'
    (h1.comp hS.contDiffOn (Set.mapsTo_preimage _ _))
    (h0.comp hS.contDiffOn (Set.mapsTo_preimage _ _))
    (h3.comp hS.contDiffOn (Set.mapsTo_preimage _ _))
    (h2.comp hS.contDiffOn (Set.mapsTo_preimage _ _))
    hsysS hq'
  rw [fourthOrderPdeOp_comp_swap lam p c hU h1 (by simpa [spatialSwap] using hq)] at hz
  simpa [spatialSwap] using hz

private lemma fourthOrderPdeOp_component_three {lam p c : ℝ} {U : Set (ℝ × ℝ × ℝ)}
    (hU : IsOpen U) {f0 f1 f2 f3 : ℝ × ℝ × ℝ → ℝ}
    (h0 : ContDiffOn ℝ 4 f0 U) (h1 : ContDiffOn ℝ 4 f1 U)
    (h2 : ContDiffOn ℝ 4 f2 U) (h3 : ContDiffOn ℝ 4 f3 U)
    (hsys : SatisfiesDirSystem lam p c U f0 f1 f2 f3)
    {q : ℝ × ℝ × ℝ} (hq : q ∈ U) :
    fourthOrderPdeOp lam p c f3 q = 0 := by
  let U' : Set (ℝ × ℝ × ℝ) := spatialSwap ⁻¹' U
  have hU' : IsOpen U' := hU.preimage contDiff_spatialSwap.continuous
  have hS : ContDiff ℝ 4 spatialSwap := contDiff_spatialSwap.of_le (le_top : (4 : ℕ∞ω) ≤ ⊤)
  have hsysS : SatisfiesDirSystem lam p c U'
      (f1 ∘ spatialSwap) (f0 ∘ spatialSwap) (f3 ∘ spatialSwap) (f2 ∘ spatialSwap) := by
    intro r hr
    have hs := hsys (spatialSwap r) hr
    simp only [Function.comp_apply, partialT_comp_swap, partialX_comp_swap, partialY_comp_swap]
    exact ⟨hs.2.1, hs.1, hs.2.2.2, hs.2.2.1⟩
  have hq' : spatialSwap q ∈ U' := by simpa [U', spatialSwap] using hq
  have hz := fourthOrderPdeOp_component_two hU'
    (h1.comp hS.contDiffOn (Set.mapsTo_preimage _ _))
    (h0.comp hS.contDiffOn (Set.mapsTo_preimage _ _))
    (h3.comp hS.contDiffOn (Set.mapsTo_preimage _ _))
    (h2.comp hS.contDiffOn (Set.mapsTo_preimage _ _))
    hsysS hq'
  rw [fourthOrderPdeOp_comp_swap lam p c hU h3 (by simpa [spatialSwap] using hq)] at hz
  simpa [spatialSwap] using hz

/-- Elimination theorem (Eq. (7) implies Eq. (8)): if `(f_0, f_1, f_2, f_3)`
is a `C^4` solution to the first-order system Eq. (7) on an open set
`U ⊆ ℝ × ℝ × ℝ`, then the total density `f = f_0 + f_1 + f_2 + f_3` satisfies the fourth-order
hyperbolic PDE Eq. (8) on `U`. -/
theorem satisfiesDirSystem_imp_fourthOrderPde {lam p c : ℝ} {U : Set (ℝ × ℝ × ℝ)}
    (hU : IsOpen U) {f0 f1 f2 f3 : ℝ × ℝ × ℝ → ℝ}
    (h0 : ContDiffOn ℝ 4 f0 U) (h1 : ContDiffOn ℝ 4 f1 U)
    (h2 : ContDiffOn ℝ 4 f2 U) (h3 : ContDiffOn ℝ 4 f3 U)
    (hsys : SatisfiesDirSystem lam p c U f0 f1 f2 f3)
    {q : ℝ × ℝ × ℝ} (hq : q ∈ U) :
    fourthOrderPdeOp lam p c (fun r ↦ f0 r + f1 r + f2 r + f3 r) q = 0 := by
  have heq : (fun r ↦ f0 r + f1 r + f2 r + f3 r) =
      fun r ↦ ((f0 r + f1 r) + f2 r) + f3 r := rfl
  rw [heq,
    fourthOrderPdeOp_add lam p c hU ((h0.add h1).add h2) h3 hq,
    fourthOrderPdeOp_add lam p c hU (h0.add h1) h2 hq,
    fourthOrderPdeOp_add lam p c hU h0 h1 hq,
    fourthOrderPdeOp_component_zero hU h0 h1 h2 h3 hsys hq,
    fourthOrderPdeOp_component_one hU h0 h1 h2 h3 hsys hq,
    fourthOrderPdeOp_component_two hU h0 h1 h2 h3 hsys hq,
    fourthOrderPdeOp_component_three hU h0 h1 h2 h3 hsys hq]
  ring

end Papers.arxiv_2408_01825

end
