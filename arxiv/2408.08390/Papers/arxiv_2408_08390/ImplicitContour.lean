module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Chikmagalur, Bassam Bamieh, "An
   Implicit Function Method for Computing the Stability Boundaries of Hill's Equation",
   arXiv:2408.08390, https://arxiv.org/abs/2408.08390v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Karthik Chikmagalur and Bassam Bamieh,
"An Implicit Function Method for Computing the Stability Boundaries of Hill's Equation",
arXiv:2408.08390 (v1), https://arxiv.org/abs/2408.08390v1. Original paper copyright (c) 2024
Karthik Chikmagalur and Bassam Bamieh, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2408_08390/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Planar Implicit-Function Contour ODEs and Level-Set Conservation

Given a smooth function `f : ℝ × ℝ → ℝ` of two parameters `(a, ε)` and an initial point
`(a₀, ε₀)` on the contour `f(a, ε) = c`, this module formalizes the coordinate partial derivatives,
the primary and reciprocal contour slope fields `da/dε = -(∂f/∂ε)/(∂f/∂a)` and
`dε/da = -(∂f/∂a)/(∂f/∂ε)`, forward implicit differentiation of level curves, and converse
`c`-independent level-set conservation along solutions on order-connected intervals (including
punctured-basepoint conservation at singular vertices).

Coordinate partial derivatives `partialA` and `partialEps` are developed for maps `f : ℝ × ℝ → E`
into an arbitrary real normed vector space `E` so that downstream modules can apply them uniformly
to both scalar traces (`ℝ`) and state-transition matrices (`Matrix (Fin 2) (Fin 2) ℝ`) and commute
them with continuous linear functionals such as matrix trace.

## Main declarations

* `partialA`, `partialEps`: coordinate partial derivatives of `f : ℝ × ℝ → E` with respect to `a`
  and `ε`, together with Fréchet-derivative bridge lemmas (`HasFDerivAt.hasDerivAt_fst`,
  `HasFDerivAt.partialA_eq`, `DifferentiableAt.partialA_eq_fderiv`, `HasFDerivAt.hasDerivAt_snd`,
  `HasFDerivAt.partialEps_eq`, `DifferentiableAt.partialEps_eq_fderiv`), regular-point dichotomy
  `partialA_ne_zero_or_partialEps_ne_zero_of_fderiv_ne_zero`, continuous-linear-map commutation
  (`partialA_comp_continuousLinearMap`, `partialEps_comp_continuousLinearMap`), and continuity on
  open sets (`continuousOn_partialA`, `continuousOn_partialEps`).
* `contourSlopeA`, `contourSlopeEps`: primary and reciprocal implicit contour slope fields
  `-(∂f/∂ε)/(∂f/∂a)` and `-(∂f/∂a)/(∂f/∂ε)` and their reciprocal identities
  (`contourSlopeA_mul_contourSlopeEps`, `contourSlopeEps_eq_inv_contourSlopeA`).
* `hasDerivWithinAt_comp_curveA`, `hasDerivAt_comp_curveA`, `hasDerivWithinAt_comp_curveEps`,
  `hasDerivAt_comp_curveEps`, `linear_ode_of_level_curveA`, `contour_ode_of_level_curveA`,
  `linear_ode_of_level_curveEps`, `contour_ode_of_level_curveEps`: chain-rule directional
  derivatives and implicit differentiation of level curves.
* `level_eq_of_linear_odeA`, `level_eq_of_contour_odeA`, `level_eq_of_linear_odeEps`,
  `level_eq_of_contour_odeEps`, `level_eq_of_linear_odeA_punctured`,
  `level_eq_of_contour_odeA_punctured`, `level_eq_of_linear_odeEps_punctured`,
  `level_eq_of_contour_odeEps_punctured`: `c`-independent conservation of `f` along solutions of
  the contour ODEs on order-connected sets, including branches continuous at a singular basepoint
  and satisfying the ODE on the punctured set.

## Source correspondence

* `stability_plot_method.tex`, `\label{sec:general-method}`
  (Section 2, lines 93–113) and `\label{eq:ode-for-general-method}`:
  `contourSlopeA`, `contourSlopeEps`, `linear_ode_of_level_curveA`,
  `contour_ode_of_level_curveA`, `linear_ode_of_level_curveEps`,
  `contour_ode_of_level_curveEps`, `level_eq_of_linear_odeA`, `level_eq_of_contour_odeA`,
  `level_eq_of_linear_odeEps`, `level_eq_of_contour_odeEps`,
  `partialA_ne_zero_or_partialEps_ne_zero_of_fderiv_ne_zero`.
* `stability_plot_method.tex`, `\label{sec:numerical-considerations}`
  (Section 4, lines 301–305, reciprocal contour ODE switching) and
  `\label{fig:plot-boundaries-explanation}` (Section 3.3, line 288, branch integration from
  singular vertices):
  `contourSlopeA_mul_contourSlopeEps`, `contourSlopeEps_eq_inv_contourSlopeA`,
  `level_eq_of_linear_odeA_punctured`, `level_eq_of_contour_odeA_punctured`,
  `level_eq_of_linear_odeEps_punctured`, `level_eq_of_contour_odeEps_punctured`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_08390

open Filter Set
open scoped ContDiff Topology

/-! ### 1. Coordinate partial derivatives -/

section PartialDerivatives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Partial derivative of `f : ℝ × ℝ → E` with respect to its first coordinate `a` at `p`. -/
noncomputable def partialA (f : ℝ × ℝ → E) (p : ℝ × ℝ) : E :=
  deriv (fun a ↦ f (a, p.2)) p.1

/-- Unfolding lemma for `partialA` at a pair `p : ℝ × ℝ`. -/
theorem partialA_def (f : ℝ × ℝ → E) (p : ℝ × ℝ) :
    partialA f p = deriv (fun a ↦ f (a, p.2)) p.1 := by
  rfl

/-- Evaluation of `partialA` on an explicit coordinate pair `(a, ε)`. -/
@[simp, grind =]
theorem partialA_apply (f : ℝ × ℝ → E) (a ε : ℝ) :
    partialA f (a, ε) = deriv (fun a' ↦ f (a', ε)) a := by
  rfl

/-- Partial derivative of `f : ℝ × ℝ → E` with respect to its second coordinate `ε` at `p`. -/
noncomputable def partialEps (f : ℝ × ℝ → E) (p : ℝ × ℝ) : E :=
  deriv (fun ε ↦ f (p.1, ε)) p.2

/-- Unfolding lemma for `partialEps` at a pair `p : ℝ × ℝ`. -/
theorem partialEps_def (f : ℝ × ℝ → E) (p : ℝ × ℝ) :
    partialEps f p = deriv (fun ε ↦ f (p.1, ε)) p.2 := by
  rfl

/-- Evaluation of `partialEps` on an explicit coordinate pair `(a, ε)`. -/
@[simp, grind =]
theorem partialEps_apply (f : ℝ × ℝ → E) (a ε : ℝ) :
    partialEps f (a, ε) = deriv (fun ε' ↦ f (a, ε')) ε := by
  rfl

/-- First-coordinate partial derivative of `f ∘ Prod.swap` equals `partialEps f` at `p.swap`. -/
@[simp, grind =]
theorem partialA_comp_swap (f : ℝ × ℝ → E) (p : ℝ × ℝ) :
    partialA (f ∘ Prod.swap) p = partialEps f p.swap := by
  rfl

/-- Second-coordinate partial derivative of `f ∘ Prod.swap` equals `partialA f` at `p.swap`. -/
@[simp, grind =]
theorem partialEps_comp_swap (f : ℝ × ℝ → E) (p : ℝ × ℝ) :
    partialEps (f ∘ Prod.swap) p = partialA f p.swap := by
  rfl

/-- If `f : ℝ × ℝ → E` has Fréchet derivative `L` at `(a, ε)`, then the slice `a' ↦ f (a', ε)` has
derivative `L (1, 0)` at `a`. -/
theorem HasFDerivAt.hasDerivAt_fst {f : ℝ × ℝ → E} {L : ℝ × ℝ →L[ℝ] E} {a ε : ℝ}
    (hf : HasFDerivAt f L (a, ε)) :
    HasDerivAt (fun a' ↦ f (a', ε)) (L (1, 0)) a := by
  have hcomp := (hf.comp a ((hasFDerivAt_id a).prodMk (hasFDerivAt_const ε a))).hasDerivAt
  simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, zero_apply] using hcomp

/-- If `f : ℝ × ℝ → E` has Fréchet derivative `L` at `(a, ε)`, then `partialA f (a, ε) = L (1, 0)`.
-/
theorem HasFDerivAt.partialA_eq {f : ℝ × ℝ → E} {L : ℝ × ℝ →L[ℝ] E} {a ε : ℝ}
    (hf : HasFDerivAt f L (a, ε)) :
    partialA f (a, ε) = L (1, 0) :=
  (HasFDerivAt.hasDerivAt_fst hf).deriv

/-- If `f : ℝ × ℝ → E` is differentiable at `p`, then `partialA f p` agrees with the Fréchet
derivative evaluated on `(1, 0)`. -/
theorem DifferentiableAt.partialA_eq_fderiv {f : ℝ × ℝ → E} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) :
    partialA f p = fderiv ℝ f p (1, 0) :=
  HasFDerivAt.partialA_eq hf.hasFDerivAt

/-- If `f : ℝ × ℝ → E` has Fréchet derivative `L` at `(a, ε)`, then the slice `ε' ↦ f (a, ε')` has
derivative `L (0, 1)` at `ε`. -/
theorem HasFDerivAt.hasDerivAt_snd {f : ℝ × ℝ → E} {L : ℝ × ℝ →L[ℝ] E} {a ε : ℝ}
    (hf : HasFDerivAt f L (a, ε)) :
    HasDerivAt (fun ε' ↦ f (a, ε')) (L (0, 1)) ε := by
  have hcomp := (hf.comp ε ((hasFDerivAt_const a ε).prodMk (hasFDerivAt_id ε))).hasDerivAt
  simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, zero_apply] using hcomp

/-- If `f : ℝ × ℝ → E` has Fréchet derivative `L` at `(a, ε)`, then
`partialEps f (a, ε) = L (0, 1)`. -/
theorem HasFDerivAt.partialEps_eq {f : ℝ × ℝ → E} {L : ℝ × ℝ →L[ℝ] E} {a ε : ℝ}
    (hf : HasFDerivAt f L (a, ε)) :
    partialEps f (a, ε) = L (0, 1) :=
  (HasFDerivAt.hasDerivAt_snd hf).deriv

/-- If `f : ℝ × ℝ → E` is differentiable at `p`, then `partialEps f p` agrees with the Fréchet
derivative evaluated on `(0, 1)`. -/
theorem DifferentiableAt.partialEps_eq_fderiv {f : ℝ × ℝ → E} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) :
    partialEps f p = fderiv ℝ f p (0, 1) :=
  HasFDerivAt.partialEps_eq hf.hasFDerivAt

/-- At any regular point `p : ℝ × ℝ` where `fderiv ℝ f p ≠ 0`, at least one of the two coordinate
partial derivatives `partialA f p` or `partialEps f p` is nonzero. -/
theorem partialA_ne_zero_or_partialEps_ne_zero_of_fderiv_ne_zero {f : ℝ × ℝ → E} {p : ℝ × ℝ}
    (hf' : fderiv ℝ f p ≠ 0) :
    partialA f p ≠ 0 ∨ partialEps f p ≠ 0 := by
  have hdf : DifferentiableAt ℝ f p := by
    by_contra hnd
    exact hf' (fderiv_zero_of_not_differentiableAt hnd)
  by_contra! hzero
  rcases hzero with ⟨ha0, he0⟩
  rw [DifferentiableAt.partialA_eq_fderiv hdf] at ha0
  rw [DifferentiableAt.partialEps_eq_fderiv hdf] at he0
  apply hf'
  ext <;> simp [ha0, he0]

/-- If `f : ℝ × ℝ → E` is `C^n` (`n ≠ 0`) on an open set `S`, then `partialA f` is continuous on
`S`. -/
theorem continuousOn_partialA {f : ℝ × ℝ → E} {S : Set (ℝ × ℝ)} {n : ℕ∞ω}
    (hS : IsOpen S) (hf : ContDiffOn ℝ n f S) (hn : n ≠ 0) :
    ContinuousOn (partialA f) S := by
  have hfderiv : ContinuousOn (fderiv ℝ f) S :=
    hf.continuousOn_fderiv_of_isOpen hS (ENat.one_le_iff_ne_zero_withTop.mpr hn)
  have heval : ContinuousOn (fun p ↦ fderiv ℝ f p (1, 0)) S :=
    (ContinuousLinearMap.apply ℝ E (1, 0)).continuous.comp_continuousOn hfderiv
  exact heval.congr fun p hp ↦
    DifferentiableAt.partialA_eq_fderiv ((hf.differentiableOn hn).differentiableAt (hS.mem_nhds hp))

/-- If `f : ℝ × ℝ → E` is `C^n` (`n ≠ 0`) on an open set `S`, then `partialEps f` is continuous on
`S`. -/
theorem continuousOn_partialEps {f : ℝ × ℝ → E} {S : Set (ℝ × ℝ)} {n : ℕ∞ω}
    (hS : IsOpen S) (hf : ContDiffOn ℝ n f S) (hn : n ≠ 0) :
    ContinuousOn (partialEps f) S := by
  have hfderiv : ContinuousOn (fderiv ℝ f) S :=
    hf.continuousOn_fderiv_of_isOpen hS (ENat.one_le_iff_ne_zero_withTop.mpr hn)
  have heval : ContinuousOn (fun p ↦ fderiv ℝ f p (0, 1)) S :=
    (ContinuousLinearMap.apply ℝ E (0, 1)).continuous.comp_continuousOn hfderiv
  exact heval.congr fun p hp ↦
    DifferentiableAt.partialEps_eq_fderiv
      ((hf.differentiableOn hn).differentiableAt (hS.mem_nhds hp))

end PartialDerivatives

section ContinuousLinearMapComm

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Continuous linear maps commute with `partialA` at any point where `f` is differentiable. -/
theorem partialA_comp_continuousLinearMap {f : ℝ × ℝ → E} {p : ℝ × ℝ} (G : E →L[ℝ] F)
    (hf : DifferentiableAt ℝ f p) :
    partialA (fun q ↦ G (f q)) p = G (partialA f p) := by
  rcases p with ⟨a, ε⟩
  change partialA (⇑G ∘ f) (a, ε) = G (partialA f (a, ε))
  rw [HasFDerivAt.partialA_eq (G.hasFDerivAt.comp (a, ε) hf.hasFDerivAt),
    DifferentiableAt.partialA_eq_fderiv hf, ContinuousLinearMap.comp_apply]

/-- Continuous linear maps commute with `partialEps` at any point where `f` is differentiable. -/
theorem partialEps_comp_continuousLinearMap {f : ℝ × ℝ → E} {p : ℝ × ℝ} (G : E →L[ℝ] F)
    (hf : DifferentiableAt ℝ f p) :
    partialEps (fun q ↦ G (f q)) p = G (partialEps f p) := by
  rcases p with ⟨a, ε⟩
  change partialEps (⇑G ∘ f) (a, ε) = G (partialEps f (a, ε))
  rw [HasFDerivAt.partialEps_eq (G.hasFDerivAt.comp (a, ε) hf.hasFDerivAt),
    DifferentiableAt.partialEps_eq_fderiv hf, ContinuousLinearMap.comp_apply]

end ContinuousLinearMapComm

/-! ### 2. Implicit contour slope fields -/

/-- Implicit contour slope `-(∂f/∂ε)/(∂f/∂a)` for a curve `a(ε)` along a level set of
`f : ℝ × ℝ → ℝ`. -/
noncomputable def contourSlopeA (f : ℝ × ℝ → ℝ) (a ε : ℝ) : ℝ :=
  -partialEps f (a, ε) / partialA f (a, ε)

/-- Unfolding lemma for `contourSlopeA`. -/
theorem contourSlopeA_def (f : ℝ × ℝ → ℝ) (a ε : ℝ) :
    contourSlopeA f a ε = -partialEps f (a, ε) / partialA f (a, ε) := by
  rfl

/-- Reciprocal implicit contour slope `-(∂f/∂a)/(∂f/∂ε)` for a curve `ε(a)` along a level set of
`f : ℝ × ℝ → ℝ`. -/
noncomputable def contourSlopeEps (f : ℝ × ℝ → ℝ) (a ε : ℝ) : ℝ :=
  -partialA f (a, ε) / partialEps f (a, ε)

/-- Unfolding lemma for `contourSlopeEps`. -/
theorem contourSlopeEps_def (f : ℝ × ℝ → ℝ) (a ε : ℝ) :
    contourSlopeEps f a ε = -partialA f (a, ε) / partialEps f (a, ε) := by
  rfl

/-- Primary contour slope of `f ∘ Prod.swap` at `(ε, a)` equals `contourSlopeEps f a ε`. -/
@[simp, grind =]
theorem contourSlopeA_comp_swap (f : ℝ × ℝ → ℝ) (ε a : ℝ) :
    contourSlopeA (f ∘ Prod.swap) ε a = contourSlopeEps f a ε := by
  rfl

/-- Reciprocal contour slope of `f ∘ Prod.swap` at `(ε, a)` equals `contourSlopeA f a ε`. -/
@[simp, grind =]
theorem contourSlopeEps_comp_swap (f : ℝ × ℝ → ℝ) (ε a : ℝ) :
    contourSlopeEps (f ∘ Prod.swap) ε a = contourSlopeA f a ε := by
  rfl

/-- When both coordinate partial derivatives of `f` are nonzero at `(a, ε)`, the primary and
reciprocal contour slopes multiply to `1`. -/
theorem contourSlopeA_mul_contourSlopeEps {f : ℝ × ℝ → ℝ} {a ε : ℝ}
    (hpa : partialA f (a, ε) ≠ 0) (hpe : partialEps f (a, ε) ≠ 0) :
    contourSlopeA f a ε * contourSlopeEps f a ε = 1 := by
  rw [contourSlopeA_def, contourSlopeEps_def]
  field_simp

/-- When both coordinate partial derivatives of `f` are nonzero at `(a, ε)`, the reciprocal contour
slope `contourSlopeEps f a ε` equals `(contourSlopeA f a ε)⁻¹`. -/
theorem contourSlopeEps_eq_inv_contourSlopeA {f : ℝ × ℝ → ℝ} {a ε : ℝ}
    (hpa : partialA f (a, ε) ≠ 0) (hpe : partialEps f (a, ε) ≠ 0) :
    contourSlopeEps f a ε = (contourSlopeA f a ε)⁻¹ :=
  eq_inv_of_mul_eq_one_right (contourSlopeA_mul_contourSlopeEps hpa hpe)

/-! ### 3. Chain rule and forward derivation of the contour ODEs -/

private lemma differentiableAt_comp_swap {f : ℝ × ℝ → ℝ} {a ε : ℝ}
    (hf : DifferentiableAt ℝ f (a, ε)) :
    DifferentiableAt ℝ (f ∘ Prod.swap) (ε, a) :=
  hf.comp (ε, a) (differentiableAt_snd.prodMk differentiableAt_fst)

/-- Chain rule for `s ↦ f (a s, s)` within a set `J` at `ε`: its derivative within `J` is
`partialA f (a ε, ε) * a' + partialEps f (a ε, ε)`. -/
theorem hasDerivWithinAt_comp_curveA {f : ℝ × ℝ → ℝ} {a : ℝ → ℝ} {J : Set ℝ} {ε a' : ℝ}
    (hf : DifferentiableAt ℝ f (a ε, ε)) (ha : HasDerivWithinAt a a' J ε) :
    HasDerivWithinAt (fun s ↦ f (a s, s))
      (partialA f (a ε, ε) * a' + partialEps f (a ε, ε)) J ε := by
  let γ : ℝ → ℝ × ℝ := fun s ↦ (a s, s)
  have hcurve : HasFDerivWithinAt γ
      ((ContinuousLinearMap.toSpanSingleton ℝ a').prod (ContinuousLinearMap.id ℝ ℝ)) J ε :=
    ha.hasFDerivWithinAt.prodMk (hasFDerivWithinAt_id ε J)
  have hfγ : HasFDerivAt f (fderiv ℝ f (γ ε)) (γ ε) := hf.hasFDerivAt
  have hcomp := (hfγ.comp_hasFDerivWithinAt ε hcurve).hasDerivWithinAt
  have hdecomp : ((a', (1 : ℝ)) : ℝ × ℝ) = a' • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hval :
      fderiv ℝ f (a ε, ε) (a', 1) = partialA f (a ε, ε) * a' + partialEps f (a ε, ε) := by
    rw [hdecomp, map_add, map_smul, ← DifferentiableAt.partialA_eq_fderiv hf,
      ← DifferentiableAt.partialEps_eq_fderiv hf, smul_eq_mul, mul_comm]
  simpa only [γ, Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul,
    ContinuousLinearMap.id_apply, hval] using hcomp

/-- Chain rule for `s ↦ f (a s, s)` at `ε`: its derivative is
`partialA f (a ε, ε) * a' + partialEps f (a ε, ε)`. -/
theorem hasDerivAt_comp_curveA {f : ℝ × ℝ → ℝ} {a : ℝ → ℝ} {ε a' : ℝ}
    (hf : DifferentiableAt ℝ f (a ε, ε)) (ha : HasDerivAt a a' ε) :
    HasDerivAt (fun s ↦ f (a s, s)) (partialA f (a ε, ε) * a' + partialEps f (a ε, ε)) ε :=
  hasDerivWithinAt_univ.mp (hasDerivWithinAt_comp_curveA hf ha.hasDerivWithinAt)

/-- Chain rule for `s ↦ f (s, ε s)` within a set `J` at `a`: its derivative within `J` is
`partialA f (a, ε a) + partialEps f (a, ε a) * ε'`. -/
theorem hasDerivWithinAt_comp_curveEps {f : ℝ × ℝ → ℝ} {ε : ℝ → ℝ} {J : Set ℝ} {a ε' : ℝ}
    (hf : DifferentiableAt ℝ f (a, ε a)) (hε : HasDerivWithinAt ε ε' J a) :
    HasDerivWithinAt (fun s ↦ f (s, ε s))
      (partialA f (a, ε a) + partialEps f (a, ε a) * ε') J a := by
  have hswap := hasDerivWithinAt_comp_curveA (differentiableAt_comp_swap hf) hε
  simpa only [Function.comp_apply, Prod.swap_prod_mk, partialA_comp_swap, partialEps_comp_swap,
    add_comm] using hswap

/-- Chain rule for `s ↦ f (s, ε s)` at `a`: its derivative is
`partialA f (a, ε a) + partialEps f (a, ε a) * ε'`. -/
theorem hasDerivAt_comp_curveEps {f : ℝ × ℝ → ℝ} {ε : ℝ → ℝ} {a ε' : ℝ}
    (hf : DifferentiableAt ℝ f (a, ε a)) (hε : HasDerivAt ε ε' a) :
    HasDerivAt (fun s ↦ f (s, ε s)) (partialA f (a, ε a) + partialEps f (a, ε a) * ε') a :=
  hasDerivWithinAt_univ.mp (hasDerivWithinAt_comp_curveEps hf hε.hasDerivWithinAt)

/-- Implicit differentiation of a level curve `f(a(s), s) = c` near `ε` yields the linear contour
relation `(∂f/∂a)(a(ε), ε) · a' + (∂f/∂ε)(a(ε), ε) = 0`, independent of `c`. -/
theorem linear_ode_of_level_curveA {f : ℝ × ℝ → ℝ} {a : ℝ → ℝ} {ε a' c : ℝ}
    (hlevel : ∀ᶠ s in 𝓝 ε, f (a s, s) = c)
    (hf : DifferentiableAt ℝ f (a ε, ε)) (ha : HasDerivAt a a' ε) :
    partialA f (a ε, ε) * a' + partialEps f (a ε, ε) = 0 := by
  have hconst : HasDerivAt (fun s ↦ f (a s, s)) 0 ε :=
    (hasDerivAt_const ε c).congr_of_eventuallyEq hlevel
  exact (hasDerivAt_comp_curveA hf ha).unique hconst

/-- When `f(a(s), s) = c` near `ε` and `partialA f (a ε, ε) ≠ 0`, the derivative `a'` at `ε` is
uniquely determined by `contourSlopeA f (a ε) ε = -(∂f/∂ε)/(∂f/∂a)`. -/
theorem contour_ode_of_level_curveA {f : ℝ × ℝ → ℝ} {a : ℝ → ℝ} {ε a' c : ℝ}
    (hlevel : ∀ᶠ s in 𝓝 ε, f (a s, s) = c)
    (hf : DifferentiableAt ℝ f (a ε, ε)) (ha : HasDerivAt a a' ε)
    (hpa : partialA f (a ε, ε) ≠ 0) :
    a' = contourSlopeA f (a ε) ε ∧ HasDerivAt a (contourSlopeA f (a ε) ε) ε := by
  have hlin := linear_ode_of_level_curveA hlevel hf ha
  have ha' : a' = contourSlopeA f (a ε) ε := by
    rw [contourSlopeA_def, eq_div_iff hpa, mul_comm]
    linarith
  exact ⟨ha', ha' ▸ ha⟩

/-- Implicit differentiation of a level curve `f(s, ε(s)) = c` near `a` yields the reciprocal
linear contour relation `(∂f/∂a)(a, ε(a)) + (∂f/∂ε)(a, ε(a)) · ε' = 0`, independent of `c`. -/
theorem linear_ode_of_level_curveEps {f : ℝ × ℝ → ℝ} {ε : ℝ → ℝ} {a ε' c : ℝ}
    (hlevel : ∀ᶠ s in 𝓝 a, f (s, ε s) = c)
    (hf : DifferentiableAt ℝ f (a, ε a)) (hε : HasDerivAt ε ε' a) :
    partialA f (a, ε a) + partialEps f (a, ε a) * ε' = 0 := by
  have hswap := linear_ode_of_level_curveA (f := f ∘ Prod.swap) hlevel
    (differentiableAt_comp_swap hf) hε
  simpa only [partialA_comp_swap, partialEps_comp_swap, Prod.swap_prod_mk, add_comm] using hswap

/-- When `f(s, ε(s)) = c` near `a` and `partialEps f (a, ε a) ≠ 0`, the derivative `ε'` at `a` is
uniquely determined by `contourSlopeEps f a (ε a) = -(∂f/∂a)/(∂f/∂ε)`. -/
theorem contour_ode_of_level_curveEps {f : ℝ × ℝ → ℝ} {ε : ℝ → ℝ} {a ε' c : ℝ}
    (hlevel : ∀ᶠ s in 𝓝 a, f (s, ε s) = c)
    (hf : DifferentiableAt ℝ f (a, ε a)) (hε : HasDerivAt ε ε' a)
    (hpe : partialEps f (a, ε a) ≠ 0) :
    ε' = contourSlopeEps f a (ε a) ∧ HasDerivAt ε (contourSlopeEps f a (ε a)) a := by
  have hpa_swap : partialA (f ∘ Prod.swap) (ε a, a) ≠ 0 := by
    simpa only [partialA_comp_swap, Prod.swap_prod_mk] using hpe
  simpa only [contourSlopeA_comp_swap] using
    contour_ode_of_level_curveA (f := f ∘ Prod.swap) hlevel
      (differentiableAt_comp_swap hf) hε hpa_swap

/-! ### 4. Converse `c`-independent level-set conservation -/

/-- Any differentiable curve `ε ↦ a ε` on an order-connected set `J ⊆ ℝ` satisfying the linear
contour ODE `(∂f/∂a)(a ε, ε) · a'(ε) + (∂f/∂ε)(a ε, ε) = 0` conserves the value of `f`, so
`f (a ε, ε) = f (a ε₀, ε₀)` for all `ε ∈ J` regardless of the level value. -/
theorem level_eq_of_linear_odeA {f : ℝ × ℝ → ℝ} {J : Set ℝ} {a a' : ℝ → ℝ} {ε₀ : ℝ}
    (hJ : J.OrdConnected) (hε₀ : ε₀ ∈ J)
    (hf : ∀ ε ∈ J, DifferentiableAt ℝ f (a ε, ε))
    (ha : ∀ ε ∈ J, HasDerivWithinAt a (a' ε) J ε)
    (hode : ∀ ε ∈ J, partialA f (a ε, ε) * a' ε + partialEps f (a ε, ε) = 0) :
    ∀ ε ∈ J, f (a ε, ε) = f (a ε₀, ε₀) := by
  intro ε hε
  have hg : ∀ s ∈ J, HasDerivWithinAt (fun t ↦ f (a t, t)) 0 J s := fun s hs ↦ by
    simpa only [hode s hs] using hasDerivWithinAt_comp_curveA (hf s hs) (ha s hs)
  have hnorm := hJ.convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t ↦ f (a t, t)) (f' := fun _ ↦ (0 : ℝ)) (C := 0) hg (fun _ _ ↦ by simp) hε₀ hε
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
  exact hnorm

/-- Any curve `ε ↦ a ε` on an order-connected set `J ⊆ ℝ` with `partialA f (a ε, ε) ≠ 0` that
solves `da/dε = contourSlopeA f (a ε) ε` within `J` stays on the single contour passing through
`(a ε₀, ε₀)`. -/
theorem level_eq_of_contour_odeA {f : ℝ × ℝ → ℝ} {J : Set ℝ} {a : ℝ → ℝ} {ε₀ : ℝ}
    (hJ : J.OrdConnected) (hε₀ : ε₀ ∈ J)
    (hf : ∀ ε ∈ J, DifferentiableAt ℝ f (a ε, ε))
    (hpa : ∀ ε ∈ J, partialA f (a ε, ε) ≠ 0)
    (ha : ∀ ε ∈ J, HasDerivWithinAt a (contourSlopeA f (a ε) ε) J ε) :
    ∀ ε ∈ J, f (a ε, ε) = f (a ε₀, ε₀) := by
  refine level_eq_of_linear_odeA hJ hε₀ hf ha fun ε hε ↦ ?_
  rw [contourSlopeA_def, mul_div_cancel₀ _ (hpa ε hε), neg_add_cancel]

/-- Any differentiable curve `a ↦ ε a` on an order-connected set `J ⊆ ℝ` satisfying the reciprocal
linear contour ODE `(∂f/∂a)(a, ε a) + (∂f/∂ε)(a, ε a) · ε'(a) = 0` conserves `f` across `J`. -/
theorem level_eq_of_linear_odeEps {f : ℝ × ℝ → ℝ} {J : Set ℝ} {ε ε' : ℝ → ℝ} {a₀ : ℝ}
    (hJ : J.OrdConnected) (ha₀ : a₀ ∈ J)
    (hf : ∀ a ∈ J, DifferentiableAt ℝ f (a, ε a))
    (hε : ∀ a ∈ J, HasDerivWithinAt ε (ε' a) J a)
    (hode : ∀ a ∈ J, partialA f (a, ε a) + partialEps f (a, ε a) * ε' a = 0) :
    ∀ a ∈ J, f (a, ε a) = f (a₀, ε a₀) := by
  refine level_eq_of_linear_odeA (f := f ∘ Prod.swap) hJ ha₀
    (fun a ha ↦ differentiableAt_comp_swap (hf a ha)) hε fun a ha ↦ ?_
  simpa only [partialA_comp_swap, partialEps_comp_swap, Prod.swap_prod_mk, add_comm] using
    hode a ha

/-- Any curve `a ↦ ε a` on an order-connected set `J ⊆ ℝ` with `partialEps f (a, ε a) ≠ 0` that
solves `dε/da = contourSlopeEps f a (ε a)` within `J` stays on the single contour passing through
`(a₀, ε a₀)`. -/
theorem level_eq_of_contour_odeEps {f : ℝ × ℝ → ℝ} {J : Set ℝ} {ε : ℝ → ℝ} {a₀ : ℝ}
    (hJ : J.OrdConnected) (ha₀ : a₀ ∈ J)
    (hf : ∀ a ∈ J, DifferentiableAt ℝ f (a, ε a))
    (hpe : ∀ a ∈ J, partialEps f (a, ε a) ≠ 0)
    (hε : ∀ a ∈ J, HasDerivWithinAt ε (contourSlopeEps f a (ε a)) J a) :
    ∀ a ∈ J, f (a, ε a) = f (a₀, ε a₀) := by
  refine level_eq_of_contour_odeA (f := f ∘ Prod.swap) hJ ha₀
    (fun a ha ↦ differentiableAt_comp_swap (hf a ha)) (fun a ha ↦ ?_) hε
  simpa only [partialA_comp_swap, Prod.swap_prod_mk] using hpe a ha

/-- Punctured-basepoint level-set conservation for `ε ↦ a ε`: if `J ⊆ ℝ` is order-connected,
`ε₀ ∈ J`, `f` is continuous at `(a ε₀, ε₀)`, `a` is continuous within `J` at `ε₀`, and on `J \ {ε₀}`
the function `f` is differentiable along `s ↦ (a s, s)` and `a` has derivative `a' ε` within `J`
satisfying `(∂f/∂a)(a ε, ε) · a'(ε) + (∂f/∂ε)(a ε, ε) = 0`, then `f (a ε, ε) = f (a ε₀, ε₀)` for
all `ε ∈ J`. -/
theorem level_eq_of_linear_odeA_punctured {f : ℝ × ℝ → ℝ} {J : Set ℝ} (hJ : J.OrdConnected)
    {ε₀ : ℝ} (hε₀ : ε₀ ∈ J) {a a' : ℝ → ℝ}
    (hf₀ : ContinuousAt f (a ε₀, ε₀)) (ha₀ : ContinuousWithinAt a J ε₀)
    (hf : ∀ ε ∈ J, ε ≠ ε₀ → DifferentiableAt ℝ f (a ε, ε))
    (ha : ∀ ε ∈ J, ε ≠ ε₀ → HasDerivWithinAt a (a' ε) J ε)
    (hode : ∀ ε ∈ J, ε ≠ ε₀ → partialA f (a ε, ε) * a' ε + partialEps f (a ε, ε) = 0) :
    ∀ ε ∈ J, f (a ε, ε) = f (a ε₀, ε₀) := by
  have hg₀ : Tendsto (fun δ ↦ f (a δ, δ)) (𝓝[J] ε₀) (𝓝 (f (a ε₀, ε₀))) :=
    hf₀.tendsto.comp
      (ha₀.tendsto.prodMk_nhds (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds))
  intro ε hε
  rcases lt_trichotomy ε ε₀ with hlt | rfl | hgt
  · have hsubJ : Icc ε ε₀ ⊆ J := hJ.out hε hε₀
    have hle : 𝓝[<] ε₀ ≤ 𝓝[J] ε₀ :=
      nhdsWithin_le_iff.mpr
        (mem_of_superset (Ioo_mem_nhdsLT hlt) (Ioo_subset_Icc_self.trans hsubJ))
    have hev : (fun _ : ℝ ↦ f (a ε, ε)) =ᶠ[𝓝[<] ε₀] fun δ ↦ f (a δ, δ) := by
      filter_upwards [Ioo_mem_nhdsLT hlt] with δ hδ
      have hδ_sub : Icc ε δ ⊆ J := (Icc_subset_Icc_right hδ.2.le).trans hsubJ
      exact (level_eq_of_linear_odeA ordConnected_Icc (left_mem_Icc.mpr hδ.1.le)
        (fun s hs ↦ hf s (hδ_sub hs) (lt_of_le_of_lt hs.2 hδ.2).ne)
        (fun s hs ↦ (ha s (hδ_sub hs) (lt_of_le_of_lt hs.2 hδ.2).ne).mono hδ_sub)
        (fun s hs ↦ hode s (hδ_sub hs) (lt_of_le_of_lt hs.2 hδ.2).ne)
        δ (right_mem_Icc.mpr hδ.1.le)).symm
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev) (hg₀.mono_left hle)
  · rfl
  · have hsubJ : Icc ε₀ ε ⊆ J := hJ.out hε₀ hε
    have hle : 𝓝[>] ε₀ ≤ 𝓝[J] ε₀ :=
      nhdsWithin_le_iff.mpr
        (mem_of_superset (Ioo_mem_nhdsGT hgt) (Ioo_subset_Icc_self.trans hsubJ))
    have hev : (fun _ : ℝ ↦ f (a ε, ε)) =ᶠ[𝓝[>] ε₀] fun δ ↦ f (a δ, δ) := by
      filter_upwards [Ioo_mem_nhdsGT hgt] with δ hδ
      have hδ_sub : Icc δ ε ⊆ J := (Icc_subset_Icc_left hδ.1.le).trans hsubJ
      exact (level_eq_of_linear_odeA ordConnected_Icc (right_mem_Icc.mpr hδ.2.le)
        (fun s hs ↦ hf s (hδ_sub hs) (lt_of_lt_of_le hδ.1 hs.1).ne')
        (fun s hs ↦ (ha s (hδ_sub hs) (lt_of_lt_of_le hδ.1 hs.1).ne').mono hδ_sub)
        (fun s hs ↦ hode s (hδ_sub hs) (lt_of_lt_of_le hδ.1 hs.1).ne')
        δ (left_mem_Icc.mpr hδ.2.le)).symm
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev) (hg₀.mono_left hle)

/-- Punctured-basepoint level-set conservation for the primary contour ODE: if `J ⊆ ℝ` is
order-connected, `ε₀ ∈ J`, `f` is continuous at `(a ε₀, ε₀)`, `a` is continuous within `J` at `ε₀`,
and at every `ε ∈ J` with `ε ≠ ε₀` the function `f` is differentiable at `(a ε, ε)`,
`partialA f (a ε, ε) ≠ 0`, and `a` solves `da/dε = contourSlopeA f (a ε) ε` within `J`, then
`f (a ε, ε) = f (a ε₀, ε₀)` for all `ε ∈ J`. -/
theorem level_eq_of_contour_odeA_punctured {f : ℝ × ℝ → ℝ} {J : Set ℝ} (hJ : J.OrdConnected)
    {ε₀ : ℝ} (hε₀ : ε₀ ∈ J) {a : ℝ → ℝ}
    (hf₀ : ContinuousAt f (a ε₀, ε₀)) (ha₀ : ContinuousWithinAt a J ε₀)
    (hf : ∀ ε ∈ J, ε ≠ ε₀ → DifferentiableAt ℝ f (a ε, ε))
    (hpa : ∀ ε ∈ J, ε ≠ ε₀ → partialA f (a ε, ε) ≠ 0)
    (ha : ∀ ε ∈ J, ε ≠ ε₀ → HasDerivWithinAt a (contourSlopeA f (a ε) ε) J ε) :
    ∀ ε ∈ J, f (a ε, ε) = f (a ε₀, ε₀) := by
  refine level_eq_of_linear_odeA_punctured hJ hε₀ hf₀ ha₀ hf ha fun ε hε hne ↦ ?_
  rw [contourSlopeA_def, mul_div_cancel₀ _ (hpa ε hε hne), neg_add_cancel]

/-- Punctured-basepoint level-set conservation for `a ↦ ε a`: if `J ⊆ ℝ` is order-connected,
`a₀ ∈ J`, `f` is continuous at `(a₀, ε a₀)`, `ε` is continuous within `J` at `a₀`, and on `J \ {a₀}`
the function `f` is differentiable along `s ↦ (s, ε s)` and `ε` has derivative `ε' a` within `J`
satisfying `(∂f/∂a)(a, ε a) + (∂f/∂ε)(a, ε a) · ε'(a) = 0`, then `f (a, ε a) = f (a₀, ε a₀)` for
all `a ∈ J`. -/
theorem level_eq_of_linear_odeEps_punctured {f : ℝ × ℝ → ℝ} {J : Set ℝ} (hJ : J.OrdConnected)
    {a₀ : ℝ} (ha₀ : a₀ ∈ J) {ε ε' : ℝ → ℝ}
    (hf₀ : ContinuousAt f (a₀, ε a₀)) (hε₀ : ContinuousWithinAt ε J a₀)
    (hf : ∀ a ∈ J, a ≠ a₀ → DifferentiableAt ℝ f (a, ε a))
    (hε : ∀ a ∈ J, a ≠ a₀ → HasDerivWithinAt ε (ε' a) J a)
    (hode : ∀ a ∈ J, a ≠ a₀ → partialA f (a, ε a) + partialEps f (a, ε a) * ε' a = 0) :
    ∀ a ∈ J, f (a, ε a) = f (a₀, ε a₀) := by
  refine level_eq_of_linear_odeA_punctured (f := f ∘ Prod.swap) hJ ha₀
    (hf₀.comp (f := Prod.swap) continuous_swap.continuousAt) hε₀
    (fun a ha hne ↦ differentiableAt_comp_swap (hf a ha hne)) hε fun a ha hne ↦ ?_
  simpa only [partialA_comp_swap, partialEps_comp_swap, Prod.swap_prod_mk, add_comm] using
    hode a ha hne

/-- Punctured-basepoint level-set conservation for the reciprocal contour ODE: if `J ⊆ ℝ` is
order-connected, `a₀ ∈ J`, `f` is continuous at `(a₀, ε a₀)`, `ε` is continuous within `J` at `a₀`,
and at every `a ∈ J` with `a ≠ a₀` the function `f` is differentiable at `(a, ε a)`,
`partialEps f (a, ε a) ≠ 0`, and `ε` solves `dε/da = contourSlopeEps f a (ε a)` within `J`, then
`f (a, ε a) = f (a₀, ε a₀)` for all `a ∈ J`. -/
theorem level_eq_of_contour_odeEps_punctured {f : ℝ × ℝ → ℝ} {J : Set ℝ} (hJ : J.OrdConnected)
    {a₀ : ℝ} (ha₀ : a₀ ∈ J) {ε : ℝ → ℝ}
    (hf₀ : ContinuousAt f (a₀, ε a₀)) (hε₀ : ContinuousWithinAt ε J a₀)
    (hf : ∀ a ∈ J, a ≠ a₀ → DifferentiableAt ℝ f (a, ε a))
    (hpe : ∀ a ∈ J, a ≠ a₀ → partialEps f (a, ε a) ≠ 0)
    (hε : ∀ a ∈ J, a ≠ a₀ → HasDerivWithinAt ε (contourSlopeEps f a (ε a)) J a) :
    ∀ a ∈ J, f (a, ε a) = f (a₀, ε a₀) := by
  refine level_eq_of_contour_odeA_punctured (f := f ∘ Prod.swap) hJ ha₀
    (hf₀.comp (f := Prod.swap) continuous_swap.continuousAt) hε₀
    (fun a ha hne ↦ differentiableAt_comp_swap (hf a ha hne)) (fun a ha hne ↦ ?_) hε
  simpa only [partialA_comp_swap, Prod.swap_prod_mk] using hpe a ha hne

end Papers.arxiv_2408_08390

end
