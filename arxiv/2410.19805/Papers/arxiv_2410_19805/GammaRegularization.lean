/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zichang Liu, "The Distance Between the
   Perturbation of a Convex Function and its $\Gamma$-regularization", arXiv:2410.19805 (v1),
   https://arxiv.org/abs/2410.19805v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.ConvexEnvelope
public import PaperLib.Analysis.Convex.NonconvexEnvelope
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap

import PaperLib.Analysis.Convex.DirectionalDerivative
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# $\Gamma$-Regularization of Bounded Functions on Open Domains

Formalizes Definition 1.2 of Zichang Liu, *The Distance Between the Perturbation of a Convex
Function and its $\Gamma$-regularization* (`arXiv:2410.19805v1`): for a function $u : \Omega \to \R$
on a subset $\Omega \subset E$ of a real normed space (in particular $E = \R^n$), its
$\Gamma$-regularization $u^{**}$ is the pointwise supremum of all continuous affine functions
majorized by $u$ on $\Omega$. Inside an open set $\Omega$ (and on the interior of its convex hull),
$u^{**}$ coincides with the greatest convex minorant `Convex.convexEnvelopeOf Ω u`.

## Main declarations

* `Papers.arxiv_2410_19805.IsAffineMinorantOn`: continuous affine minorant predicate on `Ω`.
* `Papers.arxiv_2410_19805.gammaRegularization`: the $\Gamma$-regularization $u^{**}$.
* `Papers.arxiv_2410_19805.bddBelow_image_of_isBounded`: boundedness of $u(\Omega)$ yields
  `BddBelow (u '' Ω)`.
* `Papers.arxiv_2410_19805.gammaRegularization_eq_sSup_affineMap`: equivalence with the supremum
  over all affine maps `E →ᵃ[ℝ] ℝ` majorized by $u$ on $\Omega$ in finite dimensions.
* `Papers.arxiv_2410_19805.gammaRegularization_eq_convexEnvelopeOf_of_mem_interior`: equality
  $u^{**}(x) = \mathrm{convexEnvelopeOf}\ \Omega\ u\ x$ on
  $\mathrm{interior}(\mathrm{conv}\,\Omega)$.
* `Papers.arxiv_2410_19805.gammaRegularization_convexOn_interior`: convexity of $u^{**}$ on
  $\mathrm{interior}(\mathrm{conv}\,\Omega)$.
* `Papers.arxiv_2410_19805.le_gammaRegularization_of_isConvexMinorantOf`: on any open set
  $\Omega$, $u^{**}$ majorizes every convex minorant on $\mathrm{conv}\,\Omega$ inside $\Omega$.
* `Papers.arxiv_2410_19805.isConvexEnvelopeOn_gammaRegularization`: on a convex open domain
  $\Omega$, $u^{**}$ is the greatest convex minorant of $u$ on $\Omega$.
* `Papers.arxiv_2410_19805.gammaRegularization_comp_linearMap_le`: slice monotonicity
  $u^{**}(T x') \le (u \circ T)^{**}(x')$ along a continuous linear map $T$.

## Source correspondence

* `main.tex` (lines 193–195, Definition 1.2):
  `IsAffineMinorantOn`, `gammaRegularization`, `bddBelow_image_of_isBounded`,
  `gammaRegularization_eq_sSup_affineMap`, `gammaRegularization_eq_convexEnvelopeOf_of_mem_open`,
  `gammaRegularization_convexOn_interior`, `le_gammaRegularization_of_isConvexMinorantOf`,
  `isConvexEnvelopeOn_gammaRegularization`.
* `main.tex` (line 226, Section 2 slice bound):
  `gammaRegularization_comp_linearMap_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_19805

open Set

section AffineMinorants

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A continuous affine function `y ↦ ℓ y + c` is an affine minorant of `u : E → ℝ` on `Ω : Set E`
if `ℓ y + c ≤ u y` for every `y ∈ Ω`. -/
def IsAffineMinorantOn (Ω : Set E) (u : E → ℝ) (ℓ : StrongDual ℝ E) (c : ℝ) : Prop :=
  ∀ y ∈ Ω, ℓ y + c ≤ u y

/-- Definitional expansion of `IsAffineMinorantOn`. -/
@[simp]
theorem isAffineMinorantOn_def (Ω : Set E) (u : E → ℝ) (ℓ : StrongDual ℝ E) (c : ℝ) :
    IsAffineMinorantOn Ω u ℓ c ↔ ∀ y ∈ Ω, ℓ y + c ≤ u y := Iff.rfl

/-- Applying a continuous affine minorant `IsAffineMinorantOn Ω u ℓ c` at `y ∈ Ω`. -/
theorem IsAffineMinorantOn.le {Ω : Set E} {u : E → ℝ} {ℓ : StrongDual ℝ E} {c : ℝ}
    (h : IsAffineMinorantOn Ω u ℓ c) {y : E} (hy : y ∈ Ω) : ℓ y + c ≤ u y :=
  h y hy

/-- The $\Gamma$-regularization $u^{**} : E \to \R$ of a function $u$ on $\Omega \subset E$,
defined as the pointwise supremum of all continuous affine minorants of $u$ on $\Omega$. -/
noncomputable def gammaRegularization (Ω : Set E) (u : E → ℝ) (x : E) : ℝ :=
  sSup {r : ℝ | ∃ (ℓ : StrongDual ℝ E) (c : ℝ), IsAffineMinorantOn Ω u ℓ c ∧ ℓ x + c = r}

/-- Definitional expansion of `gammaRegularization`. -/
theorem gammaRegularization_def (Ω : Set E) (u : E → ℝ) (x : E) :
    gammaRegularization Ω u x =
      sSup {r : ℝ | ∃ (ℓ : StrongDual ℝ E) (c : ℝ), IsAffineMinorantOn Ω u ℓ c ∧ ℓ x + c = r} :=
  rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- If `u` is bounded on `Ω`, then `u '' Ω` is bounded below. -/
theorem bddBelow_image_of_isBounded {Ω : Set E} {u : E → ℝ}
    (hb : Bornology.IsBounded (u '' Ω)) : BddBelow (u '' Ω) :=
  hb.bddBelow

/-- If `u` is bounded below on `Ω`, the set of affine-minorant values at any `x : E` is
nonempty. -/
theorem nonempty_affineMinorant_values {Ω : Set E} {u : E → ℝ} (hb : BddBelow (u '' Ω)) (x : E) :
    {r : ℝ | ∃ (ℓ : StrongDual ℝ E) (c : ℝ),
      IsAffineMinorantOn Ω u ℓ c ∧ ℓ x + c = r}.Nonempty := by
  obtain ⟨m, hm⟩ := hb
  exact ⟨m, 0, m, fun y hy ↦ by simpa using hm ⟨y, hy, rfl⟩, by simp⟩

/-- Upper bound on `gammaRegularization Ω u x` from a uniform upper bound on all continuous
affine minorants of `u` on `Ω`, provided `u` is bounded below on `Ω`. -/
theorem gammaRegularization_le_of_forall {Ω : Set E} {u : E → ℝ} (hb : BddBelow (u '' Ω))
    {x : E} {M : ℝ}
    (hM : ∀ (ℓ : StrongDual ℝ E) (c : ℝ), IsAffineMinorantOn Ω u ℓ c → ℓ x + c ≤ M) :
    gammaRegularization Ω u x ≤ M :=
  csSup_le (nonempty_affineMinorant_values hb x) fun _ ⟨ℓ, c, hle, hr⟩ ↦ hr ▸ hM ℓ c hle

/-- At any point `x ∈ convexHull ℝ Ω`, the affine-minorant values of `u` on `Ω` are bounded
above. -/
theorem bddAbove_affineMinorant_values_of_mem_convexHull {Ω : Set E} {u : E → ℝ} {x : E}
    (hx : x ∈ convexHull ℝ Ω) :
    BddAbove {r : ℝ | ∃ (ℓ : StrongDual ℝ E) (c : ℝ),
      IsAffineMinorantOn Ω u ℓ c ∧ ℓ x + c = r} := by
  classical
  rw [convexHull_eq_union_convexHull_finite_subsets] at hx
  obtain ⟨t, htΩ, hxt⟩ := by simpa only [mem_iUnion, exists_prop] using hx
  obtain ⟨w, hw0, hw1, rfl⟩ := Finset.mem_convexHull'.mp hxt
  refine ⟨∑ p ∈ t, w p * u p, fun r ⟨ℓ, c, hle, hr⟩ ↦ ?_⟩
  rw [← hr, map_sum]
  have hsum : (∑ p ∈ t, w p * ℓ p) + c = ∑ p ∈ t, w p * (ℓ p + c) := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul]
  simpa [smul_eq_mul, hsum] using Finset.sum_le_sum fun p hp ↦
    mul_le_mul_of_nonneg_left (hle p (htΩ (Finset.mem_coe.mpr hp))) (hw0 p hp)

/-- Any continuous affine minorant `ℓ y + c ≤ u y` on `Ω` bounds `gammaRegularization Ω u x` from
below for every `x ∈ convexHull ℝ Ω`. -/
theorem le_gammaRegularization {Ω : Set E} {u : E → ℝ} {ℓ : StrongDual ℝ E} {c : ℝ}
    (h : IsAffineMinorantOn Ω u ℓ c) {x : E} (hx : x ∈ convexHull ℝ Ω) :
    ℓ x + c ≤ gammaRegularization Ω u x :=
  le_csSup (bddAbove_affineMinorant_values_of_mem_convexHull hx) ⟨ℓ, c, h, rfl⟩

/-- Every constant lower bound `c ≤ u y` on `Ω` bounds `gammaRegularization Ω u x` from below for
every `x ∈ convexHull ℝ Ω`. -/
theorem const_le_gammaRegularization {Ω : Set E} {u : E → ℝ} {c : ℝ} (hc : ∀ y ∈ Ω, c ≤ u y)
    {x : E} (hx : x ∈ convexHull ℝ Ω) : c ≤ gammaRegularization Ω u x := by
  simpa using le_gammaRegularization (ℓ := 0) (c := c) (fun y hy ↦ by simpa using hc y hy) hx

/-- On `convexHull ℝ Ω`, `gammaRegularization Ω u` is bounded above by the convex envelope
`Convex.convexEnvelopeOf Ω u`. -/
theorem gammaRegularization_le_convexEnvelopeOf {Ω : Set E} {u : E → ℝ} (hb : BddBelow (u '' Ω))
    {x : E} (hx : x ∈ convexHull ℝ Ω) :
    gammaRegularization Ω u x ≤ Convex.convexEnvelopeOf Ω u x :=
  csSup_le (nonempty_affineMinorant_values hb x) fun _ ⟨_, _, hle, hr⟩ ↦
    hr ▸ Convex.le_convexEnvelopeOf_of_mem (Convex.isConvexMinorantOf_affine hle) hx

end AffineMinorants

section FiniteDimEquivalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- In a finite-dimensional real normed space, `gammaRegularization Ω u x` equals the
pointwise supremum of all affine maps `f : E →ᵃ[ℝ] ℝ` majorized by `u` on `Ω`. -/
theorem gammaRegularization_eq_sSup_affineMap (Ω : Set E) (u : E → ℝ) (x : E) :
    gammaRegularization Ω u x =
      sSup {r : ℝ | ∃ f : E →ᵃ[ℝ] ℝ, (∀ y ∈ Ω, f y ≤ u y) ∧ f x = r} := by
  rw [gammaRegularization_def]
  congr 1
  ext r
  constructor
  · rintro ⟨ℓ, c, hle, hr⟩
    refine ⟨ℓ.toLinearMap.toAffineMap + AffineMap.const ℝ E c, fun y hy ↦ ?_, ?_⟩
    · simpa using hle y hy
    · simpa using hr
  · rintro ⟨f, hle, hr⟩
    refine ⟨f.linear.toContinuousLinearMap, f 0, fun y hy ↦ ?_, ?_⟩
    · have hfy : f.linear y + f 0 = f y := by simpa using (f.map_vadd 0 y).symm
      simpa [hfy] using hle y hy
    · have hfx : f.linear x + f 0 = f x := by simpa using (f.map_vadd 0 x).symm
      simpa [hfx] using hr

/-- On the interior of `convexHull ℝ Ω` in a finite-dimensional real normed space, the
$\Gamma$-regularization `gammaRegularization Ω u` agrees with the greatest convex minorant
`Convex.convexEnvelopeOf Ω u`. -/
theorem gammaRegularization_eq_convexEnvelopeOf_of_mem_interior {Ω : Set E} {u : E → ℝ}
    (hb : BddBelow (u '' Ω)) {x : E} (hx : x ∈ interior (convexHull ℝ Ω)) :
    gammaRegularization Ω u x = Convex.convexEnvelopeOf Ω u x := by
  classical
  refine le_antisymm (gammaRegularization_le_convexEnvelopeOf hb (interior_subset hx)) ?_
  have hconv := Convex.convexOn_convexEnvelopeOf hb
  obtain ⟨ℓ, hℓ⟩ := TauCeti.nonempty_subdifferential_ite hconv hx
    (hconv.continuousOn_interior.continuousAt (isOpen_interior.mem_nhds hx))
  have hmin : IsAffineMinorantOn Ω u ℓ (Convex.convexEnvelopeOf Ω u x - ℓ x) := by
    intro y hy
    have hsub := (TauCeti.mem_subdifferential_ite_iff _ (interior_subset hx)).1 hℓ y
      (subset_convexHull ℝ Ω hy)
    change Convex.convexEnvelopeOf Ω u x + ℓ (y - x) ≤ Convex.convexEnvelopeOf Ω u y at hsub
    rw [map_sub] at hsub
    linarith [Convex.convexEnvelopeOf_le_of_mem hb hy]
  simpa using le_gammaRegularization hmin (interior_subset hx)

/-- On an open set `Ω`, `gammaRegularization Ω u` agrees with `Convex.convexEnvelopeOf Ω u`
throughout `Ω`. -/
theorem gammaRegularization_eq_convexEnvelopeOf_of_mem_open {Ω : Set E} {u : E → ℝ}
    (hΩ : IsOpen Ω) (hb : BddBelow (u '' Ω)) {x : E} (hx : x ∈ Ω) :
    gammaRegularization Ω u x = Convex.convexEnvelopeOf Ω u x :=
  gammaRegularization_eq_convexEnvelopeOf_of_mem_interior hb
    (interior_maximal (subset_convexHull ℝ Ω) hΩ hx)

/-- On `interior (convexHull ℝ Ω)` (which contains `Ω` whenever `Ω` is open),
`gammaRegularization Ω u` is convex. -/
theorem gammaRegularization_convexOn_interior {Ω : Set E} {u : E → ℝ}
    (hb : BddBelow (u '' Ω)) :
    ConvexOn ℝ (interior (convexHull ℝ Ω)) (gammaRegularization Ω u) := by
  have heq : EqOn (gammaRegularization Ω u) (Convex.convexEnvelopeOf Ω u)
      (interior (convexHull ℝ Ω)) :=
    fun _ hx ↦ gammaRegularization_eq_convexEnvelopeOf_of_mem_interior hb hx
  have hconvHull : ConvexOn ℝ (interior (convexHull ℝ Ω)) (Convex.convexEnvelopeOf Ω u) :=
    (Convex.convexOn_convexEnvelopeOf hb).subset interior_subset (convex_convexHull ℝ Ω).interior
  exact hconvHull.congr heq.symm

/-- On an open set `Ω` (not necessarily convex), inside `Ω`, `gammaRegularization Ω u`
majorizes every convex function on `convexHull ℝ Ω` that is `≤ u` on `Ω`. -/
theorem le_gammaRegularization_of_isConvexMinorantOf {Ω : Set E} {u g : E → ℝ}
    (hΩ : IsOpen Ω) (hb : BddBelow (u '' Ω)) (hg : Convex.IsConvexMinorantOf Ω u g)
    {x : E} (hx : x ∈ Ω) : g x ≤ gammaRegularization Ω u x := by
  rw [gammaRegularization_eq_convexEnvelopeOf_of_mem_open hΩ hb hx]
  exact Convex.le_convexEnvelopeOf_of_mem hg (subset_convexHull ℝ Ω hx)

/-- On an open set `Ω`, `gammaRegularization Ω u` is pointwise bounded above by `u`. -/
theorem gammaRegularization_le {Ω : Set E} {u : E → ℝ} (hΩ : IsOpen Ω) (hb : BddBelow (u '' Ω))
    {x : E} (hx : x ∈ Ω) : gammaRegularization Ω u x ≤ u x := by
  rw [gammaRegularization_eq_convexEnvelopeOf_of_mem_open hΩ hb hx]
  exact Convex.convexEnvelopeOf_le_of_mem hb hx

/-- On a convex open set `Ω`, `gammaRegularization Ω u` is convex on `Ω`. -/
theorem gammaRegularization_convexOn {Ω : Set E} {u : E → ℝ} (hΩ : IsOpen Ω) (hconv : Convex ℝ Ω)
    (hb : BddBelow (u '' Ω)) : ConvexOn ℝ Ω (gammaRegularization Ω u) := by
  have heq : EqOn (gammaRegularization Ω u) (Convex.convexEnvelopeOf Ω u) Ω :=
    fun x hx ↦ gammaRegularization_eq_convexEnvelopeOf_of_mem_open hΩ hb hx
  have hconvHull : ConvexOn ℝ Ω (Convex.convexEnvelopeOf Ω u) :=
    (Convex.convexOn_convexEnvelopeOf hb).subset (subset_convexHull ℝ Ω) hconv
  exact hconvHull.congr heq.symm

/-- On a convex open set `Ω`, `gammaRegularization Ω u` is the greatest convex minorant of `u` on
`Ω` (`Convex.IsConvexEnvelopeOn Ω u (gammaRegularization Ω u)`). -/
theorem isConvexEnvelopeOn_gammaRegularization {Ω : Set E} {u : E → ℝ} (hΩ : IsOpen Ω)
    (hconv : Convex ℝ Ω) (hb : BddBelow (u '' Ω)) :
    Convex.IsConvexEnvelopeOn Ω u (gammaRegularization Ω u) := by
  refine ⟨⟨gammaRegularization_convexOn hΩ hconv hb, fun x hx ↦ gammaRegularization_le hΩ hb hx⟩,
    fun h hh x hx ↦ ?_⟩
  rw [gammaRegularization_eq_convexEnvelopeOf_of_mem_open hΩ hb hx]
  have hh' : Convex.IsConvexMinorantOf Ω u h := by
    rwa [Convex.isConvexMinorantOf_of_convex hconv]
  exact Convex.le_convexEnvelopeOf_of_mem hh' (subset_convexHull ℝ Ω hx)

end FiniteDimEquivalence

section SliceMonotonicity

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- Restricting a function `u` on `Ω` along a continuous linear map `T : E' →L[ℝ] E` mapping
`S'` into `Ω` yields `gammaRegularization Ω u (T x') ≤ gammaRegularization S' u' x'` for every
`x' ∈ convexHull ℝ S'` whenever `u' = u ∘ T` on `S'`. -/
theorem gammaRegularization_comp_linearMap_le (T : E' →L[ℝ] E) {Ω : Set E} {S' : Set E'}
    {u : E → ℝ} {u' : E' → ℝ} (hmap : T '' S' ⊆ Ω) (hb : BddBelow (u '' Ω))
    (heq : ∀ y ∈ S', u' y = u (T y)) {x' : E'} (hx' : x' ∈ convexHull ℝ S') :
    gammaRegularization Ω u (T x') ≤ gammaRegularization S' u' x' := by
  refine csSup_le (nonempty_affineMinorant_values hb (T x')) fun r ⟨ℓ, c, hle, hr⟩ ↦ ?_
  rw [← hr]
  have hmin' : IsAffineMinorantOn S' u' (ℓ.comp T) c := by
    intro y hy
    rw [heq y hy]
    exact hle (T y) (hmap (mem_image_of_mem T hy))
  simpa using le_gammaRegularization hmin' hx'

end SliceMonotonicity

end Papers.arxiv_2410_19805
