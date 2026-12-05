

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rubén Medina, Andrés Quilis, "Non-uniformly
   continuous nearest point maps", arXiv:2402.04747, https://arxiv.org/abs/2402.04747. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.CompactProjection
public import PaperLib.Analysis.NormedSpace.KadetsRenorming
public import PaperLib.Geometry.Convex.MinkowskiNorm

import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Blueprint Norm and Modulus-of-Continuity Lower Bounds for Nearest Point Maps

This module formalizes Section 2 (`Blueprint norm`) of R. Medina and A. Quilis,
*Non-uniformly continuous nearest point maps*
(`Non_uniformly_continuous_NPM.tex`, lines 318–467),
working directly on genuine real normed spaces `(X, ‖·‖)` without proxy parameter tuples or
validity wrappers:

- **Blueprint points and corner vectors**: `blueprintPointPos` ($x^+_\alpha$),
  `blueprintPointNeg` ($x^-_\alpha$), `blueprintCornerPos` ($y^+_\alpha$),
  and `blueprintCornerNeg` ($y^-_\alpha$), together with reflection symmetries and
  strict ambient-norm bounds $\|y^\pm_\alpha\| < 1 - \rho / 8$.
- **Blueprint slice, centered symmetric convex body, and Minkowski gauge norm**:
  `blueprintSlice` ($S_\alpha$), `blueprintBody` ($B_\alpha$), closedness
  in arbitrary (possibly infinite-dimensional) real normed spaces via sequential compactness of the
  finite-corner convex hull in a convex join, `Convex.IsCenteredSymmetricConvexBody` verification,
  the induced seminorm `blueprintSeminorm` ($\|\cdot\|_\alpha$), two-sided norm
  equivalence $\|\cdot\| \le \|\cdot\|_\alpha \le (1 - \rho)^{-1}\|\cdot\|$, and exact identity
  $\|x\|_\alpha = \|x\|$ outside the polar slices ($|e^*(x)| \le (1 - \rho)\|x\|$).
- **Tilted separating hyperplane functionals**: `blueprintHyperplanePos` ($\varphi^+$)
  and `Papers.arxiv_2402_04747.blueprintHyperplaneNeg` ($\varphi^-$), operator-norm bounds
  $\|\varphi^\pm\| \le 1 + t / 25$, and all six separation estimates on
  $x^\pm_\alpha + k - y^\pm_\alpha$ and $x^\pm_\alpha + k - z$.
- **Uniform modulus-of-continuity lower bound for Chebyshev projections**: for any strictly convex
  norm $\vertiii{\cdot}$ dominating $\|\cdot\|_\alpha$ with
  $\vertiii{\cdot} \le (1 - \rho)^{-2}\|\cdot\|$ and $\vertiii{y^\pm_\alpha} \le 1 + \eta$, and any
  compact convex $K \subseteq B_{(X, \vertiii{\cdot})}$ almost orthogonal to $e^*$ and $h^*$
  containing $[-\frac{\rho}{4}v_K, \frac{\rho}{4}v_K]$ with
  $\frac{\rho}{4}\vertiii{v - v_K} < \eta$, the Chebyshev nearest point map $R$ onto $K$ satisfies
  $\vertiii{R(x^+_\alpha) - R(x^-_\alpha)} \ge \rho / 16$ and
  $\omega_R((1 - \rho)^{-2} \cdot 2t) \ge \rho / 16$, verified jointly non-vacuous on the
  infinite-dimensional Hilbert sequence space $\ell^2(\mathbb{N}; \mathbb{R})$.

## Main declarations

- `Papers.arxiv_2402_04747.blueprintPointPos`, `Papers.arxiv_2402_04747.blueprintPointNeg`,
  `Papers.arxiv_2402_04747.blueprintCornerPos`, `Papers.arxiv_2402_04747.blueprintCornerNeg`,
  `norm_blueprintCornerPos_lt`, `norm_blueprintCornerNeg_lt`.
- `Papers.arxiv_2402_04747.blueprintSlice`, `Papers.arxiv_2402_04747.diff_blueprintSlice_eq`,
  `blueprintBody`, `isCenteredSymmetricConvexBody_blueprintBody`,
  `Papers.arxiv_2402_04747.blueprintSeminorm`.
- `norm_le_gauge_blueprintBody`, `gauge_blueprintBody_le_inv_mul_norm`,
  `norm_le_blueprintSeminorm`, `blueprintSeminorm_le_inv_mul_norm`,
  `isDefinite_blueprintSeminorm`, `isEquivalentToNorm_blueprintSeminorm`,
  `Papers.arxiv_2402_04747.gauge_blueprintBody_le_of_norm_le_of_abs_le`,
  `Papers.arxiv_2402_04747.gauge_blueprintBody_eq_norm_of_abs_le_mul_norm`,
  `Papers.arxiv_2402_04747.gauge_blueprintBody_cornerPos_le_one`,
  `Papers.arxiv_2402_04747.gauge_blueprintBody_cornerNeg_le_one`,
  `Papers.arxiv_2402_04747.exists_isLocallyUniformlyConvex_approx_blueprintSeminorm`.
- `blueprintHyperplanePos`, `blueprintHyperplaneNeg`,
  `norm_blueprintHyperplanePos_le`, `norm_blueprintHyperplaneNeg_le`,
  `Papers.arxiv_2402_04747.blueprintHyperplanePos_pointPos_sub_cornerPos_ge`,
  `Papers.arxiv_2402_04747.blueprintHyperplanePos_pointPos_sub_cornerNeg_ge`,
  `Papers.arxiv_2402_04747.blueprintHyperplanePos_pointPos_sub_ge`,
  `Papers.arxiv_2402_04747.blueprintHyperplaneNeg_pointNeg_sub_cornerNeg_ge`,
  `Papers.arxiv_2402_04747.blueprintHyperplaneNeg_pointNeg_sub_cornerPos_ge`,
  `Papers.arxiv_2402_04747.blueprintHyperplaneNeg_pointNeg_sub_ge`,
  `Papers.arxiv_2402_04747.estimate_image_blueprintHyperplane`.
- `Papers.arxiv_2402_04747.norm_chebyshevProj_pointPos_sub_pointNeg_ge`,
  `Papers.arxiv_2402_04747.estimate_eModulusOfContinuity_chebyshevProj`,
  `Papers.arxiv_2402_04747.estimate_modulusOfContinuity_chebyshevProj`,
  `Papers.arxiv_2402_04747.exists_blueprint_modulus_witness_lp_two`.

## Source correspondence

Source file: `Non_uniformly_continuous_NPM.tex`, Section 2
(`\label{blueprint}`, lines 318–467):
- `\label{eq:biorthogonality_alpha}` & `\label{defelem}` (`lines 331–342`):
  `Papers.arxiv_2402_04747.blueprintPointPos`, `Papers.arxiv_2402_04747.blueprintPointNeg`,
  `Papers.arxiv_2402_04747.blueprintCornerPos`, `Papers.arxiv_2402_04747.blueprintCornerNeg`,
  `norm_blueprintCornerPos_lt`, `norm_blueprintCornerNeg_lt`.
- Slice $S_\alpha$, body $B_\alpha$, and `\label{eq:Eq_Alpha_norms}` (`lines 344–352`):
  `Papers.arxiv_2402_04747.blueprintSlice`, `Papers.arxiv_2402_04747.diff_blueprintSlice_eq`,
  `blueprintBody`, `isCenteredSymmetricConvexBody_blueprintBody`,
  `blueprintSeminorm`, `norm_le_gauge_blueprintBody`,
  `Papers.arxiv_2402_04747.gauge_blueprintBody_le_inv_mul_norm`,
  `norm_le_blueprintSeminorm`, `blueprintSeminorm_le_inv_mul_norm`,
  `isDefinite_blueprintSeminorm`, `isEquivalentToNorm_blueprintSeminorm`,
  `Papers.arxiv_2402_04747.gauge_blueprintBody_le_of_norm_le_of_abs_le`,
  `Papers.arxiv_2402_04747.gauge_blueprintBody_eq_norm_of_abs_le_mul_norm`,
  `Papers.arxiv_2402_04747.gauge_blueprintBody_cornerPos_le_one`,
  `Papers.arxiv_2402_04747.gauge_blueprintBody_cornerNeg_le_one`.
- `\label{Lemma:Estimate_image_hyperplane}` (`lines 367–428, 458`):
  `blueprintHyperplanePos`, `blueprintHyperplaneNeg`,
  `norm_blueprintHyperplanePos_le`, `norm_blueprintHyperplaneNeg_le`,
  `Papers.arxiv_2402_04747.blueprintHyperplanePos_pointPos_sub_cornerPos_ge`,
  `Papers.arxiv_2402_04747.blueprintHyperplanePos_pointPos_sub_cornerNeg_ge`,
  `Papers.arxiv_2402_04747.blueprintHyperplanePos_pointPos_sub_ge`,
  `Papers.arxiv_2402_04747.blueprintHyperplaneNeg_pointNeg_sub_cornerNeg_ge`,
  `Papers.arxiv_2402_04747.blueprintHyperplaneNeg_pointNeg_sub_cornerPos_ge`,
  `Papers.arxiv_2402_04747.blueprintHyperplaneNeg_pointNeg_sub_ge`,
  `Papers.arxiv_2402_04747.estimate_image_blueprintHyperplane`.
- `\label{Th:Estimate_modulus_NPM}` (`lines 434–466`):
  `Papers.arxiv_2402_04747.norm_chebyshevProj_pointPos_sub_pointNeg_ge`,
  `Papers.arxiv_2402_04747.estimate_eModulusOfContinuity_chebyshevProj`,
  `Papers.arxiv_2402_04747.estimate_modulusOfContinuity_chebyshevProj`,
  `Papers.arxiv_2402_04747.exists_blueprint_modulus_witness_lp_two`.
-/

@[expose] public section

open Bornology Filter Metric NormedSpace Set
open scoped ENNReal Pointwise Topology

namespace Papers.arxiv_2402_04747

/-! ### Blueprint Points and Corner Vectors -/

section BlueprintVectors

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The positive blueprint point $x^+_\alpha = (1 - \rho / 2) e + t h$ in a real normed space
`X`. -/
noncomputable def blueprintPointPos (ρ t : ℝ) (e h : X) : X := (1 - ρ / 2) • e + t • h

/-- Defining formula for `NormedSpace.blueprintPointPos`. -/
theorem blueprintPointPos_def (ρ t : ℝ) (e h : X) :
    blueprintPointPos ρ t e h = (1 - ρ / 2) • e + t • h := rfl

/-- The negative blueprint point $x^-_\alpha = (1 - \rho / 2) e - t h$ in a real normed space
`X`. -/
noncomputable def blueprintPointNeg (ρ t : ℝ) (e h : X) : X := (1 - ρ / 2) • e - t • h

/-- Defining formula for `NormedSpace.blueprintPointNeg`. -/
theorem blueprintPointNeg_def (ρ t : ℝ) (e h : X) :
    blueprintPointNeg ρ t e h = (1 - ρ / 2) • e - t • h := rfl

/-- Reflection symmetry relating `blueprintPointNeg` to `blueprintPointPos` under $h \mapsto -h$. -/
theorem blueprintPointNeg_eq (ρ t : ℝ) (e h : X) :
    blueprintPointNeg ρ t e h = blueprintPointPos ρ t e (-h) := by
  rw [blueprintPointNeg_def, blueprintPointPos_def, smul_neg, sub_eq_add_neg]

/-- Difference identity $x^+_\alpha - x^-_\alpha = (2 t) h$. -/
theorem blueprintPointPos_sub_blueprintPointNeg (ρ t : ℝ) (e h : X) :
    blueprintPointPos ρ t e h - blueprintPointNeg ρ t e h = (2 * t) • h := by
  rw [blueprintPointPos_def, blueprintPointNeg_def]; module

/-- The positive blueprint corner vector $y^+_\alpha = x^+_\alpha + (\rho / 4) v$. -/
noncomputable def blueprintCornerPos (ρ t : ℝ) (v e h : X) : X :=
  blueprintPointPos ρ t e h + (ρ / 4) • v

/-- Defining formula for `NormedSpace.blueprintCornerPos`. -/
theorem blueprintCornerPos_def (ρ t : ℝ) (v e h : X) :
    blueprintCornerPos ρ t v e h = blueprintPointPos ρ t e h + (ρ / 4) • v := rfl

/-- The negative blueprint corner vector $y^-_\alpha = x^-_\alpha - (\rho / 4) v$. -/
noncomputable def blueprintCornerNeg (ρ t : ℝ) (v e h : X) : X :=
  blueprintPointNeg ρ t e h - (ρ / 4) • v

/-- Defining formula for `NormedSpace.blueprintCornerNeg`. -/
theorem blueprintCornerNeg_def (ρ t : ℝ) (v e h : X) :
    blueprintCornerNeg ρ t v e h = blueprintPointNeg ρ t e h - (ρ / 4) • v := rfl

/-- Reflection symmetry $y^-_\alpha(v, e, h) = y^+_\alpha(-v, e, -h)$. -/
theorem blueprintCornerNeg_eq (ρ t : ℝ) (v e h : X) :
    blueprintCornerNeg ρ t v e h = blueprintCornerPos ρ t (-v) e (-h) := by
  rw [blueprintCornerNeg_def, blueprintPointNeg_eq, blueprintCornerPos_def, smul_neg,
    sub_eq_add_neg]

/-- Reflection symmetry $y^+_\alpha(-v, e, -h) = y^-_\alpha(v, e, h)$. -/
theorem blueprintCornerPos_neg_eq (ρ t : ℝ) (v e h : X) :
    blueprintCornerPos ρ t (-v) e (-h) = blueprintCornerNeg ρ t v e h :=
  (blueprintCornerNeg_eq ρ t v e h).symm

/-- Reflection symmetry $y^-_\alpha(-v, e, -h) = y^+_\alpha(v, e, h)$. -/
theorem blueprintCornerNeg_neg_eq (ρ t : ℝ) (v e h : X) :
    blueprintCornerNeg ρ t (-v) e (-h) = blueprintCornerPos ρ t v e h := by
  rw [blueprintCornerNeg_eq, neg_neg, neg_neg]

/-- Strict ambient-norm bound $\|y^+_\alpha\| < 1 - \rho / 8$ for unit vectors $v, e, h$ and
parameters $\rho < 1 / 4$, $0 < t < \rho / 16$. -/
theorem norm_blueprintCornerPos_lt {ρ t : ℝ} {v e h : X}
    (hρ : ρ < 1 / 4) (ht0 : 0 < t) (ht : t < ρ / 16)
    (hv : ‖v‖ = 1) (he : ‖e‖ = 1) (hh : ‖h‖ = 1) :
    ‖blueprintCornerPos ρ t v e h‖ < 1 - ρ / 8 := by
  rw [blueprintCornerPos_def, blueprintPointPos_def]
  have h1 : ‖(1 - ρ / 2) • e + t • h + (ρ / 4) • v‖ ≤
      ‖(1 - ρ / 2) • e‖ + ‖t • h‖ + ‖(ρ / 4) • v‖ := by
    linarith [norm_add_le ((1 - ρ / 2) • e + t • h) ((ρ / 4) • v),
      norm_add_le ((1 - ρ / 2) • e) (t • h)]
  rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by linarith : 0 < 1 - ρ / 2), abs_of_pos ht0,
    abs_of_pos (by linarith : 0 < ρ / 4), he, hh, hv, mul_one, mul_one, mul_one] at h1
  linarith

/-- Strict ambient-norm bound $\|y^-_\alpha\| < 1 - \rho / 8$ for unit vectors $v, e, h$ and
parameters $\rho < 1 / 4$, $0 < t < \rho / 16$. -/
theorem norm_blueprintCornerNeg_lt {ρ t : ℝ} {v e h : X}
    (hρ : ρ < 1 / 4) (ht0 : 0 < t) (ht : t < ρ / 16)
    (hv : ‖v‖ = 1) (he : ‖e‖ = 1) (hh : ‖h‖ = 1) :
    ‖blueprintCornerNeg ρ t v e h‖ < 1 - ρ / 8 := by
  rw [blueprintCornerNeg_eq]
  exact norm_blueprintCornerPos_lt hρ ht0 ht (by rw [norm_neg, hv]) he (by rw [norm_neg, hh])

end BlueprintVectors

/-! ### Blueprint Slice, Convex Body, and Gauge Norm -/

section BlueprintBody

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The open slice $S_\alpha = \{x \in B_{(X, \|\cdot\|)} \mid e^*(x) > 1 - \rho\}$ of the closed
unit ball determined by $e^* \in X^*$ and $\rho \in \mathbb{R}$. -/
def blueprintSlice (ρ : ℝ) (eStar : StrongDual ℝ X) : Set X :=
  {x ∈ Metric.closedBall (0 : X) 1 | 1 - ρ < eStar x}

/-- Defining formula for `NormedSpace.blueprintSlice`. -/
theorem blueprintSlice_def (ρ : ℝ) (eStar : StrongDual ℝ X) :
    blueprintSlice ρ eStar = {x ∈ Metric.closedBall (0 : X) 1 | 1 - ρ < eStar x} := rfl

@[simp, grind =]
theorem mem_blueprintSlice_iff {ρ : ℝ} {eStar : StrongDual ℝ X} {x : X} :
    x ∈ blueprintSlice ρ eStar ↔ ‖x‖ ≤ 1 ∧ 1 - ρ < eStar x := by
  simp [blueprintSlice_def]

/-- Removing the slice $S_\alpha$ and its opposite $-S_\alpha$ from the closed unit ball yields the
closed symmetric slab $\{x \in B_{(X, \|\cdot\|)} \mid |e^*(x)| \le 1 - \rho\}$. -/
theorem diff_blueprintSlice_eq (ρ : ℝ) (eStar : StrongDual ℝ X) :
    Metric.closedBall (0 : X) 1 \ (blueprintSlice ρ eStar ∪ -blueprintSlice ρ eStar) =
      {x ∈ Metric.closedBall (0 : X) 1 | |eStar x| ≤ 1 - ρ} := by
  ext x
  simp only [Set.mem_sdiff, mem_closedBall_zero_iff, mem_union, Set.mem_neg,
    mem_blueprintSlice_iff, norm_neg, map_neg, Set.mem_ofPred_eq, not_or, not_and, not_lt, abs_le]
  constructor
  · rintro ⟨hx, hpos, hneg⟩
    exact ⟨hx, by linarith [hneg hx], hpos hx⟩
  · rintro ⟨hx, hlow, hhigh⟩
    exact ⟨hx, fun _ ↦ hhigh, fun _ ↦ by linarith⟩

/-- The blueprint unit ball
$B_\alpha = \mathrm{co}((B_{(X, \|\cdot\|)} \setminus (S_\alpha \cup -S_\alpha)) \cup
\{y^+_\alpha, y^-_\alpha, -y^+_\alpha, -y^-_\alpha\})$. -/
noncomputable def blueprintBody (ρ t : ℝ) (v e h : X) (eStar : StrongDual ℝ X) : Set X :=
  convexHull ℝ
    ((Metric.closedBall (0 : X) 1 \ (blueprintSlice ρ eStar ∪ -blueprintSlice ρ eStar)) ∪
      {blueprintCornerPos ρ t v e h, blueprintCornerNeg ρ t v e h,
        -blueprintCornerPos ρ t v e h, -blueprintCornerNeg ρ t v e h})

/-- Defining formula for `NormedSpace.blueprintBody`. -/
theorem blueprintBody_def (ρ t : ℝ) (v e h : X) (eStar : StrongDual ℝ X) :
    blueprintBody ρ t v e h eStar =
      convexHull ℝ
        ((Metric.closedBall (0 : X) 1 \ (blueprintSlice ρ eStar ∪ -blueprintSlice ρ eStar)) ∪
          {blueprintCornerPos ρ t v e h, blueprintCornerNeg ρ t v e h,
            -blueprintCornerPos ρ t v e h, -blueprintCornerNeg ρ t v e h}) := rfl

/-- Simultaneous negation $(v, h) \mapsto (-v, -h)$ leaves `blueprintBody` invariant. -/
theorem blueprintBody_neg_eq (ρ t : ℝ) (v e h : X) (eStar : StrongDual ℝ X) :
    blueprintBody ρ t (-v) e (-h) eStar = blueprintBody ρ t v e h eStar := by
  rw [blueprintBody_def, blueprintBody_def, blueprintCornerPos_neg_eq, blueprintCornerNeg_neg_eq]
  congr 2
  ext x
  simp only [mem_insert_iff, mem_singleton_iff]
  tauto

/-- The positive corner $y^+_\alpha$ belongs to `blueprintBody`. -/
theorem blueprintCornerPos_mem_blueprintBody (ρ t : ℝ) (v e h : X) (eStar : StrongDual ℝ X) :
    blueprintCornerPos ρ t v e h ∈ blueprintBody ρ t v e h eStar :=
  subset_convexHull ℝ _ (Or.inr (by simp))

/-- The negative corner $y^-_\alpha$ belongs to `blueprintBody`. -/
theorem blueprintCornerNeg_mem_blueprintBody (ρ t : ℝ) (v e h : X) (eStar : StrongDual ℝ X) :
    blueprintCornerNeg ρ t v e h ∈ blueprintBody ρ t v e h eStar :=
  subset_convexHull ℝ _ (Or.inr (by simp))

/-- Inclusion $B_\alpha \subseteq B_{(X, \|\cdot\|)}$ when $\rho < 1 / 4$, $0 < t < \rho / 16$,
and $v, e, h$ are unit vectors. -/
theorem blueprintBody_subset_closedBall {ρ t : ℝ} {v e h : X} (eStar : StrongDual ℝ X)
    (hρ : ρ < 1 / 4) (ht0 : 0 < t) (ht : t < ρ / 16)
    (hv : ‖v‖ = 1) (he : ‖e‖ = 1) (hh : ‖h‖ = 1) :
    blueprintBody ρ t v e h eStar ⊆ Metric.closedBall (0 : X) 1 := by
  rw [blueprintBody_def]
  refine convexHull_min (union_subset sdiff_subset ?_) (convex_closedBall 0 1)
  have hy_pos : ‖blueprintCornerPos ρ t v e h‖ ≤ 1 :=
    (norm_blueprintCornerPos_lt hρ ht0 ht hv he hh).le.trans (by linarith)
  have hy_neg : ‖blueprintCornerNeg ρ t v e h‖ ≤ 1 :=
    (norm_blueprintCornerNeg_lt hρ ht0 ht hv he hh).le.trans (by linarith)
  rintro x (rfl | rfl | rfl | rfl) <;> simp [hy_pos, hy_neg]

/-- Inclusion $(1 - \rho) B_{(X, \|\cdot\|)} \subseteq B_\alpha$ when $0 < \rho$ and
$\|e^*\| = 1$. -/
theorem closedBall_subset_blueprintBody {ρ : ℝ} (t : ℝ) (v e h : X) {eStar : StrongDual ℝ X}
    (hρ0 : 0 < ρ) (heS : ‖eStar‖ = 1) :
    Metric.closedBall (0 : X) (1 - ρ) ⊆ blueprintBody ρ t v e h eStar := by
  intro x hx
  rw [mem_closedBall_zero_iff] at hx
  refine subset_convexHull ℝ _ (Or.inl ?_)
  rw [diff_blueprintSlice_eq]
  refine ⟨mem_closedBall_zero_iff.mpr (by linarith), ?_⟩
  calc |eStar x| = ‖eStar x‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖eStar‖ * ‖x‖ := eStar.le_opNorm x
    _ = ‖x‖ := by rw [heS, one_mul]
    _ ≤ 1 - ρ := hx

private lemma isClosed_diff_blueprintSlice (ρ : ℝ) (eStar : StrongDual ℝ X) :
    IsClosed
      (Metric.closedBall (0 : X) 1 \ (blueprintSlice ρ eStar ∪ -blueprintSlice ρ eStar)) := by
  rw [diff_blueprintSlice_eq]
  exact isClosed_closedBall.inter (isClosed_le (continuous_abs.comp eStar.continuous)
    continuous_const)

private lemma convex_diff_blueprintSlice (ρ : ℝ) (eStar : StrongDual ℝ X) :
    Convex ℝ
      (Metric.closedBall (0 : X) 1 \ (blueprintSlice ρ eStar ∪ -blueprintSlice ρ eStar)) := by
  rw [diff_blueprintSlice_eq]
  have hpre : {x : X | |eStar x| ≤ 1 - ρ} = eStar.toLinearMap ⁻¹' Set.Icc (-(1 - ρ)) (1 - ρ) := by
    ext x
    simp [abs_le]
  change Convex ℝ (Metric.closedBall (0 : X) 1 ∩ {x : X | |eStar x| ≤ 1 - ρ})
  rw [hpre]
  exact (convex_closedBall 0 1).inter ((convex_Icc _ _).linear_preimage eStar.toLinearMap)

private lemma isClosed_convexJoin_of_bounded_of_isCompact {C K : Set X}
    (hC_closed : IsClosed C) (hC_bdd : ∀ z ∈ C, ‖z‖ ≤ 1) (h0C : (0 : X) ∈ C)
    (hK_comp : IsCompact K) :
    IsClosed (convexJoin ℝ C K) := by
  refine IsSeqClosed.isClosed fun u x hu hx ↦ ?_
  have hdecomp : ∀ n, ∃ θ ∈ Set.Icc (0 : ℝ) 1, ∃ z ∈ C, ∃ w ∈ K,
      u n = (1 - θ) • z + θ • w := by
    intro n
    obtain ⟨z, hz, w, hw, hseg⟩ := mem_convexJoin.mp (hu n)
    rw [segment_eq_image ℝ z w] at hseg
    rcases hseg with ⟨θ, hθ, hθ_eq⟩
    exact ⟨θ, hθ, z, hz, w, hw, hθ_eq.symm⟩
  choose θ hθ z hz w hw hu_eq using hdecomp
  obtain ⟨⟨θ₀, w₀⟩, ⟨hθ₀, hw₀⟩, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_Icc.prod hK_comp).isSeqCompact (x := fun n ↦ (θ n, w n)) fun n ↦ ⟨hθ n, hw n⟩
  rw [Prod.tendsto_iff] at hφ_lim
  rcases hφ_lim with ⟨hθ_lim, hw_lim⟩
  change Tendsto (fun k ↦ θ (φ k)) atTop (𝓝 θ₀) at hθ_lim
  change Tendsto (fun k ↦ w (φ k)) atTop (𝓝 w₀) at hw_lim
  have huφ_lim : Tendsto (u ∘ φ) atTop (𝓝 x) := hx.comp hφ_mono.tendsto_atTop
  rcases eq_or_lt_of_le hθ₀.2 with rfl | hθ₀_lt
  · have h1_sub : Tendsto (fun k ↦ 1 - θ (φ k)) atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hθ_lim
    have h1_abs : Tendsto (fun k ↦ |1 - θ (φ k)|) atTop (𝓝 0) := by
      simpa only [abs_zero] using h1_sub.abs
    have hz_zero : Tendsto (fun k ↦ (1 - θ (φ k)) • z (φ k)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k ↦ ?_) h1_abs
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (hC_bdd _ (hz (φ k)))
    have hwφ_lim : Tendsto (fun k ↦ (1 - θ (φ k)) • z (φ k) + θ (φ k) • w (φ k))
        atTop (𝓝 w₀) := by
      simpa using hz_zero.add (hθ_lim.smul hw_lim)
    have hx_eq : x = w₀ :=
      tendsto_nhds_unique huφ_lim (hwφ_lim.congr fun k ↦ (hu_eq (φ k)).symm)
    rw [hx_eq]
    exact mem_convexJoin.mpr ⟨0, h0C, w₀, hw₀, right_mem_segment ℝ 0 w₀⟩
  · have hpos : 0 < 1 - θ₀ := sub_pos.mpr hθ₀_lt
    have h1_sub : Tendsto (fun k ↦ 1 - θ (φ k)) atTop (𝓝 (1 - θ₀)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).sub hθ_lim
    have hev_ne : ∀ᶠ k in atTop, 1 - θ (φ k) ≠ 0 :=
      h1_sub.eventually (isOpen_ne.mem_nhds hpos.ne')
    set z₀ : X := (1 - θ₀)⁻¹ • (x - θ₀ • w₀)
    have hz_lim : Tendsto (fun k ↦ (1 - θ (φ k))⁻¹ • (u (φ k) - θ (φ k) • w (φ k)))
        atTop (𝓝 z₀) :=
      (h1_sub.inv₀ hpos.ne').smul (huφ_lim.sub (hθ_lim.smul hw_lim))
    have hzφ_lim : Tendsto (z ∘ φ) atTop (𝓝 z₀) := by
      refine hz_lim.congr' (hev_ne.mono fun k hk ↦ ?_)
      simp only [Function.comp_apply, hu_eq (φ k), add_sub_cancel_right, inv_smul_smul₀ hk]
    have hz₀_mem : z₀ ∈ C :=
      hC_closed.mem_of_tendsto hzφ_lim (Eventually.of_forall fun k ↦ hz (φ k))
    refine mem_convexJoin.mpr ⟨z₀, hz₀_mem, w₀, hw₀, ?_⟩
    rw [segment_eq_image ℝ z₀ w₀]
    refine ⟨θ₀, hθ₀, ?_⟩
    dsimp only [z₀]
    rw [smul_inv_smul₀ hpos.ne', sub_add_cancel]

/-- For $0 < \rho < 1 / 4$, $0 < t < \rho / 16$, unit vectors $v, e, h \in X$, and unit functional
$e^* \in X^*$, the blueprint unit ball `blueprintBody ρ t v e h eStar` is a centered symmetric
convex body in `X`. -/
theorem isCenteredSymmetricConvexBody_blueprintBody {ρ t : ℝ} {v e h : X}
    {eStar : StrongDual ℝ X}
    (hρ0 : 0 < ρ) (hρ : ρ < 1 / 4) (ht0 : 0 < t) (ht : t < ρ / 16)
    (hv : ‖v‖ = 1) (he : ‖e‖ = 1) (hh : ‖h‖ = 1) (heS : ‖eStar‖ = 1) :
    Convex.IsCenteredSymmetricConvexBody (blueprintBody ρ t v e h eStar) := by
  set C₀ : Set X := Metric.closedBall (0 : X) 1 \ (blueprintSlice ρ eStar ∪ -blueprintSlice ρ eStar)
  set F : Set X := {blueprintCornerPos ρ t v e h, blueprintCornerNeg ρ t v e h,
    -blueprintCornerPos ρ t v e h, -blueprintCornerNeg ρ t v e h}
  have h0_C₀ : (0 : X) ∈ C₀ := by
    change 0 ∈ Metric.closedBall (0 : X) 1 \ (blueprintSlice ρ eStar ∪ -blueprintSlice ρ eStar)
    rw [diff_blueprintSlice_eq]
    refine ⟨by simp, by simp; linarith⟩
  have hF_ne : F.Nonempty := ⟨blueprintCornerPos ρ t v e h, by simp [F]⟩
  have hF_fin : F.Finite := by
    dsimp only [F]
    exact (((Set.finite_singleton _).insert _).insert _).insert _
  have hbody_join : blueprintBody ρ t v e h eStar = convexJoin ℝ C₀ (convexHull ℝ F) := by
    rw [blueprintBody_def, convexHull_union ⟨0, h0_C₀⟩ hF_ne,
      (convex_diff_blueprintSlice ρ eStar).convexHull_eq]
  have hsub_ball := blueprintBody_subset_closedBall eStar hρ ht0 ht hv he hh
  have hball_sub := closedBall_subset_blueprintBody t v e h hρ0 heS
  refine ⟨convex_convexHull ℝ _, ?_, isBounded_closedBall.subset hsub_ball, ?_, ?_⟩
  · rw [hbody_join]
    exact isClosed_convexJoin_of_bounded_of_isCompact (isClosed_diff_blueprintSlice ρ eStar)
      (fun z hz ↦ mem_closedBall_zero_iff.mp hz.1) h0_C₀ (hF_fin.isCompact_convexHull ℝ)
  · refine interior_mono (ball_subset_closedBall.trans hball_sub) ?_
    rw [isOpen_ball.interior_eq]
    exact mem_ball_self (by linarith)
  · intro x hx
    rw [blueprintBody_def] at hx ⊢
    have hneg_img : (-LinearMap.id : X →ₗ[ℝ] X) '' convexHull ℝ (C₀ ∪ F) =
        convexHull ℝ ((-LinearMap.id : X →ₗ[ℝ] X) '' (C₀ ∪ F)) :=
      LinearMap.image_convexHull (-LinearMap.id) (C₀ ∪ F)
    have hmem_img : -x ∈ (-LinearMap.id : X →ₗ[ℝ] X) '' convexHull ℝ (C₀ ∪ F) :=
      ⟨x, hx, by simp⟩
    rw [hneg_img] at hmem_img
    refine convexHull_mono ?_ hmem_img
    rintro _ ⟨y, hy | hy, rfl⟩
    · left
      dsimp only [C₀] at hy
      change -y ∈ Metric.closedBall (0 : X) 1 \ (blueprintSlice ρ eStar ∪ -blueprintSlice ρ eStar)
      rw [diff_blueprintSlice_eq] at hy ⊢
      exact ⟨by simpa using hy.1, by simpa using hy.2⟩
    · right
      dsimp only [F] at hy ⊢
      rcases hy with rfl | rfl | rfl | rfl <;> simp

/-- The blueprint norm $\|\cdot\|_\alpha$ packaged as a `Seminorm ℝ X` whose underlying function is
`gauge (blueprintBody ρ t v e h eStar)`. -/
noncomputable def blueprintSeminorm {ρ t : ℝ} {v e h : X} {eStar : StrongDual ℝ X}
    (hρ0 : 0 < ρ) (hρ : ρ < 1 / 4) (ht0 : 0 < t) (ht : t < ρ / 16)
    (hv : ‖v‖ = 1) (he : ‖e‖ = 1) (hh : ‖h‖ = 1) (heS : ‖eStar‖ = 1) :
    Seminorm ℝ X :=
  let hB := isCenteredSymmetricConvexBody_blueprintBody hρ0 hρ ht0 ht hv he hh heS
  gaugeSeminorm hB.balanced hB.convex hB.absorbent

/-- Defining formula for `NormedSpace.blueprintSeminorm`. -/
theorem blueprintSeminorm_def {ρ t : ℝ} {v e h : X} {eStar : StrongDual ℝ X}
    (hρ0 : 0 < ρ) (hρ : ρ < 1 / 4) (ht0 : 0 < t) (ht : t < ρ / 16)
    (hv : ‖v‖ = 1) (he : ‖e‖ = 1) (hh : ‖h‖ = 1) (heS : ‖eStar‖ = 1) :
    blueprintSeminorm hρ0 hρ ht0 ht hv he hh heS =
      gaugeSeminorm
        (isCenteredSymmetricConvexBody_blueprintBody hρ0 hρ ht0 ht hv he hh heS).balanced
        (isCenteredSymmetricConvexBody_blueprintBody hρ0 hρ ht0 ht hv he hh heS).convex
        (isCenteredSymmetricConvexBody_blueprintBody hρ0 hρ ht0 ht hv he hh heS).absorbent := rfl

@[simp, grind =]
theorem blueprintSeminorm_apply {ρ t : ℝ} {v e h : X} {eStar : StrongDual ℝ X}
    (hρ0 : 0 < ρ) (hρ : ρ < 1 / 4) (ht0 : 0 < t) (ht : t < ρ / 16)
    (hv : ‖v‖ = 1) (he : ‖e‖ = 1) (hh : ‖h‖ = 1) (heS : ‖eStar‖ = 1) (x : X) :
    blueprintSeminorm hρ0 hρ ht0 ht hv he hh heS x =
      gauge (blueprintBody ρ t v e h eStar) x := rfl

/-- Ambient norm lower bound $\|x\| \le \mathrm{gauge}_{B_\alpha}(x)$. -/
theorem norm_le_gauge_blueprintBody {ρ t : ℝ} {v e h : X} {eStar : StrongDual ℝ X}
    (hρ0 : 0 < ρ) (hρ : ρ < 1 / 4) (ht0 : 0 < t) (ht : t < ρ / 16)
    (hv : ‖v‖ = 1) (he : ‖e‖ = 1) (hh : ‖h‖ = 1) (heS : ‖eStar‖ = 1) (x : X) :
    ‖x‖ ≤ gauge (blueprintBody ρ t v e h eStar) x := by
  have hB := isCenteredSymmetricConvexBody_blueprintBody hρ0 hρ ht0 ht hv he hh heS
  have hle := le_gauge_of_subset_closedBall hB.absorbent zero_le_one
    (blueprintBody_subset_closedBall eStar hρ ht0 ht hv he hh) (x := x)
  simpa using hle

/-- Upper bound $\mathrm{gauge}_{B_\alpha}(x) \le (1 - \rho)^{-1} \|x\|$. -/
theorem gauge_blueprintBody_le_inv_mul_norm {ρ : ℝ} (t : ℝ) (v e h : X) {eStar : StrongDual ℝ X}
    (hρ0 : 0 < ρ) (hρ : ρ < 1 / 4) (heS : ‖eStar‖ = 1) (x : X) :
    gauge (blueprintBody ρ t v e h eStar) x ≤ (1 - ρ)⁻¹ * ‖x‖ := by
  have h1ρ : 0 < 1 - ρ := by linarith
  have hmul : (1 - ρ) * gauge (blueprintBody ρ t v e h eStar) x ≤ ‖x‖ :=
    mul_gauge_le_norm (ball_subset_closedBall.trans
      (closedBall_subset_blueprintBody t v e h hρ0 heS))
  calc gauge (blueprintBody ρ t v e h eStar) x
      = (1 - ρ)⁻¹ * ((1 - ρ) * gauge (blueprintBody ρ t v e h eStar) x) := by
          rw [← mul_assoc, inv_mul_cancel₀ h1ρ.ne', one_mul]
    _ ≤ (1 - ρ)⁻¹ * ‖x‖ := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr h1ρ.le)

/-- Ambient norm lower bound $\|x\| \le \|x\|_\alpha$ for `blueprintSeminorm`. -/
theorem norm_le_blueprintSeminorm {ρ t : ℝ} {v e h : X} {eStar : StrongDual ℝ X}
    (hρ0 : 0 < ρ) (hρ : ρ < 1 / 4) (ht0 : 0 < t) (ht : t < ρ / 16)
    (hv : ‖v‖ = 1) (he : ‖e‖ = 1) (hh : ‖h‖ = 1) (heS : ‖eStar‖ = 1) (x : X) :
    ‖x‖ ≤ blueprintSeminorm hρ0 hρ ht0 ht hv he hh heS x :=
  norm_le_gauge_blueprintBody hρ0 hρ ht0 ht hv he hh heS x

/-- Upper bound $\|x\|_\alpha \le (1 - \rho)^{-1} \|x\|$ for `blueprintSeminorm`. -/
theorem blueprintSeminorm_le_inv_mul_norm {ρ t : ℝ} {v e h : X} {eStar : StrongDual ℝ X}
    (hρ0 : 0 < ρ) (hρ : ρ < 1 / 4) (ht0 : 0 < t) (ht : t < ρ / 16)
    (hv : ‖v‖ = 1) (he : ‖e‖ = 1) (hh : ‖h‖ = 1) (heS : ‖eStar‖ = 1) (x : X) :
    blueprintSeminorm hρ0 hρ ht0 ht hv he hh heS x ≤ (1 - ρ)⁻¹ * ‖x‖ :=
  gauge_blueprintBody_le_inv_mul_norm t v e h hρ0 hρ heS x

/-- `blueprintSeminorm` is definite on `X`. -/
theorem isDefinite_blueprintSeminorm {ρ t : ℝ} {v e h : X} {eStar : StrongDual ℝ X}
    (hρ0 : 0 < ρ) (hρ : ρ < 1 / 4) (ht0 : 0 < t) (ht : t < ρ / 16)
    (hv : ‖v‖ = 1) (he : ‖e‖ = 1) (hh : ‖h‖ = 1) (heS : ‖eStar‖ = 1) :
    (blueprintSeminorm hρ0 hρ ht0 ht hv he hh heS).IsDefinite :=
  Seminorm.IsDefinite.of_norm_le (norm_le_blueprintSeminorm hρ0 hρ ht0 ht hv he hh heS)

/-- `blueprintSeminorm` is equivalent to the ambient norm on `X`. -/
theorem isEquivalentToNorm_blueprintSeminorm {ρ t : ℝ} {v e h : X} {eStar : StrongDual ℝ X}
    (hρ0 : 0 < ρ) (hρ : ρ < 1 / 4) (ht0 : 0 < t) (ht : t < ρ / 16)
    (hv : ‖v‖ = 1) (he : ‖e‖ = 1) (hh : ‖h‖ = 1) (heS : ‖eStar‖ = 1) :
    (blueprintSeminorm hρ0 hρ ht0 ht hv he hh heS).IsEquivalentToNorm :=
  ⟨1, (1 - ρ)⁻¹, one_pos, inv_pos.mpr (by linarith), fun x ↦
    ⟨by simpa using norm_le_blueprintSeminorm hρ0 hρ ht0 ht hv he hh heS x,
      blueprintSeminorm_le_inv_mul_norm hρ0 hρ ht0 ht hv he hh heS x⟩⟩

/-- Scaled slab bound: if $0 \le r$, $\|x\| \le r$, and $|e^*(x)| \le (1 - \rho) r$, then
$\mathrm{gauge}_{B_\alpha}(x) \le r$. -/
theorem gauge_blueprintBody_le_of_norm_le_of_abs_le {ρ t r : ℝ} {v e h x : X}
    {eStar : StrongDual ℝ X} (hr : 0 ≤ r) (hxr : ‖x‖ ≤ r) (hex : |eStar x| ≤ (1 - ρ) * r) :
    gauge (blueprintBody ρ t v e h eStar) x ≤ r := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [norm_le_zero_iff.mp hxr, gauge_zero]
  · refine gauge_le_of_mem hr_pos.le ⟨r⁻¹ • x, ?_, smul_inv_smul₀ hr_pos.ne' x⟩
    refine subset_convexHull ℝ _ (Or.inl ?_)
    rw [diff_blueprintSlice_eq]
    refine ⟨mem_closedBall_zero_iff.mpr ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos)]
      exact (inv_mul_le_iff₀ hr_pos).mpr (by simpa using hxr)
    · rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hr_pos)]
      exact (inv_mul_le_iff₀ hr_pos).mpr (by linarith)

/-- Exact norm coincidence outside the polar cones: whenever $|e^*(x)| \le (1 - \rho)\|x\|$, the
blueprint gauge norm of $x$ equals its ambient norm $\|x\|$. -/
theorem gauge_blueprintBody_eq_norm_of_abs_le_mul_norm {ρ t : ℝ} {v e h x : X}
    {eStar : StrongDual ℝ X}
    (hρ0 : 0 < ρ) (hρ : ρ < 1 / 4) (ht0 : 0 < t) (ht : t < ρ / 16)
    (hv : ‖v‖ = 1) (he : ‖e‖ = 1) (hh : ‖h‖ = 1) (heS : ‖eStar‖ = 1)
    (hex : |eStar x| ≤ (1 - ρ) * ‖x‖) :
    gauge (blueprintBody ρ t v e h eStar) x = ‖x‖ :=
  le_antisymm (gauge_blueprintBody_le_of_norm_le_of_abs_le (norm_nonneg x) le_rfl hex)
    (norm_le_gauge_blueprintBody hρ0 hρ ht0 ht hv he hh heS x)

/-- The positive corner $y^+_\alpha$ has blueprint gauge at most $1$. -/
theorem gauge_blueprintBody_cornerPos_le_one (ρ t : ℝ) (v e h : X) (eStar : StrongDual ℝ X) :
    gauge (blueprintBody ρ t v e h eStar) (blueprintCornerPos ρ t v e h) ≤ 1 :=
  gauge_le_one_of_mem (blueprintCornerPos_mem_blueprintBody ρ t v e h eStar)

/-- The negative corner $y^-_\alpha$ has blueprint gauge at most $1$. -/
theorem gauge_blueprintBody_cornerNeg_le_one (ρ t : ℝ) (v e h : X) (eStar : StrongDual ℝ X) :
    gauge (blueprintBody ρ t v e h eStar) (blueprintCornerNeg ρ t v e h) ≤ 1 :=
  gauge_le_one_of_mem (blueprintCornerNeg_mem_blueprintBody ρ t v e h eStar)

/-- Locally uniformly convex $(1 + \eta)$-approximation of `blueprintSeminorm`: when the ambient
space `X` is locally uniformly convex and $0 < \eta$, there exists a norm-equivalent seminorm `N`
on `X` such that $\|x\|_\alpha \le N(x) \le (1 + \eta)\|x\|_\alpha$ for all $x \in X$ and
`N.NormedSpace` is locally uniformly convex. -/
theorem exists_isLocallyUniformlyConvex_approx_blueprintSeminorm [IsLocallyUniformlyConvex X]
    {ρ t η : ℝ} {v e h : X} {eStar : StrongDual ℝ X}
    (hρ0 : 0 < ρ) (hρ : ρ < 1 / 4) (ht0 : 0 < t) (ht : t < ρ / 16)
    (hv : ‖v‖ = 1) (he : ‖e‖ = 1) (hh : ‖h‖ = 1) (heS : ‖eStar‖ = 1) (hη : 0 < η) :
    ∃ (N : Seminorm ℝ X) (hN : N.IsDefinite),
      N.IsEquivalentToNorm ∧
      IsLocallyUniformlyConvex (N.NormedSpace hN) ∧
      ∀ x : X, gauge (blueprintBody ρ t v e h eStar) x ≤ N x ∧
        N x ≤ (1 + η) * gauge (blueprintBody ρ t v e h eStar) x := by
  let N₀ := blueprintSeminorm hρ0 hρ ht0 ht hv he hh heS
  have hpert := Seminorm.isLocallyUniformlyConvex_l2Perturb_normSeminorm (N₁ := N₀)
    (inv_pos.mpr (by linarith : 0 < 1 - ρ))
    (fun x ↦ ⟨norm_le_blueprintSeminorm hρ0 hρ ht0 ht hv he hh heS x,
      blueprintSeminorm_le_inv_mul_norm hρ0 hρ ht0 ht hv he hh heS x⟩) hη
  refine ⟨N₀.l2Perturb (normSeminorm ℝ X) η hη.le, hpert.2.1.isDefinite, hpert.2.1,
    hpert.2.2, fun x ↦ hpert.1 x⟩

end BlueprintBody

/-! ### Tilted Separating Hyperplane Functionals and Separation Estimates -/

section SeparatingHyperplanes

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The positive tilted separating functional
$\varphi^+ = (1 - \rho / 100) e^* + (\rho / 100) (h^* - \frac{4 t}{\rho} v^*) \in X^*$. -/
noncomputable def blueprintHyperplanePos (ρ t : ℝ) (vStar eStar hStar : StrongDual ℝ X) :
    StrongDual ℝ X :=
  (1 - ρ / 100) • eStar + (ρ / 100) • (hStar - (4 * t / ρ) • vStar)

/-- Defining formula for `NormedSpace.blueprintHyperplanePos`. -/
theorem blueprintHyperplanePos_def (ρ t : ℝ) (vStar eStar hStar : StrongDual ℝ X) :
    blueprintHyperplanePos ρ t vStar eStar hStar =
      (1 - ρ / 100) • eStar + (ρ / 100) • (hStar - (4 * t / ρ) • vStar) := rfl

@[simp, grind =]
theorem blueprintHyperplanePos_apply (ρ t : ℝ) (vStar eStar hStar : StrongDual ℝ X) (x : X) :
    blueprintHyperplanePos ρ t vStar eStar hStar x =
      (1 - ρ / 100) * eStar x + (ρ / 100) * (hStar x - (4 * t / ρ) * vStar x) := by
  simp [blueprintHyperplanePos_def]

/-- The negative tilted separating functional
$\varphi^- = (1 - \rho / 100) e^* + (\rho / 100) (-h^* + \frac{4 t}{\rho} v^*) \in X^*$. -/
noncomputable def blueprintHyperplaneNeg (ρ t : ℝ) (vStar eStar hStar : StrongDual ℝ X) :
    StrongDual ℝ X :=
  (1 - ρ / 100) • eStar + (ρ / 100) • (-hStar + (4 * t / ρ) • vStar)

/-- Defining formula for `NormedSpace.blueprintHyperplaneNeg`. -/
theorem blueprintHyperplaneNeg_def (ρ t : ℝ) (vStar eStar hStar : StrongDual ℝ X) :
    blueprintHyperplaneNeg ρ t vStar eStar hStar =
      (1 - ρ / 100) • eStar + (ρ / 100) • (-hStar + (4 * t / ρ) • vStar) := rfl

@[simp, grind =]
theorem blueprintHyperplaneNeg_apply (ρ t : ℝ) (vStar eStar hStar : StrongDual ℝ X) (x : X) :
    blueprintHyperplaneNeg ρ t vStar eStar hStar x =
      (1 - ρ / 100) * eStar x + (ρ / 100) * (-hStar x + (4 * t / ρ) * vStar x) := by
  simp only [blueprintHyperplaneNeg_def, add_apply, smul_apply, neg_apply, smul_eq_mul]

/-- Reflection identity $\varphi^-(v^*, e^*, h^*) = \varphi^+(-v^*, e^*, -h^*)$. -/
theorem blueprintHyperplaneNeg_eq (ρ t : ℝ) (vStar eStar hStar : StrongDual ℝ X) :
    blueprintHyperplaneNeg ρ t vStar eStar hStar =
      blueprintHyperplanePos ρ t (-vStar) eStar (-hStar) := by
  ext x
  simp only [blueprintHyperplaneNeg_apply, blueprintHyperplanePos_apply, neg_apply]
  ring

/-- Operator norm bound $\|\varphi^+\| \le 1 + t / 25$ for unit functionals $v^*, e^*, h^*$ and
$0 < \rho < 1 / 4$, $0 < t$. -/
theorem norm_blueprintHyperplanePos_le {ρ t : ℝ} {vStar eStar hStar : StrongDual ℝ X}
    (hρ0 : 0 < ρ) (hρ : ρ < 1 / 4) (ht0 : 0 < t)
    (hvS : ‖vStar‖ = 1) (heS : ‖eStar‖ = 1) (hhS : ‖hStar‖ = 1) :
    ‖blueprintHyperplanePos ρ t vStar eStar hStar‖ ≤ 1 + t / 25 := by
  rw [blueprintHyperplanePos_def]
  have h1 : ‖(1 - ρ / 100) • eStar + (ρ / 100) • (hStar - (4 * t / ρ) • vStar)‖ ≤
      ‖(1 - ρ / 100) • eStar‖ + ‖(ρ / 100) • (hStar - (4 * t / ρ) • vStar)‖ :=
    norm_add_le _ _
  have h2 : ‖hStar - (4 * t / ρ) • vStar‖ ≤ ‖hStar‖ + ‖(4 * t / ρ) • vStar‖ :=
    norm_sub_le _ _
  have hpos_div : 0 < 4 * t / ρ := div_pos (by linarith) hρ0
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by linarith : 0 < 1 - ρ / 100), abs_of_pos (by linarith : 0 < ρ / 100),
    heS, mul_one] at h1
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos_div, hhS, hvS, mul_one] at h2
  have hmul : (ρ / 100) * (4 * t / ρ) = t / 25 := by
    field_simp [hρ0.ne']
    ring
  nlinarith

/-- Operator norm bound $\|\varphi^-\| \le 1 + t / 25$ for unit functionals $v^*, e^*, h^*$ and
$0 < \rho < 1 / 4$, $0 < t$. -/
theorem norm_blueprintHyperplaneNeg_le {ρ t : ℝ} {vStar eStar hStar : StrongDual ℝ X}
    (hρ0 : 0 < ρ) (hρ : ρ < 1 / 4) (ht0 : 0 < t)
    (hvS : ‖vStar‖ = 1) (heS : ‖eStar‖ = 1) (hhS : ‖hStar‖ = 1) :
    ‖blueprintHyperplaneNeg ρ t vStar eStar hStar‖ ≤ 1 + t / 25 := by
  rw [blueprintHyperplaneNeg_eq]
  exact norm_blueprintHyperplanePos_le hρ0 hρ ht0 (by rw [norm_neg, hvS]) heS
    (by rw [norm_neg, hhS])

private lemma neg_abs_le_mul_of_mem_Icc {c a : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    -|a| ≤ c * a := by
  have h1 : -|a| ≤ a := neg_abs_le a
  nlinarith [abs_nonneg a]

/-- Separation lower bound for $\varphi^+(x^+_\alpha + k - y^+_\alpha)$:
$\varphi^+(x^+_\alpha + k - y^+_\alpha) \ge \frac{t \rho}{25}(\frac{1}{16} - \frac{1}{\rho} v^*(k))
- |e^*(k - \frac{\rho}{4} v)| - |h^*(k - \frac{\rho}{4} v)|$. -/
theorem blueprintHyperplanePos_pointPos_sub_cornerPos_ge {ρ t : ℝ} {v e h k : X}
    {vStar eStar hStar : StrongDual ℝ X}
    (hρ0 : 0 < ρ) (hρ : ρ < 1 / 4) (ht0 : 0 < t) (hvv : vStar v = 1) :
    (t * ρ / 25) * (1 / 16 - (1 / ρ) * vStar k) -
        |eStar (k - (ρ / 4) • v)| - |hStar (k - (ρ / 4) • v)| ≤
      blueprintHyperplanePos ρ t vStar eStar hStar
        (blueprintPointPos ρ t e h + k - blueprintCornerPos ρ t v e h) := by
  have hvec : blueprintPointPos ρ t e h + k - blueprintCornerPos ρ t v e h = k - (ρ / 4) • v := by
    rw [blueprintCornerPos_def]
    abel
  rw [hvec, blueprintHyperplanePos_apply]
  have he_low : -|eStar (k - (ρ / 4) • v)| ≤ (1 - ρ / 100) * eStar (k - (ρ / 4) • v) :=
    neg_abs_le_mul_of_mem_Icc (by linarith) (by linarith)
  have hh_low : -|hStar (k - (ρ / 4) • v)| ≤ (ρ / 100) * hStar (k - (ρ / 4) • v) :=
    neg_abs_le_mul_of_mem_Icc (by linarith) (by linarith)
  have hv_eval : (ρ / 100) * ((4 * t / ρ) * vStar (k - (ρ / 4) • v)) =
      (t / 25) * vStar k - t * ρ / 100 := by
    rw [map_sub, map_smul, smul_eq_mul, hvv, mul_one]
    field_simp [hρ0.ne']
    ring
  have hmain : (t * ρ / 25) * (1 / 16 - (1 / ρ) * vStar k) ≤
      t * ρ / 100 - (t / 25) * vStar k := by
    have hcoeff : (t * ρ / 25) * ((1 / ρ) * vStar k) = (t / 25) * vStar k := by
      field_simp [hρ0.ne']
    linarith [mul_pos ht0 hρ0]
  linarith

/-- Separation lower bound for $\varphi^+(x^+_\alpha + k - y^-_\alpha)$:
$\varphi^+(x^+_\alpha + k - y^-_\alpha) \ge \frac{t \rho}{25}(\frac{1}{16} - \frac{1}{\rho} v^*(k))
- |e^*(k + \frac{\rho}{4} v)| - |h^*(k + \frac{\rho}{4} v)|$. -/
theorem blueprintHyperplanePos_pointPos_sub_cornerNeg_ge {ρ t : ℝ} {v e h k : X}
    {vStar eStar hStar : StrongDual ℝ X}
    (hρ0 : 0 < ρ) (hρ : ρ < 1 / 4) (ht0 : 0 < t) (ht : t < ρ / 16)
    (hh : ‖h‖ = 1) (hvS : ‖vStar‖ = 1)
    (hvv : vStar v = 1) (hhh : hStar h = 1) (heh : |eStar h| < ρ / 800) :
    (t * ρ / 25) * (1 / 16 - (1 / ρ) * vStar k) -
        |eStar (k + (ρ / 4) • v)| - |hStar (k + (ρ / 4) • v)| ≤
      blueprintHyperplanePos ρ t vStar eStar hStar
        (blueprintPointPos ρ t e h + k - blueprintCornerNeg ρ t v e h) := by
  have hvec : blueprintPointPos ρ t e h + k - blueprintCornerNeg ρ t v e h =
      (k + (ρ / 4) • v) + (2 * t) • h := by
    rw [blueprintCornerNeg_def, blueprintPointPos_def, blueprintPointNeg_def]
    module
  rw [hvec, blueprintHyperplanePos_apply]
  have he_eval : eStar ((k + (ρ / 4) • v) + (2 * t) • h) =
      eStar (k + (ρ / 4) • v) + 2 * t * eStar h := by
    rw [map_add, map_smul, smul_eq_mul]
  have hh_eval : hStar ((k + (ρ / 4) • v) + (2 * t) • h) =
      hStar (k + (ρ / 4) • v) + 2 * t := by
    rw [map_add, map_smul, smul_eq_mul, hhh, mul_one]
  have hv_eval : vStar ((k + (ρ / 4) • v) + (2 * t) • h) =
      (vStar k + ρ / 4) + 2 * t * vStar h := by
    rw [map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hvv, mul_one]
  rw [he_eval, hh_eval, hv_eval]
  have he_low : -|eStar (k + (ρ / 4) • v)| ≤ (1 - ρ / 100) * eStar (k + (ρ / 4) • v) :=
    neg_abs_le_mul_of_mem_Icc (by linarith) (by linarith)
  have hh_low : -|hStar (k + (ρ / 4) • v)| ≤ (ρ / 100) * hStar (k + (ρ / 4) • v) :=
    neg_abs_le_mul_of_mem_Icc (by linarith) (by linarith)
  have hvh_le : |vStar h| ≤ 1 := by
    calc |vStar h| = ‖vStar h‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖vStar‖ * ‖h‖ := vStar.le_opNorm h
      _ = 1 := by rw [hvS, hh, mul_one]
  have hvh_bound : (ρ / 100) * ((4 * t / ρ) * (2 * t * vStar h)) ≤ t * ρ / 200 := by
    have hsimp : (ρ / 100) * ((4 * t / ρ) * (2 * t * vStar h)) = (2 * t / 25) * (t * vStar h) := by
      field_simp [hρ0.ne']
      ring
    rw [hsimp]
    have htv : t * vStar h ≤ ρ / 16 := by
      have h1 : vStar h ≤ 1 := (le_abs_self _).trans hvh_le
      nlinarith
    nlinarith
  have heh_low : -t * ρ / 400 ≤ (1 - ρ / 100) * (2 * t * eStar h) := by
    have h1 : -(ρ / 800) < eStar h := (abs_lt.mp heh).1
    have h2 : -t * ρ / 400 ≤ 2 * t * eStar h := by nlinarith
    have h3 : (1 - ρ / 100) * (-t * ρ / 400) ≤ (1 - ρ / 100) * (2 * t * eStar h) :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    have htr : 0 < t * ρ := mul_pos ht0 hρ0
    nlinarith
  have hv_alg : (ρ / 100) * (2 * t - (4 * t / ρ) * (vStar k + ρ / 4)) =
      t * ρ / 100 - (t / 25) * vStar k := by
    field_simp [hρ0.ne']
    ring
  have htarget : (t * ρ / 25) * (1 / 16 - (1 / ρ) * vStar k) =
      t * ρ / 400 - (t / 25) * vStar k := by
    field_simp [hρ0.ne']
    ring
  linarith

/-- Separation lower bound for $\varphi^+(x^+_\alpha + k - z)$ when $k, z \in B_{(X, \|\cdot\|)}$
and $e^*(z) \le 1 - \rho$:
$\varphi^+(x^+_\alpha + k - z) \ge \rho / 8 - |e^*(k)|$. -/
theorem blueprintHyperplanePos_pointPos_sub_ge {ρ t : ℝ} {e h k z : X}
    {vStar eStar hStar : StrongDual ℝ X}
    (hρ0 : 0 < ρ) (hρ : ρ < 1 / 4) (ht0 : 0 < t) (ht : t < ρ / 16)
    (he : ‖e‖ = 1) (hh : ‖h‖ = 1) (hvS : ‖vStar‖ = 1) (hhS : ‖hStar‖ = 1)
    (hee : eStar e = 1) (hhh : hStar h = 1) (heh : |eStar h| < ρ / 800)
    (hk : k ∈ Metric.closedBall (0 : X) 1) (hz : z ∈ Metric.closedBall (0 : X) 1)
    (heSz : eStar z ≤ 1 - ρ) :
    ρ / 8 - |eStar k| ≤
      blueprintHyperplanePos ρ t vStar eStar hStar (blueprintPointPos ρ t e h + k - z) := by
  rw [mem_closedBall_zero_iff] at hk hz
  rw [blueprintHyperplanePos_apply, blueprintPointPos_def]
  have he_eval : eStar ((1 - ρ / 2) • e + t • h + k - z) =
      (1 - ρ / 2 - eStar z) + t * eStar h + eStar k := by
    simp only [map_sub, map_add, map_smul, smul_eq_mul, hee, mul_one]
    ring
  have hh_eval : hStar ((1 - ρ / 2) • e + t • h + k - z) =
      t + hStar ((1 - ρ / 2) • e + k - z) := by
    simp only [map_sub, map_add, map_smul, smul_eq_mul, hhh, mul_one]
    ring
  have hnorm_ekz : ‖(1 - ρ / 2) • e + k - z‖ ≤ 3 - ρ / 2 := by
    have h1 : ‖(1 - ρ / 2) • e + k - z‖ ≤ ‖(1 - ρ / 2) • e‖ + ‖k‖ + ‖z‖ := by
      linarith [norm_sub_le ((1 - ρ / 2) • e + k) z, norm_add_le ((1 - ρ / 2) • e) k]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 1 - ρ / 2), he, mul_one] at h1
    linarith
  have hh_rem : -3 ≤ hStar ((1 - ρ / 2) • e + k - z) := by
    have habs : |hStar ((1 - ρ / 2) • e + k - z)| ≤ 3 - ρ / 2 := by
      calc |hStar ((1 - ρ / 2) • e + k - z)|
          = ‖hStar ((1 - ρ / 2) • e + k - z)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖hStar‖ * ‖(1 - ρ / 2) • e + k - z‖ := hStar.le_opNorm _
        _ = ‖(1 - ρ / 2) • e + k - z‖ := by rw [hhS, one_mul]
        _ ≤ 3 - ρ / 2 := hnorm_ekz
    linarith [neg_abs_le (hStar ((1 - ρ / 2) • e + k - z))]
  have hv_rem : vStar ((1 - ρ / 2) • e + t • h + k - z) ≤ 3 + t := by
    have hnorm_all : ‖(1 - ρ / 2) • e + t • h + k - z‖ ≤ 3 - ρ / 2 + t := by
      have heq : (1 - ρ / 2) • e + t • h + k - z = ((1 - ρ / 2) • e + k - z) + t • h := by abel
      rw [heq]
      have h1 := norm_add_le ((1 - ρ / 2) • e + k - z) (t • h)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0, hh, mul_one] at h1
      linarith
    have habs : |vStar ((1 - ρ / 2) • e + t • h + k - z)| ≤ 3 - ρ / 2 + t := by
      calc |vStar ((1 - ρ / 2) • e + t • h + k - z)|
          = ‖vStar ((1 - ρ / 2) • e + t • h + k - z)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖vStar‖ * ‖(1 - ρ / 2) • e + t • h + k - z‖ := vStar.le_opNorm _
        _ = ‖(1 - ρ / 2) • e + t • h + k - z‖ := by rw [hvS, one_mul]
        _ ≤ 3 - ρ / 2 + t := hnorm_all
    linarith [le_abs_self (vStar ((1 - ρ / 2) • e + t • h + k - z))]
  have hv_term :
      (ρ / 100) * ((4 * t / ρ) * vStar ((1 - ρ / 2) • e + t • h + k - z)) ≤ ρ / 100 := by
    have hcoeff : (ρ / 100) * (4 * t / ρ) = t / 25 := by
      field_simp [hρ0.ne']
      ring
    rw [← mul_assoc, hcoeff]
    have ht_pos : 0 < t / 25 := by linarith
    have hmul : (t / 25) * vStar ((1 - ρ / 2) • e + t • h + k - z) ≤ (t / 25) * (3 + t) :=
      mul_le_mul_of_nonneg_left hv_rem ht_pos.le
    nlinarith
  have hek_low : -|eStar k| ≤ (1 - ρ / 100) * eStar k :=
    neg_abs_le_mul_of_mem_Icc (by linarith) (by linarith)
  have heh_low : -(ρ / 16) ≤ (1 - ρ / 100) * (t * eStar h) := by
    have h1 : -1 < eStar h := by linarith [(abs_lt.mp heh).1]
    have h2 : -(ρ / 16) ≤ t * eStar h := by nlinarith
    have h3 : (1 - ρ / 100) * (-(ρ / 16)) ≤ (1 - ρ / 100) * (t * eStar h) :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    nlinarith
  rw [he_eval, hh_eval]
  nlinarith

/-- Separation lower bound for $\varphi^-(x^-_\alpha + k - y^-_\alpha)$:
$\varphi^-(x^-_\alpha + k - y^-_\alpha) \ge \frac{t \rho}{25}(\frac{1}{16} + \frac{1}{\rho} v^*(k))
- |e^*(k + \frac{\rho}{4} v)| - |h^*(k + \frac{\rho}{4} v)|$. -/
theorem blueprintHyperplaneNeg_pointNeg_sub_cornerNeg_ge {ρ t : ℝ} {v e h k : X}
    {vStar eStar hStar : StrongDual ℝ X}
    (hρ0 : 0 < ρ) (hρ : ρ < 1 / 4) (ht0 : 0 < t) (hvv : vStar v = 1) :
    (t * ρ / 25) * (1 / 16 + (1 / ρ) * vStar k) -
        |eStar (k + (ρ / 4) • v)| - |hStar (k + (ρ / 4) • v)| ≤
      blueprintHyperplaneNeg ρ t vStar eStar hStar
        (blueprintPointNeg ρ t e h + k - blueprintCornerNeg ρ t v e h) := by
  rw [blueprintHyperplaneNeg_eq, blueprintPointNeg_eq, blueprintCornerNeg_eq]
  have hvv' : (-vStar) (-v) = 1 := by simp [hvv]
  have h := blueprintHyperplanePos_pointPos_sub_cornerPos_ge (e := e) (h := -h) (k := k)
    (eStar := eStar) (hStar := -hStar) hρ0 hρ ht0 hvv'
  have hsub : k - (ρ / 4) • (-v) = k + (ρ / 4) • v := by rw [smul_neg, sub_neg_eq_add]
  rw [hsub, neg_apply, neg_apply, abs_neg] at h
  linarith

/-- Separation lower bound for $\varphi^-(x^-_\alpha + k - y^+_\alpha)$:
$\varphi^-(x^-_\alpha + k - y^+_\alpha) \ge \frac{t \rho}{25}(\frac{1}{16} + \frac{1}{\rho} v^*(k))
- |e^*(k - \frac{\rho}{4} v)| - |h^*(k - \frac{\rho}{4} v)|$. -/
theorem blueprintHyperplaneNeg_pointNeg_sub_cornerPos_ge {ρ t : ℝ} {v e h k : X}
    {vStar eStar hStar : StrongDual ℝ X}
    (hρ0 : 0 < ρ) (hρ : ρ < 1 / 4) (ht0 : 0 < t) (ht : t < ρ / 16)
    (hh : ‖h‖ = 1) (hvS : ‖vStar‖ = 1)
    (hvv : vStar v = 1) (hhh : hStar h = 1) (heh : |eStar h| < ρ / 800) :
    (t * ρ / 25) * (1 / 16 + (1 / ρ) * vStar k) -
        |eStar (k - (ρ / 4) • v)| - |hStar (k - (ρ / 4) • v)| ≤
      blueprintHyperplaneNeg ρ t vStar eStar hStar
        (blueprintPointNeg ρ t e h + k - blueprintCornerPos ρ t v e h) := by
  rw [blueprintHyperplaneNeg_eq, blueprintPointNeg_eq, ← blueprintCornerNeg_neg_eq]
  have h := blueprintHyperplanePos_pointPos_sub_cornerNeg_ge (v := -v) (e := e) (h := -h) (k := k)
    (vStar := -vStar) (eStar := eStar) (hStar := -hStar) hρ0 hρ ht0 ht
    (by rw [norm_neg, hh]) (by rw [norm_neg, hvS]) (by simp [hvv]) (by simp [hhh]) (by simpa)
  have hsub : k + (ρ / 4) • (-v) = k - (ρ / 4) • v := by rw [smul_neg, ← sub_eq_add_neg]
  rw [hsub, neg_apply, neg_apply, abs_neg] at h
  linarith

/-- Separation lower bound for $\varphi^-(x^-_\alpha + k - z)$ when $k, z \in B_{(X, \|\cdot\|)}$
and $e^*(z) \le 1 - \rho$:
$\varphi^-(x^-_\alpha + k - z) \ge \rho / 8 - |e^*(k)|$. -/
theorem blueprintHyperplaneNeg_pointNeg_sub_ge {ρ t : ℝ} {e h k z : X}
    {vStar eStar hStar : StrongDual ℝ X}
    (hρ0 : 0 < ρ) (hρ : ρ < 1 / 4) (ht0 : 0 < t) (ht : t < ρ / 16)
    (he : ‖e‖ = 1) (hh : ‖h‖ = 1) (hvS : ‖vStar‖ = 1) (hhS : ‖hStar‖ = 1)
    (hee : eStar e = 1) (hhh : hStar h = 1) (heh : |eStar h| < ρ / 800)
    (hk : k ∈ Metric.closedBall (0 : X) 1) (hz : z ∈ Metric.closedBall (0 : X) 1)
    (heSz : eStar z ≤ 1 - ρ) :
    ρ / 8 - |eStar k| ≤
      blueprintHyperplaneNeg ρ t vStar eStar hStar (blueprintPointNeg ρ t e h + k - z) := by
  rw [blueprintHyperplaneNeg_eq, blueprintPointNeg_eq]
  exact blueprintHyperplanePos_pointPos_sub_ge hρ0 hρ ht0 ht he (by rw [norm_neg, hh])
    (by rw [norm_neg, hvS]) (by rw [norm_neg, hhS]) hee (by simp [hhh]) (by simpa) hk hz heSz

/-- Joint six-part separating-hyperplane estimate for $\varphi^+$ and $\varphi^-$ at $k \in
B_{(X, \|\cdot\|)}$. -/
theorem estimate_image_blueprintHyperplane {ρ t : ℝ} {v e h k : X}
    {vStar eStar hStar : StrongDual ℝ X}
    (hρ0 : 0 < ρ) (hρ : ρ < 1 / 4) (ht0 : 0 < t) (ht : t < ρ / 16)
    (he : ‖e‖ = 1) (hh : ‖h‖ = 1) (hvS : ‖vStar‖ = 1) (hhS : ‖hStar‖ = 1)
    (hvv : vStar v = 1) (hee : eStar e = 1) (hhh : hStar h = 1) (heh : |eStar h| < ρ / 800)
    (hk : k ∈ Metric.closedBall (0 : X) 1) :
    ((t * ρ / 25) * (1 / 16 - (1 / ρ) * vStar k) -
        |eStar (k - (ρ / 4) • v)| - |hStar (k - (ρ / 4) • v)| ≤
      blueprintHyperplanePos ρ t vStar eStar hStar
        (blueprintPointPos ρ t e h + k - blueprintCornerPos ρ t v e h)) ∧
    ((t * ρ / 25) * (1 / 16 - (1 / ρ) * vStar k) -
        |eStar (k + (ρ / 4) • v)| - |hStar (k + (ρ / 4) • v)| ≤
      blueprintHyperplanePos ρ t vStar eStar hStar
        (blueprintPointPos ρ t e h + k - blueprintCornerNeg ρ t v e h)) ∧
    (∀ z ∈ Metric.closedBall (0 : X) 1, eStar z ≤ 1 - ρ →
      ρ / 8 - |eStar k| ≤
        blueprintHyperplanePos ρ t vStar eStar hStar (blueprintPointPos ρ t e h + k - z)) ∧
    ((t * ρ / 25) * (1 / 16 + (1 / ρ) * vStar k) -
        |eStar (k + (ρ / 4) • v)| - |hStar (k + (ρ / 4) • v)| ≤
      blueprintHyperplaneNeg ρ t vStar eStar hStar
        (blueprintPointNeg ρ t e h + k - blueprintCornerNeg ρ t v e h)) ∧
    ((t * ρ / 25) * (1 / 16 + (1 / ρ) * vStar k) -
        |eStar (k - (ρ / 4) • v)| - |hStar (k - (ρ / 4) • v)| ≤
      blueprintHyperplaneNeg ρ t vStar eStar hStar
        (blueprintPointNeg ρ t e h + k - blueprintCornerPos ρ t v e h)) ∧
    (∀ z ∈ Metric.closedBall (0 : X) 1, eStar z ≤ 1 - ρ →
      ρ / 8 - |eStar k| ≤
        blueprintHyperplaneNeg ρ t vStar eStar hStar (blueprintPointNeg ρ t e h + k - z)) :=
  ⟨blueprintHyperplanePos_pointPos_sub_cornerPos_ge hρ0 hρ ht0 hvv,
    blueprintHyperplanePos_pointPos_sub_cornerNeg_ge hρ0 hρ ht0 ht hh hvS hvv hhh heh,
    fun _ hz heSz ↦
      blueprintHyperplanePos_pointPos_sub_ge hρ0 hρ ht0 ht he hh hvS hhS hee hhh heh hk hz heSz,
    blueprintHyperplaneNeg_pointNeg_sub_cornerNeg_ge hρ0 hρ ht0 hvv,
    blueprintHyperplaneNeg_pointNeg_sub_cornerPos_ge hρ0 hρ ht0 ht hh hvS hvv hhh heh,
    fun _ hz heSz ↦
      blueprintHyperplaneNeg_pointNeg_sub_ge hρ0 hρ ht0 ht he hh hvS hhS hee hhh heh hk hz heSz⟩

end SeparatingHyperplanes

/-! ### Modulus of Continuity Lower Bound for Chebyshev Nearest Point Maps -/

section ModulusEstimate

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma bddAbove_abs_dual_image {N : Seminorm ℝ X} {hN : N.IsDefinite}
    {K : Set (N.NormedSpace hN)} (hK_sub : K ⊆ Metric.closedBall 0 1)
    (hnorm_le : ∀ x : X, ‖x‖ ≤ N x) (f : StrongDual ℝ X) :
    BddAbove ((fun k : N.NormedSpace hN ↦ |f k.ofSeminorm|) '' K) := by
  refine ⟨‖f‖, ?_⟩
  rintro _ ⟨k, hk, rfl⟩
  have hk1 : N k.ofSeminorm ≤ 1 := by
    simpa [Seminorm.NormedSpace.norm_eq_apply] using mem_closedBall_zero_iff.mp (hK_sub hk)
  have hkx : ‖k.ofSeminorm‖ ≤ 1 := (hnorm_le k.ofSeminorm).trans hk1
  calc |f k.ofSeminorm| = ‖f k.ofSeminorm‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖f‖ * ‖k.ofSeminorm‖ := f.le_opNorm _
    _ ≤ ‖f‖ * 1 := mul_le_mul_of_nonneg_left hkx (norm_nonneg f)
    _ = ‖f‖ := mul_one _

private lemma abs_dual_smul_v_lt {ρ t η : ℝ} {v vK : X} {f : StrongDual ℝ X}
    {N : Seminorm ℝ X} {hN : N.IsDefinite} {K : Set (N.NormedSpace hN)}
    (hρ0 : 0 < ρ) (hη : η < t * ρ / 12800) (hf : ‖f‖ = 1)
    (hnorm_le : ∀ x : X, ‖x‖ ≤ N x) (hK_sub : K ⊆ Metric.closedBall 0 1)
    (hvK_dist : (ρ / 4) * N (v - vK) < η)
    (hvK_mem : Seminorm.NormedSpace.toSeminorm N hN ((ρ / 4) • vK) ∈ K)
    (hfK : sSup ((fun k : N.NormedSpace hN ↦ |f k.ofSeminorm|) '' K) < t * ρ / 12800) :
    |f ((ρ / 4) • v)| < t * ρ / 6400 := by
  have hvK_bound : |f ((ρ / 4) • vK)| < t * ρ / 12800 :=
    (le_csSup (bddAbove_abs_dual_image hK_sub hnorm_le f)
      ⟨_, hvK_mem, rfl⟩).trans_lt hfK
  have hdiff_bound : |f ((ρ / 4) • (v - vK))| < η := by
    calc |f ((ρ / 4) • (v - vK))| = ‖f ((ρ / 4) • (v - vK))‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖f‖ * ‖(ρ / 4) • (v - vK)‖ := f.le_opNorm _
      _ = (ρ / 4) * ‖v - vK‖ := by
          rw [hf, one_mul, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < ρ / 4)]
      _ ≤ (ρ / 4) * N (v - vK) :=
          mul_le_mul_of_nonneg_left (hnorm_le _) (by linarith)
      _ < η := hvK_dist
  have hdecomp : (ρ / 4) • v = (ρ / 4) • vK + (ρ / 4) • (v - vK) := by module
  rw [hdecomp, map_add]
  linarith [abs_add_le (f ((ρ / 4) • vK)) (f ((ρ / 4) • (v - vK)))]

private lemma eStar_neg_blueprintCorner_le {ρ t : ℝ} {v e h : X} {eStar : StrongDual ℝ X}
    (hρ0 : 0 < ρ) (hρ : ρ < 1 / 4) (ht0 : 0 < t) (ht : t < ρ / 16)
    (hv : ‖v‖ = 1) (heS : ‖eStar‖ = 1) (hee : eStar e = 1) (heh : |eStar h| < ρ / 800) :
    eStar (-blueprintCornerPos ρ t v e h) ≤ 1 - ρ ∧
      eStar (-blueprintCornerNeg ρ t v e h) ≤ 1 - ρ := by
  have hev : |eStar v| ≤ 1 := by
    calc |eStar v| = ‖eStar v‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖eStar‖ * ‖v‖ := eStar.le_opNorm v
      _ = 1 := by rw [heS, hv, mul_one]
  have h1 : -1 ≤ eStar v ∧ eStar v ≤ 1 := abs_le.mp hev
  have h2 : -(ρ / 800) < eStar h ∧ eStar h < ρ / 800 := abs_lt.mp heh
  constructor
  · rw [blueprintCornerPos_def, blueprintPointPos_def]
    simp only [map_neg, map_add, map_smul, smul_eq_mul, hee, mul_one]
    nlinarith
  · rw [blueprintCornerNeg_def, blueprintPointNeg_def]
    simp only [map_neg, map_sub, map_smul, smul_eq_mul, hee, mul_one]
    nlinarith

private lemma blueprintHyperplanePos_sep_blueprintBody
    {ρ t : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 4) (ht0 : 0 < t) (ht : t < ρ / 16)
    {v e h k : X} {vStar eStar hStar : StrongDual ℝ X}
    (hv : ‖v‖ = 1) (he : ‖e‖ = 1) (hh : ‖h‖ = 1)
    (hvS : ‖vStar‖ = 1) (heS : ‖eStar‖ = 1) (hhS : ‖hStar‖ = 1)
    (hvv : vStar v = 1) (hee : eStar e = 1) (hhh : hStar h = 1) (heh : |eStar h| < ρ / 800)
    (hk_ball : k ∈ Metric.closedBall (0 : X) 1)
    (he_k : |eStar k| < t * ρ / 12800) (hh_k : |hStar k| < t * ρ / 12800)
    (he_v : |eStar ((ρ / 4) • v)| < t * ρ / 6400) (hh_v : |hStar ((ρ / 4) • v)| < t * ρ / 6400)
    (hv_term : t * ρ / 800 < (t * ρ / 25) * (1 / 16 - (1 / ρ) * vStar k)) :
    ∀ u ∈ blueprintBody ρ t v e h eStar,
      t * ρ / 1600 ≤
        blueprintHyperplanePos ρ t vStar eStar hStar (blueprintPointPos ρ t e h + k - u) := by
  set φ := blueprintHyperplanePos ρ t vStar eStar hStar
  have hsep_G : ∀ g ∈ (Metric.closedBall (0 : X) 1 \
      (blueprintSlice ρ eStar ∪ -blueprintSlice ρ eStar)) ∪
      {blueprintCornerPos ρ t v e h, blueprintCornerNeg ρ t v e h,
        -blueprintCornerPos ρ t v e h, -blueprintCornerNeg ρ t v e h},
      t * ρ / 1600 ≤ φ (blueprintPointPos ρ t e h + k - g) := by
    rintro g (hg_slab | hg_corners)
    · rw [diff_blueprintSlice_eq] at hg_slab
      have h3 := blueprintHyperplanePos_pointPos_sub_ge hρ0 hρ ht0 ht he hh hvS hhS hee hhh heh
        hk_ball hg_slab.1 (abs_le.mp hg_slab.2).2
      nlinarith
    · dsimp only [φ]
      rcases hg_corners with rfl | rfl | rfl | rfl
      · have h1 := blueprintHyperplanePos_pointPos_sub_cornerPos_ge (e := e) (h := h)
          (eStar := eStar) (hStar := hStar) hρ0 hρ ht0 hvv (k := k)
        have habs_e := abs_sub (eStar k) (eStar ((ρ / 4) • v))
        have habs_h := abs_sub (hStar k) (hStar ((ρ / 4) • v))
        rw [← map_sub] at habs_e habs_h; linarith [mul_pos ht0 hρ0]
      · have h2 := blueprintHyperplanePos_pointPos_sub_cornerNeg_ge (e := e) hρ0 hρ ht0 ht hh hvS
          hvv hhh heh (k := k)
        have habs_e := abs_add_le (eStar k) (eStar ((ρ / 4) • v))
        have habs_h := abs_add_le (hStar k) (hStar ((ρ / 4) • v))
        rw [← map_add] at habs_e habs_h; linarith [mul_pos ht0 hρ0]
      · have hball_neg : -blueprintCornerPos ρ t v e h ∈ Metric.closedBall (0 : X) 1 := by
          rw [mem_closedBall_zero_iff, norm_neg]
          exact (norm_blueprintCornerPos_lt hρ ht0 ht hv he hh).le.trans (by linarith)
        have he_neg := (eStar_neg_blueprintCorner_le hρ0 hρ ht0 ht hv heS hee heh).1
        have h3 := blueprintHyperplanePos_pointPos_sub_ge hρ0 hρ ht0 ht he hh hvS hhS hee hhh heh
          hk_ball hball_neg he_neg
        nlinarith
      · have hball_neg : -blueprintCornerNeg ρ t v e h ∈ Metric.closedBall (0 : X) 1 := by
          rw [mem_closedBall_zero_iff, norm_neg]
          exact (norm_blueprintCornerNeg_lt hρ ht0 ht hv he hh).le.trans (by linarith)
        have he_neg := (eStar_neg_blueprintCorner_le hρ0 hρ ht0 ht hv heS hee heh).2
        have h3 := blueprintHyperplanePos_pointPos_sub_ge hρ0 hρ ht0 ht he hh hvS hhS hee hhh heh
          hk_ball hball_neg he_neg
        nlinarith
  have hhalf_conv : Convex ℝ {u : X | φ u ≤ φ (blueprintPointPos ρ t e h + k) - t * ρ / 1600} :=
    (convex_Iic _).linear_preimage φ.toLinearMap
  have hsub : blueprintBody ρ t v e h eStar ⊆
      {u : X | φ u ≤ φ (blueprintPointPos ρ t e h + k) - t * ρ / 1600} := by
    rw [blueprintBody_def]
    refine convexHull_min (fun g hg ↦ ?_) hhalf_conv
    have := hsep_G g hg
    rw [map_sub] at this
    change φ g ≤ φ (blueprintPointPos ρ t e h + k) - t * ρ / 1600
    linarith
  intro u hu
  have := hsub hu
  simp only [Set.mem_ofPred_eq] at this
  rw [map_sub]; linarith

private lemma vStar_chebyshevProj_pointPos_le
    {ρ t : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 4) (ht0 : 0 < t) (ht : t < ρ / 16)
    {v e h : X} {vStar eStar hStar : StrongDual ℝ X}
    (hv : ‖v‖ = 1) (he : ‖e‖ = 1) (hh : ‖h‖ = 1)
    (hvS : ‖vStar‖ = 1) (heS : ‖eStar‖ = 1) (hhS : ‖hStar‖ = 1)
    (hvv : vStar v = 1) (hee : eStar e = 1) (hhh : hStar h = 1) (heh : |eStar h| < ρ / 800)
    {η : ℝ} (hη0 : 0 < η) (hη : η < t * ρ / 12800)
    {N : Seminorm ℝ X} (hN : N.IsDefinite)
    (hN_low : ∀ x : X, gauge (blueprintBody ρ t v e h eStar) x ≤ N x)
    (hy_pos : N (blueprintCornerPos ρ t v e h) ≤ 1 + η)
    {K : Set (N.NormedSpace hN)} (hK_sub : K ⊆ Metric.closedBall 0 1) (hcheb : IsChebyshev K)
    (hseg : ∃ vK : X, (ρ / 4) * N (v - vK) < η ∧
      segment ℝ (Seminorm.NormedSpace.toSeminorm N hN (-(ρ / 4) • vK))
        (Seminorm.NormedSpace.toSeminorm N hN ((ρ / 4) • vK)) ⊆ K)
    (heK : sSup ((fun k : N.NormedSpace hN ↦ |eStar k.ofSeminorm|) '' K) < t * ρ / 12800)
    (hhK : sSup ((fun k : N.NormedSpace hN ↦ |hStar k.ofSeminorm|) '' K) < t * ρ / 12800) :
    vStar (chebyshevProj hcheb
      (Seminorm.NormedSpace.toSeminorm N hN (blueprintPointPos ρ t e h))).ofSeminorm ≤
        -ρ / 32 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨vK, hvK_dist, hvK_seg⟩ := hseg
  have hnorm_le : ∀ x : X, ‖x‖ ≤ N x := fun x ↦
    (norm_le_gauge_blueprintBody hρ0 hρ ht0 ht hv he hh heS x).trans (hN_low x)
  set xPos : N.NormedSpace hN := Seminorm.NormedSpace.toSeminorm N hN (blueprintPointPos ρ t e h)
  set rPos : X := (chebyshevProj hcheb xPos).ofSeminorm
  have hrPos_mem : chebyshevProj hcheb xPos ∈ K := chebyshevProj_mem hcheb xPos
  have hneg_vK_mem : Seminorm.NormedSpace.toSeminorm N hN (-(ρ / 4) • vK) ∈ K :=
    hvK_seg (left_mem_segment ℝ _ _)
  have hpos_vK_mem : Seminorm.NormedSpace.toSeminorm N hN ((ρ / 4) • vK) ∈ K :=
    hvK_seg (right_mem_segment ℝ _ _)
  have hN_rPos : N (blueprintPointPos ρ t e h - rPos) ≤ 1 + 2 * η := by
    have hbest : ‖xPos - chebyshevProj hcheb xPos‖ ≤
        ‖xPos - Seminorm.NormedSpace.toSeminorm N hN (-(ρ / 4) • vK)‖ :=
      norm_sub_chebyshevProj_le_of_mem hcheb hneg_vK_mem
    change N (blueprintPointPos ρ t e h - rPos) ≤
      N (blueprintPointPos ρ t e h - -(ρ / 4) • vK) at hbest
    have hsplit : blueprintPointPos ρ t e h - -(ρ / 4) • vK =
        blueprintCornerPos ρ t v e h - (ρ / 4) • (v - vK) := by
      rw [blueprintCornerPos_def]; module
    rw [hsplit] at hbest
    have htri := map_sub_le_add N (blueprintCornerPos ρ t v e h) ((ρ / 4) • (v - vK))
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < ρ / 4)] at htri
    linarith
  set k : X := -rPos
  have hk_ball : k ∈ Metric.closedBall (0 : X) 1 := by
    rw [mem_closedBall_zero_iff, norm_neg]
    have hr1 : N rPos ≤ 1 := by
      simpa [Seminorm.NormedSpace.norm_eq_apply] using
        mem_closedBall_zero_iff.mp (hK_sub hrPos_mem)
    exact (hnorm_le rPos).trans hr1
  have he_k : |eStar k| < t * ρ / 12800 := by
    simpa [k] using (le_csSup (bddAbove_abs_dual_image hK_sub hnorm_le eStar)
      ⟨_, hrPos_mem, rfl⟩).trans_lt heK
  have hh_k : |hStar k| < t * ρ / 12800 := by
    simpa [k] using (le_csSup (bddAbove_abs_dual_image hK_sub hnorm_le hStar)
      ⟨_, hrPos_mem, rfl⟩).trans_lt hhK
  have he_v : |eStar ((ρ / 4) • v)| < t * ρ / 6400 :=
    abs_dual_smul_v_lt hρ0 hη heS hnorm_le hK_sub hvK_dist hpos_vK_mem heK
  have hh_v : |hStar ((ρ / 4) • v)| < t * ρ / 6400 :=
    abs_dual_smul_v_lt hρ0 hη hhS hnorm_le hK_sub hvK_dist hpos_vK_mem hhK
  have hv_k : vStar k < ρ / 32 := by dsimp only [k]; rw [map_neg]; linarith
  have hv_term : t * ρ / 800 < (t * ρ / 25) * (1 / 16 - (1 / ρ) * vStar k) := by
    have h1 : (1 / ρ) * vStar k < 1 / 32 := by rw [one_div, inv_mul_lt_iff₀ hρ0]; linarith
    have hpos : 0 < t * ρ / 25 := by positivity
    nlinarith
  set φ := blueprintHyperplanePos ρ t vStar eStar hStar
  have hsep_body := blueprintHyperplanePos_sep_blueprintBody hρ0 hρ ht0 ht hv he hh hvS heS hhS
    hvv hee hhh heh hk_ball he_k hh_k he_v hh_v hv_term
  have h12η : 0 < 1 + 2 * η := by linarith
  set w : X := (1 + 2 * η)⁻¹ • (blueprintPointPos ρ t e h + k)
  have hw_mem : w ∈ blueprintBody ρ t v e h eStar := by
    have hB := isCenteredSymmetricConvexBody_blueprintBody hρ0 hρ ht0 ht hv he hh heS
    rw [hB.mem_iff_gauge_le_one]
    have hNw : N w ≤ 1 := by
      dsimp only [w, k]
      rw [← sub_eq_add_neg, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h12η)]
      exact (inv_mul_le_iff₀ h12η).mpr (by linarith)
    exact (hN_low w).trans hNw
  have hw_norm : ‖w‖ ≤ 1 :=
    mem_closedBall_zero_iff.mp
      (blueprintBody_subset_closedBall eStar hρ ht0 ht hv he hh hw_mem)
  have hlow_w : t * ρ / 1600 ≤ φ (blueprintPointPos ρ t e h + k - w) := hsep_body w hw_mem
  have hdiff_w : blueprintPointPos ρ t e h + k - w = (2 * η) • w := by
    have hscale : (1 + 2 * η) • w = blueprintPointPos ρ t e h + k :=
      smul_inv_smul₀ h12η.ne' _
    calc blueprintPointPos ρ t e h + k - w = (1 + 2 * η) • w - (1 : ℝ) • w := by
          rw [hscale, one_smul]
      _ = (2 * η) • w := by rw [← sub_smul]; ring_nf
  have hhigh_w : φ (blueprintPointPos ρ t e h + k - w) < t * ρ / 1600 := by
    rw [hdiff_w, map_smul, smul_eq_mul]
    have hφ_norm := norm_blueprintHyperplanePos_le hρ0 hρ ht0 hvS heS hhS
    have hφw : φ w ≤ 1 + t / 25 := by
      calc φ w ≤ |φ w| := le_abs_self _
        _ = ‖φ w‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖φ‖ * ‖w‖ := φ.le_opNorm w
        _ ≤ (1 + t / 25) * 1 := mul_le_mul hφ_norm hw_norm (norm_nonneg w) (by linarith)
        _ = 1 + t / 25 := mul_one _
    nlinarith
  linarith

/-- Pointwise image separation for the Chebyshev nearest point map onto $K$: under the blueprint
approximation hypotheses, $\vertiii{R(x^+_\alpha) - R(x^-_\alpha)} \ge \rho / 16$. -/
theorem norm_chebyshevProj_pointPos_sub_pointNeg_ge
    {ρ t : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 4) (ht0 : 0 < t) (ht : t < ρ / 16)
    {v e h : X} {vStar eStar hStar : StrongDual ℝ X}
    (hv : ‖v‖ = 1) (he : ‖e‖ = 1) (hh : ‖h‖ = 1)
    (hvS : ‖vStar‖ = 1) (heS : ‖eStar‖ = 1) (hhS : ‖hStar‖ = 1)
    (hvv : vStar v = 1) (hee : eStar e = 1) (hhh : hStar h = 1) (heh : |eStar h| < ρ / 800)
    {η : ℝ} (hη0 : 0 < η) (hη : η < t * ρ / 12800)
    {N : Seminorm ℝ X} (hN : N.IsDefinite) [StrictConvexSpace ℝ (N.NormedSpace hN)]
    (hN_low : ∀ x : X, gauge (blueprintBody ρ t v e h eStar) x ≤ N x)
    (hy_pos : N (blueprintCornerPos ρ t v e h) ≤ 1 + η)
    (hy_neg : N (blueprintCornerNeg ρ t v e h) ≤ 1 + η)
    {K : Set (N.NormedSpace hN)} (hK_conv : Convex ℝ K) (hK_comp : IsCompact K)
    (hK_sub : K ⊆ Metric.closedBall 0 1)
    (hseg : ∃ vK : X, (ρ / 4) * N (v - vK) < η ∧
      segment ℝ (Seminorm.NormedSpace.toSeminorm N hN (-(ρ / 4) • vK))
        (Seminorm.NormedSpace.toSeminorm N hN ((ρ / 4) • vK)) ⊆ K)
    (heK : sSup ((fun k : N.NormedSpace hN ↦ |eStar k.ofSeminorm|) '' K) < t * ρ / 12800)
    (hhK : sSup ((fun k : N.NormedSpace hN ↦ |hStar k.ofSeminorm|) '' K) < t * ρ / 12800) :
    ρ / 16 ≤
      ‖chebyshevProj
          (isChebyshev_of_isCompact_of_convex hK_comp hK_conv
            (let ⟨_, _, hsub⟩ := hseg; ⟨_, hsub (left_mem_segment ℝ _ _)⟩))
          (Seminorm.NormedSpace.toSeminorm N hN (blueprintPointPos ρ t e h)) -
        chebyshevProj
          (isChebyshev_of_isCompact_of_convex hK_comp hK_conv
            (let ⟨_, _, hsub⟩ := hseg; ⟨_, hsub (left_mem_segment ℝ _ _)⟩))
          (Seminorm.NormedSpace.toSeminorm N hN (blueprintPointNeg ρ t e h))‖ := by
  set hcheb : IsChebyshev K :=
    isChebyshev_of_isCompact_of_convex hK_comp hK_conv
      (let ⟨_, _, hsub⟩ := hseg; ⟨_, hsub (left_mem_segment ℝ _ _)⟩)
  have hpos_est : vStar (chebyshevProj hcheb
      (Seminorm.NormedSpace.toSeminorm N hN (blueprintPointPos ρ t e h))).ofSeminorm ≤ -ρ / 32 :=
    vStar_chebyshevProj_pointPos_le hρ0 hρ ht0 ht hv he hh hvS heS hhS hvv hee hhh heh hη0 hη
      hN hN_low hy_pos hK_sub hcheb hseg heK hhK
  have hseg_neg : ∃ vK' : X, (ρ / 4) * N (-v - vK') < η ∧
      segment ℝ (Seminorm.NormedSpace.toSeminorm N hN (-(ρ / 4) • vK'))
        (Seminorm.NormedSpace.toSeminorm N hN ((ρ / 4) • vK')) ⊆ K := by
    obtain ⟨vK, hvK_dist, hvK_seg⟩ := hseg
    refine ⟨-vK, ?_, ?_⟩
    · have heq : -v - -vK = -(v - vK) := by abel
      rwa [heq, map_neg_eq_map]
    · have hseg_eq :
          segment ℝ (Seminorm.NormedSpace.toSeminorm N hN (-(ρ / 4) • -vK))
              (Seminorm.NormedSpace.toSeminorm N hN ((ρ / 4) • -vK)) =
            segment ℝ (Seminorm.NormedSpace.toSeminorm N hN (-(ρ / 4) • vK))
              (Seminorm.NormedSpace.toSeminorm N hN ((ρ / 4) • vK)) := by
        rw [smul_neg, neg_smul, neg_neg, smul_neg, ← neg_smul, segment_symm]
      rwa [hseg_eq]
  have hN_low_neg : ∀ x : X, gauge (blueprintBody ρ t (-v) e (-h) eStar) x ≤ N x := by
    rw [blueprintBody_neg_eq]
    exact hN_low
  have hhK_neg :
      sSup ((fun k : N.NormedSpace hN ↦ |(-hStar) k.ofSeminorm|) '' K) < t * ρ / 12800 := by
    simpa using hhK
  have hneg_raw := vStar_chebyshevProj_pointPos_le hρ0 hρ ht0 ht
    (by rw [norm_neg, hv] : ‖-v‖ = 1) he (by rw [norm_neg, hh] : ‖-h‖ = 1)
    (by rw [norm_neg, hvS] : ‖-vStar‖ = 1) heS (by rw [norm_neg, hhS] : ‖-hStar‖ = 1)
    (by simp [hvv]) hee (by simp [hhh]) (by simpa) hη0 hη hN hN_low_neg
    (by rwa [blueprintCornerPos_neg_eq]) hK_sub hcheb hseg_neg heK hhK_neg
  have hneg_est : ρ / 32 ≤ vStar (chebyshevProj hcheb
      (Seminorm.NormedSpace.toSeminorm N hN (blueprintPointNeg ρ t e h))).ofSeminorm := by
    rw [← blueprintPointNeg_eq] at hneg_raw
    simp only [neg_apply] at hneg_raw
    linarith
  set rPos : X := (chebyshevProj hcheb
    (Seminorm.NormedSpace.toSeminorm N hN (blueprintPointPos ρ t e h))).ofSeminorm
  set rNeg : X := (chebyshevProj hcheb
    (Seminorm.NormedSpace.toSeminorm N hN (blueprintPointNeg ρ t e h))).ofSeminorm
  have hv_sep : ρ / 16 ≤ ‖rPos - rNeg‖ := by
    calc ρ / 16 ≤ vStar rNeg - vStar rPos := by linarith
      _ = vStar (rNeg - rPos) := (map_sub vStar rNeg rPos).symm
      _ ≤ |vStar (rNeg - rPos)| := le_abs_self _
      _ = ‖vStar (rNeg - rPos)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖vStar‖ * ‖rNeg - rPos‖ := vStar.le_opNorm _
      _ = ‖rPos - rNeg‖ := by rw [hvS, one_mul, norm_sub_rev]
  calc ρ / 16 ≤ ‖rPos - rNeg‖ := hv_sep
    _ ≤ gauge (blueprintBody ρ t v e h eStar) (rPos - rNeg) :=
        norm_le_gauge_blueprintBody hρ0 hρ ht0 ht hv he hh heS _
    _ ≤ N (rPos - rNeg) := hN_low _
    _ = ‖chebyshevProj hcheb (Seminorm.NormedSpace.toSeminorm N hN (blueprintPointPos ρ t e h)) -
          chebyshevProj hcheb
            (Seminorm.NormedSpace.toSeminorm N hN (blueprintPointNeg ρ t e h))‖ := rfl

/-- Extended modulus-of-continuity lower bound for the Chebyshev nearest point map $R$ onto $K$:
if $(X, \vertiii{\cdot})$ is strictly convex with $\|\cdot\|_\alpha \le \vertiii{\cdot} \le
(1 - \rho)^{-2}\|\cdot\|$ and $\vertiii{y^\pm_\alpha} \le 1 + \eta$, and if $K \subseteq
B_{(X, \vertiii{\cdot})}$ is compact and convex, contains $[-\frac{\rho}{4}v_K, \frac{\rho}{4}v_K]$
with $\frac{\rho}{4}\vertiii{v - v_K} < \eta$, and satisfies
$\sup_{k \in K} |e^*(k)|, \sup_{k \in K} |h^*(k)| < \frac{t \rho}{12800}$, then
$\omega^e_R((1 - \rho)^{-2} \cdot 2t) \ge \rho / 16$. -/
theorem estimate_eModulusOfContinuity_chebyshevProj
    {ρ t : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 4) (ht0 : 0 < t) (ht : t < ρ / 16)
    {v e h : X} {vStar eStar hStar : StrongDual ℝ X}
    (hv : ‖v‖ = 1) (he : ‖e‖ = 1) (hh : ‖h‖ = 1)
    (hvS : ‖vStar‖ = 1) (heS : ‖eStar‖ = 1) (hhS : ‖hStar‖ = 1)
    (hvv : vStar v = 1) (hee : eStar e = 1) (hhh : hStar h = 1) (heh : |eStar h| < ρ / 800)
    {η : ℝ} (hη0 : 0 < η) (hη : η < t * ρ / 12800)
    {N : Seminorm ℝ X} (hN : N.IsDefinite) [StrictConvexSpace ℝ (N.NormedSpace hN)]
    (hN_low : ∀ x : X, gauge (blueprintBody ρ t v e h eStar) x ≤ N x)
    (hN_high : ∀ x : X, N x ≤ (1 - ρ)⁻¹ ^ 2 * ‖x‖)
    (hy_pos : N (blueprintCornerPos ρ t v e h) ≤ 1 + η)
    (hy_neg : N (blueprintCornerNeg ρ t v e h) ≤ 1 + η)
    {K : Set (N.NormedSpace hN)} (hK_conv : Convex ℝ K) (hK_comp : IsCompact K)
    (hK_sub : K ⊆ Metric.closedBall 0 1)
    (hseg : ∃ vK : X, (ρ / 4) * N (v - vK) < η ∧
      segment ℝ (Seminorm.NormedSpace.toSeminorm N hN (-(ρ / 4) • vK))
        (Seminorm.NormedSpace.toSeminorm N hN ((ρ / 4) • vK)) ⊆ K)
    (heK : sSup ((fun k : N.NormedSpace hN ↦ |eStar k.ofSeminorm|) '' K) < t * ρ / 12800)
    (hhK : sSup ((fun k : N.NormedSpace hN ↦ |hStar k.ofSeminorm|) '' K) < t * ρ / 12800) :
    ENNReal.ofReal (ρ / 16) ≤
      Metric.eModulusOfContinuity
        (chebyshevProj
          (isChebyshev_of_isCompact_of_convex hK_comp hK_conv
            (let ⟨_, _, hsub⟩ := hseg; ⟨_, hsub (left_mem_segment ℝ _ _)⟩)))
        ((1 - ρ)⁻¹ ^ 2 * (2 * t)) := by
  set hcheb : IsChebyshev K :=
    isChebyshev_of_isCompact_of_convex hK_comp hK_conv
      (let ⟨_, _, hsub⟩ := hseg; ⟨_, hsub (left_mem_segment ℝ _ _)⟩)
  set xPos : N.NormedSpace hN := Seminorm.NormedSpace.toSeminorm N hN (blueprintPointPos ρ t e h)
  set xNeg : N.NormedSpace hN := Seminorm.NormedSpace.toSeminorm N hN (blueprintPointNeg ρ t e h)
  have hdist : dist xPos xNeg ≤ (1 - ρ)⁻¹ ^ 2 * (2 * t) := by
    rw [dist_eq_norm, Seminorm.NormedSpace.norm_eq_apply, Seminorm.NormedSpace.ofSeminorm_sub,
      Seminorm.NormedSpace.ofSeminorm_toSeminorm, Seminorm.NormedSpace.ofSeminorm_toSeminorm,
      blueprintPointPos_sub_blueprintPointNeg]
    refine (hN_high ((2 * t) • h)).trans_eq ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 2 * t), hh, mul_one]
  have hsep := norm_chebyshevProj_pointPos_sub_pointNeg_ge hρ0 hρ ht0 ht hv he hh hvS heS hhS
    hvv hee hhh heh hη0 hη hN hN_low hy_pos hy_neg hK_conv hK_comp hK_sub hseg heK hhK
  refine (ENNReal.ofReal_le_ofReal ?_).trans
    (Metric.ofReal_dist_le_eModulusOfContinuity (F := chebyshevProj hcheb) hdist)
  rwa [dist_eq_norm]

/-- Real-valued modulus-of-continuity lower bound $\omega_R((1 - \rho)^{-2} \cdot 2t) \ge \rho / 16$
for the Chebyshev nearest point map $R$ onto $K$. -/
theorem estimate_modulusOfContinuity_chebyshevProj
    {ρ t : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 4) (ht0 : 0 < t) (ht : t < ρ / 16)
    {v e h : X} {vStar eStar hStar : StrongDual ℝ X}
    (hv : ‖v‖ = 1) (he : ‖e‖ = 1) (hh : ‖h‖ = 1)
    (hvS : ‖vStar‖ = 1) (heS : ‖eStar‖ = 1) (hhS : ‖hStar‖ = 1)
    (hvv : vStar v = 1) (hee : eStar e = 1) (hhh : hStar h = 1) (heh : |eStar h| < ρ / 800)
    {η : ℝ} (hη0 : 0 < η) (hη : η < t * ρ / 12800)
    {N : Seminorm ℝ X} (hN : N.IsDefinite) [StrictConvexSpace ℝ (N.NormedSpace hN)]
    (hN_low : ∀ x : X, gauge (blueprintBody ρ t v e h eStar) x ≤ N x)
    (hN_high : ∀ x : X, N x ≤ (1 - ρ)⁻¹ ^ 2 * ‖x‖)
    (hy_pos : N (blueprintCornerPos ρ t v e h) ≤ 1 + η)
    (hy_neg : N (blueprintCornerNeg ρ t v e h) ≤ 1 + η)
    {K : Set (N.NormedSpace hN)} (hK_conv : Convex ℝ K) (hK_comp : IsCompact K)
    (hK_sub : K ⊆ Metric.closedBall 0 1)
    (hseg : ∃ vK : X, (ρ / 4) * N (v - vK) < η ∧
      segment ℝ (Seminorm.NormedSpace.toSeminorm N hN (-(ρ / 4) • vK))
        (Seminorm.NormedSpace.toSeminorm N hN ((ρ / 4) • vK)) ⊆ K)
    (heK : sSup ((fun k : N.NormedSpace hN ↦ |eStar k.ofSeminorm|) '' K) < t * ρ / 12800)
    (hhK : sSup ((fun k : N.NormedSpace hN ↦ |hStar k.ofSeminorm|) '' K) < t * ρ / 12800) :
    ρ / 16 ≤
      Metric.modulusOfContinuity
        (chebyshevProj
          (isChebyshev_of_isCompact_of_convex hK_comp hK_conv
            (let ⟨_, _, hsub⟩ := hseg; ⟨_, hsub (left_mem_segment ℝ _ _)⟩)))
        ((1 - ρ)⁻¹ ^ 2 * (2 * t)) := by
  set hcheb : IsChebyshev K :=
    isChebyshev_of_isCompact_of_convex hK_comp hK_conv
      (let ⟨_, _, hsub⟩ := hseg; ⟨_, hsub (left_mem_segment ℝ _ _)⟩)
  have hest := estimate_eModulusOfContinuity_chebyshevProj hρ0 hρ ht0 ht hv he hh hvS heS hhS
    hvv hee hhh heh hη0 hη hN hN_low hN_high hy_pos hy_neg hK_conv hK_comp hK_sub hseg heK hhK
  rw [Metric.eModulusOfContinuity_eq_ofReal_modulusOfContinuity
    (isBounded_range_chebyshevProj_of_isCompact hcheb hK_comp)] at hest
  exact (ENNReal.ofReal_le_ofReal_iff').mp hest |>.resolve_right (by linarith)

end ModulusEstimate

/-! ### Infinite-Dimensional Non-Vacuity Witness on $\ell^2(\mathbb{N}; \mathbb{R})$ -/

section InfiniteDimensionalWitness

private lemma norm_lp_single_two (n : ℕ) :
    ‖(lp.single 2 n (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)‖ = 1 := by
  simp

private lemma innerSL_lp_single_eq (m n : ℕ) :
    (innerSL ℝ (lp.single 2 m (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2))
      (lp.single 2 n (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2) = if m = n then 1 else 0 := by
  rw [innerSL_apply_apply, lp.inner_single_left, lp.single_apply]
  simp [Pi.single_apply]

/-- Joint intended-domain non-vacuity witness in the infinite-dimensional separable Banach space
$\ell^2(\mathbb{N}; \mathbb{R})$: there exist concrete parameters $\rho, t, \eta$, orthonormal
vectors $v, e, h$, norming functionals $v^*, e^*, h^*$, a locally uniformly convex equivalent
seminorm $N$ approximating $\|\cdot\|_\alpha$, and a nontrivial compact convex Chebyshev segment
$K \subseteq B_{(\ell^2, N)}$ jointly satisfying all hypotheses and the modulus-of-continuity lower
bound of `estimate_modulusOfContinuity_chebyshevProj`. -/
theorem exists_blueprint_modulus_witness_lp_two :
    ∃ (ρ t η : ℝ) (v e h : lp (fun _ : ℕ ↦ ℝ) 2)
      (vStar eStar hStar : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
      (N : Seminorm ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) (hN : N.IsDefinite),
      0 < ρ ∧ ρ < 1 / 4 ∧ 0 < t ∧ t < ρ / 16 ∧ 0 < η ∧ η < t * ρ / 12800 ∧
      ‖v‖ = 1 ∧ ‖e‖ = 1 ∧ ‖h‖ = 1 ∧ ‖vStar‖ = 1 ∧ ‖eStar‖ = 1 ∧ ‖hStar‖ = 1 ∧
      vStar v = 1 ∧ eStar e = 1 ∧ hStar h = 1 ∧ |eStar h| < ρ / 800 ∧
      IsLocallyUniformlyConvex (N.NormedSpace hN) ∧
      (∀ x, gauge (blueprintBody ρ t v e h eStar) x ≤ N x) ∧
      (∀ x, N x ≤ (1 - ρ)⁻¹ ^ 2 * ‖x‖) ∧
      N (blueprintCornerPos ρ t v e h) ≤ 1 + η ∧
      N (blueprintCornerNeg ρ t v e h) ≤ 1 + η ∧
      ∃ (K : Set (N.NormedSpace hN)) (hcheb : IsChebyshev K),
        Convex ℝ K ∧ IsCompact K ∧ K.Nontrivial ∧ K ⊆ Metric.closedBall 0 1 ∧
        (∃ vK, (ρ / 4) * N (v - vK) < η ∧
          segment ℝ (Seminorm.NormedSpace.toSeminorm N hN (-(ρ / 4) • vK))
            (Seminorm.NormedSpace.toSeminorm N hN ((ρ / 4) • vK)) ⊆ K) ∧
        sSup ((fun k : N.NormedSpace hN ↦ |eStar k.ofSeminorm|) '' K) < t * ρ / 12800 ∧
        sSup ((fun k : N.NormedSpace hN ↦ |hStar k.ofSeminorm|) '' K) < t * ρ / 12800 ∧
        ρ / 16 ≤ Metric.modulusOfContinuity (chebyshevProj hcheb) ((1 - ρ)⁻¹ ^ 2 * (2 * t)) := by
  let ρ : ℝ := 1 / 8
  let t : ℝ := 1 / 256
  let η : ℝ := 1 / 40000000
  have hρ0 : 0 < ρ := by norm_num [ρ]
  have hρ : ρ < 1 / 4 := by norm_num [ρ]
  have ht0 : 0 < t := by norm_num [t]
  have ht : t < ρ / 16 := by norm_num [ρ, t]
  have hη0 : 0 < η := by norm_num [η]
  have hη : η < t * ρ / 12800 := by norm_num [ρ, t, η]
  let v : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 1
  let e : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 1 1
  let h : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 2 1
  let vStar : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := innerSL ℝ v
  let eStar : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := innerSL ℝ e
  let hStar : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := innerSL ℝ h
  have hv : ‖v‖ = 1 := norm_lp_single_two 0
  have he : ‖e‖ = 1 := norm_lp_single_two 1
  have hh : ‖h‖ = 1 := norm_lp_single_two 2
  have hvS : ‖vStar‖ = 1 := by rw [innerSL_apply_norm, hv]
  have heS : ‖eStar‖ = 1 := by rw [innerSL_apply_norm, he]
  have hhS : ‖hStar‖ = 1 := by rw [innerSL_apply_norm, hh]
  have hvv : vStar v = 1 := by simp [vStar, v, innerSL_lp_single_eq]
  have hee : eStar e = 1 := by simp [eStar, e, innerSL_lp_single_eq]
  have hhh : hStar h = 1 := by simp [hStar, h, innerSL_lp_single_eq]
  have heh0 : eStar h = 0 := by simp [eStar, e, h, innerSL_lp_single_eq]
  have heh : |eStar h| < ρ / 800 := by rw [heh0, abs_zero]; positivity
  have hev0 : eStar v = 0 := by simp [eStar, e, v, innerSL_lp_single_eq]
  have hhv0 : hStar v = 0 := by simp [hStar, h, v, innerSL_lp_single_eq]
  obtain ⟨N, hN, _, hN_lur, hN_bounds⟩ :=
    exists_isLocallyUniformlyConvex_approx_blueprintSeminorm hρ0 hρ ht0 ht hv he hh heS hη0
  have : StrictConvexSpace ℝ (N.NormedSpace hN) := hN_lur.toStrictConvexSpace
  have hN_low : ∀ x, gauge (blueprintBody ρ t v e h eStar) x ≤ N x := fun x ↦ (hN_bounds x).1
  have hN_high : ∀ x, N x ≤ (1 - ρ)⁻¹ ^ 2 * ‖x‖ := fun x ↦ by
    calc N x ≤ (1 + η) * gauge (blueprintBody ρ t v e h eStar) x := (hN_bounds x).2
      _ ≤ (1 + η) * ((1 - ρ)⁻¹ * ‖x‖) :=
          mul_le_mul_of_nonneg_left (gauge_blueprintBody_le_inv_mul_norm t v e h hρ0 hρ heS x)
            (by linarith)
      _ = ((1 + η) * (1 - ρ)⁻¹) * ‖x‖ := (mul_assoc _ _ _).symm
      _ ≤ (1 - ρ)⁻¹ ^ 2 * ‖x‖ :=
          mul_le_mul_of_nonneg_right (by norm_num [ρ, η]) (norm_nonneg x)
  have hy_pos : N (blueprintCornerPos ρ t v e h) ≤ 1 + η := by
    linarith [(hN_bounds (blueprintCornerPos ρ t v e h)).2,
      mul_le_mul_of_nonneg_left (gauge_blueprintBody_cornerPos_le_one ρ t v e h eStar)
        (by linarith : 0 ≤ 1 + η)]
  have hy_neg : N (blueprintCornerNeg ρ t v e h) ≤ 1 + η := by
    linarith [(hN_bounds (blueprintCornerNeg ρ t v e h)).2,
      mul_le_mul_of_nonneg_left (gauge_blueprintBody_cornerNeg_le_one ρ t v e h eStar)
        (by linarith : 0 ≤ 1 + η)]
  let pNeg : N.NormedSpace hN := Seminorm.NormedSpace.toSeminorm N hN (-(ρ / 4) • v)
  let pPos : N.NormedSpace hN := Seminorm.NormedSpace.toSeminorm N hN ((ρ / 4) • v)
  let K : Set (N.NormedSpace hN) := segment ℝ pNeg pPos
  have hK_conv : Convex ℝ K := convex_segment pNeg pPos
  have hK_comp : IsCompact K := by
    dsimp only [K]; rw [← convexHull_pair]
    exact ((Set.finite_singleton pPos).insert pNeg).isCompact_convexHull ℝ
  have hK_ne : K.Nonempty := ⟨pNeg, left_mem_segment ℝ pNeg pPos⟩
  have hcheb : IsChebyshev K := isChebyshev_of_isCompact_of_convex hK_comp hK_conv hK_ne
  have hp_ne : pNeg ≠ pPos := fun hp_eq ↦ by
    have hv_val := congrArg vStar (congrArg Seminorm.NormedSpace.ofSeminorm hp_eq)
    simp only [pNeg, pPos, Seminorm.NormedSpace.ofSeminorm_toSeminorm, neg_smul, map_neg,
      map_smul, smul_eq_mul, hvv, mul_one] at hv_val
    linarith
  have hK_nontriv : K.Nontrivial :=
    ⟨pNeg, left_mem_segment ℝ pNeg pPos, pPos, right_mem_segment ℝ pNeg pPos, hp_ne⟩
  have hpPos_norm : ‖pPos‖ ≤ 1 := by
    change N ((ρ / 4) • v) ≤ 1
    calc N ((ρ / 4) • v) ≤ (1 - ρ)⁻¹ ^ 2 * ‖(ρ / 4) • v‖ := hN_high _
      _ = (1 - ρ)⁻¹ ^ 2 * (ρ / 4) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < ρ / 4), hv, mul_one]
      _ ≤ 1 := by norm_num [ρ]
  have hpNeg_norm : ‖pNeg‖ ≤ 1 := by
    have heq : pNeg = -pPos := by simp [pNeg, pPos]
    rwa [heq, norm_neg]
  have hK_sub : K ⊆ Metric.closedBall 0 1 :=
    (convex_closedBall 0 1).segment_subset
      (mem_closedBall_zero_iff.mpr hpNeg_norm) (mem_closedBall_zero_iff.mpr hpPos_norm)
  have hseg : ∃ vK, (ρ / 4) * N (v - vK) < η ∧
      segment ℝ (Seminorm.NormedSpace.toSeminorm N hN (-(ρ / 4) • vK))
        (Seminorm.NormedSpace.toSeminorm N hN ((ρ / 4) • vK)) ⊆ K :=
    ⟨v, by simp [hη0], Subset.rfl⟩
  have hzero_on_K : ∀ f : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2), f v = 0 →
      sSup ((fun k : N.NormedSpace hN ↦ |f k.ofSeminorm|) '' K) = 0 := by
    intro f hfv
    have himg : ((fun k : N.NormedSpace hN ↦ |f k.ofSeminorm|) '' K) = {0} := by
      refine Set.Subset.antisymm ?_ ?_
      · rintro _ ⟨k, hk, rfl⟩
        dsimp only [K] at hk; rw [segment_eq_image ℝ pNeg pPos] at hk
        rcases hk with ⟨θ, _, rfl⟩; simp [pNeg, pPos, hfv]
      · rintro _ rfl; exact ⟨pNeg, left_mem_segment ℝ pNeg pPos, by simp [pNeg, hfv]⟩
    rw [himg, csSup_singleton]
  have heK : sSup ((fun k : N.NormedSpace hN ↦ |eStar k.ofSeminorm|) '' K) < t * ρ / 12800 := by
    rw [hzero_on_K eStar hev0]; positivity
  have hhK : sSup ((fun k : N.NormedSpace hN ↦ |hStar k.ofSeminorm|) '' K) < t * ρ / 12800 := by
    rw [hzero_on_K hStar hhv0]; positivity
  have hmod := estimate_modulusOfContinuity_chebyshevProj hρ0 hρ ht0 ht hv he hh hvS heS hhS
    hvv hee hhh heh hη0 hη hN hN_low hN_high hy_pos hy_neg hK_conv hK_comp hK_sub hseg heK hhK
  exact ⟨ρ, t, η, v, e, h, vStar, eStar, hStar, N, hN, hρ0, hρ, ht0, ht, hη0, hη,
    hv, he, hh, hvS, heS, hhS, hvv, hee, hhh, heh, hN_lur, hN_low, hN_high, hy_pos, hy_neg,
    K, hcheb, hK_conv, hK_comp, hK_nontriv, hK_sub, hseg, heK, hhK, hmod⟩

end InfiniteDimensionalWitness

end Papers.arxiv_2402_04747
