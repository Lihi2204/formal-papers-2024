module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuo Xie, Zhiyuan Li, "Implicit Bias of
   AdamW: $\ell_\infty$ Norm Constrained Optimization", arXiv:2404.04454 (v1),
   https://arxiv.org/abs/2404.04454v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Convex.FenchelRockafellar
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.Analysis.Convex.Subdifferential

import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Preliminaries and Steepest Descent Notations

This module formalizes the preliminary smoothness, subdifferential, and steepest descent notations
from Xie and Li (`arXiv:2404.04454v1`) under standard Lean axioms over arbitrary real normed
spaces `E`, reserving `[FiniteDimensional ℝ E]` strictly for existence theorems that invoke
compactness of the closed unit ball or unit sphere, or reflexivity of `E`.

## Main declarations

* `HasLipschitzGradWrt`, `smoothnessConst`: global `H`-Lipschitz continuity of the Fréchet
  derivative `fderiv ℝ L : E → StrongDual ℝ E` with respect to the norm on `E` and its dual
  operator norm, the infimal smoothness constant `smoothnessConst L`, quadratic descent bound
  (`HasLipschitzGradWrt.le_add_fderiv_add_div_two`), continuity of `fderiv ℝ L`, and realization
  of `smoothnessConst L` (`HasLipschitzGradWrt.smoothnessConst`).
* `eq_fderiv_of_mem_subdifferential`, `mem_subdifferential_coe_iff_eq_fderiv_of_convexOn`,
  `subdifferential_coe_eq_singleton_of_convexOn`: singleton characterization of the convex
  subdifferential of a differentiable convex function.
* `normSubdifferential`, `mem_normSubdifferential_iff`,
  `mem_normSubdifferential_iff_norm_eq_one_of_ne_zero`, `norm_subgradient_zero_counterexample`,
  `norm_subgradient_real_counterexample`: subdifferential of the norm `‖·‖` and the corrected
  characterization `‖xStar‖ ≤ 1 ∧ xStar x = ‖x‖`.
* `dualNormSubdifferential`, `mem_dualNormSubdifferential_iff`, `bidualNormSubdifferential`,
  `surjective_inclusionInDoubleDualLi`, `mem_bidualNormSubdifferential_iff`: subdifferential of the
  dual norm on `StrongDual ℝ E` in `E`, bidual subdifferential, and finite-dimensional reflexivity
  identification via `NormedSpace.inclusionInDoubleDualLi ℝ E`.
* `IsSteepestDescentDir`, `IsNormalizedSteepestUpdate`, `IsNsdWdStep`, `IsNsdWdSeq`: unit-norm
  steepest descent directions, normalized steepest descent updates, the dual-norm subgradient
  equivalence (`isNormalizedSteepestUpdate_iff_mem_dualNormSubdifferential`), and the normalized
  steepest descent recurrence with decoupled weight decay (`NSD-WD`).
* `IsUnnormalizedSteepestUpdate`, `IsSdWdStep`, `IsSdWdSeq`: unnormalized steepest descent updates,
  norm and pairing identities (`IsUnnormalizedSteepestUpdate.norm_eq_norm`,
  `IsUnnormalizedSteepestUpdate.apply_eq_norm_sq`), and factorization through normalized updates
  (`IsUnnormalizedSteepestUpdate.exists_normalized`).

## Source correspondence

From `sections/notations.tex`:

* Notations (`sections/notations.tex:3`): `HasLipschitzGradWrt`, `smoothnessConst`,
  `subdifferential_coe_eq_singleton_of_convexOn`.
* `\label{lem:norm_subgradient}` (`sections/notations.tex:5-7`): `normSubdifferential`,
  `mem_normSubdifferential_iff`, `mem_normSubdifferential_iff_norm_eq_one_of_ne_zero`,
  `norm_subgradient_zero_counterexample`, `norm_subgradient_real_counterexample`.
* Steepest descent direction and `\label{eq:def_nsd_wd}` (`sections/notations.tex:9-15`):
  `IsSteepestDescentDir`, `IsSteepestDescentDir.apply_eq_neg_norm`, `IsNormalizedSteepestUpdate`,
  `IsNsdWdStep`, `IsNsdWdSeq`.
* `\label{lem:subgradient_of_dual_norm_is_steepest_descent_direction}`
  (`sections/notations.tex:16-19`): `dualNormSubdifferential`, `bidualNormSubdifferential`,
  `surjective_inclusionInDoubleDualLi`, `mem_bidualNormSubdifferential_iff`,
  `isNormalizedSteepestUpdate_iff_mem_dualNormSubdifferential`,
  `setOf_isNormalizedSteepestUpdate_eq_dualNormSubdifferential`.
* Unnormalized steepest descent with weight decay `\label{eq:def_sd_wd}`
  (`sections/notations.tex:20-25`): `IsUnnormalizedSteepestUpdate`, `IsSdWdStep`, `IsSdWdSeq`,
  `IsUnnormalizedSteepestUpdate.exists_normalized`.

## Formalization Notes

* `arXiv:2404.04454v1`, `sections/notations.tex:5-7`: the source
  lemma states $\partial \norm{\vx} = \{\vDelta \in \mathbb{R}^d \mid \norm{\vDelta}_* = 1,
  \langle \vDelta, \vx \rangle = \norm{\vx}\}$ for all $\vx \in \mathbb{R}^d$. At $\vx = 0$, the
  subdifferential inequality $\norm{\vx} + \langle \vDelta, \vz - \vx \rangle \le \norm{\vz}$
  holds for every dual vector with $\norm{\vDelta}_* \le 1$, including $\vDelta = 0$, whose dual
  norm is $0 \ne 1$. The exact characterization valid for all $x$ is
  `‖xStar‖ ≤ 1 ∧ xStar x = ‖x‖` (`mem_normSubdifferential_iff`), specializing to `‖xStar‖ = 1`
  when `x ≠ 0` (`mem_normSubdifferential_iff_norm_eq_one_of_ne_zero`). Both
  `norm_subgradient_zero_counterexample` and `norm_subgradient_real_counterexample` witness this
  boundary case at `x = 0`.
-/

@[expose] public section

noncomputable section

open Set

namespace Papers.arxiv_2404_04454

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Smoothness and Lipschitz gradients -/

/-- A function `L : E → ℝ` has `H`-Lipschitz gradient with respect to the norm on `E` when `L`
is Fréchet differentiable everywhere and `‖fderiv ℝ L x - fderiv ℝ L y‖ ≤ H * ‖x - y‖` for all
`x, y : E`. -/
def HasLipschitzGradWrt (H : ℝ) (L : E → ℝ) : Prop :=
  Differentiable ℝ L ∧ ∀ x y : E, ‖fderiv ℝ L x - fderiv ℝ L y‖ ≤ H * ‖x - y‖

/-- Defining equivalence for `HasLipschitzGradWrt`. -/
theorem hasLipschitzGradWrt_def (H : ℝ) (L : E → ℝ) :
    HasLipschitzGradWrt H L ↔
      Differentiable ℝ L ∧ ∀ x y : E, ‖fderiv ℝ L x - fderiv ℝ L y‖ ≤ H * ‖x - y‖ :=
  Iff.rfl

/-- Characterization of `HasLipschitzGradWrt` in terms of global Fréchet differentiability and
Lipschitz continuity of `fderiv ℝ L`. -/
@[simp, grind =]
theorem hasLipschitzGradWrt_iff {H : ℝ} {L : E → ℝ} :
    HasLipschitzGradWrt H L ↔
      Differentiable ℝ L ∧ ∀ x y : E, ‖fderiv ℝ L x - fderiv ℝ L y‖ ≤ H * ‖x - y‖ :=
  Iff.rfl

/-- Global Fréchet differentiability extracted from `HasLipschitzGradWrt`. -/
theorem HasLipschitzGradWrt.differentiable {H : ℝ} {L : E → ℝ} (hL : HasLipschitzGradWrt H L) :
    Differentiable ℝ L :=
  hL.1

/-- Lipschitz bound on `fderiv ℝ L` extracted from `HasLipschitzGradWrt`. -/
theorem HasLipschitzGradWrt.norm_fderiv_sub_le {H : ℝ} {L : E → ℝ}
    (hL : HasLipschitzGradWrt H L) (x y : E) :
    ‖fderiv ℝ L x - fderiv ℝ L y‖ ≤ H * ‖x - y‖ :=
  hL.2 x y

/-- Monotonicity of `HasLipschitzGradWrt` in the Lipschitz constant `H`. -/
theorem HasLipschitzGradWrt.mono {H H' : ℝ} {L : E → ℝ} (hL : HasLipschitzGradWrt H L)
    (hHH' : H ≤ H') : HasLipschitzGradWrt H' L :=
  ⟨hL.1, fun x y ↦ (hL.2 x y).trans (mul_le_mul_of_nonneg_right hHH' (norm_nonneg _))⟩

/-- Quadratic descent upper bound for a function with `H`-Lipschitz gradient:
`L x ≤ L y + fderiv ℝ L y (x - y) + H / 2 * ‖x - y‖ ^ 2`. -/
theorem HasLipschitzGradWrt.le_add_fderiv_add_div_two {H : ℝ} {L : E → ℝ}
    (hL : HasLipschitzGradWrt H L) (x y : E) :
    L x ≤ L y + fderiv ℝ L y (x - y) + H / 2 * ‖x - y‖ ^ 2 :=
  _root_.le_add_fderiv_add_div_two convex_univ
    (fun z _ ↦ (hL.1 z).hasFDerivAt.hasFDerivWithinAt)
    (fun u _ v _ ↦ hL.2 u v) (mem_univ x) (mem_univ y)

/-- Two-sided quadratic Taylor error bound for a function with `H`-Lipschitz gradient. -/
theorem HasLipschitzGradWrt.abs_sub_sub_fderiv_le {H : ℝ} {L : E → ℝ}
    (hL : HasLipschitzGradWrt H L) (x y : E) :
    |L x - L y - fderiv ℝ L y (x - y)| ≤ H / 2 * ‖x - y‖ ^ 2 :=
  _root_.abs_sub_sub_fderiv_le_of_norm_sub_le convex_univ
    (fun z _ ↦ (hL.1 z).hasFDerivAt.hasFDerivWithinAt)
    (fun u _ v _ ↦ hL.2 u v) (mem_univ x) (mem_univ y)

/-- Continuity of the Fréchet derivative `fderiv ℝ L : E → StrongDual ℝ E` under
`HasLipschitzGradWrt`. -/
theorem HasLipschitzGradWrt.continuous_fderiv {H : ℝ} {L : E → ℝ}
    (hL : HasLipschitzGradWrt H L) : Continuous (fderiv ℝ L) := by
  have hlip : LipschitzWith (max H 0).toNNReal (fderiv ℝ L) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (le_max_right H 0)]
    exact (hL.2 x y).trans (mul_le_mul_of_nonneg_right (le_max_left H 0) (norm_nonneg _))
  exact hlip.continuous

/-- On any nontrivial normed space, a Lipschitz gradient constant is nonnegative. -/
theorem HasLipschitzGradWrt.nonneg [Nontrivial E] {H : ℝ} {L : E → ℝ}
    (hL : HasLipschitzGradWrt H L) : 0 ≤ H := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne E
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hle : 0 ≤ H * ‖x - y‖ := (norm_nonneg _).trans (hL.2 x y)
  exact nonneg_of_mul_nonneg_left hle hpos

/-- The smoothness constant of `L : E → ℝ`, defined as the infimum of all positive `H` such that
`L` has `H`-Lipschitz gradient (`0` if no such `H` exists). -/
def smoothnessConst (L : E → ℝ) : ℝ :=
  sInf {H : ℝ | 0 < H ∧ HasLipschitzGradWrt H L}

/-- Defining formula for `smoothnessConst`. -/
theorem smoothnessConst_def (L : E → ℝ) :
    smoothnessConst L = sInf {H : ℝ | 0 < H ∧ HasLipschitzGradWrt H L} :=
  rfl

/-- The smoothness constant `smoothnessConst L` is always nonnegative. -/
theorem smoothnessConst_nonneg (L : E → ℝ) : 0 ≤ smoothnessConst L :=
  Real.sInf_nonneg fun _ hH ↦ hH.1.le

/-- Any positive Lipschitz gradient constant `H` upper-bounds `smoothnessConst L`. -/
theorem smoothnessConst_le {H : ℝ} {L : E → ℝ} (hH : 0 < H) (hL : HasLipschitzGradWrt H L) :
    smoothnessConst L ≤ H :=
  csInf_le ⟨0, fun _ hh ↦ hh.1.le⟩ ⟨hH, hL⟩

/-- A lower bound valid for every positive Lipschitz gradient constant `H` bounds
`smoothnessConst L` from below when the set of positive constants is nonempty. -/
theorem le_smoothnessConst_of_forall {c : ℝ} {L : E → ℝ}
    (hne : {H : ℝ | 0 < H ∧ HasLipschitzGradWrt H L}.Nonempty)
    (hc : ∀ H : ℝ, 0 < H → HasLipschitzGradWrt H L → c ≤ H) :
    c ≤ smoothnessConst L :=
  le_csInf hne fun H hH ↦ hc H hH.1 hH.2

/-- If `L` has `H`-Lipschitz gradient for some `H`, then `L` also has
`(smoothnessConst L)`-Lipschitz gradient. -/
theorem HasLipschitzGradWrt.smoothnessConst {H : ℝ} {L : E → ℝ}
    (hL : HasLipschitzGradWrt H L) : HasLipschitzGradWrt (smoothnessConst L) L := by
  refine ⟨hL.1, fun x y ↦ ?_⟩
  by_cases hxy : x = y
  · simp [hxy]
  · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hne : {H' : ℝ | 0 < H' ∧ HasLipschitzGradWrt H' L}.Nonempty :=
      ⟨max H 1, lt_of_lt_of_le zero_lt_one (le_max_right H 1), hL.mono (le_max_left H 1)⟩
    have hdiv :
        ‖fderiv ℝ L x - fderiv ℝ L y‖ / ‖x - y‖ ≤
          Papers.arxiv_2404_04454.smoothnessConst L := by
      refine le_smoothnessConst_of_forall hne fun H' _ hH' ↦ ?_
      exact (div_le_iff₀ hpos).mpr (hH'.2 x y)
    exact (div_le_iff₀ hpos).mp hdiv

/-- Whenever the set of positive Lipschitz gradient constants for `L` is nonempty, `L` has
`(smoothnessConst L)`-Lipschitz gradient. -/
theorem hasLipschitzGradWrt_smoothnessConst_of_nonempty {L : E → ℝ}
    (hne : {H : ℝ | 0 < H ∧ HasLipschitzGradWrt H L}.Nonempty) :
    HasLipschitzGradWrt (smoothnessConst L) L := by
  obtain ⟨_, _, hL⟩ := hne
  exact hL.smoothnessConst

/-! ### Subdifferentials of differentiable convex functions -/

/-- Any subgradient of a Fréchet differentiable function `L : E → ℝ` at `x` equals
`fderiv ℝ L x`. -/
theorem eq_fderiv_of_mem_subdifferential {L : E → ℝ} {x : E} {xStar : StrongDual ℝ E}
    (hdiff : DifferentiableAt ℝ L x)
    (hsub : xStar ∈ TauCeti.subdifferential (TauCeti.strongDualPairing (E := E))
      (fun z ↦ (L z : EReal)) x) :
    xStar = fderiv ℝ L x := by
  rw [TauCeti.mem_subdifferential_coe_iff] at hsub
  ext v
  let g : ℝ → ℝ := fun t ↦ L (x + t • v) - L x - t * xStar v
  have hpath : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hfx : HasFDerivAt L (fderiv ℝ L x) (x + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hdiff.hasFDerivAt
  have hLderiv : HasDerivAt (L ∘ fun t : ℝ ↦ x + t • v) (fderiv ℝ L x v) 0 :=
    hfx.comp_hasDerivAt (0 : ℝ) hpath
  have hlin : HasDerivAt (fun t : ℝ ↦ t * xStar v) (xStar v) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (xStar v)
  have hgderiv : HasDerivAt g (fderiv ℝ L x v - xStar v) 0 :=
    (hLderiv.sub_const (L x)).sub hlin
  have hgmin : IsLocalMin g 0 := by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    have ht := hsub (x + t • v)
    rw [TauCeti.strongDualPairing_apply] at ht
    simp only [add_sub_cancel_left, map_smul, smul_eq_mul] at ht
    simp only [g, zero_smul, add_zero, sub_self, zero_mul]
    linarith
  have hzero : fderiv ℝ L x v - xStar v = 0 := hgmin.hasDerivAt_eq_zero hgderiv
  linarith

/-- For a convex function `L : E → ℝ` that is Fréchet differentiable on `E`, the subdifferential
of `L` at `x` consists solely of `fderiv ℝ L x`. -/
theorem mem_subdifferential_coe_iff_eq_fderiv_of_convexOn {L : E → ℝ}
    (hconv : ConvexOn ℝ univ L) (hdiff : Differentiable ℝ L) (x : E)
    (xStar : StrongDual ℝ E) :
    xStar ∈ TauCeti.subdifferential (TauCeti.strongDualPairing (E := E))
      (fun z ↦ (L z : EReal)) x ↔ xStar = fderiv ℝ L x := by
  constructor
  · exact eq_fderiv_of_mem_subdifferential (hdiff x)
  · rintro rfl
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro z
    have htan := (convexOn_iff_tangent_le_of_hasFDerivWithinAt convex_univ
      (fun w _ ↦ (hdiff w).hasFDerivAt.hasFDerivWithinAt)).mp hconv
    simpa using htan z (mem_univ z) x (mem_univ x)

/-- The subdifferential of a globally Fréchet differentiable convex function `L : E → ℝ` at `x`
is the singleton `{fderiv ℝ L x}`. -/
theorem subdifferential_coe_eq_singleton_of_convexOn {L : E → ℝ}
    (hconv : ConvexOn ℝ univ L) (hdiff : Differentiable ℝ L) (x : E) :
    TauCeti.subdifferential (TauCeti.strongDualPairing (E := E)) (fun z ↦ (L z : EReal)) x =
      {fderiv ℝ L x} := by
  ext xStar
  exact mem_subdifferential_coe_iff_eq_fderiv_of_convexOn hconv hdiff x xStar

/-! ### Subdifferential of the norm and dual norm -/

/-- The convex subdifferential of the norm `z ↦ ‖z‖` at `x : E`, as a subset of
`StrongDual ℝ E`. -/
def normSubdifferential (x : E) : Set (StrongDual ℝ E) :=
  TauCeti.subdifferential (TauCeti.strongDualPairing (E := E)) (fun z ↦ (‖z‖ : EReal)) x

/-- Defining formula for `normSubdifferential`. -/
theorem normSubdifferential_def (x : E) :
    normSubdifferential x =
      TauCeti.subdifferential (TauCeti.strongDualPairing (E := E)) (fun z ↦ (‖z‖ : EReal)) x :=
  rfl

/-- Exact characterization of the norm subdifferential at `x : E` (including `x = 0`):
`xStar ∈ normSubdifferential x ↔ ‖xStar‖ ≤ 1 ∧ xStar x = ‖x‖`. -/
@[simp, grind =]
theorem mem_normSubdifferential_iff {x : E} {xStar : StrongDual ℝ E} :
    xStar ∈ normSubdifferential x ↔ ‖xStar‖ ≤ 1 ∧ xStar x = ‖x‖ := by
  rw [normSubdifferential_def, TauCeti.mem_subdifferential_coe_iff]
  constructor
  · intro h
    have h0 := h 0
    have h2 := h ((2 : ℝ) • x)
    rw [TauCeti.strongDualPairing_apply] at h0 h2
    simp only [zero_sub, map_neg, norm_zero] at h0
    have h2sub : (2 : ℝ) • x - x = x := by module
    simp only [h2sub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h2
    have heq : xStar x = ‖x‖ := by linarith
    refine ⟨ContinuousLinearMap.opNorm_le_bound xStar zero_le_one fun w ↦ ?_, heq⟩
    have hw1 := h (x + w)
    have hw2 := h (x - w)
    rw [TauCeti.strongDualPairing_apply] at hw1 hw2
    simp only [add_sub_cancel_left] at hw1
    have hsub : x - w - x = -w := by abel
    simp only [hsub, map_neg] at hw2
    have hupper : xStar w ≤ ‖w‖ := by
      have htri : ‖x + w‖ ≤ ‖x‖ + ‖w‖ := norm_add_le x w
      linarith
    have hlower : -xStar w ≤ ‖w‖ := by
      have htri : ‖x - w‖ ≤ ‖x‖ + ‖w‖ := norm_sub_le x w
      linarith
    rw [Real.norm_eq_abs, one_mul]
    exact abs_le.mpr ⟨by linarith, hupper⟩
  · rintro ⟨hnorm, heq⟩ z
    rw [TauCeti.strongDualPairing_apply, map_sub]
    have hle : xStar z ≤ ‖z‖ := by
      calc
        xStar z ≤ |xStar z| := le_abs_self _
        _ = ‖xStar z‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖xStar‖ * ‖z‖ := xStar.le_opNorm z
        _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg z)
        _ = ‖z‖ := one_mul _
    linarith

/-- Specialization of `mem_normSubdifferential_iff` away from the origin: for `x ≠ 0`,
`xStar ∈ normSubdifferential x` iff `‖xStar‖ = 1` and `xStar x = ‖x‖`. -/
theorem mem_normSubdifferential_iff_norm_eq_one_of_ne_zero {x : E} (hx : x ≠ 0)
    {xStar : StrongDual ℝ E} :
    xStar ∈ normSubdifferential x ↔ ‖xStar‖ = 1 ∧ xStar x = ‖x‖ := by
  rw [mem_normSubdifferential_iff]
  constructor
  · rintro ⟨hnorm, heq⟩
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have h1 : 1 * ‖x‖ ≤ ‖xStar‖ * ‖x‖ := by
      calc
        1 * ‖x‖ = ‖x‖ := one_mul _
        _ = xStar x := heq.symm
        _ ≤ |xStar x| := le_abs_self _
        _ = ‖xStar x‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖xStar‖ * ‖x‖ := xStar.le_opNorm x
    exact ⟨le_antisymm hnorm (le_of_mul_le_mul_right h1 hpos), heq⟩
  · rintro ⟨hnorm, heq⟩
    exact ⟨hnorm.le, heq⟩

/-- Witness showing that at `x = 0`, the zero functional belongs to `normSubdifferential 0` even
though `‖(0 : StrongDual ℝ E)‖ ≠ 1`. -/
theorem norm_subgradient_zero_counterexample :
    (0 : StrongDual ℝ E) ∈ normSubdifferential (0 : E) ∧ ‖(0 : StrongDual ℝ E)‖ ≠ 1 := by
  simp

/-- Concrete real witness disproving the `‖xStar‖ = 1` equality condition in the norm
subdifferential at `x = 0`. -/
theorem norm_subgradient_real_counterexample :
    ∃ (x : ℝ) (xStar : StrongDual ℝ ℝ), xStar ∈ normSubdifferential x ∧ ‖xStar‖ ≠ 1 :=
  ⟨0, 0, norm_subgradient_zero_counterexample⟩

/-- The subdifferential of the dual norm `ψ ↦ ‖ψ‖` on `StrongDual ℝ E`, viewed as a subset of
`E` via `topDualPairing ℝ E`. -/
def dualNormSubdifferential (φ : StrongDual ℝ E) : Set E :=
  TauCeti.subdifferential (topDualPairing ℝ E) (fun ψ : StrongDual ℝ E ↦ (‖ψ‖ : EReal)) φ

/-- Defining formula for `dualNormSubdifferential`. -/
theorem dualNormSubdifferential_def (φ : StrongDual ℝ E) :
    dualNormSubdifferential φ =
      TauCeti.subdifferential (topDualPairing ℝ E) (fun ψ : StrongDual ℝ E ↦ (‖ψ‖ : EReal)) φ :=
  rfl

/-- Characterization of `dualNormSubdifferential φ` in any real normed space `E`:
`v ∈ dualNormSubdifferential φ ↔ ‖v‖ ≤ 1 ∧ φ v = ‖φ‖`. -/
@[simp, grind =]
theorem mem_dualNormSubdifferential_iff {φ : StrongDual ℝ E} {v : E} :
    v ∈ dualNormSubdifferential φ ↔ ‖v‖ ≤ 1 ∧ φ v = ‖φ‖ := by
  rw [dualNormSubdifferential_def, TauCeti.mem_subdifferential_coe_iff]
  constructor
  · intro h
    have h0 := h 0
    have h2 := h ((2 : ℝ) • φ)
    simp only [topDualPairing_apply, zero_sub, neg_apply, norm_zero] at h0
    have h2sub : (2 : ℝ) • φ - φ = φ := by module
    simp only [topDualPairing_apply, h2sub, norm_smul, Real.norm_of_nonneg
      (by norm_num : (0 : ℝ) ≤ 2)] at h2
    have heq : φ v = ‖φ‖ := by linarith
    refine ⟨NormedSpace.norm_le_dual_bound ℝ v zero_le_one fun ψ ↦ ?_, heq⟩
    have h1 := h (φ + ψ)
    have hneg := h (φ - ψ)
    simp only [topDualPairing_apply, add_sub_cancel_left] at h1
    have hsub : φ - ψ - φ = -ψ := by abel
    simp only [topDualPairing_apply, hsub, neg_apply] at hneg
    have hupper : ψ v ≤ ‖ψ‖ := by
      have htri : ‖φ + ψ‖ ≤ ‖φ‖ + ‖ψ‖ := norm_add_le φ ψ
      linarith
    have hlower : -ψ v ≤ ‖ψ‖ := by
      have htri : ‖φ - ψ‖ ≤ ‖φ‖ + ‖ψ‖ := norm_sub_le φ ψ
      linarith
    rw [Real.norm_eq_abs, one_mul]
    exact abs_le.mpr ⟨by linarith, hupper⟩
  · rintro ⟨hnorm, heq⟩ ψ
    simp only [topDualPairing_apply, sub_apply]
    have hle : ψ v ≤ ‖ψ‖ := by
      calc
        ψ v ≤ |ψ v| := le_abs_self _
        _ = ‖ψ v‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖ψ‖ * ‖v‖ := ψ.le_opNorm v
        _ ≤ ‖ψ‖ * 1 := mul_le_mul_of_nonneg_left hnorm (norm_nonneg ψ)
        _ = ‖ψ‖ := mul_one _
    linarith

/-- The subdifferential of the dual norm `ψ ↦ ‖ψ‖` on `StrongDual ℝ E`, viewed as a subset of
the bidual `StrongDual ℝ (StrongDual ℝ E)`. -/
def bidualNormSubdifferential (φ : StrongDual ℝ E) :
    Set (StrongDual ℝ (StrongDual ℝ E)) :=
  TauCeti.subdifferential (TauCeti.strongDualPairing (E := StrongDual ℝ E))
    (fun ψ : StrongDual ℝ E ↦ (‖ψ‖ : EReal)) φ

/-- Defining formula for `bidualNormSubdifferential`. -/
theorem bidualNormSubdifferential_def (φ : StrongDual ℝ E) :
    bidualNormSubdifferential φ =
      TauCeti.subdifferential (TauCeti.strongDualPairing (E := StrongDual ℝ E))
        (fun ψ : StrongDual ℝ E ↦ (‖ψ‖ : EReal)) φ :=
  rfl

/-- Norm characterization of `bidualNormSubdifferential φ`. -/
@[simp, grind =]
theorem mem_bidualNormSubdifferential_iff_norm {φ : StrongDual ℝ E}
    {Φ : StrongDual ℝ (StrongDual ℝ E)} :
    Φ ∈ bidualNormSubdifferential φ ↔ ‖Φ‖ ≤ 1 ∧ Φ φ = ‖φ‖ :=
  mem_normSubdifferential_iff

/-- Canonical embedding compatibility between `dualNormSubdifferential` and
`bidualNormSubdifferential` for any real normed space `E`. -/
theorem inclusionInDoubleDualLi_mem_bidualNormSubdifferential_iff {φ : StrongDual ℝ E} {v : E} :
    NormedSpace.inclusionInDoubleDualLi (E := E) ℝ v ∈ bidualNormSubdifferential φ ↔
      v ∈ dualNormSubdifferential φ := by
  have hev : (NormedSpace.inclusionInDoubleDualLi (E := E) ℝ v) φ = φ v := rfl
  simp [hev]

/-- In any finite-dimensional real normed space `E`, the canonical isometric embedding
`NormedSpace.inclusionInDoubleDualLi (E := E) ℝ` into the double strong dual is surjective. -/
theorem surjective_inclusionInDoubleDualLi [FiniteDimensional ℝ E] :
    Function.Surjective (NormedSpace.inclusionInDoubleDualLi (E := E) ℝ) := by
  intro Φ
  let toDual : Module.Dual ℝ E ≃ₗ[ℝ] StrongDual ℝ E := LinearMap.toContinuousLinearMap
  let ψ : Module.Dual ℝ (Module.Dual ℝ E) := Φ.toLinearMap.comp toDual.toLinearMap
  obtain ⟨v, hv⟩ := (Module.bijective_dual_eval ℝ E).2 ψ
  refine ⟨v, ContinuousLinearMap.ext fun g ↦ ?_⟩
  have h1 : (NormedSpace.inclusionInDoubleDualLi (E := E) ℝ v) g = g.toLinearMap v := rfl
  have h2 : g.toLinearMap v = (Module.Dual.eval ℝ E v) g.toLinearMap := rfl
  have hg : toDual g.toLinearMap = g := by
    ext y
    rfl
  rw [h1, h2, hv]
  exact congrArg Φ hg

/-- Identification of `bidualNormSubdifferential φ` with `dualNormSubdifferential φ` via
`NormedSpace.inclusionInDoubleDualLi (E := E) ℝ` when `E` is finite-dimensional. -/
theorem mem_bidualNormSubdifferential_iff [FiniteDimensional ℝ E] {φ : StrongDual ℝ E}
    {Φ : StrongDual ℝ (StrongDual ℝ E)} :
    Φ ∈ bidualNormSubdifferential φ ↔
      ∃ v ∈ dualNormSubdifferential φ, NormedSpace.inclusionInDoubleDualLi (E := E) ℝ v = Φ := by
  constructor
  · intro hΦ
    obtain ⟨v, rfl⟩ := surjective_inclusionInDoubleDualLi Φ
    exact ⟨v, inclusionInDoubleDualLi_mem_bidualNormSubdifferential_iff.mp hΦ, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact inclusionInDoubleDualLi_mem_bidualNormSubdifferential_iff.mpr hv

/-- Image identification `bidualNormSubdifferential φ = inclusionInDoubleDualLi ''
dualNormSubdifferential φ` in finite-dimensional real normed spaces. -/
theorem bidualNormSubdifferential_eq_image [FiniteDimensional ℝ E] (φ : StrongDual ℝ E) :
    bidualNormSubdifferential φ =
      NormedSpace.inclusionInDoubleDualLi (E := E) ℝ '' dualNormSubdifferential φ := by
  ext Φ
  exact mem_bidualNormSubdifferential_iff

/-! ### Steepest descent directions and normalized steepest descent with weight decay -/

/-- A vector `v : E` is a *steepest descent direction* for `L : E → ℝ` at `x : E` when `‖v‖ = 1`
and `v` minimizes the directional linear functional `fderiv ℝ L x` over the closed unit ball. -/
def IsSteepestDescentDir (L : E → ℝ) (x v : E) : Prop :=
  ‖v‖ = 1 ∧ ∀ v' : E, ‖v'‖ ≤ 1 → fderiv ℝ L x v ≤ fderiv ℝ L x v'

/-- Defining equivalence for `IsSteepestDescentDir`. -/
theorem isSteepestDescentDir_def (L : E → ℝ) (x v : E) :
    IsSteepestDescentDir L x v ↔
      ‖v‖ = 1 ∧ ∀ v' : E, ‖v'‖ ≤ 1 → fderiv ℝ L x v ≤ fderiv ℝ L x v' :=
  Iff.rfl

/-- Characterization of `IsSteepestDescentDir`. -/
@[simp, grind =]
theorem isSteepestDescentDir_iff {L : E → ℝ} {x v : E} :
    IsSteepestDescentDir L x v ↔
      ‖v‖ = 1 ∧ ∀ v' : E, ‖v'‖ ≤ 1 → fderiv ℝ L x v ≤ fderiv ℝ L x v' :=
  Iff.rfl

/-- Unit norm of a steepest descent direction. -/
theorem IsSteepestDescentDir.norm_eq_one {L : E → ℝ} {x v : E}
    (hv : IsSteepestDescentDir L x v) : ‖v‖ = 1 :=
  hv.1

/-- Variational optimality of a steepest descent direction on the closed unit ball. -/
theorem IsSteepestDescentDir.apply_le {L : E → ℝ} {x v : E}
    (hv : IsSteepestDescentDir L x v) {v' : E} (hv' : ‖v'‖ ≤ 1) :
    fderiv ℝ L x v ≤ fderiv ℝ L x v' :=
  hv.2 v' hv'

/-- Every steepest descent direction `v` satisfies `fderiv ℝ L x v = -‖fderiv ℝ L x‖`. -/
theorem IsSteepestDescentDir.apply_eq_neg_norm {L : E → ℝ} {x v : E}
    (hv : IsSteepestDescentDir L x v) : fderiv ℝ L x v = -‖fderiv ℝ L x‖ := by
  have hle0 : fderiv ℝ L x v ≤ 0 := by
    simpa using hv.2 0 (by simp)
  have hupper : -fderiv ℝ L x v ≤ ‖fderiv ℝ L x‖ := by
    calc
      -fderiv ℝ L x v = fderiv ℝ L x (-v) := (map_neg _ _).symm
      _ ≤ |fderiv ℝ L x (-v)| := le_abs_self _
      _ = ‖fderiv ℝ L x (-v)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ L x‖ * ‖-v‖ := (fderiv ℝ L x).le_opNorm (-v)
      _ = ‖fderiv ℝ L x‖ := by rw [norm_neg, hv.1, mul_one]
  have hlower : ‖fderiv ℝ L x‖ ≤ -fderiv ℝ L x v := by
    refine ContinuousLinearMap.opNorm_le_bound (fderiv ℝ L x) (by linarith) fun w ↦ ?_
    by_cases hw : w = 0
    · simp [hw]
    · have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      let u : E := ‖w‖⁻¹ • w
      have hu : ‖u‖ ≤ 1 := by
        simp [u, norm_smul, inv_mul_cancel₀ hwpos.ne']
      have hu1 := hv.2 u hu
      have hu2 := hv.2 (-u) (by simpa [norm_neg] using hu)
      simp only [u, map_neg, map_smul, smul_eq_mul] at hu1 hu2
      have habs : |‖w‖⁻¹ * fderiv ℝ L x w| ≤ -fderiv ℝ L x v :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      rw [Real.norm_eq_abs]
      have hmul := mul_le_mul_of_nonneg_right habs hwpos.le
      rw [← abs_of_pos hwpos, ← abs_mul, abs_of_pos hwpos] at hmul
      have hcancel : ‖w‖⁻¹ * fderiv ℝ L x w * ‖w‖ = fderiv ℝ L x w := by
        field_simp [hwpos.ne']
      rwa [hcancel] at hmul
  linarith

/-- Characterization of steepest descent directions via `fderiv ℝ L x v = -‖fderiv ℝ L x‖`. -/
theorem isSteepestDescentDir_iff_apply_eq_neg_norm {L : E → ℝ} {x v : E} :
    IsSteepestDescentDir L x v ↔ ‖v‖ = 1 ∧ fderiv ℝ L x v = -‖fderiv ℝ L x‖ := by
  constructor
  · intro hv
    exact ⟨hv.norm_eq_one, hv.apply_eq_neg_norm⟩
  · rintro ⟨hvnorm, heq⟩
    refine ⟨hvnorm, fun v' hv' ↦ ?_⟩
    have hle : -fderiv ℝ L x v' ≤ ‖fderiv ℝ L x‖ := by
      calc
        -fderiv ℝ L x v' = fderiv ℝ L x (-v') := (map_neg _ _).symm
        _ ≤ |fderiv ℝ L x (-v')| := le_abs_self _
        _ = ‖fderiv ℝ L x (-v')‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ L x‖ * ‖-v'‖ := (fderiv ℝ L x).le_opNorm (-v')
        _ ≤ ‖fderiv ℝ L x‖ * 1 := by
          rw [norm_neg]
          exact mul_le_mul_of_nonneg_left hv' (norm_nonneg _)
        _ = ‖fderiv ℝ L x‖ := mul_one _
    linarith

/-- Existence of a steepest descent direction in any nontrivial finite-dimensional real normed
space `E`. -/
theorem exists_isSteepestDescentDir [FiniteDimensional ℝ E] [Nontrivial E]
    (L : E → ℝ) (x : E) :
    ∃ v : E, IsSteepestDescentDir L x v := by
  obtain ⟨y, hy⟩ := exists_ne (0 : E)
  have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hsne : (Metric.sphere (0 : E) 1).Nonempty := by
    refine ⟨‖y‖⁻¹ • y, ?_⟩
    simp [norm_smul, inv_mul_cancel₀ hypos.ne']
  have hcomp : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere (0 : E) 1
  obtain ⟨v, hv_mem, hv_min⟩ :=
    hcomp.exists_isMinOn hsne (fderiv ℝ L x).continuous.continuousOn
  have hv_norm : ‖v‖ = 1 := by simpa using hv_mem
  have hv_neg : -v ∈ Metric.sphere (0 : E) 1 := by
    simp [norm_neg, hv_norm]
  have hv_nonpos : fderiv ℝ L x v ≤ 0 := by
    have h : fderiv ℝ L x v ≤ fderiv ℝ L x (-v) := hv_min hv_neg
    rw [map_neg] at h
    linarith
  refine ⟨v, hv_norm, fun v' hv' ↦ ?_⟩
  by_cases hv'0 : v' = 0
  · simpa [hv'0] using hv_nonpos
  · have hv'pos : 0 < ‖v'‖ := norm_pos_iff.mpr hv'0
    let w : E := ‖v'‖⁻¹ • v'
    have hw_mem : w ∈ Metric.sphere (0 : E) 1 := by
      simp [w, norm_smul, inv_mul_cancel₀ hv'pos.ne']
    have hvw : fderiv ℝ L x v ≤ fderiv ℝ L x w := hv_min hw_mem
    dsimp [w] at hvw
    rw [map_smul, smul_eq_mul] at hvw
    by_cases hval : 0 ≤ fderiv ℝ L x v'
    · exact hv_nonpos.trans hval
    · push Not at hval
      have hinv : 1 ≤ ‖v'‖⁻¹ := (one_le_inv₀ hv'pos).mpr hv'
      have hmul : ‖v'‖⁻¹ * fderiv ℝ L x v' ≤ 1 * fderiv ℝ L x v' :=
        mul_le_mul_of_nonpos_right hinv hval.le
      linarith

/-- A vector `Δ : E` is a *normalized steepest update* for a dual functional `φ : StrongDual ℝ E`
when `‖Δ‖ ≤ 1` and `Δ` maximizes `φ` on the closed unit ball `{Δ' | ‖Δ'‖ ≤ 1}`. -/
def IsNormalizedSteepestUpdate (φ : StrongDual ℝ E) (Δ : E) : Prop :=
  ‖Δ‖ ≤ 1 ∧ ∀ Δ' : E, ‖Δ'‖ ≤ 1 → φ Δ' ≤ φ Δ

/-- Defining equivalence for `IsNormalizedSteepestUpdate`. -/
theorem isNormalizedSteepestUpdate_def (φ : StrongDual ℝ E) (Δ : E) :
    IsNormalizedSteepestUpdate φ Δ ↔ ‖Δ‖ ≤ 1 ∧ ∀ Δ' : E, ‖Δ'‖ ≤ 1 → φ Δ' ≤ φ Δ :=
  Iff.rfl

/-- Characterization of `IsNormalizedSteepestUpdate`. -/
@[simp, grind =]
theorem isNormalizedSteepestUpdate_iff {φ : StrongDual ℝ E} {Δ : E} :
    IsNormalizedSteepestUpdate φ Δ ↔ ‖Δ‖ ≤ 1 ∧ ∀ Δ' : E, ‖Δ'‖ ≤ 1 → φ Δ' ≤ φ Δ :=
  Iff.rfl

/-- Unit-ball bound of a normalized steepest update. -/
theorem IsNormalizedSteepestUpdate.norm_le_one {φ : StrongDual ℝ E} {Δ : E}
    (hΔ : IsNormalizedSteepestUpdate φ Δ) : ‖Δ‖ ≤ 1 :=
  hΔ.1

/-- Variational optimality of a normalized steepest update on the closed unit ball. -/
theorem IsNormalizedSteepestUpdate.apply_ge {φ : StrongDual ℝ E} {Δ : E}
    (hΔ : IsNormalizedSteepestUpdate φ Δ) {Δ' : E} (hΔ' : ‖Δ'‖ ≤ 1) : φ Δ' ≤ φ Δ :=
  hΔ.2 Δ' hΔ'

/-- Characterization of `IsNormalizedSteepestUpdate φ Δ` as `‖Δ‖ ≤ 1 ∧ φ Δ = ‖φ‖`. -/
theorem isNormalizedSteepestUpdate_iff_apply_eq_norm {φ : StrongDual ℝ E} {Δ : E} :
    IsNormalizedSteepestUpdate φ Δ ↔ ‖Δ‖ ≤ 1 ∧ φ Δ = ‖φ‖ := by
  constructor
  · rintro ⟨hΔ, hmax⟩
    refine ⟨hΔ, le_antisymm ?_ ?_⟩
    · calc
        φ Δ ≤ |φ Δ| := le_abs_self _
        _ = ‖φ Δ‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖φ‖ * ‖Δ‖ := φ.le_opNorm Δ
        _ ≤ ‖φ‖ * 1 := mul_le_mul_of_nonneg_left hΔ (norm_nonneg _)
        _ = ‖φ‖ := mul_one _
    · have h0 : 0 ≤ φ Δ := by simpa using hmax 0 (by simp)
      refine ContinuousLinearMap.opNorm_le_bound φ h0 fun w ↦ ?_
      by_cases hw : w = 0
      · simp [hw]
      · have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
        let u : E := ‖w‖⁻¹ • w
        have hu : ‖u‖ ≤ 1 := by
          simp [u, norm_smul, inv_mul_cancel₀ hwpos.ne']
        have hu1 := hmax u hu
        have hu2 := hmax (-u) (by simpa [norm_neg] using hu)
        simp only [u, map_neg, map_smul, smul_eq_mul] at hu1 hu2
        have habs : |‖w‖⁻¹ * φ w| ≤ φ Δ := abs_le.mpr ⟨by linarith, hu1⟩
        rw [Real.norm_eq_abs]
        have hmul := mul_le_mul_of_nonneg_right habs hwpos.le
        rw [← abs_of_pos hwpos, ← abs_mul, abs_of_pos hwpos] at hmul
        have hcancel : ‖w‖⁻¹ * φ w * ‖w‖ = φ w := by field_simp [hwpos.ne']
        rwa [hcancel] at hmul
  · rintro ⟨hΔ, heq⟩
    refine ⟨hΔ, fun Δ' hΔ' ↦ ?_⟩
    calc
      φ Δ' ≤ |φ Δ'| := le_abs_self _
      _ = ‖φ Δ'‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖φ‖ * ‖Δ'‖ := φ.le_opNorm Δ'
      _ ≤ ‖φ‖ * 1 := mul_le_mul_of_nonneg_left hΔ' (norm_nonneg _)
      _ = φ Δ := by rw [mul_one, heq]

/-- Every normalized steepest update `Δ` attains the dual norm: `φ Δ = ‖φ‖`. -/
theorem IsNormalizedSteepestUpdate.apply_eq_norm {φ : StrongDual ℝ E} {Δ : E}
    (hΔ : IsNormalizedSteepestUpdate φ Δ) : φ Δ = ‖φ‖ :=
  (isNormalizedSteepestUpdate_iff_apply_eq_norm.mp hΔ).2

/-- When `φ ≠ 0`, every normalized steepest update `Δ` lies on the unit sphere (`‖Δ‖ = 1`). -/
theorem IsNormalizedSteepestUpdate.norm_eq_one_of_ne_zero {φ : StrongDual ℝ E} (hφ : φ ≠ 0)
    {Δ : E} (hΔ : IsNormalizedSteepestUpdate φ Δ) : ‖Δ‖ = 1 := by
  have hpos : 0 < ‖φ‖ := norm_pos_iff.mpr hφ
  have hle : ‖φ‖ * 1 ≤ ‖φ‖ * ‖Δ‖ := by
    calc
      ‖φ‖ * 1 = φ Δ := by rw [mul_one, hΔ.apply_eq_norm]
      _ ≤ |φ Δ| := le_abs_self _
      _ = ‖φ Δ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖φ‖ * ‖Δ‖ := φ.le_opNorm Δ
  exact le_antisymm hΔ.norm_le_one (le_of_mul_le_mul_left hle hpos)

/-- Characterization of normalized steepest updates as subgradients of the dual norm. -/
theorem isNormalizedSteepestUpdate_iff_mem_dualNormSubdifferential {φ : StrongDual ℝ E}
    {Δ : E} :
    IsNormalizedSteepestUpdate φ Δ ↔ Δ ∈ dualNormSubdifferential φ := by
  rw [isNormalizedSteepestUpdate_iff_apply_eq_norm, mem_dualNormSubdifferential_iff]

/-- Set-level identification of the normalized steepest update argmax with
`dualNormSubdifferential (fderiv ℝ L x)`. -/
theorem setOf_isNormalizedSteepestUpdate_eq_dualNormSubdifferential (L : E → ℝ) (x : E) :
    {Δ : E | IsNormalizedSteepestUpdate (fderiv ℝ L x) Δ} =
      dualNormSubdifferential (fderiv ℝ L x) := by
  ext Δ
  exact isNormalizedSteepestUpdate_iff_mem_dualNormSubdifferential

/-- When `‖Δ‖ = 1`, `Δ` is a normalized steepest update for `fderiv ℝ L x` if and only if `-Δ` is
a steepest descent direction for `L` at `x`. -/
theorem isNormalizedSteepestUpdate_iff_neg_steepestDescentDir {L : E → ℝ} {x Δ : E}
    (hΔ : ‖Δ‖ = 1) :
    IsNormalizedSteepestUpdate (fderiv ℝ L x) Δ ↔ IsSteepestDescentDir L x (-Δ) := by
  rw [isNormalizedSteepestUpdate_iff_apply_eq_norm, isSteepestDescentDir_iff_apply_eq_neg_norm]
  simp only [norm_neg, hΔ, le_refl, true_and, map_neg]
  exact neg_inj.symm

/-- Existence of a normalized steepest update for any `φ : StrongDual ℝ E` when `E` is
finite-dimensional. -/
theorem exists_isNormalizedSteepestUpdate [FiniteDimensional ℝ E] (φ : StrongDual ℝ E) :
    ∃ Δ : E, IsNormalizedSteepestUpdate φ Δ := by
  have hcomp : IsCompact (Metric.closedBall (0 : E) 1) := isCompact_closedBall (0 : E) 1
  have hne : (Metric.closedBall (0 : E) 1).Nonempty := ⟨0, by simp⟩
  obtain ⟨Δ, hΔ_mem, hΔ_max⟩ := hcomp.exists_isMaxOn hne φ.continuous.continuousOn
  refine ⟨Δ, by simpa [Metric.mem_closedBall, dist_zero_right] using hΔ_mem, fun Δ' hΔ' ↦ ?_⟩
  exact hΔ_max (by simpa [Metric.mem_closedBall, dist_zero_right] using hΔ')

/-- Single step of normalized steepest descent with decoupled weight decay (`NSD-WD`):
`Δ` is a normalized steepest update for `fderiv ℝ L xPrev` and
`xNext = (1 - lam * η) • xPrev - η • Δ`. -/
def IsNsdWdStep (L : E → ℝ) (lam η : ℝ) (xPrev Δ xNext : E) : Prop :=
  IsNormalizedSteepestUpdate (fderiv ℝ L xPrev) Δ ∧ xNext = (1 - lam * η) • xPrev - η • Δ

/-- Defining equivalence for `IsNsdWdStep`. -/
theorem isNsdWdStep_def (L : E → ℝ) (lam η : ℝ) (xPrev Δ xNext : E) :
    IsNsdWdStep L lam η xPrev Δ xNext ↔
      IsNormalizedSteepestUpdate (fderiv ℝ L xPrev) Δ ∧
        xNext = (1 - lam * η) • xPrev - η • Δ :=
  Iff.rfl

/-- Expanded characterization of `IsNsdWdStep`. -/
@[simp, grind =]
theorem isNsdWdStep_iff {L : E → ℝ} {lam η : ℝ} {xPrev Δ xNext : E} :
    IsNsdWdStep L lam η xPrev Δ xNext ↔
      (‖Δ‖ ≤ 1 ∧ ∀ Δ' : E, ‖Δ'‖ ≤ 1 → fderiv ℝ L xPrev Δ' ≤ fderiv ℝ L xPrev Δ) ∧
        xNext = (1 - lam * η) • xPrev - η • Δ :=
  Iff.rfl

/-- Normalized steepest update property of an `IsNsdWdStep`. -/
theorem IsNsdWdStep.update {L : E → ℝ} {lam η : ℝ} {xPrev Δ xNext : E}
    (h : IsNsdWdStep L lam η xPrev Δ xNext) :
    IsNormalizedSteepestUpdate (fderiv ℝ L xPrev) Δ :=
  h.1

/-- Algebraic iterate transition of an `IsNsdWdStep`. -/
theorem IsNsdWdStep.eq_sub {L : E → ℝ} {lam η : ℝ} {xPrev Δ xNext : E}
    (h : IsNsdWdStep L lam η xPrev Δ xNext) :
    xNext = (1 - lam * η) • xPrev - η • Δ :=
  h.2

/-- Unit-ball norm bound on the update `Δ` in an `IsNsdWdStep`. -/
theorem IsNsdWdStep.norm_le_one {L : E → ℝ} {lam η : ℝ} {xPrev Δ xNext : E}
    (h : IsNsdWdStep L lam η xPrev Δ xNext) : ‖Δ‖ ≤ 1 :=
  h.1.norm_le_one

/-- Dual-norm attainment `fderiv ℝ L xPrev Δ = ‖fderiv ℝ L xPrev‖` in an `IsNsdWdStep`. -/
theorem IsNsdWdStep.apply_eq_norm {L : E → ℝ} {lam η : ℝ} {xPrev Δ xNext : E}
    (h : IsNsdWdStep L lam η xPrev Δ xNext) :
    fderiv ℝ L xPrev Δ = ‖fderiv ℝ L xPrev‖ :=
  h.1.apply_eq_norm

/-- A trajectory `(x, Δ)` satisfies `IsNsdWdSeq L lam η x Δ` when each transition from `x t` to
`x (t + 1)` uses step size `η (t + 1)` and update `Δ (t + 1)` according to `IsNsdWdStep`. -/
def IsNsdWdSeq (L : E → ℝ) (lam : ℝ) (η : ℕ → ℝ) (x Δ : ℕ → E) : Prop :=
  ∀ t : ℕ, IsNsdWdStep L lam (η (t + 1)) (x t) (Δ (t + 1)) (x (t + 1))

/-- Defining equivalence for `IsNsdWdSeq`. -/
theorem isNsdWdSeq_def (L : E → ℝ) (lam : ℝ) (η : ℕ → ℝ) (x Δ : ℕ → E) :
    IsNsdWdSeq L lam η x Δ ↔
      ∀ t : ℕ, IsNsdWdStep L lam (η (t + 1)) (x t) (Δ (t + 1)) (x (t + 1)) :=
  Iff.rfl

/-- Expanded characterization of `IsNsdWdSeq`. -/
@[simp, grind =]
theorem isNsdWdSeq_iff {L : E → ℝ} {lam : ℝ} {η : ℕ → ℝ} {x Δ : ℕ → E} :
    IsNsdWdSeq L lam η x Δ ↔
      ∀ t : ℕ,
        (‖Δ (t + 1)‖ ≤ 1 ∧
          ∀ Δ' : E, ‖Δ'‖ ≤ 1 → fderiv ℝ L (x t) Δ' ≤ fderiv ℝ L (x t) (Δ (t + 1))) ∧
          x (t + 1) = (1 - lam * η (t + 1)) • x t - η (t + 1) • Δ (t + 1) :=
  Iff.rfl

/-- Single-step predicate at index `t` extracted from `IsNsdWdSeq`. -/
theorem IsNsdWdSeq.step_succ {L : E → ℝ} {lam : ℝ} {η : ℕ → ℝ} {x Δ : ℕ → E}
    (h : IsNsdWdSeq L lam η x Δ) (t : ℕ) :
    IsNsdWdStep L lam (η (t + 1)) (x t) (Δ (t + 1)) (x (t + 1)) :=
  h t

/-- Iterate recurrence at step `t` extracted from `IsNsdWdSeq`. -/
theorem IsNsdWdSeq.eq_sub_succ {L : E → ℝ} {lam : ℝ} {η : ℕ → ℝ} {x Δ : ℕ → E}
    (h : IsNsdWdSeq L lam η x Δ) (t : ℕ) :
    x (t + 1) = (1 - lam * η (t + 1)) • x t - η (t + 1) • Δ (t + 1) :=
  (h t).eq_sub

/-- Normalized steepest update property of `Δ (t + 1)` extracted from `IsNsdWdSeq`. -/
theorem IsNsdWdSeq.update_succ {L : E → ℝ} {lam : ℝ} {η : ℕ → ℝ} {x Δ : ℕ → E}
    (h : IsNsdWdSeq L lam η x Δ) (t : ℕ) :
    IsNormalizedSteepestUpdate (fderiv ℝ L (x t)) (Δ (t + 1)) :=
  (h t).update

/-- Unit-ball norm bound `‖Δ (t + 1)‖ ≤ 1` extracted from `IsNsdWdSeq`. -/
theorem IsNsdWdSeq.norm_le_one {L : E → ℝ} {lam : ℝ} {η : ℕ → ℝ} {x Δ : ℕ → E}
    (h : IsNsdWdSeq L lam η x Δ) (t : ℕ) : ‖Δ (t + 1)‖ ≤ 1 :=
  (h t).norm_le_one

/-- Dual-norm attainment `fderiv ℝ L (x t) (Δ (t + 1)) = ‖fderiv ℝ L (x t)‖` extracted from
`IsNsdWdSeq`. -/
theorem IsNsdWdSeq.apply_eq_norm {L : E → ℝ} {lam : ℝ} {η : ℕ → ℝ} {x Δ : ℕ → E}
    (h : IsNsdWdSeq L lam η x Δ) (t : ℕ) :
    fderiv ℝ L (x t) (Δ (t + 1)) = ‖fderiv ℝ L (x t)‖ :=
  (h t).apply_eq_norm

/-- Existence of an `NSD-WD` trajectory from any initial point `x₀` in a finite-dimensional real
normed space `E`. -/
theorem exists_isNsdWdSeq [FiniteDimensional ℝ E] (L : E → ℝ) (lam : ℝ) (η : ℕ → ℝ)
    (x₀ : E) : ∃ x Δ : ℕ → E, x 0 = x₀ ∧ IsNsdWdSeq L lam η x Δ := by
  classical
  let traj : ℕ → E := Nat.rec x₀ fun t prev ↦
    (1 - lam * η (t + 1)) • prev -
      η (t + 1) • Classical.choose (exists_isNormalizedSteepestUpdate (fderiv ℝ L prev))
  let Δseq : ℕ → E
    | 0 => 0
    | t + 1 => Classical.choose (exists_isNormalizedSteepestUpdate (fderiv ℝ L (traj t)))
  exact ⟨traj, Δseq, rfl, fun t ↦
    ⟨Classical.choose_spec (exists_isNormalizedSteepestUpdate (fderiv ℝ L (traj t))), rfl⟩⟩

/-! ### Unnormalized steepest descent with weight decay -/

/-- A vector `d : E` is an *unnormalized steepest update* for `φ : StrongDual ℝ E` when `d`
maximizes `d' ↦ φ d' - (1 / 2) * ‖d'‖ ^ 2` over all `d' : E`. -/
def IsUnnormalizedSteepestUpdate (φ : StrongDual ℝ E) (d : E) : Prop :=
  ∀ d' : E, φ d' - (1 / 2 : ℝ) * ‖d'‖ ^ 2 ≤ φ d - (1 / 2 : ℝ) * ‖d‖ ^ 2

/-- Defining equivalence for `IsUnnormalizedSteepestUpdate`. -/
theorem isUnnormalizedSteepestUpdate_def (φ : StrongDual ℝ E) (d : E) :
    IsUnnormalizedSteepestUpdate φ d ↔
      ∀ d' : E, φ d' - (1 / 2 : ℝ) * ‖d'‖ ^ 2 ≤ φ d - (1 / 2 : ℝ) * ‖d‖ ^ 2 :=
  Iff.rfl

/-- `simp`-normal-form characterization of `IsUnnormalizedSteepestUpdate`. -/
@[simp, grind =]
theorem isUnnormalizedSteepestUpdate_iff {φ : StrongDual ℝ E} {d : E} :
    IsUnnormalizedSteepestUpdate φ d ↔
      ∀ d' : E, φ d' - (2 : ℝ)⁻¹ * ‖d'‖ ^ 2 ≤ φ d - (2 : ℝ)⁻¹ * ‖d‖ ^ 2 := by
  simp only [isUnnormalizedSteepestUpdate_def, one_div]

/-- Variational optimality inequality of an unnormalized steepest update. -/
theorem IsUnnormalizedSteepestUpdate.apply_le {φ : StrongDual ℝ E} {d : E}
    (hd : IsUnnormalizedSteepestUpdate φ d) (d' : E) :
    φ d' - (1 / 2 : ℝ) * ‖d'‖ ^ 2 ≤ φ d - (1 / 2 : ℝ) * ‖d‖ ^ 2 :=
  hd d'

/-- An unnormalized steepest update `d` for `φ` satisfies `φ d = ‖d‖ ^ 2`. -/
theorem IsUnnormalizedSteepestUpdate.apply_eq_self_norm_sq {φ : StrongDual ℝ E} {d : E}
    (hd : IsUnnormalizedSteepestUpdate φ d) : φ d = ‖d‖ ^ 2 := by
  by_cases hd0 : d = 0
  · simp [hd0]
  · have hpos : 0 < ‖d‖ := norm_pos_iff.mpr hd0
    have hbpos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos hpos
    let a : ℝ := φ d
    let b : ℝ := ‖d‖ ^ 2
    have hb0 : b ≠ 0 := hbpos.ne'
    have hc := hd ((a / b) • d)
    simp only [map_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hc
    have hmul : 2 * b * ((a / b) * a - 1 / 2 * ((a / b) ^ 2 * b)) ≤
        2 * b * (a - 1 / 2 * b) := mul_le_mul_of_nonneg_left hc (by positivity)
    have hlhs : 2 * b * ((a / b) * a - 1 / 2 * ((a / b) ^ 2 * b)) = a ^ 2 := by
      field_simp [hb0]
      ring
    have hrhs : 2 * b * (a - 1 / 2 * b) = 2 * a * b - b ^ 2 := by ring
    rw [hlhs, hrhs] at hmul
    have hsq : (a - b) ^ 2 ≤ 0 := by linarith
    have hab : a - b = 0 := sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    linarith

/-- Every unnormalized steepest update `d` for `φ` has norm equal to the dual norm `‖φ‖`. -/
theorem IsUnnormalizedSteepestUpdate.norm_eq_norm {φ : StrongDual ℝ E} {d : E}
    (hd : IsUnnormalizedSteepestUpdate φ d) : ‖d‖ = ‖φ‖ := by
  have hself : φ d = ‖d‖ ^ 2 := hd.apply_eq_self_norm_sq
  have hle : ‖d‖ ≤ ‖φ‖ := by
    by_cases hd0 : d = 0
    · simp [hd0]
    · have hpos : 0 < ‖d‖ := norm_pos_iff.mpr hd0
      have hsq : ‖d‖ * ‖d‖ ≤ ‖φ‖ * ‖d‖ := by
        calc
          ‖d‖ * ‖d‖ = ‖d‖ ^ 2 := (sq _).symm
          _ = φ d := hself.symm
          _ ≤ |φ d| := le_abs_self _
          _ = ‖φ d‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖φ‖ * ‖d‖ := φ.le_opNorm d
      exact le_of_mul_le_mul_right hsq hpos
  have hge : ‖φ‖ ≤ ‖d‖ := by
    refine ContinuousLinearMap.opNorm_le_bound φ (norm_nonneg d) fun w ↦ ?_
    by_cases hw : w = 0
    · simp [hw]
    · have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      have hwsq : 0 < ‖w‖ ^ 2 := sq_pos_of_pos hwpos
      let u : E := if 0 ≤ φ w then w else -w
      have hu_val : φ u = |φ w| := by
        by_cases h0 : 0 ≤ φ w
        · simp [u, h0, abs_of_nonneg]
        · have hlt : φ w < 0 := lt_of_not_ge h0
          simp [u, h0, abs_of_neg hlt]
      have hu_norm : ‖u‖ = ‖w‖ := by
        by_cases h0 : 0 ≤ φ w <;> simp [u, h0, norm_neg]
      let t : ℝ := |φ w| / ‖w‖ ^ 2
      have hc := hd (t • u)
      rw [hself, map_smul, smul_eq_mul, hu_val, norm_smul, hu_norm, Real.norm_eq_abs,
        mul_pow, sq_abs] at hc
      have hlhs : t * |φ w| - 1 / 2 * (t ^ 2 * ‖w‖ ^ 2) =
          1 / 2 * (|φ w| ^ 2 / ‖w‖ ^ 2) := by
        dsimp [t]
        field_simp [hwsq.ne']
        ring
      have hrhs : ‖d‖ ^ 2 - 1 / 2 * ‖d‖ ^ 2 = 1 / 2 * ‖d‖ ^ 2 := by ring
      rw [hlhs, hrhs] at hc
      have hdiv : |φ w| ^ 2 ≤ (‖d‖ * ‖w‖) ^ 2 := by
        have h1 : |φ w| ^ 2 / ‖w‖ ^ 2 ≤ ‖d‖ ^ 2 := by linarith
        have h2 := (div_le_iff₀ hwsq).mp h1
        linarith [show ‖d‖ ^ 2 * ‖w‖ ^ 2 = (‖d‖ * ‖w‖) ^ 2 by ring]
      rw [Real.norm_eq_abs]
      exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg d) (norm_nonneg w))).mp hdiv
  exact le_antisymm hle hge

/-- Every unnormalized steepest update `d` for `φ` satisfies `φ d = ‖φ‖ ^ 2`. -/
theorem IsUnnormalizedSteepestUpdate.apply_eq_norm_sq {φ : StrongDual ℝ E} {d : E}
    (hd : IsUnnormalizedSteepestUpdate φ d) : φ d = ‖φ‖ ^ 2 := by
  rw [hd.apply_eq_self_norm_sq, hd.norm_eq_norm]

/-- Characterization of `IsUnnormalizedSteepestUpdate φ d` via `‖d‖ = ‖φ‖ ∧ φ d = ‖φ‖ ^ 2`. -/
theorem isUnnormalizedSteepestUpdate_iff_apply_eq_norm_sq {φ : StrongDual ℝ E} {d : E} :
    IsUnnormalizedSteepestUpdate φ d ↔ ‖d‖ = ‖φ‖ ∧ φ d = ‖φ‖ ^ 2 := by
  constructor
  · intro hd
    exact ⟨hd.norm_eq_norm, hd.apply_eq_norm_sq⟩
  · rintro ⟨hnorm, heq⟩ d'
    have hupper : φ d' ≤ ‖φ‖ * ‖d'‖ := by
      calc
        φ d' ≤ |φ d'| := le_abs_self _
        _ = ‖φ d'‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖φ‖ * ‖d'‖ := φ.le_opNorm d'
    have hsq : 0 ≤ (‖φ‖ - ‖d'‖) ^ 2 := sq_nonneg _
    rw [heq, hnorm]
    nlinarith

/-- Scaling a normalized steepest update by `‖φ‖` yields an unnormalized steepest update. -/
theorem IsNormalizedSteepestUpdate.smul_norm {φ : StrongDual ℝ E} {Δ : E}
    (hΔ : IsNormalizedSteepestUpdate φ Δ) : IsUnnormalizedSteepestUpdate φ (‖φ‖ • Δ) := by
  rw [isUnnormalizedSteepestUpdate_iff_apply_eq_norm_sq]
  by_cases hφ : φ = 0
  · simp [hφ]
  · have hΔnorm : ‖Δ‖ = 1 := hΔ.norm_eq_one_of_ne_zero hφ
    refine ⟨?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (norm_nonneg φ), hΔnorm, mul_one]
    · rw [map_smul, smul_eq_mul, hΔ.apply_eq_norm, sq]

/-- Every unnormalized steepest update `d` for `φ` factors as `d = ‖φ‖ • Δ` for some normalized
steepest update `Δ` for `φ`. -/
theorem IsUnnormalizedSteepestUpdate.exists_normalized {φ : StrongDual ℝ E} {d : E}
    (hd : IsUnnormalizedSteepestUpdate φ d) :
    ∃ Δ : E, IsNormalizedSteepestUpdate φ Δ ∧ d = ‖φ‖ • Δ := by
  by_cases hφ : φ = 0
  · have hd0 : d = 0 := norm_eq_zero.mp (by rw [hd.norm_eq_norm, hφ, norm_zero])
    refine ⟨0, ?_, ?_⟩
    · rw [isNormalizedSteepestUpdate_iff_apply_eq_norm]
      simp [hφ]
    · simp [hd0, hφ]
  · have hpos : 0 < ‖φ‖ := norm_pos_iff.mpr hφ
    refine ⟨‖φ‖⁻¹ • d, ?_, ?_⟩
    · rw [isNormalizedSteepestUpdate_iff_apply_eq_norm]
      refine ⟨?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), hd.norm_eq_norm,
          inv_mul_cancel₀ hpos.ne']
      · rw [map_smul, smul_eq_mul, hd.apply_eq_norm_sq, sq]
        field_simp [hpos.ne']
    · rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

/-- Existence of an unnormalized steepest update for any `φ : StrongDual ℝ E` when `E` is
finite-dimensional. -/
theorem exists_isUnnormalizedSteepestUpdate [FiniteDimensional ℝ E] (φ : StrongDual ℝ E) :
    ∃ d : E, IsUnnormalizedSteepestUpdate φ d := by
  obtain ⟨Δ, hΔ⟩ := exists_isNormalizedSteepestUpdate φ
  exact ⟨‖φ‖ • Δ, hΔ.smul_norm⟩

/-- Single step of unnormalized steepest descent with decoupled weight decay (`SD-WD`). -/
def IsSdWdStep (L : E → ℝ) (lam η : ℝ) (xPrev d xNext : E) : Prop :=
  IsUnnormalizedSteepestUpdate (fderiv ℝ L xPrev) d ∧ xNext = (1 - lam * η) • xPrev - η • d

/-- Defining equivalence for `IsSdWdStep`. -/
theorem isSdWdStep_def (L : E → ℝ) (lam η : ℝ) (xPrev d xNext : E) :
    IsSdWdStep L lam η xPrev d xNext ↔
      IsUnnormalizedSteepestUpdate (fderiv ℝ L xPrev) d ∧
        xNext = (1 - lam * η) • xPrev - η • d :=
  Iff.rfl

/-- `simp`-normal-form characterization of `IsSdWdStep`. -/
@[simp, grind =]
theorem isSdWdStep_iff {L : E → ℝ} {lam η : ℝ} {xPrev d xNext : E} :
    IsSdWdStep L lam η xPrev d xNext ↔
      (∀ d' : E,
        fderiv ℝ L xPrev d' - (2 : ℝ)⁻¹ * ‖d'‖ ^ 2 ≤
          fderiv ℝ L xPrev d - (2 : ℝ)⁻¹ * ‖d‖ ^ 2) ∧
        xNext = (1 - lam * η) • xPrev - η • d := by
  simp only [isSdWdStep_def, isUnnormalizedSteepestUpdate_iff]

/-- Unnormalized steepest update property of an `IsSdWdStep`. -/
theorem IsSdWdStep.update {L : E → ℝ} {lam η : ℝ} {xPrev d xNext : E}
    (h : IsSdWdStep L lam η xPrev d xNext) :
    IsUnnormalizedSteepestUpdate (fderiv ℝ L xPrev) d :=
  h.1

/-- Algebraic iterate transition of an `IsSdWdStep`. -/
theorem IsSdWdStep.eq_sub {L : E → ℝ} {lam η : ℝ} {xPrev d xNext : E}
    (h : IsSdWdStep L lam η xPrev d xNext) :
    xNext = (1 - lam * η) • xPrev - η • d :=
  h.2

/-- Norm identity `‖d‖ = ‖fderiv ℝ L xPrev‖` in an `IsSdWdStep`. -/
theorem IsSdWdStep.norm_eq_norm {L : E → ℝ} {lam η : ℝ} {xPrev d xNext : E}
    (h : IsSdWdStep L lam η xPrev d xNext) : ‖d‖ = ‖fderiv ℝ L xPrev‖ :=
  h.1.norm_eq_norm

/-- Pairing identity `fderiv ℝ L xPrev d = ‖fderiv ℝ L xPrev‖ ^ 2` in an `IsSdWdStep`. -/
theorem IsSdWdStep.apply_eq_norm_sq {L : E → ℝ} {lam η : ℝ} {xPrev d xNext : E}
    (h : IsSdWdStep L lam η xPrev d xNext) :
    fderiv ℝ L xPrev d = ‖fderiv ℝ L xPrev‖ ^ 2 :=
  h.1.apply_eq_norm_sq

/-- Factorization of an `IsSdWdStep` through a normalized steepest update with scaled step size
`η * ‖fderiv ℝ L xPrev‖`. -/
theorem IsSdWdStep.exists_nsdWdStep {L : E → ℝ} {lam η : ℝ} {xPrev d xNext : E}
    (h : IsSdWdStep L lam η xPrev d xNext) :
    ∃ Δ : E, IsNormalizedSteepestUpdate (fderiv ℝ L xPrev) Δ ∧
      d = ‖fderiv ℝ L xPrev‖ • Δ ∧
      xNext = (1 - lam * η) • xPrev - (η * ‖fderiv ℝ L xPrev‖) • Δ := by
  obtain ⟨Δ, hΔ, rfl⟩ := h.update.exists_normalized
  refine ⟨Δ, hΔ, rfl, ?_⟩
  rw [h.eq_sub, smul_smul]

/-- Trajectory predicate for unnormalized steepest descent with decoupled weight decay
(`SD-WD`). -/
def IsSdWdSeq (L : E → ℝ) (lam : ℝ) (η : ℕ → ℝ) (x d : ℕ → E) : Prop :=
  ∀ t : ℕ, IsSdWdStep L lam (η (t + 1)) (x t) (d (t + 1)) (x (t + 1))

/-- Defining equivalence for `IsSdWdSeq`. -/
theorem isSdWdSeq_def (L : E → ℝ) (lam : ℝ) (η : ℕ → ℝ) (x d : ℕ → E) :
    IsSdWdSeq L lam η x d ↔
      ∀ t : ℕ, IsSdWdStep L lam (η (t + 1)) (x t) (d (t + 1)) (x (t + 1)) :=
  Iff.rfl

/-- `simp`-normal-form characterization of `IsSdWdSeq`. -/
@[simp, grind =]
theorem isSdWdSeq_iff {L : E → ℝ} {lam : ℝ} {η : ℕ → ℝ} {x d : ℕ → E} :
    IsSdWdSeq L lam η x d ↔
      ∀ t : ℕ,
        (∀ d' : E,
          fderiv ℝ L (x t) d' - (2 : ℝ)⁻¹ * ‖d'‖ ^ 2 ≤
            fderiv ℝ L (x t) (d (t + 1)) - (2 : ℝ)⁻¹ * ‖d (t + 1)‖ ^ 2) ∧
          x (t + 1) = (1 - lam * η (t + 1)) • x t - η (t + 1) • d (t + 1) := by
  simp only [isSdWdSeq_def, isSdWdStep_iff]

/-- Single-step predicate at index `t` extracted from `IsSdWdSeq`. -/
theorem IsSdWdSeq.step_succ {L : E → ℝ} {lam : ℝ} {η : ℕ → ℝ} {x d : ℕ → E}
    (h : IsSdWdSeq L lam η x d) (t : ℕ) :
    IsSdWdStep L lam (η (t + 1)) (x t) (d (t + 1)) (x (t + 1)) :=
  h t

/-- Iterate recurrence at step `t` extracted from `IsSdWdSeq`. -/
theorem IsSdWdSeq.eq_sub_succ {L : E → ℝ} {lam : ℝ} {η : ℕ → ℝ} {x d : ℕ → E}
    (h : IsSdWdSeq L lam η x d) (t : ℕ) :
    x (t + 1) = (1 - lam * η (t + 1)) • x t - η (t + 1) • d (t + 1) :=
  (h t).eq_sub

/-- Unnormalized steepest update property of `d (t + 1)` extracted from `IsSdWdSeq`. -/
theorem IsSdWdSeq.update_succ {L : E → ℝ} {lam : ℝ} {η : ℕ → ℝ} {x d : ℕ → E}
    (h : IsSdWdSeq L lam η x d) (t : ℕ) :
    IsUnnormalizedSteepestUpdate (fderiv ℝ L (x t)) (d (t + 1)) :=
  (h t).update

/-- Norm identity `‖d (t + 1)‖ = ‖fderiv ℝ L (x t)‖` extracted from `IsSdWdSeq`. -/
theorem IsSdWdSeq.norm_eq_norm {L : E → ℝ} {lam : ℝ} {η : ℕ → ℝ} {x d : ℕ → E}
    (h : IsSdWdSeq L lam η x d) (t : ℕ) :
    ‖d (t + 1)‖ = ‖fderiv ℝ L (x t)‖ :=
  (h t).norm_eq_norm

/-- Pairing identity `fderiv ℝ L (x t) (d (t + 1)) = ‖fderiv ℝ L (x t)‖ ^ 2` extracted from
`IsSdWdSeq`. -/
theorem IsSdWdSeq.apply_eq_norm_sq {L : E → ℝ} {lam : ℝ} {η : ℕ → ℝ} {x d : ℕ → E}
    (h : IsSdWdSeq L lam η x d) (t : ℕ) :
    fderiv ℝ L (x t) (d (t + 1)) = ‖fderiv ℝ L (x t)‖ ^ 2 :=
  (h t).apply_eq_norm_sq

/-- Existence of an `SD-WD` trajectory from any initial point `x₀` in a finite-dimensional real
normed space `E`. -/
theorem exists_isSdWdSeq [FiniteDimensional ℝ E] (L : E → ℝ) (lam : ℝ) (η : ℕ → ℝ)
    (x₀ : E) : ∃ x d : ℕ → E, x 0 = x₀ ∧ IsSdWdSeq L lam η x d := by
  classical
  let traj : ℕ → E := Nat.rec x₀ fun t prev ↦
    (1 - lam * η (t + 1)) • prev -
      η (t + 1) • Classical.choose (exists_isUnnormalizedSteepestUpdate (fderiv ℝ L prev))
  let dseq : ℕ → E
    | 0 => 0
    | t + 1 => Classical.choose (exists_isUnnormalizedSteepestUpdate (fderiv ℝ L (traj t)))
  exact ⟨traj, dseq, rfl, fun t ↦
    ⟨Classical.choose_spec (exists_isUnnormalizedSteepestUpdate (fderiv ℝ L (traj t))), rfl⟩⟩

end NormedSpace

end Papers.arxiv_2404_04454
