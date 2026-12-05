module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yao Yao, Qihang Lin, and Tianbao Yang,
   "A Note on Complexity for Two Classes of Structured Non-Smooth Non-Convex Compositional
   Optimization", arXiv:2411.14342 (v1), https://arxiv.org/abs/2411.14342. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Optimization.VariationalAnalysis.HorizonClarke

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Real-Valued Subdifferentials and Smooth Jacobian Bounds

This module provides primal Riesz-identified Fréchet regular and Mordukhovich limiting
subdifferentials for real-valued functions on real inner product spaces, together with operator
norm and quadratic Taylor remainder bounds for smooth mappings with Lipschitz Fréchet derivative.

## Main declarations

- `Papers.arxiv_2411_14342.realFrechetSubdiff`: primal Fréchet subdifferential `∂̂ f(x)` of
  `f : E → ℝ`.
- `Papers.arxiv_2411_14342.realLimitingSubdiff`: primal Mordukhovich limiting subdifferential
  `∂ f(x)` of `f : E → ℝ`.
- `Papers.arxiv_2411_14342.realFrechetSubdiff_subset_realLimitingSubdiff`: `∂̂ f(x) ⊆ ∂ f(x)`.
- `Papers.arxiv_2411_14342.norm_le_of_mem_realLimitingSubdiff_of_lipschitz`: `‖v‖ ≤ L` for any
  `v ∈ ∂ f(x)` of an `L`-Lipschitz function `f`.
- `Papers.arxiv_2411_14342.nonempty_realLimitingSubdiff_of_lipschitz`: finite-dimensional
  nonemptiness of `∂ f(x)` for globally Lipschitz `f`.
- `Papers.arxiv_2411_14342.opNorm_fderiv_le_of_lipschitz` and
  `Papers.arxiv_2411_14342.opNorm_adjoint_fderiv_le_of_lipschitz`: operator-norm bounds on
  `fderiv ℝ g x` and its Hilbert adjoint.
- `Papers.arxiv_2411_14342.norm_sub_fderiv_le_half_mul_norm_sq`: quadratic Taylor remainder bound
  `‖g z - g y - fderiv ℝ g y (z - y)‖ ≤ (β / 2) * ‖z - y‖ ^ 2`.

## Source correspondence

Anchored to Yao Yao, Qihang Lin, and Tianbao Yang, *A Note on Complexity for Two Classes of
Structured Non-Smooth Non-Convex Compositional Optimization*, `arXiv:2411.14342v1`:

- Section 3 (*Notations and Preliminaries*, lines 146–161): `realFrechetSubdiff`,
  `realLimitingSubdiff`, `mem_realFrechetSubdiff_iff_forall_pos`,
  `mem_realLimitingSubdiff_iff_exists_seq`, `realFrechetSubdiff_subset_realLimitingSubdiff`,
  `realLimitingSubdiff_eq_singleton_of_contDiffAt`.
- Sections 4 and 5 (smooth inner-map calculus): `opNorm_fderiv_le_of_lipschitz`,
  `opNorm_adjoint_fderiv_le_of_lipschitz`, `norm_sub_fderiv_le_half_mul_norm_sq`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2411_14342

/-! ### 1. Real-Valued Fréchet and Mordukhovich Limiting Subdifferentials -/

section RealSubdiffs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma innerSL_injective {u w : E} (h : innerSL ℝ u = innerSL ℝ w) : u = w := by
  have hdiff : ⟪u - w, u - w⟫_ℝ = 0 := by
    rw [inner_sub_left, ← innerSL_apply_apply ℝ u, ← innerSL_apply_apply ℝ w, h, sub_self]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 hdiff)

/-- The primal (Riesz-identified) Fréchet regular subdifferential `∂̂ f(x)` of a real-valued
function `f : E → ℝ` at `x : E`, defined by coercing `f` into `EReal` in
`VariationalAnalysis.innerFrechetSubdiff`. -/
def realFrechetSubdiff (f : E → ℝ) (x : E) : Set E :=
  VariationalAnalysis.innerFrechetSubdiff (fun z ↦ (f z : EReal)) x

/-- Definitional unfolding of `realFrechetSubdiff`. -/
theorem realFrechetSubdiff_def (f : E → ℝ) (x : E) :
    realFrechetSubdiff f x =
      VariationalAnalysis.innerFrechetSubdiff (fun z ↦ (f z : EReal)) x := rfl

@[simp, grind =]
theorem mem_realFrechetSubdiff_iff {f : E → ℝ} {x v : E} :
    v ∈ realFrechetSubdiff f x ↔
      v ∈ VariationalAnalysis.innerFrechetSubdiff (fun z ↦ (f z : EReal)) x := Iff.rfl

/-- Filter neighborhood characterization of `realFrechetSubdiff`. -/
theorem mem_realFrechetSubdiff_iff_eventually {f : E → ℝ} {x v : E} :
    v ∈ realFrechetSubdiff f x ↔
      ∀ ε > (0 : ℝ), ∀ᶠ y in 𝓝 x, f x + ⟪v, y - x⟫_ℝ - ε * ‖y - x‖ ≤ f y := by
  rw [mem_realFrechetSubdiff_iff, VariationalAnalysis.mem_innerFrechetSubdiff_iff,
    VariationalAnalysis.mem_frechetSubdiff_coe_iff]
  rfl

/-- Metric `ε`-`δ` characterization of `realFrechetSubdiff`: `v ∈ realFrechetSubdiff f x` if and
only if for every `ε > 0` there exists `δ > 0` such that
`f x + ⟪v, y - x⟫_ℝ - ε * ‖y - x‖ ≤ f y` whenever `‖y - x‖ < δ`. -/
theorem mem_realFrechetSubdiff_iff_forall_pos {f : E → ℝ} {x v : E} :
    v ∈ realFrechetSubdiff f x ↔
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ y, ‖y - x‖ < δ →
        f x + ⟪v, y - x⟫_ℝ - ε * ‖y - x‖ ≤ f y := by
  rw [mem_realFrechetSubdiff_iff, VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos]
  simp only [ne_eq, EReal.coe_ne_bot, not_false_eq_true, EReal.coe_ne_top, EReal.toReal_coe,
    EReal.coe_le_coe_iff, true_and]

/-- At every point `x : E`, `realFrechetSubdiff f x` is closed in `E`. -/
theorem isClosed_realFrechetSubdiff (f : E → ℝ) (x : E) : IsClosed (realFrechetSubdiff f x) :=
  VariationalAnalysis.isClosed_innerFrechetSubdiff (fun z ↦ (f z : EReal)) x

/-- At every point `x : E`, `realFrechetSubdiff f x` is convex in `E`. -/
theorem convex_realFrechetSubdiff (f : E → ℝ) (x : E) : Convex ℝ (realFrechetSubdiff f x) :=
  VariationalAnalysis.convex_innerFrechetSubdiff (fun z ↦ (f z : EReal)) x

/-- The primal (Riesz-identified) Mordukhovich limiting subdifferential `∂ f(x)` of a real-valued
function `f : E → ℝ` at `x : E`, defined by coercing `f` into `EReal` in
`VariationalAnalysis.innerLimitingSubdiff`. -/
def realLimitingSubdiff (f : E → ℝ) (x : E) : Set E :=
  VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (f z : EReal)) x

/-- Definitional unfolding of `realLimitingSubdiff`. -/
theorem realLimitingSubdiff_def (f : E → ℝ) (x : E) :
    realLimitingSubdiff f x =
      VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (f z : EReal)) x := rfl

@[simp, grind =]
theorem mem_realLimitingSubdiff_iff {f : E → ℝ} {x v : E} :
    v ∈ realLimitingSubdiff f x ↔
      v ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (f z : EReal)) x := Iff.rfl

/-- Sequential characterization of `realLimitingSubdiff` in a complete real inner product space:
`v ∈ realLimitingSubdiff f x` if and only if there exist sequences `u d : ℕ → E` with
`d n ∈ realFrechetSubdiff f (u n)`, `u n → x`, `f (u n) → f x`, and `d n → v`. -/
theorem mem_realLimitingSubdiff_iff_exists_seq [CompleteSpace E] {f : E → ℝ} {x v : E} :
    v ∈ realLimitingSubdiff f x ↔
      ∃ (u d : ℕ → E), (∀ n, d n ∈ realFrechetSubdiff f (u n)) ∧
        Tendsto u atTop (𝓝 x) ∧ Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f x)) ∧
        Tendsto d atTop (𝓝 v) := by
  rw [mem_realLimitingSubdiff_iff, VariationalAnalysis.mem_innerLimitingSubdiff_iff_exists_seq]
  simp only [ne_eq, EReal.coe_ne_bot, not_false_eq_true, EReal.coe_ne_top, EReal.toReal_coe,
    mem_realFrechetSubdiff_iff, true_and]

/-- Every regular subgradient of `f` at `x` belongs to the limiting subdifferential
`realLimitingSubdiff f x`. -/
theorem realFrechetSubdiff_subset_realLimitingSubdiff (f : E → ℝ) (x : E) :
    realFrechetSubdiff f x ⊆ realLimitingSubdiff f x :=
  VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff (fun z ↦ (f z : EReal)) x

/-- At every point `x : E`, `realLimitingSubdiff f x` is norm-closed in `E`. -/
theorem isClosed_realLimitingSubdiff (f : E → ℝ) (x : E) : IsClosed (realLimitingSubdiff f x) :=
  VariationalAnalysis.isClosed_innerLimitingSubdiff (fun z ↦ (f z : EReal)) x

/-- Sequential graph closure of `realLimitingSubdiff`: if `d n ∈ realLimitingSubdiff f (u n)` for
all `n`, `u n → x`, `f (u n) → f x`, and `d n → v`, then `v ∈ realLimitingSubdiff f x`. -/
theorem mem_realLimitingSubdiff_of_tendsto {f : E → ℝ} {x v : E} {u d : ℕ → E}
    (hmem : ∀ n, d n ∈ realLimitingSubdiff f (u n)) (hu : Tendsto u atTop (𝓝 x))
    (hf : Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f x))) (hd : Tendsto d atTop (𝓝 v)) :
    v ∈ realLimitingSubdiff f x := by
  rw [mem_realLimitingSubdiff_iff, VariationalAnalysis.mem_innerLimitingSubdiff_iff]
  refine VariationalAnalysis.mem_limitingSubdiff_of_tendsto (EReal.coe_ne_bot _)
    (EReal.coe_ne_top _) (fun n ↦ ?_) hu ?_ (((innerSL ℝ).continuous.tendsto v).comp hd)
  · exact VariationalAnalysis.mem_innerLimitingSubdiff_iff.1
      (mem_realLimitingSubdiff_iff.1 (hmem n))
  · simpa only [EReal.toReal_coe] using hf

/-- Unconstrained local Fermat rule for `realFrechetSubdiff`: if `x` is a local minimizer of
`f : E → ℝ`, then `0 ∈ realFrechetSubdiff f x`. -/
theorem zero_mem_realFrechetSubdiff_of_isLocalMin {f : E → ℝ} {x : E} (hmin : IsLocalMin f x) :
    (0 : E) ∈ realFrechetSubdiff f x := by
  rw [mem_realFrechetSubdiff_iff, VariationalAnalysis.mem_innerFrechetSubdiff_iff, map_zero]
  exact VariationalAnalysis.zero_mem_frechetSubdiff_of_isLocalMin (EReal.coe_ne_bot _)
    (EReal.coe_ne_top _) (hmin.mono fun _ hy ↦ EReal.coe_le_coe_iff.2 hy)

/-- Global Fermat rule for `realFrechetSubdiff`: if `x` minimizes `f : E → ℝ` on `Set.univ`, then
`0 ∈ realFrechetSubdiff f x`. -/
theorem zero_mem_realFrechetSubdiff_of_isMinOn_univ {f : E → ℝ} {x : E}
    (hmin : IsMinOn f Set.univ x) : (0 : E) ∈ realFrechetSubdiff f x :=
  zero_mem_realFrechetSubdiff_of_isLocalMin (hmin.isLocalMin Filter.univ_mem)

/-- Unconstrained local Fermat rule for `realLimitingSubdiff`: if `x` is a local minimizer of
`f : E → ℝ`, then `0 ∈ realLimitingSubdiff f x`. -/
theorem zero_mem_realLimitingSubdiff_of_isLocalMin {f : E → ℝ} {x : E} (hmin : IsLocalMin f x) :
    (0 : E) ∈ realLimitingSubdiff f x :=
  realFrechetSubdiff_subset_realLimitingSubdiff f x
    (zero_mem_realFrechetSubdiff_of_isLocalMin hmin)

/-- Global Fermat rule for `realLimitingSubdiff`: if `x` minimizes `f : E → ℝ` on `Set.univ`, then
`0 ∈ realLimitingSubdiff f x`. -/
theorem zero_mem_realLimitingSubdiff_of_isMinOn_univ {f : E → ℝ} {x : E}
    (hmin : IsMinOn f Set.univ x) : (0 : E) ∈ realLimitingSubdiff f x :=
  realFrechetSubdiff_subset_realLimitingSubdiff f x
    (zero_mem_realFrechetSubdiff_of_isMinOn_univ hmin)

/-- Smooth perturbation invariance of `realFrechetSubdiff`: if `g : E → ℝ` has Fréchet derivative
`innerSL ℝ g'` at `x`, then `v ∈ realFrechetSubdiff (fun y ↦ f y + g y) x` if and only if
`v - g' ∈ realFrechetSubdiff f x`. -/
theorem mem_realFrechetSubdiff_add_iff_of_hasFDerivAt {f g : E → ℝ} {g' x v : E}
    (hg : HasFDerivAt g (innerSL ℝ g') x) :
    v ∈ realFrechetSubdiff (fun y ↦ f y + g y) x ↔ v - g' ∈ realFrechetSubdiff f x := by
  rw [mem_realFrechetSubdiff_iff, mem_realFrechetSubdiff_iff,
    VariationalAnalysis.mem_innerFrechetSubdiff_iff,
    VariationalAnalysis.mem_innerFrechetSubdiff_iff, map_sub,
    show (fun z ↦ ((f z + g z : ℝ) : EReal)) = fun z ↦ (f z : EReal) + (g z : EReal) from
      funext fun z ↦ EReal.coe_add (f z) (g z)]
  exact VariationalAnalysis.mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hg

/-- Smooth perturbation invariance of `realLimitingSubdiff`: if `g : E → ℝ` is `C¹` at `x` with
Fréchet derivative `innerSL ℝ g'` at `x`, then `v ∈ realLimitingSubdiff (fun y ↦ f y + g y) x` if
and only if `v - g' ∈ realLimitingSubdiff f x`. -/
theorem mem_realLimitingSubdiff_add_iff_of_contDiffAt {f g : E → ℝ} {g' x v : E}
    (hc1 : ContDiffAt ℝ 1 g x) (hg : HasFDerivAt g (innerSL ℝ g') x) :
    v ∈ realLimitingSubdiff (fun y ↦ f y + g y) x ↔ v - g' ∈ realLimitingSubdiff f x := by
  rw [mem_realLimitingSubdiff_iff, mem_realLimitingSubdiff_iff,
    VariationalAnalysis.mem_innerLimitingSubdiff_iff,
    VariationalAnalysis.mem_innerLimitingSubdiff_iff, map_sub, ← hg.fderiv,
    show (fun z ↦ ((f z + g z : ℝ) : EReal)) = fun z ↦ (f z : EReal) + (g z : EReal) from
      funext fun z ↦ EReal.coe_add (f z) (g z)]
  exact VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt hc1

/-- Singleton collapse of `realFrechetSubdiff` at a Fréchet-differentiable point: if `f : E → ℝ`
has Fréchet derivative `innerSL ℝ g` at `x`, then `realFrechetSubdiff f x = {g}`. -/
theorem realFrechetSubdiff_eq_singleton_of_hasFDerivAt {f : E → ℝ} {x g : E}
    (hf : HasFDerivAt f (innerSL ℝ g) x) :
    realFrechetSubdiff f x = {g} := by
  ext v
  rw [Set.mem_singleton_iff]
  refine ⟨fun hv ↦ ?_, fun hvg ↦ ?_⟩
  · have h0 : v - g ∈ realFrechetSubdiff (fun _ ↦ (0 : ℝ)) x := by
      have hsum : (fun y ↦ (0 : ℝ) + f y) = f := funext fun y ↦ zero_add (f y)
      exact (mem_realFrechetSubdiff_add_iff_of_hasFDerivAt (f := fun _ ↦ (0 : ℝ)) hf).1
        (hsum.symm ▸ hv)
    rw [mem_realFrechetSubdiff_iff_forall_pos] at h0
    by_contra hne
    have hpos : 0 < ‖v - g‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    obtain ⟨δ, hδ, hball⟩ := h0 (‖v - g‖ / 2) (half_pos hpos)
    let t : ℝ := δ / (2 * ‖v - g‖)
    have ht_pos : 0 < t := div_pos hδ (by positivity)
    have hnorm : ‖(x + t • (v - g)) - x‖ < δ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
      calc (δ / (2 * ‖v - g‖)) * ‖v - g‖ = δ / 2 := by field_simp [hpos.ne']
        _ < δ := half_lt_self hδ
    have hineq := hball (x + t • (v - g)) hnorm
    rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
      Real.norm_of_nonneg ht_pos.le] at hineq
    nlinarith [mul_pos ht_pos (pow_pos hpos 2)]
  · subst hvg
    rw [mem_realFrechetSubdiff_iff_eventually]
    intro ε hε
    filter_upwards [hf.isLittleO.bound hε] with y hy
    rw [Real.norm_eq_abs, innerSL_apply_apply] at hy
    linarith [(abs_le.1 hy).1]

/-- Singleton collapse of `realLimitingSubdiff` at a `C¹` point: if `f : E → ℝ` is `C¹` at `x`
with Fréchet derivative `innerSL ℝ g` at `x`, then `realLimitingSubdiff f x = {g}`. -/
theorem realLimitingSubdiff_eq_singleton_of_contDiffAt {f : E → ℝ} {x g : E}
    (hc1 : ContDiffAt ℝ 1 f x) (hf : HasFDerivAt f (innerSL ℝ g) x) :
    realLimitingSubdiff f x = {g} := by
  ext v
  rw [mem_realLimitingSubdiff_iff, VariationalAnalysis.mem_innerLimitingSubdiff_iff,
    VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt hc1, hf.fderiv,
    Set.mem_singleton_iff, Set.mem_singleton_iff]
  exact ⟨innerSL_injective, fun h ↦ h ▸ rfl⟩

/-- Agreement of `realLimitingSubdiff` and `realFrechetSubdiff` at a `C¹` point with Fréchet
derivative `innerSL ℝ g`. -/
theorem realLimitingSubdiff_eq_realFrechetSubdiff_of_contDiffAt {f : E → ℝ} {x g : E}
    (hc1 : ContDiffAt ℝ 1 f x) (hf : HasFDerivAt f (innerSL ℝ g) x) :
    realLimitingSubdiff f x = realFrechetSubdiff f x := by
  rw [realLimitingSubdiff_eq_singleton_of_contDiffAt hc1 hf,
    realFrechetSubdiff_eq_singleton_of_hasFDerivAt hf]

private lemma opNorm_le_of_mem_frechetSubdiff_coe_of_lipschitz {f : E → ℝ} {L : ℝ} {x : E}
    {ξ : E →L[ℝ] ℝ} (hL : 0 ≤ L) (hlip : ∀ y z, |f y - f z| ≤ L * ‖y - z‖)
    (hξ : ξ ∈ VariationalAnalysis.frechetSubdiff (fun z ↦ (f z : EReal)) x) :
    ‖ξ‖ ≤ L := by
  refine ContinuousLinearMap.opNorm_le_bound ξ hL fun w ↦ ?_
  rw [Real.norm_eq_abs]
  have hle_dir : ∀ u : E, ξ u ≤ L * ‖u‖ := fun u ↦ by
    by_cases hu : u = 0
    · simp [hu]
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu
      refine le_of_forall_pos_le_add fun η hη ↦ ?_
      have hε : 0 < η / ‖u‖ := div_pos hη hu_pos
      obtain ⟨δ, hδ, hball⟩ :=
        (VariationalAnalysis.mem_frechetSubdiff_iff_exists_pos.1 hξ).2.2 (η / ‖u‖) hε
      let t : ℝ := δ / (2 * ‖u‖)
      have ht_pos : 0 < t := div_pos hδ (by positivity)
      have hnorm : ‖(x + t • u) - x‖ < δ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
        calc (δ / (2 * ‖u‖)) * ‖u‖ = δ / 2 := by field_simp [hu_pos.ne']
          _ < δ := half_lt_self hδ
      have hineq := hball (x + t • u) hnorm
      simp only [EReal.toReal_coe, EReal.coe_le_coe_iff, add_sub_cancel_left, map_smul,
        smul_eq_mul, norm_smul, Real.norm_of_nonneg ht_pos.le] at hineq
      have hfb : f (x + t • u) - f x ≤ L * (t * ‖u‖) := by
        have h1 := (le_abs_self _).trans (hlip (x + t • u) x)
        rwa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le] at h1
      have hcomb : t * ξ u ≤ t * (L * ‖u‖ + (η / ‖u‖) * ‖u‖) := by nlinarith
      have hdiv := le_of_mul_le_mul_left hcomb ht_pos
      rwa [div_mul_cancel₀ η hu_pos.ne'] at hdiv
  exact abs_le.2 ⟨by have h := hle_dir (-w); rw [map_neg, norm_neg] at h; linarith, hle_dir w⟩

/-- Norm bound for Fréchet subgradients of a globally `L`-Lipschitz function: if `0 ≤ L`,
`∀ y z, |f y - f z| ≤ L * ‖y - z‖`, and `v ∈ realFrechetSubdiff f x`, then `‖v‖ ≤ L`. -/
theorem norm_le_of_mem_realFrechetSubdiff_of_lipschitz {f : E → ℝ} {L : ℝ} {x v : E}
    (hL : 0 ≤ L) (hlip : ∀ y z, |f y - f z| ≤ L * ‖y - z‖) (hv : v ∈ realFrechetSubdiff f x) :
    ‖v‖ ≤ L := by
  have hop := opNorm_le_of_mem_frechetSubdiff_coe_of_lipschitz hL hlip
    (VariationalAnalysis.mem_innerFrechetSubdiff_iff.1 (mem_realFrechetSubdiff_iff.1 hv))
  by_cases hv0 : v = 0
  · simp [hv0, hL]
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv0
    have hsq : ‖v‖ ^ 2 ≤ L * ‖v‖ := by
      calc ‖v‖ ^ 2 = ⟪v, v⟫_ℝ := (real_inner_self_eq_norm_sq v).symm
        _ ≤ |(innerSL ℝ v) v| := le_abs_self _
        _ ≤ ‖innerSL ℝ v‖ * ‖v‖ := (innerSL ℝ v).le_opNorm v
        _ ≤ L * ‖v‖ := mul_le_mul_of_nonneg_right hop hv_pos.le
    nlinarith

/-- Norm bound for Mordukhovich limiting subgradients of a globally `L`-Lipschitz function: if
`0 ≤ L`, `∀ y z, |f y - f z| ≤ L * ‖y - z‖`, and `v ∈ realLimitingSubdiff f x`, then `‖v‖ ≤ L`. -/
theorem norm_le_of_mem_realLimitingSubdiff_of_lipschitz {f : E → ℝ} {L : ℝ} {x v : E}
    (hL : 0 ≤ L) (hlip : ∀ y z, |f y - f z| ≤ L * ‖y - z‖) (hv : v ∈ realLimitingSubdiff f x) :
    ‖v‖ ≤ L := by
  rcases VariationalAnalysis.mem_limitingSubdiff_iff.1
      (VariationalAnalysis.mem_innerLimitingSubdiff_iff.1 (mem_realLimitingSubdiff_iff.1 hv))
    with ⟨_, _, u, η, hmem, _, _, hη⟩
  have hop : ‖innerSL ℝ v‖ ≤ L :=
    le_of_tendsto' (continuous_norm.tendsto _ |>.comp hη) fun n ↦
      opNorm_le_of_mem_frechetSubdiff_coe_of_lipschitz hL hlip (hmem n)
  by_cases hv0 : v = 0
  · simp [hv0, hL]
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv0
    have hsq : ‖v‖ ^ 2 ≤ L * ‖v‖ := by
      calc ‖v‖ ^ 2 = ⟪v, v⟫_ℝ := (real_inner_self_eq_norm_sq v).symm
        _ ≤ |(innerSL ℝ v) v| := le_abs_self _
        _ ≤ ‖innerSL ℝ v‖ * ‖v‖ := (innerSL ℝ v).le_opNorm v
        _ ≤ L * ‖v‖ := mul_le_mul_of_nonneg_right hop hv_pos.le
    nlinarith

/-- Finite-dimensional nonemptiness of `realLimitingSubdiff` for globally Lipschitz functions: on a
finite-dimensional real inner product space `E`, if `0 ≤ L` and
`∀ y z, |f y - f z| ≤ L * ‖y - z‖`, then `(realLimitingSubdiff f x).Nonempty` for every `x : E`. -/
theorem nonempty_realLimitingSubdiff_of_lipschitz [FiniteDimensional ℝ E] {f : E → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hlip : ∀ y z, |f y - f z| ≤ L * ‖y - z‖) (x : E) :
    (realLimitingSubdiff f x).Nonempty := by
  have hloc : VariationalAnalysis.IsLocallyLipschitzAt f x :=
    ⟨L, hL, Set.univ, Filter.univ_mem, fun y _ z _ ↦ by simpa [Real.norm_eq_abs] using hlip y z⟩
  have hcl_ne : (VariationalAnalysis.clarkeSubdiff f x).Nonempty := hloc.nonempty_clarkeSubdiff
  rw [VariationalAnalysis.clarkeSubdiff_eq_convexHull_limitingSubdiff hloc,
    convexHull_nonempty_iff] at hcl_ne
  obtain ⟨ξ, hξ⟩ := hcl_ne
  refine ⟨(InnerProductSpace.toDual ℝ E).symm ξ, ?_⟩
  rw [mem_realLimitingSubdiff_iff, VariationalAnalysis.mem_innerLimitingSubdiff_iff]
  have htd : ∀ g : E, InnerProductSpace.toDual ℝ E g = innerSL ℝ g := fun g ↦ by ext w; rfl
  rw [← htd, LinearIsometryEquiv.apply_symm_apply]
  exact hξ

end RealSubdiffs

/-! ### 2. Smooth Jacobian Taylor Remainder and Lipschitz Operator Norm -/

section SmoothJacobian

/-- Operator-norm bound for the Fréchet derivative of a globally `L_g`-Lipschitz mapping: if
`0 ≤ L_g` and `∀ x y, ‖g x - g y‖ ≤ L_g * ‖x - y‖`, then `‖fderiv ℝ g x‖ ≤ L_g` at every `x`. -/
theorem opNorm_fderiv_le_of_lipschitz {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {L_g : ℝ} (hL : 0 ≤ L_g)
    (hlip : ∀ x y, ‖g x - g y‖ ≤ L_g * ‖x - y‖) (x : E) :
    ‖fderiv ℝ g x‖ ≤ L_g := by
  have hlipW : LipschitzWith L_g.toNNReal g :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by
      simpa [dist_eq_norm, Real.coe_toNNReal L_g hL] using hlip u v
  simpa [Real.coe_toNNReal L_g hL] using norm_fderiv_le_of_lipschitz ℝ hlipW (x₀ := x)

/-- Operator-norm bound for the Hilbert adjoint of `fderiv ℝ g x` under global `L_g`-Lipschitz
continuity of `g`. -/
theorem opNorm_adjoint_fderiv_le_of_lipschitz {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {g : E → F} {L_g : ℝ} (hL : 0 ≤ L_g)
    (hlip : ∀ x y, ‖g x - g y‖ ≤ L_g * ‖x - y‖) (x : E) :
    ‖ContinuousLinearMap.adjoint (fderiv ℝ g x)‖ ≤ L_g := by
  rw [(ContinuousLinearMap.adjoint : (E →L[ℝ] F) ≃ₗᵢ⋆[ℝ] (F →L[ℝ] E)).norm_map]
  exact opNorm_fderiv_le_of_lipschitz hL hlip x

/-- Quadratic first-order Taylor remainder bound for a `C¹` mapping with `β`-Lipschitz Fréchet
derivative: if `ContDiff ℝ 1 g`, `0 ≤ β`, and `∀ x y, ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ β * ‖x - y‖`,
then `‖g z - g y - fderiv ℝ g y (z - y)‖ ≤ (β / 2) * ‖z - y‖ ^ 2` for all `z y : E`. -/
theorem norm_sub_fderiv_le_half_mul_norm_sq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {β : ℝ} (hg : ContDiff ℝ 1 g)
    (hβ : 0 ≤ β) (hjac : ∀ x y, ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ β * ‖x - y‖) (z y : E) :
    ‖g z - g y - fderiv ℝ g y (z - y)‖ ≤ (β / 2) * ‖z - y‖ ^ 2 := by
  let φ : ℝ → F := fun t ↦ g (y + t • (z - y)) - g y - t • fderiv ℝ g y (z - y)
  let φ' : ℝ → F := fun t ↦ (fderiv ℝ g (y + t • (z - y)) - fderiv ℝ g y) (z - y)
  let B : ℝ → ℝ := fun t ↦ (β / 2) * ‖z - y‖ ^ 2 * t ^ 2
  let B' : ℝ → ℝ := fun t ↦ β * ‖z - y‖ ^ 2 * t
  have hdiff : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ y + s • (z - y)) (z - y) t := by
      simpa using ((hasDerivAt_id t).smul_const (z - y)).const_add y
    have h1 : HasDerivAt (fun s : ℝ ↦ g (y + s • (z - y)))
        (fderiv ℝ g (y + t • (z - y)) (z - y)) t :=
      (hdiff (y + t • (z - y))).hasFDerivAt.comp_hasDerivAt t hline
    have h2 : HasDerivAt (fun s : ℝ ↦ s • fderiv ℝ g y (z - y)) (fderiv ℝ g y (z - y)) t := by
      simpa using (hasDerivAt_id t).smul_const (fderiv ℝ g y (z - y))
    have hsub : HasDerivAt φ (fderiv ℝ g (y + t • (z - y)) (z - y) - fderiv ℝ g y (z - y)) t :=
      (h1.sub_const (g y)).sub h2
    exact hsub
  have hB_deriv : ∀ t : ℝ, HasDerivAt B (B' t) t := fun t ↦ by
    convert (hasDerivAt_pow 2 t).const_mul ((β / 2) * ‖z - y‖ ^ 2) using 1
    dsimp only [B']
    ring
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖φ' t‖ ≤ B' t := fun t ht ↦ by
    have htn : ‖(y + t • (z - y)) - y‖ ≤ t * ‖z - y‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    calc ‖φ' t‖ ≤ ‖fderiv ℝ g (y + t • (z - y)) - fderiv ℝ g y‖ * ‖z - y‖ :=
          (fderiv ℝ g (y + t • (z - y)) - fderiv ℝ g y).le_opNorm (z - y)
      _ ≤ (β * ‖(y + t • (z - y)) - y‖) * ‖z - y‖ :=
          mul_le_mul_of_nonneg_right (hjac _ _) (norm_nonneg _)
      _ ≤ (β * (t * ‖z - y‖)) * ‖z - y‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htn hβ) (norm_nonneg _)
      _ = β * ‖z - y‖ ^ 2 * t := by ring
  have h1 := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t _ ↦ (hφ_deriv t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hφ_deriv t).hasDerivWithinAt)
    (by simp [φ, B])
    hB_deriv hbound (Set.right_mem_Icc.2 zero_le_one)
  simpa [φ, B] using h1

end SmoothJacobian

end Papers.arxiv_2411_14342
