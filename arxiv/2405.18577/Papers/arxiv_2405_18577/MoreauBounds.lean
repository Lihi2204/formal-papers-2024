module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quanqi Hu, Qi Qi, Zhaosong Lu, Tianbao
   Yang, "Single-Loop Stochastic Algorithms for Difference of Max-Structured Weakly Convex
   Functions", arXiv:2405.18577, https://arxiv.org/abs/2405.18577. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.Minimax.DanskinEnvelope
public import PaperLib.Optimization.Minimax.InexactDescent
public import Papers.arxiv_2405_18577.Defs

import Mathlib.Analysis.Convex.Continuous

/-!
# Moreau Envelopes, Weak Convexity Bridges, Smoothness, and Stationarity Lemmas

Foundational analytic results for Hu--Qi--Lu--Yang (`arXiv:2405.18577v4`, `SLDC_arxiv_v3.tex`):

1. **Weak convexity and Fréchet/Clarke bridges**: finite-dimensional continuity of
   globally weakly convex functions, quadratic lower subgradient inequality from
   `frechetSubgradSet`, and inclusion `clarkeGradSet ⊆ frechetSubgradSet`.
2. **Proximal operator Lipschitzness and repaired Proposition 1 (`prop:1`)**:
   `(1 - ρ * γ)⁻¹`-Lipschitzness of `TauCeti.proximalMap`, smoothness of each Moreau envelope
   with parameter `(γ - γ^2 * ρ)⁻¹`, and the repaired smoothness constant
   `L_{F,true} = (γ - γ^2 * δ_ϕ)⁻¹ + (γ - γ^2 * δ_ψ)⁻¹ ≤ 2 / (γ - γ^2 * max δ_ϕ δ_ψ)` for
   `moreauApprox`.
3. **Weak convexity of `dmaxPhi` (`prob:dmax`)** and **Lemma 1 (`lem:1`)**:
   `IsWeaklyConvex δ_ϕ (dmaxPhi ϕ Y)` and reduction from `E‖∇ F_γ(x)‖^2 ≤ min{1, γ^{-2}} ε^2 / 4`
   and proximal approximation error `≤ ε^2 / 4` to `IsNearlyEpsCritical` (plus the single-branch
   `IsNearlyEpsStationary` bridge for WCSC).
4. **Lemma 3 (`lem:3`) and Lemma 4 (`lem:4`)**:
   `L_{yx} / μ`-Lipschitz continuity of `uniqueArgmax`, boundedness of the optimal proximal
   subgradient `‖γ⁻¹ • (x - x^*)‖ ≤ M`, boundedness of `‖y - y^*‖ ≤ M / μ`, and one-step smooth
   inexact descent.

## Main declarations

- `continuous_of_isWeaklyConvex`, `subgradient_le_of_mem_frechetSubgradSet`,
  `clarkeGradSet_subset_frechetSubgradSet`, `smul_sub_proximalMap_mem_frechetSubgradSet`
- `norm_proximalMap_sub_le_of_isWeaklyConvex`, `continuous_proximalMap_of_isWeaklyConvex`
- `hasLipschitzGrad_moreauEnvelope_of_isWeaklyConvex`, `hasLipschitzGrad_moreauApprox_repaired`,
  `hasLipschitzGrad_moreauApprox_max`
- `isWeaklyConvex_dmaxPhi`, `continuous_dmaxPhi`
- `isNearlyEpsCritical_of_moreau_bound`, `isNearlyEpsStationary_of_moreau_bound`
- `existsUnique_isMaxOn_of_hasGradientAt_strongConcaveOn`, `norm_uniqueArgmax_sub_le`,
  `continuous_uniqueArgmax`, `inexact_descent_half_smooth_le`
- `norm_proximal_subgradient_le_of_isWeaklyConvex`, `norm_sub_argmax_le_div_of_strongConcaveOn`

## Source correspondence

From `SLDC_arxiv_v3.tex` (`arXiv:2405.18577v4`):
- Preliminaries (L390--397): `norm_proximalMap_sub_le_of_isWeaklyConvex`,
  `smul_sub_proximalMap_mem_frechetSubgradSet`.
- `\label{prop:1}` (L410--412, repaired): `hasLipschitzGrad_moreauApprox_repaired`,
  `hasLipschitzGrad_moreauApprox_max` (see `README.md#formalization-notes` for why `min` is false).
- `\label{lem:1}` (L416--418): `isNearlyEpsCritical_of_moreau_bound`.
- `\label{lem:3}` (L526--528): `norm_uniqueArgmax_sub_le`.
- `\label{lem:4}` (L548--554): `inexact_descent_half_smooth_le`.

## Formalization Notes

See `Papers/arxiv_2405_18577/ErrataCounterexamples.lean` and `README.md#formalization-notes` for the
counterexample
refuting the original `prop:1` constant `2 / (γ - γ^2 * min δ_ψ δ_ϕ)` when `δ_ϕ ≠ δ_ψ`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace BigOperators

namespace Papers.arxiv_2405_18577

/-! ### Weak Convexity Bridges, Fréchet Subgradients, and Proximal Lipschitzness -/

section WeakConvexityBridges

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Any globally `ρ`-weakly convex function on a finite-dimensional real inner product space is
continuous. -/
theorem continuous_of_isWeaklyConvex [FiniteDimensional ℝ E] {ρ : ℝ} {f : E → ℝ}
    (hf : NonsmoothOptimization.IsWeaklyConvex ρ f) : Continuous f := by
  have hconv : Continuous (fun x ↦ f x + (ρ / 2) * ‖x‖ ^ 2) :=
    (NonsmoothOptimization.isWeaklyConvex_iff.1 hf).locallyLipschitz.continuous
  have hsub : Continuous (fun x ↦ (f x + (ρ / 2) * ‖x‖ ^ 2) - (ρ / 2) * ‖x‖ ^ 2) :=
    hconv.sub (continuous_const.mul (continuous_norm.pow 2))
  simpa only [add_sub_cancel_right] using hsub

/-- Direct quadratic lower bound for any Fréchet subgradient of a `ρ`-weakly convex function,
without requiring continuity or finite dimensionality. -/
theorem subgradient_le_of_mem_frechetSubgradSet {ρ : ℝ} {f : E → ℝ}
    (hf : NonsmoothOptimization.IsWeaklyConvex ρ f) {x v : E}
    (hv : v ∈ frechetSubgradSet f x) (y : E) :
    f x + ⟪v, y - x⟫ - (ρ / 2) * ‖y - x‖ ^ 2 ≤ f y := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  set ε' : ℝ := ε / (2 * (‖y - x‖ + 1))
  have hε' : 0 < ε' := by positivity
  obtain ⟨δ, hδ, hfre⟩ := mem_frechetSubgradSet_iff.1 hv ε' hε'
  set t : ℝ := min (1 / 2)
    (min (δ / (2 * (‖y - x‖ + 1))) (ε / (2 * ((|ρ| + 1) * (‖y - x‖ ^ 2 + 1)))))
  have ht_pos : 0 < t := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_le1 : t ≤ 1 := ht_le_half.trans (by norm_num)
  have ht_delta : t ≤ δ / (2 * (‖y - x‖ + 1)) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have ht_eps : t ≤ ε / (2 * ((|ρ| + 1) * (‖y - x‖ ^ 2 + 1))) :=
    (min_le_right _ _).trans (min_le_right _ _)
  set z : E := (1 - t) • x + t • y
  have hz_sub : z - x = t • (y - x) := by
    simp only [z, sub_smul, one_smul, smul_sub]
    abel
  have hz_norm : ‖z - x‖ < δ := by
    rw [hz_sub, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have hmul : t * ‖y - x‖ ≤ (δ / (2 * (‖y - x‖ + 1))) * ‖y - x‖ :=
      mul_le_mul_of_nonneg_right ht_delta (norm_nonneg _)
    have hbound : (δ / (2 * (‖y - x‖ + 1))) * ‖y - x‖ < δ := by
      have hpos : 0 < ‖y - x‖ + 1 := by positivity
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (‖y - x‖ + 1))]
      nlinarith
    exact hmul.trans_lt hbound
  have h1 : f x + ⟪v, z - x⟫ - ε' * ‖z - x‖ ≤ f z := hfre z hz_norm
  rw [hz_sub, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le] at h1
  have h2 : f z ≤ (1 - t) * f x + t * f y + (ρ / 2) * (1 - t) * t * ‖x - y‖ ^ 2 :=
    NonsmoothOptimization.isWeaklyConvex_iff_secant.1 hf x y (sub_nonneg.2 ht_le1) ht_pos.le
      (sub_add_cancel 1 t)
  rw [norm_sub_rev x y] at h2
  have hneg_ρ : -(ρ / 2) ≤ |ρ| / 2 := by linarith [neg_le_abs ρ]
  have hρ_mul : (-(ρ / 2)) * (t ^ 2 * ‖y - x‖ ^ 2) ≤ (|ρ| / 2) * (t ^ 2 * ‖y - x‖ ^ 2) :=
    mul_le_mul_of_nonneg_right hneg_ρ (mul_nonneg (sq_nonneg t) (sq_nonneg _))
  have hρ : (ρ / 2) * (1 - t) * t * ‖y - x‖ ^ 2 ≤
      t * ((ρ / 2) * ‖y - x‖ ^ 2 + t * (|ρ| / 2) * ‖y - x‖ ^ 2) := by
    have hexp : (ρ / 2) * (1 - t) * t * ‖y - x‖ ^ 2 =
        t * ((ρ / 2) * ‖y - x‖ ^ 2) + (-(ρ / 2)) * (t ^ 2 * ‖y - x‖ ^ 2) := by ring
    linarith [show t * (t * (|ρ| / 2) * ‖y - x‖ ^ 2) = (|ρ| / 2) * (t ^ 2 * ‖y - x‖ ^ 2) by ring]
  have hcomb : t * (f x + ⟪v, y - x⟫ - (ρ / 2) * ‖y - x‖ ^ 2) ≤
      t * (f y + ε' * ‖y - x‖ + t * (|ρ| / 2) * ‖y - x‖ ^ 2) := by
    linarith [show t * (f x + ⟪v, y - x⟫ - (ρ / 2) * ‖y - x‖ ^ 2) =
      f x - (1 - t) * f x + t * ⟪v, y - x⟫ - t * ((ρ / 2) * ‖y - x‖ ^ 2) by ring,
      show t * (f y + ε' * ‖y - x‖ + t * (|ρ| / 2) * ‖y - x‖ ^ 2) =
        t * f y + ε' * (t * ‖y - x‖) + t * (t * (|ρ| / 2) * ‖y - x‖ ^ 2) by ring]
  have hdiv : f x + ⟪v, y - x⟫ - (ρ / 2) * ‖y - x‖ ^ 2 ≤
      f y + ε' * ‖y - x‖ + t * (|ρ| / 2) * ‖y - x‖ ^ 2 :=
    le_of_mul_le_mul_left hcomb ht_pos
  have hterm1 : ε' * ‖y - x‖ < ε / 2 := by
    simp only [ε']
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity : 0 < 2 * (‖y - x‖ + 1)) (by norm_num)]
    nlinarith
  have hterm2 : t * (|ρ| / 2) * ‖y - x‖ ^ 2 < ε / 2 := by
    have hmul : t * ((|ρ| / 2) * ‖y - x‖ ^ 2) ≤
        (ε / (2 * ((|ρ| + 1) * (‖y - x‖ ^ 2 + 1)))) * ((|ρ| / 2) * ‖y - x‖ ^ 2) :=
      mul_le_mul_of_nonneg_right ht_eps (by positivity)
    have hlt : (ε / (2 * ((|ρ| + 1) * (‖y - x‖ ^ 2 + 1)))) * ((|ρ| / 2) * ‖y - x‖ ^ 2) <
        ε / 2 := by
      have hden : 0 < 2 * ((|ρ| + 1) * (‖y - x‖ ^ 2 + 1)) := by positivity
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ hden (by norm_num)]
      have hnonneg : (|ρ| / 2) * ‖y - x‖ ^ 2 < (|ρ| + 1) * (‖y - x‖ ^ 2 + 1) := by
        nlinarith [abs_nonneg ρ, sq_nonneg ‖y - x‖]
      nlinarith
    linarith
  linarith

variable [CompleteSpace E]

/-- Every Clarke subgradient of a continuous `ρ`-weakly convex function is a Fréchet
subgradient. -/
theorem clarkeGradSet_subset_frechetSubgradSet {ρ : ℝ} {f : E → ℝ}
    (hf : NonsmoothOptimization.IsWeaklyConvex ρ f) (hcont : Continuous f) (x : E) :
    NonsmoothOptimization.clarkeGradSet f x ⊆ frechetSubgradSet f x := by
  intro v hv
  rw [mem_frechetSubgradSet_iff]
  intro ε hε
  refine ⟨2 * ε / (|ρ| + 1), by positivity, fun y hy ↦ ?_⟩
  have hsub := hf.subgradient_le hcont hv y
  have hquad : (ρ / 2) * ‖y - x‖ ^ 2 ≤ ε * ‖y - x‖ := by
    have hρ : ρ / 2 ≤ |ρ| / 2 := div_le_div_of_nonneg_right (le_abs_self ρ) (by norm_num)
    have hnorm : (|ρ| / 2) * ‖y - x‖ ≤ ε := by
      have hlt : (|ρ| / 2) * ‖y - x‖ ≤ (|ρ| / 2) * (2 * ε / (|ρ| + 1)) :=
        mul_le_mul_of_nonneg_left hy.le (by positivity)
      have hbd : (|ρ| / 2) * (2 * ε / (|ρ| + 1)) ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity : 0 < |ρ| + 1)]
        nlinarith [abs_nonneg ρ]
      exact hlt.trans hbd
    calc (ρ / 2) * ‖y - x‖ ^ 2
        ≤ (|ρ| / 2) * ‖y - x‖ ^ 2 := mul_le_mul_of_nonneg_right hρ (sq_nonneg _)
      _ = ((|ρ| / 2) * ‖y - x‖) * ‖y - x‖ := by ring
      _ ≤ ε * ‖y - x‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
  linarith

/-- Proximal subgradient inclusion into `frechetSubgradSet`. -/
theorem smul_sub_proximalMap_mem_frechetSubgradSet {ρ : ℝ} {f : E → ℝ} {γ : ℝ≥0}
    (hf : NonsmoothOptimization.IsWeaklyConvex ρ f) (hcont : Continuous f)
    (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ)) (x : E) :
    (γ : ℝ)⁻¹ • (x - TauCeti.proximalMap (fun z ↦ (f z : EReal)) γ x) ∈
      frechetSubgradSet f (TauCeti.proximalMap (fun z ↦ (f z : EReal)) γ x) :=
  clarkeGradSet_subset_frechetSubgradSet hf hcont _
    (NonsmoothOptimization.smul_sub_proximalMap_mem_clarkeGradSet hf hcont hγ hργ x)

/-- `(1 - ρ * γ)⁻¹`-Lipschitz continuity of the proximal map of a continuous `ρ`-weakly convex
function when `0 < γ` and `0 < 1 - ρ * γ` (`SLDC_arxiv_v3.tex` L397). -/
theorem norm_proximalMap_sub_le_of_isWeaklyConvex {ρ : ℝ} {f : E → ℝ} {γ : ℝ≥0}
    (hf : NonsmoothOptimization.IsWeaklyConvex ρ f) (hcont : Continuous f)
    (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ)) (x₁ x₂ : E) :
    ‖TauCeti.proximalMap (fun z ↦ (f z : EReal)) γ x₁ -
        TauCeti.proximalMap (fun z ↦ (f z : EReal)) γ x₂‖ ≤
      (1 - ρ * (γ : ℝ))⁻¹ * ‖x₁ - x₂‖ := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  set p₁ := TauCeti.proximalMap (fun z ↦ (f z : EReal)) γ x₁
  set p₂ := TauCeti.proximalMap (fun z ↦ (f z : EReal)) γ x₂
  have hv₁ := NonsmoothOptimization.smul_sub_proximalMap_mem_clarkeGradSet hf hcont hγ hργ x₁
  have hv₂ := NonsmoothOptimization.smul_sub_proximalMap_mem_clarkeGradSet hf hcont hγ hργ x₂
  have h1 := hf.subgradient_le hcont hv₁ p₂
  have h2 := hf.subgradient_le hcont hv₂ p₁
  change f p₁ + ⟪(γ : ℝ)⁻¹ • (x₁ - p₁), p₂ - p₁⟫ - (ρ / 2) * ‖p₂ - p₁‖ ^ 2 ≤ f p₂ at h1
  change f p₂ + ⟪(γ : ℝ)⁻¹ • (x₂ - p₂), p₁ - p₂⟫ - (ρ / 2) * ‖p₁ - p₂‖ ^ 2 ≤ f p₁ at h2
  rw [norm_sub_rev p₂ p₁] at h1
  have hsub_inner :
      ⟪(γ : ℝ)⁻¹ • (x₁ - p₁), p₂ - p₁⟫ + ⟪(γ : ℝ)⁻¹ • (x₂ - p₂), p₁ - p₂⟫ =
        (γ : ℝ)⁻¹ * (‖p₁ - p₂‖ ^ 2 - ⟪x₁ - x₂, p₁ - p₂⟫) := by
    have hneg : p₂ - p₁ = -(p₁ - p₂) := by abel
    have hvec : (x₂ - p₂) - (x₁ - p₁) = (p₁ - p₂) - (x₁ - x₂) := by abel
    rw [hneg, inner_neg_right, real_inner_smul_left, real_inner_smul_left]
    have hlin : -((γ : ℝ)⁻¹ * ⟪x₁ - p₁, p₁ - p₂⟫) + (γ : ℝ)⁻¹ * ⟪x₂ - p₂, p₁ - p₂⟫ =
        (γ : ℝ)⁻¹ * ⟪(x₂ - p₂) - (x₁ - p₁), p₁ - p₂⟫ := by
      simp only [inner_sub_left]
      ring
    rw [hlin, hvec, inner_sub_left, real_inner_self_eq_norm_sq]
  have hsum_le : (γ : ℝ)⁻¹ * (‖p₁ - p₂‖ ^ 2 - ⟪x₁ - x₂, p₁ - p₂⟫) - ρ * ‖p₁ - p₂‖ ^ 2 ≤ 0 := by
    linarith
  have hle_inner : (1 - ρ * (γ : ℝ)) * ‖p₁ - p₂‖ ^ 2 ≤ ⟪x₁ - x₂, p₁ - p₂⟫ := by
    have hmul : (γ : ℝ) * ((γ : ℝ)⁻¹ * (‖p₁ - p₂‖ ^ 2 - ⟪x₁ - x₂, p₁ - p₂⟫) -
        ρ * ‖p₁ - p₂‖ ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hγ'.le hsum_le
    have hsimp : (γ : ℝ) * ((γ : ℝ)⁻¹ * (‖p₁ - p₂‖ ^ 2 - ⟪x₁ - x₂, p₁ - p₂⟫) -
        ρ * ‖p₁ - p₂‖ ^ 2) =
        (1 - ρ * (γ : ℝ)) * ‖p₁ - p₂‖ ^ 2 - ⟪x₁ - x₂, p₁ - p₂⟫ := by
      field_simp [hγ'.ne']
      ring
    linarith
  have hcs := hle_inner.trans (real_inner_le_norm (x₁ - x₂) (p₁ - p₂))
  by_cases hp : p₁ = p₂
  · rw [hp, sub_self, norm_zero]
    positivity
  · have hp_pos : 0 < ‖p₁ - p₂‖ := norm_pos_iff.2 (sub_ne_zero.2 hp)
    have hmul_le : (1 - ρ * (γ : ℝ)) * ‖p₁ - p₂‖ ≤ ‖x₁ - x₂‖ :=
      le_of_mul_le_mul_right (by linarith [show (1 - ρ * (γ : ℝ)) * ‖p₁ - p₂‖ * ‖p₁ - p₂‖ =
        (1 - ρ * (γ : ℝ)) * ‖p₁ - p₂‖ ^ 2 by ring]) hp_pos
    exact (le_inv_mul_iff₀ hργ).2 hmul_le

/-- Continuity of the proximal map of a continuous `ρ`-weakly convex function. -/
theorem continuous_proximalMap_of_isWeaklyConvex {ρ : ℝ} {f : E → ℝ} {γ : ℝ≥0}
    (hf : NonsmoothOptimization.IsWeaklyConvex ρ f) (hcont : Continuous f)
    (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ)) :
    Continuous (TauCeti.proximalMap (fun z ↦ (f z : EReal)) γ) := by
  have hlip : LipschitzWith (Real.toNNReal (1 - ρ * (γ : ℝ))⁻¹)
      (TauCeti.proximalMap (fun z ↦ (f z : EReal)) γ) :=
    LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (inv_nonneg.2 hργ.le)]
      exact norm_proximalMap_sub_le_of_isWeaklyConvex hf hcont hγ hργ x₁ x₂
  exact hlip.continuous

/-- Smoothness (`HasLipschitzGrad`) of the Moreau envelope of a continuous `ρ`-weakly convex
function (`ρ ≥ 0`) with sharp parameter `((γ : ℝ) - (γ : ℝ) ^ 2 * ρ)⁻¹`. -/
theorem hasLipschitzGrad_moreauEnvelope_of_isWeaklyConvex {ρ : ℝ} {f : E → ℝ} {γ : ℝ≥0}
    (hf : NonsmoothOptimization.IsWeaklyConvex ρ f) (hcont : Continuous f)
    (hρ : 0 ≤ ρ) (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ)) :
    TauCeti.HasLipschitzGrad ((γ : ℝ) - (γ : ℝ) ^ 2 * ρ)⁻¹
      (TauCeti.moreauEnvelope (fun z ↦ (f z : EReal)) γ)
      (fun x ↦ (γ : ℝ)⁻¹ • (x - TauCeti.proximalMap (fun z ↦ (f z : EReal)) γ x)) := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  have hden : 0 < (γ : ℝ) - (γ : ℝ) ^ 2 * ρ := by nlinarith
  have hL_nn : 0 ≤ ((γ : ℝ) - (γ : ℝ) ^ 2 * ρ)⁻¹ := inv_nonneg.2 hden.le
  refine ⟨hL_nn, fun x ↦ ?_, fun x y ↦ ?_⟩
  · exact Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.1
      (NonsmoothOptimization.hasGradientAt_moreauEnvelope_of_isWeaklyConvex hf hcont hγ hργ x)
  · have hlip := (NonsmoothOptimization.lipschitzWith_gradient_moreauEnvelope_of_isWeaklyConvex
      hf hcont hγ hργ).dist_le_mul x y
    rw [dist_eq_norm, dist_eq_norm,
      NonsmoothOptimization.gradient_moreauEnvelope_of_isWeaklyConvex hf hcont hγ hργ x,
      NonsmoothOptimization.gradient_moreauEnvelope_of_isWeaklyConvex hf hcont hγ hργ y] at hlip
    have hmax_le : (Real.toNNReal (max (γ : ℝ)⁻¹ (|ρ| / (1 - ρ * (γ : ℝ)))) : ℝ) ≤
        ((γ : ℝ) - (γ : ℝ) ^ 2 * ρ)⁻¹ := by
      have h1 : (γ : ℝ)⁻¹ ≤ ((γ : ℝ) - (γ : ℝ) ^ 2 * ρ)⁻¹ :=
        inv_anti₀ hden (by nlinarith [sq_nonneg (γ : ℝ)])
      have h2 : |ρ| / (1 - ρ * (γ : ℝ)) ≤ ((γ : ℝ) - (γ : ℝ) ^ 2 * ρ)⁻¹ := by
        have hρ_inv : ρ ≤ (γ : ℝ)⁻¹ := by
          rw [← one_div]
          exact (le_div_iff₀ hγ').2 (by linarith)
        calc |ρ| / (1 - ρ * (γ : ℝ))
            = ρ / (1 - ρ * (γ : ℝ)) := by rw [abs_of_nonneg hρ]
          _ ≤ (γ : ℝ)⁻¹ / (1 - ρ * (γ : ℝ)) := div_le_div_of_nonneg_right hρ_inv hργ.le
          _ = ((γ : ℝ) - (γ : ℝ) ^ 2 * ρ)⁻¹ := by
              rw [show (γ : ℝ) - (γ : ℝ) ^ 2 * ρ = (γ : ℝ) * (1 - ρ * (γ : ℝ)) by ring,
                mul_inv, div_eq_mul_inv]
      have hmax_nn : 0 ≤ max (γ : ℝ)⁻¹ (|ρ| / (1 - ρ * (γ : ℝ))) :=
        le_trans (by positivity) (le_max_left _ _)
      rw [Real.coe_toNNReal _ hmax_nn]
      exact max_le h1 h2
    exact hlip.trans (mul_le_mul_of_nonneg_right hmax_le (norm_nonneg _))

/-- **Repaired Proposition 1** (`\label{prop:1}` in `SLDC_arxiv_v3.tex`, L410--412):
for continuous `δ_ϕ`- and `δ_ψ`-weakly convex functions (`0 ≤ δ_ϕ, 0 ≤ δ_ψ`) and `γ > 0`
satisfying `0 < 1 - δ_ϕ * γ` and `0 < 1 - δ_ψ * γ`, the Moreau envelope difference
`moreauApprox γ Φ Ψ` has Lipschitz gradient `moreauApproxGrad γ Φ Ψ` with constant
`((γ : ℝ) - (γ : ℝ) ^ 2 * δ_ϕ)⁻¹ + ((γ : ℝ) - (γ : ℝ) ^ 2 * δ_ψ)⁻¹`. -/
theorem hasLipschitzGrad_moreauApprox_repaired {δ_ϕ δ_ψ : ℝ} {Φ Ψ : E → ℝ} {γ : ℝ≥0}
    (hΦ : NonsmoothOptimization.IsWeaklyConvex δ_ϕ Φ)
    (hΨ : NonsmoothOptimization.IsWeaklyConvex δ_ψ Ψ)
    (hΦ_cont : Continuous Φ) (hΨ_cont : Continuous Ψ)
    (hδ_ϕ : 0 ≤ δ_ϕ) (hδ_ψ : 0 ≤ δ_ψ)
    (hγ : 0 < γ) (hγϕ : 0 < 1 - δ_ϕ * (γ : ℝ)) (hγψ : 0 < 1 - δ_ψ * (γ : ℝ)) :
    TauCeti.HasLipschitzGrad
      (((γ : ℝ) - (γ : ℝ) ^ 2 * δ_ϕ)⁻¹ + ((γ : ℝ) - (γ : ℝ) ^ 2 * δ_ψ)⁻¹)
      (moreauApprox γ Φ Ψ) (moreauApproxGrad γ Φ Ψ) := by
  have h1 := hasLipschitzGrad_moreauEnvelope_of_isWeaklyConvex hΦ hΦ_cont hδ_ϕ hγ hγϕ
  have h2 := hasLipschitzGrad_moreauEnvelope_of_isWeaklyConvex hΨ hΨ_cont hδ_ψ hγ hγψ
  refine ⟨add_nonneg h1.nonneg h2.nonneg, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hfd := (h1.hasFDerivAt x).sub (h2.hasFDerivAt x)
    have hfun : moreauApprox γ Φ Ψ =
        TauCeti.moreauEnvelope (fun z ↦ (Φ z : EReal)) γ -
          TauCeti.moreauEnvelope (fun z ↦ (Ψ z : EReal)) γ := by
      ext z
      exact moreauApprox_def γ Φ Ψ z
    have hgrad : innerSL ℝ (moreauApproxGrad γ Φ Ψ x) =
        innerSL ℝ ((γ : ℝ)⁻¹ • (x - TauCeti.proximalMap (fun z ↦ (Φ z : EReal)) γ x)) -
          innerSL ℝ ((γ : ℝ)⁻¹ • (x - TauCeti.proximalMap (fun z ↦ (Ψ z : EReal)) γ x)) := by
      rw [moreauApproxGrad_eq_sub, map_sub]
    rwa [hfun, hgrad]
  · rw [moreauApproxGrad_eq_sub, moreauApproxGrad_eq_sub,
      show ∀ a₁ a₂ b₁ b₂ : E, (a₁ - b₁) - (a₂ - b₂) = (a₁ - a₂) - (b₁ - b₂) from
        fun _ _ _ _ ↦ by abel]
    calc ‖((γ : ℝ)⁻¹ • (x - TauCeti.proximalMap (fun z ↦ (Φ z : EReal)) γ x) -
            (γ : ℝ)⁻¹ • (y - TauCeti.proximalMap (fun z ↦ (Φ z : EReal)) γ y)) -
          ((γ : ℝ)⁻¹ • (x - TauCeti.proximalMap (fun z ↦ (Ψ z : EReal)) γ x) -
            (γ : ℝ)⁻¹ • (y - TauCeti.proximalMap (fun z ↦ (Ψ z : EReal)) γ y))‖
        ≤ ‖(γ : ℝ)⁻¹ • (x - TauCeti.proximalMap (fun z ↦ (Φ z : EReal)) γ x) -
            (γ : ℝ)⁻¹ • (y - TauCeti.proximalMap (fun z ↦ (Φ z : EReal)) γ y)‖ +
          ‖(γ : ℝ)⁻¹ • (x - TauCeti.proximalMap (fun z ↦ (Ψ z : EReal)) γ x) -
            (γ : ℝ)⁻¹ • (y - TauCeti.proximalMap (fun z ↦ (Ψ z : EReal)) γ y)‖ :=
          norm_sub_le _ _
      _ ≤ ((γ : ℝ) - (γ : ℝ) ^ 2 * δ_ϕ)⁻¹ * ‖x - y‖ +
            ((γ : ℝ) - (γ : ℝ) ^ 2 * δ_ψ)⁻¹ * ‖x - y‖ :=
          add_le_add (h1.lipschitz x y) (h2.lipschitz x y)
      _ = (((γ : ℝ) - (γ : ℝ) ^ 2 * δ_ϕ)⁻¹ + ((γ : ℝ) - (γ : ℝ) ^ 2 * δ_ψ)⁻¹) * ‖x - y‖ := by
          ring

/-- Symmetric `max`-corrected form of Proposition 1:
`moreauApprox γ Φ Ψ` is `(2 / (γ - γ^2 * max δ_ϕ δ_ψ))`-smooth. -/
theorem hasLipschitzGrad_moreauApprox_max {δ_ϕ δ_ψ : ℝ} {Φ Ψ : E → ℝ} {γ : ℝ≥0}
    (hΦ : NonsmoothOptimization.IsWeaklyConvex δ_ϕ Φ)
    (hΨ : NonsmoothOptimization.IsWeaklyConvex δ_ψ Ψ)
    (hΦ_cont : Continuous Φ) (hΨ_cont : Continuous Ψ)
    (hδ_ϕ : 0 ≤ δ_ϕ) (hδ_ψ : 0 ≤ δ_ψ)
    (hγ : 0 < γ) (hγϕ : 0 < 1 - δ_ϕ * (γ : ℝ)) (hγψ : 0 < 1 - δ_ψ * (γ : ℝ)) :
    TauCeti.HasLipschitzGrad (2 / ((γ : ℝ) - (γ : ℝ) ^ 2 * max δ_ϕ δ_ψ))
      (moreauApprox γ Φ Ψ) (moreauApproxGrad γ Φ Ψ) := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  have hden_max : 0 < (γ : ℝ) - (γ : ℝ) ^ 2 * max δ_ϕ δ_ψ := by
    rcases le_total δ_ϕ δ_ψ with h | h <;>
      [rw [max_eq_right h]; rw [max_eq_left h]] <;> nlinarith
  have hle1 : ((γ : ℝ) - (γ : ℝ) ^ 2 * δ_ϕ)⁻¹ ≤ ((γ : ℝ) - (γ : ℝ) ^ 2 * max δ_ϕ δ_ψ)⁻¹ :=
    inv_anti₀ hden_max (by nlinarith [le_max_left δ_ϕ δ_ψ, sq_nonneg (γ : ℝ)])
  have hle2 : ((γ : ℝ) - (γ : ℝ) ^ 2 * δ_ψ)⁻¹ ≤ ((γ : ℝ) - (γ : ℝ) ^ 2 * max δ_ϕ δ_ψ)⁻¹ :=
    inv_anti₀ hden_max (by nlinarith [le_max_right δ_ϕ δ_ψ, sq_nonneg (γ : ℝ)])
  refine (hasLipschitzGrad_moreauApprox_repaired hΦ hΨ hΦ_cont hΨ_cont hδ_ϕ hδ_ψ hγ hγϕ hγψ).mono
    ?_
  rw [div_eq_mul_inv, two_mul]
  exact add_le_add hle1 hle2

end WeakConvexityBridges

/-! ### Weak Convexity of `dmaxPhi` and Lemma 1 -/

section DMaxAndLemma1

/-- Under `hY_ne`, `hY_comp`, `hϕ_wc`, and slice continuity `hϕ_contY`, the pointwise supremum
`dmaxPhi ϕ Y` is `δ_ϕ`-weakly convex. -/
theorem isWeaklyConvex_dmaxPhi {Hₓ Hᵧ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ]
    [TopologicalSpace Hᵧ]
    {ϕ : Hₓ → Hᵧ → ℝ} {Y : Set Hᵧ} {δ_ϕ : ℝ}
    (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y)
    (hϕ_wc : ∀ y ∈ Y, NonsmoothOptimization.IsWeaklyConvex δ_ϕ (fun x ↦ ϕ x y))
    (hϕ_contY : ∀ x, ContinuousOn (ϕ x) Y) :
    NonsmoothOptimization.IsWeaklyConvex δ_ϕ (dmaxPhi ϕ Y) := by
  have : Nonempty Y := hY_ne.to_subtype
  have hbd : ∀ x ∈ Set.univ, BddAbove (Set.range fun y : Y ↦ ϕ x y.1) := fun x _ ↦ by
    have himg : Set.range (fun y : Y ↦ ϕ x y.1) = (ϕ x) '' Y := by
      ext r
      simp
    rw [himg]
    exact (hY_comp.image_of_continuousOn (hϕ_contY x)).bddAbove
  have hi := NonsmoothOptimization.IsWeaklyConvexOn.iSup (E := Hₓ) (ι := Y) convex_univ
    (fun y ↦ (hϕ_wc y.1 y.2).isWeaklyConvexOn convex_univ) hbd
  have heq : (fun x ↦ ⨆ y : Y, ϕ x y.1) = dmaxPhi ϕ Y := by
    ext x
    rw [dmaxPhi_def, show (ϕ x) '' Y = Set.range (fun y : Y ↦ ϕ x y.1) by ext r; simp]
    rfl
  rwa [heq] at hi

/-- Continuity of `dmaxPhi ϕ Y` on a finite-dimensional space `Hₓ`. -/
theorem continuous_dmaxPhi {Hₓ Hᵧ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ] [FiniteDimensional ℝ Hₓ]
    [TopologicalSpace Hᵧ]
    {ϕ : Hₓ → Hᵧ → ℝ} {Y : Set Hᵧ} {δ_ϕ : ℝ}
    (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y)
    (hϕ_wc : ∀ y ∈ Y, NonsmoothOptimization.IsWeaklyConvex δ_ϕ (fun x ↦ ϕ x y))
    (hϕ_contY : ∀ x, ContinuousOn (ϕ x) Y) :
    Continuous (dmaxPhi ϕ Y) :=
  continuous_of_isWeaklyConvex (isWeaklyConvex_dmaxPhi hY_ne hY_comp hϕ_wc hϕ_contY)

private lemma sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {f : Ω → ℝ}
    (hf_meas : AEMeasurable f P) (hf_sq : Integrable (fun ω ↦ (f ω) ^ 2) P) :
    Integrable f P ∧ (∫ ω, f ω ∂P) ^ 2 ≤ ∫ ω, (f ω) ^ 2 ∂P := by
  have hf_lp : MemLp f 2 P := (memLp_two_iff_integrable_sq hf_meas.aestronglyMeasurable).2 hf_sq
  have hf_int : Integrable f P := hf_lp.integrable one_le_two
  refine ⟨hf_int, ?_⟩
  set μ : ℝ := ∫ ω, f ω ∂P
  have hsq_nonneg : 0 ≤ ∫ ω, (f ω - μ) ^ 2 ∂P :=
    integral_nonneg fun ω ↦ sq_nonneg _
  have h12 : Integrable (fun ω ↦ (f ω) ^ 2 - 2 * μ * f ω) P :=
    hf_sq.sub (hf_int.const_mul (2 * μ))
  have hexp : ∫ ω, (f ω - μ) ^ 2 ∂P =
      ∫ ω, ((f ω) ^ 2 - 2 * μ * f ω + μ ^ 2) ∂P :=
    integral_congr_ae (Eventually.of_forall fun ω ↦ by ring)
  have hsplit1 : ∫ ω, ((f ω) ^ 2 - 2 * μ * f ω + μ ^ 2) ∂P =
      (∫ ω, ((f ω) ^ 2 - 2 * μ * f ω) ∂P) + ∫ _ : Ω, (μ ^ 2 : ℝ) ∂P :=
    integral_add h12 (integrable_const (μ ^ 2))
  have hsplit2 : ∫ ω, ((f ω) ^ 2 - 2 * μ * f ω) ∂P =
      (∫ ω, (f ω) ^ 2 ∂P) - ∫ ω, 2 * μ * f ω ∂P :=
    integral_sub hf_sq (hf_int.const_mul (2 * μ))
  rw [hexp, hsplit1, hsplit2, integral_const_mul, integral_const,
    probReal_univ, smul_eq_mul, one_mul] at hsq_nonneg
  change 0 ≤ (∫ ω, f ω ^ 2 ∂P) - 2 * μ * μ + μ ^ 2 at hsq_nonneg
  linarith

/-- Jensen's inequality for `L^2` bounded nonnegative real-valued functions on a probability
space: if `∫ f^2 ≤ r^2` with `0 ≤ r`, then `Integrable f P` and `∫ f ≤ r`. -/
theorem integrable_and_integral_le_of_integral_sq_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {f : Ω → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hf_meas : AEMeasurable f P) (hf_sq : Integrable (fun ω ↦ (f ω) ^ 2) P)
    (hbd : ∫ ω, (f ω) ^ 2 ∂P ≤ r ^ 2) :
    Integrable f P ∧ ∫ ω, f ω ∂P ≤ r := by
  obtain ⟨hint, hj⟩ := sq_integral_le_integral_sq P hf_meas hf_sq
  exact ⟨hint, (abs_le_of_sq_le_sq' (hj.trans hbd) hr).2⟩

/-- **Lemma 1** (`\label{lem:1}` in `SLDC_arxiv_v3.tex`, L416--418; Yao--Lin--Yang 2022 Lemma 3):
if `Φ, Ψ` are `δ_ϕ, δ_ψ`-weakly convex with `0 < γ`, `0 < 1 - δ_ϕ * γ`, `0 < 1 - δ_ψ * γ`,
`E‖∇ F_γ(x)‖^2 ≤ min{1, γ^{-2}} ε^2 / 4`, and either `E‖x' - prox_{γ Φ}(x)‖^2 ≤ ε^2 / 4` or
`E‖x' - prox_{γ Ψ}(x)‖^2 ≤ ε^2 / 4`, then `x'` is a nearly `ε`-critical point of `Φ - Ψ`. -/
theorem isNearlyEpsCritical_of_moreau_bound
    {Hₓ Ω : Type*} [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ] [CompleteSpace Hₓ]
    [SecondCountableTopology Hₓ] [MeasurableSpace Hₓ] [BorelSpace Hₓ]
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {Φ Ψ : Hₓ → ℝ} {δ_ϕ δ_ψ ε : ℝ} {γ : ℝ≥0} {x x' : Ω → Hₓ}
    (hΦ : NonsmoothOptimization.IsWeaklyConvex δ_ϕ Φ)
    (hΨ : NonsmoothOptimization.IsWeaklyConvex δ_ψ Ψ)
    (hΦ_cont : Continuous Φ) (hΨ_cont : Continuous Ψ)
    (hγ : 0 < γ) (hγϕ : 0 < 1 - δ_ϕ * (γ : ℝ)) (hγψ : 0 < 1 - δ_ψ * (γ : ℝ))
    (hε : 0 < ε) (hx_meas : AEMeasurable x P) (hx'_meas : AEMeasurable x' P)
    (hint_g : Integrable (fun ω ↦ ‖moreauApproxGrad γ Φ Ψ (x ω)‖ ^ 2) P)
    (hbd_g : ∫ ω, ‖moreauApproxGrad γ Φ Ψ (x ω)‖ ^ 2 ∂P ≤ min 1 ((γ : ℝ)⁻¹ ^ 2) * (ε ^ 2 / 4))
    (hprox :
      (Integrable (fun ω ↦ ‖x' ω - TauCeti.proximalMap (fun z ↦ (Φ z : EReal)) γ (x ω)‖ ^ 2) P ∧
        ∫ ω, ‖x' ω - TauCeti.proximalMap (fun z ↦ (Φ z : EReal)) γ (x ω)‖ ^ 2 ∂P ≤ ε ^ 2 / 4) ∨
      (Integrable (fun ω ↦ ‖x' ω - TauCeti.proximalMap (fun z ↦ (Ψ z : EReal)) γ (x ω)‖ ^ 2) P ∧
        ∫ ω, ‖x' ω - TauCeti.proximalMap (fun z ↦ (Ψ z : EReal)) γ (x ω)‖ ^ 2 ∂P ≤ ε ^ 2 / 4)) :
    IsNearlyEpsCritical P Φ Ψ ε x' := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  set pΦ : Hₓ → Hₓ := TauCeti.proximalMap (fun z ↦ (Φ z : EReal)) γ
  set pΨ : Hₓ → Hₓ := TauCeti.proximalMap (fun z ↦ (Ψ z : EReal)) γ
  have hpΦ_cont : Continuous pΦ := continuous_proximalMap_of_isWeaklyConvex hΦ hΦ_cont hγ hγϕ
  have hpΨ_cont : Continuous pΨ := continuous_proximalMap_of_isWeaklyConvex hΨ hΨ_cont hγ hγψ
  have hg_cont : Continuous (moreauApproxGrad γ Φ Ψ) := by
    have heq : moreauApproxGrad γ Φ Ψ =
        fun z ↦ (γ : ℝ)⁻¹ • (pΨ z - pΦ z) := by
      ext z
      exact moreauApproxGrad_def γ Φ Ψ z
    rw [heq]
    exact continuous_const.smul (hpΨ_cont.sub hpΦ_cont)
  have hg_meas : AEMeasurable (fun ω ↦ ‖moreauApproxGrad γ Φ Ψ (x ω)‖) P :=
    (continuous_norm.comp hg_cont).measurable.comp_aemeasurable hx_meas
  have hbd_g1 : ∫ ω, ‖moreauApproxGrad γ Φ Ψ (x ω)‖ ^ 2 ∂P ≤ (ε / 2) ^ 2 :=
    hbd_g.trans (by
      have := mul_le_mul_of_nonneg_right (min_le_left 1 ((γ : ℝ)⁻¹ ^ 2))
        (by positivity : 0 ≤ ε ^ 2 / 4)
      linarith [show (1 : ℝ) * (ε ^ 2 / 4) = (ε / 2) ^ 2 by ring])
  have hbd_g2 : ∫ ω, ‖moreauApproxGrad γ Φ Ψ (x ω)‖ ^ 2 ∂P ≤ ((γ : ℝ)⁻¹ * (ε / 2)) ^ 2 :=
    hbd_g.trans (by
      have := mul_le_mul_of_nonneg_right (min_le_right 1 ((γ : ℝ)⁻¹ ^ 2))
        (by positivity : 0 ≤ ε ^ 2 / 4)
      linarith [show (γ : ℝ)⁻¹ ^ 2 * (ε ^ 2 / 4) = ((γ : ℝ)⁻¹ * (ε / 2)) ^ 2 by ring])
  obtain ⟨hint_g1, hE_g⟩ :=
    integrable_and_integral_le_of_integral_sq_le P (by positivity) hg_meas hint_g hbd_g1
  have hE_g2 : ∫ ω, ‖moreauApproxGrad γ Φ Ψ (x ω)‖ ∂P ≤ (γ : ℝ)⁻¹ * (ε / 2) :=
    (integrable_and_integral_le_of_integral_sq_le P (by positivity) hg_meas hint_g hbd_g2).2
  have hE_gam_g : (γ : ℝ) * ∫ ω, ‖moreauApproxGrad γ Φ Ψ (x ω)‖ ∂P ≤ ε / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hE_g2 hγ'.le
    rwa [← mul_assoc, mul_inv_cancel₀ hγ'.ne', one_mul] at hmul
  have hpΦ_meas : AEMeasurable (fun ω ↦ ‖x' ω - pΦ (x ω)‖) P :=
    continuous_norm.measurable.comp_aemeasurable
      (hx'_meas.sub (hpΦ_cont.measurable.comp_aemeasurable hx_meas))
  have hpΨ_meas : AEMeasurable (fun ω ↦ ‖x' ω - pΨ (x ω)‖) P :=
    continuous_norm.measurable.comp_aemeasurable
      (hx'_meas.sub (hpΨ_cont.measurable.comp_aemeasurable hx_meas))
  have hdiff_prox :
      ∀ ω, pΦ (x ω) - pΨ (x ω) = -(γ : ℝ) • moreauApproxGrad γ Φ Ψ (x ω) := fun ω ↦ by
    rw [moreauApproxGrad_def, neg_smul, smul_inv_smul₀ hγ'.ne', neg_sub]
  refine ⟨hε, fun ω ↦ moreauApproxGrad γ Φ Ψ (x ω), fun ω ↦ pΦ (x ω), fun ω ↦ pΨ (x ω),
    fun ω ↦ ⟨(γ : ℝ)⁻¹ • (x ω - pΦ (x ω)),
      smul_sub_proximalMap_mem_frechetSubgradSet hΦ hΦ_cont hγ hγϕ (x ω),
      (γ : ℝ)⁻¹ • (x ω - pΨ (x ω)),
      smul_sub_proximalMap_mem_frechetSubgradSet hΨ hΨ_cont hγ hγψ (x ω),
      moreauApproxGrad_eq_sub γ Φ Ψ (x ω)⟩,
    hint_g1, ?_⟩
  have hbd_half : (ε / 2) ^ 2 = ε ^ 2 / 4 := by ring
  rcases hprox with ⟨hint_sq, hbd_sq⟩ | ⟨hint_sq, hbd_sq⟩
  · obtain ⟨hint_1, hE_1⟩ := integrable_and_integral_le_of_integral_sq_le P (r := ε / 2)
      (by positivity) hpΦ_meas hint_sq (by linarith)
    have hpt_le : ∀ ω, ‖x' ω - pΨ (x ω)‖ ≤
        ‖x' ω - pΦ (x ω)‖ + (γ : ℝ) * ‖moreauApproxGrad γ Φ Ψ (x ω)‖ := fun ω ↦ by
      calc ‖x' ω - pΨ (x ω)‖
          = ‖(x' ω - pΦ (x ω)) + (pΦ (x ω) - pΨ (x ω))‖ := by congr 1; abel
        _ ≤ ‖x' ω - pΦ (x ω)‖ + ‖pΦ (x ω) - pΨ (x ω)‖ := norm_add_le _ _
        _ = ‖x' ω - pΦ (x ω)‖ + (γ : ℝ) * ‖moreauApproxGrad γ Φ Ψ (x ω)‖ := by
            rw [hdiff_prox, norm_smul, norm_neg, Real.norm_of_nonneg hγ'.le]
    have hint_rhs : Integrable
        (fun ω ↦ ‖x' ω - pΦ (x ω)‖ + (γ : ℝ) * ‖moreauApproxGrad γ Φ Ψ (x ω)‖) P :=
      hint_1.add (hint_g1.const_mul (γ : ℝ))
    have hint_2 : Integrable (fun ω ↦ ‖x' ω - pΨ (x ω)‖) P :=
      hint_rhs.mono' hpΨ_meas.aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact hpt_le ω)
    have hE_2 : ∫ ω, ‖x' ω - pΨ (x ω)‖ ∂P ≤ ε := by
      have hmono := integral_mono hint_2 hint_rhs hpt_le
      have hsum : ∫ ω, (‖x' ω - pΦ (x ω)‖ + (γ : ℝ) * ‖moreauApproxGrad γ Φ Ψ (x ω)‖) ∂P =
          (∫ ω, ‖x' ω - pΦ (x ω)‖ ∂P) +
            (γ : ℝ) * ∫ ω, ‖moreauApproxGrad γ Φ Ψ (x ω)‖ ∂P := by
        rw [integral_add hint_1 (hint_g1.const_mul (γ : ℝ)), integral_const_mul]
      linarith
    exact ⟨hint_1, hint_2, max_le (by linarith) (max_le (by linarith) hE_2)⟩
  · obtain ⟨hint_2, hE_2⟩ := integrable_and_integral_le_of_integral_sq_le P (r := ε / 2)
      (by positivity) hpΨ_meas hint_sq (by linarith)
    have hpt_le : ∀ ω, ‖x' ω - pΦ (x ω)‖ ≤
        ‖x' ω - pΨ (x ω)‖ + (γ : ℝ) * ‖moreauApproxGrad γ Φ Ψ (x ω)‖ := fun ω ↦ by
      calc ‖x' ω - pΦ (x ω)‖
          = ‖(x' ω - pΨ (x ω)) - (pΦ (x ω) - pΨ (x ω))‖ := by congr 1; abel
        _ ≤ ‖x' ω - pΨ (x ω)‖ + ‖pΦ (x ω) - pΨ (x ω)‖ := norm_sub_le _ _
        _ = ‖x' ω - pΨ (x ω)‖ + (γ : ℝ) * ‖moreauApproxGrad γ Φ Ψ (x ω)‖ := by
            rw [hdiff_prox, norm_smul, norm_neg, Real.norm_of_nonneg hγ'.le]
    have hint_rhs : Integrable
        (fun ω ↦ ‖x' ω - pΨ (x ω)‖ + (γ : ℝ) * ‖moreauApproxGrad γ Φ Ψ (x ω)‖) P :=
      hint_2.add (hint_g1.const_mul (γ : ℝ))
    have hint_1 : Integrable (fun ω ↦ ‖x' ω - pΦ (x ω)‖) P :=
      hint_rhs.mono' hpΦ_meas.aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact hpt_le ω)
    have hE_1 : ∫ ω, ‖x' ω - pΦ (x ω)‖ ∂P ≤ ε := by
      have hmono := integral_mono hint_1 hint_rhs hpt_le
      have hsum : ∫ ω, (‖x' ω - pΨ (x ω)‖ + (γ : ℝ) * ‖moreauApproxGrad γ Φ Ψ (x ω)‖) ∂P =
          (∫ ω, ‖x' ω - pΨ (x ω)‖ ∂P) +
            (γ : ℝ) * ∫ ω, ‖moreauApproxGrad γ Φ Ψ (x ω)‖ ∂P := by
        rw [integral_add hint_2 (hint_g1.const_mul (γ : ℝ)), integral_const_mul]
      linarith
    exact ⟨hint_1, hint_2, max_le (by linarith) (max_le hE_1 (by linarith))⟩

/-- Single-component specialization of Lemma 1 for WCSC min-max optimization:
`E‖∇ Φ_γ(x)‖^2 ≤ min{1, γ^{-2}} ε^2 / 4` implies `IsNearlyEpsStationary P Φ ε x`. -/
theorem isNearlyEpsStationary_of_moreau_bound
    {Hₓ Ω : Type*} [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ] [CompleteSpace Hₓ]
    [MeasurableSpace Hₓ] [BorelSpace Hₓ]
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {Φ : Hₓ → ℝ} {δ_ϕ ε : ℝ} {γ : ℝ≥0} {x : Ω → Hₓ}
    (hΦ : NonsmoothOptimization.IsWeaklyConvex δ_ϕ Φ) (hΦ_cont : Continuous Φ)
    (hγ : 0 < γ) (hγϕ : 0 < 1 - δ_ϕ * (γ : ℝ)) (hε : 0 < ε) (hx_meas : AEMeasurable x P)
    (hint_g : Integrable (fun ω ↦
      ‖(γ : ℝ)⁻¹ • (x ω - TauCeti.proximalMap (fun z ↦ (Φ z : EReal)) γ (x ω))‖ ^ 2) P)
    (hbd_g : ∫ ω, ‖(γ : ℝ)⁻¹ • (x ω - TauCeti.proximalMap (fun z ↦ (Φ z : EReal)) γ (x ω))‖ ^ 2 ∂P
      ≤ min 1 ((γ : ℝ)⁻¹ ^ 2) * (ε ^ 2 / 4)) :
    IsNearlyEpsStationary P Φ ε x := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  set pΦ : Hₓ → Hₓ := TauCeti.proximalMap (fun z ↦ (Φ z : EReal)) γ
  have hpΦ_cont : Continuous pΦ := continuous_proximalMap_of_isWeaklyConvex hΦ hΦ_cont hγ hγϕ
  let gradΦ : Hₓ → Hₓ := fun z ↦ (γ : ℝ)⁻¹ • (z - pΦ z)
  have hgradΦ_cont : Continuous gradΦ := continuous_const.smul (continuous_id.sub hpΦ_cont)
  have hgradΦ_meas : AEMeasurable (fun ω ↦ ‖gradΦ (x ω)‖) P :=
    (continuous_norm.comp hgradΦ_cont).measurable.comp_aemeasurable hx_meas
  have hbd_1 : ∫ ω, ‖gradΦ (x ω)‖ ^ 2 ∂P ≤ (ε / 2) ^ 2 :=
    hbd_g.trans (by
      have := mul_le_mul_of_nonneg_right (min_le_left 1 ((γ : ℝ)⁻¹ ^ 2))
        (by positivity : 0 ≤ ε ^ 2 / 4)
      linarith [show (1 : ℝ) * (ε ^ 2 / 4) = (ε / 2) ^ 2 by ring])
  have hbd_2 : ∫ ω, ‖gradΦ (x ω)‖ ^ 2 ∂P ≤ ((γ : ℝ)⁻¹ * (ε / 2)) ^ 2 :=
    hbd_g.trans (by
      have := mul_le_mul_of_nonneg_right (min_le_right 1 ((γ : ℝ)⁻¹ ^ 2))
        (by positivity : 0 ≤ ε ^ 2 / 4)
      linarith [show (γ : ℝ)⁻¹ ^ 2 * (ε ^ 2 / 4) = ((γ : ℝ)⁻¹ * (ε / 2)) ^ 2 by ring])
  obtain ⟨hint_1, hE_1⟩ :=
    integrable_and_integral_le_of_integral_sq_le P (by positivity) hgradΦ_meas hint_g hbd_1
  have hE_2 :=
    (integrable_and_integral_le_of_integral_sq_le P (by positivity) hgradΦ_meas hint_g hbd_2).2
  have hnorm_eq : ∀ ω, ‖x ω - pΦ (x ω)‖ = (γ : ℝ) * ‖gradΦ (x ω)‖ := fun ω ↦ by
    have : x ω - pΦ (x ω) = (γ : ℝ) • gradΦ (x ω) := by
      simp only [gradΦ, smul_inv_smul₀ hγ'.ne']
    rw [this, norm_smul, Real.norm_of_nonneg hγ'.le]
  have hint_x : Integrable (fun ω ↦ ‖x ω - pΦ (x ω)‖) P :=
    (hint_1.const_mul (γ : ℝ)).congr (Eventually.of_forall fun ω ↦ (hnorm_eq ω).symm)
  have hE_x : ∫ ω, ‖x ω - pΦ (x ω)‖ ∂P ≤ ε / 2 := by
    rw [show (fun ω ↦ ‖x ω - pΦ (x ω)‖) = fun ω ↦ (γ : ℝ) * ‖gradΦ (x ω)‖ from funext hnorm_eq,
      integral_const_mul]
    have hmul := mul_le_mul_of_nonneg_left hE_2 hγ'.le
    rwa [← mul_assoc, mul_inv_cancel₀ hγ'.ne', one_mul] at hmul
  refine ⟨hε, fun ω ↦ gradΦ (x ω), fun ω ↦ pΦ (x ω),
    fun ω ↦ smul_sub_proximalMap_mem_frechetSubgradSet hΦ hΦ_cont hγ hγϕ (x ω),
    hint_1, hint_x, max_le (by linarith) (by linarith)⟩

end DMaxAndLemma1

/-! ### Lemma 3, Dual Diameter Bound, Optimal Subgradient Bound, and Lemma 4 -/

section ArgmaxAndDescent

/-- Existence and uniqueness of the constrained maximizer `argmax_{y ∈ Y} f(x, y)` for a
`μ`-strongly concave (`0 < μ`) partially differentiable function on a nonempty closed convex set
`Y`. -/
theorem existsUnique_isMaxOn_of_hasGradientAt_strongConcaveOn {Hₓ Hᵧ : Type*}
    [NormedAddCommGroup Hᵧ] [InnerProductSpace ℝ Hᵧ] [CompleteSpace Hᵧ]
    {f : Hₓ → Hᵧ → ℝ} {gradY : Hₓ → Hᵧ → Hᵧ} {Y : Set Hᵧ} {μ : ℝ}
    (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y) (hμ : 0 < μ)
    (hf_sc : ∀ x, StrongConcaveOn Y μ (f x))
    (hf_deriv : ∀ x, ∀ y ∈ Y, HasGradientAt (f x) (gradY x y) y) (x : Hₓ) :
    ∃! y, y ∈ Y ∧ IsMaxOn (f x) Y y :=
  Optimization.existsUnique_isMaxOn_of_strongConcaveOn hY_ne hY_closed
    (fun y hy ↦ (hf_deriv x y hy).continuousAt.continuousWithinAt) (hf_sc x) hμ

/-- **Lemma 3** (`\label{lem:3}` in `SLDC_arxiv_v3.tex`, L526--528; Lin--Jin--Jordan 2020
Lemma 4.3): `uniqueArgmax Y (f ·) y₀` is `(L_yx / μ)`-Lipschitz continuous. -/
theorem norm_uniqueArgmax_sub_le {Hₓ Hᵧ : Type*}
    [NormedAddCommGroup Hₓ] [NormedAddCommGroup Hᵧ] [InnerProductSpace ℝ Hᵧ] [CompleteSpace Hᵧ]
    {f : Hₓ → Hᵧ → ℝ} {gradY : Hₓ → Hᵧ → Hᵧ} {Y : Set Hᵧ} {μ L_yx : ℝ}
    (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y) (hμ : 0 < μ)
    (hf_sc : ∀ x, StrongConcaveOn Y μ (f x))
    (hf_deriv : ∀ x, ∀ y ∈ Y, HasGradientAt (f x) (gradY x y) y)
    (hf_lip : ∀ y ∈ Y, ∀ x₁ x₂, ‖gradY x₁ y - gradY x₂ y‖ ≤ L_yx * ‖x₁ - x₂‖)
    (y₀ : Hᵧ) (x₁ x₂ : Hₓ) :
    ‖uniqueArgmax Y (f x₁) y₀ - uniqueArgmax Y (f x₂) y₀‖ ≤ (L_yx / μ) * ‖x₁ - x₂‖ := by
  have hu₁ := existsUnique_isMaxOn_of_hasGradientAt_strongConcaveOn hY_ne hY_closed hμ hf_sc
    hf_deriv x₁
  have hu₂ := existsUnique_isMaxOn_of_hasGradientAt_strongConcaveOn hY_ne hY_closed hμ hf_sc
    hf_deriv x₂
  set y₁ := uniqueArgmax Y (f x₁) y₀
  set y₂ := uniqueArgmax Y (f x₂) y₀
  have hy₁ : y₁ ∈ Y := uniqueArgmax_mem hu₁
  have hy₂ : y₂ ∈ Y := uniqueArgmax_mem hu₂
  have hmax₁ : IsMaxOn (f x₁) Y y₁ := isMaxOn_uniqueArgmax hu₁
  have hmax₂ : IsMaxOn (f x₂) Y y₂ := isMaxOn_uniqueArgmax hu₂
  have hd₁ : HasFDerivAt (f x₁) (innerSL ℝ (gradY x₁ y₁)) y₁ :=
    Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.1 (hf_deriv x₁ y₁ hy₁)
  have hd₁₂ : HasFDerivAt (f x₁) (innerSL ℝ (gradY x₁ y₂)) y₂ :=
    Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.1 (hf_deriv x₁ y₂ hy₂)
  have hd₂ : HasFDerivAt (f x₂) (innerSL ℝ (gradY x₂ y₂)) y₂ :=
    Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.1 (hf_deriv x₂ y₂ hy₂)
  have hstab := Optimization.norm_sub_le_of_isMaxOn_strongConcaveOn hμ (hf_sc x₁) hy₁ hy₂ hmax₁
    hmax₂ hd₁ hd₁₂ hd₂
  have hdiv : ‖gradY x₁ y₂ - gradY x₂ y₂‖ / μ ≤ (L_yx / μ) * ‖x₁ - x₂‖ := by
    rw [show (L_yx / μ) * ‖x₁ - x₂‖ = (L_yx * ‖x₁ - x₂‖) / μ by ring]
    exact div_le_div_of_nonneg_right (hf_lip y₂ hy₂ x₁ x₂) hμ.le
  exact hstab.trans hdiv

/-- Continuity of `uniqueArgmax Y (f ·) y₀` under the hypotheses of Lemma 3. -/
theorem continuous_uniqueArgmax {Hₓ Hᵧ : Type*}
    [NormedAddCommGroup Hₓ] [NormedAddCommGroup Hᵧ] [InnerProductSpace ℝ Hᵧ] [CompleteSpace Hᵧ]
    {f : Hₓ → Hᵧ → ℝ} {gradY : Hₓ → Hᵧ → Hᵧ} {Y : Set Hᵧ} {μ L_yx : ℝ}
    (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y) (hμ : 0 < μ)
    (hf_sc : ∀ x, StrongConcaveOn Y μ (f x))
    (hf_deriv : ∀ x, ∀ y ∈ Y, HasGradientAt (f x) (gradY x y) y)
    (hf_lip : ∀ y ∈ Y, ∀ x₁ x₂, ‖gradY x₁ y - gradY x₂ y‖ ≤ L_yx * ‖x₁ - x₂‖)
    (y₀ : Hᵧ) :
    Continuous (fun x ↦ uniqueArgmax Y (f x) y₀) := by
  have hlip : LipschitzWith (Real.toNNReal (max L_yx 0 / μ)) (fun x ↦ uniqueArgmax Y (f x) y₀) :=
    LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
      exact (norm_uniqueArgmax_sub_le hY_ne hY_closed hμ hf_sc hf_deriv hf_lip y₀ x₁ x₂).trans
        (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (le_max_left _ _) hμ.le) (norm_nonneg _))
  exact hlip.continuous

/-- Dual diameter / distance-to-argmax bound: if `f` is `μ`-strongly concave on convex `Y` with
`0 < μ`, `yStar ∈ Y` maximizes `f` on `Y`, `y ∈ Y`, and `f` has gradient `gy` at `y` with
`‖gy‖ ≤ M`, then `‖y - yStar‖ ≤ M / μ`. -/
theorem norm_sub_argmax_le_div_of_strongConcaveOn {Hᵧ : Type*}
    [NormedAddCommGroup Hᵧ] [InnerProductSpace ℝ Hᵧ] [CompleteSpace Hᵧ]
    {f : Hᵧ → ℝ} {Y : Set Hᵧ} {μ M : ℝ} {y yStar gy : Hᵧ}
    (hf_sc : StrongConcaveOn Y μ f) (hμ : 0 < μ)
    (hyStar : yStar ∈ Y) (hmax : IsMaxOn f Y yStar) (hy : y ∈ Y)
    (hd : HasGradientAt f gy y) (hgy : ‖gy‖ ≤ M) :
    ‖y - yStar‖ ≤ M / μ := by
  have h1 := Optimization.half_mul_norm_sub_sq_le_sub_of_isMaxOn_strongConcaveOn hf_sc hmax hyStar
    hy
  have h2 := Optimization.le_add_inner_sub_half_of_strongConcaveOn hf_sc hy hyStar
    (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.1 hd)
  rw [norm_sub_rev yStar y] at h2
  have hquad : μ * ‖y - yStar‖ ^ 2 ≤ ⟪gy, yStar - y⟫ := by linarith
  have hcs : ⟪gy, yStar - y⟫ ≤ M * ‖y - yStar‖ := by
    calc ⟪gy, yStar - y⟫ ≤ ‖gy‖ * ‖yStar - y‖ := real_inner_le_norm _ _
      _ = ‖gy‖ * ‖y - yStar‖ := by rw [norm_sub_rev]
      _ ≤ M * ‖y - yStar‖ := mul_le_mul_of_nonneg_right hgy (norm_nonneg _)
  by_cases h0 : y = yStar
  · rw [h0, sub_self, norm_zero]
    exact div_nonneg ((norm_nonneg gy).trans hgy) hμ.le
  · have hpos : 0 < ‖y - yStar‖ := norm_pos_iff.2 (sub_ne_zero.2 h0)
    have hsq : μ * ‖y - yStar‖ * ‖y - yStar‖ = μ * ‖y - yStar‖ ^ 2 := by ring
    have hmul : μ * ‖y - yStar‖ ≤ M := le_of_mul_le_mul_right (by linarith) hpos
    exact (le_div_iff₀' hμ).2 hmul

/-- Boundedness of the optimal proximal subgradient `v^* = γ⁻¹ • (x - x^*)`:
if `f` is `ρ`-weakly convex, `x^*` globally minimizes `u ↦ f u + (2γ)⁻¹ ‖u - x‖^2`, and at every
point `u` there is a Fréchet subgradient of `f` of norm `≤ M`, then `‖γ⁻¹ • (x - x^*)‖ ≤ M`. -/
theorem norm_proximal_subgradient_le_of_isWeaklyConvex {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ M : ℝ} {f : E → ℝ} {γ : ℝ≥0} (hγ : 0 < γ)
    (hf : NonsmoothOptimization.IsWeaklyConvex ρ f) {x xStar : E}
    (hmin : IsMinOn (fun u ↦ f u + (2 * (γ : ℝ))⁻¹ * ‖u - x‖ ^ 2) Set.univ xStar)
    (hM : 0 ≤ M) (hg : ∀ u : E, ∃ g ∈ frechetSubgradSet f u, ‖g‖ ≤ M) :
    ‖(γ : ℝ)⁻¹ • (x - xStar)‖ ≤ M := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  set vStar : E := (γ : ℝ)⁻¹ • (x - xStar)
  by_cases hv0 : vStar = 0
  · rwa [hv0, norm_zero]
  · have hv_pos : 0 < ‖vStar‖ := norm_pos_iff.2 hv0
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    set c : ℝ := (2 * (γ : ℝ))⁻¹ + ρ / 2
    set t : ℝ := ε / ((|c| + 1) * (‖vStar‖ + 1))
    have ht_pos : 0 < t := by positivity
    set u : E := xStar + t • vStar
    have hopt : f xStar + (2 * (γ : ℝ))⁻¹ * ‖xStar - x‖ ^ 2 ≤
        f u + (2 * (γ : ℝ))⁻¹ * ‖u - x‖ ^ 2 := hmin (mem_univ u)
    have hdiff_sq : ‖u - x‖ ^ 2 - ‖xStar - x‖ ^ 2 =
        t ^ 2 * ‖vStar‖ ^ 2 + 2 * t * ⟪xStar - x, vStar⟫ := by
      rw [show u - x = (xStar - x) + t • vStar by simp only [u]; abel, norm_add_sq_real,
        norm_smul, Real.norm_of_nonneg ht_pos.le, real_inner_smul_right]
      ring
    have hinner_v : (2 * (γ : ℝ))⁻¹ * (2 * t * ⟪xStar - x, vStar⟫) = -t * ‖vStar‖ ^ 2 := by
      have hx : xStar - x = -(γ : ℝ) • vStar := by
        simp only [vStar, neg_smul, smul_inv_smul₀ hγ'.ne', neg_sub]
      rw [hx, real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp [hγ'.ne']
    have hlow : f xStar + t * ‖vStar‖ ^ 2 - (2 * (γ : ℝ))⁻¹ * t ^ 2 * ‖vStar‖ ^ 2 ≤ f u := by
      have hexp : (2 * (γ : ℝ))⁻¹ * ‖u - x‖ ^ 2 - (2 * (γ : ℝ))⁻¹ * ‖xStar - x‖ ^ 2 =
          (2 * (γ : ℝ))⁻¹ * t ^ 2 * ‖vStar‖ ^ 2 - t * ‖vStar‖ ^ 2 := by
        rw [← mul_sub, hdiff_sq, mul_add, hinner_v]
        ring
      linarith
    obtain ⟨g, hg_mem, hg_bd⟩ := hg u
    have hupp := subgradient_le_of_mem_frechetSubgradSet hf hg_mem xStar
    rw [show xStar - u = -(t • vStar) by simp only [u]; abel,
      norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le, inner_neg_right,
      real_inner_smul_right] at hupp
    have hcs : ⟪g, vStar⟫ ≤ M * ‖vStar‖ :=
      (real_inner_le_norm g vStar).trans (mul_le_mul_of_nonneg_right hg_bd hv_pos.le)
    have hadd : t * ‖vStar‖ ^ 2 ≤ t * M * ‖vStar‖ + t ^ 2 * c * ‖vStar‖ ^ 2 := by
      have hsub_sum : t * ‖vStar‖ ^ 2 - c * (t * ‖vStar‖) ^ 2 ≤ t * ⟪g, vStar⟫ := by
        simp only [c]
        linarith
      nlinarith [mul_le_mul_of_nonneg_left hcs ht_pos.le]
    have hdiv : ‖vStar‖ ≤ M + t * |c| * ‖vStar‖ := by
      have hc : c ≤ |c| := le_abs_self c
      have hle_abs : t * ‖vStar‖ ^ 2 ≤ t * ‖vStar‖ * (M + t * |c| * ‖vStar‖) := by
        nlinarith [sq_nonneg t, sq_nonneg ‖vStar‖]
      have hsq : t * ‖vStar‖ * ‖vStar‖ = t * ‖vStar‖ ^ 2 := by ring
      exact le_of_mul_le_mul_left (by linarith) (mul_pos ht_pos hv_pos)
    have herr : t * |c| * ‖vStar‖ < ε := by
      simp only [t]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div,
        div_lt_iff₀ (by positivity : 0 < (|c| + 1) * (‖vStar‖ + 1))]
      have hbd : |c| * ‖vStar‖ < (|c| + 1) * (‖vStar‖ + 1) := by
        nlinarith [abs_nonneg c, norm_nonneg vStar]
      nlinarith
    linarith

/-- **Lemma 4** (`\label{lem:4}` in `SLDC_arxiv_v3.tex`, L548--554):
for an `L_F`-smooth function `(F, g)` and `0 ≤ η₀` with `2 * L_F * η₀ ≤ 1` (covering both
`L_F = 0` and `0 < η₀ ≤ 1 / (2 L_F)`),
`F (x - η₀ • G) ≤ F x + (η₀ / 2) * ‖g x - G‖^2 - (η₀ / 2) * ‖g x‖^2 - (η₀ / 4) * ‖G‖^2`. -/
theorem inexact_descent_half_smooth_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L_F η₀ : ℝ} {F : E → ℝ} {g : E → E}
    (hF : TauCeti.HasLipschitzGrad L_F F g) (hη0_nn : 0 ≤ η₀) (hη0_bd : 2 * L_F * η₀ ≤ 1)
    (x G : E) :
    F (x - η₀ • G) ≤
      F x + (η₀ / 2) * ‖g x - G‖ ^ 2 - (η₀ / 2) * ‖g x‖ ^ 2 - (η₀ / 4) * ‖G‖ ^ 2 := by
  have hdesc := Optimization.inexact_descent_step_le hF η₀ x G
  have hsq : ‖g x - G‖ ^ 2 = ‖g x‖ ^ 2 - 2 * ⟪g x, G⟫ + ‖G‖ ^ 2 := by
    rw [norm_sub_sq_real]
  have hquad : L_F / 2 * η₀ ^ 2 * ‖G‖ ^ 2 ≤ (η₀ / 4) * ‖G‖ ^ 2 := by
    have hcoeff : L_F / 2 * η₀ ^ 2 ≤ η₀ / 4 := by nlinarith
    exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
  have hid : -η₀ * ⟪g x, G⟫ = (η₀ / 2) * (‖g x - G‖ ^ 2 - ‖g x‖ ^ 2 - ‖G‖ ^ 2) := by
    rw [hsq]
    ring
  linarith

/-- Lemma 4 under the literal paper step-size hypothesis `0 < L_F`, `0 < η₀`,
`η₀ ≤ 1 / (2 * L_F)`. -/
theorem inexact_descent_half_smooth_le_of_le_inv {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L_F η₀ : ℝ} {F : E → ℝ} {g : E → E}
    (hF : TauCeti.HasLipschitzGrad L_F F g) (hLF : 0 < L_F)
    (hη0_pos : 0 < η₀) (hη0_bd : η₀ ≤ 1 / (2 * L_F)) (x G : E) :
    F (x - η₀ • G) ≤
      F x + (η₀ / 2) * ‖g x - G‖ ^ 2 - (η₀ / 2) * ‖g x‖ ^ 2 - (η₀ / 4) * ‖G‖ ^ 2 :=
  inexact_descent_half_smooth_le hF hη0_pos.le
    (by have := mul_le_mul_of_nonneg_left hη0_bd (by positivity : 0 ≤ 2 * L_F)
        rwa [mul_one_div_cancel (by positivity : 2 * L_F ≠ 0)] at this) x G

end ArgmaxAndDescent

end Papers.arxiv_2405_18577

end
