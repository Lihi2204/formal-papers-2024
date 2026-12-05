module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nataliya A. Balabanova, Manh Hong Duong,
   "Adaptive dynamics for individual payoff game-theoretic models of vaccination",
   arXiv:2411.09519 (v1), https://arxiv.org/abs/2411.09519. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.Monotone.Basic
public import Papers.arxiv_2411_09519.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.IntermediateValue

/-!
# Bifurcation Analysis in Relative Risk and Vaccination Proportion

This module formalizes under standard Lean axioms the one-parameter and two-parameter bifurcation
analysis of the vaccination adaptive-dynamics equation studied by Balabanova and Duong
(`arXiv:2411.09519v1`, Section 4).

## Main declarations

* `Papers.arxiv_2411_09519.rBifurcationFunc`, `Papers.arxiv_2411_09519.rBifurcationSet`,
  `Papers.arxiv_2411_09519.rBifurcationSet_eq_swap_cutoffGraph`: the parameter-free profile
  `g(P) = π(P) - ε π'(P)(1 - P)`, endpoint descriptions `equilibria_r_zero` and `equilibria_r_one`,
  and the rotated `[0, 1]`-cutoff graph characterization of the `r`-bifurcation diagram.
* `Papers.arxiv_2411_09519.hasDerivAt_adaptiveVectorField_r`,
  `Papers.arxiv_2411_09519.deriv_neg_of_isLinearlyStableEquilibrium_curve_r`,
  `Papers.arxiv_2411_09519.deriv_pos_of_isLinearlyUnstableEquilibrium_curve_r`: parameter
  transversality `∂_r f = -1 ≠ 0` and opposite monotonicity of linearly stable and unstable
  equilibrium branches with respect to `r`.
* `Papers.arxiv_2411_09519.saddleNode_r_of_iteratedDeriv_two_neg`,
  `Papers.arxiv_2411_09519.saddleNode_r_of_iteratedDeriv_two_pos`,
  `Papers.arxiv_2411_09519.saddleNode_r_of_iteratedDeriv_two_ne_zero`: complete one-dimensional
  saddle-node fold bifurcation theorems in `r`.
* `Papers.arxiv_2411_09519.epsBifurcationFunc`, `Papers.arxiv_2411_09519.epsBifurcationSet`,
  `Papers.arxiv_2411_09519.epsBifurcationSet_eq_swap_cutoffGraph`,
  `Papers.arxiv_2411_09519.saddleNode_eps_of_iteratedDeriv_two_ne_zero`: rotated cutoff graph
  characterization, positive-weight factorization, derivative transfer, and complete one-dimensional
  saddle-node fold bifurcation theorems in `ε`.
* `Papers.arxiv_2411_09519.jointBifurcationSurface`,
  `Papers.arxiv_2411_09519.bifurcationEpsilon`, `Papers.arxiv_2411_09519.bifurcationR`,
  `Papers.arxiv_2411_09519.tangency_system_iff_isDegenerateEquilibrium`,
  `Papers.arxiv_2411_09519.isDegenerateEquilibrium_iff_bifurcationCurve`: the three-dimensional
  `(P, r, ε)` equilibrium surface, its smooth graph structure, and the parametric tangency curve of
  degenerate equilibria.

## Source correspondence

* `main.tex`, Section 4.1 (lines 307–336): bifurcation analysis in
  relative risk `r`, endpoint equilibria at `r = 0` and `r = 1`, rotated cutoff graph lemma,
  opposite branch monotonicity, and saddle-node bifurcations.
* `main.tex`, Section 4.2 (lines 340–445): bifurcation analysis in
  proportion `ε`, quotient reformulation, rotated cutoff graph observation, and saddle-node
  bifurcations in `ε`.
* `main.tex`, Section 4.3 (lines 446–472): joint `(P, r, ε)`
  bifurcation surface, smooth graph slices, linear tangency system, and parametric fold curve
  `(ε(P), r(P))`.

## Formalization Notes

* In `arXiv:2411.09519v1`, Section 4.1 (line 321) states that the equilibria at `r = 0` are the
  points with `P > pStar`; by smoothness of `π`, both `π(pStar) = 0` and `π'(pStar) = 0`, so the
  exact equilibrium set in `[0, 1]` for `r = 0` and `0 ≤ ε` is the closed interval `Icc pStar 1`
  (`equilibria_r_zero`).
* In Section 4.2 (lines 343–355), dividing the equilibrium equation by `π'(P)(1 - P)` requires
  `π'(P) ≠ 0` on `[0, pStar)` (which is not automatic from weak monotonicity alone if `π'` has an
  interior inflection zero); `epsBifurcationSet_eq_swap_cutoffGraph` and the `ε`-bifurcation
  theorems state the explicit hypothesis `∀ P ∈ Ico 0 pStar, deriv π P < 0` on `[0, pStar)`.
-/

public section

open Filter Set
open scoped Topology ContDiff

namespace Papers.arxiv_2411_09519

/-! ### Reusable One-Dimensional Fold Infrastructure -/

private theorem iteratedDeriv_two_eq_deriv_deriv (f : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv 2 f x = deriv (deriv f) x := by
  rw [iteratedDeriv_eq_iterate]; rfl

private theorem eventually_sign_of_hasDerivAt_neg {h : ℝ → ℝ} {x₀ d : ℝ}
    (hd : HasDerivAt h d x₀) (hneg : d < 0) :
    ∃ δ > 0, ∀ x, |x - x₀| < δ → (x < x₀ → h x₀ < h x) ∧ (x₀ < x → h x < h x₀) := by
  have hev := hd.tendsto_slope_zero.eventually (Iio_mem_nhds hneg)
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ, hδ_pos, fun x hx ↦ ⟨fun hlt ↦ ?_, fun hgt ↦ ?_⟩⟩
  · have hu_neg : x - x₀ < 0 := sub_neg.mpr hlt
    have hq := hδ (by rwa [Real.dist_eq, sub_zero]) (Set.mem_compl_singleton_iff.mpr hu_neg.ne)
    simp only [add_sub_cancel, smul_eq_mul] at hq; nlinarith [inv_lt_zero.mpr hu_neg]
  · have hu_pos : 0 < x - x₀ := sub_pos.mpr hgt
    have hq := hδ (by rwa [Real.dist_eq, sub_zero]) (Set.mem_compl_singleton_iff.mpr hu_pos.ne')
    simp only [add_sub_cancel, smul_eq_mul] at hq; nlinarith [inv_pos.mpr hu_pos]

private theorem local_max_fold {g : ℝ → ℝ} {a b P₀ y_min y_max y₀ : ℝ}
    (hP₀ : P₀ ∈ Ioo a b) (hy₀ : y₀ ∈ Ioo y_min y_max)
    (hg₁ : ∀ x ∈ Ioo a b, DifferentiableAt ℝ g x) (hg₂ : DifferentiableAt ℝ (deriv g) P₀)
    (hval : g P₀ = y₀) (hd₁ : deriv g P₀ = 0) (hd₂ : deriv (deriv g) P₀ < 0) :
    ∃ δ > 0, ∃ η > 0, Icc (P₀ - δ) (P₀ + δ) ⊆ Ioo a b ∧
      Ioo (y₀ - η) (y₀ + η) ⊆ Ioo y_min y_max ∧
      (∀ y > y₀, {x ∈ Icc (P₀ - δ) (P₀ + δ) | g x = y} = ∅) ∧
      {x ∈ Icc (P₀ - δ) (P₀ + δ) | g x = y₀} = {P₀} ∧
      ∃ xL xR : ℝ → ℝ, StrictMonoOn xL (Ioo (y₀ - η) y₀) ∧ StrictAntiOn xR (Ioo (y₀ - η) y₀) ∧
        Tendsto xL (nhdsWithin y₀ (Iio y₀)) (nhds P₀) ∧
        Tendsto xR (nhdsWithin y₀ (Iio y₀)) (nhds P₀) ∧
        ∀ y ∈ Ioo (y₀ - η) y₀, xL y ∈ Ioo (P₀ - δ) P₀ ∧ xR y ∈ Ioo P₀ (P₀ + δ) ∧
          g (xL y) = y ∧ g (xR y) = y ∧ 0 < deriv g (xL y) ∧ deriv g (xR y) < 0 ∧
          {x ∈ Icc (P₀ - δ) (P₀ + δ) | g x = y} = {xL y, xR y} := by
  obtain ⟨δ₀, hδ₀_pos, hsign⟩ := eventually_sign_of_hasDerivAt_neg hg₂.hasDerivAt hd₂
  set δ : ℝ := min (δ₀ / 2) (min ((P₀ - a) / 2) ((b - P₀) / 2))
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos)
    (lt_min (half_pos (sub_pos.mpr hP₀.1)) (half_pos (sub_pos.mpr hP₀.2)))
  have hsub_ab : Icc (P₀ - δ) (P₀ + δ) ⊆ Ioo a b := fun x hx ↦
    ⟨by linarith [hx.1, min_le_right (δ₀ / 2) (min ((P₀ - a) / 2) ((b - P₀) / 2)),
       min_le_left ((P₀ - a) / 2) ((b - P₀) / 2)],
     by linarith [hx.2, min_le_right (δ₀ / 2) (min ((P₀ - a) / 2) ((b - P₀) / 2)),
       min_le_right ((P₀ - a) / 2) ((b - P₀) / 2)]⟩
  have hδ_lt : δ < δ₀ := by
    linarith [min_le_left (δ₀ / 2) (min ((P₀ - a) / 2) ((b - P₀) / 2)), hδ₀_pos]
  have hd_pos : ∀ x ∈ Ico (P₀ - δ) P₀, 0 < deriv g x := fun x hx ↦ by
    have hdist : |x - P₀| < δ₀ := by rw [abs_of_neg (sub_neg.mpr hx.2)]; linarith [hx.1, hδ_lt]
    linarith [(hsign x hdist).1 hx.2, hd₁]
  have hd_neg : ∀ x ∈ Ioc P₀ (P₀ + δ), deriv g x < 0 := fun x hx ↦ by
    have hdist : |x - P₀| < δ₀ := by rw [abs_of_pos (sub_pos.mpr hx.1)]; linarith [hx.2, hδ_lt]
    linarith [(hsign x hdist).2 hx.1, hd₁]
  have hcont_all : ContinuousOn g (Icc (P₀ - δ) (P₀ + δ)) :=
    fun x hx ↦ (hg₁ x (hsub_ab hx)).continuousAt.continuousWithinAt
  have hcontL : ContinuousOn g (Icc (P₀ - δ) P₀) :=
    hcont_all.mono fun x hx ↦ ⟨hx.1, by linarith [hx.2]⟩
  have hcontR : ContinuousOn g (Icc P₀ (P₀ + δ)) :=
    hcont_all.mono fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩
  have hmonoL : StrictMonoOn g (Icc (P₀ - δ) P₀) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hcontL fun x hx ↦ by
      rw [interior_Icc] at hx; exact hd_pos x ⟨hx.1.le, hx.2⟩
  have hantiR : StrictAntiOn g (Icc P₀ (P₀ + δ)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hcontR fun x hx ↦ by
      rw [interior_Icc] at hx; exact hd_neg x ⟨hx.1, hx.2.le⟩
  have hgL_lt : g (P₀ - δ) < y₀ :=
    hval ▸ hmonoL ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  have hgR_lt : g (P₀ + δ) < y₀ :=
    hval ▸ hantiR ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  set η : ℝ := min (min ((y₀ - y_min) / 2) ((y_max - y₀) / 2))
    (min (y₀ - g (P₀ - δ)) (y₀ - g (P₀ + δ)))
  have hη_pos : 0 < η := lt_min
    (lt_min (half_pos (sub_pos.mpr hy₀.1)) (half_pos (sub_pos.mpr hy₀.2)))
    (lt_min (sub_pos.mpr hgL_lt) (sub_pos.mpr hgR_lt))
  have hη_b : η ≤ (y₀ - y_min) / 2 ∧ η ≤ (y_max - y₀) / 2 ∧
      η ≤ y₀ - g (P₀ - δ) ∧ η ≤ y₀ - g (P₀ + δ) :=
    ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
     (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hsub_y : Ioo (y₀ - η) (y₀ + η) ⊆ Ioo y_min y_max := fun y hy ↦
    ⟨by linarith [hy.1, hη_b.1, hy₀.1], by linarith [hy.2, hη_b.2.1, hy₀.2]⟩
  have hlt_y₀ : ∀ x ∈ Icc (P₀ - δ) (P₀ + δ), x ≠ P₀ → g x < y₀ := fun x hx hne ↦ by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hval ▸ hmonoL ⟨hx.1, hlt.le⟩ ⟨by linarith, le_rfl⟩ hlt
    · exact hval ▸ hantiR ⟨le_rfl, by linarith⟩ ⟨hgt.le, hx.2⟩ hgt
  have hempty : ∀ y > y₀, {x ∈ Icc (P₀ - δ) (P₀ + δ) | g x = y} = ∅ := fun y hy ↦ by
    ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨hx, rfl⟩
    rcases eq_or_ne x P₀ with rfl | hne <;> [linarith [hval, hy]; linarith [hlt_y₀ x hx hne, hy]]
  have hsingle : {x ∈ Icc (P₀ - δ) (P₀ + δ) | g x = y₀} = {P₀} := by
    ext x; simp only [mem_ofPred_eq, mem_singleton_iff]
    refine ⟨fun ⟨hx, hgx⟩ ↦ by by_contra hne; linarith [hlt_y₀ x hx hne], ?_⟩
    rintro rfl; exact ⟨⟨by linarith, by linarith⟩, hval⟩
  have hexL : ∀ y : ℝ, ∃ x : ℝ, y ∈ Ioo (y₀ - η) y₀ → x ∈ Ioo (P₀ - δ) P₀ ∧ g x = y := fun y ↦ by
    by_cases hy : y ∈ Ioo (y₀ - η) y₀
    · have hmem : y ∈ Ioo (g (P₀ - δ)) (g P₀) :=
        ⟨by linarith [hy.1, hη_b.2.2.1], by linarith [hy.2, hval]⟩
      obtain ⟨x, hx, hgx⟩ := intermediate_value_Ioo (by linarith : P₀ - δ ≤ P₀) hcontL hmem
      exact ⟨x, fun _ ↦ ⟨hx, hgx⟩⟩
    · exact ⟨P₀, fun h ↦ False.elim (hy h)⟩
  have hexR : ∀ y : ℝ, ∃ x : ℝ, y ∈ Ioo (y₀ - η) y₀ → x ∈ Ioo P₀ (P₀ + δ) ∧ g x = y := fun y ↦ by
    by_cases hy : y ∈ Ioo (y₀ - η) y₀
    · have hmem : y ∈ Ioo (g (P₀ + δ)) (g P₀) :=
        ⟨by linarith [hy.1, hη_b.2.2.2], by linarith [hy.2, hval]⟩
      obtain ⟨x, hx, hgx⟩ := intermediate_value_Ioo' (by linarith : P₀ ≤ P₀ + δ) hcontR hmem
      exact ⟨x, fun _ ↦ ⟨hx, hgx⟩⟩
    · exact ⟨P₀, fun h ↦ False.elim (hy h)⟩
  let xL : ℝ → ℝ := fun y ↦ (hexL y).choose
  let xR : ℝ → ℝ := fun y ↦ (hexR y).choose
  have hxL : ∀ y ∈ Ioo (y₀ - η) y₀, xL y ∈ Ioo (P₀ - δ) P₀ ∧ g (xL y) = y :=
    fun y hy ↦ (hexL y).choose_spec hy
  have hxR : ∀ y ∈ Ioo (y₀ - η) y₀, xR y ∈ Ioo P₀ (P₀ + δ) ∧ g (xR y) = y :=
    fun y hy ↦ (hexR y).choose_spec hy
  have hxL_mono : StrictMonoOn xL (Ioo (y₀ - η) y₀) := fun y₁ hy₁ y₂ hy₂ hlt ↦ by
    by_contra hle; push Not at hle
    have hm := hmonoL.monotoneOn (Ioo_subset_Icc_self (hxL y₂ hy₂).1)
      (Ioo_subset_Icc_self (hxL y₁ hy₁).1) hle
    linarith [(hxL y₁ hy₁).2, (hxL y₂ hy₂).2]
  have hxR_anti : StrictAntiOn xR (Ioo (y₀ - η) y₀) := fun y₁ hy₁ y₂ hy₂ hlt ↦ by
    by_contra hle; push Not at hle
    have hm := hantiR.antitoneOn (Ioo_subset_Icc_self (hxR y₁ hy₁).1)
      (Ioo_subset_Icc_self (hxR y₂ hy₂).1) hle
    linarith [(hxR y₁ hy₁).2, (hxR y₂ hy₂).2]
  have hxL_lim : Tendsto xL (nhdsWithin y₀ (Iio y₀)) (nhds P₀) := by
    rw [Metric.tendsto_nhdsWithin_nhds]; intro ε' hε'
    set d : ℝ := min (δ / 2) (ε' / 2)
    have hd_pos' : 0 < d := lt_min (half_pos hδ_pos) (half_pos hε')
    have hd_δ : d < δ := by linarith [min_le_left (δ / 2) (ε' / 2), hδ_pos]
    have hd_ε : d < ε' := by linarith [min_le_right (δ / 2) (ε' / 2), hε']
    have hg_lt : g (P₀ - d) < y₀ :=
      hval ▸ hmonoL ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
    refine ⟨min η (y₀ - g (P₀ - d)), lt_min hη_pos (sub_pos.mpr hg_lt), fun y hy_lt hy_dist ↦ ?_⟩
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hy_lt)] at hy_dist
    have hy_m : y ∈ Ioo (y₀ - η) y₀ := ⟨by linarith [min_le_left η (y₀ - g (P₀ - d))], hy_lt⟩
    have hgt_d : P₀ - d < xL y := by
      by_contra hle; push Not at hle
      have hm := hmonoL.monotoneOn (Ioo_subset_Icc_self (hxL y hy_m).1)
        ⟨by linarith, by linarith⟩ hle
      linarith [(hxL y hy_m).2, min_le_right η (y₀ - g (P₀ - d))]
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (hxL y hy_m).1.2)]; linarith
  have hxR_lim : Tendsto xR (nhdsWithin y₀ (Iio y₀)) (nhds P₀) := by
    rw [Metric.tendsto_nhdsWithin_nhds]; intro ε' hε'
    set d : ℝ := min (δ / 2) (ε' / 2)
    have hd_pos' : 0 < d := lt_min (half_pos hδ_pos) (half_pos hε')
    have hd_δ : d < δ := by linarith [min_le_left (δ / 2) (ε' / 2), hδ_pos]
    have hd_ε : d < ε' := by linarith [min_le_right (δ / 2) (ε' / 2), hε']
    have hg_lt : g (P₀ + d) < y₀ :=
      hval ▸ hantiR ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    refine ⟨min η (y₀ - g (P₀ + d)), lt_min hη_pos (sub_pos.mpr hg_lt), fun y hy_lt hy_dist ↦ ?_⟩
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hy_lt)] at hy_dist
    have hy_m : y ∈ Ioo (y₀ - η) y₀ := ⟨by linarith [min_le_left η (y₀ - g (P₀ + d))], hy_lt⟩
    have hlt_d : xR y < P₀ + d := by
      by_contra hge; push Not at hge
      have hm := hantiR.antitoneOn ⟨by linarith, by linarith⟩
        (Ioo_subset_Icc_self (hxR y hy_m).1) hge
      linarith [(hxR y hy_m).2, min_le_right η (y₀ - g (P₀ + d))]
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (hxR y hy_m).1.1)]; linarith
  refine ⟨δ, hδ_pos, η, hη_pos, hsub_ab, hsub_y, hempty, hsingle,
    xL, xR, hxL_mono, hxR_anti, hxL_lim, hxR_lim, fun y hy ↦ ?_⟩
  have hL := hxL y hy; have hR := hxR y hy
  refine ⟨hL.1, hR.1, hL.2, hR.2, hd_pos _ ⟨hL.1.1.le, hL.1.2⟩, hd_neg _ ⟨hR.1.1, hR.1.2.le⟩, ?_⟩
  ext x; simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  refine ⟨fun ⟨hx, hgx⟩ ↦ ?_, ?_⟩
  · rcases lt_trichotomy x P₀ with hlt | rfl | hgt
    · exact Or.inl (hmonoL.injOn ⟨hx.1, hlt.le⟩ (Ioo_subset_Icc_self hL.1) (hgx.trans hL.2.symm))
    · linarith [hval, hy.2]
    · exact Or.inr (hantiR.injOn ⟨hgt.le, hx.2⟩ (Ioo_subset_Icc_self hR.1) (hgx.trans hR.2.symm))
  · rintro (rfl | rfl)
    · exact ⟨⟨hL.1.1.le, by linarith [hL.1.2]⟩, hL.2⟩
    · exact ⟨⟨by linarith [hR.1.1], hR.1.2.le⟩, hR.2⟩

private theorem local_min_fold {g : ℝ → ℝ} {a b P₀ y_min y_max y₀ : ℝ}
    (hP₀ : P₀ ∈ Ioo a b) (hy₀ : y₀ ∈ Ioo y_min y_max)
    (hg₁ : ∀ x ∈ Ioo a b, DifferentiableAt ℝ g x) (hg₂ : DifferentiableAt ℝ (deriv g) P₀)
    (hval : g P₀ = y₀) (hd₁ : deriv g P₀ = 0) (hd₂ : 0 < deriv (deriv g) P₀) :
    ∃ δ > 0, ∃ η > 0, Icc (P₀ - δ) (P₀ + δ) ⊆ Ioo a b ∧
      Ioo (y₀ - η) (y₀ + η) ⊆ Ioo y_min y_max ∧
      (∀ y < y₀, {x ∈ Icc (P₀ - δ) (P₀ + δ) | g x = y} = ∅) ∧
      {x ∈ Icc (P₀ - δ) (P₀ + δ) | g x = y₀} = {P₀} ∧
      ∃ xL xR : ℝ → ℝ, StrictAntiOn xL (Ioo y₀ (y₀ + η)) ∧ StrictMonoOn xR (Ioo y₀ (y₀ + η)) ∧
        Tendsto xL (nhdsWithin y₀ (Ioi y₀)) (nhds P₀) ∧
        Tendsto xR (nhdsWithin y₀ (Ioi y₀)) (nhds P₀) ∧
        ∀ y ∈ Ioo y₀ (y₀ + η), xL y ∈ Ioo (P₀ - δ) P₀ ∧ xR y ∈ Ioo P₀ (P₀ + δ) ∧
          g (xL y) = y ∧ g (xR y) = y ∧ deriv g (xL y) < 0 ∧ 0 < deriv g (xR y) ∧
          {x ∈ Icc (P₀ - δ) (P₀ + δ) | g x = y} = {xL y, xR y} := by
  let G : ℝ → ℝ := fun x ↦ -g x
  have hderivG_eq : ∀ x, deriv G x = -deriv g x := fun x ↦ deriv.neg
  have hG₂_hd : HasDerivAt (deriv G) (-deriv (deriv g) P₀) P₀ := by
    have hfun : deriv G = fun x ↦ -deriv g x := funext hderivG_eq
    rw [hfun]; exact hg₂.hasDerivAt.fun_neg
  obtain ⟨δ, hδ_pos, η, hη_pos, hsub_ab, hsub_ny, hemptyG, hsingleG,
      XL, XR, hXL_mono, hXR_anti, hXL_lim, hXR_lim, hbr⟩ :=
    local_max_fold (g := G) hP₀ (y_min := -y_max) (y_max := -y_min) (y₀ := -y₀)
      ⟨neg_lt_neg hy₀.2, neg_lt_neg hy₀.1⟩ (fun x hx ↦ (hg₁ x hx).neg) hG₂_hd.differentiableAt
      (by simp [G, hval]) (by simp [hderivG_eq, hd₁]) (by rw [hG₂_hd.deriv]; linarith)
  have hsub_y : Ioo (y₀ - η) (y₀ + η) ⊆ Ioo y_min y_max := fun y hy ↦ by
    have hny : -y ∈ Ioo (-y_max) (-y_min) := hsub_ny ⟨by linarith [hy.2], by linarith [hy.1]⟩
    exact ⟨by linarith [hny.2], by linarith [hny.1]⟩
  have hempty : ∀ y < y₀, {x ∈ Icc (P₀ - δ) (P₀ + δ) | g x = y} = ∅ := fun y hy ↦ by
    have h := hemptyG (-y) (neg_lt_neg hy)
    ext x; simp only [mem_ofPred_eq, G, neg_inj] at h ⊢; exact Set.ext_iff.mp h x
  have hsingle : {x ∈ Icc (P₀ - δ) (P₀ + δ) | g x = y₀} = {P₀} := by
    ext x; simp only [mem_ofPred_eq, G, neg_inj] at hsingleG ⊢; exact Set.ext_iff.mp hsingleG x
  have hneg_tendsto : Tendsto (fun y : ℝ ↦ -y) (nhdsWithin y₀ (Ioi y₀))
      (nhdsWithin (-y₀) (Iio (-y₀))) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      continuous_neg.continuousAt.continuousWithinAt
      (eventually_nhdsWithin_of_forall fun y hy ↦ neg_lt_neg hy)
  refine ⟨δ, hδ_pos, η, hη_pos, hsub_ab, hsub_y, hempty, hsingle,
    fun y ↦ XL (-y), fun y ↦ XR (-y),
    fun y₁ hy₁ y₂ hy₂ hlt ↦ hXL_mono ⟨by linarith [hy₂.2], by linarith [hy₂.1]⟩
      ⟨by linarith [hy₁.2], by linarith [hy₁.1]⟩ (neg_lt_neg hlt),
    fun y₁ hy₁ y₂ hy₂ hlt ↦ hXR_anti ⟨by linarith [hy₂.2], by linarith [hy₂.1]⟩
      ⟨by linarith [hy₁.2], by linarith [hy₁.1]⟩ (neg_lt_neg hlt),
    hXL_lim.comp hneg_tendsto, hXR_lim.comp hneg_tendsto, fun y hy ↦ ?_⟩
  rcases hbr (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩ with
    ⟨hL_mem, hR_mem, hGL, hGR, hdGL, hdGR, hsetG⟩
  rw [hderivG_eq] at hdGL hdGR
  refine ⟨hL_mem, hR_mem, by linarith [hGL], by linarith [hGR], by linarith, by linarith, ?_⟩
  ext x; simp only [mem_ofPred_eq, G, neg_inj] at hsetG ⊢; exact Set.ext_iff.mp hsetG x

/-! ### Bifurcation Analysis in Relative Risk `r` -/

/-- Parameter-free profile `g(P) = π(P) - ε π'(P)(1 - P)` governing the `r`-bifurcation diagram
through the level-set relation `f(P) = g(P) - r = 0`. -/
noncomputable def rBifurcationFunc (π : ℝ → ℝ) (ε P : ℝ) : ℝ :=
  π P - ε * deriv π P * (1 - P)

/-- Definitional expansion of `rBifurcationFunc`. -/
theorem rBifurcationFunc_def (π : ℝ → ℝ) (ε P : ℝ) :
    rBifurcationFunc π ε P = π P - ε * deriv π P * (1 - P) := by rfl

/-- Decomposition of `adaptiveVectorField` into `rBifurcationFunc π ε P - r`. -/
theorem adaptiveVectorField_eq_rBifurcationFunc_sub (π : ℝ → ℝ) (r ε P : ℝ) :
    adaptiveVectorField π r ε P = rBifurcationFunc π ε P - r := by
  rw [adaptiveVectorField_def, rBifurcationFunc_def]; ring

/-- Equilibrium membership characterized as a level set `rBifurcationFunc π ε P = r` on `[0, 1]`. -/
theorem mem_equilibria_iff_rBifurcationFunc (π : ℝ → ℝ) (r ε P : ℝ) :
    P ∈ equilibria π r ε ↔ P ∈ Icc 0 1 ∧ rBifurcationFunc π ε P = r := by
  rw [mem_equilibria_iff, adaptiveVectorField_eq_rBifurcationFunc_sub, sub_eq_zero]

/-- Smoothness (`C^∞`) of `rBifurcationFunc π ε` under `IsVaccinationProbability`. -/
theorem contDiff_rBifurcationFunc {π : ℝ → ℝ} {pStar : ℝ}
    (hπ : IsVaccinationProbability π pStar) (ε : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (rBifurcationFunc π ε) := by
  have heq : rBifurcationFunc π ε = adaptiveVectorField π 0 ε :=
    funext fun P ↦ by rw [adaptiveVectorField_eq_rBifurcationFunc_sub, sub_zero]
  rw [heq]; exact hπ.contDiff_adaptiveVectorField 0 ε

/-- First derivative equality `g'(P) = f'(P)` between `rBifurcationFunc` and
`adaptiveVectorField`. -/
theorem deriv_rBifurcationFunc (π : ℝ → ℝ) (r ε P : ℝ) :
    deriv (rBifurcationFunc π ε) P = deriv (adaptiveVectorField π r ε) P := by
  have heq : adaptiveVectorField π r ε = fun Q ↦ rBifurcationFunc π ε Q - r :=
    funext (adaptiveVectorField_eq_rBifurcationFunc_sub π r ε)
  rw [heq, deriv_sub_const]

/-- Second iterated derivative equality `g''(P) = f''(P)` between `rBifurcationFunc` and
`adaptiveVectorField`. -/
theorem iteratedDeriv_two_rBifurcationFunc (π : ℝ → ℝ) (r ε P : ℝ) :
    iteratedDeriv 2 (rBifurcationFunc π ε) P = iteratedDeriv 2 (adaptiveVectorField π r ε) P := by
  rw [iteratedDeriv_two_eq_deriv_deriv, iteratedDeriv_two_eq_deriv_deriv]
  rw [funext (deriv_rBifurcationFunc π r ε)]

/-- At zero relative risk (`r = 0`) and nonnegative share `0 ≤ ε`, the equilibrium set in `[0, 1]`
is precisely the herd-immunity plateau `[pStar, 1]`. -/
theorem equilibria_r_zero {π : ℝ → ℝ} {pStar ε : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hε : 0 ≤ ε) :
    equilibria π 0 ε = Icc pStar 1 := by
  ext P
  rw [mem_equilibria_iff, mem_Icc, mem_Icc]
  refine ⟨fun ⟨hP, hf⟩ ↦ ⟨?_, hP.2⟩, fun ⟨hpS, hP1⟩ ↦ ⟨⟨hπ.pStar_pos.le.trans hpS, hP1⟩, ?_⟩⟩
  · by_contra hlt; push Not at hlt
    have hpos : 0 < π P := hπ.pos_of_mem_Ico ⟨hP.1, hlt⟩
    have hd : deriv π P ≤ 0 := hπ.deriv_nonpos_of_mem_Icc hP
    have hnonneg : 0 ≤ -ε * deriv π P * (1 - P) :=
      mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hε) hd) (sub_nonneg.mpr hP.2)
    rw [adaptiveVectorField_def] at hf; linarith
  · simpa using hπ.adaptiveVectorField_eq_neg_r_of_ge (r := 0) (ε := ε) hpS

/-- At unit relative risk (`r = 1`), the equilibria in `[0, 1]` are the solutions of
`π(P) - 1 = ε π'(P)(1 - P)`. -/
theorem equilibria_r_one (π : ℝ → ℝ) (ε : ℝ) :
    equilibria π 1 ε = {P ∈ Icc 0 1 | π P - 1 = ε * deriv π P * (1 - P)} := by
  ext P; simp only [mem_equilibria_iff, mem_ofPred_eq, adaptiveVectorField_eq_zero_iff]

/-- Bifurcation diagram in `(r, P) ∈ [0, 1] × [0, 1]` for fixed `ε`. -/
def rBifurcationSet (π : ℝ → ℝ) (ε : ℝ) : Set (ℝ × ℝ) :=
  {q | q.1 ∈ Icc 0 1 ∧ q.2 ∈ equilibria π q.1 ε}

/-- Definitional expansion of `rBifurcationSet`. -/
theorem rBifurcationSet_def (π : ℝ → ℝ) (ε : ℝ) :
    rBifurcationSet π ε = {q | q.1 ∈ Icc 0 1 ∧ q.2 ∈ equilibria π q.1 ε} := by rfl

/-- Membership characterization for `rBifurcationSet`. -/
@[simp, grind =]
theorem mem_rBifurcationSet_iff (π : ℝ → ℝ) (ε : ℝ) (q : ℝ × ℝ) :
    q ∈ rBifurcationSet π ε ↔ q.1 ∈ Icc 0 1 ∧ q.2 ∈ equilibria π q.1 ε := Iff.rfl

/-- The `r`-bifurcation diagram is the coordinate-swapped (`π / 2`-rotated) graph of
`rBifurcationFunc π ε` on `[0, 1]` cut off between horizontal levels `0` and `1`. -/
theorem rBifurcationSet_eq_swap_cutoffGraph (π : ℝ → ℝ) (ε : ℝ) :
    rBifurcationSet π ε = Prod.swap ''
      {q : ℝ × ℝ | q.1 ∈ Icc 0 1 ∧ q.2 = rBifurcationFunc π ε q.1 ∧ q.2 ∈ Icc 0 1} := by
  ext ⟨r, P⟩
  simp only [mem_rBifurcationSet_iff, mem_equilibria_iff_rBifurcationFunc, mem_image,
    mem_ofPred_eq, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
  refine ⟨fun ⟨hr, hP, hgr⟩ ↦ ⟨P, r, ⟨hP, hgr.symm, hr⟩, rfl, rfl⟩, ?_⟩
  rintro ⟨P', r', ⟨hP', hr', hr'_mem⟩, rfl, rfl⟩
  exact ⟨hr'_mem, hP', hr'.symm⟩

/-- Open-parameter bifurcation diagram in `(r, P)` with `r ∈ (0, 1)` for fixed `ε`. -/
def rBifurcationSetOpen (π : ℝ → ℝ) (ε : ℝ) : Set (ℝ × ℝ) :=
  {q | q.1 ∈ Ioo 0 1 ∧ q.2 ∈ equilibria π q.1 ε}

/-- Definitional expansion of `rBifurcationSetOpen`. -/
theorem rBifurcationSetOpen_def (π : ℝ → ℝ) (ε : ℝ) :
    rBifurcationSetOpen π ε = {q | q.1 ∈ Ioo 0 1 ∧ q.2 ∈ equilibria π q.1 ε} := by rfl

/-- Membership characterization for `rBifurcationSetOpen`. -/
@[simp, grind =]
theorem mem_rBifurcationSetOpen_iff (π : ℝ → ℝ) (ε : ℝ) (q : ℝ × ℝ) :
    q ∈ rBifurcationSetOpen π ε ↔ q.1 ∈ Ioo 0 1 ∧ q.2 ∈ equilibria π q.1 ε := Iff.rfl

/-- Open-interval cutoff graph characterization of `rBifurcationSetOpen`. -/
theorem rBifurcationSetOpen_eq_swap_cutoffGraph (π : ℝ → ℝ) (ε : ℝ) :
    rBifurcationSetOpen π ε = Prod.swap ''
      {q : ℝ × ℝ | q.1 ∈ Icc 0 1 ∧ q.2 = rBifurcationFunc π ε q.1 ∧ q.2 ∈ Ioo 0 1} := by
  ext ⟨r, P⟩
  simp only [mem_rBifurcationSetOpen_iff, mem_equilibria_iff_rBifurcationFunc, mem_image,
    mem_ofPred_eq, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
  refine ⟨fun ⟨hr, hP, hgr⟩ ↦ ⟨P, r, ⟨hP, hgr.symm, hr⟩, rfl, rfl⟩, ?_⟩
  rintro ⟨P', r', ⟨hP', hr', hr'_mem⟩, rfl, rfl⟩
  exact ⟨hr'_mem, hP', hr'.symm⟩

/-- Derivative of `adaptiveVectorField` with respect to the relative-risk parameter `r`. -/
theorem hasDerivAt_adaptiveVectorField_r (π : ℝ → ℝ) (r ε P : ℝ) :
    HasDerivAt (fun r' ↦ adaptiveVectorField π r' ε P) (-1) r := by
  have heq : (fun r' ↦ adaptiveVectorField π r' ε P) = fun r' ↦ rBifurcationFunc π ε P - r' :=
    funext fun r' ↦ adaptiveVectorField_eq_rBifurcationFunc_sub π r' ε P
  rw [heq]; simpa using (hasDerivAt_const r (rBifurcationFunc π ε P)).fun_sub (hasDerivAt_id r)

/-- Value `∂_r f = -1` of the parameter derivative in `r`. -/
theorem deriv_adaptiveVectorField_r (π : ℝ → ℝ) (r ε P : ℝ) :
    deriv (fun r' ↦ adaptiveVectorField π r' ε P) r = -1 :=
  (hasDerivAt_adaptiveVectorField_r π r ε P).deriv

/-- Parameter transversality `∂_r f ≠ 0` everywhere, ruling out parameter-degenerate
transcritical or pitchfork bifurcations in `r`. -/
theorem deriv_adaptiveVectorField_r_ne_zero (π : ℝ → ℝ) (r ε P : ℝ) :
    deriv (fun r' ↦ adaptiveVectorField π r' ε P) r ≠ 0 := by
  rw [deriv_adaptiveVectorField_r]; norm_num

/-- Implicit-differentiation identity `f'(c(r₀)) · c'(r₀) = 1` along any differentiable
equilibrium branch `r ↦ c(r)` near `r₀`. -/
theorem deriv_mul_deriv_equilibrium_curve_r {π : ℝ → ℝ} {pStar ε r₀ : ℝ} {c : ℝ → ℝ}
    (hπ : IsVaccinationProbability π pStar) (hc : DifferentiableAt ℝ c r₀)
    (heq : ∀ᶠ r in nhds r₀, c r ∈ equilibria π r ε) :
    deriv (adaptiveVectorField π r₀ ε) (c r₀) * deriv c r₀ = 1 := by
  have hg_diff : DifferentiableAt ℝ (rBifurcationFunc π ε) (c r₀) :=
    (contDiff_rBifurcationFunc hπ ε).differentiable (by simp) (c r₀)
  have hcomp : HasDerivAt (fun r ↦ rBifurcationFunc π ε (c r))
      (deriv (rBifurcationFunc π ε) (c r₀) * deriv c r₀) r₀ :=
    hg_diff.hasDerivAt.comp r₀ hc.hasDerivAt
  have hid_eq : (fun r ↦ rBifurcationFunc π ε (c r)) =ᶠ[nhds r₀] id :=
    heq.mono fun r hr ↦ (mem_equilibria_iff_rBifurcationFunc π r ε (c r)).mp hr |>.2
  rw [← deriv_rBifurcationFunc π r₀ ε (c r₀)]
  exact hcomp.unique ((hasDerivAt_id r₀).congr_of_eventuallyEq hid_eq)

/-- Explicit slope formula `c'(r₀) = (f'(c(r₀)))⁻¹` along any differentiable equilibrium branch
`r ↦ c(r)`. -/
theorem deriv_equilibrium_curve_r {π : ℝ → ℝ} {pStar ε r₀ : ℝ} {c : ℝ → ℝ}
    (hπ : IsVaccinationProbability π pStar) (hc : DifferentiableAt ℝ c r₀)
    (heq : ∀ᶠ r in nhds r₀, c r ∈ equilibria π r ε) :
    deriv c r₀ = (deriv (adaptiveVectorField π r₀ ε) (c r₀))⁻¹ :=
  eq_inv_of_mul_eq_one_right (deriv_mul_deriv_equilibrium_curve_r hπ hc heq)

/-- Along any differentiable equilibrium branch `r ↦ c(r)`, a linearly stable equilibrium strictly
decreases as the relative risk `r` increases (`c'(r₀) < 0`). -/
theorem deriv_neg_of_isLinearlyStableEquilibrium_curve_r {π : ℝ → ℝ} {pStar ε r₀ : ℝ}
    {c : ℝ → ℝ} (hπ : IsVaccinationProbability π pStar) (hc : DifferentiableAt ℝ c r₀)
    (heq : ∀ᶠ r in nhds r₀, c r ∈ equilibria π r ε)
    (hstab : IsLinearlyStableEquilibrium π r₀ ε (c r₀)) :
    deriv c r₀ < 0 := by
  rw [deriv_equilibrium_curve_r hπ hc heq]
  exact inv_lt_zero.mpr ((isLinearlyStableEquilibrium_iff _ _ _ _).mp hstab).2

/-- Along any differentiable equilibrium branch `r ↦ c(r)`, a linearly unstable equilibrium
strictly increases as the relative risk `r` increases (`0 < c'(r₀)`). -/
theorem deriv_pos_of_isLinearlyUnstableEquilibrium_curve_r {π : ℝ → ℝ} {pStar ε r₀ : ℝ}
    {c : ℝ → ℝ} (hπ : IsVaccinationProbability π pStar) (hc : DifferentiableAt ℝ c r₀)
    (heq : ∀ᶠ r in nhds r₀, c r ∈ equilibria π r ε)
    (hunstab : IsLinearlyUnstableEquilibrium π r₀ ε (c r₀)) :
    0 < deriv c r₀ := by
  rw [deriv_equilibrium_curve_r hπ hc heq]
  exact inv_pos.mpr ((isLinearlyUnstableEquilibrium_iff _ _ _ _).mp hunstab).2

/-- One-dimensional saddle-node fold bifurcation in `r` at a strict local-maximum degenerate
equilibrium (`f''(P₀) < 0`): locally in `[P₀ - δ, P₀ + δ] ⊆ (0, pStar)`, equilibria vanish for
`r > r₀`, reduce to `{P₀}` at `r = r₀`, and split for `r ∈ (r₀ - η, r₀)` into a strictly
increasing linearly unstable branch `P_u(r) < P₀` and a strictly decreasing linearly stable branch
`P_s(r) > P₀` that merge at `P₀` as `r → r₀⁻`. -/
theorem saddleNode_r_of_iteratedDeriv_two_neg {π : ℝ → ℝ} {pStar r₀ ε P₀ : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hr₀ : r₀ ∈ Ioo 0 1) (hε : 0 ≤ ε)
    (hdeg : IsDegenerateEquilibrium π r₀ ε P₀)
    (hfold : iteratedDeriv 2 (adaptiveVectorField π r₀ ε) P₀ < 0) :
    ∃ δ > 0, ∃ η > 0, Icc (P₀ - δ) (P₀ + δ) ⊆ Ioo 0 pStar ∧
      Ioo (r₀ - η) (r₀ + η) ⊆ Ioo 0 1 ∧
      (∀ r > r₀, {P ∈ Icc (P₀ - δ) (P₀ + δ) | P ∈ equilibria π r ε} = ∅) ∧
      {P ∈ Icc (P₀ - δ) (P₀ + δ) | P ∈ equilibria π r₀ ε} = {P₀} ∧
      ∃ P_u P_s : ℝ → ℝ, StrictMonoOn P_u (Ioo (r₀ - η) r₀) ∧
        StrictAntiOn P_s (Ioo (r₀ - η) r₀) ∧
        Tendsto P_u (nhdsWithin r₀ (Iio r₀)) (nhds P₀) ∧
        Tendsto P_s (nhdsWithin r₀ (Iio r₀)) (nhds P₀) ∧
        ∀ r ∈ Ioo (r₀ - η) r₀, P_u r ∈ Ioo (P₀ - δ) P₀ ∧ P_s r ∈ Ioo P₀ (P₀ + δ) ∧
          {P ∈ Icc (P₀ - δ) (P₀ + δ) | P ∈ equilibria π r ε} = {P_u r, P_s r} ∧
          IsLinearlyUnstableEquilibrium π r ε (P_u r) ∧
          IsLinearlyStableEquilibrium π r ε (P_s r) := by
  rcases (isDegenerateEquilibrium_iff _ _ _ _).mp hdeg with ⟨hP₀_eq, hP₀_d⟩
  have hP₀_Ioo : P₀ ∈ Ioo 0 pStar := mem_Ioo_pStar_of_mem_equilibria hπ hr₀ hε hP₀_eq
  let g : ℝ → ℝ := rBifurcationFunc π ε
  have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g := contDiff_rBifurcationFunc hπ ε
  have hg_diff : Differentiable ℝ g := hg_smooth.differentiable (by simp)
  have hg'_diff : Differentiable ℝ (deriv g) :=
    (contDiff_infty_iff_deriv.mp hg_smooth).2.differentiable (by simp)
  have hg_val : g P₀ = r₀ := (mem_equilibria_iff_rBifurcationFunc π r₀ ε P₀).mp hP₀_eq |>.2
  have hg_d1 : deriv g P₀ = 0 := by rw [deriv_rBifurcationFunc π r₀ ε P₀, hP₀_d]
  have hg_d2 : deriv (deriv g) P₀ < 0 := by
    rw [← iteratedDeriv_two_eq_deriv_deriv, iteratedDeriv_two_rBifurcationFunc π r₀ ε P₀]
    exact hfold
  obtain ⟨δ, hδ_pos, η, hη_pos, hsub_P, hsub_r, hempty_g, hsingle_g,
      P_u, P_s, hPu_mono, hPs_anti, hPu_lim, hPs_lim, hbr⟩ :=
    local_max_fold hP₀_Ioo hr₀ (fun x _ ↦ hg_diff x) (hg'_diff P₀) hg_val hg_d1 hg_d2
  have heq_iff : ∀ r, ∀ P ∈ Icc (P₀ - δ) (P₀ + δ), P ∈ equilibria π r ε ↔ g P = r := fun r P hP ↦ by
    rw [mem_equilibria_iff_rBifurcationFunc]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨(hsub_P hP).1.le, (hsub_P hP).2.le.trans hπ.pStar_le_one⟩, h⟩⟩
  refine ⟨δ, hδ_pos, η, hη_pos, hsub_P, hsub_r, fun r hr ↦ ?_, ?_,
    P_u, P_s, hPu_mono, hPs_anti, hPu_lim, hPs_lim, fun r hr ↦ ?_⟩
  · rw [← hempty_g r hr]; ext P; simp only [mem_ofPred_eq]; exact and_congr_right (heq_iff r P)
  · rw [← hsingle_g]; ext P; simp only [mem_ofPred_eq]; exact and_congr_right (heq_iff r₀ P)
  · obtain ⟨hPu_mem, hPs_mem, hgPu, hgPs, hdPu, hdPs, hset_g⟩ := hbr r hr
    have hPu_Icc : P_u r ∈ Icc (P₀ - δ) (P₀ + δ) := ⟨hPu_mem.1.le, by linarith [hPu_mem.2]⟩
    have hPs_Icc : P_s r ∈ Icc (P₀ - δ) (P₀ + δ) := ⟨by linarith [hPs_mem.1], hPs_mem.2.le⟩
    refine ⟨hPu_mem, hPs_mem, ?_, ?_, ?_⟩
    · rw [← hset_g]; ext P; simp only [mem_ofPred_eq]; exact and_congr_right (heq_iff r P)
    · rw [isLinearlyUnstableEquilibrium_iff, ← deriv_rBifurcationFunc π r ε (P_u r)]
      exact ⟨(heq_iff r (P_u r) hPu_Icc).mpr hgPu, hdPu⟩
    · rw [isLinearlyStableEquilibrium_iff, ← deriv_rBifurcationFunc π r ε (P_s r)]
      exact ⟨(heq_iff r (P_s r) hPs_Icc).mpr hgPs, hdPs⟩

/-- One-dimensional saddle-node fold bifurcation in `r` at a strict local-minimum degenerate
equilibrium (`0 < f''(P₀)`): locally in `[P₀ - δ, P₀ + δ] ⊆ (0, pStar)`, equilibria vanish for
`r < r₀`, reduce to `{P₀}` at `r = r₀`, and split for `r ∈ (r₀, r₀ + η)` into a strictly
decreasing linearly stable branch `P_s(r) < P₀` and a strictly increasing linearly unstable branch
`P_u(r) > P₀` that merge at `P₀` as `r → r₀⁺`. -/
theorem saddleNode_r_of_iteratedDeriv_two_pos {π : ℝ → ℝ} {pStar r₀ ε P₀ : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hr₀ : r₀ ∈ Ioo 0 1) (hε : 0 ≤ ε)
    (hdeg : IsDegenerateEquilibrium π r₀ ε P₀)
    (hfold : 0 < iteratedDeriv 2 (adaptiveVectorField π r₀ ε) P₀) :
    ∃ δ > 0, ∃ η > 0, Icc (P₀ - δ) (P₀ + δ) ⊆ Ioo 0 pStar ∧
      Ioo (r₀ - η) (r₀ + η) ⊆ Ioo 0 1 ∧
      (∀ r < r₀, {P ∈ Icc (P₀ - δ) (P₀ + δ) | P ∈ equilibria π r ε} = ∅) ∧
      {P ∈ Icc (P₀ - δ) (P₀ + δ) | P ∈ equilibria π r₀ ε} = {P₀} ∧
      ∃ P_s P_u : ℝ → ℝ, StrictAntiOn P_s (Ioo r₀ (r₀ + η)) ∧
        StrictMonoOn P_u (Ioo r₀ (r₀ + η)) ∧
        Tendsto P_s (nhdsWithin r₀ (Ioi r₀)) (nhds P₀) ∧
        Tendsto P_u (nhdsWithin r₀ (Ioi r₀)) (nhds P₀) ∧
        ∀ r ∈ Ioo r₀ (r₀ + η), P_s r ∈ Ioo (P₀ - δ) P₀ ∧ P_u r ∈ Ioo P₀ (P₀ + δ) ∧
          {P ∈ Icc (P₀ - δ) (P₀ + δ) | P ∈ equilibria π r ε} = {P_s r, P_u r} ∧
          IsLinearlyStableEquilibrium π r ε (P_s r) ∧
          IsLinearlyUnstableEquilibrium π r ε (P_u r) := by
  rcases (isDegenerateEquilibrium_iff _ _ _ _).mp hdeg with ⟨hP₀_eq, hP₀_d⟩
  have hP₀_Ioo : P₀ ∈ Ioo 0 pStar := mem_Ioo_pStar_of_mem_equilibria hπ hr₀ hε hP₀_eq
  let g : ℝ → ℝ := rBifurcationFunc π ε
  have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g := contDiff_rBifurcationFunc hπ ε
  have hg_diff : Differentiable ℝ g := hg_smooth.differentiable (by simp)
  have hg'_diff : Differentiable ℝ (deriv g) :=
    (contDiff_infty_iff_deriv.mp hg_smooth).2.differentiable (by simp)
  have hg_val : g P₀ = r₀ := (mem_equilibria_iff_rBifurcationFunc π r₀ ε P₀).mp hP₀_eq |>.2
  have hg_d1 : deriv g P₀ = 0 := by rw [deriv_rBifurcationFunc π r₀ ε P₀, hP₀_d]
  have hg_d2 : 0 < deriv (deriv g) P₀ := by
    rw [← iteratedDeriv_two_eq_deriv_deriv, iteratedDeriv_two_rBifurcationFunc π r₀ ε P₀]
    exact hfold
  obtain ⟨δ, hδ_pos, η, hη_pos, hsub_P, hsub_r, hempty_g, hsingle_g,
      P_s, P_u, hPs_anti, hPu_mono, hPs_lim, hPu_lim, hbr⟩ :=
    local_min_fold hP₀_Ioo hr₀ (fun x _ ↦ hg_diff x) (hg'_diff P₀) hg_val hg_d1 hg_d2
  have heq_iff : ∀ r, ∀ P ∈ Icc (P₀ - δ) (P₀ + δ), P ∈ equilibria π r ε ↔ g P = r := fun r P hP ↦ by
    rw [mem_equilibria_iff_rBifurcationFunc]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨(hsub_P hP).1.le, (hsub_P hP).2.le.trans hπ.pStar_le_one⟩, h⟩⟩
  refine ⟨δ, hδ_pos, η, hη_pos, hsub_P, hsub_r, fun r hr ↦ ?_, ?_,
    P_s, P_u, hPs_anti, hPu_mono, hPs_lim, hPu_lim, fun r hr ↦ ?_⟩
  · rw [← hempty_g r hr]; ext P; simp only [mem_ofPred_eq]; exact and_congr_right (heq_iff r P)
  · rw [← hsingle_g]; ext P; simp only [mem_ofPred_eq]; exact and_congr_right (heq_iff r₀ P)
  · obtain ⟨hPs_mem, hPu_mem, hgPs, hgPu, hdPs, hdPu, hset_g⟩ := hbr r hr
    have hPs_Icc : P_s r ∈ Icc (P₀ - δ) (P₀ + δ) := ⟨hPs_mem.1.le, by linarith [hPs_mem.2]⟩
    have hPu_Icc : P_u r ∈ Icc (P₀ - δ) (P₀ + δ) := ⟨by linarith [hPu_mem.1], hPu_mem.2.le⟩
    refine ⟨hPs_mem, hPu_mem, ?_, ?_, ?_⟩
    · rw [← hset_g]; ext P; simp only [mem_ofPred_eq]; exact and_congr_right (heq_iff r P)
    · rw [isLinearlyStableEquilibrium_iff, ← deriv_rBifurcationFunc π r ε (P_s r)]
      exact ⟨(heq_iff r (P_s r) hPs_Icc).mpr hgPs, hdPs⟩
    · rw [isLinearlyUnstableEquilibrium_iff, ← deriv_rBifurcationFunc π r ε (P_u r)]
      exact ⟨(heq_iff r (P_u r) hPu_Icc).mpr hgPu, hdPu⟩

/-- Combined non-inflection saddle-node bifurcation theorem in `r`: every degenerate equilibrium
`P₀` with `f''(P₀) ≠ 0` undergoes either a sub-`r₀` fold splitting (`f''(P₀) < 0`) or a super-`r₀`
fold splitting (`0 < f''(P₀)`), in both cases producing a linearly stable branch decreasing in `r`
and a linearly unstable branch increasing in `r`. -/
theorem saddleNode_r_of_iteratedDeriv_two_ne_zero {π : ℝ → ℝ} {pStar r₀ ε P₀ : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hr₀ : r₀ ∈ Ioo 0 1) (hε : 0 ≤ ε)
    (hdeg : IsDegenerateEquilibrium π r₀ ε P₀)
    (hfold : iteratedDeriv 2 (adaptiveVectorField π r₀ ε) P₀ ≠ 0) :
    (∃ δ > 0, ∃ η > 0, Icc (P₀ - δ) (P₀ + δ) ⊆ Ioo 0 pStar ∧
      Ioo (r₀ - η) (r₀ + η) ⊆ Ioo 0 1 ∧
      (∀ r > r₀, {P ∈ Icc (P₀ - δ) (P₀ + δ) | P ∈ equilibria π r ε} = ∅) ∧
      {P ∈ Icc (P₀ - δ) (P₀ + δ) | P ∈ equilibria π r₀ ε} = {P₀} ∧
      ∃ P_u P_s : ℝ → ℝ, StrictMonoOn P_u (Ioo (r₀ - η) r₀) ∧
        StrictAntiOn P_s (Ioo (r₀ - η) r₀) ∧
        Tendsto P_u (nhdsWithin r₀ (Iio r₀)) (nhds P₀) ∧
        Tendsto P_s (nhdsWithin r₀ (Iio r₀)) (nhds P₀) ∧
        ∀ r ∈ Ioo (r₀ - η) r₀, P_u r ∈ Ioo (P₀ - δ) P₀ ∧ P_s r ∈ Ioo P₀ (P₀ + δ) ∧
          {P ∈ Icc (P₀ - δ) (P₀ + δ) | P ∈ equilibria π r ε} = {P_u r, P_s r} ∧
          IsLinearlyUnstableEquilibrium π r ε (P_u r) ∧
          IsLinearlyStableEquilibrium π r ε (P_s r)) ∨
    (∃ δ > 0, ∃ η > 0, Icc (P₀ - δ) (P₀ + δ) ⊆ Ioo 0 pStar ∧
      Ioo (r₀ - η) (r₀ + η) ⊆ Ioo 0 1 ∧
      (∀ r < r₀, {P ∈ Icc (P₀ - δ) (P₀ + δ) | P ∈ equilibria π r ε} = ∅) ∧
      {P ∈ Icc (P₀ - δ) (P₀ + δ) | P ∈ equilibria π r₀ ε} = {P₀} ∧
      ∃ P_s P_u : ℝ → ℝ, StrictAntiOn P_s (Ioo r₀ (r₀ + η)) ∧
        StrictMonoOn P_u (Ioo r₀ (r₀ + η)) ∧
        Tendsto P_s (nhdsWithin r₀ (Ioi r₀)) (nhds P₀) ∧
        Tendsto P_u (nhdsWithin r₀ (Ioi r₀)) (nhds P₀) ∧
        ∀ r ∈ Ioo r₀ (r₀ + η), P_s r ∈ Ioo (P₀ - δ) P₀ ∧ P_u r ∈ Ioo P₀ (P₀ + δ) ∧
          {P ∈ Icc (P₀ - δ) (P₀ + δ) | P ∈ equilibria π r ε} = {P_s r, P_u r} ∧
          IsLinearlyStableEquilibrium π r ε (P_s r) ∧
          IsLinearlyUnstableEquilibrium π r ε (P_u r)) := by
  rcases lt_or_gt_of_ne hfold with hneg | hpos
  · exact Or.inl (saddleNode_r_of_iteratedDeriv_two_neg hπ hr₀ hε hdeg hneg)
  · exact Or.inr (saddleNode_r_of_iteratedDeriv_two_pos hπ hr₀ hε hdeg hpos)

/-! ### Bifurcation Analysis in Proportion `ε` -/

/-- Quotient profile `(π(P) - r) / (π'(P)(1 - P))` governing the `ε`-bifurcation diagram below the
herd-immunity threshold `pStar`. -/
noncomputable def epsBifurcationFunc (π : ℝ → ℝ) (r P : ℝ) : ℝ :=
  (π P - r) / (deriv π P * (1 - P))

/-- Definitional expansion of `epsBifurcationFunc`. -/
theorem epsBifurcationFunc_def (π : ℝ → ℝ) (r P : ℝ) :
    epsBifurcationFunc π r P = (π P - r) / (deriv π P * (1 - P)) := by rfl

/-- Below the herd-immunity threshold on `[0, pStar)`, strict decrease `π'(P) < 0` implies
`π'(P)(1 - P) < 0`. -/
theorem deriv_mul_one_sub_lt_zero {π : ℝ → ℝ} {pStar : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hderiv : ∀ P ∈ Ico 0 pStar, deriv π P < 0) :
    ∀ P ∈ Ico 0 pStar, deriv π P * (1 - P) < 0 := fun P hP ↦
  mul_neg_of_neg_of_pos (hderiv P hP) (sub_pos.mpr (hP.2.trans_le hπ.pStar_le_one))

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `epsBifurcationFunc π r` on `[0, pStar)` when `π' < 0` on
`[0, pStar)`. -/
theorem contDiffOn_epsBifurcationFunc {π : ℝ → ℝ} {pStar : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hderiv : ∀ P ∈ Ico 0 pStar, deriv π P < 0) (r : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (epsBifurcationFunc π r) (Ico 0 pStar) := by
  have hnum : ContDiffOn ℝ (⊤ : ℕ∞) (fun P ↦ π P - r) (Ico 0 pStar) :=
    (hπ.smooth.sub contDiff_const).contDiffOn
  have hden : ContDiffOn ℝ (⊤ : ℕ∞) (fun P ↦ deriv π P * (1 - P)) (Ico 0 pStar) :=
    (hπ.contDiff_deriv.mul (contDiff_const.sub contDiff_id)).contDiffOn
  exact hnum.div hden fun P hP ↦ (deriv_mul_one_sub_lt_zero hπ hderiv P hP).ne

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `epsBifurcationFunc π r` on `(-∞, pStar)` whenever
`deriv π P ≠ 0` for all `P < pStar`. -/
theorem contDiffOn_epsBifurcationFunc_Iio {π : ℝ → ℝ} {pStar : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hderiv : ∀ P < pStar, deriv π P ≠ 0) (r : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (epsBifurcationFunc π r) (Iio pStar) := by
  have hnum : ContDiffOn ℝ (⊤ : ℕ∞) (fun P ↦ π P - r) (Iio pStar) :=
    (hπ.smooth.sub contDiff_const).contDiffOn
  have hden : ContDiffOn ℝ (⊤ : ℕ∞) (fun P ↦ deriv π P * (1 - P)) (Iio pStar) :=
    (hπ.contDiff_deriv.mul (contDiff_const.sub contDiff_id)).contDiffOn
  exact hnum.div hden fun P (hP : P < pStar) ↦
    mul_ne_zero (hderiv P hP) (sub_pos.mpr (hP.trans_le hπ.pStar_le_one)).ne'

private theorem differentiableAt_epsBifurcationFunc {π : ℝ → ℝ} {pStar r P : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hderiv : ∀ Q ∈ Ico 0 pStar, deriv π Q < 0)
    (hP : P ∈ Ioo 0 pStar) :
    DifferentiableAt ℝ (epsBifurcationFunc π r) P :=
  ((contDiffOn_epsBifurcationFunc hπ hderiv r).contDiffAt
    (mem_nhds_iff.mpr ⟨Ioo 0 pStar, Ioo_subset_Ico_self, isOpen_Ioo, hP⟩)).differentiableAt
    (by simp)

private theorem differentiableAt_deriv_epsBifurcationFunc {π : ℝ → ℝ} {pStar r P₀ : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hderiv : ∀ Q ∈ Ico 0 pStar, deriv π Q < 0)
    (hP₀ : P₀ ∈ Ioo 0 pStar) :
    DifferentiableAt ℝ (deriv (epsBifurcationFunc π r)) P₀ := by
  let u : ℝ → ℝ := fun P ↦ π P - r
  let v : ℝ → ℝ := fun P ↦ deriv π P * (1 - P)
  have hu_s : ContDiff ℝ (⊤ : ℕ∞) u := hπ.smooth.sub contDiff_const
  have hv_s : ContDiff ℝ (⊤ : ℕ∞) v := hπ.contDiff_deriv.mul (contDiff_const.sub contDiff_id)
  have hu' : ContDiff ℝ (⊤ : ℕ∞) (deriv u) := (contDiff_infty_iff_deriv.mp hu_s).2
  have hv' : ContDiff ℝ (⊤ : ℕ∞) (deriv v) := (contDiff_infty_iff_deriv.mp hv_s).2
  let q : ℝ → ℝ := fun P ↦ (deriv u P * v P - u P * deriv v P) / v P ^ 2
  have hq_diff : DifferentiableAt ℝ q P₀ :=
    (((hu'.mul hv_s).sub (hu_s.mul hv')).differentiable (by simp) P₀).div
      ((hv_s.pow 2).differentiable (by simp) P₀)
      (pow_ne_zero 2 (deriv_mul_one_sub_lt_zero hπ hderiv P₀ (Ioo_subset_Ico_self hP₀)).ne)
  have hev : deriv (epsBifurcationFunc π r) =ᶠ[nhds P₀] q := by
    filter_upwards [isOpen_Ioo.mem_nhds hP₀] with P hP
    have hv_ne : v P ≠ 0 := (deriv_mul_one_sub_lt_zero hπ hderiv P (Ioo_subset_Ico_self hP)).ne
    exact (((hu_s.differentiable (by simp) P).hasDerivAt).div
      ((hv_s.differentiable (by simp) P).hasDerivAt) hv_ne).deriv
  exact hq_diff.congr_of_eventuallyEq hev

/-- For `0 < r` and `P ∈ [0, 1]`, `P` is an equilibrium if and only if `P < pStar` and
`epsBifurcationFunc π r P - ε = 0`. -/
theorem mem_equilibria_iff_epsBifurcationFunc {π : ℝ → ℝ} {pStar r ε P : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hderiv : ∀ Q ∈ Ico 0 pStar, deriv π Q < 0)
    (hr : 0 < r) (hP : P ∈ Icc 0 1) :
    P ∈ equilibria π r ε ↔ P < pStar ∧ epsBifurcationFunc π r P - ε = 0 := by
  refine ⟨fun heq ↦ ?_, fun ⟨hlt, hsub⟩ ↦ ?_⟩
  · have hlt : P < pStar := by
      by_contra hge; push Not at hge
      linarith [(mem_equilibria_iff π r ε P).mp heq |>.2,
        hπ.adaptiveVectorField_eq_neg_r_of_ge (r := r) (ε := ε) hge, hr]
    have hne : deriv π P * (1 - P) ≠ 0 := (deriv_mul_one_sub_lt_zero hπ hderiv P ⟨hP.1, hlt⟩).ne
    refine ⟨hlt, ?_⟩
    rw [epsBifurcationFunc_def, sub_eq_zero, div_eq_iff hne]
    linarith [pi_sub_r_eq_of_mem_equilibria heq]
  · have hne : deriv π P * (1 - P) ≠ 0 := (deriv_mul_one_sub_lt_zero hπ hderiv P ⟨hP.1, hlt⟩).ne
    rw [epsBifurcationFunc_def, sub_eq_zero, div_eq_iff hne] at hsub
    exact (mem_equilibria_iff π r ε P).mpr
      ⟨hP, (adaptiveVectorField_eq_zero_iff π r ε P).mpr (by linarith)⟩

/-- Bifurcation diagram in `(ε, P) ∈ [0, 1] × [0, 1]` for fixed `r`. -/
def epsBifurcationSet (π : ℝ → ℝ) (r : ℝ) : Set (ℝ × ℝ) :=
  {q | q.1 ∈ Icc 0 1 ∧ q.2 ∈ equilibria π r q.1}

/-- Definitional expansion of `epsBifurcationSet`. -/
theorem epsBifurcationSet_def (π : ℝ → ℝ) (r : ℝ) :
    epsBifurcationSet π r = {q | q.1 ∈ Icc 0 1 ∧ q.2 ∈ equilibria π r q.1} := by rfl

/-- Membership characterization for `epsBifurcationSet`. -/
@[simp, grind =]
theorem mem_epsBifurcationSet_iff (π : ℝ → ℝ) (r : ℝ) (q : ℝ × ℝ) :
    q ∈ epsBifurcationSet π r ↔ q.1 ∈ Icc 0 1 ∧ q.2 ∈ equilibria π r q.1 := Iff.rfl

/-- For `0 < r`, the `ε`-bifurcation diagram is the coordinate-swapped (`π / 2`-rotated) graph of
`epsBifurcationFunc π r` on `[0, pStar)` cut off between horizontal levels `0` and `1`. -/
theorem epsBifurcationSet_eq_swap_cutoffGraph {π : ℝ → ℝ} {pStar r : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hderiv : ∀ P ∈ Ico 0 pStar, deriv π P < 0)
    (hr : 0 < r) :
    epsBifurcationSet π r =
      Prod.swap ''
        {q : ℝ × ℝ | q.1 ∈ Ico 0 pStar ∧ q.2 = epsBifurcationFunc π r q.1 ∧ q.2 ∈ Icc 0 1} := by
  ext ⟨ε, P⟩
  simp only [mem_epsBifurcationSet_iff, mem_image, mem_ofPred_eq, Prod.exists, Prod.swap_prod_mk,
    Prod.mk.injEq]
  refine ⟨fun ⟨hε, hP_eq⟩ ↦ ?_, ?_⟩
  · have hP_Icc : P ∈ Icc 0 1 := (mem_equilibria_iff π r ε P).mp hP_eq |>.1
    obtain ⟨hlt, hsub⟩ := (mem_equilibria_iff_epsBifurcationFunc hπ hderiv hr hP_Icc).mp hP_eq
    exact ⟨P, ε, ⟨⟨hP_Icc.1, hlt⟩, (sub_eq_zero.mp hsub).symm, hε⟩, rfl, rfl⟩
  · rintro ⟨P', ε', ⟨hP'_Ico, hε'_eq, hε'_mem⟩, rfl, rfl⟩
    have hP'_Icc : P' ∈ Icc 0 1 := ⟨hP'_Ico.1, hP'_Ico.2.le.trans hπ.pStar_le_one⟩
    exact ⟨hε'_mem, (mem_equilibria_iff_epsBifurcationFunc hπ hderiv hr hP'_Icc).mpr
      ⟨hP'_Ico.2, sub_eq_zero.mpr hε'_eq.symm⟩⟩

/-- Derivative of `adaptiveVectorField` with respect to the vaccination share parameter `ε`. -/
theorem hasDerivAt_adaptiveVectorField_eps (π : ℝ → ℝ) (r ε P : ℝ) :
    HasDerivAt (fun ε' ↦ adaptiveVectorField π r ε' P) (-deriv π P * (1 - P)) ε := by
  have heq : (fun ε' ↦ adaptiveVectorField π r ε' P) =
      fun ε' ↦ (-r + π P) + ε' * (-deriv π P * (1 - P)) :=
    funext fun ε' ↦ by rw [adaptiveVectorField_def]; ring
  rw [heq]; simpa using (hasDerivAt_const ε (-r + π P)).fun_add
    ((hasDerivAt_id ε).mul_const (-deriv π P * (1 - P)))

/-- Value `∂_ε f = -π'(P)(1 - P)` of the parameter derivative in `ε`. -/
theorem deriv_adaptiveVectorField_eps (π : ℝ → ℝ) (r ε P : ℝ) :
    deriv (fun ε' ↦ adaptiveVectorField π r ε' P) ε = -deriv π P * (1 - P) :=
  (hasDerivAt_adaptiveVectorField_eps π r ε P).deriv

/-- Parameter transversality `0 < ∂_ε f` on `[0, pStar)`, ruling out parameter-degenerate
transcritical or pitchfork bifurcations in `ε`. -/
theorem deriv_adaptiveVectorField_eps_pos {π : ℝ → ℝ} {pStar r ε P : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hderiv : ∀ Q ∈ Ico 0 pStar, deriv π Q < 0)
    (hP : P ∈ Ico 0 pStar) :
    0 < deriv (fun ε' ↦ adaptiveVectorField π r ε' P) ε := by
  rw [deriv_adaptiveVectorField_eps]; linarith [deriv_mul_one_sub_lt_zero hπ hderiv P hP]

/-- Positive-weight factorization `f(P) = (-π'(P)(1 - P)) · (ε - epsBifurcationFunc π r P)` on
`[0, pStar)`. -/
theorem adaptiveVectorField_eq_mul_sub_epsBifurcationFunc {π : ℝ → ℝ} {pStar r ε P : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hderiv : ∀ Q ∈ Ico 0 pStar, deriv π Q < 0)
    (hP : P ∈ Ico 0 pStar) :
    adaptiveVectorField π r ε P =
      (-deriv π P * (1 - P)) * (ε - epsBifurcationFunc π r P) := by
  have hne : deriv π P * (1 - P) ≠ 0 := (deriv_mul_one_sub_lt_zero hπ hderiv P hP).ne
  have hmul : (deriv π P * (1 - P)) * epsBifurcationFunc π r P = π P - r := by
    rw [epsBifurcationFunc_def, mul_div_cancel₀ _ hne]
  calc adaptiveVectorField π r ε P
      = -ε * deriv π P * (1 - P) + (π P - r) := by rw [adaptiveVectorField_def]; ring
    _ = -ε * deriv π P * (1 - P) + (deriv π P * (1 - P)) * epsBifurcationFunc π r P := by rw [hmul]
    _ = (-deriv π P * (1 - P)) * (ε - epsBifurcationFunc π r P) := by ring

/-- First-derivative relation `f'(P₀) = -w(P₀) · E'(P₀)` at any interior point `P₀ ∈ (0, pStar)`
with `ε₀ = epsBifurcationFunc π r P₀` and positive weight `w(P₀) = -π'(P₀)(1 - P₀) > 0`. -/
theorem deriv_adaptiveVectorField_eq_of_epsBifurcationFunc {π : ℝ → ℝ} {pStar r ε₀ P₀ : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hderiv : ∀ Q ∈ Ico 0 pStar, deriv π Q < 0)
    (hP₀ : P₀ ∈ Ioo 0 pStar) (hε₀ : ε₀ = epsBifurcationFunc π r P₀) :
    deriv (adaptiveVectorField π r ε₀) P₀ =
      -(-deriv π P₀ * (1 - P₀)) * deriv (epsBifurcationFunc π r) P₀ := by
  let w : ℝ → ℝ := fun P ↦ -deriv π P * (1 - P)
  have hw_diff : DifferentiableAt ℝ w P₀ :=
    (hπ.contDiff_deriv.neg.mul (contDiff_const.sub contDiff_id)).differentiable (by simp) P₀
  have hE_diff : DifferentiableAt ℝ (epsBifurcationFunc π r) P₀ :=
    differentiableAt_epsBifurcationFunc hπ hderiv hP₀
  have hev : adaptiveVectorField π r ε₀ =ᶠ[nhds P₀]
      fun P ↦ w P * (ε₀ - epsBifurcationFunc π r P) := by
    filter_upwards [isOpen_Ioo.mem_nhds hP₀] with P hP
    exact adaptiveVectorField_eq_mul_sub_epsBifurcationFunc hπ hderiv (Ioo_subset_Ico_self hP)
  have hd : HasDerivAt (fun P ↦ w P * (ε₀ - epsBifurcationFunc π r P))
      (deriv w P₀ * (ε₀ - epsBifurcationFunc π r P₀) +
        w P₀ * (0 - deriv (epsBifurcationFunc π r) P₀)) P₀ :=
    hw_diff.hasDerivAt.fun_mul ((hasDerivAt_const P₀ ε₀).fun_sub hE_diff.hasDerivAt)
  rw [(hd.congr_of_eventuallyEq hev).deriv, hε₀]; ring

/-- Second-derivative transfer `f''(P₀) = -w(P₀) · E''(P₀)` at a critical point
`deriv (epsBifurcationFunc π r) P₀ = 0` on `(0, pStar)` with `ε₀ = epsBifurcationFunc π r P₀`. -/
theorem iteratedDeriv_two_adaptiveVectorField_eq_of_epsBifurcationFunc {π : ℝ → ℝ}
    {pStar r ε₀ P₀ : ℝ} (hπ : IsVaccinationProbability π pStar)
    (hderiv : ∀ Q ∈ Ico 0 pStar, deriv π Q < 0) (hP₀ : P₀ ∈ Ioo 0 pStar)
    (hε₀ : ε₀ = epsBifurcationFunc π r P₀) (hdE : deriv (epsBifurcationFunc π r) P₀ = 0) :
    iteratedDeriv 2 (adaptiveVectorField π r ε₀) P₀ =
      -(-deriv π P₀ * (1 - P₀)) * iteratedDeriv 2 (epsBifurcationFunc π r) P₀ := by
  rw [iteratedDeriv_two_eq_deriv_deriv, iteratedDeriv_two_eq_deriv_deriv]
  let w : ℝ → ℝ := fun P ↦ -deriv π P * (1 - P)
  let E : ℝ → ℝ := epsBifurcationFunc π r
  have hw_s : ContDiff ℝ (⊤ : ℕ∞) w := hπ.contDiff_deriv.neg.mul (contDiff_const.sub contDiff_id)
  have hw_diff : Differentiable ℝ w := hw_s.differentiable (by simp)
  have hw'_diff : Differentiable ℝ (deriv w) :=
    (contDiff_infty_iff_deriv.mp hw_s).2.differentiable (by simp)
  have hE_diff : DifferentiableAt ℝ E P₀ := differentiableAt_epsBifurcationFunc hπ hderiv hP₀
  have hE'_diff : DifferentiableAt ℝ (deriv E) P₀ :=
    differentiableAt_deriv_epsBifurcationFunc hπ hderiv hP₀
  have hev_f' : deriv (adaptiveVectorField π r ε₀) =ᶠ[nhds P₀]
      fun P ↦ deriv w P * (ε₀ - E P) - w P * deriv E P := by
    filter_upwards [isOpen_Ioo.mem_nhds hP₀] with P hP
    have hevP : adaptiveVectorField π r ε₀ =ᶠ[nhds P] fun Q ↦ w Q * (ε₀ - E Q) := by
      filter_upwards [isOpen_Ioo.mem_nhds hP] with Q hQ
      exact adaptiveVectorField_eq_mul_sub_epsBifurcationFunc hπ hderiv (Ioo_subset_Ico_self hQ)
    have hEP := differentiableAt_epsBifurcationFunc (r := r) hπ hderiv hP
    have hdP : HasDerivAt (fun Q ↦ w Q * (ε₀ - E Q))
        (deriv w P * (ε₀ - E P) + w P * (0 - deriv E P)) P :=
      (hw_diff P).hasDerivAt.fun_mul ((hasDerivAt_const P ε₀).fun_sub hEP.hasDerivAt)
    rw [(hdP.congr_of_eventuallyEq hevP).deriv]; ring
  have hd2 : HasDerivAt (fun P ↦ deriv w P * (ε₀ - E P) - w P * deriv E P)
      ((deriv (deriv w) P₀ * (ε₀ - E P₀) + deriv w P₀ * (0 - deriv E P₀)) -
        (deriv w P₀ * deriv E P₀ + w P₀ * deriv (deriv E) P₀)) P₀ :=
    ((hw'_diff P₀).hasDerivAt.fun_mul
      ((hasDerivAt_const P₀ ε₀).fun_sub hE_diff.hasDerivAt)).fun_sub
      ((hw_diff P₀).hasDerivAt.fun_mul hE'_diff.hasDerivAt)
  rw [(hd2.congr_of_eventuallyEq hev_f').deriv]
  change (deriv (deriv w) P₀ * (ε₀ - epsBifurcationFunc π r P₀) +
      deriv w P₀ * (0 - deriv (epsBifurcationFunc π r) P₀)) -
    (deriv w P₀ * deriv (epsBifurcationFunc π r) P₀ +
      w P₀ * deriv (deriv (epsBifurcationFunc π r)) P₀) =
    -w P₀ * deriv (deriv (epsBifurcationFunc π r)) P₀
  rw [hε₀, hdE]; ring

/-- Implicit-differentiation identity `E'(c(ε₀)) · c'(ε₀) = 1` along any differentiable
equilibrium branch `ε ↦ c(ε)` near `ε₀`. -/
theorem deriv_mul_deriv_equilibrium_curve_eps {π : ℝ → ℝ} {pStar r ε₀ : ℝ} {c : ℝ → ℝ}
    (hπ : IsVaccinationProbability π pStar) (hderiv : ∀ Q ∈ Ico 0 pStar, deriv π Q < 0)
    (hr : r ∈ Ioo 0 1) (hε₀ : 0 ≤ ε₀) (hc : DifferentiableAt ℝ c ε₀)
    (heq : ∀ᶠ ε in nhds ε₀, c ε ∈ equilibria π r ε) :
    deriv (epsBifurcationFunc π r) (c ε₀) * deriv c ε₀ = 1 := by
  have hc₀_Ioo : c ε₀ ∈ Ioo 0 pStar := mem_Ioo_pStar_of_mem_equilibria hπ hr hε₀ heq.self_of_nhds
  have hcomp := (differentiableAt_epsBifurcationFunc (r := r) hπ hderiv hc₀_Ioo).hasDerivAt.comp
    ε₀ hc.hasDerivAt
  have hid_eq : (fun ε ↦ epsBifurcationFunc π r (c ε)) =ᶠ[nhds ε₀] id :=
    heq.mono fun ε hε ↦ sub_eq_zero.mp
      ((mem_equilibria_iff_epsBifurcationFunc hπ hderiv hr.1
        ((mem_equilibria_iff π r ε (c ε)).mp hε).1).mp hε).2
  exact hcomp.unique ((hasDerivAt_id ε₀).congr_of_eventuallyEq hid_eq)

/-- Along any differentiable equilibrium branch `ε ↦ c(ε)` with `r ∈ (0, 1)` and `0 ≤ ε₀`, a
linearly stable equilibrium strictly increases with `ε` (`0 < c'(ε₀)`). -/
theorem deriv_pos_of_isLinearlyStableEquilibrium_curve_eps {π : ℝ → ℝ} {pStar r ε₀ : ℝ}
    {c : ℝ → ℝ} (hπ : IsVaccinationProbability π pStar)
    (hderiv : ∀ Q ∈ Ico 0 pStar, deriv π Q < 0) (hr : r ∈ Ioo 0 1) (hε₀ : 0 ≤ ε₀)
    (hc : DifferentiableAt ℝ c ε₀) (heq : ∀ᶠ ε in nhds ε₀, c ε ∈ equilibria π r ε)
    (hstab : IsLinearlyStableEquilibrium π r ε₀ (c ε₀)) :
    0 < deriv c ε₀ := by
  rcases (isLinearlyStableEquilibrium_iff _ _ _ _).mp hstab with ⟨hc₀_eq, hc₀_neg⟩
  have hc₀_Ioo : c ε₀ ∈ Ioo 0 pStar := mem_Ioo_pStar_of_mem_equilibria hπ hr hε₀ hc₀_eq
  have hε₀_val : ε₀ = epsBifurcationFunc π r (c ε₀) :=
    (sub_eq_zero.mp ((mem_equilibria_iff_epsBifurcationFunc hπ hderiv hr.1
      ((mem_equilibria_iff _ _ _ _).mp hc₀_eq).1).mp hc₀_eq).2).symm
  rw [deriv_adaptiveVectorField_eq_of_epsBifurcationFunc hπ hderiv hc₀_Ioo hε₀_val] at hc₀_neg
  have hw_pos : 0 < -deriv π (c ε₀) * (1 - c ε₀) := by
    linarith [deriv_mul_one_sub_lt_zero hπ hderiv (c ε₀) (Ioo_subset_Ico_self hc₀_Ioo)]
  have hdE_pos : 0 < deriv (epsBifurcationFunc π r) (c ε₀) := by nlinarith
  nlinarith [deriv_mul_deriv_equilibrium_curve_eps hπ hderiv hr hε₀ hc heq]

/-- Along any differentiable equilibrium branch `ε ↦ c(ε)` with `r ∈ (0, 1)` and `0 ≤ ε₀`, a
linearly unstable equilibrium strictly decreases with `ε` (`c'(ε₀) < 0`). -/
theorem deriv_neg_of_isLinearlyUnstableEquilibrium_curve_eps {π : ℝ → ℝ} {pStar r ε₀ : ℝ}
    {c : ℝ → ℝ} (hπ : IsVaccinationProbability π pStar)
    (hderiv : ∀ Q ∈ Ico 0 pStar, deriv π Q < 0) (hr : r ∈ Ioo 0 1) (hε₀ : 0 ≤ ε₀)
    (hc : DifferentiableAt ℝ c ε₀) (heq : ∀ᶠ ε in nhds ε₀, c ε ∈ equilibria π r ε)
    (hunstab : IsLinearlyUnstableEquilibrium π r ε₀ (c ε₀)) :
    deriv c ε₀ < 0 := by
  rcases (isLinearlyUnstableEquilibrium_iff _ _ _ _).mp hunstab with ⟨hc₀_eq, hc₀_pos⟩
  have hc₀_Ioo : c ε₀ ∈ Ioo 0 pStar := mem_Ioo_pStar_of_mem_equilibria hπ hr hε₀ hc₀_eq
  have hε₀_val : ε₀ = epsBifurcationFunc π r (c ε₀) :=
    (sub_eq_zero.mp ((mem_equilibria_iff_epsBifurcationFunc hπ hderiv hr.1
      ((mem_equilibria_iff _ _ _ _).mp hc₀_eq).1).mp hc₀_eq).2).symm
  rw [deriv_adaptiveVectorField_eq_of_epsBifurcationFunc hπ hderiv hc₀_Ioo hε₀_val] at hc₀_pos
  have hw_pos : 0 < -deriv π (c ε₀) * (1 - c ε₀) := by
    linarith [deriv_mul_one_sub_lt_zero hπ hderiv (c ε₀) (Ioo_subset_Ico_self hc₀_Ioo)]
  have hdE_neg : deriv (epsBifurcationFunc π r) (c ε₀) < 0 := by nlinarith
  nlinarith [deriv_mul_deriv_equilibrium_curve_eps hπ hderiv hr hε₀ hc heq]

/-- One-dimensional saddle-node fold bifurcation in `ε` when `0 < f''(P₀)` (strict local maximum
of `epsBifurcationFunc π r` at `P₀`): equilibria in `[P₀ - δ, P₀ + δ]` vanish for `ε > ε₀`,
reduce to `{P₀}` at `ε = ε₀`, and split for `ε ∈ (ε₀ - η, ε₀)` into a strictly increasing
linearly stable branch `P_s(ε) < P₀` and a strictly decreasing linearly unstable branch
`P_u(ε) > P₀` converging to `P₀` as `ε → ε₀⁻`. -/
theorem saddleNode_eps_of_iteratedDeriv_two_pos {π : ℝ → ℝ} {pStar r ε₀ P₀ : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hderiv : ∀ Q ∈ Ico 0 pStar, deriv π Q < 0)
    (hr : r ∈ Ioo 0 1) (hε₀ : ε₀ ∈ Ioo 0 1) (hdeg : IsDegenerateEquilibrium π r ε₀ P₀)
    (hfold : 0 < iteratedDeriv 2 (adaptiveVectorField π r ε₀) P₀) :
    ∃ δ > 0, ∃ η > 0, Icc (P₀ - δ) (P₀ + δ) ⊆ Ioo 0 pStar ∧
      Ioo (ε₀ - η) (ε₀ + η) ⊆ Ioo 0 1 ∧
      (∀ ε > ε₀, {P ∈ Icc (P₀ - δ) (P₀ + δ) | P ∈ equilibria π r ε} = ∅) ∧
      {P ∈ Icc (P₀ - δ) (P₀ + δ) | P ∈ equilibria π r ε₀} = {P₀} ∧
      ∃ P_s P_u : ℝ → ℝ, StrictMonoOn P_s (Ioo (ε₀ - η) ε₀) ∧
        StrictAntiOn P_u (Ioo (ε₀ - η) ε₀) ∧
        Tendsto P_s (nhdsWithin ε₀ (Iio ε₀)) (nhds P₀) ∧
        Tendsto P_u (nhdsWithin ε₀ (Iio ε₀)) (nhds P₀) ∧
        ∀ ε ∈ Ioo (ε₀ - η) ε₀, P_s ε ∈ Ioo (P₀ - δ) P₀ ∧ P_u ε ∈ Ioo P₀ (P₀ + δ) ∧
          {P ∈ Icc (P₀ - δ) (P₀ + δ) | P ∈ equilibria π r ε} = {P_s ε, P_u ε} ∧
          IsLinearlyStableEquilibrium π r ε (P_s ε) ∧
          IsLinearlyUnstableEquilibrium π r ε (P_u ε) := by
  rcases (isDegenerateEquilibrium_iff _ _ _ _).mp hdeg with ⟨hP₀_eq, hP₀_d⟩
  have hP₀_Ioo : P₀ ∈ Ioo 0 pStar := mem_Ioo_pStar_of_mem_equilibria hπ hr hε₀.1.le hP₀_eq
  let E : ℝ → ℝ := epsBifurcationFunc π r
  have hE_val : E P₀ = ε₀ := sub_eq_zero.mp ((mem_equilibria_iff_epsBifurcationFunc hπ hderiv hr.1
    ((mem_equilibria_iff _ _ _ _).mp hP₀_eq).1).mp hP₀_eq).2
  have hw₀_pos : 0 < -deriv π P₀ * (1 - P₀) := by
    linarith [deriv_mul_one_sub_lt_zero hπ hderiv P₀ (Ioo_subset_Ico_self hP₀_Ioo)]
  have hE_d1 : deriv E P₀ = 0 := by
    have hd := deriv_adaptiveVectorField_eq_of_epsBifurcationFunc hπ hderiv hP₀_Ioo hE_val.symm
    rw [hP₀_d] at hd; nlinarith
  have hE_d2 : deriv (deriv E) P₀ < 0 := by
    have hd2 := iteratedDeriv_two_adaptiveVectorField_eq_of_epsBifurcationFunc hπ hderiv hP₀_Ioo
      hE_val.symm hE_d1
    rw [iteratedDeriv_two_eq_deriv_deriv (epsBifurcationFunc π r) P₀] at hd2
    change deriv (deriv (epsBifurcationFunc π r)) P₀ < 0
    nlinarith [hfold, hd2]
  obtain ⟨δ, hδ_pos, η, hη_pos, hsub_P, hsub_ε, hempty_E, hsingle_E,
      P_s, P_u, hPs_mono, hPu_anti, hPs_lim, hPu_lim, hbr⟩ :=
    local_max_fold hP₀_Ioo hε₀ (fun x hx ↦ differentiableAt_epsBifurcationFunc hπ hderiv hx)
      (differentiableAt_deriv_epsBifurcationFunc hπ hderiv hP₀_Ioo) hE_val hE_d1 hE_d2
  have heq_iff : ∀ ε, ∀ P ∈ Icc (P₀ - δ) (P₀ + δ), P ∈ equilibria π r ε ↔ E P = ε := fun ε P hP ↦ by
    have hPIoo := hsub_P hP
    rw [mem_equilibria_iff_epsBifurcationFunc hπ hderiv hr.1
      ⟨hPIoo.1.le, hPIoo.2.le.trans hπ.pStar_le_one⟩, sub_eq_zero]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hPIoo.2, h⟩⟩
  refine ⟨δ, hδ_pos, η, hη_pos, hsub_P, hsub_ε, fun ε hε ↦ ?_, ?_,
    P_s, P_u, hPs_mono, hPu_anti, hPs_lim, hPu_lim, fun ε hε ↦ ?_⟩
  · rw [← hempty_E ε hε]; ext P; simp only [mem_ofPred_eq]; exact and_congr_right (heq_iff ε P)
  · rw [← hsingle_E]; ext P; simp only [mem_ofPred_eq]; exact and_congr_right (heq_iff ε₀ P)
  · obtain ⟨hPs_mem, hPu_mem, hEPs, hEPu, hdPs, hdPu, hset_E⟩ := hbr ε hε
    have hPs_Icc : P_s ε ∈ Icc (P₀ - δ) (P₀ + δ) := ⟨hPs_mem.1.le, by linarith [hPs_mem.2]⟩
    have hPu_Icc : P_u ε ∈ Icc (P₀ - δ) (P₀ + δ) := ⟨by linarith [hPu_mem.1], hPu_mem.2.le⟩
    have hw_Ps : 0 < -deriv π (P_s ε) * (1 - P_s ε) := by
      linarith [deriv_mul_one_sub_lt_zero hπ hderiv (P_s ε) (Ioo_subset_Ico_self (hsub_P hPs_Icc))]
    have hw_Pu : 0 < -deriv π (P_u ε) * (1 - P_u ε) := by
      linarith [deriv_mul_one_sub_lt_zero hπ hderiv (P_u ε) (Ioo_subset_Ico_self (hsub_P hPu_Icc))]
    refine ⟨hPs_mem, hPu_mem, ?_, ?_, ?_⟩
    · rw [← hset_E]; ext P; simp only [mem_ofPred_eq]; exact and_congr_right (heq_iff ε P)
    · rw [isLinearlyStableEquilibrium_iff,
        deriv_adaptiveVectorField_eq_of_epsBifurcationFunc hπ hderiv (hsub_P hPs_Icc) hEPs.symm]
      exact ⟨(heq_iff ε (P_s ε) hPs_Icc).mpr hEPs, by nlinarith⟩
    · rw [isLinearlyUnstableEquilibrium_iff,
        deriv_adaptiveVectorField_eq_of_epsBifurcationFunc hπ hderiv (hsub_P hPu_Icc) hEPu.symm]
      exact ⟨(heq_iff ε (P_u ε) hPu_Icc).mpr hEPu, by nlinarith⟩

/-- One-dimensional saddle-node fold bifurcation in `ε` when `f''(P₀) < 0` (strict local minimum
of `epsBifurcationFunc π r` at `P₀`): equilibria in `[P₀ - δ, P₀ + δ]` vanish for `ε < ε₀`,
reduce to `{P₀}` at `ε = ε₀`, and split for `ε ∈ (ε₀, ε₀ + η)` into a strictly decreasing
linearly unstable branch `P_u(ε) < P₀` and a strictly increasing linearly stable branch
`P_s(ε) > P₀` converging to `P₀` as `ε → ε₀⁺`. -/
theorem saddleNode_eps_of_iteratedDeriv_two_neg {π : ℝ → ℝ} {pStar r ε₀ P₀ : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hderiv : ∀ Q ∈ Ico 0 pStar, deriv π Q < 0)
    (hr : r ∈ Ioo 0 1) (hε₀ : ε₀ ∈ Ioo 0 1) (hdeg : IsDegenerateEquilibrium π r ε₀ P₀)
    (hfold : iteratedDeriv 2 (adaptiveVectorField π r ε₀) P₀ < 0) :
    ∃ δ > 0, ∃ η > 0, Icc (P₀ - δ) (P₀ + δ) ⊆ Ioo 0 pStar ∧
      Ioo (ε₀ - η) (ε₀ + η) ⊆ Ioo 0 1 ∧
      (∀ ε < ε₀, {P ∈ Icc (P₀ - δ) (P₀ + δ) | P ∈ equilibria π r ε} = ∅) ∧
      {P ∈ Icc (P₀ - δ) (P₀ + δ) | P ∈ equilibria π r ε₀} = {P₀} ∧
      ∃ P_u P_s : ℝ → ℝ, StrictAntiOn P_u (Ioo ε₀ (ε₀ + η)) ∧
        StrictMonoOn P_s (Ioo ε₀ (ε₀ + η)) ∧
        Tendsto P_u (nhdsWithin ε₀ (Ioi ε₀)) (nhds P₀) ∧
        Tendsto P_s (nhdsWithin ε₀ (Ioi ε₀)) (nhds P₀) ∧
        ∀ ε ∈ Ioo ε₀ (ε₀ + η), P_u ε ∈ Ioo (P₀ - δ) P₀ ∧ P_s ε ∈ Ioo P₀ (P₀ + δ) ∧
          {P ∈ Icc (P₀ - δ) (P₀ + δ) | P ∈ equilibria π r ε} = {P_u ε, P_s ε} ∧
          IsLinearlyUnstableEquilibrium π r ε (P_u ε) ∧
          IsLinearlyStableEquilibrium π r ε (P_s ε) := by
  rcases (isDegenerateEquilibrium_iff _ _ _ _).mp hdeg with ⟨hP₀_eq, hP₀_d⟩
  have hP₀_Ioo : P₀ ∈ Ioo 0 pStar := mem_Ioo_pStar_of_mem_equilibria hπ hr hε₀.1.le hP₀_eq
  let E : ℝ → ℝ := epsBifurcationFunc π r
  have hE_val : E P₀ = ε₀ := sub_eq_zero.mp ((mem_equilibria_iff_epsBifurcationFunc hπ hderiv hr.1
    ((mem_equilibria_iff _ _ _ _).mp hP₀_eq).1).mp hP₀_eq).2
  have hw₀_pos : 0 < -deriv π P₀ * (1 - P₀) := by
    linarith [deriv_mul_one_sub_lt_zero hπ hderiv P₀ (Ioo_subset_Ico_self hP₀_Ioo)]
  have hE_d1 : deriv E P₀ = 0 := by
    have hd := deriv_adaptiveVectorField_eq_of_epsBifurcationFunc hπ hderiv hP₀_Ioo hE_val.symm
    rw [hP₀_d] at hd; nlinarith
  have hE_d2 : 0 < deriv (deriv E) P₀ := by
    have hd2 := iteratedDeriv_two_adaptiveVectorField_eq_of_epsBifurcationFunc hπ hderiv hP₀_Ioo
      hE_val.symm hE_d1
    rw [iteratedDeriv_two_eq_deriv_deriv (epsBifurcationFunc π r) P₀] at hd2
    change 0 < deriv (deriv (epsBifurcationFunc π r)) P₀
    nlinarith [hfold, hd2]
  obtain ⟨δ, hδ_pos, η, hη_pos, hsub_P, hsub_ε, hempty_E, hsingle_E,
      P_u, P_s, hPu_anti, hPs_mono, hPu_lim, hPs_lim, hbr⟩ :=
    local_min_fold hP₀_Ioo hε₀ (fun x hx ↦ differentiableAt_epsBifurcationFunc hπ hderiv hx)
      (differentiableAt_deriv_epsBifurcationFunc hπ hderiv hP₀_Ioo) hE_val hE_d1 hE_d2
  have heq_iff : ∀ ε, ∀ P ∈ Icc (P₀ - δ) (P₀ + δ), P ∈ equilibria π r ε ↔ E P = ε := fun ε P hP ↦ by
    have hPIoo := hsub_P hP
    rw [mem_equilibria_iff_epsBifurcationFunc hπ hderiv hr.1
      ⟨hPIoo.1.le, hPIoo.2.le.trans hπ.pStar_le_one⟩, sub_eq_zero]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hPIoo.2, h⟩⟩
  refine ⟨δ, hδ_pos, η, hη_pos, hsub_P, hsub_ε, fun ε hε ↦ ?_, ?_,
    P_u, P_s, hPu_anti, hPs_mono, hPu_lim, hPs_lim, fun ε hε ↦ ?_⟩
  · rw [← hempty_E ε hε]; ext P; simp only [mem_ofPred_eq]; exact and_congr_right (heq_iff ε P)
  · rw [← hsingle_E]; ext P; simp only [mem_ofPred_eq]; exact and_congr_right (heq_iff ε₀ P)
  · obtain ⟨hPu_mem, hPs_mem, hEPu, hEPs, hdPu, hdPs, hset_E⟩ := hbr ε hε
    have hPu_Icc : P_u ε ∈ Icc (P₀ - δ) (P₀ + δ) := ⟨hPu_mem.1.le, by linarith [hPu_mem.2]⟩
    have hPs_Icc : P_s ε ∈ Icc (P₀ - δ) (P₀ + δ) := ⟨by linarith [hPs_mem.1], hPs_mem.2.le⟩
    have hw_Pu : 0 < -deriv π (P_u ε) * (1 - P_u ε) := by
      linarith [deriv_mul_one_sub_lt_zero hπ hderiv (P_u ε) (Ioo_subset_Ico_self (hsub_P hPu_Icc))]
    have hw_Ps : 0 < -deriv π (P_s ε) * (1 - P_s ε) := by
      linarith [deriv_mul_one_sub_lt_zero hπ hderiv (P_s ε) (Ioo_subset_Ico_self (hsub_P hPs_Icc))]
    refine ⟨hPu_mem, hPs_mem, ?_, ?_, ?_⟩
    · rw [← hset_E]; ext P; simp only [mem_ofPred_eq]; exact and_congr_right (heq_iff ε P)
    · rw [isLinearlyUnstableEquilibrium_iff,
        deriv_adaptiveVectorField_eq_of_epsBifurcationFunc hπ hderiv (hsub_P hPu_Icc) hEPu.symm]
      exact ⟨(heq_iff ε (P_u ε) hPu_Icc).mpr hEPu, by nlinarith⟩
    · rw [isLinearlyStableEquilibrium_iff,
        deriv_adaptiveVectorField_eq_of_epsBifurcationFunc hπ hderiv (hsub_P hPs_Icc) hEPs.symm]
      exact ⟨(heq_iff ε (P_s ε) hPs_Icc).mpr hEPs, by nlinarith⟩

/-- Combined non-inflection saddle-node bifurcation theorem in `ε`: every degenerate equilibrium
`P₀` at `(r, ε₀) ∈ (0, 1) × (0, 1)` with `f''(P₀) ≠ 0` undergoes a local fold bifurcation with no
equilibria in `[P₀ - δ, P₀ + δ]` on one side of `ε₀`, the unique equilibrium `{P₀}` at `ε₀`, and
exactly two equilibria `P₁(ε) < P₀ < P₂(ε)` of opposite linear stability converging to `P₀` on the
other side of `ε₀`. -/
theorem saddleNode_eps_of_iteratedDeriv_two_ne_zero {π : ℝ → ℝ} {pStar r ε₀ P₀ : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hderiv : ∀ Q ∈ Ico 0 pStar, deriv π Q < 0)
    (hr : r ∈ Ioo 0 1) (hε₀ : ε₀ ∈ Ioo 0 1) (hdeg : IsDegenerateEquilibrium π r ε₀ P₀)
    (hfold : iteratedDeriv 2 (adaptiveVectorField π r ε₀) P₀ ≠ 0) :
    (∃ δ > 0, ∃ η > 0, Icc (P₀ - δ) (P₀ + δ) ⊆ Ioo 0 pStar ∧
      Ioo (ε₀ - η) (ε₀ + η) ⊆ Ioo 0 1 ∧
      (∀ ε > ε₀, {P ∈ Icc (P₀ - δ) (P₀ + δ) | P ∈ equilibria π r ε} = ∅) ∧
      {P ∈ Icc (P₀ - δ) (P₀ + δ) | P ∈ equilibria π r ε₀} = {P₀} ∧
      ∃ P_s P_u : ℝ → ℝ, StrictMonoOn P_s (Ioo (ε₀ - η) ε₀) ∧
        StrictAntiOn P_u (Ioo (ε₀ - η) ε₀) ∧
        Tendsto P_s (nhdsWithin ε₀ (Iio ε₀)) (nhds P₀) ∧
        Tendsto P_u (nhdsWithin ε₀ (Iio ε₀)) (nhds P₀) ∧
        ∀ ε ∈ Ioo (ε₀ - η) ε₀, P_s ε ∈ Ioo (P₀ - δ) P₀ ∧ P_u ε ∈ Ioo P₀ (P₀ + δ) ∧
          {P ∈ Icc (P₀ - δ) (P₀ + δ) | P ∈ equilibria π r ε} = {P_s ε, P_u ε} ∧
          IsLinearlyStableEquilibrium π r ε (P_s ε) ∧
          IsLinearlyUnstableEquilibrium π r ε (P_u ε)) ∨
    (∃ δ > 0, ∃ η > 0, Icc (P₀ - δ) (P₀ + δ) ⊆ Ioo 0 pStar ∧
      Ioo (ε₀ - η) (ε₀ + η) ⊆ Ioo 0 1 ∧
      (∀ ε < ε₀, {P ∈ Icc (P₀ - δ) (P₀ + δ) | P ∈ equilibria π r ε} = ∅) ∧
      {P ∈ Icc (P₀ - δ) (P₀ + δ) | P ∈ equilibria π r ε₀} = {P₀} ∧
      ∃ P_u P_s : ℝ → ℝ, StrictAntiOn P_u (Ioo ε₀ (ε₀ + η)) ∧
        StrictMonoOn P_s (Ioo ε₀ (ε₀ + η)) ∧
        Tendsto P_u (nhdsWithin ε₀ (Ioi ε₀)) (nhds P₀) ∧
        Tendsto P_s (nhdsWithin ε₀ (Ioi ε₀)) (nhds P₀) ∧
        ∀ ε ∈ Ioo ε₀ (ε₀ + η), P_u ε ∈ Ioo (P₀ - δ) P₀ ∧ P_s ε ∈ Ioo P₀ (P₀ + δ) ∧
          {P ∈ Icc (P₀ - δ) (P₀ + δ) | P ∈ equilibria π r ε} = {P_u ε, P_s ε} ∧
          IsLinearlyUnstableEquilibrium π r ε (P_u ε) ∧
          IsLinearlyStableEquilibrium π r ε (P_s ε)) := by
  rcases lt_or_gt_of_ne hfold with hneg | hpos
  · exact Or.inr (saddleNode_eps_of_iteratedDeriv_two_neg hπ hderiv hr hε₀ hdeg hneg)
  · exact Or.inl (saddleNode_eps_of_iteratedDeriv_two_pos hπ hderiv hr hε₀ hdeg hpos)

/-! ### Joint `(P, r, ε)` Bifurcation Surface and Parametric Tangency Curve -/

/-- Three-dimensional equilibrium surface in `(P, r, ε) ∈ [0, 1]^3`. -/
def jointBifurcationSurface (π : ℝ → ℝ) : Set (ℝ × ℝ × ℝ) :=
  {q | q.1 ∈ Icc 0 1 ∧ q.2.1 ∈ Icc 0 1 ∧ q.2.2 ∈ Icc 0 1 ∧ q.1 ∈ equilibria π q.2.1 q.2.2}

/-- Definitional expansion of `jointBifurcationSurface`. -/
theorem jointBifurcationSurface_def (π : ℝ → ℝ) :
    jointBifurcationSurface π =
      {q | q.1 ∈ Icc 0 1 ∧ q.2.1 ∈ Icc 0 1 ∧ q.2.2 ∈ Icc 0 1 ∧
        q.1 ∈ equilibria π q.2.1 q.2.2} := by rfl

/-- Membership characterization for `jointBifurcationSurface`. -/
@[simp, grind =]
theorem mem_jointBifurcationSurface_iff (π : ℝ → ℝ) (q : ℝ × ℝ × ℝ) :
    q ∈ jointBifurcationSurface π ↔
      q.1 ∈ Icc 0 1 ∧ q.2.1 ∈ Icc 0 1 ∧ q.2.2 ∈ Icc 0 1 ∧
        q.1 ∈ equilibria π q.2.1 q.2.2 := Iff.rfl

/-- Graph representation of `jointBifurcationSurface` as the `[0, 1]^3`-cutoff of the surface
`r = rBifurcationFunc π ε P`. -/
theorem jointBifurcationSurface_eq_graph (π : ℝ → ℝ) :
    jointBifurcationSurface π =
      {q | q.1 ∈ Icc 0 1 ∧ q.2.1 ∈ Icc 0 1 ∧ q.2.2 ∈ Icc 0 1 ∧
        q.2.1 = rBifurcationFunc π q.2.2 q.1} := by
  ext ⟨P, r, ε⟩
  simp only [mem_jointBifurcationSurface_iff, mem_equilibria_iff_rBifurcationFunc, mem_ofPred_eq]
  tauto

/-- Intersecting `jointBifurcationSurface` with a fixed parameter line `(r, ε) ∈ [0, 1]^2`
recovers the exact equilibrium set `equilibria π r ε`. -/
theorem section_jointBifurcationSurface_r_eps (π : ℝ → ℝ) {r ε : ℝ}
    (hr : r ∈ Icc 0 1) (hε : ε ∈ Icc 0 1) :
    {P | (P, r, ε) ∈ jointBifurcationSurface π} = equilibria π r ε := by
  ext P
  simp only [mem_ofPred_eq, mem_jointBifurcationSurface_iff, hr, hε, true_and]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨(mem_equilibria_iff π r ε P).mp h |>.1, h⟩⟩

/-- Intersecting `jointBifurcationSurface` with a plane of constant `ε ∈ [0, 1]` recovers
`rBifurcationSet π ε`. -/
theorem section_jointBifurcationSurface_eps (π : ℝ → ℝ) {ε : ℝ} (hε : ε ∈ Icc 0 1) :
    {p : ℝ × ℝ | (p.2, p.1, ε) ∈ jointBifurcationSurface π} = rBifurcationSet π ε := by
  ext ⟨r, P⟩
  simp only [mem_ofPred_eq, mem_jointBifurcationSurface_iff, mem_rBifurcationSet_iff, hε, true_and]
  exact ⟨fun ⟨_, hr, hP⟩ ↦ ⟨hr, hP⟩,
    fun ⟨hr, hP⟩ ↦ ⟨(mem_equilibria_iff π r ε P).mp hP |>.1, hr, hP⟩⟩

/-- Intersecting `jointBifurcationSurface` with a plane of constant `r ∈ [0, 1]` recovers
`epsBifurcationSet π r`. -/
theorem section_jointBifurcationSurface_r (π : ℝ → ℝ) {r : ℝ} (hr : r ∈ Icc 0 1) :
    {p : ℝ × ℝ | (p.2, r, p.1) ∈ jointBifurcationSurface π} = epsBifurcationSet π r := by
  ext ⟨ε, P⟩
  simp only [mem_ofPred_eq, mem_jointBifurcationSurface_iff, mem_epsBifurcationSet_iff, hr,
    true_and]
  exact ⟨fun ⟨_, hε, hP⟩ ↦ ⟨hε, hP⟩,
    fun ⟨hε, hP⟩ ↦ ⟨(mem_equilibria_iff π r ε P).mp hP |>.1, hε, hP⟩⟩

/-- Joint `C^∞` smoothness of `(P, ε) ↦ rBifurcationFunc π ε P` on `ℝ × ℝ`. -/
theorem contDiff_uncurry_rBifurcationFunc {π : ℝ → ℝ} {pStar : ℝ}
    (hπ : IsVaccinationProbability π pStar) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ rBifurcationFunc π p.2 p.1) := by
  have heq : (fun p : ℝ × ℝ ↦ rBifurcationFunc π p.2 p.1) =
      fun p : ℝ × ℝ ↦ π p.1 - p.2 * deriv π p.1 * (1 - p.1) :=
    funext fun p ↦ rBifurcationFunc_def π p.2 p.1
  rw [heq]
  exact (hπ.smooth.comp contDiff_fst).sub
    ((contDiff_snd.mul (hπ.contDiff_deriv.comp contDiff_fst)).mul
      (contDiff_const.sub contDiff_fst))

/-- Parametric `ε`-coordinate `ε(P) = π'(P) / (π''(P)(1 - P) - π'(P))` of the fold tangency
curve. -/
noncomputable def bifurcationEpsilon (π : ℝ → ℝ) (P : ℝ) : ℝ :=
  deriv π P / (iteratedDeriv 2 π P * (1 - P) - deriv π P)

/-- Definitional expansion of `bifurcationEpsilon`. -/
theorem bifurcationEpsilon_def (π : ℝ → ℝ) (P : ℝ) :
    bifurcationEpsilon π P = deriv π P / (iteratedDeriv 2 π P * (1 - P) - deriv π P) := by rfl

/-- Parametric `r`-coordinate `r(P) = π(P) - (π'(P))^2 (1 - P) / (π''(P)(1 - P) - π'(P))` of the
fold tangency curve. -/
noncomputable def bifurcationR (π : ℝ → ℝ) (P : ℝ) : ℝ :=
  π P - (deriv π P) ^ 2 * (1 - P) / (iteratedDeriv 2 π P * (1 - P) - deriv π P)

/-- Definitional expansion of `bifurcationR`. -/
theorem bifurcationR_def (π : ℝ → ℝ) (P : ℝ) :
    bifurcationR π P =
      π P - (deriv π P) ^ 2 * (1 - P) / (iteratedDeriv 2 π P * (1 - P) - deriv π P) := by rfl

/-- Equivalence between `IsDegenerateEquilibrium π r ε P` for `P ∈ [0, 1]` and the linear tangency
system in `(r, ε)`. -/
theorem tangency_system_iff_isDegenerateEquilibrium {π : ℝ → ℝ} {pStar r ε P : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hP : P ∈ Icc 0 1) :
    IsDegenerateEquilibrium π r ε P ↔
      ε * deriv π P * (1 - P) + r = π P ∧
        ε * (iteratedDeriv 2 π P * (1 - P) - deriv π P) = deriv π P := by
  rw [isDegenerateEquilibrium_iff, mem_equilibria_iff, adaptiveVectorField_eq_zero_iff,
    hπ.deriv_adaptiveVectorField r ε P]
  exact ⟨fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨⟨hP, by linarith⟩, by linarith⟩⟩

/-- Parametric bifurcation-curve characterization: for `P ∈ [0, 1]` with `deriv π P ≠ 0`, `(r, ε)`
makes `P` a degenerate equilibrium if and only if `π''(P)(1 - P) - π'(P) ≠ 0`,
`ε = bifurcationEpsilon π P`, and `r = bifurcationR π P`. -/
theorem isDegenerateEquilibrium_iff_bifurcationCurve {π : ℝ → ℝ} {pStar r ε P : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hP : P ∈ Icc 0 1) (hd : deriv π P ≠ 0) :
    IsDegenerateEquilibrium π r ε P ↔
      iteratedDeriv 2 π P * (1 - P) - deriv π P ≠ 0 ∧
        ε = bifurcationEpsilon π P ∧ r = bifurcationR π P := by
  rw [tangency_system_iff_isDegenerateEquilibrium hπ hP, bifurcationEpsilon_def, bifurcationR_def]
  set D : ℝ := iteratedDeriv 2 π P * (1 - P) - deriv π P
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨hD, hε_eq, hr_eq⟩ ↦ ?_⟩
  · have hD : D ≠ 0 := fun h0 ↦ hd (by rw [h0, mul_zero] at h2; exact h2.symm)
    have hε_eq : ε = deriv π P / D := (eq_div_iff hD).mpr h2
    refine ⟨hD, hε_eq, ?_⟩
    have hr_eq : r = π P - ε * deriv π P * (1 - P) := by linarith
    rw [hr_eq, hε_eq]
    ring
  · refine ⟨?_, by rw [hε_eq, div_mul_cancel₀ _ hD]⟩
    rw [hε_eq, hr_eq]
    ring

/-- Every degenerate equilibrium at `r ∈ (0, 1)` and `0 ≤ ε` lies on `(0, pStar)` and satisfies
`(ε, r) = (bifurcationEpsilon π P, bifurcationR π P)` whenever `π' < 0` on `[0, pStar)`. -/
theorem eq_bifurcationCurve_of_isDegenerateEquilibrium {π : ℝ → ℝ} {pStar r ε P : ℝ}
    (hπ : IsVaccinationProbability π pStar) (hderiv : ∀ Q ∈ Ico 0 pStar, deriv π Q < 0)
    (hr : r ∈ Ioo 0 1) (hε : 0 ≤ ε) (hdeg : IsDegenerateEquilibrium π r ε P) :
    P ∈ Ioo 0 pStar ∧ iteratedDeriv 2 π P * (1 - P) - deriv π P ≠ 0 ∧
      ε = bifurcationEpsilon π P ∧ r = bifurcationR π P := by
  have hP_eq : P ∈ equilibria π r ε := (isDegenerateEquilibrium_iff _ _ _ _).mp hdeg |>.1
  have hP_Icc : P ∈ Icc 0 1 := (mem_equilibria_iff _ _ _ _).mp hP_eq |>.1
  have hP_Ioo : P ∈ Ioo 0 pStar := mem_Ioo_pStar_of_mem_equilibria hπ hr hε hP_eq
  have hd : deriv π P ≠ 0 := (hderiv P (Ioo_subset_Ico_self hP_Ioo)).ne
  exact ⟨hP_Ioo, (isDegenerateEquilibrium_iff_bifurcationCurve hπ hP_Icc hd).mp hdeg⟩

/-- At any point `P < 1` where `π'(P) < 0` and `0 ≤ π''(P)`, `bifurcationEpsilon π P < 0`,
precluding degenerate equilibria in the physical regime `0 ≤ ε`. -/
theorem bifurcationEpsilon_neg_of_iteratedDeriv_two_nonneg {π : ℝ → ℝ} {P : ℝ}
    (hP : P < 1) (hd1 : deriv π P < 0) (hd2 : 0 ≤ iteratedDeriv 2 π P) :
    bifurcationEpsilon π P < 0 := by
  rw [bifurcationEpsilon_def]
  have hden : 0 < iteratedDeriv 2 π P * (1 - P) - deriv π P := by
    nlinarith [mul_nonneg hd2 (sub_pos.mpr hP).le]
  exact div_neg_of_neg_of_pos hd1 hden

end Papers.arxiv_2411_09519
