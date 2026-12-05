module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatih Selim Aktas, Mustafa Celebi Pinar,
   "Separable Bregman Framework for Sparsity Constrained Nonlinear Optimization",
   arXiv:2409.12343, https://arxiv.org/abs/2409.12343. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2409_12343.BregmanPrelims
public import Papers.arxiv_2409_12343.DiagonalScalingSDP
public import Papers.arxiv_2409_12343.IWHTConvergence
public import Papers.arxiv_2409_12343.SparseProjection

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# IWHT Sparsity Pattern Changes and Convergence Rates

This module formalizes Section 4.2 (Theorem 4.9 and Corollary 4.10) and Appendix B of Fatih Selim
Aktaş and Mustafa Çelebi Pınar, "Separable Bregman Framework for Sparsity Constrained Nonlinear
Optimization" (`arXiv:2409.12343v1`) under standard Lean axioms.

## Main declarations

- **Sparsity pattern changes and Erratum 1 counterexample**:
  `Papers.arxiv_2409_12343.erratum_finite_pattern_change_counterexample`,
  `Papers.arxiv_2409_12343.iwht_tendsto_of_finite_pattern_changes_of_bdd`,
  `Papers.arxiv_2409_12343.iwht_diagQuad_step_le_of_isMinOn_support`,
  `Papers.arxiv_2409_12343.iwht_tendsto_of_finite_pattern_changes`,
  `Papers.arxiv_2409_12343.iwhtStep_norm_sq_gradient_le_of_pattern_change`,
  `Papers.arxiv_2409_12343.iwht_norm_sq_gradient_le_of_pattern_change`,
  `Papers.arxiv_2409_12343.iwht_grad_tendsto_zero_of_pattern_change_subseq`,
  `Papers.arxiv_2409_12343.iwht_grad_tendsto_zero_of_infinite_pattern_changes`,
  `Papers.arxiv_2409_12343.ciwht_obj_tendsto_of_finite_pattern_changes_of_bdd`,
  `Papers.arxiv_2409_12343.ciwht_grad_tendsto_zero_of_infinite_pattern_changes`,
  `Papers.arxiv_2409_12343.ciwht_exists_global_min_of_infinite_pattern_changes_of_bdd`.
- **Sublinear and linear convergence rates and Appendix B inequalities**:
  `Papers.arxiv_2409_12343.iwht_sublinear_rate`,
  `Papers.arxiv_2409_12343.iwht_sublinear_rate_of_bdd`,
  `Papers.arxiv_2409_12343.IsDiagRestrictedStronglyConvex`,
  `Papers.arxiv_2409_12343.isRestrictedStronglyConvex_of_isDiagRestrictedStronglyConvex`,
  `Papers.arxiv_2409_12343.IsDiagRestrictedStronglyConvex.le_one`,
  `Papers.arxiv_2409_12343.appendixB_ineq1`,
  `Papers.arxiv_2409_12343.appendixB_ineq2`,
  `Papers.arxiv_2409_12343.appendixB_ineq3`,
  `Papers.arxiv_2409_12343.iwht_linear_convergence`,
  `Papers.arxiv_2409_12343.isDiagRestrictedStronglyConvex_of_isRestrictedStronglyConvex`,
  `Papers.arxiv_2409_12343.iwht_linear_convergence_of_rsc`.

## Source correspondence

- Section 4.2, Theorem 4.9 and CIWHT prose (`main.tex:712`):
  `erratum_finite_pattern_change_counterexample`,
  `iwht_tendsto_of_finite_pattern_changes_of_bdd`,
  `iwht_tendsto_of_finite_pattern_changes`,
  `iwhtStep_norm_sq_gradient_le_of_pattern_change`,
  `iwht_norm_sq_gradient_le_of_pattern_change`,
  `iwht_grad_tendsto_zero_of_pattern_change_subseq`,
  `iwht_grad_tendsto_zero_of_infinite_pattern_changes`,
  `ciwht_obj_tendsto_of_finite_pattern_changes_of_bdd`,
  `ciwht_grad_tendsto_zero_of_infinite_pattern_changes`,
  `ciwht_exists_global_min_of_infinite_pattern_changes_of_bdd`.
- Section 4.2, Corollary 4.10:
  `iwht_sublinear_rate`, `iwht_sublinear_rate_of_bdd`, `iwht_linear_convergence`, and
  `iwht_linear_convergence_of_rsc`.
- Appendix B:
  - `\label{eq:restricted_D_strong_convexity}`: `IsDiagRestrictedStronglyConvex`.
  - `\label{eq:linear_convergence_inequality1}`: `appendixB_ineq1`.
  - `\label{eq:linear_convergence_inequality2}`: `appendixB_ineq2`.
  - `\label{eq:linear_convergence_inequality3}`: `appendixB_ineq3`.

## Formalization Notes

- In `main.tex`, Theorem 4.9
  states that if $f$ is $H$-smooth with $D \succ H$ and the number of sparsity pattern changes in
  $(x_k)$ is finite, then $(x_k)$ converges to an optimal point in the final sparsity pattern.
  Even for convex $f$ bounded below on $\mathbb{R}^1$ with $s = 1$, $(x_k)$ can have zero sparsity
  pattern changes and fail to converge (witnessed by
  `erratum_finite_pattern_change_counterexample` for $f(x) = \sqrt{1 + x^2} - x$). Adding either
  boundedness of $(x_k)$ (`iwht_tendsto_of_finite_pattern_changes_of_bdd`) or attainment of a
  minimum on the final active-support subspace (`iwht_tendsto_of_finite_pattern_changes`) restores
  convergence to an optimal point on that subspace.
- In Appendix B, the first display omits the
  squaring on $\|x_{n_k} - x_{n_k+1}\|_{D-H}$ and $\|\nabla_S f(x_{n_k})\|_{D_S^{-1}}$ and the
  final line omits the $\|\nabla_{S_3} f(x_k)\|_{D_3^{-1}}^2$ term after bounding
  $\|(x_k)_{S_2} - D_{S_2}^{-1}\nabla_{S_2} f(x_k)\|_{D_2}^2 \le
  \|\nabla_{S_3} f(x_k)\|_{D_3^{-1}}^2$; in `(\ref{eq:linear_convergence_inequality2})`, the
  fourth line prints $\frac{1}{2}$ instead of $\frac{\sigma}{2}$ on the residual square; and
  linear convergence (`iwht_linear_convergence`) requires $s \ge 1$ on a nonempty coordinate set so
  that $\sigma \le 1$ (`IsDiagRestrictedStronglyConvex.le_one`).
-/

@[expose] public section

open Filter Set Topology PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2409_12343

/-! ### Private Helpers -/
private noncomputable def coordCLM'' {ι : Type*} [Fintype ι] (i : ι) :
    EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun z : EuclideanSpace ℝ ι ↦ z i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun z ↦ by
      have h := PiLp.norm_apply_le z i
      rw [Real.norm_eq_abs] at h
      exact h.trans_eq (one_mul _).symm)

@[simp]
private lemma coordCLM''_apply {ι : Type*} [Fintype ι] (i : ι) (z : EuclideanSpace ℝ ι) :
    coordCLM'' i z = z i :=
  rfl

private lemma antitone_le_of_tendsto {α : Type*} [TopologicalSpace α]
    {f : α → ℝ} (hf : Continuous f) {x : ℕ → α} (hanti : Antitone (f ∘ x))
    {xbar : α} (hx : Tendsto x atTop (𝓝 xbar)) (k : ℕ) :
    f xbar ≤ f (x k) := by
  refine le_of_tendsto ((hf.tendsto xbar).comp hx) ?_
  rw [eventually_atTop]
  exact ⟨k, fun m hm ↦ hanti hm⟩

private lemma exists_nat_activeSupport_subset_of_tendsto {ι : Type*} [Fintype ι]
    {x : ℕ → EuclideanSpace ℝ ι} {xbar : EuclideanSpace ℝ ι}
    (hx : Tendsto x atTop (𝓝 xbar)) :
    ∃ K : ℕ, ∀ m : ℕ, K ≤ m → activeSupport xbar ⊆ activeSupport (x m) := by
  by_cases hxbar0 : xbar = 0
  · subst hxbar0
    refine ⟨0, fun m _ ↦ ?_⟩
    rw [activeSupport_zero]
    exact Finset.empty_subset _
  · have hne := activeSupport_nonempty_of_ne_zero hxbar0
    let r₀ : ℝ := (activeSupport xbar).inf' hne (fun i ↦ |xbar i|)
    have hr₀ : 0 < r₀ :=
      (Finset.lt_inf'_iff hne).mpr fun i hi ↦ abs_pos.mpr (mem_activeSupport_iff.mp hi)
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hx r₀ hr₀
    refine ⟨K, fun m hm ↦ activeSupport_subset_of_norm_sub_lt hne ?_⟩
    simpa only [dist_eq_norm] using hK m hm

private lemma exists_mapClusterPt_of_bddAbove_norm' {ι : Type*} [Fintype ι]
    {x : ℕ → EuclideanSpace ℝ ι} (hbdd : BddAbove (Set.range fun k ↦ ‖x k‖)) :
    ∃ xbar : EuclideanSpace ℝ ι, MapClusterPt xbar atTop x := by
  obtain ⟨R₀, hR₀⟩ := hbdd
  let R : ℝ := max R₀ 0
  have hball :
      Filter.map x atTop ≤ Filter.principal (Metric.closedBall (0 : EuclideanSpace ℝ ι) R) :=
    Filter.le_principal_iff.mpr <| Filter.eventually_map.mpr <| Eventually.of_forall fun k ↦ by
      rw [dist_zero_right]
      exact (hR₀ ⟨k, rfl⟩).trans (le_max_left R₀ 0)
  obtain ⟨xbar, _, hxbar⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ ι) R).exists_clusterPt hball
  exact ⟨xbar, hxbar⟩

private lemma iwhtStep_active_grad_subproblem_bound {ι : Type*} [Fintype ι]
    {d : ι → ℝ} {s : ℕ} {f : EuclideanSpace ℝ ι → ℝ} {x xNext : EuclideanSpace ℝ ι}
    (hd : ∀ i : ι, 0 < d i) (hx : x ∈ sparseSet ι s) (hstep : IsIwhtStep f d s x xNext) :
    ⟪gradient f x, xNext - x⟫_ℝ + (1 / 2) * diagQuad d (xNext - x) ≤
      -(1 / 2) * ∑ i ∈ activeSupport x, (gradient f x i) ^ 2 / d i := by
  classical
  set g : EuclideanSpace ℝ ι := gradient f x
  let u : EuclideanSpace ℝ ι :=
    WithLp.toLp 2 (fun i ↦ if i ∈ activeSupport x then x i - g i / d i else 0)
  have hu_mem : u ∈ sparseSet ι s := by
    rw [mem_sparseSet_iff, ← card_activeSupport_eq_l0Norm]
    have hsub : activeSupport u ⊆ activeSupport x := fun i hi ↦ by
      rw [mem_activeSupport_iff] at hi
      by_contra hnot
      exact hi (by simp [u, hnot])
    exact (Finset.card_le_card hsub).trans
      (by rw [card_activeSupport_eq_l0Norm]; exact mem_sparseSet_iff.mp hx)
  have hmin := ((isIwhtStep_iff_isMinOn hd).mp hstep).2 hu_mem
  dsimp only [Set.mem_ofPred_eq] at hmin
  have hu_val : ⟪g, u - x⟫_ℝ + (1 / 2) * diagQuad d (u - x) =
      -(1 / 2) * ∑ i ∈ activeSupport x, (g i) ^ 2 / d i := by
    rw [PiLp.inner_apply, diagQuad_def, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    rw [← activeSupport_union_zeroSupport x,
      Finset.sum_union (disjoint_activeSupport_zeroSupport x)]
    have hzero_part : ∑ i ∈ zeroSupport x,
        (⟪g i, (u - x) i⟫_ℝ + (1 / 2) * (d i * (u - x) i ^ 2)) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hnot : i ∉ activeSupport x :=
          (Finset.disjoint_right.mp (disjoint_activeSupport_zeroSupport x)) hi
        have hxi : x i = 0 := mem_zeroSupport_iff.mp hi
        have hui : u i = 0 := by simp [u, hnot]
        simp [hui, hxi]
    rw [hzero_part, add_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hui : u i - x i = -g i / d i := by
      simp only [u, hi, ↓reduceIte]
      ring
    have hdi : d i ≠ 0 := (hd i).ne'
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
    rw [hui]
    field_simp
    ring
  exact hmin.trans_eq hu_val

private lemma sum_activeSupport_eq_inter_add_sdiff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x xNext : EuclideanSpace ℝ ι) (φ : ι → ℝ) :
    ∑ i ∈ activeSupport x, φ i =
      ∑ i ∈ activeSupport x ∩ activeSupport xNext, φ i +
        ∑ i ∈ activeSupport x \ activeSupport xNext, φ i := by
  have hunion :
      (activeSupport x ∩ activeSupport xNext) ∪ (activeSupport x \ activeSupport xNext) =
        activeSupport x := by
    ext i
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hdisj :
      Disjoint (activeSupport x ∩ activeSupport xNext) (activeSupport x \ activeSupport xNext) :=
    Finset.disjoint_left.mpr fun i hi1 hi2 ↦
      (Finset.mem_sdiff.mp hi2).2 (Finset.mem_inter.mp hi1).2
  calc ∑ i ∈ activeSupport x, φ i
      = ∑ i ∈ (activeSupport x ∩ activeSupport xNext) ∪ (activeSupport x \ activeSupport xNext),
          φ i := by rw [hunion]
    _ = ∑ i ∈ activeSupport x ∩ activeSupport xNext, φ i +
          ∑ i ∈ activeSupport x \ activeSupport xNext, φ i := Finset.sum_union hdisj

/-! ### 1. Sparsity Pattern Changes and Erratum 1 Counterexample -/

section SparsityPatternChanges

private noncomputable def sqrtShiftFun (t : ℝ) : ℝ :=
  Real.sqrt (1 + t ^ 2) - t

private lemma one_add_sq_pos (t : ℝ) : 0 < 1 + t ^ 2 := by positivity

private lemma one_le_sqrt_one_add_sq (t : ℝ) : 1 ≤ Real.sqrt (1 + t ^ 2) := by
  simpa using Real.sqrt_le_sqrt (by linarith [sq_nonneg t] : (1 : ℝ) ≤ 1 + t ^ 2)

private lemma abs_lt_sqrt_one_add_sq (t : ℝ) : |t| < Real.sqrt (1 + t ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg t) (by linarith)

private lemma lt_sqrt_one_add_sq (t : ℝ) : t < Real.sqrt (1 + t ^ 2) :=
  (le_abs_self t).trans_lt (abs_lt_sqrt_one_add_sq t)

private lemma hasDerivAt_sqrtShiftFun (t : ℝ) :
    HasDerivAt sqrtShiftFun (t / Real.sqrt (1 + t ^ 2) - 1) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ 1 + u ^ 2) (2 * t) t := by
    simpa using ((hasDerivAt_pow 2 t).const_add (1 : ℝ))
  have h2 : HasDerivAt (fun u : ℝ ↦ Real.sqrt (1 + u ^ 2))
      ((2 * t) / (2 * Real.sqrt (1 + t ^ 2))) t :=
    h1.sqrt (one_add_sq_pos t).ne'
  have hdiv : (2 * t) / (2 * Real.sqrt (1 + t ^ 2)) = t / Real.sqrt (1 + t ^ 2) := by
    have hr : Real.sqrt (1 + t ^ 2) ≠ 0 :=
      (by linarith [one_le_sqrt_one_add_sq t] : 0 < Real.sqrt (1 + t ^ 2)).ne'
    field_simp
  rw [hdiv] at h2
  exact h2.sub (hasDerivAt_id t)

private lemma contDiff_sqrtShiftFun : ContDiff ℝ 1 sqrtShiftFun := by
  have h1 : ContDiff ℝ 1 (fun u : ℝ ↦ 1 + u ^ 2) :=
    contDiff_const.add (contDiff_id.pow 2)
  exact (h1.sqrt fun u ↦ (one_add_sq_pos u).ne').sub contDiff_id

private lemma sqrtShiftFun_tangent_bounds (a b : ℝ) :
    0 ≤ sqrtShiftFun b - sqrtShiftFun a - (a / Real.sqrt (1 + a ^ 2) - 1) * (b - a) ∧
      sqrtShiftFun b - sqrtShiftFun a - (a / Real.sqrt (1 + a ^ 2) - 1) * (b - a) ≤
        (1 / 2 : ℝ) * (b - a) ^ 2 := by
  set ra : ℝ := Real.sqrt (1 + a ^ 2)
  set rb : ℝ := Real.sqrt (1 + b ^ 2)
  have hra1 : 1 ≤ ra := one_le_sqrt_one_add_sq a
  have hrb1 : 1 ≤ rb := one_le_sqrt_one_add_sq b
  have hra_pos : 0 < ra := by linarith
  have hrb_pos : 0 < rb := by linarith
  have hra_sq : ra ^ 2 = 1 + a ^ 2 := Real.sq_sqrt (one_add_sq_pos a).le
  have hrb_sq : rb ^ 2 = 1 + b ^ 2 := Real.sq_sqrt (one_add_sq_pos b).le
  have hdiff_eq :
      sqrtShiftFun b - sqrtShiftFun a - (a / ra - 1) * (b - a) =
        (ra * rb - (1 + a * b)) / ra := by
    dsimp [sqrtShiftFun]
    rw [eq_div_iff hra_pos.ne']
    calc (rb - b - (ra - a) - (a / ra - 1) * (b - a)) * ra
        = (rb - ra) * ra - (a / ra) * ra * (b - a) := by ring
      _ = rb * ra - ra ^ 2 - a * (b - a) := by rw [div_mul_cancel₀ _ hra_pos.ne']; ring
      _ = ra * rb - (1 + a * b) := by rw [hra_sq]; ring
  have hnum_nonneg : 0 ≤ ra * rb - (1 + a * b) := by
    have hsq_le : (1 + a * b) ^ 2 ≤ (ra * rb) ^ 2 := by
      rw [mul_pow, hra_sq, hrb_sq]
      linarith [sq_nonneg (a - b)]
    linarith [(abs_le_of_sq_le_sq' hsq_le (mul_nonneg hra_pos.le hrb_pos.le)).2]
  have hsum_ge : 1 ≤ ra * rb + a * b := by
    have hsq_le : (1 - a * b) ^ 2 ≤ (ra * rb) ^ 2 := by
      rw [mul_pow, hra_sq, hrb_sq]
      linarith [sq_nonneg (a + b)]
    linarith [(abs_le_of_sq_le_sq' hsq_le (mul_nonneg hra_pos.le hrb_pos.le)).2]
  have hden_ge : 2 ≤ ra * (ra * rb + 1 + a * b) := by
    have hid : ra * (ra * rb + 1 + a * b) = ra * (ra * rb + a * b) + ra := by ring
    have hmul : ra * 1 ≤ ra * (ra * rb + a * b) := mul_le_mul_of_nonneg_left hsum_ge hra_pos.le
    linarith
  have hden_pos : 0 < ra * (ra * rb + 1 + a * b) := by linarith
  have hrat : (ra * rb - (1 + a * b)) / ra =
      (b - a) ^ 2 / (ra * (ra * rb + 1 + a * b)) := by
    have hpos_fac : 0 < ra * rb + 1 + a * b := by linarith
    field_simp [hra_pos.ne', hpos_fac.ne']
    calc (ra * rb - (1 + a * b)) * (ra * rb + 1 + a * b)
        = ra ^ 2 * rb ^ 2 - (1 + a * b) ^ 2 := by ring
      _ = (1 + a ^ 2) * (1 + b ^ 2) - (1 + a * b) ^ 2 := by rw [hra_sq, hrb_sq]
      _ = (b - a) ^ 2 := by ring
  rw [hdiff_eq]
  refine ⟨div_nonneg hnum_nonneg hra_pos.le, ?_⟩
  rw [hrat]
  have hdiv : (b - a) ^ 2 / (ra * (ra * rb + 1 + a * b)) ≤ (b - a) ^ 2 / 2 :=
    div_le_div_of_nonneg_left (sq_nonneg (b - a)) (by norm_num) hden_ge
  linarith

/-- **Counterexample to unguarded finite-pattern-change convergence**: without boundedness of the
iterates (or existence of a minimizer on the final active-support subspace), an IWHT sequence with
finitely many sparsity pattern changes need not converge. On `Fin 1` with `s = 1`,
`f(x) = √(1 + x₀²) - x₀` is convex, bounded below by `0`, and `h`-diagonally smooth with `h = 1`
and `d = 2`, and the IWHT sequence starting from `x₀ = 1` has zero sparsity pattern changes
(`I₁(x_k) = {0}` for all `k`), yet `(x_k)` diverges to `+∞` and has no limit. -/
theorem erratum_finite_pattern_change_counterexample :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ) (h d : Fin 1 → ℝ)
      (x : ℕ → EuclideanSpace ℝ (Fin 1)),
      ConvexOn ℝ Set.univ f ∧
      IsDiagSmooth h f ∧
      (∀ i, 0 < h i) ∧
      (∀ i, 0 < d i) ∧
      (∀ i, h i < d i) ∧
      (∀ y, 0 < f y) ∧
      IsIwhtSeq f d 1 x ∧
      (∀ k : ℕ, activeSupport (x k) = {0}) ∧
      ¬ ∃ xbar : EuclideanSpace ℝ (Fin 1), Tendsto x atTop (𝓝 xbar) := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ sqrtShiftFun (z 0)
  let h : Fin 1 → ℝ := fun _ ↦ 1
  let d : Fin 1 → ℝ := fun _ ↦ 2
  let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let x : ℕ → EuclideanSpace ℝ (Fin 1) := iwhtSeq f d 1 x₀
  have hh : ∀ i : Fin 1, 0 < h i := fun _ ↦ by norm_num [h]
  have hd : ∀ i : Fin 1, 0 < d i := fun _ ↦ by norm_num [d]
  have hhd : ∀ i : Fin 1, h i < d i := fun _ ↦ by norm_num [h, d]
  have hf_grad_at : ∀ z : EuclideanSpace ℝ (Fin 1),
      HasGradientAt f
        (WithLp.toLp 2 ![z 0 / Real.sqrt (1 + (z 0) ^ 2) - 1]) z := fun z ↦ by
    rw [hasGradientAt_iff_hasFDerivAt_innerSL]
    have hcomp : HasFDerivAt (sqrtShiftFun ∘ coordCLM'' 0)
        ((ContinuousLinearMap.toSpanSingleton ℝ
          (z 0 / Real.sqrt (1 + (z 0) ^ 2) - 1)).comp (coordCLM'' 0)) z :=
      (hasDerivAt_sqrtShiftFun (z 0)).hasFDerivAt.comp z (coordCLM'' 0).hasFDerivAt
    refine hcomp.congr_fderiv ?_
    ext v
    simp [PiLp.inner_apply]
  have hf_grad : ∀ z : EuclideanSpace ℝ (Fin 1),
      gradient f z = WithLp.toLp 2 ![z 0 / Real.sqrt (1 + (z 0) ^ 2) - 1] :=
    fun z ↦ (hf_grad_at z).gradient
  have hf_c1 : ContDiff ℝ 1 f :=
    contDiff_sqrtShiftFun.comp ((coordCLM'' (ι := Fin 1) 0).contDiff)
  have hf_conv : ConvexOn ℝ Set.univ f := by
    rw [convexOn_iff_tangent_le_of_hasGradientAt convex_univ fun z _ ↦ hf_grad_at z]
    intro u _ v _
    have h0 := (sqrtShiftFun_tangent_bounds (u 0) (v 0)).1
    have hinner : ⟪WithLp.toLp 2 ![u 0 / Real.sqrt (1 + (u 0) ^ 2) - 1], v - u⟫_ℝ =
        (u 0 / Real.sqrt (1 + (u 0) ^ 2) - 1) * (v 0 - u 0) := by
      simp [PiLp.inner_apply]
      ring
    change sqrtShiftFun (u 0) +
        ⟪WithLp.toLp 2 ![u 0 / Real.sqrt (1 + (u 0) ^ 2) - 1], v - u⟫_ℝ ≤ sqrtShiftFun (v 0)
    rw [hinner]
    linarith
  have hf_smooth : IsDiagSmooth h f := by
    refine ⟨hf_c1, fun u v ↦ ?_⟩
    have h0 := (sqrtShiftFun_tangent_bounds (u 0) (v 0)).2
    have hinner : ⟪gradient f u, v - u⟫_ℝ =
        (u 0 / Real.sqrt (1 + (u 0) ^ 2) - 1) * (v 0 - u 0) := by
      rw [hf_grad u]
      simp [PiLp.inner_apply]
      ring
    have hquad : diagQuad h (v - u) = (v 0 - u 0) ^ 2 := by
      simp [diagQuad_def, h]
    change sqrtShiftFun (v 0) ≤
      sqrtShiftFun (u 0) + ⟪gradient f u, v - u⟫_ℝ + (1 / 2) * diagQuad h (v - u)
    rw [hinner, hquad]
    linarith
  have hf_pos : ∀ y : EuclideanSpace ℝ (Fin 1), 0 < f y := fun y ↦ by
    change 0 < Real.sqrt (1 + (y 0) ^ 2) - y 0
    linarith [lt_sqrt_one_add_sq (y 0)]
  have hx₀_mem : x₀ ∈ sparseSet (Fin 1) 1 :=
    (sparseSet_eq_univ_of_card_le (by simp : Fintype.card (Fin 1) ≤ 1)).symm ▸ Set.mem_univ x₀
  have hx_seq : IsIwhtSeq f d 1 x := isIwhtSeq_iwhtSeq f d 1 hx₀_mem
  have hx_step_coord : ∀ z : EuclideanSpace ℝ (Fin 1),
      iwhtStep f d 1 z 0 = z 0 + (1 - z 0 / Real.sqrt (1 + (z 0) ^ 2)) / 2 := fun z ↦ by
    have huniv : sparseSet (Fin 1) 1 = Set.univ :=
      sparseSet_eq_univ_of_card_le (by simp : Fintype.card (Fin 1) ≤ 1)
    rw [iwhtStep_def, sparseProj_eq_self (huniv.symm ▸ Set.mem_univ _),
      diagScaleInvSqrt_sub, diagScaleInvSqrt_diagScaleSqrt hd]
    simp only [PiLp.sub_apply, diagScaleInvSqrt_apply, hf_grad z, Matrix.cons_val_zero, d]
    have hsq2 : Real.sqrt (2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq_pos : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    field_simp [hsq_pos.ne']
    rw [hsq2]
    ring
  have hx_ge_one : ∀ k : ℕ, 1 ≤ x k 0 := fun k ↦ by
    induction k with
    | zero => simp [x, x₀]
    | succ k ih =>
      change 1 ≤ iwhtSeq f d 1 x₀ (k + 1) 0
      rw [iwhtSeq_succ, hx_step_coord]
      have hlt : iwhtSeq f d 1 x₀ k 0 / Real.sqrt (1 + (iwhtSeq f d 1 x₀ k 0) ^ 2) < 1 :=
        (div_lt_one (by linarith [one_le_sqrt_one_add_sq (iwhtSeq f d 1 x₀ k 0)])).mpr
          (lt_sqrt_one_add_sq (iwhtSeq f d 1 x₀ k 0))
      change 1 ≤ x k 0 at ih
      linarith
  have hx_supp : ∀ k : ℕ, activeSupport (x k) = {0} := fun k ↦ by
    ext i
    fin_cases i
    simp only [Fin.zero_eta, mem_activeSupport_iff, Finset.mem_singleton, iff_true]
    linarith [hx_ge_one k]
  refine ⟨f, h, d, x, hf_conv, hf_smooth, hh, hd, hhd, hf_pos, hx_seq, hx_supp, ?_⟩
  rintro ⟨xbar, hxbar⟩
  let g : ℝ → ℝ := fun t ↦ t + (1 - t / Real.sqrt (1 + t ^ 2)) / 2
  have hg_cont : Continuous g := by
    have h1 : Continuous fun t : ℝ ↦ Real.sqrt (1 + t ^ 2) :=
      Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))
    have hne : ∀ t : ℝ, Real.sqrt (1 + t ^ 2) ≠ 0 :=
      fun t ↦ (by linarith [one_le_sqrt_one_add_sq t] : 0 < Real.sqrt (1 + t ^ 2)).ne'
    exact continuous_id.add ((continuous_const.sub (continuous_id.div h1 hne)).div_const 2)
  have hx0_lim : Tendsto (fun k ↦ x k 0) atTop (𝓝 (xbar 0)) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).continuousAt.tendsto.comp hxbar
  have hx1_lim : Tendsto (fun k ↦ x (k + 1) 0) atTop (𝓝 (xbar 0)) :=
    hx0_lim.comp (tendsto_add_atTop_nat 1)
  have hg_lim : Tendsto (fun k ↦ x (k + 1) 0) atTop (𝓝 (g (xbar 0))) := by
    have heq : (fun k ↦ x (k + 1) 0) = fun k ↦ g (x k 0) :=
      funext fun k ↦ by
        change iwhtSeq f d 1 x₀ (k + 1) 0 = g (iwhtSeq f d 1 x₀ k 0)
        rw [iwhtSeq_succ, hx_step_coord]
    rw [heq]
    exact hg_cont.continuousAt.tendsto.comp hx0_lim
  have hfix : g (xbar 0) = xbar 0 := tendsto_nhds_unique hg_lim hx1_lim
  have hrat_eq : xbar 0 = Real.sqrt (1 + (xbar 0) ^ 2) := by
    have hpos : 0 < Real.sqrt (1 + (xbar 0) ^ 2) := by
      linarith [one_le_sqrt_one_add_sq (xbar 0)]
    dsimp [g] at hfix
    have h1 : xbar 0 / Real.sqrt (1 + (xbar 0) ^ 2) = 1 := by linarith
    exact (div_eq_one_iff_eq hpos.ne').mp h1
  exact (lt_sqrt_one_add_sq (xbar 0)).ne hrat_eq

private lemma isMinOn_activeSupport_subspace_of_isDStationary {ι : Type*} [Fintype ι]
    {d : ι → ℝ} {s : ℕ} {f : EuclideanSpace ℝ ι → ℝ} {xbar : EuclideanSpace ℝ ι} {S : Finset ι}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : DifferentiableAt ℝ f xbar)
    (hd : ∀ i : ι, 0 < d i) (hxbar_stat : IsDStationary f d s xbar)
    (hxbar_supp : activeSupport xbar ⊆ S) (hS_card : S.card ≤ s) :
    IsMinOn f {y : EuclideanSpace ℝ ι | activeSupport y ⊆ S} xbar := by
  have hgrad_supp : ∀ i ∈ S, gradient f xbar i = 0 := fun i hi ↦ by
    by_cases heq : activeSupport xbar = S
    · have hs_pos : 0 < s := by
        have hpos_card : 0 < (activeSupport xbar).card := Finset.card_pos.mpr ⟨i, heq ▸ hi⟩
        rw [card_activeSupport_eq_l0Norm] at hpos_card
        exact lt_of_lt_of_le hpos_card hxbar_stat.l0Norm_le
      exact ((isDStationary_iff_gradient hs_pos hd hxbar_stat.mem_sparseSet).mp hxbar_stat).1
        i (heq ▸ hi)
    · have hl0_lt : EuclideanSpace.l0Norm xbar < s := by
        rw [← card_activeSupport_eq_l0Norm]
        exact lt_of_lt_of_le (Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hxbar_supp, heq⟩))
          hS_card
      rw [hxbar_stat.gradient_eq_zero_of_lt (Nat.zero_lt_of_lt hl0_lt) hd hl0_lt]; simp
  intro y hy; dsimp only [Set.mem_ofPred_eq] at hy ⊢
  have htan := hf_conv.add_inner_le_of_hasFDerivAt
    (hasGradientAt_iff_hasFDerivAt_innerSL.mp hf_diff.hasGradientAt) y
  have hinner0 : ⟪gradient f xbar, y - xbar⟫_ℝ = 0 := by
    rw [PiLp.inner_apply]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
    by_cases hi : i ∈ S
    · simp [hgrad_supp i hi]
    · simp [mem_zeroSupport_iff.mp (notMem_activeSupport_iff.mp fun h ↦ hi (hy h)),
        mem_zeroSupport_iff.mp (notMem_activeSupport_iff.mp fun h ↦ hi (hxbar_supp h))]
  linarith

/-- **Convergence of bounded IWHT sequences with finitely many sparsity pattern changes**: if `f` is
convex and `h`-diagonally smooth with `0 < d`, `h < d`, `(x_k)` is an IWHT sequence whose active
support stabilizes from some index `K` onward, and `(x_k)` is norm-bounded, then `(x_k)` converges
to a `D`-stationary point `xbar` that minimizes `f` over the final active-support subspace
`{y | activeSupport y ⊆ activeSupport (x K)}`. -/
theorem iwht_tendsto_of_finite_pattern_changes_of_bdd {ι : Type*} [Fintype ι]
    {h d : ι → ℝ} {s : ℕ} {f : EuclideanSpace ℝ ι → ℝ} {x : ℕ → EuclideanSpace ℝ ι}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf : IsDiagSmooth h f)
    (hd : ∀ i : ι, 0 < d i) (hhd : ∀ i : ι, h i < d i)
    (hx : IsIwhtSeq f d s x) {K : ℕ}
    (hfin : ∀ k : ℕ, K ≤ k → activeSupport (x k) = activeSupport (x K))
    (hbdd : ∃ B : ℝ, ∀ k : ℕ, ‖x k‖ ≤ B) :
    ∃ xbar : EuclideanSpace ℝ ι,
      IsDStationary f d s xbar ∧
        IsMinOn f {y : EuclideanSpace ℝ ι | activeSupport y ⊆ activeSupport (x K)} xbar ∧
        Tendsto x atTop (𝓝 xbar) := by
  obtain ⟨B, hB⟩ := hbdd
  obtain ⟨xbar, hxbar_clust⟩ :=
    exists_mapClusterPt_of_bddAbove_norm' ⟨B, by rintro _ ⟨k, rfl⟩; exact hB k⟩
  have hxbar_stat := isDStationary_of_iwht_limit_point hf hd hhd hx hxbar_clust
  have hx_lim := iwht_tendsto_of_limit_point hf_conv hf hd hhd hx hxbar_clust
  have hxbar_supp : activeSupport xbar ⊆ activeSupport (x K) := fun i hi ↦ by
    by_contra hi_not
    have hxk_zero : ∀ k : ℕ, K ≤ k → x k i = 0 := fun k hk ↦
      mem_zeroSupport_iff.mp (notMem_activeSupport_iff.mp (hfin k hk ▸ hi_not))
    have hxi_lim : Tendsto (fun k ↦ x k i) atTop (𝓝 (xbar i)) :=
      (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).continuousAt.tendsto.comp hx_lim
    exact (mem_activeSupport_iff.mp hi) (tendsto_nhds_unique hxi_lim
      (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨K, fun k hk ↦ (hxk_zero k hk).symm⟩)))
  have hxK_le : (activeSupport (x K)).card ≤ s := by
    rw [card_activeSupport_eq_l0Norm]; exact mem_sparseSet_iff.mp (hx.mem_sparseSet hd K)
  exact ⟨xbar, hxbar_stat, isMinOn_activeSupport_subspace_of_isDStationary hf_conv
    (hf.differentiable xbar) hd hxbar_stat hxbar_supp hxK_le, hx_lim⟩

/-- Monotonicity of `diagQuad d (x k - xStar)` along IWHT iterates once the active support
stabilizes and `xStar` minimizes `f` on that support subspace. -/
theorem iwht_diagQuad_step_le_of_isMinOn_support {ι : Type*} [Fintype ι]
    {h d : ι → ℝ} {s : ℕ} {f : EuclideanSpace ℝ ι → ℝ} {x : ℕ → EuclideanSpace ℝ ι}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf : IsDiagSmooth h f)
    (hd : ∀ i : ι, 0 < d i) (hhd : ∀ i : ι, h i < d i)
    (hx : IsIwhtSeq f d s x) {K : ℕ}
    (hfin : ∀ k : ℕ, K ≤ k → activeSupport (x k) = activeSupport (x K))
    {xStar : EuclideanSpace ℝ ι}
    (hxStar_supp : activeSupport xStar ⊆ activeSupport (x K))
    (hxStar_min : IsMinOn f {y : EuclideanSpace ℝ ι | activeSupport y ⊆ activeSupport (x K)} xStar)
    {k : ℕ} (hk : K ≤ k) :
    diagQuad d (x (k + 1) - xStar) ≤ diagQuad d (x k - xStar) := by
  have hfd := hf.mono fun i ↦ (hhd i).le
  have hsupp_k1 : activeSupport xStar ⊆ activeSupport (x (k + 1)) := by
    rw [hfin (k + 1) (hk.trans (Nat.le_succ k))]
    exact hxStar_supp
  have hcon := iwht_subseq_obj_and_diagQuad_contraction hf_conv hfd hd hx k hsupp_k1
  have hmem_k1 : x (k + 1) ∈ {y : EuclideanSpace ℝ ι | activeSupport y ⊆ activeSupport (x K)} :=
    (hfin (k + 1) (hk.trans (Nat.le_succ k))).subset
  have hf_le : f xStar ≤ f (x (k + 1)) := hxStar_min hmem_k1
  linarith

/-- **Convergence of IWHT sequences with finitely many sparsity pattern changes under final-support
attainment**: if `f` is convex and `h`-diagonally smooth with `0 < d`, `h < d`, `(x_k)` is an IWHT
sequence whose active support stabilizes from index `K` onward, and `f` attains a minimum on
`{y | activeSupport y ⊆ activeSupport (x K)}`, then `(x_k)` is automatically bounded and converges
to a `D`-stationary minimizer on that subspace. -/
theorem iwht_tendsto_of_finite_pattern_changes {ι : Type*} [Fintype ι]
    {h d : ι → ℝ} {s : ℕ} {f : EuclideanSpace ℝ ι → ℝ} {x : ℕ → EuclideanSpace ℝ ι}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf : IsDiagSmooth h f)
    (hd : ∀ i : ι, 0 < d i) (hhd : ∀ i : ι, h i < d i)
    (hx : IsIwhtSeq f d s x) {K : ℕ}
    (hfin : ∀ k : ℕ, K ≤ k → activeSupport (x k) = activeSupport (x K))
    (hmin : ∃ xStar : EuclideanSpace ℝ ι,
      activeSupport xStar ⊆ activeSupport (x K) ∧
        IsMinOn f {y : EuclideanSpace ℝ ι | activeSupport y ⊆ activeSupport (x K)} xStar) :
    ∃ xbar : EuclideanSpace ℝ ι,
      IsDStationary f d s xbar ∧
        IsMinOn f {y : EuclideanSpace ℝ ι | activeSupport y ⊆ activeSupport (x K)} xbar ∧
        Tendsto x atTop (𝓝 xbar) := by
  obtain ⟨xStar, hxStar_supp, hxStar_min⟩ := hmin
  have hquad_le : ∀ m : ℕ, diagQuad d (x (K + m) - xStar) ≤ diagQuad d (x K - xStar) := fun m ↦ by
    induction m with
    | zero => simp
    | @succ m ih =>
      have hstep := iwht_diagQuad_step_le_of_isMinOn_support hf_conv hf hd hhd hx hfin
        hxStar_supp hxStar_min (Nat.le_add_right K m)
      simpa [Nat.add_assoc] using hstep.trans ih
  have htail_bdd : ∃ B₁ : ℝ, ∀ k : ℕ, K ≤ k → ‖x k‖ ≤ B₁ := by
    by_cases hne : Nonempty ι
    · let dMin : ℝ := Finset.univ.inf' Finset.univ_nonempty d
      refine ⟨‖xStar‖ + Real.sqrt (dMin⁻¹ * diagQuad d (x K - xStar)), fun k hk ↦ ?_⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      have hsq : ‖x (K + m) - xStar‖ ^ 2 ≤ dMin⁻¹ * diagQuad d (x K - xStar) := by
        have h1 := norm_sq_le_diagQuad_of_pos hd (x (K + m) - xStar)
        have hdMin_pos : 0 < dMin :=
          (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hd i
        exact h1.trans (mul_le_mul_of_nonneg_left (hquad_le m) (inv_nonneg.mpr hdMin_pos.le))
      have hnorm_sub : ‖x (K + m) - xStar‖ ≤ Real.sqrt (dMin⁻¹ * diagQuad d (x K - xStar)) :=
        Real.le_sqrt_of_sq_le hsq
      have htri : ‖x (K + m)‖ ≤ ‖x (K + m) - xStar‖ + ‖xStar‖ := by
        simpa [sub_add_cancel] using norm_add_le (x (K + m) - xStar) xStar
      linarith
    · rw [not_nonempty_iff] at hne
      refine ⟨0, fun k _ ↦ ?_⟩
      rw [Subsingleton.elim (x k) 0, norm_zero]
  obtain ⟨B₁, hB₁⟩ := htail_bdd
  let B : ℝ := max B₁ ((Finset.range (K + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ K)⟩
    (fun k ↦ ‖x k‖))
  have hbdd : ∃ B : ℝ, ∀ k : ℕ, ‖x k‖ ≤ B := ⟨B, fun k ↦ by
    by_cases hk : K ≤ k
    · exact (hB₁ k hk).trans (le_max_left _ _)
    · push Not at hk
      exact (Finset.le_sup' (fun j ↦ ‖x j‖)
        (Finset.mem_range.mpr (Nat.lt_succ_of_lt hk))).trans (le_max_right _ _)⟩
  exact iwht_tendsto_of_finite_pattern_changes_of_bdd hf_conv hf hd hhd hx hfin hbdd

/-- **Single-step gradient norm bound at a sparsity pattern change**: whenever `x ∈ C_s`,
`IsIwhtStep f d s x xNext`, and `activeSupport xNext ≠ activeSupport x` on a nonempty coordinate
set, `‖gradient f x‖ ^ 2 ≤ C * (f x - f xNext)` for an explicit positive constant `C` depending
only on `d`, `h`, and `ι`. -/
theorem iwhtStep_norm_sq_gradient_le_of_pattern_change {ι : Type*} [Fintype ι] [Nonempty ι]
    {h d : ι → ℝ} {s : ℕ} {f : EuclideanSpace ℝ ι → ℝ} {x xNext : EuclideanSpace ℝ ι}
    (hf : IsDiagSmooth h f) (hd : ∀ i : ι, 0 < d i) (hhd : ∀ i : ι, h i < d i)
    (hx : x ∈ sparseSet ι s) (hstep : IsIwhtStep f d s x xNext)
    (hchg : activeSupport xNext ≠ activeSupport x) :
    let dMax : ℝ := Finset.univ.sup' Finset.univ_nonempty d
    let δMin : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ d i - h i)
    ‖gradient f x‖ ^ 2 ≤
      (2 * dMax + (Fintype.card ι : ℝ) * (2 * dMax ^ 2 / δMin)) * (f x - f xNext) := by
  classical
  intro dMax δMin
  have hdMax_pos : 0 < dMax := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact (hd i₀).trans_le (Finset.le_sup' d (Finset.mem_univ i₀))
  have hδMin_pos : 0 < δMin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ sub_pos.mpr (hhd i)
  have hd_le : ∀ i : ι, d i ≤ dMax := fun i ↦ Finset.le_sup' d (Finset.mem_univ i)
  have hδ_le : ∀ i : ι, δMin ≤ d i - h i :=
    fun i ↦ Finset.inf'_le (fun k ↦ d k - h k) (Finset.mem_univ i)
  set g : EuclideanSpace ℝ ι := gradient f x
  have hsub_bd := iwhtStep_active_grad_subproblem_bound hd hx hstep
  have hdesc := hf.descent x xNext
  have hquad_split : diagQuad h (xNext - x) + diagQuad (fun i ↦ d i - h i) (xNext - x) =
      diagQuad d (xNext - x) := by
    rw [diagQuad_def, diagQuad_def, diagQuad_def, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hcomb :
      (1 / 2) * ∑ i ∈ activeSupport x, (g i) ^ 2 / d i +
        (1 / 2) * diagQuad (fun i ↦ d i - h i) (xNext - x) ≤ f x - f xNext := by
    linarith
  have hact_sum_le : ∑ i ∈ activeSupport x, (g i) ^ 2 ≤ 2 * dMax * (f x - f xNext) := by
    have hnn1 : 0 ≤ diagQuad (fun i ↦ d i - h i) (xNext - x) :=
      diagQuad_nonneg (fun i ↦ sub_nonneg.mpr (hhd i).le) _
    have hdiv_le : ∑ i ∈ activeSupport x, (g i) ^ 2 / d i ≤ 2 * (f x - f xNext) := by linarith
    calc ∑ i ∈ activeSupport x, (g i) ^ 2
        = ∑ i ∈ activeSupport x, d i * ((g i) ^ 2 / d i) :=
          Finset.sum_congr rfl fun i _ ↦ (mul_div_cancel₀ _ (hd i).ne').symm
      _ ≤ ∑ i ∈ activeSupport x, dMax * ((g i) ^ 2 / d i) :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (hd_le i) (div_nonneg (sq_nonneg _) (hd i).le)
      _ = dMax * ∑ i ∈ activeSupport x, (g i) ^ 2 / d i := (Finset.mul_sum _ _ _).symm
      _ ≤ dMax * (2 * (f x - f xNext)) := mul_le_mul_of_nonneg_left hdiv_le hdMax_pos.le
      _ = 2 * dMax * (f x - f xNext) := by ring
  have hstep_coord_le : ∀ i : ι, (xNext i - x i) ^ 2 ≤ (2 / δMin) * (f x - f xNext) := by
    intro i
    have hnn2 : 0 ≤ ∑ k ∈ activeSupport x, (g k) ^ 2 / d k :=
      Finset.sum_nonneg fun k _ ↦ div_nonneg (sq_nonneg _) (hd k).le
    have hq_le : diagQuad (fun k ↦ d k - h k) (xNext - x) ≤ 2 * (f x - f xNext) := by linarith
    have hterm : δMin * (xNext i - x i) ^ 2 ≤ diagQuad (fun k ↦ d k - h k) (xNext - x) := by
      have h1 : δMin * (xNext i - x i) ^ 2 ≤ (d i - h i) * (xNext i - x i) ^ 2 :=
        mul_le_mul_of_nonneg_right (hδ_le i) (sq_nonneg _)
      have h2 : (d i - h i) * (xNext i - x i) ^ 2 ≤
          diagQuad (fun k ↦ d k - h k) (xNext - x) :=
        Finset.single_le_sum
          (f := fun k ↦ (d k - h k) * (xNext k - x k) ^ 2)
          (fun k _ ↦ mul_nonneg (sub_nonneg.mpr (hhd k).le) (sq_nonneg _))
          (Finset.mem_univ i)
      exact h1.trans h2
    rw [div_mul_eq_mul_div, le_div_iff₀' hδMin_pos]
    linarith
  obtain ⟨z, hz, rfl⟩ := hstep
  set xNext : EuclideanSpace ℝ ι := diagScaleInvSqrt d z
  have hz_eq : z = diagScaleSqrt d xNext := (diagScaleSqrt_diagScaleInvSqrt hd z).symm
  rw [hz_eq] at hz
  have hxNext_mem : xNext ∈ sparseSet ι s := hz.1 |> (mem_sparseSet_diagScaleSqrt_iff hd s xNext).mp
  have hs_pos : 0 < s := by
    by_contra hs0
    have hs0' : s = 0 := Nat.eq_zero_of_not_pos hs0
    subst hs0'
    have hx0 : x = 0 := (EuclideanSpace.l0Norm_eq_zero_iff x).mp (Nat.eq_zero_of_le_zero hx)
    have hxN0 : xNext = 0 :=
      (EuclideanSpace.l0Norm_eq_zero_iff xNext).mp (Nat.eq_zero_of_le_zero hxNext_mem)
    exact hchg (by rw [hx0, hxN0])
  rw [isSparseProj_iff_support_and_le] at hz
  rcases hz with ⟨hz_mem, hz_act, hz_lt, hz_eq_s⟩
  have hact_diff : ∀ i ∈ activeSupport xNext, xNext i - x i = -g i / d i := by
    intro i hi
    have hi' : i ∈ activeSupport (diagScaleSqrt d xNext) :=
      (activeSupport_diagScaleSqrt hd xNext).symm ▸ hi
    have heq := hz_act i hi'
    simp only [diagScaleSqrt_apply, PiLp.sub_apply, diagScaleInvSqrt_apply] at heq
    have hsq_pos : 0 < Real.sqrt (d i) := Real.sqrt_pos.mpr (hd i)
    have hsq2 : Real.sqrt (d i) ^ 2 = d i := Real.sq_sqrt (hd i).le
    have hmul : Real.sqrt (d i) * (Real.sqrt (d i) * xNext i) =
        Real.sqrt (d i) * (Real.sqrt (d i) * x i - g i / Real.sqrt (d i)) := by rw [heq]
    have hdiv : d i * xNext i = d i * x i - g i := by
      calc d i * xNext i
          = Real.sqrt (d i) ^ 2 * xNext i := by rw [hsq2]
        _ = Real.sqrt (d i) * (Real.sqrt (d i) * xNext i) := by ring
        _ = Real.sqrt (d i) * (Real.sqrt (d i) * x i - g i / Real.sqrt (d i)) := hmul
        _ = Real.sqrt (d i) ^ 2 * x i - g i := by field_simp [hsq_pos.ne']
        _ = d i * x i - g i := by rw [hsq2]
    have hdi : d i ≠ 0 := (hd i).ne'
    field_simp
    linarith
  have hzero_coord_le : ∀ j ∈ zeroSupport x,
      (g j) ^ 2 ≤ (2 * dMax ^ 2 / δMin) * (f x - f xNext) := by
    intro j hj
    have hxj : x j = 0 := mem_zeroSupport_iff.mp hj
    rcases lt_or_eq_of_le (mem_sparseSet_iff.mp hxNext_mem) with hl0 | hl0
    · have hl0' : EuclideanSpace.l0Norm (diagScaleSqrt d xNext) < s := by
        rwa [l0Norm_diagScaleSqrt hd]
      have hfull := hz_lt hl0'
      have hj_eq := congrFun (congrArg WithLp.ofLp hfull) j
      simp only [diagScaleSqrt_apply, PiLp.sub_apply, diagScaleInvSqrt_apply, hxj, mul_zero,
        zero_sub] at hj_eq
      have hsq_pos : 0 < Real.sqrt (d j) := Real.sqrt_pos.mpr (hd j)
      have hsq2 : Real.sqrt (d j) ^ 2 = d j := Real.sq_sqrt (hd j).le
      have hxj_next : xNext j = -g j / d j := by
        have hmul : Real.sqrt (d j) * (Real.sqrt (d j) * xNext j) =
            Real.sqrt (d j) * (-g j / Real.sqrt (d j)) := by
          dsimp only [g]
          rw [hj_eq, neg_div]
        have hdiv : d j * xNext j = -g j := by
          calc d j * xNext j
              = Real.sqrt (d j) ^ 2 * xNext j := by rw [hsq2]
            _ = Real.sqrt (d j) * (Real.sqrt (d j) * xNext j) := by ring
            _ = Real.sqrt (d j) * (-g j / Real.sqrt (d j)) := hmul
            _ = -g j := by field_simp [hsq_pos.ne']
        have hdj : d j ≠ 0 := (hd j).ne'
        field_simp
        linarith
      have hgj_sq : (g j) ^ 2 = d j ^ 2 * (xNext j - x j) ^ 2 := by
        rw [hxj, sub_zero, hxj_next]
        have hdj : d j ≠ 0 := (hd j).ne'
        field_simp
      have hdj_sq : d j ^ 2 ≤ dMax ^ 2 :=
        sq_le_sq' (by linarith [hd j]) (hd_le j)
      calc (g j) ^ 2
          = d j ^ 2 * (xNext j - x j) ^ 2 := hgj_sq
        _ ≤ dMax ^ 2 * ((2 / δMin) * (f x - f xNext)) :=
          mul_le_mul hdj_sq (hstep_coord_le j) (sq_nonneg _) (sq_nonneg _)
        _ = (2 * dMax ^ 2 / δMin) * (f x - f xNext) := by ring
    · by_cases hj_act : j ∈ activeSupport xNext
      · have hdiff := hact_diff j hj_act
        have hgj_sq : (g j) ^ 2 = d j ^ 2 * (xNext j - x j) ^ 2 := by
          rw [hdiff]
          have hdj : d j ≠ 0 := (hd j).ne'
          field_simp
        have hdj_sq : d j ^ 2 ≤ dMax ^ 2 :=
          sq_le_sq' (by linarith [hd j]) (hd_le j)
        calc (g j) ^ 2
            = d j ^ 2 * (xNext j - x j) ^ 2 := hgj_sq
          _ ≤ dMax ^ 2 * ((2 / δMin) * (f x - f xNext)) :=
            mul_le_mul hdj_sq (hstep_coord_le j) (sq_nonneg _) (sq_nonneg _)
          _ = (2 * dMax ^ 2 / δMin) * (f x - f xNext) := by ring
      · have hex_i₀ : ∃ i₀ ∈ activeSupport xNext, i₀ ∉ activeSupport x := by
          by_contra hnot
          push Not at hnot
          have hcard_ge : (activeSupport x).card ≤ (activeSupport xNext).card := by
            rw [card_activeSupport_eq_l0Norm, card_activeSupport_eq_l0Norm, hl0]
            exact mem_sparseSet_iff.mp hx
          exact hchg (Finset.eq_of_subset_of_card_le hnot hcard_ge)
        obtain ⟨i₀, hi₀_act, hi₀_not⟩ := hex_i₀
        have hi₀_zero : x i₀ = 0 := mem_zeroSupport_iff.mp (notMem_activeSupport_iff.mp hi₀_not)
        have hl0' : EuclideanSpace.l0Norm (diagScaleSqrt d xNext) = s := by
          rwa [l0Norm_diagScaleSqrt hd]
        have hi₀_act' : i₀ ∈ activeSupport (diagScaleSqrt d xNext) :=
          (activeSupport_diagScaleSqrt hd xNext).symm ▸ hi₀_act
        have hj_zero' : j ∈ zeroSupport (diagScaleSqrt d xNext) :=
          (zeroSupport_diagScaleSqrt hd xNext).symm ▸ (notMem_activeSupport_iff.mp hj_act)
        have habs_le := hz_eq_s hl0' i₀ hi₀_act' j hj_zero'
        simp only [PiLp.sub_apply, diagScaleSqrt_apply, diagScaleInvSqrt_apply, hxj, hi₀_zero,
          mul_zero, zero_sub, abs_neg, abs_div] at habs_le
        have hsqj_pos : 0 < Real.sqrt (d j) := Real.sqrt_pos.mpr (hd j)
        have hsqi_pos : 0 < Real.sqrt (d i₀) := Real.sqrt_pos.mpr (hd i₀)
        rw [abs_of_pos hsqj_pos, abs_of_pos hsqi_pos] at habs_le
        have hsq_le : (|g j| / Real.sqrt (d j)) ^ 2 ≤ (|g i₀| / Real.sqrt (d i₀)) ^ 2 :=
          pow_le_pow_left₀ (div_nonneg (abs_nonneg _) hsqj_pos.le) habs_le 2
        rw [div_pow, div_pow, sq_abs, sq_abs, Real.sq_sqrt (hd j).le, Real.sq_sqrt (hd i₀).le]
          at hsq_le
        have hi₀_diff := hact_diff i₀ hi₀_act
        have hi₀_step : (g i₀) ^ 2 / d i₀ = d i₀ * (xNext i₀ - x i₀) ^ 2 := by
          rw [hi₀_diff]
          have hdi₀ : d i₀ ≠ 0 := (hd i₀).ne'
          field_simp
        have hgj_le_i₀ : (g j) ^ 2 ≤ d j * ((g i₀) ^ 2 / d i₀) :=
          (div_le_iff₀' (hd j)).mp hsq_le
        calc (g j) ^ 2
            ≤ d j * (d i₀ * (xNext i₀ - x i₀) ^ 2) := by rwa [hi₀_step] at hgj_le_i₀
          _ ≤ dMax * (dMax * ((2 / δMin) * (f x - f xNext))) :=
            mul_le_mul (hd_le j)
              (mul_le_mul (hd_le i₀) (hstep_coord_le i₀) (sq_nonneg _) hdMax_pos.le)
              (mul_nonneg (hd i₀).le (sq_nonneg _)) hdMax_pos.le
          _ = (2 * dMax ^ 2 / δMin) * (f x - f xNext) := by ring
  have hzero_sum_le : ∑ j ∈ zeroSupport x, (g j) ^ 2 ≤
      (Fintype.card ι : ℝ) * (2 * dMax ^ 2 / δMin) * (f x - f xNext) := by
    have hfac_nn : 0 ≤ (2 * dMax ^ 2 / δMin) * (f x - f xNext) := by
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      have h0 : 0 ≤ (xNext i₀ - x i₀) ^ 2 := sq_nonneg _
      have h1 := h0.trans (hstep_coord_le i₀)
      exact mul_nonneg (div_nonneg (by positivity) hδMin_pos.le) (by
        by_contra hlt
        push Not at hlt
        have hneg : (2 / δMin) * (f x - f xNext) < 0 :=
          mul_neg_of_pos_of_neg (div_pos (by norm_num) hδMin_pos) hlt
        linarith)
    calc ∑ j ∈ zeroSupport x, (g j) ^ 2
        ≤ ∑ _j ∈ zeroSupport x, (2 * dMax ^ 2 / δMin) * (f x - f xNext) :=
          Finset.sum_le_sum hzero_coord_le
      _ = ((zeroSupport x).card : ℝ) * ((2 * dMax ^ 2 / δMin) * (f x - f xNext)) := by
          simp [nsmul_eq_mul]
      _ ≤ (Fintype.card ι : ℝ) * ((2 * dMax ^ 2 / δMin) * (f x - f xNext)) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_filter_le Finset.univ _))
            hfac_nn
      _ = (Fintype.card ι : ℝ) * (2 * dMax ^ 2 / δMin) * (f x - f xNext) := by ring
  rw [EuclideanSpace.real_norm_sq_eq, ← activeSupport_union_zeroSupport x,
    Finset.sum_union (disjoint_activeSupport_zeroSupport x)]
  linarith

/-- **Gradient norm bound at an IWHT sparsity pattern change**: whenever `(x_k)` is an IWHT
sequence on a nonempty coordinate set and `activeSupport (x (k + 1)) ≠ activeSupport (x k)`,
`‖gradient f (x k)‖ ^ 2 ≤ C * (f (x k) - f (x (k + 1)))`. -/
theorem iwht_norm_sq_gradient_le_of_pattern_change {ι : Type*} [Fintype ι] [Nonempty ι]
    {h d : ι → ℝ} {s : ℕ} {f : EuclideanSpace ℝ ι → ℝ} {x : ℕ → EuclideanSpace ℝ ι}
    (hf : IsDiagSmooth h f) (hd : ∀ i : ι, 0 < d i) (hhd : ∀ i : ι, h i < d i)
    (hx : IsIwhtSeq f d s x) {k : ℕ}
    (hchg : activeSupport (x (k + 1)) ≠ activeSupport (x k)) :
    let dMax : ℝ := Finset.univ.sup' Finset.univ_nonempty d
    let δMin : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ d i - h i)
    ‖gradient f (x k)‖ ^ 2 ≤
      (2 * dMax + (Fintype.card ι : ℝ) * (2 * dMax ^ 2 / δMin)) * (f (x k) - f (x (k + 1))) :=
  iwhtStep_norm_sq_gradient_le_of_pattern_change hf hd hhd (hx.mem_sparseSet hd k) (hx.2 k) hchg

/-- **Subsequential gradient vanishing along pattern-change indices**: for any strictly increasing
sequence `φ : ℕ → ℕ` of pattern-change indices of a bounded-below IWHT sequence,
`gradient f (x (φ m)) → 0` as `m → ∞`. -/
theorem iwht_grad_tendsto_zero_of_pattern_change_subseq {ι : Type*} [Fintype ι] [Nonempty ι]
    {h d : ι → ℝ} {s : ℕ} {f : EuclideanSpace ℝ ι → ℝ} {x : ℕ → EuclideanSpace ℝ ι} {B : ℝ}
    (hf : IsDiagSmooth h f) (hd : ∀ i : ι, 0 < d i) (hhd : ∀ i : ι, h i < d i)
    (hx : IsIwhtSeq f d s x) (hB : ∀ y ∈ sparseSet ι s, B ≤ f y)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hchg : ∀ m : ℕ, activeSupport (x (φ m + 1)) ≠ activeSupport (x (φ m))) :
    Tendsto (fun m : ℕ ↦ gradient f (x (φ m))) atTop (𝓝 0) := by
  have hanti : Antitone (f ∘ x) := iwht_antitone hf hd hhd hx
  have hbdd : BddBelow (Set.range (f ∘ x)) :=
    ⟨B, by rintro _ ⟨k, rfl⟩; exact hB (x k) (hx.mem_sparseSet hd k)⟩
  have hf_lim : Tendsto (fun k ↦ f (x k)) atTop (𝓝 (⨅ k, f (x k))) :=
    tendsto_atTop_ciInf hanti hbdd
  have hf_lim1 : Tendsto (fun k ↦ f (x (k + 1))) atTop (𝓝 (⨅ k, f (x k))) :=
    hf_lim.comp (tendsto_add_atTop_nat 1)
  have hdiff_lim : Tendsto (fun k ↦ f (x k) - f (x (k + 1))) atTop (𝓝 0) := by
    simpa only [sub_self] using hf_lim.sub hf_lim1
  have hdiff_sub : Tendsto (fun m ↦ f (x (φ m)) - f (x (φ m + 1))) atTop (𝓝 0) :=
    hdiff_lim.comp hφ.tendsto_atTop
  let dMax : ℝ := Finset.univ.sup' Finset.univ_nonempty d
  let δMin : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ d i - h i)
  let C : ℝ := 2 * dMax + (Fintype.card ι : ℝ) * (2 * dMax ^ 2 / δMin)
  have hsq_lim : Tendsto (fun m ↦ ‖gradient f (x (φ m))‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _)
      (fun m ↦ iwht_norm_sq_gradient_le_of_pattern_change hf hd hhd hx (hchg m))
      (by simpa using hdiff_sub.const_mul C)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    Real.continuous_sqrt.continuousAt.tendsto.comp hsq_lim

/-- **Vanishing gradient along infinitely many IWHT sparsity pattern changes**: if `(x_k)` is an
IWHT sequence on a nonempty coordinate set with `f` bounded below on `C_s` and infinitely many
sparsity pattern changes, then there exists a strictly increasing subsequence `(φ m)` of
pattern-change indices along which `gradient f (x (φ m)) → 0`, and in particular
`‖gradient f (x k)‖` becomes arbitrarily small at pattern-change steps. -/
theorem iwht_grad_tendsto_zero_of_infinite_pattern_changes {ι : Type*} [Fintype ι] [Nonempty ι]
    {h d : ι → ℝ} {s : ℕ} {f : EuclideanSpace ℝ ι → ℝ} {x : ℕ → EuclideanSpace ℝ ι} {B : ℝ}
    (hf : IsDiagSmooth h f) (hd : ∀ i : ι, 0 < d i) (hhd : ∀ i : ι, h i < d i)
    (hx : IsIwhtSeq f d s x) (hB : ∀ y ∈ sparseSet ι s, B ≤ f y)
    (hinf : ∀ N : ℕ, ∃ k ≥ N, activeSupport (x (k + 1)) ≠ activeSupport (x k)) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧
        (∀ m : ℕ, activeSupport (x (φ m + 1)) ≠ activeSupport (x (φ m))) ∧
        Tendsto (fun m : ℕ ↦ gradient f (x (φ m))) atTop (𝓝 0)) ∧
      (∀ ε : ℝ, 0 < ε →
        ∃ k : ℕ, activeSupport (x (k + 1)) ≠ activeSupport (x k) ∧ ‖gradient f (x k)‖ < ε) := by
  choose next hnext_ge hnext_chg using hinf
  let φ : ℕ → ℕ := Nat.rec (next 0) (fun _ prev ↦ next (prev + 1))
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun m ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (φ m)) (hnext_ge (φ m + 1))
  have hφ_chg : ∀ m : ℕ, activeSupport (x (φ m + 1)) ≠ activeSupport (x (φ m)) := fun m ↦ by
    cases m with
    | zero => exact hnext_chg 0
    | succ m => exact hnext_chg (φ m + 1)
  have htend := iwht_grad_tendsto_zero_of_pattern_change_subseq hf hd hhd hx hB hφ_mono hφ_chg
  refine ⟨⟨φ, hφ_mono, hφ_chg, htend⟩, fun ε hε ↦ ?_⟩
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (tendsto_zero_iff_norm_tendsto_zero.mp htend) ε hε
  have hM0 := hM M le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hM0
  exact ⟨φ M, hφ_chg M, hM0⟩

private lemma ciwht_antitone {ι : Type*} [Fintype ι] {P : ℕ} (hP : 0 < P)
    {f : EuclideanSpace ℝ ι → ℝ} {hSeq dSeq : Fin P → ι → ℝ} {s : ℕ}
    {x : ℕ → EuclideanSpace ℝ ι} (hf : ∀ m : Fin P, IsDiagSmooth (hSeq m) f)
    (hd : ∀ (m : Fin P) (i : ι), 0 < dSeq m i) (hhd : ∀ (m : Fin P) (i : ι), hSeq m i < dSeq m i)
    (hx : IsCiwhtSeq hP f dSeq s x) : Antitone (f ∘ x) :=
  antitone_nat_of_succ_le fun t ↦ by
    have hdec := iwhtStep_sufficient_decrease (hf ⟨t % P, Nat.mod_lt t hP⟩) (hd _)
      (hx.mem_sparseSet hd t) (hx.2 t)
    have hnn := diagQuad_nonneg (fun i ↦ sub_nonneg.mpr (hhd ⟨t % P, Nat.mod_lt t hP⟩ i).le)
      (x (t + 1) - x t)
    change f (x (t + 1)) ≤ f (x t); linarith

private lemma tendsto_of_antitone_of_subseq_rates {u : ℕ → ℝ} (hu : Antitone u)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {L : ℝ} (hlim : Tendsto (u ∘ φ) atTop (𝓝 L)) :
    Tendsto u atTop (𝓝 L) := by
  have hlb : ∀ k : ℕ, L ≤ u k := fun k ↦ le_of_tendsto hlim
    (eventually_atTop.mpr ⟨k, fun m hm ↦ hu (hm.trans (hφ.id_le m))⟩)
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
  refine ⟨φ M, fun k hk ↦ ?_⟩
  have h3 := hM M le_rfl; dsimp only [Function.comp_def] at h3; rw [Real.dist_eq, abs_lt] at h3 ⊢
  exact ⟨by linarith [hlb k, hu hk], by linarith [hlb k, hu hk]⟩

/-- **Objective convergence of bounded CIWHT sequences with finitely many sparsity pattern
changes**: if `f` is convex and `hSeq m`-diagonally smooth with `0 < dSeq m`, `hSeq m < dSeq m` for
each `m : Fin P`, `(x_t)` is a norm-bounded CIWHT sequence whose active support stabilizes from
index `K` onward, then `(x_t)` admits a cluster point `xbar` that is `dSeq m`-stationary for all
`m`, minimizes `f` over `{y | activeSupport y ⊆ activeSupport (x K)}`, and satisfies
`f(x_t) → f(xbar)`. -/
theorem ciwht_obj_tendsto_of_finite_pattern_changes_of_bdd {ι : Type*} [Fintype ι]
    {P : ℕ} (hP : 0 < P) {hSeq dSeq : Fin P → ι → ℝ} {s : ℕ}
    {f : EuclideanSpace ℝ ι → ℝ} {x : ℕ → EuclideanSpace ℝ ι}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf : ∀ m : Fin P, IsDiagSmooth (hSeq m) f)
    (hd : ∀ (m : Fin P) (i : ι), 0 < dSeq m i)
    (hhd : ∀ (m : Fin P) (i : ι), hSeq m i < dSeq m i)
    (hx : IsCiwhtSeq hP f dSeq s x) {K : ℕ}
    (hfin : ∀ t : ℕ, K ≤ t → activeSupport (x t) = activeSupport (x K))
    (hbdd : ∃ B : ℝ, ∀ t : ℕ, ‖x t‖ ≤ B) :
    ∃ xbar : EuclideanSpace ℝ ι,
      MapClusterPt xbar atTop x ∧ (∀ m : Fin P, IsDStationary f (dSeq m) s xbar) ∧
      IsMinOn f {y : EuclideanSpace ℝ ι | activeSupport y ⊆ activeSupport (x K)} xbar ∧
      Tendsto (fun t ↦ f (x t)) atTop (𝓝 (f xbar)) := by
  obtain ⟨B, hB⟩ := hbdd
  obtain ⟨xbar, hxbar_clust⟩ :=
    exists_mapClusterPt_of_bddAbove_norm' ⟨B, by rintro _ ⟨t, rfl⟩; exact hB t⟩
  have hxbar_stat := isDStationary_of_ciwht_limit_point hP hf hd hhd hx hxbar_clust
  let m₀ : Fin P := ⟨0, hP⟩
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := hxbar_clust.tendsto_subseq
  have hxbar_supp : activeSupport xbar ⊆ activeSupport (x K) := fun i hi ↦ by
    by_contra hi_not
    have hzero_sub : ∀ k : ℕ, K ≤ k → x (φ k) i = 0 := fun k hk ↦
      mem_zeroSupport_iff.mp (notMem_activeSupport_iff.mp
        (hfin (φ k) (hk.trans (hφ_mono.id_le k)) ▸ hi_not))
    have hxi_lim : Tendsto (fun k ↦ x (φ k) i) atTop (𝓝 (xbar i)) :=
      (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).continuousAt.tendsto.comp hφ_lim
    exact (mem_activeSupport_iff.mp hi) (tendsto_nhds_unique hxi_lim
      (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨K, fun k hk ↦ (hzero_sub k hk).symm⟩)))
  have hxK_le : (activeSupport (x K)).card ≤ s := by
    rw [card_activeSupport_eq_l0Norm]; exact mem_sparseSet_iff.mp (hx.mem_sparseSet hd K)
  have hf_sub : Tendsto ((f ∘ x) ∘ φ) atTop (𝓝 (f xbar)) :=
    ((hf m₀).contDiff.continuous.continuousAt.tendsto).comp hφ_lim
  exact ⟨xbar, hxbar_clust, hxbar_stat,
    isMinOn_activeSupport_subspace_of_isDStationary hf_conv ((hf m₀).differentiable xbar)
      (hd m₀) (hxbar_stat m₀) hxbar_supp hxK_le,
    tendsto_of_antitone_of_subseq_rates (ciwht_antitone hP hf hd hhd hx) hφ_mono hf_sub⟩

private lemma ciwht_grad_tendsto_zero_of_bddBelow {ι : Type*} [Fintype ι] [Nonempty ι]
    {P : ℕ} (hP : 0 < P) {hSeq dSeq : Fin P → ι → ℝ} {s : ℕ}
    {f : EuclideanSpace ℝ ι → ℝ} {x : ℕ → EuclideanSpace ℝ ι} {B : ℝ}
    (hf : ∀ m : Fin P, IsDiagSmooth (hSeq m) f)
    (hd : ∀ (m : Fin P) (i : ι), 0 < dSeq m i)
    (hhd : ∀ (m : Fin P) (i : ι), hSeq m i < dSeq m i)
    (hx : IsCiwhtSeq hP f dSeq s x) (hB : ∀ t : ℕ, B ≤ f (x t))
    (hinf : ∀ N : ℕ, ∃ t ≥ N, activeSupport (x (t + 1)) ≠ activeSupport (x t)) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧
        (∀ k : ℕ, activeSupport (x (φ k + 1)) ≠ activeSupport (x (φ k))) ∧
        Tendsto (fun k : ℕ ↦ gradient f (x (φ k))) atTop (𝓝 0)) ∧
      (∀ ε : ℝ, 0 < ε →
        ∃ t : ℕ, activeSupport (x (t + 1)) ≠ activeSupport (x t) ∧ ‖gradient f (x t)‖ < ε) := by
  choose next hnext_ge hnext_chg using hinf
  let φ : ℕ → ℕ := Nat.rec (next 0) (fun _ prev ↦ next (prev + 1))
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (φ k)) (hnext_ge (φ k + 1))
  have hφ_chg : ∀ k : ℕ, activeSupport (x (φ k + 1)) ≠ activeSupport (x (φ k)) := fun k ↦ by
    cases k with | zero => exact hnext_chg 0 | succ k => exact hnext_chg (φ k + 1)
  have hanti : Antitone (f ∘ x) := ciwht_antitone hP hf hd hhd hx
  have hf_lim : Tendsto (fun t ↦ f (x t)) atTop (𝓝 (⨅ t, f (x t))) :=
    tendsto_atTop_ciInf hanti ⟨B, by rintro _ ⟨t, rfl⟩; exact hB t⟩
  have hf_lim1 : Tendsto (fun t ↦ f (x (t + 1))) atTop (𝓝 (⨅ t, f (x t))) :=
    hf_lim.comp (tendsto_add_atTop_nat 1)
  have hdiff_lim : Tendsto (fun t ↦ f (x t) - f (x (t + 1))) atTop (𝓝 0) := by
    simpa only [sub_self] using hf_lim.sub hf_lim1
  have hdiff_sub : Tendsto (fun k ↦ f (x (φ k)) - f (x (φ k + 1))) atTop (𝓝 0) :=
    hdiff_lim.comp hφ_mono.tendsto_atTop
  let cm : Fin P → ℝ := fun m ↦
    let dMax := Finset.univ.sup' Finset.univ_nonempty (dSeq m)
    let δMin := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ dSeq m i - hSeq m i)
    2 * dMax + (Fintype.card ι : ℝ) * (2 * dMax ^ 2 / δMin)
  let cMax : ℝ := Finset.univ.sup' ⟨⟨0, hP⟩, Finset.mem_univ _⟩ cm
  have hstep_sq : ∀ k : ℕ,
      ‖gradient f (x (φ k))‖ ^ 2 ≤ cMax * (f (x (φ k)) - f (x (φ k + 1))) := fun k ↦ by
    let mk : Fin P := ⟨φ k % P, Nat.mod_lt (φ k) hP⟩
    have h1 := iwhtStep_norm_sq_gradient_le_of_pattern_change (hf mk) (hd mk) (hhd mk)
      (hx.mem_sparseSet hd (φ k)) (hx.2 (φ k)) (hφ_chg k)
    exact h1.trans (mul_le_mul_of_nonneg_right (Finset.le_sup' cm (Finset.mem_univ mk))
      (sub_nonneg.mpr (hanti (Nat.le_succ (φ k)))))
  have htend : Tendsto (fun k : ℕ ↦ gradient f (x (φ k))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp
        (squeeze_zero (fun _ ↦ sq_nonneg _) hstep_sq (by simpa using hdiff_sub.const_mul cMax))
  refine ⟨⟨φ, hφ_mono, hφ_chg, htend⟩, fun ε hε ↦ ?_⟩
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (tendsto_zero_iff_norm_tendsto_zero.mp htend) ε hε
  have hM0 := hM M le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hM0
  exact ⟨φ M, hφ_chg M, hM0⟩

/-- **Vanishing gradient along infinitely many CIWHT sparsity pattern changes**: if `(x_t)` is a
CIWHT sequence on a nonempty coordinate set with `f` bounded below on `C_s` and infinitely many
sparsity pattern changes, then there exists a strictly increasing subsequence `(φ k)` of
pattern-change indices along which `gradient f (x (φ k)) → 0`, and in particular
`‖gradient f (x t)‖` becomes arbitrarily small at pattern-change steps. -/
theorem ciwht_grad_tendsto_zero_of_infinite_pattern_changes {ι : Type*} [Fintype ι] [Nonempty ι]
    {P : ℕ} (hP : 0 < P) {hSeq dSeq : Fin P → ι → ℝ} {s : ℕ}
    {f : EuclideanSpace ℝ ι → ℝ} {x : ℕ → EuclideanSpace ℝ ι} {B : ℝ}
    (hf : ∀ m : Fin P, IsDiagSmooth (hSeq m) f)
    (hd : ∀ (m : Fin P) (i : ι), 0 < dSeq m i)
    (hhd : ∀ (m : Fin P) (i : ι), hSeq m i < dSeq m i)
    (hx : IsCiwhtSeq hP f dSeq s x) (hB : ∀ y ∈ sparseSet ι s, B ≤ f y)
    (hinf : ∀ N : ℕ, ∃ t ≥ N, activeSupport (x (t + 1)) ≠ activeSupport (x t)) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧
        (∀ k : ℕ, activeSupport (x (φ k + 1)) ≠ activeSupport (x (φ k))) ∧
        Tendsto (fun k : ℕ ↦ gradient f (x (φ k))) atTop (𝓝 0)) ∧
      (∀ ε : ℝ, 0 < ε →
        ∃ t : ℕ, activeSupport (x (t + 1)) ≠ activeSupport (x t) ∧ ‖gradient f (x t)‖ < ε) :=
  ciwht_grad_tendsto_zero_of_bddBelow hP hf hd hhd hx
    (fun t ↦ hB (x t) (hx.mem_sparseSet hd t)) hinf

/-- **Global-minimum cluster point and objective convergence of bounded CIWHT sequences with
infinitely many sparsity pattern changes**: if `f` is convex and `hSeq m`-diagonally smooth with
`0 < dSeq m`, `hSeq m < dSeq m` for each `m : Fin P`, and `(x_t)` is a norm-bounded CIWHT sequence
on a nonempty coordinate set with infinitely many sparsity pattern changes, then `(x_t)` has a
cluster point `xbar ∈ sparseSet ι s` satisfying `gradient f xbar = 0`, `IsMinOn f Set.univ xbar`,
and `f(x_t) → f(xbar)`. -/
theorem ciwht_exists_global_min_of_infinite_pattern_changes_of_bdd
    {ι : Type*} [Fintype ι] [Nonempty ι] {P : ℕ} (hP : 0 < P)
    {hSeq dSeq : Fin P → ι → ℝ} {s : ℕ}
    {f : EuclideanSpace ℝ ι → ℝ} {x : ℕ → EuclideanSpace ℝ ι}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf : ∀ m : Fin P, IsDiagSmooth (hSeq m) f)
    (hd : ∀ (m : Fin P) (i : ι), 0 < dSeq m i)
    (hhd : ∀ (m : Fin P) (i : ι), hSeq m i < dSeq m i)
    (hx : IsCiwhtSeq hP f dSeq s x)
    (hinf : ∀ N : ℕ, ∃ t ≥ N, activeSupport (x (t + 1)) ≠ activeSupport (x t))
    (hbdd : ∃ R : ℝ, ∀ t : ℕ, ‖x t‖ ≤ R) :
    ∃ xbar : EuclideanSpace ℝ ι,
      xbar ∈ sparseSet ι s ∧ MapClusterPt xbar atTop x ∧
      gradient f xbar = 0 ∧ IsMinOn f Set.univ xbar ∧
      Tendsto (fun t ↦ f (x t)) atTop (𝓝 (f xbar)) := by
  let m₀ : Fin P := ⟨0, hP⟩
  obtain ⟨R, hR⟩ := hbdd
  have hf_cont : Continuous f := (hf m₀).contDiff.continuous
  obtain ⟨zMin, _, hzMin⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ ι) (max R 0)).exists_isMinOn
      (Metric.nonempty_closedBall.mpr (le_max_right R 0)) hf_cont.continuousOn
  have hf_lb_seq : ∀ t : ℕ, f zMin ≤ f (x t) := fun t ↦
    hzMin (by rw [Metric.mem_closedBall, dist_zero_right]; exact (hR t).trans (le_max_left R 0))
  obtain ⟨⟨φ, hφ_mono, _, hgrad_φ⟩, _⟩ :=
    ciwht_grad_tendsto_zero_of_bddBelow hP hf hd hhd hx hf_lb_seq hinf
  obtain ⟨xbar, hxbar_sub⟩ :=
    exists_mapClusterPt_of_bddAbove_norm' ⟨R, by rintro _ ⟨k, rfl⟩; exact hR (φ k)⟩
  obtain ⟨ψ, hψ_mono, hψ_lim⟩ := hxbar_sub.tendsto_subseq
  have hφψ_mono : StrictMono (φ ∘ ψ) := hφ_mono.comp hψ_mono
  have hxbar_clust : MapClusterPt xbar atTop x := by
    rw [mapClusterPt_iff_frequently]; intro U hU; rw [frequently_atTop]; intro N
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hψ_lim hU)
    exact ⟨φ (ψ (max M N)), (le_max_right M N).trans (hφψ_mono.id_le _), hM _ (le_max_left M N)⟩
  have hxbar_sparse : xbar ∈ sparseSet ι s :=
    (isClosed_sparseSet ι s).mem_of_tendsto hψ_lim
      (Eventually.of_forall fun j ↦ hx.mem_sparseSet hd (φ (ψ j)))
  have hgrad_cont : Continuous (gradient f) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm.continuous.comp
      (contDiff_one_iff_fderiv.mp (hf m₀).contDiff).2
  have hgrad_zero : gradient f xbar = 0 := tendsto_nhds_unique
    (hgrad_cont.continuousAt.tendsto.comp hψ_lim) (hgrad_φ.comp hψ_mono.tendsto_atTop)
  have hxbar_min : IsMinOn f Set.univ xbar := fun y _ ↦ by
    simpa [hgrad_zero] using hf_conv.add_inner_le_of_hasFDerivAt
      (hasGradientAt_iff_hasFDerivAt_innerSL.mp ((hf m₀).differentiable xbar).hasGradientAt) y
  exact ⟨xbar, hxbar_sparse, hxbar_clust, hgrad_zero, hxbar_min,
    tendsto_of_antitone_of_subseq_rates (ciwht_antitone hP hf hd hhd hx) hφψ_mono
      (hf_cont.continuousAt.tendsto.comp hψ_lim)⟩

end SparsityPatternChanges

/-! ### 2. Convergence Rates and Subspace Descent Inequalities -/

section ConvergenceRates

/-- **Sublinear `O(1/k)` convergence of IWHT from any cluster point**: if `f` is convex and
`h`-diagonally smooth with `0 < d`, `h < d`, `(x_k)` is an IWHT sequence, and `xbar` is a cluster
point of `(x_k)`, then `f(x_k) - f(xbar) ≤ diagQuad d (x_K - xbar) / (2 * (k - K))` for all
sufficiently large `k > K`. -/
theorem iwht_sublinear_rate {ι : Type*} [Fintype ι]
    {h d : ι → ℝ} {s : ℕ} {f : EuclideanSpace ℝ ι → ℝ} {x : ℕ → EuclideanSpace ℝ ι}
    {xbar : EuclideanSpace ℝ ι}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf : IsDiagSmooth h f)
    (hd : ∀ i : ι, 0 < d i) (hhd : ∀ i : ι, h i < d i)
    (hx : IsIwhtSeq f d s x) (hxbar : MapClusterPt xbar atTop x) :
    ∃ K : ℕ, ∀ k : ℕ, K < k →
      0 ≤ f (x k) - f xbar ∧ f (x k) - f xbar ≤ diagQuad d (x K - xbar) / (2 * (k - K)) := by
  have hx_lim := iwht_tendsto_of_limit_point hf_conv hf hd hhd hx hxbar
  obtain ⟨K, hK⟩ := exists_nat_activeSupport_subset_of_tendsto hx_lim
  have hanti : Antitone (f ∘ x) := iwht_antitone hf hd hhd hx
  have hle_x := antitone_le_of_tendsto hf.contDiff.continuous hanti hx_lim
  have hfd := hf.mono fun i ↦ (hhd i).le
  refine ⟨K, fun k hk ↦ ⟨sub_nonneg.mpr (hle_x k), ?_⟩⟩
  have hstep_le : ∀ m ∈ Finset.Ico K k,
      f (x k) - f xbar ≤ (1 / 2) * (diagQuad d (x m - xbar) - diagQuad d (x (m + 1) - xbar)) := by
    intro m hm
    rw [Finset.mem_Ico] at hm
    have hsupp : activeSupport xbar ⊆ activeSupport (x (m + 1)) :=
      hK (m + 1) (hm.1.trans (Nat.le_succ m))
    have hcon := iwht_subseq_obj_and_diagQuad_contraction hf_conv hfd hd hx m hsupp
    have hfk : f (x k) ≤ f (x (m + 1)) := hanti hm.2
    linarith
  have hsum_le :
      ∑ _m ∈ Finset.Ico K k, (f (x k) - f xbar) ≤
        ∑ m ∈ Finset.Ico K k,
          (1 / 2) * (diagQuad d (x m - xbar) - diagQuad d (x (m + 1) - xbar)) :=
    Finset.sum_le_sum hstep_le
  have hlhs : ∑ _m ∈ Finset.Ico K k, (f (x k) - f xbar) =
      ((k : ℝ) - (K : ℝ)) * (f (x k) - f xbar) := by
    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hk.le]
  have hrhs :
      ∑ m ∈ Finset.Ico K k, (1 / 2) * (diagQuad d (x m - xbar) - diagQuad d (x (m + 1) - xbar)) =
        (1 / 2) * (diagQuad d (x K - xbar) - diagQuad d (x k - xbar)) := by
    rw [← Finset.mul_sum]
    have htele :
        ∑ m ∈ Finset.Ico K k, (diagQuad d (x m - xbar) - diagQuad d (x (m + 1) - xbar)) =
          diagQuad d (x K - xbar) - diagQuad d (x k - xbar) := by
      have hsub := Finset.sum_Ico_sub (fun m ↦ diagQuad d (x m - xbar)) hk.le
      have hneg :
          (∑ m ∈ Finset.Ico K k, (diagQuad d (x m - xbar) - diagQuad d (x (m + 1) - xbar))) =
            - ∑ m ∈ Finset.Ico K k, (diagQuad d (x (m + 1) - xbar) - diagQuad d (x m - xbar)) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun m _ ↦ by ring
      rw [hneg, hsub]
      ring
    rw [htele]
  have hquad_nn : 0 ≤ diagQuad d (x k - xbar) := diagQuad_nonneg (fun i ↦ (hd i).le) _
  have hk_pos : (0 : ℝ) < (k : ℝ) - (K : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hk)
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- **Bounded-sequence sublinear `O(1/k)` convergence of IWHT**: if `f` is convex and
`h`-diagonally smooth with `0 < d`, `h < d`, and `(x_k)` is a norm-bounded IWHT sequence, then
`(x_k)` converges to a `D`-stationary point `xbar` and there exists `K : ℕ` such that
`0 ≤ f (x k) - f xbar ≤ diagQuad d (x K - xbar) / (2 * (k - K))` for all `k > K`. -/
theorem iwht_sublinear_rate_of_bdd {ι : Type*} [Fintype ι]
    {h d : ι → ℝ} {s : ℕ} {f : EuclideanSpace ℝ ι → ℝ} {x : ℕ → EuclideanSpace ℝ ι}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf : IsDiagSmooth h f)
    (hd : ∀ i : ι, 0 < d i) (hhd : ∀ i : ι, h i < d i)
    (hx : IsIwhtSeq f d s x) (hbdd : ∃ B : ℝ, ∀ k : ℕ, ‖x k‖ ≤ B) :
    ∃ (xbar : EuclideanSpace ℝ ι) (K : ℕ),
      IsDStationary f d s xbar ∧
      Tendsto x atTop (𝓝 xbar) ∧
      ∀ k : ℕ, K < k →
        0 ≤ f (x k) - f xbar ∧ f (x k) - f xbar ≤ diagQuad d (x K - xbar) / (2 * (k - K)) := by
  obtain ⟨B, hB⟩ := hbdd
  obtain ⟨xbar, hxbar_clust⟩ :=
    exists_mapClusterPt_of_bddAbove_norm' ⟨B, by rintro _ ⟨k, rfl⟩; exact hB k⟩
  obtain ⟨K, hK⟩ := iwht_sublinear_rate hf_conv hf hd hhd hx hxbar_clust
  exact ⟨xbar, K, isDStationary_of_iwht_limit_point hf hd hhd hx hxbar_clust,
    iwht_tendsto_of_limit_point hf_conv hf hd hhd hx hxbar_clust, hK⟩

/-- Diagonal `s`-restricted strong convexity (`s`-RSC with respect to `‖·‖_D`): `σ > 0` and
`f(y) ≥ f(x) + ⟪∇f(x), y - x⟫ + (σ / 2) ‖x - y‖_D²` whenever `‖x - y‖₀ ≤ s`. -/
def IsDiagRestrictedStronglyConvex {ι : Type*} [Fintype ι]
    (s : ℕ) (σ : ℝ) (d : ι → ℝ) (f : EuclideanSpace ℝ ι → ℝ) : Prop :=
  0 < σ ∧
    ∀ x y : EuclideanSpace ℝ ι,
      EuclideanSpace.l0Norm (x - y) ≤ s →
        f x + ⟪gradient f x, y - x⟫_ℝ + (σ / 2) * diagQuad d (x - y) ≤ f y

theorem isDiagRestrictedStronglyConvex_def {ι : Type*} [Fintype ι]
    (s : ℕ) (σ : ℝ) (d : ι → ℝ) (f : EuclideanSpace ℝ ι → ℝ) :
    IsDiagRestrictedStronglyConvex s σ d f ↔
      0 < σ ∧
        ∀ x y : EuclideanSpace ℝ ι,
          EuclideanSpace.l0Norm (x - y) ≤ s →
            f x + ⟪gradient f x, y - x⟫_ℝ + (σ / 2) * diagQuad d (x - y) ≤ f y :=
  Iff.rfl

@[simp, grind =]
theorem isDiagRestrictedStronglyConvex_iff {ι : Type*} [Fintype ι]
    (s : ℕ) (σ : ℝ) (d : ι → ℝ) (f : EuclideanSpace ℝ ι → ℝ) :
    IsDiagRestrictedStronglyConvex s σ d f ↔
      0 < σ ∧
        ∀ x y : EuclideanSpace ℝ ι,
          EuclideanSpace.l0Norm (x - y) ≤ s →
            f x + ⟪gradient f x, y - x⟫_ℝ + (σ / 2) * diagQuad d (x - y) ≤ f y :=
  Iff.rfl

lemma IsDiagRestrictedStronglyConvex.pos {ι : Type*} [Fintype ι]
    {s : ℕ} {σ : ℝ} {d : ι → ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    (hrsc : IsDiagRestrictedStronglyConvex s σ d f) : 0 < σ :=
  hrsc.1

/-- Diagonal `s`-RSC with positive weights `d` implies Euclidean `s`-RSC with parameter
`σ * min_i d_i`. -/
theorem isRestrictedStronglyConvex_of_isDiagRestrictedStronglyConvex
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {s : ℕ} {σ : ℝ} {d : ι → ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    (hd : ∀ i : ι, 0 < d i) (hrsc : IsDiagRestrictedStronglyConvex s σ d f) :
    IsRestrictedStronglyConvex s (σ * Finset.univ.inf' Finset.univ_nonempty d) f := by
  let dMin : ℝ := Finset.univ.inf' Finset.univ_nonempty d
  have hdMin_pos : 0 < dMin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hd i
  refine ⟨mul_pos hrsc.pos hdMin_pos, fun x y hxy ↦ ?_⟩
  have hquad : dMin * ‖x - y‖ ^ 2 ≤ diagQuad d (x - y) :=
    mul_norm_sq_le_diagQuad (fun i ↦ Finset.inf'_le d (Finset.mem_univ i)) (x - y)
  have hmul : ((σ * dMin) / 2) * ‖x - y‖ ^ 2 ≤ (σ / 2) * diagQuad d (x - y) := by
    have h1 : (σ / 2) * (dMin * ‖x - y‖ ^ 2) ≤ (σ / 2) * diagQuad d (x - y) :=
      mul_le_mul_of_nonneg_left hquad (div_nonneg hrsc.pos.le (by norm_num))
    linarith
  linarith [hrsc.2 x y hxy]

/-- For `s ≥ 1` on a nonempty coordinate set, any `D`-smooth and `D`-`s`-RSC function satisfies
`σ ≤ 1`. -/
theorem IsDiagRestrictedStronglyConvex.le_one {ι : Type*} [Fintype ι] [Nonempty ι]
    {s : ℕ} {σ : ℝ} {d : ι → ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    (hs : 0 < s) (hf : IsDiagSmooth d f) (hd : ∀ i : ι, 0 < d i)
    (hrsc : IsDiagRestrictedStronglyConvex s σ d f) :
    σ ≤ 1 := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let y : EuclideanSpace ℝ ι := EuclideanSpace.single i₀ (1 : ℝ)
  have hl0 : EuclideanSpace.l0Norm (0 - y) ≤ s := by
    rw [zero_sub, EuclideanSpace.l0Norm_neg]
    have hact : activeSupport y ⊆ {i₀} := fun i hi ↦ by
      rw [mem_activeSupport_iff] at hi
      by_contra hne
      exact hi (by simp [y, Finset.mem_singleton.not.mp hne])
    rw [← card_activeSupport_eq_l0Norm]
    exact (Finset.card_le_card hact).trans (by simpa using Nat.succ_le_of_lt hs)
  have hup := hf.descent 0 y
  have hlow := hrsc.2 0 y hl0
  have hquad_eq : diagQuad d (0 - y) = diagQuad d (y - 0) := by
    simp only [zero_sub, sub_zero, diagQuad_neg]
  have hquad_pos : 0 < diagQuad d (y - 0) := by
    have hsingle : diagQuad d y = d i₀ := by
      simp [diagQuad_def, y, PiLp.single_apply]
    simpa [sub_zero, hsingle] using hd i₀
  rw [hquad_eq] at hlow
  nlinarith

/-- **One-step active-support gradient descent bound**: for any `x ∈ C_s` and IWHT step `xNext`,
splitting `I₁(x) = S₁ ∪ S₂` with `S₁ = I₁(x) ∩ I₁(xNext)` and `S₂ = I₁(x) \ I₁(xNext)` yields
`f(xNext) ≤ f(x) - (1 / 2) ∑_{i ∈ S₁} (∇_i f(x))² / d_i - (1 / 2) ∑_{i ∈ S₂} (∇_i f(x))² / d_i`. -/
theorem appendixB_ineq1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h d : ι → ℝ} {s : ℕ} {f : EuclideanSpace ℝ ι → ℝ} {x xNext : EuclideanSpace ℝ ι}
    (hf : IsDiagSmooth h f) (hd : ∀ i : ι, 0 < d i) (hhd : ∀ i : ι, h i ≤ d i)
    (hx : x ∈ sparseSet ι s) (hstep : IsIwhtStep f d s x xNext) :
    let S₁ : Finset ι := activeSupport x ∩ activeSupport xNext
    let S₂ : Finset ι := activeSupport x \ activeSupport xNext
    f xNext ≤ f x - (1 / 2) * ∑ i ∈ S₁, (gradient f x i) ^ 2 / d i -
      (1 / 2) * ∑ i ∈ S₂, (gradient f x i) ^ 2 / d i := by
  intro S₁ S₂
  have hsub_bd := iwhtStep_active_grad_subproblem_bound hd hx hstep
  have hdesc := hf.descent x xNext
  have hquad_le : diagQuad h (xNext - x) ≤ diagQuad d (xNext - x) :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hhd i) (sq_nonneg _)
  have hsplit_sum :=
    sum_activeSupport_eq_inter_add_sdiff x xNext (fun i ↦ (gradient f x i) ^ 2 / d i)
  linarith

/-- **Diagonal `s`-RSC optimality gap upper bound on the active support**: under
`IsDiagRestrictedStronglyConvex s σ d f`, if `x ∈ C_s` and `I₁(xbar) ⊆ I₁(x) ∩ I₁(xNext)`, then
`σ * (f(x) - f(xbar))` is bounded above by
`(1 / 2) ∑_{i ∈ S₁} (∇_i f(x))² / d_i + (1 / 2) ∑_{i ∈ S₂} (∇_i f(x))² / d_i`. -/
theorem appendixB_ineq2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℝ} {s : ℕ} {σ : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    {x xNext xbar : EuclideanSpace ℝ ι}
    (hd : ∀ i : ι, 0 < d i) (hrsc : IsDiagRestrictedStronglyConvex s σ d f)
    (hx : x ∈ sparseSet ι s)
    (hsupp : activeSupport xbar ⊆ activeSupport x ∩ activeSupport xNext) :
    let S₁ : Finset ι := activeSupport x ∩ activeSupport xNext
    let S₂ : Finset ι := activeSupport x \ activeSupport xNext
    σ * (f x - f xbar) ≤
      (1 / 2) * ∑ i ∈ S₁, (gradient f x i) ^ 2 / d i +
        (1 / 2) * ∑ i ∈ S₂, (gradient f x i) ^ 2 / d i := by
  intro S₁ S₂
  have hsupp_x : activeSupport xbar ⊆ activeSupport x := hsupp.trans Finset.inter_subset_left
  have hl0_sub : EuclideanSpace.l0Norm (x - xbar) ≤ s := by
    rw [← card_activeSupport_eq_l0Norm]
    have hsub : activeSupport (x - xbar) ⊆ activeSupport x := fun i hi ↦ by
      by_contra hi_not
      have hxi : x i = 0 := mem_zeroSupport_iff.mp (notMem_activeSupport_iff.mp hi_not)
      have hxbi : xbar i = 0 :=
        mem_zeroSupport_iff.mp (notMem_activeSupport_iff.mp fun h ↦ hi_not (hsupp_x h))
      exact (mem_activeSupport_iff.mp hi) (by simp [hxi, hxbi])
    exact (Finset.card_le_card hsub).trans
      (by rw [card_activeSupport_eq_l0Norm]; exact mem_sparseSet_iff.mp hx)
  have hrsc_ineq := hrsc.2 x xbar hl0_sub
  have hquad_comm : diagQuad d (x - xbar) = diagQuad d (xbar - x) := by
    rw [← neg_sub xbar x, diagQuad_neg]
  rw [hquad_comm] at hrsc_ineq
  have hmul_ineq :
      σ * (f x - f xbar) ≤
        -σ * ⟪gradient f x, xbar - x⟫_ℝ - (σ ^ 2 / 2) * diagQuad d (xbar - x) := by
    have h1 : σ * (⟪gradient f x, xbar - x⟫_ℝ + (σ / 2) * diagQuad d (xbar - x)) ≤
        σ * (f xbar - f x) :=
      mul_le_mul_of_nonneg_left (by linarith) hrsc.pos.le
    linarith
  have hquad_bound :
      -σ * ⟪gradient f x, xbar - x⟫_ℝ - (σ ^ 2 / 2) * diagQuad d (xbar - x) ≤
        (1 / 2) * ∑ i ∈ activeSupport x, (gradient f x i) ^ 2 / d i := by
    rw [PiLp.inner_apply, diagQuad_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    rw [← activeSupport_union_zeroSupport x,
      Finset.sum_union (disjoint_activeSupport_zeroSupport x)]
    have hzero_part : ∑ i ∈ zeroSupport x,
        (-σ * ⟪gradient f x i, (xbar - x) i⟫_ℝ - σ ^ 2 / 2 * (d i * (xbar - x) i ^ 2)) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hnot : i ∉ activeSupport x :=
          (Finset.disjoint_right.mp (disjoint_activeSupport_zeroSupport x)) hi
        have hxi : x i = 0 := mem_zeroSupport_iff.mp hi
        have hxbi : xbar i = 0 :=
          mem_zeroSupport_iff.mp (notMem_activeSupport_iff.mp fun h ↦ hnot (hsupp_x h))
        simp [hxi, hxbi]
    rw [hzero_part, add_zero]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
    have hdi : d i ≠ 0 := (hd i).ne'
    have hsq : 0 ≤ (1 / 2 : ℝ) * d i * (σ * (xbar i - x i) + gradient f x i / d i) ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) (hd i).le) (sq_nonneg _)
    have hid :
        (1 / 2 : ℝ) * (gradient f x i ^ 2 / d i) -
          (1 / 2 : ℝ) * d i * (σ * (xbar i - x i) + gradient f x i / d i) ^ 2 =
        -σ * ((xbar i - x i) * gradient f x i) - σ ^ 2 / 2 * (d i * (xbar i - x i) ^ 2) := by
      field_simp
      ring
    linarith
  have hsplit_sum :=
    sum_activeSupport_eq_inter_add_sdiff x xNext (fun i ↦ (gradient f x i) ^ 2 / d i)
  linarith

/-- **One-step linear objective contraction on a stabilized support**: combining `appendixB_ineq1`
and `appendixB_ineq2` yields `f(xNext) - f(xbar) ≤ (1 - σ) * (f(x) - f(xbar))` whenever `x ∈ C_s`
and `I₁(xbar) ⊆ I₁(x) ∩ I₁(xNext)`. -/
theorem appendixB_ineq3 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h d : ι → ℝ} {s : ℕ} {σ : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    {x xNext xbar : EuclideanSpace ℝ ι}
    (hf : IsDiagSmooth h f) (hd : ∀ i : ι, 0 < d i) (hhd : ∀ i : ι, h i ≤ d i)
    (hrsc : IsDiagRestrictedStronglyConvex s σ d f) (hx : x ∈ sparseSet ι s)
    (hstep : IsIwhtStep f d s x xNext)
    (hsupp : activeSupport xbar ⊆ activeSupport x ∩ activeSupport xNext) :
    f xNext - f xbar ≤ (1 - σ) * (f x - f xbar) := by
  have h1 := appendixB_ineq1 hf hd hhd hx hstep
  have h2 := appendixB_ineq2 hd hrsc hx hsupp
  linarith

/-- **Linear convergence of IWHT under diagonal `s`-restricted strong convexity**: if `s ≥ 1` on a
nonempty coordinate set, `f` is `h`-diagonally smooth with `0 < d`, `h < d`, and `D`-`s`-RSC with
constant `σ`, then any IWHT sequence `(x_k)` converges to a `D`-stationary point `xbar`,
`0 ≤ 1 - σ < 1`, and for all `k` past a threshold `K`, `f(x_k) - f(xbar)` and
`(σ / 2) * diagQuad d (x_k - xbar)` decay geometrically with factor `(1 - σ)`. -/
theorem iwht_linear_convergence {ι : Type*} [Fintype ι] [Nonempty ι]
    {h d : ι → ℝ} {s : ℕ} {σ : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    {x : ℕ → EuclideanSpace ℝ ι}
    (hs : 0 < s) (hf : IsDiagSmooth h f)
    (hd : ∀ i : ι, 0 < d i) (hhd : ∀ i : ι, h i < d i)
    (hrsc : IsDiagRestrictedStronglyConvex s σ d f) (hx : IsIwhtSeq f d s x) :
    ∃ (xbar : EuclideanSpace ℝ ι) (K : ℕ),
      IsDStationary f d s xbar ∧
      Tendsto x atTop (𝓝 xbar) ∧
      0 ≤ 1 - σ ∧
      1 - σ < 1 ∧
      (∀ k : ℕ, K ≤ k →
        0 ≤ f (x k) - f xbar ∧
        f (x (k + 1)) - f xbar ≤ (1 - σ) * (f (x k) - f xbar) ∧
        f (x k) - f xbar ≤ (1 - σ) ^ (k - K) * (f (x K) - f xbar) ∧
        (σ / 2) * diagQuad d (x k - xbar) ≤ (1 - σ) ^ (k - K) * (f (x K) - f xbar)) := by
  classical
  have hrsc_eucl := isRestrictedStronglyConvex_of_isDiagRestrictedStronglyConvex hd hrsc
  obtain ⟨xbar, hxbar_stat, hx_lim⟩ := iwht_tendsto_of_rsc hf hd hhd hrsc_eucl hx
  have hfd := hf.mono fun i ↦ (hhd i).le
  have hσ_le : σ ≤ 1 := hrsc.le_one hs hfd hd
  have h1mσ_nn : 0 ≤ 1 - σ := sub_nonneg.mpr hσ_le
  have h1mσ_lt : 1 - σ < 1 := sub_lt_self 1 hrsc.pos
  obtain ⟨K, hK⟩ := exists_nat_activeSupport_subset_of_tendsto hx_lim
  have hanti : Antitone (f ∘ x) := iwht_antitone hf hd hhd hx
  have hle_x := antitone_le_of_tendsto hf.contDiff.continuous hanti hx_lim
  have hstep_contr : ∀ k : ℕ, K ≤ k → f (x (k + 1)) - f xbar ≤ (1 - σ) * (f (x k) - f xbar) :=
    fun k hk ↦ appendixB_ineq3 hf hd (fun i ↦ (hhd i).le) hrsc (hx.mem_sparseSet hd k) (hx.2 k)
      (Finset.subset_inter (hK k hk) (hK (k + 1) (hk.trans (Nat.le_succ k))))
  have hq_lin : ∀ k : ℕ, K ≤ k → f (x k) - f xbar ≤ (1 - σ) ^ (k - K) * (f (x K) - f xbar) := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_sub_cancel_left]
    induction m with
    | zero => simp
    | @succ m ih =>
      have h1 := hstep_contr (K + m) (Nat.le_add_right K m)
      have h2 := mul_le_mul_of_nonneg_left (ih (Nat.le_add_right K m)) h1mσ_nn
      calc f (x (K + (m + 1))) - f xbar
          = f (x (K + m + 1)) - f xbar := by ring_nf
        _ ≤ (1 - σ) * (f (x (K + m)) - f xbar) := h1
        _ ≤ (1 - σ) * ((1 - σ) ^ m * (f (x K) - f xbar)) := h2
        _ = (1 - σ) ^ (m + 1) * (f (x K) - f xbar) := by ring
  refine ⟨xbar, K, hxbar_stat, hx_lim, h1mσ_nn, h1mσ_lt, fun k hk ↦
    ⟨sub_nonneg.mpr (hle_x k), hstep_contr k hk, hq_lin k hk, ?_⟩⟩
  have hsupp_k : activeSupport xbar ⊆ activeSupport (x k) := hK k hk
  have hl0_sub : EuclideanSpace.l0Norm (xbar - x k) ≤ s := by
    rw [← card_activeSupport_eq_l0Norm]
    have hsub : activeSupport (xbar - x k) ⊆ activeSupport (x k) := fun i hi ↦ by
      by_contra hi_not
      have hxki : x k i = 0 := mem_zeroSupport_iff.mp (notMem_activeSupport_iff.mp hi_not)
      have hxbi : xbar i = 0 :=
        mem_zeroSupport_iff.mp (notMem_activeSupport_iff.mp fun h ↦ hi_not (hsupp_k h))
      exact (mem_activeSupport_iff.mp hi) (by simp [hxbi, hxki])
    exact (Finset.card_le_card hsub).trans
      (by rw [card_activeSupport_eq_l0Norm]; exact mem_sparseSet_iff.mp (hx.mem_sparseSet hd k))
  have hinner0 : ⟪gradient f xbar, x k - xbar⟫_ℝ = 0 := by
    rcases lt_or_eq_of_le hxbar_stat.l0Norm_le with hl0_lt | hl0_eq
    · rw [hxbar_stat.gradient_eq_zero_of_lt hs hd hl0_lt, inner_zero_left]
    · have hcard_ge : (activeSupport (x k)).card ≤ (activeSupport xbar).card := by
        rw [card_activeSupport_eq_l0Norm, card_activeSupport_eq_l0Norm, hl0_eq]
        exact mem_sparseSet_iff.mp (hx.mem_sparseSet hd k)
      have heq_supp : activeSupport xbar = activeSupport (x k) :=
        Finset.eq_of_subset_of_card_le hsupp_k hcard_ge
      rw [PiLp.inner_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
      by_cases hi : i ∈ activeSupport xbar
      · have hgi := ((isDStationary_iff_gradient hs hd hxbar_stat.mem_sparseSet).mp hxbar_stat).1
          i hi
        simp [hgi]
      · have hxbi : xbar i = 0 := mem_zeroSupport_iff.mp (notMem_activeSupport_iff.mp hi)
        have hxki : x k i = 0 :=
          mem_zeroSupport_iff.mp (notMem_activeSupport_iff.mp (heq_supp ▸ hi))
        simp [hxbi, hxki]
  have hrsc_k := hrsc.2 xbar (x k) hl0_sub
  have hquad_comm : diagQuad d (xbar - x k) = diagQuad d (x k - xbar) := by
    rw [← neg_sub (x k) xbar, diagQuad_neg]
  rw [hquad_comm, hinner0, add_zero] at hrsc_k
  linarith [hq_lin k hk]

/-- Euclidean `s`-RSC with positive diagonal weights `d` implies diagonal `s`-RSC with parameter
`σ / max_i d_i`. -/
theorem isDiagRestrictedStronglyConvex_of_isRestrictedStronglyConvex
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {s : ℕ} {σ : ℝ} {d : ι → ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    (hd : ∀ i : ι, 0 < d i) (hrsc : IsRestrictedStronglyConvex s σ f) :
    IsDiagRestrictedStronglyConvex s (σ / Finset.univ.sup' Finset.univ_nonempty d) d f := by
  let dMax : ℝ := Finset.univ.sup' Finset.univ_nonempty d
  have hdMax_pos : 0 < dMax := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact (hd i₀).trans_le (Finset.le_sup' d (Finset.mem_univ i₀))
  refine ⟨div_pos hrsc.pos hdMax_pos, fun x y hxy ↦ ?_⟩
  have hquad : diagQuad d (x - y) ≤ dMax * ‖x - y‖ ^ 2 := diagQuad_le_norm_sq d (x - y)
  have hmul : ((σ / dMax) / 2) * diagQuad d (x - y) ≤ (σ / 2) * ‖x - y‖ ^ 2 := by
    have h1 : ((σ / dMax) / 2) * diagQuad d (x - y) ≤ ((σ / dMax) / 2) * (dMax * ‖x - y‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hquad (div_nonneg (div_pos hrsc.pos hdMax_pos).le (by norm_num))
    have hid : ((σ / dMax) / 2) * (dMax * ‖x - y‖ ^ 2) = (σ / 2) * ‖x - y‖ ^ 2 := by
      field_simp [hdMax_pos.ne']
    linarith
  linarith [hrsc.2 x y hxy]

/-- **Linear convergence of IWHT under Euclidean `s`-restricted strong convexity**: if `s ≥ 1` on a
nonempty coordinate set, `f` is `h`-diagonally smooth with `0 < d`, `h < d`, and Euclidean `s`-RSC
with constant `σ`, then any IWHT sequence `(x_k)` converges to a `D`-stationary point `xbar`,
`0 ≤ 1 - σ / max_i d_i < 1`, and for all `k` past a threshold `K`, `f(x_k) - f(xbar)` and
`((σ / max_i d_i) / 2) * diagQuad d (x_k - xbar)` decay geometrically with factor
`1 - σ / max_i d_i`. -/
theorem iwht_linear_convergence_of_rsc {ι : Type*} [Fintype ι] [Nonempty ι]
    {h d : ι → ℝ} {s : ℕ} {σ : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    {x : ℕ → EuclideanSpace ℝ ι}
    (hs : 0 < s) (hf : IsDiagSmooth h f)
    (hd : ∀ i : ι, 0 < d i) (hhd : ∀ i : ι, h i < d i)
    (hrsc : IsRestrictedStronglyConvex s σ f) (hx : IsIwhtSeq f d s x) :
    let σd : ℝ := σ / Finset.univ.sup' Finset.univ_nonempty d
    ∃ (xbar : EuclideanSpace ℝ ι) (K : ℕ),
      IsDStationary f d s xbar ∧
      Tendsto x atTop (𝓝 xbar) ∧
      0 ≤ 1 - σd ∧
      1 - σd < 1 ∧
      (∀ k : ℕ, K ≤ k →
        0 ≤ f (x k) - f xbar ∧
        f (x (k + 1)) - f xbar ≤ (1 - σd) * (f (x k) - f xbar) ∧
        f (x k) - f xbar ≤ (1 - σd) ^ (k - K) * (f (x K) - f xbar) ∧
        (σd / 2) * diagQuad d (x k - xbar) ≤ (1 - σd) ^ (k - K) * (f (x K) - f xbar)) :=
  iwht_linear_convergence hs hf hd hhd
    (isDiagRestrictedStronglyConvex_of_isRestrictedStronglyConvex hd hrsc) hx

end ConvergenceRates

end Papers.arxiv_2409_12343
