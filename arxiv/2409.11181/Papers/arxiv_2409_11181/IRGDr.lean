/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Zhou, Kangkang Deng, Hongxia Wang,
   Zheng Peng, "Inexact Riemannian Gradient Descent Method for Nonconvex Optimization",
   arXiv:2409.11181, https://arxiv.org/abs/2409.11181. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_11181/README.md.
-/

public import Papers.arxiv_2409_11181.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Convergence Analysis of Inexact Riemannian Gradient Descent with Relative Error (`IRGDr`)

This module formalizes the convergence theory and Kurdyka–Łojasiewicz (KL) convergence rates for
the normalized-error Inexact Riemannian Gradient Descent (`IRGDr`) method on Riemannian manifolds:

1. **Gradient norm comparison (`irgdr_norm_bounds`)**: under
   `‖g_k - grad f(x_k)‖ ≤ ν ‖grad f(x_k)‖`, `(1 - ν) ‖grad f(x_k)‖ ≤ ‖g_k‖ ≤ (1 + ν) ‖grad f(x_k)‖`.
2. **Sufficient decrease (`irgdr_descent`)**: for `ν ∈ [0, 1)` and eventually
   `t_k ≤ (2 - 2ν - δ) / (L (1 + ν)²)`, eventually
   `f(x_{k+1}) ≤ f(x_k) - (δ / 2) t_k ‖grad f(x_k)‖²`.
3. **Global convergence dichotomy (`irgdr_convergence`, `irgdr_convergence_of_bddBelow`)**: when
   `∑ t_k = ∞` and `t_k ≤ (2 - 2ν - δ) / (L (1 + ν)²)` eventually, either `f(x_k) → -∞`, or every
   cluster point is stationary, `f(x_k) ↓ f(\bar x)` at any cluster point `\bar x`, and
   `grad f(x_k) → 0` under individual retraction Lipschitzness with isometric transport.
4. **Riemannian KL iterate convergence (`irgdr_kl_convergence`)**: when stepsizes are bounded away
   from zero (`0 < tbar ≤ t_k` eventually) and `f` satisfies `HasRKLAt` at a cluster point `\bar x`,
   the full sequence converges (`x_k → \bar x`), established by local ball trapping without
   completeness of `M` or boundedness of `{x_k}`.
5. **Riemannian KL convergence rates (`irgdr_kl_rates`)**: for the power desingularizing profile
   `φ(r) = (C / θ) r^θ` (`C > 0`, `θ ∈ (0, 1]`), either `{x_k}` terminates finitely at `\bar x`, or
   finite termination holds for `θ = 1`, R-linear convergence holds for `θ ∈ [1/2, 1)`, and both
   the sharp Attouch–Bolte rate `O(k^{-θ/(1 - 2θ)})` and the source's weaker polynomial rate
   `O(k^{-(1 - θ)/(2θ - 1)})` hold for `θ ∈ (0, 1/2)`.

## Main declarations

* `Papers.arxiv_2409_11181.irgdr_norm_bounds`
* `Papers.arxiv_2409_11181.irgdr_descent`
* `Papers.arxiv_2409_11181.irgdr_convergence`
* `Papers.arxiv_2409_11181.irgdr_convergence_of_bddBelow`
* `Papers.arxiv_2409_11181.irgdr_kl_convergence`
* `Papers.arxiv_2409_11181.irgdr_kl_rates`

## Source correspondence

Anchored to `Manuscript.tex` (`arXiv:2409.11181`), Section 3.2:
* Unnumbered Lemma (lines 685–690): `irgdr_norm_bounds`.
* Descent estimate `\eqref{descent esti 1}` (lines 735–740): `irgdr_descent`.
* Theorem `\ref{theo Alg-RGDr}`: `irgdr_convergence`, `irgdr_convergence_of_bddBelow`.
* Theorem `\ref{theo Alg-RGDr KL}`(i): `irgdr_kl_convergence` (replacing the implicit `t_k ≤ 1` step
  in `\eqref{AM-GM}` with `M' = T_max * M`, and trapping `x_k` in a neighborhood of `\bar x`
  directly from `HasRKLAt` without compactness of the cluster set).
* Theorem `\ref{theo Alg-RGDr KL}`(ii): `irgdr_kl_rates` (including `θ = 1` in `Ioc 0 1`, proving
  both the sharp Attouch–Bolte rate `k^{-θ/(1 - 2θ)}` and the source's literal rate
  `k^{-(1 - θ)/(2θ - 1)}` for `θ ∈ (0, 1/2)` and `1 ≤ k`, matching the paper's `ℕ = {1, 2, ...}`
  indexing convention).

## Formalization Notes

None.
-/

@[expose] public section

open Bundle Filter Manifold Metric Set TauCeti TauCeti.Manifold VariationalAnalysis
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2409_11181

/-! ### 1. Gradient norm bounds and sufficient decrease -/

section NormAndDescent

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Under the normalized relative error condition `‖g k - grad f (x k)‖ ≤ ν * ‖grad f (x k)‖`,
the inexact gradient norms satisfy `(1 - ν) * ‖grad f (x k)‖ ≤ ‖g k‖ ≤ (1 + ν) * ‖grad f (x k)‖`
for every `k`. -/
theorem irgdr_norm_bounds
    {f : M → ℝ} {R : ∀ x : M, TangentSpace I x → M}
    {x : ℕ → M} {g : ∀ k, TangentSpace I (x k)} {t : ℕ → ℝ} {ν : ℝ}
    (hirgdr : IsIRGDrSeq I f R x g t ν) :
    ∀ k, (1 - ν) * ‖mgradient I f (x k)‖ ≤ ‖g k‖ ∧
      ‖g k‖ ≤ (1 + ν) * ‖mgradient I f (x k)‖ := by
  intro k
  have herr := hirgdr.error_le k
  have htri_hi : ‖g k‖ ≤ ‖g k - mgradient I f (x k)‖ + ‖mgradient I f (x k)‖ := by
    simpa only [sub_add_cancel] using norm_add_le (g k - mgradient I f (x k)) (mgradient I f (x k))
  have htri_lo : ‖mgradient I f (x k)‖ ≤ ‖g k - mgradient I f (x k)‖ + ‖g k‖ := by
    have h1 := norm_add_le (mgradient I f (x k) - g k) (g k)
    rw [sub_add_cancel, norm_sub_rev] at h1
    exact h1
  exact ⟨by linarith, by linarith⟩

/-- Sufficient decrease estimate for normalized-error `IRGDr`: for `ν ∈ [0, 1)` and stepsizes
eventually satisfying `t k ≤ (2 - 2 * ν - δ) / (L * (1 + ν) ^ 2)`, eventually
`f (x (k + 1)) ≤ f (x k) - (δ / 2) * t k * ‖grad f (x k)‖ ^ 2`. -/
theorem irgdr_descent
    {f : M → ℝ} {R : ∀ x : M, TangentSpace I x → M}
    {x : ℕ → M} {g : ∀ k, TangentSpace I (x k)} {t : ℕ → ℝ} {L ν δ : ℝ}
    (hdesc : HasRetractionDescent I f R L)
    (hirgdr : IsIRGDrSeq I f R x g t ν)
    (hν : ν ∈ Ico (0 : ℝ) 1)
    (ht_ub : ∀ᶠ k in atTop, t k ≤ (2 - 2 * ν - δ) / (L * (1 + ν) ^ 2)) :
    ∃ N : ℕ, ∀ k ≥ N,
      f (x (k + 1)) ≤ f (x k) - (δ / 2) * t k * ‖mgradient I f (x k)‖ ^ 2 := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 ht_ub
  refine ⟨N, fun k hk ↦ ?_⟩
  have hL : 0 < L := hdesc.L_pos
  have hden : 0 < L * (1 + ν) ^ 2 := mul_pos hL (sq_pos_of_pos (by linarith [hν.1]))
  have htk_nn : 0 ≤ t k := hirgdr.t_nonneg k
  have htk_le : L * t k * (1 + ν) ^ 2 ≤ 2 - 2 * ν - δ := by
    have hmul := (le_div_iff₀ hden).1 (hN k hk)
    linarith
  have hδ_le : δ ≤ 2 - 2 * ν - L * t k * (1 + ν) ^ 2 := by linarith
  have hdesc_k := hdesc.descent_le (x k) (-t k • g k)
  rw [← hirgdr.step_eq k] at hdesc_k
  have hinner_ge : (1 - ν) * ‖mgradient I f (x k)‖ ^ 2 ≤
      inner ℝ (mgradient I f (x k)) (g k) := by
    have heq : inner ℝ (mgradient I f (x k)) (g k) =
        inner ℝ (mgradient I f (x k)) (g k - mgradient I f (x k)) +
          ‖mgradient I f (x k)‖ ^ 2 := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
      ring
    have hcs : -‖mgradient I f (x k)‖ * ‖g k - mgradient I f (x k)‖ ≤
        inner ℝ (mgradient I f (x k)) (g k - mgradient I f (x k)) := by
      have h1 := neg_le_of_abs_le (abs_real_inner_le_norm (mgradient I f (x k))
        (g k - mgradient I f (x k)))
      linarith
    have hmul_err : ‖mgradient I f (x k)‖ * ‖g k - mgradient I f (x k)‖ ≤
        ν * ‖mgradient I f (x k)‖ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left (hirgdr.error_le k)
        (norm_nonneg (mgradient I f (x k)))
      linarith
    linarith
  have hinner_step : inner ℝ (mgradient I f (x k)) (-t k • g k) ≤
      -(t k * (1 - ν) * ‖mgradient I f (x k)‖ ^ 2) := by
    rw [inner_smul_right]
    have hmul := mul_le_mul_of_nonneg_left hinner_ge htk_nn
    linarith
  have hgk_sq : ‖-t k • g k‖ ^ 2 ≤ t k ^ 2 * (1 + ν) ^ 2 * ‖mgradient I f (x k)‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg htk_nn, mul_pow]
    have hgn : ‖g k‖ ^ 2 ≤ ((1 + ν) * ‖mgradient I f (x k)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (irgdr_norm_bounds hirgdr k).2 2
    have hmul := mul_le_mul_of_nonneg_left hgn (sq_nonneg (t k))
    linarith
  have hquad : (L / 2) * ‖-t k • g k‖ ^ 2 ≤
      (L / 2) * (t k ^ 2 * (1 + ν) ^ 2 * ‖mgradient I f (x k)‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hgk_sq (div_nonneg hL.le zero_le_two)
  have hcomb : f (x (k + 1)) ≤
      f (x k) - (t k / 2) * (2 - 2 * ν - L * t k * (1 + ν) ^ 2) *
        ‖mgradient I f (x k)‖ ^ 2 := by
    linarith
  have htail : (δ / 2) * t k * ‖mgradient I f (x k)‖ ^ 2 ≤
      (t k / 2) * (2 - 2 * ν - L * t k * (1 + ν) ^ 2) * ‖mgradient I f (x k)‖ ^ 2 := by
    have hnonneg : 0 ≤ (t k / 2) * ‖mgradient I f (x k)‖ ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hδ_le hnonneg
    linarith
  linarith

end NormAndDescent

/-! ### 2. Global convergence dichotomy -/

section GlobalConvergence

private lemma antitoneOn_Ici_of_succ_le {u : ℕ → ℝ} {N : ℕ}
    (hstep : ∀ k ≥ N, u (k + 1) ≤ u k) : AntitoneOn u (Ici N) := by
  intro a ha b hb hab
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab hb
  induction m with
  | zero => simp
  | succ m ih =>
    calc u (a + (m + 1)) = u (a + m + 1) := by rw [Nat.add_assoc]
      _ ≤ u (a + m) := hstep (a + m) (le_trans ha (Nat.le_add_right a m))
      _ ≤ u a := ih

private lemma dist_Ico_sum_le_mul_sq {u : ℕ → ℝ} {a : ℕ → ℝ} {N : ℕ} {c : ℝ}
    (hc : 0 < c) (hnn : ∀ k, 0 ≤ a k)
    (hstep : ∀ k ≥ N, u (k + 1) ≤ u k - c * a k) {m : ℝ} (hm : ∀ k, m ≤ u k) :
    Summable a := by
  have hsum_le : ∀ n : ℕ, ∑ k ∈ Finset.range n, a (N + k) ≤ (u N - m) / c := by
    intro n
    rw [le_div_iff₀ hc]
    have hmul : ∑ k ∈ Finset.range n, c * a (N + k) ≤ u N - u (N + n) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ← Nat.add_assoc]
        have hk := hstep (N + n) (Nat.le_add_right N n)
        linarith
    rw [← Finset.mul_sum] at hmul
    have hmn := hm (N + n)
    linarith
  have htail : Summable (fun k : ℕ ↦ a (N + k)) :=
    summable_of_sum_range_le (fun k ↦ hnn (N + k)) hsum_le
  exact (summable_nat_add_iff N).1 (by simpa [add_comm] using htail)

private lemma tendsto_atBot_of_not_bddBelow_antitoneOn {u : ℕ → ℝ} {N : ℕ}
    (hanti : AntitoneOn u (Ici N)) (hnot : ¬ BddBelow (Set.range u)) :
    Tendsto u atTop atBot := by
  rw [tendsto_atTop_atBot]
  intro b
  let m₀ : ℝ := ((Finset.range (N + 1)).image u).min' (by simp)
  have hm₀_le : ∀ k ≤ N, m₀ ≤ u k := fun k hk ↦
    Finset.min'_le _ _ (Finset.mem_image_of_mem u (Finset.mem_range.2 (Nat.lt_succ_of_le hk)))
  have hnot_lb : ¬ (min b m₀ ∈ lowerBounds (Set.range u)) := fun h ↦ hnot ⟨min b m₀, h⟩
  simp only [lowerBounds, Set.mem_ofPred_eq, Set.mem_range, forall_exists_index,
    forall_apply_eq_imp_iff, not_forall, not_le] at hnot_lb
  obtain ⟨k₀, hk₀⟩ := hnot_lb
  have hk₀_gt : N < k₀ := by
    by_contra hle
    have := hm₀_le k₀ (not_lt.1 hle)
    linarith [min_le_right b m₀]
  refine ⟨k₀, fun k hk ↦ ?_⟩
  have hk₀_mem : k₀ ∈ Ici N := hk₀_gt.le
  have hk_mem : k ∈ Ici N := hk₀_gt.le.trans hk
  exact (hanti hk₀_mem hk_mem hk).trans (hk₀.le.trans (min_le_left b m₀))

private lemma mapClusterPt_zero_of_summable_mul_sq_not_summable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {x : ℕ → M} (g : ∀ k, TangentSpace I (x k)) {t : ℕ → ℝ}
    (ht_nn : ∀ k, 0 ≤ t k) (ht_div : ¬ Summable t)
    (hsum : Summable (fun k ↦ t k * ‖g k‖ ^ 2)) :
    MapClusterPt (0 : ℝ) atTop (fun k ↦ ‖g k‖) := by
  rw [mapClusterPt_iff_frequently]
  intro U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  rw [Filter.frequently_atTop]
  intro K
  by_contra hnone
  push Not at hnone
  have hge : ∀ k ≥ K, ε ≤ ‖g k‖ := fun k hk ↦ by
    by_contra hlt
    push Not at hlt
    exact hnone k hk (hball (by
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]))
  have ht_shift : Summable (fun k : ℕ ↦ t (k + K)) := by
    refine Summable.of_nonneg_of_le (fun k ↦ ht_nn (k + K)) (fun k ↦ ?_)
      (((summable_nat_add_iff K).2 hsum).div_const (ε ^ 2))
    have hgk : ε ^ 2 ≤ ‖g (k + K)‖ ^ 2 :=
      pow_le_pow_left₀ hε.le (hge (k + K) (Nat.le_add_left K k)) 2
    rw [le_div_iff₀ (sq_pos_of_pos hε)]
    exact mul_le_mul_of_nonneg_left hgk (ht_nn (k + K))
  exact ht_div ((summable_nat_add_iff K).1 ht_shift)

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Global convergence dichotomy for `IRGDr`**: under `L`-retraction smoothness, retraction
distance bound `κ`, relative error `ν ∈ [0, 1)`, `¬ Summable t`, and
`t k ≤ (2 - 2 * ν - δ) / (L * (1 + ν) ^ 2)` eventually (`δ > 0`), either `f (x k) → -∞`, or:
(i) every cluster point of `x` is stationary (`grad f xbar = 0`);
(ii) if `xbar` is a cluster point of `x`, then `f (x k)` is eventually antitone and converges to
`f xbar`;
(iii) for any isometric vector transport `T` along `R` with `HasRetractionLipschitzGrad I f R T L`,
`‖grad f (x k)‖ → 0`. -/
theorem irgdr_convergence
    {f : M → ℝ} {R : ∀ x : M, TangentSpace I x → M}
    {x : ℕ → M} {g : ∀ k, TangentSpace I (x k)} {t : ℕ → ℝ} {L ν δ : ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 1 f)
    (hdesc : HasRetractionDescent I f R L)
    {κ : ℝ} (hdist : HasRetractionDistBound I M R κ)
    (hirgdr : IsIRGDrSeq I f R x g t ν)
    (hν : ν ∈ Ico (0 : ℝ) 1) (hδ : 0 < δ)
    (ht_div : ¬ Summable t)
    (ht_ub : ∀ᶠ k in atTop, t k ≤ (2 - 2 * ν - δ) / (L * (1 + ν) ^ 2)) :
    Tendsto (fun k ↦ f (x k)) atTop atBot ∨
      ((∀ xbar : M, MapClusterPt xbar atTop x → mgradient I f xbar = 0) ∧
       (∀ xbar : M, MapClusterPt xbar atTop x →
         (∃ N : ℕ, AntitoneOn (fun k ↦ f (x k)) (Ici N)) ∧
           Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f xbar))) ∧
       (∀ T : ∀ (y : M) (η : TangentSpace I y),
           TangentSpace I y →ₗ[ℝ] TangentSpace I (R y η),
         IsIsometricVectorTransport I M R T →
         HasRetractionLipschitzGrad I f R T L →
         Tendsto (fun k ↦ ‖mgradient I f (x k)‖) atTop (𝓝 0))) := by
  obtain ⟨N, hN⟩ := irgdr_descent hdesc hirgdr hν ht_ub
  have hanti : AntitoneOn (fun k ↦ f (x k)) (Ici N) :=
    antitoneOn_Ici_of_succ_le fun k hk ↦ by
      have h1 := hN k hk
      have hnn : 0 ≤ (δ / 2) * t k * ‖mgradient I f (x k)‖ ^ 2 :=
        mul_nonneg (mul_nonneg (div_nonneg hδ.le zero_le_two) (hirgdr.t_nonneg k)) (sq_nonneg _)
      linarith
  by_cases hbdd : BddBelow (Set.range (fun k ↦ f (x k)))
  · right
    obtain ⟨m, hm⟩ := hbdd
    have hm_all : ∀ k, m ≤ f (x k) := fun k ↦ hm ⟨k, rfl⟩
    have hgrad_sq_sum : Summable (fun k ↦ t k * ‖mgradient I f (x k)‖ ^ 2) :=
      dist_Ico_sum_le_mul_sq (half_pos hδ)
        (fun k ↦ mul_nonneg (hirgdr.t_nonneg k) (sq_nonneg _))
        (fun k hk ↦ by simpa only [mul_assoc] using hN k hk) hm_all
    have hg_sq_sum : Summable (fun k ↦ t k * ‖g k‖ ^ 2) := by
      refine Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (hirgdr.t_nonneg k) (sq_nonneg _)) (fun k ↦ ?_)
        (hgrad_sq_sum.mul_left ((1 + ν) ^ 2))
      have hgn : ‖g k‖ ^ 2 ≤ ((1 + ν) * ‖mgradient I f (x k)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (irgdr_norm_bounds hirgdr k).2 2
      have hmul := mul_le_mul_of_nonneg_left hgn (hirgdr.t_nonneg k)
      linarith
    have hdist_g_sum : Summable (fun k ↦ dist (x (k + 1)) (x k) * ‖g k‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg dist_nonneg (norm_nonneg _))
        (fun k ↦ ?_) (hg_sq_sum.mul_left κ)
      have hdk : dist (x (k + 1)) (x k) ≤ κ * (t k * ‖g k‖) := by
        have h1 := hdist.dist_le (x k) (-t k • g k)
        rw [← hirgdr.step_eq k, norm_smul, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg (hirgdr.t_nonneg k)] at h1
        exact h1
      have hmul := mul_le_mul_of_nonneg_right hdk (norm_nonneg (g k))
      linarith
    have h0_cl : MapClusterPt (0 : ℝ) atTop (fun k ↦ ‖g k‖) :=
      mapClusterPt_zero_of_summable_mul_sq_not_summable g hirgdr.t_nonneg ht_div hg_sq_sum
    let L_f : ℝ := ⨅ j : ℕ, f (x (N + j))
    have hu_anti : Antitone (fun j : ℕ ↦ f (x (N + j))) := fun i j hij ↦
      hanti (Nat.le_add_right N i) (Nat.le_add_right N j) (Nat.add_le_add_left hij N)
    have hbdd_u : BddBelow (Set.range (fun j : ℕ ↦ f (x (N + j)))) :=
      ⟨m, by rintro _ ⟨j, rfl⟩; exact hm_all (N + j)⟩
    have hf_lim : Tendsto (fun k ↦ f (x k)) atTop (𝓝 L_f) :=
      (tendsto_add_atTop_iff_nat N).1
        (by simpa only [add_comm] using tendsto_atTop_ciInf hu_anti hbdd_u)
    refine ⟨fun xbar hxbar ↦ ?_, fun xbar hxbar ↦ ?_, fun T hT hlip ↦ ?_⟩
    · obtain ⟨φ, _, hφ_x, hφ_g⟩ :=
        exists_subseq_tendsto_and_norm_zero hdist_g_sum hxbar h0_cl
      have h1ν : 0 < 1 - ν := sub_pos.2 hν.2
      have hφ_grad : Tendsto (fun n ↦ ‖mgradient I f (x (φ n))‖) atTop (𝓝 0) := by
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
          (by simpa using hφ_g.div_const (1 - ν))
        rw [le_div_iff₀ h1ν, mul_comm]
        exact (irgdr_norm_bounds hirgdr (φ n)).1
      have hcont_grad : Tendsto (fun n ↦ ‖mgradient I f (x (φ n))‖) atTop
          (𝓝 ‖mgradient I f xbar‖) :=
        ((TauCeti.Manifold.continuous_norm_mgradient hf).continuousAt.tendsto).comp hφ_x
      exact norm_eq_zero.1 (tendsto_nhds_unique hcont_grad hφ_grad)
    · refine ⟨⟨N, hanti⟩, ?_⟩
      have hcl_f : MapClusterPt (f xbar) atTop (fun k ↦ f (x k)) :=
        ClusterPt.map hxbar hf.continuous.continuousAt tendsto_map
      have heq : L_f = f xbar := (eq_of_nhds_neBot (ClusterPt.mono hcl_f hf_lim)).symm
      rwa [← heq]
    · have hL : 0 < L := hdesc.L_pos
      have h1ν : 0 < 1 + ν := by linarith [hν.1]
      have hβ_bdd : BddAbove (Set.range (fun k ↦ L * t k * (1 + ν))) := by
        obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 ht_ub
        let T_ub : ℝ := (2 - 2 * ν - δ) / (L * (1 + ν) ^ 2)
        let M_t : ℝ := max T_ub
          (((Finset.range (N₁ + 1)).image t).max' (by simp))
        refine ⟨L * M_t * (1 + ν), ?_⟩
        rintro _ ⟨k, rfl⟩
        have htk_le : t k ≤ M_t := by
          rcases le_or_gt N₁ k with hk | hk
          · exact (hN₁ k hk).trans (le_max_left _ _)
          · exact (Finset.le_max' _ _ (Finset.mem_image_of_mem t
              (Finset.mem_range.2 (Nat.lt_succ_of_le hk.le)))).trans (le_max_right _ _)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htk_le hL.le) h1ν.le
      have hβ_div : ¬ Summable (fun k ↦ L * t k * (1 + ν)) := by
        intro hs
        have h1 : Summable (fun k ↦ (L * (1 + ν))⁻¹ * (L * t k * (1 + ν))) :=
          hs.mul_left _
        have heq : (fun k ↦ (L * (1 + ν))⁻¹ * (L * t k * (1 + ν))) = t := by
          ext k
          have hne : L * (1 + ν) ≠ 0 := (mul_pos hL h1ν).ne'
          field_simp [hne]
        rw [heq] at h1
        exact ht_div h1
      refine tendsto_zero_of_three_sequences (fun _ ↦ norm_nonneg _)
        (fun k ↦ mul_nonneg (mul_nonneg hL.le (hirgdr.t_nonneg k)) h1ν.le)
        (fun _ ↦ le_rfl) (Eventually.of_forall fun k ↦ ?_) hβ_bdd hβ_div
        summable_zero ?_
      · obtain ⟨v, hv_norm, hv_lip⟩ : ∃ v : TangentSpace I (x (k + 1)),
            ‖v‖ = ‖mgradient I f (x k)‖ ∧
              ‖mgradient I f (x (k + 1)) - v‖ ≤ L * ‖-t k • g k‖ := by
          rw [hirgdr.step_eq k]
          exact ⟨_, hT.norm_map _ _ _, hlip.norm_sub_le _ _⟩
        have htri : ‖mgradient I f (x (k + 1))‖ - ‖mgradient I f (x k)‖ ≤
            ‖mgradient I f (x (k + 1)) - v‖ := by
          rw [← hv_norm]
          exact norm_sub_norm_le _ _
        have hstep_lip : ‖mgradient I f (x (k + 1)) - v‖ ≤ L * t k * ‖g k‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_neg,
            abs_of_nonneg (hirgdr.t_nonneg k)] at hv_lip
          linarith
        have hnorm_g : L * t k * ‖g k‖ ≤
            (L * t k * (1 + ν)) * ‖mgradient I f (x k)‖ := by
          have h1 := mul_le_mul_of_nonneg_left (irgdr_norm_bounds hirgdr k).2
            (mul_nonneg hL.le (hirgdr.t_nonneg k))
          linarith
        linarith
      · have heq : (fun k ↦ L * t k * (1 + ν) * ‖mgradient I f (x k)‖ ^ 2) =
            fun k ↦ (L * (1 + ν)) * (t k * ‖mgradient I f (x k)‖ ^ 2) := by
          ext k; ring
        rw [heq]
        exact hgrad_sq_sum.mul_left _
  · exact Or.inl (tendsto_atBot_of_not_bddBelow_antitoneOn hanti hbdd)

/-- Bounded-below specialization of `irgdr_convergence`. -/
theorem irgdr_convergence_of_bddBelow
    {f : M → ℝ} {R : ∀ x : M, TangentSpace I x → M}
    {x : ℕ → M} {g : ∀ k, TangentSpace I (x k)} {t : ℕ → ℝ} {L ν δ : ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 1 f)
    (hdesc : HasRetractionDescent I f R L)
    {κ : ℝ} (hdist : HasRetractionDistBound I M R κ)
    (hirgdr : IsIRGDrSeq I f R x g t ν)
    (hν : ν ∈ Ico (0 : ℝ) 1) (hδ : 0 < δ)
    (hbdd : BddBelow (Set.range (fun k ↦ f (x k))))
    (ht_div : ¬ Summable t)
    (ht_ub : ∀ᶠ k in atTop, t k ≤ (2 - 2 * ν - δ) / (L * (1 + ν) ^ 2)) :
    (∀ xbar : M, MapClusterPt xbar atTop x → mgradient I f xbar = 0) ∧
    (∀ xbar : M, MapClusterPt xbar atTop x →
      (∃ N : ℕ, AntitoneOn (fun k ↦ f (x k)) (Ici N)) ∧
        Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f xbar))) ∧
    (∀ T : ∀ (y : M) (η : TangentSpace I y),
        TangentSpace I y →ₗ[ℝ] TangentSpace I (R y η),
      IsIsometricVectorTransport I M R T →
      HasRetractionLipschitzGrad I f R T L →
      Tendsto (fun k ↦ ‖mgradient I f (x k)‖) atTop (𝓝 0)) := by
  rcases irgdr_convergence hf hdesc hdist hirgdr hν hδ ht_div ht_ub with hbot | hconv
  · exfalso
    obtain ⟨m, hm⟩ := hbdd
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hbot (Iic_mem_atBot (m - 1)))
    have hm_le : m ≤ f (x N₀) := hm ⟨N₀, rfl⟩
    have hle : f (x N₀) ≤ m - 1 := Set.mem_Iic.1 (hN₀ N₀ le_rfl)
    linarith
  · exact hconv

end GlobalConvergence

/-! ### 3. KL iterate convergence and convergence rates -/

section KLConvergenceAndRates

private lemma not_summable_of_eventually_pos_le {t : ℕ → ℝ}
    (ht_lb : ∃ tbar > (0 : ℝ), ∀ᶠ k in atTop, tbar ≤ t k) : ¬ Summable t := by
  rintro hsum
  obtain ⟨tbar, htbar, hev⟩ := ht_lb
  obtain ⟨k, hk_lt, hk_ge⟩ :=
    ((hsum.tendsto_atTop_zero.eventually (gt_mem_nhds htbar)).and hev).exists
  linarith

private lemma not_tendsto_atBot_of_mapClusterPt_continuous {M : Type*} [TopologicalSpace M]
    {f : M → ℝ} {x : ℕ → M} {xbar : M}
    (hf : Continuous f) (hxbar : MapClusterPt xbar atTop x) :
    ¬ Tendsto (fun k ↦ f (x k)) atTop atBot := by
  intro hbot
  have hfreq : ∃ᶠ k in atTop, f xbar - 1 < f (x k) :=
    hxbar.frequently (hf.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (sub_one_lt (f xbar))))
  have hev : ∀ᶠ k in atTop, f (x k) ≤ f xbar - 1 := hbot (Iic_mem_atBot (f xbar - 1))
  obtain ⟨k, hk1, hk2⟩ := (hfreq.and_eventually hev).exists
  linarith

private lemma dist_le_sum_Ico_step {M : Type*} [PseudoMetricSpace M]
    (x : ℕ → M) {p q : ℕ} (hpq : p ≤ q) :
    dist (x p) (x q) ≤ ∑ i ∈ Finset.Ico p q, dist (x (i + 1)) (x i) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpq
  clear hpq
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right p d)]
    exact (dist_triangle (x p) (x (p + d)) (x (p + d + 1))).trans
      (add_le_add ih (le_of_eq (dist_comm _ _)))

private lemma am_gm_sq_le_mul {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a ^ 2 ≤ b * c) : 2 * a ≤ b + c := by
  have hsq : (2 * a) ^ 2 ≤ (b + c) ^ 2 := by
    nlinarith [sq_nonneg (b - c)]
  exact (sq_le_sq₀ (by positivity) (by positivity)).1 hsq

private lemma sum_Ico_pred_sub {s : ℕ → ℝ} {l m : ℕ} (hlm : l + 1 ≤ m) :
    ∑ i ∈ Finset.Ico (l + 1) m, (s (i - 1) - s i) = s l - s (m - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlm
  clear hlm
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right (l + 1) d), ih]
    simp only [Nat.add_sub_cancel]
    ring

private lemma sum_Ico_sub_succ_real {s : ℕ → ℝ} {p q : ℕ} (hpq : p ≤ q) :
    ∑ i ∈ Finset.Ico p q, (s i - s (i + 1)) = s p - s q := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpq
  clear hpq
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right p d), ih]
    ring

private lemma poly_tail_bound_of_succ_rpow_le {Δ : ℕ → ℝ} {α C : ℝ} {N : ℕ}
    (hα : 1 < α) (hC : 0 < C)
    (hΔ_nn : ∀ k ≥ N, 0 ≤ Δ k) (hΔ_anti : ∀ k ≥ N, Δ (k + 1) ≤ Δ k)
    (hstep : ∀ k ≥ N, Δ (k + 1) ^ α ≤ C * (Δ k - Δ (k + 1))) :
    ∃ C_poly > (0 : ℝ), ∀ k ≥ max (2 * N) 1,
      Δ k ≤ C_poly * (k : ℝ) ^ (-(1 / (α - 1))) := by
  have hα1_pos : 0 < α - 1 := sub_pos.2 hα
  have hα_pos : 0 < α := zero_lt_one.trans hα
  rcases eq_or_lt_of_le (hΔ_nn N le_rfl) with hΔN0 | hΔN_pos
  · refine ⟨1, zero_lt_one, fun k hk ↦ ?_⟩
    have hkN : N ≤ k := by omega
    have hΔk0 : Δ k = 0 :=
      le_antisymm (hΔN0 ▸ antitoneOn_Ici_of_succ_le hΔ_anti (mem_Ici.2 le_rfl) hkN hkN)
        (hΔ_nn k hkN)
    rw [hΔk0]
    exact mul_nonneg zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg k) _)
  · let μ₁ : ℝ := (α - 1) / (2 ^ α * C)
    let μ₂ : ℝ := (2 ^ (α - 1) - 1) * Δ N ^ (1 - α)
    have hμ₁_pos : 0 < μ₁ := div_pos hα1_pos (mul_pos (Real.rpow_pos_of_pos zero_lt_two α) hC)
    have h2_gt : (1 : ℝ) < (2 : ℝ) ^ (α - 1) := Real.one_lt_rpow one_lt_two hα1_pos
    have hμ₂_pos : 0 < μ₂ :=
      mul_pos (sub_pos.2 h2_gt) (Real.rpow_pos_of_pos hΔN_pos (1 - α))
    let μ : ℝ := min μ₁ μ₂
    have hμ_pos : 0 < μ := lt_min hμ₁_pos hμ₂_pos
    let c₀ : ℝ := μ / 2
    have hc₀_pos : 0 < c₀ := half_pos hμ_pos
    refine ⟨c₀ ^ (-(1 / (α - 1))), Real.rpow_pos_of_pos hc₀_pos _, fun k hk ↦ ?_⟩
    have hkN : N ≤ k := by omega
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
    rcases eq_or_lt_of_le (hΔ_nn k hkN) with hΔk0 | hΔk_pos
    · rw [← hΔk0]
      exact mul_nonneg (Real.rpow_nonneg hc₀_pos.le _) (Real.rpow_nonneg hk_pos.le _)
    · have hpos_range : ∀ j, N ≤ j → j ≤ k → 0 < Δ j := fun j hjN hjk ↦
        hΔk_pos.trans_le (antitoneOn_Ici_of_succ_le hΔ_anti hjN (hjN.trans hjk) hjk)
      have hgap : ∀ j ∈ Finset.Ico N k, μ ≤ Δ (j + 1) ^ (1 - α) - Δ j ^ (1 - α) := by
        intro j hj
        rw [Finset.mem_Ico] at hj
        have hj_pos : 0 < Δ j := hpos_range j hj.1 hj.2.le
        have hj1_pos : 0 < Δ (j + 1) := hpos_range (j + 1) (hj.1.trans (Nat.le_succ j)) hj.2
        have hj_step := hstep j hj.1
        have hj_lt : Δ (j + 1) < Δ j := by
          rcases eq_or_lt_of_le (hΔ_anti j hj.1) with heq | hlt
          · exfalso
            have hp : 0 < Δ (j + 1) ^ α := Real.rpow_pos_of_pos hj1_pos α
            rw [heq, sub_self, mul_zero] at hj_step
            rw [heq] at hp
            linarith
          · exact hlt
        rcases le_or_gt (Δ j) (2 * Δ (j + 1)) with hratio | hratio
        · have hdiff_cont :
              ContinuousOn (fun t : ℝ ↦ t ^ (1 - α)) (Icc (Δ (j + 1)) (Δ j)) :=
            fun t ht ↦ (Real.continuousAt_rpow_const t (1 - α)
              (Or.inl (hj1_pos.trans_le ht.1).ne')).continuousWithinAt
          have hderiv : ∀ t ∈ Ioo (Δ (j + 1)) (Δ j),
              HasDerivAt (fun s : ℝ ↦ s ^ (1 - α)) ((1 - α) * t ^ (-α)) t := fun t ht ↦ by
            have hd := Real.hasDerivAt_rpow_const (x := t) (p := 1 - α)
              (Or.inl (hj1_pos.trans ht.1).ne')
            simpa [show (1 - α) - 1 = -α by ring] using hd
          obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (1 - α))
            (fun t ↦ (1 - α) * t ^ (-α)) hj_lt hdiff_cont hderiv
          have hc_pos : 0 < c := hj1_pos.trans hc_mem.1
          have hdiff_pos : 0 < Δ j - Δ (j + 1) := sub_pos.2 hj_lt
          have hmvt : Δ (j + 1) ^ (1 - α) - Δ j ^ (1 - α) =
              (α - 1) * c ^ (-α) * (Δ j - Δ (j + 1)) := by
            rw [eq_div_iff hdiff_pos.ne'] at hc_eq
            linarith
          have hc_le : c ^ α ≤ 2 ^ α * Δ (j + 1) ^ α := by
            rw [← Real.mul_rpow zero_le_two hj1_pos.le]
            exact Real.rpow_le_rpow hc_pos.le (hc_mem.2.le.trans hratio) hα_pos.le
          have hc_pow : (2 ^ α * Δ (j + 1) ^ α)⁻¹ ≤ c ^ (-α) := by
            rw [Real.rpow_neg hc_pos.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hc_pos α) hc_le
          have hj_div : C⁻¹ ≤ (Δ (j + 1) ^ α)⁻¹ * (Δ j - Δ (j + 1)) := by
            rw [inv_mul_eq_div, le_div_iff₀ (Real.rpow_pos_of_pos hj1_pos α)]
            calc C⁻¹ * Δ (j + 1) ^ α ≤ C⁻¹ * (C * (Δ j - Δ (j + 1))) :=
                  mul_le_mul_of_nonneg_left hj_step (inv_pos.2 hC).le
              _ = Δ j - Δ (j + 1) := by
                  rw [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul]
          have hμ₁_le : μ₁ ≤ Δ (j + 1) ^ (1 - α) - Δ j ^ (1 - α) := by
            rw [hmvt]
            have h1 : μ₁ ≤ (α - 1) * (2 ^ α * Δ (j + 1) ^ α)⁻¹ * (Δ j - Δ (j + 1)) := by
              rw [mul_inv, ← mul_assoc]
              calc μ₁ = (α - 1) * (2 ^ α)⁻¹ * C⁻¹ := by
                    dsimp [μ₁]; rw [div_eq_mul_inv, mul_inv, mul_assoc]
                _ ≤ (α - 1) * (2 ^ α)⁻¹ * ((Δ (j + 1) ^ α)⁻¹ * (Δ j - Δ (j + 1))) :=
                    mul_le_mul_of_nonneg_left hj_div
                      (mul_nonneg hα1_pos.le (inv_nonneg.2 (Real.rpow_pos_of_pos zero_lt_two α).le))
                _ = (α - 1) * (2 ^ α)⁻¹ * (Δ (j + 1) ^ α)⁻¹ * (Δ j - Δ (j + 1)) := by ring
            exact h1.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hc_pow hα1_pos.le) hdiff_pos.le)
          exact (min_le_left μ₁ μ₂).trans hμ₁_le
        · have hhalf : Δ (j + 1) ≤ Δ j / 2 := by linarith
          have hrpow_half : (Δ j / 2) ^ (1 - α) ≤ Δ (j + 1) ^ (1 - α) :=
            Real.rpow_le_rpow_of_nonpos hj1_pos hhalf (by linarith)
          have hsplit_half : (Δ j / 2) ^ (1 - α) = 2 ^ (α - 1) * Δ j ^ (1 - α) := by
            rw [div_eq_mul_inv, Real.mul_rpow hj_pos.le (by positivity),
              Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_sub, mul_comm]
          have hj_le_N : Δ N ^ (1 - α) ≤ Δ j ^ (1 - α) :=
            Real.rpow_le_rpow_of_nonpos hj_pos
              (antitoneOn_Ici_of_succ_le hΔ_anti (mem_Ici.2 le_rfl) hj.1 hj.1) (by linarith)
          have hμ₂_le : μ₂ ≤ Δ (j + 1) ^ (1 - α) - Δ j ^ (1 - α) := by
            dsimp [μ₂]
            nlinarith [sub_pos.2 h2_gt]
          exact (min_le_right μ₁ μ₂).trans hμ₂_le
      have hsum : ((k - N : ℕ) : ℝ) * μ ≤ Δ k ^ (1 - α) - Δ N ^ (1 - α) := by
        have h1 : ∑ _j ∈ Finset.Ico N k, μ ≤
            ∑ j ∈ Finset.Ico N k, (Δ (j + 1) ^ (1 - α) - Δ j ^ (1 - α)) :=
          Finset.sum_le_sum hgap
        have htele : ∑ j ∈ Finset.Ico N k, (Δ (j + 1) ^ (1 - α) - Δ j ^ (1 - α)) =
            Δ k ^ (1 - α) - Δ N ^ (1 - α) := by
          have h2 := sum_Ico_sub_succ_real (s := fun j ↦ -Δ j ^ (1 - α)) hkN
          simpa [sub_eq_add_neg, add_comm] using h2
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, htele] at h1
        exact h1
      have hΔN_pow_pos : 0 < Δ N ^ (1 - α) := Real.rpow_pos_of_pos hΔN_pos (1 - α)
      have hkN_half : (k : ℝ) / 2 ≤ ((k - N : ℕ) : ℝ) := by
        rw [Nat.cast_sub hkN]
        have h2N : 2 * (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_max_left (2 * N) 1).trans hk
        linarith
      have hlower : c₀ * (k : ℝ) ≤ Δ k ^ (1 - α) := by
        calc c₀ * (k : ℝ) = ((k : ℝ) / 2) * μ := by dsimp [c₀]; ring
          _ ≤ ((k - N : ℕ) : ℝ) * μ := mul_le_mul_of_nonneg_right hkN_half hμ_pos.le
          _ ≤ Δ k ^ (1 - α) - Δ N ^ (1 - α) := hsum
          _ ≤ Δ k ^ (1 - α) := by linarith
      have hinv_le : Δ k ^ (α - 1) ≤ (c₀ * (k : ℝ))⁻¹ := by
        have hck_pos : 0 < c₀ * (k : ℝ) := mul_pos hc₀_pos hk_pos
        have hneg_eq : 1 - α = -(α - 1) := by ring
        rw [hneg_eq, Real.rpow_neg hΔk_pos.le] at hlower
        exact (le_inv_comm₀ (Real.rpow_pos_of_pos hΔk_pos (α - 1)) hck_pos).2 hlower
      have hrpow_le := Real.rpow_le_rpow (Real.rpow_pos_of_pos hΔk_pos (α - 1)).le hinv_le
        (one_div_pos.2 hα1_pos).le
      have hlhs : (Δ k ^ (α - 1)) ^ (1 / (α - 1)) = Δ k := by
        rw [← Real.rpow_mul hΔk_pos.le, mul_one_div_cancel hα1_pos.ne', Real.rpow_one]
      have hrhs : ((c₀ * (k : ℝ))⁻¹) ^ (1 / (α - 1)) =
          c₀ ^ (-(1 / (α - 1))) * (k : ℝ) ^ (-(1 / (α - 1))) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_mul (mul_pos hc₀_pos hk_pos).le, neg_one_mul,
          Real.mul_rpow hc₀_pos.le hk_pos.le]
      rwa [hlhs, hrhs] at hrpow_le

private lemma strict_geom_all_nat_of_tail {M : Type*} [PseudoMetricSpace M]
    {x : ℕ → M} {xbar : M} {Q C₀ : ℝ} {k₀ : ℕ}
    (hQ : Q ∈ Ioo (0 : ℝ) 1) (hC₀ : 0 < C₀)
    (htail : ∀ k ≥ k₀, dist (x k) xbar ≤ C₀ * Q ^ k) :
    ∃ C_r > (0 : ℝ), ∀ k : ℕ, dist (x k) xbar < C_r * Q ^ k := by
  let S : ℝ := ∑ j ∈ Finset.range k₀, dist (x j) xbar / Q ^ j
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun j _ ↦
    div_nonneg dist_nonneg (pow_pos hQ.1 j).le
  let C_r : ℝ := 1 + max C₀ S
  have hCr_pos : 0 < C_r := by positivity
  refine ⟨C_r, hCr_pos, fun k ↦ ?_⟩
  have hQk_pos : 0 < Q ^ k := pow_pos hQ.1 k
  rcases lt_or_ge k k₀ with hk | hk
  · have hsingle : dist (x k) xbar / Q ^ k ≤ S :=
      Finset.single_le_sum (fun j _ ↦ div_nonneg dist_nonneg (pow_pos hQ.1 j).le)
        (Finset.mem_range.2 hk)
    have hlt : dist (x k) xbar / Q ^ k < C_r := by
      dsimp only [C_r]
      linarith [le_max_right C₀ S]
    exact (div_lt_iff₀ hQk_pos).1 hlt
  · have hlt : C₀ < C_r := by dsimp only [C_r]; linarith [le_max_left C₀ S]
    exact (htail k hk).trans_lt (mul_lt_mul_of_pos_right hlt hQk_pos)

private lemma strict_rpow_all_pos_of_tail {M : Type*} [PseudoMetricSpace M]
    {x : ℕ → M} {xbar : M} {p C₀ : ℝ} {k₀ : ℕ}
    (hC₀ : 0 < C₀) (htail : ∀ k ≥ k₀, 1 ≤ k → dist (x k) xbar ≤ C₀ * (k : ℝ) ^ p) :
    ∃ C_sharp > (0 : ℝ), ∀ k : ℕ, 1 ≤ k → dist (x k) xbar < C_sharp * (k : ℝ) ^ p := by
  let S : ℝ := ∑ j ∈ Finset.Ico 1 k₀, dist (x j) xbar / (j : ℝ) ^ p
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun j hj ↦ by
    have hj1 : 1 ≤ j := (Finset.mem_Ico.1 hj).1
    exact div_nonneg dist_nonneg (Real.rpow_pos_of_pos (Nat.cast_pos.2 hj1) p).le
  let C_sharp : ℝ := 1 + max C₀ S
  have hCs_pos : 0 < C_sharp := by positivity
  refine ⟨C_sharp, hCs_pos, fun k hk1 ↦ ?_⟩
  have hkp_pos : 0 < (k : ℝ) ^ p := Real.rpow_pos_of_pos (Nat.cast_pos.2 hk1) p
  rcases lt_or_ge k k₀ with hk | hk
  · have hsingle : dist (x k) xbar / (k : ℝ) ^ p ≤ S :=
      Finset.single_le_sum (fun j hj ↦ div_nonneg dist_nonneg
        (Real.rpow_pos_of_pos (Nat.cast_pos.2 (Finset.mem_Ico.1 hj).1) p).le)
        (Finset.mem_Ico.2 ⟨hk1, hk⟩)
    have hlt : dist (x k) xbar / (k : ℝ) ^ p < C_sharp := by
      dsimp only [C_sharp]
      linarith [le_max_right C₀ S]
    exact (div_lt_iff₀ hkp_pos).1 hlt
  · have hlt : C₀ < C_sharp := by dsimp only [C_sharp]; linarith [le_max_left C₀ S]
    exact (htail k hk hk1).trans_lt (mul_lt_mul_of_pos_right hlt hkp_pos)

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private lemma irgdr_kl_core
    {f : M → ℝ} {R : ∀ x : M, TangentSpace I x → M}
    {x : ℕ → M} {g : ∀ k, TangentSpace I (x k)} {t : ℕ → ℝ} {L ν δ : ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 1 f)
    (hdesc : HasRetractionDescent I f R L)
    {T : ∀ (y : M) (η : TangentSpace I y), TangentSpace I y →ₗ[ℝ] TangentSpace I (R y η)}
    (hT : IsIsometricVectorTransport I M R T)
    (hlip : HasRetractionLipschitzGrad I f R T L)
    {κ : ℝ} (hdist : HasRetractionDistBound I M R κ)
    (hirgdr : IsIRGDrSeq I f R x g t ν)
    (hν : ν ∈ Ico (0 : ℝ) 1) (hδ : 0 < δ)
    (ht_ub : ∀ᶠ k in atTop, t k ≤ (2 - 2 * ν - δ) / (L * (1 + ν) ^ 2))
    (ht_lb : ∃ tbar > (0 : ℝ), ∀ᶠ k in atTop, tbar ≤ t k)
    {xbar : M} {U : Set M} {δ_kl : ℝ} {φ : ℝ → ℝ}
    (hxbar_cl : MapClusterPt xbar atTop x)
    (hrkl : HasRKLAt I f xbar U δ_kl φ) :
    Tendsto x atTop (𝓝 xbar) ∧ mgradient I f xbar = 0 ∧
      ((∃ k₀ : ℕ, ∀ k ≥ k₀, x k = xbar) ∨
       ∃ (N l : ℕ) (L_tilde M' : ℝ), 0 < L_tilde ∧ 0 < M' ∧ N ≤ l ∧
         (∀ k ≥ N, f xbar < f (x k) ∧ f (x (k + 1)) ≤ f (x k)) ∧
         Tendsto (fun k ↦ ‖mgradient I f (x k)‖) atTop (𝓝 0) ∧
         Summable (fun k ↦ t k * ‖g k‖) ∧
         ∀ k ≥ l + 1, x k ∈ U ∧ f (x k) - f xbar ∈ Ioo 0 δ_kl ∧
           ‖mgradient I f (x k)‖ ≤ L_tilde * (t (k - 1) * ‖g (k - 1)‖) ∧
           tailSum (fun i ↦ t i * ‖g i‖) k ≤
             t (k - 1) * ‖g (k - 1)‖ + M' * φ (f (x k) - f xbar) ∧
           dist (x k) xbar ≤ κ * tailSum (fun i ↦ t i * ‖g i‖) k) := by
  have ht_div : ¬ Summable t := not_summable_of_eventually_pos_le ht_lb
  have hconv := (irgdr_convergence hf hdesc hdist hirgdr hν hδ ht_div ht_ub).resolve_left
    (not_tendsto_atBot_of_mapClusterPt_continuous hf.continuous hxbar_cl)
  have hxbar_stat : mgradient I f xbar = 0 := hconv.1 xbar hxbar_cl
  obtain ⟨⟨N_anti, hanti⟩, hf_lim⟩ := hconv.2.1 xbar hxbar_cl
  have hgrad_lim : Tendsto (fun k ↦ ‖mgradient I f (x k)‖) atTop (𝓝 0) :=
    hconv.2.2 T hT hlip
  obtain ⟨N_desc, hdesc_k⟩ := irgdr_descent hdesc hirgdr hν ht_ub
  obtain ⟨N_ub, hN_ub⟩ := eventually_atTop.1 ht_ub
  obtain ⟨tbar, htbar_pos, htbar_ev⟩ := ht_lb
  obtain ⟨N_lb, hN_lb⟩ := eventually_atTop.1 htbar_ev
  let N : ℕ := max (max N_anti N_desc) (max N_ub N_lb)
  have hN_anti : N_anti ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
  have hN_desc : N_desc ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
  have hN_ub_le : N_ub ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
  have hN_lb_le : N_lb ≤ N := le_trans (le_max_right _ _) (le_max_right _ _)
  have hanti_N : AntitoneOn (fun k ↦ f (x k)) (Ici N) := hanti.mono (Ici_subset_Ici.2 hN_anti)
  have hf_ge : ∀ k ≥ N, f xbar ≤ f (x k) := by
    intro k hk
    refine le_of_tendsto hf_lim (eventually_atTop.2 ⟨k, fun m hm ↦ ?_⟩)
    exact hanti_N hk (hk.trans hm) hm
  by_cases hhit : ∃ k₀ ≥ N, f (x k₀) = f xbar
  · obtain ⟨k₀, hk₀N, hk₀_eq⟩ := hhit
    have hfx_eq : ∀ k ≥ k₀, f (x k) = f xbar := fun k hk ↦
      le_antisymm (hk₀_eq ▸ hanti_N hk₀N (hk₀N.trans hk) hk) (hf_ge k (hk₀N.trans hk))
    have hx_const : ∀ k ≥ k₀, x k = x k₀ := by
      intro k hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      clear hk
      induction m with
      | zero => rfl
      | succ m ih =>
        have hkm : k₀ + m ≥ N := hk₀N.trans (Nat.le_add_right k₀ m)
        have hkm_ge : k₀ + m ≥ k₀ := Nat.le_add_right k₀ m
        have hd := hdesc_k (k₀ + m) (hN_desc.trans hkm)
        rw [hfx_eq (k₀ + m) hkm_ge, hfx_eq (k₀ + m + 1) (by omega)] at hd
        have htk_pos : 0 < t (k₀ + m) := htbar_pos.trans_le (hN_lb (k₀ + m) (hN_lb_le.trans hkm))
        have hgrad_sq0 : ‖mgradient I f (x (k₀ + m))‖ ^ 2 ≤ 0 := by
          nlinarith [mul_pos (half_pos hδ) htk_pos, sq_nonneg ‖mgradient I f (x (k₀ + m))‖]
        have hgrad0 : ‖mgradient I f (x (k₀ + m))‖ = 0 :=
          sq_eq_zero_iff.1 (le_antisymm hgrad_sq0 (sq_nonneg _))
        have hg_le := (irgdr_norm_bounds hirgdr (k₀ + m)).2
        rw [hgrad0, mul_zero] at hg_le
        have hg0 : g (k₀ + m) = 0 := norm_eq_zero.1 (le_antisymm hg_le (norm_nonneg _))
        have hstep_d := hdist.dist_le (x (k₀ + m)) (-t (k₀ + m) • g (k₀ + m))
        rw [← hirgdr.step_eq (k₀ + m), hg0, smul_zero, norm_zero, mul_zero] at hstep_d
        have hstep_eq : x (k₀ + m + 1) = x (k₀ + m) :=
          dist_eq_zero.1 (le_antisymm hstep_d dist_nonneg)
        rw [← Nat.add_assoc, hstep_eq, ih]
    have hx_tend : Tendsto x atTop (𝓝 (x k₀)) :=
      tendsto_const_nhds.congr' ((eventually_ge_atTop k₀).mono fun k hk ↦ (hx_const k hk).symm)
    have hxk0_eq : x k₀ = xbar := (eq_of_nhds_neBot (ClusterPt.mono hxbar_cl hx_tend)).symm
    have hx_eq_xbar : ∀ k ≥ k₀, x k = xbar := fun k hk ↦ (hx_const k hk).trans hxk0_eq
    have hx_tend_bar : Tendsto x atTop (𝓝 xbar) := hxk0_eq ▸ hx_tend
    exact ⟨hx_tend_bar, hxbar_stat, Or.inl ⟨k₀, hx_eq_xbar⟩⟩
  · push Not at hhit
    have hf_gt : ∀ k ≥ N, f xbar < f (x k) := fun k hk ↦
      lt_of_le_of_ne (hf_ge k hk) (Ne.symm (hhit k hk))
    let T_max : ℝ := (2 - 2 * ν - δ) / (L * (1 + ν) ^ 2)
    have hT_max_pos : 0 < T_max :=
      htbar_pos.trans_le ((hN_lb N hN_lb_le).trans (hN_ub N hN_ub_le))
    have h1ν_pos : 0 < 1 - ν := sub_pos.2 hν.2
    have hL_pos : 0 < L := hdesc.L_pos
    let L_tilde : ℝ := 1 / ((1 - ν) * tbar) + L
    have hLt_pos : 0 < L_tilde := add_pos (div_pos one_pos (mul_pos h1ν_pos htbar_pos)) hL_pos
    let M_c : ℝ := 2 * (1 + ν) ^ 2 * L_tilde / δ
    have hMc_pos : 0 < M_c :=
      div_pos (mul_pos (mul_pos two_pos (sq_pos_of_pos (by linarith [hν.1]))) hLt_pos) hδ
    let M' : ℝ := T_max * M_c
    have hM'_pos : 0 < M' := mul_pos hT_max_pos hMc_pos
    let s : ℕ → ℝ := fun i ↦ t i * ‖g i‖
    let e : ℕ → ℝ := fun i ↦ f (x i) - f xbar
    have hs_nn : ∀ i, 0 ≤ s i := fun i ↦ mul_nonneg (hirgdr.t_nonneg i) (norm_nonneg _)
    have hstep_dist : ∀ i, dist (x (i + 1)) (x i) ≤ κ * s i := fun i ↦ by
      have h1 := hdist.dist_le (x i) (-t i • g i)
      rw [← hirgdr.step_eq i, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (hirgdr.t_nonneg i)] at h1
      exact h1
    have he_pos : ∀ i ≥ N, 0 < e i := fun i hi ↦ sub_pos.2 (hf_gt i hi)
    have he_anti : AntitoneOn e (Ici N) := fun i hi j hj hij ↦
      sub_le_sub_right (hanti_N hi hj hij) (f xbar)
    have hrec_grad : ∀ k ≥ N + 1,
        ‖mgradient I f (x k)‖ ≤ L_tilde * s (k - 1) := by
      intro k hk
      have hk1 : k = (k - 1) + 1 := by omega
      have hkp : N ≤ k - 1 := by omega
      obtain ⟨v, hv_norm, hv_lip⟩ : ∃ v : TangentSpace I (x k),
          ‖v‖ = ‖mgradient I f (x (k - 1))‖ ∧
            ‖mgradient I f (x k) - v‖ ≤ L * ‖-t (k - 1) • g (k - 1)‖ := by
        rw [hk1, hirgdr.step_eq (k - 1)]
        exact ⟨_, hT.norm_map _ _ _, hlip.norm_sub_le _ _⟩
      have htri : ‖mgradient I f (x k)‖ ≤ ‖mgradient I f (x k) - v‖ + ‖v‖ := by
        simpa only [sub_add_cancel] using norm_add_le (mgradient I f (x k) - v) v
      have hlip_k : ‖mgradient I f (x k) - v‖ ≤ L * s (k - 1) := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg (hirgdr.t_nonneg (k - 1))] at hv_lip
        exact hv_lip
      have hgrad_le_g : ‖mgradient I f (x (k - 1))‖ ≤ (1 - ν)⁻¹ * ‖g (k - 1)‖ := by
        rw [inv_mul_eq_div, le_div_iff₀ h1ν_pos, mul_comm]
        exact (irgdr_norm_bounds hirgdr (k - 1)).1
      have htk_ge : tbar ≤ t (k - 1) := hN_lb (k - 1) (hN_lb_le.trans hkp)
      have hinv_t : (1 - ν)⁻¹ * ‖g (k - 1)‖ ≤ (1 / ((1 - ν) * tbar)) * s (k - 1) := by
        have hdiv : 1 ≤ t (k - 1) / tbar := (one_le_div htbar_pos).2 htk_ge
        calc (1 - ν)⁻¹ * ‖g (k - 1)‖
            ≤ (1 - ν)⁻¹ * ‖g (k - 1)‖ * (t (k - 1) / tbar) :=
              le_mul_of_one_le_right (mul_nonneg (inv_nonneg.2 h1ν_pos.le) (norm_nonneg _)) hdiv
          _ = (1 / ((1 - ν) * tbar)) * s (k - 1) := by
              dsimp [s]; rw [one_div, mul_inv]; ring
      dsimp [L_tilde]
      linarith
    obtain ⟨hU_nhds, hdes, hkl_ineq⟩ := (hasRKLAt_iff I).1 hrkl
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.1 hU_nhds
    have hstep_amgm : ∀ i ≥ N + 1, x i ∈ U → e i < δ_kl →
        2 * s i ≤ s (i - 1) + M' * (φ (e i) - φ (e (i + 1))) := by
      intro i hi hiU hei_lt
      have hiN : N ≤ i := by omega
      have hei_pos : 0 < e i := he_pos i hiN
      have hei1_pos : 0 < e (i + 1) := he_pos (i + 1) (by omega)
      have hei_le : e (i + 1) ≤ e i := he_anti hiN (hiN.trans (Nat.le_succ i)) (Nat.le_succ i)
      have hconc := hdes.mul_sub_le_sub hei1_pos.le hei_le hei_lt hei_pos
      have hdesc_i : (δ / (2 * (1 + ν) ^ 2)) * (t i * ‖g i‖ ^ 2) ≤ e i - e (i + 1) := by
        have hd := hdesc_k i (hN_desc.trans hiN)
        have hg_sq : ‖g i‖ ^ 2 ≤ (1 + ν) ^ 2 * ‖mgradient I f (x i)‖ ^ 2 := by
          have h1 := pow_le_pow_left₀ (norm_nonneg _) (irgdr_norm_bounds hirgdr i).2 2
          linarith
        have h1ν_ne : 1 + ν ≠ 0 := by linarith [hν.1]
        have h1ν2_pos : 0 < (1 + ν) ^ 2 := sq_pos_of_pos (by linarith [hν.1])
        have hmul := mul_le_mul_of_nonneg_left hg_sq
          (mul_nonneg (div_nonneg hδ.le (mul_pos two_pos h1ν2_pos).le) (hirgdr.t_nonneg i))
        have heq1 : δ / (2 * (1 + ν) ^ 2) * (t i * ((1 + ν) ^ 2 * ‖mgradient I f (x i)‖ ^ 2)) =
            δ / 2 * t i * ‖mgradient I f (x i)‖ ^ 2 := by
          field_simp [h1ν_ne]
        dsimp only [e]
        linarith
      have hkl_i : 1 ≤ deriv φ (e i) * ‖mgradient I f (x i)‖ :=
        hkl_ineq (x i) hiU (hf_gt i hiN) (by dsimp [e] at hei_lt; linarith)
      have hd_pos : 0 < deriv φ (e i) := hdes.deriv_pos ⟨hei_pos, hei_lt⟩
      have hkl_s : 1 ≤ deriv φ (e i) * (L_tilde * s (i - 1)) :=
        hkl_i.trans (mul_le_mul_of_nonneg_left (hrec_grad i hi) hd_pos.le)
      have hti_gsq_nn : 0 ≤ t i * ‖g i‖ ^ 2 := mul_nonneg (hirgdr.t_nonneg i) (sq_nonneg _)
      have hkey : (δ / (2 * (1 + ν) ^ 2)) * (t i * ‖g i‖ ^ 2) ≤
          L_tilde * s (i - 1) * (φ (e i) - φ (e (i + 1))) := by
        calc (δ / (2 * (1 + ν) ^ 2)) * (t i * ‖g i‖ ^ 2)
            ≤ (deriv φ (e i) * (L_tilde * s (i - 1))) *
                ((δ / (2 * (1 + ν) ^ 2)) * (t i * ‖g i‖ ^ 2)) :=
              le_mul_of_one_le_left (mul_nonneg (by positivity) hti_gsq_nn) hkl_s
          _ ≤ (deriv φ (e i) * (L_tilde * s (i - 1))) * (e i - e (i + 1)) :=
              mul_le_mul_of_nonneg_left hdesc_i
                (mul_nonneg hd_pos.le (mul_nonneg hLt_pos.le (hs_nn (i - 1))))
          _ = L_tilde * s (i - 1) * (deriv φ (e i) * (e i - e (i + 1))) := by ring
          _ ≤ L_tilde * s (i - 1) * (φ (e i) - φ (e (i + 1))) :=
              mul_le_mul_of_nonneg_left hconc (mul_nonneg hLt_pos.le (hs_nn (i - 1)))
      have h1ν_ne : 1 + ν ≠ 0 := by linarith [hν.1]
      have h1ν2_pos : 0 < (1 + ν) ^ 2 := sq_pos_of_pos (by linarith [hν.1])
      have hti_gsq_le : t i * ‖g i‖ ^ 2 ≤ M_c * (φ (e i) - φ (e (i + 1))) * s (i - 1) := by
        have hmul := mul_le_mul_of_nonneg_left hkey
          (div_nonneg (mul_pos two_pos h1ν2_pos).le hδ.le)
        have hlhs : 2 * (1 + ν) ^ 2 / δ * (δ / (2 * (1 + ν) ^ 2) * (t i * ‖g i‖ ^ 2)) =
            t i * ‖g i‖ ^ 2 := by
          field_simp [hδ.ne', h1ν_ne]
        have hrhs : 2 * (1 + ν) ^ 2 / δ * (L_tilde * s (i - 1) * (φ (e i) - φ (e (i + 1)))) =
            M_c * (φ (e i) - φ (e (i + 1))) * s (i - 1) := by
          dsimp [M_c]; ring
        linarith
      have hφ_sub_nn : 0 ≤ φ (e i) - φ (e (i + 1)) := by
        have h1 : 0 ≤ deriv φ (e i) * (e i - e (i + 1)) :=
          mul_nonneg hd_pos.le (sub_nonneg.2 hei_le)
        linarith
      have hsi_sq : s i ^ 2 ≤ (M' * (φ (e i) - φ (e (i + 1)))) * s (i - 1) := by
        calc s i ^ 2 = t i * (t i * ‖g i‖ ^ 2) := by dsimp [s]; ring
          _ ≤ T_max * (t i * ‖g i‖ ^ 2) :=
              mul_le_mul_of_nonneg_right (hN_ub i (hN_ub_le.trans hiN)) hti_gsq_nn
          _ ≤ T_max * (M_c * (φ (e i) - φ (e (i + 1))) * s (i - 1)) :=
              mul_le_mul_of_nonneg_left hti_gsq_le hT_max_pos.le
          _ = (M' * (φ (e i) - φ (e (i + 1)))) * s (i - 1) := by dsimp [M']; ring
      simpa only [add_comm] using am_gm_sq_le_mul (hs_nn i)
        (b := M' * (φ (e i) - φ (e (i + 1)))) (mul_nonneg hM'_pos.le hφ_sub_nn)
        (hs_nn (i - 1)) hsi_sq
    have hs_lim : Tendsto s atTop (𝓝 0) := by
      have hev : ∀ᶠ k in atTop, s k ≤ T_max * (1 + ν) * ‖mgradient I f (x k)‖ := by
        filter_upwards [eventually_ge_atTop N] with k hk
        have htk : t k ≤ T_max := hN_ub k (hN_ub_le.trans hk)
        have hgk : ‖g k‖ ≤ (1 + ν) * ‖mgradient I f (x k)‖ :=
          (irgdr_norm_bounds hirgdr k).2
        calc s k = t k * ‖g k‖ := rfl
          _ ≤ T_max * ((1 + ν) * ‖mgradient I f (x k)‖) :=
              mul_le_mul htk hgk (norm_nonneg _) hT_max_pos.le
          _ = T_max * (1 + ν) * ‖mgradient I f (x k)‖ := by ring
      have hlim0 : Tendsto (fun k ↦ T_max * (1 + ν) * ‖mgradient I f (x k)‖) atTop (𝓝 0) := by
        simpa using hgrad_lim.const_mul (T_max * (1 + ν))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0
        (Eventually.of_forall hs_nn) hev
    have he_lim : Tendsto e atTop (𝓝 0) := by
      simpa [e] using hf_lim.sub_const (f xbar)
    have hφ_lim : Tendsto (fun k ↦ φ (e (k + 1))) atTop (𝓝 0) := by
      have he1_lim : Tendsto (fun k ↦ e (k + 1)) atTop (𝓝 0) :=
        he_lim.comp (tendsto_add_atTop_nat 1)
      have he1_mem : ∀ᶠ k in atTop, e (k + 1) ∈ Ico 0 δ_kl := by
        filter_upwards [eventually_ge_atTop N,
          he1_lim (Iio_mem_nhds hdes.eta_pos)] with k hk hlt
        exact ⟨(he_pos (k + 1) (by omega)).le, hlt⟩
      have hcont0 : Tendsto φ (𝓝[Ico 0 δ_kl] 0) (𝓝 0) := by
        have h0 := (hdes.continuousOn 0 ⟨le_rfl, hdes.eta_pos⟩).tendsto
        rwa [hdes.map_zero] at h0
      exact hcont0.comp (tendsto_nhdsWithin_iff.2 ⟨he1_lim, he1_mem⟩)
    have hfreq_ball : ∃ᶠ k in atTop, dist (x k) xbar < r / 4 := by
      simpa only [Metric.mem_ball] using
        hxbar_cl.frequently (Metric.ball_mem_nhds xbar (by positivity : 0 < r / 4))
    have hev_l : ∀ᶠ k in atTop,
        N ≤ k ∧ e k < δ_kl ∧ κ * s k < r / 4 ∧
          κ * (s k + M' * φ (e (k + 1))) < r / 4 := by
      have h1 : ∀ᶠ k in atTop, e k < δ_kl := he_lim (Iio_mem_nhds hdes.eta_pos)
      have h2 : ∀ᶠ k in atTop, κ * s k < r / 4 :=
        (hs_lim.const_mul κ) (Iio_mem_nhds (by rw [mul_zero]; positivity))
      have h3 : ∀ᶠ k in atTop, κ * (s k + M' * φ (e (k + 1))) < r / 4 := by
        have hlim : Tendsto (fun k ↦ κ * (s k + M' * φ (e (k + 1)))) atTop (𝓝 0) := by
          simpa using ((hs_lim.add (hφ_lim.const_mul M')).const_mul κ)
        exact hlim (Iio_mem_nhds (by positivity))
      exact (eventually_ge_atTop N).and (h1.and (h2.and h3))
    obtain ⟨l, hl_ball, hl_N, hl_ed, hl_s, hl_sum⟩ := (hfreq_ball.and_eventually hev_l).exists
    have he_lt_all : ∀ k ≥ l, e k < δ_kl := fun k hk ↦
      (he_anti hl_N (hl_N.trans hk) hk).trans_lt hl_ed
    have hx_l1 : dist (x (l + 1)) xbar < r / 2 := by
      have hstep_l := hstep_dist l
      have htri := dist_triangle (x (l + 1)) (x l) xbar
      linarith
    have htrap_strong : ∀ m : ℕ, l + 1 ≤ m →
        dist (x m) xbar < 3 * r / 4 ∧
          ∑ i ∈ Finset.Ico (l + 1) m, s i ≤ s l + M' * φ (e (l + 1)) := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro hm
        rcases eq_or_lt_of_le hm with rfl | hml
        · simp only [Finset.Ico_self, Finset.sum_empty]
          have hφ_nn : 0 ≤ φ (e (l + 1)) :=
            hdes.nonneg ⟨(he_pos (l + 1) (by omega)).le, he_lt_all (l + 1) (Nat.le_succ l)⟩
          exact ⟨by linarith, by linarith [hs_nn l, mul_nonneg hM'_pos.le hφ_nn]⟩
        · have hball_range : ∀ i ∈ Finset.Ico (l + 1) m, x i ∈ U := by
            intro i hi
            rw [Finset.mem_Ico] at hi
            have hlt_r := (ih i hi.2 hi.1).1
            exact hr_sub (by rw [Metric.mem_ball]; linarith)
          have hstep_sum : ∑ i ∈ Finset.Ico (l + 1) m, s i ≤ s l + M' * φ (e (l + 1)) := by
            have h2s : ∑ i ∈ Finset.Ico (l + 1) m, (2 * s i) ≤
                ∑ i ∈ Finset.Ico (l + 1) m,
                  (s (i - 1) + M' * (φ (e i) - φ (e (i + 1)))) := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hi_mem := Finset.mem_Ico.1 hi
              exact hstep_amgm i (by omega) (hball_range i hi) (he_lt_all i (by omega))
            have hpred : ∑ i ∈ Finset.Ico (l + 1) m, s (i - 1) -
                  ∑ i ∈ Finset.Ico (l + 1) m, s i = s l - s (m - 1) := by
              rw [← Finset.sum_sub_distrib]
              exact sum_Ico_pred_sub hm
            have hφ_tele : ∑ i ∈ Finset.Ico (l + 1) m, (φ (e i) - φ (e (i + 1))) =
                φ (e (l + 1)) - φ (e m) :=
              sum_Ico_sub_succ_real hm
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hφ_tele] at h2s
            have hsm_nn : 0 ≤ s (m - 1) := hs_nn (m - 1)
            have hφm_nn : 0 ≤ φ (e m) :=
              hdes.nonneg ⟨(he_pos m (by omega)).le, he_lt_all m (by omega)⟩
            have hMφ_nn : 0 ≤ M' * φ (e m) := mul_nonneg hM'_pos.le hφm_nn
            linarith
          have hdist_m : dist (x m) xbar < 3 * r / 4 := by
            have htri : dist (x m) xbar ≤ dist (x (l + 1)) xbar + dist (x (l + 1)) (x m) := by
              have h := dist_triangle (x m) (x (l + 1)) xbar
              rw [dist_comm (x m) (x (l + 1)), add_comm] at h
              exact h
            have hsum_d : dist (x (l + 1)) (x m) ≤ κ * ∑ i ∈ Finset.Ico (l + 1) m, s i := by
              have h1 := dist_le_sum_Ico_step x hm
              have h2 : ∑ i ∈ Finset.Ico (l + 1) m, dist (x (i + 1)) (x i) ≤
                  ∑ i ∈ Finset.Ico (l + 1) m, κ * s i :=
                Finset.sum_le_sum fun i _ ↦ hstep_dist i
              rw [← Finset.mul_sum] at h2
              exact h1.trans h2
            have hκ_sum : κ * ∑ i ∈ Finset.Ico (l + 1) m, s i ≤
                κ * (s l + M' * φ (e (l + 1))) :=
              mul_le_mul_of_nonneg_left hstep_sum hdist.κ_pos.le
            linarith
          exact ⟨hdist_m, hstep_sum⟩
    have hx_in_U : ∀ k ≥ l + 1, x k ∈ U := fun k hk ↦
      hr_sub (by rw [Metric.mem_ball]; linarith [(htrap_strong k hk).1])
    have hs_tail_sum : ∀ p ≥ l + 1, ∀ q ≥ p,
        ∑ i ∈ Finset.Ico p q, s i ≤ s (p - 1) + M' * φ (e p) := by
      intro p hp q hpq
      have h2s : ∑ i ∈ Finset.Ico p q, (2 * s i) ≤
          ∑ i ∈ Finset.Ico p q, (s (i - 1) + M' * (φ (e i) - φ (e (i + 1)))) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi_mem := Finset.mem_Ico.1 hi
        exact hstep_amgm i (by omega) (hx_in_U i (hp.trans hi_mem.1)) (he_lt_all i (by omega))
      have hp1 : (p - 1) + 1 ≤ q := by omega
      have hpred : ∑ i ∈ Finset.Ico p q, s (i - 1) - ∑ i ∈ Finset.Ico p q, s i =
          s (p - 1) - s (q - 1) := by
        rw [← Finset.sum_sub_distrib]
        have hsub := sum_Ico_pred_sub (s := s) hp1
        rwa [show p - 1 + 1 = p by omega] at hsub
      have hφ_tele : ∑ i ∈ Finset.Ico p q, (φ (e i) - φ (e (i + 1))) = φ (e p) - φ (e q) :=
        sum_Ico_sub_succ_real hpq
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hφ_tele] at h2s
      have hsq_nn : 0 ≤ s (q - 1) := hs_nn (q - 1)
      have hφq_nn : 0 ≤ φ (e q) :=
        hdes.nonneg ⟨(he_pos q (by omega)).le, he_lt_all q (by omega)⟩
      have hMφ_nn : 0 ≤ M' * φ (e q) := mul_nonneg hM'_pos.le hφq_nn
      linarith
    have hs_sum : Summable s := by
      have hrange : ∀ n : ℕ, ∑ i ∈ Finset.range n, s (l + 1 + i) ≤ s l + M' * φ (e (l + 1)) := by
        intro n
        have hsum_eq : ∑ i ∈ Finset.range n, s (l + 1 + i) =
            ∑ j ∈ Finset.Ico (l + 1) (l + 1 + n), s j := by
          rw [Finset.sum_Ico_eq_sum_range]
          simp only [Nat.add_sub_cancel_left]
        rw [hsum_eq]
        exact hs_tail_sum (l + 1) le_rfl (l + 1 + n) (Nat.le_add_right _ _)
      exact (summable_nat_add_iff (l + 1)).1 (by
        simpa only [add_comm (l + 1)] using
          summable_of_sum_range_le (fun i ↦ hs_nn (l + 1 + i)) hrange)
    have htail_bound : ∀ k ≥ l + 1,
        tailSum s k ≤ s (k - 1) + M' * φ (e k) := by
      intro k hk
      have hk_sum : Summable (fun i : ℕ ↦ s (k + i)) := by
        simpa only [add_comm k] using (summable_nat_add_iff k).2 hs_sum
      have hlim_sum : Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range n, s (k + i)) atTop
          (𝓝 (tailSum s k)) :=
        hk_sum.hasSum.tendsto_sum_nat
      refine le_of_tendsto hlim_sum (Eventually.of_forall fun n ↦ ?_)
      have hsum_eq : ∑ i ∈ Finset.range n, s (k + i) = ∑ j ∈ Finset.Ico k (k + n), s j := by
        rw [Finset.sum_Ico_eq_sum_range]
        simp only [Nat.add_sub_cancel_left]
      rw [hsum_eq]
      exact hs_tail_sum k hk (k + n) (Nat.le_add_right k n)
    have hdist_le_tail : ∀ {p q : ℕ}, p ≤ q → dist (x p) (x q) ≤ κ * tailSum s p := by
      intro p q hpq
      have h1 := dist_le_sum_Ico_step x hpq
      have h2 : ∑ i ∈ Finset.Ico p q, dist (x (i + 1)) (x i) ≤
          ∑ i ∈ Finset.Ico p q, κ * s i :=
        Finset.sum_le_sum fun i _ ↦ hstep_dist i
      have h3 : ∑ i ∈ Finset.Ico p q, s i ≤ tailSum s p := by
        have hk_sum : Summable (fun i : ℕ ↦ s (p + i)) := by
          simpa only [add_comm p] using (summable_nat_add_iff p).2 hs_sum
        have hsum_eq : ∑ i ∈ Finset.Ico p q, s i =
            ∑ j ∈ Finset.range (q - p), s (p + j) := by
          rw [Finset.sum_Ico_eq_sum_range]
        rw [hsum_eq, tailSum_def]
        exact hk_sum.sum_le_tsum _ fun j _ ↦ hs_nn (p + j)
      rw [← Finset.mul_sum] at h2
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 hdist.κ_pos.le))
    have hcauchy : CauchySeq x := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hlim_tail : Tendsto (tailSum s) atTop (𝓝 0) := tendsto_tailSum_zero hs_sum
      obtain ⟨K₀, hK₀⟩ := eventually_atTop.1
        ((hlim_tail.const_mul κ) (Iio_mem_nhds (by rw [mul_zero]; exact hε)))
      refine ⟨max (l + 1) K₀, fun p hp q hq ↦ ?_⟩
      wlog hpq : p ≤ q generalizing p q
      · rw [dist_comm]
        exact this q hq p hp (le_of_not_ge hpq)
      have hlt_eps : κ * tailSum s p < ε := hK₀ p ((le_max_right (l + 1) K₀).trans hp)
      exact (hdist_le_tail hpq).trans_lt hlt_eps
    have hx_tend : Tendsto x atTop (𝓝 xbar) :=
      tendsto_nhds_of_cauchySeq_of_mapClusterPt hcauchy hxbar_cl
    have hdist_tail : ∀ k ≥ l + 1, dist (x k) xbar ≤ κ * tailSum s k := by
      intro k _
      have hlim_d : Tendsto (fun m ↦ dist (x k) (x m)) atTop (𝓝 (dist (x k) xbar)) :=
        (continuous_const.dist continuous_id).continuousAt.tendsto.comp hx_tend
      exact le_of_tendsto hlim_d (eventually_atTop.2 ⟨k, fun m hm ↦ hdist_le_tail hm⟩)
    refine ⟨hx_tend, hxbar_stat, Or.inr ⟨N, l, L_tilde, M', hLt_pos, hM'_pos, hl_N, ?_,
      hgrad_lim, hs_sum, fun k hk ↦ ?_⟩⟩
    · exact fun k hk ↦ ⟨hf_gt k hk, hanti_N hk (hk.trans (Nat.le_succ k)) (Nat.le_succ k)⟩
    · refine ⟨hx_in_U k hk, ⟨he_pos k (by omega), he_lt_all k (by omega)⟩,
        hrec_grad k (by omega), htail_bound k hk, hdist_tail k hk⟩

/-- **Riemannian KL global iterate convergence for `IRGDr`**: if stepsizes are bounded away from
zero (`0 < tbar ≤ t k` eventually) and `f` satisfies `HasRKLAt` at a cluster point `xbar`, then
the full sequence converges (`x k → xbar`). -/
theorem irgdr_kl_convergence
    {f : M → ℝ} {R : ∀ x : M, TangentSpace I x → M}
    {x : ℕ → M} {g : ∀ k, TangentSpace I (x k)} {t : ℕ → ℝ} {L ν δ : ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 1 f)
    (hdesc : HasRetractionDescent I f R L)
    {T : ∀ (y : M) (η : TangentSpace I y), TangentSpace I y →ₗ[ℝ] TangentSpace I (R y η)}
    (hT : IsIsometricVectorTransport I M R T)
    (hlip : HasRetractionLipschitzGrad I f R T L)
    {κ : ℝ} (hdist : HasRetractionDistBound I M R κ)
    (hirgdr : IsIRGDrSeq I f R x g t ν)
    (hν : ν ∈ Ico (0 : ℝ) 1) (hδ : 0 < δ)
    (ht_ub : ∀ᶠ k in atTop, t k ≤ (2 - 2 * ν - δ) / (L * (1 + ν) ^ 2))
    (ht_lb : ∃ tbar > (0 : ℝ), ∀ᶠ k in atTop, tbar ≤ t k)
    {xbar : M} {U : Set M} {δ_kl : ℝ} {φ : ℝ → ℝ}
    (hxbar_cl : MapClusterPt xbar atTop x)
    (hrkl : HasRKLAt I f xbar U δ_kl φ) :
    Tendsto x atTop (𝓝 xbar) :=
  (irgdr_kl_core hf hdesc hT hlip hdist hirgdr hν hδ ht_ub ht_lb hxbar_cl hrkl).1

/-- **Riemannian KL convergence rates for `IRGDr`**: for the power desingularizing profile
`φ(r) = (C / θ) * r ^ θ` (`C > 0`, `θ ∈ (0, 1]`), either `{x k}` terminates finitely at `xbar`
with `grad f xbar = 0`, or:
- if `θ = 1`, finite termination at `xbar` holds;
- if `θ ∈ [1/2, 1)`, `{x k}` converges R-linearly (`dist (x k) xbar < C_r * Q ^ k`);
- if `θ ∈ (0, 1/2)`, `{x k}` satisfies both the sharp polynomial rate
  `dist (x k) xbar < C_sharp * k ^ (-θ / (1 - 2 * θ))` and the weaker bound
  `dist (x k) xbar < C_r * k ^ (-(1 - θ) / (2 * θ - 1))` for all `k ≥ 1`. -/
theorem irgdr_kl_rates
    {f : M → ℝ} {R : ∀ x : M, TangentSpace I x → M}
    {x : ℕ → M} {g : ∀ k, TangentSpace I (x k)} {t : ℕ → ℝ} {L ν δ : ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 1 f)
    (hdesc : HasRetractionDescent I f R L)
    {T : ∀ (y : M) (η : TangentSpace I y), TangentSpace I y →ₗ[ℝ] TangentSpace I (R y η)}
    (hT : IsIsometricVectorTransport I M R T)
    (hlip : HasRetractionLipschitzGrad I f R T L)
    {κ : ℝ} (hdist : HasRetractionDistBound I M R κ)
    (hirgdr : IsIRGDrSeq I f R x g t ν)
    (hν : ν ∈ Ico (0 : ℝ) 1) (hδ : 0 < δ)
    (ht_ub : ∀ᶠ k in atTop, t k ≤ (2 - 2 * ν - δ) / (L * (1 + ν) ^ 2))
    (ht_lb : ∃ tbar > (0 : ℝ), ∀ᶠ k in atTop, tbar ≤ t k)
    {xbar : M} {U : Set M} {δ_kl C θ : ℝ}
    (hC : 0 < C) (hθ : θ ∈ Ioc (0 : ℝ) 1)
    (hxbar_cl : MapClusterPt xbar atTop x)
    (hrkl : HasRKLAt I f xbar U δ_kl (fun r ↦ (C / θ) * r ^ θ)) :
    (∃ k₁ : ℕ, (∀ k > k₁, x k = xbar) ∧ mgradient I f xbar = 0) ∨
    ((θ = 1 → ∃ k₁ : ℕ, (∀ k > k₁, x k = xbar) ∧ mgradient I f xbar = 0) ∧
     (θ ∈ Ico (1 / 2 : ℝ) 1 → ∃ C_r > (0 : ℝ), ∃ Q ∈ Ico (0 : ℝ) 1,
       ∀ k : ℕ, dist (x k) xbar < C_r * Q ^ k) ∧
     (θ ∈ Ioo (0 : ℝ) (1 / 2) →
       ∃ C_sharp > (0 : ℝ), ∀ k : ℕ, 1 ≤ k →
         dist (x k) xbar < C_sharp * (k : ℝ) ^ (-θ / (1 - 2 * θ))) ∧
     (θ ∈ Ioo (0 : ℝ) (1 / 2) →
       ∃ C_r > (0 : ℝ), ∀ k : ℕ, 1 ≤ k →
         dist (x k) xbar < C_r * (k : ℝ) ^ (-(1 - θ) / (2 * θ - 1)))) := by
  obtain ⟨_, hgrad0, hcases⟩ :=
    irgdr_kl_core hf hdesc hT hlip hdist hirgdr hν hδ ht_ub ht_lb hxbar_cl hrkl
  rcases hcases with ⟨k₀, hk₀⟩ |
      ⟨N, l, L_tilde, M', hLt_pos, hM'_pos, hlN, -, hgrad_lim, hs_sum, htail⟩
  · exact Or.inl ⟨k₀, fun k hk ↦ hk₀ k hk.le, hgrad0⟩
  · right
    let s : ℕ → ℝ := fun i ↦ t i * ‖g i‖
    let Δ : ℕ → ℝ := tailSum s
    let e : ℕ → ℝ := fun i ↦ f (x i) - f xbar
    have hs_nn : ∀ i, 0 ≤ s i := fun i ↦ mul_nonneg (hirgdr.t_nonneg i) (norm_nonneg _)
    have hΔ_nn : ∀ k, 0 ≤ Δ k := fun k ↦ tailSum_nonneg hs_nn k
    have hΔ_anti : Antitone Δ := antitone_tailSum hs_sum hs_nn
    have hs_diff : ∀ k, s k = Δ k - Δ (k + 1) := fun k ↦ (tailSum_sub_succ hs_sum k).symm
    have hkl_ineq := ((hasRKLAt_iff I).1 hrkl).2.2
    have hno_one : θ ≠ 1 := by
      rintro rfl
      have hge1 : ∀ k ≥ l + 1, 1 ≤ C * ‖mgradient I f (x k)‖ := by
        intro k hk
        obtain ⟨hkU, hek_mem, -, -, -⟩ := htail k hk
        have hkl_k := hkl_ineq (x k) hkU (by linarith [hek_mem.1]) (by linarith [hek_mem.2])
        rw [deriv_power one_ne_zero hek_mem.1, sub_self, Real.rpow_zero, mul_one] at hkl_k
        exact hkl_k
      have hlim : Tendsto (fun k ↦ C * ‖mgradient I f (x k)‖) atTop (𝓝 0) := by
        simpa using hgrad_lim.const_mul C
      have h1_le_0 : (1 : ℝ) ≤ 0 := ge_of_tendsto hlim (eventually_atTop.2 ⟨l + 1, hge1⟩)
      linarith
    have hθ_lt1 : θ < 1 := lt_of_le_of_ne hθ.2 hno_one
    have h1θ_pos : 0 < 1 - θ := sub_pos.2 hθ_lt1
    have hq_pos : 0 < θ / (1 - θ) := div_pos hθ.1 h1θ_pos
    let b₁ : ℝ := M' * (C / θ) * (C * L_tilde) ^ (θ / (1 - θ))
    have hb₁_pos : 0 < b₁ :=
      mul_pos (mul_pos hM'_pos (div_pos hC hθ.1)) (Real.rpow_pos_of_pos (mul_pos hC hLt_pos) _)
    have hΔ_rec : ∀ k ≥ l + 1,
        Δ k ≤ (Δ (k - 1) - Δ k) + b₁ * (Δ (k - 1) - Δ k) ^ (θ / (1 - θ)) := by
      intro k hk
      obtain ⟨hkU, hek_mem, hgrad_k, htail_k, -⟩ := htail k hk
      have hkl_k := hkl_ineq (x k) hkU (by linarith [hek_mem.1]) (by linarith [hek_mem.2])
      rw [deriv_power hθ.1.ne' hek_mem.1] at hkl_k
      have hek_pow : e k ^ (1 - θ) ≤ C * L_tilde * s (k - 1) := by
        have he1θ_pos : 0 < e k ^ (1 - θ) := Real.rpow_pos_of_pos hek_mem.1 (1 - θ)
        have h1 : e k ^ (1 - θ) ≤ e k ^ (1 - θ) * (C * e k ^ (θ - 1) * ‖mgradient I f (x k)‖) :=
          le_mul_of_one_le_right he1θ_pos.le hkl_k
        have hcancel : e k ^ (1 - θ) * (C * e k ^ (θ - 1) * ‖mgradient I f (x k)‖) =
            C * ‖mgradient I f (x k)‖ := by
          calc e k ^ (1 - θ) * (C * e k ^ (θ - 1) * ‖mgradient I f (x k)‖)
              = C * ((e k ^ (1 - θ) * e k ^ (θ - 1)) * ‖mgradient I f (x k)‖) := by ring
            _ = C * (1 * ‖mgradient I f (x k)‖) := by
                rw [← Real.rpow_add hek_mem.1, show (1 - θ) + (θ - 1) = 0 by ring, Real.rpow_zero]
            _ = C * ‖mgradient I f (x k)‖ := by rw [one_mul]
        rw [hcancel] at h1
        calc e k ^ (1 - θ) ≤ C * ‖mgradient I f (x k)‖ := h1
          _ ≤ C * (L_tilde * s (k - 1)) := mul_le_mul_of_nonneg_left hgrad_k hC.le
          _ = C * L_tilde * s (k - 1) := by ring
      have hek_θ : e k ^ θ ≤ (C * L_tilde) ^ (θ / (1 - θ)) * s (k - 1) ^ (θ / (1 - θ)) := by
        have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hek_mem.1.le (1 - θ)) hek_pow hq_pos.le
        rw [← Real.rpow_mul hek_mem.1.le, mul_div_cancel₀ _ h1θ_pos.ne',
          Real.mul_rpow (mul_pos hC hLt_pos).le (hs_nn (k - 1))] at hrpow
        exact hrpow
      have hφ_le : (C / θ) * e k ^ θ ≤
          (C / θ) * (C * L_tilde) ^ (θ / (1 - θ)) * s (k - 1) ^ (θ / (1 - θ)) := by
        have hmul := mul_le_mul_of_nonneg_left hek_θ (div_pos hC hθ.1).le
        linarith
      have hM_le : M' * ((C / θ) * e k ^ θ) ≤ b₁ * s (k - 1) ^ (θ / (1 - θ)) := by
        have hmul := mul_le_mul_of_nonneg_left hφ_le hM'_pos.le
        dsimp [b₁]
        linarith
      have hs_eq : s (k - 1) = Δ (k - 1) - Δ k := by
        have h1 := hs_diff (k - 1)
        rwa [show k - 1 + 1 = k by omega] at h1
      calc Δ k ≤ s (k - 1) + M' * ((C / θ) * e k ^ θ) := htail_k
        _ ≤ s (k - 1) + b₁ * s (k - 1) ^ (θ / (1 - θ)) := add_le_add le_rfl hM_le
        _ = (Δ (k - 1) - Δ k) + b₁ * (Δ (k - 1) - Δ k) ^ (θ / (1 - θ)) := by rw [hs_eq]
    obtain ⟨k_sm, hk_sm⟩ :=
      eventually_atTop.1 (hs_sum.tendsto_atTop_zero (Iic_mem_nhds zero_lt_one))
    let k_start : ℕ := max (l + 1) (k_sm + 1)
    have hs_le1 : ∀ k ≥ k_start, Δ (k - 1) - Δ k ≤ 1 := by
      intro k hk
      have h1 : k_sm ≤ k - 1 := by omega
      have hs_eq : Δ (k - 1) - Δ k = s (k - 1) := by
        have h2 := (hs_diff (k - 1)).symm
        rwa [show k - 1 + 1 = k by omega] at h2
      rw [hs_eq]
      exact hk_sm (k - 1) h1
    have hpoly_sharp : θ ∈ Ioo (0 : ℝ) (1 / 2) →
        ∃ C_sharp > (0 : ℝ), ∀ k : ℕ, 1 ≤ k →
          dist (x k) xbar < C_sharp * (k : ℝ) ^ (-θ / (1 - 2 * θ)) := by
      intro hθ_poly
      have hq_lt1 : θ / (1 - θ) < 1 := (div_lt_one h1θ_pos).2 (by linarith [hθ_poly.2])
      let α : ℝ := (1 - θ) / θ
      have hα_gt1 : 1 < α := (one_lt_div hθ.1).2 (by linarith [hθ_poly.2])
      let C_ab : ℝ := (1 + b₁) ^ α
      have hCab_pos : 0 < C_ab := Real.rpow_pos_of_pos (by positivity) α
      have hΔ_poly_step : ∀ j ≥ k_start - 1, Δ (j + 1) ^ α ≤ C_ab * (Δ j - Δ (j + 1)) := by
        intro j hj
        have hj1 : j + 1 ≥ k_start := by omega
        have hrec_j := hΔ_rec (j + 1) ((le_max_left _ _).trans hj1)
        rw [Nat.add_sub_cancel] at hrec_j
        have hdiff_nn : 0 ≤ Δ j - Δ (j + 1) := sub_nonneg.2 (hΔ_anti (Nat.le_succ j))
        have hdiff_le1 : Δ j - Δ (j + 1) ≤ 1 := by
          have h1 := hs_le1 (j + 1) hj1
          rwa [Nat.add_sub_cancel] at h1
        have hlin_le : Δ j - Δ (j + 1) ≤ (Δ j - Δ (j + 1)) ^ (θ / (1 - θ)) := by
          rcases eq_or_lt_of_le hdiff_nn with h0 | hpos
          · rw [← h0, Real.zero_rpow hq_pos.ne']
          · simpa only [Real.rpow_one] using
              Real.rpow_le_rpow_of_exponent_ge hpos hdiff_le1 hq_lt1.le
        have hbase : Δ (j + 1) ≤ (1 + b₁) * (Δ j - Δ (j + 1)) ^ (θ / (1 - θ)) := by
          linarith
        have hrpow := Real.rpow_le_rpow (hΔ_nn (j + 1)) hbase (zero_lt_one.trans hα_gt1).le
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hdiff_nn _),
          ← Real.rpow_mul hdiff_nn] at hrpow
        have hinv_cancel : (θ / (1 - θ)) * α = 1 := by
          dsimp [α]; field_simp [hθ.1.ne', h1θ_pos.ne']
        rwa [hinv_cancel, Real.rpow_one] at hrpow
      obtain ⟨C_poly, hCpoly_pos, hpoly_tail⟩ := poly_tail_bound_of_succ_rpow_le hα_gt1 hCab_pos
        (fun k _ ↦ hΔ_nn k) (fun k _ ↦ hΔ_anti (Nat.le_succ k)) hΔ_poly_step
      have hexp_eq : -(1 / (α - 1)) = -θ / (1 - 2 * θ) := by
        have h12θ : 1 - 2 * θ ≠ 0 := by linarith [hθ_poly.2]
        dsimp [α]
        field_simp [hθ.1.ne', h12θ]
        ring
      let K₀ : ℕ := max (max (2 * (k_start - 1)) 1) (l + 1)
      have htail_sharp : ∀ k ≥ K₀, 1 ≤ k →
          dist (x k) xbar ≤ (κ * C_poly) * (k : ℝ) ^ (-θ / (1 - 2 * θ)) := by
        intro k hk _
        have hd := (htail k ((le_max_right _ _).trans hk)).2.2.2.2
        have hpk := hpoly_tail k ((le_max_left _ _).trans hk)
        rw [hexp_eq] at hpk
        have hmul := mul_le_mul_of_nonneg_left hpk hdist.κ_pos.le
        linarith
      exact strict_rpow_all_pos_of_tail (mul_pos hdist.κ_pos hCpoly_pos) htail_sharp
    refine ⟨fun h1 ↦ absurd h1 hno_one, fun hθ_lin ↦ ?_, hpoly_sharp, fun hθ_poly ↦ ?_⟩
    · have hq_ge1 : 1 ≤ θ / (1 - θ) := (one_le_div h1θ_pos).2 (by linarith [hθ_lin.1])
      let Q : ℝ := (1 + b₁) / (2 + b₁)
      have hQ_mem : Q ∈ Ioo (0 : ℝ) 1 := by
        constructor
        · positivity
        · rw [div_lt_one (by positivity)]
          linarith
      have hΔ_geom_step : ∀ k ≥ k_start, Δ k ≤ Q * Δ (k - 1) := by
        intro k hk
        have hk_l : l + 1 ≤ k := (le_max_left _ _).trans hk
        have hrec_k := hΔ_rec k hk_l
        have hdiff_nn : 0 ≤ Δ (k - 1) - Δ k := sub_nonneg.2 (hΔ_anti (by omega))
        have hdiff_le1 : Δ (k - 1) - Δ k ≤ 1 := hs_le1 k hk
        have hrpow_le : (Δ (k - 1) - Δ k) ^ (θ / (1 - θ)) ≤ Δ (k - 1) - Δ k := by
          rcases eq_or_lt_of_le hdiff_nn with h0 | hpos
          · rw [← h0, Real.zero_rpow hq_pos.ne']
          · simpa only [Real.rpow_one] using
              Real.rpow_le_rpow_of_exponent_ge hpos hdiff_le1 hq_ge1
        have hlin : Δ k ≤ (1 + b₁) * (Δ (k - 1) - Δ k) := by
          have hmul := mul_le_mul_of_nonneg_left hrpow_le hb₁_pos.le
          linarith
        have h2b : (2 + b₁) * Δ k ≤ (1 + b₁) * Δ (k - 1) := by linarith
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 2 + b₁), mul_comm]
        exact h2b
      have hΔ_geom : ∀ m : ℕ, Δ (k_start + m) ≤ Δ k_start * Q ^ m := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [← Nat.add_assoc, pow_succ]
          have hk_step := hΔ_geom_step (k_start + m + 1) (by omega)
          rw [Nat.add_sub_cancel] at hk_step
          calc Δ (k_start + m + 1) ≤ Q * Δ (k_start + m) := hk_step
            _ ≤ Q * (Δ k_start * Q ^ m) := mul_le_mul_of_nonneg_left ih hQ_mem.1.le
            _ = Δ k_start * (Q ^ m * Q) := by ring
      let C₀ : ℝ := max (κ * Δ k_start / Q ^ k_start) 1
      have hC₀_pos : 0 < C₀ := by positivity
      have htail_geom : ∀ k ≥ k_start, dist (x k) xbar ≤ C₀ * Q ^ k := by
        intro k hk
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
        have hd := (htail (k_start + m) ((le_max_left _ _).trans hk)).2.2.2.2
        have hQk_pos : 0 < Q ^ k_start := pow_pos hQ_mem.1 k_start
        have h1 : κ * Δ (k_start + m) ≤ (κ * Δ k_start / Q ^ k_start) * Q ^ (k_start + m) := by
          have hmul := mul_le_mul_of_nonneg_left (hΔ_geom m) hdist.κ_pos.le
          rw [pow_add]
          calc κ * Δ (k_start + m) ≤ κ * (Δ k_start * Q ^ m) := hmul
            _ = κ * Δ k_start / Q ^ k_start * (Q ^ k_start * Q ^ m) := by
                field_simp [hQk_pos.ne']
        exact hd.trans (h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (pow_pos hQ_mem.1 _).le))
      obtain ⟨C_r, hCr_pos, hCr_all⟩ := strict_geom_all_nat_of_tail hQ_mem hC₀_pos htail_geom
      exact ⟨C_r, hCr_pos, Q, ⟨hQ_mem.1.le, hQ_mem.2⟩, hCr_all⟩
    · obtain ⟨C_sharp, hCs_pos, hCs_all⟩ := hpoly_sharp hθ_poly
      refine ⟨C_sharp, hCs_pos, fun k hk1 ↦ ?_⟩
      have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      have h12θ_pos : 0 < 1 - 2 * θ := by linarith [hθ_poly.2]
      have h2θ1_neg : 2 * θ - 1 < 0 := by linarith [hθ_poly.2]
      have hexp1 : -θ / (1 - 2 * θ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hθ_poly.1.le) h12θ_pos.le
      have hexp2 : 0 ≤ -(1 - θ) / (2 * θ - 1) :=
        div_nonneg_of_nonpos (neg_nonpos.2 h1θ_pos.le) h2θ1_neg.le
      have hrpow_cmp : (k : ℝ) ^ (-θ / (1 - 2 * θ)) ≤ (k : ℝ) ^ (-(1 - θ) / (2 * θ - 1)) :=
        Real.rpow_le_rpow_of_exponent_le hk_ge1 (hexp1.trans hexp2)
      exact (hCs_all k hk1).trans_le (mul_le_mul_of_nonneg_left hrpow_cmp hCs_pos.le)

end KLConvergenceAndRates

end Papers.arxiv_2409_11181
end

