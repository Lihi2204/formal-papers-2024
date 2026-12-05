module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastien Fernandez, Matteo Tanzi,
   "Feedback-delay dependence of the stability of cluster periodic orbits in populations of
   degrade-and-fire oscillators with common activator", arXiv:2405.07752 (v1),
   https://arxiv.org/abs/2405.07752v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2405_07752.PartSyncPhase
public import Papers.arxiv_2405_07752.Lipschitz

/-!
# Continuation and Delay-Dependent Stability of Cluster Periodic Orbits (Theorem 4.4)

This module formalizes Theorem 4.4 (`STABPARTSYNC`) of Bastien Fernandez and Matteo Tanzi,
*Feedback-delay dependence of the stability of cluster periodic orbits in populations of
degrade-and-fire oscillators with common activator* (`arXiv:2405.07752v1`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2405_07752.clusterScale_rotateDistPow`,
  `Papers.arxiv_2405_07752.isExpStableSmearing_zero_congr`: scaling-rotation commutation and
  `τ = 0` activator history congruence for smearing stability.
* `Papers.arxiv_2405_07752.exists_continuation_of_stable_zero`: implicit-function continuation
  `uCont : ℝ → (Fin K → ℝ)` from `IsExpStableInSubspace` at `τ = 0`, with local uniqueness and
  uniform finite-dimensional contraction of `(returnPhi hK c R β ν τ)^[n]` via the Mean Value
  Theorem.
* `Papers.arxiv_2405_07752.thm_stabpartsync`: Theorem 4.4 (`STABPARTSYNC`), covering both
  large-population instability at `τ = 0` across every cluster firing phase (`q > q₀`, Lemma 4.3
  `INSTABCRIT`) and continuation + smearing stability at every cluster firing phase for small
  `τ ∈ (0, τ₀)` and all scalings `q ≥ 1` (Lemma A.1 `LIPCONT` + Lemma 4.2 `STABCRIT`).

## Source correspondence

* Section 4.4 (`STABPARTSYNC`, lines 629–680): `thm_stabpartsync`,
  `exists_continuation_of_stable_zero`, `clusterScale_rotateDistPow`.
-/

public section

namespace Papers.arxiv_2405_07752

open MeasureTheory Filter Set intervalIntegral Topology
open scoped NNReal

/-! ### 1. Finite-Dimensional Invertibility, `bwdLinearProfile` Estimates, and MVT Helpers -/

theorem clusterScale_rotateDistPow {N K : ℕ} (hK : 0 < K) (c : ClusterDist N K)
    (q : ℕ) (hq : 0 < q) (m : ℕ) :
    clusterScale (rotateDistPow hK c m) q hq = rotateDistPow hK (clusterScale c q hq) m := by
  ext k; simp [clusterScale_sizes, rotateDistPow_sizes]

theorem isExpStableSmearing_zero_congr {R β ν : ℝ} {N K : ℕ} (hK : 0 < K)
    (c : ClusterDist N K) (yFP : Fin K → ℝ) {AFP₁ AFP₂ : ℝ → ℝ} (h0 : AFP₁ 0 = AFP₂ 0) :
    IsExpStableSmearing R β ν 0 hK c yFP AFP₁ ↔ IsExpStableSmearing R β ν 0 hK c yFP AFP₂ := by
  have hcongr : ∀ A : ℝ → ℝ,
      supNormShiftDiff A 0 AFP₁ 0 0 = supNormShiftDiff A 0 AFP₂ 0 0 := fun A ↦ by
    rw [supNormShiftDiff_zero_tau, supNormShiftDiff_zero_tau, h0]
  simp only [isExpStableSmearing_iff, hcongr]

private theorem continuousLinearMap_isInvertible_of_injective {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L : E →L[ℝ] E} (hinj : Function.Injective L) : L.IsInvertible :=
  ⟨(LinearEquiv.ofBijective L.toLinearMap
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv, rfl⟩

private theorem contDiff_iter_returnPhi {N K : ℕ} (hK : 0 < K) (c : ClusterDist N K)
    (R β ν : ℝ) (m : ℕ) :
    ContDiff ℝ ⊤ (fun p : ℝ × (Fin K → ℝ) ↦ (returnPhi hK c R β ν p.1)^[m] p.2) := by
  induction m with
  | zero => simpa using contDiff_snd
  | succ m ih =>
    have heq : (fun p : ℝ × (Fin K → ℝ) ↦ (returnPhi hK c R β ν p.1)^[m + 1] p.2) =
        fun p ↦ returnPhi hK c R β ν p.1 ((returnPhi hK c R β ν p.1)^[m] p.2) :=
      funext fun p ↦ Function.iterate_succ_apply' _ m p.2
    rw [heq]
    exact (contDiff_returnPhi hK c R β ν).fun_comp (contDiff_fst.prodMk ih)

private theorem fderiv_slice_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ℝ × E → E} (hG : Differentiable ℝ G) (τ : ℝ) (u : E) :
    fderiv ℝ (fun w : E ↦ G (τ, w)) u =
      (fderiv ℝ G (τ, u)) ∘L ContinuousLinearMap.inr ℝ ℝ E := by
  have h1 : HasFDerivAt (fun w : E ↦ (τ, w)) (ContinuousLinearMap.inr ℝ ℝ E) u := by
    have h0 : HasFDerivAt (fun _ : E ↦ τ) (0 : E →L[ℝ] ℝ) u := hasFDerivAt_const τ u
    have hp := h0.prodMk (hasFDerivAt_id u)
    have hinr : ContinuousLinearMap.prod (0 : E →L[ℝ] ℝ) (ContinuousLinearMap.id ℝ E) =
        ContinuousLinearMap.inr ℝ ℝ E := ContinuousLinearMap.ext fun _ ↦ rfl
    rwa [hinr] at hp
  exact ((hG (τ, u)).hasFDerivAt.comp u h1).fderiv

private theorem hasFDerivAt_iter_fixed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {x : E} {L : E →L[ℝ] E} (hfix : f x = x) (hf : HasFDerivAt f L x) (m : ℕ) :
    HasFDerivAt (f^[m]) (L ^ m) x := by
  induction m with
  | zero => simpa [ContinuousLinearMap.one_def] using hasFDerivAt_id x
  | succ m ih =>
    rw [Function.iterate_succ', pow_succ', ContinuousLinearMap.mul_def]
    have hfm : f^[m] x = x := Function.IsFixedPt.iterate hfix m
    exact ((hfm.symm ▸ hf)).comp x ih

private theorem opNorm_fderiv_le_of_ball_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {x : E} {L : E →L[ℝ] E} (hf : HasFDerivAt f L x)
    {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (hbd : ∀ u ∈ Metric.closedBall x δ, ‖f u - f x‖ ≤ C * ‖u - x‖) :
    ‖L‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound L hC fun v ↦ ?_
  by_cases hv : v = 0
  · subst hv; simp
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let ε' : ℝ := ε / ‖v‖
  have hε' : 0 < ε' := div_pos hε hv_pos
  obtain ⟨η, hη_pos, hη⟩ := Metric.mem_nhds_iff.mp
    (hf.isLittleO.bound hε' : ∀ᶠ y in 𝓝 x, ‖f y - f x - L (y - x)‖ ≤ ε' * ‖y - x‖)
  let t : ℝ := min (δ / (2 * ‖v‖)) (η / (2 * ‖v‖))
  have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
  let y : E := x + t • v
  have hy_sub : y - x = t • v := by simp [y]
  have hy_norm : ‖y - x‖ = t * ‖v‖ := by rw [hy_sub, norm_smul, Real.norm_of_nonneg ht_pos.le]
  have hy_ball : y ∈ Metric.closedBall x δ := by
    rw [Metric.mem_closedBall, dist_eq_norm, hy_norm]
    have h1 : t * ‖v‖ ≤ (δ / (2 * ‖v‖)) * ‖v‖ :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hv_pos.le
    have h2 : (δ / (2 * ‖v‖)) * ‖v‖ = δ / 2 := by field_simp [hv_pos.ne']
    linarith
  have hy_nhds : y ∈ Metric.ball x η := by
    rw [Metric.mem_ball, dist_eq_norm, hy_norm]
    have h1 : t * ‖v‖ ≤ (η / (2 * ‖v‖)) * ‖v‖ :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hv_pos.le
    have h2 : (η / (2 * ‖v‖)) * ‖v‖ = η / 2 := by field_simp [hv_pos.ne']
    linarith
  have h1 : ‖f y - f x‖ ≤ C * ‖y - x‖ := hbd y hy_ball
  have h2 : ‖f y - f x - L (y - x)‖ ≤ ε' * ‖y - x‖ := hη hy_nhds
  have hL_tri : ‖L (y - x)‖ ≤ ‖f y - f x‖ + ‖f y - f x - L (y - x)‖ := by
    calc ‖L (y - x)‖ = ‖(f y - f x) - (f y - f x - L (y - x))‖ := by congr 1; abel
      _ ≤ ‖f y - f x‖ + ‖f y - f x - L (y - x)‖ := norm_sub_le _ _
  have hLt : t * ‖L v‖ ≤ t * ((C + ε') * ‖v‖) := by
    calc t * ‖L v‖ = ‖L (y - x)‖ := by
          rw [hy_sub, map_smul, norm_smul, Real.norm_of_nonneg ht_pos.le]
      _ ≤ (C + ε') * ‖y - x‖ := by linarith
      _ = t * ((C + ε') * ‖v‖) := by rw [hy_norm]; ring
  exact (le_of_mul_le_mul_left hLt ht_pos).trans_eq (by dsimp [ε']; field_simp [hv_pos.ne'])

private theorem abs_clusterPrefixMean_sub_le {N K : ℕ} (hK : 0 < K) (c : ClusterDist N K)
    (u' u : Fin K → ℝ) :
    |clusterPrefixMean hK c u' - clusterPrefixMean hK c u| ≤ ‖u' - u‖ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (c.N_pos hK)
  rw [clusterPrefixMean_def, clusterPrefixMean_def, ← sub_div, abs_div,
    abs_of_pos hNpos, div_le_iff₀ hNpos]
  have hdiff : (∑ k : Fin K, if k.1 < K - 1 then (c.sizes k : ℝ) * u' k else 0) -
      (∑ k : Fin K, if k.1 < K - 1 then (c.sizes k : ℝ) * u k else 0) =
      ∑ k : Fin K, if k.1 < K - 1 then (c.sizes k : ℝ) * (u' k - u k) else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k.1 < K - 1 <;> simp [hk, mul_sub]
  rw [hdiff]
  calc |∑ k : Fin K, if k.1 < K - 1 then (c.sizes k : ℝ) * (u' k - u k) else 0|
      ≤ ∑ k : Fin K, |if k.1 < K - 1 then (c.sizes k : ℝ) * (u' k - u k) else 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin K, (c.sizes k : ℝ) * ‖u' - u‖ := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        by_cases hk : k.1 < K - 1
        · simp only [hk, ↓reduceIte, abs_mul, Nat.abs_cast]
          exact mul_le_mul_of_nonneg_left
            (by simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (u' - u) k)
            (Nat.cast_nonneg _)
        · simp only [hk, ↓reduceIte, abs_zero]
          exact mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
    _ = ‖u' - u‖ * (N : ℝ) := by
        rw [← Finset.sum_mul, show ∑ k : Fin K, (c.sizes k : ℝ) = (N : ℝ) from by
          exact_mod_cast c.sum_eq, mul_comm]

private theorem abs_bwdLinearProfile_sub_le {N K : ℕ} (hK : 0 < K) (c : ClusterDist N K)
    {β τ : ℝ} (hβ : 0 < β) (hτ : 0 ≤ τ) (u' u : Fin K → ℝ) {s : ℝ} (hs : s ∈ Icc (-τ) 0) :
    |bwdLinearProfile β (clusterExpand c (unpackClusterY u')) (unpackClusterA hK u') s -
        bwdLinearProfile β (clusterExpand c (unpackClusterY u)) (unpackClusterA hK u) s| ≤
      Real.exp (β * τ) * (1 + τ) * ‖u' - u‖ := by
  let t : ℝ := -s
  have ht0 : 0 ≤ t := by dsimp [t]; linarith [hs.2]
  have htτ : t ≤ τ := by dsimp [t]; linarith [hs.1]
  have hst : s = -t := by dsimp [t]; ring
  rw [hst, bwdLinearProfile_neg_eq, bwdLinearProfile_neg_eq,
    meanConc_clusterExpand_unpackClusterY hK c u', meanConc_clusterExpand_unpackClusterY hK c u,
    unpackClusterA_def, unpackClusterA_def]
  have hhint : ∀ m : ℝ, IntervalIntegrable (fun r : ℝ ↦ Real.exp (-β * r) * (m + r)) volume 0 t :=
    fun m ↦ ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_const.add continuous_id)).intervalIntegrable 0 t
  set m' := clusterPrefixMean hK c u'
  set m := clusterPrefixMean hK c u
  have hsub : (u' ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ -
        ∫ r in (0 : ℝ)..t, Real.exp (-β * r) * (m' + r)) * Real.exp (β * t) -
      (u ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ -
        ∫ r in (0 : ℝ)..t, Real.exp (-β * r) * (m + r)) * Real.exp (β * t) =
      ((u' ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ - u ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩) -
        ∫ r in (0 : ℝ)..t, Real.exp (-β * r) * (m' - m)) * Real.exp (β * t) := by
    rw [← sub_mul]; congr 1
    have hi : (∫ r in (0 : ℝ)..t, Real.exp (-β * r) * (m' + r)) -
        (∫ r in (0 : ℝ)..t, Real.exp (-β * r) * (m + r)) =
        ∫ r in (0 : ℝ)..t, Real.exp (-β * r) * (m' - m) := by
      rw [← intervalIntegral.integral_sub (hhint m') (hhint m)]
      exact intervalIntegral.integral_congr fun r _ ↦ by ring
    linarith
  rw [hsub, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hA_le : |u' ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ - u ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩| ≤
      ‖u' - u‖ := by
    simpa [Pi.sub_apply, Real.norm_eq_abs] using
      norm_le_pi_norm (u' - u) ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩
  have hm_le : |m' - m| ≤ ‖u' - u‖ := abs_clusterPrefixMean_sub_le hK c u' u
  have hint_le : |∫ r in (0 : ℝ)..t, Real.exp (-β * r) * (m' - m)| ≤ τ * ‖u' - u‖ := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
      (C := |m' - m|) (f := fun r ↦ Real.exp (-β * r) * (m' - m)) fun r hr ↦ by
        rw [uIoc_of_le ht0] at hr
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith [hr.1]))
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht0] at hnorm
    exact hnorm.trans ((mul_le_mul hm_le htτ ht0 (norm_nonneg _)).trans_eq (mul_comm _ _))
  have hcomb : |(u' ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ - u ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩) -
      ∫ r in (0 : ℝ)..t, Real.exp (-β * r) * (m' - m)| ≤ (1 + τ) * ‖u' - u‖ := by
    have h1 := abs_sub (u' ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ -
        u ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩)
      (∫ r in (0 : ℝ)..t, Real.exp (-β * r) * (m' - m))
    linarith
  have hexp_le : Real.exp (β * t) ≤ Real.exp (β * τ) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htτ hβ.le)
  calc |((u' ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ - u ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩) -
          ∫ r in (0 : ℝ)..t, Real.exp (-β * r) * (m' - m))| * Real.exp (β * t)
      ≤ ((1 + τ) * ‖u' - u‖) * Real.exp (β * τ) :=
        mul_le_mul hcomb hexp_le (Real.exp_pos _).le (by positivity)
    _ = Real.exp (β * τ) * (1 + τ) * ‖u' - u‖ := by ring

private theorem bwdLinearProfile_lipschitzOnWith {N K : ℕ} (hK : 0 < K) (c : ClusterDist N K)
    {R β ν τ : ℝ} (hR : 0 < R) (hβ : 0 < β) (hνβ : ν < β) (_hτ : 0 ≤ τ)
    {u : Fin K → ℝ} (hanti : StrictAnti (unpackClusterY u))
    (hy_ub : unpackClusterY u ⟨0, hK⟩ + τ ≤ β * aMax R β ν)
    (hA_box : ∀ s ∈ Icc (-τ) 0,
      bwdLinearProfile β (clusterExpand c (unpackClusterY u)) (unpackClusterA hK u) s ∈
        Icc 0 (aMax R β ν)) :
    LipschitzOnWith (Real.toNNReal (β * aMax R β ν))
      (bwdLinearProfile β (clusterExpand c (unpackClusterY u)) (unpackClusterA hK u))
      (Icc (-τ) 0) := by
  have ha_pos := aMax_pos hR hνβ
  have hLipNN : Real.toNNReal (β * aMax R β ν) = ⟨β * aMax R β ν, mul_nonneg hβ.le ha_pos.le⟩ :=
    Real.toNNReal_of_nonneg (mul_nonneg hβ.le ha_pos.le)
  rw [hLipNN]
  set m₀ := meanConc (clusterExpand c (unpackClusterY u))
  set A₀ := unpackClusterA hK u
  have hy_nn : ∀ k, 0 ≤ unpackClusterY u k := fun k ↦ by
    have := hanti.antitone (show k ≤ ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ from by
      change k.1 ≤ K - 1; omega)
    simpa using this
  have hm₀_nn : 0 ≤ m₀ := meanConc_nonneg (clusterExpand_nonneg (c := c) hy_nn)
  have hm₀_le : m₀ ≤ unpackClusterY u ⟨0, hK⟩ :=
    meanConc_le_of_forall_le (c.N_pos hK) fun i ↦ by
      rw [clusterExpand_apply]; exact hanti.antitone (Nat.zero_le _)
  let g : ℝ → ℝ := bwdLinearProfile β (clusterExpand c (unpackClusterY u)) A₀
  refine (convex_Icc (-τ) 0).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (f := g) (f' := fun s ↦ (m₀ - s) - β * g s) ?_ ?_
  · intro s _
    have hint : IntervalIntegrable (fun t ↦ Real.exp (β * t) * (m₀ - t)) volume 0 s :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (continuous_const.sub continuous_id)).intervalIntegrable 0 s
    have hderiv := hasDerivAt_phiFlow_of_continuousOn (A₀ := A₀) hint isOpen_univ (mem_univ s)
      (continuous_const.sub continuous_id).continuousOn
    have hgd : ∀ v : ℝ, phiFlow β (fun t ↦ m₀ - t) v A₀ = g v :=
      fun v ↦ (bwdLinearProfile_def β (clusterExpand c (unpackClusterY u)) A₀ v).symm
    rw [hgd s] at hderiv
    rw [show (fun v : ℝ ↦ phiFlow β (fun t ↦ m₀ - t) v A₀) = g from funext hgd] at hderiv
    exact hderiv.hasDerivWithinAt
  · intro s hs
    change |(m₀ - s) - β * g s| ≤ β * aMax R β ν
    have hbox := hA_box s hs
    have h1 : 0 ≤ β * g s := mul_nonneg hβ.le hbox.1
    have h2 : β * g s ≤ β * aMax R β ν := mul_le_mul_of_nonneg_left hbox.2 hβ.le
    exact abs_le.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩

/-! ### 2. Implicit-Function Continuation and Finite-Dimensional MVT Contraction -/

/-- Implicit-function continuation and local uniform contraction of `returnPhi`:
if `(yFP, AFP)` is an exponentially stable partially synchronized fixed point at `τ = 0`, then
there exist `uCont : ℝ → (Fin K → ℝ)` (with `uCont 0 = packClusterState hK yFP (AFP 0)`,
`ContDiffAt ℝ ⊤ uCont 0`) and `τ₁, r₁, M, θ` (`θ ∈ (0, 1)`) such that for every `|τ| ≤ τ₁`,
every fixed point `w ∈ closedBall uFP r₁` of `returnPhi hK c R β ν τ` contracts all iterates
uniformly in `closedBall w r₁`, and in a neighborhood of `(0, uFP)` `uCont τ` is the unique fixed
point. -/
theorem exists_continuation_of_stable_zero {R β ν : ℝ} {N K : ℕ}
    (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν) (hcond : condOrder R β ν) (hK : 0 < K)
    (c : ClusterDist N K) (yFP : Fin K → ℝ) (AFP : ℝ → ℝ)
    (hFP : IsPartSyncFixedPoint R β ν 0 hK c yFP AFP)
    (hexp : IsExpStableInSubspace R β ν 0 hK c yFP AFP) :
    let uFP := packClusterState hK yFP (AFP 0)
    ∃ (uCont : ℝ → (Fin K → ℝ)) (τ₁ r₁ M θ : ℝ),
      uCont 0 = uFP ∧ ContDiffAt ℝ ⊤ uCont 0 ∧
      0 < τ₁ ∧ 0 < r₁ ∧ 1 ≤ M ∧ θ ∈ Ioo (0 : ℝ) 1 ∧
      (∀ τ, |τ| ≤ τ₁ → uCont τ ∈ Metric.ball uFP r₁ ∧
        returnPhi hK c R β ν τ (uCont τ) = uCont τ ∧
        ∀ w ∈ Metric.closedBall uFP (2 * r₁),
          returnPhi hK c R β ν τ w = w ↔ w = uCont τ) ∧
      (∀ τ, |τ| ≤ τ₁ → ∀ w ∈ Metric.closedBall uFP r₁,
        returnPhi hK c R β ν τ w = w →
          ∀ u ∈ Metric.closedBall w r₁, ∀ n : ℕ,
            ‖(returnPhi hK c R β ν τ)^[n] u - w‖ ≤ M * θ ^ n * ‖u - w‖) := by
  intro uFP
  obtain ⟨δ, hδ_pos, C, hC_pos, θ₀, hθ₀, hcontr⟩ :=
    (isExpStableInSubspace_zero_iff_returnPhi hR hβ hν hcond hK c yFP AFP hFP).mp hexp
  have hfix0 : returnPhi hK c R β ν 0 uFP = uFP :=
    (isPartSyncFixedPoint_zero_step_props hK c hR hβ hν hcond hFP).2
  have hΦ_cd : ContDiff ℝ ⊤ (fun p : ℝ × (Fin K → ℝ) ↦ returnPhi hK c R β ν p.1 p.2) :=
    contDiff_returnPhi hK c R β ν
  have hΦ0_cd : ContDiff ℝ ⊤ (returnPhi hK c R β ν 0) :=
    hΦ_cd.comp (contDiff_const.prodMk contDiff_id)
  let L₀ : (Fin K → ℝ) →L[ℝ] (Fin K → ℝ) := fderiv ℝ (returnPhi hK c R β ν 0) uFP
  have hΦ0_fd : HasFDerivAt (returnPhi hK c R β ν 0) L₀ uFP :=
    (hΦ0_cd.differentiable (by simp) uFP).hasFDerivAt
  have hpow_lim : Tendsto (fun m : ℕ ↦ C * θ₀ ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ₀.1.le hθ₀.2).const_mul C
  obtain ⟨m, hm_bd, hm_ge⟩ := ((hpow_lim.eventually
    (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).and (eventually_ge_atTop 1)).exists
  have hm_le : C * θ₀ ^ m ≤ 1 / 4 := le_of_lt hm_bd
  have hLm_le : ‖L₀ ^ m‖ ≤ 1 / 4 := by
    refine opNorm_fderiv_le_of_ball_bound (hasFDerivAt_iter_fixed hfix0 hΦ0_fd m) hδ_pos
      (by norm_num) fun u hu ↦ ?_
    rw [Function.IsFixedPt.iterate hfix0 m]
    exact (hcontr u hu m).trans (mul_le_mul_of_nonneg_right hm_le (norm_nonneg _))
  let F : ℝ × (Fin K → ℝ) → (Fin K → ℝ) := fun p ↦ returnPhi hK c R β ν p.1 p.2 - p.2
  have hF_cd : ContDiff ℝ ⊤ F := hΦ_cd.sub contDiff_snd
  have hF_at : ContDiffAt ℝ ⊤ F (0, uFP) := hF_cd.contDiffAt
  have hF_eq : fderiv ℝ F (0, uFP) ∘L ContinuousLinearMap.inr ℝ ℝ (Fin K → ℝ) =
      L₀ - ContinuousLinearMap.id ℝ (Fin K → ℝ) := by
    have hslice := fderiv_slice_eq (hF_cd.differentiable (by simp)) 0 uFP
    have hfd_sub : HasFDerivAt (fun w : Fin K → ℝ ↦ F (0, w))
        (L₀ - ContinuousLinearMap.id ℝ (Fin K → ℝ)) uFP := hΦ0_fd.sub (hasFDerivAt_id uFP)
    rw [← hslice, hfd_sub.fderiv]
  have hinj : Function.Injective
      (fderiv ℝ F (0, uFP) ∘L ContinuousLinearMap.inr ℝ ℝ (Fin K → ℝ)) := by
    rw [hF_eq, injective_iff_map_eq_zero]
    intro v hv
    rw [sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero] at hv
    have hpow : ∀ k : ℕ, (L₀ ^ k) v = v := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, hv]
    have hnorm : ‖v‖ ≤ (1 / 4) * ‖v‖ := by
      calc ‖v‖ = ‖(L₀ ^ m) v‖ := by rw [hpow m]
        _ ≤ ‖L₀ ^ m‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (1 / 4) * ‖v‖ := mul_le_mul_of_nonneg_right hLm_le (norm_nonneg _)
    exact norm_eq_zero.mp (by linarith [norm_nonneg v])
  have hinv : (fderiv ℝ F (0, uFP) ∘L ContinuousLinearMap.inr ℝ ℝ (Fin K → ℝ)).IsInvertible :=
    continuousLinearMap_isInvertible_of_injective hinj
  let uCont := hF_at.implicitFunction (by simp : (⊤ : WithTop ℕ∞) ≠ 0) hinv
  have hu0 : uCont 0 = uFP := hF_at.implicitFunction_apply_self _ _
  have hu_cd : ContDiffAt ℝ ⊤ uCont 0 := hF_at.contDiffAt_implicitFunction _ _
  have hu_uniq : ∀ᶠ p : ℝ × (Fin K → ℝ) in 𝓝 (0, uFP),
      returnPhi hK c R β ν p.1 p.2 = p.2 ↔ uCont p.1 = p.2 := by
    filter_upwards [hF_at.eventually_apply_eq_iff_implicitFunction _ _] with p hp
    have hF0 : F (0, uFP) = 0 := by simp [F, hfix0]
    rw [hF0] at hp
    change returnPhi hK c R β ν p.1 p.2 - p.2 = 0 ↔ _ at hp
    rwa [sub_eq_zero] at hp
  let G : ℕ → ℝ × (Fin K → ℝ) → (Fin K → ℝ) := fun k p ↦ (returnPhi hK c R β ν p.1)^[k] p.2
  have hG_cont : ∀ k : ℕ, Continuous (fun p : ℝ × (Fin K → ℝ) ↦
      fderiv ℝ (G k) p ∘L ContinuousLinearMap.inr ℝ ℝ (Fin K → ℝ)) := fun k ↦
    ((ContinuousLinearMap.compL ℝ (Fin K → ℝ) (ℝ × (Fin K → ℝ)) (Fin K → ℝ)).flip
      (ContinuousLinearMap.inr ℝ ℝ (Fin K → ℝ))).continuous.comp
      ((contDiff_iter_returnPhi hK c R β ν k).continuous_fderiv (by simp))
  have hGm_at0 : ‖fderiv ℝ (G m) (0, uFP) ∘L ContinuousLinearMap.inr ℝ ℝ (Fin K → ℝ)‖ ≤ 1 / 4 := by
    rw [← fderiv_slice_eq ((contDiff_iter_returnPhi hK c R β ν m).differentiable (by simp)) 0 uFP,
      (hasFDerivAt_iter_fixed hfix0 hΦ0_fd m).fderiv]
    exact hLm_le
  have hGm_nhds : ∀ᶠ p : ℝ × (Fin K → ℝ) in 𝓝 (0, uFP),
      ‖fderiv ℝ (G m) p ∘L ContinuousLinearMap.inr ℝ ℝ (Fin K → ℝ)‖ < 1 / 2 :=
    (hG_cont m).norm.continuousAt.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨η, hη_pos, hη_ball⟩ := Metric.mem_nhds_iff.mp (hu_uniq.and hGm_nhds)
  let r₁ : ℝ := η / 4
  let τ₀' : ℝ := η / 2
  have hr₁_pos : 0 < r₁ := by positivity
  have hτ₀'_pos : 0 < τ₀' := by positivity
  have hu_ball_nhds : ∀ᶠ τ : ℝ in 𝓝 (0 : ℝ), uCont τ ∈ Metric.ball uFP r₁ :=
    hu_cd.continuousAt.eventually (by rw [hu0]; exact Metric.ball_mem_nhds uFP hr₁_pos)
  obtain ⟨τ₁', hτ₁'_pos, hτ₁'_ball⟩ := Metric.mem_nhds_iff.mp hu_ball_nhds
  let τ₁ : ℝ := min τ₀' (τ₁' / 2)
  have hτ₁_pos : 0 < τ₁ := by positivity
  have hmem_η : ∀ τ, |τ| ≤ τ₁ → ∀ u ∈ Metric.closedBall uFP (2 * r₁),
      (τ, u) ∈ Metric.ball (0, uFP) η := fun τ hτ u hu ↦ by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero]
    exact max_lt (hτ.trans_lt ((min_le_left _ _).trans_lt (by dsimp [τ₀']; linarith)))
      ((Metric.mem_closedBall.mp hu).trans_lt (by dsimp [r₁]; linarith))
  have hcomp : IsCompact (Icc (-τ₁) τ₁ ×ˢ Metric.closedBall uFP (2 * r₁)) :=
    isCompact_Icc.prod (isCompact_closedBall uFP (2 * r₁))
  have hm_bdd : ∀ j < m, ∃ B : ℝ, ∀ p ∈ Icc (-τ₁) τ₁ ×ˢ Metric.closedBall uFP (2 * r₁),
      ‖fderiv ℝ (G j) p ∘L ContinuousLinearMap.inr ℝ ℝ (Fin K → ℝ)‖ ≤ B := fun j _ ↦
    hcomp.exists_bound_of_continuousOn (hG_cont j).continuousOn
  choose B hB using hm_bdd
  have hB_max : ∃ M : ℝ, 1 ≤ M ∧ ∀ j < m, ∀ τ, |τ| ≤ τ₁ → ∀ u ∈ Metric.closedBall uFP (2 * r₁),
      ‖fderiv ℝ ((returnPhi hK c R β ν τ)^[j]) u‖ ≤ M := by
    let s : Finset ℕ := Finset.range m
    let M₀ : ℝ := s.attach.sup' ⟨⟨0, Finset.mem_range.mpr hm_ge⟩, Finset.mem_attach _ _⟩
      fun j ↦ B j.1 (Finset.mem_range.mp j.2)
    refine ⟨max 1 M₀, le_max_left _ _, fun j hj τ hτ u hu ↦ ?_⟩
    rw [fderiv_slice_eq ((contDiff_iter_returnPhi hK c R β ν j).differentiable (by simp)) τ u]
    have hmem : (τ, u) ∈ Icc (-τ₁) τ₁ ×ˢ Metric.closedBall uFP (2 * r₁) :=
      ⟨abs_le.mp hτ, hu⟩
    have hB_le : B j hj ≤ M₀ := Finset.le_sup'
      (fun j' : {x // x ∈ s} ↦ B j'.1 (Finset.mem_range.mp j'.2))
      (Finset.mem_attach s ⟨j, Finset.mem_range.mpr hj⟩)
    exact (hB j hj (τ, u) hmem).trans (hB_le.trans (le_max_right _ _))
  obtain ⟨M₀, hM₀_ge, hM₀_bd⟩ := hB_max
  let θ : ℝ := Real.rpow (1 / 2) (1 / (m : ℝ))
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_ge
  have hθ_pos : 0 < θ := Real.rpow_pos_of_pos (by norm_num) _
  have hθ_lt : θ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have hθ_pow : θ ^ m = 1 / 2 := by
    dsimp [θ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), one_div_mul_cancel hm_pos.ne',
      Real.rpow_one]
  refine ⟨uCont, τ₁, r₁, 2 * M₀, θ, hu0, hu_cd, hτ₁_pos, hr₁_pos, by linarith,
    ⟨hθ_pos, hθ_lt⟩, ?_, ?_⟩
  · intro τ hτ
    have hu_mem : uCont τ ∈ Metric.ball uFP r₁ := hτ₁'_ball <| by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact hτ.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hτ₁'_pos))
    have hfix_τ : returnPhi hK c R β ν τ (uCont τ) = uCont τ := by
      have hp := (hη_ball (hmem_η τ hτ (uCont τ) (Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (by linarith) hu_mem)))).1
      exact hp.mpr rfl
    refine ⟨hu_mem, hfix_τ, fun w hw ↦ ?_⟩
    have hp := (hη_ball (hmem_η τ hτ w hw)).1
    exact hp.trans eq_comm
  · intro τ hτ w hw hfix_w u hu n
    have hsub_ball : Metric.closedBall w r₁ ⊆ Metric.closedBall uFP (2 * r₁) := fun z hz ↦ by
      rw [Metric.mem_closedBall] at hz hw ⊢
      linarith [dist_triangle z w uFP]
    have hLip_m : LipschitzOnWith (1 / 2 : ℝ≥0) ((returnPhi hK c R β ν τ)^[m])
        (Metric.closedBall uFP (2 * r₁)) := by
      refine (convex_closedBall uFP (2 * r₁)).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
        (fun x _ ↦ (((contDiff_iter_returnPhi hK c R β ν m).comp
          (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
          x).hasFDerivAt.hasFDerivWithinAt)
        fun x hx ↦ ?_
      change ‖fderiv ℝ ((returnPhi hK c R β ν τ)^[m]) x‖ ≤ ((1 / 2 : ℝ≥0) : ℝ)
      rw [fderiv_slice_eq ((contDiff_iter_returnPhi hK c R β ν m).differentiable (by simp)) τ x]
      exact (hη_ball (hmem_η τ hτ x hx)).2.le
    have hLip_j : ∀ j < m, LipschitzOnWith ⟨M₀, by linarith⟩ ((returnPhi hK c R β ν τ)^[j])
        (Metric.closedBall uFP (2 * r₁)) := fun j hj ↦ by
      refine (convex_closedBall uFP (2 * r₁)).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
        (fun x _ ↦ (((contDiff_iter_returnPhi hK c R β ν j).comp
          (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
          x).hasFDerivAt.hasFDerivWithinAt)
        fun x hx ↦ hM₀_bd j hj τ hτ x hx
    have hkm : ∀ k : ℕ, (returnPhi hK c R β ν τ)^[k * m] u ∈ Metric.closedBall w r₁ ∧
        ‖(returnPhi hK c R β ν τ)^[k * m] u - w‖ ≤ (1 / 2 : ℝ) ^ k * ‖u - w‖ := by
      intro k; induction k with
      | zero => refine ⟨by simpa using hu, by simp⟩
      | succ k ih =>
        rw [Nat.succ_mul, add_comm, Function.iterate_add_apply]
        have hfix_m : (returnPhi hK c R β ν τ)^[m] w = w := Function.IsFixedPt.iterate hfix_w m
        have hdist : ‖(returnPhi hK c R β ν τ)^[m] ((returnPhi hK c R β ν τ)^[k * m] u) - w‖ ≤
            (1 / 2 : ℝ) * ‖(returnPhi hK c R β ν τ)^[k * m] u - w‖ := by
          conv_lhs => rw [← hfix_m]
          rw [← dist_eq_norm, ← dist_eq_norm]
          exact hLip_m.dist_le_mul _ (hsub_ball ih.1) w
            (hsub_ball (Metric.mem_closedBall_self hr₁_pos.le))
        have hbd : ‖(returnPhi hK c R β ν τ)^[m] ((returnPhi hK c R β ν τ)^[k * m] u) - w‖ ≤
            (1 / 2 : ℝ) ^ (k + 1) * ‖u - w‖ := by
          calc ‖(returnPhi hK c R β ν τ)^[m] ((returnPhi hK c R β ν τ)^[k * m] u) - w‖
              ≤ (1 / 2 : ℝ) * ‖(returnPhi hK c R β ν τ)^[k * m] u - w‖ := hdist
            _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * ‖u - w‖) :=
                mul_le_mul_of_nonneg_left ih.2 (by norm_num)
            _ = (1 / 2 : ℝ) ^ (k + 1) * ‖u - w‖ := by ring
        refine ⟨?_, hbd⟩
        rw [Metric.mem_closedBall, dist_eq_norm]
        have huw : ‖u - w‖ ≤ r₁ := by simpa [dist_eq_norm] using hu
        calc _ ≤ (1 / 2 : ℝ) ^ (k + 1) * ‖u - w‖ := hbd
          _ ≤ 1 * r₁ := mul_le_mul (pow_le_one₀ (by norm_num) (by norm_num)) huw (norm_nonneg _)
              zero_le_one
          _ = r₁ := one_mul r₁
    let k := n / m
    let r := n % m
    have hr_lt : r < m := Nat.mod_lt n hm_ge
    have hnr : r + k * m = n := by rw [add_comm, mul_comm]; exact Nat.div_add_mod n m
    have hit : (returnPhi hK c R β ν τ)^[n] u =
        (returnPhi hK c R β ν τ)^[r] ((returnPhi hK c R β ν τ)^[k * m] u) := by
      rw [← hnr, Function.iterate_add_apply]
    have hfix_r : (returnPhi hK c R β ν τ)^[r] w = w := Function.IsFixedPt.iterate hfix_w r
    have hdist_r : ‖(returnPhi hK c R β ν τ)^[n] u - w‖ ≤
        M₀ * ‖(returnPhi hK c R β ν τ)^[k * m] u - w‖ := by
      rw [hit]; conv_lhs => rw [← hfix_r]
      rw [← dist_eq_norm, ← dist_eq_norm]
      exact (hLip_j r hr_lt).dist_le_mul _ (hsub_ball (hkm k).1) w
        (hsub_ball (Metric.mem_closedBall_self hr₁_pos.le))
    have hpow_le : (1 / 2 : ℝ) ^ k ≤ 2 * θ ^ n := by
      have hn_le : n ≤ k * m + m := by linarith [Nat.lt_div_mul_add (a := n) hm_ge]
      have h1 : θ ^ (k * m + m) ≤ θ ^ n := pow_le_pow_of_le_one hθ_pos.le hθ_lt.le hn_le
      have h2 : θ ^ (k * m + m) = (1 / 2 : ℝ) ^ k * (1 / 2) := by
        rw [pow_add, pow_mul', hθ_pow]
      linarith
    calc ‖(returnPhi hK c R β ν τ)^[n] u - w‖
        ≤ M₀ * ((1 / 2 : ℝ) ^ k * ‖u - w‖) :=
          hdist_r.trans (mul_le_mul_of_nonneg_left (hkm k).2 (by linarith))
      _ ≤ M₀ * ((2 * θ ^ n) * ‖u - w‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _))
            (by linarith)
      _ = (2 * M₀) * θ ^ n * ‖u - w‖ := by ring

/-! ### 3. Lifting Finite-Dimensional Fixed Points & Contraction to `IsExpStableSmearing` -/

private theorem returnMapClusterA_eq_bwdLinearProfile_of_max_lt {R β ν τ : ℝ} {N K : ℕ}
    (hK : 0 < K) (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν) (hcond : condOrder R β ν) (hτ : 0 ≤ τ)
    (c : ClusterDist N K) {y₀ : Fin K → ℝ} {A_init : ℝ → ℝ}
    (hy₀_Q : ∀ k, y₀ k ∈ Icc 0 (R + ν * aMax R β ν))
    (hA_Q : ∀ s ∈ Icc (-τ) 0, A_init s ∈ Icc 0 (aMax R β ν))
    (hA_lip : LipschitzOnWith (Real.toNNReal (β * aMax R β ν)) A_init (Icc (-τ) 0))
    (hy₀_last : y₀ ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ = 0)
    (hno : y₀ ⟨0, hK⟩ < returnTime R ν τ A_init - τ)
    (hmax_0 : maxConc hK y₀ = y₀ ⟨0, hK⟩) :
    let y₁ := returnMapClusterY c R β ν τ y₀ A_init
    let A₁ := returnMapClusterA c R β ν τ y₀ A_init
    (∀ k, y₁ k ∈ Icc 0 (R + ν * aMax R β ν)) ∧
    y₁ ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ = 0 ∧
    (∀ s ∈ Icc (-τ) 0, A₁ s ∈ Icc 0 (aMax R β ν)) ∧
    (∀ s ∈ Icc (-τ) 0, A₁ s = bwdLinearProfile β (clusterExpand c y₁) (A₁ 0) s) := by
  intro y₁ A₁
  have hN := c.N_pos hK
  have hνβ := condOrder_lt_beta hR hβ hcond
  have hLipNN : Real.toNNReal (β * aMax R β ν) =
      ⟨β * aMax R β ν, mul_nonneg hβ.le (aMax_pos hR hνβ).le⟩ :=
    Real.toNNReal_of_nonneg (mul_nonneg hβ.le (aMax_pos hR hνβ).le)
  let x₀ := clusterExpand c y₀
  have hx₀_Q : ∀ i, x₀ i ∈ Icc 0 (R + ν * aMax R β ν) := clusterExpand_mem_Icc hy₀_Q
  have hx₀_last : x₀ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = 0 := by
    dsimp [x₀]; rw [clusterExpand_last hK hN, hy₀_last]
  have hmax_lt : maxConc hN x₀ < R + ν * A_init (-τ) := by
    dsimp [x₀]; rw [maxConc_clusterExpand hK, hmax_0, ← returnTime_def]; linarith
  let x := dfTrajX R β ν τ x₀ A_init
  let A := dfTrajA R β ν τ x₀ A_init
  let tR := returnTime R ν τ A_init
  have htraj := isDFTrajectory_dfTraj (β := β) hN hR hν.le hτ
    (fun i ↦ (hx₀_Q i).1) (fun s hs ↦ (hA_Q s hs).1)
  obtain ⟨hQx, hQA⟩ := isDFTrajectory_mem_box hN hR hν hνβ hτ htraj hx₀_Q hA_Q
  have hord := firingMap_order_preserved hN hR hν hνβ hcond hτ htraj hx₀_Q hA_Q
    (hLipNN ▸ hA_lip) hx₀_last hmax_lt
  have htR_ge : R ≤ tR := by
    dsimp [tR]; rw [returnTime_def]
    linarith [mul_nonneg hν.le (hA_Q (-τ) ⟨le_rfl, neg_nonpos.mpr hτ⟩).1]
  have hy₁_x : clusterExpand c y₁ = x tR := by
    have h1 := returnMapClusterIter_eq_returnMapIter (β := β) hK hR hν.le hτ c
      (fun k ↦ (hy₀_Q k).1) (fun s hs ↦ (hA_Q s hs).1) 1
    simpa [returnMapClusterIter_succ, returnMapIter_succ, returnMapTrajX_def, x, tR, y₁, x₀]
      using h1.1.symm
  refine ⟨fun k ↦ ?_, ?_, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · have hq := hQx tR (by linarith) (clusterRep c k)
    simpa [y₁, returnMapClusterY_apply, returnMapTrajX_def, x, tR, x₀] using hq
  · dsimp [y₁, tR, x₀]; rw [returnMapClusterY_apply, returnMapTrajX_def, returnTime_def]
    exact (hord.2.2.2.2.1 (clusterRep c ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩)).mpr
      (by simpa [x₀, clusterExpand_clusterRep] using hy₀_last)
  · have hqa := hQA (tR + s) (by linarith [hs.1, hno, (hy₀_Q ⟨0, hK⟩).1])
    simpa [A₁, returnMapClusterA_apply, A, tR, x₀] using hqa
  · have hs₀_nn : 0 ≤ tR + s := by linarith [(hy₀_Q ⟨0, hK⟩).1, hmax_0, hno, hs.1]
    have hno_u : ∀ j : Fin N, ∀ u ∈ Ioo (tR + s) tR, x u j ≠ 0 := fun j u hu hzero ↦ by
      obtain ⟨k, hk⟩ :=
        (htraj.x_eq_zero_iff_exists_firingSeq hR hν.le j (hs₀_nn.trans hu.1.le)).mp hzero
      cases k with
      | zero =>
        rw [hk, firingSeq_zero] at hu
        have hle := le_maxConc hN x₀ j
        rw [show maxConc hN x₀ = y₀ ⟨0, hK⟩ from by
          dsimp [x₀]; rw [maxConc_clusterExpand hK, hmax_0]] at hle
        linarith [hs.1, hu.1]
      | succ k =>
        have hge := (firingSeq_strictMono hR hν.le (hx₀_Q j).1 htraj.A_nonneg).monotone
          (Nat.succ_le_succ (Nat.zero_le k))
        have h1 := (hord.1 j).2.1
        rw [← returnTime_def] at h1
        linarith [hu.2, hk]
    have hb :=
      traj_bwdLinearProfile_of_no_firing hN htraj hR hν.le hs₀_nn (by linarith [hs.2]) hno_u
    simpa [A₁, returnMapClusterA_apply, hy₁_x, x, A, tR, add_sub_cancel_left] using hb

private theorem partSync_near_zero_lift {R β ν : ℝ} {N K : ℕ}
    (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν) (hcond : condOrder R β ν) (hK : 0 < K)
    (c : ClusterDist N K) (yFP : Fin K → ℝ) (AFP : ℝ → ℝ)
    (hFP : IsPartSyncFixedPoint R β ν 0 hK c yFP AFP)
    (hderiv0 : clusterPrefixMean hK c (packClusterState hK yFP (AFP 0)) - β * AFP 0 < 0) :
    let uFP := packClusterState hK yFP (AFP 0)
    ∃ τ_p > 0, τ_p ≤ R / 2 ∧ ∃ r_p > 0,
      ∀ τ ∈ Ioo 0 τ_p, ∀ w ∈ Metric.ball uFP r_p,
        returnPhi hK c R β ν τ w = w →
        (∃ (δ_fin M_fin θ_fin : ℝ), 0 < δ_fin ∧ 1 ≤ M_fin ∧ θ_fin ∈ Ioo (0 : ℝ) 1 ∧
          ∀ u ∈ Metric.closedBall w δ_fin, ∀ n : ℕ,
            ‖(returnPhi hK c R β ν τ)^[n] u - w‖ ≤ M_fin * θ_fin ^ n * ‖u - w‖) →
        let y_w := unpackClusterY w
        let A_w := bwdLinearProfile β (clusterExpand c y_w) (unpackClusterA hK w)
        ∀ (q : ℕ) (hq : 0 < q),
          IsPartSyncFixedPoint R β ν τ hK (clusterScale c q hq) y_w A_w ∧
          IsExpStableInSubspace R β ν τ hK (clusterScale c q hq) y_w A_w ∧
          IsExpStableSmearing R β ν τ hK (clusterScale c q hq) y_w A_w := by
  intro uFP
  have hN := c.N_pos hK
  have hνβ := condOrder_lt_beta hR hβ hcond
  have h0mem : (0 : ℝ) ∈ Icc (-(0 : ℝ)) 0 := ⟨neg_zero.le, le_rfl⟩
  have hA0_pos : 0 < AFP 0 := hFP.A_pos hR hβ hν hνβ le_rfl hR 0 h0mem
  have hA0_lt : AFP 0 < aMax R β ν := hFP.A_lt_aMax hR hβ hν hνβ le_rfl hR 0 h0mem
  let η_A : ℝ := min (AFP 0 / 2) ((aMax R β ν - AFP 0) / 2)
  have hηA_pos : 0 < η_A := lt_min (half_pos hA0_pos) (half_pos (sub_pos.mpr hA0_lt))
  have hmax0_lt : yFP ⟨0, hK⟩ < R + ν * AFP 0 := by
    simpa [returnTime_def, neg_zero] using hFP.max_lt_returnTime
  have hRνA_lt : R + ν * AFP 0 < β * aMax R β ν := by
    rw [← add_mul_aMax_eq (R := R) hνβ]
    linarith [mul_lt_mul_of_pos_left hA0_lt hν]
  let η_T : ℝ := (R + ν * AFP 0 - yFP ⟨0, hK⟩) / 2
  have hηT_pos : 0 < η_T := half_pos (sub_pos.mpr hmax0_lt)
  let errA : ℝ × (Fin K → ℝ) → ℝ := fun p ↦
    |unpackClusterA hK p.2 - AFP 0| * Real.exp (β * max p.1 0) +
      AFP 0 * (Real.exp (β * max p.1 0) - 1) +
      max p.1 0 * (|clusterPrefixMean hK c p.2| + max p.1 0) * Real.exp (β * max p.1 0)
  have hm_lip : LipschitzWith 1 (clusterPrefixMean hK c) :=
    LipschitzWith.of_dist_le_mul fun u' u ↦ by
      simpa [Real.dist_eq, dist_eq_norm] using abs_clusterPrefixMean_sub_le hK c u' u
  have hm_c : Continuous (fun p : ℝ × (Fin K → ℝ) ↦ clusterPrefixMean hK c p.2) :=
    hm_lip.continuous.comp continuous_snd
  have herrA_cont : Continuous errA := by
    have hA_c : Continuous (fun p : ℝ × (Fin K → ℝ) ↦ unpackClusterA hK p.2) := by
      simp only [unpackClusterA_def]; exact continuous_pi_iff.mp continuous_snd _
    have hexp_c : Continuous (fun p : ℝ × (Fin K → ℝ) ↦ Real.exp (β * max p.1 0)) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_fst.max continuous_const))
    exact (((hA_c.sub continuous_const).abs.mul hexp_c).add
      (continuous_const.mul (hexp_c.sub continuous_const))).add
      (((continuous_fst.max continuous_const).mul
        (hm_c.abs.add (continuous_fst.max continuous_const))).mul hexp_c)
  have herrA_0 : errA (0, uFP) = 0 := by simp [errA, uFP]
  have herrA_nhds : ∀ᶠ p : ℝ × (Fin K → ℝ) in 𝓝 (0, uFP), errA p < η_A :=
    herrA_cont.continuousAt.eventually (by rw [herrA_0]; exact Iio_mem_nhds hηA_pos)
  have hy_cont : ∀ k : Fin K,
      Continuous (fun p : ℝ × (Fin K → ℝ) ↦ unpackClusterY p.2 k) := fun k ↦ by
    by_cases hk : k.1 < K - 1
    · simpa [unpackClusterY_apply, hk] using continuous_pi_iff.mp continuous_snd k
    · simpa [unpackClusterY_apply, hk] using continuous_const
  have hev_anti : ∀ᶠ p : ℝ × (Fin K → ℝ) in 𝓝 (0, uFP), StrictAnti (unpackClusterY p.2) := by
    have hpair : ∀ q : Fin K × Fin K, ∀ᶠ p : ℝ × (Fin K → ℝ) in 𝓝 (0, uFP),
        q.1 < q.2 → unpackClusterY p.2 q.2 < unpackClusterY p.2 q.1 := fun q ↦ by
      by_cases hlt : q.1 < q.2
      · have h0 : unpackClusterY uFP q.2 < unpackClusterY uFP q.1 := by
          dsimp [uFP]; rw [unpackClusterY_packClusterState hK hFP.last_zero]
          exact hFP.strictAnti hlt
        filter_upwards [(hy_cont q.2).continuousAt.eventually_lt (hy_cont q.1).continuousAt h0]
          with p hp _ using hp
      · exact Eventually.of_forall fun _ h ↦ absurd h hlt
    filter_upwards [eventually_all.mpr hpair] with p hp a b hab using hp (a, b) hab
  have hev_ub : ∀ᶠ p : ℝ × (Fin K → ℝ) in 𝓝 (0, uFP),
      unpackClusterY p.2 ⟨0, hK⟩ + p.1 < β * aMax R β ν := by
    have h0 : unpackClusterY uFP ⟨0, hK⟩ + (0 : ℝ) < β * aMax R β ν := by
      dsimp [uFP]; rw [unpackClusterY_packClusterState hK hFP.last_zero, add_zero]
      exact hmax0_lt.trans hRνA_lt
    exact ((hy_cont ⟨0, hK⟩).add continuous_fst).continuousAt.eventually_lt continuousAt_const h0
  have hbwd_cont : Continuous (fun p : ℝ × (Fin K → ℝ) ↦
      bwdAffineEval β (clusterPrefixMean hK c p.2) p.1 (unpackClusterA hK p.2)) := by
    simp only [bwdAffineEval_def, unpackClusterA_def]
    have hA_c : Continuous (fun p : ℝ × (Fin K → ℝ) ↦ p.2 ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩) :=
      continuous_pi_iff.mp continuous_snd _
    have hexp : Continuous (fun p : ℝ × (Fin K → ℝ) ↦ Real.exp (β * p.1)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_fst)
    exact ((hA_c.mul hexp).sub
      (((hm_c.div_const β).add continuous_const).mul (hexp.sub continuous_const))).add
      (continuous_fst.div_const β)
  have hev_ret : ∀ᶠ p : ℝ × (Fin K → ℝ) in 𝓝 (0, uFP),
      η_T < R + ν * bwdAffineEval β (clusterPrefixMean hK c p.2) p.1 (unpackClusterA hK p.2) -
        p.1 - unpackClusterY p.2 ⟨0, hK⟩ := by
    have h0 : η_T < R + ν * bwdAffineEval β (clusterPrefixMean hK c uFP) 0 (unpackClusterA hK uFP) -
        0 - unpackClusterY uFP ⟨0, hK⟩ := by
      dsimp [uFP]
      rw [bwdAffineEval_zero_tau, unpackClusterA_packClusterState,
        unpackClusterY_packClusterState hK hFP.last_zero]
      dsimp [η_T]; linarith
    exact continuousAt_const.eventually_lt
      ((((continuous_const.add (continuous_const.mul hbwd_cont)).sub continuous_fst).sub
        (hy_cont ⟨0, hK⟩)).continuousAt) h0
  have hev_deriv : ∀ᶠ p : ℝ × (Fin K → ℝ) in 𝓝 (0, uFP),
      clusterPrefixMean hK c p.2 + p.1 -
        β * bwdAffineEval β (clusterPrefixMean hK c p.2) p.1 (unpackClusterA hK p.2) < 0 := by
    have h0 : clusterPrefixMean hK c uFP + 0 -
        β * bwdAffineEval β (clusterPrefixMean hK c uFP) 0 (unpackClusterA hK uFP) < 0 := by
      dsimp [uFP]
      rw [bwdAffineEval_zero_tau, unpackClusterA_packClusterState, add_zero]
      exact hderiv0
    exact ((hm_c.add continuous_fst).sub
      (continuous_const.mul hbwd_cont)).continuousAt.eventually_lt continuousAt_const h0
  have hev_phi := eventually_returnPhi_eq_returnMapCluster hK c hR hβ hν hcond hFP
  obtain ⟨δ_p, hδp_pos, hball⟩ := Metric.mem_nhds_iff.mp
    (herrA_nhds.and (hev_anti.and (hev_ub.and (hev_ret.and (hev_deriv.and hev_phi)))))
  let τ_p : ℝ := min (δ_p / 2) (R / 2)
  let r_p : ℝ := δ_p / 2
  have hrp_pos : 0 < r_p := by positivity
  refine ⟨τ_p, by positivity, min_le_right _ _, r_p, hrp_pos,
    fun τ hτ w hw hfix_w ⟨δ_fin, M_fin, θ_fin, hδfin_pos, hMfin_ge, hθfin_mem, hcontr⟩ ↦ ?_⟩
  have hmem_dp : ∀ v ∈ Metric.ball uFP (2 * r_p), (τ, v) ∈ Metric.ball (0, uFP) δ_p := fun v hv ↦ by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hτ.1]
    exact max_lt (hτ.2.trans_le (min_le_left _ _ |>.trans (by linarith)))
      ((Metric.mem_ball.mp hv).trans_le (by dsimp [r_p]; linarith))
  have hprops_w := hball (hmem_dp w (Metric.ball_subset_ball (by linarith) hw))
  obtain ⟨herr_w, hanti_w, hub_w, hret_w, hderiv_w, hphi_w⟩ := hprops_w
  intro y_w A_w
  have hAw_bd : ∀ s ∈ Icc (-τ) 0, |A_w s - AFP 0| ≤ errA (τ, w) := fun s hs ↦ by
    let t := -s
    have ht0 : 0 ≤ t := by dsimp [t]; linarith [hs.2]
    have htτ : t ≤ τ := by dsimp [t]; linarith [hs.1]
    have hst : s = -t := by dsimp [t]; ring
    rw [show A_w s = bwdLinearProfile β (clusterExpand c y_w) (unpackClusterA hK w) (-t) by
      rw [← hst]]
    rw [bwdLinearProfile_neg_eq, meanConc_clusterExpand_unpackClusterY hK c w]
    set mw := clusterPrefixMean hK c w
    set aw := unpackClusterA hK w
    have hτ0 : 0 ≤ τ := hτ.1.le
    have hint : |∫ r in (0 : ℝ)..t, Real.exp (-β * r) * (mw + r)| ≤ τ * (|mw| + τ) := by
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
        (C := |mw| + τ) (f := fun r ↦ Real.exp (-β * r) * (mw + r)) fun r hr ↦ by
          rw [uIoc_of_le ht0] at hr
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          have hmr : |mw + r| ≤ |mw| + τ := (abs_add_le mw r).trans
            (add_le_add le_rfl (show |r| ≤ τ from
              abs_le.mpr ⟨by linarith [hr.1, hτ.1], by linarith [hr.2, htτ]⟩))
          exact (mul_le_of_le_one_left (by positivity)
            (Real.exp_le_one_iff.mpr (by nlinarith [hr.1]))).trans hmr
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht0] at hnorm
      exact hnorm.trans ((mul_le_mul_of_nonneg_left htτ (by positivity)).trans_eq (mul_comm _ _))
    have htri : |(aw - ∫ r in (0 : ℝ)..t, Real.exp (-β * r) * (mw + r)) * Real.exp (β * t) -
        AFP 0| ≤ |aw - AFP 0| * Real.exp (β * t) + AFP 0 * (Real.exp (β * t) - 1) +
        (τ * (|mw| + τ)) * Real.exp (β * t) := by
      have hsplit : (aw - ∫ r in (0 : ℝ)..t, Real.exp (-β * r) * (mw + r)) * Real.exp (β * t) -
          AFP 0 = ((aw - AFP 0) * Real.exp (β * t) + AFP 0 * (Real.exp (β * t) - 1)) -
          (∫ r in (0 : ℝ)..t, Real.exp (-β * r) * (mw + r)) * Real.exp (β * t) := by ring
      rw [hsplit]
      calc |((aw - AFP 0) * Real.exp (β * t) + AFP 0 * (Real.exp (β * t) - 1)) -
              (∫ r in (0 : ℝ)..t, Real.exp (-β * r) * (mw + r)) * Real.exp (β * t)|
          ≤ |(aw - AFP 0) * Real.exp (β * t) + AFP 0 * (Real.exp (β * t) - 1)| +
              |(∫ r in (0 : ℝ)..t, Real.exp (-β * r) * (mw + r)) * Real.exp (β * t)| :=
            abs_sub _ _
        _ ≤ (|(aw - AFP 0) * Real.exp (β * t)| + |AFP 0 * (Real.exp (β * t) - 1)|) +
              |(∫ r in (0 : ℝ)..t, Real.exp (-β * r) * (mw + r)) * Real.exp (β * t)| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ ≤ _ := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hA0_pos,
              abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hβ.le ht0)))]
            linarith [mul_le_mul_of_nonneg_right hint (Real.exp_pos (β * t)).le]
    have hexp_le : Real.exp (β * t) ≤ Real.exp (β * max τ 0) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (htτ.trans (le_max_left _ _)) hβ.le)
    have hmax_eq : max τ 0 = τ := max_eq_left hτ.1.le
    dsimp [errA]; rw [hmax_eq]
    have hexp_τ : Real.exp (β * t) ≤ Real.exp (β * τ) := hmax_eq ▸ hexp_le
    have hstep1 : |aw - AFP 0| * Real.exp (β * t) ≤ |aw - AFP 0| * Real.exp (β * τ) :=
      mul_le_mul_of_nonneg_left hexp_τ (abs_nonneg _)
    have hstep2 : AFP 0 * (Real.exp (β * t) - 1) ≤ AFP 0 * (Real.exp (β * τ) - 1) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right hexp_τ 1) hA0_pos.le
    have hstep3 : (τ * (|mw| + τ)) * Real.exp (β * t) ≤ (τ * (|mw| + τ)) * Real.exp (β * τ) :=
      mul_le_mul_of_nonneg_left hexp_τ (by positivity)
    linarith [htri]
  have hAw_box : ∀ s ∈ Icc (-τ) 0, A_w s ∈ Ioo (AFP 0 - η_A) (AFP 0 + η_A) := fun s hs ↦ by
    have h1 := (abs_lt.mp ((hAw_bd s hs).trans_lt herr_w))
    exact ⟨by linarith, by linarith⟩
  have hAw_in : ∀ s ∈ Icc (-τ) 0, A_w s ∈ Icc 0 (aMax R β ν) := fun s hs ↦
    ⟨by have := (hAw_box s hs).1; have := (min_le_left (AFP 0 / 2) ((aMax R β ν - AFP 0) / 2));
        linarith,
     by have := (hAw_box s hs).2; have := (min_le_right (AFP 0 / 2) ((aMax R β ν - AFP 0) / 2));
        linarith⟩
  have hAw_lip : LipschitzOnWith (Real.toNNReal (β * aMax R β ν)) A_w (Icc (-τ) 0) :=
    bwdLinearProfile_lipschitzOnWith hK c hR hβ hνβ hτ.1.le hanti_w hub_w.le hAw_in
  have hyw_nn : ∀ k, 0 ≤ y_w k := fun k ↦ by
    have := hanti_w.antitone (show k ≤ ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ from by
      change k.1 ≤ K - 1; omega)
    simpa [y_w] using this
  have hAw_neg : A_w (-τ) = bwdAffineEval β (clusterPrefixMean hK c w) τ (unpackClusterA hK w) :=
    bwdLinearProfile_neg_eq_bwdAffineEval hK c hβ.ne' τ w
  have hyw_T : y_w ⟨0, hK⟩ < returnTime R ν τ A_w - τ := by
    rw [returnTime_def, hAw_neg]; linarith
  have hyw_box : ∀ k : Fin K, y_w k ∈ Icc 0 (R + ν * aMax R β ν) := fun k ↦ by
    refine ⟨hyw_nn k, ?_⟩
    have hle : y_w k ≤ y_w ⟨0, hK⟩ :=
      hanti_w.antitone (show (⟨0, hK⟩ : Fin K) ≤ k from Nat.zero_le _)
    have htR_ub : returnTime R ν τ A_w ≤ R + ν * aMax R β ν := by
      rw [returnTime_def]
      linarith [mul_le_mul_of_nonneg_left (hAw_in (-τ) ⟨le_rfl, neg_nonpos.mpr hτ.1.le⟩).2 hν.le]
    linarith [hτ.1]
  have hret_w_eq := hphi_w hτ.1.le
  rw [hfix_w] at hret_w_eq
  have hFP_c : IsPartSyncFixedPoint R β ν τ hK c y_w A_w :=
    { last_zero := unpackClusterY_last hK w
      strictAnti := hanti_w
      y_mem_box := hyw_box
      A_mem_box := hAw_in
      A_lip := hAw_lip
      max_lt_returnTime := by linarith [hτ.1]
      fixed_y := hret_w_eq.1.symm
      fixed_A := fun s hs ↦ hret_w_eq.2 s hs }
  have hderiv_w' : meanConc (clusterExpand c y_w) + τ - β * A_w (-τ) < 0 := by
    rw [meanConc_clusterExpand_unpackClusterY hK c w, hAw_neg]; exact hderiv_w
  have hτR : τ < R := lt_trans (lt_of_lt_of_le hτ.2 (min_le_right _ _)) (half_lt_self hR)
  have hexp_c : IsExpStableInSubspace R β ν τ hK c y_w A_w := by
    let L_lip : ℝ := lipContConst R β ν τ
    have hL_pos : 0 < L_lip := lipContConst_pos hR hβ hν hνβ
    let ε₀ : ℝ := min (η_A / 2) (min (η_T / (2 * (1 + ν)))
      (min (δ_fin / (2 * M_fin * L_lip)) (r_p / (2 * M_fin * L_lip))))
    have hε₀_pos : 0 < ε₀ := by positivity
    let C_bwd : ℝ := Real.exp (β * τ) * (1 + τ)
    let C₂ : ℝ := max 1 (C_bwd * M_fin * L_lip / θ_fin)
    have hC₂_pos : 0 < C₂ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine (isExpStableInSubspace_iff hK c y_w A_w).mpr
      ⟨ε₀, hε₀_pos, C₂, hC₂_pos, θ_fin, hθfin_mem, ?_⟩
    intro ε hε y A_init hlast hy hA hLip hdist n
    have hy_pre : prefixSupNorm (K - 1) (Nat.sub_le K 1) (y - y_w) ≤ ε :=
      (le_max_left _ _).trans hdist
    have hA_sup : supNormShiftDiff A_init 0 A_w 0 τ ≤ ε := (le_max_right _ _).trans hdist
    have hA_cont : ContinuousOn (fun s ↦ A_init (0 + s) - A_w (0 + s)) (Icc (-τ) 0) := by
      simpa only [zero_add] using continuousOn_sub_of_lipschitzOnWith hLip hAw_lip
    have hA_box : ∀ s ∈ Icc (-τ) 0, A_init s ∈ Icc 0 (aMax R β ν) := fun s hs ↦ by
      have ha := abs_le_supNormShiftDiff hA_cont hs; simp only [zero_add] at ha
      have h1 := (le_abs_self _).trans (ha.trans hA_sup)
      have h2 := (hAw_box s hs).2
      have h3 := min_le_right (AFP 0 / 2) ((aMax R β ν - AFP 0) / 2)
      have h4 : ε ≤ η_A / 2 := hε.2.le.trans (min_le_left _ _)
      exact ⟨hA s hs, by linarith⟩
    have hy_ub : ∀ k : Fin K, y k ≤ y_w ⟨0, hK⟩ + ε := fun k ↦ by
      by_cases hk : k.1 < K - 1
      · have ha := abs_le_prefixSupNorm (Nat.sub_le K 1) (y - y_w) ⟨k.1, hk⟩
        rw [show Fin.castLE (Nat.sub_le K 1) ⟨k.1, hk⟩ = k from rfl, Pi.sub_apply] at ha
        linarith [(le_abs_self _).trans (ha.trans hy_pre),
          hanti_w.antitone (show (⟨0, hK⟩ : Fin K) ≤ k from Nat.zero_le _)]
      · have hkeq : k = ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ :=
          Fin.ext (by dsimp; have := k.isLt; omega)
        rw [hkeq, hlast]; linarith [hyw_nn ⟨0, hK⟩, hε.1]
    have hε_ηT : ε + ν * ε < η_T := by
      have h1 : ε ≤ η_T / (2 * (1 + ν)) :=
        hε.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
      have h2 := (le_div_iff₀ (by positivity : 0 < 2 * (1 + ν))).mp h1
      linarith
    have hret_w' : η_T < returnTime R ν τ A_w - τ - y_w ⟨0, hK⟩ := by
      dsimp only [y_w] at ⊢; dsimp only at hret_w
      rw [returnTime_def, hAw_neg]; exact hret_w
    have hy_box : ∀ k : Fin K, y k ∈ Icc 0 (R + ν * aMax R β ν) := fun k ↦ by
      refine ⟨hy k, ?_⟩
      have hAw_ub := (hAw_in (-τ) ⟨le_rfl, neg_nonpos.mpr hτ.1.le⟩).2
      have hT_ub : returnTime R ν τ A_w ≤ R + ν * aMax R β ν := by
        rw [returnTime_def]; linarith [mul_le_mul_of_nonneg_left hAw_ub hν.le]
      linarith [hy_ub k, hret_w', hε_ηT, hT_ub, hτ.1, mul_pos hν hε.1]
    have hA_diff_mτ : |A_init (-τ) - A_w (-τ)| ≤ ε := by
      have ha := abs_le_supNormShiftDiff hA_cont ⟨le_rfl, neg_nonpos.mpr hτ.1.le⟩
      simpa only [zero_add] using ha.trans hA_sup
    have htR_diff : returnTime R ν τ A_w - ν * ε ≤ returnTime R ν τ A_init := by
      have hneg_le : -ε ≤ A_init (-τ) - A_w (-τ) := by
        linarith [neg_abs_le (A_init (-τ) - A_w (-τ)), hA_diff_mτ]
      rw [returnTime_def, returnTime_def]
      linarith [mul_le_mul_of_nonneg_left hneg_le hν.le]
    have hy_max_lt : ∀ k : Fin K, y k < min (returnTime R ν τ A_init) (returnTime R ν τ A_w) - τ :=
      fun k ↦ lt_sub_iff_add_lt.mpr <| lt_min
        (lt_sub_iff_add_lt.mp (by linarith [hy_ub k, hret_w', htR_diff, hε_ηT]))
        (lt_sub_iff_add_lt.mp (by linarith [hy_ub k, hret_w', hε_ηT, mul_pos hν hε.1]))
    have hy_max : maxConc hN (clusterExpand c y) <
        min (returnTime R ν τ A_init) (returnTime R ν τ A_w) - τ := by
      rw [maxConc_clusterExpand hK, maxConc_def, Finset.sup'_lt_iff]
      intro k _; exact hy_max_lt k
    have hyw_max : maxConc hN (clusterExpand c y_w) <
        min (returnTime R ν τ A_init) (returnTime R ν τ A_w) - τ := by
      rw [maxConc_clusterExpand hK, show maxConc hK y_w = y_w ⟨0, hK⟩ from
        le_antisymm ((maxConc_le_iff hK).mpr fun k ↦ hanti_w.antitone (Nat.zero_le _))
          (le_maxConc hK y_w ⟨0, hK⟩)]
      exact lt_sub_iff_add_lt.mpr <| lt_min
        (lt_sub_iff_add_lt.mp (by linarith [hret_w', htR_diff, hε_ηT, hε.1]))
        (lt_sub_iff_add_lt.mp (by linarith [hret_w', hε_ηT, hε.1, mul_pos hν hε.1]))
    have hLipNN : Real.toNNReal (β * aMax R β ν) =
        ⟨β * aMax R β ν, mul_nonneg hβ.le (aMax_pos hR hνβ).le⟩ :=
      Real.toNNReal_of_nonneg (mul_nonneg hβ.le (aMax_pos hR hνβ).le)
    have hlip := lemma_return_map_lipschitz hR hβ hν hcond hτ.1 hτR hN
      (clusterExpand c y) (clusterExpand c y_w) A_init A_w
      (clusterExpand_mem_Icc hy_box) (clusterExpand_mem_Icc hyw_box)
      (by rw [clusterExpand_last hK hN, hlast]) (by rw [clusterExpand_last hK hN, hFP_c.last_zero])
      hA_box hAw_in (hLipNN ▸ hLip) (hLipNN ▸ hAw_lip)
      (by linarith [hτ.1]) (by linarith [hτ.1])
    let y₁ := returnMapClusterY c R β ν τ y A_init
    let A₁ := returnMapClusterA c R β ν τ y A_init
    have h1_xy := returnMapClusterIter_eq_returnMapIter (β := β) hK hR hν.le hτ.1.le c hy
      (fun s hs ↦ (hA_box s hs).1) 1
    have h1_yw := returnMapClusterIter_eq_returnMapIter (β := β) hK hR hν.le hτ.1.le c
      hyw_nn (fun s hs ↦ (hAw_in s hs).1) 1
    have hy₁_ex : returnMapTrajX R β ν τ (clusterExpand c y) A_init = clusterExpand c y₁ := by
      simpa [returnMapIter_succ, returnMapClusterIter_succ, y₁] using h1_xy.1
    have hyw_ex : returnMapTrajX R β ν τ (clusterExpand c y_w) A_w = clusterExpand c y_w := by
      have h := h1_yw.1
      simp only [returnMapIter_succ, returnMapIter_zero, returnMapClusterIter_succ,
        returnMapClusterIter_zero] at h
      rw [hFP_c.fixed_y] at h; exact h
    have hy_last_step : maxConc hN (clusterExpand c y) < returnTime R ν τ A_init - τ :=
      hy_max.trans_le (sub_le_sub_right (min_le_left _ _) _)
    have htraj_y := isDFTrajectory_dfTraj (β := β) hN hR hν.le hτ.1.le
      (clusterExpand_nonneg (c := c) hy) (fun s hs ↦ (hA_box s hs).1)
    have hord_y := firingMap_order_preserved hN hR hν hνβ hcond hτ.1.le htraj_y
      (clusterExpand_mem_Icc hy_box) hA_box (hLipNN ▸ hLip)
      (by rw [clusterExpand_last hK hN (c := c), hlast]) (by rw [← returnTime_def]; linarith [hτ.1])
    have hy_last_1 : y₁ ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ = 0 := by
      dsimp only [y₁]; rw [returnMapClusterY_apply, returnMapTrajX_def, returnTime_def]
      exact (hord_y.2.2.2.2.1 (clusterRep c ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩)).mpr
        (by rw [clusterExpand_clusterRep]; exact hlast)
    have hy₁_pre : prefixSupNorm (K - 1) (Nat.sub_le K 1) (y₁ - y_w) =
        prefixSupNorm (N - 1) (Nat.sub_le N 1)
          (returnMapTrajX R β ν τ (clusterExpand c y) A_init -
            returnMapTrajX R β ν τ (clusterExpand c y_w) A_w) := by
      rw [hy₁_ex, hyw_ex, prefixSupNorm_clusterExpand_eq hK c hy_last_1 hFP_c.last_zero]
    have hA₁_sup : supNormShiftDiff A₁ 0 A_w 0 τ =
        supNormShiftDiff (dfTrajA R β ν τ (clusterExpand c y) A_init) (returnTime R ν τ A_init)
          (dfTrajA R β ν τ (clusterExpand c y_w) A_w) (returnTime R ν τ A_w) τ := by
      simp only [supNormShiftDiff_def, supNormOn_def]; congr 1; ext r; simp only [mem_image]
      constructor <;> rintro ⟨s, hs, rfl⟩ <;> refine ⟨s, hs, ?_⟩
      · have hAs : returnMapClusterA c R β ν τ y_w A_w s = A_w s := hFP_c.fixed_A s hs
        dsimp only [A₁]; simp only [zero_add]
        rw [returnMapClusterA_apply, ← hAs, returnMapClusterA_apply]
      · have hAs : returnMapClusterA c R β ν τ y_w A_w s = A_w s := hFP_c.fixed_A s hs
        dsimp only [A₁]; simp only [zero_add]
        rw [returnMapClusterA_apply, ← hAs, returnMapClusterA_apply]
    have hpre_rhs :
        prefixSupNorm (N - 1) (Nat.sub_le N 1) (clusterExpand c y - clusterExpand c y_w) =
          prefixSupNorm (K - 1) (Nat.sub_le K 1) (y - y_w) :=
      prefixSupNorm_clusterExpand_eq hK c hlast hFP_c.last_zero
    have hd₁_le : max (prefixSupNorm (K - 1) (Nat.sub_le K 1) (y₁ - y_w))
        (supNormShiftDiff A₁ 0 A_w 0 τ) ≤ L_lip * ε := by
      rw [hy₁_pre, hA₁_sup]; rw [hpre_rhs] at hlip
      exact hlip.trans (mul_le_mul_of_nonneg_left hdist hL_pos.le)
    have hA₁_bwd : ∀ s ∈ Icc (-τ) 0, A₁ s = bwdLinearProfile β (clusterExpand c y₁) (A₁ 0) s := by
      intro s hs
      have hs₀_nn : 0 ≤ returnTime R ν τ A_init + s := by
        have h0 : 0 ≤ maxConc hN (clusterExpand c y) :=
          (clusterExpand_mem_Icc hy_box ⟨0, hN⟩).1.trans (le_maxConc hN _ ⟨0, hN⟩)
        linarith [hs.1]
      have hno_u : ∀ j : Fin N, ∀ u ∈ Ioo (returnTime R ν τ A_init + s) (returnTime R ν τ A_init),
          dfTrajX R β ν τ (clusterExpand c y) A_init u j ≠ 0 := fun j u hu hzero ↦ by
        obtain ⟨k, hk⟩ := (htraj_y.x_eq_zero_iff_exists_firingSeq hR hν.le j
          (hs₀_nn.trans hu.1.le)).mp hzero
        cases k with
        | zero =>
          rw [hk, firingSeq_zero] at hu
          linarith [le_maxConc hN (clusterExpand c y) j, hs.1, hu.1]
        | succ k =>
          have hge := (firingSeq_strictMono hR hν.le
            (clusterExpand_mem_Icc (c := c) hy_box j).1
            htraj_y.A_nonneg).monotone (Nat.succ_le_succ (Nat.zero_le k))
          have h1 := (hord_y.1 j).2.1; rw [← returnTime_def] at h1
          linarith [hu.2, hk]
      have hb := traj_bwdLinearProfile_of_no_firing hN htraj_y hR hν.le hs₀_nn
        (by linarith [hs.2]) hno_u
      have h1x : dfTrajX R β ν τ (clusterExpand c y) A_init (returnTime R ν τ A_init) =
          clusterExpand c y₁ := by simpa [returnMapTrajX_def] using hy₁_ex
      simpa [A₁, returnMapClusterA_apply, h1x, add_sub_cancel_left] using hb
    let u₁ := packClusterState hK y₁ (A₁ 0)
    have hA₁_0_diff : |A₁ 0 - A_w 0| ≤ supNormShiftDiff A₁ 0 A_w 0 τ := by
      have hA₁_lip : LipschitzOnWith (Real.toNNReal (β * aMax R β ν)) A₁ (Icc (-τ) 0) := by
        dsimp only [A₁]; rw [returnMapClusterA_def, hLipNN]
        exact returnMapTrajA_lipschitzOnWith hN hR hν hνβ hτ.1.le
          (clusterExpand_mem_Icc hy_box) hA_box (hLipNN ▸ hLip)
      have hcont1 : ContinuousOn (fun s ↦ A₁ (0 + s) - A_w (0 + s)) (Icc (-τ) 0) := by
        simpa only [zero_add] using continuousOn_sub_of_lipschitzOnWith hA₁_lip hAw_lip
      simpa only [zero_add] using abs_le_supNormShiftDiff hcont1 ⟨neg_nonpos.mpr hτ.1.le, le_rfl⟩
    have hu₁_dist : ‖u₁ - w‖ ≤ L_lip * ε := by
      conv_lhs => rw [← packClusterState_unpack hK w]
      dsimp [u₁]; rw [norm_sub_packClusterState hK y₁ y_w]
      have hAw0 : A_w 0 = unpackClusterA hK w := by dsimp [A_w]; rw [bwdLinearProfile_zero]
      rw [← hAw0]
      exact (max_le (le_max_left _ _) (hA₁_0_diff.trans (le_max_right _ _))).trans hd₁_le
    have hu₁_ball : u₁ ∈ Metric.closedBall w δ_fin := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have h1 : L_lip * ε ≤ L_lip * (δ_fin / (2 * M_fin * L_lip)) := mul_le_mul_of_nonneg_left
        (hε.2.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
        hL_pos.le
      have h2 : L_lip * (δ_fin / (2 * M_fin * L_lip)) = δ_fin / (2 * M_fin) := by
        field_simp [hL_pos.ne']
      have h3 : δ_fin / (2 * M_fin) ≤ δ_fin :=
        div_le_self hδfin_pos.le (by linarith)
      linarith
    have hiter_eq : ∀ k : ℕ,
        let v := (returnPhi hK c R β ν τ)^[k] u₁
        (returnMapClusterIter c R β ν τ (k + 1) (y, A_init)).1 = unpackClusterY v ∧
        (∀ s ∈ Icc (-τ) 0, (returnMapClusterIter c R β ν τ (k + 1) (y, A_init)).2 s =
          bwdLinearProfile β (clusterExpand c (unpackClusterY v)) (unpackClusterA hK v) s) ∧
        (∀ j, 0 ≤ (returnMapClusterIter c R β ν τ (k + 1) (y, A_init)).1 j) ∧
        (∀ s ∈ Icc (-τ) 0, 0 ≤ (returnMapClusterIter c R β ν τ (k + 1) (y, A_init)).2 s) := by
      intro k; induction k with
      | zero =>
        have h1y_eq : (returnMapClusterIter c R β ν τ 1 (y, A_init)).1 = y₁ := by
          simp only [returnMapClusterIter_succ, returnMapClusterIter_zero]; rfl
        have h1A_eq : (returnMapClusterIter c R β ν τ 1 (y, A_init)).2 = A₁ := by
          simp only [returnMapClusterIter_succ, returnMapClusterIter_zero]; rfl
        rw [Function.iterate_zero_apply, zero_add, h1y_eq, h1A_eq]
        have hy₁_nn : ∀ j, 0 ≤ y₁ j := h1y_eq ▸ h1_xy.2.2.1
        have hA₁_nn : ∀ s ∈ Icc (-τ) 0, 0 ≤ A₁ s := h1A_eq ▸ h1_xy.2.2.2
        refine ⟨(unpackClusterY_packClusterState hK hy_last_1 (A₁ 0)).symm, fun s hs ↦ ?_,
          hy₁_nn, hA₁_nn⟩
        dsimp [u₁]
        rw [unpackClusterY_packClusterState hK hy_last_1, unpackClusterA_packClusterState]
        exact hA₁_bwd s hs
      | succ k ih =>
        obtain ⟨ih_y, ih_A, ih_ynn, ih_Ann⟩ := ih
        set vk := (returnPhi hK c R β ν τ)^[k] u₁
        have hvk_dist : ‖vk - w‖ < r_p := by
          have h1 := hcontr u₁ hu₁_ball k
          have h2 : M_fin * θ_fin ^ k * ‖u₁ - w‖ ≤ M_fin * 1 * (L_lip * ε) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_one₀ hθfin_mem.1.le hθfin_mem.2.le)
              (by linarith)) hu₁_dist (norm_nonneg _) (by linarith)
          have h3 : ε < r_p / (2 * M_fin * L_lip) := hε.2.trans_le
            ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
          have h4 : M_fin * 1 * (L_lip * ε) < M_fin * 1 * (L_lip * (r_p / (2 * M_fin * L_lip))) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h3 hL_pos) (by linarith)
          have h5 : M_fin * 1 * (L_lip * (r_p / (2 * M_fin * L_lip))) = r_p / 2 := by
            field_simp [(show M_fin ≠ 0 by linarith), hL_pos.ne']
          linarith
        have hvk_ball : vk ∈ Metric.ball uFP (2 * r_p) := by
          rw [Metric.mem_ball] at hw ⊢
          calc dist vk uFP ≤ dist vk w + dist w uFP := dist_triangle _ _ _
            _ < r_p + r_p := add_lt_add (by rwa [dist_eq_norm]) hw
            _ = 2 * r_p := by ring
        have hphi_vk := (hball (hmem_dp vk hvk_ball)).2.2.2.2.2 hτ.1.le
        have hcong := returnMapCluster_congr_A hK R β ν τ hR hν.le hτ.1.le c
          (y₀ := unpackClusterY vk)
          (A₁ := (returnMapClusterIter c R β ν τ (k + 1) (y, A_init)).2)
          (A₂ := bwdLinearProfile β (clusterExpand c (unpackClusterY vk)) (unpackClusterA hK vk))
          (ih_y ▸ ih_ynn) (fun s hs ↦ ih_Ann s hs) ih_A
        have hlast_vk : (returnMapClusterIter c R β ν τ (k + 1) (y, A_init)).1
            ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ = 0 := by
          rw [ih_y]; exact unpackClusterY_last hK vk
        rw [show k + 1 + 1 = (k + 1) + 1 from rfl, returnMapClusterIter_succ,
          Function.iterate_succ_apply']
        refine ⟨?_, fun s hs ↦ ?_, fun j ↦ ?_, fun s hs ↦ ?_⟩
        · dsimp only; rw [ih_y, hcong.1, ← hphi_vk.1]
        · dsimp only; rw [ih_y, hcong.2 s hs, hphi_vk.2 s hs]
        · dsimp only
          have htraj := isDFTrajectory_dfTraj (β := β) hN hR hν.le hτ.1.le
            (clusterExpand_nonneg (c := c) ih_ynn) ih_Ann
          have htR_nn := (returnTime_pos hR hν.le
            (ih_Ann (-τ) ⟨le_rfl, neg_nonpos.mpr hτ.1.le⟩)).le
          rw [returnMapClusterY_apply, returnMapTrajX_def]
          exact htraj.x_nonneg _ htR_nn (clusterRep c j)
        · dsimp only
          have htraj := isDFTrajectory_dfTraj (β := β) hN hR hν.le hτ.1.le
            (clusterExpand_nonneg (c := c) ih_ynn) ih_Ann
          have htR_nn := (returnTime_pos hR hν.le
            (ih_Ann (-τ) ⟨le_rfl, neg_nonpos.mpr hτ.1.le⟩)).le
          rw [returnMapClusterA_apply]
          exact htraj.A_nonneg _ (by linarith [hs.1, htR_nn])
    cases n with
    | zero =>
      rw [returnMapClusterIter_zero, pow_zero, mul_one]
      exact hdist.trans (le_mul_of_one_le_left hε.1.le (le_max_left _ _))
    | succ k =>
      obtain ⟨hky, hkA, _, _⟩ := hiter_eq k
      set vk := (returnPhi hK c R β ν τ)^[k] u₁
      have hnorm_vk : ‖vk - w‖ ≤ M_fin * θ_fin ^ k * (L_lip * ε) :=
        (hcontr u₁ hu₁_ball k).trans
          (mul_le_mul_of_nonneg_left hu₁_dist
            (mul_nonneg (zero_le_one.trans hMfin_ge) (pow_nonneg hθfin_mem.1.le k)))
      have hpre_k : prefixSupNorm (K - 1) (Nat.sub_le K 1) (unpackClusterY vk - y_w) ≤
          ‖vk - w‖ := by
        rw [norm_sub_eq_unpack_max hK vk w]; exact le_max_left _ _
      have hC_bwd_ge : 1 ≤ C_bwd := by
        dsimp [C_bwd]
        exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (mul_nonneg hβ.le hτ.1.le))
          (by linarith [hτ.1])
      have hpre_bd : prefixSupNorm (K - 1) (Nat.sub_le K 1) (unpackClusterY vk - y_w) ≤
          C_bwd * ‖vk - w‖ :=
        hpre_k.trans (le_mul_of_one_le_left (norm_nonneg _) hC_bwd_ge)
      have hsup_k : supNormShiftDiff
          (returnMapClusterIter c R β ν τ (k + 1) (y, A_init)).2 0 A_w 0 τ ≤
          C_bwd * ‖vk - w‖ := by
        rw [supNormShiftDiff_def, supNormOn_def]
        refine csSup_le (by refine ⟨_, 0, ⟨neg_nonpos.mpr hτ.1.le, le_rfl⟩, rfl⟩) ?_
        rintro _ ⟨s, hs, rfl⟩
        dsimp only; simp only [zero_add]; rw [hkA s hs]
        exact abs_bwdLinearProfile_sub_le hK c hβ hτ.1.le vk w hs
      rw [hky]
      calc max (prefixSupNorm (K - 1) (Nat.sub_le K 1) (unpackClusterY vk - y_w))
            (supNormShiftDiff (returnMapClusterIter c R β ν τ (k + 1) (y, A_init)).2 0 A_w 0 τ)
          ≤ C_bwd * ‖vk - w‖ := max_le hpre_bd hsup_k
        _ ≤ C_bwd * (M_fin * θ_fin ^ k * (L_lip * ε)) :=
            mul_le_mul_of_nonneg_left hnorm_vk (by linarith)
        _ = (C_bwd * M_fin * L_lip / θ_fin) * θ_fin ^ (k + 1) * ε := by
            rw [pow_succ]; field_simp [hθfin_mem.1.ne']
        _ ≤ C₂ * θ_fin ^ (k + 1) * ε :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hθfin_mem.1.le _))
              hε.1.le
  intro q hq
  have hFP_q : IsPartSyncFixedPoint R β ν τ hK (clusterScale c q hq) y_w A_w :=
    hFP_c.scale hR hν.le hτ.1.le q hq
  have hexp_q : IsExpStableInSubspace R β ν τ hK (clusterScale c q hq) y_w A_w :=
    hexp_c.scale hR hν.le hτ.1.le q hq
  refine ⟨hFP_q, hexp_q, ?_⟩
  by_cases h2 : 2 ≤ (clusterScale c q hq).sizes ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩
  · have hKlt : K < q * N := by
      have h1 : ∑ _k : Fin K, 1 < ∑ k : Fin K, (clusterScale c q hq).sizes k := by
        refine Finset.sum_lt_sum (fun k _ ↦ (clusterScale c q hq).pos k)
          ⟨⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩, Finset.mem_univ _, h2⟩
      simpa using h1.trans_eq (clusterScale c q hq).sum_eq
    have hderiv_q : meanConc (clusterExpand (clusterScale c q hq) y_w) + τ - β * A_w (-τ) < 0 := by
      rw [meanConc_clusterExpand_clusterScale]; exact hderiv_w'
    exact lemma_stabcrit hR hβ hν hcond hτ.1 hτR hK hKlt (clusterScale c q hq) y_w A_w
      hFP_q hyw_T hderiv_q hexp_q
  · rw [isExpStableSmearing_iff]
    refine ⟨1, zero_lt_one, 1, zero_lt_one, 1, zero_lt_one, 1 / 2, ⟨by norm_num, by norm_num⟩,
      fun _ _ K' c' hsm ↦ False.elim ?_⟩
    exact h2 ((exists_smearing_iff hK (clusterScale c q hq)).mp ⟨K', c', hsm⟩)

/-! ### 4. Theorem 4.4 (`STABPARTSYNC`) -/

/-- **Theorem 4.4 (`STABPARTSYNC`)**: assume `(CONDORDER)` and that at `τ = 0`, the partially
synchronized return map on `clusterDist` `c` has an exponentially stable fixed point `(yFP, AFP)`.
1. **(Large-population instability at `τ = 0`)**: there exists `q₀ ≥ 1` such that for every
   `q > q₀`, the scaled fixed point `(clusterScale c q _, yFP, AFP)` is unstable under smearing
   perturbations at every cluster firing phase `m : Fin K`.
2. **(Continuation and stability for `τ > 0`)**: there exist `τ₀ ∈ (0, R]` and a smooth
   continuation curve `uCont : ℝ → (Fin K → ℝ)` (`uCont 0 = packClusterState hK yFP (AFP 0)`,
   `ContDiffAt ℝ ⊤ uCont 0`) such that for every `τ ∈ (0, τ₀)` and every `q ≥ 1`:
   - `uCont τ` is the locally unique fixed point of `returnPhi hK c R β ν τ` near `uFP`,
   - `(yCont τ, ACont τ)` is an exponentially stable partially synchronized fixed point of
     `clusterScale c q hq`,
   - at every cluster firing phase `m : Fin K`, the rotated phase state
     `u_m τ := clusterReturnPhi hK c R β ν m.1 (τ, uCont τ)` defines an `IsPartSyncFixedPoint`
     of `clusterScale (rotateDistPow hK c m.1) q hq` which is both `IsExpStableInSubspace` and
     `IsExpStableSmearing`. -/
theorem thm_stabpartsync {R β ν : ℝ} {N K : ℕ}
    (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν) (hcond : condOrder R β ν)
    (hK : 0 < K) (c : ClusterDist N K) (yFP : Fin K → ℝ) (AFP : ℝ → ℝ)
    (hFP : IsPartSyncFixedPoint R β ν 0 hK c yFP AFP)
    (hexp : IsExpStableInSubspace R β ν 0 hK c yFP AFP) :
    let uFP := packClusterState hK yFP (AFP 0)
    (∃ q₀ : ℕ, 1 ≤ q₀ ∧ ∀ q : ℕ, q₀ < q → ∀ (hq : 0 < q),
      (IsLyapunovUnstableSmearing R β ν 0 hK (clusterScale c q hq) yFP AFP ∧
        ¬ IsExpStableSmearing R β ν 0 hK (clusterScale c q hq) yFP AFP) ∧
      ∀ m : Fin K,
        let u_m := clusterReturnPhi hK c R β ν m.1 (0, uFP)
        let c_m := rotateDistPow hK c m.1
        IsLyapunovUnstableSmearing R β ν 0 hK (clusterScale c_m q hq)
          (unpackClusterY u_m) (fun _ ↦ AFP 0) ∧
        ¬ IsExpStableSmearing R β ν 0 hK (clusterScale c_m q hq)
          (unpackClusterY u_m) (fun _ ↦ AFP 0)) ∧
    (∃ (τ₀ : ℝ) (uCont : ℝ → (Fin K → ℝ)),
      0 < τ₀ ∧ τ₀ ≤ R ∧ uCont 0 = uFP ∧ ContDiffAt ℝ ⊤ uCont 0 ∧
      ∃ r_uniq > 0, ∀ τ ∈ Ioo 0 τ₀,
        returnPhi hK c R β ν τ (uCont τ) = uCont τ ∧
        (∀ w ∈ Metric.closedBall uFP r_uniq,
          returnPhi hK c R β ν τ w = w ↔ w = uCont τ) ∧
        ∀ (q : ℕ) (hq : 0 < q),
          let yCont := unpackClusterY (uCont τ)
          let ACont := bwdLinearProfile β (clusterExpand c yCont) (unpackClusterA hK (uCont τ))
          IsPartSyncFixedPoint R β ν τ hK (clusterScale c q hq) yCont ACont ∧
          IsExpStableInSubspace R β ν τ hK (clusterScale c q hq) yCont ACont ∧
          IsExpStableSmearing R β ν τ hK (clusterScale c q hq) yCont ACont ∧
          ∀ m : Fin K,
            let c_m := rotateDistPow hK c m.1
            let u_m := clusterReturnPhi hK c R β ν m.1 (τ, uCont τ)
            let y_m := unpackClusterY u_m
            let A_m := bwdLinearProfile β (clusterExpand c_m y_m) (unpackClusterA hK u_m)
            returnPhi hK c_m R β ν τ u_m = u_m ∧
            IsPartSyncFixedPoint R β ν τ hK (clusterScale c_m q hq) y_m A_m ∧
            IsExpStableInSubspace R β ν τ hK (clusterScale c_m q hq) y_m A_m ∧
            IsExpStableSmearing R β ν τ hK (clusterScale c_m q hq) y_m A_m) := by
  intro uFP
  have hN := c.N_pos hK
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hderiv_signs := partSyncFixedPoint_zero_deriv_signs hK c hR hβ hν hcond hFP
  constructor
  · let q_req : Fin K → ℕ := fun m ↦
      let u_m := clusterReturnPhi hK c R β ν m.1 (0, uFP)
      let c_m := rotateDistPow hK c m.1
      let mFwd_m := clusterPrefixMean hK c_m u_m +
        (c_m.sizes ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ : ℝ) / (N : ℝ) * (R + ν * AFP 0)
      Nat.ceil ((R + ν * AFP 0) / ((mFwd_m - β * AFP 0) * (N : ℝ)))
    let q₀ : ℕ := max 1 (Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ q_req)
    refine ⟨q₀, le_max_left _ _, fun q hq_gt hq ↦ ?_⟩
    have hinst : ∀ m : Fin K,
        let u_m := clusterReturnPhi hK c R β ν m.1 (0, uFP)
        let c_m := rotateDistPow hK c m.1
        IsLyapunovUnstableSmearing R β ν 0 hK (clusterScale c_m q hq)
          (unpackClusterY u_m) (fun _ ↦ AFP 0) ∧
        ¬ IsExpStableSmearing R β ν 0 hK (clusterScale c_m q hq)
          (unpackClusterY u_m) (fun _ ↦ AFP 0) := fun m ↦ by
      intro u_m c_m
      obtain ⟨hm_A, hFP_m⟩ := isPartSyncFixedPoint_rotateDistPow hK c hR hβ hν hcond hFP m
      have hFP_qm := hFP_m.scale hR hν.le le_rfl q hq
      have hq2 : 2 ≤ q := by
        have : 1 ≤ q₀ := le_max_left _ _
        omega
      have hc_last : 2 ≤ (clusterScale c_m q hq).sizes ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ := by
        rw [clusterScale_sizes]
        have := c_m.pos ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩
        nlinarith
      have hKlt : K < q * N := by
        have h1 : ∑ _k : Fin K, 1 < ∑ k : Fin K, (clusterScale c_m q hq).sizes k := by
          refine Finset.sum_lt_sum (fun k _ ↦ (clusterScale c_m q hq).pos k)
            ⟨⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩, Finset.mem_univ _, hc_last⟩
        simpa using h1.trans_eq (clusterScale c_m q hq).sum_eq
      have hm_fwd := (hderiv_signs m).1
      have hq_req_lt : q_req m < q :=
        (Finset.le_sup' q_req (Finset.mem_univ m)).trans_lt
          ((le_max_right 1 _).trans_lt hq_gt)
      have hq_real_gt : (R + ν * AFP 0) /
          ((clusterPrefixMean hK c_m u_m +
            (c_m.sizes ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ : ℝ) / (N : ℝ) * (R + ν * AFP 0) -
              β * AFP 0) * (N : ℝ)) < (q : ℝ) :=
        lt_of_le_of_lt (Nat.le_ceil _) (Nat.cast_lt.mpr hq_req_lt)
      have hmean_eq : meanConc (clusterExpand (clusterScale c_m q hq)
            (fun k ↦ if k.1 = K - 1 then R + ν * AFP 0 else unpackClusterY u_m k)) =
          clusterPrefixMean hK c_m u_m +
            (c_m.sizes ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ : ℝ) / (N : ℝ) * (R + ν * AFP 0) := by
        rw [meanConc_clusterExpand_clusterScale, meanConc_clusterExpand, clusterPrefixMean_def]
        have hsum : (∑ k : Fin K, (c_m.sizes k : ℝ) *
              (if k.1 = K - 1 then R + ν * AFP 0 else unpackClusterY u_m k)) =
            (∑ k : Fin K, if k.1 < K - 1 then (c_m.sizes k : ℝ) * u_m k else 0) +
              (c_m.sizes ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ : ℝ) * (R + ν * AFP 0) := by
          have h1 : ∀ k : Fin K, (c_m.sizes k : ℝ) *
                (if k.1 = K - 1 then R + ν * AFP 0 else unpackClusterY u_m k) =
              (if k.1 < K - 1 then (c_m.sizes k : ℝ) * u_m k else 0) +
                (if k = ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ then
                  (c_m.sizes k : ℝ) * (R + ν * AFP 0) else 0) := fun k ↦ by
            by_cases hk : k.1 < K - 1
            · have hne : k.1 ≠ K - 1 := by omega
              have hne' : k ≠ ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ := fun h ↦
                hne (congrArg Fin.val h)
              simp [hk, hne, hne', unpackClusterY_apply]
            · have hkeq : k = ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ :=
                Fin.ext (by dsimp; have := k.isLt; omega)
              simp [hkeq]
          simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hsum, add_div]; ring
      have hderiv_q : (R + ν * AFP 0) / ((q * N : ℕ) : ℝ) <
          meanConc (clusterExpand (clusterScale c_m q hq)
            (fun k ↦ if k.1 = K - 1 then R + ν * AFP 0 else unpackClusterY u_m k)) -
            β * AFP 0 := by
        rw [hmean_eq, Nat.cast_mul]
        have h1 := (div_lt_iff₀ (mul_pos hm_fwd hN_pos)).mp hq_real_gt
        have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
        rw [div_lt_iff₀ (mul_pos hq_pos hN_pos)]
        nlinarith
      exact ⟨lemma_instabcrit_lyapunovUnstable hR hβ hν hcond hK hKlt
          (clusterScale c_m q hq) hc_last (unpackClusterY u_m) (fun _ ↦ AFP 0) hFP_qm hderiv_q,
        lemma_instabcrit hR hβ hν hcond hK hKlt (clusterScale c_m q hq) hc_last
          (unpackClusterY u_m) (fun _ ↦ AFP 0) hFP_qm hderiv_q⟩
    refine ⟨⟨?_, ?_⟩, hinst⟩
    · have h0 := (hinst ⟨0, hK⟩).1
      dsimp only at h0
      rw [rotateDistPow_zero, clusterReturnPhi_zero,
        unpackClusterY_packClusterState hK hFP.last_zero] at h0
      exact (isLyapunovUnstableSmearing_zero_congr hK (clusterScale c q hq) yFP
        (AFP₁ := AFP) (AFP₂ := fun _ : ℝ ↦ AFP 0) rfl).mpr h0
    · have h0 := (hinst ⟨0, hK⟩).2
      dsimp only at h0
      rw [rotateDistPow_zero, clusterReturnPhi_zero,
        unpackClusterY_packClusterState hK hFP.last_zero] at h0
      exact (isExpStableSmearing_zero_congr hK (clusterScale c q hq) yFP
        (AFP₁ := AFP) (AFP₂ := fun _ : ℝ ↦ AFP 0) rfl).not.mpr h0
  · obtain ⟨uCont, τ₁, r₁, _, _, hu0, hu_cd, hτ₁_pos, hr₁_pos, _, _, hu_cont_props, _⟩ :=
      exists_continuation_of_stable_zero hR hβ hν hcond hK c yFP AFP hFP hexp
    have hphase_data : ∀ m : Fin K, ∃ τ_m > 0, τ_m ≤ R ∧ ∀ τ ∈ Ioo 0 τ_m,
        let c_m := rotateDistPow hK c m.1
        let u_m := clusterReturnPhi hK c R β ν m.1 (τ, uCont τ)
        let y_m := unpackClusterY u_m
        let A_m := bwdLinearProfile β (clusterExpand c_m y_m) (unpackClusterA hK u_m)
        returnPhi hK c_m R β ν τ u_m = u_m ∧
        ∀ (q : ℕ) (hq : 0 < q),
          IsPartSyncFixedPoint R β ν τ hK (clusterScale c_m q hq) y_m A_m ∧
          IsExpStableInSubspace R β ν τ hK (clusterScale c_m q hq) y_m A_m ∧
          IsExpStableSmearing R β ν τ hK (clusterScale c_m q hq) y_m A_m := by
      intro m
      set u0_m := clusterReturnPhi hK c R β ν m.1 (0, uFP)
      set c_m := rotateDistPow hK c m.1
      obtain ⟨hm_A, hFP_m⟩ := isPartSyncFixedPoint_rotateDistPow hK c hR hβ hν hcond hFP m
      have hexp_m := isExpStableInSubspace_rotateDistPow_zero hR hβ hν hcond hK c yFP AFP hFP hexp m
      have hpack_m : packClusterState hK (unpackClusterY u0_m) ((fun _ : ℝ ↦ AFP 0) 0) = u0_m := by
        dsimp only; rw [← hm_A, packClusterState_unpack]
      obtain ⟨_, τ₁_m, r₁_m, M_m, θ_m, _, _, hτ1m_pos, hr1m_pos, hMm_ge, hθm_mem, _, hcontr_m⟩ :=
        exists_continuation_of_stable_zero hR hβ hν hcond hK c_m (unpackClusterY u0_m)
          (fun _ ↦ AFP 0) hFP_m hexp_m
      have hderiv0_m : clusterPrefixMean hK c_m
            (packClusterState hK (unpackClusterY u0_m) ((fun _ : ℝ ↦ AFP 0) 0)) -
          β * (fun _ : ℝ ↦ AFP 0) 0 < 0 := by
        rw [hpack_m]; exact (hderiv_signs m).2
      obtain ⟨τp_m, hτpm_pos, hτpm_R, rp_m, hrpm_pos, hlift_m⟩ :=
        partSync_near_zero_lift hR hβ hν hcond hK c_m (unpackClusterY u0_m)
          (fun _ ↦ AFP 0) hFP_m hderiv0_m
      let r_goal := min r₁_m rp_m
      have hrgoal_pos : 0 < r_goal := lt_min hr1m_pos hrpm_pos
      have hcurve_cont : ContinuousAt
          (fun τ : ℝ ↦ clusterReturnPhi hK c R β ν m.1 (τ, uCont τ)) 0 :=
        ((contDiff_clusterReturnPhi hK c R β ν m.1).continuous.continuousAt.comp
          (continuousAt_id.prodMk hu_cd.continuousAt))
      have hev_ball : ∀ᶠ τ : ℝ in 𝓝 (0 : ℝ),
          clusterReturnPhi hK c R β ν m.1 (τ, uCont τ) ∈ Metric.ball u0_m r_goal :=
        hcurve_cont.eventually (by
          dsimp only; rw [hu0]; exact Metric.ball_mem_nhds u0_m hrgoal_pos)
      obtain ⟨τ_ball, hτball_pos, hτball⟩ := Metric.mem_nhds_iff.mp hev_ball
      let τ_m := min τ₁ (min τ₁_m (min τp_m τ_ball))
      refine ⟨τ_m, by positivity, (min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_left _ _).trans (hτpm_R.trans (half_le_self hR.le)))),
        fun τ hτ ↦ ?_⟩
      have hτ_le1 : |τ| ≤ τ₁ := by
        rw [abs_of_pos hτ.1]; exact hτ.2.le.trans (min_le_left _ _)
      have hτ_le1m : |τ| ≤ τ₁_m := by
        rw [abs_of_pos hτ.1]; exact hτ.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hτ_in_pm : τ ∈ Ioo 0 τp_m := ⟨hτ.1, hτ.2.trans_le
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
      have hτ_in_ball : τ ∈ Metric.ball (0 : ℝ) τ_ball := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hτ.1]
        exact hτ.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      have hfix0_τ := (hu_cont_props τ hτ_le1).2.1
      have hsem := returnPhi_rotateDistPow_semiconj hK c R β ν τ (le_of_lt m.isLt)
      have hfix_um : returnPhi hK c_m R β ν τ (clusterReturnPhi hK c R β ν m.1 (τ, uCont τ)) =
          clusterReturnPhi hK c R β ν m.1 (τ, uCont τ) := by
        have h1 := hsem.1 (uCont τ)
        have h2 := hsem.2.1 (clusterReturnPhi hK c R β ν m.1 (τ, uCont τ))
        dsimp only at h1 h2
        rw [hfix0_τ] at h1
        rw [h1] at h2
        exact h2.symm
      have hum_ball := hτball hτ_in_ball
      have hum_ball_r1 : clusterReturnPhi hK c R β ν m.1 (τ, uCont τ) ∈
          Metric.closedBall (packClusterState hK (unpackClusterY u0_m) ((fun _ : ℝ ↦ AFP 0) 0))
            r₁_m := by
        rw [hpack_m]
        exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (min_le_left _ _) hum_ball)
      have hum_ball_rp : clusterReturnPhi hK c R β ν m.1 (τ, uCont τ) ∈
          Metric.ball (packClusterState hK (unpackClusterY u0_m) ((fun _ : ℝ ↦ AFP 0) 0)) rp_m := by
        rw [hpack_m]; exact Metric.ball_subset_ball (min_le_right _ _) hum_ball
      have hcontr_um := hcontr_m τ hτ_le1m _ hum_ball_r1 hfix_um
      refine ⟨hfix_um, hlift_m τ hτ_in_pm _ hum_ball_rp hfix_um
        ⟨r₁_m, M_m, θ_m, hr1m_pos, hMm_ge, hθm_mem, hcontr_um⟩⟩
    choose τ_m hτm_pos hτm_R hm_props using hphase_data
    let τ₀ : ℝ := min τ₁ (Finset.univ.inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ τ_m)
    have hτ₀_pos : 0 < τ₀ := lt_min hτ₁_pos
      ((Finset.lt_inf'_iff _).mpr fun m _ ↦ hτm_pos m)
    have hτ₀_R : τ₀ ≤ R := (min_le_right _ _).trans
      ((Finset.inf'_le τ_m (Finset.mem_univ ⟨0, hK⟩)).trans (hτm_R ⟨0, hK⟩))
    refine ⟨τ₀, uCont, hτ₀_pos, hτ₀_R, hu0, hu_cd, 2 * r₁, by positivity, fun τ hτ ↦ ?_⟩
    have hτ_le1 : |τ| ≤ τ₁ := by
      rw [abs_of_pos hτ.1]; exact hτ.2.le.trans (min_le_left _ _)
    have hprops0 := hu_cont_props τ hτ_le1
    refine ⟨hprops0.2.1, hprops0.2.2, fun q hq ↦ ?_⟩
    have hm_all : ∀ m : Fin K,
        returnPhi hK (rotateDistPow hK c m.1) R β ν τ
            (clusterReturnPhi hK c R β ν m.1 (τ, uCont τ)) =
          clusterReturnPhi hK c R β ν m.1 (τ, uCont τ) ∧
        IsPartSyncFixedPoint R β ν τ hK (clusterScale (rotateDistPow hK c m.1) q hq)
          (unpackClusterY (clusterReturnPhi hK c R β ν m.1 (τ, uCont τ)))
          (bwdLinearProfile β
            (clusterExpand (rotateDistPow hK c m.1)
              (unpackClusterY (clusterReturnPhi hK c R β ν m.1 (τ, uCont τ))))
            (unpackClusterA hK (clusterReturnPhi hK c R β ν m.1 (τ, uCont τ)))) ∧
        IsExpStableInSubspace R β ν τ hK (clusterScale (rotateDistPow hK c m.1) q hq)
          (unpackClusterY (clusterReturnPhi hK c R β ν m.1 (τ, uCont τ)))
          (bwdLinearProfile β
            (clusterExpand (rotateDistPow hK c m.1)
              (unpackClusterY (clusterReturnPhi hK c R β ν m.1 (τ, uCont τ))))
            (unpackClusterA hK (clusterReturnPhi hK c R β ν m.1 (τ, uCont τ)))) ∧
        IsExpStableSmearing R β ν τ hK (clusterScale (rotateDistPow hK c m.1) q hq)
          (unpackClusterY (clusterReturnPhi hK c R β ν m.1 (τ, uCont τ)))
          (bwdLinearProfile β
            (clusterExpand (rotateDistPow hK c m.1)
              (unpackClusterY (clusterReturnPhi hK c R β ν m.1 (τ, uCont τ))))
            (unpackClusterA hK (clusterReturnPhi hK c R β ν m.1 (τ, uCont τ)))) := fun m ↦ by
      have hτ_ltm : τ ∈ Ioo 0 (τ_m m) := ⟨hτ.1, hτ.2.trans_le
        ((min_le_right _ _).trans (Finset.inf'_le τ_m (Finset.mem_univ m)))⟩
      exact ⟨(hm_props m τ hτ_ltm).1, (hm_props m τ hτ_ltm).2 q hq⟩
    have h0_m := hm_all ⟨0, hK⟩
    dsimp only at h0_m
    rw [rotateDistPow_zero, clusterReturnPhi_zero] at h0_m
    exact ⟨h0_m.2.1, h0_m.2.2.1, h0_m.2.2.2, hm_all⟩

end Papers.arxiv_2405_07752
