module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nitesh Kumar Singh, Ion Necoara, Vyacheslav
   Kungurtsev, "Mini-batch stochastic subgradient for functional constrained optimization",
   arXiv:2401.10616v1, https://arxiv.org/abs/2401.10616, DOI:
   https://doi.org/10.1080/02331934.2023.2189015. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_10616.ProximalDescent

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Polyak Feasibility Contraction and Optimality-Distance Recurrence (Lemmas 4.2–4.3)

Formalization of Lemma 4.2 (`feasibility_step_contraction`), feasible-distance monotonicity
(`infDist_iter_le_prev`), Eq. (17) (`dist_sq_rpow_iter_le_prev`), stochastic Hölderian growth
(`stoch_holderian_growth`), and Lemma 4.3 (`iter_opt_dist_recurrence`) of *Mini-batch stochastic
subgradient for functional constrained optimization* (`arXiv:2401.10616v1`, Section 4), proved
under standard Lean axioms.

## Main declarations

- `feasibility_step_contraction` (Lemma 4.2).
- `infDist_iter_le_prev`, `dist_sq_rpow_iter_le_prev` (Eq. 17).
- `stoch_holderian_growth` (Eq. 11).
- `iter_opt_dist_recurrence` (Lemma 4.3).

## Source correspondence

- `minibatch_subgradient2022.tex`, Section 4, lines 485–531:
  Lemma 4.2, Eq. (17), Lemma 4.3, and Eq. (18).

## Formalization Notes

- Uses the sharp second-moment stochastic Hölderian constant `stochHolderConst` from repaired
  Lemma 3.4; see `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2401_10616

open MeasureTheory Set
open scoped BigOperators InnerProductSpace ENNReal

public section

/-! ### 4. Polyak Feasibility Contraction & Optimality-Distance Recurrence (Lemmas 4.2–4.3) -/

private lemma stochConstr_eq_supEnvelope {n m : ℕ}
    (h : Fin m → Vec n → ℝ) (xi_k : Fin m → ℝ) :
    stochConstr h xi_k =
      Optimization.supEnvelope (Set.univ : Set (Fin m)) (fun j x ↦ xi_k j * h j x) := by
  ext x
  rw [stochConstr_apply, Optimization.supEnvelope_def, Set.image_univ, sSup_range]

private lemma norm_canonicalSubgrad_stochConstr_le {n m : ℕ} [Nonempty (Fin m)]
    {Y : Set (Vec n)} {h : Fin m → Vec n → ℝ} (hh : ∀ j, ConvexOn ℝ Set.univ (h j))
    {B_h : Fin m → ℝ} (hbdd_h : HasBoundedConstrSubgrad Y h B_h)
    {xi_k : Fin m → ℝ} {xiBar : ℝ} (hxi : ∀ j, 0 ≤ xi_k j ∧ xi_k j ≤ xiBar)
    {v : Vec n} (hv : v ∈ Y) :
    ConvexOn ℝ Set.univ (stochConstr h xi_k) ∧
      ‖canonicalSubgrad (stochConstr h xi_k) v‖ ≤ stochConstrB B_h xiBar := by
  rw [hasBoundedConstrSubgrad_def] at hbdd_h
  let Φ : Fin m → Vec n → ℝ := fun j x ↦ xi_k j * h j x
  have hΦ_conv : ∀ j ∈ (Set.univ : Set (Fin m)), ConvexOn ℝ Set.univ (Φ j) := fun j _ ↦ by
    simpa only [Φ, smul_eq_mul] using (hh j).smul (hxi j).1
  have hΦ_cont : ∀ x : Vec n, ContinuousOn (fun j ↦ Φ j x) Set.univ :=
    fun _ ↦ Continuous.continuousOn continuous_of_discreteTopology
  have hU_ne : (Set.univ : Set (Fin m)).Nonempty := Set.univ_nonempty
  have hconv_sup : ConvexOn ℝ Set.univ (stochConstr h xi_k) := by
    rw [stochConstr_eq_supEnvelope h xi_k]
    exact Optimization.convexOn_supEnvelope convex_univ hU_ne isCompact_univ hΦ_conv
      fun x _ ↦ hΦ_cont x
  refine ⟨hconv_sup, ?_⟩
  have hmem : canonicalSubgrad (stochConstr h xi_k) v ∈
      Optimization.hilbertSubdiff (stochConstr h xi_k) v :=
    canonicalSubgrad_mem_hilbertSubdiff hconv_sup v
  have hsub_eq : Optimization.hilbertSubdiff (stochConstr h xi_k) v =
      convexHull ℝ (⋃ j ∈ Optimization.activeSupSet Set.univ Φ v,
        TauCeti.subdifferential (innerₗ (Vec n)) (fun x ↦ (Φ j x : EReal)) v) := by
    rw [Optimization.hilbertSubdiff_def, stochConstr_eq_supEnvelope h xi_k,
      Optimization.subdifferential_innerₗ_supEnvelope_eq_convexHull hU_ne isCompact_univ
        hΦ_conv hΦ_cont v]
  rw [hsub_eq] at hmem
  set R := stochConstrB B_h xiBar
  have hball : convexHull ℝ
      (⋃ j ∈ Optimization.activeSupSet Set.univ Φ v,
        TauCeti.subdifferential (innerₗ (Vec n)) (fun x ↦ (Φ j x : EReal)) v) ⊆
      Metric.closedBall (0 : Vec n) R := by
    refine convexHull_min ?_ (convex_closedBall (0 : Vec n) R)
    intro g₀ hg₀
    obtain ⟨j, _, hgj⟩ := Set.mem_iUnion₂.mp hg₀
    dsimp only [Φ] at hgj
    rw [Optimization.subdifferential_innerₗ_const_mul (hxi j).1 (hh j)
      (ConvexOn.locallyLipschitz (hh j)).continuous.continuousAt] at hgj
    obtain ⟨sj, hsj, rfl⟩ := hgj
    have hsj_norm : ‖sj‖ ≤ B_h j := by
      have hsj' : sj ∈ Optimization.hilbertSubdiff (h j) v := by
        rw [Optimization.hilbertSubdiff_def]; exact hsj
      exact (Optimization.hasBoundedSubgradOn_iff.mp (hbdd_h j).2) v hv sj hsj'
    have hBj_le : B_h j ≤ ⨆ l : Fin m, B_h l :=
      le_ciSup (Finite.bddAbove_range B_h) j
    have hsup_nn : 0 ≤ ⨆ l : Fin m, B_h l := ((hbdd_h j).1.le).trans hBj_le
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (hxi j).1]
    dsimp only [R]
    rw [stochConstrB_def]
    exact (mul_le_mul_of_nonneg_left (hsj_norm.trans hBj_le) (hxi j).1).trans
      (mul_le_mul_of_nonneg_right (hxi j).2 hsup_nn)
  have hmem_ball := hball hmem
  rwa [Metric.mem_closedBall, dist_zero_right] at hmem_ball

/-- Under convexity of `h_j`, bounded constraint subgradients (`HasBoundedConstrSubgrad Y h B_h`),
`0 ≤ ξ_j ≤ ξ̄`, `0 < β < 2`, closed convex `Y` with `x₀ ∈ Y`, and any `y ∈ Y` with
`(h(y, ξ_k))_+ = 0`, the Polyak feasibility update contracts squared distance to `y`. -/
theorem feasibility_step_contraction {n N m : ℕ} {Ω₁ Ω₂ : Type*}
    {Y : Set (Vec n)} (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    (f g : Fin N → Vec n → ℝ) {h : Fin m → Vec n → ℝ} (hh : ∀ j, ConvexOn ℝ Set.univ (h j))
    {B_h : Fin m → ℝ} (hbdd_h : HasBoundedConstrSubgrad Y h B_h)
    (zeta : Ω₁ → Fin N → ℝ) (xi : Ω₂ → Fin m → ℝ) {xiBar : ℝ}
    (α : ℕ → ℝ) {β : ℝ} (hβ₀ : 0 < β) (hβ₂ : β < 2)
    {x₀ : Vec n} (hx₀ : x₀ ∈ Y) (ω : ℕ → Ω₁ × Ω₂) (k : ℕ)
    (hxi : ∀ j, 0 ≤ xi (ω k).2 j ∧ xi (ω k).2 j ≤ xiBar)
    {y : Vec n} (hy : y ∈ Y) (hy_feas : max 0 (stochConstr h (xi (ω k).2) y) = 0) :
    let v_k := sspV Y f g h zeta xi α β x₀ ω k
    let B_h_cal := stochConstrB B_h xiBar
    ‖sspIter Y f g h zeta xi α β x₀ ω (k + 1) - y‖ ^ 2 ≤
      ‖v_k - y‖ ^ 2 -
        β * (2 - β) * (max 0 (stochConstr h (xi (ω k).2) v_k)) ^ 2 / B_h_cal ^ 2 := by
  intro v_k B_h_cal
  have hv_k : v_k ∈ Y := sspV_mem ⟨x₀, hx₀⟩ hY_closed hY_conv f g h zeta xi α β x₀ ω k
  set xi_k := xi (ω k).2
  set hval := stochConstr h xi_k v_k
  set dh := canonicalSubgrad (stochConstr h xi_k) v_k
  rw [sspIter_succ]
  have hz_eq : sspZ Y f g h zeta xi α β x₀ ω k =
      if hval ≤ 0 then v_k else v_k - (β * hval / ‖dh‖ ^ 2) • dh := sspZ_apply _ _ _ _ _ _ _ _ _ _ _
  by_cases hhval : hval ≤ 0
  · have hmax : max 0 hval = 0 := max_eq_left hhval
    have hz_v : sspZ Y f g h zeta xi α β x₀ ω k = v_k := by
      rw [hz_eq]
      exact ite_eq_left_iff.mpr fun hnot ↦ (hnot hhval).elim
    rw [hz_v, Optimization.metricProj_eq_self hv_k, hmax]
    simp
  · have hhval_pos : 0 < hval := not_le.mp hhval
    have hm_ne : Nonempty (Fin m) := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      have hzero : hval = 0 := by
        dsimp only [hval]
        rw [stochConstr_apply]
        simp
      linarith
    obtain ⟨hconv_sc, hdh_le⟩ :=
      norm_canonicalSubgrad_stochConstr_le hh hbdd_h hxi hv_k
    have hdh_sub : dh ∈ Optimization.hilbertSubdiff (stochConstr h xi_k) v_k :=
      canonicalSubgrad_mem_hilbertSubdiff hconv_sc v_k
    have hy_le : stochConstr h xi_k y ≤ 0 := by
      have hm := le_max_right 0 (stochConstr h xi_k y)
      rwa [hy_feas] at hm
    have hinner_ge : hval ≤ ⟪dh, v_k - y⟫_ℝ := by
      have hsub := (Optimization.mem_hilbertSubdiff_iff.mp hdh_sub) y
      have hneg : ⟪dh, y - v_k⟫_ℝ = -⟪dh, v_k - y⟫_ℝ := by
        rw [← neg_sub v_k y, inner_neg_right]
      dsimp only [hval] at *
      linarith
    have hdh_ne : dh ≠ 0 := by
      intro h0
      rw [h0, inner_zero_left] at hinner_ge
      linarith
    have hdh_pos : 0 < ‖dh‖ := norm_pos_iff.mpr hdh_ne
    have hdh_sq_pos : 0 < ‖dh‖ ^ 2 := sq_pos_of_pos hdh_pos
    have hBh_pos : 0 < B_h_cal := lt_of_lt_of_le hdh_pos hdh_le
    have hnonexp : ‖Optimization.metricProj Y (sspZ Y f g h zeta xi α β x₀ ω k) - y‖ ^ 2 ≤
        ‖sspZ Y f g h zeta xi α β x₀ ω k - y‖ ^ 2 := by
      have hstep_proj := Optimization.norm_projSubgradStep_sub_le (X := Y) 0 0
        (sspZ Y f g h zeta xi α β x₀ ω k) hy
      rw [Optimization.projSubgradStep_zero_step, zero_smul, sub_zero] at hstep_proj
      exact pow_le_pow_left₀ (norm_nonneg _) hstep_proj 2
    have hz_val : sspZ Y f g h zeta xi α β x₀ ω k = v_k - (β * hval / ‖dh‖ ^ 2) • dh := by
      rw [hz_eq, ite_eq_right_iff.mpr (fun hle ↦ (hhval hle).elim)]
    have hz_sq : ‖sspZ Y f g h zeta xi α β x₀ ω k - y‖ ^ 2 ≤
        ‖v_k - y‖ ^ 2 - β * (2 - β) * hval ^ 2 / ‖dh‖ ^ 2 := by
      rw [hz_val, show v_k - (β * hval / ‖dh‖ ^ 2) • dh - y =
          (v_k - y) - (β * hval / ‖dh‖ ^ 2) • dh by abel,
        norm_sub_sq_real, real_inner_smul_right, real_inner_comm dh (v_k - y),
        norm_smul, Real.norm_of_nonneg (div_nonneg (mul_nonneg hβ₀.le hhval_pos.le) hdh_sq_pos.le),
        mul_pow]
      have hterm1 : 2 * ((β * hval / ‖dh‖ ^ 2) * hval) ≤
          2 * ((β * hval / ‖dh‖ ^ 2) * ⟪dh, v_k - y⟫_ℝ) := by
        have hc_nn : 0 ≤ 2 * (β * hval / ‖dh‖ ^ 2) := by positivity
        nlinarith
      have hsimp : -2 * ((β * hval / ‖dh‖ ^ 2) * hval) +
          (β * hval / ‖dh‖ ^ 2) ^ 2 * ‖dh‖ ^ 2 =
          -(β * (2 - β) * hval ^ 2 / ‖dh‖ ^ 2) := by
        field_simp [hdh_sq_pos.ne']
        ring
      linarith
    have hdiv_le : β * (2 - β) * hval ^ 2 / B_h_cal ^ 2 ≤
        β * (2 - β) * hval ^ 2 / ‖dh‖ ^ 2 := by
      have hnum_nn : 0 ≤ β * (2 - β) * hval ^ 2 :=
        mul_nonneg (mul_nonneg hβ₀.le (sub_pos.mpr hβ₂).le) (sq_nonneg hval)
      have hsq_le : ‖dh‖ ^ 2 ≤ B_h_cal ^ 2 := pow_le_pow_left₀ hdh_pos.le hdh_le 2
      exact div_le_div_of_nonneg_left hnum_nn hdh_sq_pos hsq_le
    have hmax_pos : max 0 hval = hval := max_eq_right hhval_pos.le
    rw [hmax_pos]
    exact hnonexp.trans (hz_sq.trans (by linarith))

/-- Feasible-distance monotonicity: for nonempty feasible set `X = feasibleSet Y h`,
`Metric.infDist x_{k+1} X ≤ Metric.infDist v_k X`. -/
theorem infDist_iter_le_prev {n N m : ℕ} {Ω₁ Ω₂ : Type*}
    {Y : Set (Vec n)} (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    (f g : Fin N → Vec n → ℝ) {h : Fin m → Vec n → ℝ} (hh : ∀ j, ConvexOn ℝ Set.univ (h j))
    {B_h : Fin m → ℝ} (hbdd_h : HasBoundedConstrSubgrad Y h B_h)
    (zeta : Ω₁ → Fin N → ℝ) (xi : Ω₂ → Fin m → ℝ) {xiBar : ℝ}
    (α : ℕ → ℝ) {β : ℝ} (hβ₀ : 0 < β) (hβ₂ : β < 2)
    {x₀ : Vec n} (hx₀ : x₀ ∈ Y) (hX_ne : (feasibleSet Y h).Nonempty)
    (ω : ℕ → Ω₁ × Ω₂) (k : ℕ)
    (hxi : ∀ j, 0 ≤ xi (ω k).2 j ∧ xi (ω k).2 j ≤ xiBar) :
    Metric.infDist (sspIter Y f g h zeta xi α β x₀ ω (k + 1)) (feasibleSet Y h) ≤
      Metric.infDist (sspV Y f g h zeta xi α β x₀ ω k) (feasibleSet Y h) := by
  set X := feasibleSet Y h
  have hX_closed : IsClosed X := isClosed_feasibleSet hY_closed hh
  have hX_conv : Convex ℝ X := convex_feasibleSet hY_conv hh
  set v_k := sspV Y f g h zeta xi α β x₀ ω k
  set y := Optimization.metricProj X v_k
  have hy_X : y ∈ X := Optimization.metricProj_mem hX_ne hX_closed hX_conv v_k
  have hy_Y : y ∈ Y := feasibleSet_subset_domain Y h hy_X
  have hy_feas : max 0 (stochConstr h (xi (ω k).2) y) = 0 := by
    refine max_eq_left ?_
    rw [stochConstr_apply]
    by_cases hm : Nonempty (Fin m)
    · exact ciSup_le fun j ↦ mul_nonpos_of_nonneg_of_nonpos (hxi j).1
        ((mem_feasibleSet_iff.mp hy_X).2 j)
    · rw [not_nonempty_iff] at hm
      simp
  have hcontr := feasibility_step_contraction hY_closed hY_conv f g hh hbdd_h zeta xi α
    hβ₀ hβ₂ hx₀ ω k hxi hy_Y hy_feas
  have hnonneg : 0 ≤ β * (2 - β) * (max 0 (stochConstr h (xi (ω k).2) v_k)) ^ 2 /
      (stochConstrB B_h xiBar) ^ 2 :=
    div_nonneg (mul_nonneg (mul_nonneg hβ₀.le (sub_pos.mpr hβ₂).le) (sq_nonneg _)) (sq_nonneg _)
  have hsq_le : ‖sspIter Y f g h zeta xi α β x₀ ω (k + 1) - y‖ ^ 2 ≤ ‖v_k - y‖ ^ 2 := by
    linarith
  have hdist1 : Metric.infDist (sspIter Y f g h zeta xi α β x₀ ω (k + 1)) X ≤
      ‖sspIter Y f g h zeta xi α β x₀ ω (k + 1) - y‖ := by
    rw [← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem hy_X
  have hdist2 : Metric.infDist v_k X = ‖v_k - y‖ :=
    infDist_eq_norm_sub_metricProj hX_ne hX_closed hX_conv v_k
  have hnorm_le : ‖sspIter Y f g h zeta xi α β x₀ ω (k + 1) - y‖ ≤ ‖v_k - y‖ := by
    nlinarith [norm_nonneg (sspIter Y f g h zeta xi α β x₀ ω (k + 1) - y), norm_nonneg (v_k - y)]
  exact hdist1.trans (hnorm_le.trans_eq hdist2.symm)

/-- For any `q ≥ 1`, `(Metric.infDist x_{k+1} X)^(2 * q) ≤ (Metric.infDist v_k X)^(2 * q)`. -/
theorem dist_sq_rpow_iter_le_prev {n N m : ℕ} {Ω₁ Ω₂ : Type*}
    {Y : Set (Vec n)} (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    (f g : Fin N → Vec n → ℝ) {h : Fin m → Vec n → ℝ} (hh : ∀ j, ConvexOn ℝ Set.univ (h j))
    {B_h : Fin m → ℝ} (hbdd_h : HasBoundedConstrSubgrad Y h B_h)
    (zeta : Ω₁ → Fin N → ℝ) (xi : Ω₂ → Fin m → ℝ) {xiBar : ℝ}
    (α : ℕ → ℝ) {β : ℝ} (hβ₀ : 0 < β) (hβ₂ : β < 2)
    {x₀ : Vec n} (hx₀ : x₀ ∈ Y) (hX_ne : (feasibleSet Y h).Nonempty)
    (ω : ℕ → Ω₁ × Ω₂) (k : ℕ)
    (hxi : ∀ j, 0 ≤ xi (ω k).2 j ∧ xi (ω k).2 j ≤ xiBar)
    {q : ℝ} (hq : 1 ≤ q) :
    (Metric.infDist (sspIter Y f g h zeta xi α β x₀ ω (k + 1)) (feasibleSet Y h)) ^ (2 * q) ≤
      (Metric.infDist (sspV Y f g h zeta xi α β x₀ ω k) (feasibleSet Y h)) ^ (2 * q) :=
  Real.rpow_le_rpow Metric.infDist_nonneg
    (infDist_iter_le_prev hY_closed hY_conv f g hh hbdd_h zeta xi α hβ₀ hβ₂ hx₀ hX_ne ω k hxi)
    (by linarith)

/-- Stochastic Hölderian error bound: under `HasHolderianGrowth`, `0 ≤ ξ`, and `∀ j, 0 < 𝔼[ξ^j]`,
both `c = stochHolderConst P₂ xi cbar` and `c_sq = stochHolderConstSq P₂ xi cbar` are positive and
satisfy `(Metric.infDist y X)^(2 * q) ≤ c * ∫ ω₂, (max 0 (stochConstr h (xi ω₂) y))^2 ∂P₂` on
`Y`. -/
theorem stoch_holderian_growth {n m : ℕ} [NeZero m] {Ω₂ : Type*}
    [Finite Ω₂] [MeasurableSpace Ω₂] [MeasurableSingletonClass Ω₂]
    (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂]
    {Y : Set (Vec n)} {h : Fin m → Vec n → ℝ} {cbar q : ℝ}
    (hhold : HasHolderianGrowth Y h cbar q)
    {xi : Ω₂ → Fin m → ℝ} (hxi_nn : ∀ ω₂ j, 0 ≤ xi ω₂ j)
    (hxi_pos : ∀ j : Fin m, 0 < ∫ ω₂, xi ω₂ j ∂P₂) :
    0 < stochHolderConst P₂ xi cbar ∧
      stochHolderConst P₂ xi cbar ≤ stochHolderConstSq P₂ xi cbar ∧
      ∀ y ∈ Y, (Metric.infDist y (feasibleSet Y h)) ^ (2 * q) ≤
        stochHolderConst P₂ xi cbar *
          ∫ ω₂, (max 0 (stochConstr h (xi ω₂) y)) ^ 2 ∂P₂ := by
  rw [hasHolderianGrowth_def] at hhold
  let _ : Fintype Ω₂ := Fintype.ofFinite Ω₂
  have hjensen (j : Fin m) : (∫ ω₂, xi ω₂ j ∂P₂) ^ 2 ≤ ∫ ω₂, (xi ω₂ j) ^ 2 ∂P₂ := by
    have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun r : ℝ ↦ r ^ (2 : ℝ)) := convexOn_rpow one_le_two
    have hcont : ContinuousOn (fun r : ℝ ↦ r ^ (2 : ℝ)) (Set.Ici 0) :=
      (Continuous.rpow_const continuous_id fun _ ↦ Or.inr zero_le_two).continuousOn
    have hmem : ∀ᵐ ω₂ ∂P₂, xi ω₂ j ∈ Set.Ici (0 : ℝ) :=
      Filter.Eventually.of_forall fun ω₂ ↦ hxi_nn ω₂ j
    have hj := ConvexOn.map_integral_le hconv hcont isClosed_Ici hmem
      Integrable.of_finite Integrable.of_finite
    have hpow (r : ℝ) : r ^ (2 : ℝ) = r ^ 2 := Real.rpow_natCast r 2
    simpa only [Function.comp_def, hpow] using hj
  have hp1_pos : 0 < ⨅ j : Fin m, ∫ ω₂, xi ω₂ j ∂P₂ := by
    obtain ⟨j_min, _, hj_min⟩ := Finset.exists_min_image Finset.univ
      (fun j : Fin m ↦ ∫ ω₂, xi ω₂ j ∂P₂) Finset.univ_nonempty
    exact lt_of_lt_of_le (hxi_pos j_min) (le_ciInf fun j ↦ hj_min j (Finset.mem_univ j))
  have hp2_ge : (⨅ j : Fin m, ∫ ω₂, xi ω₂ j ∂P₂) ^ 2 ≤
      ⨅ j : Fin m, ∫ ω₂, (xi ω₂ j) ^ 2 ∂P₂ := by
    refine le_ciInf fun j ↦ ?_
    have hle : ⨅ l : Fin m, ∫ ω₂, xi ω₂ l ∂P₂ ≤ ∫ ω₂, xi ω₂ j ∂P₂ :=
      ciInf_le (Finite.bddBelow_range _) j
    exact (pow_le_pow_left₀ hp1_pos.le hle 2).trans (hjensen j)
  have hp2_pos : 0 < ⨅ j : Fin m, ∫ ω₂, (xi ω₂ j) ^ 2 ∂P₂ :=
    lt_of_lt_of_le (sq_pos_of_pos hp1_pos) hp2_ge
  have hc_pos : 0 < stochHolderConst P₂ xi cbar := by
    rw [stochHolderConst_def]
    exact div_pos hhold.1 hp2_pos
  have hc_le_sq : stochHolderConst P₂ xi cbar ≤ stochHolderConstSq P₂ xi cbar := by
    rw [stochHolderConst_def, stochHolderConstSq_def]
    exact div_le_div_of_nonneg_left hhold.1.le (sq_pos_of_pos hp1_pos) hp2_ge
  refine ⟨hc_pos, hc_le_sq, fun y hy ↦ ?_⟩
  have hmax_le : (max 0 (maxConstr h y)) ^ 2 ≤
      (1 / ⨅ j : Fin m, ∫ ω₂, (xi ω₂ j) ^ 2 ∂P₂) *
        ∫ ω₂, (max 0 (stochConstr h (xi ω₂) y)) ^ 2 ∂P₂ := by
    by_cases hpos : maxConstr h y ≤ 0
    · rw [max_eq_left hpos, zero_pow two_ne_zero]
      exact mul_nonneg (one_div_nonneg.mpr hp2_pos.le) (integral_nonneg fun _ ↦ sq_nonneg _)
    · obtain ⟨j₀, _, hj₀_max⟩ := Finset.exists_max_image Finset.univ
        (fun j : Fin m ↦ h j y) Finset.univ_nonempty
      have hj₀_eq : maxConstr h y = h j₀ y :=
        le_antisymm (maxConstr_le_iff.mpr fun j ↦ hj₀_max j (Finset.mem_univ j))
          (le_maxConstr h y j₀)
      have hj₀_pos : 0 < h j₀ y := by
        rw [hj₀_eq] at hpos
        exact not_le.mp hpos
      have hpt (ω₂ : Ω₂) : (xi ω₂ j₀) ^ 2 * (h j₀ y) ^ 2 ≤
          (max 0 (stochConstr h (xi ω₂) y)) ^ 2 := by
        have h1 : xi ω₂ j₀ * h j₀ y ≤ max 0 (stochConstr h (xi ω₂) y) :=
          (le_stochConstr h (xi ω₂) y j₀).trans (le_max_right 0 _)
        have hnn : 0 ≤ xi ω₂ j₀ * h j₀ y := mul_nonneg (hxi_nn ω₂ j₀) hj₀_pos.le
        calc (xi ω₂ j₀) ^ 2 * (h j₀ y) ^ 2 = (xi ω₂ j₀ * h j₀ y) ^ 2 := by ring
          _ ≤ (max 0 (stochConstr h (xi ω₂) y)) ^ 2 := pow_le_pow_left₀ hnn h1 2
      have hint := integral_mono (μ := P₂) Integrable.of_finite Integrable.of_finite hpt
      rw [integral_mul_const] at hint
      have hinf_le : (⨅ j : Fin m, ∫ ω₂, (xi ω₂ j) ^ 2 ∂P₂) * (h j₀ y) ^ 2 ≤
          ∫ ω₂, (max 0 (stochConstr h (xi ω₂) y)) ^ 2 ∂P₂ :=
        (mul_le_mul_of_nonneg_right (ciInf_le (Finite.bddBelow_range _) j₀)
          (sq_nonneg _)).trans hint
      rw [hj₀_eq, max_eq_right hj₀_pos.le]
      have hdiv := mul_le_mul_of_nonneg_left hinf_le (one_div_nonneg.mpr hp2_pos.le)
      rwa [← mul_assoc, one_div_mul_cancel hp2_pos.ne', one_mul] at hdiv
  calc (Metric.infDist y (feasibleSet Y h)) ^ (2 * q)
      ≤ cbar * (max 0 (maxConstr h y)) ^ 2 := hhold.2.2 y hy
    _ ≤ cbar * ((1 / ⨅ j : Fin m, ∫ ω₂, (xi ω₂ j) ^ 2 ∂P₂) *
          ∫ ω₂, (max 0 (stochConstr h (xi ω₂) y)) ^ 2 ∂P₂) :=
        mul_le_mul_of_nonneg_left hmax_le hhold.1.le
    _ = stochHolderConst P₂ xi cbar *
          ∫ ω₂, (max 0 (stochConstr h (xi ω₂) y)) ^ 2 ∂P₂ := by
        rw [stochHolderConst_def]
        ring

private lemma iter_opt_dist_recurrence_of_holder {n N m : ℕ} [NeZero m] {Ω₁ Ω₂ : Type*}
    [Finite Ω₁] [MeasurableSpace Ω₁] [MeasurableSingletonClass Ω₁]
    [Finite Ω₂] [MeasurableSpace Ω₂] [MeasurableSingletonClass Ω₂]
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {Y : Set (Vec n)} (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    {f g : Fin N → Vec n → ℝ} (hf : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hg : ∀ i, ConvexOn ℝ Set.univ (g i))
    {h : Fin m → Vec n → ℝ} (hh : ∀ j, ConvexOn ℝ Set.univ (h j))
    {Fstar : ℝ} {B_h : Fin m → ℝ} (hbdd_h : HasBoundedConstrSubgrad Y h B_h)
    (zeta : Ω₁ → Fin N → ℝ) {xi : Ω₂ → Fin m → ℝ} {xiBar : ℝ}
    (hxi : IsPositiveConstrSample P₂ xi xiBar)
    (α : ℕ → ℝ) {β : ℝ} (hβ₀ : 0 < β) (hβ₂ : β < 2)
    {x₀ : Vec n} (hx₀ : x₀ ∈ Y) {xStar : Vec n} (hxStar : xStar ∈ optimalSet Y f g h Fstar)
    {c q : ℝ} (hc : 0 < c) (hq : 1 ≤ q)
    (hHolderStoch : ∀ y ∈ Y, (Metric.infDist y (feasibleSet Y h)) ^ (2 * q) ≤
      c * ∫ ω₂, (max 0 (stochConstr h (xi ω₂) y)) ^ 2 ∂P₂)
    {k : ℕ} (hk : 1 ≤ k) :
    let X := feasibleSet Y h
    let Xstar := optimalSet Y f g h Fstar
    let μ := trajMeasure P₁ P₂
    let B_h_cal := stochConstrB B_h xiBar
    ∫ ω, ‖sspIter Y f g h zeta xi α β x₀ ω k -
        Optimization.metricProj Xstar (sspIter Y f g h zeta xi α β x₀ ω k)‖ ^ 2 ∂μ ≤
      ∫ ω, ‖sspV Y f g h zeta xi α β x₀ ω (k - 1) -
          Optimization.metricProj Xstar (sspV Y f g h zeta xi α β x₀ ω (k - 1))‖ ^ 2 ∂μ -
        constrStepsizeConst β c B_h_cal *
          ∫ ω, (Metric.infDist (sspIter Y f g h zeta xi α β x₀ ω k) X) ^ (2 * q) ∂μ := by
  intro X Xstar μ B_h_cal
  obtain ⟨s, rfl⟩ : ∃ s : ℕ, k = s + 1 := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  simp only [Nat.add_sub_cancel]
  have hXstar_ne : Xstar.Nonempty := ⟨xStar, hxStar⟩
  have hXstar_closed : IsClosed Xstar := isClosed_optimalSet hY_closed hf hg hh hxStar
  have hXstar_conv : Convex ℝ Xstar := convex_optimalSet hY_conv hf hg hh hxStar
  have hX_ne : X.Nonempty := ⟨xStar, optimalSet_subset_feasibleSet Y f g h Fstar hxStar⟩
  have hBh_pos : 0 < B_h_cal := stochConstrB_pos P₂ hbdd_h hxi
  have hC_pos : 0 < constrStepsizeConst β c B_h_cal :=
    constrStepsizeConst_pos hβ₀ hβ₂ hc hBh_pos
  rw [hasBoundedConstrSubgrad_def] at hbdd_h
  rw [isPositiveConstrSample_def] at hxi
  let _ : Fintype Ω₁ := Fintype.ofFinite Ω₁
  let _ : Fintype Ω₂ := Fintype.ofFinite Ω₂
  obtain ⟨d₁⟩ : Nonempty Ω₁ := Measure.nonempty_of_neZero P₁
  obtain ⟨d₂⟩ : Nonempty Ω₂ := Measure.nonempty_of_neZero P₂
  rw [integral_trajMeasure_ext_step P₁ P₂ d₁ d₂ s (fun ω ω' hω ↦ by
      rw [sspIter_congr_prefix Y f g h zeta xi α β x₀ (s + 1) hω]),
    integral_trajMeasure_ext_step P₁ P₂ d₁ d₂ s (fun ω ω' hω ↦ by
      rw [sspV_congr_prefix Y f g h zeta xi α β x₀ s fun t ht ↦ hω t (Nat.lt_succ_of_le ht)]),
    integral_trajMeasure_ext_step P₁ P₂ d₁ d₂ s (fun ω ω' hω ↦ by
      rw [sspIter_congr_prefix Y f g h zeta xi α β x₀ (s + 1) hω])]
  let ν := Measure.pi fun _ : Fin s ↦ P₁.prod P₂
  let ΨL : (Fin (s + 1) → Ω₁ × Ω₂) → ℝ := fun y ↦
    ‖sspIter Y f g h zeta xi α β x₀ (extTraj d₁ d₂ (s + 1) y) (s + 1) -
      Optimization.metricProj Xstar
        (sspIter Y f g h zeta xi α β x₀ (extTraj d₁ d₂ (s + 1) y) (s + 1))‖ ^ 2
  let ΨV : (Fin (s + 1) → Ω₁ × Ω₂) → ℝ := fun y ↦
    ‖sspV Y f g h zeta xi α β x₀ (extTraj d₁ d₂ (s + 1) y) s -
      Optimization.metricProj Xstar (sspV Y f g h zeta xi α β x₀ (extTraj d₁ d₂ (s + 1) y) s)‖ ^ 2
  let ΨD : (Fin (s + 1) → Ω₁ × Ω₂) → ℝ := fun y ↦
    (Metric.infDist (sspIter Y f g h zeta xi α β x₀ (extTraj d₁ d₂ (s + 1) y) (s + 1)) X) ^ (2 * q)
  change (∫ ω_prev, ∫ z, ΨL (Fin.snoc ω_prev z) ∂(P₁.prod P₂) ∂ν) ≤
    (∫ ω_prev, ∫ z, ΨV (Fin.snoc ω_prev z) ∂(P₁.prod P₂) ∂ν) -
      constrStepsizeConst β c B_h_cal * (∫ ω_prev, ∫ z, ΨD (Fin.snoc ω_prev z) ∂(P₁.prod P₂) ∂ν)
  have hstep (ω_prev : Fin s → Ω₁ × Ω₂) :
      ∫ z : Ω₁ × Ω₂, ΨL (Fin.snoc ω_prev z) ∂(P₁.prod P₂) ≤
        (∫ z : Ω₁ × Ω₂, ΨV (Fin.snoc ω_prev z) ∂(P₁.prod P₂)) -
          constrStepsizeConst β c B_h_cal *
            (∫ z : Ω₁ × Ω₂, ΨD (Fin.snoc ω_prev z) ∂(P₁.prod P₂)) := by
    rw [MeasureTheory.integral_prod _ Integrable.of_finite,
      MeasureTheory.integral_prod _ Integrable.of_finite,
      MeasureTheory.integral_prod _ Integrable.of_finite]
    have hω₁_step (ω₁ : Ω₁) :
        ∫ ω₂ : Ω₂, ΨL (Fin.snoc ω_prev (ω₁, ω₂)) ∂P₂ ≤
          (∫ ω₂ : Ω₂, ΨV (Fin.snoc ω_prev (ω₁, ω₂)) ∂P₂) -
            constrStepsizeConst β c B_h_cal *
              (∫ ω₂ : Ω₂, ΨD (Fin.snoc ω_prev (ω₁, ω₂)) ∂P₂) := by
      let traj₀ := extTraj d₁ d₂ (s + 1) (Fin.snoc ω_prev (ω₁, d₂))
      set v_s := sspV Y f g h zeta xi α β x₀ traj₀ s
      have hv_indep (ω₂ : Ω₂) :
          sspV Y f g h zeta xi α β x₀ (extTraj d₁ d₂ (s + 1) (Fin.snoc ω_prev (ω₁, ω₂))) s =
            v_s := by
        dsimp only [v_s, traj₀]
        rw [sspV_eq_metricProj, sspV_eq_metricProj, sspU_apply, sspU_apply]
        have hx_eq :
            sspIter Y f g h zeta xi α β x₀ (extTraj d₁ d₂ (s + 1) (Fin.snoc ω_prev (ω₁, ω₂))) s =
              sspIter Y f g h zeta xi α β x₀ (extTraj d₁ d₂ (s + 1) (Fin.snoc ω_prev (ω₁, d₂))) s :=
          sspIter_congr_prefix Y f g h zeta xi α β x₀ s fun t ht ↦ by
            rw [extTraj_snoc_lt _ _ _ _ ht, extTraj_snoc_lt _ _ _ _ ht]
        have hfst_eq : (extTraj d₁ d₂ (s + 1) (Fin.snoc ω_prev (ω₁, ω₂)) s).1 =
            (extTraj d₁ d₂ (s + 1) (Fin.snoc ω_prev (ω₁, d₂)) s).1 := by
          simp
        rw [hx_eq, hfst_eq]
      have hv_Y : v_s ∈ Y := sspV_mem ⟨x₀, hx₀⟩ hY_closed hY_conv f g h zeta xi α β x₀ traj₀ s
      set vbar_s := Optimization.metricProj Xstar v_s
      have hvbar_opt : vbar_s ∈ Xstar :=
        Optimization.metricProj_mem hXstar_ne hXstar_closed hXstar_conv v_s
      have hvbar_X : vbar_s ∈ X := optimalSet_subset_feasibleSet Y f g h Fstar hvbar_opt
      have hvbar_Y : vbar_s ∈ Y := feasibleSet_subset_domain Y h hvbar_X
      have hΨV_eval : ∫ ω₂ : Ω₂, ΨV (Fin.snoc ω_prev (ω₁, ω₂)) ∂P₂ = ‖v_s - vbar_s‖ ^ 2 := by
        dsimp only [ΨV]
        simp_rw [hv_indep]
        simp [vbar_s]
      rw [hΨV_eval]
      have hpt (ω₂ : Ω₂) : ΨL (Fin.snoc ω_prev (ω₁, ω₂)) ≤
          ‖v_s - vbar_s‖ ^ 2 -
            (β * (2 - β) / B_h_cal ^ 2) * (max 0 (stochConstr h (xi ω₂) v_s)) ^ 2 := by
        let traj := extTraj d₁ d₂ (s + 1) (Fin.snoc ω_prev (ω₁, ω₂))
        have hsnd : (traj s).2 = ω₂ := by simp [traj]
        have hvbar_feas : max 0 (stochConstr h (xi (traj s).2) vbar_s) = 0 := by
          rw [hsnd]; refine max_eq_left ?_; rw [stochConstr_apply]
          exact ciSup_le fun j ↦ mul_nonpos_of_nonneg_of_nonpos (hxi.1 ω₂ j).1
            ((mem_feasibleSet_iff.mp hvbar_X).2 j)
        have hcontr := feasibility_step_contraction hY_closed hY_conv f g hh
          (hasBoundedConstrSubgrad_def Y h B_h ▸ hbdd_h) zeta xi α hβ₀ hβ₂ hx₀ traj s
          (fun j ↦ by rw [hsnd]; exact hxi.1 ω₂ j) hvbar_Y hvbar_feas
        have hproj_le : ‖sspIter Y f g h zeta xi α β x₀ traj (s + 1) -
            Optimization.metricProj Xstar (sspIter Y f g h zeta xi α β x₀ traj (s + 1))‖ ^ 2 ≤
            ‖sspIter Y f g h zeta xi α β x₀ traj (s + 1) - vbar_s‖ ^ 2 := by
          have hdist : Metric.infDist (sspIter Y f g h zeta xi α β x₀ traj (s + 1)) Xstar ≤
              ‖sspIter Y f g h zeta xi α β x₀ traj (s + 1) - vbar_s‖ := by
            rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hvbar_opt
          rw [infDist_eq_norm_sub_metricProj hXstar_ne hXstar_closed hXstar_conv] at hdist
          exact pow_le_pow_left₀ (norm_nonneg _) hdist 2
        dsimp only [ΨL]
        change ‖sspIter Y f g h zeta xi α β x₀ traj (s + 1) -
          Optimization.metricProj Xstar (sspIter Y f g h zeta xi α β x₀ traj (s + 1))‖ ^ 2 ≤ _
        have hv_t : sspV Y f g h zeta xi α β x₀ traj s = v_s := hv_indep ω₂
        dsimp only at hcontr
        rw [hv_t, hsnd] at hcontr
        refine hproj_le.trans (hcontr.trans_eq ?_)
        ring
      have hint_L := integral_mono (μ := P₂) Integrable.of_finite Integrable.of_finite hpt
      have hc_v : ∫ _ : Ω₂, ‖v_s - vbar_s‖ ^ 2 ∂P₂ = ‖v_s - vbar_s‖ ^ 2 := by simp
      rw [integral_sub Integrable.of_finite Integrable.of_finite, hc_v,
        integral_const_mul] at hint_L
      have hhold_div : (β * (2 - β) / (c * B_h_cal ^ 2)) * (Metric.infDist v_s X) ^ (2 * q) ≤
          (β * (2 - β) / B_h_cal ^ 2) *
            ∫ ω₂ : Ω₂, (max 0 (stochConstr h (xi ω₂) v_s)) ^ 2 ∂P₂ := by
        have hmul := mul_le_mul_of_nonneg_left (hHolderStoch v_s hv_Y)
          (div_nonneg (mul_nonneg hβ₀.le (sub_pos.mpr hβ₂).le)
            (mul_nonneg hc.le (sq_nonneg B_h_cal)))
        have hsimp : (β * (2 - β) / (c * B_h_cal ^ 2)) *
            (c * ∫ ω₂ : Ω₂, (max 0 (stochConstr h (xi ω₂) v_s)) ^ 2 ∂P₂) =
            (β * (2 - β) / B_h_cal ^ 2) *
              ∫ ω₂ : Ω₂, (max 0 (stochConstr h (xi ω₂) v_s)) ^ 2 ∂P₂ := by
          field_simp [hc.ne', hBh_pos.ne']
        rwa [hsimp] at hmul
      have hdist_pt (ω₂ : Ω₂) : ΨD (Fin.snoc ω_prev (ω₁, ω₂)) ≤
          (Metric.infDist v_s X) ^ (2 * q) := by
        let traj := extTraj d₁ d₂ (s + 1) (Fin.snoc ω_prev (ω₁, ω₂))
        have hsnd : (traj s).2 = ω₂ := by simp [traj]
        have hrpow := dist_sq_rpow_iter_le_prev hY_closed hY_conv f g hh
          (hasBoundedConstrSubgrad_def Y h B_h ▸ hbdd_h) zeta xi α hβ₀ hβ₂ hx₀ hX_ne traj s
          (fun j ↦ by rw [hsnd]; exact hxi.1 ω₂ j) hq
        rwa [hv_indep ω₂] at hrpow
      have hint_D : ∫ ω₂ : Ω₂, ΨD (Fin.snoc ω_prev (ω₁, ω₂)) ∂P₂ ≤
          (Metric.infDist v_s X) ^ (2 * q) := by
        have hm := integral_mono (μ := P₂) Integrable.of_finite Integrable.of_finite hdist_pt
        have hcv : ∫ _ : Ω₂, (Metric.infDist v_s X) ^ (2 * q) ∂P₂ =
            (Metric.infDist v_s X) ^ (2 * q) := by simp
        rwa [hcv] at hm
      have hC_mul := mul_le_mul_of_nonneg_left hint_D hC_pos.le
      rw [constrStepsizeConst_def β c B_h_cal] at hC_mul ⊢
      linarith
    have hint1 := integral_mono (μ := P₁) Integrable.of_finite Integrable.of_finite hω₁_step
    rwa [integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul] at hint1
  have hint_outer := integral_mono (μ := ν) Integrable.of_finite Integrable.of_finite hstep
  rwa [integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul] at hint_outer

/-- Under convexity of `f_i`, `g_i`, `h_j`, bounded constraint subgradients
(`HasBoundedConstrSubgrad`), `(cbar, q)`-Hölderian growth (`HasHolderianGrowth`), admissible
constraint sampling (`IsPositiveConstrSample P₂ xi xiBar`), `0 < β < 2`, closed convex `Y` with
`x₀ ∈ Y`, and optimal solution `xStar ∈ optimalSet Y f g h Fstar`, for every `k ≥ 1` the expected
squared distance from `x_k` to `X^*` contracts relative to `v_{k-1}` by expected `2q`-th power
feasible distance. -/
theorem iter_opt_dist_recurrence {n N m : ℕ} [NeZero m] {Ω₁ Ω₂ : Type*}
    [Finite Ω₁] [MeasurableSpace Ω₁] [MeasurableSingletonClass Ω₁]
    [Finite Ω₂] [MeasurableSpace Ω₂] [MeasurableSingletonClass Ω₂]
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {Y : Set (Vec n)} (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    {f g : Fin N → Vec n → ℝ} (hf : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hg : ∀ i, ConvexOn ℝ Set.univ (g i))
    {h : Fin m → Vec n → ℝ} (hh : ∀ j, ConvexOn ℝ Set.univ (h j))
    {Fstar cbar q : ℝ} {B_h : Fin m → ℝ}
    (hbdd_h : HasBoundedConstrSubgrad Y h B_h)
    (hhold : HasHolderianGrowth Y h cbar q)
    (zeta : Ω₁ → Fin N → ℝ) {xi : Ω₂ → Fin m → ℝ} {xiBar : ℝ}
    (hxi : IsPositiveConstrSample P₂ xi xiBar)
    (α : ℕ → ℝ) {β : ℝ} (hβ₀ : 0 < β) (hβ₂ : β < 2)
    {x₀ : Vec n} (hx₀ : x₀ ∈ Y) {xStar : Vec n} (hxStar : xStar ∈ optimalSet Y f g h Fstar)
    {k : ℕ} (hk : 1 ≤ k) :
    let X := feasibleSet Y h
    let Xstar := optimalSet Y f g h Fstar
    let μ := trajMeasure P₁ P₂
    let B_h_cal := stochConstrB B_h xiBar
    let c := stochHolderConst P₂ xi cbar
    ∫ ω, ‖sspIter Y f g h zeta xi α β x₀ ω k -
        Optimization.metricProj Xstar (sspIter Y f g h zeta xi α β x₀ ω k)‖ ^ 2 ∂μ ≤
      ∫ ω, ‖sspV Y f g h zeta xi α β x₀ ω (k - 1) -
          Optimization.metricProj Xstar (sspV Y f g h zeta xi α β x₀ ω (k - 1))‖ ^ 2 ∂μ -
        constrStepsizeConst β c B_h_cal *
          ∫ ω, (Metric.infDist (sspIter Y f g h zeta xi α β x₀ ω k) X) ^ (2 * q) ∂μ := by
  have hxi' := isPositiveConstrSample_def P₂ xi xiBar ▸ hxi
  obtain ⟨hc_pos, _, hHolderStoch⟩ :=
    stoch_holderian_growth P₂ hhold (fun ω₂ j ↦ (hxi'.1 ω₂ j).1) hxi'.2
  have hq : 1 ≤ q := (hasHolderianGrowth_def Y h cbar q ▸ hhold).2.1
  exact iter_opt_dist_recurrence_of_holder P₁ P₂ hY_closed hY_conv hf hg hh hbdd_h
    zeta hxi α hβ₀ hβ₂ hx₀ hxStar hc_pos hq hHolderStoch hk

end

end Papers.arxiv_2401_10616
