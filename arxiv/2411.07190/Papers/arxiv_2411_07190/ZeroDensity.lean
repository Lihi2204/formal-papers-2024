module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergii Favorov, "Application of Meyer's
   theorem on quasicrystals to exponential polynomials and Dirichlet series", arXiv:2411.07190,
   https://arxiv.org/abs/2411.07190, DOI: https://doi.org/10.1007/s00013-025-02140-y. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_07190/README.md.
-/

public import Papers.arxiv_2411_07190.StripAlmostPeriodic
public import Mathlib.Analysis.Meromorphic.Order

import Mathlib.Analysis.Complex.JensenFormula

/-!
# Uniform Zero-Count and Vertical-Line Lower Bounds for Real-Rooted Dirichlet Series

This module establishes the uniform unit-interval zero-count bound and the vertical-line lower
bound for absolutely convergent Dirichlet series `Q` with bounded real frequency support and only
real zeros in S. Yu. Favorov,
*Application of Meyer's theorem on quasicrystals to exponential polynomials and Dirichlet series*
(`arXiv:2411.07190`, lines 164–170 and 205–210):

1. **Uniform zero-count bound on unit intervals**:
   `DirichletSeries.exists_uniform_zero_count_bound`, bounding the number of zeros
   (with multiplicity) in `[x, x + 1]` uniformly in `x ∈ ℝ` via Jensen's inequality on disks
   centered at `x + i`.
2. **Vertical-line lower bounds**: `DirichletSeries.exists_vertical_lines_lower_bound`, producing
   sequences `L_k → +∞` and `L'_k → -∞` along which `‖Q(x + iy)‖` is uniformly bounded away
   from zero for `|y| ≤ η`.

## Main declarations

* `Papers.arxiv_2411_07190.DirichletSeries.exists_uniform_zero_count_bound`
* `Papers.arxiv_2411_07190.DirichletSeries.exists_vertical_lines_lower_bound`

## Source correspondence

From `main.tex` (`arXiv:2411.07190`):
* Lines 164–170: `DirichletSeries.exists_uniform_zero_count_bound`
* Lines 205–210: `DirichletSeries.exists_vertical_lines_lower_bound`

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_2411_07190

/-! ### Uniform Zero-Count and Vertical-Line Lower Bounds -/

private lemma DirichletSeries.analyticOrderAt_ne_top_of_hasOnlyRealZeros
    {Q : DirichletSeries} (hreal : HasOnlyRealZeros (Q : ℂ → ℂ)) (w : ℂ) :
    analyticOrderAt (Q : ℂ → ℂ) w ≠ ⊤ := by
  have hf_an : AnalyticOnNhd ℂ (Q : ℂ → ℂ) Set.univ :=
    fun z _ ↦ Q.differentiable.analyticAt z
  intro htop
  rcases hf_an.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with
    h0 | hne
  · exact hreal.apply_I_ne_zero (h0 (Set.mem_univ Complex.I))
  · have h1 : ∀ᶠ z in 𝓝[≠] w, (Q : ℂ → ℂ) z ≠ 0 := by
      have hw := mem_codiscreteWithin.mp hne w (Set.mem_univ w)
      rw [← Set.compl_eq_univ_sdiff, Filter.disjoint_principal_right, compl_compl] at hw
      exact hw
    have h2 : ∀ᶠ z in 𝓝[≠] w, (Q : ℂ → ℂ) z = 0 :=
      (analyticOrderAt_eq_top.mp htop).filter_mono nhdsWithin_le_nhds
    obtain ⟨z, hz1, hz2⟩ := (h1.and h2).exists
    exact hz1 hz2

private lemma DirichletSeries.finite_support_analyticOrderNatAt_Icc
    {Q : DirichletSeries} (hreal : HasOnlyRealZeros (Q : ℂ → ℂ)) (x : ℝ) :
    (Function.support fun t : Set.Icc x (x + 1) ↦
      analyticOrderNatAt (Q : ℂ → ℂ) (t : ℂ)).Finite := by
  let c : ℂ := (x : ℂ) + Complex.I
  let U : Set ℂ := Metric.closedBall c |(2 : ℝ)|
  have han_cb : AnalyticOnNhd ℂ (Q : ℂ → ℂ) U := fun z _ ↦ Q.differentiable.analyticAt z
  have hfin : (MeromorphicOn.divisor (Q : ℂ → ℂ) U).support.Finite :=
    (MeromorphicOn.divisor (Q : ℂ → ℂ) U).finiteSupport (isCompact_closedBall _ _)
  let emb : Set.Icc x (x + 1) ↪ ℂ :=
    ⟨fun t ↦ (t.1 : ℂ), fun _ _ h ↦ Subtype.ext (Complex.ofReal_injective h)⟩
  refine (hfin.preimage emb.injective.injOn).subset fun t ht ↦ ?_
  simp only [Function.mem_support, ne_eq, Set.mem_preimage] at ht ⊢
  have ht_cb : emb t ∈ U := by
    rw [Metric.mem_closedBall, dist_eq_norm, abs_of_pos zero_lt_two]
    have hdiff : ((t.1 : ℂ) - c) = (((t.1 - x : ℝ) : ℂ) - Complex.I) := by
      dsimp only [c]; push_cast; ring
    change ‖(t.1 : ℂ) - c‖ ≤ 2
    rw [hdiff, Complex.norm_def]
    have hre : (((t.1 - x : ℝ) : ℂ) - Complex.I).re = t.1 - x := by simp
    have him : (((t.1 - x : ℝ) : ℂ) - Complex.I).im = -1 := by simp
    have htx : 0 ≤ t.1 - x ∧ t.1 - x ≤ 1 := ⟨sub_nonneg.mpr t.2.1, sub_le_iff_le_add'.mpr t.2.2⟩
    have hsq : Complex.normSq (((t.1 - x : ℝ) : ℂ) - Complex.I) ≤ 2 ^ 2 := by
      rw [Complex.normSq_apply, hre, him]; nlinarith
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by norm_num))
  rw [MeromorphicOn.divisor_def, ite_eq_left ⟨han_cb.meromorphicOn, ht_cb⟩,
    (Q.differentiable.analyticAt (emb t)).meromorphicOrderAt_eq]
  obtain ⟨n, hn⟩ :=
    WithTop.ne_top_iff_exists.mp (Q.analyticOrderAt_ne_top_of_hasOnlyRealZeros hreal (t : ℂ))
  have hn_ne : n ≠ 0 := by rw [analyticOrderNatAt, ← hn] at ht; exact ht
  change ((analyticOrderAt (Q : ℂ → ℂ) (t : ℂ)).map (Nat.cast : ℕ → ℤ)).untop₀ ≠ 0
  rw [← hn]
  exact Int.natCast_ne_zero.mpr hn_ne

/-- Uniform bound on the number of zeros (counted with multiplicity) of a real-rooted Dirichlet
series `Q` in every unit interval `[x, x + 1]` (lines 164–170 of `main.tex`). -/
theorem DirichletSeries.exists_uniform_zero_count_bound
    {Q : DirichletSeries} (hreal : HasOnlyRealZeros (Q : ℂ → ℂ)) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ x : ℝ,
      (∑' t : Set.Icc x (x + 1), analyticOrderNatAt (Q : ℂ → ℂ) (t : ℂ)) ≤ K := by
  obtain ⟨m, hm_pos, hm⟩ := Q.exists_strip_lower_bound_of_hasOnlyRealZeros hreal zero_lt_one le_rfl
  obtain ⟨C, _, hC⟩ := Q.norm_le_on_strip 4
  let M : ℝ := max C 1
  have hM1 : 1 ≤ M := le_max_right _ _
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hlog_pos : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  let B : ℝ := Real.log (M / m) / Real.log (3 / 2)
  refine ⟨max 1 (Nat.ceil B), le_max_left _ _, fun x ↦ ?_⟩
  let c : ℂ := (x : ℂ) + Complex.I
  have hc_im : |c.im| = 1 := by simp [c]
  have hc_ge_m : m ≤ ‖Q c‖ := hm c hc_im.ge hc_im.le
  have hc_ne : Q c ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hm_pos hc_ge_m)
  have han : AnalyticOnNhd ℂ (Q : ℂ → ℂ) (Metric.closedBall c |(3 : ℝ)|) :=
    fun z _ ↦ Q.differentiable.analyticAt z
  have hbound_sp : ∀ z ∈ Metric.sphere c |(3 : ℝ)|, ‖Q z‖ ≤ M := by
    intro z hz
    rw [mem_sphere_iff_norm, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at hz
    have hzim : |z.im| ≤ 4 := by
      have him_diff : |z.im - 1| ≤ 3 := by
        simpa [c] using (Complex.abs_im_le_norm (z - c)).trans_eq hz
      rw [abs_le] at him_diff ⊢
      constructor <;> linarith
    exact (hC z hzim).trans (le_max_left _ _)
  have hjensen := AnalyticOnNhd.sum_divisor_le (c := c) (r := 2) (R := 3) (M := M)
    (by norm_num) (by norm_num) hM1 han hc_ne hbound_sp
  have hlog_le : Real.log (M / ‖Q c‖) / Real.log (3 / 2) ≤ B := by
    refine div_le_div_of_nonneg_right ?_ hlog_pos.le
    refine Real.log_le_log (div_pos hM_pos (norm_pos_iff.mpr hc_ne)) ?_
    exact div_le_div_of_nonneg_left hM_pos.le hm_pos hc_ge_m
  have hfin_supp :
      (MeromorphicOn.divisor (Q : ℂ → ℂ) (Metric.closedBall c |(2 : ℝ)|)).support.Finite :=
    (MeromorphicOn.divisor (Q : ℂ → ℂ) (Metric.closedBall c |(2 : ℝ)|)).finiteSupport
      (isCompact_closedBall _ _)
  have hmap_int :
      ((∑ᶠ u, MeromorphicOn.divisor (Q : ℂ → ℂ) (Metric.closedBall c |(2 : ℝ)|) u : ℤ) : ℝ) =
        ∑ᶠ u, (MeromorphicOn.divisor (Q : ℂ → ℂ) (Metric.closedBall c |(2 : ℝ)|) u : ℝ) :=
    map_finsum (Int.castRingHom ℝ) hfin_supp
  have hdiv_le_B :
      ((∑ᶠ u, MeromorphicOn.divisor (Q : ℂ → ℂ) (Metric.closedBall c |(2 : ℝ)|) u : ℤ) : ℝ) ≤ B :=
    hmap_int ▸ hjensen.trans hlog_le
  have han_cb : AnalyticOnNhd ℂ (Q : ℂ → ℂ) (Metric.closedBall c |(2 : ℝ)|) :=
    fun z _ ↦ Q.differentiable.analyticAt z
  let emb : Set.Icc x (x + 1) ↪ ℂ :=
    ⟨fun t ↦ (t.1 : ℂ), fun _ _ h ↦ Subtype.ext (Complex.ofReal_injective h)⟩
  have hmem_cb : ∀ t : Set.Icc x (x + 1), (t.1 : ℂ) ∈ Metric.closedBall c |(2 : ℝ)| := by
    intro t
    rw [Metric.mem_closedBall, dist_eq_norm, abs_of_pos zero_lt_two]
    have hdiff : ((t.1 : ℂ) - c) = (((t.1 - x : ℝ) : ℂ) - Complex.I) := by
      dsimp only [c]
      push_cast
      ring
    rw [hdiff]
    have hre : (((t.1 - x : ℝ) : ℂ) - Complex.I).re = t.1 - x := by simp
    have him : (((t.1 - x : ℝ) : ℂ) - Complex.I).im = -1 := by simp
    have htx : 0 ≤ t.1 - x ∧ t.1 - x ≤ 1 := ⟨sub_nonneg.mpr t.2.1, sub_le_iff_le_add'.mpr t.2.2⟩
    have hnormSq : Complex.normSq (((t.1 - x : ℝ) : ℂ) - Complex.I) ≤ 4 := by
      rw [Complex.normSq_apply, hre, him]
      nlinarith
    rw [Complex.norm_def]
    calc
      Real.sqrt (Complex.normSq (((t.1 - x : ℝ) : ℂ) - Complex.I))
          ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hnormSq
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hcast_sum :
      ((∑' t : Set.Icc x (x + 1), analyticOrderNatAt (Q : ℂ → ℂ) (t : ℂ) : ℕ) : ℤ) ≤
        ∑ᶠ u, MeromorphicOn.divisor (Q : ℂ → ℂ) (Metric.closedBall c |(2 : ℝ)|) u := by
    have hterm_eq : ∀ t : Set.Icc x (x + 1),
        (analyticOrderNatAt (Q : ℂ → ℂ) (t : ℂ) : ℤ) =
          MeromorphicOn.divisor (Q : ℂ → ℂ) (Metric.closedBall c |(2 : ℝ)|) (emb t) := by
      intro t
      have ht_cb := hmem_cb t
      rw [MeromorphicOn.divisor_def, ite_eq_left ⟨han_cb.meromorphicOn, ht_cb⟩,
        (Q.differentiable.analyticAt (emb t)).meromorphicOrderAt_eq]
      obtain ⟨n, hn⟩ :=
        WithTop.ne_top_iff_exists.mp (Q.analyticOrderAt_ne_top_of_hasOnlyRealZeros hreal (t : ℂ))
      change (analyticOrderNatAt (Q : ℂ → ℂ) (t : ℂ) : ℤ) =
        ((analyticOrderAt (Q : ℂ → ℂ) (t : ℂ)).map (Nat.cast : ℕ → ℤ)).untop₀
      rw [analyticOrderNatAt, ← hn]
      rfl
    have hsupp_sub := Q.finite_support_analyticOrderNatAt_Icc hreal x
    rw [tsum_eq_sum (s := hsupp_sub.toFinset) (fun t ht ↦ by
      simp only [Finite.mem_toFinset, Function.mem_support, ne_eq, not_not] at ht
      exact ht), Nat.cast_sum]
    simp_rw [hterm_eq]
    rw [finsum_eq_sum _ hfin_supp]
    have hmap_sub : hsupp_sub.toFinset.map emb ⊆ hfin_supp.toFinset := by
      intro u hu
      rcases Finset.mem_map.mp hu with ⟨t, ht, rfl⟩
      simp only [Finite.mem_toFinset, Function.mem_support, ne_eq] at ht ⊢
      rw [← hterm_eq t]
      exact Int.natCast_ne_zero.mpr ht
    rw [← Finset.sum_map _ emb]
    refine Finset.sum_le_sum_of_subset_of_nonneg hmap_sub fun u _ _ ↦ ?_
    rw [MeromorphicOn.divisor_def]
    split_ifs with hu
    · obtain ⟨n, hn⟩ :=
        WithTop.ne_top_iff_exists.mp (Q.analyticOrderAt_ne_top_of_hasOnlyRealZeros hreal u)
      rw [(Q.differentiable.analyticAt u).meromorphicOrderAt_eq, ← hn]
      exact Int.natCast_nonneg n
    · exact le_rfl
  have hnat_le :
      (∑' t : Set.Icc x (x + 1), analyticOrderNatAt (Q : ℂ → ℂ) (t : ℂ)) ≤ Nat.ceil B := by
    have hreal_le :
        ((∑' t : Set.Icc x (x + 1), analyticOrderNatAt (Q : ℂ → ℂ) (t : ℂ) : ℕ) : ℝ) ≤ B := by
      simpa using (Int.cast_le (R := ℝ).mpr hcast_sum).trans hdiv_le_B
    exact Nat.cast_le.mp (hreal_le.trans (Nat.le_ceil B))
  exact hnat_le.trans (le_max_right _ _)

private lemma exists_midpoint_far_from_zeros
    {Q : DirichletSeries} (hreal : HasOnlyRealZeros (Q : ℂ → ℂ))
    {K : ℕ}
    (hK : ∀ x : ℝ, (∑' t : Set.Icc x (x + 1), analyticOrderNatAt (Q : ℂ → ℂ) (t : ℂ)) ≤ K)
    (x : ℝ) :
    ∃ x₀ ∈ Set.Ioo x (x + 1), ∀ (y : ℝ) (w : ℂ),
      Q w = 0 → 1 / (2 * ((K : ℝ) + 1)) ≤ dist ((x₀ : ℂ) + (y : ℂ) * Complex.I) w := by
  let N : ℕ := K + 1
  have hN_pos : (0 : ℝ) < N := by positivity
  let subI : Fin N → Set ℝ := fun j ↦
    Set.Ioo (x + (j : ℝ) / N) (x + ((j : ℝ) + 1) / N)
  have hsub_icc : ∀ j : Fin N, subI j ⊆ Set.Icc x (x + 1) := by
    intro j t ht
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hjN : ((j : ℝ) + 1) / N ≤ 1 := by
      rw [div_le_one hN_pos]
      have : (j : ℕ) + 1 ≤ N := Nat.succ_le_of_lt j.2
      exact_mod_cast this
    exact ⟨by linarith [ht.1, show (0 : ℝ) ≤ (j : ℝ) / N by positivity],
      by linarith [ht.2]⟩
  have hdisj : Pairwise fun j₁ j₂ ↦ Disjoint (subI j₁) (subI j₂) := by
    intro j₁ j₂ hne
    rw [Set.disjoint_left]
    intro t ht1 ht2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : ((j₁ : ℝ) + 1) / N ≤ (j₂ : ℝ) / N := by
        gcongr
        have : (j₁ : ℕ) + 1 ≤ j₂ := Nat.succ_le_of_lt hlt
        exact_mod_cast this
      linarith [ht1.2, ht2.1]
    · have hle : ((j₂ : ℝ) + 1) / N ≤ (j₁ : ℝ) / N := by
        gcongr
        have : (j₂ : ℕ) + 1 ≤ j₁ := Nat.succ_le_of_lt hgt
        exact_mod_cast this
      linarith [ht2.2, ht1.1]
  have hex_clean : ∃ j : Fin N, ∀ t ∈ subI j, Q (t : ℂ) ≠ 0 := by
    by_contra hall
    push Not at hall
    let tOf : Fin N → Set.Icc x (x + 1) := fun j ↦
      ⟨Classical.choose (hall j), hsub_icc j (Classical.choose_spec (hall j)).1⟩
    have htOf_zero : ∀ j : Fin N, Q ((tOf j).1 : ℂ) = 0 := fun j ↦
      (Classical.choose_spec (hall j)).2
    have htOf_inj : Function.Injective tOf := by
      intro j₁ j₂ heq
      by_contra hne
      have hmem1 : (tOf j₁).1 ∈ subI j₁ := (Classical.choose_spec (hall j₁)).1
      have hmem2 : (tOf j₂).1 ∈ subI j₂ := (Classical.choose_spec (hall j₂)).1
      rw [congrArg Subtype.val heq] at hmem1
      exact Set.disjoint_left.mp (hdisj hne) hmem1 hmem2
    have hord_ge1 : ∀ j : Fin N, 1 ≤ analyticOrderNatAt (Q : ℂ → ℂ) ((tOf j).1 : ℂ) := by
      intro j
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp
        (Q.analyticOrderAt_ne_top_of_hasOnlyRealZeros hreal ((tOf j).1 : ℂ))
      have hord_ne : analyticOrderAt (Q : ℂ → ℂ) ((tOf j).1 : ℂ) ≠ 0 :=
        (Q.differentiable.analyticAt _).analyticOrderAt_ne_zero.mpr (htOf_zero j)
      rw [← hm] at hord_ne
      have hm_ne : m ≠ 0 := fun h0 ↦ hord_ne (by rw [h0]; rfl)
      have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm_ne
      rw [analyticOrderNatAt, ← hm]
      exact hm1
    have hsum_fin : Summable fun t : Set.Icc x (x + 1) ↦
        analyticOrderNatAt (Q : ℂ → ℂ) (t : ℂ) :=
      summable_of_ne_finset_zero (s := (Q.finite_support_analyticOrderNatAt_Icc hreal x).toFinset)
        fun t ht ↦ by
          simp only [Set.Finite.mem_toFinset, Function.mem_support, ne_eq, not_not] at ht
          exact ht
    have hsum_ge : N ≤ ∑' t : Set.Icc x (x + 1), analyticOrderNatAt (Q : ℂ → ℂ) (t : ℂ) := by
      calc
        N = ∑ _j : Fin N, 1 := by simp [N]
        _ ≤ ∑ j : Fin N, analyticOrderNatAt (Q : ℂ → ℂ) ((tOf j).1 : ℂ) :=
              Finset.sum_le_sum fun j _ ↦ hord_ge1 j
        _ = ∑ t ∈ Finset.univ.map ⟨tOf, htOf_inj⟩,
              analyticOrderNatAt (Q : ℂ → ℂ) (t.1 : ℂ) := by
              rw [Finset.sum_map]
              rfl
        _ ≤ ∑' t : Set.Icc x (x + 1), analyticOrderNatAt (Q : ℂ → ℂ) (t : ℂ) :=
              hsum_fin.sum_le_tsum _ (fun _ _ ↦ Nat.zero_le _)
    have hleK := hK x
    dsimp only [N] at hsum_ge
    omega
  obtain ⟨j, hj⟩ := hex_clean
  let x₀ : ℝ := x + (2 * (j : ℝ) + 1) / (2 * (N : ℝ))
  have hx₀_mem : x₀ ∈ Set.Ioo x (x + 1) := by
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hj1 : (j : ℝ) + 1 ≤ N := by
      have : (j : ℕ) + 1 ≤ N := Nat.succ_le_of_lt j.2
      exact_mod_cast this
    constructor
    · dsimp only [x₀]
      linarith [show (0 : ℝ) < (2 * (j : ℝ) + 1) / (2 * (N : ℝ)) by positivity]
    · dsimp only [x₀]
      have hlt1 : (2 * (j : ℝ) + 1) / (2 * (N : ℝ)) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith
      linarith
  refine ⟨x₀, hx₀_mem, fun y w hw ↦ ?_⟩
  have hw_im : w.im = 0 := hreal w hw
  have hw_real : w = (w.re : ℂ) := by
    have := (Complex.re_add_im w).symm
    simpa [hw_im] using this
  have hQ_re : Q (w.re : ℂ) = 0 := hw_real ▸ hw
  have hnot_sub : w.re ∉ subI j := fun hmem ↦ hj w.re hmem hQ_re
  simp only [subI, Set.mem_Ioo, not_and_or, not_lt] at hnot_sub
  have habs_ge : 1 / (2 * ((K : ℝ) + 1)) ≤ |x₀ - w.re| := by
    have hN_cast : ((K : ℝ) + 1) = (N : ℝ) := by simp [N]
    rw [hN_cast]
    rcases hnot_sub with hle | hge
    · have hsub : 1 / (2 * (N : ℝ)) ≤ x₀ - w.re := by
        dsimp only [x₀]
        have : (2 * (j : ℝ) + 1) / (2 * (N : ℝ)) - (j : ℝ) / (N : ℝ) = 1 / (2 * (N : ℝ)) := by
          field_simp [hN_pos.ne']
          ring
        linarith
      exact hsub.trans (le_abs_self _)
    · have hsub : 1 / (2 * (N : ℝ)) ≤ w.re - x₀ := by
        dsimp only [x₀]
        have : ((j : ℝ) + 1) / (N : ℝ) - (2 * (j : ℝ) + 1) / (2 * (N : ℝ)) =
            1 / (2 * (N : ℝ)) := by
          field_simp [hN_pos.ne']
          ring
        linarith
      exact hsub.trans (abs_sub_comm x₀ w.re ▸ le_abs_self (w.re - x₀))
  calc
    1 / (2 * ((K : ℝ) + 1)) ≤ |x₀ - w.re| := habs_ge
    _ = |(((x₀ : ℂ) + (y : ℂ) * Complex.I) - w).re| := by simp
    _ ≤ ‖((x₀ : ℂ) + (y : ℂ) * Complex.I) - w‖ := Complex.abs_re_le_norm _
    _ = dist ((x₀ : ℂ) + (y : ℂ) * Complex.I) w := (dist_eq_norm _ _).symm

/-- Existence of vertical line sequences `L_k → +∞` and `L'_k → -∞` on which `‖Q(x + iy)‖` is
uniformly bounded away from zero for `|y| ≤ η` (lines 205–210 of `main.tex`). -/
theorem DirichletSeries.exists_vertical_lines_lower_bound
    {Q : DirichletSeries} (hreal : HasOnlyRealZeros (Q : ℂ → ℂ))
    {η : ℝ} (hη : 0 < η) :
    ∃ (m : ℝ) (L L' : ℕ → ℝ),
      0 < m ∧ Tendsto L atTop atTop ∧ Tendsto L' atTop atBot ∧
      ∀ (k : ℕ) (y : ℝ), |y| ≤ η →
        m ≤ ‖Q ((L k : ℂ) + (y : ℂ) * Complex.I)‖ ∧
        m ≤ ‖Q ((L' k : ℂ) + (y : ℂ) * Complex.I)‖ := by
  obtain ⟨K, _, hK⟩ := Q.exists_uniform_zero_count_bound hreal
  let ε : ℝ := 1 / (2 * ((K : ℝ) + 1))
  have hε : 0 < ε := by positivity
  obtain ⟨m, hm, hbound⟩ :=
    Q.exists_lower_bound_of_dist_zeros ⟨Complex.I, hreal.apply_I_ne_zero⟩ hη.le hε
  let L : ℕ → ℝ := fun k ↦
    Classical.choose (exists_midpoint_far_from_zeros hreal hK (k : ℝ))
  have hL_spec : ∀ k : ℕ, L k ∈ Set.Ioo (k : ℝ) ((k : ℝ) + 1) ∧
      ∀ (y : ℝ) (w : ℂ), Q w = 0 → ε ≤ dist ((L k : ℂ) + (y : ℂ) * Complex.I) w := fun k ↦
    Classical.choose_spec (exists_midpoint_far_from_zeros hreal hK (k : ℝ))
  let L' : ℕ → ℝ := fun k ↦
    Classical.choose (exists_midpoint_far_from_zeros hreal hK (-((k : ℝ) + 1)))
  have hL'_spec : ∀ k : ℕ, L' k ∈ Set.Ioo (-((k : ℝ) + 1)) (-((k : ℝ) + 1) + 1) ∧
      ∀ (y : ℝ) (w : ℂ), Q w = 0 → ε ≤ dist ((L' k : ℂ) + (y : ℂ) * Complex.I) w := fun k ↦
    Classical.choose_spec (exists_midpoint_far_from_zeros hreal hK (-((k : ℝ) + 1)))
  have hL_top : Tendsto L atTop atTop :=
    tendsto_atTop_mono (fun k ↦ (hL_spec k).1.1.le) tendsto_natCast_atTop_atTop
  have hL'_bot : Tendsto L' atTop atBot := by
    refine tendsto_atBot_mono (fun k ↦ (hL'_spec k).1.2.le) ?_
    have hneg : Tendsto (fun k : ℕ ↦ -(k : ℝ)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
    refine hneg.congr fun k ↦ by ring
  refine ⟨m, L, L', hm, hL_top, hL'_bot, fun k y hy ↦ ⟨?_, ?_⟩⟩
  · exact hbound _ (by simp [hy]) ((hL_spec k).2 y)
  · exact hbound _ (by simp [hy]) ((hL'_spec k).2 y)

end Papers.arxiv_2411_07190
