module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaolei Cui, Yuebao Wang, "A Breiman's
   theorem for conditional dependent random vector and its applications to risk theory",
   arXiv:2404.17404, https://arxiv.org/abs/2404.17404. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17404.RiskModel

/-!
# Convolution-Product Tail Step for Backward Recursive Discounted Sums

This module provides the inductive tail asymptotic step `conv_prod_tail_step` for `(W + X) Y`
when `W` is independent of `(X, Y)` and `(X, Y)` is uniformly conditionally dependent, together
with the dyadic step-function approximation lemma `rpow_integral_approx_step` used in the lower
tail bound.

## Source correspondence

- `main.tex` (`arXiv:2404.17404`), lines 878–966 (proof of
  Theorem 3.1).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal Asymptotics Interval

namespace Papers.arxiv_2404_17404

/-! ### 1. Dyadic Step-Function Approximation for Moment Lower Bounds -/

section ConvolutionTailStep

lemma rpow_integral_approx_step {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W X Y : Ω → ℝ} {α η : ℝ} (hα : 0 ≤ α) (hη : 0 < η)
    (hY : Measurable Y) (hYpos : ∀ᵐ ω ∂P, 0 < Y ω)
    (hY_int : Integrable (fun ω ↦ (Y ω) ^ α) P) :
    ∃ (K : ℝ) (N : ℕ) (a b : ℕ → ℝ),
      0 < K ∧
      (∀ j < N, 0 < a j ∧ a j < b j) ∧
      Pairwise (fun i j ↦ Disjoint (Set.Ico (a i) (b i)) (Set.Ico (a j) (b j))) ∧
      1 - η < P.real {ω | -K < W ω} ∧
      (∫ ω, (Y ω) ^ α ∂P) - η <
        ∑ j ∈ Finset.range N, (a j) ^ α * P.real {ω | a j ≤ Y ω ∧ Y ω < b j ∧ -K < X ω} := by
  let a_fn : ℕ → ℕ → ℝ := fun k j ↦ ((j : ℝ) + 1) / (2 : ℝ) ^ k
  let b_fn : ℕ → ℕ → ℝ := fun k j ↦ ((j : ℝ) + 2) / (2 : ℝ) ^ k
  let g_fn : ℕ → ℝ → ℝ := fun k y ↦
    ∑ j ∈ Finset.range (4 ^ k), (a_fn k j) ^ α * (Set.Ico (a_fn k j) (b_fn k j)).indicator 1 y
  have hg_meas : ∀ k, Measurable (g_fn k) := fun k ↦
    Finset.measurable_sum _ fun j _ ↦
      (measurable_const.indicator measurableSet_Ico).const_mul _
  have hg_le : ∀ k y, 0 ≤ g_fn k y ∧ g_fn k y ≤ (max y 0) ^ α := by
    intro k y
    refine ⟨Finset.sum_nonneg fun j _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) α)
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y), ?_⟩
    by_cases hmem : ∃ j ∈ Finset.range (4 ^ k), y ∈ Set.Ico (a_fn k j) (b_fn k j)
    · obtain ⟨j₀, hj₀, hy₀⟩ := hmem
      have huniq : g_fn k y = (a_fn k j₀) ^ α := by
        dsimp only [g_fn]
        rw [Finset.sum_eq_single j₀]
        · simp [Set.indicator_of_mem hy₀]
        · intro j _ hne
          have hdisj : Disjoint (Set.Ico (a_fn k j) (b_fn k j))
              (Set.Ico (a_fn k j₀) (b_fn k j₀)) := by
            rw [Set.disjoint_left]
            intro u hu1 hu2
            rcases lt_trichotomy j j₀ with hlt | rfl | hgt
            · have hj1 : (j : ℝ) + 1 ≤ (j₀ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
              have hb_le : b_fn k j ≤ a_fn k j₀ :=
                div_le_div_of_nonneg_right (by linarith) (by positivity)
              linarith [hu1.2, hu2.1]
            · exact hne rfl
            · have hj1 : (j₀ : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
              have hb_le : b_fn k j₀ ≤ a_fn k j :=
                div_le_div_of_nonneg_right (by linarith) (by positivity)
              linarith [hu2.2, hu1.1]
          simp [Set.indicator_of_notMem (Set.disjoint_left.mp hdisj.symm hy₀)]
        · intro hnot; exact absurd hj₀ hnot
      rw [huniq]
      have ha_pos : 0 < a_fn k j₀ := by dsimp [a_fn]; positivity
      exact Real.rpow_le_rpow ha_pos.le (hy₀.1.trans (le_max_left y 0)) hα
    · push Not at hmem
      have hzero : g_fn k y = 0 := Finset.sum_eq_zero fun j hj ↦ by
        simp [Set.indicator_of_notMem (hmem j hj)]
      rw [hzero]
      exact Real.rpow_nonneg (le_max_right y 0) α
  have hg_tendsto : ∀ y > 0, Tendsto (fun k ↦ g_fn k y) atTop (𝓝 (y ^ α)) := by
    intro y hy0
    have hcont : ContinuousAt (fun t : ℝ ↦ t ^ α) y :=
      Real.continuousAt_rpow_const y α (Or.inl hy0.ne')
    let u_fn : ℕ → ℝ := fun k ↦ a_fn k (⌊y * (2 : ℝ) ^ k⌋₊ - 1)
    have h2k : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt one_lt_two
    have hev : ∀ᶠ k in atTop, g_fn k y = (u_fn k) ^ α ∧
        y - 1 / (2 : ℝ) ^ k ≤ u_fn k ∧ u_fn k ≤ y := by
      filter_upwards [h2k.eventually_gt_atTop (max (1 / y) y)] with k hk
      have hk_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have h1_lt : 1 < y * (2 : ℝ) ^ k := by
        rw [mul_comm]
        exact (div_lt_iff₀ hy0).mp ((le_max_left _ _).trans_lt hk)
      have hy_lt : y * (2 : ℝ) ^ k < (4 : ℝ) ^ k := by
        have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by
          rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
        rw [h4]
        exact mul_lt_mul_of_pos_right ((le_max_right _ _).trans_lt hk) hk_pos
      let j₀ : ℕ := ⌊y * (2 : ℝ) ^ k⌋₊ - 1
      have hj₀_lt : j₀ < 4 ^ k := by
        have hfl : ⌊y * (2 : ℝ) ^ k⌋₊ < 4 ^ k := by
          rw [Nat.floor_lt (by positivity)]; exact_mod_cast hy_lt
        omega
      have hj₀_mem : y ∈ Set.Ico (a_fn k j₀) (b_fn k j₀) := by
        have hfl_ge : 1 ≤ ⌊y * (2 : ℝ) ^ k⌋₊ :=
          Nat.le_floor (n := 1) (by exact_mod_cast h1_lt.le)
        have hj₀_eq : (j₀ : ℝ) + 1 = (⌊y * (2 : ℝ) ^ k⌋₊ : ℝ) := by
          dsimp [j₀]; rw [Nat.cast_sub hfl_ge, Nat.cast_one]; ring
        have hj₀_eq2 : (j₀ : ℝ) + 2 = (⌊y * (2 : ℝ) ^ k⌋₊ : ℝ) + 1 := by linarith
        dsimp [a_fn, b_fn]
        rw [hj₀_eq, hj₀_eq2, Set.mem_Ico, div_le_iff₀ hk_pos, lt_div_iff₀ hk_pos]
        exact ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
      have huniq : g_fn k y = (a_fn k j₀) ^ α := by
        dsimp only [g_fn]
        rw [Finset.sum_eq_single j₀]
        · simp [Set.indicator_of_mem hj₀_mem]
        · intro j _ hne
          have hdisj : Disjoint (Set.Ico (a_fn k j) (b_fn k j))
              (Set.Ico (a_fn k j₀) (b_fn k j₀)) := by
            rw [Set.disjoint_left]; intro z hz1 hz2
            rcases lt_trichotomy j j₀ with hlt | rfl | hgt
            · have hj1 : (j : ℝ) + 1 ≤ (j₀ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
              have : b_fn k j ≤ a_fn k j₀ := div_le_div_of_nonneg_right
                (by linarith) hk_pos.le
              linarith [hz1.2, hz2.1]
            · exact hne rfl
            · have hj1 : (j₀ : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
              have : b_fn k j₀ ≤ a_fn k j := div_le_div_of_nonneg_right
                (by linarith) hk_pos.le
              linarith [hz2.2, hz1.1]
          simp [Set.indicator_of_notMem (Set.disjoint_left.mp hdisj.symm hj₀_mem)]
        · intro hnot; exact absurd (Finset.mem_range.mpr hj₀_lt) hnot
      have hb_eq : a_fn k j₀ + 1 / (2 : ℝ) ^ k = b_fn k j₀ := by dsimp [a_fn, b_fn]; ring
      exact ⟨huniq, by linarith [hj₀_mem.2], hj₀_mem.1⟩
    have hu_lim : Tendsto u_fn atTop (𝓝 y) := by
      have hlim_sub : Tendsto (fun k : ℕ ↦ y - 1 / (2 : ℝ) ^ k) atTop (𝓝 y) := by
        have h1 : Tendsto (fun k : ℕ ↦ y - 1 / ((2 ^ k : ℕ) : ℝ)) atTop (𝓝 (y - 0)) :=
          tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat.comp
            (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))
        rw [sub_zero] at h1
        simpa [Nat.cast_pow] using h1
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_sub tendsto_const_nhds
        (hev.mono fun _ h ↦ h.2.1) (hev.mono fun _ h ↦ h.2.2)
    exact (hcont.tendsto.comp hu_lim).congr' (hev.mono fun _ h ↦ h.1.symm)
  have hdom_int : Integrable (fun ω ↦ (max (Y ω) 0) ^ α) P := by
    refine hY_int.congr ?_
    filter_upwards [hYpos] with ω hy0
    rw [max_eq_left hy0.le]
  have hint_lim : Tendsto (fun k ↦ ∫ ω, g_fn k (Y ω) ∂P) atTop (𝓝 (∫ ω, (Y ω) ^ α ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ (max (Y ω) 0) ^ α)
      (fun k ↦ ((hg_meas k).comp hY).aestronglyMeasurable) hdom_int
      (fun k ↦ Eventually.of_forall fun ω ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (hg_le k (Y ω)).1]
      exact (hg_le k (Y ω)).2
    · filter_upwards [hYpos] with ω hy0
      exact hg_tendsto (Y ω) hy0
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (hint_lim.eventually
    (Ioi_mem_nhds (by linarith : (∫ ω, (Y ω) ^ α ∂P) - η / 2 < ∫ ω, (Y ω) ^ α ∂P)))
  have hk₀_val : (∫ ω, (Y ω) ^ α ∂P) - η / 2 < ∫ ω, g_fn k₀ (Y ω) ∂P := hk₀ k₀ le_rfl
  have hg_int_eq : ∫ ω, g_fn k₀ (Y ω) ∂P =
      ∑ j ∈ Finset.range (4 ^ k₀), (a_fn k₀ j) ^ α *
        P.real {ω | a_fn k₀ j ≤ Y ω ∧ Y ω < b_fn k₀ j} := by
    have hterm_int : ∀ j : ℕ, Integrable (fun ω ↦
        (a_fn k₀ j) ^ α * (Set.Ico (a_fn k₀ j) (b_fn k₀ j)).indicator (fun _ ↦ (1 : ℝ)) (Y ω)) P :=
      fun j ↦ ((integrableOn_const (measure_ne_top P _)).integrable_indicator
        (hY measurableSet_Ico)).const_mul _
    have hsum_int : ∀ s : Finset ℕ, Integrable (fun ω ↦ ∑ j ∈ s,
        (a_fn k₀ j) ^ α *
          (Set.Ico (a_fn k₀ j) (b_fn k₀ j)).indicator (fun _ ↦ (1 : ℝ)) (Y ω)) P := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert j s hj ih =>
        simp_rw [Finset.sum_insert hj]
        exact (hterm_int j).add ih
    have hsum_eq : ∀ s : Finset ℕ,
        ∫ ω, (∑ j ∈ s, (a_fn k₀ j) ^ α *
          (Set.Ico (a_fn k₀ j) (b_fn k₀ j)).indicator (fun _ ↦ (1 : ℝ)) (Y ω)) ∂P =
        ∑ j ∈ s, (a_fn k₀ j) ^ α * P.real {ω | a_fn k₀ j ≤ Y ω ∧ Y ω < b_fn k₀ j} := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert j s hj ih =>
        simp_rw [Finset.sum_insert hj]
        rw [integral_add (hterm_int j) (hsum_int s), ih]
        congr 1
        simp_rw [← Set.indicator_comp_right]
        rw [integral_const_mul, integral_indicator (hY measurableSet_Ico)]
        simp_rw [Function.comp_apply]
        rw [setIntegral_const, smul_eq_mul, mul_one]
        rfl
    exact hsum_eq (Finset.range (4 ^ k₀))
  let coeff_sum : ℕ → ℝ := fun K ↦
    ∑ j ∈ Finset.range (4 ^ k₀), (a_fn k₀ j) ^ α *
      P.real {ω | a_fn k₀ j ≤ Y ω ∧ Y ω < b_fn k₀ j ∧ -((K : ℝ) + 1) < X ω}
  have hcoeff_lim : Tendsto coeff_sum atTop (𝓝 (∫ ω, g_fn k₀ (Y ω) ∂P)) := by
    rw [hg_int_eq]
    have hterm_lim : ∀ j : ℕ, Tendsto (fun K : ℕ ↦
        (a_fn k₀ j) ^ α *
          P.real {ω | a_fn k₀ j ≤ Y ω ∧ Y ω < b_fn k₀ j ∧ -((K : ℝ) + 1) < X ω})
        atTop (𝓝 ((a_fn k₀ j) ^ α * P.real {ω | a_fn k₀ j ≤ Y ω ∧ Y ω < b_fn k₀ j})) := by
      intro j
      refine Tendsto.const_mul _ ?_
      have hunion : (⋃ K : ℕ, {ω | a_fn k₀ j ≤ Y ω ∧ Y ω < b_fn k₀ j ∧ -((K : ℝ) + 1) < X ω}) =
          {ω | a_fn k₀ j ≤ Y ω ∧ Y ω < b_fn k₀ j} := by
        ext ω; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
        refine ⟨fun ⟨_, h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
        obtain ⟨K, hK⟩ := exists_nat_gt (-X ω)
        exact ⟨K, h1, h2, by linarith⟩
      have hmono : Monotone (fun K : ℕ ↦
          {ω | a_fn k₀ j ≤ Y ω ∧ Y ω < b_fn k₀ j ∧ -((K : ℝ) + 1) < X ω}) := by
        intro K₁ K₂ hle ω h
        dsimp only [Set.mem_ofPred_eq] at h ⊢
        have hK_le : (K₁ : ℝ) ≤ (K₂ : ℝ) := Nat.cast_le.mpr hle
        exact ⟨h.1, h.2.1, by linarith [h.2.2]⟩
      have hlim_enn := tendsto_measure_iUnion_atTop (μ := P) hmono
      rw [hunion] at hlim_enn
      exact (ENNReal.tendsto_toReal (measure_ne_top P _)).comp hlim_enn
    have hsum_tendsto : ∀ s : Finset ℕ, Tendsto (fun K : ℕ ↦
        ∑ j ∈ s, (a_fn k₀ j) ^ α *
          P.real {ω | a_fn k₀ j ≤ Y ω ∧ Y ω < b_fn k₀ j ∧ -((K : ℝ) + 1) < X ω})
        atTop (𝓝 (∑ j ∈ s, (a_fn k₀ j) ^ α *
          P.real {ω | a_fn k₀ j ≤ Y ω ∧ Y ω < b_fn k₀ j})) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert j s hj ih =>
        simp_rw [Finset.sum_insert hj]
        exact (hterm_lim j).add ih
    exact hsum_tendsto (Finset.range (4 ^ k₀))
  have hW_lim : Tendsto (fun K : ℕ ↦ P.real {ω | -((K : ℝ) + 1) < W ω}) atTop (𝓝 1) := by
    have hunion : (⋃ K : ℕ, {ω | -((K : ℝ) + 1) < W ω}) = Set.univ := by
      ext ω; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      obtain ⟨K, hK⟩ := exists_nat_gt (-W ω)
      exact ⟨K, by linarith⟩
    have hmono : Monotone (fun K : ℕ ↦ {ω | -((K : ℝ) + 1) < W ω}) := by
      intro K₁ K₂ hle ω h
      dsimp only [Set.mem_ofPred_eq] at h ⊢
      have hK_le : (K₁ : ℝ) ≤ (K₂ : ℝ) := Nat.cast_le.mpr hle
      linarith
    have hlim_enn := tendsto_measure_iUnion_atTop (μ := P) hmono
    rw [hunion, measure_univ (μ := P)] at hlim_enn
    simpa [measureReal_def, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hlim_enn
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp ((hW_lim.eventually
    (Ioi_mem_nhds (by linarith : 1 - η < 1))).and (hcoeff_lim.eventually
    (Ioi_mem_nhds (by linarith : (∫ ω, (Y ω) ^ α ∂P) - η < ∫ ω, g_fn k₀ (Y ω) ∂P))))
  refine ⟨(K₀ : ℝ) + 1, 4 ^ k₀, a_fn k₀, b_fn k₀, by positivity,
    fun j _ ↦ ⟨by dsimp [a_fn]; positivity,
      div_lt_div_of_pos_right (by linarith) (by positivity)⟩,
    fun i j hne ↦ ?_, (hK₀ K₀ le_rfl).1, (hK₀ K₀ le_rfl).2⟩
  dsimp only
  rw [Set.disjoint_left]; intro z hz1 hz2
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hi1 : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have : b_fn k₀ i ≤ a_fn k₀ j := div_le_div_of_nonneg_right
      (by linarith) (by positivity)
    linarith [hz1.2, hz2.1]
  · exact hne rfl
  · have hj1 : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    have : b_fn k₀ j ≤ a_fn k₀ i := div_le_div_of_nonneg_right
      (by linarith) (by positivity)
    linarith [hz2.2, hz1.1]

/-- Inductive convolution-product tail asymptotic for `(W + X) Y` when `W` is independent of
`(X, Y)` and the product `X Y` satisfies `P(X Y > x) ~ B (1 - F(x))` with `B > 0`. -/
theorem conv_prod_tail_step_of_prod_asymp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W X Y : Ω → ℝ} {α A B : ℝ}
    (hW : Measurable W) (hX : Measurable X) (hY : Measurable Y)
    (hind : IndepFun W (fun ω ↦ (X ω, Y ω)) P)
    (hYpos : ∀ᵐ ω ∂P, 0 < Y ω) (hα : 0 ≤ α) (hA : 0 < A) (hEs_pos : 0 < B)
    (hF : Asymptotics.IsRegularlyVarying (fun x ↦ 1 - cdf (P.map X) x) (-α))
    (hLighter : HasLighterTail (cdf (P.map Y)) (cdf (P.map X)))
    (hXY_asymp : (fun x ↦ 1 - cdf (P.map (fun ω ↦ X ω * Y ω)) x) ~[atTop]
      (fun x ↦ B * (1 - cdf (P.map X) x)))
    (hW_asymp : (fun x ↦ 1 - cdf (P.map W) x) ~[atTop]
      (fun x ↦ A * (1 - cdf (P.map X) x)))
    (hcond : (∃ ε > 0, Integrable (fun ω ↦ (Y ω) ^ (α + ε)) P) ∨
      (Integrable (fun ω ↦ (Y ω) ^ α) P ∧
        ∃ (g L : ℝ → ℝ), Asymptotics.IsSlowlyVarying L ∧ (∀ x > 0, 0 < L x) ∧
          ((fun x ↦ 1 - cdf (P.map X) x) ~[atTop] (fun x ↦ x ^ (-α) * L x)) ∧
          CutoffFor g (cdf (P.map Y)) (cdf (P.map X)) ∧
          ∃ C : ℝ, ∀ᶠ x in atTop, ∀ y ∈ Set.Icc 1 (x * g x), L (x / y) / L x ≤ C)) :
    (fun x ↦ 1 - cdf (P.map (fun ω ↦ (W ω + X ω) * Y ω)) x) ~[atTop]
      (fun x ↦ (B + A * ∫ ω, (Y ω) ^ α ∂P) *
        (1 - cdf (P.map X) x)) := by
  have _ : IsProbabilityMeasure (P.map W) :=
    (Measure.isProbabilityMeasure_map_iff hW.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (P.map (fun ω ↦ (W ω + X ω) * Y ω)) :=
    (Measure.isProbabilityMeasure_map_iff ((hW.add hX).mul hY).aemeasurable).mpr inferInstance
  have hinfF := hasInfiniteRightEndpoint_of_isRegularlyVarying_one_sub hF
  have hind_WY : IndepFun W Y P := hind.comp measurable_id measurable_snd
  have hY_alpha : Integrable (fun ω ↦ (Y ω) ^ α) P :=
    hcond.elim
      (fun ⟨ε, hε, hi⟩ ↦
        rpow_integrable_of_le_aemeasurable hY.aemeasurable hYpos hα (by linarith) hi)
      And.left
  have hW_rv : Asymptotics.IsRegularlyVarying (fun x ↦ 1 - cdf (P.map W) x) (-α) := by
    have hAF : Asymptotics.IsRegularlyVarying (fun x ↦ A * (1 - cdf (P.map X) x)) (-α) := by
      refine ⟨(eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦ mul_pos hA (hinfF.one_sub_pos x),
        fun c hc ↦ ?_⟩
      simpa only [mul_div_mul_left _ _ hA.ne'] using hF.tendsto_div hc
    exact hAF.of_isEquivalent hW_asymp
  have hinfW := hasInfiniteRightEndpoint_of_isRegularlyVarying_one_sub hW_rv
  have hLighter_W : HasLighterTail (cdf (P.map Y)) (cdf (P.map W)) := by
    refine hasLighterTail_iff.mpr
      ⟨(eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦ hinfW.one_sub_pos x, ?_⟩
    have hXW_lim : Tendsto (fun x ↦ (1 - cdf (P.map X) x) / (1 - cdf (P.map W) x))
        atTop (𝓝 A⁻¹) := by
      have hq := (Asymptotics.isEquivalent_iff_tendsto_one
        ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦
          (mul_pos hA (hinfF.one_sub_pos x)).ne')).mp hW_asymp
      have hinv := (hq.inv₀ one_ne_zero).div_const A
      rw [inv_one, one_div] at hinv
      refine hinv.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦ ?_)
      dsimp only [Pi.inv_apply, Pi.div_apply]
      field_simp [hA.ne', (hinfF.one_sub_pos x).ne', (hinfW.one_sub_pos x).ne']
    have hmul := (hasLighterTail_iff.mp hLighter).2.mul hXW_lim
    rw [zero_mul] at hmul
    refine hmul.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦ ?_)
    dsimp only [Pi.mul_apply]
    exact div_mul_div_cancel₀ (hinfF.one_sub_pos x).ne'
  have hCD_WY : IsCondDepWith P W Y (fun _ ↦ 1) := by
    refine (isCondDepWith_iff P W Y (fun _ ↦ 1)).mpr
      ⟨measurable_const, fun _ _ ↦ zero_lt_one, hinfW, fun x y hy ↦ ?_, fun ε hε ↦ ?_⟩
    · refine (hasCondTailLim_iff P W Y x y).mpr ⟨1 - cdf (P.map W) x, ?_⟩
      have hden : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < P.real {ω | Y ω ∈ Set.Ico y (y + t)} := by
        refine eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_
        have heq : P.real {ω | Y ω ∈ Set.Ico y (y + t)} = (P.map Y).real (Set.Ico y (y + t)) := by
          rw [map_measureReal_apply hY measurableSet_Ico]; rfl
        rw [heq]; exact measureReal_Ico_pos_of_mem_rightPosSupport (P.map Y) hy ht
      refine tendsto_const_nhds.congr' (hden.mono fun t ht ↦ ?_)
      have hmul := hind_WY.measure_inter_preimage_eq_mul (Set.Ioi x) (Set.Ico y (y + t))
        measurableSet_Ioi measurableSet_Ico
      rw [condTailRatio_def]
      have hset : {ω | x < W ω ∧ Y ω ∈ Set.Ico y (y + t)} =
          W ⁻¹' Set.Ioi x ∩ Y ⁻¹' Set.Ico y (y + t) := rfl
      have hW_tail : 1 - cdf (P.map W) x = P.real (W ⁻¹' Set.Ioi x) := by
        rw [← Measure.measureReal_Ioi_eq_one_sub_cdf]
        exact map_measureReal_apply hW measurableSet_Ioi
      rw [hset, measureReal_def, hmul, ENNReal.toReal_mul, ← measureReal_def,
        ← measureReal_def, hW_tail]
      exact (mul_div_cancel_right₀ (P.real (W ⁻¹' Set.Ioi x)) ht.ne').symm
    · refine Eventually.of_forall fun x y hy ↦ ?_
      have hlim : condTailLim P W Y x y = 1 - cdf (P.map W) x := by
        rw [condTailLim_def]
        have hden : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < P.real {ω | Y ω ∈ Set.Ico y (y + t)} := by
          refine eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_
          have heq : P.real {ω | Y ω ∈ Set.Ico y (y + t)} = (P.map Y).real (Set.Ico y (y + t)) := by
            rw [map_measureReal_apply hY measurableSet_Ico]; rfl
          rw [heq]; exact measureReal_Ico_pos_of_mem_rightPosSupport (P.map Y) hy ht
        refine tendsto_nhds_unique (tendsto_nhds_limUnder ⟨1 - cdf (P.map W) x, ?_⟩) ?_
        all_goals
          refine tendsto_const_nhds.congr' (hden.mono fun t ht ↦ ?_)
          have hmul := hind_WY.measure_inter_preimage_eq_mul (Set.Ioi x) (Set.Ico y (y + t))
            measurableSet_Ioi measurableSet_Ico
          rw [condTailRatio_def]
          have hset : {ω | x < W ω ∧ Y ω ∈ Set.Ico y (y + t)} =
              W ⁻¹' Set.Ioi x ∩ Y ⁻¹' Set.Ico y (y + t) := rfl
          have hW_tail : 1 - cdf (P.map W) x = P.real (W ⁻¹' Set.Ioi x) := by
            rw [← Measure.measureReal_Ioi_eq_one_sub_cdf]
            exact map_measureReal_apply hW measurableSet_Ioi
          rw [hset, measureReal_def, hmul, ENNReal.toReal_mul, ← measureReal_def,
            ← measureReal_def, hW_tail]
          exact (mul_div_cancel_right₀ (P.real (W ⁻¹' Set.Ioi x)) ht.ne').symm
      rw [hlim, mul_one, div_self (hinfW.one_sub_pos x).ne', sub_self, abs_zero]
      exact hε.le
  have hcond_WY : (∃ ε > 0, Integrable (fun ω ↦ (Y ω) ^ (α + ε) * (1 : ℝ)) P) ∨
      (Integrable (fun ω ↦ (Y ω) ^ α * (1 : ℝ)) P ∧
        ∃ (g L : ℝ → ℝ), Asymptotics.IsSlowlyVarying L ∧ (∀ x > 0, 0 < L x) ∧
          ((fun x ↦ 1 - cdf (P.map W) x) ~[atTop] (fun x ↦ x ^ (-α) * L x)) ∧
          CutoffFor g (cdf (P.map Y)) (cdf (P.map W)) ∧
          ∃ C : ℝ, ∀ᶠ x in atTop, ∀ y ∈ Set.Icc 1 (x * g x), L (x / y) / L x ≤ C) :=
    hcond.elim
      (fun ⟨ε, hε, hi⟩ ↦ Or.inl ⟨ε, hε, hi.congr (Eventually.of_forall fun _ ↦ (mul_one _).symm)⟩)
      (fun ⟨_, g, L, hL_sv, hL_pos, hFL, hcut, C, h107⟩ ↦ by
        refine Or.inr ⟨hY_alpha.congr (Eventually.of_forall fun _ ↦ (mul_one _).symm),
          g, fun x ↦ A * L x, ?_, fun x hx ↦ mul_pos hA (hL_pos x hx), ?_, ?_, C, ?_⟩
        · refine Asymptotics.isSlowlyVarying_iff.mpr
            ⟨(eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ mul_pos hA (hL_pos x hx),
              fun c hc ↦ ?_⟩
          simpa only [mul_div_mul_left _ _ hA.ne'] using hL_sv.tendsto_div hc
        · have hAFL : (fun x ↦ A * (1 - cdf (P.map X) x)) ~[atTop]
              (fun x ↦ x ^ (-α) * (A * L x)) :=
            ((Asymptotics.IsEquivalent.refl :
                (fun _ : ℝ ↦ A) ~[atTop] (fun _ : ℝ ↦ A)).mul hFL).trans
              (EventuallyEq.isEquivalent (Eventually.of_forall fun x ↦ by
                dsimp only [Pi.mul_apply]; ring))
          exact hW_asymp.trans hAFL
        · refine ⟨hcut.1, hcut.2.1, hcut.2.2.1, hcut.2.2.2.1, hcut.2.2.2.2.1, ?_⟩
          have hXW_lim : Tendsto (fun x ↦ (1 - cdf (P.map X) x) / (1 - cdf (P.map W) x))
              atTop (𝓝 A⁻¹) := by
            have hq := (Asymptotics.isEquivalent_iff_tendsto_one
              ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦
                (mul_pos hA (hinfF.one_sub_pos x)).ne')).mp hW_asymp
            have hinv := (hq.inv₀ one_ne_zero).div_const A
            rw [inv_one, one_div] at hinv
            refine hinv.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦ ?_)
            dsimp only [Pi.inv_apply, Pi.div_apply]
            field_simp [hA.ne', (hinfF.one_sub_pos x).ne', (hinfW.one_sub_pos x).ne']
          have hmul := hcut.2.2.2.2.2.mul hXW_lim
          rw [zero_mul] at hmul
          refine hmul.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦ ?_)
          dsimp only [Pi.mul_apply]
          exact div_mul_div_cancel₀ (hinfF.one_sub_pos x).ne'
        · filter_upwards [eventually_gt_atTop (0 : ℝ), h107] with x hx0 hx107 y hy
          calc A * L (x / y) / (A * L x) = L (x / y) / L x :=
                mul_div_mul_left _ _ hA.ne'
            _ ≤ C := hx107 y hy)
  obtain ⟨hEY_pos, _, hWY_asymp⟩ :=
    thm2_1_breiman_cd hW hY hYpos hα hCD_WY hW_rv hLighter_W hcond_WY
  simp only [mul_one] at hWY_asymp hEY_pos
  have hWY_asymp_X : (fun x ↦ 1 - cdf (P.map (fun ω ↦ W ω * Y ω)) x) ~[atTop]
      (fun x ↦ (A * ∫ ω, (Y ω) ^ α ∂P) * (1 - cdf (P.map X) x)) := by
    have hmul := (Asymptotics.IsEquivalent.refl :
        (fun _ : ℝ ↦ ∫ ω, (Y ω) ^ α ∂P) ~[atTop] (fun _ : ℝ ↦ ∫ ω, (Y ω) ^ α ∂P)).mul hW_asymp
    exact (hWY_asymp.trans hmul).trans
      (EventuallyEq.isEquivalent (Eventually.of_forall fun x ↦ by dsimp only [Pi.mul_apply]; ring))
  let M : ℝ := B + A * ∫ ω, (Y ω) ^ α ∂P
  have hM_pos : 0 < M := add_pos hEs_pos (mul_pos hA hEY_pos)
  refine (Asymptotics.isEquivalent_iff_tendsto_one
    ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦
      (mul_pos hM_pos (hinfF.one_sub_pos x)).ne')).mpr ?_
  have htail_conv : ∀ z : ℝ, 1 - cdf (P.map (fun ω ↦ (W ω + X ω) * Y ω)) z =
      P.real {ω | z < (W ω + X ω) * Y ω} := fun z ↦ by
    rw [← Measure.measureReal_Ioi_eq_one_sub_cdf]
    exact map_measureReal_apply ((hW.add hX).mul hY) measurableSet_Ioi
  have htail_XY : ∀ z : ℝ, 1 - cdf (P.map (fun ω ↦ X ω * Y ω)) z =
      P.real {ω | z < X ω * Y ω} := fun z ↦ by
    rw [← Measure.measureReal_Ioi_eq_one_sub_cdf]
    exact map_measureReal_apply (hX.mul hY) measurableSet_Ioi
  have htail_WY : ∀ z : ℝ, 1 - cdf (P.map (fun ω ↦ W ω * Y ω)) z =
      P.real {ω | z < W ω * Y ω} := fun z ↦ by
    rw [← Measure.measureReal_Ioi_eq_one_sub_cdf]
    exact map_measureReal_apply (hW.mul hY) measurableSet_Ioi
  have htail_Y : ∀ z : ℝ, 1 - cdf (P.map Y) z = P.real {ω | z < Y ω} := fun z ↦ by
    rw [← Measure.measureReal_Ioi_eq_one_sub_cdf]
    exact map_measureReal_apply hY measurableSet_Ioi
  refine tendsto_order.mpr ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · -- Lower bound via disjoint `E₁(x)` and `E₂_j(x)`:
    obtain ⟨δ, hδ0, hδ_half, hδ_lt⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧
        u < (1 + δ) ^ (-α) := by
      have h1add : Tendsto (fun δ : ℝ ↦ 1 + δ) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        have h0 : ContinuousAt (fun δ : ℝ ↦ 1 + δ) 0 := continuousAt_const.add continuousAt_id
        simpa using tendsto_nhdsWithin_of_tendsto_nhds h0.tendsto
      have hlim1 : Tendsto (fun δ : ℝ ↦ (1 + δ) ^ (-α)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        have hc := (Real.continuousAt_rpow_const 1 (-α) (Or.inl one_ne_zero)).tendsto.comp h1add
        simpa [Function.comp_def] using hc
      obtain ⟨δ, ⟨hδ_u, hδ_0, hδ_half⟩⟩ := ((hlim1.eventually (Ioi_mem_nhds hu)).and
        (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))).exists
      exact ⟨δ, hδ_0, hδ_half, hδ_u⟩
    let η : ℝ := min ((∫ ω, (Y ω) ^ α ∂P) / 2)
      ((M * (1 - u / (1 + δ) ^ (-α))) / (2 * max B A))
    have hη_pos : 0 < η := by
      refine lt_min (half_pos hEY_pos) (div_pos (mul_pos hM_pos (sub_pos.mpr ?_))
        (mul_pos two_pos (lt_max_of_lt_left hEs_pos)))
      exact (div_lt_one (Real.rpow_pos_of_pos (by linarith) _)).mpr hδ_lt
    obtain ⟨K, N, a, b, hK_pos, hab, hdisj_Ico, hW_lb, hY_lb⟩ :=
      rpow_integral_approx_step (W := W) (X := X) hα hη_pos hY hYpos hY_alpha
    let B_max : ℝ := if hN : (Finset.range N).Nonempty then (Finset.range N).sup' hN b else 0
    have hE1_lim : Tendsto (fun x ↦ P.real ({ω | (1 + δ) * x < X ω * Y ω} ∩
        {ω | Y ω ≤ (δ / K) * x} ∩ {ω | -K < W ω}) / (1 - cdf (P.map X) x)) atTop
        (𝓝 (B * (1 + δ) ^ (-α) * P.real {ω | -K < W ω})) := by
      have hsub_lim : Tendsto (fun x ↦ P.real ({ω | (1 + δ) * x < X ω * Y ω} ∩
          {ω | Y ω ≤ (δ / K) * x}) / (1 - cdf (P.map X) x)) atTop
          (𝓝 (B * (1 + δ) ^ (-α))) := by
        have h1 : Tendsto (fun x ↦ P.real {ω | (1 + δ) * x < X ω * Y ω} / (1 - cdf (P.map X) x))
            atTop (𝓝 (B * (1 + δ) ^ (-α))) := by
          have hq := (Asymptotics.isEquivalent_iff_tendsto_one
            ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦
              (mul_pos hEs_pos (hinfF.one_sub_pos x)).ne')).mp hXY_asymp
          have hq' := (hq.comp (tendsto_id.const_mul_atTop (by linarith : 0 < 1 + δ))).mul
            (hF.tendsto_div (by linarith : 0 < 1 + δ))
          have hmul_lim := hq'.const_mul B
          simp only [one_mul] at hmul_lim
          refine hmul_lim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦ ?_)
          dsimp only [Function.comp_apply, Pi.mul_apply, Pi.div_apply, id_eq]
          rw [htail_XY]
          field_simp [hEs_pos.ne', (hinfF.one_sub_pos ((1 + δ) * x)).ne',
            (hinfF.one_sub_pos x).ne']
        have h2 : Tendsto (fun x ↦ P.real {ω | (δ / K) * x < Y ω} / (1 - cdf (P.map X) x))
            atTop (𝓝 0) := by
          have hq := ((hasLighterTail_iff.mp hLighter).2.comp
            (tendsto_id.const_mul_atTop (div_pos hδ0 hK_pos))).mul
            (hF.tendsto_div (div_pos hδ0 hK_pos))
          rw [zero_mul] at hq
          refine hq.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦ ?_)
          dsimp only [Function.comp_apply, Pi.mul_apply, Pi.div_apply, id_eq]
          rw [htail_Y, div_mul_eq_mul_div]
          field_simp [(hinfF.one_sub_pos (δ * x / K)).ne', (hinfF.one_sub_pos x).ne']
        have h12 : Tendsto (fun x ↦ P.real {ω | (1 + δ) * x < X ω * Y ω} / (1 - cdf (P.map X) x) -
            P.real {ω | (δ / K) * x < Y ω} / (1 - cdf (P.map X) x)) atTop
            (𝓝 (B * (1 + δ) ^ (-α))) := by
          simpa using h1.sub h2
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h12 h1
          (Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
        · rw [← sub_div]
          refine div_le_div_of_nonneg_right ?_ (hinfF.one_sub_pos x).le
          have hmeas2 : MeasurableSet {ω | Y ω ≤ (δ / K) * x} :=
            measurableSet_le hY measurable_const
          have hdiff := measureReal_inter_add_sdiff (μ := P)
            (s := {ω | (1 + δ) * x < X ω * Y ω}) hmeas2 (measure_ne_top P _)
          have hsub_diff : P.real ({ω | (1 + δ) * x < X ω * Y ω} \ {ω | Y ω ≤ (δ / K) * x}) ≤
              P.real {ω | (δ / K) * x < Y ω} :=
            measureReal_mono
              (fun ω (h : ω ∈ {ω | (1 + δ) * x < X ω * Y ω} \ {ω | Y ω ≤ (δ / K) * x}) ↦
                (not_le.mp h.2 : (δ / K) * x < Y ω))
              (measure_ne_top P _)
          linarith
        · exact div_le_div_of_nonneg_right
            (measureReal_mono Set.inter_subset_left (measure_ne_top P _))
            (hinfF.one_sub_pos x).le
      refine (hsub_lim.mul_const (P.real {ω | -K < W ω})).congr'
        (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      have hind_set : IndepSet ({ω | (1 + δ) * x < X ω * Y ω} ∩ {ω | Y ω ≤ (δ / K) * x})
          {ω | -K < W ω} P := by
        have hs1 : {ω | (1 + δ) * x < X ω * Y ω} ∩ {ω | Y ω ≤ (δ / K) * x} =
            (fun ω ↦ (X ω, Y ω)) ⁻¹'
              ({p : ℝ × ℝ | (1 + δ) * x < p.1 * p.2} ∩ {p : ℝ × ℝ | p.2 ≤ (δ / K) * x}) := rfl
        have hs2 : {ω | -K < W ω} = W ⁻¹' Set.Ioi (-K) := rfl
        rw [hs1, hs2]
        exact hind.symm.indepSet_of_measurableSet
          ⟨_, (measurableSet_lt measurable_const
            (measurable_fst.mul measurable_snd : Measurable fun p : ℝ × ℝ ↦ p.1 * p.2)).inter
            (measurableSet_le measurable_snd measurable_const), rfl⟩
          ⟨_, measurableSet_Ioi, rfl⟩
      rw [measureReal_def (μ := P)
          ({ω | (1 + δ) * x < X ω * Y ω} ∩ {ω | Y ω ≤ (δ / K) * x} ∩ {ω | -K < W ω}),
        hind_set.measure_inter_eq_mul, ENNReal.toReal_mul,
        ← measureReal_def, ← measureReal_def, mul_div_right_comm]
    have hE2_lim : Tendsto (fun x ↦
        (∑ j ∈ Finset.range N, P.real ({ω | (1 + δ) * x / a j < W ω} ∩
          {ω | a j ≤ Y ω ∧ Y ω < b j ∧ -K < X ω ∧ X ω ≤ (1 + δ) * x / b j})) /
          (1 - cdf (P.map X) x)) atTop
        (𝓝 (A * (1 + δ) ^ (-α) * ∑ j ∈ Finset.range N,
          (a j) ^ α * P.real {ω | a j ≤ Y ω ∧ Y ω < b j ∧ -K < X ω})) := by
      rw [Finset.mul_sum]
      simp_rw [Finset.sum_div]
      have hterm_j : ∀ j ∈ Finset.range N, Tendsto (fun x ↦
          P.real ({ω | (1 + δ) * x / a j < W ω} ∩
            {ω | a j ≤ Y ω ∧ Y ω < b j ∧ -K < X ω ∧ X ω ≤ (1 + δ) * x / b j}) /
            (1 - cdf (P.map X) x)) atTop
          (𝓝 (A * (1 + δ) ^ (-α) *
            ((a j) ^ α * P.real {ω | a j ≤ Y ω ∧ Y ω < b j ∧ -K < X ω}))) := by
        intro j hj
        have hjN : j < N := Finset.mem_range.mp hj
        have ha_pos : 0 < a j := (hab j hjN).1
        have hb_pos : 0 < b j := ha_pos.trans (hab j hjN).2
        have hW_slice : Tendsto (fun x ↦ P.real {ω | (1 + δ) * x / a j < W ω} /
            (1 - cdf (P.map X) x)) atTop (𝓝 (A * (1 + δ) ^ (-α) * (a j) ^ α)) := by
          have hc_pos : 0 < (1 + δ) / a j := div_pos (by linarith) ha_pos
          have hq := ((Asymptotics.isEquivalent_iff_tendsto_one
            ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦
              (mul_pos hA (hinfF.one_sub_pos x)).ne')).mp hW_asymp).comp
            (tendsto_id.const_mul_atTop hc_pos)
          have hq2 := (hq.mul (hF.tendsto_div hc_pos)).const_mul A
          simp only [one_mul] at hq2
          have hlim_eq : A * ((1 + δ) / a j) ^ (-α) = A * (1 + δ) ^ (-α) * (a j) ^ α := by
            rw [Real.div_rpow (by linarith) ha_pos.le, Real.rpow_neg (by linarith),
              Real.rpow_neg ha_pos.le, div_inv_eq_mul, mul_assoc]
          rw [hlim_eq] at hq2
          refine hq2.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦ ?_)
          dsimp only [Function.comp_apply, Pi.mul_apply, Pi.div_apply, id_eq]
          have htail_W : 1 - cdf (P.map W) (((1 + δ) / a j) * x) =
              P.real {ω | (1 + δ) * x / a j < W ω} := by
            rw [← Measure.measureReal_Ioi_eq_one_sub_cdf,
              map_measureReal_apply hW measurableSet_Ioi]
            congr 1; ext ω; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_ofPred_eq]
            ring_nf
          rw [htail_W]
          field_simp [hA.ne', (hinfF.one_sub_pos (((1 + δ) / a j) * x)).ne',
            (hinfF.one_sub_pos ((1 + δ) * x / a j)).ne', (hinfF.one_sub_pos x).ne']
        have hXY_slice : Tendsto (fun x ↦
            P.real {ω | a j ≤ Y ω ∧ Y ω < b j ∧ -K < X ω ∧ X ω ≤ (1 + δ) * x / b j}) atTop
            (𝓝 (P.real {ω | a j ≤ Y ω ∧ Y ω < b j ∧ -K < X ω})) := by
          have hdiff_lim : Tendsto (fun x ↦
              P.real {ω | a j ≤ Y ω ∧ Y ω < b j ∧ (1 + δ) * x / b j < X ω}) atTop (𝓝 0) := by
            have hX_tail0 : Tendsto (fun z : ℝ ↦ 1 - cdf (P.map X) z) atTop (𝓝 0) := by
              simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_cdf_atTop (P.map X))
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
              (hX_tail0.comp
                (tendsto_id.const_mul_atTop (div_pos (by linarith : 0 < 1 + δ) hb_pos)))
              (Eventually.of_forall fun _ ↦ measureReal_nonneg)
              (Eventually.of_forall fun x ↦ ?_)
            have htail_X : 1 - cdf (P.map X) (((1 + δ) / b j) * x) =
                P.real {ω | (1 + δ) * x / b j < X ω} := by
              rw [← Measure.measureReal_Ioi_eq_one_sub_cdf,
                map_measureReal_apply hX measurableSet_Ioi]
              congr 1; ext ω
              simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_ofPred_eq, div_mul_eq_mul_div]
            rw [Function.comp_apply, id_eq, htail_X]
            exact measureReal_mono (fun _ h ↦ h.2.2) (measure_ne_top P _)
          have hsub0 : Tendsto (fun x ↦
              P.real {ω | a j ≤ Y ω ∧ Y ω < b j ∧ -K < X ω} -
                P.real {ω | a j ≤ Y ω ∧ Y ω < b j ∧ (1 + δ) * x / b j < X ω}) atTop
              (𝓝 (P.real {ω | a j ≤ Y ω ∧ Y ω < b j ∧ -K < X ω})) := by
            simpa using tendsto_const_nhds.sub hdiff_lim
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsub0 tendsto_const_nhds
            (Eventually.of_forall fun x ↦ ?_)
            (Eventually.of_forall fun x ↦
              measureReal_mono (fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1⟩) (measure_ne_top P _))
          have hmeas_ub : MeasurableSet {ω | X ω ≤ (1 + δ) * x / b j} :=
            measurableSet_le hX measurable_const
          have hdiff := measureReal_inter_add_sdiff (μ := P)
            (s := {ω | a j ≤ Y ω ∧ Y ω < b j ∧ -K < X ω}) hmeas_ub (measure_ne_top P _)
          have heq_inter : {ω | a j ≤ Y ω ∧ Y ω < b j ∧ -K < X ω} ∩ {ω | X ω ≤ (1 + δ) * x / b j} =
              {ω | a j ≤ Y ω ∧ Y ω < b j ∧ -K < X ω ∧ X ω ≤ (1 + δ) * x / b j} := by
            ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
          have hsub_diff : P.real ({ω | a j ≤ Y ω ∧ Y ω < b j ∧ -K < X ω} \
              {ω | X ω ≤ (1 + δ) * x / b j}) ≤
              P.real {ω | a j ≤ Y ω ∧ Y ω < b j ∧ (1 + δ) * x / b j < X ω} :=
            measureReal_mono (fun ω h ↦ ⟨h.1.1, h.1.2.1, not_le.mp h.2⟩) (measure_ne_top P _)
          rw [heq_inter] at hdiff; linarith
        have hprod_lim : Tendsto (fun x ↦
            P.real ({ω | (1 + δ) * x / a j < W ω} ∩
              {ω | a j ≤ Y ω ∧ Y ω < b j ∧ -K < X ω ∧ X ω ≤ (1 + δ) * x / b j}) /
              (1 - cdf (P.map X) x)) atTop
            (𝓝 ((A * (1 + δ) ^ (-α) * (a j) ^ α) *
              P.real {ω | a j ≤ Y ω ∧ Y ω < b j ∧ -K < X ω})) :=
          (hW_slice.mul hXY_slice).congr' (Eventually.of_forall fun x ↦ ?_)
        · simpa [mul_assoc, mul_left_comm, mul_comm] using hprod_lim
        · have hind_set : IndepSet {ω | (1 + δ) * x / a j < W ω}
              {ω | a j ≤ Y ω ∧ Y ω < b j ∧ -K < X ω ∧ X ω ≤ (1 + δ) * x / b j} P := by
            have hs1 : {ω | (1 + δ) * x / a j < W ω} = W ⁻¹' Set.Ioi ((1 + δ) * x / a j) := rfl
            have hs2 : {ω | a j ≤ Y ω ∧ Y ω < b j ∧ -K < X ω ∧ X ω ≤ (1 + δ) * x / b j} =
                (fun ω ↦ (X ω, Y ω)) ⁻¹'
                  ({p : ℝ × ℝ | a j ≤ p.2} ∩ ({p : ℝ × ℝ | p.2 < b j} ∩
                    ({p : ℝ × ℝ | -K < p.1} ∩ {p : ℝ × ℝ | p.1 ≤ (1 + δ) * x / b j}))) := rfl
            rw [hs1, hs2]
            exact hind.indepSet_of_measurableSet ⟨_, measurableSet_Ioi, rfl⟩
              ⟨_, (measurableSet_le measurable_const measurable_snd).inter
                ((measurableSet_lt measurable_snd measurable_const).inter
                  ((measurableSet_lt measurable_const measurable_fst).inter
                    (measurableSet_le measurable_fst measurable_const))), rfl⟩
          dsimp only
          rw [measureReal_def (μ := P)
              ({ω | (1 + δ) * x / a j < W ω} ∩
                {ω | a j ≤ Y ω ∧ Y ω < b j ∧ -K < X ω ∧ X ω ≤ (1 + δ) * x / b j}),
            hind_set.measure_inter_eq_mul, ENNReal.toReal_mul,
            ← measureReal_def, ← measureReal_def]
          ring
      have hsum_tendsto : ∀ s : Finset ℕ, (∀ j ∈ s, j ∈ Finset.range N) →
          Tendsto (fun x ↦ ∑ j ∈ s,
            P.real ({ω | (1 + δ) * x / a j < W ω} ∩
              {ω | a j ≤ Y ω ∧ Y ω < b j ∧ -K < X ω ∧ X ω ≤ (1 + δ) * x / b j}) /
              (1 - cdf (P.map X) x)) atTop
            (𝓝 (∑ j ∈ s, A * (1 + δ) ^ (-α) *
              ((a j) ^ α * P.real {ω | a j ≤ Y ω ∧ Y ω < b j ∧ -K < X ω}))) := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => simp
        | @insert j s hj ih =>
          simp_rw [Finset.sum_insert hj]
          exact (hterm_j j (hs j (Finset.mem_insert_self j s))).add
            (ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi))
      exact hsum_tendsto (Finset.range N) fun _ h ↦ h
    have hsum_lim := hE1_lim.add hE2_lim
    have hlim_gt : M * u <
        B * (1 + δ) ^ (-α) * P.real {ω | -K < W ω} +
          A * (1 + δ) ^ (-α) * ∑ j ∈ Finset.range N,
            (a j) ^ α * P.real {ω | a j ≤ Y ω ∧ Y ω < b j ∧ -K < X ω} := by
      have h1_pos : 0 < (1 + δ) ^ (-α) := Real.rpow_pos_of_pos (by linarith) _
      have hterm1 : B * (1 - η) <
          B * P.real {ω | -K < W ω} :=
        mul_lt_mul_of_pos_left hW_lb hEs_pos
      have hterm2 : A * ((∫ ω, (Y ω) ^ α ∂P) - η) <
          A * ∑ j ∈ Finset.range N, (a j) ^ α * P.real {ω | a j ≤ Y ω ∧ Y ω < b j ∧ -K < X ω} :=
        mul_lt_mul_of_pos_left hY_lb hA
      have hη_bound : (B + A) * η ≤
          M * (1 - u / (1 + δ) ^ (-α)) := by
        have hsum_max : B + A ≤
            2 * max B A := by
          rw [two_mul]
          exact add_le_add (le_max_left _ _) (le_max_right _ _)
        have hle1 : (B + A) * η ≤
            (2 * max B A) * η :=
          mul_le_mul_of_nonneg_right hsum_max hη_pos.le
        have hle2 : (2 * max B A) * η ≤
            M * (1 - u / (1 + δ) ^ (-α)) :=
          (le_div_iff₀' (mul_pos two_pos (lt_max_of_lt_left (c := A) hEs_pos))).mp
            (min_le_right ((∫ ω, (Y ω) ^ α ∂P) / 2)
              ((M * (1 - u / (1 + δ) ^ (-α))) / (2 * max B A)))
        exact hle1.trans hle2
      have hM_eq : B + A * (∫ ω, (Y ω) ^ α ∂P) = M := rfl
      have hdiv_u : M * (1 - u / (1 + δ) ^ (-α)) * (1 + δ) ^ (-α) =
          M * (1 + δ) ^ (-α) - M * u := by
        field_simp [h1_pos.ne']
      nlinarith [hdiv_u, h1_pos, hEs_pos, hA, hEY_pos]
    have hY_nonpos_zero_lb : P.real {ω | Y ω ≤ 0} = 0 := by
      have h0 : P {ω | Y ω ≤ 0} = 0 := by
        convert ae_iff.mp hYpos using 2; ext ω; simp
      rw [measureReal_def, h0, ENNReal.toReal_zero]
    filter_upwards [eventually_gt_atTop (max 1 (K * B_max / δ)),
      hsum_lim.eventually (Ioi_mem_nhds hlim_gt)] with x hx hx_sum
    have hx_pos : 0 < x := zero_lt_one.trans_le ((le_max_left _ _).trans hx.le)
    have hK_xb : K * B_max / δ ≤ x := (le_max_right _ _).trans hx.le
    let E1_raw := {ω | (1 + δ) * x < X ω * Y ω} ∩ {ω | Y ω ≤ (δ / K) * x} ∩ {ω | -K < W ω}
    let E1 := E1_raw ∩ {ω | 0 < Y ω}
    let E2 : ℕ → Set Ω := fun j ↦ {ω | (1 + δ) * x / a j < W ω} ∩
      {ω | a j ≤ Y ω ∧ Y ω < b j ∧ -K < X ω ∧ X ω ≤ (1 + δ) * x / b j}
    have hE1_meas_eq : P.real E1 = P.real E1_raw := by
      have hdiff := measureReal_inter_add_sdiff (μ := P) (s := E1_raw)
        (measurableSet_lt (measurable_const (a := (0 : ℝ))) hY) (measure_ne_top P _)
      have hsdiff_zero : P.real (E1_raw \ {ω | 0 < Y ω}) = 0 :=
        le_antisymm
          ((measureReal_mono
            (fun ω (h : ω ∈ E1_raw \ {ω | 0 < Y ω}) ↦ (not_lt.mp h.2 : Y ω ≤ 0))
            (measure_ne_top P _)).trans_eq hY_nonpos_zero_lb)
          measureReal_nonneg
      linarith
    have hsub : E1 ∪ ⋃ j ∈ Finset.range N, E2 j ⊆ {ω | x < (W ω + X ω) * Y ω} := by
      rintro ω (h1 | h2)
      · rcases h1 with ⟨⟨⟨hXY, hY_ub⟩, hW_lb'⟩, hy_pos⟩
        have hWY_gt : -(δ * x) < W ω * Y ω := by
          calc -(δ * x) = (-K) * ((δ / K) * x) := by field_simp [hK_pos.ne']
            _ ≤ (-K) * Y ω := mul_le_mul_of_nonpos_left hY_ub (by linarith)
            _ < W ω * Y ω := mul_lt_mul_of_pos_right hW_lb' hy_pos
        have h1_sum : (1 + δ) * x - δ * x = x := by ring
        have hXY_gt : (1 + δ) * x < X ω * Y ω := hXY
        have hWY_gt' : -(δ * x) < W ω * Y ω := hWY_gt
        dsimp only [Set.mem_ofPred_eq]; linarith [add_mul (W ω) (X ω) (Y ω)]
      · obtain ⟨j, hj, hW_gt, ha_le, hb_lt, hX_gt, _⟩ := Set.mem_iUnion₂.mp h2
        have hjN : j < N := Finset.mem_range.mp hj
        have ha_pos : 0 < a j := (hab j hjN).1
        have hy_pos : 0 < Y ω := ha_pos.trans_le ha_le
        have hb_le_B : b j ≤ B_max := by
          dsimp [B_max]
          split_ifs with hN
          · exact Finset.le_sup' b hj
          · exact absurd ⟨j, hj⟩ hN
        have hy_ub : Y ω ≤ (δ / K) * x := by
          calc Y ω ≤ b j := hb_lt.le
            _ ≤ B_max := hb_le_B
            _ ≤ (δ / K) * x := by
              rw [div_mul_eq_mul_div, le_div_iff₀ hK_pos, mul_comm]
              linarith [(div_le_iff₀ hδ0).mp hK_xb]
        have hWY_gt : (1 + δ) * x < W ω * Y ω := by
          calc (1 + δ) * x = ((1 + δ) * x / a j) * a j := by field_simp [ha_pos.ne']
            _ < W ω * a j := mul_lt_mul_of_pos_right hW_gt ha_pos
            _ ≤ W ω * Y ω := mul_le_mul_of_nonneg_left ha_le
                (le_trans (by positivity) hW_gt.le)
        have hXY_gt : -(δ * x) < X ω * Y ω := by
          calc -(δ * x) = (-K) * ((δ / K) * x) := by field_simp [hK_pos.ne']
            _ ≤ (-K) * Y ω := mul_le_mul_of_nonpos_left hy_ub (by linarith)
            _ < X ω * Y ω := mul_lt_mul_of_pos_right hX_gt hy_pos
        dsimp only [Set.mem_ofPred_eq]; linarith [add_mul (W ω) (X ω) (Y ω)]
    have hdisj_12 : Disjoint E1 (⋃ j ∈ Finset.range N, E2 j) := by
      rw [Set.disjoint_left]; intro ω h1 h2
      obtain ⟨j, hj, _, ha_le, hb_lt, _, hX_ub⟩ := Set.mem_iUnion₂.mp h2
      have hjN : j < N := Finset.mem_range.mp hj
      have hb_pos : 0 < b j := (hab j hjN).1.trans (hab j hjN).2
      have hy_pos : 0 < Y ω := (hab j hjN).1.trans_le ha_le
      have hXY_le : X ω * Y ω ≤ (1 + δ) * x := by
        calc X ω * Y ω ≤ ((1 + δ) * x / b j) * Y ω :=
              mul_le_mul_of_nonneg_right hX_ub hy_pos.le
          _ ≤ ((1 + δ) * x / b j) * b j :=
              mul_le_mul_of_nonneg_left hb_lt.le (by positivity)
          _ = (1 + δ) * x := by field_simp [hb_pos.ne']
      have h1_gt : (1 + δ) * x < X ω * Y ω := h1.1.1.1
      linarith
    have hmeas_E2 : ∀ j ∈ Finset.range N, MeasurableSet (E2 j) := fun j _ ↦
      (measurableSet_lt measurable_const hW).inter
        ((measurableSet_le measurable_const hY).inter
          ((measurableSet_lt hY measurable_const).inter
            ((measurableSet_lt measurable_const hX).inter
              (measurableSet_le hX measurable_const))))
    have hpw_E2 : (Finset.range N : Set ℕ).PairwiseDisjoint E2 := by
      intro i _ j _ hne
      change Disjoint (E2 i) (E2 j)
      rw [Set.disjoint_left]; intro ω hi hj'
      exact Set.disjoint_left.mp (hdisj_Ico hne) ⟨hi.2.1, hi.2.2.1⟩ ⟨hj'.2.1, hj'.2.2.1⟩
    have hmeas_union : P.real (E1 ∪ ⋃ j ∈ Finset.range N, E2 j) =
        P.real E1 + ∑ j ∈ Finset.range N, P.real (E2 j) := by
      rw [measureReal_union hdisj_12 (Finset.measurableSet_biUnion (Finset.range N) hmeas_E2)
          (measure_ne_top P _) (measure_ne_top P _),
        measureReal_biUnion_finset hpw_E2 hmeas_E2]
    have hprob_ge : P.real E1 + ∑ j ∈ Finset.range N, P.real (E2 j) ≤
        P.real {ω | x < (W ω + X ω) * Y ω} := by
      rw [← hmeas_union]; exact measureReal_mono hsub (measure_ne_top P _)
    rw [hE1_meas_eq] at hprob_ge
    dsimp only [Pi.div_apply]
    rw [htail_conv, lt_div_iff₀ (mul_pos hM_pos (hinfF.one_sub_pos x))]
    rw [← add_div] at hx_sum
    have hstep := (lt_div_iff₀ (hinfF.one_sub_pos x)).mp hx_sum
    have hmul_assoc : M * u * (1 - cdf (P.map X) x) = (M * u) * (1 - cdf (P.map X) x) := rfl
    nlinarith [hinfF.one_sub_pos x]
  · -- Upper bound via 4-set union bound with threshold `M₀ > 0`:
    obtain ⟨δ, hδ0, hδ_half, hδ_gt⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧
        (1 - δ) ^ (-α) < u := by
      have h1sub : Tendsto (fun δ : ℝ ↦ 1 - δ) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        have h0 : ContinuousAt (fun δ : ℝ ↦ 1 - δ) 0 := continuousAt_const.sub continuousAt_id
        simpa using tendsto_nhdsWithin_of_tendsto_nhds h0.tendsto
      have hlim1 : Tendsto (fun δ : ℝ ↦ (1 - δ) ^ (-α)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        have hc := (Real.continuousAt_rpow_const 1 (-α) (Or.inl one_ne_zero)).tendsto.comp h1sub
        simpa [Function.comp_def] using hc
      obtain ⟨δ, ⟨hδ_u, hδ_0, hδ_half⟩⟩ := ((hlim1.eventually (Iio_mem_nhds hu)).and
        (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))).exists
      exact ⟨δ, hδ_0, hδ_half, hδ_u⟩
    let rem_cap : ℝ := (M * u - M * (1 - δ) ^ (-α)) /
      (2 * B * δ ^ (-α))
    have hrem_pos : 0 < rem_cap := div_pos
      (sub_pos.mpr (mul_lt_mul_of_pos_left hδ_gt hM_pos))
      (mul_pos (mul_pos two_pos hEs_pos) (Real.rpow_pos_of_pos hδ0 _))
    have hW_tail0 : Tendsto (fun z : ℝ ↦ P.real {ω | z < W ω}) atTop (𝓝 0) := by
      have h0 : Tendsto (fun z : ℝ ↦ 1 - cdf (P.map W) z) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_cdf_atTop (P.map W))
      refine h0.congr fun z ↦ ?_
      rw [← Measure.measureReal_Ioi_eq_one_sub_cdf]
      exact map_measureReal_apply hW measurableSet_Ioi
    obtain ⟨M₀, hM₀_pos, hM₀_prob⟩ : ∃ M₀ > 0, P.real {ω | M₀ < W ω} < rem_cap := by
      obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp ((eventually_gt_atTop (1 : ℝ)).and
        (hW_tail0.eventually (Iio_mem_nhds hrem_pos)))
      exact ⟨M₀, zero_lt_one.trans (hM₀ M₀ le_rfl).1, (hM₀ M₀ le_rfl).2⟩
    have hlim_ub : Tendsto (fun x ↦
        (P.real {ω | (1 - δ) * x < X ω * Y ω} +
          P.real {ω | (1 - δ) * x < W ω * Y ω} +
          P.real {ω | (δ / M₀) * x < Y ω} +
          P.real {ω | M₀ < W ω} * P.real {ω | δ * x < X ω * Y ω}) /
          (1 - cdf (P.map X) x)) atTop
        (𝓝 (M * (1 - δ) ^ (-α) +
          P.real {ω | M₀ < W ω} * (B * δ ^ (-α)))) := by
      have h1 : Tendsto (fun x ↦ P.real {ω | (1 - δ) * x < X ω * Y ω} / (1 - cdf (P.map X) x))
          atTop (𝓝 (B * (1 - δ) ^ (-α))) := by
        have hq := ((Asymptotics.isEquivalent_iff_tendsto_one
          ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦
            (mul_pos hEs_pos (hinfF.one_sub_pos x)).ne')).mp hXY_asymp).comp
          (tendsto_id.const_mul_atTop (by linarith : 0 < 1 - δ))
        have hq2 := (hq.mul (hF.tendsto_div (by linarith : 0 < 1 - δ))).const_mul
          B
        simp only [one_mul] at hq2
        refine hq2.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦ ?_)
        dsimp only [Function.comp_apply, Pi.mul_apply, Pi.div_apply, id_eq]
        rw [htail_XY]
        field_simp [hEs_pos.ne', (hinfF.one_sub_pos ((1 - δ) * x)).ne',
          (hinfF.one_sub_pos x).ne']
      have h2 : Tendsto (fun x ↦ P.real {ω | (1 - δ) * x < W ω * Y ω} / (1 - cdf (P.map X) x))
          atTop (𝓝 ((A * ∫ ω, (Y ω) ^ α ∂P) * (1 - δ) ^ (-α))) := by
        have hq := ((Asymptotics.isEquivalent_iff_tendsto_one
          ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦
            (mul_pos (mul_pos hA hEY_pos) (hinfF.one_sub_pos x)).ne')).mp hWY_asymp_X).comp
          (tendsto_id.const_mul_atTop (by linarith : 0 < 1 - δ))
        have hq2 := (hq.mul (hF.tendsto_div (by linarith : 0 < 1 - δ))).const_mul
          (A * ∫ ω, (Y ω) ^ α ∂P)
        simp only [one_mul] at hq2
        refine hq2.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦ ?_)
        dsimp only [Function.comp_apply, Pi.mul_apply, Pi.div_apply, id_eq]
        rw [htail_WY]
        field_simp [hA.ne', hEY_pos.ne', (hinfF.one_sub_pos ((1 - δ) * x)).ne',
          (hinfF.one_sub_pos x).ne']
      have h3 : Tendsto (fun x ↦ P.real {ω | (δ / M₀) * x < Y ω} / (1 - cdf (P.map X) x))
          atTop (𝓝 0) := by
        have hq := ((hasLighterTail_iff.mp hLighter).2.comp
          (tendsto_id.const_mul_atTop (div_pos hδ0 hM₀_pos))).mul
          (hF.tendsto_div (div_pos hδ0 hM₀_pos))
        rw [zero_mul] at hq
        refine hq.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦ ?_)
        dsimp only [Function.comp_apply, Pi.mul_apply, Pi.div_apply, id_eq]
        rw [htail_Y, div_mul_eq_mul_div]
        field_simp [(hinfF.one_sub_pos (δ * x / M₀)).ne', (hinfF.one_sub_pos x).ne']
      have h4 : Tendsto (fun x ↦ P.real {ω | M₀ < W ω} *
          P.real {ω | δ * x < X ω * Y ω} / (1 - cdf (P.map X) x)) atTop
          (𝓝 (P.real {ω | M₀ < W ω} * (B * δ ^ (-α)))) := by
        have hq := ((Asymptotics.isEquivalent_iff_tendsto_one
          ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦
            (mul_pos hEs_pos (hinfF.one_sub_pos x)).ne')).mp hXY_asymp).comp
          (tendsto_id.const_mul_atTop hδ0)
        have hq2 := ((hq.mul (hF.tendsto_div hδ0)).const_mul
          B).const_mul (P.real {ω | M₀ < W ω})
        simp only [one_mul] at hq2
        refine hq2.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦ ?_)
        dsimp only [Function.comp_apply, Pi.mul_apply, Pi.div_apply, id_eq]
        rw [htail_XY]
        field_simp [hEs_pos.ne', (hinfF.one_sub_pos (δ * x)).ne', (hinfF.one_sub_pos x).ne']
      have htot := ((h1.add h2).add h3).add h4
      have hlim_eq : B * (1 - δ) ^ (-α) +
          (A * ∫ ω, (Y ω) ^ α ∂P) * (1 - δ) ^ (-α) + 0 +
          P.real {ω | M₀ < W ω} * (B * δ ^ (-α)) =
          M * (1 - δ) ^ (-α) +
            P.real {ω | M₀ < W ω} * (B * δ ^ (-α)) := by
        dsimp [M]; ring
      rw [hlim_eq] at htot
      refine htot.congr fun x ↦ ?_
      ring
    have hub_lt : M * (1 - δ) ^ (-α) +
        P.real {ω | M₀ < W ω} * (B * δ ^ (-α)) < M * u := by
      have h1 : P.real {ω | M₀ < W ω} * (B * δ ^ (-α)) <
          (M * u - M * (1 - δ) ^ (-α)) / 2 := by
        have hmul := (lt_div_iff₀ (mul_pos (mul_pos two_pos hEs_pos)
          (Real.rpow_pos_of_pos hδ0 _))).mp hM₀_prob
        nlinarith [hEs_pos, Real.rpow_pos_of_pos hδ0 (-α)]
      linarith [mul_lt_mul_of_pos_left hδ_gt hM_pos]
    have hY_nonpos_zero : P.real {ω | Y ω ≤ 0} = 0 := by
      have h0 : P {ω | Y ω ≤ 0} = 0 := by
        convert ae_iff.mp hYpos using 2; ext ω; simp
      rw [measureReal_def, h0, ENNReal.toReal_zero]
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hlim_ub.eventually (Iio_mem_nhds hub_lt)] with x hx0 hx_ub
    let U1 := {ω | (1 - δ) * x < X ω * Y ω}
    let U2 := {ω | (1 - δ) * x < W ω * Y ω}
    let U3 := {ω | (δ / M₀) * x < Y ω}
    let U4 := {ω | M₀ < W ω} ∩ {ω | δ * x < X ω * Y ω}
    let U5 := {ω | Y ω ≤ 0}
    have hsub : {ω | x < (W ω + X ω) * Y ω} ⊆ U1 ∪ U2 ∪ U3 ∪ U4 ∪ U5 := by
      intro ω hω
      by_cases h1 : ω ∈ U1
      · exact Or.inl (Or.inl (Or.inl (Or.inl h1)))
      by_cases h2 : ω ∈ U2
      · exact Or.inl (Or.inl (Or.inl (Or.inr h2)))
      by_cases h3 : ω ∈ U3
      · exact Or.inl (Or.inl (Or.inr h3))
      by_cases h5 : ω ∈ U5
      · exact Or.inr h5
      refine Or.inl (Or.inr ?_)
      have hy_pos : 0 < Y ω := not_le.mp h5
      have hXY_le : X ω * Y ω ≤ (1 - δ) * x := not_lt.mp h1
      have hWY_le : W ω * Y ω ≤ (1 - δ) * x := not_lt.mp h2
      have hY_le : Y ω ≤ (δ / M₀) * x := not_lt.mp h3
      have hW_gt : M₀ < W ω := by
        by_contra hW_le; push Not at hW_le
        have hWY_small : W ω * Y ω ≤ δ * x := by
          calc W ω * Y ω ≤ M₀ * Y ω := mul_le_mul_of_nonneg_right hW_le hy_pos.le
            _ ≤ M₀ * ((δ / M₀) * x) := mul_le_mul_of_nonneg_left hY_le hM₀_pos.le
            _ = δ * x := by field_simp [hM₀_pos.ne']
        dsimp only [Set.mem_ofPred_eq] at hω
        linarith [add_mul (W ω) (X ω) (Y ω)]
      have hXY_gt : δ * x < X ω * Y ω := by
        dsimp only [Set.mem_ofPred_eq] at hω
        linarith [add_mul (W ω) (X ω) (Y ω)]
      exact ⟨hW_gt, hXY_gt⟩
    have hind_U4 : IndepSet {ω | M₀ < W ω} {ω | δ * x < X ω * Y ω} P := by
      have hs1 : {ω | M₀ < W ω} = W ⁻¹' Set.Ioi M₀ := rfl
      have hs2 : {ω | δ * x < X ω * Y ω} =
          (fun ω ↦ (X ω, Y ω)) ⁻¹' {p : ℝ × ℝ | δ * x < p.1 * p.2} := rfl
      rw [hs1, hs2]
      exact hind.indepSet_of_measurableSet ⟨_, measurableSet_Ioi, rfl⟩
        ⟨_, measurableSet_lt measurable_const
          (measurable_fst.mul measurable_snd : Measurable fun p : ℝ × ℝ ↦ p.1 * p.2), rfl⟩
    have hprob_le : P.real {ω | x < (W ω + X ω) * Y ω} ≤
        P.real U1 + P.real U2 + P.real U3 +
          P.real {ω | M₀ < W ω} * P.real {ω | δ * x < X ω * Y ω} := by
      have hU4 : P.real U4 = P.real {ω | M₀ < W ω} * P.real {ω | δ * x < X ω * Y ω} := by
        change P.real ({ω | M₀ < W ω} ∩ {ω | δ * x < X ω * Y ω}) = _
        rw [measureReal_def, hind_U4.measure_inter_eq_mul, ENNReal.toReal_mul,
          ← measureReal_def, ← measureReal_def]
      calc P.real {ω | x < (W ω + X ω) * Y ω}
          ≤ P.real (U1 ∪ U2 ∪ U3 ∪ U4 ∪ U5) := measureReal_mono hsub (measure_ne_top P _)
        _ ≤ P.real (U1 ∪ U2 ∪ U3 ∪ U4) + P.real U5 := measureReal_union_le _ _
        _ ≤ P.real (U1 ∪ U2 ∪ U3) + P.real U4 + P.real U5 := by
            linarith [measureReal_union_le (μ := P) (U1 ∪ U2 ∪ U3) U4]
        _ ≤ P.real (U1 ∪ U2) + P.real U3 + P.real U4 + P.real U5 := by
            linarith [measureReal_union_le (μ := P) (U1 ∪ U2) U3]
        _ ≤ P.real U1 + P.real U2 + P.real U3 + P.real U4 + P.real U5 := by
            linarith [measureReal_union_le (μ := P) U1 U2]
        _ = P.real U1 + P.real U2 + P.real U3 +
              P.real {ω | M₀ < W ω} * P.real {ω | δ * x < X ω * Y ω} := by
            rw [hU4, show P.real U5 = 0 from hY_nonpos_zero]; ring
    dsimp only [Pi.div_apply]
    rw [htail_conv, div_lt_iff₀ (mul_pos hM_pos (hinfF.one_sub_pos x))]
    have hstep := (div_lt_iff₀ (hinfF.one_sub_pos x)).mp hx_ub
    have hmul_assoc : M * u * (1 - cdf (P.map X) x) = (M * u) * (1 - cdf (P.map X) x) := rfl
    nlinarith [hinfF.one_sub_pos x]

/-- Inductive convolution-product tail asymptotic for `(W + X) Y` when `W` is independent of
`(X, Y)` and `(X, Y)` is uniformly conditionally dependent with modulating function `s`. -/
theorem conv_prod_tail_step {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W X Y : Ω → ℝ} {s : ℝ → ℝ} {α A : ℝ}
    (hW : Measurable W) (hX : Measurable X) (hY : Measurable Y)
    (hind : IndepFun W (fun ω ↦ (X ω, Y ω)) P)
    (hYpos : ∀ᵐ ω ∂P, 0 < Y ω) (hα : 0 ≤ α) (hA : 0 < A)
    (hCD : IsCondDepWith P X Y s)
    (hF : Asymptotics.IsRegularlyVarying (fun x ↦ 1 - cdf (P.map X) x) (-α))
    (hLighter : HasLighterTail (cdf (P.map Y)) (cdf (P.map X)))
    (hW_asymp : (fun x ↦ 1 - cdf (P.map W) x) ~[atTop]
      (fun x ↦ A * (1 - cdf (P.map X) x)))
    (hcond : (∃ ε > 0, Integrable (fun ω ↦ (Y ω) ^ (α + ε)) P) ∨
      (Integrable (fun ω ↦ (Y ω) ^ α) P ∧
        ∃ (g L : ℝ → ℝ), Asymptotics.IsSlowlyVarying L ∧ (∀ x > 0, 0 < L x) ∧
          ((fun x ↦ 1 - cdf (P.map X) x) ~[atTop] (fun x ↦ x ^ (-α) * L x)) ∧
          CutoffFor g (cdf (P.map Y)) (cdf (P.map X)) ∧
          ∃ C : ℝ, ∀ᶠ x in atTop, ∀ y ∈ Set.Icc 1 (x * g x), L (x / y) / L x ≤ C)) :
    (fun x ↦ 1 - cdf (P.map (fun ω ↦ (W ω + X ω) * Y ω)) x) ~[atTop]
      (fun x ↦ (∫ ω, (Y ω) ^ α * s (Y ω) ∂P + A * ∫ ω, (Y ω) ^ α ∂P) *
        (1 - cdf (P.map X) x)) := by
  obtain ⟨Cs, _, hCs⟩ := rem2_1_moment_bound_of_isCondDepWith hY hYpos hCD
  have hcond_XY : (∃ ε > 0, Integrable (fun ω ↦ (Y ω) ^ (α + ε) * s (Y ω)) P) ∨
      (Integrable (fun ω ↦ (Y ω) ^ α * s (Y ω)) P ∧
        ∃ (g L : ℝ → ℝ), Asymptotics.IsSlowlyVarying L ∧ (∀ x > 0, 0 < L x) ∧
          ((fun x ↦ 1 - cdf (P.map X) x) ~[atTop] (fun x ↦ x ^ (-α) * L x)) ∧
          CutoffFor g (cdf (P.map Y)) (cdf (P.map X)) ∧
          ∃ C : ℝ, ∀ᶠ x in atTop, ∀ y ∈ Set.Icc 1 (x * g x), L (x / y) / L x ≤ C) :=
    hcond.elim
      (fun ⟨ε, hε, hi⟩ ↦ Or.inl ⟨ε, hε, (hCs (α + ε) hi).1⟩)
      (fun ⟨hY_alpha, rest⟩ ↦ Or.inr ⟨(hCs α hY_alpha).1, rest⟩)
  obtain ⟨hEs_pos, _, hXY_asymp⟩ := thm2_1_breiman_cd hX hY hYpos hα hCD hF hLighter hcond_XY
  exact conv_prod_tail_step_of_prod_asymp hW hX hY hind hYpos hα hA hEs_pos hF hLighter
    hXY_asymp hW_asymp hcond

end ConvolutionTailStep

end Papers.arxiv_2404_17404

end

end
