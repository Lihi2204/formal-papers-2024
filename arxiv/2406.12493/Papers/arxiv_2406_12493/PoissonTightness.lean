module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaetan Barbet, James MacLaurin, Moshe
   Silverstein, "Large Deviations of Piecewise-Deterministic-Markov-Processes with Application
   to Stochastic Calcium Waves", arXiv:2406.12493v1, https://arxiv.org/abs/2406.12493. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12493.PoissonProcess
public import PaperLib.Probability.SkorokhodSpace.HalfLineCompactness

/-!
# Exponential Tightness for Rescaled Unit-Rate Poisson Processes

Skorokhod $J_1$ closedness of `MonotoneCadlagHalfLine`, Billingsley compactness criterion on
`MonotoneCadlagHalfLine`, and exponential tightness at speed $N^{-1}$ for one-dimensional and
$M$-channel independent rescaled unit-rate Poisson processes (`arXiv:2406.12493v1`, Section 4).

All results are proved under standard Lean axioms.

## Main declarations

- `isClosed_range_toSkorokhod`, `isCompact_closure_monotoneCadlagHalfLine`,
  `isExponentiallyTight_scaledPoissonLawOne`, `scaledPoissonLaw_map_eval`,
  `isExponentiallyTight_scaledPoissonLaw`

## Source correspondence

- `Large-Deviations-Calcium-Channels-Final--3.tex`
  (`arXiv:2406.12493v1`), Section 4.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal BigOperators ProbabilityTheory

namespace Papers.arxiv_2406_12493

private abbrev poissonCoord : ℕ → PoissonChannelOmega → ℝ≥0 := fun n ω ↦ ω n

private lemma tendsto_invSpeedReal_nat_zero :
    Tendsto (fun N : ℕ ↦ invSpeedReal (N : ℝ)) atTop (𝓝 0) :=
  tendsto_invSpeedReal_zero.comp tendsto_natCast_atTop_atTop

private lemma eventually_invSpeedReal_nat_pos :
    ∀ᶠ N : ℕ in atTop, 0 < invSpeedReal (N : ℝ) :=
  (eventually_ge_atTop 1).mono fun _ hN ↦ invSpeedReal_pos (Nat.cast_pos.mpr hN)

/-! ### 3. One-Dimensional and $M$-Channel Exponential Tightness -/

/-- The image of `MonotoneCadlagHalfLine` inside `SkorokhodSpace ℝ` is closed in the Skorokhod
$J_1$ topology. -/
theorem isClosed_range_toSkorokhod :
    IsClosed (Set.range MonotoneCadlagHalfLine.toSkorokhod) := by
  let _ : MetricSpace (ProbabilityTheory.SkorokhodSpace ℝ) :=
    TopologicalSpace.metrizableSpaceMetric (ProbabilityTheory.SkorokhodSpace ℝ)
  rw [← isSeqClosed_iff_isClosed]
  intro u x hu htend
  choose z hz using hu
  have hz_tend : Tendsto (fun n ↦ (z n).toSkorokhod) atTop (𝓝 x) := by
    simpa only [hz] using htend
  have hx0 : x 0 = 0 := by
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    obtain ⟨n, γ, hγ⟩ :=
      ((ProbabilityTheory.SkorokhodSpace.tendsto_iff_forall_skorokhodCostAt.mp hz_tend)
        1 ε hε).exists
    have hγ0 : γ 0 = 0 := OrderIso.map_bot γ
    have hd : dist (x (γ 0)) ((z n).toSkorokhod 0) < ε :=
      (ProbabilityTheory.SkorokhodSpace.dist_le_distSupAt x (z n).toSkorokhod γ
        (zero_le : (0 : ℝ≥0) ≤ 1)).trans_lt
        ((ProbabilityTheory.SkorokhodSpace.distSupAt_le_skorokhodCostAt
          x (z n).toSkorokhod 1 γ).trans_lt hγ)
    rw [hγ0, (z n).map_zero'] at hd
    exact hd.le
  have hx_mono : Monotone x := by
    intro s t hst
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hε4 : 0 < ε / 4 := by positivity
    have hx_rcs : ContinuousWithinAt x (Set.Ici s) s :=
      continuousWithinAt_Ioi_iff_Ici.mp (x.isRightContinuous s)
    have hx_rct : ContinuousWithinAt x (Set.Ici t) t :=
      continuousWithinAt_Ioi_iff_Ici.mp (x.isRightContinuous t)
    obtain ⟨δ₁, hδ₁, hs_ball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hx_rcs (ε / 4) hε4
    obtain ⟨δ₂, hδ₂, ht_ball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hx_rct (ε / 4) hε4
    let δ : ℝ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    let s' : ℝ≥0 := s + Real.toNNReal (δ / 4)
    let t' : ℝ≥0 := t + Real.toNNReal (δ / 2)
    have hs't' : s' ≤ t' := add_le_add hst (Real.toNNReal_le_toNNReal (by linarith))
    let η : ℝ := min (δ / 4) (ε / 4)
    have hη : 0 < η := lt_min (by positivity) hε4
    obtain ⟨n, γ, hγ⟩ :=
      ((ProbabilityTheory.SkorokhodSpace.tendsto_iff_forall_skorokhodCostAt.mp hz_tend)
        (t' + 1) η hη).exists
    have hs'_le : s' ≤ t' + 1 := hs't'.trans (le_add_right le_rfl)
    have ht'_le : t' ≤ t' + 1 := le_add_right le_rfl
    have htd_s : |(γ s' : ℝ) - (s' : ℝ)| < δ / 4 :=
      ((ProbabilityTheory.SkorokhodSpace.abs_coe_sub_le_timeDistortion γ hs'_le).trans_lt
        ((ProbabilityTheory.SkorokhodSpace.timeDistortion_le_skorokhodCostAt x
          (z n).toSkorokhod (t' + 1) γ).trans_lt hγ)).trans_le (min_le_left _ _)
    have htd_t : |(γ t' : ℝ) - (t' : ℝ)| < δ / 4 :=
      ((ProbabilityTheory.SkorokhodSpace.abs_coe_sub_le_timeDistortion γ ht'_le).trans_lt
        ((ProbabilityTheory.SkorokhodSpace.timeDistortion_le_skorokhodCostAt x
          (z n).toSkorokhod (t' + 1) γ).trans_lt hγ)).trans_le (min_le_left _ _)
    have hs'_coe : (s' : ℝ) = (s : ℝ) + δ / 4 := by
      dsimp only [s']; rw [NNReal.coe_add, Real.coe_toNNReal _ (by positivity)]
    have ht'_coe : (t' : ℝ) = (t : ℝ) + δ / 2 := by
      dsimp only [t']; rw [NNReal.coe_add, Real.coe_toNNReal _ (by positivity)]
    have hs_le_γ : s ≤ γ s' := NNReal.coe_le_coe.mp (by linarith [(abs_lt.mp htd_s).1, hs'_coe])
    have ht_le_γ : t ≤ γ t' := NNReal.coe_le_coe.mp (by linarith [(abs_lt.mp htd_t).1, ht'_coe])
    have hxs_close : |x (γ s') - x s| < ε / 4 := by
      have hd : dist (γ s') s < δ₁ := by
        rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs_le_γ))]
        linarith [(abs_lt.mp htd_s).2, hs'_coe, min_le_left δ₁ δ₂]
      simpa [Real.dist_eq] using hs_ball hs_le_γ hd
    have hxt_close : |x (γ t') - x t| < ε / 4 := by
      have hd : dist (γ t') t < δ₂ := by
        rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht_le_γ))]
        linarith [(abs_lt.mp htd_t).2, ht'_coe, min_le_right δ₁ δ₂]
      simpa [Real.dist_eq] using ht_ball ht_le_γ hd
    have hxz_s : |x (γ s') - z n s'| < ε / 4 := by
      change dist (x (γ s')) ((z n).toSkorokhod s') < ε / 4
      exact ((ProbabilityTheory.SkorokhodSpace.dist_le_distSupAt x (z n).toSkorokhod γ
          hs'_le).trans_lt
        ((ProbabilityTheory.SkorokhodSpace.distSupAt_le_skorokhodCostAt x
          (z n).toSkorokhod (t' + 1) γ).trans_lt hγ)).trans_le (min_le_right _ _)
    have hxz_t : |x (γ t') - z n t'| < ε / 4 := by
      change dist (x (γ t')) ((z n).toSkorokhod t') < ε / 4
      exact ((ProbabilityTheory.SkorokhodSpace.dist_le_distSupAt x (z n).toSkorokhod γ
          ht'_le).trans_lt
        ((ProbabilityTheory.SkorokhodSpace.distSupAt_le_skorokhodCostAt x
          (z n).toSkorokhod (t' + 1) γ).trans_lt hγ)).trans_le (min_le_right _ _)
    have hzn_mono : z n s' ≤ z n t' := (z n).monotone hs't'
    linarith [(abs_lt.mp hxs_close).1, (abs_lt.mp hxt_close).2,
      (abs_lt.mp hxz_s).2, (abs_lt.mp hxz_t).1]
  exact ⟨⟨x, hx0, hx_mono⟩, rfl⟩

/-- Compactness criterion on `MonotoneCadlagHalfLine`: a set with uniform pointwise upper bounds
at integer horizons $T \in \mathbb{N}$ and uniform step-modulus control at every $(T, k)$ has
compact closure in `MonotoneCadlagHalfLine`. -/
theorem isCompact_closure_monotoneCadlagHalfLine
    {A : Set MonotoneCadlagHalfLine}
    (hsup : ∀ T : ℕ, ∃ R : ℝ, ∀ y ∈ A, y (T : ℝ≥0) ≤ R)
    (hmod : ∀ (T k : ℕ), ∃ δ > 0, ∀ y ∈ A,
      ProbabilityTheory.SkorokhodSpace.stepModulusAt y.toSkorokhod (T : ℝ≥0) δ <
        1 / ((k : ℝ) + 1)) :
    IsCompact (closure A) := by
  let B : Set (ProbabilityTheory.SkorokhodSpace ℝ) := MonotoneCadlagHalfLine.toSkorokhod '' A
  have hB_cpt : IsCompact (closure B) := by
    rw [ProbabilityTheory.SkorokhodSpace.isCompact_closure_iff_supNormAt_and_stepModulusAt]
    refine ⟨fun T ↦ ?_, fun T ε hε ↦ ?_⟩
    · obtain ⟨m, hm⟩ := exists_nat_ge T
      obtain ⟨R, hR⟩ := hsup m
      refine ⟨max R 0, ?_⟩
      rintro _ ⟨_, ⟨y, hyA, rfl⟩, rfl⟩
      refine ProbabilityTheory.SkorokhodSpace.supNormAt_le fun t ht ↦ ?_
      change |y t| ≤ max R 0
      rw [abs_of_nonneg (y.nonneg t)]
      exact ((y.monotone (ht.trans hm)).trans (hR y hyA)).trans (le_max_left R 0)
    · obtain ⟨m, hm⟩ := exists_nat_ge T
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨δ, hδ, hδ_bound⟩ := hmod m k
      refine ⟨δ, hδ, ?_⟩
      rintro _ ⟨y, hyA, rfl⟩
      exact (ProbabilityTheory.SkorokhodSpace.stepModulusAt_mono_horizon
        y.toSkorokhod hm δ).trans_lt
        ((hδ_bound y hyA).trans hk)
  have hcl_sub : closure B ⊆ Set.range MonotoneCadlagHalfLine.toSkorokhod :=
    isClosed_range_toSkorokhod.closure_subset_iff.mpr (Set.image_subset_range _ _)
  have himg : MonotoneCadlagHalfLine.toSkorokhod '' closure A = closure B := by
    rw [MonotoneCadlagHalfLine.isInducing_toSkorokhod.closure_eq_preimage_closure_image,
      Set.image_preimage_eq_iff]
    exact hcl_sub
  exact MonotoneCadlagHalfLine.isInducing_toSkorokhod.isCompact_iff.mpr (himg.symm ▸ hB_cpt)

private lemma poissonMeasure_ge_le_chernoff (r : ℝ≥0) {θ : ℝ} (hθ : 0 ≤ θ) (a : ℝ) :
    ProbabilityTheory.poissonMeasure r {k : ℕ | a ≤ (k : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-θ * a + (r : ℝ) * (Real.exp θ - 1))) := by
  have hsum : HasSum (fun k : ℕ ↦ Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k.factorial : ℝ) *
      Real.exp (θ * (k : ℝ))) (Real.exp ((Real.exp θ - 1) * (r : ℝ))) := by
    have h1 := hasSum_pow_poissonMeasure r (Real.exp θ)
    have hfun : (fun k : ℕ ↦ Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k.factorial : ℝ) *
        (Real.exp θ) ^ k) =
        fun k : ℕ ↦ Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k.factorial : ℝ) *
          Real.exp (θ * (k : ℝ)) := by
      funext k
      rw [← Real.exp_nat_mul, mul_comm (k : ℝ) θ]
    rwa [← hfun]
  have hlint : ∫⁻ k, ENNReal.ofReal (Real.exp (θ * (k : ℝ))) ∂ProbabilityTheory.poissonMeasure r =
      ENNReal.ofReal (Real.exp ((r : ℝ) * (Real.exp θ - 1))) := by
    rw [lintegral_ofReal_poissonMeasure (fun k ↦ (Real.exp_pos _).le) r hsum, mul_comm]
  have hsub : {k : ℕ | a ≤ (k : ℝ)} ⊆
      {k : ℕ | ENNReal.ofReal (Real.exp (θ * a)) ≤ ENNReal.ofReal (Real.exp (θ * (k : ℝ)))} := by
    intro k hk
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hk hθ))
  have hmarkov : ENNReal.ofReal (Real.exp (θ * a)) *
      ProbabilityTheory.poissonMeasure r {k : ℕ | a ≤ (k : ℝ)} ≤
      ENNReal.ofReal (Real.exp ((r : ℝ) * (Real.exp θ - 1))) := by
    calc ENNReal.ofReal (Real.exp (θ * a)) *
          ProbabilityTheory.poissonMeasure r {k : ℕ | a ≤ (k : ℝ)}
        ≤ ENNReal.ofReal (Real.exp (θ * a)) *
          ProbabilityTheory.poissonMeasure r
            {k : ℕ | ENNReal.ofReal (Real.exp (θ * a)) ≤ ENNReal.ofReal (Real.exp (θ * (k : ℝ)))} :=
          mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le
      _ ≤ ∫⁻ k, ENNReal.ofReal (Real.exp (θ * (k : ℝ))) ∂ProbabilityTheory.poissonMeasure r :=
          mul_meas_ge_le_lintegral₀ (measurable_from_top.aemeasurable) _
      _ = ENNReal.ofReal (Real.exp ((r : ℝ) * (Real.exp θ - 1))) := hlint
  have hmul := mul_le_mul_of_nonneg_left hmarkov (zero_le : (0 : ℝ≥0∞) ≤
    ENNReal.ofReal (Real.exp (-θ * a)))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    show -θ * a + θ * a = 0 by ring, Real.exp_zero, ENNReal.ofReal_one, one_mul,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add] at hmul
  exact hmul

private lemma poissonMeasure_ge_one_le (r : ℝ≥0) :
    ProbabilityTheory.poissonMeasure r {k : ℕ | 1 ≤ k} ≤ ENNReal.ofReal (r : ℝ) := by
  have hcompl : {k : ℕ | 1 ≤ k} = ({0} : Set ℕ)ᶜ := by
    ext k; simp; omega
  rw [hcompl, prob_compl_eq_one_sub (measurableSet_singleton 0),
    ProbabilityTheory.poissonMeasure_singleton]
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (-(r : ℝ))])

private lemma poissonMeasure_ge_two_le (r : ℝ≥0) :
    ProbabilityTheory.poissonMeasure r {k : ℕ | 2 ≤ k} ≤ ENNReal.ofReal ((r : ℝ) ^ 2 / 2) := by
  have hlint : ∫⁻ k, ENNReal.ofReal ((k.descFactorial 2 : ℕ) : ℝ)
      ∂ProbabilityTheory.poissonMeasure r = ENNReal.ofReal ((r : ℝ) ^ 2) :=
    lintegral_ofReal_poissonMeasure (fun k ↦ Nat.cast_nonneg _) r
      (hasSum_descFactorial_poissonMeasure r 2)
  have hsub : {k : ℕ | 2 ≤ k} ⊆
      {k : ℕ | ENNReal.ofReal (2 : ℝ) ≤ ENNReal.ofReal ((k.descFactorial 2 : ℕ) : ℝ)} := by
    intro k hk
    change 2 ≤ k at hk
    refine ENNReal.ofReal_le_ofReal ?_
    have hdf : 2 ≤ k.descFactorial 2 := by
      rw [Nat.descFactorial_succ, Nat.descFactorial_one]
      have hk1 : 1 ≤ k - 1 := by omega
      nlinarith
    exact_mod_cast hdf
  have hmarkov : ENNReal.ofReal (2 : ℝ) * ProbabilityTheory.poissonMeasure r {k : ℕ | 2 ≤ k} ≤
      ENNReal.ofReal ((r : ℝ) ^ 2) := by
    calc ENNReal.ofReal (2 : ℝ) * ProbabilityTheory.poissonMeasure r {k : ℕ | 2 ≤ k}
        ≤ ENNReal.ofReal (2 : ℝ) *
          ProbabilityTheory.poissonMeasure r
            {k : ℕ | ENNReal.ofReal (2 : ℝ) ≤ ENNReal.ofReal ((k.descFactorial 2 : ℕ) : ℝ)} :=
          mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le
      _ ≤ ∫⁻ k, ENNReal.ofReal ((k.descFactorial 2 : ℕ) : ℝ)
          ∂ProbabilityTheory.poissonMeasure r :=
          mul_meas_ge_le_lintegral₀ (measurable_from_top.aemeasurable) _
      _ = ENNReal.ofReal ((r : ℝ) ^ 2) := hlint
  have hmul := mul_le_mul_of_nonneg_left hmarkov (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (2⁻¹ : ℝ))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ two_ne_zero,
    ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (by positivity)] at hmul
  simpa [div_eq_inv_mul] using hmul

private lemma scaledPoissonLawOne_increment_ge_le {N : ℕ} (hN : 0 < N) {s t : ℝ≥0} (hst : s ≤ t)
    (a : ℝ) :
    scaledPoissonLawOne N {y : MonotoneCadlagHalfLine | a ≤ y t - y s} ≤
      ProbabilityTheory.poissonMeasure ((N : ℝ≥0) * (t - s))
        {k : ℕ | (N : ℝ) * a ≤ (k : ℝ)} := by
  have hmeas_sub : Measurable (fun y : MonotoneCadlagHalfLine ↦ y t - y s) :=
    (measurable_monotoneCadlagHalfLine_eval t).sub (measurable_monotoneCadlagHalfLine_eval s)
  have hset : {y : MonotoneCadlagHalfLine | a ≤ y t - y s} =
      (fun y : MonotoneCadlagHalfLine ↦ y t - y s) ⁻¹' Set.Ici a := rfl
  rw [hset, ← Measure.map_apply hmeas_sub measurableSet_Ici, scaledPoissonLawOne_def,
    Measure.map_map hmeas_sub (measurable_scaledPoissonPathOne N)]
  have hcomp : ((fun y : MonotoneCadlagHalfLine ↦ y t - y s) ∘ scaledPoissonPathOne N) =
      (fun x : ℝ ↦ (N : ℝ)⁻¹ * x) ∘
        (fun ω : PoissonChannelOmega ↦
          unitPoissonPath ω ((N : ℝ≥0) * t) - unitPoissonPath ω ((N : ℝ≥0) * s)) := by
    funext ω
    simp only [Function.comp_apply, scaledPoissonPathOne_apply_of_pos hN, mul_sub]
  have hm_inc : Measurable (fun ω : PoissonChannelOmega ↦
      unitPoissonPath ω ((N : ℝ≥0) * t) - unitPoissonPath ω ((N : ℝ≥0) * s)) :=
    ((measurable_monotoneCadlagHalfLine_eval _).comp measurable_unitPoissonPath).sub
      ((measurable_monotoneCadlagHalfLine_eval _).comp measurable_unitPoissonPath)
  have hm_mul : Measurable (fun x : ℝ ↦ (N : ℝ)⁻¹ * x) := measurable_const_mul ((N : ℝ)⁻¹)
  rw [hcomp, ← Measure.map_map hm_mul hm_inc,
    (hasLaw_unitPoissonPath_sub (mul_le_mul_of_nonneg_left hst zero_le)).map_eq,
    ← mul_tsub,
    Measure.map_apply hm_mul measurableSet_Ici,
    Measure.map_apply (measurable_from_top (f := (Nat.cast : ℕ → ℝ)))
      (hm_mul measurableSet_Ici)]
  refine measure_mono fun k hk ↦ ?_
  simp only [mem_preimage, mem_Ici, mem_ofPred_eq] at hk ⊢
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [inv_mul_eq_div, le_div_iff₀' hN_pos] at hk
  linarith

private lemma stepModulusAt_zero_of_no_close_arrivals {N T : ℕ} (hN : 0 < N) {δ : ℝ}
    (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) {ω : PoissonChannelOmega} (hω : isGoodPoissonChannel ω)
    (h0 : unitPoissonCount ω ((N : ℝ≥0) * Real.toNNReal (2 * δ)) = 0)
    (hsep : ∀ j : Fin (⌊((T : ℝ) + 2) / (2 * δ)⌋₊ + 1),
      unitPoissonCount ω ((N : ℝ≥0) * Real.toNNReal (((j : ℕ) + 2 : ℝ) * (2 * δ))) -
        unitPoissonCount ω ((N : ℝ≥0) * Real.toNNReal ((j : ℝ) * (2 * δ))) < 2) :
    ProbabilityTheory.SkorokhodSpace.stepModulusAt
      (scaledPoissonPathOne N ω).toSkorokhod (T : ℝ≥0) δ = 0 := by
  have hN_pos : (0 : ℝ≥0) < (N : ℝ≥0) := Nat.cast_pos.mpr hN
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let K : ℕ := unitPoissonCount ω ((N : ℝ≥0) * ((T : ℝ≥0) + 1))
  let τ : ℕ → ℝ≥0 := fun i ↦ arrival poissonCoord i ω / (N : ℝ≥0)
  have hτ_mul : ∀ i : ℕ, (N : ℝ≥0) * τ i = arrival poissonCoord i ω := fun i ↦
    mul_div_cancel₀ _ hN_pos.ne'
  have hτ_le_iff : ∀ (i : ℕ) (u : ℝ≥0), τ i ≤ u ↔ arrival poissonCoord i ω ≤ (N : ℝ≥0) * u :=
    fun i u ↦ div_le_iff₀' hN_pos
  have hlt_τ_iff : ∀ (i : ℕ) (u : ℝ≥0), u < τ i ↔ (N : ℝ≥0) * u < arrival poissonCoord i ω :=
    fun i u ↦ lt_div_iff₀' hN_pos
  have hK_spec : arrival poissonCoord K ω ≤ (N : ℝ≥0) * ((T : ℝ≥0) + 1) ∧
      (N : ℝ≥0) * ((T : ℝ≥0) + 1) < arrival poissonCoord (K + 1) ω :=
    (unitPoissonCount_eq_iff_of_good hω).mp rfl
  have hτ0 : τ 0 = 0 := by simp [τ]
  have hτ1_gt : 2 * δ < (τ 1 : ℝ) := by
    have hlt1 : (N : ℝ≥0) * Real.toNNReal (2 * δ) < arrival poissonCoord 1 ω :=
      ((unitPoissonCount_eq_iff_of_good hω).mp h0).2
    have hlt2 : Real.toNNReal (2 * δ) < τ 1 := (hlt_τ_iff 1 _).mpr hlt1
    have hcoe := NNReal.coe_lt_coe.mpr hlt2
    rwa [Real.coe_toNNReal _ (by positivity)] at hcoe
  have hgap_pair : ∀ i : ℕ, 0 < i → (τ (i + 1) : ℝ) ≤ (T : ℝ) + 2 →
      2 * δ < (τ (i + 1) : ℝ) - (τ i : ℝ) := by
    intro i hi hleT2
    by_contra! hle
    have hτi_pos : 0 < (τ i : ℝ) := by
      have h1 : τ 1 ≤ τ i := div_le_div_of_nonneg_right
        (monotone_arrival poissonCoord ω hi) zero_le
      linarith [NNReal.coe_le_coe.mpr h1]
    have hq_pos : 0 < (τ i : ℝ) / (2 * δ) := div_pos hτi_pos (by positivity)
    let m : ℕ := ⌈(τ i : ℝ) / (2 * δ)⌉₊ - 1
    have hceil_pos : 0 < ⌈(τ i : ℝ) / (2 * δ)⌉₊ := Nat.ceil_pos.mpr hq_pos
    have hm_succ : m + 1 = ⌈(τ i : ℝ) / (2 * δ)⌉₊ := Nat.sub_add_cancel hceil_pos
    have hm_lt_q : (m : ℝ) < (τ i : ℝ) / (2 * δ) := by
      have hlt : m < ⌈(τ i : ℝ) / (2 * δ)⌉₊ := by omega
      exact (Nat.lt_ceil).mp hlt
    have hq_le_ms : (τ i : ℝ) / (2 * δ) ≤ (m : ℝ) + 1 := by
      have := Nat.le_ceil ((τ i : ℝ) / (2 * δ))
      rw [← hm_succ] at this
      exact_mod_cast this
    have hm_lt_bound : m < ⌊((T : ℝ) + 2) / (2 * δ)⌋₊ + 1 := by
      have hτi_le : (τ i : ℝ) ≤ (T : ℝ) + 2 :=
        (NNReal.coe_le_coe.mpr (div_le_div_of_nonneg_right
          (monotone_arrival poissonCoord ω (Nat.le_succ i)) zero_le)).trans hleT2
      have hq_le : (τ i : ℝ) / (2 * δ) ≤ ((T : ℝ) + 2) / (2 * δ) :=
        div_le_div_of_nonneg_right hτi_le (by positivity)
      have hm_le_floor : m ≤ ⌊((T : ℝ) + 2) / (2 * δ)⌋₊ :=
        Nat.le_floor (hm_lt_q.le.trans hq_le)
      omega
    have ha_lt_τi : Real.toNNReal ((m : ℝ) * (2 * δ)) < τ i := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by positivity)]
      exact (lt_div_iff₀ (by positivity)).mp hm_lt_q
    have hτis_le_b : τ (i + 1) ≤ Real.toNNReal (((m : ℝ) + 2) * (2 * δ)) := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
      have h1 : (τ i : ℝ) ≤ ((m : ℝ) + 1) * (2 * δ) := (div_le_iff₀ (by positivity)).mp hq_le_ms
      linarith
    have ha_count_lt : unitPoissonCount ω ((N : ℝ≥0) * Real.toNNReal ((m : ℝ) * (2 * δ))) < i := by
      by_contra! hge
      have h1 : arrival poissonCoord i ω ≤ (N : ℝ≥0) * Real.toNNReal ((m : ℝ) * (2 * δ)) := by
        have hle_arr : arrival poissonCoord i ω ≤
            arrival poissonCoord
              (unitPoissonCount ω ((N : ℝ≥0) * Real.toNNReal ((m : ℝ) * (2 * δ)))) ω :=
          monotone_arrival poissonCoord ω hge
        exact hle_arr.trans ((unitPoissonCount_eq_iff_of_good hω).mp rfl).1
      exact (not_le_of_gt ((hlt_τ_iff i _).mp ha_lt_τi)) h1
    have hb_count_ge : i + 1 ≤
        unitPoissonCount ω ((N : ℝ≥0) * Real.toNNReal (((m : ℕ) + 2 : ℝ) * (2 * δ))) := by
      have h1 : arrival poissonCoord (i + 1) ω ≤
          (N : ℝ≥0) * Real.toNNReal (((m : ℕ) + 2 : ℝ) * (2 * δ)) :=
        (hτ_le_iff (i + 1) _).mp hτis_le_b
      have h2 := (natCast_le_renewalCount_iff (T := poissonCoord) (n := i + 1)).mpr h1
      rw [← renewalArrivalMeasure_Ioc poissonCoord (hω.1 0),
        renewalArrivalMeasure_Ioc_eq_natCast_of_good hω] at h2
      exact_mod_cast h2
    have hbad := hsep ⟨m, hm_lt_bound⟩
    dsimp only at hbad
    omega
  refine le_antisymm ?_ (ProbabilityTheory.SkorokhodSpace.stepModulusAt_nonneg _ _ _)
  refine ProbabilityTheory.SkorokhodSpace.stepModulusAt_le_of_partition le_rfl (k := K)
    (t := fun i : Fin (K + 2) ↦ τ i.1) hτ0 ?_ ?_ ?_
  · have hlt : (T : ℝ≥0) + 1 < τ (K + 1) := (hlt_τ_iff (K + 1) _).mpr hK_spec.2
    exact lt_of_le_of_lt (le_add_right le_rfl) hlt
  · intro j
    simp only [Fin.val_succ, Fin.val_castSucc]
    by_cases hj0 : j.1 = 0
    · simp only [hj0, zero_add, hτ0, NNReal.coe_zero, sub_zero]
      linarith
    · have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero hj0
      by_cases hle : (τ (j.1 + 1) : ℝ) ≤ (T : ℝ) + 2
      · linarith [hgap_pair j.1 hj_pos hle]
      · push Not at hle
        have hj_le_K : j.1 ≤ K := Nat.le_of_lt_succ j.2
        have hτj_le : (τ j.1 : ℝ) ≤ (T : ℝ) + 1 := by
          have h1 : τ j.1 ≤ τ K := div_le_div_of_nonneg_right
            (monotone_arrival poissonCoord ω hj_le_K) zero_le
          have h2 : τ K ≤ (T : ℝ≥0) + 1 := (hτ_le_iff K _).mpr hK_spec.1
          have h3 := NNReal.coe_le_coe.mpr (h1.trans h2)
          simpa using h3
        linarith
  · intro j u v hu1 hu2 hv1 hv2
    have hcu : unitPoissonCount ω ((N : ℝ≥0) * u) = j.1 :=
      (unitPoissonCount_eq_iff_of_good hω).mpr
        ⟨(hτ_le_iff j.1 u).mp hu1, (hlt_τ_iff (j.1 + 1) u).mp hu2⟩
    have hcv : unitPoissonCount ω ((N : ℝ≥0) * v) = j.1 :=
      (unitPoissonCount_eq_iff_of_good hω).mpr
        ⟨(hτ_le_iff j.1 v).mp hv1, (hlt_τ_iff (j.1 + 1) v).mp hv2⟩
    change |(scaledPoissonPathOne N ω) u - (scaledPoissonPathOne N ω) v| ≤ 0
    rw [scaledPoissonPathOne_apply_of_pos hN, scaledPoissonPathOne_apply_of_pos hN,
      unitPoissonPath_apply_of_good hω, unitPoissonPath_apply_of_good hω, hcu, hcv, sub_self,
      abs_zero]

private lemma isOpen_stepModulusAt_lt (T : ℝ≥0) {δ : ℝ} (hδ : 0 ≤ δ) (c : ℝ) :
    IsOpen {x : ProbabilityTheory.SkorokhodSpace ℝ |
      ProbabilityTheory.SkorokhodSpace.stepModulusAt x T δ < c} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  change ProbabilityTheory.SkorokhodSpace.stepModulusAt x T δ < c at hx
  let ε' : ℝ := (ProbabilityTheory.SkorokhodSpace.stepModulusAt x T δ + c) / 2
  have hε'_nonneg : 0 ≤ ε' :=
    div_nonneg (add_nonneg (ProbabilityTheory.SkorokhodSpace.stepModulusAt_nonneg x T δ)
      ((ProbabilityTheory.SkorokhodSpace.stepModulusAt_nonneg x T δ).trans hx.le)) (by norm_num)
  have hx_lt_ε' : ProbabilityTheory.SkorokhodSpace.stepModulusAt x T δ < ε' := by
    dsimp only [ε']; linarith
  have hε'_lt_c : ε' < c := by dsimp only [ε']; linarith
  obtain ⟨k, t, ht0, htT, hgap, hosc⟩ :=
    ProbabilityTheory.SkorokhodSpace.exists_partition_of_stepModulusAt_lt hx_lt_ε'
  have ht_mono : StrictMono t := Fin.strictMono_iff_lt_succ.mpr fun j ↦
    NNReal.coe_lt_coe.mp (sub_pos.mp (hδ.trans_lt (hgap j)))
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty
    fun j : Fin (k + 1) ↦ (t j.succ : ℝ) - (t j.castSucc : ℝ) - δ
  have hm_pos : 0 < m :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ sub_pos.mpr (hgap j)
  let Tx : ℝ≥0 := t (Fin.last (k + 1))
  have hd_pos : 0 < (Tx : ℝ) - (T : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr htT)
  let η : ℝ := min (min (m / 3) (((Tx : ℝ) - (T : ℝ)) / 2)) (min ((c - ε') / 3) (1 / 2))
  have hη_pos : 0 < η := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by linarith) (by norm_num))
  have hη_m : η ≤ m / 3 := (min_le_left _ _).trans (min_le_left _ _)
  have hη_d : η ≤ ((Tx : ℝ) - (T : ℝ)) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hη_c : η ≤ (c - ε') / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have hη_half : η ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hnhds : {y : ProbabilityTheory.SkorokhodSpace ℝ |
      ∃ γ : ProbabilityTheory.SkorokhodSpace.TimeChange,
        ProbabilityTheory.SkorokhodSpace.skorokhodCostAt x y (Tx + 1) γ < η} ∈ 𝓝 x :=
    ProbabilityTheory.SkorokhodSpace.mem_nhds_iff.mpr ⟨Tx + 1, η, hη_pos, Subset.rfl⟩
  refine Filter.mem_of_superset hnhds fun y ⟨γ, hγ⟩ ↦ ?_
  change ProbabilityTheory.SkorokhodSpace.stepModulusAt y T δ < c
  let s : Fin (k + 2) → ℝ≥0 := fun i ↦ γ.symm (t i)
  have hs_le : ∀ i : Fin (k + 2), s i ≤ Tx + 1 := fun i ↦ by
    by_contra! hgt
    have htd : |(γ (Tx + 1) : ℝ) - ((Tx + 1 : ℝ≥0) : ℝ)| < η :=
      ((ProbabilityTheory.SkorokhodSpace.abs_coe_sub_le_timeDistortion γ le_rfl).trans
        (ProbabilityTheory.SkorokhodSpace.timeDistortion_le_skorokhodCostAt
          x y (Tx + 1) γ)).trans_lt hγ
    have hlt_coe := NNReal.coe_lt_coe.mpr
      ((show γ (Tx + 1) < t i by simpa [s] using γ.strictMono hgt).trans_le
        (ht_mono.monotone (Fin.le_last i)))
    rw [NNReal.coe_add, NNReal.coe_one] at htd
    linarith [(abs_lt.mp htd).1]
  have hs_close : ∀ i : Fin (k + 2), |(t i : ℝ) - (s i : ℝ)| < η := fun i ↦ by
    simpa [s] using ((ProbabilityTheory.SkorokhodSpace.abs_coe_sub_le_timeDistortion γ
      (hs_le i)).trans (ProbabilityTheory.SkorokhodSpace.timeDistortion_le_skorokhodCostAt
        x y (Tx + 1) γ)).trans_lt hγ
  have hs0 : s 0 = 0 := by
    simpa [s, ht0] using (OrderIso.map_bot γ.symm : γ.symm ⊥ = ⊥)
  have hsT : T < s (Fin.last (k + 1)) := NNReal.coe_lt_coe.mp (by
    have h1 : |(Tx : ℝ) - (s (Fin.last (k + 1)) : ℝ)| < η := hs_close (Fin.last (k + 1))
    linarith [(abs_lt.mp h1).2])
  have hsgap : ∀ j : Fin (k + 1), δ < (s j.succ : ℝ) - (s j.castSucc : ℝ) := fun j ↦ by
    have hm_j : m ≤ (t j.succ : ℝ) - (t j.castSucc : ℝ) - δ :=
      Finset.inf'_le (fun i : Fin (k + 1) ↦ (t i.succ : ℝ) - (t i.castSucc : ℝ) - δ)
        (Finset.mem_univ j)
    linarith [(abs_lt.mp (hs_close j.succ)).2, (abs_lt.mp (hs_close j.castSucc)).1]
  have hosc_y : ∀ (j : Fin (k + 1)) (u v : ℝ≥0),
      s j.castSucc ≤ u → u < s j.succ → s j.castSucc ≤ v → v < s j.succ →
      |y u - y v| ≤ ε' + 2 * η := fun j u v hu1 hu2 hv1 hv2 ↦ by
    have hclose_val : ∀ z ≤ Tx + 1, |x (γ z) - y z| < η := fun z hz ↦ by
      simpa [Real.dist_eq] using
        ((ProbabilityTheory.SkorokhodSpace.dist_le_distSupAt x y γ hz).trans
          (ProbabilityTheory.SkorokhodSpace.distSupAt_le_skorokhodCostAt
            x y (Tx + 1) γ)).trans_lt hγ
    have hx_osc : |x (γ u) - x (γ v)| < ε' := hosc j (γ u) (γ v)
      (by simpa [s] using γ.monotone hu1) (by simpa [s] using γ.strictMono hu2)
      (by simpa [s] using γ.monotone hv1) (by simpa [s] using γ.strictMono hv2)
    have h1 := hclose_val u (hu2.le.trans (hs_le j.succ))
    have h2 := hclose_val v (hv2.le.trans (hs_le j.succ))
    linarith [abs_sub_le (y u) (x (γ u)) (y v), abs_sub_le (x (γ u)) (x (γ v)) (y v),
      abs_sub_comm (y u) (x (γ u))]
  exact (ProbabilityTheory.SkorokhodSpace.stepModulusAt_le_of_partition
    (by linarith [hε'_nonneg, hη_pos] : 0 ≤ ε' + 2 * η) hs0 hsT hsgap hosc_y).trans_lt
    (by linarith)

private lemma stepModulus_exp_bound_large_N (L : ℝ) (T N : ℕ) {ε c δ B : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (hc : 0 < c) (hB1 : 1 ≤ B) (hN1 : 1 ≤ N)
    (hNε : (4 : ℝ) ≤ (N : ℝ) * ε)
    (hAB : ((T : ℝ) + 1) * (2 * Real.exp 1) / ε ≤ c * B)
    (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (hδA : δ ≤ (ε / (4 * Real.exp 1)) * Real.exp (-(4 / ε) * (L + Real.log B))) :
    scaledPoissonLawOne N
      {y : MonotoneCadlagHalfLine |
        ε ≤ ProbabilityTheory.SkorokhodSpace.stepModulusAt y.toSkorokhod (T : ℝ≥0) δ} ≤
      ENNReal.ofReal (c * Real.exp (-(N : ℝ) * L)) := by
  have hN_pos : 0 < N := hN1
  have hN_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  have hlogB_nn : 0 ≤ Real.log B := Real.log_nonneg hB1
  let A_const : ℝ := ((T : ℝ) + 1) * (2 * Real.exp 1) / ε
  let h : ℝ := 2 * δ
  have hh_pos : 0 < h := by dsimp only [h]; positivity
  have hh_le1 : h ≤ 1 := by dsimp only [h]; linarith
  let m : ℕ := ⌊(T : ℝ) / h⌋₊
  let s : Fin (m + 2) → ℝ≥0 := fun j ↦ (j : ℝ≥0) * Real.toNNReal h
  have hs_coe : ∀ j : Fin (m + 2), (s j : ℝ) = (j : ℝ) * h := fun j ↦ by
    simp [s, Real.coe_toNNReal h hh_pos.le]
  have hsub_grid :
      {y : MonotoneCadlagHalfLine |
        ε ≤ ProbabilityTheory.SkorokhodSpace.stepModulusAt y.toSkorokhod (T : ℝ≥0) δ} ⊆
      ⋃ j : Fin (m + 1), {y : MonotoneCadlagHalfLine | ε / 2 ≤
        y (s j.succ) - y (s j.castSucc)} := by
    intro y hy
    by_contra hnot
    simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_le] at hnot
    have hmod_le : ProbabilityTheory.SkorokhodSpace.stepModulusAt y.toSkorokhod (T : ℝ≥0) δ ≤
        ε / 2 := by
      refine ProbabilityTheory.SkorokhodSpace.stepModulusAt_le_of_partition (by positivity)
        (k := m) (t := s) (by simp [s]) ?_ ?_ ?_
      · rw [← NNReal.coe_lt_coe, hs_coe]
        simp only [Fin.val_last, Nat.cast_add, Nat.cast_one]
        exact (div_lt_iff₀ hh_pos).mp (Nat.lt_floor_add_one ((T : ℝ) / h))
      · intro j
        rw [hs_coe, hs_coe]
        simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
        dsimp only [h]; linarith
      · intro j u v hu1 hu2 hv1 hv2
        have hu_lo : y (s j.castSucc) ≤ y u := y.monotone hu1
        have hu_hi : y u ≤ y (s j.succ) := y.monotone hu2.le
        have hv_lo : y (s j.castSucc) ≤ y v := y.monotone hv1
        have hv_hi : y v ≤ y (s j.succ) := y.monotone hv2.le
        have hdiff : y (s j.succ) - y (s j.castSucc) ≤ ε / 2 := (hnot j).le
        change |y u - y v| ≤ ε / 2
        rw [abs_le]
        exact ⟨by linarith, by linarith⟩
    linarith [show ε ≤
      ProbabilityTheory.SkorokhodSpace.stepModulusAt y.toSkorokhod (T : ℝ≥0) δ from hy]
  let q : ℝ := 2 * Real.exp 1 * h / ε
  have hq_pos : 0 < q := by dsimp only [q]; positivity
  have hq_le_exp : q ≤ Real.exp (-(4 / ε) * (L + Real.log B)) := by
    have h1 : q = 4 * Real.exp 1 * δ / ε := by dsimp only [q, h]; ring
    rw [h1]
    calc 4 * Real.exp 1 * δ / ε
        ≤ 4 * Real.exp 1 *
            ((ε / (4 * Real.exp 1)) * Real.exp (-(4 / ε) * (L + Real.log B))) / ε := by
          gcongr
      _ = Real.exp (-(4 / ε) * (L + Real.log B)) := by
          field_simp [hε.ne', (Real.exp_pos 1).ne']
  have hq_le_one : q ≤ 1 := hq_le_exp.trans (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
      (add_nonneg (by positivity) hlogB_nn)))
  have hlogq_le : Real.log q ≤ -(4 / ε) * (L + Real.log B) :=
    (Real.log_le_log hq_pos hq_le_exp).trans_eq (Real.log_exp _)
  have hlogq_nonpos : Real.log q ≤ 0 := Real.log_nonpos hq_pos.le hq_le_one
  have hratio_ge1 : 1 ≤ (ε / 2) / h := by
    have hq1 : 2 * Real.exp 1 * h ≤ ε := (div_le_one hε).mp hq_le_one
    have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have h2h : h ≤ ε / 2 := by nlinarith
    exact (one_le_div hh_pos).mpr h2h
  let θ : ℝ := Real.log ((ε / 2) / h)
  have hθ_nn : 0 ≤ θ := Real.log_nonneg hratio_ge1
  have hterm : ∀ j : Fin (m + 1),
      scaledPoissonLawOne N {y : MonotoneCadlagHalfLine | ε / 2 ≤
        y (s j.succ) - y (s j.castSucc)} ≤
        ENNReal.ofReal (Real.exp ((N : ℝ) * (ε / 2) * Real.log q)) := fun j ↦ by
    have hsj_le : s j.castSucc ≤ s j.succ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ j.1) zero_le
    have hsj_sub : s j.succ - s j.castSucc = Real.toNNReal h := by
      apply NNReal.coe_injective
      rw [NNReal.coe_sub hsj_le, hs_coe, hs_coe, Real.coe_toNNReal h hh_pos.le]
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      ring
    refine (scaledPoissonLawOne_increment_ge_le hN_pos hsj_le (ε / 2)).trans ?_
    rw [hsj_sub]
    refine (poissonMeasure_ge_le_chernoff _ hθ_nn ((N : ℝ) * (ε / 2))).trans ?_
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hcoe_r : (((N : ℝ≥0) * Real.toNNReal h : ℝ≥0) : ℝ) = (N : ℝ) * h := by
      rw [NNReal.coe_mul, NNReal.coe_natCast, Real.coe_toNNReal h hh_pos.le]
    rw [hcoe_r]
    have hexpθ : Real.exp θ = (ε / 2) / h := Real.exp_log (by positivity)
    rw [hexpθ]
    have hlogq_eq : Real.log q = 1 - θ := by
      have hq_eq : q = Real.exp 1 / ((ε / 2) / h) := by
        dsimp only [q]; field_simp [hε.ne', hh_pos.ne']
      rw [hq_eq, Real.log_div (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
    rw [hlogq_eq]
    have hcancel : (N : ℝ) * h * ((ε / 2) / h - 1) = (N : ℝ) * (ε / 2) - (N : ℝ) * h := by
      field_simp [hh_pos.ne']
    rw [hcancel]
    nlinarith
  have hm1_le : ((m + 1 : ℕ) : ℝ) ≤ ((T : ℝ) + 1) / h := by
    have hm_le : (m : ℝ) ≤ (T : ℝ) / h := Nat.floor_le (by positivity)
    have h1_le : (1 : ℝ) ≤ 1 / h := (one_le_div hh_pos).mpr hh_le1
    push_cast
    rw [add_div]
    linarith
  have hsum_le : ((m + 1 : ℕ) : ℝ) * Real.exp ((N : ℝ) * (ε / 2) * Real.log q) ≤
      c * Real.exp (-(N : ℝ) * L) := by
    have hstep1 : ((T : ℝ) + 1) / h = A_const * Real.exp (-Real.log q) := by
      rw [Real.exp_neg, Real.exp_log hq_pos]
      dsimp only [A_const, q]
      field_simp [hh_pos.ne', hε.ne', (Real.exp_pos 1).ne']
    have hA_le : A_const ≤ c * Real.exp ((N : ℝ) * Real.log B) := by
      have h2 : B = Real.exp (Real.log B) := (Real.exp_log hB_pos).symm
      have h3 : Real.exp (Real.log B) ≤ Real.exp ((N : ℝ) * Real.log B) :=
        Real.exp_le_exp.mpr (by nlinarith)
      calc A_const ≤ c * B := hAB
        _ = c * Real.exp (Real.log B) := congrArg (c * ·) h2
        _ ≤ c * Real.exp ((N : ℝ) * Real.log B) := mul_le_mul_of_nonneg_left h3 hc.le
    have hexp_comb : ((N : ℝ) * (ε / 2) - 1) * Real.log q ≤ (N : ℝ) * (ε / 4) * Real.log q := by
      have hdiff : (N : ℝ) * (ε / 4) ≤ (N : ℝ) * (ε / 2) - 1 := by linarith
      exact mul_le_mul_of_nonpos_right hdiff hlogq_nonpos
    have hrate_comb : (N : ℝ) * Real.log B + (N : ℝ) * (ε / 4) * Real.log q ≤ -(N : ℝ) * L := by
      have h1 : (ε / 4) * Real.log q ≤ -(L + Real.log B) := by
        have := mul_le_mul_of_nonneg_left hlogq_le (show 0 ≤ ε / 4 by positivity)
        have hcancel : (ε / 4) * (-(4 / ε) * (L + Real.log B)) = -(L + Real.log B) := by
          field_simp [hε.ne']
        linarith
      nlinarith
    calc ((m + 1 : ℕ) : ℝ) * Real.exp ((N : ℝ) * (ε / 2) * Real.log q)
        ≤ (((T : ℝ) + 1) / h) * Real.exp ((N : ℝ) * (ε / 2) * Real.log q) :=
          mul_le_mul_of_nonneg_right hm1_le (Real.exp_pos _).le
      _ = A_const * Real.exp (((N : ℝ) * (ε / 2) - 1) * Real.log q) := by
          rw [hstep1, mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ (c * Real.exp ((N : ℝ) * Real.log B)) *
            Real.exp ((N : ℝ) * (ε / 4) * Real.log q) :=
          mul_le_mul hA_le (Real.exp_le_exp.mpr hexp_comb) (Real.exp_pos _).le (by positivity)
      _ = c * Real.exp ((N : ℝ) * Real.log B + (N : ℝ) * (ε / 4) * Real.log q) := by
          rw [mul_assoc, ← Real.exp_add]
      _ ≤ c * Real.exp (-(N : ℝ) * L) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hrate_comb) hc.le
  calc scaledPoissonLawOne N
        {y : MonotoneCadlagHalfLine |
          ε ≤ ProbabilityTheory.SkorokhodSpace.stepModulusAt y.toSkorokhod (T : ℝ≥0) δ}
      ≤ scaledPoissonLawOne N
          (⋃ j : Fin (m + 1),
            {y : MonotoneCadlagHalfLine | ε / 2 ≤ y (s j.succ) - y (s j.castSucc)}) :=
        measure_mono hsub_grid
    _ ≤ ∑ j : Fin (m + 1), scaledPoissonLawOne N
          {y : MonotoneCadlagHalfLine | ε / 2 ≤ y (s j.succ) - y (s j.castSucc)} :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ _j : Fin (m + 1), ENNReal.ofReal (Real.exp ((N : ℝ) * (ε / 2) * Real.log q)) :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ = ENNReal.ofReal (((m + 1 : ℕ) : ℝ) * Real.exp ((N : ℝ) * (ε / 2) * Real.log q)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (c * Real.exp (-(N : ℝ) * L)) := ENNReal.ofReal_le_ofReal hsum_le

private lemma stepModulus_exp_bound_small_N (L : ℝ) (T N₀ N : ℕ) {ε c δ : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (hc : 0 < c) (hN_pos : 0 < N) (hN_le : N ≤ N₀)
    (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (hδB : (2 * (N₀ : ℝ) + 4 * ((T : ℝ) + 3) * (N₀ : ℝ) ^ 2) * δ ≤
      c * Real.exp (-(N₀ : ℝ) * L)) :
    scaledPoissonLawOne N
      {y : MonotoneCadlagHalfLine |
        ε ≤ ProbabilityTheory.SkorokhodSpace.stepModulusAt y.toSkorokhod (T : ℝ≥0) δ} ≤
      ENNReal.ofReal (c * Real.exp (-(N : ℝ) * L)) := by
  have hN_le_N₀ : (N : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN_le
  let Mb : ℕ := ⌊((T : ℝ) + 2) / (2 * δ)⌋₊ + 1
  let bad₀ : Set PoissonChannelOmega :=
    {ω | 1 ≤ unitPoissonCount ω ((N : ℝ≥0) * Real.toNNReal (2 * δ))}
  let badJ : Fin Mb → Set PoissonChannelOmega := fun j ↦
    {ω | 2 ≤ unitPoissonCount ω ((N : ℝ≥0) * Real.toNNReal (((j : ℕ) + 2 : ℝ) * (2 * δ))) -
      unitPoissonCount ω ((N : ℝ≥0) * Real.toNNReal ((j : ℝ) * (2 * δ)))}
  let badAll : Set PoissonChannelOmega :=
    {ω | ¬ isGoodPoissonChannel ω} ∪ bad₀ ∪ ⋃ j : Fin Mb, badJ j
  have hpre_sub : scaledPoissonPathOne N ⁻¹'
      {y : MonotoneCadlagHalfLine |
        ε ≤ ProbabilityTheory.SkorokhodSpace.stepModulusAt y.toSkorokhod (T : ℝ≥0) δ} ⊆
      badAll := by
    intro ω hω
    by_contra hnot
    simp only [badAll, bad₀, badJ, mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists,
      not_le, Classical.not_not] at hnot
    rcases hnot with ⟨⟨hgood, h0lt⟩, hsep⟩
    have h0 : unitPoissonCount ω ((N : ℝ≥0) * Real.toNNReal (2 * δ)) = 0 :=
      Nat.lt_one_iff.mp h0lt
    have hmod0 := stepModulusAt_zero_of_no_close_arrivals hN_pos hδ hδ4 hgood h0 hsep
    have hge : ε ≤ ProbabilityTheory.SkorokhodSpace.stepModulusAt
        (scaledPoissonPathOne N ω).toSkorokhod (T : ℝ≥0) δ := hω
    rw [hmod0] at hge
    linarith
  have hbad_null : poissonChannelMeasure {ω | ¬ isGoodPoissonChannel ω} = 0 :=
    ae_iff.mp ae_isGoodPoissonChannel
  have hbad0_le : poissonChannelMeasure bad₀ ≤ ENNReal.ofReal (2 * (N₀ : ℝ) * δ) := by
    have hlaw0 := hasLaw_unitPoissonCount_sub
      (zero_le : (0 : ℝ≥0) ≤ (N : ℝ≥0) * Real.toNNReal (2 * δ))
    have heq0 : bad₀ =
        (fun ω ↦ unitPoissonCount ω ((N : ℝ≥0) * Real.toNNReal (2 * δ)) -
          unitPoissonCount ω 0) ⁻¹' {k : ℕ | 1 ≤ k} := by
      ext ω; simp [bad₀, unitPoissonCount_zero]
    have hm0 : Measurable (fun ω : PoissonChannelOmega ↦
        unitPoissonCount ω ((N : ℝ≥0) * Real.toNNReal (2 * δ)) - unitPoissonCount ω 0) :=
      (measurable_unitPoissonCount _).sub (measurable_unitPoissonCount 0)
    rw [heq0, ← Measure.map_apply hm0 (MeasurableSet.of_discrete), hlaw0.map_eq, tsub_zero]
    refine (poissonMeasure_ge_one_le _).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [NNReal.coe_mul, NNReal.coe_natCast, Real.coe_toNNReal _ (by positivity)]
    nlinarith
  have hbadJ_le : ∀ j : Fin Mb,
      poissonChannelMeasure (badJ j) ≤ ENNReal.ofReal (8 * (N₀ : ℝ) ^ 2 * δ ^ 2) := fun j ↦ by
    have ha_le : (N : ℝ≥0) * Real.toNNReal ((j : ℝ) * (2 * δ)) ≤
        (N : ℝ≥0) * Real.toNNReal (((j : ℕ) + 2 : ℝ) * (2 * δ)) :=
      mul_le_mul_of_nonneg_left (Real.toNNReal_le_toNNReal (by nlinarith)) zero_le
    have hlawJ := hasLaw_unitPoissonCount_sub ha_le
    have heqJ : badJ j =
        (fun ω ↦ unitPoissonCount ω ((N : ℝ≥0) * Real.toNNReal (((j : ℕ) + 2 : ℝ) * (2 * δ))) -
          unitPoissonCount ω ((N : ℝ≥0) * Real.toNNReal ((j : ℝ) * (2 * δ)))) ⁻¹'
            {k : ℕ | 2 ≤ k} := rfl
    have hmJ : Measurable (fun ω : PoissonChannelOmega ↦
        unitPoissonCount ω ((N : ℝ≥0) * Real.toNNReal (((j : ℕ) + 2 : ℝ) * (2 * δ))) -
          unitPoissonCount ω ((N : ℝ≥0) * Real.toNNReal ((j : ℝ) * (2 * δ)))) :=
      (measurable_unitPoissonCount _).sub (measurable_unitPoissonCount _)
    rw [heqJ, ← Measure.map_apply hmJ (MeasurableSet.of_discrete), hlawJ.map_eq]
    refine (poissonMeasure_ge_two_le _).trans (ENNReal.ofReal_le_ofReal ?_)
    have hsub_coe : (((N : ℝ≥0) * Real.toNNReal (((j : ℕ) + 2 : ℝ) * (2 * δ)) -
        (N : ℝ≥0) * Real.toNNReal ((j : ℝ) * (2 * δ)) : ℝ≥0) : ℝ) = 4 * (N : ℝ) * δ := by
      rw [NNReal.coe_sub ha_le, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_natCast,
        Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
      ring
    rw [hsub_coe]
    have hN_sq : (N : ℝ) ^ 2 ≤ (N₀ : ℝ) ^ 2 := by nlinarith
    calc (4 * (N : ℝ) * δ) ^ 2 / 2 = 8 * (N : ℝ) ^ 2 * δ ^ 2 := by ring
      _ ≤ 8 * (N₀ : ℝ) ^ 2 * δ ^ 2 := by gcongr
  have hMb_le : (Mb : ℝ) ≤ ((T : ℝ) + 3) / (2 * δ) := by
    have hfl : (⌊((T : ℝ) + 2) / (2 * δ)⌋₊ : ℝ) ≤ ((T : ℝ) + 2) / (2 * δ) :=
      Nat.floor_le (by positivity)
    have h1 : (1 : ℝ) ≤ 1 / (2 * δ) := (one_le_div (by positivity)).mpr (by linarith)
    dsimp only [Mb]; push_cast
    rw [show ((T : ℝ) + 3) / (2 * δ) = ((T : ℝ) + 2) / (2 * δ) + 1 / (2 * δ) by ring]
    linarith
  have htotal_real : 2 * (N₀ : ℝ) * δ + (Mb : ℝ) * (8 * (N₀ : ℝ) ^ 2 * δ ^ 2) ≤
      c * Real.exp (-(N : ℝ) * L) := by
    have h1 : (Mb : ℝ) * (8 * (N₀ : ℝ) ^ 2 * δ ^ 2) ≤
        4 * ((T : ℝ) + 3) * (N₀ : ℝ) ^ 2 * δ := by
      calc (Mb : ℝ) * (8 * (N₀ : ℝ) ^ 2 * δ ^ 2)
          ≤ (((T : ℝ) + 3) / (2 * δ)) * (8 * (N₀ : ℝ) ^ 2 * δ ^ 2) :=
            mul_le_mul_of_nonneg_right hMb_le (by positivity)
        _ = 4 * ((T : ℝ) + 3) * (N₀ : ℝ) ^ 2 * δ := by field_simp [hδ.ne']; ring
    have h3 : Real.exp (-(N₀ : ℝ) * L) ≤ Real.exp (-(N : ℝ) * L) :=
      Real.exp_le_exp.mpr (by nlinarith)
    linarith [mul_le_mul_of_nonneg_left h3 hc.le]
  have hmeas_law : scaledPoissonLawOne N
      {y : MonotoneCadlagHalfLine |
        ε ≤ ProbabilityTheory.SkorokhodSpace.stepModulusAt y.toSkorokhod (T : ℝ≥0) δ} ≤
      poissonChannelMeasure badAll := by
    have hset_closed : IsClosed
        {y : MonotoneCadlagHalfLine |
          ε ≤ ProbabilityTheory.SkorokhodSpace.stepModulusAt y.toSkorokhod (T : ℝ≥0) δ} := by
      have heq :
          {y : MonotoneCadlagHalfLine |
            ε ≤ ProbabilityTheory.SkorokhodSpace.stepModulusAt y.toSkorokhod (T : ℝ≥0) δ} =
          MonotoneCadlagHalfLine.toSkorokhod ⁻¹'
            {x : ProbabilityTheory.SkorokhodSpace ℝ |
              ProbabilityTheory.SkorokhodSpace.stepModulusAt x (T : ℝ≥0) δ < ε}ᶜ := by
        ext y; simp [not_lt]
      rw [heq]
      exact (isOpen_stepModulusAt_lt (T : ℝ≥0) hδ.le ε).isClosed_compl.preimage
        MonotoneCadlagHalfLine.isInducing_toSkorokhod.continuous
    rw [scaledPoissonLawOne_def,
      Measure.map_apply (measurable_scaledPoissonPathOne N) hset_closed.measurableSet]
    exact measure_mono hpre_sub
  have hsumJ_le : poissonChannelMeasure (⋃ j : Fin Mb, badJ j) ≤
      ENNReal.ofReal ((Mb : ℝ) * (8 * (N₀ : ℝ) ^ 2 * δ ^ 2)) := by
    calc poissonChannelMeasure (⋃ j : Fin Mb, badJ j)
        ≤ ∑ j : Fin Mb, poissonChannelMeasure (badJ j) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _j : Fin Mb, ENNReal.ofReal (8 * (N₀ : ℝ) ^ 2 * δ ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ hbadJ_le j
      _ = ENNReal.ofReal ((Mb : ℝ) * (8 * (N₀ : ℝ) ^ 2 * δ ^ 2)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  calc scaledPoissonLawOne N
        {y : MonotoneCadlagHalfLine |
          ε ≤ ProbabilityTheory.SkorokhodSpace.stepModulusAt y.toSkorokhod (T : ℝ≥0) δ}
      ≤ poissonChannelMeasure badAll := hmeas_law
    _ ≤ poissonChannelMeasure ({ω | ¬ isGoodPoissonChannel ω} ∪ bad₀) +
          poissonChannelMeasure (⋃ j : Fin Mb, badJ j) :=
        measure_union_le _ _
    _ ≤ (poissonChannelMeasure {ω | ¬ isGoodPoissonChannel ω} + poissonChannelMeasure bad₀) +
          poissonChannelMeasure (⋃ j : Fin Mb, badJ j) :=
        add_le_add (measure_union_le _ _) le_rfl
    _ ≤ (0 + ENNReal.ofReal (2 * (N₀ : ℝ) * δ)) +
          ENNReal.ofReal ((Mb : ℝ) * (8 * (N₀ : ℝ) ^ 2 * δ ^ 2)) := by
        rw [hbad_null]
        exact add_le_add (add_le_add le_rfl hbad0_le) hsumJ_le
    _ = ENNReal.ofReal (2 * (N₀ : ℝ) * δ + (Mb : ℝ) * (8 * (N₀ : ℝ) ^ 2 * δ ^ 2)) := by
        rw [zero_add, ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal (c * Real.exp (-(N : ℝ) * L)) := ENNReal.ofReal_le_ofReal htotal_real

private lemma exists_delta_stepModulus_exp_bound (L : ℝ) (hL : 0 < L) (T k : ℕ) :
    ∃ δ > 0, ∀ N : ℕ, 1 ≤ N →
      scaledPoissonLawOne N
        {y : MonotoneCadlagHalfLine |
          1 / ((k : ℝ) + 1) ≤
            ProbabilityTheory.SkorokhodSpace.stepModulusAt y.toSkorokhod (T : ℝ≥0) δ} ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ (T + 2) * (1 / 2 : ℝ) ^ (k +
          1) * Real.exp (-(N : ℝ) * L)) := by
  let ε : ℝ := 1 / ((k : ℝ) + 1)
  have hε : 0 < ε := by dsimp only [ε]; positivity
  let c : ℝ := (1 / 2 : ℝ) ^ (T + 2) * (1 / 2 : ℝ) ^ (k + 1)
  have hc : 0 < c := by dsimp only [c]; positivity
  let N₀ : ℕ := 4 * (k + 1)
  let A_const : ℝ := ((T : ℝ) + 1) * (2 * Real.exp 1) / ε
  let B : ℝ := max 1 (A_const / c)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hAB : A_const ≤ c * B := by
    have h1 := (div_le_iff₀ hc).mp (le_max_right (1 : ℝ) (A_const / c))
    linarith
  let δ_A : ℝ := (ε / (4 * Real.exp 1)) * Real.exp (-(4 / ε) * (L + Real.log B))
  have hδA_pos : 0 < δ_A := by dsimp only [δ_A]; positivity
  let C_B : ℝ := 2 * (N₀ : ℝ) + 4 * ((T : ℝ) + 3) * (N₀ : ℝ) ^ 2
  have hCB_pos : 0 < C_B := by dsimp only [C_B]; positivity
  let δ_B : ℝ := c * Real.exp (-(N₀ : ℝ) * L) / C_B
  have hδB_pos : 0 < δ_B := by dsimp only [δ_B]; positivity
  let δ : ℝ := min (1 / 4) (min δ_A δ_B)
  have hδ : 0 < δ := lt_min (by norm_num) (lt_min hδA_pos hδB_pos)
  have hδ4 : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_le_A : δ ≤ δ_A := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le_B : δ ≤ δ_B := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, hδ, fun N hN1 ↦ ?_⟩
  by_cases hcase : N₀ ≤ N
  · have hNε : (4 : ℝ) ≤ (N : ℝ) * ε := by
      have h1 : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hcase
      have h2 : (N₀ : ℝ) * ε = 4 := by dsimp only [N₀, ε]; push_cast; field_simp
      nlinarith
    exact stepModulus_exp_bound_large_N L T N hL hε hc hB1 hN1 hNε hAB hδ hδ4 hδ_le_A
  · push Not at hcase
    have hCB_mul : C_B * δ ≤ c * Real.exp (-(N₀ : ℝ) * L) := by
      calc C_B * δ ≤ C_B * δ_B := mul_le_mul_of_nonneg_left hδ_le_B hCB_pos.le
        _ = c * Real.exp (-(N₀ : ℝ) * L) := by dsimp only [δ_B]; field_simp [hCB_pos.ne']
    exact stepModulus_exp_bound_small_N L T N₀ N hL hε hc hN1 hcase.le hδ hδ4 hCB_mul

/-- **Exponential tightness of a single rescaled unit-rate Poisson process** on
`MonotoneCadlagHalfLine` at speed $N^{-1}$. -/
theorem isExponentiallyTight_scaledPoissonLawOne :
    IsExponentiallyTight atTop (fun N : ℕ ↦ invSpeedReal (N : ℝ)) scaledPoissonLawOne := by
  rw [isExponentiallyTight_def]
  intro M
  let L : ℝ := (M : ℝ) + 1
  have hL : 0 < L := by dsimp only [L]; linarith [M.coe_nonneg]
  let R : ℕ → ℝ := fun T ↦ (T : ℝ) * (Real.exp 1 - 1) + L + ((T : ℝ) + 2) * Real.log 2
  choose δ hδ_pos hδ_bound using fun T k : ℕ ↦ exists_delta_stepModulus_exp_bound L hL T k
  let A_sup : Set MonotoneCadlagHalfLine :=
    ⋂ T : ℕ, {y : MonotoneCadlagHalfLine | y (T : ℝ≥0) ≤ R T}
  let A_mod : Set MonotoneCadlagHalfLine :=
    ⋂ T : ℕ, ⋂ k : ℕ, {y : MonotoneCadlagHalfLine |
      ProbabilityTheory.SkorokhodSpace.stepModulusAt y.toSkorokhod (T : ℝ≥0) (δ T k) <
        1 / ((k : ℝ) + 1)}
  let A : Set MonotoneCadlagHalfLine := A_sup ∩ A_mod
  have hK : IsCompact (closure A) := by
    refine isCompact_closure_monotoneCadlagHalfLine (fun T ↦ ⟨R T, fun y hy ↦ ?_⟩)
      (fun T k ↦ ⟨δ T k, hδ_pos T k, fun y hy ↦ ?_⟩)
    · exact mem_iInter.mp hy.1 T
    · exact mem_iInter.mp (mem_iInter.mp hy.2 T) k
  refine ⟨closure A, hK, ?_⟩
  have hsup_bound : ∀ (N : ℕ) (T : ℕ), 1 ≤ N →
      scaledPoissonLawOne N {y : MonotoneCadlagHalfLine | R T < y (T : ℝ≥0)} ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ (T + 2) * Real.exp (-(N : ℝ) * L)) := fun N T hN1 ↦ by
    have hN_pos : 0 < N := hN1
    have hsub : {y : MonotoneCadlagHalfLine | R T < y (T : ℝ≥0)} ⊆
        {y : MonotoneCadlagHalfLine | R T ≤ y (T : ℝ≥0) - y 0} := fun y hy ↦ by
      simp only [mem_ofPred_eq, MonotoneCadlagHalfLine.map_zero, sub_zero] at hy ⊢
      exact hy.le
    refine (measure_mono hsub).trans ?_
    refine (scaledPoissonLawOne_increment_ge_le hN_pos zero_le (R T)).trans ?_
    rw [tsub_zero]
    refine (poissonMeasure_ge_le_chernoff _ zero_le_one ((N : ℝ) * R T)).trans ?_
    refine ENNReal.ofReal_le_ofReal ?_
    have hpow : (1 / 2 : ℝ) ^ (T + 2) = Real.exp (-((T : ℝ) + 2) * Real.log 2) := by
      rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
        rw [Real.exp_neg, Real.exp_log two_pos, one_div]]
      rw [← Real.exp_nat_mul]
      congr 1; push_cast; ring
    rw [hpow, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hcoe : (((N : ℝ≥0) * (T : ℝ≥0) : ℝ≥0) : ℝ) = (N : ℝ) * (T : ℝ) := by push_cast; rfl
    rw [hcoe]
    have hN_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have hlog2 : 0 ≤ ((T : ℝ) + 2) * Real.log 2 :=
      mul_nonneg (by positivity) (Real.log_nonneg one_le_two)
    dsimp only [R]
    nlinarith
  have hgeom_T : ∑' T : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (T + 2)) = ENNReal.ofReal (1 / 2) := by
    have hterm : ∀ T : ℕ, (1 / 2 : ℝ) ^ (T + 2) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ T := fun T ↦ by
      rw [pow_add]; ring
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun T ↦ by positivity)
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _),
      tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hgeom_k : ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) = 1 := by
    have hterm : ∀ k : ℕ, (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := fun k ↦ by
      rw [pow_succ, mul_comm]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity)
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _),
      tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have htail : ∀ᶠ N : ℕ in atTop,
      ((invSpeedReal (N : ℝ) : ℝ) : EReal) * ENNReal.log (scaledPoissonLawOne N (closure A)ᶜ) ≤
        ((-L : ℝ) : EReal) := by
    filter_upwards [eventually_ge_atTop 1] with N hN1
    have hcompl : (closure A)ᶜ ⊆
        (⋃ T : ℕ, {y : MonotoneCadlagHalfLine | R T < y (T : ℝ≥0)}) ∪
        (⋃ T : ℕ, ⋃ k : ℕ, {y : MonotoneCadlagHalfLine |
          1 / ((k : ℝ) + 1) ≤
            ProbabilityTheory.SkorokhodSpace.stepModulusAt y.toSkorokhod (T : ℝ≥0) (δ T k)}) := by
      intro y hy
      have hyA : y ∉ A := fun h ↦ hy (subset_closure h)
      simp only [A, A_sup, A_mod, mem_inter_iff, mem_iInter, mem_ofPred_eq, not_and_or,
        not_forall, not_le, not_lt] at hyA
      rcases hyA with ⟨T, hT⟩ | ⟨T, k, hTk⟩
      · exact Or.inl (mem_iUnion.mpr ⟨T, hT⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨T, mem_iUnion.mpr ⟨k, hTk⟩⟩)
    have hsum1 : scaledPoissonLawOne N (⋃ T : ℕ, {y : MonotoneCadlagHalfLine | R T < y (T : ℝ≥0)}) ≤
        ENNReal.ofReal (1 / 2) * ENNReal.ofReal (Real.exp (-(N : ℝ) * L)) := by
      calc scaledPoissonLawOne N (⋃ T : ℕ, {y : MonotoneCadlagHalfLine | R T < y (T : ℝ≥0)})
          ≤ ∑' T : ℕ, scaledPoissonLawOne N {y : MonotoneCadlagHalfLine | R T < y (T : ℝ≥0)} :=
            measure_iUnion_le _
        _ ≤ ∑' T : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (T + 2) * Real.exp (-(N : ℝ) * L)) :=
            tsum_le_tsum fun T ↦ hsup_bound N T hN1
        _ = (∑' T : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (T + 2))) *
              ENNReal.ofReal (Real.exp (-(N : ℝ) * L)) := by
            simp_rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (1 / 2) ^ (_ + 2))]
            rw [ENNReal.tsum_mul_right]
        _ = ENNReal.ofReal (1 / 2) * ENNReal.ofReal (Real.exp (-(N : ℝ) * L)) := by rw [hgeom_T]
    have hsum2 : scaledPoissonLawOne N
        (⋃ T : ℕ, ⋃ k : ℕ, {y : MonotoneCadlagHalfLine |
          1 / ((k : ℝ) + 1) ≤
            ProbabilityTheory.SkorokhodSpace.stepModulusAt y.toSkorokhod (T : ℝ≥0) (δ T k)}) ≤
        ENNReal.ofReal (1 / 2) * ENNReal.ofReal (Real.exp (-(N : ℝ) * L)) := by
      calc scaledPoissonLawOne N
            (⋃ T : ℕ, ⋃ k : ℕ, {y : MonotoneCadlagHalfLine |
              1 / ((k : ℝ) + 1) ≤
                ProbabilityTheory.SkorokhodSpace.stepModulusAt y.toSkorokhod (T : ℝ≥0) (δ T k)})
          ≤ ∑' T : ℕ, scaledPoissonLawOne N
              (⋃ k : ℕ, {y : MonotoneCadlagHalfLine |
                1 / ((k : ℝ) + 1) ≤
                  ProbabilityTheory.SkorokhodSpace.stepModulusAt y.toSkorokhod (T : ℝ≥0) (δ T k)})
                    :=
            measure_iUnion_le _
        _ ≤ ∑' T : ℕ, ∑' k : ℕ, scaledPoissonLawOne N
              {y : MonotoneCadlagHalfLine |
                1 / ((k : ℝ) + 1) ≤
                  ProbabilityTheory.SkorokhodSpace.stepModulusAt y.toSkorokhod (T : ℝ≥0) (δ T k)} :=
            tsum_le_tsum fun T ↦ measure_iUnion_le _
        _ ≤ ∑' T : ℕ, ∑' k : ℕ,
              ENNReal.ofReal ((1 / 2 : ℝ) ^ (T + 2) * (1 / 2 : ℝ) ^ (k + 1) *
                Real.exp (-(N : ℝ) * L)) :=
            tsum_le_tsum fun T ↦ tsum_le_tsum fun k ↦ hδ_bound T k N hN1
        _ = ∑' T : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (T + 2)) *
              ((∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1))) *
                ENNReal.ofReal (Real.exp (-(N : ℝ) * L))) := by
            refine tsum_congr fun T ↦ ?_
            have hfac : ∀ k : ℕ,
                ENNReal.ofReal ((1 / 2 : ℝ) ^ (T + 2) * (1 / 2 : ℝ) ^ (k + 1) *
                  Real.exp (-(N : ℝ) * L)) =
                ENNReal.ofReal ((1 / 2 : ℝ) ^ (T + 2)) *
                  (ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) *
                    ENNReal.ofReal (Real.exp (-(N : ℝ) * L))) := fun k ↦ by
              rw [mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
            simp_rw [hfac, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
        _ = ENNReal.ofReal (1 / 2) * ENNReal.ofReal (Real.exp (-(N : ℝ) * L)) := by
            rw [hgeom_k, one_mul, ENNReal.tsum_mul_right, hgeom_T]
    have hmeas_le : scaledPoissonLawOne N (closure A)ᶜ ≤
        ENNReal.ofReal (Real.exp (-(N : ℝ) * L)) := by
      calc scaledPoissonLawOne N (closure A)ᶜ
          ≤ scaledPoissonLawOne N
              ((⋃ T : ℕ, {y : MonotoneCadlagHalfLine | R T < y (T : ℝ≥0)}) ∪
              (⋃ T : ℕ, ⋃ k : ℕ, {y : MonotoneCadlagHalfLine |
                1 / ((k : ℝ) + 1) ≤
                  ProbabilityTheory.SkorokhodSpace.stepModulusAt y.toSkorokhod (T : ℝ≥0) (δ T k)}))
                    :=
            measure_mono hcompl
        _ ≤ scaledPoissonLawOne N (⋃ T : ℕ, {y : MonotoneCadlagHalfLine | R T < y (T : ℝ≥0)}) +
              scaledPoissonLawOne N
                (⋃ T : ℕ, ⋃ k : ℕ, {y : MonotoneCadlagHalfLine |
                  1 / ((k : ℝ) + 1) ≤
                    ProbabilityTheory.SkorokhodSpace.stepModulusAt
                      y.toSkorokhod (T : ℝ≥0) (δ T k)}) :=
            measure_union_le _ _
        _ ≤ ENNReal.ofReal (1 / 2) * ENNReal.ofReal (Real.exp (-(N : ℝ) * L)) +
              ENNReal.ofReal (1 / 2) * ENNReal.ofReal (Real.exp (-(N : ℝ) * L)) :=
            add_le_add hsum1 hsum2
        _ = (ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2)) *
              ENNReal.ofReal (Real.exp (-(N : ℝ) * L)) := (add_mul _ _ _).symm
        _ = ENNReal.ofReal (Real.exp (-(N : ℝ) * L)) := by
            rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
            norm_num
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    rw [invSpeedReal_mul_log_eq_of_pos hN_pos]
    have hlog := ENNReal.log_monotone hmeas_le
    rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp] at hlog
    refine (mul_le_mul_of_nonneg_left hlog (EReal.coe_nonneg.mpr (by positivity))).trans_eq ?_
    rw [← EReal.coe_mul]
    congr 1
    field_simp [hN_pos.ne']
  refine (limsup_le_of_le (by isBoundedDefault) htail).trans_lt ?_
  rw [← EReal.coe_neg, EReal.coe_lt_coe_iff]
  dsimp only [L]
  linarith

/-- Each coordinate marginal of `scaledPoissonLaw M N` equals `scaledPoissonLawOne N`. -/
theorem scaledPoissonLaw_map_eval (M N : ℕ) (α : Fin M) :
    (scaledPoissonLaw M N).map (Function.eval α) = scaledPoissonLawOne N := by
  rw [scaledPoissonLaw_def, scaledPoissonLawOne_def, poissonProductMeasure_def,
    Measure.map_map (measurable_pi_apply α) (measurable_scaledPoissonPath M N)]
  have hcomp : Function.eval α ∘ scaledPoissonPath M N =
      scaledPoissonPathOne N ∘ Function.eval α := rfl
  rw [hcomp, ← Measure.map_map (measurable_scaledPoissonPathOne N) (measurable_pi_apply α),
    (measurePreserving_eval (fun _ : Fin M ↦ poissonChannelMeasure) α).map_eq]

/-- **Exponential tightness of $M$ independent rescaled unit-rate Poisson processes** on
`Fin M → MonotoneCadlagHalfLine` at speed $N^{-1}$. -/
theorem isExponentiallyTight_scaledPoissonLaw (M : ℕ) :
    IsExponentiallyTight atTop (fun N : ℕ ↦ invSpeedReal (N : ℝ)) (scaledPoissonLaw M) := by
  refine isExponentiallyTight_pi_finite
    tendsto_invSpeedReal_nat_zero eventually_invSpeedReal_nat_pos fun α ↦ ?_
  simp_rw [scaledPoissonLaw_map_eval M _ α]
  exact isExponentiallyTight_scaledPoissonLawOne

end Papers.arxiv_2406_12493
