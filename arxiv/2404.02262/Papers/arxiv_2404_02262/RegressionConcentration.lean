module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ghurumuruhan Ganesan, "Classification and Regression Error Bounds for Inhomogenous Data With
Applications to Wireless Networks", arXiv:2404.02262 (v1), https://arxiv.org/abs/2404.02262.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2404_02262.RegressionBounds

/-!
# Local Ball Concentration and Pointwise $L^2$ Regression Error Bounds (`arXiv:2404.02262v1`)

Multiplicative Chernoff deviation bounds for local ball counts and observation sums, uniform
Cesàro convergence of local observation sums, deterministic sandwich error bounds on the joint
concentration event, and exponential/uniform $L^2$ error bounds for the $k$-NN regressor from
Section 2 (Equations (2.5)–(2.11)) of Ghurumuruhan Ganesan, *Classification and Regression Error
Bounds for Inhomogenous Data With Applications to Wireless Networks* (`arXiv:2404.02262v1`).

## Main declarations

- `measureReal_abs_knnBallCount_sub_ge_le_two_mul_exp`,
  `eventually_measureReal_abs_knnBallCount_sub_ge_le_two_mul_exp`: ball-count Chernoff bounds.
- `tendstoUniformlyOn_knnExpectedBallObsSum_div_sub`: uniform convergence `𝔼[Z_{est}] / k → h`.
- `knnTotalGoodEvent`, `abs_knnUniversalRegressor_sub_le_of_mem_knnTotalGoodEvent`,
  `eventually_measureReal_abs_knnBallObsSum_sub_ge_le_exp`,
  `eventually_measureReal_knnTotalGoodEvent_ge`,
  `eventually_measureReal_abs_knnUniversalRegressor_sub_ge_le_exp`,
  `eventually_regPointwiseMSE_knnUniversalRegressor_le_exp`, `ae_sq_knnUniversalRegressor_sub_le`,
  `integrable_sq_knnUniversalRegressor_sub`, `regPointwiseMSE_knnUniversalRegressor_le`.
- `tendstoUniformlyOn_regPointwiseMSE_knnUniversalRegressor_of_le`,
  `tendstoUniformlyOn_regPointwiseMSE_knnUniversalRegressor_regGoodSet`,
  `tendstoUniformlyOn_regPointwiseMSE_knnUniversalRegressor_regJointGoodSet`.

## Source correspondence (`main.tex`, `arXiv:2404.02262v1`)

- `\label{nx_dev}`: `measureReal_abs_knnBallCount_sub_ge_le_two_mul_exp`,
  `eventually_measureReal_abs_knnBallCount_sub_ge_le_two_mul_exp`.
- `\label{k_y_conv}`: `tendstoUniformlyOn_knnExpectedBallObsSum_div_sub`.
- `\label{ny_est_dev}`: `eventually_measureReal_abs_knnBallObsSum_sub_ge_le_exp`.
- `\label{e_tot_est}`: `knnTotalGoodEvent`, `eventually_measureReal_knnTotalGoodEvent_ge`.
- `\label{knn_bound_ax}`: `abs_knnUniversalRegressor_sub_le_of_mem_knnTotalGoodEvent`,
  `eventually_measureReal_abs_knnUniversalRegressor_sub_ge_le_exp`.
- `\label{knn_bound}`: `eventually_regPointwiseMSE_knnUniversalRegressor_le_exp`,
  `regPointwiseMSE_knnUniversalRegressor_le`,
  `tendstoUniformlyOn_regPointwiseMSE_knnUniversalRegressor_regGoodSet`,
  `tendstoUniformlyOn_regPointwiseMSE_knnUniversalRegressor_regJointGoodSet`.

## Formalization notes

- Eq. (2.5) (`\label{nx_dev}`) omits the two-sided Chernoff prefactor `2` before
  `exp (-k * ε ^ 2 / 8)`; restored in `measureReal_abs_knnBallCount_sub_ge_le_two_mul_exp` (see
  `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2404_02262

open Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

local notation "Euc " d:max => EuclideanSpace ℝ (Fin d)

/-! ### Local ball concentration and uniform $L^2$ error bounds -/

section ConcentrationAndMSEBounds

private lemma measurable_ballIndicator_fst {d : ℕ} (r : ℝ) (x : Euc d) :
    Measurable (fun p : Euc d × ℝ ↦ (closedBall x r).indicator (fun _ ↦ (1 : ℝ)) p.1) :=
  (measurable_const.indicator measurableSet_closedBall).comp measurable_fst

private lemma measurable_ballIndicator_snd {d : ℕ} (r : ℝ) (x : Euc d) :
    Measurable (fun p : Euc d × ℝ ↦ (closedBall x r).indicator (fun _ ↦ p.2) p.1) := by
  have heq : (fun p : Euc d × ℝ ↦ (closedBall x r).indicator (fun _ ↦ p.2) p.1) =
      fun p ↦ (closedBall x r).indicator (fun _ ↦ (1 : ℝ)) p.1 * p.2 := by
    ext p; by_cases hp : p.1 ∈ closedBall x r <;> simp [hp]
  rw [heq]; exact (measurable_ballIndicator_fst r x).mul measurable_snd

private lemma ballIndicator_fst_mem_Icc {d : ℕ} (r : ℝ) (x : Euc d) (p : Euc d × ℝ) :
    (closedBall x r).indicator (fun _ ↦ (1 : ℝ)) p.1 ∈ Icc (0 : ℝ) 1 := by
  by_cases hp : p.1 ∈ closedBall x r <;> simp [hp]

private lemma measurable_knnBallCount_cast {d n : ℕ} (r : ℝ) (x : Euc d) :
    Measurable (fun s : Fin n → Euc d × ℝ ↦ (knnBallCount r (fun j ↦ (s j).1) x : ℝ)) := by
  simp_rw [knnBallCount_cast_eq_sum_indicator]
  exact Finset.measurable_sum _ fun i _ ↦
    (measurable_ballIndicator_fst r x).comp (continuous_apply i).measurable

private lemma measurable_knnBallObsSum {d n : ℕ} (r : ℝ) (x : Euc d) :
    Measurable (fun s : Fin n → Euc d × ℝ ↦ knnBallObsSum r s x) := by
  simp_rw [knnBallObsSum_eq_sum_indicator]
  exact Finset.measurable_sum _ fun i _ ↦
    (measurable_ballIndicator_snd r x).comp (continuous_apply i).measurable

private lemma knnExpectedBallCount_nonneg {d : ℕ} {f : ℕ → Euc d → ℝ}
    (hf : ∀ i, IsProbDensityOn volume (f i)) (n : ℕ) (r : ℝ) (x : Euc d) :
    0 ≤ knnExpectedBallCount f n r x := by
  rw [knnExpectedBallCount_apply]
  exact Finset.sum_nonneg fun j _ ↦
    setIntegral_nonneg measurableSet_closedBall fun y _ ↦ (hf j).nonneg y

private lemma measureReal_abs_sum_sub_ge_le_two_mul_exp_of_upper {d n : ℕ}
    {P : Measure (Fin n → Euc d × ℝ)} {W : Fin n → (Fin n → Euc d × ℝ) → ℝ}
    (hW_ind : iIndepFun W P) (hW_m : ∀ i ∈ (Finset.univ : Finset (Fin n)), AEMeasurable (W i) P)
    (hW_01 : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ᵐ s ∂P, W i s ∈ Icc (0 : ℝ) 1)
    {a K : ℝ} (ha : 0 ≤ a) (hθ_pos : 0 < ∑ i : Fin n, ∫ s, W i s ∂P)
    (ha_le : a ≤ ∑ i : Fin n, ∫ s, W i s ∂P) (hθ_le : ∑ i : Fin n, ∫ s, W i s ∂P ≤ K) :
    P.real {s | a ≤ |(∑ i : Fin n, W i s) - ∑ i : Fin n, ∫ ω, W i ω ∂P|} ≤
      2 * Real.exp (-(a ^ 2 / (4 * K))) := by
  set θ : ℝ := ∑ i : Fin n, ∫ s, W i s ∂P
  have hch := measureReal_abs_sum_sub_ge_le_two_mul_exp_of_iIndepFun hW_ind hW_m hW_01
    ⟨div_nonneg ha hθ_pos.le, (div_le_one hθ_pos).mpr ha_le⟩
  rw [div_mul_cancel₀ _ hθ_pos.ne'] at hch
  refine hch.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
  have h1 : (a / θ) ^ 2 / 4 * θ = a ^ 2 / (4 * θ) := by field_simp [hθ_pos.ne']
  rw [neg_mul, h1, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (sq_nonneg a) (by positivity) (by linarith)

/-- **Two-sided Chernoff deviation bound for `knnBallCount` at finite sample size**. -/
theorem measureReal_abs_knnBallCount_sub_ge_le_two_mul_exp {d : ℕ} {f : ℕ → Euc d → ℝ}
    {h : Euc d → ℝ} {ν : ℕ → Measure ℝ} (hf : ∀ i, IsProbDensityOn volume (f i))
    (hh : Measurable h) (hν : ∀ i, IsProbabilityMeasure (ν i)) {k n : ℕ} {r ε : ℝ} {x : Euc d}
    (hk : 0 < k) (hε : ε ∈ Icc (0 : ℝ) (1 / 2))
    (hmean : |knnExpectedBallCount f n r x / (k : ℝ) - 1| ≤ ε) :
    (regTrainMeasure f h ν n).real
        {smp | 2 * ε * (k : ℝ) ≤ |(knnBallCount r (fun j ↦ (smp j).1) x : ℝ) - (k : ℝ)|} ≤
      2 * Real.exp (-(k : ℝ) * ε ^ 2 / 8) := by
  let P := regTrainMeasure f h ν n
  have : IsProbabilityMeasure P := isProbabilityMeasure_regTrainMeasure hf hh hν n
  have hk_real : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  let θ : ℝ := knnExpectedBallCount f n r x
  have hθ_diff : |θ - (k : ℝ)| ≤ ε * (k : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hmean hk_real.le
    have hid : (θ / (k : ℝ) - 1) * (k : ℝ) = θ - (k : ℝ) := by field_simp [hk_real.ne']
    rwa [← hid, abs_mul, abs_of_pos hk_real]
  have hθ_low : (k : ℝ) / 2 ≤ θ := by nlinarith [hε.2, hk_real, (abs_sub_le_iff.mp hθ_diff).2]
  have hθ_high : θ ≤ 2 * (k : ℝ) := by nlinarith [hε.2, hk_real, (abs_sub_le_iff.mp hθ_diff).1]
  let Z : Fin n → (Fin n → Euc d × ℝ) → ℝ :=
    fun i smp ↦ (closedBall x r).indicator (fun _ ↦ (1 : ℝ)) (smp i).1
  have hZ_ind : iIndepFun Z P := by
    have : ∀ j : Fin n, IsProbabilityMeasure (regStepLaw (f j) h (ν j)) := fun j ↦ by
      have := hν j; exact isProbabilityMeasure_regStepLaw (hf j) hh
    dsimp [P]; rw [regTrainMeasure_def]
    exact iIndepFun_pi fun _ ↦ (measurable_ballIndicator_fst r x).aemeasurable
  have hZ_m : ∀ i ∈ (Finset.univ : Finset (Fin n)), AEMeasurable (Z i) P := fun i _ ↦
    ((measurable_ballIndicator_fst r x).comp (continuous_apply i).measurable).aemeasurable
  have hZ_01 : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ᵐ s ∂P, Z i s ∈ Icc (0 : ℝ) 1 :=
    fun i _ ↦ ae_of_all _ fun s ↦ ballIndicator_fst_mem_Icc r x (s i)
  have hZ_mean : (∑ i : Fin n, ∫ s, Z i s ∂P) = θ := by
    rw [← integral_finsetSum _ fun i hi ↦
      (memLp_of_bounded (hZ_01 i hi) (hZ_m i hi).aestronglyMeasurable 2).integrable one_le_two,
      show (fun s ↦ ∑ i : Fin n, Z i s) = fun s ↦ (knnBallCount r (fun j ↦ (s j).1) x : ℝ) from
        funext fun s ↦ (knnBallCount_cast_eq_sum_indicator r (fun j ↦ (s j).1) x).symm]
    exact integral_knnBallCount_regTrainMeasure hf hh hν n r x
  have hsub : {s : Fin n → Euc d × ℝ |
      2 * ε * (k : ℝ) ≤ |(knnBallCount r (fun j ↦ (s j).1) x : ℝ) - (k : ℝ)|} ⊆
      {s | ε * (k : ℝ) ≤ |(∑ i : Fin n, Z i s) - ∑ i : Fin n, ∫ ω, Z i ω ∂P|} := fun s hs ↦ by
    simp only [mem_ofPred_eq, hZ_mean] at hs ⊢
    rw [← knnBallCount_cast_eq_sum_indicator r (fun j ↦ (s j).1) x]
    linarith [abs_sub_le (knnBallCount r (fun j ↦ (s j).1) x : ℝ) θ (k : ℝ)]
  have hch := measureReal_abs_sum_sub_ge_le_two_mul_exp_of_upper hZ_ind hZ_m hZ_01
    (mul_nonneg hε.1 hk_real.le) (hZ_mean.symm ▸ lt_of_lt_of_le (half_pos hk_real) hθ_low)
    (hZ_mean.symm ▸ by nlinarith [hε.2, hk_real, hθ_low]) (hZ_mean.symm ▸ hθ_high)
  refine (measureReal_mono (μ := P) hsub).trans (hch.trans_eq ?_)
  congr 2; field_simp [hk_real.ne']; ring

/-- **Asymptotic uniform Chernoff bound for `knnBallCount`**. -/
theorem eventually_measureReal_abs_knnBallCount_sub_ge_le_two_mul_exp {d : ℕ} (hd : 0 < d)
    {f : ℕ → Euc d → ℝ} {fLim h : Euc d → ℝ} {ν : ℕ → Measure ℝ} {k : ℕ → ℕ}
    (hf : ∀ i, IsProbDensityOn volume (f i)) (hfLim_uc : UniformContinuous fLim)
    (h_cesaro : HasUniformCesaroConvergence f fLim) (hh : Measurable h)
    (hν : ∀ i, IsProbabilityMeasure (ν i)) (hk_pos : ∀ᶠ n in atTop, 0 < k n)
    (hk_ratio : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    {c₁ ε : ℝ} (hc₁ : 0 < c₁) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∀ᶠ n in atTop, ∀ x ∈ {x | c₁ ≤ fLim x},
      (regTrainMeasure f h ν n).real {smp | 2 * ε * (k n : ℝ) ≤
        |(knnBallCount (knnTheoreticalRadius (k n) n fLim x) (fun j ↦ (smp j).1) x : ℝ) -
          (k n : ℝ)|} ≤ 2 * Real.exp (-(k n : ℝ) * ε ^ 2 / 8) := by
  have hk_conv := tendstoUniformlyOn_knnExpectedBallCount_div_sub_one
    hd hf hfLim_uc h_cesaro hk_pos hk_ratio hc₁
  filter_upwards [(tendstoUniformlyOn_iff.mp hk_conv) ε hε0, hk_pos] with n hn_mean hn_k x hx
  have hlt := hn_mean x hx; rw [Real.dist_eq, abs_sub_comm] at hlt
  exact measureReal_abs_knnBallCount_sub_ge_le_two_mul_exp hf hh hν hn_k ⟨hε0.le, hε1⟩ hlt.le

/-- **Uniform convergence `𝔼[Z_{est}(x)] / k → h(x)` on `{x | c₁ ≤ fLim x}`**. -/
theorem tendstoUniformlyOn_knnExpectedBallObsSum_div_sub {d : ℕ} (hd : 0 < d)
    {f : ℕ → Euc d → ℝ} {fLim h : Euc d → ℝ} {k : ℕ → ℕ} {M : ℝ}
    (hf : ∀ i, IsProbDensityOn volume (f i)) (hfLim_uc : UniformContinuous fLim)
    (h_cesaro : HasUniformCesaroConvergence f fLim) (hh_uc : UniformContinuous h)
    (hM : ∀ x, |h x| ≤ M) (hk_pos : ∀ᶠ n in atTop, 0 < k n)
    (hk_ratio : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0)) {c₁ : ℝ} (hc₁ : 0 < c₁) :
    TendstoUniformlyOn (fun n x ↦
      knnExpectedBallObsSum f h n (knnTheoreticalRadius (k n) n fLim x) x / (k n : ℝ))
      h atTop {x | c₁ ≤ fLim x} := by
  rw [tendstoUniformlyOn_iff]; intro ε hε
  have hM_nn : 0 ≤ M := (abs_nonneg (h 0)).trans (hM 0)
  obtain ⟨δ, hδ_pos, hδ_uc⟩ := Metric.uniformContinuous_iff.mp hh_uc (ε / 4) (by positivity)
  have hrad_lt := (tendsto_order.mp (tendsto_knnTheoreticalRadius_upper_zero hd hk_ratio c₁)).2
    δ hδ_pos
  have hk_conv := tendstoUniformlyOn_knnExpectedBallCount_div_sub_one
    hd hf hfLim_uc h_cesaro hk_pos hk_ratio hc₁
  filter_upwards [(tendstoUniformlyOn_iff.mp hk_conv) (min 1 (ε / (3 * (M + 1))))
    (lt_min zero_lt_one (by positivity)), hrad_lt, hk_pos] with n hn_kconv hn_rad hn_k x hx
  let r : ℝ := knnTheoreticalRadius (k n) n fLim x
  let B := closedBall x r
  let N := knnExpectedBallCount f n r x
  let Z := knnExpectedBallObsSum f h n r x
  have hr_lt_δ : r < δ := (knnTheoreticalRadius_le_of_le (k n) n hc₁ hx).trans_lt hn_rad
  have hk_real : (0 : ℝ) < (k n : ℝ) := Nat.cast_pos.mpr hn_k
  have hh_meas : Measurable h := hh_uc.continuous.measurable
  have hdiff_bound : |Z - h x * N| ≤ (ε / 4) * N := by
    have hdiff_sum : Z - h x * N = ∑ i ∈ Finset.range n, ∫ y in B, (h y - h x) * f i y := by
      dsimp [Z, N]
      rw [knnExpectedBallObsSum_apply, knnExpectedBallCount_apply, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hint1 : IntegrableOn (fun y ↦ h y * f i y) B volume :=
        (((hf i).integrable.const_mul M).mono' (hh_meas.mul (hf i).measurable).aestronglyMeasurable
          (ae_of_all _ fun y ↦ by
            change ‖h y * f i y‖ ≤ M * f i y
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((hf i).nonneg y)]
            exact mul_le_mul_of_nonneg_right (hM y) ((hf i).nonneg y))).integrableOn
      rw [← integral_const_mul,
        ← integral_sub hint1 ((hf i).integrable.integrableOn.const_mul (h x))]
      exact setIntegral_congr_fun measurableSet_closedBall fun y _ ↦ by ring
    rw [hdiff_sum]; dsimp [N]; rw [knnExpectedBallCount_apply, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [← integral_const_mul]
    have hint_lhs : IntegrableOn (fun y ↦ |(h y - h x) * f i y|) B volume :=
      (((hf i).integrable.const_mul (2 * M)).mono'
        (continuous_abs.measurable.comp
          ((hh_meas.sub measurable_const).mul (hf i).measurable)).aestronglyMeasurable
        (ae_of_all _ fun y ↦ by
          change ‖|(h y - h x) * f i y|‖ ≤ 2 * M * f i y
          rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_nonneg ((hf i).nonneg y)]
          exact mul_le_mul_of_nonneg_right
            ((abs_sub _ _).trans (by linarith [hM y, hM x])) ((hf i).nonneg y))).integrableOn
    have hnorm : |∫ y in B, (h y - h x) * f i y| ≤ ∫ y in B, |(h y - h x) * f i y| := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun y ↦ (h y - h x) * f i y)
    refine hnorm.trans (setIntegral_mono_on hint_lhs
      ((hf i).integrable.integrableOn.const_mul (ε / 4)) measurableSet_closedBall fun y hy ↦ ?_)
    have huc : |h y - h x| < ε / 4 := by
      simpa [Real.dist_eq] using hδ_uc ((mem_closedBall.mp hy).trans_lt hr_lt_δ)
    rw [abs_mul, abs_of_nonneg ((hf i).nonneg y)]
    exact mul_le_mul_of_nonneg_right huc.le ((hf i).nonneg y)
  have hk_err := hn_kconv x hx; rw [Real.dist_eq, abs_sub_comm] at hk_err
  have hk_ratio_le_two : N / (k n : ℝ) ≤ 2 := by
    linarith [(abs_lt.mp (lt_of_lt_of_le hk_err (min_le_left _ _))).2]
  rw [Real.dist_eq, abs_sub_comm]; change |Z / (k n : ℝ) - h x| < ε
  have htri : |Z / (k n : ℝ) - h x| ≤
      |Z - h x * N| / (k n : ℝ) + |h x| * |N / (k n : ℝ) - 1| := by
    rw [show Z / (k n : ℝ) - h x = (Z - h x * N) / (k n : ℝ) + h x * (N / (k n : ℝ) - 1) by
      field_simp [hk_real.ne']; ring]
    exact (abs_add_le _ _).trans_eq (by rw [abs_div, abs_of_pos hk_real, abs_mul])
  have hterm1 : |Z - h x * N| / (k n : ℝ) ≤ (ε / 4) * 2 :=
    ((div_le_div_of_nonneg_right hdiff_bound hk_real.le).trans_eq (mul_div_assoc _ _ _)).trans
      (mul_le_mul_of_nonneg_left hk_ratio_le_two (by positivity))
  have hterm2 : |h x| * |N / (k n : ℝ) - 1| ≤ ε / 3 := by
    have hM1 : (M + 1 : ℝ) ≠ 0 := by positivity
    refine ((mul_le_mul (hM x) (lt_of_lt_of_le hk_err (min_le_right _ _)).le (abs_nonneg _)
      hM_nn).trans (mul_le_mul_of_nonneg_right (by linarith : M ≤ M + 1)
        (by positivity))).trans_eq (by field_simp [hM1])
  linarith

/-- The joint concentration event
`E_{tot}(x) = {|N_X(x) - k| ≤ 2 ε k} ∩ {|Z_{est}(x) - k h(x)| ≤ 2 ε k |h(x)|}`. -/
def knnTotalGoodEvent {d n : ℕ} (k : ℕ) (r ε : ℝ) (h : Euc d → ℝ) (x : Euc d) :
    Set (Fin n → Euc d × ℝ) :=
  {smp | |(knnBallCount r (fun j ↦ (smp j).1) x : ℝ) - (k : ℝ)| ≤ 2 * ε * (k : ℝ)} ∩
    {smp | |knnBallObsSum r smp x - (k : ℝ) * h x| ≤ 2 * ε * (k : ℝ) * |h x|}

/-- Definitional expansion of `knnTotalGoodEvent`. -/
theorem knnTotalGoodEvent_def {d n : ℕ} (k : ℕ) (r ε : ℝ) (h : Euc d → ℝ) (x : Euc d) :
    knnTotalGoodEvent (n := n) k r ε h x =
      {smp | |(knnBallCount r (fun j ↦ (smp j).1) x : ℝ) - (k : ℝ)| ≤ 2 * ε * (k : ℝ)} ∩
        {smp | |knnBallObsSum r smp x - (k : ℝ) * h x| ≤ 2 * ε * (k : ℝ) * |h x|} := by rfl

/-- Membership characterization for `knnTotalGoodEvent`. -/
@[simp, grind =] theorem mem_knnTotalGoodEvent_iff {d n : ℕ} {k : ℕ} {r ε : ℝ} {h : Euc d → ℝ}
    {x : Euc d} {smp : Fin n → Euc d × ℝ} :
    smp ∈ knnTotalGoodEvent k r ε h x ↔
      |(knnBallCount r (fun j ↦ (smp j).1) x : ℝ) - (k : ℝ)| ≤ 2 * ε * (k : ℝ) ∧
        |knnBallObsSum r smp x - (k : ℝ) * h x| ≤ 2 * ε * (k : ℝ) * |h x| := Iff.rfl

/-- **Deterministic $k$-NN error bound on `knnTotalGoodEvent`**: when `smp ∈ knnTotalGoodEvent`,
`|knnUniversalRegressor d k n smp x - h x| ≤ 4 * B * ε`. -/
theorem abs_knnUniversalRegressor_sub_le_of_mem_knnTotalGoodEvent {d : ℕ} (k : ℕ → ℕ) {n : ℕ}
    {r ε B : ℝ} {h : Euc d → ℝ} {x : Euc d} {smp : Fin n → Euc d × ℝ}
    (hk_pos : 0 < k n) (hkn : k n ≤ n) (hε : 0 ≤ ε) (hY : ∀ i : Fin n, |(smp i).2| ≤ B)
    (hh_le : |h x| ≤ B) (hmem : smp ∈ knnTotalGoodEvent (k n) r ε h x) :
    |knnUniversalRegressor d k n smp x - h x| ≤ 4 * B * ε := by
  have hk_real : (0 : ℝ) < (k n : ℝ) := Nat.cast_pos.mpr hk_pos
  have hB : 0 ≤ B := (abs_nonneg (h x)).trans hh_le
  rcases mem_knnTotalGoodEvent_iff.mp hmem with ⟨hN_dev, hZ_dev⟩
  have h1 : |knnUniversalRegressor d k n smp x - (k n : ℝ)⁻¹ * knnBallObsSum r smp x| ≤
      2 * B * ε :=
    ((abs_knnUniversalRegressor_sub_inv_mul_knnBallObsSum_le k r smp x hk_pos hkn hY).trans
      (mul_le_mul_of_nonneg_left hN_dev (by positivity))).trans_eq (by field_simp [hk_real.ne'])
  have h2 : |(k n : ℝ)⁻¹ * knnBallObsSum r smp x - h x| ≤ 2 * B * ε := by
    rw [show (k n : ℝ)⁻¹ * knnBallObsSum r smp x - h x =
      (k n : ℝ)⁻¹ * (knnBallObsSum r smp x - (k n : ℝ) * h x) by field_simp [hk_real.ne'],
      abs_mul, abs_of_nonneg (inv_nonneg.mpr hk_real.le)]
    have hle := (mul_le_mul_of_nonneg_left hZ_dev (inv_nonneg.mpr hk_real.le)).trans_eq
      (by field_simp [hk_real.ne'] : (k n : ℝ)⁻¹ * (2 * ε * (k n : ℝ) * |h x|) = 2 * ε * |h x|)
    linarith [mul_le_mul_of_nonneg_left hh_le (by positivity : 0 ≤ 2 * ε)]
  linarith [abs_sub_le (knnUniversalRegressor d k n smp x)
    ((k n : ℝ)⁻¹ * knnBallObsSum r smp x) (h x)]

private lemma eventually_mul_exp_le_exp_half {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    {A c ε : ℝ} (hA : 0 < A) (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ n in atTop, A * Real.exp (-c * ε ^ 2 * (k n : ℝ)) ≤
      Real.exp (-(c / 2) * ε ^ 2 * (k n : ℝ)) := by
  have ht : Tendsto (fun n ↦ (c / 2) * ε ^ 2 * (k n : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hk_top).const_mul_atTop (by positivity)
  filter_upwards [ht.eventually_ge_atTop (Real.log A)] with n hn
  rw [← Real.exp_log hA, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)

private lemma measurableSet_knnTotalGoodEvent {d n : ℕ} (k : ℕ) (r ε : ℝ) (h : Euc d → ℝ)
    (x : Euc d) : MeasurableSet (knnTotalGoodEvent (n := n) k r ε h x) := by
  rw [knnTotalGoodEvent_def]
  exact (measurableSet_le ((measurable_knnBallCount_cast r x).sub measurable_const).norm
    measurable_const).inter
    (measurableSet_le ((measurable_knnBallObsSum r x).sub measurable_const).norm measurable_const)

private lemma measureReal_abs_knnBallObsSum_sub_ge_le_four_mul_exp {d : ℕ} {f : ℕ → Euc d → ℝ}
    {h : Euc d → ℝ} {ν : ℕ → Measure ℝ} {M C σSq : ℝ} (hf : ∀ i, IsProbDensityOn volume (f i))
    (hh : Measurable h) (hM : ∀ y, |h y| ≤ M) (hν : ∀ i, IsBoundedZeroMeanNoise (ν i) C σSq)
    {k n : ℕ} {r η₁ ε : ℝ} {x : Euc d} (hk : 0 < k) (hη₁ : 0 < η₁) (hx_h : η₁ ≤ h x)
    (hε : ε ∈ Icc (0 : ℝ) (1 / 2))
    (hN_low : (k : ℝ) / 2 ≤ knnExpectedBallCount f n r x)
    (hN_high : knnExpectedBallCount f n r x ≤ 2 * (k : ℝ))
    (hZ_diff : |knnExpectedBallObsSum f h n r x - (k : ℝ) * h x| ≤ ε * (k : ℝ) * h x)
    (hZ_nn : 0 ≤ knnExpectedBallObsSum f h n r x) :
    (regTrainMeasure f h ν n).real
        {smp | 2 * ε * (k : ℝ) * h x ≤ |knnBallObsSum r smp x - (k : ℝ) * h x|} ≤
      4 * Real.exp (-(η₁ ^ 2 / (128 * (max (M + C) η₁) ^ 2)) * ε ^ 2 * (k : ℝ)) := by
  let B : ℝ := max (M + C) η₁
  have hB_pos : 0 < B := lt_of_lt_of_le hη₁ (le_max_right _ _)
  have hMC_le : M + C ≤ B := le_max_left _ _
  have hε0 : 0 ≤ ε := hε.1
  have hk_real : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  let P := regTrainMeasure f h ν n
  have : IsProbabilityMeasure P :=
    isProbabilityMeasure_regTrainMeasure hf hh (fun i ↦ (hν i).isProbabilityMeasure) n
  have : ∀ j : Fin n, IsProbabilityMeasure (regStepLaw (f j) h (ν j)) := fun j ↦ by
    have := (hν j).isProbabilityMeasure; exact isProbabilityMeasure_regStepLaw (hf j) hh
  set θN : ℝ := knnExpectedBallCount f n r x
  set θZ : ℝ := knnExpectedBallObsSum f h n r x
  let φU : Euc d × ℝ → ℝ :=
    fun p ↦ ((p.2 + B) / (2 * B)) * (closedBall x r).indicator (fun _ ↦ (1 : ℝ)) p.1
  let U : Fin n → (Fin n → Euc d × ℝ) → ℝ := fun i s ↦ φU (s i)
  let V : Fin n → (Fin n → Euc d × ℝ) → ℝ :=
    fun i s ↦ (closedBall x r).indicator (fun _ ↦ (1 : ℝ)) (s i).1
  have hφU_m : Measurable φU :=
    ((measurable_snd.add measurable_const).div_const _).mul (measurable_ballIndicator_fst r x)
  have hU_ind : iIndepFun U P := by
    dsimp [P]; rw [regTrainMeasure_def]; exact iIndepFun_pi fun _ ↦ hφU_m.aemeasurable
  have hV_ind : iIndepFun V P := by
    dsimp [P]; rw [regTrainMeasure_def]
    exact iIndepFun_pi fun _ ↦ (measurable_ballIndicator_fst r x).aemeasurable
  have hU_m : ∀ i ∈ (Finset.univ : Finset (Fin n)), AEMeasurable (U i) P := fun i _ ↦
    (hφU_m.comp (continuous_apply i).measurable).aemeasurable
  have hV_m : ∀ i ∈ (Finset.univ : Finset (Fin n)), AEMeasurable (V i) P := fun i _ ↦
    ((measurable_ballIndicator_fst r x).comp (continuous_apply i).measurable).aemeasurable
  have hae_Y := ae_forall_abs_snd_le_regTrainMeasure hf hh hM hν n
  have hU_01 : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ᵐ s ∂P, U i s ∈ Icc (0 : ℝ) 1 := fun i _ ↦ by
    filter_upwards [hae_Y] with s hs
    have hB_le := abs_le.mp ((hs i).trans hMC_le)
    dsimp [U, φU]; by_cases hball : (s i).1 ∈ closedBall x r
    · simp only [indicator_of_mem hball, mul_one]
      exact ⟨div_nonneg (by linarith) (by positivity),
        (div_le_one (by positivity)).mpr (by linarith)⟩
    · simp [hball]
  have hV_01 : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ᵐ s ∂P, V i s ∈ Icc (0 : ℝ) 1 :=
    fun i _ ↦ ae_of_all _ fun s ↦ ballIndicator_fst_mem_Icc r x (s i)
  have hU_int : ∀ i ∈ (Finset.univ : Finset (Fin n)), Integrable (U i) P := fun i hi ↦
    (memLp_of_bounded (hU_01 i hi) (hU_m i hi).aestronglyMeasurable 2).integrable one_le_two
  have hV_int : ∀ i ∈ (Finset.univ : Finset (Fin n)), Integrable (V i) P := fun i hi ↦
    (memLp_of_bounded (hV_01 i hi) (hV_m i hi).aestronglyMeasurable 2).integrable one_le_two
  have hZ_comb : ∀ s,
      knnBallObsSum r s x = 2 * B * (∑ i : Fin n, U i s) - B * (∑ i : Fin n, V i s) := fun s ↦ by
    rw [knnBallObsSum_eq_sum_indicator, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [U, V, φU]; by_cases hball : (s i).1 ∈ closedBall x r
    · simp only [indicator_of_mem hball]; field_simp [hB_pos.ne']; ring
    · simp [hball]
  have hθV_eq : (∑ i : Fin n, ∫ s, V i s ∂P) = θN := by
    rw [← integral_finsetSum _ hV_int,
      show (fun s ↦ ∑ i : Fin n, V i s) = fun s ↦ (knnBallCount r (fun j ↦ (s j).1) x : ℝ) from
        funext fun s ↦ (knnBallCount_cast_eq_sum_indicator r (fun j ↦ (s j).1) x).symm]
    exact integral_knnBallCount_regTrainMeasure hf hh (fun i ↦ (hν i).isProbabilityMeasure) n r x
  set θU : ℝ := ∑ i : Fin n, ∫ s, U i s ∂P
  have hθZ_eq : θZ = 2 * B * θU - B * θN := by
    rw [show θZ = ∫ s, knnBallObsSum r s x ∂P from
      (integral_knnBallObsSum_regTrainMeasure hf hh hM hν n r x).symm]
    simp_rw [hZ_comb]
    rw [integral_sub ((integrable_finsetSum _ hU_int).const_mul _)
      ((integrable_finsetSum _ hV_int).const_mul _), integral_const_mul, integral_const_mul,
      integral_finsetSum _ hU_int, integral_finsetSum _ hV_int, hθV_eq]
  have hθU_low : (k : ℝ) / 4 ≤ θU := by nlinarith
  have hθU_high : θU ≤ 2 * (k : ℝ) := by
    refine le_trans ?_ hN_high; rw [← hθV_eq]
    refine Finset.sum_le_sum fun i hi ↦ integral_mono_ae (hU_int i hi) (hV_int i hi) ?_
    filter_upwards [hae_Y] with s hs
    have hB_le := abs_le.mp ((hs i).trans hMC_le)
    dsimp [U, V, φU]; by_cases hball : (s i).1 ∈ closedBall x r
    · simp only [indicator_of_mem hball, mul_one]
      exact (div_le_one (by positivity)).mpr (by linarith)
    · simp [hball]
  let a : ℝ := ε * η₁ * (k : ℝ) / (4 * B)
  have ha_nn : 0 ≤ a := by positivity
  have ha_le_k4 : a ≤ (k : ℝ) / 4 := by
    dsimp [a]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 := mul_le_mul hε.2 (le_max_right (M + C) η₁) hη₁.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    nlinarith [mul_le_mul_of_nonneg_right h1 hk_real.le]
  have hsub : {s : Fin n → Euc d × ℝ |
      2 * ε * (k : ℝ) * h x ≤ |knnBallObsSum r s x - (k : ℝ) * h x|} ⊆
      {s | a ≤ |(∑ i : Fin n, U i s) - θU|} ∪ {s | a ≤ |(∑ i : Fin n, V i s) - θN|} := by
    intro s hs; simp only [mem_ofPred_eq, mem_union] at hs ⊢
    have hdiff_ge : ε * η₁ * (k : ℝ) ≤ |knnBallObsSum r s x - θZ| := by
      nlinarith [abs_sub_le (knnBallObsSum r s x) θZ ((k : ℝ) * h x),
        mul_le_mul_of_nonneg_left hx_h (mul_nonneg hε0 hk_real.le)]
    have habs_le : |knnBallObsSum r s x - θZ| ≤
        2 * B * |(∑ i : Fin n, U i s) - θU| + B * |(∑ i : Fin n, V i s) - θN| := by
      rw [show knnBallObsSum r s x - θZ = 2 * B * ((∑ i, U i s) - θU) - B * ((∑ i, V i s) - θN) by
        rw [hZ_comb s, hθZ_eq]; ring]
      exact (abs_sub _ _).trans_eq (by
        simp only [abs_mul, abs_of_pos hB_pos, show |(2 : ℝ)| = 2 by norm_num])
    have h4Ba : 4 * B * a = ε * η₁ * (k : ℝ) := by dsimp [a]; field_simp [hB_pos.ne']
    by_contra hnot; push Not at hnot; nlinarith [hnot.1, hnot.2, hB_pos, ha_nn]
  have hU_b := measureReal_abs_sum_sub_ge_le_two_mul_exp_of_upper hU_ind hU_m hU_01 ha_nn
    (lt_of_lt_of_le (by positivity) hθU_low) (ha_le_k4.trans hθU_low) hθU_high
  have hV_b := measureReal_abs_sum_sub_ge_le_two_mul_exp_of_upper hV_ind hV_m hV_01 ha_nn
    (hθV_eq.symm ▸ lt_of_lt_of_le (half_pos hk_real) hN_low)
    (hθV_eq.symm ▸ ha_le_k4.trans (by linarith)) (hθV_eq.symm ▸ hN_high)
  rw [hθV_eq] at hV_b
  have hexp : -(a ^ 2 / (4 * (2 * (k : ℝ)))) = -(η₁ ^ 2 / (128 * B ^ 2)) * ε ^ 2 * (k : ℝ) := by
    dsimp [a]; field_simp [hB_pos.ne', hk_real.ne']; ring
  rw [hexp] at hU_b hV_b
  have hmono := (measureReal_mono (μ := P) hsub).trans (measureReal_union_le _ _)
  dsimp [P, B] at hmono hU_b hV_b ⊢; linarith

/-- **Asymptotic exponential concentration bound for `knnBallObsSum`**. -/
theorem eventually_measureReal_abs_knnBallObsSum_sub_ge_le_exp {d : ℕ} (hd : 0 < d)
    {f : ℕ → Euc d → ℝ} {fLim h : Euc d → ℝ} {ν : ℕ → Measure ℝ} {k : ℕ → ℕ}
    {M C σSq c₁ η₁ ε : ℝ} (hf : ∀ i, IsProbDensityOn volume (f i))
    (hfLim_uc : UniformContinuous fLim) (h_cesaro : HasUniformCesaroConvergence f fLim)
    (hh_uc : UniformContinuous h) (hM : ∀ x, |h x| ≤ M)
    (hν : ∀ i, IsBoundedZeroMeanNoise (ν i) C σSq) (hk_top : Tendsto k atTop atTop)
    (hk_ratio : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hc₁ : 0 < c₁) (hη₁ : 0 < η₁) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ C₂ > 0, ∀ᶠ n in atTop, ∀ x ∈ {x | c₁ ≤ fLim x ∧ η₁ ≤ h x},
      (regTrainMeasure f h ν n).real
        {smp | 2 * ε * (k n : ℝ) * h x ≤
          |knnBallObsSum (knnTheoreticalRadius (k n) n fLim x) smp x - (k n : ℝ) * h x|} ≤
        Real.exp (-C₂ * ε ^ 2 * (k n : ℝ)) := by
  let c₀ : ℝ := η₁ ^ 2 / (128 * (max (M + C) η₁) ^ 2)
  have hB_pos : 0 < max (M + C) η₁ := lt_of_lt_of_le hη₁ (le_max_right _ _)
  have hc₀_pos : 0 < c₀ := by positivity
  refine ⟨c₀ / 2, half_pos hc₀_pos, ?_⟩
  have hk_pos : ∀ᶠ n in atTop, 0 < k n := hk_top.eventually_gt_atTop 0
  have hN_conv := tendstoUniformlyOn_knnExpectedBallCount_div_sub_one
    hd hf hfLim_uc h_cesaro hk_pos hk_ratio hc₁
  have hZ_conv := tendstoUniformlyOn_knnExpectedBallObsSum_div_sub
    hd hf hfLim_uc h_cesaro hh_uc hM hk_pos hk_ratio hc₁
  have hδ_pos : 0 < min (ε * η₁) (η₁ / 2) := lt_min (by positivity) (half_pos hη₁)
  filter_upwards [(tendstoUniformlyOn_iff.mp hN_conv) (1 / 2) (by norm_num),
    (tendstoUniformlyOn_iff.mp hZ_conv) (min (ε * η₁) (η₁ / 2)) hδ_pos, hk_pos,
    eventually_mul_exp_le_exp_half hk_top (by norm_num : (0 : ℝ) < 4) hc₀_pos hε0]
    with n hn_N hn_Z hn_k hn_abs x hx
  have hk_real : (0 : ℝ) < (k n : ℝ) := Nat.cast_pos.mpr hn_k
  let r : ℝ := knnTheoreticalRadius (k n) n fLim x
  have hN_err : |knnExpectedBallCount f n r x / (k n : ℝ) - 1| < 1 / 2 := by
    have h1 := hn_N x hx.1; rwa [Real.dist_eq, abs_sub_comm] at h1
  have hZ_err : |knnExpectedBallObsSum f h n r x / (k n : ℝ) - h x| < min (ε * η₁) (η₁ / 2) := by
    have h1 := hn_Z x hx.1; rwa [Real.dist_eq, abs_sub_comm] at h1
  have hN_low : (k n : ℝ) / 2 ≤ knnExpectedBallCount f n r x := by
    have h1 := mul_le_mul_of_nonneg_right
      (by linarith [(abs_lt.mp hN_err).1] : (1 / 2 : ℝ) ≤ knnExpectedBallCount f n r x / (k n : ℝ))
      hk_real.le
    rw [div_mul_cancel₀ _ hk_real.ne'] at h1; linarith
  have hN_high : knnExpectedBallCount f n r x ≤ 2 * (k n : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right
      (by linarith [(abs_lt.mp hN_err).2] : knnExpectedBallCount f n r x / (k n : ℝ) ≤ 2) hk_real.le
    rw [div_mul_cancel₀ _ hk_real.ne'] at h1; linarith
  have hZ_diff : |knnExpectedBallObsSum f h n r x - (k n : ℝ) * h x| ≤ ε * (k n : ℝ) * h x := by
    have h1 := mul_le_mul_of_nonneg_right (hZ_err.trans_le (min_le_left _ _)).le hk_real.le
    have hid : (knnExpectedBallObsSum f h n r x / (k n : ℝ) - h x) * (k n : ℝ) =
        knnExpectedBallObsSum f h n r x - (k n : ℝ) * h x := by field_simp [hk_real.ne']
    rw [← hid, abs_mul, abs_of_pos hk_real]
    exact h1.trans (by nlinarith [mul_le_mul_of_nonneg_left hx.2 (mul_nonneg hε0.le hk_real.le)])
  have hZ_nn : 0 ≤ knnExpectedBallObsSum f h n r x := by
    have h2 := mul_nonneg (by linarith [(abs_lt.mp (hZ_err.trans_le (min_le_right _ _))).1, hx.2] :
      0 ≤ knnExpectedBallObsSum f h n r x / (k n : ℝ)) hk_real.le
    rwa [div_mul_cancel₀ _ hk_real.ne'] at h2
  exact (measureReal_abs_knnBallObsSum_sub_ge_le_four_mul_exp hf hh_uc.continuous.measurable hM hν
    hn_k hη₁ hx.2 ⟨hε0.le, hε1⟩ hN_low hN_high hZ_diff hZ_nn).trans hn_abs

/-- **Asymptotic high-probability bound for `knnTotalGoodEvent`**. -/
theorem eventually_measureReal_knnTotalGoodEvent_ge {d : ℕ} (hd : 0 < d)
    {f : ℕ → Euc d → ℝ} {fLim h : Euc d → ℝ} {ν : ℕ → Measure ℝ} {k : ℕ → ℕ}
    {M C σSq c₁ η₁ ε : ℝ} (hf : ∀ i, IsProbDensityOn volume (f i))
    (hfLim_uc : UniformContinuous fLim) (h_cesaro : HasUniformCesaroConvergence f fLim)
    (hh_uc : UniformContinuous h) (hM : ∀ x, |h x| ≤ M)
    (hν : ∀ i, IsBoundedZeroMeanNoise (ν i) C σSq) (hk_top : Tendsto k atTop atTop)
    (hk_ratio : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hc₁ : 0 < c₁) (hη₁ : 0 < η₁) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ C₃ > 0, ∀ᶠ n in atTop, ∀ x ∈ {x | c₁ ≤ fLim x ∧ η₁ ≤ h x},
      1 - Real.exp (-C₃ * ε ^ 2 * (k n : ℝ)) ≤
        (regTrainMeasure f h ν n).real
          (knnTotalGoodEvent (k n) (knnTheoreticalRadius (k n) n fLim x) ε h x) := by
  obtain ⟨C₂, hC₂_pos, hZ_ev⟩ := eventually_measureReal_abs_knnBallObsSum_sub_ge_le_exp
    hd hf hfLim_uc h_cesaro hh_uc hM hν hk_top hk_ratio hc₁ hη₁ hε0 hε1
  have hN_ev := eventually_measureReal_abs_knnBallCount_sub_ge_le_two_mul_exp
    hd hf hfLim_uc h_cesaro hh_uc.continuous.measurable
    (fun i ↦ (hν i).isProbabilityMeasure) (hk_top.eventually_gt_atTop 0) hk_ratio hc₁ hε0 hε1
  let c : ℝ := min (1 / 8) C₂
  have hc_pos : 0 < c := lt_min (by norm_num) hC₂_pos
  refine ⟨c / 2, half_pos hc_pos, ?_⟩
  filter_upwards [hN_ev, hZ_ev,
    eventually_mul_exp_le_exp_half hk_top (by norm_num : (0 : ℝ) < 3) hc_pos hε0]
    with n hn_N hn_Z hn_abs x hx
  let P := regTrainMeasure f h ν n
  have : IsProbabilityMeasure P := isProbabilityMeasure_regTrainMeasure hf
    hh_uc.continuous.measurable (fun i ↦ (hν i).isProbabilityMeasure) n
  let r : ℝ := knnTheoreticalRadius (k n) n fLim x
  have hcompl_sub : (knnTotalGoodEvent (n := n) (k n) r ε h x)ᶜ ⊆
      {smp | 2 * ε * (k n : ℝ) ≤ |(knnBallCount r (fun j ↦ (smp j).1) x : ℝ) - (k n : ℝ)|} ∪
      {smp | 2 * ε * (k n : ℝ) * h x ≤ |knnBallObsSum r smp x - (k n : ℝ) * h x|} := fun s hs ↦ by
    simp only [mem_compl_iff, mem_knnTotalGoodEvent_iff, not_and_or, not_le] at hs
    rcases hs with h1 | h2
    · exact Or.inl h1.le
    · rw [abs_of_pos (lt_of_lt_of_le hη₁ hx.2)] at h2; exact Or.inr h2.le
  have h1 := (measureReal_mono (μ := P) hcompl_sub).trans (measureReal_union_le _ _)
  rw [probReal_compl_eq_one_sub (measurableSet_knnTotalGoodEvent (k n) r ε h x)] at h1
  have hεk : 0 ≤ ε ^ 2 * (k n : ℝ) := by positivity
  have h2 : 2 * Real.exp (-(k n : ℝ) * ε ^ 2 / 8) ≤ 2 * Real.exp (-c * ε ^ 2 * (k n : ℝ)) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by nlinarith [min_le_left (1 / 8 : ℝ) C₂, hεk])) zero_le_two
  have h3 : Real.exp (-C₂ * ε ^ 2 * (k n : ℝ)) ≤ Real.exp (-c * ε ^ 2 * (k n : ℝ)) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_right (1 / 8 : ℝ) C₂, hεk])
  have hN_le := hn_N x hx.1; have hZ_le := hn_Z x hx
  dsimp [P, r] at h1 ⊢; linarith

/-- **Asymptotic exponential deviation bound for `knnUniversalRegressor`**. -/
theorem eventually_measureReal_abs_knnUniversalRegressor_sub_ge_le_exp {d : ℕ} (hd : 0 < d)
    {f : ℕ → Euc d → ℝ} {fLim h : Euc d → ℝ} {ν : ℕ → Measure ℝ} {k : ℕ → ℕ}
    {M C σSq c₁ η₁ ε : ℝ} (hf : ∀ i, IsProbDensityOn volume (f i))
    (hfLim_uc : UniformContinuous fLim) (h_cesaro : HasUniformCesaroConvergence f fLim)
    (hh_uc : UniformContinuous h) (hM : ∀ x, |h x| ≤ M)
    (hν : ∀ i, IsBoundedZeroMeanNoise (ν i) C σSq) (hk_top : Tendsto k atTop atTop)
    (hk_ratio : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hkn : ∀ᶠ n in atTop, k n ≤ n)
    (hc₁ : 0 < c₁) (hη₁ : 0 < η₁) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ C₃ > 0, ∀ᶠ n in atTop, ∀ x ∈ {x | c₁ ≤ fLim x ∧ η₁ ≤ h x},
      (regTrainMeasure f h ν n).real
        {smp | 3 * (M + C) * ε ≤
          |knnUniversalRegressor d k n smp x - h x|} ≤
        Real.exp (-C₃ * ε ^ 2 * (k n : ℝ)) := by
  obtain ⟨C₀, hC₀_pos, hgood⟩ := eventually_measureReal_knnTotalGoodEvent_ge
    hd hf hfLim_uc h_cesaro hh_uc hM hν hk_top hk_ratio hc₁ hη₁ (half_pos hε0) (by linarith)
  refine ⟨C₀ / 4, by positivity, ?_⟩
  filter_upwards [hgood, hk_top.eventually_gt_atTop 0, hkn] with n hn_good hn_k hn_kn x hx
  have hh_meas : Measurable h := hh_uc.continuous.measurable
  let P := regTrainMeasure f h ν n
  have : IsProbabilityMeasure P :=
    isProbabilityMeasure_regTrainMeasure hf hh_meas (fun i ↦ (hν i).isProbabilityMeasure) n
  let r : ℝ := knnTheoreticalRadius (k n) n fLim x
  have hMC_pos : 0 < M + C := by linarith [hx.2.trans (le_abs_self _), hM x, (hν 0).bound_nonneg]
  have hae_sub : {smp : Fin n → Euc d × ℝ |
      3 * (M + C) * ε ≤ |knnUniversalRegressor d k n smp x - h x|} ≤ᵐ[P]
      (knnTotalGoodEvent (n := n) (k n) r (ε / 2) h x)ᶜ := by
    filter_upwards [ae_forall_abs_snd_le_regTrainMeasure hf hh_meas hM hν n] with smp hY hsmp hmem
    have hle := abs_knnUniversalRegressor_sub_le_of_mem_knnTotalGoodEvent k hn_k hn_kn
      (half_pos hε0).le hY ((hM x).trans (by linarith [(hν 0).bound_nonneg])) hmem
    nlinarith [mul_pos hMC_pos hε0]
  have h1 : P.real {smp | 3 * (M + C) * ε ≤ |knnUniversalRegressor d k n smp x - h x|} ≤
      P.real (knnTotalGoodEvent (n := n) (k n) r (ε / 2) h x)ᶜ :=
    ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hae_sub)
  have h2 := hn_good x hx
  rw [probReal_compl_eq_one_sub (measurableSet_knnTotalGoodEvent (k n) r (ε / 2) h x)] at h1
  rw [show -C₀ * (ε / 2) ^ 2 * (k n : ℝ) = -(C₀ / 4) * ε ^ 2 * (k n : ℝ) by ring] at h2
  dsimp [P, r] at h1 ⊢; linarith

/-- Almost-everywhere uniform upper bound `(knnUniversalRegressor d k n smp x - h x) ^ 2 ≤
(2 * (M + C)) ^ 2` under `regTrainMeasure f h ν n`. -/
theorem ae_sq_knnUniversalRegressor_sub_le {d : ℕ} (k : ℕ → ℕ) {f : ℕ → Euc d → ℝ}
    {h : Euc d → ℝ} {ν : ℕ → Measure ℝ} {M C σSq : ℝ} (hf : ∀ i, IsProbDensityOn volume (f i))
    (hh : Measurable h) (hM : ∀ y, |h y| ≤ M) (hν : ∀ i, IsBoundedZeroMeanNoise (ν i) C σSq)
    (n : ℕ) (x : Euc d) :
    ∀ᵐ smp ∂(regTrainMeasure f h ν n),
      (knnUniversalRegressor d k n smp x - h x) ^ 2 ≤ (2 * (M + C)) ^ 2 := by
  have hB : 0 ≤ M + C := add_nonneg ((abs_nonneg (h 0)).trans (hM 0)) (hν 0).bound_nonneg
  filter_upwards [ae_forall_abs_snd_le_regTrainMeasure hf hh hM hν n] with smp hY
  rw [← sq_abs (knnUniversalRegressor d k n smp x - h x)]
  refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans ?_) 2
  linarith [abs_knnUniversalRegressor_le k smp x hB hY, hM x, (hν 0).bound_nonneg]

/-- Integrability of `smp ↦ (knnUniversalRegressor d k n smp x - h x) ^ 2` under
`regTrainMeasure f h ν n`. -/
theorem integrable_sq_knnUniversalRegressor_sub {d : ℕ} (k : ℕ → ℕ) {f : ℕ → Euc d → ℝ}
    {h : Euc d → ℝ} {ν : ℕ → Measure ℝ} {M C σSq : ℝ} (hf : ∀ i, IsProbDensityOn volume (f i))
    (hh : Measurable h) (hM : ∀ y, |h y| ≤ M) (hν : ∀ i, IsBoundedZeroMeanNoise (ν i) C σSq)
    (n : ℕ) (x : Euc d) :
    Integrable (fun smp ↦ (knnUniversalRegressor d k n smp x - h x) ^ 2)
      (regTrainMeasure f h ν n) := by
  have : IsProbabilityMeasure (regTrainMeasure f h ν n) :=
    isProbabilityMeasure_regTrainMeasure hf hh (fun i ↦ (hν i).isProbabilityMeasure) n
  refine Integrable.of_bound
    ((((measurable_knnUniversalRegressor_uncurry k n).comp
      (measurable_id.prodMk measurable_const)).sub measurable_const).pow_const
        2).aestronglyMeasurable ((2 * (M + C)) ^ 2) ?_
  filter_upwards [ae_sq_knnUniversalRegressor_sub_le k hf hh hM hν n x] with smp hle
  rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]

/-- **Asymptotic exponential pointwise $L^2$ error bound for `knnUniversalRegressor`**. -/
theorem eventually_regPointwiseMSE_knnUniversalRegressor_le_exp {d : ℕ} (hd : 0 < d)
    {f : ℕ → Euc d → ℝ} {fLim h : Euc d → ℝ} {ν : ℕ → Measure ℝ} {k : ℕ → ℕ}
    {M C σSq c₁ η₁ ε : ℝ} (hf : ∀ i, IsProbDensityOn volume (f i))
    (hfLim_uc : UniformContinuous fLim) (h_cesaro : HasUniformCesaroConvergence f fLim)
    (hh_uc : UniformContinuous h) (hM : ∀ x, |h x| ≤ M)
    (hν : ∀ i, IsBoundedZeroMeanNoise (ν i) C σSq) (hk_top : Tendsto k atTop atTop)
    (hk_ratio : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hkn : ∀ᶠ n in atTop, k n ≤ n)
    (hc₁ : 0 < c₁) (hη₁ : 0 < η₁) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ C₃ > 0, ∀ᶠ n in atTop, ∀ x ∈ {x | c₁ ≤ fLim x ∧ η₁ ≤ h x},
      regPointwiseMSE (knnUniversalRegressor d k) f h ν n x ≤
        9 * (M + C) ^ 2 * ε ^ 2 + (2 * (M + C)) ^ 2 * Real.exp (-C₃ * ε ^ 2 * (k n : ℝ)) := by
  obtain ⟨C₃, hC₃_pos, htail⟩ := eventually_measureReal_abs_knnUniversalRegressor_sub_ge_le_exp
    hd hf hfLim_uc h_cesaro hh_uc hM hν hk_top hk_ratio hkn hc₁ hη₁ hε0 hε1
  refine ⟨C₃, hC₃_pos, ?_⟩
  filter_upwards [htail] with n hn_tail x hx
  have hh_meas : Measurable h := hh_uc.continuous.measurable
  let P := regTrainMeasure f h ν n
  have : IsProbabilityMeasure P :=
    isProbabilityMeasure_regTrainMeasure hf hh_meas (fun i ↦ (hν i).isProbabilityMeasure) n
  let A : Set (Fin n → Euc d × ℝ) :=
    {smp | 3 * (M + C) * ε ≤ |knnUniversalRegressor d k n smp x - h x|}
  have hA_meas : MeasurableSet A :=
    measurableSet_le measurable_const
      (((measurable_knnUniversalRegressor_uncurry k n).comp
        (measurable_id.prodMk measurable_const)).sub measurable_const).norm
  have hpt : ∀ᵐ smp ∂P, (knnUniversalRegressor d k n smp x - h x) ^ 2 ≤
      9 * (M + C) ^ 2 * ε ^ 2 + A.indicator (fun _ ↦ (2 * (M + C)) ^ 2) smp := by
    filter_upwards [ae_sq_knnUniversalRegressor_sub_le k hf hh_meas hM hν n x] with smp hsq
    by_cases hsmp : smp ∈ A
    · rw [indicator_of_mem hsmp]; nlinarith [sq_nonneg ((M + C) * ε)]
    · rw [indicator_of_notMem hsmp, add_zero, ← sq_abs (knnUniversalRegressor d k n smp x - h x)]
      exact (pow_le_pow_left₀ (abs_nonneg _) (not_le.mp hsmp).le 2).trans_eq (by ring)
  have hint_ind : Integrable (A.indicator fun _ ↦ (2 * (M + C)) ^ 2) P :=
    (integrable_const _).indicator hA_meas
  rw [regPointwiseMSE_apply]
  refine (integral_mono_ae (integrable_sq_knnUniversalRegressor_sub k hf hh_meas hM hν n x)
    ((integrable_const _).add hint_ind) hpt).trans ?_
  simp_rw [Pi.add_apply]
  rw [integral_add (integrable_const _) hint_ind, integral_const, probReal_univ, one_smul,
    integral_indicator hA_meas, setIntegral_const, smul_eq_mul]
  have htail_le := mul_le_mul_of_nonneg_left (hn_tail x hx) (sq_nonneg (2 * (M + C)))
  dsimp [P, A] at htail_le ⊢; linarith

/-- **Explicit finite-sample $L^2$ error bound for `knnUniversalRegressor`**. -/
theorem regPointwiseMSE_knnUniversalRegressor_le {d : ℕ} (k : ℕ → ℕ) {f : ℕ → Euc d → ℝ}
    {h : Euc d → ℝ} {ν : ℕ → Measure ℝ} {M C σSq : ℝ} {n : ℕ}
    (hf : ∀ i, IsProbDensityOn volume (f i)) (hh : Measurable h) (hM : ∀ y, |h y| ≤ M)
    (hν : ∀ i, IsBoundedZeroMeanNoise (ν i) C σSq) (hk_pos : 0 < k n) (hkn : k n ≤ n)
    (r : ℝ) (x : Euc d) :
    regPointwiseMSE (knnUniversalRegressor d k) f h ν n x ≤
      8 * (M + C) ^ 2 * (knnExpectedBallCount f n r x / (k n : ℝ) ^ 2) +
        4 * (M + C) ^ 2 * (knnExpectedBallCount f n r x / (k n : ℝ) - 1) ^ 2 +
        4 * (knnExpectedBallObsSum f h n r x / (k n : ℝ) - h x) ^ 2 := by
  let P := regTrainMeasure f h ν n
  have : IsProbabilityMeasure P :=
    isProbabilityMeasure_regTrainMeasure hf hh (fun i ↦ (hν i).isProbabilityMeasure) n
  let B : ℝ := M + C
  have hB : 0 ≤ B := add_nonneg ((abs_nonneg (h 0)).trans (hM 0)) (hν 0).bound_nonneg
  have hk_real : (0 : ℝ) < (k n : ℝ) := Nat.cast_pos.mpr hk_pos
  let θN : ℝ := knnExpectedBallCount f n r x
  let θZ : ℝ := knnExpectedBallObsSum f h n r x
  let N (s : Fin n → Euc d × ℝ) : ℝ := knnBallCount r (fun j ↦ (s j).1) x
  let Z (s : Fin n → Euc d × ℝ) : ℝ := knnBallObsSum r s x
  have hae_Y := ae_forall_abs_snd_le_regTrainMeasure hf hh hM hν n
  have hpt_bound : ∀ᵐ s ∂P, (knnUniversalRegressor d k n s x - h x) ^ 2 ≤
      (4 * (B ^ 2 / (k n : ℝ) ^ 2) * (N s - θN) ^ 2 +
        4 * (1 / (k n : ℝ) ^ 2) * (Z s - θZ) ^ 2) +
      (4 * B ^ 2 * (θN / (k n : ℝ) - 1) ^ 2 + 4 * (θZ / (k n : ℝ) - h x) ^ 2) := by
    filter_upwards [hae_Y] with s hY
    have hsand := abs_knnUniversalRegressor_sub_inv_mul_knnBallObsSum_le k r s x hk_pos hkn hY
    let a1 := B * (k n : ℝ)⁻¹ * |N s - θN|
    let a2 := B * |θN / (k n : ℝ) - 1|
    let a3 := (k n : ℝ)⁻¹ * |Z s - θZ|
    let a4 := |θZ / (k n : ℝ) - h x|
    have htri1 : B * (k n : ℝ)⁻¹ * |N s - (k n : ℝ)| ≤ a1 + a2 := by
      have h2 : (k n : ℝ)⁻¹ * |θN - (k n : ℝ)| = |θN / (k n : ℝ) - 1| := by
        rw [← abs_of_pos (inv_pos.mpr hk_real), ← abs_mul]; congr 1; field_simp [hk_real.ne']
      exact (mul_le_mul_of_nonneg_left (abs_sub_le (N s) θN (k n : ℝ))
        (by positivity)).trans_eq (by dsimp [a1, a2]; rw [← h2]; ring)
    have htri2 : |(k n : ℝ)⁻¹ * Z s - h x| ≤ a3 + a4 := by
      rw [show (k n : ℝ)⁻¹ * Z s - h x = (k n : ℝ)⁻¹ * (Z s - θZ) + (θZ / (k n : ℝ) - h x) by
        field_simp [hk_real.ne']; ring]
      exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hk_real.le)])
    have habs : |knnUniversalRegressor d k n s x - h x| ≤ a1 + a2 + a3 + a4 := by
      linarith [abs_sub_le (knnUniversalRegressor d k n s x) ((k n : ℝ)⁻¹ * Z s) (h x)]
    have hsq : (knnUniversalRegressor d k n s x - h x) ^ 2 ≤
        4 * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2) := by
      rw [← sq_abs (knnUniversalRegressor d k n s x - h x)]
      refine (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans ?_
      nlinarith [sq_nonneg (a1 - a2), sq_nonneg (a1 - a3), sq_nonneg (a1 - a4),
        sq_nonneg (a2 - a3), sq_nonneg (a2 - a4), sq_nonneg (a3 - a4)]
    refine hsq.trans_eq ?_; dsimp [a1, a2, a3, a4]; simp only [mul_pow, sq_abs, inv_pow]; ring
  have hint_N : Integrable (fun s ↦ (N s - θN) ^ 2) P := by
    refine Integrable.of_bound (((measurable_knnBallCount_cast r x).sub
      measurable_const).pow_const 2).aestronglyMeasurable (((n : ℝ) + θN) ^ 2)
        (ae_of_all _ fun s ↦ ?_)
    rw [Real.norm_eq_abs, abs_sq, ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans ?_) 2
    have hcard : N s ≤ (n : ℝ) := by dsimp [N]; exact_mod_cast knnBallCount_le r _ x
    rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (knnExpectedBallCount_nonneg hf n r x)]
    linarith
  have hint_Z : Integrable (fun s ↦ (Z s - θZ) ^ 2) P := by
    refine Integrable.of_bound (((measurable_knnBallObsSum r x).sub
      measurable_const).pow_const 2).aestronglyMeasurable (((n : ℝ) * B + |θZ|) ^ 2) ?_
    filter_upwards [hae_Y] with s hY
    rw [Real.norm_eq_abs, abs_sq, ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add ?_ le_rfl)) 2
    dsimp [Z]; rw [knnBallObsSum_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ hY i).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_ballIndexSet_le r _ x) hB
  have hint_Nc := hint_N.const_mul (4 * (B ^ 2 / (k n : ℝ) ^ 2))
  have hint_Zc := hint_Z.const_mul (4 * (1 / (k n : ℝ) ^ 2))
  have hint_NZ : Integrable (fun s ↦ 4 * (B ^ 2 / (k n : ℝ) ^ 2) * (N s - θN) ^ 2 +
      4 * (1 / (k n : ℝ) ^ 2) * (Z s - θZ) ^ 2) P := hint_Nc.add hint_Zc
  rw [regPointwiseMSE_apply]
  refine (integral_mono_ae (integrable_sq_knnUniversalRegressor_sub k hf hh hM hν n x)
    (hint_NZ.add (integrable_const _)) hpt_bound).trans ?_
  simp_rw [Pi.add_apply]
  rw [integral_add hint_NZ (integrable_const _), integral_add hint_Nc hint_Zc,
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
  have htermN := (mul_le_mul_of_nonneg_left
    (integral_sq_knnBallCount_sub_expected_le hf hh (fun i ↦ (hν i).isProbabilityMeasure) n r x)
    (by positivity : 0 ≤ 4 * (B ^ 2 / (k n : ℝ) ^ 2))).trans_eq
    (by ring : 4 * (B ^ 2 / (k n : ℝ) ^ 2) * θN = 4 * B ^ 2 * (θN / (k n : ℝ) ^ 2))
  have htermZ := (mul_le_mul_of_nonneg_left
    (integral_sq_knnBallObsSum_sub_expected_le hf hh hM hν n r x)
    (by positivity : 0 ≤ 4 * (1 / (k n : ℝ) ^ 2))).trans_eq
    (by ring : 4 * (1 / (k n : ℝ) ^ 2) * (B ^ 2 * θN) = 4 * B ^ 2 * (θN / (k n : ℝ) ^ 2))
  dsimp [N, Z, θN, θZ, B, P] at htermN htermZ ⊢; linarith

/-- **Uniform $L^2$ convergence of `knnUniversalRegressor` on `{x | c₁ ≤ fLim x}`**. -/
theorem tendstoUniformlyOn_regPointwiseMSE_knnUniversalRegressor_of_le {d : ℕ} (hd : 0 < d)
    {f : ℕ → Euc d → ℝ} {fLim h : Euc d → ℝ} {ν : ℕ → Measure ℝ} {k : ℕ → ℕ}
    {M C σSq c₁ : ℝ} (hf : ∀ i, IsProbDensityOn volume (f i)) (hfLim_uc : UniformContinuous fLim)
    (h_cesaro : HasUniformCesaroConvergence f fLim) (hh_uc : UniformContinuous h)
    (hM : ∀ x, |h x| ≤ M) (hν : ∀ i, IsBoundedZeroMeanNoise (ν i) C σSq)
    (hk_top : Tendsto k atTop atTop)
    (hk_ratio : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hkn : ∀ᶠ n in atTop, k n ≤ n) (hc₁ : 0 < c₁) :
    TendstoUniformlyOn (fun n x ↦ regPointwiseMSE (knnUniversalRegressor d k) f h ν n x)
      0 atTop {x | c₁ ≤ fLim x} := by
  have hk_pos : ∀ᶠ n in atTop, 0 < k n := hk_top.eventually_gt_atTop 0
  have hk_conv := tendstoUniformlyOn_knnExpectedBallCount_div_sub_one
    hd hf hfLim_uc h_cesaro hk_pos hk_ratio hc₁
  have hy_conv := tendstoUniformlyOn_knnExpectedBallObsSum_div_sub
    hd hf hfLim_uc h_cesaro hh_uc hM hk_pos hk_ratio hc₁
  let B : ℝ := M + C
  have hB1 : 0 < B ^ 2 + 1 := by positivity
  rw [tendstoUniformlyOn_iff]; intro ε hε
  let δ : ℝ := Real.sqrt (ε / (16 * (B ^ 2 + 1)))
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  have hδ_sq : 4 * (B ^ 2 + 1) * δ ^ 2 = ε / 4 := by
    rw [Real.sq_sqrt (by positivity)]; field_simp [hB1.ne']; ring
  have hk_inv_zero : Tendsto (fun n ↦ (k n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hk_top)
  filter_upwards [(tendstoUniformlyOn_iff.mp hk_conv) (min 1 δ) (lt_min zero_lt_one hδ_pos),
    (tendstoUniformlyOn_iff.mp hy_conv) δ hδ_pos,
    (tendsto_order.mp hk_inv_zero).2 (ε / (64 * (B ^ 2 + 1))) (by positivity),
    hk_pos, hkn] with n hn_k hn_y hn_kinv hn_kpos hn_kle x hx
  let r : ℝ := knnTheoreticalRadius (k n) n fLim x
  let N := knnExpectedBallCount f n r x
  let Z := knnExpectedBallObsSum f h n r x
  have hmse_le := regPointwiseMSE_knnUniversalRegressor_le k hf hh_uc.continuous.measurable hM hν
    hn_kpos hn_kle r x
  have hk_err := hn_k x hx; rw [Real.dist_eq, abs_sub_comm] at hk_err
  have hy_err := hn_y x hx; rw [Real.dist_eq, abs_sub_comm] at hy_err
  have hterm1 : 8 * B ^ 2 * (N / (k n : ℝ) ^ 2) ≤ ε / 4 := by
    rw [show N / (k n : ℝ) ^ 2 = (N / (k n : ℝ)) * (k n : ℝ)⁻¹ by ring]
    refine (mul_le_mul (by linarith : 8 * B ^ 2 ≤ 8 * (B ^ 2 + 1))
      (mul_le_mul (by linarith [(abs_lt.mp (lt_of_lt_of_le hk_err (min_le_left _ _))).2] :
        N / (k n : ℝ) ≤ 2) hn_kinv.le (by positivity) zero_le_two)
      (mul_nonneg (div_nonneg (knnExpectedBallCount_nonneg hf n r x) (Nat.cast_nonneg _))
        (inv_nonneg.mpr (Nat.cast_nonneg _))) (by positivity)).trans_eq ?_
    field_simp [hB1.ne']; ring
  have hterm2 : 4 * B ^ 2 * (N / (k n : ℝ) - 1) ^ 2 ≤ ε / 4 := by
    have hsq : (N / (k n : ℝ) - 1) ^ 2 ≤ δ ^ 2 := by
      rw [← sq_abs (N / (k n : ℝ) - 1)]
      exact pow_le_pow_left₀ (abs_nonneg _) (lt_of_lt_of_le hk_err (min_le_right _ _)).le 2
    exact (mul_le_mul (by linarith : 4 * B ^ 2 ≤ 4 * (B ^ 2 + 1)) hsq (sq_nonneg _)
      (by positivity)).trans_eq hδ_sq
  have hterm3 : 4 * (Z / (k n : ℝ) - h x) ^ 2 ≤ ε / 4 := by
    have hsq : (Z / (k n : ℝ) - h x) ^ 2 ≤ δ ^ 2 := by
      rw [← sq_abs (Z / (k n : ℝ) - h x)]
      exact pow_le_pow_left₀ (abs_nonneg _) hy_err.le 2
    exact (mul_le_mul (by nlinarith [sq_nonneg B] : (4 : ℝ) ≤ 4 * (B ^ 2 + 1)) hsq (sq_nonneg _)
      (by positivity)).trans_eq hδ_sq
  rw [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg,
    abs_of_nonneg (regPointwiseMSE_nonneg _ _ _ _ _ _)]
  dsimp [N, Z, B] at hterm1 hterm2 hterm3; linarith

/-- **Uniform $L^2$ convergence of `knnUniversalRegressor` on `regGoodSet fLim ζ`**. -/
theorem tendstoUniformlyOn_regPointwiseMSE_knnUniversalRegressor_regGoodSet {d : ℕ} (hd : 0 < d)
    {f : ℕ → Euc d → ℝ} {fLim h : Euc d → ℝ} {ν : ℕ → Measure ℝ} {k : ℕ → ℕ}
    {M C σSq ζ : ℝ} (hf : ∀ i, IsProbDensityOn volume (f i)) (hfLim_uc : UniformContinuous fLim)
    (h_cesaro : HasUniformCesaroConvergence f fLim) (hh_uc : UniformContinuous h)
    (hM : ∀ x, |h x| ≤ M) (hν : ∀ i, IsBoundedZeroMeanNoise (ν i) C σSq)
    (hk_top : Tendsto k atTop atTop)
    (hk_ratio : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hkn : ∀ᶠ n in atTop, k n ≤ n) (hζ : 0 < ζ) :
    TendstoUniformlyOn (fun n x ↦ regPointwiseMSE (knnUniversalRegressor d k) f h ν n x)
      0 atTop (regGoodSet fLim ζ) :=
  (tendstoUniformlyOn_regPointwiseMSE_knnUniversalRegressor_of_le hd hf hfLim_uc h_cesaro hh_uc hM
    hν hk_top hk_ratio hkn hζ).mono fun _ hx ↦ (mem_regGoodSet_iff.mp hx).1.le

/-- **Uniform $L^2$ convergence of `knnUniversalRegressor` on `regJointGoodSet fLim h ζ`**. -/
theorem tendstoUniformlyOn_regPointwiseMSE_knnUniversalRegressor_regJointGoodSet {d : ℕ}
    (hd : 0 < d) {f : ℕ → Euc d → ℝ} {fLim h : Euc d → ℝ} {ν : ℕ → Measure ℝ} {k : ℕ → ℕ}
    {M C σSq ζ : ℝ} (hf : ∀ i, IsProbDensityOn volume (f i)) (hfLim_uc : UniformContinuous fLim)
    (h_cesaro : HasUniformCesaroConvergence f fLim) (hh_uc : UniformContinuous h)
    (hM : ∀ x, |h x| ≤ M) (hν : ∀ i, IsBoundedZeroMeanNoise (ν i) C σSq)
    (hk_top : Tendsto k atTop atTop)
    (hk_ratio : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hkn : ∀ᶠ n in atTop, k n ≤ n) (hζ : 0 < ζ) :
    TendstoUniformlyOn (fun n x ↦ regPointwiseMSE (knnUniversalRegressor d k) f h ν n x)
      0 atTop (regJointGoodSet fLim h ζ) :=
  (tendstoUniformlyOn_regPointwiseMSE_knnUniversalRegressor_regGoodSet hd hf hfLim_uc h_cesaro
    hh_uc hM hν hk_top hk_ratio hkn hζ).mono fun _ hx ↦
      mem_regGoodSet_iff.mpr (mem_regJointGoodSet_iff.mp hx).1

end ConcentrationAndMSEBounds

end Papers.arxiv_2404_02262
