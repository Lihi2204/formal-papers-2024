module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suliang Si, "Increasing stability in the
   n-dimensional inverse source problem with multi-frequencies", arXiv:2402.15976 (v1),
   https://arxiv.org/abs/2402.15976v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15976.RadialShellWave

/-!
# Scaling Homogeneity and Three-Dimensional Counterexamples to Unnormalized Estimates

This module establishes positive-homogeneity scaling laws for the source class $\mathcal{C}_{M, d}$,
radiated Helmholtz solutions, boundary observations, multi-frequency discrepancy, and low-frequency
Fourier energy, and combines them with the explicit three-dimensional radial shell family from
`RadialShellWave` to prove genuine-carrier counterexamples to the unnormalized right-hand sides in
Lemma 3.4 and Theorem 2.1 when $M \ne 1$.

## Main declarations

* `Papers.arxiv_2402_15976.not_lowFreqIntegral_continuation_unnormalized`: for every $R > 0$,
  $K > 0$, $d > 0$, and $C > 0$ in dimension $n = 3$, there exist $M > 0$,
  $f \in \mathcal{C}_{M, d}$, and a multi-frequency radiated wave family $u$ with $\epsilon > 0$
  violating the unnormalized bound $I_1(s) \le C\,M^2\,e^{(2 R + 1) s}\,\epsilon^{2\mu(K, s)}$.
* `Papers.arxiv_2402_15976.not_increasing_stability_unnormalized`: for every $R > 0$, $K > 1$,
  $d > 0$, and $C > 0$ in dimension $n = 3$, there exist $M > 0$, $f \in \mathcal{C}_{M, d}$, and a
  multi-frequency radiated wave family $u$ with $0 < \epsilon < e^{-1}$ violating the unnormalized
  bound
  $\int_{\mathbb{R}^3} \|f\|^2 \le
    C\bigl(\epsilon^2 + M^2 / (K^{2/3}|\ln \epsilon|^{1/4})^{4d-3}\bigr)$.

## Source correspondence

Formalizes the scaling-homogeneity analysis for Lemma 3.4
(`main.tex:377-379`) and Theorem 2.1 (`main.tex:182-189`).

## Formalization Notes

Provides the public `0`-sorry counterexample theorems accompanying the repaired statements in
`Papers/arxiv_2402_15976/MainTheorem.lean`; see `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_15976

open Complex Filter InnerProductSpace Laplacian MeasureTheory Metric Set
open scoped ContDiff ENNReal Real Topology

/-! ### Positive-Homogeneity Scaling Laws -/

private lemma memSourceClass_const_mul {n : ℕ} {R M c : ℝ} {d : ℕ} (hc : 0 < c)
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : MemSourceClass R M d f) :
    MemSourceClass R (c * M) d (fun x ↦ (c : ℂ) * f x) := by
  let E := EuclideanSpace ℝ (Fin n)
  rcases memSourceClass_iff.mp hf with ⟨hsupp, wRe, wIm, hRe, hIm, hnorm⟩
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hsupp_c : tsupport (fun x : E ↦ (c : ℂ) * f x) ⊆ Metric.ball 0 R := by
    have hsup : Function.support (fun x : E ↦ (c : ℂ) * f x) = Function.support f := by
      ext x; simp [hc_ne]
    simpa [tsupport, hsup] using hsupp
  rw [memSourceClass_iff]
  refine ⟨hsupp_c, c • wRe, c • wIm, ?_, ?_, ?_⟩
  · rw [TauCeti.Wkp.value_smul]
    filter_upwards [Lp.coeFn_smul c (TauCeti.Wkp.value (2 * d) wRe), hRe] with x hx1 hx2
    rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]
    simp [Complex.mul_re]
  · rw [TauCeti.Wkp.value_smul]
    filter_upwards [Lp.coeFn_smul c (TauCeti.Wkp.value (2 * d) wIm), hIm] with x hx1 hx2
    rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]
    simp [Complex.mul_im]
  · rw [map_smul, map_smul, norm_smul, norm_smul, Real.norm_of_nonneg hc.le, mul_pow, mul_pow]
    have hm := mul_le_mul_of_nonneg_left hnorm (sq_nonneg c)
    linarith [show c ^ 2 * (‖TauCeti.Wkp.restrictL (le_top : ballOpens n R ≤ ⊤) (2 * d) wRe‖ ^ 2 +
        ‖TauCeti.Wkp.restrictL (le_top : ballOpens n R ≤ ⊤) (2 * d) wIm‖ ^ 2) =
      c ^ 2 * ‖TauCeti.Wkp.restrictL (le_top : ballOpens n R ≤ ⊤) (2 * d) wRe‖ ^ 2 +
        c ^ 2 * ‖TauCeti.Wkp.restrictL (le_top : ballOpens n R ≤ ⊤) (2 * d) wIm‖ ^ 2 by ring,
      show (c * M) ^ 2 = c ^ 2 * M ^ 2 by ring]

private lemma isRadiatedHelmholtzSolution_const_mul {n : ℕ} [NeZero n]
    {R k c : ℝ} (hR : 0 < R) (hk : 0 < k)
    {f u : EuclideanSpace ℝ (Fin n) → ℂ}
    (hsupp : tsupport f ⊆ Metric.ball 0 R)
    (hu : IsRadiatedHelmholtzSolution k f u) :
    IsRadiatedHelmholtzSolution k (fun x ↦ (c : ℂ) * f x) (fun x ↦ (c : ℂ) * u x) ∧
      boundaryObservation R k (fun x ↦ (c : ℂ) * u x) = c ^ 2 * boundaryObservation R k u := by
  let E := EuclideanSpace ℝ (Fin n)
  rcases isRadiatedHelmholtzSolution_iff.mp hu with ⟨hu_c2, hu_pde, hu_rad⟩
  have hcu_c2 : ContDiff ℝ 2 (fun x : E ↦ (c : ℂ) * u x) := contDiff_const.mul hu_c2
  have hrd_scale : ∀ x : E, radialDeriv (fun y ↦ (c : ℂ) * u y) x = (c : ℂ) * radialDeriv u x := by
    intro x
    rw [radialDeriv_apply, radialDeriv_apply]
    have hd := ((hu_c2.differentiable (by norm_num) x).hasFDerivAt.const_mul (c : ℂ)).fderiv
    rw [hd, smul_apply, smul_eq_mul]
  have hrad_c : SatisfiesSommerfeldRadiation k (fun x ↦ (c : ℂ) * u x) := by
    rw [satisfiesSommerfeldRadiation_iff]
    rw [satisfiesSommerfeldRadiation_iff] at hu_rad
    have hcongr : (fun x : E ↦ ‖x‖ ^ (((n : ℝ) - 1) / 2) *
          ‖radialDeriv (fun y ↦ (c : ℂ) * u y) x - Complex.I * (k : ℂ) * ((c : ℂ) * u x)‖) =
        fun x : E ↦ |c| *
          (‖x‖ ^ (((n : ℝ) - 1) / 2) * ‖radialDeriv u x - Complex.I * (k : ℂ) * u x‖) := by
      ext x
      rw [hrd_scale x]
      have h1 : (c : ℂ) * radialDeriv u x - Complex.I * (k : ℂ) * ((c : ℂ) * u x) =
          (c : ℂ) * (radialDeriv u x - Complex.I * (k : ℂ) * u x) := by ring
      rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      ring
    rw [hcongr]
    simpa using hu_rad.const_mul |c|
  have hpde_c : ∀ x : E,
      Δ (fun y ↦ (c : ℂ) * u y) x + (k : ℂ) ^ 2 * ((c : ℂ) * u x) = (c : ℂ) * f x := by
    intro x
    rw [laplacian_eq_sum_coord_second_at hcu_c2.contDiffAt]
    have hsec : ∀ j : Fin n,
        fderiv ℝ (fun y : E ↦ fderiv ℝ (fun z ↦ (c : ℂ) * u z) y (EuclideanSpace.single j 1)) x
          (EuclideanSpace.single j 1) =
          (c : ℂ) * fderiv ℝ (fun y : E ↦ fderiv ℝ u y (EuclideanSpace.single j 1)) x
            (EuclideanSpace.single j 1) := by
      intro j
      let ej := EuclideanSpace.single j (1 : ℝ)
      have h1 : (fun y : E ↦ fderiv ℝ (fun z ↦ (c : ℂ) * u z) y ej) =
          fun y ↦ (c : ℂ) * fderiv ℝ u y ej := by
        ext y
        rw [((hu_c2.differentiable (by norm_num) y).hasFDerivAt.const_mul (c : ℂ)).fderiv,
          smul_apply, smul_eq_mul]
      rw [h1]
      let eval_j : (E →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ ej
      have hd_uj : DifferentiableAt ℝ (fun y : E ↦ fderiv ℝ u y ej) x :=
        (eval_j.contDiff.contDiffAt.comp x (hu_c2.contDiffAt.fderiv_right (by norm_num)))
          |>.differentiableAt one_ne_zero
      rw [(hd_uj.hasFDerivAt.const_mul (c : ℂ)).fderiv, smul_apply,
        smul_eq_mul]
    rw [Finset.sum_congr rfl fun j _ ↦ hsec j, ← Finset.mul_sum,
      ← laplacian_eq_sum_coord_second_at hu_c2.contDiffAt]
    linear_combination (c : ℂ) * hu_pde x
  have hrad_sol : IsRadiatedHelmholtzSolution k (fun x ↦ (c : ℂ) * f x)
      (fun x ↦ (c : ℂ) * u x) :=
    isRadiatedHelmholtzSolution_iff.mpr ⟨hcu_c2, hpde_c, hrad_c⟩
  refine ⟨hrad_sol, ?_⟩
  have hsupp_cf : tsupport (fun x : E ↦ (c : ℂ) * f x) ⊆ Metric.ball 0 R :=
    (closure_mono fun _ hx ↦ right_ne_zero_of_mul hx).trans hsupp
  rw [boundaryObservation_eq_radial_integral hR hk hsupp_cf hrad_sol,
    boundaryObservation_eq_radial_integral hR hk hsupp hu, ← integral_const_mul]
  refine setIntegral_congr_fun Metric.isClosed_sphere.measurableSet fun x _ ↦ ?_
  rw [hrd_scale x, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
    mul_pow, sq_abs]
  ring

private lemma isMultiFreqRadiatedWave_const_mul {n : ℕ} [NeZero n]
    {R K c : ℝ} (hR : 0 < R) (hc : 0 ≤ c)
    {f : EuclideanSpace ℝ (Fin n) → ℂ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℂ}
    (hsupp : tsupport f ⊆ Metric.ball 0 R)
    (hu : IsMultiFreqRadiatedWave R K f u) :
    IsMultiFreqRadiatedWave R K (fun x ↦ (c : ℂ) * f x) (fun k x ↦ (c : ℂ) * u k x) ∧
      multiFreqDiscrepancy R K (fun k x ↦ (c : ℂ) * u k x) =
        c * multiFreqDiscrepancy R K u := by
  rcases isMultiFreqRadiatedWave_iff.mp hu with ⟨hu_rad, hu_int⟩
  have hscale_k : ∀ k ∈ Set.Ioo 0 K,
      IsRadiatedHelmholtzSolution k (fun x ↦ (c : ℂ) * f x) (fun x ↦ (c : ℂ) * u k x) ∧
        boundaryObservation R k (fun x ↦ (c : ℂ) * u k x) =
          c ^ 2 * boundaryObservation R k (u k) :=
    fun k hk ↦ isRadiatedHelmholtzSolution_const_mul hR hk.1 hsupp (hu_rad k hk)
  have hint_c : IntegrableOn
      (fun k ↦ k ^ (n - 1) * boundaryObservation R k (fun x ↦ (c : ℂ) * u k x))
      (Set.Ioo 0 K) volume := by
    have hc_base : IntegrableOn
        (fun k ↦ c ^ 2 * (k ^ (n - 1) * boundaryObservation R k (u k)))
        (Set.Ioo 0 K) volume := hu_int.const_mul (c ^ 2)
    refine hc_base.congr_fun (fun k hk ↦ ?_) measurableSet_Ioo
    dsimp only
    rw [(hscale_k k hk).2]
    ring
  refine ⟨isMultiFreqRadiatedWave_iff.mpr ⟨fun k hk ↦ (hscale_k k hk).1, hint_c⟩, ?_⟩
  rw [multiFreqDiscrepancy_def, multiFreqDiscrepancy_def]
  have hint_eq : (∫ k in Set.Ioo 0 K,
        k ^ (n - 1) * boundaryObservation R k (fun x ↦ (c : ℂ) * u k x)) =
      c ^ 2 * ∫ k in Set.Ioo 0 K, k ^ (n - 1) * boundaryObservation R k (u k) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun k hk ↦ ?_
    rw [(hscale_k k hk).2]
    ring
  rw [hint_eq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

private lemma lowFreqIntegral_and_L2_const_mul {n : ℕ} (c s : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℂ) :
    lowFreqIntegral (fun x ↦ (c : ℂ) * f x) s = c ^ 2 * lowFreqIntegral f s ∧
      (∫ x, ‖(c : ℂ) * f x‖ ^ 2) = c ^ 2 * ∫ x, ‖f x‖ ^ 2 := by
  have hang : ∀ ξ : EuclideanSpace ℝ (Fin n),
      angularFourier (fun x ↦ (c : ℂ) * f x) ξ = (c : ℂ) * angularFourier f ξ := by
    intro ξ
    rw [angularFourier_apply, angularFourier_apply, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
  constructor
  · rw [lowFreqIntegral_def, lowFreqIntegral_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_closedBall fun ξ _ ↦ ?_
    rw [hang ξ, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  · rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

/-! ### Genuine-Carrier 3D Counterexamples to Unnormalized Statements -/

/-- Genuine-carrier 3D counterexample to the unnormalized low-frequency sector continuation bound:
for every $R > 0$, $K > 0$, $d > 0$, and $C > 0$, there exist $M > 0$, $f \in \mathcal{C}_{M, d}$,
and a multi-frequency radiated wave family $u$ on $(0, K)$ with $\epsilon > 0$ such that the
unnormalized inequality $I_1(s) \le C\,M^2\,e^{(2 R + 1) s}\,\epsilon^{2\mu(K, s)}$ fails for some
$s > K$. -/
theorem not_lowFreqIntegral_continuation_unnormalized {R K C : ℝ} {d : ℕ}
    (hR : 0 < R) (hK : 0 < K) (hd : 0 < d) (hC : 0 < C) :
    ∃ (M : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℂ)
      (u : ℝ → EuclideanSpace ℝ (Fin 3) → ℂ),
      0 < M ∧
      0 < multiFreqDiscrepancy R K u ∧
      MemSourceClass R M d f ∧
      IsMultiFreqRadiatedWave R K f u ∧
      ¬ (∀ s > K,
        lowFreqIntegral f s ≤
          C * M ^ 2 * Real.exp ((2 * R + 1) * s) *
            (multiFreqDiscrepancy R K u) ^ (2 * stabilityExponent K s)) := by
  let α₀ : ℝ := 8 * Real.pi * (((0 : ℕ) : ℝ) + 1) / R
  let f₁ := radialShellSource R α₀
  let u₁ := radialShellWave R α₀
  let M₁ := radialShellNormBound R α₀ d
  have hM₁_pos : 0 < M₁ := radialShellNormBound_pos R α₀ d
  have hf₁ : MemSourceClass R M₁ d f₁ := radialShellSource_memSourceClass hR α₀ d
  have hu₁ : IsMultiFreqRadiatedWave R K f₁ u₁ := radialShellWave_isMultiFreqRadiatedWave hR α₀
  have hL2_pos : 0 < ∫ x, ‖f₁ x‖ ^ 2 := radialShellSource_L2_pos hR 0
  obtain ⟨hf₁_int, hf₁_lp, _⟩ := memLp_and_integral_norm_sq_le_of_memSourceClass hf₁
  have h3d : 3 < 4 * d := by omega
  -- Find `s₀ > K` where `lowFreqIntegral f₁ s₀ > 0` using Plancherel + high-frequency tail decay.
  have h2pi_pos : 0 < (2 * Real.pi) ^ 3 := pow_pos (mul_pos two_pos Real.pi_pos) 3
  let E_tot : ℝ := (2 * Real.pi) ^ 3 * ∫ x, ‖f₁ x‖ ^ 2
  have hE_pos : 0 < E_tot := mul_pos h2pi_pos hL2_pos
  let s₀ : ℝ := max (K + 1) (2 * fourierGeomConst 3 R * M₁ ^ 2 / E_tot + 1)
  have hs₀_gt_K : K < s₀ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hs₀_gt1 : 1 < s₀ := by
    have : 1 < K + 1 := by linarith
    exact this.trans_le (le_max_left _ _)
  have hs₀_pos : 0 < s₀ := zero_lt_one.trans hs₀_gt1
  obtain ⟨-, hpl_tot₀, hplan₀⟩ := plancherel_angularFourier_split hf₁_int hf₁_lp s₀
  have hhigh₀ := highFreqIntegral_tail_bound hR hd h3d hf₁ hs₀_pos
  have hs₀_pow_ge : s₀ ≤ s₀ ^ (4 * d - 3) := le_self_pow₀ hs₀_gt1.le (by omega)
  have hhigh₀_lt : highFreqIntegral f₁ s₀ < E_tot := by
    have hle1 : highFreqIntegral f₁ s₀ ≤ fourierGeomConst 3 R * M₁ ^ 2 / s₀ :=
      hhigh₀.trans (div_le_div_of_nonneg_left
        (mul_nonneg (fourierGeomConst_pos hR).le (sq_nonneg M₁)) hs₀_pos hs₀_pow_ge)
    have hs₀_ge_alg : 2 * fourierGeomConst 3 R * M₁ ^ 2 / E_tot < s₀ :=
      lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hlt2 : fourierGeomConst 3 R * M₁ ^ 2 / s₀ < E_tot / 2 := by
      rw [div_lt_iff₀ hs₀_pos]
      have h1 := (div_lt_iff₀ hE_pos).mp hs₀_ge_alg
      nlinarith [fourierGeomConst_pos (n := 3) hR, hM₁_pos, hE_pos]
    linarith
  have hlow₀_pos : 0 < lowFreqIntegral f₁ s₀ := by
    change E_tot = _ at hpl_tot₀
    linarith only [hpl_tot₀, hplan₀, hhigh₀_lt]
  -- Deduce `multiFreqDiscrepancy R K u₁ > 0` from repaired `lowFreqIntegral_sector_continuation`.
  let ε₁ : ℝ := multiFreqDiscrepancy R K u₁
  obtain ⟨hμ₀_pos, _⟩ := stabilityExponent_mem_Ioo hK hs₀_gt_K
  have hε₁_pos : 0 < ε₁ := by
    have hnn : 0 ≤ ε₁ := by dsimp [ε₁]; rw [multiFreqDiscrepancy_def]; exact Real.sqrt_nonneg _
    rcases hnn.eq_or_lt with h0 | hpos
    · exfalso
      have hcont := lowFreqIntegral_sector_continuation hR hM₁_pos hK hf₁ hu₁ hs₀_gt_K
      have hz : (ε₁ / M₁) ^ (2 * stabilityExponent K s₀) = 0 := by
        rw [← h0, zero_div, Real.zero_rpow (by positivity)]
      rw [hz, mul_zero] at hcont
      linarith
    · exact hpos
  -- Choose small scaling factor `c > 0` violating the unnormalized inequality at `s₀`.
  let μ₀ : ℝ := stabilityExponent K s₀
  let Q : ℝ := C * M₁ ^ 2 * Real.exp ((2 * R + 1) * s₀) * ε₁ ^ (2 * μ₀) + 1
  have hQ_pos : 0 < Q := by dsimp [Q]; positivity
  let η : ℝ := lowFreqIntegral f₁ s₀ / (2 * Q)
  have hη_pos : 0 < η := div_pos hlow₀_pos (by positivity)
  let c : ℝ := η ^ ((2 * μ₀)⁻¹)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hη_pos _
  have hc_pow : c ^ (2 * μ₀) = η := by
    dsimp [c]
    rw [← Real.rpow_mul hη_pos.le, inv_mul_cancel₀ (by positivity), Real.rpow_one]
  have hsupp₁ : tsupport f₁ ⊆ Metric.ball 0 R := (memSourceClass_iff.mp hf₁).1
  obtain ⟨hu_c, hdisc_c⟩ := isMultiFreqRadiatedWave_const_mul hR hc_pos.le hsupp₁ hu₁
  refine ⟨c * M₁, fun x ↦ (c : ℂ) * f₁ x, fun k x ↦ (c : ℂ) * u₁ k x,
    mul_pos hc_pos hM₁_pos, ?_, memSourceClass_const_mul hc_pos hf₁, hu_c, ?_⟩
  · rw [hdisc_c]
    exact mul_pos hc_pos hε₁_pos
  · intro hall
    have h_at_s₀ := hall s₀ hs₀_gt_K
    rw [(lowFreqIntegral_and_L2_const_mul c s₀ f₁).1, hdisc_c,
      Real.mul_rpow hc_pos.le hε₁_pos.le, hc_pow] at h_at_s₀
    have hdiv : lowFreqIntegral f₁ s₀ ≤
        (C * M₁ ^ 2 * Real.exp ((2 * R + 1) * s₀) * ε₁ ^ (2 * μ₀)) * η := by
      have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc_pos
      have h1 : c ^ 2 * lowFreqIntegral f₁ s₀ ≤
          c ^ 2 * ((C * M₁ ^ 2 * Real.exp ((2 * R + 1) * s₀) * ε₁ ^ (2 * μ₀)) * η) := by
        linarith [show C * (c * M₁) ^ 2 * Real.exp ((2 * R + 1) * s₀) * (η * ε₁ ^ (2 * μ₀)) =
          c ^ 2 * ((C * M₁ ^ 2 * Real.exp ((2 * R + 1) * s₀) * ε₁ ^ (2 * μ₀)) * η) by ring,
          h_at_s₀]
      exact le_of_mul_le_mul_left h1 hc2_pos
    have hlt_Q : (C * M₁ ^ 2 * Real.exp ((2 * R + 1) * s₀) * ε₁ ^ (2 * μ₀)) * η <
        Q * η := mul_lt_mul_of_pos_right (by dsimp [Q]; linarith) hη_pos
    have hQη : Q * η = lowFreqIntegral f₁ s₀ / 2 := by
      dsimp [η]; field_simp [hQ_pos.ne']
    linarith

/-- Genuine-carrier 3D counterexample to the unnormalized main increasing-stability estimate: for
every $R > 0$, $K > 1$, $d > 0$, and $C > 0$, there exist $M > 0$, $f \in \mathcal{C}_{M, d}$, and
a multi-frequency radiated wave family $u$ on $(0, K)$ with $0 < \epsilon < e^{-1}$ violating
$$\int_{\mathbb{R}^3} \|f(x)\|^2\,dx \le C\left(\epsilon^2 +
  \frac{M^2}{\bigl(K^{2/3}\,|\ln \epsilon|^{1/4}\bigr)^{4 d - 3}}\right).$$ -/
theorem not_increasing_stability_unnormalized {R K C : ℝ} {d : ℕ}
    (hR : 0 < R) (hK : 1 < K) (hd : 0 < d) (hC : 0 < C) :
    ∃ (M : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℂ)
      (u : ℝ → EuclideanSpace ℝ (Fin 3) → ℂ),
      0 < M ∧
      0 < multiFreqDiscrepancy R K u ∧
      multiFreqDiscrepancy R K u < Real.exp (-1) ∧
      MemSourceClass R M d f ∧
      IsMultiFreqRadiatedWave R K f u ∧
      ¬ (∫ x, ‖f x‖ ^ 2 ≤
        C * ((multiFreqDiscrepancy R K u) ^ 2 +
          M ^ 2 / (K ^ ((2 : ℝ) / 3) *
            |Real.log (multiFreqDiscrepancy R K u)| ^ ((1 : ℝ) / 4)) ^ (4 * d - 3))) := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  have hK_pos : 0 < K := zero_lt_one.trans hK
  have h3d : 3 < 4 * d := by omega
  let p : ℕ := 4 * d - 3
  have hp_pos : 0 < p := Nat.sub_pos_of_lt h3d
  -- Uniform `L^2` energy lower bound `c_L2 > 0` across all resonant modes `m`.
  let c_L2 : ℝ := ((volume : Measure E3).toSphere.real Set.univ) * (R / 16)
  have hc_L2_pos : 0 < c_L2 := by
    have : Nontrivial E3 := ⟨0, EuclideanSpace.single 0 1, fun h ↦ by
      have := congrArg (fun v : E3 ↦ v 0) h; simp at this⟩
    have hS : 0 < (volume : Measure E3).toSphere.real Set.univ := by
      rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin]
      have hb : 0 < (volume : Measure E3).real (Metric.ball 0 1) :=
        ENNReal.toReal_pos
          (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩).ne'
          measure_ball_lt_top.ne
      positivity
    exact mul_pos hS (by positivity)
  -- Pick `m : ℕ` large enough that `C * (multiFreqDiscrepancy R K u_m)^2 < c_L2 / 3`.
  obtain ⟨B, hB_pos, hB_decay⟩ := exists_multiFreqDiscrepancy_radialShellWave_le hR hK_pos
  obtain ⟨m, hm_gt⟩ := exists_nat_gt (Real.sqrt (3 * C * B / c_L2))
  let α_m : ℝ := 8 * Real.pi * ((m : ℝ) + 1) / R
  let f₁ := radialShellSource R α_m
  let u₁ := radialShellWave R α_m
  let M₁ := radialShellNormBound R α_m d
  have hM₁_pos : 0 < M₁ := radialShellNormBound_pos R α_m d
  have hf₁ : MemSourceClass R M₁ d f₁ := radialShellSource_memSourceClass hR α_m d
  have hu₁ : IsMultiFreqRadiatedWave R K f₁ u₁ :=
    radialShellWave_isMultiFreqRadiatedWave hR α_m
  have hL2_ge : c_L2 ≤ ∫ x, ‖f₁ x‖ ^ 2 := radialShellSource_L2_ge hR m
  let ε₁ : ℝ := multiFreqDiscrepancy R K u₁
  have hC_ε₁_lt : C * ε₁ ^ 2 < c_L2 / 3 := by
    have hm1_gt : Real.sqrt (3 * C * B / c_L2) < (m : ℝ) + 1 := by linarith
    have hsq_gt : 3 * C * B / c_L2 < ((m : ℝ) + 1) ^ 2 := by
      have h1 := pow_lt_pow_left₀ hm1_gt (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
      rwa [Real.sq_sqrt (by positivity)] at h1
    have hm1_sq_pos : 0 < ((m : ℝ) + 1) ^ 2 := by positivity
    have hCB_lt : C * (B / ((m : ℝ) + 1) ^ 2) < c_L2 / 3 := by
      rw [mul_div_assoc', div_lt_iff₀ hm1_sq_pos]
      have h2 := (div_lt_iff₀ hc_L2_pos).mp hsq_gt
      linarith
    exact (mul_le_mul_of_nonneg_left (hB_decay m) hC.le).trans_lt hCB_lt
  -- Repaired Theorem 2.1 implies `0 < ε₁` since `0 < c_L2 ≤ ∫ ‖f₁‖^2`.
  have hε₁_pos : 0 < ε₁ := by
    have hnn : 0 ≤ ε₁ := by dsimp [ε₁]; rw [multiFreqDiscrepancy_def]; exact Real.sqrt_nonneg _
    rcases hnn.eq_or_lt with h0 | hpos
    · exfalso
      have hmain := main_theorem_increasing_stability hd h3d hR hM₁_pos hK hf₁ hu₁
      change ∫ x, ‖f₁ x‖ ^ 2 ≤ increasingStabilityConst 3 d R *
        (ε₁ ^ 2 + M₁ ^ 2 / (K ^ ((2 : ℝ) / 3) * |Real.log (ε₁ / M₁)| ^ ((1 : ℝ) / 4)) ^ p) at hmain
      rw [← h0, zero_pow two_ne_zero, zero_div, Real.log_zero, abs_zero,
        Real.zero_rpow (by positivity), mul_zero, zero_pow hp_pos.ne', div_zero,
        add_zero, mul_zero] at hmain
      linarith
    · exact hpos
  -- Choose `N ≥ 2` large enough so the logarithmic tail term is also `< c_L2 / 3`.
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((3 * C * M₁ ^ 2 / c_L2 + 1) ^ 4)
  let N : ℕ := N₀ + 2
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by dsimp [N]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) N₀]
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN_quarter_gt : 3 * C * M₁ ^ 2 / c_L2 + 1 < (N : ℝ) ^ ((1 : ℝ) / 4) := by
    have hgt : (3 * C * M₁ ^ 2 / c_L2 + 1) ^ 4 < (N : ℝ) := by
      dsimp [N]; push_cast; linarith
    have h1 := Real.rpow_lt_rpow (by positivity) hgt (by positivity : (0 : ℝ) < 1 / 4)
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity)] at h1
    norm_num at h1
    exact h1
  have htail_lt : C * M₁ ^ 2 / (K ^ ((2 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 4)) ^ p < c_L2 / 3 := by
    have hK23_gt1 : 1 < K ^ ((2 : ℝ) / 3) := Real.one_lt_rpow hK (by positivity)
    have hN14_gt1 : 1 < (N : ℝ) ^ ((1 : ℝ) / 4) := Real.one_lt_rpow hN_gt1 (by positivity)
    have hbase_ge : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ K ^ ((2 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 4) := by
      nlinarith
    have hpow_ge : (N : ℝ) ^ ((1 : ℝ) / 4) ≤
        (K ^ ((2 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 4)) ^ p :=
      hbase_ge.trans (le_self_pow₀ (by linarith) hp_pos.ne')
    have hdiv1 : C * M₁ ^ 2 / (K ^ ((2 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 4)) ^ p ≤
        C * M₁ ^ 2 / (N : ℝ) ^ ((1 : ℝ) / 4) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_ge
    have hdiv2 : C * M₁ ^ 2 / (N : ℝ) ^ ((1 : ℝ) / 4) < c_L2 / 3 := by
      rw [div_lt_iff₀ (by positivity)]
      have h2 : 3 * C * M₁ ^ 2 / c_L2 < (N : ℝ) ^ ((1 : ℝ) / 4) := by linarith
      have h3 := (div_lt_iff₀ hc_L2_pos).mp h2
      linarith
    exact hdiv1.trans_lt hdiv2
  -- Scale `(f₁, u₁)` by `c = exp (-N) / ε₁ > 0` so `multiFreqDiscrepancy = exp (-N) < exp (-1)`.
  let c : ℝ := Real.exp (-(N : ℝ)) / ε₁
  have hc_pos : 0 < c := div_pos (Real.exp_pos _) hε₁_pos
  have hsupp₁ : tsupport f₁ ⊆ Metric.ball 0 R := (memSourceClass_iff.mp hf₁).1
  obtain ⟨hu_c, hdisc_c⟩ := isMultiFreqRadiatedWave_const_mul hR hc_pos.le hsupp₁ hu₁
  have hdisc_val : multiFreqDiscrepancy R K (fun k x ↦ (c : ℂ) * u₁ k x) =
      Real.exp (-(N : ℝ)) := by
    rw [hdisc_c]
    dsimp [c]
    exact div_mul_cancel₀ _ hε₁_pos.ne'
  refine ⟨c * M₁, fun x ↦ (c : ℂ) * f₁ x, fun k x ↦ (c : ℂ) * u₁ k x,
    mul_pos hc_pos hM₁_pos, ?_, ?_, memSourceClass_const_mul hc_pos hf₁, hu_c, ?_⟩
  · rw [hdisc_val]; exact Real.exp_pos _
  · rw [hdisc_val]; exact Real.exp_lt_exp.mpr (by linarith)
  · intro h_unnorm
    have hlog_val : |Real.log (multiFreqDiscrepancy R K (fun k x ↦ (c : ℂ) * u₁ k x))| =
        (N : ℝ) := by
      rw [hdisc_val, Real.log_exp, abs_neg, abs_of_pos hN_pos]
    rw [(lowFreqIntegral_and_L2_const_mul c 0 f₁).2, hlog_val, hdisc_c] at h_unnorm
    have hfactor : C * ((c * ε₁) ^ 2 + (c * M₁) ^ 2 /
          (K ^ ((2 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 4)) ^ p) =
        c ^ 2 * (C * ε₁ ^ 2 + C * M₁ ^ 2 /
          (K ^ ((2 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 4)) ^ p) := by ring
    change c ^ 2 * ∫ x, ‖f₁ x‖ ^ 2 ≤
      C * ((c * ε₁) ^ 2 + (c * M₁) ^ 2 /
        (K ^ ((2 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 4)) ^ p) at h_unnorm
    rw [hfactor] at h_unnorm
    have hcancel := le_of_mul_le_mul_left h_unnorm (sq_pos_of_pos hc_pos)
    linarith [hL2_ge, hC_ε₁_lt, htail_lt, hc_L2_pos]

end Papers.arxiv_2402_15976
