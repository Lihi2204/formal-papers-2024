module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victoria Knopova, Yana Mokanu, "On ergodic
   property of the solution to a Lévy-driven SDE", arXiv:2409.01720,
   https://arxiv.org/abs/2409.01720. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_01720/README.md.
-/

public import Papers.arxiv_2409_01720.Lemma1Estimates
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Kernel.Basic

/-!
# Main Ergodicity Criteria for Lévy-Driven SDEs with Unbounded Coefficients

Formalizes Section 2's rate-function properties, Kulik rate eq. (10), joint satisfiability of
Section 2 conditions, and Section 3's repaired Theorem 1 ($\frac{p}{2}$ and Case 2b from
$\frac{p}{4}$) from Knopova–Mokanu (`arXiv:2409.01720`) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2409_01720

open MeasureTheory ProbabilityTheory Filter Bornology
open scoped Topology ENNReal

/-! ### Norm-Like Radial Lyapunov Functions and Power Rate Functions -/

private lemma continuous_radialLyapunov {d : ℕ} {φ : State d → ℝ}
    (hφ : IsSmoothRadialLyapunovBase φ) {p : ℝ} (hp : 0 ≤ p) :
    Continuous (radialLyapunov φ p) := by
  have hcd := ((isSmoothRadialLyapunovBase_def φ).mp hφ).1
  rw [show radialLyapunov φ p = fun x ↦ 1 + φ x ^ p from funext (radialLyapunov_def φ p)]
  exact continuous_const.add (hcd.continuous.rpow_const fun _ ↦ Or.inr hp)

private lemma exists_norm_bound_cobounded {d : ℕ} {P : State d → Prop}
    (hev : ∀ᶠ x in cobounded (State d), P x) : ∃ R : ℝ, ∀ x : State d, R < ‖x‖ → P x := by
  rcases (Metric.isCobounded_iff_closedBall_compl_subset (0 : State d)).mp hev with ⟨R, hR⟩
  exact ⟨R, fun x hx ↦ hR (by simpa [Metric.mem_closedBall, dist_zero_right] using not_le.mpr hx)⟩

/-- The smoothed radial Lyapunov function $V(x) = 1 + \phi^p(x)$ ($p > 0$) is norm-like:
$V(x) \to \infty$ as $\|x\| \to \infty$ and $V$ is bounded above on every compact set. -/
theorem isNormLike_radialLyapunov {d : ℕ} {φ : State d → ℝ}
    (hφ : IsSmoothRadialLyapunovBase φ) {p : ℝ} (hp : 0 < p) :
    IsNormLike (radialLyapunov φ p) := by
  rw [isNormLike_def]
  refine ⟨?_, fun K hK ↦ (hK.image (continuous_radialLyapunov hφ hp.le)).bddAbove⟩
  refine (((tendsto_const_nhds (x := (1 : ℝ))).add_atTop (tendsto_rpow_atTop hp)).comp
    tendsto_norm_cobounded_atTop).congr' ?_
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop (1 : ℝ))] with x hx
  exact (radialLyapunov_eq_of_one_lt_norm hφ p hx).symm

/-- For $K > 0$ and $0 < \gamma \le p$, the power rate function $f(u) = K u^{\gamma/p}$ is a
valid rate function (Section 2). -/
theorem isValidRateFunction_rpow {K γ p : ℝ} (hK : 0 < K) (hγ : 0 < γ) (hγp : γ ≤ p) :
    IsValidRateFunction (fun u ↦ K * u ^ (γ / p)) := by
  have hp : 0 < p := lt_of_lt_of_le hγ hγp
  have hq0 : 0 ≤ γ / p := div_nonneg hγ.le hp.le
  rw [isValidRateFunction_def]
  refine ⟨fun u hu ↦ mul_pos hK (Real.rpow_pos_of_pos (by linarith) _),
    fun u ↦ K * u ^ (γ / p), fun _ _ ↦ rfl,
    fun u hu ↦ mul_nonneg hK.le (Real.rpow_nonneg hu _),
    fun _ hx _ hy hxy ↦ mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hxy hq0) hK.le,
    (Real.concaveOn_rpow hq0 ((div_le_one hp).mpr hγp)).smul hK.le⟩

/-! ### Section 2: Strong Ergodicity, Threshold Balls, and Kulik's Rate Function -/

/-- Non-uniform $\psi$-ergodicity in total variation (eq. (5)) implies strong ergodicity in
total variation (eq. (4)). -/
theorem isStronglyErgodic_of_isPsiErgodic {d : ℕ}
    {P : ℝ → Kernel (State d) (State d)} {π : Measure (State d)} {ψ : ℝ → ℝ}
    (h : IsPsiErgodic P π ψ) : IsStronglyErgodic P π := by
  rcases (isPsiErgodic_def P π ψ).mp h with ⟨hπ, hP, hinv, _, hψ_lim, C, _, htv⟩
  rw [isStronglyErgodic_def]
  refine ⟨hπ, hP, hinv, fun x ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hψ_lim.const_mul (C x)) (Eventually.of_forall fun _ ↦ tvDist_nonneg)
    ((eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦ htv x t ht)⟩

/-- For any norm-like function $V$ on $\mathbb{R}^d$ ($d \ne 0$) and rate function $f$ diverging
to $\infty$, every threshold $2C'$ is exceeded by $f(1 + \inf_{x \notin K} V(x))$ outside a
compact ball $K$ with $K^c \ne \emptyset$ (eq. (8)). -/
theorem exists_compact_two_mul_lt_rate_of_tendsto {d : ℕ} [NeZero d] {V : State d → ℝ}
    {f : ℝ → ℝ} (hV : IsNormLike V) (hf_top : Tendsto f atTop atTop) (C' : ℝ) :
    ∃ K : Set (State d), IsCompact K ∧ Kᶜ.Nonempty ∧ 2 * C' < f (1 + sInf (V '' Kᶜ)) := by
  rw [isNormLike_def] at hV
  rcases (hf_top.eventually (eventually_gt_atTop (2 * C'))).exists_forall_of_atTop with ⟨M, hM⟩
  rcases exists_norm_bound_cobounded (hV.1.eventually (eventually_ge_atTop (M - 1))) with
    ⟨R, hR⟩
  let r := max R 0
  have hK_ne : (Metric.closedBall (0 : State d) r)ᶜ.Nonempty := by
    let x₀ : State d := EuclideanSpace.single (0 : Fin d) (r + 1)
    have hx₀ : ‖x₀‖ = r + 1 := by
      simp [x₀, PiLp.norm_single, Real.norm_of_nonneg (by positivity : 0 ≤ r + 1)]
    refine ⟨x₀, ?_⟩
    rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, hx₀]
    linarith
  have hinf : M - 1 ≤ sInf (V '' (Metric.closedBall (0 : State d) r)ᶜ) :=
    le_csInf (hK_ne.image V) fun _ ⟨x, hx, hVx⟩ ↦ by
      rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
      exact hVx ▸ hR x (lt_of_le_of_lt (le_max_left R 0) hx)
  exact ⟨Metric.closedBall 0 r, isCompact_closedBall 0 r, hK_ne, hM _ (by linarith)⟩

/-- Explicit formula for Kulik's primitive $F(t) = \int_1^t \frac{dw}{K w^q}$ when
$0 < q < 1$ and $t \ge 1$. -/
theorem kulikPrimitive_rpow_eq_of_lt_one {K q : ℝ} (hK : 0 < K) (_hq0 : 0 < q) (hq1 : q < 1)
    {t : ℝ} (ht : 1 ≤ t) :
    kulikPrimitive (fun u ↦ K * u ^ q) t = (t ^ (1 - q) - 1) / (K * (1 - q)) := by
  rw [kulikPrimitive_def, show (∫ w in (1 : ℝ)..t, (K * w ^ q)⁻¹) =
      ∫ w in (1 : ℝ)..t, K⁻¹ * w ^ (-q) from intervalIntegral.integral_congr fun w hw ↦ by
    rw [Set.uIcc_of_le ht] at hw
    rw [mul_inv, Real.rpow_neg (lt_of_lt_of_le zero_lt_one hw.1).le, mul_comm],
    intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith : -1 < -q)),
    Real.one_rpow, show (-q + 1 : ℝ) = 1 - q by ring]
  field_simp [hK.ne', sub_ne_zero.mpr hq1.ne']

/-- Explicit formula for Kulik's primitive $F(t) = \int_1^t \frac{dw}{K w}$ when $q = 1$
and $t \ge 1$. -/
theorem kulikPrimitive_linear_eq {K : ℝ} (hK : 0 < K) {t : ℝ} (ht : 1 ≤ t) :
    kulikPrimitive (fun u ↦ K * u ^ (1 : ℝ)) t = Real.log t / K := by
  rw [kulikPrimitive_def, show (∫ w in (1 : ℝ)..t, (K * w ^ (1 : ℝ))⁻¹) =
      ∫ w in (1 : ℝ)..t, K⁻¹ * w⁻¹ from intervalIntegral.integral_congr fun w _ ↦ by
    rw [Real.rpow_one, mul_inv, mul_comm], intervalIntegral.integral_const_mul,
    integral_inv_of_pos zero_lt_one (lt_of_lt_of_le zero_lt_one ht), div_one]
  field_simp [hK.ne']

/-- For $K > 0$ and $0 < q \le 1$, Kulik's primitive $F(t) = \int_1^t \frac{dw}{K w^q}$ is
strictly increasing on $[1, \infty)$. -/
theorem kulikPrimitive_rpow_strictMonoOn {K q : ℝ} (hK : 0 < K) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    StrictMonoOn (kulikPrimitive (fun u ↦ K * u ^ q)) (Set.Ici 1) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hq1 with rfl | hq_lt
  · rw [kulikPrimitive_linear_eq hK hx, kulikPrimitive_linear_eq hK hy]
    exact div_lt_div_of_pos_right (Real.log_lt_log (by linarith [Set.mem_Ici.mp hx]) hxy) hK
  · rw [kulikPrimitive_rpow_eq_of_lt_one hK hq0 hq_lt hx,
      kulikPrimitive_rpow_eq_of_lt_one hK hq0 hq_lt hy]
    exact div_lt_div_of_pos_right (sub_lt_sub_right
      (Real.rpow_lt_rpow (by linarith [Set.mem_Ici.mp hx]) hxy (sub_pos.mpr hq_lt)) 1)
      (mul_pos hK (sub_pos.mpr hq_lt))

/-- For $K > 0$ and $0 < q \le 1$, Kulik's primitive $F(t) \to \infty$ as $t \to \infty$. -/
theorem tendsto_kulikPrimitive_rpow_atTop {K q : ℝ} (hK : 0 < K) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    Tendsto (kulikPrimitive (fun u ↦ K * u ^ q)) atTop atTop := by
  rcases eq_or_lt_of_le hq1 with rfl | hq_lt
  · exact (Real.tendsto_log_atTop.atTop_div_const hK).congr'
      ((eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦ (kulikPrimitive_linear_eq hK ht).symm)
  · exact (((tendsto_rpow_atTop (sub_pos.mpr hq_lt)).atTop_add tendsto_const_nhds).atTop_div_const
      (mul_pos hK (sub_pos.mpr hq_lt))).congr'
      ((eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦
        (kulikPrimitive_rpow_eq_of_lt_one hK hq0 hq_lt ht).symm)

private lemma continuousOn_kulikPrimitive_rpow {K q : ℝ} (hK : 0 < K) (hq0 : 0 < q)
    (hq1 : q ≤ 1) : ContinuousOn (kulikPrimitive (fun u ↦ K * u ^ q)) (Set.Ici 1) := by
  rcases eq_or_lt_of_le hq1 with rfl | hq_lt
  · exact ContinuousOn.congr (fun t ht ↦ ((Real.continuousAt_log
      (by linarith [Set.mem_Ici.mp ht])).div_const K).continuousWithinAt)
      fun t ht ↦ kulikPrimitive_linear_eq hK ht
  · exact ContinuousOn.congr (fun t ht ↦ (((Real.continuousAt_rpow_const t _ (Or.inl (by
      linarith [Set.mem_Ici.mp ht]))).sub continuousAt_const).div_const _).continuousWithinAt)
      fun t ht ↦ kulikPrimitive_rpow_eq_of_lt_one hK hq0 hq_lt ht

private lemma invFunOn_kulikPrimitive_rpow_ge {K q : ℝ} (hK : 0 < K) (hq0 : 0 < q)
    (hq1 : q ≤ 1) {y : ℝ} (hy : 0 ≤ y) :
    1 ≤ Function.invFunOn (kulikPrimitive (fun u ↦ K * u ^ q)) (Set.Ici 1) y ∧
      kulikPrimitive (fun u ↦ K * u ^ q)
        (Function.invFunOn (kulikPrimitive (fun u ↦ K * u ^ q)) (Set.Ici 1) y) = y := by
  let F := kulikPrimitive (fun u ↦ K * u ^ q)
  rcases ((tendsto_kulikPrimitive_rpow_atTop hK hq0 hq1).eventually
    (eventually_ge_atTop y)).exists_forall_of_atTop with ⟨R₀, hR₀⟩
  have hF1 : F 1 = 0 := by dsimp [F]; rw [kulikPrimitive_def, intervalIntegral.integral_same]
  have hy_mem : y ∈ Set.Icc (F 1) (F (max R₀ 1)) := by
    rw [hF1]; exact ⟨hy, hR₀ (max R₀ 1) (le_max_left R₀ 1)⟩
  rcases intermediate_value_Icc (le_max_right R₀ 1)
      ((continuousOn_kulikPrimitive_rpow hK hq0 hq1).mono Set.Icc_subset_Ici_self) hy_mem with
    ⟨u, hu, hFu⟩
  exact ⟨Set.mem_Ici.mp (Function.invFunOn_mem (s := Set.Ici (1 : ℝ)) ⟨u, hu.1, hFu⟩),
    Function.invFunOn_eq ⟨u, hu.1, hFu⟩⟩

/-- For $K > 0$, $0 < q \le 1$, and $\gamma, \delta > 0$, Kulik's rate function
$\psi(t) = (f(F^{-1}(\gamma t)))^{-\delta}$ is non-negative for all $t \ge 1$. -/
theorem kulikRateFunction_rpow_nonneg {K q γ δ : ℝ}
    (hK : 0 < K) (hq0 : 0 < q) (hq1 : q ≤ 1) (hγ : 0 < γ) (_hδ : 0 < δ) :
    ∀ t ≥ 1, 0 ≤ kulikRateFunction (fun u ↦ K * u ^ q) γ δ t := by
  intro t ht; rw [kulikRateFunction_def]
  have hu := (invFunOn_kulikPrimitive_rpow_ge hK hq0 hq1 (mul_nonneg hγ.le (by linarith))).1
  exact Real.rpow_nonneg (inv_nonneg.mpr (mul_nonneg hK.le (Real.rpow_nonneg (by linarith) _))) _

/-- For $K > 0$, $0 < q \le 1$, and $\gamma, \delta > 0$, Kulik's rate function satisfies
$\psi(t) \to 0$ as $t \to \infty$ (eq. (10)). -/
theorem kulikRateFunction_rpow_tendsto_zero {K q γ δ : ℝ}
    (hK : 0 < K) (hq0 : 0 < q) (hq1 : q ≤ 1) (hγ : 0 < γ) (hδ : 0 < δ) :
    Tendsto (kulikRateFunction (fun u ↦ K * u ^ q) γ δ) atTop (𝓝 0) := by
  let F := kulikPrimitive (fun u ↦ K * u ^ q)
  let G : ℝ → ℝ := fun t ↦ Function.invFunOn F (Set.Ici 1) (γ * t)
  have hG_top : Tendsto G atTop atTop := tendsto_atTop_atTop.mpr fun M ↦
    ⟨max 0 (F (max M 1) / γ), fun t ht ↦ by
      have hFM' : F (max M 1) ≤ γ * t := (div_le_iff₀' hγ).mp (le_trans (le_max_right 0 _) ht)
      obtain ⟨hG1, hFG⟩ := invFunOn_kulikPrimitive_rpow_ge hK hq0 hq1
        (mul_nonneg hγ.le (le_trans (le_max_left 0 _) ht))
      by_contra! hlt
      exact absurd (hFG ▸ kulikPrimitive_rpow_strictMonoOn hK hq0 hq1 hG1 (le_max_right M 1)
        (lt_of_lt_of_le hlt (le_max_left M 1))) (not_lt.mpr hFM')⟩
  rw [show kulikRateFunction (fun u ↦ K * u ^ q) γ δ = fun t ↦ ((K * (G t) ^ q)⁻¹) ^ δ from
    funext fun t ↦ kulikRateFunction_def _ γ δ t]
  simpa [Real.zero_rpow hδ.ne'] using (tendsto_inv_atTop_zero.comp
    ((tendsto_rpow_atTop hq0 |>.comp hG_top).const_mul_atTop hK)).rpow_const (Or.inr hδ.le)

private lemma radialPoly_fderiv_le_zero {x : State 1} (hx0 : x ≠ 0) (hx1 : ‖x‖ ≤ 1) :
    fderiv ℝ (radialLyapunov (smoothRadialBase 1) (1 / 2)) x (-x) ≤ 0 := by
  let P : ℝ → ℝ := fun r ↦ (15 / 8 : ℝ) * r ^ 2 - (5 / 4 : ℝ) * r ^ 4 + (3 / 8 : ℝ) * r ^ 6
  let P' : ℝ → ℝ := fun r ↦ (15 / 4 : ℝ) * r - 5 * r ^ 3 + (9 / 4 : ℝ) * r ^ 5
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hφ_diff : DifferentiableAt ℝ (smoothRadialBase 1) x :=
    (((isSmoothRadialLyapunovBase_def _).mp
      (isSmoothRadialLyapunovBase_smoothRadialBase 1)).1).differentiable (by decide) x
  have hpath1 : HasDerivAt (fun t : ℝ ↦ smoothRadialBase 1 ((1 + t) • x))
      (fderiv ℝ (smoothRadialBase 1) x x) 0 := by
    have hg : HasDerivAt (fun t : ℝ ↦ (1 + t) • x) x 0 := by
      simpa using ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id 0)).smul_const x
    have hφ0 : DifferentiableAt ℝ (smoothRadialBase 1) ((1 + (0 : ℝ)) • x) := by
      simpa using hφ_diff
    exact (hφ0.hasFDerivAt.congr_fderiv (by simp)).comp_hasDerivAt 0 hg
  have hP_deriv (r : ℝ) : HasDerivAt P (P' r) r := (((hasDerivAt_pow 2 r).const_mul
    (15 / 8 : ℝ)).sub ((hasDerivAt_pow 4 r).const_mul (5 / 4 : ℝ)) |>.add
    ((hasDerivAt_pow 6 r).const_mul (3 / 8 : ℝ))).congr_deriv (by dsimp [P']; ring)
  have hpath2 : HasDerivWithinAt (fun t : ℝ ↦ smoothRadialBase 1 ((1 + t) • x))
      (‖x‖ * P' ‖x‖) (Set.Iic 0) 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ P ((1 + t) * ‖x‖)) (‖x‖ * P' ‖x‖) 0 := by
      have hg : HasDerivAt (fun t : ℝ ↦ (1 + t) * ‖x‖) ‖x‖ 0 := by
        simpa using ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id 0)).mul_const ‖x‖
      have hP0 : HasDerivAt P (P' ((1 + (0 : ℝ)) * ‖x‖)) ((1 + (0 : ℝ)) * ‖x‖) := by
        simpa using hP_deriv ‖x‖
      have hc := hP0.comp 0 hg
      change HasDerivAt (fun t : ℝ ↦ P ((1 + t) * ‖x‖)) (P' ((1 + (0 : ℝ)) * ‖x‖) * ‖x‖) 0 at hc
      exact hc.congr_deriv (by simp [mul_comm])
    refine hline.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ (Set.mem_Iic.mpr le_rfl)
    filter_upwards [nhdsWithin_le_nhds (Ico_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one),
      self_mem_nhdsWithin] with t ht ht0
    have hnorm_t : ‖(1 + t) • x‖ = (1 + t) * ‖x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith [ht.1])]
    rw [smoothRadialBase_def, hnorm_t,
      ite_eq_left_iff.mpr fun h ↦ absurd (by nlinarith [show t ≤ 0 from ht0]) h]
  have hderiv_eq : fderiv ℝ (smoothRadialBase 1) x x = ‖x‖ * P' ‖x‖ :=
    (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv _ hpath1.hasDerivWithinAt hpath2
  have hφ_pos : 0 < smoothRadialBase 1 x := by
    rw [smoothRadialBase_def, ite_eq_left_iff.mpr fun h ↦ absurd hx1 h,
      show (15 / 8 : ℝ) * ‖x‖ ^ 2 - (5 / 4 : ℝ) * ‖x‖ ^ 4 + (3 / 8 : ℝ) * ‖x‖ ^ 6 =
        (‖x‖ ^ 2 / 8) * (15 - 10 * ‖x‖ ^ 2 + 3 * ‖x‖ ^ 4) by ring]
    exact mul_pos (div_pos (sq_pos_of_pos hx_pos) (by norm_num))
      (by nlinarith [sq_nonneg (‖x‖ ^ 2 - 1), show ‖x‖ ^ 2 ≤ 1 by nlinarith])
  have hV_deriv : HasFDerivAt (radialLyapunov (smoothRadialBase 1) (1 / 2)) (((1 / 2 : ℝ) *
      smoothRadialBase 1 x ^ (-(1 / 2 : ℝ))) • fderiv ℝ (smoothRadialBase 1) x) x := by
    have hrpow := (Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl hφ_pos.ne')).const_add 1
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num] at hrpow
    rw [show radialLyapunov (smoothRadialBase 1) (1 / 2) =
      fun y ↦ 1 + smoothRadialBase 1 y ^ (1 / 2 : ℝ) from funext (radialLyapunov_def _ _)]
    exact hrpow.comp_hasFDerivAt x hφ_diff.hasFDerivAt
  rw [hV_deriv.fderiv]; simp only [smul_apply, smul_eq_mul, map_neg, hderiv_eq]
  have hP'_nonneg : 0 ≤ P' ‖x‖ := by
    rw [show P' ‖x‖ = (‖x‖ / 4) * (15 - 20 * ‖x‖ ^ 2 + 9 * ‖x‖ ^ 4) by dsimp [P']; ring]
    exact mul_nonneg (by positivity)
      (by nlinarith [sq_nonneg (3 * ‖x‖ ^ 2 - 2), show ‖x‖ ^ 2 ≤ 1 by nlinarith])
  exact neg_nonpos.mpr (mul_nonneg (mul_nonneg (by norm_num)
    (Real.rpow_nonneg hφ_pos.le _)) (mul_nonneg hx_pos.le hP'_nonneg))

private lemma simpleKernel_tvDist_dirac_zero (t : ℝ) (x : State 1) :
    tvDist (ENNReal.ofReal (Real.exp (-max t 0)) • Measure.dirac x +
      ENNReal.ofReal (1 - Real.exp (-max t 0)) • Measure.dirac (0 : State 1))
      (Measure.dirac (0 : State 1)) ≤ 2 * Real.exp (-max t 0) := by
  set b := ENNReal.ofReal (1 - Real.exp (-max t 0))
  set μ := ENNReal.ofReal (Real.exp (-max t 0)) • Measure.dirac x +
    b • Measure.dirac (0 : State 1)
  have hexp_le1 : Real.exp (-max t 0) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [le_max_right t 0])
  have hμ_univ : μ Set.univ = 1 := by
    simp [μ, b, ← ENNReal.ofReal_add (Real.exp_pos _).le (sub_nonneg.mpr hexp_le1)]
  have hfin_μ : IsFiniteMeasure μ := ⟨by rw [hμ_univ]; exact ENNReal.one_lt_top⟩
  have hfin_b : IsFiniteMeasure (b • Measure.dirac (0 : State 1)) := ⟨by simp [b]⟩
  have hb_le1 : b ≤ 1 := ENNReal.ofReal_le_one.mpr (by linarith [Real.exp_pos (-max t 0)])
  have htri := tvDist_triangle μ (b • Measure.dirac (0 : State 1)) (Measure.dirac 0)
  have h1 := tvDist_of_ge (Measure.le_add_left le_rfl : b • Measure.dirac (0 : State 1) ≤ μ)
  have h2 := tvDist_of_le (le_trans (by gcongr : b • Measure.dirac (0 : State 1) ≤
    (1 : ENNReal) • Measure.dirac 0) (one_smul _ _).le)
  have hμr : μ.real Set.univ = 1 := by simp [Measure.real, hμ_univ]
  have hbr : (b • Measure.dirac (0 : State 1)).real Set.univ = 1 - Real.exp (-max t 0) := by
    simp [Measure.real, b, ENNReal.toReal_ofReal (sub_nonneg.mpr hexp_le1)]
  have hdr : (Measure.dirac (0 : State 1)).real Set.univ = 1 := by simp [Measure.real]
  linarith

/-- **Section 2 non-vacuity and joint satisfiability**: on $\mathbb{R}^1$ with
$\ell(x) = -x$, $k = 0$, $\nu = 0$, $V(x) = 1 + \phi(x)^{1/2}$, $\pi = \delta_0$, and
$P_t(x, \cdot) = e^{-\max(t,0)}\delta_x + (1 - e^{-\max(t,0)})\delta_0$, the generator Lyapunov,
discrete Lyapunov (on $\overline{B}(0, 25)$), local Dobrushin, $\psi$-ergodicity ($2e^{-t}$),
and strong ergodicity conditions all hold simultaneously. -/
theorem section2_ergodicity_joint_satisfiability :
    ∃ P : ℝ → Kernel (State 1) (State 1),
      (∀ t x, P t x =
        ENNReal.ofReal (Real.exp (-max t 0)) • Measure.dirac x +
          ENNReal.ofReal (1 - Real.exp (-max t 0)) • Measure.dirac 0) ∧
      SatisfiesGeneratorLyapunov (fun x : State 1 ↦ -x) 0 (0 : Measure (State 1))
        (radialLyapunov (smoothRadialBase 1) (1 / 2)) (fun u ↦ (1 / 4) * u) 1 ∧
      SatisfiesDiscreteLyapunov (P 1) (radialLyapunov (smoothRadialBase 1) (1 / 2))
        (fun u ↦ ((1 - Real.exp (-1)) / 2) * u) 1 (Metric.closedBall 0 25) ∧
      SatisfiesLocalDobrushin (P 1) (Metric.closedBall 0 25) ∧
      IsPsiErgodic P (Measure.dirac (0 : State 1)) (fun t ↦ 2 * Real.exp (-t)) ∧
      IsStronglyErgodic P (Measure.dirac (0 : State 1)) := by
  let hφ := isSmoothRadialLyapunovBase_smoothRadialBase 1
  let V := radialLyapunov (smoothRadialBase 1) (1 / 2)
  let P : ℝ → Kernel (State 1) (State 1) := fun t ↦ Kernel.mk
    (fun x ↦ ENNReal.ofReal (Real.exp (-max t 0)) • Measure.dirac x +
      ENNReal.ofReal (1 - Real.exp (-max t 0)) • Measure.dirac 0)
    (Measure.measurable_of_measurable_coe _ fun s hs ↦ by
      simpa [add_apply, smul_apply] using (((Measure.measurable_coe hs).comp
        Measure.measurable_dirac).const_smul (ENNReal.ofReal (Real.exp (-max t 0)))).add_const _)
  have hP_eq : ∀ t x, P t x = ENNReal.ofReal (Real.exp (-max t 0)) • Measure.dirac x +
      ENNReal.ofReal (1 - Real.exp (-max t 0)) • Measure.dirac 0 := fun _ _ ↦ rfl
  have hab (t : ℝ) : ENNReal.ofReal (Real.exp (-max t 0)) +
      ENNReal.ofReal (1 - Real.exp (-max t 0)) = 1 := by
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (sub_nonneg.mpr
      (Real.exp_le_one_iff.mpr (by linarith [le_max_right t 0])))]; norm_num
  have hP_markov (t : ℝ) : IsMarkovKernel (P t) := ⟨fun x ↦ ⟨by simp [hP_eq, hab t]⟩⟩
  have hP_inv (t : ℝ) : (P t).Invariant (Measure.dirac (0 : State 1)) := by
    change (Measure.dirac (0 : State 1)).bind (P t) = Measure.dirac 0
    rw [Measure.dirac_bind (P t).measurable 0, hP_eq t 0, ← add_smul, hab t, one_smul]
  have hV_norm : IsNormLike V := isNormLike_radialLyapunov hφ (by norm_num)
  have hV_ge1 : ∀ x, 1 ≤ V x := one_le_radialLyapunov hφ (1 / 2)
  have hrate : ∀ {c : ℝ}, 0 < c → IsValidRateFunction (fun u ↦ c * u) := fun hc ↦ by
    simpa using isValidRateFunction_rpow hc zero_lt_one le_rfl
  have hgen : SatisfiesGeneratorLyapunov (fun x : State 1 ↦ -x) 0 (0 : Measure (State 1))
      V (fun u ↦ (1 / 4) * u) 1 := by
    rw [satisfiesGeneratorLyapunov_def]
    refine ⟨zero_lt_one, hV_norm, hrate (by norm_num), hV_ge1, fun x ↦ ?_⟩
    rw [extendedGenerator_def, Measure.restrict_zero, integral_zero_measure, add_zero]
    rcases le_or_gt ‖x‖ 1 with hx1 | hx1
    · have hrp := Real.rpow_le_one (((isSmoothRadialLyapunovBase_def _).mp hφ).2.1 x)
        (le_trans (((isSmoothRadialLyapunovBase_def _).mp hφ).2.2.2 x hx1) hx1)
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have hV_le2 : V x ≤ 2 := by dsimp [V]; rw [radialLyapunov_def]; linarith
      by_cases hx0 : x = 0
      · subst hx0; simp only [neg_zero, map_zero]; linarith
      · exact le_trans (radialPoly_fderiv_le_zero hx0 hx1) (by linarith)
    · have hfd := fderiv_radialLyapunov_of_one_lt_norm hφ (1 / 2) hx1 (-x)
      rw [inner_neg_right, real_inner_self_eq_norm_sq] at hfd
      have hpow : ‖x‖ ^ (1 / 2 - 2 : ℝ) * ‖x‖ ^ 2 = ‖x‖ ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_add (by linarith), Nat.cast_ofNat]; ring_nf
      have hfd' : fderiv ℝ V x (-x) = -(1 / 2 : ℝ) * ‖x‖ ^ (1 / 2 : ℝ) := by
        dsimp [V]; rw [hfd]; nlinarith [hpow]
      have hVx := radialLyapunov_eq_of_one_lt_norm hφ (1 / 2) hx1
      linarith [Real.rpow_nonneg (by linarith : 0 ≤ ‖x‖) (1 / 2 : ℝ)]
  have hexp_m1_lt : Real.exp (-1) < 10 / 27 := by
    rw [Real.exp_neg]
    exact (inv_lt_iff_one_lt_mul₀ (Real.exp_pos 1)).mpr (by linarith [Real.exp_one_gt_d9])
  have hdisc : SatisfiesDiscreteLyapunov (P 1) V (fun u ↦ ((1 - Real.exp (-1)) / 2) * u) 1
      (Metric.closedBall 0 25) := by
    rw [satisfiesDiscreteLyapunov_def]
    have hα_pos : 0 < 1 - Real.exp (-1) := by linarith
    have hint_pt (y : State 1) (c : ℝ) : Integrable V (ENNReal.ofReal c • Measure.dirac y) :=
      (integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top
    refine ⟨zero_lt_one, isCompact_closedBall 0 25, hV_norm, hrate (by positivity), hV_ge1,
      fun x ↦ by rw [hP_eq]; exact (hint_pt x _).add_measure (hint_pt 0 _), fun x ↦ ?_, ?_⟩
    · rw [hP_eq 1 x, show max (1 : ℝ) 0 = 1 by norm_num,
        integral_add_measure (hint_pt x _) (hint_pt 0 _), integral_smul_measure,
        integral_smul_measure, integral_dirac (f := V) x, integral_dirac (f := V) 0,
        ENNReal.toReal_ofReal (Real.exp_pos (-1)).le, ENNReal.toReal_ofReal hα_pos.le]
      have hV0 : V 0 = 1 := by simp [V, radialLyapunov_def, smoothRadialBase_def]
      have hV1 := hV_ge1 x; have hα_lt1 : 1 - Real.exp (-1) < 1 := by linarith [Real.exp_pos (-1)]
      rw [hV0, smul_eq_mul, smul_eq_mul]; nlinarith
    · have hK_ne : (Metric.closedBall (0 : State 1) 25)ᶜ.Nonempty := by
        refine ⟨EuclideanSpace.single (0 : Fin 1) 26, ?_⟩
        rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
        have hsq : ‖EuclideanSpace.single (0 : Fin 1) (26 : ℝ)‖ ^ 2 = 26 ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]; simp
        nlinarith [norm_nonneg (EuclideanSpace.single (0 : Fin 1) (26 : ℝ))]
      have hinf : 6 ≤ sInf (V '' (Metric.closedBall (0 : State 1) 25)ᶜ) :=
        le_csInf (hK_ne.image V) fun _ ⟨x, hx, hVx⟩ ↦ by
          rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
          have hVx' := radialLyapunov_eq_of_one_lt_norm hφ (1 / 2) (by linarith)
          have hsqrt25 : (5 : ℝ) < ‖x‖ ^ (1 / 2 : ℝ) := by
            rw [show (5 : ℝ) = (25 : ℝ) ^ (1 / 2 : ℝ) by norm_num]
            exact Real.rpow_lt_rpow (by norm_num) hx (by norm_num)
          dsimp [V] at hVx ⊢; linarith
      exact ⟨hK_ne, by nlinarith⟩
  have hdob : SatisfiesLocalDobrushin (P 1) (Metric.closedBall 0 25) := by
    rw [satisfiesLocalDobrushin_def]
    refine ⟨4 * Real.exp (-1), by linarith, fun x _ y _ ↦ ?_⟩
    have hbd (z : State 1) : tvDist (P 1 z) (Measure.dirac (0 : State 1)) ≤ 2 * Real.exp (-1) := by
      simpa [hP_eq] using simpleKernel_tvDist_dirac_zero 1 z
    have htri := tvDist_triangle (P 1 x) (Measure.dirac (0 : State 1)) (P 1 y)
    rw [tvDist_comm (Measure.dirac (0 : State 1)) (P 1 y)] at htri
    exact htri.trans (by linarith [hbd x, hbd y])
  have hpsi : IsPsiErgodic P (Measure.dirac (0 : State 1)) (fun t ↦ 2 * Real.exp (-t)) := by
    rw [isPsiErgodic_def]
    refine ⟨inferInstance, fun t _ ↦ hP_markov t, fun t _ ↦ hP_inv t, fun t _ ↦ by positivity,
      by simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (2 : ℝ),
      fun _ ↦ 1, fun _ ↦ zero_le_one, fun x t ht ↦ ?_⟩
    simpa [hP_eq, max_eq_left (by linarith : 0 ≤ t)] using simpleKernel_tvDist_dirac_zero t x
  exact ⟨P, hP_eq, hgen, hdisc, hdob, hpsi, isStronglyErgodic_of_isPsiErgodic hpsi⟩

/-! ### Helper Lemmas for Theorem 1 -/

private lemma phiDrift_nonneg {d : ℕ} (ℓ : State d → State d) (k : State d → State d → State d)
    (ν : Measure (State d)) (p : ℝ) (x : State d) : 0 ≤ phiDrift ℓ k ν p x :=
  phiDrift_def ℓ k ν p x ▸
    mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _) (le_trans (norm_nonneg _) (le_max_left _ _))

private lemma phiBallMinus_nonneg {d : ℕ} (k : State d → State d → State d)
    (ν : Measure (State d)) (p lam : ℝ) (x : State d) : 0 ≤ phiBallMinus k ν p lam x :=
  phiBallMinus_def k ν p lam x ▸ mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _)
    (integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))

private lemma phiLarge_nonneg {d : ℕ} (k : State d → State d → State d) (ν : Measure (State d))
    (p : ℝ) (x : State d) : 0 ≤ phiLarge k ν p x :=
  phiLarge_def k ν p x ▸ integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _

private lemma eventually_lt_of_limsup_coe {α : Type*} {f : α → ℝ} {l : Filter α} {c ε : ℝ}
    (hlim : limsup (fun x ↦ ((f x : ℝ) : EReal)) l = (c : EReal)) (hε : 0 < ε) :
    ∀ᶠ x in l, f x < c + ε :=
  (eventually_lt_of_limsup_lt (by rw [hlim, EReal.coe_lt_coe_iff]; linarith)).mono
    fun _ ↦ EReal.coe_lt_coe_iff.mp

private lemma eventually_gt_of_liminf_coe {α : Type*} {f : α → ℝ} {l : Filter α} {c ε : ℝ}
    (hlim : liminf (fun x ↦ ((f x : ℝ) : EReal)) l = (c : EReal)) (hε : 0 < ε) :
    ∀ᶠ x in l, c - ε < f x :=
  (eventually_lt_of_lt_liminf (by rw [hlim, EReal.coe_lt_coe_iff]; linarith)).mono
    fun _ ↦ EReal.coe_lt_coe_iff.mp

private lemma nonneg_of_limsup_coe_eq {d : ℕ} {f : State d → ℝ} {c : ℝ} (hf : ∀ x, 0 ≤ f x)
    (hlim : limsup (fun x ↦ ((f x : ℝ) : EReal)) (cobounded (State d)) = c) : 0 ≤ c := by
  rcases eq_or_ne (cobounded (State d)) ⊥ with hbot | hne
  · rw [hbot, limsup_bot] at hlim; exact absurd hlim (EReal.bot_ne_coe c)
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have : NeBot (cobounded (State d)) := ⟨hne⟩
    rcases (eventually_lt_of_limsup_coe hlim hε).exists with ⟨x, hx⟩; linarith [hf x]

private lemma exists_small_pos_for_cont_neg {g : ℝ → ℝ} (hg_cont : Continuous g) (hg0 : g 0 < 0) :
    ∃ ε > 0, ε < 1 / 2 ∧ g ε ≤ g 0 / 2 := by
  rcases Metric.eventually_nhds_iff.mp ((hg_cont.tendsto 0).eventually
    (eventually_lt_nhds (by linarith : g 0 < g 0 / 2))) with ⟨r, hr, hball⟩
  set ε := min (r / 2) (1 / 4)
  have hε : 0 < ε := lt_min (by linarith) (by norm_num)
  exact ⟨ε, hε, lt_of_le_of_lt (min_le_right _ _) (by norm_num),
    (hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hε]
               exact lt_of_le_of_lt (min_le_left _ _) (by linarith))).le⟩

private lemma radialLyapunov_rpow_le_two_mul {d : ℕ} {φ : State d → ℝ}
    (hφ : IsSmoothRadialLyapunovBase φ) {p γ : ℝ} (hp : 0 < p) (hγ : 0 ≤ γ) {x : State d}
    (hx : 1 < ‖x‖) : radialLyapunov φ p x ^ (γ / p) ≤ 2 ^ (γ / p) * ‖x‖ ^ γ := by
  rw [radialLyapunov_eq_of_one_lt_norm hφ p hx]
  have h1 : 1 ≤ ‖x‖ ^ p := Real.one_le_rpow hx.le hp.le
  refine (Real.rpow_le_rpow (by positivity) (by linarith : 1 + ‖x‖ ^ p ≤ 2 * ‖x‖ ^ p)
    (div_nonneg hγ hp.le)).trans_eq ?_
  rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (norm_nonneg x) _),
    ← Real.rpow_mul (norm_nonneg x), mul_div_cancel₀ _ hp.ne']

private lemma exists_generatorLyapunov_of_eventually_cobounded_norm_rpow {d : ℕ}
    {ℓ : State d → State d} {k : State d → State d → State d} {ν : Measure (State d)}
    {φ : State d → ℝ} (hφ : IsSmoothRadialLyapunovBase φ) {p γ c K_lb : ℝ} (hp : 0 < p)
    (hγ : 0 < γ) (hc : 0 < c) (hK_lb : 0 < K_lb)
    (hL_bdd : ∀ K : Set (State d), IsCompact K →
      BddAbove (extendedGenerator ℓ k ν (radialLyapunov φ p) '' K))
    (hL_cob : ∀ᶠ x in cobounded (State d),
      extendedGenerator ℓ k ν (radialLyapunov φ p) x ≤ -c * (K_lb * ‖x‖ ^ γ)) :
    (∃ K > 0, ∃ C > 0, ∀ x : State d, extendedGenerator ℓ k ν (radialLyapunov φ p) x ≤
      -K * radialLyapunov φ p x ^ (γ / p) + C) ∧
    (γ ≤ p → ∃ K > 0, ∃ C > 0, SatisfiesGeneratorLyapunov ℓ k ν
      (radialLyapunov φ p) (fun u ↦ K * u ^ (γ / p)) C) := by
  rcases exists_norm_bound_cobounded hL_cob with ⟨R₀, hR₀⟩
  set R := max R₀ 2; have h2pos : 0 < (2 : ℝ) ^ (γ / p) := Real.rpow_pos_of_pos (by norm_num) _
  set K := (c * K_lb) / (2 : ℝ) ^ (γ / p); have hK : 0 < K := div_pos (mul_pos hc hK_lb) h2pos
  have hB_comp : IsCompact (Metric.closedBall (0 : State d) R) := isCompact_closedBall 0 R
  rcases hL_bdd _ hB_comp with ⟨M_L, hM_L⟩
  have hKV_cont : Continuous (fun x : State d ↦ K * radialLyapunov φ p x ^ (γ / p)) :=
    continuous_const.mul ((continuous_radialLyapunov hφ hp.le).rpow_const fun x ↦
      Or.inl (ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_radialLyapunov hφ p x))))
  rcases (hB_comp.image hKV_cont).bddAbove with ⟨M_V, hM_V⟩
  set C := max 1 (M_L + M_V); have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hmain : ∀ x : State d, extendedGenerator ℓ k ν (radialLyapunov φ p) x ≤
      -K * radialLyapunov φ p x ^ (γ / p) + C := fun x ↦ by
    rcases le_or_gt ‖x‖ R with hxR | hxR
    · have hxB : x ∈ Metric.closedBall (0 : State d) R :=
        Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hxR)
      linarith [hM_L ⟨x, hxB, rfl⟩, hM_V ⟨x, hxB, rfl⟩, le_max_right 1 (M_L + M_V)]
    · have hV := radialLyapunov_rpow_le_two_mul hφ hp hγ.le
        (lt_trans (lt_of_lt_of_le (by norm_num) (le_max_right R₀ 2)) hxR)
      have hKV : K * radialLyapunov φ p x ^ (γ / p) ≤ c * (K_lb * ‖x‖ ^ γ) :=
        (mul_le_mul_of_nonneg_left hV hK.le).trans_eq
          (by dsimp [K]; rw [← mul_assoc, div_mul_cancel₀ _ h2pos.ne']; ring)
      linarith [hR₀ x (lt_of_le_of_lt (le_max_left R₀ 2) hxR), hC]
  refine ⟨⟨K, hK, C, hC, hmain⟩, fun hγp ↦ ⟨K, hK, C, hC, ?_⟩⟩
  rw [satisfiesGeneratorLyapunov_def]
  exact ⟨hC, isNormLike_radialLyapunov hφ hp, isValidRateFunction_rpow hK hγ hγp,
    one_le_radialLyapunov hφ p, fun x ↦ (hmain x).trans_eq (by ring)⟩

private lemma theorem1_ergodicity_of_weight_bound {d : ℕ} {ℓ : State d → State d}
    {k : State d → State d → State d} {ν : Measure (State d)} {φ : State d → ℝ}
    (hφ : IsSmoothRadialLyapunovBase φ) {p : ℝ} (hp0 : 0 < p) {w : State d → ℝ} {K_lb γ : ℝ}
    (hK_lb : 0 < K_lb) (hγ : 0 < γ)
    (hR : ∃ R > 1, ∀ x : State d, R ≤ ‖x‖ → K_lb * ‖x‖ ^ γ ≤ w x)
    (hL_bdd : ∀ K : Set (State d), IsCompact K →
      BddAbove (extendedGenerator ℓ k ν (radialLyapunov φ p) '' K))
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg0 : g 0 < 0)
    (hbound : ∀ ε > 0, ε < 1 / 2 → ∀ᶠ x in cobounded (State d),
      0 < w x → extendedGenerator ℓ k ν (radialLyapunov φ p) x ≤ g ε * w x) :
    (∃ K > 0, ∃ C > 0, ∀ x : State d, extendedGenerator ℓ k ν (radialLyapunov φ p) x ≤
      -K * radialLyapunov φ p x ^ (γ / p) + C) ∧
    (γ ≤ p → ∃ K > 0, ∃ C > 0, SatisfiesGeneratorLyapunov ℓ k ν
      (radialLyapunov φ p) (fun u ↦ K * u ^ (γ / p)) C) := by
  rcases exists_small_pos_for_cont_neg hg_cont hg0 with ⟨ε, hε, hε_half, hg_ed⟩
  rcases hR with ⟨R, _, hR_w⟩
  refine exists_generatorLyapunov_of_eventually_cobounded_norm_rpow hφ hp0 hγ
    (by linarith : 0 < -g 0 / 2) hK_lb hL_bdd ?_
  filter_upwards [hbound ε hε hε_half,
    tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop (max R 1))] with x hLx hxR
  have hw_lb : K_lb * ‖x‖ ^ γ ≤ w x := hR_w x (le_trans (le_max_left _ _) hxR)
  have hw_pos : 0 < w x := lt_of_lt_of_le (mul_pos hK_lb
    (Real.rpow_pos_of_pos (by linarith [le_max_right R 1]) _)) hw_lb
  have h1 := le_trans (hLx hw_pos) (mul_le_mul_of_nonneg_right hg_ed hw_pos.le)
  have h2 := mul_le_mul_of_nonpos_left hw_lb (by linarith : g 0 / 2 ≤ 0)
  linarith

private lemma theorem1_ball_ergodicity_core {d : ℕ} {ℓ : State d → State d}
    {k : State d → State d → State d} {ν : Measure (State d)} {φ : State d → ℝ}
    (hφ : IsSmoothRadialLyapunovBase φ) {p lam ζ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hk : ∀ᶠ x in cobounded (State d), Measurable (k x))
    (hint_ann : ∀ᶠ x in cobounded (State d),
      IntegrableOn (k x) (puncturedState d ∩ jumpAnnulus k x 1 ‖x‖) ν)
    (hint_ball2 : ∀ᶠ x in cobounded (State d),
      IntegrableOn (fun u ↦ ‖k x u‖ ^ 2) (puncturedState d ∩ jumpBall k x (‖x‖ ^ lam)) ν)
    (hint_largep : ∀ᶠ x in cobounded (State d),
      IntegrableOn (fun u ↦ ‖k x u‖ ^ p) (puncturedState d ∩ (jumpBall k x ‖x‖)ᶜ) ν)
    (h_drift : ∀ᶠ x in cobounded (State d),
      driftGeneratorPart ℓ k ν (radialLyapunov φ p) x ≤ -p * ζ * phiDrift ℓ k ν p x)
    {C_ball C_tball : ℝ} (hC_ball : constBall k ν p lam = (C_ball : EReal))
    (hC_tball : constTildeBall k ν p lam = (C_tball : EReal))
    {K_ball γ_ball : ℝ} (hball : HasBallPowerLowerBound k ν p lam K_ball γ_ball)
    (hγ_ball : 0 < γ_ball) (hL_bdd : ∀ K : Set (State d), IsCompact K →
      BddAbove (extendedGenerator ℓ k ν (radialLyapunov φ p) '' K))
    {dr_coef : ℝ → ℝ} (hdr_cont : Continuous dr_coef)
    (hdr_bound : ∀ ε > 0, ∀ᶠ x in cobounded (State d), 0 < phiBallMinus k ν p lam x →
      -p * ζ * phiDrift ℓ k ν p x ≤ dr_coef ε * phiBallMinus k ν p lam x)
    (hcond : dr_coef 0 + (p / 2) * (C_ball + p - 2) + 2 * C_tball < 0) :
    (∃ K > 0, ∃ C > 0, ∀ x : State d, extendedGenerator ℓ k ν (radialLyapunov φ p) x ≤
      -K * radialLyapunov φ p x ^ (γ_ball / p) + C) ∧
    (γ_ball ≤ p → ∃ K > 0, ∃ C > 0, SatisfiesGeneratorLyapunov ℓ k ν
      (radialLyapunov φ p) (fun u ↦ K * u ^ (γ_ball / p)) C) := by
  let g : ℝ → ℝ := fun ε ↦
    dr_coef ε + (p / 2) * ((1 + ε) * (C_ball + ε) + (1 - ε) * (p - 2)) + 2 * (C_tball + ε)
  rw [hasBallPowerLowerBound_def] at hball; rw [constBall_def] at hC_ball
  rw [constTildeBall_def] at hC_tball
  refine theorem1_ergodicity_of_weight_bound hφ hp0 hball.1 hγ_ball hball.2 hL_bdd
    (g := g) (by dsimp [g]; fun_prop) (by dsimp [g]; linarith) fun ε hε _ ↦ ?_
  filter_upwards [lemma1_generator_upper_bound_asymptotic ℓ k ν hφ hp0 hp1 hlam0 hlam1 hk
    hint_ann hint_ball2 hint_largep h_drift ε hε, eventually_lt_of_limsup_coe hC_ball hε,
    eventually_lt_of_limsup_coe hC_tball hε, hdr_bound ε hε] with x hLx hcb hctb hdr hbm_pos
  have hbp_le := ((div_lt_iff₀ hbm_pos).mp hcb).le
  have hmax_le := ((div_lt_iff₀ hbm_pos).mp hctb).le
  have htail_le : phiBig k ν p lam x + phiLarge k ν p x ≤
      2 * (C_tball + ε) * phiBallMinus k ν p lam x := by
    linarith [le_max_left (phiBig k ν p lam x) (phiLarge k ν p x),
      le_max_right (phiBig k ν p lam x) (phiLarge k ν p x)]
  have hdr_le := hdr hbm_pos
  have hball_mul := mul_le_mul_of_nonneg_left hbp_le (by positivity : 0 ≤ (p / 2) * (1 + ε))
  dsimp [g]; linarith

/-! ### Repaired Theorem 1: Drift-Induced and Ball-Induced Ergodicity Criteria -/

/-- **Repaired Theorem 1, Case 1 ("Drift-induced" ergodicity, eq. (29))**: under Lemma 1 with
$\zeta > 0$, finite $C^{big}, C^{large}, \tilde{C}^{drift}_\pm$, $\phi^{drift}(x) \ge
K^{drift}\|x\|^{\gamma^{drift}}$, $\mathcal{L} V$ bounded above on compact sets, and
$-p \zeta + \frac{p}{2}(\tilde{C}^{drift}_+ + (p - 2)\tilde{C}^{drift}_-) +
C^{big} + C^{large} < 0$, we obtain $\mathcal{L} V(x) \le -K V(x)^{\gamma^{drift}/p} + C$
(and `SatisfiesGeneratorLyapunov` when $\gamma^{drift} \le p$). -/
theorem theorem1_case1_drift_ergodicity {d : ℕ} {ℓ : State d → State d}
    {k : State d → State d → State d} {ν : Measure (State d)} {φ : State d → ℝ}
    (hφ : IsSmoothRadialLyapunovBase φ) {p lam ζ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (_hζ0 : 0 < ζ)
    (hk : ∀ᶠ x in cobounded (State d), Measurable (k x))
    (hint_ann : ∀ᶠ x in cobounded (State d),
      IntegrableOn (k x) (puncturedState d ∩ jumpAnnulus k x 1 ‖x‖) ν)
    (hint_ball2 : ∀ᶠ x in cobounded (State d),
      IntegrableOn (fun u ↦ ‖k x u‖ ^ 2) (puncturedState d ∩ jumpBall k x (‖x‖ ^ lam)) ν)
    (hint_largep : ∀ᶠ x in cobounded (State d),
      IntegrableOn (fun u ↦ ‖k x u‖ ^ p) (puncturedState d ∩ (jumpBall k x ‖x‖)ᶜ) ν)
    (h_drift : ∀ᶠ x in cobounded (State d),
      driftGeneratorPart ℓ k ν (radialLyapunov φ p) x ≤ -p * ζ * phiDrift ℓ k ν p x)
    {C_big C_large C_tdp C_tdm : ℝ} (hC_big : constBig ℓ k ν p lam = (C_big : EReal))
    (hC_large : constLarge ℓ k ν p = (C_large : EReal))
    (hC_tdp : constTildeDriftPlus ℓ k ν p lam = (C_tdp : EReal))
    (hC_tdm : constTildeDriftMinus ℓ k ν p lam = (C_tdm : EReal))
    {K_drift γ_drift : ℝ} (hdrift : HasDriftPowerLowerBound ℓ k ν p K_drift γ_drift)
    (hγ_drift : 0 < γ_drift) (hL_bdd : ∀ K : Set (State d), IsCompact K →
      BddAbove (extendedGenerator ℓ k ν (radialLyapunov φ p) '' K))
    (hcond : -p * ζ + (p / 2) * (C_tdp + (p - 2) * C_tdm) + C_big + C_large < 0) :
    (∃ K > 0, ∃ C > 0, ∀ x : State d, extendedGenerator ℓ k ν (radialLyapunov φ p) x ≤
      -K * radialLyapunov φ p x ^ (γ_drift / p) + C) ∧
    (γ_drift ≤ p → ∃ K > 0, ∃ C > 0, SatisfiesGeneratorLyapunov ℓ k ν
      (radialLyapunov φ p) (fun u ↦ K * u ^ (γ_drift / p)) C) := by
  let g : ℝ → ℝ := fun ε ↦ -p * ζ +
    (p / 2) * ((1 + ε) * (C_tdp + ε) + (1 - ε) * (p - 2) * (C_tdm - ε)) +
    (C_big + ε) + (C_large + ε)
  rw [hasDriftPowerLowerBound_def] at hdrift; rw [constBig_def] at hC_big
  rw [constLarge_def] at hC_large; rw [constTildeDriftPlus_def] at hC_tdp
  rw [constTildeDriftMinus_def] at hC_tdm
  refine theorem1_ergodicity_of_weight_bound hφ hp0 hdrift.1 hγ_drift hdrift.2 hL_bdd
    (g := g) (by dsimp [g]; fun_prop) (by dsimp [g]; linarith) fun ε hε hε_half ↦ ?_
  filter_upwards [lemma1_generator_upper_bound_asymptotic ℓ k ν hφ hp0 hp1 hlam0 hlam1 hk
    hint_ann hint_ball2 hint_largep h_drift ε hε, eventually_lt_of_limsup_coe hC_big hε,
    eventually_lt_of_limsup_coe hC_large hε, eventually_lt_of_limsup_coe hC_tdp hε,
    eventually_gt_of_liminf_coe hC_tdm hε] with x hLx hbig hlarge htdp htdm hdr_pos
  have hbig_le := ((div_lt_iff₀ hdr_pos).mp hbig).le
  have hlarge_le := ((div_lt_iff₀ hdr_pos).mp hlarge).le
  have htdp_le := ((div_lt_iff₀ hdr_pos).mp htdp).le
  have htdm_ge := ((lt_div_iff₀ hdr_pos).mp htdm).le
  have hb1 := mul_le_mul_of_nonneg_left htdp_le (by positivity : 0 ≤ (p / 2) * (1 + ε))
  have hb2 := mul_le_mul_of_nonpos_left htdm_ge (mul_nonpos_of_nonneg_of_nonpos
    (by linarith : 0 ≤ p / 2) (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith) :
      (1 - ε) * (p - 2) ≤ 0))
  dsimp [g]; linarith

/-- **Repaired Theorem 1, Case 2a ("Ball-induced" ergodicity with $\zeta > 0$, eq. (31))**:
under Lemma 1 with $\zeta > 0$, finite $C^{ball}, \tilde{C}^{ball}, \tilde{C}^{ball}_+$,
$\phi^{ball}_-(x) \ge K^{ball}\|x\|^{\gamma^{ball}}$, $\mathcal{L} V$ bounded above on
compact sets, and $-p \zeta \tilde{C}^{ball}_+ + \frac{p}{2}(C^{ball} + p - 2) +
2\tilde{C}^{ball} < 0$, we obtain $\mathcal{L} V(x) \le -K V(x)^{\gamma^{ball}/p} + C$
(and `SatisfiesGeneratorLyapunov` when $\gamma^{ball} \le p$). -/
theorem theorem1_case2a_ball_ergodicity {d : ℕ} {ℓ : State d → State d}
    {k : State d → State d → State d} {ν : Measure (State d)} {φ : State d → ℝ}
    (hφ : IsSmoothRadialLyapunovBase φ) {p lam ζ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hζ : 0 < ζ)
    (hk : ∀ᶠ x in cobounded (State d), Measurable (k x))
    (hint_ann : ∀ᶠ x in cobounded (State d),
      IntegrableOn (k x) (puncturedState d ∩ jumpAnnulus k x 1 ‖x‖) ν)
    (hint_ball2 : ∀ᶠ x in cobounded (State d),
      IntegrableOn (fun u ↦ ‖k x u‖ ^ 2) (puncturedState d ∩ jumpBall k x (‖x‖ ^ lam)) ν)
    (hint_largep : ∀ᶠ x in cobounded (State d),
      IntegrableOn (fun u ↦ ‖k x u‖ ^ p) (puncturedState d ∩ (jumpBall k x ‖x‖)ᶜ) ν)
    (h_drift : ∀ᶠ x in cobounded (State d),
      driftGeneratorPart ℓ k ν (radialLyapunov φ p) x ≤ -p * ζ * phiDrift ℓ k ν p x)
    {C_ball C_tball C_tbp : ℝ} (hC_ball : constBall k ν p lam = (C_ball : EReal))
    (hC_tball : constTildeBall k ν p lam = (C_tball : EReal))
    (hC_tbp : constTildeBallPlus ℓ k ν p lam = (C_tbp : EReal))
    {K_ball γ_ball : ℝ} (hball : HasBallPowerLowerBound k ν p lam K_ball γ_ball)
    (hγ_ball : 0 < γ_ball) (hL_bdd : ∀ K : Set (State d), IsCompact K →
      BddAbove (extendedGenerator ℓ k ν (radialLyapunov φ p) '' K))
    (hcond : -p * ζ * C_tbp + (p / 2) * (C_ball + p - 2) + 2 * C_tball < 0) :
    (∃ K > 0, ∃ C > 0, ∀ x : State d, extendedGenerator ℓ k ν (radialLyapunov φ p) x ≤
      -K * radialLyapunov φ p x ^ (γ_ball / p) + C) ∧
    (γ_ball ≤ p → ∃ K > 0, ∃ C > 0, SatisfiesGeneratorLyapunov ℓ k ν
      (radialLyapunov φ p) (fun u ↦ K * u ^ (γ_ball / p)) C) := by
  rw [constTildeBallPlus_def] at hC_tbp
  refine theorem1_ball_ergodicity_core hφ hp0 hp1 hlam0 hlam1 hk hint_ann hint_ball2 hint_largep
    h_drift hC_ball hC_tball hball hγ_ball hL_bdd
    (dr_coef := fun ε ↦ -p * ζ * (C_tbp - ε)) (by fun_prop) (fun ε hε ↦ ?_) (by simpa using hcond)
  filter_upwards [eventually_gt_of_liminf_coe hC_tbp hε] with x hx hbm_pos
  exact (mul_le_mul_of_nonpos_left ((lt_div_iff₀ hbm_pos).mp hx).le (by nlinarith)).trans_eq
    (by ring)

/-- **Repaired Theorem 1, Case 2b ("Ball-induced" ergodicity with $\zeta \le 0$, eq. (32))**:
under Lemma 1 with $\zeta \le 0$, finite $C^{ball}, \tilde{C}^{ball}, \tilde{C}^{ball}_-$,
$\phi^{ball}_-(x) \ge K^{ball}\|x\|^{\gamma^{ball}}$, $\mathcal{L} V$ bounded above on
compact sets, and $-p \zeta \tilde{C}^{ball}_- + \frac{p}{2}(C^{ball} + p - 2) +
2\tilde{C}^{ball} < 0$, we obtain $\mathcal{L} V(x) \le -K V(x)^{\gamma^{ball}/p} + C$
(and `SatisfiesGeneratorLyapunov` when $\gamma^{ball} \le p$). -/
theorem theorem1_case2b_ball_ergodicity {d : ℕ} {ℓ : State d → State d}
    {k : State d → State d → State d} {ν : Measure (State d)} {φ : State d → ℝ}
    (hφ : IsSmoothRadialLyapunovBase φ) {p lam ζ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hζ : ζ ≤ 0)
    (hk : ∀ᶠ x in cobounded (State d), Measurable (k x))
    (hint_ann : ∀ᶠ x in cobounded (State d),
      IntegrableOn (k x) (puncturedState d ∩ jumpAnnulus k x 1 ‖x‖) ν)
    (hint_ball2 : ∀ᶠ x in cobounded (State d),
      IntegrableOn (fun u ↦ ‖k x u‖ ^ 2) (puncturedState d ∩ jumpBall k x (‖x‖ ^ lam)) ν)
    (hint_largep : ∀ᶠ x in cobounded (State d),
      IntegrableOn (fun u ↦ ‖k x u‖ ^ p) (puncturedState d ∩ (jumpBall k x ‖x‖)ᶜ) ν)
    (h_drift : ∀ᶠ x in cobounded (State d),
      driftGeneratorPart ℓ k ν (radialLyapunov φ p) x ≤ -p * ζ * phiDrift ℓ k ν p x)
    {C_ball C_tball C_tbm : ℝ} (hC_ball : constBall k ν p lam = (C_ball : EReal))
    (hC_tball : constTildeBall k ν p lam = (C_tball : EReal))
    (hC_tbm : constTildeBallMinus ℓ k ν p lam = (C_tbm : EReal))
    {K_ball γ_ball : ℝ} (hball : HasBallPowerLowerBound k ν p lam K_ball γ_ball)
    (hγ_ball : 0 < γ_ball) (hL_bdd : ∀ K : Set (State d), IsCompact K →
      BddAbove (extendedGenerator ℓ k ν (radialLyapunov φ p) '' K))
    (hcond : -p * ζ * C_tbm + (p / 2) * (C_ball + p - 2) + 2 * C_tball < 0) :
    (∃ K > 0, ∃ C > 0, ∀ x : State d, extendedGenerator ℓ k ν (radialLyapunov φ p) x ≤
      -K * radialLyapunov φ p x ^ (γ_ball / p) + C) ∧
    (γ_ball ≤ p → ∃ K > 0, ∃ C > 0, SatisfiesGeneratorLyapunov ℓ k ν
      (radialLyapunov φ p) (fun u ↦ K * u ^ (γ_ball / p)) C) := by
  rw [constTildeBallMinus_def] at hC_tbm
  refine theorem1_ball_ergodicity_core hφ hp0 hp1 hlam0 hlam1 hk hint_ann hint_ball2 hint_largep
    h_drift hC_ball hC_tball hball hγ_ball hL_bdd
    (dr_coef := fun ε ↦ -p * ζ * (C_tbm + ε)) (by fun_prop) (fun ε hε ↦ ?_) (by simpa using hcond)
  filter_upwards [eventually_lt_of_limsup_coe hC_tbm hε] with x hx hbm_pos
  exact (mul_le_mul_of_nonneg_left ((div_lt_iff₀ hbm_pos).mp hx).le (by nlinarith)).trans_eq
    (by ring)

/-- For $\zeta \le 0$, the source paper's $\frac{p}{4}$ inequality in Theorem 1, Case 2b
(eq. (32)) implies $C^{ball} + p - 2 < 0$ (as $\tilde{C}^{ball}_-, \tilde{C}^{ball} \ge 0$)
and hence implies the repaired $\frac{p}{2}$ condition and conclusion. -/
theorem theorem1_case2b_ball_ergodicity_quarter {d : ℕ} {ℓ : State d → State d}
    {k : State d → State d → State d} {ν : Measure (State d)} {φ : State d → ℝ}
    (hφ : IsSmoothRadialLyapunovBase φ) {p lam ζ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hζ : ζ ≤ 0)
    (hk : ∀ᶠ x in cobounded (State d), Measurable (k x))
    (hint_ann : ∀ᶠ x in cobounded (State d),
      IntegrableOn (k x) (puncturedState d ∩ jumpAnnulus k x 1 ‖x‖) ν)
    (hint_ball2 : ∀ᶠ x in cobounded (State d),
      IntegrableOn (fun u ↦ ‖k x u‖ ^ 2) (puncturedState d ∩ jumpBall k x (‖x‖ ^ lam)) ν)
    (hint_largep : ∀ᶠ x in cobounded (State d),
      IntegrableOn (fun u ↦ ‖k x u‖ ^ p) (puncturedState d ∩ (jumpBall k x ‖x‖)ᶜ) ν)
    (h_drift : ∀ᶠ x in cobounded (State d),
      driftGeneratorPart ℓ k ν (radialLyapunov φ p) x ≤ -p * ζ * phiDrift ℓ k ν p x)
    {C_ball C_tball C_tbm : ℝ} (hC_ball : constBall k ν p lam = (C_ball : EReal))
    (hC_tball : constTildeBall k ν p lam = (C_tball : EReal))
    (hC_tbm : constTildeBallMinus ℓ k ν p lam = (C_tbm : EReal))
    {K_ball γ_ball : ℝ} (hball : HasBallPowerLowerBound k ν p lam K_ball γ_ball)
    (hγ_ball : 0 < γ_ball) (hL_bdd : ∀ K : Set (State d), IsCompact K →
      BddAbove (extendedGenerator ℓ k ν (radialLyapunov φ p) '' K))
    (hcond : -p * ζ * C_tbm + (p / 4) * (C_ball + p - 2) + 2 * C_tball < 0) :
    (∃ K > 0, ∃ C > 0, ∀ x : State d, extendedGenerator ℓ k ν (radialLyapunov φ p) x ≤
      -K * radialLyapunov φ p x ^ (γ_ball / p) + C) ∧
    (γ_ball ≤ p → ∃ K > 0, ∃ C > 0, SatisfiesGeneratorLyapunov ℓ k ν
      (radialLyapunov φ p) (fun u ↦ K * u ^ (γ_ball / p)) C) := by
  have hC_tbm_nn : 0 ≤ C_tbm := nonneg_of_limsup_coe_eq
    (fun x ↦ div_nonneg (phiDrift_nonneg ℓ k ν p x) (phiBallMinus_nonneg k ν p lam x))
    (constTildeBallMinus_def ℓ k ν p lam ▸ hC_tbm)
  have hC_tball_nn : 0 ≤ C_tball := nonneg_of_limsup_coe_eq
    (fun x ↦ div_nonneg (le_max_of_le_right (phiLarge_nonneg k ν p x))
      (phiBallMinus_nonneg k ν p lam x))
    (constTildeBall_def k ν p lam ▸ hC_tball)
  have h1 : 0 ≤ -p * ζ * C_tbm := mul_nonneg (by nlinarith) hC_tbm_nn
  have hq : (p / 4) * (C_ball + p - 2) < 0 := by linarith
  have hneg : C_ball + p - 2 < 0 := (mul_neg_iff.mp hq).elim (fun h ↦ h.2) (fun h ↦ by linarith)
  have hhalf : (p / 2) * (C_ball + p - 2) ≤ (p / 4) * (C_ball + p - 2) := by nlinarith
  exact theorem1_case2b_ball_ergodicity hφ hp0 hp1 hlam0 hlam1 hζ hk hint_ann hint_ball2
    hint_largep h_drift hC_ball hC_tball hC_tbm hball hγ_ball hL_bdd (by linarith)

end Papers.arxiv_2409_01720
