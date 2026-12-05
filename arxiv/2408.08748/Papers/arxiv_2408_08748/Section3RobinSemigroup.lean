module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kayyunnapara Divya Joseph, P. A Dinesh,
   "Initial Boundary Value Problem For A Non-conservative System In Elastodynamics",
   arXiv:2408.08748, https://arxiv.org/abs/2408.08748, DOI:
   https://doi.org/10.1016/S0252-9602(18)30800-2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08748.Section3ConstRobin
public import Papers.arxiv_2408_08748.Section3VaradhanBounds

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.Compact

/-!
# Section 3 (Part III-C): Varadhan Exponential Bounds and Hopf–Cole Potential Convergence

Proves uniform Varadhan exponential upper and lower bounds `robinHeatSolution_varadhan_bounds` and
Hopf–Cole potential convergence `-2 ε log w^ε(x, t₀) → U(x, t₀)`
(`tendsto_hopfCole_potential_robinHeatSolution`) for `robinHeatSolution`.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_08748

open Set Filter Topology MeasureTheory

private lemma burgersVel_piecewise_approx {k : ℝ} {j : ℕ} {u_b : ℝ → ℝ} (hub : Continuous u_b)
    {t₀ δ : ℝ} (ht₀ : 0 < t₀) (hδ : 0 < δ) :
    ∃ (M_bound δ_step : ℝ) (N : ℕ) (βMinus βPlus : ℕ → ℝ),
      0 < M_bound ∧ 0 < δ_step ∧ 0 < N ∧ M_bound * δ_step * t₀ ≤ δ / 2 ∧
      ∀ m < N, ∀ s ∈ Icc (m * (t₀ / N)) ((m + 1) * (t₀ / N)),
        βMinus m ≤ shiftedBurgersVel k j (u_b s) ∧
        shiftedBurgersVel k j (u_b s) ≤ βPlus m ∧
        βPlus m - βMinus m ≤ δ_step ∧ |βMinus m| ≤ M_bound ∧ |βPlus m| ≤ M_bound := by
  have hβ_cont : Continuous (fun s ↦ shiftedBurgersVel k j (u_b s)) := by
    simp_rw [shiftedBurgersVel_def]; exact hub.sub continuous_const
  obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht₀.le)
    (continuous_abs.comp hβ_cont).continuousOn
  set M_b := |shiftedBurgersVel k j (u_b s₀)|; set M_bound := M_b + 1
  have hM_bound : 0 < M_bound := by dsimp [M_bound, M_b]; positivity
  set δ_step := min 1 ((δ / 2) / (M_bound * t₀))
  have hδ_step : 0 < δ_step := lt_min zero_lt_one (by positivity)
  have hδ_err : M_bound * δ_step * t₀ ≤ δ / 2 := by
    have h2 : M_bound * t₀ * δ_step ≤ δ / 2 :=
      (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
    linarith
  obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hβ_cont.continuousOn)
    (δ_step / 2) (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (t₀ / η)
  set N := N₀ + 1; have hN : 0 < N := Nat.succ_pos N₀; set Δt := t₀ / N
  have hΔt_pos : 0 < Δt := div_pos ht₀ (Nat.cast_pos.mpr hN)
  have hN0_le : t₀ / η < (N : ℝ) :=
    lt_of_lt_of_le hN₀ (by dsimp [N]; exact_mod_cast Nat.le_succ N₀)
  have hΔt_lt : Δt < η := (div_lt_iff₀ (Nat.cast_pos.mpr hN)).mpr
    (by rw [mul_comm]; exact (div_lt_iff₀ hη_pos).mp hN0_le)
  let βMinus : ℕ → ℝ := fun m ↦
    if m < N then shiftedBurgersVel k j (u_b (m * Δt)) - δ_step / 2 else 0
  let βPlus : ℕ → ℝ := fun m ↦
    if m < N then shiftedBurgersVel k j (u_b (m * Δt)) + δ_step / 2 else 0
  refine ⟨M_bound, δ_step, N, βMinus, βPlus, hM_bound, hδ_step, hN, hδ_err, fun m hm s hs ↦ ?_⟩
  have hmN_le : (m : ℝ) + 1 ≤ N := by exact_mod_cast hm
  have h_end : ((m : ℝ) + 1) * Δt ≤ t₀ :=
    (mul_le_mul_of_nonneg_right hmN_le hΔt_pos.le).trans_eq
      (mul_div_cancel₀ t₀ (Nat.cast_ne_zero.mpr hN.ne'))
  have hm_t₀ : (m : ℝ) * Δt ∈ Icc 0 t₀ := ⟨by positivity, by linarith⟩
  have hs_t₀ : s ∈ Icc 0 t₀ := ⟨le_trans hm_t₀.1 hs.1, hs.2.trans h_end⟩
  have hdist : dist s ((m : ℝ) * Δt) < η := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]; linarith [hs.2]
  have hdiff' : |shiftedBurgersVel k j (u_b s) - shiftedBurgersVel k j (u_b ((m : ℝ) * Δt))| ≤
      δ_step / 2 := by
    rw [← Real.dist_eq]; exact (hη s hs_t₀ ((m : ℝ) * Δt) hm_t₀ hdist).le
  have hdiff := abs_le.mp hdiff'
  have hbm : -M_b ≤ shiftedBurgersVel k j (u_b ((m : ℝ) * Δt)) ∧
      shiftedBurgersVel k j (u_b ((m : ℝ) * Δt)) ≤ M_b := by
    have h := hs₀ hm_t₀; dsimp only [Function.comp_def] at h; exact abs_le.mp h
  have hδ_le1 : δ_step ≤ 1 := min_le_left _ _
  dsimp only [βMinus, βPlus, M_bound]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h, ite_eq_left_iff.mpr fun h ↦ absurd hm h]
  exact ⟨by linarith, by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩⟩

private lemma robinHeatSolution_discrete_upper {k M₀ : ℝ} {j : ℕ} {u₀ u_b : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) (hub : Continuous u_b)
    {t₀ : ℝ} (ht₀ : 0 < t₀) {N : ℕ} (hN : 0 < N) (βMinus βPlus : ℕ → ℝ)
    (hbounds : ∀ m < N, ∀ s ∈ Icc (m * (t₀ / N)) ((m + 1) * (t₀ / N)),
      βMinus m ≤ shiftedBurgersVel k j (u_b s) ∧ shiftedBurgersVel k j (u_b s) ≤ βPlus m) :
    ∀ m : ℕ, m ≤ N → ∃ C ≥ 0, ∀ ε ∈ Ioo 0 1, ∀ x ≥ 0,
      0 ≤ robinHeatSolution k j u₀ u_b ε x (m * (t₀ / N)) ∧
      robinHeatSolution k j u₀ u_b ε x (m * (t₀ / N)) ≤
        (C / ε ^ m) * (1 + x) ^ m *
          Real.exp (-discreteActionIter βPlus (t₀ / N) (initialPotential k j u₀) m x /
            (2 * ε)) := by
  set Δt := t₀ / N; have hΔt_pos : 0 < Δt := div_pos ht₀ (Nat.cast_pos.mpr hN)
  intro m; induction m with
  | zero =>
    intro _
    refine ⟨1, zero_le_one, fun ε hε x hx ↦ ⟨robinHeatSolution_nonneg_of_comparison hu₀ hub hε.1
      hx (by simp), ?_⟩⟩
    simp only [Nat.cast_zero, zero_mul, pow_zero, div_one, one_mul, discreteActionIter_zero]
    rw [robinHeatSolution_initial k j u₀ u_b ε x hx, initialHeatExtension_def, abs_of_nonneg hx]
  | succ m ih =>
    intro hmN; have hm_lt : m < N := Nat.lt_of_succ_le hmN
    obtain ⟨C_m, hC_m, ih_m⟩ := ih hm_lt.le
    obtain ⟨L_m, _, hL_m, hLip_m, hLow_m⟩ :=
      discreteActionIter_lip_and_low (k := k) (j := j) hu₀ hΔt_pos βPlus m
    obtain ⟨C_fac, _, hlap⟩ := laplace_step_upper (β := βPlus m) hΔt_pos hL_m hLip_m hLow_m m
    set A_m := 2 / Real.sqrt (4 * Real.pi * Δt) + |βPlus m|
    refine ⟨C_fac * A_m * C_m, by positivity, fun ε hε x hx ↦
      ⟨robinHeatSolution_nonneg_of_comparison hu₀ hub hε.1 hx (by positivity), ?_⟩⟩
    have hKer_up : ∀ z ≥ 0, ∀ y ≥ 0, 0 ≤ constRobinHeatKernel ε (βPlus m) z y Δt ∧
        constRobinHeatKernel ε (βPlus m) z y Δt ≤ (A_m / ε) *
          Real.exp (-constCombinedAction (βPlus m) z y Δt / (2 * ε)) := fun z hz y hy ↦ by
      refine ⟨(constRobinHeatKernel_pos hε.1 hΔt_pos (βPlus m) hz hy).le,
        (constRobinHeatKernel_upper hε.1 hΔt_pos (βPlus m) hz hy).trans ?_⟩
      have hinv_le : (Real.sqrt ε)⁻¹ ≤ ε⁻¹ :=
        inv_anti₀ hε.1 (Real.le_sqrt_of_sq_le (by nlinarith [hε.1, hε.2]))
      have hsqrt_eq : Real.sqrt (4 * Real.pi * ε * Δt) =
          Real.sqrt (4 * Real.pi * Δt) * Real.sqrt ε := by
        rw [show 4 * Real.pi * ε * Δt = (4 * Real.pi * Δt) * ε by ring,
          Real.sqrt_mul (by positivity)]
      have hpre : 2 / Real.sqrt (4 * Real.pi * ε * Δt) + |βPlus m| / ε ≤ A_m / ε := by
        rw [hsqrt_eq, div_mul_eq_div_div, div_eq_mul_inv (2 / Real.sqrt (4 * Real.pi * Δt))
          (Real.sqrt ε), div_eq_mul_inv |βPlus m| ε, div_eq_mul_inv A_m ε]
        dsimp only [A_m]
        linarith [mul_le_mul_of_nonneg_left hinv_le
          (by positivity : 0 ≤ 2 / Real.sqrt (4 * Real.pi * Δt))]
      exact mul_le_mul_of_nonneg_right hpre (Real.exp_pos _).le
    have hlap_x := hlap hε (div_nonneg (by dsimp [A_m]; positivity) hε.1.le)
      (div_nonneg hC_m (pow_nonneg hε.1.le m)) (ih_m ε hε) hKer_up
      (fun z _ ↦ (continuous_constRobinHeatKernel_y ε (βPlus m) z Δt).continuousOn)
      ((continuousOn_robinHeatSolution (k := k) (j := j) hu₀ hub hε.1).comp
        (continuousOn_id.prodMk continuousOn_const)
        fun y hy ↦ ⟨hy, mul_nonneg (Nat.cast_nonneg m) hΔt_pos.le⟩) x hx
    have hs_m := (robinHeatSolution_one_step_sandwich (k := k) (j := j) hu₀ hub hε.1
      (t₁ := (m : ℝ) * Δt) (mul_nonneg (Nat.cast_nonneg m) hΔt_pos.le) hΔt_pos
      (fun s hs ↦ hbounds m hm_lt s ⟨hs.1, by linarith [hs.2]⟩)
      x hx Δt ⟨hΔt_pos.le, le_rfl⟩).2
    rw [← constRobinSol_of_pos hΔt_pos] at hlap_x
    rw [show ((m + 1 : ℕ) : ℝ) * Δt = (m : ℝ) * Δt + Δt by rw [Nat.cast_add, Nat.cast_one]; ring]
    refine hs_m.trans (hlap_x.2.trans_eq ?_)
    rw [discreteActionIter_succ, pow_succ]; field_simp [hε.1.ne']; ring

private lemma robinHeatSolution_discrete_lower {k M₀ : ℝ} {j : ℕ} {u₀ u_b : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) (hub : Continuous u_b)
    {t₀ : ℝ} (ht₀ : 0 < t₀) {N : ℕ} (hN : 0 < N) (βMinus βPlus : ℕ → ℝ)
    (hbounds : ∀ m < N, ∀ s ∈ Icc (m * (t₀ / N)) ((m + 1) * (t₀ / N)),
      βMinus m ≤ shiftedBurgersVel k j (u_b s) ∧ shiftedBurgersVel k j (u_b s) ≤ βPlus m) :
    ∀ m : ℕ, m ≤ N → ∀ R' > 0, ∀ δ' > 0, ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ x ∈ Icc 0 R',
      Real.exp (-(discreteActionIter βMinus (t₀ / N) (initialPotential k j u₀) m x + δ') /
        (2 * ε)) ≤ robinHeatSolution k j u₀ u_b ε x (m * (t₀ / N)) := by
  set Δt := t₀ / N; have hΔt_pos : 0 < Δt := div_pos ht₀ (Nat.cast_pos.mpr hN)
  intro m; induction m with
  | zero =>
    intro _ R' _ δ' hδ'
    refine ⟨1, zero_lt_one, fun ε hε x hx ↦ ?_⟩
    simp only [Nat.cast_zero, zero_mul, discreteActionIter_zero]
    rw [robinHeatSolution_initial k j u₀ u_b ε x hx.1, initialHeatExtension_def, abs_of_nonneg hx.1]
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) (mul_pos two_pos hε.1).le)
  | succ m ih =>
    intro hmN R' hR' δ' hδ'; have hm_lt : m < N := Nat.lt_of_succ_le hmN
    obtain ⟨L_m, _, hL_m, hLip_m, hLow_m⟩ :=
      discreteActionIter_lip_and_low (k := k) (j := j) hu₀ hΔt_pos βMinus m
    obtain ⟨ε₁, hε₁_pos, hε₁⟩ := laplace_step_lower (β := βMinus m) hΔt_pos hL_m hLip_m hLow_m
      (fun ε x y ↦ constRobinHeatKernel ε (βMinus m) x y Δt)
      (fun ε y ↦ robinHeatSolution k j u₀ u_b ε y (m * Δt))
      (fun ε hε x hx y hy ↦ (constRobinHeatKernel_pos hε.1 hΔt_pos (βMinus m) hx hy).le)
      (fun ε hε y hy ↦ robinHeatSolution_nonneg_of_comparison hu₀ hub hε.1 hy (by positivity))
      (fun ε hε x _ ↦ by
        obtain ⟨C_φ, A_φ, hC_φ, hA_φ, hbd_φ⟩ := robinHeatSolution_exp_growth (k := k) (j := j)
          hu₀ hub hε.1 (T := max 1 ((m : ℝ) * Δt))
          (lt_of_lt_of_le zero_lt_one (le_max_left 1 _))
        exact constRobinSol_integrableOn hε.1 hC_φ.le hA_φ.le
          ((continuousOn_robinHeatSolution (k := k) (j := j) hu₀ hub hε.1).comp
            (continuousOn_id.prodMk continuousOn_const)
            fun y hy ↦ ⟨hy, mul_nonneg (Nat.cast_nonneg m) hΔt_pos.le⟩)
          (fun y hy ↦ hbd_φ y hy _ ⟨by positivity, le_max_right _ _⟩) x hΔt_pos)
      (fun R'' hR'' ↦ constRobinHeatKernel_lower (βMinus m) hΔt_pos hR'')
      (ih hm_lt.le) R' hR' δ' hδ'
    refine ⟨min 1 ε₁, lt_min zero_lt_one hε₁_pos, fun ε hε x hx ↦ ?_⟩
    have hlap := hε₁ ε ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_right _ _)⟩ x hx
    rw [← constRobinSol_of_pos hΔt_pos] at hlap
    have hs_m := (robinHeatSolution_one_step_sandwich (k := k) (j := j) hu₀ hub hε.1
      (t₁ := (m : ℝ) * Δt) (mul_nonneg (Nat.cast_nonneg m) hΔt_pos.le) hΔt_pos
      (fun s hs ↦ hbounds m hm_lt s ⟨hs.1, by linarith [hs.2]⟩)
      x hx.1 Δt ⟨hΔt_pos.le, le_rfl⟩).1
    rw [discreteActionIter_succ,
      show ((m + 1 : ℕ) : ℝ) * Δt = (m : ℝ) * Δt + Δt by rw [Nat.cast_add, Nat.cast_one]; ring]
    exact hlap.trans hs_m

/-- Uniform Varadhan exponential sandwich bounds for `robinHeatSolution` on `[0, R]` at fixed
`t₀ > 0` as `ε → 0⁺`. -/
theorem robinHeatSolution_varadhan_bounds {k M₀ : ℝ} {j : ℕ} {u₀ u_b : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) (hub : Continuous u_b)
    {R t₀ δ : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀) (hδ : 0 < δ) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ x ∈ Icc 0 R,
      Real.exp (-(variationalPotential k j u₀ u_b x t₀ + δ) / (2 * ε)) ≤
        robinHeatSolution k j u₀ u_b ε x t₀ ∧
      robinHeatSolution k j u₀ u_b ε x t₀ ≤
        Real.exp (-(variationalPotential k j u₀ u_b x t₀ - δ) / (2 * ε)) := by
  obtain ⟨M_bound, δ_step, N, βMinus, βPlus, hMb, hδs, hN, hδ_err, hbounds⟩ :=
    burgersVel_piecewise_approx (k := k) (j := j) hub ht₀ hδ
  have hVP_sand := discreteActionIter_sandwich hu₀ hub ht₀ hMb.le hδs.le hN
    βMinus βPlus hbounds N (Nat.succ_le_of_lt hN) le_rfl
  have hNΔt : (N : ℝ) * (t₀ / N) = t₀ := mul_div_cancel₀ t₀ (Nat.cast_ne_zero.mpr hN.ne')
  obtain ⟨C_N, hC_N, hU_N⟩ := robinHeatSolution_discrete_upper hu₀ hub ht₀ hN βMinus βPlus
    (fun m hm s hs ↦ ⟨(hbounds m hm s hs).1, (hbounds m hm s hs).2.1⟩) N le_rfl
  obtain ⟨ε_lo, hε_lo_pos, hε_lo⟩ := robinHeatSolution_discrete_lower hu₀ hub ht₀ hN βMinus βPlus
    (fun m hm s hs ↦ ⟨(hbounds m hm s hs).1, (hbounds m hm s hs).2.1⟩) N le_rfl R hR (δ / 2)
    (by positivity)
  set C_tot := C_N * (1 + R) ^ N + 1
  set ε_up := min 1 ((δ / 4) ^ (N + 1) / (((N + 1).factorial : ℝ) * C_tot))
  have hε_up_pos : 0 < ε_up := lt_min zero_lt_one (by positivity)
  refine ⟨min ε_up ε_lo, lt_min hε_up_pos hε_lo_pos, fun ε hε x hx ↦ ?_⟩
  have hε_in1 : ε ∈ Ioo 0 1 := ⟨hε.1, lt_of_lt_of_le (lt_of_lt_of_le hε.2 (min_le_left _ _))
    (min_le_left _ _)⟩
  have hε_in_up : ε ≤ (δ / 4) ^ (N + 1) / (((N + 1).factorial : ℝ) * C_tot) :=
    (lt_of_lt_of_le hε.2 (min_le_left _ _)).le.trans (min_le_right _ _)
  have hVP_x := hVP_sand x hx.1; rw [hNΔt] at hVP_x
  constructor
  · have hlo_x := hε_lo ε ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_right _ _)⟩ x hx
    rw [hNΔt] at hlo_x
    exact (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith [hVP_x.2])
      (mul_pos two_pos hε.1).le)).trans hlo_x
  · have hup_x := (hU_N ε hε_in1 x hx.1).2; rw [hNΔt] at hup_x
    have hpow_le : C_N * (1 + x) ^ N / ε ^ N ≤ Real.exp (δ / (4 * ε)) := by
      have hC_le : C_N * (1 + x) ^ N ≤ C_tot := by
        have h1 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (show 0 ≤ 1 + x by linarith [hx.1])
            (show 1 + x ≤ 1 + R by linarith [hx.2]) N) hC_N
        dsimp only [C_tot]; linarith
      have hCtot_le : C_tot ≤ (δ / 4) ^ (N + 1) / (((N + 1).factorial : ℝ) * ε) := by
        have hmul := (le_div_iff₀ (by positivity : 0 < ((N + 1).factorial : ℝ) * C_tot)).mp
          hε_in_up
        rw [le_div_iff₀ (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) hε.1)]
        linarith [show C_tot * (((N + 1).factorial : ℝ) * ε) =
          ε * (((N + 1).factorial : ℝ) * C_tot) by ring]
      have hdiv_eq : (δ / (4 * ε)) ^ (N + 1) / ((N + 1).factorial : ℝ) =
          ((δ / 4) ^ (N + 1) / (((N + 1).factorial : ℝ) * ε)) / ε ^ N := by
        rw [div_pow, show (4 * ε) ^ (N + 1) = (4 : ℝ) ^ (N + 1) * ε * ε ^ N by
          rw [mul_pow, pow_succ]; ring, div_pow]
        field_simp [hε.1.ne']
      calc C_N * (1 + x) ^ N / ε ^ N ≤ C_tot / ε ^ N :=
            div_le_div_of_nonneg_right hC_le (pow_nonneg hε.1.le N)
        _ ≤ ((δ / 4) ^ (N + 1) / (((N + 1).factorial : ℝ) * ε)) / ε ^ N :=
            div_le_div_of_nonneg_right hCtot_le (pow_nonneg hε.1.le N)
        _ = (δ / (4 * ε)) ^ (N + 1) / ((N + 1).factorial : ℝ) := hdiv_eq.symm
        _ ≤ Real.exp (δ / (4 * ε)) :=
            Real.pow_div_factorial_le_exp (x := δ / (4 * ε))
              (div_nonneg hδ.le (mul_pos (by norm_num) hε.1).le) (N + 1)
    have hexp_le : Real.exp (-discreteActionIter βPlus (t₀ / N) (initialPotential k j u₀) N x /
          (2 * ε)) ≤
        Real.exp (-(variationalPotential k j u₀ u_b x t₀ - δ / 2) / (2 * ε)) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith [hVP_x.1])
        (mul_pos two_pos hε.1).le)
    have hmul_eq : (C_N / ε ^ N) * (1 + x) ^ N *
        Real.exp (-discreteActionIter βPlus (t₀ / N) (initialPotential k j u₀) N x / (2 * ε)) =
        (C_N * (1 + x) ^ N / ε ^ N) *
          Real.exp (-discreteActionIter βPlus (t₀ / N) (initialPotential k j u₀) N x / (2 * ε)) :=
      by ring
    calc robinHeatSolution k j u₀ u_b ε x t₀
        ≤ (C_N * (1 + x) ^ N / ε ^ N) *
            Real.exp (-discreteActionIter βPlus (t₀ / N) (initialPotential k j u₀) N x /
              (2 * ε)) := by linarith [hmul_eq]
      _ ≤ Real.exp (δ / (4 * ε)) *
            Real.exp (-(variationalPotential k j u₀ u_b x t₀ - δ / 2) / (2 * ε)) :=
          mul_le_mul hpow_le hexp_le (Real.exp_pos _).le (by positivity)
      _ = Real.exp (-(variationalPotential k j u₀ u_b x t₀ - δ) / (2 * ε)) := by
          rw [← Real.exp_add]; congr 1; ring

/-- Uniform and pointwise Hopf–Cole potential convergence
`-2 ε log w^ε(x, t₀) → U(x, t₀)` (`\label{e3.18}`, Theorem 3.1). -/
theorem tendsto_hopfCole_potential_robinHeatSolution {k M₀ : ℝ} {j : ℕ} {u₀ u_b : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) (hub : Continuous u_b) :
    (∀ R > 0, ∀ t₀ > 0, ∀ δ > 0, ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ x ∈ Icc 0 R,
      |-2 * ε * Real.log (robinHeatSolution k j u₀ u_b ε x t₀) -
        variationalPotential k j u₀ u_b x t₀| ≤ δ) ∧
    (∀ x ≥ 0, ∀ t₀ > 0,
      Tendsto (fun ε ↦ -2 * ε * Real.log (robinHeatSolution k j u₀ u_b ε x t₀))
        (𝓝[>] 0) (𝓝 (variationalPotential k j u₀ u_b x t₀))) := by
  have hunif : ∀ R > 0, ∀ t₀ > 0, ∀ δ > 0, ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ x ∈ Icc 0 R,
      |-2 * ε * Real.log (robinHeatSolution k j u₀ u_b ε x t₀) -
        variationalPotential k j u₀ u_b x t₀| ≤ δ := by
    intro R hR t₀ ht₀ δ hδ
    obtain ⟨ε₀, hε₀, hvb⟩ := robinHeatSolution_varadhan_bounds (k := k) (j := j) hu₀ hub hR ht₀ hδ
    refine ⟨ε₀, hε₀, fun ε hε x hx ↦ ?_⟩
    obtain ⟨hlo, hup⟩ := hvb ε hε x hx
    have hlog_lo : -(variationalPotential k j u₀ u_b x t₀ + δ) / (2 * ε) ≤
        Real.log (robinHeatSolution k j u₀ u_b ε x t₀) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlo
    have hlog_up : Real.log (robinHeatSolution k j u₀ u_b ε x t₀) ≤
        -(variationalPotential k j u₀ u_b x t₀ - δ) / (2 * ε) := by
      simpa [Real.log_exp] using Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) hlo) hup
    have h1 := mul_le_mul_of_nonneg_left hlog_lo (mul_pos two_pos hε.1).le
    have h2 := mul_le_mul_of_nonneg_left hlog_up (mul_pos two_pos hε.1).le
    rw [mul_div_cancel₀ _ (mul_pos two_pos hε.1).ne'] at h1 h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨hunif, fun x hx t₀ ht₀ ↦ ?_⟩
  rw [Metric.tendsto_nhds]; intro δ hδ
  obtain ⟨ε₀, hε₀, hε⟩ := hunif (max 1 x) (lt_of_lt_of_le zero_lt_one (le_max_left 1 x))
    t₀ ht₀ (δ / 2) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε_mem
  rw [Real.dist_eq]; exact lt_of_le_of_lt (hε ε hε_mem x ⟨hx, le_max_right 1 x⟩) (by linarith)

end Papers.arxiv_2408_08748
