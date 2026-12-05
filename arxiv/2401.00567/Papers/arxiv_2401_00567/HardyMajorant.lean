module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: el Houcein el Abdalaoui, Michael Lin, "Mean
   ergodic theorems in $L^r(\mu)$ and $H^r(\mathbb T)$, $0<r<1$", arXiv:2401.00567,
   https://arxiv.org/abs/2401.00567. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2401_00567.HardyRadial

import TauCeti.Analysis.Complex.Conformal.Montel.Basic

/-!
# $H^2$ Holomorphic Majorants for $H^r(\mathbb{D})$ (`arXiv:2401.00567`, §3)

Formalizes `exists_h2_majorant_on_ball`: every $F \in H^r(\mathbb{D})$ ($0 < r < 1$) admits
a holomorphic $H^2(\mathbb{D})$ majorant $K$ with $\|F(w)\|^r \le \|K(w)\|^2$ on $\mathbb{D}$.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Real Topology

namespace Papers.arxiv_2401_00567

section HardyH2Majorant

/-- Every $F \in H^r(\mathbb{D})$ ($0 < r < 1$) admits a holomorphic $H^2(\mathbb{D})$ majorant $K$
satisfying $\|F(w)\|^r \le \|K(w)\|^2$ for all $w \in \mathbb{D}$. -/
theorem exists_h2_majorant_on_ball {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball 0 1)) (hFH : Complex.InHardySpace r F) :
    ∃ (K : ℂ → ℂ) (M2 : ℝ), DifferentiableOn ℂ K (Metric.ball 0 1) ∧ 0 ≤ M2 ∧
      (∀ w ∈ Metric.ball 0 1, ‖F w‖ ^ r ≤ ‖K w‖ ^ (2 : ℕ)) ∧
      (∀ R ∈ Set.Ioo (0 : ℝ) 1,
        (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
          ‖K ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ (2 : ℕ) ≤ M2) := by
  by_cases hall0 : ∀ w ∈ Metric.ball (0 : ℂ) 1, F w = 0
  · refine ⟨fun _ ↦ 0, 0, differentiableOn_const 0, le_rfl, fun w hw ↦ ?_, fun R _ ↦ ?_⟩
    · rw [hall0 w hw, norm_zero, Real.zero_rpow hr0.ne']
      simp
    · simp [intervalIntegral.integral_zero]
  · push Not at hall0
    obtain ⟨z₀, hz₀_b, hz₀_ne⟩ := hall0
    obtain ⟨M, hM0, hM⟩ := inHardySpace_circleIntegral_le hr0 hF hFH
    let ρ₀ : ℕ → ℝ := fun n ↦ max ((‖z₀‖ + 1) / 2) (1 - 1 / ((n : ℝ) + 2))
    have hz₀_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀_b
    have hρ₀_mem : ∀ n : ℕ, ρ₀ n ∈ Set.Ioo (0 : ℝ) 1 := fun n ↦ by
      have hp : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      refine ⟨lt_of_lt_of_le (by positivity) (le_max_left _ _), max_lt (by linarith) ?_⟩
      exact sub_lt_self _ (by positivity)
    have hρ₀_lim : Tendsto ρ₀ atTop (nhds 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (g := fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) (h := fun _ ↦ (1 : ℝ)) ?_ tendsto_const_nhds
        (fun n ↦ le_max_right _ _) (fun n ↦ (hρ₀_mem n).2.le)
      have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub h0
    have hex_n : ∀ n : ℕ, ∃ K_n : ℂ → ℂ,
        DifferentiableOn ℂ K_n (Metric.ball 0 1) ∧
        (∀ w ∈ Metric.ball 0 1, ‖F ((ρ₀ n : ℂ) * w)‖ ^ r ≤ ‖K_n w‖ ^ (2 : ℕ)) ∧
        (∀ R ∈ Set.Ioo (0 : ℝ) 1,
          (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
            ‖K_n ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ (2 : ℕ) ≤ M ^ r) := by
      intro n
      have hz₀_cb : z₀ ∈ Metric.closedBall (0 : ℂ) (ρ₀ n) := by
        rw [mem_closedBall_zero_iff]
        exact (by linarith : ‖z₀‖ ≤ (‖z₀‖ + 1) / 2).trans (le_max_left _ _)
      obtain ⟨G, hG_an, hG_ne, hFG_ball, hFG_sph⟩ :=
        exists_zerofree_majorant_on_ball hF hz₀_ne hz₀_cb (hρ₀_mem n).1 (hρ₀_mem n).2
      have hG_diff : DifferentiableOn ℂ G (Metric.ball 0 (ρ₀ n)) := fun w hw ↦
        (hG_an w (Metric.ball_subset_closedBall hw)).differentiableAt.differentiableWithinAt
      obtain ⟨L, hL_diff, hL_exp⟩ := exists_log_on_ball (hρ₀_mem n).1 hG_diff hG_ne
      let H : ℂ → ℂ := fun w ↦ Complex.exp (((r / 2 : ℝ) : ℂ) * L w)
      have hH_diff : DifferentiableOn ℂ H (Metric.ball 0 (ρ₀ n)) := (hL_diff.const_mul _).cexp
      have hH_norm : ∀ w ∈ Metric.ball 0 (ρ₀ n), ‖H w‖ ^ (2 : ℕ) = ‖G w‖ ^ r := fun w hw ↦ by
        have h1 : ‖H w‖ = Real.exp ((r / 2) * (L w).re) := by
          simp [H, Complex.norm_exp, Complex.mul_re]
        have h2 : ‖G w‖ = Real.exp (L w).re := by rw [← hL_exp w hw, Complex.norm_exp]
        rw [h1, h2, ← Real.exp_nat_mul, ← Real.exp_mul]
        congr 1; push_cast; ring
      let K_n : ℂ → ℂ := fun w ↦ H ((ρ₀ n : ℂ) * w)
      have hmap : ∀ w ∈ Metric.ball (0 : ℂ) 1, (ρ₀ n : ℂ) * w ∈ Metric.ball (0 : ℂ) (ρ₀ n) := by
        intro w hw
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (hρ₀_mem n).1.le]
        nlinarith [mem_ball_zero_iff.mp hw, (hρ₀_mem n).1]
      refine ⟨K_n, hH_diff.comp (differentiableOn_const _ |>.mul differentiableOn_id) hmap, ?_, ?_⟩
      · intro w hw
        dsimp [K_n]
        rw [hH_norm _ (hmap w hw)]
        exact Real.rpow_le_rpow (norm_nonneg _) (hFG_ball _ (hmap w hw)) hr0.le
      · intro R hR
        have hK_diff_n : DifferentiableOn ℂ K_n (Metric.ball 0 1) :=
          hH_diff.comp (differentiableOn_const _ |>.mul differentiableOn_id) hmap
        have hcongr_t : ∀ ρ' ∈ Set.Ioo (0 : ℝ) 1, ∀ t : ℝ,
            ‖K_n ((ρ' : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ (2 : ℕ) =
            ‖G (((ρ' * ρ₀ n : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ r := by
          intro ρ' hρ' t
          have hRρ : ρ' * ρ₀ n ∈ Set.Ioo (0 : ℝ) (ρ₀ n) :=
            ⟨mul_pos hρ'.1 (hρ₀_mem n).1, by nlinarith [hρ'.2, (hρ₀_mem n).1]⟩
          have hmem : ((ρ' * ρ₀ n : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ∈
              Metric.ball (0 : ℂ) (ρ₀ n) := by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg hRρ.1.le, Complex.norm_exp_ofReal_mul_I, mul_one]
            exact hRρ.2
          have heq : (ρ₀ n : ℂ) * ((ρ' : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) =
              ((ρ' * ρ₀ n : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
            push_cast; ring
          dsimp [K_n]
          rw [heq, hH_norm _ hmem]
        have hmono_ρ' : ∀ ρ' ∈ Set.Ioo R 1,
            (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
              ‖K_n ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ (2 : ℕ) ≤
            (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
              ‖G (((ρ' * ρ₀ n : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ r := by
          intro ρ' hρ'
          have hm := hardy_disk_mean_mono zero_lt_two hK_diff_n hR.1 hρ'.1.le hρ'.2
          simp_rw [Real.rpow_two] at hm
          refine hm.trans_eq ?_
          congr 1
          exact intervalIntegral.integral_congr fun t _ ↦
            hcongr_t ρ' ⟨hR.1.trans hρ'.1, hρ'.2⟩ t
        obtain ⟨MG, hMG⟩ := (isCompact_closedBall (0 : ℂ) (ρ₀ n)).exists_bound_of_continuousOn
          hG_an.continuousOn
        have hG_lim : Tendsto (fun ρ' : ℝ ↦ (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
              ‖G (((ρ' * ρ₀ n : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ r)
            (nhdsWithin 1 (Set.Iio 1))
            (nhds ((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
              ‖G ((ρ₀ n : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ r)) := by
          refine Tendsto.const_mul _ ?_
          refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
            (fun _ ↦ (max MG 0) ^ r) ?_ ?_ intervalIntegrable_const ?_
          · filter_upwards [Ioo_mem_nhdsLT hR.2] with ρ' hρ'
            have hcomp : Continuous fun t : ℝ ↦
                ‖G (((ρ' * ρ₀ n : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ r :=
              ((hG_an.continuousOn.comp_continuous
                (f := fun t : ℝ ↦ ((ρ' * ρ₀ n : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
                (by fun_prop) fun t ↦ by
                  rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
                    Real.norm_of_nonneg (mul_nonneg (hR.1.trans hρ'.1).le (hρ₀_mem n).1.le),
                    Complex.norm_exp_ofReal_mul_I, mul_one]
                  nlinarith [hρ'.2, (hρ₀_mem n).1]).norm).rpow_const fun _ ↦ Or.inr hr0.le
            exact hcomp.aestronglyMeasurable
          · filter_upwards [Ioo_mem_nhdsLT hR.2] with ρ' hρ'
            refine Eventually.of_forall fun t _ ↦ ?_
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
            refine Real.rpow_le_rpow (norm_nonneg _) ((hMG _ ?_).trans (le_max_left _ _)) hr0.le
            rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (mul_nonneg (hR.1.trans hρ'.1).le (hρ₀_mem n).1.le),
              Complex.norm_exp_ofReal_mul_I, mul_one]
            nlinarith [hρ'.2, (hρ₀_mem n).1]
          · refine Eventually.of_forall fun t _ ↦ ?_
            have hmem0 : (ρ₀ n : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ∈
                Metric.closedBall (0 : ℂ) (ρ₀ n) := by
              rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (hρ₀_mem n).1.le, Complex.norm_exp_ofReal_mul_I, mul_one]
            have hlin : ContinuousAt
                (fun ρ' : ℝ ↦ ((ρ' * ρ₀ n : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) 1 :=
              (by fun_prop : Continuous fun ρ' : ℝ ↦
                ((ρ' * ρ₀ n : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I)).continuousAt
            have hcont_t : ContinuousAt (fun ρ' : ℝ ↦
                ‖G (((ρ' * ρ₀ n : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ r) 1 := by
              have hc := ContinuousAt.comp (f := fun ρ' : ℝ ↦
                ((ρ' * ρ₀ n : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
                (by simpa [one_mul] using (hG_an _ hmem0).continuousAt) hlin
              exact hc.norm.rpow_const (Or.inr hr0.le)
            simpa [one_mul] using hcont_t.tendsto.mono_left nhdsWithin_le_nhds
        have hlim_le : (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
              ‖K_n ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ (2 : ℕ) ≤
            (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
              ‖G ((ρ₀ n : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ r := by
          refine ge_of_tendsto hG_lim ?_
          filter_upwards [Ioo_mem_nhdsLT hR.2] with ρ' hρ'
          exact hmono_ρ' ρ' hρ'
        calc
          (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
              ‖K_n ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ (2 : ℕ)
            ≤ (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
                ‖G ((ρ₀ n : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ r := hlim_le
          _ = (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
                ‖F ((ρ₀ n : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ r := by
              congr 1
              refine intervalIntegral.integral_congr fun t _ ↦ ?_
              congr 1
              refine hFG_sph _ ?_
              rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (hρ₀_mem n).1.le, Complex.norm_exp_ofReal_mul_I, mul_one]
          _ ≤ M ^ r := hM (ρ₀ n) (hρ₀_mem n)
    choose K_seq hK_diff hK_maj hK_int using hex_n
    have hK_pt : ∀ (n : ℕ) {w : ℂ} {R : ℝ}, ‖w‖ ≤ R → R < 1 →
        ‖K_seq n w‖ ≤ (1 + M ^ r) ^ (2 : ℕ) / (1 - R) ^ (2 : ℕ) := by
      intro n w R hw hR
      have hhalf : (0 : ℝ) < 1 / 2 := by positivity
      have hhalf1 : (1 / 2 : ℝ) < 1 := by norm_num
      have hM_half : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1,
          (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
            ‖K_seq n ((ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ (1 / 2 : ℝ) ≤
          ((1 + M ^ r) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        intro ρ hρ
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0),
          Real.rpow_one]
        have hcont_K : Continuous fun t : ℝ ↦
            K_seq n ((ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) :=
          (hK_diff n).continuousOn.comp_continuous
            (f := fun t : ℝ ↦ (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) (by fun_prop)
            fun t ↦ by
              rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg hρ.1.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hρ.2
        have hcont1 : Continuous fun t : ℝ ↦
            ‖K_seq n ((ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ (1 / 2 : ℝ) :=
          hcont_K.norm.rpow_const fun _ ↦ Or.inr hhalf.le
        have hcont2 : Continuous fun t : ℝ ↦
            (1 : ℝ) + ‖K_seq n ((ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ (2 : ℕ) :=
          continuous_const.add (hcont_K.norm.pow 2)
        have hle12 : (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
            ‖K_seq n ((ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ (1 / 2 : ℝ) ≤
            (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
              (1 + ‖K_seq n ((ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ (2 : ℕ)) := by
          refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on Real.two_pi_pos.le
            (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _) fun t _ ↦ ?_)
            (by positivity)
          set x := ‖K_seq n ((ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖
          rcases le_total x 1 with hx1 | hx1
          · have h1 : x ^ (1 / 2 : ℝ) ≤ (1 : ℝ) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow (norm_nonneg _) hx1 hhalf.le
            rw [Real.one_rpow] at h1
            linarith [sq_nonneg x]
          · have h1 : x ^ (1 / 2 : ℝ) ≤ x ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
            rw [Real.rpow_one] at h1
            nlinarith
        refine hle12.trans ?_
        have hcont_sq : Continuous fun t : ℝ ↦
            ‖K_seq n ((ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ (2 : ℕ) :=
          hcont_K.norm.pow 2
        rw [intervalIntegral.integral_add intervalIntegrable_const
            (hcont_sq.intervalIntegrable _ _),
          intervalIntegral.integral_const, smul_eq_mul, mul_one, mul_add, sub_zero,
          inv_mul_cancel₀ Real.two_pi_pos.ne']
        linarith [hK_int n ρ hρ]
      have hb := hardy_pointwise_bound hhalf hhalf1 (hK_diff n) (by positivity) hM_half hw hR
      have hdiv : (1 : ℝ) / (1 / 2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
      have h2eq : ((1 + M ^ r) ^ (2 : ℝ)) = (1 + M ^ r) ^ (2 : ℕ) := by norm_cast
      rwa [hdiv, Real.rpow_natCast, h2eq] at hb
    have hK_loc_bdd : TauCeti.IsLocallyBoundedOn K_seq (Metric.ball 0 1) := by
      rw [TauCeti.isLocallyBoundedOn_def]
      intro s hs_sub hs_comp
      rcases s.eq_empty_or_nonempty with rfl | hs_ne
      · exact ⟨0, fun _ _ h ↦ h.elim⟩
      · obtain ⟨w_max, hw_max_mem, hw_max⟩ :=
          hs_comp.exists_isMaxOn hs_ne continuous_norm.continuousOn
        set R := ‖w_max‖
        have hR_lt : R < 1 := mem_ball_zero_iff.mp (hs_sub hw_max_mem)
        refine ⟨(1 + M ^ r) ^ (2 : ℕ) / (1 - R) ^ (2 : ℕ), fun n w hw ↦ ?_⟩
        exact hK_pt n (hw_max hw) hR_lt
    obtain ⟨φ, K, hφ_mono, hK_lim_diff, hK_unif⟩ :=
      TauCeti.montel isOpen_ball hK_diff hK_loc_bdd
    refine ⟨K, M ^ r, hK_lim_diff, by positivity, fun w hw ↦ ?_, fun R hR ↦ ?_⟩
    · have hpt_K : Tendsto (fun j : ℕ ↦ ‖K_seq (φ j) w‖ ^ (2 : ℕ)) atTop
          (nhds (‖K w‖ ^ (2 : ℕ))) :=
        ((hK_unif.tendsto_at hw).norm.pow 2)
      have hpt_F : Tendsto (fun j : ℕ ↦ ‖F ((ρ₀ (φ j) : ℂ) * w)‖ ^ r) atTop
          (nhds (‖F w‖ ^ r)) := by
        have hmul_lim : Tendsto (fun j : ℕ ↦ (ρ₀ (φ j) : ℂ) * w) atTop (nhds w) := by
          simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp
            (hρ₀_lim.comp hφ_mono.tendsto_atTop)).mul_const w
        exact ((hF.continuousOn.continuousAt
          (isOpen_ball.mem_nhds hw)).tendsto.comp hmul_lim).norm.rpow_const
          (Or.inr hr0.le)
      exact le_of_tendsto_of_tendsto hpt_F hpt_K
        (Eventually.of_forall fun j ↦ hK_maj (φ j) w hw)
    · have hcomp_compact : IsCompact ((fun t : ℝ ↦
          (R : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) '' Set.Icc 0 (2 * Real.pi)) :=
        isCompact_Icc.image (by fun_prop)
      have hcomp_sub : (fun t : ℝ ↦ (R : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) ''
          Set.Icc 0 (2 * Real.pi) ⊆ Metric.ball 0 1 := by
        rintro _ ⟨t, _, rfl⟩
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.1.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hR.2
      have hunif_comp : TendstoUniformlyOn (fun j ↦ K_seq (φ j)) K atTop
          ((fun t : ℝ ↦ (R : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) ''
            Set.Icc 0 (2 * Real.pi)) :=
        (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hcomp_compact).mp
          (hK_unif.mono hcomp_sub)
      obtain ⟨N₀, hN₀⟩ :=
        eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hunif_comp 1 zero_lt_one)
      obtain ⟨MK, hMK⟩ :=
        hcomp_compact.exists_bound_of_continuousOn (hK_lim_diff.continuousOn.mono hcomp_sub)
      have hdom_bdd : ∀ j ≥ N₀, ∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
          ‖K_seq (φ j) ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ (2 : ℕ) ≤
            (max MK 0 + 1) ^ (2 : ℕ) := by
        intro j hj t ht
        have h1 : ‖K_seq (φ j) ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) -
            K ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ≤ 1 := by
          simpa [← dist_eq_norm, dist_comm] using
            (hN₀ j hj _ (Set.mem_image_of_mem _ ht)).le
        have h2 : ‖K ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ≤ max MK 0 :=
          (hMK _ (Set.mem_image_of_mem _ ht)).trans (le_max_left _ _)
        have h3 : ‖K_seq (φ j) ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ≤ max MK 0 + 1 := by
          calc
            ‖K_seq (φ j) ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖
              ≤ ‖K ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ +
                  ‖K_seq (φ j) ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) -
                    K ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ :=
                norm_le_insert' _ _
            _ ≤ max MK 0 + 1 := add_le_add h2 h1
        exact pow_le_pow_left₀ (norm_nonneg _) h3 2
      have hlim_int : Tendsto (fun j : ℕ ↦ (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
            ‖K_seq (φ j) ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ (2 : ℕ))
          atTop (nhds ((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
            ‖K ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ (2 : ℕ))) := by
        refine Tendsto.const_mul _ ?_
        refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
          (fun _ ↦ (max MK 0 + 1) ^ (2 : ℕ)) ?_ ?_ intervalIntegrable_const ?_
        · refine Eventually.of_forall fun j ↦ ?_
          have hc : Continuous fun t : ℝ ↦
              ‖K_seq (φ j) ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ (2 : ℕ) :=
            (((hK_diff (φ j)).continuousOn.comp_continuous
              (f := fun t : ℝ ↦ (R : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) (by fun_prop)
              fun t ↦ by
                rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
                  Real.norm_of_nonneg hR.1.le, Complex.norm_exp_ofReal_mul_I, mul_one]
                exact hR.2).norm).pow 2
          exact hc.aestronglyMeasurable
        · filter_upwards [eventually_ge_atTop N₀] with j hj
          refine Eventually.of_forall fun t ht ↦ ?_
          rw [uIoc_of_le Real.two_pi_pos.le] at ht
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact hdom_bdd j hj t ⟨ht.1.le, ht.2⟩
        · refine Eventually.of_forall fun t _ ↦ ?_
          have hmem_t : (R : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ∈ Metric.ball (0 : ℂ) 1 := by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg hR.1.le, Complex.norm_exp_ofReal_mul_I, mul_one]
            exact hR.2
          exact ((hK_unif.tendsto_at hmem_t).norm.pow 2)
      exact le_of_tendsto hlim_int
        (Eventually.of_forall fun j ↦ hK_int (φ j) R hR)

end HardyH2Majorant

end Papers.arxiv_2401_00567
