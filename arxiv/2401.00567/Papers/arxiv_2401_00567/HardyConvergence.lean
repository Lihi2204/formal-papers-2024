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


public import Papers.arxiv_2401_00567.HardyMajorant
public import Papers.arxiv_2401_00567.HardyH2Boundary

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Radial $L^r(\mathbb{T})$ Convergence for $H^r(\mathbb{D})$ (`arXiv:2401.00567`, §3)

Formalizes Duren Theorem 2.6 (`\eqref{radial}`): `hardy_radial_tendstoLr` and the disk-mean
boundary bound `hardy_disk_mean_le_boundary`.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Real Topology

namespace Papers.arxiv_2401_00567

section HardyRadialConvergence


/-- **Radial $L^r(\mathbb{T})$ Convergence** (`\eqref{radial}` of `arXiv:2401.00567`,
Duren Theorem 2.6): for $F \in H^r(\mathbb{D})$ ($0 < r < 1$) with radial boundary limit $f$,
$\lim_{R \to 1^-} d_r(F(R e^{i\cdot}), f) = 0$. -/
theorem hardy_radial_tendstoLr {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball 0 1)) (hFH : Complex.InHardySpace r F) {f : ℝ → ℂ}
    (hf_rad : ∀ᵐ (t : ℝ) ∂circleMeasure,
      Tendsto (fun R : ℝ ↦ F ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I)))
        (nhdsWithin 1 (Set.Iio 1)) (nhds (f t))) :
    Tendsto (fun R : ℝ ↦
      lrDist circleMeasure r (fun t ↦ F ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) f)
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
  obtain ⟨K, M2, hK_diff, _, hFK_maj, hK_M2⟩ := exists_h2_majorant_on_ball hr0 hr1 hF hFH
  obtain ⟨k, hk_meas, hk_int2, hk_lim⟩ := exists_h2_boundary_limit_of_disk hK_diff hK_M2
  have hf_memLr : MemLr circleMeasure r f := hardy_radial_memLr hr0 hF hFH hf_rad
  have hcont_memLp2 : ∀ {g : ℝ → ℂ}, Continuous g → MemLp g 2 circleMeasure := by
    intro g hg
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
    refine MemLp.of_bound hg.aestronglyMeasurable (max C 0) ?_
    rw [ae_iff, circleMeasure_eq_zero_iff]
    have hemp : {t : ℝ | ¬ ‖g t‖ ≤ max C 0} ∩ Set.Ioc 0 (2 * Real.pi) = ∅ := by
      ext t
      simp only [mem_inter_iff, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      exact fun hnot ht ↦ hnot ((hC t ⟨ht.1.le, ht.2⟩).trans (le_max_left _ _))
    rw [hemp, measure_empty]
  have hk_memLp2 : MemLp k 2 circleMeasure := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hk_meas]
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [h2]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    have hlt :=
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _)).mp
        hk_int2.hasFiniteIntegral
    refine ne_of_lt ((lintegral_mono fun t ↦ ?_).trans_lt hlt)
    rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.rpow_natCast]
    norm_num
  refine Filter.tendsto_of_subseq_tendsto fun u hu_lim ↦ ?_
  have hl2_lim : Tendsto (fun j : ℕ ↦
        ∫ t : ℝ, ‖K ((u j : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) - k t‖ ^ (2 : ℕ)
          ∂circleMeasure)
      atTop (nhds 0) := hk_lim.comp hu_lim
  have hrec : ∀ m : ℕ, ∃ j : ℕ,
      u j ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∫ t : ℝ, ‖K ((u j : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) - k t‖ ^ (2 : ℕ)
        ∂circleMeasure < (1 / 4 : ℝ) ^ m := fun m ↦
    ((hu_lim.eventually (Ioo_mem_nhdsLT zero_lt_one)).and
      (hl2_lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (1 / 4 : ℝ) ^ m)))).exists
  let χ : ℕ → ℕ := Nat.rec (hrec 0).choose fun m prev ↦
    (((eventually_gt_atTop prev).and
      ((hu_lim.eventually (Ioo_mem_nhdsLT zero_lt_one)).and
        (hl2_lim.eventually
          (gt_mem_nhds (by positivity : (0 : ℝ) < (1 / 4 : ℝ) ^ (m + 1)))))).exists).choose
  have hχ_mono : StrictMono χ := strictMono_nat_of_lt_succ fun m ↦
    (((eventually_gt_atTop (χ m)).and
      ((hu_lim.eventually (Ioo_mem_nhdsLT zero_lt_one)).and
        (hl2_lim.eventually
          (gt_mem_nhds (by positivity : (0 : ℝ) < (1 / 4 : ℝ) ^ (m + 1)))))).exists).choose_spec.1
  have hχ_prop : ∀ m : ℕ, u (χ m) ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∫ t : ℝ, ‖K ((u (χ m) : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) - k t‖ ^ (2 : ℕ)
        ∂circleMeasure < (1 / 4 : ℝ) ^ m := by
    intro m
    cases m with
    | zero => exact (hrec 0).choose_spec
    | succ m =>
        exact (((eventually_gt_atTop (χ m)).and
          ((hu_lim.eventually (Ioo_mem_nhdsLT zero_lt_one)).and
            (hl2_lim.eventually
              (gt_mem_nhds
                (by positivity : (0 : ℝ) < (1 / 4 : ℝ) ^ (m + 1)))))).exists).choose_spec.2
  let ρ : ℕ → ℝ := fun m ↦ u (χ m)
  have hρ_lim : Tendsto ρ atTop (nhdsWithin 1 (Set.Iio 1)) :=
    hu_lim.comp hχ_mono.tendsto_atTop
  let diffSq : ℕ → ℝ → ℝ := fun m t ↦
    ‖K ((ρ m : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) - k t‖ ^ (2 : ℕ)
  have hK_cont_m : ∀ m : ℕ, Continuous fun t : ℝ ↦
      K ((ρ m : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) := fun m ↦
    hK_diff.continuousOn.comp_continuous
      (f := fun t : ℝ ↦ (ρ m : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) (by fun_prop) fun t ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (hχ_prop m).1.1.le, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact (hχ_prop m).1.2
  have hF_cont_m : ∀ m : ℕ, Continuous fun t : ℝ ↦
      F ((ρ m : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) := fun m ↦
    hF.continuousOn.comp_continuous
      (f := fun t : ℝ ↦ (ρ m : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) (by fun_prop) fun t ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (hχ_prop m).1.1.le, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact (hχ_prop m).1.2
  have hdiff_int : ∀ m : ℕ, Integrable (diffSq m) circleMeasure := fun m ↦ by
    have hmem : MemLp (fun t : ℝ ↦
        K ((ρ m : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) - k t) 2 circleMeasure :=
      (hcont_memLp2 (hK_cont_m m)).sub hk_memLp2
    have h := hmem.integrable_norm_rpow (by norm_num) (by norm_num)
    simpa only [diffSq, ENNReal.toReal_ofNat, Real.rpow_two] using h
  have hae_K : ∀ᵐ (t : ℝ) ∂circleMeasure,
      Tendsto (fun m : ℕ ↦ diffSq m t) atTop (nhds 0) := by
    have hlint_sum : ∫⁻ t : ℝ, ∑' m : ℕ, ENNReal.ofReal (diffSq m t) ∂circleMeasure < ⊤ := by
      rw [lintegral_tsum fun m ↦ (hdiff_int m).aemeasurable.ennreal_ofReal]
      have hterm_le : ∀ m : ℕ,
          ∫⁻ t : ℝ, ENNReal.ofReal (diffSq m t) ∂circleMeasure ≤
            ENNReal.ofReal ((1 / 4 : ℝ) ^ m) := by
        intro m
        rw [← ofReal_integral_eq_lintegral_ofReal (hdiff_int m)
          (Eventually.of_forall fun _ ↦ sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hχ_prop m).2.le
      refine (tsum_le_tsum hterm_le).trans_lt ?_
      have hgeom : Summable (fun m : ℕ ↦ (1 / 4 : ℝ) ^ m) :=
        summable_geometric_of_lt_one (by positivity) (by norm_num)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeom]
      exact ENNReal.ofReal_lt_top
    filter_upwards [ae_lt_top' (AEMeasurable.tsum fun m ↦ (hdiff_int m).aemeasurable.ennreal_ofReal)
      hlint_sum.ne] with t ht
    have hsumm_t : Summable (fun m : ℕ ↦ diffSq m t) :=
      (ENNReal.summable_toReal ht.ne).congr fun m ↦ ENNReal.toReal_ofReal (sq_nonneg _)
    exact hsumm_t.tendsto_atTop_zero
  let cap : ℝ → ℝ := fun t ↦ 2 * ‖k t‖ ^ (2 : ℕ) + ‖f t‖ ^ r
  have hcap_int : Integrable cap circleMeasure :=
    (hk_int2.const_mul 2).add hf_memLr.2
  let err : ℕ → ℝ → ℝ := fun m t ↦
    ‖F ((ρ m : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) - f t‖ ^ r
  have herr_int : ∀ m : ℕ, Integrable (err m) circleMeasure := fun m ↦ by
    have hFm_memLr : MemLr circleMeasure r
        (fun t : ℝ ↦ F ((ρ m : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) := by
      refine ⟨(hF_cont_m m).aestronglyMeasurable, ?_⟩
      rw [circleMeasure_def]
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
        (((hF_cont_m m).norm.rpow_const fun _ ↦ Or.inr hr0.le).intervalIntegrable _ _)).smul_measure
        ENNReal.ofReal_ne_top
    exact (hFm_memLr.sub hr0 hr1.le hf_memLr).2
  have herr_le : ∀ (m : ℕ) (t : ℝ), err m t ≤ 2 * diffSq m t + cap t := by
    intro m t
    have hmem : (ρ m : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (hχ_prop m).1.1.le, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact (hχ_prop m).1.2
    have h1 : err m t ≤ ‖F ((ρ m : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ r + ‖f t‖ ^ r := by
      have h := norm_sub_rpow_le (u := F ((ρ m : ℂ) * Complex.exp ((t : ℂ) * Complex.I)))
        (v := (0 : ℂ)) (w := f t) hr0 hr1.le
      simpa [err] using h
    have h2 : ‖F ((ρ m : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ r ≤
        ‖K ((ρ m : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ (2 : ℕ) :=
      hFK_maj _ hmem
    have h3 : ‖K ((ρ m : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ (2 : ℕ) ≤
        2 * diffSq m t + 2 * ‖k t‖ ^ (2 : ℕ) := by
      have htri : ‖K ((ρ m : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ≤
          ‖K ((ρ m : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) - k t‖ + ‖k t‖ := by
        rw [add_comm]
        exact norm_le_insert' _ _
      have hsq : ‖K ((ρ m : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ (2 : ℕ) ≤
          (‖K ((ρ m : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) - k t‖ + ‖k t‖) ^ (2 : ℕ) :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      dsimp [diffSq]
      nlinarith [sq_nonneg (‖K ((ρ m : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) - k t‖ - ‖k t‖)]
    dsimp [cap]
    linarith
  let slack : ℕ → ℝ → ℝ := fun m t ↦ 2 * diffSq m t + cap t - err m t
  have hslack_nonneg : ∀ (m : ℕ) (t : ℝ), 0 ≤ slack m t := fun m t ↦
    sub_nonneg.mpr (herr_le m t)
  have hslack_int : ∀ m : ℕ, Integrable (slack m) circleMeasure := fun m ↦
    ((hdiff_int m).const_mul 2 |>.add hcap_int).sub (herr_int m)
  have hae_slack : ∀ᵐ (t : ℝ) ∂circleMeasure,
      Tendsto (fun m : ℕ ↦ ENNReal.ofReal (slack m t)) atTop (nhds (ENNReal.ofReal (cap t))) := by
    filter_upwards [hf_rad, hae_K] with t hFt hKt
    have herr_lim : Tendsto (fun m : ℕ ↦ err m t) atTop (nhds 0) := by
      have hsub0 : Tendsto (fun m : ℕ ↦
          F ((ρ m : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) - f t) atTop (nhds 0) := by
        have h1 : Tendsto (fun m : ℕ ↦
            F ((ρ m : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) - f t) atTop (nhds (f t - f t)) :=
          (hFt.comp hρ_lim).sub tendsto_const_nhds
        rwa [sub_self] at h1
      simpa [err, Real.zero_rpow hr0.ne'] using hsub0.norm.rpow_const (Or.inr hr0.le)
    have hsl_lim : Tendsto (fun m : ℕ ↦ slack m t) atTop (nhds (cap t)) := by
      simpa [slack] using ((tendsto_const_nhds.mul hKt).add tendsto_const_nhds).sub herr_lim
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsl_lim
  have hfatou : ∫⁻ t : ℝ, ENNReal.ofReal (cap t) ∂circleMeasure ≤
      Filter.liminf (fun m : ℕ ↦ ∫⁻ t : ℝ, ENNReal.ofReal (slack m t) ∂circleMeasure) atTop := by
    have hae_liminf : ∀ᵐ (t : ℝ) ∂circleMeasure, ENNReal.ofReal (cap t) ≤
        Filter.liminf (fun m : ℕ ↦ ENNReal.ofReal (slack m t)) atTop :=
      hae_slack.mono fun t ht ↦ ht.liminf_eq.ge
    exact (lintegral_mono_ae hae_liminf).trans
      (lintegral_liminf_le' fun m ↦ (hslack_int m).aemeasurable.ennreal_ofReal)
  have hcap_nonneg : ∀ t : ℝ, 0 ≤ cap t := fun t ↦ by dsimp [cap]; positivity
  have hcap_lint_lt : ∫⁻ t : ℝ, ENNReal.ofReal (cap t) ∂circleMeasure < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hcap_nonneg)).mp hcap_int.hasFiniteIntegral
  have hlim_dist : Tendsto (fun m : ℕ ↦
      lrDist circleMeasure r (fun t ↦ F ((ρ m : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) f)
      atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hd2_lim : Tendsto (fun m : ℕ ↦ 2 * ∫ t : ℝ, diffSq m t ∂circleMeasure) atTop (nhds 0) := by
      have h0 : Tendsto (fun m : ℕ ↦ ∫ t : ℝ, diffSq m t ∂circleMeasure) atTop (nhds 0) :=
        hk_lim.comp hρ_lim
      simpa using tendsto_const_nhds.mul h0
    obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp hd2_lim (ε / 2) (half_pos hε)
    have hliminf_ineq : (∫⁻ t : ℝ, ENNReal.ofReal (cap t) ∂circleMeasure).toReal ≤
        Filter.liminf (fun m : ℕ ↦ ∫ t : ℝ, slack m t ∂circleMeasure) atTop := by
      have hle_m : ∀ m : ℕ, ∫ t : ℝ, slack m t ∂circleMeasure ≤
          2 * (1 / 4 : ℝ) ^ 0 + ∫ t : ℝ, cap t ∂circleMeasure := by
        intro m
        have heq : ∫ t : ℝ, slack m t ∂circleMeasure =
            2 * ∫ t : ℝ, diffSq m t ∂circleMeasure + ∫ t : ℝ, cap t ∂circleMeasure -
              ∫ t : ℝ, err m t ∂circleMeasure := by
          dsimp [slack]
          have h1 : Integrable (fun t : ℝ ↦ 2 * diffSq m t + cap t) circleMeasure :=
            (hdiff_int m).const_mul 2 |>.add hcap_int
          have h2 : Integrable (fun t : ℝ ↦ 2 * diffSq m t) circleMeasure :=
            (hdiff_int m).const_mul 2
          rw [integral_sub h1 (herr_int m), integral_add h2 hcap_int, integral_const_mul]
        have herr_nn : 0 ≤ ∫ t : ℝ, err m t ∂circleMeasure :=
          integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
        have hd_le : ∫ t : ℝ, diffSq m t ∂circleMeasure ≤ (1 / 4 : ℝ) ^ 0 :=
          (hχ_prop m).2.le.trans
            (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.zero_le m))
        linarith
      have hfin : Filter.liminf (fun m : ℕ ↦ ∫⁻ t : ℝ, ENNReal.ofReal (slack m t) ∂circleMeasure)
          atTop < ⊤ := by
        refine lt_of_le_of_lt (liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_)
          (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top (r := 2 * (1 / 4 : ℝ) ^ 0), hcap_lint_lt⟩)
        obtain ⟨m, hbm⟩ := hb.exists
        refine hbm.trans ?_
        rw [← ofReal_integral_eq_lintegral_ofReal (hslack_int m)
          (Eventually.of_forall (hslack_nonneg m))]
        exact (ENNReal.ofReal_le_ofReal (hle_m m)).trans (by
          rw [ENNReal.ofReal_add (by positivity) (integral_nonneg hcap_nonneg),
            ofReal_integral_eq_lintegral_ofReal hcap_int (Eventually.of_forall hcap_nonneg)])
      have htoReal := ENNReal.toReal_mono hfin.ne hfatou
      have hslack_le_b : ∀ᶠ m : ℕ in atTop,
          ∫⁻ t : ℝ, ENNReal.ofReal (slack m t) ∂circleMeasure ≤
            ENNReal.ofReal (2 * (1 / 4 : ℝ) ^ 0 + ∫ t : ℝ, cap t ∂circleMeasure) := by
        refine Eventually.of_forall fun m ↦ ?_
        rw [← ofReal_integral_eq_lintegral_ofReal (hslack_int m)
          (Eventually.of_forall (hslack_nonneg m))]
        exact ENNReal.ofReal_le_ofReal (hle_m m)
      rw [← ENNReal.liminf_toReal_eq ENNReal.ofReal_ne_top hslack_le_b] at htoReal
      refine htoReal.trans_eq (liminf_congr (Eventually.of_forall fun m ↦ ?_))
      rw [← ofReal_integral_eq_lintegral_ofReal (hslack_int m)
        (Eventually.of_forall (hslack_nonneg m)),
        ENNReal.toReal_ofReal (integral_nonneg (hslack_nonneg m))]
    rw [← ofReal_integral_eq_lintegral_ofReal hcap_int (Eventually.of_forall hcap_nonneg),
      ENNReal.toReal_ofReal (integral_nonneg hcap_nonneg)] at hliminf_ineq
    have hev_slack : ∀ᶠ m : ℕ in atTop,
        (∫ t : ℝ, cap t ∂circleMeasure) - ε / 2 < ∫ t : ℝ, slack m t ∂circleMeasure :=
      eventually_lt_of_lt_liminf ((sub_lt_self _ (half_pos hε)).trans_le hliminf_ineq)
        (Filter.isBoundedUnder_of ⟨(0 : ℝ), fun m : ℕ ↦ integral_nonneg (hslack_nonneg m)⟩)
    obtain ⟨M₂, hM₂_ev⟩ := eventually_atTop.mp hev_slack
    refine ⟨max M₁ M₂, fun m hm ↦ ?_⟩
    have hm₁ : M₁ ≤ m := (le_max_left _ _).trans hm
    have hm₂ : M₂ ≤ m := (le_max_right _ _).trans hm
    have hd_nonneg : 0 ≤ lrDist circleMeasure r
        (fun t ↦ F ((ρ m : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) f :=
      lrDist_nonneg _ _ _ _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hd_nonneg]
    have hslack_eq : ∫ t : ℝ, slack m t ∂circleMeasure =
        2 * ∫ t : ℝ, diffSq m t ∂circleMeasure + ∫ t : ℝ, cap t ∂circleMeasure -
          lrDist circleMeasure r (fun t ↦ F ((ρ m : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) f := by
      rw [lrDist_apply]
      dsimp [slack]
      have h1 : Integrable (fun t : ℝ ↦ 2 * diffSq m t + cap t) circleMeasure :=
        (hdiff_int m).const_mul 2 |>.add hcap_int
      have h2 : Integrable (fun t : ℝ ↦ 2 * diffSq m t) circleMeasure :=
        (hdiff_int m).const_mul 2
      rw [integral_sub h1 (herr_int m), integral_add h2 hcap_int, integral_const_mul]
    have hd2_small : 2 * ∫ t : ℝ, diffSq m t ∂circleMeasure < ε / 2 := by
      have h1 := hM₁ m hm₁
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg zero_le_two
        (integral_nonneg fun _ ↦ sq_nonneg _))] at h1
      exact h1
    have h2 := hM₂_ev m hm₂
    linarith
  exact ⟨χ, hlim_dist⟩

/-- Circle $L^r$ means of $F \in H^r(\mathbb{D})$ are bounded above by the boundary
$L^r(\mathbb{T})$ integral (`Proposition \ref{hardy_disk_mean_le_boundary}`). -/
theorem hardy_disk_mean_le_boundary {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball 0 1)) (hFH : Complex.InHardySpace r F) {f : ℝ → ℂ}
    (hf_rad : ∀ᵐ (t : ℝ) ∂circleMeasure,
      Tendsto (fun R : ℝ ↦ F ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I)))
        (nhdsWithin 1 (Set.Iio 1)) (nhds (f t)))
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
      ‖F ((ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ r ≤
    lrDist circleMeasure r f 0 := by
  have hf_memLr : MemLr circleMeasure r f := hardy_radial_memLr hr0 hF hFH hf_rad
  have hrad_lim := hardy_radial_tendstoLr hr0 hr1 hF hFH hf_rad
  have hlim_rhs : Tendsto (fun R : ℝ ↦
      (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
        ‖F ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ r)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (lrDist circleMeasure r f 0)) := by
    rw [Metric.tendsto_nhdsWithin_nhds] at hrad_lim ⊢
    intro ε hε
    obtain ⟨δ, hδ0, hδ⟩ := hrad_lim ε hε
    refine ⟨min δ (1 - ρ), lt_min hδ0 (sub_pos.mpr hρ1), fun R hR hdist ↦ ?_⟩
    have hR0 : 0 < R := by
      have h1 : 1 - R < 1 - ρ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hR)] at hdist
        exact lt_of_lt_of_le hdist (min_le_right _ _)
      linarith
    have hR_int : (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
        ‖F ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ r =
        lrDist circleMeasure r (fun t ↦ F ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) 0 := by
      rw [lrDist_apply, integral_circleMeasure_real_eq]
      simp
    rw [hR_int]
    have hF_memLr : MemLr circleMeasure r
        (fun t : ℝ ↦ F ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) := by
      have hcont : Continuous fun t : ℝ ↦ F ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) :=
        hF.continuousOn.comp_continuous
          (f := fun t : ℝ ↦ (R : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) (by fun_prop) fun t ↦ by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le,
              Complex.norm_exp_ofReal_mul_I, mul_one]; exact hR
      refine ⟨hcont.aestronglyMeasurable, ?_⟩
      rw [circleMeasure_def]
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
        ((hcont.norm.rpow_const fun _ ↦ Or.inr hr0.le).intervalIntegrable _ _)).smul_measure
        ENNReal.ofReal_ne_top
    have htri1 : lrDist circleMeasure r
        (fun t ↦ F ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) 0 -
        lrDist circleMeasure r f 0 ≤
        lrDist circleMeasure r
          (fun t ↦ F ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) f := by
      have hfg : Integrable (fun t : ℝ ↦
          ‖F ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) - f t‖ ^ r) circleMeasure :=
        (hF_memLr.sub hr0 hr1.le hf_memLr).2
      have hgh : Integrable (fun t : ℝ ↦ ‖f t - (0 : ℝ → ℂ) t‖ ^ r) circleMeasure := by
        simpa using hf_memLr.2
      linarith [lrDist_triangle hr0 hr1.le hfg hgh]
    have htri2 : lrDist circleMeasure r f 0 -
        lrDist circleMeasure r
          (fun t ↦ F ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) 0 ≤
        lrDist circleMeasure r
          (fun t ↦ F ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) f := by
      have hfg : Integrable (fun t : ℝ ↦
          ‖f t - F ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ r) circleMeasure :=
        (hf_memLr.sub hr0 hr1.le hF_memLr).2
      have hgh : Integrable (fun t : ℝ ↦
          ‖F ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) - (0 : ℝ → ℂ) t‖ ^ r)
          circleMeasure := by
        simpa using hF_memLr.2
      have h1 := lrDist_triangle hr0 hr1.le hfg hgh
      rw [lrDist_comm circleMeasure r f
        (fun t ↦ F ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I)))] at h1
      linarith
    have hd_small := hδ hR (lt_of_lt_of_le hdist (min_le_left _ _))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (lrDist_nonneg _ _ _ _)] at hd_small
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  refine ge_of_tendsto hlim_rhs ?_
  filter_upwards [Ioo_mem_nhdsLT hρ1] with R hR
  exact hardy_disk_mean_mono hr0 hF hρ0 hR.1.le hR.2


end HardyRadialConvergence

end Papers.arxiv_2401_00567
