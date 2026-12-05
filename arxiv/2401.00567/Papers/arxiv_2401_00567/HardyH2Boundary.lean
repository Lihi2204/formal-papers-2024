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

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Boundary $L^2(\mathbb{T})$ Limits for $H^2(\mathbb{D})$ (`arXiv:2401.00567`, §3)

Formalizes `exists_h2_boundary_limit_of_disk`: every $K \in H^2(\mathbb{D})$ admits an
$L^2(\mathbb{T})$ boundary function $k$ with $K(R e^{i\cdot}) \to k$ in $L^2(\mathbb{T})$.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Real Topology

namespace Papers.arxiv_2401_00567

section HardyH2Boundary


/-- Every $K \in H^2(\mathbb{D})$ has an $L^2(\mathbb{T})$ boundary function $k$ such that
$\int_{\mathbb{T}} \|K(R e^{it}) - k(t)\|^2\,d\mu_{\mathbb{T}} \to 0$ as $R \to 1^-$. -/
theorem exists_h2_boundary_limit_of_disk {K : ℂ → ℂ} {M2 : ℝ}
    (hK : DifferentiableOn ℂ K (Metric.ball 0 1))
    (hM2 : ∀ R ∈ Set.Ioo (0 : ℝ) 1,
      (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
        ‖K ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ (2 : ℕ) ≤ M2) :
    ∃ k : ℝ → ℂ,
      AEStronglyMeasurable k circleMeasure ∧
      Integrable (fun t : ℝ ↦ ‖k t‖ ^ (2 : ℕ)) circleMeasure ∧
      Tendsto (fun R : ℝ ↦
        ∫ t : ℝ, ‖K ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) - k t‖ ^ (2 : ℕ) ∂circleMeasure)
        (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
  have hhalf : (0 : ℝ) < 1 / 2 := by positivity
  have hhalf1 : (1 / 2 : ℝ) < 1 := by norm_num
  let r₂ : NNReal := ⟨1 / 2, hhalf.le⟩
  let p : FormalMultilinearSeries ℂ ℂ ℂ := cauchyPowerSeries K 0 r₂
  let c : ℕ → ℂ := fun n ↦ p n (fun _ ↦ 1)
  have hfp2 : HasFPowerSeriesOnBall K p 0 (r₂ : ℝ≥0∞) :=
    (hK.mono (Metric.closedBall_subset_ball hhalf1)).hasFPowerSeriesOnBall hhalf
  have hp_app : ∀ (n : ℕ) (w : ℂ), p n (fun _ ↦ w) = c n * w ^ n := fun n w ↦ by
    have h := (p n).map_smul_univ (fun _ : Fin n ↦ w) (fun _ : Fin n ↦ (1 : ℂ))
    simp only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
    rw [h, mul_comm]
  have hc_sum : ∀ {R : ℝ}, 0 < R → R < 1 →
      (∀ w ∈ Metric.closedBall 0 R, HasSum (fun n : ℕ ↦ c n * w ^ n) (K w)) ∧
      Summable (fun n : ℕ ↦ ‖c n‖ * R ^ n) := by
    intro R hR0 hR1
    let rR : NNReal := ⟨(R + 1) / 2, by linarith⟩
    have hrR0 : (0 : ℝ) < (rR : ℝ) := by change 0 < (R + 1) / 2; linarith
    have hrR1 : (rR : ℝ) < 1 := by change (R + 1) / 2 < 1; linarith
    have hfpR : HasFPowerSeriesOnBall K (cauchyPowerSeries K 0 rR) 0 (rR : ℝ≥0∞) :=
      (hK.mono (Metric.closedBall_subset_ball hrR1)).hasFPowerSeriesOnBall hrR0
    have hfp : HasFPowerSeriesOnBall K p 0 (rR : ℝ≥0∞) := hfp2.exchange_radius hfpR
    refine ⟨fun w hw ↦ ?_, ?_⟩
    · have hmem : w ∈ Metric.eball (0 : ℂ) (rR : ℝ≥0∞) := by
        rw [Metric.mem_eball, edist_zero_right, eNorm_lt_coe]
        change ‖w‖ < (R + 1) / 2
        linarith [mem_closedBall_zero_iff.mp hw]
      simpa [hp_app] using hfp.hasSum hmem
    · let r₁ : NNReal := ⟨R, hR0.le⟩
      have hrad : (r₁ : ℝ≥0∞) < p.radius :=
        (ENNReal.coe_lt_coe.mpr (Subtype.mk_lt_mk.mpr (by linarith))).trans_le hfp.r_le
      refine (p.summable_norm_mul_pow hrad).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
      exact mul_le_mul_of_nonneg_right
        (((p n).le_opNorm (fun _ ↦ (1 : ℂ))).trans_eq (by simp)) (by positivity)
  have hparseval_R : ∀ R ∈ Set.Ioo (0 : ℝ) 1,
      ∑' n : ℕ, ‖c n‖ ^ (2 : ℕ) * R ^ (2 * n) ≤ M2 := by
    intro R hR
    obtain ⟨hsum_R, hsumm_R⟩ := hc_sum hR.1 hR.2
    rw [← parseval_circle_integral_sq hR.1.le hsumm_R fun t ↦ ?_]
    · exact hM2 R hR
    · have hmem : (R : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ∈ Metric.closedBall 0 R := by
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.1.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      simpa [mul_pow, ← Complex.exp_nat_mul, mul_assoc] using hsum_R _ hmem
  have hsumm_c2 : Summable (fun n : ℕ ↦ ‖c n‖ ^ (2 : ℕ)) := by
    refine summable_of_sum_le (c := M2) (fun _ ↦ by positivity) fun u ↦ ?_
    have hlim_u : Tendsto (fun R : ℝ ↦ ∑ n ∈ u, ‖c n‖ ^ (2 : ℕ) * R ^ (2 * n))
        (nhdsWithin 1 (Set.Iio 1)) (nhds (∑ n ∈ u, ‖c n‖ ^ (2 : ℕ))) := by
      have hc_u : Continuous fun R : ℝ ↦ ∑ n ∈ u, ‖c n‖ ^ (2 : ℕ) * R ^ (2 * n) := by fun_prop
      simpa using hc_u.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (a := (1 : ℝ)) (s := Set.Iio 1))
    refine le_of_tendsto hlim_u ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with R hR
    have hsumm_R : Summable (fun n : ℕ ↦ ‖c n‖ ^ (2 : ℕ) * R ^ (2 * n)) := by
      obtain ⟨_, hsumm_abs⟩ := hc_sum hR.1 hR.2
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
        (hsumm_abs.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one))
      rw [← summable_nat_add_iff N₀]
      refine ((summable_nat_add_iff N₀).mpr hsumm_abs).of_nonneg_of_le
        (fun n ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hR.1.le _)) fun n ↦ ?_
      have hle := (hN₀ (n + N₀) (Nat.le_add_left _ _)).le
      calc
        ‖c (n + N₀)‖ ^ (2 : ℕ) * R ^ (2 * (n + N₀))
          = (‖c (n + N₀)‖ * R ^ (n + N₀)) * (‖c (n + N₀)‖ * R ^ (n + N₀)) := by ring
        _ ≤ (‖c (n + N₀)‖ * R ^ (n + N₀)) * 1 :=
            mul_le_mul_of_nonneg_left hle (mul_nonneg (norm_nonneg _) (pow_nonneg hR.1.le _))
        _ = ‖c (n + N₀)‖ * R ^ (n + N₀) := mul_one _
    exact (hsumm_R.sum_le_tsum u fun _ _ ↦
      mul_nonneg (sq_nonneg _) (pow_nonneg hR.1.le _)).trans (hparseval_R R hR)
  let S : ℕ → ℝ → ℂ := fun N t ↦
    ∑ n ∈ Finset.range N, c n * Complex.exp ((n : ℂ) * (t : ℂ) * Complex.I)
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
  have hnorm_toLp2 : ∀ {g : ℝ → ℂ} (hg : MemLp g 2 circleMeasure),
      ‖hg.toLp g‖ ^ (2 : ℕ) = ∫ t : ℝ, ‖g t‖ ^ (2 : ℕ) ∂circleMeasure := by
    intro g hg
    rw [Lp.norm_toLp g hg]
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have heq := hg.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
    rw [heq, h2, ENNReal.toReal_ofReal (by positivity)]
    have hpos : 0 ≤ ∫ t : ℝ, ‖g t‖ ^ (2 : ℝ) ∂circleMeasure :=
      integral_nonneg fun _ ↦ by positivity
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpos]
    norm_num
  have htendsto_tail : ∀ {f : ℕ → ℝ}, Summable f →
      Tendsto (fun N : ℕ ↦ ∑' n : ℕ, f (n + N)) atTop (nhds 0) := by
    intro f hf
    have heq : ∀ N : ℕ, ∑' n : ℕ, f (n + N) = (∑' n : ℕ, f n) - ∑ n ∈ Finset.range N, f n := by
      intro N
      linarith [hf.sum_add_tsum_nat_add N]
    simp_rw [heq]
    have h0 : Tendsto (fun N : ℕ ↦ (∑' n : ℕ, f n) - ∑ n ∈ Finset.range N, f n) atTop
        (nhds ((∑' n : ℕ, f n) - ∑' n : ℕ, f n)) :=
      tendsto_const_nhds.sub hf.hasSum.tendsto_sum_nat
    rwa [sub_self] at h0
  have hS_memLp : ∀ N : ℕ, MemLp (S N) 2 circleMeasure := fun N ↦
    hcont_memLp2 (by fun_prop)
  have hS_diff_norm : ∀ {N M' : ℕ}, N ≤ M' →
      ∫ t : ℝ, ‖S M' t - S N t‖ ^ (2 : ℕ) ∂circleMeasure =
        ∑ n ∈ Finset.Ico N M', ‖c n‖ ^ (2 : ℕ) := by
    intro N M' hNM
    rw [integral_circleMeasure_real_eq]
    let d : ℕ → ℂ := fun n ↦ if n ∈ Finset.Ico N M' then c n else 0
    have hd_summ : Summable (fun n : ℕ ↦ ‖d n‖ * (1 : ℝ) ^ n) := by
      refine summable_of_ne_finset_zero (s := Finset.range M') fun n hn ↦ ?_
      have hnot : n ∉ Finset.Ico N M' := fun h ↦ hn (Finset.mem_range.mpr (Finset.mem_Ico.mp h).2)
      dsimp [d]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, norm_zero, zero_mul]
    have hd_sum : ∀ t : ℝ, HasSum
        (fun n : ℕ ↦ d n * ((1 : ℝ) : ℂ) ^ n * Complex.exp ((n : ℂ) * (t : ℂ) * Complex.I))
        (S M' t - S N t) := by
      intro t
      have hfin : (∑ n ∈ Finset.range M',
          d n * ((1 : ℝ) : ℂ) ^ n * Complex.exp ((n : ℂ) * (t : ℂ) * Complex.I)) =
          S M' t - S N t := by
        simp only [d, Complex.ofReal_one, one_pow, mul_one, ite_mul, zero_mul,
          ← Finset.sum_filter, S]
        have hfilt : (Finset.range M').filter (fun n ↦ n ∈ Finset.Ico N M') = Finset.Ico N M' := by
          ext n
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
          tauto
        rw [hfilt, Finset.sum_Ico_eq_sub _ hNM]
      rw [← hfin]
      exact hasSum_sum_of_ne_finset_zero fun n hn ↦ by
        have hnot : n ∉ Finset.Ico N M' := fun h ↦ hn (Finset.mem_range.mpr (Finset.mem_Ico.mp h).2)
        dsimp [d]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, zero_mul, zero_mul]
    have hp := parseval_circle_integral_sq zero_le_one hd_summ hd_sum
    rw [hp]
    have htsum_eq : (∑' n : ℕ, ‖d n‖ ^ (2 : ℕ) * (1 : ℝ) ^ (2 * n)) =
        ∑ n ∈ Finset.Ico N M', ‖c n‖ ^ (2 : ℕ) := by
      rw [tsum_eq_sum (s := Finset.range M') (fun n hn ↦ by
        have hnot : n ∉ Finset.Ico N M' := fun h ↦ hn (Finset.mem_range.mpr (Finset.mem_Ico.mp h).2)
        dsimp [d]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, norm_zero, sq, zero_mul, zero_mul])]
      have hterm_eq : ∀ n ∈ Finset.range M', ‖d n‖ ^ (2 : ℕ) * (1 : ℝ) ^ (2 * n) =
          if n ∈ Finset.Ico N M' then ‖c n‖ ^ (2 : ℕ) else 0 := fun n _ ↦ by
        dsimp [d]; split_ifs <;> simp
      rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_filter]
      have hfilt : (Finset.range M').filter (fun n ↦ n ∈ Finset.Ico N M') = Finset.Ico N M' := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        tauto
      rw [hfilt]
    exact htsum_eq
  let uLp : ℕ → Lp ℂ 2 circleMeasure := fun N ↦ (hS_memLp N).toLp (S N)
  have huLp_cauchy : CauchySeq uLp := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have htail : Tendsto (fun N : ℕ ↦ ∑' n : ℕ, ‖c (n + N)‖ ^ (2 : ℕ)) atTop (nhds 0) :=
      htendsto_tail hsumm_c2
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (htail.eventually (gt_mem_nhds (sq_pos_of_pos hε)))
    refine ⟨N₀, fun n hn m hm ↦ ?_⟩
    wlog hnm : n ≤ m generalizing n m with H
    · rw [dist_comm]; exact H m hm n hn (le_of_not_ge hnm)
    rw [dist_comm, dist_eq_norm]
    have hdiff_eq : uLp m - uLp n = (hS_memLp m |>.sub (hS_memLp n)).toLp (S m - S n) :=
      (MemLp.toLp_sub (hS_memLp m) (hS_memLp n)).symm
    rw [hdiff_eq]
    have hlt_sq : ‖(hS_memLp m |>.sub (hS_memLp n)).toLp (S m - S n)‖ ^ (2 : ℕ) < ε ^ (2 : ℕ) := by
      rw [hnorm_toLp2 ((hS_memLp m).sub (hS_memLp n))]
      simp only [Pi.sub_apply]
      rw [hS_diff_norm hnm]
      have hico_le : ∑ k ∈ Finset.Ico n m, ‖c k‖ ^ (2 : ℕ) ≤ ∑' k : ℕ, ‖c (k + n)‖ ^ (2 : ℕ) := by
        have hshift : ∑ k ∈ Finset.Ico n m, ‖c k‖ ^ (2 : ℕ) =
            ∑ k ∈ Finset.range (m - n), ‖c (k + n)‖ ^ (2 : ℕ) := by
          rw [Finset.sum_Ico_eq_sum_range]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring_nf
        rw [hshift]
        exact ((summable_nat_add_iff n).mpr hsumm_c2).sum_le_tsum _ fun _ _ ↦ by positivity
      exact hico_le.trans_lt (hN₀ n hn)
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hlt_sq
  obtain ⟨kLp, hkLp_lim⟩ := cauchySeq_tendsto_of_complete huLp_cauchy
  let k : ℝ → ℂ := kLp
  have hk_memLp : MemLp k 2 circleMeasure := Lp.memLp kLp
  have hk_int2 : Integrable (fun t : ℝ ↦ ‖k t‖ ^ (2 : ℕ)) circleMeasure := by
    have h := hk_memLp.integrable_norm_rpow (by norm_num) (by norm_num)
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h
  refine ⟨k, hk_memLp.aestronglyMeasurable, hk_int2, ?_⟩
  have hformula_R : ∀ R ∈ Set.Ioo (0 : ℝ) 1,
      ∫ t : ℝ, ‖K ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) - k t‖ ^ (2 : ℕ) ∂circleMeasure =
        ∑' n : ℕ, ‖c n‖ ^ (2 : ℕ) * (1 - R ^ n) ^ (2 : ℕ) := by
    intro R hR
    obtain ⟨hsum_R, hsumm_R⟩ := hc_sum hR.1 hR.2
    let KR : ℝ → ℂ := fun t ↦ K ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
    have hKR_cont : Continuous KR :=
      hK.continuousOn.comp_continuous
        (f := fun t : ℝ ↦ (R : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) (by fun_prop) fun t ↦ by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.1.le,
            Complex.norm_exp_ofReal_mul_I, mul_one]; exact hR.2
    have hKR_memLp : MemLp KR 2 circleMeasure := hcont_memLp2 hKR_cont
    have hpart_R : ∀ N : ℕ,
        ∫ t : ℝ, ‖KR t - S N t‖ ^ (2 : ℕ) ∂circleMeasure =
          (∑ n ∈ Finset.range N, ‖c n‖ ^ (2 : ℕ) * (1 - R ^ n) ^ (2 : ℕ)) +
            ∑' n : ℕ, ‖c (n + N)‖ ^ (2 : ℕ) * R ^ (2 * (n + N)) := by
      intro N
      rw [integral_circleMeasure_real_eq]
      let b : ℕ → ℂ := fun n ↦ if n < N then c n * (((R ^ n - 1 : ℝ) : ℂ)) else c n * (R : ℂ) ^ n
      have hb_summ : Summable (fun n : ℕ ↦ ‖b n‖ * (1 : ℝ) ^ n) := by
        rw [← summable_nat_add_iff N]
        refine ((summable_nat_add_iff N).mpr hsumm_R).of_nonneg_of_le
          (fun _ ↦ by positivity) fun n ↦ ?_
        have hnot : ¬ (n + N < N) := by omega
        simp [b, hnot, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.1.le]
      have hb_sum : ∀ t : ℝ, HasSum
          (fun n : ℕ ↦ b n * ((1 : ℝ) : ℂ) ^ n * Complex.exp ((n : ℂ) * (t : ℂ) * Complex.I))
          (KR t - S N t) := by
        intro t
        have hmem : (R : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ∈ Metric.closedBall 0 R := by
          rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.1.le,
            Complex.norm_exp_ofReal_mul_I, mul_one]
        have hKR_has : HasSum (fun n : ℕ ↦
            c n * (R : ℂ) ^ n * Complex.exp ((n : ℂ) * (t : ℂ) * Complex.I)) (KR t) := by
          simpa [KR, mul_pow, ← Complex.exp_nat_mul, mul_assoc] using hsum_R _ hmem
        have hS_has : HasSum (fun n : ℕ ↦
            if n < N then c n * Complex.exp ((n : ℂ) * (t : ℂ) * Complex.I) else 0) (S N t) := by
          have hfin_s : (∑ n ∈ Finset.range N,
              if n < N then c n * Complex.exp ((n : ℂ) * (t : ℂ) * Complex.I) else 0) = S N t :=
            Finset.sum_congr rfl fun n hn ↦ by simp [Finset.mem_range.mp hn]
          rw [← hfin_s]
          refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
          split_ifs with hlt
          · exact absurd (Finset.mem_range.mpr hlt) hn
          · rfl
        refine (hKR_has.sub hS_has).congr_fun fun n ↦ ?_
        by_cases hn : n < N
        · simp only [b, hn, ↓reduceIte, Complex.ofReal_one, one_pow, mul_one, Complex.ofReal_sub,
            Complex.ofReal_pow]
          ring
        · simp [b, hn]
      rw [parseval_circle_integral_sq zero_le_one hb_summ hb_sum]
      have hsumm_b2 : Summable (fun n : ℕ ↦ ‖b n‖ ^ (2 : ℕ) * (1 : ℝ) ^ (2 * n)) := by
        rw [← summable_nat_add_iff N]
        refine ((summable_nat_add_iff N).mpr hsumm_c2).of_nonneg_of_le
          (fun _ ↦ by positivity) fun n ↦ ?_
        have hnot : ¬ (n + N < N) := by omega
        have hpow : R ^ ((n + N) * 2) ≤ 1 := pow_le_one₀ hR.1.le hR.2.le
        simp only [b, hnot, ↓reduceIte, one_pow, mul_one, norm_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hR.1.le, mul_pow, ← pow_mul]
        exact (mul_le_mul_of_nonneg_left hpow (sq_nonneg _)).trans_eq (mul_one _)
      rw [← hsumm_b2.sum_add_tsum_nat_add N]
      congr 1
      · refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hlt := Finset.mem_range.mp hn
        simp only [b, hlt, ↓reduceIte, one_pow, mul_one, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, mul_pow, sq_abs]
        congr 1
        ring
      · refine tsum_congr fun n ↦ ?_
        have hnot : ¬ (n + N < N) := by omega
        simp [b, hnot, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.1.le,
          mul_pow, ← pow_mul, mul_comm 2 (n + N)]
    have hlim_lhs : Tendsto (fun N : ℕ ↦ ∫ t : ℝ, ‖KR t - S N t‖ ^ (2 : ℕ) ∂circleMeasure)
        atTop (nhds (∫ t : ℝ, ‖KR t - k t‖ ^ (2 : ℕ) ∂circleMeasure)) := by
      have hLp_lim : Tendsto (fun N : ℕ ↦ ‖hKR_memLp.toLp KR - uLp N‖ ^ (2 : ℕ))
          atTop (nhds (‖hKR_memLp.toLp KR - kLp‖ ^ (2 : ℕ))) :=
        ((tendsto_const_nhds.sub hkLp_lim).norm.pow 2)
      have heq_n : ∀ N : ℕ, ‖hKR_memLp.toLp KR - uLp N‖ ^ (2 : ℕ) =
          ∫ t : ℝ, ‖KR t - S N t‖ ^ (2 : ℕ) ∂circleMeasure := by
        intro N
        have hdiff_eq : hKR_memLp.toLp KR - uLp N = (hKR_memLp.sub (hS_memLp N)).toLp (KR - S N) :=
          (MemLp.toLp_sub hKR_memLp (hS_memLp N)).symm
        rw [hdiff_eq]
        exact hnorm_toLp2 (hKR_memLp.sub (hS_memLp N))
      have heq_lim : ‖hKR_memLp.toLp KR - kLp‖ ^ (2 : ℕ) =
          ∫ t : ℝ, ‖KR t - k t‖ ^ (2 : ℕ) ∂circleMeasure := by
        have hk_eq : hk_memLp.toLp k = kLp := Lp.toLp_coeFn kLp hk_memLp
        have hcoe : hKR_memLp.toLp KR - kLp = (hKR_memLp.sub hk_memLp).toLp (KR - k) := by
          conv_lhs => rw [← hk_eq]
          exact (MemLp.toLp_sub hKR_memLp hk_memLp).symm
        rw [hcoe]
        exact hnorm_toLp2 (hKR_memLp.sub hk_memLp)
      simp_rw [heq_n, heq_lim] at hLp_lim
      exact hLp_lim
    have hlim_rhs : Tendsto (fun N : ℕ ↦
          (∑ n ∈ Finset.range N, ‖c n‖ ^ (2 : ℕ) * (1 - R ^ n) ^ (2 : ℕ)) +
            ∑' n : ℕ, ‖c (n + N)‖ ^ (2 : ℕ) * R ^ (2 * (n + N)))
        atTop (nhds (∑' n : ℕ, ‖c n‖ ^ (2 : ℕ) * (1 - R ^ n) ^ (2 : ℕ))) := by
      have hsumm_1R : Summable (fun n : ℕ ↦ ‖c n‖ ^ (2 : ℕ) * (1 - R ^ n) ^ (2 : ℕ)) := by
        refine hsumm_c2.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
        have h01 : 0 ≤ 1 - R ^ n := sub_nonneg.mpr (pow_le_one₀ hR.1.le hR.2.le)
        have hle1 : 1 - R ^ n ≤ 1 := sub_le_self _ (pow_nonneg hR.1.le _)
        have hpow1 : (1 - R ^ n) ^ (2 : ℕ) ≤ 1 := pow_le_one₀ h01 hle1
        exact (mul_le_mul_of_nonneg_left hpow1 (sq_nonneg ‖c n‖)).trans_eq (mul_one _)
      have hsumm_R2 : Summable (fun n : ℕ ↦ ‖c n‖ ^ (2 : ℕ) * R ^ (2 * n)) := by
        refine hsumm_c2.of_nonneg_of_le
          (fun n ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hR.1.le _)) fun n ↦ ?_
        have hpow2 : R ^ (2 * n) ≤ 1 := pow_le_one₀ hR.1.le hR.2.le
        exact (mul_le_mul_of_nonneg_left hpow2 (sq_nonneg ‖c n‖)).trans_eq (mul_one _)
      simpa using (hsumm_1R.hasSum.tendsto_sum_nat).add (htendsto_tail hsumm_R2)
    simp_rw [hpart_R] at hlim_lhs
    exact tendsto_nhds_unique hlim_lhs hlim_rhs
  have htsum_tendsto : Tendsto (fun R : ℝ ↦ ∑' n : ℕ, ‖c n‖ ^ (2 : ℕ) * (1 - R ^ n) ^ (2 : ℕ))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
      ((htendsto_tail hsumm_c2).eventually (gt_mem_nhds (half_pos hε)))
    have htail_small : ∑' n : ℕ, ‖c (n + N₀)‖ ^ (2 : ℕ) < ε / 2 := hN₀ N₀ le_rfl
    have hhead_cont : Continuous fun R : ℝ ↦
        ∑ n ∈ Finset.range N₀, ‖c n‖ ^ (2 : ℕ) * (1 - R ^ n) ^ (2 : ℕ) := by fun_prop
    have hhead_lim : Tendsto (fun R : ℝ ↦
          ∑ n ∈ Finset.range N₀, ‖c n‖ ^ (2 : ℕ) * (1 - R ^ n) ^ (2 : ℕ))
        (nhds 1) (nhds 0) := by
      simpa using (hhead_cont.continuousAt (x := (1 : ℝ))).tendsto
    obtain ⟨δ, hδ0, hδ⟩ :=
      Metric.eventually_nhds_iff.mp (Metric.tendsto_nhds.mp hhead_lim (ε / 2) (half_pos hε))
    refine ⟨min δ 1, lt_min hδ0 zero_lt_one, fun R hR hdist ↦ ?_⟩
    have hR0 : 0 < R := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hR)] at hdist
      linarith [lt_of_lt_of_le hdist (min_le_right _ _)]
    have hsumm_1R : Summable (fun n : ℕ ↦ ‖c n‖ ^ (2 : ℕ) * (1 - R ^ n) ^ (2 : ℕ)) := by
      refine hsumm_c2.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
      have h01 : 0 ≤ 1 - R ^ n := sub_nonneg.mpr (pow_le_one₀ hR0.le hR.le)
      have hle1 : 1 - R ^ n ≤ 1 := sub_le_self _ (pow_nonneg hR0.le _)
      have hpow1 : (1 - R ^ n) ^ (2 : ℕ) ≤ 1 := pow_le_one₀ h01 hle1
      exact (mul_le_mul_of_nonneg_left hpow1 (sq_nonneg ‖c n‖)).trans_eq (mul_one _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ by positivity),
      ← hsumm_1R.sum_add_tsum_nat_add N₀]
    have hhead_lt : ∑ n ∈ Finset.range N₀, ‖c n‖ ^ (2 : ℕ) * (1 - R ^ n) ^ (2 : ℕ) < ε / 2 := by
      have h1 := hδ (lt_of_lt_of_le hdist (min_le_left _ _))
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)] at h1
    have htail_le : ∑' n : ℕ, ‖c (n + N₀)‖ ^ (2 : ℕ) * (1 - R ^ (n + N₀)) ^ (2 : ℕ) ≤
        ∑' n : ℕ, ‖c (n + N₀)‖ ^ (2 : ℕ) := by
      refine ((summable_nat_add_iff N₀).mpr hsumm_1R).tsum_le_tsum (fun n ↦ ?_)
        ((summable_nat_add_iff N₀).mpr hsumm_c2)
      have h01 : 0 ≤ 1 - R ^ (n + N₀) := sub_nonneg.mpr (pow_le_one₀ hR0.le hR.le)
      have hle1 : 1 - R ^ (n + N₀) ≤ 1 := sub_le_self _ (pow_nonneg hR0.le _)
      have hpow1 : (1 - R ^ (n + N₀)) ^ (2 : ℕ) ≤ 1 := pow_le_one₀ h01 hle1
      exact (mul_le_mul_of_nonneg_left hpow1 (sq_nonneg ‖c (n + N₀)‖)).trans_eq (mul_one _)
    linarith
  refine htsum_tendsto.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with R hR
  exact (hformula_R R hR).symm

end HardyH2Boundary

end Papers.arxiv_2401_00567
