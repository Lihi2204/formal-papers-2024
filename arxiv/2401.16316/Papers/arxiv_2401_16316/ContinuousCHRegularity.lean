module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amanda E. Diegel, Cheng Wang, Steven M.
   Wise, "Convergence Analysis of a Preconditioned Steepest Descent Solver for the Cahn-Hilliard
   Equation with Logarithmic Potential", arXiv:2401.16316 (v1),
   https://arxiv.org/abs/2401.16316v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.PeriodicSobolev.Operators
public import Papers.arxiv_2401_16316.ContinuousCH
public import Papers.arxiv_2401_16316.ConvexSplitting
public import Papers.arxiv_2401_16316.TorusSpaces
public import Papers.arxiv_2401_16316.TorusSobolev
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Regularity Consequences, Temporal Taylor Remainder, and All-Time Cahn--Hilliard PDE

Derives from $\Phi \in \mathcal{R}$ (Equation (2.7)) and strict separation (Equation (2.11)) the
all-time $H^6_{\mathrm{per}}$ / $C^4_{\mathrm{per}}$ bounds, the continuous representative
$\partial_t \Phi \in C([0,T]; C_{\mathrm{per}})$ with uniform $H^1_{\mathrm{per}}$ bound, the
second-order temporal Taylor remainder estimate, and the pointwise Cahn--Hilliard PDE everywhere
on $[0, T] \times \mathbb{T}^2$.

## Main declarations

- `Papers.arxiv_2401_16316.regularity_consequences`: all-time $H^6_x$ / $C^4_x$ /
  $C_t C^0_x$ / $L^\infty_t H^1_x$ bounds from `InRegularityClass`.
- `Papers.arxiv_2401_16316.taylor_time_remainder`: temporal Taylor remainder bound in
  $C^0_{\mathrm{per}}(\Omega)$.
- `Papers.arxiv_2401_16316.continuousCH_pde_everywhere`: all-time pointwise PDE
  $\partial_t \Phi = \Delta \mu$ on $[0, T] \times \mathbb{T}^2$.

## Source correspondence

- `psd_final.tex` (arXiv:2401.16316v1), Sections 2.2, 2.3:
  Sobolev/Taylor/PDE consequences of `\label{assumption:regularity.1}` and
  `\label{assumption:separation}`.

## Formalization notes

None in the results established in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_16316

open MeasureTheory Set Filter TopologicalSpace
open scoped NNReal ContDiff Topology

/-- Regularity consequences of $\Phi \in \mathcal{R}$ (Equation (2.7)):
at every $t \in [0, T]$, $\Phi(t) \in H^6_{\mathrm{per}}$ and admits a $C^4_{\mathrm{per}}$
representative with uniform bounds, while $\partial_t \Phi$ admits a continuous representative
in $C([0,T]; C_{\mathrm{per}})$ with a uniform $H^1_{\mathrm{per}}$ bound. -/
theorem regularity_consequences {T : ℝ} (hT : 0 < T) {Φ : ℝ → TorusCk 2}
    (hR : InRegularityClass T Φ) :
    (∃ B₆ : ℝ, 0 ≤ B₆ ∧ ∀ t ∈ Icc 0 T,
      ∃ hmem : UnitAddTorus.MemPeriodicSobolev 1 6 (TorusCk.toPeriodicL2 (Φ t)),
        ‖(⟨TorusCk.toPeriodicL2 (Φ t), hmem⟩ : UnitAddTorus.PeriodicSobolev 2 1 6)‖ ≤ B₆ ∧
        ∃ w : TorusCk 4, (∀ z, w z = Φ t z) ∧
          ‖w‖ ≤ ‖(periodicSobolevToTorusCk (k := 4) (m := 6) (by omega))‖ * B₆) ∧
    (∃ Φ_t : ℝ → TorusCk 2, ∃ Φ_t_cont : ℝ → TorusCk 0, ∃ M₁ : ℝ, 0 ≤ M₁ ∧
      TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ Φ Φ_t 1 ∧
      ContinuousOn Φ_t_cont (Icc 0 T) ∧
      (fun t ↦ TorusCk.toLowerL (by omega : 0 ≤ 2) (Φ_t t)) =ᵐ[volume.restrict (Ioo 0 T)]
        Φ_t_cont ∧
      (∃ Φ_tt : ℝ → TorusCk 0,
        TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
          (fun t ↦ TorusCk.toLowerL (by omega : 0 ≤ 2) (Φ_t t)) Φ_tt 1 ∧
        IntegrableOn (fun t ↦ ‖Φ_tt t‖ ^ 2) (Ioo 0 T)) ∧
      ∀ t ∈ Icc 0 T,
        ∃ hmem : UnitAddTorus.MemPeriodicSobolev 1 1 (TorusCk.toPeriodicL2 (Φ_t_cont t)),
          ‖(⟨TorusCk.toPeriodicL2 (Φ_t_cont t), hmem⟩ :
            UnitAddTorus.PeriodicSobolev 2 1 1)‖ ≤ M₁) := by
  rw [inRegularityClass_iff] at hR
  rcases hR with ⟨hΦ_cont, -, ⟨Φ_t, hd1, hint1, Φ_tt, hd2, hint2⟩,
    ⟨B₆_raw, Φ₆, hB₆, hΦ₆_bd, hΦ₆_ae⟩⟩
  refine ⟨⟨TorusCk.sobolevCkNormConst 6 * B₆_raw,
      mul_nonneg (TorusCk.sobolevCkNormConst_pos 6).le hB₆, fun t ht ↦ ?_⟩, ?_⟩
  · have hex_seq : ∀ n : ℕ, ∃ r : ℝ,
        r ∈ Ioo 0 T ∩ Ioo (t - 1 / ((n : ℝ) + 1)) (t + 1 / ((n : ℝ) + 1)) ∧
        TorusCk.toLowerL (by omega : 2 ≤ 6) (Φ₆ r) = Φ r := fun n ↦ by
      let U : Set ℝ := Ioo 0 T ∩ Ioo (t - 1 / ((n : ℝ) + 1)) (t + 1 / ((n : ℝ) + 1))
      have hU_open : IsOpen U := isOpen_Ioo.inter isOpen_Ioo
      have hU_sub : U ⊆ Ioo 0 T := inter_subset_left
      have hU_ne : U.Nonempty := by
        let δn : ℝ := min (T / 3) (1 / (2 * ((n : ℝ) + 1)))
        have hδn_pos : 0 < δn := lt_min (by positivity) (by positivity)
        have hlt1 : δn < 1 / ((n : ℝ) + 1) :=
          (min_le_right _ _).trans_lt (by
            have hpos1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
            nlinarith [div_mul_cancel₀ (1 : ℝ) (show (2 * ((n : ℝ) + 1)) ≠ 0 by positivity),
              div_mul_cancel₀ (1 : ℝ) hpos1.ne'])
        rcases le_or_gt t (T / 2) with hleft | hright
        · refine ⟨t + δn, ⟨by linarith [ht.1], ?_⟩, by linarith, by linarith⟩
          linarith [min_le_left (T / 3) (1 / (2 * ((n : ℝ) + 1)))]
        · refine ⟨t - δn, ⟨?_, by linarith [ht.2]⟩, by linarith, by linarith⟩
          linarith [min_le_left (T / 3) (1 / (2 * ((n : ℝ) + 1)))]
      have hne_bot : (ae (volume.restrict U)).NeBot :=
        ae_neBot.mpr (by
          intro h0
          have h1 := congrArg (fun μ : Measure ℝ ↦ μ Set.univ) h0
          rw [Measure.restrict_apply_univ] at h1
          exact (hU_open.measure_pos volume hU_ne).ne' h1)
      have haeU : ∀ᵐ r ∂(volume.restrict U),
          TorusCk.toLowerL (by omega : 2 ≤ 6) (Φ₆ r) = Φ r :=
        ae_restrict_of_ae_restrict_of_subset hU_sub hΦ₆_ae
      have haeU' : ∀ᵐ r ∂(volume.restrict U),
          r ∈ U ∧ TorusCk.toLowerL (by omega : 2 ≤ 6) (Φ₆ r) = Φ r :=
        (ae_restrict_mem hU_open.measurableSet).and haeU
      exact haeU'.exists
    choose r hrU hr_eq using hex_seq
    have hr_tendsto : Tendsto r atTop (𝓝 t) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn ↦ ?_⟩
      have hn_mem := (hrU n).2
      rw [Real.dist_eq, abs_sub_lt_iff]
      have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
        gcongr
      constructor <;> linarith [hn_mem.1, hn_mem.2]
    have hΦ_lim : Tendsto (fun n ↦ Φ (r n)) atTop (𝓝 (Φ t)) := by
      have hwithin : Tendsto r atTop (𝓝[Icc 0 T] t) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within r hr_tendsto
          (Eventually.of_forall fun n ↦ Ioo_subset_Icc_self (hrU n).1)
      exact (hΦ_cont t ht).tendsto.comp hwithin
    have hL2_lim : Tendsto (fun n ↦ TorusCk.toPeriodicL2 (Φ₆ (r n))) atTop
        (𝓝 (TorusCk.toPeriodicL2 (Φ t))) := by
      have h_eq : (fun n ↦ TorusCk.toPeriodicL2 (Φ₆ (r n))) =
          fun n ↦ TorusCk.toPeriodicL2 (Φ (r n)) := by
        funext n
        rw [← hr_eq n, TorusCk.toPeriodicL2_toLowerL]
      rw [h_eq]
      exact TorusCk.toPeriodicL2.continuous.continuousAt.tendsto.comp hΦ_lim
    let uS : ℕ → UnitAddTorus.PeriodicSobolev 2 1 6 :=
      fun n ↦ TorusCk.toPeriodicSobolev (Φ₆ (r n))
    have huS_bd : ∀ n, ‖uS n‖ ≤ TorusCk.sobolevCkNormConst 6 * B₆_raw := fun n ↦
      (TorusCk.norm_toPeriodicSobolev_le (Φ₆ (r n))).trans
        (mul_le_mul_of_nonneg_left (hΦ₆_bd (r n) (Ioo_subset_Icc_self (hrU n).1))
          (TorusCk.sobolevCkNormConst_pos 6).le)
    have huS_lim : Tendsto (fun n ↦ UnitAddTorus.PeriodicSobolev.toL2 (uS n)) atTop
        (𝓝 (TorusCk.toPeriodicL2 (Φ t))) := by
      simpa only [uS, TorusCk.toPeriodicSobolev_toL2] using hL2_lim
    obtain ⟨hmem, hbd⟩ := memPeriodicSobolev_of_tendsto
      (mul_nonneg (TorusCk.sobolevCkNormConst_pos 6).le hB₆) huS_bd huS_lim
    obtain ⟨-, w, hw_eq, hw_bd⟩ := torusCk4_of_tendsto_torusCk6 (u := fun n ↦ Φ₆ (r n))
      hB₆ (fun n ↦ hΦ₆_bd (r n) (Ioo_subset_Icc_self (hrU n).1)) hL2_lim
    exact ⟨hmem, hbd hmem, w, hw_eq, hw_bd⟩
  · have hΦ_tt_int : IntegrableOn Φ_tt (Ioo 0 T) := by
      have hae_m : AEStronglyMeasurable Φ_tt (volume.restrict (Ioo 0 T)) :=
        hd2.locallyIntegrableOn_deriv.aestronglyMeasurable
      have hc1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioo 0 T) :=
        (continuousOn_const.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
      have hdom : IntegrableOn (fun r ↦ (1 + ‖Φ_tt r‖ ^ 2) / 2) (Ioo 0 T) :=
        (hc1.add hint2).div_const 2
      refine hdom.mono' hae_m ?_
      filter_upwards with r
      nlinarith [sq_nonneg (1 - ‖Φ_tt r‖)]
    obtain ⟨Φ_t_cont, hcont_t, hae_t⟩ := hd2.exists_continuousOn_ae_eq hΦ_tt_int
    let M₁sq : ℝ := (1 / T + 1) * TorusCk.sobolevCkNormConst 2 ^ 2 *
        (∫ r in Ioo 0 T, ‖Φ_t r‖ ^ 2) +
      ∫ r in Ioo 0 T, ‖Φ_tt r‖ ^ 2
    have hM₁sq_nn : 0 ≤ M₁sq := by
      have h1 : 0 ≤ ∫ r in Ioo 0 T, ‖Φ_t r‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
      have h2 : 0 ≤ ∫ r in Ioo 0 T, ‖Φ_tt r‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
      have hT_nn : 0 ≤ 1 / T + 1 := by positivity
      positivity
    refine ⟨Φ_t, Φ_t_cont, Real.sqrt M₁sq, Real.sqrt_nonneg _, hd1, hcont_t, hae_t,
      ⟨Φ_tt, hd2, hint2⟩, fun t ht ↦ ?_⟩
    obtain ⟨hmem, hbd⟩ := lions_magenes_h1_bound hT Φ_t Φ_tt Φ_t_cont hcont_t hae_t hd2
      hint1 hint2 ht
    refine ⟨hmem, ?_⟩
    have hsq := hbd hmem
    have hle_sqrt : ‖(⟨TorusCk.toPeriodicL2 (Φ_t_cont t), hmem⟩ :
        UnitAddTorus.PeriodicSobolev 2 1 1)‖ ^ 2 ≤ (Real.sqrt M₁sq) ^ 2 := by
      rw [Real.sq_sqrt hM₁sq_nn]
      exact hsq
    exact le_of_sq_le_sq hle_sqrt (Real.sqrt_nonneg _)

/-- Temporal Taylor remainder estimate for $\Phi \in \mathcal{R}$ (Equation (2.7)):
for $0 \le s \le t \le T$,
$\|\Phi(t) - \Phi(s) - (t - s) \partial_t \Phi(t)\|_{C^0}^2 \le
(t - s)^3 \int_s^t \|\partial_{tt} \Phi(r)\|_{C^0}^2\,dr$. -/
theorem taylor_time_remainder {T : ℝ} (_hT : 0 < T) {Φ Φ_t : ℝ → TorusCk 2}
    {Φ_t_cont Φ_tt : ℝ → TorusCk 0}
    (hΦ_cont : ContinuousOn Φ (Icc 0 T))
    (hd1 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ Φ Φ_t 1)
    (hΦ_t_cont : ContinuousOn Φ_t_cont (Icc 0 T))
    (hae : (fun r ↦ TorusCk.toLowerL (by omega : 0 ≤ 2) (Φ_t r)) =ᵐ[volume.restrict (Ioo 0 T)]
      Φ_t_cont)
    (hd2 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun r ↦ TorusCk.toLowerL (by omega : 0 ≤ 2) (Φ_t r)) Φ_tt 1)
    (hΦ_tt_int : IntegrableOn (fun r ↦ ‖Φ_tt r‖ ^ 2) (Ioo 0 T))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    ‖TorusCk.toLowerL (by omega : 0 ≤ 2) (Φ t - Φ s) - (t - s) • Φ_t_cont t‖ ^ 2 ≤
      (t - s) ^ 3 * ∫ r in Ioo s t, ‖Φ_tt r‖ ^ 2 := by
  rcases eq_or_lt_of_le hst with rfl | hlt
  · simp
  have hΦ_tt_int_u : IntegrableOn Φ_tt (Ioo 0 T) := by
    have hae_m : AEStronglyMeasurable Φ_tt (volume.restrict (Ioo 0 T)) :=
      hd2.locallyIntegrableOn_deriv.aestronglyMeasurable
    have hc1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioo 0 T) :=
      (continuousOn_const.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hdom : IntegrableOn (fun r ↦ (1 + ‖Φ_tt r‖ ^ 2) / 2) (Ioo 0 T) :=
      (hc1.add hΦ_tt_int).div_const 2
    refine hdom.mono' hae_m ?_
    filter_upwards with r
    nlinarith [sq_nonneg (1 - ‖Φ_tt r‖)]
  have hΦ0_cont : ContinuousOn (fun r ↦ TorusCk.toLowerL (by omega : 0 ≤ 2) (Φ r)) (Icc 0 T) :=
    (TorusCk.toLowerL (by omega : 0 ≤ 2)).continuous.comp_continuousOn hΦ_cont
  have hd1_0 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun r ↦ TorusCk.toLowerL (by omega : 0 ≤ 2) (Φ r)) Φ_t_cont 1 :=
    (hd1.clm_comp (TorusCk.toLowerL (by omega : 0 ≤ 2))).congr_ae_deriv hae
  have hΦ_t_int : IntegrableOn Φ_t_cont (Ioo 0 T) :=
    (hΦ_t_cont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hint_eq := hd1_0.integral_eq_sub hΦ_t_int hΦ0_cont EventuallyEq.rfl
    ⟨hs, hst.trans ht⟩ ⟨hs.trans hst, ht⟩
  have hsub_open : (⟨Ioo s t, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo 0 T, isOpen_Ioo⟩ :=
    Ioo_subset_Ioo hs ht
  have hd2_st : TauCeti.HasWeakLineDerivOn volume ⟨Ioo s t, isOpen_Ioo⟩
      (fun r ↦ TorusCk.toLowerL (by omega : 0 ≤ 2) (Φ_t r)) Φ_tt 1 := hd2.mono hsub_open
  have hint_tt_st : IntegrableOn Φ_tt (Ioo s t) :=
    hΦ_tt_int_u.mono_set (Ioo_subset_Ioo hs ht)
  have hcont_t_st : ContinuousOn Φ_t_cont (Icc s t) :=
    hΦ_t_cont.mono (Icc_subset_Icc hs ht)
  have hae_st : (fun r ↦ TorusCk.toLowerL (by omega : 0 ≤ 2) (Φ_t r)) =ᵐ[volume.restrict (Ioo s t)]
      Φ_t_cont :=
    hae.filter_mono (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo hs ht) le_rfl))
  let φ : ℝ → ℝ := fun r ↦ r - s
  have hφ_cd : ContDiff ℝ 1 φ := contDiff_id.sub contDiff_const
  have hφ_deriv : ∀ r, deriv φ r = 1 := fun r ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ x - s) 1 r := by
      simpa using (hasDerivAt_id r).sub_const s
    exact h1.deriv
  have hibp := hd2_st.integral_deriv_smul_eq_sub hint_tt_st hcont_t_st hae_st hst hφ_cd
  simp_rw [hφ_deriv, one_smul] at hibp
  have hφ_s : φ s = 0 := sub_self s
  rw [hφ_s, zero_smul, sub_zero] at hibp
  have hdiff_int : TorusCk.toLowerL (by omega : 0 ≤ 2) (Φ t - Φ s) - (t - s) • Φ_t_cont t =
      -∫ r in s..t, (r - s) • Φ_tt r := by
    rw [map_sub]
    have heq1 : ∫ r in s..t, Φ_t_cont r = (t - s) • Φ_t_cont t - ∫ r in s..t, (r - s) • Φ_tt r :=
      hibp
    rw [hint_eq] at heq1
    have hsub : TorusCk.toLowerL (by omega : 0 ≤ 2) (Φ t) -
        TorusCk.toLowerL (by omega : 0 ≤ 2) (Φ s) =
        (t - s) • Φ_t_cont t - ∫ r in s..t, (r - s) • Φ_tt r := heq1
    rw [hsub]
    abel
  have hnorm_le : ‖TorusCk.toLowerL (by omega : 0 ≤ 2) (Φ t - Φ s) - (t - s) • Φ_t_cont t‖ ≤
      (t - s) * ∫ r in Ioo s t, ‖Φ_tt r‖ := by
    rw [hdiff_int, norm_neg]
    have h1 := intervalIntegral.norm_integral_le_integral_norm
      (μ := volume) (f := fun r ↦ (r - s) • Φ_tt r) hst
    have h1_rhs : ∫ r in s..t, ‖(r - s) • Φ_tt r‖ = ∫ r in Ioo s t, |r - s| * ‖Φ_tt r‖ := by
      rw [intervalIntegral.integral_of_le hst, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      simp_rw [norm_smul, Real.norm_eq_abs]
    rw [h1_rhs] at h1
    have hsmul_int : IntegrableOn (fun r ↦ |r - s| * ‖Φ_tt r‖) (Ioo s t) := by
      have hae_m : AEStronglyMeasurable (fun r ↦ |r - s| * ‖Φ_tt r‖)
          (volume.restrict (Ioo s t)) :=
        ((continuous_id.sub continuous_const).abs.continuousOn.aestronglyMeasurable
          measurableSet_Ioo).mul hint_tt_st.aestronglyMeasurable.norm
      have hdom : IntegrableOn (fun r ↦ (t - s) * ‖Φ_tt r‖) (Ioo s t) :=
        hint_tt_st.norm.const_mul (t - s)
      refine hdom.mono' hae_m ?_
      refine (ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ ?_
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_right (by rw [abs_of_pos (sub_pos.mpr hr.1)]; linarith [hr.2])
        (norm_nonneg _)
    have hmono : ∫ r in Ioo s t, |r - s| * ‖Φ_tt r‖ ≤
        (t - s) * ∫ r in Ioo s t, ‖Φ_tt r‖ := by
      have hle := setIntegral_mono_ae_restrict hsmul_int (hint_tt_st.norm.const_mul (t - s)) (by
        refine (ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ ?_
        exact mul_le_mul_of_nonneg_right (by rw [abs_of_pos (sub_pos.mpr hr.1)]; linarith [hr.2])
          (norm_nonneg _))
      rwa [MeasureTheory.integral_const_mul] at hle
    exact h1.trans hmono
  have hcs : (∫ r in Ioo s t, ‖Φ_tt r‖) ^ 2 ≤ (t - s) * ∫ r in Ioo s t, ‖Φ_tt r‖ ^ 2 := by
    let S1 : ℝ := ∫ r in Ioo s t, ‖Φ_tt r‖
    let S2 : ℝ := ∫ r in Ioo s t, ‖Φ_tt r‖ ^ 2
    have h_len : (volume.restrict (Ioo s t)).real Set.univ = t - s := by
      rw [Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioo,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hst)]
    have h_i1 : IntegrableOn (fun r ↦ ‖Φ_tt r‖) (Ioo s t) := hint_tt_st.norm
    have h_i2 : IntegrableOn (fun r ↦ ‖Φ_tt r‖ ^ 2) (Ioo s t) :=
      hΦ_tt_int.mono_set (Ioo_subset_Ioo hs ht)
    have hiA : IntegrableOn (fun r ↦ (t - s) ^ 2 * ‖Φ_tt r‖ ^ 2) (Ioo s t) :=
      h_i2.const_mul ((t - s) ^ 2)
    have hiB : IntegrableOn (fun r ↦ 2 * (t - s) * S1 * ‖Φ_tt r‖) (Ioo s t) :=
      h_i1.const_mul (2 * (t - s) * S1)
    have hiAB : IntegrableOn
        (fun r ↦ (t - s) ^ 2 * ‖Φ_tt r‖ ^ 2 - 2 * (t - s) * S1 * ‖Φ_tt r‖) (Ioo s t) :=
      hiA.sub hiB
    have h_ic : IntegrableOn (fun _ : ℝ ↦ S1 ^ 2) (Ioo s t) :=
      (continuousOn_const.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    have h_quad : 0 ≤ ∫ r in Ioo s t, ((t - s) * ‖Φ_tt r‖ - S1) ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have h_exp : (fun r ↦ ((t - s) * ‖Φ_tt r‖ - S1) ^ 2) =
        fun r ↦ ((t - s) ^ 2 * ‖Φ_tt r‖ ^ 2 - 2 * (t - s) * S1 * ‖Φ_tt r‖) + S1 ^ 2 := by
      funext r; ring
    rw [h_exp, integral_add hiAB h_ic, integral_sub hiA hiB,
      integral_const_mul ((t - s) ^ 2), integral_const_mul (2 * (t - s) * S1),
      integral_const, h_len, smul_eq_mul] at h_quad
    change 0 ≤ (t - s) ^ 2 * S2 - 2 * (t - s) * S1 * S1 + (t - s) * S1 ^ 2 at h_quad
    have h_fac : (t - s) ^ 2 * S2 - 2 * (t - s) * S1 * S1 + (t - s) * S1 ^ 2 =
        (t - s) * ((t - s) * S2 - S1 ^ 2) := by ring
    rw [h_fac] at h_quad
    have hpos : 0 < t - s := sub_pos.mpr hlt
    nlinarith
  have hsq : ‖TorusCk.toLowerL (by omega : 0 ≤ 2) (Φ t - Φ s) - (t - s) • Φ_t_cont t‖ ^ 2 ≤
      ((t - s) * ∫ r in Ioo s t, ‖Φ_tt r‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  calc ‖TorusCk.toLowerL (by omega : 0 ≤ 2) (Φ t - Φ s) - (t - s) • Φ_t_cont t‖ ^ 2
      ≤ ((t - s) * ∫ r in Ioo s t, ‖Φ_tt r‖) ^ 2 := hsq
    _ = (t - s) ^ 2 * (∫ r in Ioo s t, ‖Φ_tt r‖) ^ 2 := by ring
    _ ≤ (t - s) ^ 2 * ((t - s) * ∫ r in Ioo s t, ‖Φ_tt r‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = (t - s) ^ 3 * ∫ r in Ioo s t, ‖Φ_tt r‖ ^ 2 := by ring

private lemma torusCosCoeff_laplacianL {k : ℕ} (g : TorusCk (k + 2)) (n : Fin 2 → ℤ) :
    UnitAddTorus.torusCosCoeff (TorusCk.toPeriodicL2 (TorusCk.laplacianL g)) n =
      -(UnitAddTorus.periodicFreqSq 1 n) *
        UnitAddTorus.torusCosCoeff (TorusCk.toPeriodicL2 g) n := by
  rw [← TorusCk.toPeriodicSobolev_val (TorusCk.laplacianL g),
    ← TorusCk.toPeriodicSobolev_laplacianL g,
    UnitAddTorus.torusCosCoeff_periodicLaplacianL, TorusCk.toPeriodicSobolev_val]
  ring

private lemma torusSinCoeff_laplacianL {k : ℕ} (g : TorusCk (k + 2)) (n : Fin 2 → ℤ) :
    UnitAddTorus.torusSinCoeff (TorusCk.toPeriodicL2 (TorusCk.laplacianL g)) n =
      -(UnitAddTorus.periodicFreqSq 1 n) *
        UnitAddTorus.torusSinCoeff (TorusCk.toPeriodicL2 g) n := by
  rw [← TorusCk.toPeriodicSobolev_val (TorusCk.laplacianL g),
    ← TorusCk.toPeriodicSobolev_laplacianL g,
    UnitAddTorus.torusSinCoeff_periodicLaplacianL, TorusCk.toPeriodicSobolev_val]
  ring

private lemma eq_of_continuousOn_ae_eq {T : ℝ} (hT : 0 < T) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hae : f =ᵐ[volume.restrict (Ioo 0 T)] g) {t : ℝ} (ht : t ∈ Icc 0 T) :
    f t = g t := by
  have heqOn : Set.EqOn f g (Ioo 0 T) :=
    Measure.eqOn_open_of_ae_eq hae isOpen_Ioo (hf.mono Ioo_subset_Icc_self)
      (hg.mono Ioo_subset_Icc_self)
  let seq : ℕ → ℝ := fun n ↦
    if t ≤ T / 2 then t + min (T / 3) (T / ((n : ℝ) + 3))
    else t - min (T / 3) (T / ((n : ℝ) + 3))
  have hseq_mem : ∀ n : ℕ, seq n ∈ Ioo 0 T := fun n ↦ by
    have hpos : 0 < min (T / 3) (T / ((n : ℝ) + 3)) := lt_min (by positivity) (by positivity)
    have hle : min (T / 3) (T / ((n : ℝ) + 3)) ≤ T / 3 := min_le_left _ _
    by_cases hleft : t ≤ T / 2
    · simp only [seq, hleft, ↓reduceIte]
      exact ⟨by linarith [ht.1], by linarith⟩
    · simp only [seq, hleft, ↓reduceIte]
      exact ⟨by linarith, by linarith [ht.2]⟩
  have hseq_lim : Tendsto seq atTop (𝓝 t) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < ε / max T 1 by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hpos : 0 < min (T / 3) (T / ((n : ℝ) + 3)) := lt_min (by positivity) (by positivity)
    have hdist : dist (seq n) t = min (T / 3) (T / ((n : ℝ) + 3)) := by
      by_cases hleft : t ≤ T / 2
      · simp only [seq, hleft, ↓reduceIte, Real.dist_eq, add_sub_cancel_left]
        exact abs_of_pos hpos
      · simp only [seq, hleft, ↓reduceIte, Real.dist_eq, sub_sub_cancel_left, abs_neg]
        exact abs_of_pos hpos
    rw [hdist]
    have hle1 : min (T / 3) (T / ((n : ℝ) + 3)) ≤ T / ((n : ℝ) + 3) := min_le_right _ _
    have hle2 : T / ((n : ℝ) + 3) ≤ T / ((N : ℝ) + 1) := by
      have hpos1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hle_den : (N : ℝ) + 1 ≤ (n : ℝ) + 3 := by
        have : (N : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      exact div_le_div_of_nonneg_left hT.le hpos1 hle_den
    have hle3 : T / ((N : ℝ) + 1) ≤ max T 1 * (1 / ((N : ℝ) + 1)) := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (le_max_left T 1) (by positivity)
    have hlt4 : max T 1 * (1 / ((N : ℝ) + 1)) < max T 1 * (ε / max T 1) :=
      mul_lt_mul_of_pos_left hN (lt_of_lt_of_le zero_lt_one (le_max_right T 1))
    have hmax_ne : max T 1 ≠ 0 := (lt_of_lt_of_le zero_lt_one (le_max_right T 1)).ne'
    have heq4 : max T 1 * (ε / max T 1) = ε := mul_div_cancel₀ ε hmax_ne
    linarith
  have hwithin : Tendsto seq atTop (𝓝[Icc 0 T] t) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq hseq_lim
      (Eventually.of_forall fun n ↦ Ioo_subset_Icc_self (hseq_mem n))
  have hf_lim : Tendsto (fun n ↦ f (seq n)) atTop (𝓝 (f t)) := (hf t ht).tendsto.comp hwithin
  have hg_lim : Tendsto (fun n ↦ g (seq n)) atTop (𝓝 (g t)) := (hg t ht).tendsto.comp hwithin
  have hfg_eq : (fun n ↦ f (seq n)) = fun n ↦ g (seq n) := funext fun n ↦ heqOn (hseq_mem n)
  rw [hfg_eq] at hf_lim
  exact tendsto_nhds_unique hf_lim hg_lim

private lemma floryHugginsDeriv_hasDerivAt {s : ℝ} (hs1 : -1 < s) (hs2 : s < 1) :
    HasDerivAt floryHugginsDeriv (floryHugginsSecondDeriv s) s := by
  have hfun : floryHugginsDeriv = fun x ↦ Real.log (1 + x) - Real.log (1 - x) :=
    funext floryHugginsDeriv_def
  rw [hfun, floryHugginsSecondDeriv_def]
  have hp : 0 < 1 + s := by linarith
  have hm : 0 < 1 - s := by linarith
  have ha : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 s := by simpa using (hasDerivAt_id s).const_add 1
  have hb : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub 1
  convert (ha.log hp.ne').sub (hb.log hm.ne') using 1
  field_simp [hp.ne', hm.ne']
  ring

private lemma floryHugginsDeriv_lipschitz_sep {ε₀ a b : ℝ} (hε₀ : 0 < ε₀)
    (ha : ε₀ ≤ 1 + a ∧ ε₀ ≤ 1 - a) (hb : ε₀ ≤ 1 + b ∧ ε₀ ≤ 1 - b) :
    |floryHugginsDeriv b - floryHugginsDeriv a| ≤ (2 * ε₀⁻¹) * |b - a| := by
  let K : Set ℝ := Icc (-1 + ε₀) (1 - ε₀)
  have ha_mem : a ∈ K := ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have hb_mem : b ∈ K := ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hderiv : ∀ x ∈ K, HasDerivAt floryHugginsDeriv (floryHugginsSecondDeriv x) x :=
    fun x hx ↦ floryHugginsDeriv_hasDerivAt (by linarith [hx.1]) (by linarith [hx.2])
  have hbd : ∀ x ∈ K, |floryHugginsSecondDeriv x| ≤ 2 * ε₀⁻¹ := fun x hx ↦ by
    have hpos : 0 < floryHugginsSecondDeriv x :=
      floryHugginsSecondDeriv_pos (by linarith [hx.1]) (by linarith [hx.2])
    have hsec := floryHugginsSecondDeriv_le_eight_inv (s := x) (ε₀ := 4 * ε₀) (by positivity)
      (by linarith [hx.1]) (by linarith [hx.2])
    rw [abs_of_pos hpos]
    calc floryHugginsSecondDeriv x ≤ 8 * (4 * ε₀)⁻¹ := hsec
      _ = 2 * ε₀⁻¹ := by ring
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hcont : ContinuousOn floryHugginsDeriv (Icc a b) := fun x hx ↦
      (hderiv x ⟨le_trans ha_mem.1 hx.1, le_trans hx.2 hb_mem.2⟩).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope floryHugginsDeriv floryHugginsSecondDeriv
      hab hcont fun x hx ↦ hderiv x ⟨le_trans ha_mem.1 hx.1.le, le_trans hx.2.le hb_mem.2⟩
    have hpos : 0 < b - a := sub_pos.mpr hab
    have heq : |floryHugginsDeriv b - floryHugginsDeriv a| =
        |floryHugginsSecondDeriv ξ| * |b - a| := by
      rw [← div_mul_cancel₀ (floryHugginsDeriv b - floryHugginsDeriv a) hpos.ne',
        hξ_eq, abs_mul, abs_of_pos hpos]
    rw [heq]
    exact mul_le_mul_of_nonneg_right
      (hbd ξ ⟨le_trans ha_mem.1 hξ.1.le, le_trans hξ.2.le hb_mem.2⟩) (abs_nonneg _)
  · simp
  · have hcont : ContinuousOn floryHugginsDeriv (Icc b a) := fun x hx ↦
      (hderiv x ⟨le_trans hb_mem.1 hx.1, le_trans hx.2 ha_mem.2⟩).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope floryHugginsDeriv floryHugginsSecondDeriv
      hba hcont fun x hx ↦ hderiv x ⟨le_trans hb_mem.1 hx.1.le, le_trans hx.2.le ha_mem.2⟩
    have hpos : 0 < a - b := sub_pos.mpr hba
    have heq : |floryHugginsDeriv b - floryHugginsDeriv a| =
        |floryHugginsSecondDeriv ξ| * |b - a| := by
      rw [abs_sub_comm b a, abs_sub_comm (floryHugginsDeriv b),
        ← div_mul_cancel₀ (floryHugginsDeriv a - floryHugginsDeriv b) hpos.ne',
        hξ_eq, abs_mul, abs_of_pos hpos]
    rw [heq]
    exact mul_le_mul_of_nonneg_right
      (hbd ξ ⟨le_trans hb_mem.1 hξ.1.le, le_trans hξ.2.le ha_mem.2⟩) (abs_nonneg _)

private lemma abs_torusCoeff_sub_le_sup {u v : TorusCk 0} {C : ℝ} (hC : 0 ≤ C)
    (huv : ∀ z, |u z - v z| ≤ C) (n : Fin 2 → ℤ) :
    |UnitAddTorus.torusCosCoeff (TorusCk.toPeriodicL2 u) n -
        UnitAddTorus.torusCosCoeff (TorusCk.toPeriodicL2 v) n| ≤ C ∧
      |UnitAddTorus.torusSinCoeff (TorusCk.toPeriodicL2 u) n -
        UnitAddTorus.torusSinCoeff (TorusCk.toPeriodicL2 v) n| ≤ C := by
  let Lc := (UnitAddTorus.PeriodicSobolev.cosCoeffCLM (d := 2) (L := 1) (m := 0) n).comp
    (TorusCk.toPeriodicSobolev (m := 0))
  let Ls := (UnitAddTorus.PeriodicSobolev.sinCoeffCLM (d := 2) (L := 1) (m := 0) n).comp
    (TorusCk.toPeriodicSobolev (m := 0))
  have hcos_sub : UnitAddTorus.torusCosCoeff (TorusCk.toPeriodicL2 u) n -
      UnitAddTorus.torusCosCoeff (TorusCk.toPeriodicL2 v) n =
      UnitAddTorus.torusCosCoeff (TorusCk.toPeriodicL2 (u - v)) n := by
    have h1 : Lc (u - v) = Lc u - Lc v := map_sub Lc u v
    simpa [Lc] using h1.symm
  have hsin_sub : UnitAddTorus.torusSinCoeff (TorusCk.toPeriodicL2 u) n -
      UnitAddTorus.torusSinCoeff (TorusCk.toPeriodicL2 v) n =
      UnitAddTorus.torusSinCoeff (TorusCk.toPeriodicL2 (u - v)) n := by
    have h1 : Ls (u - v) = Ls u - Ls v := map_sub Ls u v
    simpa [Ls] using h1.symm
  have hhs := UnitAddTorus.hasSum_norm_sq_periodicBoxMeasure zero_lt_one
    (TorusCk.toPeriodicL2 (u - v))
  have hle_sum : UnitAddTorus.torusCosCoeff (TorusCk.toPeriodicL2 (u - v)) n ^ 2 +
      UnitAddTorus.torusSinCoeff (TorusCk.toPeriodicL2 (u - v)) n ^ 2 ≤
      ‖TorusCk.toPeriodicL2 (u - v)‖ ^ 2 := by
    have h := hhs.summable.le_tsum n (fun _ _ ↦ by
      rw [one_pow, one_mul]; exact by positivity)
    rw [hhs.tsum_eq] at h
    simpa only [one_pow, one_mul] using h
  have hl2_sq : ‖TorusCk.toPeriodicL2 (u - v)‖ ^ 2 ≤ C ^ 2 := by
    have hvol : (volume : Measure (UnitAddTorus (Fin 2))).real Set.univ = 1 := by
      rw [← TorusCk.periodicBoxMeasure_two_one,
        UnitAddTorus.periodicBoxMeasure_real_univ 2 zero_le_one, one_pow]
    rw [← real_inner_self_eq_norm_sq, TorusCk.inner_toPeriodicL2]
    have hi : Integrable (fun z : UnitAddTorus (Fin 2) ↦ (u - v) z * (u - v) z) volume :=
      ((u - v).continuous.mul (u - v).continuous).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have hconst : ∫ _z : UnitAddTorus (Fin 2), C ^ 2 = C ^ 2 := by
      rw [integral_const, hvol, one_smul]
    calc ∫ z : UnitAddTorus (Fin 2), (u - v) z * (u - v) z
        ≤ ∫ _z : UnitAddTorus (Fin 2), C ^ 2 := by
          refine integral_mono hi (integrable_const _) fun z ↦ ?_
          rw [← sq]
          have h1 : |(u - v) z| ≤ C := by simpa [TorusCk.coe_sub] using huv z
          exact sq_le_sq.mpr (by simpa [abs_of_nonneg hC] using h1)
      _ = C ^ 2 := hconst
  rw [hcos_sub, hsin_sub]
  have hcsq : UnitAddTorus.torusCosCoeff (TorusCk.toPeriodicL2 (u - v)) n ^ 2 ≤ C ^ 2 :=
    (le_add_of_nonneg_right (sq_nonneg _)).trans (hle_sum.trans hl2_sq)
  have hssq : UnitAddTorus.torusSinCoeff (TorusCk.toPeriodicL2 (u - v)) n ^ 2 ≤ C ^ 2 :=
    (le_add_of_nonneg_left (sq_nonneg _)).trans (hle_sum.trans hl2_sq)
  exact ⟨le_of_sq_le_sq (by simpa [sq_abs] using hcsq) hC,
    le_of_sq_le_sq (by simpa [sq_abs] using hssq) hC⟩

/-- All-time pointwise Cahn--Hilliard PDE (Equations (1.2)--(1.3) with $\mathcal{M} \equiv 1$):
for $\Phi \in \mathcal{R}$ satisfying `HasStrictSeparation` and `SatisfiesCHPDE`, the
continuous representative $\Phi_{t,\mathrm{cont}}(t)$ equals $\Delta \mu(t)$ everywhere on
$[0, T] \times \mathbb{T}^2$ for any $C^4_{\mathrm{per}}$ representative $w$ of $\Phi(t)$. -/
theorem continuousCH_pde_everywhere {θ₀ ε T ε₀ : ℝ} (hT : 0 < T) (hε₀ : 0 < ε₀)
    {Φ Φ_t : ℝ → TorusCk 2} {Φ_t_cont : ℝ → TorusCk 0}
    (hΦ_cont : ContinuousOn Φ (Icc 0 T))
    (hsep : HasStrictSeparation T ε₀ Φ)
    (hΦ_t_cont : ContinuousOn Φ_t_cont (Icc 0 T))
    (hae : (fun t ↦ TorusCk.toLowerL (by omega : 0 ≤ 2) (Φ_t t)) =ᵐ[volume.restrict (Ioo 0 T)]
      Φ_t_cont)
    (hpde : SatisfiesCHPDE θ₀ ε T Φ Φ_t)
    {t : ℝ} (ht : t ∈ Icc 0 T) (w : TorusCk 4) (hw_eq : ∀ z, w z = Φ t z) :
    ∃ hw : ∀ z, -1 < w z ∧ w z < 1,
      ∀ z, Φ_t_cont t z = TorusCk.laplacianL (continuousChemPotentialCk (k := 2) θ₀ ε w hw) z := by
  have hpde' := (satisfiesCHPDE_iff θ₀ ε T Φ Φ_t).mp hpde
  have hsep' := (hasStrictSeparation_iff T ε₀ Φ).mp hsep
  have hw : ∀ z, -1 < w z ∧ w z < 1 := fun z ↦ by
    rw [hw_eq z]
    exact hpde'.1 t ht z
  refine ⟨hw, fun z ↦ ?_⟩
  let Lc (n : Fin 2 → ℤ) : TorusCk 0 →L[ℝ] ℝ :=
    (UnitAddTorus.PeriodicSobolev.cosCoeffCLM (d := 2) (L := 1) (m := 0) n).comp
      (TorusCk.toPeriodicSobolev (m := 0))
  let Ls (n : Fin 2 → ℤ) : TorusCk 0 →L[ℝ] ℝ :=
    (UnitAddTorus.PeriodicSobolev.sinCoeffCLM (d := 2) (L := 1) (m := 0) n).comp
      (TorusCk.toPeriodicSobolev (m := 0))
  let fh0 (r : ℝ) (hr : r ∈ Icc 0 T) : TorusCk 0 :=
    floryHugginsDerivTorusCk (TorusCk.toLowerL (by omega : 0 ≤ 2) (Φ r))
      (fun w0 ↦ by simpa [TorusCk.toLowerL_apply] using hpde'.1 r hr w0)
  let gCos (n : Fin 2 → ℤ) (r : ℝ) : ℝ :=
    if hr : r ∈ Icc 0 T then
      -(UnitAddTorus.periodicFreqSq 1 n) *
        (UnitAddTorus.torusCosCoeff (TorusCk.toPeriodicL2 (fh0 r hr)) n -
          θ₀ * UnitAddTorus.torusCosCoeff (TorusCk.toPeriodicL2 (Φ r)) n +
          ε ^ 2 * UnitAddTorus.periodicFreqSq 1 n *
            UnitAddTorus.torusCosCoeff (TorusCk.toPeriodicL2 (Φ r)) n)
    else 0
  let gSin (n : Fin 2 → ℤ) (r : ℝ) : ℝ :=
    if hr : r ∈ Icc 0 T then
      -(UnitAddTorus.periodicFreqSq 1 n) *
        (UnitAddTorus.torusSinCoeff (TorusCk.toPeriodicL2 (fh0 r hr)) n -
          θ₀ * UnitAddTorus.torusSinCoeff (TorusCk.toPeriodicL2 (Φ r)) n +
          ε ^ 2 * UnitAddTorus.periodicFreqSq 1 n *
            UnitAddTorus.torusSinCoeff (TorusCk.toPeriodicL2 (Φ r)) n)
    else 0
  have hchem_id : ∀ (n : Fin 2 → ℤ) (r : ℝ) (hr : r ∈ Icc 0 T) (w' : TorusCk 4)
      (hw' : ∀ z0, -1 < w' z0 ∧ w' z0 < 1) (hw'_eq : ∀ z0, w' z0 = Φ r z0),
      UnitAddTorus.torusCosCoeff
          (TorusCk.toPeriodicL2
            (TorusCk.laplacianL (continuousChemPotentialCk (k := 2) θ₀ ε w' hw')))
          n = gCos n r ∧
        UnitAddTorus.torusSinCoeff
          (TorusCk.toPeriodicL2
            (TorusCk.laplacianL (continuousChemPotentialCk (k := 2) θ₀ ε w' hw')))
          n = gSin n r := fun n r hr w' hw' hw'_eq ↦ by
    let μ' : TorusCk 2 := continuousChemPotentialCk (k := 2) θ₀ ε w' hw'
    have hw'_low : TorusCk.toLowerL (by omega : 2 ≤ 4) w' = Φ r :=
      TorusCk.ext fun z0 ↦ by simp [TorusCk.toLowerL_apply, hw'_eq z0]
    have hμ0_eq : TorusCk.toLowerL (by omega : 0 ≤ 2) μ' =
        fh0 r hr - θ₀ • TorusCk.toLowerL (by omega : 0 ≤ 2) (Φ r) -
          ε ^ 2 • TorusCk.laplacianL (Φ r) := by
      apply TorusCk.ext
      intro z0
      have hlap_eq : TorusCk.laplacianL w' z0 = TorusCk.laplacianL (Φ r) z0 := by
        rw [← hw'_low]
        exact (laplacianL_toLowerL (by omega : 2 ≤ 4) w' z0).symm
      simp [μ', fh0, continuousChemPotentialCk_apply, floryHugginsDerivTorusCk_apply,
        TorusCk.coe_sub, TorusCk.coe_smul, TorusCk.toLowerL_apply, hw'_eq z0, hlap_eq]
    have hcμ := congrArg (Lc n) hμ0_eq
    have hsμ := congrArg (Ls n) hμ0_eq
    simp only [map_sub, map_smul, smul_eq_mul, Lc, Ls, ContinuousLinearMap.comp_apply,
      UnitAddTorus.PeriodicSobolev.cosCoeffCLM_apply,
      UnitAddTorus.PeriodicSobolev.sinCoeffCLM_apply, TorusCk.toPeriodicSobolev_val,
      TorusCk.toPeriodicL2_toLowerL, torusCosCoeff_laplacianL (Φ r) n,
      torusSinCoeff_laplacianL (Φ r) n] at hcμ hsμ
    rw [torusCosCoeff_laplacianL μ' n, torusSinCoeff_laplacianL μ' n, hcμ, hsμ]
    simp only [gCos, gSin, hr, ↓reduceDIte]
    constructor <;> ring
  have hfh_cont : ∀ n : Fin 2 → ℤ,
      ContinuousOn (fun r ↦ if hr : r ∈ Icc 0 T then
        UnitAddTorus.torusCosCoeff (TorusCk.toPeriodicL2 (fh0 r hr)) n else 0) (Icc 0 T) ∧
      ContinuousOn (fun r ↦ if hr : r ∈ Icc 0 T then
        UnitAddTorus.torusSinCoeff (TorusCk.toPeriodicL2 (fh0 r hr)) n else 0) (Icc 0 T) := by
    intro n
    have hboth : ∀ r₀ ∈ Icc 0 T, ∀ ε' > 0, ∃ δ > 0, ∀ r ∈ Icc 0 T, dist r r₀ < δ →
        |(if hr : r ∈ Icc 0 T then
            UnitAddTorus.torusCosCoeff (TorusCk.toPeriodicL2 (fh0 r hr)) n else 0) -
          (if hr₀ : r₀ ∈ Icc 0 T then
            UnitAddTorus.torusCosCoeff (TorusCk.toPeriodicL2 (fh0 r₀ hr₀)) n else 0)| < ε' ∧
        |(if hr : r ∈ Icc 0 T then
            UnitAddTorus.torusSinCoeff (TorusCk.toPeriodicL2 (fh0 r hr)) n else 0) -
          (if hr₀ : r₀ ∈ Icc 0 T then
            UnitAddTorus.torusSinCoeff (TorusCk.toPeriodicL2 (fh0 r₀ hr₀)) n else 0)| < ε' := by
      intro r₀ hr₀ ε' hε'
      have hcont_at := (Metric.continuousOn_iff.mp hΦ_cont) r₀ hr₀ (ε' / (2 * ε₀⁻¹ + 1))
        (by positivity)
      obtain ⟨δ, hδ, hδ_prop⟩ := hcont_at
      refine ⟨δ, hδ, fun r hr hdist ↦ ?_⟩
      simp only [hr, hr₀, ↓reduceDIte]
      have hΦ_dist : ‖Φ r - Φ r₀‖ < ε' / (2 * ε₀⁻¹ + 1) := by
        simpa only [dist_eq_norm] using hδ_prop r hr hdist
      have hlip : ∀ z0, |fh0 r hr z0 - fh0 r₀ hr₀ z0| ≤ (2 * ε₀⁻¹) * ‖Φ r - Φ r₀‖ := fun z0 ↦ by
        simp only [fh0, floryHugginsDerivTorusCk_apply, TorusCk.toLowerL_apply]
        have hl1 := floryHugginsDeriv_lipschitz_sep hε₀ (hsep' r₀ hr₀ z0) (hsep' r hr z0)
        have hdiff : |Φ r z0 - Φ r₀ z0| ≤ ‖Φ r - Φ r₀‖ := by
          simpa [TorusCk.coe_sub] using (Φ r - Φ r₀).norm_apply_le z0
        exact hl1.trans (mul_le_mul_of_nonneg_left hdiff (by positivity))
      have hbd := abs_torusCoeff_sub_le_sup (u := fh0 r hr) (v := fh0 r₀ hr₀)
        (mul_nonneg (by positivity) (norm_nonneg _)) hlip n
      have hlt_bd : (2 * ε₀⁻¹) * ‖Φ r - Φ r₀‖ < ε' := by
        have h1 : (2 * ε₀⁻¹) * ‖Φ r - Φ r₀‖ ≤ (2 * ε₀⁻¹) * (ε' / (2 * ε₀⁻¹ + 1)) :=
          mul_le_mul_of_nonneg_left hΦ_dist.le (by positivity)
        have h2 : (2 * ε₀⁻¹) * (ε' / (2 * ε₀⁻¹ + 1)) < (2 * ε₀⁻¹ + 1) * (ε' / (2 * ε₀⁻¹ + 1)) :=
          mul_lt_mul_of_pos_right (by linarith) (by positivity)
        have h3 : (2 * ε₀⁻¹ + 1) * (ε' / (2 * ε₀⁻¹ + 1)) = ε' :=
          mul_div_cancel₀ ε' (by positivity)
        linarith
      exact ⟨hbd.1.trans_lt hlt_bd, hbd.2.trans_lt hlt_bd⟩
    constructor <;> rw [Metric.continuousOn_iff] <;> intro r₀ hr₀ ε' hε' <;>
      obtain ⟨δ, hδ, hprop⟩ := hboth r₀ hr₀ ε' hε' <;>
      refine ⟨δ, hδ, fun r hr hdist ↦ ?_⟩
    · simpa only [Real.dist_eq] using (hprop r hr hdist).1
    · simpa only [Real.dist_eq] using (hprop r hr hdist).2
  apply TorusCk.eq_of_toPeriodicL2_eq
  apply UnitAddTorus.eq_of_torusCoeff_eq_periodic zero_lt_one <;> intro n
  · have hg_cont : ContinuousOn (gCos n) (Icc 0 T) := by
      have hc1 := (hfh_cont n).1
      have hc2 : ContinuousOn (fun r ↦ UnitAddTorus.torusCosCoeff (TorusCk.toPeriodicL2 (Φ r)) n)
          (Icc 0 T) := by
        have hclm : ContinuousOn (fun r ↦ Lc n (TorusCk.toLowerL (by omega : 0 ≤ 2) (Φ r)))
            (Icc 0 T) :=
          ((Lc n).comp (TorusCk.toLowerL (by omega : 0 ≤ 2))).continuous.comp_continuousOn hΦ_cont
        refine hclm.congr fun r _ ↦ ?_
        simp [Lc]
      have hcomb : ContinuousOn (fun r ↦ -(UnitAddTorus.periodicFreqSq 1 n) *
          ((if hr : r ∈ Icc 0 T then
            UnitAddTorus.torusCosCoeff (TorusCk.toPeriodicL2 (fh0 r hr)) n else 0) -
          θ₀ * UnitAddTorus.torusCosCoeff (TorusCk.toPeriodicL2 (Φ r)) n +
          ε ^ 2 * UnitAddTorus.periodicFreqSq 1 n *
            UnitAddTorus.torusCosCoeff (TorusCk.toPeriodicL2 (Φ r)) n)) (Icc 0 T) :=
        continuousOn_const.mul ((hc1.sub (continuousOn_const.mul hc2)).add
          (continuousOn_const.mul hc2))
      refine hcomb.congr fun r hr ↦ ?_
      simp only [gCos, hr, ↓reduceDIte]
    have hlhs_cont : ContinuousOn
        (fun r ↦ UnitAddTorus.torusCosCoeff (TorusCk.toPeriodicL2 (Φ_t_cont r)) n) (Icc 0 T) := by
      have hclm : ContinuousOn (fun r ↦ Lc n (Φ_t_cont r)) (Icc 0 T) :=
        (Lc n).continuous.comp_continuousOn hΦ_t_cont
      refine hclm.congr fun r _ ↦ ?_
      simp [Lc]
    have hae_cos :
        (fun r ↦ UnitAddTorus.torusCosCoeff (TorusCk.toPeriodicL2 (Φ_t_cont r)) n)
          =ᵐ[volume.restrict (Ioo 0 T)] gCos n := by
      filter_upwards [hpde'.2, hae, ae_restrict_mem measurableSet_Ioo] with r
        ⟨wr, hwr, hwr_eq, hpde_r⟩ hΦ_t_r hr_mem
      have h_eq0 : Φ_t_cont r =
          TorusCk.laplacianL (continuousChemPotentialCk (k := 2) θ₀ ε wr hwr) := by
        apply TorusCk.ext
        intro z0
        rw [← hΦ_t_r, TorusCk.toLowerL_apply, hpde_r z0]
      rw [h_eq0]
      exact (hchem_id n r (Ioo_subset_Icc_self hr_mem) wr hwr hwr_eq).1
    have heq_t := eq_of_continuousOn_ae_eq hT hlhs_cont hg_cont hae_cos ht
    exact heq_t.trans (hchem_id n t ht w hw hw_eq).1.symm
  · have hg_cont : ContinuousOn (gSin n) (Icc 0 T) := by
      have hs1 := (hfh_cont n).2
      have hs2 : ContinuousOn (fun r ↦ UnitAddTorus.torusSinCoeff (TorusCk.toPeriodicL2 (Φ r)) n)
          (Icc 0 T) := by
        have hclm : ContinuousOn (fun r ↦ Ls n (TorusCk.toLowerL (by omega : 0 ≤ 2) (Φ r)))
            (Icc 0 T) :=
          ((Ls n).comp (TorusCk.toLowerL (by omega : 0 ≤ 2))).continuous.comp_continuousOn hΦ_cont
        refine hclm.congr fun r _ ↦ ?_
        simp [Ls]
      have hcomb : ContinuousOn (fun r ↦ -(UnitAddTorus.periodicFreqSq 1 n) *
          ((if hr : r ∈ Icc 0 T then
            UnitAddTorus.torusSinCoeff (TorusCk.toPeriodicL2 (fh0 r hr)) n else 0) -
          θ₀ * UnitAddTorus.torusSinCoeff (TorusCk.toPeriodicL2 (Φ r)) n +
          ε ^ 2 * UnitAddTorus.periodicFreqSq 1 n *
            UnitAddTorus.torusSinCoeff (TorusCk.toPeriodicL2 (Φ r)) n)) (Icc 0 T) :=
        continuousOn_const.mul ((hs1.sub (continuousOn_const.mul hs2)).add
          (continuousOn_const.mul hs2))
      refine hcomb.congr fun r hr ↦ ?_
      simp only [gSin, hr, ↓reduceDIte]
    have hlhs_cont : ContinuousOn
        (fun r ↦ UnitAddTorus.torusSinCoeff (TorusCk.toPeriodicL2 (Φ_t_cont r)) n) (Icc 0 T) := by
      have hclm : ContinuousOn (fun r ↦ Ls n (Φ_t_cont r)) (Icc 0 T) :=
        (Ls n).continuous.comp_continuousOn hΦ_t_cont
      refine hclm.congr fun r _ ↦ ?_
      simp [Ls]
    have hae_sin :
        (fun r ↦ UnitAddTorus.torusSinCoeff (TorusCk.toPeriodicL2 (Φ_t_cont r)) n)
          =ᵐ[volume.restrict (Ioo 0 T)] gSin n := by
      filter_upwards [hpde'.2, hae, ae_restrict_mem measurableSet_Ioo] with r
        ⟨wr, hwr, hwr_eq, hpde_r⟩ hΦ_t_r hr_mem
      have h_eq0 : Φ_t_cont r =
          TorusCk.laplacianL (continuousChemPotentialCk (k := 2) θ₀ ε wr hwr) := by
        apply TorusCk.ext
        intro z0
        rw [← hΦ_t_r, TorusCk.toLowerL_apply, hpde_r z0]
      rw [h_eq0]
      exact (hchem_id n r (Ioo_subset_Icc_self hr_mem) wr hwr hwr_eq).2
    have heq_t := eq_of_continuousOn_ae_eq hT hlhs_cont hg_cont hae_sin ht
    exact heq_t.trans (hchem_id n t ht w hw hw_eq).2.symm

end Papers.arxiv_2401_16316
