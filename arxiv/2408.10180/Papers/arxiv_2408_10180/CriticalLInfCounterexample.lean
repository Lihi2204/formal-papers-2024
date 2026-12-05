module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulo M. Carvalho-Neto, Renato Fehlberg
   Júnior, "The Riemann-Liouville fractional integral in Bochner-Lebesgue spaces III",
   arXiv:2408.10180, https://arxiv.org/abs/2408.10180, DOI:
   https://doi.org/10.1016/j.jmaa.2024.129023. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_10180.FractionalSemigroup

import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Constructive $L^\infty$ Non-Inclusion for the Critical Riemann–Liouville Fractional Integral

Constructs an explicit logarithmic-power witness in $L^p(t_0, t_1; X)$ ($1 < p < \infty$) whose
left-sided Riemann–Liouville fractional integral $J_{t_0, t}^{1/p}$ at the critical order
$\alpha = 1 / p$ is essentially unbounded on $(t_0, t_1)$ whenever $t_0 < t_1$ and $X$ is a
nontrivial real Banach space (`[CompleteSpace X] [Nontrivial X]`), establishing
$J_{t_0, t}^{1/p}(L^p(t_0, t_1; X)) \not\subset L^\infty(t_0, t_1; X)$, together with the
degenerate `[Subsingleton X]` contrast where every image belongs to $L^\infty(t_0, t_1; X)$.

## Main declarations

- `Papers.«arxiv-2408.10180».exists_lp_not_memLp_top_riemannLiouvilleIntegral_inv`: constructive
  witness $f \in L^p(t_0, t_1; X)$ with $J_{t_0, t}^{1/p} f \notin L^\infty(t_0, t_1; X)$ for
  $p > 1$, $t_0 < t_1$, and any nontrivial real Banach space $X$.
- `Papers.«arxiv-2408.10180».forall_memLp_top_riemannLiouvilleIntegral_subsingleton`: contrast on a
  subsingleton normed space showing `[Nontrivial X]` is necessary.

## Source correspondence

* `main.tex` (Section 5, `\label{HL01}`, line 546; Section 6,
  line 644):
  - `Papers.«arxiv-2408.10180».exists_lp_not_memLp_top_riemannLiouvilleIntegral_inv`,
    `Papers.«arxiv-2408.10180».forall_memLp_top_riemannLiouvilleIntegral_subsingleton`.

## Formalization notes

1. **Non-inclusion into $L^\infty(t_0, t_1; X)$ in `\label{HL01}` (line 546)**: requires $X$ to be
   a nontrivial Banach space (`[CompleteSpace X] [Nontrivial X]`) and $t_0 < t_1$; when
   `[Subsingleton X]`, every image lies in $L^\infty(t_0, t_1; X)$, as shown in
   `Papers.«arxiv-2408.10180».forall_memLp_top_riemannLiouvilleIntegral_subsingleton`. Section 6
   (line 644) also notes that no explicit witness was given in the manuscript; we construct an
   explicit logarithmic-power witness in
   `Papers.«arxiv-2408.10180».exists_lp_not_memLp_top_riemannLiouvilleIntegral_inv`.
-/

public section

namespace Papers.arxiv_2408_10180

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### Constructive Non-Inclusion $J_{t_0, t}^{1/p}(L^p(t_0, t_1; X)) \not\subset L^\infty$ -/

section NonInclusionLInf

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private noncomputable def criticalRLWitness (p t₀ t₁ : ℝ) (v : X) : ℝ → X :=
  let m := (t₀ + t₁) / 2
  let d := (t₁ - t₀) / 4
  let β := (1 + 1 / p) / 2
  (Ioo (m - d) m).indicator fun s ↦
    ((m - s) ^ (-1 / p) * (Real.log (2 * d / (m - s))) ^ (-β)) • v

private lemma continuousOn_criticalRL_witness_kernel {p m d β t : ℝ}
    (hd : 0 < d) (htm : m < t) :
    ContinuousOn (fun s ↦
      ((t - s) ^ (1 / p - 1) / Real.Gamma (1 / p)) *
        ((m - s) ^ (-1 / p) * (Real.log (2 * d / (m - s))) ^ (-β)))
      (Ioo (m - d) m) := by
  have hc1 : ContinuousOn (fun s ↦ (t - s) ^ (1 / p - 1) / Real.Gamma (1 / p))
      (Ioo (m - d) m) :=
    (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
      fun s hs ↦ Or.inl (sub_ne_zero.mpr (hs.2.trans htm).ne')).div_const _
  have hc2 : ContinuousOn (fun s ↦ (m - s) ^ (-1 / p)) (Ioo (m - d) m) :=
    ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
      fun s hs ↦ Or.inl (sub_ne_zero.mpr hs.2.ne')
  have hc3 : ContinuousOn (fun s ↦ (Real.log (2 * d / (m - s))) ^ (-β))
      (Ioo (m - d) m) :=
    ContinuousOn.rpow_const
      (ContinuousOn.log
        (ContinuousOn.div continuousOn_const (continuousOn_const.sub continuousOn_id)
          fun s hs ↦ sub_ne_zero.mpr hs.2.ne')
        fun s hs ↦ (div_pos (mul_pos two_pos hd) (sub_pos.mpr hs.2)).ne')
      fun s hs ↦ Or.inl (Real.log_pos ((one_lt_div (sub_pos.mpr hs.2)).mpr
        (by linarith [hs.1]))).ne'
  exact hc1.mul (hc2.mul hc3)

private lemma criticalRL_unbounded_witness_memLp {p t₀ t₁ : ℝ} (hp : 1 < p) (ht : t₀ < t₁)
    (v : X) :
    MemLp (criticalRLWitness p t₀ t₁ v) (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁)) := by
  let m := (t₀ + t₁) / 2
  let d := (t₁ - t₀) / 4
  let β := (1 + 1 / p) / 2
  change MemLp ((Ioo (m - d) m).indicator fun s ↦
      ((m - s) ^ (-1 / p) * (Real.log (2 * d / (m - s))) ^ (-β)) • v)
    (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁))
  set f : ℝ → X := (Ioo (m - d) m).indicator fun s ↦
    ((m - s) ^ (-1 / p) * (Real.log (2 * d / (m - s))) ^ (-β)) • v
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hd : 0 < d := by dsimp [d]; linarith
  have hsub : Ioo (m - d) m ⊆ Ioo t₀ t₁ := by
    intro s hs; dsimp [m, d] at hs; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Ioo t₀ t₁)) := by
    refine StronglyMeasurable.aestronglyMeasurable ?_
    refine StronglyMeasurable.indicator ?_ measurableSet_Ioo
    have hm_r : Measurable fun s : ℝ ↦
        (m - s) ^ (-1 / p) * (Real.log (2 * d / (m - s))) ^ (-β) := by fun_prop
    exact hm_r.stronglyMeasurable.smul stronglyMeasurable_const
  rw [memLp_iff]
  have hp_pos : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
    ENNReal.ofReal_ne_top hf_meas, hp_pos]
  refine ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp0.le) ?_
  have hlint_eq : ∫⁻ s in Ioo t₀ t₁, ‖f s‖ₑ ^ p =
      (∫⁻ s in Ioo (m - d) m,
        ENNReal.ofReal ((m - s)⁻¹ * (Real.log (2 * d / (m - s))) ^ (-p * β))) *
        ENNReal.ofReal (‖v‖ ^ p) := by
    have h1 : (fun s ↦ ‖f s‖ₑ ^ p) =
        (Ioo (m - d) m).indicator fun s ↦
          ENNReal.ofReal ((m - s)⁻¹ * (Real.log (2 * d / (m - s))) ^ (-p * β)) *
            ENNReal.ofReal (‖v‖ ^ p) := by
      ext s
      by_cases hs : s ∈ Ioo (m - d) m
      · have hms : 0 < m - s := sub_pos.mpr hs.2
        have hms_lt : m - s < d := by linarith [hs.1]
        have harg : 1 < 2 * d / (m - s) := (one_lt_div hms).mpr (by linarith)
        have hlog : 0 < Real.log (2 * d / (m - s)) := Real.log_pos harg
        have hsc : 0 ≤ (m - s) ^ (-1 / p) * (Real.log (2 * d / (m - s))) ^ (-β) := by positivity
        rw [indicator_of_mem hs]
        dsimp only [f]
        rw [indicator_of_mem hs, ← ofReal_norm, norm_smul, Real.norm_of_nonneg hsc,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le,
          Real.mul_rpow (by positivity) (norm_nonneg v),
          Real.mul_rpow (Real.rpow_nonneg hms.le _) (Real.rpow_nonneg hlog.le _),
          ← Real.rpow_mul hms.le, ← Real.rpow_mul hlog.le,
          show -1 / p * p = -1 by field_simp [hp0.ne'], Real.rpow_neg_one,
          show -β * p = -p * β by ring,
          ENNReal.ofReal_mul (by positivity)]
      · simp [f, hs, ENNReal.zero_rpow_of_pos hp0]
    rw [h1, lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_self_of_subset_left hsub]
    refine lintegral_mul_const _ ?_
    exact (ENNReal.measurable_ofReal.comp
      (((measurable_const.sub measurable_id).inv).mul
        ((Real.measurable_log.comp
          (measurable_const.div (measurable_const.sub measurable_id))).pow_const _)))
  rw [hlint_eq]
  refine (ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top).ne
  let ψ : ℝ → ℝ := fun w ↦ m - 2 * d * Real.exp (-w)
  have himg : ψ '' Ioi (Real.log 2) = Ioo (m - d) m := by
    ext s
    simp only [ψ, mem_image, mem_Ioi, mem_Ioo]
    refine ⟨?_, fun ⟨hs1, hs2⟩ ↦ ⟨Real.log (2 * d / (m - s)), ?_, ?_⟩⟩
    · rintro ⟨w, hw, rfl⟩
      have hexp : Real.exp (-w) < (2 : ℝ)⁻¹ := by
        have hlt : Real.exp (-w) < Real.exp (-Real.log 2) := Real.exp_lt_exp.mpr (by linarith)
        rwa [Real.exp_neg (Real.log 2), Real.exp_log two_pos] at hlt
      have hexp_pos : 0 < Real.exp (-w) := Real.exp_pos _
      exact ⟨by nlinarith, by nlinarith⟩
    · have hms : 0 < m - s := sub_pos.mpr hs2
      have harg : 2 < 2 * d / (m - s) := (lt_div_iff₀ hms).mpr (by linarith)
      exact Real.log_lt_log two_pos harg
    · have hms : 0 < m - s := sub_pos.mpr hs2
      rw [Real.exp_neg, Real.exp_log (div_pos (mul_pos two_pos hd) hms), inv_div,
        mul_div_cancel₀ _ (mul_pos two_pos hd).ne', sub_sub_cancel]
  have hinj : InjOn ψ (Ioi (Real.log 2)) := fun w₁ _ w₂ _ h ↦ by
    have h1 : 2 * d * Real.exp (-w₁) = 2 * d * Real.exp (-w₂) := by
      dsimp [ψ] at h; linarith
    exact neg_injective (Real.exp_injective (mul_left_cancel₀ (mul_pos two_pos hd).ne' h1))
  have hderiv : ∀ w ∈ Ioi (Real.log 2),
      HasDerivWithinAt ψ (2 * d * Real.exp (-w)) (Ioi (Real.log 2)) w := fun w _ ↦
    ((hasDerivAt_const w m).sub (((hasDerivAt_neg w).exp).const_mul (2 * d))).congr_deriv
      (by ring) |>.hasDerivWithinAt
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj]
  have hcongr : ∫⁻ w in Ioi (Real.log 2),
        ENNReal.ofReal |2 * d * Real.exp (-w)| *
          ENNReal.ofReal ((m - ψ w)⁻¹ * (Real.log (2 * d / (m - ψ w))) ^ (-p * β)) =
      ∫⁻ w in Ioi (Real.log 2), ENNReal.ofReal (w ^ (-p * β)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun w _ ↦ ?_
    have hpos : 0 < 2 * d * Real.exp (-w) := mul_pos (mul_pos two_pos hd) (Real.exp_pos _)
    rw [abs_of_pos hpos, ← ENNReal.ofReal_mul hpos.le]
    congr 1
    simp only [ψ, sub_sub_cancel]
    rw [div_mul_eq_div_div, div_self (mul_pos two_pos hd).ne', one_div, ← Real.exp_neg,
      neg_neg, Real.log_exp, mul_inv_cancel_left₀ hpos.ne']
  rw [hcongr, TauCeti.lintegral_ofReal_rpow_Ioi_of_lt (by
      dsimp [β]
      have hpe : -p * ((1 + 1 / p) / 2) = -(p + 1) / 2 := by
        field_simp [hp0.ne']
      rw [hpe]
      linarith [hp])
    (Real.log_pos one_lt_two)]
  exact ENNReal.ofReal_lt_top

private lemma criticalRL_unbounded_witness_integrable [CompleteSpace X] {p t₀ t₁ t : ℝ}
    (hp : 1 < p) (ht : t₀ < t₁) {v : X} (hv : v ≠ 0)
    (ht_mem : t ∈ Ioo ((t₀ + t₁) / 2) ((t₀ + t₁) / 2 + (t₁ - t₀) / 4 / 2)) :
    let m := (t₀ + t₁) / 2
    let d := (t₁ - t₀) / 4
    let β := (1 + 1 / p) / 2
    let φ : ℝ → ℝ := fun s ↦
      ((t - s) ^ (1 / p - 1) / Real.Gamma (1 / p)) *
        ((m - s) ^ (-1 / p) * (Real.log (2 * d / (m - s))) ^ (-β))
    IntegrableOn φ (Ioo (m - d) m) ∧
      riemannLiouvilleIntegral (1 / p) t₀ (criticalRLWitness p t₀ t₁ v) t =
        (∫ s in Ioo (m - d) m, φ s) • v := by
  intro m d β φ
  let f : ℝ → X := criticalRLWitness p t₀ t₁ v
  have hf_def : f = (Ioo (m - d) m).indicator fun s ↦
      ((m - s) ^ (-1 / p) * (Real.log (2 * d / (m - s))) ^ (-β)) • v := rfl
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hα : 0 < 1 / p := one_div_pos.mpr hp0
  have hα1 : 1 / p < 1 := (div_lt_one hp0).mpr hp
  have hG : 0 < Real.Gamma (1 / p) := Real.Gamma_pos_of_pos hα
  have hd : 0 < d := by dsimp [d]; linarith
  have hβ : 1 / p < β ∧ β < 1 := by dsimp [β]; constructor <;> linarith
  let ε := t - m
  have hε_pos : 0 < ε := sub_pos.mpr ht_mem.1
  have hm_d_ge : t₀ < m - d := by dsimp [m, d]; linarith
  have hsub_tot : Ioo (m - d) m ⊆ Ioo t₀ t := fun s hs ↦ ⟨hm_d_ge.trans hs.1, hs.2.trans ht_mem.1⟩
  have hint : RiemannLiouvilleIntegrable (1 / p) t₀ f t := by
    rw [riemannLiouvilleIntegrable_iff]
    let g : ℝ → ℝ := (Ioo (m - d) m).indicator fun s ↦ φ s * ‖v‖
    have hg_int : IntegrableOn g (Ioo t₀ t) := by
      have hdom : IntegrableOn (fun s : ℝ ↦
          ε ^ (1 / p - 1) / Real.Gamma (1 / p) *
            ((Real.log 2) ^ (-β) * ‖v‖) * (m - s) ^ (-1 / p)) (Ioo (m - d) m) := by
        have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (-1 / p)) volume 0 d :=
          intervalIntegral.intervalIntegrable_rpow' (by
            rw [neg_div, neg_lt_neg_iff]; exact hα1)
        have h1 : IntervalIntegrable (fun s : ℝ ↦ (m - s) ^ (-1 / p)) volume (m - d) m := by
          simpa [sub_sub_cancel, sub_self] using (h0.comp_sub_left m).symm
        exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mp h1).const_mul _
      have hg_sub : IntegrableOn (fun s ↦ φ s * ‖v‖) (Ioo (m - d) m) := by
        refine hdom.mono'
          (((continuousOn_criticalRL_witness_kernel hd ht_mem.1).mul
            continuousOn_const).aestronglyMeasurable measurableSet_Ioo) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hms : 0 < m - s := sub_pos.mpr hs.2
        have hts : ε ≤ t - s := by dsimp [ε]; linarith [hs.2]
        have harg : 2 < 2 * d / (m - s) := (lt_div_iff₀ hms).mpr (by linarith [hs.1])
        have hlog : Real.log 2 ≤ Real.log (2 * d / (m - s)) := Real.log_le_log two_pos harg.le
        have hpow1 : (t - s) ^ (1 / p - 1) ≤ ε ^ (1 / p - 1) :=
          Real.rpow_le_rpow_of_nonpos hε_pos hts (by linarith)
        have hpow2 : (Real.log (2 * d / (m - s))) ^ (-β) ≤ (Real.log 2) ^ (-β) :=
          Real.rpow_le_rpow_of_nonpos (Real.log_pos one_lt_two) hlog (by linarith [hβ.1])
        have hlog_pos : 0 < Real.log (2 * d / (m - s)) :=
          (Real.log_pos one_lt_two).trans_le hlog
        have hpos_val : 0 ≤ φ s * ‖v‖ := by
          dsimp [φ]
          have h1 : 0 ≤ (t - s) ^ (1 / p - 1) / Real.Gamma (1 / p) := by
            have : 0 < t - s := sub_pos.mpr (hs.2.trans ht_mem.1); positivity
          positivity
        rw [Real.norm_of_nonneg hpos_val]
        have hmul1 : (t - s) ^ (1 / p - 1) / Real.Gamma (1 / p) ≤
            ε ^ (1 / p - 1) / Real.Gamma (1 / p) := div_le_div_of_nonneg_right hpow1 hG.le
        dsimp [φ]
        calc (t - s) ^ (1 / p - 1) / Real.Gamma (1 / p) *
              ((m - s) ^ (-1 / p) * (Real.log (2 * d / (m - s))) ^ (-β)) * ‖v‖
            ≤ ε ^ (1 / p - 1) / Real.Gamma (1 / p) *
                ((m - s) ^ (-1 / p) * (Real.log 2) ^ (-β)) * ‖v‖ := by
              gcongr
          _ = ε ^ (1 / p - 1) / Real.Gamma (1 / p) *
                ((Real.log 2) ^ (-β) * ‖v‖) * (m - s) ^ (-1 / p) := by ring
      rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
        Measure.restrict_restrict measurableSet_Ioo, inter_eq_self_of_subset_left hsub_tot]
      exact hg_sub
    refine hg_int.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioo fun s _ ↦ ?_)
    · refine AEStronglyMeasurable.smul ?_ ?_
      · exact (((measurable_const.sub measurable_id).pow_const _).div_const _).aestronglyMeasurable
      · rw [hf_def]
        exact (StronglyMeasurable.indicator (by fun_prop) measurableSet_Ioo).aestronglyMeasurable
    · rw [hf_def]
      by_cases hs : s ∈ Ioo (m - d) m
      · have hts : 0 < t - s := sub_pos.mpr (hs.2.trans ht_mem.1)
        have hms : 0 < m - s := sub_pos.mpr hs.2
        have hlog : 0 < Real.log (2 * d / (m - s)) :=
          Real.log_pos ((one_lt_div hms).mpr (by linarith [hs.1]))
        have h1 : 0 ≤ (t - s) ^ (1 / p - 1) / Real.Gamma (1 / p) := by positivity
        have h2 : 0 ≤ (m - s) ^ (-1 / p) * (Real.log (2 * d / (m - s))) ^ (-β) := by positivity
        simp only [g, φ, indicator_of_mem hs, norm_smul, Real.norm_of_nonneg h1,
          Real.norm_of_nonneg h2]
        ring_nf; exact le_rfl
      · simp [g, hs]
  have hφ_int : IntegrableOn φ (Ioo (m - d) m) := by
    have hnorm : IntegrableOn (fun s ↦ ‖((t - s) ^ (1 / p - 1) / Real.Gamma (1 / p)) • f s‖)
        (Ioo t₀ t) := hint.norm
    have hnorm_sub : IntegrableOn (fun s ↦ ‖φ s‖ * ‖v‖) (Ioo (m - d) m) := by
      refine (hnorm.mono_set hsub_tot).congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
      rw [hf_def]; simp [φ, hs, smul_smul, norm_smul]
    have hφ_abs : IntegrableOn (fun s ↦ ‖φ s‖) (Ioo (m - d) m) :=
      (integrable_mul_const_iff (isUnit_iff_ne_zero.mpr (norm_ne_zero_iff.mpr hv)) _).mp hnorm_sub
    exact hφ_abs.mono'
      ((continuousOn_criticalRL_witness_kernel hd ht_mem.1).aestronglyMeasurable measurableSet_Ioo)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun _ _ ↦ le_rfl)
  refine ⟨hφ_int, ?_⟩
  change riemannLiouvilleIntegral (1 / p) t₀ f t = _
  rw [riemannLiouvilleIntegral_def]
  have h1 : (fun s ↦ ((t - s) ^ (1 / p - 1) / Real.Gamma (1 / p)) • f s) =
      (Ioo (m - d) m).indicator fun s ↦ φ s • v := by
    ext s; rw [hf_def]
    by_cases hs : s ∈ Ioo (m - d) m
    · simp [φ, hs, smul_smul]
    · simp [hs]
  rw [h1, setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right hsub_tot]
  have h_eq : ∀ s, φ s • v = (ContinuousLinearMap.toSpanSingleton ℝ v) (φ s) := fun _ ↦ rfl
  simp_rw [h_eq]
  exact ContinuousLinearMap.integral_comp_comm (ContinuousLinearMap.toSpanSingleton ℝ v) hφ_int

private lemma criticalRL_unbounded_witness_lower [CompleteSpace X] {p t₀ t₁ t : ℝ}
    (hp : 1 < p) (ht : t₀ < t₁) {v : X} (hv : v ≠ 0)
    (ht_mem : t ∈ Ioo ((t₀ + t₁) / 2) ((t₀ + t₁) / 2 + (t₁ - t₀) / 4 / 2)) :
    2 ^ (1 / p - 1) * ‖v‖ / ((1 - (1 + 1 / p) / 2) * Real.Gamma (1 / p)) *
        ((Real.log (2 * ((t₁ - t₀) / 4) / (t - (t₀ + t₁) / 2))) ^ (1 - (1 + 1 / p) / 2) -
          (Real.log 2) ^ (1 - (1 + 1 / p) / 2)) ≤
      ‖riemannLiouvilleIntegral (1 / p) t₀ (criticalRLWitness p t₀ t₁ v) t‖ := by
  obtain ⟨hφ_int, hrl_eq⟩ := criticalRL_unbounded_witness_integrable hp ht hv ht_mem
  set m := (t₀ + t₁) / 2
  set d := (t₁ - t₀) / 4
  set β := (1 + 1 / p) / 2
  let φ : ℝ → ℝ := fun s ↦
    ((t - s) ^ (1 / p - 1) / Real.Gamma (1 / p)) *
      ((m - s) ^ (-1 / p) * (Real.log (2 * d / (m - s))) ^ (-β))
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hα : 0 < 1 / p := one_div_pos.mpr hp0
  have hα1 : 1 / p < 1 := (div_lt_one hp0).mpr hp
  have hG : 0 < Real.Gamma (1 / p) := Real.Gamma_pos_of_pos hα
  have hd : 0 < d := by dsimp [d]; linarith
  have hβ : 1 / p < β ∧ β < 1 := by dsimp [β]; constructor <;> linarith
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let ε := t - m
  have hε_pos : 0 < ε := sub_pos.mpr ht_mem.1
  have hε_lt : ε < d / 2 := by dsimp [ε]; linarith [ht_mem.2]
  have hsub_sub : Ioo (m - d) (m - ε) ⊆ Ioo (m - d) m :=
    Ioo_subset_Ioo_right (by linarith)
  have hφ_nn : ∀ s ∈ Ioo (m - d) m, 0 ≤ φ s := fun s hs ↦ by
    have hts : 0 < t - s := sub_pos.mpr (hs.2.trans ht_mem.1)
    have hms : 0 < m - s := sub_pos.mpr hs.2
    have hlog : 0 < Real.log (2 * d / (m - s)) :=
      Real.log_pos ((one_lt_div hms).mpr (by linarith [hs.1]))
    dsimp [φ]; positivity
  have hI_ge : 2 ^ (1 / p - 1) / ((1 - β) * Real.Gamma (1 / p)) *
        ((Real.log (2 * d / ε)) ^ (1 - β) - (Real.log 2) ^ (1 - β)) ≤
      ∫ s in Ioo (m - d) m, φ s := by
    have hmono1 : ∫ s in Ioo (m - d) (m - ε), φ s ≤ ∫ s in Ioo (m - d) m, φ s :=
      setIntegral_mono_set hφ_int (ae_restrict_of_forall_mem measurableSet_Ioo hφ_nn)
        (ae_of_all _ fun s hs ↦ hsub_sub hs)
    let ψ : ℝ → ℝ := fun s ↦
      (2 ^ (1 / p - 1) / Real.Gamma (1 / p)) *
        ((m - s)⁻¹ * (Real.log (2 * d / (m - s))) ^ (-β))
    have hsub_int : m - d < m - ε := by dsimp [ε]; linarith
    have hcont : ContinuousOn ψ (Icc (m - d) (m - ε)) := by
      refine ContinuousOn.const_mul ?_ _
      refine ContinuousOn.mul
        (continuousOn_inv₀.comp (continuousOn_const.sub continuousOn_id)
          fun s hs ↦ by change m - s ≠ 0; linarith [(mem_Icc.mp hs).2])
        (ContinuousOn.rpow_const (ContinuousOn.log
          (continuousOn_const.div (continuousOn_const.sub continuousOn_id)
            fun s hs ↦ by change m - s ≠ 0; linarith [(mem_Icc.mp hs).2])
          fun s hs ↦ (div_pos (mul_pos two_pos hd) (by linarith [(mem_Icc.mp hs).2])).ne')
          fun s hs ↦ Or.inl (Real.log_pos ((one_lt_div (by linarith [(mem_Icc.mp hs).2])).mpr
            (by linarith [(mem_Icc.mp hs).1]))).ne')
    have hψ_eq : ∫ s in Ioo (m - d) (m - ε), ψ s =
        2 ^ (1 / p - 1) / ((1 - β) * Real.Gamma (1 / p)) *
          ((Real.log (2 * d / ε)) ^ (1 - β) - (Real.log 2) ^ (1 - β)) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hsub_int.le]
      let F : ℝ → ℝ := fun s ↦
        (2 ^ (1 / p - 1) / ((1 - β) * Real.Gamma (1 / p))) *
          (Real.log (2 * d / (m - s))) ^ (1 - β)
      have hderiv : ∀ s ∈ uIcc (m - d) (m - ε), HasDerivAt F (ψ s) s := by
        intro s hs
        rw [uIcc_of_le hsub_int.le] at hs
        have hms : 0 < m - s := by linarith [hs.2]
        have harg : 0 < 2 * d / (m - s) := div_pos (mul_pos two_pos hd) hms
        have hlog : 1 < 2 * d / (m - s) := (one_lt_div hms).mpr (by linarith [hs.1])
        have hlog_pos : 0 < Real.log (2 * d / (m - s)) := Real.log_pos hlog
        have hd_inner : HasDerivAt (fun s ↦ 2 * d / (m - s)) (2 * d / (m - s) ^ 2) s := by
          have hd_sub : HasDerivAt (fun s ↦ m - s) (-1) s :=
            ((hasDerivAt_const s m).sub (hasDerivAt_id s)).congr_deriv (by ring)
          exact ((hasDerivAt_const s (2 * d)).div hd_sub hms.ne').congr_deriv (by ring)
        have hd_log : HasDerivAt (fun s ↦ Real.log (2 * d / (m - s))) ((m - s)⁻¹) s := by
          refine (hd_inner.log harg.ne').congr_deriv ?_
          field_simp [hd.ne', hms.ne']
        have hd_rpow : HasDerivAt (fun s ↦ (Real.log (2 * d / (m - s))) ^ (1 - β))
            ((1 - β) * (Real.log (2 * d / (m - s))) ^ (-β) * (m - s)⁻¹) s := by
          refine (hd_log.rpow_const (p := 1 - β) (Or.inl hlog_pos.ne')).congr_deriv ?_
          rw [show 1 - β - 1 = -β by ring]; ring
        refine (hd_rpow.const_mul (2 ^ (1 / p - 1) / ((1 - β) * Real.Gamma (1 / p)))).congr_deriv ?_
        dsimp [ψ]
        have h1β : 1 - β ≠ 0 := by linarith [hβ.2]
        field_simp [h1β, hG.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hcont.intervalIntegrable_of_Icc hsub_int.le)]
      dsimp only [F]
      rw [show m - (m - ε) = ε by ring, show m - (m - d) = d by ring,
        show 2 * d / d = 2 by field_simp [hd.ne'], ← mul_sub]
    have hmono2 : ∫ s in Ioo (m - d) (m - ε), ψ s ≤ ∫ s in Ioo (m - d) (m - ε), φ s := by
      refine setIntegral_mono_on
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hsub_int.le).mp
          (hcont.intervalIntegrable_of_Icc hsub_int.le))
        (hφ_int.mono_set hsub_sub) measurableSet_Ioo fun s hs ↦ ?_
      have hms : 0 < m - s := by linarith [hs.2]
      have hts_pos : 0 < t - s := by linarith [ht_mem.1]
      have hts_le : t - s ≤ 2 * (m - s) := by dsimp [ε] at *; linarith [hs.2]
      have hpow_le : (2 * (m - s)) ^ (1 / p - 1) ≤ (t - s) ^ (1 / p - 1) :=
        Real.rpow_le_rpow_of_nonpos hts_pos hts_le (by linarith)
      have hlog_pos : 0 < Real.log (2 * d / (m - s)) :=
        Real.log_pos ((one_lt_div hms).mpr (by linarith [hs.1]))
      have hmul_pow : (2 * (m - s)) ^ (1 / p - 1) * (m - s) ^ (-1 / p) =
          2 ^ (1 / p - 1) * (m - s)⁻¹ := by
        rw [Real.mul_rpow zero_le_two hms.le, mul_assoc, ← Real.rpow_add hms,
          show 1 / p - 1 + -1 / p = -1 by ring, Real.rpow_neg_one]
      dsimp [ψ, φ]
      calc 2 ^ (1 / p - 1) / Real.Gamma (1 / p) *
            ((m - s)⁻¹ * (Real.log (2 * d / (m - s))) ^ (-β))
          = (2 ^ (1 / p - 1) * (m - s)⁻¹) / Real.Gamma (1 / p) *
              (Real.log (2 * d / (m - s))) ^ (-β) := by ring
        _ = ((2 * (m - s)) ^ (1 / p - 1) * (m - s) ^ (-1 / p)) / Real.Gamma (1 / p) *
              (Real.log (2 * d / (m - s))) ^ (-β) := by rw [hmul_pow]
        _ ≤ ((t - s) ^ (1 / p - 1) * (m - s) ^ (-1 / p)) / Real.Gamma (1 / p) *
              (Real.log (2 * d / (m - s))) ^ (-β) := by gcongr
        _ = (t - s) ^ (1 / p - 1) / Real.Gamma (1 / p) *
              ((m - s) ^ (-1 / p) * (Real.log (2 * d / (m - s))) ^ (-β)) := by ring
    exact hψ_eq.symm.trans_le (hmono2.trans hmono1)
  have hI_nn : 0 ≤ ∫ s in Ioo (m - d) m, φ s :=
    setIntegral_nonneg measurableSet_Ioo hφ_nn
  rw [hrl_eq, norm_smul, Real.norm_of_nonneg hI_nn]
  calc 2 ^ (1 / p - 1) * ‖v‖ / ((1 - β) * Real.Gamma (1 / p)) *
        ((Real.log (2 * d / ε)) ^ (1 - β) - (Real.log 2) ^ (1 - β))
      = (2 ^ (1 / p - 1) / ((1 - β) * Real.Gamma (1 / p)) *
          ((Real.log (2 * d / ε)) ^ (1 - β) - (Real.log 2) ^ (1 - β))) * ‖v‖ := by ring
    _ ≤ (∫ s in Ioo (m - d) m, φ s) * ‖v‖ := mul_le_mul_of_nonneg_right hI_ge hv_pos.le

/-- **Non-inclusion into $L^\infty(t_0, t_1; X)$**: for $p > 1$, $t_0 < t_1$, and any nontrivial
real Banach space $X$, there exists $f \in L^p(t_0, t_1; X)$ such that
$J_{t_0, t}^{1/p} f \notin L^\infty(t_0, t_1; X)$. -/
theorem exists_lp_not_memLp_top_riemannLiouvilleIntegral_inv [CompleteSpace X] [Nontrivial X]
    {p t₀ t₁ : ℝ} (hp : 1 < p) (ht : t₀ < t₁) :
    ∃ f : Lp X (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁)),
      ¬ MemLp (riemannLiouvilleIntegral (1 / p) t₀ (⇑f)) ⊤
        (volume.restrict (Ioo t₀ t₁)) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  let m := (t₀ + t₁) / 2
  let d := (t₁ - t₀) / 4
  let β := (1 + 1 / p) / 2
  let f₀ : ℝ → X := criticalRLWitness p t₀ t₁ v
  have hf₀ : MemLp f₀ (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁)) :=
    criticalRL_unbounded_witness_memLp hp ht v
  let f : Lp X (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁)) := hf₀.toLp f₀
  refine ⟨f, fun htop ↦ ?_⟩
  have hae_f : ⇑f =ᵐ[volume.restrict (Ioo t₀ t₁)] f₀ := MemLp.coeFn_toLp hf₀
  have hae_J : riemannLiouvilleIntegral (1 / p) t₀ (⇑f) =ᵐ[volume.restrict (Ioo t₀ t₁)]
      riemannLiouvilleIntegral (1 / p) t₀ f₀ :=
    riemannLiouvilleIntegral_ae_eq_of_ae_eq hae_f
  have htop₀ : MemLp (riemannLiouvilleIntegral (1 / p) t₀ f₀) ⊤ (volume.restrict (Ioo t₀ t₁)) :=
    htop.ae_eq hae_J
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hd : 0 < d := by dsimp [d]; linarith
  have hβ1 : 0 < 1 - β := by
    have : 1 / p < 1 := (div_lt_one hp0).mpr hp
    dsimp [β]; linarith
  have hG : 0 < Real.Gamma (1 / p) := Real.Gamma_pos_of_pos (one_div_pos.mpr hp0)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let c₀ := 2 ^ (1 / p - 1) * ‖v‖ / ((1 - β) * Real.Gamma (1 / p))
  have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  set M := (eLpNormEssSup (riemannLiouvilleIntegral (1 / p) t₀ f₀)
    (volume.restrict (Ioo t₀ t₁))).toReal
  have hM_ae : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁),
      ‖riemannLiouvilleIntegral (1 / p) t₀ f₀ t‖ ≤ M := by
    filter_upwards [ae_le_eLpNormEssSup (f := riemannLiouvilleIntegral (1 / p) t₀ f₀)
      (μ := volume.restrict (Ioo t₀ t₁))] with t ht_le
    have hne : eLpNormEssSup (riemannLiouvilleIntegral (1 / p) t₀ f₀)
        (volume.restrict (Ioo t₀ t₁)) ≠ ⊤ := by
      rw [← eLpNorm_exponent_top htop₀.aestronglyMeasurable]
      exact (memLp_iff.mp htop₀).ne
    rw [← ofReal_norm, ← ENNReal.ofReal_toReal hne] at ht_le
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp ht_le
  have htend : Tendsto (fun δ : ℝ ↦ c₀ * ((Real.log (2 * d / δ)) ^ (1 - β) -
      (Real.log 2) ^ (1 - β))) (𝓝[>] 0) atTop := by
    have hdiv : Tendsto (fun δ : ℝ ↦ 2 * d / δ) (𝓝[>] 0) atTop :=
      Tendsto.const_mul_atTop (mul_pos two_pos hd) tendsto_inv_nhdsGT_zero
    have hlog : Tendsto (fun δ : ℝ ↦ Real.log (2 * d / δ)) (𝓝[>] 0) atTop :=
      Real.tendsto_log_atTop.comp hdiv
    have hrpow : Tendsto (fun δ : ℝ ↦ (Real.log (2 * d / δ)) ^ (1 - β)) (𝓝[>] 0) atTop :=
      (tendsto_rpow_atTop hβ1).comp hlog
    exact (Filter.tendsto_atTop_add_const_right _ (-((Real.log 2) ^ (1 - β))) hrpow).const_mul_atTop
      hc₀
  obtain ⟨δ, hδ_lt, hδ_gt⟩ :=
    ((htend.eventually (eventually_gt_atTop M)).and
      (Ioo_mem_nhdsGT (half_pos hd))).exists
  have hδ_pos : 0 < δ := hδ_gt.1
  have hδ_lt_d2 : δ < d / 2 := hδ_gt.2
  have hIoo_sub : Ioo m (m + δ) ⊆ Ioo t₀ t₁ := fun t ht' ↦ by
    dsimp [m, d] at ht' hδ_lt_d2; exact ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
  have hpos_meas : 0 < (volume.restrict (Ioo t₀ t₁)) (Ioo m (m + δ)) := by
    rw [Measure.restrict_apply' measurableSet_Ioo, inter_eq_self_of_subset_left hIoo_sub,
      Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  have hcontra : ∃ t ∈ Ioo m (m + δ), ‖riemannLiouvilleIntegral (1 / p) t₀ f₀ t‖ ≤ M := by
    by_contra! hnot
    have hnull : (volume.restrict (Ioo t₀ t₁))
        {t | M < ‖riemannLiouvilleIntegral (1 / p) t₀ f₀ t‖} = 0 := by
      have hsub_null : {t | M < ‖riemannLiouvilleIntegral (1 / p) t₀ f₀ t‖} ⊆
          {t | ¬ ‖riemannLiouvilleIntegral (1 / p) t₀ f₀ t‖ ≤ M} := fun _ h ↦ not_le.mpr h
      exact measure_mono_null hsub_null (ae_iff.mp hM_ae)
    have hzero : (volume.restrict (Ioo t₀ t₁)) (Ioo m (m + δ)) = 0 :=
      measure_mono_null (fun t ht' ↦ hnot t ht') hnull
    exact hpos_meas.ne' hzero
  obtain ⟨t, ht_sub, ht_le_M⟩ := hcontra
  have ht_mem : t ∈ Ioo m (m + d / 2) := ⟨ht_sub.1, ht_sub.2.trans (by linarith)⟩
  have hlow := criticalRL_unbounded_witness_lower hp ht hv ht_mem
  have harg_mono : 2 * d / δ < 2 * d / (t - m) :=
    div_lt_div_of_pos_left (mul_pos two_pos hd) (sub_pos.mpr ht_sub.1) (by linarith [ht_sub.2])
  have hlog_mono : Real.log (2 * d / δ) < Real.log (2 * d / (t - m)) :=
    Real.log_lt_log (div_pos (mul_pos two_pos hd) hδ_pos) harg_mono
  have hrpow_mono : (Real.log (2 * d / δ)) ^ (1 - β) ≤ (Real.log (2 * d / (t - m))) ^ (1 - β) :=
    Real.rpow_le_rpow (Real.log_pos (by
      rw [one_lt_div hδ_pos]; linarith)).le hlog_mono.le hβ1.le
  have hchain : M < c₀ * ((Real.log (2 * d / (t - m))) ^ (1 - β) - (Real.log 2) ^ (1 - β)) :=
    hδ_lt.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub_right hrpow_mono _) hc₀.le)
  linarith

/-- Erratum disproof: on a subsingleton normed space (such as `PUnit`), every critical
Riemann–Liouville image belongs to $L^\infty(t_0, t_1; X)$, showing `[Nontrivial X]` is necessary.
-/
theorem forall_memLp_top_riemannLiouvilleIntegral_subsingleton [Subsingleton X]
    (p t₀ t₁ : ℝ) (f : ℝ → X) :
    MemLp (riemannLiouvilleIntegral (1 / p) t₀ f) ⊤ (volume.restrict (Ioo t₀ t₁)) := by
  have heq : riemannLiouvilleIntegral (1 / p) t₀ f = 0 :=
    funext fun _ ↦ Subsingleton.elim _ 0
  rw [heq]; exact MemLp.zero

end NonInclusionLInf

end Papers.arxiv_2408_10180
