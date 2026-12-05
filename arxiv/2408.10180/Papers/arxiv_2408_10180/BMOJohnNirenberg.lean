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

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2408_10180.IntervalBMO

import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Integral.JohnNirenberg

/-!
# Interval John–Nirenberg Inequality, Oscillation Moments, and $L^p$ Embeddings

Establishes the subinterval John–Nirenberg distribution inequality for Banach-space-valued
functions in $BMO(t_0, t_1; X)$, integrates the exponential tail to obtain $L^r$ oscillation
moment bounds ($r \ge 1$) on both interior compact subintervals $[a, b] \subset (t_0, t_1)$ and
boundary-inclusive open subintervals $(a, b) \subseteq (t_0, t_1)$, and deduces the global and
local inclusions
$$BMO(t_0, t_1; X) \subseteq \bigcap_{r \ge 1} L^r(t_0, t_1; X) \subseteq
  \bigcap_{r \ge 1} L^r_{\mathrm{loc}}(t_0, t_1; X)$$
on bounded intervals, showing in particular that $BMO(t_0, t_1; X) \subseteq L^p(t_0, t_1; X)$ for
every finite exponent $1 \le p < \infty$.

## Main declarations

- `Papers.«arxiv-2408.10180».measure_lt_norm_sub_intervalAvg_le`: subinterval John–Nirenberg
  distribution estimate on $[a, b] \subset (t_0, t_1)$.
- `Papers.«arxiv-2408.10180».lintegral_norm_sub_intervalAvg_rpow_le`,
  `Papers.«arxiv-2408.10180».lintegral_Ioo_norm_sub_setAverage_rpow_le`,
  `Papers.«arxiv-2408.10180».setIntegral_norm_sub_intervalAvg_rpow_le`,
  `Papers.«arxiv-2408.10180».setIntegral_norm_sub_intervalAvg_rpow_le_sub`: $L^r$ oscillation
  moment bounds ($r \ge 1$) in `ℝ≥0∞` and `ℝ` on compact and boundary-inclusive open subintervals.
- `Papers.«arxiv-2408.10180».MemIntervalBMO.memLp`,
  `Papers.«arxiv-2408.10180».MemIntervalBMO.locallyMemLpOn`,
  `Papers.«arxiv-2408.10180».intervalBMOSubmodule_le_interAllLpSubmodule`,
  `Papers.«arxiv-2408.10180».intervalBMOSubmodule_le_interAllLocallyMemLpSubmodule`,
  `Papers.«arxiv-2408.10180».intervalBMOSubmodule_le_lpSubmodule`: global and local $L^r$
  embeddings of $BMO(t_0, t_1; X)$ on bounded intervals ($1 \le r < \infty$).

## Source correspondence

* `main.tex` (Section 4.1, Proposition 16, `\label{helpme00}`,
  lines 324–341):
  `Papers.«arxiv-2408.10180».measure_lt_norm_sub_intervalAvg_le`,
  `Papers.«arxiv-2408.10180».lintegral_norm_sub_intervalAvg_rpow_le`,
  `Papers.«arxiv-2408.10180».lintegral_Ioo_norm_sub_setAverage_rpow_le`,
  `Papers.«arxiv-2408.10180».setIntegral_norm_sub_intervalAvg_rpow_le`,
  `Papers.«arxiv-2408.10180».setIntegral_norm_sub_intervalAvg_rpow_le_sub`,
  `Papers.«arxiv-2408.10180».MemIntervalBMO.memLp`,
  `Papers.«arxiv-2408.10180».MemIntervalBMO.locallyMemLpOn`,
  `Papers.«arxiv-2408.10180».intervalBMOSubmodule_le_interAllLpSubmodule`,
  `Papers.«arxiv-2408.10180».intervalBMOSubmodule_le_interAllLocallyMemLpSubmodule`.
* `main.tex` (Section 4.1, Remark 15, line 318):
  `Papers.«arxiv-2408.10180».intervalBMOSubmodule_le_lpSubmodule`.

## Formalization notes

1. **Remark 15 (line 318)**: states $BMO(t_0, t_1; X) \not\subseteq L^p(t_0, t_1; X)$ for
   $1 \le p < \infty$; on bounded intervals $(t_0, t_1)$ with Banach-space target $X$, global $L^1$
   integrability and the John–Nirenberg moment estimate yield
   $BMO(t_0, t_1; X) \subseteq \bigcap_{r \ge 1} L^r(t_0, t_1; X)$
   (`Papers.«arxiv-2408.10180».intervalBMOSubmodule_le_interAllLpSubmodule`), hence
   $BMO(t_0, t_1; X) \subseteq L^p(t_0, t_1; X)$ for all $1 \le p < \infty$
   (`Papers.«arxiv-2408.10180».intervalBMOSubmodule_le_lpSubmodule`).
2. **Proposition 16 (`\label{helpme00}`, lines 329, 333, 338)**: writes undefined norm notation
   $\|f\|_{BMO(t_0, t_1; X)}$ in place of the seminorm $[f]_{BMO(t_0, t_1; X)}$; formalized using
   `Papers.«arxiv-2408.10180».intervalBMOSeminorm` with the $[f]_{BMO(t_0, t_1; X)} = 0$ case
   handled explicitly.
-/

public section

namespace Papers.arxiv_2408_10180

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### Subinterval John–Nirenberg inequality, $L^r$ moments, and global $L^p$ inclusions -/

section JohnNirenberg

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private lemma preimage_funUnique_Icc_eq_closedBall (c : Unit → ℝ) (ρ : ℝ) :
    (MeasurableEquiv.funUnique Unit ℝ) ⁻¹' Icc (c () - ρ) (c () + ρ) = Metric.closedBall c ρ := by
  ext y; rcases lt_or_ge ρ 0 with hρ | hρ
  · rw [Metric.closedBall_eq_empty.mpr hρ, Icc_eq_empty (by linarith), preimage_empty]
  · simp only [mem_preimage, MeasurableEquiv.funUnique_apply, mem_Icc, Metric.mem_closedBall,
      dist_pi_le_iff hρ, Unique.forall_iff, Real.dist_eq, abs_le]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma closedBall_unit_eq_preimage_Icc {a b : ℝ} :
    Metric.closedBall (fun _ : Unit ↦ (a + b) / 2) ((b - a) / 2) =
      (MeasurableEquiv.funUnique Unit ℝ) ⁻¹' Icc a b := by
  rw [← preimage_funUnique_Icc_eq_closedBall (fun _ : Unit ↦ (a + b) / 2) ((b - a) / 2),
    show (a + b) / 2 - (b - a) / 2 = a by ring, show (a + b) / 2 + (b - a) / 2 = b by ring]

omit [CompleteSpace X] in
private lemma setLAverage_closedBall_unit_le {t₀ t₁ a b : ℝ} {f : ℝ → X} {M : ℝ≥0}
    (hM : intervalBMOENorm t₀ t₁ f ≤ M) (ha : t₀ < a) (hb : b < t₁) (y : Unit → ℝ) (ρ : ℝ)
    (hsub : Metric.closedBall y ρ ⊆
      Metric.closedBall (fun _ : Unit ↦ (a + b) / 2) ((b - a) / 2)) :
    ⨍⁻ x in Metric.closedBall y ρ,
      ‖(f ∘ MeasurableEquiv.funUnique Unit ℝ) x -
        ⨍ z in Metric.closedBall y ρ, (f ∘ MeasurableEquiv.funUnique Unit ℝ) z
          ∂(volume : Measure (Unit → ℝ))‖ₑ ∂(volume : Measure (Unit → ℝ)) ≤ M := by
  let μU : Measure (Unit → ℝ) := volume
  rcases le_or_gt ρ 0 with hρ | hρ
  · rw [setLAverage_eq, setLIntegral_measure_zero _ _
      ((Metric.subsingleton_closedBall y hρ).measure_zero μU), ENNReal.zero_div]; exact zero_le
  · have hab' : y () - ρ < y () + ρ := by linarith
    have hB' : Metric.closedBall y ρ =
        (MeasurableEquiv.funUnique Unit ℝ) ⁻¹' Icc (y () - ρ) (y () + ρ) :=
      (preimage_funUnique_Icc_eq_closedBall y ρ).symm
    rw [hB', closedBall_unit_eq_preimage_Icc,
      (MeasurableEquiv.funUnique Unit ℝ).surjective.preimage_subset_preimage_iff] at hsub
    have he_smul : μU.map (MeasurableEquiv.funUnique Unit ℝ) = (1 : ℝ≥0∞) • volume := by
      rw [one_smul]; exact (volume_preserving_funUnique Unit ℝ).map_eq
    rw [hB']; change ⨍⁻ x in _, ‖f (MeasurableEquiv.funUnique Unit ℝ x) -
      ⨍ z in _, f (MeasurableEquiv.funUnique Unit ℝ z) ∂μU‖ₑ ∂μU ≤ M
    exact (TauCeti.setLAverage_enorm_sub_setAverage_comp_preimage_of_map_eq_smul
      he_smul one_ne_zero ENNReal.one_ne_top f (Icc (y () - ρ) (y () + ρ))).trans_le
      ((setLAverage_Icc_le_intervalBMOENorm (ha.trans_le (hsub ⟨le_rfl, hab'.le⟩).1) hab'
        ((hsub ⟨hab'.le, le_rfl⟩).2.trans_lt hb) f).trans hM)

private lemma measure_lt_norm_sub_intervalAvg_le_of_le {t₀ t₁ a b : ℝ} {f : ℝ → X} {M : ℝ≥0}
    (hf : LocallyIntegrableOn f (Ioo t₀ t₁)) (hM : intervalBMOENorm t₀ t₁ f ≤ M)
    (ha : t₀ < a) (hab : a < b) (hb : b < t₁) (lam : ℝ) :
    volume {s ∈ Icc a b | lam < ‖f s - intervalAvg a b f‖} ≤
      ENNReal.ofReal (2 * (b - a) * Real.exp (-(Real.log 2 / 4) * lam / (M : ℝ))) := by
  let μU : Measure (Unit → ℝ) := volume
  have hmp : MeasurePreserving (MeasurableEquiv.funUnique Unit ℝ) μU volume :=
    volume_preserving_funUnique Unit ℝ
  have hint : IntegrableOn (f ∘ MeasurableEquiv.funUnique Unit ℝ)
      (Metric.closedBall (fun _ : Unit ↦ (a + b) / 2) ((b - a) / 2)) μU := by
    rw [closedBall_unit_eq_preimage_Icc]
    exact (hmp.integrableOn_comp_preimage
      (MeasurableEquiv.funUnique Unit ℝ).measurableEmbedding).mpr
        (integrableOn_Icc_of_locallyIntegrableOn hf ha hb)
  have hJN := TauCeti.measure_lt_norm_sub_setAverage_closedBall_le (M := M) (μ := μU) hint
    (setLAverage_closedBall_unit_le hM ha hb) lam
  have he_smul : μU.map (MeasurableEquiv.funUnique Unit ℝ) = (1 : ℝ≥0∞) • volume := by
    rw [one_smul]; exact hmp.map_eq
  have havg : (⨍ y in Metric.closedBall (fun _ : Unit ↦ (a + b) / 2) ((b - a) / 2),
      f (MeasurableEquiv.funUnique Unit ℝ y) ∂μU) = intervalAvg a b f := by
    rw [closedBall_unit_eq_preimage_Icc, TauCeti.setAverage_comp_preimage_of_map_eq_smul he_smul
      one_ne_zero ENNReal.one_ne_top f (Icc a b), ← intervalAvg_eq_setAverage hab f]
  have hvol_B : μU (Metric.closedBall (fun _ : Unit ↦ (a + b) / 2) ((b - a) / 2)) =
      ENNReal.ofReal (b - a) := by
    rw [closedBall_unit_eq_preimage_Icc, hmp.measure_preimage measurableSet_Icc.nullMeasurableSet,
      Real.volume_Icc]
  let B := Metric.closedBall (fun _ : Unit ↦ (a + b) / 2) ((b - a) / 2)
  have hpre_eq : (MeasurableEquiv.funUnique Unit ℝ) ⁻¹'
      {s ∈ Icc a b | lam < ‖f s - intervalAvg a b f‖} =
        {x ∈ B | lam < ‖(f ∘ MeasurableEquiv.funUnique Unit ℝ) x -
          ⨍ y in B, (f ∘ MeasurableEquiv.funUnique Unit ℝ) y ∂μU‖} := by
    change (MeasurableEquiv.funUnique Unit ℝ) ⁻¹' _ =
      {x ∈ B | lam < ‖f (MeasurableEquiv.funUnique Unit ℝ x) -
        ⨍ y in B, f (MeasurableEquiv.funUnique Unit ℝ y) ∂μU‖}
    rw [havg]; dsimp only [B]; rw [closedBall_unit_eq_preimage_Icc]; rfl
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [← hmp.map_eq, MeasurableEquiv.map_apply, hpre_eq]; refine hJN.trans_eq ?_
  rw [Fintype.card_unit, show (2 : ℝ) ^ (1 + 1) = 4 by norm_num, hvol_B,
    ← ENNReal.ofReal_mul (by positivity)]; refine congrArg ENNReal.ofReal ?_
  rw [show -(Real.log 2 * lam / (4 * (M : ℝ))) = -(Real.log 2 / 4) * lam / (M : ℝ) by ring]; ring

/-- **John–Nirenberg distribution inequality on subintervals**: for $f \in BMO(t_0, t_1; X)$
taking values in a Banach space $X$, any $[a, b] \subset (t_0, t_1)$, and any
$\lambda \in \mathbb{R}$,
$$|\{s \in [a, b] : \|f(s) - \mathrm{avg}_{[a, b]}(f)\| > \lambda\}| \le
  2(b - a)\exp\!\left(-\frac{\log 2}{4} \frac{\lambda}{[f]_{BMO(t_0, t_1; X)}}\right).$$ -/
theorem measure_lt_norm_sub_intervalAvg_le {t₀ t₁ a b : ℝ} {f : ℝ → X}
    (hf : MemIntervalBMO t₀ t₁ f) (ha : t₀ < a) (hab : a < b) (hb : b < t₁) (lam : ℝ) :
    volume {s ∈ Icc a b | lam < ‖f s - intervalAvg a b f‖} ≤
      ENNReal.ofReal (2 * (b - a) * Real.exp
        (-(Real.log 2 / 4) * lam / intervalBMOSeminorm t₀ t₁ f)) := by
  rw [intervalBMOSeminorm_def]
  exact measure_lt_norm_sub_intervalAvg_le_of_le (M := (intervalBMOENorm t₀ t₁ f).toNNReal)
    hf.locallyIntegrableOn (ENNReal.coe_toNNReal hf.intervalBMOENorm_ne_top).ge ha hab hb lam

/-- Extended-nonnegative $L^r$ subinterval oscillation moment bound on compact subintervals: for
$f \in BMO(t_0, t_1; X)$, $r \ge 1$, and $[a, b] \subset (t_0, t_1)$,
$$\int_{[a, b]}^- \|f(s) - \mathrm{avg}_{[a, b]}(f)\|^r\,\mathrm{d}s \le
  2(b - a)\left(\frac{4 [f]_{BMO(t_0, t_1; X)}}{\log 2}\right)^r \Gamma(r + 1).$$ -/
theorem lintegral_norm_sub_intervalAvg_rpow_le {t₀ t₁ a b r : ℝ} {f : ℝ → X}
    (hf : MemIntervalBMO t₀ t₁ f) (ha : t₀ < a) (hab : a < b) (hb : b < t₁) (hr : 1 ≤ r) :
    ∫⁻ s in Icc a b, ENNReal.ofReal (‖f s - intervalAvg a b f‖ ^ r) ≤
      ENNReal.ofReal (2 * (b - a) *
        (4 * intervalBMOSeminorm t₀ t₁ f / Real.log 2) ^ r * Real.Gamma (r + 1)) := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr; have hba : 0 < b - a := sub_pos.mpr hab
  let M := intervalBMOSeminorm t₀ t₁ f
  rcases eq_or_lt_of_le (intervalBMOSeminorm_nonneg t₀ t₁ f) with hM0 | hM_pos
  · have hen0 : intervalBMOENorm t₀ t₁ f = 0 := by
      rw [← hf.ofReal_intervalBMOSeminorm, ← hM0, ENNReal.ofReal_zero]
    have hae := TauCeti.ae_restrict_eq_setAverage_of_setLAverage_enorm_sub_setAverage_eq_zero
      (integrableOn_Icc_of_locallyIntegrableOn hf.locallyIntegrableOn ha hb).aestronglyMeasurable
      measure_Icc_lt_top.ne
      (nonpos_iff_eq_zero.mp ((setLAverage_Icc_le_intervalBMOENorm ha hab hb f).trans_eq hen0))
    have hlhs0 : ∫⁻ s in Icc a b, ENNReal.ofReal (‖f s - intervalAvg a b f‖ ^ r) = 0 := by
      refine (lintegral_congr_ae ?_).trans lintegral_zero; filter_upwards [hae] with s hs
      rw [intervalAvg_eq_setAverage hab f, hs, sub_self, norm_zero, Real.zero_rpow hr_pos.ne',
        ENNReal.ofReal_zero]
    rw [hlhs0]; exact zero_le
  · let α : ℝ := (Real.log 2 / 4) / M
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two; have hα : 0 < α := by positivity
    let μ := volume.restrict (Icc a b)
    have hm_norm : AEMeasurable (fun s ↦ ‖f s - intervalAvg a b f‖) μ :=
      (((integrableOn_Icc_of_locallyIntegrableOn
        hf.locallyIntegrableOn ha hb).aestronglyMeasurable.sub
          aestronglyMeasurable_const).norm.aemeasurable)
    rw [lintegral_rpow_eq_lintegral_meas_lt_mul μ
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hm_norm hr_pos]
    have hmeas_le (lam : ℝ) : μ {s | lam < ‖f s - intervalAvg a b f‖} ≤
        ENNReal.ofReal (2 * (b - a)) * ENNReal.ofReal (Real.exp (-(α * lam))) := by
      rw [Measure.restrict_apply' measurableSet_Icc, show {s | lam < ‖f s - intervalAvg a b f‖} ∩
        Icc a b = {s ∈ Icc a b | lam < ‖f s - intervalAvg a b f‖} by ext s; simp [and_comm],
        ← ENNReal.ofReal_mul (by positivity)]
      refine (measure_lt_norm_sub_intervalAvg_le hf ha hab hb lam).trans_eq ?_
      have hexp : -(Real.log 2 / 4) * lam / M = -(α * lam) := by dsimp [α]; ring
      change ENNReal.ofReal (2 * (b - a) * Real.exp (-(Real.log 2 / 4) * lam / M)) = _
      rw [hexp, mul_assoc]
    have hscale := TauCeti.setLIntegral_comp_mul_left_mul_rpow
      (fun u : ℝ ↦ ENNReal.ofReal (Real.exp (-u))) hα measurableSet_Ioi
      (S := Ioi (0 : ℝ)) (T := Ioi (0 : ℝ)) (fun s ↦ by simp [mul_pos_iff_of_pos_left hα])
      (fun _ hs ↦ le_of_lt hs) (r - 1)
    rw [sub_add_cancel] at hscale
    have hgamma : ∫⁻ u in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-u)) * ENNReal.ofReal (u ^ (r - 1)) =
          ENNReal.ofReal (Real.Gamma r) := by
      rw [setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦
          (ENNReal.ofReal_mul (Real.exp_pos _).le).symm,
        ← ofReal_integral_eq_lintegral_ofReal (Real.GammaIntegral_convergent hr_pos)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) ↦ by positivity),
        ← Real.Gamma_eq_integral hr_pos]
    calc ENNReal.ofReal r * ∫⁻ lam in Ioi 0,
          μ {s | lam < ‖f s - intervalAvg a b f‖} * ENNReal.ofReal (lam ^ (r - 1))
        ≤ ENNReal.ofReal r * ∫⁻ lam in Ioi 0, ENNReal.ofReal (2 * (b - a)) *
            (ENNReal.ofReal (Real.exp (-(α * lam))) * ENNReal.ofReal (lam ^ (r - 1))) :=
          mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioi fun lam _ ↦ by
            rw [← mul_assoc]; exact mul_le_mul' (hmeas_le lam) le_rfl)
      _ = ENNReal.ofReal r * (ENNReal.ofReal (2 * (b - a)) *
            (ENNReal.ofReal (α ^ (-r)) * ENNReal.ofReal (Real.Gamma r))) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hscale, hgamma]
      _ = ENNReal.ofReal (2 * (b - a) * (4 * M / Real.log 2) ^ r * Real.Gamma (r + 1)) := by
          have hα_inv : α ^ (-r) = (4 * M / Real.log 2) ^ r := by
            rw [Real.rpow_neg hα.le, ← Real.inv_rpow hα.le]
            congr 1; dsimp [α]; field_simp [hlog2.ne', hM_pos.ne']
          have hG_pos : 0 < Real.Gamma r := Real.Gamma_pos_of_pos hr_pos
          rw [hα_inv, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul hr_pos.le]; congr 1; rw [Real.Gamma_add_one hr_pos.ne']; ring

/-- Boundary-inclusive $L^r$ oscillation moment bound on open subintervals $(a, b) \subseteq
(t_0, t_1)$ in `ℝ≥0∞`: for $f \in BMO(t_0, t_1; X)$, $t_0 \le a < b \le t_1$, and $r \ge 1$,
$$\int_{(a, b)}^- \|f(s) - \fint_{(a, b)} f\|^r\,\mathrm{d}s \le
  2(b - a)\left(\frac{4 [f]_{BMO(t_0, t_1; X)}}{\log 2}\right)^r \Gamma(r + 1).$$ -/
theorem lintegral_Ioo_norm_sub_setAverage_rpow_le {t₀ t₁ a b r : ℝ} {f : ℝ → X}
    (hf : MemIntervalBMO t₀ t₁ f) (ha : t₀ ≤ a) (hab : a < b) (hb : b ≤ t₁) (hr : 1 ≤ r) :
    ∫⁻ s in Ioo a b, ENNReal.ofReal (‖f s - ⨍ u in Ioo a b, f u‖ ^ r) ≤
      ENNReal.ofReal (2 * (b - a) *
        (4 * intervalBMOSeminorm t₀ t₁ f / Real.log 2) ^ r * Real.Gamma (r + 1)) := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hint_ab : IntegrableOn f (Ioo a b) := hf.integrableOn.mono_set (Ioo_subset_Ioo ha hb)
  have hK_sub (n : ℕ) : intervalExhaustion a b n ⊆ Ioo a b := by
    rw [← iUnion_intervalExhaustion hab]; exact subset_iUnion _ n
  let aSeq : ℕ → ℝ := fun n ↦ a + (b - a) / 2 ^ (n + 3)
  let bSeq : ℕ → ℝ := fun n ↦ b - (b - a) / 2 ^ (n + 3)
  have hc_tendsto : Tendsto (fun n ↦ intervalAvg (aSeq n) (bSeq n) f) atTop
      (𝓝 (⨍ u in Ioo a b, f u)) := by
    have ht := TauCeti.tendsto_setAverage_inter_of_monotone (intervalExhaustion_mono hab)
      (iUnion_intervalExhaustion hab).ge
      (fun n ↦ (measurableSet_Ioo.inter (measurableSet_intervalExhaustion a b n)).nullMeasurableSet)
      measure_Ioo_lt_top.ne hint_ab
    refine ht.congr fun n ↦ ?_
    obtain ⟨_, habₙ, _, _, _⟩ := intervalExhaustion_bounds hab n
    rw [inter_eq_self_of_subset_right (hK_sub n), intervalExhaustion_def,
      ← intervalAvg_eq_setAverage habₙ f]
  let F : ℕ → ℝ → ℝ≥0∞ := fun n s ↦ (intervalExhaustion a b n).indicator
    (fun s ↦ ENNReal.ofReal (‖f s - intervalAvg (aSeq n) (bSeq n) f‖ ^ r)) s
  have hF_meas (n : ℕ) : AEMeasurable (F n) (volume.restrict (Ioo a b)) :=
    (ENNReal.measurable_ofReal.comp_aemeasurable
      ((hint_ab.aestronglyMeasurable.sub aestronglyMeasurable_const).norm.aemeasurable.pow_const
        r)).indicator (measurableSet_intervalExhaustion a b n)
  have hpt_liminf : ∀ s ∈ Ioo a b,
      ENNReal.ofReal (‖f s - ⨍ u in Ioo a b, f u‖ ^ r) = liminf (fun n ↦ F n s) atTop := by
    intro s hs
    have hs_un : s ∈ ⋃ n : ℕ, intervalExhaustion a b n :=
      (iUnion_intervalExhaustion hab).symm ▸ hs
    obtain ⟨N, hN⟩ := mem_iUnion.mp hs_un
    have hev : (fun n ↦ F n s) =ᶠ[atTop]
        fun n ↦ ENNReal.ofReal (‖f s - intervalAvg (aSeq n) (bSeq n) f‖ ^ r) :=
      eventuallyEq_of_mem (mem_atTop N) fun n hn ↦
        indicator_of_mem (intervalExhaustion_mono hab hn hN) _
    have ht_norm : Tendsto (fun n ↦ ‖f s - intervalAvg (aSeq n) (bSeq n) f‖) atTop
        (𝓝 ‖f s - ⨍ u in Ioo a b, f u‖) := (tendsto_const_nhds.sub hc_tendsto).norm
    have ht_rpow : Tendsto (fun n ↦ ‖f s - intervalAvg (aSeq n) (bSeq n) f‖ ^ r) atTop
        (𝓝 (‖f s - ⨍ u in Ioo a b, f u‖ ^ r)) :=
      ((Continuous.rpow_const continuous_id fun _ ↦ Or.inr hr_pos.le).continuousAt).tendsto.comp
        ht_norm
    exact ((ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht_rpow).congr'
      hev.symm).liminf_eq.symm
  let B := ENNReal.ofReal (2 * (b - a) *
    (4 * intervalBMOSeminorm t₀ t₁ f / Real.log 2) ^ r * Real.Gamma (r + 1))
  have hF_int_le (n : ℕ) : ∫⁻ s in Ioo a b, F n s ≤ B := by
    obtain ⟨haₙ, habₙ, hbₙ, _, _⟩ := intervalExhaustion_bounds hab n
    rw [lintegral_indicator (measurableSet_intervalExhaustion a b n),
      Measure.restrict_restrict (measurableSet_intervalExhaustion a b n),
      inter_eq_self_of_subset_left (hK_sub n), intervalExhaustion_def]
    refine (lintegral_norm_sub_intervalAvg_rpow_le hf (ha.trans_lt haₙ) habₙ
      (hbₙ.trans_le hb) hr).trans (ENNReal.ofReal_le_ofReal ?_)
    have := intervalBMOSeminorm_nonneg t₀ t₁ f
    have := Real.log_pos one_lt_two
    have := Real.Gamma_pos_of_pos (by linarith : 0 < r + 1)
    have : bSeq n - aSeq n ≤ b - a := by dsimp [aSeq, bSeq]; linarith
    gcongr
  calc ∫⁻ s in Ioo a b, ENNReal.ofReal (‖f s - ⨍ u in Ioo a b, f u‖ ^ r)
      = ∫⁻ s in Ioo a b, liminf (fun n ↦ F n s) atTop :=
        setLIntegral_congr_fun measurableSet_Ioo hpt_liminf
    _ ≤ liminf (fun n ↦ ∫⁻ s in Ioo a b, F n s) atTop := lintegral_liminf_le' hF_meas
    _ ≤ B := liminf_le_of_frequently_le' (Frequently.of_forall hF_int_le)

/-- **$L^r$ subinterval oscillation moment bound**: for $f \in BMO(t_0, t_1; X)$, $r \ge 1$, and
$[a, b] \subset (t_0, t_1)$,
$$\int_{[a, b]} \|f(s) - \mathrm{avg}_{[a, b]}(f)\|^r\,\mathrm{d}s \le
  2(b - a)\left(\frac{4 [f]_{BMO(t_0, t_1; X)}}{\log 2}\right)^r \Gamma(r + 1).$$ -/
theorem setIntegral_norm_sub_intervalAvg_rpow_le {t₀ t₁ a b r : ℝ} {f : ℝ → X}
    (hf : MemIntervalBMO t₀ t₁ f) (ha : t₀ < a) (hab : a < b) (hb : b < t₁) (hr : 1 ≤ r) :
    ∫ s in Icc a b, ‖f s - intervalAvg a b f‖ ^ r ≤
      2 * (b - a) * (4 * intervalBMOSeminorm t₀ t₁ f / Real.log 2) ^ r * Real.Gamma (r + 1) := by
  have hm : AEStronglyMeasurable (fun s ↦ ‖f s - intervalAvg a b f‖ ^ r)
      (volume.restrict (Icc a b)) :=
    (((integrableOn_Icc_of_locallyIntegrableOn
      hf.locallyIntegrableOn ha hb).aestronglyMeasurable.sub
        aestronglyMeasurable_const).norm.aemeasurable.pow_const r).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) r) hm]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (lintegral_norm_sub_intervalAvg_rpow_le hf ha hab hb hr)).trans_eq (ENNReal.toReal_ofReal ?_)
  have := intervalBMOSeminorm_nonneg t₀ t₁ f; have := Real.log_pos one_lt_two
  have := sub_pos.mpr hab; have := Real.Gamma_pos_of_pos (by linarith : 0 < r + 1); positivity

/-- Uniform-in-$[a, b]$ $L^r$ subinterval oscillation moment bound with prefactor
$2(t_1 - t_0)$. -/
theorem setIntegral_norm_sub_intervalAvg_rpow_le_sub {t₀ t₁ a b r : ℝ} {f : ℝ → X}
    (hf : MemIntervalBMO t₀ t₁ f) (ha : t₀ < a) (hab : a < b) (hb : b < t₁) (hr : 1 ≤ r) :
    ∫ s in Icc a b, ‖f s - intervalAvg a b f‖ ^ r ≤
      2 * (t₁ - t₀) * (4 * intervalBMOSeminorm t₀ t₁ f / Real.log 2) ^ r * Real.Gamma (r + 1) := by
  refine (setIntegral_norm_sub_intervalAvg_rpow_le hf ha hab hb hr).trans ?_
  have := intervalBMOSeminorm_nonneg t₀ t₁ f; have := Real.log_pos one_lt_two
  have := Real.Gamma_pos_of_pos (by linarith : 0 < r + 1); have : b - a ≤ t₁ - t₀ := by linarith
  gcongr

/-- On a bounded interval $(t_0, t_1)$ with Banach-space target $X$, every
$f \in BMO(t_0, t_1; X)$ belongs globally to $L^r(t_0, t_1; X)$ for all $r \ge 1$. -/
theorem MemIntervalBMO.memLp {t₀ t₁ r : ℝ} {f : ℝ → X}
    (hf : MemIntervalBMO t₀ t₁ f) (hr : 1 ≤ r) :
    MemLp f (ENNReal.ofReal r) (volume.restrict (Ioo t₀ t₁)) := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  rcases le_or_gt t₁ t₀ with ht | ht
  · rw [memLp_iff, Ioo_eq_empty ht.not_gt, Measure.restrict_empty, eLpNorm_measure_zero]
    exact ENNReal.zero_lt_top
  refine (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
    (ENNReal.ofReal_pos.mpr hr_pos).ne' ENNReal.ofReal_ne_top hf.aestronglyMeasurable).mpr ?_
  rw [ENNReal.toReal_ofReal hr_pos.le,
    lintegral_Ioo_eq_iSup_intervalExhaustion ht (hf.aestronglyMeasurable.eNorm.pow_const r)]
  let d := t₁ - t₀; have hd : 0 < d := sub_pos.mpr ht
  have hint_all : IntegrableOn f (Ioo t₀ t₁) := hf.integrableOn
  let A : ℝ := (2 / d) * ∫ s in Ioo t₀ t₁, ‖f s‖
  have hA_nn : 0 ≤ A := mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _)
  let J : ℝ := 2 * d * (4 * intervalBMOSeminorm t₀ t₁ f / Real.log 2) ^ r * Real.Gamma (r + 1)
  refine (iSup_le fun n ↦ ?_).trans_lt (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := 2 ^ r))
    (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top (r := J),
      ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := A ^ r)) (ENNReal.ofReal_lt_top (r := d))⟩))
  obtain ⟨haₙ, habₙ, hbₙ, hlen_ge, hvol_le⟩ := intervalExhaustion_bounds ht n
  let aₙ := t₀ + d / 2 ^ (n + 3); let bₙ := t₁ - d / 2 ^ (n + 3)
  have hKₙ : intervalExhaustion t₀ t₁ n = Icc aₙ bₙ := intervalExhaustion_def t₀ t₁ n
  have hlen_ge' : d / 2 ≤ bₙ - aₙ := by dsimp [aₙ, bₙ, d]; linarith
  have hsub_n : Icc aₙ bₙ ⊆ Ioo t₀ t₁ := fun _ hs ↦ ⟨haₙ.trans_le hs.1, hs.2.trans_lt hbₙ⟩
  have havg_le : ‖intervalAvg aₙ bₙ f‖ ≤ A := by
    rw [intervalAvg_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sub_pos.mpr habₙ).le)]
    calc (bₙ - aₙ)⁻¹ * ‖∫ s in Icc aₙ bₙ, f s‖
        ≤ (d / 2)⁻¹ * ∫ s in Icc aₙ bₙ, ‖f s‖ :=
          mul_le_mul (inv_anti₀ (half_pos hd) hlen_ge') (norm_integral_le_integral_norm _)
            (norm_nonneg _) (by positivity)
      _ ≤ (2 / d) * ∫ s in Ioo t₀ t₁, ‖f s‖ := by
          rw [show (d / 2)⁻¹ = 2 / d by field_simp]
          exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hint_all.norm
            (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall hsub_n))
            (by positivity)
  have hpt (s : ℝ) : ‖f s‖ₑ ^ r ≤ ENNReal.ofReal (2 ^ r) *
      (ENNReal.ofReal (‖f s - intervalAvg aₙ bₙ f‖ ^ r) + ENNReal.ofReal (A ^ r)) := by
    let mₙ := intervalAvg aₙ bₙ f; let u := ‖f s - mₙ‖; have hu : 0 ≤ u := norm_nonneg _
    have htri : ‖f s‖ ≤ 2 * max u A := by
      have h1 : ‖f s‖ ≤ u + ‖mₙ‖ := by simpa [u, sub_add_cancel] using norm_add_le (f s - mₙ) mₙ
      linarith [havg_le, le_max_left u A, le_max_right u A]
    have hrpow_le : ‖f s‖ ^ r ≤ 2 ^ r * (u ^ r + A ^ r) := by
      calc ‖f s‖ ^ r ≤ (2 * max u A) ^ r := Real.rpow_le_rpow (norm_nonneg _) htri hr_pos.le
        _ = 2 ^ r * (max u A) ^ r := Real.mul_rpow zero_le_two (hu.trans (le_max_left u A))
        _ ≤ 2 ^ r * (u ^ r + A ^ r) := by
          gcongr; rcases max_cases u A with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
          · exact le_add_of_nonneg_right (Real.rpow_nonneg hA_nn r)
          · exact le_add_of_nonneg_left (Real.rpow_nonneg hu r)
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr_pos.le,
      ← ENNReal.ofReal_add (Real.rpow_nonneg hu r) (Real.rpow_nonneg hA_nn r),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hrpow_le
  have hosc_le : ∫⁻ s in Icc aₙ bₙ, ENNReal.ofReal (‖f s - intervalAvg aₙ bₙ f‖ ^ r) ≤
      ENNReal.ofReal J := by
    refine (lintegral_norm_sub_intervalAvg_rpow_le hf haₙ habₙ hbₙ hr).trans
      (ENNReal.ofReal_le_ofReal ?_); dsimp [J]
    have : 0 ≤ intervalBMOSeminorm t₀ t₁ f := intervalBMOSeminorm_nonneg t₀ t₁ f
    have : 0 < Real.log 2 := Real.log_pos one_lt_two
    have : 0 < Real.Gamma (r + 1) := Real.Gamma_pos_of_pos (by linarith)
    have : bₙ - aₙ ≤ d := by linarith
    gcongr
  calc ∫⁻ s in intervalExhaustion t₀ t₁ n, ‖f s‖ₑ ^ r
      = ∫⁻ s in Icc aₙ bₙ, ‖f s‖ₑ ^ r := by rw [hKₙ]
    _ ≤ ∫⁻ s in Icc aₙ bₙ, ENNReal.ofReal (2 ^ r) *
          (ENNReal.ofReal (‖f s - intervalAvg aₙ bₙ f‖ ^ r) + ENNReal.ofReal (A ^ r)) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (2 ^ r) *
          ((∫⁻ s in Icc aₙ bₙ, ENNReal.ofReal (‖f s - intervalAvg aₙ bₙ f‖ ^ r)) +
            ENNReal.ofReal (A ^ r) * volume (intervalExhaustion t₀ t₁ n)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_right _ measurable_const, setLIntegral_const, ← hKₙ]
    _ ≤ ENNReal.ofReal (2 ^ r) *
          (ENNReal.ofReal J + ENNReal.ofReal (A ^ r) * ENNReal.ofReal d) := by gcongr

/-- Every $f \in BMO(t_0, t_1; X)$ belongs locally to $L^r_{\mathrm{loc}}(t_0, t_1; X)$ for all
$r \ge 1$. -/
theorem MemIntervalBMO.locallyMemLpOn {t₀ t₁ r : ℝ} {f : ℝ → X}
    (hf : MemIntervalBMO t₀ t₁ f) (hr : 1 ≤ r) :
    LocallyMemLpOn f (ENNReal.ofReal r) (Ioo t₀ t₁) :=
  locallyMemLpOn_of_memLp (hf.memLp hr)

variable (X) in
/-- Global $L^r$ inclusion: on a bounded interval $(t_0, t_1)$ with Banach-space target $X$,
$BMO(t_0, t_1; X) \le \bigcap_{r \ge 1} L^r(t_0, t_1; X)$. -/
theorem intervalBMOSubmodule_le_interAllLpSubmodule (t₀ t₁ : ℝ) :
    intervalBMOSubmodule X t₀ t₁ ≤ interAllLpSubmodule X t₀ t₁ :=
  fun _ hf ↦ mem_interAllLpSubmodule_iff.mpr fun _ hr ↦
    (mem_intervalBMOSubmodule_iff.mp hf).memLp hr

variable (X) in
/-- Local $L^r$ inclusion: for any Banach space $X$ and $t_0, t_1 \in \mathbb{R}$,
$BMO(t_0, t_1; X) \le \bigcap_{r \ge 1} L^r_{\mathrm{loc}}(t_0, t_1; X)$. -/
theorem intervalBMOSubmodule_le_interAllLocallyMemLpSubmodule (t₀ t₁ : ℝ) :
    intervalBMOSubmodule X t₀ t₁ ≤ interAllLocallyMemLpSubmodule X t₀ t₁ :=
  (intervalBMOSubmodule_le_interAllLpSubmodule X t₀ t₁).trans
    (interAllLpSubmodule_le_interAllLocallyMemLpSubmodule t₀ t₁)

variable (X) in
/-- Finite-exponent $L^p$ inclusion: for every $1 \le p < \infty$ on a bounded interval
$(t_0, t_1)$ with Banach-space target $X$, $BMO(t_0, t_1; X) \le L^p(t_0, t_1; X)$. -/
theorem intervalBMOSubmodule_le_lpSubmodule {p : ℝ} (hp : 1 ≤ p) (t₀ t₁ : ℝ) :
    intervalBMOSubmodule X t₀ t₁ ≤
      Lp.LpSubmodule ℝ X (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁)) :=
  (intervalBMOSubmodule_le_interAllLpSubmodule X t₀ t₁).trans
    (interAllLpSubmodule_le_lpSubmodule hp t₀ t₁)

end JohnNirenberg

end Papers.arxiv_2408_10180
