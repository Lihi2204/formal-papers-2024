/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Berg, "A complete Bernstein
   function related to the fractal dimension of Pascal's pyramid modulo a prime",
   arXiv:2402.08378v2, https://arxiv.org/abs/2402.08378v2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08378.SmallR
public import PaperLib.Analysis.CompletelyMonotone.SteutelKristiansen
public import TauCeti.Analysis.CompletelyMonotone.Laplace.Representation

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Uniqueness

/-!
# Remarks on Spectral Monotonicity and the Bernstein Hierarchy (`thm:Rem1`, `thm:Rem3`)

Formalizes Remark 3 (`\label{thm:Rem3}`: strict monotonicity of $t \sigma_r(t)$ on $(1, 1/r)$,
$f_r \notin \mathcal{TBF}$, complex/real derivative formula $f_r' \in \mathcal{S}_2 \setminus
\mathcal{S}$, $f_r' \in \mathcal{LCM}$, $f_r \in \mathcal{HBF}$, and the Bernstein representation of
$f_r$) and Remark 1 (`\label{thm:Rem1}`: threshold $r_0 \in (0.095, 0.1)$ for $\sigma_r$).
Source: `berg133arxiv2.tex` (`arXiv:2402.08378v2`, Sec. 1 & 3).
-/

public section
noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal Real

namespace Papers.arxiv_2402_08378

/-! ### Helper lemmas for measurability and integrals -/

private lemma one_sub_mul_pos {r t : ℝ} (hr0 : 0 < r) (ht : t < r⁻¹) : 0 < 1 - r * t :=
  sub_pos.mpr (by have h := mul_lt_mul_of_pos_left ht hr0; rwa [mul_inv_cancel₀ hr0.ne'] at h)

private lemma measurable_bergSigma' (r : ℝ) : Measurable (bergSigma r) := by
  rw [bergSigma_def]
  exact Measurable.ite ((measurableSet_lt measurable_const measurable_id).inter
    (measurableSet_lt measurable_id measurable_const)) ((Measurable.log (by fun_prop)).neg.div
    (by fun_prop)) (Measurable.ite ((measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_lt measurable_const measurable_id)) ((Measurable.log ((by fun_prop :
        Measurable fun t : ℝ ↦ t - 1).div (by fun_prop))).div (by fun_prop)) measurable_const)

private lemma integrableOn_mul_bergSigma_div_sq {r x : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hx : -1 < x) : IntegrableOn (fun t : ℝ ↦ (t * bergSigma r t) / (x + t) ^ 2) (Ioi 1) := by
  let c : ℝ := min 1 (1 + x)
  have hc0 : 0 < c := lt_min one_pos (by linarith)
  refine ((integrableOn_bergSigma hr0 hr1).const_mul (c ^ 2)⁻¹).mono'
    ((measurable_id.mul (measurable_bergSigma' r)).div (by fun_prop)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
  have hsig := bergSigma_nonneg hr0 hr1 (t := t)
  have h1 : c * (t - 1) ≤ t - 1 := mul_le_of_le_one_left (by linarith) (min_le_left _ _)
  have hxt : c ≤ x + t := by linarith [min_le_right (1 : ℝ) (1 + x)]
  have hct : c * t ≤ x + t := by linarith [min_le_right (1 : ℝ) (1 + x)]
  rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (by linarith) hsig) (sq_nonneg _)),
    show (t * bergSigma r t) / (x + t) ^ 2 = (t / (x + t) ^ 2) * bergSigma r t by ring]
  refine mul_le_mul_of_nonneg_right ?_ hsig
  rw [div_le_iff₀ (sq_pos_of_pos (hc0.trans_le hxt)), inv_mul_eq_div,
    le_div_iff₀ (sq_pos_of_pos hc0)]; nlinarith

/-! ### Remark 3 (`thm:Rem3`): strict monotonicity of $t\sigma_r(t)$ and Bernstein hierarchy -/

/-- For $0 < r < 1$, $t \mapsto t \sigma_r(t)$ is strictly increasing on $(1, 1/r)$. -/
theorem strictMonoOn_mul_bergSigma_Ioo {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    StrictMonoOn (fun t ↦ t * bergSigma r t) (Ioo 1 r⁻¹) := by
  let g : ℝ → ℝ := fun t ↦ -Real.log (1 - r * t) / (Real.log (t - 1) ^ 2 + Real.pi ^ 2)
  refine (strictMonoOn_of_deriv_pos (f := g) (convex_Ioo 1 r⁻¹) (fun t ht ↦
      ContinuousAt.continuousWithinAt (((Real.continuousAt_log (one_sub_mul_pos hr0
        ht.2).ne').comp (f := fun s ↦ 1 - r * s) (by fun_prop)).neg.div (((Real.continuousAt_log
        (by linarith [ht.1] : t - 1 ≠ 0)).comp (f := fun s ↦ s - 1) (by fun_prop)).pow 2
        |>.add continuousAt_const) (by positivity))) (fun t ht ↦ ?_)).congr (fun t ht ↦ ?_)
  · rw [interior_Ioo] at ht
    have hrt := one_sub_mul_pos hr0 ht.2
    have hrt1 : 1 - r * t < 1 := by nlinarith [ht.1]
    have ht1 : 0 < t - 1 := by linarith [ht.1]
    set L : ℝ := Real.log (t - 1)
    have hden : 0 < L ^ 2 + Real.pi ^ 2 := by positivity
    have hd1 : HasDerivAt (fun s ↦ -Real.log (1 - r * s)) (r / (1 - r * t)) t :=
      ((((hasDerivAt_id' t).const_mul r).const_sub 1).log hrt.ne').neg.congr_deriv (by ring)
    have hd2 : HasDerivAt (fun s ↦ Real.log (s - 1) ^ 2 + Real.pi ^ 2) (2 * L / (t - 1)) t :=
      ((((hasDerivAt_id' t).sub_const 1).log ht1.ne').pow 2 |>.add_const _).congr_deriv
        (by dsimp [L]; ring)
    rw [show deriv g t = _ from (hd1.div hd2 hden.ne').deriv]
    refine div_pos ?_ (sq_pos_of_pos hden)
    rw [show r / (1 - r * t) * (L ^ 2 + Real.pi ^ 2) - -Real.log (1 - r * t) * (2 * L / (t - 1))
      = r / (1 - r * t) * (L ^ 2 + Real.pi ^ 2) + Real.log (1 - r * t) * (2 * L / (t - 1))
      by ring]
    rcases le_or_gt t 2 with ht2 | ht2
    · have hnonneg := mul_nonneg_of_nonpos_of_nonpos (Real.log_neg hrt hrt1).le
        (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos zero_le_two
          (Real.log_nonpos ht1.le (by linarith))) ht1.le)
      linarith [mul_pos (div_pos hr0 hrt) hden]
    · have hL : 0 < L := Real.log_pos (by linarith)
      have hlog_lt : -Real.log (1 - r * t) < (r * t) / (1 - r * t) := by
        have h := Real.log_lt_sub_one_of_pos (inv_pos.mpr hrt) (one_lt_inv₀ hrt |>.mpr hrt1).ne'
        rw [Real.log_inv] at h
        linarith [show (1 - r * t)⁻¹ - 1 = (r * t) / (1 - r * t) by field_simp [hrt.ne']; ring]
      have ht_ratio : t / (t - 1) < 2 := by rw [div_lt_iff₀ ht1]; linarith
      have hmul_lt := calc -Real.log (1 - r * t) * (2 * L / (t - 1))
          < (r * t) / (1 - r * t) * (2 * L / (t - 1)) :=
            mul_lt_mul_of_pos_right hlog_lt (by positivity)
        _ = r / (1 - r * t) * (2 * L * (t / (t - 1))) := by ring
        _ < r / (1 - r * t) * (4 * L) := mul_lt_mul_of_pos_left (by nlinarith) (div_pos hr0 hrt)
      linarith [mul_pos (div_pos hr0 hrt)
        (by nlinarith [sq_nonneg (L - 2), Real.pi_gt_three] : 0 < L ^ 2 + Real.pi ^ 2 - 4 * L)]
  · dsimp only [g]; rw [bergSigma_of_Ioo ht.1 ht.2]; field_simp [show t ≠ 0 by linarith [ht.1]]

private lemma lintegral_Ioi_nnvolume_thorin {x : ℝ} (hx : 0 < x) {t : ℝ≥0} (ht : 0 < t) :
    ∫⁻ u : ℝ≥0 in Ioi t, ENNReal.ofReal ((x / (x + (u : ℝ))) * (u : ℝ)⁻¹) ∂TauCeti.nnvolume =
      ENNReal.ofReal (Real.log (1 + x / (t : ℝ))) := by
  have htpos : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht
  have hchg : (∫⁻ u : ℝ≥0 in Ioi t, ENNReal.ofReal ((x / (x + (u : ℝ))) * (u : ℝ)⁻¹)
      ∂TauCeti.nnvolume) = ∫⁻ y : ℝ in Ioi (t : ℝ), ENNReal.ofReal ((x / (x + y)) * y⁻¹) := by
    rw [← lintegral_indicator measurableSet_Ioi,
      show (Set.indicator (Ioi t) fun u : ℝ≥0 ↦ ENNReal.ofReal ((x / (x + (u : ℝ))) * (u : ℝ)⁻¹))
        = fun u : ℝ≥0 ↦ Set.indicator (Ioi (t : ℝ))
          (fun y ↦ ENNReal.ofReal ((x / (x + y)) * y⁻¹)) (u : ℝ) by
        ext u; by_cases htu : t < u <;> simp [htu],
      ← lintegral_map (Measurable.indicator (by fun_prop) measurableSet_Ioi)
        NNReal.continuous_coe.measurable, TauCeti.map_coe_nnvolume,
      lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_self_of_subset_left (Ioi_subset_Ici t.coe_nonneg)]
  have hderiv : ∀ y ∈ Ici (t : ℝ),
      HasDerivAt (fun u : ℝ ↦ Real.log (u / (x + u))) ((x / (x + y)) * y⁻¹) y := fun y hy ↦ by
    have hypos : 0 < y := htpos.trans_le hy
    refine (((hasDerivAt_id' y).div ((hasDerivAt_id' y).const_add x) (by linarith)).log
      (div_pos hypos (by linarith)).ne').congr_deriv ?_
    simp only [Pi.div_apply]; field_simp [hypos.ne', (by linarith : x + y ≠ 0)]; ring
  have htend : Tendsto (fun u : ℝ ↦ Real.log (u / (x + u))) atTop (𝓝 0) := by
    have hq : Tendsto (fun u : ℝ ↦ u / (x + u)) atTop (𝓝 1) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).div ((tendsto_const_nhds (x := x).div_atTop
        tendsto_id).add_const 1) (by norm_num)).congr' (by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
          simp only [Pi.div_apply, id_eq]; field_simp [hu.ne']) |>.trans (by norm_num)
    simpa [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hq
  have hnn : ∀ y ∈ Ioi (t : ℝ), 0 ≤ (x / (x + y)) * y⁻¹ := fun y (hy : (t : ℝ) < y) ↦
    mul_nonneg (div_nonneg hx.le (by linarith)) (inv_nonneg.mpr (htpos.trans hy).le)
  have hint_on := integrableOn_Ioi_deriv_of_nonneg' hderiv hnn htend
  rw [hchg, ← ofReal_integral_eq_lintegral_ofReal hint_on (ae_restrict_of_forall_mem
      measurableSet_Ioi hnn), integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_on htend,
    zero_sub, ← Real.log_inv, inv_div,
    show 1 + x / (t : ℝ) = ((t : ℝ) + x) / (t : ℝ) by field_simp [htpos.ne'], add_comm (t : ℝ) x]

/-- **Remark 3 (`thm:Rem3`), part 1:** for $0 < r < 1$, $f_r$ is not a Thorin--Bernstein
function ($f_r \notin \mathcal{TBF}$). -/
theorem not_isThorinBernsteinFunction_bergFnReal {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ¬ TauCeti.IsThorinBernsteinFunction (bergFnReal r) := by
  intro hf; obtain ⟨a, b, ν, hrep⟩ := TauCeti.isThorinBernsteinFunction_iff.mp hf
  obtain ⟨hzero, hν_int, hν_eq⟩ := TauCeti.representsThorinBernstein_iff.mp hrep
  have _ : SigmaFinite ν := ⟨⟨⟨fun n : ℕ ↦ Iic (n : ℝ≥0), fun _ ↦ trivial, fun n ↦ by
    have hsub : Iic (n : ℝ≥0) ⊆
        {0} ∪ {x : ℝ≥0 | TauCeti.thorinWeight ((n : ℝ≥0) + 1) ≤ TauCeti.thorinWeight x} := by
      intro x hx; by_cases hx0 : x = 0; · exact Or.inl hx0
      right; rw [mem_ofPred, TauCeti.thorinWeight_of_pos (by positivity),
        TauCeti.thorinWeight_of_ne_zero hx0]
      exact Real.log_le_log (by positivity)
        (by gcongr; exact (mem_Iic.mp hx).trans (le_add_of_nonneg_right zero_le_one))
    have hm := (measure_mono (μ := ν) hsub).trans (measure_union_le _ _); rw [hzero, zero_add] at hm
    exact hm.trans_lt (hν_int.measure_ge_lt_top (TauCeti.thorinWeight_pos (by positivity))),
    by ext x; simp only [mem_iUnion, mem_Iic, mem_univ, iff_true]; exact exists_nat_ge x⟩⟩⟩
  let dens : ℝ≥0 → ℝ≥0∞ := fun u ↦ ν (Iio u) * ENNReal.ofReal (u : ℝ)⁻¹
  have hdens_meas : Measurable dens :=
    (Monotone.measurable fun _ _ hle ↦ measure_mono (Iio_subset_Iio hle)).mul (by fun_prop)
  let μ_ν : Measure ℝ≥0 := TauCeti.nnvolume.withDensity dens
  have hswap : ∀ x : ℝ, 0 < x → ∫⁻ u : ℝ≥0, ENNReal.ofReal (x / (x + (u : ℝ))) ∂μ_ν =
      ∫⁻ t : ℝ≥0, ENNReal.ofReal (if t = 0 then 0 else Real.log (1 + x / (t : ℝ))) ∂ν := by
    intro x hx
    let K : ℝ≥0 → ℝ≥0 → ℝ≥0∞ := fun t u ↦ Set.indicator {p : ℝ≥0 × ℝ≥0 | 0 < p.1 ∧ p.1 < p.2}
      (fun p ↦ ENNReal.ofReal ((x / (x + (p.2 : ℝ))) * (p.2 : ℝ)⁻¹)) (t, u)
    have hK_m : Measurable (Function.uncurry K) := Measurable.indicator (by fun_prop)
      ((measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_fst measurable_snd))
    have hlhs : (∫⁻ u : ℝ≥0, ∫⁻ t : ℝ≥0, K t u ∂ν ∂TauCeti.nnvolume) =
        ∫⁻ u : ℝ≥0, ENNReal.ofReal (x / (x + (u : ℝ))) ∂μ_ν := by
      rw [lintegral_withDensity_eq_lintegral_mul₀ hdens_meas.aemeasurable
        (by fun_prop : Measurable fun u : ℝ≥0 ↦ ENNReal.ofReal (x / (x + (u : ℝ)))).aemeasurable]
      refine lintegral_congr fun u ↦ ?_
      have hν_Ioo : ν (Ioo 0 u) = ν (Iio u) := by
        by_cases hu : u = 0; · subst hu; simp
        rw [← show Iio u \ {0} = Ioo 0 u by ext t; simp [pos_iff_ne_zero, and_comm],
          measure_sdiff (singleton_subset_iff.mpr (pos_iff_ne_zero.mpr hu))
            (measurableSet_singleton 0).nullMeasurableSet (by simp [hzero]), hzero, tsub_zero]
      rw [show (fun t : ℝ≥0 ↦ K t u) = Set.indicator (Ioo 0 u)
            (fun _ ↦ ENNReal.ofReal ((x / (x + (u : ℝ))) * (u : ℝ)⁻¹)) by
          ext t; by_cases h : 0 < t ∧ t < u <;> simp [K, h],
        lintegral_indicator measurableSet_Ioo, lintegral_const, Measure.restrict_apply_univ,
        hν_Ioo, div_eq_mul_inv, ENNReal.ofReal_mul (mul_nonneg hx.le (by positivity))]
      simp only [Pi.mul_apply, dens, div_eq_mul_inv]; ring
    have hrhs : (∫⁻ t : ℝ≥0, ∫⁻ u : ℝ≥0, K t u ∂TauCeti.nnvolume ∂ν) =
        ∫⁻ t : ℝ≥0, ENNReal.ofReal (if t = 0 then 0 else Real.log (1 + x / (t : ℝ))) ∂ν := by
      refine lintegral_congr fun t ↦ ?_
      by_cases ht0 : t = 0; · subst ht0; simp [K]
      have htpos := pos_iff_ne_zero.mpr ht0
      rw [show (fun u : ℝ≥0 ↦ K t u) = Set.indicator (Ioi t)
            (fun u ↦ ENNReal.ofReal ((x / (x + (u : ℝ))) * (u : ℝ)⁻¹)) by
          ext u; by_cases htu : t < u <;> simp [K, htpos, htu],
        lintegral_indicator measurableSet_Ioi, lintegral_Ioi_nnvolume_thorin hx htpos]; simp [ht0]
    rw [← hlhs, ← hrhs, lintegral_lintegral_swap hK_m.aemeasurable]
  have hμ_st : Integrable TauCeti.stieltjesWeight μ_ν := by
    refine ⟨TauCeti.measurable_stieltjesWeight.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun u ↦ (TauCeti.stieltjesWeight_pos u).le)]
    have h1 := hswap 1 one_pos
    simp_rw [show ∀ u : ℝ≥0, (1 : ℝ) / (1 + (u : ℝ)) = TauCeti.stieltjesWeight u from
        fun u ↦ by simp [TauCeti.stieltjesWeight_apply],
      show ∀ t : ℝ≥0, (if t = 0 then (0 : ℝ) else Real.log (1 + 1 / (t : ℝ))) =
        TauCeti.thorinWeight t from fun t ↦ by simp [TauCeti.thorinWeight_def]] at h1
    rw [h1]
    exact (hasFiniteIntegral_iff_ofReal (.of_forall TauCeti.thorinWeight_nonneg)).mp hν_int.2
  have hcb : TauCeti.RepresentsCompleteBernstein μ_ν a b (bergFnReal r) := by
    have hμ0 : μ_ν {0} = 0 := by
      rw [withDensity_apply _ (measurableSet_singleton 0),
        show TauCeti.nnvolume.restrict {0} = 0 from Measure.restrict_eq_zero.mpr (by simp),
        lintegral_zero_measure]
    refine TauCeti.representsCompleteBernstein_iff.mpr ⟨hμ0, hμ_st, fun x hx ↦ ?_⟩
    rcases (mem_Ici.mp hx).eq_or_lt with rfl | hxpos
    · simpa [TauCeti.thorinTransform_zero] using hν_eq (mem_Ici.mpr le_rfl)
    · rw [hν_eq (mem_Ici.mpr hxpos.le), TauCeti.thorinTransform_apply,
        TauCeti.stieltjesBernsteinTransform_apply]; congr 1
      have hst_int : Integrable (fun u : ℝ≥0 ↦ x / (x + (u : ℝ))) μ_ν := by
        refine (hμ_st.const_mul (max 1 x)).mono' (by fun_prop : Measurable fun u : ℝ≥0 ↦
            x / (x + (u : ℝ))).aestronglyMeasurable (.of_forall fun u ↦ ?_)
        rw [Real.norm_of_nonneg (div_nonneg hxpos.le (by positivity)),
          TauCeti.stieltjesWeight_apply]
        rcases le_total x 1 with hx1 | h1x
        · rw [max_eq_left hx1, one_mul, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [u.coe_nonneg]
        · rw [max_eq_right h1x, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (by linarith)) hxpos.le
      have hk_nn : ∀ t : ℝ≥0, 0 ≤ if t = 0 then (0 : ℝ) else Real.log (1 + x / (t : ℝ)) :=
        fun t ↦ by split_ifs <;> [exact le_rfl;
          exact Real.log_nonneg (by linarith [div_nonneg hxpos.le t.coe_nonneg])]
      have hof := hswap x hxpos
      rw [← ofReal_integral_eq_lintegral_ofReal hst_int (.of_forall fun _ ↦ by positivity),
        ← ofReal_integral_eq_lintegral_ofReal ((TauCeti.integrable_ite_log_one_add_div_iff
          hxpos).mpr hν_int) (.of_forall hk_nn)] at hof
      exact ((ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ by positivity)
        (integral_nonneg hk_nn)).mp hof).symm
  obtain ⟨-, -, huniq⟩ := (representsCompleteBernstein_bergFnReal hr0 hr1).unique hcb
  have hμ_eq : μ_ν = bergSigmaMeasure r := huniq.symm
  let c₁ : ℝ≥0 := ⟨r⁻¹ + 1, by positivity⟩; let c₂ : ℝ≥0 := c₁ + 1
  have hc₁ : (1 : ℝ) < c₁ := by change 1 < r⁻¹ + 1; linarith [(one_lt_inv₀ hr0).mpr hr1]
  have hpos_meas : 0 < bergSigmaMeasure r (Ioo c₁ c₂) := by
    rw [bergSigmaMeasure_apply r measurableSet_Ioo]
    refine lt_of_lt_of_le ?_ (lintegral_mono_set (s := Ioo (c₁ : ℝ) c₂) fun t h ↦
      ⟨⟨Real.lt_toNNReal_iff_coe_lt.mpr h.1, by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal t (by linarith [hc₁.trans h.1])]; exact h.2⟩,
        hc₁.trans h.1⟩)
    rw [setLIntegral_pos_iff (measurable_bergSigma' r).ennreal_ofReal]
    refine lt_of_lt_of_le (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by simp [c₂]))
      (measure_mono fun t ht ↦ ⟨?_, ht⟩)
    have htin : r⁻¹ < t := by have h1 := ht.1; change r⁻¹ + 1 < t at h1; linarith
    have hmul : 1 < r * t := by
      have h := mul_lt_mul_of_pos_left htin hr0; rwa [mul_inv_cancel₀ hr0.ne'] at h
    have hsig_pos : 0 < bergSigma r t := by
      rw [bergSigma_of_gt_inv (hc₁.trans ht.1) htin]
      exact div_pos (Real.log_pos (by rw [one_lt_div (by linarith)]; nlinarith))
        (mul_pos (by linarith [hc₁.trans ht.1]) (by positivity))
    simp [Function.mem_support, hsig_pos]
  have hν_pos : 0 < ν (Iio c₂) := by
    by_contra h0; rw [not_lt, nonpos_iff_eq_zero] at h0
    have hμ0 : μ_ν (Ioo c₁ c₂) = 0 := by
      rw [withDensity_apply _ measurableSet_Ioo,
        setLIntegral_eq_zero_iff' measurableSet_Ioo hdens_meas.aemeasurable]
      exact ae_of_all _ fun u (hu : u ∈ Ioo c₁ c₂) ↦ by
        simp [dens, nonpos_iff_eq_zero.mp ((measure_mono (Iio_subset_Iio hu.2.le)).trans_eq h0)]
    exact hpos_meas.ne' (hμ_eq ▸ hμ0)
  obtain ⟨ε, hε, hε_le⟩ : ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal ε ≤ ν (Iio c₂) := by
    by_cases htop : ν (Iio c₂) = ⊤
    · exact ⟨1, one_pos, htop ▸ le_top⟩
    · exact ⟨(ν (Iio c₂)).toReal, ENNReal.toReal_pos hν_pos.ne' htop,
        by rw [ENNReal.ofReal_toReal htop]⟩
  have hlow : ∀ n : ℕ, ENNReal.ofReal (ε / 2) ≤ bergSigmaMeasure r (Ici (c₂ + n)) := fun n ↦ by
    let M : ℝ≥0 := c₂ + n
    have hM : 0 < M := lt_of_lt_of_le (by positivity : (0 : ℝ≥0) < c₂) le_self_add
    have hle : ∫⁻ _ in Ioo M (2 * M), ENNReal.ofReal ε * ENNReal.ofReal (2 * (M : ℝ))⁻¹
        ∂TauCeti.nnvolume ≤ ∫⁻ u in Ioo M (2 * M), dens u ∂TauCeti.nnvolume :=
      setLIntegral_mono' measurableSet_Ioo fun u hu ↦ mul_le_mul'
        (hε_le.trans (measure_mono (Iio_subset_Iio (le_trans le_self_add hu.1.le))))
        (ENNReal.ofReal_le_ofReal (inv_anti₀ (NNReal.coe_pos.mpr (hM.trans hu.1))
          (by exact_mod_cast hu.2.le)))
    refine le_trans (le_of_eq ?_) (hle.trans ?_)
    · rw [setLIntegral_const, TauCeti.nnvolume_Ioo,
        show (2 * M - M : ℝ≥0) = M by rw [two_mul, add_tsub_cancel_left],
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp [(NNReal.coe_pos.mpr hM).ne']
    · rw [← withDensity_apply _ measurableSet_Ioo]; change μ_ν _ ≤ _; rw [hμ_eq]
      exact measure_mono fun _ hu ↦ hu.1.le
  have _ := isFiniteMeasure_bergSigmaMeasure hr0 hr1
  have hinter : (⋂ n : ℕ, Ici (c₂ + n)) = ∅ := by
    ext u; simp only [mem_iInter, mem_Ici, mem_empty_iff_false, iff_false, not_forall, not_le]
    obtain ⟨n, hn⟩ := exists_nat_gt u; exact ⟨n, lt_of_lt_of_le hn le_add_self⟩
  have htend := tendsto_measure_iInter_atTop (μ := bergSigmaMeasure r)
    (s := fun n : ℕ ↦ Ici (c₂ + n))
    (fun _ ↦ measurableSet_Ici.nullMeasurableSet) (fun _ _ h ↦ Ici_subset_Ici.mpr (by gcongr))
    ⟨0, measure_ne_top _ _⟩
  rw [hinter, measure_empty] at htend
  exact (ENNReal.ofReal_pos.mpr (half_pos hε)).not_ge (ge_of_tendsto htend (.of_forall hlow))

private lemma slitPlane_add_real_ball_lower_bound {z : ℂ} (hz : 1 + z ∈ Complex.slitPlane) :
    ∃ δ > 0, ∃ c > 0, (∀ w ∈ Metric.ball z δ, 1 + w ∈ Complex.slitPlane) ∧
      ∀ w ∈ Metric.ball z δ, ∀ t ∈ Ioi (1 : ℝ), c * t ≤ ‖w + (t : ℂ)‖ := by
  rcases Complex.mem_slitPlane_iff.mp hz with hre | him
  · let η : ℝ := (1 + z).re / 2
    have hη : 0 < η := half_pos hre
    have hη_eq : 2 * η = 1 + z.re := by dsimp only [η]; simp [Complex.add_re]; ring
    let c : ℝ := min 1 η
    have hc : 0 < c := lt_min one_pos hη
    have hball_re : ∀ w ∈ Metric.ball z η, η < (1 + w).re := fun w hw ↦ by
      have hdw : |w.re - z.re| < η := by
        simpa [Complex.sub_re] using (Complex.abs_re_le_norm (w - z)).trans_lt
          (mem_ball_iff_norm.mp hw)
      simp only [Complex.add_re, Complex.one_re]
      linarith [(abs_lt.mp hdw).1]
    refine ⟨η, hη, c, hc,
      fun w hw ↦ Complex.mem_slitPlane_iff.mpr (Or.inl (hη.trans (hball_re w hw))),
      fun w hw t (ht : 1 < t) ↦ ?_⟩
    have ht1 : 0 ≤ t - 1 := sub_nonneg.mpr ht.le
    have hct : c * t ≤ (w + (t : ℂ)).re := by
      calc c * t = c + c * (t - 1) := by ring
        _ ≤ η + 1 * (t - 1) :=
            add_le_add (min_le_right 1 η) (mul_le_mul_of_nonneg_right (min_le_left 1 η) ht1)
        _ ≤ (1 + w).re + (t - 1) := by linarith [hball_re w hw]
        _ = (w + (t : ℂ)).re := by simp [Complex.add_re]; ring
    exact hct.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  · have hzim : z.im ≠ 0 := by simpa using him
    let δ : ℝ := |z.im| / 2
    have hδ : 0 < δ := half_pos (abs_pos.mpr hzim)
    have hδ_eq : 2 * δ = |z.im| := by dsimp only [δ]; ring
    let R : ℝ := max 2 (2 * (‖z‖ + δ))
    have hR : 0 < R := by positivity
    let c : ℝ := min (δ / R) (1 / 2)
    have hc : 0 < c := lt_min (div_pos hδ hR) (by norm_num)
    have hball_im : ∀ w ∈ Metric.ball z δ, δ ≤ |w.im| := fun w hw ↦ by
      have hdw : |w.im - z.im| < δ := by
        simpa [Complex.sub_im] using (Complex.abs_im_le_norm (w - z)).trans_lt
          (mem_ball_iff_norm.mp hw)
      have htri := abs_sub_abs_le_abs_sub z.im w.im
      rw [abs_sub_comm z.im w.im] at htri
      linarith
    refine ⟨δ, hδ, c, hc, fun w hw ↦
        Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa using (hδ.trans_le (hball_im w hw)).ne')),
      fun w hw t (ht : 1 < t) ↦ ?_⟩
    rcases le_or_gt t R with htR | hRt
    · calc c * t ≤ (δ / R) * R := mul_le_mul (min_le_left _ _) htR (by linarith) (by positivity)
        _ = δ := div_mul_cancel₀ δ hR.ne'
        _ ≤ |w.im| := hball_im w hw
        _ = |(w + (t : ℂ)).im| := by simp
        _ ≤ ‖w + (t : ℂ)‖ := Complex.abs_im_le_norm _
    · have hwn : ‖w‖ ≤ ‖z‖ + δ := by
        calc ‖w‖ = ‖z + (w - z)‖ := by ring_nf
          _ ≤ ‖z‖ + ‖w - z‖ := norm_add_le _ _
          _ ≤ ‖z‖ + δ := by linarith [mem_ball_iff_norm.mp hw]
      have htri : t - ‖w‖ ≤ ‖w + (t : ℂ)‖ := by
        have h1 := norm_add_le (w + (t : ℂ)) (-w)
        rw [show w + (t : ℂ) + -w = (t : ℂ) by ring, Complex.norm_real,
          Real.norm_of_nonneg (by linarith), norm_neg] at h1
        linarith
      have hR2 : 2 * (‖z‖ + δ) ≤ R := le_max_right _ _
      calc c * t ≤ (1 / 2) * t := mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
        _ ≤ t - ‖w‖ := by linarith
        _ ≤ ‖w + (t : ℂ)‖ := htri

/-- Complex derivative integral formula for `bergFn r` on $\mathbb{C} \setminus (-\infty, -1]$
(`thm:Rem3`, `berg133arxiv2.tex:381`):
$f_r'(z) = \int_1^\infty \frac{t \sigma_r(t)}{(z + t)^2}\, dt$. -/
theorem hasDerivAt_bergFn {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {z : ℂ}
    (hz : 1 + z ∈ Complex.slitPlane) :
    HasDerivAt (bergFn r)
      (∫ t in Ioi (1 : ℝ), ((t * bergSigma r t : ℝ) : ℂ) / (z + (t : ℂ)) ^ 2) z := by
  obtain ⟨δ, hδ, c, hc, hball_slit, hlo⟩ := slitPlane_add_real_ball_lower_bound hz
  let μI : Measure ℝ := volume.restrict (Ioi (1 : ℝ))
  let F : ℂ → ℝ → ℂ := fun w t ↦ ((t * bergSigma r t : ℝ) : ℂ) / (w + (t : ℂ))
  let F' : ℂ → ℝ → ℂ := fun w t ↦ -((t * bergSigma r t : ℝ) : ℂ) / (w + (t : ℂ)) ^ 2
  have hmeas_sig : Measurable (fun t : ℝ ↦ ((t * bergSigma r t : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (measurable_id.mul (measurable_bergSigma' r))
  have hF_m : ∀ w : ℂ, AEStronglyMeasurable (F w) μI := fun w ↦
    (hmeas_sig.div (measurable_const.add Complex.continuous_ofReal.measurable)).aestronglyMeasurable
  have hF'_m : AEStronglyMeasurable (F' z) μI :=
    ((hmeas_sig.neg).div ((measurable_const.add
      Complex.continuous_ofReal.measurable).pow_const 2)).aestronglyMeasurable
  have h_int_z : IntegrableOn (F z) (Ioi 1) := by
    refine ((integrableOn_bergSigma hr0 hr1).const_mul c⁻¹).mono' (hF_m z) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    have hsig := bergSigma_nonneg hr0 hr1 (t := t)
    have hct : c * t ≤ ‖z + (t : ℂ)‖ := hlo z (Metric.mem_ball_self hδ) t ht
    rw [show ‖F z t‖ = (t * bergSigma r t) / ‖z + (t : ℂ)‖ by
      dsimp only [F]; rw [norm_div, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (by linarith) hsig)]]
    have hle : t / ‖z + (t : ℂ)‖ ≤ c⁻¹ := by
      rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hct)]
      calc t = c⁻¹ * (c * t) := by field_simp [hc.ne']
        _ ≤ c⁻¹ * ‖z + (t : ℂ)‖ := mul_le_mul_of_nonneg_left hct (by positivity)
    calc (t * bergSigma r t) / ‖z + (t : ℂ)‖ = (t / ‖z + (t : ℂ)‖) * bergSigma r t := by ring
      _ ≤ c⁻¹ * bergSigma r t := mul_le_mul_of_nonneg_right hle hsig
  have h_diff := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (bound := fun t ↦ (c ^ 2)⁻¹ * bergSigma r t) (μ := μI)
    (Metric.ball_mem_nhds z hδ) (Eventually.of_forall hF_m) h_int_z hF'_m
    ?_ ((integrableOn_bergSigma hr0 hr1).const_mul (c ^ 2)⁻¹) ?_
  · have heq : bergFn r =ᶠ[𝓝 z] fun w ↦ 1 - ∫ t in Ioi (1 : ℝ), F w t := by
      filter_upwards [Metric.ball_mem_nhds z hδ] with w hw
      have hfr3 := one_sub_bergFn_eq_fr3 hr0 hr1 (hball_slit w hw)
      exact eq_sub_of_add_eq' (by simpa [F] using (sub_eq_iff_eq_add.mp hfr3).symm)
    refine ((h_diff.2.const_sub 1).congr_of_eventuallyEq heq).congr_deriv ?_
    change -(∫ t in Ioi (1 : ℝ), F' z t) = _
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp only [F']; ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t) w hw
    have hsig := bergSigma_nonneg hr0 hr1 (t := t)
    have hct : c * t ≤ ‖w + (t : ℂ)‖ := hlo w hw t ht
    rw [show ‖F' w t‖ = (t * bergSigma r t) / ‖w + (t : ℂ)‖ ^ 2 by
      dsimp only [F']; rw [norm_div, norm_neg, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (by linarith) hsig)]]
    have hle : t / ‖w + (t : ℂ)‖ ^ 2 ≤ (c ^ 2)⁻¹ := by
      rw [div_le_iff₀ (sq_pos_of_pos (lt_of_lt_of_le (by positivity) hct))]
      calc t ≤ t ^ 2 := by nlinarith
        _ = (c ^ 2)⁻¹ * (c * t) ^ 2 := by field_simp [hc.ne']
        _ ≤ (c ^ 2)⁻¹ * ‖w + (t : ℂ)‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hct 2) (by positivity)
    calc (t * bergSigma r t) / ‖w + (t : ℂ)‖ ^ 2
        = (t / ‖w + (t : ℂ)‖ ^ 2) * bergSigma r t := by ring
      _ ≤ (c ^ 2)⁻¹ * bergSigma r t := mul_le_mul_of_nonneg_right hle hsig
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t) w hw
    have hwt : w + (t : ℂ) ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hlo w hw t ht))
    have hd : HasDerivAt (fun x : ℂ ↦ (x + (t : ℂ))⁻¹) (-((w + (t : ℂ)) ^ 2)⁻¹) w :=
      (((hasDerivAt_id' w).add_const (t : ℂ)).inv hwt).congr_deriv (by field_simp [hwt])
    exact ((hd.const_mul ((t * bergSigma r t : ℝ) : ℂ)).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by simp [F, div_eq_mul_inv])).congr_deriv
      (by dsimp only [F']; ring)

/-- Complex derivative formula for `bergFn r` on $\mathbb{C} \setminus (-\infty, -1]$
(`thm:Rem3`, `berg133arxiv2.tex:381`). -/
theorem deriv_bergFn_eq {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {z : ℂ}
    (hz : 1 + z ∈ Complex.slitPlane) :
    deriv (bergFn r) z =
      ∫ t in Ioi (1 : ℝ), ((t * bergSigma r t : ℝ) : ℂ) / (z + (t : ℂ)) ^ 2 :=
  (hasDerivAt_bergFn hr0 hr1 hz).deriv

/-- Derivative integral formula for `bergFnReal r` on $(-1, \infty)$ (`thm:Rem3`). -/
theorem bergFnReal_deriv_eq {r x : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hx : -1 < x) :
    deriv (bergFnReal r) x = ∫ t in Ioi (1 : ℝ), (t * bergSigma r t) / (x + t) ^ 2 := by
  let δ : ℝ := (x + 1) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let c : ℝ := min 1 δ
  have hc : 0 < c := lt_min one_pos hδ
  let F : ℝ → ℝ → ℝ := fun y t ↦ (t * bergSigma r t) / (y + t)
  let F' : ℝ → ℝ → ℝ := fun y t ↦ -(t * bergSigma r t) / (y + t) ^ 2
  have hF_m : ∀ y, AEStronglyMeasurable (F y) (volume.restrict (Ioi (1 : ℝ))) := fun y ↦
    ((measurable_id.mul (measurable_bergSigma' r)).div (by fun_prop)).aestronglyMeasurable
  have h_int_x : IntegrableOn (F x) (Ioi 1) := by
    refine ((integrableOn_bergSigma hr0 hr1).const_mul (max 1 (1 + x)⁻¹)).mono' (hF_m x) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    have hsig := bergSigma_nonneg hr0 hr1 (t := t)
    rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (by linarith) hsig) (by linarith)),
      show (t * bergSigma r t) / (x + t) = (t / (x + t)) * bergSigma r t by ring]
    refine mul_le_mul_of_nonneg_right ?_ hsig
    rcases le_or_gt 0 x with hx0 | hx0
    · exact ((div_le_one (by linarith : 0 < x + t)).mpr (by linarith)).trans (le_max_left _ _)
    · have h1x : 0 < 1 + x := by linarith
      exact (calc t / (x + t) ≤ t / ((1 + x) * t) :=
          div_le_div_of_nonneg_left (by linarith) (by positivity) (by nlinarith)
        _ = (1 + x)⁻¹ := by field_simp [show t ≠ 0 by linarith]).trans (le_max_right _ _)
  have h_diff := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (bound := fun t ↦ (c ^ 2)⁻¹ * bergSigma r t) (μ := volume.restrict (Ioi (1 : ℝ)))
    (Metric.ball_mem_nhds x hδ) (Eventually.of_forall hF_m) h_int_x
    (((measurable_id.mul (measurable_bergSigma' r)).neg.div (by fun_prop)).aestronglyMeasurable)
    ?_ ((integrableOn_bergSigma hr0 hr1).const_mul (c ^ 2)⁻¹) ?_
  · have heq : bergFnReal r =ᶠ[𝓝 x] fun y ↦ 1 - ∫ t in Ioi (1 : ℝ), F y t := by
      filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
      have hyx := (abs_lt.mp (Real.dist_eq y x ▸ Metric.mem_ball.mp hy)).1
      linarith [one_sub_bergFnReal_eq_fr3 hr0 hr1 (by dsimp [δ] at hyx; linarith : -1 < y)]
    rw [(h_diff.2.const_sub 1 |>.congr_of_eventuallyEq heq).deriv, ← integral_neg]
    congr 1; ext t; dsimp [F']; ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t) y hy
    have hδy : δ < y + 1 := by
      have := (abs_lt.mp (Real.dist_eq y x ▸ Metric.mem_ball.mp hy)).1; dsimp [δ] at this ⊢
      linarith
    have hyt : c ≤ y + t := by linarith [min_le_right (1 : ℝ) δ]
    have hct : c * t ≤ y + t := by
      have : c * (t - 1) ≤ t - 1 := mul_le_of_le_one_left (by linarith) (min_le_left _ _)
      linarith [min_le_right (1 : ℝ) δ]
    have hsig := bergSigma_nonneg hr0 hr1 (t := t)
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg (mul_nonneg (by linarith) hsig),
      abs_of_pos (sq_pos_of_pos (hc.trans_le hyt)),
      show (t * bergSigma r t) / (y + t) ^ 2 = (t / (y + t) ^ 2) * bergSigma r t by ring]
    refine mul_le_mul_of_nonneg_right ?_ hsig
    rw [div_le_iff₀ (sq_pos_of_pos (hc.trans_le hyt)), inv_mul_eq_div,
      le_div_iff₀ (sq_pos_of_pos hc)]; nlinarith
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t) y hy
    have hyt : 0 < y + t := by
      have := (abs_lt.mp (Real.dist_eq y x ▸ Metric.mem_ball.mp hy)).1; dsimp [δ] at this
      linarith
    have hd : HasDerivAt (fun u ↦ (u + t)⁻¹) (-((y + t) ^ 2)⁻¹) y :=
      (((hasDerivAt_id' y).add_const t).inv hyt.ne').congr_deriv (by field_simp [hyt.ne'])
    exact ((hd.const_mul (t * bergSigma r t)).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ by simp [F, div_eq_mul_inv])).congr_deriv
      (by dsimp only [F']; ring)

private lemma integral_bergMulSigmaMeasure {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {f : ℝ≥0 → ℝ}
    (hf : AEStronglyMeasurable f (bergMulSigmaMeasure r)) :
    ∫ t : ℝ≥0, f t ∂bergMulSigmaMeasure r =
      ∫ t in Ioi (1 : ℝ), (t * bergSigma r t) * f t.toNNReal := by
  have hd : Measurable fun t : ℝ ↦ ENNReal.ofReal (t * bergSigma r t) :=
    (measurable_id.mul (measurable_bergSigma' r)).ennreal_ofReal
  rw [bergMulSigmaMeasure_def, integral_map measurable_real_toNNReal.aemeasurable
      (by simpa [bergMulSigmaMeasure_def] using hf),
    integral_withDensity_eq_integral_toReal_smul hd (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
  rw [ENNReal.toReal_ofReal (mul_nonneg (by linarith) (bergSigma_nonneg hr0 hr1)), smul_eq_mul]

/-- For $0 < r < 1$, `deriv (bergFnReal r)` has the exact order-$2$ generalized Stieltjes
representation with measure `bergMulSigmaMeasure r`. -/
theorem representsGenStieltjes_two_deriv_bergFnReal {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    CompletelyMonotone.RepresentsGenStieltjes 2 (bergMulSigmaMeasure r) 0
      (deriv (bergFnReal r)) := by
  have hint := CompletelyMonotone.integrable_genStieltjesWeight_of_le (by norm_num : (1 : ℝ) ≤ 2)
    (CompletelyMonotone.genStieltjesWeight_one_eq_stieltjesWeight ▸
      integrable_stieltjesWeight_bergMulSigmaMeasure hr0 hr1)
  refine CompletelyMonotone.representsGenStieltjes_iff.mpr ⟨two_pos, hint, fun x hx ↦ ?_⟩
  rw [NNReal.coe_zero, zero_add, bergFnReal_deriv_eq hr0 hr1 (by linarith),
    integral_bergMulSigmaMeasure hr0 hr1 (by fun_prop : Measurable fun t : ℝ≥0 ↦
      ((x + (t : ℝ)) ^ (2 : ℝ))⁻¹).aestronglyMeasurable]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
  rw [Real.coe_toNNReal t (by linarith), Real.rpow_two, div_eq_mul_inv]

/-- **Remark 3 (`thm:Rem3`), part 2:** for $0 < r < 1$, `deriv (bergFnReal r)` is a generalized
Stieltjes function of order $2$ (`∈ S₂`). -/
theorem isGenStieltjesFunction_two_deriv_bergFnReal {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    CompletelyMonotone.IsGenStieltjesFunction 2 (deriv (bergFnReal r)) :=
  CompletelyMonotone.isGenStieltjesFunction_iff.mpr
    ⟨0, bergMulSigmaMeasure r, representsGenStieltjes_two_deriv_bergFnReal hr0 hr1⟩

/-- **Remark 3 (`thm:Rem3`), part 3:** for $0 < r < 1$, `deriv (bergFnReal r)` is not a
Stieltjes function (`∉ S`), so $f_r' \in \mathcal{S}_2 \setminus \mathcal{S}$. -/
theorem not_isStieltjesFunction_deriv_bergFnReal {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ¬ TauCeti.IsStieltjesFunction (deriv (bergFnReal r)) := fun hst ↦
  not_isThorinBernsteinFunction_bergFnReal hr0 hr1
    (TauCeti.isThorinBernsteinFunction_iff_isBernsteinFunction_and_isStieltjesFunction_deriv.mpr
      ⟨(isCompleteBernsteinFunction_bergFnReal hr0.le hr1.le).isBernsteinFunction, hst⟩)

/-- **Remark 3 (`thm:Rem3`), part 4:** by the Steutel--Kristiansen theorem, `deriv (bergFnReal r)`
is logarithmically completely monotone (`∈ LCM`) for $0 < r < 1$. -/
theorem isLogCompletelyMonotone_deriv_bergFnReal {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    CompletelyMonotone.IsLogCompletelyMonotone (deriv (bergFnReal r)) := by
  refine (isGenStieltjesFunction_two_deriv_bergFnReal hr0 hr1).isLogCompletelyMonotone
    ⟨1, one_pos, ne_of_gt ?_⟩
  rw [bergFnReal_deriv_eq hr0 hr1 (by norm_num : (-1 : ℝ) < 1),
    setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Ioi
      fun t (ht : 1 < t) ↦ div_nonneg (mul_nonneg (by linarith) (bergSigma_nonneg hr0 hr1))
        (sq_nonneg _)) (integrableOn_mul_bergSigma_div_sq hr0 hr1 (by norm_num))]
  refine lt_of_lt_of_le (by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr ((one_lt_inv₀ hr0).mpr hr1)))
    (measure_mono fun t (ht : t ∈ Ioo (1 : ℝ) r⁻¹) ↦ ⟨?_, ht.1⟩)
  have hsig : 0 < bergSigma r t := by
    rw [bergSigma_of_Ioo ht.1 ht.2]
    exact div_pos (neg_pos.mpr (Real.log_neg (one_sub_mul_pos hr0 ht.2) (by nlinarith [ht.1])))
      (mul_pos (by linarith [ht.1]) (by positivity))
  exact (div_pos (mul_pos (by linarith [ht.1]) hsig) (sq_pos_of_pos (by linarith [ht.1]))).ne'

/-- **Remark 3 (`thm:Rem3`), part 5:** for $0 \le r \le 1$, `bergFnReal r` is a Horn--Bernstein
function (`∈ HBF`). -/
theorem isHornBernsteinFunction_bergFnReal {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    CompletelyMonotone.IsHornBernsteinFunction (bergFnReal r) :=
  (isCompleteBernsteinFunction_bergFnReal hr0 hr1).isHornBernsteinFunction

/-- Completely monotone Bernstein density $m_r(s) = \int_1^\infty e^{-ts} t \sigma_r(t)\, dt$ in
Remark 3 (`thm:Rem3`). -/
def bergBernsteinDensity (r s : ℝ) : ℝ :=
  ∫ t in Ioi (1 : ℝ), Real.exp (-(t * s)) * (t * bergSigma r t)

/-- Definitional unfolding of `bergBernsteinDensity`. -/
theorem bergBernsteinDensity_def (r : ℝ) : bergBernsteinDensity r =
    fun s : ℝ ↦ ∫ t in Ioi (1 : ℝ), Real.exp (-(t * s)) * (t * bergSigma r t) := by rfl

/-- Pointwise evaluation formula for `bergBernsteinDensity`. -/
@[simp, grind =]
theorem bergBernsteinDensity_apply (r s : ℝ) : bergBernsteinDensity r s =
    ∫ t in Ioi (1 : ℝ), Real.exp (-(t * s)) * (t * bergSigma r t) := by rfl

private lemma integrableOn_exp_mul_bergSigma {r s : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hs : 0 < s) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(t * s)) * (t * bergSigma r t)) (Ioi 1) := by
  refine ((integrableOn_bergSigma hr0 hr1).const_mul s⁻¹).mono' (((measurable_id.mul_const
    s).neg.exp.mul (measurable_id.mul (measurable_bergSigma' r))).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
  have hsig := bergSigma_nonneg hr0 hr1 (t := t)
  have hle : Real.exp (-(t * s)) * t ≤ s⁻¹ := by
    rw [Real.exp_neg, inv_mul_eq_div, div_le_iff₀ (Real.exp_pos _), ← mul_le_mul_iff_right₀ hs,
      show s * (s⁻¹ * Real.exp (t * s)) = Real.exp (t * s) by
        rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]]; linarith [Real.add_one_le_exp (t * s)]
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (mul_nonneg (by linarith) hsig)),
    show Real.exp (-(t * s)) * (t * bergSigma r t) = (Real.exp (-(t * s)) * t) * bergSigma r t
      by ring]; exact mul_le_mul_of_nonneg_right hle hsig

/-- For $0 < r < 1$, `bergBernsteinDensity r` is represented on $(0, \infty)$ as the Laplace
transform of `bergMulSigmaMeasure r`. -/
theorem representsLaplaceOnIoi_bergBernsteinDensity {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    TauCeti.RepresentsLaplaceOnIoi (bergMulSigmaMeasure r) (bergBernsteinDensity r) := by
  have hdens : Measurable (fun t : ℝ ↦ ENNReal.ofReal (t * bergSigma r t)) :=
    (measurable_id.mul (measurable_bergSigma' r)).ennreal_ofReal
  refine TauCeti.representsLaplaceOnIoi_iff.mpr ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · rw [bergMulSigmaMeasure_def, integrable_map_measure (by fun_prop)
        measurable_real_toNNReal.aemeasurable, integrable_withDensity_iff_integrable_smul₀'
        hdens.aemeasurable (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine (integrableOn_exp_mul_bergSigma hr0 hr1 hs).congr_fun (fun t (ht : 1 < t) ↦ ?_)
      measurableSet_Ioi
    simp only [Function.comp_apply, smul_eq_mul, ENNReal.toReal_ofReal
      (mul_nonneg (by linarith) (bergSigma_nonneg hr0 hr1)), Real.coe_toNNReal t (by linarith),
      mul_comm s t, mul_comm (t * bergSigma r t)]
  · rw [TauCeti.laplaceTransform_apply, bergBernsteinDensity_apply,
      integral_bergMulSigmaMeasure hr0 hr1 (by fun_prop : Measurable fun p : ℝ≥0 ↦
        Real.exp (-(s * (p : ℝ)))).aestronglyMeasurable]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
    rw [Real.coe_toNNReal t (by linarith), mul_comm s t, mul_comm (t * bergSigma r t)]

/-- For $0 < r < 1$, `bergBernsteinDensity r` is completely monotone on $(0, \infty)$. -/
theorem isCompletelyMonotoneOnIoi_bergBernsteinDensity {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    TauCeti.IsCompletelyMonotoneOnIoi (bergBernsteinDensity r) :=
  (representsLaplaceOnIoi_bergBernsteinDensity hr0 hr1).isCompletelyMonotoneOnIoi

/-- **Remark 3 (`thm:Rem3`), Bernstein representation:** for $0 < r < 1$ and $x \ge 0$,
$f_r(x) = r + \int_0^\infty (1 - e^{-x s}) m_r(s)\, ds$. -/
theorem bergFnReal_eq_bernstein_integral {r x : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hx : 0 ≤ x) :
    bergFnReal r x =
      r + ∫ s in Ioi (0 : ℝ), (1 - Real.exp (-(x * s))) * bergBernsteinDensity r s := by
  rcases hx.eq_or_lt with rfl | hxpos; · simp
  let K : ℝ → ℝ → ℝ≥0∞ := fun s t ↦
    ENNReal.ofReal ((1 - Real.exp (-(x * s))) * (Real.exp (-(t * s)) * (t * bergSigma r t)))
  have hK_meas : Measurable (Function.uncurry K) := Measurable.ennreal_ofReal
    ((measurable_const.sub (measurable_const.mul measurable_fst).neg.exp).mul
      ((measurable_snd.mul measurable_fst).neg.exp.mul
        (measurable_snd.mul ((measurable_bergSigma' r).comp measurable_snd))))
  have hlhs : ∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal ((1 - Real.exp (-(x * s))) * bergBernsteinDensity r s) =
      ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (1 : ℝ), K s t := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    have h1e : 0 ≤ 1 - Real.exp (-(x * s)) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hx hs.le)))
    rw [ENNReal.ofReal_mul h1e, bergBernsteinDensity_apply,
      ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_bergSigma hr0 hr1 hs)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 1 < t) ↦
          mul_nonneg (Real.exp_pos _).le (mul_nonneg (by linarith) (bergSigma_nonneg hr0 hr1))),
      ← lintegral_const_mul (ENNReal.ofReal (1 - Real.exp (-(x * s))))
        (f := fun t ↦ ENNReal.ofReal (Real.exp (-(t * s)) * (t * bergSigma r t)))
        (((measurable_id.mul_const s).neg.exp.mul
          (measurable_id.mul (measurable_bergSigma' r))).ennreal_ofReal)]
    exact setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ (ENNReal.ofReal_mul h1e).symm
  have hrhs : ∫⁻ t in Ioi (1 : ℝ), ∫⁻ s in Ioi (0 : ℝ), K s t =
      ENNReal.ofReal (bergFnReal r x - r) := by
    have hinner : ∀ t ∈ Ioi (1 : ℝ),
        ∫⁻ s in Ioi (0 : ℝ), K s t = ENNReal.ofReal ((x / (x + t)) * bergSigma r t) := by
      intro t (ht : 1 < t); have htpos : 0 < t := by linarith
      have hsig := bergSigma_nonneg hr0 hr1 (t := t)
      have he1 := integrableOn_exp_mul_Ioi (by linarith : -t < 0) 0
      have he2 := integrableOn_exp_mul_Ioi (by linarith : -(x + t) < 0) 0
      have hK_eq : ∀ s ∈ Ioi (0 : ℝ), K s t = ENNReal.ofReal (t * bergSigma r t) *
          ENNReal.ofReal (Real.exp (-t * s) - Real.exp (-(x + t) * s)) := fun s _ ↦ by
        dsimp only [K]; rw [← ENNReal.ofReal_mul (mul_nonneg htpos.le hsig)]; congr 1
        rw [show (1 - Real.exp (-(x * s))) * (Real.exp (-(t * s)) * (t * bergSigma r t)) =
            (t * bergSigma r t) * (Real.exp (-t * s) - Real.exp (-x * s + -t * s)) by
          rw [Real.exp_add]; ring_nf, show -x * s + -t * s = -(x + t) * s by ring]
      rw [setLIntegral_congr_fun measurableSet_Ioi hK_eq,
        lintegral_const_mul (ENNReal.ofReal (t * bergSigma r t))
          (f := fun s ↦ ENNReal.ofReal (Real.exp (-t * s) - Real.exp (-(x + t) * s)))
          (by fun_prop),
        ← ofReal_integral_eq_lintegral_ofReal (f := fun s ↦ Real.exp (-t * s) -
            Real.exp (-(x + t) * s)) (he1.sub he2) (ae_restrict_of_forall_mem measurableSet_Ioi
            fun s (hs : 0 < s) ↦ sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))),
        integral_sub he1 he2, integral_exp_mul_Ioi (by linarith) 0,
        integral_exp_mul_Ioi (by linarith) 0, ← ENNReal.ofReal_mul (mul_nonneg htpos.le hsig)]
      simp only [mul_zero, Real.exp_zero]; congr 1
      field_simp [htpos.ne', (by linarith : x + t ≠ 0)]; ring
    have hint_r : IntegrableOn (fun t : ℝ ↦ (x / (x + t)) * bergSigma r t) (Ioi 1) := by
      refine ((integrableOn_bergSigma hr0 hr1).const_mul (x / (1 + x))).mono'
        (((measurable_const.div (measurable_const.add measurable_id)).mul
          (measurable_bergSigma' r)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
      have hsig := bergSigma_nonneg hr0 hr1 (t := t)
      rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg hxpos.le (by linarith)) hsig)]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left hxpos.le (by linarith) (by linarith)) hsig
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner,
      ← ofReal_integral_eq_lintegral_ofReal hint_r (ae_restrict_of_forall_mem measurableSet_Ioi
        fun t (ht : 1 < t) ↦ mul_nonneg (div_nonneg hxpos.le (by linarith))
          (bergSigma_nonneg hr0 hr1)), bergFnReal_eq_fr2 hr0 hr1 (by linarith)]; ring_nf
  have h_prod : ∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal ((1 - Real.exp (-(x * s))) * bergBernsteinDensity r s) =
      ENNReal.ofReal (bergFnReal r x - r) := by
    rw [hlhs, lintegral_lintegral_swap hK_meas.aemeasurable, hrhs]
  have hae_nn : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))),
      0 ≤ (1 - Real.exp (-(x * s))) * bergBernsteinDensity r s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    refine mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (mul_nonneg hx hs.le)))) ?_
    rw [bergBernsteinDensity_apply]; exact setIntegral_nonneg measurableSet_Ioi fun t (ht : 1 < t) ↦
      mul_nonneg (Real.exp_pos _).le (mul_nonneg (by linarith) (bergSigma_nonneg hr0 hr1))
  have hint_s : IntegrableOn
      (fun s : ℝ ↦ (1 - Real.exp (-(x * s))) * bergBernsteinDensity r s) (Ioi 0) :=
    ⟨(Continuous.aestronglyMeasurable (by fun_prop)).mul
      ((isCompletelyMonotoneOnIoi_bergBernsteinDensity hr0 hr1).1.continuousOn.aestronglyMeasurable
        measurableSet_Ioi),
      (hasFiniteIntegral_iff_ofReal hae_nn).mpr (h_prod.symm ▸ ENNReal.ofReal_lt_top)⟩
  have hnn_sub : 0 ≤ bergFnReal r x - r := by
    rw [bergFnReal_eq_fr2 hr0 hr1 (by linarith), add_sub_cancel_left]
    exact setIntegral_nonneg measurableSet_Ioi fun t (ht : 1 < t) ↦
      mul_nonneg (div_nonneg hxpos.le (by linarith)) (bergSigma_nonneg hr0 hr1)
  have hof : ENNReal.ofReal
        (∫ s in Ioi (0 : ℝ), (1 - Real.exp (-(x * s))) * bergBernsteinDensity r s) =
      ENNReal.ofReal (bergFnReal r x - r) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_s hae_nn, h_prod]
  linarith [(ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hae_nn) hnn_sub).mp hof]

/-! ### Remark 1 (`thm:Rem1`): monotonicity threshold $r_0 \in (0.095, 0.1)$ for $\sigma_r$ -/

private lemma neg_log_one_sub_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, u ^ (k + 1) / (k + 1 : ℝ) ≤ -Real.log (1 - u) ∧
    -Real.log (1 - u) ≤ (∑ k ∈ Finset.range n, u ^ (k + 1) / (k + 1 : ℝ)) +
      u ^ (n + 1) / ((n + 1 : ℝ) * (1 - u)) := by
  let S : ℝ → ℝ := fun x ↦ ∑ k ∈ Finset.range n, x ^ (k + 1) / (k + 1 : ℝ)
  have hS : ∀ x : ℝ, HasDerivAt S (∑ k ∈ Finset.range n, x ^ k) x := fun x ↦
    HasDerivAt.fun_sum fun k _ ↦ ((hasDerivAt_pow (k + 1) x).div_const _).congr_deriv
      (by push_cast; field_simp)
  have hL : ∀ x : ℝ, x < 1 → HasDerivAt (fun t ↦ -Real.log (1 - t)) (1 - x)⁻¹ x := fun x hx ↦
    ((((hasDerivAt_id' x).const_sub 1).log (sub_pos.mpr hx).ne').neg).congr_deriv (by ring)
  have hgeom : ∀ x : ℝ, x < 1 →
      (1 - x)⁻¹ - ∑ k ∈ Finset.range n, x ^ k = x ^ n / (1 - x) := fun x hx ↦ by
    have hg := geom_sum_mul x n; field_simp [(sub_pos.mpr hx).ne']; linear_combination hg
  have hmono : ∀ (f f' : ℝ → ℝ), (∀ x ∈ Icc 0 u, HasDerivAt f (f' x) x) →
      (∀ x ∈ Ioo 0 u, 0 ≤ f' x) → f 0 ≤ f u := fun f f' hfd hfnn ↦
    monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      (fun x hx ↦ (hfd x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hfd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [interior_Icc] at hx; rw [(hfd x (Ioo_subset_Icc_self hx)).deriv]; exact hfnn x hx)
      ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  constructor
  · have h0 := hmono (fun x ↦ -Real.log (1 - x) - S x) (fun x ↦ x ^ n / (1 - x))
      (fun x hx ↦ ((hL x (hx.2.trans_lt hu1)).sub (hS x)).congr_deriv (hgeom x (hx.2.trans_lt hu1)))
      (fun x hx ↦ div_nonneg (pow_nonneg hx.1.le n) (sub_pos.mpr (hx.2.trans hu1)).le)
    simpa [S] using h0
  · have h0 := hmono (fun x ↦ S x + x ^ (n + 1) / ((n + 1 : ℝ) * (1 - u)) - (-Real.log (1 - x)))
      (fun x ↦ x ^ n * ((1 - u)⁻¹ - (1 - x)⁻¹)) (fun x hx ↦ by
        have hp : HasDerivAt (fun t ↦ t ^ (n + 1) / ((n + 1 : ℝ) * (1 - u))) (x ^ n / (1 - u)) x :=
          ((hasDerivAt_pow (n + 1) x).div_const _).congr_deriv (by
            have h1u : 1 - u ≠ 0 := (sub_pos.mpr hu1).ne'; push_cast; field_simp [h1u])
        refine (((hS x).add hp).sub (hL x (hx.2.trans_lt hu1))).congr_deriv ?_
        have hg := hgeom x (hx.2.trans_lt hu1)
        linarith [show x ^ n * ((1 - u)⁻¹ - (1 - x)⁻¹) = x ^ n / (1 - u) - x ^ n / (1 - x) by ring])
      (fun x hx ↦ mul_nonneg (pow_nonneg hx.1.le n)
        (sub_nonneg.mpr (inv_anti₀ (sub_pos.mpr hu1) (by linarith [hx.2]))))
    dsimp [S] at h0; norm_num at h0; linarith

private def bergG (s : ℝ) : ℝ := (Real.exp s - 1) / s
private def bergG1 (s : ℝ) : ℝ := ((s - 1) * Real.exp s + 1) / s ^ 2
private def bergH (u : ℝ) : ℝ := (u / (1 - u)) / (-Real.log (1 - u))
private def bergK (t : ℝ) : ℝ :=
  1 + 2 * t * Real.log (t - 1) / ((t - 1) * (Real.log (t - 1) ^ 2 + Real.pi ^ 2))
private def bergK1 (t : ℝ) : ℝ :=
  2 * (t * (Real.pi ^ 2 - Real.log (t - 1) ^ 2) -
    Real.log (t - 1) * (Real.log (t - 1) ^ 2 + Real.pi ^ 2)) /
    ((t - 1) ^ 2 * (Real.log (t - 1) ^ 2 + Real.pi ^ 2) ^ 2)
private def bergDiff (r t : ℝ) : ℝ := bergH (r * t) - bergK t
private def tCut : ℝ := 1 + Real.exp 3

private lemma bergG1_pos {s : ℝ} (hs : 0 < s) : 0 < bergG1 s := by
  have hm := mul_lt_mul_of_pos_right (Real.add_one_lt_exp (neg_ne_zero.mpr hs.ne'))
    (Real.exp_pos s)
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm
  exact div_pos (by linarith) (sq_pos_of_pos hs)

private lemma hasDerivAt_bergG {s : ℝ} (hs : s ≠ 0) : HasDerivAt bergG (bergG1 s) s :=
  (((Real.hasDerivAt_exp s).sub_const 1).div (hasDerivAt_id' s) hs).congr_deriv
    (by dsimp [bergG1]; ring)

private lemma strictMonoOn_bergG1 : StrictMonoOn bergG1 (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun s hs ↦ ((hasDerivAt_id' s |>.sub_const 1 |>.mul (Real.hasDerivAt_exp s) |>.add_const
      1).div (hasDerivAt_pow 2 s) (pow_ne_zero 2 hs.ne')).continuousAt.continuousWithinAt)
    fun s hs ↦ ?_
  rw [interior_Ioi] at hs
  have hd : HasDerivAt bergG1 (((s ^ 2 - 2 * s + 2) * Real.exp s - 2) / s ^ 3) s :=
    ((((hasDerivAt_id' s |>.sub_const 1).mul (Real.hasDerivAt_exp s)).add_const 1).div
      (hasDerivAt_pow 2 s) (pow_ne_zero 2 hs.ne')).congr_deriv
      (by simp only [Pi.mul_apply]; field_simp [hs.ne']; ring)
  rw [hd.deriv]; refine div_pos ?_ (pow_pos hs 3)
  have hsum := Real.sum_le_exp_of_nonneg hs.le 3
  norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
  nlinarith [mul_le_mul_of_nonneg_left hsum
    (by nlinarith [sq_nonneg (s - 1)] : 0 ≤ s ^ 2 - 2 * s + 2), pow_pos hs 4]

private lemma bergH_eq_bergG {u : ℝ} (hu : u ∈ Ioo 0 1) : bergH u = bergG (-Real.log (1 - u)) := by
  have h1u : 0 < 1 - u := by linarith [hu.2]
  have hexp : Real.exp (-Real.log (1 - u)) - 1 = u / (1 - u) := by
    rw [Real.exp_neg, Real.exp_log h1u]; field_simp [h1u.ne']; ring
  dsimp [bergH, bergG]; rw [hexp]

private lemma hasDerivAt_bergH {u : ℝ} (hu : u ∈ Ioo 0 1) :
    HasDerivAt bergH (bergG1 (-Real.log (1 - u)) * (1 - u)⁻¹) u := by
  have h1u : 0 < 1 - u := by linarith [hu.2]
  have hlog : 0 < -Real.log (1 - u) := neg_pos.mpr (Real.log_neg h1u (by linarith [hu.1]))
  exact ((hasDerivAt_bergG (s := -Real.log (1 - u)) hlog.ne').comp u
    (((((hasDerivAt_id' u).const_sub 1).log h1u.ne').neg).congr_deriv
      (by ring))).congr_of_eventuallyEq
    (by filter_upwards [Ioo_mem_nhds hu.1 hu.2] with x hx; exact bergH_eq_bergG hx)

private lemma deriv_bergH_eq {u : ℝ} (hu : u ∈ Ioo 0 1) :
    bergG1 (-Real.log (1 - u)) * (1 - u)⁻¹ =
      (-Real.log (1 - u) - u) / ((-Real.log (1 - u)) ^ 2 * (1 - u) ^ 2) := by
  have h1u : 0 < 1 - u := by linarith [hu.2]
  have hlog : 0 < -Real.log (1 - u) := neg_pos.mpr (Real.log_neg h1u (by linarith [hu.1]))
  dsimp [bergG1]; rw [Real.exp_neg, Real.exp_log h1u]; field_simp [h1u.ne', hlog.ne']; ring

private lemma one_lt_bergH {u : ℝ} (hu : u ∈ Ioo 0 1) : 1 < bergH u := by
  have hlog : 0 < -Real.log (1 - u) :=
    neg_pos.mpr (Real.log_neg (by linarith [hu.2]) (by linarith [hu.1]))
  rw [bergH_eq_bergG hu, bergG, lt_div_iff₀ hlog]; linarith [Real.add_one_lt_exp hlog.ne']

private lemma strictMonoOn_bergH : StrictMonoOn bergH (Ioo 0 1) :=
  strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
    (fun _ hu ↦ (hasDerivAt_bergH hu).continuousAt.continuousWithinAt) fun u hu ↦ by
      rw [interior_Ioo] at hu; have h1u : 0 < 1 - u := by linarith [hu.2]
      rw [(hasDerivAt_bergH hu).deriv]
      exact mul_pos (bergG1_pos (neg_pos.mpr (Real.log_neg h1u (by linarith [hu.1]))))
        (inv_pos.mpr h1u)

private lemma strictConvexOn_bergH : StrictConvexOn ℝ (Ioo 0 1) bergH := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioo 0 1)
    (fun _ hu ↦ (hasDerivAt_bergH hu).continuousAt.continuousWithinAt) ?_
  rw [interior_Ioo]; intro x hx y hy hxy
  rw [(hasDerivAt_bergH hx).deriv, (hasDerivAt_bergH hy).deriv]
  have h1x : 0 < 1 - x := by linarith [hx.2]
  have h1y : 0 < 1 - y := by linarith [hy.2]
  have hlx : 0 < -Real.log (1 - x) := neg_pos.mpr (Real.log_neg h1x (by linarith [hx.1]))
  have hly : 0 < -Real.log (1 - y) := neg_pos.mpr (Real.log_neg h1y (by linarith [hy.1]))
  exact mul_lt_mul'' (strictMonoOn_bergG1 hlx hly (neg_lt_neg (Real.log_lt_log h1y (by linarith))))
    (inv_strictAnti₀ h1y (by linarith)) (bergG1_pos hlx).le (inv_pos.mpr h1x).le

private lemma tendsto_bergH_nhdsLT_one : Tendsto bergH (𝓝[<] 1) atTop := by
  have h1 : Tendsto (fun u : ℝ ↦ 1 - u) (𝓝[<] 1) (𝓝 0) := by
    have hc : Continuous (fun u : ℝ ↦ 1 - u) := by fun_prop
    simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  have hlog : Tendsto (fun u ↦ -Real.log (1 - u)) (𝓝[<] 1) atTop :=
    Filter.tendsto_neg_atTop_iff.mpr (Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨h1, by filter_upwards [self_mem_nhdsWithin] with u (hu : u < 1)
              exact mem_Ioi.mpr (by linarith)⟩))
  have hG : Tendsto bergG atTop atTop := by
    refine tendsto_atTop_mono' atTop (f₁ := fun s ↦ 1 + s / 2) ?_
      (tendsto_const_nhds.add_atTop (tendsto_id.atTop_div_const two_pos))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    have hsum := Real.sum_le_exp_of_nonneg hs.le 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum; rw [bergG, le_div_iff₀ hs]; linarith
  refine (hG.comp hlog).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with u hu
  exact (bergH_eq_bergG hu).symm

private lemma bergK_le_one {t : ℝ} (ht1 : 1 < t) (ht2 : t ≤ 2) : bergK t ≤ 1 := by
  dsimp [bergK]
  have hnum : 2 * t * Real.log (t - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (Real.log_nonpos (by linarith) (by linarith))
  have hden : 0 < (t - 1) * (Real.log (t - 1) ^ 2 + Real.pi ^ 2) := by positivity
  linarith [div_nonpos_of_nonpos_of_nonneg hnum hden.le]

private lemma hasDerivAt_bergK {t : ℝ} (ht : 1 < t) : HasDerivAt bergK (bergK1 t) t := by
  have ht1 : 0 < t - 1 := by linarith
  have hden : Real.log (t - 1) ^ 2 + Real.pi ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun s ↦ 2 * s * Real.log (s - 1))
      (2 * Real.log (t - 1) + 2 * t * (t - 1)⁻¹) t :=
    (((hasDerivAt_id' t).const_mul 2).mul
      (((hasDerivAt_id' t).sub_const 1).log ht1.ne')).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s ↦ (s - 1) * (Real.log (s - 1) ^ 2 + Real.pi ^ 2))
      ((Real.log (t - 1) ^ 2 + Real.pi ^ 2) + (t - 1) * (2 * Real.log (t - 1) * (t - 1)⁻¹)) t :=
    (((hasDerivAt_id' t).sub_const 1).mul
      ((((hasDerivAt_id' t).sub_const 1).log ht1.ne').pow 2 |>.add_const _)).congr_deriv
      (by simp only [Pi.pow_apply]; ring)
  refine ((h1.div h2 (mul_pos ht1 (by positivity)).ne').const_add 1).congr_deriv ?_
  dsimp [bergK1]; field_simp [ht1.ne', hden]; ring

private lemma bergK1_neg_of_ge_tCut {t : ℝ} (ht : tCut ≤ t) : bergK1 t < 0 := by
  have ht1 : 1 < t := by have := Real.exp_pos 3; dsimp [tCut] at ht; linarith
  have hL : 3 ≤ Real.log (t - 1) := by
    rw [Real.le_log_iff_exp_le (by linarith)]; dsimp [tCut] at ht; linarith
  dsimp [bergK1]
  refine div_neg_of_neg_of_pos ?_ (mul_pos (sq_pos_of_pos (by linarith)) (by positivity))
  rcases le_or_gt Real.pi (Real.log (t - 1)) with hpi | hpi
  · have h1 : Real.pi ^ 2 - Real.log (t - 1) ^ 2 ≤ 0 := by nlinarith [Real.pi_pos]
    have h2 : 0 < Real.log (t - 1) * (Real.log (t - 1) ^ 2 + Real.pi ^ 2) := by positivity
    nlinarith
  · have hexp4 : Real.exp 4 < 55 := by
      have he := Real.exp_one_lt_d9; rw [show (4 : ℝ) = ↑(4 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      calc Real.exp 1 ^ 4 < (2.7182818286 : ℝ) ^ 4 := by gcongr
        _ < 55 := by norm_num
    have ht_lt : t < 56 := by
      have : t - 1 < Real.exp 4 := by
        rw [← Real.exp_log (by linarith : 0 < t - 1)]
        exact Real.exp_lt_exp.mpr (hpi.trans (by linarith [Real.pi_lt_d4]))
      linarith
    have hpi_hi : Real.pi ^ 2 - Real.log (t - 1) ^ 2 < 0.87 := by
      nlinarith [Real.pi_lt_d4, Real.pi_pos]
    have hpi_lo : 9.86 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_d4]
    have hpos : 0 ≤ Real.pi ^ 2 - Real.log (t - 1) ^ 2 := by nlinarith [Real.pi_pos]
    nlinarith

private lemma strictAntiOn_bergK_Ici : StrictAntiOn bergK (Ici tCut) :=
  strictAntiOn_of_deriv_neg (convex_Ici tCut)
    (fun _ ht ↦ (hasDerivAt_bergK (by
      have := Real.exp_pos 3; dsimp [tCut] at ht
      linarith [mem_Ici.mp ht])).continuousAt.continuousWithinAt)
    fun t ht ↦ by
      rw [interior_Ici] at ht; rw [(hasDerivAt_bergK (by
        have := Real.exp_pos 3; dsimp [tCut] at ht; linarith [mem_Ioi.mp ht])).deriv]
      exact bergK1_neg_of_ge_tCut ht.le

private lemma strictAntiOn_bergK1_Icc : StrictAntiOn bergK1 (Icc 2 tCut) := by
  let g : ℝ → ℝ := fun u ↦ bergK1 (1 + Real.exp u)
  let P1 : ℝ → ℝ := fun u ↦ u ^ 4 + 2 * u ^ 3 - 6 * Real.pi ^ 2 * u - Real.pi ^ 4
  let P2 : ℝ → ℝ := fun u ↦ 2 * u ^ 5 + 3 * u ^ 4 + (2 + 4 * Real.pi ^ 2) * u ^ 3 +
    (2 * Real.pi ^ 4 - 6 * Real.pi ^ 2) * u - 3 * Real.pi ^ 4
  have hg_d : ∀ u : ℝ, HasDerivAt g
      (2 * Real.exp (-2 * u) * (P1 u * Real.exp u + P2 u) / (u ^ 2 + Real.pi ^ 2) ^ 3) u := by
    intro u
    let num : ℝ → ℝ := fun x ↦
      2 * ((1 + Real.exp x) * (Real.pi ^ 2 - x ^ 2) - x * (x ^ 2 + Real.pi ^ 2))
    let den : ℝ → ℝ := fun x ↦ Real.exp x ^ 2 * (x ^ 2 + Real.pi ^ 2) ^ 2
    have hd_n : HasDerivAt num (2 * (Real.exp u * (Real.pi ^ 2 - u ^ 2) +
        (1 + Real.exp u) * (-2 * u) - (3 * u ^ 2 + Real.pi ^ 2))) u :=
      ((((Real.hasDerivAt_exp u |>.const_add 1).mul ((hasDerivAt_pow 2 u).const_sub
        (Real.pi ^ 2))).sub ((hasDerivAt_id' u).mul ((hasDerivAt_pow 2 u).add_const
        (Real.pi ^ 2)))).const_mul 2).congr_deriv (by ring)
    have hd_d : HasDerivAt den (2 * Real.exp u ^ 2 * (u ^ 2 + Real.pi ^ 2) ^ 2 +
        Real.exp u ^ 2 * (4 * u * (u ^ 2 + Real.pi ^ 2))) u :=
      (((Real.hasDerivAt_exp u).pow 2).mul (((hasDerivAt_pow 2 u).add_const
        (Real.pi ^ 2)).pow 2)).congr_deriv (by simp only [Pi.pow_apply]; ring)
    rw [show g = fun x ↦ num x / den x by
      ext x; dsimp only [g, bergK1, num, den]; rw [add_sub_cancel_left, Real.log_exp]]
    refine (hd_n.div hd_d (by positivity)).congr_deriv ?_
    have heu : Real.exp u ≠ 0 := Real.exp_ne_zero u
    have hdu : u ^ 2 + Real.pi ^ 2 ≠ 0 := by positivity
    rw [show (-2 : ℝ) * u = -(↑(2 : ℕ) * u) by ring, Real.exp_neg, Real.exp_nat_mul]
    dsimp [P1, P2, num, den]; field_simp [heu, hdu]; ring
  have hg_neg : ∀ u ∈ Ioo 0 3, deriv g u < 0 := fun u hu ↦ by
    rw [(hg_d u).deriv]; refine div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (mul_pos two_pos (Real.exp_pos _)) ?_) (pow_pos (by positivity) 3)
    have hP1 : P1 u < 0 := by
      have hu2 : u ^ 2 ≤ 9 := by nlinarith [hu.1, hu.2]
      have hpi2 : 9 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      dsimp [P1]; nlinarith [hu.1, hu.2, sq_nonneg u, sq_nonneg Real.pi]
    have hS5 := Real.sum_le_exp_of_nonneg hu.1.le 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at hS5
    have hexp_le : P1 u * Real.exp u + P2 u ≤ P1 u * (1 + u + u ^ 2 / 2 + u ^ 3 / 6 +
        u ^ 4 / 24 + u ^ 5 / 120) + P2 u := by nlinarith [hP1]
    let Qpos : ℝ → ℝ := fun x ↦ 3 / 4 * x ^ 5 + 7 / 20 * x ^ 6 + 1 / 4 * x ^ 7 +
      7 / 120 * x ^ 8 + 1 / 120 * x ^ 9
    let Qneg : ℝ → ℝ := fun x ↦ 388 + 18 * x + 107 * x ^ 2 + 11 / 5 * x ^ 3 + 79 / 10 * x ^ 4
    have hpi_lo : 493 / 50 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_d4, Real.pi_pos]
    have hpi_hi : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d4, Real.pi_pos]
    have hpi4_lo : (493 / 50 : ℝ) ^ 2 ≤ Real.pi ^ 4 := by nlinarith [hpi_lo]
    have hpi4_hi : Real.pi ^ 4 ≤ 100 := by nlinarith [hpi_hi]
    have hmul : ∀ (k : ℕ) {a b : ℝ}, a ≤ b → a * u ^ k ≤ b * u ^ k := fun k _ _ h ↦
      mul_le_mul_of_nonneg_right h (pow_nonneg hu.1.le k)
    have hpoly : P1 u * (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120) + P2 u ≤
        Qpos u - Qneg u := by
      have hid : P1 u * (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120) + P2 u =
          -4 * Real.pi ^ 4 + (Real.pi ^ 4 - 12 * Real.pi ^ 2) * u +
          (-Real.pi ^ 4 / 2 - 6 * Real.pi ^ 2) * u ^ 2 +
          (-Real.pi ^ 4 / 6 + Real.pi ^ 2 + 4) * u ^ 3 +
          (-Real.pi ^ 4 / 24 - Real.pi ^ 2 + 6) * u ^ 4 +
          (-Real.pi ^ 4 / 120 - Real.pi ^ 2 / 4 + 4) * u ^ 5 +
          (5 / 6 - Real.pi ^ 2 / 20) * u ^ 6 + 1 / 4 * u ^ 7 + 7 / 120 * u ^ 8 +
          1 / 120 * u ^ 9 := by
        dsimp [P1, P2]; ring
      dsimp [Qpos, Qneg]
      linarith [hmul 1 (by linarith : Real.pi ^ 4 - 12 * Real.pi ^ 2 ≤ -18),
        hmul 2 (by linarith : -Real.pi ^ 4 / 2 - 6 * Real.pi ^ 2 ≤ -107),
        hmul 3 (by linarith : -Real.pi ^ 4 / 6 + Real.pi ^ 2 + 4 ≤ -(11 / 5)),
        hmul 4 (by linarith : -Real.pi ^ 4 / 24 - Real.pi ^ 2 + 6 ≤ -(79 / 10)),
        hmul 5 (by linarith : -Real.pi ^ 4 / 120 - Real.pi ^ 2 / 4 + 4 ≤ 3 / 4),
        hmul 6 (by linarith : 5 / 6 - Real.pi ^ 2 / 20 ≤ 7 / 20)]
    have hmp : MonotoneOn Qpos (Ici 0) := fun a ha b _ hab ↦ by dsimp [Qpos]; gcongr
    have hmn : MonotoneOn Qneg (Ici 0) := fun a ha b _ hab ↦ by dsimp [Qneg]; gcongr
    have hchk : ∀ a b : ℝ, a ≤ u → u ≤ b → 0 ≤ a →
        Qpos b - Qneg a < 0 → Qpos u - Qneg u < 0 :=
      fun a b ha hb ha0 hq ↦ by
        linarith [hmp hu.1.le (ha0.trans (ha.trans hb)) hb, hmn ha0 hu.1.le ha]
    have hQ : Qpos u - Qneg u < 0 := by
      rcases le_or_gt u (21 / 10) with hu1 | hu1
      · exact hchk 0 (21 / 10) hu.1.le hu1 le_rfl (by dsimp [Qpos, Qneg]; norm_num)
      · rcases le_or_gt u (26 / 10) with hu2 | hu2
        · exact hchk (21 / 10) (26 / 10) hu1.le hu2 (by norm_num)
            (by dsimp [Qpos, Qneg]; norm_num)
        · exact hchk (26 / 10) 3 hu2.le hu.2.le (by norm_num)
            (by dsimp [Qpos, Qneg]; norm_num)
    linarith
  have hg_anti := strictAntiOn_of_deriv_neg (convex_Icc 0 3)
    (fun u _ ↦ (hg_d u).continuousAt.continuousWithinAt) fun u hu ↦ by
      rw [interior_Icc] at hu; exact hg_neg u hu
  intro x hx y hy hxy
  have hxl : Real.log (x - 1) ∈ Icc 0 3 := ⟨Real.log_nonneg (by linarith [hx.1]),
    (Real.log_le_iff_le_exp (by linarith [hx.1])).mpr (by dsimp [tCut] at hx; linarith [hx.2])⟩
  have hyl : Real.log (y - 1) ∈ Icc 0 3 := ⟨Real.log_nonneg (by linarith [hy.1]),
    (Real.log_le_iff_le_exp (by linarith [hy.1])).mpr (by dsimp [tCut] at hy; linarith [hy.2])⟩
  simpa [g, Real.exp_log (by linarith [hx.1] : 0 < x - 1),
    Real.exp_log (by linarith [hy.1] : 0 < y - 1)]
    using hg_anti hxl hyl (Real.log_lt_log (by linarith [hx.1]) (by linarith))

private lemma strictConcaveOn_bergK : StrictConcaveOn ℝ (Icc 2 tCut) bergK := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc 2 tCut)
    (fun _ ht ↦ (hasDerivAt_bergK (by linarith [ht.1])).continuousAt.continuousWithinAt) ?_
  rw [interior_Icc]
  exact (strictAntiOn_bergK1_Icc.mono Ioo_subset_Icc_self).congr
    (fun t ht ↦ (hasDerivAt_bergK (by linarith [ht.1])).deriv.symm)

private lemma hasDerivAt_bergSigma {r t : ℝ} (hr0 : 0 < r) (ht1 : 1 < t) (ht2 : t < r⁻¹) :
    HasDerivAt (bergSigma r)
      ((-Real.log (1 - r * t) / (t ^ 2 * (Real.log (t - 1) ^ 2 + Real.pi ^ 2))) *
        bergDiff r t) t := by
  have hrt := one_sub_mul_pos hr0 ht2; have hrt1 : 1 - r * t < 1 := by nlinarith
  have ht1' : 0 < t - 1 := by linarith
  have hlog0 : Real.log (1 - r * t) ≠ 0 := (Real.log_neg hrt hrt1).ne
  have hden : 0 < t * (Real.log (t - 1) ^ 2 + Real.pi ^ 2) := by positivity
  have hd1 : HasDerivAt (fun s ↦ -Real.log (1 - r * s)) (r / (1 - r * t)) t :=
    ((((hasDerivAt_id' t).const_mul r).const_sub 1).log hrt.ne').neg.congr_deriv (by ring)
  have hd2 : HasDerivAt (fun s ↦ s * (Real.log (s - 1) ^ 2 + Real.pi ^ 2))
      ((Real.log (t - 1) ^ 2 + Real.pi ^ 2) + t * (2 * Real.log (t - 1) * (t - 1)⁻¹)) t :=
    ((hasDerivAt_id' t).mul ((((hasDerivAt_id' t).sub_const 1).log ht1'.ne').pow 2 |>.add_const
      _)).congr_deriv (by simp only [Pi.pow_apply]; ring)
  refine ((hd1.div hd2 hden.ne').congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioo_mem_nhds ht1 ht2] with s hs; exact bergSigma_of_Ioo hs.1 hs.2
  · dsimp [bergDiff, bergH, bergK]
    have hL : Real.log (t - 1) ^ 2 + Real.pi ^ 2 ≠ 0 := by positivity
    field_simp [hrt.ne', ht1'.ne', hL, hlog0, (by linarith : t ≠ 0)]; ring

private lemma bergDiff_pos_of_Ioc {r t : ℝ} (hr0 : 0 < r) (ht : t ∈ Ioc 1 2) (htr : t < r⁻¹) :
    0 < bergDiff r t := by
  have hrt : r * t ∈ Ioo 0 1 := ⟨mul_pos hr0 (by linarith [ht.1]),
    (mul_lt_mul_of_pos_left htr hr0).trans_eq (mul_inv_cancel₀ hr0.ne')⟩
  dsimp [bergDiff]; linarith [one_lt_bergH hrt, bergK_le_one ht.1 ht.2]

private lemma strictConvexOn_bergDiff {r : ℝ} (hr0 : 0 < r) :
    StrictConvexOn ℝ (Ico 2 r⁻¹ ∩ Iic tCut) (bergDiff r) := by
  have hconv_H : StrictConvexOn ℝ (Ico 2 r⁻¹) (fun t ↦ bergH (r * t)) := by
    refine ⟨convex_Ico 2 r⁻¹, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
    have hx' : r * x ∈ Ioo 0 1 := ⟨mul_pos hr0 (by linarith [hx.1]),
      (mul_lt_mul_of_pos_left hx.2 hr0).trans_eq (mul_inv_cancel₀ hr0.ne')⟩
    have hy' : r * y ∈ Ioo 0 1 := ⟨mul_pos hr0 (by linarith [hy.1]),
      (mul_lt_mul_of_pos_left hy.2 hr0).trans_eq (mul_inv_cancel₀ hr0.ne')⟩
    simpa [smul_eq_mul, mul_add, mul_left_comm] using
      strictConvexOn_bergH.2 hx' hy' (fun h ↦ hxy (mul_left_cancel₀ hr0.ne' h)) ha hb hab
  exact (hconv_H.subset inter_subset_left ((convex_Ico 2 r⁻¹).inter (convex_Iic tCut))).sub
    (strictConcaveOn_bergK.subset (fun _ ht ↦ ⟨ht.1.1, ht.2⟩)
      ((convex_Ico 2 r⁻¹).inter (convex_Iic tCut)))

private lemma strictMonoOn_bergDiff_Ico {r : ℝ} (hr0 : 0 < r) :
    StrictMonoOn (bergDiff r) (Ico tCut r⁻¹) := fun _ hx _ hy hxy ↦ by
  have ht1 : 1 < tCut := by have := Real.exp_pos 3; dsimp [tCut]; linarith
  have hx' : r * _ ∈ Ioo 0 1 := ⟨mul_pos hr0 (zero_lt_one.trans (ht1.trans_le hx.1)),
    (mul_lt_mul_of_pos_left hx.2 hr0).trans_eq (mul_inv_cancel₀ hr0.ne')⟩
  have hy' : r * _ ∈ Ioo 0 1 := ⟨mul_pos hr0 (zero_lt_one.trans (ht1.trans_le hy.1)),
    (mul_lt_mul_of_pos_left hy.2 hr0).trans_eq (mul_inv_cancel₀ hr0.ne')⟩
  have hH := strictMonoOn_bergH hx' hy' (mul_lt_mul_of_pos_left hxy hr0)
  have hK := strictAntiOn_bergK_Ici hx.1 hy.1 hxy
  dsimp [bergDiff]; linarith

private lemma tendsto_bergDiff_nhdsLT {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (bergDiff r) (𝓝[<] r⁻¹) atTop := by
  have hmul : Tendsto (fun t ↦ r * t) (𝓝[<] r⁻¹) (𝓝[<] 1) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa [mul_inv_cancel₀ hr0.ne'] using (by fun_prop : ContinuousAt (fun t : ℝ ↦ r * t)
        r⁻¹).tendsto.mono_left nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with t (ht : t < r⁻¹); exact
        mem_Iio.mpr ((mul_lt_mul_of_pos_left ht hr0).trans_eq (mul_inv_cancel₀ hr0.ne'))⟩
  have hK_c : Tendsto bergK (𝓝[<] r⁻¹) (𝓝 (bergK r⁻¹)) :=
    (hasDerivAt_bergK ((one_lt_inv₀ hr0).mpr hr1)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact (tendsto_bergH_nhdsLT_one.comp hmul).atTop_add hK_c.neg

private lemma strictConvexOn_between {S : Set ℝ} {f : ℝ → ℝ} (hf : StrictConvexOn ℝ S f)
    {x y z : ℝ} (hx : x ∈ S) (hz : z ∈ S) (hxy : x < y) (hyz : y < z) :
    f y < ((z - y) / (z - x)) * f x + ((y - x) / (z - x)) * f z := by
  have hzx : 0 < z - x := by linarith
  have h := hf.2 hx hz (by linarith : x ≠ z) (div_pos (by linarith : 0 < z - y) hzx)
    (div_pos (by linarith : 0 < y - x) hzx) (by field_simp [hzx.ne']; ring)
  simpa [smul_eq_mul, show (z - y) / (z - x) * x + (y - x) / (z - x) * z = y by
    field_simp [hzx.ne']; ring] using h

private lemma strictConvex_pos_left {S : Set ℝ} {f : ℝ → ℝ} (hf : StrictConvexOn ℝ S f)
    {x y z : ℝ} (hx : x ∈ S) (hz : z ∈ S) (hxy : x < y) (hyz : y < z)
    (hy : 0 ≤ f y) (hz_le : f z ≤ 0) : 0 < f x := by
  have hb := strictConvexOn_between hf hx hz hxy hyz
  have hq : 0 ≤ (y - x) / (z - x) := div_nonneg (by linarith) (by linarith)
  have ht := mul_nonpos_of_nonneg_of_nonpos hq hz_le
  exact pos_of_mul_pos_right (by nlinarith)
    (div_pos (by linarith) (by linarith) : 0 < (z - y) / (z - x)).le

private lemma strictConvex_neg_mid {S : Set ℝ} {f : ℝ → ℝ} (hf : StrictConvexOn ℝ S f)
    {x y z : ℝ} (hx : x ∈ S) (hz : z ∈ S) (hxy : x < y) (hyz : y < z)
    (hx_le : f x ≤ 0) (hz_le : f z ≤ 0) : f y < 0 := by
  have hb := strictConvexOn_between hf hx hz hxy hyz
  have ht1 := mul_nonpos_of_nonneg_of_nonpos
    (div_nonneg (by linarith) (by linarith) : 0 ≤ (z - y) / (z - x)) hx_le
  have ht2 := mul_nonpos_of_nonneg_of_nonpos
    (div_nonneg (by linarith) (by linarith) : 0 ≤ (y - x) / (z - x)) hz_le
  nlinarith

private lemma strictConvex_pos_right {S : Set ℝ} {f : ℝ → ℝ} (hf : StrictConvexOn ℝ S f)
    {x y z : ℝ} (hx : x ∈ S) (hz : z ∈ S) (hxy : x < y) (hyz : y < z)
    (hx_le : f x ≤ 0) (hy : 0 ≤ f y) : 0 < f z := by
  have hb := strictConvexOn_between hf hx hz hxy hyz
  have hq : 0 ≤ (z - y) / (z - x) := div_nonneg (by linarith) (by linarith)
  have ht := mul_nonpos_of_nonneg_of_nonpos hq hx_le
  exact pos_of_mul_pos_right (by nlinarith)
    (div_pos (by linarith) (by linarith) : 0 < (y - x) / (z - x)).le

private lemma strictMonoOn_bergSigma_of {r : ℝ} (hr0 : 0 < r) {s : Set ℝ}
    (hs : Convex ℝ s) (hsub : s ⊆ Ioo 1 r⁻¹) (hpos : ∀ t ∈ interior s, 0 < bergDiff r t) :
    StrictMonoOn (bergSigma r) s :=
  strictMonoOn_of_deriv_pos hs
    (fun _ ht ↦ (hasDerivAt_bergSigma hr0 (hsub ht).1 (hsub ht).2).continuousAt.continuousWithinAt)
    fun t ht ↦ by
      have hm := hsub (interior_subset ht); rw [(hasDerivAt_bergSigma hr0 hm.1 hm.2).deriv]
      exact mul_pos (div_pos (neg_pos.mpr (Real.log_neg (one_sub_mul_pos hr0 hm.2)
        (by nlinarith [hm.1]))) (mul_pos (sq_pos_of_pos (zero_lt_one.trans hm.1)) (by positivity)))
        (hpos t ht)

private lemma strictAntiOn_bergSigma_of {r : ℝ} (hr0 : 0 < r) {s : Set ℝ}
    (hs : Convex ℝ s) (hsub : s ⊆ Ioo 1 r⁻¹) (hneg : ∀ t ∈ interior s, bergDiff r t < 0) :
    StrictAntiOn (bergSigma r) s :=
  strictAntiOn_of_deriv_neg hs
    (fun _ ht ↦ (hasDerivAt_bergSigma hr0 (hsub ht).1 (hsub ht).2).continuousAt.continuousWithinAt)
    fun t ht ↦ by
      have hm := hsub (interior_subset ht); rw [(hasDerivAt_bergSigma hr0 hm.1 hm.2).deriv]
      exact mul_neg_of_pos_of_neg (div_pos (neg_pos.mpr (Real.log_neg (one_sub_mul_pos hr0 hm.2)
        (by nlinarith [hm.1]))) (mul_pos (sq_pos_of_pos (zero_lt_one.trans hm.1)) (by positivity)))
        (hneg t ht)

private lemma bergK_153_50_bounds :
    120660 / 10 ^ 5 < bergK (153 / 50) ∧ bergK (153 / 50) < 120663 / 10 ^ 5 ∧
    9204 / 10 ^ 5 < bergK1 (153 / 50) ∧ bergK1 (153 / 50) < 9207 / 10 ^ 5 := by
  have hlog_eq : Real.log (103 / 50) = Real.log 2 + (-Real.log (1 - 3 / 103)) := by
    rw [show (103 / 50 : ℝ) = 2 / (1 - 3 / 103) by norm_num,
      Real.log_div (by norm_num) (by norm_num)]; ring
  have hnl := neg_log_one_sub_bounds (u := (3 / 103 : ℝ)) (by norm_num) (by norm_num) 3
  norm_num [Finset.sum_range_succ] at hnl
  set L : ℝ := Real.log (103 / 50)
  have hL_lo : 722705 / 10 ^ 6 < L := by linarith [Real.log_two_gt_d9]
  have hL_hi : L < 722706 / 10 ^ 6 := by linarith [Real.log_two_lt_d9]
  have hL2_lo : (722705 / 10 ^ 6 : ℝ) ^ 2 < L ^ 2 := by nlinarith
  have hL2_hi : L ^ 2 < (722706 / 10 ^ 6 : ℝ) ^ 2 := by nlinarith
  have hpi2_lo : 3.1415 ^ 2 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_d4, Real.pi_pos]
  have hpi2_hi : Real.pi ^ 2 < 3.1416 ^ 2 := by nlinarith [Real.pi_lt_d4, Real.pi_pos]
  have hden_pos : 0 < L ^ 2 + Real.pi ^ 2 := by positivity
  have hK_eq : bergK (153 / 50) = 1 + (306 / 103) * (L / (L ^ 2 + Real.pi ^ 2)) := by
    dsimp [bergK]; rw [show (153 / 50 : ℝ) - 1 = 103 / 50 by norm_num,
      show Real.log (103 / 50) = L from rfl]; field_simp; ring
  have hK1_eq : bergK1 (153 / 50) =
      2 * ((153 / 50) * (Real.pi ^ 2 - L ^ 2) - L * (L ^ 2 + Real.pi ^ 2)) /
        ((103 / 50) ^ 2 * (L ^ 2 + Real.pi ^ 2) ^ 2) := by
    dsimp [bergK1]; rw [show (153 / 50 : ℝ) - 1 = 103 / 50 by norm_num,
      show Real.log (103 / 50) = L from rfl]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hq : (722705 / 10 ^ 6 : ℝ) / ((722706 / 10 ^ 6 : ℝ) ^ 2 + 3.1416 ^ 2) <
        L / (L ^ 2 + Real.pi ^ 2) := by rw [div_lt_div_iff₀ (by norm_num) hden_pos]; nlinarith
    rw [hK_eq]; linarith
  · have hq : L / (L ^ 2 + Real.pi ^ 2) <
        (722706 / 10 ^ 6 : ℝ) / ((722705 / 10 ^ 6 : ℝ) ^ 2 + 3.1415 ^ 2) := by
      rw [div_lt_div_iff₀ hden_pos (by norm_num)]; nlinarith
    rw [hK_eq]; linarith
  · rw [hK1_eq, lt_div_iff₀ (mul_pos (by norm_num) (sq_pos_of_pos hden_pos))]
    have : (L ^ 2 + Real.pi ^ 2) ^ 2 < ((722706 / 10 ^ 6 : ℝ) ^ 2 + 3.1416 ^ 2) ^ 2 := by nlinarith
    nlinarith
  · rw [hK1_eq, div_lt_iff₀ (mul_pos (by norm_num) (sq_pos_of_pos hden_pos))]
    have : ((722705 / 10 ^ 6 : ℝ) ^ 2 + 3.1415 ^ 2) ^ 2 < (L ^ 2 + Real.pi ^ 2) ^ 2 := by nlinarith
    nlinarith

private lemma bergDiff_r1_neg : bergDiff (12 / 125) (153 / 50) < 0 := by
  have hnl := neg_log_one_sub_bounds (u := (12 / 125 : ℝ) * (153 / 50))
    (by norm_num) (by norm_num) 4
  norm_num [Finset.sum_range_succ] at hnl
  have hH : bergH ((12 / 125) * (153 / 50)) < 1198 / 1000 := by
    dsimp [bergH]; rw [div_lt_iff₀ (by linarith)]; norm_num; linarith
  dsimp [bergDiff]; linarith [bergK_153_50_bounds.1]

private lemma bergDiff_r2_pos_on :
    ∀ t ∈ Ico 2 (3059 / 30600 : ℝ)⁻¹, 0 < bergDiff (3059 / 30600) t := by
  let r2 : ℝ := 3059 / 30600; let t0 : ℝ := 153 / 50
  have hu_eq : r2 * t0 = 3059 / 10000 := by norm_num [r2, t0]
  have hnl := neg_log_one_sub_bounds (u := (3059 / 10000 : ℝ)) (by norm_num) (by norm_num) 6
  norm_num [Finset.sum_range_succ] at hnl
  set s : ℝ := -Real.log (6941 / 10000)
  have hs_eq : -Real.log (1 - r2 * t0) = s := by rw [hu_eq]; norm_num [s]
  have hs_lo : 365090 / 10 ^ 6 < s := by linarith
  have hs_hi : s < 365142 / 10 ^ 6 := by linarith
  have hH_lo : 120696 / 10 ^ 5 < bergH (r2 * t0) := by
    rw [hu_eq]; dsimp [bergH]; rw [show (1 - 3059 / 10000 : ℝ) = 6941 / 10000 by norm_num,
      lt_div_iff₀ (by linarith : 0 < s)]; norm_num; nlinarith
  have hK := bergK_153_50_bounds
  have hf_lo : 33 / 10 ^ 5 < bergDiff r2 t0 := by dsimp [bergDiff]; linarith [hK.2.1]
  have hu_mem : r2 * t0 ∈ Ioo 0 1 := by rw [hu_eq]; constructor <;> norm_num
  have hd_diff : HasDerivAt (bergDiff r2)
      (r2 * (bergG1 (-Real.log (1 - r2 * t0)) * (1 - r2 * t0)⁻¹) - bergK1 t0) t0 :=
    (((hasDerivAt_bergH hu_mem).comp t0 ((hasDerivAt_id' t0).const_mul r2)).congr_deriv
      (by ring)).sub (hasDerivAt_bergK (by norm_num [t0]))
  have hHp_eq : bergG1 (-Real.log (1 - r2 * t0)) * (1 - r2 * t0)⁻¹ =
      (s - 3059 / 10000) / (s ^ 2 * (6941 / 10000) ^ 2) := by
    rw [deriv_bergH_eq hu_mem, hs_eq, hu_eq]; norm_num
  have hHp_lo : 9214 / 10 ^ 4 < bergG1 (-Real.log (1 - r2 * t0)) * (1 - r2 * t0)⁻¹ := by
    rw [hHp_eq, lt_div_iff₀ (by positivity)]
    have : s ^ 2 < (365142 / 10 ^ 6 : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hHp_hi : bergG1 (-Real.log (1 - r2 * t0)) * (1 - r2 * t0)⁻¹ < 9226 / 10 ^ 4 := by
    rw [hHp_eq, div_lt_iff₀ (by positivity)]
    have : (365090 / 10 ^ 6 : ℝ) ^ 2 < s ^ 2 := by nlinarith
    nlinarith
  set fp := r2 * (bergG1 (-Real.log (1 - r2 * t0)) * (1 - r2 * t0)⁻¹) - bergK1 t0
  have hfp_lo : 0 < fp := by dsimp [fp, r2]; linarith [hK.2.2.2]
  have hfp_hi : fp < 19 / 10 ^ 5 := by dsimp [fp, r2]; linarith [hK.2.2.1]
  have htCut_gt : r2⁻¹ < tCut := by
    have he := Real.exp_one_gt_d9
    have he3 : (2.7 : ℝ) ^ 3 < Real.exp 3 := by
      rw [show (3 : ℝ) = ↑(3 : ℕ) * 1 by norm_num, Real.exp_nat_mul]; gcongr; linarith
    dsimp [tCut, r2]; norm_num at he3 ⊢; linarith
  have hconv : StrictConvexOn ℝ (Ico 2 r2⁻¹) (bergDiff r2) :=
    (strictConvexOn_bergDiff (by norm_num [r2])).subset
      (fun _ ht ↦ ⟨ht, ht.2.le.trans htCut_gt.le⟩) (convex_Ico 2 r2⁻¹)
  have ht0_mem : t0 ∈ Ico 2 r2⁻¹ := by dsimp [t0, r2]; constructor <;> norm_num
  intro t ht
  rcases lt_trichotomy t t0 with hlt | rfl | hgt
  · have hsl := hconv.slope_lt_of_hasDerivAt ht ht0_mem hlt hd_diff
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hlt)] at hsl
    have hlin : (2 - t0) * fp ≤ (t - t0) * fp :=
      mul_le_mul_of_nonneg_right (by linarith [ht.1]) hfp_lo.le
    dsimp [t0] at *; linarith
  · linarith
  · have hsl := hconv.lt_slope_of_hasDerivAt ht0_mem ht hgt hd_diff
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hgt)] at hsl; nlinarith

/-- **Remark 1 (`thm:Rem1`):** there exists a threshold $r_0 \in (0.095, 0.1)$ such that
$\sigma_r$ is strictly increasing on $(1, 1/r)$ for $r \in [r_0, 1)$, while for $r \in (0, r_0)$
there exist $1 < a < b < 1/r$ such that $\sigma_r$ is strictly increasing on $(1, a]$, strictly
decreasing on $[a, b]$, and strictly increasing on $[b, 1/r)$. -/
theorem exists_threshold_bergSigma_monoOn :
    ∃ r₀ ∈ Ioo (0.095 : ℝ) (0.1 : ℝ),
      (∀ r ∈ Ico r₀ 1, StrictMonoOn (bergSigma r) (Ioo 1 r⁻¹)) ∧
      (∀ r ∈ Ioo 0 r₀, ∃ a b : ℝ, 1 < a ∧ a < b ∧ b < r⁻¹ ∧
        StrictMonoOn (bergSigma r) (Ioc 1 a) ∧
        StrictAntiOn (bergSigma r) (Icc a b) ∧
        StrictMonoOn (bergSigma r) (Ico b r⁻¹)) := by
  let S : Set ℝ := {r : ℝ | 0 < r ∧ r < 1 ∧ ∃ t ∈ Ioo 2 r⁻¹, bergDiff r t < 0}
  let r₀ : ℝ := sSup S
  have hS_ne : S.Nonempty := ⟨12 / 125, by norm_num, by norm_num, 153 / 50,
    ⟨by norm_num, by norm_num⟩, bergDiff_r1_neg⟩
  have hS_bdd : BddAbove S := ⟨1, fun _ hr ↦ hr.2.1.le⟩
  have hr₀_lo : (12 / 125 : ℝ) ≤ r₀ := le_csSup hS_bdd
    ⟨by norm_num, by norm_num, 153 / 50, ⟨by norm_num, by norm_num⟩, bergDiff_r1_neg⟩
  have hdown : ∀ ⦃r r' : ℝ⦄, 0 < r → r < r' → r' ∈ S → r ∈ S := by
    intro r r' hr0 hrr' ⟨_, hr'1, t, ht, hneg⟩
    refine ⟨hr0, hrr'.trans hr'1, t, ⟨ht.1, ht.2.trans (inv_strictAnti₀ hr0 hrr')⟩, ?_⟩
    have h1 : r * t ∈ Ioo 0 1 := ⟨mul_pos hr0 (by linarith [ht.1]),
      (mul_lt_mul_of_pos_left (ht.2.trans (inv_strictAnti₀ hr0 hrr')) hr0).trans_eq
        (mul_inv_cancel₀ hr0.ne')⟩
    have h2 : r' * t ∈ Ioo 0 1 := ⟨mul_pos (hr0.trans hrr') (by linarith [ht.1]),
      (mul_lt_mul_of_pos_left ht.2 (hr0.trans hrr')).trans_eq
        (mul_inv_cancel₀ (hr0.trans hrr').ne')⟩
    have hH := strictMonoOn_bergH h1 h2 (mul_lt_mul_of_pos_right hrr' (by linarith [ht.1]))
    dsimp [bergDiff] at hneg ⊢; linarith
  have hr₀_hi : r₀ ≤ 3059 / 30600 := by
    refine csSup_le hS_ne fun r hr ↦ ?_; by_contra! hgt
    obtain ⟨_, _, t, ht, hneg⟩ := hdown (by norm_num) hgt hr
    exact hneg.not_ge (bergDiff_r2_pos_on t ⟨ht.1.le, ht.2⟩).le
  have hr₀_pos : 0 < r₀ := by linarith
  have hr₀_lt1 : r₀ < 1 := by linarith
  have hr₀_not : r₀ ∉ S := by
    intro ⟨_, _, t, ht, hneg⟩
    have hrt : r₀ * t ∈ Ioo 0 1 := ⟨mul_pos hr₀_pos (by linarith [ht.1]),
      (mul_lt_mul_of_pos_left ht.2 hr₀_pos).trans_eq (mul_inv_cancel₀ hr₀_pos.ne')⟩
    have hcont : ContinuousAt (fun r ↦ bergDiff r t) r₀ :=
      ((hasDerivAt_bergH hrt).continuousAt.comp (f := fun r ↦ r * t) (by fun_prop)).sub
        continuousAt_const
    have hev : ∀ᶠ r in 𝓝[>] r₀, r < 1 ∧ t < r⁻¹ ∧ bergDiff r t < 0 :=
      nhdsWithin_le_nhds ((eventually_lt_nhds hr₀_lt1).and
        (((continuousAt_inv₀ hr₀_pos.ne').tendsto.eventually (eventually_gt_nhds ht.2)).and
          (hcont.tendsto.eventually (eventually_lt_nhds hneg))))
    obtain ⟨r, ⟨hr_lt1, htr, hneg'⟩, hgt⟩ := (hev.and self_mem_nhdsWithin).exists
    exact hgt.not_ge (le_csSup hS_bdd ⟨hr₀_pos.trans hgt, hr_lt1, t, ⟨ht.1, htr⟩, hneg'⟩)
  have hdiff_cont : ∀ r : ℝ, 0 < r → ContinuousOn (bergDiff r) (Ioo 1 r⁻¹) := fun r hr0 _ ht ↦ by
    have hrt : r * _ ∈ Ioo 0 1 := ⟨mul_pos hr0 (by linarith [ht.1]),
      (mul_lt_mul_of_pos_left ht.2 hr0).trans_eq (mul_inv_cancel₀ hr0.ne')⟩
    exact (((hasDerivAt_bergH hrt).continuousAt.comp (f := fun t ↦ r * t) (by fun_prop)).sub
      (hasDerivAt_bergK ht.1).continuousAt).continuousWithinAt
  have htCut2 : 2 < tCut := by
    have := Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 3); dsimp [tCut]; linarith
  refine ⟨r₀, ⟨by linarith, by linarith⟩, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · have hr_pos : 0 < r := hr₀_pos.trans_le hr.1
    have hr_not : r ∉ S := fun hS ↦ by
      rcases hr.1.eq_or_lt with rfl | hlt; exacts [hr₀_not hS, hr₀_not (hdown hr₀_pos hlt hS)]
    have hnn : ∀ t ∈ Ioo 1 r⁻¹, 0 ≤ bergDiff r t := fun t ht ↦ by
      rcases le_or_gt t 2 with ht2 | ht2
      · exact (bergDiff_pos_of_Ioc hr_pos ⟨ht.1, ht2⟩ ht.2).le
      · by_contra! hneg; exact hr_not ⟨hr_pos, hr.2, t, ⟨ht2, ht.2⟩, hneg⟩
    have huniq : ∀ t₁ ∈ Ioo 1 r⁻¹, ∀ t₂ ∈ Ioo 1 r⁻¹,
        bergDiff r t₁ = 0 → bergDiff r t₂ = 0 → t₁ = t₂ := by
      intro t₁ ht₁ t₂ ht₂ hz₁ hz₂; by_contra hne
      wlog hlt : t₁ < t₂ generalizing t₁ t₂
      · exact this t₂ ht₂ t₁ ht₁ hz₂ hz₁ (Ne.symm hne)
          (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
      have ht₁2 : 2 < t₁ := by
        by_contra! hle; exact (bergDiff_pos_of_Ioc hr_pos ⟨ht₁.1, hle⟩ ht₁.2).ne' hz₁
      rcases le_or_gt tCut t₁ with h1 | h1
      · exact (strictMonoOn_bergDiff_Ico hr_pos ⟨h1, ht₁.2⟩ ⟨h1.trans hlt.le, ht₂.2⟩ hlt).ne
          (hz₁.trans hz₂.symm)
      · rcases le_or_gt t₂ tCut with h2 | h2
        · let m := (t₁ + t₂) / 2
          have hm := strictConvex_neg_mid (strictConvexOn_bergDiff hr_pos)
            ⟨⟨ht₁2.le, ht₁.2⟩, h1.le⟩ ⟨⟨(ht₁2.trans hlt).le, ht₂.2⟩, h2⟩
            (by dsimp [m]; linarith : t₁ < m) (by dsimp [m]; linarith : m < t₂) hz₁.le hz₂.le
          exact hm.not_ge (hnn m ⟨ht₁.1.trans (by dsimp [m]; linarith),
            (by dsimp [m]; linarith : m < t₂).trans ht₂.2⟩)
        · have htCut_mem : tCut ∈ Ioo 1 r⁻¹ := ⟨by linarith, h2.trans ht₂.2⟩
          have := strictMonoOn_bergDiff_Ico hr_pos ⟨le_rfl, htCut_mem.2⟩ ⟨h2.le, ht₂.2⟩ h2
          linarith [hnn tCut htCut_mem]
    have hmono : MonotoneOn (bergSigma r) (Ioo 1 r⁻¹) :=
      monotoneOn_of_deriv_nonneg (convex_Ioo 1 r⁻¹)
      (fun _ ht ↦ (hasDerivAt_bergSigma hr_pos ht.1 ht.2).continuousAt.continuousWithinAt)
      (fun _ ht ↦ (hasDerivAt_bergSigma hr_pos (interior_subset ht).1
        (interior_subset ht).2).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [interior_Ioo] at ht; rw [(hasDerivAt_bergSigma hr_pos ht.1 ht.2).deriv]
        exact mul_nonneg (div_nonneg (neg_nonneg.mpr (Real.log_nonpos (one_sub_mul_pos hr_pos
          ht.2).le (by nlinarith [ht.1]))) (by positivity)) (hnn t ht)
    intro x hx y hy hxy; refine lt_of_le_of_ne (hmono hx hy hxy.le) fun heq ↦ ?_
    have hz_at : ∀ t ∈ Ioo x y, bergDiff r t = 0 := fun t ht ↦ by
      have hconst : bergSigma r =ᶠ[𝓝 t] fun _ ↦ bergSigma r x := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        exact le_antisymm (heq ▸ hmono ⟨hx.1.trans hs.1, hs.2.trans hy.2⟩ hy hs.2.le)
          (hmono hx ⟨hx.1.trans hs.1, hs.2.trans hy.2⟩ hs.1.le)
      have hd := ((hasDerivAt_const t (bergSigma r x)).congr_of_eventuallyEq hconst).unique
        (hasDerivAt_bergSigma hr_pos (hx.1.trans ht.1) (ht.2.trans hy.2))
      have hpref : -Real.log (1 - r * t) / (t ^ 2 * (Real.log (t - 1) ^ 2 + Real.pi ^ 2)) ≠ 0 := by
        refine div_ne_zero (neg_ne_zero.mpr (Real.log_neg (one_sub_mul_pos hr_pos
          (ht.2.trans hy.2)) (by nlinarith [hx.1.trans ht.1])).ne)
          (mul_ne_zero (pow_ne_zero 2 (by linarith [hx.1.trans ht.1])) (by positivity))
      exact (mul_eq_zero.mp hd.symm).resolve_left hpref
    have h1 := hz_at ((2 * x + y) / 3) ⟨by linarith, by linarith⟩
    have h2 := hz_at ((x + 2 * y) / 3) ⟨by linarith, by linarith⟩
    linarith [huniq _ ⟨hx.1.trans (by linarith), (by linarith : (2 * x + y) / 3 < y).trans hy.2⟩
      _ ⟨hx.1.trans (by linarith), (by linarith : (x + 2 * y) / 3 < y).trans hy.2⟩ h1 h2]
  · have hr_lt1 : r < 1 := hr.2.trans hr₀_lt1
    obtain ⟨r', hr'S, hrr'⟩ := exists_lt_of_lt_csSup hS_ne hr.2
    obtain ⟨_, _, t₀, ht₀, ht₀_neg⟩ := hdown hr.1 hrr' hr'S
    let tStar : ℝ := min t₀ tCut
    have htStar_2 : 2 < tStar := lt_min ht₀.1 htCut2
    have htStar_inv : tStar < r⁻¹ := (min_le_left _ _).trans_lt ht₀.2
    have htStar_cut : tStar ≤ tCut := min_le_right _ _
    have htStar_neg : bergDiff r tStar < 0 := by
      dsimp [tStar]; rcases le_or_gt t₀ tCut with h | h
      · rwa [min_eq_left h]
      · rw [min_eq_right h.le]
        exact (strictMonoOn_bergDiff_Ico hr.1 ⟨le_rfl, h.trans ht₀.2⟩ ⟨h.le, ht₀.2⟩ h).trans ht₀_neg
    have hev_hi : ∀ᶠ t in 𝓝[<] r⁻¹, tStar < t ∧ t < r⁻¹ ∧ 0 < bergDiff r t :=
      ((eventually_gt_nhds htStar_inv).filter_mono nhdsWithin_le_nhds).and
        ((eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun _ h ↦ h)).and
          ((tendsto_bergDiff_nhdsLT hr.1 hr_lt1).eventually (eventually_gt_atTop (0 : ℝ))))
    obtain ⟨tHi, htHi1, htHi2, htHi_pos⟩ := hev_hi.exists
    have h2_pos : 0 < bergDiff r 2 := bergDiff_pos_of_Ioc hr.1 ⟨one_lt_two, le_rfl⟩ (by linarith)
    obtain ⟨a, ha, ha0⟩ := intermediate_value_Ioo' htStar_2.le
      ((hdiff_cont r hr.1).mono fun _ ht ↦ ⟨by linarith [ht.1], ht.2.trans_lt htStar_inv⟩)
      ⟨htStar_neg, h2_pos⟩
    obtain ⟨b, hb, hb0⟩ := intermediate_value_Ioo htHi1.le
      ((hdiff_cont r hr.1).mono fun _ ht ↦ ⟨by linarith [ht.1], ht.2.trans_lt htHi2⟩)
      ⟨htStar_neg, htHi_pos⟩
    have hconv := strictConvexOn_bergDiff hr.1
    have hmem : ∀ {t : ℝ}, 2 ≤ t → t < r⁻¹ → t ≤ tCut → t ∈ Ico 2 r⁻¹ ∩ Iic tCut :=
      fun h1 h2 h3 ↦ ⟨⟨h1, h2⟩, h3⟩
    have hmStar := hmem htStar_2.le htStar_inv htStar_cut
    refine ⟨a, b, by linarith [ha.1], ha.2.trans hb.1, hb.2.trans htHi2, ?_, ?_, ?_⟩
    · refine strictMonoOn_bergSigma_of hr.1 (convex_Ioc 1 a)
        (fun _ ht ↦ ⟨ht.1, ht.2.trans_lt (ha.2.trans (hb.1.trans (hb.2.trans htHi2)))⟩)
        fun t ht ↦ ?_
      rw [interior_Ioc] at ht
      rcases le_or_gt t 2 with ht2 | ht2
      · exact bergDiff_pos_of_Ioc hr.1 ⟨ht.1, ht2⟩ (ht.2.trans (ha.2.trans htStar_inv))
      · exact strictConvex_pos_left hconv (hmem ht2.le (ht.2.trans (ha.2.trans htStar_inv))
          (ht.2.le.trans (ha.2.le.trans htStar_cut))) hmStar ht.2 ha.2 ha0.ge htStar_neg.le
    · refine strictAntiOn_bergSigma_of hr.1 (convex_Icc a b)
        (fun _ ht ↦ ⟨by linarith [ha.1, ht.1], ht.2.trans_lt (hb.2.trans htHi2)⟩) fun t ht ↦ ?_
      rw [interior_Icc] at ht
      rcases lt_trichotomy t tStar with hlt | rfl | hgt
      · exact strictConvex_neg_mid hconv (hmem ha.1.le (ha.2.trans htStar_inv)
          (ha.2.le.trans htStar_cut)) hmStar ht.1 hlt ha0.le htStar_neg.le
      · exact htStar_neg
      · rcases le_or_gt b tCut with hbcut | hbcut
        · exact strictConvex_neg_mid hconv hmStar (hmem (htStar_2.trans hb.1).le
            (hb.2.trans htHi2) hbcut) hgt ht.2 htStar_neg.le hb0.le
        · rcases le_or_gt tCut t with htcut | htcut
          · exact (strictMonoOn_bergDiff_Ico hr.1 ⟨htcut, ht.2.trans (hb.2.trans htHi2)⟩
              ⟨hbcut.le, hb.2.trans htHi2⟩ ht.2).trans_eq hb0
          · have hcut : bergDiff r tCut < 0 := hb0 ▸ strictMonoOn_bergDiff_Ico hr.1
              ⟨le_rfl, hbcut.trans (hb.2.trans htHi2)⟩ ⟨hbcut.le, hb.2.trans htHi2⟩ hbcut
            exact strictConvex_neg_mid hconv hmStar (hmem htCut2.le
              (hbcut.trans (hb.2.trans htHi2)) le_rfl) hgt htcut htStar_neg.le hcut.le
    · refine strictMonoOn_bergSigma_of hr.1 (convex_Ico b r⁻¹)
        (fun _ ht ↦ ⟨by linarith [ha.1, ha.2, hb.1, ht.1], ht.2⟩) fun t ht ↦ ?_
      rw [interior_Ico] at ht
      rcases le_or_gt tCut b with hbcut | hbcut
      · exact hb0.symm.trans_lt (strictMonoOn_bergDiff_Ico hr.1 ⟨hbcut, hb.2.trans htHi2⟩
          ⟨hbcut.trans ht.1.le, ht.2⟩ ht.1)
      · rcases le_or_gt t tCut with htcut | htcut
        · exact strictConvex_pos_right hconv hmStar (hmem (htStar_2.trans (hb.1.trans ht.1)).le
            ht.2 htcut) hb.1 ht.1 htStar_neg.le hb0.ge
        · have hcut := strictConvex_pos_right hconv hmStar (hmem htCut2.le (htcut.trans ht.2)
            le_rfl) hb.1 hbcut htStar_neg.le hb0.ge
          exact hcut.trans_le ((strictMonoOn_bergDiff_Ico hr.1).monotoneOn
            ⟨le_rfl, htcut.trans ht.2⟩ ⟨htcut.le, ht.2⟩ htcut.le)

end Papers.arxiv_2402_08378
end
end
