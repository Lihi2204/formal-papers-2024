module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Glenn Bruda, "An alternative proof of the
   Puiseux representation of the exponential integral", arXiv:2409.02949 (v1),
   https://arxiv.org/abs/2409.02949v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_02949.Defs
public import Papers.arxiv_2409_02949.Series

import PaperLib.Analysis.SpecialFunctions.Polygamma
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Alternative Proof of the Puiseux Representation of the Exponential Integral

This module formalizes Lemma 2, Theorem 1, and the Section 1 identities of Glenn Bruda's
*"An alternative proof of the Puiseux representation of the exponential integral"*
(`arXiv:2409.02949v1`):

- The elementary integral formula $\int_0^1 \frac{1 - e^{-t} - e^{-1/t}}{t}\,dt = \gamma$ and
  its algebraic rearrangement
  $\gamma = \int_0^1 \frac{1 - e^{-t}}{t}\,dt + \mathrm{Ei}(-1)$.
- Lemma 2: $\int_0^1 \frac{1 - e^{1-t}}{1-t}\,dt = \gamma - \mathrm{Ei}(1)$.
- Dominated-convergence series–integral interchange:
  $e \sum_{n=0}^\infty \frac{(-1)^n H_n}{n!} = \gamma - \mathrm{Ei}(1)$.
- Theorem 1: the Puiseux representation
  $\mathrm{Ei}(x) = \gamma + \log|x| + \sum_{n=0}^\infty \frac{x^{n+1}}{(n+1)(n+1)!}$ for all
  $x \in \mathbb{R}^\times$, together with the Section 1 identities for $\mathrm{Ei}(1)$,
  $\mathrm{Ei}(x) - \mathrm{Ei}(1)$, and $\mathrm{li}(x) = \mathrm{Ei}(\log x)$.

## Main declarations

- `Papers.arxiv_2409_02949.integral_one_sub_exp_neg_sub_exp_neg_inv_div`:
  $\int_0^1 \frac{1 - e^{-t} - e^{-1/t}}{t}\,dt = \gamma$.
- `Papers.arxiv_2409_02949.eulerMascheroniConstant_eq_integral_add_ei_neg_one`:
  $\gamma = \int_0^1 \frac{1 - e^{-t}}{t}\,dt + \mathrm{Ei}(-1)$.
- `Papers.arxiv_2409_02949.integral_one_sub_exp_one_sub_div` (Lemma 2):
  $\int_0^1 \frac{1 - e^{1-t}}{1-t}\,dt = \gamma - \mathrm{Ei}(1)$.
- `Papers.arxiv_2409_02949.exp_mul_tsum_harmonicNum_one_eq`:
  $e \sum_{n=0}^\infty \frac{(-1)^n H_n}{n!} = \gamma - \mathrm{Ei}(1)$.
- `Papers.arxiv_2409_02949.ei_puiseux_representation` (Theorem 1):
  $\mathrm{Ei}(x) = \gamma + \log|x| + \sum_{n=0}^\infty \frac{x^{n+1}}{(n+1)(n+1)!}$ for all
  $x \ne 0$.
- `Papers.arxiv_2409_02949.ei_one`, `Papers.arxiv_2409_02949.ei_sub_ei_one_eq_integral`,
  `Papers.arxiv_2409_02949.pvLogIntegral_eq_ei_log`: Section 1 identities.

## Source correspondence

- `main.tex` (Section 1 identities, lines 120–139):
  `ei_sub_ei_one_eq_integral`, `ei_one`, `pvLogIntegral_eq_ei_log`.
- `main.tex` (Euler–Mascheroni integral, lines 177–179 & 219–222):
  `integral_one_sub_exp_neg_sub_exp_neg_inv_div`,
  `eulerMascheroniConstant_eq_integral_add_ei_neg_one`.
- `main.tex` (Lemma 2, lines 210–240):
  `integral_one_sub_exp_one_sub_div`.
- `main.tex` (Theorem 1, lines 242–283):
  `ei_sub_ei_one_eq_series`, `exp_mul_tsum_harmonicNum_one_eq`, `ei_puiseux_representation`.

## Formalization Notes

None in this module (Theorem 1 invokes the repaired Lemma 1 from
`Papers/arxiv_2409_02949/Series.lean` on the entire exponential function; see
`README.md#formalization-notes`).
-/

open Filter MeasureTheory Set Topology

@[expose] public section

namespace Papers.arxiv_2409_02949

/-! ### Helper Lemmas on Limits, Interval Splits, and Exponential Series -/

private lemma tendsto_intervalIntegral_left_nhdsGT_zero {f : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hint : IntervalIntegrable f volume 0 b) :
    Tendsto (fun δ : ℝ ↦ ∫ t in δ..b, f t) (𝓝[>] 0) (𝓝 (∫ t in (0 : ℝ)..b, f t)) := by
  have hIcc : IntegrableOn f (uIcc 0 b) volume := by
    rw [uIcc_of_le hb.le]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mp hint).congr_set_ae
      Ioc_ae_eq_Icc.symm
  have hcont := intervalIntegral.continuousOn_primitive_interval_left hIcc
  have hsub : Ioo 0 b ⊆ uIcc 0 b := by rw [uIcc_of_le hb.le]; exact Ioo_subset_Icc_self
  have h1 := (hcont 0 left_mem_uIcc).mono_left (nhdsWithin_mono 0 hsub)
  exact h1.mono_left (nhdsWithin_le_iff.mpr (Ioo_mem_nhdsGT hb))

private lemma hasSum_exp_series (x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

private lemma iteratedDeriv_exp_apply (n : ℕ) (t : ℝ) :
    iteratedDeriv n Real.exp t = Real.exp t := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv n Real.exp = Real.exp := funext ih
    rw [hfun]
    exact (Real.hasDerivAt_exp t).deriv

/-! ### Euler–Mascheroni Integral Identity -/

private lemma integrableOn_one_sub_exp_neg_div_Ioc :
    IntegrableOn (fun t : ℝ ↦ (1 - Real.exp (-t)) / t) (Ioc 0 1) := by
  refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hle1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
  have hge : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  rw [Real.norm_of_nonneg (div_nonneg (by linarith) ht.1.le), div_le_one ht.1]
  linarith

private lemma integrableOn_exp_neg_inv_div_Ioc :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-1 / t) / t) (Ioc 0 1) := by
  refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hnonneg : 0 ≤ Real.exp (-1 / t) / t := div_nonneg (Real.exp_nonneg _) ht.1.le
  rw [Real.norm_of_nonneg hnonneg, div_le_one ht.1]
  have hexp : 1 / t ≤ Real.exp (1 / t) := by linarith [Real.add_one_le_exp (1 / t)]
  have hinv : Real.exp (-1 / t) = (Real.exp (1 / t))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  rw [hinv]
  have ht_pos : 0 < 1 / t := one_div_pos.mpr ht.1
  calc (Real.exp (1 / t))⁻¹ ≤ (1 / t)⁻¹ := inv_anti₀ ht_pos hexp
    _ = t := by rw [one_div, inv_inv]

private lemma integral_exp_neg_inv_div_eq_neg_ei_neg_one :
    (∫ t in (0 : ℝ)..1, Real.exp (-1 / t) / t) = -ei (-1) := by
  have hint : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-1 / t) / t) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      integrableOn_exp_neg_inv_div_Ioc
  have hlim1 := tendsto_intervalIntegral_left_nhdsGT_zero zero_lt_one hint
  have hE1_lim : Tendsto (fun δ : ℝ ↦ Real.expIntegralE1 1 - Real.expIntegralE1 (1 / δ))
      (𝓝[>] 0) (𝓝 (Real.expIntegralE1 1)) := by
    have hinv_top : Tendsto (fun δ : ℝ ↦ 1 / δ) (𝓝[>] 0) atTop := by
      simpa [one_div] using tendsto_inv_nhdsGT_zero
    have hE1_zero : Tendsto (fun δ : ℝ ↦ Real.expIntegralE1 (1 / δ)) (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp hinv_top) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
        exact (Real.expIntegralE1_pos (one_div_pos.mpr hδ)).le
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
        have h1δ : 1 ≤ 1 / δ := one_le_one_div hδ.1 hδ.2.le
        have hle := Real.expIntegralE1_le_exp_neg_div (one_div_pos.mpr hδ.1)
        exact hle.trans (div_le_self (Real.exp_nonneg _) h1δ)
    simpa using (tendsto_const_nhds (x := Real.expIntegralE1 1)).sub hE1_zero
  have hlim2 : Tendsto (fun δ : ℝ ↦ ∫ t in δ..1, Real.exp (-1 / t) / t)
      (𝓝[>] 0) (𝓝 (Real.expIntegralE1 1)) := by
    refine hE1_lim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
    have hderiv : ∀ t ∈ uIcc δ 1,
        HasDerivAt (fun u : ℝ ↦ Real.expIntegralE1 (1 / u)) (Real.exp (-1 / t) / t) t := by
      intro t ht
      rw [uIcc_of_le hδ.2.le] at ht
      have ht0 : 0 < t := hδ.1.trans_le ht.1
      have h1t : 0 < 1 / t := one_div_pos.mpr ht0
      have hd_inv : HasDerivAt (fun u : ℝ ↦ 1 / u) (-(1 / t ^ 2)) t := by
        simpa [one_div] using (hasDerivAt_inv ht0.ne')
      have hd := (Real.hasDerivAt_expIntegralE1 h1t).comp t hd_inv
      refine hd.congr_deriv ?_
      have hneg : -(1 / t) = -1 / t := by ring
      rw [hneg]
      field_simp [ht0.ne']
    have hint_δ1 : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-1 / t) / t) volume δ 1 :=
      hint.mono_set (by
        rw [uIcc_of_le hδ.2.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left hδ.1.le)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_δ1
    simpa [div_one] using hftc.symm
  have heq := tendsto_nhds_unique hlim1 hlim2
  have hei1 : ei (-1) = -Real.expIntegralE1 1 := by
    simpa using ei_eq_neg_expIntegralE1_neg (by norm_num : (-1 : ℝ) < 0)
  linarith

private lemma hasDerivAt_one_sub_exp_neg (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-u)) (Real.exp (-t)) t := by
  simpa using ((hasDerivAt_neg t).exp).const_sub (1 : ℝ)

private lemma eulerMascheroniConstant_eq_integral_sub_e1 :
    Real.eulerMascheroniConstant =
      (∫ t in (0 : ℝ)..1, (1 - Real.exp (-t)) / t) - Real.expIntegralE1 1 := by
  let K : ℝ → ℝ := fun t ↦ (1 / (1 - Real.exp (-t)) - 1 / t) * Real.exp (-t)
  have hK_Ioi : IntegrableOn K (Ioi 0) := Real.integrableOn_euler_kernel_Ioi
  have hK_Ioc : IntegrableOn K (Ioc 0 1) := hK_Ioi.mono_set Ioc_subset_Ioi_self
  have hK_Ioi1 : IntegrableOn K (Ioi 1) := hK_Ioi.mono_set (Ioi_subset_Ioi zero_le_one)
  have hK_split : Real.eulerMascheroniConstant =
      (∫ t in Ioc (0 : ℝ) 1, K t) + ∫ t in Ioi (1 : ℝ), K t := by
    rw [Real.eulerMascheroniConstant_eq_integral, ← Ioc_union_Ioi_eq_Ioi zero_le_one,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hK_Ioc hK_Ioi1]
  have hpart1 : ∫ t in Ioc (0 : ℝ) 1, (K t - (1 - Real.exp (-t)) / t) =
      Real.log (1 - Real.exp (-1)) := by
    have hint : IntervalIntegrable (fun t : ℝ ↦ K t - (1 - Real.exp (-t)) / t) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
        (hK_Ioc.sub integrableOn_one_sub_exp_neg_div_Ioc)
    have hlim1 := tendsto_intervalIntegral_left_nhdsGT_zero zero_lt_one hint
    have hlim2 : Tendsto (fun δ : ℝ ↦ ∫ t in δ..1, (K t - (1 - Real.exp (-t)) / t)) (𝓝[>] 0)
        (𝓝 (Real.log (1 - Real.exp (-1)))) := by
      have hratio : Tendsto (fun δ : ℝ ↦ (1 - Real.exp (-δ)) / δ) (𝓝[>] 0) (𝓝 1) := by
        have hd : HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-u)) 1 0 := by
          simpa using hasDerivAt_one_sub_exp_neg 0
        have hsl : Tendsto (fun t : ℝ ↦ t⁻¹ * (1 - Real.exp (-t))) (𝓝[>] 0) (𝓝 1) := by
          simpa [slope_def_field] using hd.tendsto_slope_zero_right
        exact hsl.congr fun t ↦ by ring
      have hlog0 : Tendsto (fun δ : ℝ ↦ Real.log ((1 - Real.exp (-δ)) / δ)) (𝓝[>] 0) (𝓝 0) := by
        have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
        rw [Real.log_one] at h
        exact h
      have hsub := (tendsto_const_nhds (x := Real.log (1 - Real.exp (-1)))).sub hlog0
      rw [sub_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
      have hderiv : ∀ t ∈ uIcc δ 1,
          HasDerivAt (fun u : ℝ ↦ Real.log ((1 - Real.exp (-u)) / u))
            (K t - (1 - Real.exp (-t)) / t) t := by
        intro t ht
        rw [uIcc_of_le hδ.2.le] at ht
        have ht0 : 0 < t := hδ.1.trans_le ht.1
        have h1me : 0 < 1 - Real.exp (-t) :=
          sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht0))
        have hd_div := (hasDerivAt_one_sub_exp_neg t).div (hasDerivAt_id t) ht0.ne'
        refine (hd_div.log (div_pos h1me ht0).ne').congr_deriv ?_
        dsimp [K]; field_simp [ht0.ne', h1me.ne']; ring
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hint.mono_set (by
          rw [uIcc_of_le hδ.2.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left hδ.1.le))
      simpa using hftc.symm
    have heq := tendsto_nhds_unique hlim1 hlim2
    rwa [intervalIntegral.integral_of_le zero_le_one] at heq
  have hpart2 : ∫ t in Ioi (1 : ℝ), (K t + Real.exp (-t) / t) = -Real.log (1 - Real.exp (-1)) := by
    have hint_Ioi : IntegrableOn (fun t : ℝ ↦ K t + Real.exp (-t) / t) (Ioi 1) :=
      hK_Ioi1.add (Real.integrableOn_exp_neg_div_Ioi zero_lt_one)
    have hlim1 := intervalIntegral_tendsto_integral_Ioi (1 : ℝ) hint_Ioi tendsto_id
    have hlim2 : Tendsto (fun R : ℝ ↦ ∫ t in (1 : ℝ)..R, (K t + Real.exp (-t) / t)) atTop
        (𝓝 (-Real.log (1 - Real.exp (-1)))) := by
      have hexp0 : Tendsto (fun R : ℝ ↦ 1 - Real.exp (-R)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub Real.tendsto_exp_neg_atTop_nhds_zero
      have hlogR : Tendsto (fun R : ℝ ↦ Real.log (1 - Real.exp (-R)) - Real.log (1 - Real.exp (-1)))
          atTop (𝓝 (-Real.log (1 - Real.exp (-1)))) := by
        have h := ((Real.continuousAt_log one_ne_zero).tendsto.comp hexp0).sub
          (tendsto_const_nhds (x := Real.log (1 - Real.exp (-1))))
        rw [Real.log_one, zero_sub] at h
        exact h
      refine hlogR.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      have hderiv : ∀ t ∈ uIcc (1 : ℝ) R,
          HasDerivAt (fun u : ℝ ↦ Real.log (1 - Real.exp (-u))) (K t + Real.exp (-t) / t) t := by
        intro t ht
        rw [uIcc_of_le hR] at ht
        have ht0 : 0 < t := zero_lt_one.trans_le ht.1
        have h1me : 0 < 1 - Real.exp (-t) :=
          sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht0))
        refine ((hasDerivAt_one_sub_exp_neg t).log h1me.ne').congr_deriv ?_
        dsimp [K]; field_simp [ht0.ne', h1me.ne']; ring
      have hint_1R : IntervalIntegrable (fun t : ℝ ↦ K t + Real.exp (-t) / t) volume 1 R :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr
          (hint_Ioi.mono_set Ioc_subset_Ioi_self)
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_1R).symm
    exact tendsto_nhds_unique hlim1 hlim2
  rw [integral_sub hK_Ioc integrableOn_one_sub_exp_neg_div_Ioc] at hpart1
  rw [integral_add hK_Ioi1 (Real.integrableOn_exp_neg_div_Ioi zero_lt_one),
    ← Real.expIntegralE1_apply] at hpart2
  rw [intervalIntegral.integral_of_le zero_le_one]
  linarith

/-- Algebraic rearrangement of the Euler–Mascheroni integral (`\label{EMalgebra}`, `main.tex`,
lines 219–222):
$\gamma = \int_0^1 \frac{1 - e^{-t}}{t}\,dt + \mathrm{Ei}(-1)$. -/
theorem eulerMascheroniConstant_eq_integral_add_ei_neg_one :
    Real.eulerMascheroniConstant =
      (∫ t in (0 : ℝ)..1, (1 - Real.exp (-t)) / t) + ei (-1) := by
  have hei1 : ei (-1) = -Real.expIntegralE1 1 := by
    simpa using ei_eq_neg_expIntegralE1_neg (by norm_num : (-1 : ℝ) < 0)
  linarith [eulerMascheroniConstant_eq_integral_sub_e1]

/-- Elementary integral representation of the Euler–Mascheroni constant (`\label{integralformula}`,
`main.tex`, line 178):
$\int_0^1 \frac{1 - e^{-t} - e^{-1/t}}{t}\,dt = \gamma$. -/
theorem integral_one_sub_exp_neg_sub_exp_neg_inv_div :
    (∫ t in (0 : ℝ)..1, (1 - Real.exp (-t) - Real.exp (-1 / t)) / t) =
      Real.eulerMascheroniConstant := by
  have hcongr : (∫ t in (0 : ℝ)..1, (1 - Real.exp (-t) - Real.exp (-1 / t)) / t) =
      ∫ t in (0 : ℝ)..1, ((1 - Real.exp (-t)) / t - Real.exp (-1 / t) / t) :=
    intervalIntegral.integral_congr fun t _ ↦ sub_div (1 - Real.exp (-t)) (Real.exp (-1 / t)) t
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ (1 - Real.exp (-t)) / t) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      integrableOn_one_sub_exp_neg_div_Ioc
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-1 / t) / t) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      integrableOn_exp_neg_inv_div_Ioc
  rw [hcongr, intervalIntegral.integral_sub hint1 hint2,
    integral_exp_neg_inv_div_eq_neg_ei_neg_one, eulerMascheroniConstant_eq_integral_add_ei_neg_one]
  ring

/-! ### Lemma 2 -/

private lemma integrableOn_one_sub_exp_div_Ioc :
    IntegrableOn (fun t : ℝ ↦ (1 - Real.exp t) / t) (Ioc 0 1) := by
  refine (integrableOn_const (C := Real.exp 1) (hs := measure_Ioc_lt_top.ne)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hle1 : 1 ≤ Real.exp t := Real.one_le_exp ht.1.le
  have hnonpos : (1 - Real.exp t) / t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) ht.1.le
  rw [Real.norm_of_nonpos hnonpos, ← neg_div, neg_sub, div_le_iff₀ ht.1]
  have hftc : Real.exp t - 1 = ∫ s in (0 : ℝ)..t, Real.exp s := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := Real.exp) (fun s _ ↦ Real.hasDerivAt_exp s) (Real.continuous_exp.intervalIntegrable 0 t)
    simp only [Real.exp_zero] at h
    exact h.symm
  have hbound : ∫ s in (0 : ℝ)..t, Real.exp s ≤ Real.exp 1 * t := by
    have hmono := intervalIntegral.integral_mono_on ht.1.le
      (Real.continuous_exp.intervalIntegrable 0 t) (intervalIntegrable_const (μ := volume))
      fun s hs ↦ Real.exp_le_exp.mpr (hs.2.trans ht.2)
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    linarith [mul_comm t (Real.exp 1)]
  linarith

private lemma integral_one_sub_exp_div_eq :
    (∫ t in (0 : ℝ)..1, (1 - Real.exp t) / t) = Real.eulerMascheroniConstant - ei 1 := by
  have hint_neg : IntervalIntegrable (fun t : ℝ ↦ (1 - Real.exp (-t)) / t) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      integrableOn_one_sub_exp_neg_div_Ioc
  have hint_pos : IntervalIntegrable (fun t : ℝ ↦ (1 - Real.exp t) / t) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      integrableOn_one_sub_exp_div_Ioc
  have hdiff_int :
      IntervalIntegrable (fun t : ℝ ↦ (Real.exp t - Real.exp (-t)) / t) volume 0 1 := by
    have hcongr : (fun t : ℝ ↦ (1 - Real.exp (-t)) / t - (1 - Real.exp t) / t) =
        fun t : ℝ ↦ (Real.exp t - Real.exp (-t)) / t := by ext t; ring
    rw [← hcongr]
    exact hint_neg.sub hint_pos
  have hsub_eq :
      Real.eulerMascheroniConstant - ∫ t in (0 : ℝ)..1, (1 - Real.exp t) / t =
        (∫ t in (0 : ℝ)..1, (Real.exp t - Real.exp (-t)) / t) + ei (-1) := by
    rw [eulerMascheroniConstant_eq_integral_add_ei_neg_one]
    have h1 : (∫ t in (0 : ℝ)..1, (1 - Real.exp (-t)) / t) -
        ∫ t in (0 : ℝ)..1, (1 - Real.exp t) / t =
        ∫ t in (0 : ℝ)..1, ((1 - Real.exp (-t)) / t - (1 - Real.exp t) / t) :=
      (intervalIntegral.integral_sub hint_neg hint_pos).symm
    have h2 : (∫ t in (0 : ℝ)..1, ((1 - Real.exp (-t)) / t - (1 - Real.exp t) / t)) =
        ∫ t in (0 : ℝ)..1, (Real.exp t - Real.exp (-t)) / t :=
      intervalIntegral.integral_congr fun t _ ↦ by ring
    linarith
  have hlim1 : Tendsto (fun ε : ℝ ↦ (∫ t in ε..1, (Real.exp t - Real.exp (-t)) / t) + ei (-1))
      (𝓝[>] 0) (𝓝 ((∫ t in (0 : ℝ)..1, (Real.exp t - Real.exp (-t)) / t) + ei (-1))) :=
    (tendsto_intervalIntegral_left_nhdsGT_zero zero_lt_one hdiff_int).add tendsto_const_nhds
  have hlim_ei1 : Tendsto
      (fun ε : ℝ ↦ (∫ t in Iio (-ε), Real.exp t / t) + ∫ t in ε..1, Real.exp t / t)
      (𝓝[>] 0) (𝓝 (ei 1)) := by
    rw [ei_eq_cauchyExpIntegral one_ne_zero]
    exact Real.tendsto_cauchyPV_expIntegral_Iio zero_lt_one
  have hlim2 : Tendsto (fun ε : ℝ ↦ (∫ t in ε..1, (Real.exp t - Real.exp (-t)) / t) + ei (-1))
      (𝓝[>] 0) (𝓝 (ei 1)) := by
    refine hlim_ei1.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    have hint_pos_ε : IntervalIntegrable (fun t : ℝ ↦ Real.exp t / t) volume ε 1 := by
      refine ContinuousOn.intervalIntegrable
        (Real.continuous_exp.continuousOn.div continuousOn_id ?_)
      intro t ht
      rw [uIcc_of_le hε.2.le] at ht
      linarith [hε.1, ht.1]
    have hint_neg_ε : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-t) / t) volume ε 1 := by
      refine ContinuousOn.intervalIntegrable
        ((Real.continuous_exp.comp continuous_neg).continuousOn.div continuousOn_id ?_)
      intro t ht
      rw [uIcc_of_le hε.2.le] at ht
      linarith [hε.1, ht.1]
    have hsplit : ∫ t in ε..1, (Real.exp t - Real.exp (-t)) / t =
        (∫ t in ε..1, Real.exp t / t) - ∫ t in ε..1, Real.exp (-t) / t := by
      have hc : (∫ t in ε..1, (Real.exp t - Real.exp (-t)) / t) =
          ∫ t in ε..1, (Real.exp t / t - Real.exp (-t) / t) :=
        intervalIntegral.integral_congr fun t _ ↦ sub_div (Real.exp t) (Real.exp (-t)) t
      rw [hc, intervalIntegral.integral_sub hint_pos_ε hint_neg_ε]
    have hrefl : -(∫ t in ε..1, Real.exp (-t) / t) = ∫ t in (-1 : ℝ)..(-ε), Real.exp t / t := by
      have hcomp := intervalIntegral.integral_comp_neg
        (fun t : ℝ ↦ Real.exp t / t) (a := ε) (b := 1)
      have hneg_fn : (fun x : ℝ ↦ Real.exp (-x) / (-x)) = fun x : ℝ ↦ -(Real.exp (-x) / x) := by
        ext x; ring
      rw [hneg_fn, intervalIntegral.integral_neg] at hcomp
      linarith
    have hIio_split : ∫ t in Iio (-ε), Real.exp t / t =
        ei (-1) + ∫ t in (-1 : ℝ)..(-ε), Real.exp t / t := by
      rw [ei_of_neg (by norm_num : (-1 : ℝ) < 0)]
      have hunion : Iio (-ε) = Iio (-1) ∪ Ico (-1) (-ε) := by
        ext t
        simp only [mem_union, mem_Iio, mem_Ico]
        refine ⟨?_, ?_⟩
        · intro ht
          rcases lt_or_ge t (-1) with hlt | hge
          · exact Or.inl hlt
          · exact Or.inr ⟨hge, ht⟩
        · rintro (hlt | ⟨_, hlt⟩)
          · linarith [hε.2]
          · exact hlt
      have hint_Iio_neg : IntegrableOn (fun t : ℝ ↦ Real.exp t / t) (Iio (-ε)) := by
        have hcomp : IntegrableOn ((fun t : ℝ ↦ Real.exp t / t) ∘ Neg.neg) (Ioi ε) := by
          refine (Real.integrableOn_exp_neg_div_Ioi hε.1).neg.congr_fun
            (fun t _ ↦ by dsimp; ring) measurableSet_Ioi
        have hmap :=
          (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
            (MeasurableEquiv.neg ℝ).measurableEmbedding (f := fun t : ℝ ↦ Real.exp t / t)
            (s := Iio (-ε))
        have hpre : Neg.neg ⁻¹' Iio (-ε) = Ioi ε := by ext t; simp
        rw [hpre] at hmap
        exact hmap.mp hcomp
      have hint_Iio1 : IntegrableOn (fun t : ℝ ↦ Real.exp t / t) (Iio (-1)) :=
        hint_Iio_neg.mono_set (Iio_subset_Iio (by linarith [hε.2]))
      have hint_Ico : IntegrableOn (fun t : ℝ ↦ Real.exp t / t) (Ico (-1) (-ε)) :=
        hint_Iio_neg.mono_set fun _ ht ↦ ht.2
      have hdisj : Disjoint (Iio (-1 : ℝ)) (Ico (-1) (-ε)) := by
        rw [Set.disjoint_left]
        intro t ht1 ht2
        simp only [mem_Iio, mem_Ico] at ht1 ht2
        linarith [ht1, ht2.1]
      rw [hunion, setIntegral_union hdisj measurableSet_Ico hint_Iio1 hint_Ico,
        integral_Ico_eq_integral_Ioc, intervalIntegral.integral_of_le (by linarith [hε.2])]
    linarith
  have heq := tendsto_nhds_unique hlim1 hlim2
  linarith

/-- Lemma 2 (`\label{lem2}`, `main.tex`, lines 210–240):
$\int_0^1 \frac{1 - e^{1-t}}{1-t}\,dt = \gamma - \mathrm{Ei}(1)$. -/
theorem integral_one_sub_exp_one_sub_div :
    (∫ t in (0 : ℝ)..1, (1 - Real.exp (1 - t)) / (1 - t)) =
      Real.eulerMascheroniConstant - ei 1 := by
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun u : ℝ ↦ (1 - Real.exp u) / u) (1 : ℝ) (a := 0) (b := 1)
  simp only [sub_zero, sub_self] at hcomp
  rw [hcomp, integral_one_sub_exp_div_eq]

/-! ### Dominated-Convergence Series–Integral Interchange -/

private lemma one_sub_pow_div_one_sub_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (n : ℕ) :
    0 ≤ (1 - t ^ n) / (1 - t) :=
  div_nonneg (sub_nonneg.mpr (pow_le_one₀ ht0 ht1.le)) (sub_pos.mpr ht1).le

private lemma hasSum_one_sub_pow_div_factorial {t : ℝ} (ht1 : t ≠ 1) :
    HasSum (fun n : ℕ ↦ (1 - t ^ n) / ((n.factorial : ℝ) * (1 - t)))
      ((Real.exp 1 - Real.exp t) / (1 - t)) := by
  have h1 : HasSum (fun n : ℕ ↦ (1 : ℝ) ^ n / (n.factorial : ℝ)) (Real.exp 1) :=
    hasSum_exp_series 1
  have ht : HasSum (fun n : ℕ ↦ t ^ n / (n.factorial : ℝ)) (Real.exp t) :=
    hasSum_exp_series t
  have hsub := (h1.sub ht).div_const (1 - t)
  refine hsub.congr_fun fun n ↦ ?_
  simp only [one_pow]
  field_simp [sub_ne_zero.mpr ht1.symm]

private lemma integrableOn_exp_sub_exp_div_one_sub :
    IntegrableOn (fun t : ℝ ↦ (Real.exp 1 - Real.exp t) / (1 - t)) (Ioc 0 1) := by
  refine (integrableOn_const (C := Real.exp 1) (hs := measure_Ioc_lt_top.ne)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  by_cases h1 : t = 1
  · subst h1; simp [Real.exp_nonneg]
  · have ht1 : t < 1 := lt_of_le_of_ne ht.2 h1
    have hnonneg : 0 ≤ (Real.exp 1 - Real.exp t) / (1 - t) :=
      div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr ht1.le)) (sub_pos.mpr ht1).le
    rw [Real.norm_of_nonneg hnonneg, div_le_iff₀ (sub_pos.mpr ht1)]
    have hftc : Real.exp 1 - Real.exp t = ∫ s in t..(1 : ℝ), Real.exp s := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := Real.exp) (fun s _ ↦ Real.hasDerivAt_exp s)
        (Real.continuous_exp.intervalIntegrable t 1)
      exact h.symm
    have hbound : ∫ s in t..(1 : ℝ), Real.exp s ≤ Real.exp 1 * (1 - t) := by
      have hmono := intervalIntegral.integral_mono_on ht1.le
        (Real.continuous_exp.intervalIntegrable t 1)
        (intervalIntegrable_const (μ := volume))
        fun s hs ↦ Real.exp_le_exp.mpr hs.2
      simp only [intervalIntegral.integral_const, smul_eq_mul] at hmono
      linarith [mul_comm (1 - t) (Real.exp 1)]
    linarith

private lemma tsum_harmonicNum_div_factorial_eq_integral :
    (∑' n : ℕ, (-1 : ℝ) ^ n * harmonicNum n / (n.factorial : ℝ)) =
      ∫ t in (0 : ℝ)..1, (Real.exp (-1) - Real.exp (-t)) / (1 - t) := by
  set u : ℕ → ℝ → ℝ := fun n t ↦
    ((-1 : ℝ) ^ n / (n.factorial : ℝ)) * ((1 - t ^ n) / (1 - t)) with hu_def
  set w : ℕ → ℝ → ℝ := fun n t ↦
    (1 - t ^ n) / ((n.factorial : ℝ) * (1 - t)) with hw_def
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (u n) (volume.restrict (Ioc 0 1)) := by
    intro n
    have hm : Measurable (u n) := by rw [hu_def]; fun_prop
    exact hm.aestronglyMeasurable
  have hbound : ∀ n : ℕ, ∀ᵐ t ∂(volume.restrict (Ioc 0 1)), ‖u n t‖ ≤ w n t := by
    intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    by_cases h1 : t = 1
    · subst h1; simp [u, w]
    · have ht1 : t < 1 := lt_of_le_of_ne ht.2 h1
      have hnn := one_sub_pow_div_one_sub_nonneg ht.1.le ht1 n
      rw [Real.norm_eq_abs, hu_def, hw_def, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg hnn]
      refine le_of_eq ?_
      field_simp [sub_ne_zero.mpr (Ne.symm h1)]
  have hsumm : ∀ᵐ t ∂(volume.restrict (Ioc 0 1)), Summable (fun n : ℕ ↦ w n t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    by_cases h1 : t = 1
    · subst h1; simp [w]
    · simpa [hw_def] using (hasSum_one_sub_pow_div_factorial h1).summable
  have hsum_ae : ∀ᵐ t ∂(volume.restrict (Ioc 0 1)),
      HasSum (fun n : ℕ ↦ u n t) (∑' n : ℕ, u n t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    by_cases h1 : t = 1
    · subst h1; simp [u]
    · have ht1 : t < 1 := lt_of_le_of_ne ht.2 h1
      refine ((hasSum_one_sub_pow_div_factorial h1).summable.of_norm_bounded_eventually ?_).hasSum
      filter_upwards with n
      have hnn := one_sub_pow_div_one_sub_nonneg ht.1.le ht1 n
      rw [Real.norm_eq_abs, hu_def, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg hnn]
      refine le_of_eq ?_
      field_simp [sub_ne_zero.mpr (Ne.symm h1)]
  have hint_sum : IntegrableOn (fun t : ℝ ↦ ∑' n : ℕ, w n t) (Ioc 0 1) := by
    refine integrableOn_exp_sub_exp_div_one_sub.congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
    by_cases h1 : t = 1
    · subst h1; simp [w]
    · simpa [hw_def] using (hasSum_one_sub_pow_div_factorial h1).tsum_eq.symm
  have hdom := hasSum_integral_of_dominated_convergence
    (f := fun t : ℝ ↦ ∑' n : ℕ, u n t) w hmeas hbound hsumm hint_sum hsum_ae
  have hterm : ∀ n : ℕ, ∫ t in Ioc (0 : ℝ) 1, u n t =
      (-1 : ℝ) ^ n * harmonicNum n / (n.factorial : ℝ) := by
    intro n
    rw [hu_def, integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
      ← harmonicNum_eq_integral n]
    ring
  have hlimit_fun : ∫ t in Ioc (0 : ℝ) 1, ∑' n : ℕ, u n t =
      ∫ t in Ioc (0 : ℝ) 1, (Real.exp (-1) - Real.exp (-t)) / (1 - t) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    by_cases h1 : t = 1
    · subst h1; simp [u]
    · have h1m1 : HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n / (n.factorial : ℝ)) (Real.exp (-1)) :=
        hasSum_exp_series (-1)
      have hmt : HasSum (fun n : ℕ ↦ (-t) ^ n / (n.factorial : ℝ)) (Real.exp (-t)) :=
        hasSum_exp_series (-t)
      have hsub := (h1m1.sub hmt).div_const (1 - t)
      have hhs : HasSum (fun n : ℕ ↦ u n t) ((Real.exp (-1) - Real.exp (-t)) / (1 - t)) := by
        refine hsub.congr_fun fun n ↦ ?_
        rw [hu_def, neg_pow t n]
        field_simp [sub_ne_zero.mpr (Ne.symm h1)]
      exact hhs.tsum_eq
  have htsum_eq : (∑' n : ℕ, (-1 : ℝ) ^ n * harmonicNum n / (n.factorial : ℝ)) =
      ∑' n : ℕ, ∫ t in Ioc (0 : ℝ) 1, u n t :=
    tsum_congr (α := ℝ) fun n ↦ (hterm n).symm
  rw [htsum_eq, hdom.tsum_eq, hlimit_fun, intervalIntegral.integral_of_le zero_le_one]

/-- Dominated-convergence series–integral interchange (`\label{interchange}`, `main.tex`,
lines 270–277):
$e \sum_{n=0}^\infty \frac{(-1)^n H_n}{n!} = \gamma - \mathrm{Ei}(1)$. -/
theorem exp_mul_tsum_harmonicNum_one_eq :
    Real.exp 1 * (∑' n : ℕ, (-1 : ℝ) ^ n * harmonicNum n / (n.factorial : ℝ)) =
      Real.eulerMascheroniConstant - ei 1 := by
  rw [tsum_harmonicNum_div_factorial_eq_integral, ← intervalIntegral.integral_const_mul]
  have hcongr : (∫ t in (0 : ℝ)..1, Real.exp 1 * ((Real.exp (-1) - Real.exp (-t)) / (1 - t))) =
      ∫ t in (0 : ℝ)..1, (1 - Real.exp (1 - t)) / (1 - t) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have he1 : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
    have het : Real.exp 1 * Real.exp (-t) = Real.exp (1 - t) := by
      rw [← Real.exp_add, sub_eq_add_neg]
    calc Real.exp 1 * ((Real.exp (-1) - Real.exp (-t)) / (1 - t))
      _ = (Real.exp 1 * Real.exp (-1) - Real.exp 1 * Real.exp (-t)) / (1 - t) := by ring
      _ = (1 - Real.exp (1 - t)) / (1 - t) := by rw [he1, het]
  rw [hcongr, integral_one_sub_exp_one_sub_div]

/-! ### Theorem 1 and Section 1 Identities -/

/-- Section 1 identity (`main.tex`, line 120) and initial step of Theorem 1 (`main.tex`,
line 253): for $x > 0$, $\mathrm{Ei}(x) - \mathrm{Ei}(1) = \int_1^x \frac{e^t}{t}\,dt$. -/
theorem ei_sub_ei_one_eq_integral {x : ℝ} (hx : 0 < x) :
    ei x - ei 1 = ∫ t in (1 : ℝ)..x, Real.exp t / t := by
  have hlimx : Tendsto
      (fun ε : ℝ ↦ (∫ t in Iio (-ε), Real.exp t / t) + ∫ t in ε..x, Real.exp t / t)
      (𝓝[>] 0) (𝓝 (ei x)) := by
    rw [ei_eq_cauchyExpIntegral hx.ne']
    exact Real.tendsto_cauchyPV_expIntegral_Iio hx
  have hlim1 : Tendsto
      (fun ε : ℝ ↦ (∫ t in Iio (-ε), Real.exp t / t) + ∫ t in ε..1, Real.exp t / t)
      (𝓝[>] 0) (𝓝 (ei 1)) := by
    rw [ei_eq_cauchyExpIntegral one_ne_zero]
    exact Real.tendsto_cauchyPV_expIntegral_Iio zero_lt_one
  have hdiff := hlimx.sub hlim1
  have hconst : Tendsto
      (fun ε : ℝ ↦ ((∫ t in Iio (-ε), Real.exp t / t) + ∫ t in ε..x, Real.exp t / t) -
        ((∫ t in Iio (-ε), Real.exp t / t) + ∫ t in ε..1, Real.exp t / t))
      (𝓝[>] 0) (𝓝 (∫ t in (1 : ℝ)..x, Real.exp t / t)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min hx zero_lt_one)] with ε hε
    have hεx : ε < x := lt_of_lt_of_le hε.2 (min_le_left _ _)
    have hε1 : ε < 1 := lt_of_lt_of_le hε.2 (min_le_right _ _)
    have hint1 : IntervalIntegrable (fun t : ℝ ↦ Real.exp t / t) volume ε 1 := by
      refine ContinuousOn.intervalIntegrable
        (Real.continuous_exp.continuousOn.div continuousOn_id ?_)
      intro t ht; rw [uIcc_of_le hε1.le] at ht; linarith [hε.1, ht.1]
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ Real.exp t / t) volume 1 x := by
      refine ContinuousOn.intervalIntegrable
        (Real.continuous_exp.continuousOn.div continuousOn_id ?_)
      intro t ht
      rcases le_total (1 : ℝ) x with h1x | hx1
      · rw [uIcc_of_le h1x] at ht; linarith [ht.1]
      · rw [Set.uIcc_comm, uIcc_of_le hx1] at ht; linarith [ht.1]
    have hadd := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    linarith
  exact tendsto_nhds_unique hdiff hconst

/-- Series decomposition of $\mathrm{Ei}(x) - \mathrm{Ei}(1)$ (`\label{eiseriescalc}`, `main.tex`,
lines 252–256): for $x > 0$,
$\mathrm{Ei}(x) - \mathrm{Ei}(1) = \log|x| + e^x \sum_{n=0}^\infty \frac{(-1)^{n+1} H_n x^n}{n!}
+ e \sum_{n=0}^\infty \frac{(-1)^n H_n}{n!}$. -/
theorem ei_sub_ei_one_eq_series {x : ℝ} (hx : 0 < x) :
    ei x - ei 1 =
      Real.log |x| +
      Real.exp x * (∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * harmonicNum n * x ^ n / (n.factorial : ℝ)) +
      Real.exp 1 * (∑' n : ℕ, (-1 : ℝ) ^ n * harmonicNum n / (n.factorial : ℝ)) := by
  rw [ei_sub_ei_one_eq_integral hx]
  have hlem1 := integral_div_eq_tsum_iteratedDeriv_of_entire (g := Real.exp) (G := Complex.exp)
    Complex.differentiable_exp (fun t ↦ by simp) hx
  simp only [iteratedDeriv_exp_apply] at hlem1
  have hsum1 : Summable (fun n : ℕ ↦
      Real.exp x * Real.log |x| * ((-x) ^ n / (n.factorial : ℝ))) :=
    (hasSum_exp_series (-x)).summable.mul_left (Real.exp x * Real.log |x|)
  have hsum2 : Summable (fun n : ℕ ↦
      Real.exp x * ((-1 : ℝ) ^ (n + 1) * harmonicNum n * x ^ n / (n.factorial : ℝ))) :=
    (summable_harmonic_exp_term x).mul_left (Real.exp x)
  have hsplit1 :
      (∑' n : ℕ, (-1 : ℝ) ^ n * Real.exp x *
        (x ^ n / (n.factorial : ℝ) * (Real.log |x| - harmonicNum n))) =
      Real.log |x| +
      Real.exp x * (∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * harmonicNum n * x ^ n / (n.factorial : ℝ)) := by
    have hcongr :
        (fun n : ℕ ↦ (-1 : ℝ) ^ n * Real.exp x *
          (x ^ n / (n.factorial : ℝ) * (Real.log |x| - harmonicNum n))) =
        fun n : ℕ ↦
          Real.exp x * Real.log |x| * ((-x) ^ n / (n.factorial : ℝ)) +
          Real.exp x * ((-1 : ℝ) ^ (n + 1) * harmonicNum n * x ^ n / (n.factorial : ℝ)) := by
      ext n
      rw [neg_pow x n, pow_succ (-1 : ℝ)]
      ring
    rw [hcongr, hsum1.tsum_add hsum2, tsum_mul_left, tsum_mul_left,
      (hasSum_exp_series (-x)).tsum_eq]
    have hex : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    calc Real.exp x * Real.log |x| * Real.exp (-x) +
          Real.exp x *
            (∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * harmonicNum n * x ^ n / (n.factorial : ℝ))
      _ = (Real.exp x * Real.exp (-x)) * Real.log |x| +
          Real.exp x *
            (∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * harmonicNum n * x ^ n / (n.factorial : ℝ)) := by
        ring
      _ = Real.log |x| +
          Real.exp x *
            (∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * harmonicNum n * x ^ n / (n.factorial : ℝ)) := by
        rw [hex, one_mul]
  have hsplit2 :
      (∑' n : ℕ, (-1 : ℝ) ^ n * harmonicNum n * Real.exp 1 / (n.factorial : ℝ)) =
      Real.exp 1 * (∑' n : ℕ, (-1 : ℝ) ^ n * harmonicNum n / (n.factorial : ℝ)) := by
    rw [← tsum_mul_left]
    refine tsum_congr (α := ℝ) fun n ↦ ?_
    ring
  rw [hlem1, hsplit1, hsplit2]

private lemma ei_puiseux_representation_of_pos {x : ℝ} (hx : 0 < x) :
    ei x = Real.eulerMascheroniConstant + Real.log |x| +
      ∑' n : ℕ, x ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ)) := by
  have h1 := ei_sub_ei_one_eq_series hx
  rw [exp_mul_tsum_harmonicNum_eq x, exp_mul_tsum_harmonicNum_one_eq] at h1
  linarith

private lemma ei_puiseux_representation_of_neg {x : ℝ} (hx : x < 0) :
    ei x = Real.eulerMascheroniConstant + Real.log |x| +
      ∑' n : ℕ, x ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ)) := by
  rw [ei_eq_cauchyExpIntegral hx.ne, Real.cauchyExpIntegral_eq_neg_expIntegralE1_neg hx,
    Real.expIntegralE1_eq_series (neg_pos.mpr hx), abs_of_neg hx, neg_neg,
    Real.expIntegralSeries_apply]
  ring

/-- **Theorem 1** (`\label{thm1}`, `main.tex`, lines 242–248): for every $x \in \mathbb{R}^\times$,
$\mathrm{Ei}(x) = \gamma + \log|x| + \sum_{n=0}^\infty \frac{x^{n+1}}{(n+1)(n+1)!}$. -/
theorem ei_puiseux_representation {x : ℝ} (hx : x ≠ 0) :
    ei x = Real.eulerMascheroniConstant + Real.log |x| +
      ∑' n : ℕ, x ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ)) := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · exact ei_puiseux_representation_of_neg hneg
  · exact ei_puiseux_representation_of_pos hpos

/-- Section 1 consequence of Theorem 1 (`main.tex`, line 124):
$\mathrm{Ei}(1) = \gamma + \sum_{n=0}^\infty \frac{1}{(n+1)(n+1)!}$. -/
theorem ei_one :
    ei 1 = Real.eulerMascheroniConstant +
      ∑' n : ℕ, (1 : ℝ) / (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ)) := by
  have h := ei_puiseux_representation one_ne_zero
  simpa using h

/-- Section 1 identity (`main.tex`, line 138): for $x > 0$ with $x \ne 1$, the Cauchy
principal-value logarithmic integral satisfies $\mathrm{li}(x) = \mathrm{Ei}(\log x)$. -/
theorem pvLogIntegral_eq_ei_log {x : ℝ} (hx0 : 0 < x) (hx1 : x ≠ 1) :
    Real.pvLogIntegral x = ei (Real.log x) := by
  have hlog : Real.log x ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hx0 hx1
  rw [Real.pvLogIntegral_eq_cauchyExpIntegral_log, ei_eq_cauchyExpIntegral hlog]

end Papers.arxiv_2409_02949
