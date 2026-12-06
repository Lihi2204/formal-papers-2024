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
import Papers.arxiv_2409_02949.Series
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import PaperLib.Analysis.SpecialFunctions.Polygamma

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
  $x \in \mathbb{R}^\times$, proved for both $x > 0$ and $x < 0$ by Bruda's repeated integration by
  parts, binomial harmonic-number convolution, Lemma 2, and dominated convergence (with the
  pole-crossing integral at $t = 0$ for $x < 0$ handled via the Cauchy principal value).
- Section 1 identities: $\mathrm{Ei}(1)$, $\mathrm{Ei}(x) - \mathrm{Ei}(1)$, the Goodwin–Staton
  integral, the Ramanujan–Soldner constant $\mu$,
  $\int_\mu^x \frac{dt}{\log t} = \mathrm{Ei}(\log x)$, and $\mathrm{li}(x) = \mathrm{Ei}(\log x)$.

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
  `Papers.arxiv_2409_02949.ei_sub_ei_one_eq_neg_cauchyPV`,
  `Papers.arxiv_2409_02949.goodwinStaton_integral`, `Papers.arxiv_2409_02949.ramanujanSoldner`,
  `Papers.arxiv_2409_02949.integral_ramanujanSoldner_inv_log_eq_ei_log`,
  `Papers.arxiv_2409_02949.pvLogIntegral_eq_ei_log`: Section 1 identities.

## Source correspondence

- `main.tex` (Section 1 identities, lines 120–140):
  `ei_sub_ei_one_eq_integral`, `ei_sub_ei_one_eq_neg_cauchyPV`, `ei_one`,
  `goodwinStaton_integral`, `ramanujanSoldner`, `integral_ramanujanSoldner_inv_log_eq_ei_log`,
  `pvLogIntegral_eq_ei_log`.
- `main.tex` (Euler–Mascheroni integral, lines 177–179 & 219–222):
  `integral_one_sub_exp_neg_sub_exp_neg_inv_div`,
  `eulerMascheroniConstant_eq_integral_add_ei_neg_one`.
- `main.tex` (Lemma 2, lines 210–240):
  `integral_one_sub_exp_one_sub_div`.
- `main.tex` (Theorem 1, lines 242–283):
  `ei_sub_ei_one_eq_series`, `exp_mul_tsum_harmonicNum_one_eq`, `ei_puiseux_representation`.

## Formalization Notes

Theorem 1 invokes the repaired Lemma 1 from `Papers/arxiv_2409_02949/Series.lean` on the entire
exponential function (`integral_div_eq_tsum_iteratedDeriv_of_entire` for $x > 0$ and the Cauchy
principal-value repair `cauchyPV_div_eq_tsum_iteratedDeriv_of_entire` for $x < 0$). See
`README.md#formalization-notes`.
-/

open Filter MeasureTheory Set Topology

public section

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

/-- Algebraic rearrangement of the Euler–Mascheroni integral (`main.tex`, lines 219–222):
$\gamma = \int_0^1 \frac{1 - e^{-t}}{t}\,dt + \mathrm{Ei}(-1)$. -/
theorem eulerMascheroniConstant_eq_integral_add_ei_neg_one :
    Real.eulerMascheroniConstant =
      (∫ t in (0 : ℝ)..1, (1 - Real.exp (-t)) / t) + ei (-1) := by
  have hei1 : ei (-1) = -Real.expIntegralE1 1 := by
    simpa using ei_eq_neg_expIntegralE1_neg (by norm_num : (-1 : ℝ) < 0)
  linarith [eulerMascheroniConstant_eq_integral_sub_e1]

/-- Elementary integral representation of the Euler–Mascheroni constant (Eq. (10), `main.tex`,
line 178): $\int_0^1 \frac{1 - e^{-t} - e^{-1/t}}{t}\,dt = \gamma$. -/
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

private lemma integrableOn_exp_div_Iio_neg {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun t : ℝ ↦ Real.exp t / t) (Iio (-ε)) := by
  have hcomp : IntegrableOn ((fun t : ℝ ↦ Real.exp t / t) ∘ Neg.neg) (Ioi ε) := by
    refine (Real.integrableOn_exp_neg_div_Ioi hε).neg.congr_fun
      (fun t _ ↦ by dsimp; ring) measurableSet_Ioi
  have hmap :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (f := fun t : ℝ ↦ Real.exp t / t)
      (s := Iio (-ε))
  have hpre : Neg.neg ⁻¹' Iio (-ε) = Ioi ε := by ext t; simp
  rw [hpre] at hmap
  exact hmap.mp hcomp

private lemma intervalIntegrable_exp_div {a b : ℝ} (h0 : (0 : ℝ) ∉ uIcc a b) :
    IntervalIntegrable (fun t : ℝ ↦ Real.exp t / t) volume a b :=
  ContinuousOn.intervalIntegrable
    (Real.continuous_exp.continuousOn.div continuousOn_id fun _ ht htz ↦ h0 (htz ▸ ht))

private lemma setIntegral_Iio_exp_div_split {b ε : ℝ} (hε : 0 < ε) (hb : b < -ε) :
    ∫ t in Iio (-ε), Real.exp t / t = ei b + ∫ t in b..(-ε), Real.exp t / t := by
  rw [ei_of_neg (hb.trans (neg_lt_zero.mpr hε))]
  have hunion : Iio (-ε) = Iio b ∪ Ico b (-ε) := by
    ext t
    simp only [mem_union, mem_Iio, mem_Ico]
    refine ⟨fun ht ↦ (lt_or_ge t b).elim Or.inl fun hge ↦ Or.inr ⟨hge, ht⟩, ?_⟩
    rintro (hlt | ⟨_, hlt⟩)
    · exact hlt.trans hb
    · exact hlt
  have hint_Iio_neg := integrableOn_exp_div_Iio_neg hε
  have hint_Iio_b := hint_Iio_neg.mono_set (Iio_subset_Iio hb.le)
  have hint_Ico : IntegrableOn (fun t : ℝ ↦ Real.exp t / t) (Ico b (-ε)) :=
    hint_Iio_neg.mono_set fun _ ht ↦ ht.2
  have hdisj : Disjoint (Iio b) (Ico b (-ε)) := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    exact not_lt_of_ge ht2.1 ht1
  rw [hunion, setIntegral_union hdisj measurableSet_Ico hint_Iio_b hint_Ico,
    integral_Ico_eq_integral_Ioc, intervalIntegral.integral_of_le hb.le]

private lemma hasCauchyPV_exp_div_one :
    HasCauchyPV (fun t : ℝ ↦ Real.exp t / t) ⊥ (1 : EReal) 0
      (ei (-1) + ∫ t in (0 : ℝ)..1, (Real.exp t - Real.exp (-t)) / t) := by
  refine ⟨EReal.bot_lt_coe 0, EReal.coe_lt_coe_iff.mpr zero_lt_one, ?_, ?_, ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    refine intervalIntegrable_exp_div fun ht ↦ ?_
    rw [zero_add, Set.uIcc_of_le hε.2.le] at ht
    linarith [hε.1, ht.1]
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [zero_sub]
    exact integrableOn_exp_div_Iio_neg hε
  · have hint_neg : IntervalIntegrable (fun t : ℝ ↦ (1 - Real.exp (-t)) / t) volume 0 1 :=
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
    have hlim1 :
        Tendsto (fun ε : ℝ ↦ ei (-1) + ∫ t in ε..1, (Real.exp t - Real.exp (-t)) / t)
          (𝓝[>] 0) (𝓝 (ei (-1) + ∫ t in (0 : ℝ)..1, (Real.exp t - Real.exp (-t)) / t)) :=
      tendsto_const_nhds.add (tendsto_intervalIntegral_left_nhdsGT_zero zero_lt_one hdiff_int)
    refine hlim1.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    have hint_pos_ε : IntervalIntegrable (fun t : ℝ ↦ Real.exp t / t) volume ε 1 := by
      refine intervalIntegrable_exp_div fun ht ↦ ?_
      rw [Set.uIcc_of_le hε.2.le] at ht
      linarith [hε.1, ht.1]
    have hint_neg_ε : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-t) / t) volume ε 1 := by
      refine ContinuousOn.intervalIntegrable
        ((Real.continuous_exp.comp continuous_neg).continuousOn.div continuousOn_id ?_)
      intro t ht
      rw [Set.uIcc_of_le hε.2.le] at ht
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
    have hIio_split := setIntegral_Iio_exp_div_split hε.1 (by linarith [hε.2] : (-1 : ℝ) < -ε)
    rw [cauchyPVApprox_apply, show (1 : EReal) = ((1 : ℝ) : EReal) from rfl,
      cauchyPVUpper_coe, cauchyPVLower_bot, zero_add, zero_sub]
    linarith

private lemma ei_one_eq_ei_neg_one_add_integral :
    ei 1 = ei (-1) + ∫ t in (0 : ℝ)..1, (Real.exp t - Real.exp (-t)) / t := by
  rw [ei_of_pos zero_lt_one, show ((1 : ℝ) : EReal) = (1 : EReal) from rfl,
    hasCauchyPV_exp_div_one.cauchyPV_eq]

private lemma tendsto_cauchyPV_ei_one :
    Tendsto (fun ε : ℝ ↦ (∫ t in Iio (-ε), Real.exp t / t) + ∫ t in ε..1, Real.exp t / t)
      (𝓝[>] 0) (𝓝 (ei 1)) := by
  have h := hasCauchyPV_exp_div_one.tendsto
  rw [← ei_one_eq_ei_neg_one_add_integral] at h
  refine h.congr fun ε ↦ ?_
  rw [cauchyPVApprox_apply, show (1 : EReal) = ((1 : ℝ) : EReal) from rfl,
    cauchyPVUpper_coe, cauchyPVLower_bot, zero_add, zero_sub]
  ring

private lemma integral_one_sub_exp_div_eq :
    (∫ t in (0 : ℝ)..1, (1 - Real.exp t) / t) = Real.eulerMascheroniConstant - ei 1 := by
  have hint_neg : IntervalIntegrable (fun t : ℝ ↦ (1 - Real.exp (-t)) / t) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      integrableOn_one_sub_exp_neg_div_Ioc
  have hint_pos : IntervalIntegrable (fun t : ℝ ↦ (1 - Real.exp t) / t) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      integrableOn_one_sub_exp_div_Ioc
  rw [eulerMascheroniConstant_eq_integral_add_ei_neg_one, ei_one_eq_ei_neg_one_add_integral]
  have h1 : (∫ t in (0 : ℝ)..1, (1 - Real.exp (-t)) / t) -
      ∫ t in (0 : ℝ)..1, (1 - Real.exp t) / t =
      ∫ t in (0 : ℝ)..1, ((1 - Real.exp (-t)) / t - (1 - Real.exp t) / t) :=
    (intervalIntegral.integral_sub hint_neg hint_pos).symm
  have h2 : (∫ t in (0 : ℝ)..1, ((1 - Real.exp (-t)) / t - (1 - Real.exp t) / t)) =
      ∫ t in (0 : ℝ)..1, (Real.exp t - Real.exp (-t)) / t :=
    intervalIntegral.integral_congr fun t _ ↦ by ring
  linarith

/-- **Lemma 2** (`main.tex`, lines 210–240):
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

/-- Dominated-convergence series–integral interchange (`main.tex`, lines 270–277):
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
  have hpv : HasCauchyPV (fun t : ℝ ↦ Real.exp t / t) ⊥ (x : EReal) 0
      (ei 1 + ∫ t in (1 : ℝ)..x, Real.exp t / t) := by
    refine ⟨EReal.bot_lt_coe 0, EReal.coe_lt_coe_iff.mpr hx, ?_, ?_, ?_⟩
    · filter_upwards [Ioo_mem_nhdsGT hx] with ε hε
      refine intervalIntegrable_exp_div fun ht ↦ ?_
      rw [zero_add, Set.uIcc_of_le hε.2.le] at ht
      linarith [hε.1, ht.1]
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [zero_sub]
      exact integrableOn_exp_div_Iio_neg hε
    · have hlim := tendsto_cauchyPV_ei_one.add
        (tendsto_const_nhds (x := ∫ t in (1 : ℝ)..x, Real.exp t / t))
      refine hlim.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (lt_min hx zero_lt_one)] with ε hε
      have hε1 : ε < 1 := lt_of_lt_of_le hε.2 (min_le_right _ _)
      have hint1 : IntervalIntegrable (fun t : ℝ ↦ Real.exp t / t) volume ε 1 := by
        refine intervalIntegrable_exp_div fun ht ↦ ?_
        rw [Set.uIcc_of_le hε1.le] at ht
        linarith [hε.1, ht.1]
      have hint2 : IntervalIntegrable (fun t : ℝ ↦ Real.exp t / t) volume 1 x := by
        refine intervalIntegrable_exp_div fun ht ↦ ?_
        rcases le_total (1 : ℝ) x with h1x | hx1
        · rw [Set.uIcc_of_le h1x] at ht; linarith [ht.1]
        · rw [Set.uIcc_comm, Set.uIcc_of_le hx1] at ht; linarith [ht.1]
      have hadd := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
      rw [cauchyPVApprox_apply, cauchyPVUpper_coe, cauchyPVLower_bot, zero_add, zero_sub]
      linarith
  rw [ei_of_pos hx, hpv.cauchyPV_eq]
  ring

/-- Cauchy principal-value counterpart of `main.tex`, lines 120 and 253 for $x < 0$:
when $x < 0$, $\int_1^x \frac{e^t}{t}\,dt$ crosses the simple pole at $t = 0$, and as a
Cauchy principal value $\mathrm{Ei}(x) - \mathrm{Ei}(1) = -\dashint_x^1 \frac{e^t}{t}\,dt$. -/
theorem ei_sub_ei_one_eq_neg_cauchyPV {x : ℝ} (hx : x < 0) :
    ei x - ei 1 = -cauchyPV (fun t : ℝ ↦ Real.exp t / t) (x : EReal) (1 : EReal) 0 := by
  have hpv : HasCauchyPV (fun t : ℝ ↦ Real.exp t / t) (x : EReal) (1 : EReal) 0
      (ei 1 - ei x) := by
    refine ⟨EReal.coe_lt_coe_iff.mpr hx, EReal.coe_lt_coe_iff.mpr zero_lt_one, ?_, ?_, ?_⟩
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      refine intervalIntegrable_exp_div fun ht ↦ ?_
      rw [zero_add, Set.uIcc_of_le hε.2.le] at ht
      linarith [hε.1, ht.1]
    · filter_upwards [Ioo_mem_nhdsGT (neg_pos.mpr hx)] with ε hε
      refine intervalIntegrable_exp_div fun ht ↦ ?_
      rw [zero_sub, Set.uIcc_of_le (by linarith [hε.2] : x ≤ -ε)] at ht
      linarith [hε.1, ht.2]
    · have hlim := tendsto_cauchyPV_ei_one.sub (tendsto_const_nhds (x := ei x))
      refine hlim.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (lt_min (neg_pos.mpr hx) zero_lt_one)] with ε hε
      have hεx : ε < -x := lt_of_lt_of_le hε.2 (min_le_left _ _)
      have hIio_split := setIntegral_Iio_exp_div_split hε.1 (by linarith [hεx] : x < -ε)
      rw [cauchyPVApprox_apply, show (1 : EReal) = ((1 : ℝ) : EReal) from rfl,
        cauchyPVUpper_coe, cauchyPVLower_coe, zero_add, zero_sub]
      linarith
  rw [hpv.cauchyPV_eq]
  ring

/-- Series decomposition of $\mathrm{Ei}(x) - \mathrm{Ei}(1)$ (`main.tex`, lines 252–256) for all
$x \in \mathbb{R}^\times$:
$\mathrm{Ei}(x) - \mathrm{Ei}(1) = \log|x| + e^x \sum_{n=0}^\infty \frac{(-1)^{n+1} H_n x^n}{n!}
+ e \sum_{n=0}^\infty \frac{(-1)^n H_n}{n!}$. -/
theorem ei_sub_ei_one_eq_series {x : ℝ} (hx : x ≠ 0) :
    ei x - ei 1 =
      Real.log |x| +
      Real.exp x * (∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * harmonicNum n * x ^ n / (n.factorial : ℝ)) +
      Real.exp 1 * (∑' n : ℕ, (-1 : ℝ) ^ n * harmonicNum n / (n.factorial : ℝ)) := by
  have hlem1 :
      ei x - ei 1 =
        (∑' n : ℕ, (-1 : ℝ) ^ n * Real.exp x *
          (x ^ n / (n.factorial : ℝ) * (Real.log |x| - harmonicNum n))) +
        (∑' n : ℕ, (-1 : ℝ) ^ n * harmonicNum n * Real.exp 1 / (n.factorial : ℝ)) := by
    rcases lt_or_gt_of_ne hx with hneg | hpos
    · rw [ei_sub_ei_one_eq_neg_cauchyPV hneg]
      have h := cauchyPV_div_eq_tsum_iteratedDeriv_of_entire (g := Real.exp) (G := Complex.exp)
        Complex.differentiable_exp (fun t ↦ by simp) hneg
      simpa only [iteratedDeriv_exp_apply] using h
    · rw [ei_sub_ei_one_eq_integral hpos]
      have h := integral_div_eq_tsum_iteratedDeriv_of_entire (g := Real.exp) (G := Complex.exp)
        Complex.differentiable_exp (fun t ↦ by simp) hpos
      simpa only [iteratedDeriv_exp_apply] using h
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

/-- **Theorem 1** (`main.tex`, lines 242–248): for every $x \in \mathbb{R}^\times$,
$\mathrm{Ei}(x) = \gamma + \log|x| + \sum_{n=0}^\infty \frac{x^{n+1}}{(n+1)(n+1)!}$. -/
theorem ei_puiseux_representation {x : ℝ} (hx : x ≠ 0) :
    ei x = Real.eulerMascheroniConstant + Real.log |x| +
      ∑' n : ℕ, x ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ)) := by
  have h1 := ei_sub_ei_one_eq_series hx
  rw [exp_mul_tsum_harmonicNum_eq x, exp_mul_tsum_harmonicNum_one_eq] at h1
  linarith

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

/-! ### Derivative of `ei`, Goodwin–Staton Integral, and Ramanujan–Soldner Constant -/

/-- Derivative of the exponential integral $\mathrm{Ei}(u)$ for $u \in \mathbb{R}^\times$:
$\frac{d}{du}\mathrm{Ei}(u) = \frac{e^u}{u}$. -/
theorem hasDerivAt_ei {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt ei (Real.exp u / u) u := by
  rcases lt_or_gt_of_ne hu with hneg | hpos
  · have hev : ei =ᶠ[𝓝 u] fun t : ℝ ↦ -Real.expIntegralE1 (-t) := by
      filter_upwards [Iio_mem_nhds hneg] with t ht
      exact ei_eq_neg_expIntegralE1_neg ht
    have hd : HasDerivAt (fun t : ℝ ↦ -Real.expIntegralE1 (-t)) (Real.exp u / u) u := by
      have hd1 := ((Real.hasDerivAt_expIntegralE1 (neg_pos.mpr hneg)).comp u
        (hasDerivAt_neg u)).neg
      refine hd1.congr_deriv ?_
      have hneg_u : - -u = u := neg_neg u
      rw [hneg_u]
      field_simp [hu]
    exact hd.congr_of_eventuallyEq hev
  · have hev : ei =ᶠ[𝓝 u] fun t : ℝ ↦ ei 1 + ∫ s in (1 : ℝ)..t, Real.exp s / s := by
      filter_upwards [Ioi_mem_nhds hpos] with t ht
      linarith [ei_sub_ei_one_eq_integral ht]
    have hcont : ContinuousOn (fun s : ℝ ↦ Real.exp s / s) (Ioi 0) :=
      Real.continuous_exp.continuousOn.div continuousOn_id fun _ hs ↦ ne_of_gt hs
    have hcont_at : ContinuousAt (fun s : ℝ ↦ Real.exp s / s) u :=
      hcont.continuousAt (Ioi_mem_nhds hpos)
    have hsm : StronglyMeasurableAtFilter (fun s : ℝ ↦ Real.exp s / s) (𝓝 u) volume :=
      (Measurable.stronglyMeasurable (by fun_prop)).stronglyMeasurableAtFilter
    have hint : IntervalIntegrable (fun s : ℝ ↦ Real.exp s / s) volume 1 u := by
      refine ContinuousOn.intervalIntegrable (hcont.mono fun s hs ↦ ?_)
      rcases le_total (1 : ℝ) u with h1u | hu1
      · rw [Set.uIcc_of_le h1u] at hs; exact zero_lt_one.trans_le hs.1
      · rw [Set.uIcc_comm, Set.uIcc_of_le hu1] at hs; exact hpos.trans_le hs.1
    exact ((intervalIntegral.integral_hasDerivAt_right hint hsm hcont_at).const_add
      (ei 1)).congr_of_eventuallyEq hev

private lemma integrableOn_exp_neg_sq_Ioi :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(t ^ 2))) (Ioi 0) := by
  have h : IntegrableOn (fun t : ℝ ↦ Real.exp (-1 * t ^ 2)) (Ioi 0) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).integrableOn
  exact h.congr_fun (fun t _ ↦ by ring_nf) measurableSet_Ioi

private lemma integrableOn_goodwinStaton {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(t ^ 2)) / (t + x)) (Ioi 0) := by
  refine (integrableOn_exp_neg_sq_Ioi.const_mul x⁻¹).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have htx : 0 < t + x := by linarith
  rw [Real.norm_of_nonneg (div_nonneg (Real.exp_nonneg _) htx.le), div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ htx hx).mpr (by linarith)) (Real.exp_nonneg _)

private lemma hasDerivAt_goodwinStaton_F {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ ↦ -(Real.exp (-(t ^ 2)) / (t + x) ^ 2)) (Ioi 0) ∧
      HasDerivAt (fun u : ℝ ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-(t ^ 2)) / (t + u))
        (∫ t in Ioi (0 : ℝ), -(Real.exp (-(t ^ 2)) / (t + x) ^ 2)) x := by
  have hs : Ioi (x / 2) ∈ 𝓝 x := isOpen_Ioi.mem_nhds (show x / 2 < x by linarith)
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun u t ↦ Real.exp (-(t ^ 2)) / (t + u))
    (F' := fun u t ↦ -(Real.exp (-(t ^ 2)) / (t + u) ^ 2))
    hs
    (Eventually.of_forall fun u ↦ Measurable.aestronglyMeasurable (by fun_prop))
    (integrableOn_goodwinStaton hx)
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    (integrableOn_exp_neg_sq_Ioi.const_mul (4 / x ^ 2)) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) u (hu : x / 2 < u)
    have htu : x / 2 < t + u := by linarith
    have hsq : x ^ 2 / 4 ≤ (t + u) ^ 2 := by nlinarith
    rw [norm_neg, Real.norm_of_nonneg (div_nonneg (Real.exp_nonneg _) (sq_nonneg _)),
      div_eq_mul_inv, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
    calc ((t + u) ^ 2)⁻¹ ≤ (x ^ 2 / 4)⁻¹ := inv_anti₀ (by positivity) hsq
      _ = 4 / x ^ 2 := by ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) u (hu : x / 2 < u)
    have htu : t + u ≠ 0 := by linarith
    have hinv : HasDerivAt (fun v : ℝ ↦ (t + v)⁻¹) (-1 / (t + u) ^ 2) u :=
      ((hasDerivAt_id' u).const_add t).inv htu
    refine ((hinv.const_mul (Real.exp (-(t ^ 2)))).congr_of_eventuallyEq
      (Eventually.of_forall fun v ↦ (div_eq_mul_inv _ _).symm)).congr_deriv ?_
    ring

private lemma tendsto_exp_neg_sq_add_div_zero (x : ℝ) :
    Tendsto (fun R : ℝ ↦ Real.exp (-(R ^ 2)) / (R + x)) atTop (𝓝 0) := by
  have hexp : Tendsto (fun R : ℝ ↦ Real.exp (-(R ^ 2))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_pow_atTop two_ne_zero)
  refine squeeze_zero' ?_ ?_ hexp
  · filter_upwards [eventually_ge_atTop (max 1 (1 - x))] with R hR
    have hRx : 1 ≤ R + x := by linarith [le_max_right 1 (1 - x)]
    exact div_nonneg (Real.exp_nonneg _) (by positivity)
  · filter_upwards [eventually_ge_atTop (max 1 (1 - x))] with R hR
    have hRx : 1 ≤ R + x := by linarith [le_max_right 1 (1 - x)]
    exact div_le_self (Real.exp_nonneg _) hRx

private lemma goodwinStaton_ode_rhs {x : ℝ} (hx : 0 < x) :
    2 * x * (∫ t in Ioi (0 : ℝ), Real.exp (-(t ^ 2)) / (t + x)) +
      (∫ t in Ioi (0 : ℝ), -(Real.exp (-(t ^ 2)) / (t + x) ^ 2)) =
        Real.sqrt Real.pi - 1 / x := by
  let F : ℝ → ℝ := fun t ↦ Real.exp (-(t ^ 2)) / (t + x)
  let F' : ℝ → ℝ := fun t ↦ -(Real.exp (-(t ^ 2)) / (t + x) ^ 2)
  let K' : ℝ → ℝ := fun t ↦ -(2 * t * (t + x) + 1) * Real.exp (-(t ^ 2)) / (t + x) ^ 2
  have hF_int : IntegrableOn F (Ioi 0) := integrableOn_goodwinStaton hx
  have hF'_int : IntegrableOn F' (Ioi 0) := (hasDerivAt_goodwinStaton_F hx).1
  have h2_int : IntegrableOn (fun t : ℝ ↦ 2 * Real.exp (-(t ^ 2))) (Ioi 0) :=
    integrableOn_exp_neg_sq_Ioi.const_mul 2
  have hK'_eq : ∀ t ∈ Ioi (0 : ℝ),
      K' t = (2 * x * F t + F' t) - 2 * Real.exp (-(t ^ 2)) := by
    intro t (ht : 0 < t)
    have htx : t + x ≠ 0 := by linarith
    dsimp [K', F, F']
    field_simp [htx]
    ring
  have hcomb_int : IntegrableOn (fun t : ℝ ↦ (2 * x * F t + F' t) - 2 * Real.exp (-(t ^ 2)))
      (Ioi 0) :=
    ((hF_int.const_mul (2 * x)).add hF'_int).sub h2_int
  have hK'_int : IntegrableOn K' (Ioi 0) :=
    hcomb_int.congr_fun (fun t ht ↦ (hK'_eq t ht).symm) measurableSet_Ioi
  have hlim1 : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R, K' t) atTop (𝓝 (∫ t in Ioi 0, K' t)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hK'_int tendsto_id
  have hlim2 : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R, K' t) atTop (𝓝 (-(1 / x))) := by
    have hlimF := (tendsto_exp_neg_sq_add_div_zero x).sub_const (1 / x)
    rw [zero_sub] at hlimF
    refine hlimF.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) R, HasDerivAt F (K' t) t := by
      intro t ht
      rw [Set.uIcc_of_le hR] at ht
      have htx : t + x ≠ 0 := by linarith [ht.1]
      have hd1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-(u ^ 2)))
          (Real.exp (-(t ^ 2)) * (-2 * t)) t := by
        have hd_sq : HasDerivAt (fun u : ℝ ↦ -(u ^ 2)) (-2 * t) t :=
          ((hasDerivAt_pow 2 t).const_mul (-1 : ℝ)).congr_of_eventuallyEq
            (Eventually.of_forall fun u ↦ by dsimp; ring) |>.congr_deriv (by ring)
        exact hd_sq.exp
      have hd2 : HasDerivAt (fun u : ℝ ↦ (u + x)⁻¹) (-1 / (t + x) ^ 2) t :=
        ((hasDerivAt_id' t).add_const x).inv htx
      refine ((hd1.mul hd2).congr_of_eventuallyEq
        (Eventually.of_forall fun u ↦ (div_eq_mul_inv _ _).symm)).congr_deriv ?_
      dsimp [K']
      field_simp [htx]
      ring
    have hint_0R : IntervalIntegrable K' volume 0 R :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr
        (hK'_int.mono_set Ioc_subset_Ioi_self)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_0R]
    dsimp [F]
    simp only [neg_zero, sq, mul_zero, Real.exp_zero, zero_add]
  have hK'_val : ∫ t in Ioi (0 : ℝ), K' t = -(1 / x) := tendsto_nhds_unique hlim1 hlim2
  have h2_val : ∫ t in Ioi (0 : ℝ), 2 * Real.exp (-(t ^ 2)) = Real.sqrt Real.pi := by
    have hg : ∫ t in Ioi (0 : ℝ), Real.exp (-(t ^ 2)) = Real.sqrt Real.pi / 2 := by
      have h1 := integral_gaussian_Ioi (1 : ℝ)
      simp only [div_one, neg_mul, one_mul] at h1
      exact h1
    rw [integral_const_mul, hg]
    ring
  have h_eq : ∫ t in Ioi (0 : ℝ), K' t =
      ∫ t in Ioi (0 : ℝ), ((2 * x * F t + F' t) - 2 * Real.exp (-(t ^ 2))) :=
    setIntegral_congr_fun measurableSet_Ioi hK'_eq
  have h1 : ∫ t in Ioi (0 : ℝ), ((2 * x * F t + F' t) - 2 * Real.exp (-(t ^ 2))) =
      (∫ t in Ioi (0 : ℝ), (2 * x * F t + F' t)) -
        ∫ t in Ioi (0 : ℝ), 2 * Real.exp (-(t ^ 2)) :=
    integral_sub ((hF_int.const_mul (2 * x)).add hF'_int) h2_int
  have h2 : ∫ t in Ioi (0 : ℝ), (2 * x * F t + F' t) =
      (∫ t in Ioi (0 : ℝ), 2 * x * F t) + ∫ t in Ioi (0 : ℝ), F' t :=
    integral_add (hF_int.const_mul (2 * x)) hF'_int
  rw [h_eq, h1, h2, integral_const_mul] at hK'_val
  linarith

private lemma ei_puiseux_tail_bound {u : ℝ} (hu : |u| ≤ 1) :
    ‖∑' n : ℕ, u ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ))‖ ≤
      |u| * Real.exp 1 := by
  have hexp_sum : Summable (fun n : ℕ ↦ (1 : ℝ) / (n.factorial : ℝ)) := by
    simpa [one_pow] using (hasSum_exp_series 1).summable
  have hterm : ∀ n : ℕ,
      ‖u ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ))‖ ≤
        |u| * ((1 : ℝ) / (n.factorial : ℝ)) := by
    intro n
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_mul, Nat.abs_cast, Nat.abs_cast, pow_succ']
    have hpow : |u| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg u) hu
    have hden : (n.factorial : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ) := by
      have h1 : (n.factorial : ℝ) ≤ ((n + 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (Nat.le_succ n)
      calc (n.factorial : ℝ) ≤ ((n + 1).factorial : ℝ) := h1
        _ = 1 * ((n + 1).factorial : ℝ) := (one_mul _).symm
        _ ≤ ((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ) := by
            gcongr; exact_mod_cast Nat.succ_pos n
    calc |u| * |u| ^ n / (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ))
      _ ≤ |u| * 1 / (n.factorial : ℝ) := by gcongr
      _ = |u| * (1 / (n.factorial : ℝ)) := by ring
  have hsum_u :
      Summable (fun n : ℕ ↦
        ‖u ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ))‖) :=
    (hexp_sum.mul_left |u|).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  have hle := (norm_tsum_le_tsum_norm hsum_u).trans
    (hsum_u.tsum_le_tsum hterm (hexp_sum.mul_left |u|))
  have hexp_eq : ∑' n : ℕ, (n.factorial : ℝ)⁻¹ = Real.exp 1 := by
    simpa [one_pow, one_div] using (hasSum_exp_series 1).tsum_eq
  simpa [tsum_mul_left, one_div, hexp_eq] using hle

private lemma tendsto_ei_puiseux_tail :
    Tendsto (fun u : ℝ ↦ ∑' n : ℕ, u ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ)))
      (𝓝 0) (𝓝 0) := by
  have hdom : Tendsto (fun u : ℝ ↦ |u| * Real.exp 1) (𝓝 0) (𝓝 0) := by
    have h0 := (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mul_const (Real.exp 1)
    simpa using h0
  refine squeeze_zero_norm' ?_ hdom
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with u hu
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hu
  exact ei_puiseux_tail_bound hu.le

private lemma goodwinStaton_limit_F :
    Tendsto (fun x : ℝ ↦ (∫ t in Ioi (0 : ℝ), Real.exp (-(t ^ 2)) / (t + x)) + Real.log x)
      (𝓝[>] 0) (𝓝 (-(1 / 2 : ℝ) * Real.eulerMascheroniConstant)) := by
  have hIoc_lim :
      Tendsto (fun x : ℝ ↦ ∫ t in Ioc (0 : ℝ) 1, (Real.exp (-(t ^ 2)) - 1) / (t + x))
        (𝓝[>] 0) (𝓝 (∫ t in Ioc (0 : ℝ) 1, (Real.exp (-(t ^ 2)) - 1) / t)) := by
    have htend_ae : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) 1)),
        Tendsto (fun x : ℝ ↦ (Real.exp (-(t ^ 2)) - 1) / (t + x)) (𝓝[>] 0)
          (𝓝 ((Real.exp (-(t ^ 2)) - 1) / t)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hadd : Tendsto (fun x : ℝ ↦ t + x) (𝓝[>] 0) (𝓝 t) := by
        simpa using (tendsto_const_nhds (x := t)).add
          (continuousWithinAt_id (x := (0 : ℝ)) (s := Ioi 0))
      exact tendsto_const_nhds.div hadd ht.1.ne'
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ : ℝ ↦ (1 : ℝ)) (Eventually.of_forall fun _ ↦
        Measurable.aestronglyMeasurable (by fun_prop)) ?_
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) htend_ae
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have h1 : Real.exp (-(t ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg t))
    have h2 : 1 - t ^ 2 ≤ Real.exp (-(t ^ 2)) := by linarith [Real.add_one_le_exp (-(t ^ 2))]
    have htx : 0 < t + x := by linarith [ht.1]
    have hnonpos : (Real.exp (-(t ^ 2)) - 1) / (t + x) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) htx.le
    rw [Real.norm_of_nonpos hnonpos, ← neg_div, neg_sub, div_le_one htx]
    have hsq : t ^ 2 ≤ t := by nlinarith [ht.1, ht.2]
    linarith
  have hIoi_lim :
      Tendsto (fun x : ℝ ↦ ∫ t in Ioi (1 : ℝ), Real.exp (-(t ^ 2)) / (t + x))
        (𝓝[>] 0) (𝓝 (∫ t in Ioi (1 : ℝ), Real.exp (-(t ^ 2)) / t)) := by
    have htend_ae : ∀ᵐ t ∂(volume.restrict (Ioi (1 : ℝ))),
        Tendsto (fun x : ℝ ↦ Real.exp (-(t ^ 2)) / (t + x)) (𝓝[>] 0)
          (𝓝 (Real.exp (-(t ^ 2)) / t)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
      have hadd : Tendsto (fun x : ℝ ↦ t + x) (𝓝[>] 0) (𝓝 t) := by
        simpa using (tendsto_const_nhds (x := t)).add
          (continuousWithinAt_id (x := (0 : ℝ)) (s := Ioi 0))
      exact tendsto_const_nhds.div hadd (by linarith)
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t : ℝ ↦ Real.exp (-(t ^ 2))) (Eventually.of_forall fun _ ↦
        Measurable.aestronglyMeasurable (by fun_prop)) ?_
      (integrableOn_exp_neg_sq_Ioi.mono_set (Ioi_subset_Ioi zero_le_one)) htend_ae
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    have htx : 1 ≤ t + x := by linarith
    rw [Real.norm_of_nonneg (div_nonneg (Real.exp_nonneg _) (by positivity))]
    exact div_le_self (Real.exp_nonneg _) htx
  have hlog1_lim : Tendsto (fun x : ℝ ↦ Real.log (1 + x)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ (1 : ℝ) + x) (𝓝 0) (𝓝 1) := by
      have hc : Continuous (fun x : ℝ ↦ (1 : ℝ) + x) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto
    simpa [Real.log_one, Function.comp_def] using
      ((Real.continuousAt_log one_ne_zero).tendsto.comp h1).mono_left nhdsWithin_le_nhds
  have hIoc_eval :
      ∫ t in Ioc (0 : ℝ) 1, (Real.exp (-(t ^ 2)) - 1) / t =
        -(1 / 2 : ℝ) * ∫ u in (0 : ℝ)..1, (1 - Real.exp (-u)) / u := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    have hcomp := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (a := 0) (b := 1) (f := fun t : ℝ ↦ t ^ 2) (f' := fun t : ℝ ↦ 2 * t)
      (g := fun u : ℝ ↦ (Real.exp (-u) - 1) / u)
      (continuous_pow 2).continuousOn
      (fun t _ ↦ (hasDerivAt_pow 2 t).congr_deriv (by ring))
      (fun t ht ↦ by rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at ht; linarith [ht.1])
    simp only [zero_pow two_ne_zero, one_pow] at hcomp
    have hcongr1 : (∫ t in (0 : ℝ)..1, (Real.exp (-(t ^ 2)) - 1) / t) =
        (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, ((Real.exp (-(t ^ 2)) - 1) / t ^ 2) * (2 * t) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      by_cases ht0 : t = 0
      · subst ht0; simp
      · field_simp [ht0]
    have hcongr2 : (∫ u in (0 : ℝ)..1, (Real.exp (-u) - 1) / u) =
        -∫ u in (0 : ℝ)..1, (1 - Real.exp (-u)) / u := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun u _ ↦ by ring
    rw [hcongr1, show (fun t : ℝ ↦ ((Real.exp (-(t ^ 2)) - 1) / t ^ 2) * (2 * t)) =
      (fun t : ℝ ↦ ((fun u : ℝ ↦ (Real.exp (-u) - 1) / u) ∘ (fun t : ℝ ↦ t ^ 2)) t * (2 * t))
      from rfl, hcomp, hcongr2]
    ring
  have hIoi_eval :
      ∫ t in Ioi (1 : ℝ), Real.exp (-(t ^ 2)) / t = -(1 / 2 : ℝ) * ei (-1) := by
    have hIoi_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-(t ^ 2)) / t) (Ioi 1) := by
      refine (integrableOn_exp_neg_sq_Ioi.mono_set (Ioi_subset_Ioi zero_le_one)).mono'
        (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
      rw [Real.norm_of_nonneg (div_nonneg (Real.exp_nonneg _) (by linarith))]
      exact div_le_self (Real.exp_nonneg _) ht.le
    have hlim_sq : Tendsto (fun R : ℝ ↦ ∫ t in (1 : ℝ)..R, Real.exp (-(t ^ 2)) / t) atTop
        (𝓝 (∫ t in Ioi (1 : ℝ), Real.exp (-(t ^ 2)) / t)) :=
      intervalIntegral_tendsto_integral_Ioi 1 hIoi_int tendsto_id
    have hE1_lim : Tendsto (fun R : ℝ ↦ (1 / 2 : ℝ) * ∫ u in (1 : ℝ)..R ^ 2, Real.exp (-u) / u)
        atTop (𝓝 ((1 / 2 : ℝ) * ∫ u in Ioi (1 : ℝ), Real.exp (-u) / u)) :=
      (intervalIntegral_tendsto_integral_Ioi 1 (Real.integrableOn_exp_neg_div_Ioi zero_lt_one)
        (tendsto_pow_atTop two_ne_zero)).const_mul (1 / 2 : ℝ)
    have hlim_eq : Tendsto (fun R : ℝ ↦ ∫ t in (1 : ℝ)..R, Real.exp (-(t ^ 2)) / t) atTop
        (𝓝 ((1 / 2 : ℝ) * ∫ u in Ioi (1 : ℝ), Real.exp (-u) / u)) := by
      refine hE1_lim.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      have hcomp := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
        (a := 1) (b := R) (f := fun t : ℝ ↦ t ^ 2) (f' := fun t : ℝ ↦ 2 * t)
        (g := fun u : ℝ ↦ Real.exp (-u) / u)
        (continuous_pow 2).continuousOn
        (fun t _ ↦ (hasDerivAt_pow 2 t).congr_deriv (by ring))
        (fun t ht ↦ by rw [min_eq_left hR] at ht; linarith [ht.1])
      simp only [one_pow] at hcomp
      rw [← hcomp, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hR] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      dsimp; field_simp [ht0]
    have hval := tendsto_nhds_unique hlim_sq hlim_eq
    rw [← Real.expIntegralE1_apply] at hval
    have hei1 : ei (-1) = -Real.expIntegralE1 1 := by
      simpa using ei_eq_neg_expIntegralE1_neg (by norm_num : (-1 : ℝ) < 0)
    linarith
  have hsum_lim := (hIoc_lim.add hlog1_lim).add hIoi_lim
  have htarget :
      (∫ t in Ioc (0 : ℝ) 1, (Real.exp (-(t ^ 2)) - 1) / t) + 0 +
        (∫ t in Ioi (1 : ℝ), Real.exp (-(t ^ 2)) / t) =
        -(1 / 2 : ℝ) * Real.eulerMascheroniConstant := by
    rw [hIoc_eval, hIoi_eval, eulerMascheroniConstant_eq_integral_add_ei_neg_one]
    ring
  rw [htarget] at hsum_lim
  refine hsum_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  have hIoc_full : IntegrableOn (fun t : ℝ ↦ Real.exp (-(t ^ 2)) / (t + x)) (Ioc 0 1) :=
    (integrableOn_goodwinStaton hx).mono_set Ioc_subset_Ioi_self
  have hIoi_full : IntegrableOn (fun t : ℝ ↦ Real.exp (-(t ^ 2)) / (t + x)) (Ioi 1) :=
    (integrableOn_goodwinStaton hx).mono_set (Ioi_subset_Ioi zero_le_one)
  have h1_int : IntegrableOn (fun t : ℝ ↦ 1 / (t + x)) (Ioc 0 1) := by
    refine (integrableOn_const (C := x⁻¹) (hs := measure_Ioc_lt_top.ne)).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have htx : 0 < t + x := by linarith [ht.1]
    rw [Real.norm_of_nonneg (one_div_nonneg.mpr htx.le), one_div]
    exact (inv_le_inv₀ htx hx).mpr (by linarith [ht.1])
  have hdiff_int : IntegrableOn (fun t : ℝ ↦ (Real.exp (-(t ^ 2)) - 1) / (t + x)) (Ioc 0 1) :=
    ((hIoc_full.sub h1_int).congr_fun (fun t _ ↦ by dsimp; ring) measurableSet_Ioc)
  have hlog_eval : ∫ t in Ioc (0 : ℝ) 1, 1 / (t + x) = Real.log (1 + x) - Real.log x := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ ↦ Real.log (u + x)) (1 / (t + x)) t := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have htx : t + x ≠ 0 := by linarith [ht.1]
      exact (((hasDerivAt_id' t).add_const x).log htx).congr_deriv (by ring)
    have hint : IntervalIntegrable (fun t : ℝ ↦ 1 / (t + x)) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr h1_int
    simpa [zero_add, add_comm] using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hsplit : ∫ t in Ioi (0 : ℝ), Real.exp (-(t ^ 2)) / (t + x) =
      (∫ t in Ioc (0 : ℝ) 1, Real.exp (-(t ^ 2)) / (t + x)) +
        ∫ t in Ioi (1 : ℝ), Real.exp (-(t ^ 2)) / (t + x) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hIoc_full hIoi_full]
  have hsplit1 : ∫ t in Ioc (0 : ℝ) 1, Real.exp (-(t ^ 2)) / (t + x) =
      (∫ t in Ioc (0 : ℝ) 1, (Real.exp (-(t ^ 2)) - 1) / (t + x)) +
        ∫ t in Ioc (0 : ℝ) 1, 1 / (t + x) := by
    rw [← integral_add hdiff_int h1_int]
    exact setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by ring
  rw [hsplit, hsplit1, hlog_eval]
  ring

/-- The **Goodwin–Staton integral** (`main.tex`, Section 1, line 130; DLMF 7.5.13): for $x > 0$,
$\int_0^\infty \frac{e^{-t^2}}{t+x}\,dt =
e^{-x^2}\sqrt{\pi}\int_0^x e^{t^2}\,dt - \frac{1}{2}e^{-x^2}\mathrm{Ei}(x^2)$. -/
theorem goodwinStaton_integral {x : ℝ} (hx : 0 < x) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-(t ^ 2)) / (t + x)) =
      Real.exp (-(x ^ 2)) * Real.sqrt Real.pi * (∫ t in (0 : ℝ)..x, Real.exp (t ^ 2)) -
        (1 / 2 : ℝ) * Real.exp (-(x ^ 2)) * ei (x ^ 2) := by
  let F : ℝ → ℝ := fun u ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-(t ^ 2)) / (t + u)
  let G : ℝ → ℝ := fun u ↦ Real.exp (u ^ 2) * F u
  let H : ℝ → ℝ := fun u ↦
    Real.sqrt Real.pi * (∫ t in (0 : ℝ)..u, Real.exp (t ^ 2)) - (1 / 2 : ℝ) * ei (u ^ 2)
  have hderiv_eq : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivAt G (Real.exp (u ^ 2) * (Real.sqrt Real.pi - 1 / u)) u ∧
        HasDerivAt H (Real.exp (u ^ 2) * (Real.sqrt Real.pi - 1 / u)) u := by
    intro u (hu : 0 < u)
    have hF_d := (hasDerivAt_goodwinStaton_F hu).2
    have hsq_d : HasDerivAt (fun v : ℝ ↦ v ^ 2) (2 * u) u :=
      (hasDerivAt_pow 2 u).congr_deriv (by ring)
    have hexp_d : HasDerivAt (fun v : ℝ ↦ Real.exp (v ^ 2)) (Real.exp (u ^ 2) * (2 * u)) u :=
      hsq_d.exp
    have hG_d : HasDerivAt G (Real.exp (u ^ 2) * (Real.sqrt Real.pi - 1 / u)) u := by
      refine (hexp_d.mul hF_d).congr_deriv ?_
      calc Real.exp (u ^ 2) * (2 * u) * F u + Real.exp (u ^ 2) *
              (∫ t in Ioi (0 : ℝ), -(Real.exp (-(t ^ 2)) / (t + u) ^ 2))
        _ = Real.exp (u ^ 2) * (2 * u * F u +
              (∫ t in Ioi (0 : ℝ), -(Real.exp (-(t ^ 2)) / (t + u) ^ 2))) := by ring
        _ = Real.exp (u ^ 2) * (Real.sqrt Real.pi - 1 / u) := by
            rw [goodwinStaton_ode_rhs hu]
    have hint_d : HasDerivAt (fun v : ℝ ↦ ∫ t in (0 : ℝ)..v, Real.exp (t ^ 2))
        (Real.exp (u ^ 2)) u := by
      have hc : Continuous (fun t : ℝ ↦ Real.exp (t ^ 2)) :=
        Real.continuous_exp.comp (continuous_pow 2)
      exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 u)
        (hc.stronglyMeasurableAtFilter volume (𝓝 u)) hc.continuousAt
    have hei_d : HasDerivAt (fun v : ℝ ↦ ei (v ^ 2)) (Real.exp (u ^ 2) / u ^ 2 * (2 * u)) u :=
      HasDerivAt.comp (h := fun v : ℝ ↦ v ^ 2) u (hasDerivAt_ei (pow_ne_zero 2 hu.ne')) hsq_d
    have hH_d : HasDerivAt H (Real.exp (u ^ 2) * (Real.sqrt Real.pi - 1 / u)) u := by
      refine ((hint_d.const_mul (Real.sqrt Real.pi)).sub
        (hei_d.const_mul (1 / 2 : ℝ))).congr_deriv ?_
      field_simp [hu.ne']
    exact ⟨hG_d, hH_d⟩
  obtain ⟨C, hC⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun u hu ↦ ((hderiv_eq u hu).1.sub (hderiv_eq u hu).2).differentiableAt.differentiableWithinAt)
    (fun u hu ↦ by
      have hd := (hderiv_eq u hu).1.sub (hderiv_eq u hu).2
      simpa using hd.deriv)
  have hG_lim : Tendsto (fun u : ℝ ↦ G u + Real.log u) (𝓝[>] 0)
      (𝓝 (-(1 / 2 : ℝ) * Real.eulerMascheroniConstant)) := by
    have hF_lim := goodwinStaton_limit_F
    have hexp0 : Tendsto (fun u : ℝ ↦ Real.exp (u ^ 2) - 1) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun u : ℝ ↦ Real.exp (u ^ 2) - 1) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hmul_log : Tendsto (fun u : ℝ ↦ (Real.exp (u ^ 2) - 1) * Real.log u) (𝓝[>] 0) (𝓝 0) := by
      have hml : Tendsto (fun u : ℝ ↦ u * Real.log u) (𝓝[>] 0) (𝓝 0) := by
        simpa using (Real.continuous_mul_log.continuousAt (x := 0)).tendsto.mono_left
          nhdsWithin_le_nhds
      have h0 : Tendsto (fun u : ℝ ↦ ((Real.exp (u ^ 2) - 1) / u) * (u * Real.log u))
          (𝓝[>] 0) (𝓝 (0 * 0)) := by
        have hquo : Tendsto (fun u : ℝ ↦ (Real.exp (u ^ 2) - 1) / u) (𝓝[>] 0) (𝓝 0) := by
          have hd : HasDerivAt (fun u : ℝ ↦ Real.exp (u ^ 2)) 0 (0 : ℝ) := by
            have hsq0 : HasDerivAt (fun u : ℝ ↦ u ^ 2) 0 (0 : ℝ) := by
              simpa using hasDerivAt_pow 2 (0 : ℝ)
            simpa using hsq0.exp
          have hsl := hd.tendsto_slope_zero_right
          simp only [sq, Real.exp_zero, zero_pow two_ne_zero] at hsl
          exact hsl.congr fun u ↦ by dsimp [slope]; simp only [zero_add, sq]; ring
        exact hquo.mul hml
      rw [zero_mul] at h0
      refine h0.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
      field_simp [hu.ne']
    have hcomb := ((hexp0.mul hF_lim).sub hmul_log).add hF_lim
    simp only [zero_mul, sub_zero, zero_add] at hcomb
    refine hcomb.congr (fun u ↦ by dsimp [G]; ring)
  have hH_lim : Tendsto (fun u : ℝ ↦ H u + Real.log u) (𝓝[>] 0)
      (𝓝 (-(1 / 2 : ℝ) * Real.eulerMascheroniConstant)) := by
    have hint0 : Tendsto (fun u : ℝ ↦ Real.sqrt Real.pi * ∫ t in (0 : ℝ)..u, Real.exp (t ^ 2))
        (𝓝[>] 0) (𝓝 0) := by
      have hlim_int : Tendsto (fun u : ℝ ↦ ∫ t in (0 : ℝ)..u, Real.exp (t ^ 2)) (𝓝[>] 0) (𝓝 0) := by
        have hdom_u : Tendsto (fun u : ℝ ↦ u * Real.exp 1) (𝓝[>] 0) (𝓝 0) := by
          simpa using (continuousWithinAt_id (x := (0 : ℝ)) (s := Ioi 0)).tendsto.mul_const
            (Real.exp 1)
        refine squeeze_zero_norm' ?_ hdom_u
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := Real.exp 1)
          fun t ht ↦ ?_).trans (le_of_eq (by rw [sub_zero, abs_of_nonneg hu.1.le]; ring))
        rw [Set.uIoc_of_le hu.1.le] at ht
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_exp.mpr (by nlinarith [ht.1, ht.2, hu.2])
      simpa using hlim_int.const_mul (Real.sqrt Real.pi)
    have htail0 :
        Tendsto (fun u : ℝ ↦
          ∑' n : ℕ, (u ^ 2) ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ)))
          (𝓝[>] 0) (𝓝 0) := by
      have hsq : Tendsto (fun u : ℝ ↦ u ^ 2) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous (fun u : ℝ ↦ u ^ 2) := continuous_pow 2
        simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      exact tendsto_ei_puiseux_tail.comp hsq
    have hcomb := (hint0.sub_const ((1 / 2 : ℝ) * Real.eulerMascheroniConstant)).sub
      (htail0.const_mul (1 / 2 : ℝ))
    rw [show (0 : ℝ) - (1 / 2 : ℝ) * Real.eulerMascheroniConstant - (1 / 2 : ℝ) * 0 =
      -(1 / 2 : ℝ) * Real.eulerMascheroniConstant by ring] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    dsimp [H]
    rw [ei_puiseux_representation (pow_ne_zero 2 hu.ne'), abs_of_pos (sq_pos_of_pos hu),
      Real.log_pow]
    push_cast
    ring
  have hdiff_lim : Tendsto (fun u : ℝ ↦ G u - H u) (𝓝[>] 0) (𝓝 0) := by
    have h := hG_lim.sub hH_lim
    rw [sub_self] at h
    exact h.congr (fun u ↦ by ring)
  have hC_lim : Tendsto (fun u : ℝ ↦ G u - H u) (𝓝[>] 0) (𝓝 C) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
      exact (hC u hu).symm)
  have hC0 : C = 0 := tendsto_nhds_unique hC_lim hdiff_lim
  have hCx : G x - H x = C := hC x hx
  have hGH : G x = H x := by linarith
  calc F x = Real.exp (-(x ^ 2)) * G x := by
        dsimp [G]
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ = Real.exp (-(x ^ 2)) * H x := by rw [hGH]
    _ = Real.exp (-(x ^ 2)) * Real.sqrt Real.pi * (∫ t in (0 : ℝ)..x, Real.exp (t ^ 2)) -
          (1 / 2 : ℝ) * Real.exp (-(x ^ 2)) * ei (x ^ 2) := by
        dsimp [H]; ring

/-- Strict monotonicity of $\mathrm{Ei}$ on $(0, \infty)$. -/
theorem strictMonoOn_ei_Ioi : StrictMonoOn ei (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · intro u (hu : 0 < u)
    exact (hasDerivAt_ei hu.ne').continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Ioi] at hu
    have hu' : 0 < u := hu
    rw [(hasDerivAt_ei hu'.ne').deriv]
    exact div_pos (Real.exp_pos u) hu'

/-- Existence and uniqueness of the **Ramanujan–Soldner constant** $\mu > 1$, the unique zero
of $\mathrm{Ei}(\log \mu) = 0$ on $(1, \infty)$ (`main.tex`, Section 1, lines 134–140). -/
theorem existsUnique_ramanujanSoldner :
    ∃! μ : ℝ, 1 < μ ∧ ei (Real.log μ) = 0 := by
  have he_lt : Real.exp (-3) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have he_pos : 0 < Real.exp (-3) := Real.exp_pos (-3)
  have hcont : ContinuousOn ei (Icc (Real.exp (-3)) 1) := by
    intro u hu
    exact (hasDerivAt_ei (he_pos.trans_le hu.1).ne').continuousAt.continuousWithinAt
  have hei_hi : 0 < ei 1 := by
    rw [ei_one]
    have hgamma := Real.one_half_lt_eulerMascheroniConstant
    have hsum : 0 ≤ ∑' n : ℕ, (1 : ℝ) / (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ)) :=
      tsum_nonneg fun _ ↦ by positivity
    linarith
  have hei_lo : ei (Real.exp (-3)) < 0 := by
    rw [ei_puiseux_representation he_pos.ne', abs_of_pos he_pos, Real.log_exp]
    have hgamma := Real.eulerMascheroniConstant_lt_two_thirds
    have hS_le :
        ∑' n : ℕ, Real.exp (-3) ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ)) ≤
          Real.exp (-3) * Real.exp 1 := by
      have hb := ei_puiseux_tail_bound (u := Real.exp (-3))
        (by rw [abs_of_pos he_pos]; exact he_lt.le)
      rw [abs_of_pos he_pos] at hb
      exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hb)
    have hexp_neg2 : Real.exp (-3) * Real.exp 1 = Real.exp (-2) := by
      rw [← Real.exp_add]; norm_num
    have hexp_bound : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  obtain ⟨u₀, hu₀, hei_u₀⟩ := intermediate_value_Icc he_lt.le hcont ⟨hei_lo.le, hei_hi.le⟩
  have hu₀_pos : 0 < u₀ := he_pos.trans_le hu₀.1
  refine ⟨Real.exp u₀, ⟨Real.one_lt_exp_iff.mpr hu₀_pos, by simpa [Real.log_exp] using hei_u₀⟩,
    ?_⟩
  intro μ ⟨hμ, hei_μ⟩
  have hlog_eq : Real.log μ = u₀ := by
    rcases lt_trichotomy (Real.log μ) u₀ with hlt | heq | hgt
    · exact absurd (strictMonoOn_ei_Ioi (Real.log_pos hμ) hu₀_pos hlt) (by linarith)
    · exact heq
    · exact absurd (strictMonoOn_ei_Ioi hu₀_pos (Real.log_pos hμ) hgt) (by linarith)
  calc μ = Real.exp (Real.log μ) := (Real.exp_log (zero_lt_one.trans hμ)).symm
    _ = Real.exp u₀ := by rw [hlog_eq]

/-- The **Ramanujan–Soldner constant** $\mu > 1$, characterized uniquely by
$\mathrm{Ei}(\log \mu) = 0$ (`main.tex`, Section 1, lines 134–140). -/
@[expose] noncomputable def ramanujanSoldner : ℝ :=
  Classical.choose existsUnique_ramanujanSoldner.exists

/-- Definitional unfolding lemma for `ramanujanSoldner`. -/
lemma ramanujanSoldner_def :
    ramanujanSoldner = Classical.choose existsUnique_ramanujanSoldner.exists := rfl

/-- Lower bound $\mu > 1$ for the Ramanujan–Soldner constant. -/
theorem ramanujanSoldner_gt_one : 1 < ramanujanSoldner :=
  (Classical.choose_spec existsUnique_ramanujanSoldner.exists).1

/-- Defining equation $\mathrm{Ei}(\log \mu) = 0$ of the Ramanujan–Soldner constant. -/
theorem ei_log_ramanujanSoldner : ei (Real.log ramanujanSoldner) = 0 :=
  (Classical.choose_spec existsUnique_ramanujanSoldner.exists).2

/-- Uniqueness of the Ramanujan–Soldner constant on $(1, \infty)$. -/
theorem ramanujanSoldner_unique {μ : ℝ} (hμ : 1 < μ) (h0 : ei (Real.log μ) = 0) :
    μ = ramanujanSoldner :=
  existsUnique_ramanujanSoldner.unique ⟨hμ, h0⟩
    ⟨ramanujanSoldner_gt_one, ei_log_ramanujanSoldner⟩

/-- Section 1 identities (`main.tex`, lines 134 and 138): for every $x > 1$, the logarithmic
integral $\mathrm{li}(x) := \int_\mu^x \frac{1}{\log t}\,dt$ satisfies
$\int_\mu^x \frac{1}{\log t}\,dt = \mathrm{Ei}(\log x)$. -/
theorem integral_ramanujanSoldner_inv_log_eq_ei_log {x : ℝ} (hx : 1 < x) :
    (∫ t in ramanujanSoldner..x, (Real.log t)⁻¹) = ei (Real.log x) := by
  have hderiv : ∀ t ∈ uIcc ramanujanSoldner x,
      HasDerivAt (fun u : ℝ ↦ ei (Real.log u)) (Real.log t)⁻¹ t := by
    intro t ht
    have ht1 : 1 < t := by
      rcases le_total ramanujanSoldner x with hle | hge
      · rw [Set.uIcc_of_le hle] at ht; exact ramanujanSoldner_gt_one.trans_le ht.1
      · rw [Set.uIcc_comm, Set.uIcc_of_le hge] at ht; exact hx.trans_le ht.1
    have ht0 : 0 < t := zero_lt_one.trans ht1
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    have hd := (hasDerivAt_ei hlog0).comp t (Real.hasDerivAt_log ht0.ne')
    refine hd.congr_deriv ?_
    rw [Real.exp_log ht0]
    field_simp [ht0.ne', hlog0]
  have hcont : ContinuousOn (fun t : ℝ ↦ (Real.log t)⁻¹) (uIcc ramanujanSoldner x) := by
    refine ContinuousOn.inv₀ (Real.continuousOn_log.mono fun t ht ↦ ?_) fun t ht ↦ ?_
    · rcases le_total ramanujanSoldner x with hle | hge
      · rw [Set.uIcc_of_le hle] at ht
        exact (zero_lt_one.trans ramanujanSoldner_gt_one |>.trans_le ht.1).ne'
      · rw [Set.uIcc_comm, Set.uIcc_of_le hge] at ht
        exact (zero_lt_one.trans hx |>.trans_le ht.1).ne'
    · rcases le_total ramanujanSoldner x with hle | hge
      · rw [Set.uIcc_of_le hle] at ht
        exact (Real.log_pos (ramanujanSoldner_gt_one.trans_le ht.1)).ne'
      · rw [Set.uIcc_comm, Set.uIcc_of_le hge] at ht
        exact (Real.log_pos (hx.trans_le ht.1)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
    ei_log_ramanujanSoldner, sub_zero]

/-- Cauchy principal-value counterpart of `main.tex`, lines 134 and 138 for $0 < x < 1$:
since $\int_\mu^x \frac{dt}{\log t}$ crosses the pole of $(\log t)^{-1}$ at $t = 1$,
$\dashint_x^\mu \frac{dt}{\log t} = -\mathrm{Ei}(\log x)$ (i.e.,
$-\dashint_x^\mu \frac{dt}{\log t} = \mathrm{Ei}(\log x)$). -/
theorem hasCauchyPV_ramanujanSoldner_inv_log_of_lt_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasCauchyPV (fun t : ℝ ↦ (Real.log t)⁻¹) (x : EReal) (ramanujanSoldner : EReal) 1
      (-ei (Real.log x)) := by
  have hup_int_able : ∀ ε ∈ Ioo 0 (ramanujanSoldner - 1),
      IntervalIntegrable (fun t : ℝ ↦ (Real.log t)⁻¹) volume (1 + ε) ramanujanSoldner := by
    intro ε hε
    have hpos_1pe : 1 < 1 + ε := by linarith [hε.1]
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by linarith [hε.2] : 1 + ε ≤ ramanujanSoldner)]
    exact ContinuousOn.inv₀
      (Real.continuousOn_log.mono fun t ht ↦ (zero_lt_one.trans hpos_1pe |>.trans_le ht.1).ne')
      fun t ht ↦ (Real.log_pos (hpos_1pe.trans_le ht.1)).ne'
  have hlow_int_able : ∀ ε ∈ Ioo 0 (1 - x),
      IntervalIntegrable (fun t : ℝ ↦ (Real.log t)⁻¹) volume x (1 - ε) := by
    intro ε hε
    have hlt_1me : 1 - ε < 1 := by linarith [hε.1]
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by linarith [hε.2] : x ≤ 1 - ε)]
    exact ContinuousOn.inv₀
      (Real.continuousOn_log.mono fun t ht ↦ (hx0.trans_le ht.1).ne')
      fun t ht ↦ (Real.log_neg (hx0.trans_le ht.1) (ht.2.trans_lt hlt_1me)).ne
  refine ⟨EReal.coe_lt_coe_iff.mpr hx1, EReal.coe_lt_coe_iff.mpr ramanujanSoldner_gt_one,
    ?_, ?_, ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ramanujanSoldner_gt_one)] with ε hε
    exact hup_int_able ε hε
  · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hx1)] with ε hε
    exact hlow_int_able ε hε
  · have hratio_pos : Tendsto (fun ε : ℝ ↦ Real.log (1 + ε) / ε) (𝓝[>] 0) (𝓝 1) := by
      have hadd := (hasDerivAt_id' (0 : ℝ)).const_add (1 : ℝ)
      have hd : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) 1 (0 : ℝ) :=
        ((Real.hasDerivAt_log (by norm_num : (1 + (0 : ℝ)) ≠ 0)).comp (0 : ℝ) hadd).congr_deriv
          (by norm_num)
      refine hd.tendsto_slope_zero_right.congr fun ε ↦ ?_
      dsimp [slope]; simp [Real.log_one]; ring
    have hratio_neg : Tendsto (fun ε : ℝ ↦ (-Real.log (1 - ε)) / ε) (𝓝[>] 0) (𝓝 1) := by
      have hsub := (hasDerivAt_id' (0 : ℝ)).const_sub (1 : ℝ)
      have hd : HasDerivAt (fun u : ℝ ↦ -Real.log (1 - u)) 1 (0 : ℝ) :=
        (((Real.hasDerivAt_log (by norm_num : (1 - (0 : ℝ)) ≠ 0)).comp (0 : ℝ)
          hsub).neg).congr_deriv (by norm_num)
      refine hd.tendsto_slope_zero_right.congr fun ε ↦ ?_
      dsimp [slope]; simp [Real.log_one]; ring
    have hlog_ratio :
        Tendsto (fun ε : ℝ ↦ Real.log ((-Real.log (1 - ε) / ε) / (Real.log (1 + ε) / ε)))
          (𝓝[>] 0) (𝓝 0) := by
      have hdiv : Tendsto (fun ε : ℝ ↦ (-Real.log (1 - ε) / ε) / (Real.log (1 + ε) / ε))
          (𝓝[>] 0) (𝓝 1) := by
        have h := hratio_neg.div hratio_pos one_ne_zero
        rw [div_one] at h
        exact h.congr fun ε ↦ Pi.div_apply _ _ ε
      simpa [Real.log_one, Function.comp_def] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp hdiv
    have hS_pos :
        Tendsto (fun ε : ℝ ↦
          ∑' n : ℕ, (Real.log (1 + ε)) ^ (n + 1) /
            (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ)))
          (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun ε : ℝ ↦ (1 : ℝ) + ε) (𝓝 0) (𝓝 1) := by
        have hc : Continuous (fun ε : ℝ ↦ (1 : ℝ) + ε) := by fun_prop
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto
      have hlog0 : Tendsto (fun ε : ℝ ↦ Real.log (1 + ε)) (𝓝[>] 0) (𝓝 0) := by
        simpa [Real.log_one, Function.comp_def] using
          ((Real.continuousAt_log one_ne_zero).tendsto.comp h1).mono_left nhdsWithin_le_nhds
      exact tendsto_ei_puiseux_tail.comp hlog0
    have hS_neg :
        Tendsto (fun ε : ℝ ↦
          ∑' n : ℕ, (Real.log (1 - ε)) ^ (n + 1) /
            (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ)))
          (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun ε : ℝ ↦ (1 : ℝ) - ε) (𝓝 0) (𝓝 1) := by
        have hc : Continuous (fun ε : ℝ ↦ (1 : ℝ) - ε) := by fun_prop
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto
      have hlog0 : Tendsto (fun ε : ℝ ↦ Real.log (1 - ε)) (𝓝[>] 0) (𝓝 0) := by
        simpa [Real.log_one, Function.comp_def] using
          ((Real.continuousAt_log one_ne_zero).tendsto.comp h1).mono_left nhdsWithin_le_nhds
      exact tendsto_ei_puiseux_tail.comp hlog0
    have hlim_comb :=
      ((hlog_ratio.add hS_neg).sub hS_pos).sub (tendsto_const_nhds (x := ei (Real.log x)))
    simp only [zero_add, sub_zero, zero_sub] at hlim_comb
    refine hlim_comb.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min (sub_pos.mpr hx1) (sub_pos.mpr ramanujanSoldner_gt_one))]
      with ε hε
    have hε1 : ε < 1 - x := lt_of_lt_of_le hε.2 (min_le_left _ _)
    have hε2 : ε < ramanujanSoldner - 1 := lt_of_lt_of_le hε.2 (min_le_right _ _)
    have hpos_1pe : 1 < 1 + ε := by linarith [hε.1]
    have hlt_1me : 1 - ε < 1 := by linarith [hε.1]
    have hpos_1me : 0 < 1 - ε := by linarith [hx0, hε1]
    have hup_int :
        ∫ t in (1 + ε)..ramanujanSoldner, (Real.log t)⁻¹ = -ei (Real.log (1 + ε)) := by
      have hderiv : ∀ t ∈ uIcc (1 + ε) ramanujanSoldner,
          HasDerivAt (fun u : ℝ ↦ ei (Real.log u)) (Real.log t)⁻¹ t := by
        intro t ht
        rw [Set.uIcc_of_le (by linarith : 1 + ε ≤ ramanujanSoldner)] at ht
        have ht1 : 1 < t := hpos_1pe.trans_le ht.1
        have ht0 : 0 < t := zero_lt_one.trans ht1
        have hlog0 : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
        refine ((hasDerivAt_ei hlog0).comp t (Real.hasDerivAt_log ht0.ne')).congr_deriv ?_
        rw [Real.exp_log ht0]; field_simp [ht0.ne', hlog0]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hup_int_able ε ⟨hε.1, hε2⟩),
        ei_log_ramanujanSoldner, zero_sub]
    have hlow_int :
        ∫ t in x..(1 - ε), (Real.log t)⁻¹ = ei (Real.log (1 - ε)) - ei (Real.log x) := by
      have hderiv : ∀ t ∈ uIcc x (1 - ε),
          HasDerivAt (fun u : ℝ ↦ ei (Real.log u)) (Real.log t)⁻¹ t := by
        intro t ht
        rw [Set.uIcc_of_le (by linarith : x ≤ 1 - ε)] at ht
        have ht0 : 0 < t := hx0.trans_le ht.1
        have ht1 : t < 1 := ht.2.trans_lt hlt_1me
        have hlog0 : Real.log t ≠ 0 := (Real.log_neg ht0 ht1).ne
        refine ((hasDerivAt_ei hlog0).comp t (Real.hasDerivAt_log ht0.ne')).congr_deriv ?_
        rw [Real.exp_log ht0]; field_simp [ht0.ne', hlog0]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hlow_int_able ε ⟨hε.1, hε1⟩)]
    have hlog_pos : 0 < Real.log (1 + ε) := Real.log_pos hpos_1pe
    have hlog_neg : Real.log (1 - ε) < 0 := Real.log_neg hpos_1me hlt_1me
    have hp1 := ei_puiseux_representation hlog_pos.ne'
    have hm1 := ei_puiseux_representation hlog_neg.ne
    rw [abs_of_pos hlog_pos] at hp1
    rw [abs_of_neg hlog_neg] at hm1
    have hlog_sub : Real.log (-Real.log (1 - ε)) - Real.log (Real.log (1 + ε)) =
        Real.log ((-Real.log (1 - ε) / ε) / (Real.log (1 + ε) / ε)) := by
      rw [← Real.log_div (neg_pos.mpr hlog_neg).ne' hlog_pos.ne']
      congr 1
      field_simp [hε.1.ne']
    rw [cauchyPVApprox_apply, cauchyPVUpper_coe, cauchyPVLower_coe, hup_int, hlow_int, hm1, hp1]
    linarith [hlog_sub]

end Papers.arxiv_2409_02949
