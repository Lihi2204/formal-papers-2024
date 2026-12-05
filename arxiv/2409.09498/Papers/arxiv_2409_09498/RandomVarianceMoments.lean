module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamedou Ould-Haye, Anne Philippe,
   "Asymptotics for irregularly observed long memory processes", arXiv:2409.09498v1,
   https://arxiv.org/abs/2409.09498v1, DOI: https://doi.org/10.1016/j.spa.2025.104631. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.CarlemanWeakConvergence
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2409_09498.StableSubordinator

import PaperLib.Analysis.SpecialFunctions.StirlingGamma
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Moments, Carleman Determinacy, and Non-Gaussianity of `Z(α, d)`

Higher-moment bounds, Carleman series divergence, moment determinacy, strict variance positivity,
and strict non-Gaussianity of the normal variance mixture limit law for the random variance
$Z(\alpha, d)$ of Ould-Haye and Philippe (2025) (`arXiv:2409.09498`).

## Main declarations

- `Papers.«arxiv-2409.09498».IsUnitAlphaStableSubordinator.integrable_pow_randomVarianceZ`,
  `integral_pow_subordinatorDoubleIntegral_le`, and `integral_pow_randomVarianceZ_le`: finiteness
  and sharp generalized Minkowski upper bounds for all positive integer moments of the unit-square
  double integral and of $Z(\alpha, d)$.
- `IsUnitAlphaStableSubordinator.subordinatorDoubleIntegral_k1_gt_paper_bound` and
  `canonicalSubordinatorDoubleIntegral_k1_gt_paper_bound`: counterexample at $k = 1$ to the
  unscaled kernel constant $1 / (d (2d + 1))$ in the intermediate moment bound.
- `IsUnitAlphaStableSubordinator.not_summable_rpow_neg_integral_pow_randomVarianceZ`,
  `satisfiesCarlemanSeries_randomVarianceZ`, and `isMomentDeterminate_randomVarianceZ`: Carleman
  moment series divergence and moment determinacy of $Z(\alpha, d)$.
- `IsUnitAlphaStableSubordinator.not_ae_eq_one_randomVarianceZ`,
  `one_lt_integral_sq_randomVarianceZ`, `variance_randomVarianceZ_pos`, and
  `Papers.«arxiv-2409.09498».nvmLimitLaw_ne_gaussianReal_std`: strict non-degeneracy
  ($\mathrm{Var}(Z(\alpha, d)) > 0$, $\mathbb{E}[Z(\alpha, d)^2] > 1$) and strict non-Gaussianity
  ($\mathrm{nvmLimitLaw}\ \alpha\ d \ne \mathcal{N}(0, 1)$) across $1 - 2d < \alpha < 1$.

## Source correspondence

In `subsampling.tex`:
- `\label{moments_problem}` in `\label{them1}` (iii) (and its proof on lines 833--871):
  `integral_pow_subordinatorDoubleIntegral_le`, `integral_pow_randomVarianceZ_le`,
  `not_summable_rpow_neg_integral_pow_randomVarianceZ`, `satisfiesCarlemanSeries_randomVarianceZ`,
  and `isMomentDeterminate_randomVarianceZ`.
- `\label{clt11}` in `\label{them1}` (ii) and phase-diagram separation (lines 401--440):
  `one_lt_integral_sq_randomVarianceZ`, `variance_randomVarianceZ_pos`, and
  `nvmLimitLaw_ne_gaussianReal_std`.

## Formalization notes

In `subsampling.tex` (`arXiv:2409.09498`, line 842), the
intermediate Minkowski inequality bounds $\mathbb{E}[(\int_{[0,1]^2} |L_t - L_s|^{-r}\,dt\,ds)^k]$
by $(1 / (d (2d + 1)))^k \mathbb{E}[L_1^{-rk}]$, evaluating the unit-square power integral at
exponent $-r = 2d - 1$ rather than at the self-similarity-scaled exponent $-r / \alpha =
(2d - 1) / \alpha$. Since $0 < \alpha < 1$, the sharp constant is
$(2 / ((1 - r / \alpha)(2 - r / \alpha)))^k =
(2\alpha^2 / ((\alpha + 2d - 1)(2\alpha + 2d - 1)))^k$,
which strictly exceeds $(1 / (d (2d + 1)))^k$ already at $k = 1$
(`subordinatorDoubleIntegral_k1_gt_paper_bound` and
`canonicalSubordinatorDoubleIntegral_k1_gt_paper_bound`).
Replacing the intermediate constant by the sharp scaled constant leaves the polynomial growth rate
in $k$ unchanged, so Carleman divergence (`\label{moments_problem}`) and moment determinacy hold
without change. Boundary continuity (`\label{continuity}`) is established in
`Papers.arxiv-2409.09498.RandomVarianceContinuity`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2409_09498

/-! ### Section 1: Higher Moments, Carleman Divergence, and Moment Determinacy -/

section HigherMomentsAndCarleman

private lemma measurable_uncurry_abs_sub_rpow' {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {L : ℝ → Ω → ℝ} {α : ℝ} (h : IsUnitAlphaStableSubordinator P L α) (e : ℝ) :
    Measurable fun q : (ℝ × ℝ) × Ω ↦ |L (max q.1.1 0) q.2 - L (max q.1.2 0) q.2| ^ e :=
  (continuous_abs.measurable.comp
    ((h.measurable_uncurry.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).sub
      (h.measurable_uncurry.comp
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))).pow_const e

private lemma lintegral_pow_lintegral_le {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsFiniteMeasure P] {μ : Measure E} [SFinite μ]
    {F : Ω → E → ℝ≥0∞} (hFm : Measurable (uncurry F)) {k : ℕ} (hk : 1 ≤ k) :
    ∫⁻ ω, (∫⁻ p, F ω p ∂μ) ^ k ∂P ≤ (∫⁻ p, (∫⁻ ω, (F ω p) ^ k ∂P) ^ (1 / (k : ℝ)) ∂μ) ^ k := by
  have hk0 : k ≠ 0 := Nat.ne_of_gt hk
  rcases eq_or_lt_of_le hk with rfl | hk1
  · simp only [pow_one, Nat.cast_one, div_one, ENNReal.rpow_one]
    exact (lintegral_lintegral_swap hFm.aemeasurable).le
  · let kp : ℝ := k
    have hkp1 : (1 : ℝ) < kp := Nat.one_lt_cast.mpr hk1
    have hkp : 0 < kp := zero_lt_one.trans hkp1
    let kq : ℝ := kp / (kp - 1)
    have hkq_pos : 0 < kq := div_pos hkp (sub_pos.mpr hkp1)
    have hinv_sum : 1 / kp + 1 / kq = 1 := by
      dsimp only [kp, kq]; field_simp [(sub_pos.mpr hkp1).ne']; ring
    have hpq : kp.HolderConjugate kq :=
      ⟨by simpa only [one_div, inv_one] using hinv_sum, hkp, hkq_pos⟩
    let I (ω : Ω) : ℝ≥0∞ := ∫⁻ p, F ω p ∂μ
    have hIm : Measurable I := hFm.lintegral_prod_right'
    let B : ℝ≥0∞ := ∫⁻ p, (∫⁻ ω, (F ω p) ^ k ∂P) ^ (1 / kp) ∂μ
    have hN_bound (N : ℕ) : ∫⁻ ω, (min (I ω) N) ^ k ∂P ≤ B ^ k := by
      let IN (ω : Ω) : ℝ≥0∞ := min (I ω) N
      have hINm : Measurable IN := hIm.min measurable_const
      let A : ℝ≥0∞ := ∫⁻ ω, (IN ω) ^ k ∂P
      have hA_top : A ≠ ⊤ := by
        refine ne_of_lt ((lintegral_mono fun ω ↦ pow_le_pow_left' (min_le_right _ _) k).trans_lt ?_)
        rw [lintegral_const]
        exact ENNReal.mul_lt_top (ENNReal.pow_lt_top (ENNReal.natCast_lt_top N))
          (measure_lt_top P _)
      have hA_step : A ≤ B * A ^ (1 / kq) := by
        have h1 : A ≤ ∫⁻ ω, (IN ω) ^ (k - 1) * I ω ∂P := lintegral_mono fun ω ↦ by
          rw [← pow_sub_mul_pow (IN ω) hk, pow_one]
          exact mul_le_mul_of_nonneg_left (min_le_left _ _) bot_le
        have h2 : ∫⁻ ω, (IN ω) ^ (k - 1) * I ω ∂P =
            ∫⁻ p, ∫⁻ ω, F ω p * (IN ω) ^ (k - 1) ∂P ∂μ := by
          have hI_eq (ω : Ω) : (IN ω) ^ (k - 1) * I ω = ∫⁻ p, (IN ω) ^ (k - 1) * F ω p ∂μ :=
            (lintegral_const_mul _ (hFm.comp (measurable_const.prodMk measurable_id))).symm
          simp_rw [hI_eq]
          rw [lintegral_lintegral_swap (((hINm.pow_const _).comp measurable_fst).mul hFm
            ).aemeasurable]
          exact lintegral_congr fun p ↦ lintegral_congr fun ω ↦ mul_comm _ _
        have h3 (p : E) : ∫⁻ ω, F ω p * (IN ω) ^ (k - 1) ∂P ≤
            (∫⁻ ω, (F ω p) ^ k ∂P) ^ (1 / kp) * A ^ (1 / kq) := by
          have hkm1 : (k : ℝ) - 1 ≠ 0 := (sub_pos.mpr hkp1).ne'
          have hexp2 : ((k - 1 : ℕ) : ℝ) * kq = kp := by
            rw [Nat.cast_sub hk, Nat.cast_one]
            dsimp only [kq, kp]
            field_simp [hkm1]
          have hhold : ∫⁻ ω, F ω p * (IN ω) ^ (k - 1) ∂P ≤
              (∫⁻ ω, (F ω p) ^ kp ∂P) ^ (1 / kp) *
                (∫⁻ ω, ((IN ω) ^ (k - 1)) ^ kq ∂P) ^ (1 / kq) :=
            ENNReal.lintegral_mul_le_Lp_mul_Lq P hpq
              (hFm.comp (measurable_id.prodMk (measurable_const (a := p)))).aemeasurable
              ((hINm.pow_const (k - 1)).aemeasurable)
          have hpow1 : (fun ω ↦ F ω p ^ kp) = fun ω ↦ F ω p ^ k :=
            funext fun _ ↦ ENNReal.rpow_natCast _ k
          have hpow2 : (fun ω ↦ ((IN ω) ^ (k - 1)) ^ kq) = fun ω ↦ (IN ω) ^ k := funext fun ω ↦ by
            rw [← ENNReal.rpow_natCast (IN ω) (k - 1), ← ENNReal.rpow_mul, hexp2,
              ENNReal.rpow_natCast]
          calc ∫⁻ ω, F ω p * (IN ω) ^ (k - 1) ∂P
            _ ≤ (∫⁻ ω, (F ω p) ^ kp ∂P) ^ (1 / kp) *
                (∫⁻ ω, ((IN ω) ^ (k - 1)) ^ kq ∂P) ^ (1 / kq) := hhold
            _ = (∫⁻ ω, (F ω p) ^ k ∂P) ^ (1 / kp) * A ^ (1 / kq) := by
                simp_rw [hpow1, hpow2]; rfl
        exact (h1.trans (h2 ▸ lintegral_mono h3)).trans_eq
          (lintegral_mul_const _ ((Measurable.lintegral_prod_left (hFm.pow_const _)).pow_const _))
      by_cases hA0 : A = 0
      · change A ≤ B ^ k; rw [hA0]; exact bot_le
      · by_cases hBtop : B = ⊤
        · rw [hBtop, ENNReal.top_pow hk0]; exact le_top
        · have hAq0 : A ^ (1 / kq) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hA0) hA_top).ne'
          have hAqtop : A ^ (1 / kq) ≠ ⊤ :=
            (ENNReal.rpow_lt_top_of_nonneg (by positivity) hA_top).ne
          have hmul : A ^ (1 / kp) * A ^ (1 / kq) ≤ B * A ^ (1 / kq) := by
            rwa [← ENNReal.rpow_add _ _ hA0 hA_top, hinv_sum, ENNReal.rpow_one]
          have hAp : A ^ (1 / kp) ≤ B := (ENNReal.mul_le_mul_iff_left hAq0 hAqtop).mp hmul
          calc A = (A ^ (1 / kp)) ^ kp := by
                rw [← ENNReal.rpow_mul, one_div_mul_cancel hkp.ne', ENNReal.rpow_one]
            _ ≤ B ^ kp := ENNReal.rpow_le_rpow hAp hkp.le
            _ = B ^ k := ENNReal.rpow_natCast B k
    have hsup_pt (ω : Ω) : (I ω) ^ k = ⨆ N : ℕ, (min (I ω) (N : ℝ≥0∞)) ^ k := by
      refine le_antisymm ?_ (iSup_le fun N ↦ pow_le_pow_left' (min_le_left _ _) k)
      rcases eq_or_lt_of_le (le_top : I ω ≤ ⊤) with htop | hlt
      · rw [htop]; simp only [min_top_left]; rw [ENNReal.top_pow hk0, ← ENNReal.iSup_natCast]
        refine iSup_mono fun N ↦ ?_
        cases N with
        | zero => simp
        | succ n => exact le_self_pow₀ (by exact_mod_cast Nat.succ_pos n) hk0
      · obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hlt.ne
        exact le_iSup_of_le N (by rw [min_eq_left hN.le])
    rw [show (fun ω ↦ (I ω) ^ k) = fun ω ↦ ⨆ N : ℕ, (min (I ω) (N : ℝ≥0∞)) ^ k from funext hsup_pt,
      lintegral_iSup (fun N ↦ (hIm.min measurable_const).pow_const k)
        (fun m n hmn ω ↦ pow_le_pow_left' (min_le_min_left _ (Nat.cast_le.mpr hmn)) k)]
    exact iSup_le hN_bound

namespace IsUnitAlphaStableSubordinator

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : ℝ → Ω → ℝ} {α : ℝ}

private lemma lintegral_pow_subordinatorDoubleIntegral_le
    (h : IsUnitAlphaStableSubordinator P L α) {d : ℝ} (hd1 : d < 1 / 2)
    (hrα : 1 - 2 * d < α) {k : ℕ} (hk : 1 ≤ k) :
    ∫⁻ ω, ENNReal.ofReal ((subordinatorDoubleIntegral L d ω) ^ k) ∂P ≤
      ENNReal.ofReal ((2 / ((1 - (1 - 2 * d) / α) * (2 - (1 - 2 * d) / α))) ^ k *
        (Real.Gamma ((k : ℝ) * (1 - 2 * d) / α) / (α * Real.Gamma ((k : ℝ) * (1 - 2 * d))))) := by
  have hP := h.isProbabilityMeasure
  let r : ℝ := 1 - 2 * d; have hr : 0 < r := by linarith
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hkr : 0 < (k : ℝ) * r := mul_pos hk_pos hr
  have hrα' : r / α < 1 := (div_lt_one h.alpha_pos).mpr hrα
  let S : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
  have hS_meas : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  let F : Ω → (ℝ × ℝ) → ℝ≥0∞ :=
    fun ω p ↦ ENNReal.ofReal (|L (max p.1 0) ω - L (max p.2 0) ω| ^ (-r))
  have hFm : Measurable (uncurry F) :=
    ENNReal.measurable_ofReal.comp ((measurable_uncurry_abs_sub_rpow' h (-r)).comp measurable_swap)
  have hmk : 0 ≤ Real.Gamma ((k : ℝ) * r / α) / (α * Real.Gamma ((k : ℝ) * r)) :=
    div_nonneg (Real.Gamma_pos_of_pos (div_pos hkr h.alpha_pos)).le
      (mul_nonneg h.alpha_pos.le (Real.Gamma_pos_of_pos hkr).le)
  have hstep1 : ∫⁻ ω, ENNReal.ofReal ((subordinatorDoubleIntegral L d ω) ^ k) ∂P ≤
      (∫⁻ p in S, (∫⁻ ω, (F ω p) ^ k ∂P) ^ (1 / (k : ℝ))) ^ k := by
    calc ∫⁻ ω, ENNReal.ofReal ((subordinatorDoubleIntegral L d ω) ^ k) ∂P
      _ = ∫⁻ ω, (ENNReal.ofReal (subordinatorDoubleIntegral L d ω)) ^ k ∂P :=
          lintegral_congr fun ω ↦ ENNReal.ofReal_pow (subordinatorDoubleIntegral_nonneg _ _ _) k
      _ ≤ ∫⁻ ω, (∫⁻ p in S, F ω p) ^ k ∂P := lintegral_mono_ae (by
          filter_upwards [h.ae_integrableOn_subordinatorDoubleIntegral hd1 hrα] with ω hω
          refine pow_le_pow_left' ?_ k
          rw [subordinatorDoubleIntegral_def, ofReal_integral_eq_lintegral_ofReal hω
            (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
          exact (setLIntegral_congr_fun hS_meas fun p hp ↦ by
            simp [F, max_eq_left hp.1.1, max_eq_left hp.2.1, show -r = 2 * d - 1 by simp [r]]).le)
      _ ≤ _ := lintegral_pow_lintegral_le (μ := volume.restrict S) hFm hk
  have hF_eval (p : ℝ × ℝ) (hp : p ∈ S) :
      (∫⁻ ω, (F ω p) ^ k ∂P) ^ (1 / (k : ℝ)) =
        ENNReal.ofReal ((Real.Gamma ((k : ℝ) * r / α) / (α * Real.Gamma ((k : ℝ) * r))) ^
          (1 / (k : ℝ)) * |p.1 - p.2| ^ (-r / α)) := by
    have hpow_eq : (fun ω ↦ (F ω p) ^ k) =
        fun ω ↦ ENNReal.ofReal (|L p.2 ω - L p.1 ω| ^ (-((k : ℝ) * r))) := by
      ext ω; dsimp only [F]
      rw [max_eq_left hp.1.1, max_eq_left hp.2.1, abs_sub_comm (L p.1 ω) (L p.2 ω),
        ← ENNReal.ofReal_pow (Real.rpow_nonneg (abs_nonneg _) _) k,
        ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
      congr 2; ring
    have hval_nn : 0 ≤ |p.1 - p.2| ^ (-((k : ℝ) * r) / α) *
        (Real.Gamma ((k : ℝ) * r / α) / (α * Real.Gamma ((k : ℝ) * r))) :=
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hmk
    rw [hpow_eq,
      ← ofReal_integral_eq_lintegral_ofReal (h.integrable_abs_sub_rpow_neg hp.1.1 hp.2.1 hkr)
        (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      h.integral_abs_sub_rpow_neg hp.1.1 hp.2.1 hkr, abs_sub_comm p.2 p.1,
      ENNReal.ofReal_rpow_of_nonneg hval_nn (by positivity),
      Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _) hmk,
      ← Real.rpow_mul (abs_nonneg _), mul_comm]
    congr 2; field_simp [hk_pos.ne']
  refine hstep1.trans ?_
  rw [setLIntegral_congr_fun hS_meas hF_eval]
  simp_rw [ENNReal.ofReal_mul (Real.rpow_nonneg hmk _)]
  have h2nn : 0 ≤ 2 / ((1 - r / α) * (2 - r / α)) :=
    div_nonneg zero_le_two (mul_nonneg (sub_nonneg.mpr hrα'.le) (by linarith))
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, show -r / α = -(r / α) by ring,
    lintegral_prod_abs_sub_rpow_neg hrα', ← ENNReal.ofReal_mul (Real.rpow_nonneg hmk _),
    ← ENNReal.ofReal_pow (mul_nonneg (Real.rpow_nonneg hmk _) h2nn) k,
    mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hmk,
    one_div_mul_cancel hk_pos.ne', Real.rpow_one, mul_comm]

/-- Every integer moment `k : ℕ` of `randomVarianceZ L α d` is finite when `0 < d < 1/2` and
`1 - 2 * d < α < 1`. -/
theorem integrable_pow_randomVarianceZ (h : IsUnitAlphaStableSubordinator P L α) {d : ℝ}
    (hd1 : d < 1 / 2) (hrα : 1 - 2 * d < α) (k : ℕ) :
    Integrable (fun ω ↦ (randomVarianceZ L α d ω) ^ k) P := by
  have hP := h.isProbabilityMeasure
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
  · simp
  · have hlt : ∫⁻ ω, ENNReal.ofReal ((subordinatorDoubleIntegral L d ω) ^ k) ∂P < ∞ :=
      (h.lintegral_pow_subordinatorDoubleIntegral_le hd1 hrα hk).trans_lt ENNReal.ofReal_lt_top
    have hdbl_k : Integrable (fun ω ↦ (subordinatorDoubleIntegral L d ω) ^ k) P :=
      ⟨((h.measurable_subordinatorDoubleIntegral d).pow_const k).aestronglyMeasurable, by
        simpa only [HasFiniteIntegral,
          Real.eNorm_eq_ofReal (pow_nonneg (subordinatorDoubleIntegral_nonneg _ _ _) k)] using hlt⟩
    simpa only [randomVarianceZ_def, mul_pow] using
      hdbl_k.const_mul ((nvmNormConst α (1 - 2 * d)) ^ k)

/-- **Sharp generalized Minkowski upper bound on moments of `subordinatorDoubleIntegral`**: for
`0 < d < 1/2`, `1 - 2 * d < α < 1`, and `1 ≤ k`,
`∫ ω, (∫_{[0,1]^2} |L_t - L_s|^{2d-1} dt ds)^k ∂P ≤
  (2 * α^2 / ((α + 2*d - 1) * (2*α + 2*d - 1)))^k * ∫ ω, (L 1 ω) ^ (-k * (1 - 2*d)) ∂P`. -/
theorem integral_pow_subordinatorDoubleIntegral_le (h : IsUnitAlphaStableSubordinator P L α)
    {d : ℝ} (hd1 : d < 1 / 2) (hrα : 1 - 2 * d < α) {k : ℕ} (hk : 1 ≤ k) :
    ∫ ω, (subordinatorDoubleIntegral L d ω) ^ k ∂P ≤
      (2 * α ^ 2 / ((α + 2 * d - 1) * (2 * α + 2 * d - 1))) ^ k *
        ∫ ω, (L 1 ω) ^ (-((k : ℝ) * (1 - 2 * d))) ∂P := by
  let r : ℝ := 1 - 2 * d; have hr : 0 < r := by linarith
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hkr : 0 < (k : ℝ) * r := mul_pos hk_pos hr
  have hrα' : r / α < 1 := (div_lt_one h.alpha_pos).mpr hrα
  have hmk : 0 ≤ Real.Gamma ((k : ℝ) * r / α) / (α * Real.Gamma ((k : ℝ) * r)) :=
    div_nonneg (Real.Gamma_pos_of_pos (div_pos hkr h.alpha_pos)).le
      (mul_nonneg h.alpha_pos.le (Real.Gamma_pos_of_pos hkr).le)
  have hrhs_nn : 0 ≤ (2 / ((1 - r / α) * (2 - r / α))) ^ k *
      (Real.Gamma ((k : ℝ) * r / α) / (α * Real.Gamma ((k : ℝ) * r))) :=
    mul_nonneg (pow_nonneg (div_nonneg zero_le_two (mul_nonneg (sub_nonneg.mpr hrα'.le)
      (by linarith))) _) hmk
  have hint_Z : Integrable (fun ω ↦ (subordinatorDoubleIntegral L d ω) ^ k) P := by
    have hc_ne : nvmNormConst α r ^ k ≠ 0 := pow_ne_zero k (nvmNormConst_pos hr hrα).ne'
    refine ((h.integrable_pow_randomVarianceZ hd1 hrα k).const_mul
        (nvmNormConst α r ^ k)⁻¹).congr (ae_of_all _ fun ω ↦ ?_)
    dsimp only [r] at hc_ne ⊢
    rw [randomVarianceZ_def, mul_pow, ← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]
  have hreal_I : ∫ ω, (subordinatorDoubleIntegral L d ω) ^ k ∂P ≤
      (2 / ((1 - r / α) * (2 - r / α))) ^ k *
        (Real.Gamma ((k : ℝ) * r / α) / (α * Real.Gamma ((k : ℝ) * r))) := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun ω ↦ pow_nonneg (subordinatorDoubleIntegral_nonneg _ _ _) k)
      hint_Z.aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (h.lintegral_pow_subordinatorDoubleIntegral_le hd1 hrα hk)).trans_eq
      (ENNReal.toReal_ofReal hrhs_nn)
  have hconst_eq : 2 / ((1 - r / α) * (2 - r / α)) =
      2 * α ^ 2 / ((α + 2 * d - 1) * (2 * α + 2 * d - 1)) := by
    have h1rα : 1 - r / α ≠ 0 := (sub_pos.mpr hrα').ne'
    have h2rα : 2 - r / α ≠ 0 := by linarith
    have har1 : α + 2 * d - 1 ≠ 0 := by linarith
    have har2 : 2 * α + 2 * d - 1 ≠ 0 := by linarith
    dsimp only [r] at h1rα h2rα ⊢; field_simp [h.alpha_pos.ne', h1rα, h2rα, har1, har2]; ring
  rw [h.integral_rpow_neg_one hkr, ← hconst_eq]; exact hreal_I

/-- **Minkowski upper bound on moments of `randomVarianceZ`**: for `0 < d < 1/2`,
`1 - 2 * d < α < 1`, and `1 ≤ k`,
`∫ ω, Z(α, d) ω ^ k ∂P ≤ (α * Γ(r) / Γ(r / α)) ^ k * (Γ(k * r / α) / (α * Γ(k * r)))`,
where `r = 1 - 2 * d`. -/
theorem integral_pow_randomVarianceZ_le (h : IsUnitAlphaStableSubordinator P L α) {d : ℝ}
    (hd1 : d < 1 / 2) (hrα : 1 - 2 * d < α) {k : ℕ} (hk : 1 ≤ k) :
    ∫ ω, (randomVarianceZ L α d ω) ^ k ∂P ≤
      (α * Real.Gamma (1 - 2 * d) / Real.Gamma ((1 - 2 * d) / α)) ^ k *
        (Real.Gamma ((k : ℝ) * (1 - 2 * d) / α) / (α * Real.Gamma ((k : ℝ) * (1 - 2 * d)))) := by
  let r : ℝ := 1 - 2 * d; have hr : 0 < r := by linarith
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hkr : 0 < (k : ℝ) * r := mul_pos hk_pos hr
  have hid_alg : nvmNormConst α r * (2 * α ^ 2 / ((α + 2 * d - 1) * (2 * α + 2 * d - 1))) =
      α * Real.Gamma r / Real.Gamma (r / α) := by
    dsimp only [r]; rw [nvmNormConst_one_sub_two_mul_eq]
    have hΓ2 : Real.Gamma ((1 - 2 * d) / α) ≠ 0 :=
      (Real.Gamma_pos_of_pos (div_pos hr h.alpha_pos)).ne'
    have har1 : α + 2 * d - 1 ≠ 0 := by linarith
    have har2 : 2 * α + 2 * d - 1 ≠ 0 := by linarith
    have har2' : 2 * (α + d) - 1 ≠ 0 := by linarith
    field_simp [h.alpha_pos.ne', hΓ2, har1, har2, har2']
  rw [show (fun ω ↦ (randomVarianceZ L α d ω) ^ k) =
      fun ω ↦ (nvmNormConst α r) ^ k * (subordinatorDoubleIntegral L d ω) ^ k by
    ext ω; dsimp only [r]; rw [randomVarianceZ_def, mul_pow], integral_const_mul]
  calc (nvmNormConst α r) ^ k * ∫ ω, (subordinatorDoubleIntegral L d ω) ^ k ∂P
    _ ≤ (nvmNormConst α r) ^ k * ((2 * α ^ 2 / ((α + 2 * d - 1) * (2 * α + 2 * d - 1))) ^ k *
          ∫ ω, (L 1 ω) ^ (-((k : ℝ) * r)) ∂P) :=
      mul_le_mul_of_nonneg_left (h.integral_pow_subordinatorDoubleIntegral_le hd1 hrα hk)
        (pow_nonneg (nvmNormConst_nonneg_of_lt hd1 hrα) k)
    _ = _ := by rw [h.integral_rpow_neg_one hkr, ← mul_assoc, ← mul_pow, hid_alg]

/-- At `k = 1`, the unscaled unit-square constant `1 / (d * (2 * d + 1))` multiplied by
`E[L_1^{-(1-2d)}]` is strictly smaller than the first moment of `subordinatorDoubleIntegral L d`. -/
theorem subordinatorDoubleIntegral_k1_gt_paper_bound (h : IsUnitAlphaStableSubordinator P L α)
    {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1 / 2) (hrα : 1 - 2 * d < α) :
    (1 / (d * (2 * d + 1))) ^ 1 * ∫ ω, (L 1 ω) ^ (-(1 * (1 - 2 * d))) ∂P <
      ∫ ω, (subordinatorDoubleIntegral L d ω) ^ 1 ∂P := by
  let r : ℝ := 1 - 2 * d; have hr : 0 < r := by linarith
  have hE : 0 < ∫ ω, (L 1 ω) ^ (-r) ∂P := by
    rw [h.integral_rpow_neg_one hr]
    exact div_pos (Real.Gamma_pos_of_pos (div_pos hr h.alpha_pos))
      (mul_pos h.alpha_pos (Real.Gamma_pos_of_pos hr))
  have hZ1 : ∫ ω, subordinatorDoubleIntegral L d ω ∂P =
      (2 / ((1 - r / α) * (2 - r / α))) * ∫ ω, (L 1 ω) ^ (-r) ∂P := by
    have hc := (nvmNormConst_pos hr hrα).ne'
    have heq : (nvmNormConst α r) * ∫ ω, subordinatorDoubleIntegral L d ω ∂P = 1 := by
      simpa [randomVarianceZ_def, integral_const_mul] using h.integral_randomVarianceZ hd1 hrα
    have hid : nvmNormConst α r *
        ((2 / ((1 - r / α) * (2 - r / α))) * ∫ ω, (L 1 ω) ^ (-r) ∂P) = 1 := by
      rw [h.integral_rpow_neg_one hr, nvmNormConst_def]
      have h1rα : 1 - r / α ≠ 0 := (sub_pos.mpr ((div_lt_one h.alpha_pos).mpr hrα)).ne'
      have h2rα : 2 - r / α ≠ 0 := by have := (div_lt_one h.alpha_pos).mpr hrα; linarith
      have hΓ1 : Real.Gamma r ≠ 0 := (Real.Gamma_pos_of_pos hr).ne'
      have hΓ2 : Real.Gamma (r / α) ≠ 0 := (Real.Gamma_pos_of_pos (div_pos hr h.alpha_pos)).ne'
      have har1 : α - r ≠ 0 := (sub_pos.mpr hrα).ne'
      have har2 : 2 * α - r ≠ 0 := by linarith
      have har2' : α * 2 - r ≠ 0 := by linarith
      field_simp [h.alpha_pos.ne', h1rα, h2rα, hΓ1, hΓ2, har1, har2, har2']
    exact mul_left_cancel₀ hc (heq.trans hid.symm)
  have hk_lt : 1 / (d * (2 * d + 1)) < 2 / ((1 - r / α) * (2 - r / α)) := by
    rw [show 1 / (d * (2 * d + 1)) = 2 / ((1 - r) * (2 - r)) by
      have : (1 - r) * (2 - r) = 2 * (d * (2 * d + 1)) := by dsimp [r]; ring
      have hd_ne : d * (2 * d + 1) ≠ 0 := by linarith [mul_pos hd0 (by linarith : 0 < 2 * d + 1)]
      rw [this]; field_simp [hd_ne]]
    have hlt1 : 1 - r / α < 1 - r :=
      sub_lt_sub_left ((lt_div_iff₀ h.alpha_pos).mpr (by nlinarith [h.alpha_lt_one])) 1
    have hlt2 : 2 - r / α < 2 - r :=
      sub_lt_sub_left ((lt_div_iff₀ h.alpha_pos).mpr (by nlinarith [h.alpha_lt_one])) 2
    have hpos1 : 0 < 1 - r / α := sub_pos.mpr ((div_lt_one h.alpha_pos).mpr hrα)
    have hpos2 : 0 < 2 - r / α := by linarith [hpos1]
    exact div_lt_div_of_pos_left zero_lt_two (mul_pos hpos1 hpos2)
      (mul_lt_mul' hlt1.le hlt2 hpos2.le (by linarith))
  simp only [pow_one, one_mul, hZ1]; exact mul_lt_mul_of_pos_right hk_lt hE

end IsUnitAlphaStableSubordinator

/-- Explicit canonical counterexample witness for the `k = 1` unscaled kernel bound at
`α = 3/4, d = 1/4`. -/
theorem canonicalSubordinatorDoubleIntegral_k1_gt_paper_bound :
    (1 / ((1 / 4 : ℝ) * (2 * (1 / 4 : ℝ) + 1))) ^ 1 *
        ∫ ω, (stableSubordinator (3 / 4) 1 ω) ^ (-(1 * (1 - 2 * (1 / 4 : ℝ))))
          ∂stableSubordinatorProb (3 / 4) <
      ∫ ω, (subordinatorDoubleIntegral (stableSubordinator (3 / 4)) (1 / 4) ω) ^ 1
        ∂stableSubordinatorProb (3 / 4) :=
  (isUnitAlphaStableSubordinator_stableSubordinator (by norm_num) (by norm_num)
    ).subordinatorDoubleIntegral_k1_gt_paper_bound (by norm_num) (by norm_num) (by norm_num)

namespace IsUnitAlphaStableSubordinator

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : ℝ → Ω → ℝ} {α : ℝ}

private lemma integral_pow_randomVarianceZ_le_mul_pow (h : IsUnitAlphaStableSubordinator P L α)
    {d : ℝ} (hd1 : d < 1 / 2) (hrα : 1 - 2 * d < α) :
    ∃ A : ℝ, 0 < A ∧ ∀ k : ℕ, 1 ≤ k →
      ∫ ω, (randomVarianceZ L α d ω) ^ k ∂P ≤ (A * (k : ℝ)) ^ k := by
  let r : ℝ := 1 - 2 * d; have hr : 0 < r := by linarith
  let C0 : ℝ := α * Real.Gamma r / Real.Gamma (r / α)
  have hC0 : 0 < C0 := div_pos (mul_pos h.alpha_pos (Real.Gamma_pos_of_pos hr))
    (Real.Gamma_pos_of_pos (div_pos hr h.alpha_pos))
  let C1 : ℝ := (r / α) ^ (r / α) / r ^ r
  have hC1 : 0 < C1 := div_pos (Real.rpow_pos_of_pos (div_pos hr h.alpha_pos) _)
    (Real.rpow_pos_of_pos hr _)
  let C2 : ℝ := Real.exp (α / (12 * r)) / α
  have hC2 : 1 < C2 := (one_lt_div h.alpha_pos).mpr <|
    h.alpha_lt_one.trans (Real.one_lt_exp_iff.mpr (div_pos h.alpha_pos (by linarith)))
  refine ⟨C0 * C1 * C2, mul_pos (mul_pos hC0 hC1) (zero_lt_one.trans hC2), fun k hk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hx : 0 < (k : ℝ) * r := mul_pos hk_pos hr
  have hy : 0 < (k : ℝ) * r / α := div_pos hx h.alpha_pos
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hup_nn : 0 ≤ Real.sqrt (2 * Real.pi) * ((k : ℝ) * r / α) ^ ((k : ℝ) * r / α - 1 / 2) *
      Real.exp (-((k : ℝ) * r / α)) * Real.exp (1 / (12 * ((k : ℝ) * r / α))) :=
    mul_nonneg (mul_nonneg (mul_nonneg hsqrt_pos.le (Real.rpow_nonneg hy.le _))
      (Real.exp_pos _).le) (Real.exp_pos _).le
  have hlo_pos : 0 < α * (Real.sqrt (2 * Real.pi) * ((k : ℝ) * r) ^ ((k : ℝ) * r - 1 / 2) *
      Real.exp (-((k : ℝ) * r))) :=
    mul_pos h.alpha_pos (mul_pos (mul_pos hsqrt_pos (Real.rpow_pos_of_pos hx _)) (Real.exp_pos _))
  have hrat_Gam := div_le_div₀ hup_nn (Real.Gamma_lt_sqrt_two_pi_mul_rpow_exp hy).le hlo_pos
    (mul_le_mul_of_nonneg_left (Real.sqrt_two_pi_mul_rpow_lt_Gamma hx).le h.alpha_pos.le)
  have hrpow_y : ((k : ℝ) * r / α) ^ ((k : ℝ) * r / α - 1 / 2) =
      ((k : ℝ) * r / α) ^ ((k : ℝ) * r / α) * ((k : ℝ) * r / α) ^ (-(1 / 2 : ℝ)) := by
    rw [sub_eq_add_neg, Real.rpow_add hy]
  have hrpow_x : ((k : ℝ) * r) ^ ((k : ℝ) * r - 1 / 2) =
      ((k : ℝ) * r) ^ ((k : ℝ) * r) * ((k : ℝ) * r) ^ (-(1 / 2 : ℝ)) := by
    rw [sub_eq_add_neg, Real.rpow_add hx]
  have hhalf_ratio :
      ((k : ℝ) * r / α) ^ (-(1 / 2 : ℝ)) / ((k : ℝ) * r) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
    rw [← Real.div_rpow hy.le hx.le,
      show ((k : ℝ) * r / α) / ((k : ℝ) * r) = α⁻¹ by field_simp [hx.ne', h.alpha_pos.ne'],
      Real.inv_rpow h.alpha_pos.le, ← Real.rpow_neg h.alpha_pos.le, neg_neg]
    exact Real.rpow_le_one h.alpha_pos.le h.alpha_lt_one.le (by norm_num)
  have hexp_ratio : Real.exp (-((k : ℝ) * r / α)) / Real.exp (-((k : ℝ) * r)) ≤ 1 := by
    rw [← Real.exp_sub, Real.exp_le_one_iff]
    have hlt : (k : ℝ) * r * α < (k : ℝ) * r := by nlinarith [h.alpha_lt_one]
    linarith [(lt_div_iff₀ h.alpha_pos).mpr hlt]
  have hexp_corr : Real.exp (1 / (12 * ((k : ℝ) * r / α))) / α ≤ C2 ^ k := by
    have hle1 : Real.exp (1 / (12 * ((k : ℝ) * r / α))) ≤ Real.exp (α / (12 * r)) := by
      rw [Real.exp_le_exp, show 1 / (12 * ((k : ℝ) * r / α)) = α / (12 * r) / k by
          field_simp [h.alpha_pos.ne', hr.ne', hk_pos.ne'], div_le_iff₀ hk_pos]
      exact le_mul_of_one_le_right (div_nonneg h.alpha_pos.le (mul_nonneg (by norm_num) hr.le))
        (by exact_mod_cast hk)
    exact (div_le_div_of_nonneg_right hle1 h.alpha_pos.le).trans (le_self_pow₀ hC2.le (by omega))
  have hmain_pow : ((k : ℝ) * r / α) ^ ((k : ℝ) * r / α) / ((k : ℝ) * r) ^ ((k : ℝ) * r) ≤
      (C1 * (k : ℝ)) ^ k := by
    rw [show (k : ℝ) * r / α = (k : ℝ) * (r / α) by ring,
      Real.mul_rpow hk_pos.le (div_nonneg hr.le h.alpha_pos.le), Real.mul_rpow hk_pos.le hr.le]
    have hk_pow : (k : ℝ) ^ ((k : ℝ) * (r / α)) / (k : ℝ) ^ ((k : ℝ) * r) ≤ (k : ℝ) ^ k := by
      rw [← Real.rpow_sub hk_pos, ← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk) ?_
      nlinarith [(div_lt_one h.alpha_pos).mpr hrα]
    have hc1_pow : ((r / α) ^ ((k : ℝ) * (r / α))) / (r ^ ((k : ℝ) * r)) = C1 ^ k := by
      dsimp only [C1]; rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul (div_nonneg hr.le h.alpha_pos.le), ← Real.rpow_mul hr.le,
        mul_comm (k : ℝ) (r / α), mul_comm (k : ℝ) r]
    have hstep := mul_le_mul_of_nonneg_right hk_pow
      (div_nonneg (Real.rpow_nonneg (div_nonneg hr.le h.alpha_pos.le) ((k : ℝ) * (r / α)))
        (Real.rpow_nonneg hr.le ((k : ℝ) * r)))
    calc ((k : ℝ) ^ ((k : ℝ) * (r / α)) * (r / α) ^ ((k : ℝ) * (r / α))) /
          ((k : ℝ) ^ ((k : ℝ) * r) * r ^ ((k : ℝ) * r))
      _ = ((k : ℝ) ^ ((k : ℝ) * (r / α)) / (k : ℝ) ^ ((k : ℝ) * r)) *
          ((r / α) ^ ((k : ℝ) * (r / α)) / r ^ ((k : ℝ) * r)) := by ring
      _ ≤ (k : ℝ) ^ k * C1 ^ k := by rwa [← hc1_pow]
      _ = (C1 * (k : ℝ)) ^ k := by rw [mul_pow, mul_comm]
  have hcomb : Real.Gamma ((k : ℝ) * r / α) / (α * Real.Gamma ((k : ℝ) * r)) ≤
      (C1 * C2 * (k : ℝ)) ^ k := by
    refine hrat_Gam.trans ?_
    rw [hrpow_y, hrpow_x, show
      (Real.sqrt (2 * Real.pi) * (((k : ℝ) * r / α) ^ ((k : ℝ) * r / α) *
          ((k : ℝ) * r / α) ^ (-(1 / 2 : ℝ))) *
        Real.exp (-((k : ℝ) * r / α)) * Real.exp (1 / (12 * ((k : ℝ) * r / α)))) /
      (α * (Real.sqrt (2 * Real.pi) * (((k : ℝ) * r) ^ ((k : ℝ) * r) *
          ((k : ℝ) * r) ^ (-(1 / 2 : ℝ))) * Real.exp (-((k : ℝ) * r)))) =
      (((k : ℝ) * r / α) ^ ((k : ℝ) * r / α) / ((k : ℝ) * r) ^ ((k : ℝ) * r)) *
        (((k : ℝ) * r / α) ^ (-(1 / 2 : ℝ)) / ((k : ℝ) * r) ^ (-(1 / 2 : ℝ))) *
        (Real.exp (-((k : ℝ) * r / α)) / Real.exp (-((k : ℝ) * r))) *
        (Real.exp (1 / (12 * ((k : ℝ) * r / α))) / α) by
      field_simp [hsqrt_pos.ne', h.alpha_pos.ne']]
    have hnn1 : 0 ≤ ((k : ℝ) * r / α) ^ (-(1 / 2 : ℝ)) / ((k : ℝ) * r) ^ (-(1 / 2 : ℝ)) :=
      div_nonneg (Real.rpow_nonneg hy.le _) (Real.rpow_nonneg hx.le _)
    have hnn2 : 0 ≤ Real.exp (-((k : ℝ) * r / α)) / Real.exp (-((k : ℝ) * r)) :=
      div_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    have hnn3 : 0 ≤ Real.exp (1 / (12 * ((k : ℝ) * r / α))) / α :=
      div_nonneg (Real.exp_pos _).le h.alpha_pos.le
    calc _ ≤ (C1 * (k : ℝ)) ^ k * 1 * 1 * C2 ^ k := by gcongr
      _ = (C1 * C2 * (k : ℝ)) ^ k := by ring
  exact (h.integral_pow_randomVarianceZ_le hd1 hrα hk).trans <|
    (mul_le_mul_of_nonneg_left hcomb (pow_nonneg hC0.le k)).trans_eq (by ring)

/-- **Divergence of Carleman's moment series for `Z(α, d)`**:
`∑_{k ≥ 1} (E[Z(α, d)^k])^{-1/k} = ∞`. -/
theorem not_summable_rpow_neg_integral_pow_randomVarianceZ
    (h : IsUnitAlphaStableSubordinator P L α) {d : ℝ} (hd1 : d < 1 / 2)
    (hrα : 1 - 2 * d < α) :
    ¬ Summable
      (fun k : ℕ ↦ (∫ ω, (randomVarianceZ L α d ω) ^ (k + 1) ∂P) ^ (-(1 : ℝ) / ((k : ℝ) + 1))) := by
  have hP := h.isProbabilityMeasure
  obtain ⟨A, hA, hbound⟩ := h.integral_pow_randomVarianceZ_le_mul_pow hd1 hrα
  intro hsum
  have hle (k : ℕ) : A⁻¹ * (1 / ((k : ℝ) + 1)) ≤
      (∫ ω, (randomVarianceZ L α d ω) ^ (k + 1) ∂P) ^ (-(1 : ℝ) / ((k : ℝ) + 1)) := by
    have hE_pos : 0 < ∫ ω, (randomVarianceZ L α d ω) ^ (k + 1) ∂P := by
      rw [integral_pos_iff_support_of_nonneg
        (fun ω ↦ pow_nonneg (randomVarianceZ_nonneg _ hd1 hrα ω) _)
        (h.integrable_pow_randomVarianceZ hd1 hrα (k + 1))]
      have hsupp :
          P (Function.support fun ω ↦ (randomVarianceZ L α d ω) ^ (k + 1)) = P Set.univ := by
        refine measure_congr ?_
        filter_upwards [h.ae_pos_randomVarianceZ hd1 hrα] with ω hω
        exact ⟨fun _ ↦ trivial, fun _ ↦ pow_ne_zero (k + 1) hω.ne'⟩
      rw [hsupp, measure_univ]; exact zero_lt_one
    have hA_eq : A⁻¹ * (1 / ((k : ℝ) + 1)) =
        ((A * ((k + 1 : ℕ) : ℝ)) ^ (k + 1)) ^ (-(1 : ℝ) / ((k : ℝ) + 1)) := by
      have hbase : 0 < A * ((k + 1 : ℕ) : ℝ) := by positivity
      rw [← Real.rpow_natCast, ← Real.rpow_mul hbase.le,
        show ((k + 1 : ℕ) : ℝ) * (-(1 : ℝ) / ((k : ℝ) + 1)) = -1 by push_cast; field_simp,
        Real.rpow_neg_one, mul_inv, one_div]; push_cast; rfl
    rw [hA_eq]
    exact Real.rpow_le_rpow_of_nonpos hE_pos (by simpa using hbound (k + 1) (Nat.succ_pos k))
      (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
  have hharm : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) := by
    simpa [← mul_assoc, mul_inv_cancel₀ hA.ne'] using
      (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle hsum).mul_left A
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp (by
    simpa [Nat.cast_add, Nat.cast_one] using hharm))

/-- Carleman's series condition holds for the even moments of `randomVarianceZ L α d`. -/
theorem satisfiesCarlemanSeries_randomVarianceZ (h : IsUnitAlphaStableSubordinator P L α)
    {d : ℝ} (hd1 : d < 1 / 2) (hrα : 1 - 2 * d < α) :
    SatisfiesCarlemanSeries
      (fun n : ℕ ↦ Real.sqrt (∫ ω, (randomVarianceZ L α d ω) ^ (2 * n) ∂P)) := by
  obtain ⟨A, hA, hbound⟩ := h.integral_pow_randomVarianceZ_le_mul_pow hd1 hrα
  refine satisfiesCarlemanSeries_of_le_two_mul_pow
    (m := fun k ↦ ∫ ω, (randomVarianceZ L α d ω) ^ k ∂P) hA fun n hn ↦ ⟨?_, ?_⟩
  · exact integral_nonneg fun ω ↦ pow_nonneg (randomVarianceZ_nonneg _ hd1 hrα ω) _
  · simpa [Nat.cast_mul, Nat.cast_ofNat, mul_comm 2 (n : ℝ), ← mul_assoc] using
      hbound (2 * n) (by omega)

/-- **Moment determinacy of `Z(α, d)`**: the distribution of `randomVarianceZ L α d` under `P`
is uniquely determined by its moments. -/
theorem isMomentDeterminate_randomVarianceZ (h : IsUnitAlphaStableSubordinator P L α)
    {d : ℝ} (hd1 : d < 1 / 2) (hrα : 1 - 2 * d < α) :
    IsMomentDeterminate
      (⟨P.map (randomVarianceZ L α d),
        (Measure.isProbabilityMeasure_map_iff
          (h.measurable_randomVarianceZ d).aemeasurable).mpr h.isProbabilityMeasure⟩ :
        ProbabilityMeasure ℝ) := by
  have hP := h.isProbabilityMeasure; have hm := h.measurable_randomVarianceZ d
  refine isMomentDeterminate_of_carleman (fun k ↦ ?_) ?_
  · change Integrable (fun x : ℝ ↦ x ^ k) (P.map (randomVarianceZ L α d))
    rw [integrable_map_measure (continuous_pow k).measurable.aestronglyMeasurable hm.aemeasurable]
    exact h.integrable_pow_randomVarianceZ hd1 hrα k
  · have hmom (n : ℕ) : ∫ x : ℝ, x ^ (2 * n) ∂(P.map (randomVarianceZ L α d)) =
        ∫ ω, (randomVarianceZ L α d ω) ^ (2 * n) ∂P :=
      integral_map hm.aemeasurable (continuous_pow (2 * n)).measurable.aestronglyMeasurable
    simpa only [ProbabilityMeasure.coe_mk, hmom] using
      h.satisfiesCarlemanSeries_randomVarianceZ hd1 hrα

end IsUnitAlphaStableSubordinator

end HigherMomentsAndCarleman

/-! ### Section 2: Strict Non-Degeneracy and Non-Gaussianity of `nvmLimitLaw` -/

section NonDegeneracyAndNonGaussianity

namespace IsUnitAlphaStableSubordinator

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : ℝ → Ω → ℝ} {α : ℝ}

/-- Integrability of `(Z(α, d) - 1)^2` under `P` for `0 < d < 1 / 2` and `1 - 2 * d < α < 1`. -/
theorem integrable_sub_one_sq_randomVarianceZ (h : IsUnitAlphaStableSubordinator P L α)
    {d : ℝ} (hd1 : d < 1 / 2) (hrα : 1 - 2 * d < α) :
    Integrable (fun ω ↦ (randomVarianceZ L α d ω - 1) ^ 2) P := by
  have hP := h.isProbabilityMeasure
  have h1 : Integrable (fun ω ↦ 2 * randomVarianceZ L α d ω) P := by
    simpa only [pow_one] using (h.integrable_pow_randomVarianceZ hd1 hrα 1).const_mul 2
  have h2 := h.integrable_pow_randomVarianceZ hd1 hrα 2
  exact ((h2.sub h1).add (integrable_const 1)).congr
    (ae_of_all _ fun ω ↦ by simp only [Pi.add_apply, Pi.sub_apply]; ring)

/-- Centered second moment identity `∫ ω, (Z(α, d) ω - 1)^2 ∂P = (∫ ω, Z(α, d) ω ^ 2 ∂P) - 1`. -/
theorem integral_sub_one_sq_randomVarianceZ (h : IsUnitAlphaStableSubordinator P L α)
    {d : ℝ} (hd1 : d < 1 / 2) (hrα : 1 - 2 * d < α) :
    ∫ ω, (randomVarianceZ L α d ω - 1) ^ 2 ∂P =
      (∫ ω, (randomVarianceZ L α d ω) ^ 2 ∂P) - 1 := by
  have hP := h.isProbabilityMeasure
  have h1 : Integrable (fun ω ↦ randomVarianceZ L α d ω) P := by
    simpa only [pow_one] using h.integrable_pow_randomVarianceZ hd1 hrα 1
  have h1_mul : Integrable (fun ω ↦ 2 * randomVarianceZ L α d ω) P := h1.const_mul 2
  have h2 := h.integrable_pow_randomVarianceZ hd1 hrα 2
  have hsub : Integrable (fun ω ↦ (randomVarianceZ L α d ω) ^ 2 - 2 * randomVarianceZ L α d ω) P :=
    h2.sub h1_mul
  have hexp : (fun ω ↦ (randomVarianceZ L α d ω - 1) ^ 2) =
      fun ω ↦ ((randomVarianceZ L α d ω) ^ 2 - 2 * randomVarianceZ L α d ω) + 1 := by
    ext ω; ring
  rw [hexp, integral_add hsub (integrable_const 1),
    integral_sub h2 h1_mul, integral_const_mul, integral_const, probReal_univ,
    one_smul, h.integral_randomVarianceZ hd1 hrα]
  ring

private lemma measure_eval_one_le_pos (h : IsUnitAlphaStableSubordinator P L α)
    {ε : ℝ} (hε : 0 < ε) : 0 < P {ω | L 1 ω ≤ ε} := by
  have hP := h.isProbabilityMeasure
  by_contra hnot
  have hzero : P {ω | L 1 ω ≤ ε} = 0 := le_antisymm (not_lt.mp hnot) bot_le
  have hae_gt : ∀ᵐ ω ∂P, ε < L 1 ω := by
    rw [ae_iff]; simpa only [not_lt] using hzero
  have h1α : 0 < 1 - α := sub_pos.mpr h.alpha_lt_one
  let lam : ℝ := (ε⁻¹ + 1) ^ (1 - α)⁻¹
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos (by positivity) _
  have hlam_pow : lam ^ (1 - α) = ε⁻¹ + 1 := by
    dsimp only [lam]
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ h1α.ne', Real.rpow_one]
  have hlam_eq : lam = lam ^ α * (ε⁻¹ + 1) := by
    rw [← hlam_pow, ← Real.rpow_add hlam_pos, add_sub_cancel, Real.rpow_one]
  have hlt_exp : lam ^ α < lam * ε := by
    have hmul : lam * ε = lam ^ α * (1 + ε) := by
      nth_rw 1 [hlam_eq]; field_simp [hε.ne']
    have hpow_pos : 0 < lam ^ α := Real.rpow_pos_of_pos hlam_pos _
    nlinarith
  have hint : Integrable (fun ω ↦ Real.exp (-lam * L 1 ω)) P :=
    Integrable.of_bound
      (Real.continuous_exp.measurable.comp
        ((h.measurable_eval zero_le_one).const_mul (-lam))).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam_pos.le)
          (h.nonneg ω zero_le_one))
  have hle_int : ∫ ω, Real.exp (-lam * L 1 ω) ∂P ≤ Real.exp (-lam * ε) := by
    calc ∫ ω, Real.exp (-lam * L 1 ω) ∂P
      _ ≤ ∫ _, Real.exp (-lam * ε) ∂P :=
          integral_mono_ae hint (integrable_const _) (hae_gt.mono fun ω hω ↦
            Real.exp_le_exp.mpr (by nlinarith))
      _ = Real.exp (-lam * ε) := by rw [integral_const, probReal_univ, one_smul]
  have hlap := h.laplace (t := 1) (lam := lam) zero_le_one hlam_pos.le
  rw [hlap, show -(1 : ℝ) * lam ^ α = -lam ^ α by ring, Real.exp_le_exp] at hle_int
  linarith

/-- `randomVarianceZ L α d` is not almost surely equal to `1` when `0 < d < 1 / 2` and
`1 - 2 * d < α < 1`. -/
theorem not_ae_eq_one_randomVarianceZ (h : IsUnitAlphaStableSubordinator P L α) {d : ℝ}
    (hd1 : d < 1 / 2) (hrα : 1 - 2 * d < α) :
    ¬ (∀ᵐ ω ∂P, randomVarianceZ L α d ω = 1) := by
  intro hae_one
  let r : ℝ := 1 - 2 * d
  have hr : 0 < r := by linarith
  let C : ℝ := nvmNormConst α r
  have hC : 0 < C := nvmNormConst_pos hr hrα
  let ε : ℝ := (C / 32) ^ r⁻¹
  have hε : 0 < ε := Real.rpow_pos_of_pos (by positivity) _
  have hε_rpow : ε ^ (2 * d - 1) = 32 / C := by
    dsimp only [ε]
    rw [show 2 * d - 1 = -r by dsimp [r]; ring, ← Real.rpow_mul (by positivity),
      show r⁻¹ * -r = -1 by field_simp [hr.ne'], Real.rpow_neg_one, inv_div]
  have hpos_A : P {ω | L 1 ω ≤ ε} ≠ 0 := (h.measure_eval_one_le_pos hε).ne'
  have hae_good : ∀ᵐ ω ∂P, 0 < L (3 / 4) ω - L (1 / 4) ω ∧
      IntegrableOn (fun p : ℝ × ℝ ↦ |L p.1 ω - L p.2 ω| ^ (2 * d - 1))
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) volume ∧
      randomVarianceZ L α d ω = 1 := by
    filter_upwards [h.ae_pos_sub (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (1 / 4 : ℝ) < 3 / 4),
      h.ae_integrableOn_subordinatorDoubleIntegral hd1 hrα, hae_one] with ω h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hne : ({ω | L 1 ω ≤ ε} ∩ {ω | 0 < L (3 / 4) ω - L (1 / 4) ω ∧
      IntegrableOn (fun p : ℝ × ℝ ↦ |L p.1 ω - L p.2 ω| ^ (2 * d - 1))
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) volume ∧
      randomVarianceZ L α d ω = 1}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : {ω | L 1 ω ≤ ε} ⊆ {ω | 0 < L (3 / 4) ω - L (1 / 4) ω ∧
        IntegrableOn (fun p : ℝ × ℝ ↦ |L p.1 ω - L p.2 ω| ^ (2 * d - 1))
          (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) volume ∧
        randomVarianceZ L α d ω = 1}ᶜ :=
      (Set.disjoint_iff_inter_eq_empty.mpr hemp).subset_compl_right
    exact hpos_A (measure_mono_null hsub (ae_iff.mp hae_good))
  obtain ⟨ω, hL1_le, hinc, hint, hZ1⟩ := hne
  change L 1 ω ≤ ε at hL1_le
  let R : Set (ℝ × ℝ) := Icc 0 (1 / 4) ×ˢ Icc (3 / 4) 1
  have hR_sub : R ⊆ Icc 0 1 ×ˢ Icc 0 1 :=
    Set.prod_mono (Icc_subset_Icc_right (by norm_num)) (Icc_subset_Icc_left (by norm_num))
  have hR_vol : volume.real R = 1 / 16 := by
    rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    norm_num
  have hlow : ∀ p ∈ R, ε ^ (2 * d - 1) ≤ |L p.1 ω - L p.2 ω| ^ (2 * d - 1) := by
    intro p hp
    have hle1 : L p.1 ω ≤ L (1 / 4) ω := h.monotoneOn ω hp.1.1 (by norm_num) hp.1.2
    have hge2 : L (3 / 4) ω ≤ L p.2 ω :=
      h.monotoneOn ω (by norm_num) (mem_Ici.mpr (by linarith [hp.2.1])) hp.2.1
    have hle2 : L p.2 ω ≤ L 1 ω :=
      h.monotoneOn ω (mem_Ici.mpr (by linarith [hp.2.1])) zero_le_one hp.2.2
    have hnn1 : 0 ≤ L p.1 ω := h.nonneg ω hp.1.1
    have hdiff_pos : 0 < |L p.1 ω - L p.2 ω| := by
      rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
    have hdiff_le : |L p.1 ω - L p.2 ω| ≤ ε := by
      rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
    exact Real.rpow_le_rpow_of_nonpos hdiff_pos hdiff_le (by linarith)
  have hR_int : (1 / 16 : ℝ) * ε ^ (2 * d - 1) ≤ subordinatorDoubleIntegral L d ω := by
    have hc_eq : (1 / 16 : ℝ) * ε ^ (2 * d - 1) = ∫ _ in R, ε ^ (2 * d - 1) := by
      rw [setIntegral_const, smul_eq_mul, hR_vol]
    rw [hc_eq, subordinatorDoubleIntegral_def]
    exact (setIntegral_mono_on (integrableOn_const (hs := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
      exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne))
      (hint.mono_set hR_sub) (measurableSet_Icc.prod measurableSet_Icc) hlow).trans
      (setIntegral_mono_set hint (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (Eventually.of_forall hR_sub))
  have htwo_le : (2 : ℝ) ≤ randomVarianceZ L α d ω := by
    have h2_eq : (2 : ℝ) = C * ((1 / 16 : ℝ) * ε ^ (2 * d - 1)) := by
      rw [hε_rpow]; field_simp [hC.ne']; ring
    rw [h2_eq, randomVarianceZ_def]
    exact mul_le_mul_of_nonneg_left hR_int hC.le
  linarith

/-- Strict second-moment inequality `1 < ∫ ω, Z(α, d) ω ^ 2 ∂P` for `0 < d < 1 / 2` and
`1 - 2 * d < α < 1`. -/
theorem one_lt_integral_sq_randomVarianceZ (h : IsUnitAlphaStableSubordinator P L α) {d : ℝ}
    (hd1 : d < 1 / 2) (hrα : 1 - 2 * d < α) :
    1 < ∫ ω, (randomVarianceZ L α d ω) ^ 2 ∂P := by
  have hint := h.integrable_sub_one_sq_randomVarianceZ hd1 hrα
  have hpos : 0 < ∫ ω, (randomVarianceZ L α d ω - 1) ^ 2 ∂P := by
    by_contra hle
    have hzero : ∫ ω, (randomVarianceZ L α d ω - 1) ^ 2 ∂P = 0 :=
      le_antisymm (not_lt.mp hle) (integral_nonneg fun _ ↦ sq_nonneg _)
    have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint).mp hzero
    refine h.not_ae_eq_one_randomVarianceZ hd1 hrα ?_
    filter_upwards [hae0] with ω (hω : (randomVarianceZ L α d ω - 1) ^ 2 = 0)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hω)
  linarith [h.integral_sub_one_sq_randomVarianceZ hd1 hrα]

/-- Strict positivity of the variance `0 < Var(Z(α, d))` for `0 < d < 1 / 2` and
`1 - 2 * d < α < 1`. -/
theorem variance_randomVarianceZ_pos (h : IsUnitAlphaStableSubordinator P L α) {d : ℝ}
    (hd1 : d < 1 / 2) (hrα : 1 - 2 * d < α) :
    0 < variance (randomVarianceZ L α d) P := by
  rw [variance_eq_integral (h.measurable_randomVarianceZ d).aemeasurable,
    h.integral_randomVarianceZ hd1 hrα,
    h.integral_sub_one_sq_randomVarianceZ hd1 hrα]
  linarith [h.one_lt_integral_sq_randomVarianceZ hd1 hrα]

end IsUnitAlphaStableSubordinator

/-- **Non-Gaussianity of the normal variance mixture limit law**: for `0 < d < 1 / 2` and
`1 - 2 * d < α < 1`, the limiting distribution `nvmLimitLaw α d` of `√Z(α, d) * N` is strictly
distinct from the standard normal law `gaussianReal 0 1`. -/
theorem nvmLimitLaw_ne_gaussianReal_std {α d : ℝ} (hd1 : d < 1 / 2)
    (hrα : 1 - 2 * d < α) (hα1 : α < 1) :
    nvmLimitLaw α d ≠ gaussianReal 0 1 := by
  intro heq
  have hα0 : 0 < α := by linarith
  have hsub := isUnitAlphaStableSubordinator_stableSubordinator hα0 hα1
  let P := stableSubordinatorProb α
  let Z := canonicalRandomVarianceZ α d
  have hcf_eq : charFun (nvmLimitLaw α d) 1 = charFun (gaussianReal 0 1) 1 := by rw [heq]
  have hcf_gauss : charFun (gaussianReal 0 1) 1 = ((Real.exp (-1 / 2) : ℝ) : ℂ) := by
    rw [charFun_gaussianReal, Complex.ofReal_exp]
    congr 1; norm_num
  rw [charFun_nvmLimitLaw_canonical hα0 hα1 hd1 hrα 1, hcf_gauss] at hcf_eq
  have hint_eq : ∫ ω, Real.exp (-Z ω / 2) ∂P = Real.exp (-1 / 2) := by
    refine (integral_congr_ae (ae_of_all _ fun ω ↦ ?_)).trans (Complex.ofReal_injective hcf_eq)
    dsimp only [Z]; congr 1; ring
  let g : Measure (ℝ × ℝ) → ℝ :=
    fun ω ↦ Real.exp (-Z ω / 2) - Real.exp (-1 / 2) * (1 - (Z ω - 1) / 2)
  have hg_fac (ω : Measure (ℝ × ℝ)) :
      g ω = Real.exp (-1 / 2) * (Real.exp (-(Z ω - 1) / 2) - (-(Z ω - 1) / 2 + 1)) := by
    dsimp only [g]
    rw [show -Z ω / 2 = -1 / 2 + (-(Z ω - 1) / 2) by ring, Real.exp_add]
    ring
  have hg_nn : ∀ ω, 0 ≤ g ω := fun ω ↦ by
    rw [hg_fac ω]
    exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (Real.add_one_le_exp _))
  have hexp_int : Integrable (fun ω ↦ Real.exp (-Z ω / 2)) P :=
    Integrable.of_bound
      (Real.continuous_exp.measurable.comp
        (((measurable_canonicalRandomVarianceZ α d).neg).div_const 2)).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        have hZ_nn : 0 ≤ Z ω := randomVarianceZ_nonneg _ hd1 hrα ω
        linarith)
  have hZ_int : Integrable Z P := by
    simpa only [Z, P, canonicalRandomVarianceZ_def] using
      hsub.integrable_randomVarianceZ hd1 hrα
  have hlin_int : Integrable (fun ω ↦ Real.exp (-1 / 2) * (1 - (Z ω - 1) / 2)) P :=
    ((integrable_const (1 : ℝ)).sub ((hZ_int.sub (integrable_const 1)).div_const 2)).const_mul _
  have hg_int : Integrable g P := hexp_int.sub hlin_int
  have hEZ : ∫ ω, Z ω ∂P = 1 := by
    simpa only [Z, P, canonicalRandomVarianceZ_def] using
      hsub.integral_randomVarianceZ hd1 hrα
  have hg_zero : ∫ ω, g ω ∂P = 0 := by
    dsimp only [g]
    have hZsub : Integrable (fun ω ↦ Z ω - 1) P := hZ_int.sub (integrable_const 1)
    have hZdiv : Integrable (fun ω ↦ (Z ω - 1) / 2) P := hZsub.div_const 2
    rw [integral_sub hexp_int hlin_int, hint_eq, integral_const_mul,
      integral_sub (integrable_const (1 : ℝ)) hZdiv, integral_div,
      integral_sub hZ_int (integrable_const (1 : ℝ)), hEZ]
    simp [P]
  have hae_g0 := (integral_eq_zero_iff_of_nonneg hg_nn hg_int).mp hg_zero
  refine hsub.not_ae_eq_one_randomVarianceZ hd1 hrα ?_
  filter_upwards [hae_g0] with ω (hω : g ω = 0)
  rw [hg_fac ω, mul_eq_zero] at hω
  have hsub0 : Real.exp (-(Z ω - 1) / 2) - (-(Z ω - 1) / 2 + 1) = 0 :=
    hω.resolve_left (Real.exp_pos _).ne'
  have hu0 : -(Z ω - 1) / 2 = 0 := by
    by_contra hne
    linarith [Real.add_one_lt_exp hne]
  rw [← canonicalRandomVarianceZ_def]
  change Z ω = 1
  linarith

end NonDegeneracyAndNonGaussianity

end Papers.arxiv_2409_09498
