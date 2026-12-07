module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamedou Ould-Haye, Anne Philippe,
   "Asymptotics for irregularly observed long memory processes", arXiv:2409.09498v2,
   https://arxiv.org/abs/2409.09498v1, DOI: https://doi.org/10.1016/j.spa.2025.104631. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09498.RenewalInverseMoments
public import Papers.arxiv_2409_09498.RenewalLimitLaws

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.IdentDistrib
import TauCeti.Probability.Independence.ConvolutionPower

/-!
# Heavy-Tail Renewal Grid Bounds: Lemma 1 Parts (ii) and (iv)

Completes the renewal-process technical infrastructure from Section 2 and the Appendix of
Ould-Haye and Philippe (`arXiv:2409.09498`), re-exporting
`Papers.«arxiv-2409.09498».RenewalQuantiles`, `Papers.«arxiv-2409.09498».RenewalMoments`,
`Papers.«arxiv-2409.09498».RenewalLimitLaws`, and
`Papers.«arxiv-2409.09498».RenewalInverseMoments`.

## Main declarations

- `Papers.«arxiv-2409.09498».lemma_technical_ii`,
  `Papers.«arxiv-2409.09498».lemma_technical_ii_abs`
- `Papers.«arxiv-2409.09498».lemma_technical_iv`,
  `Papers.«arxiv-2409.09498».lemma_technical_iv_abs`

## Source correspondence

In `subsampling.tex`:
- `\label{technical}` (ii) and (iv): `lemma_technical_ii`, `lemma_technical_iv`.

## Formalization notes

- Lemma 1(ii) (`\label{technical}`) has `b_1 = 0` at `n = 1`
  (`hasHeavyTail_renewalQuantile_one_eq_zero`), so `(T_{|⌊nx⌋-⌊ny⌋|} + 1) / b_1` is undefined
  mathematically at `n = 1`; the uniform grid bound `lemma_technical_ii` (and
  `lemma_technical_ii_abs`) therefore holds for all `n ≥ 2` (`b_n > 0` by `renewalQuantile_pos`).
- Lemma 1(iv) (`\label{technical}`) holds for `n ≥ n₀` with `b_n > 1` and `ℓ*(b_n) > 0`, and
  the Appendix proof's claim that the integrand in (iv) is uniformly bounded on `D_n` fails near
  `|x - y| ~ 1/n`, though the `[0, 1]^2` integral itself remains uniformly bounded via the
  strip-plus-Potter argument in `lemma_technical_grid_bound`.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2409_09498

section GridBounds

private lemma integrableOn_prod_abs_sub_rpow_neg' {β : ℝ} (hβ : β < 1) :
    IntegrableOn (fun p : ℝ × ℝ ↦ |p.1 - p.2| ^ (-β))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) volume := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ
  have hm : Measurable fun p : ℝ × ℝ ↦ |p.1 - p.2| ^ (-β) :=
    (continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable.pow_const (-β)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  change ∫⁻ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, ‖|p.1 - p.2| ^ (-β)‖ₑ < ∞
  simp_rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) _)]
  have hrest : (volume.restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) : Measure (ℝ × ℝ)) =
      volume.restrict (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_congr_set Ioo_ae_eq_Icc,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
  rw [← hrest, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod (fun p : ℝ × ℝ ↦ ENNReal.ofReal (|p.1 - p.2| ^ (-β)))
      (ENNReal.measurable_ofReal.comp hm).aemeasurable]
  have hslice (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
      ∫⁻ y in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (|x - y| ^ (-β)) ≤
        ENNReal.ofReal (2 / (1 - β)) := by
    have hintL : IntervalIntegrable (fun y : ℝ ↦ (x - y) ^ (-β)) volume 0 x := by
      simpa only [sub_self, sub_zero] using
        ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -β) :
          IntervalIntegrable (fun u : ℝ ↦ u ^ (-β)) volume 0 x).comp_sub_left x).symm
    have hintR : IntervalIntegrable (fun y : ℝ ↦ (y - x) ^ (-β)) volume x 1 := by
      simpa only [sub_self, zero_add, sub_add_cancel] using
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -β) :
          IntervalIntegrable (fun u : ℝ ↦ u ^ (-β)) volume 0 (1 - x)).comp_sub_right x
    have hL_eq : Set.EqOn (fun y : ℝ ↦ |x - y| ^ (-β)) (fun y : ℝ ↦ (x - y) ^ (-β))
        (Set.uIcc 0 x) := fun y hy ↦ by
      rw [Set.uIcc_of_le hx.1.le] at hy; dsimp only; rw [abs_of_nonneg (sub_nonneg.mpr hy.2)]
    have hR_eq : Set.EqOn (fun y : ℝ ↦ |x - y| ^ (-β)) (fun y : ℝ ↦ (y - x) ^ (-β))
        (Set.uIcc x 1) := fun y hy ↦ by
      rw [Set.uIcc_of_le hx.2.le] at hy; dsimp only
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hy.1)]
    have hL' := hintL.congr fun y hy ↦ (hL_eq (Set.uIoc_subset_uIcc hy)).symm
    have hR' := hintR.congr fun y hy ↦ (hR_eq (Set.uIoc_subset_uIcc hy)).symm
    have heval : ∫ y in (0 : ℝ)..1, |x - y| ^ (-β) =
        (x ^ (1 - β) + (1 - x) ^ (1 - β)) / (1 - β) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hL' hR',
        intervalIntegral.integral_congr hL_eq, intervalIntegral.integral_congr hR_eq,
        intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (-β)) x,
        intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ (-β)) x,
        sub_self, sub_zero, integral_rpow (Or.inl (by linarith)),
        integral_rpow (Or.inl (by linarith)), show -β + 1 = 1 - β by ring,
        Real.zero_rpow h1β.ne', sub_zero]
      ring
    rw [← ofReal_integral_eq_lintegral_ofReal
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp (hL'.trans hR'))
        (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, heval]
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ h1β.le)
    linarith [Real.rpow_le_one hx.1.le hx.2.le h1β.le,
      Real.rpow_le_one (sub_nonneg.mpr hx.2.le) (by linarith [hx.1]) h1β.le]
  calc ∫⁻ x in Set.Ioo (0 : ℝ) 1, ∫⁻ y in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (|x - y| ^ (-β))
      ≤ ∫⁻ _ in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (2 / (1 - β)) :=
        setLIntegral_mono measurable_const fun x hx ↦ hslice x hx
    _ = ENNReal.ofReal (2 / (1 - β)) * volume (Set.Ioo (0 : ℝ) 1) := setLIntegral_const _ _
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ioo_lt_top

private lemma volume_real_strip_Icc_sq_le {δ : ℝ} (hδ : 0 ≤ δ) :
    volume.real {p : ℝ × ℝ | p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ∧ |p.1 - p.2| ≤ δ} ≤
      2 * δ := by
  let S : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ∧ |p.1 - p.2| ≤ δ}
  have hSm : MeasurableSet S := (measurableSet_Icc.prod measurableSet_Icc).inter
    (measurableSet_le (continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable
      measurable_const)
  have hS_sub : S ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := fun _ hp ↦ hp.1
  have hind_eq : volume.real S =
      ∫ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, S.indicator (fun _ ↦ (1 : ℝ)) p := by
    rw [setIntegral_indicator hSm, Set.inter_eq_right.mpr hS_sub,
      setIntegral_const, smul_eq_mul, mul_one]
  have hprod_fin : (volume.prod volume) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) < ∞ := by
    rw [Measure.prod_prod]; exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top
  have hint_prod : IntegrableOn (S.indicator (fun _ ↦ (1 : ℝ)))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (volume.prod volume) :=
    ((integrableOn_const (C := 1) (hs := hprod_fin.ne)).indicator hSm).mono_set
      (Set.Subset.refl _)
  rw [hind_eq, Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ hint_prod]
  have hinner (x : ℝ) :
      ∫ y in Set.Icc (0 : ℝ) 1, S.indicator (fun _ ↦ (1 : ℝ)) (x, y) ≤ 2 * δ := by
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · have hle : ∫ y in Set.Icc (0 : ℝ) 1, S.indicator (fun _ ↦ (1 : ℝ)) (x, y) ≤
          ∫ y in Set.Icc (x - δ) (x + δ), (1 : ℝ) := by
        have hind_sub : ∀ y ∈ Set.Icc (0 : ℝ) 1, S.indicator (fun _ ↦ (1 : ℝ)) (x, y) ≤
            (Set.Icc (x - δ) (x + δ)).indicator (fun _ ↦ (1 : ℝ)) y := fun y _ ↦ by
          rw [Set.indicator_apply, Set.indicator_apply]; split_ifs with h1 h2 h2
          · exact le_rfl
          · exfalso; apply h2; rw [Set.mem_Icc]
            have habs := abs_sub_le_iff.mp h1.2
            constructor <;> linarith [habs.1, habs.2]
          · exact zero_le_one
          · exact le_rfl
        have h_slice_meas : MeasurableSet {y : ℝ | (x, y) ∈ S} :=
          measurable_prodMk_left hSm
        have h_eq_ind : (fun y ↦ S.indicator (fun _ ↦ (1 : ℝ)) (x, y)) =
            {y : ℝ | (x, y) ∈ S}.indicator (fun _ ↦ (1 : ℝ)) := by
          ext y; simp [Set.indicator_apply]
        calc ∫ y in Set.Icc (0 : ℝ) 1, S.indicator (fun _ ↦ (1 : ℝ)) (x, y)
            ≤ ∫ y in Set.Icc (0 : ℝ) 1,
                (Set.Icc (x - δ) (x + δ)).indicator (fun _ ↦ (1 : ℝ)) y := by
              refine setIntegral_mono_on ?_ ?_ measurableSet_Icc hind_sub
              · rw [h_eq_ind]
                exact (integrableOn_const (C := 1) (hs := measure_Icc_lt_top.ne)).indicator
                  h_slice_meas
              · exact (integrableOn_const (C := 1) (hs := measure_Icc_lt_top.ne)).indicator
                  measurableSet_Icc
          _ ≤ ∫ y, (Set.Icc (x - δ) (x + δ)).indicator (fun _ ↦ (1 : ℝ)) y :=
              setIntegral_le_integral
                ((integrableOn_const (C := 1) (hs := measure_Icc_lt_top.ne)).integrable_indicator
                  measurableSet_Icc)
                (ae_of_all _ fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
          _ = ∫ y in Set.Icc (x - δ) (x + δ), (1 : ℝ) := integral_indicator measurableSet_Icc
      have hvol : ∫ _ in Set.Icc (x - δ) (x + δ), (1 : ℝ) = 2 * δ := by
        rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le (by linarith)]
        ring
      exact hle.trans_eq hvol
    · have hz : ∀ y, S.indicator (fun _ ↦ (1 : ℝ)) (x, y) = 0 := fun y ↦ by
        rw [Set.indicator_of_notMem]; exact fun hmem ↦ hx hmem.1.1
      simp_rw [hz, integral_zero]; linarith
  calc ∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1, S.indicator (fun _ ↦ (1 : ℝ)) (x, y)
      ≤ ∫ _ in Set.Icc (0 : ℝ) 1, (2 * δ) := by
        refine setIntegral_mono_on ?_ (integrableOn_const (hs := measure_Icc_lt_top.ne))
          measurableSet_Icc fun x _ ↦ hinner x
        have hint_restr : Integrable (S.indicator (fun _ ↦ (1 : ℝ)))
            ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 1))) := by
          rwa [Measure.prod_restrict]
        exact hint_restr.integral_prod_left
    _ = 2 * δ := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le zero_le_one]; ring

private lemma identDistrib_abs_renewalWalk_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Δ : ℕ → Ω → ℝ} {μ : Measure ℝ} (hindep : iIndepFun Δ P) (hΔ_meas : ∀ j, Measurable (Δ j))
    (hlaw : ∀ j, HasLaw (Δ j) μ P) (hΔ_nn : ∀ j, ∀ᵐ ω ∂P, 0 ≤ Δ j ω) (k l : ℕ) :
    IdentDistrib (fun ω ↦ |renewalWalk Δ k ω - renewalWalk Δ l ω|)
      (renewalWalk Δ (Int.natAbs ((k : ℤ) - l))) P P := by
  have := hindep.isProbabilityMeasure
  let d : ℕ := Int.natAbs ((k : ℤ) - l)
  have hm1 : Measurable (fun ω ↦ |renewalWalk Δ k ω - renewalWalk Δ l ω|) :=
    continuous_abs.measurable.comp
      ((measurable_renewalWalk hΔ_meas k).sub (measurable_renewalWalk hΔ_meas l))
  have hm2 : Measurable (renewalWalk Δ d) := measurable_renewalWalk hΔ_meas d
  refine ⟨hm1.aemeasurable, hm2.aemeasurable, ?_⟩
  rcases le_total l k with hlk | hkl
  · have hd : d = k - l := by dsimp only [d]; omega
    have h_ae : (fun ω ↦ |renewalWalk Δ k ω - renewalWalk Δ l ω|) =ᵐ[P]
        fun ω ↦ ∑ j ∈ Finset.Ico l k, Δ j ω := by
      have hall := (ae_ball_iff (Finset.countable_toSet (Finset.Ico l k))).mpr fun j _ ↦ hΔ_nn j
      exact hall.mono fun ω hω ↦ by
        dsimp only
        rw [renewalWalk_sub_eq_sum_Ico Δ hlk ω,
          abs_of_nonneg (Finset.sum_nonneg fun j hj ↦ hω j hj)]
    rw [Measure.map_congr h_ae]
    have h1 := hindep.hasLaw_finset_sum_convolutionPower hlaw (Finset.Ico l k)
    have h2 := hindep.hasLaw_finset_sum_convolutionPower hlaw (Finset.range d)
    have hcard : (Finset.Ico l k).card = (Finset.range d).card := by
      simp [hd, Nat.card_Ico, Finset.card_range]
    have hsum1 : (∑ j ∈ Finset.Ico l k, Δ j) = fun ω ↦ ∑ j ∈ Finset.Ico l k, Δ j ω := by
      ext ω; simp
    have hsum2 : (∑ j ∈ Finset.range d, Δ j) = renewalWalk Δ d := by
      ext ω; simp
    rw [← hsum1, h1.map_eq, hcard, ← h2.map_eq, hsum2]
  · have hd : d = l - k := by dsimp only [d]; omega
    have h_ae : (fun ω ↦ |renewalWalk Δ k ω - renewalWalk Δ l ω|) =ᵐ[P]
        fun ω ↦ ∑ j ∈ Finset.Ico k l, Δ j ω := by
      have hall := (ae_ball_iff (Finset.countable_toSet (Finset.Ico k l))).mpr fun j _ ↦ hΔ_nn j
      exact hall.mono fun ω hω ↦ by
        dsimp only
        rw [abs_sub_comm, renewalWalk_sub_eq_sum_Ico Δ hkl ω,
          abs_of_nonneg (Finset.sum_nonneg fun j hj ↦ hω j hj)]
    rw [Measure.map_congr h_ae]
    have h1 := hindep.hasLaw_finset_sum_convolutionPower hlaw (Finset.Ico k l)
    have h2 := hindep.hasLaw_finset_sum_convolutionPower hlaw (Finset.range d)
    have hcard : (Finset.Ico k l).card = (Finset.range d).card := by
      simp [hd, Nat.card_Ico, Finset.card_range]
    have hsum1 : (∑ j ∈ Finset.Ico k l, Δ j) = fun ω ↦ ∑ j ∈ Finset.Ico k l, Δ j ω := by
      ext ω; simp
    have hsum2 : (∑ j ∈ Finset.range d, Δ j) = renewalWalk Δ d := by
      ext ω; simp
    rw [← hsum1, h1.map_eq, hcard, ← h2.map_eq, hsum2]

/-- Shared unit-square grid inverse-moment bound via diagonal-strip and Potter splitting. -/
private lemma lemma_technical_grid_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Δ : ℕ → Ω → ℝ} (hΔ_meas : ∀ j, Measurable (Δ j))
    (hΔ_nn : ∀ j, ∀ᵐ ω ∂P, 0 ≤ Δ j ω) {a : ℕ → ℝ} {n₀ : ℕ} (hn₀2 : 2 ≤ n₀)
    (ha_pos : ∀ n ≥ n₀, 0 < a n) (ha_nn : ∀ n, 0 ≤ a n)
    {r q C₁ C_pot : ℝ} (hr0 : 0 < r) (hq_nn : 0 ≤ q) (hrq : r * q < 1) (hC_pot : 0 < C_pot)
    (h_strip : Tendsto (fun n : ℕ ↦ a n ^ r / (n : ℝ)) atTop (𝓝 0))
    (h_single : ∀ k ≥ n₀, ∫ ω, ((renewalWalk Δ k ω + 1) / a k) ^ (-r) ∂P ≤ C₁)
    (h_pot : ∀ k, n₀ ≤ k → ∀ n, k ≤ n → a n / a k ≤ C_pot * ((n : ℝ) / (k : ℝ)) ^ q) :
    ∃ C : ℝ, ∀ (n : ℕ), n₀ ≤ n →
      ∫ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
        (∫ ω, ((renewalWalk Δ (Int.natAbs ((⌊(n : ℝ) * p.1⌋₊ : ℤ) - ⌊(n : ℝ) * p.2⌋₊)) ω + 1) /
          a n) ^ (-r) ∂P) ≤ C := by
  have hT_nn (k : ℕ) : ∀ᵐ ω ∂P, 0 ≤ renewalWalk Δ k ω := by
    have hall := (ae_ball_iff (Finset.countable_toSet (Finset.range k))).mpr fun j _ ↦ hΔ_nn j
    exact hall.mono fun ω hω ↦ by rw [renewalWalk_def]; exact Finset.sum_nonneg fun j hj ↦ hω j hj
  have h_strip_mul : Tendsto (fun n : ℕ ↦ 2 * (n₀ : ℝ) * (a n ^ r / (n : ℝ))) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_const_nhds (x := 2 * (n₀ : ℝ))).mul h_strip
  obtain ⟨N_s, hN_s⟩ := eventually_atTop.mp (h_strip_mul.eventually (gt_mem_nhds one_pos))
  let C_s : ℝ := max 1 ((Finset.Icc n₀ (max n₀ N_s)).sup'
    ⟨n₀, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩⟩
    fun n ↦ 2 * (n₀ : ℝ) * (a n ^ r / (n : ℝ)))
  have hC_s (n : ℕ) (hn : n₀ ≤ n) : 2 * (n₀ : ℝ) * (a n ^ r / (n : ℝ)) ≤ C_s := by
    by_cases hNs : max n₀ N_s < n
    · exact (hN_s n ((le_max_right _ _).trans hNs.le)).le.trans (le_max_left _ _)
    · exact (Finset.le_sup' (fun n ↦ 2 * (n₀ : ℝ) * (a n ^ r / (n : ℝ)))
        (Finset.mem_Icc.mpr ⟨hn, not_lt.mp hNs⟩)).trans (le_max_right _ _)
  let K_ker : ℝ := max 0 C₁ * (C_pot * (2 : ℝ) ^ q) ^ r
  have hK_ker_nn : 0 ≤ K_ker := by positivity
  let I_ker : ℝ := ∫ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, |p.1 - p.2| ^ (-(r * q))
  have h_ker_int : IntegrableOn (fun p : ℝ × ℝ ↦ |p.1 - p.2| ^ (-(r * q)))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) volume :=
    integrableOn_prod_abs_sub_rpow_neg' hrq
  refine ⟨C_s + K_ker * I_ker, fun n hn ↦ ?_⟩
  have han_pos : 0 < a n := ha_pos n hn
  have h_inv_an : a n ^ r = (1 / a n) ^ (-r) := by
    rw [one_div, Real.inv_rpow han_pos.le, ← Real.rpow_neg han_pos.le, neg_neg]
  let f : ℝ × ℝ → ℝ := fun p ↦
    ∫ ω, ((renewalWalk Δ (Int.natAbs ((⌊(n : ℝ) * p.1⌋₊ : ℤ) - ⌊(n : ℝ) * p.2⌋₊)) ω + 1) /
      a n) ^ (-r) ∂P
  have hf_meas : Measurable f := by
    let g : ℕ × ℕ → ℝ := fun kl ↦
      ∫ ω, ((renewalWalk Δ (Int.natAbs ((kl.1 : ℤ) - kl.2)) ω + 1) / a n) ^ (-r) ∂P
    have hg_meas : Measurable g := measurable_of_countable g
    have hidx_meas : Measurable (fun p : ℝ × ℝ ↦ (⌊(n : ℝ) * p.1⌋₊, ⌊(n : ℝ) * p.2⌋₊)) :=
      (Nat.measurable_floor.comp (measurable_const.mul measurable_fst)).prodMk
        (Nat.measurable_floor.comp (measurable_const.mul measurable_snd))
    have hfg : f = g ∘ fun p : ℝ × ℝ ↦ (⌊(n : ℝ) * p.1⌋₊, ⌊(n : ℝ) * p.2⌋₊) := rfl
    rw [hfg]; exact hg_meas.comp hidx_meas
  have hf_nn (p : ℝ × ℝ) : 0 ≤ f p :=
    integral_nonneg_of_ae ((hT_nn _).mono fun ω hT ↦
      Real.rpow_nonneg (div_nonneg (by linarith) (ha_nn n)) _)
  have hf_bdd (p : ℝ × ℝ) : f p ≤ a n ^ r := by
    have h_ae : (fun ω ↦
        ((renewalWalk Δ (Int.natAbs ((⌊(n : ℝ) * p.1⌋₊ : ℤ) - ⌊(n : ℝ) * p.2⌋₊)) ω + 1) /
          a n) ^ (-r)) ≤ᵐ[P] fun _ ↦ a n ^ r :=
      (hT_nn _).mono fun ω hT ↦ by
        change ((renewalWalk Δ _ ω + 1) / a n) ^ (-r) ≤ a n ^ r
        rw [h_inv_an]
        exact Real.rpow_le_rpow_of_nonpos (one_div_pos.mpr han_pos)
          (div_le_div_of_nonneg_right (by linarith) han_pos.le) (neg_nonpos.mpr hr0.le)
    have h_int : Integrable (fun ω ↦
        ((renewalWalk Δ (Int.natAbs ((⌊(n : ℝ) * p.1⌋₊ : ℤ) - ⌊(n : ℝ) * p.2⌋₊)) ω + 1) /
          a n) ^ (-r)) P :=
      (integrable_const (a n ^ r)).mono'
        ((((measurable_renewalWalk hΔ_meas _).add_const 1).div_const _).pow_const
          _).aestronglyMeasurable
        ((hT_nn (Int.natAbs ((⌊(n : ℝ) * p.1⌋₊ : ℤ) - ⌊(n : ℝ) * p.2⌋₊))).and h_ae |>.mono
          fun ω ⟨hT, hle⟩ ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (div_nonneg (by linarith) han_pos.le) _)]
          exact hle)
    calc f p ≤ ∫ _ : Ω, a n ^ r ∂P := integral_mono_ae h_int (integrable_const _) h_ae
      _ = a n ^ r := by simp
  have hS_fin : volume (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) < ∞ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top
  have hf_int : IntegrableOn f (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) volume :=
    (integrableOn_const (C := a n ^ r) (hs := hS_fin.ne)).mono'
      hf_meas.aestronglyMeasurable
      (ae_of_all _ fun p ↦ by rw [Real.norm_of_nonneg (hf_nn p)]; exact hf_bdd p)
  let S : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  let A₁ : Set (ℝ × ℝ) := {p ∈ S | |p.1 - p.2| ≤ (n₀ : ℝ) / (n : ℝ)}
  let A₂ : Set (ℝ × ℝ) := {p ∈ S | (n₀ : ℝ) / (n : ℝ) < |p.1 - p.2|}
  have hA₁m : MeasurableSet A₁ := (measurableSet_Icc.prod measurableSet_Icc).inter
    (measurableSet_le (continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable
      measurable_const)
  have hA₂m : MeasurableSet A₂ := (measurableSet_Icc.prod measurableSet_Icc).inter
    (measurableSet_lt measurable_const
      (continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable)
  have hS_eq : S = A₁ ∪ A₂ := by
    ext p; simp only [A₁, A₂, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · intro hp; rcases le_or_gt |p.1 - p.2| ((n₀ : ℝ) / (n : ℝ)) with h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, h⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hdisj : Disjoint A₁ A₂ := Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2.2
  have hsplit : ∫ p in S, f p = (∫ p in A₁, f p) + ∫ p in A₂, f p := by
    rw [hS_eq, setIntegral_union hdisj hA₂m
      (hf_int.mono_set (fun _ hp ↦ hp.1)) (hf_int.mono_set (fun _ hp ↦ hp.1))]
  have hA₁_le : ∫ p in A₁, f p ≤ C_s := by
    have h_pt : ∫ p in A₁, f p ≤ volume.real A₁ * a n ^ r := by
      calc ∫ p in A₁, f p
          ≤ ∫ _ in A₁, a n ^ r := setIntegral_mono_on (hf_int.mono_set (fun _ hp ↦ hp.1))
            (integrableOn_const
              (hs := ((measure_mono (fun _ (hp : _ ∈ A₁) ↦ hp.1)).trans_lt hS_fin).ne))
            hA₁m fun p _ ↦ hf_bdd p
        _ = volume.real A₁ * a n ^ r := by rw [setIntegral_const, smul_eq_mul]
    have h_vol : volume.real A₁ ≤ 2 * ((n₀ : ℝ) / (n : ℝ)) :=
      volume_real_strip_Icc_sq_le (by positivity)
    have h_mul : volume.real A₁ * a n ^ r ≤ 2 * (n₀ : ℝ) * (a n ^ r / (n : ℝ)) := by
      calc volume.real A₁ * a n ^ r
          ≤ (2 * ((n₀ : ℝ) / (n : ℝ))) * a n ^ r :=
            mul_le_mul_of_nonneg_right h_vol (Real.rpow_nonneg han_pos.le _)
        _ = 2 * (n₀ : ℝ) * (a n ^ r / (n : ℝ)) := by ring
    exact h_pt.trans (h_mul.trans (hC_s n hn))
  have hA₂_le : ∫ p in A₂, f p ≤ K_ker * I_ker := by
    have h_pt (p : ℝ × ℝ) (hp : p ∈ A₂) : f p ≤ K_ker * |p.1 - p.2| ^ (-(r * q)) := by
      let k : ℕ := Int.natAbs ((⌊(n : ℝ) * p.1⌋₊ : ℤ) - ⌊(n : ℝ) * p.2⌋₊)
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hk_lower : (n : ℝ) * |p.1 - p.2| - 1 < (k : ℝ) := by
        have hk_real : (k : ℝ) = |(⌊(n : ℝ) * p.1⌋₊ : ℝ) - (⌊(n : ℝ) * p.2⌋₊ : ℝ)| := by
          have : (k : ℤ) = |(⌊(n : ℝ) * p.1⌋₊ : ℤ) - (⌊(n : ℝ) * p.2⌋₊ : ℤ)| :=
            Int.natCast_natAbs _
          exact_mod_cast this
        rw [hk_real]
        have h1 : (n : ℝ) * p.1 - 1 < (⌊(n : ℝ) * p.1⌋₊ : ℝ) ∧
            (⌊(n : ℝ) * p.1⌋₊ : ℝ) ≤ (n : ℝ) * p.1 :=
          ⟨Nat.sub_one_lt_floor _, Nat.floor_le (mul_nonneg hn_pos.le hp.1.1.1)⟩
        have h2 : (n : ℝ) * p.2 - 1 < (⌊(n : ℝ) * p.2⌋₊ : ℝ) ∧
            (⌊(n : ℝ) * p.2⌋₊ : ℝ) ≤ (n : ℝ) * p.2 :=
          ⟨Nat.sub_one_lt_floor _, Nat.floor_le (mul_nonneg hn_pos.le hp.1.2.1)⟩
        rcases le_total p.1 p.2 with h12 | h21
        · rw [abs_of_nonpos (sub_nonpos.mpr h12), neg_sub]
          have h_le : (⌊(n : ℝ) * p.2⌋₊ : ℝ) - (⌊(n : ℝ) * p.1⌋₊ : ℝ) ≤
              |(⌊(n : ℝ) * p.1⌋₊ : ℝ) - (⌊(n : ℝ) * p.2⌋₊ : ℝ)| := by
            rw [abs_sub_comm]; exact le_abs_self _
          linarith
        · rw [abs_of_nonneg (sub_nonneg.mpr h21)]
          have h_le : (⌊(n : ℝ) * p.1⌋₊ : ℝ) - (⌊(n : ℝ) * p.2⌋₊ : ℝ) ≤
              |(⌊(n : ℝ) * p.1⌋₊ : ℝ) - (⌊(n : ℝ) * p.2⌋₊ : ℝ)| := le_abs_self _
          linarith
      have h_n_abs_gt : (n₀ : ℝ) < (n : ℝ) * |p.1 - p.2| := by
        linarith [(div_lt_iff₀ hn_pos).mp hp.2]
      have hk_ge_half : (n : ℝ) * |p.1 - p.2| / 2 < (k : ℝ) := by
        have hn₀_r : (2 : ℝ) ≤ n₀ := by exact_mod_cast hn₀2
        linarith
      have hk_ge_n₀ : n₀ ≤ k := by
        have h_n0_lt : (n₀ : ℝ) - 1 < (k : ℝ) := by linarith
        have : ((n₀ - 1 : ℕ) : ℝ) < (k : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ n₀), Nat.cast_one]; exact h_n0_lt
        have hk_gt : n₀ - 1 < k := by exact_mod_cast this
        omega
      have hk_le_n : k ≤ n := by
        have h_floor_le (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) : ⌊(n : ℝ) * u⌋₊ ≤ n := by
          exact Nat.le_of_lt_succ ((Nat.floor_lt (mul_nonneg (Nat.cast_nonneg n) hu.1)).mpr
            (by simp only [Nat.cast_succ]; nlinarith [hu.2]))
        have hf1 := h_floor_le p.1 hp.1.1; have hf2 := h_floor_le p.2 hp.1.2
        dsimp only [k]; omega
      have hak_pos : 0 < a k := ha_pos k hk_ge_n₀
      have h_scale_eq : f p = (a n / a k) ^ r *
          ∫ ω, ((renewalWalk Δ k ω + 1) / a k) ^ (-r) ∂P := by
        dsimp only [f]; change ∫ ω, ((renewalWalk Δ k ω + 1) / a n) ^ (-r) ∂P = _
        have heq : (fun ω ↦ ((renewalWalk Δ k ω + 1) / a n) ^ (-r)) =ᵐ[P]
            fun ω ↦ (a n / a k) ^ r * ((renewalWalk Δ k ω + 1) / a k) ^ (-r) :=
          (hT_nn k).mono fun ω hT ↦ by
            have h1 : (renewalWalk Δ k ω + 1) / a n =
                ((renewalWalk Δ k ω + 1) / a k) * (a k / a n) := by
              field_simp [hak_pos.ne', han_pos.ne']
            change ((renewalWalk Δ k ω + 1) / a n) ^ (-r) =
              (a n / a k) ^ r * ((renewalWalk Δ k ω + 1) / a k) ^ (-r)
            rw [h1, Real.mul_rpow (div_nonneg (by linarith) hak_pos.le)
              (div_nonneg hak_pos.le han_pos.le),
              Real.rpow_neg (div_nonneg hak_pos.le han_pos.le),
              ← Real.inv_rpow (div_nonneg hak_pos.le han_pos.le), inv_div, mul_comm]
        rw [integral_congr_ae heq, integral_const_mul]
      have h_abs_pos : 0 < |p.1 - p.2| := lt_of_le_of_lt (by positivity) hp.2
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have h_pot_a : a n / a k ≤ C_pot * (2 : ℝ) ^ q * |p.1 - p.2| ^ (-q) := by
        have h1 := h_pot k hk_ge_n₀ n hk_le_n
        have h_nk : (n : ℝ) / (k : ℝ) ≤ 2 * |p.1 - p.2|⁻¹ := by
          rw [div_le_iff₀ hk_pos]
          have h_half := mul_le_mul_of_nonneg_right hk_ge_half.le (inv_nonneg.mpr h_abs_pos.le)
          have h_eq1 : (n : ℝ) * |p.1 - p.2| / 2 * |p.1 - p.2|⁻¹ = (n : ℝ) / 2 := by
            field_simp [h_abs_pos.ne']
          linarith
        have h_rpow_nk : ((n : ℝ) / (k : ℝ)) ^ q ≤ (2 : ℝ) ^ q * |p.1 - p.2| ^ (-q) := by
          calc ((n : ℝ) / (k : ℝ)) ^ q
              ≤ (2 * |p.1 - p.2|⁻¹) ^ q := Real.rpow_le_rpow (by positivity) h_nk hq_nn
            _ = (2 : ℝ) ^ q * (|p.1 - p.2|⁻¹) ^ q :=
                Real.mul_rpow zero_le_two (inv_nonneg.mpr h_abs_pos.le)
            _ = (2 : ℝ) ^ q * |p.1 - p.2| ^ (-q) := by
                rw [Real.inv_rpow h_abs_pos.le, ← Real.rpow_neg h_abs_pos.le]
        calc a n / a k ≤ C_pot * ((n : ℝ) / (k : ℝ)) ^ q := h1
          _ ≤ C_pot * ((2 : ℝ) ^ q * |p.1 - p.2| ^ (-q)) :=
              mul_le_mul_of_nonneg_left h_rpow_nk hC_pot.le
          _ = C_pot * (2 : ℝ) ^ q * |p.1 - p.2| ^ (-q) := by ring
      have h_rpow_a : (a n / a k) ^ r ≤ (C_pot * (2 : ℝ) ^ q) ^ r * |p.1 - p.2| ^ (-(r * q)) := by
        calc (a n / a k) ^ r
            ≤ (C_pot * (2 : ℝ) ^ q * |p.1 - p.2| ^ (-q)) ^ r :=
              Real.rpow_le_rpow (div_nonneg han_pos.le hak_pos.le) h_pot_a hr0.le
          _ = (C_pot * (2 : ℝ) ^ q) ^ r * (|p.1 - p.2| ^ (-q)) ^ r :=
              Real.mul_rpow (by positivity) (Real.rpow_nonneg h_abs_pos.le _)
          _ = (C_pot * (2 : ℝ) ^ q) ^ r * |p.1 - p.2| ^ (-(r * q)) := by
              rw [← Real.rpow_mul h_abs_pos.le]; congr 2; ring
      rw [h_scale_eq]
      calc (a n / a k) ^ r * ∫ ω, ((renewalWalk Δ k ω + 1) / a k) ^ (-r) ∂P
          ≤ ((C_pot * (2 : ℝ) ^ q) ^ r * |p.1 - p.2| ^ (-(r * q))) * max 0 C₁ :=
            mul_le_mul h_rpow_a ((h_single k hk_ge_n₀).trans (le_max_right 0 C₁))
              (integral_nonneg_of_ae ((hT_nn k).mono fun _ hT ↦
                Real.rpow_nonneg (div_nonneg (by linarith) hak_pos.le) _))
              (by positivity)
        _ = K_ker * |p.1 - p.2| ^ (-(r * q)) := by dsimp only [K_ker]; ring
    calc ∫ p in A₂, f p
        ≤ ∫ p in A₂, K_ker * |p.1 - p.2| ^ (-(r * q)) :=
          setIntegral_mono_on (hf_int.mono_set (fun _ hp ↦ hp.1))
            ((h_ker_int.mono_set (fun _ (hp : _ ∈ A₂) ↦ hp.1)).const_mul K_ker) hA₂m h_pt
      _ ≤ ∫ p in S, K_ker * |p.1 - p.2| ^ (-(r * q)) :=
          setIntegral_mono_set (Integrable.const_mul h_ker_int K_ker)
            (ae_of_all _ fun _ ↦ mul_nonneg hK_ker_nn (Real.rpow_nonneg (abs_nonneg _) _))
            (Eventually.of_forall fun _ hp ↦ hp.1)
      _ = K_ker * I_ker := by rw [integral_const_mul]
  linarith [hsplit, hA₁_le, hA₂_le]

/-- Uniform unit-square grid inverse-moment bound for `0 < r < α ≤ 1`:
`sup_{n ≥ 2} ∫_{[0,1]^2} 𝔼[((T_{|⌊nx⌋ - ⌊ny⌋|} + 1) / b_n)^{-r}] dx dy < ∞`
(`b_1 = 0` for every `HasHeavyTail` distribution by `hasHeavyTail_renewalQuantile_one_eq_zero`,
so the integrand is undefined at `n = 1` and `n ≥ 2` ensures `b_n > 0`). -/
theorem lemma_technical_ii {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Δ : ℕ → Ω → ℝ}
    {μ : Measure ℝ} {α : ℝ} {ℓ : ℝ → ℝ}
    (hindep : iIndepFun Δ P) (hΔ_meas : ∀ j, Measurable (Δ j))
    (hlaw : ∀ j, HasLaw (Δ j) μ P) (hht : HasHeavyTail μ α ℓ)
    {r : ℝ} (hr0 : 0 < r) (hrα : r < α) :
    ∃ C : ℝ, ∀ (n : ℕ), 2 ≤ n →
      ∫ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
        (∫ ω, ((renewalWalk Δ (Int.natAbs ((⌊(n : ℝ) * p.1⌋₊ : ℤ) - ⌊(n : ℝ) * p.2⌋₊)) ω + 1) /
          renewalQuantile μ n) ^ (-r) ∂P) ≤ C := by
  have := hindep.isProbabilityMeasure
  have := hht.isProbabilityMeasure
  have hΔ_nn (j : ℕ) : ∀ᵐ ω ∂P, 0 ≤ Δ j ω := by
    have := (hlaw j).map_eq ▸ hht.measure_Iic_zero
    rw [Measure.map_apply (hΔ_meas j) measurableSet_Iic, measure_eq_zero_iff_ae_notMem] at this
    exact this.mono fun _ hω ↦ (not_le.mp hω).le
  have hT_nn (k : ℕ) : ∀ᵐ ω ∂P, 0 ≤ renewalWalk Δ k ω := by
    have hall := (ae_ball_iff (Finset.countable_toSet (Finset.range k))).mpr fun j _ ↦ hΔ_nn j
    exact hall.mono fun ω hω ↦ by rw [renewalWalk_def]; exact Finset.sum_nonneg fun j hj ↦ hω j hj
  obtain ⟨C₁, hC₁⟩ := lemma_technical_i hindep hΔ_meas hlaw hht hr0
  let δ : ℝ := (α - r) / (2 * α * r)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hrα) (mul_pos (mul_pos zero_lt_two hht.alpha_pos) hr0)
  have h_exp_lt : r * (1 / α + δ) < 1 := by
    dsimp only [δ]
    have h2ar : 2 * α * r ≠ 0 := (mul_pos (mul_pos zero_lt_two hht.alpha_pos) hr0).ne'
    have h1 : r * (1 / α + (α - r) / (2 * α * r)) = (r + α) / (2 * α) := by
      field_simp [hht.alpha_pos.ne', hr0.ne', h2ar]; ring
    rw [h1]
    exact (div_lt_one (mul_pos zero_lt_two hht.alpha_pos)).mpr (by linarith)
  obtain ⟨C_pot, hC_pot, h_pot⟩ := hht.exists_potter_bound_renewalQuantile hδ
  obtain ⟨n₀, hn₀2, hn₀⟩ := hht.exists_one_lt_renewalQuantile
  let a : ℕ → ℝ := fun n ↦ if n = 0 then 0 else renewalQuantile μ n
  have ha_pos (n : ℕ) (hn : n₀ ≤ n) : 0 < a n := by
    have hn0 : n ≠ 0 := by omega
    simp only [a, hn0, ↓reduceIte]; exact zero_lt_one.trans (hn₀ n hn).1
  have ha_nn (n : ℕ) : 0 ≤ a n := by
    rcases le_or_gt 2 n with hn2 | hn2
    · have hn0 : n ≠ 0 := by omega
      simp only [a, hn0, ↓reduceIte]; exact (hht.renewalQuantile_pos hn2).le
    · rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · simp [a]
      · have hn1 : n = 1 := by omega
        subst hn1
        simp [a, hasHeavyTail_renewalQuantile_one_eq_zero hht]
  have h_single (k : ℕ) (hk : n₀ ≤ k) :
      ∫ ω, ((renewalWalk Δ k ω + 1) / a k) ^ (-r) ∂P ≤ C₁ := by
    have hk0 : k ≠ 0 := by omega
    simp only [a, hk0, ↓reduceIte]
    have hbk_pos : 0 < renewalQuantile μ k := zero_lt_one.trans (hn₀ k hk).1
    have h_inv_bk : renewalQuantile μ k ^ r = (1 / renewalQuantile μ k) ^ (-r) := by
      rw [one_div, Real.inv_rpow hbk_pos.le, ← Real.rpow_neg hbk_pos.le, neg_neg]
    have hall := (ae_ball_iff (Finset.countable_toSet (Finset.range k))).mpr fun j _ ↦ hΔ_nn j
    have h_ae : (fun ω ↦ ((renewalWalk Δ k ω + 1) / renewalQuantile μ k) ^ (-r)) ≤ᵐ[P]
        fun ω ↦ ((runningMax Δ k ω + 1) / renewalQuantile μ k) ^ (-r) := hall.mono fun ω hω ↦ by
      have hk_pos : 0 < k := by omega
      have h_max_le : runningMax Δ k ω ≤ renewalWalk Δ k ω := by
        rw [runningMax_of_pos Δ hk_pos ω, renewalWalk_def]
        exact Finset.sup'_le _ _ fun j hj ↦ Finset.single_le_sum (fun i hi ↦ hω i hi) hj
      have hM_nn_ω : 0 ≤ runningMax Δ k ω := by
        rw [runningMax_of_pos Δ hk_pos ω]
        exact (hω 0 (Finset.mem_range.mpr hk_pos)).trans
          (Finset.le_sup' (Δ · ω) (Finset.mem_range.mpr hk_pos))
      exact Real.rpow_le_rpow_of_nonpos (div_pos (by linarith) hbk_pos)
        (div_le_div_of_nonneg_right (by linarith) hbk_pos.le) (neg_nonpos.mpr hr0.le)
    have h_int1 : Integrable (fun ω ↦ ((renewalWalk Δ k ω + 1) / renewalQuantile μ k) ^ (-r)) P :=
      (integrable_const (renewalQuantile μ k ^ r)).mono'
        ((((measurable_renewalWalk hΔ_meas k).add_const 1).div_const _).pow_const
          _).aestronglyMeasurable
        ((hT_nn k).mono fun ω hT ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (div_nonneg (by linarith) hbk_pos.le) _),
            h_inv_bk]
          exact Real.rpow_le_rpow_of_nonpos (one_div_pos.mpr hbk_pos)
            (div_le_div_of_nonneg_right (by linarith) hbk_pos.le) (neg_nonpos.mpr hr0.le))
    have hM_nn_ae : ∀ᵐ ω ∂P, 0 ≤ runningMax Δ k ω := hall.mono fun ω hω ↦ by
      have hk_pos : 0 < k := by omega
      rw [runningMax_of_pos Δ hk_pos ω]
      exact (hω 0 (Finset.mem_range.mpr hk_pos)).trans
        (Finset.le_sup' (Δ · ω) (Finset.mem_range.mpr hk_pos))
    have h_int2 : Integrable (fun ω ↦ ((runningMax Δ k ω + 1) / renewalQuantile μ k) ^ (-r)) P :=
      (integrable_const (renewalQuantile μ k ^ r)).mono'
        ((((measurable_runningMax hΔ_meas k).add_const 1).div_const _).pow_const
          _).aestronglyMeasurable
        (hM_nn_ae.mono fun ω hM ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (div_nonneg (by linarith) hbk_pos.le) _),
            h_inv_bk]
          exact Real.rpow_le_rpow_of_nonpos (one_div_pos.mpr hbk_pos)
            (div_le_div_of_nonneg_right (by linarith) hbk_pos.le) (neg_nonpos.mpr hr0.le))
    exact (integral_mono_ae h_int1 h_int2 h_ae).trans (hC₁ k (by omega))
  have ha_strip : Tendsto (fun n : ℕ ↦ a n ^ r / (n : ℝ)) atTop (𝓝 0) :=
    (hht.tendsto_renewalQuantile_rpow_div_nat_zero hr0 hrα).congr'
      ((eventually_ge_atTop 1).mono fun n hn ↦ by
        have hn0 : n ≠ 0 := by omega
        dsimp only [a]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn0])
  have ha_pot (k : ℕ) (hk : n₀ ≤ k) (n : ℕ) (hkn : k ≤ n) :
      a n / a k ≤ C_pot * ((n : ℝ) / (k : ℝ)) ^ (1 / α + δ) := by
    have hk0 : k ≠ 0 := by omega
    have hn0 : n ≠ 0 := by omega
    simp only [a, hk0, hn0, ↓reduceIte]
    exact h_pot k n (hn₀2.trans hk) hkn
  obtain ⟨C_tail, hC_tail⟩ := lemma_technical_grid_bound hΔ_meas hΔ_nn hn₀2
    ha_pos ha_nn hr0 (add_nonneg (one_div_nonneg.mpr hht.alpha_pos.le) hδ.le) h_exp_lt hC_pot
    ha_strip h_single ha_pot
  let C_fin : ℝ := (Finset.Icc 2 n₀).sup' ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, hn₀2⟩⟩
    (fun n ↦ renewalQuantile μ n ^ r)
  refine ⟨max C_tail C_fin, fun n hn ↦ ?_⟩
  by_cases hn_ge : n₀ ≤ n
  · have hn0 : n ≠ 0 := by omega
    have ha_eq : a n = renewalQuantile μ n := ite_eq_right_iff.mpr fun h ↦ absurd h hn0
    have h_eq_a : (∫ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
        (∫ ω, ((renewalWalk Δ (Int.natAbs ((⌊(n : ℝ) * p.1⌋₊ : ℤ) - ⌊(n : ℝ) * p.2⌋₊)) ω + 1) /
          renewalQuantile μ n) ^ (-r) ∂P)) =
      (∫ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
        (∫ ω, ((renewalWalk Δ (Int.natAbs ((⌊(n : ℝ) * p.1⌋₊ : ℤ) - ⌊(n : ℝ) * p.2⌋₊)) ω + 1) /
          a n) ^ (-r) ∂P)) := by rw [ha_eq]
    rw [h_eq_a]; exact (hC_tail n hn_ge).trans (le_max_left _ _)
  · push Not at hn_ge
    have hb_pos : 0 < renewalQuantile μ n := hht.renewalQuantile_pos hn
    have h_bdd (p : ℝ × ℝ) :
        ∫ ω, ((renewalWalk Δ (Int.natAbs ((⌊(n : ℝ) * p.1⌋₊ : ℤ) - ⌊(n : ℝ) * p.2⌋₊)) ω + 1) /
          renewalQuantile μ n) ^ (-r) ∂P ≤ renewalQuantile μ n ^ r := by
      have h_inv_b : renewalQuantile μ n ^ r = (1 / renewalQuantile μ n) ^ (-r) := by
        rw [one_div, Real.inv_rpow hb_pos.le, ← Real.rpow_neg hb_pos.le, neg_neg]
      have h_ae : (fun ω ↦
          ((renewalWalk Δ (Int.natAbs ((⌊(n : ℝ) * p.1⌋₊ : ℤ) - ⌊(n : ℝ) * p.2⌋₊)) ω + 1) /
            renewalQuantile μ n) ^ (-r)) ≤ᵐ[P] fun _ ↦ renewalQuantile μ n ^ r :=
        (hT_nn _).mono fun ω hT ↦ by
          change ((renewalWalk Δ _ ω + 1) / renewalQuantile μ n) ^ (-r) ≤ renewalQuantile μ n ^ r
          rw [h_inv_b]
          exact Real.rpow_le_rpow_of_nonpos (one_div_pos.mpr hb_pos)
            (div_le_div_of_nonneg_right (by linarith) hb_pos.le) (neg_nonpos.mpr hr0.le)
      have h_int : Integrable (fun ω ↦
          ((renewalWalk Δ (Int.natAbs ((⌊(n : ℝ) * p.1⌋₊ : ℤ) - ⌊(n : ℝ) * p.2⌋₊)) ω + 1) /
            renewalQuantile μ n) ^ (-r)) P :=
        (integrable_const (renewalQuantile μ n ^ r)).mono'
          ((((measurable_renewalWalk hΔ_meas _).add_const 1).div_const _).pow_const
            _).aestronglyMeasurable
          ((hT_nn (Int.natAbs ((⌊(n : ℝ) * p.1⌋₊ : ℤ) - ⌊(n : ℝ) * p.2⌋₊))).and h_ae |>.mono
            fun ω ⟨hT, hle⟩ ↦ by
              rw [Real.norm_of_nonneg (Real.rpow_nonneg (div_nonneg (by linarith) hb_pos.le) _)]
              exact hle)
      calc ∫ ω, ((renewalWalk Δ _ ω + 1) / renewalQuantile μ n) ^ (-r) ∂P
          ≤ ∫ _ : Ω, renewalQuantile μ n ^ r ∂P :=
            integral_mono_ae h_int (integrable_const _) h_ae
        _ = renewalQuantile μ n ^ r := by simp
    have h_meas : Measurable (fun p : ℝ × ℝ ↦
        ∫ ω, ((renewalWalk Δ (Int.natAbs ((⌊(n : ℝ) * p.1⌋₊ : ℤ) - ⌊(n : ℝ) * p.2⌋₊)) ω + 1) /
          renewalQuantile μ n) ^ (-r) ∂P) := by
      let g : ℕ × ℕ → ℝ := fun kl ↦
        ∫ ω, ((renewalWalk Δ (Int.natAbs ((kl.1 : ℤ) - kl.2)) ω + 1) /
          renewalQuantile μ n) ^ (-r) ∂P
      have hfg : (fun p : ℝ × ℝ ↦
          ∫ ω, ((renewalWalk Δ (Int.natAbs ((⌊(n : ℝ) * p.1⌋₊ : ℤ) - ⌊(n : ℝ) * p.2⌋₊)) ω + 1) /
            renewalQuantile μ n) ^ (-r) ∂P) =
          g ∘ fun p : ℝ × ℝ ↦ (⌊(n : ℝ) * p.1⌋₊, ⌊(n : ℝ) * p.2⌋₊) := rfl
      rw [hfg]
      exact (measurable_of_countable g).comp
        ((Nat.measurable_floor.comp (measurable_const.mul measurable_fst)).prodMk
          (Nat.measurable_floor.comp (measurable_const.mul measurable_snd)))
    have hS_fin : volume (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) < ∞ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top
    have h_int_sq : IntegrableOn (fun p : ℝ × ℝ ↦
        ∫ ω, ((renewalWalk Δ (Int.natAbs ((⌊(n : ℝ) * p.1⌋₊ : ℤ) - ⌊(n : ℝ) * p.2⌋₊)) ω + 1) /
          renewalQuantile μ n) ^ (-r) ∂P) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) volume :=
      (integrableOn_const (C := renewalQuantile μ n ^ r) (hs := hS_fin.ne)).mono'
        h_meas.aestronglyMeasurable (ae_of_all _ fun p ↦ by
          rw [Real.norm_of_nonneg (integral_nonneg_of_ae ((hT_nn _).mono fun _ hT ↦
            Real.rpow_nonneg (div_nonneg (by linarith) hb_pos.le) _))]
          exact h_bdd p)
    have h_le_B : ∫ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
        (∫ ω, ((renewalWalk Δ (Int.natAbs ((⌊(n : ℝ) * p.1⌋₊ : ℤ) - ⌊(n : ℝ) * p.2⌋₊)) ω + 1) /
          renewalQuantile μ n) ^ (-r) ∂P) ≤ renewalQuantile μ n ^ r := by
      calc ∫ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, _
          ≤ ∫ _ in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, renewalQuantile μ n ^ r :=
            setIntegral_mono_on h_int_sq (integrableOn_const (hs := hS_fin.ne))
              (measurableSet_Icc.prod measurableSet_Icc) fun p _ ↦ h_bdd p
        _ = renewalQuantile μ n ^ r := by
            rw [setIntegral_const, smul_eq_mul, measureReal_def,
              Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero,
              ENNReal.ofReal_one, mul_one, ENNReal.toReal_one, one_mul]
    exact h_le_B.trans ((Finset.le_sup' (fun k ↦ renewalQuantile μ k ^ r)
      (Finset.mem_Icc.mpr ⟨hn, hn_ge.le⟩)).trans (le_max_right _ _))

/-- Difference-form unit-square grid inverse-moment bound for `|T_{⌊nx⌋} - T_{⌊ny⌋}|`
(`0 < r < α`, `n ≥ 2`). -/
theorem lemma_technical_ii_abs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Δ : ℕ → Ω → ℝ}
    {μ : Measure ℝ} {α : ℝ} {ℓ : ℝ → ℝ}
    (hindep : iIndepFun Δ P) (hΔ_meas : ∀ j, Measurable (Δ j))
    (hlaw : ∀ j, HasLaw (Δ j) μ P) (hht : HasHeavyTail μ α ℓ)
    {r : ℝ} (hr0 : 0 < r) (hrα : r < α) :
    ∃ C : ℝ, ∀ (n : ℕ), 2 ≤ n →
      ∫ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
        (∫ ω, ((|renewalWalk Δ ⌊(n : ℝ) * p.1⌋₊ ω - renewalWalk Δ ⌊(n : ℝ) * p.2⌋₊ ω| + 1) /
          renewalQuantile μ n) ^ (-r) ∂P) ≤ C := by
  have hΔ_nn (j : ℕ) : ∀ᵐ ω ∂P, 0 ≤ Δ j ω := by
    have := (hlaw j).map_eq ▸ hht.measure_Iic_zero
    rw [Measure.map_apply (hΔ_meas j) measurableSet_Iic, measure_eq_zero_iff_ae_notMem] at this
    exact this.mono fun _ hω ↦ (not_le.mp hω).le
  obtain ⟨C, hC⟩ := lemma_technical_ii hindep hΔ_meas hlaw hht hr0 hrα
  refine ⟨C, fun n hn ↦ ?_⟩
  have h_eq (p : ℝ × ℝ) :
      ∫ ω, ((|renewalWalk Δ ⌊(n : ℝ) * p.1⌋₊ ω - renewalWalk Δ ⌊(n : ℝ) * p.2⌋₊ ω| + 1) /
        renewalQuantile μ n) ^ (-r) ∂P =
      ∫ ω, ((renewalWalk Δ (Int.natAbs ((⌊(n : ℝ) * p.1⌋₊ : ℤ) - ⌊(n : ℝ) * p.2⌋₊)) ω + 1) /
        renewalQuantile μ n) ^ (-r) ∂P := by
    let g : ℝ → ℝ := fun x ↦ ((x + 1) / renewalQuantile μ n) ^ (-r)
    have hg : Measurable g := ((measurable_id.add_const 1).div_const _).pow_const _
    have hid := (identDistrib_abs_renewalWalk_sub hindep hΔ_meas hlaw hΔ_nn
      ⌊(n : ℝ) * p.1⌋₊ ⌊(n : ℝ) * p.2⌋₊).comp hg
    simpa [Function.comp_apply, g] using hid.integral_eq
  calc ∫ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
        (∫ ω, ((|renewalWalk Δ ⌊(n : ℝ) * p.1⌋₊ ω - renewalWalk Δ ⌊(n : ℝ) * p.2⌋₊ ω| + 1) /
          renewalQuantile μ n) ^ (-r) ∂P)
      = ∫ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
          (∫ ω, ((renewalWalk Δ (Int.natAbs ((⌊(n : ℝ) * p.1⌋₊ : ℤ) -
            ⌊(n : ℝ) * p.2⌋₊)) ω + 1) /
            renewalQuantile μ n) ^ (-r) ∂P) := setIntegral_congr_fun
          (measurableSet_Icc.prod measurableSet_Icc) fun p _ ↦ h_eq p
    _ ≤ C := hC n hn

/-- Uniform unit-square grid inverse-moment bound at `α = 1` (`0 < r < 1`): for all sufficiently
large `n ≥ n₀` (where `b_n > 1` and `ℓ*(b_n) > 0`),
`sup_{n ≥ n₀} ∫_{[0,1]^2} 𝔼[((T_{|⌊nx⌋ - ⌊ny⌋|} + 1)/b_n * (ℓ(b_n)/ℓ*(b_n)))^{-r}] dx dy < ∞`. -/
theorem lemma_technical_iv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Δ : ℕ → Ω → ℝ}
    {μ : Measure ℝ} {ℓ : ℝ → ℝ}
    (hindep : iIndepFun Δ P) (hΔ_meas : ∀ j, Measurable (Δ j))
    (hlaw : ∀ j, HasLaw (Δ j) μ P) (hht : HasHeavyTail μ 1 ℓ)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ (∀ (n : ℕ), n₀ ≤ n → 1 < renewalQuantile μ n ∧ 0 < ℓ (renewalQuantile μ n) ∧
        0 < logSlowVar ℓ (renewalQuantile μ n)) ∧
      ∃ C : ℝ, ∀ (n : ℕ), n₀ ≤ n →
        ∫ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
          (∫ ω, ((renewalWalk Δ (Int.natAbs ((⌊(n : ℝ) * p.1⌋₊ : ℤ) - ⌊(n : ℝ) * p.2⌋₊)) ω + 1) /
            renewalQuantile μ n *
            (ℓ (renewalQuantile μ n) / logSlowVar ℓ (renewalQuantile μ n))) ^ (-r) ∂P) ≤ C := by
  have := hindep.isProbabilityMeasure
  have := hht.isProbabilityMeasure
  have hΔ_nn (j : ℕ) : ∀ᵐ ω ∂P, 0 ≤ Δ j ω := by
    have := (hlaw j).map_eq ▸ hht.measure_Iic_zero
    rw [Measure.map_apply (hΔ_meas j) measurableSet_Iic, measure_eq_zero_iff_ae_notMem] at this
    exact this.mono fun _ hω ↦ (not_le.mp hω).le
  have hT_nn (k : ℕ) : ∀ᵐ ω ∂P, 0 ≤ renewalWalk Δ k ω := by
    have hall := (ae_ball_iff (Finset.countable_toSet (Finset.range k))).mpr fun j _ ↦ hΔ_nn j
    exact hall.mono fun ω hω ↦ by rw [renewalWalk_def]; exact Finset.sum_nonneg fun j hj ↦ hω j hj
  obtain ⟨n₁, _, hn₁, C_iii, hC_iii⟩ := lemma_technical_iii hindep hΔ_meas hlaw hht
  let δ : ℝ := (1 - r) / (6 * r)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hr1) (by positivity)
  have h_rq_lt : r * (1 + 3 * δ) < 1 := by
    dsimp only [δ]
    have h1 : r * (1 + 3 * ((1 - r) / (6 * r))) = (1 + r) / 2 := by field_simp [hr0.ne']; ring
    rw [h1]; linarith
  obtain ⟨C_b, hC_b, h_pot_b⟩ := hht.exists_potter_bound_renewalQuantile hδ
  obtain ⟨C_b1, hC_b1, h_pot_b1⟩ := hht.exists_potter_bound_renewalQuantile (δ := 1) zero_lt_one
  obtain ⟨C_l, hC_l, n₃, hn₃2, h_pot_l⟩ := hht.exists_potter_bound_logSlowVar_renewalQuantile hδ
  have hL := hht.isSlowlyVarying_tailFactor; have hmeas := measurable_tailFactor μ 1
  obtain ⟨T_p, _, _, hpot_L⟩ :=
    hL.exists_potter_bound hmeas (by norm_num : (1 : ℝ) < 2) (half_pos hδ)
  have hb_top := hht.tendsto_renewalQuantile_atTop
  obtain ⟨n₄, hn₄⟩ := eventually_atTop.mp (hb_top.eventually (eventually_ge_atTop T_p))
  let n₀ : ℕ := max n₁ (max n₃ n₄)
  have hn₀2 : 2 ≤ n₀ := (hn₃2.trans (le_max_left _ _)).trans (le_max_right _ _)
  let a : ℕ → ℝ := fun n ↦
    if n < n₀ then 0 else renewalQuantile μ n *
      (logSlowVar ℓ (renewalQuantile μ n) / ℓ (renewalQuantile μ n))
  have ha_pos (n : ℕ) (hn : n₀ ≤ n) : 0 < a n := by
    simp only [a, not_lt.mpr hn, ↓reduceIte]
    obtain ⟨hbn1, hℓ_pos, hls_pos⟩ := hn₁ n ((le_max_left _ _).trans hn)
    exact mul_pos (zero_lt_one.trans hbn1) (div_pos hls_pos hℓ_pos)
  have ha_nn (n : ℕ) : 0 ≤ a n := by
    by_cases hn : n < n₀
    · simp [a, hn]
    · exact (ha_pos n (not_lt.mp hn)).le
  have h_a_strip : Tendsto (fun n : ℕ ↦ a n ^ r / (n : ℝ)) atTop (𝓝 0) := by
    let r' : ℝ := (1 + r) / 2
    have hr'0 : 0 < r' := by dsimp only [r']; linarith
    have hr'_lt : r' < 1 := by dsimp only [r']; linarith
    let eps : ℝ := (1 - r) / (4 * r)
    have heps_pos : 0 < eps := div_pos (sub_pos.mpr hr1) (by positivity)
    have h_l_eps : Tendsto (fun n : ℕ ↦
        (logSlowVar ℓ (renewalQuantile μ n) / renewalQuantile μ n ^ eps)) atTop (𝓝 0) := by
      obtain ⟨C_le, hC_le, k_le, hk_le2, hpot_le⟩ :=
        hht.exists_potter_bound_logSlowVar_renewalQuantile (δ := eps / 4) (by positivity)
      let k_base : ℕ := max n₁ k_le
      have hk_b1 : n₁ ≤ k_base := le_max_left _ _
      have hk_ble : k_le ≤ k_base := le_max_right _ _
      have hk_pos_r : (0 : ℝ) < k_base := by
        exact_mod_cast (zero_lt_two.trans_le (hk_le2.trans hk_ble))
      obtain ⟨_, _, hls_k_pos⟩ := hn₁ k_base hk_b1
      have h_nb2 : Tendsto (fun n : ℕ ↦ (n : ℝ) / (renewalQuantile μ n) ^ 2) atTop (𝓝 0) := by
        have hq := hht.tendsto_natCast_mul_rpow_neg_mul_ell_renewalQuantile
        have hL_inc : Tendsto (fun x : ℝ ↦ x * tailFactor μ 1 x) atTop atTop :=
          (hL.tendsto_rpow_mul_atTop hmeas zero_lt_one).congr'
            ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦ by
              dsimp only; rw [Real.rpow_one, mul_comm])
        have hdom := hq.mul ((tendsto_inv_atTop_zero.comp hL_inc).comp hb_top)
        rw [mul_zero] at hdom
        refine hdom.congr' ((eventually_ge_atTop n₁).mono fun n hn ↦ ?_)
        obtain ⟨hbn1, hℓ_pos, _⟩ := hn₁ n hn
        simp only [Function.comp_apply]
        rw [← hht.eq_tailFactor_of_one_le hbn1.le, Real.rpow_neg_one]
        field_simp [(zero_lt_one.trans hbn1).ne', hℓ_pos.ne']
      let K_c : ℝ := C_le * logSlowVar ℓ (renewalQuantile μ k_base) / (k_base : ℝ) ^ (eps / 4)
      have h_upper : Tendsto (fun n : ℕ ↦
          K_c * renewalQuantile μ n ^ (-(eps / 2))) atTop (𝓝 0) := by
        simpa [mul_zero] using (tendsto_const_nhds (x := K_c)).mul
          ((tendsto_rpow_neg_atTop (half_pos heps_pos)).comp hb_top)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper ?_ ?_
      · filter_upwards [eventually_ge_atTop n₁] with n hn
        obtain ⟨hbn1, _, hls_pos⟩ := hn₁ n hn
        exact div_nonneg hls_pos.le (Real.rpow_nonneg (zero_lt_one.trans hbn1).le _)
      · filter_upwards [eventually_ge_atTop k_base,
          h_nb2.eventually (gt_mem_nhds one_pos)] with n hn hnb2
        have hn_n₁ : n₁ ≤ n := hk_b1.trans hn
        obtain ⟨hbn1, _, _⟩ := hn₁ n hn_n₁
        have hbn_pos : 0 < renewalQuantile μ n := zero_lt_one.trans hbn1
        have hp_n := hpot_le k_base n hk_ble hn
        have hls_le : logSlowVar ℓ (renewalQuantile μ n) ≤ K_c * (n : ℝ) ^ (eps / 4) := by
          have h1 := (div_le_iff₀ hls_k_pos).mp hp_n
          rw [Real.div_rpow (Nat.cast_nonneg n) hk_pos_r.le] at h1
          dsimp only [K_c]; linarith [show C_le * ((n : ℝ) ^ (eps / 4) /
              (k_base : ℝ) ^ (eps / 4)) * logSlowVar ℓ (renewalQuantile μ k_base) =
            (C_le * logSlowVar ℓ (renewalQuantile μ k_base) / (k_base : ℝ) ^ (eps / 4)) *
              (n : ℝ) ^ (eps / 4) by ring]
        have hn_le_b2 : (n : ℝ) ≤ renewalQuantile μ n ^ (2 : ℝ) := by
          rw [Real.rpow_two]; exact ((div_lt_one (sq_pos_of_pos hbn_pos)).mp hnb2).le
        have hpow_le : (n : ℝ) ^ (eps / 4) ≤ renewalQuantile μ n ^ (eps / 2) := by
          calc (n : ℝ) ^ (eps / 4)
              ≤ (renewalQuantile μ n ^ (2 : ℝ)) ^ (eps / 4) :=
                Real.rpow_le_rpow (Nat.cast_nonneg n) hn_le_b2 (by positivity)
            _ = renewalQuantile μ n ^ (eps / 2) := by
                rw [← Real.rpow_mul hbn_pos.le, show (2 : ℝ) * (eps / 4) = eps / 2 by ring]
        calc logSlowVar ℓ (renewalQuantile μ n) / renewalQuantile μ n ^ eps
            ≤ (K_c * renewalQuantile μ n ^ (eps / 2)) / renewalQuantile μ n ^ eps := by
              refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hbn_pos.le _)
              exact hls_le.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))
          _ = K_c * (renewalQuantile μ n ^ (eps / 2) / renewalQuantile μ n ^ eps) :=
              mul_div_assoc _ _ _
          _ = K_c * renewalQuantile μ n ^ (-(eps / 2)) := by
              rw [← Real.rpow_sub hbn_pos, show eps / 2 - eps = -(eps / 2) by ring]
    have h_ell_eps : Tendsto (fun n : ℕ ↦
        (renewalQuantile μ n ^ eps * ℓ (renewalQuantile μ n))⁻¹) atTop (𝓝 0) := by
      have h_top : Tendsto (fun x : ℝ ↦ x ^ eps * tailFactor μ 1 x) atTop atTop :=
        hL.tendsto_rpow_mul_atTop hmeas heps_pos
      refine (tendsto_inv_atTop_zero.comp (h_top.comp hb_top)).congr' ?_
      filter_upwards [eventually_ge_atTop n₀] with n hn
      obtain ⟨hbn1, _, _⟩ := hn₁ n ((le_max_left _ _).trans hn)
      simp only [Function.comp_apply]
      rw [← hht.eq_tailFactor_of_one_le hbn1.le]
    have h_ratio_eps : Tendsto (fun n : ℕ ↦
        ((logSlowVar ℓ (renewalQuantile μ n) / ℓ (renewalQuantile μ n)) /
          renewalQuantile μ n ^ (2 * eps)) ^ r) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦
          (logSlowVar ℓ (renewalQuantile μ n) / renewalQuantile μ n ^ eps) *
            (renewalQuantile μ n ^ eps * ℓ (renewalQuantile μ n))⁻¹) atTop (𝓝 0) := by
        simpa [mul_zero] using h_l_eps.mul h_ell_eps
      have h1 : Tendsto (fun n : ℕ ↦
          ((logSlowVar ℓ (renewalQuantile μ n) / renewalQuantile μ n ^ eps) *
            (renewalQuantile μ n ^ eps * ℓ (renewalQuantile μ n))⁻¹) ^ r) atTop (𝓝 0) := by
        simpa [Real.zero_rpow hr0.ne'] using h0.rpow_const (Or.inr hr0.le)
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop n₀] with n hn
      obtain ⟨hbn1, hℓ_pos, _⟩ := hn₁ n ((le_max_left _ _).trans hn)
      have hbn_pos : 0 < renewalQuantile μ n := zero_lt_one.trans hbn1
      congr 1
      rw [show (2 * eps : ℝ) = eps + eps by ring, Real.rpow_add hbn_pos]
      field_simp [(Real.rpow_pos_of_pos hbn_pos eps).ne', hℓ_pos.ne']
    have h_dom : Tendsto (fun n : ℕ ↦
        (renewalQuantile μ n ^ r' / (n : ℝ)) *
          ((logSlowVar ℓ (renewalQuantile μ n) / ℓ (renewalQuantile μ n)) /
            renewalQuantile μ n ^ (2 * eps)) ^ r) atTop (𝓝 0) := by
      simpa [mul_zero] using
        (hht.tendsto_renewalQuantile_rpow_div_nat_zero hr'0 hr'_lt).mul h_ratio_eps
    refine h_dom.congr' ?_
    filter_upwards [eventually_ge_atTop n₀] with n hn
    obtain ⟨hbn1, hℓ_pos, hls_pos⟩ := hn₁ n ((le_max_left _ _).trans hn)
    have hbn_pos : 0 < renewalQuantile μ n := zero_lt_one.trans hbn1
    simp only [a, not_lt.mpr hn, ↓reduceIte]
    rw [Real.mul_rpow hbn_pos.le (div_nonneg hls_pos.le hℓ_pos.le),
      Real.div_rpow (div_nonneg hls_pos.le hℓ_pos.le) (Real.rpow_nonneg hbn_pos.le _),
      ← Real.rpow_mul hbn_pos.le]
    have h_exp_eq : r' - 2 * eps * r = r := by dsimp only [r', eps]; field_simp [hr0.ne']; ring
    have h_pow_eq : renewalQuantile μ n ^ r' / renewalQuantile μ n ^ (2 * eps * r) =
        renewalQuantile μ n ^ r := by
      rw [← Real.rpow_sub hbn_pos, h_exp_eq]
    calc (renewalQuantile μ n ^ r' / (n : ℝ)) *
          ((logSlowVar ℓ (renewalQuantile μ n) / ℓ (renewalQuantile μ n)) ^ r /
            renewalQuantile μ n ^ (2 * eps * r))
        = (renewalQuantile μ n ^ r' / renewalQuantile μ n ^ (2 * eps * r)) *
            (logSlowVar ℓ (renewalQuantile μ n) / ℓ (renewalQuantile μ n)) ^ r / (n : ℝ) := by
          ring
      _ = (renewalQuantile μ n ^ r *
            (logSlowVar ℓ (renewalQuantile μ n) / ℓ (renewalQuantile μ n)) ^ r) / (n : ℝ) := by
          rw [h_pow_eq]
  have h_single (k : ℕ) (hk : n₀ ≤ k) :
      ∫ ω, ((renewalWalk Δ k ω + 1) / a k) ^ (-r) ∂P ≤ 1 + C_iii := by
    have hk_n₁ : n₁ ≤ k := (le_max_left _ _).trans hk
    obtain ⟨hbk1, hℓ_pos, hls_pos⟩ := hn₁ k hk_n₁
    have hak_pos : 0 < a k := ha_pos k hk
    have h_inv_ak_r : a k ^ r = (1 / a k) ^ (-r) := by
      rw [one_div, Real.inv_rpow hak_pos.le, ← Real.rpow_neg hak_pos.le, neg_neg]
    have h_inv_ak_2 : a k ^ (2 : ℝ) = (1 / a k) ^ (-2 : ℝ) := by
      rw [one_div, Real.inv_rpow hak_pos.le, ← Real.rpow_neg hak_pos.le, neg_neg]
    have h_eq_k : a k = renewalQuantile μ k *
        (logSlowVar ℓ (renewalQuantile μ k) / ℓ (renewalQuantile μ k)) := by
      simp [a, not_lt.mpr hk]
    have h_rewrite (ω : Ω) : (renewalWalk Δ k ω + 1) / a k =
        (renewalWalk Δ k ω + 1) / renewalQuantile μ k *
          (ℓ (renewalQuantile μ k) / logSlowVar ℓ (renewalQuantile μ k)) := by
      rw [h_eq_k]; field_simp [hak_pos.ne', (zero_lt_one.trans hbk1).ne', hℓ_pos.ne', hls_pos.ne']
    have h_ae : (fun ω ↦ ((renewalWalk Δ k ω + 1) / a k) ^ (-r)) ≤ᵐ[P]
        fun ω ↦ 1 + ((renewalWalk Δ k ω + 1) / renewalQuantile μ k *
          (ℓ (renewalQuantile μ k) / logSlowVar ℓ (renewalQuantile μ k))) ^ (-2 : ℝ) :=
      (hT_nn k).mono fun ω hT ↦ by
        change ((renewalWalk Δ k ω + 1) / a k) ^ (-r) ≤
          1 + ((renewalWalk Δ k ω + 1) / renewalQuantile μ k *
            (ℓ (renewalQuantile μ k) / logSlowVar ℓ (renewalQuantile μ k))) ^ (-2 : ℝ)
        rw [h_rewrite ω]
        let u := (renewalWalk Δ k ω + 1) / renewalQuantile μ k *
          (ℓ (renewalQuantile μ k) / logSlowVar ℓ (renewalQuantile μ k))
        have hu_pos : 0 < u := mul_pos (div_pos (by linarith) (zero_lt_one.trans hbk1))
          (div_pos hℓ_pos hls_pos)
        let v := u⁻¹
        have hv_pos : 0 < v := inv_pos.mpr hu_pos
        rw [Real.rpow_neg hu_pos.le, ← Real.inv_rpow hu_pos.le,
          Real.rpow_neg hu_pos.le, ← Real.inv_rpow hu_pos.le]
        change v ^ r ≤ 1 + v ^ (2 : ℝ)
        rcases le_or_gt v 1 with hv1 | hv1
        · linarith [Real.rpow_le_one hv_pos.le hv1 hr0.le, Real.rpow_nonneg hv_pos.le (2 : ℝ)]
        · linarith [Real.rpow_le_rpow_of_exponent_le hv1.le (by linarith : r ≤ 2)]
    have h_int1 : Integrable (fun ω ↦ ((renewalWalk Δ k ω + 1) / a k) ^ (-r)) P :=
      (integrable_const (a k ^ r)).mono'
        ((((measurable_renewalWalk hΔ_meas k).add_const 1).div_const _).pow_const
          _).aestronglyMeasurable
        ((hT_nn k).mono fun ω hT ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (div_nonneg (by linarith) hak_pos.le) _),
            h_inv_ak_r]
          exact Real.rpow_le_rpow_of_nonpos (one_div_pos.mpr hak_pos)
            (div_le_div_of_nonneg_right (by linarith) hak_pos.le) (neg_nonpos.mpr hr0.le))
    have h_top : Integrable (fun ω ↦ ((renewalWalk Δ k ω + 1) / renewalQuantile μ k *
        (ℓ (renewalQuantile μ k) / logSlowVar ℓ (renewalQuantile μ k))) ^ (-2 : ℝ)) P :=
      (integrable_const (a k ^ (2 : ℝ))).mono'
        (((((measurable_renewalWalk hΔ_meas k).add_const 1).div_const _).mul_const _).pow_const
          _).aestronglyMeasurable
        ((hT_nn k).mono fun ω hT ↦ by
          rw [← h_rewrite ω,
            Real.norm_of_nonneg (Real.rpow_nonneg (div_nonneg (by linarith) hak_pos.le) _),
            h_inv_ak_2]
          exact Real.rpow_le_rpow_of_nonpos (one_div_pos.mpr hak_pos)
            (div_le_div_of_nonneg_right (by linarith) hak_pos.le) (by norm_num))
    have h_int2 : Integrable (fun ω ↦ 1 + ((renewalWalk Δ k ω + 1) / renewalQuantile μ k *
        (ℓ (renewalQuantile μ k) / logSlowVar ℓ (renewalQuantile μ k))) ^ (-2 : ℝ)) P :=
      (integrable_const 1).add h_top
    calc ∫ ω, ((renewalWalk Δ k ω + 1) / a k) ^ (-r) ∂P
        ≤ ∫ ω, (1 + ((renewalWalk Δ k ω + 1) / renewalQuantile μ k *
            (ℓ (renewalQuantile μ k) / logSlowVar ℓ (renewalQuantile μ k))) ^ (-2 : ℝ)) ∂P :=
          integral_mono_ae h_int1 h_int2 h_ae
      _ = 1 + ∫ ω, ((renewalWalk Δ k ω + 1) / renewalQuantile μ k *
            (ℓ (renewalQuantile μ k) / logSlowVar ℓ (renewalQuantile μ k))) ^ (-2 : ℝ) ∂P := by
          rw [integral_add (integrable_const 1) h_top,
            integral_const, probReal_univ, smul_eq_mul, one_mul]
      _ ≤ 1 + C_iii := add_le_add_right (hC_iii k hk_n₁) 1
  let C_ell : ℝ := 2 * C_b1 ^ (δ / 2)
  have hC_ell : 0 < C_ell := mul_pos zero_lt_two (Real.rpow_pos_of_pos hC_b1 _)
  have h_pot_a (k : ℕ) (hk : n₀ ≤ k) (n : ℕ) (hkn : k ≤ n) :
      a n / a k ≤ (C_b * C_l * C_ell) * ((n : ℝ) / (k : ℝ)) ^ (1 + 3 * δ) := by
    have hn_ge : n₀ ≤ n := hk.trans hkn
    have hk_n₁ : n₁ ≤ k := (le_max_left _ _).trans hk
    have hk_n₃ : n₃ ≤ k := ((le_max_left _ _).trans (le_max_right _ _)).trans hk
    have hk_n₄ : n₄ ≤ k := ((le_max_right _ _).trans (le_max_right _ _)).trans hk
    have hk2 : 2 ≤ k := hn₀2.trans hk
    obtain ⟨hbk1, hℓk_pos, hlsk_pos⟩ := hn₁ k hk_n₁
    obtain ⟨hbn1, hℓn_pos, hlsn_pos⟩ := hn₁ n ((le_max_left _ _).trans hn_ge)
    have hbk_pos : 0 < renewalQuantile μ k := zero_lt_one.trans hbk1
    have hbn_pos : 0 < renewalQuantile μ n := zero_lt_one.trans hbn1
    have h1 := h_pot_b k n hk2 hkn
    rw [div_one] at h1
    have h2 := h_pot_l k n hk_n₃ hkn
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have h_ell_bd : ℓ (renewalQuantile μ k) / ℓ (renewalQuantile μ n) ≤
        C_ell * ((n : ℝ) / (k : ℝ)) ^ δ := by
      have hpot := hpot_L (renewalQuantile μ n) (hn₄ n (hk_n₄.trans hkn))
        (renewalQuantile μ k) (hn₄ k hk_n₄)
      have hmono_b : renewalQuantile μ k ≤ renewalQuantile μ n :=
        hht.monotoneOn_renewalQuantile (by exact_mod_cast (by omega : 1 ≤ k))
          (by exact_mod_cast (by omega : 1 ≤ n)) hkn
      have hle1 : renewalQuantile μ k / renewalQuantile μ n ≤ 1 :=
        (div_le_one hbn_pos).mpr hmono_b
      have hmax : max ((renewalQuantile μ k / renewalQuantile μ n) ^ (δ / 2))
          ((renewalQuantile μ k / renewalQuantile μ n) ^ (-(δ / 2))) =
          (renewalQuantile μ n / renewalQuantile μ k) ^ (δ / 2) := by
        have h_le : (renewalQuantile μ k / renewalQuantile μ n) ^ (δ / 2) ≤
            (renewalQuantile μ k / renewalQuantile μ n) ^ (-(δ / 2)) := by
          have h_r1 := Real.rpow_le_one (div_nonneg hbk_pos.le hbn_pos.le) hle1 (half_pos hδ).le
          have h_r2 : 1 ≤ (renewalQuantile μ k / renewalQuantile μ n) ^ (-(δ / 2)) := by
            rw [Real.rpow_neg (div_nonneg hbk_pos.le hbn_pos.le),
              ← Real.inv_rpow (div_nonneg hbk_pos.le hbn_pos.le), inv_div]
            exact Real.one_le_rpow ((one_le_div hbk_pos).mpr hmono_b) (half_pos hδ).le
          exact h_r1.trans h_r2
        rw [max_eq_right h_le, Real.rpow_neg (div_nonneg hbk_pos.le hbn_pos.le),
          ← Real.inv_rpow (div_nonneg hbk_pos.le hbn_pos.le), inv_div]
      rw [hmax, ← hht.eq_tailFactor_of_one_le hbk1.le,
        ← hht.eq_tailFactor_of_one_le hbn1.le] at hpot
      have hb1_bd := h_pot_b1 k n hk2 hkn
      rw [show (1 : ℝ) / 1 + 1 = 2 by norm_num] at hb1_bd
      have hrpow_b : (renewalQuantile μ n / renewalQuantile μ k) ^ (δ / 2) ≤
          C_b1 ^ (δ / 2) * ((n : ℝ) / k) ^ δ := by
        calc (renewalQuantile μ n / renewalQuantile μ k) ^ (δ / 2)
            ≤ (C_b1 * ((n : ℝ) / k) ^ (2 : ℝ)) ^ (δ / 2) :=
              Real.rpow_le_rpow (div_nonneg hbn_pos.le hbk_pos.le) hb1_bd (half_pos hδ).le
          _ = C_b1 ^ (δ / 2) * (((n : ℝ) / k) ^ (2 : ℝ)) ^ (δ / 2) :=
              Real.mul_rpow hC_b1.le (Real.rpow_nonneg (div_pos hn_pos hk_pos).le _)
          _ = C_b1 ^ (δ / 2) * ((n : ℝ) / k) ^ δ := by
              rw [← Real.rpow_mul (div_pos hn_pos hk_pos).le, show (2 : ℝ) * (δ / 2) = δ by ring]
      calc ℓ (renewalQuantile μ k) / ℓ (renewalQuantile μ n)
          ≤ 2 * (renewalQuantile μ n / renewalQuantile μ k) ^ (δ / 2) := hpot
        _ ≤ 2 * (C_b1 ^ (δ / 2) * ((n : ℝ) / k) ^ δ) :=
            mul_le_mul_of_nonneg_left hrpow_b zero_le_two
        _ = C_ell * ((n : ℝ) / k) ^ δ := by dsimp only [C_ell]; ring
    have h_eq : a n / a k =
        (renewalQuantile μ n / renewalQuantile μ k) *
          (logSlowVar ℓ (renewalQuantile μ n) / logSlowVar ℓ (renewalQuantile μ k)) *
          (ℓ (renewalQuantile μ k) / ℓ (renewalQuantile μ n)) := by
      simp only [a, not_lt.mpr hk, not_lt.mpr hn_ge, ↓reduceIte]
      field_simp [hbk_pos.ne', hℓk_pos.ne', hlsk_pos.ne', hℓn_pos.ne']
    rw [h_eq]
    have h12 : (renewalQuantile μ n / renewalQuantile μ k) *
        (logSlowVar ℓ (renewalQuantile μ n) / logSlowVar ℓ (renewalQuantile μ k)) ≤
        (C_b * ((n : ℝ) / k) ^ (1 + δ)) * (C_l * ((n : ℝ) / k) ^ δ) :=
      mul_le_mul h1 h2 (div_nonneg hlsn_pos.le hlsk_pos.le)
        (mul_nonneg hC_b.le (Real.rpow_nonneg (div_pos hn_pos hk_pos).le _))
    have h123 : (renewalQuantile μ n / renewalQuantile μ k) *
          (logSlowVar ℓ (renewalQuantile μ n) / logSlowVar ℓ (renewalQuantile μ k)) *
          (ℓ (renewalQuantile μ k) / ℓ (renewalQuantile μ n)) ≤
        ((C_b * ((n : ℝ) / k) ^ (1 + δ)) * (C_l * ((n : ℝ) / k) ^ δ)) *
          (C_ell * ((n : ℝ) / k) ^ δ) :=
      mul_le_mul h12 h_ell_bd (div_nonneg hℓk_pos.le hℓn_pos.le)
        (mul_nonneg (mul_nonneg hC_b.le (Real.rpow_nonneg (div_pos hn_pos hk_pos).le _))
          (mul_nonneg hC_l.le (Real.rpow_nonneg (div_pos hn_pos hk_pos).le _)))
    refine h123.trans_eq ?_
    have hnkr : 0 < (n : ℝ) / k := div_pos hn_pos hk_pos
    calc ((C_b * ((n : ℝ) / k) ^ (1 + δ)) * (C_l * ((n : ℝ) / k) ^ δ)) *
          (C_ell * ((n : ℝ) / k) ^ δ)
        = (C_b * C_l * C_ell) *
            (((n : ℝ) / k) ^ (1 + δ) * ((n : ℝ) / k) ^ δ * ((n : ℝ) / k) ^ δ) := by ring
      _ = (C_b * C_l * C_ell) * ((n : ℝ) / k) ^ (1 + 3 * δ) := by
          rw [← Real.rpow_add hnkr, ← Real.rpow_add hnkr]; congr 2; ring
  obtain ⟨C, hC⟩ := lemma_technical_grid_bound hΔ_meas hΔ_nn hn₀2 ha_pos ha_nn hr0
    (by positivity) h_rq_lt (mul_pos (mul_pos hC_b hC_l) hC_ell) h_a_strip h_single h_pot_a
  refine ⟨n₀, ⟨by omega, fun n hn ↦ hn₁ n ((le_max_left _ _).trans hn), C, fun n hn ↦ ?_⟩⟩
  have h_congr :
      (∫ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
        (∫ ω, ((renewalWalk Δ (Int.natAbs ((⌊(n : ℝ) * p.1⌋₊ : ℤ) - ⌊(n : ℝ) * p.2⌋₊)) ω + 1) /
          renewalQuantile μ n *
          (ℓ (renewalQuantile μ n) / logSlowVar ℓ (renewalQuantile μ n))) ^ (-r) ∂P)) =
      (∫ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
        (∫ ω, ((renewalWalk Δ (Int.natAbs ((⌊(n : ℝ) * p.1⌋₊ : ℤ) - ⌊(n : ℝ) * p.2⌋₊)) ω + 1) /
          a n) ^ (-r) ∂P)) := by
    refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun p _ ↦ ?_
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    obtain ⟨hbn1, hℓ_pos, hls_pos⟩ := hn₁ n ((le_max_left _ _).trans hn)
    have h_eq_n : a n = renewalQuantile μ n *
        (logSlowVar ℓ (renewalQuantile μ n) / ℓ (renewalQuantile μ n)) := by
      simp [a, not_lt.mpr hn]
    change (((renewalWalk Δ _ ω + 1) / renewalQuantile μ n) *
        (ℓ (renewalQuantile μ n) / logSlowVar ℓ (renewalQuantile μ n))) ^ (-r) =
      ((renewalWalk Δ _ ω + 1) / a n) ^ (-r)
    congr 1; rw [h_eq_n]
    field_simp [(zero_lt_one.trans hbn1).ne', hℓ_pos.ne', hls_pos.ne']
  rw [h_congr]; exact hC n hn

/-- Difference-form unit-square grid inverse-moment bound at `α = 1` for `|T_{⌊nx⌋} - T_{⌊ny⌋}|`. -/
theorem lemma_technical_iv_abs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Δ : ℕ → Ω → ℝ}
    {μ : Measure ℝ} {ℓ : ℝ → ℝ}
    (hindep : iIndepFun Δ P) (hΔ_meas : ∀ j, Measurable (Δ j))
    (hlaw : ∀ j, HasLaw (Δ j) μ P) (hht : HasHeavyTail μ 1 ℓ)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ (∀ (n : ℕ), n₀ ≤ n → 1 < renewalQuantile μ n ∧ 0 < ℓ (renewalQuantile μ n) ∧
        0 < logSlowVar ℓ (renewalQuantile μ n)) ∧
      ∃ C : ℝ, ∀ (n : ℕ), n₀ ≤ n →
        ∫ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
          (∫ ω, ((|renewalWalk Δ ⌊(n : ℝ) * p.1⌋₊ ω - renewalWalk Δ ⌊(n : ℝ) * p.2⌋₊ ω| + 1) /
            renewalQuantile μ n *
            (ℓ (renewalQuantile μ n) / logSlowVar ℓ (renewalQuantile μ n))) ^ (-r) ∂P) ≤ C := by
  have hΔ_nn (j : ℕ) : ∀ᵐ ω ∂P, 0 ≤ Δ j ω := by
    have := (hlaw j).map_eq ▸ hht.measure_Iic_zero
    rw [Measure.map_apply (hΔ_meas j) measurableSet_Iic, measure_eq_zero_iff_ae_notMem] at this
    exact this.mono fun _ hω ↦ (not_le.mp hω).le
  obtain ⟨n₀, hn₀1, hbn₀, C, hC⟩ := lemma_technical_iv hindep hΔ_meas hlaw hht hr0 hr1
  refine ⟨n₀, hn₀1, hbn₀, C, fun n hn ↦ ?_⟩
  have h_eq (p : ℝ × ℝ) :
      ∫ ω, ((|renewalWalk Δ ⌊(n : ℝ) * p.1⌋₊ ω - renewalWalk Δ ⌊(n : ℝ) * p.2⌋₊ ω| + 1) /
        renewalQuantile μ n *
        (ℓ (renewalQuantile μ n) / logSlowVar ℓ (renewalQuantile μ n))) ^ (-r) ∂P =
      ∫ ω, ((renewalWalk Δ (Int.natAbs ((⌊(n : ℝ) * p.1⌋₊ : ℤ) - ⌊(n : ℝ) * p.2⌋₊)) ω + 1) /
        renewalQuantile μ n *
        (ℓ (renewalQuantile μ n) / logSlowVar ℓ (renewalQuantile μ n))) ^ (-r) ∂P := by
    let g : ℝ → ℝ := fun x ↦ ((x + 1) / renewalQuantile μ n *
      (ℓ (renewalQuantile μ n) / logSlowVar ℓ (renewalQuantile μ n))) ^ (-r)
    have hg : Measurable g := (((measurable_id.add_const 1).div_const _).mul_const _).pow_const _
    have hid := (identDistrib_abs_renewalWalk_sub hindep hΔ_meas hlaw hΔ_nn
      ⌊(n : ℝ) * p.1⌋₊ ⌊(n : ℝ) * p.2⌋₊).comp hg
    simpa [Function.comp_apply, g] using hid.integral_eq
  calc ∫ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
        (∫ ω, ((|renewalWalk Δ ⌊(n : ℝ) * p.1⌋₊ ω - renewalWalk Δ ⌊(n : ℝ) * p.2⌋₊ ω| + 1) /
          renewalQuantile μ n *
          (ℓ (renewalQuantile μ n) / logSlowVar ℓ (renewalQuantile μ n))) ^ (-r) ∂P)
      = ∫ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
          (∫ ω, ((renewalWalk Δ (Int.natAbs ((⌊(n : ℝ) * p.1⌋₊ : ℤ) -
            ⌊(n : ℝ) * p.2⌋₊)) ω + 1) /
            renewalQuantile μ n *
            (ℓ (renewalQuantile μ n) / logSlowVar ℓ (renewalQuantile μ n))) ^ (-r) ∂P) :=
          setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun p _ ↦ h_eq p
    _ ≤ C := hC n hn

end GridBounds

end Papers.arxiv_2409_09498

end
