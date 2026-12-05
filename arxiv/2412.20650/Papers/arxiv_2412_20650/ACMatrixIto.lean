module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wencan Wang and Huanjun Zhang,
   "Indefinite linear quadratic control of mean-field backward stochastic differential equation",
   arXiv:2412.20650 (v1), https://arxiv.org/abs/2412.20650. Dedicated to the public domain (2024)
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.ItoProcess
public import Papers.arxiv_2412_20650.StochasticCalculus

import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Measure.NNReal
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Finite-Horizon Carathéodory AC-Matrix Itô Product Rule

This module establishes the finite-horizon Carathéodory matrix-vector Itô product rule
`isVecItoProcessOn_matVecMul_ac` for multiplying an `IsVecItoProcessOn` by a deterministic
absolutely continuous matrix function with `MemDetLinfty` derivative, under standard Lean axioms,
supporting Section 3.3 of Wencan Wang and Huanjun Zhang, *Indefinite linear quadratic control of
mean-field backward stochastic differential equation* (`arXiv:2412.20650v1`).

## Main declarations

- `Papers.arxiv_2412_20650.isVecItoProcessOn_matVecMul_ac`.

## Source correspondence

- `main.tex` (`arXiv:2412.20650v1`):
  - Section 3.3 (`lines 1061–1180`): recovery of the adjoint SDE and state BSDE via Itô's rule.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_20650

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Matrix Matrix.Norms.Frobenius InnerProductSpace Topology

/-! ### 1. Carathéodory AC-Matrix Itô Product Rule -/

section ACMatrixIto

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {d₁ d₂ : ℕ}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

private lemma entry_abs_le_norm {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (i : Fin n) (j : Fin m) : |M i j| ≤ ‖M‖ := by
  have hnn : 0 ≤ ∑ r : Fin n, ∑ c : Fin m, ‖M r c‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  have hdef : ‖M‖ ^ 2 = ∑ r : Fin n, ∑ c : Fin m, (M r c) ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul hnn]
    norm_num [Real.norm_eq_abs, sq_abs]
  refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp ?_
  rw [sq_abs, hdef]
  exact (Finset.single_le_sum (f := fun c ↦ (M i c) ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun r ↦ ∑ c : Fin m, (M r c) ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))

private lemma timeMeasure_restrict_Iio_loc {t s : ℝ≥0} (hs : s ≤ t) :
    (timeMeasure t).restrict (Iio s) = timeMeasure s := by
  have : NullSingletonClass nnvolume := ⟨fun a ↦ by rw [nnvolume_apply]; simp⟩
  rw [timeMeasure_def, ← nnvolume_def, Measure.restrict_restrict measurableSet_Iio,
    show Iio s ∩ Ioc 0 t = Ioo 0 s by
      ext u; exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.le.trans hs⟩⟩,
    restrict_Ioo_eq_restrict_Ioc, nnvolume_def, ← timeMeasure_def]

private lemma ae_timeMeasure_of_ae_Icc {T : ℝ≥0} {p : ℝ → Prop}
    (hp : ∀ᵐ r ∂volume.restrict (Icc (0 : ℝ) T), p r) :
    ∀ᵐ u : ℝ≥0 ∂(timeMeasure T), p (u : ℝ) := by
  have hmap : ∀ᵐ r : ℝ ∂Measure.map ((↑) : ℝ≥0 → ℝ) (timeMeasure T), p r := by
    rw [map_coe_timeMeasure T]
    exact ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hp
  exact ae_of_ae_map NNReal.continuous_coe.aemeasurable hmap

private lemma integral_det_ac_ibp_Ioc_loc {f f' h : ℝ → ℝ} {T t : ℝ≥0} (ht : t ≤ T) {g₀ : ℝ}
    (hf_ac : AbsolutelyContinuousOnInterval f 0 T)
    (hf_deriv : ∀ᵐ r ∂volume.restrict (Icc (0 : ℝ) T), HasDerivAt f (f' r) r)
    (hh : IntegrableOn h (Ioc (0 : ℝ) t) volume) :
    f t * (g₀ + ∫ u in Ioc (0 : ℝ) t, h u) - f 0 * g₀ =
      ∫ s in Ioc (0 : ℝ) t, (f' s * (g₀ + ∫ u in Ioc (0 : ℝ) s, h u) + f s * h s) := by
  have ht0 : (0 : ℝ) ≤ t := t.coe_nonneg
  have htT : (t : ℝ) ≤ T := NNReal.coe_le_coe.mpr ht
  have hf_ac_t : AbsolutelyContinuousOnInterval f 0 t :=
    hf_ac.mono (by rw [uIcc_of_le ht0, uIcc_of_le T.coe_nonneg]; exact Icc_subset_Icc_right htT)
  have hh_int : IntervalIntegrable h volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht0).mpr hh
  let g_ivl : ℝ → ℝ := fun s ↦ g₀ + ∫ u in (0 : ℝ)..s, h u
  have hg_ac : AbsolutelyContinuousOnInterval g_ivl 0 t :=
    (LipschitzWith.const g₀).lipschitzOnWith.absolutelyContinuousOnInterval.add
      (hh_int.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have hibp := (hf_ac_t.integral_deriv_mul_eq_sub hg_ac).symm
  rw [show g_ivl 0 = g₀ by simp [g_ivl],
    show g_ivl t = g₀ + ∫ u in Ioc (0 : ℝ) t, h u by
      simp [g_ivl, intervalIntegral.integral_of_le ht0],
    intervalIntegral.integral_of_le ht0] at hibp
  refine hibp.trans (integral_congr_ae ?_)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right htT)) hf_deriv,
    ae_restrict_of_ae hh_int.ae_hasDerivAt_integral, ae_restrict_mem measurableSet_Ioc]
    with s hdf hdg hs
  have hd_g : HasDerivAt g_ivl (h s) s :=
    (hdg (by rw [uIcc_of_le ht0]; exact ⟨hs.1.le, hs.2⟩) 0 left_mem_uIcc).const_add g₀
  rw [hdf.deriv, hd_g.deriv, show g_ivl s = g₀ + ∫ u in Ioc (0 : ℝ) s, h u by
    simp [g_ivl, intervalIntegral.integral_of_le hs.1.le]]

private lemma integrable_det_ac_mul_time_ibp {f f' φ : ℝ → ℝ} {T s : ℝ≥0} (hs : s ≤ T)
    (hf_ac : AbsolutelyContinuousOnInterval f 0 T) (hf' : MemDetLinfty T f')
    (hf_deriv : ∀ᵐ r ∂volume.restrict (Icc (0 : ℝ) T), HasDerivAt f (f' r) r)
    (hφ : Integrable (fun u : ℝ≥0 ↦ φ (u : ℝ)) (timeMeasure s)) :
    (∀ t ≤ s, Integrable (fun u : ℝ≥0 ↦ f' (u : ℝ) * ∫ r, φ (r : ℝ) ∂(timeMeasure u))
      (timeMeasure t)) ∧
    f s * (∫ r, φ (r : ℝ) ∂(timeMeasure s)) =
      ∫ u, f' (u : ℝ) * (∫ r, φ (r : ℝ) ∂(timeMeasure u)) ∂(timeMeasure s) +
        ∫ u, f (u : ℝ) * φ (u : ℝ) ∂(timeMeasure s) := by
  have hf_cont : ContinuousOn f (Icc (0 : ℝ) T) :=
    uIcc_of_le T.coe_nonneg ▸ hf_ac.continuousOn
  obtain ⟨Cf, hCf0, hCf⟩ :=
    (memDetLinfty_of_continuousOn hf_cont).exists_ae_norm_le
  obtain ⟨Cf', hCf'0, hCf'⟩ := hf'.exists_ae_norm_le
  let φ_r : ℝ → ℝ := fun r ↦ φ (r.toNNReal : ℝ)
  have hφ_ioc : IntegrableOn φ_r (Ioc (0 : ℝ) s) volume := by
    have h1 : Integrable (φ_r ∘ ((↑) : ℝ≥0 → ℝ)) (timeMeasure s) := by
      simpa [Function.comp_def, φ_r, Real.toNNReal_coe] using hφ
    rwa [← NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff,
      map_coe_timeMeasure] at h1
  let Q (u : ℝ) : ℝ := ∫ r in Ioc (0 : ℝ) u, φ_r r
  have hQ_eq (u : ℝ≥0) : Q (u : ℝ) = ∫ r, φ (r : ℝ) ∂(timeMeasure u) := by
    dsimp only [Q, φ_r]
    rw [integral_timeMeasure_eq_setIntegral u (fun r ↦ φ (r : ℝ))]
  have hQ_cont : ContinuousOn Q (Icc (0 : ℝ) s) := by
    have hac : AbsolutelyContinuousOnInterval (fun u ↦ ∫ r in (0 : ℝ)..u, φ_r r) 0 s :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le s.coe_nonneg).mpr hφ_ioc
        |>.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
    refine (uIcc_of_le s.coe_nonneg ▸ hac.continuousOn).congr fun u hu ↦ ?_
    simp [Q, intervalIntegral.integral_of_le hu.1]
  obtain ⟨CQ, hCQ⟩ := (isCompact_Icc.image_of_continuousOn hQ_cont).isBounded.exists_norm_le
  have hf'_ae : ∀ᵐ u : ℝ≥0 ∂(timeMeasure s), |f' (u : ℝ)| ≤ Cf' :=
    ae_timeMeasure_of_ae_Icc hCf' |>.filter_mono (ae_mono (by
      rw [← timeMeasure_restrict_Iic_of_le hs]; exact Measure.restrict_le_self))
  have hf_ae : ∀ᵐ u : ℝ≥0 ∂(timeMeasure s), |f (u : ℝ)| ≤ Cf :=
    ae_timeMeasure_of_ae_Icc hCf |>.filter_mono (ae_mono (by
      rw [← timeMeasure_restrict_Iic_of_le hs]; exact Measure.restrict_le_self))
  let capT : ℝ≥0 → Icc (0 : ℝ) T := fun u ↦
    ⟨min (u : ℝ) T, ⟨le_min u.coe_nonneg T.coe_nonneg, min_le_right _ _⟩⟩
  have hcapT_m : Measurable capT :=
    (NNReal.continuous_coe.measurable.min measurable_const).subtype_mk
  have hm_f' : AEStronglyMeasurable (fun u : ℝ≥0 ↦ f' (u : ℝ)) (timeMeasure s) :=
    ((hf'.1.comp_measurable hcapT_m).aestronglyMeasurable).congr
      ((ae_timeMeasure_mem_Ioc s).mono fun u hu ↦ by
        change (Icc (0 : ℝ) T).domRestrict f' (capT u) = f' (u : ℝ)
        rw [Set.domRestrict_apply]; dsimp [capT]
        rw [min_eq_left (NNReal.coe_le_coe.mpr (hu.2.trans hs))])
  have hm_f : AEStronglyMeasurable (fun u : ℝ≥0 ↦ f (u : ℝ)) (timeMeasure s) :=
    (((memDetLinfty_of_continuousOn hf_cont).1.comp_measurable hcapT_m).aestronglyMeasurable).congr
      ((ae_timeMeasure_mem_Ioc s).mono fun u hu ↦ by
        change (Icc (0 : ℝ) T).domRestrict f (capT u) = f (u : ℝ)
        rw [Set.domRestrict_apply]; dsimp [capT]
        rw [min_eq_left (NNReal.coe_le_coe.mpr (hu.2.trans hs))])
  have hm_Q : AEStronglyMeasurable (fun u : ℝ≥0 ↦ ∫ r, φ (r : ℝ) ∂(timeMeasure u))
      (timeMeasure s) := by
    have hcont : Continuous ((Icc (0 : ℝ) s).domRestrict Q) :=
      continuousOn_iff_continuous_domRestrict.mp hQ_cont
    let capS : ℝ≥0 → Icc (0 : ℝ) s := fun u ↦
      ⟨min (u : ℝ) s, ⟨le_min u.coe_nonneg s.coe_nonneg, min_le_right _ _⟩⟩
    have hcapS_m : Measurable capS :=
      (NNReal.continuous_coe.measurable.min measurable_const).subtype_mk
    exact ((hcont.measurable.comp hcapS_m).aestronglyMeasurable).congr
      ((ae_timeMeasure_mem_Ioc s).mono fun u hu ↦ by
        change (Icc (0 : ℝ) s).domRestrict Q (capS u) = ∫ r, φ (r : ℝ) ∂(timeMeasure u)
        rw [Set.domRestrict_apply]; dsimp [capS]
        rw [min_eq_left (NNReal.coe_le_coe.mpr hu.2), hQ_eq u])
  have : IsFiniteMeasure (timeMeasure s) :=
    ⟨by rw [timeMeasure_univ]; exact ENNReal.coe_lt_top⟩
  have hint_f'Q : Integrable (fun u : ℝ≥0 ↦ f' (u : ℝ) * ∫ r, φ (r : ℝ) ∂(timeMeasure u))
      (timeMeasure s) := by
    refine (integrable_const (Cf' * max CQ 0)).mono' (hm_f'.mul hm_Q) ?_
    filter_upwards [hf'_ae, ae_timeMeasure_mem_Ioc s] with u hfu hu
    rw [norm_mul, Real.norm_eq_abs, ← hQ_eq u]
    exact mul_le_mul hfu ((hCQ (Q u) ⟨(u : ℝ), ⟨u.coe_nonneg, hu.2⟩, rfl⟩).trans (le_max_left _ _))
      (norm_nonneg _) hCf'0
  have hint_fφ : Integrable (fun u : ℝ≥0 ↦ f (u : ℝ) * φ (u : ℝ)) (timeMeasure s) :=
    (hφ.norm.const_mul Cf).mono' (hm_f.mul hφ.aestronglyMeasurable)
      (hf_ae.mono fun u hfu ↦ by
        rw [norm_mul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right hfu (norm_nonneg _))
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · rw [← timeMeasure_restrict_Iic_of_le ht]; exact hint_f'Q.integrableOn
  · have hibp := integral_det_ac_ibp_Ioc_loc hs (g₀ := 0) hf_ac hf_deriv hφ_ioc
    simp only [mul_zero, zero_add, sub_zero] at hibp
    have hLHS : f s * Q (s : ℝ) = f s * ∫ r, φ (r : ℝ) ∂(timeMeasure s) := by rw [hQ_eq]
    have hRHS : ∫ u in Ioc (0 : ℝ) s, (f' u * Q u + f u * φ_r u) =
        ∫ u, f' (u : ℝ) * (∫ r, φ (r : ℝ) ∂(timeMeasure u)) ∂(timeMeasure s) +
          ∫ u, f (u : ℝ) * φ (u : ℝ) ∂(timeMeasure s) := by
      rw [← integral_add hint_f'Q hint_fφ, integral_timeMeasure_eq_setIntegral]
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
      rw [← hQ_eq u.toNNReal, Real.coe_toNNReal u hu.1.le]
      dsimp only [φ_r]; rw [Real.coe_toNNReal u hu.1.le]
    linarith

private lemma memLp_itoIntegral_prod {hW : IsFilteredPreBrownianReal ℱ W P}
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {σ : ℝ≥0 → Ω → ℝ}
    (hσ : BrownianIntegrable ℱ P σ) (s : ℝ≥0) :
    MemLp (Function.uncurry (hW.itoIntegral σ)) 2 ((timeMeasure s).prod P) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have haesm : AEStronglyMeasurable (Function.uncurry (hW.itoIntegral σ))
      ((timeMeasure s).prod P) :=
    ((hW.isStronglyPredictable_itoIntegral hc hσ).mono ℱ.predictable_le_prod).aestronglyMeasurable
  refine ((hW.memLp_sSup_abs_itoIntegral hc hσ s).comp_snd (timeMeasure s)).mono haesm ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_timeMeasure_mem_Ioc s),
    Measure.quasiMeasurePreserving_snd.ae (hW.ae_continuous_itoIntegral hc hσ)]
    with ⟨u, ω⟩ hu hcont
  have hle : |hW.itoIntegral σ u ω| ≤
      sSup ((fun r ↦ |hW.itoIntegral σ r ω|) '' Icc 0 s) :=
    le_csSup (isCompact_Icc.image hcont.abs).bddAbove ⟨u, ⟨zero_le, hu.2⟩, rfl⟩
  change ‖hW.itoIntegral σ u ω‖ ≤ ‖sSup ((fun r ↦ |hW.itoIntegral σ r ω|) '' Icc 0 s)‖
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ((abs_nonneg _).trans hle)]

private lemma memLp_itoProcess_prod {hW : IsFilteredPreBrownianReal ℱ W P}
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {x₀ : Ω → ℝ} {bx σx x : ℝ≥0 → Ω → ℝ}
    (hx : IsBrownianItoProcess hW x₀ bx σx x) (x_p : ℝ≥0 → Ω → ℝ)
    (hx_p : IsStronglyPredictable ℱ x_p) (hind : x_p ≡ᵐ[P] x) (s : ℝ≥0) :
    MemLp (Function.uncurry x_p) 2 ((timeMeasure s).prod P) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have haesm : AEStronglyMeasurable (Function.uncurry x_p) ((timeMeasure s).prod P) :=
    (hx_p.mono ℱ.predictable_le_prod).aestronglyMeasurable
  have hind_prod : Function.uncurry x_p =ᵐ[(timeMeasure s).prod P] Function.uncurry x :=
    (Measure.quasiMeasurePreserving_snd.ae hind).mono fun ⟨u, _⟩ h ↦ h u
  refine ((hx.memLp_sSup_abs_Icc hc s).comp_snd (timeMeasure s)).mono haesm ?_
  filter_upwards [hind_prod, Measure.quasiMeasurePreserving_fst.ae (ae_timeMeasure_mem_Ioc s),
    Measure.quasiMeasurePreserving_snd.ae hx.ae_continuous] with ⟨u, ω⟩ hEq hu hcont
  have hle : |x u ω| ≤ sSup ((fun r ↦ |x r ω|) '' Icc 0 s) :=
    le_csSup (isCompact_Icc.image hcont.abs).bddAbove ⟨u, ⟨zero_le, hu.2⟩, rfl⟩
  change ‖x_p u ω‖ ≤ ‖sSup ((fun r ↦ |x r ω|) '' Icc 0 s)‖
  have hEq' : x_p u ω = x u ω := hEq
  rwa [hEq', Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ((abs_nonneg _).trans hle)]

private lemma integral_itoIntegral_mul_of_le {hW : IsFilteredPreBrownianReal ℱ W P}
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {σ₁ σ₂ : ℝ≥0 → Ω → ℝ}
    (hσ₁ : BrownianIntegrable ℱ P σ₁) (hσ₂ : BrownianIntegrable ℱ P σ₂)
    {u v : ℝ≥0} (huv : u ≤ v) :
    ∫ ω, hW.itoIntegral σ₁ u ω * hW.itoIntegral σ₂ v ω ∂P =
      ∫ p, σ₁ p.1 p.2 * σ₂ p.1 p.2 ∂((timeMeasure u).prod P) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let σ₁_stop : ℝ≥0 → Ω → ℝ := fun r ω ↦ if r ≤ u then σ₁ r ω else 0
  have hstop := (hW.itoIntegral_indicator_Iic_indist hc hσ₁ u).ae_eq_eval v
  have hmul_eq : (fun ω ↦ hW.itoIntegral σ₁ u ω * hW.itoIntegral σ₂ v ω) =ᵐ[P]
      fun ω ↦ hW.itoIntegral σ₁_stop v ω * hW.itoIntegral σ₂ v ω :=
    hstop.mono fun ω hω ↦ by
      dsimp only
      rw [show hW.itoIntegral σ₁_stop v ω = hW.itoIntegral σ₁ (min v u) ω from hω,
        min_eq_right huv]
  rw [integral_congr_ae hmul_eq, hW.integral_mul_itoIntegral hc (hσ₁.ite_le_const u) hσ₂ v]
  have hprod : (fun p : ℝ≥0 × Ω ↦ σ₁_stop p.1 p.2 * σ₂ p.1 p.2) =
      (Iic u ×ˢ (univ : Set Ω)).indicator fun p ↦ σ₁ p.1 p.2 * σ₂ p.1 p.2 := by
    ext ⟨r, ω⟩; by_cases hr : r ≤ u <;> simp [σ₁_stop, hr]
  rw [hprod, integral_indicator (measurableSet_Iic.prod MeasurableSet.univ),
    ← Measure.prod_restrict, timeMeasure_restrict_Iic_of_le huv, Measure.restrict_univ]

private lemma integral_sq_martingale_ac_ibp_zero {hW : IsFilteredPreBrownianReal ℱ W P}
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {T s : ℝ≥0} (hs : s ≤ T)
    {σx : ℝ≥0 → Ω → ℝ} (hσx : BrownianIntegrable ℱ P σx)
    {f f' : ℝ → ℝ} (hf_ac : AbsolutelyContinuousOnInterval f 0 T) (hf' : MemDetLinfty T f')
    (hf_deriv : ∀ᵐ r ∂volume.restrict (Icc (0 : ℝ) T), HasDerivAt f (f' r) r)
    {f_det : ℝ≥0 → ℝ} (hf_det_m : Measurable f_det) (hf_det_bdd : ∃ C ≥ 0, ∀ r, |f_det r| ≤ C)
    (hf_det_ae : f_det =ᵐ[timeMeasure T] fun r ↦ f' (r : ℝ))
    {f_pred : ℝ≥0 → Ω → ℝ}
    (hf_pred_ae : ∀ r ≤ T, f_pred r = fun _ ↦ f (r : ℝ))
    (hσ_prod : BrownianIntegrable ℱ P (fun r ω ↦ f_pred r ω * σx r ω)) :
    ∫ ω, (f s * hW.itoIntegral σx s ω -
        (∫ u, f_det u * hW.itoIntegral σx u ω ∂(timeMeasure s)) -
        hW.itoIntegral (fun r ω' ↦ f_pred r ω' * σx r ω') s ω) ^ 2 ∂P = 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let M := hW.itoIntegral σx
  let σp := fun r ω ↦ f_pred r ω * σx r ω
  let f'_pred : ℝ≥0 → Ω → ℝ := fun r _ ↦ f_det r
  have hf'_pred : IsStronglyPredictable ℱ f'_pred :=
    (hf_det_m.comp ℱ.measurable_fst_predictable).stronglyMeasurable
  let A : Ω → ℝ := fun ω ↦ f s * M s ω
  let B : Ω → ℝ := fun ω ↦ ∫ u, f_det u * M u ω ∂(timeMeasure s)
  let C : Ω → ℝ := fun ω ↦ hW.itoIntegral σp s ω
  obtain ⟨Cf', hCf'0, hCf'_all⟩ := hf_det_bdd
  let SM : Ω → ℝ := fun ω ↦ sSup ((fun r ↦ |M r ω|) '' Icc 0 s)
  have hSM_lp : MemLp SM 2 P := hW.memLp_sSup_abs_itoIntegral hc hσx s
  have hM_lp := memLp_itoIntegral_prod (hW := hW) hc hσx s
  have hA_lp : MemLp A 2 P := (hW.memLp_itoIntegral hc hσx s).const_mul (f s)
  have hC_lp : MemLp C 2 P := hW.memLp_itoIntegral hc hσ_prod s
  have hf'_pred_ae : Function.uncurry f'_pred =ᵐ[(timeMeasure s).prod P]
      fun p : ℝ≥0 × Ω ↦ f' (p.1 : ℝ) :=
    (Measure.quasiMeasurePreserving_fst.ae
      (hf_det_ae.filter_mono (ae_mono (by
        rw [← timeMeasure_restrict_Iic_of_le hs]; exact Measure.restrict_le_self))))
  have hB_meas : StronglyMeasurable B := by
    have hsm_all : StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ f_det p.1 * M p.1 p.2) :=
      ((hf'_pred.mul (hW.isStronglyPredictable_itoIntegral hc hσx)).mono
        ℱ.predictable_le_prod)
    exact (hsm_all : StronglyMeasurable
      (Function.uncurry fun u ω ↦ f_det u * M u ω)).integral_prod_left (μ := timeMeasure s)
  have hB_dom : ∀ᵐ ω ∂P, ‖B ω‖ ≤ (s : ℝ) * Cf' * SM ω := by
    have : IsFiniteMeasure (timeMeasure s) :=
      ⟨by rw [timeMeasure_univ]; exact ENNReal.coe_lt_top⟩
    filter_upwards [hW.ae_continuous_itoIntegral hc hσx] with ω hcM
    have hbd (u : ℝ≥0) (hu : u ∈ Ioc 0 s) : ‖f_det u * M u ω‖ ≤ Cf' * SM ω := by
      have hle : |M u ω| ≤ SM ω :=
        le_csSup (isCompact_Icc.image hcM.abs).bddAbove ⟨u, ⟨zero_le, hu.2⟩, rfl⟩
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul (hCf'_all u) hle (abs_nonneg _) hCf'0
    have hnorm_int : Integrable (fun u ↦ ‖f_det u * M u ω‖) (timeMeasure s) := by
      refine (integrable_const (Cf' * SM ω)).mono'
        (((hf'_pred.mul (hW.isStronglyPredictable_itoIntegral hc hσx)).mono
          ℱ.predictable_le_prod |>.comp_measurable (measurable_id.prodMk measurable_const)).norm
          |>.aestronglyMeasurable) ?_
      filter_upwards [ae_timeMeasure_mem_Ioc s] with u hu
      rw [norm_norm]; exact hbd u hu
    calc ‖B ω‖ ≤ ∫ u, ‖f_det u * M u ω‖ ∂(timeMeasure s) := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : ℝ≥0, Cf' * SM ω ∂(timeMeasure s) :=
          integral_mono_ae hnorm_int (integrable_const _)
            ((ae_timeMeasure_mem_Ioc s).mono fun u hu ↦ hbd u hu)
      _ = (s : ℝ) * Cf' * SM ω := by
          rw [integral_const, Measure.real, timeMeasure_univ, ENNReal.coe_toReal, smul_eq_mul]
          ring
  have hB_lp : MemLp B 2 P :=
    (hSM_lp.const_mul ((s : ℝ) * Cf')).mono hB_meas.aestronglyMeasurable
      (hB_dom.mono fun ω hω ↦ hω.trans (by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (s : ℝ) * Cf')]
        exact mul_le_mul_of_nonneg_left (le_abs_self (SM ω)) (by positivity)))
  let φ : ℝ → ℝ := fun r ↦ ∫ ω, σx r.toNNReal ω ^ 2 ∂P
  have hφ_int : Integrable (fun u : ℝ≥0 ↦ φ (u : ℝ)) (timeMeasure s) := by
    simpa [φ, Real.toNNReal_coe] using
      (hσx.memLp_timeMeasure s).integrable_sq.integral_prod_left
  let Q (u : ℝ≥0) : ℝ := ∫ r, φ (r : ℝ) ∂(timeMeasure u)
  let H (u : ℝ≥0) : ℝ := ∫ r, f (r : ℝ) * φ (r : ℝ) ∂(timeMeasure u)
  have hQ_eq (u : ℝ≥0) (hu : u ≤ s) :
      Q u = ∫ p, σx p.1 p.2 ^ 2 ∂((timeMeasure u).prod P) := by
    dsimp only [Q, φ]
    simp_rw [Real.toNNReal_coe]
    exact (integral_prod _ (((hσx.memLp_timeMeasure s).mono_measure
      (prod_timeMeasure_mono P hu)).integrable_sq)).symm
  have hH_eq (u : ℝ≥0) (hu : u ≤ s) :
      H u = ∫ p, σp p.1 p.2 * σx p.1 p.2 ∂((timeMeasure u).prod P) := by
    have h1 : Integrable (fun p : ℝ≥0 × Ω ↦ σp p.1 p.2 * σx p.1 p.2) ((timeMeasure u).prod P) :=
      ((hσ_prod.memLp_timeMeasure s).mono_measure (prod_timeMeasure_mono P hu)).integrable_mul
        ((hσx.memLp_timeMeasure s).mono_measure (prod_timeMeasure_mono P hu))
    rw [integral_prod _ h1]
    dsimp only [H, φ]
    refine integral_congr_ae ((ae_timeMeasure_mem_Ioc u).mono fun r hr ↦ ?_)
    have hrT : r ≤ T := (hr.2.trans hu).trans hs
    have hpt : ∀ ω, (σp r ω * σx r ω) = f (r : ℝ) * σx r ω ^ 2 := fun ω ↦ by
      simp only [σp, hf_pred_ae r hrT]; ring
    simp_rw [Real.toNNReal_coe, hpt, integral_const_mul]
  have hEA2 : ∫ ω, A ω ^ 2 ∂P = f s ^ 2 * Q s := by
    dsimp only [A, M]
    simp_rw [mul_pow, integral_const_mul]
    rw [hW.integral_sq_itoIntegral hc hσx s, hQ_eq s le_rfl]
  have hEC2 : ∫ ω, C ω ^ 2 ∂P = ∫ u, f (u : ℝ) ^ 2 * φ (u : ℝ) ∂(timeMeasure s) := by
    have hsp : Integrable (fun p : ℝ≥0 × Ω ↦ σp p.1 p.2 ^ 2) ((timeMeasure s).prod P) :=
      (hσ_prod.memLp_timeMeasure s).integrable_sq
    rw [show ∫ ω, C ω ^ 2 ∂P = ∫ p, σp p.1 p.2 ^ 2 ∂((timeMeasure s).prod P) from
      hW.integral_sq_itoIntegral hc hσ_prod s, integral_prod _ hsp]
    refine integral_congr_ae ((ae_timeMeasure_mem_Ioc s).mono fun u hu ↦ ?_)
    simp only [σp, hf_pred_ae u (hu.2.trans hs), mul_pow, integral_const_mul, φ, Real.toNNReal_coe]
  have hEAC : ∫ ω, A ω * C ω ∂P = f s * H s := by
    dsimp only [A, C, M]
    simp_rw [mul_assoc, integral_const_mul]
    rw [hW.integral_mul_itoIntegral hc hσx hσ_prod s, hH_eq s le_rfl]
    congr 1; refine integral_congr_ae (.of_forall fun p ↦ mul_comm _ _)
  have hfpM_lp : MemLp (fun p : ℝ≥0 × Ω ↦ f'_pred p.1 p.2 * M p.1 p.2) 2
      ((timeMeasure s).prod P) :=
    hM_lp.of_le_mul (c := Cf') ((hf'_pred.mul (hW.isStronglyPredictable_itoIntegral hc hσx)).mono
      ℱ.predictable_le_prod).aestronglyMeasurable
      (.of_forall fun p ↦ by
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hCf'_all p.1) (norm_nonneg _))
  have hEAB : ∫ ω, A ω * B ω ∂P = f s * ∫ u, f' (u : ℝ) * Q u ∂(timeMeasure s) := by
    have hprod_int : Integrable (fun p : ℝ≥0 × Ω ↦ A p.2 * (f'_pred p.1 p.2 * M p.1 p.2))
        ((timeMeasure s).prod P) :=
      (hA_lp.comp_snd (timeMeasure s)).integrable_mul hfpM_lp
    have hprod_eq : ∫ ω, A ω * B ω ∂P =
        ∫ p, A p.2 * (f'_pred p.1 p.2 * M p.1 p.2) ∂((timeMeasure s).prod P) := by
      rw [integral_prod_symm _ hprod_int]
      exact integral_congr_ae (hprod_int.prod_left_ae.mono fun ω _ ↦ by
        dsimp only [B, f'_pred]; rw [← integral_const_mul])
    have hcongr_prod : (fun p : ℝ≥0 × Ω ↦ A p.2 * (f'_pred p.1 p.2 * M p.1 p.2))
        =ᵐ[(timeMeasure s).prod P] fun p ↦ f s * f' (p.1 : ℝ) * (M p.1 p.2 * M s p.2) := by
      filter_upwards [hf'_pred_ae] with p hp
      dsimp only [Function.uncurry, A] at hp ⊢; rw [hp]; ring
    have hRHS_int : Integrable (fun p : ℝ≥0 × Ω ↦ f s * f' (p.1 : ℝ) * (M p.1 p.2 * M s p.2))
        ((timeMeasure s).prod P) := hprod_int.congr hcongr_prod
    rw [hprod_eq, integral_congr_ae hcongr_prod, integral_prod _ hRHS_int]
    have ht_eq : ∫ u, ∫ ω, f s * f' (u : ℝ) * (M u ω * M s ω) ∂P ∂(timeMeasure s) =
        ∫ u, f s * (f' (u : ℝ) * Q u) ∂(timeMeasure s) := by
      refine integral_congr_ae ((ae_timeMeasure_mem_Ioc s).mono fun u hu ↦ ?_)
      dsimp only [M]
      rw [integral_const_mul, mul_assoc, integral_itoIntegral_mul_of_le hc hσx hσx hu.2,
        hQ_eq u hu.2]
      simp_rw [← sq]
    rw [ht_eq, integral_const_mul]
  have hEBC : ∫ ω, B ω * C ω ∂P = ∫ u, f' (u : ℝ) * H u ∂(timeMeasure s) := by
    have hprod_int : Integrable (fun p : ℝ≥0 × Ω ↦ (f'_pred p.1 p.2 * M p.1 p.2) * C p.2)
        ((timeMeasure s).prod P) :=
      hfpM_lp.integrable_mul (hC_lp.comp_snd (timeMeasure s))
    have hprod_eq : ∫ ω, B ω * C ω ∂P =
        ∫ p, (f'_pred p.1 p.2 * M p.1 p.2) * C p.2 ∂((timeMeasure s).prod P) := by
      rw [integral_prod_symm _ hprod_int]
      exact integral_congr_ae (hprod_int.prod_left_ae.mono fun ω _ ↦ by
        dsimp only [B, f'_pred]; rw [← integral_mul_const])
    have hcongr_prod : (fun p : ℝ≥0 × Ω ↦ (f'_pred p.1 p.2 * M p.1 p.2) * C p.2)
        =ᵐ[(timeMeasure s).prod P] fun p ↦ f' (p.1 : ℝ) * (M p.1 p.2 * C p.2) := by
      filter_upwards [hf'_pred_ae] with p hp
      dsimp only [Function.uncurry] at hp ⊢; rw [hp]; ring
    have hRHS_int : Integrable (fun p : ℝ≥0 × Ω ↦ f' (p.1 : ℝ) * (M p.1 p.2 * C p.2))
        ((timeMeasure s).prod P) := hprod_int.congr hcongr_prod
    rw [hprod_eq, integral_congr_ae hcongr_prod, integral_prod _ hRHS_int]
    refine integral_congr_ae ((ae_timeMeasure_mem_Ioc s).mono fun u hu ↦ ?_)
    dsimp only [M, C]
    rw [integral_const_mul, integral_itoIntegral_mul_of_le hc hσx hσ_prod hu.2, hH_eq u hu.2]
    congr 1; exact integral_congr_ae (.of_forall fun p ↦ mul_comm (σx p.1 p.2) (σp p.1 p.2))
  have hibp_f := integrable_det_ac_mul_time_ibp hs hf_ac hf' hf_deriv hφ_int
  have hEB2 : ∫ ω, B ω ^ 2 ∂P =
      2 * ∫ u, f' (u : ℝ) * ∫ v, f' (v : ℝ) * Q v ∂(timeMeasure u) ∂(timeMeasure s) := by
    let μ := timeMeasure s
    let G : (ℝ≥0 × ℝ≥0) × Ω → ℝ := fun qω ↦
      (f_det qω.1.1 * M qω.1.1 qω.2) * (f_det qω.1.2 * M qω.1.2 qω.2)
    have hM_meas : Measurable (Function.uncurry M) :=
      ((hW.isStronglyPredictable_itoIntegral hc hσx).mono ℱ.predictable_le_prod).measurable
    have hmG : AEStronglyMeasurable G ((μ.prod μ).prod P) :=
      (((hf_det_m.comp (measurable_fst.comp measurable_fst)).mul
        (hM_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).mul
        ((hf_det_m.comp (measurable_snd.comp measurable_fst)).mul
          (hM_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))))
        |>.aestronglyMeasurable
    have hdom_int : Integrable (fun qω : (ℝ≥0 × ℝ≥0) × Ω ↦ Cf' ^ 2 * SM qω.2 ^ 2)
        ((μ.prod μ).prod P) :=
      (hSM_lp.integrable_sq.const_mul (Cf' ^ 2)).comp_snd (μ.prod μ)
    have hG_int : Integrable G ((μ.prod μ).prod P) := by
      refine hdom_int.mono' hmG ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae
          (Measure.quasiMeasurePreserving_fst.ae (ae_timeMeasure_mem_Ioc s)),
        Measure.quasiMeasurePreserving_fst.ae
          (Measure.quasiMeasurePreserving_snd.ae (ae_timeMeasure_mem_Ioc s)),
        Measure.quasiMeasurePreserving_snd.ae (hW.ae_continuous_itoIntegral hc hσx)]
        with ⟨⟨u, v⟩, ω⟩ hu hv hcM
      have hMu : |M u ω| ≤ SM ω :=
        le_csSup (isCompact_Icc.image hcM.abs).bddAbove ⟨u, ⟨zero_le, hu.2⟩, rfl⟩
      have hMv : |M v ω| ≤ SM ω :=
        le_csSup (isCompact_Icc.image hcM.abs).bddAbove ⟨v, ⟨zero_le, hv.2⟩, rfl⟩
      rw [norm_mul, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_eq_abs]
      calc |f_det u| * |M u ω| * (|f_det v| * |M v ω|)
          ≤ Cf' * SM ω * (Cf' * SM ω) :=
            mul_le_mul (mul_le_mul (hCf'_all u) hMu (abs_nonneg _) hCf'0)
              (mul_le_mul (hCf'_all v) hMv (abs_nonneg _) hCf'0)
              (mul_nonneg (abs_nonneg _) (abs_nonneg _))
              (mul_nonneg hCf'0 ((abs_nonneg _).trans hMu))
        _ = Cf' ^ 2 * SM ω ^ 2 := by ring
    have hB_int_ω : ∀ᵐ ω ∂P, Integrable (fun u ↦ f_det u * M u ω) μ := by
      have : IsFiniteMeasure (timeMeasure s) :=
        ⟨by rw [timeMeasure_univ]; exact ENNReal.coe_lt_top⟩
      filter_upwards [hW.ae_continuous_itoIntegral hc hσx] with ω hcM
      refine (integrable_const (Cf' * SM ω)).mono'
        (((hf_det_m.comp measurable_id).mul (hM_meas.comp (measurable_id.prodMk measurable_const)))
          |>.aestronglyMeasurable) ?_
      filter_upwards [ae_timeMeasure_mem_Ioc s] with u hu
      have hle : |M u ω| ≤ SM ω :=
        le_csSup (isCompact_Icc.image hcM.abs).bddAbove ⟨u, ⟨zero_le, hu.2⟩, rfl⟩
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul (hCf'_all u) hle (abs_nonneg _) hCf'0
    have hB2_eq : ∫ ω, B ω ^ 2 ∂P = ∫ q : ℝ≥0 × ℝ≥0,
        f_det q.1 * f_det q.2 * Q (min q.1 q.2) ∂(μ.prod μ) := by
      have hswap : ∫ ω, B ω ^ 2 ∂P = ∫ ω, ∫ q : ℝ≥0 × ℝ≥0, G (q, ω) ∂(μ.prod μ) ∂P := by
        refine integral_congr_ae (hB_int_ω.mono fun ω hω ↦ ?_)
        dsimp only [B, G]
        rw [sq, ← integral_prod_mul (μ := μ) (ν := μ)
          (f := fun u ↦ f_det u * M u ω) (g := fun v ↦ f_det v * M v ω)]
      rw [hswap, ← integral_prod_symm G hG_int, integral_prod G hG_int]
      refine integral_congr_ae ((Measure.quasiMeasurePreserving_fst.ae
          (ae_timeMeasure_mem_Ioc s)).and (Measure.quasiMeasurePreserving_snd.ae
          (ae_timeMeasure_mem_Ioc s)) |>.mono fun q ⟨hq1, hq2⟩ ↦ ?_)
      dsimp only [G]
      have hrw : (fun ω ↦ (f_det q.1 * M q.1 ω) * (f_det q.2 * M q.2 ω)) =
          fun ω ↦ f_det q.1 * f_det q.2 * (M q.1 ω * M q.2 ω) := by funext ω; ring
      rw [hrw, integral_const_mul]
      rcases le_total q.1 q.2 with h12 | h21
      · rw [min_eq_left h12, integral_itoIntegral_mul_of_le hc hσx hσx h12]
        simp_rw [← sq]; rw [hQ_eq q.1 hq1.2]
      · simp_rw [mul_comm (M q.1 _) (M q.2 _)]
        rw [min_eq_right h21, integral_itoIntegral_mul_of_le hc hσx hσx h21]
        simp_rw [← sq]; rw [hQ_eq q.2 hq2.2]
    have hK_int : Integrable (fun q : ℝ≥0 × ℝ≥0 ↦ f_det q.1 * f_det q.2 * Q (min q.1 q.2))
        (μ.prod μ) :=
      hG_int.integral_prod_left.congr ((Measure.quasiMeasurePreserving_fst.ae
        (ae_timeMeasure_mem_Ioc s)).and (Measure.quasiMeasurePreserving_snd.ae
        (ae_timeMeasure_mem_Ioc s)) |>.mono fun q ⟨hq1, hq2⟩ ↦ by
          dsimp only [G]
          have hrw : (fun ω ↦ (f_det q.1 * M q.1 ω) * (f_det q.2 * M q.2 ω)) =
              fun ω ↦ f_det q.1 * f_det q.2 * (M q.1 ω * M q.2 ω) := by funext ω; ring
          rw [hrw, integral_const_mul]
          rcases le_total q.1 q.2 with h12 | h21
          · rw [min_eq_left h12, integral_itoIntegral_mul_of_le hc hσx hσx h12]
            simp_rw [← sq]; rw [hQ_eq q.1 hq1.2]
          · simp_rw [mul_comm (M q.1 _) (M q.2 _)]
            rw [min_eq_right h21, integral_itoIntegral_mul_of_le hc hσx hσx h21]
            simp_rw [← sq]; rw [hQ_eq q.2 hq2.2])
    let S₁ : Set (ℝ≥0 × ℝ≥0) := {q | q.1 ≤ q.2}
    let S₂ : Set (ℝ≥0 × ℝ≥0) := {q | q.2 < q.1}
    have hm₁ : MeasurableSet S₁ := measurableSet_le measurable_fst measurable_snd
    have hm₂ : MeasurableSet S₂ := measurableSet_lt measurable_snd measurable_fst
    have hsplit : (fun q : ℝ≥0 × ℝ≥0 ↦ f_det q.1 * f_det q.2 * Q (min q.1 q.2)) =
        S₁.indicator (fun q ↦ f_det q.1 * f_det q.2 * Q (min q.1 q.2)) +
        S₂.indicator (fun q ↦ f_det q.1 * f_det q.2 * Q (min q.1 q.2)) := by
      ext q; by_cases hp : q.1 ≤ q.2 <;> simp [S₁, S₂, hp, not_lt.mpr, lt_of_not_ge]
    have hdet_time : f_det =ᵐ[μ] fun u : ℝ≥0 ↦ f' (u : ℝ) :=
      hf_det_ae.filter_mono (ae_mono (by
        dsimp only [μ]
        rw [← timeMeasure_restrict_Iic_of_le hs]; exact Measure.restrict_le_self))
    have hL : (fun v ↦ ∫ u, (S₁.indicator fun q ↦ f_det q.1 * f_det q.2 * Q (min q.1 q.2))
          (u, v) ∂μ) =ᵐ[μ]
        fun v ↦ f' (v : ℝ) * (∫ u, f' (u : ℝ) * Q u ∂(timeMeasure v)) := by
      filter_upwards [ae_timeMeasure_mem_Ioc s, hdet_time] with v hv hfv
      have h1 : (fun u ↦ (S₁.indicator fun q ↦ f_det q.1 * f_det q.2 * Q (min q.1 q.2)) (u, v)) =
          (Iic v).indicator fun u ↦ f_det u * f_det v * Q u := by
        ext u; by_cases huv : u ≤ v <;> simp [S₁, huv]
      have h2 : ∫ u, f_det u * Q u ∂(timeMeasure v) = ∫ u, f' (u : ℝ) * Q u ∂(timeMeasure v) :=
        integral_congr_ae ((hdet_time.filter_mono (ae_mono (by
          dsimp only [μ]
          rw [← timeMeasure_restrict_Iic_of_le hv.2]; exact Measure.restrict_le_self))).mono
          fun u hu ↦ by dsimp only at hu ⊢; rw [hu])
      rw [h1, integral_indicator measurableSet_Iic, timeMeasure_restrict_Iic_of_le hv.2,
        show (fun u ↦ f_det u * f_det v * Q u) = fun u ↦ f_det v * (f_det u * Q u) by
          funext u; ring, integral_const_mul, h2, hfv]
    have hR : (fun u ↦ ∫ v, (S₂.indicator fun q ↦ f_det q.1 * f_det q.2 * Q (min q.1 q.2))
          (u, v) ∂μ) =ᵐ[μ]
        fun u ↦ f' (u : ℝ) * (∫ v, f' (v : ℝ) * Q v ∂(timeMeasure u)) := by
      filter_upwards [ae_timeMeasure_mem_Ioc s, hdet_time] with u hu hfu
      have h1 : (fun v ↦ (S₂.indicator fun q ↦ f_det q.1 * f_det q.2 * Q (min q.1 q.2)) (u, v)) =
          (Iio u).indicator fun v ↦ f_det u * f_det v * Q v := by
        ext v; by_cases hvu : v < u
        · simp [S₂, hvu, min_eq_right hvu.le]
        · simp [S₂, hvu]
      have h2 : ∫ v, f_det v * Q v ∂(timeMeasure u) = ∫ v, f' (v : ℝ) * Q v ∂(timeMeasure u) :=
        integral_congr_ae ((hdet_time.filter_mono (ae_mono (by
          dsimp only [μ]
          rw [← timeMeasure_restrict_Iic_of_le hu.2]; exact Measure.restrict_le_self))).mono
          fun v hv ↦ by dsimp only at hv ⊢; rw [hv])
      rw [h1, integral_indicator measurableSet_Iio, timeMeasure_restrict_Iio_loc hu.2,
        show (fun v ↦ f_det u * f_det v * Q v) = fun v ↦ f_det u * (f_det v * Q v) by
          funext v; ring, integral_const_mul, h2, hfu]
    rw [hB2_eq, hsplit, integral_add' (hK_int.indicator hm₁) (hK_int.indicator hm₂),
      integral_prod_symm _ (hK_int.indicator hm₁), integral_congr_ae hL,
      integral_prod _ (hK_int.indicator hm₂), integral_congr_ae hR]; ring
  have hf2_ac : AbsolutelyContinuousOnInterval (fun r ↦ f r ^ 2) 0 T := by
    have heq : (fun r ↦ f r ^ 2) = f * f := by ext r; exact sq (f r)
    rw [heq]; exact hf_ac.mul hf_ac
  have hf2_deriv : ∀ᵐ r ∂volume.restrict (Icc (0 : ℝ) T),
      HasDerivAt (fun x ↦ f x ^ 2) (2 * f' r * f r) r := by
    filter_upwards [hf_deriv] with r hr
    exact (hr.pow 2).congr_deriv (by ring)
  have hf2_linf : MemDetLinfty T (fun r ↦ 2 * f' r * f r) := by
    have hf_cont : ContinuousOn f (Icc (0 : ℝ) T) := uIcc_of_le T.coe_nonneg ▸ hf_ac.continuousOn
    obtain ⟨Cf, hCf0, hCf⟩ := (memDetLinfty_of_continuousOn hf_cont).exists_ae_norm_le
    obtain ⟨Cf'_l, hCf'_l0, hCf'_l⟩ := hf'.exists_ae_norm_le
    refine (memDetLinfty_iff_exists_ae_norm_le T _).mpr ⟨?_, 2 * Cf'_l * Cf, by positivity, ?_⟩
    · have hm1 : StronglyMeasurable ((Icc (0 : ℝ) T).domRestrict f') := hf'.1
      have hm2 : StronglyMeasurable ((Icc (0 : ℝ) T).domRestrict f) :=
        (memDetLinfty_of_continuousOn hf_cont).1
      exact ((stronglyMeasurable_const.mul hm1).mul hm2)
    · filter_upwards [hCf'_l, hCf] with r hr1 hr2
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos zero_lt_two]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hr1 (by norm_num)) hr2 (abs_nonneg _)
        (by positivity)
  have hibp_f2 := integrable_det_ac_mul_time_ibp hs hf2_ac hf2_linf hf2_deriv hφ_int
  have hint_prod_2 : Integrable (fun u : ℝ≥0 ↦ f' (u : ℝ) * ∫ v, f' (v : ℝ) * Q v ∂(timeMeasure u))
      (timeMeasure s) := by
    have hf_cont : ContinuousOn f (Icc (0 : ℝ) T) := uIcc_of_le T.coe_nonneg ▸ hf_ac.continuousOn
    obtain ⟨Cf, hCf0, hCf⟩ := (memDetLinfty_of_continuousOn hf_cont).exists_ae_norm_le
    obtain ⟨Cf'_l, hCf'_l0, hCf'_l⟩ := hf'.exists_ae_norm_le
    have h1 := hibp_f.1 s le_rfl
    have h2 : Integrable (fun u : ℝ≥0 ↦ f' (u : ℝ) * (f (u : ℝ) * Q u)) (timeMeasure s) := by
      have heq : (fun u : ℝ≥0 ↦ f' (u : ℝ) * (f (u : ℝ) * Q u)) =
          fun u : ℝ≥0 ↦ (1 / 2 : ℝ) * ((2 * f' (u : ℝ) * f (u : ℝ)) * Q u) := by funext u; ring
      rw [heq]; exact (hibp_f2.1 s le_rfl).const_mul (1 / 2 : ℝ)
    have hH_ae : ∀ᵐ u : ℝ≥0 ∂(timeMeasure s),
        f' (u : ℝ) * (∫ v, f' (v : ℝ) * Q v ∂(timeMeasure u)) =
          f' (u : ℝ) * (f (u : ℝ) * Q u) - f' (u : ℝ) * H u := by
      filter_upwards [ae_timeMeasure_mem_Ioc s] with u hu
      have hfu := integrable_det_ac_mul_time_ibp (hu.2.trans hs) hf_ac hf' hf_deriv
        (by rw [← timeMeasure_restrict_Iic_of_le hu.2]; exact hφ_int.integrableOn)
      have heq_f : f u * Q u = (∫ v, f' (v : ℝ) * Q v ∂(timeMeasure u)) + H u := hfu.2
      rw [show ∫ v, f' (v : ℝ) * Q v ∂(timeMeasure u) = f u * Q u - H u by linarith]; ring
    have hEBC_int : Integrable (fun u : ℝ≥0 ↦ f' (u : ℝ) * H u) (timeMeasure s) := by
      let capT : ℝ≥0 → Icc (0 : ℝ) T := fun u ↦
        ⟨min (u : ℝ) T, ⟨le_min u.coe_nonneg T.coe_nonneg, min_le_right _ _⟩⟩
      have hcapT_m : Measurable capT :=
        (NNReal.continuous_coe.measurable.min measurable_const).subtype_mk
      have hm_f' : AEStronglyMeasurable (fun u : ℝ≥0 ↦ f' (u : ℝ)) (timeMeasure s) :=
        ((hf'.1.comp_measurable hcapT_m).aestronglyMeasurable).congr
          ((ae_timeMeasure_mem_Ioc s).mono fun u hu ↦ by
            change (Icc (0 : ℝ) T).domRestrict f' (capT u) = f' (u : ℝ)
            rw [Set.domRestrict_apply]; dsimp [capT]
            rw [min_eq_left (NNReal.coe_le_coe.mpr (hu.2.trans hs))])
      have hfφ_int : Integrable (fun u : ℝ≥0 ↦ f (u : ℝ) * φ (u : ℝ)) (timeMeasure s) := by
        have hf_m : AEStronglyMeasurable (fun u : ℝ≥0 ↦ f (u : ℝ)) (timeMeasure s) :=
          (((memDetLinfty_of_continuousOn hf_cont).1.comp_measurable
            hcapT_m).aestronglyMeasurable).congr
            ((ae_timeMeasure_mem_Ioc s).mono fun u hu ↦ by
              change (Icc (0 : ℝ) T).domRestrict f (capT u) = f (u : ℝ)
              rw [Set.domRestrict_apply]; dsimp [capT]
              rw [min_eq_left (NNReal.coe_le_coe.mpr (hu.2.trans hs))])
        refine (hφ_int.norm.const_mul Cf).mono' (hf_m.mul hφ_int.aestronglyMeasurable) (by
          filter_upwards [ae_timeMeasure_of_ae_Icc hCf |>.filter_mono (ae_mono (by
            rw [← timeMeasure_restrict_Iic_of_le hs]; exact Measure.restrict_le_self))] with u hfu
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right hfu (norm_nonneg _))
      let H_fn : ℝ → ℝ := fun r ↦ f (r.toNNReal : ℝ) * φ r
      let H_r (u : ℝ) : ℝ := ∫ r in Ioc (0 : ℝ) u, H_fn r
      have hH_ioc : IntegrableOn H_fn (Ioc (0 : ℝ) s) volume := by
        have h1 : Integrable (H_fn ∘ ((↑) : ℝ≥0 → ℝ)) (timeMeasure s) := by
          simpa [Function.comp_def, H_fn, Real.toNNReal_coe] using hfφ_int
        rwa [← NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff,
          map_coe_timeMeasure] at h1
      have hH_cont : ContinuousOn H_r (Icc (0 : ℝ) s) := by
        have hac := (intervalIntegrable_iff_integrableOn_Ioc_of_le s.coe_nonneg).mpr hH_ioc
          |>.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
        refine (uIcc_of_le s.coe_nonneg ▸ hac.continuousOn).congr fun u hu ↦ ?_
        simp [H_r, intervalIntegral.integral_of_le hu.1]
      obtain ⟨CH, hCH⟩ := (isCompact_Icc.image_of_continuousOn hH_cont).isBounded.exists_norm_le
      have hHr_eq (u : ℝ≥0) : H_r (u : ℝ) = H u := by
        dsimp only [H_r, H_fn, H]
        rw [integral_timeMeasure_eq_setIntegral u (fun r : ℝ≥0 ↦ f (r : ℝ) * φ (r : ℝ))]
        refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
        rw [Real.coe_toNNReal r hr.1.le]
      have hm_H : AEStronglyMeasurable H (timeMeasure s) := by
        have hcont : Continuous ((Icc (0 : ℝ) s).domRestrict H_r) :=
          continuousOn_iff_continuous_domRestrict.mp hH_cont
        let capS : ℝ≥0 → Icc (0 : ℝ) s := fun u ↦
          ⟨min (u : ℝ) s, ⟨le_min u.coe_nonneg s.coe_nonneg, min_le_right _ _⟩⟩
        have hcapS_m : Measurable capS :=
          (NNReal.continuous_coe.measurable.min measurable_const).subtype_mk
        exact ((hcont.measurable.comp hcapS_m).aestronglyMeasurable).congr
          ((ae_timeMeasure_mem_Ioc s).mono fun u hu ↦ by
            change (Icc (0 : ℝ) s).domRestrict H_r (capS u) = H u
            rw [Set.domRestrict_apply]; dsimp [capS]
            rw [min_eq_left (NNReal.coe_le_coe.mpr hu.2), hHr_eq u])
      have : IsFiniteMeasure (timeMeasure s) :=
        ⟨by rw [timeMeasure_univ]; exact ENNReal.coe_lt_top⟩
      refine (integrable_const (Cf'_l * max CH 0)).mono' (hm_f'.mul hm_H) ?_
      filter_upwards [(ae_timeMeasure_of_ae_Icc hCf'_l |>.filter_mono (ae_mono (by
        rw [← timeMeasure_restrict_Iic_of_le hs]; exact Measure.restrict_le_self))),
        ae_timeMeasure_mem_Ioc s] with u hfu hu
      rw [norm_mul, Real.norm_eq_abs, ← hHr_eq u]
      exact mul_le_mul hfu ((hCH (H_r u) ⟨(u : ℝ), ⟨u.coe_nonneg, hu.2⟩, rfl⟩).trans
        (le_max_left _ _)) (norm_nonneg _) hCf'_l0
    exact (h2.sub hEBC_int).congr (hH_ae.mono fun _ h ↦ h.symm)
  have hEB2_eq : ∫ u, f' (u : ℝ) * (∫ v, f' (v : ℝ) * Q v ∂(timeMeasure u)) ∂(timeMeasure s) =
      ∫ u, f' (u : ℝ) * (f (u : ℝ) * Q u) ∂(timeMeasure s) -
        ∫ u, f' (u : ℝ) * H u ∂(timeMeasure s) := by
    have h2 : Integrable (fun u : ℝ≥0 ↦ f' (u : ℝ) * (f (u : ℝ) * Q u)) (timeMeasure s) := by
      have heq : (fun u : ℝ≥0 ↦ f' (u : ℝ) * (f (u : ℝ) * Q u)) =
          fun u : ℝ≥0 ↦ (1 / 2 : ℝ) * ((2 * f' (u : ℝ) * f (u : ℝ)) * Q u) := by
        funext u; ring
      rw [heq]; exact (hibp_f2.1 s le_rfl).const_mul (1 / 2 : ℝ)
    have hsub := integral_sub h2 (h2.sub hint_prod_2)
    have hH_ae : (fun u : ℝ≥0 ↦ f' (u : ℝ) * (∫ v, f' (v : ℝ) * Q v ∂(timeMeasure u))) =ᵐ[
        timeMeasure s]
        fun u ↦ f' (u : ℝ) * (f (u : ℝ) * Q u) - f' (u : ℝ) * H u := by
      filter_upwards [ae_timeMeasure_mem_Ioc s] with u hu
      have hfu := integrable_det_ac_mul_time_ibp (hu.2.trans hs) hf_ac hf' hf_deriv
        (by rw [← timeMeasure_restrict_Iic_of_le hu.2]; exact hφ_int.integrableOn)
      have heq_f : f u * Q u = (∫ v, f' (v : ℝ) * Q v ∂(timeMeasure u)) + H u := hfu.2
      rw [show ∫ v, f' (v : ℝ) * Q v ∂(timeMeasure u) = f u * Q u - H u by linarith]; ring
    have heq_H : (fun u : ℝ≥0 ↦ f' (u : ℝ) * H u) =ᵐ[timeMeasure s]
        fun u ↦ f' (u : ℝ) * (f (u : ℝ) * Q u) -
          f' (u : ℝ) * (∫ v, f' (v : ℝ) * Q v ∂(timeMeasure u)) :=
      hH_ae.mono fun u hu ↦ by linarith
    rw [integral_congr_ae hH_ae, integral_sub h2 ((h2.sub hint_prod_2).congr heq_H.symm)]
  have hIBP1 := hibp_f.2
  have hIBP2 := hibp_f2.2
  have hIBP2' : f s ^ 2 * Q s =
      2 * ∫ u, f' (u : ℝ) * (f (u : ℝ) * Q u) ∂(timeMeasure s) +
        ∫ u, f (u : ℝ) ^ 2 * φ (u : ℝ) ∂(timeMeasure s) := by
    have heq_f2 : ∫ u, (2 * f' (u : ℝ) * f (u : ℝ)) * Q u ∂(timeMeasure s) =
        2 * ∫ u, f' (u : ℝ) * (f (u : ℝ) * Q u) ∂(timeMeasure s) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun u ↦ by ring)
    linarith [hIBP2]
  let fAA : Ω → ℝ := fun ω ↦ A ω ^ 2
  let fBB : Ω → ℝ := fun ω ↦ B ω ^ 2
  let fCC : Ω → ℝ := fun ω ↦ C ω ^ 2
  let fAB : Ω → ℝ := fun ω ↦ 2 * (A ω * B ω)
  let fAC : Ω → ℝ := fun ω ↦ 2 * (A ω * C ω)
  let fBC : Ω → ℝ := fun ω ↦ 2 * (B ω * C ω)
  have iAA : Integrable fAA P := hA_lp.integrable_sq
  have iBB : Integrable fBB P := hB_lp.integrable_sq
  have iCC : Integrable fCC P := hC_lp.integrable_sq
  have iAB : Integrable fAB P := (hA_lp.integrable_mul hB_lp).const_mul 2
  have iAC : Integrable fAC P := (hA_lp.integrable_mul hC_lp).const_mul 2
  have iBC : Integrable fBC P := (hB_lp.integrable_mul hC_lp).const_mul 2
  have hexp : (fun ω ↦ (f s * M s ω - B ω - C ω) ^ 2) =
      fun ω ↦ fAA ω + fBB ω + fCC ω - fAB ω - fAC ω + fBC ω := by
    funext ω; dsimp only [fAA, fBB, fCC, fAB, fAC, fBC, A]; ring
  have h1 := integral_add ((((iAA.add iBB).add iCC).sub iAB).sub iAC) iBC
  have h2 := integral_sub (((iAA.add iBB).add iCC).sub iAB) iAC
  have h3 := integral_sub ((iAA.add iBB).add iCC) iAB
  have h4 := integral_add (iAA.add iBB) iCC
  have h5 := integral_add iAA iBB
  simp only [Pi.add_apply, Pi.sub_apply] at h1 h2 h3 h4 h5
  have hAA : ∫ ω, fAA ω ∂P = f s ^ 2 * Q s := hEA2
  have hBB : ∫ ω, fBB ω ∂P =
      2 * ∫ u, f' (u : ℝ) * ∫ v, f' (v : ℝ) * Q v ∂(timeMeasure u) ∂(timeMeasure s) := hEB2
  have hCC : ∫ ω, fCC ω ∂P = ∫ u, f (u : ℝ) ^ 2 * φ (u : ℝ) ∂(timeMeasure s) := hEC2
  have hAB : ∫ ω, fAB ω ∂P = 2 * ∫ ω, A ω * B ω ∂P := integral_const_mul 2 _
  have hAC : ∫ ω, fAC ω ∂P = 2 * ∫ ω, A ω * C ω ∂P := integral_const_mul 2 _
  have hBC : ∫ ω, fBC ω ∂P = 2 * ∫ ω, B ω * C ω ∂P := integral_const_mul 2 _
  change f (s : ℝ) * Q s = (∫ u, f' (u : ℝ) * Q u ∂(timeMeasure s)) + H s at hIBP1
  have hAB_add_AC : ∫ ω, fAB ω ∂P + ∫ ω, fAC ω ∂P = 2 * (f (s : ℝ) ^ 2 * Q s) := by
    rw [hAB, hAC, hEAB, hEAC, ← mul_add, ← mul_add, ← hIBP1]; ring
  rw [hexp, h1, h2, h3, h4, h5]
  linarith [hAA, hBB, hCC, hBC, hEBC, hEB2_eq, hIBP2', hAB_add_AC]

private lemma isBrownianItoProcess_det_ac_mul {hW : IsFilteredPreBrownianReal ℱ W P}
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {T : ℝ≥0}
    {x₀ : Ω → ℝ} {bx σx x : ℝ≥0 → Ω → ℝ} (hx : IsBrownianItoProcess hW x₀ bx σx x)
    (hx_eq : ∀ t : ℝ≥0, x (min t T) = x t)
    {f f' : ℝ → ℝ} (hf_ac : AbsolutelyContinuousOnInterval f 0 T) (hf' : MemDetLinfty T f')
    (hf_deriv : ∀ᵐ r ∂volume.restrict (Icc (0 : ℝ) T), HasDerivAt f (f' r) r) :
    ∃ b_p σ_p : ℝ≥0 → Ω → ℝ,
      Function.uncurry b_p =ᵐ[(timeMeasure T).prod P]
        Function.uncurry (fun t ω ↦ f' (t : ℝ) * x t ω + f (t : ℝ) * bx t ω) ∧
      Function.uncurry σ_p =ᵐ[(timeMeasure T).prod P]
        Function.uncurry (fun t ω ↦ f (t : ℝ) * σx t ω) ∧
      IsBrownianItoProcess hW (fun ω ↦ f 0 * x₀ ω) b_p σ_p (fun t ω ↦ f (min t T : ℝ) * x t ω) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hf_cont : ContinuousOn f (Icc (0 : ℝ) T) := uIcc_of_le T.coe_nonneg ▸ hf_ac.continuousOn
  obtain ⟨Cf, hCf0, hCf_ae⟩ := (memDetLinfty_of_continuousOn hf_cont).exists_ae_norm_le
  obtain ⟨Cf_all, hCf_all⟩ := (isCompact_Icc.image_of_continuousOn hf_cont).isBounded.exists_norm_le
  let CfM : ℝ := max Cf_all 0
  have hCfM_pos : 0 ≤ CfM := le_max_right _ _
  have hCf_all_le : ∀ r ∈ Icc (0 : ℝ) T, |f r| ≤ CfM := fun r hr ↦
    (hCf_all (f r) (mem_image_of_mem f hr)).trans (le_max_left _ _)
  obtain ⟨Cf', hCf'0, hCf'_ae⟩ := hf'.exists_ae_norm_le
  let f'_clamped : ℝ → ℝ := fun r ↦ if |f' r| ≤ Cf' then f' r else 0
  have hf'_clamped_sm : StronglyMeasurable ((Icc (0 : ℝ) T).domRestrict f'_clamped) := by
    have hm_set : MeasurableSet {x : ℝ | |x| ≤ Cf'} :=
      (continuous_abs.measurable) measurableSet_Iic
    exact StronglyMeasurable.ite (hm_set.preimage hf'.1.measurable) hf'.1 stronglyMeasurable_const
  let cap (t : ℝ≥0) : Icc (0 : ℝ) T :=
    ⟨min (t : ℝ) T, ⟨le_min t.coe_nonneg T.coe_nonneg, min_le_right _ _⟩⟩
  have hcap_m : Measurable cap :=
    ((NNReal.continuous_coe.measurable.min measurable_const).subtype_mk)
  let f_det : ℝ≥0 → ℝ := fun t ↦ if t ≤ T then f (cap t : ℝ) else 0
  let f'_det : ℝ≥0 → ℝ := fun t ↦ if t ≤ T then ((Icc (0 : ℝ) T).domRestrict f'_clamped) (cap t)
    else 0
  have hf_det_m : Measurable f_det :=
    Measurable.ite measurableSet_Iic
      (((memDetLinfty_of_continuousOn hf_cont).1.measurable).comp hcap_m) measurable_const
  have hf'_det_m : Measurable f'_det :=
    Measurable.ite measurableSet_Iic (hf'_clamped_sm.measurable.comp hcap_m) measurable_const
  have hf_det_bdd : ∀ t, |f_det t| ≤ CfM := fun t ↦ by
    dsimp only [f_det]; split_ifs
    · exact hCf_all_le _ (cap t).2
    · simpa using hCfM_pos
  have hf'_det_bdd : ∀ t, |f'_det t| ≤ Cf' := fun t ↦ by
    dsimp only [f'_det]; split_ifs with ht
    · change |f'_clamped (cap t : ℝ)| ≤ Cf'
      dsimp only [f'_clamped]; split_ifs with hle
      · exact hle
      · simpa using hCf'0
    · simpa using hCf'0
  let f_pred : ℝ≥0 → Ω → ℝ := fun t _ ↦ f_det t
  let f'_pred : ℝ≥0 → Ω → ℝ := fun t _ ↦ f'_det t
  have hf_pred_sp : IsStronglyPredictable ℱ f_pred :=
    (hf_det_m.comp ℱ.measurable_fst_predictable).stronglyMeasurable
  have hf'_pred_sp : IsStronglyPredictable ℱ f'_pred :=
    (hf'_det_m.comp ℱ.measurable_fst_predictable).stronglyMeasurable
  have hf_pred_eq : ∀ t ≤ T, f_pred t = fun _ ↦ f (t : ℝ) := fun t ht ↦ by
    ext _; simp [f_pred, f_det, cap, ht]
  have hf'_det_ae : f'_det =ᵐ[timeMeasure T] fun t ↦ f' (t : ℝ) := by
    filter_upwards [ae_timeMeasure_mem_Ioc T, ae_timeMeasure_of_ae_Icc hCf'_ae] with t ht hbd
    dsimp only [f'_det]
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd ht.2 hnot]
    change f'_clamped (cap t : ℝ) = f' (t : ℝ)
    simp only [cap, min_eq_left (NNReal.coe_le_coe.mpr ht.2), f'_clamped]
    rw [Real.norm_eq_abs] at hbd
    exact ite_eq_left_iff.mpr fun hnot ↦ absurd hbd hnot
  obtain ⟨x_p, hx_p_sp, hx_p_ind⟩ :=
    hx.stronglyAdapted.exists_isStronglyPredictable_indist_of_ae_isLeftContinuous
      (hx.ae_continuous.mono fun _ hω ↦ hω.isLeftContinuous)
  let b_p : ℝ≥0 → Ω → ℝ := fun t ω ↦ f'_pred t ω * x_p t ω + f_pred t ω * bx t ω
  let σ_p : ℝ≥0 → Ω → ℝ := fun t ω ↦ f_pred t ω * σx t ω
  have hxp_bi : BrownianIntegrable ℱ P x_p :=
    ⟨hx_p_sp, fun S ↦ by
      rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
      exact memLp_itoProcess_prod hc hx x_p hx_p_sp hx_p_ind S⟩
  have h_mul_bi {g : ℝ≥0 → ℝ} (hg_m : Measurable g) (C : ℝ) (hC : 0 ≤ C) (hg_b : ∀ t, |g t| ≤ C)
      {v : ℝ≥0 → Ω → ℝ} (hv : BrownianIntegrable ℱ P v) :
      BrownianIntegrable ℱ P (fun t ω ↦ g t * v t ω) :=
    ⟨(hg_m.comp ℱ.measurable_fst_predictable).stronglyMeasurable.mul hv.isStronglyPredictable,
      fun S ↦ by
        rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
        exact (hv.memLp_timeMeasure S).of_le_mul (c := C)
          ((((hg_m.comp ℱ.measurable_fst_predictable).stronglyMeasurable.mul
            hv.isStronglyPredictable).mono ℱ.predictable_le_prod).aestronglyMeasurable)
          (.of_forall fun p ↦ by
            dsimp only [Function.uncurry]
            rw [norm_mul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hg_b p.1) (norm_nonneg _))⟩
  have hb1_bi := h_mul_bi hf'_det_m Cf' hCf'0 hf'_det_bdd hxp_bi
  have hb2_bi := h_mul_bi hf_det_m CfM hCfM_pos hf_det_bdd hx.brownianIntegrable_drift
  have hb_p_bi : BrownianIntegrable ℱ P b_p := hb1_bi.add hb2_bi
  have hσ_p_bi : BrownianIntegrable ℱ P σ_p :=
    h_mul_bi hf_det_m CfM hCfM_pos hf_det_bdd hx.brownianIntegrable_diffusion
  have hx_p_prod : Function.uncurry x_p =ᵐ[(timeMeasure T).prod P] Function.uncurry x :=
    (Measure.quasiMeasurePreserving_snd.ae hx_p_ind).mono fun ⟨u, _⟩ h ↦ h u
  refine ⟨b_p, σ_p, ?_, ?_, ?_⟩
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_timeMeasure_mem_Ioc T),
      Measure.quasiMeasurePreserving_fst.ae hf'_det_ae, hx_p_prod] with p hp hfp' hxp
    dsimp only [Function.uncurry, b_p, f'_pred, f_pred] at hfp' hxp ⊢
    rw [hfp', hxp, show f_det p.1 = f (p.1 : ℝ) from by simp [f_det, cap, hp.2]]
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_timeMeasure_mem_Ioc T)] with p hp
    dsimp only [Function.uncurry, σ_p, f_pred]
    rw [show f_det p.1 = f (p.1 : ℝ) from by simp [f_det, cap, hp.2]]
  · refine isBrownianItoProcess_iff.mpr ⟨hx.stronglyMeasurable_init.const_mul _,
      hx.memLp_init.const_mul _, hb_p_bi, hσ_p_bi,
      fun t ↦ (hx.stronglyAdapted t).const_mul _,
      hx.ae_continuous.mono fun ω hcω ↦ ?_, fun t ↦ ?_⟩
    · have hfc : Continuous (fun r : ℝ≥0 ↦ f (min (r : ℝ) T)) := by
        have hm : Continuous (fun r : ℝ≥0 ↦ (⟨min (r : ℝ) T, ⟨le_min r.coe_nonneg T.coe_nonneg,
            min_le_right _ _⟩⟩ : Icc (0 : ℝ) T)) :=
          (NNReal.continuous_coe.min continuous_const).subtype_mk _
        exact (continuousOn_iff_continuous_domRestrict.mp hf_cont).comp hm
      exact hfc.mul hcω
    · let s := min t T
      have hs : s ≤ T := min_le_right t T
      have hmin_coe : (min t T : ℝ) = (s : ℝ) := rfl
      have hxs : x t = x s := (hx_eq t).symm
      have hb_stop : ∀ᵐ ω ∂P, ∫ r, b_p r ω ∂(timeMeasure t) = ∫ r, b_p r ω ∂(timeMeasure s) := by
        rcases le_or_gt t T with htt | htt
        · simp [s, htt]
        · have hs_eq : s = T := min_eq_right htt.le
          filter_upwards with ω
          have h1 : (fun r ↦ b_p r ω) =ᵐ[timeMeasure t]
              (Iic T).indicator (fun r ↦ b_p r ω) :=
            (ae_timeMeasure_mem_Ioc t).mono fun r _ ↦ by
              by_cases hrT : r ≤ T
              · simp [hrT]
              · simp [b_p, f'_pred, f_pred, f'_det, f_det, hrT]
          rw [integral_congr_ae h1, integral_indicator measurableSet_Iic,
            timeMeasure_restrict_Iic_of_le htt.le, hs_eq]
      have hσ_stop : hW.itoIntegral σ_p t =ᵐ[P] hW.itoIntegral σ_p s := by
        rcases le_or_gt t T with htt | htt
        · simp [s, htt]
        · have hs_eq : s = T := min_eq_right htt.le
          have hst : σ_p = fun r ω ↦ if r ≤ T then σ_p r ω else 0 := by
            ext r ω; by_cases hrT : r ≤ T <;> simp [σ_p, f_pred, f_det, hrT]
          have hind := (hW.itoIntegral_indicator_Iic_indist hc hσ_p_bi T).ae_eq_eval t
          rw [← hst] at hind
          exact hind.mono fun ω hω ↦ by
            have hω' : hW.itoIntegral σ_p t ω = hW.itoIntegral σ_p (min t T) ω := hω
            exact hω'
      have hM_mart_zero :
          (fun ω ↦ f s * hW.itoIntegral σx s ω -
            (∫ u, f'_det u * hW.itoIntegral σx u ω ∂(timeMeasure s)) -
            hW.itoIntegral σ_p s ω) =ᵐ[P] 0 := by
        have hint0 := integral_sq_martingale_ac_ibp_zero (hW := hW) hc hs
          hx.brownianIntegrable_diffusion
          hf_ac hf' hf_deriv hf'_det_m ⟨Cf', hCf'0, hf'_det_bdd⟩
          (by filter_upwards [hf'_det_ae] with r hr; exact hr) hf_pred_eq hσ_p_bi
        have hM_s := (hW.memLp_itoIntegral hc hx.brownianIntegrable_diffusion s).const_mul (f s)
        have hC_s := hW.memLp_itoIntegral hc hσ_p_bi s
        have hB_s : MemLp (fun ω ↦ ∫ u, f'_det u * hW.itoIntegral σx u ω ∂(timeMeasure s)) 2 P := by
          let SM : Ω → ℝ := fun ω ↦ sSup ((fun r ↦ |hW.itoIntegral σx r ω|) '' Icc 0 s)
          have hSM_lp := hW.memLp_sSup_abs_itoIntegral hc hx.brownianIntegrable_diffusion s
          have hM_meas : StronglyMeasurable (fun p : ℝ≥0 × Ω ↦
              f'_det p.1 * hW.itoIntegral σx p.1 p.2) :=
            ((hf'_pred_sp.mul (hW.isStronglyPredictable_itoIntegral hc
              hx.brownianIntegrable_diffusion)).mono ℱ.predictable_le_prod)
          have hm_B : StronglyMeasurable
              (fun ω ↦ ∫ u, f'_det u * hW.itoIntegral σx u ω ∂(timeMeasure s)) :=
            (hM_meas : StronglyMeasurable (Function.uncurry fun u ω ↦
              f'_det u * hW.itoIntegral σx u ω)).integral_prod_left (μ := timeMeasure s)
          refine (hSM_lp.const_mul ((s : ℝ) * Cf')).mono hm_B.aestronglyMeasurable ?_
          filter_upwards [hW.ae_continuous_itoIntegral hc hx.brownianIntegrable_diffusion]
            with ω hcM
          have hbd (u : ℝ≥0) (hu : u ∈ Ioc 0 s) :
              ‖f'_det u * hW.itoIntegral σx u ω‖ ≤ Cf' * SM ω := by
            have hle : |hW.itoIntegral σx u ω| ≤ SM ω :=
              le_csSup (isCompact_Icc.image hcM.abs).bddAbove ⟨u, ⟨zero_le, hu.2⟩, rfl⟩
            rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
            exact mul_le_mul (hf'_det_bdd u) hle (abs_nonneg _) hCf'0
          have : IsFiniteMeasure (timeMeasure s) :=
            ⟨by rw [timeMeasure_univ]; exact ENNReal.coe_lt_top⟩
          have hnorm_int : Integrable (fun u ↦ ‖f'_det u * hW.itoIntegral σx u ω‖)
              (timeMeasure s) := by
            refine (integrable_const (Cf' * SM ω)).mono'
              ((hM_meas.comp_measurable (measurable_id.prodMk measurable_const)).norm
                |>.aestronglyMeasurable) ?_
            filter_upwards [ae_timeMeasure_mem_Ioc s] with u hu
            rw [norm_norm]; exact hbd u hu
          have hnB :
              ‖∫ u, f'_det u * hW.itoIntegral σx u ω ∂(timeMeasure s)‖ ≤ (s : ℝ) * Cf' * SM ω :=
            calc ‖∫ u, f'_det u * hW.itoIntegral σx u ω ∂(timeMeasure s)‖
                ≤ ∫ u, ‖f'_det u * hW.itoIntegral σx u ω‖ ∂(timeMeasure s) :=
                  norm_integral_le_integral_norm _
              _ ≤ ∫ _ : ℝ≥0, Cf' * SM ω ∂(timeMeasure s) :=
                  integral_mono_ae hnorm_int (integrable_const _)
                    ((ae_timeMeasure_mem_Ioc s).mono fun u hu ↦ hbd u hu)
              _ = (s : ℝ) * Cf' * SM ω := by
                  rw [integral_const, Measure.real, timeMeasure_univ, ENNReal.coe_toReal,
                    smul_eq_mul]; ring
          exact hnB.trans (by
            rw [Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (by positivity : 0 ≤ (s : ℝ) * Cf')]
            exact mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
        have hsq_ae : (fun ω ↦ (f s * hW.itoIntegral σx s ω -
            (∫ u, f'_det u * hW.itoIntegral σx u ω ∂(timeMeasure s)) -
            hW.itoIntegral σ_p s ω) ^ 2) =ᵐ[P] 0 :=
          (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
            ((hM_s.sub hB_s).sub hC_s).integrable_sq).mp hint0
        exact hsq_ae.mono fun ω hω ↦ sq_eq_zero_iff.mp hω
      let X_canon := hW.itoProcess x₀ bx σx
      have hx_ind_canon : x ≡ᵐ[P] X_canon := hx.indist_itoProcess hc
      have hxp_ind_canon : x_p ≡ᵐ[P] X_canon := hx_p_ind.trans hx_ind_canon
      have hdet_time_s : f'_det =ᵐ[timeMeasure s] fun u : ℝ≥0 ↦ f' (u : ℝ) :=
        hf'_det_ae.filter_mono (ae_mono (by
          rw [← timeMeasure_restrict_Iic_of_le hs]; exact Measure.restrict_le_self))
      have hsplit_int : ∀ᵐ ω ∂P,
          ∫ u, b_p u ω ∂(timeMeasure s) =
            (f s * (x₀ ω + ∫ r, bx r ω ∂(timeMeasure s)) - f 0 * x₀ ω) +
            (∫ u, f'_det u * hW.itoIntegral σx u ω ∂(timeMeasure s)) := by
        filter_upwards [hxp_ind_canon,
          hx.brownianIntegrable_drift.locallyBrownianIntegrable.ae_integrableOn,
          hW.ae_continuous_itoIntegral hc hx.brownianIntegrable_diffusion] with ω hω hbx_int hcM
        let X_w := fun u ↦ x₀ ω + ∫ r, bx r ω ∂(timeMeasure u)
        let M_w := fun u ↦ hW.itoIntegral σx u ω
        have : IsFiniteMeasure (timeMeasure s) :=
          ⟨by rw [timeMeasure_univ]; exact ENNReal.coe_lt_top⟩
        have hM_int : Integrable (fun u ↦ f'_det u * M_w u) (timeMeasure s) := by
          let SM_ω := sSup ((fun r ↦ |M_w r|) '' Icc 0 s)
          have hM_meas : StronglyMeasurable (fun u : ℝ≥0 ↦ f'_det u * M_w u) :=
            ((hf'_pred_sp.mul (hW.isStronglyPredictable_itoIntegral hc
              hx.brownianIntegrable_diffusion)).mono ℱ.predictable_le_prod |>.comp_measurable
              (measurable_id.prodMk measurable_const))
          refine (integrable_const (Cf' * SM_ω)).mono' hM_meas.aestronglyMeasurable ?_
          filter_upwards [ae_timeMeasure_mem_Ioc s] with u hu
          have hle : |M_w u| ≤ SM_ω :=
            le_csSup (isCompact_Icc.image hcM.abs).bddAbove ⟨u, ⟨zero_le, hu.2⟩, rfl⟩
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          exact mul_le_mul (hf'_det_bdd u) hle (abs_nonneg _) hCf'0
        have hbx_s : Integrable (fun u ↦ bx u ω) (timeMeasure s) := by
          rw [timeMeasure_def, ← nnvolume_def]; exact hbx_int s
        let bx_s := fun r : ℝ ↦ bx r.toNNReal ω
        have hbx_ioc : IntegrableOn bx_s (Ioc (0 : ℝ) s) volume := by
          have h1 : Integrable (bx_s ∘ ((↑) : ℝ≥0 → ℝ)) (timeMeasure s) := by
            simpa [Function.comp_def, bx_s, Real.toNNReal_coe] using hbx_s
          rwa [← NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff,
            map_coe_timeMeasure] at h1
        let g_X : ℝ → ℝ := fun u ↦ x₀ ω + ∫ r in Ioc (0 : ℝ) u, bx_s r
        have hX_cont : ContinuousOn g_X (Icc (0 : ℝ) s) := by
          have hac :=
            ((LipschitzWith.const (x₀ ω)).lipschitzOnWith.absolutelyContinuousOnInterval).add
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le s.coe_nonneg).mpr hbx_ioc
              |>.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
          refine (uIcc_of_le s.coe_nonneg ▸ hac.continuousOn).congr fun u hu ↦ ?_
          simp [g_X, intervalIntegral.integral_of_le hu.1]
        have hX_eq (u : ℝ≥0) : g_X (u : ℝ) = X_w u := by
          dsimp only [g_X, X_w]
          rw [integral_timeMeasure_eq_setIntegral u (fun r ↦ bx r ω)]
        have hX_int : Integrable (fun u ↦ f'_det u * X_w u + f (u : ℝ) * bx u ω)
            (timeMeasure s) := by
          obtain ⟨CX, hCX⟩ := (isCompact_Icc.image_of_continuousOn hX_cont).isBounded.exists_norm_le
          let cap_s : ℝ≥0 → Icc (0 : ℝ) s := fun u ↦
            ⟨min (u : ℝ) s, ⟨le_min u.coe_nonneg s.coe_nonneg, min_le_right _ _⟩⟩
          have hcap_s_m : Measurable cap_s :=
            (NNReal.continuous_coe.measurable.min measurable_const).subtype_mk
          have hm1 : AEStronglyMeasurable (fun u : ℝ≥0 ↦ f'_det u * X_w u) (timeMeasure s) := by
            have hcont : Continuous ((Icc (0 : ℝ) s).domRestrict g_X) :=
              continuousOn_iff_continuous_domRestrict.mp hX_cont
            refine ((hf'_det_m.mul (hcont.measurable.comp hcap_s_m)).aestronglyMeasurable).congr ?_
            filter_upwards [ae_timeMeasure_mem_Ioc s] with u hu
            change f'_det u * ((Icc (0 : ℝ) s).domRestrict g_X (cap_s u)) = f'_det u * X_w u
            rw [Set.domRestrict_apply]; dsimp [cap_s]
            rw [min_eq_left (NNReal.coe_le_coe.mpr hu.2), hX_eq u]
          have h1 : Integrable (fun u : ℝ≥0 ↦ f'_det u * X_w u) (timeMeasure s) := by
            refine (integrable_const (Cf' * max CX 0)).mono' hm1 ?_
            filter_upwards [ae_timeMeasure_mem_Ioc s] with u hu
            rw [norm_mul, Real.norm_eq_abs, ← hX_eq u]
            exact mul_le_mul (hf'_det_bdd u)
              ((hCX _ ⟨(u : ℝ), ⟨u.coe_nonneg, hu.2⟩, rfl⟩).trans (le_max_left _ _))
              (norm_nonneg _) hCf'0
          have hm2 : AEStronglyMeasurable (fun u : ℝ≥0 ↦ f (u : ℝ) * bx u ω) (timeMeasure s) :=
            ((hf_det_m.aestronglyMeasurable.congr
              ((ae_timeMeasure_mem_Ioc s).mono fun u hu ↦ by
                simp [f_det, cap, hu.2.trans hs])).mul
              hbx_s.aestronglyMeasurable)
          have h2 : Integrable (fun u : ℝ≥0 ↦ f (u : ℝ) * bx u ω) (timeMeasure s) := by
            refine (hbx_s.norm.const_mul CfM).mono' hm2 ?_
            filter_upwards [ae_timeMeasure_mem_Ioc s] with u hu
            rw [norm_mul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right
              (hCf_all_le _ ⟨u.coe_nonneg, NNReal.coe_le_coe.mpr (hu.2.trans hs)⟩) (norm_nonneg _)
          exact h1.add h2
        have hbp_ae : (fun u ↦ b_p u ω) =ᵐ[timeMeasure s]
            fun u ↦ (f'_det u * X_w u + f (u : ℝ) * bx u ω) + f'_det u * M_w u := by
          filter_upwards [ae_timeMeasure_mem_Ioc s] with u hu
          have huT : u ≤ T := hu.2.trans hs
          dsimp only [b_p, f'_pred, X_w, M_w]
          rw [hf_pred_eq u huT, hω u]
          dsimp only [X_canon]
          rw [hW.itoProcess_apply]
          ring
        have hibp_w := integral_det_ac_ibp_Ioc_loc hs (g₀ := x₀ ω) hf_ac hf_deriv hbx_ioc
        have hdet_int_eq : ∫ u, f'_det u * X_w u + f (u : ℝ) * bx u ω ∂(timeMeasure s) =
            f s * X_w s - f 0 * x₀ ω := by
          have h1 : (fun u : ℝ≥0 ↦ f'_det u * X_w u + f (u : ℝ) * bx u ω) =ᵐ[timeMeasure s]
              fun u ↦ f' (u : ℝ) * X_w u + f (u : ℝ) * bx u ω :=
            hdet_time_s.mono fun u hu ↦ by dsimp only; rw [hu]
          rw [integral_congr_ae h1, integral_timeMeasure_eq_setIntegral, ← hX_eq s]
          refine (setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_).trans hibp_w.symm
          have hrnn : 0 ≤ r := hr.1.le
          have hXr : X_w r.toNNReal = x₀ ω + ∫ u in Ioc (0 : ℝ) r, bx_s u := by
            rw [← hX_eq r.toNNReal, Real.coe_toNNReal r hrnn]
          simp [bx_s, Real.coe_toNNReal r hrnn, hXr]
        rw [integral_congr_ae hbp_ae, integral_add hX_int hM_int, hdet_int_eq]
      filter_upwards [hx_ind_canon, hx.ae_eq_decomp s, hM_mart_zero, hsplit_int,
        hb_stop, hσ_stop] with ω hxc hxdec hM0 hsp hb_st hσ_st
      have hx_s : x s ω = (x₀ ω + ∫ r, bx r ω ∂(timeMeasure s)) + hW.itoIntegral σx s ω := by
        rw [hxdec]
      rw [Pi.zero_apply] at hM0
      rw [hxs, hmin_coe, hx_s, hb_st, hσ_st, hsp]
      linarith

/-- Finite-horizon Carathéodory matrix-vector Itô product rule (`isVecItoProcessOn_matVecMul_ac`):
multiplying an `IsVecItoProcessOn` by an absolutely continuous deterministic matrix function `M`
with `MemDetLinfty` derivative `M'` produces an `IsVecItoProcessOn` with drift
`M' X + M b` and diffusion `M σ`. -/
theorem isVecItoProcessOn_matVecMul_ac {hW : IsFilteredPreBrownianReal ℱ W P}
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {T : ℝ≥0}
    {X₀ : Ω → EuclideanSpace ℝ (Fin d₂)} {b σ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d₂)}
    (hX : IsVecItoProcessOn hW T X₀ b σ X)
    {M M' : ℝ → Matrix (Fin d₁) (Fin d₂) ℝ}
    (hM_ac : AbsolutelyContinuousOnInterval M 0 T) (hM' : MemDetLinfty T M')
    (hM_deriv : ∀ᵐ r ∂volume.restrict (Icc (0 : ℝ) T), HasDerivAt M (M' r) r) :
    IsVecItoProcessOn hW T (fun ω ↦ matVecMul (M 0) (X₀ ω))
      (fun t ω ↦ matVecMul (M' (t : ℝ)) (X t ω) + matVecMul (M (t : ℝ)) (b t ω))
      (fun t ω ↦ matVecMul (M (t : ℝ)) (σ t ω))
      (fun t ω ↦ matVecMul (M (t : ℝ)) (X t ω)) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hM_cont : ContinuousOn M (Icc (0 : ℝ) T) := uIcc_of_le T.coe_nonneg ▸ hM_ac.continuousOn
  have hM_det : MemDetLinfty T M := memDetLinfty_of_continuousOn hM_cont
  have h0_bi : BrownianIntegrable ℱ P (0 : ℝ≥0 → Ω → ℝ) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_zero, MemLp.zero⟩
  let entryCLM (i : Fin d₁) (j : Fin d₂) : Matrix (Fin d₁) (Fin d₂) ℝ →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      1 (fun A ↦ by
        change |A i j| ≤ 1 * ‖A‖
        rw [one_mul]; exact entry_abs_le_norm A i j)
  have h_entry (i : Fin d₁) (j : Fin d₂) :
      AbsolutelyContinuousOnInterval (fun t ↦ M t i j) 0 T ∧
      MemDetLinfty T (fun t ↦ M' t i j) ∧
      ∀ᵐ r ∂volume.restrict (Icc (0 : ℝ) T), HasDerivAt (fun t ↦ M t i j) (M' r i j) r := by
    refine ⟨hM_ac.comp_of_contDiffAt (φ := entryCLM i j) fun _ _ ↦
      (entryCLM i j).contDiff.contDiffAt, ?_, ?_⟩
    · obtain ⟨C, hC0, hC⟩ := hM'.exists_ae_norm_le
      refine (memDetLinfty_iff_exists_ae_norm_le T _).mpr ⟨?_, C, hC0, ?_⟩
      · exact (entryCLM i j).continuous.comp_stronglyMeasurable hM'.1
      · filter_upwards [hC] with r hr
        rw [Real.norm_eq_abs]
        exact (entry_abs_le_norm (M' r) i j).trans hr
    · filter_upwards [hM_deriv] with r hr
      exact (entryCLM i j).hasFDerivAt.comp_hasDerivAt r hr
  have hsum_ito (i : Fin d₁) : ∀ (s : Finset (Fin d₂)),
      ∃ b_s σ_s : ℝ≥0 → Ω → ℝ,
        Function.uncurry b_s =ᵐ[(timeMeasure T).prod P]
          Function.uncurry (fun t ω ↦
            ∑ j ∈ s, (M' (t : ℝ) i j * (X t ω).ofLp j + M (t : ℝ) i j * (b t ω).ofLp j)) ∧
        Function.uncurry σ_s =ᵐ[(timeMeasure T).prod P]
          Function.uncurry (fun t ω ↦ ∑ j ∈ s, M (t : ℝ) i j * (σ t ω).ofLp j) ∧
        IsBrownianItoProcess hW (fun ω ↦ ∑ j ∈ s, M 0 i j * (X₀ ω).ofLp j) b_s σ_s
          (fun t ω ↦ ∑ j ∈ s, M (min t T : ℝ) i j * (X (min t T) ω).ofLp j) := by
    classical
    intro s; induction s using Finset.induction_on with
    | empty =>
      refine ⟨0, 0, .rfl, .rfl,
        isBrownianItoProcess_iff.mpr ⟨stronglyMeasurable_zero, MemLp.zero, h0_bi, h0_bi,
          fun _ ↦ stronglyMeasurable_zero, .of_forall fun _ ↦ continuous_const,
          fun t ↦ ((hW.itoIntegral_zero_indist hc).ae_eq_eval t).mono fun ω hI0 ↦ by
            have hI0' : hW.itoIntegral 0 t ω = 0 := hI0; simp [hI0']⟩⟩
    | @insert k s hks ih =>
      obtain ⟨bs, σs, hbs, hσs, his⟩ := ih
      obtain ⟨bk, σk, hbk, hσk, hik⟩ := hX.2.2.2.2.2 k
      obtain ⟨hfac, hf', hfd⟩ := h_entry i k
      obtain ⟨b_k, σ_k, hb_k, hσ_k, hi_k⟩ :=
        isBrownianItoProcess_det_ac_mul hc hik (fun t ↦ by simp) hfac hf' hfd
      refine ⟨b_k + bs, σ_k + σs, ?_, ?_, ?_⟩
      · filter_upwards [hb_k, hbk, hbs,
          Measure.quasiMeasurePreserving_fst.ae (ae_timeMeasure_mem_Ioc T)] with p h1 h2 h3 hp
        dsimp only [Function.uncurry, Pi.add_apply] at h1 h2 h3 ⊢
        rw [Finset.sum_insert hks, h1, h2, h3, min_eq_left hp.2]
      · filter_upwards [hσ_k, hσk, hσs] with p h1 h2 h3
        dsimp only [Function.uncurry, Pi.add_apply] at h1 h2 h3 ⊢
        rw [Finset.sum_insert hks, h1, h2, h3]
      · convert hi_k.add hc his using 1 <;> ext <;> simp [Finset.sum_insert hks]
  have hY_prog : MemProgressiveL2 ℱ P T (fun t ω ↦ matVecMul (M (t : ℝ)) (X t ω)) :=
    (hX.memContinuousL2 hc).memProgressiveL2.matVecMul hM_det
  refine ⟨hX.memAtTimeL2_init.matVecMul (M 0),
    ((hX.memContinuousL2 hc).memProgressiveL2.matVecMul hM').add
      (hX.memProgressiveL2_drift.matVecMul hM_det),
    hX.memProgressiveL2_diffusion.matVecMul hM_det, hY_prog.1,
    hX.ae_continuousOn.mono fun ω hcX ↦ ?_, fun i ↦ ?_⟩
  · have hM_comp : ContinuousOn (fun t : ℝ≥0 ↦ M (t : ℝ)) (Icc 0 T) :=
      hM_cont.comp NNReal.continuous_coe.continuousOn fun t ht ↦
        ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht.2⟩
    exact continuous_matVecMul.comp_continuousOn (hM_comp.prodMk hcX)
  · obtain ⟨bi, σi, hbi, hσi, hii⟩ := hsum_ito i Finset.univ
    refine ⟨bi, σi, hbi.trans (.of_forall fun p ↦ ?_), hσi.trans (.of_forall fun p ↦ ?_), ?_⟩
    · simp only [Function.uncurry, PiLp.add_apply, matVecMul_apply, Matrix.mulVec, dotProduct,
        Finset.sum_add_distrib]
    · simp only [Function.uncurry, matVecMul_apply, Matrix.mulVec, dotProduct]
    · convert hii using 1 <;> ext <;> simp [matVecMul_apply, Matrix.mulVec, dotProduct]

end ACMatrixIto


end Papers.arxiv_2412_20650

end
