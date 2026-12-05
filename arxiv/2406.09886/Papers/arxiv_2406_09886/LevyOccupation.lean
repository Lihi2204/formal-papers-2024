module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Aurzada, Leif Döring, Helmut H.
   Pitters, "Occupation times and areas derived from random sampling", arXiv:2406.09886,
   https://arxiv.org/abs/2406.09886, DOI: https://doi.org/10.1214/25-aihp1561. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralEquation.HalfLineVolterra
public import Mathlib.Combinatorics.Colex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Volterra Convolution Algebra

This module formalizes the Volterra convolution algebra on `[0, ∞)` used in Section 1.3 and
Section 2.2.1 of Aurzada–Döring–Pitters (`arXiv:2406.09886`), under standard Lean axioms:

- `MeasureTheory.halfLineConv`, `Papers.«arxiv-2406.09886».volConvList`,
  `Papers.«arxiv-2406.09886».finpartitionVolConv`: Volterra convolution on `[0, ∞)`,
  associativity (`halfLineConv_assoc`) and permutation invariance (`volConvList_perm`,
  `finpartitionVolConv_perm`) on locally bounded measurable functions, and multiplicativity under
  the Laplace transform (`laplace_halfLineConv`, `laplace_halfLineConv_one_left`,
  `laplace_volConvList`, `laplace_finpartitionVolConv`).

The Poisson sampling Laplace formula (`eqn:F`) is formalized in `PoissonSampling.lean`, and the
Lévy occupation-time moment theorem (`thm:occupation_time`, `eq:occupation_time`,
`eq:occupation_time_moments`) is proved in `LevyOccupationMoments.lean`.

## Source correspondence

- `occupation_time.tex`: Section 1.3 and Section 2.2.1
  (Volterra convolution identities).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2406_09886

/-! ### 1. Volterra convolution, iterated partition convolutions, and Laplace transforms -/

section VolterraConvolution

private def shearEquiv : ℝ × ℝ ≃ᵐ ℝ × ℝ where
  toFun p := (p.1 + p.2, p.2)
  invFun p := (p.1 - p.2, p.2)
  left_inv p := by simp
  right_inv p := by simp
  measurable_toFun := (measurable_fst.add measurable_snd).prodMk measurable_snd
  measurable_invFun := (measurable_fst.sub measurable_snd).prodMk measurable_snd

private lemma measurePreserving_shearEquiv :
    MeasurePreserving shearEquiv (volume.prod volume) (volume.prod volume) := by
  refine ⟨shearEquiv.measurable, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply shearEquiv.measurable hs,
    ← lintegral_indicator_one (hs.preimage shearEquiv.measurable), ← lintegral_indicator_one hs,
    lintegral_prod_symm (fun p : ℝ × ℝ ↦ (shearEquiv ⁻¹' s).indicator 1 p)
      (measurable_const.indicator (hs.preimage shearEquiv.measurable)).aemeasurable,
    lintegral_prod_symm (fun p : ℝ × ℝ ↦ s.indicator 1 p)
      (measurable_const.indicator hs).aemeasurable]
  refine lintegral_congr fun v ↦ ?_
  have hmp := measurePreserving_add_right (volume : Measure ℝ) v
  have hcomp := hmp.lintegral_comp_emb
    (Homeomorph.addRight v).isClosedEmbedding.measurableEmbedding
    (fun u ↦ s.indicator 1 (u, v))
  refine Eq.trans ?_ hcomp
  refine lintegral_congr fun u ↦ ?_
  by_cases hmem : (u + v, v) ∈ s
  · have hmem' : (u, v) ∈ shearEquiv ⁻¹' s := hmem
    simp [Set.indicator_of_mem hmem', Set.indicator_of_mem hmem]
  · have hmem' : (u, v) ∉ shearEquiv ⁻¹' s := hmem
    simp [Set.indicator_of_notMem hmem', Set.indicator_of_notMem hmem]

/-- Laplace transform of a half-line convolution factors as the product of Laplace transforms. -/
theorem laplace_halfLineConv {q : ℝ} {f g : ℝ → ℝ}
    (hf : IntegrableOn (fun t ↦ Real.exp (-(q * t)) * f t) (Set.Ioi 0))
    (hg : IntegrableOn (fun t ↦ Real.exp (-(q * t)) * g t) (Set.Ioi 0)) :
    IntegrableOn (fun t ↦ Real.exp (-(q * t)) * halfLineConv f g t) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(q * t)) * halfLineConv f g t =
        (∫ u in Set.Ioi (0 : ℝ), Real.exp (-(q * u)) * f u) *
          (∫ v in Set.Ioi (0 : ℝ), Real.exp (-(q * v)) * g v) := by
  let F : ℝ × ℝ → ℝ := fun p ↦ (Real.exp (-(q * p.1)) * f p.1) * (Real.exp (-(q * p.2)) * g p.2)
  let F₁ : ℝ × ℝ → ℝ := (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)).indicator F
  have hF_prod : Integrable F ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioi 0))) :=
    hf.integrable.mul_prod hg.integrable
  have hF₁_int : Integrable F₁ (volume.prod volume) := by
    rw [integrable_indicator_iff (measurableSet_Ioi.prod measurableSet_Ioi)]
    change Integrable F ((volume.prod volume).restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)))
    rwa [← Measure.prod_restrict]
  let G : ℝ × ℝ → ℝ := F₁ ∘ shearEquiv.symm
  have hG_int : Integrable G (volume.prod volume) :=
    (measurePreserving_shearEquiv.symm.integrable_comp_emb
      shearEquiv.symm.measurableEmbedding).mpr hF₁_int
  have hG_slice (t : ℝ) :
      ∫ s, G (t, s) =
        (Set.Ioi (0 : ℝ)).indicator (fun r ↦ Real.exp (-(q * r)) * halfLineConv f g r) t := by
    by_cases ht : 0 < t
    · rw [Set.indicator_of_mem ht]
      have heq : (fun s ↦ G (t, s)) =
          (Set.Ioo 0 t).indicator (fun s ↦ Real.exp (-(q * t)) * (g s * f (t - s))) := by
        ext s
        by_cases hs : s ∈ Set.Ioo 0 t
        · have hmem : shearEquiv.symm (t, s) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) :=
            ⟨sub_pos.mpr hs.2, hs.1⟩
          change F₁ (t - s, s) =
            (Set.Ioo 0 t).indicator (fun s ↦ Real.exp (-(q * t)) * (g s * f (t - s))) s
          have hmem' : (t - s, s) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) := hmem
          rw [Set.indicator_of_mem hs]
          dsimp only [F₁]
          rw [Set.indicator_of_mem hmem']
          dsimp only [F]
          rw [show (Real.exp (-(q * (t - s))) * f (t - s)) * (Real.exp (-(q * s)) * g s) =
              (Real.exp (-(q * (t - s))) * Real.exp (-(q * s))) * (g s * f (t - s)) by ring,
            ← Real.exp_add]
          congr 2; ring
        · have hnmem : (t - s, s) ∉ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) :=
            fun h ↦ hs ⟨h.2, sub_pos.mp h.1⟩
          change F₁ (t - s, s) =
            (Set.Ioo 0 t).indicator (fun s ↦ Real.exp (-(q * t)) * (g s * f (t - s))) s
          dsimp only [F₁]
          rw [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem hs]
      rw [heq, integral_indicator measurableSet_Ioo, integral_const_mul,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le,
        ← halfLineConv_eq_intervalIntegral g f ht.le, halfLineConv_comm]
    · rw [Set.indicator_of_notMem ht]
      have hzero : (fun s ↦ G (t, s)) = 0 := by
        ext s
        have hnmem : (t - s, s) ∉ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) := by
          intro h; have h1 : 0 < t - s := h.1; have h2 : 0 < s := h.2; exact ht (by linarith)
        change F₁ (t - s, s) = 0
        dsimp only [F₁]
        exact Set.indicator_of_notMem hnmem _
      simp [hzero]
  have hI_int :
      IntegrableOn (fun t ↦ Real.exp (-(q * t)) * halfLineConv f g t) (Set.Ioi 0) := by
    have hleft := hG_int.integral_prod_left
    simp_rw [hG_slice] at hleft
    exact (integrable_indicator_iff measurableSet_Ioi).mp hleft
  refine ⟨hI_int, ?_⟩
  calc ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(q * t)) * halfLineConv f g t
      = ∫ t, (Set.Ioi (0 : ℝ)).indicator (fun r ↦ Real.exp (-(q * r)) * halfLineConv f g r) t :=
        (integral_indicator measurableSet_Ioi).symm
    _ = ∫ t, ∫ s, G (t, s) := by simp_rw [← hG_slice]
    _ = ∫ p, G p ∂(volume.prod volume) := (integral_prod G hG_int).symm
    _ = ∫ p, F₁ p ∂(volume.prod volume) := measurePreserving_shearEquiv.symm.integral_comp' F₁
    _ = ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ), F p ∂(volume.prod volume) :=
        integral_indicator (measurableSet_Ioi.prod measurableSet_Ioi)
    _ = (∫ u in Set.Ioi (0 : ℝ), Real.exp (-(q * u)) * f u) *
          (∫ v in Set.Ioi (0 : ℝ), Real.exp (-(q * v)) * g v) := by
        rw [← Measure.prod_restrict]
        exact integral_prod_mul (fun u ↦ Real.exp (-(q * u)) * f u)
          (fun v ↦ Real.exp (-(q * v)) * g v)

/-- Laplace transform of the primitive `t ↦ ∫ s in 0..t, h s` at rate `q > 0`. -/
theorem laplace_halfLineConv_one_left {q : ℝ} (hq : 0 < q) {h : ℝ → ℝ}
    (hh : IntegrableOn (fun t ↦ Real.exp (-(q * t)) * h t) (Set.Ioi 0)) :
    IntegrableOn (fun t ↦ Real.exp (-(q * t)) * ∫ s in (0 : ℝ)..t, h s) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(q * t)) * ∫ s in (0 : ℝ)..t, h s =
        q⁻¹ * ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(q * s)) * h s := by
  have h1 : IntegrableOn (fun t ↦ Real.exp (-(q * t)) * (1 : ℝ)) (Set.Ioi 0) := by
    simpa [mul_one, neg_mul] using integrableOn_exp_mul_Ioi (neg_neg_iff_pos.mpr hq) 0
  have hvol : ∀ t : ℝ, 0 < t →
      halfLineConv (fun _ ↦ (1 : ℝ)) h t = ∫ s in (0 : ℝ)..t, h s := fun t ht ↦ by
    rw [halfLineConv_comm, halfLineConv_eq_intervalIntegral _ _ ht.le]
    simp
  obtain ⟨hint, heq⟩ := laplace_halfLineConv h1 hh
  refine ⟨hint.congr_fun (fun t (ht : 0 < t) ↦ by dsimp only; rw [hvol t ht]) measurableSet_Ioi,
    (setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ by
      rw [hvol t ht]).trans (heq.trans ?_)⟩
  congr 1
  have hexp : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(q * u)) * 1 =
      ∫ u in Set.Ioi (0 : ℝ), Real.exp (-q * u) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [mul_one, neg_mul]
  rw [hexp, integral_exp_mul_Ioi (neg_neg_iff_pos.mpr hq) 0]
  simp only [mul_zero, Real.exp_zero]; ring

private def LocallyBddMeas (f : ℝ → ℝ) : Prop :=
  AEStronglyMeasurable f (volume.restrict (Set.Ioi 0)) ∧
    ∀ T > 0, ∃ C ≥ 0, ∀ t ∈ Set.Ioc 0 T, |f t| ≤ C

private lemma measurePreserving_sub_left_volume (t : ℝ) :
    MeasurePreserving (fun s : ℝ ↦ t - s) volume volume := by
  have h := (measurePreserving_add_left (volume : Measure ℝ) t).comp
    (Measure.measurePreserving_neg (volume : Measure ℝ))
  simpa [Function.comp_def, sub_eq_add_neg] using h

private lemma qmp_sub_left_Ioo (t : ℝ) :
    QuasiMeasurePreserving (fun s ↦ t - s) (volume.restrict (Set.Ioo 0 t))
      (volume.restrict (Set.Ioi 0)) := by
  have hf : Measurable (fun s : ℝ ↦ t - s) := measurable_const.sub measurable_id
  refine ⟨hf.aemeasurable, fun s hs ↦ ?_⟩
  obtain ⟨u, hsu, hu_m, hu0⟩ := exists_measurable_superset_of_null
    (show volume (s ∩ Set.Ioi 0) = 0 by simpa [Measure.restrict_apply₀] using hs)
  have hsub : s ⊆ u ∪ (Set.Ioi (0 : ℝ))ᶜ := fun x hx ↦
    if hx0 : x ∈ Set.Ioi (0 : ℝ) then Or.inl (hsu ⟨hx, hx0⟩) else Or.inr hx0
  refine measure_mono_null hsub ?_
  rw [Measure.map_apply hf (hu_m.union measurableSet_Ioi.compl),
    Measure.restrict_apply ((hu_m.union measurableSet_Ioi.compl).preimage hf)]
  have hsub2 : ((fun r : ℝ ↦ t - r) ⁻¹' (u ∪ (Set.Ioi (0 : ℝ))ᶜ)) ∩ Set.Ioo 0 t ⊆
      (fun r : ℝ ↦ t - r) ⁻¹' u := by
    intro r ⟨hr, hr_ioo⟩
    rcases hr with hru | hrc
    · exact hru
    · exact absurd (sub_pos.mpr hr_ioo.2) hrc
  exact measure_mono_null hsub2
    ((measurePreserving_sub_left_volume t).quasiMeasurePreserving.preimage_null hu0)

private lemma qmp_sub_sum_Ioo (t : ℝ) :
    QuasiMeasurePreserving (fun p : ℝ × ℝ ↦ t - p.1 - p.2)
      (((volume.restrict (Set.Ioo 0 t)).prod (volume.restrict (Set.Ioo 0 t))).restrict
        {p : ℝ × ℝ | p.1 + p.2 < t})
      (volume.restrict (Set.Ioi 0)) := by
  let f : ℝ × ℝ → ℝ := fun p ↦ t - p.1 - p.2
  have hf : Measurable f := (measurable_const.sub measurable_fst).sub measurable_snd
  have hset_lt : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 < t} :=
    measurableSet_lt (measurable_fst.add measurable_snd) measurable_const
  refine ⟨hf.aemeasurable, fun s hs ↦ ?_⟩
  obtain ⟨u, hsu, hu_m, hu0⟩ := exists_measurable_superset_of_null
    (show volume (s ∩ Set.Ioi 0) = 0 by simpa [Measure.restrict_apply₀] using hs)
  have hsub_s : s ⊆ u ∪ (Set.Ioi (0 : ℝ))ᶜ := fun x hx ↦
    if hx0 : x ∈ Set.Ioi (0 : ℝ) then Or.inl (hsu ⟨hx, hx0⟩) else Or.inr hx0
  refine measure_mono_null hsub_s ?_
  rw [Measure.map_apply hf (hu_m.union measurableSet_Ioi.compl),
    Measure.restrict_apply ((hu_m.union measurableSet_Ioi.compl).preimage hf)]
  let φ : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.prodCongr (Homeomorph.subLeft t).toMeasurableEquiv
      (MeasurableEquiv.refl ℝ)).trans shearEquiv.symm
  have hφ_mp : MeasurePreserving φ (volume.prod volume) (volume.prod volume) :=
    measurePreserving_shearEquiv.symm.comp
      ((measurePreserving_sub_left_volume t).prod (MeasurePreserving.id volume))
  have hsub : (f ⁻¹' (u ∪ (Set.Ioi (0 : ℝ))ᶜ)) ∩ {p : ℝ × ℝ | p.1 + p.2 < t} ⊆
      φ ⁻¹' (u ×ˢ Set.univ) := by
    rintro ⟨a, b⟩ ⟨hab, hlt⟩
    have hlt' : a + b < t := hlt
    change (t - a - b, b) ∈ u ×ˢ Set.univ
    rcases hab with hu | hc
    · exact ⟨hu, trivial⟩
    · exact absurd (show 0 < t - a - b by linarith) hc
  have hnull : (volume.prod volume) (φ ⁻¹' (u ×ˢ Set.univ)) = 0 :=
    hφ_mp.quasiMeasurePreserving.preimage_null (by rw [Measure.prod_prod, hu0, zero_mul])
  refine le_antisymm ?_ zero_le
  calc ((volume.restrict (Set.Ioo 0 t)).prod (volume.restrict (Set.Ioo 0 t)))
        ((f ⁻¹' (u ∪ (Set.Ioi (0 : ℝ))ᶜ)) ∩ {p : ℝ × ℝ | p.1 + p.2 < t})
      ≤ (volume.prod volume)
          ((f ⁻¹' (u ∪ (Set.Ioi (0 : ℝ))ᶜ)) ∩ {p : ℝ × ℝ | p.1 + p.2 < t}) := by
        rw [Measure.prod_restrict]; exact Measure.restrict_le_self _
    _ ≤ (volume.prod volume) (φ ⁻¹' (u ×ˢ Set.univ)) := measure_mono hsub
    _ = 0 := hnull

private lemma locallyBddMeas_halfLineConv {f g : ℝ → ℝ} (hf : LocallyBddMeas f)
    (hg : LocallyBddMeas g) : LocallyBddMeas (halfLineConv f g) := by
  have hpiece : ∀ n : ℕ, ∃ H : ℝ → ℝ, Measurable H ∧
      Set.EqOn (halfLineConv f g) H (Set.Ioc 0 ((n : ℝ) + 1)) := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    obtain ⟨Cf, _, hCf⟩ := hf.2 ((n : ℝ) + 1) hn
    obtain ⟨Cg, _, hCg⟩ := hg.2 ((n : ℝ) + 1) hn
    let fN : ℝ → ℝ := (Set.Ioc 0 ((n : ℝ) + 1)).indicator
      (fun x ↦ max (-Cf) (min Cf (hf.1.mk f x)))
    let gN : ℝ → ℝ := (Set.Ioc 0 ((n : ℝ) + 1)).indicator
      (fun x ↦ max (-Cg) (min Cg (hg.1.mk g x)))
    have hfN_m : Measurable fN :=
      (measurable_const.max (measurable_const.min hf.1.stronglyMeasurable_mk.measurable)).indicator
        measurableSet_Ioc
    have hgN_m : Measurable gN :=
      (measurable_const.max (measurable_const.min hg.1.stronglyMeasurable_mk.measurable)).indicator
        measurableSet_Ioc
    let H : ℝ → ℝ := fun t ↦ ∫ s in Set.Ioc 0 ((n : ℝ) + 1), if s ≤ t then fN (t - s) * gN s else 0
    have hH_m : Measurable H := by
      have hjoint : StronglyMeasurable (Function.uncurry fun t s ↦
          if s ≤ t then fN (t - s) * gN s else 0) :=
        Measurable.stronglyMeasurable <|
          Measurable.ite (measurableSet_le measurable_snd measurable_fst)
            ((hfN_m.comp (measurable_fst.sub measurable_snd)).mul (hgN_m.comp measurable_snd))
            measurable_const
      exact hjoint.integral_prod_right'.measurable
    refine ⟨H, hH_m, fun t ht ↦ ?_⟩
    have hae_eq : (fun s ↦ g s * f (t - s)) =ᵐ[volume.restrict (Set.Ioo 0 t)]
        fun s ↦ fN (t - s) * gN s := by
      have hf_ioo : (fun s ↦ f (t - s)) =ᵐ[volume.restrict (Set.Ioo 0 t)]
          fun s ↦ hf.1.mk f (t - s) := (qmp_sub_left_Ioo t).ae_eq_comp hf.1.ae_eq_mk
      have hg_ioo : g =ᵐ[volume.restrict (Set.Ioo 0 t)] hg.1.mk g :=
        ae_restrict_of_ae_restrict_of_subset Set.Ioo_subset_Ioi_self hg.1.ae_eq_mk
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hf_ioo, hg_ioo] with s hs hfs hgs
      have hts_mem : t - s ∈ Set.Ioc 0 ((n : ℝ) + 1) :=
        ⟨sub_pos.mpr hs.2, by linarith [hs.1, ht.2]⟩
      have hs_mem : s ∈ Set.Ioc 0 ((n : ℝ) + 1) := ⟨hs.1, hs.2.le.trans ht.2⟩
      have hfb := abs_le.mp (hCf (t - s) hts_mem)
      have hgb := abs_le.mp (hCg s hs_mem)
      simp only [fN, gN, Set.indicator_of_mem hts_mem, Set.indicator_of_mem hs_mem,
        ← hfs, ← hgs, min_eq_right hfb.2, max_eq_right hfb.1,
        min_eq_right hgb.2, max_eq_right hgb.1]
      ring
    have hH_eq : H t = ∫ s in Set.Ioc 0 t, fN (t - s) * gN s := by
      have hind : ∀ s ∈ Set.Ioc 0 ((n : ℝ) + 1),
          (if s ≤ t then fN (t - s) * gN s else 0) =
            (Set.Ioc 0 t).indicator (fun s ↦ fN (t - s) * gN s) s := fun s hs ↦ by
        by_cases hst : s ≤ t <;> simp [hst, hs.1]
      rw [show H t = ∫ s in Set.Ioc 0 ((n : ℝ) + 1),
            (Set.Ioc 0 t).indicator (fun s ↦ fN (t - s) * gN s) s from
          setIntegral_congr_fun measurableSet_Ioc hind,
        setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_right ht.2)]
    rw [halfLineConv_comm, halfLineConv_eq_intervalIntegral _ _ ht.1.le,
      intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo,
      integral_congr_ae hae_eq, ← integral_Ioc_eq_integral_Ioo, hH_eq]
  choose H hHm hHeq using hpiece
  let H_all : ℝ → ℝ := fun t ↦ if 0 < t then H ⌊t⌋₊ t else 0
  have hH_all_m : Measurable H_all := by
    classical
    intro U hU
    have hpre : H_all ⁻¹' U =
        (⋃ n : ℕ, (Set.Ico (n : ℝ) ((n : ℝ) + 1) ∩ Set.Ioi 0) ∩ (H n ⁻¹' U)) ∪
          (if 0 ∈ U then Set.Iic 0 else ∅) := by
      ext t
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff, H_all]
      by_cases ht : 0 < t
      · simp only [ht, ↓reduceIte, Set.mem_Ioi, and_true]
        refine ⟨fun h ↦ Or.inl ⟨⌊t⌋₊, ⟨⟨Nat.floor_le ht.le, Nat.lt_floor_add_one t⟩, h⟩⟩, ?_⟩
        rintro (⟨n, ⟨hn1, hn2⟩, hHn⟩ | hbad)
        · rwa [show ⌊t⌋₊ = n from (Nat.floor_eq_iff ht.le).mpr ⟨hn1, hn2⟩]
        · split_ifs at hbad with h0
          · exact absurd hbad (not_le_of_gt ht)
          · exact False.elim hbad
      · simp only [ht, ↓reduceIte, Set.mem_Ioi]
        split_ifs with h0
        · exact ⟨fun _ ↦ Or.inr (not_lt.mp ht), fun _ ↦ h0⟩
        · refine ⟨fun h ↦ False.elim (h0 h), ?_⟩
          rintro (⟨_, ⟨_, hfalse⟩, _⟩ | hemp)
          · exact False.elim hfalse
          · exact False.elim hemp
    rw [hpre]
    refine (MeasurableSet.iUnion fun n ↦
      (measurableSet_Ico.inter measurableSet_Ioi).inter (hHm n hU)).union ?_
    split_ifs <;> simp [measurableSet_Iic]
  have haes : AEStronglyMeasurable (halfLineConv f g) (volume.restrict (Set.Ioi 0)) := by
    refine hH_all_m.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hmem : t ∈ Set.Ioc 0 ((⌊t⌋₊ : ℝ) + 1) := ⟨ht, (Nat.lt_floor_add_one t).le⟩
    simpa [H_all, ht] using (hHeq ⌊t⌋₊ hmem).symm
  refine ⟨haes, fun T hT ↦ ?_⟩
  obtain ⟨Cf, hCf0, hCf⟩ := hf.2 T hT
  obtain ⟨Cg, hCg0, hCg⟩ := hg.2 T hT
  refine ⟨Cf * Cg * T, by positivity, fun t ht ↦ ?_⟩
  rw [halfLineConv_comm, halfLineConv_eq_intervalIntegral _ _ ht.1.le,
    intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo]
  have hnorm :
      ‖∫ s in Set.Ioo 0 t, g s * f (t - s)‖ ≤ (Cf * Cg) * volume.real (Set.Ioo 0 t) := by
    have hfin : volume (Set.Ioo 0 t) < ∞ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
    refine norm_setIntegral_le_of_norm_le_const hfin fun s hs ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, mul_comm]
    exact mul_le_mul (hCf (t - s) ⟨sub_pos.mpr hs.2, by linarith [hs.1, ht.2]⟩)
      (hCg s ⟨hs.1, hs.2.le.trans ht.2⟩) (abs_nonneg _) hCf0
  rw [Real.norm_eq_abs] at hnorm
  refine hnorm.trans ?_
  rw [Real.volume_real_Ioo_of_le ht.1.le, sub_zero]
  exact mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hCf0 hCg0)

private lemma halfLineConv_assoc_aux {f g h : ℝ → ℝ} (hf : LocallyBddMeas f)
    (hg : LocallyBddMeas g) (hh : LocallyBddMeas h) {t : ℝ} (ht : 0 ≤ t) :
    halfLineConv (halfLineConv f g) h t = halfLineConv g (halfLineConv f h) t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  let μ := volume.restrict (Set.Ioo 0 t)
  let K : ℝ × ℝ → ℝ := fun p ↦ if p.1 + p.2 < t then f (t - p.1 - p.2) * g p.1 * h p.2 else 0
  let K' : ℝ × ℝ → ℝ := fun p ↦
    if p.1 + p.2 < t then hf.1.mk f (t - p.1 - p.2) * hg.1.mk g p.1 * hh.1.mk h p.2 else 0
  have hK'_m : Measurable K' := Measurable.ite
    (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const)
    (((hf.1.stronglyMeasurable_mk.measurable.comp ((measurable_const.sub measurable_fst).sub
      measurable_snd)).mul (hg.1.stronglyMeasurable_mk.measurable.comp measurable_fst)).mul
      (hh.1.stronglyMeasurable_mk.measurable.comp measurable_snd)) measurable_const
  have hae_K : K =ᵐ[μ.prod μ] K' := by
    have hg_ae : (fun p : ℝ × ℝ ↦ g p.1) =ᵐ[μ.prod μ] fun p ↦ hg.1.mk g p.1 :=
      (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae_eq_comp
        (ae_restrict_of_ae_restrict_of_subset Set.Ioo_subset_Ioi_self hg.1.ae_eq_mk)
    have hh_ae : (fun p : ℝ × ℝ ↦ h p.2) =ᵐ[μ.prod μ] fun p ↦ hh.1.mk h p.2 :=
      (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae_eq_comp
        (ae_restrict_of_ae_restrict_of_subset Set.Ioo_subset_Ioi_self hh.1.ae_eq_mk)
    have hf_ae := (ae_restrict_iff' (measurableSet_lt (measurable_fst.add measurable_snd)
      measurable_const)).mp ((qmp_sub_sum_Ioo t).ae_eq_comp hf.1.ae_eq_mk)
    filter_upwards [hg_ae, hh_ae, hf_ae] with p hgp hhp hfp
    by_cases hlt : p.1 + p.2 < t
    · have hfp' : f (t - p.1 - p.2) = hf.1.mk f (t - p.1 - p.2) := hfp hlt
      simp only [K, K', ite_eq_left hlt, hfp', hgp, hhp]
    · simp only [K, K', ite_eq_right hlt]
  obtain ⟨Cf, hCf0, hCf⟩ := hf.2 t ht_pos
  obtain ⟨Cg, hCg0, hCg⟩ := hg.2 t ht_pos
  obtain ⟨Ch, hCh0, hCh⟩ := hh.2 t ht_pos
  have hK_int : Integrable K (μ.prod μ) := by
    refine Integrable.of_bound (hK'_m.aestronglyMeasurable.congr hae_K.symm) (Cf * Cg * Ch) ?_
    have hmem : ∀ᵐ p ∂(μ.prod μ), p ∈ Set.Ioo 0 t ×ˢ Set.Ioo 0 t :=
      (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioo.prod measurableSet_Ioo)).mpr
        (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with a ha
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with b hb; exact ⟨ha, hb⟩)
    filter_upwards [hmem] with ⟨a, b⟩ ⟨ha, hb⟩
    by_cases hlt : a + b < t
    · rw [Real.norm_eq_abs, show K (a, b) = f (t - a - b) * g a * h b from ite_eq_left hlt,
        abs_mul, abs_mul]
      refine mul_le_mul (mul_le_mul (hCf (t - a - b) ⟨by linarith, by linarith [ha.1, hb.1]⟩)
        (hCg a ⟨ha.1, ha.2.le⟩) (abs_nonneg _) hCf0) (hCh b ⟨hb.1, hb.2.le⟩) (abs_nonneg _)
        (mul_nonneg hCf0 hCg0)
    · rw [show K (a, b) = 0 from ite_eq_right hlt, norm_zero]; positivity
  have hswap := integral_integral_swap (f := fun u s ↦ K (u, s)) hK_int
  have hLHS : (∫ s, ∫ u, K (u, s) ∂μ ∂μ) = halfLineConv (halfLineConv f g) h t := by
    rw [halfLineConv_comm, halfLineConv_eq_intervalIntegral _ _ ht_pos.le,
      intervalIntegral.integral_of_le ht_pos.le, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hsub : Set.Ioo 0 (t - s) ⊆ Set.Ioo 0 t :=
      Set.Ioo_subset_Ioo_right (by linarith [hs.1])
    have heq : Set.EqOn (fun u ↦ K (u, s))
        ((Set.Ioo 0 (t - s)).indicator fun u ↦ g u * f ((t - s) - u) * h s) (Set.Ioo 0 t) := by
      intro u hu
      by_cases hlt : u + s < t
      · have hum : u ∈ Set.Ioo 0 (t - s) := ⟨hu.1, by linarith⟩
        dsimp only [K]
        rw [ite_eq_left hlt, Set.indicator_of_mem hum, show t - u - s = (t - s) - u by ring]
        ring
      · have hum : u ∉ Set.Ioo 0 (t - s) := fun h ↦ hlt (by linarith [h.2])
        dsimp only [K]
        rw [ite_eq_right hlt, Set.indicator_of_notMem hum]
    rw [setIntegral_congr_fun measurableSet_Ioo heq, setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.mpr hsub, integral_mul_const, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (sub_nonneg.mpr hs.2.le),
      ← halfLineConv_eq_intervalIntegral g f (sub_nonneg.mpr hs.2.le), halfLineConv_comm, mul_comm]
  have hRHS : (∫ u, ∫ s, K (u, s) ∂μ ∂μ) = halfLineConv g (halfLineConv f h) t := by
    rw [halfLineConv_eq_intervalIntegral _ _ ht_pos.le,
      intervalIntegral.integral_of_le ht_pos.le, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hsub : Set.Ioo 0 (t - u) ⊆ Set.Ioo 0 t :=
      Set.Ioo_subset_Ioo_right (by linarith [hu.1])
    have heq : Set.EqOn (fun s ↦ K (u, s))
        ((Set.Ioo 0 (t - u)).indicator fun s ↦ g u * (h s * f ((t - u) - s))) (Set.Ioo 0 t) := by
      intro s hs
      by_cases hlt : u + s < t
      · have hsm : s ∈ Set.Ioo 0 (t - u) := ⟨hs.1, by linarith⟩
        dsimp only [K]
        rw [ite_eq_left hlt, Set.indicator_of_mem hsm]
        ring
      · have hsm : s ∉ Set.Ioo 0 (t - u) := fun h ↦ hlt (by linarith [h.2])
        dsimp only [K]
        rw [ite_eq_right hlt, Set.indicator_of_notMem hsm]
    rw [setIntegral_congr_fun measurableSet_Ioo heq, setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.mpr hsub, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (sub_nonneg.mpr hu.2.le),
      ← halfLineConv_eq_intervalIntegral h f (sub_nonneg.mpr hu.2.le), halfLineConv_comm]
  rw [← hLHS, ← hRHS, hswap]

/-- Associativity of half-line convolution on `[0, ∞)` for measurable locally bounded
functions. -/
theorem halfLineConv_assoc {f g h : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioi 0)))
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)))
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Set.Ioi 0)))
    (hf_bdd : ∀ T > 0, ∃ C ≥ 0, ∀ t ∈ Set.Ioc 0 T, |f t| ≤ C)
    (hg_bdd : ∀ T > 0, ∃ C ≥ 0, ∀ t ∈ Set.Ioc 0 T, |g t| ≤ C)
    (hh_bdd : ∀ T > 0, ∃ C ≥ 0, ∀ t ∈ Set.Ioc 0 T, |h t| ≤ C)
    {t : ℝ} (ht : 0 ≤ t) :
    halfLineConv (halfLineConv f g) h t = halfLineConv f (halfLineConv g h) t := by
  have h1 : halfLineConv (halfLineConv f g) h t = halfLineConv (halfLineConv g f) h t := by
    rw [show halfLineConv f g = halfLineConv g f from funext (halfLineConv_comm f g)]
  exact h1.trans (halfLineConv_assoc_aux ⟨hg_meas, hg_bdd⟩ ⟨hf_meas, hf_bdd⟩ ⟨hh_meas, hh_bdd⟩ ht)

/-- Iterated Volterra convolution of a list of functions on `[0, ∞)`. -/
noncomputable def volConvList : List (ℝ → ℝ) → ℝ → ℝ
  | [] => fun _ ↦ 0
  | [f] => f
  | f :: g :: fs => halfLineConv f (volConvList (g :: fs))

/-- Empty list Volterra convolution evaluates to `0`. -/
@[simp] theorem volConvList_nil (t : ℝ) : volConvList [] t = 0 := rfl

/-- Singleton list Volterra convolution is evaluation. -/
@[simp] theorem volConvList_singleton (f : ℝ → ℝ) (t : ℝ) : volConvList [f] t = f t := rfl

/-- Recursive unfolding of `volConvList` on lists of length at least `2`. -/
@[simp] theorem volConvList_cons_cons (f g : ℝ → ℝ) (fs : List (ℝ → ℝ)) (t : ℝ) :
    volConvList (f :: g :: fs) t = halfLineConv f (volConvList (g :: fs)) t := rfl

private lemma locallyBddMeas_volConvList {l : List (ℝ → ℝ)}
    (hl : ∀ f ∈ l, LocallyBddMeas f) : LocallyBddMeas (volConvList l) := by
  match l with
  | [] =>
    exact ⟨aestronglyMeasurable_zero, fun T hT ↦ ⟨0, le_rfl, fun t _ ↦ by simp⟩⟩
  | [f] => exact hl f (by simp)
  | f :: g :: gs =>
    exact locallyBddMeas_halfLineConv (hl f (by simp))
      (locallyBddMeas_volConvList fun u hu ↦ hl u (by simp [hu]))

/-- Permutation invariance of `volConvList` on `[0, ∞)` for measurable locally bounded functions.
-/
theorem volConvList_perm {l₁ l₂ : List (ℝ → ℝ)} (hp : List.Perm l₁ l₂)
    (hm : ∀ f ∈ l₁, AEStronglyMeasurable f (volume.restrict (Set.Ioi 0)))
    (hb : ∀ f ∈ l₁, ∀ T > 0, ∃ C ≥ 0, ∀ t ∈ Set.Ioc 0 T, |f t| ≤ C)
    {t : ℝ} (ht : 0 ≤ t) :
    volConvList l₁ t = volConvList l₂ t := by
  induction hp generalizing t with
  | nil => rfl
  | @cons f l₁ l₂ hp ih =>
    have hm1 : ∀ g ∈ l₁, AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)) :=
      fun g hg ↦ hm g (by simp [hg])
    have hb1 : ∀ g ∈ l₁, ∀ T > 0, ∃ C ≥ 0, ∀ t ∈ Set.Ioc 0 T, |g t| ≤ C :=
      fun g hg ↦ hb g (by simp [hg])
    cases l₁ with
    | nil => rw [hp.nil_eq]
    | cons g₁ gs₁ =>
      obtain ⟨g₂, gs₂, rfl⟩ := List.exists_cons_of_length_eq_add_one
        (by simpa using hp.length_eq.symm : l₂.length = gs₁.length + 1)
      rw [volConvList_cons_cons, volConvList_cons_cons, halfLineConv_apply, halfLineConv_apply]
      refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
      rw [ih hm1 hb1 (sub_nonneg.mpr hs.2)]
  | @swap f g l =>
    have hf : LocallyBddMeas f := ⟨hm f (by simp), hb f (by simp)⟩
    have hg : LocallyBddMeas g := ⟨hm g (by simp), hb g (by simp)⟩
    cases l with
    | nil => exact halfLineConv_comm g f t
    | cons h hs =>
      have hl : LocallyBddMeas (volConvList (h :: hs)) :=
        locallyBddMeas_volConvList fun u hu ↦ ⟨hm u (by simp [hu]), hb u (by simp [hu])⟩
      calc volConvList (g :: f :: h :: hs) t
          = halfLineConv g (halfLineConv f (volConvList (h :: hs))) t := rfl
        _ = halfLineConv (halfLineConv g f) (volConvList (h :: hs)) t :=
            (halfLineConv_assoc hg.1 hf.1 hl.1 hg.2 hf.2 hl.2 ht).symm
        _ = halfLineConv (halfLineConv f g) (volConvList (h :: hs)) t := by
            rw [show halfLineConv g f = halfLineConv f g from funext (halfLineConv_comm g f)]
        _ = halfLineConv f (halfLineConv g (volConvList (h :: hs))) t :=
            halfLineConv_assoc hf.1 hg.1 hl.1 hf.2 hg.2 hl.2 ht
        _ = volConvList (f :: g :: h :: hs) t := rfl
  | @trans l₁ l₂ l₃ hp₁₂ hp₂₃ ih₁₂ ih₂₃ =>
    have hm2 : ∀ g ∈ l₂, AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)) :=
      fun g hg ↦ hm g (hp₁₂.mem_iff.mpr hg)
    have hb2 : ∀ g ∈ l₂, ∀ T > 0, ∃ C ≥ 0, ∀ t ∈ Set.Ioc 0 T, |g t| ≤ C :=
      fun g hg ↦ hb g (hp₁₂.mem_iff.mpr hg)
    exact (ih₁₂ hm hb ht).trans (ih₂₃ hm2 hb2 ht)

/-- Laplace transform of a nonempty `volConvList` equals the product of the individual Laplace
transforms. -/
theorem laplace_volConvList {q : ℝ} {l : List (ℝ → ℝ)} (hl : l ≠ [])
    (hint : ∀ f ∈ l, IntegrableOn (fun t ↦ Real.exp (-(q * t)) * f t) (Set.Ioi 0)) :
    IntegrableOn (fun t ↦ Real.exp (-(q * t)) * volConvList l t) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(q * t)) * volConvList l t =
        (l.map fun f ↦ ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(q * t)) * f t).prod := by
  match l with
  | [] => exact absurd rfl hl
  | [f] =>
    refine ⟨hint f (by simp), ?_⟩
    simp [volConvList_singleton]
  | f :: g :: gs =>
    have hf := hint f (by simp)
    obtain ⟨hrest_int, hrest_eq⟩ :=
      laplace_volConvList (l := g :: gs) (by simp) fun u hu ↦ hint u (by simp [hu])
    obtain ⟨hconv_int, hconv_eq⟩ := laplace_halfLineConv hf hrest_int
    refine ⟨hconv_int, ?_⟩
    simpa [volConvList_cons_cons, List.prod_cons, hrest_eq] using hconv_eq

/-- Iterated Volterra convolution of block functions indexed by a finite partition `ρ` of `Fin m`,
ordered canonically via colexicographic order on `ρ.parts`. -/
noncomputable def finpartitionVolConv {m : ℕ} (ρ : Finpartition (Finset.univ : Finset (Fin m)))
    (F : Finset (Fin m) → ℝ → ℝ) (t : ℝ) : ℝ :=
  volConvList (((ρ.parts.image toColex).sort (· ≤ ·)).map fun B ↦ F (ofColex B)) t

/-- Function-level unfolding of `finpartitionVolConv`. -/
theorem finpartitionVolConv_def {m : ℕ} (ρ : Finpartition (Finset.univ : Finset (Fin m)))
    (F : Finset (Fin m) → ℝ → ℝ) :
    finpartitionVolConv ρ F =
      fun t ↦ volConvList (((ρ.parts.image toColex).sort (· ≤ ·)).map fun B ↦ F (ofColex B)) t :=
  rfl

/-- Evaluation identity for `finpartitionVolConv`. -/
theorem finpartitionVolConv_apply {m : ℕ} (ρ : Finpartition (Finset.univ : Finset (Fin m)))
    (F : Finset (Fin m) → ℝ → ℝ) (t : ℝ) :
    finpartitionVolConv ρ F t =
      volConvList (((ρ.parts.image toColex).sort (· ≤ ·)).map fun B ↦ F (ofColex B)) t := rfl

private lemma finset_sort_colex_perm {m : ℕ} (s : Finset (Finset (Fin m))) :
    List.Perm (((s.image toColex).sort (· ≤ ·)).map ofColex) s.toList := by
  have hnodup₁ : (((s.image toColex).sort (· ≤ ·)).map ofColex).Nodup :=
    ((s.image toColex).sort_nodup _).map ofColex.injective
  have hnodup₂ : s.toList.Nodup := Finset.nodup_toList s
  exact (List.perm_ext_iff_of_nodup hnodup₁ hnodup₂).mpr fun B ↦ by
    simp only [List.mem_map, Finset.mem_sort, Finset.mem_image, Finset.mem_toList]
    exact ⟨fun ⟨_, ⟨A, hA, rfl⟩, hAB⟩ ↦ by simpa [ofColex_toColex] using hAB ▸ hA,
      fun hB ↦ ⟨toColex B, ⟨B, hB, rfl⟩, ofColex_toColex B⟩⟩

/-- For measurable locally bounded block functions, `finpartitionVolConv` agrees on `[0, ∞)` with
the list Volterra convolution in any ordering of `ρ.parts`. -/
theorem finpartitionVolConv_perm {m : ℕ} (ρ : Finpartition (Finset.univ : Finset (Fin m)))
    {F : Finset (Fin m) → ℝ → ℝ} {L : List (Finset (Fin m))}
    (hL : List.Perm L ρ.parts.toList)
    (hm : ∀ B ∈ ρ.parts, AEStronglyMeasurable (F B) (volume.restrict (Set.Ioi 0)))
    (hb : ∀ B ∈ ρ.parts, ∀ T > 0, ∃ C ≥ 0, ∀ t ∈ Set.Ioc 0 T, |F B t| ≤ C)
    {t : ℝ} (ht : 0 ≤ t) :
    finpartitionVolConv ρ F t = volConvList (L.map F) t := by
  have hp : List.Perm ((((ρ.parts.image toColex).sort (· ≤ ·)).map ofColex).map F) (L.map F) :=
    ((finset_sort_colex_perm ρ.parts).trans hL.symm).map F
  have hmap : (((ρ.parts.image toColex).sort (· ≤ ·)).map fun B ↦ F (ofColex B)) =
      (((ρ.parts.image toColex).sort (· ≤ ·)).map ofColex).map F := by
    rw [List.map_map]; rfl
  rw [finpartitionVolConv_apply, hmap]
  refine volConvList_perm hp ?_ ?_ ht
  · intro f hf
    rw [List.mem_map] at hf
    rcases hf with ⟨B, hB, rfl⟩
    exact hm B (Finset.mem_toList.mp ((finset_sort_colex_perm ρ.parts).mem_iff.mp hB))
  · intro f hf
    rw [List.mem_map] at hf
    rcases hf with ⟨B, hB, rfl⟩
    exact hb B (Finset.mem_toList.mp ((finset_sort_colex_perm ρ.parts).mem_iff.mp hB))

/-- Laplace transform of `finpartitionVolConv` for `1 ≤ m` factors over the blocks of `ρ`. -/
theorem laplace_finpartitionVolConv {m : ℕ} (hm : 1 ≤ m)
    (ρ : Finpartition (Finset.univ : Finset (Fin m))) {q : ℝ} {F : Finset (Fin m) → ℝ → ℝ}
    (hint : ∀ B ∈ ρ.parts, IntegrableOn (fun t ↦ Real.exp (-(q * t)) * F B t) (Set.Ioi 0)) :
    IntegrableOn (fun t ↦ Real.exp (-(q * t)) * finpartitionVolConv ρ F t) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(q * t)) * finpartitionVolConv ρ F t =
        ∏ B ∈ ρ.parts, ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(q * t)) * F B t := by
  have hne_u : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hparts_ne : ρ.parts.Nonempty := ρ.parts_nonempty hne_u.ne_empty
  have hl_ne : (((ρ.parts.image toColex).sort (· ≤ ·)).map fun B ↦ F (ofColex B)) ≠ [] := by
    intro h0
    have hcard : ((ρ.parts.image toColex).sort (· ≤ ·)).length = 0 := by
      simpa using congrArg List.length h0
    rw [Finset.length_sort, Finset.card_image_of_injective _ toColex.injective,
      Finset.card_eq_zero] at hcard
    exact hparts_ne.ne_empty hcard
  have hint_l : ∀ f ∈ (((ρ.parts.image toColex).sort (· ≤ ·)).map fun B ↦ F (ofColex B)),
      IntegrableOn (fun t ↦ Real.exp (-(q * t)) * f t) (Set.Ioi 0) := by
    intro f hf
    rw [List.mem_map] at hf
    rcases hf with ⟨B, hB, rfl⟩
    rw [Finset.mem_sort, Finset.mem_image] at hB
    rcases hB with ⟨A, hA, rfl⟩
    simpa [ofColex_toColex] using hint A hA
  obtain ⟨hconv_int, hconv_eq⟩ := laplace_volConvList hl_ne hint_l
  refine ⟨hconv_int, hconv_eq.trans ?_⟩
  rw [List.map_map]
  change ((((ρ.parts.image toColex).sort (· ≤ ·)).map fun B ↦
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(q * t)) * F (ofColex B) t)).prod = _
  rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.sort_eq]
  change ∏ B ∈ ρ.parts.image toColex,
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(q * t)) * F (ofColex B) t = _
  rw [Finset.prod_image (fun _ _ _ _ h ↦ toColex.injective h)]
  simp [ofColex_toColex]

end VolterraConvolution

end Papers.arxiv_2406_09886
