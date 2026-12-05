module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Sanz-Alonso, Omar Al-Ghattas, "A
   First Course in Monte Carlo Methods", arXiv:2405.16359 (v1),
   https://arxiv.org/abs/2405.16359. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Quantile

import PaperLib.Probability.MonteCarlo.RejectionSampling
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Cdf.Density

/-!
# Transformation and Accept/Reject Sampling Methods

Deterministic transport and accept/reject sampling methods:
1. Inverse transformation sampling (`map_quantile_uniformMeasure`, `inverseTransform_hasLaw`)
   and the exponential specialization (`quantile_expMeasure`, `map_one_sub_uniformMeasure`,
   `exponential_inverseTransform_hasLaw`).
2. Proposal-to-target transport (`map_cdf_eq_uniformMeasure`, `map_transportProposal`,
   `transportProposal_hasLaw`).
3. Lower-triangular Knothe--Rosenblatt rearrangement on `Fin d → ℝ` (`krMarginalDensity`,
   `krCondDensity`, `krCondMeasure`, `knotheRosenblattMap`, `knotheRosenblatt_triangular`,
   `knotheRosenblatt_map_uniform`, `knotheRosenblatt_hasLaw`, `knotheRosenblatt_strictMono_coord`).
4. Rejection sampling on general measurable spaces (`rejectionAcceptRatio`,
   `rejectionTrialAcceptEvent`, `rejectionStreamMeasure`, `firstRejectCount`, `firstAcceptTime`,
   `firstAcceptedDraw`): acceptance rate `1 / M`, conditional and stream accepted laws,
   independence across runs, finite-time geometric trial counts with mean `M`, and the curse of
   dimension.
-/

@[expose] public section

namespace Papers.arxiv_2405_16359

open Filter MeasureTheory ProbabilityTheory Set Topology
open TauCeti.Probability (uniformMeasure)
open scoped ENNReal

/-! ### Inverse Transformation Method -/

private lemma uniformMeasure_zero_one_eq_restrict_Ioo :
    uniformMeasure 0 1 = volume.restrict (Ioo (0 : ℝ) 1) := by
  rw [TauCeti.Probability.uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one, one_smul,
    MeasureTheory.restrict_Ioo_eq_restrict_Ioc]

private lemma integrable_of_integral_eq_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : ∫ x, f x ∂μ = 1) : Integrable f μ := by
  by_contra h; have := integral_undef h; linarith

/-- Pushing `Unif(0, 1)` forward by the generalized inverse c.d.f. `μ.quantile` yields `μ`. -/
theorem map_quantile_uniformMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (uniformMeasure 0 1).map μ.quantile = μ := by
  rw [uniformMeasure_zero_one_eq_restrict_Ioo]; exact Measure.map_quantile_volume_Ioo μ

/-- If `U ~ Unif(0, 1)` and `X ~ μ`, then the generalized inverse c.d.f. of `X` applied to `U`
has law `μ`. -/
theorem inverseTransform_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U X : Ω → ℝ} {μ : Measure ℝ}
    (hU : HasLaw U (uniformMeasure 0 1) P) (hX : HasLaw X μ P) :
    HasLaw (fun ω ↦ (P.map X).quantile (U ω)) μ P := by
  have : IsProbabilityMeasure P := hU.isProbabilityMeasure
  have : IsProbabilityMeasure μ := hX.isProbabilityMeasure_iff.mp this
  rw [hX.map_eq]
  exact (HasLaw.mk (Measure.measurable_quantile μ).aemeasurable
    (map_quantile_uniformMeasure μ)).fun_comp hU

/-- The generalized inverse c.d.f. of `expMeasure r` (`r > 0`) on `(0, 1)` is
`u ↦ -(1 / r) * Real.log (1 - u)`. -/
theorem quantile_expMeasure {r u : ℝ} (hr : 0 < r) (hu : u ∈ Ioo (0 : ℝ) 1) :
    (expMeasure r).quantile u = -(1 / r) * Real.log (1 - u) := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  have hx_pos : 0 < -(1 / r) * Real.log (1 - u) := mul_pos_of_neg_of_neg
    (neg_lt_zero.mpr (one_div_pos.mpr hr)) (Real.log_neg h1u (by linarith [hu.1]))
  have hiff : ∀ y : ℝ, (expMeasure r).quantile u ≤ y ↔ -(1 / r) * Real.log (1 - u) ≤ y := fun y ↦ by
    rw [Measure.quantile_le_iff _ hu.1 hu.2, cdf_expMeasure_eq hr y]
    by_cases hy : 0 ≤ y
    · rw [ite_eq_left hy,
        show -(1 / r) * Real.log (1 - u) ≤ y ↔ -(r * y) ≤ Real.log (1 - u) by
          rw [one_div, neg_mul, neg_le, le_inv_mul_iff₀ hr, mul_neg],
        show -(r * y) ≤ Real.log (1 - u) ↔ Real.exp (-(r * y)) ≤ 1 - u by
          rw [← Real.exp_le_exp, Real.exp_log h1u]]
      constructor <;> intro h <;> linarith
    · rw [ite_eq_right hy]
      exact ⟨fun h ↦ absurd h (not_le.mpr hu.1), fun h ↦ absurd (hx_pos.le.trans h) hy⟩
  exact le_antisymm ((hiff _).mpr le_rfl) ((hiff _).mp le_rfl)

/-- Reflection symmetry of `Unif(0, 1)`: pushing forward by `u ↦ 1 - u` preserves the law. -/
theorem map_one_sub_uniformMeasure :
    (uniformMeasure 0 1).map (fun u : ℝ ↦ 1 - u) = uniformMeasure 0 1 := by
  have hmeas : Measurable (fun u : ℝ ↦ 1 - u) := measurable_const.sub measurable_id
  have hvol : Measure.map (fun u : ℝ ↦ 1 - u) (volume : Measure ℝ) = volume := by
    rw [show (fun u : ℝ ↦ 1 - u) = (1 + ·) ∘ Neg.neg by ext u; simp [sub_eq_add_neg],
      ← Measure.map_map (measurable_const_add 1) measurable_neg,
      Measure.map_neg_eq_self volume, map_add_left_eq_self volume 1]
  have hpre : (fun u : ℝ ↦ 1 - u) ⁻¹' Ioo (0 : ℝ) 1 = Ioo 0 1 := by
    ext u; simp only [mem_preimage, mem_Ioo]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [uniformMeasure_zero_one_eq_restrict_Ioo]; conv_lhs => rw [← hpre]
  rw [← Measure.restrict_map hmeas measurableSet_Ioo, hvol]

/-- Inverse transformation sampling for `expMeasure r` (`r > 0`): for `U ~ Unif(0, 1)`, both
`-(1 / r) * Real.log (1 - U)` and `-(1 / r) * Real.log U` have law `expMeasure r`. -/
theorem exponential_inverseTransform_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} {r : ℝ} (hr : 0 < r) (hU : HasLaw U (uniformMeasure 0 1) P) :
    HasLaw (fun ω ↦ -(1 / r) * Real.log (1 - U ω)) (expMeasure r) P ∧
      HasLaw (fun ω ↦ -(1 / r) * Real.log (U ω)) (expMeasure r) P := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hae : (fun u : ℝ ↦ -(1 / r) * Real.log (1 - u)) =ᵐ[uniformMeasure 0 1]
      (expMeasure r).quantile := by
    rw [uniformMeasure_zero_one_eq_restrict_Ioo]
    exact (ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ (quantile_expMeasure hr hu).symm
  have hlaw1 : HasLaw (fun u : ℝ ↦ -(1 / r) * Real.log (1 - u)) (expMeasure r)
      (uniformMeasure 0 1) :=
    ⟨(measurable_const.mul (Real.measurable_log.comp
      (measurable_const.sub measurable_id))).aemeasurable,
      by rw [Measure.map_congr hae, map_quantile_uniformMeasure]⟩
  have h1subU : HasLaw (fun ω ↦ 1 - U ω) (uniformMeasure 0 1) P :=
    (HasLaw.mk (measurable_const.sub measurable_id).aemeasurable
      map_one_sub_uniformMeasure).fun_comp hU
  exact ⟨hlaw1.fun_comp hU, by simpa only [sub_sub_cancel] using hlaw1.fun_comp h1subU⟩

/-! ### Proposal-to-Target Transport -/

/-- Probability integral transform: pushing a probability measure `μ_Z` on `ℝ` with continuous
c.d.f. forward by `cdf μ_Z` yields `Unif(0, 1)`. -/
theorem map_cdf_eq_uniformMeasure (μ_Z : Measure ℝ) [IsProbabilityMeasure μ_Z]
    (hcont : Continuous (cdf μ_Z)) : μ_Z.map (cdf μ_Z) = uniformMeasure 0 1 := by
  have : NullSingletonClass μ_Z :=
    ⟨fun x ↦ (Measure.continuousAt_cdf_iff μ_Z x).mp hcont.continuousAt⟩
  rw [Measure.cdf_map_eq_volume_restrict μ_Z, uniformMeasure_zero_one_eq_restrict_Ioo,
    MeasureTheory.restrict_Ioo_eq_restrict_Icc]

/-- Measure-level transport from a proposal `μ_Z` with continuous c.d.f. to any target `μ_X`. -/
theorem map_transportProposal (μ_Z μ_X : Measure ℝ) [IsProbabilityMeasure μ_Z]
    [IsProbabilityMeasure μ_X] (hcont : Continuous (cdf μ_Z)) :
    μ_Z.map (μ_X.quantile ∘ cdf μ_Z) = μ_X := by
  rw [← Measure.map_map (Measure.measurable_quantile μ_X) (cdf μ_Z).mono.measurable,
    map_cdf_eq_uniformMeasure μ_Z hcont, map_quantile_uniformMeasure μ_X]

/-- Transport from a proposal variable `Z` (with continuous c.d.f.) to a target variable `X`:
`F_X⁻ (F_Z (Z))` has the same distribution as `X`. -/
theorem transportProposal_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z X : Ω → ℝ} {μ_Z μ_X : Measure ℝ}
    (hZ : HasLaw Z μ_Z P) (hX : HasLaw X μ_X P) (hcont : Continuous (cdf μ_Z)) :
    HasLaw (fun ω ↦ (P.map X).quantile (cdf (P.map Z) (Z ω))) μ_X P := by
  have : IsProbabilityMeasure μ_Z := hZ.isProbabilityMeasure_iff.mp ‹_›
  rw [hZ.map_eq]
  exact inverseTransform_hasLaw
    ((HasLaw.mk (cdf μ_Z).mono.measurable.aemeasurable
      (map_cdf_eq_uniformMeasure μ_Z hcont)).fun_comp hZ) hX

/-! ### Knothe--Rosenblatt Rearrangement -/

private noncomputable def lastEquiv (m : ℕ) : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)

private lemma lastEquiv_symm_eq_snoc {m : ℕ} (t : ℝ) (y : Fin m → ℝ) :
    (lastEquiv m).symm (t, y) = Fin.snoc (α := fun _ ↦ ℝ) y t := by
  ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;>
    simp [lastEquiv, MeasurableEquiv.piFinSuccAbove, ← Fin.succAbove_last]

private lemma measurable_snoc {m : ℕ} :
    Measurable (fun q : (Fin m → ℝ) × ℝ ↦ (Fin.snoc (α := fun _ ↦ ℝ) q.1 q.2)) :=
  (show (fun q : (Fin m → ℝ) × ℝ ↦ (Fin.snoc (α := fun _ ↦ ℝ) q.1 q.2)) =
      (lastEquiv m).symm ∘ Prod.swap by ext ⟨y, t⟩ i; simp [lastEquiv_symm_eq_snoc]) ▸
    (lastEquiv m).symm.measurable.comp measurable_swap

/-- Marginal density on `Fin m → ℝ` obtained by integrating out the last coordinate of `f`,
defaulting to `1` on the null set of non-integrable slices so strict positivity holds everywhere. -/
noncomputable def krMarginalDensity {m : ℕ} (f : (Fin (m + 1) → ℝ) → ℝ) (y : Fin m → ℝ) : ℝ :=
  if (∫⁻ t : ℝ, ENNReal.ofReal (f (Fin.snoc (α := fun _ ↦ ℝ) y t))) < ∞ then
    (∫⁻ t : ℝ, ENNReal.ofReal (f (Fin.snoc (α := fun _ ↦ ℝ) y t))).toReal
  else 1

/-- Conditional density of the last coordinate given prefix `y : Fin m → ℝ`, defaulting to the
standard Gaussian density on the null set of non-integrable or zero-integral slices. -/
noncomputable def krCondDensity {m : ℕ} (f : (Fin (m + 1) → ℝ) → ℝ) (y : Fin m → ℝ) (t : ℝ) : ℝ :=
  if (∫⁻ s : ℝ, ENNReal.ofReal (f (Fin.snoc (α := fun _ ↦ ℝ) y s))) < ∞ ∧
      0 < (∫⁻ s : ℝ, ENNReal.ofReal (f (Fin.snoc (α := fun _ ↦ ℝ) y s))).toReal then
    f (Fin.snoc (α := fun _ ↦ ℝ) y t) /
      (∫⁻ s : ℝ, ENNReal.ofReal (f (Fin.snoc (α := fun _ ↦ ℝ) y s))).toReal
  else gaussianPDFReal 0 1 t

/-- Conditional probability measure on `ℝ` for the last coordinate given prefix `y : Fin m → ℝ`. -/
noncomputable def krCondMeasure {m : ℕ} (f : (Fin (m + 1) → ℝ) → ℝ) (y : Fin m → ℝ) : Measure ℝ :=
  volume.withDensity fun t ↦ ENNReal.ofReal (krCondDensity f y t)

/-- Recursive lower-triangular Knothe--Rosenblatt rearrangement map `T : (Fin d → ℝ) → (Fin d → ℝ)`
sending `Unif(0, 1)^d` to the probability measure with strictly positive density `f`. -/
noncomputable def knotheRosenblattMap :
    ∀ {d : ℕ}, ((Fin d → ℝ) → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)
  | 0, _, _ => Fin.elim0
  | m + 1, f, u =>
      let y := knotheRosenblattMap (krMarginalDensity f) (Fin.init u)
      Fin.snoc (α := fun _ ↦ ℝ) y ((krCondMeasure f y).quantile (u (Fin.last m)))

/-- Unfolding equation for `knotheRosenblattMap` in dimension `m + 1`. -/
theorem knotheRosenblattMap_succ {m : ℕ} (f : (Fin (m + 1) → ℝ) → ℝ) (u : Fin (m + 1) → ℝ) :
    knotheRosenblattMap f u =
      Fin.snoc (α := fun _ ↦ ℝ) (knotheRosenblattMap (krMarginalDensity f) (Fin.init u))
        ((krCondMeasure f (knotheRosenblattMap (krMarginalDensity f) (Fin.init u))).quantile
          (u (Fin.last m))) := rfl

private lemma lintegral_snoc_pos {m : ℕ} {f : (Fin (m + 1) → ℝ) → ℝ}
    (hf_m : Measurable f) (hf_pos : ∀ x, 0 < f x) (y : Fin m → ℝ) :
    0 < ∫⁻ t : ℝ, ENNReal.ofReal (f (Fin.snoc (α := fun _ ↦ ℝ) y t)) := by
  have hm : Measurable fun t : ℝ ↦ ENNReal.ofReal (f (Fin.snoc (α := fun _ ↦ ℝ) y t)) :=
    (hf_m.comp (measurable_snoc.comp (measurable_const.prodMk measurable_id))).ennreal_ofReal
  refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
  obtain ⟨t, ht⟩ := ((lintegral_eq_zero_iff hm).mp h0).exists
  exact (ENNReal.ofReal_pos.mpr (hf_pos (Fin.snoc (α := fun _ ↦ ℝ) y t))).ne' ht

private lemma krMarginal_props {m : ℕ} {f : (Fin (m + 1) → ℝ) → ℝ}
    (hf_m : Measurable f) (hf_pos : ∀ x, 0 < f x) (hf_int : ∫ x, f x = 1) :
    Measurable (krMarginalDensity f) ∧ (∀ y, 0 < krMarginalDensity f y) ∧
      (∫ y : Fin m → ℝ, krMarginalDensity f y = 1) ∧
      (∀ᵐ y : Fin m → ℝ ∂volume,
        (∫⁻ t : ℝ, ENNReal.ofReal (f (Fin.snoc (α := fun _ ↦ ℝ) y t))) < ∞) ∧
      Measurable (krCondMeasure f) ∧ (∀ y, IsProbabilityMeasure (krCondMeasure f y)) ∧
      (∀ y, NullSingletonClass (krCondMeasure f y)) ∧
      (∀ y, (krCondMeasure f y).quantile 1 = 0) := by
  have hf_lint : ∫⁻ x, ENNReal.ofReal (f x) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one hf_int)
      (.of_forall fun x ↦ (hf_pos x).le), hf_int, ENNReal.ofReal_one]
  have hmp_symm : MeasurePreserving (lastEquiv m).symm (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)).symm
  have hcomp_m : Measurable fun q : ℝ × (Fin m → ℝ) ↦ ENNReal.ofReal (f ((lastEquiv m).symm q)) :=
    (hf_m.comp (lastEquiv m).symm.measurable).ennreal_ofReal
  set G : (Fin m → ℝ) → ℝ≥0∞ := fun y ↦
    ∫⁻ t : ℝ, ENNReal.ofReal (f (Fin.snoc (α := fun _ ↦ ℝ) y t))
  have hG_eq : G = fun y ↦ ∫⁻ t : ℝ, ENNReal.ofReal (f ((lastEquiv m).symm (t, y))) :=
    funext fun y ↦ by simp only [G, lastEquiv_symm_eq_snoc]
  have hG_m : Measurable G := hG_eq ▸ hcomp_m.lintegral_prod_left'
  have hG_int : ∫⁻ y : Fin m → ℝ, G y = 1 := by
    rw [← hf_lint, ← hmp_symm.lintegral_comp_emb (lastEquiv m).symm.measurableEmbedding
      (fun x ↦ ENNReal.ofReal (f x)), hG_eq, lintegral_prod_symm _ hcomp_m.aemeasurable]
  have hG_ae : ∀ᵐ y : Fin m → ℝ ∂volume, G y < ∞ :=
    ae_lt_top hG_m (hG_int.symm ▸ ENNReal.one_lt_top).ne
  have hmarg_m : Measurable (krMarginalDensity f) :=
    Measurable.ite (measurableSet_lt hG_m measurable_const) hG_m.ennreal_toReal measurable_const
  have hmarg_pos : ∀ y, 0 < krMarginalDensity f y := fun y ↦ by
    unfold krMarginalDensity; split_ifs with hlt
    · exact ENNReal.toReal_pos (lintegral_snoc_pos hf_m hf_pos y).ne' hlt.ne
    · exact zero_lt_one
  have hmarg_lint : ∫⁻ y : Fin m → ℝ, ENNReal.ofReal (krMarginalDensity f y) = 1 := by
    rw [← hG_int]; refine lintegral_congr_ae (hG_ae.mono fun y hy ↦ ?_)
    dsimp only [krMarginalDensity, G] at hy ⊢; rw [ite_eq_left hy, ENNReal.ofReal_toReal hy.ne]
  have hmarg_int : ∫ y : Fin m → ℝ, krMarginalDensity f y = 1 :=
    ENNReal.ofReal_eq_one.mp <| hmarg_lint ▸ ofReal_integral_eq_lintegral_ofReal
      ⟨hmarg_m.aestronglyMeasurable, by
        simp_rw [HasFiniteIntegral, fun y ↦ Real.eNorm_eq_ofReal (hmarg_pos y).le, hmarg_lint]
        exact ENNReal.one_lt_top⟩ (.of_forall fun y ↦ (hmarg_pos y).le)
  have hcond_m : Measurable fun q : (Fin m → ℝ) × ℝ ↦ krCondDensity f q.1 q.2 :=
    Measurable.ite
      ((measurableSet_lt (hG_m.comp measurable_fst) measurable_const).inter
        (measurableSet_lt measurable_const (hG_m.ennreal_toReal.comp measurable_fst)))
      ((hf_m.comp measurable_snoc).div (hG_m.ennreal_toReal.comp measurable_fst))
      ((measurable_gaussianPDFReal 0 1).comp measurable_snd)
  have hcond_pos : ∀ y t, 0 < krCondDensity f y t := fun y t ↦ by
    unfold krCondDensity; split_ifs with h
    · exact div_pos (hf_pos _) h.2
    · exact gaussianPDFReal_pos 0 (v := 1) t one_ne_zero
  have hν_prob : ∀ y, IsProbabilityMeasure (krCondMeasure f y) := fun y ↦ by
    unfold krCondMeasure; by_cases hy : G y < ∞
    · have hy_pos := ENNReal.toReal_pos (lintegral_snoc_pos hf_m hf_pos y).ne' hy.ne
      refine ⟨?_⟩; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        show (fun t ↦ ENNReal.ofReal (krCondDensity f y t)) = fun t ↦
          (ENNReal.ofReal (G y).toReal)⁻¹ * ENNReal.ofReal (f (Fin.snoc (α := fun _ ↦ ℝ) y t)) by
          ext t; dsimp only [krCondDensity, G] at hy hy_pos ⊢
          rw [ite_eq_left ⟨hy, hy_pos⟩, ENNReal.ofReal_div_of_pos hy_pos, ENNReal.div_eq_inv_mul],
        lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hy_pos).ne'),
        ENNReal.ofReal_toReal hy.ne]
      exact ENNReal.inv_mul_cancel (lintegral_snoc_pos hf_m hf_pos y).ne' hy.ne
    · rw [show (fun t ↦ ENNReal.ofReal (krCondDensity f y t)) = fun t ↦ gaussianPDF 0 1 t by
          ext t; dsimp only [krCondDensity, G] at hy ⊢
          rw [ite_eq_right (fun h : _ ∧ _ ↦ hy h.1), gaussianPDF_def],
        ← gaussianReal_of_var_ne_zero 0 one_ne_zero]; infer_instance
  refine ⟨hmarg_m, hmarg_pos, hmarg_int, hG_ae,
    measurable_withDensity (f := fun y t ↦ ENNReal.ofReal (krCondDensity f y t))
      hcond_m.ennreal_ofReal, hν_prob,
    fun y ↦ ⟨fun x ↦ withDensity_absolutelyContinuous volume _ (measure_singleton x)⟩, fun y ↦ ?_⟩
  have := hν_prob y
  have hstrict := TauCeti.Probability.strictMono_cdf_of_eq_withDensity (μ := krCondMeasure f y) rfl
    (hcond_m.comp (measurable_const.prodMk measurable_id)).aemeasurable (hcond_pos y)
  have hemp : {x : ℝ | 1 ≤ cdf (krCondMeasure f y) x} = ∅ := eq_empty_of_forall_notMem
    fun x hx ↦ not_lt.mpr hx ((hstrict (lt_add_one x)).trans_le (cdf_le_one _ _))
  rw [Measure.quantile_def, hemp, Real.sInf_empty]

private lemma measurable_quantile_family_real {α : Type*} [MeasurableSpace α]
    (ν : α → Measure ℝ) (hν : Measurable ν)
    (hprob : ∀ a, IsProbabilityMeasure (ν a)) (h1 : ∀ a, (ν a).quantile 1 = 0) :
    Measurable fun q : α × ℝ ↦ (ν q.1).quantile q.2 := by
  let clamp : ℝ → Ioo (0 : ℝ) 1 := fun u ↦
    if h : u ∈ Ioo (0 : ℝ) 1 then ⟨u, h⟩ else ⟨1 / 2, by norm_num⟩
  have hclamp : Measurable clamp := Measurable.subtype_mk <|
    (show (fun u : ℝ ↦ (clamp u : ℝ)) = fun u ↦ if u ∈ Ioo (0 : ℝ) 1 then u else 1 / 2 by
      ext u; simp only [clamp]; split_ifs <;> rfl) ▸
      Measurable.ite measurableSet_Ioo measurable_id measurable_const
  refine (show (fun q : α × ℝ ↦ (ν q.1).quantile q.2) =
      fun q ↦ if q.2 ∈ Ioo (0 : ℝ) 1 then (ν q.1).quantile (clamp q.2) else 0 by
    ext ⟨a, u⟩; by_cases hu : u ∈ Ioo (0 : ℝ) 1
    · rw [ite_eq_left hu]; simp only [clamp, dite_eq_left hu]
    · rw [ite_eq_right hu]
      rcases le_or_gt u 0 with h0 | h0
      · exact Measure.quantile_of_nonpos (ν a) h0
      · rcases lt_or_ge u 1 with hlt | hge
        · exact absurd ⟨h0, hlt⟩ hu
        · exact (eq_or_lt_of_le hge).elim (fun h ↦ h ▸ h1 a) (Measure.quantile_of_one_lt (ν a))) ▸
    Measurable.ite (measurableSet_Ioo.preimage measurable_snd)
      ((Measure.measurable_quantile_cdf_family ν hν hprob).comp
        (measurable_fst.prodMk (hclamp.comp measurable_snd))) measurable_const

private lemma kr_one_step_pushforward {m : ℕ} {f : (Fin (m + 1) → ℝ) → ℝ}
    (hf_m : Measurable f) (hf_pos : ∀ x, 0 < f x) (hf_int : ∫ x, f x = 1) :
    let Φ : (Fin m → ℝ) × ℝ → Fin (m + 1) → ℝ :=
      fun yt ↦ Fin.snoc (α := fun _ ↦ ℝ) yt.1 ((krCondMeasure f yt.1).quantile yt.2)
    Measurable Φ ∧
      ((volume.withDensity fun y : Fin m → ℝ ↦ ENNReal.ofReal (krMarginalDensity f y)).prod
        (uniformMeasure 0 1)).map Φ =
      volume.withDensity fun x : Fin (m + 1) → ℝ ↦ ENNReal.ofReal (f x) := by
  intro Φ
  obtain ⟨hmarg_m, _, _, hG_ae, hν_m, hν_prob, _, hν_q1⟩ := krMarginal_props hf_m hf_pos hf_int
  have hΦ_m : Measurable Φ := measurable_snoc.comp (measurable_fst.prodMk
    (measurable_quantile_family_real (krCondMeasure f) hν_m hν_prob hν_q1))
  refine ⟨hΦ_m, Measure.ext fun s hs ↦ ?_⟩
  have hmp_symm : MeasurePreserving (lastEquiv m).symm (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)).symm
  rw [Measure.map_apply hΦ_m hs, withDensity_apply _ hs, ← lintegral_indicator_one (hΦ_m hs),
    lintegral_prod _ (measurable_one.indicator (hΦ_m hs)).aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ hmarg_m.ennreal_ofReal
      ((measurable_one.indicator (hΦ_m hs)).lintegral_prod_right'),
    ← lintegral_indicator hs, ← hmp_symm.lintegral_comp_emb (lastEquiv m).symm.measurableEmbedding
      (s.indicator fun x ↦ ENNReal.ofReal (f x)),
    lintegral_prod_symm
      (fun a ↦ s.indicator (fun x ↦ ENNReal.ofReal (f x)) ((lastEquiv m).symm a))
      ((hf_m.ennreal_ofReal.indicator hs).comp (lastEquiv m).symm.measurable).aemeasurable]
  refine lintegral_congr_ae (hG_ae.mono fun y hy ↦ ?_); dsimp only [Pi.mul_apply]
  have := hν_prob y; set A : Set ℝ := {t : ℝ | Fin.snoc (α := fun _ ↦ ℝ) y t ∈ s}
  have hA_m : MeasurableSet A := (measurable_snoc.comp (measurable_const.prodMk measurable_id)) hs
  have hy_pos := ENNReal.toReal_pos (lintegral_snoc_pos hf_m hf_pos y).ne' hy.ne
  rw [show ∫⁻ u : ℝ, (Φ ⁻¹' s).indicator 1 (y, u) ∂(uniformMeasure 0 1) = (krCondMeasure f y) A by
      rw [show (fun u : ℝ ↦ (Φ ⁻¹' s).indicator (1 : (Fin m → ℝ) × ℝ → ℝ≥0∞) (y, u)) =
            fun u ↦ A.indicator 1 ((krCondMeasure f y).quantile u) by
            ext u; by_cases hmem :
              Fin.snoc (α := fun _ ↦ ℝ) y ((krCondMeasure f y).quantile u) ∈ s <;>
              simp [Φ, A, hmem],
        ← lintegral_map (measurable_one.indicator hA_m)
          (Measure.measurable_quantile (krCondMeasure f y)),
        map_quantile_uniformMeasure (krCondMeasure f y), lintegral_indicator_one hA_m],
    krCondMeasure, withDensity_apply _ hA_m, ← lintegral_indicator hA_m,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne]
  refine lintegral_congr fun t ↦ ?_; rw [lastEquiv_symm_eq_snoc]
  by_cases ht : Fin.snoc (α := fun _ ↦ ℝ) y t ∈ s
  · rw [indicator_of_mem (show t ∈ A from ht), indicator_of_mem ht]
    dsimp only [krMarginalDensity, krCondDensity]
    rw [ite_eq_left hy, ite_eq_left ⟨hy, hy_pos⟩, ← ENNReal.ofReal_mul hy_pos.le,
      mul_div_cancel₀ _ hy_pos.ne']
  · rw [indicator_of_notMem (show t ∉ A from ht), indicator_of_notMem ht, mul_zero]

/-- Lower-triangularity of `knotheRosenblattMap`: coordinate `i` depends only on inputs `j ≤ i`. -/
theorem knotheRosenblatt_triangular {d : ℕ} (f : (Fin d → ℝ) → ℝ) {u v : Fin d → ℝ} (i : Fin d)
    (h : ∀ j : Fin d, j ≤ i → u j = v j) :
    knotheRosenblattMap f u i = knotheRosenblattMap f v i := by
  induction d with
  | zero => exact i.elim0
  | succ m ih =>
    revert h; refine Fin.lastCases (fun h ↦ by rw [funext fun j ↦ h j (Fin.le_last j)])
      (fun j h ↦ ?_) i
    simp only [knotheRosenblattMap_succ, Fin.snoc_castSucc]
    exact ih (krMarginalDensity f) j fun k hk ↦ h k.castSucc (Fin.castSucc_le_castSucc_iff.mpr hk)

private lemma kr_measurable_and_map {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf_m : Measurable f) (hf_pos : ∀ x, 0 < f x) (hf_int : ∫ x, f x = 1) :
    Measurable (knotheRosenblattMap f) ∧
      (Measure.pi fun _ : Fin d ↦ uniformMeasure 0 1).map (knotheRosenblattMap f) =
        volume.withDensity fun x : Fin d → ℝ ↦ ENNReal.ofReal (f x) := by
  induction d with
  | zero =>
    have hvol : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac Fin.elim0 :=
      Measure.pi_of_empty _ Fin.elim0
    have hf0 : f Fin.elim0 = 1 := by simpa [hvol] using hf_int
    refine ⟨measurable_const, Measure.ext fun s hs ↦ ?_⟩
    rw [Measure.pi_of_empty (fun _ : Fin 0 ↦ uniformMeasure 0 1) Fin.elim0,
      show knotheRosenblattMap f = fun _ ↦ Fin.elim0 from rfl,
      Measure.map_apply measurable_const hs, Measure.dirac_apply' _ (measurable_const hs),
      withDensity_apply _ hs, hvol, ← lintegral_indicator hs, lintegral_dirac]
    by_cases h0 : (Fin.elim0 : Fin 0 → ℝ) ∈ s <;> simp [h0, hf0]
  | succ m ih =>
    obtain ⟨hmarg_m, hmarg_pos, hmarg_int, _, _, _, _, _⟩ := krMarginal_props hf_m hf_pos hf_int
    obtain ⟨hprev_m, hprev_map⟩ := ih hmarg_m hmarg_pos hmarg_int
    obtain ⟨hstep_m, hstep_map⟩ := kr_one_step_pushforward hf_m hf_pos hf_int
    have hsplit_mp : MeasurePreserving (fun u : Fin (m + 1) → ℝ ↦ (Fin.init u, u (Fin.last m)))
        (Measure.pi fun _ : Fin (m + 1) ↦ uniformMeasure 0 1)
        ((Measure.pi fun _ : Fin m ↦ uniformMeasure 0 1).prod (uniformMeasure 0 1)) :=
      (show Prod.swap ∘ (lastEquiv m) = fun u : Fin (m + 1) → ℝ ↦ (Fin.init u, u (Fin.last m)) by
        ext u <;> simp [lastEquiv, MeasurableEquiv.piFinSuccAbove, Fin.init]) ▸
      (Measure.measurePreserving_swap (μ := uniformMeasure 0 1)
        (ν := Measure.pi fun _ : Fin m ↦ uniformMeasure 0 1)).comp
        (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ uniformMeasure 0 1) (Fin.last m))
    have hfactor : knotheRosenblattMap f =
        (fun yt : (Fin m → ℝ) × ℝ ↦
          Fin.snoc (α := fun _ ↦ ℝ) yt.1 ((krCondMeasure f yt.1).quantile yt.2)) ∘
          (Prod.map (knotheRosenblattMap (krMarginalDensity f)) (id : ℝ → ℝ)) ∘
          (fun u : Fin (m + 1) → ℝ ↦ (Fin.init u, u (Fin.last m))) :=
      funext fun u ↦ knotheRosenblattMap_succ f u
    have hpm : Measurable (Prod.map (knotheRosenblattMap (krMarginalDensity f)) (id : ℝ → ℝ)) :=
      hprev_m.prodMap measurable_id
    refine ⟨hfactor ▸ hstep_m.comp (hpm.comp hsplit_mp.measurable), ?_⟩
    rw [hfactor, ← Measure.map_map hstep_m (hpm.comp hsplit_mp.measurable),
      ← Measure.map_map hpm hsplit_mp.measurable, hsplit_mp.map_eq,
      ← Measure.map_prod_map _ _ hprev_m measurable_id, Measure.map_id, hprev_map, hstep_map]

/-- Measurability of `knotheRosenblattMap f` for a measurable, strictly positive density `f`. -/
theorem measurable_knotheRosenblattMap {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf_m : Measurable f) (hf_pos : ∀ x, 0 < f x) (hf_int : ∫ x, f x = 1) :
    Measurable (knotheRosenblattMap f) := (kr_measurable_and_map hf_m hf_pos hf_int).1

/-- Transport via `knotheRosenblattMap f`: pushing `Unif(0, 1)^d` forward yields the target
distribution with strictly positive probability density `f`. -/
theorem knotheRosenblatt_map_uniform {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf_m : Measurable f) (hf_pos : ∀ x, 0 < f x) (hf_int : ∫ x, f x = 1) :
    (Measure.pi fun _ : Fin d ↦ uniformMeasure 0 1).map (knotheRosenblattMap f) =
      volume.withDensity fun x : Fin d → ℝ ↦ ENNReal.ofReal (f x) :=
  (kr_measurable_and_map hf_m hf_pos hf_int).2

/-- Random-variable form of Knothe--Rosenblatt transport: if `U ~ Unif(0, 1)^d`, then
`knotheRosenblattMap f (U ω)` has the target distribution with density `f`. -/
theorem knotheRosenblatt_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {f : (Fin d → ℝ) → ℝ} {U : Ω → Fin d → ℝ}
    (hf_m : Measurable f) (hf_pos : ∀ x, 0 < f x) (hf_int : ∫ x, f x = 1)
    (hU : HasLaw U (Measure.pi fun _ : Fin d ↦ uniformMeasure 0 1) P) :
    HasLaw (fun ω ↦ knotheRosenblattMap f (U ω))
      (volume.withDensity fun x : Fin d → ℝ ↦ ENNReal.ofReal (f x)) P :=
  (HasLaw.mk (measurable_knotheRosenblattMap hf_m hf_pos hf_int).aemeasurable
    (knotheRosenblatt_map_uniform hf_m hf_pos hf_int)).fun_comp hU

/-- Strict coordinatewise monotonicity of `knotheRosenblattMap f` on `(0, 1)`. -/
theorem knotheRosenblatt_strictMono_coord {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf_m : Measurable f) (hf_pos : ∀ x, 0 < f x) (hf_int : ∫ x, f x = 1)
    (u : Fin d → ℝ) (i : Fin d) :
    StrictMonoOn (fun t : ℝ ↦ knotheRosenblattMap f (Function.update u i t) i) (Ioo 0 1) := by
  induction d with
  | zero => exact i.elim0
  | succ m ih =>
    obtain ⟨hmarg_m, hmarg_pos, hmarg_int, _, _, hν_prob, hν_noAtom, _⟩ :=
      krMarginal_props hf_m hf_pos hf_int
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [show (fun t : ℝ ↦
            knotheRosenblattMap f (Function.update u (Fin.last m) t) (Fin.last m)) =
          (krCondMeasure f (knotheRosenblattMap (krMarginalDensity f) (Fin.init u))).quantile by
        ext t; simp only [knotheRosenblattMap_succ, Fin.snoc_last, Function.update_self,
          show Fin.init (Function.update u (Fin.last m) t) = Fin.init u from
            funext fun k ↦ by simp [Fin.init]]]
      have := hν_prob (knotheRosenblattMap (krMarginalDensity f) (Fin.init u))
      have := hν_noAtom (knotheRosenblattMap (krMarginalDensity f) (Fin.init u))
      exact Measure.strictMonoOn_quantile_of_noAtoms _
    · rw [show (fun t : ℝ ↦
            knotheRosenblattMap f (Function.update u j.castSucc t) j.castSucc) =
          fun t ↦ knotheRosenblattMap (krMarginalDensity f) (Function.update (Fin.init u) j t) j by
        ext t; simp only [knotheRosenblattMap_succ, Fin.snoc_castSucc,
          show Fin.init (Function.update u j.castSucc t) = Function.update (Fin.init u) j t by
            ext k; by_cases hkj : k = j
            · subst hkj; simp [Fin.init]
            · simp [Fin.init, Function.update_of_ne (fun h ↦ hkj (Fin.castSucc_injective m h)),
                Function.update_of_ne hkj]]]
      exact ih hmarg_m hmarg_pos hmarg_int (Fin.init u) j

/-- Coordinatewise monotonicity of `knotheRosenblattMap f` on `(0, 1)`. -/
theorem knotheRosenblatt_monotone_coord {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf_m : Measurable f) (hf_pos : ∀ x, 0 < f x) (hf_int : ∫ x, f x = 1)
    (u : Fin d → ℝ) (i : Fin d) :
    MonotoneOn (fun t : ℝ ↦ knotheRosenblattMap f (Function.update u i t) i) (Ioo 0 1) :=
  (knotheRosenblatt_strictMono_coord hf_m hf_pos hf_int u i).monotoneOn

/-! ### Rejection Sampling -/

section RejectionSamplingDefs

variable {E : Type*}

/-- Pointwise acceptance probability `f(x) / (M * g(x))` (taking value `0` when `g(x) = 0`). -/
noncomputable def rejectionAcceptRatio (f g : E → ℝ) (M : ℝ) (x : E) : ℝ := f x / (M * g x)

/-- Definitional unfolding of `rejectionAcceptRatio`. -/
@[simp]
theorem rejectionAcceptRatio_apply (f g : E → ℝ) (M : ℝ) (x : E) :
    rejectionAcceptRatio f g M x = f x / (M * g x) := rfl

/-- Single-trial acceptance event `{(z, u) : E × ℝ | 0 ≤ u ≤ f(z) / (M g(z))}`. -/
def rejectionTrialAcceptEvent (f g : E → ℝ) (M : ℝ) : Set (E × ℝ) :=
  {p | 0 ≤ p.2 ∧ p.2 ≤ rejectionAcceptRatio f g M p.1}

/-- Membership characterization for `rejectionTrialAcceptEvent`. -/
@[simp]
theorem mem_rejectionTrialAcceptEvent {f g : E → ℝ} {M : ℝ} {p : E × ℝ} :
    p ∈ rejectionTrialAcceptEvent f g M ↔ 0 ≤ p.2 ∧ p.2 ≤ f p.1 / (M * g p.1) := Iff.rfl

/-- Number of rejected proposals before the first acceptance along `ω : ℕ → E × ℝ` (`0` if none). -/
noncomputable def firstRejectCount (f g : E → ℝ) (M : ℝ) (ω : ℕ → E × ℝ) : ℕ :=
  @dite _ (∃ k : ℕ, ω k ∈ rejectionTrialAcceptEvent f g M) (Classical.propDecidable _)
    (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ 0)

/-- Number of iterations (1-indexed) until the first accepted proposal along `ω : ℕ → E × ℝ`. -/
noncomputable def firstAcceptTime (f g : E → ℝ) (M : ℝ) (ω : ℕ → E × ℝ) : ℕ :=
  firstRejectCount f g M ω + 1

/-- The first accepted sample produced by the rejection sampling loop along `ω : ℕ → E × ℝ`. -/
noncomputable def firstAcceptedDraw (f g : E → ℝ) (M : ℝ) (ω : ℕ → E × ℝ) : E :=
  (ω (firstRejectCount f g M ω)).1

private lemma firstRejectCount_eq_iff_of_exists {f g : E → ℝ} {M : ℝ} {ω : ℕ → E × ℝ}
    (h : ∃ m : ℕ, ω m ∈ rejectionTrialAcceptEvent f g M) (k : ℕ) :
    firstRejectCount f g M ω = k ↔
      (∀ j < k, ω j ∉ rejectionTrialAcceptEvent f g M) ∧
        ω k ∈ rejectionTrialAcceptEvent f g M := by
  classical
  simp only [firstRejectCount, dite_eq_left h]; rw [Nat.find_eq_iff]; tauto

end RejectionSamplingDefs

section RejectionSampling

variable {E : Type*} [MeasurableSpace E]

/-- Law of an i.i.d. infinite stream of proposal-threshold pairs `(Z_k, U_k) ~ μ_g × Unif(0, 1)`. -/
noncomputable def rejectionStreamMeasure (μ : Measure E) (g : E → ℝ) : Measure (ℕ → E × ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦
    (μ.withDensity fun x ↦ ENNReal.ofReal (g x)).prod (uniformMeasure 0 1)

private lemma isProb_withDensity {μ : Measure E} {h : E → ℝ}
    (hh_nn : ∀ x, 0 ≤ h x) (hh_int : ∫ x, h x ∂μ = 1) :
    IsProbabilityMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (h x)) := ⟨by
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one hh_int)
      (.of_forall hh_nn), hh_int, ENNReal.ofReal_one]⟩

private lemma uniformMeasure_zero_one_Icc_zero {c : ℝ} (hc1 : c ≤ 1) :
    uniformMeasure 0 1 {u : ℝ | 0 ≤ u ∧ u ≤ c} = ENNReal.ofReal c := by
  rw [TauCeti.Probability.uniformMeasure_apply, sub_zero, ENNReal.ofReal_one, inv_one, one_mul,
    show {u : ℝ | 0 ≤ u ∧ u ≤ c} ∩ Ioc (0 : ℝ) 1 = Ioc 0 c by
      ext u; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioc]
      exact ⟨fun ⟨⟨_, h⟩, h0, _⟩ ↦ ⟨h0, h⟩, fun ⟨h0, h⟩ ↦ ⟨⟨h0.le, h⟩, h0, h.trans hc1⟩⟩,
    Real.volume_Ioc, sub_zero]

private lemma measurableSet_accept {f g : E → ℝ} (M : ℝ) (hf_m : Measurable f)
    (hg_m : Measurable g) : MeasurableSet (rejectionTrialAcceptEvent f g M) :=
  (measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd ((hf_m.div (measurable_const.mul hg_m)).comp measurable_fst))

private lemma ennreal_one_sub_inv {M : ℝ} (hM : 0 < M) :
    1 - (ENNReal.ofReal M)⁻¹ = ENNReal.ofReal (1 - 1 / M) := by
  rw [← ENNReal.ofReal_inv_of_pos hM, one_div, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub 1 (inv_nonneg.mpr hM.le)]

private lemma measurableSet_firstHit {f g : E → ℝ} (M : ℝ) (hf_m : Measurable f)
    (hg_m : Measurable g) (n : ℕ) {S : Set (E × ℝ)} (hS : MeasurableSet S) :
    MeasurableSet {ω : ℕ → E × ℝ |
      (∀ j < n, ω j ∉ rejectionTrialAcceptEvent f g M) ∧ ω n ∈ S} :=
  (show {ω : ℕ → E × ℝ | (∀ j < n, ω j ∉ rejectionTrialAcceptEvent f g M) ∧ ω n ∈ S} =
      (⋂ j : ℕ, ⋂ (_ : j < n), (fun ω : ℕ → E × ℝ ↦ ω j) ⁻¹' (rejectionTrialAcceptEvent f g M)ᶜ) ∩
        ((fun ω : ℕ → E × ℝ ↦ ω n) ⁻¹' S) by ext ω; simp) ▸
    (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      (measurableSet_accept M hf_m hg_m).compl.preimage (measurable_pi_apply j)).inter
      (hS.preimage (measurable_pi_apply n))

private lemma measurable_firstRejectCount {f g : E → ℝ} (M : ℝ)
    (hf_m : Measurable f) (hg_m : Measurable g) : Measurable (firstRejectCount f g M) := by
  have hA := measurableSet_accept M hf_m hg_m
  refine measurable_to_countable' fun k ↦ ?_
  cases k with
  | zero =>
    refine (show firstRejectCount f g M ⁻¹' {0} = ((fun ω : ℕ → E × ℝ ↦ ω 0) ⁻¹'
        rejectionTrialAcceptEvent f g M) ∪
        ⋂ m : ℕ, (fun ω : ℕ → E × ℝ ↦ ω m) ⁻¹' (rejectionTrialAcceptEvent f g M)ᶜ by
      ext ω; simp only [mem_preimage, mem_singleton_iff, mem_union, mem_iInter, mem_compl_iff]
      by_cases h : ∃ m, ω m ∈ rejectionTrialAcceptEvent f g M
      · rw [firstRejectCount_eq_iff_of_exists h 0]
        exact ⟨fun h0 ↦ Or.inl h0.2, fun h' ↦ ⟨fun _ hj ↦ absurd hj (Nat.not_lt_zero _),
          h'.elim id fun hall ↦ let ⟨m, hm⟩ := h; absurd hm (hall m)⟩⟩
      · simp only [firstRejectCount, dite_eq_right h, true_iff]; push Not at h; exact Or.inr h) ▸
      (hA.preimage (measurable_pi_apply 0)).union
        (MeasurableSet.iInter fun m ↦ hA.compl.preimage (measurable_pi_apply m))
  | succ k =>
    refine (show firstRejectCount f g M ⁻¹' {k + 1} =
        {ω | (∀ j < k + 1, ω j ∉ rejectionTrialAcceptEvent f g M) ∧
          ω (k + 1) ∈ rejectionTrialAcceptEvent f g M} by
      ext ω; simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq]
      by_cases h : ∃ m, ω m ∈ rejectionTrialAcceptEvent f g M
      · exact firstRejectCount_eq_iff_of_exists h (k + 1)
      · simp only [firstRejectCount, dite_eq_right h]; push Not at h
        exact ⟨fun h0 ↦ absurd h0.symm (Nat.succ_ne_zero k),
          fun ⟨_, hk⟩ ↦ absurd hk (h (k + 1))⟩) ▸ measurableSet_firstHit M hf_m hg_m (k + 1) hA

private lemma measurable_firstAcceptedDraw {f g : E → ℝ} (M : ℝ)
    (hf_m : Measurable f) (hg_m : Measurable g) : Measurable (firstAcceptedDraw f g M) := fun B hB ↦
  (show firstAcceptedDraw f g M ⁻¹' B =
      ⋃ k : ℕ, (firstRejectCount f g M ⁻¹' {k}) ∩ ((fun ω : ℕ → E × ℝ ↦ (ω k).1) ⁻¹' B) by
    ext ω; simp only [mem_preimage, firstAcceptedDraw, mem_iUnion, mem_inter_iff, mem_singleton_iff]
    exact ⟨fun h ↦ ⟨firstRejectCount f g M ω, rfl, h⟩, fun ⟨k, hk, hB⟩ ↦ hk ▸ hB⟩) ▸
  MeasurableSet.iUnion fun k ↦ (measurable_firstRejectCount M hf_m hg_m
    (measurableSet_singleton k)).inter (hB.preimage (measurable_fst.comp (measurable_pi_apply k)))

/-- Any rejection-sampling envelope constant `M` between normalized densities satisfies `1 ≤ M`. -/
theorem one_le_rejectionEnvelope {μ : Measure E} {f g : E → ℝ} {M : ℝ}
    (hf_int : ∫ x, f x ∂μ = 1) (hg_int : ∫ x, g x ∂μ = 1) (hbound : ∀ x, f x ≤ M * g x) :
    1 ≤ M := by
  have hle := integral_mono (integrable_of_integral_eq_one hf_int)
    ((integrable_of_integral_eq_one hg_int).const_mul M) hbound
  rwa [hf_int, integral_const_mul, hg_int, mul_one] at hle

/-- Joint probability that a single draw `(Z, U) ~ μ_g × Unif(0, 1)` falls in a measurable set `A`
and is accepted equals `(ENNReal.ofReal M)⁻¹ * μ_f A`. -/
theorem rejectionSampling_jointAccept_eq {μ : Measure E} {f g : E → ℝ} {M : ℝ}
    (hf_m : Measurable f) (hg_m : Measurable g) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hg_int : ∫ x, g x ∂μ = 1) (hM : 0 < M) (hbound : ∀ x, f x ≤ M * g x)
    {A : Set E} (hA : MeasurableSet A) :
    ((μ.withDensity fun x ↦ ENNReal.ofReal (g x)).prod (uniformMeasure 0 1))
        (rejectionTrialAcceptEvent f g M ∩ A ×ˢ univ) =
      (ENNReal.ofReal M)⁻¹ * (μ.withDensity fun x ↦ ENNReal.ofReal (f x)) A := by
  have := isProb_withDensity hg_nn hg_int
  have hrat_m : Measurable fun x ↦ ENNReal.ofReal (f x / (M * g x)) :=
    (hf_m.div (measurable_const.mul hg_m)).ennreal_ofReal
  rw [Measure.prod_apply ((measurableSet_accept M hf_m hg_m).inter (hA.prod MeasurableSet.univ)),
    show (fun x ↦ uniformMeasure 0 1
        (Prod.mk x ⁻¹' (rejectionTrialAcceptEvent f g M ∩ A ×ˢ univ))) =
      A.indicator (fun x ↦ ENNReal.ofReal (f x / (M * g x))) by
      ext x; by_cases hx : x ∈ A
      · rw [indicator_of_mem hx, show Prod.mk x ⁻¹' (rejectionTrialAcceptEvent f g M ∩ A ×ˢ univ) =
            {u : ℝ | 0 ≤ u ∧ u ≤ f x / (M * g x)} by ext u; simp [hx]]
        refine uniformMeasure_zero_one_Icc_zero ?_
        by_cases hgx : g x = 0
        · simp [hgx]
        · exact (div_le_one (mul_pos hM (lt_of_le_of_ne (hg_nn x) (Ne.symm hgx)))).mpr (hbound x)
      · rw [indicator_of_notMem hx,
          show Prod.mk x ⁻¹' (rejectionTrialAcceptEvent f g M ∩ A ×ˢ univ) = ∅ by ext u; simp [hx],
          measure_empty],
    lintegral_indicator hA,
    setLIntegral_withDensity_eq_setLIntegral_mul _ hg_m.ennreal_ofReal hrat_m hA,
    withDensity_apply _ hA, ← lintegral_const_mul _ hf_m.ennreal_ofReal]
  refine setLIntegral_congr_fun hA fun x _ ↦ ?_; dsimp only [Pi.mul_apply]
  by_cases hgx : g x = 0
  · simp [hgx, le_antisymm (by simpa [hgx] using hbound x) (hf_nn x)]
  · rw [← ENNReal.ofReal_mul (hg_nn x), ← ENNReal.ofReal_inv_of_pos hM,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hM.le)]
    congr 1; field_simp [hgx, hM.ne']

section RejectionSamplingMain

variable {μ : Measure E} {f g : E → ℝ} {M : ℝ}
variable (hf_m : Measurable f) (hg_m : Measurable g) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
variable (hf_int : ∫ x, f x ∂μ = 1) (hg_int : ∫ x, g x ∂μ = 1)
variable (hM : 0 < M) (hbound : ∀ x, f x ≤ M * g x)
include hf_m hg_m hf_nn hg_nn hf_int hg_int hM hbound

private lemma rejectionSampling_acceptMass :
    ((μ.withDensity fun x ↦ ENNReal.ofReal (g x)).prod (uniformMeasure 0 1))
      (rejectionTrialAcceptEvent f g M) = (ENNReal.ofReal M)⁻¹ := by
  have := isProb_withDensity hf_nn hf_int
  simpa [show rejectionTrialAcceptEvent f g M ∩ (univ : Set E) ×ˢ (univ : Set ℝ) =
      rejectionTrialAcceptEvent f g M by ext p; simp, measure_univ] using
    rejectionSampling_jointAccept_eq hf_m hg_m hf_nn hg_nn hg_int hM hbound MeasurableSet.univ

/-- Single-trial rejection-sampling acceptance probability equals `1 / M` (and `1 ≤ M`). -/
theorem rejectionSampling_acceptProb :
    ((μ.withDensity fun x ↦ ENNReal.ofReal (g x)).prod (uniformMeasure 0 1)).real
      (rejectionTrialAcceptEvent f g M) = 1 / M ∧ 1 ≤ M :=
  ⟨by rw [Measure.real,
      rejectionSampling_acceptMass hf_m hg_m hf_nn hg_nn hf_int hg_int hM hbound,
      ENNReal.toReal_inv, ENNReal.toReal_ofReal hM.le, one_div],
    one_le_rejectionEnvelope hf_int hg_int hbound⟩

/-- Exactness of the conditional law in rejection sampling: conditioning `(Z, U) ~ μ_g × Unif(0, 1)`
on acceptance and projecting to the first coordinate recovers `μ_f`. -/
theorem rejectionSampling_acceptedLaw :
    (((μ.withDensity fun x ↦ ENNReal.ofReal (g x)).prod
      (uniformMeasure 0 1))[|rejectionTrialAcceptEvent f g M]).map Prod.fst =
      μ.withDensity fun x ↦ ENNReal.ofReal (f x) := Measure.ext fun A hA ↦ by
  rw [Measure.map_apply measurable_fst hA, show Prod.fst ⁻¹' A = A ×ˢ (univ : Set ℝ) by ext p; simp,
    cond_apply' (hA.prod MeasurableSet.univ),
    rejectionSampling_acceptMass hf_m hg_m hf_nn hg_nn hf_int hg_int hM hbound,
    rejectionSampling_jointAccept_eq hf_m hg_m hf_nn hg_nn hg_int hM hbound hA, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hM).ne'), one_mul]

private lemma stream_hit_cylinder_measure (k : ℕ) {S : Set (E × ℝ)} (hS : MeasurableSet S) :
    rejectionStreamMeasure μ g
        {ω : ℕ → E × ℝ | (∀ j < k, ω j ∉ rejectionTrialAcceptEvent f g M) ∧ ω k ∈ S} =
      (1 - (ENNReal.ofReal M)⁻¹) ^ k *
        ((μ.withDensity fun x ↦ ENNReal.ofReal (g x)).prod (uniformMeasure 0 1)) S := by
  have := isProb_withDensity hg_nn hg_int; have hA := measurableSet_accept M hf_m hg_m
  have hacc := rejectionSampling_acceptMass hf_m hg_m hf_nn hg_nn hf_int hg_int hM hbound
  rw [show {ω : ℕ → E × ℝ | (∀ j < k, ω j ∉ rejectionTrialAcceptEvent f g M) ∧ ω k ∈ S} =
      Set.pi (Finset.range (k + 1) : Set ℕ)
        (fun j ↦ if j < k then (rejectionTrialAcceptEvent f g M)ᶜ else S) by
      ext ω; simp only [mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
      refine ⟨fun ⟨hprev, hk⟩ j hj ↦ ?_, fun h ↦ ⟨fun j hjk ↦ ?_, ?_⟩⟩
      · split_ifs with hlt
        · exact hprev j hlt
        · exact (show j = k by omega) ▸ hk
      · have := h j (by omega); rwa [ite_eq_left hjk] at this
      · have := h k (Nat.lt_succ_self k); rwa [ite_eq_right (lt_irrefl k)] at this,
    rejectionStreamMeasure, Measure.infinitePi_pi _ fun j _ ↦ by split_ifs; exacts [hA.compl, hS],
    Finset.prod_range_succ, ite_eq_right (lt_irrefl k), Finset.prod_congr rfl fun j hj ↦ by
      rw [ite_eq_left (Finset.mem_range.mp hj), prob_compl_eq_one_sub hA, hacc],
    Finset.prod_const, Finset.card_range]

/-- Almost-sure finite termination of rejection sampling along an i.i.d. proposal stream. -/
theorem rejectionSampling_finiteTime :
    ∀ᵐ ω ∂(rejectionStreamMeasure μ g), ∃ k : ℕ, ω k ∈ rejectionTrialAcceptEvent f g M := by
  have := isProb_withDensity hg_nn hg_int
  have hq0 : 0 ≤ 1 - 1 / M :=
    sub_nonneg.mpr ((div_le_one hM).mpr (one_le_rejectionEnvelope hf_int hg_int hbound))
  have hle : ∀ n : ℕ,
      rejectionStreamMeasure μ g {ω | ∀ k : ℕ, ω k ∉ rejectionTrialAcceptEvent f g M} ≤
        ENNReal.ofReal ((1 - 1 / M) ^ n) := fun n ↦
    (measure_mono (show {ω : ℕ → E × ℝ | ∀ k, ω k ∉ rejectionTrialAcceptEvent f g M} ⊆
        {ω | (∀ j < n, ω j ∉ rejectionTrialAcceptEvent f g M) ∧ ω n ∈ univ} from
      fun ω hω ↦ ⟨fun j _ ↦ hω j, mem_univ _⟩)).trans <| by
      rw [stream_hit_cylinder_measure hf_m hg_m hf_nn hg_nn hf_int hg_int hM hbound n
        MeasurableSet.univ, measure_univ, mul_one, ennreal_one_sub_inv hM, ENNReal.ofReal_pow hq0]
  have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((1 - 1 / M) ^ n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 (by have := one_div_pos.mpr hM; linarith))
  rw [ae_iff]; simpa only [not_exists] using
    le_antisymm (ge_of_tendsto htend (Eventually.of_forall hle)) bot_le

/-- Exact target distribution of the first accepted draw produced by the rejection sampling loop. -/
theorem rejectionSampling_firstAcceptedDraw_hasLaw :
    HasLaw (firstAcceptedDraw f g M)
      (μ.withDensity fun x ↦ ENNReal.ofReal (f x)) (rejectionStreamMeasure μ g) := by
  have hdraw_m := measurable_firstAcceptedDraw M hf_m hg_m
  refine ⟨hdraw_m.aemeasurable, Measure.ext fun B hB ↦ ?_⟩; rw [Measure.map_apply hdraw_m hB]
  set E_hit : ℕ → Set (ℕ → E × ℝ) := fun k ↦
    {ω | (∀ j < k, ω j ∉ rejectionTrialAcceptEvent f g M) ∧
      ω k ∈ rejectionTrialAcceptEvent f g M ∩ B ×ˢ univ}
  have hdisj : Pairwise (Function.onFun Disjoint E_hit) := fun i j hij ↦ Set.disjoint_left.mpr
    fun ω hi hj ↦ (lt_or_gt_of_ne hij).elim (fun h ↦ hj.1 i h hi.2.1) (fun h ↦ hi.1 j h hj.2.1)
  have hae_eq : (firstAcceptedDraw f g M ⁻¹' B : Set (ℕ → E × ℝ)) =ᵐ[rejectionStreamMeasure μ g]
      ⋃ k : ℕ, E_hit k :=
    (rejectionSampling_finiteTime hf_m hg_m hf_nn hg_nn hf_int hg_int hM hbound).mono fun ω hω ↦ by
      simp only [mem_preimage, firstAcceptedDraw, mem_iUnion, E_hit, mem_ofPred_eq, mem_inter_iff,
        mem_prod, mem_univ, and_true]
      exact ⟨fun hm ↦ let hs := (firstRejectCount_eq_iff_of_exists hω _).mp rfl
          ⟨firstRejectCount f g M ω, hs.1, hs.2, hm⟩,
        fun ⟨k, hmin, hacc, hkB⟩ ↦ by
          rwa [(firstRejectCount_eq_iff_of_exists hω k).mpr ⟨hmin, hacc⟩]⟩
  have hA_m := measurableSet_accept M hf_m hg_m
  have hterm : ∀ k : ℕ, rejectionStreamMeasure μ g (E_hit k) =
      (1 - (ENNReal.ofReal M)⁻¹) ^ k *
        ((ENNReal.ofReal M)⁻¹ * (μ.withDensity fun x ↦ ENNReal.ofReal (f x)) B) := fun k ↦ by
    rw [stream_hit_cylinder_measure hf_m hg_m hf_nn hg_nn hf_int hg_int hM hbound k
      (hA_m.inter (hB.prod MeasurableSet.univ)),
      rejectionSampling_jointAccept_eq hf_m hg_m hf_nn hg_nn hg_int hM hbound hB]
  rw [measure_congr hae_eq, measure_iUnion hdisj fun k ↦
      measurableSet_firstHit M hf_m hg_m k (hA_m.inter (hB.prod MeasurableSet.univ))]
  simp_rw [hterm, ← mul_assoc, ENNReal.tsum_mul_right, ENNReal.tsum_geometric,
    ENNReal.sub_sub_cancel ENNReal.one_ne_top (ENNReal.inv_le_one.mpr
      (ENNReal.one_le_ofReal.mpr (one_le_rejectionEnvelope hf_int hg_int hbound))),
    ENNReal.inv_mul_cancel (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hM).ne'), one_mul]

/-- Independence and exact target marginal law for `N` independent rejection sampling runs. -/
theorem rejectionSampling_indep (N : ℕ) :
    let P_N := Measure.pi fun _ : Fin N ↦ rejectionStreamMeasure μ g
    iIndepFun (fun (n : Fin N) (ω : Fin N → ℕ → E × ℝ) ↦ firstAcceptedDraw f g M (ω n)) P_N ∧
      ∀ n : Fin N, HasLaw (fun ω : Fin N → ℕ → E × ℝ ↦ firstAcceptedDraw f g M (ω n))
        (μ.withDensity fun x ↦ ENNReal.ofReal (f x)) P_N := by
  intro P_N; have := isProb_withDensity hg_nn hg_int
  have : IsProbabilityMeasure (rejectionStreamMeasure μ g) := by
    unfold rejectionStreamMeasure; infer_instance
  exact ⟨iIndepFun_pi (μ := fun _ : Fin N ↦ rejectionStreamMeasure μ g)
      (X := fun _ ↦ firstAcceptedDraw f g M)
      (fun _ ↦ (measurable_firstAcceptedDraw M hf_m hg_m).aemeasurable),
    fun n ↦ (rejectionSampling_firstAcceptedDraw_hasLaw hf_m hg_m hf_nn hg_nn hf_int hg_int hM
      hbound).fun_comp
      (measurePreserving_eval (fun _ : Fin N ↦ rejectionStreamMeasure μ g) n).hasLaw⟩

/-- Exact geometric distribution of `firstRejectCount f g M` with success probability `1 / M`. -/
theorem rejectionSampling_firstRejectCount_hasLaw :
    HasLaw (firstRejectCount f g M)
      (geometricMeasure ⟨1 / M, one_div_nonneg.mpr hM.le,
        (div_le_one hM).mpr (one_le_rejectionEnvelope hf_int hg_int hbound)⟩)
      (rejectionStreamMeasure μ g) := by
  set p : unitInterval := ⟨1 / M, one_div_nonneg.mpr hM.le,
    (div_le_one hM).mpr (one_le_rejectionEnvelope hf_int hg_int hbound)⟩
  have hp_ne : p ≠ 0 := fun hp0 ↦
    (one_div_pos.mpr hM).ne' (congrArg Subtype.val hp0 : (1 / M : ℝ) = 0)
  have hcnt_m := measurable_firstRejectCount M hf_m hg_m
  refine ⟨hcnt_m.aemeasurable, Measure.ext_of_singleton fun k ↦ ?_⟩
  have hae_eq : (firstRejectCount f g M ⁻¹' {k} : Set (ℕ → E × ℝ)) =ᵐ[rejectionStreamMeasure μ g]
      {ω | (∀ j < k, ω j ∉ rejectionTrialAcceptEvent f g M) ∧
        ω k ∈ rejectionTrialAcceptEvent f g M} :=
    (rejectionSampling_finiteTime hf_m hg_m hf_nn hg_nn hf_int hg_int hM hbound).mono
      fun ω hω ↦ firstRejectCount_eq_iff_of_exists hω k
  rw [Measure.map_apply hcnt_m (measurableSet_singleton k), geometricMeasure_singleton hp_ne k,
    measure_congr hae_eq,
    stream_hit_cylinder_measure hf_m hg_m hf_nn hg_nn hf_int hg_int hM hbound k
      (measurableSet_accept M hf_m hg_m),
    rejectionSampling_acceptMass hf_m hg_m hf_nn hg_nn hf_int hg_int hM hbound,
    ennreal_one_sub_inv hM, show (ENNReal.ofReal M)⁻¹ = ENNReal.ofReal (p : ℝ) by
      change (ENNReal.ofReal M)⁻¹ = ENNReal.ofReal (1 / M)
      rw [one_div, ENNReal.ofReal_inv_of_pos hM]]
  change ENNReal.ofReal (1 - (p : ℝ)) ^ k * ENNReal.ofReal (p : ℝ) = _
  rw [← ENNReal.ofReal_pow (sub_nonneg.mpr p.2.2),
    ← ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr p.2.2) k)]

/-- Expected number of iterations until the first accepted proposal equals `M`. -/
theorem rejectionSampling_expectedTrials :
    ∫ ω, (firstAcceptTime f g M ω : ℝ) ∂(rejectionStreamMeasure μ g) = M := by
  set p : unitInterval := ⟨1 / M, one_div_nonneg.mpr hM.le,
    (div_le_one hM).mpr (one_le_rejectionEnvelope hf_int hg_int hbound)⟩
  have hp_ne : p ≠ 0 := fun hp0 ↦
    (one_div_pos.mpr hM).ne' (congrArg Subtype.val hp0 : (1 / M : ℝ) = 0)
  rw [show (fun ω ↦ (firstAcceptTime f g M ω : ℝ)) =
      (fun k : ℕ ↦ (k : ℝ) + 1) ∘ firstRejectCount f g M by ext ω; simp [firstAcceptTime],
    (rejectionSampling_firstRejectCount_hasLaw hf_m hg_m hf_nn hg_nn hf_int hg_int hM
      hbound).integral_comp Measurable.of_discrete.aestronglyMeasurable,
    integral_add_one_geometricMeasure hp_ne]
  exact one_div_one_div M

/-- Curse of dimension for rejection sampling: for `d`-fold product densities `f_d` and `g_d`,
the envelope constant is `M ^ d`, the acceptance probability decays exponentially as `(1 / M) ^ d`,
and the expected number of trials grows exponentially as `M ^ d`. -/
theorem rejectionSampling_curseOfDimension [SigmaFinite μ] (d : ℕ) :
    let μ_d := Measure.pi fun _ : Fin d ↦ μ
    let f_d : (Fin d → E) → ℝ := fun x ↦ ∏ i : Fin d, f (x i)
    let g_d : (Fin d → E) → ℝ := fun x ↦ ∏ i : Fin d, g (x i)
    (∀ x, f_d x ≤ M ^ d * g_d x) ∧
      ((μ_d.withDensity fun x ↦ ENNReal.ofReal (g_d x)).prod (uniformMeasure 0 1)).real
        (rejectionTrialAcceptEvent f_d g_d (M ^ d)) = (1 / M) ^ d ∧
      ∫ ω, (firstAcceptTime f_d g_d (M ^ d) ω : ℝ) ∂(rejectionStreamMeasure μ_d g_d) = M ^ d := by
  intro μ_d f_d g_d
  have hfd_m : Measurable f_d :=
    Finset.measurable_prod _ fun i _ ↦ hf_m.comp (measurable_pi_apply i)
  have hgd_m : Measurable g_d :=
    Finset.measurable_prod _ fun i _ ↦ hg_m.comp (measurable_pi_apply i)
  have hfd_nn : ∀ x, 0 ≤ f_d x := fun x ↦ Finset.prod_nonneg fun i _ ↦ hf_nn (x i)
  have hgd_nn : ∀ x, 0 ≤ g_d x := fun x ↦ Finset.prod_nonneg fun i _ ↦ hg_nn (x i)
  have hfd_int : ∫ x, f_d x ∂μ_d = 1 := by rw [integral_fintype_prod_eq_pow, hf_int, one_pow]
  have hgd_int : ∫ x, g_d x ∂μ_d = 1 := by rw [integral_fintype_prod_eq_pow, hg_int, one_pow]
  have hbound_d : ∀ x, f_d x ≤ M ^ d * g_d x := fun x ↦
    (Finset.prod_le_prod₀ (fun i _ ↦ hf_nn (x i)) (fun i _ ↦ hbound (x i))).trans_eq <| by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hMd : 0 < M ^ d := pow_pos hM d
  exact ⟨hbound_d, by simpa [one_div_pow] using
      (rejectionSampling_acceptProb hfd_m hgd_m hfd_nn hgd_nn hfd_int hgd_int hMd hbound_d).1,
    rejectionSampling_expectedTrials hfd_m hgd_m hfd_nn hgd_nn hfd_int hgd_int hMd hbound_d⟩

end RejectionSamplingMain

end RejectionSampling

end Papers.arxiv_2405_16359
