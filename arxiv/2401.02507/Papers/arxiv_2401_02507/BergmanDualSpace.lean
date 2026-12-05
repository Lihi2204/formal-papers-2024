module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jean-Marcel Tanoh Dje, Felix Ofori, and Benoît F. Sehba, "Boundedness of the Bergman projection on
some weighted mixed norm Lebesgue spaces of the upper-half space", arXiv:2401.02507 (v1),
https://arxiv.org/abs/2401.02507v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2401_02507/README.md. -/

public import Papers.arxiv_2401_02507.BergmanDuality

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Papers.arxiv_2401_02507.WeightedMixedSeq
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.MeasureTheory.Function.Lp.Iterated

/-!
# Topological Dual of Weighted Mixed-Norm Bergman Spaces

Formalization of Proposition 4.5 from Section 4.1 (`ll. 550–554`) of
Jean-Marcel Tanoh Dje, Felix Ofori, and Benoît F. Sehba, *Boundedness of the Bergman projection on
some weighted mixed norm Lebesgue spaces of the upper-half space* (`arXiv:2401.02507v1`,
`main.tex`).

## Main declarations

* `bergmanPairing`, `bergmanPairing_def`, `star_bergmanPairing`,
  `bergmanPairing_eq_integral_prod`, `bergmanPairing_eq_integral_uhpVerticalMeasure`:
  the sesquilinear pairing $\langle f, g \rangle_\alpha = \int_{\mathbb{C}_+} f(z)\overline{g(z)}
  \, dV_\alpha(z)$ and its product-measure representations.
* `memMixedBergman_bergmanKernel`:
  membership of the Bergman kernel slice $w \mapsto K_\beta(w, z)$ in
  $A^{p',q'}_{\omega^{k(1-q')},\alpha}(\mathbb{C}_+)$ when $\alpha + 1 < q'(\beta + 1)$.
* `integrableOn_bergmanPairing`, `norm_bergmanPairing_le`:
  integrability and mixed-norm Hölder bound for $\langle f, g \rangle_\alpha$.
* `exists_unique_bergmanDual_repr`, `bergmanDualEquiv`, `bergmanDualEquiv_apply`,
  `norm_bergmanDualEquiv_le`, `exists_pos_norm_le_norm_bergmanDualEquiv`:
  identification of $(A^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+))^*$ with
  $A^{p',q'}_{\omega^{k(1-q')},\alpha}(\mathbb{C}_+)$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2401.02507v1`):
* Section 4.1 (`ll. 550–554`): `\label{pro:duality}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_02507

noncomputable section

open Complex Filter MeasureTheory Metric Real Set Topology
open scoped ENNReal NNReal

/-! ### 1. Sesquilinear Bergman Pairing and Product-Integral Bridges -/

section SesquilinearPairing

/-- The sesquilinear Bergman pairing
$\langle f, g \rangle_\alpha := \int_{\mathbb{C}_+} f(z)\,\overline{g(z)}\,dV_\alpha(z)$
(`l. 553`). -/
def bergmanPairing (α : ℝ) (f g : ℂ → ℂ) : ℂ :=
  ∫ z in UpperHalfPlane.upperHalfPlaneSet, f z * star (g z) * ((z.im ^ α : ℝ) : ℂ)

/-- Definitional unfolding of `bergmanPairing`. -/
theorem bergmanPairing_def (α : ℝ) (f g : ℂ → ℂ) :
    bergmanPairing α f g =
      ∫ z in UpperHalfPlane.upperHalfPlaneSet, f z * star (g z) * ((z.im ^ α : ℝ) : ℂ) := by
  unfold bergmanPairing; rfl

/-- Conjugate symmetry $\overline{\langle f, g \rangle_\alpha} = \langle g, f \rangle_\alpha$. -/
theorem star_bergmanPairing (α : ℝ) (f g : ℂ → ℂ) :
    star (bergmanPairing α f g) = bergmanPairing α g f := by
  rw [bergmanPairing_def, bergmanPairing_def, Complex.star_def, ← integral_conj]
  refine setIntegral_congr_fun UpperHalfPlane.isOpen_upperHalfPlaneSet.measurableSet fun z _ ↦ ?_
  simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.conj_ofReal]
  ring

private lemma measurable_indicator_Ioi_of_continuousOn {α : Type*} [Zero α] [MeasurableSpace α]
    [TopologicalSpace α] [BorelSpace α] {f : ℝ → α}
    (hf : ContinuousOn f (Set.Ioi 0)) : Measurable ((Set.Ioi (0 : ℝ)).indicator f) :=
  measurable_of_restrict_of_restrict_compl measurableSet_Ioi
    (by convert hf.domRestrict.measurable using 1; ext x; simp [Set.domRestrict])
    (by convert measurable_const (a := (0 : α)) using 1; ext x
        simp [Set.domRestrict, Set.indicator_of_notMem x.2])

private def uhpVerticalDensity (Φ : ℝ → ℝ) (ε : Bool × Bool) (k α : ℝ) (y : ℝ) : ℝ≥0∞ :=
  (Set.Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ ENNReal.ofReal (omegaWeight Φ ε k t * t ^ α)) y

private lemma measurable_uhpVerticalDensity {Φ : ℝ → ℝ} (hΦ : IsGrowthFunction Φ)
    (ε : Bool × Bool) (k α : ℝ) : Measurable (uhpVerticalDensity Φ ε k α) :=
  measurable_indicator_Ioi_of_continuousOn (ENNReal.continuous_ofReal.comp_continuousOn
    (((continuousOn_weightOmega hΦ ε).rpow_const fun _ _ ↦ Or.inl (weightOmega_pos Φ ε _).ne').mul
      (continuousOn_id.rpow_const fun _ hy ↦ Or.inl (Set.mem_Ioi.mp hy).ne')))

private lemma uhpVerticalMeasure_eq_withDensity_uhpVerticalDensity
    (Φ : ℝ → ℝ) (ε : Bool × Bool) (k α : ℝ) :
    uhpVerticalMeasure (omegaWeight Φ ε k) α =
      (volume.restrict (Set.Ioi (0 : ℝ))).withDensity (uhpVerticalDensity Φ ε k α) := by
  rw [uhpVerticalMeasure_def]
  exact withDensity_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun y hy ↦ by
    simp [uhpVerticalDensity, hy])

private lemma prod_uhpVerticalMeasure_eq_withDensity
    {Φ : ℝ → ℝ} (hΦ : IsGrowthFunction Φ) (ε : Bool × Bool) (k α : ℝ) :
    (uhpVerticalMeasure (omegaWeight Φ ε k) α).prod (volume : Measure ℝ) =
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure ℝ)).withDensity
        (fun yx : ℝ × ℝ ↦ uhpVerticalDensity Φ ε k α yx.1) := by
  let w := uhpVerticalDensity Φ ε k α
  have hw := measurable_uhpVerticalDensity hΦ ε k α
  rw [uhpVerticalMeasure_eq_withDensity_uhpVerticalDensity]
  ext s hs
  have hsec_eq : (fun y : ℝ ↦ (volume : Measure ℝ) (Prod.mk y ⁻¹' s)) =
      fun y : ℝ ↦ ∫⁻ x : ℝ, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (y, x) := funext fun y ↦ by
    rw [← lintegral_indicator_one (measurable_prodMk_left hs)]
    exact lintegral_congr fun x ↦ by by_cases h : (y, x) ∈ s <;> simp [h]
  have hsec : Measurable (fun y : ℝ ↦ (volume : Measure ℝ) (Prod.mk y ⁻¹' s)) := by
    rw [hsec_eq]
    exact ((measurable_const (a := (1 : ℝ≥0∞))).indicator hs).lintegral_prod_right'
  have hprod := MeasureTheory.lintegral_prod (f := fun p : ℝ × ℝ ↦ s.indicator (fun q ↦ w q.1) p)
    (μ := volume.restrict (Set.Ioi (0 : ℝ))) (ν := (volume : Measure ℝ))
    ((hw.comp measurable_fst).indicator hs).aemeasurable
  rw [Measure.prod_apply hs, withDensity_apply _ hs,
    lintegral_withDensity_eq_lintegral_mul₀ hw.aemeasurable hsec.aemeasurable,
    ← lintegral_indicator hs]
  dsimp only [w] at hprod; rw [hprod]
  refine lintegral_congr fun y ↦ ?_
  have hslice : ∀ x : ℝ, s.indicator (fun q : ℝ × ℝ ↦ w q.1) (y, x) =
      w y * (Prod.mk y ⁻¹' s).indicator (fun _ : ℝ ↦ (1 : ℝ≥0∞)) x := fun x ↦ by
    by_cases h : (y, x) ∈ s <;> simp [h]
  rw [Pi.mul_apply, ← lintegral_indicator_one (measurable_prodMk_left hs),
    ← lintegral_const_mul' (w y) _ (by by_cases hy : 0 < y <;> simp [w, uhpVerticalDensity, hy])]
  exact lintegral_congr fun x ↦ (hslice x).symm

private lemma prod_compl_Ioi_univ_eq_zero {μ : Measure ℝ} (hμ : μ (Set.Ioi (0 : ℝ))ᶜ = 0) :
    (μ.prod (volume : Measure ℝ)) ((Set.Ioi (0 : ℝ)) ×ˢ Set.univ)ᶜ = 0 :=
  measure_mono_null (fun _ hyx ↦ Set.mk_mem_prod (fun h ↦ hyx ⟨h, Set.mem_univ _⟩) (Set.mem_univ _))
    (by rw [Measure.prod_prod, hμ, zero_mul])

private lemma ae_mem_Ioi_prod {μ : Measure ℝ} (hμ : μ (Set.Ioi (0 : ℝ))ᶜ = 0) :
    ∀ᵐ yx ∂(μ.prod (volume : Measure ℝ)), yx ∈ (Set.Ioi (0 : ℝ)) ×ˢ Set.univ :=
  ae_iff.mpr (prod_compl_Ioi_univ_eq_zero hμ)

private lemma weightOmega_rpow_mul_neg (Φ : ℝ → ℝ) (ε : Bool × Bool) (k y : ℝ) :
    (((weightOmega Φ ε y) ^ k : ℝ) : ℂ) * (((weightOmega Φ ε y) ^ (-k) : ℝ) : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, ← Real.rpow_add (weightOmega_pos Φ ε y), add_neg_cancel,
    Real.rpow_zero, Complex.ofReal_one]

/-- Product-measure integral representation of `bergmanPairing` on `(0, ∞) × ℝ`. -/
theorem bergmanPairing_eq_integral_prod (α : ℝ) (f g : ℂ → ℂ) :
    bergmanPairing α f g =
      ∫ yx : ℝ × ℝ, f (uhpCoord yx) * star (g (uhpCoord yx)) * ((yx.1 ^ α : ℝ) : ℂ)
        ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure ℝ)) := by
  rw [bergmanPairing_def, ← map_uhpCoordEquiv_restrict_Ioi,
    uhpCoordEquiv.measurableEmbedding.integral_map]
  simp only [uhpCoordEquiv_apply, uhpCoord_im]

/-- Weighted vertical-measure integral representation of `bergmanPairing` against
`uhpVerticalMeasure (omegaWeight Φ ε k) α`. -/
theorem bergmanPairing_eq_integral_uhpVerticalMeasure
    {Φ : ℝ → ℝ} (hΦ : IsGrowthFunction Φ) (ε : Bool × Bool) (k α : ℝ) (f g : ℂ → ℂ) :
    bergmanPairing α f g =
      ∫ yx : ℝ × ℝ,
        f (uhpCoord yx) *
          (star (g (uhpCoord yx)) * (((weightOmega Φ ε yx.1) ^ (-k) : ℝ) : ℂ))
        ∂((uhpVerticalMeasure (omegaWeight Φ ε k) α).prod (volume : Measure ℝ)) := by
  have hμ₀ : (volume.restrict (Set.Ioi (0 : ℝ))) (Set.Ioi (0 : ℝ))ᶜ = 0 := by
    simp [Set.Iic_inter_Ioi]
  rw [bergmanPairing_eq_integral_prod, prod_uhpVerticalMeasure_eq_withDensity hΦ ε k α,
    integral_withDensity_eq_integral_toReal_smul
      (f := fun yx : ℝ × ℝ ↦ uhpVerticalDensity Φ ε k α yx.1)
      ((measurable_uhpVerticalDensity hΦ ε k α).comp measurable_fst)
      (Eventually.of_forall fun yx ↦ by by_cases hy : 0 < yx.1 <;> simp [uhpVerticalDensity, hy])]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_Ioi_prod hμ₀] with yx hyx
  have hy : 0 < yx.1 := hyx.1
  have hw : (uhpVerticalDensity Φ ε k α yx.1).toReal = (weightOmega Φ ε yx.1) ^ k * yx.1 ^ α := by
    simp only [uhpVerticalDensity, hy, Set.mem_Ioi, Set.indicator_of_mem, omegaWeight_apply]
    exact ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg (weightOmega_pos Φ ε yx.1).le k)
      (Real.rpow_nonneg hy.le α))
  rw [hw, Complex.real_smul, Complex.ofReal_mul]
  have h1 := weightOmega_rpow_mul_neg Φ ε k yx.1
  calc f (uhpCoord yx) * star (g (uhpCoord yx)) * ((yx.1 ^ α : ℝ) : ℂ)
      = ((((weightOmega Φ ε yx.1) ^ k : ℝ) : ℂ) * (((weightOmega Φ ε yx.1) ^ (-k) : ℝ) : ℂ)) *
          (((yx.1 ^ α : ℝ) : ℂ) * (f (uhpCoord yx) * star (g (uhpCoord yx)))) := by rw [h1]; ring
    _ = _ := by ring

private lemma integrableOn_bergmanPairing_iff
    {Φ : ℝ → ℝ} (hΦ : IsGrowthFunction Φ) (ε : Bool × Bool) (k α : ℝ) (f g : ℂ → ℂ) :
    IntegrableOn (fun z : ℂ ↦ f z * star (g z) * ((z.im ^ α : ℝ) : ℂ))
        UpperHalfPlane.upperHalfPlaneSet ↔
      Integrable (fun yx : ℝ × ℝ ↦
          f (uhpCoord yx) * (star (g (uhpCoord yx)) * (((weightOmega Φ ε yx.1) ^ (-k) : ℝ) : ℂ)))
        ((uhpVerticalMeasure (omegaWeight Φ ε k) α).prod (volume : Measure ℝ)) := by
  have hμ₀ : (volume.restrict (Set.Ioi (0 : ℝ))) (Set.Ioi (0 : ℝ))ᶜ = 0 := by
    simp [Set.Iic_inter_Ioi]
  let w_nn : ℝ → ℝ≥0 :=
    (Set.Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ Real.toNNReal (omegaWeight Φ ε k t * t ^ α))
  have hw_nn_meas : Measurable (fun yx : ℝ × ℝ ↦ w_nn yx.1) :=
    (measurable_indicator_Ioi_of_continuousOn (continuous_real_toNNReal.comp_continuousOn
      (((continuousOn_weightOmega hΦ ε).rpow_const fun _ _ ↦
        Or.inl (weightOmega_pos Φ ε _).ne').mul
        (continuousOn_id.rpow_const fun _ hy ↦ Or.inl (Set.mem_Ioi.mp hy).ne')))).comp
      measurable_fst
  have hw_coe : (fun yx : ℝ × ℝ ↦ (w_nn yx.1 : ℝ≥0∞)) =
      fun yx : ℝ × ℝ ↦ uhpVerticalDensity Φ ε k α yx.1 := by
    ext yx; by_cases hy : 0 < yx.1 <;> simp [w_nn, uhpVerticalDensity, hy, ENNReal.ofReal]
  rw [IntegrableOn, ← map_uhpCoordEquiv_restrict_Ioi,
    uhpCoordEquiv.measurableEmbedding.integrable_map_iff,
    prod_uhpVerticalMeasure_eq_withDensity hΦ ε k α, ← hw_coe,
    integrable_withDensity_iff_integrable_smul hw_nn_meas]
  refine integrable_congr ?_
  filter_upwards [ae_mem_Ioi_prod hμ₀] with yx hyx
  have hy : 0 < yx.1 := hyx.1
  have hw : ((w_nn yx.1 : ℝ≥0) : ℝ) = (weightOmega Φ ε yx.1) ^ k * yx.1 ^ α := by
    simp only [w_nn, hy, Set.mem_Ioi, Set.indicator_of_mem, omegaWeight_apply]
    exact Real.coe_toNNReal _ (mul_nonneg (Real.rpow_nonneg (weightOmega_pos Φ ε yx.1).le k)
      (Real.rpow_nonneg hy.le α))
  rw [NNReal.smul_def, Complex.real_smul, hw, Complex.ofReal_mul]
  simp only [Function.comp_apply, uhpCoordEquiv_apply, uhpCoord_im]
  have h1 := weightOmega_rpow_mul_neg Φ ε k yx.1
  calc f (uhpCoord yx) * star (g (uhpCoord yx)) * ((yx.1 ^ α : ℝ) : ℂ)
      = ((((weightOmega Φ ε yx.1) ^ k : ℝ) : ℂ) * (((weightOmega Φ ε yx.1) ^ (-k) : ℝ) : ℂ)) *
          (((yx.1 ^ α : ℝ) : ℂ) * (f (uhpCoord yx) * star (g (uhpCoord yx)))) := by rw [h1]; ring
    _ = _ := by ring

end SesquilinearPairing

/-! ### 2. Weight-Conjugate Norm Transport and Hölder Pairing Inequality -/

section DualNormTransport

private lemma restrict_Ioi_ac_uhpVerticalMeasure
    {Φ : ℝ → ℝ} (hΦ : IsGrowthFunction Φ) (ε : Bool × Bool) (k α : ℝ) :
    volume.restrict (Set.Ioi (0 : ℝ)) ≪ uhpVerticalMeasure (omegaWeight Φ ε k) α := by
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
  rw [uhpVerticalMeasure_eq_withDensity_uhpVerticalDensity, withDensity_apply _ hs,
    setLIntegral_eq_zero_iff' hs (measurable_uhpVerticalDensity hΦ ε k α).aemeasurable,
    ae_restrict_iff' measurableSet_Ioi] at h0
  rw [Measure.restrict_apply hs, Set.inter_comm, measure_eq_zero_iff_ae_notMem]
  filter_upwards [h0] with y hy0 ⟨hy, hys⟩
  have hpos : 0 < ENNReal.ofReal (omegaWeight Φ ε k y * y ^ α) :=
    ENNReal.ofReal_pos.mpr (mul_pos (Real.rpow_pos_of_pos (weightOmega_pos Φ ε y) _)
      (Real.rpow_pos_of_pos hy _))
  have hz := hy0 hy hys
  simp only [uhpVerticalDensity, hy, Set.indicator_of_mem, ENNReal.ofReal_eq_zero] at hz
  exact absurd (ENNReal.ofReal_eq_zero.mpr hz) hpos.ne'

private lemma ac_uhpVerticalMeasure_rpow
    {Φ : ℝ → ℝ} (hΦ : IsGrowthFunction Φ) (ε : Bool × Bool) (k₁ k₂ α : ℝ) :
    uhpVerticalMeasure (omegaWeight Φ ε k₁) α ≪
      uhpVerticalMeasure (omegaWeight Φ ε k₂) α := by
  rw [uhpVerticalMeasure_eq_withDensity_uhpVerticalDensity,
    uhpVerticalMeasure_eq_withDensity_uhpVerticalDensity]
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
  rw [withDensity_apply _ hs,
    setLIntegral_eq_zero_iff' hs (measurable_uhpVerticalDensity hΦ ε k₂ α).aemeasurable] at h0
  rw [withDensity_apply _ hs,
    setLIntegral_eq_zero_iff' hs (measurable_uhpVerticalDensity hΦ ε k₁ α).aemeasurable]
  filter_upwards [h0] with y hy0 hys
  by_cases hy : 0 < y
  · have hpos : 0 < ENNReal.ofReal (omegaWeight Φ ε k₂ y * y ^ α) :=
      ENNReal.ofReal_pos.mpr (mul_pos (Real.rpow_pos_of_pos (weightOmega_pos Φ ε y) _)
        (Real.rpow_pos_of_pos hy _))
    have hzero := hy0 hys
    simp only [uhpVerticalDensity, hy, Set.mem_Ioi, Set.indicator_of_mem] at hzero
    exact absurd hzero hpos.ne'
  · simp [uhpVerticalDensity, hy]

private lemma eProdLpNorm_conj_mul_weight_rpow_neg
    {Φ : ℝ → ℝ} (hΦ : IsGrowthFunction Φ) (ε : Bool × Bool) (k α : ℝ) {p' q q' : ℝ}
    (hq : q.HolderConjugate q') {g : ℂ → ℂ}
    (hg_meas : AEStronglyMeasurable (fun yx : ℝ × ℝ ↦ g (uhpCoord yx))
      ((uhpVerticalMeasure (omegaWeight Φ ε (k * (1 - q'))) α).prod volume)) :
    MeasureTheory.eProdLpNorm
        (fun yx : ℝ × ℝ ↦ star (g (uhpCoord yx)) * (((weightOmega Φ ε yx.1) ^ (-k) : ℝ) : ℂ))
        (ENNReal.ofReal q') (ENNReal.ofReal p')
        (uhpVerticalMeasure (omegaWeight Φ ε k) α) volume =
      eMixedUhNorm (omegaWeight Φ ε (k * (1 - q'))) α p' q' g := by
  have hq'0 : ENNReal.ofReal q' ≠ 0 := (ENNReal.ofReal_pos.mpr hq.symm.pos).ne'
  let S : ℝ → ℝ≥0∞ := fun y ↦
    eLpNorm (fun x : ℝ ↦ g (uhpCoord (y, x))) (ENNReal.ofReal p') volume
  have hS₂ : AEStronglyMeasurable S (uhpVerticalMeasure (omegaWeight Φ ε (k * (1 - q'))) α) :=
    hg_meas.eLpNorm_prod_right
  have hS₁ := hS₂.mono_ac (ac_uhpVerticalMeasure_rpow hΦ ε k (k * (1 - q')) α)
  let r_ind : ℝ → ℝ≥0∞ :=
    (Set.Ioi (0 : ℝ)).indicator (fun y : ℝ ↦ ENNReal.ofReal ((weightOmega Φ ε y) ^ (-k)))
  have hr_meas : Measurable r_ind :=
    measurable_indicator_Ioi_of_continuousOn (ENNReal.continuous_ofReal.comp_continuousOn
      ((continuousOn_weightOmega hΦ ε).rpow_const fun _ _ ↦ Or.inl (weightOmega_pos Φ ε _).ne'))
  have hslice : ∀ y : ℝ,
      eLpNorm (fun x : ℝ ↦ star (g (uhpCoord (y, x))) * (((weightOmega Φ ε y) ^ (-k) : ℝ) : ℂ))
        (ENNReal.ofReal p') volume = ENNReal.ofReal ((weightOmega Φ ε y) ^ (-k)) * S y := fun y ↦ by
    have hsmul : (fun x : ℝ ↦ star (g (uhpCoord (y, x))) * (((weightOmega Φ ε y) ^ (-k) : ℝ) : ℂ)) =
        (((weightOmega Φ ε y) ^ (-k) : ℝ) : ℂ) • (star fun x : ℝ ↦ g (uhpCoord (y, x))) := by
      ext x; simp [smul_eq_mul, mul_comm]
    rw [hsmul, eLpNorm_const_smul, MeasureTheory.eLpNorm_star, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (weightOmega_pos Φ ε y).le _)]
  simp only [eMixedUhNorm_def, MeasureTheory.eProdLpNorm_def, hslice]
  have hae_lhs : (fun y : ℝ ↦ ENNReal.ofReal ((weightOmega Φ ε y) ^ (-k)) * S y) =ᵐ[
      uhpVerticalMeasure (omegaWeight Φ ε k) α] fun y ↦ r_ind y * S y := by
    rw [uhpVerticalMeasure_eq_withDensity_uhpVerticalDensity]
    refine (ae_withDensity_iff (measurable_uhpVerticalDensity hΦ ε k α)).mpr
      (Eventually.of_forall fun y hy ↦ ?_)
    by_cases hy0 : 0 < y
    · simp [r_ind, hy0]
    · exfalso; exact hy (by simp [uhpVerticalDensity, hy0])
  rw [eLpNorm_congr_ae hae_lhs,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (f := fun y ↦ r_ind y * S y) hq'0 ENNReal.ofReal_ne_top
      (hr_meas.aemeasurable.mul hS₁.aemeasurable).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq'0 ENNReal.ofReal_ne_top hS₂,
    ENNReal.toReal_ofReal hq.symm.pos.le, uhpVerticalMeasure_eq_withDensity_uhpVerticalDensity,
    uhpVerticalMeasure_eq_withDensity_uhpVerticalDensity,
    lintegral_withDensity_eq_lintegral_mul₀ (g := fun y : ℝ ↦ ‖r_ind y * S y‖ₑ ^ q')
      (measurable_uhpVerticalDensity hΦ ε k α).aemeasurable
      ((hr_meas.aemeasurable.mul
        (hS₁.mono_ac (restrict_Ioi_ac_uhpVerticalMeasure hΦ ε k α)).aemeasurable).eNorm.pow_const
          q'),
    lintegral_withDensity_eq_lintegral_mul₀ (g := fun y : ℝ ↦ ‖S y‖ₑ ^ q')
      (measurable_uhpVerticalDensity hΦ ε (k * (1 - q')) α).aemeasurable
      ((hS₂.mono_ac (restrict_Ioi_ac_uhpVerticalMeasure hΦ ε _ α)).aemeasurable.eNorm.pow_const q')]
  simp only [Pi.mul_apply]; congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
  simp only [eNorm_eq_self, r_ind, uhpVerticalDensity, hy, Set.mem_Ioi, Set.indicator_of_mem,
    omegaWeight_apply]
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq.symm.pos.le, ← mul_assoc,
    ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos (weightOmega_pos Φ ε y) _),
    ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (weightOmega_pos Φ ε y).le _)
      (Real.rpow_nonneg hy.le _)), ← Real.rpow_mul (weightOmega_pos Φ ε y).le]
  congr 2
  calc (weightOmega Φ ε y) ^ k * y ^ α * (weightOmega Φ ε y) ^ (-k * q')
      = ((weightOmega Φ ε y) ^ k * (weightOmega Φ ε y) ^ (-k * q')) * y ^ α := by ring
    _ = (weightOmega Φ ε y) ^ (k * (1 - q')) * y ^ α := by
        rw [← Real.rpow_add (weightOmega_pos Φ ε y)]; congr 2; ring

private lemma aestronglyMeasurable_weightOmega_rpow
    {Φ : ℝ → ℝ} (hΦ : IsGrowthFunction Φ) (ε : Bool × Bool) (k₀ k α : ℝ) :
    AEStronglyMeasurable (fun yx : ℝ × ℝ ↦ (((weightOmega Φ ε yx.1) ^ k : ℝ) : ℂ))
      ((uhpVerticalMeasure (omegaWeight Φ ε k₀) α).prod (volume : Measure ℝ)) := by
  have hcont : ContinuousOn (fun yx : ℝ × ℝ ↦ (((weightOmega Φ ε yx.1) ^ k : ℝ) : ℂ))
      ((Set.Ioi (0 : ℝ)) ×ˢ Set.univ) :=
    (Complex.continuous_ofReal.comp_continuousOn ((continuousOn_weightOmega hΦ ε).rpow_const
      fun _ _ ↦ Or.inl (weightOmega_pos Φ ε _).ne')).comp continuous_fst.continuousOn
      fun _ hyx ↦ hyx.1
  have hres : ((uhpVerticalMeasure (omegaWeight Φ ε k₀) α).prod (volume : Measure ℝ)).restrict
      ((Set.Ioi (0 : ℝ)) ×ˢ Set.univ) =
      (uhpVerticalMeasure (omegaWeight Φ ε k₀) α).prod (volume : Measure ℝ) :=
    (Measure.restrict_congr_set (Filter.eventuallyEqSet_univ.mpr
      (prod_compl_Ioi_univ_eq_zero (uhpVerticalMeasure_compl_Ioi _ _)))).trans Measure.restrict_univ
  exact hres ▸ hcont.aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ)

private lemma eMixedUhNorm_conj_mul_weight_rpow
    {Φ : ℝ → ℝ} (hΦ : IsGrowthFunction Φ) (ε : Bool × Bool) (k α : ℝ) {p' q q' : ℝ}
    (hq : q.HolderConjugate q') {ψ : ℝ × ℝ → ℂ}
    (hψ_meas : AEStronglyMeasurable ψ ((uhpVerticalMeasure (omegaWeight Φ ε k) α).prod volume)) :
    eMixedUhNorm (omegaWeight Φ ε (k * (1 - q'))) α p' q'
        (fun z : ℂ ↦ star (ψ (z.im, z.re)) * (((weightOmega Φ ε z.im) ^ k : ℝ) : ℂ)) =
      MeasureTheory.eProdLpNorm ψ (ENNReal.ofReal q') (ENNReal.ofReal p')
        (uhpVerticalMeasure (omegaWeight Φ ε k) α) volume := by
  let h : ℂ → ℂ := fun z ↦ star (ψ (z.im, z.re)) * (((weightOmega Φ ε z.im) ^ k : ℝ) : ℂ)
  have hback : (fun yx : ℝ × ℝ ↦
      star (h (uhpCoord yx)) * (((weightOmega Φ ε yx.1) ^ (-k) : ℝ) : ℂ)) = ψ := by
    ext yx; dsimp only [h]
    rw [uhpCoord_im, uhpCoord_re, star_mul, star_star, Complex.star_def, Complex.conj_ofReal,
      mul_right_comm, weightOmega_rpow_mul_neg, one_mul]
  have hh_meas : AEStronglyMeasurable (fun yx : ℝ × ℝ ↦ h (uhpCoord yx))
      ((uhpVerticalMeasure (omegaWeight Φ ε (k * (1 - q'))) α).prod volume) :=
    (((Continuous.comp_aestronglyMeasurable continuous_star hψ_meas).mul
      (aestronglyMeasurable_weightOmega_rpow hΦ ε k k α)).congr
      (Eventually.of_forall fun yx ↦ by simp [h])).mono_ac
      ((ac_uhpVerticalMeasure_rpow hΦ ε (k * (1 - q')) k α).prod Measure.AbsolutelyContinuous.rfl)
  rw [← eProdLpNorm_conj_mul_weight_rpow_neg hΦ ε k α hq hh_meas, hback]

private lemma integrable_mul_uhpVerticalMeasure_of_memProdLp
    {Φ : ℝ → ℝ} (hΦ : IsGrowthFunction Φ) (ε : Bool × Bool) (k α : ℝ) {p p' q q' : ℝ}
    (hp : p.HolderConjugate p') (hq : q.HolderConjugate q')
    {f g : ℂ → ℂ}
    (hf : MeasureTheory.MemProdLp (fun yx : ℝ × ℝ ↦ f (uhpCoord yx))
      (ENNReal.ofReal q) (ENNReal.ofReal p) (uhpVerticalMeasure (omegaWeight Φ ε k) α) volume)
    (hg : MeasureTheory.MemProdLp (fun yx : ℝ × ℝ ↦ g (uhpCoord yx))
      (ENNReal.ofReal q') (ENNReal.ofReal p')
      (uhpVerticalMeasure (omegaWeight Φ ε (k * (1 - q'))) α) volume) :
    Integrable (fun yx : ℝ × ℝ ↦
        f (uhpCoord yx) * (star (g (uhpCoord yx)) * (((weightOmega Φ ε yx.1) ^ (-k) : ℝ) : ℂ)))
      ((uhpVerticalMeasure (omegaWeight Φ ε k) α).prod (volume : Measure ℝ)) := by
  have := sigmaFinite_uhpVerticalMeasure (omegaWeight Φ ε k) α
  have := hq.ennrealOfReal; have := hp.ennrealOfReal
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hq.lt.le⟩
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.lt.le⟩
  have : Fact (1 ≤ ENNReal.ofReal q') := ⟨ENNReal.one_le_ofReal.mpr hq.symm.lt.le⟩
  have : Fact (1 ≤ ENNReal.ofReal p') := ⟨ENNReal.one_le_ofReal.mpr hp.symm.lt.le⟩
  let G : ℝ × ℝ → ℂ := fun yx ↦
    star (g (uhpCoord yx)) * (((weightOmega Φ ε yx.1) ^ (-k) : ℝ) : ℂ)
  have hG_mem : MeasureTheory.MemProdLp G (ENNReal.ofReal q') (ENNReal.ofReal p')
      (uhpVerticalMeasure (omegaWeight Φ ε k) α) volume := by
    refine MeasureTheory.memProdLp_iff.mpr
      ⟨(Continuous.comp_aestronglyMeasurable continuous_star (hg.aestronglyMeasurable.mono_ac
          ((ac_uhpVerticalMeasure_rpow hΦ ε k (k * (1 - q')) α).prod
            Measure.AbsolutelyContinuous.rfl))).mul
        (aestronglyMeasurable_weightOmega_rpow hΦ ε k (-k) α), ?_⟩
    rw [eProdLpNorm_conj_mul_weight_rpow_neg hΦ ε k α hq hg.aestronglyMeasurable]
    exact hg.eProdLpNorm_lt_top
  refine (MeasureTheory.MixedLp.integrable_mul
    (q := ENNReal.ofReal q) (q' := ENNReal.ofReal q')
    (r := ENNReal.ofReal p) (r' := ENNReal.ofReal p')
    (hG_mem.toMixedLp G) (hf.toMixedLp (fun yx ↦ f (uhpCoord yx)))).congr ?_
  filter_upwards [hf.coeFn_toMixedLp, hG_mem.coeFn_toMixedLp] with yx hfu hGv
  rw [hGv, hfu, mul_comm]

private lemma norm_bergmanPairing_le_of_memProdLp
    {Φ : ℝ → ℝ} (hΦ : IsGrowthFunction Φ) (ε : Bool × Bool) (k α : ℝ) {p p' q q' : ℝ}
    (hp : p.HolderConjugate p') (hq : q.HolderConjugate q') {f g : ℂ → ℂ}
    (hf : MeasureTheory.MemProdLp (fun yx : ℝ × ℝ ↦ f (uhpCoord yx))
      (ENNReal.ofReal q) (ENNReal.ofReal p) (uhpVerticalMeasure (omegaWeight Φ ε k) α) volume)
    (hg : MeasureTheory.MemProdLp (fun yx : ℝ × ℝ ↦ g (uhpCoord yx))
      (ENNReal.ofReal q') (ENNReal.ofReal p')
      (uhpVerticalMeasure (omegaWeight Φ ε (k * (1 - q'))) α) volume) :
    ‖bergmanPairing α f g‖ ≤
      (eMixedUhNorm (omegaWeight Φ ε k) α p q f).toReal *
        (eMixedUhNorm (omegaWeight Φ ε (k * (1 - q'))) α p' q' g).toReal := by
  have := sigmaFinite_uhpVerticalMeasure (omegaWeight Φ ε k) α
  have := hq.ennrealOfReal; have := hp.ennrealOfReal
  rw [bergmanPairing_eq_integral_uhpVerticalMeasure hΦ ε k α f g]
  have he := (MeasureTheory.enorm_integral_mul_le_eProdLpNorm
    (q := ENNReal.ofReal q) (q' := ENNReal.ofReal q')
    (r := ENNReal.ofReal p) (r' := ENNReal.ofReal p')
    (fun yx ↦ f (uhpCoord yx))
    (fun yx ↦ star (g (uhpCoord yx)) * (((weightOmega Φ ε yx.1) ^ (-k) : ℝ) : ℂ))).trans_eq (by
      rw [← eMixedUhNorm_def,
        eProdLpNorm_conj_mul_weight_rpow_neg hΦ ε k α hq hg.aestronglyMeasurable])
  have hf_lt : eMixedUhNorm (omegaWeight Φ ε k) α p q f < ∞ := by
    rw [eMixedUhNorm_def]; exact hf.eProdLpNorm_lt_top
  have hg_lt : eMixedUhNorm (omegaWeight Φ ε (k * (1 - q'))) α p' q' g < ∞ := by
    rw [eMixedUhNorm_def]; exact hg.eProdLpNorm_lt_top
  simpa only [toReal_eNorm, ENNReal.toReal_mul] using
    ENNReal.toReal_mono (ENNReal.mul_lt_top hf_lt hg_lt).ne he

/-- Integrability of the Bergman pairing integrand for
$f \in A^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$ and
$g \in A^{p',q'}_{\omega^{k(1-q')},\alpha}(\mathbb{C}_+)$. -/
theorem integrableOn_bergmanPairing
    {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ) (ε : Bool × Bool) (k α : ℝ) {p p' q q' : ℝ}
    (hp : p.HolderConjugate p') (hq : q.HolderConjugate q') {f g : ℂ → ℂ}
    (hf : MemMixedBergman (omegaWeight Φ ε k) α p q f)
    (hg : MemMixedBergman (omegaWeight Φ ε (k * (1 - q'))) α p' q' g) :
    IntegrableOn (fun z : ℂ ↦ f z * star (g z) * ((z.im ^ α : ℝ) : ℂ))
      UpperHalfPlane.upperHalfPlaneSet :=
  (integrableOn_bergmanPairing_iff hΦ.isGrowthFunction ε k α f g).mpr
    (integrable_mul_uhpVerticalMeasure_of_memProdLp hΦ.isGrowthFunction ε k α hp hq hf.2 hg.2)

/-- Mixed-norm Hölder inequality
$|\langle f, g \rangle_\alpha| \le \|f\|_{L^{p,q}_{\omega^k,\alpha}}
\|g\|_{L^{p',q'}_{\omega^{k(1-q')},\alpha}}$. -/
theorem norm_bergmanPairing_le
    {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ) (ε : Bool × Bool) (k α : ℝ) {p p' q q' : ℝ}
    (hp : p.HolderConjugate p') (hq : q.HolderConjugate q') {f g : ℂ → ℂ}
    (hf : MemMixedBergman (omegaWeight Φ ε k) α p q f)
    (hg : MemMixedBergman (omegaWeight Φ ε (k * (1 - q'))) α p' q' g) :
    ‖bergmanPairing α f g‖ ≤
      (eMixedUhNorm (omegaWeight Φ ε k) α p q f).toReal *
        (eMixedUhNorm (omegaWeight Φ ε (k * (1 - q'))) α p' q' g).toReal :=
  norm_bergmanPairing_le_of_memProdLp hΦ.isGrowthFunction ε k α hp hq hf.2 hg.2

end DualNormTransport

/-! ### 3. Bergman Kernel Membership in the Dual Space -/

section BergmanKernelMem

private lemma cpow_two_mul_I_div_of_im_pos (β : ℝ) {ζ : ℂ} (hζ : 0 < ζ.im) :
    ((2 * Complex.I) / ζ) ^ ((2 + β : ℝ) : ℂ) =
      (2 * Complex.I) ^ ((2 + β : ℝ) : ℂ) / (ζ ^ ((2 + β : ℝ) : ℂ)) := by
  have harg_2I : (2 * Complex.I).arg = Real.pi / 2 := by
    rw [show (2 * Complex.I) = ((2 : ℝ) : ℂ) * Complex.I by norm_num,
      Complex.arg_real_mul Complex.I (by norm_num : (0 : ℝ) < 2), Complex.arg_I]
  have hζ_ne : ζ ≠ 0 := fun h0 ↦ by rw [h0, zero_im] at hζ; linarith
  have harg_pos : 0 < ζ.arg := by
    by_contra hle; push Not at hle
    have h1 := Real.sin_nonpos_of_nonpos_of_neg_pi_le hle (Complex.neg_pi_lt_arg ζ).le
    have h2 : 0 < Real.sin ζ.arg := by
      rw [Complex.sin_arg]; exact div_pos hζ (norm_pos_iff.mpr hζ_ne)
    linarith
  have harg_lt : ζ.arg < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr hζ.ne')
  have hsum : (2 * Complex.I).arg + (ζ⁻¹).arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [harg_2I, Complex.arg_inv, ite_eq_right_iff.mpr (fun h ↦ absurd h harg_lt.ne)]
    exact ⟨by linarith, by linarith⟩
  rw [div_eq_mul_inv, TauCeti.mul_cpow_of_arg_add_mem hsum,
    Complex.inv_cpow_eq_ite, ite_eq_right_iff.mpr (fun h ↦ absurd h harg_lt.ne), div_eq_mul_inv]

private lemma star_bergmanKernel (β : ℝ) {z w : ℂ}
    (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) (hw : w ∈ UpperHalfPlane.upperHalfPlaneSet) :
    star (bergmanKernel β w z) = bergmanKernel β z w := by
  have hz_im : 0 < z.im := hz; have hw_im : 0 < w.im := hw
  have hu_im : 0 < (w - star z).im := by simp; linarith
  have hv_im : 0 < (z - star w).im := by simp; linarith
  have hstar_q :
      starRingEnd ℂ ((2 * Complex.I) / (w - star z)) = (2 * Complex.I) / (z - star w) := by
    have hden : starRingEnd ℂ (w - star z) = -(z - star w) := by apply Complex.ext <;> simp
    rw [map_div₀, hden, map_mul, Complex.conj_ofNat, Complex.conj_I, mul_neg, neg_div_neg_eq]
  have hq_re : 0 < ((2 * Complex.I) / (w - star z)).re := by
    have hnum : (2 * Complex.I).re * (w - star z).re + (2 * Complex.I).im * (w - star z).im =
        2 * (w - star z).im := by simp
    rw [Complex.div_re, ← add_div, hnum]
    exact div_pos (by linarith)
      (Complex.normSq_pos.mpr fun h0 ↦ by rw [h0, zero_im] at hu_im; linarith)
  have hq_arg : ((2 * Complex.I) / (w - star z)).arg ≠ Real.pi := by
    linarith [(abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hq_re))).2, Real.pi_pos]
  have hcp := Complex.conj_cpow ((2 * Complex.I) / (w - star z)) ((2 + β : ℝ) : ℂ) hq_arg
  rw [hstar_q, Complex.conj_ofReal] at hcp; dsimp only [Complex.star_def] at hcp
  rw [bergmanKernel_def, bergmanKernel_def, bergmanConst_def, mul_div_assoc, mul_div_assoc,
    ← cpow_two_mul_I_div_of_im_pos β hu_im, ← cpow_two_mul_I_div_of_im_pos β hv_im,
    Complex.star_def, map_mul, Complex.conj_ofReal, ← hcp]

private lemma slice_norm_rpow_eq {β p' a x0 v u : ℝ} (ha : 0 < a) (hav : v + x0 = a) (xre : ℝ) :
    ‖bergmanKernel β (uhpCoord (v, u)) ((xre : ℂ) + (x0 : ℂ) * Complex.I)‖ ^ p' =
      ‖bergmanConst β‖ ^ p' * a ^ (-(2 + (p' * (2 + β) - 2))) *
        ((a⁻¹ * (u - xre)) ^ 2 + 1) ^ (-(2 + (p' * (2 + β) - 2)) / 2) := by
  let z : ℂ := (xre : ℂ) + (x0 : ℂ) * Complex.I
  have hsub_im : (uhpCoord (v, u) - star z).im = a := by simp [z, uhpCoord_im, hav]
  have hsub_re : (uhpCoord (v, u) - star z).re = u - xre := by simp [z, uhpCoord_re]
  have hsub_ne : uhpCoord (v, u) - star z ≠ 0 := fun h0 ↦ by rw [h0, zero_im] at hsub_im; linarith
  have hnorm_sub : ‖uhpCoord (v, u) - star z‖ = ((u - xre) ^ 2 + a ^ 2) ^ ((1 : ℝ) / 2) := by
    have hsq : ‖uhpCoord (v, u) - star z‖ ^ 2 = (u - xre) ^ 2 + a ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hsub_re, hsub_im]; ring
    rw [← hsq, ← Real.rpow_natCast ‖uhpCoord (v, u) - star z‖ 2,
      ← Real.rpow_mul (norm_nonneg _)]; norm_num
  have hker : ‖bergmanKernel β (uhpCoord (v, u)) z‖ =
      ‖bergmanConst β‖ * ((u - xre) ^ 2 + a ^ 2) ^ (-(2 + β) / 2) := by
    rw [bergmanKernel_def, norm_div, norm_cpow_ofReal_of_ne_zero hsub_ne, hnorm_sub,
      ← Real.rpow_mul (by positivity), div_eq_mul_inv, ← Real.rpow_neg (by positivity)]
    congr 2; ring
  have hsq_id : (u - xre) ^ 2 + a ^ 2 = a ^ 2 * ((a⁻¹ * (u - xre)) ^ 2 + 1) := by
    field_simp [ha.ne']
  have hscale : ((u - xre) ^ 2 + a ^ 2) ^ (-(2 + (p' * (2 + β) - 2)) / 2) =
      a ^ (-(2 + (p' * (2 + β) - 2))) *
        ((a⁻¹ * (u - xre)) ^ 2 + 1) ^ (-(2 + (p' * (2 + β) - 2)) / 2) := by
    rw [hsq_id, Real.mul_rpow (sq_nonneg a) (add_nonneg (sq_nonneg _) zero_le_one),
      show a ^ 2 = a ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul ha.le]; congr 2; ring
  change ‖bergmanKernel β (uhpCoord (v, u)) z‖ ^ p' = _
  rw [hker, Real.mul_rpow (norm_nonneg _) (Real.rpow_nonneg (by positivity) _),
    ← Real.rpow_mul (by positivity),
    show (-(2 + β) / 2) * p' = -(2 + (p' * (2 + β) - 2)) / 2 by ring, hscale]; ring

private def bergmanSliceProfile (s t : ℝ) : ℝ := (t ^ 2 + 1) ^ (-(2 + s) / 2)

private lemma integrable_bergmanSliceProfile {s : ℝ} (hs : -1 < s) :
    Integrable (bergmanSliceProfile s) volume ∧ 0 < ∫ t : ℝ, bergmanSliceProfile s t := by
  have hg_cont : Continuous (bergmanSliceProfile s) :=
    ((continuous_pow 2).add continuous_const).rpow_const fun t ↦
      Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg t) zero_lt_one).ne'
  have h_ioi : IntegrableOn (bergmanSliceProfile s) (Set.Ioi 1) := by
    refine ((integrableOn_Ioi_rpow_of_lt (show -(2 + s) < -1 by linarith) zero_lt_one)).mono'
      hg_cont.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun t (ht1 : 1 < t) ↦ ?_))
    have ht0 : 0 < t := zero_lt_one.trans ht1
    dsimp only [bergmanSliceProfile]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (add_nonneg (sq_nonneg t) zero_le_one) _)]
    exact (Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos ht0) (by linarith) (by linarith)).trans_eq
      (by rw [show t ^ 2 = t ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul ht0.le]; congr 1; ring)
  have h_iio : IntegrableOn (bergmanSliceProfile s) (Set.Iio (-1)) :=
    ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).mp (by
      rw [show Neg.neg ⁻¹' Set.Iio (-1 : ℝ) = Set.Ioi 1 by ext x; simp]
      exact h_ioi.congr_fun (fun t _ ↦ by
        simp only [Function.comp_apply, bergmanSliceProfile, neg_sq]) measurableSet_Ioi)
  have hg_int : Integrable (bergmanSliceProfile s) volume := by
    rw [← integrableOn_univ, ← show Set.Iio (-1 : ℝ) ∪ (Set.Icc (-1) 1 ∪ Set.Ioi 1) = Set.univ by
      ext x; simp only [Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, Set.mem_univ,
        iff_true]
      rcases lt_or_ge x (-1) with h1 | h1
      · exact Or.inl h1
      · rcases le_or_gt x 1 with h2 | h2
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
        · exact Or.inr (Or.inr h2)]
    exact h_iio.union (hg_cont.continuousOn.integrableOn_Icc.union h_ioi)
  exact ⟨hg_int, (integral_pos_iff_support_of_nonneg (fun t ↦ Real.rpow_nonneg
    (add_nonneg (sq_nonneg t) zero_le_one) _) hg_int).mpr
    (hg_cont.isOpen_support.measure_pos volume ⟨0, by simp [bergmanSliceProfile]⟩)⟩

private lemma exists_slice_integral_bergmanKernel {β p' : ℝ} (hβ : -1 < β) (hp' : 1 < p')
    {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    ∃ C_s : ℝ, 0 < C_s ∧ ∀ {v : ℝ}, 0 < v →
      Integrable (fun u : ℝ ↦ ‖bergmanKernel β (uhpCoord (v, u)) z‖ ^ p') volume ∧
      ∫ u : ℝ, ‖bergmanKernel β (uhpCoord (v, u)) z‖ ^ p' =
        C_s * (v + z.im) ^ (1 - p' * (2 + β)) := by
  have hz_im : 0 < z.im := hz
  obtain ⟨hg_int, hg_int_pos⟩ :=
    integrable_bergmanSliceProfile (by nlinarith : -1 < p' * (2 + β) - 2)
  refine ⟨‖bergmanConst β‖ ^ p' * ∫ t : ℝ, bergmanSliceProfile (p' * (2 + β) - 2) t,
    mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr (bergmanConst_ne_zero hβ)) p') hg_int_pos,
    fun {v} hv ↦ ?_⟩
  have ha : 0 < v + z.im := by linarith
  have hnorm_eq : ∀ u : ℝ, ‖bergmanKernel β (uhpCoord (v, u)) z‖ ^ p' =
      ‖bergmanConst β‖ ^ p' * (v + z.im) ^ (-(2 + (p' * (2 + β) - 2))) *
        bergmanSliceProfile (p' * (2 + β) - 2) ((v + z.im)⁻¹ * (u - z.re)) := fun u ↦ by
    have h1 := slice_norm_rpow_eq (β := β) (p' := p') (v := v) (u := u) ha rfl z.re
    rwa [Complex.re_add_im z] at h1
  refine ⟨((hg_int.comp_mul_left' (inv_ne_zero ha.ne')).comp_sub_right z.re |>.const_mul
      (‖bergmanConst β‖ ^ p' * (v + z.im) ^ (-(2 + (p' * (2 + β) - 2))))).congr
    (Eventually.of_forall fun u ↦ (hnorm_eq u).symm), ?_⟩
  rw [integral_congr_ae (Eventually.of_forall hnorm_eq), integral_const_mul,
    MeasureTheory.integral_sub_right_eq_self
      (fun s : ℝ ↦ bergmanSliceProfile (p' * (2 + β) - 2) ((v + z.im)⁻¹ * s)) z.re,
    Measure.integral_comp_mul_left (bergmanSliceProfile (p' * (2 + β) - 2)) (v + z.im)⁻¹,
    abs_of_pos (inv_pos.mpr (inv_pos.mpr ha)), inv_inv, smul_eq_mul]
  calc ‖bergmanConst β‖ ^ p' * (v + z.im) ^ (-(2 + (p' * (2 + β) - 2))) *
        ((v + z.im) * ∫ t : ℝ, bergmanSliceProfile (p' * (2 + β) - 2) t)
      = (‖bergmanConst β‖ ^ p' * ∫ t : ℝ, bergmanSliceProfile (p' * (2 + β) - 2) t) *
          ((v + z.im) ^ (-(2 + (p' * (2 + β) - 2))) * (v + z.im) ^ (1 : ℝ)) := by
        rw [Real.rpow_one]; ring
    _ = _ := by rw [← Real.rpow_add ha]; congr 2; ring

/-- Membership of the Bergman kernel slice $w \mapsto K_\beta(w, z)$ in
$A^{p',q'}_{\omega^{k(1-q')},\alpha}(\mathbb{C}_+)$ whenever $\alpha + 1 < q'(\beta + 1)$. -/
theorem memMixedBergman_bergmanKernel
    {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ) {α β p p' q q' : ℝ}
    (hα : -1 < α) (hβ : -1 < β) (hp : p.HolderConjugate p') (hq : q.HolderConjugate q')
    (ε : Bool × Bool) (k : ℝ) (hparam : α + 1 < q' * (β + 1))
    {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    MemMixedBergman (omegaWeight Φ ε (k * (1 - q'))) α p' q'
      (fun w : ℂ ↦ bergmanKernel β w z) := by
  have hz_im : 0 < z.im := hz
  have hp'0 : 0 < p' := hp.symm.pos; have hq'0 : 0 < q' := hq.symm.pos
  have hholo : DifferentiableOn ℂ (fun w : ℂ ↦ bergmanKernel β w z)
      UpperHalfPlane.upperHalfPlaneSet := fun w hw ↦ by
    have hw_im : 0 < w.im := hw
    have hslit : w - star z ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inr (by simp; linarith))
    exact ((differentiableAt_const (bergmanConst β)).div
      (DifferentiableAt.cpow_const (differentiableAt_id.sub_const (star z)) hslit)
      (Complex.cpow_ne_zero_iff.mpr
        (Or.inl (Complex.slitPlane_ne_zero hslit)))).differentiableWithinAt
  obtain ⟨C_s, hCs0, hslice⟩ := exists_slice_integral_bergmanKernel hβ hp.symm.lt hz
  let γ' : ℝ := q' * (β + 1) - (α + 1) + q' / p
  have hγ' : 0 < γ' := by have hqp : 0 < q' / p := div_pos hq'0 hp.pos; dsimp [γ']; linarith
  have hfr_int := integrableOn_weightOmega_rpow_forelliRudin_Ioi
    hΦ hγ' hα ε (k * (1 - q')) hz_im
  let C_q : ℝ := (C_s ^ (1 / p')) ^ q'
  have hnorm_lt : eMixedUhNorm (omegaWeight Φ ε (k * (1 - q'))) α p' q'
      (fun w : ℂ ↦ bergmanKernel β w z) < ∞ := by
    have haesm := aestronglyMeasurable_uhpCoord_of_differentiableOn
      (omegaWeight Φ ε (k * (1 - q'))) α hholo
    let S : ℝ → ℝ≥0∞ := fun v ↦
      eLpNorm (fun u : ℝ ↦ bergmanKernel β (uhpCoord (v, u)) z) (ENNReal.ofReal p') volume
    have hS_meas : AEStronglyMeasurable S
        (uhpVerticalMeasure (omegaWeight Φ ε (k * (1 - q'))) α) := haesm.eLpNorm_prod_right
    have hS_ac :=
      ((hS_meas.mono_ac (restrict_Ioi_ac_uhpVerticalMeasure hΦ.isGrowthFunction ε _ α)
        ).aemeasurable.eNorm).pow_const q'
    rw [eMixedUhNorm_def, MeasureTheory.eProdLpNorm_def,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq'0).ne'
        ENNReal.ofReal_ne_top hS_meas,
      ENNReal.toReal_ofReal hq'0.le, uhpVerticalMeasure_eq_withDensity_uhpVerticalDensity,
      lintegral_withDensity_eq_lintegral_mul₀
        (measurable_uhpVerticalDensity hΦ.isGrowthFunction ε (k * (1 - q')) α).aemeasurable hS_ac]
    refine ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hq'0.le) ?_
    have hlint_eq : (∫⁻ v in Set.Ioi (0 : ℝ),
          uhpVerticalDensity Φ ε (k * (1 - q')) α v * ‖S v‖ₑ ^ q') =
        ∫⁻ v in Set.Ioi (0 : ℝ), ENNReal.ofReal (C_q * ((weightOmega Φ ε v) ^ (k * (1 - q')) *
          v ^ α / (z.im + v) ^ (1 + γ' + α))) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun v (hv : 0 < v) ↦ ?_
      obtain ⟨hint_v, heval_v⟩ := hslice hv
      have hmeas_u : AEStronglyMeasurable (fun u : ℝ ↦ bergmanKernel β (uhpCoord (v, u)) z)
          volume :=
        (continuousOn_univ.mp (hholo.continuousOn.comp
          (by simp only [uhpCoord_def]; fun_prop :
            Continuous fun u : ℝ ↦ uhpCoord (v, u)).continuousOn
          (fun _ _ ↦ uhpCoord_mem_upperHalfPlaneSet hv))).aestronglyMeasurable
      have hSv : S v = ENNReal.ofReal (C_s ^ (1 / p') * (v + z.im) ^ (1 / p' - (2 + β))) := by
        dsimp only [S]
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp'0).ne'
          ENNReal.ofReal_ne_top hmeas_u, ENNReal.toReal_ofReal hp'0.le]
        have hlint_u : ∫⁻ u : ℝ, ‖bergmanKernel β (uhpCoord (v, u)) z‖ₑ ^ p' =
            ENNReal.ofReal (C_s * (v + z.im) ^ (1 - p' * (2 + β))) := by
          have hc : (fun u : ℝ ↦ ‖bergmanKernel β (uhpCoord (v, u)) z‖ₑ ^ p') =
              fun u : ℝ ↦ ENNReal.ofReal (‖bergmanKernel β (uhpCoord (v, u)) z‖ ^ p') := by
            ext u; rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp'0.le]
          rw [hc, ← ofReal_integral_eq_lintegral_ofReal hint_v
            (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p'), heval_v]
        rw [hlint_u, ENNReal.ofReal_rpow_of_nonneg
            (mul_nonneg hCs0.le (Real.rpow_nonneg (by linarith) _)) (one_div_nonneg.mpr hp'0.le),
          Real.mul_rpow hCs0.le (Real.rpow_nonneg (by linarith) _), ← Real.rpow_mul (by linarith)]
        congr 3; field_simp [hp'0.ne']
      simp only [eNorm_eq_self, uhpVerticalDensity, hv, Set.mem_Ioi, Set.indicator_of_mem,
        omegaWeight_apply, hSv]
      rw [ENNReal.ofReal_rpow_of_nonneg
          (mul_nonneg (Real.rpow_nonneg hCs0.le _) (Real.rpow_nonneg (by linarith) _)) hq'0.le,
        ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (weightOmega_pos Φ ε v).le _)
          (Real.rpow_nonneg hv.le _))]
      have h_exp : (1 / p' - (2 + β)) * q' = -(1 + γ' + α) := by
        have hpinv : p⁻¹ + p'⁻¹ = 1 := hp.inv_add_inv_eq_one
        dsimp [γ']; rw [one_div, div_eq_mul_inv]
        calc (p'⁻¹ - (2 + β)) * q' = q' * p'⁻¹ - q' * (2 + β) := by ring
          _ = q' * (1 - p⁻¹) - q' * (2 + β) := by rw [← hpinv]; ring
          _ = _ := by ring
      rw [Real.mul_rpow (Real.rpow_nonneg hCs0.le _) (Real.rpow_nonneg (by linarith) _),
        ← Real.rpow_mul (by linarith : 0 ≤ v + z.im), h_exp, add_comm v z.im,
        Real.rpow_neg (by linarith), ← div_eq_mul_inv]
      dsimp only [C_q]; congr 1; ring
    simp only [Pi.mul_apply]
    rw [hlint_eq, ← ofReal_integral_eq_lintegral_ofReal (hfr_int.const_mul C_q)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v (hv : 0 < v) ↦
        mul_nonneg (by positivity) (div_nonneg (mul_nonneg (Real.rpow_nonneg
          (weightOmega_pos Φ ε v).le _) (Real.rpow_nonneg hv.le _))
          (Real.rpow_nonneg (by linarith) _))))]
    exact ENNReal.ofReal_lt_top.ne
  exact memMixedBergman_of_eMixedUhNorm_lt_top hholo hnorm_lt

end BergmanKernelMem

/-! ### 4. Holomorphicity of $P_\beta$ on $L^{p,q}_{\omega^k,\alpha}$ and Self-Adjointness of
$P_\alpha$ -/

section BergmanProjSelfAdjoint

private lemma aestronglyMeasurable_uhp_of_memProdLp
    {Φ : ℝ → ℝ} (hΦ : IsGrowthFunction Φ) {ε : Bool × Bool} {k α p q : ℝ} {f : ℂ → ℂ}
    (hf : MeasureTheory.MemProdLp (fun yx : ℝ × ℝ ↦ f (uhpCoord yx))
      (ENNReal.ofReal q) (ENNReal.ofReal p) (uhpVerticalMeasure (omegaWeight Φ ε k) α) volume) :
    AEStronglyMeasurable f (volume.restrict UpperHalfPlane.upperHalfPlaneSet) := by
  let ρ : Measure (ℝ × ℝ) := (volume.restrict (Set.Ioi 0)).prod volume
  have h1 : AEStronglyMeasurable (f ∘ uhpCoordEquiv) ρ :=
    (hf.aestronglyMeasurable.mono_ac
      ((restrict_Ioi_ac_uhpVerticalMeasure hΦ ε k α).prod Measure.AbsolutelyContinuous.rfl)).congr
      (Eventually.of_forall fun yx ↦ by simp [uhpCoordEquiv_apply])
  rw [← map_uhpCoordEquiv_restrict_Ioi]
  have hmap : Measure.map uhpCoordEquiv.symm (Measure.map uhpCoordEquiv ρ) = ρ := by
    rw [Measure.map_map uhpCoordEquiv.symm.measurable uhpCoordEquiv.measurable,
      uhpCoordEquiv.symm_comp_self, Measure.map_id]
  exact ((hmap.symm ▸ h1).comp_measurable uhpCoordEquiv.symm.measurable).congr
    (Eventually.of_forall fun z ↦ by
      simp only [Function.comp_apply, uhpCoordEquiv.apply_symm_apply])

private lemma norm_bergmanKernel_le_of_uhp' {β : ℝ} (hβ : -1 < β)
    {z₁ z₂ w : ℂ} (hz₁ : z₁ ∈ UpperHalfPlane.upperHalfPlaneSet)
    (hz₂ : z₂ ∈ UpperHalfPlane.upperHalfPlaneSet)
    (hw : w ∈ UpperHalfPlane.upperHalfPlaneSet) :
    ‖bergmanKernel β z₁ w‖ ≤
      (1 + ‖z₂ - z₁‖ / z₁.im) ^ (2 + β) * ‖bergmanKernel β z₂ w‖ := by
  have hz₁_im : 0 < z₁.im := hz₁; have hz₂_im : 0 < z₂.im := hz₂; have hw_im : 0 < w.im := hw
  have him_le : ∀ {z : ℂ}, 0 < z.im → z.im ≤ ‖z - star w‖ := fun {z} hz ↦ by
    have habs := Complex.abs_im_le_norm (z - star w)
    rw [Complex.sub_im, Complex.star_def, Complex.conj_im, sub_neg_eq_add,
      abs_of_pos (add_pos hz hw_im)] at habs
    exact (le_add_of_nonneg_right hw_im.le).trans habs
  have h1_im := him_le hz₁_im; have h2_im := him_le hz₂_im
  have h1_ne : z₁ - star w ≠ 0 := fun h ↦ by rw [h, norm_zero] at h1_im; linarith
  have h2_ne : z₂ - star w ≠ 0 := fun h ↦ by rw [h, norm_zero] at h2_im; linarith
  have htri : ‖z₂ - star w‖ ≤ (1 + ‖z₂ - z₁‖ / z₁.im) * ‖z₁ - star w‖ := by
    calc ‖z₂ - star w‖ = ‖(z₂ - z₁) + (z₁ - star w)‖ := by ring_nf
      _ ≤ ‖z₂ - z₁‖ + ‖z₁ - star w‖ := norm_add_le _ _
      _ ≤ (‖z₂ - z₁‖ / z₁.im) * ‖z₁ - star w‖ + ‖z₁ - star w‖ := by
          gcongr; rw [div_mul_eq_mul_div, le_div_iff₀ hz₁_im]
          exact mul_le_mul_of_nonneg_left h1_im (norm_nonneg _)
      _ = (1 + ‖z₂ - z₁‖ / z₁.im) * ‖z₁ - star w‖ := by ring
  have hc_pos : 0 < 1 + ‖z₂ - z₁‖ / z₁.im := by positivity
  have hrpow : ‖z₁ - star w‖ ^ (-(2 + β)) ≤
      (1 + ‖z₂ - z₁‖ / z₁.im) ^ (2 + β) * ‖z₂ - star w‖ ^ (-(2 + β)) := by
    have hle := Real.rpow_le_rpow_of_nonpos (hz₂_im.trans_le h2_im) htri
      (by linarith : -(2 + β) ≤ 0)
    rw [Real.mul_rpow hc_pos.le (hz₁_im.trans_le h1_im).le, Real.rpow_neg hc_pos.le] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hc_pos.le (2 + β))
    rwa [← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hc_pos (2 + β)).ne', one_mul] at hmul
  have hker : ∀ {z : ℂ}, z - star w ≠ 0 →
      ‖bergmanKernel β z w‖ = ‖bergmanConst β‖ * ‖z - star w‖ ^ (-(2 + β)) := fun {z} hz ↦ by
    rw [bergmanKernel_def, norm_div, norm_cpow_ofReal_of_ne_zero hz,
      Real.rpow_neg (norm_nonneg _), div_eq_mul_inv]
  rw [hker h1_ne, hker h2_ne]
  exact (mul_le_mul_of_nonneg_left hrpow (norm_nonneg _)).trans_eq (by ring)

private lemma bergmanProj_differentiableOn_of_memProdLp
    {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ) {α β p q : ℝ}
    (hα : -1 < α) (hβ : -1 < β) (hp : 1 < p) (hq : 1 < q)
    (ε : Bool × Bool) (k : ℝ) (hparam : α + 1 < q * (β + 1))
    {f : ℂ → ℂ}
    (hf : MeasureTheory.MemProdLp (fun yx : ℝ × ℝ ↦ f (uhpCoord yx))
      (ENNReal.ofReal q) (ENNReal.ofReal p) (uhpVerticalMeasure (omegaWeight Φ ε k) α) volume) :
    DifferentiableOn ℂ (bergmanProj β f) UpperHalfPlane.upperHalfPlaneSet := by
  have hf_meas := aestronglyMeasurable_uhp_of_memProdLp hΦ.isGrowthFunction hf
  obtain ⟨_, _, hbd⟩ := isBergmanProjPosBounded_of_param_lt hΦ hα hβ hp.le hq.le ε k hparam
  obtain ⟨hae, _⟩ := hbd f hf
  have : NeZero (volume.restrict UpperHalfPlane.upperHalfPlaneSet) :=
    ⟨by rw [Ne, Measure.restrict_eq_zero]
        exact (UpperHalfPlane.isOpen_upperHalfPlaneSet.measure_pos volume ⟨Complex.I, by simp⟩).ne'⟩
  obtain ⟨z₀_ae, hint₀_ae, hz₀_ae⟩ :=
    (hae.and (ae_restrict_mem UpperHalfPlane.isOpen_upperHalfPlaneSet.measurableSet)).exists
  have hm_pow : ∀ (c z : ℂ) (s : ℝ),
      Measurable (fun w : ℂ ↦ c / ((z - star w) ^ ((s : ℝ) : ℂ)) * ((w.im ^ β : ℝ) : ℂ)) :=
    fun _ _ _ ↦ (measurable_const.div
      ((measurable_const.sub Complex.continuous_conj.measurable).pow_const _)).mul
      (Complex.continuous_ofReal.measurable.comp (Complex.continuous_im.measurable.pow_const β))
  have haesm_ker : ∀ z : ℂ,
      AEStronglyMeasurable (fun w : ℂ ↦ bergmanKernel β z w * f w * ((w.im ^ β : ℝ) : ℂ))
        (volume.restrict UpperHalfPlane.upperHalfPlaneSet) := fun z ↦ by
    simpa only [bergmanKernel_def] using
      ((hm_pow (bergmanConst β) z (2 + β)).aestronglyMeasurable.mul hf_meas).congr
        (Eventually.of_forall fun w ↦ by simp only [Pi.mul_apply]; ring)
  intro z₀ hz₀
  have hz₀_im : 0 < z₀.im := hz₀
  let μU : Measure ℂ := volume.restrict UpperHalfPlane.upperHalfPlaneSet
  have hint_dom_z₀ : IntegrableOn (fun w : ℂ ↦ ‖bergmanKernel β z₀ w‖ * ‖f w‖ * w.im ^ β)
      UpperHalfPlane.upperHalfPlaneSet := by
    let C : ℝ := (1 + ‖z₀_ae - z₀‖ / z₀.im) ^ (2 + β)
    have hm_w : AEStronglyMeasurable (fun w : ℂ ↦ ‖bergmanKernel β z₀ w‖ * ‖f w‖ * w.im ^ β)
        μU := by
      have hm_ker : Measurable (fun w : ℂ ↦ ‖bergmanKernel β z₀ w‖ * w.im ^ β) := by
        simp only [bergmanKernel_def]
        exact ((measurable_const.div
          ((measurable_const.sub Complex.continuous_conj.measurable).pow_const _)).norm).mul
          (Complex.continuous_im.measurable.pow_const β)
      exact (hm_ker.aestronglyMeasurable.mul hf_meas.norm).congr
        (Eventually.of_forall fun w ↦ by simp only [Pi.mul_apply]; ring)
    refine (hint₀_ae.const_mul C).mono' hm_w
      ((ae_restrict_iff' UpperHalfPlane.isOpen_upperHalfPlaneSet.measurableSet).mpr
        (Eventually.of_forall fun w hw ↦ ?_))
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (Real.rpow_nonneg (show 0 < w.im from hw).le β))]
    calc ‖bergmanKernel β z₀ w‖ * ‖f w‖ * w.im ^ β
        ≤ (C * ‖bergmanKernel β z₀_ae w‖) * ‖f w‖ * w.im ^ β := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (norm_bergmanKernel_le_of_uhp' hβ hz₀ hz₀_ae hw)
              (norm_nonneg _))
            (Real.rpow_nonneg (show 0 < w.im from hw).le β)
      _ = C * (‖bergmanKernel β z₀_ae w‖ * ‖f w‖ * w.im ^ β) := by ring
  let C_der : ℝ := (2 + β) * (2 : ℝ) ^ (3 + β) / z₀.im
  let bound : ℂ → ℝ := fun w ↦ C_der * (‖bergmanKernel β z₀ w‖ * ‖f w‖ * w.im ^ β)
  let F' : ℂ → ℂ → ℂ := fun z w ↦
    -((2 + β : ℝ) : ℂ) * bergmanConst β / ((z - star w) ^ ((3 + β : ℝ) : ℂ)) *
      f w * ((w.im ^ β : ℝ) : ℂ)
  have hs_nhds : Metric.ball z₀ (z₀.im / 2) ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ (by positivity)
  have hF'_meas : AEStronglyMeasurable (F' z₀) μU :=
    ((hm_pow (-((2 + β : ℝ) : ℂ) * bergmanConst β) z₀ (3 + β)).aestronglyMeasurable.mul
      hf_meas).congr (Eventually.of_forall fun w ↦ by dsimp [F']; ring)
  have hz_ball_im : ∀ {z : ℂ}, z ∈ Metric.ball z₀ (z₀.im / 2) → z₀.im / 2 < z.im := fun {z} hz ↦ by
    have hdist : ‖z - z₀‖ < z₀.im / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have him := (abs_lt.mp ((Complex.abs_im_le_norm (z - z₀)).trans_lt hdist)).1
    rw [Complex.sub_im] at him; linarith
  have h_bound : ∀ᵐ w ∂μU, ∀ z ∈ Metric.ball z₀ (z₀.im / 2), ‖F' z w‖ ≤ bound w := by
    refine (ae_restrict_iff' UpperHalfPlane.isOpen_upperHalfPlaneSet.measurableSet).mpr
      (Eventually.of_forall fun w hw z hz ↦ ?_)
    have hw_im : 0 < w.im := hw; have hzim := hz_ball_im hz
    have hdist : ‖z - z₀‖ < z₀.im / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have him_ge : ∀ {ζ : ℂ}, 0 < ζ.im → ζ.im ≤ ‖ζ - star w‖ := fun {ζ} hζ ↦ by
      have habs := Complex.abs_im_le_norm (ζ - star w)
      rw [Complex.sub_im, Complex.star_def, Complex.conj_im, sub_neg_eq_add,
        abs_of_pos (by linarith), ← Complex.star_def] at habs; linarith
    have hz_im_le : z₀.im / 2 ≤ ‖z - star w‖ :=
      (by linarith : z₀.im / 2 ≤ z.im).trans (him_ge (by linarith))
    have hz0_im_le := him_ge hz₀_im
    have hcmp : ‖z₀ - star w‖ ≤ 2 * ‖z - star w‖ := by
      calc ‖z₀ - star w‖ = ‖(z₀ - z) + (z - star w)‖ := by ring_nf
        _ ≤ ‖z₀ - z‖ + ‖z - star w‖ := norm_add_le _ _
        _ ≤ z₀.im / 2 + ‖z - star w‖ := by rw [norm_sub_rev]; linarith
        _ ≤ 2 * ‖z - star w‖ := by linarith
    have hz_ne : z - star w ≠ 0 := fun h ↦ by rw [h, norm_zero] at hz_im_le; linarith
    have hz0_ne : z₀ - star w ≠ 0 := fun h ↦ by rw [h, norm_zero] at hz0_im_le; linarith
    have hr1 : ‖z - star w‖ ^ (-(3 + β)) ≤ (2 : ℝ) ^ (3 + β) * ‖z₀ - star w‖ ^ (-(3 + β)) := by
      have hle := Real.rpow_le_rpow_of_nonpos (by linarith : 0 < ‖z₀ - star w‖) hcmp
        (by linarith : -(3 + β) ≤ 0)
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg _),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at hle
      have hm := mul_le_mul_of_nonneg_left hle
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (3 + β))
      rwa [← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos (by norm_num) _).ne', one_mul] at hm
    have hr2 : ‖z₀ - star w‖ ^ (-(3 + β)) ≤ z₀.im⁻¹ * ‖z₀ - star w‖ ^ (-(2 + β)) := by
      rw [show -(3 + β) = (-1) + -(2 + β) by ring,
        Real.rpow_add (by linarith : 0 < ‖z₀ - star w‖), Real.rpow_neg_one]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hz₀_im hz0_im_le)
        (Real.rpow_nonneg (norm_nonneg _) _)
    have h12 := hr1.trans (mul_le_mul_of_nonneg_left hr2 (by positivity))
    dsimp only [F', bound, C_der]
    rw [norm_mul, norm_mul, norm_div, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (by linarith : 0 ≤ 2 + β), norm_cpow_ofReal_of_ne_zero hz_ne,
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hw_im.le β),
      bergmanKernel_def, norm_div, norm_cpow_ofReal_of_ne_zero hz0_ne, div_eq_mul_inv,
      div_eq_mul_inv, div_eq_mul_inv, ← Real.rpow_neg (norm_nonneg _),
      ← Real.rpow_neg (norm_nonneg _)]
    have h2β : 0 ≤ 2 + β := by linarith
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h12
      (by positivity)) (norm_nonneg _)) (Real.rpow_nonneg hw_im.le β)).trans_eq (by ring)
  have h_diff : ∀ᵐ w ∂μU, ∀ z ∈ Metric.ball z₀ (z₀.im / 2),
      HasDerivAt (fun z ↦ bergmanKernel β z w * f w * ((w.im ^ β : ℝ) : ℂ)) (F' z w) z := by
    refine (ae_restrict_iff' UpperHalfPlane.isOpen_upperHalfPlaneSet.measurableSet).mpr
      (Eventually.of_forall fun w hw z hz ↦ ?_)
    have hw_im : 0 < w.im := hw; have hzim := hz_ball_im hz
    have hslit : z - star w ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inr (by simp; linarith))
    have hd1 : HasDerivAt (fun z ↦ (z - star w) ^ ((2 + β : ℝ) : ℂ))
        (((2 + β : ℝ) : ℂ) * (z - star w) ^ (((2 + β : ℝ) : ℂ) - 1)) z := by
      simpa using HasDerivAt.cpow_const ((hasDerivAt_id z).sub_const (star w)) hslit
    have hne_base := Complex.slitPlane_ne_zero hslit
    have hne_pow : (z - star w) ^ ((2 + β : ℝ) : ℂ) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl hne_base)
    have hd2 : HasDerivAt (fun z ↦ bergmanKernel β z w)
        (-((2 + β : ℝ) : ℂ) * bergmanConst β / ((z - star w) ^ ((3 + β : ℝ) : ℂ))) z := by
      simp only [bergmanKernel_def]
      refine ((hasDerivAt_const z (bergmanConst β)).div hd1 hne_pow).congr_deriv ?_
      rw [show ((3 + β : ℝ) : ℂ) = ((2 + β : ℝ) : ℂ) + 1 by push_cast; ring,
        Complex.cpow_add _ _ hne_base, Complex.cpow_one]
      have hpow_split : (z - star w) ^ ((2 + β : ℝ) : ℂ) =
          (z - star w) ^ (((2 + β : ℝ) : ℂ) - 1) * (z - star w) := by
        conv_rhs => arg 2; rw [← Complex.cpow_one (z - star w)]
        rw [← Complex.cpow_add _ _ hne_base, show ((2 + β : ℝ) : ℂ) - 1 + 1 = _ by ring]
      rw [hpow_split]; field_simp [hne_base, hne_pow]; ring
    simpa [F'] using (hd2.mul_const (f w)).mul_const (((w.im ^ β : ℝ) : ℂ))
  have hint0 : Integrable (fun w ↦ bergmanKernel β z₀ w * f w * ((w.im ^ β : ℝ) : ℂ)) μU :=
    hint_dom_z₀.mono' (haesm_ker z₀)
      ((ae_restrict_iff' UpperHalfPlane.isOpen_upperHalfPlaneSet.measurableSet).mpr
        (Eventually.of_forall fun w hw ↦ by
          rw [norm_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (Real.rpow_nonneg (show 0 < w.im from hw).le β)]))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds
    (Filter.eventually_of_mem hs_nhds fun z _ ↦ haesm_ker z) hint0 hF'_meas
    h_bound (hint_dom_z₀.const_mul C_der) h_diff).2.differentiableAt.differentiableWithinAt

private lemma bergmanPairing_bergmanProj_right
    {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ) {α p p' q q' : ℝ}
    (hα : -1 < α) (hp : p.HolderConjugate p') (hq : q.HolderConjugate q')
    (ε : Bool × Bool) (k : ℝ) {f₀ h : ℂ → ℂ}
    (hf₀ : MemMixedBergman (omegaWeight Φ ε k) α p q f₀)
    (hh : MeasureTheory.MemProdLp (fun yx : ℝ × ℝ ↦ h (uhpCoord yx))
      (ENNReal.ofReal q') (ENNReal.ofReal p')
      (uhpVerticalMeasure (omegaWeight Φ ε (k * (1 - q'))) α) volume) :
    bergmanPairing α f₀ (bergmanProj α h) = bergmanPairing α f₀ h := by
  have hq_param : α + 1 < q * (α + 1) := by nlinarith [hq.lt]
  let μU : Measure ℂ := volume.restrict UpperHalfPlane.upperHalfPlaneSet
  have hU_meas := UpperHalfPlane.isOpen_upperHalfPlaneSet.measurableSet
  have hf₀_meas : AEStronglyMeasurable f₀ μU := hf₀.1.continuousOn.aestronglyMeasurable hU_meas
  have hh_meas := aestronglyMeasurable_uhp_of_memProdLp hΦ.isGrowthFunction hh
  have hm_ker : Measurable (Function.uncurry fun z w : ℂ ↦
      bergmanKernel α z w * ((w.im ^ α : ℝ) : ℂ)) := by
    simp only [bergmanKernel_def]
    exact (measurable_const.div ((measurable_fst.sub
      (Complex.continuous_conj.measurable.comp measurable_snd)).pow_const _)).mul
      (Complex.continuous_ofReal.measurable.comp
        ((Complex.continuous_im.measurable.comp measurable_snd).pow_const α))
  let Φ₂ : ℂ × ℂ → ℂ := fun wz ↦
    f₀ wz.1 * ((wz.1.im ^ α : ℝ) : ℂ) * bergmanKernel α wz.2 wz.1 *
      star (h wz.2) * ((wz.2.im ^ α : ℝ) : ℂ)
  have hΦ₂_aesm : AEStronglyMeasurable Φ₂ (μU.prod μU) :=
    (((hm_ker.comp measurable_swap).mul (Complex.continuous_ofReal.measurable.comp
        ((Complex.continuous_im.measurable.comp measurable_snd).pow_const
          α))).aestronglyMeasurable.mul
      ((hf₀_meas.comp_fst (ν := μU)).mul ((Continuous.comp_aestronglyMeasurable
        continuous_star hh_meas).comp_snd (μ := μU)))).congr
      (Eventually.of_forall fun wz ↦ by
        simp only [Φ₂, Pi.mul_apply, Function.comp_apply, Function.uncurry, Prod.swap]; ring)
  obtain ⟨_, _, hbd_pos⟩ := isBergmanProjPosBounded_of_param_lt
    hΦ hα hα hp.lt.le hq.lt.le ε k hq_param
  obtain ⟨hae_pos, hnorm_pos⟩ := hbd_pos f₀ hf₀.2
  have hΦ₂_int : Integrable Φ₂ (μU.prod μU) := by
    rw [integrable_prod_iff' hΦ₂_aesm]
    refine ⟨?_, ?_⟩
    · filter_upwards [hae_pos, ae_restrict_mem hU_meas, hΦ₂_aesm.prodMk_right] with
        z hz_int hz_uhp hslice_aesm
      have hz_im : 0 < z.im := hz_uhp
      refine (hz_int.const_mul (‖h z‖ * z.im ^ α)).mono' hslice_aesm
        ((ae_restrict_iff' hU_meas).mpr (Eventually.of_forall fun w hw_uhp ↦ ?_))
      dsimp only [Φ₂]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (show 0 < w.im from hw_uhp).le α),
        Real.norm_of_nonneg (Real.rpow_nonneg hz_im.le α), norm_star]
      exact le_of_eq (by ring)
    let P_pos : ℂ → ℂ := fun z ↦ ((bergmanProjPos α (fun w ↦ ‖f₀ w‖) z : ℝ) : ℂ)
    let h_abs : ℂ → ℂ := fun z ↦ ((‖h z‖ : ℝ) : ℂ)
    have hP_pos_aesm : AEStronglyMeasurable (fun yx : ℝ × ℝ ↦ P_pos (uhpCoord yx))
        ((uhpVerticalMeasure (omegaWeight Φ ε k) α).prod volume) := by
      have hm1 : Measurable (fun q : (ℝ × ℝ) × ℂ ↦
          ‖bergmanKernel α (uhpCoord q.1) q.2‖ * q.2.im ^ α) := by
        simp only [bergmanKernel_def]
        have hsub : Measurable (fun q : (ℝ × ℝ) × ℂ ↦ uhpCoord q.1 - star q.2) :=
          ((Complex.continuous_ofReal.measurable.comp measurable_snd |>.add
            ((Complex.continuous_ofReal.measurable.comp measurable_fst).mul
              measurable_const)).comp measurable_fst).sub
            (Complex.continuous_conj.measurable.comp measurable_snd)
        exact ((measurable_const.div (hsub.pow_const ((2 + α : ℝ) : ℂ))).norm).mul
          ((Complex.continuous_im.measurable.comp measurable_snd).pow_const α)
      have hm_pair : AEStronglyMeasurable
          (Function.uncurry fun yx w ↦ ‖bergmanKernel α (uhpCoord yx) w‖ * ‖f₀ w‖ * w.im ^ α)
          (((uhpVerticalMeasure (omegaWeight Φ ε k) α).prod volume).prod μU) :=
        (hm1.aestronglyMeasurable.mul (hf₀_meas.norm.comp_snd
          (μ := (uhpVerticalMeasure (omegaWeight Φ ε k) α).prod volume))).congr
          (Eventually.of_forall fun ⟨yx, w⟩ ↦ by
            simp only [Pi.mul_apply, Function.uncurry]; ring)
      exact Complex.continuous_ofReal.comp_aestronglyMeasurable hm_pair.integral_prod_right'
    have hP_pos_mem : MeasureTheory.MemProdLp (fun yx : ℝ × ℝ ↦ P_pos (uhpCoord yx))
        (ENNReal.ofReal q) (ENNReal.ofReal p)
        (uhpVerticalMeasure (omegaWeight Φ ε k) α) volume :=
      MeasureTheory.memProdLp_iff.mpr ⟨hP_pos_aesm, hnorm_pos.trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf₀.2.eProdLpNorm_lt_top)⟩
    have hh_abs_mem : MeasureTheory.MemProdLp (fun yx : ℝ × ℝ ↦ h_abs (uhpCoord yx))
        (ENNReal.ofReal q') (ENNReal.ofReal p')
        (uhpVerticalMeasure (omegaWeight Φ ε (k * (1 - q'))) α) volume := by
      refine MeasureTheory.memProdLp_iff.mpr
        ⟨Complex.continuous_ofReal.comp_aestronglyMeasurable hh.aestronglyMeasurable.norm, ?_⟩
      have heq : MeasureTheory.eProdLpNorm (fun yx : ℝ × ℝ ↦ h_abs (uhpCoord yx))
          (ENNReal.ofReal q') (ENNReal.ofReal p')
          (uhpVerticalMeasure (omegaWeight Φ ε (k * (1 - q'))) α) volume =
        MeasureTheory.eProdLpNorm (fun yx : ℝ × ℝ ↦ h (uhpCoord yx))
          (ENNReal.ofReal q') (ENNReal.ofReal p')
          (uhpVerticalMeasure (omegaWeight Φ ε (k * (1 - q'))) α) volume := by
        simp only [MeasureTheory.eProdLpNorm_def]
        refine eLpNorm_congr_ae
          (f := fun y ↦ eLpNorm (fun x : ℝ ↦ h_abs (uhpCoord (y, x))) (ENNReal.ofReal p') volume) ?_
        filter_upwards [hh.aestronglyMeasurable.prodMk_left] with y hy_m
        exact eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp_aestronglyMeasurable hy_m.norm)
          hy_m (Eventually.of_forall fun x ↦ by
            simp only [h_abs, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)])
      rw [heq]; exact hh.eProdLpNorm_lt_top
    have hint_pair := (integrableOn_bergmanPairing_iff hΦ.isGrowthFunction ε k α P_pos h_abs).mpr
      (integrable_mul_uhpVerticalMeasure_of_memProdLp
        hΦ.isGrowthFunction ε k α hp hq hP_pos_mem hh_abs_mem)
    refine hint_pair.norm.congr ?_
    filter_upwards [hae_pos, ae_restrict_mem hU_meas] with z hz_int hz_uhp
    have hz_im : 0 < z.im := hz_uhp
    have hpos_nn : 0 ≤ bergmanProjPos α (fun w ↦ ‖f₀ w‖) z :=
      setIntegral_nonneg hU_meas fun w hw ↦
        mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (Real.rpow_nonneg (show 0 < w.im from hw).le α)
    have hnorm_z : ∫ w, ‖Φ₂ (w, z)‖ ∂μU =
        bergmanProjPos α (fun w ↦ ‖f₀ w‖) z * ‖h z‖ * z.im ^ α := by
      have heq_w : Set.EqOn (fun w : ℂ ↦ ‖Φ₂ (w, z)‖)
          (fun w : ℂ ↦ (‖bergmanKernel α z w‖ * ‖f₀ w‖ * w.im ^ α) * (‖h z‖ * z.im ^ α))
          UpperHalfPlane.upperHalfPlaneSet := fun w hw ↦ by
        dsimp only [Φ₂]
        rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (show 0 < w.im from hw).le α),
          Real.norm_of_nonneg (Real.rpow_nonneg hz_im.le α), norm_star]
        ring
      rw [setIntegral_congr_fun hU_meas heq_w, integral_mul_const, bergmanProjPos_def]; ring
    rw [hnorm_z]; dsimp only [P_pos, h_abs]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hpos_nn, Real.norm_of_nonneg (Real.rpow_nonneg hz_im.le α),
      norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  have hswap := MeasureTheory.integral_integral_swap (f := fun w z ↦ Φ₂ (w, z)) hΦ₂_int
  have hlhs : ∫ w, (∫ z, Φ₂ (w, z) ∂μU) ∂μU = bergmanPairing α f₀ (bergmanProj α h) := by
    rw [bergmanPairing_def]
    refine setIntegral_congr_fun hU_meas fun w hw ↦ ?_
    have hinner :
        ∫ z, Φ₂ (w, z) ∂μU = (f₀ w * ((w.im ^ α : ℝ) : ℂ)) * star (bergmanProj α h w) := by
      rw [bergmanProj_def, Complex.star_def, ← integral_conj, ← integral_const_mul]
      refine setIntegral_congr_fun hU_meas fun z hz ↦ ?_
      dsimp only [Φ₂]
      rw [← Complex.star_def, star_mul, star_mul, star_bergmanKernel α hz hw,
        Complex.star_def, Complex.conj_ofReal]; ring
    rw [hinner]; ring
  have hrhs : ∫ z, (∫ w, Φ₂ (w, z) ∂μU) ∂μU = bergmanPairing α f₀ h := by
    rw [bergmanPairing_def]
    refine setIntegral_congr_fun hU_meas fun z hz ↦ ?_
    have hinner :
        ∫ w, Φ₂ (w, z) ∂μU = bergmanProj α f₀ z * (star (h z) * ((z.im ^ α : ℝ) : ℂ)) := by
      rw [bergmanProj_def, ← integral_mul_const]
      refine setIntegral_congr_fun hU_meas fun w _ ↦ by dsimp only [Φ₂]; ring
    rw [hinner, bergmanProj_eq_self_all_k hΦ hα hα hp.lt.le hq.lt.le ε k hq_param hf₀ hz]
    ring
  rw [← hlhs, hswap, hrhs]

end BergmanProjSelfAdjoint

/-! ### 5. Topological Dual Identification -/

section DualIdentification

private lemma memMixedBergmanSpace_eq_toMixedBergman
    {Ω : ℝ → ℝ} {α p q : ℝ}
    {u : MixedBergmanSpace Ω α p q} {f₀ : ℂ → ℂ} (hf₀ : MemMixedBergman Ω α p q f₀)
    (hu : (⇑u.1 : ℝ × ℝ → ℂ) =ᵐ[(uhpVerticalMeasure Ω α).prod volume]
      fun yx ↦ f₀ (uhpCoord yx)) : u = hf₀.toMixedBergman :=
  Subtype.ext (MeasureTheory.MixedLp.ext (hu.trans hf₀.2.coeFn_toMixedLp.symm))

private lemma eProdLpNorm_conj_mul_weight_rpow_neg_fn
    {Φ : ℝ → ℝ} (hΦ : IsGrowthFunction Φ) (ε : Bool × Bool) (k α : ℝ) {p' q q' : ℝ}
    (hq : q.HolderConjugate q') {G : ℝ × ℝ → ℂ}
    (hG_meas : AEStronglyMeasurable G
      ((uhpVerticalMeasure (omegaWeight Φ ε (k * (1 - q'))) α).prod volume)) :
    MeasureTheory.eProdLpNorm
        (fun yx : ℝ × ℝ ↦ star (G yx) * (((weightOmega Φ ε yx.1) ^ (-k) : ℝ) : ℂ))
        (ENNReal.ofReal q') (ENNReal.ofReal p')
        (uhpVerticalMeasure (omegaWeight Φ ε k) α) volume =
      MeasureTheory.eProdLpNorm G (ENNReal.ofReal q') (ENNReal.ofReal p')
        (uhpVerticalMeasure (omegaWeight Φ ε (k * (1 - q'))) α) volume := by
  let g₀ : ℂ → ℂ := fun z ↦ G (z.im, z.re)
  have hg₀_eq : (fun yx : ℝ × ℝ ↦ g₀ (uhpCoord yx)) = G := by
    ext yx; simp [g₀, uhpCoord_im, uhpCoord_re]
  rw [← hg₀_eq]
  simpa only [eMixedUhNorm_def] using
    eProdLpNorm_conj_mul_weight_rpow_neg hΦ ε k α (p' := p') hq
      (by simpa only [hg₀_eq] using hG_meas)

private lemma bergmanDual_memProdLp
    {Φ : ℝ → ℝ} (hΦ : IsGrowthFunction Φ) (ε : Bool × Bool) (k α : ℝ) {p' q q' : ℝ}
    (hq : q.HolderConjugate q')
    (g : MeasureTheory.MixedLp ℂ (ENNReal.ofReal q') (ENNReal.ofReal p')
      (uhpVerticalMeasure (omegaWeight Φ ε (k * (1 - q'))) α) volume) :
    MeasureTheory.MemProdLp
      (fun yx : ℝ × ℝ ↦ star (⇑g yx) * (((weightOmega Φ ε yx.1) ^ (-k) : ℝ) : ℂ))
      (ENNReal.ofReal q') (ENNReal.ofReal p')
      (uhpVerticalMeasure (omegaWeight Φ ε k) α) volume := by
  have hac := (ac_uhpVerticalMeasure_rpow hΦ ε k (k * (1 - q')) α).prod
    (Measure.AbsolutelyContinuous.rfl (μ := (volume : Measure ℝ)))
  refine MeasureTheory.memProdLp_iff.mpr
    ⟨(Continuous.comp_aestronglyMeasurable continuous_star
        ((MeasureTheory.MixedLp.aestronglyMeasurable g).mono_ac hac)).mul
      (aestronglyMeasurable_weightOmega_rpow hΦ ε k (-k) α), ?_⟩
  rw [eProdLpNorm_conj_mul_weight_rpow_neg_fn hΦ ε k α hq
    (MeasureTheory.MixedLp.aestronglyMeasurable g)]
  exact MeasureTheory.MixedLp.eProdLpNorm_lt_top g

private lemma bergmanDual_integrable
    {Φ : ℝ → ℝ} (hΦ : IsGrowthFunction Φ) (ε : Bool × Bool) (k α : ℝ) {p p' q q' : ℝ}
    (hp : p.HolderConjugate p') (hq : q.HolderConjugate q')
    (g : MixedBergmanSpace (omegaWeight Φ ε (k * (1 - q'))) α p' q')
    (f : MixedBergmanSpace (omegaWeight Φ ε k) α p q) :
    Integrable
      (fun yx : ℝ × ℝ ↦ ⇑f.1 yx * (star (⇑g.1 yx) * (((weightOmega Φ ε yx.1) ^ (-k) : ℝ) : ℂ)))
      ((uhpVerticalMeasure (omegaWeight Φ ε k) α).prod (volume : Measure ℝ)) := by
  have := sigmaFinite_uhpVerticalMeasure (omegaWeight Φ ε k) α
  have := hq.ennrealOfReal; have := hp.ennrealOfReal
  have hG := bergmanDual_memProdLp hΦ ε k α hq g.1
  exact (MeasureTheory.MixedLp.integrable_mul
    (q := ENNReal.ofReal q) (q' := ENNReal.ofReal q')
    (r := ENNReal.ofReal p) (r' := ENNReal.ofReal p')
    (hG.toMixedLp _) f.1).congr
    (hG.coeFn_toMixedLp.mono fun _ h ↦ by dsimp only; rw [h, mul_comm])

private lemma bergmanDual_norm_le
    {Φ : ℝ → ℝ} (hΦ : IsGrowthFunction Φ) (ε : Bool × Bool) (k α : ℝ) {p p' q q' : ℝ}
    (hp : p.HolderConjugate p') (hq : q.HolderConjugate q')
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q')] [Fact (1 ≤ ENNReal.ofReal p')]
    (g : MixedBergmanSpace (omegaWeight Φ ε (k * (1 - q'))) α p' q')
    (f : MixedBergmanSpace (omegaWeight Φ ε k) α p q) :
    ‖∫ yx : ℝ × ℝ, ⇑f.1 yx * (star (⇑g.1 yx) * (((weightOmega Φ ε yx.1) ^ (-k) : ℝ) : ℂ))
      ∂((uhpVerticalMeasure (omegaWeight Φ ε k) α).prod (volume : Measure ℝ))‖ ≤ ‖g‖ * ‖f‖ := by
  let μ₁ := uhpVerticalMeasure (omegaWeight Φ ε k) α
  have := sigmaFinite_uhpVerticalMeasure (omegaWeight Φ ε k) α
  have := hq.ennrealOfReal; have := hp.ennrealOfReal
  have he := (MeasureTheory.enorm_integral_mul_le_eProdLpNorm
    (q := ENNReal.ofReal q) (q' := ENNReal.ofReal q')
    (r := ENNReal.ofReal p) (r' := ENNReal.ofReal p') (⇑f.1)
    (fun yx : ℝ × ℝ ↦ star (⇑g.1 yx) * (((weightOmega Φ ε yx.1) ^ (-k) : ℝ) : ℂ))).trans_eq (by
      rw [eProdLpNorm_conj_mul_weight_rpow_neg_fn hΦ ε k α hq
        (MeasureTheory.MixedLp.aestronglyMeasurable g.1)])
  have hle : ‖∫ yx : ℝ × ℝ,
      ⇑f.1 yx * (star (⇑g.1 yx) * (((weightOmega Φ ε yx.1) ^ (-k) : ℝ) : ℂ))
      ∂(μ₁.prod (volume : Measure ℝ))‖ ≤ ‖f‖ * ‖g‖ := by
    rw [← Submodule.norm_coe f, ← Submodule.norm_coe g,
      MeasureTheory.MixedLp.norm_def, MeasureTheory.MixedLp.norm_def]
    simpa only [toReal_eNorm, ENNReal.toReal_mul] using
      ENNReal.toReal_mono (ENNReal.mul_lt_top
        (MeasureTheory.MixedLp.eProdLpNorm_lt_top f.1)
        (MeasureTheory.MixedLp.eProdLpNorm_lt_top g.1)).ne he
  exact hle.trans_eq (mul_comm _ _)

private def bergmanDualSemilinearFun
    {Φ : ℝ → ℝ} (hΦ : IsGrowthFunction Φ) (ε : Bool × Bool) (k α : ℝ) {p p' q q' : ℝ}
    (hp : p.HolderConjugate p') (hq : q.HolderConjugate q')
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q')] [Fact (1 ≤ ENNReal.ofReal p')]
    (g : MixedBergmanSpace (omegaWeight Φ ε (k * (1 - q'))) α p' q') :
    StrongDual ℂ (MixedBergmanSpace (omegaWeight Φ ε k) α p q) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ yx : ℝ × ℝ,
        ⇑f.1 yx * (star (⇑g.1 yx) * (((weightOmega Φ ε yx.1) ^ (-k) : ℝ) : ℂ))
        ∂((uhpVerticalMeasure (omegaWeight Φ ε k) α).prod (volume : Measure ℝ))
      map_add' := fun f₁ f₂ ↦ by
        rw [← integral_add (bergmanDual_integrable hΦ ε k α hp hq g f₁)
          (bergmanDual_integrable hΦ ε k α hp hq g f₂)]
        refine integral_congr_ae ?_
        filter_upwards [MeasureTheory.MixedLp.coeFn_add f₁.1 f₂.1] with yx h
        rw [Submodule.coe_add, h, Pi.add_apply]; ring
      map_smul' := fun c f ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [MeasureTheory.MixedLp.coeFn_smul c f.1] with yx h
        rw [Submodule.coe_smul, h, Pi.smul_apply, smul_eq_mul]; ring }
    ‖g‖ (bergmanDual_norm_le hΦ ε k α hp hq g)

private def bergmanDualSemilinear
    {Φ : ℝ → ℝ} (hΦ : IsGrowthFunction Φ) (ε : Bool × Bool) (k α : ℝ) {p p' q q' : ℝ}
    (hp : p.HolderConjugate p') (hq : q.HolderConjugate q')
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q')] [Fact (1 ≤ ENNReal.ofReal p')] :
    MixedBergmanSpace (omegaWeight Φ ε (k * (1 - q'))) α p' q' →SL[starRingEnd ℂ]
      StrongDual ℂ (MixedBergmanSpace (omegaWeight Φ ε k) α p q) :=
  have hac := (ac_uhpVerticalMeasure_rpow hΦ ε k (k * (1 - q')) α).prod
    (Measure.AbsolutelyContinuous.rfl (μ := (volume : Measure ℝ)))
  LinearMap.mkContinuous
    { toFun := bergmanDualSemilinearFun hΦ ε k α hp hq
      map_add' := fun g₁ g₂ ↦ by
        ext f
        simp only [bergmanDualSemilinearFun, LinearMap.mkContinuous_apply,
          LinearMap.coe_mk, AddHom.coe_mk, add_apply]
        rw [← integral_add (bergmanDual_integrable hΦ ε k α hp hq g₁ f)
          (bergmanDual_integrable hΦ ε k α hp hq g₂ f)]
        refine integral_congr_ae ?_
        filter_upwards [hac.ae_eq (MeasureTheory.MixedLp.coeFn_add g₁.1 g₂.1)] with yx h
        rw [Submodule.coe_add, h, Pi.add_apply, star_add]; ring
      map_smul' := fun c g ↦ by
        ext f
        simp only [bergmanDualSemilinearFun, LinearMap.mkContinuous_apply,
          LinearMap.coe_mk, AddHom.coe_mk, smul_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [hac.ae_eq (MeasureTheory.MixedLp.coeFn_smul c g.1)] with yx h
        rw [Submodule.coe_smul, h, Pi.smul_apply, star_smul, starRingEnd_apply]; ring }
    1 (fun g ↦ (LinearMap.mkContinuous_norm_le _ (norm_nonneg g)
      (bergmanDual_norm_le hΦ ε k α hp hq g)).trans_eq (one_mul _).symm)

private lemma bergmanDualSemilinear_apply_toMixedBergman
    {Φ : ℝ → ℝ} (hΦ : IsGrowthFunction Φ) (ε : Bool × Bool) (k α : ℝ) {p p' q q' : ℝ}
    (hp : p.HolderConjugate p') (hq : q.HolderConjugate q')
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q')] [Fact (1 ≤ ENNReal.ofReal p')]
    {f₀ g₀ : ℂ → ℂ}
    (hf₀ : MemMixedBergman (omegaWeight Φ ε k) α p q f₀)
    (hg₀ : MemMixedBergman (omegaWeight Φ ε (k * (1 - q'))) α p' q' g₀) :
    bergmanDualSemilinear hΦ ε k α hp hq hg₀.toMixedBergman hf₀.toMixedBergman =
      bergmanPairing α f₀ g₀ := by
  have hac := (ac_uhpVerticalMeasure_rpow hΦ ε k (k * (1 - q')) α).prod
    (Measure.AbsolutelyContinuous.rfl (μ := (volume : Measure ℝ)))
  rw [bergmanPairing_eq_integral_uhpVerticalMeasure hΦ ε k α f₀ g₀]
  change ∫ yx : ℝ × ℝ, ⇑(hf₀.toMixedBergman).1 yx *
        (star (⇑(hg₀.toMixedBergman).1 yx) * (((weightOmega Φ ε yx.1) ^ (-k) : ℝ) : ℂ))
      ∂((uhpVerticalMeasure (omegaWeight Φ ε k) α).prod (volume : Measure ℝ)) = _
  refine integral_congr_ae ?_
  filter_upwards [hf₀.2.coeFn_toMixedLp, hac.ae_eq hg₀.2.coeFn_toMixedLp] with yx hfae hgae
  have hf_eq : ⇑(hf₀.toMixedBergman).1 yx = f₀ (uhpCoord yx) := hfae
  have hg_eq : ⇑(hg₀.toMixedBergman).1 yx = g₀ (uhpCoord yx) := hgae
  rw [hf_eq, hg_eq]

private lemma exists_bergmanDual_witness
    {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ) {α p p' q q' : ℝ}
    (hα : -1 < α) (hp : p.HolderConjugate p') (hq : q.HolderConjugate q')
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q')] [Fact (1 ≤ ENNReal.ofReal p')]
    (ε : Bool × Bool) (k : ℝ) :
    ∃ C_P : ℝ, 0 < C_P ∧
      ∀ Λ : StrongDual ℂ (MixedBergmanSpace (omegaWeight Φ ε k) α p q),
        ∃ (g₀ : ℂ → ℂ) (hg₀ : MemMixedBergman (omegaWeight Φ ε (k * (1 - q'))) α p' q' g₀),
          ‖hg₀.toMixedBergman‖ ≤ C_P * ‖Λ‖ ∧
          ∀ {f₀ : ℂ → ℂ} (hf₀ : MemMixedBergman (omegaWeight Φ ε k) α p q f₀),
            Λ hf₀.toMixedBergman = bergmanPairing α f₀ g₀ := by
  have hq'_param : α + 1 < q' * (α + 1) := by nlinarith [hq.symm.lt]
  obtain ⟨C_P, hCP0, hPbd⟩ := isBergmanProjBounded_of_pos hΦ.isGrowthFunction
    (isBergmanProjPosBounded_of_param_lt hΦ hα hα hp.symm.lt.le hq.symm.lt.le
      ε (k * (1 - q')) hq'_param)
  refine ⟨C_P, hCP0, fun Λ ↦ ?_⟩
  let μ₁ := uhpVerticalMeasure (omegaWeight Φ ε k) α
  let μ₂ := uhpVerticalMeasure (omegaWeight Φ ε (k * (1 - q'))) α
  have : SigmaFinite μ₁ := sigmaFinite_uhpVerticalMeasure _ _
  have := hq.ennrealOfReal; have := hp.ennrealOfReal
  obtain ⟨Λ_ext, hΛ_ext, hΛ_norm⟩ :=
    exists_extension_norm_eq (MixedBergmanSpace (omegaWeight Φ ε k) α p q) Λ
  let E_dual := MeasureTheory.MixedLp.dualEquiv ℂ (ENNReal.ofReal q) (ENNReal.ofReal q')
    (ENNReal.ofReal p) (ENNReal.ofReal p') μ₁ (volume : Measure ℝ)
    (ENNReal.one_lt_ofReal.mpr hq.lt) ENNReal.ofReal_ne_top
    (ENNReal.one_lt_ofReal.mpr hp.lt) ENNReal.ofReal_ne_top
  let ψ := E_dual.symm Λ_ext
  let h : ℂ → ℂ := fun z ↦ star (ψ (z.im, z.re)) * (((weightOmega Φ ε z.im) ^ k : ℝ) : ℂ)
  have hh_norm_eq : eMixedUhNorm (omegaWeight Φ ε (k * (1 - q'))) α p' q' h =
      MeasureTheory.eProdLpNorm (⇑ψ) (ENNReal.ofReal q') (ENNReal.ofReal p') μ₁ volume :=
    eMixedUhNorm_conj_mul_weight_rpow hΦ.isGrowthFunction ε k α hq
      (MeasureTheory.MixedLp.aestronglyMeasurable ψ)
  have hh_aesm : AEStronglyMeasurable (fun yx : ℝ × ℝ ↦ h (uhpCoord yx)) (μ₂.prod volume) :=
    (((Continuous.comp_aestronglyMeasurable continuous_star
        (MeasureTheory.MixedLp.aestronglyMeasurable ψ)).mul
      (aestronglyMeasurable_weightOmega_rpow hΦ.isGrowthFunction ε k k α)).congr
      (Eventually.of_forall fun yx ↦ by simp [h])).mono_ac
      ((ac_uhpVerticalMeasure_rpow hΦ.isGrowthFunction ε (k * (1 - q')) k α).prod
        Measure.AbsolutelyContinuous.rfl)
  have hh_mem : MeasureTheory.MemProdLp (fun yx : ℝ × ℝ ↦ h (uhpCoord yx))
      (ENNReal.ofReal q') (ENNReal.ofReal p') μ₂ volume :=
    MeasureTheory.memProdLp_iff.mpr ⟨hh_aesm,
      by rw [← eMixedUhNorm_def, hh_norm_eq]; exact MeasureTheory.MixedLp.eProdLpNorm_lt_top ψ⟩
  let g₀ : ℂ → ℂ := bergmanProj α h
  obtain ⟨_, hP_norm⟩ := hPbd h hh_mem
  have hg₀ : MemMixedBergman (omegaWeight Φ ε (k * (1 - q'))) α p' q' g₀ :=
    memMixedBergman_of_eMixedUhNorm_lt_top
      (bergmanProj_differentiableOn_of_memProdLp hΦ hα hα hp.symm.lt hq.symm.lt
        ε (k * (1 - q')) hq'_param hh_mem)
      (hP_norm.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (by rw [hh_norm_eq]; exact MeasureTheory.MixedLp.eProdLpNorm_lt_top ψ)))
  refine ⟨g₀, hg₀, ?_, fun {f₀} hf₀ ↦ ?_⟩
  · rw [norm_toMixedBergman]
    calc (eMixedUhNorm (omegaWeight Φ ε (k * (1 - q'))) α p' q' g₀).toReal
        ≤ (ENNReal.ofReal C_P * eMixedUhNorm (omegaWeight Φ ε (k * (1 - q'))) α p' q' h).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (by rw [hh_norm_eq]; exact MeasureTheory.MixedLp.eProdLpNorm_lt_top ψ)).ne hP_norm
      _ = C_P * ‖Λ‖ := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCP0.le, hh_norm_eq,
            ← MeasureTheory.MixedLp.norm_def, LinearIsometryEquiv.norm_map, hΛ_norm]
  · have hpair_ext : Λ_ext ↑hf₀.toMixedBergman =
        ∫ yx : ℝ × ℝ, ⇑ψ yx * ⇑(hf₀.toMixedBergman).1 yx ∂(μ₁.prod (volume : Measure ℝ)) :=
      (MeasureTheory.MixedLp.integral_dualEquiv_symm_mul
        (q' := ENNReal.ofReal q') (r' := ENNReal.ofReal p')
        (ENNReal.one_lt_ofReal.mpr hq.lt) ENNReal.ofReal_ne_top
        (ENNReal.one_lt_ofReal.mpr hp.lt) ENNReal.ofReal_ne_top Λ_ext
        (hf₀.toMixedBergman).1).symm
    rw [bergmanPairing_bergmanProj_right hΦ hα hp hq ε k hf₀ hh_mem,
      bergmanPairing_eq_integral_uhpVerticalMeasure hΦ.isGrowthFunction ε k α f₀ h,
      ← hΛ_ext hf₀.toMixedBergman, hpair_ext]
    refine integral_congr_ae (hf₀.2.coeFn_toMixedLp.mono fun yx hfae ↦ ?_)
    have hfae' : ⇑(hf₀.toMixedBergman).1 yx = f₀ (uhpCoord yx) := hfae
    dsimp only [ψ, h]
    rw [hfae', uhpCoord_im, uhpCoord_re, star_mul, star_star, Complex.star_def,
      Complex.conj_ofReal]
    have hmul := weightOmega_rpow_mul_neg Φ ε k yx.1
    calc ⇑(E_dual.symm Λ_ext) yx * f₀ (uhpCoord yx)
        = f₀ (uhpCoord yx) * (⇑(E_dual.symm Λ_ext) yx *
            ((((weightOmega Φ ε yx.1) ^ k : ℝ) : ℂ) *
              (((weightOmega Φ ε yx.1) ^ (-k) : ℝ) : ℂ))) := by rw [hmul]; ring
      _ = _ := by ring

/-- **Riesz-type dual representation for $A^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$**
(`ll. 550–554`): every continuous linear functional $\Lambda \in
(A^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+))^*$ is uniquely represented via
$\langle f, g \rangle_\alpha$ by $g \in A^{p',q'}_{\omega^{k(1-q')},\alpha}(\mathbb{C}_+)$. -/
theorem exists_unique_bergmanDual_repr
    {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ) {α p p' q q' : ℝ}
    (hα : -1 < α) (hp : p.HolderConjugate p') (hq : q.HolderConjugate q')
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q')] [Fact (1 ≤ ENNReal.ofReal p')]
    (ε : Bool × Bool) (k : ℝ)
    (Λ : StrongDual ℂ (MixedBergmanSpace (omegaWeight Φ ε k) α p q)) :
    ∃! g : MixedBergmanSpace (omegaWeight Φ ε (k * (1 - q'))) α p' q',
      ∃ (g₀ : ℂ → ℂ) (hg₀ : MemMixedBergman (omegaWeight Φ ε (k * (1 - q'))) α p' q' g₀),
        g = hg₀.toMixedBergman ∧
        ∀ {f₀ : ℂ → ℂ} (hf₀ : MemMixedBergman (omegaWeight Φ ε k) α p q f₀),
          Λ hf₀.toMixedBergman = bergmanPairing α f₀ g₀ := by
  obtain ⟨_, _, hwit⟩ := exists_bergmanDual_witness hΦ hα hp hq ε k
  obtain ⟨g₀, hg₀, _, hrepr⟩ := hwit Λ
  refine ⟨hg₀.toMixedBergman, ⟨g₀, hg₀, rfl, hrepr⟩, ?_⟩
  rintro g₁ ⟨g₁₀, hg₁₀, rfl, hrepr₁⟩
  have hq_param : α + 1 < q * (α + 1) := by nlinarith [hq.lt]
  have hq'_param : α + 1 < q' * (α + 1) := by nlinarith [hq.symm.lt]
  have hpt : ∀ {z : ℂ}, z ∈ UpperHalfPlane.upperHalfPlaneSet → g₁₀ z = g₀ z := fun {z} hz ↦ by
    have hf_ker : MemMixedBergman (omegaWeight Φ ε k) α p q (fun w ↦ bergmanKernel α w z) := by
      have h := memMixedBergman_bergmanKernel hΦ hα hα hp.symm hq.symm ε (k * (1 - q')) hq_param hz
      rwa [mul_one_sub_mul_one_sub_eq_self hq k] at h
    have heval : ∀ {u₀ : ℂ → ℂ}, MemMixedBergman (omegaWeight Φ ε (k * (1 - q'))) α p' q' u₀ →
        bergmanPairing α (fun w ↦ bergmanKernel α w z) u₀ = star (u₀ z) := fun {u₀} hu₀ ↦ by
      have h1 : bergmanPairing α (fun w ↦ bergmanKernel α w z) u₀ = star (bergmanProj α u₀ z) := by
        rw [bergmanPairing_def, bergmanProj_def, Complex.star_def, ← integral_conj]
        refine setIntegral_congr_fun UpperHalfPlane.isOpen_upperHalfPlaneSet.measurableSet
          fun w hw ↦ by
            rw [← Complex.star_def, star_mul, star_mul, star_bergmanKernel α hw hz,
              Complex.star_def, Complex.conj_ofReal]; ring
      rwa [bergmanProj_eq_self_all_k hΦ hα hα hp.symm.lt.le hq.symm.lt.le
        ε (k * (1 - q')) hq'_param hu₀ hz] at h1
    exact star_injective (by rw [← heval hg₁₀, ← heval hg₀, ← hrepr₁ hf_ker, hrepr hf_ker])
  refine Subtype.ext (MeasureTheory.MixedLp.ext ?_)
  filter_upwards [hg₁₀.2.coeFn_toMixedLp, hg₀.2.coeFn_toMixedLp,
    ae_mem_Ioi_prod (uhpVerticalMeasure_compl_Ioi (omegaWeight Φ ε (k * (1 - q'))) α)] with
    yx h1 h0 hy
  exact (show ⇑(hg₁₀.toMixedBergman).1 yx = g₁₀ (uhpCoord yx) from h1).trans
    ((hpt (uhpCoord_mem_upperHalfPlaneSet hy.1)).trans
      (show ⇑(hg₀.toMixedBergman).1 yx = g₀ (uhpCoord yx) from h0).symm)

private lemma exists_pos_norm_le_norm_bergmanDualSemilinear
    {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ) {α p p' q q' : ℝ}
    (hα : -1 < α) (hp : p.HolderConjugate p') (hq : q.HolderConjugate q')
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q')] [Fact (1 ≤ ENNReal.ofReal p')]
    (ε : Bool × Bool) (k : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ g : MixedBergmanSpace (omegaWeight Φ ε (k * (1 - q'))) α p' q',
        ‖g‖ ≤ C * ‖bergmanDualSemilinear hΦ.isGrowthFunction ε k α hp hq g‖ := by
  obtain ⟨C_P, hCP0, hwit⟩ := exists_bergmanDual_witness hΦ hα hp hq ε k
  refine ⟨C_P, hCP0, fun g ↦ ?_⟩
  let T := bergmanDualSemilinear hΦ.isGrowthFunction ε k α hp hq
  obtain ⟨g₀, hg₀, hnorm_le, hrepr⟩ := hwit (T g)
  obtain ⟨g₁₀, hg₁₀, hgae⟩ := g.2
  have h1 : hg₀.toMixedBergman = g :=
    (exists_unique_bergmanDual_repr hΦ hα hp hq ε k (T g)).unique ⟨g₀, hg₀, rfl, hrepr⟩
      ⟨g₁₀, hg₁₀, memMixedBergmanSpace_eq_toMixedBergman hg₁₀ hgae, fun {f₀} hf₀ ↦ by
        rw [memMixedBergmanSpace_eq_toMixedBergman hg₁₀ hgae,
          bergmanDualSemilinear_apply_toMixedBergman hΦ.isGrowthFunction ε k α hp hq hf₀ hg₁₀]⟩
  rwa [h1] at hnorm_le

private lemma bergmanDualSemilinear_bijective
    {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ) {α p p' q q' : ℝ}
    (hα : -1 < α) (hp : p.HolderConjugate p') (hq : q.HolderConjugate q')
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q')] [Fact (1 ≤ ENNReal.ofReal p')]
    (ε : Bool × Bool) (k : ℝ) :
    Function.Bijective (bergmanDualSemilinear hΦ.isGrowthFunction ε k α hp hq) := by
  let T := bergmanDualSemilinear hΦ.isGrowthFunction ε k α hp hq
  refine ⟨?_, fun Λ ↦ ?_⟩
  · obtain ⟨C_P, _, hbd⟩ := exists_pos_norm_le_norm_bergmanDualSemilinear hΦ hα hp hq ε k
    exact fun g₁ g₂ heq ↦ sub_eq_zero.mp (norm_le_zero_iff.mp
      ((hbd (g₁ - g₂)).trans_eq (by rw [map_sub, heq, sub_self, norm_zero, mul_zero])))
  · obtain ⟨_, ⟨g₀, hg₀, rfl, hrepr⟩, _⟩ := exists_unique_bergmanDual_repr hΦ hα hp hq ε k Λ
    refine ⟨hg₀.toMixedBergman, ?_⟩
    ext f; obtain ⟨f₀, hf₀, hfae⟩ := f.2
    rw [memMixedBergmanSpace_eq_toMixedBergman hf₀ hfae,
      bergmanDualSemilinear_apply_toMixedBergman hΦ.isGrowthFunction ε k α hp hq hf₀ hg₀, hrepr hf₀]

/-- **Topological dual isomorphism for weighted mixed-norm Bergman spaces** (`ll. 550–554`): for
$1 < p, q < \infty$, $\alpha > -1$, $\Phi \in \mathscr{L} \cup
\mathscr{U}$, $\omega = \mathcal{T}_\Phi^{\vec{\varepsilon}}$, and $k \in \mathbb{R}$,
$(A^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+))^*$ is conjugate-linearly isomorphic to
$A^{p',q'}_{\omega^{k(1-q')},\alpha}(\mathbb{C}_+)$ via $\langle f, g \rangle_\alpha$. -/
def bergmanDualEquiv
    {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ) {α p p' q q' : ℝ}
    (hα : -1 < α) (hp : p.HolderConjugate p') (hq : q.HolderConjugate q')
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q')] [Fact (1 ≤ ENNReal.ofReal p')]
    (ε : Bool × Bool) (k : ℝ) :
    MixedBergmanSpace (omegaWeight Φ ε (k * (1 - q'))) α p' q' ≃SL[starRingEnd ℂ]
      StrongDual ℂ (MixedBergmanSpace (omegaWeight Φ ε k) α p q) :=
  let T := bergmanDualSemilinear hΦ.isGrowthFunction ε k α hp hq
  let e := LinearEquiv.ofBijective T.toLinearMap
    (bergmanDualSemilinear_bijective hΦ hα hp hq ε k)
  { toLinearEquiv := e
    continuous_toFun := T.continuous
    continuous_invFun := by
      obtain ⟨C_P, _, hbd⟩ := exists_pos_norm_le_norm_bergmanDualSemilinear hΦ hα hp hq ε k
      refine AddMonoidHomClass.continuous_of_bound e.symm.toAddMonoidHom C_P fun Λ ↦ ?_
      have h1 := hbd (e.symm Λ)
      have heq : bergmanDualSemilinear hΦ.isGrowthFunction ε k α hp hq (e.symm Λ) = Λ :=
        e.apply_symm_apply Λ
      rwa [heq] at h1 }

private lemma bergmanDualEquiv_eq_semilinear
    {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ) {α p p' q q' : ℝ}
    (hα : -1 < α) (hp : p.HolderConjugate p') (hq : q.HolderConjugate q')
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q')] [Fact (1 ≤ ENNReal.ofReal p')]
    (ε : Bool × Bool) (k : ℝ)
    (g : MixedBergmanSpace (omegaWeight Φ ε (k * (1 - q'))) α p' q') :
    bergmanDualEquiv hΦ hα hp hq ε k g =
      bergmanDualSemilinear hΦ.isGrowthFunction ε k α hp hq g :=
  rfl

@[simp]
theorem bergmanDualEquiv_apply
    {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ) {α p p' q q' : ℝ}
    (hα : -1 < α) (hp : p.HolderConjugate p') (hq : q.HolderConjugate q')
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q')] [Fact (1 ≤ ENNReal.ofReal p')]
    (ε : Bool × Bool) (k : ℝ) {f₀ g₀ : ℂ → ℂ}
    (hf₀ : MemMixedBergman (omegaWeight Φ ε k) α p q f₀)
    (hg₀ : MemMixedBergman (omegaWeight Φ ε (k * (1 - q'))) α p' q' g₀) :
    bergmanDualEquiv hΦ hα hp hq ε k hg₀.toMixedBergman hf₀.toMixedBergman =
      bergmanPairing α f₀ g₀ := by
  rw [bergmanDualEquiv_eq_semilinear]
  exact bergmanDualSemilinear_apply_toMixedBergman hΦ.isGrowthFunction ε k α hp hq hf₀ hg₀

theorem norm_bergmanDualEquiv_le
    {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ) {α p p' q q' : ℝ}
    (hα : -1 < α) (hp : p.HolderConjugate p') (hq : q.HolderConjugate q')
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q')] [Fact (1 ≤ ENNReal.ofReal p')]
    (ε : Bool × Bool) (k : ℝ)
    (g : MixedBergmanSpace (omegaWeight Φ ε (k * (1 - q'))) α p' q') :
    ‖bergmanDualEquiv hΦ hα hp hq ε k g‖ ≤ ‖g‖ := by
  rw [bergmanDualEquiv_eq_semilinear]
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g) fun f ↦
    bergmanDual_norm_le hΦ.isGrowthFunction ε k α hp hq g f

theorem exists_pos_norm_le_norm_bergmanDualEquiv
    {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ) {α p p' q q' : ℝ}
    (hα : -1 < α) (hp : p.HolderConjugate p') (hq : q.HolderConjugate q')
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q')] [Fact (1 ≤ ENNReal.ofReal p')]
    (ε : Bool × Bool) (k : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ g : MixedBergmanSpace (omegaWeight Φ ε (k * (1 - q'))) α p' q',
        ‖g‖ ≤ C * ‖bergmanDualEquiv hΦ hα hp hq ε k g‖ := by
  simpa only [bergmanDualEquiv_eq_semilinear] using
    exists_pos_norm_le_norm_bergmanDualSemilinear hΦ hα hp hq ε k

end DualIdentification

end
end Papers.arxiv_2401_02507
