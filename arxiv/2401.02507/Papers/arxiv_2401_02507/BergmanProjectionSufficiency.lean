module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jean-Marcel Tanoh Dje, Felix Ofori, and Benoît F. Sehba, "Boundedness of the Bergman projection on
some weighted mixed norm Lebesgue spaces of the upper-half space", arXiv:2401.02507 (v1),
https://arxiv.org/abs/2401.02507v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2401_02507/README.md. -/

public import Papers.arxiv_2401_02507.BergmanSpaces
public import Papers.arxiv_2401_02507.HilbertOperatorLp

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Boundedness Predicates and Sufficiency for the Bergman Projection

Formalization of the boundedness predicates for $P_\beta$ and $P_\beta^+$ on
$L^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$ and the sufficiency implications $(b) \Rightarrow (a)$
and $(c) \Rightarrow (b)$ from Section 3 of
Jean-Marcel Tanoh Dje, Felix Ofori, and Benoît F. Sehba, *Boundedness of the Bergman projection on
some weighted mixed norm Lebesgue spaces of the upper-half space* (`arXiv:2401.02507v1`,
`main.tex`, ll. 390–476).

## Main declarations

* `omegaWeight`, `uhpVerticalMeasure_omegaWeight_eq_lineWeightMeasure`:
  the power weight $\omega^k(y) = (\mathcal{T}_\Phi^{\vec{\varepsilon}}(y))^k$ and identification of
  its vertical measure with `lineWeightMeasure`.
* `IsBergmanProjBounded`, `IsBergmanProjPosBounded`:
  boundedness predicates for $P_\beta$ and $P_\beta^+$ on
  $L^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$.
* `isBergmanProjBounded_of_pos`, `isBergmanProjPosBounded_of_param_lt`:
  the sufficiency implications $(b) \Rightarrow (a)$ and $(c) \Rightarrow (b)$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2401.02507v1`):
* Section 3 (`ll. 408–413, 472`): `isBergmanProjBounded_of_pos` and
  `isBergmanProjPosBounded_of_param_lt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_02507

noncomputable section

open Complex Filter MeasureTheory Metric Real Set Topology
open scoped ENNReal NNReal

/-! ### 1. Boundedness Predicates and the Implication `(b) ⇒ (a)` -/

section BoundednessPredicates

/-- The vertical power weight $y \mapsto (\mathcal{T}_\Phi^{\vec{\varepsilon}}(y))^k$. -/
def omegaWeight (Φ : ℝ → ℝ) (ε : Bool × Bool) (k : ℝ) : ℝ → ℝ :=
  fun y ↦ (weightOmega Φ ε y) ^ k

theorem omegaWeight_def (Φ : ℝ → ℝ) (ε : Bool × Bool) (k : ℝ) :
    omegaWeight Φ ε k = fun y ↦ (weightOmega Φ ε y) ^ k := rfl

@[simp, grind =]
theorem omegaWeight_apply (Φ : ℝ → ℝ) (ε : Bool × Bool) (k y : ℝ) :
    omegaWeight Φ ε k y = (weightOmega Φ ε y) ^ k := rfl

/-- The outer vertical weighted measure for `omegaWeight Φ ε k` coincides with
`lineWeightMeasure Φ ε k α`. -/
theorem uhpVerticalMeasure_omegaWeight_eq_lineWeightMeasure
    (Φ : ℝ → ℝ) (ε : Bool × Bool) (k α : ℝ) :
    uhpVerticalMeasure (omegaWeight Φ ε k) α = lineWeightMeasure Φ ε k α := rfl

/-- Boundedness of the Bergman projection $P_\beta$ on
$L^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$: there exists $C > 0$ such that for every
$f \in L^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$, the defining integral converges a.e. on
$\mathbb{C}_+$ and
$\|P_\beta f\|_{L^{p,q}_{\omega^k,\alpha}} \le C \|f\|_{L^{p,q}_{\omega^k,\alpha}}$. -/
def IsBergmanProjBounded (β : ℝ) (Φ : ℝ → ℝ) (ε : Bool × Bool) (k α p q : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f : ℂ → ℂ,
    MeasureTheory.MemProdLp (fun yx : ℝ × ℝ ↦ f (uhpCoord yx))
      (ENNReal.ofReal q) (ENNReal.ofReal p) (uhpVerticalMeasure (omegaWeight Φ ε k) α) volume →
    (∀ᵐ z ∂volume.restrict UpperHalfPlane.upperHalfPlaneSet,
      IntegrableOn (fun w : ℂ ↦ bergmanKernel β z w * f w * ((w.im ^ β : ℝ) : ℂ))
        UpperHalfPlane.upperHalfPlaneSet) ∧
    eMixedUhNorm (omegaWeight Φ ε k) α p q (bergmanProj β f) ≤
      ENNReal.ofReal C * eMixedUhNorm (omegaWeight Φ ε k) α p q f

theorem isBergmanProjBounded_def (β : ℝ) (Φ : ℝ → ℝ) (ε : Bool × Bool) (k α p q : ℝ) :
    IsBergmanProjBounded β Φ ε k α p q = (∃ C : ℝ, 0 < C ∧ ∀ f : ℂ → ℂ,
      MeasureTheory.MemProdLp (fun yx : ℝ × ℝ ↦ f (uhpCoord yx))
        (ENNReal.ofReal q) (ENNReal.ofReal p) (uhpVerticalMeasure (omegaWeight Φ ε k) α) volume →
      (∀ᵐ z ∂volume.restrict UpperHalfPlane.upperHalfPlaneSet,
        IntegrableOn (fun w : ℂ ↦ bergmanKernel β z w * f w * ((w.im ^ β : ℝ) : ℂ))
          UpperHalfPlane.upperHalfPlaneSet) ∧
      eMixedUhNorm (omegaWeight Φ ε k) α p q (bergmanProj β f) ≤
        ENNReal.ofReal C * eMixedUhNorm (omegaWeight Φ ε k) α p q f) := rfl

theorem isBergmanProjBounded_iff (β : ℝ) (Φ : ℝ → ℝ) (ε : Bool × Bool) (k α p q : ℝ) :
    IsBergmanProjBounded β Φ ε k α p q ↔
      ∃ C : ℝ, 0 < C ∧ ∀ f : ℂ → ℂ,
        MeasureTheory.MemProdLp (fun yx : ℝ × ℝ ↦ f (uhpCoord yx))
          (ENNReal.ofReal q) (ENNReal.ofReal p) (uhpVerticalMeasure (omegaWeight Φ ε k) α) volume →
        (∀ᵐ z ∂volume.restrict UpperHalfPlane.upperHalfPlaneSet,
          IntegrableOn (fun w : ℂ ↦ bergmanKernel β z w * f w * ((w.im ^ β : ℝ) : ℂ))
            UpperHalfPlane.upperHalfPlaneSet) ∧
        eMixedUhNorm (omegaWeight Φ ε k) α p q (bergmanProj β f) ≤
          ENNReal.ofReal C * eMixedUhNorm (omegaWeight Φ ε k) α p q f :=
  (isBergmanProjBounded_def β Φ ε k α p q).to_iff

/-- Boundedness of the positive Bergman-type operator $P_\beta^+$ on
$L^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$. -/
def IsBergmanProjPosBounded (β : ℝ) (Φ : ℝ → ℝ) (ε : Bool × Bool) (k α p q : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f : ℂ → ℂ,
    MeasureTheory.MemProdLp (fun yx : ℝ × ℝ ↦ f (uhpCoord yx))
      (ENNReal.ofReal q) (ENNReal.ofReal p) (uhpVerticalMeasure (omegaWeight Φ ε k) α) volume →
    (∀ᵐ z ∂volume.restrict UpperHalfPlane.upperHalfPlaneSet,
      IntegrableOn (fun w : ℂ ↦ ‖bergmanKernel β z w‖ * ‖f w‖ * w.im ^ β)
        UpperHalfPlane.upperHalfPlaneSet) ∧
    eMixedUhNorm (omegaWeight Φ ε k) α p q
        (fun z ↦ ((bergmanProjPos β (fun w ↦ ‖f w‖) z : ℝ) : ℂ)) ≤
      ENNReal.ofReal C * eMixedUhNorm (omegaWeight Φ ε k) α p q f

theorem isBergmanProjPosBounded_def (β : ℝ) (Φ : ℝ → ℝ) (ε : Bool × Bool) (k α p q : ℝ) :
    IsBergmanProjPosBounded β Φ ε k α p q = (∃ C : ℝ, 0 < C ∧ ∀ f : ℂ → ℂ,
      MeasureTheory.MemProdLp (fun yx : ℝ × ℝ ↦ f (uhpCoord yx))
        (ENNReal.ofReal q) (ENNReal.ofReal p) (uhpVerticalMeasure (omegaWeight Φ ε k) α) volume →
      (∀ᵐ z ∂volume.restrict UpperHalfPlane.upperHalfPlaneSet,
        IntegrableOn (fun w : ℂ ↦ ‖bergmanKernel β z w‖ * ‖f w‖ * w.im ^ β)
          UpperHalfPlane.upperHalfPlaneSet) ∧
      eMixedUhNorm (omegaWeight Φ ε k) α p q
          (fun z ↦ ((bergmanProjPos β (fun w ↦ ‖f w‖) z : ℝ) : ℂ)) ≤
        ENNReal.ofReal C * eMixedUhNorm (omegaWeight Φ ε k) α p q f) := rfl

theorem isBergmanProjPosBounded_iff (β : ℝ) (Φ : ℝ → ℝ) (ε : Bool × Bool) (k α p q : ℝ) :
    IsBergmanProjPosBounded β Φ ε k α p q ↔
      ∃ C : ℝ, 0 < C ∧ ∀ f : ℂ → ℂ,
        MeasureTheory.MemProdLp (fun yx : ℝ × ℝ ↦ f (uhpCoord yx))
          (ENNReal.ofReal q) (ENNReal.ofReal p) (uhpVerticalMeasure (omegaWeight Φ ε k) α) volume →
        (∀ᵐ z ∂volume.restrict UpperHalfPlane.upperHalfPlaneSet,
          IntegrableOn (fun w : ℂ ↦ ‖bergmanKernel β z w‖ * ‖f w‖ * w.im ^ β)
            UpperHalfPlane.upperHalfPlaneSet) ∧
        eMixedUhNorm (omegaWeight Φ ε k) α p q
            (fun z ↦ ((bergmanProjPos β (fun w ↦ ‖f w‖) z : ℝ) : ℂ)) ≤
          ENNReal.ofReal C * eMixedUhNorm (omegaWeight Φ ε k) α p q f :=
  (isBergmanProjPosBounded_def β Φ ε k α p q).to_iff

/-- Measurable equivalence `(y, x) ↦ x + i y` between `ℝ × ℝ` and `ℂ`. -/
def uhpCoordEquiv : ℝ × ℝ ≃ᵐ ℂ where
  toFun yx := (yx.2 : ℂ) + (yx.1 : ℂ) * Complex.I
  invFun z := (z.im, z.re)
  left_inv yx := by simp
  right_inv z := by simp [Complex.re_add_im]
  measurable_toFun := (Complex.continuous_ofReal.comp continuous_snd |>.add
    ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)).measurable
  measurable_invFun := (Complex.continuous_im.prodMk Complex.continuous_re).measurable

@[simp]
theorem uhpCoordEquiv_apply (yx : ℝ × ℝ) : uhpCoordEquiv yx = uhpCoord yx := rfl

private lemma measurableSet_upperHalfPlaneSet : MeasurableSet UpperHalfPlane.upperHalfPlaneSet :=
  measurableSet_lt measurable_const Complex.continuous_im.measurable

/-- Pushing `(volume.restrict (Ioi 0)).prod volume` forward along `uhpCoordEquiv` yields
`volume.restrict UpperHalfPlane.upperHalfPlaneSet`. -/
theorem map_uhpCoordEquiv_restrict_Ioi :
    Measure.map uhpCoordEquiv ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure ℝ)) =
      (volume : Measure ℂ).restrict UpperHalfPlane.upperHalfPlaneSet := by
  have hmp : MeasurePreserving uhpCoordEquiv
      ((volume : Measure ℝ).prod volume) (volume : Measure ℂ) := by
    convert Complex.volume_preserving_equiv_real_prod.symm.comp
      (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)))
    ext ⟨y, x⟩
    apply Complex.ext <;> simp [uhpCoordEquiv, Complex.measurableEquivRealProd]
  rw [Measure.restrict_prod_eq_prod_univ]
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply uhpCoordEquiv.measurable hs,
    Measure.restrict_apply (uhpCoordEquiv.measurable hs), Measure.restrict_apply hs,
    ← hmp.measure_preimage (hs.inter measurableSet_upperHalfPlaneSet).nullMeasurableSet]
  congr 1; ext ⟨y, x⟩; simp [uhpCoordEquiv_apply, uhpCoord_def]

private lemma ac_restrict_Ioi_lineWeightMeasure {Φ : ℝ → ℝ} (hΦ : IsGrowthFunction Φ)
    (ε : Bool × Bool) (k α : ℝ) :
    volume.restrict (Set.Ioi 0) ≪ lineWeightMeasure Φ ε k α := by
  refine Measure.AbsolutelyContinuous.mk fun s _ h0 ↦ ?_
  have hae : s.indicator (fun _ : ℝ ↦ (1 : ℂ)) =ᵐ[lineWeightMeasure Φ ε k α] 0 := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) h0
    by_cases hxs : x ∈ s <;> simp [hxs] at hx ⊢
  rw [lineWeightMeasure_ae_eq_iff hΦ ε k α] at hae
  exact measure_mono_null (fun x hx ↦ by simp [hx]) (ae_iff.mp hae)

private lemma aestronglyMeasurable_uhp_of_memProdLp {Φ : ℝ → ℝ} (hΦ : IsGrowthFunction Φ)
    {ε : Bool × Bool} {k α p q : ℝ} {f : ℂ → ℂ}
    (hf : MeasureTheory.MemProdLp (fun yx : ℝ × ℝ ↦ f (uhpCoord yx))
      (ENNReal.ofReal q) (ENNReal.ofReal p) (uhpVerticalMeasure (omegaWeight Φ ε k) α) volume) :
    AEStronglyMeasurable f (volume.restrict UpperHalfPlane.upperHalfPlaneSet) := by
  let ρ : Measure (ℝ × ℝ) := (volume.restrict (Set.Ioi 0)).prod volume
  have h1 : AEStronglyMeasurable (f ∘ uhpCoordEquiv) ρ := by
    rw [show (f ∘ uhpCoordEquiv) = fun yx ↦ f (uhpCoord yx) from
      funext fun yx ↦ by simp [uhpCoordEquiv_apply]]
    exact hf.aestronglyMeasurable.mono_ac
      ((ac_restrict_Ioi_lineWeightMeasure hΦ ε k α).prod Measure.AbsolutelyContinuous.rfl)
  rw [← map_uhpCoordEquiv_restrict_Ioi]
  have hmap : Measure.map uhpCoordEquiv.symm (Measure.map uhpCoordEquiv ρ) = ρ := by
    rw [Measure.map_map uhpCoordEquiv.symm.measurable uhpCoordEquiv.measurable,
      uhpCoordEquiv.symm_comp_self, Measure.map_id]
  exact ((hmap.symm ▸ h1).comp_measurable uhpCoordEquiv.symm.measurable).congr
    (Eventually.of_forall fun z ↦ by
      have hz : uhpCoord (uhpCoordEquiv.symm z) = z := by
        apply Complex.ext <;> simp [uhpCoordEquiv, uhpCoord_def]
      simp [Function.comp_def, hz])

/-- **Implication `(b) ⇒ (a)`** (`ll. 408, 472`): boundedness of the positive operator $P_\beta^+$
on $L^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$ implies boundedness of $P_\beta$. -/
theorem isBergmanProjBounded_of_pos {Φ : ℝ → ℝ} (hΦ : IsGrowthFunction Φ)
    {β : ℝ} {ε : Bool × Bool} {k α p q : ℝ}
    (hpos : IsBergmanProjPosBounded β Φ ε k α p q) :
    IsBergmanProjBounded β Φ ε k α p q := by
  obtain ⟨C, hC, hbd⟩ := hpos
  refine ⟨C, hC, fun f hf ↦ ?_⟩
  obtain ⟨hint_pos, hnorm_pos⟩ := hbd f hf
  have hf_meas := aestronglyMeasurable_uhp_of_memProdLp hΦ hf
  have hm_ker : Measurable (Function.uncurry fun z w : ℂ ↦
      bergmanKernel β z w * ((w.im ^ β : ℝ) : ℂ)) := by
    simp only [bergmanKernel_def]
    exact (measurable_const.div ((measurable_fst.sub
      (Complex.continuous_conj.measurable.comp measurable_snd)).pow_const _)).mul
      (Complex.continuous_ofReal.measurable.comp
        ((Complex.continuous_im.measurable.comp measurable_snd).pow_const β))
  refine ⟨?_, ?_⟩
  · filter_upwards [hint_pos] with z hz
    have hm_z : AEStronglyMeasurable
        (fun w : ℂ ↦ bergmanKernel β z w * f w * ((w.im ^ β : ℝ) : ℂ))
        (volume.restrict UpperHalfPlane.upperHalfPlaneSet) :=
      (((hm_ker.comp (measurable_prodMk_left (x := z))).aestronglyMeasurable).mul hf_meas).congr
        (Eventually.of_forall fun w ↦ by
          simp only [Function.comp_apply, Function.uncurry_apply_pair, Pi.mul_apply]; ring)
    refine hz.mono' hm_z ((ae_restrict_iff' measurableSet_upperHalfPlaneSet).mpr
      (Eventually.of_forall fun w (hwpos : 0 < w.im) ↦ ?_))
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hwpos.le β)]
  · have hm_prod : AEStronglyMeasurable
        (Function.uncurry fun yx : ℝ × ℝ ↦ fun w : ℂ ↦
          bergmanKernel β (uhpCoord yx) w * f w * ((w.im ^ β : ℝ) : ℂ))
        (((uhpVerticalMeasure (omegaWeight Φ ε k) α).prod (volume : Measure ℝ)).prod
          (volume.restrict UpperHalfPlane.upperHalfPlaneSet)) := by
      have hm1 : Measurable (fun q : (ℝ × ℝ) × ℂ ↦
          bergmanKernel β (uhpCoord q.1) q.2 * ((q.2.im ^ β : ℝ) : ℂ)) :=
        hm_ker.comp ((Complex.continuous_ofReal.measurable.comp measurable_snd |>.add
          ((Complex.continuous_ofReal.measurable.comp measurable_fst).mul
            measurable_const)).prodMap measurable_id)
      exact (hm1.aestronglyMeasurable.mul (hf_meas.comp_snd
        (μ := (uhpVerticalMeasure (omegaWeight Φ ε k) α).prod (volume : Measure ℝ)))).congr
        (Eventually.of_forall fun ⟨yx, w⟩ ↦ by
          simp only [Function.uncurry_apply_pair, Pi.mul_apply]; ring)
    have hae_le : ∀ᵐ yx : ℝ × ℝ
        ∂(uhpVerticalMeasure (omegaWeight Φ ε k) α).prod (volume : Measure ℝ),
        ‖bergmanProj β f (uhpCoord yx)‖ₑ ≤
          ‖((bergmanProjPos β (fun w ↦ ‖f w‖) (uhpCoord yx) : ℝ) : ℂ)‖ₑ := by
      rw [ae_iff]; refine measure_mono_null (fun (yx : ℝ × ℝ) hyx ↦ ?_)
        (by rw [Measure.prod_prod, uhpVerticalMeasure_compl_Ioi, zero_mul] :
          ((uhpVerticalMeasure (omegaWeight Φ ε k) α).prod (volume : Measure ℝ))
            ((Set.Ioi (0 : ℝ))ᶜ ×ˢ Set.univ) = 0)
      refine ⟨fun hy0 ↦ hyx ?_, trivial⟩
      set z := uhpCoord yx
      have hnorm_le : ‖bergmanProj β f z‖ ≤ bergmanProjPos β (fun w ↦ ‖f w‖) z := by
        rw [bergmanProj_def, bergmanProjPos_def]
        refine (norm_integral_le_integral_norm _).trans_eq
          (setIntegral_congr_fun measurableSet_upperHalfPlaneSet fun w (hwpos : 0 < w.im) ↦ ?_)
        rw [norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg hwpos.le β)]
      have hpos_nn : 0 ≤ bergmanProjPos β (fun w ↦ ‖f w‖) z :=
        setIntegral_nonneg measurableSet_upperHalfPlaneSet fun w hw ↦
          mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            (Real.rpow_nonneg (show 0 < w.im from hw).le β)
      rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hpos_nn]
      exact ENNReal.ofReal_le_ofReal hnorm_le
    exact (MeasureTheory.eProdLpNorm_mono_enorm_ae hm_prod.integral_prod_right' hae_le).trans
      hnorm_pos

end BoundednessPredicates

/-! ### 2. Kernel Slice Estimates, Convolution Inequality, and `(c) ⇒ (b)` -/

section Sufficiency

/-- Norm identity `‖ζ ^ (s : ℂ)‖ = ‖ζ‖ ^ s` for nonzero complex `ζ` and real `s`. -/
theorem norm_cpow_ofReal_of_ne_zero {ζ : ℂ} (hζ : ζ ≠ 0) (s : ℝ) :
    ‖ζ ^ (s : ℂ)‖ = ‖ζ‖ ^ s := by
  rw [cpow_def_of_ne_zero hζ, norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero,
    log_re, Real.rpow_def_of_pos (norm_pos_iff.mpr hζ)]

private lemma norm_bergmanKernel_uhpCoord (β : ℝ) {y v : ℝ} (hy : 0 < y) (hv : 0 < v)
    (x u : ℝ) :
    ‖bergmanKernel β (uhpCoord (y, x)) (uhpCoord (v, u))‖ =
      ‖bergmanConst β‖ * ((x - u) ^ 2 + (y + v) ^ 2) ^ (-(2 + β) / 2) := by
  set z := uhpCoord (y, x); set w := uhpCoord (v, u)
  have hzw_eq : z - star w = ((x - u : ℝ) : ℂ) + ((y + v : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [z, w, uhpCoord_def]
  have hzw_ne : z - star w ≠ 0 := fun h0 ↦ by
    have him := congrArg Complex.im h0; rw [hzw_eq] at him; simp at him; linarith
  have hsum_pos : 0 < (x - u) ^ 2 + (y + v) ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (add_pos hy hv))
  have hnorm_zw : ‖z - star w‖ = ((x - u) ^ 2 + (y + v) ^ 2) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow, ← show Complex.normSq (z - star w) = (x - u) ^ 2 + (y + v) ^ 2 by
      rw [hzw_eq, Complex.normSq_apply]; simp [sq], ← Complex.norm_def]
  rw [bergmanKernel_def, norm_div, norm_cpow_ofReal_of_ne_zero hzw_ne, hnorm_zw,
    ← Real.rpow_mul hsum_pos.le, div_eq_mul_inv, ← Real.rpow_neg hsum_pos.le]
  congr 2; ring

private lemma exists_pos_integral_rpow_sq_add {β : ℝ} (hβ : -1 < β) :
    ∃ c_ker : ℝ, 0 < c_ker ∧ ∀ {a : ℝ}, 0 < a →
      Integrable (fun s : ℝ ↦ (s ^ 2 + a ^ 2) ^ (-(2 + β) / 2)) volume ∧
      ∫ s : ℝ, (s ^ 2 + a ^ 2) ^ (-(2 + β) / 2) = c_ker * a ^ (-(1 + β)) := by
  let g : ℝ → ℝ := fun t ↦ (t ^ 2 + 1) ^ (-(2 + β) / 2)
  have hg_cont : Continuous g :=
    ((continuous_pow 2).add continuous_const).rpow_const fun t ↦
      Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg t) zero_lt_one).ne'
  have h_ioi : IntegrableOn g (Set.Ioi 1) := by
    refine ((integrableOn_Ioi_rpow_of_lt (show -(2 + β) < -1 by linarith) zero_lt_one)).mono'
      hg_cont.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun t (ht1 : 1 < t) ↦ ?_))
    have ht0 : 0 < t := zero_lt_one.trans ht1
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (add_nonneg (sq_nonneg t) zero_le_one) _)]
    exact (Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos ht0) (by linarith) (by linarith)).trans_eq
      (by rw [show t ^ 2 = t ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul ht0.le]; congr 1; ring)
  have h_iio : IntegrableOn g (Set.Iio (-1)) := by
    have hcomp : IntegrableOn (g ∘ Neg.neg) (Neg.neg ⁻¹' Set.Iio (-1 : ℝ)) := by
      rw [show Neg.neg ⁻¹' Set.Iio (-1 : ℝ) = Set.Ioi 1 by ext x; simp]
      exact h_ioi.congr_fun (fun t _ ↦ by dsimp [g]; ring_nf) measurableSet_Ioi
    exact ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).mp hcomp
  have hg_int : Integrable g volume := by
    rw [← integrableOn_univ, ← show Set.Iio (-1 : ℝ) ∪ (Set.Icc (-1) 1 ∪ Set.Ioi 1) = Set.univ by
      ext x; simp only [Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, Set.mem_univ,
        iff_true]
      rcases lt_or_ge x (-1) with h1 | h1
      · exact Or.inl h1
      · rcases le_or_gt x 1 with h2 | h2
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
        · exact Or.inr (Or.inr h2)]
    exact h_iio.union (hg_cont.continuousOn.integrableOn_Icc.union h_ioi)
  refine ⟨∫ t : ℝ, g t, (integral_pos_iff_support_of_nonneg (fun t ↦ Real.rpow_nonneg
    (add_nonneg (sq_nonneg t) zero_le_one) _) hg_int).mpr (hg_cont.isOpen_support.measure_pos
    volume ⟨0, by simp [Function.mem_support, g]⟩), fun {a} ha ↦ ?_⟩
  have hscale : ∀ s : ℝ,
      (s ^ 2 + a ^ 2) ^ (-(2 + β) / 2) = a ^ (-(2 + β)) * g (a⁻¹ * s) := fun s ↦ by
    rw [show s ^ 2 + a ^ 2 = a ^ 2 * ((a⁻¹ * s) ^ 2 + 1) by field_simp [ha.ne'],
      Real.mul_rpow (sq_nonneg a) (add_nonneg (sq_nonneg _) zero_le_one),
      show a ^ 2 = a ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul ha.le]
    congr 2; ring
  refine ⟨((hg_int.comp_mul_left' (inv_ne_zero ha.ne')).const_mul (a ^ (-(2 + β)))).congr
    (Eventually.of_forall fun s ↦ (hscale s).symm), ?_⟩
  simp_rw [hscale]
  rw [integral_const_mul, Measure.integral_comp_mul_left g (a⁻¹),
    abs_of_pos (inv_pos.mpr (inv_pos.mpr ha)), inv_inv, smul_eq_mul,
    show a ^ (-(2 + β)) * (a * ∫ t : ℝ, g t) =
      (∫ t : ℝ, g t) * (a ^ (-(2 + β)) * a ^ (1 : ℝ)) by rw [Real.rpow_one]; ring,
    ← Real.rpow_add ha]
  congr 2; ring

private lemma eLpNorm_lintegral_convolution_le {p : ℝ} (hp : 1 ≤ p)
    {K : ℝ → ℝ} (hK_meas : Measurable K) (hK_nn : ∀ s, 0 ≤ K s) (hK_int : Integrable K volume)
    {h : ℝ → ℝ≥0∞} (hm : Measurable h) :
    eLpNorm (fun x : ℝ ↦ ∫⁻ u : ℝ, ENNReal.ofReal (K (x - u)) * h u)
      (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (∫ s : ℝ, K s) * eLpNorm h (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hK_pair : Measurable (fun q : ℝ × ℝ ↦ ENNReal.ofReal (K (q.1 - q.2))) :=
    ENNReal.measurable_ofReal.comp (hK_meas.comp (measurable_fst.sub measurable_snd))
  have hK_lint : ∀ u : ℝ,
      ∫⁻ x : ℝ, ENNReal.ofReal (K (x - u)) = ENNReal.ofReal (∫ s : ℝ, K s) := fun u ↦ by
    have h1 := (measurePreserving_sub_right volume u).lintegral_comp
      (ENNReal.measurable_ofReal.comp hK_meas)
    simp only [Function.comp_apply] at h1
    rw [h1, ← ofReal_integral_eq_lintegral_ofReal hK_int (Eventually.of_forall hK_nn)]
  have hconv_meas : Measurable (fun x : ℝ ↦ ∫⁻ u : ℝ, ENNReal.ofReal (K (x - u)) * h u) :=
    (hK_pair.mul (hm.comp measurable_snd)).lintegral_prod_right'
  rcases eq_or_lt_of_le hp with rfl | hp1
  · rw [ENNReal.ofReal_one, eLpNorm_one_eq_lintegral_eNorm hconv_meas.aestronglyMeasurable,
      eLpNorm_one_eq_lintegral_eNorm hm.aestronglyMeasurable]
    simp only [eNorm_eq_self]
    rw [lintegral_lintegral_swap (hK_pair.mul (hm.comp measurable_snd)).aemeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact le_of_eq (lintegral_congr fun u ↦ by
      rw [lintegral_mul_const'' _ (by fun_prop : Measurable fun x ↦
        ENNReal.ofReal (K (x - u))).aemeasurable, hK_lint u])
  · let q : ℝ := p.conjExponent
    have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp1
    have hq0 : 0 < q := hpq.symm.pos
    have hpq1 : 1 / q + 1 / p = 1 := by simpa using hpq.symm.one_div_add_one_div
    have hpoint : ∀ x : ℝ, (∫⁻ u : ℝ, ENNReal.ofReal (K (x - u)) * h u) ^ p ≤
        ENNReal.ofReal (∫ s : ℝ, K s) ^ (p / q) *
          ∫⁻ u : ℝ, ENNReal.ofReal (K (x - u)) * h u ^ p := by
      intro x
      have hm_x : Measurable (fun u : ℝ ↦ ENNReal.ofReal (K (x - u))) := by fun_prop
      have hK_x : ∫⁻ u : ℝ, ENNReal.ofReal (K (x - u)) = ENNReal.ofReal (∫ s : ℝ, K s) := by
        have h1 := (Measure.measurePreserving_sub_left volume x).lintegral_comp
          (ENNReal.measurable_ofReal.comp hK_meas)
        simp only [Function.comp_apply] at h1
        rw [h1, ← ofReal_integral_eq_lintegral_ofReal hK_int (Eventually.of_forall hK_nn)]
      have hholder : ∫⁻ u : ℝ, ENNReal.ofReal (K (x - u)) * h u ≤
          ENNReal.ofReal (∫ s : ℝ, K s) ^ (1 / q) *
            (∫⁻ u : ℝ, ENNReal.ofReal (K (x - u)) * h u ^ p) ^ (1 / p) := by
        rw [show (fun u : ℝ ↦ ENNReal.ofReal (K (x - u)) * h u) =
            (fun u : ℝ ↦ (ENNReal.ofReal (K (x - u)) ^ (1 / q)) *
              (ENNReal.ofReal (K (x - u)) ^ (1 / p) * h u)) by
          ext u; rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ hpq.symm.one_div_nonneg
            hpq.one_div_nonneg, hpq1, ENNReal.rpow_one]]
        refine (ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq.symm
          (hm_x.pow_const (1 / q)).aemeasurable
          ((hm_x.pow_const (1 / p)).aemeasurable.mul hm.aemeasurable)).trans_eq ?_
        rw [← hK_x]; congr 1
        · congr 1; exact lintegral_congr fun u ↦ by
            rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
        · congr 1; exact lintegral_congr fun u ↦ by
            dsimp only [Pi.mul_apply]; rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
              ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
      exact (ENNReal.rpow_le_rpow hholder hp0.le).trans_eq (by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div_mul_eq_div,
          ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one])
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
        hconv_meas.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
        hm.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
    simp only [eNorm_eq_self]
    have houter : ∫⁻ x : ℝ, (∫⁻ u : ℝ, ENNReal.ofReal (K (x - u)) * h u) ^ p ≤
        ENNReal.ofReal (∫ s : ℝ, K s) ^ p * ∫⁻ u : ℝ, h u ^ p := by
      refine (lintegral_mono hpoint).trans_eq ?_
      rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (div_nonneg hp0.le hq0.le)
          ENNReal.ofReal_ne_top),
        lintegral_lintegral_swap (hK_pair.mul ((hm.pow_const p).comp measurable_snd)).aemeasurable]
      have hswap : (∫⁻ u : ℝ, ∫⁻ x : ℝ, ENNReal.ofReal (K (x - u)) * h u ^ p) =
          ENNReal.ofReal (∫ s : ℝ, K s) * ∫⁻ u : ℝ, h u ^ p := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_congr fun u ↦ by
          rw [lintegral_mul_const'' _ (by fun_prop : Measurable fun x ↦
            ENNReal.ofReal (K (x - u))).aemeasurable, hK_lint u]
      have hrpow_eq : ENNReal.ofReal (∫ s : ℝ, K s) ^ (p / q) * ENNReal.ofReal (∫ s : ℝ, K s) =
          ENNReal.ofReal (∫ s : ℝ, K s) ^ p := by
        conv_lhs => rhs; rw [← ENNReal.rpow_one (ENNReal.ofReal (∫ s : ℝ, K s))]
        rw [← ENNReal.rpow_add_of_nonneg _ _ (div_nonneg hp0.le hq0.le) zero_le_one,
          show p / q + 1 = p * (1 / q + 1 / p) by field_simp [hp0.ne', hq0.ne'], hpq1, mul_one]
      rw [hswap, ← mul_assoc, hrpow_eq]
    exact (ENNReal.rpow_le_rpow houter (one_div_nonneg.mpr hp0.le)).trans_eq (by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp0.le), ← ENNReal.rpow_mul,
        mul_one_div_cancel hp0.ne', ENNReal.rpow_one])

private lemma eLpNorm_lintegral_Ioi_le {p : ℝ} (hp : 1 ≤ p)
    {F : ℝ → ℝ → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    eLpNorm (fun x : ℝ ↦ ∫⁻ v in Set.Ioi (0 : ℝ), F v x) (ENNReal.ofReal p) volume ≤
      ∫⁻ v in Set.Ioi (0 : ℝ), eLpNorm (F v) (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  let S : ℝ → ℝ≥0∞ := fun x ↦ ∫⁻ v in Set.Ioi (0 : ℝ), F v x
  have hS_meas : Measurable S := (hF.comp measurable_swap).lintegral_prod_right'
  rcases eq_or_lt_of_le hp with rfl | hp1
  · rw [ENNReal.ofReal_one, eLpNorm_one_eq_lintegral_eNorm hS_meas.aestronglyMeasurable]
    simp only [eNorm_eq_self]
    rw [lintegral_lintegral_swap
      (show Measurable (Function.uncurry fun x v ↦ F v x) from
        hF.comp measurable_swap).aemeasurable]
    exact le_of_eq (setLIntegral_congr_fun measurableSet_Ioi fun v _ ↦ by
      have hFv : Measurable (F v) := hF.comp (measurable_prodMk_left (x := v))
      rw [eLpNorm_one_eq_lintegral_eNorm hFv.aestronglyMeasurable]
      simp only [eNorm_eq_self])
  · let q : ℝ := p.conjExponent
    have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp1
    have hq0 : 0 < q := hpq.symm.pos
    have hpq1 : 1 / p + 1 / q = 1 := by simpa using hpq.one_div_add_one_div
    have hpq_exp : (p - 1) * q = p := by
      have h1 : 1 - 1 / p = 1 / q := by linarith
      calc (p - 1) * q = p * (1 - 1 / p) * q := by field_simp [hp0.ne']
        _ = p * (1 / q) * q := by rw [h1]
        _ = p := by field_simp [hq0.ne']
    let trunc : ℕ → ℝ → ℝ≥0∞ := fun n x ↦
      (Set.Icc (-(n : ℝ)) (n : ℝ)).indicator (fun x ↦ min (S x) (n : ℝ≥0∞)) x
    have htrunc : ∀ n : ℕ, (∫⁻ x : ℝ, trunc n x ^ p) ^ (1 / p) ≤
        ∫⁻ v in Set.Ioi (0 : ℝ), eLpNorm (F v) (ENNReal.ofReal p) volume := by
      intro n
      have hT_meas : Measurable (trunc n) :=
        (hS_meas.min measurable_const).indicator measurableSet_Icc
      have hT_fin : ∫⁻ x : ℝ, trunc n x ^ p < ∞ := by
        refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) (by
          rw [lintegral_indicator measurableSet_Icc,
            setLIntegral_const (Set.Icc (-(n : ℝ)) (n : ℝ)) ((n : ℝ≥0∞) ^ p)]
          exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp0.le (ENNReal.natCast_ne_top n))
            (by simp [Real.volume_Icc]))
        by_cases hx : x ∈ Set.Icc (-(n : ℝ)) (n : ℝ)
        · simp only [trunc, hx, Set.indicator_of_mem]
          exact ENNReal.rpow_le_rpow (min_le_right _ _) hp0.le
        · simp [trunc, hx, hp0]
      let I_T : ℝ≥0∞ := ∫⁻ x : ℝ, trunc n x ^ p
      rcases eq_or_ne I_T 0 with h0 | hne0
      · dsimp [I_T] at h0; rw [h0, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp0)]; exact bot_le
      have hIq_ne0 : I_T ^ (1 / q) ≠ 0 :=
        (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hne0) hT_fin.ne).ne'
      have hIq_top : I_T ^ (1 / q) ≠ ∞ :=
        ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hq0.le) hT_fin.ne
      have hstep : I_T ≤ (∫⁻ v in Set.Ioi (0 : ℝ), eLpNorm (F v) (ENNReal.ofReal p) volume) *
          I_T ^ (1 / q) := by
        calc I_T ≤ ∫⁻ x : ℝ, S x * trunc n x ^ (p - 1) := lintegral_mono fun x ↦ by
              calc trunc n x ^ p = trunc n x ^ (1 + (p - 1)) := by ring_nf
                _ = trunc n x * trunc n x ^ (p - 1) := by
                    rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one (by linarith), ENNReal.rpow_one]
                _ ≤ S x * trunc n x ^ (p - 1) := mul_le_mul_of_nonneg_right
                    (by by_cases hx : x ∈ Set.Icc (-(n : ℝ)) (n : ℝ) <;> simp [trunc, hx]) bot_le
          _ = ∫⁻ v in Set.Ioi (0 : ℝ), ∫⁻ x : ℝ, F v x * trunc n x ^ (p - 1) := by
              simp_rw [show ∀ x : ℝ, S x * trunc n x ^ (p - 1) =
                  ∫⁻ v in Set.Ioi (0 : ℝ), F v x * trunc n x ^ (p - 1) from fun x ↦
                (lintegral_mul_const'' _ (hF.comp measurable_prodMk_right).aemeasurable).symm]
              exact lintegral_lintegral_swap ((hF.comp measurable_swap).mul
                ((hT_meas.pow_const (p - 1)).comp measurable_fst)).aemeasurable
          _ ≤ ∫⁻ v in Set.Ioi (0 : ℝ), eLpNorm (F v) (ENNReal.ofReal p) volume * I_T ^ (1 / q) := by
              refine setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall fun v _ ↦ ?_)
              have hFv : Measurable (F v) := hF.comp (measurable_prodMk_left (x := v))
              refine (ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hFv.aemeasurable
                (hT_meas.pow_const (p - 1)).aemeasurable).trans_eq ?_
              rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
                hFv.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
              simp only [eNorm_eq_self]
              congr 2; exact lintegral_congr fun x ↦ by rw [← ENNReal.rpow_mul, hpq_exp]
          _ = (∫⁻ v in Set.Ioi (0 : ℝ), eLpNorm (F v) (ENNReal.ofReal p) volume) * I_T ^ (1 / q) :=
              lintegral_mul_const' _ _ hIq_top
      calc I_T ^ (1 / p) = (I_T ^ (1 / p) * I_T ^ (1 / q)) / I_T ^ (1 / q) :=
            (ENNReal.mul_div_cancel_right hIq_ne0 hIq_top).symm
        _ ≤ ((∫⁻ v in Set.Ioi (0 : ℝ), eLpNorm (F v) (ENNReal.ofReal p) volume) *
              I_T ^ (1 / q)) / I_T ^ (1 / q) := by
            rw [← ENNReal.rpow_add_of_nonneg _ _ (one_div_nonneg.mpr hp0.le)
              (one_div_nonneg.mpr hq0.le), hpq1, ENNReal.rpow_one]
            exact ENNReal.div_le_div_right hstep _
        _ = ∫⁻ v in Set.Ioi (0 : ℝ), eLpNorm (F v) (ENNReal.ofReal p) volume :=
            ENNReal.mul_div_cancel_right hIq_ne0 hIq_top
    have heq_sup : ∀ x : ℝ, S x ^ p = ⨆ n : ℕ, trunc n x ^ p := fun x ↦ by
      rw [← ENNReal.iSup_rpow_of_pos hp0]; congr 1
      refine le_antisymm ?_ (iSup_le fun n ↦ by
        by_cases hx : x ∈ Set.Icc (-(n : ℝ)) (n : ℝ) <;> simp [trunc, hx])
      obtain ⟨m, hm⟩ := exists_nat_ge |x|
      rcases eq_top_or_lt_top (S x) with htop | hlt
      · rw [htop]; refine le_of_eq_of_le ENNReal.iSup_natCast.symm (iSup_le fun k ↦ ?_)
        have hxk : x ∈ Set.Icc (-((max m k : ℕ) : ℝ)) ((max m k : ℕ) : ℝ) :=
          abs_le.mp (hm.trans (Nat.cast_le.mpr (le_max_left m k)))
        exact (Nat.cast_le.mpr (le_max_right m k)).trans
          (le_iSup_of_le (max m k) (by
            dsimp only [trunc]; rw [Set.indicator_of_mem hxk, htop, min_eq_right le_top]))
      · obtain ⟨k, hk⟩ := exists_nat_ge (S x).toReal
        have hxk : x ∈ Set.Icc (-((max m k : ℕ) : ℝ)) ((max m k : ℕ) : ℝ) :=
          abs_le.mp (hm.trans (Nat.cast_le.mpr (le_max_left m k)))
        have hle_k : S x ≤ ((max m k : ℕ) : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_toReal hlt.ne, ← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal (hk.trans (Nat.cast_le.mpr (le_max_right m k)))
        exact le_iSup_of_le (max m k)
          (by dsimp only [trunc]; rw [Set.indicator_of_mem hxk, min_eq_left hle_k])
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
        hS_meas.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
    simp only [eNorm_eq_self]; simp_rw [heq_sup]
    rw [lintegral_iSup (fun n ↦ (((hS_meas.min measurable_const).indicator
        measurableSet_Icc).pow_const p)) (fun a b hab x ↦ ENNReal.rpow_le_rpow (by
      by_cases hxa : x ∈ Set.Icc (-(a : ℝ)) (a : ℝ)
      · have hxb : x ∈ Set.Icc (-(b : ℝ)) (b : ℝ) :=
          ⟨(neg_le_neg (Nat.cast_le.mpr hab)).trans hxa.1, hxa.2.trans (Nat.cast_le.mpr hab)⟩
        simp only [hxa, hxb, Set.indicator_of_mem]; exact min_le_min_left _ (Nat.cast_le.mpr hab)
      · simp [hxa]) hp0.le), ENNReal.iSup_rpow_of_pos (one_div_pos.mpr hp0)]
    exact iSup_le htrunc

private def domKer (β a s : ℝ) : ℝ :=
  (‖bergmanConst β‖ + 1) * (s ^ 2 + a ^ 2) ^ (-(2 + β) / 2)

private def domProjENN (β : ℝ) (g : ℝ × ℝ → ℝ≥0∞) (yx : ℝ × ℝ) : ℝ≥0∞ :=
  ∫⁻ v in Set.Ioi (0 : ℝ), ∫⁻ u : ℝ,
    ENNReal.ofReal (domKer β (yx.1 + v) (yx.2 - u) * v ^ β) * g (v, u)

private lemma measurable_domProjENN (β : ℝ) {g : ℝ × ℝ → ℝ≥0∞} (hg : Measurable g) :
    Measurable (domProjENN β g) := by
  have h1 : Measurable (fun q : ((ℝ × ℝ) × ℝ) × ℝ ↦
      ENNReal.ofReal (domKer β (q.1.1.1 + q.1.2) (q.1.1.2 - q.2) * q.1.2 ^ β) *
        g (q.1.2, q.2)) :=
    (ENNReal.measurable_ofReal.comp ((measurable_const.mul
      ((by fun_prop : Measurable fun q : ((ℝ × ℝ) × ℝ) × ℝ ↦
        (q.1.1.2 - q.2) ^ 2 + (q.1.1.1 + q.1.2) ^ 2).pow_const (-(2 + β) / 2))).mul
      ((measurable_snd.comp measurable_fst).pow_const β))).mul
      (hg.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  exact (h1.lintegral_prod_right' (ν := volume)).lintegral_prod_right'
    (ν := volume.restrict (Set.Ioi (0 : ℝ)))

private lemma domProjENN_slice_le {β p : ℝ} (hp : 1 ≤ p)
    {c_ker : ℝ} (hc_ker : 0 < c_ker) (hslice : ∀ {a : ℝ}, 0 < a →
      Integrable (fun s : ℝ ↦ (s ^ 2 + a ^ 2) ^ (-(2 + β) / 2)) volume ∧
      ∫ s : ℝ, (s ^ 2 + a ^ 2) ^ (-(2 + β) / 2) = c_ker * a ^ (-(1 + β)))
    {g : ℝ × ℝ → ℝ≥0∞} (hg : Measurable g) {y : ℝ} (hy : 0 < y) :
    eLpNorm (fun x : ℝ ↦ domProjENN β g (y, x)) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal ((‖bergmanConst β‖ + 1) * c_ker) *
        hilbertOpENNReal β
          (fun v ↦ eLpNorm (fun u : ℝ ↦ g (v, u)) (ENNReal.ofReal p) volume) y := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let C_β : ℝ := (‖bergmanConst β‖ + 1) * c_ker
  have hCβ_pos : 0 < C_β := mul_pos (by positivity) hc_ker
  let F_y : ℝ → ℝ → ℝ≥0∞ := fun v x ↦
    ∫⁻ u : ℝ, ENNReal.ofReal (domKer β (y + v) (x - u) * v ^ β) * g (v, u)
  have hFy_meas : Measurable (Function.uncurry F_y) :=
    ((ENNReal.measurable_ofReal.comp ((measurable_const.mul
      ((by fun_prop : Measurable fun q : (ℝ × ℝ) × ℝ ↦
        (q.1.2 - q.2) ^ 2 + (y + q.1.1) ^ 2).pow_const (-(2 + β) / 2))).mul
      ((measurable_fst.comp measurable_fst).pow_const β))).mul
      (hg.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).lintegral_prod_right'
  calc eLpNorm (fun x : ℝ ↦ domProjENN β g (y, x)) (ENNReal.ofReal p) volume
      ≤ ∫⁻ v in Set.Ioi (0 : ℝ), eLpNorm (F_y v) (ENNReal.ofReal p) volume :=
        eLpNorm_lintegral_Ioi_le hp hFy_meas
    _ ≤ ∫⁻ v in Set.Ioi (0 : ℝ), ENNReal.ofReal C_β *
          (ENNReal.ofReal (v ^ β / (y + v) ^ (1 + β)) *
            eLpNorm (fun u : ℝ ↦ g (v, u)) (ENNReal.ofReal p) volume) := by
        refine setLIntegral_mono_ae' measurableSet_Ioi
          (Eventually.of_forall fun v (hv0 : 0 < v) ↦ ?_)
        have hyv0 : 0 < y + v := add_pos hy hv0
        have hFy_eq : F_y v = fun x : ℝ ↦ ENNReal.ofReal (v ^ β) *
            ∫⁻ u : ℝ, ENNReal.ofReal (domKer β (y + v) (x - u)) * g (v, u) := by
          ext x; dsimp only [F_y]; rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact lintegral_congr fun u ↦ by
            rw [mul_comm (domKer β (y + v) (x - u)),
              ENNReal.ofReal_mul (Real.rpow_nonneg hv0.le β), mul_assoc]
        obtain ⟨hint_s, heq_s⟩ := hslice hyv0
        have hconv := eLpNorm_lintegral_convolution_le hp (K := domKer β (y + v))
          (measurable_const.mul (((measurable_id.pow_const 2).add measurable_const).pow_const _))
          (fun s ↦ mul_nonneg (by positivity)
            (Real.rpow_nonneg (add_nonneg (sq_nonneg s) (sq_nonneg _)) _))
          (hint_s.const_mul _) (by fun_prop : Measurable fun u : ℝ ↦ g (v, u))
        rw [show ∫ s : ℝ, domKer β (y + v) s = C_β * (y + v) ^ (-(1 + β)) by
          dsimp [domKer, C_β]; rw [integral_const_mul, heq_s]; ring] at hconv
        rw [hFy_eq, eLpNorm_const_mul_ennreal_of_pos (ENNReal.ofReal_pos.mpr hp0)]
        exact (mul_le_mul_right hconv _).trans_eq (by
          rw [ENNReal.ofReal_mul hCβ_pos.le, ← mul_assoc, mul_left_comm (ENNReal.ofReal (v ^ β)),
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hv0.le β), Real.rpow_neg hyv0.le,
            ← div_eq_mul_inv, mul_assoc])
    _ = ENNReal.ofReal C_β *
          hilbertOpENNReal β (fun v ↦ eLpNorm (fun u : ℝ ↦ g (v, u)) (ENNReal.ofReal p) volume) y :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

private lemma domProjENN_pointwise_uhp {β : ℝ} {f : ℂ → ℂ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict UpperHalfPlane.upperHalfPlaneSet))
    {g : ℝ × ℝ → ℝ≥0∞} (hg : Measurable g)
    (hg_ae : (fun yx : ℝ × ℝ ↦ ‖f (uhpCoord yx)‖ₑ) =ᵐ[(volume.restrict (Set.Ioi 0)).prod volume] g)
    {y x : ℝ} (hy : 0 < y) (hPfin : domProjENN β g (y, x) < ∞) :
    IntegrableOn (fun w : ℂ ↦ ‖bergmanKernel β (uhpCoord (y, x)) w‖ * ‖f w‖ * w.im ^ β)
      UpperHalfPlane.upperHalfPlaneSet ∧
    ‖((bergmanProjPos β (fun w ↦ ‖f w‖) (uhpCoord (y, x)) : ℝ) : ℂ)‖ₑ ≤ domProjENN β g (y, x) := by
  set z := uhpCoord (y, x)
  have hm_w : AEStronglyMeasurable
      (fun w : ℂ ↦ ‖bergmanKernel β z w‖ * ‖f w‖ * w.im ^ β)
      (volume.restrict UpperHalfPlane.upperHalfPlaneSet) := by
    have hm_ker : Measurable (fun w : ℂ ↦ ‖bergmanKernel β z w‖ * w.im ^ β) :=
      ((measurable_const.div ((measurable_const.sub Complex.continuous_conj.measurable).pow_const
        _)).norm).mul (Complex.continuous_im.measurable.pow_const β)
    exact (hm_ker.aestronglyMeasurable.mul hf_meas.norm).congr
      (Eventually.of_forall fun w ↦ by simp only [Pi.mul_apply]; ring)
  have hm_w_map : AEStronglyMeasurable
      (fun w : ℂ ↦ ‖bergmanKernel β z w‖ * ‖f w‖ * w.im ^ β)
      (Measure.map uhpCoordEquiv ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume)) := by
    rwa [map_uhpCoordEquiv_restrict_Ioi]
  have hlint_le : (∫⁻ w in UpperHalfPlane.upperHalfPlaneSet,
        ‖‖bergmanKernel β z w‖ * ‖f w‖ * w.im ^ β‖ₑ) ≤ domProjENN β g (y, x) := by
    rw [← map_uhpCoordEquiv_restrict_Ioi,
      lintegral_map' hm_w_map.eNorm uhpCoordEquiv.measurable.aemeasurable]
    have hcongr : (fun vu : ℝ × ℝ ↦
          ‖‖bergmanKernel β z (uhpCoordEquiv vu)‖ * ‖f (uhpCoordEquiv vu)‖ *
            (uhpCoordEquiv vu).im ^ β‖ₑ) ≤ᵐ[(volume.restrict (Set.Ioi 0)).prod volume]
        fun vu : ℝ × ℝ ↦ ENNReal.ofReal (domKer β (y + vu.1) (x - vu.2) * vu.1 ^ β) * g vu := by
      filter_upwards [hg_ae, (Measure.ae_prod_iff_ae_ae
        (measurableSet_Ioi.preimage measurable_fst)).mpr
          ((ae_restrict_mem measurableSet_Ioi).mono fun _ hv ↦ Eventually.of_forall fun _ ↦ hv)]
        with vu hgu (hvpos : 0 < vu.1)
      rw [uhpCoordEquiv_apply, uhpCoord_im, Real.eNorm_eq_ofReal (mul_nonneg
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.rpow_nonneg hvpos.le β)),
        ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
        ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm (f (uhpCoord vu)), hgu,
        norm_bergmanKernel_uhpCoord β hy hvpos x vu.2]
      calc ENNReal.ofReal (‖bergmanConst β‖ * ((x - vu.2) ^ 2 + (y + vu.1) ^ 2) ^ (-(2 + β) / 2)) *
            g vu * ENNReal.ofReal (vu.1 ^ β)
          ≤ ENNReal.ofReal (domKer β (y + vu.1) (x - vu.2)) * g vu * ENNReal.ofReal (vu.1 ^ β) := by
            gcongr; dsimp [domKer]; gcongr; linarith
        _ = ENNReal.ofReal (domKer β (y + vu.1) (x - vu.2) * vu.1 ^ β) * g vu := by
            rw [ENNReal.ofReal_mul (show 0 ≤ domKer β (y + vu.1) (x - vu.2) by
              dsimp [domKer]; positivity), mul_right_comm]
    have hm_prod : Measurable (fun vu : ℝ × ℝ ↦
        ENNReal.ofReal (domKer β (y + vu.1) (x - vu.2) * vu.1 ^ β) * g vu) :=
      (ENNReal.measurable_ofReal.comp ((measurable_const.mul
        ((by fun_prop : Measurable fun vu : ℝ × ℝ ↦
          (x - vu.2) ^ 2 + (y + vu.1) ^ 2).pow_const (-(2 + β) / 2))).mul
        (measurable_fst.pow_const β))).mul hg
    exact (lintegral_mono_ae hcongr).trans_eq (by rw [lintegral_prod _ hm_prod.aemeasurable]; rfl)
  have hint_w : IntegrableOn (fun w : ℂ ↦ ‖bergmanKernel β z w‖ * ‖f w‖ * w.im ^ β)
      UpperHalfPlane.upperHalfPlaneSet := ⟨hm_w, lt_of_le_of_lt hlint_le hPfin⟩
  have hnn_w : ∀ w ∈ UpperHalfPlane.upperHalfPlaneSet,
      0 ≤ ‖bergmanKernel β z w‖ * ‖f w‖ * w.im ^ β := fun w hw ↦
    mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (Real.rpow_nonneg (show 0 < w.im from hw).le β)
  refine ⟨hint_w, ?_⟩
  rw [← ofReal_norm, Complex.norm_real, bergmanProjPos_def,
    Real.norm_of_nonneg (setIntegral_nonneg measurableSet_upperHalfPlaneSet hnn_w),
    ofReal_integral_eq_lintegral_ofReal hint_w
      ((ae_restrict_iff' measurableSet_upperHalfPlaneSet).mpr (Eventually.of_forall hnn_w))]
  exact (setLIntegral_congr_fun measurableSet_upperHalfPlaneSet fun w hw ↦
    (Real.eNorm_eq_ofReal (hnn_w w hw)).symm).trans_le hlint_le

/-- Slice `eLpNorm` of a jointly a.e.-strongly measurable function on `ℝ × ℝ` is a.e.-strongly
measurable in the outer coordinate. -/
theorem aestronglyMeasurable_slice_eLpNorm {μ : Measure ℝ} {p : ℝ} (hp : 1 ≤ p)
    {f : ℝ × ℝ → ℂ} (hf : AEStronglyMeasurable f (μ.prod volume)) :
    AEStronglyMeasurable (fun y : ℝ ↦ eLpNorm (fun x : ℝ ↦ f (y, x)) (ENNReal.ofReal p) volume)
      μ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  refine (((hf.eNorm.measurable_mk.pow_const p).lintegral_prod_right' (ν := volume)).pow_const
    (1 / p)).aestronglyMeasurable.congr ?_
  filter_upwards [hf.prodMk_left, Measure.ae_ae_of_ae_prod hf.eNorm.ae_eq_mk] with y hy1 hy2
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
    ENNReal.ofReal_ne_top hy1, ENNReal.toReal_ofReal hp0.le]
  congr 1; exact lintegral_congr_ae (hy2.mono fun x hx ↦ by dsimp only; rw [hx])

/-- Joint measurability of `(yx, w) ↦ bergmanKernel β (uhpCoord yx) w * (w.im ^ β : ℂ)`. -/
theorem measurable_bergmanKernel_mul_im (β : ℝ) :
    Measurable (Function.uncurry fun yx : ℝ × ℝ ↦ fun w : ℂ ↦
      bergmanKernel β (uhpCoord yx) w * ((w.im ^ β : ℝ) : ℂ)) := by
  simp only [bergmanKernel_def, uhpCoord_def]
  refine (measurable_const.div ?_).mul
    (Complex.continuous_ofReal.measurable.comp
      ((Complex.continuous_im.measurable.comp measurable_snd).pow_const β))
  exact ((((Complex.continuous_ofReal.measurable.comp measurable_snd).add
    ((Complex.continuous_ofReal.measurable.comp measurable_fst).mul measurable_const)).comp
    measurable_fst).sub (Complex.continuous_conj.measurable.comp measurable_snd)).pow_const
    ((2 + β : ℝ) : ℂ)

/-- **Implication `(c) ⇒ (b)`** (`ll. 411–413, 472`): for $1 \le p, q < \infty$,
$\alpha, \beta > -1$, $\Phi \in \mathscr{L} \cup \mathscr{U}$, and $\alpha + 1 < q(\beta + 1)$,
the positive operator $P_\beta^+$ is bounded on $L^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$. -/
theorem isBergmanProjPosBounded_of_param_lt {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {α β p q : ℝ} (hα : -1 < α) (hβ : -1 < β) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (ε : Bool × Bool) (k : ℝ) (hparam : α + 1 < q * (β + 1)) :
    IsBergmanProjPosBounded β Φ ε k α p q := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hq_ne0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  obtain ⟨c_ker, hc_ker, hslice_ker⟩ := exists_pos_integral_rpow_sq_add hβ
  let C_β : ℝ := (‖bergmanConst β‖ + 1) * c_ker
  have hCβ_pos : 0 < C_β := mul_pos (by positivity) hc_ker
  let μ_out : Measure ℝ := lineWeightMeasure Φ ε k α
  have hσ_out : SigmaFinite μ_out := sigmaFinite_lineWeightMeasure hΦ.isGrowthFunction ε k α
  obtain ⟨C_H, hCH_pos, hH_bd⟩ := (hilbertOp_bounded_iff hΦ hα hβ hq ε k).mpr hparam
  refine ⟨C_β * C_H, mul_pos hCβ_pos hCH_pos, fun f hf ↦ ?_⟩
  let g : ℝ × ℝ → ℝ≥0∞ := hf.aestronglyMeasurable.eNorm.mk
  have hg_meas : Measurable g := hf.aestronglyMeasurable.eNorm.measurable_mk
  have hg_ae : (fun yx : ℝ × ℝ ↦ ‖f (uhpCoord yx)‖ₑ) =ᵐ[μ_out.prod (volume : Measure ℝ)] g :=
    hf.aestronglyMeasurable.eNorm.ae_eq_mk
  have hg_ae_std :
      (fun yx : ℝ × ℝ ↦ ‖f (uhpCoord yx)‖ₑ) =ᵐ[(volume.restrict (Set.Ioi 0)).prod volume] g :=
    ((ac_restrict_Ioi_lineWeightMeasure hΦ.isGrowthFunction ε k α).prod
      Measure.AbsolutelyContinuous.rfl).ae_eq hg_ae
  let h_norm : ℝ → ℝ≥0∞ := fun v ↦ eLpNorm (fun u : ℝ ↦ g (v, u)) (ENNReal.ofReal p) volume
  have hh_meas : Measurable h_norm := by
    have heq : h_norm = fun v ↦ (∫⁻ u : ℝ, g (v, u) ^ p) ^ (1 / p) := funext fun v ↦ by
      dsimp [h_norm]
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
        (by fun_prop : Measurable fun u : ℝ ↦ g (v, u)).aestronglyMeasurable,
        ENNReal.toReal_ofReal hp0.le]
      simp only [eNorm_eq_self]
    rw [heq]; exact ((hg_meas.pow_const p).lintegral_prod_right').pow_const (1 / p)
  have hh_ae : h_norm =ᵐ[μ_out]
      fun v ↦ eLpNorm (fun u : ℝ ↦ f (uhpCoord (v, u))) (ENNReal.ofReal p) volume := by
    filter_upwards [hf.aestronglyMeasurable.prodMk_left,
      Measure.ae_ae_of_ae_prod hg_ae] with v hfv hgv
    rw [← eLpNorm_eNorm _ hfv]; exact (eLpNorm_congr_ae hgv).symm
  have hh_lt_top : ∀ᵐ v ∂μ_out, h_norm v < ∞ :=
    TauCeti.ae_lt_top_of_eLpNorm_ne_top hq_ne0
      (by rw [eLpNorm_congr_ae hh_ae]; exact hf.eProdLpNorm_ne_top)
  let h_c : ℝ → ℂ := fun v ↦ ((h_norm v).toReal : ℂ)
  have hh_c_meas : Measurable h_c :=
    Complex.continuous_ofReal.measurable.comp hh_meas.ennreal_toReal
  have hh_c_enorm : (fun v : ℝ ↦ ‖h_c v‖ₑ) =ᵐ[μ_out] h_norm := by
    filter_upwards [hh_lt_top] with v hv
    dsimp only [h_c]; rw [← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hv.ne]
  have hh_c_mem : MemLp h_c (ENNReal.ofReal q) μ_out := by
    rw [memLp_iff, ← eLpNorm_eNorm _ hh_c_meas.aestronglyMeasurable, eLpNorm_congr_ae hh_c_enorm,
      eLpNorm_congr_ae hh_ae]
    exact hf.eProdLpNorm_lt_top
  let H : Lp ℂ (ENNReal.ofReal q) μ_out := hh_c_mem.toLp h_c
  have hH_ae : (⇑H : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioi 0)] h_c :=
    (lineWeightMeasure_ae_eq_iff hΦ.isGrowthFunction ε k α).mp hh_c_mem.coeFn_toLp
  obtain ⟨hint_H, hH_norm_le⟩ := hH_bd H
  have hhop_eq : ∀ᵐ y ∂μ_out, hilbertOpENNReal β h_norm y = ‖hilbertOp β H y‖ₑ := by
    have hh_lt_ioi : ∀ᵐ v ∂volume.restrict (Set.Ioi 0), h_norm v < ∞ :=
      (ac_restrict_Ioi_lineWeightMeasure hΦ.isGrowthFunction ε k α) hh_lt_top
    filter_upwards [ae_Ioi_lineWeightMeasure Φ ε k α, hint_H] with y (hy : 0 < y) hint_Hy
    have hnonneg_H : ∀ᵐ v ∂volume.restrict (Set.Ioi 0),
        H v * ((v ^ β / (y + v) ^ (1 + β) : ℝ) : ℂ) =
          (((h_norm v).toReal * (v ^ β / (y + v) ^ (1 + β)) : ℝ) : ℂ) := by
      filter_upwards [hH_ae] with v hHv; rw [hHv]; dsimp [h_c]; push_cast; ring
    have hnn_int : ∀ v ∈ Set.Ioi (0 : ℝ), 0 ≤ (h_norm v).toReal * (v ^ β / (y + v) ^ (1 + β)) :=
      fun v (hv : 0 < v) ↦ mul_nonneg ENNReal.toReal_nonneg (div_nonneg (Real.rpow_nonneg hv.le β)
        (Real.rpow_nonneg (by linarith) _))
    have hint_re : IntegrableOn
        (fun v : ℝ ↦ (h_norm v).toReal * (v ^ β / (y + v) ^ (1 + β))) (Set.Ioi 0) := by
      simpa using (hint_Hy.congr_fun_ae hnonneg_H).re
    rw [hilbertOp_def, hilbertOpENNReal_def,
      setIntegral_congr_ae measurableSet_Ioi ((ae_restrict_iff' measurableSet_Ioi).mp hnonneg_H),
      integral_complex_ofReal, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioi hnn_int),
      ofReal_integral_eq_lintegral_ofReal hint_re
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hnn_int))]
    refine setLIntegral_congr_fun_ae measurableSet_Ioi ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hh_lt_ioi] with v hv_lt hv
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hv_lt hv).ne, mul_comm]
  have hP_ae_fin_y : ∀ᵐ y ∂μ_out, ∀ᵐ x ∂volume, domProjENN β g (y, x) < ∞ := by
    filter_upwards [ae_Ioi_lineWeightMeasure Φ ε k α, hhop_eq] with y hy hhop_y
    have hsl := domProjENN_slice_le hp hc_ker hslice_ker hg_meas (show 0 < y from hy)
    rw [hhop_y] at hsl
    exact TauCeti.ae_lt_top_of_eLpNorm_ne_top hp_ne0
      (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top eNorm_ne_top) hsl)
  have hf_meas := aestronglyMeasurable_uhp_of_memProdLp hΦ.isGrowthFunction hf
  refine ⟨?_, ?_⟩
  · let ρ : Measure (ℝ × ℝ) := (volume.restrict (Set.Ioi (0 : ℝ))).prod volume
    let E : Set (ℝ × ℝ) := {yx : ℝ × ℝ | 0 < yx.1 ∧ domProjENN β g yx < ∞}
    have hEm : MeasurableSet E := (measurableSet_Ioi.preimage measurable_fst).inter
      (measurableSet_lt (measurable_domProjENN β hg_meas) measurable_const)
    have hE_ae : ∀ᵐ yx ∂ρ, yx ∈ E :=
      ((Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.preimage measurable_fst)).mpr
        ((ae_restrict_mem measurableSet_Ioi).mono fun _ hy ↦ Eventually.of_forall fun _ ↦ hy)).and
        ((Measure.ae_prod_iff_ae_ae
          (measurableSet_lt (measurable_domProjENN β hg_meas) measurable_const)).mpr
          ((ac_restrict_Ioi_lineWeightMeasure hΦ.isGrowthFunction ε k α) hP_ae_fin_y))
    have himg_ae : ∀ᵐ z ∂volume.restrict UpperHalfPlane.upperHalfPlaneSet,
        z ∈ uhpCoordEquiv '' E := by
      rw [← map_uhpCoordEquiv_restrict_Ioi, ae_iff]
      change (Measure.map uhpCoordEquiv ρ) (uhpCoordEquiv '' E)ᶜ = 0
      rw [Measure.map_apply uhpCoordEquiv.measurable
          (uhpCoordEquiv.measurableEmbedding.measurableSet_image.mpr hEm).compl,
        show uhpCoordEquiv ⁻¹' (uhpCoordEquiv '' E)ᶜ = Eᶜ by ext yx; simp]
      exact ae_iff.mp hE_ae
    filter_upwards [himg_ae] with z hz
    obtain ⟨⟨y, x⟩, ⟨hy0, hPfin⟩, rfl⟩ := hz
    rw [uhpCoordEquiv_apply]
    exact (domProjENN_pointwise_uhp hf_meas hg_meas hg_ae_std hy0 hPfin).1
  · have hm_prod_abs : AEStronglyMeasurable
        (Function.uncurry fun yx : ℝ × ℝ ↦ fun w : ℂ ↦
          ‖bergmanKernel β (uhpCoord yx) w‖ * |w.im ^ β| * ‖f w‖)
        ((μ_out.prod (volume : Measure ℝ)).prod
          (volume.restrict UpperHalfPlane.upperHalfPlaneSet)) :=
      (((measurable_bergmanKernel_mul_im β).norm.aestronglyMeasurable).mul
        ((hf_meas.norm).comp_snd (μ := μ_out.prod (volume : Measure ℝ)))).congr
        (Eventually.of_forall fun ⟨yx, w⟩ ↦ by
          simp only [Function.uncurry_apply_pair, Pi.mul_apply, norm_mul, Complex.norm_real,
            Real.norm_eq_abs])
    have hm_outer_abs : AEStronglyMeasurable
        (fun yx : ℝ × ℝ ↦ ((∫ w in UpperHalfPlane.upperHalfPlaneSet,
          ‖bergmanKernel β (uhpCoord yx) w‖ * |w.im ^ β| * ‖f w‖ : ℝ) : ℂ))
        (μ_out.prod (volume : Measure ℝ)) :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable hm_prod_abs.integral_prod_right'
    have hm_outer : AEStronglyMeasurable
        (fun yx : ℝ × ℝ ↦ ((bergmanProjPos β (fun w ↦ ‖f w‖) (uhpCoord yx) : ℝ) : ℂ))
        (μ_out.prod (volume : Measure ℝ)) := by
      refine hm_outer_abs.congr (Eventually.of_forall fun yx ↦ ?_)
      dsimp only; congr 1; rw [bergmanProjPos_def]
      refine setIntegral_congr_fun measurableSet_upperHalfPlaneSet fun w hw ↦ ?_
      have hw0 : 0 < w.im := hw
      rw [abs_of_nonneg (Real.rpow_nonneg hw0.le β)]; ring
    have hsec_le : ∀ᵐ y ∂μ_out,
        eLpNorm (fun x : ℝ ↦ ((bergmanProjPos β (fun w ↦ ‖f w‖) (uhpCoord (y, x)) : ℝ) : ℂ))
          (ENNReal.ofReal p) volume ≤ ENNReal.ofReal C_β * ‖hilbertOp β H y‖ₑ := by
      filter_upwards [ae_Ioi_lineWeightMeasure Φ ε k α, hhop_eq, hP_ae_fin_y,
        hm_outer.prodMk_left] with y hy hhop_y hPx_fin hmeas_x
      have hae_x : ∀ᵐ x ∂volume,
          ‖((bergmanProjPos β (fun w ↦ ‖f w‖) (uhpCoord (y, x)) : ℝ) : ℂ)‖ₑ ≤
            domProjENN β g (y, x) := by
        filter_upwards [hPx_fin] with x hxfin
        exact (domProjENN_pointwise_uhp hf_meas hg_meas hg_ae_std (show 0 < y from hy) hxfin).2
      refine (eLpNorm_mono_eNorm_ae (g := fun x : ℝ ↦ domProjENN β g (y, x)) hmeas_x
        (hae_x.mono fun x hx ↦ by simpa only [eNorm_eq_self] using hx)).trans ?_
      have hsl := domProjENN_slice_le hp hc_ker hslice_ker hg_meas (show 0 < y from hy)
      rwa [hhop_y] at hsl
    calc eMixedUhNorm (omegaWeight Φ ε k) α p q
          (fun z ↦ ((bergmanProjPos β (fun w ↦ ‖f w‖) z : ℝ) : ℂ))
        ≤ eLpNorm (fun y : ℝ ↦ ENNReal.ofReal C_β * ‖hilbertOp β H y‖ₑ)
            (ENNReal.ofReal q) μ_out :=
          eLpNorm_mono_eNorm_ae (aestronglyMeasurable_slice_eLpNorm hp hm_outer)
            (hsec_le.mono fun y hy ↦ by simpa only [eNorm_eq_self] using hy)
      _ = ENNReal.ofReal C_β * eLpNorm (hilbertOp β H) (ENNReal.ofReal q) μ_out := by
          rw [eLpNorm_const_mul_ennreal_of_pos (ENNReal.ofReal_pos.mpr hq0),
            eLpNorm_eNorm _
              (stronglyMeasurable_hilbertOp β (Lp.stronglyMeasurable H)).aestronglyMeasurable]
      _ ≤ ENNReal.ofReal C_β * (ENNReal.ofReal C_H * eLpNorm H (ENNReal.ofReal q) μ_out) :=
          mul_le_mul_right hH_norm_le _
      _ = ENNReal.ofReal (C_β * C_H) * eMixedUhNorm (omegaWeight Φ ε k) α p q f := by
          rw [ENNReal.ofReal_mul hCβ_pos.le, mul_assoc,
            eLpNorm_congr_ae hh_c_mem.coeFn_toLp,
            ← eLpNorm_eNorm _ hh_c_meas.aestronglyMeasurable,
            eLpNorm_congr_ae hh_c_enorm, eLpNorm_congr_ae hh_ae]
          rfl

end Sufficiency

theorem abs_arg_le_of_small_im {s : ℝ} (hs : 0 < s) {η : ℂ} (hre : 0 < η.re)
    (him : |η.im| ≤ min (1 / 2) (1 / (5 * s)) * η.re) :
    |η.arg| ≤ 2 / (5 * s) := by
  have hnorm_ge : η.re ≤ ‖η‖ := Complex.re_le_norm η
  have hnorm_pos : 0 < ‖η‖ := lt_of_lt_of_le hre hnorm_ge
  let κ : ℝ := min (1 / 2) (1 / (5 * s))
  have hdiv : |η.im / ‖η‖| ≤ κ := by
    rw [abs_div, abs_of_pos hnorm_pos, div_le_iff₀ hnorm_pos]
    exact him.trans (mul_le_mul_of_nonneg_left hnorm_ge (lt_min (by norm_num) (by positivity)).le)
  have harcsin_le : |Real.arcsin (η.im / ‖η‖)| ≤ 2 * |η.im / ‖η‖| := by
    set t := η.im / ‖η‖
    have ht_bounds : -1 ≤ t ∧ t ≤ 1 :=
      abs_le.mp (hdiv.trans ((min_le_left _ _).trans (by norm_num)))
    have ht_pi : 2 * |t| ≤ Real.pi / 2 := by
      linarith [hdiv.trans (min_le_left _ _), Real.two_le_pi]
    have hmem_Icc : 2 * |t| ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos, abs_nonneg t], ht_pi⟩
    have hsin : |t| ≤ Real.sin (2 * |t|) :=
      (show |t| ≤ (2 / Real.pi) * (2 * |t|) by
        rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]; nlinarith [abs_nonneg t, Real.pi_le_four]
      ).trans (Real.mul_le_sin (by positivity) ht_pi)
    rcases le_or_gt 0 t with ht0 | ht0
    · rw [abs_of_nonneg ht0, abs_of_nonneg (Real.arcsin_nonneg.mpr ht0)]
      exact (Real.arcsin_le_iff_le_sin ht_bounds
        (by simpa [abs_of_nonneg ht0] using hmem_Icc)).mpr (by simpa [abs_of_nonneg ht0] using hsin)
    · rw [abs_of_neg ht0, abs_of_neg (Real.arcsin_lt_zero.mpr ht0), ← Real.arcsin_neg]
      exact (Real.arcsin_le_iff_le_sin ⟨by linarith [ht_bounds.2], by linarith [ht_bounds.1]⟩
        (by simpa [abs_of_neg ht0] using hmem_Icc)).mpr (by simpa [abs_of_neg ht0] using hsin)
  rw [Complex.arg, ite_eq_left_iff.mpr fun h ↦ absurd hre.le h]
  exact harcsin_le.trans ((mul_le_mul_of_nonneg_left (hdiv.trans (min_le_right _ _))
    (by norm_num)).trans_eq (by ring))

theorem re_cpow_neg_ge_of_small_im {s : ℝ} (hs : 0 < s) {η : ℂ} (hre : 0 < η.re)
    (him : |η.im| ≤ min (1 / 2) (1 / (5 * s)) * η.re) :
    (1 / 2) * ‖η‖ ^ (-s) ≤ (η ^ ((-s : ℝ) : ℂ)).re := by
  have hη_ne : η ≠ 0 := fun h ↦ by rw [h, zero_re] at hre; exact lt_irrefl 0 hre
  have hnorm_pos : 0 < ‖η‖ := lt_of_lt_of_le hre (Complex.re_le_norm η)
  have hmul_arg : |(-s) * η.arg| ≤ Real.pi / 3 := by
    rw [abs_mul, abs_neg, abs_of_pos hs]
    calc s * |η.arg| ≤ s * (2 / (5 * s)) :=
          mul_le_mul_of_nonneg_left (abs_arg_le_of_small_im hs hre him) hs.le
      _ = 2 / 5 := by field_simp [hs.ne']
      _ ≤ Real.pi / 3 := by linarith [Real.two_le_pi]
  have hcos_ge : 1 / 2 ≤ Real.cos ((-s) * η.arg) := by
    obtain ⟨_, hhi⟩ := abs_le.mp hmul_arg
    have hpi_le : Real.pi / 3 ≤ Real.pi := by linarith [Real.pi_pos]
    rw [← Real.cos_pi_div_three]
    rcases le_or_gt 0 ((-s) * η.arg) with h0 | h0
    · exact Real.cos_le_cos_of_nonneg_of_le_pi h0 hpi_le hhi
    · rw [← Real.cos_neg ((-s) * η.arg)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (neg_nonneg.mpr h0.le) hpi_le (by linarith)
  rw [Complex.cpow_def_of_ne_zero hη_ne, Complex.exp_re,
    show (Complex.log η * ((-s : ℝ) : ℂ)).re = Real.log ‖η‖ * (-s) by simp [Complex.log_re],
    show (Complex.log η * ((-s : ℝ) : ℂ)).im = (-s) * η.arg by simp [Complex.log_im, mul_comm],
    ← Real.rpow_def_of_pos hnorm_pos, mul_comm (1 / 2)]
  exact mul_le_mul_of_nonneg_left hcos_ge (Real.rpow_nonneg hnorm_pos.le (-s))


end
end Papers.arxiv_2401_02507
