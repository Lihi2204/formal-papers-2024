module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timon Ruben Weinmann, "The Coherent State
   Transform and an Application to the Hyperbolic Laplacian", arXiv:2406.16657 (v2),
   https://arxiv.org/abs/2406.16657v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16657.CoherentSymbols
public import Papers.arxiv_2406_16657.SpectralRiesz

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Hyperbolic Half-Plane Unitary Transform and Operator Setup (Section 3.1)

Formalization of Section 3.1 (`main.tex` lines `265–325`, specifically `Subsection 3.1` at lines
`266–279`) and shared hyperbolic operator setup of Timon Ruben Weinmann, *The Coherent State
Transform and an Application to the Hyperbolic Laplacian* (`arXiv:2406.16657v2`), proved under
standard Lean axioms:

- **Section 3.1 (`main.tex:266–279`)**: upper half-plane model `ℍⁿ⁺¹ = {(y, x) ∈ ℝ × ℝⁿ | 0 < y}`,
  hyperbolic Riemannian volume measure `y^{-(n+1)} dy dx`, unitary coordinate transformation
  `(Uf)(t, x) = e^{-(n/2)t} f(eᵗ, x)` (`hyperbolicUnitaryₗᵢ`), and the Laplace–Beltrami
  conjugation identity `hyperbolicLaplaceBeltrami_conj`,
  `e^{-(n/2)t}(-y^{n+1} ∂_y(y^{1-n} ∂_y f) - y² Δ_x f)|_{y=eᵗ} = (-∂_t² - e^{2t} Δ_x + n²/4)(Uf)`.
- **Shared hyperbolic operator & window-moment setup**: diagonal diffusion matrix
  `hyperbolicCoeff`, uniform ellipticity and `DirichletEigenData` existence
  (`exists_dirichletEigenData_hyperbolic`), principal phase-space symbol `hyperbolicPhaseSymbol`,
  Weyl phase-space integral `weylIntegralHyperbolic`, window moments `windowMomentC1`,
  `windowMomentC2`, `windowMomentC3` (with dilation scaling and `c₃(g^ε) → 1`), symbol
  integrability `integrable_max_hyperbolicPhaseSymbol`, and frequency-measure rescaling.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Set Topology TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2406_16657

/-! ### Section 3.1: Half-Plane Model `ℍⁿ⁺¹` and Unitary Coordinate Change `y = eᵗ` -/

section HyperbolicHalfPlane

/-- Upper half-plane model `ℍⁿ⁺¹ = {(y, x) ∈ ℝ × ℝⁿ | 0 < y}`. -/
@[expose] def hyperbolicHalfPlane (n : ℕ) : Set (ℝ × EuclideanSpace ℝ (Fin n)) :=
  {p | 0 < p.1}

/-- Hyperbolic Riemannian volume measure `y^{-(n+1)} dy dx` restricted to `ℍⁿ⁺¹`. -/
@[expose] def hyperbolicHalfPlaneMeasure (n : ℕ) : Measure (ℝ × EuclideanSpace ℝ (Fin n)) :=
  (Measure.withDensity volume (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
    ENNReal.ofReal (p.1 ^ (-(n + 1 : ℤ))))).restrict (hyperbolicHalfPlane n)

/-- Pointwise unitary coordinate transformation `(Uf)(t, x) = e^{-(n/2)t} f(eᵗ, x)`. -/
@[expose] def hyperbolicUnitaryFun (n : ℕ) (f : ℝ × EuclideanSpace ℝ (Fin n) → ℂ)
    (q : ℝ × EuclideanSpace ℝ (Fin n)) : ℂ :=
  ↑(Real.exp (-((n : ℝ) / 2) * q.1)) * f (Real.exp q.1, q.2)

/-- Pointwise inverse transformation `(U⁻¹g)(y, x) = y^{n/2} g(log y, x)` on `y > 0`. -/
@[expose] def hyperbolicUnitaryInvFun (n : ℕ) (g : ℝ × EuclideanSpace ℝ (Fin n) → ℂ)
    (p : ℝ × EuclideanSpace ℝ (Fin n)) : ℂ :=
  ↑(p.1 ^ ((n : ℝ) / 2)) * g (Real.log p.1, p.2)

/-- Pointwise left-inverse identity `U (U⁻¹ g) = g` for the hyperbolic unitary transform. -/
lemma hyperbolicUnitaryFun_invFun (n : ℕ) (g : ℝ × EuclideanSpace ℝ (Fin n) → ℂ)
    (q : ℝ × EuclideanSpace ℝ (Fin n)) :
    hyperbolicUnitaryFun n (hyperbolicUnitaryInvFun n g) q = g q := by
  simp only [hyperbolicUnitaryFun, hyperbolicUnitaryInvFun]
  rw [← mul_assoc, ← Complex.ofReal_mul, Real.rpow_def_of_pos (Real.exp_pos q.1),
    Real.log_exp, ← Real.exp_add,
    show -((n : ℝ) / 2) * q.1 + q.1 * ((n : ℝ) / 2) = 0 by ring,
    Real.exp_zero, Complex.ofReal_one, one_mul]

/-- Pointwise right-inverse identity `U⁻¹ (U f) = f` on `ℍⁿ⁺¹`. -/
lemma hyperbolicUnitaryInvFun_fun (n : ℕ) (f : ℝ × EuclideanSpace ℝ (Fin n) → ℂ)
    {p : ℝ × EuclideanSpace ℝ (Fin n)} (hp : p ∈ hyperbolicHalfPlane n) :
    hyperbolicUnitaryInvFun n (hyperbolicUnitaryFun n f) p = f p := by
  have hy : 0 < p.1 := hp
  simp only [hyperbolicUnitaryInvFun, hyperbolicUnitaryFun, Real.exp_log hy]
  rw [← mul_assoc, ← Complex.ofReal_mul, Real.rpow_def_of_pos hy, ← Real.exp_add,
    show Real.log p.1 * ((n : ℝ) / 2) + -((n : ℝ) / 2) * Real.log p.1 = 0 by ring,
    Real.exp_zero, Complex.ofReal_one, one_mul]

/-- Pointwise Jacobian squared-norm relation for `hyperbolicUnitaryFun`. -/
lemma norm_hyperbolicUnitaryFun_sq (n : ℕ) (f : ℝ × EuclideanSpace ℝ (Fin n) → ℂ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖hyperbolicUnitaryFun n f (t, x)‖ ^ 2 =
      Real.exp t * ((Real.exp t) ^ (-(n + 1 : ℤ)) * ‖f (Real.exp t, x)‖ ^ 2) := by
  dsimp only [hyperbolicUnitaryFun]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
    mul_pow, ← Real.exp_nat_mul, ← mul_assoc]
  have hexp : Real.exp ((2 : ℕ) * (-((n : ℝ) / 2) * t)) =
      Real.exp t * (Real.exp t) ^ (-(n + 1 : ℤ)) := by
    rw [← Real.rpow_intCast (Real.exp t) (-(n + 1 : ℤ)),
      Real.rpow_def_of_pos (Real.exp_pos t), Real.log_exp, ← Real.exp_add]
    congr 1; push_cast; ring
  rw [mul_assoc, hexp, mul_assoc]

private lemma measurableSet_hyperbolicHalfPlane (n : ℕ) :
    MeasurableSet (hyperbolicHalfPlane n) :=
  (isOpen_lt continuous_const continuous_fst).measurableSet

private lemma measurable_hyperbolicDensity (n : ℕ) :
    Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (p.1 ^ (-(n + 1 : ℤ)))) := by fun_prop

private lemma hyperbolicHalfPlaneMeasure_eq (n : ℕ) :
    hyperbolicHalfPlaneMeasure n =
      (volume.restrict (hyperbolicHalfPlane n)).withDensity fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        ENNReal.ofReal (p.1 ^ (-(n + 1 : ℤ))) :=
  restrict_withDensity (measurableSet_hyperbolicHalfPlane n) _

private lemma null_of_hyperbolicHalfPlaneMeasure_eq_zero (n : ℕ)
    {s : Set (ℝ × EuclideanSpace ℝ (Fin n))} (hs : MeasurableSet s)
    (hzero : hyperbolicHalfPlaneMeasure n s = 0) :
    (volume.restrict (hyperbolicHalfPlane n)) s = 0 := by
  have hmeas_hp := measurableSet_hyperbolicHalfPlane n
  rw [hyperbolicHalfPlaneMeasure, Measure.restrict_apply hs,
    withDensity_apply _ (hs.inter hmeas_hp),
    setLIntegral_eq_zero_iff' (hs.inter hmeas_hp)
      (measurable_hyperbolicDensity n).aemeasurable] at hzero
  rw [Measure.restrict_apply hs, measure_eq_zero_iff_ae_notMem]
  filter_upwards [hzero] with p hp0 hp
  exact (ENNReal.ofReal_pos.mpr (zpow_pos hp.2 _)).ne' (hp0 hp)

/-- The exponential coordinate map `(t, x) ↦ (eᵗ, x)` is quasi-measure-preserving into
`hyperbolicHalfPlaneMeasure n`. -/
lemma quasiMeasurePreserving_expProd_hyperbolic (n : ℕ) :
    QuasiMeasurePreserving
      (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ (Real.exp q.1, q.2))
      volume (hyperbolicHalfPlaneMeasure n) := by
  have hqmp_exp : QuasiMeasurePreserving Real.exp volume volume := by
    refine ⟨Real.measurable_exp.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hzero ↦ ?_⟩
    rw [Measure.map_apply Real.measurable_exp hs]
    have hpre : Real.exp ⁻¹' s = Real.log '' (s ∩ Ioi 0) := by
      ext t; simp only [mem_preimage, mem_image, mem_inter_iff, mem_Ioi]
      exact ⟨fun ht ↦ ⟨Real.exp t, ⟨ht, Real.exp_pos t⟩, Real.log_exp t⟩,
        by rintro ⟨y, ⟨hys, hy⟩, rfl⟩; rwa [Real.exp_log hy]⟩
    rw [hpre]
    exact MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (Real.differentiableOn_log.mono fun _ hy ↦ hy.2.ne')
      (measure_mono_null inter_subset_left hzero)
  have hmeas_expProd : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ (Real.exp q.1, q.2)) :=
    (Real.measurable_exp.comp measurable_fst).prodMk measurable_snd
  have hqmp_vol : QuasiMeasurePreserving
      (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ (Real.exp q.1, q.2)) volume volume := by
    rw [Measure.volume_eq_prod]
    exact QuasiMeasurePreserving.prodMap hqmp_exp (QuasiMeasurePreserving.id volume)
  refine ⟨hmeas_expProd.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hzero ↦ ?_⟩
  rw [Measure.map_apply hmeas_expProd hs]
  have hnull_hp : volume (s ∩ hyperbolicHalfPlane n) = 0 := by
    simpa [Measure.restrict_apply hs] using null_of_hyperbolicHalfPlaneMeasure_eq_zero n hs hzero
  refine measure_mono_null
    (t := (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ (Real.exp q.1, q.2)) ⁻¹'
      (s ∩ hyperbolicHalfPlane n)) (fun q hq ↦ ⟨hq, Real.exp_pos q.1⟩) ?_
  rw [← Measure.map_apply hmeas_expProd (hs.inter (measurableSet_hyperbolicHalfPlane n))]
  exact hqmp_vol.2 hnull_hp

/-- The logarithmic coordinate map `(y, x) ↦ (log y, x)` is quasi-measure-preserving from
`hyperbolicHalfPlaneMeasure n` to Lebesgue measure. -/
lemma quasiMeasurePreserving_logProd_hyperbolic (n : ℕ) :
    QuasiMeasurePreserving
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ (Real.log p.1, p.2))
      (hyperbolicHalfPlaneMeasure n) volume := by
  have hmeas_hp := measurableSet_hyperbolicHalfPlane n
  have hlog_qmp : QuasiMeasurePreserving Real.log (volume.restrict (Ioi (0 : ℝ))) volume := by
    refine ⟨Real.measurable_log.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hzero ↦ ?_⟩
    rw [Measure.map_apply Real.measurable_log hs, Measure.restrict_apply (Real.measurable_log hs)]
    have hpre : Real.log ⁻¹' s ∩ Ioi (0 : ℝ) = Real.exp '' s := by
      ext y; simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_image]
      exact ⟨fun ⟨hys, hy⟩ ↦ ⟨Real.log y, hys, Real.exp_log hy⟩,
        by rintro ⟨t, hts, rfl⟩; exact ⟨by rwa [Real.log_exp], Real.exp_pos t⟩⟩
    rw [hpre]
    exact MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
      volume (fun x _ ↦ (Real.differentiable_exp x).differentiableWithinAt) hzero
  have hres_eq : volume.restrict (hyperbolicHalfPlane n) =
      (volume.restrict (Ioi (0 : ℝ))).prod volume := by
    ext s hs
    rw [Measure.restrict_apply hs, Measure.volume_eq_prod, Measure.prod_apply (hs.inter hmeas_hp),
      Measure.prod_apply hs]
    have hfn : (fun y : ℝ ↦ volume (Prod.mk y ⁻¹' (s ∩ hyperbolicHalfPlane n))) =
        (Ioi (0 : ℝ)).indicator fun y : ℝ ↦ volume (Prod.mk y ⁻¹' s) := by
      ext y; by_cases hy : 0 < y
      · simp [hyperbolicHalfPlane, hy, show Prod.mk y ⁻¹' (s ∩ {p | 0 < p.1}) = Prod.mk y ⁻¹' s
          by ext x; simp [hy]]
      · simp [hyperbolicHalfPlane, hy, show Prod.mk y ⁻¹' (s ∩ {p | 0 < p.1}) = ∅
          by ext x; simp [hy]]
    rw [hfn, lintegral_indicator measurableSet_Ioi]
  have hmeas_logProd : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ (Real.log p.1, p.2)) :=
    (Real.measurable_log.comp measurable_fst).prodMk measurable_snd
  have hprod_qmp : QuasiMeasurePreserving
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ (Real.log p.1, p.2))
      (volume.restrict (hyperbolicHalfPlane n)) volume := by
    rw [hres_eq, Measure.volume_eq_prod]
    exact QuasiMeasurePreserving.prodMap hlog_qmp (QuasiMeasurePreserving.id volume)
  refine ⟨hmeas_logProd.aemeasurable,
    (Measure.AbsolutelyContinuous.map ?_ hmeas_logProd).trans hprod_qmp.2⟩
  rw [hyperbolicHalfPlaneMeasure_eq]; exact withDensity_absolutelyContinuous _ _

/-- Squared `L²(μ)` norm identity `‖u‖² = ∫ ‖u x‖² ∂μ` for an arbitrary measure `μ`. -/
lemma l2_norm_sq_eq_integral_general {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (u : Lp ℂ 2 μ) :
    ‖u‖ ^ 2 = ∫ x, ‖(u : α → ℂ) x‖ ^ 2 ∂μ := by
  rw [Lp.norm_def,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable u),
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
      ((Lp.memLp u).integrable_norm_pow two_ne_zero).aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.toReal_pow, ← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul,
    show (2 : ℝ)⁻¹ * ((2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one]
  congr 2; ext x; rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two]

/-- `L²(ℝⁿ⁺¹)` membership and norm-preservation identity for `hyperbolicUnitaryFun`. -/
lemma memLp_hyperbolicUnitaryFun (n : ℕ)
    (f : Lp ℂ 2 (hyperbolicHalfPlaneMeasure n)) :
    MemLp (hyperbolicUnitaryFun n (f : ℝ × EuclideanSpace ℝ (Fin n) → ℂ)) 2 volume ∧
      ∫ q, ‖hyperbolicUnitaryFun n (f : ℝ × EuclideanSpace ℝ (Fin n) → ℂ) q‖ ^ 2 =
        ∫ p, ‖(f : ℝ × EuclideanSpace ℝ (Fin n) → ℂ) p‖ ^ 2 ∂(hyperbolicHalfPlaneMeasure n) := by
  have hmeas_hp := measurableSet_hyperbolicHalfPlane n
  let μ_wd := (volume.restrict (hyperbolicHalfPlane n)).withDensity fun p : ℝ ×
    EuclideanSpace ℝ (Fin n) ↦ ENNReal.ofReal (p.1 ^ (-(n + 1 : ℤ)))
  have hμ_eq : hyperbolicHalfPlaneMeasure n = μ_wd := hyperbolicHalfPlaneMeasure_eq n
  have hf_sq_res : Integrable
      (fun p ↦ p.1 ^ (-(n + 1 : ℤ)) * ‖(f : ℝ × EuclideanSpace ℝ (Fin n) → ℂ) p‖ ^ 2)
      (volume.restrict (hyperbolicHalfPlane n)) := by
    have hf_sq_hp : Integrable (fun p ↦ ‖(f : ℝ × EuclideanSpace ℝ (Fin n) → ℂ) p‖ ^ 2) μ_wd :=
      hμ_eq ▸ (Lp.memLp f).integrable_norm_pow two_ne_zero
    refine ((integrable_withDensity_iff (measurable_hyperbolicDensity n)
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mp hf_sq_hp).congr ?_
    filter_upwards [ae_restrict_mem hmeas_hp] with p hp
    simp only [ENNReal.toReal_ofReal (zpow_nonneg (le_of_lt hp) _)]; ring
  have hf_sq_ind : Integrable
      ((hyperbolicHalfPlane n).indicator fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        p.1 ^ (-(n + 1 : ℤ)) * ‖(f : ℝ × EuclideanSpace ℝ (Fin n) → ℂ) p‖ ^ 2)
      ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin n)))) := by
    rw [← Measure.volume_eq_prod]; exact (integrable_indicator_iff hmeas_hp).mpr hf_sq_res
  have hslice_int : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      Integrable (fun t : ℝ ↦
        ‖hyperbolicUnitaryFun n (f : ℝ × EuclideanSpace ℝ (Fin n) → ℂ) (t, x)‖ ^ 2) volume ∧
      (∫ t : ℝ, ‖hyperbolicUnitaryFun n (f : ℝ × EuclideanSpace ℝ (Fin n) → ℂ) (t, x)‖ ^ 2) =
        ∫ y : ℝ, (hyperbolicHalfPlane n).indicator (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
          p.1 ^ (-(n + 1 : ℤ)) * ‖(f : ℝ × EuclideanSpace ℝ (Fin n) → ℂ) p‖ ^ 2) (y, x) := by
    filter_upwards [hf_sq_ind.prod_left_ae] with x hx
    have h_ioi : IntegrableOn (fun y : ℝ ↦
        y ^ (-(n + 1 : ℤ)) * ‖(f : ℝ × EuclideanSpace ℝ (Fin n) → ℂ) (y, x)‖ ^ 2) (Ioi 0) := by
      rw [← integrable_indicator_iff (measurableSet_Ioi (a := (0 : ℝ)))]
      exact hx.congr (.of_forall fun y ↦ by by_cases hy : 0 < y <;> simp [hyperbolicHalfPlane, hy])
    refine ⟨?_, ?_⟩
    · simp_rw [norm_hyperbolicUnitaryFun_sq]
      exact (MeasureTheory.integrable_comp_exp (fun y : ℝ ↦
        y ^ (-(n + 1 : ℤ)) * ‖(f : ℝ × EuclideanSpace ℝ (Fin n) → ℂ) (y, x)‖ ^ 2)).mpr h_ioi
    · simp_rw [norm_hyperbolicUnitaryFun_sq, ← smul_eq_mul (a := Real.exp _)]
      rw [MeasureTheory.integral_comp_exp (fun y : ℝ ↦
        y ^ (-(n + 1 : ℤ)) * ‖(f : ℝ × EuclideanSpace ℝ (Fin n) → ℂ) (y, x)‖ ^ 2),
        ← integral_indicator (measurableSet_Ioi (a := (0 : ℝ)))]
      exact integral_congr_ae
        (.of_forall fun y ↦ by by_cases hy : 0 < y <;> simp [hyperbolicHalfPlane, hy])
  have hsm : AEStronglyMeasurable
      (hyperbolicUnitaryFun n (f : ℝ × EuclideanSpace ℝ (Fin n) → ℂ)) volume :=
    (by fun_prop : Continuous fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
      (↑(Real.exp (-((n : ℝ) / 2) * q.1)) : ℂ)).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
        (quasiMeasurePreserving_expProd_hyperbolic n))
  have hint_prod : Integrable
      (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
        ‖hyperbolicUnitaryFun n (f : ℝ × EuclideanSpace ℝ (Fin n) → ℂ) q‖ ^ 2)
      ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin n)))) := by
    rw [integrable_prod_iff' (by rw [← Measure.volume_eq_prod]; exact hsm.norm.pow 2)]
    refine ⟨hslice_int.mono fun _ h ↦ h.1, hf_sq_ind.integral_prod_right.congr ?_⟩
    filter_upwards [hslice_int] with x hx
    simp_rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hx.2.symm
  refine ⟨(memLp_two_iff_integrable_sq_norm hsm).mpr (by rwa [Measure.volume_eq_prod]), ?_⟩
  have h_rhs : (∫ p, ‖(f : ℝ × EuclideanSpace ℝ (Fin n) → ℂ) p‖ ^ 2
      ∂(hyperbolicHalfPlaneMeasure n)) =
      ∫ p, ‖(f : ℝ × EuclideanSpace ℝ (Fin n) → ℂ) p‖ ^ 2 ∂μ_wd := by congr 1
  rw [Measure.volume_eq_prod, integral_prod_symm _ hint_prod,
    integral_congr_ae (hslice_int.mono fun _ h ↦ h.2), ← integral_prod_symm _ hf_sq_ind,
    ← Measure.volume_eq_prod, integral_indicator hmeas_hp, h_rhs,
    integral_withDensity_eq_integral_toReal_smul (measurable_hyperbolicDensity n)
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem hmeas_hp] with p hp
  simp only [ENNReal.toReal_ofReal (zpow_nonneg (le_of_lt hp) _), smul_eq_mul]

/-- `L²(ℍⁿ⁺¹, y^{-(n+1)} dy dx)` membership for `hyperbolicUnitaryInvFun`. -/
lemma memLp_hyperbolicUnitaryInvFun (n : ℕ) (g : Lp ℂ 2 volume) :
    MemLp (hyperbolicUnitaryInvFun n (g : ℝ × EuclideanSpace ℝ (Fin n) → ℂ)) 2
      (hyperbolicHalfPlaneMeasure n) := by
  have hmeas_hp := measurableSet_hyperbolicHalfPlane n
  have hsm : AEStronglyMeasurable
      (hyperbolicUnitaryInvFun n (g : ℝ × EuclideanSpace ℝ (Fin n) → ℂ))
      (hyperbolicHalfPlaneMeasure n) :=
    (by fun_prop : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      (↑(p.1 ^ ((n : ℝ) / 2)) : ℂ)).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable g).comp_quasiMeasurePreserving
        (quasiMeasurePreserving_logProd_hyperbolic n))
  have hac_rev : volume.restrict (hyperbolicHalfPlane n) ≪ hyperbolicHalfPlaneMeasure n :=
    Measure.AbsolutelyContinuous.mk fun _ hs hzero ↦
      null_of_hyperbolicHalfPlaneMeasure_eq_zero n hs hzero
  refine (memLp_two_iff_integrable_sq_norm hsm).mpr ?_
  rw [hyperbolicHalfPlaneMeasure_eq, integrable_withDensity_iff (measurable_hyperbolicDensity n)
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  change IntegrableOn _ (hyperbolicHalfPlane n) volume
  rw [← integrable_indicator_iff hmeas_hp]
  have hvol : (volume : Measure (ℝ × EuclideanSpace ℝ (Fin n))) =
      (volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    Measure.volume_eq_prod ℝ (EuclideanSpace ℝ (Fin n))
  have hg_sq : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
      ‖(g : ℝ × EuclideanSpace ℝ (Fin n) → ℂ) q‖ ^ 2)
      ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin n)))) :=
    hvol ▸ (Lp.memLp g).integrable_norm_pow two_ne_zero
  have h_ind_eq : ∀ (x : EuclideanSpace ℝ (Fin n)) (y : ℝ),
      (hyperbolicHalfPlane n).indicator (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        ‖hyperbolicUnitaryInvFun n (g : ℝ × EuclideanSpace ℝ (Fin n) → ℂ) p‖ ^ 2 *
          (ENNReal.ofReal (p.1 ^ (-(n + 1 : ℤ)))).toReal) (y, x) =
      (Ioi (0 : ℝ)).indicator (fun y : ℝ ↦ y ^ (-(n + 1 : ℤ)) *
        ‖hyperbolicUnitaryInvFun n (g : ℝ × EuclideanSpace ℝ (Fin n) → ℂ) (y, x)‖ ^ 2) y := by
    intro x y; by_cases hy : 0 < y
    · simp [hyperbolicHalfPlane, hy, ENNReal.toReal_ofReal (zpow_nonneg hy.le _), mul_comm]
    · simp [hyperbolicHalfPlane, hy]
  have hpt_exp (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
      Real.exp t * ((Real.exp t) ^ (-(n + 1 : ℤ)) *
        ‖hyperbolicUnitaryInvFun n (g : ℝ × EuclideanSpace ℝ (Fin n) → ℂ) (Real.exp t, x)‖ ^ 2) =
      ‖(g : ℝ × EuclideanSpace ℝ (Fin n) → ℂ) (t, x)‖ ^ 2 := by
    have h := norm_hyperbolicUnitaryFun_sq n
      (hyperbolicUnitaryInvFun n (g : ℝ × EuclideanSpace ℝ (Fin n) → ℂ)) t x
    rw [hyperbolicUnitaryFun_invFun] at h; exact h.symm
  have hint_prod : Integrable
      ((hyperbolicHalfPlane n).indicator fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        ‖hyperbolicUnitaryInvFun n (g : ℝ × EuclideanSpace ℝ (Fin n) → ℂ) p‖ ^ 2 *
          (ENNReal.ofReal (p.1 ^ (-(n + 1 : ℤ)))).toReal)
      ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin n)))) := by
    rw [integrable_prod_iff' (hvol ▸ (aestronglyMeasurable_indicator_iff hmeas_hp).mpr
      (((hsm.mono_ac hac_rev).norm.pow 2).mul
        (measurable_hyperbolicDensity n).ennreal_toReal.aestronglyMeasurable))]
    refine ⟨?_, ?_⟩
    · filter_upwards [hg_sq.prod_left_ae] with x hx
      simp_rw [h_ind_eq x]
      rw [integrable_indicator_iff (measurableSet_Ioi (a := (0 : ℝ))),
        ← MeasureTheory.integrable_comp_exp]
      exact hx.congr (.of_forall fun t ↦ by simpa [smul_eq_mul] using (hpt_exp x t).symm)
    · have hnorm_x : (fun x ↦ ∫ y : ℝ,
          ‖(hyperbolicHalfPlane n).indicator (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
            ‖hyperbolicUnitaryInvFun n (g : ℝ × EuclideanSpace ℝ (Fin n) → ℂ) p‖ ^ 2 *
              (ENNReal.ofReal (p.1 ^ (-(n + 1 : ℤ)))).toReal) (y, x)‖) =
          fun x ↦ ∫ t : ℝ, ‖(g : ℝ × EuclideanSpace ℝ (Fin n) → ℂ) (t, x)‖ ^ 2 := by
        ext x; simp_rw [h_ind_eq x]
        have hnn : (fun y : ℝ ↦
            ‖(Ioi (0 : ℝ)).indicator (fun y : ℝ ↦ y ^ (-(n + 1 : ℤ)) *
              ‖hyperbolicUnitaryInvFun n (g : ℝ × EuclideanSpace ℝ (Fin n) → ℂ) (y, x)‖ ^ 2) y‖) =
            (Ioi (0 : ℝ)).indicator (fun y : ℝ ↦ y ^ (-(n + 1 : ℤ)) *
              ‖hyperbolicUnitaryInvFun n (g : ℝ × EuclideanSpace ℝ (Fin n) → ℂ) (y, x)‖ ^ 2) := by
          ext y; by_cases hy : 0 < y
          · simp [hy, Real.norm_of_nonneg (mul_nonneg (zpow_nonneg hy.le _) (sq_nonneg _))]
          · simp [hy]
        rw [hnn, integral_indicator (measurableSet_Ioi (a := (0 : ℝ))),
          ← MeasureTheory.integral_comp_exp]
        exact integral_congr_ae (.of_forall fun t ↦ by simpa [smul_eq_mul] using hpt_exp x t)
      rw [hnorm_x]; exact hg_sq.integral_prod_right
  rwa [← Measure.volume_eq_prod] at hint_prod

/-- Unitary coordinate change `U : L²(ℍⁿ⁺¹, y^{-(n+1)} dy dx) ≃ₗᵢ[ℂ] L²(ℝⁿ⁺¹, dt dx)` induced by
`(Uf)(t, x) = e^{-(n/2)t} f(eᵗ, x)`. -/
def hyperbolicUnitaryₗᵢ (n : ℕ) :
    Lp ℂ 2 (hyperbolicHalfPlaneMeasure n) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (ℝ × EuclideanSpace ℝ (Fin n))) where
  toLinearEquiv :=
    { toFun f := (memLp_hyperbolicUnitaryFun n f).1.toLp
        (hyperbolicUnitaryFun n (f : ℝ × EuclideanSpace ℝ (Fin n) → ℂ))
      map_add' f₁ f₂ := by
        refine Lp.ext ?_
        filter_upwards [(memLp_hyperbolicUnitaryFun n (f₁ + f₂)).1.coeFn_toLp,
          Lp.coeFn_add ((memLp_hyperbolicUnitaryFun n f₁).1.toLp _)
            ((memLp_hyperbolicUnitaryFun n f₂).1.toLp _),
          (memLp_hyperbolicUnitaryFun n f₁).1.coeFn_toLp,
          (memLp_hyperbolicUnitaryFun n f₂).1.coeFn_toLp,
          (quasiMeasurePreserving_expProd_hyperbolic n).ae (Lp.coeFn_add f₁ f₂)]
          with q h12 hadd h1 h2 hfa
        rw [h12, hadd, Pi.add_apply, h1, h2]
        simp only [hyperbolicUnitaryFun] at hfa ⊢; rw [hfa, Pi.add_apply, mul_add]
      map_smul' c f := by
        refine Lp.ext ?_
        filter_upwards [(memLp_hyperbolicUnitaryFun n (c • f)).1.coeFn_toLp,
          Lp.coeFn_smul c ((memLp_hyperbolicUnitaryFun n f).1.toLp _),
          (memLp_hyperbolicUnitaryFun n f).1.coeFn_toLp,
          (quasiMeasurePreserving_expProd_hyperbolic n).ae (Lp.coeFn_smul c f)]
          with q hcf hsmul hf hfs
        rw [hcf, RingHom.id_apply, hsmul, Pi.smul_apply, hf]
        simp only [hyperbolicUnitaryFun] at hfs ⊢; rw [hfs, Pi.smul_apply, smul_eq_mul]; ring
      invFun g := (memLp_hyperbolicUnitaryInvFun n g).toLp
        (hyperbolicUnitaryInvFun n (g : ℝ × EuclideanSpace ℝ (Fin n) → ℂ))
      left_inv f := by
        refine Lp.ext ?_
        filter_upwards [(memLp_hyperbolicUnitaryInvFun n _).coeFn_toLp,
          (quasiMeasurePreserving_logProd_hyperbolic n).ae
            ((memLp_hyperbolicUnitaryFun n f).1.coeFn_toLp),
          ae_restrict_mem (measurableSet_hyperbolicHalfPlane n)] with p hinv hfun hp
        rw [hinv]; simp only [hyperbolicUnitaryInvFun] at hfun ⊢
        rw [hfun, ← hyperbolicUnitaryInvFun]; exact hyperbolicUnitaryInvFun_fun n _ hp
      right_inv g := by
        refine Lp.ext ?_
        filter_upwards [(memLp_hyperbolicUnitaryFun n _).1.coeFn_toLp,
          (quasiMeasurePreserving_expProd_hyperbolic n).ae
            ((memLp_hyperbolicUnitaryInvFun n g).coeFn_toLp)] with q hfun hinv
        rw [hfun]; simp only [hyperbolicUnitaryFun] at hinv ⊢
        rw [hinv, ← hyperbolicUnitaryFun]; exact hyperbolicUnitaryFun_invFun n _ q }
  norm_map' f := by
    dsimp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    have hsq : ‖(memLp_hyperbolicUnitaryFun n f).1.toLp
        (hyperbolicUnitaryFun n (f : ℝ × EuclideanSpace ℝ (Fin n) → ℂ))‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [Lp.norm_toLp, l2_norm_sq_eq_integral_general,
        ← eLpNorm_congr_ae (memLp_hyperbolicUnitaryFun n f).1.coeFn_toLp,
        ← Lp.norm_def, l2_norm_sq_eq_integral_general,
        integral_congr_ae ((memLp_hyperbolicUnitaryFun n f).1.coeFn_toLp.mono fun q hq ↦ by
          rw [hq])]
      exact (memLp_hyperbolicUnitaryFun n f).2
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Pointwise differential conjugation of the hyperbolic Laplace–Beltrami operator
`-y^{n+1} ∂_y(y^{1-n} ∂_y f) - y² Δ_x f` under `U : f(y, x) ↦ e^{-(n/2)t} f(eᵗ, x)`. -/
theorem hyperbolicLaplaceBeltrami_conj {n : ℕ}
    {f : ℝ × EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : ContDiffOn ℝ 2 f (hyperbolicHalfPlane n))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (Real.exp (-((n : ℝ) / 2) * t) : ℂ) *
      (-((Real.exp t : ℂ) ^ (n + 1)) *
          deriv (fun y : ℝ ↦ ((y ^ (1 - (n : ℝ)) : ℝ) : ℂ) *
            deriv (fun s : ℝ ↦ f (s, x)) y) (Real.exp t) -
        ((Real.exp t : ℂ) ^ 2) *
          ∑ j : Fin n, partialCoordComplex
            (partialCoordComplex (fun w ↦ f (Real.exp t, w)) j) j x) =
      -deriv (deriv (fun s : ℝ ↦ hyperbolicUnitaryFun n f (s, x))) t -
        ((Real.exp t : ℂ) ^ 2) *
          ∑ j : Fin n, partialCoordComplex
            (partialCoordComplex (fun w ↦ hyperbolicUnitaryFun n f (t, w)) j) j x +
        (((n : ℝ) ^ 2 / 4 : ℝ) : ℂ) * hyperbolicUnitaryFun n f (t, x) := by
  have hopen_hp : IsOpen (hyperbolicHalfPlane n) := isOpen_lt continuous_const continuous_fst
  let g : ℝ → ℂ := fun y ↦ f (y, x)
  let c : ℝ := -((n : ℝ) / 2)
  have hg_at : ∀ y : ℝ, 0 < y → ContDiffAt ℝ 2 g y := fun y hy ↦
    (hf.contDiffAt (hopen_hp.mem_nhds hy)).comp y (contDiffAt_id.prodMk contDiffAt_const)
  have hg_diff1 : ∀ y : ℝ, 0 < y → DifferentiableAt ℝ g y :=
    fun y hy ↦ (hg_at y hy).differentiableAt two_ne_zero
  have hdg_diff : ∀ y : ℝ, 0 < y → DifferentiableAt ℝ (deriv g) y := fun y hy ↦ by
    have h1 := ((hg_at y hy).fderiv_right (le_refl (1 + 1 : WithTop ℕ∞))).clm_apply
      (contDiffAt_const (c := (1 : ℝ)))
    rw [show (fun z : ℝ ↦ fderiv ℝ g z 1) = deriv g from funext fun _ ↦ fderiv_apply_one_eq_deriv]
      at h1
    exact h1.differentiableAt one_ne_zero
  have hcomp_exp : ∀ {h : ℝ → ℂ} (s : ℝ), DifferentiableAt ℝ h (Real.exp s) →
      HasDerivAt (fun r : ℝ ↦ h (Real.exp r)) ((Real.exp s : ℂ) * deriv h (Real.exp s)) s :=
    fun s hd ↦ (hd.hasDerivAt.scomp s (Real.hasDerivAt_exp s)).congr_deriv
      (by rw [Complex.real_smul, mul_comm])
  have h_exp_c : ∀ s : ℝ,
      HasDerivAt (fun r : ℝ ↦ (Real.exp (c * r) : ℂ)) ((c * Real.exp (c * s) : ℝ) : ℂ) s :=
    fun s ↦ (((hasDerivAt_id s).const_mul c).exp.congr_deriv (by simp [mul_comm])).ofReal_comp
  have h_radial_lhs :
      deriv (fun y : ℝ ↦ ((y ^ (1 - (n : ℝ)) : ℝ) : ℂ) * deriv g y) (Real.exp t) =
        (((1 - (n : ℝ)) * (Real.exp t) ^ (-(n : ℝ)) : ℝ) : ℂ) * deriv g (Real.exp t) +
          (((Real.exp t) ^ (1 - (n : ℝ)) : ℝ) : ℂ) * deriv (deriv g) (Real.exp t) := by
    have hpow : HasDerivAt (fun y : ℝ ↦ ((y ^ (1 - (n : ℝ)) : ℝ) : ℂ))
        (((1 - (n : ℝ)) * (Real.exp t) ^ (1 - (n : ℝ) - 1) : ℝ) : ℂ) (Real.exp t) :=
      (Real.hasDerivAt_rpow_const (Or.inl (Real.exp_pos t).ne')).ofReal_comp
    rw [(hpow.fun_mul (hdg_diff (Real.exp t) (Real.exp_pos t)).hasDerivAt).deriv,
      show (1 : ℝ) - (n : ℝ) - 1 = -(n : ℝ) by ring]
  have h_u_deriv1 : ∀ s : ℝ,
      deriv (fun r : ℝ ↦ hyperbolicUnitaryFun n f (r, x)) s =
        (Real.exp (c * s) : ℂ) *
          ((c : ℂ) * g (Real.exp s) + (Real.exp s : ℂ) * deriv g (Real.exp s)) := fun s ↦ by
    change deriv (fun r : ℝ ↦ (Real.exp (c * r) : ℂ) * g (Real.exp r)) s = _
    rw [((h_exp_c s).fun_mul (hcomp_exp s (hg_diff1 (Real.exp s) (Real.exp_pos s)))).deriv,
      Complex.ofReal_mul c]; ring
  have h_u_deriv2 :
      deriv (deriv (fun s : ℝ ↦ hyperbolicUnitaryFun n f (s, x))) t =
        (Real.exp (c * t) : ℂ) *
          (((c ^ 2 : ℝ) : ℂ) * g (Real.exp t) +
            ((1 - (n : ℝ)) * Real.exp t : ℂ) * deriv g (Real.exp t) +
            ((Real.exp t : ℂ) ^ 2) * deriv (deriv g) (Real.exp t)) := by
    rw [funext h_u_deriv1]
    have h2a := (hcomp_exp t (hg_diff1 (Real.exp t) (Real.exp_pos t))).const_mul (c : ℂ)
    have h2b := ((Real.hasDerivAt_exp t).ofReal_comp).fun_mul
      (hcomp_exp t (hdg_diff (Real.exp t) (Real.exp_pos t)))
    rw [((h_exp_c t).fun_mul (h2a.fun_add h2b)).deriv, Complex.ofReal_mul c, Complex.ofReal_pow]
    dsimp only [c]; push_cast; ring
  have h_ang : ∀ j : Fin n,
      partialCoordComplex (partialCoordComplex (fun w ↦ hyperbolicUnitaryFun n f (t, w)) j) j x =
        (Real.exp (c * t) : ℂ) *
          partialCoordComplex (partialCoordComplex (fun w ↦ f (Real.exp t, w)) j) j x := by
    intro j
    have hslice_c2 : ContDiff ℝ 2 (fun w : EuclideanSpace ℝ (Fin n) ↦ f (Real.exp t, w)) :=
      hf.comp_contDiff (contDiff_const.prodMk contDiff_id) fun _ ↦ Real.exp_pos t
    have h1_eq : partialCoordComplex (fun w ↦ hyperbolicUnitaryFun n f (t, w)) j =
        fun w ↦ (Real.exp (c * t) : ℂ) * partialCoordComplex (fun z ↦ f (Real.exp t, z)) j w := by
      ext w; rw [partialCoordComplex_def]; simp only [hyperbolicUnitaryFun, c]
      rw [fderiv_const_mul ((hslice_c2.differentiable two_ne_zero).differentiableAt)]; rfl
    have hd2 : DifferentiableAt ℝ (partialCoordComplex (fun z ↦ f (Real.exp t, z)) j) x :=
      (((hslice_c2.fderiv_right le_rfl).clm_apply contDiff_const).differentiable
        one_ne_zero).differentiableAt
    rw [h1_eq, partialCoordComplex_def, fderiv_const_mul hd2]; rfl
  simp_rw [h_ang, ← Finset.mul_sum]; rw [h_radial_lhs, h_u_deriv2]
  have hpow1 : ((Real.exp t : ℂ) ^ (n + 1)) *
      (((1 - (n : ℝ)) * (Real.exp t) ^ (-(n : ℝ)) : ℝ) : ℂ) =
      ((1 - (n : ℝ)) * Real.exp t : ℂ) := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Real.rpow_natCast (Real.exp t) (n + 1),
      mul_left_comm, ← Real.rpow_add (Real.exp_pos t),
      show ((n + 1 : ℕ) : ℝ) + -(n : ℝ) = 1 by push_cast; ring, Real.rpow_one]
    push_cast; ring
  have hpow2 : ((Real.exp t : ℂ) ^ (n + 1)) *
      (((Real.exp t) ^ (1 - (n : ℝ)) : ℝ) : ℂ) = (Real.exp t : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Real.rpow_natCast (Real.exp t) (n + 1),
      ← Real.rpow_add (Real.exp_pos t),
      show ((n + 1 : ℕ) : ℝ) + (1 - (n : ℝ)) = (2 : ℕ) by push_cast; ring,
      Real.rpow_natCast, Complex.ofReal_pow]
  have hc2 : ((c ^ 2 : ℝ) : ℂ) = (((n : ℝ) ^ 2 / 4 : ℝ) : ℂ) := by congr 1; dsimp [c]; ring
  rw [hc2, show -((Real.exp t : ℂ) ^ (n + 1)) *
      ((((1 - (n : ℝ)) * (Real.exp t) ^ (-(n : ℝ)) : ℝ) : ℂ) * deriv g (Real.exp t) +
        (((Real.exp t) ^ (1 - (n : ℝ)) : ℝ) : ℂ) * deriv (deriv g) (Real.exp t)) =
      -(((1 - (n : ℝ)) * Real.exp t : ℂ) * deriv g (Real.exp t) +
        ((Real.exp t : ℂ) ^ 2) * deriv (deriv g) (Real.exp t)) by
      calc _ = -((((Real.exp t : ℂ) ^ (n + 1)) *
              (((1 - (n : ℝ)) * (Real.exp t) ^ (-(n : ℝ)) : ℝ) : ℂ)) * deriv g (Real.exp t) +
            (((Real.exp t : ℂ) ^ (n + 1)) *
              (((Real.exp t) ^ (1 - (n : ℝ)) : ℝ) : ℂ)) * deriv (deriv g) (Real.exp t)) := by ring
        _ = _ := by rw [hpow1, hpow2]]
  simp only [hyperbolicUnitaryFun, g, c]; ring

end HyperbolicHalfPlane

/-! ### Hyperbolic Operator `H = -∂_{x₁}² - e^{2x₁} Δ_{\tilde{x}}` and Window Moments -/

section HyperbolicOperatorAndMoments

/-- Diagonal diffusion matrix `diag(1, e^{2x₀}, ..., e^{2x₀})` of
`H = -∂_{x₁}² - e^{2x₁} Δ_{\tilde{x}}` on `ℝⁿ⁺¹`. -/
@[expose] def hyperbolicCoeff (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.diagonal fun j : Fin (n + 1) ↦ if j = 0 then 1 else Real.exp (2 * x 0)

/-- Definitional unfolding of `hyperbolicCoeff`. -/
theorem hyperbolicCoeff_def (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    hyperbolicCoeff n x =
      Matrix.diagonal fun j : Fin (n + 1) ↦ if j = 0 then 1 else Real.exp (2 * x 0) := by
  rfl

/-- Uniform ellipticity of `hyperbolicCoeff n` on any bounded set `Ω ⊆ ℝⁿ⁺¹`. -/
lemma uniformlyEllipticOn_hyperbolicCoeff {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ_bdd : IsBounded Ω) :
    ∃ lam Lam : ℝ, TauCeti.PDE.UniformlyEllipticOn Ω (hyperbolicCoeff n) lam Lam := by
  obtain ⟨ρ, hρ⟩ := hΩ_bdd.subset_ball (0 : EuclideanSpace ℝ (Fin (n + 1)))
  let R : ℝ := max ρ 1
  let lam : ℝ := min 1 (Real.exp (-2 * R))
  let Lam : ℝ := max 1 (Real.exp (2 * R))
  have hlam_pos : 0 < lam := lt_min zero_lt_one (Real.exp_pos _)
  have hLam_pos : 0 < Lam := hlam_pos.trans_le ((min_le_left _ _).trans (le_max_left _ _))
  have hdiag : ∀ x ∈ Ω, ∀ j : Fin (n + 1),
      lam ≤ (if j = 0 then 1 else Real.exp (2 * x 0)) ∧
      (if j = 0 then 1 else Real.exp (2 * x 0)) ≤ Lam := by
    intro x hx j
    have hx_norm : ‖x‖ ≤ R :=
      (by simpa [Metric.mem_ball, dist_zero_right] using hρ hx : ‖x‖ < ρ).le.trans (le_max_left ρ 1)
    have hx0 : -R ≤ x 0 ∧ x 0 ≤ R :=
      abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x 0).trans hx_norm)
    split_ifs
    · exact ⟨min_le_left _ _, le_max_left _ _⟩
    · exact ⟨(min_le_right 1 _).trans (Real.exp_le_exp.mpr (by linarith)),
        (Real.exp_le_exp.mpr (by linarith)).trans (le_max_right 1 _)⟩
  refine ⟨lam, Lam, TauCeti.PDE.UniformlyEllipticOn.of_bounds hlam_pos
    ((min_le_left _ _).trans (le_max_left _ _)) ?_ ?_⟩
  · intro x hx ξ
    simp only [Matrix.toQuadraticForm'_apply, hyperbolicCoeff, dotProduct, Matrix.mulVec_diagonal]
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ by nlinarith [(hdiag x hx j).1, sq_nonneg (ξ j)]
  · intro x hx η ξ
    simp only [hyperbolicCoeff, dotProduct, Matrix.mulVec_diagonal]
    let η' : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 fun j ↦ |η j|
    let ξ' : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 fun j ↦ |ξ j|
    have hcs : ∑ j : Fin (n + 1), |η j| * |ξ j| ≤ ‖η‖ * ‖ξ‖ := by
      have hinner : ⟪η', ξ'⟫_ℝ = ∑ j : Fin (n + 1), |η j| * |ξ j| := by
        simp [η', ξ', PiLp.inner_apply, mul_comm]
      have hn1 : ‖η'‖ = ‖η‖ := by simp [η', EuclideanSpace.norm_eq]
      have hn2 : ‖ξ'‖ = ‖ξ‖ := by simp [ξ', EuclideanSpace.norm_eq]
      rw [← hinner, ← hn1, ← hn2]; exact real_inner_le_norm η' ξ'
    calc |∑ j : Fin (n + 1), η j * ((if j = 0 then 1 else Real.exp (2 * x 0)) * ξ j)|
        ≤ ∑ j : Fin (n + 1), |η j * ((if j = 0 then 1 else Real.exp (2 * x 0)) * ξ j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin (n + 1), Lam * (|η j| * |ξ j|) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_mul, abs_of_pos (hlam_pos.trans_le (hdiag x hx j).1)]
          nlinarith [(hdiag x hx j).2, mul_nonneg (abs_nonneg (η j)) (abs_nonneg (ξ j))]
      _ = Lam * ∑ j : Fin (n + 1), |η j| * |ξ j| := (Finset.mul_sum _ _ _).symm
      _ ≤ Lam * (‖η‖ * ‖ξ‖) := mul_le_mul_of_nonneg_left hcs hLam_pos.le
      _ = Lam * ‖η‖ * ‖ξ‖ := (mul_assoc _ _ _).symm

/-- Measurability of the matrix-valued coefficient field `hyperbolicCoeff n`. -/
lemma aestronglyMeasurable_hyperbolicCoeff (n : ℕ)
    (μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))) :
    AEStronglyMeasurable (hyperbolicCoeff n) μ := by
  let _ : PseudoMetrizableSpace (Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :=
    (inferInstance : PseudoMetrizableSpace (Fin (n + 1) → Fin (n + 1) → ℝ))
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
      (hyperbolicCoeff n x : Fin (n + 1) → Fin (n + 1) → ℝ)) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    by_cases hij : i = j
    · subst hij; by_cases hi0 : i = 0
      · simp only [hyperbolicCoeff, Matrix.diagonal_apply_eq, hi0, ↓reduceIte]
        exact continuous_const
      · simp only [hyperbolicCoeff, Matrix.diagonal_apply_eq, hi0, ↓reduceIte]; fun_prop
    · simp only [hyperbolicCoeff, Matrix.diagonal_apply_ne _ hij]; exact continuous_const
  exact hcont.aestronglyMeasurable

/-- Existence of `DirichletEigenData` for `H = -∂_{x₁}² - e^{2x₁} Δ_{\tilde{x}}` on any nonempty
bounded open set `Ω ⊆ ℝⁿ⁺¹`. -/
theorem exists_dirichletEigenData_hyperbolic {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hOmega_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hOmega_ne : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty) :
    Nonempty (DirichletEigenData Ω (hyperbolicCoeff n)) := by
  obtain ⟨_, _, hellip⟩ := uniformlyEllipticOn_hyperbolicCoeff (n := n) hOmega_bdd
  exact exists_dirichletEigenData hOmega_bdd hOmega_ne hellip
    (aestronglyMeasurable_hyperbolicCoeff n _) (.of_forall fun _ ↦ Matrix.isSymm_diagonal _)

/-- Principal phase-space symbol `ξ₀² + e^{2y₀} |ξ̃|²` of the hyperbolic operator `H`. -/
def hyperbolicPhaseSymbol (n : ℕ) (ξ y : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  (ξ 0) ^ 2 + Real.exp (2 * y 0) * ∑ j : Fin n, (ξ j.succ) ^ 2

/-- Definitional unfolding of `hyperbolicPhaseSymbol`. -/
theorem hyperbolicPhaseSymbol_def (n : ℕ) (ξ y : EuclideanSpace ℝ (Fin (n + 1))) :
    hyperbolicPhaseSymbol n ξ y =
      (ξ 0) ^ 2 + Real.exp (2 * y 0) * ∑ j : Fin n, (ξ j.succ) ^ 2 := by
  rfl

/-- Classical Weyl phase-space integral
`∫_{ℝⁿ⁺¹ × Ω} (1 - ξ₀² - e^{2y₀} |ξ̃|²)_+ (2π)^{-(n+1)} dξ dy`. -/
def weylIntegralHyperbolic (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) : ℝ :=
  ∫ p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)),
    max (1 - hyperbolicPhaseSymbol n p.1 p.2) 0
      ∂((freqMeasure (n + 1)).prod (volume.restrict Ω))

/-- Definitional unfolding of `weylIntegralHyperbolic`. -/
theorem weylIntegralHyperbolic_def (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    weylIntegralHyperbolic n Ω =
      ∫ p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)),
        max (1 - hyperbolicPhaseSymbol n p.1 p.2) 0
          ∂((freqMeasure (n + 1)).prod (volume.restrict Ω)) := by
  rfl

/-- Window moment `c₁(g) = ∫_{ℝⁿ⁺¹} (∂_{z₀} g(z))² dz`. -/
@[expose] def windowMomentC1 {n : ℕ} (g : CoherentWindow (n + 1)) : ℝ :=
  ∫ z, (partialCoord g 0 z) ^ 2

/-- Definitional unfolding of `windowMomentC1`. -/
theorem windowMomentC1_def {n : ℕ} (g : CoherentWindow (n + 1)) :
    windowMomentC1 g = ∫ z, (partialCoord g 0 z) ^ 2 := by
  rfl

/-- Window moment `c₂(g) = ∑_{j=1}^n ∫_{ℝⁿ⁺¹} e^{2z₀} (∂_{z_j} g(z))² dz`. -/
@[expose] def windowMomentC2 {n : ℕ} (g : CoherentWindow (n + 1)) : ℝ :=
  ∑ j : Fin n, ∫ z, Real.exp (2 * z 0) * (partialCoord g j.succ z) ^ 2

/-- Definitional unfolding of `windowMomentC2`. -/
theorem windowMomentC2_def {n : ℕ} (g : CoherentWindow (n + 1)) :
    windowMomentC2 g = ∑ j : Fin n, ∫ z, Real.exp (2 * z 0) * (partialCoord g j.succ z) ^ 2 := by
  rfl

/-- Window moment `c₃(g) = ∫_{ℝⁿ⁺¹} e^{2z₀} g(z)² dz`. -/
@[expose] def windowMomentC3 {n : ℕ} (g : CoherentWindow (n + 1)) : ℝ :=
  ∫ z, Real.exp (2 * z 0) * g z ^ 2

/-- Definitional unfolding of `windowMomentC3`. -/
theorem windowMomentC3_def {n : ℕ} (g : CoherentWindow (n + 1)) :
    windowMomentC3 g = ∫ z, Real.exp (2 * z 0) * g z ^ 2 := by
  rfl

/-- Nonnegativity `0 ≤ windowMomentC1 g`. -/
lemma windowMomentC1_nonneg {n : ℕ} (g : CoherentWindow (n + 1)) : 0 ≤ windowMomentC1 g :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Nonnegativity `0 ≤ windowMomentC2 g`. -/
lemma windowMomentC2_nonneg {n : ℕ} (g : CoherentWindow (n + 1)) : 0 ≤ windowMomentC2 g :=
  Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)

/-- Strict positivity `0 < windowMomentC3 g` for every normalized coherent window `g`. -/
theorem windowMomentC3_pos {n : ℕ} (g : CoherentWindow (n + 1)) : 0 < windowMomentC3 g := by
  have hsupp : HasCompactSupport (fun z ↦ Real.exp (2 * z 0) * g z ^ 2) :=
    (g.compactSupport.comp_left (g := fun t : ℝ ↦ t ^ 2) (by norm_num)).mul_left
  have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦
      Real.exp (2 * z 0) * g z ^ 2) := by fun_prop
  rw [windowMomentC3, integral_pos_iff_support_of_nonneg
    (fun z ↦ mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))
    (hcont.integrable_of_hasCompactSupport hsupp)]
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, g z₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 := g.l2_norm_sq; simp [hall] at h0
  exact (isOpen_ne_fun hcont continuous_const).measure_pos volume
    ⟨z₀, mul_ne_zero (Real.exp_pos _).ne' (pow_ne_zero 2 hz₀)⟩

/-- Scaling identity `c₃(g^ε) = ∫ e^{2ε w₀} g(w)² dw` for dilated windows. -/
lemma windowMomentC3_dilate_eq {n : ℕ} (g : CoherentWindow (n + 1))
    {ε : ℝ} (hε : 0 < ε) :
    windowMomentC3 (g.dilate hε) = ∫ w, Real.exp (2 * ε * w 0) * g w ^ 2 := by
  dsimp only [windowMomentC3]
  simp_rw [CoherentWindow.dilate_apply]
  have hsub : (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦
      Real.exp (2 * z 0) * (ε ^ (-((n + 1 : ℕ) : ℝ) / 2) * g (ε⁻¹ • z)) ^ 2) =
      fun z ↦ ε ^ (-((n + 1 : ℕ) : ℝ)) * (Real.exp (2 * ε * (ε⁻¹ • z) 0) * g (ε⁻¹ • z) ^ 2) := by
    ext z
    rw [mul_pow, ← Real.rpow_natCast (ε ^ (-((n + 1 : ℕ) : ℝ) / 2)) 2, ← Real.rpow_mul hε.le]
    have hexp1 : (-((n + 1 : ℕ) : ℝ) / 2) * (2 : ℕ) = -((n + 1 : ℕ) : ℝ) := by push_cast; ring
    have hexp2 : 2 * ε * (ε⁻¹ • z) 0 = 2 * z 0 := by
      simp only [PiLp.smul_apply, smul_eq_mul]; field_simp [hε.ne']
    rw [hexp1, hexp2]; ring
  rw [hsub, integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg volume
      (fun w : EuclideanSpace ℝ (Fin (n + 1)) ↦ Real.exp (2 * ε * w 0) * g w ^ 2) hε.le,
    finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul, ← mul_assoc,
    ← Real.rpow_natCast ε (n + 1), ← Real.rpow_add hε, neg_add_cancel, Real.rpow_zero, one_mul]

/-- Convergence `c₃(g^ε) → 1` as `ε → 0⁺`. -/
lemma tendsto_windowMomentC3_dilate {n : ℕ} (g : CoherentWindow (n + 1)) :
    Tendsto (fun ε : ℝ ↦ if hε : 0 < ε then windowMomentC3 (g.dilate hε) else 1)
      (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
  obtain ⟨R, hR⟩ := g.compactSupport.isBounded.subset_closedBall
    (0 : EuclideanSpace ℝ (Fin (n + 1)))
  let R₀ : ℝ := max R 0
  have hlim : Tendsto (fun ε : ℝ ↦ ∫ w : EuclideanSpace ℝ (Fin (n + 1)),
      Real.exp (2 * ε * w 0) * g w ^ 2) (nhdsWithin 0 (Ioi 0)) (nhds (∫ w, g w ^ 2)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun w : EuclideanSpace ℝ (Fin (n + 1)) ↦ Real.exp (2 * R₀) * g w ^ 2)
      (.of_forall fun ε ↦ by fun_prop) ?_ (g.integrable_sq.const_mul _) ?_
    · filter_upwards [inter_mem_nhdsWithin (Ioi 0) (Iio_mem_nhds zero_lt_one)] with
        ε ⟨(hε_pos : 0 < ε), (hε_lt : ε < 1)⟩
      refine .of_forall fun w ↦ ?_
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))]
      by_cases hw : w ∈ tsupport g
      · have hwR : ‖w‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hw
        have hw0 : w 0 ≤ R₀ := (le_abs_self _).trans
          ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 0).trans (hwR.trans (le_max_left R 0)))
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
        by_cases hw0_nn : 0 ≤ w 0 <;> nlinarith [le_max_right R 0]
      · simp [image_eq_zero_of_notMem_tsupport hw]
    · refine .of_forall fun w ↦ ?_
      have hc : Continuous (fun ε : ℝ ↦ Real.exp (2 * ε * w 0) * g w ^ 2) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [g.l2_norm_sq] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  simp [hε, windowMomentC3_dilate_eq g hε]

/-- Product-measure integrability of the truncated hyperbolic phase-space symbol on bounded sets
`S ⊆ ℝⁿ⁺¹`. -/
lemma integrable_max_hyperbolicPhaseSymbol {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hS_bdd : IsBounded S)
    {c₃ C₀ : ℝ} (hc₃ : 0 < c₃) :
    Integrable (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
      max (1 - (p.1 0) ^ 2 - c₃ * Real.exp (2 * p.2 0) * ∑ j : Fin n, (p.1 j.succ) ^ 2 + C₀) 0)
      ((freqMeasure (n + 1)).prod (volume.restrict S)) := by
  have : SFinite (freqMeasure (n + 1)) := by rw [freqMeasure_def]; infer_instance
  obtain ⟨ρ, hρ⟩ := hS_bdd.subset_ball (0 : EuclideanSpace ℝ (Fin (n + 1)))
  let R_y : ℝ := max ρ 0
  let m : ℝ := min 1 (c₃ * Real.exp (-2 * R_y))
  have hm_pos : 0 < m := lt_min zero_lt_one (mul_pos hc₃ (Real.exp_pos _))
  let B_val : ℝ := max (1 + C₀) 0
  let R_ξ : ℝ := Real.sqrt (B_val / m) + 1
  let K : Set (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :=
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R_ξ ×ˢ closure S
  have hK_fin : ((freqMeasure (n + 1)).prod (volume.restrict S)) K ≠ ⊤ := by
    have hprod_le : ((freqMeasure (n + 1)).prod (volume.restrict S)) K ≤
        freqMeasure (n + 1) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R_ξ) *
          volume (closure S) := by
      rw [Measure.prod_prod]
      exact mul_le_mul_of_nonneg_left (Measure.restrict_apply_le _ _) bot_le
    have h1 : freqMeasure (n + 1)
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R_ξ) < ⊤ := by
      rw [freqMeasure_def, smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (isCompact_closedBall _ R_ξ).measure_lt_top
    exact (hprod_le.trans_lt (ENNReal.mul_lt_top h1 hS_bdd.isCompact_closure.measure_lt_top)).ne
  have hae_cl : ∀ᵐ p ∂((freqMeasure (n + 1)).prod (volume.restrict S)), p.2 ∈ closure S := by
    rw [ae_iff]
    refine measure_mono_null (t := univ ×ˢ (closure S)ᶜ) (fun p hp ↦ ⟨mem_univ p.1, hp⟩) ?_
    rw [Measure.prod_prod, Measure.restrict_apply isClosed_closure.measurableSet.compl,
      (Set.disjoint_compl_left_iff_subset.mpr subset_closure).inter_eq, measure_empty, mul_zero]
  refine Integrable.mono' (g := K.indicator fun _ ↦ B_val)
    ((integrableOn_const (hs := hK_fin)).integrable_indicator
      ((isCompact_closedBall _ R_ξ).prod hS_bdd.isCompact_closure).measurableSet)
    (by fun_prop) ?_
  filter_upwards [hae_cl] with p hp_cl
  rw [Real.norm_of_nonneg (le_max_right _ _)]
  have hsub_cl : closure S ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R_y :=
    Metric.isClosed_closedBall.closure_subset_iff.mpr fun y hy ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (by simpa [Metric.mem_ball, dist_zero_right] using hρ hy : ‖y‖ < ρ).le.trans
        (le_max_left ρ 0)
  have hy_ball : p.2 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R_y := hsub_cl hp_cl
  have hy0_lo : -R_y ≤ p.2 0 := (abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2 0).trans
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hy_ball))).1
  have hquad_lo : m * ‖p.1‖ ^ 2 ≤
      (p.1 0) ^ 2 + c₃ * Real.exp (2 * p.2 0) * ∑ j : Fin n, (p.1 j.succ) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, mul_add]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_right
      ((min_le_right (1 : ℝ) _).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith)) hc₃.le)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    simpa using mul_le_mul_of_nonneg_right (min_le_left (1 : ℝ) _) (sq_nonneg (p.1 0))
  by_cases hξ : p.1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R_ξ
  · rw [Set.indicator_of_mem (s := K) ⟨hξ, hp_cl⟩]
    have hnn : 0 ≤ (p.1 0) ^ 2 + c₃ * Real.exp (2 * p.2 0) * ∑ j : Fin n, (p.1 j.succ) ^ 2 :=
      (mul_nonneg hm_pos.le (sq_nonneg _)).trans hquad_lo
    exact max_le (by linarith [le_max_left (1 + C₀) (0 : ℝ)]) (le_max_right _ _)
  · rw [Set.indicator_of_notMem (s := K) fun h ↦ hξ h.1]
    refine (max_eq_right ?_).le
    have hgt : R_ξ < ‖p.1‖ := by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hξ
    have hsq_gt : B_val / m < ‖p.1‖ ^ 2 := by
      have h1 : Real.sqrt (B_val / m) ^ 2 < ‖p.1‖ ^ 2 := by
        nlinarith [Real.sqrt_nonneg (B_val / m), show Real.sqrt (B_val / m) < ‖p.1‖ by
          dsimp [R_ξ] at hgt; linarith]
      rwa [Real.sq_sqrt (div_nonneg (le_max_right _ _) hm_pos.le)] at h1
    have hm_gt : B_val < m * ‖p.1‖ ^ 2 := by rw [mul_comm]; exact (div_lt_iff₀ hm_pos).mp hsq_gt
    linarith [le_max_left (1 + C₀) (0 : ℝ)]

/-- Frequency-rescaling identity `∫ F(ξ) dμ_freq(ξ) = λ^((n+1)/2) ∫ F(√λ η) dμ_freq(η)`. -/
lemma integral_freqMeasure_rescale {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
    ∫ ξ, F ξ ∂(freqMeasure (n + 1)) =
      lam ^ (((n + 1 : ℕ) : ℝ) / 2) *
        ∫ η, F (Real.sqrt lam • η) ∂(freqMeasure (n + 1)) := by
  rw [freqMeasure_def, integral_smul_measure, integral_smul_measure,
    Measure.integral_comp_smul_of_nonneg volume F (Real.sqrt lam),
    finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul, smul_eq_mul]
  · have hpow : (Real.sqrt lam) ^ (n + 1) = lam ^ (((n + 1 : ℕ) : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (lam ^ ((1 : ℝ) / 2)) (n + 1),
        ← Real.rpow_mul hlam.le]
      congr 1; ring
    rw [hpow]; simp only [smul_eq_mul]; field_simp [(Real.rpow_pos_of_pos hlam _).ne']
  · exact Real.sqrt_nonneg lam

end HyperbolicOperatorAndMoments


end Papers.arxiv_2406_16657
