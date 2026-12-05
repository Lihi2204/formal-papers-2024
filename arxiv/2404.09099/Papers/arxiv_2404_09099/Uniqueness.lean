module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuo Aoki, Vincent Giovangigli, François
   Golse, Shingo Kosuge, "The Physisorbate-Layer Problem Arising in Kinetic Theory of
   Gas-Surface Interaction", arXiv:2404.09099v1, https://arxiv.org/abs/2404.09099v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_09099.Attenuation

import all Papers.arxiv_2404_09099.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Uniqueness for the Physisorbate-Layer Half-Space Problem (Lemma 1)

This module proves Lemma 1 (`lem-unique`, Section 3.2 of Aoki, Giovangigli, Golse, and Kosuge,
arXiv:2404.09099): any solution `F(ζ, c_z)` of the half-space problem (HS-2) satisfying the
Maxwellian bound `|F(ζ, c_z)| ≤ C e^{-W(ζ)} 𝓜(c_z)` is unique.

The proof follows Section 3.2 in energy-characteristic coordinates without requiring pointwise
differentiability of the number density `n`:

1. Change-of-variables identities between `c_z` and energy `ε = c_z² / 2 + W(ζ)`.
2. Linearity of `IsSolutionHS3` and `IsSolutionHS2` under Maxwellian upper bounds.
3. Fubini-based quadratic energy-dissipation identities along forward and backward mild
   characteristics (`mild_sq_sub_eq_forward`, `mild_sq_sub_eq_backward`).
4. Global energy balance, variance-vanishing, constancy along incoming characteristics, and
   vanishing at infinity (`lem_unique_hs3_zero`, `lem_unique_hs3`, `lem_unique`).
-/

public section

namespace Papers.arxiv_2404_09099

open MeasureTheory Set Filter Topology Real

/-! ### Private utility helpers -/

private lemma toEnergyPlus_eq (P : Potential) (F : ℝ → ℝ → ℝ) (ζ ε : ℝ) :
    toEnergyPlus P F ζ ε = F ζ (Real.sqrt (2 * (ε - P.W ζ))) := rfl

private lemma toEnergyMinus_eq (P : Potential) (F : ℝ → ℝ → ℝ) (ζ ε : ℝ) :
    toEnergyMinus P F ζ ε = F ζ (-Real.sqrt (2 * (ε - P.W ζ))) := rfl

private lemma measurable_indicator_of_continuousOn_open {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {s : Set X} (hs : IsOpen s) {f : X → ℝ}
    (hf : ContinuousOn f s) : Measurable (s.indicator f) := by
  classical
  refine measurable_of_isOpen fun U hU => ?_
  rw [show (s.indicator f) ⁻¹' U = (s ∩ f ⁻¹' U) ∪ (if (0 : ℝ) ∈ U then sᶜ else ∅) by
    ext x; by_cases hx : x ∈ s <;> simp [Set.indicator, hx]]
  refine (hf.isOpen_inter_preimage hs hU).measurableSet.union ?_
  split_ifs <;> [exact hs.measurableSet.compl; exact MeasurableSet.empty]

private lemma integrable_maxwellian1D : Integrable maxwellian1D := by
  rw [show maxwellian1D = fun cz => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * cz ^ 2)
    by ext cz; rw [maxwellian1D_def]; ring_nf]
  exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _

/-! ### Change-of-variables helpers (`c_z` ↔ `ε`) -/

private lemma sqrt_two_sub_image_Ioi (w : ℝ) :
    (fun ε => Real.sqrt (2 * (ε - w))) '' Ioi w = Ioi (0 : ℝ) := by
  ext c; simp only [mem_image, mem_Ioi]
  exact ⟨fun ⟨ε, hε, h⟩ => h ▸ Real.sqrt_pos.mpr (by linarith),
    fun hc => ⟨c ^ 2 / 2 + w, by nlinarith, by
      rw [show 2 * (c ^ 2 / 2 + w - w) = c ^ 2 by ring, Real.sqrt_sq hc.le]⟩⟩

private lemma sqrt_two_sub_injOn (w : ℝ) : InjOn (fun ε => Real.sqrt (2 * (ε - w))) (Ioi w) := by
  intro ε₁ hε₁ ε₂ hε₂ heq
  have h1 : 0 ≤ 2 * (ε₁ - w) := by linarith [mem_Ioi.mp hε₁]
  have h2 : 0 ≤ 2 * (ε₂ - w) := by linarith [mem_Ioi.mp hε₂]
  dsimp at heq; have := congrArg (· ^ 2) heq; nlinarith [Real.sq_sqrt h1, Real.sq_sqrt h2]

private lemma hasDerivWithinAt_sqrt_two_sub (w : ℝ) {ε : ℝ} (hε : ε ∈ Ioi w) :
    HasDerivWithinAt (fun x => Real.sqrt (2 * (x - w))) (Real.sqrt (2 * (ε - w)))⁻¹ (Ioi w) ε := by
  have hpos : 0 < 2 * (ε - w) := by linarith [mem_Ioi.mp hε]
  have h2 : HasDerivWithinAt (fun x => Real.sqrt (2 * (x - w)))
      (2 / (2 * Real.sqrt (2 * (ε - w)))) (Ioi w) ε :=
    ((by simpa using ((hasDerivAt_id ε).sub_const w).const_mul 2 :
      HasDerivAt (fun x => 2 * (x - w)) 2 ε).sqrt hpos.ne').hasDerivWithinAt
  rwa [show 2 / (2 * Real.sqrt (2 * (ε - w))) = (Real.sqrt (2 * (ε - w)))⁻¹ by
    have hne : Real.sqrt (2 * (ε - w)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'; field_simp [hne]] at h2

private lemma integral_Ioi_eq_integral_energy (w : ℝ) (g : ℝ → ℝ) :
    ∫ cz in Ioi (0 : ℝ), g cz =
      ∫ ε in Ioi w, g (Real.sqrt (2 * (ε - w))) / Real.sqrt (2 * (ε - w)) := by
  rw [← sqrt_two_sub_image_Ioi w, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun _ hε => hasDerivWithinAt_sqrt_two_sub w hε) (sqrt_two_sub_injOn w) g]
  refine setIntegral_congr_fun measurableSet_Ioi fun ε hε => ?_
  rw [smul_eq_mul, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by linarith [mem_Ioi.mp hε]))),
    inv_mul_eq_div]

private lemma integrableOn_Ioi_iff_energy (w : ℝ) (g : ℝ → ℝ) :
    IntegrableOn g (Ioi (0 : ℝ)) ↔
      IntegrableOn (fun ε => g (Real.sqrt (2 * (ε - w))) / Real.sqrt (2 * (ε - w))) (Ioi w) := by
  rw [← sqrt_two_sub_image_Ioi w,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun _ hε => hasDerivWithinAt_sqrt_two_sub w hε) (sqrt_two_sub_injOn w) g]
  refine integrableOn_congr_fun (fun ε hε => ?_) measurableSet_Ioi
  rw [smul_eq_mul, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by linarith [mem_Ioi.mp hε]))),
    inv_mul_eq_div]

/-- Change of variables from velocity `c_z ∈ ℝ` to total energy `ε = c_z² / 2 + W(ζ) > W(ζ)`:
`∫_{-∞}^∞ g(c_z) dc_z = ∫_{W(ζ)}^∞ (g(-√(2(ε - W(ζ)))) + g(√(2(ε - W(ζ))))) / √(2(ε - W(ζ))) dε`.
-/
lemma integral_eq_integral_energy (P : Potential) (ζ : ℝ) {g : ℝ → ℝ} (hg : Integrable g) :
    ∫ cz : ℝ, g cz =
      ∫ ε in Ioi (P.W ζ),
        (g (-Real.sqrt (2 * (ε - P.W ζ))) + g (Real.sqrt (2 * (ε - P.W ζ)))) /
          Real.sqrt (2 * (ε - P.W ζ)) := by
  have hneg_im : (fun x : ℝ => -x) '' Ioi (0 : ℝ) = Iio (0 : ℝ) := by
    ext x; simp only [mem_image, mem_Ioi, mem_Iio]
    exact ⟨fun ⟨y, hy, h⟩ => by linarith, fun hx => ⟨-x, by linarith, by ring⟩⟩
  have hsplit : ∫ cz : ℝ, g cz = (∫ cz in Iio (0 : ℝ), g cz) + ∫ cz in Ioi (0 : ℝ), g cz := by
    rw [← setIntegral_union (Set.disjoint_left.mpr fun _ hx hy => not_lt.mpr (mem_Iio.mp hx).le hy)
        measurableSet_Ioi hg.integrableOn hg.integrableOn,
      show Iio (0 : ℝ) ∪ Ioi (0 : ℝ) = ({0} : Set ℝ)ᶜ by
        ext x; simp only [mem_union, mem_Iio, mem_Ioi, mem_compl_iff, mem_singleton_iff]
        exact ne_iff_lt_or_gt.symm, ← setIntegral_univ]
    refine (setIntegral_congr_set (ae_iff.mpr ?_)).symm
    simp
  have hIio_eq : ∫ cz in Iio (0 : ℝ), g cz = ∫ cz in Ioi (0 : ℝ), g (-cz) := by
    rw [← hneg_im, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun x _ => (hasDerivAt_neg x).hasDerivWithinAt) neg_injective.injOn g]; simp
  have hIio_int : IntegrableOn (fun cz => g (-cz)) (Ioi (0 : ℝ)) := by
    simpa using (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun x _ => (hasDerivAt_neg x).hasDerivWithinAt) neg_injective.injOn g).mp
      (hneg_im.symm ▸ hg.integrableOn)
  rw [hsplit, hIio_eq, integral_Ioi_eq_integral_energy (P.W ζ) (fun cz => g (-cz)),
    integral_Ioi_eq_integral_energy (P.W ζ) g,
    ← integral_add ((integrableOn_Ioi_iff_energy (P.W ζ) (fun cz => g (-cz))).mp hIio_int)
      ((integrableOn_Ioi_iff_energy (P.W ζ) g).mp hg.integrableOn)]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => by rw [add_div]

/-- Integrability of `𝓜(ζ, ε) / √(2(ε - W(ζ)))` on `(W(ζ), ∞)`. -/
lemma integrableOn_energyMaxwellian_div_sqrt (P : Potential) (ζ : ℝ) :
    IntegrableOn (fun ε => energyMaxwellian P ζ ε / Real.sqrt (2 * (ε - P.W ζ)))
      (Ioi (P.W ζ)) := by
  refine IntegrableOn.congr_fun ((integrableOn_Ioi_iff_energy (P.W ζ) maxwellian1D).mp
    integrable_maxwellian1D.integrableOn) (fun ε hε => ?_) measurableSet_Ioi
  rw [← energyMaxwellian_eq_maxwellian1D P ζ (Real.sqrt (2 * (ε - P.W ζ))),
    show Real.sqrt (2 * (ε - P.W ζ)) ^ 2 / 2 + P.W ζ = ε by
      rw [Real.sq_sqrt (by linarith [mem_Ioi.mp hε])]; ring]

/-- Half-line normalization `∫_{W(ζ)}^∞ 𝓜(ζ, ε) / √(2(ε - W(ζ))) dε = 1 / 2`
(Sections 3.3.4 and 3.4.2). -/
lemma integral_energyMaxwellian_div_sqrt (P : Potential) (ζ : ℝ) :
    ∫ ε in Ioi (P.W ζ), energyMaxwellian P ζ ε / Real.sqrt (2 * (ε - P.W ζ)) = 1 / 2 := by
  have h1 := integral_eq_integral_energy P ζ integrable_maxwellian1D
  rw [integral_maxwellian1D] at h1
  have h2 : ∫ ε in Ioi (P.W ζ),
      (maxwellian1D (-Real.sqrt (2 * (ε - P.W ζ))) +
        maxwellian1D (Real.sqrt (2 * (ε - P.W ζ)))) / Real.sqrt (2 * (ε - P.W ζ)) =
      2 * ∫ ε in Ioi (P.W ζ), energyMaxwellian P ζ ε / Real.sqrt (2 * (ε - P.W ζ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun ε hε => ?_
    rw [maxwellian1D_neg, ← energyMaxwellian_eq_maxwellian1D P ζ (Real.sqrt (2 * (ε - P.W ζ))),
      show Real.sqrt (2 * (ε - P.W ζ)) ^ 2 / 2 + P.W ζ = ε by
        rw [Real.sq_sqrt (by linarith [mem_Ioi.mp hε])]; ring]; ring
  linarith

/-! ### Linearity of `IsSolutionHS3` and `IsSolutionHS2` under Maxwellian bounds -/

private noncomputable def energyWeight (ε : ℝ) : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-ε)

private lemma energyWeight_pos (ε : ℝ) : 0 < energyWeight ε := by unfold energyWeight; positivity

private lemma energyMaxwellian_eq_exp_mul_energyWeight (P : Potential) (ζ ε : ℝ) :
    energyMaxwellian P ζ ε = Real.exp (P.W ζ) * energyWeight ε := by
  rw [energyMaxwellian_def, energyWeight, Real.exp_add]; ring

private lemma energyWeight_eq_exp_neg_mul_energyMaxwellian (P : Potential) (ζ ε : ℝ) :
    energyWeight ε = Real.exp (-P.W ζ) * energyMaxwellian P ζ ε := by
  rw [energyMaxwellian_eq_exp_mul_energyWeight, ← mul_assoc, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, one_mul]

private lemma integrableOn_μ_mul_bdd (P : Potential) (R : RelaxationTime)
    {a b ε : ℝ} (hab : a ≤ b) (hpos : ∀ s ∈ Ioo a b, 0 < s ∧ P.W s < ε)
    (hμ : IntervalIntegrable (fun s => μ P R s ε) volume a b)
    {h : ℝ → ℝ} (hh_meas : AEStronglyMeasurable h (volume.restrict (Ioo a b)))
    {M : ℝ} (hh_bdd : ∀ s ∈ Ioo a b, |h s| ≤ M) :
    IntegrableOn (fun s => μ P R s ε * h s) (Ioo a b) := by
  have hcont_μ : ContinuousOn (fun s => μ P R s ε) (Ioo a b) := fun s hs =>
    (continuousAt_μ P R (hpos s hs).1 (hpos s hs).2).continuousWithinAt
  refine (((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp hμ).const_mul (max M 0)).mono'
    ((hcont_μ.aestronglyMeasurable measurableSet_Ioo).mul hh_meas) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hμ_nn : 0 ≤ μ P R s ε := μ_nonneg P R (hpos s hs).1.le
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hμ_nn, mul_comm (max M 0)]
  exact mul_le_mul_of_nonneg_left (le_trans (hh_bdd s hs) (le_max_left _ _)) hμ_nn

private lemma integrableOn_μ_mul_cont_sq (P : Potential) (R : RelaxationTime)
    {a b ε : ℝ} (hab : a ≤ b) (hpos : ∀ s ∈ Ioo a b, 0 < s ∧ P.W s < ε)
    (hμ : IntervalIntegrable (fun s => μ P R s ε) volume a b)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b)) :
    IntegrableOn (fun s => 2 * μ P R s ε * (g s) ^ 2) (Ioo a b) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine IntegrableOn.congr_fun
    (integrableOn_μ_mul_bdd P R hab hpos hμ (h := fun s => 2 * (g s) ^ 2)
      ((continuousOn_const.mul ((hg.mono Ioo_subset_Icc_self).pow 2)).aestronglyMeasurable
        measurableSet_Ioo) (M := 2 * (max M 0) ^ 2) fun s hs => by
      rw [abs_of_nonneg (by positivity)]
      have hsq : (g s) ^ 2 ≤ (max M 0) ^ 2 := sq_le_sq.mpr (by
        rw [abs_of_nonneg (a := max M 0) (le_max_right _ _)]
        exact le_trans (by simpa [Real.norm_eq_abs] using hM s ⟨hs.1.le, hs.2.le⟩)
          (le_max_left _ _))
      linarith) (fun _ _ => by ring) measurableSet_Ioo

private lemma abs_density_integrand_le (P : Potential) {Fp Fm : ℝ → ℝ → ℝ} {C ζ ε : ℝ}
    (hζ : 0 < ζ) (hε : P.W ζ < ε)
    (hbdd : ∀ ζ > 0, ∀ ε > P.W ζ,
      |Fp ζ ε| ≤ C * energyWeight ε ∧ |Fm ζ ε| ≤ C * energyWeight ε) :
    |(Fm ζ ε + Fp ζ ε) / Real.sqrt (2 * (ε - P.W ζ))| ≤
      (2 * C * Real.exp (-P.W ζ)) * (energyMaxwellian P ζ ε / Real.sqrt (2 * (ε - P.W ζ))) := by
  have hsqrt_pos : 0 < Real.sqrt (2 * (ε - P.W ζ)) := Real.sqrt_pos.mpr (by linarith)
  rw [abs_div, abs_of_pos hsqrt_pos]
  calc |Fm ζ ε + Fp ζ ε| / Real.sqrt (2 * (ε - P.W ζ))
      ≤ (2 * C * energyWeight ε) / Real.sqrt (2 * (ε - P.W ζ)) :=
        div_le_div_of_nonneg_right
          (le_trans (abs_add_le _ _) (by linarith [(hbdd ζ hζ ε hε).1, (hbdd ζ hζ ε hε).2]))
          hsqrt_pos.le
    _ = (2 * C * Real.exp (-P.W ζ)) * (energyMaxwellian P ζ ε / Real.sqrt (2 * (ε - P.W ζ))) := by
        rw [energyWeight_eq_exp_neg_mul_energyMaxwellian P ζ ε]; ring

private lemma integrableOn_density_integrand (P : Potential) {Fp Fm : ℝ → ℝ → ℝ}
    (hmp : Measurable (Function.uncurry Fp)) (hmm : Measurable (Function.uncurry Fm)) {C : ℝ}
    (hbdd : ∀ ζ > 0, ∀ ε > P.W ζ,
      |Fp ζ ε| ≤ C * energyWeight ε ∧ |Fm ζ ε| ≤ C * energyWeight ε)
    {ζ : ℝ} (hζ : 0 < ζ) :
    IntegrableOn (fun ε => (Fm ζ ε + Fp ζ ε) / Real.sqrt (2 * (ε - P.W ζ))) (Ioi (P.W ζ)) := by
  refine ((integrableOn_energyMaxwellian_div_sqrt P ζ).const_mul
    (2 * C * Real.exp (-P.W ζ))).mono'
    ((((hmm.comp (measurable_const.prodMk measurable_id)).add
      (hmp.comp (measurable_const.prodMk measurable_id))).div
      (((measurable_id.sub measurable_const).const_mul 2).sqrt)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ε hε
  simpa only [Real.norm_eq_abs] using abs_density_integrand_le P hζ hε hbdd

private lemma abs_n_le_of_hs3 (P : Potential) (R : RelaxationTime) {Finf : ℝ → ℝ}
    {Fp Fm : ℝ → ℝ → ℝ} {n : ℝ → ℝ} (hsol : IsSolutionHS3 P R Finf Fp Fm n) {C : ℝ}
    (hbdd : ∀ ζ > 0, ∀ ε > P.W ζ,
      |Fp ζ ε| ≤ C * energyWeight ε ∧ |Fm ζ ε| ≤ C * energyWeight ε)
    {ζ : ℝ} (hζ : 0 < ζ) : |n ζ| ≤ C * Real.exp (-P.W ζ) := by
  rw [hsol.density_eq ζ hζ]
  calc |∫ ε in Ioi (P.W ζ), (Fm ζ ε + Fp ζ ε) / Real.sqrt (2 * (ε - P.W ζ))|
      ≤ ∫ ε in Ioi (P.W ζ), |(Fm ζ ε + Fp ζ ε) / Real.sqrt (2 * (ε - P.W ζ))| := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (f := fun ε => (Fm ζ ε + Fp ζ ε) / Real.sqrt (2 * (ε - P.W ζ)))
    _ ≤ ∫ ε in Ioi (P.W ζ), (2 * C * Real.exp (-P.W ζ)) *
          (energyMaxwellian P ζ ε / Real.sqrt (2 * (ε - P.W ζ))) :=
        setIntegral_mono_on (integrableOn_density_integrand P hsol.measurable_Fplus
            hsol.measurable_Fminus hbdd hζ).abs
          ((integrableOn_energyMaxwellian_div_sqrt P ζ).const_mul _) measurableSet_Ioi
          fun ε hε => abs_density_integrand_le P hζ hε hbdd
    _ = C * Real.exp (-P.W ζ) := by
        rw [integral_const_mul, integral_energyMaxwellian_div_sqrt P ζ]; ring

private lemma intervalIntegrable_θ_mul_μ_mul_q (P : Potential) (R : RelaxationTime)
    {a b ε : ℝ} (hab : a ≤ b) (hpos : ∀ s ∈ Ioo a b, 0 < s ∧ P.W s < ε)
    (hμ : IntervalIntegrable (fun s => μ P R s ε) volume a b)
    {g q : ℝ → ℝ} (hg : ContinuousOn g (Icc a b)) (hq_meas : Measurable q)
    {C : ℝ} (hq_bdd : ∀ s ∈ Ioo a b, |q s| ≤ C) :
    IntervalIntegrable (fun s => g s * μ P R s ε * q s) volume a b := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr (IntegrableOn.congr_fun
    (integrableOn_μ_mul_bdd P R hab hpos hμ (h := fun s => g s * q s)
      (((hg.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).mul
        hq_meas.aestronglyMeasurable) (M := max M 0 * max C 0) fun s hs => by
        rw [abs_mul]; exact mul_le_mul
          (le_trans (by simpa [Real.norm_eq_abs] using hM s ⟨hs.1.le, hs.2.le⟩) (le_max_left _ _))
          (le_trans (hq_bdd s hs) (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _))
    (fun _ _ => by ring) measurableSet_Ioo)

private lemma integrableOn_Ioi_θ_right_mul_μ_mul_q (P : Potential) (R : RelaxationTime)
    {ε a : ℝ} (hε : 0 < ε) (ha : P.ζa ε ≤ a)
    {q : ℝ → ℝ} (hq_meas : Measurable q) {C : ℝ} (hq_bdd : ∀ s ∈ Ioi a, |q s| ≤ C) :
    IntegrableOn (fun s => θ P R a s ε * μ P R s ε * q s) (Ioi a) := by
  have hpos_s : ∀ s ∈ Ioi a, 0 < s ∧ P.W s < ε := fun s hs => by
    have hs_gt : P.ζa ε < s := lt_of_le_of_lt ha hs
    have hs_pos : 0 < s := lt_trans (P.ζa_pos (lt_trans P.WMin_neg' hε).le) hs_gt
    exact ⟨hs_pos, (P.W_lt_iff_ζa_lt hs_pos hε.le).mpr hs_gt⟩
  have hcont_θμ : ContinuousOn (fun s => θ P R a s ε * μ P R s ε) (Ioi a) := fun s hs =>
    ((hasDerivAt_θ_right P R (hpos_s s hs).1 (hpos_s s hs).2
      (intervalIntegrable_μ_of_pos P R hε ha (le_trans ha hs.le))).continuousAt.mul
      (continuousAt_μ P R (hpos_s s hs).1 (hpos_s s hs).2)).continuousWithinAt
  refine (((integrableOn_μ_Ioi P R hε).mono_set (Ioi_subset_Ioi ha)).const_mul (max C 0)).mono'
    ((hcont_θμ.aestronglyMeasurable measurableSet_Ioi).mul hq_meas.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have ha_nn : 0 ≤ a := le_trans (P.ζa_pos (lt_trans P.WMin_neg' hε).le).le ha
  have hμ_nn : 0 ≤ μ P R s ε := μ_nonneg P R (hpos_s s hs).1.le
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (θ_pos P R a s ε), abs_of_nonneg hμ_nn]
  calc θ P R a s ε * μ P R s ε * |q s| ≤ 1 * μ P R s ε * max C 0 :=
        mul_le_mul (mul_le_mul_of_nonneg_right (θ_le_one_of_le P R hs.le ha_nn) hμ_nn)
          (le_trans (hq_bdd s hs) (le_max_left _ _)) (abs_nonneg _) (mul_nonneg zero_le_one hμ_nn)
    _ = max C 0 * μ P R s ε := by ring

private lemma measurable_exp_W (P : Potential) :
    Measurable (fun s => if 0 < s then Real.exp (P.W s) else 0) := by
  rw [show (fun s => if 0 < s then Real.exp (P.W s) else 0) =
      (Ioi (0 : ℝ)).indicator (fun s => Real.exp (P.W s)) by ext s; simp [Set.indicator]]
  exact measurable_indicator_of_continuousOn_open isOpen_Ioi
    (Real.continuous_exp.comp_continuousOn P.continuousOn_W)

private lemma energyWeight_bound_max {P : Potential} {Fp Fm : ℝ → ℝ → ℝ} {C : ℝ}
    (hC : ∀ ζ > 0, ∀ ε > P.W ζ,
      |Fp ζ ε| ≤ C * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-ε) ∧
      |Fm ζ ε| ≤ C * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-ε)) :
    ∀ ζ > 0, ∀ ε > P.W ζ,
      |Fp ζ ε| ≤ max C 0 * energyWeight ε ∧ |Fm ζ ε| ≤ max C 0 * energyWeight ε := by
  intro ζ hζ ε hε
  have hle := mul_le_mul_of_nonneg_right (le_max_left C 0) (energyWeight_pos ε).le
  exact ⟨le_trans (by simpa [energyWeight, mul_assoc] using (hC ζ hζ ε hε).1) hle,
    le_trans (by simpa [energyWeight, mul_assoc] using (hC ζ hζ ε hε).2) hle⟩

private lemma abs_q_le_of_hs3 {P : Potential} {R : RelaxationTime} {Finf : ℝ → ℝ}
    {Fp Fm : ℝ → ℝ → ℝ} {n : ℝ → ℝ} {M : ℝ} (hsol : IsSolutionHS3 P R Finf Fp Fm n)
    (hB : ∀ ζ > 0, ∀ ε > P.W ζ,
      |Fp ζ ε| ≤ M * energyWeight ε ∧ |Fm ζ ε| ≤ M * energyWeight ε)
    {s : ℝ} (hs : 0 < s) : |n s * (if 0 < s then Real.exp (P.W s) else 0)| ≤ M := by
  simp only [hs, ↓reduceIte, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc |n s| * Real.exp (P.W s) ≤ M * Real.exp (-P.W s) * Real.exp (P.W s) :=
        mul_le_mul_of_nonneg_right (abs_n_le_of_hs3 P R hsol hB hs) (Real.exp_pos _).le
    _ = M := by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

private lemma intervalIntegrable_mild_integrand (P : Potential) (R : RelaxationTime)
    {Finf : ℝ → ℝ} {Fp Fm : ℝ → ℝ → ℝ} {n : ℝ → ℝ} {M a b ε : ℝ} {g : ℝ → ℝ}
    (hsol : IsSolutionHS3 P R Finf Fp Fm n)
    (hB : ∀ ζ > 0, ∀ ε > P.W ζ,
      |Fp ζ ε| ≤ M * energyWeight ε ∧ |Fm ζ ε| ≤ M * energyWeight ε)
    (hab : a ≤ b) (hpos : ∀ s ∈ Ioo a b, 0 < s ∧ P.W s < ε)
    (hμ : IntervalIntegrable (fun s => μ P R s ε) volume a b) (hg : ContinuousOn g (Icc a b)) :
    IntervalIntegrable (fun s => g s * μ P R s ε * n s * energyMaxwellian P s ε) volume a b := by
  have h := (intervalIntegrable_θ_mul_μ_mul_q P R hab hpos hμ hg
    (hsol.measurable_n.mul (measurable_exp_W P))
    (fun s hs => abs_q_le_of_hs3 hsol hB (hpos s hs).1)).mul_const (energyWeight ε)
  refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr
    (IntegrableOn.congr_fun ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp h)
      (fun s hs => by
        simp only [Pi.mul_apply, (hpos s hs).1, ↓reduceIte,
          energyMaxwellian_eq_exp_mul_energyWeight]; ring) measurableSet_Ioo)

/-- Linearity of `IsSolutionHS3`: the difference of two bounded solutions with the same incoming
boundary datum `Finf` solves (HS-3) with zero incoming datum `0`. -/
lemma IsSolutionHS3.sub {P : Potential} {R : RelaxationTime} {Finf : ℝ → ℝ}
    {Fp₁ Fm₁ Fp₂ Fm₂ : ℝ → ℝ → ℝ} {n₁ n₂ : ℝ → ℝ}
    (h1 : IsSolutionHS3 P R Finf Fp₁ Fm₁ n₁) (h2 : IsSolutionHS3 P R Finf Fp₂ Fm₂ n₂)
    (hbdd1 : ∃ C₁, ∀ ζ > 0, ∀ ε > P.W ζ,
      |Fp₁ ζ ε| ≤ C₁ * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-ε) ∧
      |Fm₁ ζ ε| ≤ C₁ * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-ε))
    (hbdd2 : ∃ C₂, ∀ ζ > 0, ∀ ε > P.W ζ,
      |Fp₂ ζ ε| ≤ C₂ * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-ε) ∧
      |Fm₂ ζ ε| ≤ C₂ * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-ε)) :
    IsSolutionHS3 P R 0 (Fp₁ - Fp₂) (Fm₁ - Fm₂) (n₁ - n₂) := by
  obtain ⟨C₁, hC₁⟩ := hbdd1; obtain ⟨C₂, hC₂⟩ := hbdd2
  have hB₁ := energyWeight_bound_max hC₁; have hB₂ := energyWeight_bound_max hC₂
  refine
    { measurable_Fplus := h1.measurable_Fplus.sub h2.measurable_Fplus
      measurable_Fminus := h1.measurable_Fminus.sub h2.measurable_Fminus
      measurable_n := h1.measurable_n.sub h2.measurable_n
      density_eq := fun ζ hζ => by
        simp only [Pi.sub_apply]
        rw [h1.density_eq ζ hζ, h2.density_eq ζ hζ, ← integral_sub
          (integrableOn_density_integrand P h1.measurable_Fplus h1.measurable_Fminus hB₁ hζ)
          (integrableOn_density_integrand P h2.measurable_Fplus h2.measurable_Fminus hB₂ hζ)]
        exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => by ring
      mild_plus := fun ε hε hε0 ζ hζa hζb => ?_
      mild_minus_pos := fun ε hε ζ hζa => ?_
      mild_minus_neg := fun ε hε_lo hε_hi ζ hζ => ?_
      bc_ζa := fun ε hε hε0 => by simp only [Pi.sub_apply, h1.bc_ζa ε hε hε0, h2.bc_ζa ε hε hε0]
      bc_ζb := fun ε hε_lo hε_hi => by
        simp only [Pi.sub_apply, h1.bc_ζb ε hε_lo hε_hi, h2.bc_ζb ε hε_lo hε_hi]
      bc_inf := fun ε hε => by
        simpa [Pi.sub_apply, sub_self] using (h1.bc_inf ε hε).sub (h2.bc_inf ε hε) }
  · simp only [Pi.sub_apply]
    rw [h1.mild_plus ε hε hε0 ζ hζa hζb, h2.mild_plus ε hε hε0 ζ hζa hζb]
    have hpos : ∀ s ∈ Ioo (P.ζa ε) ζ, 0 < s ∧ P.W s < ε := fun s hs => by
      have hs_pos : 0 < s := lt_trans (P.ζa_pos hε.le) hs.1
      rcases lt_or_gt_of_ne hε0 with hneg | hpos_ε
      · exact ⟨hs_pos, (P.W_lt_iff_mem_Ioo hs_pos hε hneg).mpr
          ⟨hs.1, lt_of_lt_of_le hs.2 (hζb hneg)⟩⟩
      · exact ⟨hs_pos, (P.W_lt_iff_ζa_lt hs_pos hpos_ε.le).mpr hs.1⟩
    have hμ : IntervalIntegrable (fun s => μ P R s ε) volume (P.ζa ε) ζ := by
      rcases lt_or_gt_of_ne hε0 with hneg | hpos_ε
      · exact intervalIntegrable_μ_of_neg P R hε hneg
          ⟨le_rfl, (P.ζa_lt_ζb hε hneg).le⟩ ⟨hζa, hζb hneg⟩
      · exact intervalIntegrable_μ_of_pos P R hpos_ε le_rfl hζa
    have hθ_cont : ContinuousOn (fun s => θ P R s (P.ζa ε) ε) (Icc (P.ζa ε) ζ) := by
      have h := continuousOn_θ_left P R hμ.symm; rwa [uIcc_comm, uIcc_of_le hζa] at h
    rw [← mul_sub]; congr 1
    rw [show ∀ a₁ a₂ b₁ b₂ : ℝ, (a₁ + b₁) - (a₂ + b₂) = (a₁ - a₂) + (b₁ - b₂) from
        fun _ _ _ _ => by ring,
      ← intervalIntegral.integral_sub
        (intervalIntegrable_mild_integrand P R h1 hB₁ hζa hpos hμ hθ_cont)
        (intervalIntegrable_mild_integrand P R h2 hB₂ hζa hpos hμ hθ_cont)]
    congr 1; exact intervalIntegral.integral_congr fun _ _ => by ring
  · simp only [Pi.sub_apply, Pi.zero_apply, mul_zero, zero_add]
    rw [h1.mild_minus_pos ε hε ζ hζa, h2.mild_minus_pos ε hε ζ hζa]
    have hζ_pos : 0 < ζ := lt_of_lt_of_le (P.ζa_pos (lt_trans P.WMin_neg' hε).le) hζa
    have hmk : ∀ {Fp Fm : ℝ → ℝ → ℝ} {n : ℝ → ℝ} {M : ℝ}, IsSolutionHS3 P R Finf Fp Fm n →
        (∀ ζ > 0, ∀ ε > P.W ζ, |Fp ζ ε| ≤ M * energyWeight ε ∧ |Fm ζ ε| ≤ M * energyWeight ε) →
        IntegrableOn (fun s => θ P R ζ s ε * μ P R s ε * n s * energyMaxwellian P s ε) (Ioi ζ) :=
      fun hsol hB => IntegrableOn.congr_fun ((integrableOn_Ioi_θ_right_mul_μ_mul_q P R hε hζa
        (hsol.measurable_n.mul (measurable_exp_W P))
        (fun s hs => abs_q_le_of_hs3 hsol hB (lt_trans hζ_pos hs))).mul_const (energyWeight ε))
        (fun s hs => by
          simp only [Pi.mul_apply, lt_trans hζ_pos hs, ↓reduceIte,
            energyMaxwellian_eq_exp_mul_energyWeight]; ring) measurableSet_Ioi
    rw [show ∀ c b₁ b₂ : ℝ, (c + b₁) - (c + b₂) = b₁ - b₂ from fun _ _ _ => by ring,
      ← integral_sub (hmk h1 hB₁) (hmk h2 hB₂)]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => by ring
  · simp only [Pi.sub_apply]
    rw [h1.mild_minus_neg ε hε_lo hε_hi ζ hζ, h2.mild_minus_neg ε hε_lo hε_hi ζ hζ]
    have hpos : ∀ s ∈ Ioo ζ (P.ζb ε), 0 < s ∧ P.W s < ε := fun s hs => by
      have hs1 : P.ζa ε < s := lt_of_le_of_lt hζ.1 hs.1
      have hs_pos : 0 < s := lt_trans (P.ζa_pos hε_lo.le) hs1
      exact ⟨hs_pos, (P.W_lt_iff_mem_Ioo hs_pos hε_lo hε_hi).mpr ⟨hs1, hs.2⟩⟩
    have hμ := intervalIntegrable_μ_of_neg P R hε_lo hε_hi hζ ⟨(P.ζa_lt_ζb hε_lo hε_hi).le, le_rfl⟩
    have hθ_cont : ContinuousOn (fun s => θ P R (P.ζb ε) s ε) (Icc ζ (P.ζb ε)) := by
      have h := continuousOn_θ_right P R hμ.symm; rwa [uIcc_comm, uIcc_of_le hζ.2] at h
    rw [← mul_sub]; congr 1
    rw [show ∀ a₁ a₂ b₁ b₂ : ℝ, (a₁ + b₁) - (a₂ + b₂) = (a₁ - a₂) + (b₁ - b₂) from
        fun _ _ _ _ => by ring,
      ← intervalIntegral.integral_sub
        (intervalIntegrable_mild_integrand P R h1 hB₁ hζ.2 hpos hμ hθ_cont)
        (intervalIntegrable_mild_integrand P R h2 hB₂ hζ.2 hpos hμ hθ_cont)]
    congr 1; exact intervalIntegral.integral_congr fun _ _ => by ring

private lemma energy_bound_of_eqMaxwellian_bound {P : Potential} {F : ℝ → ℝ → ℝ} {C : ℝ}
    (hbdd : ∀ ζ > 0, ∀ cz, |F ζ cz| ≤ C * eqMaxwellian P ζ cz) :
    ∀ ζ > 0, ∀ ε > P.W ζ,
      |toEnergyPlus P F ζ ε| ≤ C * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-ε) ∧
      |toEnergyMinus P F ζ ε| ≤ C * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-ε) := by
  intro ζ hζ ε hε
  have hsq : Real.sqrt (2 * (ε - P.W ζ)) ^ 2 / 2 + P.W ζ = ε := by
    rw [Real.sq_sqrt (by linarith)]; ring
  refine ⟨?_, ?_⟩
  · have h := hbdd ζ hζ (Real.sqrt (2 * (ε - P.W ζ)))
    rw [eqMaxwellian_eq_exp_energy, hsq] at h
    rw [toEnergyPlus_eq]; linarith [mul_assoc C (Real.sqrt (2 * Real.pi))⁻¹ (Real.exp (-ε))]
  · have h := hbdd ζ hζ (-Real.sqrt (2 * (ε - P.W ζ)))
    rw [eqMaxwellian_eq_exp_energy, neg_sq, hsq] at h
    rw [toEnergyMinus_eq]; linarith [mul_assoc C (Real.sqrt (2 * Real.pi))⁻¹ (Real.exp (-ε))]

/-- Linearity of `IsSolutionHS2`: the difference of two Maxwellian-bounded solutions of (HS-2)
with the same incoming boundary datum `Finf` solves (HS-2) with zero incoming datum `0`. -/
lemma IsSolutionHS2.sub {P : Potential} {R : RelaxationTime} {Finf : ℝ → ℝ}
    {F₁ F₂ : ℝ → ℝ → ℝ} (h1 : IsSolutionHS2 P R Finf F₁) (h2 : IsSolutionHS2 P R Finf F₂)
    (hbdd1 : ∃ C₁, ∀ ζ > 0, ∀ cz, |F₁ ζ cz| ≤ C₁ * eqMaxwellian P ζ cz)
    (hbdd2 : ∃ C₂, ∀ ζ > 0, ∀ cz, |F₂ ζ cz| ≤ C₂ * eqMaxwellian P ζ cz) :
    IsSolutionHS2 P R 0 (F₁ - F₂) := by
  obtain ⟨C₁, hC₁⟩ := hbdd1; obtain ⟨C₂, hC₂⟩ := hbdd2
  have hsub3 := h1.hs3.sub h2.hs3 ⟨C₁, energy_bound_of_eqMaxwellian_bound hC₁⟩
    ⟨C₂, energy_bound_of_eqMaxwellian_bound hC₂⟩
  have hp_eq : toEnergyPlus P (F₁ - F₂) = toEnergyPlus P F₁ - toEnergyPlus P F₂ := by
    ext ζ ε; simp [toEnergyPlus_eq]
  have hm_eq : toEnergyMinus P (F₁ - F₂) = toEnergyMinus P F₁ - toEnergyMinus P F₂ := by
    ext ζ ε; simp [toEnergyMinus_eq]
  have hint_F : ∀ {F : ℝ → ℝ → ℝ} {C : ℝ}, Measurable (Function.uncurry F) →
      (∀ ζ > 0, ∀ cz, |F ζ cz| ≤ C * eqMaxwellian P ζ cz) →
      ∀ ζ > 0, Integrable (fun cz => F ζ cz) := fun {F C} hmeas hB ζ hζ => by
    refine (integrable_maxwellian1D.const_mul (max C 0 * Real.exp (-P.W ζ))).mono'
      (hmeas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun cz => ?_)
    rw [Real.norm_eq_abs]
    calc |F ζ cz| ≤ max C 0 * eqMaxwellian P ζ cz :=
          le_trans (hB ζ hζ cz) (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (eqMaxwellian_pos P ζ cz).le)
      _ = (max C 0 * Real.exp (-P.W ζ)) * maxwellian1D cz := by rw [eqMaxwellian_def]; ring
  have hdiff_n : ∀ s > 0, (∫ cz : ℝ, (F₁ - F₂) s cz) = (∫ cz : ℝ, F₁ s cz) - ∫ cz : ℝ, F₂ s cz :=
    fun s hs => by
      simpa [Pi.sub_apply] using
        integral_sub (hint_F h1.measurable_F hC₁ s hs) (hint_F h2.measurable_F hC₂ s hs)
  refine
    { measurable_F := h1.measurable_F.sub h2.measurable_F
      hs3 :=
        { measurable_Fplus := hp_eq ▸ hsub3.measurable_Fplus
          measurable_Fminus := hm_eq ▸ hsub3.measurable_Fminus
          measurable_n := by
            simpa [Function.uncurry, Pi.sub_apply] using
              ((h1.measurable_F.sub h2.measurable_F).stronglyMeasurable.integral_prod_right'
                (ν := volume)).measurable
          density_eq := fun ζ hζ => by
            rw [hdiff_n ζ hζ, hp_eq, hm_eq]; exact hsub3.density_eq ζ hζ
          mild_plus := fun ε hε hε0 ζ hζa hζb => by
            rw [hp_eq, hm_eq, hsub3.mild_plus ε hε hε0 ζ hζa hζb]; congr 2
            refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs => ?_)
            rw [uIoc_of_le hζa] at hs
            simpa only [Pi.sub_apply] using congrArg (fun x =>
              θ P R s (P.ζa ε) ε * μ P R s ε * x * energyMaxwellian P s ε)
              (hdiff_n s (lt_trans (P.ζa_pos hε.le) hs.1)).symm
          mild_minus_pos := fun ε hε ζ hζa => by
            rw [hm_eq, hsub3.mild_minus_pos ε hε ζ hζa]; congr 1
            refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
            simpa only [Pi.sub_apply] using congrArg (fun x =>
              θ P R ζ s ε * μ P R s ε * x * energyMaxwellian P s ε)
              (hdiff_n s (lt_trans (lt_of_lt_of_le (P.ζa_pos (lt_trans P.WMin_neg' hε).le) hζa)
                hs)).symm
          mild_minus_neg := fun ε hε_lo hε_hi ζ hζ => by
            rw [hp_eq, hm_eq, hsub3.mild_minus_neg ε hε_lo hε_hi ζ hζ]; congr 2
            refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs => ?_)
            rw [uIoc_of_le hζ.2] at hs
            simpa only [Pi.sub_apply] using congrArg (fun x =>
              θ P R (P.ζb ε) s ε * μ P R s ε * x * energyMaxwellian P s ε)
              (hdiff_n s (lt_trans (P.ζa_pos hε_lo.le) (lt_of_le_of_lt hζ.1 hs.1))).symm
          bc_ζa := fun ε hε hε0 => by rw [hp_eq, hm_eq]; exact hsub3.bc_ζa ε hε hε0
          bc_ζb := fun ε hε_lo hε_hi => by rw [hp_eq, hm_eq]; exact hsub3.bc_ζb ε hε_lo hε_hi
          bc_inf := fun ε hε => by rw [hm_eq]; exact hsub3.bc_inf ε hε }
      bc_inf_cz := fun cz hcz => by
        simpa [Pi.sub_apply, sub_self] using (h1.bc_inf_cz cz hcz).sub (h2.bc_inf_cz cz hcz) }

/-! ### Characteristic quadratic energy-dissipation identities (Fubini) -/

private lemma fubini_triangle_Ioo_left {a b : ℝ} {w v : ℝ → ℝ}
    (hw : IntegrableOn w (Ioo a b)) (hv : IntegrableOn v (Ioo a b)) :
    IntegrableOn (fun t => w t * ∫ s in Ioo a t, v s) (Ioo a b) ∧
    IntegrableOn (fun s => v s * ∫ t in Ioo s b, w t) (Ioo a b) ∧
    (∫ t in Ioo a b, w t * ∫ s in Ioo a t, v s) = ∫ s in Ioo a b, v s * ∫ t in Ioo s b, w t := by
  have hlt : ∀ t ∈ Ioo a b, Ioo a b ∩ Iio t = Ioo a t := fun t ht => by
    ext s; simp only [mem_inter_iff, mem_Ioo, mem_Iio]
    exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, lt_trans h2 ht.2⟩, h2⟩⟩
  have hgt : ∀ s ∈ Ioo a b, Ioo a b ∩ Ioi s = Ioo s b := fun s hs => by
    ext t; simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
    exact ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨h3, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨lt_trans hs.1 h1, h2⟩, h1⟩⟩
  have hind : Integrable (fun p : ℝ × ℝ => if p.2 < p.1 then w p.1 * v p.2 else 0)
      ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo a b))) := by
    convert (hw.mul_prod hv).indicator (isOpen_lt continuous_snd continuous_fst).measurableSet
      using 1
    ext p; simp [Set.indicator]
  have hin : ∀ t ∈ Ioo a b,
      (∫ s in Ioo a b, if s < t then w t * v s else 0) = w t * ∫ s in Ioo a t, v s := fun t ht => by
    rw [show (fun s => if s < t then w t * v s else 0) = (Iio t).indicator (fun s => w t * v s) by
      ext s; simp [Set.indicator], setIntegral_indicator measurableSet_Iio, hlt t ht,
      integral_const_mul]
  have hout : ∀ s ∈ Ioo a b,
      (∫ t in Ioo a b, if s < t then w t * v s else 0) = v s * ∫ t in Ioo s b, w t := fun s hs => by
    rw [show (fun t => if s < t then w t * v s else 0) = (Ioi s).indicator (fun t => w t * v s) by
      ext t; simp [Set.indicator], setIntegral_indicator measurableSet_Ioi, hgt s hs,
      integral_mul_const, mul_comm]
  refine ⟨IntegrableOn.congr_fun hind.integral_prod_left hin measurableSet_Ioo,
    IntegrableOn.congr_fun hind.integral_prod_right hout measurableSet_Ioo, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioo hin, integral_integral_swap hind,
    setIntegral_congr_fun measurableSet_Ioo hout]

private lemma sq_integral_Ioo_eq {a b : ℝ} {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo a b)) :
    (∫ s in Ioo a b, f s) ^ 2 = 2 * ∫ s in Ioo a b, (∫ r in a..s, f r) * f s ∧
    (∫ s in Ioo a b, f s) ^ 2 = 2 * ∫ s in Ioo a b, (∫ r in s..b, f r) * f s := by
  obtain ⟨hint_l, hint_r, hswap_l⟩ := fubini_triangle_Ioo_left hf hf
  have hsplit : ∀ s ∈ Ioo a b,
      f s * (∫ r in Ioo a b, f r) =
        (f s * ∫ r in Ioo a s, f r) + (f s * ∫ r in Ioo s b, f r) := fun s hs => by
    rw [← mul_add]; congr 1
    have hab : a ≤ b := (lt_trans hs.1 hs.2).le
    have hf_oc : IntegrableOn f (Ioc a b) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr hf)
    rw [← integral_Ioc_eq_integral_Ioo, ← Ioc_union_Ioc_eq_Ioc hs.1.le hs.2.le,
      setIntegral_union (Set.disjoint_left.mpr fun _ (hx : _ ∈ Ioc a s) (hy : _ ∈ Ioc s b) =>
          not_lt.mpr hx.2 hy.1)
        measurableSet_Ioc (hf_oc.mono_set (Ioc_subset_Ioc_right hs.2.le))
        (hf_oc.mono_set (Ioc_subset_Ioc_left hs.1.le)),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  have htot : (∫ s in Ioo a b, f s) ^ 2 =
      (∫ s in Ioo a b, f s * ∫ r in Ioo a s, f r) + ∫ s in Ioo a b, f s * ∫ r in Ioo s b, f r := by
    rw [sq, ← integral_mul_const, setIntegral_congr_fun measurableSet_Ioo hsplit,
      integral_add hint_l hint_r]
  refine ⟨?_, ?_⟩
  · rw [htot, ← hswap_l, ← two_mul]; congr 1
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs => by
      rw [intervalIntegral.integral_of_le hs.1.le, integral_Ioc_eq_integral_Ioo, mul_comm]
  · rw [htot, hswap_l, ← two_mul]; congr 1
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs => by
      rw [intervalIntegral.integral_of_le hs.2.le, integral_Ioc_eq_integral_Ioo, mul_comm]

private lemma primitive_sq_sub_aux {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo a b)) (hfg : IntegrableOn (fun s => g s * f s) (Ioo a b))
    (hsq : (∫ s in Ioo a b, f s) ^ 2 = 2 * ∫ s in Ioo a b, g s * f s) (c : ℝ) :
    (c + ∫ s in a..b, f s) ^ 2 - c ^ 2 = 2 * ∫ s in Ioo a b, (c + g s) * f s := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    show ∫ s in Ioo a b, (c + g s) * f s =
      c * (∫ s in Ioo a b, f s) + ∫ s in Ioo a b, g s * f s by
      rw [← integral_const_mul, ← integral_add (hf.const_mul c) hfg]
      exact setIntegral_congr_fun measurableSet_Ioo fun _ _ => by ring]
  nlinarith

private lemma primitive_sq_sub_left {a t : ℝ} (hat : a ≤ t) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo a t)) (c : ℝ) :
    (c + ∫ s in a..t, f s) ^ 2 - c ^ 2 = 2 * ∫ s in Ioo a t, (c + ∫ r in a..s, f r) * f s :=
  primitive_sq_sub_aux hat hf (IntegrableOn.congr_fun (fubini_triangle_Ioo_left hf hf).1
    (fun _ hs => by rw [intervalIntegral.integral_of_le hs.1.le, integral_Ioc_eq_integral_Ioo,
      mul_comm]) measurableSet_Ioo) (sq_integral_Ioo_eq hf).1 c

private lemma primitive_sq_sub_right {t b : ℝ} (htb : t ≤ b) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo t b)) (c : ℝ) :
    (c + ∫ s in t..b, f s) ^ 2 - c ^ 2 = 2 * ∫ s in Ioo t b, (c + ∫ r in s..b, f r) * f s :=
  primitive_sq_sub_aux htb hf (IntegrableOn.congr_fun (fubini_triangle_Ioo_left hf hf).2.1
    (fun _ hs => by rw [intervalIntegral.integral_of_le hs.2.le, integral_Ioc_eq_integral_Ioo,
      mul_comm]) measurableSet_Ioo) (sq_integral_Ioo_eq hf).2 c

private lemma integral_two_mul_μ_mul_θ_right_sq (P : Potential) (R : RelaxationTime)
    {a s b ε : ℝ} (has : a ≤ s) (hsb : s ≤ b) (hpos : ∀ t ∈ Ioo a b, 0 < t ∧ P.W t < ε)
    (hμ : IntervalIntegrable (fun t => μ P R t ε) volume a b) :
    ∫ t in Ioo s b, 2 * μ P R t ε * (θ P R a t ε) ^ 2 =
      (θ P R a s ε) ^ 2 - (θ P R a b ε) ^ 2 := by
  rcases eq_or_lt_of_le hsb with rfl | hlt; · simp
  have hab : a ≤ b := le_trans has hsb
  have hcont_ab : ContinuousOn (fun x => θ P R a x ε) (Icc a b) := by
    have h := continuousOn_θ_right P R hμ; rwa [uIcc_of_le hab] at h
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlt.le]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le
    (((hcont_ab.mono (Icc_subset_Icc_left has)).pow 2).neg) (fun x hx => by
      have hx_ab : x ∈ Ioo a b := ⟨lt_of_le_of_lt has hx.1, hx.2⟩
      have hax := hμ.mono_set (uIcc_subset_uIcc_left
        (by rw [uIcc_of_le hab]; exact ⟨hx_ab.1.le, hx_ab.2.le⟩))
      convert ((hasDerivAt_θ_right P R (hpos x hx_ab).1 (hpos x hx_ab).2 hax).pow 2).fun_neg
        using 1; ring)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hlt.le).mpr
      (integrableOn_μ_mul_cont_sq P R hsb (fun t ht => hpos t ⟨lt_of_le_of_lt has ht.1, ht.2⟩)
        (hμ.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le hab]; exact ⟨has, hsb⟩)))
        (hcont_ab.mono (Icc_subset_Icc_left has))))
  simp only [Pi.neg_apply, Pi.pow_apply] at hftc; linarith

private lemma integral_two_mul_μ_mul_θ_left_sq (P : Potential) (R : RelaxationTime)
    {a s b ε : ℝ} (has : a ≤ s) (hsb : s ≤ b) (hpos : ∀ t ∈ Ioo a b, 0 < t ∧ P.W t < ε)
    (hμ : IntervalIntegrable (fun t => μ P R t ε) volume a b) :
    ∫ t in Ioo a s, 2 * μ P R t ε * (θ P R t b ε) ^ 2 =
      (θ P R s b ε) ^ 2 - (θ P R a b ε) ^ 2 := by
  rcases eq_or_lt_of_le has with rfl | hlt; · simp
  have hab : a ≤ b := le_trans has hsb
  have hcont_ab : ContinuousOn (fun x => θ P R x b ε) (Icc a b) := by
    have h := continuousOn_θ_left P R hμ; rwa [uIcc_of_le hab] at h
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlt.le]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le
    ((hcont_ab.mono (Icc_subset_Icc_right hsb)).pow 2) (fun x hx => by
      have hx_ab : x ∈ Ioo a b := ⟨hx.1, lt_of_lt_of_le hx.2 hsb⟩
      have hxb := hμ.mono_set (uIcc_subset_uIcc_right
        (by rw [uIcc_of_le hab]; exact ⟨hx_ab.1.le, hx_ab.2.le⟩))
      convert (hasDerivAt_θ_left P R (hpos x hx_ab).1 (hpos x hx_ab).2 hxb).pow 2 using 1; ring)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hlt.le).mpr
      (integrableOn_μ_mul_cont_sq P R has (fun t ht => hpos t ⟨ht.1, lt_of_lt_of_le ht.2 hsb⟩)
        (hμ.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hab]; exact ⟨has, hsb⟩)))
        (hcont_ab.mono (Icc_subset_Icc_right hsb))))

private lemma integrableOn_cont_mul_integrable {a b : ℝ} {u f : ℝ → ℝ}
    (hu : ContinuousOn u (Icc a b)) (hf : IntegrableOn f (Ioo a b)) :
    IntegrableOn (fun s => u s * f s) (Ioo a b) := by
  obtain ⟨Mu, hMu⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  refine (hf.norm.const_mul (max Mu 0)).mono'
    (((hu.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).mul
      hf.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (le_trans (hMu s ⟨hs.1.le, hs.2.le⟩) (le_max_left _ _))
    (norm_nonneg _)

private lemma mild_sq_sub_finish (P : Potential) (R : RelaxationTime) {a b ε C c₀ u_end : ℝ}
    {g₁ g₂ q u y : ℝ → ℝ} (hab : a ≤ b) (hpos : ∀ t ∈ Ioo a b, 0 < t ∧ P.W t < ε)
    (hμ : IntervalIntegrable (fun s => μ P R s ε) volume a b) (hq_meas : Measurable q)
    (hC : ∀ s ∈ Ioo a b, |q s| ≤ C) (hy_cont : ContinuousOn y (Icc a b))
    (huf_oo : IntegrableOn (fun s => u s * (g₂ s * μ P R s ε * q s)) (Ioo a b))
    (hθ_inv : ∀ s ∈ Ioo a b, g₁ s * g₂ s = 1) (hy_eq : ∀ s ∈ Ioo a b, y s = g₁ s * u s)
    (hmain : ∫ t in Ioo a b, 2 * μ P R t ε * y t ^ 2 =
      c₀ ^ 2 * (1 - (θ P R a b ε) ^ 2) + 2 * ∫ s in Ioo a b,
        (u s * (g₂ s * μ P R s ε * q s)) * ((g₁ s) ^ 2 - (θ P R a b ε) ^ 2))
    (hprim : u_end ^ 2 - c₀ ^ 2 = 2 * ∫ s in Ioo a b, u s * (g₂ s * μ P R s ε * q s)) :
    ((θ P R a b ε * u_end) ^ 2 - c₀ ^ 2) / 2 =
      ∫ s in Ioo a b, μ P R s ε * (q s * y s - y s ^ 2) := by
  obtain ⟨My, hMy⟩ := isCompact_Icc.exists_bound_of_continuousOn hy_cont
  have hy_bdd : ∀ s ∈ Ioo a b, |y s| ≤ max My 0 := fun s hs =>
    le_trans (by simpa [Real.norm_eq_abs] using hMy s ⟨hs.1.le, hs.2.le⟩) (le_max_left _ _)
  have hint_qy : IntegrableOn (fun s => μ P R s ε * (q s * y s)) (Ioo a b) :=
    integrableOn_μ_mul_bdd P R hab hpos hμ (h := fun s => q s * y s)
      (hq_meas.aestronglyMeasurable.mul
        ((hy_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo))
      (M := max C 0 * max My 0) fun s hs => by
        rw [abs_mul]; exact mul_le_mul (le_trans (hC s hs) (le_max_left _ _)) (hy_bdd s hs)
          (abs_nonneg _) (le_max_right _ _)
  have hint_ysq : IntegrableOn (fun s => μ P R s ε * y s ^ 2) (Ioo a b) :=
    integrableOn_μ_mul_bdd P R hab hpos hμ (h := fun s => y s ^ 2)
      (((hy_cont.mono Ioo_subset_Icc_self).pow 2).aestronglyMeasurable measurableSet_Ioo)
      (M := (max My 0) ^ 2) fun s hs => by
        rw [abs_of_nonneg (sq_nonneg _)]
        exact sq_le_sq.mpr (by
          rw [abs_of_nonneg (a := max My 0) (le_max_right _ _)]; exact hy_bdd s hs)
  have hterm : ∫ s in Ioo a b,
        (u s * (g₂ s * μ P R s ε * q s)) * ((g₁ s) ^ 2 - (θ P R a b ε) ^ 2) =
      (∫ s in Ioo a b, μ P R s ε * (q s * y s)) -
        (θ P R a b ε) ^ 2 * ∫ s in Ioo a b, u s * (g₂ s * μ P R s ε * q s) := by
    rw [setIntegral_congr_fun measurableSet_Ioo
        (g := fun s => μ P R s ε * (q s * y s) -
          (θ P R a b ε) ^ 2 * (u s * (g₂ s * μ P R s ε * q s))) (fun s hs => by
        dsimp only; rw [hy_eq s hs]
        calc (u s * (g₂ s * μ P R s ε * q s)) * ((g₁ s) ^ 2 - (θ P R a b ε) ^ 2)
            = (g₁ s * g₂ s) * (μ P R s ε * (q s * (g₁ s * u s))) -
                (θ P R a b ε) ^ 2 * (u s * (g₂ s * μ P R s ε * q s)) := by ring
          _ = μ P R s ε * (q s * (g₁ s * u s)) -
                (θ P R a b ε) ^ 2 * (u s * (g₂ s * μ P R s ε * q s)) := by
              rw [hθ_inv s hs, one_mul]),
      integral_sub hint_qy (huf_oo.const_mul _), integral_const_mul]
  rw [show ∫ t in Ioo a b, 2 * μ P R t ε * y t ^ 2 = 2 * ∫ t in Ioo a b, μ P R t ε * y t ^ 2 by
      rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioo fun _ _ => by ring,
    hterm] at hmain
  rw [show ∫ s in Ioo a b, μ P R s ε * (q s * y s - y s ^ 2) =
      (∫ s in Ioo a b, μ P R s ε * (q s * y s)) - ∫ s in Ioo a b, μ P R s ε * y s ^ 2 by
      rw [← integral_sub hint_qy hint_ysq]
      exact setIntegral_congr_fun measurableSet_Ioo fun _ _ => by ring]
  nlinarith [hmain, hprim]

/-- Forward characteristic quadratic energy-dissipation identity via Fubini (no differentiability
of `q` required): if `y(t) = θ(a, t) (y_a + ∫_a^t θ(s, a) μ(s) q(s) ds)` on `[a, b]`, then
`(y(b)² - y(a)²) / 2 = ∫_a^b μ(s) (q(s) y(s) - y(s)²) ds`. -/
lemma mild_sq_sub_eq_forward (P : Potential) (R : RelaxationTime) {a b ε : ℝ} (hab : a ≤ b)
    (hpos : ∀ t ∈ Ioo a b, 0 < t ∧ P.W t < ε)
    (hμ : IntervalIntegrable (fun s => μ P R s ε) volume a b)
    {q y : ℝ → ℝ} {y_a : ℝ} (hq_meas : Measurable q)
    (hq_bdd : ∃ C, ∀ s ∈ Ioo a b, |q s| ≤ C)
    (hy : ∀ t ∈ Icc a b,
      y t = θ P R a t ε * (y_a + ∫ s in a..t, θ P R s a ε * μ P R s ε * q s)) :
    (y b ^ 2 - y a ^ 2) / 2 =
      ∫ s in Ioo a b, μ P R s ε * (q s * y s - y s ^ 2) := by
  obtain ⟨C, hC⟩ := hq_bdd
  let f : ℝ → ℝ := fun s => θ P R s a ε * μ P R s ε * q s
  let u : ℝ → ℝ := fun t => y_a + ∫ s in a..t, f s
  have hθ_inv_cont : ContinuousOn (fun s => θ P R s a ε) (Icc a b) := by
    have h := continuousOn_θ_left P R hμ.symm; rwa [uIcc_comm, uIcc_of_le hab] at h
  have hf_ii := intervalIntegrable_θ_mul_μ_mul_q P R hab hpos hμ hθ_inv_cont hq_meas hC
  have hf_oo : IntegrableOn f (Ioo a b) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp hf_ii
  have hu_cont : ContinuousOn u (Icc a b) := by
    have hprim := intervalIntegral.continuousOn_primitive_interval
      (by rw [uIcc_of_le hab]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hf_ii)
    rw [uIcc_of_le hab] at hprim; exact continuousOn_const.add hprim
  have huf_oo := integrableOn_cont_mul_integrable hu_cont hf_oo
  have hθ_cont : ContinuousOn (fun t => θ P R a t ε) (Icc a b) := by
    have h := continuousOn_θ_right P R hμ; rwa [uIcc_of_le hab] at h
  let w : ℝ → ℝ := fun t => 2 * μ P R t ε * (θ P R a t ε) ^ 2
  have hw_oo : IntegrableOn w (Ioo a b) := integrableOn_μ_mul_cont_sq P R hab hpos hμ hθ_cont
  obtain ⟨hint_inner, _, hswap⟩ := fubini_triangle_Ioo_left hw_oo huf_oo
  have hmain : ∫ t in Ioo a b, 2 * μ P R t ε * y t ^ 2 =
      y_a ^ 2 * (1 - (θ P R a b ε) ^ 2) +
        2 * ∫ s in Ioo a b, (u s * f s) * ((θ P R a s ε) ^ 2 - (θ P R a b ε) ^ 2) := by
    rw [setIntegral_congr_fun measurableSet_Ioo
        (g := fun t => y_a ^ 2 * w t + 2 * (w t * ∫ s in Ioo a t, u s * f s)) (fun t ht => by
        have hsq_t := primitive_sq_sub_left ht.1.le
          (hf_oo.mono_set (Ioo_subset_Ioo_right ht.2.le)) y_a
        have hsq_u : u t ^ 2 = y_a ^ 2 + 2 * ∫ s in Ioo a t, u s * f s := by dsimp [u]; linarith
        rw [hy t ⟨ht.1.le, ht.2.le⟩]
        calc 2 * μ P R t ε * (θ P R a t ε * u t) ^ 2 = w t * u t ^ 2 := by dsimp [w]; ring
          _ = y_a ^ 2 * w t + 2 * (w t * ∫ s in Ioo a t, u s * f s) := by rw [hsq_u]; ring),
      integral_add (hw_oo.const_mul _) (hint_inner.const_mul 2), integral_const_mul,
      integral_const_mul, hswap, show ∫ t in Ioo a b, w t = 1 - (θ P R a b ε) ^ 2 by
        simpa [w] using integral_two_mul_μ_mul_θ_right_sq P R le_rfl hab hpos hμ]
    congr 2; exact setIntegral_congr_fun measurableSet_Ioo fun s hs =>
      by rw [integral_two_mul_μ_mul_θ_right_sq P R hs.1.le hs.2.le hpos hμ]
  rw [show y a = y_a by rw [hy a ⟨le_rfl, hab⟩]; simp, hy b ⟨hab, le_rfl⟩]
  exact mild_sq_sub_finish P R hab hpos hμ hq_meas hC ((hθ_cont.mul hu_cont).congr hy) huf_oo
    (fun s _ => by rw [θ_swap P R a s ε, mul_inv_cancel₀ (θ_pos P R a s ε).ne'])
    (fun s hs => hy s ⟨hs.1.le, hs.2.le⟩) hmain (primitive_sq_sub_left hab hf_oo y_a)

/-- Backward characteristic quadratic energy-dissipation identity via Fubini (no differentiability
of `q` required): if `y(t) = θ(t, b) (y_b + ∫_t^b θ(b, s) μ(s) q(s) ds)` on `[a, b]`, then
`(y(a)² - y(b)²) / 2 = ∫_a^b μ(s) (q(s) y(s) - y(s)²) ds`. -/
lemma mild_sq_sub_eq_backward (P : Potential) (R : RelaxationTime) {a b ε : ℝ} (hab : a ≤ b)
    (hpos : ∀ t ∈ Ioo a b, 0 < t ∧ P.W t < ε)
    (hμ : IntervalIntegrable (fun s => μ P R s ε) volume a b)
    {q y : ℝ → ℝ} {y_b : ℝ} (hq_meas : Measurable q)
    (hq_bdd : ∃ C, ∀ s ∈ Ioo a b, |q s| ≤ C)
    (hy : ∀ t ∈ Icc a b,
      y t = θ P R t b ε * (y_b + ∫ s in t..b, θ P R b s ε * μ P R s ε * q s)) :
    (y a ^ 2 - y b ^ 2) / 2 =
      ∫ s in Ioo a b, μ P R s ε * (q s * y s - y s ^ 2) := by
  obtain ⟨C, hC⟩ := hq_bdd
  let f : ℝ → ℝ := fun s => θ P R b s ε * μ P R s ε * q s
  let u : ℝ → ℝ := fun t => y_b + ∫ s in t..b, f s
  have hθ_inv_cont : ContinuousOn (fun s => θ P R b s ε) (Icc a b) := by
    have h := continuousOn_θ_right P R hμ.symm; rwa [uIcc_comm, uIcc_of_le hab] at h
  have hf_ii := intervalIntegrable_θ_mul_μ_mul_q P R hab hpos hμ hθ_inv_cont hq_meas hC
  have hf_oo : IntegrableOn f (Ioo a b) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp hf_ii
  have hu_cont : ContinuousOn u (Icc a b) := by
    have hprim := intervalIntegral.continuousOn_primitive_interval (a := b) (b := a) (f := f)
      (by rw [uIcc_comm, uIcc_of_le hab]
          exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hf_ii)
    rw [uIcc_comm, uIcc_of_le hab] at hprim
    exact continuousOn_const.add
      (hprim.neg.congr fun t _ => by rw [intervalIntegral.integral_symm]; rfl)
  have huf_oo := integrableOn_cont_mul_integrable hu_cont hf_oo
  have hθ_cont : ContinuousOn (fun t => θ P R t b ε) (Icc a b) := by
    have h := continuousOn_θ_left P R hμ; rwa [uIcc_of_le hab] at h
  let w : ℝ → ℝ := fun t => 2 * μ P R t ε * (θ P R t b ε) ^ 2
  have hw_oo : IntegrableOn w (Ioo a b) := integrableOn_μ_mul_cont_sq P R hab hpos hμ hθ_cont
  obtain ⟨_, hint_inner, hswap⟩ := fubini_triangle_Ioo_left huf_oo hw_oo
  have hmain : ∫ t in Ioo a b, 2 * μ P R t ε * y t ^ 2 =
      y_b ^ 2 * (1 - (θ P R a b ε) ^ 2) +
        2 * ∫ s in Ioo a b, (u s * f s) * ((θ P R s b ε) ^ 2 - (θ P R a b ε) ^ 2) := by
    rw [setIntegral_congr_fun measurableSet_Ioo
        (g := fun t => y_b ^ 2 * w t + 2 * (w t * ∫ s in Ioo t b, u s * f s)) (fun t ht => by
        have hsq_t := primitive_sq_sub_right ht.2.le
          (hf_oo.mono_set (Ioo_subset_Ioo_left ht.1.le)) y_b
        have hsq_u : u t ^ 2 = y_b ^ 2 + 2 * ∫ s in Ioo t b, u s * f s := by dsimp [u]; linarith
        rw [hy t ⟨ht.1.le, ht.2.le⟩]
        calc 2 * μ P R t ε * (θ P R t b ε * u t) ^ 2 = w t * u t ^ 2 := by dsimp [w]; ring
          _ = y_b ^ 2 * w t + 2 * (w t * ∫ s in Ioo t b, u s * f s) := by rw [hsq_u]; ring),
      integral_add (hw_oo.const_mul _) (hint_inner.const_mul 2), integral_const_mul,
      integral_const_mul, ← hswap, show ∫ t in Ioo a b, w t = 1 - (θ P R a b ε) ^ 2 by
        simpa [w] using integral_two_mul_μ_mul_θ_left_sq P R hab le_rfl hpos hμ]
    congr 2; exact setIntegral_congr_fun measurableSet_Ioo fun s hs =>
      by rw [integral_two_mul_μ_mul_θ_left_sq P R hs.1.le hs.2.le hpos hμ]
  rw [show y b = y_b by rw [hy b ⟨hab, le_rfl⟩]; simp, hy a ⟨le_rfl, hab⟩]
  exact mild_sq_sub_finish P R hab hpos hμ hq_meas hC ((hθ_cont.mul hu_cont).congr hy) huf_oo
    (fun s _ => by rw [θ_swap P R s b ε, mul_inv_cancel₀ (θ_pos P R s b ε).ne'])
    (fun s hs => hy s ⟨hs.1.le, hs.2.le⟩) hmain (primitive_sq_sub_right hab hf_oo y_b)

/-! ### Main uniqueness theorems (Lemma 1 / `lem-unique`, Section 3.2) -/

private lemma isOpen_charDomain (P : Potential) :
    IsOpen {p : ℝ × ℝ | 0 < p.1 ∧ P.W p.1 < p.2} := by
  rw [isOpen_iff_forall_mem_open]; rintro ⟨ζ, ε⟩ ⟨hζ, hW⟩
  set δ : ℝ := (ε - P.W ζ) / 2
  obtain ⟨U, hU_sub, hU_open, hζU⟩ := mem_nhds_iff.mp (Filter.Eventually.and (Ioi_mem_nhds hζ)
    ((P.continuousAt_W hζ).eventually
      (Iio_mem_nhds (a := P.W ζ + δ) (b := P.W ζ) (by dsimp [δ]; linarith))))
  exact ⟨U ×ˢ Ioi (P.W ζ + δ), fun ⟨_, _⟩ ⟨hx, hy⟩ => ⟨(hU_sub hx).1, lt_trans (hU_sub hx).2 hy⟩,
    hU_open.prod isOpen_Ioi, ⟨hζU, by change P.W ζ + δ < ε; dsimp [δ]; linarith⟩⟩

private lemma continuousOn_μ_charDomain (P : Potential) (R : RelaxationTime) :
    ContinuousOn (fun p : ℝ × ℝ => μ P R p.1 p.2) {p : ℝ × ℝ | 0 < p.1 ∧ P.W p.1 < p.2} := by
  rintro ⟨ζ, ε⟩ ⟨hζ, hW⟩
  rw [show (fun p : ℝ × ℝ => μ P R p.1 p.2) = fun p => (R.τ p.1 * Real.sqrt (2 * (p.2 - P.W p.1)))⁻¹
    from funext fun p => μ_def P R p.1 p.2]
  exact ((((R.continuousAt_τ hζ).comp continuousAt_fst).mul
    (((continuousAt_snd.sub ((P.continuousAt_W hζ).comp continuousAt_fst)).const_mul 2).sqrt)).inv₀
      (mul_pos (R.τ_pos hζ.le) (Real.sqrt_pos.mpr (by dsimp; linarith))).ne').continuousWithinAt

private lemma measurable_char_kernel (P : Potential) (R : RelaxationTime) :
    Measurable (fun p : ℝ × ℝ =>
      if 0 < p.1 ∧ P.W p.1 < p.2 then energyWeight p.2 * μ P R p.1 p.2 else 0) := by
  rw [show (fun p : ℝ × ℝ =>
        if 0 < p.1 ∧ P.W p.1 < p.2 then energyWeight p.2 * μ P R p.1 p.2 else 0) =
      {p : ℝ × ℝ | 0 < p.1 ∧ P.W p.1 < p.2}.indicator (fun p => energyWeight p.2 * μ P R p.1 p.2) by
    ext p; simp [Set.indicator]]
  exact measurable_indicator_of_continuousOn_open (isOpen_charDomain P)
    (((continuous_const.mul (Real.continuous_exp.comp continuous_snd.neg)).continuousOn).mul
      (continuousOn_μ_charDomain P R))

private lemma integrable_char_kernel (P : Potential) (R : RelaxationTime) :
    Integrable (fun p : ℝ × ℝ =>
      if 0 < p.1 ∧ P.W p.1 < p.2 then energyWeight p.2 * μ P R p.1 p.2 else 0)
      (volume.prod volume) := by
  refine (integrable_prod_iff (measurable_char_kernel P R).aestronglyMeasurable).mpr ?_
  have hslice_eq : ∀ ζ > 0,
      (fun ε => if 0 < ζ ∧ P.W ζ < ε then energyWeight ε * μ P R ζ ε else 0) =
        (Ioi (P.W ζ)).indicator (fun ε => (Real.exp (-P.W ζ) / R.τ ζ) *
          (energyMaxwellian P ζ ε / Real.sqrt (2 * (ε - P.W ζ)))) := fun ζ hζ => by
    ext ε; by_cases hε : P.W ζ < ε
    · simp only [Set.indicator, mem_Ioi, hζ, hε, and_self, ↓reduceIte]
      rw [energyWeight_eq_exp_neg_mul_energyMaxwellian P ζ ε, μ_def]; ring
    · simp [Set.indicator, hε]
  refine ⟨Filter.Eventually.of_forall fun ζ => ?_, ?_⟩
  · by_cases hζ : 0 < ζ
    · rw [hslice_eq ζ hζ, integrable_indicator_iff measurableSet_Ioi]
      exact (integrableOn_energyMaxwellian_div_sqrt P ζ).const_mul _
    · simp [hζ]
  · have hnorm_eq : ∀ ζ : ℝ,
        ∫ ε, ‖if 0 < ζ ∧ P.W ζ < ε then energyWeight ε * μ P R ζ ε else 0‖ =
          (Ioi (0 : ℝ)).indicator (fun ζ => Real.exp (-P.W ζ) / (2 * R.τ ζ)) ζ := fun ζ => by
      by_cases hζ : 0 < ζ
      · have hnn : ∀ ε, ‖if 0 < ζ ∧ P.W ζ < ε then energyWeight ε * μ P R ζ ε else 0‖ =
            (Ioi (P.W ζ)).indicator (fun ε => (Real.exp (-P.W ζ) / R.τ ζ) *
              (energyMaxwellian P ζ ε / Real.sqrt (2 * (ε - P.W ζ)))) ε := fun ε => by
          rw [congrFun (hslice_eq ζ hζ) ε]; by_cases hε : P.W ζ < ε
          · simp only [Set.indicator, mem_Ioi, hε, ↓reduceIte]
            exact Real.norm_of_nonneg (mul_nonneg
              (div_nonneg (Real.exp_pos _).le (R.τ_pos hζ.le).le)
              (div_nonneg (energyMaxwellian_pos P ζ ε).le (Real.sqrt_nonneg _)))
          · simp [Set.indicator, hε]
        simp_rw [hnn]; rw [Set.indicator_of_mem (mem_Ioi.mpr hζ),
          integral_indicator measurableSet_Ioi, integral_const_mul,
          integral_energyMaxwellian_div_sqrt P ζ]; ring
      · simp [Set.indicator, hζ]
    simp_rw [hnorm_eq]; rw [integrable_indicator_iff measurableSet_Ioi]
    have hcont2 : ContinuousOn (fun ζ => Real.exp (-P.W ζ) / (2 * R.τ ζ)) (Ioi 0) :=
      (Real.continuous_exp.comp_continuousOn P.continuousOn_W.neg).div
        (continuousOn_const.mul (R.continuousOn_τ.mono fun _ h => le_of_lt h))
        (fun ζ hζ => (mul_pos zero_lt_two (R.τ_pos (le_of_lt hζ))).ne')
    refine (R.integrableOn_inv.const_mul (Real.exp (-P.WMin) / 2)).mono'
      (hcont2.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ζ hζ
    have hζ_pos : 0 < ζ := mem_Ioi.mp hζ; have hτ_pos : 0 < R.τ ζ := R.τ_pos hζ_pos.le
    rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le (by positivity))]
    calc Real.exp (-P.W ζ) / (2 * R.τ ζ) ≤ Real.exp (-P.WMin) / (2 * R.τ ζ) :=
          div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg (P.WMin_le hζ_pos)))
            (by positivity)
      _ = Real.exp (-P.WMin) / 2 * (R.τ ζ)⁻¹ := by ring

private lemma ae_eq_zero_of_char_eq (P : Potential) (R : RelaxationTime)
    {ε : ℝ} (hε : 0 < ε) {q : ℝ → ℝ} {C : ℝ}
    (hq_meas : Measurable q) (hq_bdd : ∀ s > 0, |q s| ≤ C)
    (h_eq_ae : ∀ᵐ ζ ∂(volume.restrict (Ioi (P.ζa ε))),
      (∫ s in Ioi ζ, θ P R ζ s ε * μ P R s ε * q s) = q ζ) :
    ∀ᵐ ζ ∂(volume.restrict (Ioi (P.ζa ε))), q ζ = 0 := by
  set a : ℝ := P.ζa ε
  have ha_pos : 0 < a := P.ζa_pos (lt_trans P.WMin_neg' hε).le
  let h : ℝ → ℝ := fun ζ => ∫ s in Ioi ζ, θ P R ζ s ε * μ P R s ε * q s
  let ψ : ℝ → ℝ := fun s => θ P R a s ε * μ P R s ε * q s
  let V : ℝ → ℝ := fun ζ => ∫ s in Ioi ζ, ψ s
  have hψ_int := integrableOn_Ioi_θ_right_mul_μ_mul_q P R hε le_rfl hq_meas
    (fun s hs => hq_bdd s (lt_trans ha_pos hs))
  have hh_fac : ∀ ζ > a, h ζ = θ P R ζ a ε * V ζ := fun ζ hζ => by
    dsimp [h, V, ψ]; rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun s hs => by
      rw [← θ_mul_θ P R (intervalIntegrable_μ_of_pos P R hε hζ.le le_rfl)
        (intervalIntegrable_μ_of_pos P R hε le_rfl (lt_trans hζ hs).le)]; ring
  have hV_sub : ∀ ζ > a, V ζ = V a - ∫ s in a..ζ, ψ s := fun ζ hζ => by
    have hadd : V a = (∫ s in Ioc a ζ, ψ s) + V ζ := by
      dsimp [V]
      rw [← Ioc_union_Ioi_eq_Ioi hζ.le,
        setIntegral_union (Set.disjoint_left.mpr fun _ (hx : _ ∈ Ioc a ζ) (hy : _ ∈ Ioi ζ) =>
            not_lt.mpr hx.2 hy)
          measurableSet_Ioi (hψ_int.mono_set Ioc_subset_Ioi_self)
          (hψ_int.mono_set (Ioi_subset_Ioi hζ.le))]
    rw [intervalIntegral.integral_of_le hζ.le]; linarith
  have hV_cont : ContinuousOn V (Ioi a) := fun ζ₀ hζ₀ => by
    have hab : a ≤ ζ₀ + 1 := by linarith [mem_Ioi.mp hζ₀]
    have hprim := intervalIntegral.continuousOn_primitive_interval (f := ψ) (a := a) (b := ζ₀ + 1)
      (by rw [uIcc_of_le hab]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp
            ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr
              (hψ_int.mono_set fun _ hs => hs.1)))
    rw [uIcc_of_le hab] at hprim
    have hAt : ContinuousAt (fun ζ => V a - ∫ s in a..ζ, ψ s) ζ₀ :=
      (continuousOn_const.sub hprim).continuousAt (Icc_mem_nhds (mem_Ioi.mp hζ₀) (by linarith))
    exact (hAt.congr (Filter.Eventually.mono (Ioi_mem_nhds (mem_Ioi.mp hζ₀))
      fun ζ hζ => (hV_sub ζ hζ).symm)).continuousWithinAt
  have hθ_cont : ContinuousOn (fun ζ => θ P R ζ a ε) (Ioi a) := fun ζ₀ hζ₀ => by
    have hζ₀_pos : 0 < ζ₀ := lt_trans ha_pos (mem_Ioi.mp hζ₀)
    have hd := hasDerivAt_θ_left P R hζ₀_pos ((P.W_lt_iff_ζa_lt hζ₀_pos hε.le).mpr (mem_Ioi.mp hζ₀))
      (intervalIntegrable_μ_of_pos P R hε (mem_Ioi.mp hζ₀).le le_rfl)
    exact hd.continuousAt.continuousWithinAt
  have hh_cont : ContinuousOn h (Ioi a) :=
    (hθ_cont.mul hV_cont).congr fun ζ hζ => hh_fac ζ (mem_Ioi.mp hζ)
  let ψh : ℝ → ℝ := fun s => θ P R a s ε * μ P R s ε * h s
  have hψ_ae : ψ =ᵐ[volume.restrict (Ioi a)] ψh := by
    filter_upwards [h_eq_ae] with s hs; dsimp [ψ, ψh, h] at hs ⊢; rw [hs]
  have hV_sub_h : ∀ ζ > a, V ζ = V a - ∫ s in a..ζ, ψh s := fun ζ hζ => by
    rw [hV_sub ζ hζ, intervalIntegral.integral_of_le hζ.le, intervalIntegral.integral_of_le hζ.le]
    congr 1; refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hψ_ae] with s hs hs_oc; exact hs hs_oc.1
  have hderiv_h : ∀ ζ₀ ∈ Ioi a, HasDerivAt h 0 ζ₀ := fun ζ₀ hζ₀ => by
    have hζ₀_gt : a < ζ₀ := mem_Ioi.mp hζ₀; have hζ₀_pos : 0 < ζ₀ := lt_trans ha_pos hζ₀_gt
    have hWζ₀ : P.W ζ₀ < ε := (P.W_lt_iff_ζa_lt hζ₀_pos hε.le).mpr hζ₀_gt
    have hθμ_cont : ContinuousOn (fun s => θ P R a s ε * μ P R s ε) (Ioi a) := fun s hs => by
      have hs_pos : 0 < s := lt_trans ha_pos (mem_Ioi.mp hs)
      have hWs : P.W s < ε := (P.W_lt_iff_ζa_lt hs_pos hε.le).mpr (mem_Ioi.mp hs)
      exact ((hasDerivAt_θ_right P R hs_pos hWs
        (intervalIntegrable_μ_of_pos P R hε le_rfl (mem_Ioi.mp hs).le)).continuousAt.mul
        (continuousAt_μ P R hs_pos hWs)).continuousWithinAt
    have hψh_cont : ContinuousOn ψh (Ioi a) := hθμ_cont.mul hh_cont
    have hd_prim := intervalIntegral.integral_hasDerivAt_right
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hζ₀_gt.le).mpr
        ((hψ_int.mono_set Ioc_subset_Ioi_self).congr
          (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hψ_ae)))
      (hψh_cont.stronglyMeasurableAtFilter isOpen_Ioi ζ₀ hζ₀)
      (hψh_cont.continuousAt (Ioi_mem_nhds hζ₀_gt))
    have hd_V : HasDerivAt V (-ψh ζ₀) ζ₀ := by
      have h1 := (hasDerivAt_const ζ₀ (V a)).sub hd_prim; rw [zero_sub] at h1
      exact h1.congr_of_eventuallyEq
        (Filter.Eventually.mono (Ioi_mem_nhds hζ₀_gt) fun ζ hζ => hV_sub_h ζ hζ)
    have hd_h := ((hasDerivAt_θ_left P R hζ₀_pos hWζ₀
      (intervalIntegrable_μ_of_pos P R hε hζ₀_gt.le le_rfl)).mul hd_V).congr_of_eventuallyEq
      (Filter.Eventually.mono (Ioi_mem_nhds hζ₀_gt) fun ζ hζ => hh_fac ζ hζ)
    rwa [show θ P R ζ₀ a ε * μ P R ζ₀ ε * V ζ₀ + θ P R ζ₀ a ε * (-ψh ζ₀) = 0 by
      have hθinv : θ P R ζ₀ a ε * θ P R a ζ₀ ε = 1 := by
        rw [θ_swap P R ζ₀ a ε, mul_inv_cancel₀ (θ_pos P R ζ₀ a ε).ne']
      dsimp [ψh]; rw [hh_fac ζ₀ hζ₀_gt]
      calc θ P R ζ₀ a ε * μ P R ζ₀ ε * V ζ₀ +
            θ P R ζ₀ a ε * -(θ P R a ζ₀ ε * μ P R ζ₀ ε * (θ P R ζ₀ a ε * V ζ₀))
          = (1 - θ P R ζ₀ a ε * θ P R a ζ₀ ε) * (θ P R ζ₀ a ε * μ P R ζ₀ ε * V ζ₀) := by ring
        _ = 0 := by rw [hθinv]; ring] at hd_h
  have hconst : ∀ ζ₁ ∈ Ioi a, ∀ ζ₂ ∈ Ioi a, h ζ₁ = h ζ₂ := fun ζ₁ h₁ ζ₂ h₂ =>
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun ζ hζ => (hderiv_h ζ hζ).differentiableAt.differentiableWithinAt)
      (fun ζ hζ => (hderiv_h ζ hζ).deriv) h₁ h₂
  have htend_h : Tendsto h atTop (𝓝 0) := by
    have htend_int : Tendsto (fun ζ => ∫ s in Ioi ζ, μ P R s ε) atTop (𝓝 0) := by
      have hlog : Tendsto (fun ζ => -Real.log (θInf P R ζ ε)) atTop (𝓝 (-Real.log 1)) :=
        ((Real.continuousAt_log one_ne_zero).tendsto.comp (tendsto_θInf_atTop P R hε)).neg
      rw [Real.log_one, neg_zero] at hlog
      exact hlog.congr fun ζ => by rw [θInf_def, Real.log_exp, neg_neg]
    refine squeeze_zero_norm' ?_ (by simpa using htend_int.const_mul C)
    filter_upwards [eventually_ge_atTop a] with ζ hζ
    have hζ_pos : 0 < ζ := lt_of_lt_of_le ha_pos hζ
    have hint_h := integrableOn_Ioi_θ_right_mul_μ_mul_q P R hε hζ hq_meas
      (fun s hs => hq_bdd s (lt_trans hζ_pos hs))
    calc ‖h ζ‖ ≤ ∫ s in Ioi ζ, ‖θ P R ζ s ε * μ P R s ε * q s‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ s in Ioi ζ, C * μ P R s ε := setIntegral_mono_on hint_h.norm
            (((integrableOn_μ_Ioi P R hε).mono_set (Ioi_subset_Ioi hζ)).const_mul C)
            measurableSet_Ioi fun s hs => by
          have hμ_nn : 0 ≤ μ P R s ε := μ_nonneg P R (lt_trans hζ_pos hs).le
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (θ_pos P R ζ s ε), abs_of_nonneg hμ_nn]
          calc θ P R ζ s ε * μ P R s ε * |q s| ≤ 1 * μ P R s ε * C :=
                mul_le_mul (mul_le_mul_of_nonneg_right (θ_le_one_of_le P R hs.le hζ_pos.le) hμ_nn)
                  (hq_bdd s (lt_trans hζ_pos hs)) (abs_nonneg _) (mul_nonneg zero_le_one hμ_nn)
            _ = C * μ P R s ε := by ring
      _ = C * ∫ s in Ioi ζ, μ P R s ε := integral_const_mul _ _
  have hh_zero : ∀ ζ ∈ Ioi a, h ζ = 0 := fun ζ hζ =>
    tendsto_nhds_unique tendsto_const_nhds
      (htend_h.congr' ((eventually_gt_atTop a).mono fun x hx => (hconst ζ hζ x hx).symm))
  filter_upwards [h_eq_ae, ae_restrict_mem measurableSet_Ioi] with ζ hζ_eq hζ_mem
  dsimp [h] at hh_zero; rw [← hζ_eq, hh_zero ζ hζ_mem]

/-- Zero-boundary uniqueness for (HS-3) (core of Lemma 1 / `lem-unique`): any Maxwellian-bounded
solution of (HS-3) with `F_∞ = 0` vanishes identically on the characteristic domain and has
identically zero density `n(ζ) = 0` for all `ζ > 0`. -/
theorem lem_unique_hs3_zero (P : Potential) (R : RelaxationTime)
    {Fp Fm : ℝ → ℝ → ℝ} {n : ℝ → ℝ} (hsol : IsSolutionHS3 P R 0 Fp Fm n)
    (hbdd : ∃ C, ∀ ζ > 0, ∀ ε > P.W ζ,
      |Fp ζ ε| ≤ C * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-ε) ∧
      |Fm ζ ε| ≤ C * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-ε)) :
    (∀ ζ > 0, n ζ = 0) ∧
    (∀ ε > P.WMin, ε ≠ 0 → ∀ ζ, P.ζa ε ≤ ζ → (ε < 0 → ζ ≤ P.ζb ε) →
      Fp ζ ε = 0 ∧ Fm ζ ε = 0) := by
  obtain ⟨C_raw, hC_raw⟩ := hbdd; set C : ℝ := max C_raw 0; have hC : 0 ≤ C := le_max_right _ _
  have hB := energyWeight_bound_max hC_raw
  let gp : ℝ → ℝ → ℝ := fun ζ ε => Fp ζ ε / energyWeight ε
  let gm : ℝ → ℝ → ℝ := fun ζ ε => Fm ζ ε / energyWeight ε
  let q : ℝ → ℝ := fun s => n s * (if 0 < s then Real.exp (P.W s) else 0)
  have hq_meas : Measurable q := hsol.measurable_n.mul (measurable_exp_W P)
  have hq_bdd : ∀ s > 0, |q s| ≤ C := fun s hs => abs_q_le_of_hs3 hsol hB hs
  have hgp_bdd : ∀ ζ > 0, ∀ ε > P.W ζ, |gp ζ ε| ≤ C := fun ζ hζ ε hε => by
    dsimp [gp]; rw [abs_div, abs_of_pos (energyWeight_pos ε), div_le_iff₀ (energyWeight_pos ε)]
    exact (hB ζ hζ ε hε).1
  have hgm_bdd : ∀ ζ > 0, ∀ ε > P.W ζ, |gm ζ ε| ≤ C := fun ζ hζ ε hε => by
    dsimp [gm]; rw [abs_div, abs_of_pos (energyWeight_pos ε), div_le_iff₀ (energyWeight_pos ε)]
    exact (hB ζ hζ ε hε).2
  have hmeas_w : Measurable (fun p : ℝ × ℝ => energyWeight p.2) :=
    measurable_const.mul (Real.continuous_exp.measurable.comp measurable_snd.neg)
  have hmeas_gp : Measurable (fun p : ℝ × ℝ => gp p.1 p.2) := hsol.measurable_Fplus.div hmeas_w
  have hmeas_gm : Measurable (fun p : ℝ × ℝ => gm p.1 p.2) := hsol.measurable_Fminus.div hmeas_w
  have hmeas_gp_s : ∀ ε, Measurable (fun s => gp s ε) := fun ε =>
    hmeas_gp.comp (measurable_id.prodMk measurable_const)
  have hmeas_gm_s : ∀ ε, Measurable (fun s => gm s ε) := fun ε =>
    hmeas_gm.comp (measurable_id.prodMk measurable_const)
  have hdiv : ∀ {c s ε : ℝ}, 0 < s →
      c * μ P R s ε * n s * energyMaxwellian P s ε / energyWeight ε = c * μ P R s ε * q s := by
    intro c s ε hs; dsimp [q]
    simp only [hs, ↓reduceIte, energyMaxwellian_eq_exp_mul_energyWeight]
    have hne := (energyWeight_pos ε).ne'; field_simp [hne]
  have hgp_mild : ∀ ε > P.WMin, ε ≠ 0 → ∀ ζ, P.ζa ε ≤ ζ → (ε < 0 → ζ ≤ P.ζb ε) →
      gp ζ ε = θ P R (P.ζa ε) ζ ε *
        (gm (P.ζa ε) ε + ∫ s in P.ζa ε..ζ, θ P R s (P.ζa ε) ε * μ P R s ε * q s) := by
    intro ε hε hε0 ζ hζa hζb; dsimp [gp, gm]
    rw [hsol.mild_plus ε hε hε0 ζ hζa hζb, mul_div_assoc, add_div, ← intervalIntegral.integral_div]
    congr 2; exact intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs =>
      hdiv (lt_trans (P.ζa_pos hε.le) (by rwa [uIoc_of_le hζa] at hs : s ∈ Ioc _ _).1))
  have hgm_mild_neg : ∀ ε, P.WMin < ε → ε < 0 → ∀ ζ ∈ Icc (P.ζa ε) (P.ζb ε),
      gm ζ ε = θ P R ζ (P.ζb ε) ε *
        (gp (P.ζb ε) ε + ∫ s in ζ..P.ζb ε, θ P R (P.ζb ε) s ε * μ P R s ε * q s) := by
    intro ε hε_lo hε_hi ζ hζ; dsimp [gp, gm]
    rw [hsol.mild_minus_neg ε hε_lo hε_hi ζ hζ, mul_div_assoc, add_div,
      ← intervalIntegral.integral_div]
    congr 2; exact intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs =>
      hdiv (lt_trans (P.ζa_pos hε_lo.le) (lt_of_le_of_lt hζ.1
        (by rwa [uIoc_of_le hζ.2] at hs : s ∈ Ioc _ _).1)))
  have hgm_mild_pos : ∀ ε > 0, ∀ ζ, P.ζa ε ≤ ζ →
      gm ζ ε = ∫ s in Ioi ζ, θ P R ζ s ε * μ P R s ε * q s := by
    intro ε hε ζ hζa; dsimp [gm]
    rw [hsol.mild_minus_pos ε hε ζ hζa]
    simp only [Pi.zero_apply, mul_zero, zero_add, ← integral_div]
    exact setIntegral_congr_fun measurableSet_Ioi fun s hs =>
      hdiv (lt_trans (lt_of_lt_of_le (P.ζa_pos (lt_trans P.WMin_neg' hε).le) hζa) hs)
  have habs_quad : ∀ x y : ℝ, |x| ≤ C → |y| ≤ C → |x * y - y ^ 2| ≤ 2 * C ^ 2 := fun x y hx hy => by
    have h1 := abs_sub (x * y) (y ^ 2); rw [abs_mul, abs_pow] at h1
    nlinarith [abs_nonneg x, abs_nonneg y]
  have habs_H : ∀ x y z : ℝ, |x| ≤ C → |y| ≤ C → |z| ≤ C →
      |x * (y + z) - y ^ 2 - z ^ 2| ≤ 4 * C ^ 2 := fun x y z hx hy hz => by
    rw [show x * (y + z) - y ^ 2 - z ^ 2 = (x * y - y ^ 2) + (x * z - z ^ 2) by ring]
    linarith [abs_add_le (x * y - y ^ 2) (x * z - z ^ 2), habs_quad x y hx hy, habs_quad x z hx hz]
  have hpair_int : ∀ {a b ε : ℝ}, a ≤ b → (∀ t ∈ Ioo a b, 0 < t ∧ P.W t < ε) →
      IntervalIntegrable (fun s => μ P R s ε) volume a b →
      IntegrableOn (fun s => μ P R s ε * (q s * gp s ε - gp s ε ^ 2)) (Ioo a b) ∧
      IntegrableOn (fun s => μ P R s ε * (q s * gm s ε - gm s ε ^ 2)) (Ioo a b) :=
    fun {a b ε} hab hpos hμ =>
      ⟨integrableOn_μ_mul_bdd P R hab hpos hμ (h := fun s => q s * gp s ε - gp s ε ^ 2)
        ((hq_meas.mul (hmeas_gp_s ε)).sub ((hmeas_gp_s ε).pow_const 2)).aestronglyMeasurable
        (M := 2 * C ^ 2) fun s hs => habs_quad _ _ (hq_bdd s (hpos s hs).1)
          (hgp_bdd s (hpos s hs).1 ε (hpos s hs).2),
       integrableOn_μ_mul_bdd P R hab hpos hμ (h := fun s => q s * gm s ε - gm s ε ^ 2)
        ((hq_meas.mul (hmeas_gm_s ε)).sub ((hmeas_gm_s ε).pow_const 2)).aestronglyMeasurable
        (M := 2 * C ^ 2) fun s hs => habs_quad _ _ (hq_bdd s (hpos s hs).1)
          (hgm_bdd s (hpos s hs).1 ε (hpos s hs).2)⟩
  -- Step 1a: Trapped characteristics (`W_min < ε < 0`): integral equals `0`.
  have hchar_neg : ∀ ε, P.WMin < ε → ε < 0 →
      0 = ∫ s in Ioo (P.ζa ε) (P.ζb ε),
        μ P R s ε * (q s * (gp s ε + gm s ε) - gp s ε ^ 2 - gm s ε ^ 2) := fun ε hε_lo hε_hi => by
    set a := P.ζa ε; set b := P.ζb ε; have hab : a ≤ b := (P.ζa_lt_ζb hε_lo hε_hi).le
    have hpos : ∀ t ∈ Ioo a b, 0 < t ∧ P.W t < ε := fun t ht =>
      ⟨lt_trans (P.ζa_pos hε_lo.le) ht.1,
        (P.W_lt_iff_mem_Ioo (lt_trans (P.ζa_pos hε_lo.le) ht.1) hε_lo hε_hi).mpr ht⟩
    have hμ := intervalIntegrable_μ_of_neg P R hε_lo hε_hi ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
    obtain ⟨hint_p, hint_m⟩ := hpair_int hab hpos hμ
    rw [show (0 : ℝ) = (gp b ε ^ 2 - gp a ε ^ 2) / 2 + (gm a ε ^ 2 - gm b ε ^ 2) / 2 by
        have h1 : gp a ε = gm a ε := by dsimp [gp, gm]; rw [hsol.bc_ζa ε hε_lo hε_hi.ne]
        have h2 : gm b ε = gp b ε := by dsimp [gp, gm]; rw [hsol.bc_ζb ε hε_lo hε_hi]
        rw [h1, h2]; ring,
      mild_sq_sub_eq_forward P R hab hpos hμ hq_meas ⟨C, fun s hs => hq_bdd s (hpos s hs).1⟩
        (fun t ht => hgp_mild ε hε_lo hε_hi.ne t ht.1 fun _ => ht.2),
      mild_sq_sub_eq_backward P R hab hpos hμ hq_meas ⟨C, fun s hs => hq_bdd s (hpos s hs).1⟩
        (fun t ht => hgm_mild_neg ε hε_lo hε_hi t ht), ← integral_add hint_p hint_m]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ => by ring
  -- Step 1b: Free characteristics (`ε > 0`): integral is `≥ 0`.
  have hchar_pos : ∀ ε > 0,
      0 ≤ ∫ s in Ioi (P.ζa ε),
        μ P R s ε * (q s * (gp s ε + gm s ε) - gp s ε ^ 2 - gm s ε ^ 2) := fun ε hε => by
    set a := P.ζa ε; have hε_lo : P.WMin < ε := lt_trans P.WMin_neg' hε
    have ha_pos : 0 < a := P.ζa_pos hε_lo.le
    let Φ : ℝ → ℝ := fun s => μ P R s ε * (q s * (gp s ε + gm s ε) - gp s ε ^ 2 - gm s ε ^ 2)
    have hΦ_int : IntegrableOn Φ (Ioi a) := by
      have hcont_μ : ContinuousOn (fun s => μ P R s ε) (Ioi a) := fun s hs =>
        (continuousAt_μ P R (lt_trans ha_pos hs)
          ((P.W_lt_iff_ζa_lt (lt_trans ha_pos hs) hε.le).mpr hs)).continuousWithinAt
      refine ((integrableOn_μ_Ioi P R hε).const_mul (4 * C ^ 2)).mono'
        ((hcont_μ.aestronglyMeasurable measurableSet_Ioi).mul
          (((hq_meas.mul ((hmeas_gp_s ε).add (hmeas_gm_s ε))).sub
            ((hmeas_gp_s ε).pow_const 2)).sub ((hmeas_gm_s ε).pow_const 2)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs_pos : 0 < s := lt_trans ha_pos hs
      have hWs : P.W s < ε := (P.W_lt_iff_ζa_lt hs_pos hε.le).mpr hs
      have hμ_nn : 0 ≤ μ P R s ε := μ_nonneg P R hs_pos.le
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hμ_nn]
      nlinarith [habs_H (q s) (gp s ε) (gm s ε) (hq_bdd s hs_pos)
        (hgp_bdd s hs_pos ε hWs) (hgm_bdd s hs_pos ε hWs)]
    have hstep_b : ∀ b ≥ a, -(gm b ε ^ 2) / 2 ≤ ∫ s in a..b, Φ s := fun b hab => by
      have hpos : ∀ t ∈ Ioo a b, 0 < t ∧ P.W t < ε := fun t ht =>
        ⟨lt_trans ha_pos ht.1, (P.W_lt_iff_ζa_lt (lt_trans ha_pos ht.1) hε.le).mpr ht.1⟩
      have hμ := intervalIntegrable_μ_of_pos P R hε le_rfl hab
      have hfwd := mild_sq_sub_eq_forward P R hab hpos hμ hq_meas
        ⟨C, fun s hs => hq_bdd s (hpos s hs).1⟩
        (fun t ht => hgp_mild ε hε_lo hε.ne' t ht.1 fun hneg => absurd hneg (not_lt.mpr hε.le))
      have hbwd := mild_sq_sub_eq_backward P R hab hpos hμ (y := fun t => gm t ε) (y_b := gm b ε)
        hq_meas ⟨C, fun s hs => hq_bdd s (hpos s hs).1⟩ fun t ht => by
          rw [hgm_mild_pos ε hε t ht.1, hgm_mild_pos ε hε b hab]
          have hint_t := integrableOn_Ioi_θ_right_mul_μ_mul_q P R hε ht.1 hq_meas
            (fun s hs => hq_bdd s (lt_trans (lt_of_lt_of_le ha_pos ht.1) hs))
          rw [← Ioc_union_Ioi_eq_Ioi ht.2,
            setIntegral_union (Set.disjoint_left.mpr fun _ (hx : _ ∈ Ioc t b) (hy : _ ∈ Ioi b) =>
                not_lt.mpr hx.2 hy)
              measurableSet_Ioi (hint_t.mono_set Ioc_subset_Ioi_self)
              (hint_t.mono_set (Ioi_subset_Ioi ht.2)), mul_add, ← integral_const_mul,
            intervalIntegral.integral_of_le ht.2, ← integral_const_mul, add_comm]
          congr 1
          · exact setIntegral_congr_fun measurableSet_Ioi fun s hs => by
              rw [← θ_mul_θ P R (intervalIntegrable_μ_of_pos P R hε ht.1 hab)
                (intervalIntegrable_μ_of_pos P R hε hab (le_trans hab hs.le))]; ring
          · exact setIntegral_congr_fun measurableSet_Ioc fun s hs => by
              rw [← θ_mul_θ P R (intervalIntegrable_μ_of_pos P R hε ht.1 hab)
                (intervalIntegrable_μ_of_pos P R hε hab (le_trans ht.1 hs.1.le))]; ring
      obtain ⟨hint_p, hint_m⟩ := hpair_int hab hpos hμ
      have hbc_a : gp a ε = gm a ε := by dsimp [gp, gm]; rw [hsol.bc_ζa ε hε_lo hε.ne']
      have hadd_eq : (gp b ε ^ 2 - gm b ε ^ 2) / 2 = ∫ s in a..b, Φ s := by
        rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
          show (gp b ε ^ 2 - gm b ε ^ 2) / 2 =
            (gp b ε ^ 2 - gp a ε ^ 2) / 2 + (gm a ε ^ 2 - gm b ε ^ 2) / 2 by rw [hbc_a]; ring,
          hfwd, hbwd, ← integral_add hint_p hint_m]
        exact setIntegral_congr_fun measurableSet_Ioo fun _ _ => by dsimp [Φ]; ring
      rw [← hadd_eq]; nlinarith [sq_nonneg (gp b ε)]
    have htend_lhs : Tendsto (fun b => -(gm b ε ^ 2) / 2) atTop (𝓝 0) := by
      have h1 := (hsol.bc_inf ε hε).div_const (energyWeight ε)
      simp only [Pi.zero_apply, zero_div] at h1
      simpa [gm] using (h1.pow 2).neg.div_const 2
    exact le_of_tendsto_of_tendsto htend_lhs
      (intervalIntegral_tendsto_integral_Ioi a hΦ_int tendsto_id)
      ((eventually_ge_atTop a).mono fun b hb => hstep_b b hb)
  -- Step 2 & 3: Global Fubini identity and variance vanishing via `H + G`.
  let H : ℝ × ℝ → ℝ := fun p => if 0 < p.1 ∧ P.W p.1 < p.2 then
    energyWeight p.2 * μ P R p.1 p.2 *
      (q p.1 * (gp p.1 p.2 + gm p.1 p.2) - gp p.1 p.2 ^ 2 - gm p.1 p.2 ^ 2) else 0
  let G : ℝ × ℝ → ℝ := fun p => if 0 < p.1 ∧ P.W p.1 < p.2 then
    energyWeight p.2 * μ P R p.1 p.2 *
      ((gp p.1 p.2 - q p.1) ^ 2 + (gm p.1 p.2 - q p.1) ^ 2) else 0
  have hmeas_G : Measurable G := by
    rw [show G = fun p =>
        (if 0 < p.1 ∧ P.W p.1 < p.2 then energyWeight p.2 * μ P R p.1 p.2 else 0) *
          ((gp p.1 p.2 - q p.1) ^ 2 + (gm p.1 p.2 - q p.1) ^ 2) by
      ext p; dsimp [G]; split_ifs <;> ring]
    exact (measurable_char_kernel P R).mul
      (((hmeas_gp.sub (hq_meas.comp measurable_fst)).pow_const 2).add
        ((hmeas_gm.sub (hq_meas.comp measurable_fst)).pow_const 2))
  have hH_int : Integrable H (volume.prod volume) := by
    have hmeas_H : Measurable H := by
      rw [show H = fun p =>
          (if 0 < p.1 ∧ P.W p.1 < p.2 then energyWeight p.2 * μ P R p.1 p.2 else 0) *
            (q p.1 * (gp p.1 p.2 + gm p.1 p.2) - gp p.1 p.2 ^ 2 - gm p.1 p.2 ^ 2) by
        ext p; dsimp [H]; split_ifs <;> ring]
      exact (measurable_char_kernel P R).mul
        ((((hq_meas.comp measurable_fst).mul (hmeas_gp.add hmeas_gm)).sub
          (hmeas_gp.pow_const 2)).sub (hmeas_gm.pow_const 2))
    refine ((integrable_char_kernel P R).const_mul (4 * C ^ 2)).mono'
      hmeas_H.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    dsimp [H]; split_ifs with hp
    · have hkw_nn : 0 ≤ energyWeight p.2 * μ P R p.1 p.2 :=
        mul_nonneg (energyWeight_pos p.2).le (μ_nonneg P R hp.1.le)
      rw [abs_mul, abs_of_nonneg hkw_nn]
      nlinarith [habs_H (q p.1) (gp p.1 p.2) (gm p.1 p.2) (hq_bdd p.1 hp.1)
        (hgp_bdd p.1 hp.1 p.2 hp.2) (hgm_bdd p.1 hp.1 p.2 hp.2)]
    · simp
  have hG_int : Integrable G (volume.prod volume) := by
    refine ((integrable_char_kernel P R).const_mul (8 * C ^ 2)).mono'
      hmeas_G.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    dsimp [G]; split_ifs with hp
    · have hkw_nn : 0 ≤ energyWeight p.2 * μ P R p.1 p.2 :=
        mul_nonneg (energyWeight_pos p.2).le (μ_nonneg P R hp.1.le)
      have hsq : ∀ x : ℝ, |x| ≤ C → (x - q p.1) ^ 2 ≤ (2 * C) ^ 2 := fun x hx =>
        sq_le_sq.mpr (by rw [abs_of_nonneg (a := 2 * C) (by linarith)]
                         linarith [abs_sub x (q p.1), hq_bdd p.1 hp.1])
      rw [abs_of_nonneg (mul_nonneg hkw_nn (by positivity))]
      nlinarith [hsq _ (hgp_bdd p.1 hp.1 p.2 hp.2), hsq _ (hgm_bdd p.1 hp.1 p.2 hp.2)]
    · simp
  have hH_total_nonneg : 0 ≤ ∫ p, H p ∂(volume.prod volume) := by
    rw [integral_prod H hH_int, integral_integral_swap hH_int]
    refine integral_nonneg_of_ae ?_
    filter_upwards [(by rw [ae_iff]; simp : ∀ᵐ ε : ℝ ∂volume, ε ≠ 0)] with ε hε0
    have hind_H : ∀ {S : Set ℝ}, (∀ ζ, (0 < ζ ∧ P.W ζ < ε) ↔ ζ ∈ S) →
        (fun ζ => H (ζ, ε)) = S.indicator (fun ζ => energyWeight ε *
          (μ P R ζ ε * (q ζ * (gp ζ ε + gm ζ ε) - gp ζ ε ^ 2 - gm ζ ε ^ 2))) := fun {S} hiff => by
      ext ζ; dsimp [H, Set.indicator]
      by_cases h : 0 < ζ ∧ P.W ζ < ε
      · simp [h, (hiff ζ).mp h]; ring
      · simp [h, show ζ ∉ S from fun hm => h ((hiff ζ).mpr hm)]
    by_cases hlo : ε ≤ P.WMin
    · have hzero : ∀ ζ, H (ζ, ε) = 0 := fun ζ => by
        dsimp [H]; split_ifs with h
        · exfalso; linarith [P.WMin_le h.1]
        · rfl
      simp [hzero]
    · push Not at hlo
      rcases lt_or_gt_of_ne hε0 with hneg | hpos_ε
      · rw [hind_H (S := Ioo (P.ζa ε) (P.ζb ε)) (fun ζ =>
            ⟨fun ⟨h1, h2⟩ => (P.W_lt_iff_mem_Ioo h1 hlo hneg).mp h2,
             fun hm => ⟨lt_trans (P.ζa_pos hlo.le) hm.1,
               (P.W_lt_iff_mem_Ioo (lt_trans (P.ζa_pos hlo.le) hm.1) hlo hneg).mpr hm⟩⟩),
          integral_indicator measurableSet_Ioo, integral_const_mul,
          ← hchar_neg ε hlo hneg, mul_zero]; exact le_rfl
      · rw [hind_H (S := Ioi (P.ζa ε)) (fun ζ =>
            ⟨fun ⟨h1, h2⟩ => (P.W_lt_iff_ζa_lt h1 hpos_ε.le).mp h2,
             fun hm => ⟨lt_trans (P.ζa_pos hlo.le) hm,
               (P.W_lt_iff_ζa_lt (lt_trans (P.ζa_pos hlo.le) hm) hpos_ε.le).mpr hm⟩⟩),
          integral_indicator measurableSet_Ioi, integral_const_mul]
        exact mul_nonneg (energyWeight_pos ε).le (hchar_pos ε hpos_ε)
  have hHG_zero : ∫ p, (H p + G p) ∂(volume.prod volume) = 0 := by
    rw [integral_prod (fun p => H p + G p) (hH_int.add hG_int)]
    have hslice0 : ∀ ζ : ℝ, ∫ ε, (H (ζ, ε) + G (ζ, ε)) = 0 := fun ζ => by
      by_cases hζ : 0 < ζ
      · let wM : ℝ → ℝ := fun ε => energyMaxwellian P ζ ε / Real.sqrt (2 * (ε - P.W ζ))
        have hwM_int := integrableOn_energyMaxwellian_div_sqrt P ζ
        have hind : (fun ε => H (ζ, ε) + G (ζ, ε)) =
            (Ioi (P.W ζ)).indicator (fun ε => (Real.exp (-P.W ζ) / R.τ ζ) *
              ((2 * q ζ ^ 2) * wM ε - q ζ * (wM ε * (gp ζ ε + gm ζ ε)))) := by
          ext ε; dsimp [H, G, wM, Set.indicator]; by_cases hε : P.W ζ < ε
          · simp only [hζ, hε, and_self, mem_Ioi, ↓reduceIte]
            rw [energyWeight_eq_exp_neg_mul_energyMaxwellian P ζ ε, μ_def]; ring
          · simp [hε]
        have hq_int : q ζ = ∫ ε in Ioi (P.W ζ), wM ε * (gp ζ ε + gm ζ ε) := by
          dsimp [q]; simp only [hζ, ↓reduceIte]
          rw [hsol.density_eq ζ hζ, mul_comm, ← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun ε _ => ?_
          dsimp [wM, gp, gm]; rw [energyMaxwellian_eq_exp_mul_energyWeight]
          have hne := (energyWeight_pos ε).ne'; field_simp [hne]; ring
        have hint_sum : IntegrableOn (fun ε => wM ε * (gp ζ ε + gm ζ ε)) (Ioi (P.W ζ)) := by
          refine (hwM_int.const_mul (2 * C)).mono'
            (hwM_int.aestronglyMeasurable.mul
              ((hmeas_gp.comp (measurable_const.prodMk measurable_id)).add
                (hmeas_gm.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with ε hε
          have hwM_nn : 0 ≤ wM ε := div_nonneg (energyMaxwellian_pos P ζ ε).le (Real.sqrt_nonneg _)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hwM_nn]
          nlinarith [abs_add_le (gp ζ ε) (gm ζ ε), hgp_bdd ζ hζ ε hε, hgm_bdd ζ hζ ε hε]
        rw [hind, integral_indicator measurableSet_Ioi, integral_const_mul,
          integral_sub (hwM_int.const_mul _) (hint_sum.const_mul _),
          integral_const_mul, integral_const_mul, ← hq_int,
          show ∫ ε in Ioi (P.W ζ), wM ε = 1 / 2 from integral_energyMaxwellian_div_sqrt P ζ]; ring
      · simp [H, G, hζ]
    simp_rw [hslice0]; exact integral_zero _ _
  have hG_nonneg : 0 ≤ G := fun p => by
    dsimp [G]; split_ifs with hp
    · exact mul_nonneg (mul_nonneg (energyWeight_pos p.2).le (μ_nonneg P R hp.1.le)) (by positivity)
    · exact le_rfl
  have hG_ae_zero : G =ᵐ[volume.prod volume] 0 := by
    refine (integral_eq_zero_iff_of_nonneg hG_nonneg hG_int).mp ?_
    have hadd := integral_add hH_int hG_int
    linarith [integral_nonneg (μ := volume.prod volume) hG_nonneg]
  -- Step 4 & 5: For a.e. `ε > 0`, `q = 0` a.e. on `Ioi (P.ζa ε)`, hence `n = 0` a.e. on `Ioi 0`.
  have hG_ae_swap : ∀ᵐ ε ∂volume, ∀ᵐ ζ ∂volume, G (ζ, ε) = 0 :=
    Measure.ae_ae_of_ae_prod ((ae_map_iff measurable_swap.aemeasurable
      (measurableSet_eq_fun hmeas_G measurable_const)).mp
      ((Measure.prod_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).symm ▸
        hG_ae_zero))
  have hq_zero_on : ∀ k : ℕ, ∀ᵐ ζ ∂(volume.restrict (Ioi (1 / ((k : ℝ) + 1)))), q ζ = 0 := by
    intro k; set δ : ℝ := min (1 / ((k : ℝ) + 1)) P.ζMin
    have hδ_pos : 0 < δ := lt_min (by positivity) P.ζMin_pos; set M : ℝ := max 0 (P.W δ)
    have hex : ∃ ε ∈ Ioi M, ∀ᵐ ζ ∂volume, G (ζ, ε) = 0 := by
      by_contra hall
      have hle := measure_mono (μ := volume)
        (show Ioi M ⊆ {ε | ¬ ∀ᵐ ζ ∂volume, G (ζ, ε) = 0} from fun ε hε hgood => hall ⟨ε, hε, hgood⟩)
      rw [Real.volume_Ioi, ae_iff.mp hG_ae_swap] at hle; simp at hle
    obtain ⟨ε, hε_gt, hε_ae⟩ := hex; have hε_pos : 0 < ε := lt_of_le_of_lt (le_max_left _ _) hε_gt
    have hζa_le : P.ζa ε ≤ 1 / ((k : ℝ) + 1) :=
      le_trans ((P.W_lt_iff_ζa_lt hδ_pos hε_pos.le).mp (lt_of_le_of_lt (le_max_right _ _) hε_gt)).le
        (min_le_left _ _)
    have hgm_eq_ae : ∀ᵐ ζ ∂(volume.restrict (Ioi (P.ζa ε))),
        (∫ s in Ioi ζ, θ P R ζ s ε * μ P R s ε * q s) = q ζ := by
      filter_upwards [ae_restrict_of_ae (s := Ioi (P.ζa ε)) hε_ae,
        ae_restrict_mem measurableSet_Ioi] with ζ hG0 hζ_mem
      have hζ_pos : 0 < ζ := lt_trans (P.ζa_pos (lt_trans P.WMin_neg' hε_pos).le) hζ_mem
      have hWζ : P.W ζ < ε := (P.W_lt_iff_ζa_lt hζ_pos hε_pos.le).mpr hζ_mem
      dsimp [G] at hG0; simp only [hζ_pos, hWζ, and_self, ↓reduceIte] at hG0
      have hsq_sum := (mul_eq_zero.mp hG0).resolve_left
        (mul_pos (energyWeight_pos ε) (μ_pos P R hζ_pos.le hWζ)).ne'
      rw [← hgm_mild_pos ε hε_pos ζ hζ_mem.le]
      nlinarith [sq_nonneg (gp ζ ε - q ζ), sq_nonneg (gm ζ ε - q ζ)]
    exact ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi hζa_le)
      (ae_eq_zero_of_char_eq P R hε_pos hq_meas hq_bdd hgm_eq_ae)
  have hn_ae_zero : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), n s = 0 := by
    have hunion : Ioi (0 : ℝ) = ⋃ k : ℕ, Ioi (1 / ((k : ℝ) + 1)) := by
      ext x; simp only [mem_Ioi, mem_iUnion]
      refine ⟨fun hx => ?_, fun ⟨_, hk⟩ => lt_trans (by positivity) hk⟩
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / x)
      exact ⟨k, by rw [div_lt_iff₀ (by positivity)]
                   linarith [(div_lt_iff₀ hx).mp (by linarith : 1 / x < (k : ℝ) + 1)]⟩
    have hq_ae_all : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), q s = 0 := by
      rw [hunion, ae_restrict_iff' (MeasurableSet.iUnion fun _ => measurableSet_Ioi)]
      filter_upwards
        [ae_all_iff.mpr fun k => (ae_restrict_iff' measurableSet_Ioi).mp (hq_zero_on k)]
        with s hs hs_mem
      obtain ⟨k, hk⟩ := mem_iUnion.mp hs_mem; exact hs k hk
    filter_upwards [hq_ae_all, ae_restrict_mem measurableSet_Ioi] with s hs hs_pos
    dsimp [q] at hs; simp only [mem_Ioi.mp hs_pos, ↓reduceIte] at hs
    exact (mul_eq_zero.mp hs).resolve_right (Real.exp_pos _).ne'
  -- Step 6: Substitute `n = 0` a.e. back into the mild equations and density equation.
  have hzero_set : ∀ {S : Set ℝ} {g : ℝ → ℝ}, S ⊆ Ioi (0 : ℝ) → ∫ s in S, g s * n s = 0 :=
    fun hsub => integral_eq_zero_of_ae (by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hn_ae_zero] with s hs; simp [hs])
  have hF_zero : ∀ ε > P.WMin, ε ≠ 0 → ∀ ζ, P.ζa ε ≤ ζ → (ε < 0 → ζ ≤ P.ζb ε) →
      Fp ζ ε = 0 ∧ Fm ζ ε = 0 := by
    intro ε hε hε0 ζ hζa hζb; have hζa_pos : 0 < P.ζa ε := P.ζa_pos hε.le
    rcases lt_or_gt_of_ne hε0 with hneg | hpos_ε
    · set a := P.ζa ε; set b := P.ζb ε; have hab : a < b := P.ζa_lt_ζb hε hneg
      have hint_p0 : ∀ t ∈ Icc a b,
          ∫ s in a..t, θ P R s a ε * μ P R s ε * n s * energyMaxwellian P s ε = 0 := fun t ht => by
        rw [intervalIntegral.integral_of_le ht.1]
        simpa [mul_assoc, mul_comm, mul_left_comm] using
          hzero_set (g := fun s => θ P R s a ε * μ P R s ε * energyMaxwellian P s ε)
            (fun s (hs : s ∈ Ioc a t) => lt_trans hζa_pos hs.1)
      have hint_m0 : ∀ t ∈ Icc a b,
          ∫ s in t..b, θ P R b s ε * μ P R s ε * n s * energyMaxwellian P s ε = 0 := fun t ht => by
        rw [intervalIntegral.integral_of_le ht.2]
        simpa [mul_assoc, mul_comm, mul_left_comm] using
          hzero_set (g := fun s => θ P R b s ε * μ P R s ε * energyMaxwellian P s ε)
            (fun s (hs : s ∈ Ioc t b) => lt_trans (lt_of_lt_of_le hζa_pos ht.1) hs.1)
      have hFp_b : Fp b ε = θ P R a b ε * Fm a ε := by
        have h := hsol.mild_plus ε hε hε0 b hab.le (fun _ => le_rfl)
        rwa [hint_p0 b ⟨hab.le, le_rfl⟩, add_zero] at h
      have hFm_a : Fm a ε = θ P R a b ε * Fp b ε := by
        have h := hsol.mild_minus_neg ε hε hneg a ⟨le_rfl, hab.le⟩
        rwa [hint_m0 a ⟨le_rfl, hab.le⟩, add_zero] at h
      have hθ_lt := θ_lt_one_of_neg P R hε hneg le_rfl le_rfl hab; have hθ_pos := θ_pos P R a b ε
      have hFm_a0 : Fm a ε = 0 :=
        (mul_eq_zero.mp (by rw [hFp_b] at hFm_a; linarith :
          (1 - (θ P R a b ε) ^ 2) * Fm a ε = 0)).resolve_left (by nlinarith)
      have hFp_b0 : Fp b ε = 0 := by rw [hFp_b, hFm_a0, mul_zero]
      have hζ_mem : ζ ∈ Icc a b := ⟨hζa, hζb hneg⟩
      exact ⟨by rw [hsol.mild_plus ε hε hε0 ζ hζa hζb, hint_p0 ζ hζ_mem, hFm_a0, add_zero,
            mul_zero],
        by rw [hsol.mild_minus_neg ε hε hneg ζ hζ_mem, hint_m0 ζ hζ_mem, hFp_b0, add_zero,
          mul_zero]⟩
    · have hFm_zero_all : ∀ t ≥ P.ζa ε, Fm t ε = 0 := fun t ht => by
        rw [hsol.mild_minus_pos ε hpos_ε t ht]; simp only [Pi.zero_apply, mul_zero, zero_add]
        simpa [mul_assoc, mul_comm, mul_left_comm] using
          hzero_set (g := fun s => θ P R t s ε * μ P R s ε * energyMaxwellian P s ε)
            (Ioi_subset_Ioi (lt_of_lt_of_le hζa_pos ht).le)
      refine ⟨?_, hFm_zero_all ζ hζa⟩
      rw [hsol.mild_plus ε hε hε0 ζ hζa hζb, hFm_zero_all (P.ζa ε) le_rfl, zero_add,
        intervalIntegral.integral_of_le hζa, show ∫ s in Ioc (P.ζa ε) ζ,
          θ P R s (P.ζa ε) ε * μ P R s ε * n s * energyMaxwellian P s ε = 0 by
          simpa [mul_assoc, mul_comm, mul_left_comm] using
            hzero_set (g := fun s => θ P R s (P.ζa ε) ε * μ P R s ε * energyMaxwellian P s ε)
              (fun s (hs : s ∈ Ioc (P.ζa ε) ζ) => lt_trans hζa_pos hs.1), mul_zero]
  refine ⟨fun ζ hζ => ?_, hF_zero⟩
  rw [hsol.density_eq ζ hζ]; refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_of_ae (by rw [ae_iff]; simp : ∀ᵐ ε : ℝ ∂volume, ε ≠ 0),
    ae_restrict_mem measurableSet_Ioi] with ε hε0 hε_gt
  have hε_lo : P.WMin < ε := lt_of_le_of_lt (P.WMin_le hζ) hε_gt
  have hbounds : P.ζa ε ≤ ζ ∧ (ε < 0 → ζ ≤ P.ζb ε) := by
    rcases lt_or_gt_of_ne hε0 with hneg | hpos_ε
    · have h := (P.W_lt_iff_mem_Ioo hζ hε_lo hneg).mp hε_gt; exact ⟨h.1.le, fun _ => h.2.le⟩
    · exact ⟨((P.W_lt_iff_ζa_lt hζ hpos_ε.le).mp hε_gt).le,
        fun hneg => absurd hneg (not_lt.mpr hpos_ε.le)⟩
  obtain ⟨hFp0, hFm0⟩ := hF_zero ε hε_lo hε0 ζ hbounds.1 hbounds.2; simp [hFp0, hFm0]

/-- Uniqueness for (HS-3) under Maxwellian upper bounds. -/
theorem lem_unique_hs3 (P : Potential) (R : RelaxationTime) {Finf : ℝ → ℝ}
    {Fp₁ Fm₁ Fp₂ Fm₂ : ℝ → ℝ → ℝ} {n₁ n₂ : ℝ → ℝ}
    (h1 : IsSolutionHS3 P R Finf Fp₁ Fm₁ n₁) (h2 : IsSolutionHS3 P R Finf Fp₂ Fm₂ n₂)
    (hbdd1 : ∃ C₁, ∀ ζ > 0, ∀ ε > P.W ζ,
      |Fp₁ ζ ε| ≤ C₁ * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-ε) ∧
      |Fm₁ ζ ε| ≤ C₁ * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-ε))
    (hbdd2 : ∃ C₂, ∀ ζ > 0, ∀ ε > P.W ζ,
      |Fp₂ ζ ε| ≤ C₂ * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-ε) ∧
      |Fm₂ ζ ε| ≤ C₂ * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-ε)) :
    (∀ ζ > 0, n₁ ζ = n₂ ζ) ∧
    (∀ ε > P.WMin, ε ≠ 0 → ∀ ζ, P.ζa ε ≤ ζ → (ε < 0 → ζ ≤ P.ζb ε) →
      Fp₁ ζ ε = Fp₂ ζ ε ∧ Fm₁ ζ ε = Fm₂ ζ ε) := by
  obtain ⟨C₁, hC₁⟩ := hbdd1; obtain ⟨C₂, hC₂⟩ := hbdd2
  obtain ⟨hn0, hF0⟩ := lem_unique_hs3_zero P R (h1.sub h2 ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩)
    ⟨C₁ + C₂, fun ζ hζ ε hε => by
      have h1' := hC₁ ζ hζ ε hε; have h2' := hC₂ ζ hζ ε hε
      exact ⟨le_trans (abs_sub _ _) (by linarith), le_trans (abs_sub _ _) (by linarith)⟩⟩
  exact ⟨fun ζ hζ => sub_eq_zero.mp (hn0 ζ hζ), fun ε hε hε0 ζ hζa hζb =>
    let ⟨hp, hm⟩ := hF0 ε hε hε0 ζ hζa hζb; ⟨sub_eq_zero.mp hp, sub_eq_zero.mp hm⟩⟩

/-- Lemma 1 (`lem-unique`, Section 3.2): If the half-space problem (HS-2) has solutions `F₁, F₂`
satisfying `|Fᵢ(ζ, c_z)| ≤ Cᵢ e^{-W(ζ)} 𝓜(c_z)`, then `F₁` and `F₂` coincide everywhere off the
separatrix `{c_z²/2 + W(ζ) = 0}` and the bottom of the potential well `(ζ_min, 0)`, have identical
number densities `∫ F₁(ζ, c_z) dc_z = ∫ F₂(ζ, c_z) dc_z` for every `ζ > 0`, and satisfy
`F₁(ζ, ·) = F₂(ζ, ·)` a.e. for every `ζ > 0`. -/
theorem lem_unique (P : Potential) (R : RelaxationTime) {Finf : ℝ → ℝ}
    {F₁ F₂ : ℝ → ℝ → ℝ} (h1 : IsSolutionHS2 P R Finf F₁) (h2 : IsSolutionHS2 P R Finf F₂)
    (hbdd1 : ∃ C₁, ∀ ζ > 0, ∀ cz, |F₁ ζ cz| ≤ C₁ * eqMaxwellian P ζ cz)
    (hbdd2 : ∃ C₂, ∀ ζ > 0, ∀ cz, |F₂ ζ cz| ≤ C₂ * eqMaxwellian P ζ cz) :
    (∀ ζ > 0, ∀ cz, cz ^ 2 / 2 + P.W ζ ≠ 0 → (ζ, cz) ≠ (P.ζMin, 0) → F₁ ζ cz = F₂ ζ cz) ∧
    (∀ ζ > 0, (∫ cz, F₁ ζ cz) = ∫ cz, F₂ ζ cz) ∧ (∀ ζ > 0, F₁ ζ =ᵐ[volume] F₂ ζ) := by
  obtain ⟨C₁, hC₁⟩ := hbdd1; obtain ⟨C₂, hC₂⟩ := hbdd2
  obtain ⟨hn_eq, hF_eq⟩ := lem_unique_hs3 P R h1.hs3 h2.hs3
    ⟨C₁, energy_bound_of_eqMaxwellian_bound hC₁⟩ ⟨C₂, energy_bound_of_eqMaxwellian_bound hC₂⟩
  have hpt : ∀ ζ > 0, ∀ cz, cz ^ 2 / 2 + P.W ζ ≠ 0 → (ζ, cz) ≠ (P.ζMin, 0) →
      F₁ ζ cz = F₂ ζ cz := fun ζ hζ cz hε0 hne => by
    set ε : ℝ := cz ^ 2 / 2 + P.W ζ
    have hε_lo : P.WMin < ε := by
      by_cases hcz : cz = 0
      · simpa [ε, hcz] using P.WMin_lt_of_ne hζ (fun h => hne (Prod.ext h hcz))
      · have : 0 < cz ^ 2 := sq_pos_of_ne_zero hcz; dsimp [ε]; linarith [P.WMin_le hζ]
    have hbounds : P.ζa ε ≤ ζ ∧ (ε < 0 → ζ ≤ P.ζb ε) := by
      by_cases hcz : cz = 0
      · have hW : P.W ζ = ε := by simp [ε, hcz]
        rcases le_total ζ P.ζMin with hle | hge
        · exact ⟨(P.ζa_eq_of_W_eq ⟨hζ, hle⟩ hW).le,
            fun hneg => le_trans hle (P.ζMin_le_ζb hε_lo.le hneg)⟩
        · exact ⟨le_trans (P.ζa_le_ζMin hε_lo.le) hge, fun _ => (P.ζb_eq_of_W_eq hge hW).ge⟩
      · have hW_lt : P.W ζ < ε := by dsimp [ε]; nlinarith [sq_pos_of_ne_zero hcz]
        rcases lt_or_gt_of_ne hε0 with hneg | hpos_ε
        · have h := (P.W_lt_iff_mem_Ioo hζ hε_lo hneg).mp hW_lt; exact ⟨h.1.le, fun _ => h.2.le⟩
        · exact ⟨((P.W_lt_iff_ζa_lt hζ hpos_ε.le).mp hW_lt).le,
            fun hneg => absurd hneg (not_lt.mpr hpos_ε.le)⟩
    obtain ⟨hp, hm⟩ := hF_eq ε hε_lo hε0 ζ hbounds.1 hbounds.2
    have h2 : 2 * (ε - P.W ζ) = cz ^ 2 := by dsimp [ε]; ring
    rcases le_or_gt 0 cz with hcz_nn | hcz_neg
    · rwa [toEnergyPlus_eq, toEnergyPlus_eq, h2, Real.sqrt_sq hcz_nn] at hp
    · rwa [toEnergyMinus_eq, toEnergyMinus_eq, h2, Real.sqrt_sq_eq_abs, abs_of_neg hcz_neg,
        neg_neg] at hm
  refine ⟨hpt, hn_eq, fun ζ hζ => ?_⟩
  rw [EventuallyEq, ae_iff]
  refine measure_mono_null (t := {0, Real.sqrt (-2 * P.W ζ), -Real.sqrt (-2 * P.W ζ)})
    (fun cz hcz => by
      by_contra hnot; simp only [mem_insert_iff, mem_singleton_iff, not_or] at hnot
      obtain ⟨h0, h1', h2'⟩ := hnot
      refine hcz (hpt ζ hζ cz (fun heq => ?_) (fun h => h0 (congrArg Prod.snd h)))
      have habs : |cz| = Real.sqrt (-2 * P.W ζ) := by
        rw [← Real.sqrt_sq_eq_abs, show cz ^ 2 = -2 * P.W ζ by linarith]
      rcases le_or_gt 0 cz with hc | hc
      · rw [abs_of_nonneg hc] at habs; exact h1' habs
      · rw [abs_of_neg hc] at habs; exact h2' (by linarith))
    ((Set.toFinite _).measure_zero volume)

end Papers.arxiv_2404_09099

end
