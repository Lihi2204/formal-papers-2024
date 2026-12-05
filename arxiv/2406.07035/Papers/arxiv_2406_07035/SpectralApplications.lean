module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphael Ducatez, "Random centers of
   localization for random operators", arXiv:2406.07035, https://arxiv.org/abs/2406.07035, DOI:
   https://doi.org/10.1214/24-ecp649. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.Disintegration.Unique
public import Mathlib.Topology.MetricSpace.Polish
public import Papers.arxiv_2406_07035.RadonNikodym

import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Density of States, Conditional Eigenvector Law, and Localization Transfer

Formalization of Sections 3.1 (`\label{cor:Eigenvector-law}`, lines 232–277) and 3.2
(`\label{cor:Localization}`, lines 280–317) of `arXiv:2406.07035v1`
(`random_center_for_random_operator.tex`) under standard Lean axioms:

- **Section 3.1, Part 1**: deleted-site resolvent formula for the density of states (`dosDensity`,
  `lintegral_dosMeasure_eq_lintegral_dosDensity`, `dosMeasure_eq_withDensity_dosDensity`,
  `absolutelyContinuous_dosMeasure`, `rnDeriv_dosMeasure`) and the Wegner estimate
  (`dosDensity_ae_le_supDensityNorm`, `eLpNorm_dosDensity_le_supDensityNorm`, `wegner_estimate`).
- **Section 3.1, Part 2**: explicit Markov conditional eigenvector kernel
  (`eigenvectorNumerMeasure`, `eigenvectorCondKernel`, `instIsMarkovKernelEigenvectorCondKernel`),
  joint disintegration (`eigenpairLaw_eq_compProd`, `condKernel_eigenpairLaw_ae_eq`), sharp
  phase-symmetrized conditional law (`condKernel_eigenpairLaw_apply_ae`), and unsymmetrized
  reduction when `-U = U` (`condKernel_eigenpairLaw_apply_ae_of_symm`).
- **Section 3.2**: resolvent-to-eigenvector localization transfer
  (`notMem_locSet_resolventUnitVec_imp`, `ae_isUnit_zeroedMatrix_sub_smul`,
  `eigenvectorCondKernel_compl_locSet_le`, `eigenvector_delocalization_le`).

## Formalization Notes

- In Corollary 4(2) (`\label{cor:Eigenvector-law}`, lines 254–259), unit eigenvectors are defined
  up to `±1` and rank-one resolvent inversion recovers `φ_λ` up to `-Real.sign (v_x * φ_λ(x))`.
  For arbitrary measurable `U ⊆ UnitSphere Λ`, the conditional probability under `eigenpairLaw`
  uses the phase-symmetrized indicator `(1 / 2) * (1_U(u) + 1_U(-u))`
  (`condKernel_eigenpairLaw_apply_ae`), matching `.tex` lines 256–258 verbatim whenever `-U = U`
  (`condKernel_eigenpairLaw_apply_ae_of_symm`); a genuine counterexample for non-symmetric `U` is
  proved in `StatementCounterexamples.lean`.
-/

public section

open scoped ENNReal InnerProductSpace Matrix ProbabilityTheory

namespace Papers.arxiv_2406_07035

open Filter MeasureTheory ProbabilityTheory Matrix

scoped instance instPolishSpaceUnitSphere {Λ : Type*} [Fintype Λ] : PolishSpace (UnitSphere Λ) :=
  Metric.isClosed_sphere.polishSpace

scoped instance instStandardBorelSpaceUnitSphere {Λ : Type*} [Fintype Λ] :
    StandardBorelSpace (UnitSphere Λ) := inferInstance

scoped instance instNonemptyUnitSphere {Λ : Type*} [Fintype Λ] [Nonempty Λ] :
    Nonempty (UnitSphere Λ) := (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype

private lemma ae_unitInterval_ae_deletedLaw_of_volume_null {Λ : Type*} [Fintype Λ]
    [DecidableEq Λ] (ρ : Λ → Measure ℝ) [∀ x, SigmaFinite (ρ x)] (x : Λ)
    {P : DeletedPotential Λ x → ℝ → Prop}
    (hP : MeasurableSet {p : Set.Icc (0 : ℝ) 1 × DeletedPotential Λ x | P p.2 p.1.1})
    (hnull : ∀ w : DeletedPotential Λ x, volume {z : ℝ | ¬ P w z} = 0) :
    ∀ᵐ lam : Set.Icc (0 : ℝ) 1 ∂(volume : Measure unitInterval),
      ∀ᵐ w ∂deletedLaw ρ x, P w lam.1 := by
  let S : Set (Set.Icc (0 : ℝ) 1 × DeletedPotential Λ x) := {p | P p.2 p.1.1}
  rw [← Measure.ae_prod_iff_ae_ae hP]
  have hswap : ∀ᵐ q ∂(deletedLaw ρ x).prod (volume : Measure unitInterval),
      Prod.swap q ∈ S := by
    rw [Measure.ae_prod_iff_ae_ae (hP.preimage measurable_swap)]
    refine ae_of_all _ fun w ↦ ae_iff.mpr (nonpos_iff_eq_zero.mp ?_)
    have hle : (volume : Measure unitInterval) {lam : Set.Icc (0 : ℝ) 1 | ¬ P w lam.1} ≤
        volume {z : ℝ | ¬ P w z} := by
      rw [unitInterval.volume_apply]
      refine measure_mono ?_; rintro _ ⟨lam, hlam, rfl⟩; exact hlam
    exact hle.trans_eq (hnull w)
  exact (Measure.measurePreserving_swap
    (μ := (volume : Measure unitInterval))
    (ν := deletedLaw ρ x)).quasiMeasurePreserving.ae hswap

private lemma half_indicator_add_neg_eq_of_symm {Λ : Type*} [Fintype Λ] {U : Set (UnitSphere Λ)}
    (hU_symm : ∀ φ, -φ ∈ U ↔ φ ∈ U) (φ : UnitSphere Λ) :
    (2 : ℝ≥0∞)⁻¹ * (U.indicator (1 : UnitSphere Λ → ℝ≥0∞) φ + U.indicator 1 (-φ)) =
      U.indicator 1 φ := by
  have hneg : U.indicator (1 : UnitSphere Λ → ℝ≥0∞) (-φ) = U.indicator 1 φ := by
    by_cases hφ : φ ∈ U
    · rw [Set.indicator_of_mem ((hU_symm φ).mpr hφ), Set.indicator_of_mem hφ]; rfl
    · rw [Set.indicator_of_notMem (mt (hU_symm φ).mp hφ), Set.indicator_of_notMem hφ]
  rw [hneg, ← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

/-! ### 1. Density of States Formula and Wegner Estimate -/

section DensityOfStates

/-- Algebraic identity matching `(((lam • 1 - B)⁻¹ x x))⁻¹` with
`Matrix.secularCoupling B x lam`. -/
theorem inv_sub_matrix_inv_eq_secularCoupling {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (B : Matrix Λ Λ ℝ) (x : Λ) (lam : ℝ) :
    (((lam • (1 : Matrix Λ Λ ℝ) - B)⁻¹ x x))⁻¹ = Matrix.secularCoupling B x lam :=
  Matrix.inv_sub_diag_inv_eq_secularCoupling B x lam

section DensityDef
variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- Explicit deleted-site resolvent formula for the density-of-states Lebesgue density on
`[0, 1]`. -/
noncomputable def dosDensity (T : Matrix Λ Λ ℝ) (ρ : Λ → Measure ℝ)
    (lam : Set.Icc (0 : ℝ) 1) : ℝ≥0∞ :=
  (Fintype.card Λ : ℝ≥0∞)⁻¹ * ∑ x : Λ, ∫⁻ w, (ρ x).rnDeriv volume
    ((((lam : ℝ) • 1 - zeroedMatrix T (extendPotential w 0) x)⁻¹ x x)⁻¹) ∂deletedLaw ρ x

theorem dosDensity_def (T : Matrix Λ Λ ℝ) (ρ : Λ → Measure ℝ) :
    dosDensity T ρ = fun lam : Set.Icc (0 : ℝ) 1 ↦ (Fintype.card Λ : ℝ≥0∞)⁻¹ * ∑ x : Λ, ∫⁻ w,
      (ρ x).rnDeriv volume ((((lam : ℝ) • 1 - zeroedMatrix T (extendPotential w 0) x)⁻¹ x x)⁻¹)
      ∂deletedLaw ρ x := by rfl

@[simp, grind =] theorem dosDensity_apply (T : Matrix Λ Λ ℝ) (ρ : Λ → Measure ℝ)
    (lam : Set.Icc (0 : ℝ) 1) :
    dosDensity T ρ lam = (Fintype.card Λ : ℝ≥0∞)⁻¹ * ∑ x : Λ, ∫⁻ w, (ρ x).rnDeriv volume
      ((((lam : ℝ) • 1 - zeroedMatrix T (extendPotential w 0) x)⁻¹ x x)⁻¹)
      ∂deletedLaw ρ x := by rfl

/-- Reformulation of `dosDensity` in terms of `Matrix.secularCoupling`. -/
theorem dosDensity_eq_secularCoupling (T : Matrix Λ Λ ℝ) (ρ : Λ → Measure ℝ)
    (lam : Set.Icc (0 : ℝ) 1) :
    dosDensity T ρ lam = (Fintype.card Λ : ℝ≥0∞)⁻¹ * ∑ x : Λ, ∫⁻ w, (ρ x).rnDeriv volume
      (Matrix.secularCoupling (zeroedMatrix T (extendPotential w 0) x) x (lam : ℝ))
      ∂deletedLaw ρ x := by
  simp only [dosDensity_apply, inv_sub_matrix_inv_eq_secularCoupling]

private lemma measurable_rnDeriv_secularCoupling_prod (T : Matrix Λ Λ ℝ) (ρ : Λ → Measure ℝ)
    (x : Λ) :
    Measurable (fun p : Set.Icc (0 : ℝ) 1 × DeletedPotential Λ x ↦ (ρ x).rnDeriv volume
      (Matrix.secularCoupling (zeroedMatrix T (extendPotential p.2 0) x) x (p.1 : ℝ))) := by
  let dom := Set.Icc (0 : ℝ) 1 × DeletedPotential Λ x
  have hB : Measurable (fun p : dom ↦ zeroedMatrix T (extendPotential p.2 0) x) :=
    (measurable_zeroedMatrix T x).comp ((measurable_extendPotential x).comp
      (measurable_snd.prodMk (measurable_const (a := (0 : ℝ)))))
  exact ((ρ x).measurable_rnDeriv volume).comp ((Matrix.measurable_secularCoupling x).comp
    (hB.prodMk (measurable_subtype_coe.comp measurable_fst)))

/-- Measurability of the density-of-states density `dosDensity T ρ` on `Set.Icc (0 : ℝ) 1`. -/
@[fun_prop] theorem measurable_dosDensity (T : Matrix Λ Λ ℝ) (ρ : Λ → Measure ℝ)
    [∀ x, SigmaFinite (ρ x)] : Measurable (dosDensity T ρ) := by
  rw [funext (dosDensity_eq_secularCoupling T ρ)]
  exact measurable_const.mul (Finset.measurable_sum _ fun x _ ↦
    (measurable_rnDeriv_secularCoupling_prod T ρ x).lintegral_prod_right')

/-- For `(volume : Measure unitInterval)`-a.e. `lam`, at every site `x` and
`deletedLaw ρ x`-a.e. `w`, the evaluated single-site Radon–Nikodym density is bounded above by
`supDensityNorm ρ`. -/
theorem ae_rnDeriv_secularCoupling_le_supDensityNorm {T : Matrix Λ Λ ℝ} (hT : T.IsSymm)
    (ρ : Λ → Measure ℝ) [∀ x, SigmaFinite (ρ x)] :
    ∀ᵐ (lam : Set.Icc (0 : ℝ) 1) ∂(volume : Measure unitInterval),
      ∀ x : Λ, ∀ᵐ w ∂deletedLaw ρ x,
        (ρ x).rnDeriv volume
            ((((lam : ℝ) • 1 - zeroedMatrix T (extendPotential w 0) x)⁻¹ x x)⁻¹) ≤
          supDensityNorm ρ := by
  refine ae_all_iff.mpr fun x ↦ ?_
  have hnull : ∀ w : DeletedPotential Λ x, volume {z : ℝ | ¬ (ρ x).rnDeriv volume
      (Matrix.secularCoupling (zeroedMatrix T (extendPotential w 0) x) x z) ≤
        supDensityNorm ρ} = 0 := fun w ↦
    (isSymm_zeroedMatrix hT (extendPotential w 0) x).volume_preimage_secularCoupling_eq_zero
      x (ae_iff.mp (rnDeriv_ae_le_supDensityNorm ρ x))
  have hae := ae_unitInterval_ae_deletedLaw_of_volume_null ρ x
    (measurableSet_le (measurable_rnDeriv_secularCoupling_prod T ρ x) measurable_const) hnull
  filter_upwards [hae] with lam hlam
  filter_upwards [hlam] with w hw
  rwa [inv_sub_matrix_inv_eq_secularCoupling]

end DensityDef

section DOSTheorems
variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ]

/-- Pointwise a.e. Wegner bound `dosDensity T ρ lam ≤ supDensityNorm ρ` on `[0, 1]`. -/
theorem dosDensity_ae_le_supDensityNorm {T : Matrix Λ Λ ℝ} (hT : T.IsSymm)
    (ρ : Λ → Measure ℝ) [∀ x, IsProbabilityMeasure (ρ x)] :
    ∀ᵐ lam : Set.Icc (0 : ℝ) 1 ∂(volume : Measure unitInterval),
      dosDensity T ρ lam ≤ supDensityNorm ρ := by
  filter_upwards [ae_rnDeriv_secularCoupling_le_supDensityNorm hT ρ] with lam hlam
  rw [dosDensity_apply]
  have hsum : ∑ x : Λ, (∫⁻ w, (ρ x).rnDeriv volume
        ((((lam : ℝ) • 1 - zeroedMatrix T (extendPotential w 0) x)⁻¹ x x)⁻¹) ∂deletedLaw ρ x) ≤
      (Fintype.card Λ : ℝ≥0∞) * supDensityNorm ρ :=
    (Finset.sum_le_sum fun x _ ↦ lintegral_mono_ae (hlam x)).trans_eq
      (by simp [Finset.sum_const, nsmul_eq_mul])
  calc (Fintype.card Λ : ℝ≥0∞)⁻¹ * ∑ x : Λ, _
      ≤ (Fintype.card Λ : ℝ≥0∞)⁻¹ * ((Fintype.card Λ : ℝ≥0∞) * supDensityNorm ρ) := by gcongr
    _ = supDensityNorm ρ := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _), one_mul]

/-- Essential-supremum Wegner bound on the explicit density-of-states density `dosDensity T ρ`. -/
theorem eLpNorm_dosDensity_le_supDensityNorm {T : Matrix Λ Λ ℝ} (hT : T.IsSymm)
    (ρ : Λ → Measure ℝ) [∀ x, IsProbabilityMeasure (ρ x)] :
    eLpNorm (dosDensity T ρ) ⊤ (volume : Measure unitInterval) ≤ supDensityNorm ρ := by
  rw [eLpNorm_exponent_top (measurable_dosDensity T ρ).aestronglyMeasurable]
  refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
  filter_upwards [dosDensity_ae_le_supDensityNorm hT ρ] with lam hlam
  rwa [eNorm_eq_self]

variable [MeasurableSpace Λ] [DiscreteMeasurableSpace Λ]

/-- Nonnegative measurable test-function identity for the density of states:
`∫⁻ lam, g lam ∂dosMeasure T ρ = ∫⁻ lam, g lam * dosDensity T ρ lam ∂volume`. -/
theorem lintegral_dosMeasure_eq_lintegral_dosDensity {T : Matrix Λ Λ ℝ} (hT : T.IsSymm)
    {ρ : Λ → Measure ℝ} [∀ x, SigmaFinite (ρ x)] (hac : ∀ x, ρ x ≪ volume)
    (hspec : ∀ᵐ v ∂Measure.pi ρ, spectrum ℝ (randomMatrix T v) ⊆ Set.Icc (0 : ℝ) 1)
    (hsimple : ∀ᵐ v ∂Measure.pi ρ, StrictMono (Matrix.symmEigenvalueInc (randomMatrix T v)))
    {g : Set.Icc (0 : ℝ) 1 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ lam, g lam ∂dosMeasure T ρ =
      ∫⁻ lam, g lam * dosDensity T ρ lam ∂(volume : Measure unitInterval) := by
  have hm_proj : Measurable (fun ω : Omega Λ ↦ ω.2.1) := measurable_fst.comp measurable_snd
  have hgm : Measurable (fun ω : Omega Λ ↦ g ω.2.1) := hg.comp hm_proj
  have hgm_rn : Measurable (fun ω : Omega Λ ↦ g ω.2.1 * rnWeight ρ ω) :=
    hgm.mul (measurable_rnWeight ρ)
  rw [dosMeasure_def, lintegral_map hg hm_proj,
    lintegral_mu1_eq_lintegral_mu2_rnWeight hT hac hspec hsimple hgm,
    lintegral_mu2_eq_lintegral_mu2Det_of_even T ρ hgm_rn
      (fun _ _ _ _ ↦ by simp only [rnWeight_mk]),
    lintegral_mu2Det T ρ hgm_rn]
  let K : ∀ x : Λ, DeletedPotential Λ x → Set.Icc (0 : ℝ) 1 → ℝ≥0∞ := fun x w lam ↦
    (ρ x).rnDeriv volume
      (Matrix.secularCoupling (zeroedMatrix T (extendPotential w 0) x) x (lam : ℝ))
  have hterm_meas : ∀ x : Λ, Measurable (fun lam ↦ g lam * ∫⁻ w, K x w lam ∂deletedLaw ρ x) :=
    fun x ↦ hg.mul (measurable_rnDeriv_secularCoupling_prod T ρ x).lintegral_prod_right'
  trans (Fintype.card Λ : ℝ≥0∞)⁻¹ *
    ∑ x : Λ, ∫⁻ lam, g lam * (∫⁻ w, K x w lam ∂deletedLaw ρ x) ∂(volume : Measure unitInterval)
  · refine congrArg ((Fintype.card Λ : ℝ≥0∞)⁻¹ * ·) (Finset.sum_congr rfl fun x _ ↦ ?_)
    simp only [rnWeight_mk, extendPotential_self]
    have hprod_meas : Measurable (fun p : DeletedPotential Λ x × Set.Icc (0 : ℝ) 1 ↦
        g p.2 * K x p.1 p.2) :=
      (hg.comp measurable_snd).mul
        ((measurable_rnDeriv_secularCoupling_prod T ρ x).comp measurable_swap)
    rw [lintegral_lintegral_swap hprod_meas.aemeasurable]
    refine lintegral_congr fun lam ↦ lintegral_const_mul (g lam) ?_
    exact (measurable_rnDeriv_secularCoupling_prod T ρ x).comp
      ((measurable_const (a := lam)).prodMk measurable_id)
  · rw [← lintegral_finset_sum_measurable (volume : Measure unitInterval) Finset.univ
          (fun x _ ↦ hterm_meas x),
      ← lintegral_const_mul _ (Finset.measurable_sum _ fun x _ ↦ hterm_meas x)]
    refine lintegral_congr fun lam ↦ ?_
    simp only [K, dosDensity_eq_secularCoupling, Finset.mul_sum, mul_left_comm (g lam)]

/-- Measure-density representation
`dosMeasure T ρ = (volume : Measure unitInterval).withDensity (dosDensity T ρ)`. -/
theorem dosMeasure_eq_withDensity_dosDensity {T : Matrix Λ Λ ℝ} (hT : T.IsSymm)
    {ρ : Λ → Measure ℝ} [∀ x, SigmaFinite (ρ x)] (hac : ∀ x, ρ x ≪ volume)
    (hspec : ∀ᵐ v ∂Measure.pi ρ, spectrum ℝ (randomMatrix T v) ⊆ Set.Icc (0 : ℝ) 1)
    (hsimple : ∀ᵐ v ∂Measure.pi ρ, StrictMono (Matrix.symmEigenvalueInc (randomMatrix T v))) :
    dosMeasure T ρ = (volume : Measure unitInterval).withDensity (dosDensity T ρ) := by
  refine Measure.ext fun s hs ↦ ?_
  rw [← lintegral_indicator_one hs,
    lintegral_dosMeasure_eq_lintegral_dosDensity hT hac hspec hsimple
      (measurable_one.indicator hs),
    withDensity_apply _ hs, ← lintegral_indicator hs]
  refine lintegral_congr fun lam ↦ ?_
  by_cases hlam : lam ∈ s <;> simp [hlam]

/-- Absolute continuity `dosMeasure T ρ ≪ (volume : Measure unitInterval)` of the DOS. -/
theorem absolutelyContinuous_dosMeasure {T : Matrix Λ Λ ℝ} (hT : T.IsSymm)
    {ρ : Λ → Measure ℝ} [∀ x, SigmaFinite (ρ x)] (hac : ∀ x, ρ x ≪ volume)
    (hspec : ∀ᵐ v ∂Measure.pi ρ, spectrum ℝ (randomMatrix T v) ⊆ Set.Icc (0 : ℝ) 1)
    (hsimple : ∀ᵐ v ∂Measure.pi ρ, StrictMono (Matrix.symmEigenvalueInc (randomMatrix T v))) :
    dosMeasure T ρ ≪ (volume : Measure unitInterval) := by
  rw [dosMeasure_eq_withDensity_dosDensity hT hac hspec hsimple]
  exact withDensity_absolutelyContinuous _ _

/-- Radon–Nikodym identity `(dν / dλ)(λ) = dosDensity T ρ λ` almost everywhere on `[0, 1]`. -/
theorem rnDeriv_dosMeasure {T : Matrix Λ Λ ℝ} (hT : T.IsSymm)
    {ρ : Λ → Measure ℝ} [∀ x, IsProbabilityMeasure (ρ x)] (hac : ∀ x, ρ x ≪ volume)
    (hspec : ∀ᵐ v ∂Measure.pi ρ, spectrum ℝ (randomMatrix T v) ⊆ Set.Icc (0 : ℝ) 1)
    (hsimple : ∀ᵐ v ∂Measure.pi ρ, StrictMono (Matrix.symmEigenvalueInc (randomMatrix T v))) :
    (dosMeasure T ρ).rnDeriv (volume : Measure unitInterval)
      =ᵐ[(volume : Measure unitInterval)] dosDensity T ρ := by
  rw [dosMeasure_eq_withDensity_dosDensity hT hac hspec hsimple]
  exact Measure.rnDeriv_withDensity (volume : Measure unitInterval) (measurable_dosDensity T ρ)

/-- Wegner estimate `‖dν / dλ‖_{L^∞([0, 1])} ≤ supDensityNorm ρ`. -/
theorem wegner_estimate {T : Matrix Λ Λ ℝ} (hT : T.IsSymm)
    {ρ : Λ → Measure ℝ} [∀ x, IsProbabilityMeasure (ρ x)] (hac : ∀ x, ρ x ≪ volume)
    (hspec : ∀ᵐ v ∂Measure.pi ρ, spectrum ℝ (randomMatrix T v) ⊆ Set.Icc (0 : ℝ) 1)
    (hsimple : ∀ᵐ v ∂Measure.pi ρ, StrictMono (Matrix.symmEigenvalueInc (randomMatrix T v))) :
    eLpNorm ((dosMeasure T ρ).rnDeriv (volume : Measure unitInterval))
      ⊤ (volume : Measure unitInterval) ≤ supDensityNorm ρ := by
  rw [eLpNorm_congr_ae (rnDeriv_dosMeasure hT hac hspec hsimple)]
  exact eLpNorm_dosDensity_le_supDensityNorm hT ρ

end DOSTheorems
end DensityOfStates

/-! ### 2. Regular Conditional Law of the Eigenvector -/

section EigenvectorLaw

private lemma lintegral_finset_sum_measure_sphere {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (ν : ι → Measure α) (f : α → ℝ≥0∞) :
    ∫⁻ a, f a ∂(∑ i ∈ s, ν i) = ∑ i ∈ s, ∫⁻ a, f a ∂ν i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.sum_insert hj, lintegral_add_measure, ih, Finset.sum_insert hj]

section KernelConstruction
variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

private noncomputable abbrev numerSiteWeight (T : Matrix Λ Λ ℝ) (ρ : Λ → Measure ℝ)
    (lam : Set.Icc (0 : ℝ) 1) (x : Λ) (w : DeletedPotential Λ x) : ℝ≥0∞ :=
  (ρ x).rnDeriv volume ((((lam : ℝ) • 1 - zeroedMatrix T (extendPotential w 0) x)⁻¹ x x)⁻¹)

private lemma measurable_numerSiteWeight (T : Matrix Λ Λ ℝ) (ρ : Λ → Measure ℝ)
    (lam : Set.Icc (0 : ℝ) 1) (x : Λ) : Measurable (numerSiteWeight T ρ lam x) := by
  have heq : numerSiteWeight T ρ lam x = fun w ↦ (ρ x).rnDeriv volume
      (Matrix.secularCoupling (zeroedMatrix T (extendPotential w 0) x) x (lam : ℝ)) := by
    funext w; simp only [numerSiteWeight, inv_sub_matrix_inv_eq_secularCoupling]
  rw [heq]
  exact (measurable_rnDeriv_secularCoupling_prod T ρ x).comp
    ((measurable_const (a := lam)).prodMk measurable_id)

private lemma measurable_resolventUnitVec_deleted (T : Matrix Λ Λ ℝ)
    (lam : Set.Icc (0 : ℝ) 1) (x : Λ) :
    Measurable (fun w : DeletedPotential Λ x ↦
      Matrix.resolventUnitVec (zeroedMatrix T (extendPotential w 0) x) x lam.1) :=
  (Matrix.measurable_resolventUnitVec x).comp
    (((measurable_zeroedMatrix T x).comp
      ((measurable_extendPotential x).comp
        (measurable_id.prodMk (measurable_const (a := (0 : ℝ)))))).prodMk measurable_const)

/-- Unnormalized phase-symmetrized deleted-site resolvent measure on `UnitSphere Λ` at `lam`. -/
noncomputable def eigenvectorNumerMeasure (T : Matrix Λ Λ ℝ) (ρ : Λ → Measure ℝ)
    (lam : Set.Icc (0 : ℝ) 1) : Measure (UnitSphere Λ) :=
  (Fintype.card Λ : ℝ≥0∞)⁻¹ • ∑ x : Λ, (2 : ℝ≥0∞)⁻¹ •
    (((deletedLaw ρ x).withDensity fun w ↦ (ρ x).rnDeriv volume
        ((((lam : ℝ) • 1 - zeroedMatrix T (extendPotential w 0) x)⁻¹ x x)⁻¹)).map
      (fun w ↦ Matrix.resolventUnitVec (zeroedMatrix T (extendPotential w 0) x) x lam.1) +
    ((deletedLaw ρ x).withDensity fun w ↦ (ρ x).rnDeriv volume
        ((((lam : ℝ) • 1 - zeroedMatrix T (extendPotential w 0) x)⁻¹ x x)⁻¹)).map
      (fun w ↦ -Matrix.resolventUnitVec (zeroedMatrix T (extendPotential w 0) x) x lam.1))

theorem eigenvectorNumerMeasure_def (T : Matrix Λ Λ ℝ) (ρ : Λ → Measure ℝ)
    (lam : Set.Icc (0 : ℝ) 1) :
    eigenvectorNumerMeasure T ρ lam = (Fintype.card Λ : ℝ≥0∞)⁻¹ • ∑ x : Λ, (2 : ℝ≥0∞)⁻¹ •
      (((deletedLaw ρ x).withDensity fun w ↦ (ρ x).rnDeriv volume
          ((((lam : ℝ) • 1 - zeroedMatrix T (extendPotential w 0) x)⁻¹ x x)⁻¹)).map
        (fun w ↦ Matrix.resolventUnitVec (zeroedMatrix T (extendPotential w 0) x) x lam.1) +
      ((deletedLaw ρ x).withDensity fun w ↦ (ρ x).rnDeriv volume
          ((((lam : ℝ) • 1 - zeroedMatrix T (extendPotential w 0) x)⁻¹ x x)⁻¹)).map
        (fun w ↦ -Matrix.resolventUnitVec (zeroedMatrix T (extendPotential w 0) x) x lam.1)) := by
  rfl

/-- Lebesgue integral against `eigenvectorNumerMeasure T ρ lam`. -/
theorem lintegral_eigenvectorNumerMeasure (T : Matrix Λ Λ ℝ) (ρ : Λ → Measure ℝ)
    (lam : Set.Icc (0 : ℝ) 1) {h : UnitSphere Λ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ φ, h φ ∂eigenvectorNumerMeasure T ρ lam = (Fintype.card Λ : ℝ≥0∞)⁻¹ * ∑ x : Λ, ∫⁻ w,
      (2 : ℝ≥0∞)⁻¹ *
        (h (Matrix.resolventUnitVec (zeroedMatrix T (extendPotential w 0) x) x lam.1) +
          h (-Matrix.resolventUnitVec (zeroedMatrix T (extendPotential w 0) x) x lam.1)) *
      (ρ x).rnDeriv volume ((((lam : ℝ) • 1 - zeroedMatrix T (extendPotential w 0) x)⁻¹ x x)⁻¹)
      ∂deletedLaw ρ x := by
  rw [eigenvectorNumerMeasure_def, lintegral_smul_measure, smul_eq_mul,
    lintegral_finset_sum_measure_sphere]
  refine congrArg ((Fintype.card Λ : ℝ≥0∞)⁻¹ * ·) (Finset.sum_congr rfl fun x _ ↦ ?_)
  let W : DeletedPotential Λ x → ℝ≥0∞ := numerSiteWeight T ρ lam x
  let u : DeletedPotential Λ x → UnitSphere Λ := fun w ↦
    Matrix.resolventUnitVec (zeroedMatrix T (extendPotential w 0) x) x lam.1
  let nu : DeletedPotential Λ x → UnitSphere Λ := fun w ↦ -u w
  have hu : Measurable u := measurable_resolventUnitVec_deleted T lam x
  have hnu : Measurable nu := continuous_neg.measurable.comp hu
  have hw : Measurable W := measurable_numerSiteWeight T ρ lam x
  change ∫⁻ φ, h φ ∂((2 : ℝ≥0∞)⁻¹ •
      (((deletedLaw ρ x).withDensity W).map u + ((deletedLaw ρ x).withDensity W).map nu)) =
    ∫⁻ w, (2 : ℝ≥0∞)⁻¹ * (h (u w) + h (nu w)) * W w ∂deletedLaw ρ x
  have hd1 : (∫⁻ a, h (u a) ∂(deletedLaw ρ x).withDensity W) =
      ∫⁻ a, W a * h (u a) ∂deletedLaw ρ x :=
    lintegral_withDensity_eq_lintegral_mul _ hw (hh.comp hu)
  have hd2 : (∫⁻ a, h (nu a) ∂(deletedLaw ρ x).withDensity W) =
      ∫⁻ a, W a * h (nu a) ∂deletedLaw ρ x :=
    lintegral_withDensity_eq_lintegral_mul _ hw (hh.comp hnu)
  have hwu : Measurable (fun a ↦ W a * h (u a)) := hw.mul (hh.comp hu)
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_add_measure, lintegral_map hh hu,
    lintegral_map hh hnu, hd1, hd2, ← lintegral_add_left hwu,
    ← lintegral_const_mul' _ _ (by norm_num)]
  exact lintegral_congr fun w ↦ by rw [mul_comm (W w), mul_comm (W w), ← add_mul, mul_assoc]

/-- Evaluation of `eigenvectorNumerMeasure T ρ lam` on a measurable set `U ⊆ UnitSphere Λ`. -/
theorem eigenvectorNumerMeasure_apply (T : Matrix Λ Λ ℝ) (ρ : Λ → Measure ℝ)
    (lam : Set.Icc (0 : ℝ) 1) {U : Set (UnitSphere Λ)} (hU : MeasurableSet U) :
    eigenvectorNumerMeasure T ρ lam U = (Fintype.card Λ : ℝ≥0∞)⁻¹ * ∑ x : Λ, ∫⁻ w, (2 : ℝ≥0∞)⁻¹ *
      (U.indicator 1 (Matrix.resolventUnitVec (zeroedMatrix T (extendPotential w 0) x) x lam.1) +
        U.indicator 1
          (-Matrix.resolventUnitVec (zeroedMatrix T (extendPotential w 0) x) x lam.1)) *
      (ρ x).rnDeriv volume ((((lam : ℝ) • 1 - zeroedMatrix T (extendPotential w 0) x)⁻¹ x x)⁻¹)
      ∂deletedLaw ρ x := by
  rw [← lintegral_indicator_one hU]
  exact lintegral_eigenvectorNumerMeasure T ρ lam (measurable_one.indicator hU)

/-- Total mass of `eigenvectorNumerMeasure T ρ lam` equals `dosDensity T ρ lam`. -/
@[simp, grind =] theorem eigenvectorNumerMeasure_univ (T : Matrix Λ Λ ℝ) (ρ : Λ → Measure ℝ)
    (lam : Set.Icc (0 : ℝ) 1) :
    eigenvectorNumerMeasure T ρ lam Set.univ = dosDensity T ρ lam := by
  rw [← lintegral_one, lintegral_eigenvectorNumerMeasure T ρ lam measurable_const,
    dosDensity_apply]
  have h2 : (2 : ℝ≥0∞)⁻¹ * ((1 : ℝ≥0∞) + 1) = 1 := by
    rw [← two_mul, mul_one]; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  simp only [h2, one_mul]

private lemma measurable_eigenvectorNumerMeasure_apply (T : Matrix Λ Λ ℝ) (ρ : Λ → Measure ℝ)
    [∀ x, SigmaFinite (ρ x)] {U : Set (UnitSphere Λ)} (hU : MeasurableSet U) :
    Measurable (fun lam : Set.Icc (0 : ℝ) 1 ↦ eigenvectorNumerMeasure T ρ lam U) := by
  rw [funext fun lam ↦ eigenvectorNumerMeasure_apply T ρ lam hU]
  refine measurable_const.mul (Finset.measurable_sum _ fun x _ ↦ ?_)
  let dom := Set.Icc (0 : ℝ) 1 × DeletedPotential Λ x
  let indU : UnitSphere Λ → ℝ≥0∞ := U.indicator 1
  let uFn : dom → UnitSphere Λ := fun p ↦
    Matrix.resolventUnitVec (zeroedMatrix T (extendPotential p.2 0) x) x p.1.1
  have hindU : Measurable indU := measurable_one.indicator hU
  have hu : Measurable uFn := (Matrix.measurable_resolventUnitVec x).comp
    ((((measurable_zeroedMatrix T x).comp ((measurable_extendPotential x).comp
      (measurable_snd.prodMk (measurable_const (a := (0 : ℝ)))))).prodMk
      (measurable_subtype_coe.comp measurable_fst)))
  have hind : Measurable (fun p : dom ↦ (2 : ℝ≥0∞)⁻¹ * (indU (uFn p) + indU (-uFn p))) :=
    measurable_const.mul ((hindU.comp hu).add (hindU.comp (continuous_neg.measurable.comp hu)))
  have hrn : Measurable (fun p : dom ↦ (ρ x).rnDeriv volume
      ((((p.1 : ℝ) • 1 - zeroedMatrix T (extendPotential p.2 0) x)⁻¹ x x)⁻¹)) := by
    have heq : (fun p : dom ↦ (ρ x).rnDeriv volume
        ((((p.1 : ℝ) • 1 - zeroedMatrix T (extendPotential p.2 0) x)⁻¹ x x)⁻¹)) =
        fun p : dom ↦ (ρ x).rnDeriv volume
          (Matrix.secularCoupling (zeroedMatrix T (extendPotential p.2 0) x) x (p.1 : ℝ)) := by
      funext p; rw [inv_sub_matrix_inv_eq_secularCoupling]
    rw [heq]; exact measurable_rnDeriv_secularCoupling_prod T ρ x
  exact (hind.mul hrn).lintegral_prod_right'

variable [Nonempty Λ]

/-- Explicit Markov kernel on `Set.Icc (0 : ℝ) 1` into `UnitSphere Λ` representing the regular
conditional distribution of `φ_λ` given the eigenvalue `λ` under `eigenpairLaw T ρ`. -/
noncomputable def eigenvectorCondKernel (T : Matrix Λ Λ ℝ) (ρ : Λ → Measure ℝ)
    [∀ x, SigmaFinite (ρ x)] : Kernel (Set.Icc (0 : ℝ) 1) (UnitSphere Λ) where
  toFun lam :=
    if 0 < dosDensity T ρ lam ∧ dosDensity T ρ lam < ⊤ then
      (dosDensity T ρ lam)⁻¹ • eigenvectorNumerMeasure T ρ lam
    else Measure.dirac (Matrix.resolventUnitVec 0 (Classical.arbitrary Λ) 0)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun U hU ↦ ?_
    have hcond : MeasurableSet
        {lam : Set.Icc (0 : ℝ) 1 | 0 < dosDensity T ρ lam ∧ dosDensity T ρ lam < ⊤} :=
      (measurableSet_lt measurable_const (measurable_dosDensity T ρ)).inter
        (measurableSet_lt (measurable_dosDensity T ρ) measurable_const)
    simp_rw [apply_ite (fun μ : Measure (UnitSphere Λ) ↦ μ U), smul_apply, smul_eq_mul]
    exact Measurable.ite hcond
      ((measurable_dosDensity T ρ).inv.mul (measurable_eigenvectorNumerMeasure_apply T ρ hU))
      measurable_const

theorem eigenvectorCondKernel_def (T : Matrix Λ Λ ℝ) (ρ : Λ → Measure ℝ)
    [∀ x, SigmaFinite (ρ x)] (lam : Set.Icc (0 : ℝ) 1) :
    eigenvectorCondKernel T ρ lam =
      if 0 < dosDensity T ρ lam ∧ dosDensity T ρ lam < ⊤ then
        (dosDensity T ρ lam)⁻¹ • eigenvectorNumerMeasure T ρ lam
      else Measure.dirac (Matrix.resolventUnitVec 0 (Classical.arbitrary Λ) 0) := by rfl

theorem eigenvectorCondKernel_of_pos_of_lt_top (T : Matrix Λ Λ ℝ) (ρ : Λ → Measure ℝ)
    [∀ x, SigmaFinite (ρ x)] {lam : Set.Icc (0 : ℝ) 1}
    (hpos : 0 < dosDensity T ρ lam) (hlt : dosDensity T ρ lam < ⊤) :
    eigenvectorCondKernel T ρ lam = (dosDensity T ρ lam)⁻¹ • eigenvectorNumerMeasure T ρ lam := by
  rw [eigenvectorCondKernel_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hpos, hlt⟩ h

/-- `eigenvectorCondKernel T ρ` is a Markov kernel. -/
instance instIsMarkovKernelEigenvectorCondKernel (T : Matrix Λ Λ ℝ) (ρ : Λ → Measure ℝ)
    [∀ x, SigmaFinite (ρ x)] : IsMarkovKernel (eigenvectorCondKernel T ρ) := by
  refine ⟨fun lam ↦ ⟨?_⟩⟩
  rw [eigenvectorCondKernel_def]
  split_ifs with h
  · rw [smul_apply, eigenvectorNumerMeasure_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel h.1.ne' h.2.ne
  · simp

end KernelConstruction

section Disintegration
variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ]
  [MeasurableSpace Λ] [DiscreteMeasurableSpace Λ]

private lemma ae_lt_top_dosDensity_unitInterval {T : Matrix Λ Λ ℝ} (hT : T.IsSymm)
    {ρ : Λ → Measure ℝ} [∀ x, IsProbabilityMeasure (ρ x)] (hac : ∀ x, ρ x ≪ volume)
    (hspec : ∀ᵐ v ∂Measure.pi ρ, spectrum ℝ (randomMatrix T v) ⊆ Set.Icc (0 : ℝ) 1)
    (hsimple : ∀ᵐ v ∂Measure.pi ρ, StrictMono (Matrix.symmEigenvalueInc (randomMatrix T v))) :
    ∀ᵐ lam : Set.Icc (0 : ℝ) 1 ∂(volume : Measure unitInterval), dosDensity T ρ lam < ⊤ := by
  have h1 := lintegral_dosMeasure_eq_lintegral_dosDensity hT hac hspec hsimple
    (g := fun _ ↦ (1 : ℝ≥0∞)) measurable_const
  simp only [one_mul, lintegral_one, measure_univ] at h1
  exact ae_lt_top (measurable_dosDensity T ρ) (h1 ▸ ENNReal.one_ne_top)

/-- With respect to `dosMeasure T ρ`, `dosDensity T ρ` is a.e. positive and finite. -/
theorem ae_pos_and_lt_top_dosDensity_dosMeasure {T : Matrix Λ Λ ℝ} (hT : T.IsSymm)
    {ρ : Λ → Measure ℝ} [∀ x, IsProbabilityMeasure (ρ x)] (hac : ∀ x, ρ x ≪ volume)
    (hspec : ∀ᵐ v ∂Measure.pi ρ, spectrum ℝ (randomMatrix T v) ⊆ Set.Icc (0 : ℝ) 1)
    (hsimple : ∀ᵐ v ∂Measure.pi ρ, StrictMono (Matrix.symmEigenvalueInc (randomMatrix T v))) :
    ∀ᵐ lam ∂dosMeasure T ρ, 0 < dosDensity T ρ lam ∧ dosDensity T ρ lam < ⊤ := by
  have hpos : ∀ᵐ lam ∂dosMeasure T ρ, 0 < dosDensity T ρ lam := by
    let Z : Set (Set.Icc (0 : ℝ) 1) := {lam | dosDensity T ρ lam = 0}
    have hZ_meas : MeasurableSet Z := (measurable_dosDensity T ρ) (MeasurableSet.singleton 0)
    have hZ0 : dosMeasure T ρ Z = 0 := by
      rw [dosMeasure_eq_withDensity_dosDensity hT hac hspec hsimple, withDensity_apply _ hZ_meas,
        setLIntegral_congr_fun hZ_meas (fun _ hlam ↦ hlam), lintegral_zero]
    rw [ae_iff]; convert hZ0 using 2; ext lam; simp [Z, pos_iff_ne_zero]
  exact hpos.and ((absolutelyContinuous_dosMeasure hT hac hspec hsimple).ae_le
    (ae_lt_top_dosDensity_unitInterval hT hac hspec hsimple))

/-- Joint disintegration `eigenpairLaw T ρ = (dosMeasure T ρ) ⊗ₘ eigenvectorCondKernel T ρ`. -/
theorem eigenpairLaw_eq_compProd {T : Matrix Λ Λ ℝ} (hT : T.IsSymm)
    {ρ : Λ → Measure ℝ} [∀ x, IsProbabilityMeasure (ρ x)] (hac : ∀ x, ρ x ≪ volume)
    (hspec : ∀ᵐ v ∂Measure.pi ρ, spectrum ℝ (randomMatrix T v) ⊆ Set.Icc (0 : ℝ) 1)
    (hsimple : ∀ᵐ v ∂Measure.pi ρ, StrictMono (Matrix.symmEigenvalueInc (randomMatrix T v))) :
    eigenpairLaw T ρ = (dosMeasure T ρ) ⊗ₘ eigenvectorCondKernel T ρ := by
  refine Measure.ext fun s hs ↦ ?_
  let indS : Set.Icc (0 : ℝ) 1 × UnitSphere Λ → ℝ≥0∞ := s.indicator 1
  have hindS : Measurable indS := measurable_one.indicator hs
  have hm_pair : Measurable (fun ω : Omega Λ ↦ (ω.2.1, ω.2.2.1)) :=
    (measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have hgm : Measurable (fun ω : Omega Λ ↦ indS (ω.2.1, ω.2.2.1)) := hindS.comp hm_pair
  have hgm_rn : Measurable (fun ω : Omega Λ ↦ indS (ω.2.1, ω.2.2.1) * rnWeight ρ ω) :=
    hgm.mul (measurable_rnWeight ρ)
  let slice : ∀ x : Λ, DeletedPotential Λ x × Set.Icc (0 : ℝ) 1 → ℝ≥0∞ := fun x p ↦
    let B := zeroedMatrix T (extendPotential p.1 0) x
    (2 : ℝ≥0∞)⁻¹ * (indS (p.2, Matrix.resolventUnitVec B x p.2.1) +
      indS (p.2, -Matrix.resolventUnitVec B x p.2.1)) *
      (ρ x).rnDeriv volume (Matrix.secularCoupling B x p.2.1)
  have hslice_meas : ∀ x : Λ, Measurable (slice x) := fun x ↦ by
    let dom := DeletedPotential Λ x × Set.Icc (0 : ℝ) 1
    have hBz : Measurable (fun p : dom ↦ (zeroedMatrix T (extendPotential p.1 0) x, p.2.1)) :=
      ((measurable_zeroedMatrix T x).comp ((measurable_extendPotential x).comp
        (measurable_fst.prodMk (measurable_const (a := (0 : ℝ)))))).prodMk
        (measurable_subtype_coe.comp measurable_snd)
    have hu := (Matrix.measurable_resolventUnitVec x).comp hBz
    exact (measurable_const.mul ((hindS.comp (measurable_snd.prodMk hu)).add
      (hindS.comp (measurable_snd.prodMk (continuous_neg.measurable.comp hu))))).mul
      ((measurable_rnDeriv_secularCoupling_prod T ρ x).comp measurable_swap)
  have hlhs : eigenpairLaw T ρ s =
      ∫⁻ lam, eigenvectorNumerMeasure T ρ lam (Prod.mk lam ⁻¹' s)
        ∂(volume : Measure unitInterval) := by
    rw [← lintegral_indicator_one hs,
      show s.indicator (1 : Set.Icc (0 : ℝ) 1 × UnitSphere Λ → ℝ≥0∞) = indS from rfl,
      lintegral_eigenpairLaw_eq_lintegral_mu1 T ρ hindS,
      lintegral_mu1_eq_lintegral_mu2_rnWeight hT hac hspec hsimple hgm, lintegral_mu2 T ρ hgm_rn]
    trans (Fintype.card Λ : ℝ≥0∞)⁻¹ *
      ∑ x : Λ, ∫⁻ lam, ∫⁻ w, slice x (w, lam) ∂deletedLaw ρ x ∂(volume : Measure unitInterval)
    · refine congrArg ((Fintype.card Λ : ℝ≥0∞)⁻¹ * ·) (Finset.sum_congr rfl fun x _ ↦ ?_)
      simp only [rnWeight_mk, extendPotential_self, ← add_mul, ← mul_assoc]
      exact lintegral_lintegral_swap (hslice_meas x).aemeasurable
    · rw [← lintegral_finset_sum_measurable (volume : Measure unitInterval) Finset.univ
          (fun x _ ↦ (hslice_meas x).lintegral_prod_left'),
        ← lintegral_const_mul _ (Finset.measurable_sum _ fun x _ ↦
          (hslice_meas x).lintegral_prod_left')]
      refine lintegral_congr fun lam ↦ ?_
      rw [eigenvectorNumerMeasure_apply T ρ lam (measurable_prodMk_left hs)]
      refine congrArg ((Fintype.card Λ : ℝ≥0∞)⁻¹ * ·) (Finset.sum_congr rfl fun x _ ↦ ?_)
      refine lintegral_congr fun w ↦ ?_
      have hind : ∀ φ : UnitSphere Λ,
          indS (lam, φ) = (Prod.mk lam ⁻¹' s).indicator (1 : UnitSphere Λ → ℝ≥0∞) φ :=
        fun φ ↦ by by_cases hφ : (lam, φ) ∈ s <;> simp [indS, hφ]
      simp only [slice, hind, inv_sub_matrix_inv_eq_secularCoupling, mul_assoc]
  have hrhs : ((dosMeasure T ρ) ⊗ₘ eigenvectorCondKernel T ρ) s =
      ∫⁻ lam, dosDensity T ρ lam * eigenvectorCondKernel T ρ lam (Prod.mk lam ⁻¹' s)
        ∂(volume : Measure unitInterval) := by
    rw [Measure.compProd_apply hs, dosMeasure_eq_withDensity_dosDensity hT hac hspec hsimple,
      lintegral_withDensity_eq_lintegral_mul₀ (measurable_dosDensity T ρ).aemeasurable
        (Kernel.measurable_kernel_prodMk_left hs).aemeasurable]; rfl
  rw [hlhs, hrhs]; refine lintegral_congr_ae ?_
  filter_upwards [ae_lt_top_dosDensity_unitInterval hT hac hspec hsimple] with lam hlt
  by_cases h0 : dosDensity T ρ lam = 0
  · have hle : eigenvectorNumerMeasure T ρ lam (Prod.mk lam ⁻¹' s) ≤ 0 :=
      (measure_mono (Set.subset_univ _)).trans_eq
        ((eigenvectorNumerMeasure_univ T ρ lam).trans h0)
    rw [nonpos_iff_eq_zero.mp hle, h0, zero_mul]
  · rw [eigenvectorCondKernel_of_pos_of_lt_top T ρ (pos_iff_ne_zero.mpr h0) hlt, smul_apply,
      smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel h0 hlt.ne, one_mul]

/-- Almost-everywhere uniqueness identifying `(eigenpairLaw T ρ).condKernel` with
`eigenvectorCondKernel T ρ` under `dosMeasure T ρ`. -/
theorem condKernel_eigenpairLaw_ae_eq {T : Matrix Λ Λ ℝ} (hT : T.IsSymm)
    {ρ : Λ → Measure ℝ} [∀ x, IsProbabilityMeasure (ρ x)] (hac : ∀ x, ρ x ≪ volume)
    (hspec : ∀ᵐ v ∂Measure.pi ρ, spectrum ℝ (randomMatrix T v) ⊆ Set.Icc (0 : ℝ) 1)
    (hsimple : ∀ᵐ v ∂Measure.pi ρ, StrictMono (Matrix.symmEigenvalueInc (randomMatrix T v))) :
    ∀ᵐ lam ∂dosMeasure T ρ,
      (eigenpairLaw T ρ).condKernel lam = eigenvectorCondKernel T ρ lam := by
  have hcomp : eigenpairLaw T ρ = (eigenpairLaw T ρ).fst ⊗ₘ eigenvectorCondKernel T ρ := by
    rw [eigenpairLaw_fst, eigenpairLaw_eq_compProd hT hac hspec hsimple]
  have hae := ProbabilityTheory.eq_condKernel_of_measure_eq_compProd (eigenvectorCondKernel T ρ)
    hcomp
  rw [eigenpairLaw_fst] at hae
  filter_upwards [hae] with lam hlam using hlam.symm

/-- Sharp phase-symmetrized regular conditional eigenvector distribution formula valid for **all**
measurable subsets `U ⊆ UnitSphere Λ`. -/
theorem condKernel_eigenpairLaw_apply_ae {T : Matrix Λ Λ ℝ} (hT : T.IsSymm)
    {ρ : Λ → Measure ℝ} [∀ x, IsProbabilityMeasure (ρ x)] (hac : ∀ x, ρ x ≪ volume)
    (hspec : ∀ᵐ v ∂Measure.pi ρ, spectrum ℝ (randomMatrix T v) ⊆ Set.Icc (0 : ℝ) 1)
    (hsimple : ∀ᵐ v ∂Measure.pi ρ, StrictMono (Matrix.symmEigenvalueInc (randomMatrix T v)))
    {U : Set (UnitSphere Λ)} (hU : MeasurableSet U) :
    ∀ᵐ lam ∂dosMeasure T ρ, ((eigenpairLaw T ρ).condKernel lam) U =
      ((Fintype.card Λ : ℝ≥0∞) *
        (dosMeasure T ρ).rnDeriv (volume : Measure unitInterval) lam)⁻¹ *
        ∑ x : Λ, ∫⁻ w, (2 : ℝ≥0∞)⁻¹ * (U.indicator 1
            (Matrix.resolventUnitVec (zeroedMatrix T (extendPotential w 0) x) x lam.1) +
          U.indicator 1
            (-Matrix.resolventUnitVec (zeroedMatrix T (extendPotential w 0) x) x lam.1)) *
        (ρ x).rnDeriv volume ((((lam : ℝ) • 1 - zeroedMatrix T (extendPotential w 0) x)⁻¹ x x)⁻¹)
        ∂deletedLaw ρ x := by
  have hrn_dos := (absolutelyContinuous_dosMeasure hT hac hspec hsimple).ae_le
    (rnDeriv_dosMeasure hT hac hspec hsimple)
  filter_upwards [condKernel_eigenpairLaw_ae_eq hT hac hspec hsimple,
    ae_pos_and_lt_top_dosDensity_dosMeasure hT hac hspec hsimple, hrn_dos] with lam hker hpos hrn
  rw [hker, eigenvectorCondKernel_of_pos_of_lt_top T ρ hpos.1 hpos.2, smul_apply, smul_eq_mul,
    eigenvectorNumerMeasure_apply T ρ lam hU, hrn, ← mul_assoc, mul_comm (dosDensity T ρ lam)⁻¹,
    ← ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _))]

/-- Conditional eigenvector distribution formula for sign-invariant measurable subsets `U`
(`∀ φ, -φ ∈ U ↔ φ ∈ U`), matching the single-branch indicator `U.indicator 1`. -/
theorem condKernel_eigenpairLaw_apply_ae_of_symm {T : Matrix Λ Λ ℝ} (hT : T.IsSymm)
    {ρ : Λ → Measure ℝ} [∀ x, IsProbabilityMeasure (ρ x)] (hac : ∀ x, ρ x ≪ volume)
    (hspec : ∀ᵐ v ∂Measure.pi ρ, spectrum ℝ (randomMatrix T v) ⊆ Set.Icc (0 : ℝ) 1)
    (hsimple : ∀ᵐ v ∂Measure.pi ρ, StrictMono (Matrix.symmEigenvalueInc (randomMatrix T v)))
    {U : Set (UnitSphere Λ)} (hU : MeasurableSet U) (hU_symm : ∀ φ, -φ ∈ U ↔ φ ∈ U) :
    ∀ᵐ lam ∂dosMeasure T ρ, ((eigenpairLaw T ρ).condKernel lam) U =
      ((Fintype.card Λ : ℝ≥0∞) *
        (dosMeasure T ρ).rnDeriv (volume : Measure unitInterval) lam)⁻¹ *
        ∑ x : Λ, ∫⁻ w,
          U.indicator 1 (Matrix.resolventUnitVec (zeroedMatrix T (extendPotential w 0) x) x lam.1) *
          (ρ x).rnDeriv volume
            ((((lam : ℝ) • 1 - zeroedMatrix T (extendPotential w 0) x)⁻¹ x x)⁻¹)
          ∂deletedLaw ρ x := by
  filter_upwards [condKernel_eigenpairLaw_apply_ae hT hac hspec hsimple hU] with lam hlam
  rw [hlam]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun x _ ↦ lintegral_congr fun w ↦ ?_)
  rw [half_indicator_add_neg_eq_of_symm hU_symm]

end Disintegration
end EigenvectorLaw

/-! ### 3. From Resolvent Localization to Eigenvector Localization -/

section LocalizationTransfer

section PointwiseLocalization
variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- If `zeroedMatrix T (extendPotential w 0) x - lam • 1` is invertible and its normalized
resolvent vector at `x` lies outside `locSet η`, some resolvent entry exceeds `η x y * ‖…‖`. -/
theorem notMem_locSet_resolventUnitVec_imp {T : Matrix Λ Λ ℝ} (hT : T.IsSymm)
    (η : Λ → Λ → ℝ) (x : Λ) (w : DeletedPotential Λ x) (lam : ℝ)
    (hu : IsUnit (zeroedMatrix T (extendPotential w 0) x - lam • 1))
    (hnot : Matrix.resolventUnitVec (zeroedMatrix T (extendPotential w 0) x) x lam ∉ locSet η) :
    ∃ y : Λ, |(zeroedMatrix T (extendPotential w 0) x - lam • 1)⁻¹ x y| >
      η x y * ‖Matrix.resolventColVec (zeroedMatrix T (extendPotential w 0) x) x lam‖ := by
  let B := zeroedMatrix T (extendPotential w 0) x
  have hB : B.IsSymm := isSymm_zeroedMatrix hT (extendPotential w 0) x
  rw [mem_locSet_iff] at hnot; push Not at hnot
  obtain ⟨y, hy⟩ := hnot x; refine ⟨y, ?_⟩
  have hnorm_pos : 0 < ‖Matrix.resolventColVec B x lam‖ :=
    Matrix.norm_resolventColVec_pos_of_isUnit hu
  have hcoe := congrArg (fun v : EuclideanSpace ℝ Λ ↦ v y)
    (Matrix.resolventUnitVec_coe_of_isUnit (x := x) hu)
  simp only [PiLp.smul_apply, smul_eq_mul] at hcoe
  have hcoord : |(Matrix.resolventUnitVec B x lam : EuclideanSpace ℝ Λ) y| =
      ‖Matrix.resolventColVec B x lam‖⁻¹ * |(B - lam • 1)⁻¹ x y| := by
    rw [hcoe, abs_mul, abs_of_pos (inv_pos.mpr hnorm_pos)]
    change ‖Matrix.resolventColVec B x lam‖⁻¹ * |Matrix.resolventColVec B x lam y| = _
    rw [hB.resolventColVec_apply x lam y]
  rw [hcoord] at hy
  have hmul := mul_lt_mul_of_pos_right hy hnorm_pos
  rwa [mul_right_comm, inv_mul_cancel₀ hnorm_pos.ne', one_mul] at hmul

/-- For `(volume : Measure unitInterval)`-a.e. `lam ∈ [0, 1]`, at every site `x` and
`deletedLaw ρ x`-a.e. `w`, `zeroedMatrix T (extendPotential w 0) x - lam.1 • 1` is invertible. -/
theorem ae_isUnit_zeroedMatrix_sub_smul {T : Matrix Λ Λ ℝ} (hT : T.IsSymm)
    (ρ : Λ → Measure ℝ) [∀ x, SigmaFinite (ρ x)] :
    ∀ᵐ lam ∂(volume : Measure unitInterval), ∀ x : Λ, ∀ᵐ w ∂deletedLaw ρ x,
      IsUnit (zeroedMatrix T (extendPotential w 0) x - lam.1 • 1) := by
  refine ae_all_iff.mpr fun x ↦ ae_unitInterval_ae_deletedLaw_of_volume_null ρ x
    (P := fun w z ↦ IsUnit (zeroedMatrix T (extendPotential w 0) x - z • 1)) ?_ fun w ↦ ?_
  · have heq : {p : Set.Icc (0 : ℝ) 1 × DeletedPotential Λ x |
        IsUnit (zeroedMatrix T (extendPotential p.2 0) x - p.1.1 • 1)} =
        {p | (zeroedMatrix T (extendPotential p.2 0) x - p.1.1 • 1).det ≠ 0} := by
      ext p; simp [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    rw [heq]
    have hzero_cont : Continuous (fun v : Λ → ℝ ↦ zeroedMatrix T v x) := by
      rw [funext fun v ↦ zeroedMatrix_eq_randomMatrix_update T v x]
      refine (continuous_randomMatrix T).comp (continuous_pi fun y ↦ ?_)
      by_cases hy : y = x
      · subst hy; simp [continuous_const]
      · simpa [hy] using continuous_apply y
    have hmat_cont : Continuous (fun p : Set.Icc (0 : ℝ) 1 × DeletedPotential Λ x ↦
        zeroedMatrix T (extendPotential p.2 0) x - p.1.1 • (1 : Matrix Λ Λ ℝ)) :=
      (hzero_cont.comp ((continuous_extendPotential x).comp
        (continuous_snd.prodMk continuous_const))).sub
        (continuous_subtype_val.comp continuous_fst |>.smul continuous_const)
    exact (isOpen_ne_fun hmat_cont.matrix_det continuous_const).measurableSet
  · exact measure_mono_null
      (t := (Matrix.secularRegSet (zeroedMatrix T (extendPotential w 0) x) x)ᶜ)
      (fun _ hz hmem ↦ hz (Matrix.mem_secularRegSet_iff.mp hmem).1)
      ((isSymm_zeroedMatrix hT (extendPotential w 0) x).volume_compl_secularRegSet x)

variable [Nonempty Λ]

/-- Pointwise upper bound on `eigenvectorCondKernel T ρ lam (locSet η)ᶜ` in terms of
`(dosDensity T ρ lam)⁻¹`, `supDensityNorm ρ`, and `resolventTailSup T ρ η lam.1`. -/
theorem eigenvectorCondKernel_compl_locSet_le {T : Matrix Λ Λ ℝ} (hT : T.IsSymm)
    (ρ : Λ → Measure ℝ) [∀ x, SigmaFinite (ρ x)] (η : Λ → Λ → ℝ) {lam : Set.Icc (0 : ℝ) 1}
    (hpos : 0 < dosDensity T ρ lam) (hlt : dosDensity T ρ lam < ⊤)
    (hu : ∀ x : Λ, ∀ᵐ w ∂deletedLaw ρ x,
      IsUnit (zeroedMatrix T (extendPotential w 0) x - lam.1 • 1))
    (hrn : ∀ x : Λ, ∀ᵐ w ∂deletedLaw ρ x,
      (ρ x).rnDeriv volume ((((lam : ℝ) • 1 - zeroedMatrix T (extendPotential w 0) x)⁻¹ x x)⁻¹) ≤
        supDensityNorm ρ) :
    eigenvectorCondKernel T ρ lam (locSet η)ᶜ ≤
      (dosDensity T ρ lam)⁻¹ * supDensityNorm ρ * resolventTailSup T ρ η lam.1 := by
  rw [eigenvectorCondKernel_of_pos_of_lt_top T ρ hpos hlt, smul_apply, smul_eq_mul,
    eigenvectorNumerMeasure_apply T ρ lam (measurableSet_locSet η).compl]
  let I : ∀ x : Λ, DeletedPotential Λ x → ℝ≥0∞ := fun x w ↦ (2 : ℝ≥0∞)⁻¹ *
    ((locSet η)ᶜ.indicator 1
        (Matrix.resolventUnitVec (zeroedMatrix T (extendPotential w 0) x) x lam.1) +
      (locSet η)ᶜ.indicator 1
        (-Matrix.resolventUnitVec (zeroedMatrix T (extendPotential w 0) x) x lam.1)) *
    (ρ x).rnDeriv volume ((((lam : ℝ) • 1 - zeroedMatrix T (extendPotential w 0) x)⁻¹ x x)⁻¹)
  have hcompl_symm : ∀ φ : UnitSphere Λ, -φ ∈ (locSet η)ᶜ ↔ φ ∈ (locSet η)ᶜ :=
    fun _ ↦ not_congr neg_mem_locSet_iff
  have hsite : ∀ x : Λ, (∫⁻ w, I x w ∂deletedLaw ρ x) ≤
      supDensityNorm ρ * resolventTailSup T ρ η lam.1 := fun x ↦ by
    let E : Set (DeletedPotential Λ x) := {w | ∃ y : Λ,
      |(zeroedMatrix T (extendPotential w 0) x - lam.1 • 1)⁻¹ x y| >
        η x y * ‖Matrix.resolventColVec (zeroedMatrix T (extendPotential w 0) x) x lam.1‖}
    have hae_le : ∀ᵐ w ∂deletedLaw ρ x, I x w ≤ E.indicator (fun _ ↦ supDensityNorm ρ) w := by
      filter_upwards [hu x, hrn x] with w hw_unit hw_rn
      let u := Matrix.resolventUnitVec (zeroedMatrix T (extendPotential w 0) x) x lam.1
      dsimp only [I]; rw [half_indicator_add_neg_eq_of_symm hcompl_symm]
      by_cases hnot : u ∈ (locSet η)ᶜ
      · rw [Set.indicator_of_mem hnot, Pi.one_apply, one_mul,
          Set.indicator_of_mem (notMem_locSet_resolventUnitVec_imp hT η x w lam.1 hw_unit hnot)]
        exact hw_rn
      · rw [Set.indicator_of_notMem hnot, zero_mul]; exact zero_le
    exact (lintegral_mono_ae hae_le).trans <|
      (lintegral_indicator_const (measurableSet_resolventTailEvent T η lam.1 x) _).trans_le <|
        mul_le_mul_right (deletedLaw_le_resolventTailSup T ρ η lam.1 x) _
  have hnumer : (Fintype.card Λ : ℝ≥0∞)⁻¹ * (∑ x : Λ, ∫⁻ w, I x w ∂deletedLaw ρ x) ≤
      supDensityNorm ρ * resolventTailSup T ρ η lam.1 := by
    refine (mul_le_mul_right (Finset.sum_le_sum fun x _ ↦ hsite x) _).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _), one_mul]
  rw [mul_assoc]; exact mul_le_mul_right hnumer _

end PointwiseLocalization

section ConditionalLocalization
variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ]
  [MeasurableSpace Λ] [DiscreteMeasurableSpace Λ]

/-- Regular conditional eigenvector delocalization bound: almost everywhere with respect to
`dosMeasure T ρ`, the conditional probability that `φ_λ ∉ locSet η` is bounded above by
`((dν / dλ)(λ))⁻¹ * supDensityNorm ρ * resolventTailSup T ρ η λ`. -/
theorem eigenvector_delocalization_le {T : Matrix Λ Λ ℝ} (hT : T.IsSymm)
    {ρ : Λ → Measure ℝ} [∀ x, IsProbabilityMeasure (ρ x)] (hac : ∀ x, ρ x ≪ volume)
    (hspec : ∀ᵐ v ∂Measure.pi ρ, spectrum ℝ (randomMatrix T v) ⊆ Set.Icc (0 : ℝ) 1)
    (hsimple : ∀ᵐ v ∂Measure.pi ρ, StrictMono (Matrix.symmEigenvalueInc (randomMatrix T v)))
    (η : Λ → Λ → ℝ) :
    ∀ᵐ lam ∂dosMeasure T ρ, ((eigenpairLaw T ρ).condKernel lam) (locSet η)ᶜ ≤
      ((dosMeasure T ρ).rnDeriv (volume : Measure unitInterval) lam)⁻¹ *
        supDensityNorm ρ * resolventTailSup T ρ η lam.1 := by
  have habs := absolutelyContinuous_dosMeasure hT hac hspec hsimple
  filter_upwards [condKernel_eigenpairLaw_ae_eq hT hac hspec hsimple,
    ae_pos_and_lt_top_dosDensity_dosMeasure hT hac hspec hsimple,
    habs.ae_le (rnDeriv_dosMeasure hT hac hspec hsimple),
    habs.ae_le (ae_isUnit_zeroedMatrix_sub_smul hT ρ),
    habs.ae_le (ae_rnDeriv_secularCoupling_le_supDensityNorm hT ρ)] with
    lam hker hpos hrn_dos hu hrn_le
  rw [hker, hrn_dos]
  exact eigenvectorCondKernel_compl_locSet_le hT ρ η hpos.1 hpos.2 hu hrn_le

end ConditionalLocalization
end LocalizationTransfer

end Papers.arxiv_2406_07035
