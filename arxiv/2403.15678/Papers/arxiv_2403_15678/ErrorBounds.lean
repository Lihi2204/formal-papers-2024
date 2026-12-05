module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe-André Luneau,
   "Conservative Surrogate Models for Optimization with the Active Subspace Method",
   arXiv:2403.15678 (v1), https://arxiv.org/abs/2403.15678
   (DOI: 10.1080/0305215X.2025.2453542). Original paper copyright (c) 2024
   Philippe-André Luneau, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied.
   See README.md. -/
public import Papers.arxiv_2403_15678.GaussianProcess
public import Papers.arxiv_2403_15678.PoincareSlice
public import Papers.arxiv_2403_15678.SubspaceError

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Active Subspace, Monte Carlo, and Biased GPR Mean-Squared Error Bounds

Mean-squared $L^2(\mu_\rho)$ error bounds for the Active Subspace Method (ASM), conditional Monte
Carlo estimation, Gaussian process regression (GPR), and constant-bias GPR surrogates on convex
bounded domains from Sections 2.1 and 3.1 of `arXiv:2403.15678v1`, formalized in Lean under
standard Lean axioms.

## Main declarations

* `ActiveSubspace.normL2Rho_sub_biasedGpr_le`: deterministic $L^2(\mu_\rho)$ error bound for
  constant-bias GPR surrogates.
* `ActiveSubspace.normL2Rho_sub_activeSubspaceFun_le`: unconditional active-subspace conditional
  expectation $L^2(\mu_\rho)$ error bound on convex bounded domains.
* `ActiveSubspace.rmseRho_sub_gpr_le`, `ActiveSubspace.exists_normL2Rho_sub_gpr_le`: composite
  ASM–MC–GPR $L^2(\mu_\rho)$ mean-squared error bound and realization existence form.
* `ActiveSubspace.rmseRho_sub_biasedGpr_le`,
  `ActiveSubspace.rmseRho_sub_biasedGpr_le_of_gain_le_one`,
  `ActiveSubspace.rmseRho_sub_biasedGpr_le_of_biased_mse`: gain-weighted, unit-gain, and biased-MSE
  $L^2(\mu_\rho)$ error bounds for biased GPR surrogates.

## Source correspondence

* Section 2.1 (`\label{thm:errbound}`, `draft.tex:193-207` of `arXiv:2403.15678v1`; citing Paul G.
  Constantine, *Active Subspaces*, SIAM, 2015, Theorems 3.1, 4.4, and 4.7):
  `ActiveSubspace.normL2Rho_sub_activeSubspaceFun_le`, `ActiveSubspace.rmseRho_sub_gpr_le`,
  `ActiveSubspace.exists_normL2Rho_sub_gpr_le`.
* Section 3.1 (`\label{thm:errbound2}`, `draft.tex:272-294` of `arXiv:2403.15678v1`):
  `ActiveSubspace.normL2Rho_sub_biasedGpr_le`, `ActiveSubspace.rmseRho_sub_biasedGpr_le`,
  `ActiveSubspace.rmseRho_sub_biasedGpr_le_of_gain_le_one`,
  `ActiveSubspace.rmseRho_sub_biasedGpr_le_of_biased_mse`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Matrix Real Topology ENNReal

namespace Papers.arxiv_2403_15678
namespace ActiveSubspace

local notation "Euc[" n "]" => EuclideanSpace ℝ (Fin n)
local notation "Orth[" D "]" => Matrix.orthogonalGroup (Fin D) ℝ
local notation "eSing" => EuclideanSpace.single
local notation "toELin" => Matrix.toEuclideanLin
local notation "evAll" => Eventually.of_forall
local notation "fUniv" => Finset.univ
local notation "rMeas" => rhoMeasure
local notation "nL2" => normL2Rho
local notation "gCov" => gradCovMatrix
local notation "mDens" => marginalActiveDensity
local notation "cDens" => condInactiveDensity
local notation "jDens" => jointDensity
local notation "asFun" => activeSubspaceFun
local notation "aProj" => activeProj
local notation "iProj" => inactiveProj
local notation "aMat" => activeMatrix
local notation "iMat" => inactiveMatrix
local notation "iMatIso" => inactiveMatrixIsometry
local notation "recX" => reconstruct
local notation "mcEst" => mcEstimator
local notation "bmcEst" => biasedMcEstimator
local notation "bGain" => gprBiasGain
local notation "bMean" => biasedGprMean
local notation "uDens" => uniformDensityOn
local notation "uDens_nn" => uniformDensityOn_nonneg
local notation "uDens_int" => integrable_uniformDensityOn
local notation "uDens_one" => integral_uniformDensityOn
local notation "cMeas" => condInactiveMeasure
local notation "rL2" => rmseRho

/-! ### 1. Deterministic Biased GPR Error Bound -/

section DeterministicBiasedGpr
variable {d D s : ℕ}

/-- **Deterministic biased GPR $L^2(\mu_\rho)$ error bound** for `0 ≤ β`. -/
theorem normL2Rho_sub_biasedGpr_le (hd : d ≤ D) (What : Matrix (Fin D) (Fin D) ℝ)
    {ρ f : EuclideanSpace ℝ (Fin D) → ℝ} (hρ_nn : ∀ x, 0 ≤ ρ x)
    (hρ_meas : AEStronglyMeasurable ρ volume)
    {k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {yTr : Fin s → EuclideanSpace ℝ (Fin d)} {σ : ℝ} {fTr : Fin s → ℝ}
    (h0_lp : MemLp (fun x ↦ f x - gprMean k yTr σ fTr (activeProj hd What x)) 2 (rhoMeasure ρ))
    (hGain_lp : MemLp (fun x ↦ gprBiasGain k yTr σ (activeProj hd What x)) 2 (rhoMeasure ρ))
    {B₀ : ℝ} (h0_err : normL2Rho ρ (fun x ↦ f x - gprMean k yTr σ fTr (activeProj hd What x)) ≤ B₀)
    {β : ℝ} (hβ : 0 ≤ β) :
    normL2Rho ρ (fun x ↦ f x - biasedGprMean k yTr σ fTr β (activeProj hd What x)) ≤
      B₀ + β * normL2Rho ρ (fun x ↦ gprBiasGain k yTr σ (activeProj hd What x)) := by
  rw [show (fun x ↦ f x - bMean k yTr σ fTr β (aProj hd What x)) =
      (fun x ↦ f x - gprMean k yTr σ fTr (aProj hd What x)) -
        fun x ↦ β * bGain k yTr σ (aProj hd What x) by
    ext x; rw [Pi.sub_apply, biasedGprMean_eq_add_mul_gprBiasGain]; ring]
  refine (normL2Rho_sub_le hρ_nn hρ_meas h0_lp (hGain_lp.const_mul β)).trans ?_
  rw [normL2Rho_const_mul hβ]; exact add_le_add_left h0_err _

end DeterministicBiasedGpr

/-! ### 2. Slice Fubini Identities and Conditional Monte Carlo $L^2$ Reduction -/

section UniformConvexHelpers
variable {Ω : Type*} [MeasurableSpace Ω] {d D m N : ℕ}

private theorem isFiniteMeasure_rhoMeasure_of_integrable {ρ : Euc[D] → ℝ}
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_int : Integrable ρ volume) : IsFiniteMeasure (rMeas ρ) := by
  refine ⟨?_⟩; rw [rhoMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hρ_int (evAll hρ_nn)]; exact ENNReal.ofReal_lt_top

private theorem exists_normL2Rho_le_of_rmseRho_le (P : Measure Ω) [IsProbabilityMeasure P]
    {ρ : Euc[D] → ℝ} (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_int : Integrable ρ volume)
    {G : Ω → Euc[D] → ℝ} (hG : MemLp (uncurry G) 2 (P.prod (rhoMeasure ρ)))
    {B : ℝ} (hle : rmseRho P ρ G ≤ B) : ∃ ω : Ω, normL2Rho ρ (G ω) ≤ B := by
  have hB_nn : 0 ≤ B := (rmseRho_nonneg P ρ G).trans hle
  have : IsFiniteMeasure (rMeas ρ) := isFiniteMeasure_rhoMeasure_of_integrable hρ_nn hρ_int
  have hu_int : Integrable (fun ω ↦ nL2 ρ (G ω) ^ 2) P :=
    hG.integrable_sq.integral_prod_left.congr (evAll fun ω ↦ by
      dsimp only; rw [normL2Rho_eq_sqrt_integral_rhoMeasure hρ_nn hρ_int.aestronglyMeasurable,
        Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]; rfl)
  have hInt_le : ∫ ω, nL2 ρ (G ω) ^ 2 ∂P ≤ B ^ 2 := by
    have hsq := pow_le_pow_left₀ (rmseRho_nonneg P ρ G) hle 2
    rwa [rmseRho_def, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at hsq
  by_contra! hgt
  have hsub_nn : (0 : Ω → ℝ) ≤ fun ω ↦ nL2 ρ (G ω) ^ 2 - B ^ 2 :=
    fun ω ↦ sub_nonneg.mpr (pow_le_pow_left₀ hB_nn (hgt ω).le 2)
  have h0 : ∫ ω, (nL2 ρ (G ω) ^ 2 - B ^ 2) ∂P = 0 := le_antisymm
    (by rw [integral_sub hu_int (integrable_const _), integral_const]; simp; linarith)
    (integral_nonneg hsub_nn)
  obtain ⟨ω₀, hω₀⟩ := ((integral_eq_zero_iff_of_nonneg hsub_nn
    (hu_int.sub (integrable_const _))).mp h0).exists
  have hlt := pow_lt_pow_left₀ (hgt ω₀) hB_nn two_ne_zero
  simp only [Pi.zero_apply] at hω₀; linarith

private theorem ae_mem_of_rho_eq_zero {q : Euc[m] → ℝ} {S : Set Euc[m]} (hS : MeasurableSet S)
    (h0 : ∀ x ∉ S, q x = 0) : ∀ᵐ x ∂(rMeas q), x ∈ S := by
  rw [ae_iff, show {a | a ∉ S} = Sᶜ from rfl, rhoMeasure_def, withDensity_apply _ hS.compl,
    lintegral_congr_ae (g := 0) ((ae_restrict_mem hS.compl).mono fun x hx ↦ by simp [h0 x hx])]
  simp

private theorem integrable_mul_uDens {X : Set Euc[D]} (hX_meas : MeasurableSet X)
    (hX_bdd : Bornology.IsBounded X) {H : Euc[D] → ℝ} (hH_meas : Measurable H) {M : ℝ}
    (hH_le : ∀ x ∈ X, |H x| ≤ M) : Integrable (fun x ↦ H x * uDens X x) volume := by
  classical
  refine ((uDens_int hX_meas hX_bdd).const_mul M).mono'
    (hH_meas.aestronglyMeasurable.mul (uDens_int hX_meas hX_bdd).aestronglyMeasurable)
    (evAll fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (uDens_nn X x)]
  by_cases hx : x ∈ X
  · exact mul_le_mul_of_nonneg_right (hH_le x hx) (uDens_nn X x)
  · simp [uniformDensityOn_def, hx]

private theorem measurable_rec_comp {α : Type*} [MeasurableSpace α] (hd : d ≤ D)
    (What : Matrix (Fin D) (Fin D) ℝ) {u : α → Euc[d]} {v : α → Euc[D - d]}
    (hu : Measurable u) (hv : Measurable v) : Measurable (fun a ↦ recX hd What (u a) (v a)) := by
  simp_rw [reconstruct_def]; fun_prop

private theorem slice_integral_uDens (hd : d ≤ D) {What : Matrix (Fin D) (Fin D) ℝ}
    (hWhat : What ∈ Orth[D]) {X : Set Euc[D]} (hX_meas : MeasurableSet X)
    (H : Euc[D] → ℝ) (y : Euc[d]) :
    (∫ z, H (recX hd What y z) * uDens X (recX hd What y z)) =
      (volume.real X)⁻¹ * ∫ z in {z | recX hd What y z ∈ X}, H (recX hd What y z) := by
  classical
  have hK_m : MeasurableSet {z | recX hd What y z ∈ X} := by
    simpa [reconstruct_def] using measurableSet_slice hX_meas _ (iMatIso hd What hWhat)
  rw [show (fun z ↦ H (recX hd What y z) * uDens X (recX hd What y z)) =
      fun z ↦ (volume.real X)⁻¹ * {z' | recX hd What y z' ∈ X}.indicator
        (fun z' ↦ H (recX hd What y z')) z by
    ext z; by_cases hz : recX hd What y z ∈ X <;> simp [uniformDensityOn_def, hz]; ring,
    integral_const_mul, integral_indicator hK_m]

private theorem measurable_and_bound_asFun (hd : d ≤ D) (What : Matrix (Fin D) (Fin D) ℝ)
    {X : Set Euc[D]} (hX_meas : MeasurableSet X) {g : Euc[D] → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : 0 ≤ C) (hg_le : ∀ x ∈ X, |g x| ≤ C) :
    Measurable (asFun hd What (uDens X) g) ∧ Measurable (mDens hd What (uDens X)) ∧
      ∀ y, |asFun hd What (uDens X) g y| ≤ C := by
  let ρ := uDens X; have hrec := measurable_rec_comp hd What measurable_fst measurable_snd
  have hJ_m : StronglyMeasurable (fun p : Euc[d] × _ ↦ jDens hd What ρ p.1 p.2) := by
    simp_rw [jointDensity_def]
    exact ((measurable_const.mul (measurable_const.indicator hX_meas)).comp hrec).stronglyMeasurable
  have hm_m : Measurable (mDens hd What ρ) := by
    rw [show mDens hd What ρ = _ from funext (marginalActiveDensity_def hd What _)]
    exact hJ_m.integral_prod_right'.measurable
  have ha_eq : asFun hd What ρ g = fun y ↦
      (∫ z, g (recX hd What y z) * jDens hd What ρ y z) / mDens hd What ρ y := by
    ext y; rw [activeSubspaceFun_def]; simp_rw [condInactiveDensity_def, ← mul_div_assoc]
    exact integral_div _ _
  refine ⟨ha_eq ▸ (((hg.comp hrec).stronglyMeasurable.mul
    hJ_m).integral_prod_right'.measurable).div hm_m, hm_m, fun y ↦ ?_⟩
  by_cases hm0 : mDens hd What (uDens X) y = 0
  · rw [activeSubspaceFun_def]; simp_rw [condInactiveDensity_def, hm0, div_zero, mul_zero]
    simpa using hC
  · have hInt : Integrable (fun z ↦ jDens hd What ρ y z) volume := by
      by_contra hni; exact hm0 (by rw [marginalActiveDensity_def, integral_undef hni])
    have hp : 0 < mDens hd What ρ y :=
      lt_of_le_of_ne (integral_nonneg fun _ ↦ uDens_nn X _) (Ne.symm hm0)
    have hc_int : Integrable (cDens hd What ρ y) volume := by
      rw [show cDens hd What ρ y = _ from funext (condInactiveDensity_def hd What _ y)]
      exact hInt.div_const _
    rw [← Real.norm_eq_abs, activeSubspaceFun_def]
    refine (norm_integral_le_of_norm_le (hc_int.const_mul C) (evAll fun z ↦ ?_)).trans_eq ?_
    · have hcn : 0 ≤ cDens hd What ρ y z := by
        rw [condInactiveDensity_def, jointDensity_def]; exact div_nonneg (uDens_nn X _) hp.le
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hcn]
      by_cases hz : recX hd What y z ∈ X
      · exact mul_le_mul_of_nonneg_right (hg_le _ hz) hcn
      · simp [condInactiveDensity_def, jointDensity_def, ρ, uniformDensityOn_def, hz]
    · rw [integral_const_mul]; simp_rw [condInactiveDensity_def]
      rw [integral_div, ← marginalActiveDensity_def, div_self hm0, mul_one]

private theorem integral_mul_uDens_eq_slice (hd : d ≤ D) {What : Matrix (Fin D) (Fin D) ℝ}
    (hWhat : What ∈ Orth[D]) {X : Set Euc[D]} (hX_meas : MeasurableSet X) {H : Euc[D] → ℝ}
    (hInt : Integrable (fun x ↦ H x * uDens X x) volume) :
    Integrable (fun y ↦ (volume.real X)⁻¹ *
        ∫ z in {z | recX hd What y z ∈ X}, H (recX hd What y z)) volume ∧
      (∫ x, H x * uDens X x) = ∫ y, (volume.real X)⁻¹ *
        ∫ z in {z | recX hd What y z ∈ X}, H (recX hd What y z) := by
  let e : (Euc[d] × Euc[D - d]) ≃ᵐ Euc[D] :=
    (MeasurableEquiv.toLp 2 _).trans (reconstructEquiv hd hWhat).toMeasurableEquiv
  let Φ : Euc[d] × Euc[D - d] → ℝ :=
    fun p ↦ H (recX hd What p.1 p.2) * uDens X (recX hd What p.1 p.2)
  have he_ap : ∀ p, e p = recX hd What p.1 p.2 := fun _ ↦ rfl
  have he_mp : MeasurePreserving e volume volume :=
    (measurePreserving_reconstructEquiv hd hWhat).comp (WithLp.volume_preserving_toLp Euc[d] _)
  have hprod : Integrable Φ volume := by
    simpa only [Function.comp_def, he_ap, Φ] using
      (he_mp.integrable_comp_emb e.measurableEmbedding).mpr hInt
  have hprod' : Integrable Φ (volume.prod volume) := by rwa [← Measure.volume_eq_prod]
  refine ⟨hprod'.integral_prod_left.congr
    (evAll (slice_integral_uDens hd hWhat hX_meas H)), ?_⟩
  have hcomp := (he_mp.integral_comp e.measurableEmbedding fun x ↦ H x * uDens X x).symm
  simp only [he_ap] at hcomp; rw [hcomp, show (∫ p, Φ p) = ∫ y, ∫ z, Φ (y, z) by
    simpa [Measure.volume_eq_prod] using integral_prod Φ hprod]
  exact integral_congr_ae (evAll (slice_integral_uDens hd hWhat hX_meas H))

private theorem exists_bound_of_continuous {X : Set Euc[D]} (hX_bdd : Bornology.IsBounded X)
    {g : Euc[D] → ℝ} (hg : Continuous g) : ∃ C ≥ 0, ∀ x ∈ X, |g x| ≤ C := by
  obtain ⟨M, hM⟩ := hX_bdd.isCompact_closure.exists_bound_of_continuousOn hg.continuousOn
  exact ⟨max 0 M, le_max_left 0 M, fun x hx ↦
    (Real.norm_eq_abs (g x) ▸ hM x (subset_closure hx)).trans (le_max_right 0 M)⟩

private theorem memLp_rhoMeasure_of_continuous {X : Set Euc[D]} (hX_meas : MeasurableSet X)
    (hX_bdd : Bornology.IsBounded X) (hX_pos : 0 < volume X) {g : Euc[D] → ℝ} (hg : Continuous g) :
    MemLp g 2 (rMeas (uDens X)) := by
  have : IsProbabilityMeasure (rMeas (uDens X)) :=
    isProbabilityMeasure_rhoMeasure (uDens_nn X) (uDens_one hX_meas hX_bdd hX_pos)
  obtain ⟨C, _, hgC⟩ := exists_bound_of_continuous hX_bdd hg
  exact MemLp.of_bound hg.aestronglyMeasurable C
    ((ae_mem_of_rho_eq_zero hX_meas fun x hx ↦ by simp [uniformDensityOn_def, hx]).mono
      fun x hx ↦ Real.norm_eq_abs (g x) ▸ hgC x hx)

private theorem memLp_const_omega_of_continuous (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Set Euc[D]} (hX_meas : MeasurableSet X) (hX_bdd : Bornology.IsBounded X)
    (hX_pos : 0 < volume X) {g : Euc[D] → ℝ} (hg : Continuous g) :
    MemLp (uncurry fun (_ : Ω) x ↦ g x) 2 (P.prod (rMeas (uDens X))) := by
  have : IsProbabilityMeasure (rMeas (uDens X)) :=
    isProbabilityMeasure_rhoMeasure (uDens_nn X) (uDens_one hX_meas hX_bdd hX_pos)
  exact (memLp_rhoMeasure_of_continuous hX_meas hX_bdd hX_pos hg).comp_snd P

private theorem integral_comp_aProj_mul_rho (hd : d ≤ D) {What : Matrix (Fin D) (Fin D) ℝ}
    (hWhat : What ∈ Orth[D]) {X : Set Euc[D]} (hX_meas : MeasurableSet X)
    (hX_bdd : Bornology.IsBounded X) {ψ : Euc[d] → ℝ} (hψ_m : Measurable ψ) {M : ℝ}
    (hψ_le : ∀ y, |ψ y| ≤ M) :
    let ρ := uDens X; (∫ x, ψ (aProj hd What x) * ρ x) = ∫ y, ψ y * mDens hd What ρ y := by
  intro ρ; rw [← integral_activeSubspaceFun_mul_marginalActiveDensity hd hWhat (ρ := ρ)
    (f := fun x ↦ ψ (aProj hd What x)) (uDens_nn X) (uDens_int hX_meas hX_bdd)
    (integrable_mul_uDens hX_meas hX_bdd (hψ_m.comp (aProj hd What).measurable) fun _ _ ↦ hψ_le _)]
  refine integral_congr_ae (evAll fun y ↦ ?_); dsimp only
  by_cases hpy : mDens hd What ρ y = 0; · simp [hpy]
  congr 1; rw [activeSubspaceFun_def]; simp_rw [activeProj_reconstruct hd hWhat]
  rw [integral_const_mul]; simp_rw [condInactiveDensity_def]
  rw [integral_div, ← marginalActiveDensity_def, div_self hpy, mul_one]

private theorem sq_sub_asFun_props (hd : d ≤ D) (What : Matrix (Fin D) (Fin D) ℝ)
    {X : Set Euc[D]} (hX_meas : MeasurableSet X) (hX_bdd : Bornology.IsBounded X)
    {f : Euc[D] → ℝ} (hf : Continuous f) :
    let ρ := uDens X; let H₁ := fun x ↦ (f x - asFun hd What ρ f (aProj hd What x)) ^ 2
    ∃ M ≥ 0, Measurable H₁ ∧ (∀ x ∈ X, |H₁ x| ≤ M) ∧ Integrable (fun x ↦ H₁ x * ρ x) volume := by
  intro ρ H₁; obtain ⟨C, hC_nn, hf_le⟩ := exists_bound_of_continuous hX_bdd hf
  obtain ⟨has_m, _, has_le⟩ := measurable_and_bound_asFun hd What hX_meas hf.measurable hC_nn hf_le
  have hH₁_m : Measurable H₁ :=
    (hf.measurable.sub (has_m.comp (aProj hd What).measurable)).pow_const 2
  have hH₁_le : ∀ x ∈ X, |H₁ x| ≤ (2 * C) ^ 2 := fun x hx ↦ by
    dsimp only [H₁]; rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (f x - _)]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((abs_sub _ _).trans ((add_le_add (hf_le x hx) (has_le _)).trans_eq (two_mul C).symm)) 2
  exact ⟨(2 * C) ^ 2, sq_nonneg _, hH₁_m, hH₁_le, integrable_mul_uDens hX_meas hX_bdd hH₁_m hH₁_le⟩

private theorem memLp_and_rmseRho_mcEst_sub_asFun [NeZero N] (hd : d ≤ D) (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Set Euc[D]} (hX_meas : MeasurableSet X)
    (hX_bdd : Bornology.IsBounded X) (hX_pos : 0 < volume X) {What : Matrix (Fin D) (Fin D) ℝ}
    (hWhat : What ∈ Orth[D]) {f : Euc[D] → ℝ} (hf : Continuous f)
    {Z : Ω → Euc[d] → Fin N → Euc[D - d]} (hZ_meas : Measurable (uncurry Z))
    (hZ_law : ∀ y, 0 < mDens hd What (uDens X) y →
      Measure.map (fun ω ↦ Z ω y) P = Measure.pi (fun _ : Fin N ↦ cMeas hd What (uDens X) y)) :
    let ρ := uDens X
    MemLp (uncurry fun ω x ↦ mcEst hd What f (aProj hd What x) (Z ω (aProj hd What x)))
      2 (P.prod (rMeas ρ)) ∧
      rL2 P ρ (fun ω x ↦ mcEst hd What f (aProj hd What x) (Z ω (aProj hd What x)) -
        asFun hd What ρ f (aProj hd What x)) =
        (1 / √(N : ℝ)) * nL2 ρ (fun x ↦ f x - asFun hd What ρ f (aProj hd What x)) := by
  classical
  intro ρ; have hρ_nn := uDens_nn X; have hρ_int := uDens_int hX_meas hX_bdd
  have : IsProbabilityMeasure (rMeas ρ) :=
    isProbabilityMeasure_rhoMeasure hρ_nn (uDens_one hX_meas hX_bdd hX_pos)
  obtain ⟨C, hC_nn, hf_le⟩ := exists_bound_of_continuous hX_bdd hf
  obtain ⟨has_meas, hm_meas, has_le⟩ :=
    measurable_and_bound_asFun hd What hX_meas hf.measurable hC_nn hf_le
  have hae_pos : ∀ᵐ x ∂(rMeas ρ), 0 < mDens hd What ρ (aProj hd What x) := by
    let U : Set Euc[d] := {y | mDens hd What ρ y ≤ 0}; let B₀ : Set Euc[D] := aProj hd What ⁻¹' U
    have hU_m : MeasurableSet U := measurableSet_Iic.preimage hm_meas
    have hzero : ∫ x, B₀.indicator (fun _ ↦ (1 : ℝ)) x ∂(rMeas ρ) = 0 := by
      rw [integral_rhoMeasure_eq hρ_nn hρ_int.aestronglyMeasurable,
        show (fun x ↦ B₀.indicator (fun _ ↦ (1 : ℝ)) x * ρ x) =
          fun x ↦ U.indicator (fun _ ↦ (1 : ℝ)) (aProj hd What x) * ρ x from rfl,
        integral_comp_aProj_mul_rho hd hWhat hX_meas hX_bdd (measurable_const.indicator hU_m)
          (M := 1) fun y ↦ by by_cases hy : y ∈ U <;> simp [hy]]
      refine integral_eq_zero_of_ae (evAll fun y ↦ ?_); simp only [Pi.zero_apply]
      by_cases hy : y ∈ U
      · have hm0 : mDens hd What ρ y = 0 := le_antisymm hy (integral_nonneg fun _ ↦ hρ_nn _)
        simp [ρ, hm0]
      · simp [hy]
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun x ↦ Set.indicator_nonneg
      (fun _ _ ↦ zero_le_one) x) ((integrable_const (1 : ℝ)).indicator
        (hU_m.preimage (aProj hd What).measurable))).mp hzero] with x hx
    by_contra hnp; have hmem : x ∈ B₀ := not_lt.mp hnp
    rw [Pi.zero_apply, Set.indicator_of_mem hmem] at hx; norm_num at hx
  let H₁ := fun x ↦ (f x - asFun hd What ρ f (aProj hd What x)) ^ 2
  obtain ⟨M₁, hM₁_nn, hH₁_m, hH₁_le, hH₁_int⟩ := sq_sub_asFun_props hd What hX_meas hX_bdd hf
  obtain ⟨hS_meas, _, hS_le⟩ := measurable_and_bound_asFun hd What hX_meas hH₁_m hM₁_nn hH₁_le
  have hfiber : ∀ {y}, 0 < mDens hd What ρ y → (∀ᵐ ω ∂P, ‖mcEst hd What f y (Z ω y)‖ ≤ C) ∧
      (∫ ω, (mcEst hd What f y (Z ω y) - asFun hd What ρ f y) ^ 2 ∂P) =
        (N : ℝ)⁻¹ * asFun hd What ρ H₁ y := fun {y} hy ↦ by
    let μ := cMeas hd What ρ y
    have hK_m : MeasurableSet {z | recX hd What y z ∈ X} := by
      simpa [reconstruct_def] using measurableSet_slice hX_meas _ (iMatIso hd What hWhat)
    have hae_K : ∀ᵐ z₀ ∂μ, z₀ ∈ {z | recX hd What y z ∈ X} :=
      ae_mem_of_rho_eq_zero hK_m fun z hz ↦ by
        change recX hd What y z ∉ X at hz
        simp [condInactiveDensity_def, jointDensity_def, ρ, uniformDensityOn_def, hz]
    have : IsProbabilityMeasure μ := isProbabilityMeasure_condInactiveMeasure hd What hρ_nn hy
    have hcont_z : Continuous (fun z₀ ↦ f (recX hd What y z₀)) := by
      simp_rw [reconstruct_def]; fun_prop
    have hf_slice_lp : MemLp (fun z₀ ↦ f (recX hd What y z₀)) 2 μ := MemLp.of_bound
      hcont_z.aestronglyMeasurable C (hae_K.mono fun z₀ hz₀ ↦ Real.norm_eq_abs _ ▸ hf_le _ hz₀)
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hae_pi : ∀ᵐ z ∂Measure.pi (fun _ : Fin N ↦ μ), ‖mcEst hd What f y z‖ ≤ C := by
      filter_upwards [eventually_all.mpr fun i ↦
        (measurePreserving_eval (fun _ : Fin N ↦ μ) i).quasiMeasurePreserving.ae hae_K] with z hz
      rw [Real.norm_eq_abs, mcEstimator_def, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (N : ℝ)⁻¹)]
      exact (mul_le_mul_of_nonneg_left
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hf_le _ (hz i)))
        (by positivity)).trans_eq (by simp; field_simp [hN_ne])
    have hZY_m : Measurable (fun ω ↦ Z ω y) := hZ_meas.comp (measurable_id.prodMk measurable_const)
    have hmc_cont : Continuous (mcEstimator (N := N) hd What f y) := by
      rw [show mcEstimator (N := N) hd What f y = _ from funext (mcEstimator_def hd What f y)]
      exact continuous_const.mul (continuous_finsetSum fUniv fun i _ ↦
        hcont_z.comp (continuous_apply i))
    refine ⟨(ae_map_iff hZY_m.aemeasurable
      (isClosed_le hmc_cont.norm continuous_const).measurableSet).mp (hZ_law y hy ▸ hae_pi), ?_⟩
    rw [← integral_map hZY_m.aemeasurable
      (f := fun z ↦ (mcEst hd What f y z - asFun hd What ρ f y) ^ 2)
      ((hmc_cont.sub continuous_const).pow 2).aestronglyMeasurable, hZ_law y hy,
      integral_sq_mcEstimator_sub_activeSubspaceFun hd What hρ_nn hy hf_slice_lp,
      activeSubspaceFun_def hd What ρ H₁ y]
    dsimp only [H₁, ρ]; simp_rw [activeProj_reconstruct hd hWhat]
  let A₁ := aProj hd What
  let Fmc : Ω × Euc[D] → ℝ := uncurry fun ω x ↦ mcEst hd What f (A₁ x) (Z ω (A₁ x))
  have hFmc_m : Measurable Fmc := by
    rw [show Fmc = fun p ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, f (recX hd What (A₁ p.2) (Z p.1 (A₁ p.2) i))
      from funext fun _ ↦ mcEstimator_def _ _ _ _ _]
    exact measurable_const.mul (Finset.measurable_sum fUniv fun i _ ↦
      hf.measurable.comp (measurable_rec_comp hd What (A₁.measurable.comp measurable_snd)
        ((measurable_pi_apply i).comp
          (hZ_meas.comp (measurable_fst.prodMk (A₁.measurable.comp measurable_snd))))))
  have hs_m : MeasurableSet {p | ‖Fmc p‖ ≤ C} := measurableSet_Iic.preimage hFmc_m.norm
  have hFmc_lp : MemLp Fmc 2 (P.prod (rMeas ρ)) :=
    MemLp.of_bound hFmc_m.aestronglyMeasurable C ((Measure.ae_prod_iff_ae_ae hs_m).mpr
      ((Measure.ae_ae_comm hs_m).mpr (hae_pos.mono fun _ hy ↦ (hfiber hy).1)))
  refine ⟨hFmc_lp, ?_⟩
  let Fas : Ω × Euc[D] → ℝ := uncurry fun _ x ↦ asFun hd What ρ f (A₁ x)
  have hFas_lp : MemLp Fas 2 (P.prod (rMeas ρ)) := MemLp.of_bound
    ((has_meas.comp A₁.measurable).comp measurable_snd).aestronglyMeasurable C
    (evAll fun _ ↦ Real.norm_eq_abs _ ▸ has_le _)
  have hdiff_sq_int : Integrable (fun p ↦ (Fmc p - Fas p) ^ 2) (P.prod (rMeas ρ)) :=
    (hFmc_lp.sub hFas_lp).integrable_sq
  have hω_sq : ∀ ω, nL2 ρ (fun x ↦ mcEst hd What f (aProj hd What x) (Z ω (aProj hd What x)) -
      asFun hd What ρ f (aProj hd What x)) ^ 2 =
        ∫ x, (Fmc (ω, x) - Fas (ω, x)) ^ 2 ∂(rMeas ρ) := fun _ ↦ by
    rw [normL2Rho_eq_sqrt_integral_rhoMeasure hρ_nn hρ_int.aestronglyMeasurable,
      Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]; rfl
  rw [rmseRho_def]; simp_rw [hω_sq]
  rw [← integral_prod (fun p ↦ (Fmc p - Fas p) ^ 2) hdiff_sq_int, integral_prod_symm _ hdiff_sq_int]
  dsimp only [Fmc, Fas, A₁, uncurry]
  rw [integral_congr_ae (hae_pos.mono fun _ hy ↦ (hfiber hy).2), integral_const_mul,
    integral_rhoMeasure_eq hρ_nn hρ_int.aestronglyMeasurable,
    integral_comp_aProj_mul_rho hd hWhat hX_meas hX_bdd hS_meas hS_le,
    integral_activeSubspaceFun_mul_marginalActiveDensity hd hWhat hρ_nn hρ_int hH₁_int,
    Real.sqrt_mul (by positivity), Real.sqrt_inv, one_div, ← normL2Rho_def]
end UniformConvexHelpers

/-! ### 3. Composite ASM–MC–GPR and Biased GPR Error Bounds on Convex Bounded Domains -/

section UniformConvexASM
variable {Ω : Type*} [MeasurableSpace Ω] {d D s N : ℕ} (hd : d ≤ D)
  {X : Set (EuclideanSpace ℝ (Fin D))} (hX_conv : Convex ℝ X) (hX_meas : MeasurableSet X)
  (hX_bdd : Bornology.IsBounded X) (hX_pos : 0 < volume X)
  {W What : Matrix (Fin D) (Fin D) ℝ} (hW : W ∈ Matrix.orthogonalGroup (Fin D) ℝ)
  (hWhat : What ∈ Matrix.orthogonalGroup (Fin D) ℝ)
  {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : ContDiff ℝ 1 f) {lam : Fin D → ℝ} (hlam : ∀ i, 0 ≤ lam i)
  (hcov : gradCovMatrix (uniformDensityOn X) f = W * Matrix.diagonal lam * Wᵀ)
  {δ₁ : ℝ} (hδ₁_nonneg : 0 ≤ δ₁)
  (hδ₁ : ‖(Matrix.toEuclideanLin (W - What)).toContinuousLinearMap‖ ≤ δ₁)

include hX_conv hX_meas hX_bdd hX_pos hW hWhat hf hlam hcov hδ₁_nonneg hδ₁ in
/-- **Unconditional active-subspace conditional expectation $L^2(\mu_\rho)$ error bound**. -/
theorem normL2Rho_sub_activeSubspaceFun_le :
    let ρ := uniformDensityOn X
    normL2Rho ρ (fun x ↦ f x - activeSubspaceFun hd What ρ f (activeProj hd What x)) ≤
      √((2 : ℝ) ^ (D - d) / 2) * Metric.diam X * (δ₁ * √(∑ j : Fin d, lam (Fin.castLE hd j)) +
        √(∑ k : Fin (D - d), lam ⟨d + k.1, by omega⟩)) := by
  intro ρ; obtain ⟨_, _, _, _, hH₁_int⟩ := sq_sub_asFun_props hd What hX_meas hX_bdd hf.continuous
  let H₁ := fun x ↦ (f x - asFun hd What ρ f (aProj hd What x)) ^ 2
  let H₂ := fun x ↦
    ‖fderiv ℝ (fun z' ↦ f (recX hd What (aProj hd What x) z')) (iProj hd What x)‖ ^ 2
  have hdf : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have hci : ∀ {H}, Continuous H → Integrable (fun x ↦ H x * ρ x) volume := fun hH ↦ by
    obtain ⟨M, _, hM⟩ := exists_bound_of_continuous hX_bdd hH
    exact integrable_mul_uDens hX_meas hX_bdd hH.measurable hM
  have hgrad_int : ∀ i j, Integrable (fun x ↦ fderiv ℝ f x (eSing i 1) *
      fderiv ℝ f x (eSing j 1) * ρ x) volume :=
    fun _ _ ↦ hci ((hdf.clm_apply continuous_const).mul (hdf.clm_apply continuous_const))
  have hH₂_int : Integrable (fun x ↦ H₂ x * ρ x) volume := hci (by
    rw [show H₂ = fun x ↦ ∑ k, (∑ i, iMat hd What i k * fderiv ℝ f x (eSing i 1)) ^ 2 by
      ext x; dsimp only [H₂]
      rw [norm_fderiv_reconstruct_slice_sq hd What hf, reconstruct_proj_eq hd hWhat x]]
    fun_prop)
  obtain ⟨hH₁_y, hfub₁⟩ := integral_mul_uDens_eq_slice hd hWhat hX_meas hH₁_int
  obtain ⟨hH₂_y, hfub₂⟩ := integral_mul_uDens_eq_slice hd hWhat hX_meas hH₂_int
  have hvX_pos : 0 < volume.real X := ENNReal.toReal_pos hX_pos.ne' hX_bdd.measure_lt_top.ne
  have hslice_le : ∀ y,
      (volume.real X)⁻¹ * ∫ z in {z | recX hd What y z ∈ X}, H₁ (recX hd What y z) ≤
      ((2 : ℝ) ^ (D - d) / 2 * Metric.diam X ^ 2) * ((volume.real X)⁻¹ *
        ∫ z in {z | recX hd What y z ∈ X}, H₂ (recX hd What y z)) := fun y ↦ by
    let K := {z | recX hd What y z ∈ X}; let I₂ := iMatIso hd What hWhat
    have hK_eq : K = {z | toELin (aMat hd What) y + I₂ z ∈ X} := by
      ext z; simp [K, I₂, reconstruct_def]
    simp_rw [show ∀ z, H₁ (recX hd What y z) = (f (recX hd What y z) - asFun hd What ρ f y) ^ 2 from
      fun _ ↦ by simp [H₁, activeProj_reconstruct hd hWhat],
      show ∀ z, H₂ (recX hd What y z) = ‖fderiv ℝ (fun z' ↦ f (recX hd What y z')) z‖ ^ 2 from
      fun _ ↦ by simp [H₂, activeProj_reconstruct hd hWhat, inactiveProj_reconstruct hd hWhat]]
    by_cases h0 : volume K = 0; · simp [K, Measure.restrict_eq_zero.mpr h0]
    have hpos : 0 < volume K := pos_iff_ne_zero.mpr h0
    have hK_meas : MeasurableSet K := hK_eq ▸ measurableSet_slice hX_meas _ I₂
    obtain ⟨hK_conv, hK_bdd, hK_diam⟩ :=
      convex_slice_and_diam_le hX_conv hX_bdd (toELin (aMat hd What) y) I₂
    rw [← hK_eq] at hK_conv hK_bdd hK_diam
    have hgy : ContDiff ℝ 1 (fun z' ↦ f (recX hd What y z')) := by
      simp_rw [reconstruct_def]; exact hf.comp (contDiff_const.add
        (toELin (iMat hd What)).toContinuousLinearMap.contDiff)
    have hmarg : mDens hd What ρ y = (volume.real X)⁻¹ * volume.real K := by
      rw [marginalActiveDensity_def]; simp_rw [jointDensity_def]
      simpa [K, ρ] using slice_integral_uDens hd hWhat hX_meas (fun _ ↦ 1) y
    have has_eq : asFun hd What ρ f y = (volume.real K)⁻¹ * ∫ z' in K, f (recX hd What y z') := by
      rw [activeSubspaceFun_def]
      simp_rw [condInactiveDensity_def, jointDensity_def, ← mul_div_assoc]
      rw [integral_div, slice_integral_uDens hd hWhat hX_meas f y, hmarg,
        mul_div_mul_left _ _ (inv_ne_zero hvX_pos.ne'), div_eq_inv_mul]
    have hpoinc := setIntegral_sq_sub_avg_convex_le hK_conv hK_meas hK_bdd hpos hgy
    rw [← has_eq] at hpoinc
    exact (mul_le_mul_of_nonneg_left (hpoinc.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Metric.diam_nonneg hK_diam 2) (by positivity))
      (integral_nonneg fun _ ↦ sq_nonneg _)))
      (inv_nonneg.mpr ENNReal.toReal_nonneg)).trans_eq (by dsimp only [K, Measure.real]; ring)
  have hInt_bound : ∫ x, H₁ x * ρ x ≤ ((2 : ℝ) ^ (D - d) / 2 * Metric.diam X ^ 2) *
      Matrix.trace ((iMat hd What)ᵀ * gCov ρ f * iMat hd What) := by
    rw [hfub₁, ← integral_norm_fderiv_reconstruct_slice_sq_eq_trace hd hWhat hf hgrad_int]
    change _ ≤ _ * ∫ x, H₂ x * ρ x; rw [hfub₂, ← integral_const_mul]
    exact integral_mono hH₁_y (hH₂_y.const_mul _) hslice_le
  rw [normL2Rho_def]; refine (Real.sqrt_le_sqrt hInt_bound).trans ?_
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_sq Metric.diam_nonneg, hcov]
  exact mul_le_mul_of_nonneg_left (sqrt_subspacePerturb_trace_le hd hW hWhat hlam hδ₁_nonneg hδ₁)
    (mul_nonneg (Real.sqrt_nonneg _) Metric.diam_nonneg)

section RandomizedUniformConvexASM
variable [NeZero N] (P : Measure Ω) [IsProbabilityMeasure P]
  {Z : Ω → EuclideanSpace ℝ (Fin d) → Fin N → EuclideanSpace ℝ (Fin (D - d))}
  (hZ_meas : Measurable (uncurry Z))
  (hZ_law : ∀ y, 0 < marginalActiveDensity hd What (uniformDensityOn X) y →
    Measure.map (fun ω ↦ Z ω y) P =
      Measure.pi (fun _ : Fin N ↦ condInactiveMeasure hd What (uniformDensityOn X) y))

include hX_conv hX_meas hX_bdd hX_pos hW hWhat hf hlam hcov hδ₁_nonneg hδ₁ hZ_meas hZ_law

private theorem rmseRho_sub_mcEst_le :
    rL2 P (uDens X) (fun ω x ↦ f x - mcEst hd What f (aProj hd What x) (Z ω (aProj hd What x))) ≤
      √((2 : ℝ) ^ (D - d) / 2) * Metric.diam X * (1 + 1 / √(N : ℝ)) *
        (δ₁ * √(∑ j : Fin d, lam (Fin.castLE hd j)) +
          √(∑ k : Fin (D - d), lam ⟨d + k.1, by omega⟩)) := by
  let ρ := uDens X; let A₁ := aProj hd What
  have : IsProbabilityMeasure (rMeas ρ) :=
    isProbabilityMeasure_rhoMeasure (uDens_nn X) (uDens_one hX_meas hX_bdd hX_pos)
  obtain ⟨C, hC_nn, hf_le⟩ := exists_bound_of_continuous hX_bdd hf.continuous
  obtain ⟨has_meas, _, has_le⟩ :=
    measurable_and_bound_asFun hd What hX_meas hf.continuous.measurable hC_nn hf_le
  obtain ⟨hFmc_lp, hmc_rmse⟩ := memLp_and_rmseRho_mcEst_sub_asFun hd P hX_meas hX_bdd hX_pos hWhat
    hf.continuous hZ_meas hZ_law
  have has_lp : MemLp (uncurry fun (_ : Ω) x ↦ asFun hd What ρ f (A₁ x)) 2 (P.prod (rMeas ρ)) :=
    (MemLp.of_bound (has_meas.comp A₁.measurable).aestronglyMeasurable C
      (evAll fun _ ↦ Real.norm_eq_abs _ ▸ has_le _)).comp_snd P
  rw [show (fun ω x ↦ f x - mcEst hd What f (A₁ x) (Z ω (A₁ x))) =
    fun ω x ↦ (f x - asFun hd What ρ f (A₁ x)) -
      (mcEst hd What f (A₁ x) (Z ω (A₁ x)) - asFun hd What ρ f (A₁ x)) by ext; ring]
  refine (rmseRho_sub_le P (uDens_nn X) (uDens_int hX_meas hX_bdd) ?_ ?_).trans ?_
  · exact (memLp_const_omega_of_continuous P hX_meas hX_bdd hX_pos hf.continuous).sub has_lp
  · exact hFmc_lp.sub has_lp
  · rw [rmseRho_const_omega, hmc_rmse]
    have hasm := normL2Rho_sub_activeSubspaceFun_le hd hX_conv hX_meas hX_bdd hX_pos hW hWhat hf
      hlam hcov hδ₁_nonneg hδ₁
    exact (by ring : _ = (1 + 1 / √(N : ℝ)) * _).trans_le
      ((mul_le_mul_of_nonneg_left hasm (by positivity)).trans_eq (by ring))

section UnbiasedSurrogate
variable {gGpr : Ω → EuclideanSpace ℝ (Fin d) → ℝ}
  (hgGpr : MemLp (uncurry fun ω x ↦ gGpr ω (activeProj hd What x))
    2 (P.prod (rhoMeasure (uniformDensityOn X)))) {C₂ δ₂ : ℝ}
  (hgpr_err : rmseRho P (uniformDensityOn X) (fun ω x ↦
    mcEstimator hd What f (activeProj hd What x) (Z ω (activeProj hd What x)) -
      gGpr ω (activeProj hd What x)) ≤ C₂ * δ₂)
include hgGpr hgpr_err

/-- **Composite ASM–MC–GPR $L^2(\mu_\rho)$ mean-squared error bound** on convex bounded `X`. -/
theorem rmseRho_sub_gpr_le :
    let ρ := uniformDensityOn X
    rmseRho P ρ (fun ω x ↦ f x - gGpr ω (activeProj hd What x)) ≤
      √((2 : ℝ) ^ (D - d) / 2) * Metric.diam X * (1 + 1 / √(N : ℝ)) *
        (δ₁ * √(∑ j : Fin d, lam (Fin.castLE hd j)) +
          √(∑ k : Fin (D - d), lam ⟨d + k.1, by omega⟩)) + C₂ * δ₂ := by
  intro ρ; let A₁ := aProj hd What
  have hf_lp := memLp_const_omega_of_continuous P hX_meas hX_bdd hX_pos hf.continuous
  have hFmc_lp := (memLp_and_rmseRho_mcEst_sub_asFun hd P hX_meas hX_bdd hX_pos hWhat
    hf.continuous hZ_meas hZ_law).1
  rw [show (fun ω x ↦ f x - gGpr ω (A₁ x)) = fun ω x ↦
      (f x - mcEst hd What f (A₁ x) (Z ω (A₁ x))) +
        (mcEst hd What f (A₁ x) (Z ω (A₁ x)) - gGpr ω (A₁ x)) by ext; ring]
  refine (rmseRho_add_le P (uDens_nn X) (uDens_int hX_meas hX_bdd) ?_ ?_).trans
    (add_le_add (rmseRho_sub_mcEst_le hd hX_conv hX_meas hX_bdd hX_pos hW hWhat hf hlam hcov
      hδ₁_nonneg hδ₁ P hZ_meas hZ_law) hgpr_err)
  · exact hf_lp.sub hFmc_lp
  · exact hFmc_lp.sub hgGpr

/-- **Realization existence form of `ActiveSubspace.rmseRho_sub_gpr_le`**. -/
theorem exists_normL2Rho_sub_gpr_le :
    let ρ := uniformDensityOn X
    ∃ ω : Ω, normL2Rho ρ (fun x ↦ f x - gGpr ω (activeProj hd What x)) ≤
      √((2 : ℝ) ^ (D - d) / 2) * Metric.diam X * (1 + 1 / √(N : ℝ)) *
        (δ₁ * √(∑ j : Fin d, lam (Fin.castLE hd j)) +
          √(∑ k : Fin (D - d), lam ⟨d + k.1, by omega⟩)) + C₂ * δ₂ := by
  refine exists_normL2Rho_le_of_rmseRho_le P (uDens_nn X) (uDens_int hX_meas hX_bdd) ?_
    (rmseRho_sub_gpr_le hd hX_conv hX_meas hX_bdd hX_pos hW hWhat hf hlam hcov hδ₁_nonneg hδ₁ P
      hZ_meas hZ_law hgGpr hgpr_err)
  exact (memLp_const_omega_of_continuous P hX_meas hX_bdd hX_pos hf.continuous).sub hgGpr
end UnbiasedSurrogate

section BiasedSurrogate
variable {k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {yTr : Fin s → EuclideanSpace ℝ (Fin d)} {σ : ℝ} {fTr : Ω → Fin s → ℝ}
  (hgGpr : MemLp (uncurry fun ω x ↦ gprMean k yTr σ (fTr ω) (activeProj hd What x))
    2 (P.prod (rhoMeasure (uniformDensityOn X))))
  (hGain : MemLp (fun x ↦ gprBiasGain k yTr σ (activeProj hd What x))
    2 (rhoMeasure (uniformDensityOn X))) {C₂ δ₂ : ℝ}
  (hgpr_err : rmseRho P (uniformDensityOn X) (fun ω x ↦
    mcEstimator hd What f (activeProj hd What x) (Z ω (activeProj hd What x)) -
      gprMean k yTr σ (fTr ω) (activeProj hd What x)) ≤ C₂ * δ₂) {β : ℝ} (hβ : 0 ≤ β)
include hgGpr hGain hgpr_err hβ

/-- **Gain-weighted biased GPR $L^2(\mu_\rho)$ mean-squared error bound** (`0 ≤ β`). -/
theorem rmseRho_sub_biasedGpr_le :
    let ρ := uniformDensityOn X
    rmseRho P ρ (fun ω x ↦ f x - biasedGprMean k yTr σ (fTr ω) β (activeProj hd What x)) ≤
      √((2 : ℝ) ^ (D - d) / 2) * Metric.diam X * (1 + 1 / √(N : ℝ)) *
        (δ₁ * √(∑ j : Fin d, lam (Fin.castLE hd j)) +
          √(∑ k : Fin (D - d), lam ⟨d + k.1, by omega⟩)) + C₂ * δ₂ +
        β * normL2Rho ρ (fun x ↦ gprBiasGain k yTr σ (activeProj hd What x)) := by
  intro ρ; have : IsProbabilityMeasure (rMeas ρ) :=
    isProbabilityMeasure_rhoMeasure (uDens_nn X) (uDens_one hX_meas hX_bdd hX_pos)
  rw [show (fun ω x ↦ f x - bMean k yTr σ (fTr ω) β (aProj hd What x)) =
      fun ω x ↦ (f x - gprMean k yTr σ (fTr ω) (aProj hd What x)) -
        β * bGain k yTr σ (aProj hd What x) by ext; rw [biasedGprMean_eq_add_mul_gprBiasGain]; ring]
  refine (rmseRho_sub_le P (uDens_nn X) (uDens_int hX_meas hX_bdd) ?_ ?_).trans ?_
  · exact (memLp_const_omega_of_continuous P hX_meas hX_bdd hX_pos hf.continuous).sub hgGpr
  · exact (hGain.const_mul β).comp_snd P
  · rw [rmseRho_const_omega, normL2Rho_const_mul hβ]
    exact add_le_add_left (rmseRho_sub_gpr_le hd hX_conv hX_meas hX_bdd hX_pos hW hWhat hf hlam
      hcov hδ₁_nonneg hδ₁ P hZ_meas hZ_law hgGpr hgpr_err) _

/-- **Unit-gain biased GPR $L^2(\mu_\rho)$ error bound** when `‖V ∘ Ŵ₁ᵀ‖_{2,ρ} ≤ 1` (`0 ≤ β`). -/
theorem rmseRho_sub_biasedGpr_le_of_gain_le_one
    (hGain_le : normL2Rho (uniformDensityOn X)
      (fun x ↦ gprBiasGain k yTr σ (activeProj hd What x)) ≤ 1) :
    let ρ := uniformDensityOn X
    rmseRho P ρ (fun ω x ↦ f x - biasedGprMean k yTr σ (fTr ω) β (activeProj hd What x)) ≤
      √((2 : ℝ) ^ (D - d) / 2) * Metric.diam X * (1 + 1 / √(N : ℝ)) *
        (δ₁ * √(∑ j : Fin d, lam (Fin.castLE hd j)) +
          √(∑ k : Fin (D - d), lam ⟨d + k.1, by omega⟩)) + C₂ * δ₂ + β :=
  (rmseRho_sub_biasedGpr_le hd hX_conv hX_meas hX_bdd hX_pos hW hWhat hf hlam hcov hδ₁_nonneg hδ₁
    P hZ_meas hZ_law hgGpr hGain hgpr_err hβ).trans
    (add_le_add_right ((mul_le_mul_of_nonneg_left hGain_le hβ).trans_eq (mul_one β)) _)
end BiasedSurrogate

/-- **Biased-MSE GPR $L^2(\mu_\rho)$ error bound** under biased training MSE `≤ C₂ * δ₂`. -/
theorem rmseRho_sub_biasedGpr_le_of_biased_mse
    {k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {yTr : Fin s → EuclideanSpace ℝ (Fin d)} {σ : ℝ} {fTr : Ω → Fin s → ℝ} {β : ℝ} (hβ : 0 ≤ β)
    (hbGpr : MemLp (uncurry fun ω x ↦ biasedGprMean k yTr σ (fTr ω) β (activeProj hd What x))
      2 (P.prod (rhoMeasure (uniformDensityOn X)))) {C₂ δ₂ : ℝ}
    (hbgpr_err : rmseRho P (uniformDensityOn X) (fun ω x ↦
      biasedMcEstimator hd What f β (activeProj hd What x) (Z ω (activeProj hd What x)) -
        biasedGprMean k yTr σ (fTr ω) β (activeProj hd What x)) ≤ C₂ * δ₂) :
    let ρ := uniformDensityOn X
    rmseRho P ρ (fun ω x ↦ f x - biasedGprMean k yTr σ (fTr ω) β (activeProj hd What x)) ≤
      √((2 : ℝ) ^ (D - d) / 2) * Metric.diam X * (1 + 1 / √(N : ℝ)) *
        (δ₁ * √(∑ j : Fin d, lam (Fin.castLE hd j)) +
          √(∑ k : Fin (D - d), lam ⟨d + k.1, by omega⟩)) + C₂ * δ₂ + β := by
  intro ρ; let A₁ := aProj hd What
  have : IsProbabilityMeasure (rMeas ρ) :=
    isProbabilityMeasure_rhoMeasure (uDens_nn X) (uDens_one hX_meas hX_bdd hX_pos)
  have hf_lp := memLp_const_omega_of_continuous P hX_meas hX_bdd hX_pos hf.continuous
  have hFmc_lp := (memLp_and_rmseRho_mcEst_sub_asFun hd P hX_meas hX_bdd hX_pos hWhat
    hf.continuous hZ_meas hZ_law).1
  have hβ_lp : MemLp (uncurry fun (_ : Ω) (_ : Euc[D]) ↦ β) 2 (P.prod (rMeas ρ)) := memLp_const β
  have hbmc_lp : MemLp (uncurry fun ω x ↦ bmcEst hd What f β (A₁ x) (Z ω (A₁ x)))
      2 (P.prod (rMeas ρ)) := by
    have heq : uncurry (fun ω x ↦ bmcEst hd What f β (A₁ x) (Z ω (A₁ x))) =
      uncurry (fun ω x ↦ mcEst hd What f (A₁ x) (Z ω (A₁ x))) + uncurry fun _ _ ↦ β := by
      ext; simp [uncurry, biasedMcEstimator_def]
    exact heq ▸ hFmc_lp.add hβ_lp
  rw [show (fun ω x ↦ f x - bMean k yTr σ (fTr ω) β (A₁ x)) = fun ω x ↦
      ((f x - mcEst hd What f (A₁ x) (Z ω (A₁ x))) + (bmcEst hd What f β (A₁ x) (Z ω (A₁ x)) -
        bMean k yTr σ (fTr ω) β (A₁ x))) - β by ext; rw [biasedMcEstimator_def]; ring]
  refine (rmseRho_sub_le P (uDens_nn X) (uDens_int hX_meas hX_bdd) ?_ hβ_lp).trans ?_
  · exact (hf_lp.sub hFmc_lp).add (hbmc_lp.sub hbGpr)
  · rw [rmseRho_const_omega, normL2Rho_const hβ (uDens_one hX_meas hX_bdd hX_pos)]
    refine add_le_add_left ((rmseRho_add_le P (uDens_nn X) (uDens_int hX_meas hX_bdd) ?_ ?_).trans
      (add_le_add (rmseRho_sub_mcEst_le hd hX_conv hX_meas hX_bdd hX_pos hW hWhat hf hlam hcov
        hδ₁_nonneg hδ₁ P hZ_meas hZ_law) hbgpr_err)) _
    · exact hf_lp.sub hFmc_lp
    · exact hbmc_lp.sub hbGpr
end RandomizedUniformConvexASM
end UniformConvexASM

end ActiveSubspace
end Papers.arxiv_2403_15678
