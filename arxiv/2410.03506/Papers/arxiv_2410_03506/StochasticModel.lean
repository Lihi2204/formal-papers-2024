module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa S. Abbas, Zahra Mobini, Hien Quoc
   Ngo, Michail Matthaiou, "Unicast-Multicast Cell-Free Massive MIMO: Gradient-Based Resource
   Allocation", arXiv:2410.03506 (v1), https://arxiv.org/abs/2410.03506v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03506.ChannelEstimation
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.MixedMoments
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Covariance

/-!
# Stochastic System Model, Marginal Laws, and Joint Independence

Stochastic measure and independence foundations of `arXiv:2410.03506v1` (`Globecom.tex`,
Section II-A) on `CFMIMOOutcome`: `standardComplexGaussian1` moments, `IsProbabilityMeasure`
instances, measurability of all channel, pilot, and data projections, marginal `HasLaw`
identities, and joint mutual independence `iIndepFun` of all primitive random variables.
-/

public section
namespace Papers.arxiv_2410_03506
open scoped BigOperators ComplexConjugate ComplexOrder ENNReal Matrix RealInnerProductSpace
open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability

section StandardComplexGaussian
private noncomputable def coord0CLM : (Fin 1 → ℂ) →L[ℝ] ℂ :=
  ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ ↦ ℂ) 0
private lemma standardComplexGaussian1_eq_map_coord0 : standardComplexGaussian1 =
    (properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1).map coord0CLM := by
  rw [standardComplexGaussian1_def]; rfl
/-- `standardComplexGaussian1` is a Borel probability measure on `ℂ`. -/
instance isProbabilityMeasure_standardComplexGaussian1 :
    IsProbabilityMeasure standardComplexGaussian1 := by
  rw [standardComplexGaussian1_def]; infer_instance
/-- `standardComplexGaussian1` is a real Gaussian measure on `ℂ`. -/
instance isGaussian_standardComplexGaussian1 : IsGaussian standardComplexGaussian1 := by
  rw [standardComplexGaussian1_eq_map_coord0]; infer_instance
/-- Every finite $L^p$ moment of the coordinate map on `standardComplexGaussian1` is finite. -/
theorem memLp_id_standardComplexGaussian1 (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun z : ℂ ↦ z) p standardComplexGaussian1 := by
  change MemLp id p standardComplexGaussian1
  rw [standardComplexGaussian1_eq_map_coord0,
    memLp_map_measure_iff aestronglyMeasurable_id coord0CLM.continuous.measurable.aemeasurable]
  simpa only [coord0CLM, Function.comp_def, id_eq, ContinuousLinearMap.proj_apply] using
    memLp_apply_properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1 0 p hp
/-- The mean of `standardComplexGaussian1` is zero: $\mathbb{E}[z] = 0$. -/
theorem integral_id_standardComplexGaussian1 : ∫ z : ℂ, z ∂standardComplexGaussian1 = 0 := by
  change ∫ z : ℂ, id z ∂standardComplexGaussian1 = 0
  rw [standardComplexGaussian1_eq_map_coord0,
    integral_map coord0CLM.continuous.measurable.aemeasurable aestronglyMeasurable_id]
  change ∫ x : Fin 1 → ℂ, coord0CLM x ∂(properComplexGaussianMeasure 0 1) = 0
  rw [coord0CLM.integral_comp_comm (integrable_pi_iff.mpr fun i ↦
      (memLp_apply_properComplexGaussianMeasure 0 1 i 1 (by simp)).integrable le_rfl),
    integral_id_properComplexGaussianMeasure, map_zero]
/-- The second moment $\mathbb{E}[\|z\|^2]$ of `standardComplexGaussian1` equals $1$. -/
theorem integral_norm_sq_standardComplexGaussian1 :
    ∫ z : ℂ, ‖z‖ ^ 2 ∂standardComplexGaussian1 = 1 := by
  rw [standardComplexGaussian1_eq_map_coord0, integral_map
    coord0CLM.continuous.measurable.aemeasurable (by fun_prop)]
  simpa [coord0CLM] using
    integral_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Fin 1 → ℂ) Matrix.PosSemidef.one 0
/-- Squared-modulus expectation $\mathbb{E}[|z|^2]$ of `standardComplexGaussian1` equals $1$. -/
theorem integral_normSq_standardComplexGaussian1 :
    ∫ z : ℂ, Complex.normSq z ∂standardComplexGaussian1 = 1 := by
  simp_rw [Complex.normSq_eq_norm_sq]; exact integral_norm_sq_standardComplexGaussian1
/-- The pseudovariance $\mathbb{E}[z^2]$ of `standardComplexGaussian1` equals $0$. -/
theorem integral_mul_self_standardComplexGaussian1 :
    ∫ z : ℂ, z * z ∂standardComplexGaussian1 = 0 := by
  rw [standardComplexGaussian1_eq_map_coord0, integral_map
    coord0CLM.continuous.measurable.aemeasurable (by fun_prop)]
  simpa [coord0CLM] using
    integral_mul_sub_properComplexGaussianMeasure (0 : Fin 1 → ℂ) Matrix.PosSemidef.one 0 0
/-- `standardComplexGaussian1` satisfies `IsZeroMeanUnitVar`. -/
theorem standardComplexGaussian1_isZeroMeanUnitVar : IsZeroMeanUnitVar standardComplexGaussian1 :=
  ⟨isProbabilityMeasure_standardComplexGaussian1, memLp_id_standardComplexGaussian1 2 (by simp),
    integral_id_standardComplexGaussian1, integral_normSq_standardComplexGaussian1⟩
end StandardComplexGaussian

section ProductMeasureProb
variable {N U M : Type*} {K : M → Type*} [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
/-- `cfMIMOChannelMeasure L τ` is a probability measure on `ChannelNoiseSpace N U M K L τ`. -/
instance isProbabilityMeasure_cfMIMOChannelMeasure (L τ : ℕ) : IsProbabilityMeasure
    (cfMIMOChannelMeasure (N := N) (U := U) (M := M) (K := K) L τ) := by
  rw [cfMIMOChannelMeasure_def]; infer_instance
/-- `cfMIMODataMeasure` is a probability measure whenever all symbol and noise laws are. -/
instance isProbabilityMeasure_cfMIMODataMeasure (μ_q : U → Measure ℂ) (μ_qmc : M → Measure ℂ)
    (μ_w : U → Measure ℂ) (μ_wmc : (Σ m : M, K m) → Measure ℂ) [∀ u, IsProbabilityMeasure (μ_q u)]
    [∀ m, IsProbabilityMeasure (μ_qmc m)] [∀ u, IsProbabilityMeasure (μ_w u)]
    [∀ mk, IsProbabilityMeasure (μ_wmc mk)] :
    IsProbabilityMeasure (cfMIMODataMeasure μ_q μ_qmc μ_w μ_wmc) := by
  rw [cfMIMODataMeasure_def]; infer_instance
/-- `cfMIMOProbMeasure` is a probability measure on `CFMIMOOutcome N U M K L τ`. -/
instance isProbabilityMeasure_cfMIMOProbMeasure (L τ : ℕ) (μ_q : U → Measure ℂ)
    (μ_qmc : M → Measure ℂ) (μ_w : U → Measure ℂ) (μ_wmc : (Σ m : M, K m) → Measure ℂ)
    [∀ u, IsProbabilityMeasure (μ_q u)] [∀ m, IsProbabilityMeasure (μ_qmc m)]
    [∀ u, IsProbabilityMeasure (μ_w u)] [∀ mk, IsProbabilityMeasure (μ_wmc mk)] :
    IsProbabilityMeasure (cfMIMOProbMeasure (N := N) (U := U) (M := M) (K := K)
      L τ μ_q μ_qmc μ_w μ_wmc) := by rw [cfMIMOProbMeasure_def]; infer_instance
/-- `cfMIMOStandardMeasure L τ` is a probability measure on `CFMIMOOutcome N U M K L τ`. -/
instance isProbabilityMeasure_cfMIMOStandardMeasure (L τ : ℕ) : IsProbabilityMeasure
    (cfMIMOStandardMeasure (N := N) (U := U) (M := M) (K := K) L τ) := by
  rw [cfMIMOStandardMeasure_def]; infer_instance
end ProductMeasureProb

section MeasurabilityAndIndependence
variable {N U M : Type*} {K : M → Type*}

section Measurability
variable {L τ : ℕ}
/-- Measurability of `outcomeUnicastFading`. -/
@[fun_prop] theorem measurable_outcomeUnicastFading (n : N) (u : U) : Measurable (fun ω :
    CFMIMOOutcome N U M K L τ ↦ outcomeUnicastFading ω n u) := by
  simp_rw [outcomeUnicastFading_apply]; fun_prop
/-- Measurability of `outcomeMulticastFading`. -/
@[fun_prop] theorem measurable_outcomeMulticastFading (m : M) (n : N) (k : K m) : Measurable
    (fun ω : CFMIMOOutcome N U M K L τ ↦ outcomeMulticastFading ω m n k) := by
  simp_rw [outcomeMulticastFading_apply]; fun_prop
/-- Measurability of `outcomePilotNoise`. -/
@[fun_prop] theorem measurable_outcomePilotNoise (n : N) : Measurable (fun ω :
    CFMIMOOutcome N U M K L τ ↦ outcomePilotNoise ω n) := by
  simp_rw [outcomePilotNoise_apply]; fun_prop
/-- Measurability of `outcomeUnicastSymbol`. -/
@[fun_prop] theorem measurable_outcomeUnicastSymbol (u : U) : Measurable (fun ω :
    CFMIMOOutcome N U M K L τ ↦ outcomeUnicastSymbol ω u) := by
  simp_rw [outcomeUnicastSymbol_apply]; fun_prop
/-- Measurability of `outcomeMulticastSymbol`. -/
@[fun_prop] theorem measurable_outcomeMulticastSymbol (m : M) : Measurable (fun ω :
    CFMIMOOutcome N U M K L τ ↦ outcomeMulticastSymbol ω m) := by
  simp_rw [outcomeMulticastSymbol_apply]; fun_prop
/-- Measurability of `outcomeUnicastNoise`. -/
@[fun_prop] theorem measurable_outcomeUnicastNoise (u : U) : Measurable (fun ω :
    CFMIMOOutcome N U M K L τ ↦ outcomeUnicastNoise ω u) := by
  simp_rw [outcomeUnicastNoise_apply]; fun_prop
/-- Measurability of `outcomeMulticastNoise`. -/
@[fun_prop] theorem measurable_outcomeMulticastNoise (m : M) (k : K m) : Measurable (fun ω :
    CFMIMOOutcome N U M K L τ ↦ outcomeMulticastNoise ω m k) := by
  simp_rw [outcomeMulticastNoise_apply]; fun_prop
/-- Measurability of `outcomeUnicastChannel`. -/
@[fun_prop] theorem measurable_outcomeUnicastChannel (β : N → U → ℝ) (n : N) (u : U) : Measurable
    (fun ω : CFMIMOOutcome N U M K L τ ↦ outcomeUnicastChannel β ω n u) := Measurable.of_eval
  fun _ ↦ by simp_rw [outcomeUnicastChannel_def, unicastChannelVec_apply]; fun_prop
/-- Measurability of `outcomeMulticastChannel`. -/
@[fun_prop] theorem measurable_outcomeMulticastChannel (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (n : N) (m : M) (k : K m) : Measurable (fun ω : CFMIMOOutcome N U M K L τ ↦
      outcomeMulticastChannel lam_mc ω n m k) := Measurable.of_eval fun _ ↦ by
  simp_rw [outcomeMulticastChannel_def, multicastChannelVec_apply]; fun_prop
section DerivedMeasurability
variable [Fintype U] [Fintype M] [∀ m, Fintype (K m)] (p_ul : ℝ) (β : N → U → ℝ)
  (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ) (φ : U → Fin τ → ℂ) (φ_mc : M → Fin τ → ℂ)
/-- Measurability of `outcomeReceivedPilot`. -/
@[fun_prop] theorem measurable_outcomeReceivedPilot (n : N) : Measurable (fun ω :
    CFMIMOOutcome N U M K L τ ↦ outcomeReceivedPilot p_ul β lam_mc φ φ_mc ω n) :=
  Measurable.of_eval fun _ ↦ Measurable.of_eval fun _ ↦ by
    simp_rw [outcomeReceivedPilot_def, receivedPilotMatrix_apply]; fun_prop
/-- Measurability of `outcomeUnicastPilotProj`. -/
@[fun_prop] theorem measurable_outcomeUnicastPilotProj (n : N) (u : U) : Measurable (fun ω :
    CFMIMOOutcome N U M K L τ ↦ outcomeUnicastPilotProj p_ul β lam_mc φ φ_mc ω n u) :=
  Measurable.of_eval fun _ ↦ by
    simp_rw [outcomeUnicastPilotProj_def, projectPilot_apply]; fun_prop
/-- Measurability of `outcomeMulticastPilotProj`. -/
@[fun_prop] theorem measurable_outcomeMulticastPilotProj (n : N) (m : M) : Measurable (fun ω :
    CFMIMOOutcome N U M K L τ ↦ outcomeMulticastPilotProj p_ul β lam_mc φ φ_mc ω n m) :=
  Measurable.of_eval fun _ ↦ by
    simp_rw [outcomeMulticastPilotProj_def, projectPilot_apply]; fun_prop
/-- Measurability of `outcomeUnicastChannelEst`. -/
@[fun_prop] theorem measurable_outcomeUnicastChannelEst (n : N) (u : U) : Measurable (fun ω :
    CFMIMOOutcome N U M K L τ ↦ outcomeUnicastChannelEst p_ul β lam_mc φ φ_mc ω n u) :=
  Measurable.of_eval fun _ ↦ by
    simp_rw [outcomeUnicastChannelEst_def, unicastChannelEst_apply]; fun_prop
/-- Measurability of `outcomeMulticastUserChannelEst`. -/
@[fun_prop] theorem measurable_outcomeMulticastUserChannelEst (n : N) (m : M) (k : K m) :
    Measurable (fun ω : CFMIMOOutcome N U M K L τ ↦
      outcomeMulticastUserChannelEst p_ul β lam_mc φ φ_mc ω n m k) :=
  Measurable.of_eval fun _ ↦ by
    simp_rw [outcomeMulticastUserChannelEst_def, multicastUserChannelEst_apply]; fun_prop
/-- Measurability of `outcomeMulticastGroupChannelEst`. -/
@[fun_prop] theorem measurable_outcomeMulticastGroupChannelEst (n : N) (m : M) : Measurable (fun
    ω : CFMIMOOutcome N U M K L τ ↦ outcomeMulticastGroupChannelEst p_ul β lam_mc φ φ_mc ω n m) :=
  Measurable.of_eval fun _ ↦ by
    simp_rw [outcomeMulticastGroupChannelEst_def, multicastGroupChannelEst_apply]; fun_prop
end DerivedMeasurability
end Measurability

/-- Unified index type for all primitive random variables on `CFMIMOOutcome N U M K L τ`. -/
abbrev CFMIMOPrimIndex (N U M : Type*) (K : M → Type*) :=
  ((N × U) ⊕ ((Σ m : M, N × K m) ⊕ N)) ⊕ (U ⊕ (M ⊕ (U ⊕ (Σ m : M, K m))))
/-- Unified target sum type for all primitive random variables on `CFMIMOOutcome`. -/
abbrev CFMIMOPrimVal (L τ : ℕ) : Type := (Fin L → ℂ) ⊕ Matrix (Fin L) (Fin τ) ℂ ⊕ ℂ
/-- Unified projection extracting every primitive random variable on `CFMIMOOutcome`. -/
def cfMIMOPrimRV {L τ : ℕ} (k : CFMIMOPrimIndex N U M K) (ω : CFMIMOOutcome N U M K L τ) :
    CFMIMOPrimVal L τ := match k with
  | .inl (.inl nu) => .inl (outcomeUnicastFading ω nu.1 nu.2)
  | .inl (.inr (.inl mnk)) => .inl (outcomeMulticastFading ω mnk.1 mnk.2.1 mnk.2.2)
  | .inl (.inr (.inr n)) => .inr (.inl (outcomePilotNoise ω n))
  | .inr (.inl u) => .inr (.inr (outcomeUnicastSymbol ω u))
  | .inr (.inr (.inl m)) => .inr (.inr (outcomeMulticastSymbol ω m))
  | .inr (.inr (.inr (.inl u))) => .inr (.inr (outcomeUnicastNoise ω u))
  | .inr (.inr (.inr (.inr mk))) => .inr (.inr (outcomeMulticastNoise ω mk.1 mk.2))
/-- Evaluation of `cfMIMOPrimRV` on a unicast fading index. -/
@[simp] theorem cfMIMOPrimRV_unicastFading {L τ : ℕ} (nu : N × U)
    (ω : CFMIMOOutcome N U M K L τ) :
    cfMIMOPrimRV (.inl (.inl nu)) ω = .inl (outcomeUnicastFading ω nu.1 nu.2) := by rfl
/-- Evaluation of `cfMIMOPrimRV` on a multicast fading index. -/
@[simp] theorem cfMIMOPrimRV_multicastFading {L τ : ℕ} (mnk : Σ m : M, N × K m)
    (ω : CFMIMOOutcome N U M K L τ) : cfMIMOPrimRV (.inl (.inr (.inl mnk))) ω =
      .inl (outcomeMulticastFading ω mnk.1 mnk.2.1 mnk.2.2) := by rfl
/-- Evaluation of `cfMIMOPrimRV` on a pilot noise index. -/
@[simp] theorem cfMIMOPrimRV_pilotNoise {L τ : ℕ} (n : N) (ω : CFMIMOOutcome N U M K L τ) :
    cfMIMOPrimRV (.inl (.inr (.inr n))) ω = .inr (.inl (outcomePilotNoise ω n)) := by rfl
/-- Evaluation of `cfMIMOPrimRV` on a unicast symbol index. -/
@[simp] theorem cfMIMOPrimRV_unicastSymbol {L τ : ℕ} (u : U) (ω : CFMIMOOutcome N U M K L τ) :
    cfMIMOPrimRV (.inr (.inl u)) ω = .inr (.inr (outcomeUnicastSymbol ω u)) := by rfl
/-- Evaluation of `cfMIMOPrimRV` on a multicast symbol index. -/
@[simp] theorem cfMIMOPrimRV_multicastSymbol {L τ : ℕ} (m : M) (ω : CFMIMOOutcome N U M K L τ) :
    cfMIMOPrimRV (.inr (.inr (.inl m))) ω = .inr (.inr (outcomeMulticastSymbol ω m)) := by rfl
/-- Evaluation of `cfMIMOPrimRV` on a unicast receiver noise index. -/
@[simp] theorem cfMIMOPrimRV_unicastNoise {L τ : ℕ} (u : U) (ω : CFMIMOOutcome N U M K L τ) :
    cfMIMOPrimRV (.inr (.inr (.inr (.inl u)))) ω =
      .inr (.inr (outcomeUnicastNoise ω u)) := by rfl
/-- Evaluation of `cfMIMOPrimRV` on a multicast receiver noise index. -/
@[simp] theorem cfMIMOPrimRV_multicastNoise {L τ : ℕ} (mk : Σ m : M, K m)
    (ω : CFMIMOOutcome N U M K L τ) : cfMIMOPrimRV (.inr (.inr (.inr (.inr mk)))) ω =
      .inr (.inr (outcomeMulticastNoise ω mk.1 mk.2)) := by rfl

private lemma hasLaw_sqrtScale_vec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : ℕ}
    {h : Ω → Fin L → ℂ} (hh : HasLaw h (properComplexGaussianMeasure 0 1) P) {c : ℝ}
    (hc : 0 ≤ c) : HasLaw (fun ω l ↦ (Real.sqrt c : ℂ) * h ω l)
      (properComplexGaussianMeasure (0 : Fin L → ℂ) ((c : ℂ) • 1)) P := by
  classical
  let A : Matrix (Fin L) (Fin L) ℂ := (Real.sqrt c : ℂ) • 1
  have h' := hh.affine_properComplexGaussianMeasure Matrix.PosSemidef.one A 0
  rw [Matrix.mulVec_zero, add_zero, show A * 1 * Aᴴ = (c : ℂ) • 1 by
    simp [A, smul_smul, Real.mul_self_sqrt hc]] at h'
  convert h' using 1; ext ω l; simp [A, Matrix.smul_mulVec]

private lemma iIndepFun_sum_prod {Ω₁ Ω₂ ι₁ ι₂ β : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [MeasurableSpace β] {μ : Measure Ω₁} {ν : Measure Ω₂}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : ι₁ → Ω₁ → β} {g : ι₂ → Ω₂ → β}
    (hf : iIndepFun f μ) (hg : iIndepFun g ν) : iIndepFun (fun (k : ι₁ ⊕ ι₂) (ω : Ω₁ × Ω₂) ↦
      Sum.elim (fun i ↦ f i ω.1) (fun j ↦ g j ω.2) k) (μ.prod ν) := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hs
  let S₁ := S.preimage Sum.inl Sum.inl_injective.injOn
  let S₂ := S.preimage Sum.inr Sum.inr_injective.injOn
  rw [show (⋂ k ∈ S, (fun ω : Ω₁ × Ω₂ ↦ Sum.elim (fun i ↦ f i ω.1) (fun j ↦ g j ω.2) k) ⁻¹'
        sets k) = (⋂ i ∈ S₁, f i ⁻¹' sets (.inl i)) ×ˢ (⋂ j ∈ S₂, g j ⁻¹' sets (.inr j)) by
      ext ⟨a, b⟩; simp [S₁, S₂, Sum.forall], Measure.prod_prod,
    hf.measure_inter_preimage_eq_mul S₁ (fun i hi ↦ hs (.inl i) (Finset.mem_preimage.mp hi)),
    hg.measure_inter_preimage_eq_mul S₂ (fun j hj ↦ hs (.inr j) (Finset.mem_preimage.mp hj)),
    show S = S₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ S₂.map ⟨Sum.inr, Sum.inr_injective⟩ by
      ext (i | j) <;> simp [S₁, S₂], Finset.prod_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦
        by rcases Finset.mem_map.mp h1 with ⟨_, _, rfl⟩
           rcases Finset.mem_map.mp h2 with ⟨_, _, h⟩; cases h),
    Finset.prod_map, Finset.prod_map]
  congr 1 <;> refine Finset.prod_congr rfl fun i _ ↦ ?_
  · rw [show ((fun ω : Ω₁ × Ω₂ ↦ _) ⁻¹' _) = (f i ⁻¹' sets (.inl i)) ×ˢ Set.univ by
      ext ⟨a, b⟩; simp, Measure.prod_prod, measure_univ, mul_one]
  · rw [show ((fun ω : Ω₁ × Ω₂ ↦ _) ⁻¹' _) = Set.univ ×ˢ (g i ⁻¹' sets (.inr i)) by
      ext ⟨a, b⟩; simp, Measure.prod_prod, measure_univ, one_mul]

private lemma iIndepFun_pi_map {ι α β : Type*} [Fintype ι] [MeasurableSpace α] [MeasurableSpace β]
    (ν : ι → Measure α) [∀ i, IsProbabilityMeasure (ν i)] (f : α → β) (hf : Measurable f) :
    iIndepFun (fun i (x : ι → α) ↦ f (x i)) (Measure.pi ν) :=
  (iIndepFun_pi fun i ↦ (aemeasurable_id : AEMeasurable id (ν i))).comp (fun _ ↦ f) fun _ ↦ hf

private lemma complexGaussianRealCovariance_one {ι : Type*} [DecidableEq ι] :
    complexGaussianRealCovariance (1 : Matrix ι ι ℂ) =
      (2⁻¹ : ℝ) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) := by
  ext a b
  cases a <;> cases b <;> simp [Matrix.one_apply] <;> split_ifs <;> simp [div_eq_mul_inv]

private lemma map_cols_properComplexGaussianMeasure (L τ : ℕ) :
    (Measure.pi fun _ : Fin τ ↦ properComplexGaussianMeasure (0 : Fin L → ℂ) 1).map
      (fun cols (p : Fin L × Fin τ) ↦ cols p.2 p.1) =
    properComplexGaussianMeasure (0 : Fin L × Fin τ → ℂ) 1 := by
  let μ : Measure (Fin τ → Fin L → ℂ) :=
    Measure.pi fun _ : Fin τ ↦ properComplexGaussianMeasure (0 : Fin L → ℂ) 1
  let T : (Fin τ → Fin L → ℂ) →L[ℝ] (Fin L × Fin τ → ℂ) :=
    ContinuousLinearMap.pi fun p ↦
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin L) (φ := fun _ ↦ ℂ) p.1).comp
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin τ) (φ := fun _ ↦ Fin L → ℂ) p.2)
  change μ.map T = properComplexGaussianMeasure (0 : Fin L × Fin τ → ℂ) 1
  have hcol_law (s : Fin τ) :
      HasLaw (fun cols : Fin τ → Fin L → ℂ ↦ cols s)
        (properComplexGaussianMeasure (0 : Fin L → ℂ) 1) μ :=
    ⟨(measurable_pi_apply s).aemeasurable, (measurePreserving_eval _ s).map_eq⟩
  have hcol_indep : iIndepFun (fun s (cols : Fin τ → Fin L → ℂ) ↦ cols s) μ :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hT_gauss : HasGaussianLaw T μ := by
    have hid : HasGaussianLaw (fun cols : Fin τ → Fin L → ℂ ↦ cols) μ :=
      hcol_indep.hasGaussianLaw fun s ↦ (hcol_law s).hasGaussianLaw
    exact hid.map_fun T
  let e := TauCeti.complexToRealEuclidean (Fin L × Fin τ)
  let eL := TauCeti.complexToRealEuclidean (Fin L)
  apply e.toHomeomorph.toMeasurableEquiv.map_measurableEquiv_injective
  change (μ.map T).map e =
    (properComplexGaussianMeasure (0 : Fin L × Fin τ → ℂ) 1).map e
  rw [Measure.map_map e.continuous.measurable T.continuous.measurable,
    map_complexToRealEuclidean_properComplexGaussianMeasure, map_zero]
  have heT_gauss : HasGaussianLaw (⇑e ∘ T) μ := hT_gauss.map_equiv e
  have : IsGaussian (μ.map (⇑e ∘ T)) := heT_gauss.isGaussian_map
  let ins (s : Fin τ) : (Fin L → ℂ) →L[ℝ] (Fin L × Fin τ → ℂ) :=
    ContinuousLinearMap.pi fun p ↦
      if p.2 = s then ContinuousLinearMap.proj (R := ℝ) (ι := Fin L) (φ := fun _ ↦ ℂ) p.1
      else 0
  have heT_sum (cols : Fin τ → Fin L → ℂ) :
      e (T cols) = ∑ s : Fin τ, e (ins s (cols s)) := by
    have hT_eq : T cols = ∑ s : Fin τ, ins s (cols s) := by
      ext p
      rw [Finset.sum_apply]
      simp only [T, ins, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply]
      exact (Finset.sum_eq_single p.2 (fun s _ hs ↦ by simp [hs.symm])
        (fun h ↦ (h (Finset.mem_univ _)).elim)).trans (by simp) |>.symm
    rw [hT_eq, map_sum]
  refine IsGaussian.ext_iff.mpr ⟨?_, ?_⟩
  · simp_rw [id_eq]
    rw [integral_id_multivariateGaussian,
      integral_map (e.continuous.measurable.comp T.continuous.measurable).aemeasurable
        (by fun_prop)]
    simp_rw [Function.comp_def, heT_sum]
    have hmem_int (s : Fin τ) :
        Integrable (fun cols : Fin τ → Fin L → ℂ ↦ e (ins s (cols s))) μ :=
      ((hcol_law s).hasGaussianLaw.map_fun (e.toContinuousLinearMap ∘L ins s)).integrable
    rw [integral_finsetSum Finset.univ fun s _ ↦ hmem_int s]
    exact Finset.sum_eq_zero fun s _ ↦ by
      change ∫ cols, (e.toContinuousLinearMap ∘L ins s) (cols s) ∂μ = 0
      rw [(e.toContinuousLinearMap ∘L ins s).integral_comp_comm
          (hcol_law s).hasGaussianLaw.integrable]
      have hint : ∫ cols : Fin τ → Fin L → ℂ, cols s ∂μ = 0 := by
        calc ∫ cols : Fin τ → Fin L → ℂ, cols s ∂μ
            = ∫ z, z ∂(μ.map fun cols : Fin τ → Fin L → ℂ ↦ cols s) :=
              (integral_map (hcol_law s).aemeasurable aestronglyMeasurable_id).symm
          _ = 0 := by rw [(hcol_law s).map_eq, integral_id_properComplexGaussianMeasure]
      rw [hint, map_zero]
  · ext x y
    have h1_psd : (complexGaussianRealCovariance
        (1 : Matrix (Fin L × Fin τ) (Fin L × Fin τ) ℂ)).PosSemidef :=
      (posSemidef_complexGaussianRealCovariance_iff _).mpr Matrix.PosSemidef.one
    rw [covarianceBilin_multivariateGaussian h1_psd,
      covarianceBilin_apply_eq_cov IsGaussian.hasGaussianLaw_id.memLp_two,
      covariance_map (by fun_prop) (by fun_prop)
        (e.continuous.measurable.comp T.continuous.measurable).aemeasurable]
    have hinner (w : EuclideanSpace ℝ ((Fin L × Fin τ) ⊕ (Fin L × Fin τ)))
        (cols : Fin τ → Fin L → ℂ) :
        ⟪w, e (T cols)⟫ = ∑ s : Fin τ, ⟪w, e (ins s (cols s))⟫ := by
      rw [heT_sum, inner_sum]
    have hmem (w : EuclideanSpace ℝ ((Fin L × Fin τ) ⊕ (Fin L × Fin τ))) (s : Fin τ) :
        MemLp (fun cols : Fin τ → Fin L → ℂ ↦ ⟪w, e (ins s (cols s))⟫) 2 μ :=
      ((hcol_law s).hasGaussianLaw.map_fun
        ((innerSL ℝ w).comp (e.toContinuousLinearMap ∘L ins s))).memLp_two
    simp_rw [Function.comp_def, hinner]
    rw [covariance_fun_sum_fun_sum (fun s ↦ hmem x s) (fun t ↦ hmem y t)]
    let slice (s : Fin τ) (w : EuclideanSpace ℝ ((Fin L × Fin τ) ⊕ (Fin L × Fin τ))) :
        EuclideanSpace ℝ (Fin L ⊕ Fin L) :=
      WithLp.toLp 2 (Sum.elim (fun l ↦ w (Sum.inl (l, s))) (fun l ↦ w (Sum.inr (l, s))))
    have hslice_inner (s : Fin τ) (w : EuclideanSpace ℝ ((Fin L × Fin τ) ⊕ (Fin L × Fin τ)))
        (z : Fin L → ℂ) :
        ⟪w, e (ins s z)⟫ = ⟪slice s w, eL z⟫ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type,
        Fintype.sum_prod_type, e, eL, TauCeti.complexToRealEuclidean_apply, Sum.elim_inl,
        Sum.elim_inr, ins, ContinuousLinearMap.pi_apply]
      congr 1
      · refine Finset.sum_congr rfl fun l _ ↦ ?_
        refine (Finset.sum_eq_single s (fun t _ ht ↦ by simp [ht])
          (fun h ↦ (h (Finset.mem_univ _)).elim)).trans ?_
        simp [slice]
      · refine Finset.sum_congr rfl fun l _ ↦ ?_
        refine (Finset.sum_eq_single s (fun t _ ht ↦ by simp [ht])
          (fun h ↦ (h (Finset.mem_univ _)).elim)).trans ?_
        simp [slice]
    have hcov_pair (s t : Fin τ) :
        cov[fun cols ↦ ⟪x, e (ins s (cols s))⟫,
          fun cols ↦ ⟪y, e (ins t (cols t))⟫; μ] =
          if s = t then
            (2⁻¹ : ℝ) * (slice s x ⬝ᵥ slice s y)
          else 0 := by
      by_cases hst : s = t
      · subst hst; simp only [↓reduceIte]
        simp_rw [hslice_inner s]
        have hlaw := (hcol_law s).complexToRealEuclidean_properComplexGaussianMeasure
        rw [map_zero] at hlaw
        have h1L_psd :
            (complexGaussianRealCovariance (1 : Matrix (Fin L) (Fin L) ℂ)).PosSemidef :=
          (posSemidef_complexGaussianRealCovariance_iff _).mpr Matrix.PosSemidef.one
        have heq : cov[fun cols ↦ ⟪slice s x, eL (cols s)⟫,
            fun cols ↦ ⟪slice s y, eL (cols s)⟫; μ] =
            cov[fun z ↦ ⟪slice s x, z⟫, fun z ↦ ⟪slice s y, z⟫;
              multivariateGaussian 0 (complexGaussianRealCovariance 1)] := by
          rw [← hlaw.map_eq, covariance_map (by fun_prop) (by fun_prop) hlaw.aemeasurable]; rfl
        rw [heq, ← covarianceBilin_apply_eq_cov IsGaussian.hasGaussianLaw_id.memLp_two,
          covarianceBilin_multivariateGaussian h1L_psd, complexGaussianRealCovariance_one,
          Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      · simp only [hst, ↓reduceIte]
        have hind : (fun cols ↦ ⟪x, e (ins s (cols s))⟫) ⟂ᵢ[μ]
            (fun cols ↦ ⟪y, e (ins t (cols t))⟫) :=
          (hcol_indep.indepFun hst).comp
            ((innerSL ℝ x).continuous.measurable.comp
              (e.continuous.measurable.comp (ins s).continuous.measurable))
            ((innerSL ℝ y).continuous.measurable.comp
              (e.continuous.measurable.comp (ins t).continuous.measurable))
        exact hind.covariance_eq_zero (hmem x s) (hmem y t)
    simp_rw [hcov_pair]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
    rw [complexGaussianRealCovariance_one, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul]
    congr 1
    simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, slice,
      Sum.elim_inl, Sum.elim_inr]
    rw [Finset.sum_add_distrib]
    congr 1 <;> rw [Finset.sum_comm]

section MarginalLawsAndIndependence
variable [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
  (L τ : ℕ) (μ_q : U → Measure ℂ) (μ_qmc : M → Measure ℂ) (μ_w : U → Measure ℂ)
  (μ_wmc : (Σ m : M, K m) → Measure ℂ) [∀ u, IsProbabilityMeasure (μ_q u)]
  [∀ m, IsProbabilityMeasure (μ_qmc m)] [∀ u, IsProbabilityMeasure (μ_w u)]
  [∀ mk, IsProbabilityMeasure (μ_wmc mk)]
/-- Each unicast fading vector $\mathbf{h}_{n,u}$ has law $\mathcal{CN}(0, \mathbf{I}_L)$. -/
theorem hasLaw_outcomeUnicastFading_cfMIMOProbMeasure (n : N) (u : U) : HasLaw (fun ω :
    CFMIMOOutcome N U M K L τ ↦ outcomeUnicastFading ω n u) (properComplexGaussianMeasure 0 1)
    (cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc) := ⟨by fun_prop, by
  simp_rw [outcomeUnicastFading_apply, cfMIMOProbMeasure_def, cfMIMOChannelMeasure_def]
  exact (((measurePreserving_eval _ (n, u)).comp
    measurePreserving_fst).comp measurePreserving_fst).map_eq⟩
/-- Each multicast fading vector $\mathbf{h}_{n,m,k}$ has law $\mathcal{CN}(0, \mathbf{I}_L)$. -/
theorem hasLaw_outcomeMulticastFading_cfMIMOProbMeasure (m : M) (n : N) (k : K m) :
    HasLaw (fun ω : CFMIMOOutcome N U M K L τ ↦ outcomeMulticastFading ω m n k)
      (properComplexGaussianMeasure 0 1) (cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc) :=
  ⟨by fun_prop, by
    simp_rw [outcomeMulticastFading_apply, cfMIMOProbMeasure_def, cfMIMOChannelMeasure_def]
    exact ((((measurePreserving_eval _ (⟨m, (n, k)⟩ : Σ m : M, N × K m)).comp
      measurePreserving_fst).comp measurePreserving_snd).comp measurePreserving_fst).map_eq⟩
/-- Each AP pilot noise matrix $\mathbf{W}_{n,p}$ has law
`complexGaussianMatrixMeasure (0 : Matrix (Fin L) (Fin τ) ℂ) 1`. -/
theorem hasLaw_outcomePilotNoise_cfMIMOProbMeasure (n : N) : HasLaw (fun ω :
    CFMIMOOutcome N U M K L τ ↦ outcomePilotNoise ω n)
    (complexGaussianMatrixMeasure (0 : Matrix (Fin L) (Fin τ) ℂ) 1)
    (cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc) := ⟨by fun_prop, by
  simp_rw [outcomePilotNoise_apply, cfMIMOProbMeasure_def, cfMIMOChannelMeasure_def]
  exact ((((measurePreserving_eval _ n).comp measurePreserving_snd).comp
    measurePreserving_snd).comp measurePreserving_fst).map_eq⟩
/-- Each unicast symbol $q_u$ has law `μ_q u`. -/
theorem hasLaw_outcomeUnicastSymbol_cfMIMOProbMeasure (u : U) : HasLaw (fun ω :
    CFMIMOOutcome N U M K L τ ↦ outcomeUnicastSymbol ω u) (μ_q u)
    (cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc) := ⟨by fun_prop, by
  simp_rw [outcomeUnicastSymbol_apply, cfMIMOProbMeasure_def, cfMIMODataMeasure_def]
  exact (((measurePreserving_eval μ_q u).comp measurePreserving_fst).comp
    measurePreserving_snd).map_eq⟩
/-- Each multicast symbol $\bar{q}_m$ has law `μ_qmc m`. -/
theorem hasLaw_outcomeMulticastSymbol_cfMIMOProbMeasure (m : M) : HasLaw (fun ω :
    CFMIMOOutcome N U M K L τ ↦ outcomeMulticastSymbol ω m) (μ_qmc m)
    (cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc) := ⟨by fun_prop, by
  simp_rw [outcomeMulticastSymbol_apply, cfMIMOProbMeasure_def, cfMIMODataMeasure_def]
  exact ((((measurePreserving_eval μ_qmc m).comp measurePreserving_fst).comp
    measurePreserving_snd).comp measurePreserving_snd).map_eq⟩
/-- Each unicast receiver noise $w_u$ has law `μ_w u`. -/
theorem hasLaw_outcomeUnicastNoise_cfMIMOProbMeasure (u : U) : HasLaw (fun ω :
    CFMIMOOutcome N U M K L τ ↦ outcomeUnicastNoise ω u) (μ_w u)
    (cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc) := ⟨by fun_prop, by
  simp_rw [outcomeUnicastNoise_apply, cfMIMOProbMeasure_def, cfMIMODataMeasure_def]
  exact (((((measurePreserving_eval μ_w u).comp measurePreserving_fst).comp
    measurePreserving_snd).comp measurePreserving_snd).comp measurePreserving_snd).map_eq⟩
/-- Each multicast receiver noise $w_{m,k}$ has law `μ_wmc ⟨m, k⟩`. -/
theorem hasLaw_outcomeMulticastNoise_cfMIMOProbMeasure (m : M) (k : K m) : HasLaw (fun ω :
    CFMIMOOutcome N U M K L τ ↦ outcomeMulticastNoise ω m k) (μ_wmc ⟨m, k⟩)
    (cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc) := ⟨by fun_prop, by
  simp_rw [outcomeMulticastNoise_apply, cfMIMOProbMeasure_def, cfMIMODataMeasure_def]
  exact (((((measurePreserving_eval μ_wmc ⟨m, k⟩).comp measurePreserving_snd).comp
    measurePreserving_snd).comp measurePreserving_snd).comp measurePreserving_snd).map_eq⟩
/-- Law $\mathcal{CN}(0, \beta_{n,u}\mathbf{I}_L)$ of `outcomeUnicastChannel β · n u`. -/
theorem hasLaw_outcomeUnicastChannel_cfMIMOProbMeasure (β : N → U → ℝ) (n : N) (u : U)
    (hβ : 0 ≤ β n u) : HasLaw (fun ω : CFMIMOOutcome N U M K L τ ↦ outcomeUnicastChannel β ω n u)
      (properComplexGaussianMeasure (0 : Fin L → ℂ) ((β n u : ℂ) • 1))
      (cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc) :=
  (show (fun ω : CFMIMOOutcome N U M K L τ ↦ outcomeUnicastChannel β ω n u) = fun ω l ↦
    (Real.sqrt (β n u) : ℂ) * outcomeUnicastFading ω n u l by
      ext ω l; simp [outcomeUnicastChannel_def]) ▸
    hasLaw_sqrtScale_vec
      (hasLaw_outcomeUnicastFading_cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc n u) hβ
/-- Law $\mathcal{CN}(0, \lambda_{n,m,k}\mathbf{I}_L)$ of `outcomeMulticastChannel`. -/
theorem hasLaw_outcomeMulticastChannel_cfMIMOProbMeasure (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (n : N) (m : M) (k : K m) (hlam : 0 ≤ lam_mc n m k) : HasLaw (fun
    ω : CFMIMOOutcome N U M K L τ ↦ outcomeMulticastChannel lam_mc ω n m k)
      (properComplexGaussianMeasure (0 : Fin L → ℂ) ((lam_mc n m k : ℂ) • 1))
      (cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc) :=
  (show (fun ω : CFMIMOOutcome N U M K L τ ↦ outcomeMulticastChannel lam_mc ω n m k) = fun ω l ↦
    (Real.sqrt (lam_mc n m k) : ℂ) * outcomeMulticastFading ω m n k l by
      ext ω l; simp [outcomeMulticastChannel_def]) ▸
    hasLaw_sqrtScale_vec
      (hasLaw_outcomeMulticastFading_cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc m n k) hlam
/-- Projecting pilot noise onto a unit vector (`pilotInner v v = 1`) yields $\mathcal{CN}(0, I)$. -/
theorem hasLaw_projectPilot_outcomePilotNoise_cfMIMOProbMeasure (n : N) (v : Fin τ → ℂ)
    (hv : pilotInner v v = 1) : HasLaw (fun ω : CFMIMOOutcome N U M K L τ ↦
      projectPilot (fun l s ↦ outcomePilotNoise ω n l s) v)
      (properComplexGaussianMeasure (0 : Fin L → ℂ) 1)
      (cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc) := by
  classical
  have hflat : HasLaw (fun ω (p : Fin L × Fin τ) ↦ outcomePilotNoise ω n p.1 p.2)
      (properComplexGaussianMeasure 0 1) (cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc) :=
    HasLaw.comp ⟨(Measurable.of_eval fun _ ↦ Matrix.measurable_apply).aemeasurable, by
      rw [complexGaussianMatrixMeasure_def, Measure.map_map
        (Measurable.of_eval fun _ ↦ Matrix.measurable_apply) measurable_colsToMatrix]
      exact map_cols_properComplexGaussianMeasure L τ⟩
      (hasLaw_outcomePilotNoise_cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc n)
  let A : Matrix (Fin L) (Fin L × Fin τ) ℂ := Matrix.of fun l p ↦ if l = p.1 then v p.2 else 0
  have hnorm : complexVecNormSq v = 1 :=
    Complex.ofReal_injective (by simpa [pilotInner_self_eq_complexVecNormSq] using hv)
  have hcov : A * (1 : Matrix (Fin L × Fin τ) (Fin L × Fin τ) ℂ) * Aᴴ = 1 := by
    ext l₁ l₂; simp only [Matrix.mul_one, Matrix.mul_apply, Matrix.conjTranspose_apply, A,
      Matrix.of_apply, Fintype.sum_prod_type, Matrix.one_apply, ite_mul, zero_mul]
    by_cases h12 : l₁ = l₂
    · subst h12; simp only [↓reduceIte]; rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Complex.ofReal_one, ← hnorm,
        complexVecNormSq_def]
      push_cast; exact Finset.sum_congr rfl fun s _ ↦ by rw [Complex.star_def, Complex.mul_conj]
    · simp only [h12, ↓reduceIte]; exact Finset.sum_eq_zero fun l' _ ↦
        Finset.sum_eq_zero fun s _ ↦ by split_ifs <;> simp_all
  have h' := hflat.affine_properComplexGaussianMeasure Matrix.PosSemidef.one A 0
  rw [Matrix.mulVec_zero, add_zero, hcov] at h'; convert h' using 1; ext ω l
  simp [projectPilot_apply, Matrix.mulVec, dotProduct, A, Fintype.sum_prod_type,
    Finset.sum_ite_eq, mul_comm]
/-- All primitive variables on `CFMIMOOutcome` are jointly independent under `cfMIMOProbMeasure`.
-/
theorem iIndepFun_allPrimitives_cfMIMOProbMeasure :
    iIndepFun (cfMIMOPrimRV (N := N) (U := U) (M := M) (K := K) (L := L) (τ := τ))
      (cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc) := by
  let inV : (Fin L → ℂ) → CFMIMOPrimVal L τ := Sum.inl
  let inW : Matrix (Fin L) (Fin τ) ℂ → CFMIMOPrimVal L τ := fun W ↦ .inr (.inl W)
  let inC : ℂ → CFMIMOPrimVal L τ := fun c ↦ .inr (.inr c)
  rw [cfMIMOProbMeasure_def, cfMIMOChannelMeasure_def, cfMIMODataMeasure_def]
  convert iIndepFun_sum_prod (iIndepFun_sum_prod
      (iIndepFun_pi_map (fun _ : N × U ↦ properComplexGaussianMeasure 0 1) inV measurable_inl)
      (iIndepFun_sum_prod (iIndepFun_pi_map (fun _ : Σ m : M, N × K m ↦
          properComplexGaussianMeasure 0 1) inV measurable_inl)
        (iIndepFun_pi_map (fun _ : N ↦
            complexGaussianMatrixMeasure (0 : Matrix (Fin L) (Fin τ) ℂ) 1) inW
          (measurable_inr.comp measurable_inl))))
    (iIndepFun_sum_prod (iIndepFun_pi_map μ_q inC (measurable_inr.comp measurable_inr))
      (iIndepFun_sum_prod (iIndepFun_pi_map μ_qmc inC (measurable_inr.comp measurable_inr))
        (iIndepFun_sum_prod (iIndepFun_pi_map μ_w inC (measurable_inr.comp measurable_inr))
          (iIndepFun_pi_map μ_wmc inC (measurable_inr.comp measurable_inr))))) using 1
  ext k ω; rcases k with (nu | (mnk | n)) | (u | (m | (u | mk))) <;>
    simp [cfMIMOPrimRV, inV, inW, inC]
end MarginalLawsAndIndependence

section PrimIndepHelpers
variable [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)] {L τ : ℕ}
  {μ_q : U → Measure ℂ} {μ_qmc : M → Measure ℂ} {μ_w : U → Measure ℂ}
  {μ_wmc : (Σ m : M, K m) → Measure ℂ} [∀ u, IsProbabilityMeasure (μ_q u)]
  [∀ m, IsProbabilityMeasure (μ_qmc m)] [∀ u, IsProbabilityMeasure (μ_w u)]
  [∀ mk, IsProbabilityMeasure (μ_wmc mk)]
private lemma iIndepFun_primProj {ι α : Type*} (g : ι → CFMIMOPrimIndex N U M K)
    (hg : Function.Injective g) (f : CFMIMOPrimVal L τ → α) [MeasurableSpace α]
    (hf : Measurable f) (F : ι → CFMIMOOutcome N U M K L τ → α)
    (hF : ∀ i ω, F i ω = f (cfMIMOPrimRV (g i) ω)) :
    iIndepFun F (cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc) :=
  (show F = fun i ω ↦ f (cfMIMOPrimRV (g i) ω) from funext fun i ↦ funext (hF i)) ▸
    ((iIndepFun_allPrimitives_cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc).precomp hg).comp
      (fun _ ↦ f) (fun _ ↦ hf)
private lemma iIndepFun_primC {ι : Type*} (g : ι → CFMIMOPrimIndex N U M K)
    (hg : Function.Injective g) (F : ι → CFMIMOOutcome N U M K L τ → ℂ)
    (hF : ∀ i ω, F i ω = Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 0) id) (cfMIMOPrimRV (g i) ω)) :
    iIndepFun F (cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc) :=
  iIndepFun_primProj g hg _
    (measurable_const.sumElim (measurable_const.sumElim measurable_id)) F hF
end PrimIndepHelpers

section MarginalIndep
variable [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
  (L τ : ℕ) (μ_q : U → Measure ℂ) (μ_qmc : M → Measure ℂ) (μ_w : U → Measure ℂ)
  (μ_wmc : (Σ m : M, K m) → Measure ℂ) [∀ u, IsProbabilityMeasure (μ_q u)]
  [∀ m, IsProbabilityMeasure (μ_qmc m)] [∀ u, IsProbabilityMeasure (μ_w u)]
  [∀ mk, IsProbabilityMeasure (μ_wmc mk)]
/-- Unicast fading vectors `outcomeUnicastFading · n u` are mutually independent across `N × U`.
-/
theorem iIndepFun_outcomeUnicastFading_cfMIMOProbMeasure : iIndepFun (fun (nu : N × U)
    (ω : CFMIMOOutcome N U M K L τ) ↦ outcomeUnicastFading ω nu.1 nu.2)
    (cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc) := iIndepFun_primProj _
  (fun _ _ h ↦ Sum.inl.inj (Sum.inl.inj h)) (Sum.elim id fun _ ↦ 0)
  (measurable_id.sumElim measurable_const) _ fun _ _ ↦ rfl
/-- Multicast fading vectors are mutually independent across `Σ m : M, N × K m`. -/
theorem iIndepFun_outcomeMulticastFading_cfMIMOProbMeasure : iIndepFun (fun
    (mnk : Σ m : M, N × K m) (ω : CFMIMOOutcome N U M K L τ) ↦
      outcomeMulticastFading ω mnk.1 mnk.2.1 mnk.2.2)
    (cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc) :=
  iIndepFun_primProj _ (fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj (Sum.inl.inj h)))
    (Sum.elim id fun _ ↦ 0) (measurable_id.sumElim measurable_const) _ fun _ _ ↦ rfl
/-- Uplink pilot noise matrices `outcomePilotNoise · n` are mutually independent across `N`. -/
theorem iIndepFun_outcomePilotNoise_cfMIMOProbMeasure : iIndepFun (fun (n : N)
    (ω : CFMIMOOutcome N U M K L τ) ↦ outcomePilotNoise ω n)
    (cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc) := iIndepFun_primProj _
  (fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj (Sum.inl.inj h)))
  (Sum.elim (fun _ ↦ 0) (Sum.elim id fun _ ↦ 0))
  (measurable_const.sumElim (measurable_id.sumElim measurable_const)) _ fun _ _ ↦ rfl
/-- Unicast data symbols `outcomeUnicastSymbol · u` are mutually independent across `U`. -/
theorem iIndepFun_outcomeUnicastSymbol_cfMIMOProbMeasure : iIndepFun (fun (u : U)
    (ω : CFMIMOOutcome N U M K L τ) ↦ outcomeUnicastSymbol ω u)
    (cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc) :=
  iIndepFun_primC _ (fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)) _ fun _ _ ↦ rfl
/-- Multicast data symbols `outcomeMulticastSymbol · m` are mutually independent across `M`. -/
theorem iIndepFun_outcomeMulticastSymbol_cfMIMOProbMeasure : iIndepFun (fun (m : M)
    (ω : CFMIMOOutcome N U M K L τ) ↦ outcomeMulticastSymbol ω m)
    (cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc) :=
  iIndepFun_primC _ (fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h))) _ fun _ _ ↦ rfl
/-- Unicast receiver noise terms `outcomeUnicastNoise · u` are mutually independent across `U`. -/
theorem iIndepFun_outcomeUnicastNoise_cfMIMOProbMeasure : iIndepFun (fun (u : U)
    (ω : CFMIMOOutcome N U M K L τ) ↦ outcomeUnicastNoise ω u)
    (cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc) :=
  iIndepFun_primC _ (fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))))
    _ fun _ _ ↦ rfl
/-- Multicast receiver noise terms are mutually independent across `Σ m : M, K m`. -/
theorem iIndepFun_outcomeMulticastNoise_cfMIMOProbMeasure : iIndepFun (fun (mk : Σ m : M, K m)
    (ω : CFMIMOOutcome N U M K L τ) ↦ outcomeMulticastNoise ω mk.1 mk.2)
    (cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc) :=
  iIndepFun_primC _ (fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))))
    _ fun _ _ ↦ rfl
/-- Channel/pilot block `ω.1` and data/noise block `ω.2` are independent. -/
theorem indepFun_channel_data_cfMIMOProbMeasure :
    (fun ω : CFMIMOOutcome N U M K L τ ↦ ω.1) ⟂ᵢ[cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc]
      (fun ω : CFMIMOOutcome N U M K L τ ↦ ω.2) := by
  rw [cfMIMOProbMeasure_def]; exact indepFun_prod measurable_id measurable_id
end MarginalIndep
end MeasurabilityAndIndependence
end Papers.arxiv_2410_03506
end
