module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Reinhard Hansen, Chen Tong,
   "Convolution-t Distributions", arXiv:2404.00864 (v1), https://arxiv.org/abs/2404.00864v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import PaperLib.Statistics.Asymptotic.MEstimator
public import PaperLib.Statistics.Asymptotic.UniformSLLN
public import Papers.arxiv_2404_00864.FisherParam

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2404_00864.MLEDominance
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Consistency and Asymptotic Normality of the Convolution-$t$ MLE

Formalizes Theorem `thm:MLE-consistent-asN` and Assumption `assu:Compact` (`Convolt.tex` Sec. 3.3,
lines 1114–1134; Appendix lines 2684–2974) of Hansen and Tong (2024, `arXiv:2404.00864v1`) under
standard Lean axioms.

## Main declarations
* Assumption `assu:Compact` and cluster-order identification: `SatisfiesCompactAssumption`,
  `IsClusterOrderIdentified`, `isClusterOrderIdentified_of_card_injective`,
  `isClusterOrderIdentified_of_strictMono_nu`, `isClusterOrderIdentified_of_subsingleton`,
  `convTMeasure_injective_on`, `isKLIdentifiableOn_convTLogLikParam`.
* Empirical log-likelihood and consistency (Part (i)): `sampleAvgConvTLogLik`,
  `isEmpiricalMaximizerOn_sampleAvgConvTLogLik_iff_sum`, `mle_strong_consistency`,
  `mle_weak_consistency`.
* Uniform Hessian dominance and asymptotic normality (Part (ii)):
  `exists_hessThetaMatrix_envelope_of_isCompact`, `mle_asymptotic_normality`.
* Joint non-vacuity witness: `exists_mle_asymptotics_witness`.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal RealInnerProductSpace Matrix Kronecker BigOperators

namespace Papers.arxiv_2404_00864

section MLEAsymptotics

open scoped Matrix.Norms.L2Operator
attribute [local instance] decidableEqConvTParamIdx

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable (ι : κ → Type*) [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]

local notation "Σι" => (k : κ) × ι k
local notation "EucΞ" => EuclideanSpace ℝ ((k : κ) × ι k)
local notation "MatΞ" => Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ
local notation "EucParam" => EuclideanSpace ℝ (ConvTParamIdx ι)

/-! ### 1. Assumption `assu:Compact`, Cluster-Order Identification, and Sample Log-Likelihood -/

/-- Assumption `assu:Compact` (`Convolt.tex` lines 1119–1122): the parameter space `Θ` is compact
and every `θ ∈ Θ` is a valid identified convolution-$t$ parameter (`det Ξ ≠ 0`, symmetric positive
definite diagonal blocks `Ξ_kk ≻ 0`, and `ν_k > 0`, which together with compactness yields
`0 < min_k ν_k` and `max_k ν_k < ∞`). -/
def SatisfiesCompactAssumption (Θ : Set EucParam) : Prop :=
  IsCompact Θ ∧ ∀ θ ∈ Θ, IsValidConvTParam ι θ

theorem satisfiesCompactAssumption_def (Θ : Set EucParam) :
    SatisfiesCompactAssumption ι Θ = (IsCompact Θ ∧ ∀ θ ∈ Θ, IsValidConvTParam ι θ) := by rfl

theorem satisfiesCompactAssumption_iff (Θ : Set EucParam) :
    SatisfiesCompactAssumption ι Θ ↔ IsCompact Θ ∧ ∀ θ ∈ Θ, IsValidConvTParam ι θ := by rfl

/-- Cluster-order identification on `Θ` (`Convolt.tex` Sec. 3.1, lines 756–780): no nontrivial
cluster permutation can match cluster sizes, degrees of freedom, and cluster Gram matrices between
two parameters in `Θ`. This is a cluster-order identification hypothesis on `Θ` consumed by
`convTMeasure_injective_on`, `mle_strong_consistency`, `mle_weak_consistency`, and
`mle_asymptotic_normality` (not Theorem 3 `thm:Identify`, which is proved in
`Identification.lean`). -/
def IsClusterOrderIdentified (Θ : Set EucParam) : Prop :=
  ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ e : κ ≃ κ,
    (∀ k, Fintype.card (ι (e k)) = Fintype.card (ι k)) →
    (∀ k, paramNu ι θ₁ (e k) = paramNu ι θ₂ k) →
    (∀ k, colBlock (paramXi ι θ₁) (e k) * (colBlock (paramXi ι θ₁) (e k))ᵀ =
          colBlock (paramXi ι θ₂) k * (colBlock (paramXi ι θ₂) k)ᵀ) →
    e = Equiv.refl κ

theorem isClusterOrderIdentified_def (Θ : Set EucParam) :
    IsClusterOrderIdentified ι Θ =
      (∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ e : κ ≃ κ,
        (∀ k, Fintype.card (ι (e k)) = Fintype.card (ι k)) →
        (∀ k, paramNu ι θ₁ (e k) = paramNu ι θ₂ k) →
        (∀ k, colBlock (paramXi ι θ₁) (e k) * (colBlock (paramXi ι θ₁) (e k))ᵀ =
              colBlock (paramXi ι θ₂) k * (colBlock (paramXi ι θ₂) k)ᵀ) →
        e = Equiv.refl κ) := by rfl

theorem isClusterOrderIdentified_iff (Θ : Set EucParam) :
    IsClusterOrderIdentified ι Θ ↔
      ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ e : κ ≃ κ,
        (∀ k, Fintype.card (ι (e k)) = Fintype.card (ι k)) →
        (∀ k, paramNu ι θ₁ (e k) = paramNu ι θ₂ k) →
        (∀ k, colBlock (paramXi ι θ₁) (e k) * (colBlock (paramXi ι θ₁) (e k))ᵀ =
              colBlock (paramXi ι θ₂) k * (colBlock (paramXi ι θ₂) k)ᵀ) →
        e = Equiv.refl κ := by rfl

/-- Distinct cluster dimensions `n_1, ..., n_K` automatically identify cluster ordering on every
parameter set `Θ` (`Convolt.tex` Sec. 3.1, lines 768–780). -/
theorem isClusterOrderIdentified_of_card_injective (Θ : Set EucParam)
    (hinj : Function.Injective fun k : κ => Fintype.card (ι k)) :
    IsClusterOrderIdentified ι Θ := by
  rw [isClusterOrderIdentified_iff]
  intro _ _ _ _ e hcard _ _
  ext k
  exact hinj (hcard k)

/-- Strictly ordered degrees of freedom `ν_1 < ... < ν_K` identify cluster ordering on `Θ`
(`Convolt.tex` Sec. 3.1, lines 768–780). -/
theorem isClusterOrderIdentified_of_strictMono_nu [LinearOrder κ] (Θ : Set EucParam)
    (hmono : ∀ θ ∈ Θ, StrictMono (paramNu ι θ)) :
    IsClusterOrderIdentified ι Θ := by
  rw [isClusterOrderIdentified_iff]
  intro θ₁ hθ₁ θ₂ hθ₂ e _ hnu _
  have he_mono : StrictMono e := by
    intro k₁ k₂ hlt
    have hlt_nu : paramNu ι θ₁ (e k₁) < paramNu ι θ₁ (e k₂) := by
      rw [hnu k₁, hnu k₂]; exact hmono θ₂ hθ₂ hlt
    exact (hmono θ₁ hθ₁).lt_iff_lt.mp hlt_nu
  ext k
  have hcard_lt : (Finset.univ.filter fun j : κ => j < e k).card =
      (Finset.univ.filter fun j : κ => j < k).card := by
    refine Finset.card_bij (fun j _ => e.symm j) ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra! hle
      have hge : e k ≤ e (e.symm j) := he_mono.monotone hle
      rw [Equiv.apply_symm_apply] at hge
      exact not_lt_of_ge hge hj.2
    · intro j₁ _ j₂ _ h
      exact e.symm.injective h
    · intro j hj
      rw [Finset.mem_filter] at hj
      exact ⟨e j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_mono hj.2⟩,
        Equiv.symm_apply_apply e j⟩
  rcases lt_trichotomy (e k) k with hlt | heq | hgt
  · have hss : (Finset.univ.filter fun j : κ => j < e k) ⊂
        (Finset.univ.filter fun j : κ => j < k) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun j hj => ?_, fun heq_s => ?_⟩
      · rw [Finset.mem_filter] at hj ⊢
        exact ⟨Finset.mem_univ _, hj.2.trans hlt⟩
      · have hmem : e k ∈ Finset.univ.filter (fun j : κ => j < k) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        rw [← heq_s, Finset.mem_filter] at hmem
        exact lt_irrefl _ hmem.2
    exact (ne_of_lt (Finset.card_lt_card hss) hcard_lt).elim
  · exact heq
  · have hss : (Finset.univ.filter fun j : κ => j < k) ⊂
        (Finset.univ.filter fun j : κ => j < e k) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun j hj => ?_, fun heq_s => ?_⟩
      · rw [Finset.mem_filter] at hj ⊢
        exact ⟨Finset.mem_univ _, hj.2.trans hgt⟩
      · have hmem : k ∈ Finset.univ.filter (fun j : κ => j < e k) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
        rw [← heq_s, Finset.mem_filter] at hmem
        exact lt_irrefl _ hmem.2
    exact (ne_of_lt (Finset.card_lt_card hss) hcard_lt.symm).elim

/-- A single-cluster model (`K = 1`, multivariate $t$) is trivially cluster-order identified on
every parameter set `Θ`. -/
theorem isClusterOrderIdentified_of_subsingleton [Subsingleton κ] (Θ : Set EucParam) :
    IsClusterOrderIdentified ι Θ := by
  rw [isClusterOrderIdentified_iff]
  intro _ _ _ _ e _ _ _
  ext k
  exact Subsingleton.elim _ _

/-- Global parameter identifiability on `Θ`: under `IsClusterOrderIdentified`, two valid
identified parameters in `Θ` induce the same convolution-$t$ distribution only if they are equal. -/
theorem convTMeasure_injective_on [∀ k, Nonempty (ι k)]
    {Θ : Set EucParam} (hOrd : IsClusterOrderIdentified ι Θ)
    {θ₁ θ₂ : EucParam} (hθ₁ : θ₁ ∈ Θ) (hθ₂ : θ₂ ∈ Θ)
    (hv₁ : IsValidConvTParam ι θ₁) (hv₂ : IsValidConvTParam ι θ₂)
    (hmeas : convTMeasure ι (paramMu ι θ₁) (paramXi ι θ₁)
        (fun k => (paramNu ι θ₁ k : WithTop ℝ)) =
      convTMeasure ι (paramMu ι θ₂) (paramXi ι θ₂)
        (fun k => (paramNu ι θ₂ k : WithTop ℝ))) :
    θ₁ = θ₂ := by
  rw [isValidConvTParam_iff] at hv₁ hv₂
  have hgauss₁ : AtMostOneGaussian (fun k => (paramNu ι θ₁ k : WithTop ℝ)) := by
    rw [atMostOneGaussian_def]; intro i _ hi; exact absurd hi (WithTop.coe_ne_top)
  have hgauss₂ : AtMostOneGaussian (fun k => (paramNu ι θ₂ k : WithTop ℝ)) := by
    rw [atMostOneGaussian_def]; intro i _ hi; exact absurd hi (WithTop.coe_ne_top)
  obtain ⟨hμ, ⟨e, he⟩, _⟩ := identifiability_convTMeasure_of_det_ne_zero
    (Equiv.refl Σι) (Equiv.refl Σι)
    (by simpa [Matrix.submatrix_id_id] using hv₁.1)
    (by simpa [Matrix.submatrix_id_id] using hv₂.1)
    hgauss₁ hgauss₂
    (fun k => WithTop.coe_pos.mpr (hv₁.2.2 k))
    (fun k => WithTop.coe_pos.mpr (hv₂.2.2 k))
    hmeas
  have he_symm_eq : e.symm = Equiv.refl κ := by
    refine (isClusterOrderIdentified_iff ι Θ).mp hOrd θ₁ hθ₁ θ₂ hθ₂ e.symm
      (fun k => by simpa [Equiv.apply_symm_apply] using (he (e.symm k)).1)
      (fun k => WithTop.coe_injective (by simpa [Equiv.apply_symm_apply] using (he (e.symm k)).2.1))
      (fun k => by
        have h := (he (e.symm k)).2.2
        have h' : e (e.symm k) = k := Equiv.apply_symm_apply e k
        rwa [h'] at h)
  have he_eq : e = Equiv.refl κ := by
    ext k
    have h1 := congrArg (fun f : κ ≃ κ => f (e k)) he_symm_eq
    simpa using h1.symm
  subst he_eq
  have hν : paramNu ι θ₁ = paramNu ι θ₂ := funext fun k =>
    WithTop.coe_injective (by simpa using (he k).2.1)
  have hΞ : paramXi ι θ₁ = paramXi ι θ₂ :=
    eq_of_colBlock_mul_transpose_eq_of_posDef_subBlock ι
      (fun k => (he k).2.2) hv₁.2.1 hv₂.2.1
  rw [← packConvTParam_unpack ι θ₁, ← packConvTParam_unpack ι θ₂, hμ, hΞ, hν]

/-- Strict Kullback–Leibler identifiability of the population expected log-likelihood on `Θ`. -/
theorem isKLIdentifiableOn_convTLogLikParam [∀ k, Nonempty (ι k)]
    {Θ : Set EucParam} (hΘ : SatisfiesCompactAssumption ι Θ)
    (hOrd : IsClusterOrderIdentified ι Θ) {θ₀ : EucParam} (hθ₀ : θ₀ ∈ Θ) :
    IsKLIdentifiableOn Θ
      (fun θ => ∫ y, convTLogLikParam ι θ y
        ∂(convTMeasure ι (paramMu ι θ₀) (paramXi ι θ₀)
          (fun k => (paramNu ι θ₀ k : WithTop ℝ)))) θ₀ := by
  rw [isKLIdentifiableOn_iff]
  refine ⟨hθ₀, fun θ hθ hne => ?_⟩
  have hv₀ := (satisfiesCompactAssumption_iff ι Θ).mp hΘ |>.2 θ₀ hθ₀
  have hv := (satisfiesCompactAssumption_iff ι Θ).mp hΘ |>.2 θ hθ
  have hmeas_ne :
      convTMeasure ι (paramMu ι θ) (paramXi ι θ) (fun k => (paramNu ι θ k : WithTop ℝ)) ≠
      convTMeasure ι (paramMu ι θ₀) (paramXi ι θ₀) (fun k => (paramNu ι θ₀ k : WithTop ℝ)) :=
    fun heq => hne (convTMeasure_injective_on ι hOrd hθ hθ₀ hv hv₀ heq)
  rw [isValidConvTParam_iff] at hv₀ hv
  simpa only [convTLogLikParam_def] using
    integral_convTLogLik_lt_self ι hv₀.1 hv.1 hv₀.2.2 hv.2.2 hmeas_ne

/-- Sample average log-likelihood `T⁻¹ ∑_{t < T} ℓ(θ; Y_t(ω))`. -/
def sampleAvgConvTLogLik {Ω : Type*} (Y : ℕ → Ω → EucΞ) (T : ℕ) (ω : Ω) (θ : EucParam) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, convTLogLikParam ι θ (Y t ω)

theorem sampleAvgConvTLogLik_def {Ω : Type*} (Y : ℕ → Ω → EucΞ) (T : ℕ) (ω : Ω)
    (θ : EucParam) :
    sampleAvgConvTLogLik ι Y T ω θ =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, convTLogLikParam ι θ (Y t ω) := by rfl

/-- For `T > 0`, maximizing the sample average log-likelihood on `Θ` is equivalent to maximizing
the sample log-likelihood sum `∑_{t < T} ℓ(θ; Y_t(ω))` on `Θ`. -/
theorem isEmpiricalMaximizerOn_sampleAvgConvTLogLik_iff_sum {Ω : Type*}
    {Θ : Set EucParam} {Y : ℕ → Ω → EucΞ} {T : ℕ} (hT : 0 < T) (ω : Ω) (θHat : EucParam) :
    IsEmpiricalMaximizerOn Θ (sampleAvgConvTLogLik ι Y T ω) θHat ↔
      IsEmpiricalMaximizerOn Θ (fun θ => ∑ t ∈ Finset.range T, convTLogLikParam ι θ (Y t ω))
        θHat := by
  have hT_pos : (0 : ℝ) < (T : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hT)
  simp only [isEmpiricalMaximizerOn_iff, sampleAvgConvTLogLik_def,
    mul_le_mul_iff_right₀ hT_pos]

/-! ### 2. Measurability and Probability-Convergence Helpers -/

private lemma measurable_convTLogLikParam_y {θ : EucParam}
    (hΞ : (paramXi ι θ).det ≠ 0) (hν : ∀ k, 0 < paramNu ι θ k) :
    Measurable (fun y : EucΞ => convTLogLikParam ι θ y) := by
  have hfun : (fun y : EucΞ => convTLogLikParam ι θ y) =
      fun y => Real.log (convTPDFReal ι (paramMu ι θ) (paramXi ι θ)
        (fun k => (paramNu ι θ k : WithTop ℝ)) y) := funext fun y => by
    rw [convTLogLikParam_def, ← exp_convTLogLik_eq_convTPDFReal ι (paramMu ι θ) hΞ hν y,
      Real.log_exp]
  rw [hfun]
  exact Real.measurable_log.comp (measurable_convTPDFReal ι _ _ _)

private lemma tendsto_measureReal_of_ae_eventually_notMem {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : ℕ → Set Ω}
    (hS_meas : ∀ T, NullMeasurableSet (S T) P)
    (hae : ∀ᵐ ω ∂P, ∀ᶠ T : ℕ in atTop, ω ∉ S T) :
    Tendsto (fun T => P.real (S T)) atTop (𝓝 0) := by
  have hind_eq (T : ℕ) : P.real (S T) = ∫ ω, (S T).indicator (fun _ => (1 : ℝ)) ω ∂P := by
    obtain ⟨A, -, hA_m, hA_ae⟩ := (hS_meas T).exists_measurable_superset_ae_eq
    have heq_m : P.real (S T) = P.real A := measureReal_congr hA_ae.symm
    have heq_i : ∫ ω, (S T).indicator (fun _ => (1 : ℝ)) ω ∂P =
        ∫ ω, A.indicator (fun _ => (1 : ℝ)) ω ∂P :=
      integral_congr_ae (hA_ae.mono fun ω hω => by
        by_cases h : ω ∈ A
        · simp [Set.indicator, h, hω.mp h]
        · simp [Set.indicator, h, mt hω.mpr h])
    rw [heq_m, heq_i, integral_indicator_const _ hA_m, smul_eq_mul, mul_one]
  have hind_asm (T : ℕ) : AEStronglyMeasurable ((S T).indicator (fun _ => (1 : ℝ))) P := by
    obtain ⟨A, -, hA_m, hA_ae⟩ := (hS_meas T).exists_measurable_superset_ae_eq
    exact (aestronglyMeasurable_const (b := (1 : ℝ)).indicator hA_m).congr
      (hA_ae.mono fun ω hω => by
        by_cases h : ω ∈ A
        · simp [Set.indicator, h, hω.mp h]
        · simp [Set.indicator, h, mt hω.mpr h])
  simp_rw [hind_eq]
  rw [show (0 : ℝ) = ∫ _ : Ω, (0 : ℝ) ∂P by simp]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) hind_asm
    (integrable_const (1 : ℝ))
    (fun T => Eventually.of_forall fun ω => by
      by_cases h : ω ∈ S T <;> simp [Set.indicator, h])
    (hae.mono fun ω hω => tendsto_atTop_of_eventually_const (i₀ := (eventually_atTop.mp hω).choose)
      fun T hT => by simp [Set.indicator_of_notMem ((eventually_atTop.mp hω).choose_spec T hT)])

private lemma measurable_indicator_of_continuousOn_open {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [Zero Y]
    {U : Set X} (hU : IsOpen U) {f : X → Y} (hf : ContinuousOn f U) :
    Measurable (U.indicator f) := by
  classical
  rw [BorelSpace.measurable_eq (α := Y)]
  refine measurable_generateFrom fun s hs => ?_
  have h1 : IsOpen (U ∩ f ⁻¹' s) := by
    have hsub : U ∩ f ⁻¹' s =
        (Subtype.val : U → X) '' ((f ∘ (Subtype.val : U → X)) ⁻¹' s) := by
      ext x; constructor
      · rintro ⟨hxU, hxs⟩; exact ⟨⟨x, hxU⟩, hxs, rfl⟩
      · rintro ⟨⟨y, hyU⟩, hys, rfl⟩; exact ⟨hyU, hys⟩
    rw [hsub]
    exact hU.isOpenMap_subtype_val _
      (hs.preimage (continuousOn_iff_continuous_domRestrict.mp hf))
  have hpre : U.indicator f ⁻¹' s =
      (U ∩ f ⁻¹' s) ∪ (Uᶜ ∩ if (0 : Y) ∈ s then Set.univ else ∅) := by
    ext x
    by_cases hx : x ∈ U
    · simp [hx]
    · by_cases h0 : (0 : Y) ∈ s <;> simp [hx, h0]
  rw [hpre]
  refine h1.measurableSet.union (hU.measurableSet.compl.inter ?_)
  split_ifs <;> simp

/-! ### 3. Theorem `thm:MLE-consistent-asN` Part (i): Strong and Weak Consistency -/

/-- **Theorem `thm:MLE-consistent-asN` Part (i) — Strong Consistency** (`Convolt.tex` line 1127):
under Assumption `assu:Compact`, cluster-order identification, and pairwise i.i.d. observations
from `CT_{ν₀, n₀}(μ₀, Ξ₀)`, any measurable/exact empirical maximizer sequence `θHat T` of the
sample log-likelihood on `Θ` converges almost surely to `θ₀`. -/
theorem mle_strong_consistency
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [∀ k, Nonempty (ι k)]
    {Θ : Set EucParam} (hΘ : SatisfiesCompactAssumption ι Θ)
    (hOrd : IsClusterOrderIdentified ι Θ)
    {θ₀ : EucParam} (hθ₀ : θ₀ ∈ Θ)
    {Y : ℕ → Ω → EucΞ}
    (hY_meas : ∀ t, Measurable (Y t))
    (hY_indep : Pairwise fun i j => IndepFun (Y i) (Y j) P)
    (hY_law : ∀ t, HasLaw (Y t) (convTMeasure ι (paramMu ι θ₀) (paramXi ι θ₀)
      (fun k => (paramNu ι θ₀ k : WithTop ℝ))) P)
    {θHat : ℕ → Ω → EucParam}
    (hMLE : ∀ᵐ ω ∂P, ∀ᶠ T : ℕ in Filter.atTop,
      IsEmpiricalMaximizerOn Θ (sampleAvgConvTLogLik ι Y T ω) (θHat T ω)) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun T => θHat T ω) Filter.atTop (nhds θ₀) := by
  set P₀ := convTMeasure ι (paramMu ι θ₀) (paramXi ι θ₀)
    (fun k => (paramNu ι θ₀ k : WithTop ℝ))
  have hΘ_comp : IsCompact Θ := ((satisfiesCompactAssumption_iff ι Θ).mp hΘ).1
  have hΘ_val : ∀ θ ∈ Θ, IsValidConvTParam ι θ := ((satisfiesCompactAssumption_iff ι Θ).mp hΘ).2
  have hv₀ := (isValidConvTParam_iff ι θ₀).mp (hΘ_val θ₀ hθ₀)
  have hμ_c : Continuous (paramMu ι) := (paramMuCLM ι).continuous.congr (paramMuCLM_apply ι)
  have hΞ_c : Continuous (paramXi ι) := (paramXiCLM ι).continuous.congr (paramXiCLM_apply ι)
  have hν_c : Continuous (paramNu ι) := (paramNuCLM ι).continuous.congr (paramNuCLM_apply ι)
  obtain ⟨d, hd_intP₀, hd_dom⟩ := exists_logLik_envelope_of_isCompact ι hΘ_comp
    (μf := paramMu ι) (Ξf := paramXi ι) (νf := paramNu ι)
    hμ_c.continuousOn hΞ_c.continuousOn hν_c.continuousOn
    (fun θ hθ => ((isValidConvTParam_iff ι θ).mp (hΘ_val θ hθ)).1)
    (fun θ hθ => ((isValidConvTParam_iff ι θ).mp (hΘ_val θ hθ)).2.2)
    (paramMu ι θ₀) hv₀.1 hv₀.2.2
  have hd_intP : Integrable (fun ω => d (Y 0 ω)) P := by
    have hd_map : Integrable d (P.map (Y 0)) := (hY_law 0).map_eq.symm ▸ hd_intP₀
    exact (integrable_map_measure hd_map.aestronglyMeasurable (hY_meas 0).aemeasurable).mp hd_map
  have hq_meas : ∀ θ ∈ Θ, Measurable (fun y => convTLogLikParam ι θ y) := fun θ hθ => by
    have hv := (isValidConvTParam_iff ι θ).mp (hΘ_val θ hθ)
    exact measurable_convTLogLikParam_y ι hv.1 hv.2.2
  have hq_cont : ∀ y, ContinuousOn (fun θ => convTLogLikParam ι θ y) Θ := fun y => by
    simpa only [convTLogLikParam_def] using continuousOn_convTLogLik ι
      (μf := paramMu ι) (Ξf := paramXi ι) (νf := paramNu ι)
      hμ_c.continuousOn hΞ_c.continuousOn hν_c.continuousOn
      (fun θ hθ => ((isValidConvTParam_iff ι θ).mp (hΘ_val θ hθ)).1)
      (fun θ hθ => ((isValidConvTParam_iff ι θ).mp (hΘ_val θ hθ)).2.2) y
  have hq_dom : ∀ y, ∀ θ ∈ Θ, |convTLogLikParam ι θ y| ≤ d y := fun y θ hθ => by
    simpa only [convTLogLikParam_def] using hd_dom y θ hθ
  have hident : ∀ t, IdentDistrib (Y t) (Y 0) P P := fun t =>
    ⟨(hY_meas t).aemeasurable, (hY_meas 0).aemeasurable,
      (hY_law t).map_eq.trans (hY_law 0).map_eq.symm⟩
  have hQ_eq (θ : EucParam) (hθ : θ ∈ Θ) :
      ∫ ω', convTLogLikParam ι θ (Y 0 ω') ∂P = ∫ y, convTLogLikParam ι θ y ∂P₀ := by
    rw [← (hY_law 0).map_eq,
      integral_map (hY_meas 0).aemeasurable (hq_meas θ hθ).aestronglyMeasurable]
  have hunif_P := ae_uniform_tendsto_sampleAvg_of_continuous_dominated hΘ_comp hY_meas hY_indep
    hident hq_meas hq_cont hd_intP hq_dom
  have hunif : ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ T : ℕ in atTop, ∀ θ ∈ Θ,
      |sampleAvgConvTLogLik ι Y T ω θ - ∫ y, convTLogLikParam ι θ y ∂P₀| < ε :=
    hunif_P.mono fun ω hω ε hε => (hω ε hε).mono fun T hT θ hθ => by
      simpa only [sampleAvgConvTLogLik_def, hQ_eq θ hθ] using hT θ hθ
  have hQ_cont : ContinuousOn (fun θ => ∫ y, convTLogLikParam ι θ y ∂P₀) Θ :=
    (continuousOn_integral_of_continuous_dominated (hY_meas 0) hq_meas hq_cont hd_intP
      hq_dom).congr fun θ hθ => (hQ_eq θ hθ).symm
  exact ae_tendsto_of_ae_uniform_tendsto_of_isEmpiricalMaximizerOn hΘ_comp hQ_cont
    (isKLIdentifiableOn_convTLogLikParam ι hΘ hOrd hθ₀) hunif hMLE

/-- **Theorem `thm:MLE-consistent-asN` Part (i) — Weak Consistency**: convergence in probability
of the convolution-$t$ MLE `θHat T →ᵖ θ₀`, immediate from strong consistency. -/
theorem mle_weak_consistency
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [∀ k, Nonempty (ι k)]
    {Θ : Set EucParam} (hΘ : SatisfiesCompactAssumption ι Θ)
    (hOrd : IsClusterOrderIdentified ι Θ)
    {θ₀ : EucParam} (hθ₀ : θ₀ ∈ Θ)
    {Y : ℕ → Ω → EucΞ}
    (hY_meas : ∀ t, Measurable (Y t))
    (hY_indep : Pairwise fun i j => IndepFun (Y i) (Y j) P)
    (hY_law : ∀ t, HasLaw (Y t) (convTMeasure ι (paramMu ι θ₀) (paramXi ι θ₀)
      (fun k => (paramNu ι θ₀ k : WithTop ℝ))) P)
    {θHat : ℕ → Ω → EucParam}
    (hθHat_meas : ∀ T, AEMeasurable (θHat T) P)
    (hMLE : ∀ᵐ ω ∂P, ∀ᶠ T : ℕ in Filter.atTop,
      IsEmpiricalMaximizerOn Θ (sampleAvgConvTLogLik ι Y T ω) (θHat T ω)) :
    ∀ ε : ℝ, 0 < ε →
      Filter.Tendsto (fun T => P.real {ω | ε ≤ ‖θHat T ω - θ₀‖}) Filter.atTop (nhds 0) := by
  intro ε hε
  have hstrong := mle_strong_consistency ι hΘ hOrd hθ₀ hY_meas hY_indep hY_law hMLE
  refine tendsto_measureReal_of_ae_eventually_notMem (fun T => ?_) ?_
  · have hnm : AEMeasurable (fun ω => ‖θHat T ω - θ₀‖) P :=
      continuous_norm.measurable.comp_aemeasurable ((hθHat_meas T).sub_const θ₀)
    exact hnm.nullMeasurable measurableSet_Ici
  · refine hstrong.mono fun ω hω => ?_
    have hev := (Metric.tendsto_nhds.mp hω ε hε)
    exact hev.mono fun T hT hle => not_lt_of_ge hle (by rwa [dist_eq_norm] at hT)

/-! ### 4. Uniform Hessian Dominance, Continuity, and Operator Norm Bounds -/

/-- Entrywise bound to operator-norm bound for `Matrix.toEuclideanCLM`. -/
private lemma opNorm_toEuclideanCLM_le {I : Type*} [Fintype I] [DecidableEq I]
    {M : Matrix I I ℝ} {B : ℝ} (hB : 0 ≤ B) (hM : ∀ a b, |M a b| ≤ B) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ ≤ (Fintype.card I : ℝ) ^ 2 * B := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hrow (a : I) : |(Matrix.toEuclideanCLM (𝕜 := ℝ) M v) a| ≤
      (Fintype.card I : ℝ) * B * ‖v‖ := by
    have happ : (Matrix.toEuclideanCLM (𝕜 := ℝ) M v) a = ∑ b : I, M a b * v b := by
      simp [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [happ]
    exact (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_card_nsmul _ _ (B * ‖v‖) fun b _ => by
        rw [abs_mul]
        exact mul_le_mul (hM a b) (PiLp.norm_apply_le v b) (abs_nonneg _) hB).trans_eq
        (by rw [Finset.card_univ, nsmul_eq_mul, mul_assoc])
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M v‖ ^ 2 ≤
      ((Fintype.card I : ℝ) ^ 2 * B * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have h1 : ∑ a : I, ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) M v) a‖ ^ 2 ≤
        (Fintype.card I : ℝ) * ((Fintype.card I : ℝ) * B * ‖v‖) ^ 2 := by
      refine (Finset.sum_le_card_nsmul _ _ (((Fintype.card I : ℝ) * B * ‖v‖) ^ 2)
        fun a _ => ?_).trans_eq (by rw [Finset.card_univ, nsmul_eq_mul])
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hrow a) 2
    have hcard : (Fintype.card I : ℝ) ≤ (Fintype.card I : ℝ) ^ 2 := by
      exact_mod_cast Nat.le_self_pow (by norm_num : 2 ≠ 0) (Fintype.card I)
    calc ∑ a : I, ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) M v) a‖ ^ 2
        ≤ (Fintype.card I : ℝ) * ((Fintype.card I : ℝ) * B * ‖v‖) ^ 2 := h1
      _ ≤ (Fintype.card I : ℝ) ^ 2 * ((Fintype.card I : ℝ) * B * ‖v‖) ^ 2 :=
          mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
      _ = ((Fintype.card I : ℝ) ^ 2 * B * ‖v‖) ^ 2 := by ring
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) M v),
    mul_nonneg (mul_nonneg (sq_nonneg (Fintype.card I : ℝ)) hB) (norm_nonneg v)]

/-- Uniform integrable entrywise dominance envelope for the full identified Hessian
`hessThetaMatrix` on any compact subset `Θ` of valid parameters when `ν₀ k > 2`. -/
theorem exists_hessThetaMatrix_envelope_of_isCompact
    {Θ : Set EucParam} (hΘ : SatisfiesCompactAssumption ι Θ)
    {θ₀ : EucParam} (hΞ₀ : (paramXi ι θ₀).det ≠ 0) (hν₀ : ∀ k, 2 < paramNu ι θ₀ k) :
    ∃ g : EucΞ → ℝ,
      Integrable g (convTMeasure ι (paramMu ι θ₀) (paramXi ι θ₀)
        (fun k => (paramNu ι θ₀ k : WithTop ℝ))) ∧
      (∀ y, 0 ≤ g y) ∧
      (∀ y, ∀ θ ∈ Θ, ∀ a b, |hessThetaMatrix ι θ y a b| ≤ g y) := by
  have hK : IsCompact Θ := ((satisfiesCompactAssumption_iff ι Θ).mp hΘ).1
  have hval : ∀ θ ∈ Θ, IsValidConvTParam ι θ := ((satisfiesCompactAssumption_iff ι Θ).mp hΘ).2
  have hμc : ContinuousOn (paramMu ι) Θ :=
    ((paramMuCLM ι).continuous.congr (paramMuCLM_apply ι)).continuousOn
  have hΞc : ContinuousOn (paramXi ι) Θ :=
    ((paramXiCLM ι).continuous.congr (paramXiCLM_apply ι)).continuousOn
  have hνc : ContinuousOn (paramNu ι) Θ :=
    ((paramNuCLM ι).continuous.congr (paramNuCLM_apply ι)).continuousOn
  have hdet : ∀ θ ∈ Θ, (paramXi ι θ).det ≠ 0 := fun θ hθ =>
    ((isValidConvTParam_iff ι θ).mp (hval θ hθ)).1
  have hνp : ∀ θ ∈ Θ, ∀ k, 0 < paramNu ι θ k := fun θ hθ =>
    ((isValidConvTParam_iff ι θ).mp (hval θ hθ)).2.2
  have hν₀_0 : ∀ k, 0 < paramNu ι θ₀ k := fun k => by linarith [hν₀ k]
  have hν₀_1 : ∀ k, 1 < paramNu ι θ₀ k := fun k => by linarith [hν₀ k]
  obtain ⟨d₁, hd₁_int, hd₁⟩ := exists_hessMuMu_envelope_of_isCompact ι hK
    (μf := paramMu ι) hΞc hνc hdet hνp (paramMu ι θ₀) (paramXi ι θ₀) hν₀_0
  obtain ⟨d₂, hd₂_int, hd₂⟩ := exists_hessMuXiMatrix_envelope_of_isCompact ι hK hμc hΞc hνc
    hdet hνp (paramMu ι θ₀) hΞ₀ hν₀_1
  choose d₃ hd₃_int hd₃ using fun k : κ => exists_hessMuNu_envelope_of_isCompact ι hK
    (μf := paramMu ι) hΞc hνc hdet hνp (paramMu ι θ₀) (paramXi ι θ₀) hν₀_0 k
  obtain ⟨d₄, hd₄_int, hd₄⟩ := exists_hessXiXiMatrix_envelope_of_isCompact ι hK hμc hΞc hνc
    hdet hνp (paramMu ι θ₀) hΞ₀ hν₀
  obtain ⟨d₅, hd₅_int, hd₅⟩ := exists_hessXiNuMatrix_envelope_of_isCompact ι hK hμc hΞc hνc
    hdet hνp (paramMu ι θ₀) hΞ₀ hν₀_1
  obtain ⟨d₆, hd₆_int, hd₆⟩ := exists_hessNuNuMatrix_envelope_of_isCompact ι hK
    (μf := paramMu ι) (Ξf := paramXi ι) hνc hνp (paramMu ι θ₀) (paramXi ι θ₀) hν₀_0
  let C_U : ℝ := ∑ j : XiParamIdx ι, ∑ u : Σι × Σι, |xiUnpackMat ι u j|
  have hC_U : 0 ≤ C_U := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hcol_U (j : XiParamIdx ι) : ∑ u : Σι × Σι, |xiUnpackMat ι u j| ≤ C_U :=
    Finset.single_le_sum (f := fun j' => ∑ u : Σι × Σι, |xiUnpackMat ι u j'|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  let g : EucΞ → ℝ := fun y =>
    max (d₁ y) 0 + C_U * max (d₂ y) 0 + (∑ k : κ, max (d₃ k y) 0) +
      C_U ^ 2 * max (d₄ y) 0 + C_U * max (d₅ y) 0 + max (d₆ y) 0
  have hg_int : Integrable g (convTMeasure ι (paramMu ι θ₀) (paramXi ι θ₀)
      (fun k => (paramNu ι θ₀ k : WithTop ℝ))) := by
    have : IsProbabilityMeasure (convTMeasure ι (paramMu ι θ₀) (paramXi ι θ₀)
        (fun k => (paramNu ι θ₀ k : WithTop ℝ))) :=
      isProbabilityMeasure_convTMeasure ι _ _ fun k => WithTop.coe_pos.mpr (hν₀_0 k)
    refine (((((hd₁_int.sup (integrable_const 0)).add
      ((hd₂_int.sup (integrable_const 0)).const_mul C_U)).add
      (integrable_finsetSum _ fun k _ => (hd₃_int k).sup (integrable_const 0))).add
      ((hd₄_int.sup (integrable_const 0)).const_mul (C_U ^ 2))).add
      ((hd₅_int.sup (integrable_const 0)).const_mul C_U)).add
      (hd₆_int.sup (integrable_const 0))
  have hg_nn (y : EucΞ) : 0 ≤ g y := by
    have h1 : 0 ≤ max (d₁ y) 0 := le_max_right _ _
    have h2 : 0 ≤ max (d₂ y) 0 := le_max_right _ _
    have h3 : 0 ≤ ∑ k : κ, max (d₃ k y) 0 := Finset.sum_nonneg fun _ _ => le_max_right _ _
    have h4 : 0 ≤ max (d₄ y) 0 := le_max_right _ _
    have h5 : 0 ≤ max (d₅ y) 0 := le_max_right _ _
    have h6 : 0 ≤ max (d₆ y) 0 := le_max_right _ _
    dsimp only [g]; positivity
  refine ⟨g, hg_int, hg_nn, fun y θ hθ a b => ?_⟩
  have hb_muXi (p : Σι) (j : XiParamIdx ι) :
      |(hessMuXiMatrix ι (paramMu ι θ) (paramXi ι θ) (paramNu ι θ) y * xiUnpackMat ι)
        ((), p) j| ≤ C_U * max (d₂ y) 0 := by
    rw [Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ u : Σι × Σι,
          |hessMuXiMatrix ι (paramMu ι θ) (paramXi ι θ) (paramNu ι θ) y ((), p) u *
            xiUnpackMat ι u j|
        ≤ ∑ u : Σι × Σι, max (d₂ y) 0 * |xiUnpackMat ι u j| := Finset.sum_le_sum fun u _ => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right ((hd₂ y θ hθ ((), p) u).trans (le_max_left _ _))
            (abs_nonneg _)
      _ = max (d₂ y) 0 * ∑ u : Σι × Σι, |xiUnpackMat ι u j| := (Finset.mul_sum _ _ _).symm
      _ ≤ max (d₂ y) 0 * C_U := mul_le_mul_of_nonneg_left (hcol_U j) (le_max_right _ _)
      _ = C_U * max (d₂ y) 0 := mul_comm _ _
  have hb_muNu (p : Σι) (k : κ) :
      |hessMuNuMatrix ι (paramMu ι θ) (paramXi ι θ) (paramNu ι θ) y p k| ≤
        ∑ l : κ, max (d₃ l y) 0 := by
    have heq : hessMuNuMatrix ι (paramMu ι θ) (paramXi ι θ) (paramNu ι θ) y p k =
        hessMuNu ι (paramMu ι θ) (paramXi ι θ) (paramNu ι θ) k y p := by
      rw [hessMuNuMatrix_def, Matrix.of_apply, hessMuNu_def, PiLp.smul_apply, smul_eq_mul]
    rw [heq]
    exact (((PiLp.norm_apply_le _ p).trans (hd₃ k y θ hθ)).trans (le_max_left (d₃ k y) 0)).trans
      (Finset.single_le_sum (f := fun l => max (d₃ l y) 0)
        (fun _ _ => le_max_right _ _) (Finset.mem_univ k))
  have hb_xiXi (j j' : XiParamIdx ι) :
      |((xiUnpackMat ι)ᵀ * hessXiXiMatrix ι (paramMu ι θ) (paramXi ι θ) (paramNu ι θ) y *
        xiUnpackMat ι) j j'| ≤ C_U ^ 2 * max (d₄ y) 0 := by
    rw [Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hrow (v : Σι × Σι) :
        |((xiUnpackMat ι)ᵀ * hessXiXiMatrix ι (paramMu ι θ) (paramXi ι θ) (paramNu ι θ) y) j v| ≤
          C_U * max (d₄ y) 0 := by
      rw [Matrix.mul_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ u : Σι × Σι,
            |(xiUnpackMat ι)ᵀ j u *
              hessXiXiMatrix ι (paramMu ι θ) (paramXi ι θ) (paramNu ι θ) y u v|
          ≤ ∑ u : Σι × Σι, |xiUnpackMat ι u j| * max (d₄ y) 0 := Finset.sum_le_sum fun u _ => by
            rw [Matrix.transpose_apply, abs_mul]
            exact mul_le_mul_of_nonneg_left ((hd₄ y θ hθ u v).trans (le_max_left _ _))
              (abs_nonneg _)
        _ = (∑ u : Σι × Σι, |xiUnpackMat ι u j|) * max (d₄ y) 0 := (Finset.sum_mul _ _ _).symm
        _ ≤ C_U * max (d₄ y) 0 := mul_le_mul_of_nonneg_right (hcol_U j) (le_max_right _ _)
    calc ∑ v : Σι × Σι,
          |((xiUnpackMat ι)ᵀ * hessXiXiMatrix ι (paramMu ι θ) (paramXi ι θ) (paramNu ι θ) y) j v *
            xiUnpackMat ι v j'|
        ≤ ∑ v : Σι × Σι, (C_U * max (d₄ y) 0) * |xiUnpackMat ι v j'| :=
          Finset.sum_le_sum fun v _ => by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hrow v) (abs_nonneg _)
      _ = (C_U * max (d₄ y) 0) * ∑ v : Σι × Σι, |xiUnpackMat ι v j'| := (Finset.mul_sum _ _ _).symm
      _ ≤ (C_U * max (d₄ y) 0) * C_U :=
          mul_le_mul_of_nonneg_left (hcol_U j') (mul_nonneg hC_U (le_max_right _ _))
      _ = C_U ^ 2 * max (d₄ y) 0 := by ring
  have hb_xiNu (j : XiParamIdx ι) (k : κ) :
      |((xiUnpackMat ι)ᵀ * hessXiNuMatrix ι (paramMu ι θ) (paramXi ι θ) (paramNu ι θ) y) j k| ≤
        C_U * max (d₅ y) 0 := by
    rw [Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ u : Σι × Σι,
          |(xiUnpackMat ι)ᵀ j u *
            hessXiNuMatrix ι (paramMu ι θ) (paramXi ι θ) (paramNu ι θ) y u k|
        ≤ ∑ u : Σι × Σι, |xiUnpackMat ι u j| * max (d₅ y) 0 := Finset.sum_le_sum fun u _ => by
          rw [Matrix.transpose_apply, abs_mul]
          exact mul_le_mul_of_nonneg_left ((hd₅ y θ hθ u k).trans (le_max_left _ _)) (abs_nonneg _)
      _ = (∑ u : Σι × Σι, |xiUnpackMat ι u j|) * max (d₅ y) 0 := (Finset.sum_mul _ _ _).symm
      _ ≤ C_U * max (d₅ y) 0 := mul_le_mul_of_nonneg_right (hcol_U j) (le_max_right _ _)
  have h1 : 0 ≤ max (d₁ y) 0 := le_max_right _ _
  have h2 : 0 ≤ C_U * max (d₂ y) 0 := mul_nonneg hC_U (le_max_right _ _)
  have h3 : 0 ≤ ∑ k : κ, max (d₃ k y) 0 := Finset.sum_nonneg fun _ _ => le_max_right _ _
  have h4 : 0 ≤ C_U ^ 2 * max (d₄ y) 0 := mul_nonneg (sq_nonneg C_U) (le_max_right _ _)
  have h5 : 0 ≤ C_U * max (d₅ y) 0 := mul_nonneg hC_U (le_max_right _ _)
  have h6 : 0 ≤ max (d₆ y) 0 := le_max_right _ _
  rw [hessThetaMatrix_def, Matrix.of_apply]
  dsimp only [g]
  match a, b with
  | .inl p, .inl p' => linarith [(hd₁ y θ hθ p p').trans (le_max_left (d₁ y) 0)]
  | .inl p, .inr (.inl j) | .inr (.inl j), .inl p => linarith [hb_muXi p j]
  | .inl p, .inr (.inr k) | .inr (.inr k), .inl p => linarith [hb_muNu p k]
  | .inr (.inl j), .inr (.inl j') => linarith [hb_xiXi j j']
  | .inr (.inl j), .inr (.inr k) | .inr (.inr k), .inr (.inl j) => linarith [hb_xiNu j k]
  | .inr (.inr k), .inr (.inr k') =>
    dsimp only
    have hdiag : Matrix.diagonal
        (hessThetaNuNuDiag ι (paramMu ι θ) (paramXi ι θ) (paramNu ι θ) y) k k' =
        hessNuNuMatrix ι (paramMu ι θ) (paramXi ι θ) (paramNu ι θ) y k k' := by
      rw [hessNuNuMatrix_def]
      congr 1; ext l; rw [hessThetaNuNuDiag_def, hessNuNuDiag_def]
    rw [hdiag]; linarith [(hd₆ y θ hθ k k').trans (le_max_left (d₆ y) 0)]

/-! ### 5. Continuity of Score (Joint) and Hessian (in `y`) for Measurability -/

private lemma cont_sum {X α E : Type*} [TopologicalSpace X] [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset α) {f : α → X → E} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (by simp)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma contOn_sum' {X α E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] {U : Set X} (s : Finset α) {f : α → X → E}
    (hf : ∀ i ∈ s, ContinuousOn (f i) U) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (by simp)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_hessThetaMatrix_y {θ : EucParam} (hν : ∀ k, 0 < paramNu ι θ k) :
    Continuous (fun y : EucΞ => hessThetaMatrix ι θ y) := by
  set μ := paramMu ι θ; set Ξ := paramXi ι θ; set ν := paramNu ι θ
  have hX : Continuous (convTResponse ι μ Ξ) :=
    (Ξ⁻¹.toEuclideanLin.continuous_of_finiteDimensional.comp
      (continuous_id.sub continuous_const)).congr fun y => (convTResponse_def ι μ Ξ y).symm
  have hXk (k : κ) : Continuous (convTClusterResponse ι μ Ξ k) :=
    ((eBlock (ι := ι) k)ᵀ.toEuclideanLin.continuous_of_finiteDimensional.comp hX).congr fun y =>
      (convTClusterResponse_def ι μ Ξ k y).symm
  have hWk (k : κ) : Continuous fun y => convTWeight ι (ν k) (convTClusterResponse ι μ Ξ k y) := by
    simp_rw [convTWeight_def]
    exact continuous_const.div (continuous_const.add ((hXk k).norm.pow 2))
      fun _ => ne_of_gt (add_pos_of_pos_of_nonneg (hν k) (sq_nonneg _))
  have huk (k : κ) (p : Σι) : Continuous fun y =>
      ((Ξ⁻¹ᵀ * eBlock (ι := ι) k).toEuclideanLin (convTClusterResponse ι μ Ξ k y)) p :=
    (PiLp.continuous_apply 2 _ p).comp
      ((Ξ⁻¹ᵀ * eBlock (ι := ι) k).toEuclideanLin.continuous_of_finiteDimensional.comp (hXk k))
  have hMk (k : κ) (r c : Σι) : Continuous fun y =>
      ((Ξ⁻¹ᵀ * eBlock (ι := ι) k) *
        Matrix.vecMulVec (convTClusterResponse ι μ Ξ k y).ofLp
          (convTResponse ι μ Ξ y).ofLp) r c := by
    have hfun : (fun y => ((Ξ⁻¹ᵀ * eBlock (ι := ι) k) *
        Matrix.vecMulVec (convTClusterResponse ι μ Ξ k y).ofLp
          (convTResponse ι μ Ξ y).ofLp) r c) =
        fun y => ∑ i : ι k, (Ξ⁻¹ᵀ * eBlock (ι := ι) k) r i *
          (convTClusterResponse ι μ Ξ k y i * convTResponse ι μ Ξ y c) := funext fun y => by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun i _ => by rw [Matrix.vecMulVec_apply]
    rw [hfun]
    exact cont_sum _ fun i _ => continuous_const.mul
      (((PiLp.continuous_apply 2 _ i).comp (hXk k)).mul
        ((PiLp.continuous_apply 2 _ c).comp hX))
  have hμΞ (p : Σι) (u : Σι × Σι) :
      Continuous fun y => hessMuXiMatrix ι μ Ξ ν y ((), p) u := by
    rcases u with ⟨q, s⟩
    have hfun : (fun y => hessMuXiMatrix ι μ Ξ ν y ((), p) (q, s)) = fun y => ∑ k : κ,
        let Xk := convTClusterResponse ι μ Ξ k y; let Wk := convTWeight ι (ν k) Xk
        let uk := (Ξ⁻¹ᵀ * eBlock (ι := ι) k).toEuclideanLin Xk
        let Mk := (Ξ⁻¹ᵀ * eBlock (ι := ι) k) *
          Matrix.vecMulVec Xk.ofLp (convTResponse ι μ Ξ y).ofLp
        (-Wk * (uk s * Ξ⁻¹ q p) +
          (2 * Wk ^ 2 / (ν k + Fintype.card (ι k))) * (uk p * Mk s q) -
          Wk * (convTResponse ι μ Ξ y q * (Ξ⁻¹ᵀ * JBlock (ι := ι) k * Ξ⁻¹) p s)) :=
      funext fun y => by
        rw [hessMuXiMatrix_def]
        simp only [Matrix.sum_apply, Matrix.sub_apply, Matrix.add_apply, neg_smul, Matrix.neg_mul,
          Matrix.smul_mul, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.mul_kroneckerComm, Matrix.submatrix_apply, id_eq, Equiv.prodComm_apply,
          Prod.swap_prod_mk, Matrix.kroneckerMap_apply, Matrix.mul_assoc (Matrix.replicateRow _ _),
          Matrix.transpose_apply, Matrix.vecMulVec_apply, Matrix.vec, Matrix.replicateCol_apply,
          Matrix.replicateRow_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Matrix.mul_apply, eBlock_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact Finset.sum_congr rfl fun k _ => by
          have hrep : (∑ j : ι k,
              (convTClusterResponse ι μ Ξ k y).ofLp j * (1 * Ξ⁻¹ ⟨k, j⟩ s)) =
              ∑ x : ι k, Ξ⁻¹ ⟨k, x⟩ s * (convTClusterResponse ι μ Ξ k y).ofLp x :=
            Finset.sum_congr rfl fun j _ => by ring
          rw [hrep]; ring
    rw [hfun]
    exact cont_sum _ fun k _ =>
      (((hWk k).neg.mul ((huk k s).mul continuous_const)).add
        (((continuous_const.mul ((hWk k).pow 2)).div_const _).mul
          ((huk k p).mul (hMk k s q)))).sub
        ((hWk k).mul (((PiLp.continuous_apply 2 _ q).comp hX).mul continuous_const))
  have hΞΞ (u v : Σι × Σι) : Continuous fun y => hessXiXiMatrix ι μ Ξ ν y u v := by
    rcases u with ⟨a₁, a₂⟩; rcases v with ⟨b₁, b₂⟩
    have hfun : (fun y => hessXiXiMatrix ι μ Ξ ν y (a₁, a₂) (b₁, b₂)) = fun y =>
        Ξ⁻¹ a₁ b₂ * Ξ⁻¹ b₁ a₂ + ∑ k : κ,
          let Xk := convTClusterResponse ι μ Ξ k y; let Wk := convTWeight ι (ν k) Xk
          let Mk := (Ξ⁻¹ᵀ * eBlock (ι := ι) k) *
            Matrix.vecMulVec Xk.ofLp (convTResponse ι μ Ξ y).ofLp
          ((2 * Wk ^ 2 / (ν k + Fintype.card (ι k))) * (Mk a₂ a₁ * Mk b₂ b₁) -
            Wk * (Mk b₂ a₁ * Ξ⁻¹ b₁ a₂ +
              (convTResponse ι μ Ξ y a₁ * convTResponse ι μ Ξ y b₁) *
                (Ξ⁻¹ᵀ * JBlock (ι := ι) k * Ξ⁻¹) a₂ b₂ +
              Ξ⁻¹ a₁ b₂ * Mk a₂ b₁)) := funext fun y => by
      rw [hessXiXiMatrix_def]
      simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.mul_kroneckerComm, Matrix.submatrix_apply, id_eq,
        Equiv.prodComm_apply, Prod.swap_prod_mk, Matrix.kroneckerMap_apply,
        Matrix.transpose_apply, Matrix.vecMulVec_apply, Matrix.vec]
    rw [hfun]
    exact continuous_const.add (cont_sum _ fun k _ =>
      (((continuous_const.mul ((hWk k).pow 2)).div_const _).mul
        ((hMk k a₂ a₁).mul (hMk k b₂ b₁))).sub
        ((hWk k).mul ((((hMk k b₂ a₁).mul continuous_const).add
          ((((PiLp.continuous_apply 2 _ a₁).comp hX).mul
            ((PiLp.continuous_apply 2 _ b₁).comp hX)).mul continuous_const)).add
          (continuous_const.mul (hMk k a₂ b₁)))))
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp_rw [hessThetaMatrix_def, Matrix.of_apply]
  match a, b with
  | .inl p, .inl p' =>
    have hfun : (fun y => hessMuMu ι μ Ξ ν y p p') = fun y => ∑ k : κ,
        let Xk := convTClusterResponse ι μ Ξ k y; let Wk := convTWeight ι (ν k) Xk
        let uk := (Ξ⁻¹ᵀ * eBlock (ι := ι) k).toEuclideanLin Xk
        ((2 * Wk ^ 2 / (ν k + Fintype.card (ι k))) * (uk p * uk p') -
          Wk * (Ξ⁻¹ᵀ * JBlock (ι := ι) k * Ξ⁻¹) p p') := funext fun y => by
      rw [hessMuMu_def]
      simp only [Matrix.sum_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 2
      have hB : (eBlock (ι := ι) k)ᵀ * Ξ⁻¹ = (Ξ⁻¹ᵀ * eBlock (ι := ι) k)ᵀ := by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      rw [Matrix.mul_assoc ((Ξ⁻¹ᵀ * eBlock (ι := ι) k) *
        Matrix.vecMulVec (convTClusterResponse ι μ Ξ k y).ofLp
          (convTClusterResponse ι μ Ξ k y).ofLp), hB]
      generalize Ξ⁻¹ᵀ * eBlock (ι := ι) k = A
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hfun]
    exact cont_sum _ fun k _ =>
      (((continuous_const.mul ((hWk k).pow 2)).div_const _).mul ((huk k p).mul (huk k p'))).sub
        ((hWk k).mul continuous_const)
  | .inl p, .inr (.inl j) | .inr (.inl j), .inl p =>
    simp_rw [Matrix.mul_apply]
    exact cont_sum _ fun u _ => (hμΞ p u).mul continuous_const
  | .inl p, .inr (.inr k) | .inr (.inr k), .inl p =>
    simp_rw [hessMuNuMatrix_def, Matrix.of_apply]
    exact (continuous_const.mul ((hWk k).sub ((hWk k).pow 2))).mul (huk k p)
  | .inr (.inl j), .inr (.inl j') =>
    simp_rw [Matrix.mul_apply, Finset.sum_mul]
    exact cont_sum _ fun v _ => cont_sum _ fun u _ =>
      (continuous_const.mul (hΞΞ u v)).mul continuous_const
  | .inr (.inl j), .inr (.inr k) | .inr (.inr k), .inr (.inl j) =>
    dsimp only
    simp_rw [Matrix.mul_apply]
    refine cont_sum _ fun u _ => continuous_const.mul ?_
    have heq : (fun y : EucΞ => hessXiNuMatrix ι μ Ξ ν y u k) = fun y =>
        (1 / (ν k + Fintype.card (ι k)) *
          (convTWeight ι (ν k) (convTClusterResponse ι μ Ξ k y) -
            convTWeight ι (ν k) (convTClusterResponse ι μ Ξ k y) ^ 2)) *
          (((Ξ⁻¹ᵀ * eBlock (ι := ι) k) *
            Matrix.vecMulVec (convTClusterResponse ι μ Ξ k y).ofLp
              (convTResponse ι μ Ξ y).ofLp) u.2 u.1) := funext fun y => by
      rw [hessXiNuMatrix_apply, hessXiNuVector_def, Matrix.vecLinearEquiv_apply]; rfl
    rw [heq]
    exact (continuous_const.mul ((hWk k).sub ((hWk k).pow 2))).mul (hMk k u.2 u.1)
  | .inr (.inr k), .inr (.inr k') =>
    by_cases hkk' : k = k'
    · subst hkk'; simp_rw [Matrix.diagonal_apply_eq, hessThetaNuNuDiag_def]
      exact continuous_const.add
        (continuous_const.mul (((hWk k).pow 2).sub (continuous_const.mul (hWk k))))
    · simp_rw [Matrix.diagonal_apply_ne _ hkk']; exact continuous_const

private lemma continuousOn_scoreTheta_prod :
    ContinuousOn (fun p : EucParam × EucΞ => scoreTheta ι p.1 p.2)
      ({θ : EucParam | (paramXi ι θ).det ≠ 0 ∧ ∀ k, 0 < paramNu ι θ k} ×ˢ Set.univ) := by
  set U := {θ : EucParam | (paramXi ι θ).det ≠ 0 ∧ ∀ k, 0 < paramNu ι θ k} ×ˢ (Set.univ : Set EucΞ)
  have hΞ : ContinuousOn (fun p : EucParam × EucΞ => paramXi ι p.1) U := by
    simpa only [Function.comp_def, paramXiCLM_apply] using
      ((paramXiCLM ι).continuous.comp continuous_fst).continuousOn
  have hμ_c : Continuous (fun p : EucParam × EucΞ => paramMu ι p.1) := by
    simpa only [Function.comp_def, paramMuCLM_apply] using
      (paramMuCLM ι).continuous.comp continuous_fst
  have hν_c : Continuous (fun p : EucParam × EucΞ => paramNu ι p.1) := by
    simpa only [Function.comp_def, paramNuCLM_apply] using
      (paramNuCLM ι).continuous.comp continuous_fst
  have hev (r c : Σι) : Continuous (fun M : MatΞ => M r c) := by
    let ev : MatΞ →ₗ[ℝ] ℝ :=
      { toFun := fun M => M r c, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    exact ev.continuous_of_finiteDimensional
  have hA_ent (r c : Σι) : ContinuousOn (fun p : EucParam × EucΞ => (paramXi ι p.1)⁻¹ r c) U := by
    have hfun : (fun p : EucParam × EucΞ => (paramXi ι p.1)⁻¹ r c) =
        fun p => (paramXi ι p.1).det⁻¹ * (paramXi ι p.1).adjugate r c := funext fun p => by
      rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    rw [hfun]
    have hdet_c : ContinuousOn (fun p : EucParam × EucΞ => (paramXi ι p.1).det) U :=
      continuous_id.matrix_det.comp_continuousOn hΞ
    have hadj_c : ContinuousOn (fun p : EucParam × EucΞ => (paramXi ι p.1).adjugate r c) U :=
      ((hev r c).comp continuous_id.matrix_adjugate).comp_continuousOn hΞ
    exact (hdet_c.inv₀ fun p hp => hp.1.1).mul hadj_c
  have hX_ent (r : Σι) : ContinuousOn
      (fun p : EucParam × EucΞ => convTResponse ι (paramMu ι p.1) (paramXi ι p.1) p.2 r) U := by
    have hfun : (fun p : EucParam × EucΞ =>
        convTResponse ι (paramMu ι p.1) (paramXi ι p.1) p.2 r) =
        fun p => ∑ q : Σι, (paramXi ι p.1)⁻¹ r q * (p.2 q - paramMu ι p.1 q) := funext fun p => by
      rw [convTResponse_def]; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [hfun]
    exact contOn_sum' _ fun q _ => (hA_ent r q).mul
      (((PiLp.continuous_apply 2 _ q).comp continuous_snd).continuousOn.sub
        (((PiLp.continuous_apply 2 _ q).comp hμ_c).continuousOn))
  have hXk_ent (k : κ) (i : ι k) : ContinuousOn
      (fun p : EucParam × EucΞ =>
        convTClusterResponse ι (paramMu ι p.1) (paramXi ι p.1) k p.2 i) U := by
    exact (hX_ent ⟨k, i⟩).congr fun p _ => by
      rw [convTClusterResponse_def, toEuclideanLin_transpose_eBlock]
  have hXk_sq (k : κ) : ContinuousOn
      (fun p : EucParam × EucΞ =>
        ‖convTClusterResponse ι (paramMu ι p.1) (paramXi ι p.1) k p.2‖ ^ 2) U := by
    have hfun : (fun p : EucParam × EucΞ =>
        ‖convTClusterResponse ι (paramMu ι p.1) (paramXi ι p.1) k p.2‖ ^ 2) =
        fun p => ∑ i : ι k,
          (convTClusterResponse ι (paramMu ι p.1) (paramXi ι p.1) k p.2 i) ^ 2 :=
      funext fun p => by rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
    rw [hfun]
    exact contOn_sum' _ fun i _ => (hXk_ent k i).pow 2
  have hν_ent (k : κ) : ContinuousOn (fun p : EucParam × EucΞ => paramNu ι p.1 k) U :=
    ((continuous_apply k).comp hν_c).continuousOn
  have hWk (k : κ) : ContinuousOn
      (fun p : EucParam × EucΞ => convTWeight ι (paramNu ι p.1 k)
        (convTClusterResponse ι (paramMu ι p.1) (paramXi ι p.1) k p.2)) U := by
    simp_rw [convTWeight_def]
    exact ((hν_ent k).add continuousOn_const).div ((hν_ent k).add (hXk_sq k)) fun p hp =>
      ne_of_gt (add_pos_of_pos_of_nonneg (hp.1.2 k) (sq_nonneg _))
  change ContinuousOn
    (fun p : EucParam × EucΞ => WithLp.toLp 2 (fun idx => scoreTheta ι p.1 p.2 idx)) U
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr fun idx => ?_)
  rcases idx with r | j | k
  · have hfun : (fun p : EucParam × EucΞ => scoreTheta ι p.1 p.2 (.inl r)) =
        fun p => ∑ k : κ, convTWeight ι (paramNu ι p.1 k)
            (convTClusterResponse ι (paramMu ι p.1) (paramXi ι p.1) k p.2) *
          ∑ i : ι k, (paramXi ι p.1)⁻¹ ⟨k, i⟩ r *
            convTClusterResponse ι (paramMu ι p.1) (paramXi ι p.1) k p.2 i := funext fun p => by
      rw [scoreTheta_inl, scoreMu_def, WithLp.ofLp_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun k _ => by
        simp only [PiLp.smul_apply, smul_eq_mul, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Matrix.mul_apply, Matrix.transpose_apply, eBlock_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hfun]
    exact contOn_sum' _ fun k _ => (hWk k).mul (contOn_sum' _ fun i _ =>
      (hA_ent ⟨k, i⟩ r).mul (hXk_ent k i))
  · have hfun : (fun p : EucParam × EucΞ => scoreTheta ι p.1 p.2 (.inr (.inl j))) =
        fun p => ∑ u : Σι × Σι, xiUnpackMat ι u j *
          ((∑ k : κ, convTWeight ι (paramNu ι p.1 k)
              (convTClusterResponse ι (paramMu ι p.1) (paramXi ι p.1) k p.2) *
            ((∑ i : ι k, (paramXi ι p.1)⁻¹ ⟨k, i⟩ u.2 *
              convTClusterResponse ι (paramMu ι p.1) (paramXi ι p.1) k p.2 i) *
              convTResponse ι (paramMu ι p.1) (paramXi ι p.1) p.2 u.1)) -
            (paramXi ι p.1)⁻¹ u.1 u.2) := funext fun p => by
      simp only [scoreTheta_inr_inl, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vec,
        scoreXi_def, Matrix.sub_apply, Matrix.sum_apply]
      exact Finset.sum_congr rfl fun u _ => by
        congr 2; exact Finset.sum_congr rfl fun k _ => by
          simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
            eBlock_apply, Matrix.vecMulVec_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte, Finset.sum_mul, mul_assoc]
    rw [hfun]
    exact contOn_sum' _ fun u _ => continuousOn_const.mul ((contOn_sum' _ fun k _ =>
      (hWk k).mul ((contOn_sum' _ fun i _ => (hA_ent ⟨k, i⟩ u.2).mul (hXk_ent k i)).mul
        (hX_ent u.1))).sub (hA_ent u.1 u.2))
  · simp_rw [scoreTheta_inr_inr, scoreNu_def]
    have hdig : ContinuousOn Real.digamma (Set.Ioi 0) := by
      have hpg := (Real.contDiffOn_polygamma_Ioi 0).continuousOn
      exact hpg.congr fun x _ => (Real.polygamma_zero x).symm
    have h1 := hdig.comp (((hν_ent k).add continuousOn_const).div_const 2) fun p hp =>
      show 0 < (paramNu ι p.1 k + (Fintype.card (ι k) : ℝ)) / 2 by have := hp.1.2 k; positivity
    have h2 := hdig.comp ((hν_ent k).div_const 2) fun p hp =>
      show 0 < paramNu ι p.1 k / 2 by have := hp.1.2 k; positivity
    have hlog := (continuousOn_const.add ((hXk_sq k).div (hν_ent k) fun p hp =>
      (hp.1.2 k).ne')).log fun p hp => ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one
        (div_nonneg (sq_nonneg _) (hp.1.2 k).le))
    exact continuousOn_const.mul ((((h1.sub h2).add continuousOn_const).sub (hWk k)).sub hlog)

/-! ### 6. Theorem `thm:MLE-consistent-asN` Part (ii): Asymptotic Normality -/

/-- **Theorem `thm:MLE-consistent-asN` Part (ii) — Asymptotic Normality** (`Convolt.tex` lines
1129–1133, Appendix lines 2748–2974): when `θ₀ ∈ interior Θ` and `ν₀ k > 2` for all clusters `k`,
the centered and `√T`-scaled convolution-$t$ MLE converges in distribution to the centered
multivariate Gaussian with inverse Fisher information covariance `(fisherThetaMatrix ι θ₀)⁻¹`. -/
theorem mle_asymptotic_normality
    {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [∀ k, Nonempty (ι k)]
    {Θ : Set EucParam} (hΘ : SatisfiesCompactAssumption ι Θ)
    (hOrd : IsClusterOrderIdentified ι Θ)
    {θ₀ : EucParam} (hθ₀_int : θ₀ ∈ interior Θ)
    (hν_gt_two : ∀ k, 2 < paramNu ι θ₀ k)
    {Y : ℕ → Ω → EucΞ}
    (hY_meas : ∀ t, Measurable (Y t))
    (hY_indep : iIndepFun Y P)
    (hY_law : ∀ t, HasLaw (Y t) (convTMeasure ι (paramMu ι θ₀) (paramXi ι θ₀)
      (fun k => (paramNu ι θ₀ k : WithTop ℝ))) P)
    {θHat : ℕ → Ω → EucParam}
    (hθHat_meas : ∀ T, AEMeasurable (θHat T) P)
    (hMLE : ∀ᵐ ω ∂P, ∀ᶠ T : ℕ in Filter.atTop,
      IsEmpiricalMaximizerOn Θ (sampleAvgConvTLogLik ι Y T ω) (θHat T ω))
    {W : Ω' → EucParam}
    (hW : HasLaw W (multivariateGaussian 0 (fisherThetaMatrix ι θ₀)⁻¹) P') :
    TendstoInDistribution (fun (T : ℕ) ω => √(T : ℝ) • (θHat T ω - θ₀))
      Filter.atTop W (fun _ => P) P' := by
  have hθ₀ : θ₀ ∈ Θ := interior_subset hθ₀_int
  have hΘ_comp : IsCompact Θ := ((satisfiesCompactAssumption_iff ι Θ).mp hΘ).1
  have hΘ_val : ∀ θ ∈ Θ, IsValidConvTParam ι θ := ((satisfiesCompactAssumption_iff ι Θ).mp hΘ).2
  have hv₀ := (isValidConvTParam_iff ι θ₀).mp (hΘ_val θ₀ hθ₀)
  have hν₀_1 : ∀ k, 1 < paramNu ι θ₀ k := fun k => by linarith [hν_gt_two k]
  set P₀ := convTMeasure ι (paramMu ι θ₀) (paramXi ι θ₀)
    (fun k => (paramNu ι θ₀ k : WithTop ℝ))
  have hP₀_prob : IsProbabilityMeasure P₀ :=
    isProbabilityMeasure_convTMeasure ι _ _ fun k => WithTop.coe_pos.mpr (hv₀.2.2 k)
  have hY_pw : Pairwise fun i j => IndepFun (Y i) (Y j) P := fun _ _ hij => hY_indep.indepFun hij
  have hY_ident : ∀ t, IdentDistrib (Y t) (Y 0) P P := fun t =>
    ⟨(hY_meas t).aemeasurable, (hY_meas 0).aemeasurable,
      (hY_law t).map_eq.trans (hY_law 0).map_eq.symm⟩
  -- Step 1: Open ball inside `interior Θ ⊆ Θ` and closed sub-ball `B`.
  obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.isOpen_iff.mp isOpen_interior θ₀ hθ₀_int
  have hball_Θ : Metric.ball θ₀ δ ⊆ Θ := hball_sub.trans interior_subset
  let r : ℝ := δ / 2
  have hr_pos : 0 < r := half_pos hδ_pos
  have hcball_ball : Metric.closedBall θ₀ r ⊆ Metric.ball θ₀ δ :=
    Metric.closedBall_subset_ball (half_lt_self hδ_pos)
  have hcball_Θ : Metric.closedBall θ₀ r ⊆ Θ := hcball_ball.trans hball_Θ
  -- Step 2: Estimating equation `Ψ_est` and population score `Ψ`.
  let Ψ_est : ℕ → Ω → EucParam → EucParam := fun T ω θ =>
    -((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, scoreTheta ι θ (Y t ω))
  let Ψ : EucParam → EucParam := fun θ => -∫ y, scoreTheta ι θ y ∂P₀
  let toEucLin : Matrix (ConvTParamIdx ι) (ConvTParamIdx ι) ℝ →ₗ[ℝ]
      (EucParam →L[ℝ] EucParam) :=
    { toFun := fun M => Matrix.toEuclideanCLM (𝕜 := ℝ) M
      map_add' := fun M N => map_add (Matrix.toEuclideanCLM (𝕜 := ℝ)) M N
      map_smul' := fun c M => map_smul (Matrix.toEuclideanCLM (𝕜 := ℝ)) c M }
  have hclm_cont : Continuous
      (fun M : Matrix (ConvTParamIdx ι) (ConvTParamIdx ι) ℝ =>
        Matrix.toEuclideanCLM (𝕜 := ℝ) M) := toEucLin.continuous_of_finiteDimensional
  have hmat_eval_cont (a b : ConvTParamIdx ι) :
      Continuous (fun M : Matrix (ConvTParamIdx ι) (ConvTParamIdx ι) ℝ => M a b) := by
    let ev : Matrix (ConvTParamIdx ι) (ConvTParamIdx ι) ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun M => M a b
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact ev.continuous_of_finiteDimensional
  -- Step 3: Uniform Hessian envelope `g` on `Θ`.
  obtain ⟨g, hg_intP₀, hg_nn, hg_dom⟩ :=
    exists_hessThetaMatrix_envelope_of_isCompact ι hΘ hv₀.1 hν_gt_two
  have hg_intP : Integrable (fun ω => g (Y 0 ω)) P := by
    change Integrable (g ∘ Y 0) P
    have hmeas : AEStronglyMeasurable g (Measure.map (Y 0) P) := by
      rw [(hY_law 0).map_eq]; exact hg_intP₀.aestronglyMeasurable
    rw [← integrable_map_measure hmeas (hY_meas 0).aemeasurable, (hY_law 0).map_eq]
    exact hg_intP₀
  let C_I : ℝ := (Fintype.card (ConvTParamIdx ι) : ℝ) ^ 2
  have hC_I_nn : 0 ≤ C_I := sq_nonneg _
  have hhess_meas : ∀ θ ∈ Θ, Measurable (fun y => hessThetaMatrix ι θ y) := fun θ hθ =>
    (continuous_hessThetaMatrix_y ι ((isValidConvTParam_iff ι θ).mp (hΘ_val θ hθ)).2.2).measurable
  have hhess_int (θ : EucParam) (hθ : θ ∈ Θ) : Integrable (hessThetaMatrix ι θ) P₀ :=
    integrable_matrix_iff.mpr fun a b =>
      hg_intP₀.mono' ((measurable_pi_apply b).comp ((measurable_pi_apply a).comp
        (hhess_meas θ hθ))).aestronglyMeasurable
        (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hg_dom y θ hθ a b)
  -- Step 4: Entrywise and operator-norm Uniform SLLN for `hessThetaMatrix` on `Θ`.
  have hH_entry_cont (a b : ConvTParamIdx ι) (y : EucΞ) :
      ContinuousOn (fun θ => hessThetaMatrix ι θ y a b) Θ :=
    (hmat_eval_cont a b).comp_continuousOn
      ((continuousOn_hessThetaMatrix ι y).mono fun θ hθ =>
        ⟨((isValidConvTParam_iff ι θ).mp (hΘ_val θ hθ)).1,
          ((isValidConvTParam_iff ι θ).mp (hΘ_val θ hθ)).2.2⟩)
  have hH_unif_entry (a b : ConvTParamIdx ι) :
      ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ T : ℕ in atTop, ∀ θ ∈ Θ,
        |(T : ℝ)⁻¹ * (∑ t ∈ Finset.range T, hessThetaMatrix ι θ (Y t ω) a b) -
          ∫ y, hessThetaMatrix ι θ y a b ∂P₀| < ε := by
    have hq_meas : ∀ θ ∈ Θ, Measurable (fun y => hessThetaMatrix ι θ y a b) := fun θ hθ =>
      (measurable_pi_apply b).comp ((measurable_pi_apply a).comp (hhess_meas θ hθ))
    have hraw := ae_uniform_tendsto_sampleAvg_of_continuous_dominated hΘ_comp hY_meas hY_pw
      hY_ident hq_meas (hH_entry_cont a b) hg_intP (fun y θ hθ => hg_dom y θ hθ a b)
    refine hraw.mono fun ω hω ε hε => (hω ε hε).mono fun T hT θ hθ => ?_
    have heq : ∫ ω', hessThetaMatrix ι θ (Y 0 ω') a b ∂P = ∫ y, hessThetaMatrix ι θ y a b ∂P₀ := by
      rw [← (hY_law 0).map_eq,
        integral_map (hY_meas 0).aemeasurable (hq_meas θ hθ).aestronglyMeasurable]
    simpa only [heq] using hT θ hθ
  have hH_unif_all : ∀ᵐ ω ∂P, ∀ a b : ConvTParamIdx ι, ∀ ε > 0, ∀ᶠ T : ℕ in atTop, ∀ θ ∈ Θ,
      |(T : ℝ)⁻¹ * (∑ t ∈ Finset.range T, hessThetaMatrix ι θ (Y t ω) a b) -
        ∫ y, hessThetaMatrix ι θ y a b ∂P₀| < ε :=
    ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => hH_unif_entry a b
  let D_mat : ℕ → Ω → EucParam → Matrix (ConvTParamIdx ι) (ConvTParamIdx ι) ℝ := fun T ω θ =>
    -((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, hessThetaMatrix ι θ (Y t ω)) +
      ∫ y, hessThetaMatrix ι θ y ∂P₀
  have hD_unif : ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ T : ℕ in atTop, ∀ θ ∈ Θ,
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (D_mat T ω θ)‖ ≤ ε := by
    refine hH_unif_all.mono fun ω hω ε hε => ?_
    let η : ℝ := ε / (C_I + 1)
    have hη_pos : 0 < η := div_pos hε (by linarith)
    have hall : ∀ᶠ T : ℕ in atTop, ∀ p : ConvTParamIdx ι × ConvTParamIdx ι, ∀ θ ∈ Θ,
        |(T : ℝ)⁻¹ * (∑ t ∈ Finset.range T, hessThetaMatrix ι θ (Y t ω) p.1 p.2) -
          ∫ y, hessThetaMatrix ι θ y p.1 p.2 ∂P₀| < η :=
      eventually_all.mpr fun p => hω p.1 p.2 η hη_pos
    refine hall.mono fun T hT θ hθ => ?_
    have hent (a b : ConvTParamIdx ι) : |D_mat T ω θ a b| ≤ η := by
      have h1 := (hT (a, b) θ hθ).le
      have happly : D_mat T ω θ a b =
          -((T : ℝ)⁻¹ * (∑ t ∈ Finset.range T, hessThetaMatrix ι θ (Y t ω) a b) -
            ∫ y, hessThetaMatrix ι θ y a b ∂P₀) := by
        dsimp only [D_mat]
        rw [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
          integral_matrix_apply (hhess_int θ hθ)]
        ring
      rw [happly, abs_neg]; exact h1
    exact (opNorm_toEuclideanCLM_le hη_pos.le hent).trans <| by
      change C_I * (ε / (C_I + 1)) ≤ ε
      rw [mul_div_assoc', div_le_iff₀ (by linarith : (0 : ℝ) < C_I + 1)]
      nlinarith
  -- Step 5: Differentiation under the integral sign for `Ψ` on `Metric.ball θ₀ δ`.
  have hΨ_fderiv_ball (θ : EucParam) (hθ : θ ∈ Metric.ball θ₀ δ) :
      HasFDerivAt Ψ (-(Matrix.toEuclideanCLM (𝕜 := ℝ) (∫ y, hessThetaMatrix ι θ y ∂P₀))) θ := by
    have hsc_meas (θ' : EucParam) (hθ' : θ' ∈ Metric.ball θ₀ δ) :
        AEStronglyMeasurable (scoreTheta ι θ') P₀ := by
      have hv := (isValidConvTParam_iff ι θ').mp (hΘ_val θ' (hball_Θ hθ'))
      have hcont : Continuous fun y : EucΞ => scoreTheta ι θ' y :=
        (continuousOn_scoreTheta_prod ι).comp_continuous
          (continuous_const.prodMk continuous_id) fun y => ⟨⟨hv.1, hv.2.2⟩, Set.mem_univ y⟩
      exact hcont.aestronglyMeasurable
    have hscore_int_ball : Integrable (scoreTheta ι θ) P₀ := by
      -- Bound `‖scoreTheta θ y - scoreTheta θ₀ y‖ ≤ (C_I * g y) * ‖θ - θ₀‖` via MVT on convex ball!
      have hdiff_diff (y : EucΞ) :
          ‖scoreTheta ι θ y - scoreTheta ι θ₀ y‖ ≤ (C_I * g y) * ‖θ - θ₀‖ := by
        refine (convex_ball θ₀ δ).norm_image_sub_le_of_norm_hasFDerivWithin_le
          (f := fun θ' => scoreTheta ι θ' y)
          (f' := fun θ' => Matrix.toEuclideanCLM (𝕜 := ℝ) (hessThetaMatrix ι θ' y))
          (fun θ' hθ' => (hasFDerivAt_scoreTheta ι
            ((isValidConvTParam_iff ι θ').mp (hΘ_val θ' (hball_Θ hθ'))).1
            ((isValidConvTParam_iff ι θ').mp (hΘ_val θ' (hball_Θ hθ'))).2.2 y).hasFDerivWithinAt)
          (fun θ' hθ' => opNorm_toEuclideanCLM_le (hg_nn y) (hg_dom y θ' (hball_Θ hθ')))
          (Metric.mem_ball_self hδ_pos) hθ
      have hsub_int : Integrable (fun y => scoreTheta ι θ y - scoreTheta ι θ₀ y) P₀ :=
        ((hg_intP₀.const_mul C_I).mul_const ‖θ - θ₀‖).mono'
          ((hsc_meas θ hθ).sub (hsc_meas θ₀ (Metric.mem_ball_self hδ_pos)))
          (Eventually.of_forall hdiff_diff)
      have h0_int : Integrable (scoreTheta ι θ₀) P₀ := integrable_scoreTheta ι hv₀.1 hν₀_1
      exact (hsub_int.add h0_int).congr (Eventually.of_forall fun y => sub_add_cancel _ _)
    have hball_nhds : Metric.ball θ₀ δ ∈ 𝓝 θ := Metric.isOpen_ball.mem_nhds hθ
    have hparam := hasFDerivAt_integral_of_dominated_of_fderiv_le
      (𝕜 := ℝ) (μ := P₀) (F := scoreTheta ι)
      (F' := fun θ' y => Matrix.toEuclideanCLM (𝕜 := ℝ) (hessThetaMatrix ι θ' y))
      (s := Metric.ball θ₀ δ) (x₀ := θ) (bound := fun y => C_I * g y)
      hball_nhds
      (Filter.eventually_of_mem hball_nhds fun θ' hθ' => hsc_meas θ' hθ')
      hscore_int_ball
      (hclm_cont.comp
        (continuous_hessThetaMatrix_y ι
          ((isValidConvTParam_iff ι θ).mp (hΘ_val θ (hball_Θ hθ))).2.2)).aestronglyMeasurable
      (Eventually.of_forall fun y θ' hθ' =>
        opNorm_toEuclideanCLM_le (hg_nn y) (hg_dom y θ' (hball_Θ hθ')))
      (hg_intP₀.const_mul C_I)
      (Eventually.of_forall fun y θ' hθ' =>
        hasFDerivAt_scoreTheta ι
          ((isValidConvTParam_iff ι θ').mp (hΘ_val θ' (hball_Θ hθ'))).1
          ((isValidConvTParam_iff ι θ').mp (hΘ_val θ' (hball_Θ hθ'))).2.2 y)
    have hcomm : ∫ y, Matrix.toEuclideanCLM (𝕜 := ℝ) (hessThetaMatrix ι θ y) ∂P₀ =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (∫ y, hessThetaMatrix ι θ y ∂P₀) :=
      toEucLin.toContinuousLinearMap.integral_comp_comm (hhess_int θ (hball_Θ hθ))
    have hneg := hparam.neg
    rwa [hcomm] at hneg
  -- Step 6: Verify the 8 hypotheses of the Z-estimator information-equality Gaussian CLT.
  have hV : (fisherThetaMatrix ι θ₀).PosDef :=
    posDef_fisherThetaMatrix ι hv₀.1 hv₀.2.1 hν_gt_two
  have hr_tend : Tendsto (fun T : ℕ => √(T : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hΨ0 : Ψ θ₀ = 0 := by
    dsimp only [Ψ]; rw [integral_scoreTheta_eq_zero ι hv₀.1 hν₀_1, neg_zero]
  have hΨ_deriv : HasFDerivAt Ψ (Matrix.toEuclideanCLM (𝕜 := ℝ) (fisherThetaMatrix ι θ₀)) θ₀ := by
    have h1 := hΨ_fderiv_ball θ₀ (Metric.mem_ball_self hδ_pos)
    rw [integral_hessThetaMatrix_eq_neg_fisherThetaMatrix ι hv₀.1 hν_gt_two, map_neg, neg_neg] at h1
    exact h1
  have hstrong := mle_strong_consistency ι hΘ hOrd hθ₀ hY_meas hY_pw hY_law hMLE
  have hθ_cons := mle_weak_consistency ι hΘ hOrd hθ₀ hY_meas hY_pw hY_law hθHat_meas hMLE
  -- Approximate Z-estimator condition `hZ_approx` (exact Fermat zero eventually a.s.).
  have hZ_approx : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun (T : ℕ) => P.real {ω | ε ≤ ‖√(T : ℝ) • Ψ_est T ω (θHat T ω)‖})
        atTop (𝓝 0) := by
    intro ε hε
    let O : Set (EucParam × EucΞ) :=
      {θ : EucParam | (paramXi ι θ).det ≠ 0 ∧ ∀ k, 0 < paramNu ι θ k} ×ˢ Set.univ
    have hΞ_c : Continuous (paramXi ι) :=
      (paramXiCLM ι).continuous.congr (paramXiCLM_apply ι)
    have hν_c : Continuous (paramNu ι) :=
      (paramNuCLM ι).continuous.congr (paramNuCLM_apply ι)
    have hO1 : IsOpen {θ : EucParam | (paramXi ι θ).det ≠ 0} :=
      (isOpen_compl_singleton (x := (0 : ℝ))).preimage (continuous_id.matrix_det.comp hΞ_c)
    have hO2 : IsOpen {θ : EucParam | ∀ k, 0 < paramNu ι θ k} := by
      have hset : {θ : EucParam | ∀ k, 0 < paramNu ι θ k} =
          ⋂ k, {θ : EucParam | 0 < paramNu ι θ k} := by ext; simp
      rw [hset]
      exact isOpen_iInter_of_finite fun k =>
        isOpen_lt continuous_const ((continuous_apply k).comp hν_c)
    have hO_open : IsOpen O := (hO1.inter hO2).prod isOpen_univ
    let G : EucParam × EucΞ → EucParam := O.indicator (fun p => scoreTheta ι p.1 p.2)
    have hG_meas : Measurable G :=
      measurable_indicator_of_continuousOn_open hO_open (continuousOn_scoreTheta_prod ι)
    let Z_reg : ℕ → Ω → EucParam := fun T ω =>
      -((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, G (θHat T ω, Y t ω))
    have hZ_reg_meas (T : ℕ) : AEMeasurable (fun ω => ‖√(T : ℝ) • Z_reg T ω‖) P := by
      have hterm (t : ℕ) : AEMeasurable (fun ω => G (θHat T ω, Y t ω)) P :=
        hG_meas.comp_aemeasurable ((hθHat_meas T).prodMk (hY_meas t).aemeasurable)
      have hsum : AEMeasurable (fun ω => ∑ t ∈ Finset.range T, G (θHat T ω, Y t ω)) P :=
        Finset.aemeasurable_fun_sum _ fun t _ => hterm t
      exact continuous_norm.measurable.comp_aemeasurable
        ((measurable_const_smul _).comp_aemeasurable
          (((measurable_const_smul _).comp_aemeasurable hsum).neg))
    have hZ_zero_ae : ∀ᵐ ω ∂P, ∀ᶠ T : ℕ in atTop, Z_reg T ω = 0 := by
      filter_upwards [hstrong, hMLE] with ω hω_conv hω_mle
      filter_upwards [Metric.tendsto_nhds.mp hω_conv r hr_pos, hω_mle, eventually_ge_atTop 1]
        with T hT_ball hT_mle hT_ge
      have hθ_mem_ball : θHat T ω ∈ Metric.ball θ₀ δ :=
        hcball_ball (Metric.mem_closedBall.mpr (le_of_lt hT_ball))
      have hθ_valid := (isValidConvTParam_iff ι (θHat T ω)).mp (hΘ_val _ (hball_Θ hθ_mem_ball))
      have hZ_eq : Z_reg T ω = Ψ_est T ω (θHat T ω) := by
        dsimp only [Z_reg, Ψ_est, G]
        congr 2; refine Finset.sum_congr rfl fun t _ => ?_
        exact Set.indicator_of_mem (s := O) ⟨⟨hθ_valid.1, hθ_valid.2.2⟩, Set.mem_univ _⟩ _
      rw [hZ_eq]
      have hlocmax : IsLocalMax (sampleAvgConvTLogLik ι Y T ω) (θHat T ω) :=
        Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hθ_mem_ball) fun θ' hθ' =>
          ((isEmpiricalMaximizerOn_iff.mp hT_mle).2 θ' (hball_Θ hθ'))
      have hfderiv_avg : HasFDerivAt (sampleAvgConvTLogLik ι Y T ω)
          (innerSL ℝ (-Ψ_est T ω (θHat T ω))) (θHat T ω) := by
        have hsum_fd : HasFDerivAt
            (fun θ' => ∑ t ∈ Finset.range T, convTLogLikParam ι θ' (Y t ω))
            (∑ t ∈ Finset.range T, innerSL ℝ (scoreTheta ι (θHat T ω) (Y t ω))) (θHat T ω) :=
          HasFDerivAt.fun_sum fun t _ =>
            hasFDerivAt_convTLogLikParam ι hθ_valid.1 hθ_valid.2.2 (Y t ω)
        have hsmul_fd := hsum_fd.const_smul (T : ℝ)⁻¹
        refine hsmul_fd.congr_fderiv ?_
        ext h
        simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply,
          Finset.sum_apply, innerSL_apply_apply, Ψ_est, neg_neg, real_inner_smul_left,
          sum_inner, smul_eq_mul]
      have hzero_clm := hlocmax.hasFDerivAt_eq_zero hfderiv_avg
      have hinner0 : ⟪-Ψ_est T ω (θHat T ω), -Ψ_est T ω (θHat T ω)⟫ = 0 := by
        have hval0 := congrArg (fun L : EucParam →L[ℝ] ℝ => L (-Ψ_est T ω (θHat T ω))) hzero_clm
        simpa [innerSL_apply_apply] using hval0
      exact neg_eq_zero.mp (inner_self_eq_zero.mp hinner0)
    have hZ_reg_tend :
        Tendsto (fun (T : ℕ) => P.real {ω | ε ≤ ‖√(T : ℝ) • Z_reg T ω‖}) atTop (𝓝 0) :=
      tendsto_measureReal_of_ae_eventually_notMem
        (fun T => (hZ_reg_meas T).nullMeasurable measurableSet_Ici)
        (hZ_zero_ae.mono fun ω hω => hω.mono fun T hT hle => by
          change ε ≤ ‖√(T : ℝ) • Z_reg T ω‖ at hle
          rw [hT, smul_zero, norm_zero] at hle; linarith)
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun T => ?_)
      (by simpa only [add_zero] using (hθ_cons r hr_pos).add hZ_reg_tend)
    have hsub : {ω | ε ≤ ‖√(T : ℝ) • Ψ_est T ω (θHat T ω)‖} ⊆
        {ω | r ≤ ‖θHat T ω - θ₀‖} ∪ {ω | ε ≤ ‖√(T : ℝ) • Z_reg T ω‖} := by
      intro ω hω
      by_cases hr_case : r ≤ ‖θHat T ω - θ₀‖
      · exact Or.inl hr_case
      · refine Or.inr ?_
        push Not at hr_case
        have hθ_ball : θHat T ω ∈ Metric.ball θ₀ δ :=
          hcball_ball (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hr_case.le))
        have hθ_val := (isValidConvTParam_iff ι (θHat T ω)).mp (hΘ_val _ (hball_Θ hθ_ball))
        have hZ_eq : Z_reg T ω = Ψ_est T ω (θHat T ω) := by
          dsimp only [Z_reg, Ψ_est, G]
          congr 2; refine Finset.sum_congr rfl fun t _ => ?_
          exact Set.indicator_of_mem (s := O) ⟨⟨hθ_val.1, hθ_val.2.2⟩, Set.mem_univ _⟩ _
        change ε ≤ ‖√(T : ℝ) • Z_reg T ω‖
        rwa [hZ_eq]
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
  -- Stochastic equicontinuity `hequicont` via MVT on convex closed ball `Metric.closedBall θ₀ r`.
  let eIdx := Fintype.equivFin (ConvTParamIdx ι × ConvTParamIdx ι)
  let finMatToCLM : (Fin (Fintype.card (ConvTParamIdx ι × ConvTParamIdx ι)) → ℝ) →ₗ[ℝ]
      (EucParam →L[ℝ] EucParam) :=
    { toFun := fun v => Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of fun a b => v (eIdx (a, b)))
      map_add' := fun v w => by
        have : Matrix.of (fun a b => (v + w) (eIdx (a, b))) =
            Matrix.of (fun a b => v (eIdx (a, b))) + Matrix.of (fun a b => w (eIdx (a, b))) := rfl
        rw [this, map_add]
      map_smul' := fun c v => by
        have : Matrix.of (fun a b => (c • v) (eIdx (a, b))) =
            c • Matrix.of (fun a b => v (eIdx (a, b))) := rfl
        rw [this, map_smul]; rfl }
  have hfinMat_cont :
      Continuous (fun v : Fin (Fintype.card (ConvTParamIdx ι × ConvTParamIdx ι)) → ℝ =>
        ‖finMatToCLM v‖) := continuous_norm.comp finMatToCLM.continuous_of_finiteDimensional
  have hequicont : ∀ ε : ℝ, 0 < ε → Tendsto (fun (T : ℕ) => P.real
      {ω | ε * ((√(T : ℝ))⁻¹ + ‖θHat T ω - θ₀‖) ≤
        ‖(Ψ_est T ω (θHat T ω) - Ψ (θHat T ω)) - (Ψ_est T ω θ₀ - Ψ θ₀)‖}) atTop (𝓝 0) := by
    intro ε hε
    obtain ⟨D_B, hD_sub, hD_count, hD_dense⟩ :=
      (isCompact_closedBall θ₀ r).isSeparable.exists_countable_dense_subset
    have : Countable D_B := hD_count.to_subtype
    let U_bad : ℕ → Set Ω := fun T =>
      ⋃ θ : D_B, {ω | ε / 2 < ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (D_mat T ω θ.1)‖}
    have hU_meas (T : ℕ) : MeasurableSet (U_bad T) := by
      refine MeasurableSet.iUnion fun θ => ?_
      have hD_fin_m : Measurable
          (fun ω => fun i : Fin (Fintype.card (ConvTParamIdx ι × ConvTParamIdx ι)) =>
            D_mat T ω θ.1 (eIdx.symm i).1 (eIdx.symm i).2) := by
        refine Measurable.of_eval fun i => ?_
        have hentry (t : ℕ) :
            Measurable (fun ω => hessThetaMatrix ι θ.1 (Y t ω) (eIdx.symm i).1 (eIdx.symm i).2) :=
          (measurable_pi_apply (eIdx.symm i).2).comp ((measurable_pi_apply (eIdx.symm i).1).comp
            ((hhess_meas θ.1 (hcball_Θ (hD_sub θ.2))).comp (hY_meas t)))
        have hsum_e : Measurable (fun ω => ∑ t ∈ Finset.range T,
            hessThetaMatrix ι θ.1 (Y t ω) (eIdx.symm i).1 (eIdx.symm i).2) :=
          Finset.measurable_sum _ fun t _ => hentry t
        have heq : (fun ω => D_mat T ω θ.1 (eIdx.symm i).1 (eIdx.symm i).2) = fun ω =>
            -((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
              hessThetaMatrix ι θ.1 (Y t ω) (eIdx.symm i).1 (eIdx.symm i).2) +
              (∫ y, hessThetaMatrix ι θ.1 y ∂P₀) (eIdx.symm i).1 (eIdx.symm i).2 :=
          funext fun ω => by
            simp only [D_mat, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
              Matrix.sum_apply, smul_eq_mul]
        rw [heq]
        exact ((measurable_const.mul hsum_e).neg).add measurable_const
      have hD_eq : (fun ω => ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (D_mat T ω θ.1)‖) =
          fun ω => ‖finMatToCLM (fun i =>
            D_mat T ω θ.1 (eIdx.symm i).1 (eIdx.symm i).2)‖ := funext fun ω => by
        dsimp only [finMatToCLM, LinearMap.coe_mk, AddHom.coe_mk]
        congr 2; ext a b
        simp [eIdx.symm_apply_apply]
      have hD_m : Measurable (fun ω => ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (D_mat T ω θ.1)‖) := by
        rw [hD_eq]; exact hfinMat_cont.measurable.comp hD_fin_m
      exact measurableSet_Ioi.preimage hD_m
    have hU_tend : Tendsto (fun T => P.real (U_bad T)) atTop (𝓝 0) :=
      tendsto_measureReal_of_ae_eventually_notMem (fun T => (hU_meas T).nullMeasurableSet) <|
        hD_unif.mono fun ω hω => (hω (ε / 2) (half_pos hε)).mono fun T hT hmem => by
          rcases Set.mem_iUnion.mp hmem with ⟨θ, hθ_bad⟩
          exact not_lt_of_ge (hT θ.1 (hcball_Θ (hD_sub θ.2))) hθ_bad
    have hD_cont_θ (T : ℕ) (ω : Ω) :
        ContinuousOn (fun θ => ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (D_mat T ω θ)‖)
          (Metric.closedBall θ₀ r) := by
      have hsum_c : ContinuousOn
          (fun θ => ∑ t ∈ Finset.range T, hessThetaMatrix ι θ (Y t ω))
          (Metric.closedBall θ₀ r) :=
        contOn_sum' _ fun t _ => (continuousOn_hessThetaMatrix ι (Y t ω)).mono fun θ hθ =>
          ⟨((isValidConvTParam_iff ι θ).mp (hΘ_val θ (hcball_Θ hθ))).1,
            ((isValidConvTParam_iff ι θ).mp (hΘ_val θ (hcball_Θ hθ))).2.2⟩
      have hint_c : ContinuousOn (fun θ => ∫ y, hessThetaMatrix ι θ y ∂P₀)
          (Metric.closedBall θ₀ r) := by
        refine continuousOn_pi.mpr fun a => continuousOn_pi.mpr fun b => ?_
        have h_eq (θ : EucParam) (hθ : θ ∈ Metric.closedBall θ₀ r) :
            (∫ y, hessThetaMatrix ι θ y ∂P₀) a b = ∫ ω', hessThetaMatrix ι θ (Y 0 ω') a b ∂P := by
          have hentry_m : Measurable (fun y : EucΞ => hessThetaMatrix ι θ y a b) :=
            (measurable_pi_apply b).comp ((measurable_pi_apply a).comp
              (hhess_meas θ (hcball_Θ hθ)))
          rw [integral_matrix_apply (hhess_int θ (hcball_Θ hθ)), ← (hY_law 0).map_eq,
            integral_map (hY_meas 0).aemeasurable hentry_m.aestronglyMeasurable]
        exact ((continuousOn_integral_of_continuous_dominated (hY_meas 0)
          (fun θ hθ => (measurable_pi_apply b).comp ((measurable_pi_apply a).comp
            (hhess_meas θ (hcball_Θ hθ))))
          (fun y => (hH_entry_cont a b y).mono hcball_Θ)
          hg_intP (fun y θ hθ => hg_dom y θ (hcball_Θ hθ) a b)).congr
          fun θ hθ => h_eq θ hθ)
      exact continuous_norm.comp_continuousOn
        (hclm_cont.comp_continuousOn ((hsum_c.const_smul (T : ℝ)⁻¹).neg.add hint_c))
    refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
      (eventually_ge_atTop 1 |>.mono fun T hT => ?_)
      (by simpa only [add_zero] using (hθ_cons r hr_pos).add hU_tend)
    have hsub : {ω | ε * ((√(T : ℝ))⁻¹ + ‖θHat T ω - θ₀‖) ≤
          ‖(Ψ_est T ω (θHat T ω) - Ψ (θHat T ω)) - (Ψ_est T ω θ₀ - Ψ θ₀)‖} ⊆
        {ω | r ≤ ‖θHat T ω - θ₀‖} ∪ U_bad T := by
      intro ω hω
      by_cases hr_case : r ≤ ‖θHat T ω - θ₀‖
      · exact Or.inl hr_case
      · by_cases hu_case : ω ∈ U_bad T
        · exact Or.inr hu_case
        · exfalso
          push Not at hr_case
          have hθ_cball : θHat T ω ∈ Metric.closedBall θ₀ r :=
            Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hr_case.le)
          have hD_le_all : ∀ θ ∈ Metric.closedBall θ₀ r,
              ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (D_mat T ω θ)‖ ≤ ε / 2 := by
            intro θ hθ
            have hD_le : ∀ θ' ∈ D_B, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (D_mat T ω θ')‖ ≤ ε / 2 := by
              intro θ' hθ'
              by_contra! hgt
              exact hu_case (Set.mem_iUnion.mpr ⟨⟨θ', hθ'⟩, hgt⟩)
            have hcl : θ ∈ closure D_B := hD_dense hθ
            exact le_of_forall_pos_le_add fun η hη => by
              obtain ⟨ρ, hρ, hρ_cont⟩ := Metric.continuousWithinAt_iff.mp (hD_cont_θ T ω θ hθ) η hη
              obtain ⟨θ', hθ'D, hθ'dist⟩ := Metric.mem_closure_iff.mp hcl ρ hρ
              have hclose := hρ_cont (hD_sub hθ'D) (by rwa [dist_comm])
              rw [Real.dist_eq] at hclose
              linarith [(abs_lt.mp hclose).1, hD_le θ' hθ'D]
          have hfd_R (θ : EucParam) (hθ : θ ∈ Metric.closedBall θ₀ r) :
              HasFDerivAt (fun θ' => Ψ_est T ω θ' - Ψ θ')
                (Matrix.toEuclideanCLM (𝕜 := ℝ) (D_mat T ω θ)) θ := by
            have hθ_val := (isValidConvTParam_iff ι θ).mp (hΘ_val θ (hcball_Θ hθ))
            have hfd_est : HasFDerivAt (Ψ_est T ω)
                (-((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T,
                  Matrix.toEuclideanCLM (𝕜 := ℝ) (hessThetaMatrix ι θ (Y t ω)))) θ :=
              ((HasFDerivAt.fun_sum fun t _ =>
                hasFDerivAt_scoreTheta ι hθ_val.1 hθ_val.2.2 (Y t ω)).const_smul (T : ℝ)⁻¹).neg
            have hfd_sub := hfd_est.sub (hΨ_fderiv_ball θ (hcball_ball hθ))
            refine hfd_sub.congr_fderiv ?_
            dsimp only [D_mat]
            rw [map_add, map_neg, map_smul, map_sum, sub_neg_eq_add]
          have hmvt := (convex_closedBall θ₀ r).norm_image_sub_le_of_norm_hasFDerivWithin_le
            (fun θ hθ => (hfd_R θ hθ).hasFDerivWithinAt) hD_le_all
            (Metric.mem_closedBall_self hr_pos.le) hθ_cball
          have hinv_pos : (0 : ℝ) < (√(T : ℝ))⁻¹ :=
            inv_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero (by omega)))
          have hlt : (ε / 2) * ‖θHat T ω - θ₀‖ < ε * ((√(T : ℝ))⁻¹ + ‖θHat T ω - θ₀‖) := by
            nlinarith [norm_nonneg (θHat T ω - θ₀)]
          exact not_lt_of_ge hω (hmvt.trans_lt hlt)
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
  -- Step 7: Multivariate CLT for `√T • Ψ_est T ω θ₀` via `MultivariateDelta`.
  let X : ℕ → Ω → EucParam := fun t ω => -scoreTheta ι θ₀ (Y t ω)
  have hsc_cont : Continuous (scoreTheta ι θ₀) :=
    (continuousOn_scoreTheta_prod ι).comp_continuous
      (continuous_const.prodMk continuous_id) fun y => ⟨⟨hv₀.1, hv₀.2.2⟩, Set.mem_univ y⟩
  have hsc0_cont : Continuous (fun y : EucΞ => -scoreTheta ι θ₀ y) := hsc_cont.neg
  have hsc_neg_Lp : MemLp (fun y : EucΞ => -scoreTheta ι θ₀ y) 2 P₀ :=
    (memLp_scoreTheta_two ι hv₀.1 hν_gt_two).neg
  have hX_indep : iIndepFun X P := hY_indep.comp (fun _ y => -scoreTheta ι θ₀ y)
    (fun _ => hsc0_cont.measurable)
  have hX_ident (t : ℕ) : IdentDistrib (X t) (X 0) P P :=
    (hY_ident t).comp hsc0_cont.measurable
  have hX_Lp : MemLp (X 0) 2 P := by
    change MemLp ((fun y => -scoreTheta ι θ₀ y) ∘ Y 0) 2 P
    rw [← memLp_map_measure_iff
      (by rw [(hY_law 0).map_eq]; exact hsc_neg_Lp.aestronglyMeasurable)
      (hY_meas 0).aemeasurable, (hY_law 0).map_eq]
    exact hsc_neg_Lp
  have hX_mean : ∫ ω', X 0 ω' ∂P = 0 := by
    change ∫ ω', (fun y => -scoreTheta ι θ₀ y) (Y 0 ω') ∂P = 0
    rw [← integral_map (hY_meas 0).aemeasurable hsc0_cont.aestronglyMeasurable, (hY_law 0).map_eq,
      integral_neg, integral_scoreTheta_eq_zero ι hv₀.1 hν₀_1, neg_zero]
  have hX_cov : TauCeti.covMatrix (P.map (X 0)) = fisherThetaMatrix ι θ₀ := by
    have hmap_neg : P.map (X 0) = P₀.map (fun y => -scoreTheta ι θ₀ y) := by
      rw [show X 0 = (fun y => -scoreTheta ι θ₀ y) ∘ Y 0 from rfl,
        ← Measure.map_map hsc0_cont.measurable (hY_meas 0), (hY_law 0).map_eq]
    rw [hmap_neg, ← covMatrix_map_scoreTheta_eq_fisherThetaMatrix ι hv₀.1 hν_gt_two]
    ext a b
    rw [covMatrix_map_apply hsc_neg_Lp,
      covMatrix_map_apply (memLp_scoreTheta_two ι hv₀.1 hν_gt_two)]
    simp only [PiLp.neg_apply]
    change cov[-(fun y => (scoreTheta ι θ₀ y).ofLp a),
      -(fun y => (scoreTheta ι θ₀ y).ofLp b); P₀] =
      cov[fun y => (scoreTheta ι θ₀ y).ofLp a, fun y => (scoreTheta ι θ₀ y).ofLp b; P₀]
    rw [covariance_neg_left, covariance_neg_right, neg_neg]
  have hZ_law : HasLaw (id : EucParam → EucParam)
      (multivariateGaussian 0 (fisherThetaMatrix ι θ₀))
      (multivariateGaussian 0 (fisherThetaMatrix ι θ₀)) := HasLaw.id
  have hclt_raw := tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
    hX_indep hX_ident hX_Lp (hX_cov.symm ▸ hZ_law)
  have hclt_gauss : TendstoInDistribution
      (fun (n : ℕ) ω =>
        (√(n : ℝ))⁻¹ • (∑ k ∈ Finset.range n, X k ω - (n : ℝ) • ∫ ω', X 0 ω' ∂P))
      atTop (id : EucParam → EucParam) (fun _ => P)
      (multivariateGaussian 0 (fisherThetaMatrix ι θ₀)) := by
    simpa only [hX_cov] using hclt_raw
  have hCLT : TendstoInDistribution (fun (T : ℕ) ω => √(T : ℝ) • Ψ_est T ω θ₀) atTop
      (id : EucParam → EucParam) (fun _ => P)
      (multivariateGaussian 0 (fisherThetaMatrix ι θ₀)) := by
    have hmeas_lhs (T : ℕ) : AEMeasurable (fun ω => √(T : ℝ) • Ψ_est T ω θ₀) P := by
      have hsum_m : Measurable (fun ω => ∑ t ∈ Finset.range T, scoreTheta ι θ₀ (Y t ω)) :=
        Finset.measurable_sum _ fun t _ => hsc_cont.measurable.comp (hY_meas t)
      exact ((measurable_const_smul _).comp
        (((measurable_const_smul _).comp hsum_m).neg)).aemeasurable
    refine ⟨hmeas_lhs, hZ_law.aemeasurable, hclt_gauss.tendsto.congr' ?_⟩
    filter_upwards [eventually_ge_atTop 1] with T hT
    refine ProbabilityMeasure.toMeasure_injective (congrArg (P.map ·) (funext fun ω => ?_))
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
    have hsqrt_ne : √(T : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hT_pos).ne'
    have hsq : √(T : ℝ) * √(T : ℝ) = (T : ℝ) := Real.mul_self_sqrt hT_pos.le
    have hscal : (√(T : ℝ))⁻¹ = √(T : ℝ) * (T : ℝ)⁻¹ := by
      calc (√(T : ℝ))⁻¹ = √(T : ℝ) * (√(T : ℝ) * √(T : ℝ))⁻¹ := by field_simp [hsqrt_ne]
        _ = √(T : ℝ) * (T : ℝ)⁻¹ := by rw [hsq]
    simp only [hX_mean, smul_zero, sub_zero, X, Ψ_est, Finset.sum_neg_distrib, smul_neg,
      smul_smul, hscal]
  -- Step 8: Conclude by Bartlett information-equality asymptotic normality!
  exact tendstoInDistribution_information_equality_multivariateGaussian
    hV hr_tend hΨ0 hΨ_deriv hθHat_meas hθ_cons hZ_approx hequicont hCLT hZ_law hW

/-! ### 7. Joint Non-Vacuity Witness (`Convolt.tex` Sec. 3.4 Trivariate Model) -/

/-- Joint non-vacuity witness for `mle_strong_consistency` and `mle_asymptotic_normality`:
the paper's trivariate `K = 2` convolution-$t$ architecture (`n₁ = 1`, `n₂ = 2`) with `μ₀ = 0`,
`Ξ₀ = I₃`, `ν₀ = (4, 8)` (`Convolt.tex` Sec. 3.4, line 1180) and a compact closed ball
`Θ = Metric.closedBall θ₀ r` (`r > 0`) simultaneously satisfies `SatisfiesCompactAssumption`,
`IsClusterOrderIdentified`, `θ₀ ∈ interior Θ`, `∀ k, 2 < paramNu ι θ₀ k`, and
`(fisherThetaMatrix ι θ₀).PosDef`. -/
theorem exists_mle_asymptotics_witness :
    let ι : Fin 2 → Type := fun k => Fin (k.1 + 1)
    ∃ (θ₀ : EuclideanSpace ℝ (ConvTParamIdx ι)) (r : ℝ),
      0 < r ∧
      SatisfiesCompactAssumption ι (Metric.closedBall θ₀ r) ∧
      IsClusterOrderIdentified ι (Metric.closedBall θ₀ r) ∧
      θ₀ ∈ interior (Metric.closedBall θ₀ r) ∧
      (∀ k, 2 < paramNu ι θ₀ k) ∧
      (fisherThetaMatrix ι θ₀).PosDef := by
  let ι : Fin 2 → Type := fun k => Fin (k.1 + 1)
  let ν₀ : Fin 2 → ℝ := ![4, 8]
  let θ₀ : EuclideanSpace ℝ (ConvTParamIdx ι) :=
    packConvTParam ι 0 (1 : Matrix ((k : Fin 2) × ι k) ((k : Fin 2) × ι k) ℝ) ν₀
  have hsub1 (k : Fin 2) :
      subBlock (1 : Matrix ((k : Fin 2) × ι k) ((k : Fin 2) × ι k) ℝ) k k = 1 := by
    ext i j; simp [subBlock_apply, Matrix.one_apply]
  have hΞ₀ : paramXi ι θ₀ = 1 :=
    paramXi_packConvTParam ι 0 (fun k => by rw [hsub1 k]; exact Matrix.isSymm_one) ν₀
  have hν₀ : paramNu ι θ₀ = ν₀ := paramNu_packConvTParam ι 0 _ ν₀
  have hν_gt2 : ∀ k : Fin 2, 2 < paramNu ι θ₀ k := fun k => by
    rw [hν₀]; fin_cases k <;> norm_num [ν₀]
  have hval₀ : IsValidConvTParam ι θ₀ := by
    rw [isValidConvTParam_iff, hΞ₀]
    exact ⟨by simp, fun k => by rw [hsub1 k]; exact Matrix.PosDef.one,
      fun k => by linarith [hν_gt2 k]⟩
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp (isOpen_isValidConvTParam ι) θ₀ hval₀
  let r : ℝ := δ / 2
  have hr_pos : 0 < r := half_pos hδ_pos
  have hcball : Metric.closedBall θ₀ r ⊆ {θ | IsValidConvTParam ι θ} :=
    (Metric.closedBall_subset_ball (half_lt_self hδ_pos)).trans hball
  refine ⟨θ₀, r, hr_pos,
    (satisfiesCompactAssumption_iff ι _).mpr ⟨isCompact_closedBall θ₀ r, fun θ hθ => hcball hθ⟩,
    isClusterOrderIdentified_of_card_injective ι _ (fun k₁ k₂ h => by
      dsimp only [ι] at h; simp only [Fintype.card_fin] at h; exact Fin.ext (by omega)),
    mem_interior.mpr ⟨Metric.ball θ₀ r, Metric.ball_subset_closedBall, Metric.isOpen_ball,
      Metric.mem_ball_self hr_pos⟩,
    hν_gt2, ?_⟩
  have hv := (isValidConvTParam_iff ι θ₀).mp hval₀
  exact posDef_fisherThetaMatrix ι hv.1 hv.2.1 hν_gt2

end MLEAsymptotics

end Papers.arxiv_2404_00864
