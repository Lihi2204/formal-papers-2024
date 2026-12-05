module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Medovikov, Valentyn Panchenko, Artem
   Prokhorov, "Efficient estimation of parameters in marginals in semiparametric multivariate
   models", arXiv:2401.17334 (v1), https://arxiv.org/abs/2401.17334. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import Papers.arxiv_2401_17334.RieszEfficiency

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Covariance
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Vector Efficient Influence Function, Asymptotic Linearity, and Theorem 1 (CAN)

Formalizes the efficient influence function, asymptotic linearity, consistency, and asymptotic
normality (`\label{th:CAN}`) of the semiparametric sieve MLE under Assumptions A1–A4 from Section
2.2 of Medovikov, Panchenko, and Prokhorov (`arXiv:2401.17334v1`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2401.17334».efficientInfluenceFun`,
  `Papers.«arxiv-2401.17334».memLp_efficientInfluenceFun`,
  `Papers.«arxiv-2401.17334».inner_efficientInfluenceFun_ae_eq`,
  `Papers.«arxiv-2401.17334».integral_efficientInfluenceFun_eq_zero`,
  `Papers.«arxiv-2401.17334».covMatrix_map_efficientInfluenceFun_eq_inv`: vector efficient influence
  function `ψ*(y) = (E S_β S_β')⁻¹ S_β(y)`, square-integrability, mean-zero property, Riesz
  pairing, and exact covariance matrix `(efficientFisherInfo)⁻¹`.
* `Papers.«arxiv-2401.17334».tendsto_measureReal_inner_smul_sub_ge`,
  `Papers.«arxiv-2401.17334».tendsto_measureReal_norm_smul_sub_eq_sum_efficientInfluenceFun`:
  scalar Cramér–Wold and vector asymptotic linearity in probability.
* `Papers.«arxiv-2401.17334».tendstoInDistribution_sqrt_mul_sub`,
  `Papers.«arxiv-2401.17334».tendstoInDistribution_sqrt_mul_linearParamFunctional_sub`,
  `Papers.«arxiv-2401.17334».tendsto_measureReal_norm_sub_ge_betaHat`: Theorem 1 (`\label{th:CAN}`)
  multivariate and linear-functional asymptotic normality and consistency in probability.

## Source correspondence

* `sieve_v2.tex` (`arXiv:2401.17334v1`, Section 2.2, lines 442–503, Theorem `\label{th:CAN}`):
  Riesz asymptotic linearity, Cramér–Wold multivariate central limit reduction, and `√N`-asymptotic
  normality `√N(βHat - β₀) ⇒ N(0, (E[S_β S_β'])⁻¹)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_17334

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology InnerProductSpace

/-! ### 1. Vector Efficient Influence Function and Marginal Fisher Covariance -/

section EfficientInfluenceFunction
variable {m p : ℕ}

private lemma coeFn_sum_smul_lp {𝒳 I : Type*} [MeasurableSpace 𝒳] {P₀ : Measure 𝒳} [Fintype I]
    (a : I → ℝ) (ψ : I → Lp ℝ 2 P₀) :
    ((∑ q : I, a q • ψ q : Lp ℝ 2 P₀) : 𝒳 → ℝ) =ᵐ[P₀] fun y ↦ ∑ q : I, a q * ψ q y := by
  classical
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => filter_upwards [Lp.coeFn_zero ℝ 2 P₀] with y hy; simpa using hy
  | insert q s hqs ih =>
    filter_upwards [Lp.coeFn_add (a q • ψ q) (∑ r ∈ s, a r • ψ r),
      Lp.coeFn_smul (a q) (ψ q), ih] with y ha hs hih
    simp_rw [Finset.sum_insert hqs]; rw [ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul, hih]

private lemma dotProduct_invInfo_eq_fisherNorm_sq
    {f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ} {β₀ : EuclideanSpace ℝ (Fin p)}
    {c₀ : (Fin m → ℝ) → ℝ}
    {hf_mem : ∀ q : Fin p, MemLp (componentScoreFun f β₀ c₀ q) 2 (jointMeasure f β₀ c₀)}
    (hA3 : AssumptionA3 f β₀ c₀ hf_mem) (lam : EuclideanSpace ℝ (Fin p)) :
    lam.ofLp ⬝ᵥ (efficientFisherInfo f β₀ c₀ hf_mem)⁻¹.mulVec lam.ofLp =
      fisherNorm f β₀ c₀ (rieszScoreRep f β₀ c₀ hf_mem lam) ^ 2 := by
  rw [fisherNorm_rieszScoreRep_sq hA3 lam, EuclideanSpace.inner_eq_star_dotProduct,
    Matrix.toLpLin_apply, dotProduct_comm]; rfl

section
variable (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ) (β₀ : EuclideanSpace ℝ (Fin p))
  (c₀ : (Fin m → ℝ) → ℝ)
  (hf_mem : ∀ q : Fin p, MemLp (componentScoreFun f β₀ c₀ q) 2 (jointMeasure f β₀ c₀))

/-- The vector efficient influence function `ψ*(y) = (E S_β S_β')⁻¹ S_β(y)`. -/
def efficientInfluenceFun (y : Fin m → ℝ) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun q : Fin p ↦ MeasureTheory.partitionedCanonicalGradient
    (jointMeasure f β₀ c₀) (copulaNuisanceSpace f β₀ c₀) (targetScoreLp f β₀ c₀ hf_mem) q y

/-- Definitional unfolding of `efficientInfluenceFun`. -/
theorem efficientInfluenceFun_def : efficientInfluenceFun f β₀ c₀ hf_mem = fun y ↦
    WithLp.toLp 2 fun q : Fin p ↦ MeasureTheory.partitionedCanonicalGradient
      (jointMeasure f β₀ c₀) (copulaNuisanceSpace f β₀ c₀) (targetScoreLp f β₀ c₀ hf_mem) q y :=
  (rfl)

/-- Coordinate evaluation of `efficientInfluenceFun`. -/
@[simp, grind =]
theorem efficientInfluenceFun_apply (y : Fin m → ℝ) (q : Fin p) :
    (efficientInfluenceFun f β₀ c₀ hf_mem y).ofLp q = MeasureTheory.partitionedCanonicalGradient
      (jointMeasure f β₀ c₀) (copulaNuisanceSpace f β₀ c₀) (targetScoreLp f β₀ c₀ hf_mem) q y :=
  (rfl)

private lemma efficientInfluenceFun_eq_sum (y : Fin m → ℝ) :
    efficientInfluenceFun f β₀ c₀ hf_mem y = ∑ q : Fin p,
      (MeasureTheory.partitionedCanonicalGradient (jointMeasure f β₀ c₀)
        (copulaNuisanceSpace f β₀ c₀) (targetScoreLp f β₀ c₀ hf_mem) q y) •
        EuclideanSpace.single q (1 : ℝ) := by ext q; simp [Finset.sum_apply, Pi.single_apply]

/-- Borel measurability of `efficientInfluenceFun`. -/
theorem measurable_efficientInfluenceFun : Measurable (efficientInfluenceFun f β₀ c₀ hf_mem) := by
  rw [funext (efficientInfluenceFun_eq_sum f β₀ c₀ hf_mem)]
  exact Finset.measurable_sum _ fun _ _ ↦ (Lp.stronglyMeasurable _).measurable.smul_const _

/-- Square-integrability of `efficientInfluenceFun` under `jointMeasure f β₀ c₀`. -/
theorem memLp_efficientInfluenceFun :
    MemLp (efficientInfluenceFun f β₀ c₀ hf_mem) 2 (jointMeasure f β₀ c₀) := by
  rw [funext (efficientInfluenceFun_eq_sum f β₀ c₀ hf_mem)]
  exact memLp_finsetSum _ fun q _ ↦
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single q (1 : ℝ))).comp_memLp'
      (Lp.memLp _)

/-- Almost-everywhere identification of `y ↦ ⟪lam, efficientInfluenceFun ... y⟫` with
`rieszScoreRep f β₀ c₀ hf_mem lam`. -/
theorem inner_efficientInfluenceFun_ae_eq (lam : EuclideanSpace ℝ (Fin p)) :
    (fun y ↦ ⟪lam, efficientInfluenceFun f β₀ c₀ hf_mem y⟫_ℝ) =ᵐ[jointMeasure f β₀ c₀]
      rieszScoreRep f β₀ c₀ hf_mem lam := by
  let ψ := MeasureTheory.partitionedCanonicalGradient (jointMeasure f β₀ c₀)
    (copulaNuisanceSpace f β₀ c₀) (targetScoreLp f β₀ c₀ hf_mem)
  have hsum : (rieszScoreRep f β₀ c₀ hf_mem lam : (Fin m → ℝ) → ℝ) =ᵐ[jointMeasure f β₀ c₀]
      fun y ↦ ∑ q : Fin p, lam.ofLp q * ψ q y :=
    rieszScoreRep_apply f β₀ c₀ hf_mem lam ▸ coeFn_sum_smul_lp (fun q ↦ lam.ofLp q) ψ
  filter_upwards [hsum] with y hy; rw [hy, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun q _ ↦ by
    rw [RCLike.inner_apply, conj_trivial, efficientInfluenceFun_apply, mul_comm]
end

/-- Under Assumptions A1–A2 (`m ≥ 1`), `efficientInfluenceFun` has mean zero under
`jointMeasure f β₀ c₀`. -/
theorem integral_efficientInfluenceFun_eq_zero [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ} {B : Set (EuclideanSpace ℝ (Fin p))}
    {Γ : Set ((Fin m → ℝ) → ℝ)} {r : ℝ} {β₀ : EuclideanSpace ℝ (Fin p)} {c₀ : (Fin m → ℝ) → ℝ}
    (hA1 : AssumptionA1 f B Γ β₀ c₀) (hA2 : AssumptionA2 f B r β₀ c₀)
    (hf_mem : ∀ q : Fin p, MemLp (componentScoreFun f β₀ c₀ q) 2 (jointMeasure f β₀ c₀)) :
    ∫ y, efficientInfluenceFun f β₀ c₀ hf_mem y ∂jointMeasure f β₀ c₀ = 0 := by
  obtain ⟨_, _, _, hf_marg, hc₀_cop, _⟩ := assumptionA1_iff.mp hA1
  have := isProbabilityMeasure_jointMeasure hf_marg hc₀_cop; let P₀ := jointMeasure f β₀ c₀; ext q
  have hsum : (MeasureTheory.partitionedCanonicalGradient P₀ (copulaNuisanceSpace f β₀ c₀)
        (targetScoreLp f β₀ c₀ hf_mem) q : (Fin m → ℝ) → ℝ) =ᵐ[P₀] fun y ↦
      ∑ j : Fin p, (efficientFisherInfo f β₀ c₀ hf_mem)⁻¹ q j *
        efficientScoreVec f β₀ c₀ hf_mem j y := by
    rw [MeasureTheory.partitionedCanonicalGradient_apply, ← efficientFisherInfo_def,
      ← efficientScoreVec_def]; exact coeFn_sum_smul_lp _ _
  have hproj := (EuclideanSpace.proj (𝕜 := ℝ) q).integral_comp_comm
    ((memLp_efficientInfluenceFun f β₀ c₀ hf_mem).integrable one_le_two)
  change ∫ y, (efficientInfluenceFun f β₀ c₀ hf_mem y).ofLp q ∂P₀ =
    (∫ y, efficientInfluenceFun f β₀ c₀ hf_mem y ∂P₀).ofLp q at hproj
  rw [← hproj, PiLp.zero_apply,
    integral_congr_ae (hsum.mono fun y hy ↦ by rw [efficientInfluenceFun_apply, hy]),
    integral_finsetSum _ fun j _ ↦ ((Lp.memLp _).integrable one_le_two).const_mul _]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [integral_const_mul, integral_efficientScoreVec_eq_zero hA1 hA2 hf_mem j, mul_zero]

private lemma covMatrix_efficientInfluenceFun_entry [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ} {B : Set (EuclideanSpace ℝ (Fin p))}
    {Γ : Set ((Fin m → ℝ) → ℝ)} {r : ℝ} {β₀ : EuclideanSpace ℝ (Fin p)} {c₀ : (Fin m → ℝ) → ℝ}
    (hA1 : AssumptionA1 f B Γ β₀ c₀) (hA2 : AssumptionA2 f B r β₀ c₀)
    (hf_mem : ∀ q : Fin p, MemLp (componentScoreFun f β₀ c₀ q) 2 (jointMeasure f β₀ c₀))
    (q s : Fin p) :
    TauCeti.covMatrix ((jointMeasure f β₀ c₀).map (efficientInfluenceFun f β₀ c₀ hf_mem)) q s =
      ∫ y, (efficientInfluenceFun f β₀ c₀ hf_mem y).ofLp q *
        (efficientInfluenceFun f β₀ c₀ hf_mem y).ofLp s ∂jointMeasure f β₀ c₀ := by
  obtain ⟨_, _, _, hf_marg, hc₀_cop, _⟩ := assumptionA1_iff.mp hA1
  have := isProbabilityMeasure_jointMeasure hf_marg hc₀_cop
  let P₀ := jointMeasure f β₀ c₀; let eif := efficientInfluenceFun f β₀ c₀ hf_mem
  have heif_mem := memLp_efficientInfluenceFun f β₀ c₀ hf_mem
  have hmean0 : ∀ k : Fin p, ∫ y, (eif y).ofLp k ∂P₀ = 0 := fun k ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm
      (heif_mem.integrable one_le_two)).trans (congrArg (fun v ↦ v.ofLp k)
        (integral_efficientInfluenceFun_eq_zero hA1 hA2 hf_mem))
  have hq : MemLp (fun y ↦ (eif y).ofLp q) 2 P₀ :=
    (EuclideanSpace.proj (𝕜 := ℝ) q).comp_memLp' heif_mem
  have hs : MemLp (fun y ↦ (eif y).ofLp s) 2 P₀ :=
    (EuclideanSpace.proj (𝕜 := ℝ) s).comp_memLp' heif_mem
  rw [covMatrix_map_apply heif_mem q s, covariance_eq_sub hq hs, hmean0 q, hmean0 s, mul_zero,
    sub_zero]; rfl

/-- Under Assumptions A1–A3 (`m ≥ 1`), the covariance matrix of `efficientInfluenceFun` under
`jointMeasure f β₀ c₀` equals `(efficientFisherInfo f β₀ c₀ hf_mem)⁻¹`. -/
theorem covMatrix_map_efficientInfluenceFun_eq_inv [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ} {B : Set (EuclideanSpace ℝ (Fin p))}
    {Γ : Set ((Fin m → ℝ) → ℝ)} {r : ℝ} {β₀ : EuclideanSpace ℝ (Fin p)} {c₀ : (Fin m → ℝ) → ℝ}
    (hA1 : AssumptionA1 f B Γ β₀ c₀) (hA2 : AssumptionA2 f B r β₀ c₀)
    {hf_mem : ∀ q : Fin p, MemLp (componentScoreFun f β₀ c₀ q) 2 (jointMeasure f β₀ c₀)}
    (hA3 : AssumptionA3 f β₀ c₀ hf_mem) :
    TauCeti.covMatrix ((jointMeasure f β₀ c₀).map (efficientInfluenceFun f β₀ c₀ hf_mem)) =
      (efficientFisherInfo f β₀ c₀ hf_mem)⁻¹ := by
  let P₀ := jointMeasure f β₀ c₀
  let ψ := MeasureTheory.partitionedCanonicalGradient P₀ (copulaNuisanceSpace f β₀ c₀)
    (targetScoreLp f β₀ c₀ hf_mem)
  have hpos : (MeasureTheory.efficientInfoMatrix P₀ (copulaNuisanceSpace f β₀ c₀)
      (targetScoreLp f β₀ c₀ hf_mem)).PosDef := by
    rw [← efficientFisherInfo_def]; exact assumptionA3_iff_efficientFisherInfo_posDef.mp hA3
  ext q s; rw [covMatrix_efficientInfluenceFun_entry hA1 hA2 hf_mem q s]
  have hinner : ∫ y, (efficientInfluenceFun f β₀ c₀ hf_mem y).ofLp q *
      (efficientInfluenceFun f β₀ c₀ hf_mem y).ofLp s ∂P₀ = ⟪ψ q, ψ s⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    change (MeasureTheory.partitionedCanonicalGradient P₀ (copulaNuisanceSpace f β₀ c₀)
        (targetScoreLp f β₀ c₀ hf_mem) q y) *
      (MeasureTheory.partitionedCanonicalGradient P₀ (copulaNuisanceSpace f β₀ c₀)
        (targetScoreLp f β₀ c₀ hf_mem) s y) = (ψ s y) * (ψ q y)
    rw [mul_comm]
  rw [hinner, ← MeasureTheory.l2CovMatrix_apply P₀ ψ q s,
    MeasureTheory.l2CovMatrix_partitionedCanonicalGradient hpos, ← efficientFisherInfo_def]

end EfficientInfluenceFunction

/-! ### 2. Asymptotic Linearity, CAN (`\label{th:CAN}`), and Consistency -/

section AsymptoticNormality
variable {m p : ℕ}

/-- Under Assumptions A1 and A4, `P N` is a probability measure for every sample size `N ≥ 1`. -/
theorem isProbabilityMeasure_of_assumptionA4 {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ} {B : Set (EuclideanSpace ℝ (Fin p))}
    {Γ : Set ((Fin m → ℝ) → ℝ)} {β₀ : EuclideanSpace ℝ (Fin p)} {c₀ : (Fin m → ℝ) → ℝ}
    {hf_mem : ∀ q : Fin p, MemLp (componentScoreFun f β₀ c₀ q) 2 (jointMeasure f β₀ c₀)}
    {P : ∀ N, Measure (Ω N)} {Y : ∀ N, Fin N → Ω N → Fin m → ℝ}
    {βHat : ∀ N, Ω N → EuclideanSpace ℝ (Fin p)}
    {cHat : ∀ N, Ω N → (Fin m → ℝ) → ℝ} {δ : ℕ → ℝ}
    (hA1 : AssumptionA1 f B Γ β₀ c₀) (hA4 : AssumptionA4 f β₀ c₀ hf_mem P Y βHat cHat δ)
    {N : ℕ} (hN : 1 ≤ N) : IsProbabilityMeasure (P N) := by
  obtain ⟨_, _, _, hf_marg, hc₀_cop, _⟩ := assumptionA1_iff.mp hA1
  have := isProbabilityMeasure_jointMeasure hf_marg hc₀_cop
  exact ((assumptionA4_iff.mp hA4).2.1 N ⟨0, hN⟩).isProbabilityMeasure

/-- Under Assumptions A1–A2 (`m ≥ 1`), every element of `fisherTangentSpace` has mean zero under
`jointMeasure f β₀ c₀`. -/
theorem fisherTangentSpace_le_zeroMeanL2 [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ} {B : Set (EuclideanSpace ℝ (Fin p))}
    {Γ : Set ((Fin m → ℝ) → ℝ)} {r : ℝ} {β₀ : EuclideanSpace ℝ (Fin p)} {c₀ : (Fin m → ℝ) → ℝ}
    (hA1 : AssumptionA1 f B Γ β₀ c₀) (hA2 : AssumptionA2 f B r β₀ c₀)
    (hf_mem : ∀ q : Fin p, MemLp (componentScoreFun f β₀ c₀ q) 2 (jointMeasure f β₀ c₀))
    [IsFiniteMeasure (jointMeasure f β₀ c₀)] :
    fisherTangentSpace f β₀ c₀ hf_mem ≤ MeasureTheory.zeroMeanL2 (jointMeasure f β₀ c₀) := by
  obtain ⟨_, _, _, hf_marg, hc₀_cop, _⟩ := assumptionA1_iff.mp hA1
  obtain ⟨_, hc₀_hold, _⟩ := assumptionA2_iff.mp hA2; rw [fisherTangentSpace_def]
  exact Submodule.topologicalClosure_minimal _
    (sup_le (Submodule.span_le.mpr fun _ ⟨q, hq⟩ ↦ hq ▸ targetScoreLp_mem_zeroMeanL2 hA1 hA2
      hf_mem q) (copulaNuisanceSpace_le_zeroMeanL2 hf_marg hc₀_cop hc₀_hold.ae_pos))
    (MeasureTheory.isClosed_zeroMeanL2 (jointMeasure f β₀ c₀))

private lemma tendsto_prob_sum_diffScore_ge_aux {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {𝒳 : Type*} [MeasurableSpace 𝒳] {P₀ : Measure 𝒳}
    [IsProbabilityMeasure P₀] {Y : ∀ N, Fin N → Ω N → 𝒳}
    (hindep : ∀ N, iIndepFun (Y N) (P N)) (hlaw : ∀ N (i : Fin N), HasLaw (Y N i) P₀ (P N))
    (g : ℕ → Lp ℝ 2 P₀) (hg0 : ∀ N, g N ∈ MeasureTheory.zeroMeanL2 P₀) {N : ℕ} (hN1 : 1 ≤ N) :
    ∫ ω, ((√(N : ℝ))⁻¹ * ∑ i : Fin N, (g N : 𝒳 → ℝ) (Y N i ω)) ^ 2 ∂(P N) = ‖g N‖ ^ 2 ∧
      MemLp (fun ω ↦ (√(N : ℝ))⁻¹ * ∑ i : Fin N, (g N : 𝒳 → ℝ) (Y N i ω)) 2 (P N) := by
  have := (hlaw N ⟨0, hN1⟩).isProbabilityMeasure; let gN : 𝒳 → ℝ := g N
  have hgN := (Lp.stronglyMeasurable (g N)).measurable
  let X : Fin N → Ω N → ℝ := fun i ω ↦ gN (Y N i ω)
  have hX_mem : ∀ i : Fin N, MemLp (X i) 2 (P N) := fun i ↦
    (memLp_map_measure_iff hgN.aestronglyMeasurable (hlaw N i).aemeasurable).mp
      ((hlaw N i).map_eq.symm ▸ Lp.memLp (g N))
  have hX_m0 : ∀ i : Fin N, ∫ ω, X i ω ∂(P N) = 0 := fun i ↦ by
    rw [show X i = gN ∘ Y N i from rfl, (hlaw N i).integral_comp hgN.aestronglyMeasurable]
    exact MeasureTheory.mem_zeroMeanL2_iff.mp (hg0 N)
  have hX_sq : ∀ i : Fin N, ∫ ω, X i ω ^ 2 ∂(P N) = ‖g N‖ ^ 2 := fun i ↦ by
    rw [show (fun ω ↦ X i ω ^ 2) = (fun y ↦ gN y ^ 2) ∘ Y N i from rfl,
      (hlaw N i).integral_comp (hgN.pow_const 2).aestronglyMeasurable,
      ← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by
      dsimp only [gN]; rw [RCLike.inner_apply, conj_trivial, sq])
  have hint : ∀ i j : Fin N, Integrable (fun ω ↦ X i ω * X j ω) (P N) := fun i j ↦
    (hX_mem i).integrable_mul (hX_mem j)
  have hX_ind : iIndepFun X (P N) := (hindep N).comp (fun _ ↦ gN) (fun _ ↦ hgN)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hdiag : ∀ i : Fin N, ∫ ω, ∑ j : Fin N, X i ω * X j ω ∂(P N) = ‖g N‖ ^ 2 := fun i ↦ by
    rw [integral_finsetSum _ fun j _ ↦ hint i j, Finset.sum_eq_single i]
    · simpa only [sq] using hX_sq i
    · intro j _ hij; simpa [hX_m0 i, hX_m0 j] using
        (hX_ind.indepFun hij.symm).integral_mul_eq_mul_integral
          (hX_mem i).aestronglyMeasurable (hX_mem j).aestronglyMeasurable
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  refine ⟨?_, ?_⟩
  · have hS_exp : (fun ω ↦ ((√(N : ℝ))⁻¹ * ∑ i : Fin N, gN (Y N i ω)) ^ 2) = fun ω ↦
        (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, X i ω * X j ω := funext fun ω ↦ by
      rw [mul_pow, inv_pow, Real.sq_sqrt hN_pos.le, sq, Finset.sum_mul]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
    rw [hS_exp, integral_const_mul,
      integral_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun _ _ ↦ hint _ _]
    simp_rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
  · exact (memLp_finsetSum Finset.univ fun i _ ↦ hX_mem i).const_smul (√(N : ℝ))⁻¹

private lemma tendsto_prob_sum_diffScore_ge {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {𝒳 : Type*} [MeasurableSpace 𝒳] {P₀ : Measure 𝒳}
    [IsProbabilityMeasure P₀] {Y : ∀ N, Fin N → Ω N → 𝒳}
    (hindep : ∀ N, iIndepFun (Y N) (P N)) (hlaw : ∀ N (i : Fin N), HasLaw (Y N i) P₀ (P N))
    {diffFun : ℕ → 𝒳 → ℝ} {g : ℕ → Lp ℝ 2 P₀} (hg0 : ∀ N, g N ∈ MeasureTheory.zeroMeanL2 P₀)
    (hdiff : ∀ N, diffFun N =ᵐ[P₀] (g N : 𝒳 → ℝ))
    (hg_norm : Tendsto (fun N : ℕ ↦ ‖g N‖) atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun N : ℕ ↦
      (P N).real {ω | η ≤ |(√(N : ℝ))⁻¹ * ∑ i : Fin N, diffFun N (Y N i ω)|}) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (hg_norm.pow 2).div_const (η ^ 2)) (.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN1
  have := (hlaw N ⟨0, hN1⟩).isProbabilityMeasure
  obtain ⟨hS_var, hS_mem⟩ := tendsto_prob_sum_diffScore_ge_aux hindep hlaw g hg0 hN1
  let S : Ω N → ℝ := fun ω ↦ (√(N : ℝ))⁻¹ * ∑ i : Fin N, (g N : 𝒳 → ℝ) (Y N i ω)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω ↦ sq_nonneg (S ω))
    hS_mem.integrable_sq (η ^ 2)
  have hcomp : ∀ i : Fin N, (fun ω ↦ diffFun N (Y N i ω)) =ᵐ[P N] fun ω ↦ (g N : 𝒳 → ℝ)
      (Y N i ω) := fun i ↦ by
    obtain ⟨s, hs_sub, hs_meas, hs_zero⟩ :=
      exists_measurable_superset_of_null (ae_iff.mp (hdiff N))
    rw [← (hlaw N i).map_eq,
      Measure.map_apply_of_aemeasurable (hlaw N i).aemeasurable hs_meas] at hs_zero
    exact ae_iff.mpr (measure_mono_null (fun _ h ↦ hs_sub h) hs_zero)
  have hae : (fun ω ↦ (√(N : ℝ))⁻¹ * ∑ i : Fin N, diffFun N (Y N i ω)) =ᵐ[P N] S := by
    filter_upwards [ae_all_iff.mpr hcomp] with ω hω
    change (√(N : ℝ))⁻¹ * ∑ i : Fin N, diffFun N (Y N i ω) =
      (√(N : ℝ))⁻¹ * ∑ i : Fin N, (g N : 𝒳 → ℝ) (Y N i ω)
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ hω i
  have hset : (P N).real {ω | η ≤ |(√(N : ℝ))⁻¹ * ∑ i : Fin N, diffFun N (Y N i ω)|} =
      (P N).real {ω | η ^ 2 ≤ S ω ^ 2} := measureReal_congr <| hae.mono fun ω hω ↦ by
    dsimp only at hω
    simp only [Set.mem_ofPred_eq, hω]
    exact ⟨fun h ↦ sq_le_sq.mpr (by simpa [abs_of_pos hη] using h),
      fun h ↦ by have h' := sq_le_sq.mp h; rwa [abs_of_pos hη] at h'⟩
  rw [hset]; exact (le_div_iff₀ (sq_pos_of_pos hη)).mpr (by linarith [hS_var ▸ hmarkov])

private lemma tendsto_prob_mul_norm_ge {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} (hP : ∀ᶠ N in atTop, IsProbabilityMeasure (P N))
    {θNorm : ∀ N, Ω N → ℝ} {a δ : ℕ → ℝ} (ha_nn : ∀ N, 0 ≤ a N)
    (ha_lim : Tendsto (fun N ↦ a N * δ N) atTop (𝓝 0))
    (hOp : ∀ ε > (0 : ℝ), ∃ M > (0 : ℝ), ∀ᶠ N in atTop,
      (P N).real {ω | M * δ N ≤ θNorm N ω} < ε) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun N : ℕ ↦ (P N).real {ω | η ≤ a N * θNorm N ω}) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε; obtain ⟨M, _, hM_ev⟩ := hOp ε hε
  filter_upwards [hP, hM_ev, (by simpa using ha_lim.const_mul M :
      Tendsto (fun N ↦ M * (a N * δ N)) atTop (𝓝 0)).eventually (gt_mem_nhds hη)]
    with N _ hMN hlt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hsub : {ω : Ω N | η ≤ a N * θNorm N ω} ⊆ {ω : Ω N | M * δ N ≤ θNorm N ω} := by
    intro ω hω; by_contra hnot
    linarith [mul_le_mul_of_nonneg_left (not_le.mp hnot).le (ha_nn N),
      show η ≤ a N * θNorm N ω from hω, show M * (a N * δ N) = a N * (M * δ N) by ring]
  exact (measureReal_mono hsub).trans_lt hMN

private lemma tendsto_measureReal_add_five {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} (hP : ∀ᶠ N in atTop, IsProbabilityMeasure (P N))
    {f g₁ g₂ g₃ g₄ g₅ : ∀ N, Ω N → ℝ} {d : ℕ → ℝ} {η : ℝ} (hη : 0 < η)
    (hd : Tendsto d atTop (𝓝 0))
    (hle : ∀ᶠ N in atTop, ∀ ω, |f N ω| ≤ g₁ N ω + g₂ N ω + g₃ N ω + d N + g₄ N ω + g₅ N ω)
    (h1 : Tendsto (fun N ↦ (P N).real {ω | η / 6 ≤ g₁ N ω}) atTop (𝓝 0))
    (h2 : Tendsto (fun N ↦ (P N).real {ω | η / 6 ≤ g₂ N ω}) atTop (𝓝 0))
    (h3 : Tendsto (fun N ↦ (P N).real {ω | η / 6 ≤ g₃ N ω}) atTop (𝓝 0))
    (h4 : Tendsto (fun N ↦ (P N).real {ω | η / 6 ≤ g₄ N ω}) atTop (𝓝 0))
    (h5 : Tendsto (fun N ↦ (P N).real {ω | η / 6 ≤ g₅ N ω}) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ (P N).real {ω | η ≤ |f N ω|}) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (((h1.add h2).add h3).add h4).add h5)
    (.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hP, hle, hd.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < η / 6))]
    with N _ hNle hdN
  let S : Fin 5 → Set (Ω N) := ![{ω | η / 6 ≤ g₁ N ω}, {ω | η / 6 ≤ g₂ N ω},
    {ω | η / 6 ≤ g₃ N ω}, {ω | η / 6 ≤ g₄ N ω}, {ω | η / 6 ≤ g₅ N ω}]
  have hsub : {ω : Ω N | η ≤ |f N ω|} ⊆ ⋃ k : Fin 5, S k := fun ω hω ↦ by
    by_contra hnot
    have hlt : ∀ k : Fin 5, ¬(ω ∈ S k) := fun k hk ↦ hnot (Set.mem_iUnion.mpr ⟨k, hk⟩)
    have h0 : g₁ N ω < η / 6 := not_le.mp (hlt 0)
    have h1' : g₂ N ω < η / 6 := not_le.mp (hlt 1)
    have h2' : g₃ N ω < η / 6 := not_le.mp (hlt 2)
    have h3' : g₄ N ω < η / 6 := not_le.mp (hlt 3)
    have h4' : g₅ N ω < η / 6 := not_le.mp (hlt 4)
    linarith [hNle ω, show η ≤ |f N ω| from hω]
  refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le S).trans_eq ?_)
  simp [Fin.sum_univ_five, S]

private lemma abs_quadratic_sandwich {N : ℕ} (hN1 : 1 ≤ N)
    {ε sumS ip qTerm rOpt r1 rm1 : ℝ} (hε : 0 < ε)
    (h1 : 1 * (ε * ((N : ℝ)⁻¹ * sumS - ip)) ≤ rOpt + (1 / 2 : ℝ) * ε ^ 2 * qTerm + r1)
    (hm1 : (-1) * (ε * ((N : ℝ)⁻¹ * sumS - ip)) ≤ rOpt + (1 / 2 : ℝ) * ε ^ 2 * qTerm + rm1) :
    |√(N : ℝ) * ip - (√(N : ℝ))⁻¹ * sumS| ≤
      |√(N : ℝ) * ε⁻¹ * rOpt| + |√(N : ℝ) * ε⁻¹ * r1| + |√(N : ℝ) * ε⁻¹ * rm1| +
        (1 / 2 : ℝ) * (√(N : ℝ) * ε) * qTerm := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hsp : 0 < √(N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hid : √(N : ℝ) * ε⁻¹ * (ε * ((N : ℝ)⁻¹ * sumS - ip)) =
      -(√(N : ℝ) * ip - (√(N : ℝ))⁻¹ * sumS) := by
    have hsq : √(N : ℝ) * (N : ℝ)⁻¹ = (√(N : ℝ))⁻¹ := by
      rw [mul_inv_eq_iff_eq_mul₀ hN_pos.ne', inv_mul_eq_div, eq_div_iff hsp.ne',
        Real.mul_self_sqrt hN_pos.le]
    calc √(N : ℝ) * ε⁻¹ * (ε * ((N : ℝ)⁻¹ * sumS - ip))
        = (√(N : ℝ) * (N : ℝ)⁻¹) * sumS - √(N : ℝ) * ip := by
          rw [mul_assoc, inv_mul_cancel_left₀ hε.ne']; ring
      _ = -(√(N : ℝ) * ip - (√(N : ℝ))⁻¹ * sumS) := by rw [hsq]; ring
  have hsc : √(N : ℝ) * ε⁻¹ * ((1 / 2 : ℝ) * ε ^ 2 * qTerm) =
      (1 / 2 : ℝ) * (√(N : ℝ) * ε) * qTerm := by field_simp [hε.ne']
  have hm_pos := mul_le_mul_of_nonneg_left h1 (mul_nonneg hsp.le (inv_nonneg.mpr hε.le))
  have hm_neg := mul_le_mul_of_nonneg_left hm1 (mul_nonneg hsp.le (inv_nonneg.mpr hε.le))
  rw [one_mul, hid, mul_add, mul_add, hsc] at hm_pos
  rw [neg_one_mul, mul_neg, hid, mul_add, mul_add, hsc] at hm_neg
  exact abs_le.mpr
    ⟨by linarith [le_abs_self (√(N : ℝ) * ε⁻¹ * rOpt), le_abs_self (√(N : ℝ) * ε⁻¹ * r1),
        abs_nonneg (√(N : ℝ) * ε⁻¹ * rm1)],
      by linarith [le_abs_self (√(N : ℝ) * ε⁻¹ * rOpt), abs_nonneg (√(N : ℝ) * ε⁻¹ * r1),
        le_abs_self (√(N : ℝ) * ε⁻¹ * rm1)]⟩

private lemma inner_sandwich_triangle {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} (hN1 : 1 ≤ N) {ε sumS sumE ll0 llp llm qTerm rOpt r1 rm1 : ℝ} (hε : 0 < ε)
    (θ pScore rScore : E)
    (hopt1 : ll0 ≥ llp - rOpt)
    (htay1 : ll0 - llp = -(1 * ε) * ((N : ℝ)⁻¹ * sumS) + (1 * ε) * ⟪θ, pScore⟫_ℝ +
      (1 / 2 : ℝ) * ε ^ 2 * qTerm + r1)
    (hoptm1 : ll0 ≥ llm - rOpt)
    (htaym1 : ll0 - llm = -((-1) * ε) * ((N : ℝ)⁻¹ * sumS) + ((-1) * ε) * ⟪θ, pScore⟫_ℝ +
      (1 / 2 : ℝ) * ε ^ 2 * qTerm + rm1) :
    |√(N : ℝ) * ⟪θ, rScore⟫_ℝ - (√(N : ℝ))⁻¹ * sumE| ≤
      |√(N : ℝ) * ε⁻¹ * rOpt| + |√(N : ℝ) * ε⁻¹ * r1| + |√(N : ℝ) * ε⁻¹ * rm1| +
        (1 / 2 : ℝ) * (√(N : ℝ) * ε) * qTerm + (√(N : ℝ) * ‖pScore - rScore‖) * ‖θ‖ +
        |(√(N : ℝ))⁻¹ * (sumS - sumE)| := by
  have h1 : 1 * (ε * ((N : ℝ)⁻¹ * sumS - ⟪θ, pScore⟫_ℝ)) ≤
      rOpt + (1 / 2 : ℝ) * ε ^ 2 * qTerm + r1 := by linarith
  have hm1 : (-1) * (ε * ((N : ℝ)⁻¹ * sumS - ⟪θ, pScore⟫_ℝ)) ≤
      rOpt + (1 / 2 : ℝ) * ε ^ 2 * qTerm + rm1 := by linarith
  have hlin := abs_quadratic_sandwich hN1 hε h1 hm1
  have hsp : 0 ≤ √(N : ℝ) := Real.sqrt_nonneg _
  have hcs : |√(N : ℝ) * ⟪θ, pScore - rScore⟫_ℝ| ≤ (√(N : ℝ) * ‖pScore - rScore‖) * ‖θ‖ := by
    rw [abs_mul, abs_of_nonneg hsp]
    nlinarith [hsp, abs_real_inner_le_norm θ (pScore - rScore)]
  have hid : √(N : ℝ) * ⟪θ, rScore⟫_ℝ - (√(N : ℝ))⁻¹ * sumE =
      (√(N : ℝ) * ⟪θ, pScore⟫_ℝ - (√(N : ℝ))⁻¹ * sumS) - √(N : ℝ) * ⟪θ, pScore - rScore⟫_ℝ +
        (√(N : ℝ))⁻¹ * (sumS - sumE) := by
    rw [inner_sub_right]; ring
  rw [hid]
  have htri : ∀ a b c : ℝ, |a - b + c| ≤ |a| + |b| + |c| := fun a b c ↦
    (abs_add_le _ _).trans (add_le_add ((abs_sub_le a 0 b).trans_eq (by simp)) le_rfl)
  exact (htri _ _ _).trans (by linarith)

private lemma tendstoInDistribution_iid_row {p : ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ n, IsProbabilityMeasure (P (n + 1))]
    {𝒳 : Type*} [MeasurableSpace 𝒳] {P₀ : Measure 𝒳}
    {Y : ∀ N, Fin N → Ω N → 𝒳} (hindep : ∀ N, iIndepFun (Y N) (P N))
    (hlaw : ∀ N (i : Fin N), HasLaw (Y N i) P₀ (P N)) {g : 𝒳 → EuclideanSpace ℝ (Fin p)}
    (hg_meas : Measurable g) (hg_mem : MemLp g 2 P₀) (hg_m0 : ∫ y, g y ∂P₀ = 0)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    (hcov : ∀ a b : Fin p, S a b = ∫ y, (g y).ofLp a * (g y).ofLp b ∂P₀)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → EuclideanSpace ℝ (Fin p)} (hZ : HasLaw Z (multivariateGaussian 0 S) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ (√((n + 1 : ℕ) : ℝ))⁻¹ • ∑ i : Fin (n + 1), g (Y (n + 1) i ω))
      atTop Z (fun n ↦ P (n + 1)) P' := by
  let X : (n : ℕ) → ℕ → Ω (n + 1) → EuclideanSpace ℝ (Fin p) := fun n j ω ↦
    if hj : j < n + 1 then (√((n + 1 : ℕ) : ℝ))⁻¹ • g (Y (n + 1) ⟨j, hj⟩ ω) else 0
  have hX_eq : ∀ {n j} (hj : j < n + 1),
      X n j = (√((n + 1 : ℕ) : ℝ))⁻¹ • (g ∘ Y (n + 1) ⟨j, hj⟩) :=
    fun hj ↦ funext fun ω ↦ by simp only [X, hj, ↓reduceDIte, Pi.smul_apply, Function.comp_apply]
  have hX_lp : ∀ n, ∀ j < n + 1, MemLp (X n j) 2 (P (n + 1)) := fun n j hj ↦ by
    rw [hX_eq hj]; exact ((memLp_map_measure_iff hg_meas.aestronglyMeasurable
      (hlaw (n + 1) ⟨j, hj⟩).aemeasurable).mp
      ((hlaw (n + 1) ⟨j, hj⟩).map_eq.symm ▸ hg_mem)).const_smul _
  have hX_ind : ∀ n, iIndepFun ((Finset.range (n + 1)).restrict (X n)) (P (n + 1)) := fun n ↦ by
    let e : ↥(Finset.range (n + 1)) ≃ Fin (n + 1) :=
      ⟨fun i ↦ ⟨i.1, Finset.mem_range.mp i.2⟩, fun i ↦ ⟨i.1, Finset.mem_range.mpr i.2⟩,
        fun _ ↦ Subtype.ext rfl, fun _ ↦ Fin.ext rfl⟩
    refine (((hindep (n + 1)).precomp e.injective).comp (fun _ ↦ (√((n + 1 : ℕ) : ℝ))⁻¹ • g)
      (fun _ ↦ hg_meas.const_smul _)).congr fun i ↦ .of_eq (funext fun ω ↦ ?_)
    have hi : (i : ℕ) < n + 1 := Finset.mem_range.mp i.2
    change (√((n + 1 : ℕ) : ℝ))⁻¹ • g (Y (n + 1) (e i) ω) = X n i.1 ω
    simp only [X, hi, ↓reduceDIte]; rfl
  have hX_m0 : ∀ n, ∀ j < n + 1, ∫ ω, X n j ω ∂(P (n + 1)) = 0 := fun n j hj ↦ by
    rw [hX_eq hj]; change ∫ ω, (√((n + 1 : ℕ) : ℝ))⁻¹ • g (Y (n + 1) ⟨j, hj⟩ ω) ∂(P (n + 1)) = 0
    rw [integral_smul, show (fun ω ↦ g (Y (n + 1) ⟨j, hj⟩ ω)) = g ∘ Y (n + 1) ⟨j, hj⟩ from rfl,
      (hlaw (n + 1) ⟨j, hj⟩).integral_comp hg_meas.aestronglyMeasurable, hg_m0, smul_zero]
  have hX_lind : ∀ ε > (0 : ℝ), Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range (n + 1),
      ∫ ω in {ω | ε < ‖X n j ω‖}, ‖X n j ω‖ ^ 2 ∂(P (n + 1))) atTop (𝓝 0) := fun ε hε ↦ by
    have hsum_eq : ∀ n : ℕ, (∑ j ∈ Finset.range (n + 1),
        ∫ ω in {ω | ε < ‖X n j ω‖}, ‖X n j ω‖ ^ 2 ∂(P (n + 1))) =
        ∫ y, Set.indicator {y | ε * √((n + 1 : ℕ) : ℝ) < ‖g y‖}
          (fun y ↦ ‖g y‖ ^ 2) y ∂P₀ := fun n ↦ by
      have hnp : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hsp : 0 < √((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hnp
      let c : ℝ := (√((n + 1 : ℕ) : ℝ))⁻¹; have hc : 0 < c := inv_pos.mpr hsp
      have hterm : ∀ j ∈ Finset.range (n + 1),
          ∫ ω in {ω | ε < ‖X n j ω‖}, ‖X n j ω‖ ^ 2 ∂(P (n + 1)) = ((n + 1 : ℕ) : ℝ)⁻¹ *
            ∫ y, {y | ε * √((n + 1 : ℕ) : ℝ) < ‖g y‖}.indicator
              (fun y ↦ ‖g y‖ ^ 2) y ∂P₀ := fun j hj ↦ by
        have hj' := Finset.mem_range.mp hj
        let I : 𝒳 → ℝ := {y | ε * √((n + 1 : ℕ) : ℝ) < ‖g y‖}.indicator (fun y ↦ ‖g y‖ ^ 2)
        have hI_meas : AEStronglyMeasurable I P₀ :=
          ((hg_meas.norm.pow_const 2).indicator
            (measurableSet_lt measurable_const hg_meas.norm)).aestronglyMeasurable
        have hind : ∀ ω, {ω | ε < ‖X n j ω‖}.indicator (fun ω ↦ ‖X n j ω‖ ^ 2) ω =
            c ^ 2 * I (Y (n + 1) ⟨j, hj'⟩ ω) := fun ω ↦ by
          have hlt : (ε < ‖X n j ω‖) ↔
              (ε * √((n + 1 : ℕ) : ℝ) < ‖g (Y (n + 1) ⟨j, hj'⟩ ω)‖) := by
            simp only [X, hj', ↓reduceDIte, norm_smul, Real.norm_of_nonneg hc.le, c,
              inv_mul_eq_div, lt_div_iff₀ hsp]
          simp only [I, Set.indicator_apply, Set.mem_ofPred_eq, hlt]
          split_ifs with hω
          · simp only [X, hj', ↓reduceDIte, norm_smul, Real.norm_of_nonneg hc.le, c, mul_pow]
          · simp only [mul_zero]
        rw [← integral_indicator₀ (nullMeasurableSet_lt aemeasurable_const
            (hX_lp n j hj').aestronglyMeasurable.norm.aemeasurable), funext hind,
          integral_const_mul, show (fun ω ↦ I (Y (n + 1) ⟨j, hj'⟩ ω)) = I ∘ Y (n + 1) ⟨j, hj'⟩
            from rfl, (hlaw (n + 1) ⟨j, hj'⟩).integral_comp hI_meas]
        dsimp only [c, I]; rw [inv_pow, Real.sq_sqrt hnp.le]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ hnp.ne', one_mul]
    simp_rw [hsum_eq]
    have htop : Tendsto (fun n : ℕ ↦ ε * √((n + 1 : ℕ) : ℝ)) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp
        (tendsto_add_atTop_nat 1))).const_mul_atTop hε
    simpa using tendsto_integral_of_dominated_convergence (fun y ↦ ‖g y‖ ^ 2)
      (fun n ↦ ((hg_meas.norm.pow_const 2).indicator
        (measurableSet_lt measurable_const hg_meas.norm)).aestronglyMeasurable)
      ((memLp_two_iff_integrable_sq_norm hg_meas.aestronglyMeasurable).mp hg_mem)
      (fun _ ↦ ae_of_all _ fun y ↦ by
        simp only [Set.indicator_apply, Real.norm_eq_abs]; split_ifs
        · exact (abs_of_nonneg (sq_nonneg ‖g y‖)).le
        · simp)
      (ae_of_all _ fun y ↦ tendsto_const_nhds.congr'
        ((htop.eventually (eventually_ge_atTop ‖g y‖)).mono fun n hn ↦
          (Set.indicator_of_notMem (not_lt.mpr hn) _).symm))
  have hX_cov : ∀ a b : Fin p, Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range (n + 1),
      ∫ ω, (X n j ω).ofLp a * (X n j ω).ofLp b ∂(P (n + 1))) atTop (𝓝 (S a b)) := fun a b ↦ by
    rw [hcov a b]; refine tendsto_const_nhds.congr fun n ↦ ?_
    have hnp : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hmeas_ab : AEStronglyMeasurable (fun y ↦ (g y).ofLp a * (g y).ofLp b) P₀ :=
      (((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.measurable.comp hg_meas).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) b).continuous.measurable.comp
          hg_meas)).aestronglyMeasurable
    have hterm : ∀ j ∈ Finset.range (n + 1),
        ∫ ω, (X n j ω).ofLp a * (X n j ω).ofLp b ∂(P (n + 1)) =
          ((n + 1 : ℕ) : ℝ)⁻¹ * ∫ y, (g y).ofLp a * (g y).ofLp b ∂P₀ := fun j hj ↦ by
      have hj' := Finset.mem_range.mp hj
      have hpt : (fun ω ↦ (X n j ω).ofLp a * (X n j ω).ofLp b) = fun ω ↦ ((n + 1 : ℕ) : ℝ)⁻¹ *
          ((g (Y (n + 1) ⟨j, hj'⟩ ω)).ofLp a * (g (Y (n + 1) ⟨j, hj'⟩ ω)).ofLp b) := by
        ext ω; simp only [X, hj', ↓reduceDIte, PiLp.smul_apply, smul_eq_mul]
        rw [show ((√((n + 1 : ℕ) : ℝ))⁻¹ * (g _).ofLp a) * ((√((n + 1 : ℕ) : ℝ))⁻¹ *
            (g _).ofLp b) = ((√((n + 1 : ℕ) : ℝ)) ^ 2)⁻¹ * ((g _).ofLp a * (g _).ofLp b) by ring,
          Real.sq_sqrt hnp.le]
      rw [hpt, integral_const_mul]; congr 1
      exact (hlaw (n + 1) ⟨j, hj'⟩).integral_comp hmeas_ab
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hnp.ne', one_mul]
  have hclt := tendstoInDistribution_sum_multivariateGaussian_of_lindeberg
    (P := fun n ↦ P (n + 1)) hS hX_lp hX_ind hX_m0 hX_lind hX_cov hZ
  rwa [show (fun n (ω : Ω (n + 1)) ↦ ∑ j ∈ Finset.range (n + 1), X n j ω) =
      fun n ω ↦ (√((n + 1 : ℕ) : ℝ))⁻¹ • ∑ i : Fin (n + 1), g (Y (n + 1) i ω) from
    funext fun n ↦ funext fun ω ↦ by
      rw [Finset.smul_sum, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun (i : Fin (n + 1)) _ ↦ by simp only [X, i.isLt, ↓reduceDIte]]
    at hclt

private lemma tendsto_measureReal_inner_smul_sub_ge_core [NeZero m] {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)]
    {f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ} {B : Set (EuclideanSpace ℝ (Fin p))}
    {Γ : Set ((Fin m → ℝ) → ℝ)} {r : ℝ} {β₀ : EuclideanSpace ℝ (Fin p)} {c₀ : (Fin m → ℝ) → ℝ}
    {hf_mem : ∀ q : Fin p, MemLp (componentScoreFun f β₀ c₀ q) 2 (jointMeasure f β₀ c₀)}
    {P : ∀ N, Measure (Ω N)} {Y : ∀ N, Fin N → Ω N → Fin m → ℝ}
    {βHat : ∀ N, Ω N → EuclideanSpace ℝ (Fin p)} {δ : ℕ → ℝ}
    (hA1 : AssumptionA1 f B Γ β₀ c₀) (hA2 : AssumptionA2 f B r β₀ c₀)
    [IsProbabilityMeasure (jointMeasure f β₀ c₀)]
    (lam : EuclideanSpace ℝ (Fin p)) {η : ℝ} (hη : 0 < η)
    (hindep : ∀ N, iIndepFun (Y N) (P N))
    (hlaw : ∀ N (i : Fin N), HasLaw (Y N i) (jointMeasure f β₀ c₀) (P N))
    (hprob_ev : ∀ᶠ N in atTop, IsProbabilityMeasure (P N))
    (thetaDiffLp : ∀ N, Ω N → Lp ℝ 2 (jointMeasure f β₀ c₀))
    (projScore : ℕ → Lp ℝ 2 (jointMeasure f β₀ c₀))
    (projβ : ℕ → EuclideanSpace ℝ (Fin p)) (projγ : ℕ → (Fin m → ℝ) → ℝ)
    {ε : ℕ → ℝ} (hε_pos : ∀ N, 0 < ε N)
    (hε_rate : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (1 / 2 : ℝ) * ε N) atTop (𝓝 0))
    (hOp : ∀ ε > (0 : ℝ), ∃ M > (0 : ℝ), ∀ᶠ N in atTop,
      (P N).real {ω | M * δ N ≤ ‖thetaDiffLp N ω‖} < ε)
    (hproj_L2 : Tendsto (fun N : ℕ ↦ ‖projScore N - rieszScoreRep f β₀ c₀ hf_mem lam‖)
      atTop (𝓝 0))
    (hproj_rate : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (1 / 2 : ℝ) * δ N *
      ‖projScore N - rieszScoreRep f β₀ c₀ hf_mem lam‖) atTop (𝓝 0))
    (hriesz : ∀ N, ∀ ω : Ω N,
      ⟪thetaDiffLp N ω, rieszScoreRep f β₀ c₀ hf_mem lam⟫_ℝ = ⟪lam, βHat N ω - β₀⟫_ℝ)
    (hproj_tan : ∀ N, projScore N ∈ fisherTangentSpace f β₀ c₀ hf_mem)
    (hproj_ae : ∀ N, (projScore N : (Fin m → ℝ) → ℝ) =ᵐ[jointMeasure f β₀ c₀]
      directionalScoreFun f β₀ c₀ (projβ N) (projγ N))
    {remOpt : ∀ N, Ω N → ℝ} {remTaylor : ∀ N, ℝ → Ω N → ℝ}
    (hremOpt_oP : ∀ η > (0 : ℝ), Tendsto (fun N : ℕ ↦
      (P N).real {ω | η ≤ |(N : ℝ) ^ (1 / 2 : ℝ) * (ε N)⁻¹ * remOpt N ω|}) atTop (𝓝 0))
    (hremTaylor_oP : ∀ s ∈ ({1, -1} : Set ℝ), ∀ η > (0 : ℝ), Tendsto (fun N : ℕ ↦
      (P N).real {ω | η ≤ |(N : ℝ) ^ (1 / 2 : ℝ) * (ε N)⁻¹ * remTaylor N s ω|}) atTop (𝓝 0))
    (ll0 : ∀ N, Ω N → ℝ) (llPert : ∀ N, Ω N → ℝ → ℝ)
    (hopt : ∀ N (ω : Ω N) (s : ℝ), s ∈ ({1, -1} : Set ℝ) →
      ll0 N ω ≥ llPert N ω s - remOpt N ω)
    (htaylor : ∀ N (ω : Ω N) (s : ℝ), s ∈ ({1, -1} : Set ℝ) →
      ll0 N ω - llPert N ω s = -(s * ε N) * ((N : ℝ)⁻¹ * ∑ i : Fin N,
          directionalScoreFun f β₀ c₀ (projβ N) (projγ N) (Y N i ω)) +
        (s * ε N) * ⟪thetaDiffLp N ω, projScore N⟫_ℝ +
        (1 / 2 : ℝ) * (ε N) ^ 2 * ‖projScore N‖ ^ 2 + remTaylor N s ω) :
    Tendsto (fun N : ℕ ↦
      (P N).real {ω | η ≤ |√(N : ℝ) * ⟪lam, βHat N ω - β₀⟫_ℝ - (√(N : ℝ))⁻¹ *
        ∑ i : Fin N, ⟪lam, efficientInfluenceFun f β₀ c₀ hf_mem (Y N i ω)⟫_ℝ|}) atTop (𝓝 0) := by
  have hmain_le : ∀ᶠ N in atTop, ∀ ω : Ω N,
      |√(N : ℝ) * ⟪lam, βHat N ω - β₀⟫_ℝ - (√(N : ℝ))⁻¹ * ∑ i : Fin N,
        ⟪lam, efficientInfluenceFun f β₀ c₀ hf_mem (Y N i ω)⟫_ℝ| ≤
      |√(N : ℝ) * (ε N)⁻¹ * remOpt N ω| + |√(N : ℝ) * (ε N)⁻¹ * remTaylor N 1 ω| +
        |√(N : ℝ) * (ε N)⁻¹ * remTaylor N (-1) ω| +
        (1 / 2 : ℝ) * (√(N : ℝ) * ε N) * ‖projScore N‖ ^ 2 +
        (√(N : ℝ) * ‖projScore N - rieszScoreRep f β₀ c₀ hf_mem lam‖) * ‖thetaDiffLp N ω‖ +
        |(√(N : ℝ))⁻¹ * ∑ i : Fin N, (directionalScoreFun f β₀ c₀ (projβ N) (projγ N) (Y N i ω) -
          ⟪lam, efficientInfluenceFun f β₀ c₀ hf_mem (Y N i ω)⟫_ℝ)| := by
    filter_upwards [eventually_ge_atTop 1] with N hN1 ω
    have hbound := inner_sandwich_triangle hN1 (hε_pos N)
      (sumE := ∑ i : Fin N, ⟪lam, efficientInfluenceFun f β₀ c₀ hf_mem (Y N i ω)⟫_ℝ)
      (thetaDiffLp N ω) (projScore N) (rieszScoreRep f β₀ c₀ hf_mem lam)
      (hopt N ω 1 (Set.mem_insert 1 _)) (htaylor N ω 1 (Set.mem_insert 1 _))
      (hopt N ω (-1) (Set.mem_insert_of_mem 1 rfl))
      (htaylor N ω (-1) (Set.mem_insert_of_mem 1 rfl))
    rwa [hriesz N ω, ← Finset.sum_sub_distrib] at hbound
  have hproj_rate' : Tendsto (fun N : ℕ ↦
      √(N : ℝ) * ‖projScore N - rieszScoreRep f β₀ c₀ hf_mem lam‖ * δ N) atTop (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow, mul_assoc, mul_comm (δ _)] using hproj_rate
  have hnorm_lim : Tendsto (fun N : ℕ ↦ ‖projScore N‖ ^ 2) atTop
      (𝓝 (‖rieszScoreRep f β₀ c₀ hf_mem lam‖ ^ 2)) :=
    ((continuous_norm.tendsto _).comp (tendsto_iff_norm_sub_tendsto_zero.mpr hproj_L2)).pow 2
  have hd_lim : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) * (√(N : ℝ) * ε N) * ‖projScore N‖ ^ 2)
      atTop (𝓝 0) := by
    have hε_sqrt : Tendsto (fun N : ℕ ↦ √(N : ℝ) * ε N) atTop (𝓝 0) := by
      simpa only [Real.sqrt_eq_rpow] using hε_rate
    simpa using (hε_sqrt.const_mul (1 / 2 : ℝ)).mul hnorm_lim
  have h1_oP : Tendsto (fun N : ℕ ↦
      (P N).real {ω | η / 6 ≤ |√(N : ℝ) * (ε N)⁻¹ * remOpt N ω|}) atTop (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow] using hremOpt_oP (η / 6) (by positivity)
  have h2_oP : Tendsto (fun N : ℕ ↦
      (P N).real {ω | η / 6 ≤ |√(N : ℝ) * (ε N)⁻¹ * remTaylor N 1 ω|}) atTop (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow] using
      hremTaylor_oP 1 (Set.mem_insert 1 _) (η / 6) (by positivity)
  have h3_oP : Tendsto (fun N : ℕ ↦
      (P N).real {ω | η / 6 ≤ |√(N : ℝ) * (ε N)⁻¹ * remTaylor N (-1) ω|}) atTop (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow] using
      hremTaylor_oP (-1) (Set.mem_insert_of_mem 1 rfl) (η / 6) (by positivity)
  have h4_oP : Tendsto (fun N : ℕ ↦ (P N).real {ω | η / 6 ≤
      (√(N : ℝ) * ‖projScore N - rieszScoreRep f β₀ c₀ hf_mem lam‖) * ‖thetaDiffLp N ω‖})
      atTop (𝓝 0) :=
    tendsto_prob_mul_norm_ge hprob_ev
      (θNorm := fun N ω ↦ ‖thetaDiffLp N ω‖)
      (a := fun N ↦ √(N : ℝ) * ‖projScore N - rieszScoreRep f β₀ c₀ hf_mem lam‖)
      (fun N ↦ mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      hproj_rate' hOp (η := η / 6) (by positivity)
  have h5_oP : Tendsto (fun N : ℕ ↦ (P N).real {ω | η / 6 ≤ |(√(N : ℝ))⁻¹ * ∑ i : Fin N,
      (directionalScoreFun f β₀ c₀ (projβ N) (projγ N) (Y N i ω) -
        ⟪lam, efficientInfluenceFun f β₀ c₀ hf_mem (Y N i ω)⟫_ℝ)|}) atTop (𝓝 0) :=
    tendsto_prob_sum_diffScore_ge hindep hlaw
      (diffFun := fun N y ↦ directionalScoreFun f β₀ c₀ (projβ N) (projγ N) y -
        ⟪lam, efficientInfluenceFun f β₀ c₀ hf_mem y⟫_ℝ)
      (g := fun N ↦ projScore N - rieszScoreRep f β₀ c₀ hf_mem lam)
      (fun N ↦ fisherTangentSpace_le_zeroMeanL2 hA1 hA2 hf_mem
        ((fisherTangentSpace f β₀ c₀ hf_mem).sub_mem (hproj_tan N)
          (rieszScoreRep_mem_fisherTangentSpace f β₀ c₀ hf_mem lam)))
      (fun N ↦ by
        filter_upwards [(hproj_ae N).symm, inner_efficientInfluenceFun_ae_eq f β₀ c₀ hf_mem lam,
          Lp.coeFn_sub (projScore N) (rieszScoreRep f β₀ c₀ hf_mem lam)] with y h1 h2 h3
        rw [h3, Pi.sub_apply, h1, h2])
      hproj_L2 (η := η / 6) (by positivity)
  exact tendsto_measureReal_add_five hprob_ev hη hd_lim hmain_le h1_oP h2_oP h3_oP h4_oP h5_oP

section CAN
variable [NeZero m] {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
  {f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ} {B : Set (EuclideanSpace ℝ (Fin p))}
  {Γ : Set ((Fin m → ℝ) → ℝ)} {r : ℝ} {β₀ : EuclideanSpace ℝ (Fin p)} {c₀ : (Fin m → ℝ) → ℝ}
  {hf_mem : ∀ q : Fin p, MemLp (componentScoreFun f β₀ c₀ q) 2 (jointMeasure f β₀ c₀)}
  {P : ∀ N, Measure (Ω N)} {Y : ∀ N, Fin N → Ω N → Fin m → ℝ}
  {βHat : ∀ N, Ω N → EuclideanSpace ℝ (Fin p)}
  {cHat : ∀ N, Ω N → (Fin m → ℝ) → ℝ} {δ : ℕ → ℝ}
  (hA1 : AssumptionA1 f B Γ β₀ c₀) (hA2 : AssumptionA2 f B r β₀ c₀)
  (hA3 : AssumptionA3 f β₀ c₀ hf_mem) (hA4 : AssumptionA4 f β₀ c₀ hf_mem P Y βHat cHat δ)
include hA1 hA2 hA3 hA4

/-- Scalar Cramér–Wold / Riesz asymptotic linearity of the sieve MLE under Assumptions A1–A4. -/
theorem tendsto_measureReal_inner_smul_sub_ge (lam : EuclideanSpace ℝ (Fin p)) {η : ℝ}
    (hη : 0 < η) :
    Tendsto (fun N : ℕ ↦
      (P N).real {ω | η ≤ |√(N : ℝ) * ⟪lam, βHat N ω - β₀⟫_ℝ - (√(N : ℝ))⁻¹ *
        ∑ i : Fin N, ⟪lam, efficientInfluenceFun f β₀ c₀ hf_mem (Y N i ω)⟫_ℝ|}) atTop (𝓝 0) := by
  obtain ⟨_, _, _, hf_marg, hc₀_cop, _⟩ := assumptionA1_iff.mp hA1
  have := isProbabilityMeasure_jointMeasure hf_marg hc₀_cop
  obtain ⟨hindep, hlaw, _, hcHat_cop, hcHat_mem, _, ⟨_, _, _, _, hOp⟩, ε, hε_pos, hε_rate,
    hproj⟩ := assumptionA4_iff.mp hA4
  obtain ⟨projβ, projγ, hproj_tan, hproj_mem, hproj_L2, hproj_rate, remOpt, remTaylor, _, _,
    hopt, hremOpt_oP, htaylor, hremTaylor_oP⟩ := hproj lam
  exact tendsto_measureReal_inner_smul_sub_ge_core hA1 hA2 lam hη hindep hlaw
    ((eventually_ge_atTop 1).mono fun _ hN1 ↦ isProbabilityMeasure_of_assumptionA4 hA1 hA4 hN1)
    (fun N ω ↦ (∑ q : Fin p, (βHat N ω - β₀).ofLp q • targetScoreLp f β₀ c₀ hf_mem q) +
      (hcHat_mem N ω).toLp (copulaScoreFun f β₀ c₀ (fun u ↦ cHat N ω u - c₀ u)))
    (fun N ↦ (∑ q : Fin p, (projβ N).ofLp q • targetScoreLp f β₀ c₀ hf_mem q) +
      (hproj_mem N).toLp (copulaScoreFun f β₀ c₀ (projγ N)))
    projβ projγ hε_pos hε_rate hOp hproj_L2 hproj_rate
    (fun N ω ↦ by
      simpa only [combinedScoreLp_apply, fisherInner_apply] using
        fisherInner_copulaDiff_rieszScoreRep hA3 hc₀_cop (hcHat_cop N ω) (hcHat_mem N ω)
          (βHat N ω) lam)
    (fun N ↦ by
      rw [← combinedScoreLp_apply]
      exact combinedScoreLp_mem_fisherTangentSpace hf_mem (projβ N)
        (mem_copulaNuisanceSpace_of_isCopulaTangentDensity (hproj_tan N) (hproj_mem N)))
    (fun N ↦ by
      have hcomb := combinedScoreLp_ae_eq_directionalScoreFun hf_mem (projβ N) (hproj_mem N)
      rwa [combinedScoreLp_apply] at hcomb)
    hremOpt_oP hremTaylor_oP
    (fun N ω ↦ empLogLik f N (fun i ↦ Y N i ω) (βHat N ω) (cHat N ω))
    (fun N ω s ↦ empLogLik f N (fun i ↦ Y N i ω) (βHat N ω + (s * ε N) • projβ N)
      (fun u ↦ cHat N ω u + s * ε N * projγ N u))
    hopt htaylor

/-- Vector asymptotic linearity of the sieve MLE in `P N`-probability under Assumptions A1–A4. -/
theorem tendsto_measureReal_norm_smul_sub_eq_sum_efficientInfluenceFun {η : ℝ} (hη : 0 < η) :
    Tendsto (fun N : ℕ ↦
      (P N).real {ω | η ≤ ‖√(N : ℝ) • (βHat N ω - β₀) - (√(N : ℝ))⁻¹ •
        ∑ i : Fin N, efficientInfluenceFun f β₀ c₀ hf_mem (Y N i ω)‖}) atTop (𝓝 0) := by
  by_cases hp : p = 0
  · subst hp; refine tendsto_const_nhds.congr fun N ↦ ?_
    have hempty : {ω : Ω N | η ≤ ‖√(N : ℝ) • (βHat N ω - β₀) - (√(N : ℝ))⁻¹ •
        ∑ i : Fin N, efficientInfluenceFun f β₀ c₀ hf_mem (Y N i ω)‖} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq, Subsingleton.elim (_ - _) (0 : EuclideanSpace ℝ (Fin 0)),
          norm_zero] at hω; linarith
    rw [hempty, measureReal_empty]
  · have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
    let e : Fin p → EuclideanSpace ℝ (Fin p) := fun q ↦ EuclideanSpace.single q (1 : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using tendsto_finsetSum Finset.univ fun q _ ↦
        tendsto_measureReal_inner_smul_sub_ge hA1 hA2 hA3 hA4 (e q) (div_pos hη hp_pos))
      (.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop 1] with N hN1
    have := isProbabilityMeasure_of_assumptionA4 hA1 hA4 hN1
    let S : Fin p → Set (Ω N) := fun q ↦ {ω | η / (p : ℝ) ≤ |√(N : ℝ) * ⟪e q, βHat N ω - β₀⟫_ℝ -
      (√(N : ℝ))⁻¹ * ∑ i : Fin N, ⟪e q, efficientInfluenceFun f β₀ c₀ hf_mem (Y N i ω)⟫_ℝ|}
    have hsub : {ω : Ω N | η ≤ ‖√(N : ℝ) • (βHat N ω - β₀) - (√(N : ℝ))⁻¹ •
        ∑ i : Fin N, efficientInfluenceFun f β₀ c₀ hf_mem (Y N i ω)‖} ⊆ ⋃ q, S q := fun ω hω ↦ by
      let v := √(N : ℝ) • (βHat N ω - β₀) -
        (√(N : ℝ))⁻¹ • ∑ i : Fin N, efficientInfluenceFun f β₀ c₀ hf_mem (Y N i ω)
      have hnorm : ‖v‖ ≤ ∑ q : Fin p, |v.ofLp q| := by
        have hv : v = ∑ q : Fin p, v.ofLp q • e q := by ext r; simp [e, Pi.single_apply]
        calc ‖v‖ = ‖∑ q : Fin p, v.ofLp q • e q‖ := congrArg norm hv
          _ ≤ ∑ q : Fin p, ‖v.ofLp q • e q‖ := norm_sum_le _ _
          _ = ∑ q : Fin p, |v.ofLp q| := Finset.sum_congr rfl fun q _ ↦ by
            rw [norm_smul, Real.norm_eq_abs, show ‖e q‖ = 1 by simp [e, PiLp.norm_single],
              mul_one]
      by_contra hnot
      have hlt : ∑ q : Fin p, |v.ofLp q| < ∑ _q : Fin p, (η / (p : ℝ)) :=
        Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hp⟩⟩)
          fun q _ ↦ by
            have hi : ⟪e q, v⟫_ℝ = √(N : ℝ) * ⟪e q, βHat N ω - β₀⟫_ℝ - (√(N : ℝ))⁻¹ * ∑ i : Fin N,
                ⟪e q, efficientInfluenceFun f β₀ c₀ hf_mem (Y N i ω)⟫_ℝ := by
              simp [v, inner_sub_right, real_inner_smul_right, inner_sum]
            rw [show v.ofLp q = ⟪e q, v⟫_ℝ by rw [PiLp.inner_apply]; simp [e, RCLike.inner_apply],
              hi]
            exact not_le.mp fun hmem ↦ hnot (Set.mem_iUnion.mpr ⟨q, hmem⟩)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ hp_pos.ne'] at hlt
      linarith [show η ≤ ‖v‖ from hω, hnorm]
    exact (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le S)

/-- **Theorem 1 (`\label{th:CAN}`, Consistency and Asymptotic Normality)**: under Assumptions
A1–A4 (`m ≥ 1`), `√N (βHat N - β₀)` converges in distribution to `N(0, (E[S_β S_β'])⁻¹)`. -/
theorem tendstoInDistribution_sqrt_mul_sub {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Z : Ω' → EuclideanSpace ℝ (Fin p)}
    (hZ : HasLaw Z (multivariateGaussian 0 (efficientFisherInfo f β₀ c₀ hf_mem)⁻¹) P') :
    let _ : ∀ n : ℕ, IsProbabilityMeasure (P (n + 1)) := fun n ↦
      isProbabilityMeasure_of_assumptionA4 hA1 hA4 (Nat.succ_pos n)
    TendstoInDistribution (fun (n : ℕ) ω ↦ √((n + 1 : ℕ) : ℝ) • (βHat (n + 1) ω - β₀))
      atTop Z (fun n ↦ P (n + 1)) P' := by
  let _ : ∀ n : ℕ, IsProbabilityMeasure (P (n + 1)) := fun n ↦
    isProbabilityMeasure_of_assumptionA4 hA1 hA4 (Nat.succ_pos n)
  obtain ⟨hindep, hlaw, hβHat_meas, _⟩ := assumptionA4_iff.mp hA4
  have hcov : ∀ a b : Fin p, (efficientFisherInfo f β₀ c₀ hf_mem)⁻¹ a b =
      ∫ y, (efficientInfluenceFun f β₀ c₀ hf_mem y).ofLp a *
        (efficientInfluenceFun f β₀ c₀ hf_mem y).ofLp b ∂jointMeasure f β₀ c₀ := fun a b ↦ by
    rw [← covMatrix_map_efficientInfluenceFun_eq_inv hA1 hA2 hA3,
      covMatrix_efficientInfluenceFun_entry hA1 hA2 hf_mem a b]
  have hclt := tendstoInDistribution_iid_row (hindep := hindep) (hlaw := hlaw)
    (measurable_efficientInfluenceFun f β₀ c₀ hf_mem)
    (memLp_efficientInfluenceFun f β₀ c₀ hf_mem)
    (integral_efficientInfluenceFun_eq_zero hA1 hA2 hf_mem)
    (assumptionA3_iff_efficientFisherInfo_posDef.mp hA3).inv.posSemidef hcov hZ
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hclt
    (fun n ↦ ((hβHat_meas (n + 1)).sub_const β₀).const_smul (√((n + 1 : ℕ) : ℝ))) fun η hη ↦ ?_
  simpa only [dist_eq_norm] using (tendsto_add_atTop_iff_nat 1).mpr
    (tendsto_measureReal_norm_smul_sub_eq_sum_efficientInfluenceFun hA1 hA2 hA3 hA4 hη)

/-- Linear-functional specialization of Theorem 1: `√N (lam' βHat - lam' β₀)` converges in
distribution to `N(0, ‖ν*‖²)` where `ν* = rieszScoreRep f β₀ c₀ hf_mem lam`. -/
theorem tendstoInDistribution_sqrt_mul_linearParamFunctional_sub (lam : EuclideanSpace ℝ (Fin p))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z1 : Ω' → ℝ}
    (hZ1 : HasLaw Z1
      (gaussianReal 0 ⟨fisherNorm f β₀ c₀ (rieszScoreRep f β₀ c₀ hf_mem lam) ^ 2, sq_nonneg _⟩)
      P') :
    let _ : ∀ n : ℕ, IsProbabilityMeasure (P (n + 1)) := fun n ↦
      isProbabilityMeasure_of_assumptionA4 hA1 hA4 (Nat.succ_pos n)
    TendstoInDistribution (fun (n : ℕ) ω ↦ √((n + 1 : ℕ) : ℝ) *
        (linearParamFunctional lam (βHat (n + 1) ω) - linearParamFunctional lam β₀))
      atTop Z1 (fun n ↦ P (n + 1)) P' := by
  let _ : ∀ n : ℕ, IsProbabilityMeasure (P (n + 1)) := fun n ↦
    isProbabilityMeasure_of_assumptionA4 hA1 hA4 (Nat.succ_pos n)
  let S := (efficientFisherInfo f β₀ c₀ hf_mem)⁻¹
  have hS : S.PosSemidef := (assumptionA3_iff_efficientFisherInfo_posDef.mp hA3).inv.posSemidef
  have hproj := (tendstoInDistribution_sqrt_mul_sub hA1 hA2 hA3 hA4
    (HasLaw.id (μ := multivariateGaussian 0 S))).continuous_comp
    (g := fun v : EuclideanSpace ℝ (Fin p) ↦ ⟪v, lam⟫_ℝ) (continuous_id.inner continuous_const)
  have hvar_eq : (⟨lam.ofLp ⬝ᵥ S.mulVec lam.ofLp, hS.dotProduct_mulVec_nonneg lam.ofLp⟩ : ℝ≥0) =
      ⟨fisherNorm f β₀ c₀ (rieszScoreRep f β₀ c₀ hf_mem lam) ^ 2, sq_nonneg _⟩ :=
    NNReal.coe_injective (dotProduct_invInfo_eq_fisherNorm_sq hA3 lam)
  have hid_law : HasLaw (fun v : EuclideanSpace ℝ (Fin p) ↦ ⟪v, lam⟫_ℝ)
      (gaussianReal 0 ⟨fisherNorm f β₀ c₀ (rieszScoreRep f β₀ c₀ hf_mem lam) ^ 2, sq_nonneg _⟩)
      (multivariateGaussian 0 S) := by
    simpa [inner_zero_left, hvar_eq] using
      hasLaw_inner_right_multivariateGaussian hS (HasLaw.id (μ := multivariateGaussian 0 S)) lam
  have hpm : (⟨(multivariateGaussian 0 S).map (fun v ↦ ⟪v, lam⟫_ℝ), inferInstance⟩ :
      ProbabilityMeasure ℝ) = ⟨P'.map Z1, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (hid_law.map_eq.trans hZ1.map_eq.symm)
  rw [show (fun (n : ℕ) ω ↦ √((n + 1 : ℕ) : ℝ) *
      (linearParamFunctional lam (βHat (n + 1) ω) - linearParamFunctional lam β₀)) =
      fun n ↦ (fun v : EuclideanSpace ℝ (Fin p) ↦ ⟪v, lam⟫_ℝ) ∘
        fun ω ↦ √((n + 1 : ℕ) : ℝ) • (βHat (n + 1) ω - β₀) from by
    ext n ω; rw [linearParamFunctional_apply, linearParamFunctional_apply, Function.comp_apply,
      ← inner_sub_right, real_inner_comm, ← real_inner_smul_left, real_inner_comm]]
  exact ⟨hproj.forall_aemeasurable, hZ1.aemeasurable, hpm ▸ hproj.tendsto⟩

/-- Consistency in probability of `βHat` under Assumptions A1–A4 (`m ≥ 1`). -/
theorem tendsto_measureReal_norm_sub_ge_betaHat {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ ↦ (P N).real {ω | ε ≤ ‖βHat N ω - β₀‖}) atTop (𝓝 0) := by
  let _ : ∀ n : ℕ, IsProbabilityMeasure (P (n + 1)) := fun n ↦
    isProbabilityMeasure_of_assumptionA4 hA1 hA4 (Nat.succ_pos n)
  exact (tendsto_add_atTop_iff_nat 1).mp
    (tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
      (tendstoInDistribution_sqrt_mul_sub hA1 hA2 hA3 hA4
        (HasLaw.id (μ := multivariateGaussian 0 (efficientFisherInfo f β₀ c₀ hf_mem)⁻¹))) hε)

end CAN
end AsymptoticNormality

end Papers.arxiv_2401_17334

end
