module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Tornabene, Marco Veneroni,
   Giuseppe Savaré, "Generalized Wasserstein Barycenters", arXiv:2411.06838,
   https://arxiv.org/abs/2411.06838. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Measurable

/-!
# Generalized Wasserstein Barycenters: Foundational Definitions and Lower Bound

This module formalizes the foundational definitions, moment quantities, signed-measure
decompositions, the generalized Wasserstein barycenter energy functional `barycenterEnergy`, the
interaction term `interactionTerm`, the coercive quadratic lower bound of Lemma 4.1, and the
negative-total-weight unboundedness remark from Tornabene, Veneroni, and Savaré,
*Generalized Wasserstein Barycenters* (`arXiv:2411.06838v2`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2411_06838

private instance instFactOneLeTwo : Fact (1 ≤ (2 : ℝ≥0∞)) :=
  ⟨one_le_two⟩

section JordanDecomposition

variable {H : Type*} [MeasurableSpace H] [PseudoEMetricSpace H]

/-- The positive part `λ⁺` in the Hahn–Jordan decomposition of a signed Borel measure `λ` on
`𝒫₂(H)`. -/
def posPart (lam : SignedMeasure (TauCeti.WassersteinSpace 2 H)) :
    Measure (TauCeti.WassersteinSpace 2 H) :=
  lam.toJordanDecomposition.posPart

/-- Definitional unfolding lemma for `posPart`. -/
theorem posPart_def (lam : SignedMeasure (TauCeti.WassersteinSpace 2 H)) :
    posPart lam = lam.toJordanDecomposition.posPart := by
  unfold posPart
  rfl

/-- The positive part `λ⁺` of a signed measure on `𝒫₂(H)` is a finite measure. -/
instance instIsFiniteMeasurePosPart (lam : SignedMeasure (TauCeti.WassersteinSpace 2 H)) :
    IsFiniteMeasure (posPart lam) := by
  rw [posPart_def]
  exact lam.toJordanDecomposition.posPart_finite

/-- The negative part `λ⁻` in the Hahn–Jordan decomposition of a signed Borel measure `λ` on
`𝒫₂(H)`. -/
def negPart (lam : SignedMeasure (TauCeti.WassersteinSpace 2 H)) :
    Measure (TauCeti.WassersteinSpace 2 H) :=
  lam.toJordanDecomposition.negPart

/-- Definitional unfolding lemma for `negPart`. -/
theorem negPart_def (lam : SignedMeasure (TauCeti.WassersteinSpace 2 H)) :
    negPart lam = lam.toJordanDecomposition.negPart := by
  unfold negPart
  rfl

/-- The negative part `λ⁻` of a signed measure on `𝒫₂(H)` is a finite measure. -/
instance instIsFiniteMeasureNegPart (lam : SignedMeasure (TauCeti.WassersteinSpace 2 H)) :
    IsFiniteMeasure (negPart lam) := by
  rw [negPart_def]
  exact lam.toJordanDecomposition.negPart_finite

/-- The total variation measure `|λ| = λ⁺ + λ⁻` of a signed Borel measure `λ` on `𝒫₂(H)`. -/
def totalVariationMeasure (lam : SignedMeasure (TauCeti.WassersteinSpace 2 H)) :
    Measure (TauCeti.WassersteinSpace 2 H) :=
  posPart lam + negPart lam

/-- Definitional unfolding lemma for `totalVariationMeasure`. -/
theorem totalVariationMeasure_def (lam : SignedMeasure (TauCeti.WassersteinSpace 2 H)) :
    totalVariationMeasure lam = posPart lam + negPart lam := by
  unfold totalVariationMeasure
  rfl

/-- The total variation measure `|λ|` is a finite measure. -/
instance instIsFiniteMeasureTotalVariationMeasure
    (lam : SignedMeasure (TauCeti.WassersteinSpace 2 H)) :
    IsFiniteMeasure (totalVariationMeasure lam) := by
  rw [totalVariationMeasure_def]
  infer_instance

/-- The positive and negative parts of `λ` are mutually singular. -/
theorem posPart_mutuallySingular_negPart (lam : SignedMeasure (TauCeti.WassersteinSpace 2 H)) :
    posPart lam ⟂ₘ negPart lam := by
  rw [posPart_def, negPart_def]
  exact lam.toJordanDecomposition.mutuallySingular

/-- Jordan decomposition identity `λ⁺ - λ⁻ = λ` as signed measures. -/
@[simp]
theorem toSignedMeasure_posPart_sub_negPart
    (lam : SignedMeasure (TauCeti.WassersteinSpace 2 H)) :
    (posPart lam).toSignedMeasure - (negPart lam).toSignedMeasure = lam := by
  unfold posPart negPart
  exact lam.toSignedMeasure_toJordanDecomposition

/-- Integrability with respect to `|λ| = λ⁺ + λ⁻` is equivalent to integrability with respect
to both `λ⁺` and `λ⁻`. -/
theorem integrable_totalVariationMeasure_iff
    {f : TauCeti.WassersteinSpace 2 H → ℝ}
    {lam : SignedMeasure (TauCeti.WassersteinSpace 2 H)} :
    Integrable f (totalVariationMeasure lam) ↔
      Integrable f (posPart lam) ∧ Integrable f (negPart lam) := by
  rw [totalVariationMeasure_def]
  exact integrable_add_measure

/-- The integral with respect to `|λ| = λ⁺ + λ⁻` splits as the sum of the integrals with respect
to `λ⁺` and `λ⁻`. -/
theorem integral_totalVariationMeasure
    {f : TauCeti.WassersteinSpace 2 H → ℝ}
    {lam : SignedMeasure (TauCeti.WassersteinSpace 2 H)}
    (hf : Integrable f (totalVariationMeasure lam)) :
    ∫ ν, f ν ∂totalVariationMeasure lam =
      ∫ ν, f ν ∂posPart lam + ∫ ν, f ν ∂negPart lam := by
  have h := (integrable_totalVariationMeasure_iff).1 hf
  rw [totalVariationMeasure_def]
  exact integral_add_measure h.1 h.2

/-- The signed total mass `λ(𝒫₂(H)) = λ⁺(𝒫₂(H)) - λ⁻(𝒫₂(H))`. -/
def signedTotalMass (lam : SignedMeasure (TauCeti.WassersteinSpace 2 H)) : ℝ :=
  (posPart lam).real Set.univ - (negPart lam).real Set.univ

/-- Definitional unfolding lemma for `signedTotalMass`. -/
theorem signedTotalMass_def (lam : SignedMeasure (TauCeti.WassersteinSpace 2 H)) :
    signedTotalMass lam = (posPart lam).real Set.univ - (negPart lam).real Set.univ := by
  unfold signedTotalMass
  rfl

/-- `signedTotalMass lam` equals the signed measure evaluated on `Set.univ`. -/
@[simp]
theorem signedTotalMass_eq_apply_univ (lam : SignedMeasure (TauCeti.WassersteinSpace 2 H)) :
    signedTotalMass lam = lam Set.univ := by
  conv_rhs => rw [← toSignedMeasure_posPart_sub_negPart lam]
  rw [signedTotalMass_def, Measure.toSignedMeasure_sub_apply MeasurableSet.univ]

/-- The total variation mass `M(|λ|) = λ⁺(𝒫₂(H)) + λ⁻(𝒫₂(H))`. -/
def totalVariationMass (lam : SignedMeasure (TauCeti.WassersteinSpace 2 H)) : ℝ :=
  (posPart lam).real Set.univ + (negPart lam).real Set.univ

/-- Definitional unfolding lemma for `totalVariationMass`. -/
theorem totalVariationMass_def (lam : SignedMeasure (TauCeti.WassersteinSpace 2 H)) :
    totalVariationMass lam = (posPart lam).real Set.univ + (negPart lam).real Set.univ := by
  unfold totalVariationMass
  rfl

/-- `totalVariationMass lam` equals `(totalVariationMeasure lam).real Set.univ`. -/
@[simp]
theorem totalVariationMass_eq_real_univ
    (lam : SignedMeasure (TauCeti.WassersteinSpace 2 H)) :
    totalVariationMass lam = (totalVariationMeasure lam).real Set.univ := by
  rw [totalVariationMass_def, totalVariationMeasure_def, measureReal_add_apply]

/-- The total variation mass `M(|λ|)` is nonnegative. -/
theorem totalVariationMass_nonneg (lam : SignedMeasure (TauCeti.WassersteinSpace 2 H)) :
    0 ≤ totalVariationMass lam := by
  rw [totalVariationMass_def]
  exact add_nonneg measureReal_nonneg measureReal_nonneg

/-- If `λ(𝒫₂(H)) = 1`, then `M(|λ|) ≥ 1`. -/
theorem one_le_totalVariationMass_of_signedTotalMass_eq_one
    {lam : SignedMeasure (TauCeti.WassersteinSpace 2 H)} (hlam : signedTotalMass lam = 1) :
    1 ≤ totalVariationMass lam := by
  rw [signedTotalMass_def] at hlam
  rw [totalVariationMass_def]
  have hneg : 0 ≤ (negPart lam).real Set.univ := measureReal_nonneg
  linarith

end JordanDecomposition

section Moments

variable {H : Type*} [NormedAddCommGroup H] [MeasurableSpace H]

/-- The squared second moment `m₂²(μ) := ∫ x, ‖x‖² dμ(x)` of a probability measure `μ ∈ 𝒫₂(H)`. -/
def secondMomentSq (μ : TauCeti.WassersteinSpace 2 H) : ℝ :=
  ∫ x, ‖x‖ ^ 2 ∂((μ : ProbabilityMeasure H) : Measure H)

/-- Definitional unfolding lemma for `secondMomentSq`. -/
theorem secondMomentSq_def (μ : TauCeti.WassersteinSpace 2 H) :
    secondMomentSq μ = ∫ x, ‖x‖ ^ 2 ∂((μ : ProbabilityMeasure H) : Measure H) := by
  unfold secondMomentSq
  rfl

/-- The squared norm `x ↦ ‖x‖²` is integrable with respect to any `μ ∈ 𝒫₂(H)`. -/
theorem integrable_norm_sq [OpensMeasurableSpace H] [SecondCountableTopology H]
    (μ : TauCeti.WassersteinSpace 2 H) :
    Integrable (fun x : H ↦ ‖x‖ ^ 2) ((μ : ProbabilityMeasure H) : Measure H) :=
  (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).1 μ.hasFiniteMoment.memLp_id

/-- The squared second moment `m₂²(μ)` is nonnegative. -/
theorem secondMomentSq_nonneg (μ : TauCeti.WassersteinSpace 2 H) :
    0 ≤ secondMomentSq μ := by
  rw [secondMomentSq_def]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- The Dirac measure at `0` viewed as an element of `𝒫₂(H)`. -/
def zeroDirac [OpensMeasurableSpace H] : TauCeti.WassersteinSpace 2 H :=
  TauCeti.WassersteinSpace.mk (MeasureTheory.diracProba (0 : H))
    (TauCeti.hasFiniteMoment_dirac 2 0)

/-- Definitional unfolding lemma for `zeroDirac`. -/
theorem zeroDirac_def [OpensMeasurableSpace H] :
    (zeroDirac : TauCeti.WassersteinSpace 2 H) =
      TauCeti.WassersteinSpace.mk (MeasureTheory.diracProba (0 : H))
        (TauCeti.hasFiniteMoment_dirac 2 0) := by
  unfold zeroDirac
  rfl

/-- The underlying probability measure of `zeroDirac` is `diracProba 0`. -/
@[simp]
theorem coe_zeroDirac [OpensMeasurableSpace H] :
    ((zeroDirac : TauCeti.WassersteinSpace 2 H) : ProbabilityMeasure H) =
      MeasureTheory.diracProba (0 : H) := by
  unfold zeroDirac
  exact TauCeti.WassersteinSpace.coe_mk _ _

/-- The squared second moment of `zeroDirac` is zero. -/
@[simp]
theorem secondMomentSq_zeroDirac [OpensMeasurableSpace H] :
    secondMomentSq (zeroDirac : TauCeti.WassersteinSpace 2 H) = 0 := by
  rw [secondMomentSq_def, coe_zeroDirac]
  change ∫ x : H, ‖x‖ ^ 2 ∂Measure.dirac (0 : H) = 0
  rw [integral_dirac' (fun x : H ↦ ‖x‖ ^ 2) 0 (by fun_prop)]
  simp

/-- Identity `m₂²(μ) = W₂²(μ, δ₀)` relating the squared second moment to the 2-Wasserstein
distance from the Dirac mass at `0`. -/
theorem secondMomentSq_eq_dist_sq_dirac [BorelSpace H] [SecondCountableTopology H]
    [CompleteSpace H] (μ : TauCeti.WassersteinSpace 2 H) :
    secondMomentSq μ = dist μ zeroDirac ^ 2 := by
  let μm : Measure H := ((μ : ProbabilityMeasure H) : Measure H)
  let π : Measure (H × H) := μm.map (fun x : H ↦ (x, (0 : H)))
  have hπc : TauCeti.IsCoupling π μm (Measure.dirac (0 : H)) := by
    refine ⟨?_, ?_⟩
    · exact (Measure.fst_map_prodMk measurable_id' measurable_const).trans Measure.map_id
    · rw [Measure.snd_map_prodMk measurable_id' measurable_const, Measure.map_const,
        measure_univ, one_smul]
  have hπopt :
      TauCeti.IsOptimalCoupling (fun z : H × H ↦ edist z.1 z.2 ^ (2 : ℝ)) π μm
        (Measure.dirac (0 : H)) :=
    hπc.isOptimalCoupling_dirac_right
  have hzero_meas :
      (((zeroDirac : TauCeti.WassersteinSpace 2 H) : ProbabilityMeasure H) : Measure H) =
        Measure.dirac (0 : H) := by
    rw [coe_zeroDirac]
    rfl
  have hdist : dist μ zeroDirac ^ 2 = ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π := by
    have hopt' :
        TauCeti.IsOptimalCoupling (fun z : H × H ↦ edist z.1 z.2 ^ (2 : ℝ)) π
          ((μ : ProbabilityMeasure H) : Measure H)
          (((zeroDirac : TauCeti.WassersteinSpace 2 H) : ProbabilityMeasure H) : Measure H) := by
      simpa only [μm, hzero_meas] using hπopt
    exact TauCeti.WassersteinSpace.dist_sq_eq_integral (ν₀ := μ) (ν₁ := zeroDirac) hopt'
  rw [hdist, secondMomentSq_def]
  have hm : AEMeasurable (fun x : H ↦ (x, (0 : H))) μm :=
    (measurable_id.prodMk measurable_const).aemeasurable
  have hg : AEStronglyMeasurable (fun z : H × H ↦ ‖z.1 - z.2‖ ^ 2) π := by
    fun_prop
  dsimp only [μm, π]
  rw [integral_map hm hg]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp

/-- The total variation squared second moment `M₂²(|λ|) := ∫ m₂²(ν) d|λ|(ν)`. -/
def totalVariationSecondMomentSq (lam : SignedMeasure (TauCeti.WassersteinSpace 2 H)) : ℝ :=
  ∫ ν, secondMomentSq ν ∂totalVariationMeasure lam

/-- Definitional unfolding lemma for `totalVariationSecondMomentSq`. -/
theorem totalVariationSecondMomentSq_def
    (lam : SignedMeasure (TauCeti.WassersteinSpace 2 H)) :
    totalVariationSecondMomentSq lam = ∫ ν, secondMomentSq ν ∂totalVariationMeasure lam := by
  unfold totalVariationSecondMomentSq
  rfl

/-- The total variation squared second moment `M₂²(|λ|)` is nonnegative. -/
theorem totalVariationSecondMomentSq_nonneg
    (lam : SignedMeasure (TauCeti.WassersteinSpace 2 H)) :
    0 ≤ totalVariationSecondMomentSq lam := by
  rw [totalVariationSecondMomentSq_def]
  exact integral_nonneg fun ν ↦ secondMomentSq_nonneg ν

/-- The finite second-moment integrability condition `∫ m₂²(ν) d|λ|(ν) < ∞` on `λ`. -/
def HasFiniteSignedSecondMoment (lam : SignedMeasure (TauCeti.WassersteinSpace 2 H)) : Prop :=
  Integrable secondMomentSq (totalVariationMeasure lam)

/-- Characterization lemma for `HasFiniteSignedSecondMoment`. -/
theorem hasFiniteSignedSecondMoment_iff
    (lam : SignedMeasure (TauCeti.WassersteinSpace 2 H)) :
    HasFiniteSignedSecondMoment lam ↔ Integrable secondMomentSq (totalVariationMeasure lam) := by
  unfold HasFiniteSignedSecondMoment
  exact Iff.rfl

/-- Under `HasFiniteSignedSecondMoment lam`, `secondMomentSq` is integrable with respect to
`posPart lam`. -/
theorem HasFiniteSignedSecondMoment.integrable_posPart
    {lam : SignedMeasure (TauCeti.WassersteinSpace 2 H)}
    (h : HasFiniteSignedSecondMoment lam) :
    Integrable secondMomentSq (posPart lam) :=
  ((integrable_totalVariationMeasure_iff).1 ((hasFiniteSignedSecondMoment_iff lam).1 h)).1

/-- Under `HasFiniteSignedSecondMoment lam`, `secondMomentSq` is integrable with respect to
`negPart lam`. -/
theorem HasFiniteSignedSecondMoment.integrable_negPart
    {lam : SignedMeasure (TauCeti.WassersteinSpace 2 H)}
    (h : HasFiniteSignedSecondMoment lam) :
    Integrable secondMomentSq (negPart lam) :=
  ((integrable_totalVariationMeasure_iff).1 ((hasFiniteSignedSecondMoment_iff lam).1 h)).2

end Moments

section EnergyAndInteraction

variable {H : Type*} [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] [CompleteSpace H]

/-- The generalized Wasserstein barycenter energy functional
`ℰ(μ) = ∫ W₂²(μ, ν) dλ⁺(ν) - ∫ W₂²(μ, ν) dλ⁻(ν)`. -/
def barycenterEnergy (lam : SignedMeasure (TauCeti.WassersteinSpace 2 H))
    (μ : TauCeti.WassersteinSpace 2 H) : ℝ :=
  ∫ ν, dist μ ν ^ 2 ∂posPart lam - ∫ ν, dist μ ν ^ 2 ∂negPart lam

/-- Definitional unfolding lemma for `barycenterEnergy`. -/
theorem barycenterEnergy_def (lam : SignedMeasure (TauCeti.WassersteinSpace 2 H))
    (μ : TauCeti.WassersteinSpace 2 H) :
    barycenterEnergy lam μ =
      ∫ ν, dist μ ν ^ 2 ∂posPart lam - ∫ ν, dist μ ν ^ 2 ∂negPart lam := by
  unfold barycenterEnergy
  rfl

/-- The interaction term `ℛ(ν, μ) := W₂²(ν, μ) - m₂²(ν) - m₂²(μ)`. -/
def interactionTerm (ν μ : TauCeti.WassersteinSpace 2 H) : ℝ :=
  dist ν μ ^ 2 - secondMomentSq ν - secondMomentSq μ

/-- Definitional unfolding lemma for `interactionTerm`. -/
theorem interactionTerm_def (ν μ : TauCeti.WassersteinSpace 2 H) :
    interactionTerm ν μ = dist ν μ ^ 2 - secondMomentSq ν - secondMomentSq μ := by
  unfold interactionTerm
  rfl

/-- Symmetry of the interaction term: `ℛ(ν, μ) = ℛ(μ, ν)`. -/
theorem interactionTerm_comm (ν μ : TauCeti.WassersteinSpace 2 H) :
    interactionTerm ν μ = interactionTerm μ ν := by
  rw [interactionTerm_def, interactionTerm_def, dist_comm]
  ring

/-- Decomposition `W₂²(μ, ν) = m₂²(μ) + m₂²(ν) + ℛ(ν, μ)`. -/
theorem dist_sq_eq_secondMomentSq_add_interactionTerm (ν μ : TauCeti.WassersteinSpace 2 H) :
    dist μ ν ^ 2 = secondMomentSq μ + secondMomentSq ν + interactionTerm ν μ := by
  rw [interactionTerm_def, dist_comm]
  ring

/-- Triangle-inequality bound `W₂²(μ, ν) ≤ 2 m₂²(μ) + 2 m₂²(ν)`. -/
theorem dist_sq_le_two_mul_secondMomentSq_add
    (μ ν : TauCeti.WassersteinSpace 2 H) :
    dist μ ν ^ 2 ≤ 2 * secondMomentSq μ + 2 * secondMomentSq ν := by
  have htri : dist μ ν ≤ dist μ zeroDirac + dist ν zeroDirac := by
    calc dist μ ν ≤ dist μ zeroDirac + dist zeroDirac ν := dist_triangle μ zeroDirac ν
      _ = dist μ zeroDirac + dist ν zeroDirac := by rw [dist_comm zeroDirac ν]
  have hsq : dist μ ν ^ 2 ≤ (dist μ zeroDirac + dist ν zeroDirac) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg htri 2
  rw [secondMomentSq_eq_dist_sq_dirac μ, secondMomentSq_eq_dist_sq_dirac ν]
  nlinarith [sq_nonneg (dist μ zeroDirac - dist ν zeroDirac)]

/-- Under `HasFiniteSignedSecondMoment lam`, `ν ↦ dist μ ν ^ 2` is integrable with respect to
`posPart lam`. -/
theorem integrable_dist_sq_posPart
    {lam : SignedMeasure (TauCeti.WassersteinSpace 2 H)}
    (hlam : HasFiniteSignedSecondMoment lam) (μ : TauCeti.WassersteinSpace 2 H) :
    Integrable (fun ν ↦ dist μ ν ^ 2) (posPart lam) := by
  have hmeas : Measurable (fun ν : TauCeti.WassersteinSpace 2 H ↦ dist μ ν ^ 2) :=
    (TauCeti.WassersteinSpace.measurable_dist.comp
      (measurable_const.prodMk measurable_id)).pow_const 2
  refine ((integrable_const (2 * secondMomentSq μ)).add
    (hlam.integrable_posPart.const_mul 2)).mono' hmeas.aestronglyMeasurable
    (.of_forall fun ν ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact dist_sq_le_two_mul_secondMomentSq_add μ ν

/-- Under `HasFiniteSignedSecondMoment lam`, `ν ↦ dist μ ν ^ 2` is integrable with respect to
`negPart lam`. -/
theorem integrable_dist_sq_negPart
    {lam : SignedMeasure (TauCeti.WassersteinSpace 2 H)}
    (hlam : HasFiniteSignedSecondMoment lam) (μ : TauCeti.WassersteinSpace 2 H) :
    Integrable (fun ν ↦ dist μ ν ^ 2) (negPart lam) := by
  have hmeas : Measurable (fun ν : TauCeti.WassersteinSpace 2 H ↦ dist μ ν ^ 2) :=
    (TauCeti.WassersteinSpace.measurable_dist.comp
      (measurable_const.prodMk measurable_id)).pow_const 2
  refine ((integrable_const (2 * secondMomentSq μ)).add
    (hlam.integrable_negPart.const_mul 2)).mono' hmeas.aestronglyMeasurable
    (.of_forall fun ν ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact dist_sq_le_two_mul_secondMomentSq_add μ ν

/-- Under `HasFiniteSignedSecondMoment lam`, `ν ↦ interactionTerm ν μ` is integrable with respect
to `posPart lam`. -/
theorem integrable_interactionTerm_posPart
    {lam : SignedMeasure (TauCeti.WassersteinSpace 2 H)}
    (hlam : HasFiniteSignedSecondMoment lam) (μ : TauCeti.WassersteinSpace 2 H) :
    Integrable (fun ν ↦ interactionTerm ν μ) (posPart lam) := by
  have heq : (fun ν ↦ interactionTerm ν μ) =
      fun ν ↦ dist μ ν ^ 2 - secondMomentSq ν - secondMomentSq μ := by
    ext ν
    rw [interactionTerm_def, dist_comm]
  rw [heq]
  exact ((integrable_dist_sq_posPart hlam μ).sub hlam.integrable_posPart).sub
    (integrable_const (secondMomentSq μ))

/-- Under `HasFiniteSignedSecondMoment lam`, `ν ↦ interactionTerm ν μ` is integrable with respect
to `negPart lam`. -/
theorem integrable_interactionTerm_negPart
    {lam : SignedMeasure (TauCeti.WassersteinSpace 2 H)}
    (hlam : HasFiniteSignedSecondMoment lam) (μ : TauCeti.WassersteinSpace 2 H) :
    Integrable (fun ν ↦ interactionTerm ν μ) (negPart lam) := by
  have heq : (fun ν ↦ interactionTerm ν μ) =
      fun ν ↦ dist μ ν ^ 2 - secondMomentSq ν - secondMomentSq μ := by
    ext ν
    rw [interactionTerm_def, dist_comm]
  rw [heq]
  exact ((integrable_dist_sq_negPart hlam μ).sub hlam.integrable_negPart).sub
    (integrable_const (secondMomentSq μ))

/-- Expansion of the barycenter energy when `λ(𝒫₂(H)) = 1` and `M₂²(|λ|) < ∞`:
`ℰ(μ) = m₂²(μ) + ∫ (m₂²(ν) + ℛ(ν, μ)) dλ⁺(ν) - ∫ (m₂²(ν) + ℛ(ν, μ)) dλ⁻(ν)`. -/
theorem barycenterEnergy_eq_secondMomentSq_add_integral_interactionTerm
    {lam : SignedMeasure (TauCeti.WassersteinSpace 2 H)}
    (hmass : signedTotalMass lam = 1) (hlam : HasFiniteSignedSecondMoment lam)
    (μ : TauCeti.WassersteinSpace 2 H) :
    barycenterEnergy lam μ =
      secondMomentSq μ +
        (∫ ν, (secondMomentSq ν + interactionTerm ν μ) ∂posPart lam -
          ∫ ν, (secondMomentSq ν + interactionTerm ν μ) ∂negPart lam) := by
  have hpos_int :
      ∫ ν, dist μ ν ^ 2 ∂posPart lam =
        (posPart lam).real Set.univ * secondMomentSq μ +
          ∫ ν, (secondMomentSq ν + interactionTerm ν μ) ∂posPart lam := by
    have hfun :
        ∫ ν, dist μ ν ^ 2 ∂posPart lam =
          ∫ ν, (secondMomentSq μ + (secondMomentSq ν + interactionTerm ν μ)) ∂posPart lam := by
      refine integral_congr_ae (.of_forall fun ν ↦ ?_)
      linarith [dist_sq_eq_secondMomentSq_add_interactionTerm ν μ]
    have hg : Integrable (fun ν ↦ secondMomentSq ν + interactionTerm ν μ) (posPart lam) :=
      hlam.integrable_posPart.add (integrable_interactionTerm_posPart hlam μ)
    rw [hfun, integral_add (integrable_const _) hg, integral_const, smul_eq_mul]
  have hneg_int :
      ∫ ν, dist μ ν ^ 2 ∂negPart lam =
        (negPart lam).real Set.univ * secondMomentSq μ +
          ∫ ν, (secondMomentSq ν + interactionTerm ν μ) ∂negPart lam := by
    have hfun :
        ∫ ν, dist μ ν ^ 2 ∂negPart lam =
          ∫ ν, (secondMomentSq μ + (secondMomentSq ν + interactionTerm ν μ)) ∂negPart lam := by
      refine integral_congr_ae (.of_forall fun ν ↦ ?_)
      linarith [dist_sq_eq_secondMomentSq_add_interactionTerm ν μ]
    have hg : Integrable (fun ν ↦ secondMomentSq ν + interactionTerm ν μ) (negPart lam) :=
      hlam.integrable_negPart.add (integrable_interactionTerm_negPart hlam μ)
    rw [hfun, integral_add (integrable_const _) hg, integral_const, smul_eq_mul]
  rw [barycenterEnergy_def, hpos_int, hneg_int]
  have hmass' :
      ((posPart lam).real Set.univ - (negPart lam).real Set.univ) * secondMomentSq μ =
        secondMomentSq μ := by
    rw [← signedTotalMass_def, hmass, one_mul]
  linarith

end EnergyAndInteraction

section CouplingAndLowerBound

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] [MeasurableSpace H] [BorelSpace H]

omit [InnerProductSpace ℝ H] in
/-- Existence of an optimal quadratic transport plan between any two measures `ν, μ ∈ 𝒫₂(H)`. -/
theorem exists_isOptimalCoupling_sq (ν μ : TauCeti.WassersteinSpace 2 H) :
    ∃ γ : Measure (H × H),
      TauCeti.IsOptimalCoupling (fun z : H × H ↦ edist z.1 z.2 ^ (2 : ℝ)) γ
        ((ν : ProbabilityMeasure H) : Measure H)
        ((μ : ProbabilityMeasure H) : Measure H) :=
  TauCeti.exists_isOptimalCoupling_edist_rpow
    ((ν : ProbabilityMeasure H) : Measure H) ((μ : ProbabilityMeasure H) : Measure H) 2

omit [InnerProductSpace ℝ H] in
private theorem integrable_fst_norm_sq_of_isCoupling {ν μ : TauCeti.WassersteinSpace 2 H}
    {γ : Measure (H × H)}
    (hγ : TauCeti.IsCoupling γ ((ν : ProbabilityMeasure H) : Measure H)
      ((μ : ProbabilityMeasure H) : Measure H)) :
    Integrable (fun z : H × H ↦ ‖z.1‖ ^ 2) γ :=
  hγ.integrable_comp_fst (integrable_norm_sq ν)

omit [InnerProductSpace ℝ H] in
private theorem integrable_snd_norm_sq_of_isCoupling {ν μ : TauCeti.WassersteinSpace 2 H}
    {γ : Measure (H × H)}
    (hγ : TauCeti.IsCoupling γ ((ν : ProbabilityMeasure H) : Measure H)
      ((μ : ProbabilityMeasure H) : Measure H)) :
    Integrable (fun z : H × H ↦ ‖z.2‖ ^ 2) γ :=
  hγ.integrable_comp_snd (integrable_norm_sq μ)

omit [InnerProductSpace ℝ H] in
private theorem integral_fst_norm_sq_of_isCoupling {ν μ : TauCeti.WassersteinSpace 2 H}
    {γ : Measure (H × H)}
    (hγ : TauCeti.IsCoupling γ ((ν : ProbabilityMeasure H) : Measure H)
      ((μ : ProbabilityMeasure H) : Measure H)) :
    ∫ z, ‖z.1‖ ^ 2 ∂γ = secondMomentSq ν := by
  rw [hγ.integral_comp_fst (f := fun x : H ↦ ‖x‖ ^ 2) (by fun_prop), secondMomentSq_def]

omit [InnerProductSpace ℝ H] in
private theorem integral_snd_norm_sq_of_isCoupling {ν μ : TauCeti.WassersteinSpace 2 H}
    {γ : Measure (H × H)}
    (hγ : TauCeti.IsCoupling γ ((ν : ProbabilityMeasure H) : Measure H)
      ((μ : ProbabilityMeasure H) : Measure H)) :
    ∫ z, ‖z.2‖ ^ 2 ∂γ = secondMomentSq μ := by
  rw [hγ.integral_comp_snd (f := fun y : H ↦ ‖y‖ ^ 2) (by fun_prop), secondMomentSq_def]

private theorem integrable_neg_two_inner_of_isCoupling {ν μ : TauCeti.WassersteinSpace 2 H}
    {γ : Measure (H × H)}
    (hγ : TauCeti.IsCoupling γ ((ν : ProbabilityMeasure H) : Measure H)
      ((μ : ProbabilityMeasure H) : Measure H)) :
    Integrable (fun z : H × H ↦ -2 * ⟪z.1, z.2⟫) γ := by
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have hsub : Integrable (fun z : H × H ↦ ‖z.1 - z.2‖ ^ 2) γ :=
    TauCeti.integrable_norm_sub_sq_of_hasFiniteMoment (hγ.fst_eq ▸ ν.hasFiniteMoment)
      (hγ.snd_eq ▸ μ.hasFiniteMoment)
  have heq : (fun z : H × H ↦ -2 * ⟪z.1, z.2⟫) =
      fun z ↦ ‖z.1 - z.2‖ ^ 2 - ‖z.1‖ ^ 2 - ‖z.2‖ ^ 2 := by
    ext z
    rw [norm_sub_sq_real]
    ring
  rw [heq]
  exact (hsub.sub (integrable_fst_norm_sq_of_isCoupling hγ)).sub
    (integrable_snd_norm_sq_of_isCoupling hγ)

private theorem integral_neg_two_inner_eq_of_isCoupling {ν μ : TauCeti.WassersteinSpace 2 H}
    {γ : Measure (H × H)}
    (hγ : TauCeti.IsCoupling γ ((ν : ProbabilityMeasure H) : Measure H)
      ((μ : ProbabilityMeasure H) : Measure H)) :
    ∫ z, (-2 * ⟪z.1, z.2⟫) ∂γ =
      ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ - secondMomentSq ν - secondMomentSq μ := by
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have hsub : Integrable (fun z : H × H ↦ ‖z.1 - z.2‖ ^ 2) γ :=
    TauCeti.integrable_norm_sub_sq_of_hasFiniteMoment (hγ.fst_eq ▸ ν.hasFiniteMoment)
      (hγ.snd_eq ▸ μ.hasFiniteMoment)
  have h1 := integrable_fst_norm_sq_of_isCoupling hγ
  have h2 := integrable_snd_norm_sq_of_isCoupling hγ
  have hcongr :
      ∫ z, (-2 * ⟪z.1, z.2⟫) ∂γ =
        ∫ z, ((‖z.1 - z.2‖ ^ 2 - ‖z.1‖ ^ 2) - ‖z.2‖ ^ 2) ∂γ := by
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    rw [norm_sub_sq_real]
    ring
  have h12 : Integrable (fun z : H × H ↦ ‖z.1 - z.2‖ ^ 2 - ‖z.1‖ ^ 2) γ := hsub.sub h1
  rw [hcongr, integral_sub h12 h2, integral_sub hsub h1,
    integral_fst_norm_sq_of_isCoupling hγ, integral_snd_norm_sq_of_isCoupling hγ]

/-- For any coupling `γ` between `ν` and `μ`, `ℛ(ν, μ) ≤ ∫ (-2 ⟪x, y⟫) dγ(x, y)`. -/
theorem interactionTerm_le_integral_neg_two_inner {ν μ : TauCeti.WassersteinSpace 2 H}
    {γ : Measure (H × H)}
    (hγ : TauCeti.IsCoupling γ ((ν : ProbabilityMeasure H) : Measure H)
      ((μ : ProbabilityMeasure H) : Measure H)) :
    interactionTerm ν μ ≤ ∫ z, (-2 * ⟪z.1, z.2⟫) ∂γ := by
  rw [interactionTerm_def, integral_neg_two_inner_eq_of_isCoupling hγ]
  linarith [TauCeti.WassersteinSpace.dist_sq_le_integral (ν₀ := ν) (ν₁ := μ) hγ]

/-- For any optimal coupling `γ` between `ν` and `μ`, `ℛ(ν, μ) = ∫ (-2 ⟪x, y⟫) dγ(x, y)`. -/
theorem interactionTerm_eq_integral_neg_two_inner {ν μ : TauCeti.WassersteinSpace 2 H}
    {γ : Measure (H × H)}
    (hγ : TauCeti.IsOptimalCoupling (fun z : H × H ↦ edist z.1 z.2 ^ (2 : ℝ)) γ
      ((ν : ProbabilityMeasure H) : Measure H)
      ((μ : ProbabilityMeasure H) : Measure H)) :
    interactionTerm ν μ = ∫ z, (-2 * ⟪z.1, z.2⟫) ∂γ := by
  rw [interactionTerm_def, integral_neg_two_inner_eq_of_isCoupling hγ.toIsCoupling,
    TauCeti.WassersteinSpace.dist_sq_eq_integral (ν₀ := ν) (ν₁ := μ) hγ]

/-- Bound `|ℛ(ν, μ)| ≤ m₂²(ν) + m₂²(μ)`. -/
theorem abs_interactionTerm_le (ν μ : TauCeti.WassersteinSpace 2 H) :
    |interactionTerm ν μ| ≤ secondMomentSq ν + secondMomentSq μ := by
  obtain ⟨γ, hγ⟩ := exists_isOptimalCoupling_sq ν μ
  rw [interactionTerm_eq_integral_neg_two_inner hγ]
  have h1 := integrable_fst_norm_sq_of_isCoupling hγ.toIsCoupling
  have h2 := integrable_snd_norm_sq_of_isCoupling hγ.toIsCoupling
  have hnorm : |∫ z, (-2 * ⟪z.1, z.2⟫) ∂γ| ≤ ∫ z, ‖-2 * ⟪z.1, z.2⟫‖ ∂γ := by
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun z : H × H ↦ -2 * ⟪z.1, z.2⟫)
  calc |∫ z, (-2 * ⟪z.1, z.2⟫) ∂γ|
      ≤ ∫ z, ‖-2 * ⟪z.1, z.2⟫‖ ∂γ := hnorm
    _ ≤ ∫ z, (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ∂γ := by
        refine integral_mono (integrable_neg_two_inner_of_isCoupling hγ.toIsCoupling).norm
          (h1.add h2) fun z ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_neg, Nat.abs_ofNat]
        have hcs : |⟪z.1, z.2⟫| ≤ ‖z.1‖ * ‖z.2‖ := abs_real_inner_le_norm z.1 z.2
        nlinarith [sq_nonneg (‖z.1‖ - ‖z.2‖)]
    _ = secondMomentSq ν + secondMomentSq μ := by
        rw [integral_add h1 h2, integral_fst_norm_sq_of_isCoupling hγ.toIsCoupling,
          integral_snd_norm_sq_of_isCoupling hγ.toIsCoupling]

/-- Young-type estimate `|W₂²(μ, ν) - m₂²(μ)| ≤ m₂²(μ) / δ + (1 + δ) m₂²(ν)` for `δ > 0`. -/
theorem abs_interactionTerm_le_young (μ ν : TauCeti.WassersteinSpace 2 H)
    {δ : ℝ} (hδ : 0 < δ) :
    |dist μ ν ^ 2 - secondMomentSq μ| ≤
      secondMomentSq μ / δ + (1 + δ) * secondMomentSq ν := by
  obtain ⟨γ, hγ⟩ := exists_isOptimalCoupling_sq μ ν
  have hsplit : dist μ ν ^ 2 - secondMomentSq μ = secondMomentSq ν + interactionTerm μ ν := by
    rw [dist_sq_eq_secondMomentSq_add_interactionTerm ν μ, interactionTerm_comm]
    ring
  have habs : |dist μ ν ^ 2 - secondMomentSq μ| ≤
      secondMomentSq ν + |interactionTerm μ ν| := by
    rw [hsplit]
    calc |secondMomentSq ν + interactionTerm μ ν|
        ≤ |secondMomentSq ν| + |interactionTerm μ ν| := abs_add_le _ _
      _ = secondMomentSq ν + |interactionTerm μ ν| := by
          rw [abs_of_nonneg (secondMomentSq_nonneg ν)]
  have h1 := integrable_fst_norm_sq_of_isCoupling hγ.toIsCoupling
  have h2 := integrable_snd_norm_sq_of_isCoupling hγ.toIsCoupling
  have hnorm : |∫ z, (-2 * ⟪z.1, z.2⟫) ∂γ| ≤ ∫ z, ‖-2 * ⟪z.1, z.2⟫‖ ∂γ := by
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun z : H × H ↦ -2 * ⟪z.1, z.2⟫)
  have hinter : |interactionTerm μ ν| ≤ secondMomentSq μ / δ + δ * secondMomentSq ν := by
    rw [interactionTerm_eq_integral_neg_two_inner hγ]
    calc |∫ z, (-2 * ⟪z.1, z.2⟫) ∂γ|
        ≤ ∫ z, ‖-2 * ⟪z.1, z.2⟫‖ ∂γ := hnorm
      _ ≤ ∫ z, (‖z.1‖ ^ 2 / δ + δ * ‖z.2‖ ^ 2) ∂γ := by
          refine integral_mono (integrable_neg_two_inner_of_isCoupling hγ.toIsCoupling).norm
            ((h1.div_const δ).add (h2.const_mul δ)) fun z ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_neg, Nat.abs_ofNat]
          have hcs : |⟪z.1, z.2⟫| ≤ ‖z.1‖ * ‖z.2‖ := abs_real_inner_le_norm z.1 z.2
          have hyoung : 2 * (‖z.1‖ * ‖z.2‖) ≤ ‖z.1‖ ^ 2 / δ + δ * ‖z.2‖ ^ 2 := by
            rw [div_add' _ _ _ hδ.ne', le_div_iff₀ hδ]
            nlinarith [sq_nonneg (‖z.1‖ - δ * ‖z.2‖)]
          linarith
      _ = secondMomentSq μ / δ + δ * secondMomentSq ν := by
          rw [integral_add (h1.div_const δ) (h2.const_mul δ), integral_div, integral_const_mul,
            integral_fst_norm_sq_of_isCoupling hγ.toIsCoupling,
            integral_snd_norm_sq_of_isCoupling hγ.toIsCoupling]
  linarith

/-- **Lemma 4.1** (Lower bound on the generalized barycenter energy): if `λ(𝒫₂(H)) = 1` and
`M₂²(|λ|) < ∞`, then for every `μ ∈ 𝒫₂(H)`,
`ℰ(μ) ≥ (1 / 2) m₂²(μ) - (1 + 2 M(|λ|)) M₂²(|λ|)`. -/
theorem lower_bound_barycenterEnergy
    {lam : SignedMeasure (TauCeti.WassersteinSpace 2 H)}
    (hmass : signedTotalMass lam = 1) (hlam : HasFiniteSignedSecondMoment lam)
    (μ : TauCeti.WassersteinSpace 2 H) :
    (1 / 2 : ℝ) * secondMomentSq μ -
        (1 + 2 * totalVariationMass lam) * totalVariationSecondMomentSq lam ≤
      barycenterEnergy lam μ := by
  have hM1 : 1 ≤ totalVariationMass lam :=
    one_le_totalVariationMass_of_signedTotalMass_eq_one hmass
  have hMpos : 0 < totalVariationMass lam := zero_lt_one.trans_le hM1
  set δ : ℝ := 2 * totalVariationMass lam
  have hδ : 0 < δ := by positivity
  have hpos_int :
      ∫ ν, dist μ ν ^ 2 ∂posPart lam =
        (posPart lam).real Set.univ * secondMomentSq μ +
          ∫ ν, (dist μ ν ^ 2 - secondMomentSq μ) ∂posPart lam := by
    have hfun :
        ∫ ν, dist μ ν ^ 2 ∂posPart lam =
          ∫ ν, (secondMomentSq μ + (dist μ ν ^ 2 - secondMomentSq μ)) ∂posPart lam := by
      refine integral_congr_ae (.of_forall fun _ ↦ ?_)
      ring
    have hg : Integrable (fun ν ↦ dist μ ν ^ 2 - secondMomentSq μ) (posPart lam) :=
      (integrable_dist_sq_posPart hlam μ).sub (integrable_const _)
    rw [hfun, integral_add (integrable_const _) hg, integral_const, smul_eq_mul]
  have hneg_int :
      ∫ ν, dist μ ν ^ 2 ∂negPart lam =
        (negPart lam).real Set.univ * secondMomentSq μ +
          ∫ ν, (dist μ ν ^ 2 - secondMomentSq μ) ∂negPart lam := by
    have hfun :
        ∫ ν, dist μ ν ^ 2 ∂negPart lam =
          ∫ ν, (secondMomentSq μ + (dist μ ν ^ 2 - secondMomentSq μ)) ∂negPart lam := by
      refine integral_congr_ae (.of_forall fun _ ↦ ?_)
      ring
    have hg : Integrable (fun ν ↦ dist μ ν ^ 2 - secondMomentSq μ) (negPart lam) :=
      (integrable_dist_sq_negPart hlam μ).sub (integrable_const _)
    rw [hfun, integral_add (integrable_const _) hg, integral_const, smul_eq_mul]
  have hdecomp :
      barycenterEnergy lam μ =
        secondMomentSq μ +
          (∫ ν, (dist μ ν ^ 2 - secondMomentSq μ) ∂posPart lam -
            ∫ ν, (dist μ ν ^ 2 - secondMomentSq μ) ∂negPart lam) := by
    rw [barycenterEnergy_def, hpos_int, hneg_int]
    have hmass' :
        ((posPart lam).real Set.univ - (negPart lam).real Set.univ) * secondMomentSq μ =
          secondMomentSq μ := by
      rw [← signedTotalMass_def, hmass, one_mul]
    linarith
  have htv_int :
      Integrable (fun ν ↦ |dist μ ν ^ 2 - secondMomentSq μ|) (totalVariationMeasure lam) := by
    rw [integrable_totalVariationMeasure_iff]
    exact ⟨((integrable_dist_sq_posPart hlam μ).sub (integrable_const _)).abs,
      ((integrable_dist_sq_negPart hlam μ).sub (integrable_const _)).abs⟩
  have hsigned_bound :
      -(∫ ν, |dist μ ν ^ 2 - secondMomentSq μ| ∂totalVariationMeasure lam) ≤
        ∫ ν, (dist μ ν ^ 2 - secondMomentSq μ) ∂posPart lam -
          ∫ ν, (dist μ ν ^ 2 - secondMomentSq μ) ∂negPart lam := by
    rw [integral_totalVariationMeasure htv_int]
    have h1 : -(∫ ν, |dist μ ν ^ 2 - secondMomentSq μ| ∂posPart lam) ≤
        ∫ ν, (dist μ ν ^ 2 - secondMomentSq μ) ∂posPart lam := by
      have habs : |∫ ν, (dist μ ν ^ 2 - secondMomentSq μ) ∂posPart lam| ≤
          ∫ ν, |dist μ ν ^ 2 - secondMomentSq μ| ∂posPart lam := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun ν ↦ dist μ ν ^ 2 - secondMomentSq μ)
      exact (abs_le.1 habs).1
    have h2 : ∫ ν, (dist μ ν ^ 2 - secondMomentSq μ) ∂negPart lam ≤
        ∫ ν, |dist μ ν ^ 2 - secondMomentSq μ| ∂negPart lam := by
      have habs : |∫ ν, (dist μ ν ^ 2 - secondMomentSq μ) ∂negPart lam| ≤
          ∫ ν, |dist μ ν ^ 2 - secondMomentSq μ| ∂negPart lam := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun ν ↦ dist μ ν ^ 2 - secondMomentSq μ)
      exact (abs_le.1 habs).2
    linarith
  have hyoung_int :
      ∫ ν, |dist μ ν ^ 2 - secondMomentSq μ| ∂totalVariationMeasure lam ≤
        totalVariationMass lam * (secondMomentSq μ / δ) +
          (1 + δ) * totalVariationSecondMomentSq lam := by
    have hrhs_int :
        Integrable (fun ν ↦ secondMomentSq μ / δ + (1 + δ) * secondMomentSq ν)
          (totalVariationMeasure lam) :=
      (integrable_const _).add (hlam.const_mul (1 + δ))
    calc ∫ ν, |dist μ ν ^ 2 - secondMomentSq μ| ∂totalVariationMeasure lam
        ≤ ∫ ν, (secondMomentSq μ / δ + (1 + δ) * secondMomentSq ν)
            ∂totalVariationMeasure lam :=
          integral_mono htv_int hrhs_int fun ν ↦ abs_interactionTerm_le_young μ ν hδ
      _ = totalVariationMass lam * (secondMomentSq μ / δ) +
            (1 + δ) * totalVariationSecondMomentSq lam := by
          rw [integral_add (integrable_const _) (hlam.const_mul (1 + δ)), integral_const,
            smul_eq_mul, ← totalVariationMass_eq_real_univ, integral_const_mul,
            ← totalVariationSecondMomentSq_def]
  have hcancel :
      totalVariationMass lam * (secondMomentSq μ / δ) = (1 / 2 : ℝ) * secondMomentSq μ := by
    dsimp [δ]
    field_simp [hMpos.ne']
  linarith

end CouplingAndLowerBound

section NegativeTotalWeightRemark

/-- Remark in Section 1: in the discrete setting on a nontrivial normed space `H`, if the
weights `w : ι → ℝ` over a finite index set `s : Finset ι` have negative sum `∑ i ∈ s, w i < 0`,
then the discrete quadratic energy `x ↦ ∑ i ∈ s, w i * ‖x - x₀ i‖ ^ 2` is not bounded below on `H`.
-/
theorem not_bddBelow_sum_norm_sq_of_sum_neg
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [Nontrivial H]
    {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x₀ : ι → H)
    (hw : ∑ i ∈ s, w i < 0) :
    ¬ BddBelow (Set.range fun x : H ↦ ∑ i ∈ s, w i * ‖x - x₀ i‖ ^ 2) := by
  rintro ⟨M, hM⟩
  obtain ⟨u, hu⟩ := exists_ne (0 : H)
  have hunorm : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  let v : H := ‖u‖⁻¹ • u
  have hv : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (norm_nonneg u)),
      inv_mul_cancel₀ hunorm]
  set S : ℝ := ∑ i ∈ s, w i
  set K : ℝ := ∑ i ∈ s, |w i| * (‖x₀ i‖ * (2 + ‖x₀ i‖))
  have hK : 0 ≤ K := Finset.sum_nonneg fun i _ ↦ by positivity
  set t : ℝ := max 1 ((K + |M| + 1) / (-S))
  have ht1 : 1 ≤ t := le_max_left _ _
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  have htS : (K + |M| + 1) / (-S) ≤ t := le_max_right _ _
  have hmul : K + |M| + 1 ≤ (-S) * t := by
    have hnegS : 0 < -S := neg_pos.2 hw
    have := (div_le_iff₀ hnegS).1 htS
    linarith
  have hdiff (i : ι) : |‖t • v - x₀ i‖ ^ 2 - t ^ 2| ≤ ‖x₀ i‖ * (2 + ‖x₀ i‖) * t := by
    have htv : ‖t • v‖ = t := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0, hv, mul_one]
    have hlow : -‖x₀ i‖ ≤ ‖t • v - x₀ i‖ - t := by
      have h1 := norm_sub_norm_le (t • v) (x₀ i)
      rw [htv] at h1
      linarith
    have hhigh : ‖t • v - x₀ i‖ - t ≤ ‖x₀ i‖ := by
      have h1 := norm_sub_le (t • v) (x₀ i)
      rw [htv] at h1
      linarith
    have habs1 : |‖t • v - x₀ i‖ - t| ≤ ‖x₀ i‖ := abs_le.2 ⟨hlow, hhigh⟩
    have hsum_nonneg : 0 ≤ ‖t • v - x₀ i‖ + t := by positivity
    have hsum_le : ‖t • v - x₀ i‖ + t ≤ (2 + ‖x₀ i‖) * t := by
      have h1 := norm_sub_le (t • v) (x₀ i)
      rw [htv] at h1
      have : ‖x₀ i‖ ≤ ‖x₀ i‖ * t := le_mul_of_one_le_right (norm_nonneg _) ht1
      linarith
    have hfac : ‖t • v - x₀ i‖ ^ 2 - t ^ 2 =
        (‖t • v - x₀ i‖ - t) * (‖t • v - x₀ i‖ + t) := by ring
    rw [hfac, abs_mul, abs_of_nonneg hsum_nonneg]
    calc |‖t • v - x₀ i‖ - t| * (‖t • v - x₀ i‖ + t)
        ≤ ‖x₀ i‖ * ((2 + ‖x₀ i‖) * t) :=
          mul_le_mul habs1 hsum_le hsum_nonneg (norm_nonneg _)
      _ = ‖x₀ i‖ * (2 + ‖x₀ i‖) * t := by ring
  have hval : ∑ i ∈ s, w i * ‖t • v - x₀ i‖ ^ 2 ≤ S * t ^ 2 + K * t := by
    have hsplit : ∑ i ∈ s, w i * ‖t • v - x₀ i‖ ^ 2 =
        S * t ^ 2 + ∑ i ∈ s, w i * (‖t • v - x₀ i‖ ^ 2 - t ^ 2) := by
      dsimp [S]
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hsplit]
    have hrem : ∑ i ∈ s, w i * (‖t • v - x₀ i‖ ^ 2 - t ^ 2) ≤ K * t := by
      dsimp [K]
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      calc w i * (‖t • v - x₀ i‖ ^ 2 - t ^ 2)
          ≤ |w i * (‖t • v - x₀ i‖ ^ 2 - t ^ 2)| := le_abs_self _
        _ = |w i| * |‖t • v - x₀ i‖ ^ 2 - t ^ 2| := abs_mul _ _
        _ ≤ |w i| * (‖x₀ i‖ * (2 + ‖x₀ i‖) * t) :=
            mul_le_mul_of_nonneg_left (hdiff i) (abs_nonneg _)
        _ = |w i| * (‖x₀ i‖ * (2 + ‖x₀ i‖)) * t := by ring
    linarith
  have hMle : M ≤ ∑ i ∈ s, w i * ‖t • v - x₀ i‖ ^ 2 := hM ⟨t • v, rfl⟩
  have hMabs : -|M| ≤ M := neg_abs_le M
  have h1 : S * t + K ≤ -|M| - 1 := by linarith
  have hnonpos : S * t + K ≤ 0 := by linarith [abs_nonneg M]
  have h2 : t * (S * t + K) ≤ 1 * (-|M| - 1) := by
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 ht1) hnonpos]
  linarith

end NegativeTotalWeightRemark

end Papers.arxiv_2411_06838
