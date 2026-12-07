module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anuj Abhishek, Thilo Strauss, Taufiquar
   Khan, "Simultaneous Estimation of Piecewise Constant Coefficients in Elliptic PDEs via
   Bayesian Level-Set Methods", arXiv:2404.11552 (v2), https://arxiv.org/abs/2404.11552.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FDivergence.Basic
public import PaperLib.Statistics.Bayesian.GibbsStability
public import Papers.arxiv_2404_11552.ForwardPotential
public import Papers.arxiv_2404_11552.GaussianLevelSet
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.MetricSpace.Polish
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Bayesian Posterior Measure, Theorem 1.1 Bridge, and Hellinger–Lipschitz Stability

This module completes Section 5 of the paper:
1. Almost-everywhere measurability of `levelSetForwardMapG` and `potentialPhi` (individually
   and jointly) from `lemma_5_1_part2` and `IsGδ.setOfPred_continuousAt`.
2. Partition function bounds $0 < \exp(-K(\rho)) \le Z(y) \le 1$ (Eq. (5.12)).
3. Posterior measure `posteriorMeasure`, probability normalization, absolute continuity, and the
   Radon–Nikodym derivative formula (Eq. (5.8)).
4. Equivalence of stacked i.i.d. experiment noise with `blockDiagCov` (Eqs. (2.6)–(2.7)), joint
   almost-sure continuity of $\Phi(u_1, u_2; y)$ (Eq. (5.11)), and the Theorem 1.1
   (`condDistrib`) bridge for Eq. (5.1).
5. Hellinger–Lipschitz stability of `posteriorMeasure` (Theorem 5.2, Eq. (5.9)) and pushforward
   prior and posterior measures on admissible parameters in $L^2(\Omega)^2$ via
   $f$-divergence data processing.
6. Concrete non-vacuous joint instantiation on `unitDiscElectrodeDomain` and
   `affineFieldGaussianPrior`.

## Main declarations

* `Papers.«arxiv-2404.11552».aemeasurable_levelSetForwardMapG`,
  `Papers.«arxiv-2404.11552».aemeasurable_potentialPhi`,
  `Papers.«arxiv-2404.11552».aemeasurable_uncurry_potentialPhi`: $\mu^0$- and
  $(\mu^0 \times \mathbb{Q}_0)$-almost-everywhere measurability of $G$ and $\Phi$.
* `Papers.«arxiv-2404.11552».partitionZ_bounds`,
  `Papers.«arxiv-2404.11552».partitionZ_pos_and_le_one`: positivity and bounds on $Z(y)$.
* `Papers.«arxiv-2404.11552».posteriorMeasure`,
  `Papers.«arxiv-2404.11552».rnDeriv_posteriorMeasure`: Bayesian posterior $\mu^y$ and
  Radon–Nikodym formula (Eq. (5.8)).
* `Papers.«arxiv-2404.11552».blockVec_map_pi_multivariateGaussian`,
  `Papers.«arxiv-2404.11552».theorem_5_2_joint_continuousAt`,
  `Papers.«arxiv-2404.11552».condDistrib_eq_posteriorMeasure`: noise concatenation equivalence
  and conditional distribution bridge via Theorem 1.1.
* `Papers.«arxiv-2404.11552».theorem_5_2_hellinger_lipschitz`: Hellinger–Lipschitz data
  stability on $C(\overline{\Omega})^2$ (Theorem 5.2, Eq. (5.9)).
* `Papers.«arxiv-2404.11552».levelSetCoeffLp`, `Papers.«arxiv-2404.11552».levelSetPairLp`,
  `Papers.«arxiv-2404.11552».admissiblePrior`, `Papers.«arxiv-2404.11552».admissiblePosterior`,
  `Papers.«arxiv-2404.11552».hellingerDist_admissiblePosterior_le_posteriorMeasure`: pushforward
  prior/posterior on $L^2(\Omega)^2$ and stability via $f$-divergence data processing.
* `Papers.«arxiv-2404.11552».exists_concrete_bayesian_levelSet_witness`: joint witness on
  `unitDiscElectrodeDomain`.

## Source correspondence

* `interacttfssample.tex`:
  Section 2 (Eqs. `(2.6)`–`(2.7)`), Section 4 (line 313), and
  Section 5 (Eqs. `(5.1)`, `(5.8)`, `(5.9)`, `(5.11)`, Theorem 5.2).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2404_11552

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

noncomputable section

section MeasurabilityAndPartition

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- Almost-everywhere measurability of the level-set forward operator $G(u_1, u_2)$ under the
product prior $\mu^0 = \mu_1 \times \mu_2$, deduced from `lemma_5_1_part2` and
`IsGδ.setOfPred_continuousAt`. -/
theorem aemeasurable_levelSetForwardMapG {L J M₁ M₂ : ℕ} (D : ElectrodeDomain E L)
    (S₁ : LevelSetSpec M₁) (S₂ : LevelSetSpec M₂) (bgVal₁ bgVal₂ : ℝ)
    (hbg₁ : 0 < bgVal₁) (hbg₂ : 0 < bgVal₂) (F : Fin J → EuclideanSpace ℝ (Fin L))
    [MeasurableSpace (C(closure D.omega.carrier, ℝ))]
    [BorelSpace (C(closure D.omega.carrier, ℝ))]
    (μ₁ μ₂ : Measure (C(closure D.omega.carrier, ℝ)))
    (h₁ : ∀ᵐ u₁ ∂μ₁, ∀ j : Fin (M₁ + 1),
      (volume.restrict D.omega.carrier) (levelSetThresholdSet D S₁ u₁ j) = 0)
    (h₂ : ∀ᵐ u₂ ∂μ₂, ∀ j : Fin (M₂ + 1),
      (volume.restrict D.omega.carrier) (levelSetThresholdSet D S₂ u₂ j) = 0) :
    AEMeasurable (levelSetForwardMapG D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F) (jointPrior μ₁ μ₂) := by
  have : CompactSpace (closure D.omega.carrier) :=
    isCompact_iff_compactSpace.mp D.isBounded.isCompact_closure
  let G := levelSetForwardMapG D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F
  let S : Set (C(closure D.omega.carrier, ℝ) × C(closure D.omega.carrier, ℝ)) :=
    {p | ContinuousAt G p}
  have hS_meas : MeasurableSet S := (IsGδ.setOfPred_continuousAt G).measurableSet
  have hG_on : ContinuousOn G S := fun _ hp ↦ hp.continuousWithinAt
  have hG_res : AEMeasurable G ((jointPrior μ₁ μ₂).restrict S) := hG_on.aemeasurable hS_meas
  have h_ae : ∀ᵐ p ∂jointPrior μ₁ μ₂, p ∈ S :=
    (lemma_5_1_part2 D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F
      (1 : Matrix (Fin L) (Fin L) ℝ) Matrix.PosDef.one μ₁ μ₂ h₁ h₂).mono fun p hp ↦ hp.1
  rwa [Measure.restrict_eq_self_of_ae_mem h_ae] at hG_res

/-- Almost-everywhere measurability of $\Phi(\cdot, \cdot; y)$ under $\mu^0 = \mu_1 \times \mu_2$
for any fixed observation vector $y$. -/
theorem aemeasurable_potentialPhi {L J M₁ M₂ : ℕ} (D : ElectrodeDomain E L)
    (S₁ : LevelSetSpec M₁) (S₂ : LevelSetSpec M₂) (bgVal₁ bgVal₂ : ℝ)
    (hbg₁ : 0 < bgVal₁) (hbg₂ : 0 < bgVal₂) (F : Fin J → EuclideanSpace ℝ (Fin L))
    (Γ₀ : Matrix (Fin L) (Fin L) ℝ) (hΓ₀ : Γ₀.PosDef)
    [MeasurableSpace (C(closure D.omega.carrier, ℝ))]
    [BorelSpace (C(closure D.omega.carrier, ℝ))]
    (μ₁ μ₂ : Measure (C(closure D.omega.carrier, ℝ)))
    (h₁ : ∀ᵐ u₁ ∂μ₁, ∀ j : Fin (M₁ + 1),
      (volume.restrict D.omega.carrier) (levelSetThresholdSet D S₁ u₁ j) = 0)
    (h₂ : ∀ᵐ u₂ ∂μ₂, ∀ j : Fin (M₂ + 1),
      (volume.restrict D.omega.carrier) (levelSetThresholdSet D S₂ u₂ j) = 0)
    (y : EuclideanSpace ℝ (Fin L × Fin J)) :
    AEMeasurable (potentialPhi D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ y)
      (jointPrior μ₁ μ₂) := by
  have hG := aemeasurable_levelSetForwardMapG D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F μ₁ μ₂ h₁ h₂
  have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin L × Fin J) ↦
      (1 / 2 : ℝ) * gammaNorm Γ₀ hΓ₀ (y - v) ^ 2) :=
    continuous_const.mul
      (((continuous_gammaNorm J Γ₀ hΓ₀).comp (continuous_const.sub continuous_id)).pow 2)
  have heq : potentialPhi D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ y =
      fun p ↦ (1 / 2 : ℝ) * gammaNorm Γ₀ hΓ₀
        (y - levelSetForwardMapG D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F p) ^ 2 := by
    ext p; exact potentialPhi_def D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ y p
  rw [heq]
  exact hcont.measurable.comp_aemeasurable hG

/-- Integrability of the unnormalized likelihood $\exp(-\Phi(u_1, u_2; y))$ under the product
prior $\mu^0 = \mu_1 \times \mu_2$. -/
theorem integrable_exp_neg_potentialPhi {L J M₁ M₂ : ℕ} (D : ElectrodeDomain E L)
    (S₁ : LevelSetSpec M₁) (S₂ : LevelSetSpec M₂) (bgVal₁ bgVal₂ : ℝ)
    (hbg₁ : 0 < bgVal₁) (hbg₂ : 0 < bgVal₂) (F : Fin J → EuclideanSpace ℝ (Fin L))
    (Γ₀ : Matrix (Fin L) (Fin L) ℝ) (hΓ₀ : Γ₀.PosDef)
    [MeasurableSpace (C(closure D.omega.carrier, ℝ))]
    [BorelSpace (C(closure D.omega.carrier, ℝ))]
    (μ₁ μ₂ : Measure (C(closure D.omega.carrier, ℝ)))
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (h₁ : ∀ᵐ u₁ ∂μ₁, ∀ j : Fin (M₁ + 1),
      (volume.restrict D.omega.carrier) (levelSetThresholdSet D S₁ u₁ j) = 0)
    (h₂ : ∀ᵐ u₂ ∂μ₂, ∀ j : Fin (M₂ + 1),
      (volume.restrict D.omega.carrier) (levelSetThresholdSet D S₂ u₂ j) = 0)
    (y : EuclideanSpace ℝ (Fin L × Fin J)) :
    Integrable (fun p ↦ Real.exp (-potentialPhi D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ y p))
      (jointPrior μ₁ μ₂) := by
  have hfin : IsFiniteMeasure (jointPrior μ₁ μ₂) := by rw [jointPrior_def]; infer_instance
  have hΦ := (aemeasurable_potentialPhi D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ μ₁ μ₂ h₁ h₂
    y).aestronglyMeasurable
  have hL := ProbabilityTheory.integrable_weightedGibbsLikelihood
    (integrable_const (1 : ℝ)) hΦ (ae_of_all _ (potentialPhi_nonneg D S₁ S₂ bgVal₁ bgVal₂ hbg₁
      hbg₂ F Γ₀ hΓ₀ y))
  simpa [ProbabilityTheory.weightedGibbsLikelihood_def] using hL

/-- **Eq. (5.12) / line 536 (partition bounds)**: for any $\rho$ with $|y|_\Gamma \le \rho$,
$0 < \exp(-(\tilde{C}^2 + \max(\rho, 0)^2 + 1)) \le Z(y) \le 1$. -/
theorem partitionZ_bounds {L J M₁ M₂ : ℕ} (D : ElectrodeDomain E L)
    (S₁ : LevelSetSpec M₁) (S₂ : LevelSetSpec M₂) (bgVal₁ bgVal₂ : ℝ)
    (hbg₁ : 0 < bgVal₁) (hbg₂ : 0 < bgVal₂) (F : Fin J → EuclideanSpace ℝ (Fin L))
    (Γ₀ : Matrix (Fin L) (Fin L) ℝ) (hΓ₀ : Γ₀.PosDef)
    [MeasurableSpace (C(closure D.omega.carrier, ℝ))]
    [BorelSpace (C(closure D.omega.carrier, ℝ))]
    (μ₁ μ₂ : Measure (C(closure D.omega.carrier, ℝ)))
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h₁ : ∀ᵐ u₁ ∂μ₁, ∀ j : Fin (M₁ + 1),
      (volume.restrict D.omega.carrier) (levelSetThresholdSet D S₁ u₁ j) = 0)
    (h₂ : ∀ᵐ u₂ ∂μ₂, ∀ j : Fin (M₂ + 1),
      (volume.restrict D.omega.carrier) (levelSetThresholdSet D S₂ u₂ j) = 0) :
    ∀ (ρ : ℝ) (y : EuclideanSpace ℝ (Fin L × Fin J)),
      gammaNorm Γ₀ hΓ₀ y ≤ ρ →
      Real.exp (-(levelSetForwardBound D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ ^ 2 +
          max ρ 0 ^ 2 + 1)) ≤
        partitionZ D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ (jointPrior μ₁ μ₂) y ∧
      partitionZ D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ (jointPrior μ₁ μ₂) y ≤ 1 ∧
      0 < partitionZ D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ (jointPrior μ₁ μ₂) y := by
  intro ρ y hy
  have hint := integrable_exp_neg_potentialPhi D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ μ₁ μ₂ h₁
    h₂ y
  have hmax_eq : max ρ 0 = ρ := max_eq_left ((gammaNorm_nonneg Γ₀ hΓ₀ y).trans hy)
  let K := levelSetForwardBound D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ ^ 2 + max ρ 0 ^ 2 + 1
  have h_le_K : ∀ p, potentialPhi D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ y p ≤ K := by
    intro p; have hb := potentialPhi_le_bound D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ hy p
    dsimp [K]; rwa [hmax_eq]
  have h_lb : Real.exp (-K) ≤
      partitionZ D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ (jointPrior μ₁ μ₂) y := by
    rw [partitionZ_def, ProbabilityTheory.gibbsPartition_eq_integral]
    calc Real.exp (-K)
        = ∫ _, Real.exp (-K) ∂(jointPrior μ₁ μ₂) := by simp
      _ ≤ ∫ p, Real.exp (-potentialPhi D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ y p)
            ∂(jointPrior μ₁ μ₂) :=
          integral_mono (integrable_const _) hint fun p ↦
            Real.exp_le_exp.mpr (neg_le_neg (h_le_K p))
  have h_ub : partitionZ D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ (jointPrior μ₁ μ₂) y ≤ 1 := by
    rw [partitionZ_def, ProbabilityTheory.gibbsPartition_eq_integral]
    calc ∫ p, Real.exp (-potentialPhi D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ y p)
          ∂(jointPrior μ₁ μ₂)
        ≤ ∫ _, (1 : ℝ) ∂(jointPrior μ₁ μ₂) :=
          integral_mono hint (integrable_const _) fun p ↦
            Real.exp_le_one_iff.mpr (neg_nonpos.mpr (potentialPhi_nonneg _ _ _ _ _ _ _ _ _ _ y p))
      _ = 1 := by simp
  exact ⟨h_lb, h_ub, lt_of_lt_of_le (Real.exp_pos _) h_lb⟩

/-- Unconditional positivity and upper bound $0 < Z(y) \le 1$ for any observation $y$. -/
theorem partitionZ_pos_and_le_one {L J M₁ M₂ : ℕ} (D : ElectrodeDomain E L)
    (S₁ : LevelSetSpec M₁) (S₂ : LevelSetSpec M₂) (bgVal₁ bgVal₂ : ℝ)
    (hbg₁ : 0 < bgVal₁) (hbg₂ : 0 < bgVal₂) (F : Fin J → EuclideanSpace ℝ (Fin L))
    (Γ₀ : Matrix (Fin L) (Fin L) ℝ) (hΓ₀ : Γ₀.PosDef)
    [MeasurableSpace (C(closure D.omega.carrier, ℝ))]
    [BorelSpace (C(closure D.omega.carrier, ℝ))]
    (μ₁ μ₂ : Measure (C(closure D.omega.carrier, ℝ)))
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h₁ : ∀ᵐ u₁ ∂μ₁, ∀ j : Fin (M₁ + 1),
      (volume.restrict D.omega.carrier) (levelSetThresholdSet D S₁ u₁ j) = 0)
    (h₂ : ∀ᵐ u₂ ∂μ₂, ∀ j : Fin (M₂ + 1),
      (volume.restrict D.omega.carrier) (levelSetThresholdSet D S₂ u₂ j) = 0)
    (y : EuclideanSpace ℝ (Fin L × Fin J)) :
    0 < partitionZ D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ (jointPrior μ₁ μ₂) y ∧
      partitionZ D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ (jointPrior μ₁ μ₂) y ≤ 1 := by
  have h := partitionZ_bounds D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ μ₁ μ₂ h₁ h₂
    (gammaNorm Γ₀ hΓ₀ y) y le_rfl
  exact ⟨h.2.2, h.2.1⟩

end MeasurabilityAndPartition

section PosteriorDefinition

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- Bayesian posterior measure $\mu^y$ on $C(\overline{\Omega}) \times C(\overline{\Omega})$
with density $Z(y)^{-1} \exp(-\Phi(u_1, u_2; y))$ relative to the product prior $\mu^0$. -/
def posteriorMeasure {L J M₁ M₂ : ℕ} (D : ElectrodeDomain E L)
    (S₁ : LevelSetSpec M₁) (S₂ : LevelSetSpec M₂) (bgVal₁ bgVal₂ : ℝ)
    (hbg₁ : 0 < bgVal₁) (hbg₂ : 0 < bgVal₂) (F : Fin J → EuclideanSpace ℝ (Fin L))
    (Γ₀ : Matrix (Fin L) (Fin L) ℝ) (hΓ₀ : Γ₀.PosDef)
    [MeasurableSpace (C(closure D.omega.carrier, ℝ))]
    (μ₁ μ₂ : Measure (C(closure D.omega.carrier, ℝ)))
    (y : EuclideanSpace ℝ (Fin L × Fin J)) :
    Measure (C(closure D.omega.carrier, ℝ) × C(closure D.omega.carrier, ℝ)) :=
  ProbabilityTheory.gibbsPosterior (jointPrior μ₁ μ₂)
    (potentialPhi D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ y)

/-- Unfolding equation for `posteriorMeasure`. -/
theorem posteriorMeasure_def {L J M₁ M₂ : ℕ} (D : ElectrodeDomain E L)
    (S₁ : LevelSetSpec M₁) (S₂ : LevelSetSpec M₂) (bgVal₁ bgVal₂ : ℝ)
    (hbg₁ : 0 < bgVal₁) (hbg₂ : 0 < bgVal₂) (F : Fin J → EuclideanSpace ℝ (Fin L))
    (Γ₀ : Matrix (Fin L) (Fin L) ℝ) (hΓ₀ : Γ₀.PosDef)
    [MeasurableSpace (C(closure D.omega.carrier, ℝ))]
    (μ₁ μ₂ : Measure (C(closure D.omega.carrier, ℝ)))
    (y : EuclideanSpace ℝ (Fin L × Fin J)) :
    posteriorMeasure D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ μ₁ μ₂ y =
      ProbabilityTheory.gibbsPosterior (jointPrior μ₁ μ₂)
        (potentialPhi D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ y) := by rfl

/-- `posteriorMeasure` is a probability measure. -/
theorem isProbabilityMeasure_posteriorMeasure {L J M₁ M₂ : ℕ} (D : ElectrodeDomain E L)
    (S₁ : LevelSetSpec M₁) (S₂ : LevelSetSpec M₂) (bgVal₁ bgVal₂ : ℝ)
    (hbg₁ : 0 < bgVal₁) (hbg₂ : 0 < bgVal₂) (F : Fin J → EuclideanSpace ℝ (Fin L))
    (Γ₀ : Matrix (Fin L) (Fin L) ℝ) (hΓ₀ : Γ₀.PosDef)
    [MeasurableSpace (C(closure D.omega.carrier, ℝ))]
    [BorelSpace (C(closure D.omega.carrier, ℝ))]
    (μ₁ μ₂ : Measure (C(closure D.omega.carrier, ℝ)))
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h₁ : ∀ᵐ u₁ ∂μ₁, ∀ j : Fin (M₁ + 1),
      (volume.restrict D.omega.carrier) (levelSetThresholdSet D S₁ u₁ j) = 0)
    (h₂ : ∀ᵐ u₂ ∂μ₂, ∀ j : Fin (M₂ + 1),
      (volume.restrict D.omega.carrier) (levelSetThresholdSet D S₂ u₂ j) = 0)
    (y : EuclideanSpace ℝ (Fin L × Fin J)) :
    IsProbabilityMeasure
      (posteriorMeasure D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ μ₁ μ₂ y) := by
  rw [posteriorMeasure_def]
  exact ProbabilityTheory.isProbabilityMeasure_gibbsPosterior
    (integrable_exp_neg_potentialPhi D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ μ₁ μ₂ h₁ h₂ y)

/-- `posteriorMeasure` is absolutely continuous with respect to `jointPrior μ₁ μ₂`. -/
theorem posteriorMeasure_absolutelyContinuous {L J M₁ M₂ : ℕ} (D : ElectrodeDomain E L)
    (S₁ : LevelSetSpec M₁) (S₂ : LevelSetSpec M₂) (bgVal₁ bgVal₂ : ℝ)
    (hbg₁ : 0 < bgVal₁) (hbg₂ : 0 < bgVal₂) (F : Fin J → EuclideanSpace ℝ (Fin L))
    (Γ₀ : Matrix (Fin L) (Fin L) ℝ) (hΓ₀ : Γ₀.PosDef)
    [MeasurableSpace (C(closure D.omega.carrier, ℝ))]
    (μ₁ μ₂ : Measure (C(closure D.omega.carrier, ℝ)))
    (y : EuclideanSpace ℝ (Fin L × Fin J)) :
    posteriorMeasure D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ μ₁ μ₂ y ≪
      jointPrior μ₁ μ₂ := by
  rw [posteriorMeasure_def, ProbabilityTheory.gibbsPosterior_def,
    ProbabilityTheory.weightedGibbsPosterior_def]
  exact withDensity_absolutelyContinuous _ _

/-- `jointPrior μ₁ μ₂` is mutually absolutely continuous with `posteriorMeasure` because the
posterior density is strictly positive everywhere. -/
theorem jointPrior_absolutelyContinuous_posteriorMeasure {L J M₁ M₂ : ℕ} (D : ElectrodeDomain E L)
    (S₁ : LevelSetSpec M₁) (S₂ : LevelSetSpec M₂) (bgVal₁ bgVal₂ : ℝ)
    (hbg₁ : 0 < bgVal₁) (hbg₂ : 0 < bgVal₂) (F : Fin J → EuclideanSpace ℝ (Fin L))
    (Γ₀ : Matrix (Fin L) (Fin L) ℝ) (hΓ₀ : Γ₀.PosDef)
    [MeasurableSpace (C(closure D.omega.carrier, ℝ))]
    [BorelSpace (C(closure D.omega.carrier, ℝ))]
    (μ₁ μ₂ : Measure (C(closure D.omega.carrier, ℝ)))
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h₁ : ∀ᵐ u₁ ∂μ₁, ∀ j : Fin (M₁ + 1),
      (volume.restrict D.omega.carrier) (levelSetThresholdSet D S₁ u₁ j) = 0)
    (h₂ : ∀ᵐ u₂ ∂μ₂, ∀ j : Fin (M₂ + 1),
      (volume.restrict D.omega.carrier) (levelSetThresholdSet D S₂ u₂ j) = 0)
    (y : EuclideanSpace ℝ (Fin L × Fin J)) :
    jointPrior μ₁ μ₂ ≪
      posteriorMeasure D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ μ₁ μ₂ y := by
  let μ₀ := jointPrior μ₁ μ₂
  let Φ := potentialPhi D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ y
  have hΦ := aemeasurable_potentialPhi D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ μ₁ μ₂ h₁ h₂ y
  let Φ' := hΦ.mk Φ
  have hΦ'_meas : Measurable Φ' := hΦ.measurable_mk
  have hΦ_ae : Φ =ᵐ[μ₀] Φ' := hΦ.ae_eq_mk
  have hZ_eq : gibbsPartition μ₀ Φ = gibbsPartition μ₀ Φ' := by
    rw [gibbsPartition_eq_integral, gibbsPartition_eq_integral]
    exact integral_congr_ae (hΦ_ae.mono fun p hp ↦ by dsimp only; rw [hp])
  have hZ_pos : 0 < gibbsPartition μ₀ Φ' := by
    rw [← hZ_eq, ← partitionZ_def]
    exact (partitionZ_pos_and_le_one D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ μ₁ μ₂ h₁ h₂ y).1
  have hpost_eq : posteriorMeasure D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ μ₁ μ₂ y =
      μ₀.withDensity (fun p ↦ ENNReal.ofReal (gibbsDensity μ₀ Φ' p)) := by
    rw [posteriorMeasure_def, gibbsPosterior_def, weightedGibbsPosterior_def]
    refine withDensity_congr_ae (hΦ_ae.mono fun p hp ↦ ?_)
    dsimp only
    rw [← gibbsDensity_def, gibbsDensity_apply, gibbsDensity_apply, hZ_eq]
    rw [show potentialPhi D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ y p = Φ' p from hp]
  rw [hpost_eq]
  refine Measure.AbsolutelyContinuous.mk fun A hA hnull ↦ ?_
  have hd_meas : Measurable (fun p ↦ ENNReal.ofReal (gibbsDensity μ₀ Φ' p)) :=
    (measurable_gibbsDensity μ₀ hΦ'_meas).ennreal_ofReal
  rw [withDensity_apply _ hA, setLIntegral_eq_zero_iff hA hd_meas] at hnull
  have h_not_mem : ∀ᵐ p ∂μ₀, p ∉ A := by
    filter_upwards [hnull] with p hp hmem
    have hpos : 0 < ENNReal.ofReal (gibbsDensity μ₀ Φ' p) := by
      rw [ENNReal.ofReal_pos, gibbsDensity_apply]
      exact mul_pos (inv_pos.mpr hZ_pos) (Real.exp_pos _)
    exact hpos.ne' (hp hmem)
  change μ₀ A = 0
  simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp h_not_mem

/-- **Eq. (5.8) / Theorem 5.2**: Radon–Nikodym derivative of `posteriorMeasure` with respect to
the joint prior $\mu^0 = \mu_1 \times \mu_2$. -/
theorem rnDeriv_posteriorMeasure {L J M₁ M₂ : ℕ} (D : ElectrodeDomain E L)
    (S₁ : LevelSetSpec M₁) (S₂ : LevelSetSpec M₂) (bgVal₁ bgVal₂ : ℝ)
    (hbg₁ : 0 < bgVal₁) (hbg₂ : 0 < bgVal₂) (F : Fin J → EuclideanSpace ℝ (Fin L))
    (Γ₀ : Matrix (Fin L) (Fin L) ℝ) (hΓ₀ : Γ₀.PosDef)
    [MeasurableSpace (C(closure D.omega.carrier, ℝ))]
    [BorelSpace (C(closure D.omega.carrier, ℝ))]
    (μ₁ μ₂ : Measure (C(closure D.omega.carrier, ℝ)))
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h₁ : ∀ᵐ u₁ ∂μ₁, ∀ j : Fin (M₁ + 1),
      (volume.restrict D.omega.carrier) (levelSetThresholdSet D S₁ u₁ j) = 0)
    (h₂ : ∀ᵐ u₂ ∂μ₂, ∀ j : Fin (M₂ + 1),
      (volume.restrict D.omega.carrier) (levelSetThresholdSet D S₂ u₂ j) = 0)
    (y : EuclideanSpace ℝ (Fin L × Fin J)) :
    (posteriorMeasure D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ μ₁ μ₂ y).rnDeriv
        (jointPrior μ₁ μ₂) =ᵐ[jointPrior μ₁ μ₂]
      fun p ↦ ENNReal.ofReal
        ((partitionZ D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ (jointPrior μ₁ μ₂) y)⁻¹ *
          Real.exp (-potentialPhi D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ y p)) := by
  let μ₀ := jointPrior μ₁ μ₂
  let Φ := potentialPhi D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ y
  have hΦ := aemeasurable_potentialPhi D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ μ₁ μ₂ h₁ h₂ y
  let Φ' := hΦ.mk Φ
  have hΦ'_meas : Measurable Φ' := hΦ.measurable_mk
  have hΦ_ae : Φ =ᵐ[μ₀] Φ' := hΦ.ae_eq_mk
  have hZ_eq : gibbsPartition μ₀ Φ = gibbsPartition μ₀ Φ' := by
    rw [gibbsPartition_eq_integral, gibbsPartition_eq_integral]
    exact integral_congr_ae (hΦ_ae.mono fun p hp ↦ by dsimp only; rw [hp])
  have hpost_eq : posteriorMeasure D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ μ₁ μ₂ y =
      gibbsPosterior μ₀ Φ' := by
    rw [posteriorMeasure_def, gibbsPosterior_def, weightedGibbsPosterior_def,
      gibbsPosterior_def, weightedGibbsPosterior_def]
    refine withDensity_congr_ae (hΦ_ae.mono fun p hp ↦ ?_)
    dsimp only
    rw [← gibbsDensity_def, ← gibbsDensity_def, gibbsDensity_apply, gibbsDensity_apply, hZ_eq]
    rw [show potentialPhi D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ y p = Φ' p from hp]
  have hrn := Measure.rnDeriv_withDensity μ₀ (measurable_gibbsDensity μ₀ hΦ'_meas).ennreal_ofReal
  have hrn' : (gibbsPosterior μ₀ Φ').rnDeriv μ₀ =ᵐ[μ₀]
      fun p ↦ ENNReal.ofReal (gibbsDensity μ₀ Φ' p) := by
    rw [gibbsPosterior_def, weightedGibbsPosterior_def]
    simp_rw [← gibbsDensity_def]
    exact hrn
  rw [hpost_eq]
  filter_upwards [hrn', hΦ_ae] with p hp h_ae
  rw [hp, gibbsDensity_apply, ← hZ_eq, ← h_ae, partitionZ_def]

end PosteriorDefinition

section NoiseConcatenationAndTheorem11

private def blockEmbedCLM (L J : ℕ) (j : Fin J) :
    EuclideanSpace ℝ (Fin L) →L[ℝ] EuclideanSpace ℝ (Fin L × Fin J) where
  toFun v := WithLp.toLp 2 (fun ij : Fin L × Fin J ↦ if ij.2 = j then v ij.1 else 0)
  map_add' u v := by ext ⟨i, k⟩; by_cases hk : k = j <;> simp [hk]
  map_smul' r v := by ext ⟨i, k⟩; by_cases hk : k = j <;> simp [hk]
  cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun ⟨i, k⟩ ↦ by
    by_cases hk : k = j
    · simp only [hk, ↓reduceIte]; exact (PiLp.continuous_apply 2 _ i).comp continuous_id
    · simp only [hk, ↓reduceIte]; exact continuous_const)

private lemma blockEmbedCLM_apply (L J : ℕ) (j : Fin J) (v : EuclideanSpace ℝ (Fin L))
    (i : Fin L) (k : Fin J) :
    blockEmbedCLM L J j v (i, k) = if k = j then v i else 0 := rfl

private lemma blockVec_eq_sum_blockEmbedCLM {L J : ℕ} (f : Fin J → EuclideanSpace ℝ (Fin L)) :
    Matrix.blockVec f = ∑ j : Fin J, blockEmbedCLM L J j (f j) := by
  ext ⟨i, k⟩
  rw [Matrix.blockVec_apply]
  change _ = (∑ j : Fin J, blockEmbedCLM L J j (f j)).ofLp (i, k)
  simp only [WithLp.ofLp_sum, Finset.sum_apply]
  simp [blockEmbedCLM_apply]

/-- **Eq. (2.6) ↔ (2.7)**: independent multivariate Gaussian experiment noise vectors
$\eta_j \sim \mathcal{N}(0, \Gamma_0)$ concatenated by `Matrix.blockVec` follow the
block-diagonal Gaussian law $\mathcal{N}(0, \mathrm{diag}(\Gamma_0, \dots, \Gamma_0))$. -/
theorem blockVec_map_pi_multivariateGaussian (L J : ℕ) {Γ₀ : Matrix (Fin L) (Fin L) ℝ}
    (hΓ₀ : Γ₀.PosDef) :
    (Measure.pi fun _ : Fin J ↦
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin L)) Γ₀).map Matrix.blockVec =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin L × Fin J)) (blockDiagCov L J Γ₀) := by
  let μπ := Measure.pi (fun _ : Fin J ↦ multivariateGaussian (0 : EuclideanSpace ℝ (Fin L)) Γ₀)
  let Γ := blockDiagCov L J Γ₀
  have hΓ : Γ.PosDef := posDef_blockDiagCov L J hΓ₀
  have h_blockVec_meas : Measurable (Matrix.blockVec : (Fin J → EuclideanSpace ℝ (Fin L)) →
      EuclideanSpace ℝ (Fin L × Fin J)) := by
    have hcont : Continuous (Matrix.blockVec : (Fin J → EuclideanSpace ℝ (Fin L)) →
        EuclideanSpace ℝ (Fin L × Fin J)) := by
      rw [show (Matrix.blockVec : (Fin J → EuclideanSpace ℝ (Fin L)) →
          EuclideanSpace ℝ (Fin L × Fin J)) = fun f ↦
            ∑ j : Fin J, blockEmbedCLM L J j (f j) from funext blockVec_eq_sum_blockEmbedCLM]
      fun_prop
    exact hcont.measurable
  have : IsProbabilityMeasure (μπ.map Matrix.blockVec) :=
    (Measure.isProbabilityMeasure_map_iff h_blockVec_meas.aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFunDual ?_
  ext L'
  have heq_map : μπ.map (Matrix.blockVec : (Fin J → EuclideanSpace ℝ (Fin L)) →
      EuclideanSpace ℝ (Fin L × Fin J)) =
      μπ.map (fun f ↦ ∑ j : Fin J, blockEmbedCLM L J j (f j)) := by
    congr 1; exact funext blockVec_eq_sum_blockEmbedCLM
  have hind : iIndepFun (fun (j : Fin J) f ↦ blockEmbedCLM L J j (f j)) μπ :=
    iIndepFun_pi (X := fun j v ↦ blockEmbedCLM L J j v) fun j ↦
      (blockEmbedCLM L J j).continuous.aemeasurable
  have hmX : ∀ j : Fin J, AEMeasurable (fun f : Fin J → EuclideanSpace ℝ (Fin L) ↦
      blockEmbedCLM L J j (f j)) μπ := fun j ↦
    ((blockEmbedCLM L J j).continuous.comp (continuous_apply j)).aemeasurable
  rw [heq_map, hind.charFunDual_map_fun_sum_eq_prod hmX, Finset.prod_apply]
  have hterm : ∀ j : Fin J,
      charFunDual (μπ.map fun f ↦ blockEmbedCLM L J j (f j)) L' =
        charFunDual (multivariateGaussian (0 : EuclideanSpace ℝ (Fin L)) Γ₀)
          (L'.comp (blockEmbedCLM L J j)) := by
    intro j
    have hcomp : (fun f : Fin J → EuclideanSpace ℝ (Fin L) ↦ blockEmbedCLM L J j (f j)) =
        (blockEmbedCLM L J j) ∘ Function.eval j := rfl
    rw [hcomp, ← Measure.map_map (blockEmbedCLM L J j).continuous.measurable
      (measurable_pi_apply j), (measurePreserving_eval _ j).map_eq, charFunDual_map]
  simp_rw [hterm]
  let t : EuclideanSpace ℝ (Fin L × Fin J) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin L × Fin J))).symm L'
  have hL'_dual : L' = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin L × Fin J)) t := by
    simp [t]
  have hL'_comp : ∀ j : Fin J, L'.comp (blockEmbedCLM L J j) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin L)) (Matrix.blockSlice t j) := by
    intro j; ext v
    rw [ContinuousLinearMap.comp_apply, hL'_dual, InnerProductSpace.toDual_apply_apply,
      InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [blockEmbedCLM_apply, Matrix.blockSlice_apply]
  have h_quad : (t.ofLp ⬝ᵥ Γ.mulVec t.ofLp) =
      ∑ j : Fin J, (Matrix.blockSlice t j).ofLp ⬝ᵥ Γ₀.mulVec (Matrix.blockSlice t j).ofLp := by
    have h1 : t.ofLp ⬝ᵥ Γ.mulVec t.ofLp = ⟪t, Γ.toEuclideanLin t⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
        show (Γ.toEuclideanLin t).ofLp = Γ.mulVec t.ofLp from
          congrArg WithLp.ofLp (Matrix.toLpLin_apply (p := 2) (q := 2) Γ t)]
    have h2 : ∀ j : Fin J, (Matrix.blockSlice t j).ofLp ⬝ᵥ Γ₀.mulVec (Matrix.blockSlice t j).ofLp
        = ⟪Matrix.blockSlice t j, Γ₀.toEuclideanLin (Matrix.blockSlice t j)⟫_ℝ := fun j ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
        show (Γ₀.toEuclideanLin (Matrix.blockSlice t j)).ofLp =
            Γ₀.mulVec (Matrix.blockSlice t j).ofLp from
          congrArg WithLp.ofLp (Matrix.toLpLin_apply (p := 2) (q := 2) Γ₀ _)]
    rw [h1, show Γ = Matrix.blockDiagonal (fun _ : Fin J ↦ Γ₀) from blockDiagCov_def L J Γ₀,
      Matrix.inner_blockDiagonal_toEuclideanLin]
    exact Finset.sum_congr rfl fun j _ ↦ (h2 j).symm
  have h_lhs : ∀ j : Fin J,
      charFunDual (multivariateGaussian (0 : EuclideanSpace ℝ (Fin L)) Γ₀)
          (L'.comp (blockEmbedCLM L J j)) =
        Complex.exp (-(↑((Matrix.blockSlice t j).ofLp ⬝ᵥ
          Γ₀.mulVec (Matrix.blockSlice t j).ofLp) : ℂ) / 2) := by
    intro j
    rw [hL'_comp j, InnerProductSpace.toDual_apply_eq_toDualMap_apply,
      ← charFun_eq_charFunDual_toDualMap, charFun_multivariateGaussian hΓ₀.posSemidef]
    simp [neg_div]
  simp_rw [h_lhs, ← Complex.exp_sum]
  rw [← charFun_toDual_symm_eq_charFunDual (L := L'),
    show (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin L × Fin J))).symm L' = t from rfl,
    charFun_multivariateGaussian hΓ.posSemidef]
  congr 1
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, neg_div]
  rw [h_quad]
  push_cast
  rw [Finset.sum_neg_distrib, ← Finset.sum_div]

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- **Eq. (5.11)**: the negative log-likelihood $\Phi(u_1, u_2; y)$ is jointly continuous
$(\mu^0 \times \mathbb{Q}_0)$-almost everywhere in $(u_1, u_2, y)$. -/
theorem theorem_5_2_joint_continuousAt {L J M₁ M₂ : ℕ} (D : ElectrodeDomain E L)
    (S₁ : LevelSetSpec M₁) (S₂ : LevelSetSpec M₂) (bgVal₁ bgVal₂ : ℝ)
    (hbg₁ : 0 < bgVal₁) (hbg₂ : 0 < bgVal₂) (F : Fin J → EuclideanSpace ℝ (Fin L))
    (Γ₀ : Matrix (Fin L) (Fin L) ℝ) (hΓ₀ : Γ₀.PosDef)
    [MeasurableSpace (C(closure D.omega.carrier, ℝ))]
    (μ₁ μ₂ : Measure (C(closure D.omega.carrier, ℝ)))
    (Q₀ : Measure (EuclideanSpace ℝ (Fin L × Fin J)))
    (h₁ : ∀ᵐ u₁ ∂μ₁, ∀ j : Fin (M₁ + 1),
      (volume.restrict D.omega.carrier) (levelSetThresholdSet D S₁ u₁ j) = 0)
    (h₂ : ∀ᵐ u₂ ∂μ₂, ∀ j : Fin (M₂ + 1),
      (volume.restrict D.omega.carrier) (levelSetThresholdSet D S₂ u₂ j) = 0) :
    ∀ᵐ q ∂((jointPrior μ₁ μ₂).prod Q₀),
      ContinuousAt (fun r : (C(closure D.omega.carrier, ℝ) ×
          C(closure D.omega.carrier, ℝ)) × EuclideanSpace ℝ (Fin L × Fin J) ↦
        potentialPhi D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ r.2 r.1) q := by
  have h_ae : ∀ᵐ p ∂jointPrior μ₁ μ₂,
      ∀ y : EuclideanSpace ℝ (Fin L × Fin J),
        ContinuousAt (potentialPhi D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ y) p :=
    (lemma_5_1_part2 D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ μ₁ μ₂ h₁ h₂).mono fun _ h ↦ h.2
  have h_fst := (Measure.quasiMeasurePreserving_fst (μ := jointPrior μ₁ μ₂) (ν := Q₀)).ae h_ae
  filter_upwards [h_fst] with ⟨p₀, y₀⟩ hp₀
  rw [ContinuousAt, nhds_prod_eq, Metric.tendsto_nhds]
  intro ε hε
  let ρ := gammaNorm Γ₀ hΓ₀ y₀ + 1
  let K := ρ + levelSetForwardBound D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ + 1
  have hC_nn := levelSetForwardBound_nonneg D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀
  have hρ_pos : 0 < ρ := lt_of_le_of_lt (gammaNorm_nonneg Γ₀ hΓ₀ y₀) (lt_add_one _)
  have hK_pos : 0 < K := by dsimp [K]; positivity
  have hy₁ : ∀ᶠ y in 𝓝 y₀, gammaNorm Γ₀ hΓ₀ y < ρ :=
    (continuous_gammaNorm J Γ₀ hΓ₀).continuousAt.eventually (gt_mem_nhds (lt_add_one _))
  have hy₂ : ∀ᶠ y in 𝓝 y₀, K * gammaNorm Γ₀ hΓ₀ (y - y₀) < ε / 2 := by
    have hcont_diff : Continuous (fun y : EuclideanSpace ℝ (Fin L × Fin J) ↦
        K * gammaNorm Γ₀ hΓ₀ (y - y₀)) :=
      continuous_const.mul
        ((continuous_gammaNorm J Γ₀ hΓ₀).comp (continuous_id.sub continuous_const))
    have h0 : K * gammaNorm Γ₀ hΓ₀ (y₀ - y₀) < ε / 2 := by
      simp [gammaNorm_def, half_pos hε]
    exact hcont_diff.continuousAt.eventually (gt_mem_nhds h0)
  have hp₁ : ∀ᶠ p in 𝓝 p₀,
      dist (potentialPhi D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ y₀ p)
        (potentialPhi D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ y₀ p₀) < ε / 2 :=
    Metric.tendsto_nhds.mp (hp₀ y₀) (ε / 2) (half_pos hε)
  filter_upwards [hp₁.prod_mk (hy₁.and hy₂)] with ⟨p, y⟩ ⟨hp_dist, hy_lt, hy_diff⟩
  have hy_le : gammaNorm Γ₀ hΓ₀ y ≤ ρ := hy_lt.le
  have hy₀_le : gammaNorm Γ₀ hΓ₀ y₀ ≤ ρ := (lt_add_one _).le
  have h_lip :=
    abs_potentialPhi_sub_le_bound D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ hy_le hy₀_le p
  rw [Real.dist_eq] at hp_dist ⊢
  calc |potentialPhi D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ y p -
          potentialPhi D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ y₀ p₀|
      ≤ |potentialPhi D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ y p -
            potentialPhi D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ y₀ p| +
          |potentialPhi D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ y₀ p -
            potentialPhi D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ y₀ p₀| := abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (lt_of_le_of_lt h_lip hy_diff) hp_dist
    _ = ε := add_halves ε

/-- Joint $(\mu^0 \times \mathbb{Q}_0)$-almost-everywhere measurability of
$(u_1, u_2, y) \mapsto \Phi(u_1, u_2; y)$. -/
theorem aemeasurable_uncurry_potentialPhi {L J M₁ M₂ : ℕ} (D : ElectrodeDomain E L)
    (S₁ : LevelSetSpec M₁) (S₂ : LevelSetSpec M₂) (bgVal₁ bgVal₂ : ℝ)
    (hbg₁ : 0 < bgVal₁) (hbg₂ : 0 < bgVal₂) (F : Fin J → EuclideanSpace ℝ (Fin L))
    (Γ₀ : Matrix (Fin L) (Fin L) ℝ) (hΓ₀ : Γ₀.PosDef)
    [MeasurableSpace (C(closure D.omega.carrier, ℝ))]
    [BorelSpace (C(closure D.omega.carrier, ℝ))]
    (μ₁ μ₂ : Measure (C(closure D.omega.carrier, ℝ)))
    (Q₀ : Measure (EuclideanSpace ℝ (Fin L × Fin J)))
    (h₁ : ∀ᵐ u₁ ∂μ₁, ∀ j : Fin (M₁ + 1),
      (volume.restrict D.omega.carrier) (levelSetThresholdSet D S₁ u₁ j) = 0)
    (h₂ : ∀ᵐ u₂ ∂μ₂, ∀ j : Fin (M₂ + 1),
      (volume.restrict D.omega.carrier) (levelSetThresholdSet D S₂ u₂ j) = 0) :
    AEMeasurable (fun r : (C(closure D.omega.carrier, ℝ) ×
        C(closure D.omega.carrier, ℝ)) × EuclideanSpace ℝ (Fin L × Fin J) ↦
      potentialPhi D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ r.2 r.1)
      ((jointPrior μ₁ μ₂).prod Q₀) := by
  have : CompactSpace (closure D.omega.carrier) :=
    isCompact_iff_compactSpace.mp D.isBounded.isCompact_closure
  let Φu : (C(closure D.omega.carrier, ℝ) × C(closure D.omega.carrier, ℝ)) ×
      EuclideanSpace ℝ (Fin L × Fin J) → ℝ :=
    fun r ↦ potentialPhi D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ r.2 r.1
  let S := {q | ContinuousAt Φu q}
  have hS_meas : MeasurableSet S := (IsGδ.setOfPred_continuousAt Φu).measurableSet
  have hΦ_on : ContinuousOn Φu S := fun _ hq ↦ hq.continuousWithinAt
  have hΦ_res : AEMeasurable Φu (((jointPrior μ₁ μ₂).prod Q₀).restrict S) :=
    hΦ_on.aemeasurable hS_meas
  have h_ae : ∀ᵐ q ∂((jointPrior μ₁ μ₂).prod Q₀), q ∈ S :=
    theorem_5_2_joint_continuousAt D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ μ₁ μ₂ Q₀ h₁ h₂
  rwa [Measure.restrict_eq_self_of_ae_mem h_ae] at hΦ_res

private lemma multivariateGaussian_preimage_add_left {L J : ℕ}
    (Γ₀ : Matrix (Fin L) (Fin L) ℝ) (hΓ₀ : Γ₀.PosDef)
    (v : EuclideanSpace ℝ (Fin L × Fin J)) {s : Set (EuclideanSpace ℝ (Fin L × Fin J))}
    (hs : MeasurableSet s) :
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin L × Fin J)) (blockDiagCov L J Γ₀)
        {z | v + z ∈ s} =
      ∫⁻ y in s, ENNReal.ofReal (Real.exp (-((1 / 2 : ℝ) * gammaNorm Γ₀ hΓ₀ (y - v) ^ 2 -
        (1 / 2 : ℝ) * gammaNorm Γ₀ hΓ₀ y ^ 2)))
        ∂multivariateGaussian (0 : EuclideanSpace ℝ (Fin L × Fin J)) (blockDiagCov L J Γ₀) := by
  let Γ := blockDiagCov L J Γ₀
  have hΓ : Γ.PosDef := posDef_blockDiagCov L J hΓ₀
  let Q₀ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin L × Fin J)) Γ
  let g₀ := TauCeti.Probability.multivariateGaussianPDF (0 : EuclideanSpace ℝ (Fin L × Fin J)) Γ
  have hQ₀_wd : Q₀ = volume.withDensity g₀ :=
    TauCeti.Probability.multivariateGaussian_eq_withDensity hΓ 0
  let w : EuclideanSpace ℝ (Fin L × Fin J) → ℝ≥0∞ := fun y ↦
    ENNReal.ofReal (Real.exp (-((1 / 2 : ℝ) * gammaNorm Γ₀ hΓ₀ (y - v) ^ 2 -
      (1 / 2 : ℝ) * gammaNorm Γ₀ hΓ₀ y ^ 2)))
  have hw_meas : Measurable w := by
    have h1 : Continuous (fun y : EuclideanSpace ℝ (Fin L × Fin J) ↦
        (1 / 2 : ℝ) * gammaNorm Γ₀ hΓ₀ (y - v) ^ 2 -
          (1 / 2 : ℝ) * gammaNorm Γ₀ hΓ₀ y ^ 2) :=
      (continuous_const.mul
          (((continuous_gammaNorm J Γ₀ hΓ₀).comp (continuous_id.sub continuous_const)).pow 2)).sub
        (continuous_const.mul ((continuous_gammaNorm J Γ₀ hΓ₀).pow 2))
    exact ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp h1.neg).measurable
  have hg₀_meas : Measurable g₀ := TauCeti.Probability.measurable_multivariateGaussianPDF 0 Γ
  have hpre_meas : MeasurableSet {z : EuclideanSpace ℝ (Fin L × Fin J) | v + z ∈ s} :=
    hs.preimage (measurable_const_add v)
  have hlhs : Q₀ {z | v + z ∈ s} = ∫⁻ y in s, g₀ (y - v) ∂volume := by
    rw [hQ₀_wd, withDensity_apply g₀ hpre_meas, ← lintegral_indicator hpre_meas]
    have hind : (fun z : EuclideanSpace ℝ (Fin L × Fin J) ↦
          {z | v + z ∈ s}.indicator g₀ z) =
        fun z ↦ s.indicator (fun y ↦ g₀ (y - v)) (v + z) := by
      ext z; by_cases hz : v + z ∈ s <;> simp [hz]
    rw [hind, lintegral_add_left_eq_self _ v, lintegral_indicator hs]
  have hrhs : ∫⁻ y in s, w y ∂Q₀ = ∫⁻ y in s, w y * g₀ y ∂volume := by
    rw [hQ₀_wd, ← lintegral_indicator hs,
      lintegral_withDensity_eq_lintegral_mul _ hg₀_meas (hw_meas.indicator hs),
      ← lintegral_indicator hs]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ s <;> simp [hy, mul_comm]
  have hpt : ∀ y, g₀ (y - v) = w y * g₀ y := by
    intro y
    let c : ℝ := (2 * Real.pi) ^ (-(Fintype.card (Fin L × Fin J) : ℝ) / 2) *
      Γ.det ^ (-(1 : ℝ) / 2)
    have h_inner_y : -⟪y - 0, Γ⁻¹.toEuclideanLin (y - 0)⟫_ℝ / 2 =
        -((1 / 2 : ℝ) * gammaNorm Γ₀ hΓ₀ y ^ 2) := by
      rw [neg_div, sub_zero, gammaNorm_sq_eq_inner_inv]; ring
    have h_inner_yv : -⟪(y - v) - 0, Γ⁻¹.toEuclideanLin ((y - v) - 0)⟫_ℝ / 2 =
        -((1 / 2 : ℝ) * gammaNorm Γ₀ hΓ₀ (y - v) ^ 2) := by
      rw [neg_div, sub_zero, gammaNorm_sq_eq_inner_inv]; ring
    have hg_y : g₀ y =
        ENNReal.ofReal (c * Real.exp (-((1 / 2 : ℝ) * gammaNorm Γ₀ hΓ₀ y ^ 2))) := by
      dsimp [g₀]
      rw [TauCeti.Probability.multivariateGaussianPDF_def,
        TauCeti.Probability.multivariateGaussianPDFReal_def]
      dsimp only; rw [h_inner_y]
    have hg_yv : g₀ (y - v) =
        ENNReal.ofReal (c * Real.exp (-((1 / 2 : ℝ) * gammaNorm Γ₀ hΓ₀ (y - v) ^ 2))) := by
      dsimp [g₀]
      rw [TauCeti.Probability.multivariateGaussianPDF_def,
        TauCeti.Probability.multivariateGaussianPDFReal_def]
      dsimp only; rw [h_inner_yv]
    rw [hg_yv, hg_y]
    dsimp [w]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    congr 1
    rw [mul_left_comm, ← Real.exp_add]
    congr 2; ring
  rw [hlhs, hrhs]
  exact setLIntegral_congr_fun hs fun y _ ↦ hpt y

/-- The space $C(\overline{\Omega}, \mathbb{R})$ with its Borel $\sigma$-algebra is a
Standard Borel space whenever $\Omega$ is bounded. -/
theorem standardBorelSpace_continuousMap_closure {L : ℕ} (D : ElectrodeDomain E L)
    [MeasurableSpace (C(closure D.omega.carrier, ℝ))]
    [BorelSpace (C(closure D.omega.carrier, ℝ))] :
    StandardBorelSpace (C(closure D.omega.carrier, ℝ)) := by
  have : CompactSpace (closure D.omega.carrier) :=
    isCompact_iff_compactSpace.mp D.isBounded.isCompact_closure
  infer_instance

/-- **Eq. (5.1) + Theorem 1.1 bridge**: if $U \sim \mu^0$ and $\eta \sim \mathbb{Q}_0 =
\mathcal{N}(0, \Gamma)$ are independent on $(\Omega, P)$ and $Y = G(U) + \eta$, then the
joint law of $(U, Y)$ equals `jointBayesModel μ₀ Q₀ Ψ` and the conditional distribution of $U$
given $Y$ agrees $\mathbb{Q}_0$-a.s. and $(P \circ Y^{-1})$-a.s. with `posteriorMeasure`. -/
theorem condDistrib_eq_posteriorMeasure {L J M₁ M₂ : ℕ} (D : ElectrodeDomain E L)
    (S₁ : LevelSetSpec M₁) (S₂ : LevelSetSpec M₂) (bgVal₁ bgVal₂ : ℝ)
    (hbg₁ : 0 < bgVal₁) (hbg₂ : 0 < bgVal₂) (F : Fin J → EuclideanSpace ℝ (Fin L))
    (Γ₀ : Matrix (Fin L) (Fin L) ℝ) (hΓ₀ : Γ₀.PosDef)
    [MeasurableSpace (C(closure D.omega.carrier, ℝ))]
    [BorelSpace (C(closure D.omega.carrier, ℝ))]
    [StandardBorelSpace (C(closure D.omega.carrier, ℝ))]
    (μ₁ μ₂ : Measure (C(closure D.omega.carrier, ℝ)))
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h₁ : ∀ᵐ u₁ ∂μ₁, ∀ j : Fin (M₁ + 1),
      (volume.restrict D.omega.carrier) (levelSetThresholdSet D S₁ u₁ j) = 0)
    (h₂ : ∀ᵐ u₂ ∂μ₂, ∀ j : Fin (M₂ + 1),
      (volume.restrict D.omega.carrier) (levelSetThresholdSet D S₂ u₂ j) = 0)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → C(closure D.omega.carrier, ℝ) × C(closure D.omega.carrier, ℝ)}
    {η : Ω → EuclideanSpace ℝ (Fin L × Fin J)}
    (hU : HasLaw U (jointPrior μ₁ μ₂) P)
    (hη : HasLaw η (multivariateGaussian 0 (blockDiagCov L J Γ₀)) P)
    (hind : IndepFun U η P) :
    let Q₀ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin L × Fin J)) (blockDiagCov L J Γ₀)
    let Y : Ω → EuclideanSpace ℝ (Fin L × Fin J) :=
      fun ω ↦ levelSetForwardMapG D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F (U ω) + η ω
    P.map (fun ω ↦ (U ω, Y ω)) =
      jointBayesModel (jointPrior μ₁ μ₂) Q₀
        (fun r ↦ potentialPhi D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ r.2 r.1 -
          (1 / 2 : ℝ) * gammaNorm Γ₀ hΓ₀ r.2 ^ 2) ∧
    condDistrib U Y P =ᵐ[Q₀]
      (fun y ↦ posteriorMeasure D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ μ₁ μ₂ y) ∧
    condDistrib U Y P =ᵐ[P.map Y]
      (fun y ↦ posteriorMeasure D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ μ₁ μ₂ y) := by
  intro Q₀ Y
  have : CompactSpace (closure D.omega.carrier) :=
    isCompact_iff_compactSpace.mp D.isBounded.isCompact_closure
  have : IsProbabilityMeasure (jointPrior μ₁ μ₂) := by rw [jointPrior_def]; infer_instance
  let μ₀ := jointPrior μ₁ μ₂
  let G := levelSetForwardMapG D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F
  have hG : AEMeasurable G μ₀ :=
    aemeasurable_levelSetForwardMapG D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F μ₁ μ₂ h₁ h₂
  let G' := hG.mk G
  have hG'_meas : Measurable G' := hG.measurable_mk
  have hG_ae : G =ᵐ[μ₀] G' := hG.ae_eq_mk
  let Ψ : (C(closure D.omega.carrier, ℝ) × C(closure D.omega.carrier, ℝ)) ×
      EuclideanSpace ℝ (Fin L × Fin J) → ℝ :=
    fun r ↦ potentialPhi D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ r.2 r.1 -
      (1 / 2 : ℝ) * gammaNorm Γ₀ hΓ₀ r.2 ^ 2
  let Ψ' : (C(closure D.omega.carrier, ℝ) × C(closure D.omega.carrier, ℝ)) ×
      EuclideanSpace ℝ (Fin L × Fin J) → ℝ :=
    fun r ↦ (1 / 2 : ℝ) * gammaNorm Γ₀ hΓ₀ (r.2 - G' r.1) ^ 2 -
      (1 / 2 : ℝ) * gammaNorm Γ₀ hΓ₀ r.2 ^ 2
  have hΨ'_meas : Measurable Ψ' := by
    have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin L × Fin J) ↦
        (1 / 2 : ℝ) * gammaNorm Γ₀ hΓ₀ v ^ 2) :=
      continuous_const.mul ((continuous_gammaNorm J Γ₀ hΓ₀).pow 2)
    exact (hcont.measurable.comp (measurable_snd.sub (hG'_meas.comp measurable_fst))).sub
      (hcont.measurable.comp measurable_snd)
  have hΨ_ae : Ψ =ᵐ[μ₀.prod Q₀] Ψ' := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ₀) (ν := Q₀)).ae hG_ae]
      with r hr
    dsimp [Ψ, Ψ']
    rw [potentialPhi_def]
    change (1 / 2 : ℝ) * gammaNorm Γ₀ hΓ₀ (r.2 - G r.1) ^ 2 - _ = _
    rw [hr]
  have hdens_ae : (fun r ↦ ENNReal.ofReal (Real.exp (-Ψ r))) =ᵐ[μ₀.prod Q₀]
      fun r ↦ ENNReal.ofReal (Real.exp (-Ψ' r)) :=
    hΨ_ae.mono fun r hr ↦ by dsimp only; rw [hr]
  have hGU_ae : (fun ω ↦ G (U ω)) =ᵐ[P] fun ω ↦ G' (U ω) := by
    have hnull : μ₀ {p | G p ≠ G' p} = 0 := ae_iff.mp hG_ae
    obtain ⟨s, h_sub, hs_meas, hs_null⟩ := exists_measurable_superset_of_null hnull
    let U' := hU.aemeasurable.mk U
    have hU'_ae : U =ᵐ[P] U' := hU.aemeasurable.ae_eq_mk
    have hU'_map : P.map U' = μ₀ := by rw [← Measure.map_congr hU'_ae, hU.map_eq]
    have hpre_null : P (U' ⁻¹' s) = 0 := by
      rw [← Measure.map_apply hU.aemeasurable.measurable_mk hs_meas, hU'_map, hs_null]
    have h_not_in : ∀ᵐ ω ∂P, U' ω ∉ s := ae_iff.mpr (by simpa [Set.preimage] using hpre_null)
    filter_upwards [hU'_ae, h_not_in] with ω hω1 hω2
    rw [hω1]
    by_contra hne
    exact hω2 (h_sub hne)
  have hY_aemeas : AEMeasurable Y P := by
    have hGU_aemeas : AEMeasurable (fun ω ↦ G (U ω)) P :=
      (hG'_meas.comp_aemeasurable hU.aemeasurable).congr hGU_ae.symm
    exact hGU_aemeas.add hη.aemeasurable
  have h_joint_eq : P.map (fun ω ↦ (U ω, Y ω)) = jointBayesModel μ₀ Q₀ Ψ := by
    let Y' : Ω → EuclideanSpace ℝ (Fin L × Fin J) := fun ω ↦ G' (U ω) + η ω
    have hUY_ae : (fun ω ↦ (U ω, Y ω)) =ᵐ[P] fun ω ↦ (U ω, Y' ω) :=
      hGU_ae.mono fun ω hω ↦ Prod.ext rfl (congrArg (· + η ω) hω)
    let T : (C(closure D.omega.carrier, ℝ) × C(closure D.omega.carrier, ℝ)) ×
        EuclideanSpace ℝ (Fin L × Fin J) →
        (C(closure D.omega.carrier, ℝ) × C(closure D.omega.carrier, ℝ)) ×
        EuclideanSpace ℝ (Fin L × Fin J) := fun r ↦ (r.1, G' r.1 + r.2)
    have hT_meas : Measurable T := measurable_fst.prodMk ((hG'_meas.comp measurable_fst).add
      measurable_snd)
    have hUη_map : P.map (fun ω ↦ (U ω, η ω)) = μ₀.prod Q₀ := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hη.aemeasurable).mp hind,
        hU.map_eq, hη.map_eq]
    have hmap_T : P.map (fun ω ↦ (U ω, Y ω)) = (μ₀.prod Q₀).map T := by
      rw [Measure.map_congr hUY_ae,
        show (fun ω ↦ (U ω, Y' ω)) = T ∘ (fun ω ↦ (U ω, η ω)) from rfl,
        ← AEMeasurable.map_map_of_aemeasurable hT_meas.aemeasurable
          (hU.aemeasurable.prodMk hη.aemeasurable),
        hUη_map]
    rw [hmap_T]
    refine Measure.ext fun A hA ↦ ?_
    rw [Measure.map_apply hT_meas hA, Measure.prod_apply (hA.preimage hT_meas),
      jointBayesModel_def, withDensity_congr_ae hdens_ae,
      withDensity_apply _ hA, ← lintegral_indicator hA,
      lintegral_prod _ (hΨ'_meas.fun_neg.exp.ennreal_ofReal.indicator hA).aemeasurable]
    refine lintegral_congr fun p ↦ ?_
    have hslice : MeasurableSet (Prod.mk p ⁻¹' A) :=
      hA.preimage (measurable_const.prodMk measurable_id)
    have hpre_eq : Prod.mk p ⁻¹' (T ⁻¹' A) =
        {z : EuclideanSpace ℝ (Fin L × Fin J) | G' p + z ∈ Prod.mk p ⁻¹' A} := rfl
    rw [hpre_eq, multivariateGaussian_preimage_add_left Γ₀ hΓ₀ (G' p) hslice,
      ← lintegral_indicator hslice]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : (p, y) ∈ A
    · have hy' : y ∈ Prod.mk p ⁻¹' A := hy
      simp [hy, hy', Ψ']
    · have hy' : y ∉ Prod.mk p ⁻¹' A := hy
      simp [hy, hy']
  have hΨ_aemeas : AEMeasurable Ψ (μ₀.prod Q₀) :=
    (aemeasurable_uncurry_potentialPhi D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ μ₁ μ₂ Q₀ h₁
      h₂).sub ((continuous_const.mul ((continuous_gammaNorm J Γ₀ hΓ₀).pow 2)).comp
        continuous_snd).measurable.aemeasurable
  have hnorm : ∀ᵐ p ∂μ₀, ∫⁻ y, ENNReal.ofReal (Real.exp (-Ψ (p, y))) ∂Q₀ = 1 := by
    refine ae_of_all _ fun p ↦ ?_
    have h := (multivariateGaussian_preimage_add_left Γ₀ hΓ₀ (G p) MeasurableSet.univ).symm
    simp only [Set.mem_univ, Set.ofPred_true, measure_univ, setLIntegral_univ] at h
    simpa [Ψ, potentialPhi_def, G] using h
  have : IsProbabilityMeasure (jointBayesModel μ₀ Q₀ Ψ) :=
    isProbabilityMeasure_jointBayesModel μ₀ Q₀ hΨ_aemeas hnorm
  have h11 := theorem_1_1_infinite_dim_bayes μ₀ Q₀ hΨ_aemeas hnorm
  have h_cond_ν : condDistrib Prod.fst Prod.snd (jointBayesModel μ₀ Q₀ Ψ) =ᵐ[Q₀]
      fun y ↦ posteriorMeasure D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ μ₁ μ₂ y := by
    filter_upwards [h11.2.1] with y hy
    rw [hy, posteriorMeasure_def, ProbabilityTheory.gibbsPosterior_def,
      ProbabilityTheory.gibbsPosterior_def]
    have hshift : (fun p ↦ Ψ (p, y)) = fun p ↦
        potentialPhi D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ y p +
          (-(1 / 2 : ℝ) * gammaNorm Γ₀ hΓ₀ y ^ 2) := by
      ext p; dsimp [Ψ]; ring
    rw [hshift, ProbabilityTheory.weightedGibbsPosterior_add_const]
  have h_cond_map : condDistrib Prod.fst Prod.snd (P.map (fun ω ↦ (U ω, Y ω))) =ᵐ[P.map Y]
      condDistrib U Y P :=
    condDistrib_map measurable_snd.aemeasurable measurable_fst.aemeasurable
      (hU.aemeasurable.prodMk hY_aemeas)
  have hcond_congr : ∀ {ν₁ ν₂ : Measure ((C(closure D.omega.carrier, ℝ) ×
      C(closure D.omega.carrier, ℝ)) × EuclideanSpace ℝ (Fin L × Fin J))}
      (_ : IsFiniteMeasure ν₁) (_ : IsFiniteMeasure ν₂),
      ν₁ = ν₂ → condDistrib Prod.fst Prod.snd ν₁ = condDistrib Prod.fst Prod.snd ν₂ := by
    rintro ν₁ ν₂ _ _ rfl; rfl
  rw [hcond_congr inferInstance inferInstance h_joint_eq] at h_cond_map
  have hν_ac_prod : jointBayesModel μ₀ Q₀ Ψ ≪ μ₀.prod Q₀ := by
    rw [jointBayesModel_def]
    exact withDensity_absolutelyContinuous _ _
  have hprod_ac_ν : μ₀.prod Q₀ ≪ jointBayesModel μ₀ Q₀ Ψ := by
    rw [jointBayesModel_def, withDensity_congr_ae hdens_ae]
    refine Measure.AbsolutelyContinuous.mk fun A hA hnull ↦ ?_
    rw [withDensity_apply _ hA, setLIntegral_eq_zero_iff hA
      hΨ'_meas.fun_neg.exp.ennreal_ofReal] at hnull
    have hnot : ∀ᵐ r ∂(μ₀.prod Q₀), r ∉ A := by
      filter_upwards [hnull] with r hr hmem
      exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' (hr hmem)
    simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hnot
  have hPY_eq_snd : P.map Y = (jointBayesModel μ₀ Q₀ Ψ).map Prod.snd := by
    rw [← h_joint_eq, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
      (hU.aemeasurable.prodMk hY_aemeas)]
    rfl
  have hQ₀_eq_snd : (μ₀.prod Q₀).map Prod.snd = Q₀ := by simp [μ₀]
  have hPY_ac_Q₀ : P.map Y ≪ Q₀ := by
    have h := hν_ac_prod.map measurable_snd
    rw [hQ₀_eq_snd] at h; rwa [hPY_eq_snd]
  have hQ₀_ac_PY : Q₀ ≪ P.map Y := by
    have h := hprod_ac_ν.map measurable_snd
    rw [hQ₀_eq_snd] at h; rwa [hPY_eq_snd]
  refine ⟨h_joint_eq, ?_, ?_⟩
  · exact (hQ₀_ac_PY.ae_eq h_cond_map.symm).trans h_cond_ν
  · exact h_cond_map.symm.trans (hPY_ac_Q₀.ae_eq h_cond_ν)

end NoiseConcatenationAndTheorem11

section HellingerStabilityAndPushforward

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- **Theorem 5.2 (Eq. (5.9))**: Hellinger–Lipschitz stability of `posteriorMeasure` with
respect to the observation data $y$ on $C(\overline{\Omega})^2$. -/
theorem theorem_5_2_hellinger_lipschitz {L J M₁ M₂ : ℕ} (D : ElectrodeDomain E L)
    (S₁ : LevelSetSpec M₁) (S₂ : LevelSetSpec M₂) (bgVal₁ bgVal₂ : ℝ)
    (hbg₁ : 0 < bgVal₁) (hbg₂ : 0 < bgVal₂) (F : Fin J → EuclideanSpace ℝ (Fin L))
    (Γ₀ : Matrix (Fin L) (Fin L) ℝ) (hΓ₀ : Γ₀.PosDef)
    [MeasurableSpace (C(closure D.omega.carrier, ℝ))]
    [BorelSpace (C(closure D.omega.carrier, ℝ))]
    (μ₁ μ₂ : Measure (C(closure D.omega.carrier, ℝ)))
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h₁ : ∀ᵐ u₁ ∂μ₁, ∀ j : Fin (M₁ + 1),
      (volume.restrict D.omega.carrier) (levelSetThresholdSet D S₁ u₁ j) = 0)
    (h₂ : ∀ᵐ u₂ ∂μ₂, ∀ j : Fin (M₂ + 1),
      (volume.restrict D.omega.carrier) (levelSetThresholdSet D S₂ u₂ j) = 0) :
    ∃ C : ℝ → ℝ, Continuous C ∧ (∀ ρ, 0 < C ρ) ∧
      ∀ (ρ : ℝ) (y y' : EuclideanSpace ℝ (Fin L × Fin J)),
        max (gammaNorm Γ₀ hΓ₀ y) (gammaNorm Γ₀ hΓ₀ y') ≤ ρ →
        InformationTheory.hellingerDist
          (posteriorMeasure D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ μ₁ μ₂ y')
          (posteriorMeasure D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ μ₁ μ₂ y) ≤
          C ρ * gammaNorm Γ₀ hΓ₀ (y' - y) := by
  have : IsProbabilityMeasure (jointPrior μ₁ μ₂) := by rw [jointPrior_def]; infer_instance
  let C_tilde := levelSetForwardBound D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀
  have hC_nn := levelSetForwardBound_nonneg D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀
  let C : ℝ → ℝ := fun ρ ↦
    (Real.exp ((C_tilde ^ 2 + max ρ 0 ^ 2 + 1) / 2) / 2 +
      Real.exp (C_tilde ^ 2 + max ρ 0 ^ 2 + 1)) * (max ρ 0 + C_tilde + 1)
  refine ⟨C, by fun_prop, fun ρ ↦ by positivity, fun ρ y y' hmax ↦ ?_⟩
  have hy_le := (le_max_left _ _).trans (hmax.trans (le_max_left ρ 0))
  have hy'_le := (le_max_right _ _).trans (hmax.trans (le_max_left ρ 0))
  have hΦy' := (aemeasurable_potentialPhi D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ μ₁ μ₂ h₁ h₂
    y').aestronglyMeasurable
  have hΦy := (aemeasurable_potentialPhi D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ μ₁ μ₂ h₁ h₂
    y).aestronglyMeasurable
  let M₀ := C_tilde ^ 2 + max ρ 0 ^ 2 + 1
  let M₂ : C(closure D.omega.carrier, ℝ) × C(closure D.omega.carrier, ℝ) → ℝ :=
    fun _ ↦ max ρ 0 + C_tilde + 1
  have hbdd : ∀ p ∈ (Set.univ :
      Set (C(closure D.omega.carrier, ℝ) × C(closure D.omega.carrier, ℝ))),
      potentialPhi D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ y' p ≤ M₀ := fun p _ ↦
    potentialPhi_le_bound D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ hy'_le p
  have hlip : ∀ᵐ p ∂jointPrior μ₁ μ₂,
      |potentialPhi D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ y' p -
          potentialPhi D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ y p| ≤
        M₂ p * gammaNorm Γ₀ hΓ₀ (y' - y) := ae_of_all _ fun p ↦
    abs_potentialPhi_sub_le_bound D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ hy'_le hy_le p
  have hstab := (ProbabilityTheory.hellingerDist_gibbsPosterior_le_gibbsDataStabilityConst
    (π₀ := jointPrior μ₁ μ₂) (Φy := potentialPhi D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ y')
    (Φy' := potentialPhi D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ y) (M₂ := M₂)
    (B := Set.univ) (M₀ := M₀) (dY := gammaNorm Γ₀ hΓ₀ (y' - y)) MeasurableSet.univ (by simp)
    hΦy' hΦy (ae_of_all _ (potentialPhi_nonneg _ _ _ _ _ _ _ _ _ _ y'))
    (ae_of_all _ (potentialPhi_nonneg _ _ _ _ _ _ _ _ _ _ y))
    hbdd (gammaNorm_nonneg _ _ _) (integrable_const ((max ρ 0 + C_tilde + 1) ^ 2)) hlip).1
  have hstab_eq : ProbabilityTheory.gibbsDataStabilityConst (jointPrior μ₁ μ₂) Set.univ M₀ *
      √(∫ p, M₂ p ^ 2 ∂jointPrior μ₁ μ₂) = C ρ := by
    rw [ProbabilityTheory.gibbsDataStabilityConst_def, probReal_univ]
    have hM2_nn : 0 ≤ max ρ 0 + C_tilde + 1 := by positivity
    simp only [M₂, integral_const, probReal_univ, smul_eq_mul, one_mul,
      Real.sqrt_sq hM2_nn, Real.sqrt_one, mul_one, div_one]; rfl
  rw [posteriorMeasure_def, posteriorMeasure_def]
  exact hstab.trans_eq (by rw [hstab_eq])

/-- Every level-set map `levelSetMap D S bgVal u` belongs to `MemLp ... 2` on
`volume.restrict D.omega.carrier`. -/
theorem memLp_levelSetMap {L M : ℕ} (D : ElectrodeDomain E L) (S : LevelSetSpec M)
    {bgVal : ℝ} (hbg : 0 < bgVal) (u : C(closure D.omega.carrier, ℝ)) :
    MemLp (levelSetMap D S bgVal u) 2 (volume.restrict D.omega.carrier) := by
  have : IsFiniteMeasure (volume.restrict D.omega.carrier) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact D.isBounded.measure_lt_top⟩
  refine MemLp.of_bound (measurable_levelSetMap D S bgVal u).aestronglyMeasurable
    (levelSetUpperBound S bgVal) (ae_of_all _ fun x ↦ ?_)
  simpa only [Real.norm_eq_abs] using abs_levelSetMap_le D S hbg u x

/-- Canonical $L^2(\Omega)$ coefficient representative `levelSetCoeffLp` of `levelSetMap`. -/
def levelSetCoeffLp {L M : ℕ} (D : ElectrodeDomain E L) (S : LevelSetSpec M)
    (bgVal : ℝ) (hbg : 0 < bgVal) (u : C(closure D.omega.carrier, ℝ)) :
    Lp ℝ 2 (volume.restrict D.omega.carrier) :=
  (memLp_levelSetMap D S hbg u).toLp (levelSetMap D S bgVal u)

/-- Unfolding equation for `levelSetCoeffLp`. -/
theorem levelSetCoeffLp_def {L M : ℕ} (D : ElectrodeDomain E L) (S : LevelSetSpec M)
    (bgVal : ℝ) (hbg : 0 < bgVal) (u : C(closure D.omega.carrier, ℝ)) :
    levelSetCoeffLp D S bgVal hbg u =
      (memLp_levelSetMap D S hbg u).toLp (levelSetMap D S bgVal u) := by rfl

/-- Pair of $L^2(\Omega)$ level-set coefficients $(H_1(u_1), H_2(u_2)) \in L^2(\Omega)^2$. -/
def levelSetPairLp {L M₁ M₂ : ℕ} (D : ElectrodeDomain E L)
    (S₁ : LevelSetSpec M₁) (S₂ : LevelSetSpec M₂)
    (bgVal₁ bgVal₂ : ℝ) (hbg₁ : 0 < bgVal₁) (hbg₂ : 0 < bgVal₂)
    (p : C(closure D.omega.carrier, ℝ) × C(closure D.omega.carrier, ℝ)) :
    Lp ℝ 2 (volume.restrict D.omega.carrier) × Lp ℝ 2 (volume.restrict D.omega.carrier) :=
  (levelSetCoeffLp D S₁ bgVal₁ hbg₁ p.1, levelSetCoeffLp D S₂ bgVal₂ hbg₂ p.2)

/-- Unfolding equation for `levelSetPairLp`. -/
theorem levelSetPairLp_def {L M₁ M₂ : ℕ} (D : ElectrodeDomain E L)
    (S₁ : LevelSetSpec M₁) (S₂ : LevelSetSpec M₂)
    (bgVal₁ bgVal₂ : ℝ) (hbg₁ : 0 < bgVal₁) (hbg₂ : 0 < bgVal₂)
    (p : C(closure D.omega.carrier, ℝ) × C(closure D.omega.carrier, ℝ)) :
    levelSetPairLp D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ p =
      (levelSetCoeffLp D S₁ bgVal₁ hbg₁ p.1, levelSetCoeffLp D S₂ bgVal₂ hbg₂ p.2) := by rfl

/-- Every `levelSetCoeffLp` element agrees $\mathrm{vol}|_\Omega$-a.e. with `levelSetMap` and
hence represents an admissible parameter in $\mathcal{A}(\Omega)$ (`IsAdmissibleParameter D`). -/
theorem isAdmissibleParameter_ae_levelSetCoeffLp {L M : ℕ} (D : ElectrodeDomain E L)
    (S : LevelSetSpec M) {bgVal : ℝ} (hbg : 0 < bgVal) (u : C(closure D.omega.carrier, ℝ)) :
    ∃ a : Amb E → ℝ, IsAdmissibleParameter D a ∧
      (levelSetCoeffLp D S bgVal hbg u : Amb E → ℝ) =ᵐ[volume.restrict D.omega.carrier] a := by
  refine ⟨levelSetMap D S bgVal u, isAdmissibleParameter_levelSetMap D S hbg u, ?_⟩
  rw [levelSetCoeffLp_def]
  exact (memLp_levelSetMap D S hbg u).coeFn_toLp

/-- Both components of `levelSetPairLp` represent admissible parameters in $\mathcal{A}(\Omega)$
$\mathrm{vol}|_\Omega$-almost everywhere. -/
theorem isAdmissibleParameter_ae_levelSetPairLp {L M₁ M₂ : ℕ} (D : ElectrodeDomain E L)
    (S₁ : LevelSetSpec M₁) (S₂ : LevelSetSpec M₂)
    {bgVal₁ bgVal₂ : ℝ} (hbg₁ : 0 < bgVal₁) (hbg₂ : 0 < bgVal₂)
    (p : C(closure D.omega.carrier, ℝ) × C(closure D.omega.carrier, ℝ)) :
    (∃ a : Amb E → ℝ, IsAdmissibleParameter D a ∧
        ((levelSetPairLp D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ p).1 : Amb E → ℝ)
          =ᵐ[volume.restrict D.omega.carrier] a) ∧
      (∃ b : Amb E → ℝ, IsAdmissibleParameter D b ∧
        ((levelSetPairLp D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ p).2 : Amb E → ℝ)
          =ᵐ[volume.restrict D.omega.carrier] b) :=
  ⟨isAdmissibleParameter_ae_levelSetCoeffLp D S₁ hbg₁ p.1,
    isAdmissibleParameter_ae_levelSetCoeffLp D S₂ hbg₂ p.2⟩

private lemma continuousAt_levelSetCoeffLp {L M : ℕ} (D : ElectrodeDomain E L)
    (S : LevelSetSpec M) {bgVal : ℝ} (hbg : 0 < bgVal)
    (u : C(closure D.omega.carrier, ℝ))
    (h_null : ∀ j : Fin (M + 1),
      (volume.restrict D.omega.carrier) (levelSetThresholdSet D S u j) = 0) :
    ContinuousAt (levelSetCoeffLp D S bgVal hbg) u := by
  have : CompactSpace (closure D.omega.carrier) :=
    isCompact_iff_compactSpace.mp D.isBounded.isCompact_closure
  let μΩ := volume.restrict D.omega.carrier
  have : IsFiniteMeasure μΩ :=
    ⟨by rw [Measure.restrict_apply_univ]; exact D.isBounded.measure_lt_top⟩
  rw [ContinuousAt, tendsto_nhds_iff_seq_tendsto]
  intro u_n hu_n
  have h_ae : ∀ᵐ x ∂μΩ, Tendsto (fun n ↦ levelSetMap D S bgVal (u_n n) x) atTop
      (𝓝 (levelSetMap D S bgVal u x)) :=
    ae_tendsto_levelSetMap D S bgVal u h_null u_n hu_n
  have h_int_tendsto : Tendsto (fun n ↦ ∫ x,
      (levelSetMap D S bgVal (u_n n) x - levelSetMap D S bgVal u x) ^ 2 ∂μΩ) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ : Amb E, (0 : ℝ) ∂μΩ := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence
      (fun _ ↦ (2 * levelSetUpperBound S bgVal) ^ 2)
      (fun n ↦ (((measurable_levelSetMap D S bgVal (u_n n)).sub
        (measurable_levelSetMap D S bgVal u)).pow_const 2).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ ae_of_all _ fun x ↦ ?_) ?_
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hdiff : |levelSetMap D S bgVal (u_n n) x - levelSetMap D S bgVal u x| ≤
          2 * levelSetUpperBound S bgVal := by
        calc |levelSetMap D S bgVal (u_n n) x - levelSetMap D S bgVal u x|
            ≤ |levelSetMap D S bgVal (u_n n) x| + |levelSetMap D S bgVal u x| := abs_sub _ _
          _ ≤ levelSetUpperBound S bgVal + levelSetUpperBound S bgVal :=
              add_le_add (abs_levelSetMap_le D S hbg (u_n n) x) (abs_levelSetMap_le D S hbg u x)
          _ = 2 * levelSetUpperBound S bgVal := by ring
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
    · filter_upwards [h_ae] with x hx
      have hsub := hx.sub (tendsto_const_nhds (x := levelSetMap D S bgVal u x))
      rw [sub_self] at hsub
      simpa using hsub.pow 2
  have h_norm_sq : ∀ n, ‖levelSetCoeffLp D S bgVal hbg (u_n n) -
      levelSetCoeffLp D S bgVal hbg u‖ ^ 2 =
      ∫ x, (levelSetMap D S bgVal (u_n n) x - levelSetMap D S bgVal u x) ^ 2 ∂μΩ := by
    intro n
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    have hsub : (↑(levelSetCoeffLp D S bgVal hbg (u_n n) - levelSetCoeffLp D S bgVal hbg u) :
        Amb E → ℝ) =ᵐ[μΩ]
        fun x ↦ levelSetMap D S bgVal (u_n n) x - levelSetMap D S bgVal u x := by
      filter_upwards [Lp.coeFn_sub (levelSetCoeffLp D S bgVal hbg (u_n n))
        (levelSetCoeffLp D S bgVal hbg u),
        (memLp_levelSetMap D S hbg (u_n n)).coeFn_toLp,
        (memLp_levelSetMap D S hbg u).coeFn_toLp] with x h1 h2 h3
      rw [h1]
      dsimp only [Pi.sub_apply]
      simp_rw [levelSetCoeffLp_def]
      rw [h2, h3]
    filter_upwards [hsub] with x hx
    rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Function.comp_def, ← h_norm_sq, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp h_int_tendsto

/-- Almost-everywhere measurability of `levelSetCoeffLp` under a prior whose samples a.s. have
zero-measure level sets. -/
theorem aemeasurable_levelSetCoeffLp {L M : ℕ} (D : ElectrodeDomain E L)
    (S : LevelSetSpec M) {bgVal : ℝ} (hbg : 0 < bgVal)
    [MeasurableSpace (C(closure D.omega.carrier, ℝ))]
    [BorelSpace (C(closure D.omega.carrier, ℝ))]
    [MeasurableSpace (Lp ℝ 2 (volume.restrict D.omega.carrier))]
    [BorelSpace (Lp ℝ 2 (volume.restrict D.omega.carrier))]
    (μ : Measure (C(closure D.omega.carrier, ℝ)))
    (h_null : ∀ᵐ u ∂μ, ∀ j : Fin (M + 1),
      (volume.restrict D.omega.carrier) (levelSetThresholdSet D S u j) = 0) :
    AEMeasurable (levelSetCoeffLp D S bgVal hbg) μ := by
  have : CompactSpace (closure D.omega.carrier) :=
    isCompact_iff_compactSpace.mp D.isBounded.isCompact_closure
  let T := {u : C(closure D.omega.carrier, ℝ) | ContinuousAt (levelSetCoeffLp D S bgVal hbg) u}
  have hT_meas : MeasurableSet T :=
    (IsGδ.setOfPred_continuousAt (levelSetCoeffLp D S bgVal hbg)).measurableSet
  have h_res : AEMeasurable (levelSetCoeffLp D S bgVal hbg) (μ.restrict T) :=
    ContinuousOn.aemeasurable (fun _ hu ↦ hu.continuousWithinAt) hT_meas
  have h_ae : ∀ᵐ u ∂μ, u ∈ T := h_null.mono fun u hu ↦ continuousAt_levelSetCoeffLp D S hbg u hu
  rwa [Measure.restrict_eq_self_of_ae_mem h_ae] at h_res

/-- Almost-everywhere measurability of `levelSetPairLp` under `jointPrior μ₁ μ₂`. -/
theorem aemeasurable_levelSetPairLp {L M₁ M₂ : ℕ} (D : ElectrodeDomain E L)
    (S₁ : LevelSetSpec M₁) (S₂ : LevelSetSpec M₂) {bgVal₁ bgVal₂ : ℝ}
    (hbg₁ : 0 < bgVal₁) (hbg₂ : 0 < bgVal₂)
    [MeasurableSpace (C(closure D.omega.carrier, ℝ))]
    [BorelSpace (C(closure D.omega.carrier, ℝ))]
    [MeasurableSpace (Lp ℝ 2 (volume.restrict D.omega.carrier))]
    [BorelSpace (Lp ℝ 2 (volume.restrict D.omega.carrier))]
    (μ₁ μ₂ : Measure (C(closure D.omega.carrier, ℝ)))
    (h₁ : ∀ᵐ u₁ ∂μ₁, ∀ j : Fin (M₁ + 1),
      (volume.restrict D.omega.carrier) (levelSetThresholdSet D S₁ u₁ j) = 0)
    (h₂ : ∀ᵐ u₂ ∂μ₂, ∀ j : Fin (M₂ + 1),
      (volume.restrict D.omega.carrier) (levelSetThresholdSet D S₂ u₂ j) = 0) :
    AEMeasurable (levelSetPairLp D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂) (jointPrior μ₁ μ₂) := by
  rw [jointPrior_def]
  exact ((aemeasurable_levelSetCoeffLp D S₁ hbg₁ μ₁ h₁).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (μ := μ₁) (ν := μ₂))).prodMk
    ((aemeasurable_levelSetCoeffLp D S₂ hbg₂ μ₂ h₂).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := μ₁) (ν := μ₂)))

/-- Pushforward prior on admissible coefficient pairs $(a, b) \in L^2(\Omega)^2$ (Section 4,
line 313). -/
def admissiblePrior {L M₁ M₂ : ℕ} (D : ElectrodeDomain E L) (S₁ : LevelSetSpec M₁)
    (S₂ : LevelSetSpec M₂) (bgVal₁ bgVal₂ : ℝ) (hbg₁ : 0 < bgVal₁) (hbg₂ : 0 < bgVal₂)
    [MeasurableSpace (C(closure D.omega.carrier, ℝ))]
    [MeasurableSpace (Lp ℝ 2 (volume.restrict D.omega.carrier))]
    (μ₁ μ₂ : Measure (C(closure D.omega.carrier, ℝ))) :
    Measure (Lp ℝ 2 (volume.restrict D.omega.carrier) ×
      Lp ℝ 2 (volume.restrict D.omega.carrier)) :=
  (jointPrior μ₁ μ₂).map (levelSetPairLp D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂)

/-- Unfolding equation for `admissiblePrior`. -/
theorem admissiblePrior_def {L M₁ M₂ : ℕ} (D : ElectrodeDomain E L) (S₁ : LevelSetSpec M₁)
    (S₂ : LevelSetSpec M₂) (bgVal₁ bgVal₂ : ℝ) (hbg₁ : 0 < bgVal₁) (hbg₂ : 0 < bgVal₂)
    [MeasurableSpace (C(closure D.omega.carrier, ℝ))]
    [MeasurableSpace (Lp ℝ 2 (volume.restrict D.omega.carrier))]
    (μ₁ μ₂ : Measure (C(closure D.omega.carrier, ℝ))) :
    admissiblePrior D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ μ₁ μ₂ =
      (jointPrior μ₁ μ₂).map (levelSetPairLp D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂) := by rfl

/-- Pushforward posterior on admissible coefficient pairs $(a, b) \in L^2(\Omega)^2$. -/
def admissiblePosterior {L J M₁ M₂ : ℕ} (D : ElectrodeDomain E L)
    (S₁ : LevelSetSpec M₁) (S₂ : LevelSetSpec M₂) (bgVal₁ bgVal₂ : ℝ)
    (hbg₁ : 0 < bgVal₁) (hbg₂ : 0 < bgVal₂) (F : Fin J → EuclideanSpace ℝ (Fin L))
    (Γ₀ : Matrix (Fin L) (Fin L) ℝ) (hΓ₀ : Γ₀.PosDef)
    [MeasurableSpace (C(closure D.omega.carrier, ℝ))]
    [MeasurableSpace (Lp ℝ 2 (volume.restrict D.omega.carrier))]
    (μ₁ μ₂ : Measure (C(closure D.omega.carrier, ℝ)))
    (y : EuclideanSpace ℝ (Fin L × Fin J)) :
    Measure (Lp ℝ 2 (volume.restrict D.omega.carrier) ×
      Lp ℝ 2 (volume.restrict D.omega.carrier)) :=
  (posteriorMeasure D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ μ₁ μ₂ y).map
    (levelSetPairLp D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂)

/-- Unfolding equation for `admissiblePosterior`. -/
theorem admissiblePosterior_def {L J M₁ M₂ : ℕ} (D : ElectrodeDomain E L)
    (S₁ : LevelSetSpec M₁) (S₂ : LevelSetSpec M₂) (bgVal₁ bgVal₂ : ℝ)
    (hbg₁ : 0 < bgVal₁) (hbg₂ : 0 < bgVal₂) (F : Fin J → EuclideanSpace ℝ (Fin L))
    (Γ₀ : Matrix (Fin L) (Fin L) ℝ) (hΓ₀ : Γ₀.PosDef)
    [MeasurableSpace (C(closure D.omega.carrier, ℝ))]
    [MeasurableSpace (Lp ℝ 2 (volume.restrict D.omega.carrier))]
    (μ₁ μ₂ : Measure (C(closure D.omega.carrier, ℝ)))
    (y : EuclideanSpace ℝ (Fin L × Fin J)) :
    admissiblePosterior D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ μ₁ μ₂ y =
      (posteriorMeasure D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ μ₁ μ₂ y).map
        (levelSetPairLp D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂) := by rfl

/-- `admissiblePrior` is a probability measure. -/
theorem isProbabilityMeasure_admissiblePrior {L M₁ M₂ : ℕ} (D : ElectrodeDomain E L)
    (S₁ : LevelSetSpec M₁) (S₂ : LevelSetSpec M₂) {bgVal₁ bgVal₂ : ℝ}
    (hbg₁ : 0 < bgVal₁) (hbg₂ : 0 < bgVal₂)
    [MeasurableSpace (C(closure D.omega.carrier, ℝ))]
    [BorelSpace (C(closure D.omega.carrier, ℝ))]
    [MeasurableSpace (Lp ℝ 2 (volume.restrict D.omega.carrier))]
    [BorelSpace (Lp ℝ 2 (volume.restrict D.omega.carrier))]
    (μ₁ μ₂ : Measure (C(closure D.omega.carrier, ℝ)))
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h₁ : ∀ᵐ u₁ ∂μ₁, ∀ j : Fin (M₁ + 1),
      (volume.restrict D.omega.carrier) (levelSetThresholdSet D S₁ u₁ j) = 0)
    (h₂ : ∀ᵐ u₂ ∂μ₂, ∀ j : Fin (M₂ + 1),
      (volume.restrict D.omega.carrier) (levelSetThresholdSet D S₂ u₂ j) = 0) :
    IsProbabilityMeasure (admissiblePrior D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ μ₁ μ₂) := by
  have : IsProbabilityMeasure (jointPrior μ₁ μ₂) := by rw [jointPrior_def]; infer_instance
  rw [admissiblePrior_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (aemeasurable_levelSetPairLp D S₁ S₂ hbg₁ hbg₂ μ₁ μ₂ h₁ h₂)).mpr this

/-- `admissiblePosterior` is a probability measure. -/
theorem isProbabilityMeasure_admissiblePosterior {L J M₁ M₂ : ℕ} (D : ElectrodeDomain E L)
    (S₁ : LevelSetSpec M₁) (S₂ : LevelSetSpec M₂) (bgVal₁ bgVal₂ : ℝ)
    (hbg₁ : 0 < bgVal₁) (hbg₂ : 0 < bgVal₂) (F : Fin J → EuclideanSpace ℝ (Fin L))
    (Γ₀ : Matrix (Fin L) (Fin L) ℝ) (hΓ₀ : Γ₀.PosDef)
    [MeasurableSpace (C(closure D.omega.carrier, ℝ))]
    [BorelSpace (C(closure D.omega.carrier, ℝ))]
    [MeasurableSpace (Lp ℝ 2 (volume.restrict D.omega.carrier))]
    [BorelSpace (Lp ℝ 2 (volume.restrict D.omega.carrier))]
    (μ₁ μ₂ : Measure (C(closure D.omega.carrier, ℝ)))
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h₁ : ∀ᵐ u₁ ∂μ₁, ∀ j : Fin (M₁ + 1),
      (volume.restrict D.omega.carrier) (levelSetThresholdSet D S₁ u₁ j) = 0)
    (h₂ : ∀ᵐ u₂ ∂μ₂, ∀ j : Fin (M₂ + 1),
      (volume.restrict D.omega.carrier) (levelSetThresholdSet D S₂ u₂ j) = 0)
    (y : EuclideanSpace ℝ (Fin L × Fin J)) :
    IsProbabilityMeasure
      (admissiblePosterior D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ μ₁ μ₂ y) := by
  have : IsProbabilityMeasure
      (posteriorMeasure D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ μ₁ μ₂ y) :=
    isProbabilityMeasure_posteriorMeasure D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ μ₁ μ₂ h₁ h₂ y
  have hH : AEMeasurable (levelSetPairLp D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂)
      (posteriorMeasure D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ μ₁ μ₂ y) :=
    (aemeasurable_levelSetPairLp D S₁ S₂ hbg₁ hbg₂ μ₁ μ₂ h₁ h₂).mono_ac
      (posteriorMeasure_absolutelyContinuous D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ μ₁ μ₂ y)
  rw [admissiblePosterior_def]
  exact (Measure.isProbabilityMeasure_map_iff hH).mpr this

/-- `admissiblePosterior` is absolutely continuous with respect to `admissiblePrior`. -/
theorem admissiblePosterior_absolutelyContinuous {L J M₁ M₂ : ℕ} (D : ElectrodeDomain E L)
    (S₁ : LevelSetSpec M₁) (S₂ : LevelSetSpec M₂) (bgVal₁ bgVal₂ : ℝ)
    (hbg₁ : 0 < bgVal₁) (hbg₂ : 0 < bgVal₂) (F : Fin J → EuclideanSpace ℝ (Fin L))
    (Γ₀ : Matrix (Fin L) (Fin L) ℝ) (hΓ₀ : Γ₀.PosDef)
    [MeasurableSpace (C(closure D.omega.carrier, ℝ))]
    [BorelSpace (C(closure D.omega.carrier, ℝ))]
    [MeasurableSpace (Lp ℝ 2 (volume.restrict D.omega.carrier))]
    [BorelSpace (Lp ℝ 2 (volume.restrict D.omega.carrier))]
    (μ₁ μ₂ : Measure (C(closure D.omega.carrier, ℝ)))
    (h₁ : ∀ᵐ u₁ ∂μ₁, ∀ j : Fin (M₁ + 1),
      (volume.restrict D.omega.carrier) (levelSetThresholdSet D S₁ u₁ j) = 0)
    (h₂ : ∀ᵐ u₂ ∂μ₂, ∀ j : Fin (M₂ + 1),
      (volume.restrict D.omega.carrier) (levelSetThresholdSet D S₂ u₂ j) = 0)
    (y : EuclideanSpace ℝ (Fin L × Fin J)) :
    admissiblePosterior D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ μ₁ μ₂ y ≪
      admissiblePrior D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ μ₁ μ₂ := by
  let H := levelSetPairLp D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂
  have hH := aemeasurable_levelSetPairLp D S₁ S₂ hbg₁ hbg₂ μ₁ μ₂ h₁ h₂
  have hac := posteriorMeasure_absolutelyContinuous D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ μ₁
    μ₂ y
  rw [admissiblePosterior_def, admissiblePrior_def,
    Measure.map_congr (hac.ae_eq hH.ae_eq_mk), Measure.map_congr hH.ae_eq_mk]
  exact hac.map hH.measurable_mk

/-- Data-processing contraction for pushforward posteriors: Hellinger distance on $L^2(\Omega)^2$
is bounded by the Hellinger distance on $C(\overline{\Omega})^2$ via `fDiv_sqrt_sub_one_sq` and
`fDiv_map_le`. -/
theorem hellingerDist_admissiblePosterior_le_posteriorMeasure {L J M₁ M₂ : ℕ}
    (D : ElectrodeDomain E L) (S₁ : LevelSetSpec M₁) (S₂ : LevelSetSpec M₂) (bgVal₁ bgVal₂ : ℝ)
    (hbg₁ : 0 < bgVal₁) (hbg₂ : 0 < bgVal₂) (F : Fin J → EuclideanSpace ℝ (Fin L))
    (Γ₀ : Matrix (Fin L) (Fin L) ℝ) (hΓ₀ : Γ₀.PosDef)
    [MeasurableSpace (C(closure D.omega.carrier, ℝ))]
    [BorelSpace (C(closure D.omega.carrier, ℝ))]
    [MeasurableSpace (Lp ℝ 2 (volume.restrict D.omega.carrier))]
    [BorelSpace (Lp ℝ 2 (volume.restrict D.omega.carrier))]
    (μ₁ μ₂ : Measure (C(closure D.omega.carrier, ℝ)))
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h₁ : ∀ᵐ u₁ ∂μ₁, ∀ j : Fin (M₁ + 1),
      (volume.restrict D.omega.carrier) (levelSetThresholdSet D S₁ u₁ j) = 0)
    (h₂ : ∀ᵐ u₂ ∂μ₂, ∀ j : Fin (M₂ + 1),
      (volume.restrict D.omega.carrier) (levelSetThresholdSet D S₂ u₂ j) = 0)
    (y y' : EuclideanSpace ℝ (Fin L × Fin J)) :
    InformationTheory.hellingerDist
        (admissiblePosterior D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ μ₁ μ₂ y')
        (admissiblePosterior D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ μ₁ μ₂ y) ≤
      InformationTheory.hellingerDist
        (posteriorMeasure D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ μ₁ μ₂ y')
        (posteriorMeasure D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ μ₁ μ₂ y) := by
  let H := levelSetPairLp D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂
  have hH := aemeasurable_levelSetPairLp D S₁ S₂ hbg₁ hbg₂ μ₁ μ₂ h₁ h₂
  let H' := hH.mk H
  let π := posteriorMeasure D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ μ₁ μ₂ y
  let π' := posteriorMeasure D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ μ₁ μ₂ y'
  have := isProbabilityMeasure_posteriorMeasure D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ μ₁ μ₂
    h₁ h₂ y
  have := isProbabilityMeasure_posteriorMeasure D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ μ₁ μ₂
    h₁ h₂ y'
  have hπ'_ac_prior := posteriorMeasure_absolutelyContinuous D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀
    hΓ₀ μ₁ μ₂ y'
  have hπ_ac_prior := posteriorMeasure_absolutelyContinuous D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀
    hΓ₀ μ₁ μ₂ y
  have hπ'_ac_π : π' ≪ π := hπ'_ac_prior.trans
    (jointPrior_absolutelyContinuous_posteriorMeasure D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀
      μ₁ μ₂ h₁ h₂ y)
  have hmap_π : π.map H = π.map H' := Measure.map_congr (hπ_ac_prior.ae_eq hH.ae_eq_mk)
  have hmap_π' : π'.map H = π'.map H' := Measure.map_congr (hπ'_ac_prior.ae_eq hH.ae_eq_mk)
  have : IsProbabilityMeasure (π.map H') :=
    (Measure.isProbabilityMeasure_map_iff hH.measurable_mk.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (π'.map H') :=
    (Measure.isProbabilityMeasure_map_iff hH.measurable_mk.aemeasurable).mpr inferInstance
  have hcvx : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ (√t - 1) ^ 2) := by
    refine ⟨convex_Ioi (0 : ℝ), fun x hx y hy u v hu hv huv ↦ ?_⟩
    have hx0 : 0 ≤ x := le_of_lt hx; have hy0 : 0 ≤ y := le_of_lt hy
    have hsq : u * √x + v * √y ≤ √(u * x + v * y) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ u * √x + v * √y)]
      refine Real.sqrt_le_sqrt ?_
      have h1 : (u + v) * (u * (√x) ^ 2 + v * (√y) ^ 2) - (u * √x + v * √y) ^ 2 =
          u * v * (√x - √y) ^ 2 := by ring
      rw [huv, one_mul, Real.sq_sqrt hx0, Real.sq_sqrt hy0] at h1
      linarith [mul_nonneg (mul_nonneg hu hv) (sq_nonneg (√x - √y))]
    have hexp {z : ℝ} (hz : 0 ≤ z) : (√z - 1) ^ 2 = z - 2 * √z + 1 := by
      rw [sub_sq, Real.sq_sqrt hz]; ring
    simp only [smul_eq_mul]
    rw [hexp (add_nonneg (mul_nonneg hu hx0) (mul_nonneg hv hy0)), hexp hx0, hexp hy0]; linarith
  have hf_dp := InformationTheory.fDiv_map_le hcvx (by simp) π' π hH.measurable_mk
  rw [InformationTheory.fDiv_sqrt_sub_one_sq (hπ'_ac_π.map hH.measurable_mk),
    InformationTheory.fDiv_sqrt_sub_one_sq hπ'_ac_π,
    ENNReal.ofReal_le_ofReal_iff (InformationTheory.hellingerSq_nonneg _ _)] at hf_dp
  rw [admissiblePosterior_def, admissiblePosterior_def, hmap_π', hmap_π,
    InformationTheory.hellingerDist_def, InformationTheory.hellingerDist_def]
  exact Real.sqrt_le_sqrt hf_dp

/-- **Theorem 5.2 (pushforward Hellinger–Lipschitz stability on $L^2(\Omega)^2$)**:
the pushforward posterior measure on admissible parameters in $L^2(\Omega)^2$ is Lipschitz
continuous in the data $y$ with respect to Hellinger distance. -/
theorem theorem_5_2_admissiblePosterior_hellinger_lipschitz {L J M₁ M₂ : ℕ}
    (D : ElectrodeDomain E L) (S₁ : LevelSetSpec M₁) (S₂ : LevelSetSpec M₂) (bgVal₁ bgVal₂ : ℝ)
    (hbg₁ : 0 < bgVal₁) (hbg₂ : 0 < bgVal₂) (F : Fin J → EuclideanSpace ℝ (Fin L))
    (Γ₀ : Matrix (Fin L) (Fin L) ℝ) (hΓ₀ : Γ₀.PosDef)
    [MeasurableSpace (C(closure D.omega.carrier, ℝ))]
    [BorelSpace (C(closure D.omega.carrier, ℝ))]
    [MeasurableSpace (Lp ℝ 2 (volume.restrict D.omega.carrier))]
    [BorelSpace (Lp ℝ 2 (volume.restrict D.omega.carrier))]
    (μ₁ μ₂ : Measure (C(closure D.omega.carrier, ℝ)))
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h₁ : ∀ᵐ u₁ ∂μ₁, ∀ j : Fin (M₁ + 1),
      (volume.restrict D.omega.carrier) (levelSetThresholdSet D S₁ u₁ j) = 0)
    (h₂ : ∀ᵐ u₂ ∂μ₂, ∀ j : Fin (M₂ + 1),
      (volume.restrict D.omega.carrier) (levelSetThresholdSet D S₂ u₂ j) = 0) :
    ∃ C : ℝ → ℝ, Continuous C ∧ (∀ ρ, 0 < C ρ) ∧
      ∀ (ρ : ℝ) (y y' : EuclideanSpace ℝ (Fin L × Fin J)),
        max (gammaNorm Γ₀ hΓ₀ y) (gammaNorm Γ₀ hΓ₀ y') ≤ ρ →
        InformationTheory.hellingerDist
          (admissiblePosterior D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ μ₁ μ₂ y')
          (admissiblePosterior D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ μ₁ μ₂ y) ≤
          C ρ * gammaNorm Γ₀ hΓ₀ (y' - y) := by
  obtain ⟨C, hC_cont, hC_pos, hC_lip⟩ :=
    theorem_5_2_hellinger_lipschitz D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ μ₁ μ₂ h₁ h₂
  refine ⟨C, hC_cont, hC_pos, fun ρ y y' hmax ↦ ?_⟩
  exact (hellingerDist_admissiblePosterior_le_posteriorMeasure D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂
    F Γ₀ hΓ₀ μ₁ μ₂ h₁ h₂ y y').trans (hC_lip ρ y y' hmax)

end HellingerStabilityAndPushforward

section ConcreteWitness

/-- **Concrete joint non-vacuity witness**: on the 2-electrode unit disc
`unitDiscElectrodeDomain` with `affineFieldGaussianPrior unitDiscElectrodeDomain` for both
$\mu_1, \mu_2$, $J = 1$, $\Gamma_0 = I_2$, non-trivial flux `F`, non-trivial bi-level
`LevelSetSpec 1` specifications (`bgVal₁ = 1, a_fore = 5`, `bgVal₂ = 0.1, b_fore = 0.5`), all
hypotheses and conclusions of `lemma_5_1_part1`, `lemma_5_1_part2`, `lemma_5_1_part3`,
`partitionZ_bounds`, `rnDeriv_posteriorMeasure`, `theorem_5_2_hellinger_lipschitz`, and the
pushforward prior/posterior on $L^2(\Omega)^2$ hold simultaneously. -/
theorem exists_concrete_bayesian_levelSet_witness :
    let _ : MeasurableSpace (C(closure unitDiscElectrodeDomain.omega.carrier, ℝ)) := borel _
    let _ : MeasurableSpace (Lp ℝ 2 (volume.restrict unitDiscElectrodeDomain.omega.carrier)) :=
      borel _
    let D := unitDiscElectrodeDomain
    let μ := affineFieldGaussianPrior D
    let Γ₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let hΓ₀ : Γ₀.PosDef := Matrix.PosDef.one
    let F : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, -1]
    let bgVal₁ : ℝ := 1
    let bgVal₂ : ℝ := 0.1
    ∃ (S₁ S₂ : LevelSetSpec 1) (hbg₁ : 0 < bgVal₁) (hbg₂ : 0 < bgVal₂)
      (K K_tilde C : ℝ → ℝ),
      S₁.values 0 ≠ bgVal₁ ∧ S₂.values 0 ≠ bgVal₂ ∧ F 0 ≠ 0 ∧
      IsGaussian μ ∧ IsProbabilityMeasure μ ∧
      (∀ᵐ u₁ ∂μ, ∀ j : Fin 2,
        (volume.restrict D.omega.carrier) (levelSetThresholdSet D S₁ u₁ j) = 0) ∧
      (∀ᵐ u₂ ∂μ, ∀ j : Fin 2,
        (volume.restrict D.omega.carrier) (levelSetThresholdSet D S₂ u₂ j) = 0) ∧
      Continuous K ∧ (∀ ρ, 0 < K ρ) ∧
      (∀ (ρ : ℝ) (y : EuclideanSpace ℝ (Fin 2 × Fin 1))
          (p : C(closure D.omega.carrier, ℝ) × C(closure D.omega.carrier, ℝ)),
        gammaNorm Γ₀ hΓ₀ y ≤ ρ →
        0 ≤ potentialPhi D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ y p ∧
          potentialPhi D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ y p ≤ K ρ) ∧
      (∀ᵐ p ∂jointPrior μ μ,
        ContinuousAt (levelSetForwardMapG D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F) p ∧
          ∀ y : EuclideanSpace ℝ (Fin 2 × Fin 1),
            ContinuousAt (potentialPhi D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ y) p) ∧
      Continuous K_tilde ∧ (∀ ρ, 0 < K_tilde ρ) ∧
      (∀ (ρ : ℝ) (y₁ y₂ : EuclideanSpace ℝ (Fin 2 × Fin 1))
          (p : C(closure D.omega.carrier, ℝ) × C(closure D.omega.carrier, ℝ)),
        max (gammaNorm Γ₀ hΓ₀ y₁) (gammaNorm Γ₀ hΓ₀ y₂) ≤ ρ →
        |potentialPhi D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ y₁ p -
            potentialPhi D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ y₂ p| ≤
          K_tilde ρ * gammaNorm Γ₀ hΓ₀ (y₁ - y₂)) ∧
      (∀ (ρ : ℝ) (y : EuclideanSpace ℝ (Fin 2 × Fin 1)),
        gammaNorm Γ₀ hΓ₀ y ≤ ρ →
        Real.exp (-(levelSetForwardBound D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ ^ 2 +
            max ρ 0 ^ 2 + 1)) ≤
          partitionZ D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ (jointPrior μ μ) y) ∧
      (∀ y : EuclideanSpace ℝ (Fin 2 × Fin 1),
        0 < partitionZ D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ (jointPrior μ μ) y ∧
        partitionZ D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ (jointPrior μ μ) y ≤ 1 ∧
        IsProbabilityMeasure (posteriorMeasure D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ μ μ y) ∧
        posteriorMeasure D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ μ μ y ≪ jointPrior μ μ ∧
        (posteriorMeasure D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ μ μ y).rnDeriv
            (jointPrior μ μ) =ᵐ[jointPrior μ μ]
          fun p ↦ ENNReal.ofReal
            ((partitionZ D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ (jointPrior μ μ) y)⁻¹ *
              Real.exp (-potentialPhi D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ y p))) ∧
      Continuous C ∧ (∀ ρ, 0 < C ρ) ∧
      (∀ (ρ : ℝ) (y y' : EuclideanSpace ℝ (Fin 2 × Fin 1)),
        max (gammaNorm Γ₀ hΓ₀ y) (gammaNorm Γ₀ hΓ₀ y') ≤ ρ →
        InformationTheory.hellingerDist
            (posteriorMeasure D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ μ μ y')
            (posteriorMeasure D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ μ μ y) ≤
          C ρ * gammaNorm Γ₀ hΓ₀ (y' - y)) ∧
      IsProbabilityMeasure (admissiblePrior D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ μ μ) ∧
      (∀ y : EuclideanSpace ℝ (Fin 2 × Fin 1),
        IsProbabilityMeasure
          (admissiblePosterior D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ μ μ y) ∧
        admissiblePosterior D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ μ μ y ≪
          admissiblePrior D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ μ μ) ∧
      (∀ (ρ : ℝ) (y y' : EuclideanSpace ℝ (Fin 2 × Fin 1)),
        max (gammaNorm Γ₀ hΓ₀ y) (gammaNorm Γ₀ hΓ₀ y') ≤ ρ →
        InformationTheory.hellingerDist
            (admissiblePosterior D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ μ μ y')
            (admissiblePosterior D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ μ μ y) ≤
          C ρ * gammaNorm Γ₀ hΓ₀ (y' - y)) := by
  let _ : MeasurableSpace (C(closure unitDiscElectrodeDomain.omega.carrier, ℝ)) := borel _
  let _ : BorelSpace (C(closure unitDiscElectrodeDomain.omega.carrier, ℝ)) := ⟨rfl⟩
  let _ : MeasurableSpace (Lp ℝ 2 (volume.restrict unitDiscElectrodeDomain.omega.carrier)) :=
    borel _
  let _ : BorelSpace (Lp ℝ 2 (volume.restrict unitDiscElectrodeDomain.omega.carrier)) := ⟨rfl⟩
  let D := unitDiscElectrodeDomain; let μ := affineFieldGaussianPrior D
  let Γ₀ : Matrix (Fin 2) (Fin 2) ℝ := 1; have hΓ₀ : Γ₀.PosDef := Matrix.PosDef.one
  let F : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, -1]
  let bgVal₁ : ℝ := 1; let bgVal₂ : ℝ := 0.1
  have hbg₁ : 0 < bgVal₁ := zero_lt_one; have hbg₂ : 0 < bgVal₂ := by norm_num
  have hthr : StrictMono (![0, 1] : Fin 2 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  let S₁ : LevelSetSpec 1 := ⟨![0, 1], hthr, ![5], fun i ↦ by fin_cases i; norm_num⟩
  let S₂ : LevelSetSpec 1 := ⟨![0, 1], hthr, ![0.5], fun i ↦ by fin_cases i; norm_num⟩
  have hμ_gauss : IsGaussian μ := instIsGaussianAffineFieldGaussianPrior D
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  have hnondeg : ∀ᵐ x ∂volume.restrict (D.omega : Set (Amb ℝ)),
      ∀ hx : x ∈ (D.omega : Set (Amb ℝ)),
        have : CompactSpace (closure (D.omega : Set (Amb ℝ))) :=
          isCompact_iff_compactSpace.mp D.isBounded.isCompact_closure
        Var[ContinuousMap.evalCLM ℝ (M := ℝ) (⟨x, subset_closure hx⟩ :
          closure (D.omega : Set (Amb ℝ))); μ] ≠ 0 :=
    ae_of_all _ fun x hx ↦ variance_evalCLM_affineFieldGaussianPrior_ne_zero D
      ⟨x, subset_closure hx⟩
  have h_null₁ := ae_levelSetThresholdSet_null_of_isGaussian D S₁ μ hnondeg
  have h_null₂ := ae_levelSetThresholdSet_null_of_isGaussian D S₂ μ hnondeg
  obtain ⟨K, hK_cont, hK_pos, hK⟩ := lemma_5_1_part1 D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀
  have h51_2 := lemma_5_1_part2 D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ μ μ h_null₁ h_null₂
  obtain ⟨K_tilde, hKt_cont, hKt_pos, hKt⟩ :=
    lemma_5_1_part3 D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀
  have hZ := partitionZ_bounds D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ μ μ h_null₁ h_null₂
  obtain ⟨C, hC_cont, hC_pos, hC⟩ :=
    theorem_5_2_hellinger_lipschitz D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ μ μ h_null₁ h_null₂
  have hF0 : F 0 ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [F] at h0
  refine ⟨S₁, S₂, hbg₁, hbg₂, K, K_tilde, C, by norm_num [S₁, bgVal₁], by norm_num [S₂, bgVal₂],
    hF0, hμ_gauss, hμ_prob, h_null₁, h_null₂, hK_cont, hK_pos, hK, h51_2, hKt_cont, hKt_pos, hKt,
    fun ρ y hy ↦ (hZ ρ y hy).1, fun y ↦ ?_, hC_cont, hC_pos, hC,
    isProbabilityMeasure_admissiblePrior D S₁ S₂ hbg₁ hbg₂ μ μ h_null₁ h_null₂, fun y ↦
    ⟨isProbabilityMeasure_admissiblePosterior D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ μ μ h_null₁
      h_null₂ y, admissiblePosterior_absolutelyContinuous D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀
      μ μ h_null₁ h_null₂ y⟩, fun ρ y y' hmax ↦ ?_⟩
  · have hZy := partitionZ_pos_and_le_one D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀ hΓ₀ μ μ h_null₁
      h_null₂ y
    exact ⟨hZy.1, hZy.2, isProbabilityMeasure_posteriorMeasure D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F
      Γ₀ hΓ₀ μ μ h_null₁ h_null₂ y, posteriorMeasure_absolutelyContinuous D S₁ S₂ bgVal₁ bgVal₂
      hbg₁ hbg₂ F Γ₀ hΓ₀ μ μ y, rnDeriv_posteriorMeasure D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F Γ₀
      hΓ₀ μ μ h_null₁ h_null₂ y⟩
  · exact (hellingerDist_admissiblePosterior_le_posteriorMeasure D S₁ S₂ bgVal₁ bgVal₂ hbg₁ hbg₂ F
      Γ₀ hΓ₀ μ μ h_null₁ h_null₂ y y').trans (hC ρ y y' hmax)

end ConcreteWitness

end

end Papers.arxiv_2404_11552

end
