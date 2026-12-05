module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Kadets, O. Zavarzina, "Strong Law of
   Large Numbers for Random Sets in Banach spaces", arXiv:2410.04832,
   https://arxiv.org/abs/2410.04832v1, DOI: https://doi.org/10.1007/s13398-025-01776-3. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04832.BochnerMultifunction
public import PaperLib.Analysis.Infratype.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
import PaperLib.Probability.Independence.BanachStrongLaw
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.Map

/-!
# Random Sets and the Three Forms of the Strong Law of Large Numbers

This module formalizes random sets, independence, identical distribution, envelope Bochner
integrability, and the three forms of the Strong Law of Large Numbers (full, intermediate, and
reduced) for both random vectors and random sets from V. Kadets and O. Zavarzina, *"Strong Law of
Large Numbers for Random Sets in Banach spaces"*, `arXiv:2410.04832v1` (`arXiv:2410.04832`).

## Main declarations

- `Papers.arxiv_2410_04832.IsRandomSet`,
  `Papers.arxiv_2410_04832.IndepRandomSets`,
  `Papers.arxiv_2410_04832.IdentDistribRandomSet`: $BC(X)$-valued random sets, mutual
  independence, and identical distribution via the Rådström embedding, together with intrinsic
  Hausdorff Borel characterizations, preservation under continuous linear maps, scalar products,
  and Minkowski sums, and Bochner integrability under separable, compact, or finite-dimensional
  envelopes.
- `Papers.arxiv_2410_04832.half_smul_pair_neg_one_one_add_self`: motivating non-convex atomic
  average $\frac{1}{2}\{-1, 1\} + \frac{1}{2}\{-1, 1\} = \{-1, 0, 1\} \neq \{-1, 1\}$.
- `Papers.arxiv_2410_04832.EnjoysVectorFullSLLN`,
  `Papers.arxiv_2410_04832.EnjoysVectorIntermediateSLLN`,
  `Papers.arxiv_2410_04832.EnjoysVectorReducedSLLN`: the three equivalent forms of the vector
  SLLN and their equivalence with Beck's $B$-convexity (`enjoysVectorFullSLLN_iff_isBConvex`).
- `Papers.arxiv_2410_04832.EnjoysSetFullSLLN`,
  `Papers.arxiv_2410_04832.EnjoysSetIntermediateSLLN`,
  `Papers.arxiv_2410_04832.EnjoysSetReducedSLLN`: the three forms of the SLLN for random sets,
  forward implications, equivalence between $\mu$-a.e. and pointwise uniform norm bounds, and
  $1$-dimensional non-cancellation witnesses `unitIntervalReal_sub_self_ne_zero` and
  `exists_randomSet_expectation_sub_expectation_ne_zero`.

## Source correspondence

- `main.tex`:
  - `main.tex:114-137` (Introduction): `EnjoysVectorFullSLLN`, `EnjoysVectorIntermediateSLLN`,
    `EnjoysVectorReducedSLLN`, `enjoysVectorFullSLLN_iff_intermediate`,
    `enjoysVectorIntermediateSLLN_iff_reduced`, `enjoysVectorFullSLLN_iff_reduced`,
    `enjoysVectorFullSLLN_iff_isBConvex`, `EnjoysSetFullSLLN`, `EnjoysSetIntermediateSLLN`,
    `EnjoysSetReducedSLLN`, `EnjoysSetFullSLLN.to_intermediate`,
    `EnjoysSetIntermediateSLLN.to_reduced`, `unitIntervalReal_sub_self_ne_zero`,
    `exists_randomSet_expectation_sub_expectation_ne_zero`.
  - `main.tex:225-232`: `half_smul_pair_neg_one_one_add_self`, `IsRandomSet`,
    `isRandomSet_iff_isOpen_preimage`, `isRandomSet_iff_measurable_hausdorff`, `IndepRandomSets`,
    `IdentDistribRandomSet`.

## Formalization Notes

None. Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2410_04832

open MeasureTheory ProbabilityTheory Filter Metric Set
open scoped Topology ENNReal NNReal Pointwise
local notation "NormedSpace.IsBConvex" => PaperLib.Infratype.IsBConvex ℝ

/-! ### 1. Random Sets, Expectation, Independence, and Identical Distribution -/

section NonConvexMotivation

/-- Motivating non-convex atomic Minkowski average on $\mathbb{R}$:
$\frac{1}{2}\{-1, 1\} + \frac{1}{2}\{-1, 1\} = \{-1, 0, 1\} \neq \{-1, 1\}$. -/
theorem half_smul_pair_neg_one_one_add_self :
    ((1 / 2 : ℝ) • ({-1, 1} : Set ℝ) + (1 / 2 : ℝ) • ({-1, 1} : Set ℝ)) = {-1, 0, 1} ∧
      ((1 / 2 : ℝ) • ({-1, 1} : Set ℝ) + (1 / 2 : ℝ) • ({-1, 1} : Set ℝ)) ≠ {-1, 1} := by
  have heq : ((1 / 2 : ℝ) • ({-1, 1} : Set ℝ) + (1 / 2 : ℝ) • ({-1, 1} : Set ℝ)) =
      {-1, 0, 1} := by
    ext x
    simp only [Set.mem_add, Set.mem_smul_set, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, ⟨a, rfl | rfl, rfl⟩, _, ⟨b, rfl | rfl, rfl⟩, rfl⟩ <;> norm_num
    · rintro (rfl | rfl | rfl)
      · exact ⟨-1 / 2, ⟨-1, Or.inl rfl, by ring⟩, -1 / 2, ⟨-1, Or.inl rfl, by ring⟩, by ring⟩
      · exact ⟨-1 / 2, ⟨-1, Or.inl rfl, by ring⟩, 1 / 2, ⟨1, Or.inr rfl, by ring⟩, by ring⟩
      · exact ⟨1 / 2, ⟨1, Or.inr rfl, by ring⟩, 1 / 2, ⟨1, Or.inr rfl, by ring⟩, by ring⟩
  refine ⟨heq, ?_⟩
  rw [heq]
  intro hcontra
  have h0 : (0 : ℝ) ∈ ({-1, 1} : Set ℝ) := hcontra ▸ by simp
  norm_num at h0

end NonConvexMotivation

section RandomSets

variable {Ω Ω₁ Ω₂ ι X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- $F : \Omega \to BC(X)$ is a *random set* if $R \circ F : \Omega \to Z(X)$ is Borel
measurable. -/
def IsRandomSet (F : Ω → ClosedBoundedConvex X) : Prop :=
  @Measurable Ω (RadstromSpace X) _ (borel (RadstromSpace X)) (fun ω ↦ radstromEmb (F ω))

/-- Definitional unfolding of `IsRandomSet`. -/
theorem isRandomSet_def (F : Ω → ClosedBoundedConvex X) :
    IsRandomSet F =
      @Measurable Ω (RadstromSpace X) _ (borel (RadstromSpace X))
        (fun ω ↦ radstromEmb (F ω)) := by
  rfl

/-- Simp characterization of `IsRandomSet`. -/
@[simp]
theorem isRandomSet_iff {F : Ω → ClosedBoundedConvex X} :
    IsRandomSet F ↔
      @Measurable Ω (RadstromSpace X) _ (borel (RadstromSpace X))
        (fun ω ↦ radstromEmb (F ω)) := by
  rfl

/-- Open-preimage characterization: $F$ is a random set iff $(R \circ F)^{-1}(U)$ is measurable for
every open subset $U \subseteq Z(X)$. -/
theorem isRandomSet_iff_isOpen_preimage (F : Ω → ClosedBoundedConvex X) :
    IsRandomSet F ↔
      ∀ U : Set (RadstromSpace X), IsOpen U →
        MeasurableSet ((fun ω ↦ radstromEmb (F ω)) ⁻¹' U) := by
  rw [isRandomSet_iff]
  let _ : MeasurableSpace (RadstromSpace X) := borel (RadstromSpace X)
  have : BorelSpace (RadstromSpace X) := ⟨rfl⟩
  exact ⟨fun hF _ hU ↦ hF hU.measurableSet, fun h ↦ measurable_generateFrom fun U hU ↦ h U hU⟩

/-- Intrinsic Hausdorff Borel measurability characterization of `IsRandomSet`. -/
theorem isRandomSet_iff_measurable_hausdorff (F : Ω → ClosedBoundedConvex X) :
    IsRandomSet F ↔
      @Measurable Ω (ClosedBoundedConvex X) _ (borel (ClosedBoundedConvex X)) F := by
  rw [isRandomSet_iff, borel_closedBoundedConvex_eq_comap_radstromEmb,
    measurable_iff_comap_le, measurable_iff_comap_le, MeasurableSpace.comap_comp]
  rfl

/-- Constant multifunctions are random sets. -/
theorem isRandomSet_const (U : ClosedBoundedConvex X) : IsRandomSet (fun _ : Ω ↦ U) := by
  rw [isRandomSet_iff]
  let _ : MeasurableSpace (RadstromSpace X) := borel (RadstromSpace X)
  exact measurable_const

/-- Every simple multifunction is a random set. -/
theorem IsSimpleMultifunction.isRandomSet {F : Ω → ClosedBoundedConvex X}
    (hF : IsSimpleMultifunction F) : IsRandomSet F := by
  rw [isRandomSet_iff_measurable_hausdorff]
  obtain ⟨hfin, hmeas⟩ := (isSimpleMultifunction_iff_finite_range F).mp hF
  refine measurable_generateFrom fun V _ ↦ ?_
  have heq : F ⁻¹' V = ⋃ U ∈ Set.range F ∩ V, F ⁻¹' {U} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_range,
      Set.mem_singleton_iff]
    exact ⟨fun hV ↦ ⟨F ω, ⟨⟨ω, rfl⟩, hV⟩, rfl⟩, fun ⟨_, ⟨_, hV⟩, hω⟩ ↦ hω.symm ▸ hV⟩
  rw [heq]
  exact (hfin.inter_of_left V).measurableSet_biUnion fun U _ ↦ hmeas U

/-- Translating/adding a constant set preserves `IsRandomSet` without separability assumptions. -/
theorem IsRandomSet.add_const {F : Ω → ClosedBoundedConvex X} (hF : IsRandomSet F)
    (U : ClosedBoundedConvex X) : IsRandomSet (fun ω ↦ F ω + U) := by
  let _ : MeasurableSpace (RadstromSpace X) := borel (RadstromSpace X)
  have : BorelSpace (RadstromSpace X) := ⟨rfl⟩
  have hsum : Measurable (fun ω ↦ radstromEmb (F ω) + radstromEmb U) :=
    (continuous_id.add (continuous_const (y := radstromEmb U))).measurable.comp hF
  simpa only [isRandomSet_iff, radstromEmb_add] using hsum

/-- Continuous linear pushforward preserves `IsRandomSet`. -/
theorem IsRandomSet.map (T : X →L[ℝ] Y) {F : Ω → ClosedBoundedConvex X} (hF : IsRandomSet F) :
    IsRandomSet (fun ω ↦ (F ω).map T) := by
  let _ : MeasurableSpace (RadstromSpace X) := borel (RadstromSpace X)
  let _ : MeasurableSpace (RadstromSpace Y) := borel (RadstromSpace Y)
  have : BorelSpace (RadstromSpace X) := ⟨rfl⟩
  have : BorelSpace (RadstromSpace Y) := ⟨rfl⟩
  have hcomp : Measurable (fun ω ↦ radstromPushforwardL T (radstromEmb (F ω))) :=
    (radstromPushforwardL T).continuous.measurable.comp hF
  simpa only [isRandomSet_iff, radstromPushforwardL_radstromEmb] using hcomp

/-- Scalar multiplication of a fixed set `V` by a measurable real function `ψ` yields a random
set. -/
theorem IsRandomSet.smul_const {ψ : Ω → ℝ} (hψ : Measurable ψ) (V : ClosedBoundedConvex X) :
    IsRandomSet (fun ω ↦ ψ ω • V) := by
  rw [isRandomSet_iff_measurable_hausdorff]
  let _ : MeasurableSpace (ClosedBoundedConvex X) := borel (ClosedBoundedConvex X)
  have : BorelSpace (ClosedBoundedConvex X) := ⟨rfl⟩
  exact (continuous_id.smul continuous_const).measurable.comp hψ

/-- Singleton multifunction of a Borel-measurable vector function is a random set. -/
theorem IsRandomSet.singleton [MeasurableSpace X] [OpensMeasurableSpace X]
    {φ : Ω → X} (hφ : Measurable φ) :
    IsRandomSet (fun ω ↦ ClosedBoundedConvex.singleton (φ ω)) := by
  let _ : MeasurableSpace (RadstromSpace X) := borel (RadstromSpace X)
  have : BorelSpace (RadstromSpace X) := ⟨rfl⟩
  have hcomp : Measurable (fun ω ↦ singletonToRadstromL X (φ ω)) :=
    (singletonToRadstromL X).continuous.measurable.comp hφ
  simpa only [isRandomSet_iff, radstromEmb_singleton] using hcomp

/-- Evaluating a random set at $x^* \in S_{X^*}$ yields a measurable real random variable. -/
theorem IsRandomSet.measurable_radstromEmb_apply {F : Ω → ClosedBoundedConvex X}
    (hF : IsRandomSet F) (xStar : Metric.sphere (0 : StrongDual ℝ X) 1) :
    Measurable (fun ω ↦ radstromEmb (F ω) xStar) := by
  let _ : MeasurableSpace (RadstromSpace X) := borel (RadstromSpace X)
  have : BorelSpace (RadstromSpace X) := ⟨rfl⟩
  exact (BoundedContinuousFunction.evalCLM ℝ xStar).continuous.measurable.comp hF

/-- For any random set $F$, $\omega \mapsto \|F(\omega)\|$ is measurable. -/
theorem IsRandomSet.measurable_normSet {F : Ω → ClosedBoundedConvex X} (hF : IsRandomSet F) :
    Measurable (fun ω ↦ ClosedBoundedConvex.normSet (F ω : Set X)) := by
  let _ : MeasurableSpace (RadstromSpace X) := borel (RadstromSpace X)
  have : BorelSpace (RadstromSpace X) := ⟨rfl⟩
  have hcomp : Measurable (fun ω ↦ ‖radstromEmb (F ω)‖) := continuous_norm.measurable.comp hF
  simpa only [norm_radstromEmb] using hcomp

/-- Mutual independence of random sets $\{F_i\}_{i \in \iota}$, defined via mutual independence of
$\{R \circ F_i\}_{i \in \iota}$ in $Z(X)$. -/
def IndepRandomSets (F : ι → Ω → ClosedBoundedConvex X) (μ : Measure Ω) : Prop :=
  @ProbabilityTheory.iIndepFun Ω ι _ (fun _ ↦ RadstromSpace X)
    (fun _ ↦ borel (RadstromSpace X)) (fun i ω ↦ radstromEmb (F i ω)) μ

/-- Definitional unfolding of `IndepRandomSets`. -/
theorem indepRandomSets_def (F : ι → Ω → ClosedBoundedConvex X) (μ : Measure Ω) :
    IndepRandomSets F μ =
      @ProbabilityTheory.iIndepFun Ω ι _ (fun _ ↦ RadstromSpace X)
        (fun _ ↦ borel (RadstromSpace X)) (fun i ω ↦ radstromEmb (F i ω)) μ := by rfl

/-- Simp characterization of `IndepRandomSets`. -/
@[simp]
theorem indepRandomSets_iff {F : ι → Ω → ClosedBoundedConvex X} {μ : Measure Ω} :
    IndepRandomSets F μ ↔
      @ProbabilityTheory.iIndepFun Ω ι _ (fun _ ↦ RadstromSpace X)
        (fun _ ↦ borel (RadstromSpace X)) (fun i ω ↦ radstromEmb (F i ω)) μ := by rfl

/-- Intrinsic Hausdorff Borel independence characterization of `IndepRandomSets`. -/
theorem indepRandomSets_iff_iIndepFun_hausdorff (F : ι → Ω → ClosedBoundedConvex X)
    (μ : Measure Ω) :
    IndepRandomSets F μ ↔
      @ProbabilityTheory.iIndepFun Ω ι _ (fun _ ↦ ClosedBoundedConvex X)
        (fun _ ↦ borel (ClosedBoundedConvex X)) F μ := by
  rw [indepRandomSets_iff, iIndepFun_iff_iIndep, iIndepFun_iff_iIndep]
  simp only [borel_closedBoundedConvex_eq_comap_radstromEmb, MeasurableSpace.comap_comp]
  rfl

/-- Composing independent random sets with Hausdorff-Borel measurable maps preserves
`IndepRandomSets`. -/
theorem IndepRandomSets.comp_measurable_hausdorff {F : ι → Ω → ClosedBoundedConvex X}
    {μ : Measure Ω} (hF : IndepRandomSets F μ)
    (g : ι → ClosedBoundedConvex X → ClosedBoundedConvex Y)
    (hg : ∀ i, @Measurable (ClosedBoundedConvex X) (ClosedBoundedConvex Y)
      (borel (ClosedBoundedConvex X)) (borel (ClosedBoundedConvex Y)) (g i)) :
    IndepRandomSets (fun i ω ↦ g i (F i ω)) μ := by
  rw [indepRandomSets_iff_iIndepFun_hausdorff] at hF ⊢
  let _ : MeasurableSpace (ClosedBoundedConvex X) := borel (ClosedBoundedConvex X)
  let _ : MeasurableSpace (ClosedBoundedConvex Y) := borel (ClosedBoundedConvex Y)
  exact hF.comp g hg

/-- Continuous linear pushforward preserves mutual independence of random sets. -/
theorem IndepRandomSets.map (T : X →L[ℝ] Y) {F : ι → Ω → ClosedBoundedConvex X} {μ : Measure Ω}
    (hF : IndepRandomSets F μ) : IndepRandomSets (fun i ω ↦ (F i ω).map T) μ := by
  let _ : MeasurableSpace (RadstromSpace X) := borel (RadstromSpace X)
  let _ : MeasurableSpace (RadstromSpace Y) := borel (RadstromSpace Y)
  have : BorelSpace (RadstromSpace X) := ⟨rfl⟩
  have : BorelSpace (RadstromSpace Y) := ⟨rfl⟩
  simpa only [indepRandomSets_iff, Function.comp_def, radstromPushforwardL_radstromEmb] using
    hF.comp (fun _ ↦ radstromPushforwardL T) fun _ ↦ (radstromPushforwardL T).continuous.measurable

/-- Independent scalar random variables multiplying deterministic sets form independent random
sets. -/
theorem IndepRandomSets.of_smul_const {ψ : ι → Ω → ℝ} {μ : Measure Ω} (hψ : iIndepFun ψ μ)
    (V : ι → ClosedBoundedConvex X) : IndepRandomSets (fun i ω ↦ ψ i ω • V i) μ := by
  rw [indepRandomSets_iff_iIndepFun_hausdorff]
  let _ : MeasurableSpace (ClosedBoundedConvex X) := borel (ClosedBoundedConvex X)
  have : BorelSpace (ClosedBoundedConvex X) := ⟨rfl⟩
  exact hψ.comp (fun i t ↦ t • V i) fun i ↦ (continuous_id.smul continuous_const).measurable

/-- Evaluating independent random sets at any $x^* \in S_{X^*}$ gives independent real random
variables. -/
theorem IndepRandomSets.iIndepFun_radstromEmb_apply {F : ι → Ω → ClosedBoundedConvex X}
    {μ : Measure Ω} (hF : IndepRandomSets F μ) (xStar : Metric.sphere (0 : StrongDual ℝ X) 1) :
    iIndepFun (fun i ω ↦ radstromEmb (F i ω) xStar) μ := by
  let _ : MeasurableSpace (RadstromSpace X) := borel (RadstromSpace X)
  have : BorelSpace (RadstromSpace X) := ⟨rfl⟩
  exact hF.comp (fun _ ↦ BoundedContinuousFunction.evalCLM ℝ xStar)
    fun _ ↦ (BoundedContinuousFunction.evalCLM ℝ xStar).continuous.measurable

/-- Identical distribution of two $BC(X)$-valued random sets via $R \circ F_1$ and
$R \circ F_2$. -/
def IdentDistribRandomSet (F₁ : Ω₁ → ClosedBoundedConvex X) (F₂ : Ω₂ → ClosedBoundedConvex X)
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) : Prop :=
  @ProbabilityTheory.IdentDistrib Ω₁ Ω₂ (RadstromSpace X) _ _ (borel (RadstromSpace X))
    (fun ω ↦ radstromEmb (F₁ ω)) (fun ω ↦ radstromEmb (F₂ ω)) μ₁ μ₂

/-- Definitional unfolding of `IdentDistribRandomSet`. -/
theorem identDistribRandomSet_def (F₁ : Ω₁ → ClosedBoundedConvex X)
    (F₂ : Ω₂ → ClosedBoundedConvex X) (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) :
    IdentDistribRandomSet F₁ F₂ μ₁ μ₂ =
      @ProbabilityTheory.IdentDistrib Ω₁ Ω₂ (RadstromSpace X) _ _ (borel (RadstromSpace X))
        (fun ω ↦ radstromEmb (F₁ ω)) (fun ω ↦ radstromEmb (F₂ ω)) μ₁ μ₂ := by rfl

/-- Simp characterization of `IdentDistribRandomSet`. -/
@[simp]
theorem identDistribRandomSet_iff {F₁ : Ω₁ → ClosedBoundedConvex X}
    {F₂ : Ω₂ → ClosedBoundedConvex X} {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} :
    IdentDistribRandomSet F₁ F₂ μ₁ μ₂ ↔
      @ProbabilityTheory.IdentDistrib Ω₁ Ω₂ (RadstromSpace X) _ _ (borel (RadstromSpace X))
        (fun ω ↦ radstromEmb (F₁ ω)) (fun ω ↦ radstromEmb (F₂ ω)) μ₁ μ₂ := by rfl

/-- Symmetry of `IdentDistribRandomSet`. -/
theorem IdentDistribRandomSet.symm {F₁ : Ω₁ → ClosedBoundedConvex X}
    {F₂ : Ω₂ → ClosedBoundedConvex X} {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    (h : IdentDistribRandomSet F₁ F₂ μ₁ μ₂) : IdentDistribRandomSet F₂ F₁ μ₂ μ₁ := by
  rw [identDistribRandomSet_iff] at h ⊢
  let _ : MeasurableSpace (RadstromSpace X) := borel (RadstromSpace X)
  exact h.symm

/-- Continuous linear pushforward preserves `IdentDistribRandomSet`. -/
theorem IdentDistribRandomSet.map (T : X →L[ℝ] Y) {F₁ : Ω₁ → ClosedBoundedConvex X}
    {F₂ : Ω₂ → ClosedBoundedConvex X} {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    (h : IdentDistribRandomSet F₁ F₂ μ₁ μ₂) :
    IdentDistribRandomSet (fun ω ↦ (F₁ ω).map T) (fun ω ↦ (F₂ ω).map T) μ₁ μ₂ := by
  let _ : MeasurableSpace (RadstromSpace X) := borel (RadstromSpace X)
  let _ : MeasurableSpace (RadstromSpace Y) := borel (RadstromSpace Y)
  have : BorelSpace (RadstromSpace X) := ⟨rfl⟩
  have : BorelSpace (RadstromSpace Y) := ⟨rfl⟩
  simpa only [identDistribRandomSet_iff, Function.comp_def, radstromPushforwardL_radstromEmb] using
    h.comp (radstromPushforwardL T).continuous.measurable

/-- Identically distributed random sets on finite measure spaces have equal Bochner integrals. -/
theorem IdentDistribRandomSet.bochnerIntegral_eq [CompleteSpace X]
    {F₁ : Ω₁ → ClosedBoundedConvex X} {F₂ : Ω₂ → ClosedBoundedConvex X}
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (h : IdentDistribRandomSet F₁ F₂ μ₁ μ₂) :
    bochnerIntegral F₁ μ₁ = bochnerIntegral F₂ μ₂ := by
  let _ : MeasurableSpace (RadstromSpace X) := borel (RadstromSpace X)
  have : BorelSpace (RadstromSpace X) := ⟨rfl⟩
  apply radstromEmb_injective
  rw [radstromEmb_bochnerIntegral, radstromEmb_bochnerIntegral]
  exact h.integral_eq

/-- Bounded random sets taking values a.e. in a separable subset of `ClosedBoundedConvex X` are
Bochner integrable on finite measure spaces. -/
theorem IsRandomSet.isBochnerIntegrable_of_ae_mem_isSeparable [CompleteSpace X]
    {F : Ω → ClosedBoundedConvex X} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hF : IsRandomSet F) {S : Set (ClosedBoundedConvex X)} (hS : TopologicalSpace.IsSeparable S)
    (hmem : ∀ᵐ ω ∂μ, F ω ∈ S) {M : ℝ}
    (hbdd : ∀ᵐ ω ∂μ, ClosedBoundedConvex.normSet (F ω : Set X) ≤ M) :
    IsBochnerIntegrable F μ := by
  let _ : MeasurableSpace (RadstromSpace X) := borel (RadstromSpace X)
  have : BorelSpace (RadstromSpace X) := ⟨rfl⟩
  rw [isBochnerIntegrable_iff_integrable]
  have haesm : AEStronglyMeasurable (fun ω ↦ radstromEmb (F ω)) μ :=
    aestronglyMeasurable_iff_aemeasurable_separable.mpr
      ⟨hF.aemeasurable, radstromEmb '' S, hS.image isometry_radstromEmb.continuous,
        hmem.mono fun ω hω ↦ ⟨F ω, hω, rfl⟩⟩
  refine Integrable.of_bound haesm M ?_
  filter_upwards [hbdd] with ω hω
  simpa only [norm_radstromEmb] using hω

/-- Random sets taking values a.e. inside a compact envelope $W \subseteq X$ are Bochner integrable
on finite measure spaces. -/
theorem IsRandomSet.isBochnerIntegrable_of_ae_subset_isCompact [CompleteSpace X]
    {F : Ω → ClosedBoundedConvex X} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hF : IsRandomSet F) {W : Set X} (hW : IsCompact W)
    (hsub : ∀ᵐ ω ∂μ, (F ω : Set X) ⊆ W) :
    IsBochnerIntegrable F μ := by
  obtain ⟨M, _, hM⟩ := hW.isBounded.exists_pos_norm_le
  refine hF.isBochnerIntegrable_of_ae_mem_isSeparable
    (ClosedBoundedConvex.isCompact_setOf_subset hW).isSeparable hsub (M := M) ?_
  filter_upwards [hsub] with ω hω
  rw [ClosedBoundedConvex.normSet_le_iff (F ω).nonempty (F ω).isBounded]
  exact fun x hx ↦ hM x (hω hx)

/-- Uniformly norm-bounded random sets in a finite-dimensional space are Bochner integrable. -/
theorem IsRandomSet.isBochnerIntegrable_of_finiteDimensional_of_bound [FiniteDimensional ℝ X]
    {F : Ω → ClosedBoundedConvex X} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hF : IsRandomSet F) {M : ℝ}
    (hbdd : ∀ᵐ ω ∂μ, ClosedBoundedConvex.normSet (F ω : Set X) ≤ M) :
    IsBochnerIntegrable F μ := by
  refine hF.isBochnerIntegrable_of_ae_subset_isCompact
    (ProperSpace.isCompact_closedBall (0 : X) (max M 0)) ?_
  filter_upwards [hbdd] with ω hω x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (ClosedBoundedConvex.norm_le_normSet (F ω).isBounded hx).trans
    (hω.trans (le_max_left M 0))

/-- Uniformly norm-bounded random sets valued a.e. in a finite-dimensional subspace $E \subseteq X$
are Bochner integrable. -/
theorem IsRandomSet.isBochnerIntegrable_of_ae_subset_finiteDimensional [CompleteSpace X]
    {F : Ω → ClosedBoundedConvex X} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hF : IsRandomSet F) (E : Submodule ℝ X) [FiniteDimensional ℝ E]
    (hsub : ∀ᵐ ω ∂μ, (F ω : Set X) ⊆ E) {M : ℝ}
    (hbdd : ∀ᵐ ω ∂μ, ClosedBoundedConvex.normSet (F ω : Set X) ≤ M) :
    IsBochnerIntegrable F μ := by
  let W : Set X := E.subtypeL '' Metric.closedBall (0 : E) (max M 0)
  have hW : IsCompact W :=
    (ProperSpace.isCompact_closedBall (0 : E) (max M 0)).image E.subtypeL.continuous
  refine hF.isBochnerIntegrable_of_ae_subset_isCompact hW ?_
  filter_upwards [hsub, hbdd] with ω hωE hωM x hx
  refine ⟨⟨x, hωE hx⟩, ?_, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  change ‖x‖ ≤ max M 0
  exact (ClosedBoundedConvex.norm_le_normSet (F ω).isBounded hx).trans
    (hωM.trans (le_max_left M 0))

end RandomSets

/-! ### 2. The Three Forms of SLLN for Random Vectors and Random Sets -/

section VectorSLLN

universe w u

/-- A normed space $X$ enjoys the *full form of SLLN* (at universe `w`) if uniformly bounded
independent Bochner-integrable random vectors satisfy
$\|\frac{1}{n}\sum_{i=1}^n \Psi_i(\omega) - \frac{1}{n}\sum_{i=1}^n E(\Psi_i)\| \to 0$ a.e. -/
def EnjoysVectorFullSLLN (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] : Prop :=
  ∀ (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Ψ : ℕ → Ω → X) (M : ℝ),
    iIndepFun Ψ P → (∀ n, Integrable (Ψ n) P) → (∀ n, ∀ᵐ ω ∂P, ‖Ψ n ω‖ ≤ M) →
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ψ i ω -
        (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, ∫ ω', Ψ i ω' ∂P‖) atTop (𝓝 0)

/-- Definitional unfolding of `EnjoysVectorFullSLLN`. -/
theorem enjoysVectorFullSLLN_def (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] :
    EnjoysVectorFullSLLN.{w, u} X =
      ∀ (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (Ψ : ℕ → Ω → X) (M : ℝ),
        iIndepFun Ψ P → (∀ n, Integrable (Ψ n) P) → (∀ n, ∀ᵐ ω ∂P, ‖Ψ n ω‖ ≤ M) →
        ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
          ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ψ i ω -
            (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, ∫ ω', Ψ i ω' ∂P‖) atTop (𝓝 0) := by rfl

/-- A normed space $X$ enjoys the *intermediate form of SLLN* (at universe `w`) if uniformly
bounded independent random vectors with common expectation $E(\Psi_n) = x$ satisfy
$\|\frac{1}{n}\sum_{i=1}^n \Psi_i(\omega) - x\| \to 0$ a.e. -/
def EnjoysVectorIntermediateSLLN (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] : Prop :=
  ∀ (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (x : X) (Ψ : ℕ → Ω → X) (M : ℝ),
    iIndepFun Ψ P → (∀ n, Integrable (Ψ n) P) → (∀ n, ∫ ω, Ψ n ω ∂P = x) →
    (∀ n, ∀ᵐ ω ∂P, ‖Ψ n ω‖ ≤ M) →
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ψ i ω - x‖) atTop (𝓝 0)

/-- Definitional unfolding of `EnjoysVectorIntermediateSLLN`. -/
theorem enjoysVectorIntermediateSLLN_def (X : Type u) [NormedAddCommGroup X]
    [NormedSpace ℝ X] [MeasurableSpace X] :
    EnjoysVectorIntermediateSLLN.{w, u} X =
      ∀ (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (x : X) (Ψ : ℕ → Ω → X) (M : ℝ),
        iIndepFun Ψ P → (∀ n, Integrable (Ψ n) P) → (∀ n, ∫ ω, Ψ n ω ∂P = x) →
        (∀ n, ∀ᵐ ω ∂P, ‖Ψ n ω‖ ≤ M) →
        ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ψ i ω - x‖)
          atTop (𝓝 0) := by rfl

/-- A normed space $X$ enjoys the *reduced form of SLLN* (at universe `w`) if uniformly bounded
independent centered random vectors ($E(\Psi_n) = 0$) satisfy
$\|\frac{1}{n}\sum_{i=1}^n \Psi_i(\omega)\| \to 0$ a.e. -/
def EnjoysVectorReducedSLLN (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] : Prop :=
  ∀ (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Ψ : ℕ → Ω → X) (M : ℝ),
    iIndepFun Ψ P → (∀ n, Integrable (Ψ n) P) → (∀ n, ∫ ω, Ψ n ω ∂P = 0) →
    (∀ n, ∀ᵐ ω ∂P, ‖Ψ n ω‖ ≤ M) →
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ψ i ω‖) atTop (𝓝 0)

/-- Definitional unfolding of `EnjoysVectorReducedSLLN`. -/
theorem enjoysVectorReducedSLLN_def (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] :
    EnjoysVectorReducedSLLN.{w, u} X =
      ∀ (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (Ψ : ℕ → Ω → X) (M : ℝ),
        iIndepFun Ψ P → (∀ n, Integrable (Ψ n) P) → (∀ n, ∫ ω, Ψ n ω ∂P = 0) →
        (∀ n, ∀ᵐ ω ∂P, ‖Ψ n ω‖ ≤ M) →
        ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ψ i ω‖)
          atTop (𝓝 0) := by rfl

/-- Full vector SLLN implies intermediate vector SLLN. -/
theorem EnjoysVectorFullSLLN.to_intermediate {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] (h : EnjoysVectorFullSLLN.{w, u} X) :
    EnjoysVectorIntermediateSLLN.{w, u} X := by
  intro Ω _ P _ x Ψ M hind hint hmean hbdd
  filter_upwards [h Ω P Ψ M hind hint hbdd] with ω hω
  refine hω.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hsum : (n : ℝ)⁻¹ • ∑ _ ∈ Finset.range n, x = x := by
    rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ n x, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn), one_smul]
  simp only [hmean, hsum]

/-- Intermediate vector SLLN implies reduced vector SLLN (taking $x = 0$). -/
theorem EnjoysVectorIntermediateSLLN.to_reduced {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [MeasurableSpace X] (h : EnjoysVectorIntermediateSLLN.{w, u} X) :
    EnjoysVectorReducedSLLN.{w, u} X := by
  intro Ω _ P _ Ψ M hind hint hmean hbdd
  simpa only [sub_zero] using h Ω P 0 Ψ M hind hint hmean hbdd

/-- Reduced vector SLLN implies full vector SLLN via the shift $\Phi_i = \Psi_i - x_i$. -/
theorem EnjoysVectorReducedSLLN.to_full {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [MeasurableSpace X] [BorelSpace X] (h : EnjoysVectorReducedSLLN.{w, u} X) :
    EnjoysVectorFullSLLN.{w, u} X := by
  intro Ω _ P _ Ψ M hind hint hbdd
  let x : ℕ → X := fun i ↦ ∫ ω, Ψ i ω ∂P
  let Φ : ℕ → Ω → X := fun i ω ↦ Ψ i ω - x i
  let B : ℝ := max M 0
  have hind_Φ : iIndepFun Φ P :=
    hind.comp (fun i y ↦ y - x i) fun i ↦ (continuous_sub_right (x i)).measurable
  have hint_Φ : ∀ n, Integrable (Φ n) P := fun n ↦ (hint n).sub (integrable_const (x n))
  have hmean_Φ : ∀ n, ∫ ω, Φ n ω ∂P = 0 := fun n ↦ by
    rw [integral_sub (hint n) (integrable_const (x n)), integral_const, probReal_univ, one_smul,
      sub_self]
  have hbdd_Φ : ∀ n, ∀ᵐ ω ∂P, ‖Φ n ω‖ ≤ 2 * B := fun n ↦ by
    have hx_le : ‖x n‖ ≤ B := by
      calc
        ‖x n‖ ≤ ∫ ω, ‖Ψ n ω‖ ∂P := norm_integral_le_integral_norm _
        _ ≤ ∫ _ω, B ∂P := integral_mono_ae (hint n).norm (integrable_const B)
              (by filter_upwards [hbdd n] with ω hω; exact hω.trans (le_max_left M 0))
        _ = B := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    filter_upwards [hbdd n] with ω hω
    calc
      ‖Ψ n ω - x n‖ ≤ ‖Ψ n ω‖ + ‖x n‖ := norm_sub_le _ _
      _ ≤ B + B := add_le_add (hω.trans (le_max_left M 0)) hx_le
      _ = 2 * B := (two_mul B).symm
  filter_upwards [h Ω P Φ (2 * B) hind_Φ hint_Φ hmean_Φ hbdd_Φ] with ω hω
  exact hω.congr fun n ↦ by simp only [Φ, x, Finset.sum_sub_distrib, smul_sub]

/-- Equivalence of the full and intermediate forms of SLLN for random vectors. -/
theorem enjoysVectorFullSLLN_iff_intermediate {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X] :
    EnjoysVectorFullSLLN.{w, u} X ↔ EnjoysVectorIntermediateSLLN.{w, u} X :=
  ⟨EnjoysVectorFullSLLN.to_intermediate, fun h ↦ h.to_reduced.to_full⟩

/-- Equivalence of the intermediate and reduced forms of SLLN for random vectors. -/
theorem enjoysVectorIntermediateSLLN_iff_reduced {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X] :
    EnjoysVectorIntermediateSLLN.{w, u} X ↔ EnjoysVectorReducedSLLN.{w, u} X :=
  ⟨EnjoysVectorIntermediateSLLN.to_reduced, fun h ↦ h.to_full.to_intermediate⟩

/-- Equivalence of the full and reduced forms of SLLN for random vectors. -/
theorem enjoysVectorFullSLLN_iff_reduced {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [MeasurableSpace X] [BorelSpace X] :
    EnjoysVectorFullSLLN.{w, u} X ↔ EnjoysVectorReducedSLLN.{w, u} X :=
  ⟨fun h ↦ h.to_intermediate.to_reduced, EnjoysVectorReducedSLLN.to_full⟩

/-- Equivalence of the vector SLLN (at any probability-space universe `w`) with Beck's geometric
$B$-convexity property. -/
theorem enjoysVectorFullSLLN_iff_isBConvex {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [MeasurableSpace X] [BorelSpace X] :
    EnjoysVectorFullSLLN.{w, u} X ↔ NormedSpace.IsBConvex X := by
  rw [enjoysVectorFullSLLN_iff_reduced]
  refine ⟨fun hslln ↦ ?_, fun hB Ω _ P _ Ψ M hind hint hmean hbdd ↦ ?_⟩
  · by_contra hnotB
    obtain ⟨Y, hind, _, hint, hbdd, hmean, _, hnot_ae⟩ :=
      PaperLib.ProbabilityTheory.exists_indep_bounded_mean_zero_not_tendsto_zero_of_not_isBConvex
        hnotB
    let μ₀ := Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)
    let e : (ℕ → ℝ) ≃ᵐ ULift.{w} (ℕ → ℝ) := (MeasurableEquiv.ulift (α := ℕ → ℝ)).symm
    let Pw : Measure (ULift.{w} (ℕ → ℝ)) := μ₀.map e
    have : IsProbabilityMeasure Pw := ⟨by rw [e.map_apply, Set.preimage_univ, measure_univ]⟩
    let Ψw : ℕ → ULift.{w} (ℕ → ℝ) → X := fun k ω ↦ Y k (e.symm ω)
    have hmap_symm : Pw.map e.symm = μ₀ := e.map_symm_map
    have hind_w : iIndepFun Ψw Pw := by
      rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
      intro S sets hsets
      have hpre : e ⁻¹' (⋂ i ∈ S, Ψw i ⁻¹' sets i) = ⋂ i ∈ S, Y i ⁻¹' sets i := by
        ext ω; simp [Ψw]
      rw [e.map_apply, hpre, iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind S hsets]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [e.map_apply]; rfl
    have hint_w : ∀ k, Integrable (Ψw k) Pw := fun k ↦ by
      have hk : Integrable (Y k) (Pw.map e.symm) := hmap_symm.symm ▸ hint k
      exact (integrable_map_measure hk.aestronglyMeasurable e.symm.measurable.aemeasurable).mp hk
    have hmean_w : ∀ k, ∫ ω, Ψw k ω ∂Pw = 0 := fun k ↦ by
      have hk : AEStronglyMeasurable (Y k) (Pw.map e.symm) :=
        hmap_symm.symm ▸ (hint k).aestronglyMeasurable
      rw [← integral_map e.symm.measurable.aemeasurable hk, hmap_symm, hmean k]
    have hbdd_w : ∀ k, ∀ᵐ ω ∂Pw, ‖Ψw k ω‖ ≤ 1 := fun k ↦
      Filter.Eventually.of_forall fun ω ↦ hbdd k (e.symm ω)
    have hae_w := hslln (ULift.{w} (ℕ → ℝ)) Pw Ψw 1 hind_w hint_w hmean_w hbdd_w
    rw [← e.map_ae, Filter.eventually_map] at hae_w
    exact hnot_ae (hae_w.mono fun ω hω ↦ tendsto_zero_iff_norm_tendsto_zero.mpr hω)
  · filter_upwards [PaperLib.ProbabilityTheory.strong_law_ae_of_isBConvex_of_uniform_bdd hB hind
      (fun k ↦ (hint k).aestronglyMeasurable) hmean hbdd] with ω hω
    exact tendsto_zero_iff_norm_tendsto_zero.mp hω

end VectorSLLN

section SetSLLN

universe w u

/-- A normed space $X$ enjoys the *full form of SLLN for random sets* (at universe `w`) if
uniformly norm-bounded independent Bochner-integrable random sets satisfy
$\rho_H(\frac{1}{n}\sum_{i=1}^n \Psi_i(\omega), \frac{1}{n}\sum_{i=1}^n E(\Psi_i)) \to 0$ a.e. -/
def EnjoysSetFullSLLN (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Ψ : ℕ → Ω → ClosedBoundedConvex X) (M : ℝ),
    IndepRandomSets Ψ P → (∀ n, IsRandomSet (Ψ n)) → (∀ n, IsBochnerIntegrable (Ψ n) P) →
    (∀ n, ∀ᵐ ω ∂P, ClosedBoundedConvex.normSet (Ψ n ω : Set X) ≤ M) →
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      dist ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ψ i ω)
        ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, bochnerIntegral (Ψ i) P)) atTop (𝓝 0)

/-- Definitional unfolding of `EnjoysSetFullSLLN`. -/
theorem enjoysSetFullSLLN_def (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    EnjoysSetFullSLLN.{w, u} X =
      ∀ (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (Ψ : ℕ → Ω → ClosedBoundedConvex X) (M : ℝ),
        IndepRandomSets Ψ P → (∀ n, IsRandomSet (Ψ n)) → (∀ n, IsBochnerIntegrable (Ψ n) P) →
        (∀ n, ∀ᵐ ω ∂P, ClosedBoundedConvex.normSet (Ψ n ω : Set X) ≤ M) →
        ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
          dist ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ψ i ω)
            ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, bochnerIntegral (Ψ i) P)) atTop (𝓝 0) := by rfl

/-- A normed space $X$ enjoys the *intermediate form of SLLN for random sets* (at universe `w`) if
uniformly norm-bounded independent random sets with common expectation $E(\Psi_n) = U$ satisfy
$\rho_H(\frac{1}{n}\sum_{i=1}^n \Psi_i(\omega), U) \to 0$ a.e. -/
def EnjoysSetIntermediateSLLN (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : ClosedBoundedConvex X) (Ψ : ℕ → Ω → ClosedBoundedConvex X) (M : ℝ),
    IndepRandomSets Ψ P → (∀ n, IsRandomSet (Ψ n)) → (∀ n, IsBochnerIntegrable (Ψ n) P) →
    (∀ n, bochnerIntegral (Ψ n) P = U) →
    (∀ n, ∀ᵐ ω ∂P, ClosedBoundedConvex.normSet (Ψ n ω : Set X) ≤ M) →
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ dist ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ψ i ω) U) atTop (𝓝 0)

/-- Definitional unfolding of `EnjoysSetIntermediateSLLN`. -/
theorem enjoysSetIntermediateSLLN_def (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    EnjoysSetIntermediateSLLN.{w, u} X =
      ∀ (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (U : ClosedBoundedConvex X) (Ψ : ℕ → Ω → ClosedBoundedConvex X) (M : ℝ),
        IndepRandomSets Ψ P → (∀ n, IsRandomSet (Ψ n)) → (∀ n, IsBochnerIntegrable (Ψ n) P) →
        (∀ n, bochnerIntegral (Ψ n) P = U) →
        (∀ n, ∀ᵐ ω ∂P, ClosedBoundedConvex.normSet (Ψ n ω : Set X) ≤ M) →
        ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ dist ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ψ i ω) U)
          atTop (𝓝 0) := by rfl

/-- A normed space $X$ enjoys the *reduced form of SLLN for random sets* (at universe `w`) if
uniformly norm-bounded independent random sets with $E(\Psi_n) = \{0\}$ satisfy
$\|\frac{1}{n}\sum_{i=1}^n \Psi_i(\omega)\| \to 0$ a.e. -/
def EnjoysSetReducedSLLN (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Ψ : ℕ → Ω → ClosedBoundedConvex X) (M : ℝ),
    IndepRandomSets Ψ P → (∀ n, IsRandomSet (Ψ n)) → (∀ n, IsBochnerIntegrable (Ψ n) P) →
    (∀ n, bochnerIntegral (Ψ n) P = 0) →
    (∀ n, ∀ᵐ ω ∂P, ClosedBoundedConvex.normSet (Ψ n ω : Set X) ≤ M) →
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      ClosedBoundedConvex.normSet
        (((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ψ i ω : ClosedBoundedConvex X) : Set X)) atTop (𝓝 0)

/-- Definitional unfolding of `EnjoysSetReducedSLLN`. -/
theorem enjoysSetReducedSLLN_def (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    EnjoysSetReducedSLLN.{w, u} X =
      ∀ (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (Ψ : ℕ → Ω → ClosedBoundedConvex X) (M : ℝ),
        IndepRandomSets Ψ P → (∀ n, IsRandomSet (Ψ n)) → (∀ n, IsBochnerIntegrable (Ψ n) P) →
        (∀ n, bochnerIntegral (Ψ n) P = 0) →
        (∀ n, ∀ᵐ ω ∂P, ClosedBoundedConvex.normSet (Ψ n ω : Set X) ≤ M) →
        ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
          ClosedBoundedConvex.normSet
            (((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ψ i ω : ClosedBoundedConvex X) : Set X))
          atTop (𝓝 0) := by rfl

/-- Full SLLN for random sets implies intermediate SLLN for random sets. -/
theorem EnjoysSetFullSLLN.to_intermediate {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (h : EnjoysSetFullSLLN.{w, u} X) : EnjoysSetIntermediateSLLN.{w, u} X := by
  intro Ω _ P _ U Ψ M hind hmeas hint hmean hbdd
  filter_upwards [h Ω P Ψ M hind hmeas hint hbdd] with ω hω
  refine hω.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  simp only [hmean, ClosedBoundedConvex.nsmul_div_card_eq_self hn]

/-- Intermediate SLLN for random sets implies reduced SLLN for random sets. -/
theorem EnjoysSetIntermediateSLLN.to_reduced {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (h : EnjoysSetIntermediateSLLN.{w, u} X) : EnjoysSetReducedSLLN.{w, u} X := by
  intro Ω _ P _ Ψ M hind hmeas hint hmean hbdd
  simpa only [dist_zero_right_eq_normSet] using h Ω P 0 Ψ M hind hmeas hint hmean hbdd

private noncomputable def truncNormSet {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (M : ℝ) (A : ClosedBoundedConvex X) : ClosedBoundedConvex X := by
  classical exact if ClosedBoundedConvex.normSet (A : Set X) ≤ M then A else 0

private lemma measurable_truncNormSet {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (M : ℝ) :
    @Measurable (ClosedBoundedConvex X) (ClosedBoundedConvex X)
      (borel (ClosedBoundedConvex X)) (borel (ClosedBoundedConvex X)) (truncNormSet M) := by
  classical
  let _ : MeasurableSpace (ClosedBoundedConvex X) := borel (ClosedBoundedConvex X)
  have : BorelSpace (ClosedBoundedConvex X) := ⟨rfl⟩
  have hcont_norm : Continuous (fun A : ClosedBoundedConvex X ↦
      ClosedBoundedConvex.normSet (A : Set X)) := by
    have hc : Continuous (fun A : ClosedBoundedConvex X ↦ dist A 0) :=
      continuous_id.dist continuous_const
    simpa only [dist_zero_right_eq_normSet] using hc
  have hS : MeasurableSet {A : ClosedBoundedConvex X |
      ClosedBoundedConvex.normSet (A : Set X) ≤ M} :=
    isClosed_le hcont_norm continuous_const |>.measurableSet
  have heq : truncNormSet (X := X) M =
      Set.piecewise {A : ClosedBoundedConvex X | ClosedBoundedConvex.normSet (A : Set X) ≤ M}
        id (fun _ ↦ 0) := by
    ext A; simp [truncNormSet, Set.piecewise]
  rw [heq]
  exact Measurable.piecewise hS measurable_id measurable_const

/-- Equivalence of `EnjoysSetFullSLLN` with the pointwise uniformly norm-bounded formulation. -/
theorem enjoysSetFullSLLN_iff_pointwise {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    EnjoysSetFullSLLN.{w, u} X ↔
      ∀ (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (Ψ : ℕ → Ω → ClosedBoundedConvex X) (M : ℝ),
        IndepRandomSets Ψ P → (∀ n, IsRandomSet (Ψ n)) → (∀ n, IsBochnerIntegrable (Ψ n) P) →
        (∀ n ω, ClosedBoundedConvex.normSet (Ψ n ω : Set X) ≤ M) →
        ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
          dist ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ψ i ω)
            ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, bochnerIntegral (Ψ i) P)) atTop (𝓝 0) := by
  refine ⟨fun h Ω _ P _ Ψ M hind hmeas hint hbdd ↦
    h Ω P Ψ M hind hmeas hint (fun n ↦ Filter.Eventually.of_forall (hbdd n)), fun hpt ↦ ?_⟩
  intro Ω _ P _ Ψ M hind hmeas hint hbdd
  let Ψ' : ℕ → Ω → ClosedBoundedConvex X := fun n ω ↦ truncNormSet M (Ψ n ω)
  have hind' : IndepRandomSets Ψ' P :=
    hind.comp_measurable_hausdorff (fun _ ↦ truncNormSet M) fun _ ↦ measurable_truncNormSet M
  have hmeas' : ∀ n, IsRandomSet (Ψ' n) := fun n ↦ by
    rw [isRandomSet_iff_measurable_hausdorff]
    exact (measurable_truncNormSet M).comp ((isRandomSet_iff_measurable_hausdorff _).mp (hmeas n))
  have hae_eq : ∀ n, Ψ n =ᵐ[P] Ψ' n := fun n ↦ by
    filter_upwards [hbdd n] with ω hω
    simp only [Ψ', truncNormSet, hω, ↓reduceIte]
  have hint' : ∀ n, IsBochnerIntegrable (Ψ' n) P :=
    fun n ↦ (isBochnerIntegrable_congr_ae (hae_eq n)).mp (hint n)
  have hbdd' : ∀ n ω, ClosedBoundedConvex.normSet (Ψ' n ω : Set X) ≤ max M 0 := fun n ω ↦ by
    dsimp only [Ψ', truncNormSet]
    split_ifs with hle
    · exact hle.trans (le_max_left M 0)
    · rw [ClosedBoundedConvex.coe_zero, normSet_zero_set]
      exact le_max_right M 0
  have hae_all : ∀ᵐ ω ∂P, ∀ i, Ψ i ω = Ψ' i ω := eventually_countable_forall.mpr hae_eq
  filter_upwards [hpt Ω P Ψ' (max M 0) hind' hmeas' hint' hbdd', hae_all] with ω hω hall
  refine hω.congr fun n ↦ ?_
  have h1 : ∑ i ∈ Finset.range n, Ψ' i ω = ∑ i ∈ Finset.range n, Ψ i ω :=
    Finset.sum_congr rfl fun i _ ↦ (hall i).symm
  have h2 : ∑ i ∈ Finset.range n, bochnerIntegral (Ψ' i) P =
      ∑ i ∈ Finset.range n, bochnerIntegral (Ψ i) P :=
    Finset.sum_congr rfl fun i _ ↦ (bochnerIntegral_congr_ae (hae_eq i)).symm
  rw [h1, h2]

/-- Concrete $1$-dimensional non-cancellation witness: for $A = [0, 1] \subset \mathbb{R}$,
Minkowski subtraction $A + (-1) \cdot A = [-1, 1] \neq \{0\}$. -/
theorem unitIntervalReal_sub_self_ne_zero :
    ClosedBoundedConvex.unitIntervalReal + (-1 : ℝ) • ClosedBoundedConvex.unitIntervalReal ≠
      0 := by
  intro h0
  have hmem : (1 : ℝ) ∈
      ((ClosedBoundedConvex.unitIntervalReal +
        (-1 : ℝ) • ClosedBoundedConvex.unitIntervalReal : ClosedBoundedConvex ℝ) : Set ℝ) := by
    rw [ClosedBoundedConvex.coe_add]
    refine subset_closure ⟨1, ?_, 0, ?_, by ring⟩
    · rw [ClosedBoundedConvex.coe_unitIntervalReal]; exact ⟨zero_le_one, le_rfl⟩
    · rw [ClosedBoundedConvex.coe_smul, ClosedBoundedConvex.coe_unitIntervalReal]
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, by ring⟩
  rw [h0, ClosedBoundedConvex.coe_zero] at hmem
  exact one_ne_zero hmem

/-- Concrete $1$-dimensional random-set centering failure: there exists a probability space and a
non-constant bounded Bochner-integrable random set $\Psi$ in $\mathbb{R}$ such that
$E(\Psi + (-1) \cdot E(\Psi)) \neq \{0\}$. -/
theorem exists_randomSet_expectation_sub_expectation_ne_zero :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Ψ : Ω → ClosedBoundedConvex ℝ),
      IsRandomSet Ψ ∧ IsBochnerIntegrable Ψ P ∧
      IsBochnerIntegrable (fun ω ↦ Ψ ω + (-1 : ℝ) • bochnerIntegral Ψ P) P ∧
      bochnerIntegral (fun ω ↦ Ψ ω + (-1 : ℝ) • bochnerIntegral Ψ P) P ≠ 0 := by
  let μ : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp [μ, ENNReal.inv_two_add_inv_two]
  let A : ClosedBoundedConvex ℝ := ClosedBoundedConvex.unitIntervalReal
  let Ψ : Bool → ClosedBoundedConvex ℝ := fun b ↦ if b then A else 0
  have h_simp : IsSimpleMultifunction Ψ :=
    (isSimpleMultifunction_iff_finite_range Ψ).mpr ⟨Set.toFinite _, fun _ ↦ trivial⟩
  have h_int : IsBochnerIntegrable Ψ μ := h_simp.isBochnerIntegrable μ
  have h_const_int : IsBochnerIntegrable (fun _ : Bool ↦ (-1 : ℝ) • bochnerIntegral Ψ μ) μ :=
    isBochnerIntegrable_iff.mpr ⟨_, hasBochnerIntegral_const ((-1 : ℝ) • bochnerIntegral Ψ μ) μ⟩
  have h_shifted_int : IsBochnerIntegrable (fun ω ↦ Ψ ω + (-1 : ℝ) • bochnerIntegral Ψ μ) μ :=
    h_int.add h_const_int
  refine ⟨Bool, inferInstance, μ, hprob, Ψ, h_simp.isRandomSet, h_int, h_shifted_int, ?_⟩
  rw [bochnerIntegral_add h_int h_const_int, bochnerIntegral_const]
  have hΨ_eq : ∀ b : Bool, Ψ b = (({true} : Set Bool).indicator (fun _ ↦ (1 : ℝ)) b) • A := by
    rintro (_ | _) <;> simp [Ψ, zero_smul_closedBoundedConvex]
  have hE : bochnerIntegral Ψ μ = (1 / 2 : ℝ) • A := by
    rw [bochnerIntegral_congr_ae (Filter.Eventually.of_forall hΨ_eq)]
    have h := bochnerIntegral_finset_sum_indicator ({()} : Finset Unit) (fun _ ↦ A)
      (Δ := fun _ ↦ ({true} : Set Bool)) (fun _ _ ↦ trivial) μ
    simp only [Finset.sum_singleton] at h
    have hm : μ {true} = 1 / 2 := by simp [μ]
    have hμ_true : μ.real {true} = 1 / 2 := by rw [Measure.real, hm]; norm_num
    rw [h, hμ_true]
  rw [hE, smul_smul, show (-1 : ℝ) * (1 / 2) = -(1 / 2) by ring]
  intro h0
  have hmem : (1 / 2 : ℝ) ∈
      (((1 / 2 : ℝ) • A + (-(1 / 2 : ℝ)) • A : ClosedBoundedConvex ℝ) : Set ℝ) := by
    rw [ClosedBoundedConvex.coe_add]
    refine subset_closure ⟨1 / 2, ?_, 0, ?_, by ring⟩
    · rw [ClosedBoundedConvex.coe_smul, ClosedBoundedConvex.coe_unitIntervalReal]
      exact ⟨1, ⟨zero_le_one, le_rfl⟩, by ring⟩
    · rw [ClosedBoundedConvex.coe_smul, ClosedBoundedConvex.coe_unitIntervalReal]
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, by ring⟩
  rw [h0, ClosedBoundedConvex.coe_zero] at hmem
  norm_num at hmem

end SetSLLN

end Papers.arxiv_2410_04832
