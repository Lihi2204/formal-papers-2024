module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Luxembourg, Dor Tsur, Haim Permuter,
   "TREET: TRansfer Entropy Estimation via Transformers", arXiv:2402.06919 (v1),
   https://arxiv.org/abs/2402.06919. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Probability.Kernel.Disintegration.Unique
public import TauCeti.InformationTheory.KullbackLeibler.ChainRule
public import TauCeti.InformationTheory.KullbackLeibler.Projection
public import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Core Information-Theoretic Definitions and TREET Objectives

Foundational information-theoretic functionals, disintegration-based conditional mutual
information, discrete-time process windows, transfer entropy, joint stationarity, directed
information and directed information rate, and population/empirical Donsker–Varadhan (DV) TREET
objectives from Omer Luxembourg, Dor Tsur, and Haim Permuter, *TREET: TRansfer Entropy Estimation
via Transformers* (`arXiv:2402.06919v1`), proved under standard Lean axioms.

## Main declarations

* **Section II-A (Information-Theoretic Preliminaries & Disintegration CMI)**:
  `projZY`, `pdfCrossEntropy`, `pdfDiffEntropy`, `condKLDiv`, `condKLDivReal`,
  `kernelCondMutualInfo`, `kernelCondMutualInfoReal`, `jointLawZXY`, `reassocZXY`,
  `condMutualInfoMeasure`, `condMutualInfoMeasureReal`,
  `condMutualInfoMeasure_compProd_eq_lintegral_mutualInfo`, `condMutualInfoRV`,
  `condMutualInfoRVReal`.
* **Section II-B (Process Windows, Transfer Entropy, `(0, 0)` MI Reduction, Stationarity)**:
  `processBlock`, `processPastWindow`, `transferEntropy`, `transferEntropyReal`,
  `stationaryTransferEntropy`, `stationaryTransferEntropyReal`,
  `stationaryTransferEntropy_zero_zero_eq_mutualInfoRV`,
  `stationaryTransferEntropyReal_zero_zero_eq_mutualInfoRV`, `transferEntropyOrder`,
  `transferEntropyOrderReal`, `IsJointlyStationaryZ`.
* **Section II-C (Directed Information & Directed Information Rate)**:
  `directedInfo`, `directedInfoReal`, `TendstoDirectedInfoRate`, `directedInfoRate`.
* **Section III-A (TREET KL Divergences & Empirical Donsker–Varadhan Objectives)**:
  `treetKLTermY`, `treetKLTermYReal`, `treetKLTermYX`, `treetKLTermYXReal`, `dvFunctional`,
  `empiricalDV`, `treetClassDvy`, `treetClassDvyx`, `treetEstimator`.

## Source correspondence

* Section II-A: `projZY`, `pdfCrossEntropy`, `pdfDiffEntropy`,
  `condKLDiv`, `condKLDivReal`, `kernelCondMutualInfo`, `kernelCondMutualInfoReal`, `jointLawZXY`,
  `reassocZXY`, `condMutualInfoMeasure`, `condMutualInfoMeasureReal`,
  `condMutualInfoMeasure_compProd_eq_lintegral_mutualInfo`, `condMutualInfoRV`,
  `condMutualInfoRVReal`.
* Section II-B, Definition 1: `processBlock`, `processPastWindow`, `transferEntropy`,
  `transferEntropyReal`, `stationaryTransferEntropy`, `stationaryTransferEntropyReal`,
  `stationaryTransferEntropy_zero_zero_eq_mutualInfoRV`,
  `stationaryTransferEntropyReal_zero_zero_eq_mutualInfoRV`, `transferEntropyOrder`,
  `transferEntropyOrderReal`, `IsJointlyStationaryZ`.
* Section II-C:
  `directedInfo`, `directedInfoReal`, `TendstoDirectedInfoRate`, `directedInfoRate`.
* Section III-A:
  `treetKLTermY`, `treetKLTermYReal`, `treetKLTermYX`, `treetKLTermYXReal`, `dvFunctional`,
  `empiricalDV`, `treetClassDvy`, `treetClassDvyx`, `treetEstimator`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_06919

open Filter MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### Section II-A: Cross-Entropy, Differential Entropy, and Disintegration CMI -/

section Preliminaries

/-- The coordinate projection `((z, x), y) ↦ (z, y)` from `(γ × α) × β` to `γ × β`. -/
def projZY {γ α β : Type*} (p : (γ × α) × β) : γ × β := (p.1.1, p.2)
theorem projZY_def {γ α β : Type*} (p : (γ × α) × β) : projZY p = (p.1.1, p.2) := rfl
@[simp, grind =] theorem projZY_mk {γ α β : Type*} (z : γ) (x : α) (y : β) :
    projZY ((z, x), y) = (z, y) := rfl

section MeasurablePreliminaries

variable {Ω α β γ : Type*}
  [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

/-- The coordinate projection `projZY` is measurable. -/
@[fun_prop] theorem measurable_projZY : Measurable (projZY (γ := γ) (α := α) (β := β)) :=
  (measurable_fst.comp measurable_fst).prodMk measurable_snd

/-- Cross-entropy $-\int \log(q(x))\,\mathrm{d}P(x)$ of a measure $P$ against a density $q$. -/
noncomputable def pdfCrossEntropy (P : Measure α) (q : α → ℝ) : ℝ := -∫ x, Real.log (q x) ∂P
theorem pdfCrossEntropy_def (P : Measure α) (q : α → ℝ) :
    pdfCrossEntropy P q = -∫ x, Real.log (q x) ∂P := rfl
@[simp, grind =] theorem pdfCrossEntropy_zero_measure (q : α → ℝ) :
    pdfCrossEntropy (0 : Measure α) q = 0 := by simp [pdfCrossEntropy]
@[simp, grind =] theorem pdfCrossEntropy_one (P : Measure α) :
    pdfCrossEntropy P (fun _ ↦ 1) = 0 := by simp [pdfCrossEntropy]

/-- Differential entropy $\mathsf{h}(X) = \mathsf{h}_{\mathsf{CE}}(P, P)$ of a measure $P$ with
density $p$. -/
noncomputable def pdfDiffEntropy (P : Measure α) (p : α → ℝ) : ℝ := pdfCrossEntropy P p
theorem pdfDiffEntropy_def (P : Measure α) (p : α → ℝ) :
    pdfDiffEntropy P p = pdfCrossEntropy P p := rfl
theorem pdfDiffEntropy_eq_neg_integral (P : Measure α) (p : α → ℝ) :
    pdfDiffEntropy P p = -∫ x, Real.log (p x) ∂P := rfl
@[simp, grind =] theorem pdfDiffEntropy_zero_measure (p : α → ℝ) :
    pdfDiffEntropy (0 : Measure α) p = 0 := by simp [pdfDiffEntropy]

/-- Conditional Kullback–Leibler divergence $\int z \mapsto D_{\mathsf{KL}}(\kappa(z) \Vert
\eta(z))\,\mathrm{d}\mu(z)$ between kernels $\kappa, \eta$ under $\mu$. -/
noncomputable def condKLDiv (μ : Measure γ) (κ η : Kernel γ β) : ℝ≥0∞ :=
  ∫⁻ z, klDiv (κ z) (η z) ∂μ
theorem condKLDiv_def (μ : Measure γ) (κ η : Kernel γ β) :
    condKLDiv μ κ η = ∫⁻ z, klDiv (κ z) (η z) ∂μ := rfl
@[simp, grind =] theorem condKLDiv_zero_measure (κ η : Kernel γ β) :
    condKLDiv (0 : Measure γ) κ η = 0 := by simp [condKLDiv]
@[simp, grind =] theorem condKLDiv_self (μ : Measure γ) (κ : Kernel γ β) [IsFiniteKernel κ] :
    condKLDiv μ κ κ = 0 := by simp [condKLDiv]

/-- Real-valued conditional Kullback–Leibler divergence `(condKLDiv μ κ η).toReal`. -/
noncomputable def condKLDivReal (μ : Measure γ) (κ η : Kernel γ β) : ℝ := (condKLDiv μ κ η).toReal
theorem condKLDivReal_def (μ : Measure γ) (κ η : Kernel γ β) :
    condKLDivReal μ κ η = (condKLDiv μ κ η).toReal := rfl
@[simp, grind =] theorem condKLDivReal_zero_measure (κ η : Kernel γ β) :
    condKLDivReal (0 : Measure γ) κ η = 0 := by simp [condKLDivReal]
@[simp, grind =] theorem condKLDivReal_self (μ : Measure γ) (κ : Kernel γ β) [IsFiniteKernel κ] :
    condKLDivReal μ κ κ = 0 := by simp [condKLDivReal]
theorem condKLDivReal_nonneg (μ : Measure γ) (κ η : Kernel γ β) : 0 ≤ condKLDivReal μ κ η :=
  ENNReal.toReal_nonneg

/-- Conditional Kullback–Leibler divergence agrees with `klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η)` for finite
kernels when the target is countably generated or the source is countable. -/
theorem condKLDiv_eq_klDiv_compProd [MeasurableSpace.CountableOrCountablyGenerated γ β]
    (μ : Measure γ) [IsFiniteMeasure μ] (κ η : Kernel γ β) [IsFiniteKernel κ] [IsFiniteKernel η] :
    condKLDiv μ κ η = klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η) := TauCeti.klDiv_compProd_right.symm

/-- Kernel-level conditional mutual information $\int z \mapsto I(\kappa(z))\,\mathrm{d}\mu(z)$. -/
noncomputable def kernelCondMutualInfo (μ : Measure γ) (κ : Kernel γ (α × β)) : ℝ≥0∞ :=
  ∫⁻ z, mutualInfo (κ z) ∂μ
theorem kernelCondMutualInfo_def (μ : Measure γ) (κ : Kernel γ (α × β)) :
    kernelCondMutualInfo μ κ = ∫⁻ z, mutualInfo (κ z) ∂μ := rfl
@[simp, grind =] theorem kernelCondMutualInfo_zero_measure (κ : Kernel γ (α × β)) :
    kernelCondMutualInfo (0 : Measure γ) κ = 0 := by simp [kernelCondMutualInfo]

/-- Real-valued kernel-level conditional mutual information `(kernelCondMutualInfo μ κ).toReal`. -/
noncomputable def kernelCondMutualInfoReal (μ : Measure γ) (κ : Kernel γ (α × β)) : ℝ :=
  (kernelCondMutualInfo μ κ).toReal
theorem kernelCondMutualInfoReal_def (μ : Measure γ) (κ : Kernel γ (α × β)) :
    kernelCondMutualInfoReal μ κ = (kernelCondMutualInfo μ κ).toReal := rfl
@[simp, grind =] theorem kernelCondMutualInfoReal_zero_measure (κ : Kernel γ (α × β)) :
    kernelCondMutualInfoReal (0 : Measure γ) κ = 0 := by simp [kernelCondMutualInfoReal]
theorem kernelCondMutualInfoReal_nonneg (μ : Measure γ) (κ : Kernel γ (α × β)) :
    0 ≤ kernelCondMutualInfoReal μ κ := ENNReal.toReal_nonneg

/-- Joint pushforward law of `((Z, X), Y)` on `(γ × α) × β` under a measure `P` on `Ω`. -/
noncomputable def jointLawZXY (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (P : Measure Ω) :
    Measure ((γ × α) × β) := P.map fun ω ↦ ((Z ω, X ω), Y ω)
theorem jointLawZXY_def (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (P : Measure Ω) :
    jointLawZXY X Y Z P = P.map fun ω ↦ ((Z ω, X ω), Y ω) := rfl
@[simp, grind =] theorem jointLawZXY_zero (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    jointLawZXY X Y Z (0 : Measure Ω) = 0 := by simp [jointLawZXY]

/-- Under any finite measure `P`, `jointLawZXY X Y Z P` is a finite measure. -/
instance instIsFiniteMeasureJointLawZXY (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (P : Measure Ω) [IsFiniteMeasure P] : IsFiniteMeasure (jointLawZXY X Y Z P) :=
  Measure.isFiniteMeasure_map P _

/-- Under a probability measure `P` and almost-everywhere measurable `X, Y, Z`, `jointLawZXY` is a
probability measure. -/
theorem isProbabilityMeasure_jointLawZXY {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    IsProbabilityMeasure (jointLawZXY X Y Z P) :=
  ⟨by rw [jointLawZXY_def, Measure.map_apply_of_aemeasurable ((hZ.prodMk hX).prodMk hY)
        MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- Reassociation pushforward mapping a law `ρ` on `(γ × α) × β` to `γ × (α × β)` along
`MeasurableEquiv.prodAssoc`. -/
noncomputable def reassocZXY (ρ : Measure ((γ × α) × β)) : Measure (γ × (α × β)) :=
  ρ.map MeasurableEquiv.prodAssoc
theorem reassocZXY_def (ρ : Measure ((γ × α) × β)) :
    reassocZXY ρ = ρ.map MeasurableEquiv.prodAssoc := rfl
@[simp, grind =] theorem reassocZXY_zero : reassocZXY (0 : Measure ((γ × α) × β)) = 0 := by
  simp [reassocZXY]

/-- The first marginal of `reassocZXY ρ` equals `ρ.fst.fst`. -/
theorem fst_reassocZXY (ρ : Measure ((γ × α) × β)) : (reassocZXY ρ).fst = ρ.fst.fst := by
  rw [reassocZXY_def, Measure.fst, Measure.fst, Measure.fst,
    Measure.map_map measurable_fst MeasurableEquiv.prodAssoc.measurable,
    Measure.map_map measurable_fst measurable_fst]; rfl

/-- `reassocZXY ρ` is finite whenever `ρ` is finite. -/
instance instIsFiniteMeasureReassocZXY (ρ : Measure ((γ × α) × β)) [IsFiniteMeasure ρ] :
    IsFiniteMeasure (reassocZXY ρ) := Measure.isFiniteMeasure_map ρ _

/-- `reassocZXY ρ` is a probability measure whenever `ρ` is a probability measure. -/
instance instIsProbabilityMeasureReassocZXY (ρ : Measure ((γ × α) × β))
    [IsProbabilityMeasure ρ] : IsProbabilityMeasure (reassocZXY ρ) :=
  (Measure.isProbabilityMeasure_map_iff MeasurableEquiv.prodAssoc.measurable.aemeasurable).2
    inferInstance

/-- Reassociating `jointLawZXY X Y Z P` yields the joint law of `(Z, (X, Y))`. -/
theorem reassocZXY_jointLawZXY {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    reassocZXY (jointLawZXY X Y Z P) = P.map fun ω ↦ (Z ω, (X ω, Y ω)) := by
  rw [reassocZXY_def, jointLawZXY_def,
    AEMeasurable.map_map_of_aemeasurable MeasurableEquiv.prodAssoc.measurable.aemeasurable
      ((hZ.prodMk hX).prodMk hY)]; rfl

/-- Measure-level conditional mutual information
$\mathsf{I}(X; Y \mid Z) = D_{\mathsf{KL}}(P_{XY \mid Z} \Vert P_{X \mid Z} \otimes P_{Y \mid Z}
\mid P_Z)$ of a joint law `ρ` on `(γ × α) × β` with standard Borel `α` and `β`, defined via the
regular conditional kernel `(reassocZXY ρ).condKernel` over `(reassocZXY ρ).fst`. -/
noncomputable def condMutualInfoMeasure [StandardBorelSpace α] [StandardBorelSpace β]
    (ρ : Measure ((γ × α) × β)) : ℝ≥0∞ := by
  classical
  exact if h : Nonempty α ∧ Nonempty β ∧ IsFiniteMeasure ρ then
    have : Nonempty (α × β) := ⟨(h.1.some, h.2.1.some)⟩
    have : IsFiniteMeasure ρ := h.2.2
    kernelCondMutualInfo (reassocZXY ρ).fst (reassocZXY ρ).condKernel
  else 0

theorem condMutualInfoMeasure_def [StandardBorelSpace α] [StandardBorelSpace β]
    (ρ : Measure ((γ × α) × β)) :
    condMutualInfoMeasure ρ =
      (by classical
          exact if h : Nonempty α ∧ Nonempty β ∧ IsFiniteMeasure ρ then
            have : Nonempty (α × β) := ⟨(h.1.some, h.2.1.some)⟩
            have : IsFiniteMeasure ρ := h.2.2
            kernelCondMutualInfo (reassocZXY ρ).fst (reassocZXY ρ).condKernel
          else 0) := rfl

/-- When `α` and `β` are nonempty standard Borel spaces and `ρ` is finite, `condMutualInfoMeasure`
equals `kernelCondMutualInfo` of `(reassocZXY ρ).condKernel` integrated against
`(reassocZXY ρ).fst`. -/
theorem condMutualInfoMeasure_eq_kernelCondMutualInfo
    [StandardBorelSpace α] [StandardBorelSpace β] [hα : Nonempty α] [hβ : Nonempty β]
    (ρ : Measure ((γ × α) × β)) [hρ : IsFiniteMeasure ρ] :
    condMutualInfoMeasure ρ =
      kernelCondMutualInfo (reassocZXY ρ).fst (reassocZXY ρ).condKernel := by
  rw [condMutualInfoMeasure_def]; split_ifs with h
  · rfl
  · exact False.elim (h ⟨hα, hβ, hρ⟩)

@[simp, grind =] theorem condMutualInfoMeasure_zero [StandardBorelSpace α] [StandardBorelSpace β] :
    condMutualInfoMeasure (0 : Measure ((γ × α) × β)) = 0 := by
  rw [condMutualInfoMeasure_def]; split_ifs <;> simp

/-- Real-valued measure-level conditional mutual information `(condMutualInfoMeasure ρ).toReal`. -/
noncomputable def condMutualInfoMeasureReal [StandardBorelSpace α] [StandardBorelSpace β]
    (ρ : Measure ((γ × α) × β)) : ℝ := (condMutualInfoMeasure ρ).toReal
theorem condMutualInfoMeasureReal_def [StandardBorelSpace α] [StandardBorelSpace β]
    (ρ : Measure ((γ × α) × β)) :
    condMutualInfoMeasureReal ρ = (condMutualInfoMeasure ρ).toReal := rfl
@[simp, grind =] theorem condMutualInfoMeasureReal_zero
    [StandardBorelSpace α] [StandardBorelSpace β] :
    condMutualInfoMeasureReal (0 : Measure ((γ × α) × β)) = 0 := by simp [condMutualInfoMeasureReal]
theorem condMutualInfoMeasureReal_nonneg [StandardBorelSpace α] [StandardBorelSpace β]
    (ρ : Measure ((γ × α) × β)) : 0 ≤ condMutualInfoMeasureReal ρ := ENNReal.toReal_nonneg

private lemma nonempty_of_isProbabilityMeasure {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] : Nonempty X := by
  by_contra! h
  have h1 : μ univ = 1 := measure_univ
  rw [univ_eq_empty_iff.mpr h, measure_empty] at h1
  exact zero_ne_one h1

private lemma kernelCondMutualInfo_condKernel_congr [StandardBorelSpace α] [StandardBorelSpace β]
    [Nonempty (α × β)] {ρ₁ ρ₂ : Measure (γ × (α × β))} [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂]
    (h : ρ₁ = ρ₂) :
    kernelCondMutualInfo ρ₁.fst ρ₁.condKernel = kernelCondMutualInfo ρ₂.fst ρ₂.condKernel := by
  subst h; rfl

/-- **Composition-product evaluation of conditional mutual information**: for a finite conditioning
measure `μZ` on `γ` and Markov kernels `κX : Kernel γ α` and `κY : Kernel (γ × α) β` into standard
Borel spaces `α` and `β`, the conditional mutual information of `(μZ ⊗ₘ κX) ⊗ₘ κY` equals
`∫⁻ z, mutualInfo ((κX ⊗ₖ κY) z) ∂μZ` with no absolute-continuity restriction on marginals. -/
theorem condMutualInfoMeasure_compProd_eq_lintegral_mutualInfo
    [StandardBorelSpace α] [StandardBorelSpace β]
    (μZ : Measure γ) [IsFiniteMeasure μZ]
    (κX : Kernel γ α) [IsMarkovKernel κX]
    (κY : Kernel (γ × α) β) [IsMarkovKernel κY] :
    condMutualInfoMeasure ((μZ ⊗ₘ κX) ⊗ₘ κY) = ∫⁻ z, mutualInfo ((κX ⊗ₖ κY) z) ∂μZ := by
  rcases isEmpty_or_nonempty γ with hγ | hne
  · have hμZ : μZ = 0 := by ext s _; simp [Set.eq_empty_of_isEmpty s]
    simp [hμZ]
  · obtain ⟨z₀⟩ := hne
    obtain ⟨a₀⟩ := nonempty_of_isProbabilityMeasure (κX z₀)
    have : Nonempty α := ⟨a₀⟩
    have : Nonempty β := nonempty_of_isProbabilityMeasure (κY (z₀, a₀))
    have hreassoc : reassocZXY ((μZ ⊗ₘ κX) ⊗ₘ κY) = μZ ⊗ₘ (κX ⊗ₖ κY) := by
      rw [reassocZXY_def, Measure.compProd_assoc']
    rw [condMutualInfoMeasure_eq_kernelCondMutualInfo,
      kernelCondMutualInfo_condKernel_congr hreassoc, kernelCondMutualInfo_def,
      Measure.fst_compProd]
    exact lintegral_congr_ae
      ((condKernel_compProd μZ (κX ⊗ₖ κY)).mono fun z hz ↦ congrArg mutualInfo hz)

/-- Conditional mutual information $\mathsf{I}_P(X; Y \mid Z)$ in `ℝ≥0∞` of random variables
`X : Ω → α`, `Y : Ω → β`, and `Z : Ω → γ` under `P`. -/
noncomputable def condMutualInfoRV [StandardBorelSpace α] [StandardBorelSpace β]
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (P : Measure Ω) : ℝ≥0∞ :=
  condMutualInfoMeasure (jointLawZXY X Y Z P)
theorem condMutualInfoRV_def [StandardBorelSpace α] [StandardBorelSpace β]
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (P : Measure Ω) :
    condMutualInfoRV X Y Z P = condMutualInfoMeasure (jointLawZXY X Y Z P) := rfl
@[simp, grind =] theorem condMutualInfoRV_zero [StandardBorelSpace α] [StandardBorelSpace β]
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    condMutualInfoRV X Y Z (0 : Measure Ω) = 0 := by simp [condMutualInfoRV]

/-- Real-valued conditional mutual information $\mathsf{I}_P(X; Y \mid Z)$ of random variables
under `P`. -/
noncomputable def condMutualInfoRVReal [StandardBorelSpace α] [StandardBorelSpace β]
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (P : Measure Ω) : ℝ :=
  (condMutualInfoRV X Y Z P).toReal
theorem condMutualInfoRVReal_def [StandardBorelSpace α] [StandardBorelSpace β]
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (P : Measure Ω) :
    condMutualInfoRVReal X Y Z P = (condMutualInfoRV X Y Z P).toReal := rfl
@[simp, grind =] theorem condMutualInfoRVReal_zero [StandardBorelSpace α] [StandardBorelSpace β]
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    condMutualInfoRVReal X Y Z (0 : Measure Ω) = 0 := by simp [condMutualInfoRVReal]

/-- Real-valued conditional mutual information of random variables is nonnegative. -/
theorem condMutualInfoRVReal_nonneg [StandardBorelSpace α] [StandardBorelSpace β]
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (P : Measure Ω) : 0 ≤ condMutualInfoRVReal X Y Z P :=
  ENNReal.toReal_nonneg

private lemma condMutualInfoRV_of_unique [StandardBorelSpace α] [StandardBorelSpace β] [Unique γ]
    {X : Ω → α} {Y : Ω → β} (Z : Ω → γ) {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Measurable X) (hY : Measurable Y) :
    condMutualInfoRV X Y Z P = mutualInfoRV X Y P := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  have : Nonempty α := ⟨X ω₀⟩
  have : Nonempty β := ⟨Y ω₀⟩
  have hZ : Z = fun _ ↦ (default : γ) := funext fun ω ↦ Subsingleton.elim (Z ω) default
  let μXY : Measure (α × β) := P.map fun ω ↦ (X ω, Y ω)
  have hμXY : IsProbabilityMeasure μXY :=
    (Measure.isProbabilityMeasure_map_iff (hX.prodMk hY).aemeasurable).2 inferInstance
  have hreassoc : reassocZXY (jointLawZXY X Y Z P) =
      (Measure.dirac (default : γ)) ⊗ₘ Kernel.const γ μXY := by
    rw [Measure.compProd_const,
      reassocZXY_jointLawZXY hX.aemeasurable hY.aemeasurable
        (hZ ▸ measurable_const.aemeasurable)]
    refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
    have hmap : Measurable (fun ω ↦ (Z ω, (X ω, Y ω))) :=
      (hZ ▸ measurable_const).prodMk (hX.prodMk hY)
    rw [Measure.map_apply hmap (hs.prod ht)]
    by_cases hd : (default : γ) ∈ s
    · have hpre : (fun ω ↦ (Z ω, (X ω, Y ω))) ⁻¹' (s ×ˢ t) =
          (fun ω ↦ (X ω, Y ω)) ⁻¹' t := by ext ω; simp [hZ, hd]
      rw [Measure.dirac_apply' _ hs, Set.indicator_of_mem hd, Pi.one_apply, one_mul, hpre,
        Measure.map_apply (hX.prodMk hY) ht]
    · have hpre : (fun ω ↦ (Z ω, (X ω, Y ω))) ⁻¹' (s ×ˢ t) = ∅ := by ext ω; simp [hZ, hd]
      rw [Measure.dirac_apply' _ hs, Set.indicator_of_notMem hd, zero_mul, hpre, measure_empty]
  rw [condMutualInfoRV_def, condMutualInfoMeasure_eq_kernelCondMutualInfo,
    kernelCondMutualInfo_condKernel_congr hreassoc, kernelCondMutualInfo_def,
    Measure.fst_compProd]
  have hae : (fun z ↦ mutualInfo ((Measure.dirac (default : γ) ⊗ₘ Kernel.const γ μXY).condKernel z))
      =ᵐ[Measure.dirac (default : γ)] fun _ ↦ mutualInfo μXY :=
    (condKernel_compProd (Measure.dirac (default : γ)) (Kernel.const γ μXY)).mono fun z hz ↦ by
      dsimp only; rw [hz, Kernel.const_apply]
  rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one, mutualInfoRV_def]

end MeasurablePreliminaries

end Preliminaries

/-! ### Section II-B: Process Windows, Transfer Entropy, and Joint Stationarity -/

section TransferEntropy

/-- History block $X_{t-l}^t = (X_{t-l}, \ldots, X_t)$ of length $l + 1$ at time $t \in \mathbb{Z}$.
-/
def processBlock {Ω α : Type*} (X : ℤ → Ω → α) (t : ℤ) (l : ℕ) (ω : Ω) : Fin (l + 1) → α :=
  fun i ↦ X (t - (l : ℤ) + (i.1 : ℤ)) ω
theorem processBlock_def {Ω α : Type*} (X : ℤ → Ω → α) (t : ℤ) (l : ℕ) (ω : Ω) :
    processBlock X t l ω = fun i ↦ X (t - (l : ℤ) + (i.1 : ℤ)) ω := rfl
@[simp, grind =] theorem processBlock_apply {Ω α : Type*} (X : ℤ → Ω → α) (t : ℤ) (l : ℕ) (ω : Ω)
    (i : Fin (l + 1)) : processBlock X t l ω i = X (t - (l : ℤ) + (i.1 : ℤ)) ω := rfl
@[grind =] theorem processBlock_last {Ω α : Type*} (X : ℤ → Ω → α) (t : ℤ) (l : ℕ) (ω : Ω) :
    processBlock X t l ω (Fin.last l) = X t ω := by simp [processBlock]

/-- Strict past window $Y_{t-k}^{t-1} = (Y_{t-k}, \ldots, Y_{t-1})$ of length $k$ prior to time
$t \in \mathbb{Z}$. -/
def processPastWindow {Ω β : Type*} (Y : ℤ → Ω → β) (t : ℤ) (k : ℕ) (ω : Ω) : Fin k → β :=
  fun i ↦ Y (t - (k : ℤ) + (i.1 : ℤ)) ω
theorem processPastWindow_def {Ω β : Type*} (Y : ℤ → Ω → β) (t : ℤ) (k : ℕ) (ω : Ω) :
    processPastWindow Y t k ω = fun i ↦ Y (t - (k : ℤ) + (i.1 : ℤ)) ω := rfl
@[simp, grind =] theorem processPastWindow_apply {Ω β : Type*} (Y : ℤ → Ω → β) (t : ℤ) (k : ℕ)
    (ω : Ω) (i : Fin k) : processPastWindow Y t k ω i = Y (t - (k : ℤ) + (i.1 : ℤ)) ω := rfl

section MeasurableWindows

variable {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]

/-- If every time slice `X s` is measurable, then `processBlock X t l` is measurable. -/
@[fun_prop] theorem measurable_processBlock {X : ℤ → Ω → α} (hX : ∀ s : ℤ, Measurable (X s))
    (t : ℤ) (l : ℕ) : Measurable (processBlock X t l) :=
  measurable_pi_iff.2 fun i ↦ hX (t - (l : ℤ) + (i.1 : ℤ))

/-- If every time slice `Y s` is measurable, then `processPastWindow Y t k` is measurable. -/
@[fun_prop] theorem measurable_processPastWindow {Y : ℤ → Ω → β} (hY : ∀ s : ℤ, Measurable (Y s))
    (t : ℤ) (k : ℕ) : Measurable (processPastWindow Y t k) :=
  measurable_pi_iff.2 fun i ↦ hY (t - (k : ℤ) + (i.1 : ℤ))

/-- Joint $\mathbb{Z}$-shift stationarity of two discrete-time processes `X` and `Y` under `P`. -/
def IsJointlyStationaryZ (X : ℤ → Ω → α) (Y : ℤ → Ω → β) (P : Measure Ω) : Prop :=
  (∀ t : ℤ, Measurable (X t)) ∧ (∀ t : ℤ, Measurable (Y t)) ∧
    ∀ s : ℤ, P.map (fun ω (t : ℤ) ↦ (X (t + s) ω, Y (t + s) ω)) =
      P.map (fun ω (t : ℤ) ↦ (X t ω, Y t ω))
theorem isJointlyStationaryZ_def (X : ℤ → Ω → α) (Y : ℤ → Ω → β) (P : Measure Ω) :
    IsJointlyStationaryZ X Y P ↔
      (∀ t : ℤ, Measurable (X t)) ∧ (∀ t : ℤ, Measurable (Y t)) ∧
        ∀ s : ℤ, P.map (fun ω (t : ℤ) ↦ (X (t + s) ω, Y (t + s) ω)) =
          P.map (fun ω (t : ℤ) ↦ (X t ω, Y t ω)) := Iff.rfl
theorem IsJointlyStationaryZ.measurable_left {X : ℤ → Ω → α} {Y : ℤ → Ω → β} {P : Measure Ω}
    (h : IsJointlyStationaryZ X Y P) (t : ℤ) : Measurable (X t) := h.1 t
theorem IsJointlyStationaryZ.measurable_right {X : ℤ → Ω → α} {Y : ℤ → Ω → β} {P : Measure Ω}
    (h : IsJointlyStationaryZ X Y P) (t : ℤ) : Measurable (Y t) := h.2.1 t
theorem IsJointlyStationaryZ.map_shift {X : ℤ → Ω → α} {Y : ℤ → Ω → β} {P : Measure Ω}
    (h : IsJointlyStationaryZ X Y P) (s : ℤ) :
    P.map (fun ω (t : ℤ) ↦ (X (t + s) ω, Y (t + s) ω)) =
      P.map (fun ω (t : ℤ) ↦ (X t ω, Y t ω)) := h.2.2 s

section StandardBorelTE

variable [StandardBorelSpace α] [StandardBorelSpace β]

/-- Transfer entropy $\mathsf{TE}(t; k, l) = \mathsf{I}_P(X_{t-l}^t; Y_t \mid Y_{t-k}^{t-1})$ in
`ℝ≥0∞`. -/
noncomputable def transferEntropy (X : ℤ → Ω → α) (Y : ℤ → Ω → β) (P : Measure Ω)
    (t : ℤ) (k l : ℕ) : ℝ≥0∞ :=
  condMutualInfoRV (processBlock X t l) (Y t) (processPastWindow Y t k) P
theorem transferEntropy_def (X : ℤ → Ω → α) (Y : ℤ → Ω → β) (P : Measure Ω) (t : ℤ) (k l : ℕ) :
    transferEntropy X Y P t k l =
      condMutualInfoRV (processBlock X t l) (Y t) (processPastWindow Y t k) P := rfl
@[simp, grind =] theorem transferEntropy_zero_measure (X : ℤ → Ω → α) (Y : ℤ → Ω → β) (t : ℤ)
    (k l : ℕ) : transferEntropy X Y (0 : Measure Ω) t k l = 0 := by simp [transferEntropy]

/-- Real-valued transfer entropy $\mathsf{TE}(t; k, l)$. -/
noncomputable def transferEntropyReal (X : ℤ → Ω → α) (Y : ℤ → Ω → β) (P : Measure Ω)
    (t : ℤ) (k l : ℕ) : ℝ :=
  (transferEntropy X Y P t k l).toReal
theorem transferEntropyReal_def (X : ℤ → Ω → α) (Y : ℤ → Ω → β) (P : Measure Ω)
    (t : ℤ) (k l : ℕ) :
    transferEntropyReal X Y P t k l = (transferEntropy X Y P t k l).toReal := rfl
@[simp, grind =] theorem transferEntropyReal_zero_measure (X : ℤ → Ω → α) (Y : ℤ → Ω → β) (t : ℤ)
    (k l : ℕ) : transferEntropyReal X Y (0 : Measure Ω) t k l = 0 := by simp [transferEntropyReal]
theorem transferEntropyReal_nonneg (X : ℤ → Ω → α) (Y : ℤ → Ω → β) (P : Measure Ω)
    (t : ℤ) (k l : ℕ) : 0 ≤ transferEntropyReal X Y P t k l := ENNReal.toReal_nonneg

/-- Stationary transfer entropy $\mathsf{TE}(k, l) = \mathsf{I}_P(X^l; Y_l \mid Y_{l-k}^{l-1})$ in
`ℝ≥0∞`. -/
noncomputable def stationaryTransferEntropy (X : ℤ → Ω → α) (Y : ℤ → Ω → β) (P : Measure Ω)
    (k l : ℕ) : ℝ≥0∞ :=
  transferEntropy X Y P (l : ℤ) k l
theorem stationaryTransferEntropy_def (X : ℤ → Ω → α) (Y : ℤ → Ω → β) (P : Measure Ω) (k l : ℕ) :
    stationaryTransferEntropy X Y P k l = transferEntropy X Y P (l : ℤ) k l := rfl
@[simp, grind =] theorem stationaryTransferEntropy_zero_measure (X : ℤ → Ω → α) (Y : ℤ → Ω → β)
    (k l : ℕ) : stationaryTransferEntropy X Y (0 : Measure Ω) k l = 0 := by
  simp [stationaryTransferEntropy]

/-- Real-valued stationary transfer entropy $\mathsf{TE}(k, l)$. -/
noncomputable def stationaryTransferEntropyReal (X : ℤ → Ω → α) (Y : ℤ → Ω → β) (P : Measure Ω)
    (k l : ℕ) : ℝ :=
  (stationaryTransferEntropy X Y P k l).toReal
theorem stationaryTransferEntropyReal_def (X : ℤ → Ω → α) (Y : ℤ → Ω → β) (P : Measure Ω)
    (k l : ℕ) :
    stationaryTransferEntropyReal X Y P k l = (stationaryTransferEntropy X Y P k l).toReal := rfl
theorem stationaryTransferEntropyReal_eq_transferEntropyReal (X : ℤ → Ω → α) (Y : ℤ → Ω → β)
    (P : Measure Ω) (k l : ℕ) :
    stationaryTransferEntropyReal X Y P k l = transferEntropyReal X Y P (l : ℤ) k l := rfl
@[simp, grind =] theorem stationaryTransferEntropyReal_zero_measure (X : ℤ → Ω → α)
    (Y : ℤ → Ω → β) (k l : ℕ) :
    stationaryTransferEntropyReal X Y (0 : Measure Ω) k l = 0 := by
  simp [stationaryTransferEntropyReal]
theorem stationaryTransferEntropyReal_nonneg (X : ℤ → Ω → α) (Y : ℤ → Ω → β) (P : Measure Ω)
    (k l : ℕ) : 0 ≤ stationaryTransferEntropyReal X Y P k l := ENNReal.toReal_nonneg

/-- **Reduction of `(0, 0)` stationary transfer entropy to mutual information**: because the length-
`0` past window `Fin 0 → β` is `Unique` and the length-`1` block `Fin 1 → α` is measurably
equivalent to `α` via evaluation at `0`, `stationaryTransferEntropy X Y P 0 0` equals
`mutualInfoRV (X 0) (Y 0) P`. -/
theorem stationaryTransferEntropy_zero_zero_eq_mutualInfoRV
    {X : ℤ → Ω → α} {Y : ℤ → Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Measurable (X 0)) (hY : Measurable (Y 0)) :
    stationaryTransferEntropy X Y P 0 0 = mutualInfoRV (X 0) (Y 0) P := by
  have hblk_eq : processBlock X 0 0 = fun ω (_ : Fin 1) ↦ X 0 ω := by
    funext ω i; rw [Fin.eq_zero i]; simp [processBlock]
  have hblk_meas : Measurable (processBlock X 0 0) :=
    hblk_eq ▸ measurable_pi_iff.2 fun _ ↦ hX
  rw [stationaryTransferEntropy_def, Nat.cast_zero, transferEntropy_def,
    condMutualInfoRV_of_unique (processPastWindow Y 0 0) hblk_meas hY]
  let e : (Fin 1 → α) ≃ᵐ α := MeasurableEquiv.funUnique (Fin 1) α
  have he1 : e ∘ processBlock X 0 0 = X 0 := by funext ω; simp [e, hblk_eq]
  have he2 : e.symm ∘ X 0 = processBlock X 0 0 := by
    funext ω i; rw [Fin.eq_zero i]; simp [e]
  refine le_antisymm ?_ ?_
  · simpa [he2] using
      mutualInfoRV_comp_le hX.aemeasurable hY.aemeasurable e.symm.measurable measurable_id
  · simpa [he1] using
      mutualInfoRV_comp_le hblk_meas.aemeasurable hY.aemeasurable e.measurable measurable_id

/-- Real-valued `(0, 0)` stationary transfer entropy equals `(mutualInfoRV (X 0) (Y 0) P).toReal`.
-/
theorem stationaryTransferEntropyReal_zero_zero_eq_mutualInfoRV
    {X : ℤ → Ω → α} {Y : ℤ → Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Measurable (X 0)) (hY : Measurable (Y 0)) :
    stationaryTransferEntropyReal X Y P 0 0 = (mutualInfoRV (X 0) (Y 0) P).toReal := by
  rw [stationaryTransferEntropyReal_def, stationaryTransferEntropy_zero_zero_eq_mutualInfoRV hX hY]

/-- Single-parameter order-$l$ transfer entropy $\mathsf{TE}(l) = \mathsf{TE}(l, l)$ in `ℝ≥0∞`. -/
noncomputable def transferEntropyOrder (X : ℤ → Ω → α) (Y : ℤ → Ω → β) (P : Measure Ω)
    (l : ℕ) : ℝ≥0∞ :=
  stationaryTransferEntropy X Y P l l
theorem transferEntropyOrder_def (X : ℤ → Ω → α) (Y : ℤ → Ω → β) (P : Measure Ω) (l : ℕ) :
    transferEntropyOrder X Y P l = stationaryTransferEntropy X Y P l l := rfl
@[simp, grind =] theorem transferEntropyOrder_zero_measure (X : ℤ → Ω → α) (Y : ℤ → Ω → β)
    (l : ℕ) : transferEntropyOrder X Y (0 : Measure Ω) l = 0 := by simp [transferEntropyOrder]

/-- Real-valued single-parameter order-$l$ transfer entropy $\mathsf{TE}(l)$. -/
noncomputable def transferEntropyOrderReal (X : ℤ → Ω → α) (Y : ℤ → Ω → β) (P : Measure Ω)
    (l : ℕ) : ℝ :=
  (transferEntropyOrder X Y P l).toReal
theorem transferEntropyOrderReal_def (X : ℤ → Ω → α) (Y : ℤ → Ω → β) (P : Measure Ω) (l : ℕ) :
    transferEntropyOrderReal X Y P l = (transferEntropyOrder X Y P l).toReal := rfl
theorem transferEntropyOrderReal_eq_stationaryTransferEntropyReal (X : ℤ → Ω → α)
    (Y : ℤ → Ω → β) (P : Measure Ω) (l : ℕ) :
    transferEntropyOrderReal X Y P l = stationaryTransferEntropyReal X Y P l l := rfl
@[simp, grind =] theorem transferEntropyOrderReal_zero_measure (X : ℤ → Ω → α) (Y : ℤ → Ω → β)
    (l : ℕ) : transferEntropyOrderReal X Y (0 : Measure Ω) l = 0 := by
  simp [transferEntropyOrderReal]
theorem transferEntropyOrderReal_nonneg (X : ℤ → Ω → α) (Y : ℤ → Ω → β) (P : Measure Ω)
    (l : ℕ) : 0 ≤ transferEntropyOrderReal X Y P l := ENNReal.toReal_nonneg

end StandardBorelTE

end MeasurableWindows

end TransferEntropy

/-! ### Section II-C: Directed Information and Directed Information Rate -/

section DirectedInformation

variable {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
  [StandardBorelSpace α] [StandardBorelSpace β]

/-- Finite-horizon directed information $\mathsf{I}(X^n \to Y^n) = \sum_{i=0}^{n-1} \mathsf{TE}(i)$
in `ℝ≥0∞`. -/
noncomputable def directedInfo (X : ℤ → Ω → α) (Y : ℤ → Ω → β) (P : Measure Ω) (n : ℕ) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range n, transferEntropyOrder X Y P i
theorem directedInfo_def (X : ℤ → Ω → α) (Y : ℤ → Ω → β) (P : Measure Ω) (n : ℕ) :
    directedInfo X Y P n = ∑ i ∈ Finset.range n, transferEntropyOrder X Y P i := rfl
@[simp, grind =] theorem directedInfo_zero (X : ℤ → Ω → α) (Y : ℤ → Ω → β) (P : Measure Ω) :
    directedInfo X Y P 0 = 0 := by simp [directedInfo]
theorem directedInfo_succ (X : ℤ → Ω → α) (Y : ℤ → Ω → β) (P : Measure Ω) (n : ℕ) :
    directedInfo X Y P (n + 1) = directedInfo X Y P n + transferEntropyOrder X Y P n :=
  Finset.sum_range_succ _ n
@[simp, grind =] theorem directedInfo_zero_measure (X : ℤ → Ω → α) (Y : ℤ → Ω → β) (n : ℕ) :
    directedInfo X Y (0 : Measure Ω) n = 0 := by simp [directedInfo]

/-- Real-valued finite-horizon directed information $\mathsf{I}(X^n \to Y^n)$. -/
noncomputable def directedInfoReal (X : ℤ → Ω → α) (Y : ℤ → Ω → β) (P : Measure Ω) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, transferEntropyOrderReal X Y P i
theorem directedInfoReal_def (X : ℤ → Ω → α) (Y : ℤ → Ω → β) (P : Measure Ω) (n : ℕ) :
    directedInfoReal X Y P n = ∑ i ∈ Finset.range n, transferEntropyOrderReal X Y P i := rfl
@[simp, grind =] theorem directedInfoReal_zero (X : ℤ → Ω → α) (Y : ℤ → Ω → β) (P : Measure Ω) :
    directedInfoReal X Y P 0 = 0 := by simp [directedInfoReal]
theorem directedInfoReal_succ (X : ℤ → Ω → α) (Y : ℤ → Ω → β) (P : Measure Ω) (n : ℕ) :
    directedInfoReal X Y P (n + 1) =
      directedInfoReal X Y P n + transferEntropyOrderReal X Y P n :=
  Finset.sum_range_succ _ n
@[simp, grind =] theorem directedInfoReal_zero_measure (X : ℤ → Ω → α) (Y : ℤ → Ω → β) (n : ℕ) :
    directedInfoReal X Y (0 : Measure Ω) n = 0 := by simp [directedInfoReal]
theorem directedInfoReal_nonneg (X : ℤ → Ω → α) (Y : ℤ → Ω → β) (P : Measure Ω) (n : ℕ) :
    0 ≤ directedInfoReal X Y P n :=
  Finset.sum_nonneg fun i _ ↦ transferEntropyOrderReal_nonneg X Y P i

/-- Convergence predicate stating that the Cesàro averages
$\frac{1}{n}\mathsf{I}(X^n \to Y^n)$ converge to the directed information rate $r \in \mathbb{R}$.
-/
def TendstoDirectedInfoRate (X : ℤ → Ω → α) (Y : ℤ → Ω → β) (P : Measure Ω) (r : ℝ) : Prop :=
  Tendsto (fun n : ℕ ↦ directedInfoReal X Y P n / (n : ℝ)) atTop (𝓝 r)
theorem tendstoDirectedInfoRate_def (X : ℤ → Ω → α) (Y : ℤ → Ω → β) (P : Measure Ω) (r : ℝ) :
    TendstoDirectedInfoRate X Y P r ↔
      Tendsto (fun n : ℕ ↦ directedInfoReal X Y P n / (n : ℝ)) atTop (𝓝 r) := Iff.rfl

/-- Asymptotic directed information rate $\mathsf{I}(\mathbb{X} \to \mathbb{Y})$. -/
noncomputable def directedInfoRate (X : ℤ → Ω → α) (Y : ℤ → Ω → β) (P : Measure Ω) : ℝ :=
  limUnder atTop (fun n : ℕ ↦ directedInfoReal X Y P n / (n : ℝ))
theorem directedInfoRate_def (X : ℤ → Ω → α) (Y : ℤ → Ω → β) (P : Measure Ω) :
    directedInfoRate X Y P = limUnder atTop (fun n : ℕ ↦ directedInfoReal X Y P n / (n : ℝ)) := rfl
theorem TendstoDirectedInfoRate.directedInfoRate_eq {X : ℤ → Ω → α} {Y : ℤ → Ω → β}
    {P : Measure Ω} {r : ℝ} (h : TendstoDirectedInfoRate X Y P r) :
    directedInfoRate X Y P = r := h.limUnder_eq

end DirectedInformation

/-! ### Section III-A: TREET KL Divergences and Empirical Donsker–Varadhan Objectives -/

section TREET

section PopulationKLY

variable {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]

/-- First TREET population KL divergence term $\mathsf{D}_Y$ in `ℝ≥0∞` against a reference measure
`refY` on `β`. -/
noncomputable def treetKLTermY (Y : ℤ → Ω → β) (P : Measure Ω) (refY : Measure β) (l : ℕ) :
    ℝ≥0∞ :=
  klDiv (P.map fun ω ↦ (processPastWindow Y (l : ℤ) l ω, Y (l : ℤ) ω))
    ((P.map (processPastWindow Y (l : ℤ) l)).prod refY)
theorem treetKLTermY_def (Y : ℤ → Ω → β) (P : Measure Ω) (refY : Measure β) (l : ℕ) :
    treetKLTermY Y P refY l =
      klDiv (P.map fun ω ↦ (processPastWindow Y (l : ℤ) l ω, Y (l : ℤ) ω))
        ((P.map (processPastWindow Y (l : ℤ) l)).prod refY) := rfl
@[simp, grind =] theorem treetKLTermY_zero_measure (Y : ℤ → Ω → β) (refY : Measure β) (l : ℕ) :
    treetKLTermY Y (0 : Measure Ω) refY l = 0 := by simp [treetKLTermY]

/-- Real-valued first TREET population KL divergence term $\mathsf{D}_Y$. -/
noncomputable def treetKLTermYReal (Y : ℤ → Ω → β) (P : Measure Ω) (refY : Measure β) (l : ℕ) :
    ℝ :=
  (treetKLTermY Y P refY l).toReal
theorem treetKLTermYReal_def (Y : ℤ → Ω → β) (P : Measure Ω) (refY : Measure β) (l : ℕ) :
    treetKLTermYReal Y P refY l = (treetKLTermY Y P refY l).toReal := rfl
@[simp, grind =] theorem treetKLTermYReal_zero_measure (Y : ℤ → Ω → β) (refY : Measure β) (l : ℕ) :
    treetKLTermYReal Y (0 : Measure Ω) refY l = 0 := by simp [treetKLTermYReal]
theorem treetKLTermYReal_nonneg (Y : ℤ → Ω → β) (P : Measure Ω) (refY : Measure β) (l : ℕ) :
    0 ≤ treetKLTermYReal Y P refY l := ENNReal.toReal_nonneg

end PopulationKLY

section PopulationKLYX

variable {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]

/-- Second TREET population KL divergence term $\mathsf{D}_{YX}$ in `ℝ≥0∞` against a reference
measure `refY` on `β`. -/
noncomputable def treetKLTermYX (X : ℤ → Ω → α) (Y : ℤ → Ω → β) (P : Measure Ω)
    (refY : Measure β) (l : ℕ) : ℝ≥0∞ :=
  klDiv (jointLawZXY (processBlock X (l : ℤ) l) (Y (l : ℤ)) (processPastWindow Y (l : ℤ) l) P)
    ((P.map fun ω ↦ (processPastWindow Y (l : ℤ) l ω, processBlock X (l : ℤ) l ω)).prod refY)
theorem treetKLTermYX_def (X : ℤ → Ω → α) (Y : ℤ → Ω → β) (P : Measure Ω)
    (refY : Measure β) (l : ℕ) :
    treetKLTermYX X Y P refY l =
      klDiv (jointLawZXY (processBlock X (l : ℤ) l) (Y (l : ℤ)) (processPastWindow Y (l : ℤ) l) P)
        ((P.map fun ω ↦ (processPastWindow Y (l : ℤ) l ω, processBlock X (l : ℤ) l ω)).prod refY) :=
  rfl
@[simp, grind =] theorem treetKLTermYX_zero_measure (X : ℤ → Ω → α) (Y : ℤ → Ω → β)
    (refY : Measure β) (l : ℕ) : treetKLTermYX X Y (0 : Measure Ω) refY l = 0 := by
  simp [treetKLTermYX]

/-- Real-valued second TREET population KL divergence term $\mathsf{D}_{YX}$. -/
noncomputable def treetKLTermYXReal (X : ℤ → Ω → α) (Y : ℤ → Ω → β) (P : Measure Ω)
    (refY : Measure β) (l : ℕ) : ℝ :=
  (treetKLTermYX X Y P refY l).toReal
theorem treetKLTermYXReal_def (X : ℤ → Ω → α) (Y : ℤ → Ω → β) (P : Measure Ω)
    (refY : Measure β) (l : ℕ) :
    treetKLTermYXReal X Y P refY l = (treetKLTermYX X Y P refY l).toReal := rfl
@[simp, grind =] theorem treetKLTermYXReal_zero_measure (X : ℤ → Ω → α) (Y : ℤ → Ω → β)
    (refY : Measure β) (l : ℕ) : treetKLTermYXReal X Y (0 : Measure Ω) refY l = 0 := by
  simp [treetKLTermYXReal]
theorem treetKLTermYXReal_nonneg (X : ℤ → Ω → α) (Y : ℤ → Ω → β) (P : Measure Ω)
    (refY : Measure β) (l : ℕ) : 0 ≤ treetKLTermYXReal X Y P refY l := ENNReal.toReal_nonneg

end PopulationKLYX

/-- Population Donsker–Varadhan functional $\mathbb{E}_\mu[g] - \log \mathbb{E}_\nu[e^g]$. -/
noncomputable def dvFunctional {E : Type*} [MeasurableSpace E]
    (μ ν : Measure E) (g : E → ℝ) : ℝ :=
  ∫ x, g x ∂μ - Real.log (∫ x, Real.exp (g x) ∂ν)
theorem dvFunctional_def {E : Type*} [MeasurableSpace E] (μ ν : Measure E) (g : E → ℝ) :
    dvFunctional μ ν g = ∫ x, g x ∂μ - Real.log (∫ x, Real.exp (g x) ∂ν) := rfl
@[simp, grind =] theorem dvFunctional_zero {E : Type*} [MeasurableSpace E] (μ ν : Measure E)
    [IsProbabilityMeasure ν] : dvFunctional μ ν (fun _ ↦ 0) = 0 := by simp [dvFunctional]

/-- Empirical Donsker–Varadhan objective over `n` positive samples and `n` reference samples. -/
noncomputable def empiricalDV {E : Type*} (n : ℕ) (posSamples refSamples : ℕ → E)
    (g : E → ℝ) : ℝ :=
  (∑ i ∈ Finset.range n, g (posSamples i)) / (n : ℝ) -
    Real.log ((∑ i ∈ Finset.range n, Real.exp (g (refSamples i))) / (n : ℝ))
theorem empiricalDV_def {E : Type*} (n : ℕ) (posSamples refSamples : ℕ → E) (g : E → ℝ) :
    empiricalDV n posSamples refSamples g =
      (∑ i ∈ Finset.range n, g (posSamples i)) / (n : ℝ) -
        Real.log ((∑ i ∈ Finset.range n, Real.exp (g (refSamples i))) / (n : ℝ)) := rfl
@[simp, grind =] theorem empiricalDV_zero_samples {E : Type*} (posSamples refSamples : ℕ → E)
    (g : E → ℝ) : empiricalDV 0 posSamples refSamples g = 0 := by simp [empiricalDV]
@[simp, grind =] theorem empiricalDV_zero_fun {E : Type*} (n : ℕ) (posSamples refSamples : ℕ → E) :
    empiricalDV n posSamples refSamples (fun _ ↦ 0) = 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [empiricalDV]
  · simp [empiricalDV, div_self (Nat.cast_ne_zero.2 hn : (n : ℝ) ≠ 0)]

/-- Empirical TREET objective $\widehat{\mathsf{D}}_Y(D_n) = \sup_{g_y \in G_Y}
\widehat{\mathsf{D}}_Y(D_n, g_y)$ over a function class `G`. -/
noncomputable def treetClassDvy {E : Type*} (n : ℕ) (posSamples refSamples : ℕ → E)
    (G : Set (E → ℝ)) : ℝ :=
  sSup (empiricalDV n posSamples refSamples '' G)
theorem treetClassDvy_def {E : Type*} (n : ℕ) (posSamples refSamples : ℕ → E) (G : Set (E → ℝ)) :
    treetClassDvy n posSamples refSamples G = sSup (empiricalDV n posSamples refSamples '' G) := rfl
@[simp, grind =] theorem treetClassDvy_empty {E : Type*} (n : ℕ) (posSamples refSamples : ℕ → E) :
    treetClassDvy n posSamples refSamples ∅ = 0 := by simp [treetClassDvy]
@[simp, grind =] theorem treetClassDvy_zero_samples {E : Type*}
    (posSamples refSamples : ℕ → E) (G : Set (E → ℝ)) :
    treetClassDvy 0 posSamples refSamples G = 0 := by
  rcases G.eq_empty_or_nonempty with rfl | hG
  · simp [treetClassDvy]
  · have himg : empiricalDV 0 posSamples refSamples '' G = {0} := by ext y; simp [hG]
    rw [treetClassDvy_def, himg, csSup_singleton]

/-- Empirical TREET objective $\widehat{\mathsf{D}}_{YX}(D_n) = \sup_{g_{xy} \in G_{YX}}
\widehat{\mathsf{D}}_{YX}(D_n, g_{xy})$ over a function class `G`. -/
noncomputable def treetClassDvyx {E : Type*} (n : ℕ) (posSamples refSamples : ℕ → E)
    (G : Set (E → ℝ)) : ℝ :=
  sSup (empiricalDV n posSamples refSamples '' G)
theorem treetClassDvyx_def {E : Type*} (n : ℕ) (posSamples refSamples : ℕ → E) (G : Set (E → ℝ)) :
    treetClassDvyx n posSamples refSamples G = sSup (empiricalDV n posSamples refSamples '' G) :=
  rfl
@[simp, grind =] theorem treetClassDvyx_empty {E : Type*} (n : ℕ) (posSamples refSamples : ℕ → E) :
    treetClassDvyx n posSamples refSamples ∅ = 0 := by simp [treetClassDvyx]
@[simp, grind =] theorem treetClassDvyx_zero_samples {E : Type*}
    (posSamples refSamples : ℕ → E) (G : Set (E → ℝ)) :
    treetClassDvyx 0 posSamples refSamples G = 0 :=
  treetClassDvy_zero_samples posSamples refSamples G

/-- The TREET transfer entropy estimator $\widehat{\mathsf{TE}}_{\mathsf{TREET}}(D_n; l)$ given by
the difference $\widehat{\mathsf{D}}_{YX}(D_n) - \widehat{\mathsf{D}}_Y(D_n)$. -/
noncomputable def treetEstimator {EY EXY : Type*} (n : ℕ)
    (posY refY : ℕ → EY) (posYX refYX : ℕ → EXY)
    (GY : Set (EY → ℝ)) (GYX : Set (EXY → ℝ)) : ℝ :=
  treetClassDvyx n posYX refYX GYX - treetClassDvy n posY refY GY
theorem treetEstimator_def {EY EXY : Type*} (n : ℕ)
    (posY refY : ℕ → EY) (posYX refYX : ℕ → EXY)
    (GY : Set (EY → ℝ)) (GYX : Set (EXY → ℝ)) :
    treetEstimator n posY refY posYX refYX GY GYX =
      treetClassDvyx n posYX refYX GYX - treetClassDvy n posY refY GY := rfl
@[simp, grind =] theorem treetEstimator_empty {EY EXY : Type*} (n : ℕ)
    (posY refY : ℕ → EY) (posYX refYX : ℕ → EXY) :
    treetEstimator n posY refY posYX refYX ∅ ∅ = 0 := by simp [treetEstimator]
@[simp, grind =] theorem treetEstimator_zero_samples {EY EXY : Type*}
    (posY refY : ℕ → EY) (posYX refYX : ℕ → EXY)
    (GY : Set (EY → ℝ)) (GYX : Set (EXY → ℝ)) :
    treetEstimator 0 posY refY posYX refYX GY GYX = 0 := by simp [treetEstimator]

end TREET

end Papers.arxiv_2402_06919
