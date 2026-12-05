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

public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2402_06919.Architecture
public import Papers.arxiv_2402_06919.Defs
public import Papers.arxiv_2402_06919.TransferEntropy
import Mathlib.Probability.Kernel.Composition.Lemmas

/-!
# Channel Capacity, Optimal Transfer Entropy, Causal NDG Rollout, and Density Recovery

Formalizes the feedforward/feedback channel capacity formulations, Massey's causal non-feedback
conservation law, optimal transfer entropy reduction, zero-padded causal Neural Distribution
Generator (NDG) autoregressive rollout, and conditional density recovery of Omer Luxembourg, Dor
Tsur, and Haim Permuter, *TREET: TRansfer Entropy Estimation via Transformers*
(`arXiv:2402.06919v1`), proved under standard Lean axioms.

## Main declarations

* Channel capacity & Massey conservation law: `mutualInfoRV_processPastWindow_zero`,
  `finiteBlockMIReal`, `feedforwardHorizonCapacity`, `feedforwardCapacity`,
  `feedbackHorizonCapacity`, `feedbackCapacity`, `reverseDirectedInfo`, `IsCausalNoFeedback`,
  `condMutualInfoRV_comm`, `mutualInfoRV_prod_left`,
  `mutualInfoRV_processPastWindow_eq_directedInfo_add_reverseDirectedInfo`,
  `directedInfo_le_mutualInfoRV`, `IsCausalNoFeedback.directedInfo_eq_mutualInfoRV`,
  `IsCausalNoFeedback.directedInfoReal_eq_finiteBlockMIReal`,
  `feedbackHorizonCapacity_eq_feedforwardHorizonCapacity_of_no_feedback`,
  `feedbackCapacity_eq_feedforwardCapacity_of_no_feedback`,
  `feedforwardHorizonCapacity_le_feedbackHorizonCapacity`.
* Optimal transfer entropy: `reorderBlockJoint`, `reorderExtBlockJoint`,
  `extendedBlockChannelKernel`, `singleBlockJointLaw`, `extendedPastJointLaw`,
  `extendedPastJointLaw_eq_singleBlockJointLaw_snd`, `channelBlockTE`, `extendedPastBlockTE`,
  `extendedPastBlockTE_eq_channelBlockTE_snd`,
  `extendedPastBlockTE_compProd_eq_channelBlockTE_snd`, `horizonOptimalTE`,
  `singleBlockOptimalTE`, `optimalTransferEntropy`, `horizonOptimalTE_eq_singleBlockOptimalTE`,
  `tendsto_optimalTransferEntropy_horizon`, `optimalTransferEntropy_eq_singleBlockOptimalTE`,
  `optimalTransferEntropy_univ_eq_iSup_probMeasure`.
* Causal NDG tokens & rollout: `ndgHistoryToken`, `ndgPresentToken`, `ndgInputSequence`,
  `ndgFeedbackHistoryToken`, `ndgFeedbackPresentToken`, `ndgFeedbackInputSequence`,
  `ndgInputMatrix`, `ndgAutoregressiveStep`, `shiftHistoryWindow`, `ndgRolloutWindow`,
  `ndgAutoregressiveRollout`, `ndgEval_eq_of_prefix_eq`, `ndgAutoregressiveStep_eq_of_prefix_eq`,
  `ndgAutoregressiveRollout_eq_of_prefix_eq`, `measurable_ndgAutoregressiveStep`,
  `measurable_ndgAutoregressiveRollout`, `ndgGeneratedBlock`, `ndgInducedBlockLaw`,
  `isProbabilityMeasure_ndgInducedBlockLaw`,
  `channelBlockTE_ndgInducedBlockLaw_le_optimalTransferEntropy`.
* Conditional density recovery: `treetConditionalDensity`, `treetConditionalDensity_log_ratio`,
  `treetConditionalDensity_log_ratio_add_const`, `normalizedTreetDensity`,
  `normalizedTreetDensity_nonneg`, `sum_normalizedTreetDensity_eq_one`,
  `normalizedTreetDensity_add_const`.

## Source correspondence

* `arXiv:2402.06919v1`: Section IV, Remark 1, Lemma 3 &
  Appendix D, NDG rollout
  (`\label{sec:optimization_te}`, `Figures/ndg_transformer.tex`), and Section V-D.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_06919

open Filter MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### Section IV, Remark 1: Feedforward and Feedback Channel Capacity -/

section ChannelCapacity
variable {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]

/-- Length-`0` past windows have zero `ℝ≥0∞` mutual information under any probability measure. -/
@[simp, grind =] theorem mutualInfoRV_processPastWindow_zero (X : ℤ → Ω → α) (Y : ℤ → Ω → β)
    (P : Measure Ω) [IsProbabilityMeasure P] :
    mutualInfoRV (processPastWindow X (0 : ℤ) 0) (processPastWindow Y (0 : ℤ) 0) P = 0 := by
  have hp1 : Measurable (processPastWindow X (0 : ℤ) 0) := measurable_pi_iff.2 fun i ↦ Fin.elim0 i
  have hp2 : Measurable (processPastWindow Y (0 : ℤ) 0) := measurable_pi_iff.2 fun i ↦ Fin.elim0 i
  have heq : (P.map fun ω ↦ (processPastWindow X (0 : ℤ) 0 ω, processPastWindow Y (0 : ℤ) 0 ω)) =
      (P.map (processPastWindow X (0 : ℤ) 0)).prod (P.map (processPastWindow Y (0 : ℤ) 0)) := by
    refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
    rw [Measure.map_apply (hp1.prodMk hp2) (hs.prod ht),
      Measure.map_apply hp1 hs, Measure.map_apply hp2 ht]
    rcases Set.eq_empty_or_nonempty s with rfl | ⟨x₀, hx₀⟩
    · simp
    · rcases Set.eq_empty_or_nonempty t with rfl | ⟨y₀, hy₀⟩
      · simp
      · have hs_univ : s = Set.univ := Set.eq_univ_of_forall fun z ↦ Subsingleton.elim x₀ z ▸ hx₀
        have ht_univ : t = Set.univ := Set.eq_univ_of_forall fun z ↦ Subsingleton.elim y₀ z ▸ hy₀
        subst hs_univ ht_univ; simp
  rw [mutualInfoRV_def, heq, mutualInfo_prod]

/-- Finite-horizon block mutual information $\mathsf{I}(X_0^{n-1}; Y_0^{n-1})$ in `ℝ`. -/
noncomputable def finiteBlockMIReal (X : ℤ → Ω → α) (Y : ℤ → Ω → β) (P : Measure Ω) (n : ℕ) : ℝ :=
  (mutualInfoRV (processPastWindow X (n : ℤ) n) (processPastWindow Y (n : ℤ) n) P).toReal
theorem finiteBlockMIReal_def (X : ℤ → Ω → α) (Y : ℤ → Ω → β) (P : Measure Ω) (n : ℕ) :
    finiteBlockMIReal X Y P n =
      (mutualInfoRV (processPastWindow X (n : ℤ) n) (processPastWindow Y (n : ℤ) n) P).toReal :=
  rfl
theorem finiteBlockMIReal_nonneg (X : ℤ → Ω → α) (Y : ℤ → Ω → β) (P : Measure Ω) (n : ℕ) :
    0 ≤ finiteBlockMIReal X Y P n := ENNReal.toReal_nonneg
@[simp, grind =] theorem finiteBlockMIReal_zero_measure (X : ℤ → Ω → α) (Y : ℤ → Ω → β) (n : ℕ) :
    finiteBlockMIReal X Y (0 : Measure Ω) n = 0 := by
  rw [finiteBlockMIReal_def, mutualInfoRV_def, Measure.map_zero, mutualInfo_zero,
    ENNReal.toReal_zero]
/-- Finite-horizon block mutual information vanishes at `n = 0` under any probability measure. -/
@[simp, grind =] theorem finiteBlockMIReal_zero (X : ℤ → Ω → α) (Y : ℤ → Ω → β) (P : Measure Ω)
    [IsProbabilityMeasure P] : finiteBlockMIReal X Y P 0 = 0 := by
  rw [finiteBlockMIReal_def, Nat.cast_zero, mutualInfoRV_processPastWindow_zero,
    ENNReal.toReal_zero]

/-- Finite-horizon feedforward capacity $\sup_{P \in \mathcal{A}} \frac{1}{n}\mathsf{I}(X^n;Y^n)$.
-/
noncomputable def feedforwardHorizonCapacity (X : ℤ → Ω → α) (Y : ℤ → Ω → β)
    (𝒜 : Set (Measure Ω)) (n : ℕ) : ℝ :=
  sSup ((fun P ↦ finiteBlockMIReal X Y P n / (n : ℝ)) '' 𝒜)
theorem feedforwardHorizonCapacity_def (X : ℤ → Ω → α) (Y : ℤ → Ω → β)
    (𝒜 : Set (Measure Ω)) (n : ℕ) : feedforwardHorizonCapacity X Y 𝒜 n =
      sSup ((fun P ↦ finiteBlockMIReal X Y P n / (n : ℝ)) '' 𝒜) := rfl
theorem feedforwardHorizonCapacity_nonneg (X : ℤ → Ω → α) (Y : ℤ → Ω → β)
    (𝒜 : Set (Measure Ω)) (n : ℕ) : 0 ≤ feedforwardHorizonCapacity X Y 𝒜 n := by
  rw [feedforwardHorizonCapacity_def]; refine Real.sSup_nonneg ?_
  rintro _ ⟨P, _, rfl⟩; exact div_nonneg (finiteBlockMIReal_nonneg X Y P n) (Nat.cast_nonneg n)
@[simp, grind =] theorem feedforwardHorizonCapacity_zero (X : ℤ → Ω → α) (Y : ℤ → Ω → β)
    (𝒜 : Set (Measure Ω)) : feedforwardHorizonCapacity X Y 𝒜 0 = 0 := by
  rw [feedforwardHorizonCapacity_def]; simp only [Nat.cast_zero, div_zero]
  rcases 𝒜.eq_empty_or_nonempty with rfl | hne <;>
    [simp; rw [Set.Nonempty.image_const hne 0, csSup_singleton]]
/-- Asymptotic feedforward channel capacity $C_{\mathrm{FF}}$. -/
noncomputable def feedforwardCapacity (X : ℤ → Ω → α) (Y : ℤ → Ω → β) (𝒜 : Set (Measure Ω)) : ℝ :=
  limUnder atTop (feedforwardHorizonCapacity X Y 𝒜)
theorem feedforwardCapacity_def (X : ℤ → Ω → α) (Y : ℤ → Ω → β) (𝒜 : Set (Measure Ω)) :
    feedforwardCapacity X Y 𝒜 = limUnder atTop (feedforwardHorizonCapacity X Y 𝒜) := rfl
/-- Monotonicity of `feedforwardHorizonCapacity` in the admissible law set `𝒜`. -/
theorem feedforwardHorizonCapacity_mono {X : ℤ → Ω → α} {Y : ℤ → Ω → β}
    {𝒜₁ 𝒜₂ : Set (Measure Ω)} {n : ℕ} (h𝒜 : 𝒜₁ ⊆ 𝒜₂)
    (hbdd : BddAbove ((fun P ↦ finiteBlockMIReal X Y P n / (n : ℝ)) '' 𝒜₂)) :
    feedforwardHorizonCapacity X Y 𝒜₁ n ≤ feedforwardHorizonCapacity X Y 𝒜₂ n := by
  rcases 𝒜₁.eq_empty_or_nonempty with rfl | hne
  · rw [feedforwardHorizonCapacity_def, Set.image_empty, Real.sSup_empty]
    exact feedforwardHorizonCapacity_nonneg X Y 𝒜₂ n
  · exact csSup_le_csSup hbdd (hne.image _) (Set.image_mono h𝒜)

section FeedbackCapacity
variable [StandardBorelSpace α] [StandardBorelSpace β]

/-- Finite-horizon feedback capacity
$\sup_{P \in \mathcal{A}} \frac{1}{n} \mathsf{I}(X^n \to Y^n)$. -/
noncomputable def feedbackHorizonCapacity (X : ℤ → Ω → α) (Y : ℤ → Ω → β)
    (𝒜 : Set (Measure Ω)) (n : ℕ) : ℝ :=
  sSup ((fun P ↦ directedInfoReal X Y P n / (n : ℝ)) '' 𝒜)
theorem feedbackHorizonCapacity_def (X : ℤ → Ω → α) (Y : ℤ → Ω → β)
    (𝒜 : Set (Measure Ω)) (n : ℕ) : feedbackHorizonCapacity X Y 𝒜 n =
      sSup ((fun P ↦ directedInfoReal X Y P n / (n : ℝ)) '' 𝒜) := rfl
theorem feedbackHorizonCapacity_nonneg (X : ℤ → Ω → α) (Y : ℤ → Ω → β)
    (𝒜 : Set (Measure Ω)) (n : ℕ) : 0 ≤ feedbackHorizonCapacity X Y 𝒜 n := by
  rw [feedbackHorizonCapacity_def]; refine Real.sSup_nonneg ?_
  rintro _ ⟨P, _, rfl⟩; exact div_nonneg (directedInfoReal_nonneg X Y P n) (Nat.cast_nonneg n)
@[simp, grind =] theorem feedbackHorizonCapacity_zero (X : ℤ → Ω → α) (Y : ℤ → Ω → β)
    (𝒜 : Set (Measure Ω)) : feedbackHorizonCapacity X Y 𝒜 0 = 0 := by
  rw [feedbackHorizonCapacity_def]; simp only [Nat.cast_zero, div_zero]
  rcases 𝒜.eq_empty_or_nonempty with rfl | hne <;>
    [simp; rw [Set.Nonempty.image_const hne 0, csSup_singleton]]
/-- Asymptotic feedback channel capacity $C_{\mathrm{FB}}$. -/
noncomputable def feedbackCapacity (X : ℤ → Ω → α) (Y : ℤ → Ω → β) (𝒜 : Set (Measure Ω)) : ℝ :=
  limUnder atTop (feedbackHorizonCapacity X Y 𝒜)
theorem feedbackCapacity_def (X : ℤ → Ω → α) (Y : ℤ → Ω → β) (𝒜 : Set (Measure Ω)) :
    feedbackCapacity X Y 𝒜 = limUnder atTop (feedbackHorizonCapacity X Y 𝒜) := rfl
/-- Monotonicity of `feedbackHorizonCapacity` in the admissible law set `𝒜`. -/
theorem feedbackHorizonCapacity_mono {X : ℤ → Ω → α} {Y : ℤ → Ω → β}
    {𝒜₁ 𝒜₂ : Set (Measure Ω)} {n : ℕ} (h𝒜 : 𝒜₁ ⊆ 𝒜₂)
    (hbdd : BddAbove ((fun P ↦ directedInfoReal X Y P n / (n : ℝ)) '' 𝒜₂)) :
    feedbackHorizonCapacity X Y 𝒜₁ n ≤ feedbackHorizonCapacity X Y 𝒜₂ n := by
  rcases 𝒜₁.eq_empty_or_nonempty with rfl | hne
  · rw [feedbackHorizonCapacity_def, Set.image_empty, Real.sSup_empty]
    exact feedbackHorizonCapacity_nonneg X Y 𝒜₂ n
  · exact csSup_le_csSup hbdd (hne.image _) (Set.image_mono h𝒜)

/-- Strict-past feedback directed information
$\sum_{m=0}^{n-1} \mathsf{I}_P(X_m; Y_0^{m-1} \mid X_0^{m-1})$ in `ℝ≥0∞`. -/
noncomputable def reverseDirectedInfo (X : ℤ → Ω → α) (Y : ℤ → Ω → β) (P : Measure Ω)
    (n : ℕ) : ℝ≥0∞ :=
  ∑ m ∈ Finset.range n,
    condMutualInfoRV (X (m : ℤ)) (processPastWindow Y (m : ℤ) m) (processPastWindow X (m : ℤ) m) P
theorem reverseDirectedInfo_def (X : ℤ → Ω → α) (Y : ℤ → Ω → β) (P : Measure Ω) (n : ℕ) :
    reverseDirectedInfo X Y P n = ∑ m ∈ Finset.range n,
      condMutualInfoRV (X (m : ℤ)) (processPastWindow Y (m : ℤ) m)
        (processPastWindow X (m : ℤ) m) P := rfl
@[simp, grind =] theorem reverseDirectedInfo_zero (X : ℤ → Ω → α) (Y : ℤ → Ω → β) (P : Measure Ω) :
    reverseDirectedInfo X Y P 0 = 0 := by simp [reverseDirectedInfo]
theorem reverseDirectedInfo_succ (X : ℤ → Ω → α) (Y : ℤ → Ω → β) (P : Measure Ω) (n : ℕ) :
    reverseDirectedInfo X Y P (n + 1) = reverseDirectedInfo X Y P n +
      condMutualInfoRV (X (n : ℤ)) (processPastWindow Y (n : ℤ) n)
        (processPastWindow X (n : ℤ) n) P := Finset.sum_range_succ _ n
@[simp, grind =] theorem reverseDirectedInfo_zero_measure (X : ℤ → Ω → α) (Y : ℤ → Ω → β)
    (n : ℕ) : reverseDirectedInfo X Y (0 : Measure Ω) n = 0 := by simp [reverseDirectedInfo]

/-- Causal non-feedback condition over horizon `n`: at every step `m < n`, encoder input `X_m` is
conditionally independent of past channel outputs `Y_0^{m-1}` given past inputs `X_0^{m-1}`. -/
def IsCausalNoFeedback (X : ℤ → Ω → α) (Y : ℤ → Ω → β) (P : Measure Ω) (n : ℕ) : Prop :=
  ∀ m < n,
    condMutualInfoRV (X (m : ℤ)) (processPastWindow Y (m : ℤ) m) (processPastWindow X (m : ℤ) m)
      P = 0
theorem isCausalNoFeedback_def (X : ℤ → Ω → α) (Y : ℤ → Ω → β) (P : Measure Ω) (n : ℕ) :
    IsCausalNoFeedback X Y P n ↔ ∀ m < n,
      condMutualInfoRV (X (m : ℤ)) (processPastWindow Y (m : ℤ) m)
        (processPastWindow X (m : ℤ) m) P = 0 := Iff.rfl
@[simp] theorem isCausalNoFeedback_zero (X : ℤ → Ω → α) (Y : ℤ → Ω → β) (P : Measure Ω) :
    IsCausalNoFeedback X Y P 0 := fun _ hm ↦ absurd hm (Nat.not_lt_zero _)
theorem IsCausalNoFeedback.reverseDirectedInfo_eq_zero {X : ℤ → Ω → α} {Y : ℤ → Ω → β}
    {P : Measure Ω} {n : ℕ} (h : IsCausalNoFeedback X Y P n) :
    reverseDirectedInfo X Y P n = 0 :=
  Finset.sum_eq_zero fun m hm ↦ h m (Finset.mem_range.mp hm)

private lemma nonempty_of_prob_opt {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ] : Nonempty E := by
  by_contra! h; simpa [univ_eq_empty_iff.mpr h] using (measure_univ (μ := μ))

private lemma kernelCMI_congr_opt {γ α₁ β₁ : Type*} [MeasurableSpace γ] [MeasurableSpace α₁]
    [MeasurableSpace β₁] [StandardBorelSpace α₁] [StandardBorelSpace β₁] [Nonempty (α₁ × β₁)]
    {ρ₁ ρ₂ : Measure (γ × (α₁ × β₁))} [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂] (h : ρ₁ = ρ₂) :
    kernelCondMutualInfo ρ₁.fst ρ₁.condKernel = kernelCondMutualInfo ρ₂.fst ρ₂.condKernel :=
  h ▸ rfl

/-- Symmetry of `condMutualInfoRV` in its first two arguments under any probability measure. -/
theorem condMutualInfoRV_comm {γ : Type*} [MeasurableSpace γ] {U : Ω → α} {V : Ω → β} {W : Ω → γ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hU : Measurable U) (hV : Measurable V)
    (hW : Measurable W) : condMutualInfoRV U V W P = condMutualInfoRV V U W P := by
  have _ : IsProbabilityMeasure (jointLawZXY U V W P) :=
    isProbabilityMeasure_jointLawZXY (P := P) hU.aemeasurable hV.aemeasurable hW.aemeasurable
  have _ : IsProbabilityMeasure (jointLawZXY V U W P) :=
    isProbabilityMeasure_jointLawZXY (P := P) hV.aemeasurable hU.aemeasurable hW.aemeasurable
  obtain ⟨ω₀⟩ := nonempty_of_prob_opt P
  have : Nonempty α := ⟨U ω₀⟩; have : Nonempty β := ⟨V ω₀⟩
  let μ := reassocZXY (jointLawZXY U V W P); let ν := reassocZXY (jointLawZXY V U W P)
  have hμ : μ.fst ⊗ₘ μ.condKernel = μ := μ.disintegrate μ.condKernel
  have _ : IsMarkovKernel (μ.condKernel.map Prod.swap) :=
    Kernel.IsMarkovKernel.map μ.condKernel measurable_swap
  have hν : ν = μ.fst ⊗ₘ (μ.condKernel.map Prod.swap) := by
    rw [Measure.compProd_map measurable_swap, hμ, show μ = _ from reassocZXY_jointLawZXY
        hU.aemeasurable hV.aemeasurable hW.aemeasurable,
      show ν = _ from reassocZXY_jointLawZXY hV.aemeasurable hU.aemeasurable hW.aemeasurable,
      Measure.map_map (measurable_id.prodMap measurable_swap) (hW.prodMk (hU.prodMk hV))]; rfl
  rw [condMutualInfoRV_def, condMutualInfoRV_def, condMutualInfoMeasure_eq_kernelCondMutualInfo,
    condMutualInfoMeasure_eq_kernelCondMutualInfo, kernelCMI_congr_opt hν, kernelCondMutualInfo_def,
    kernelCondMutualInfo_def, Measure.fst_compProd]
  exact (lintegral_congr_ae ((condKernel_compProd μ.fst (μ.condKernel.map Prod.swap)).mono
    fun z hz ↦ by
      rw [hz, Kernel.map_apply _ measurable_swap, mutualInfo_swap (μ.condKernel z)])).symm

/-- Chain rule for `mutualInfoRV` splitting a pair `(Z, U)` on the left. -/
theorem mutualInfoRV_prod_left {γ : Type*} [MeasurableSpace γ] {Z : Ω → γ} {U : Ω → α} {V : Ω → β}
    {P : Measure Ω} [IsProbabilityMeasure P] (hZ : Measurable Z) (hU : Measurable U)
    (hV : Measurable V) :
    mutualInfoRV (fun ω ↦ (Z ω, U ω)) V P = mutualInfoRV Z V P + condMutualInfoRV U V Z P := by
  have _ := isProbabilityMeasure_jointLawZXY (P := P)
    hU.aemeasurable hV.aemeasurable hZ.aemeasurable
  have hmap : (jointLawZXY U V Z P).map projZY = P.map (fun ω ↦ (Z ω, V ω)) := by
    rw [jointLawZXY_def, Measure.map_map measurable_projZY ((hZ.prodMk hU).prodMk hV)]; rfl
  have h := mutualInfo_eq_mutualInfo_map_projZY_add_condMutualInfoMeasure (jointLawZXY U V Z P)
  rwa [hmap, ← mutualInfoRV_def, ← condMutualInfoRV_def, jointLawZXY_def, ← mutualInfoRV_def] at h

private lemma mutualInfoRV_congr_left {α₁ α₂ β₁ : Type*} [MeasurableSpace α₁] [MeasurableSpace α₂]
    [MeasurableSpace β₁] {U : Ω → α₁} {V : Ω → β₁} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : Measurable U) (hV : Measurable V) (e : α₁ ≃ᵐ α₂) :
    mutualInfoRV (fun ω ↦ e (U ω)) V P = mutualInfoRV U V P := by
  have h1 : (⇑e ∘ U) = fun ω ↦ e (U ω) := rfl
  have hback : (⇑e.symm ∘ fun ω ↦ e (U ω)) = U := funext fun ω ↦ e.symm_apply_apply (U ω)
  refine le_antisymm ?_ ?_
  · have hm := mutualInfoRV_comp_le (P := P)
      hU.aemeasurable hV.aemeasurable e.measurable measurable_id
    rwa [h1, Function.id_comp] at hm
  · have hm := mutualInfoRV_comp_le (P := P)
      (e.measurable.comp hU).aemeasurable hV.aemeasurable e.symm.measurable measurable_id
    change mutualInfoRV (⇑e.symm ∘ fun ω ↦ e (U ω)) (id ∘ V) P ≤
      mutualInfoRV (fun ω ↦ e (U ω)) V P at hm
    rwa [hback, Function.id_comp] at hm

private def finSnocEquiv (E : Type*) [MeasurableSpace E] (m : ℕ) :
    (Fin (m + 1) → E) ≃ᵐ (Fin m → E) × E :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ E) (Fin.last m)).trans
    MeasurableEquiv.prodComm

/-- **Massey's conservation law**: finite-horizon block mutual information decomposes as the sum of
forward directed information `directedInfo` and strict-past feedback `reverseDirectedInfo`. -/
theorem mutualInfoRV_processPastWindow_eq_directedInfo_add_reverseDirectedInfo
    {X : ℤ → Ω → α} {Y : ℤ → Ω → β} {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    (hX : ∀ m < n, Measurable (X (m : ℤ))) (hY : ∀ m < n, Measurable (Y (m : ℤ))) :
    mutualInfoRV (processPastWindow X (n : ℤ) n) (processPastWindow Y (n : ℤ) n) P =
      directedInfo X Y P n + reverseDirectedInfo X Y P n := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hXm : ∀ k < m, Measurable (X (k : ℤ)) := fun k hk ↦ hX k (hk.trans (Nat.lt_succ_self m))
    have hYm : ∀ k < m, Measurable (Y (k : ℤ)) := fun k hk ↦ hY k (hk.trans (Nat.lt_succ_self m))
    have hmX_lt : Measurable (processPastWindow X (m : ℤ) m) := measurable_pi_iff.2 fun i ↦ by
      simp only [processPastWindow_apply, sub_self, zero_add]; exact hXm i.1 i.2
    have hmY_lt : Measurable (processPastWindow Y (m : ℤ) m) := measurable_pi_iff.2 fun i ↦ by
      simp only [processPastWindow_apply, sub_self, zero_add]; exact hYm i.1 i.2
    have hmX_le : Measurable (processPastWindow X ((m + 1 : ℕ) : ℤ) (m + 1)) :=
      measurable_pi_iff.2 fun i ↦ by
        simp only [processPastWindow_apply, sub_self, zero_add]; exact hX i.1 i.2
    have hmY_le : Measurable (processPastWindow Y ((m + 1 : ℕ) : ℤ) (m + 1)) :=
      measurable_pi_iff.2 fun i ↦ by
        simp only [processPastWindow_apply, sub_self, zero_add]; exact hY i.1 i.2
    have hblk : processPastWindow X ((m + 1 : ℕ) : ℤ) (m + 1) = processBlock X (m : ℤ) m := by
      funext ω i; simp only [processPastWindow_apply, processBlock_apply, sub_self, zero_add]
    have hsnocX : (fun ω ↦ finSnocEquiv α m (processPastWindow X ((m + 1 : ℕ) : ℤ) (m + 1) ω)) =
        fun ω ↦ (processPastWindow X (m : ℤ) m ω, X (m : ℤ) ω) := by
      funext ω; ext i <;>
        simp [finSnocEquiv, MeasurableEquiv.prodComm, Fin.init, processPastWindow_apply, sub_self]
    have hsnocY : (fun ω ↦ finSnocEquiv β m (processPastWindow Y ((m + 1 : ℕ) : ℤ) (m + 1) ω)) =
        fun ω ↦ (processPastWindow Y (m : ℤ) m ω, Y (m : ℤ) ω) := by
      funext ω; ext i <;>
        simp [finSnocEquiv, MeasurableEquiv.prodComm, Fin.init, processPastWindow_apply, sub_self]
    have hstepY : mutualInfoRV (processPastWindow X ((m + 1 : ℕ) : ℤ) (m + 1))
        (processPastWindow Y ((m + 1 : ℕ) : ℤ) (m + 1)) P =
        mutualInfoRV (processPastWindow X ((m + 1 : ℕ) : ℤ) (m + 1))
          (processPastWindow Y (m : ℤ) m) P + transferEntropyOrder X Y P m := by
      rw [mutualInfoRV_comm hmX_le.aemeasurable hmY_le.aemeasurable,
        ← mutualInfoRV_congr_left hmY_le hmX_le (finSnocEquiv β m), hsnocY,
        mutualInfoRV_prod_left hmY_lt (hY m (Nat.lt_succ_self m)) hmX_le,
        mutualInfoRV_comm hmY_lt.aemeasurable hmX_le.aemeasurable,
        condMutualInfoRV_comm (hY m (Nat.lt_succ_self m)) hmX_le hmY_lt, hblk]
      rfl
    have hstepX : mutualInfoRV (processPastWindow X ((m + 1 : ℕ) : ℤ) (m + 1))
        (processPastWindow Y (m : ℤ) m) P =
        mutualInfoRV (processPastWindow X (m : ℤ) m) (processPastWindow Y (m : ℤ) m) P +
          condMutualInfoRV (X (m : ℤ)) (processPastWindow Y (m : ℤ) m)
            (processPastWindow X (m : ℤ) m) P := by
      rw [← mutualInfoRV_congr_left hmX_le hmY_lt (finSnocEquiv α m), hsnocX,
        mutualInfoRV_prod_left hmX_lt (hX m (Nat.lt_succ_self m)) hmY_lt]
    rw [hstepY, hstepX, ih hXm hYm, directedInfo_succ, reverseDirectedInfo_succ]
    ac_rfl

/-- Directed information never exceeds block mutual information over any horizon `n`. -/
theorem directedInfo_le_mutualInfoRV {X : ℤ → Ω → α} {Y : ℤ → Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hX : ∀ m < n, Measurable (X (m : ℤ)))
    (hY : ∀ m < n, Measurable (Y (m : ℤ))) :
    directedInfo X Y P n ≤
      mutualInfoRV (processPastWindow X (n : ℤ) n) (processPastWindow Y (n : ℤ) n) P := by
  rw [mutualInfoRV_processPastWindow_eq_directedInfo_add_reverseDirectedInfo hX hY]
  exact le_self_add

/-- Under `IsCausalNoFeedback X Y P n`, `directedInfo` equals `mutualInfoRV` in `ℝ≥0∞`. -/
theorem IsCausalNoFeedback.directedInfo_eq_mutualInfoRV {X : ℤ → Ω → α} {Y : ℤ → Ω → β}
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hnofb : IsCausalNoFeedback X Y P n)
    (hX : ∀ m < n, Measurable (X (m : ℤ))) (hY : ∀ m < n, Measurable (Y (m : ℤ))) :
    directedInfo X Y P n =
      mutualInfoRV (processPastWindow X (n : ℤ) n) (processPastWindow Y (n : ℤ) n) P := by
  rw [mutualInfoRV_processPastWindow_eq_directedInfo_add_reverseDirectedInfo hX hY,
    hnofb.reverseDirectedInfo_eq_zero, add_zero]

/-- Under `IsCausalNoFeedback X Y P n` and finite block MI, `directedInfoReal` equals
`finiteBlockMIReal`. -/
theorem IsCausalNoFeedback.directedInfoReal_eq_finiteBlockMIReal {X : ℤ → Ω → α} {Y : ℤ → Ω → β}
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hnofb : IsCausalNoFeedback X Y P n)
    (hX : ∀ m < n, Measurable (X (m : ℤ))) (hY : ∀ m < n, Measurable (Y (m : ℤ)))
    (hfin : mutualInfoRV (processPastWindow X (n : ℤ) n) (processPastWindow Y (n : ℤ) n) P ≠ ⊤) :
    directedInfoReal X Y P n = finiteBlockMIReal X Y P n := by
  have hdi_eq := hnofb.directedInfo_eq_mutualInfoRV hX hY
  have hdi_fin : directedInfo X Y P n ≠ ⊤ := hdi_eq.symm ▸ hfin
  have hterm_fin : ∀ i ∈ Finset.range n, transferEntropyOrder X Y P i ≠ ⊤ := fun i hi ↦
    ne_top_of_le_ne_top hdi_fin (Finset.single_le_sum (fun _ _ ↦ zero_le) hi)
  rw [finiteBlockMIReal_def, ← hdi_eq, directedInfo_def, ENNReal.toReal_sum hterm_fin,
    directedInfoReal_def]; rfl

/-- Massey's finite-horizon capacity equivalence under `IsCausalNoFeedback` on `𝒜`. -/
theorem feedbackHorizonCapacity_eq_feedforwardHorizonCapacity_of_no_feedback
    {X : ℤ → Ω → α} {Y : ℤ → Ω → β} {𝒜 : Set (Measure Ω)} {n : ℕ}
    (hX : ∀ m < n, Measurable (X (m : ℤ))) (hY : ∀ m < n, Measurable (Y (m : ℤ)))
    (hprob : ∀ P ∈ 𝒜, IsProbabilityMeasure P)
    (hfin : ∀ P ∈ 𝒜,
      mutualInfoRV (processPastWindow X (n : ℤ) n) (processPastWindow Y (n : ℤ) n) P ≠ ⊤)
    (hnofb : ∀ P ∈ 𝒜, IsCausalNoFeedback X Y P n) :
    feedbackHorizonCapacity X Y 𝒜 n = feedforwardHorizonCapacity X Y 𝒜 n := by
  rw [feedbackHorizonCapacity_def, feedforwardHorizonCapacity_def]; congr 1; ext r
  constructor <;> (rintro ⟨P, hP, rfl⟩; have := hprob P hP; exact ⟨P, hP, by
    dsimp only; rw [(hnofb P hP).directedInfoReal_eq_finiteBlockMIReal hX hY (hfin P hP)]⟩)

/-- Asymptotic Massey capacity equivalence under `IsCausalNoFeedback` across all horizons `n : ℕ`.
-/
theorem feedbackCapacity_eq_feedforwardCapacity_of_no_feedback
    {X : ℤ → Ω → α} {Y : ℤ → Ω → β} {𝒜 : Set (Measure Ω)}
    (hX : ∀ m : ℕ, Measurable (X (m : ℤ))) (hY : ∀ m : ℕ, Measurable (Y (m : ℤ)))
    (hprob : ∀ P ∈ 𝒜, IsProbabilityMeasure P)
    (hfin : ∀ (n : ℕ), ∀ P ∈ 𝒜,
      mutualInfoRV (processPastWindow X (n : ℤ) n) (processPastWindow Y (n : ℤ) n) P ≠ ⊤)
    (hnofb : ∀ (n : ℕ), ∀ P ∈ 𝒜, IsCausalNoFeedback X Y P n) :
    feedbackCapacity X Y 𝒜 = feedforwardCapacity X Y 𝒜 := by
  have hfun : feedbackHorizonCapacity X Y 𝒜 = feedforwardHorizonCapacity X Y 𝒜 :=
    funext fun n ↦ feedbackHorizonCapacity_eq_feedforwardHorizonCapacity_of_no_feedback
      (fun m _ ↦ hX m) (fun m _ ↦ hY m) hprob (hfin n) (hnofb n)
  rw [feedbackCapacity_def, feedforwardCapacity_def, hfun]

/-- Feedforward horizon capacity never exceeds feedback horizon capacity when `𝒜_ff ⊆ 𝒜_fb` and
every `P ∈ 𝒜_ff` satisfies `IsCausalNoFeedback`. -/
theorem feedforwardHorizonCapacity_le_feedbackHorizonCapacity
    {X : ℤ → Ω → α} {Y : ℤ → Ω → β} {𝒜_ff 𝒜_fb : Set (Measure Ω)} {n : ℕ} (hsub : 𝒜_ff ⊆ 𝒜_fb)
    (hX : ∀ m < n, Measurable (X (m : ℤ))) (hY : ∀ m < n, Measurable (Y (m : ℤ)))
    (hprob : ∀ P ∈ 𝒜_ff, IsProbabilityMeasure P)
    (hfin : ∀ P ∈ 𝒜_ff,
      mutualInfoRV (processPastWindow X (n : ℤ) n) (processPastWindow Y (n : ℤ) n) P ≠ ⊤)
    (hnofb : ∀ P ∈ 𝒜_ff, IsCausalNoFeedback X Y P n)
    (hbdd : BddAbove ((fun P ↦ directedInfoReal X Y P n / (n : ℝ)) '' 𝒜_fb)) :
    feedforwardHorizonCapacity X Y 𝒜_ff n ≤ feedbackHorizonCapacity X Y 𝒜_fb n := by
  rw [← feedbackHorizonCapacity_eq_feedforwardHorizonCapacity_of_no_feedback
    hX hY hprob hfin hnofb]
  exact feedbackHorizonCapacity_mono hsub hbdd

end FeedbackCapacity
end ChannelCapacity

/-! ### Section IV & Appendix D, Lemma 3: Optimal Transfer Entropy Reduction -/

section OptimalTE

/-- Reorder `(x^l, (y^{l-1}, y_l))` in `α × (γ × β)` to `((y^{l-1}, x^l), y_l)` in `(γ × α) × β`.
-/
def reorderBlockJoint {α β γ : Type*} (p : α × (γ × β)) : (γ × α) × β := ((p.2.1, p.1), p.2.2)
theorem reorderBlockJoint_def {α β γ : Type*} (p : α × (γ × β)) :
    reorderBlockJoint p = ((p.2.1, p.1), p.2.2) := rfl
@[simp, grind =] theorem reorderBlockJoint_mk {α β γ : Type*} (a : α) (z : γ) (b : β) :
    reorderBlockJoint (a, (z, b)) = ((z, a), b) := rfl

/-- Project `((x_{-n}^{-1}, x^l), (y^{l-1}, y_l))` in `(δ × α) × (γ × β)` to `((y^{l-1}, x^l), y_l)`
in `(γ × α) × β`. -/
def reorderExtBlockJoint {δ α β γ : Type*} (p : (δ × α) × (γ × β)) : (γ × α) × β :=
  ((p.2.1, p.1.2), p.2.2)
theorem reorderExtBlockJoint_def {δ α β γ : Type*} (p : (δ × α) × (γ × β)) :
    reorderExtBlockJoint p = ((p.2.1, p.1.2), p.2.2) := rfl
@[simp, grind =] theorem reorderExtBlockJoint_mk {δ α β γ : Type*} (d : δ) (a : α) (z : γ) (b : β) :
    reorderExtBlockJoint ((d, a), (z, b)) = ((z, a), b) := rfl

section MeasurableOptimalTE
variable {α β γ δ : Type*}
  [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]

@[fun_prop] theorem measurable_reorderBlockJoint :
    Measurable (reorderBlockJoint (α := α) (β := β) (γ := γ)) :=
  ((measurable_fst.comp measurable_snd).prodMk measurable_fst).prodMk
    (measurable_snd.comp measurable_snd)
@[fun_prop] theorem measurable_reorderExtBlockJoint :
    Measurable (reorderExtBlockJoint (δ := δ) (α := α) (β := β) (γ := γ)) :=
  ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_fst)).prodMk
    (measurable_snd.comp measurable_snd)

/-- Memory-$l$ causal block channel kernel on `δ × α` pulled back from `κBlock : Kernel α (γ × β)`
along `Prod.snd`, encoding $P_{Y_0^l \mid X_{-n}^l} = P_{Y_0^l \mid X_0^l}$. -/
noncomputable def extendedBlockChannelKernel (κBlock : Kernel α (γ × β)) :
    Kernel (δ × α) (γ × β) :=
  κBlock.comap Prod.snd measurable_snd
theorem extendedBlockChannelKernel_def (κBlock : Kernel α (γ × β)) :
    extendedBlockChannelKernel (δ := δ) κBlock = κBlock.comap Prod.snd measurable_snd := rfl
@[simp, grind =] theorem extendedBlockChannelKernel_apply (κBlock : Kernel α (γ × β))
    (da : δ × α) : extendedBlockChannelKernel κBlock da = κBlock da.2 :=
  Kernel.comap_apply _ _ _
instance instIsSFiniteKernelExtendedBlockChannelKernel (κBlock : Kernel α (γ × β))
    [IsSFiniteKernel κBlock] : IsSFiniteKernel (extendedBlockChannelKernel (δ := δ) κBlock) := by
  rw [extendedBlockChannelKernel_def]; infer_instance

/-- Joint law of `((Y^{l-1}, X^l), Y_l)` on `(γ × α) × β` induced by a single-block input law
`μX : Measure α` and causal block channel `κBlock : Kernel α (γ × β)`. -/
noncomputable def singleBlockJointLaw (κBlock : Kernel α (γ × β)) (μX : Measure α) :
    Measure ((γ × α) × β) :=
  (μX ⊗ₘ κBlock).map reorderBlockJoint
theorem singleBlockJointLaw_def (κBlock : Kernel α (γ × β)) (μX : Measure α) :
    singleBlockJointLaw κBlock μX = (μX ⊗ₘ κBlock).map reorderBlockJoint := rfl

/-- Joint law of `((Y^{l-1}, X^l), Y_l)` on `(γ × α) × β` induced by an extended-past input law
`μExt : Measure (δ × α)` and `extendedBlockChannelKernel κBlock`. -/
noncomputable def extendedPastJointLaw (κBlock : Kernel α (γ × β)) (μExt : Measure (δ × α)) :
    Measure ((γ × α) × β) :=
  (μExt ⊗ₘ extendedBlockChannelKernel κBlock).map reorderExtBlockJoint
theorem extendedPastJointLaw_def (κBlock : Kernel α (γ × β)) (μExt : Measure (δ × α)) :
    extendedPastJointLaw κBlock μExt =
      (μExt ⊗ₘ extendedBlockChannelKernel κBlock).map reorderExtBlockJoint := rfl

/-- Marginalizing `extendedPastJointLaw` over the earlier input block `δ` yields
`singleBlockJointLaw κBlock μExt.snd`, allowing $P_{Y^{l-1}}$ to vary causally with `μExt.snd`. -/
theorem extendedPastJointLaw_eq_singleBlockJointLaw_snd (κBlock : Kernel α (γ × β))
    [IsSFiniteKernel κBlock] (μExt : Measure (δ × α)) [SFinite μExt] :
    extendedPastJointLaw κBlock μExt = singleBlockJointLaw κBlock μExt.snd := by
  have hcomp : (μExt ⊗ₘ extendedBlockChannelKernel κBlock).map (Prod.map Prod.snd id) =
      μExt.snd ⊗ₘ κBlock := by
    ext s hs
    have hmπ : Measurable (Prod.map (Prod.snd : δ × α → α) (id : γ × β → γ × β)) :=
      measurable_snd.prodMap measurable_id
    rw [Measure.map_apply hmπ hs, Measure.compProd_apply (hmπ hs), Measure.compProd_apply hs,
      Measure.snd, lintegral_map (Kernel.measurable_kernel_prodMk_left hs) measurable_snd]
    exact lintegral_congr fun da ↦ by rw [extendedBlockChannelKernel_apply]; rfl
  have hreord : reorderExtBlockJoint (δ := δ) (α := α) (β := β) (γ := γ) =
      reorderBlockJoint ∘ Prod.map Prod.snd id := rfl
  rw [extendedPastJointLaw_def, singleBlockJointLaw_def, hreord, ← hcomp,
    Measure.map_map measurable_reorderBlockJoint (measurable_snd.prodMap measurable_id)]

section StandardBorelOptimalTE
variable [StandardBorelSpace α] [StandardBorelSpace β]

/-- Order-$l$ channel transfer entropy $\mathsf{I}(X^l; Y_l \mid Y^{l-1})$ induced by input block
law `μX : Measure α` and causal block channel `κBlock : Kernel α (γ × β)`. -/
noncomputable def channelBlockTE (κBlock : Kernel α (γ × β)) (μX : Measure α) : ℝ :=
  condMutualInfoMeasureReal (singleBlockJointLaw κBlock μX)
theorem channelBlockTE_def (κBlock : Kernel α (γ × β)) (μX : Measure α) :
    channelBlockTE κBlock μX = condMutualInfoMeasureReal (singleBlockJointLaw κBlock μX) := rfl
theorem channelBlockTE_nonneg (κBlock : Kernel α (γ × β)) (μX : Measure α) :
    0 ≤ channelBlockTE κBlock μX := condMutualInfoMeasureReal_nonneg _
@[simp, grind =] theorem channelBlockTE_zero_measure (κBlock : Kernel α (γ × β)) :
    channelBlockTE κBlock (0 : Measure α) = 0 := by simp [channelBlockTE, singleBlockJointLaw]

/-- Order-$l$ transfer entropy induced by an extended input law `μExt : Measure (δ × α)`. -/
noncomputable def extendedPastBlockTE (κBlock : Kernel α (γ × β)) (μExt : Measure (δ × α)) : ℝ :=
  condMutualInfoMeasureReal (extendedPastJointLaw κBlock μExt)
theorem extendedPastBlockTE_def (κBlock : Kernel α (γ × β)) (μExt : Measure (δ × α)) :
    extendedPastBlockTE κBlock μExt =
      condMutualInfoMeasureReal (extendedPastJointLaw κBlock μExt) := rfl
theorem extendedPastBlockTE_nonneg (κBlock : Kernel α (γ × β)) (μExt : Measure (δ × α)) :
    0 ≤ extendedPastBlockTE κBlock μExt := condMutualInfoMeasureReal_nonneg _

/-- `extendedPastBlockTE` depends on `μExt` only through its current-block marginal `μExt.snd`. -/
theorem extendedPastBlockTE_eq_channelBlockTE_snd (κBlock : Kernel α (γ × β))
    [IsSFiniteKernel κBlock] (μExt : Measure (δ × α)) [SFinite μExt] :
    extendedPastBlockTE κBlock μExt = channelBlockTE κBlock μExt.snd := by
  rw [extendedPastBlockTE_def, channelBlockTE_def,
    extendedPastJointLaw_eq_singleBlockJointLaw_snd κBlock μExt]

/-- Factorized reduction for $P_{X_{-n}^{-1}} \otimes P_{X^l \mid X_{-n}^{-1}}$ (`μPast ⊗ₘ κCurr`).
-/
theorem extendedPastBlockTE_compProd_eq_channelBlockTE_snd (κBlock : Kernel α (γ × β))
    [IsSFiniteKernel κBlock] (μPast : Measure δ) (κCurr : Kernel δ α) :
    extendedPastBlockTE κBlock (μPast ⊗ₘ κCurr) = channelBlockTE κBlock (μPast ⊗ₘ κCurr).snd :=
  extendedPastBlockTE_eq_channelBlockTE_snd κBlock (μPast ⊗ₘ κCurr)

/-- Finite-horizon optimal transfer entropy $\sup_{P_{X_{-n}^l}} \mathsf{TE}(l)$ over extended input
probability measures whose current-block marginal `μExt.snd` lies in `𝒜`. -/
noncomputable def horizonOptimalTE (α₀ : Type*) [MeasurableSpace α₀]
    (κBlock : Kernel α (γ × β)) (𝒜 : Set (Measure α)) (n : ℕ) : ℝ :=
  sSup {r | ∃ μExt : Measure ((Fin n → α₀) × α),
    IsProbabilityMeasure μExt ∧ μExt.snd ∈ 𝒜 ∧ r = extendedPastBlockTE κBlock μExt}
theorem horizonOptimalTE_def (α₀ : Type*) [MeasurableSpace α₀]
    (κBlock : Kernel α (γ × β)) (𝒜 : Set (Measure α)) (n : ℕ) :
    horizonOptimalTE α₀ κBlock 𝒜 n = sSup {r | ∃ μExt : Measure ((Fin n → α₀) × α),
      IsProbabilityMeasure μExt ∧ μExt.snd ∈ 𝒜 ∧ r = extendedPastBlockTE κBlock μExt} := rfl
theorem horizonOptimalTE_nonneg (α₀ : Type*) [MeasurableSpace α₀]
    (κBlock : Kernel α (γ × β)) (𝒜 : Set (Measure α)) (n : ℕ) :
    0 ≤ horizonOptimalTE α₀ κBlock 𝒜 n := by
  rw [horizonOptimalTE_def]; refine Real.sSup_nonneg ?_
  rintro _ ⟨μExt, _, _, rfl⟩; exact extendedPastBlockTE_nonneg κBlock μExt

/-- Single-block optimal transfer entropy $\sup_{P_{X^l} \in \mathcal{A}}
\mathsf{I}(X^l; Y_l \mid Y^{l-1})$. -/
noncomputable def singleBlockOptimalTE (κBlock : Kernel α (γ × β)) (𝒜 : Set (Measure α)) : ℝ :=
  sSup ((channelBlockTE κBlock) '' {μX ∈ 𝒜 | IsProbabilityMeasure μX})
theorem singleBlockOptimalTE_def (κBlock : Kernel α (γ × β)) (𝒜 : Set (Measure α)) :
    singleBlockOptimalTE κBlock 𝒜 =
      sSup ((channelBlockTE κBlock) '' {μX ∈ 𝒜 | IsProbabilityMeasure μX}) := rfl
theorem singleBlockOptimalTE_nonneg (κBlock : Kernel α (γ × β)) (𝒜 : Set (Measure α)) :
    0 ≤ singleBlockOptimalTE κBlock 𝒜 := by
  rw [singleBlockOptimalTE_def]; refine Real.sSup_nonneg ?_
  rintro _ ⟨μX, _, rfl⟩; exact channelBlockTE_nonneg κBlock μX

/-- Asymptotic optimal transfer entropy
$\mathsf{TE}^\star(l) := \lim_{n \to \infty} \sup_{P_{X_{-n}^l}} \mathsf{TE}(l)$. -/
noncomputable def optimalTransferEntropy (α₀ : Type*) [MeasurableSpace α₀]
    (κBlock : Kernel α (γ × β)) (𝒜 : Set (Measure α)) : ℝ :=
  limUnder atTop (horizonOptimalTE α₀ κBlock 𝒜)
theorem optimalTransferEntropy_def (α₀ : Type*) [MeasurableSpace α₀]
    (κBlock : Kernel α (γ × β)) (𝒜 : Set (Measure α)) :
    optimalTransferEntropy α₀ κBlock 𝒜 = limUnder atTop (horizonOptimalTE α₀ κBlock 𝒜) := rfl

/-- Finite-horizon reduction: for every $n \in \mathbb{N}$, `horizonOptimalTE` equals
`singleBlockOptimalTE`. -/
theorem horizonOptimalTE_eq_singleBlockOptimalTE (α₀ : Type*) [MeasurableSpace α₀] [Nonempty α₀]
    (κBlock : Kernel α (γ × β)) [IsSFiniteKernel κBlock] (𝒜 : Set (Measure α)) (n : ℕ) :
    horizonOptimalTE α₀ κBlock 𝒜 n = singleBlockOptimalTE κBlock 𝒜 := by
  rw [horizonOptimalTE_def, singleBlockOptimalTE_def]; congr 1; ext r; constructor
  · rintro ⟨μExt, hprob, h𝒜, rfl⟩
    have hprob_snd : IsProbabilityMeasure μExt.snd :=
      (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 hprob
    exact ⟨μExt.snd, ⟨h𝒜, hprob_snd⟩, (extendedPastBlockTE_eq_channelBlockTE_snd κBlock μExt).symm⟩
  · rintro ⟨μX, ⟨h𝒜, hprob⟩, rfl⟩
    let d₀ : Fin n → α₀ := Classical.arbitrary _
    let μExt : Measure ((Fin n → α₀) × α) := (Measure.dirac d₀).prod μX
    have hsnd : μExt.snd = μX := Measure.snd_prod
    refine ⟨μExt, inferInstance, hsnd ▸ h𝒜, ?_⟩
    rw [extendedPastBlockTE_eq_channelBlockTE_snd κBlock μExt, hsnd]

/-- Limit convergence of `horizonOptimalTE` to `singleBlockOptimalTE`. -/
theorem tendsto_optimalTransferEntropy_horizon (α₀ : Type*) [MeasurableSpace α₀] [Nonempty α₀]
    (κBlock : Kernel α (γ × β)) [IsSFiniteKernel κBlock] (𝒜 : Set (Measure α)) :
    Tendsto (horizonOptimalTE α₀ κBlock 𝒜) atTop (𝓝 (singleBlockOptimalTE κBlock 𝒜)) := by
  have hconst : horizonOptimalTE α₀ κBlock 𝒜 = fun _ ↦ singleBlockOptimalTE κBlock 𝒜 :=
    funext fun n ↦ horizonOptimalTE_eq_singleBlockOptimalTE α₀ κBlock 𝒜 n
  rw [hconst]; exact tendsto_const_nhds

/-- Optimal transfer entropy equality:
$\mathsf{TE}^\star(l) = \sup_{P_{X^l} \in \mathcal{A}} \mathsf{I}(X^l; Y_l \mid Y^{l-1})$. -/
theorem optimalTransferEntropy_eq_singleBlockOptimalTE
    (α₀ : Type*) [MeasurableSpace α₀] [Nonempty α₀] (κBlock : Kernel α (γ × β))
    [IsSFiniteKernel κBlock] (𝒜 : Set (Measure α)) :
    optimalTransferEntropy α₀ κBlock 𝒜 = singleBlockOptimalTE κBlock 𝒜 := by
  rw [optimalTransferEntropy_def]
  exact (tendsto_optimalTransferEntropy_horizon α₀ κBlock 𝒜).limUnder_eq

/-- Unconstrained specialization (`𝒜 = Set.univ`) over all input block probability measures `μX`.
-/
theorem optimalTransferEntropy_univ_eq_iSup_probMeasure
    (α₀ : Type*) [MeasurableSpace α₀] [Nonempty α₀] (κBlock : Kernel α (γ × β))
    [IsSFiniteKernel κBlock] :
    optimalTransferEntropy α₀ κBlock Set.univ =
      sSup {r | ∃ μX : Measure α, IsProbabilityMeasure μX ∧ r = channelBlockTE κBlock μX} := by
  rw [optimalTransferEntropy_eq_singleBlockOptimalTE, singleBlockOptimalTE_def]
  congr 1; ext r; constructor
  · rintro ⟨μX, ⟨_, hP⟩, rfl⟩; exact ⟨μX, hP, rfl⟩
  · rintro ⟨μX, hP, rfl⟩; exact ⟨μX, ⟨Set.mem_univ _, hP⟩, rfl⟩

end StandardBorelOptimalTE
end MeasurableOptimalTE
end OptimalTE

/-! ### Section IV: Causal NDG Zero-Padded Tokens and Autoregressive Rollout -/

section NDGRollout

section Tokens
variable {l d d_y : ℕ}

/-- Zero-padded NDG history token $[X_t, 0]^\top : \mathrm{Fin}\,d \oplus \mathrm{Fin}\,d \to
\mathbb{R}$. -/
def ndgHistoryToken (x : Fin d → ℝ) : Fin d ⊕ Fin d → ℝ := Sum.elim x (0 : Fin d → ℝ)
theorem ndgHistoryToken_def (x : Fin d → ℝ) :
    ndgHistoryToken x = Sum.elim x (0 : Fin d → ℝ) := rfl
@[simp, grind =] theorem ndgHistoryToken_inl (x : Fin d → ℝ) (i : Fin d) :
    ndgHistoryToken x (Sum.inl i) = x i := rfl
@[simp, grind =] theorem ndgHistoryToken_inr (x : Fin d → ℝ) (i : Fin d) :
    ndgHistoryToken x (Sum.inr i) = 0 := rfl

/-- Zero-padded NDG present token $[0, U_t]^\top : \mathrm{Fin}\,d \oplus \mathrm{Fin}\,d \to
\mathbb{R}$. -/
def ndgPresentToken (u : Fin d → ℝ) : Fin d ⊕ Fin d → ℝ := Sum.elim (0 : Fin d → ℝ) u
theorem ndgPresentToken_def (u : Fin d → ℝ) :
    ndgPresentToken u = Sum.elim (0 : Fin d → ℝ) u := rfl
@[simp, grind =] theorem ndgPresentToken_inl (u : Fin d → ℝ) (i : Fin d) :
    ndgPresentToken u (Sum.inl i) = 0 := rfl
@[simp, grind =] theorem ndgPresentToken_inr (u : Fin d → ℝ) (i : Fin d) :
    ndgPresentToken u (Sum.inr i) = u i := rfl

/-- Zero-padded NDG input token sequence of length $l + 1$ with history tokens at `j.castSucc`
and `ndgPresentToken u` at `Fin.last l`. -/
def ndgInputSequence (x : Fin l → Fin d → ℝ) (u : Fin d → ℝ) (t : Fin (l + 1)) :
    Fin d ⊕ Fin d → ℝ :=
  Fin.lastCases (ndgPresentToken u) (fun j ↦ ndgHistoryToken (x j)) t
theorem ndgInputSequence_def (x : Fin l → Fin d → ℝ) (u : Fin d → ℝ) (t : Fin (l + 1)) :
    ndgInputSequence x u t =
      Fin.lastCases (ndgPresentToken u) (fun j ↦ ndgHistoryToken (x j)) t := rfl
@[simp, grind =] theorem ndgInputSequence_castSucc (x : Fin l → Fin d → ℝ) (u : Fin d → ℝ)
    (j : Fin l) :
    ndgInputSequence x u j.castSucc = ndgHistoryToken (x j) := Fin.lastCases_castSucc j
@[simp, grind =] theorem ndgInputSequence_last (x : Fin l → Fin d → ℝ) (u : Fin d → ℝ) :
    ndgInputSequence x u (Fin.last l) = ndgPresentToken u := Fin.lastCases_last

/-- Feedback-augmented zero-padded NDG history token $[(X_t, Y_t), 0]^\top$. -/
def ndgFeedbackHistoryToken (x : Fin d → ℝ) (y : Fin d_y → ℝ) : (Fin d ⊕ Fin d_y) ⊕ Fin d → ℝ :=
  Sum.elim (Sum.elim x y) (0 : Fin d → ℝ)
theorem ndgFeedbackHistoryToken_def (x : Fin d → ℝ) (y : Fin d_y → ℝ) :
    ndgFeedbackHistoryToken x y = Sum.elim (Sum.elim x y) (0 : Fin d → ℝ) := rfl
@[simp, grind =] theorem ndgFeedbackHistoryToken_inl_inl (x : Fin d → ℝ) (y : Fin d_y → ℝ)
    (i : Fin d) : ndgFeedbackHistoryToken x y (Sum.inl (Sum.inl i)) = x i := rfl
@[simp, grind =] theorem ndgFeedbackHistoryToken_inl_inr (x : Fin d → ℝ) (y : Fin d_y → ℝ)
    (j : Fin d_y) : ndgFeedbackHistoryToken x y (Sum.inl (Sum.inr j)) = y j := rfl
@[simp, grind =] theorem ndgFeedbackHistoryToken_inr (x : Fin d → ℝ) (y : Fin d_y → ℝ)
    (i : Fin d) : ndgFeedbackHistoryToken x y (Sum.inr i) = 0 := rfl

/-- Feedback-augmented zero-padded NDG present token $[(0, 0), U_t]^\top$. -/
def ndgFeedbackPresentToken (u : Fin d → ℝ) : (Fin d ⊕ Fin d_y) ⊕ Fin d → ℝ :=
  Sum.elim (0 : Fin d ⊕ Fin d_y → ℝ) u
theorem ndgFeedbackPresentToken_def (u : Fin d → ℝ) :
    ndgFeedbackPresentToken (d_y := d_y) u = Sum.elim (0 : Fin d ⊕ Fin d_y → ℝ) u := rfl
@[simp, grind =] theorem ndgFeedbackPresentToken_inl (u : Fin d → ℝ) (s : Fin d ⊕ Fin d_y) :
    ndgFeedbackPresentToken u (Sum.inl s) = 0 := rfl
@[simp, grind =] theorem ndgFeedbackPresentToken_inr (u : Fin d → ℝ) (i : Fin d) :
    ndgFeedbackPresentToken (d_y := d_y) u (Sum.inr i) = u i := rfl

/-- Feedback-augmented NDG input token sequence of length $l + 1$. -/
def ndgFeedbackInputSequence (x : Fin l → Fin d → ℝ) (y : Fin l → Fin d_y → ℝ)
    (u : Fin d → ℝ) (t : Fin (l + 1)) : (Fin d ⊕ Fin d_y) ⊕ Fin d → ℝ :=
  Fin.lastCases (ndgFeedbackPresentToken u) (fun j ↦ ndgFeedbackHistoryToken (x j) (y j)) t
theorem ndgFeedbackInputSequence_def (x : Fin l → Fin d → ℝ) (y : Fin l → Fin d_y → ℝ)
    (u : Fin d → ℝ) (t : Fin (l + 1)) : ndgFeedbackInputSequence x y u t =
      Fin.lastCases (ndgFeedbackPresentToken u) (fun j ↦ ndgFeedbackHistoryToken (x j) (y j)) t :=
  rfl
@[simp, grind =] theorem ndgFeedbackInputSequence_castSucc (x : Fin l → Fin d → ℝ)
    (y : Fin l → Fin d_y → ℝ) (u : Fin d → ℝ) (j : Fin l) :
    ndgFeedbackInputSequence x y u j.castSucc = ndgFeedbackHistoryToken (x j) (y j) :=
  Fin.lastCases_castSucc j
@[simp, grind =] theorem ndgFeedbackInputSequence_last (x : Fin l → Fin d → ℝ)
    (y : Fin l → Fin d_y → ℝ) (u : Fin d → ℝ) :
    ndgFeedbackInputSequence x y u (Fin.last l) = ndgFeedbackPresentToken u := Fin.lastCases_last

/-- Re-indexed NDG input matrix of shape `Fin (d + d) → Fin (l + 1) → ℝ` via `finSumFinEquiv`. -/
def ndgInputMatrix (x : Fin l → Fin d → ℝ) (u : Fin d → ℝ) : Fin (d + d) → Fin (l + 1) → ℝ :=
  fun i t ↦ ndgInputSequence x u t (finSumFinEquiv.symm i)
theorem ndgInputMatrix_def (x : Fin l → Fin d → ℝ) (u : Fin d → ℝ) (i : Fin (d + d))
    (t : Fin (l + 1)) : ndgInputMatrix x u i t = ndgInputSequence x u t (finSumFinEquiv.symm i) :=
  rfl
@[simp, grind =] theorem ndgInputMatrix_castSucc (x : Fin l → Fin d → ℝ) (u : Fin d → ℝ)
    (i : Fin (d + d)) (j : Fin l) :
    ndgInputMatrix x u i j.castSucc = ndgHistoryToken (x j) (finSumFinEquiv.symm i) := by
  rw [ndgInputMatrix_def, ndgInputSequence_castSucc]
@[simp, grind =] theorem ndgInputMatrix_last (x : Fin l → Fin d → ℝ) (u : Fin d → ℝ)
    (i : Fin (d + d)) :
    ndgInputMatrix x u i (Fin.last l) = ndgPresentToken u (finSumFinEquiv.symm i) := by
  rw [ndgInputMatrix_def, ndgInputSequence_last]

/-- Re-indexed feedback-augmented NDG input matrix of shape
`Fin ((d + d_y) + d) → Fin (l + 1) → ℝ`. -/
def ndgFeedbackInputMatrix (x : Fin l → Fin d → ℝ) (y : Fin l → Fin d_y → ℝ) (u : Fin d → ℝ) :
    Fin ((d + d_y) + d) → Fin (l + 1) → ℝ :=
  fun i t ↦ ndgFeedbackInputSequence x y u t
    (((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin d))).trans finSumFinEquiv).symm i)
theorem ndgFeedbackInputMatrix_def (x : Fin l → Fin d → ℝ) (y : Fin l → Fin d_y → ℝ)
    (u : Fin d → ℝ) (i : Fin ((d + d_y) + d)) (t : Fin (l + 1)) :
    ndgFeedbackInputMatrix x y u i t = ndgFeedbackInputSequence x y u t
      (((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin d))).trans finSumFinEquiv).symm i) := rfl

/-- Slide a fixed-length history window `w : Fin l → Fin d → ℝ` forward by one step, appending
`x : Fin d → ℝ` at the right end. -/
def shiftHistoryWindow (w : Fin l → Fin d → ℝ) (x : Fin d → ℝ) : Fin l → Fin d → ℝ :=
  fun i ↦ if h : i.1 + 1 < l then w ⟨i.1 + 1, h⟩ else x
theorem shiftHistoryWindow_def (w : Fin l → Fin d → ℝ) (x : Fin d → ℝ) (i : Fin l) :
    shiftHistoryWindow w x i = if h : i.1 + 1 < l then w ⟨i.1 + 1, h⟩ else x := rfl

private lemma continuous_ndgInputMatrix_comp {α : Type*} [TopologicalSpace α]
    {f : α → Fin l → Fin d → ℝ} {g : α → Fin d → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun a ↦ ndgInputMatrix (f a) (g a) := by
  refine continuous_pi fun i ↦ continuous_pi fun t ↦ Fin.lastCases ?_ ?_ t
  · simp only [ndgInputMatrix_last]
    rcases finSumFinEquiv.symm i with k | k
    · exact continuous_const
    · exact (continuous_apply k).comp hg
  · intro j; simp only [ndgInputMatrix_castSucc]
    rcases finSumFinEquiv.symm i with k | k
    · exact (continuous_apply k).comp ((continuous_apply j).comp hf)
    · exact continuous_const

private lemma continuous_shiftHistoryWindow_comp {α : Type*} [TopologicalSpace α]
    {f : α → Fin l → Fin d → ℝ} {g : α → Fin d → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun a ↦ shiftHistoryWindow (f a) (g a) := by
  refine continuous_pi fun i ↦ ?_; simp only [shiftHistoryWindow_def]
  split_ifs with h
  · exact (continuous_apply (⟨i.1 + 1, h⟩ : Fin l)).comp hf
  · exact hg

end Tokens

section Rollout
variable {l d d_e h d_m d_r : ℕ} (p : TransformerBlock (d + d) d (l + 1) d_e h d_m d_r)

/-- Single-step causal NDG sample generator mapping history `x` and noise `u` to `Fin d → ℝ`. -/
noncomputable def ndgAutoregressiveStep (x : Fin l → Fin d → ℝ) (u : Fin d → ℝ) : Fin d → ℝ :=
  fun o ↦ p.causalEval (ndgInputMatrix x u) o (Fin.last l)
theorem ndgAutoregressiveStep_def (x : Fin l → Fin d → ℝ) (u : Fin d → ℝ) (o : Fin d) :
    ndgAutoregressiveStep p x u o = p.causalEval (ndgInputMatrix x u) o (Fin.last l) := rfl

/-- Single-step feedback-enabled causal NDG sample generator mapping histories `(x, y)` and noise
`u` to `Fin d → ℝ`. -/
noncomputable def ndgFeedbackAutoregressiveStep {d_y : ℕ}
    (pf : TransformerBlock ((d + d_y) + d) d (l + 1) d_e h d_m d_r)
    (x : Fin l → Fin d → ℝ) (y : Fin l → Fin d_y → ℝ) (u : Fin d → ℝ) : Fin d → ℝ :=
  fun o ↦ pf.causalEval (ndgFeedbackInputMatrix x y u) o (Fin.last l)
theorem ndgFeedbackAutoregressiveStep_def {d_y : ℕ}
    (pf : TransformerBlock ((d + d_y) + d) d (l + 1) d_e h d_m d_r)
    (x : Fin l → Fin d → ℝ) (y : Fin l → Fin d_y → ℝ) (u : Fin d → ℝ) (o : Fin d) :
    ndgFeedbackAutoregressiveStep pf x y u o =
      pf.causalEval (ndgFeedbackInputMatrix x y u) o (Fin.last l) := rfl

/-- Causal invariance of `ndgFeedbackAutoregressiveStep` in past `(x, y)` and present `u`. -/
theorem ndgFeedbackAutoregressiveStep_eq_of_prefix_eq {d_y : ℕ}
    (pf : TransformerBlock ((d + d_y) + d) d (l + 1) d_e h d_m d_r)
    {x₁ x₂ : Fin l → Fin d → ℝ} {y₁ y₂ : Fin l → Fin d_y → ℝ} {u₁ u₂ : Fin d → ℝ}
    (hx : ∀ j : Fin l, x₁ j = x₂ j) (hy : ∀ j : Fin l, y₁ j = y₂ j) (hu : u₁ = u₂) :
    ndgFeedbackAutoregressiveStep pf x₁ y₁ u₁ = ndgFeedbackAutoregressiveStep pf x₂ y₂ u₂ := by
  ext o
  refine isCausalSeqMap_causalEval pf _ _ (Fin.last l) (fun i t _ ↦ ?_) o
  refine Fin.lastCases ?_ ?_ t
  · simp only [ndgFeedbackInputMatrix_def, ndgFeedbackInputSequence_last, hu]
  · intro j; simp only [ndgFeedbackInputMatrix_def, ndgFeedbackInputSequence_castSucc, hx j, hy j]

/-- History window at step `t : ℕ` during autoregressive NDG rollout from `init`. -/
noncomputable def ndgRolloutWindow (init : Fin l → Fin d → ℝ) (u : ℕ → Fin d → ℝ) :
    ℕ → (Fin l → Fin d → ℝ)
  | 0 => init
  | t + 1 => shiftHistoryWindow (ndgRolloutWindow init u t)
      (ndgAutoregressiveStep p (ndgRolloutWindow init u t) (u t))
@[simp, grind =] theorem ndgRolloutWindow_zero (init : Fin l → Fin d → ℝ) (u : ℕ → Fin d → ℝ) :
    ndgRolloutWindow p init u 0 = init := rfl
@[simp, grind =] theorem ndgRolloutWindow_succ (init : Fin l → Fin d → ℝ) (u : ℕ → Fin d → ℝ)
    (t : ℕ) : ndgRolloutWindow p init u (t + 1) = shiftHistoryWindow (ndgRolloutWindow p init u t)
      (ndgAutoregressiveStep p (ndgRolloutWindow p init u t) (u t)) := rfl

/-- Generated sample $X_t^\phi$ at step `t : ℕ` of the autoregressive NDG rollout. -/
noncomputable def ndgAutoregressiveRollout (init : Fin l → Fin d → ℝ) (u : ℕ → Fin d → ℝ)
    (t : ℕ) : Fin d → ℝ :=
  ndgAutoregressiveStep p (ndgRolloutWindow p init u t) (u t)
theorem ndgAutoregressiveRollout_def (init : Fin l → Fin d → ℝ) (u : ℕ → Fin d → ℝ) (t : ℕ) :
    ndgAutoregressiveRollout p init u t =
      ndgAutoregressiveStep p (ndgRolloutWindow p init u t) (u t) := rfl

/-- Causal prefix invariance at any token position `t₀ : Fin (l + 1)` of the NDG transformer. -/
theorem ndgEval_eq_of_prefix_eq {x₁ x₂ : Fin l → Fin d → ℝ} {u₁ u₂ : Fin d → ℝ}
    {t₀ : Fin (l + 1)} (hx : ∀ j : Fin l, j.castSucc ≤ t₀ → x₁ j = x₂ j)
    (hu : t₀ = Fin.last l → u₁ = u₂) (o : Fin d) :
    p.causalEval (ndgInputMatrix x₁ u₁) o t₀ = p.causalEval (ndgInputMatrix x₂ u₂) o t₀ := by
  refine isCausalSeqMap_causalEval p (ndgInputMatrix x₁ u₁) (ndgInputMatrix x₂ u₂) t₀ ?_ o
  intro i t ht; revert ht; refine Fin.lastCases ?_ ?_ t
  · intro hlast; simp only [ndgInputMatrix_last, hu (le_antisymm (Fin.le_last t₀) hlast)]
  · intro j hj; simp only [ndgInputMatrix_castSucc, hx j hj]

/-- Single-step causal invariance of `ndgAutoregressiveStep p x u`. -/
theorem ndgAutoregressiveStep_eq_of_prefix_eq {x₁ x₂ : Fin l → Fin d → ℝ} {u₁ u₂ : Fin d → ℝ}
    (hx : ∀ j : Fin l, x₁ j = x₂ j) (hu : u₁ = u₂) :
    ndgAutoregressiveStep p x₁ u₁ = ndgAutoregressiveStep p x₂ u₂ := by
  ext o; exact ndgEval_eq_of_prefix_eq p (fun j _ ↦ hx j) (fun _ ↦ hu) o

/-- Autoregressive rollout prefix invariance when noise sequences agree on `[0, t]`. -/
theorem ndgAutoregressiveRollout_eq_of_prefix_eq (init : Fin l → Fin d → ℝ)
    {u₁ u₂ : ℕ → Fin d → ℝ} {t : ℕ} (hu : ∀ s : ℕ, s ≤ t → u₁ s = u₂ s) :
    ∀ s : ℕ, s ≤ t →
      ndgRolloutWindow p init u₁ s = ndgRolloutWindow p init u₂ s ∧
      ndgAutoregressiveRollout p init u₁ s = ndgAutoregressiveRollout p init u₂ s := by
  intro s hs; induction s with
  | zero =>
    refine ⟨rfl, ?_⟩
    rw [ndgAutoregressiveRollout_def, ndgAutoregressiveRollout_def, ndgRolloutWindow_zero]
    exact ndgAutoregressiveStep_eq_of_prefix_eq p (fun _ ↦ rfl) (hu 0 hs)
  | succ k ih =>
    have hk : k ≤ t := (Nat.le_succ k).trans hs
    have hwin : ndgRolloutWindow p init u₁ (k + 1) = ndgRolloutWindow p init u₂ (k + 1) := by
      rw [ndgRolloutWindow_succ, ndgRolloutWindow_succ, (ih hk).1,
        ndgAutoregressiveStep_eq_of_prefix_eq p (fun _ ↦ rfl) (hu k hk)]
    refine ⟨hwin, ?_⟩
    rw [ndgAutoregressiveRollout_def, ndgAutoregressiveRollout_def, hwin]
    exact ndgAutoregressiveStep_eq_of_prefix_eq p (fun _ ↦ rfl) (hu (k + 1) hs)

private lemma continuous_ndgAutoregressiveStep_comp {α : Type*} [TopologicalSpace α]
    {f : α → Fin l → Fin d → ℝ} {g : α → Fin d → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun a ↦ ndgAutoregressiveStep p (f a) (g a) :=
  continuous_pi fun o ↦ (continuous_apply (Fin.last l)).comp
    ((continuous_apply o).comp (p.continuous_causalEval.comp
      (continuous_ndgInputMatrix_comp hf hg)))

/-- Joint continuity of `(x, u) ↦ ndgAutoregressiveStep p x u`. -/
theorem continuous_ndgAutoregressiveStep :
    Continuous fun xu : (Fin l → Fin d → ℝ) × (Fin d → ℝ) ↦ ndgAutoregressiveStep p xu.1 xu.2 :=
  continuous_ndgAutoregressiveStep_comp p continuous_fst continuous_snd
/-- Measurability of `(x, u) ↦ ndgAutoregressiveStep p x u`. -/
theorem measurable_ndgAutoregressiveStep :
    Measurable fun xu : (Fin l → Fin d → ℝ) × (Fin d → ℝ) ↦ ndgAutoregressiveStep p xu.1 xu.2 :=
  (continuous_ndgAutoregressiveStep p).measurable
/-- Continuity of `u ↦ ndgRolloutWindow p init u t` at every step `t : ℕ`. -/
theorem continuous_ndgRolloutWindow (init : Fin l → Fin d → ℝ) (t : ℕ) :
    Continuous fun u : ℕ → Fin d → ℝ ↦ ndgRolloutWindow p init u t := by
  induction t with
  | zero => simp only [ndgRolloutWindow_zero]; exact continuous_const
  | succ k ih =>
    simp only [ndgRolloutWindow_succ]
    exact continuous_shiftHistoryWindow_comp ih
      (continuous_ndgAutoregressiveStep_comp p ih (continuous_apply k))
/-- Continuity of `u ↦ ndgAutoregressiveRollout p init u t` at every step `t : ℕ`. -/
theorem continuous_ndgAutoregressiveRollout (init : Fin l → Fin d → ℝ) (t : ℕ) :
    Continuous fun u : ℕ → Fin d → ℝ ↦ ndgAutoregressiveRollout p init u t :=
  continuous_ndgAutoregressiveStep_comp p (continuous_ndgRolloutWindow p init t)
    (continuous_apply t)
/-- Measurability of `u ↦ ndgAutoregressiveRollout p init u t` at every step `t : ℕ`. -/
theorem measurable_ndgAutoregressiveRollout (init : Fin l → Fin d → ℝ) (t : ℕ) :
    Measurable fun u : ℕ → Fin d → ℝ ↦ ndgAutoregressiveRollout p init u t :=
  (continuous_ndgAutoregressiveRollout p init t).measurable

/-- Length-$(l + 1)$ input block $(X_0^\phi, \ldots, X_l^\phi)$ generated from finite noise draws
`u : Fin (l + 1) → Fin d → ℝ`. -/
noncomputable def ndgGeneratedBlock (init : Fin l → Fin d → ℝ)
    (u : Fin (l + 1) → Fin d → ℝ) : Fin (l + 1) → Fin d → ℝ :=
  fun k ↦ ndgAutoregressiveRollout p init (fun s ↦ if hs : s < l + 1 then u ⟨s, hs⟩ else 0) k.1
theorem ndgGeneratedBlock_def (init : Fin l → Fin d → ℝ) (u : Fin (l + 1) → Fin d → ℝ) :
    ndgGeneratedBlock p init u = fun k ↦ ndgAutoregressiveRollout p init
      (fun s ↦ if hs : s < l + 1 then u ⟨s, hs⟩ else 0) k.1 := rfl
@[simp, grind =] theorem ndgGeneratedBlock_apply (init : Fin l → Fin d → ℝ)
    (u : Fin (l + 1) → Fin d → ℝ) (k : Fin (l + 1)) : ndgGeneratedBlock p init u k =
      ndgAutoregressiveRollout p init (fun s ↦ if hs : s < l + 1 then u ⟨s, hs⟩ else 0) k.1 := rfl
/-- Measurability of `ndgGeneratedBlock p init`. -/
theorem measurable_ndgGeneratedBlock (init : Fin l → Fin d → ℝ) :
    Measurable (ndgGeneratedBlock p init) := by
  let pad (u : Fin (l + 1) → Fin d → ℝ) (s : ℕ) : Fin d → ℝ :=
    if hs : s < l + 1 then u ⟨s, hs⟩ else 0
  have hpad : Measurable pad := measurable_pi_iff.2 fun s ↦ by
    dsimp only [pad]
    split_ifs with hs
    · exact measurable_pi_apply (⟨s, hs⟩ : Fin (l + 1))
    · exact measurable_const
  refine measurable_pi_iff.2 fun k ↦ ?_
  have heq : (fun u ↦ ndgGeneratedBlock p init u k) =
      (fun v ↦ ndgAutoregressiveRollout p init v k.1) ∘ pad := by
    ext u o; simp only [Function.comp_apply, ndgGeneratedBlock_apply, pad]
  rw [heq]
  exact (measurable_ndgAutoregressiveRollout p init k.1).comp hpad

/-- Input block distribution on `Fin (l + 1) → Fin d → ℝ` induced by pushing an i.i.d. product
noise measure `Measure.pi (fun _ ↦ P_U)` forward through `ndgGeneratedBlock p init`. -/
noncomputable def ndgInducedBlockLaw (init : Fin l → Fin d → ℝ) (P_U : Measure (Fin d → ℝ)) :
    Measure (Fin (l + 1) → Fin d → ℝ) :=
  (Measure.pi fun _ : Fin (l + 1) ↦ P_U).map (ndgGeneratedBlock p init)
theorem ndgInducedBlockLaw_def (init : Fin l → Fin d → ℝ) (P_U : Measure (Fin d → ℝ)) :
    ndgInducedBlockLaw p init P_U =
      (Measure.pi fun _ : Fin (l + 1) ↦ P_U).map (ndgGeneratedBlock p init) := rfl
/-- Pushing any probability noise distribution `P_U` (in particular any Lebesgue-absolutely-
continuous law `P_U ≪ volume`) forward yields a well-defined input block probability measure. -/
theorem isProbabilityMeasure_ndgInducedBlockLaw (init : Fin l → Fin d → ℝ)
    (P_U : Measure (Fin d → ℝ)) [IsProbabilityMeasure P_U] :
    IsProbabilityMeasure (ndgInducedBlockLaw p init P_U) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_ndgGeneratedBlock p init).aemeasurable).2
    inferInstance
/-- Any admissible causal NDG block distribution `ndgInducedBlockLaw p init P_U ∈ 𝒜` lower-bounds
`optimalTransferEntropy` when the single-block objective is bounded above on `𝒜`. -/
theorem channelBlockTE_ndgInducedBlockLaw_le_optimalTransferEntropy {γ β : Type*}
    [MeasurableSpace γ] [MeasurableSpace β] [StandardBorelSpace β] (init : Fin l → Fin d → ℝ)
    (P_U : Measure (Fin d → ℝ)) [IsProbabilityMeasure P_U]
    (κBlock : Kernel (Fin (l + 1) → Fin d → ℝ) (γ × β)) [IsSFiniteKernel κBlock]
    {𝒜 : Set (Measure (Fin (l + 1) → Fin d → ℝ))} (hmem : ndgInducedBlockLaw p init P_U ∈ 𝒜)
    (hbdd : BddAbove (channelBlockTE κBlock '' {μX ∈ 𝒜 | IsProbabilityMeasure μX})) :
    channelBlockTE κBlock (ndgInducedBlockLaw p init P_U) ≤
      optimalTransferEntropy (Fin d → ℝ) κBlock 𝒜 := by
  rw [optimalTransferEntropy_eq_singleBlockOptimalTE, singleBlockOptimalTE_def]
  exact le_csSup hbdd ⟨ndgInducedBlockLaw p init P_U,
    ⟨hmem, isProbabilityMeasure_ndgInducedBlockLaw p init P_U⟩, rfl⟩

end Rollout
end NDGRollout

/-! ### Section V-D: TREET Conditional Density Recovery -/

section DensityRecovery
variable {γ β : Type*}

/-- Unnormalized conditional density weight $\exp(g(c, y)) \tilde{p}(y)$ recovered from a TREET
Donsker–Varadhan potential `g : γ × β → ℝ` and reference density `refDensity : β → ℝ`. -/
noncomputable def treetConditionalDensity (refDensity : β → ℝ) (g : γ × β → ℝ)
    (ctx : γ) (y : β) : ℝ :=
  Real.exp (g (ctx, y)) * refDensity y
theorem treetConditionalDensity_def (refDensity : β → ℝ) (g : γ × β → ℝ) (ctx : γ) (y : β) :
    treetConditionalDensity refDensity g ctx y = Real.exp (g (ctx, y)) * refDensity y := rfl
theorem treetConditionalDensity_nonneg {refDensity : β → ℝ} (g : γ × β → ℝ) (ctx : γ) {y : β}
    (hy : 0 ≤ refDensity y) : 0 ≤ treetConditionalDensity refDensity g ctx y :=
  mul_nonneg (Real.exp_pos _).le hy
/-- Exact recovery of a positive conditional density `pCond` from `log (pCond / refDensity y)`. -/
theorem treetConditionalDensity_log_ratio {refDensity : β → ℝ} {g : γ × β → ℝ}
    {ctx : γ} {y : β} {pCond : ℝ} (hp : 0 < pCond) (href : 0 < refDensity y)
    (hg : g (ctx, y) = Real.log (pCond / refDensity y)) :
    treetConditionalDensity refDensity g ctx y = pCond := by
  rw [treetConditionalDensity_def, hg, Real.exp_log (div_pos hp href), div_mul_cancel₀ _ href.ne']
/-- Additive shift `c` on the log-density ratio scales `treetConditionalDensity` by `exp c`. -/
theorem treetConditionalDensity_log_ratio_add_const {refDensity : β → ℝ}
    {g : γ × β → ℝ} {ctx : γ} {y : β} {pCond c : ℝ} (hp : 0 < pCond) (href : 0 < refDensity y)
    (hg : g (ctx, y) = Real.log (pCond / refDensity y) + c) :
    treetConditionalDensity refDensity g ctx y = Real.exp c * pCond := by
  rw [treetConditionalDensity_def, hg, Real.exp_add, Real.exp_log (div_pos hp href)]
  field_simp [href.ne']

/-- Grid-normalized TREET conditional density over a finite evaluation grid `s : Finset β`. -/
noncomputable def normalizedTreetDensity (refDensity : β → ℝ) (g : γ × β → ℝ)
    (s : Finset β) (ctx : γ) (y : β) : ℝ :=
  treetConditionalDensity refDensity g ctx y /
    ∑ y' ∈ s, treetConditionalDensity refDensity g ctx y'
theorem normalizedTreetDensity_def (refDensity : β → ℝ) (g : γ × β → ℝ)
    (s : Finset β) (ctx : γ) (y : β) : normalizedTreetDensity refDensity g s ctx y =
      treetConditionalDensity refDensity g ctx y /
        ∑ y' ∈ s, treetConditionalDensity refDensity g ctx y' := rfl
/-- Nonnegativity of `normalizedTreetDensity` when `refDensity` is nonnegative on `s` and at `y`.
-/
theorem normalizedTreetDensity_nonneg {refDensity : β → ℝ} (g : γ × β → ℝ)
    {s : Finset β} (ctx : γ) {y : β} (hy : 0 ≤ refDensity y) (hs : ∀ y' ∈ s, 0 ≤ refDensity y') :
    0 ≤ normalizedTreetDensity refDensity g s ctx y :=
  div_nonneg (treetConditionalDensity_nonneg g ctx hy)
    (Finset.sum_nonneg fun y' hy' ↦ treetConditionalDensity_nonneg g ctx (hs y' hy'))
/-- When the grid normalization denominator is strictly positive, `normalizedTreetDensity` sums to
`1` across `s`. -/
theorem sum_normalizedTreetDensity_eq_one {refDensity : β → ℝ} {g : γ × β → ℝ}
    {s : Finset β} {ctx : γ} (hpos : 0 < ∑ y' ∈ s, treetConditionalDensity refDensity g ctx y') :
    ∑ y ∈ s, normalizedTreetDensity refDensity g s ctx y = 1 := by
  simp_rw [normalizedTreetDensity_def, ← Finset.sum_div]; exact div_self hpos.ne'
/-- Shifting `g` by any context-dependent constant `c : γ → ℝ` cancels identically in
`normalizedTreetDensity`. -/
theorem normalizedTreetDensity_add_const (refDensity : β → ℝ) (g : γ × β → ℝ)
    (c : γ → ℝ) (s : Finset β) (ctx : γ) (y : β) :
    normalizedTreetDensity refDensity (fun p ↦ g p + c p.1) s ctx y =
      normalizedTreetDensity refDensity g s ctx y := by
  rw [normalizedTreetDensity_def, normalizedTreetDensity_def]
  have hterm : ∀ y' : β, treetConditionalDensity refDensity (fun p ↦ g p + c p.1) ctx y' =
      Real.exp (c ctx) * treetConditionalDensity refDensity g ctx y' := fun y' ↦ by
    rw [treetConditionalDensity_def, treetConditionalDensity_def, Real.exp_add]
    dsimp only; ring
  simp_rw [hterm, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ (Real.exp_pos (c ctx)).ne'

end DensityRecovery

end Papers.arxiv_2402_06919
