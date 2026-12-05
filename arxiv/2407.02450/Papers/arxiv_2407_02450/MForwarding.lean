module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amanda Merkley, Alice Y. Nam, Y. Kate Hong,
   Pulkit Grover, "Message-Relevant Dimension Reduction of Neural Populations", arXiv:2407.02450
   (v1), https://arxiv.org/abs/2407.02450v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.MultivariateGaussian
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Probability.Independence.Conditional

import Mathlib.Tactic.Linarith

/-!
# $M$-Forwarding, Data Processing, and Pathway Inference

Formalization of Section 3 (`\section{$M$-Forwarding}\label{sec:relay}`, Definition 1
`\label{def:m_comm}`) and the low-dimensional pathway inference principles of Section 4.3
(`\subsection{Inferring low-dimensional dependencies}\label{sec:infer_m_comm}`) from Merkley,
Nam, Hong, and Grover (`arXiv:2407.02450v1`).

## Main declarations

- `Papers.arxiv_2407_02450.MForwards`, `Papers.arxiv_2407_02450.mForwards_def`:
  $M$-forwarding predicate (`MForwards P M C₁ C₂`), stating that population/representation `C₁`
  $M$-forwards to `C₂` when the Markov chain $M - C_1 - C_2$ holds (`CondIndepFun` of `M` and `C₂`
  given `C₁`).
- `Papers.arxiv_2407_02450.GaussianMForwards`, `Papers.arxiv_2407_02450.gaussianMForwards_def`,
  `Papers.arxiv_2407_02450.gaussianMForwards_iff_schur_offdiag_zero`:
  Gaussian $M$-forwarding characterization $I(M; C_2 \mid C_1) = 0$ via
  `InformationTheory.gaussianCondMutualInfo` and Schur-complement cross-covariance vanishing.
- `Papers.arxiv_2407_02450.MForwards.symm`,
  `Papers.arxiv_2407_02450.MForwards.of_comp_measurable`,
  `Papers.arxiv_2407_02450.MForwards.mutualInfoRV_le`,
  `Papers.arxiv_2407_02450.mForwards_const_iff_indepFun`,
  `Papers.arxiv_2407_02450.not_mForwards_direct_pathway`:
  Markov symmetry, deterministic function forwarding (Footnote 2), data processing inequality
  $I_P(M; C_2) \le I_P(M; C_1)$, degenerate constant-conditioning reduction, and direct-pathway
  inference criterion (Section 4.3).

## Source correspondence

- Section 3: `MForwards`, `GaussianMForwards`,
  `gaussianMForwards_iff_schur_offdiag_zero`, `MForwards.symm`, `MForwards.of_comp_measurable`,
  `MForwards.mutualInfoRV_le`.
- Section 4.3: `mForwards_const_iff_indepFun`,
  `not_mForwards_direct_pathway`.

## Formalization Notes

None.
-/

@[expose] public section

open InformationTheory MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2407_02450

/-! ### 1. $M$-Forwarding Definition (Definition 1) -/

section Definition

variable {Ω α β₁ β₂ : Type*}
  {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
  [MeasurableSpace α] [MeasurableSpace β₁] [MeasurableSpace β₂]

/-- **Definition 1 ($M$-forwarding)**: under a finite measure `P` on `Ω`, a measurable
representation `C₁ : Ω → β₁` *$M$-forwards* to `C₂ : Ω → β₂` for message `M : Ω → α` if the
Markov chain $M - C_1 - C_2$ holds, i.e. `M` and `C₂` are conditionally independent given `C₁`. -/
def MForwards (P : Measure Ω) [IsFiniteMeasure P]
    (M : Ω → α) (C₁ : Ω → β₁) (C₂ : Ω → β₂) (hC₁ : Measurable C₁) : Prop :=
  CondIndepFun (MeasurableSpace.comap C₁ inferInstance) (Measurable.comap_le hC₁) M C₂ P

theorem mForwards_def (P : Measure Ω) [IsFiniteMeasure P]
    (M : Ω → α) (C₁ : Ω → β₁) (C₂ : Ω → β₂) (hC₁ : Measurable C₁) :
    MForwards P M C₁ C₂ hC₁ ↔
      CondIndepFun (MeasurableSpace.comap C₁ inferInstance) (Measurable.comap_le hC₁) M C₂ P :=
  Iff.rfl

/-- **Gaussian $M$-forwarding**: for a jointly Gaussian triple `(C₁, M, C₂)` with covariance
matrix `R : Matrix (ιC₁ ⊕ (ιM ⊕ ιC₂)) (ιC₁ ⊕ (ιM ⊕ ιC₂)) ℝ`, `C₁` $M$-forwards to `C₂` when
$I(M; C_2 \mid C_1) = 0$. -/
noncomputable def GaussianMForwards {ιC₁ ιM ιC₂ : Type*}
    [Fintype ιC₁] [DecidableEq ιC₁] [Fintype ιM] [DecidableEq ιM] [Fintype ιC₂] [DecidableEq ιC₂]
    (R : Matrix (ιC₁ ⊕ (ιM ⊕ ιC₂)) (ιC₁ ⊕ (ιM ⊕ ιC₂)) ℝ) : Prop :=
  gaussianCondMutualInfo R = 0

theorem gaussianMForwards_def {ιC₁ ιM ιC₂ : Type*}
    [Fintype ιC₁] [DecidableEq ιC₁] [Fintype ιM] [DecidableEq ιM] [Fintype ιC₂] [DecidableEq ιC₂]
    (R : Matrix (ιC₁ ⊕ (ιM ⊕ ιC₂)) (ιC₁ ⊕ (ιM ⊕ ιC₂)) ℝ) :
    GaussianMForwards R ↔ gaussianCondMutualInfo R = 0 := Iff.rfl

/-- For a positive-definite joint covariance matrix `R`, `GaussianMForwards R` holds if and only
if the off-diagonal cross-covariance block of the Schur complement given `C₁` vanishes. -/
theorem gaussianMForwards_iff_schur_offdiag_zero {ιC₁ ιM ιC₂ : Type*}
    [Fintype ιC₁] [DecidableEq ιC₁] [Fintype ιM] [DecidableEq ιM] [Fintype ιC₂] [DecidableEq ιC₂]
    {R : Matrix (ιC₁ ⊕ (ιM ⊕ ιC₂)) (ιC₁ ⊕ (ιM ⊕ ιC₂)) ℝ} (hR : R.PosDef) :
    GaussianMForwards R ↔
      (R.toBlocks₂₂ - R.toBlocks₂₁ * (covBlockY R)⁻¹ * R.toBlocks₁₂).toBlocks₁₂ = 0 :=
  gaussianCondMutualInfo_eq_zero_iff_schur_offdiag_zero hR

end Definition

/-! ### 2. Markov Symmetry, Deterministic Forwarding, and Data Processing -/

section Properties

variable {Ω α β₁ β₂ : Type*}
  {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
  [MeasurableSpace α] [MeasurableSpace β₁] [MeasurableSpace β₂]

/-- Markov chain symmetry: $M - C_1 - C_2$ holds if and only if $C_2 - C_1 - M$ holds. -/
theorem mForwards_symm_iff {P : Measure Ω} [IsFiniteMeasure P]
    {M : Ω → α} {C₁ : Ω → β₁} {C₂ : Ω → β₂} {hC₁ : Measurable C₁} :
    MForwards P M C₁ C₂ hC₁ ↔
      CondIndepFun (MeasurableSpace.comap C₁ inferInstance) (Measurable.comap_le hC₁) C₂ M P :=
  ⟨CondIndepFun.symm, CondIndepFun.symm⟩

/-- **Deterministic function forwarding** (Section 3, Footnote 2): if `C₂ = f ∘ C₁` is a
measurable deterministic function of `C₁`, then `C₁` trivially $M$-forwards to `C₂` for any
measurable `M`. -/
theorem MForwards.of_comp_measurable {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Ω → α} (hM : Measurable M) {C₁ : Ω → β₁} (hC₁ : Measurable C₁)
    {f : β₁ → β₂} (hf : Measurable f) :
    MForwards P M C₁ (f ∘ C₁) hC₁ := by
  let mC₁ : MeasurableSpace Ω := MeasurableSpace.comap C₁ inferInstance
  have hmC₁ : mC₁ ≤ mΩ := Measurable.comap_le hC₁
  rw [mForwards_def, condIndepFun_iff_condExp_inter_preimage_eq_mul hM (hf.comp hC₁)]
  intro s t hs ht
  have hmeas_t : MeasurableSet[mC₁] ((f ∘ C₁) ⁻¹' t) := ⟨f ⁻¹' t, hf ht, rfl⟩
  have hstrong_t : StronglyMeasurable[mC₁] (((f ∘ C₁) ⁻¹' t).indicator (fun _ ↦ (1 : ℝ))) :=
    (stronglyMeasurable_const (b := (1 : ℝ))).indicator hmeas_t
  have hcond_t : P[((f ∘ C₁) ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) | mC₁] =
      ((f ∘ C₁) ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) :=
    condExp_of_stronglyMeasurable hmC₁ hstrong_t
      ((integrableOn_const (hs := measure_ne_top P _)).integrable_indicator (hmC₁ _ hmeas_t))
  have hind_eq : (M ⁻¹' s ∩ (f ∘ C₁) ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) =
      ((f ∘ C₁) ⁻¹' t).indicator ((M ⁻¹' s).indicator (fun _ ↦ (1 : ℝ))) := by
    ext ω
    by_cases h1 : ω ∈ M ⁻¹' s <;> by_cases h2 : ω ∈ (f ∘ C₁) ⁻¹' t <;> simp [h1, h2]
  have hcond_st : P[(M ⁻¹' s ∩ (f ∘ C₁) ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) | mC₁] =ᵐ[P]
      ((f ∘ C₁) ⁻¹' t).indicator P[(M ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | mC₁] := by
    rw [hind_eq]
    exact condExp_indicator
      ((integrableOn_const (hs := measure_ne_top P _)).integrable_indicator (hM hs)) hmeas_t
  filter_upwards [hcond_st] with ω hstω
  change P[(M ⁻¹' s ∩ (f ∘ C₁) ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) | mC₁] ω =
    P[(M ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | mC₁] ω *
      P[((f ∘ C₁) ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) | mC₁] ω
  rw [hstω, hcond_t]
  by_cases hω : ω ∈ (f ∘ C₁) ⁻¹' t <;> simp [hω]

/-- **Bidirectional forwarding for measurable bijections** (Section 3, Footnote 2): for any
measurable equivalence `e : β₁ ≃ᵐ β₂`, both `C₁` $M$-forwards to `e ∘ C₁` and `e ∘ C₁`
$M$-forwards to `C₁`. -/
theorem mForwards_measurableEquiv_both {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Ω → α} (hM : Measurable M) {C₁ : Ω → β₁} (hC₁ : Measurable C₁) (e : β₁ ≃ᵐ β₂) :
    MForwards P M C₁ (e ∘ C₁) hC₁ ∧
      MForwards P M (e ∘ C₁) C₁ (e.measurable.comp hC₁) := by
  refine ⟨MForwards.of_comp_measurable hM hC₁ e.measurable, ?_⟩
  have hcomp : C₁ = e.symm ∘ (e ∘ C₁) := by
    ext ω
    simp
  have h := MForwards.of_comp_measurable (P := P) hM (e.measurable.comp hC₁) e.symm.measurable
  simpa only [← hcomp] using h

/-- **Data processing inequality under $M$-forwarding** (Section 3): if `C₁` $M$-forwards to `C₂`
(`M - C₁ - C₂`), then `C₁` retains at least as much mutual information about `M` as `C₂`, i.e.,
`mutualInfoRV M C₂ P ≤ mutualInfoRV M C₁ P`. -/
theorem MForwards.mutualInfoRV_le {P : Measure Ω} [IsProbabilityMeasure P]
    [Nonempty α] [StandardBorelSpace α]
    [Nonempty β₂] [StandardBorelSpace β₂]
    {M : Ω → α} (hM : Measurable M) {C₁ : Ω → β₁} (hC₁ : Measurable C₁)
    {C₂ : Ω → β₂} (hC₂ : Measurable C₂)
    (hfwd : MForwards P M C₁ C₂ hC₁) :
    mutualInfoRV M C₂ P ≤ mutualInfoRV M C₁ P := by
  let κ : ProbabilityTheory.Kernel β₁ β₂ := condDistrib C₂ C₁ P
  let κ' : ProbabilityTheory.Kernel (α × β₁) (α × β₂) := ProbabilityTheory.Kernel.id ∥ₖ κ
  have hcomp_joint : κ' ∘ₘ (P.map fun ω ↦ (M ω, C₁ ω)) = P.map fun ω ↦ (M ω, C₂ ω) := by
    have hcd := (condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight hC₂ hM hC₁).mp hfwd
    have h1 : (P.map fun ω ↦ (C₁ ω, M ω)) ⊗ₘ condDistrib C₂ (fun ω ↦ (C₁ ω, M ω)) P =
        P.map fun ω ↦ ((C₁ ω, M ω), C₂ ω) :=
      compProd_map_condDistrib (hC₁.prodMk hM).aemeasurable hC₂.aemeasurable
    have h2 : (P.map fun ω ↦ (C₁ ω, M ω)) ⊗ₘ condDistrib C₂ (fun ω ↦ (C₁ ω, M ω)) P =
        (P.map fun ω ↦ (C₁ ω, M ω)) ⊗ₘ (κ.prodMkRight α) := by
      refine Measure.ext fun u hu ↦ ?_
      rw [Measure.compProd_apply hu, Measure.compProd_apply hu]
      exact lintegral_congr_ae (hcd.mono fun p hp ↦ by dsimp only; rw [hp])
    have hswap_meas : Measurable (fun q : (β₁ × α) × β₂ ↦ (q.1.2, q.2)) :=
      measurable_fst.snd.prodMk measurable_snd
    have h3 : ((P.map fun ω ↦ (C₁ ω, M ω)) ⊗ₘ (κ.prodMkRight α)).map
        (fun q : (β₁ × α) × β₂ ↦ (q.1.2, q.2)) = P.map fun ω ↦ (M ω, C₂ ω) := by
      rw [← h2, h1, Measure.map_map hswap_meas ((hC₁.prodMk hM).prodMk hC₂)]
      rfl
    rw [← h3]
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.bind_apply hs (ProbabilityTheory.Kernel.aemeasurable _),
      Measure.map_apply hswap_meas hs,
      Measure.compProd_apply (hswap_meas hs),
      lintegral_map (ProbabilityTheory.Kernel.measurable_coe _ hs) (hM.prodMk hC₁),
      lintegral_map
        (ProbabilityTheory.Kernel.measurable_kernel_prodMk_left (hswap_meas hs))
        (hC₁.prodMk hM)]
    refine lintegral_congr fun ω ↦ ?_
    simp only [κ', ProbabilityTheory.Kernel.parallelComp_apply,
      ProbabilityTheory.Kernel.id_apply, ProbabilityTheory.Kernel.prodMkRight_apply]
    rw [Measure.dirac_prod, Measure.map_apply measurable_prodMk_left hs]
    rfl
  have hcomp_marg : κ ∘ₘ (P.map C₁) = P.map C₂ := by
    have h1 : ((P.map C₁) ⊗ₘ κ).map Prod.snd = κ ∘ₘ (P.map C₁) := by
      refine Measure.ext fun t ht ↦ ?_
      rw [Measure.map_apply measurable_snd ht,
        Measure.compProd_apply (measurable_snd ht),
        Measure.bind_apply ht (ProbabilityTheory.Kernel.aemeasurable _)]
      rfl
    rw [← h1, compProd_map_condDistrib hC₁.aemeasurable hC₂.aemeasurable,
      Measure.map_map measurable_snd (hC₁.prodMk hC₂)]
    rfl
  have hprod_eq :
      κ' ∘ₘ ((P.map fun ω ↦ (M ω, C₁ ω)).fst.prod (P.map fun ω ↦ (M ω, C₁ ω)).snd) =
        (P.map fun ω ↦ (M ω, C₂ ω)).fst.prod (P.map fun ω ↦ (M ω, C₂ ω)).snd := by
    have hfst1 : (P.map fun ω ↦ (M ω, C₁ ω)).fst = P.map M := by
      rw [Measure.fst, Measure.map_map measurable_fst (hM.prodMk hC₁)]
      rfl
    have hfst2 : (P.map fun ω ↦ (M ω, C₂ ω)).fst = P.map M := by
      rw [Measure.fst, Measure.map_map measurable_fst (hM.prodMk hC₂)]
      rfl
    have hsnd1 : (P.map fun ω ↦ (M ω, C₁ ω)).snd = P.map C₁ := by
      rw [Measure.snd, Measure.map_map measurable_snd (hM.prodMk hC₁)]
      rfl
    have hsnd2 : (P.map fun ω ↦ (M ω, C₂ ω)).snd = P.map C₂ := by
      rw [Measure.snd, Measure.map_map measurable_snd (hM.prodMk hC₂)]
      rfl
    rw [hfst1, hsnd1, hfst2, hsnd2, ← hcomp_marg]
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.bind_apply hs (ProbabilityTheory.Kernel.aemeasurable _),
      lintegral_prod (fun a ↦ (κ' a) s) (ProbabilityTheory.Kernel.measurable_coe _ hs).aemeasurable,
      Measure.prod_apply hs]
    refine lintegral_congr fun a ↦ ?_
    rw [Measure.bind_apply (measurable_prodMk_left hs) (ProbabilityTheory.Kernel.aemeasurable _)]
    refine lintegral_congr fun b₁ ↦ ?_
    simp only [κ', ProbabilityTheory.Kernel.parallelComp_apply,
      ProbabilityTheory.Kernel.id_apply]
    rw [Measure.dirac_prod, Measure.map_apply measurable_prodMk_left hs]
  rw [mutualInfoRV_def, mutualInfoRV_def, mutualInfo_def, mutualInfo_def,
    ← hprod_eq, ← hcomp_joint]
  exact InformationTheory.klDiv_comp_right_le _ _ κ'

end Properties

/-! ### 3. Low-Dimensional Pathway Inference (Section 4.3) -/

section PathwayInference

variable {Ω α β₁ β₂ : Type*}
  {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
  [MeasurableSpace α] [MeasurableSpace β₁] [MeasurableSpace β₂]

/-- **Degenerate constant-conditioning characterization**: conditioning on a constant random
variable `fun _ : Ω ↦ c` reduces $M$-forwarding (`MForwards P M (fun _ ↦ c) A`) to
unconditional independence `A ⟂ᵢ[P] M`. -/
theorem mForwards_const_iff_indepFun {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Ω → α} (hM : Measurable M) {A : Ω → β₁} (hA : Measurable A) (c : β₂) :
    MForwards P M (fun _ : Ω ↦ c) A measurable_const ↔ A ⟂ᵢ[P] M := by
  have hcomap : MeasurableSpace.comap (fun _ : Ω ↦ c) inferInstance = ⊥ := by
    ext u
    simp only [MeasurableSpace.measurableSet_comap, MeasurableSpace.measurableSet_bot_iff]
    constructor
    · rintro ⟨v, _, rfl⟩
      by_cases hc : c ∈ v
      · right; exact Set.preimage_const_of_mem hc
      · left; exact Set.preimage_const_of_notMem hc
    · rintro (rfl | rfl)
      · exact ⟨∅, MeasurableSet.empty, rfl⟩
      · exact ⟨Set.univ, MeasurableSet.univ, rfl⟩
  have hind_one : ∀ u : Set Ω, MeasurableSet u →
      (∫ x, u.indicator (fun _ ↦ (1 : ℝ)) x ∂P) = P.real u := fun u hu ↦ by
    rw [integral_indicator hu, setIntegral_const, smul_eq_mul, mul_one]
  rw [mForwards_def, condIndepFun_iff_condExp_inter_preimage_eq_mul hM hA,
    indepFun_iff_measure_inter_preimage_eq_mul]
  constructor
  · intro hcond s t hs ht
    have hae := hcond t s ht hs
    have hmul : P.real (A ⁻¹' s ∩ M ⁻¹' t) = P.real (A ⁻¹' s) * P.real (M ⁻¹' t) := by
      obtain ⟨ω, hω⟩ := hae.exists
      simp only [hcomap, condExp_bot, hind_one _ ((ht.preimage hM).inter (hs.preimage hA)),
        hind_one _ (ht.preimage hM), hind_one _ (hs.preimage hA)] at hω
      rw [Set.inter_comm] at hω
      linarith [mul_comm (P.real (M ⁻¹' t)) (P.real (A ⁻¹' s))]
    have hfin1 : P (A ⁻¹' s ∩ M ⁻¹' t) ≠ ⊤ := measure_ne_top P _
    have hfin2 : P (A ⁻¹' s) ≠ ⊤ := measure_ne_top P _
    have hfin3 : P (M ⁻¹' t) ≠ ⊤ := measure_ne_top P _
    rw [← ENNReal.ofReal_toReal hfin1, ← ENNReal.ofReal_toReal hfin2,
      ← ENNReal.ofReal_toReal hfin3, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
  · intro hind t s ht hs
    have hmeas : P (M ⁻¹' t ∩ A ⁻¹' s) = P (M ⁻¹' t) * P (A ⁻¹' s) := by
      rw [Set.inter_comm, hind s t hs ht, mul_comm]
    have hreal : P.real (M ⁻¹' t ∩ A ⁻¹' s) = P.real (M ⁻¹' t) * P.real (A ⁻¹' s) := by
      simpa [Measure.real, ENNReal.toReal_mul] using congrArg ENNReal.toReal hmeas
    filter_upwards with ω
    simp only [hcomap, condExp_bot, hind_one _ ((ht.preimage hM).inter (hs.preimage hA)),
      hind_one _ (ht.preimage hM), hind_one _ (hs.preimage hA), hreal]

/-- **Direct-pathway inference criterion** (Section 4.3): if `A` and `M` are dependent
(`¬ (A ⟂ᵢ[P] M)`) and remain conditionally dependent given `B` (`¬ MForwards P M B A hB`),
then `B` does not $M$-forward to `A` and `A` cannot be a measurable deterministic function
of `B`. -/
theorem not_mForwards_direct_pathway {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Ω → α} (hM : Measurable M) {A : Ω → β₁}
    {B : Ω → β₂} (hB : Measurable B)
    (hdep : ¬ (A ⟂ᵢ[P] M)) (hcond_dep : ¬ MForwards P M B A hB) :
    ¬ (A ⟂ᵢ[P] M) ∧ ¬ MForwards P M B A hB ∧
      ∀ f : β₂ → β₁, Measurable f → A ≠ f ∘ B := by
  refine ⟨hdep, hcond_dep, fun f hf hAf ↦ hcond_dep ?_⟩
  have hcomp := MForwards.of_comp_measurable (P := P) hM hB hf
  simpa only [← hAf] using hcomp

end PathwayInference

end Papers.arxiv_2407_02450
