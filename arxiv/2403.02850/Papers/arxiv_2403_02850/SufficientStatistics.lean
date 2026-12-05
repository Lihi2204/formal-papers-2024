module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gastón De Boni Rovella, Meryem Benammar,
   Tarik Benaddi, Hugo Meric, "Scalable Syndrome-based Neural Decoders for Bit-Interleaved Coded
   Modulations", arXiv:2403.02850 (v1), https://arxiv.org/abs/2403.02850. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Kernel.CondDistrib
public import Papers.arxiv_2403_02850.PSK8Analysis
public import Papers.arxiv_2403_02850.SyndromeDecoding

import Mathlib.Probability.ConditionalExpectation
import Mathlib.Tactic.Ring

/-!
# Sufficient Statistics for Syndrome-Based Decoding (Section III-C & Appendix B)

This module formalizes Section III-C (`\label{sec:SBND-BICM}`, Theorem 2
`\label{thm:sufficient_statistic}`, Eq. (15)), Section III-B Eqs. (12) & (14), and Appendix B
(`\label{app:proof_sufficient_statistics}`, Eqs. (35)–(37) and lines 397–400) of De Boni Rovella
et al. (`arXiv:2403.02850v1`) strictly inside `namespace Papers.«arxiv-2403.02850»`:

1. **Unconditional decomposition (`condDistrib_noise_given_L_eq_syndrome_pseudoInv`)**:
   Equivalence of conditioning on $\boldsymbol{L}$ vs.
   $(|\boldsymbol{L}|, \mathrm{H}\boldsymbol{L}^b, \mathrm{A}\boldsymbol{L}^b)$
   (Appendix B Eqs. (35)–(36)) via measurable left invertibility.
2. **Sufficiency from conditional independence (`sufficient_statistic_condDistrib_iff`,
   `sufficient_statistic_of_condIndepFun`, `indepFun_prod_condIndepFun`,
   `indepFun_add_of_uniform_indepFun`)**: Equivalence of Theorem 2 Eq. (15) with
   `ProbabilityTheory.CondIndepFun` and rigorous derivation from joint independence
   `IndepFun A (RS, W_u)` via `MeasureTheory.condExp_indep_eq`.
3. **Channel instantiations**: Unconditional proof of Theorem 2 Eq. (15) for every continuous
   output-symmetric memoryless LLR channel (`outputSymmetric_product_sufficient_statistic`),
   8-PSK Gray BICM under `awgnLLRKernel` (`psk8_sufficient_statistic`), and BPSK AWGN for both
   $\boldsymbol{W}_u^b$ (`bpsk_sufficient_statistic`, Eq. (14)) and $\boldsymbol{W}^b$
   (`bpsk_codeword_noise_sufficient_statistic`, Eq. (12)). (For the general Radon–Nikodym proof
   covering asymmetric constellations including 16-QAM, see `BICMSufficientStatistics`.)

## Main declarations

- `Papers.«arxiv-2403.02850».BinaryBlockCodeWithPseudoInv.llrDecompMap`,
  `Papers.«arxiv-2403.02850».BinaryBlockCodeWithPseudoInv.llrReconstructMap`
- `Papers.«arxiv-2403.02850».condDistrib_eq_condDistrib_comp_of_leftInverse`,
  `Papers.«arxiv-2403.02850».condDistrib_noise_given_L_eq_syndrome_pseudoInv`
- `Papers.«arxiv-2403.02850».sufficient_statistic_condDistrib_iff`,
  `Papers.«arxiv-2403.02850».sufficient_statistic_of_condIndepFun`,
  `Papers.«arxiv-2403.02850».indepFun_prod_condIndepFun`,
  `Papers.«arxiv-2403.02850».indepFun_add_of_uniform_indepFun`
- `Papers.«arxiv-2403.02850».symmLLRKernel`,
  `Papers.«arxiv-2403.02850».symmLLRJointMeasure`,
  `Papers.«arxiv-2403.02850».outputSymmetric_product_indepFun`,
  `Papers.«arxiv-2403.02850».outputSymmetric_product_sufficient_statistic`,
  `Papers.«arxiv-2403.02850».psk8_sufficient_statistic`,
  `Papers.«arxiv-2403.02850».bpsk_sufficient_statistic`,
  `Papers.«arxiv-2403.02850».bpsk_codeword_noise_sufficient_statistic`

## Formalization notes

See `README.md#formalization-notes` and `Papers/arxiv-2403.02850/SyndromeCounterexample.lean`
for the conditional-independence gap in Appendix B lines 397–400 when reliabilities depend on
the transmitted codeword.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2403_02850

section SufficientStatistics

variable {n k : ℕ}

/-- Measurable decomposition map $l \mapsto (|l|, \mathrm{H}l^b, \mathrm{A}l^b)$. -/
noncomputable def BinaryBlockCodeWithPseudoInv.llrDecompMap
    (bc : BinaryBlockCodeWithPseudoInv n k) (l : Fin n → ℝ) :
    (Fin n → ℝ) × (Fin (n - k) → ZMod 2) × (Fin k → ZMod 2) :=
  (vecReliability l, bc.parityCheck (vecHardDecision l), bc.pseudoInv (vecHardDecision l))

/-- Measurable left-inverse reconstruction map $(r, s, a) \mapsto \mathrm{reconstructVecLLR}
(\mathrm{B}^{-1}(s, a), r)$. -/
noncomputable def BinaryBlockCodeWithPseudoInv.llrReconstructMap
    (bc : BinaryBlockCodeWithPseudoInv n k)
    (t : (Fin n → ℝ) × (Fin (n - k) → ZMod 2) × (Fin k → ZMod 2)) : Fin n → ℝ :=
  reconstructVecLLR (bc.syndromePseudoInvEquiv.symm (t.2.1, t.2.2)) t.1

theorem BinaryBlockCodeWithPseudoInv.llrReconstructMap_llrDecompMap
    (bc : BinaryBlockCodeWithPseudoInv n k) (l : Fin n → ℝ) :
    bc.llrReconstructMap (bc.llrDecompMap l) = l := by
  simp only [llrReconstructMap, llrDecompMap, ← bc.syndromePseudoInvEquiv_apply,
    bc.syndromePseudoInvEquiv.symm_apply_apply, reconstructVecLLR_vecHardDecision_vecReliability]

@[fun_prop]
theorem BinaryBlockCodeWithPseudoInv.measurable_llrDecompMap
    (bc : BinaryBlockCodeWithPseudoInv n k) :
    Measurable bc.llrDecompMap :=
  measurable_vecReliability.prodMk
    ((Measurable.of_discrete.comp measurable_vecHardDecision).prodMk
      (Measurable.of_discrete.comp measurable_vecHardDecision))

@[fun_prop]
theorem BinaryBlockCodeWithPseudoInv.measurable_llrReconstructMap
    (bc : BinaryBlockCodeWithPseudoInv n k) :
    Measurable bc.llrReconstructMap := by
  unfold llrReconstructMap
  have h1 : Measurable fun t : (Fin n → ℝ) × (Fin (n - k) → ZMod 2) × (Fin k → ZMod 2) ↦
      bc.syndromePseudoInvEquiv.symm (t.2.1, t.2.2) :=
    Measurable.of_discrete.comp ((measurable_fst.comp measurable_snd).prodMk
      (measurable_snd.comp measurable_snd))
  exact measurable_reconstructVecLLR.comp (h1.prodMk measurable_fst)

/-- Unconditional `condDistrib` invariance under a measurable map `φ : β → γ` admitting a
measurable left-inverse `ψ : γ → β`: conditioning on `X` equals conditioning on `φ ∘ X`
evaluated at `φ`. -/
theorem condDistrib_eq_condDistrib_comp_of_leftInverse
    {Ω β γ δ : Type*} [MeasurableSpace Ω] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSpace δ] [StandardBorelSpace δ] [Nonempty δ] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → β} {Y : Ω → δ} (hX : Measurable X) (hY : Measurable Y)
    {φ : β → γ} {ψ : γ → β} (hφ : Measurable φ) (hψ : Measurable ψ)
    (hinv : ∀ x : β, ψ (φ x) = x) :
    condDistrib Y X μ =ᵐ[μ.map X] (condDistrib Y (φ ∘ X) μ).comap φ hφ := by
  let κ : Kernel γ δ := (condDistrib Y X μ).comap ψ hψ
  have hcomp : μ.map (fun ω ↦ (φ (X ω), Y ω)) = (μ.map (φ ∘ X)) ⊗ₘ κ := by
    ext E hE
    have hφXY : Measurable (fun ω ↦ (φ (X ω), Y ω)) := (hφ.comp hX).prodMk hY
    rw [Measure.map_apply hφXY hE, Measure.compProd_apply hE,
      show μ.map (φ ∘ X) = (μ.map X).map φ from (Measure.map_map hφ hX).symm,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hE) hφ]
    have hstep : ∀ x : β, κ (φ x) (Prod.mk (φ x) ⁻¹' E) =
        condDistrib Y X μ x (Prod.mk x ⁻¹' (Prod.map φ id ⁻¹' E)) := fun x ↦ by
      change condDistrib Y X μ (ψ (φ x)) _ = _
      rw [hinv x]; rfl
    simp_rw [hstep]
    have hpre : MeasurableSet (Prod.map φ id ⁻¹' E) :=
      (hφ.prodMap measurable_id) hE
    rw [← Measure.compProd_apply hpre,
      compProd_map_condDistrib hX.aemeasurable hY.aemeasurable,
      Measure.map_apply (hX.prodMk hY) hpre]
    rfl
  have hcd := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (hφ.comp hX) hY hcomp
  have hmap := ae_of_ae_map hφ.aemeasurable
    (by rwa [Measure.map_map hφ hX])
  filter_upwards [hmap] with x hx
  rw [Kernel.comap_apply, hx]
  change _ = condDistrib Y X μ (ψ (φ x))
  rw [hinv x]

/-- Unconditional invariance of `condDistrib W L μ` under re-encoding $l \mapsto
((|l|, \mathrm{H}l^b), \mathrm{A}l^b)$ on any finite measure space `(Ω, μ)`. -/
theorem condDistrib_noise_given_L_eq_syndrome_pseudoInv
    {Ω δ : Type*} [MeasurableSpace Ω] [MeasurableSpace δ] [StandardBorelSpace δ] [Nonempty δ]
    {μ : Measure Ω} [IsFiniteMeasure μ] (bc : BinaryBlockCodeWithPseudoInv n k)
    {W : Ω → δ} {L : Ω → Fin n → ℝ} (hW : Measurable W) (hL : Measurable L) :
    ∀ᵐ l ∂(μ.map L),
      condDistrib W L μ l =
        condDistrib W (fun ω ↦
            ((vecReliability (L ω), bc.parityCheck (vecHardDecision (L ω))),
              bc.pseudoInv (vecHardDecision (L ω)))) μ
          ((vecReliability l, bc.parityCheck (vecHardDecision l)),
            bc.pseudoInv (vecHardDecision l)) := by
  let e : ((Fin n → ℝ) × (Fin (n - k) → ZMod 2) × (Fin k → ZMod 2)) →
      ((Fin n → ℝ) × (Fin (n - k) → ZMod 2)) × (Fin k → ZMod 2) :=
    fun t ↦ ((t.1, t.2.1), t.2.2)
  let eInv : ((Fin n → ℝ) × (Fin (n - k) → ZMod 2)) × (Fin k → ZMod 2) →
      ((Fin n → ℝ) × (Fin (n - k) → ZMod 2) × (Fin k → ZMod 2)) :=
    fun p ↦ (p.1.1, p.1.2, p.2)
  let φ := e ∘ bc.llrDecompMap
  let ψ := bc.llrReconstructMap ∘ eInv
  have hφ : Measurable φ :=
    (((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd))).comp bc.measurable_llrDecompMap
  have hψ : Measurable ψ :=
    bc.measurable_llrReconstructMap.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hinv : ∀ l : Fin n → ℝ, ψ (φ l) = l := fun l ↦ bc.llrReconstructMap_llrDecompMap l
  have hcd := condDistrib_eq_condDistrib_comp_of_leftInverse (μ := μ) hL hW hφ hψ hinv
  filter_upwards [hcd] with l hl
  exact hl

/-- Equivalence via `condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight`: `A ⟂ᵢ[RS, hRS; μ] W`
iff dropping `A` preserves the conditional distribution of `W`. -/
theorem sufficient_statistic_condDistrib_iff
    {Ω γ δ : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace γ]
    [MeasurableSpace δ] [StandardBorelSpace δ] [Nonempty δ] {μ : Measure Ω} [IsFiniteMeasure μ]
    {RS : Ω → γ} {A : Ω → Fin k → ZMod 2} {W : Ω → δ}
    (hRS : Measurable RS) (hA : Measurable A) (hW : Measurable W) :
    A ⟂ᵢ[RS, hRS; μ] W ↔
      condDistrib W (fun ω ↦ (RS ω, A ω)) μ =ᵐ[μ.map (fun ω ↦ (RS ω, A ω))]
        (condDistrib W RS μ).prodMkRight _ :=
  condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight hW hA hRS

/-- Combining the LLR-to-syndrome-and-pseudo-inverse bijection with
`A ⟂ᵢ[(|L|, H L^b); μ] W` yields $P_{\boldsymbol{W} | \boldsymbol{L}}(\cdot | \boldsymbol{l}) =
P_{\boldsymbol{W} | |\boldsymbol{L}|, \mathrm{H}\boldsymbol{L}^b}
(\cdot | |\boldsymbol{l}|, \mathrm{H}\boldsymbol{l}^b)$ for `μ.map L`-a.e. $\boldsymbol{l}$. -/
theorem sufficient_statistic_of_condIndepFun
    {Ω δ : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace δ] [StandardBorelSpace δ] [Nonempty δ]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    (bc : BinaryBlockCodeWithPseudoInv n k)
    {W : Ω → δ} {L : Ω → Fin n → ℝ}
    (hW : Measurable W) (hL : Measurable L)
    (hCond : (fun ω ↦ bc.pseudoInv (vecHardDecision (L ω))) ⟂ᵢ[fun ω ↦
        (vecReliability (L ω), bc.parityCheck (vecHardDecision (L ω))),
        measurable_vecReliability.comp hL |>.prodMk
          ((Measurable.of_discrete.comp measurable_vecHardDecision).comp hL); μ] W) :
    ∀ᵐ l ∂(μ.map L),
      condDistrib W L μ l =
        condDistrib W
          (fun ω ↦ (vecReliability (L ω), bc.parityCheck (vecHardDecision (L ω)))) μ
          (vecReliability l, bc.parityCheck (vecHardDecision l)) := by
  let RS : Ω → (Fin n → ℝ) × (Fin (n - k) → ZMod 2) :=
    fun ω ↦ (vecReliability (L ω), bc.parityCheck (vecHardDecision (L ω)))
  let A : Ω → Fin k → ZMod 2 := fun ω ↦ bc.pseudoInv (vecHardDecision (L ω))
  let rsL : (Fin n → ℝ) → (Fin n → ℝ) × (Fin (n - k) → ZMod 2) :=
    fun l ↦ (vecReliability l, bc.parityCheck (vecHardDecision l))
  let aL : (Fin n → ℝ) → Fin k → ZMod 2 := fun l ↦ bc.pseudoInv (vecHardDecision l)
  have hRS : Measurable RS := measurable_vecReliability.comp hL |>.prodMk
    ((Measurable.of_discrete.comp measurable_vecHardDecision).comp hL)
  have hA : Measurable A := (Measurable.of_discrete.comp measurable_vecHardDecision).comp hL
  have hpair : Measurable (fun l : Fin n → ℝ ↦ (rsL l, aL l)) :=
    (measurable_vecReliability.prodMk
      (Measurable.of_discrete.comp measurable_vecHardDecision)).prodMk
      (Measurable.of_discrete.comp measurable_vecHardDecision)
  have hcd := (sufficient_statistic_condDistrib_iff hRS hA hW).mp hCond
  have hmap_eq :
      μ.map (fun ω ↦ (RS ω, A ω)) = (μ.map L).map (fun l ↦ (rsL l, aL l)) := by
    rw [Measure.map_map hpair hL]; rfl
  have hmap : ∀ᵐ l ∂(μ.map L),
      condDistrib W (fun ω ↦ (RS ω, A ω)) μ (rsL l, aL l) =
        ((condDistrib W RS μ).prodMkRight _) (rsL l, aL l) := by
    rw [hmap_eq] at hcd
    exact ae_of_ae_map hpair.aemeasurable hcd
  filter_upwards [condDistrib_noise_given_L_eq_syndrome_pseudoInv bc hW hL, hmap] with l hl1 hl2
  rw [hl1, hl2]; rfl

/-- If `A` is jointly independent of `(Z, W)` (`IndepFun A (fun ω ↦ (Z ω, W ω)) μ`), then `A`
and `W` are conditionally independent given `Z` (`A ⟂ᵢ[Z, hZ; μ] W`). -/
theorem indepFun_prod_condIndepFun
    {Ω α γ δ : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    [MeasurableSpace α] [MeasurableSpace γ] [MeasurableSpace δ]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Ω → α} {Z : Ω → γ} {W : Ω → δ}
    (hA : Measurable A) (hZ : Measurable Z) (hW : Measurable W)
    (hIndep : IndepFun A (fun ω ↦ (Z ω, W ω)) μ) :
    A ⟂ᵢ[Z, hZ; μ] W := by
  rw [condIndepFun_iff_condExp_inter_preimage_eq_mul hA hW]
  intro s t hs ht
  let mA := MeasurableSpace.comap A inferInstance
  let mZ := MeasurableSpace.comap Z inferInstance
  let mZW := MeasurableSpace.comap (fun ω ↦ (Z ω, W ω)) inferInstance
  have hmA_le : mA ≤ mΩ := hA.comap_le
  have hmZ_le : mZ ≤ mΩ := hZ.comap_le
  have hmZW_le : mZW ≤ mΩ := (hZ.prodMk hW).comap_le
  have hZ_le_ZW : mZ ≤ mZW := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨u ×ˢ Set.univ, hu.prod MeasurableSet.univ, by ext ω; simp⟩
  have hInd_ZW : Indep mA mZW μ := (IndepFun_iff_Indep _ _ _).mp hIndep
  have hInd_Z : Indep mA mZ μ := indep_of_indep_of_le_right hInd_ZW hZ_le_ZW
  have hfA : StronglyMeasurable[mA] ((A ⁻¹' s).indicator (fun _ ↦ (1 : ℝ))) :=
    stronglyMeasurable_const.indicator ⟨s, hs, rfl⟩
  have hfW : StronglyMeasurable[mZW] ((W ⁻¹' t).indicator (fun _ ↦ (1 : ℝ))) :=
    stronglyMeasurable_const.indicator ⟨Set.univ ×ˢ t, MeasurableSet.univ.prod ht, by ext ω; simp⟩
  have hind_mul : ((A ⁻¹' s ∩ W ⁻¹' t).indicator (fun _ ↦ (1 : ℝ))) =
      (A ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) * (W ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; by_cases ha : ω ∈ A ⁻¹' s <;> by_cases hb : ω ∈ W ⁻¹' t <;> simp [ha, hb]
  have hceA_ZW : μ[(A ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | mZW] =ᵐ[μ]
      fun _ ↦ μ[(A ⁻¹' s).indicator (fun _ ↦ (1 : ℝ))] :=
    condExp_indep_eq hmA_le hmZW_le hfA hInd_ZW
  have hceA_Z : μ[(A ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | mZ] =ᵐ[μ]
      fun _ ↦ μ[(A ⁻¹' s).indicator (fun _ ↦ (1 : ℝ))] :=
    condExp_indep_eq hmA_le hmZ_le hfA hInd_Z
  have hmul_ZW : μ[(A ⁻¹' s ∩ W ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) | mZW] =ᵐ[μ]
      fun ω ↦ μ[(A ⁻¹' s).indicator (fun _ ↦ (1 : ℝ))] *
        (W ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) ω := by
    rw [hind_mul]
    have hpull := condExp_mul_of_stronglyMeasurable_right (m := mZW) (μ := μ) hfW
      (by rw [← hind_mul]; exact (integrable_const (1 : ℝ)).indicator ((hA hs).inter (hW ht)))
      ((integrable_const (1 : ℝ)).indicator (hA hs))
    filter_upwards [hpull, hceA_ZW] with ω h1 h2
    rw [h1, Pi.mul_apply, h2]
  have htower := condExp_condExp_of_le (μ := μ) hZ_le_ZW hmZW_le
    (f := (A ⁻¹' s ∩ W ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)))
  have hce_outer : μ[μ[(A ⁻¹' s ∩ W ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) | mZW] | mZ] =ᵐ[μ]
      μ[fun ω ↦ μ[(A ⁻¹' s).indicator (fun _ ↦ (1 : ℝ))] •
        (W ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) ω | mZ] := by
    refine condExp_congr_ae ?_
    filter_upwards [hmul_ZW] with ω hω
    simpa only [smul_eq_mul] using hω
  have hsmul : μ[fun ω ↦ μ[(A ⁻¹' s).indicator (fun _ ↦ (1 : ℝ))] •
      (W ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) ω | mZ] =ᵐ[μ]
      fun ω ↦ μ[(A ⁻¹' s).indicator (fun _ ↦ (1 : ℝ))] •
        μ[(W ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) | mZ] ω :=
    condExp_smul (μ[(A ⁻¹' s).indicator (fun _ ↦ (1 : ℝ))])
      ((W ⁻¹' t).indicator (fun _ ↦ (1 : ℝ))) mZ
  filter_upwards [htower, hce_outer, hsmul, hceA_Z] with ω h1 h2 h3 h4
  change μ[(A ⁻¹' s ∩ W ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) | mZ] ω =
    μ[(A ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | mZ] ω *
      μ[(W ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) | mZ] ω
  rw [← h1, h2]
  simpa only [smul_eq_mul] using h3.trans (by rw [h4]; rfl)

private lemma measurable_zmod2_vec_add :
    Measurable (fun p : (Fin k → ZMod 2) × (Fin k → ZMod 2) ↦ p.1 + p.2) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  have hadd : Measurable (fun q : ZMod 2 × ZMod 2 ↦ q.1 + q.2) := Measurable.of_discrete
  have hp1 : Measurable (fun p : (Fin k → ZMod 2) × (Fin k → ZMod 2) ↦ p.1 i) :=
    (measurable_pi_apply i : Measurable fun x : Fin k → ZMod 2 ↦ x i).comp measurable_fst
  have hp2 : Measurable (fun p : (Fin k → ZMod 2) × (Fin k → ZMod 2) ↦ p.2 i) :=
    (measurable_pi_apply i : Measurable fun x : Fin k → ZMod 2 ↦ x i).comp measurable_snd
  exact hadd.comp (hp1.prodMk hp2)

/-- If $U$ is uniform on `Fin k → ZMod 2` and independent of $Z$, then $A = U \oplus f(Z)$ is
jointly independent of $Z$. -/
theorem indepFun_add_of_uniform_indepFun
    {Ω γ : Type*} [MeasurableSpace Ω] [MeasurableSpace γ]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : Ω → Fin k → ZMod 2} {Z : Ω → γ}
    (hU : Measurable U) (hZ : Measurable Z)
    (hUnif : μ.map U = uniformMessageMeasure k) (hIndep : IndepFun U Z μ)
    (f : γ → Fin k → ZMod 2) (hf : Measurable f) :
    IndepFun (fun ω ↦ U ω + f (Z ω)) Z μ := by
  classical
  have hUZ : Measurable (fun ω ↦ U ω + f (Z ω)) :=
    measurable_zmod2_vec_add.comp (hU.prodMk (hf.comp hZ))
  have hmap_prod : μ.map (fun ω ↦ (U ω + f (Z ω), Z ω)) =
      (uniformMessageMeasure k).prod (μ.map Z) := by
    ext E hE
    rw [Measure.map_apply (hUZ.prodMk hZ) hE]
    have hpush : μ.map (fun ω ↦ (U ω, Z ω)) = (uniformMessageMeasure k).prod (μ.map Z) := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hZ.aemeasurable).mp hIndep,
        hUnif]
    let g : (Fin k → ZMod 2) × γ → (Fin k → ZMod 2) × γ := fun p ↦ (p.1 + f p.2, p.2)
    have hg : Measurable g :=
      (measurable_zmod2_vec_add.comp (measurable_fst.prodMk (hf.comp measurable_snd))).prodMk
        measurable_snd
    have hpre : μ ((fun ω ↦ (U ω + f (Z ω), Z ω)) ⁻¹' E) =
        (μ.map (fun ω ↦ (U ω, Z ω))) (g ⁻¹' E) := by
      rw [Measure.map_apply (hU.prodMk hZ) (hg hE)]; rfl
    rw [hpre, hpush, Measure.prod_apply_symm (hg hE), Measure.prod_apply_symm hE]
    refine lintegral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    have hpre_z : (fun x : Fin k → ZMod 2 ↦ (x, z)) ⁻¹' (g ⁻¹' E) =
        (fun x ↦ x + f z) ⁻¹' ((fun x ↦ (x, z)) ⁻¹' E) := rfl
    rw [hpre_z]
    let e : (Fin k → ZMod 2) ≃ (Fin k → ZMod 2) :=
      { toFun := (· + f z)
        invFun := (· + f z)
        left_inv := fun x ↦ zmod2_vec_add_cancel_right x (f z)
        right_inv := fun x ↦ zmod2_vec_add_cancel_right x (f z) }
    rw [uniformMessageMeasure_def, Measure.uniformOfFinset_apply, Measure.uniformOfFinset_apply]
    congr 1
    have hcard :
        (Finset.univ.filter fun x : Fin k → ZMod 2 ↦
            x ∈ ((fun x ↦ x + f z) ⁻¹' ((fun x : Fin k → ZMod 2 ↦ (x, z)) ⁻¹' E))).card =
          (Finset.univ.filter fun x : Fin k → ZMod 2 ↦
            x ∈ ((fun x : Fin k → ZMod 2 ↦ (x, z)) ⁻¹' E)).card := by
      refine Finset.card_bij (fun x _ ↦ e x) (fun x hx ↦ ?_) (fun x₁ _ x₂ _ h ↦ e.injective h)
        (fun y hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_preimage] at hx ⊢
        exact hx
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_preimage] at hy ⊢
        change (e (e.symm y), z) ∈ E
        rw [e.apply_symm_apply]
        exact hy
    exact congrArg Nat.cast hcard
  have hmarg : μ.map (fun ω ↦ U ω + f (Z ω)) = uniformMessageMeasure k := by
    have hfst := congrArg Measure.fst hmap_prod
    rw [Measure.fst_map_prodMk hUZ hZ] at hfst
    simpa [Measure.fst_prod] using hfst
  rw [indepFun_iff_map_prod_eq_prod_map_map hUZ.aemeasurable hZ.aemeasurable, hmap_prod, hmarg]

/-- Product-channel Markov kernel `u ↦ Measure.pi fun i ↦ K (bc.encode u i)` on `Fin k → ZMod 2`.
-/
noncomputable def symmLLRKernel (bc : BinaryBlockCodeWithPseudoInv n k)
    (K : ZMod 2 → Measure ℝ) : Kernel (Fin k → ZMod 2) (Fin n → ℝ) where
  toFun u := Measure.pi fun i ↦ K (bc.encode u i)
  measurable' := Measurable.of_discrete

instance instIsMarkovKernelSymmLLRKernel (bc : BinaryBlockCodeWithPseudoInv n k)
    (K : ZMod 2 → Measure ℝ) [∀ c, IsProbabilityMeasure (K c)] :
    IsMarkovKernel (symmLLRKernel bc K) :=
  ⟨fun u ↦ by
    change IsProbabilityMeasure (Measure.pi fun i ↦ K (bc.encode u i))
    infer_instance⟩

/-- Joint probability space measure `(uniformMessageMeasure k) ⊗ₘ symmLLRKernel bc K` for a
memoryless bit-LLR channel `K`. -/
noncomputable def symmLLRJointMeasure (bc : BinaryBlockCodeWithPseudoInv n k)
    (K : ZMod 2 → Measure ℝ) : Measure ((Fin k → ZMod 2) × (Fin n → ℝ)) :=
  uniformMessageMeasure k ⊗ₘ symmLLRKernel bc K

@[simp]
theorem symmLLRJointMeasure_def (bc : BinaryBlockCodeWithPseudoInv n k)
    (K : ZMod 2 → Measure ℝ) :
    symmLLRJointMeasure bc K = uniformMessageMeasure k ⊗ₘ symmLLRKernel bc K := rfl

instance instIsProbabilityMeasureSymmLLRJoint (bc : BinaryBlockCodeWithPseudoInv n k)
    (K : ZMod 2 → Measure ℝ) [∀ c, IsProbabilityMeasure (K c)] :
    IsProbabilityMeasure (symmLLRJointMeasure bc K) where
  measure_univ := by
    rw [symmLLRJointMeasure, Measure.compProd_apply_univ, measure_univ]

/-- For any continuous output-symmetric channel `(K 0).map (-·) = K 1` with `K 0 {0} = 0`, the
joint law of `(|L|, L^b + encode U)` on `symmLLRJointMeasure bc K` is independent of `U`. -/
theorem outputSymmetric_product_indepFun (bc : BinaryBlockCodeWithPseudoInv n k)
    (K : ZMod 2 → Measure ℝ) [∀ c, IsProbabilityMeasure (K c)]
    (hSymm : (K 0).map (-·) = K 1) (hZero : K 0 {0} = 0) :
    let μ := symmLLRJointMeasure bc K
    let W_b : (Fin k → ZMod 2) × (Fin n → ℝ) → Fin n → ZMod 2 :=
      fun ω ↦ vecHardDecision ω.2 + bc.encode ω.1
    IndepFun Prod.fst (fun ω ↦ (vecReliability ω.2, W_b ω)) μ := by
  intro μ W_b
  let m0 : Measure (ℝ × ZMod 2) := (K 0).map (fun t ↦ (|t|, llrHardDecision t))
  have hm0_eq : ∀ c : ZMod 2, (K c).map (fun t ↦ (|t|, llrHardDecision t + c)) = m0 := by
    intro c
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · simp [m0]
    · have hpos : Measurable (fun t : ℝ ↦ (|t|, llrHardDecision t + 1)) :=
        continuous_abs.measurable.prodMk (measurable_llrHardDecision.add measurable_const)
      rw [← hSymm, Measure.map_map hpos measurable_neg]
      refine Measure.map_congr ?_
      have hne : ∀ᵐ t ∂(K 0), t ≠ 0 := by
        rw [ae_iff]; simpa [ne_eq, not_not] using hZero
      filter_upwards [hne] with t ht
      change (|-t|, llrHardDecision (-t) + 1) = (|t|, llrHardDecision t)
      rw [abs_neg, llrHardDecision_neg_of_ne_zero ht, add_assoc, CharTwo.add_self_eq_zero,
        add_zero]
  have hm0_prob : IsProbabilityMeasure m0 := inferInstance
  let νPi : Measure (Fin n → ℝ × ZMod 2) := Measure.pi fun _ : Fin n ↦ m0
  let rear : (Fin n → ℝ × ZMod 2) → (Fin n → ℝ) × (Fin n → ZMod 2) :=
    fun g ↦ (fun i ↦ (g i).1, fun i ↦ (g i).2)
  have hrear : Measurable rear :=
    (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)).prodMk
      (measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i))
  let ν : Measure ((Fin n → ℝ) × (Fin n → ZMod 2)) := νPi.map rear
  have hfib : ∀ u : Fin k → ZMod 2,
      (symmLLRKernel bc K u).map (fun l ↦ (vecReliability l, vecHardDecision l + bc.encode u)) =
        ν := by
    intro u
    have hcomp : (fun l : Fin n → ℝ ↦ (vecReliability l, vecHardDecision l + bc.encode u)) =
        rear ∘ fun l i ↦ (|l i|, llrHardDecision (l i) + bc.encode u i) := rfl
    have hfi : ∀ i : Fin n, Measurable (fun t : ℝ ↦ (|t|, llrHardDecision t + bc.encode u i)) :=
      fun i ↦ continuous_abs.measurable.prodMk (measurable_llrHardDecision.add measurable_const)
    have hmap1 :
        Measurable (fun (l : Fin n → ℝ) i ↦ (|l i|, llrHardDecision (l i) + bc.encode u i)) :=
      measurable_pi_iff.mpr fun i ↦ (hfi i).comp (measurable_pi_apply i)
    rw [hcomp, ← Measure.map_map hrear hmap1]
    congr 1
    change (Measure.pi fun i ↦ K (bc.encode u i)).map
      (fun l i ↦ (|l i|, llrHardDecision (l i) + bc.encode u i)) = νPi
    rw [Measure.pi_map_pi fun i ↦ (hfi i).aemeasurable]
    congr 1; funext i; exact hm0_eq (bc.encode u i)
  have hZ : Measurable (fun ω : (Fin k → ZMod 2) × (Fin n → ℝ) ↦ (vecReliability ω.2, W_b ω)) :=
    (measurable_vecReliability.comp measurable_snd).prodMk
      ((measurable_vecHardDecision.comp measurable_snd).add
        (Measurable.of_discrete.comp measurable_fst))
  have hmap : μ.map (fun ω ↦ (ω.1, (vecReliability ω.2, W_b ω))) =
      (uniformMessageMeasure k).prod ν := by
    ext E hE
    dsimp only [μ]
    rw [Measure.map_apply (measurable_fst.prodMk hZ) hE, symmLLRJointMeasure,
      Measure.compProd_apply ((measurable_fst.prodMk hZ) hE), Measure.prod_apply hE]
    refine lintegral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only
    have hme : MeasurableSet (Prod.mk u ⁻¹' E) := measurable_prodMk_left hE
    have hfib_m : Measurable
        (fun l : Fin n → ℝ ↦ (vecReliability l, vecHardDecision l + bc.encode u)) :=
      measurable_vecReliability.prodMk (measurable_vecHardDecision.add measurable_const)
    rw [← hfib u, Measure.map_apply hfib_m hme]
    rfl
  have hfst_map : μ.map Prod.fst = uniformMessageMeasure k := by
    have h := congrArg Measure.fst hmap
    rw [Measure.fst_map_prodMk measurable_fst hZ] at h
    simpa [Measure.fst_prod] using h
  have hsnd_map : μ.map (fun ω ↦ (vecReliability ω.2, W_b ω)) = ν := by
    have h := congrArg Measure.snd hmap
    rw [Measure.snd_map_prodMk measurable_fst hZ] at h
    have hprob_nu : IsProbabilityMeasure ν := inferInstance
    simpa [Measure.snd_prod] using h
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable hZ.aemeasurable,
    hmap, hfst_map, hsnd_map]

/-- Continuous output-symmetric product channels satisfy conditional independence
`A(L^b) ⟂ᵢ[(|L|, H L^b); μ] W` for any measurable function `W := f(L^b + encode U)` of the
bit-flip vector (in particular `W_u^b` and `W^b`). -/
theorem outputSymmetric_product_sufficient_statistic_of_noise
    {δ : Type*} [MeasurableSpace δ] [StandardBorelSpace δ] [Nonempty δ]
    (bc : BinaryBlockCodeWithPseudoInv n k)
    (K : ZMod 2 → Measure ℝ) [∀ c, IsProbabilityMeasure (K c)]
    (hSymm : (K 0).map (-·) = K 1) (hZero : K 0 {0} = 0)
    (f : (Fin n → ZMod 2) → δ) (hf : Measurable f) :
    let μ := symmLLRJointMeasure bc K
    let L : (Fin k → ZMod 2) × (Fin n → ℝ) → Fin n → ℝ := Prod.snd
    let W : (Fin k → ZMod 2) × (Fin n → ℝ) → δ :=
      fun ω ↦ f (vecHardDecision (L ω) + bc.encode ω.1)
    let RS : (Fin k → ZMod 2) × (Fin n → ℝ) → (Fin n → ℝ) × (Fin (n - k) → ZMod 2) :=
      fun ω ↦ (vecReliability (L ω), bc.parityCheck (vecHardDecision (L ω)))
    let A : (Fin k → ZMod 2) × (Fin n → ℝ) → Fin k → ZMod 2 :=
      fun ω ↦ bc.pseudoInv (vecHardDecision (L ω))
    (A ⟂ᵢ[RS, measurable_vecReliability.comp measurable_snd |>.prodMk
        ((Measurable.of_discrete.comp measurable_vecHardDecision).comp measurable_snd); μ] W) ∧
      ∀ᵐ l ∂(μ.map L), condDistrib W L μ l = condDistrib W RS μ (vecReliability l,
        bc.parityCheck (vecHardDecision l)) := by
  intro μ L W RS A
  let Z : (Fin k → ZMod 2) × (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ZMod 2) :=
    fun ω ↦ (vecReliability ω.2, vecHardDecision ω.2 + bc.encode ω.1)
  have hZ : Measurable Z :=
    (measurable_vecReliability.comp measurable_snd).prodMk
      ((measurable_vecHardDecision.comp measurable_snd).add
        (Measurable.of_discrete.comp measurable_fst))
  have hUnif : μ.map Prod.fst = uniformMessageMeasure k :=
    Measure.fst_compProd (uniformMessageMeasure k) (symmLLRKernel bc K)
  have hInd_UZ : IndepFun Prod.fst Z μ := outputSymmetric_product_indepFun bc K hSymm hZero
  have hInd_AZ : IndepFun (fun ω ↦ ω.1 + bc.messageBitFlipNoise (Z ω).2) Z μ :=
    indepFun_add_of_uniform_indepFun measurable_fst hZ hUnif hInd_UZ
      (fun z ↦ bc.messageBitFlipNoise z.2) (Measurable.of_discrete.comp measurable_snd)
  have hA_eq : A = fun ω ↦ ω.1 + bc.messageBitFlipNoise (Z ω).2 := by
    ext ω i
    have hsum : vecHardDecision ω.2 = bc.encode ω.1 + (vecHardDecision ω.2 + bc.encode ω.1) := by
      ext j; rw [Pi.add_apply, Pi.add_apply, add_comm (vecHardDecision ω.2 j),
        ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    change bc.pseudoInv (vecHardDecision ω.2) i = _
    rw [hsum, bc.pseudoInv_add_noise_eq]
  have hRS_eq : RS = fun ω ↦ ((Z ω).1, bc.parityCheck (Z ω).2) := by
    ext ω i
    · rfl
    · have hsum : vecHardDecision ω.2 = bc.encode ω.1 + (vecHardDecision ω.2 + bc.encode ω.1) := by
        ext j; rw [Pi.add_apply, Pi.add_apply, add_comm (vecHardDecision ω.2 j),
          ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
      change bc.parityCheck (vecHardDecision ω.2) i = _
      rw [hsum, bc.syndrome_encode_add_eq]
  have hW_eq : W = fun ω ↦ f (Z ω).2 := rfl
  have hInd_ARSW : IndepFun A (fun ω ↦ (RS ω, W ω)) μ := by
    rw [hA_eq, hRS_eq, hW_eq]
    have hpost : Measurable (fun z : (Fin n → ℝ) × (Fin n → ZMod 2) ↦
        ((z.1, bc.parityCheck z.2), f z.2)) :=
      (measurable_fst.prodMk (Measurable.of_discrete.comp measurable_snd)).prodMk
        (hf.comp measurable_snd)
    exact hInd_AZ.comp measurable_id hpost
  have hRS_meas : Measurable RS := measurable_vecReliability.comp measurable_snd |>.prodMk
    ((Measurable.of_discrete.comp measurable_vecHardDecision).comp measurable_snd)
  have hA_meas : Measurable A := (Measurable.of_discrete.comp measurable_vecHardDecision).comp
    measurable_snd
  have hW_meas : Measurable W := hf.comp ((measurable_vecHardDecision.comp measurable_snd).add
    (Measurable.of_discrete.comp measurable_fst))
  have hCond := indepFun_prod_condIndepFun hA_meas hRS_meas hW_meas hInd_ARSW
  exact ⟨hCond, sufficient_statistic_of_condIndepFun bc hW_meas measurable_snd hCond⟩

/-- Conditional-distribution sufficient-statistic theorem on any continuous output-symmetric product
channel for `W_u^b`. -/
theorem outputSymmetric_product_sufficient_statistic (bc : BinaryBlockCodeWithPseudoInv n k)
    (K : ZMod 2 → Measure ℝ) [∀ c, IsProbabilityMeasure (K c)]
    (hSymm : (K 0).map (-·) = K 1) (hZero : K 0 {0} = 0) :
    let μ := symmLLRJointMeasure bc K
    let W_u : (Fin k → ZMod 2) × (Fin n → ℝ) → Fin k → ZMod 2 :=
      fun ω ↦ bc.messageBitFlipNoise (vecHardDecision ω.2 + bc.encode ω.1)
    let RS : (Fin k → ZMod 2) × (Fin n → ℝ) → (Fin n → ℝ) × (Fin (n - k) → ZMod 2) :=
      fun ω ↦ (vecReliability ω.2, bc.parityCheck (vecHardDecision ω.2))
    let A : (Fin k → ZMod 2) × (Fin n → ℝ) → Fin k → ZMod 2 :=
      fun ω ↦ bc.pseudoInv (vecHardDecision ω.2)
    (A ⟂ᵢ[RS, measurable_vecReliability.comp measurable_snd |>.prodMk
        ((Measurable.of_discrete.comp measurable_vecHardDecision).comp measurable_snd); μ] W_u) ∧
      ∀ᵐ l ∂(μ.map Prod.snd), condDistrib W_u Prod.snd μ l = condDistrib W_u RS μ
        (vecReliability l, bc.parityCheck (vecHardDecision l)) :=
  outputSymmetric_product_sufficient_statistic_of_noise bc K hSymm hZero
    bc.messageBitFlipNoise Measurable.of_discrete

/-- Unconditional sufficient-statistic instantiation for 8-PSK Gray BICM under `awgnLLRKernel`. -/
theorem psk8_sufficient_statistic (bc : BinaryBlockCodeWithPseudoInv n k)
    {σSq : ℝ} (hσ : 0 < σSq) :
    let K : ZMod 2 → Measure ℝ :=
      bicmLLRChannelMeasure psk8GrayConstellation (awgnLLRKernel psk8GrayConstellation σSq)
    let μ := symmLLRJointMeasure bc K
    let W_u : (Fin k → ZMod 2) × (Fin n → ℝ) → Fin k → ZMod 2 :=
      fun ω ↦ bc.messageBitFlipNoise (vecHardDecision ω.2 + bc.encode ω.1)
    let RS : (Fin k → ZMod 2) × (Fin n → ℝ) → (Fin n → ℝ) × (Fin (n - k) → ZMod 2) :=
      fun ω ↦ (vecReliability ω.2, bc.parityCheck (vecHardDecision ω.2))
    ∀ᵐ l ∂(μ.map Prod.snd),
      condDistrib W_u Prod.snd μ l =
        condDistrib W_u RS μ (vecReliability l, bc.parityCheck (vecHardDecision l)) :=
  (outputSymmetric_product_sufficient_statistic bc
    (bicmLLRChannelMeasure psk8GrayConstellation (awgnLLRKernel psk8GrayConstellation σSq))
    (psk8_bicmLLRChannelMeasure_symm hσ)
    (psk8_bicmLLRChannelMeasure_singleton_zero hσ 0)).2

/-- Unconditional sufficient-statistic instantiation for BPSK AWGN (`W_u^b`). -/
theorem bpsk_sufficient_statistic (bc : BinaryBlockCodeWithPseudoInv n k)
    {v : ℝ≥0} (hv : v ≠ 0) :
    let K : ZMod 2 → Measure ℝ := fun c ↦ gaussianReal (bpskModulate c) v
    let μ := symmLLRJointMeasure bc K
    let W_u : (Fin k → ZMod 2) × (Fin n → ℝ) → Fin k → ZMod 2 :=
      fun ω ↦ bc.messageBitFlipNoise (vecHardDecision ω.2 + bc.encode ω.1)
    let RS : (Fin k → ZMod 2) × (Fin n → ℝ) → (Fin n → ℝ) × (Fin (n - k) → ZMod 2) :=
      fun ω ↦ (vecReliability ω.2, bc.parityCheck (vecHardDecision ω.2))
    ∀ᵐ l ∂(μ.map Prod.snd),
      condDistrib W_u Prod.snd μ l =
        condDistrib W_u RS μ (vecReliability l, bc.parityCheck (vecHardDecision l)) :=
  (outputSymmetric_product_sufficient_statistic bc (fun c ↦ gaussianReal (bpskModulate c) v)
    (by simpa [bpskModulate_zero, bpskModulate_one] using gaussianReal_map_neg (μ := 1) (v := v))
    (by simpa [bpskModulate_zero] using
      (nullSingletonClass_gaussianReal (μ := 1) hv).measure_singleton 0)).2

/-- Unconditional sufficient-statistic instantiation for BPSK AWGN (codeword binary noise `W^b`).
-/
theorem bpsk_codeword_noise_sufficient_statistic (bc : BinaryBlockCodeWithPseudoInv n k)
    {v : ℝ≥0} (hv : v ≠ 0) :
    let K : ZMod 2 → Measure ℝ := fun c ↦ gaussianReal (bpskModulate c) v
    let μ := symmLLRJointMeasure bc K
    let W_b : (Fin k → ZMod 2) × (Fin n → ℝ) → Fin n → ZMod 2 :=
      fun ω ↦ vecHardDecision ω.2 + bc.encode ω.1
    let RS : (Fin k → ZMod 2) × (Fin n → ℝ) → (Fin n → ℝ) × (Fin (n - k) → ZMod 2) :=
      fun ω ↦ (vecReliability ω.2, bc.parityCheck (vecHardDecision ω.2))
    ∀ᵐ l ∂(μ.map Prod.snd),
      condDistrib W_b Prod.snd μ l =
        condDistrib W_b RS μ (vecReliability l, bc.parityCheck (vecHardDecision l)) :=
  (outputSymmetric_product_sufficient_statistic_of_noise bc
    (fun c ↦ gaussianReal (bpskModulate c) v)
    (by simpa [bpskModulate_zero, bpskModulate_one] using gaussianReal_map_neg (μ := 1) (v := v))
    (by simpa [bpskModulate_zero] using
      (nullSingletonClass_gaussianReal (μ := 1) hv).measure_singleton 0)
    id measurable_id).2

end SufficientStatistics

end Papers.arxiv_2403_02850
