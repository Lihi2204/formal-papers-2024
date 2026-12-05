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

public import PaperLib.InformationTheory.ChannelCoding.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.CondDistrib
public import Papers.arxiv_2403_02850.Defs
public import Papers.arxiv_2403_02850.LinearCodes

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Syndrome-Based Neural Decoding: MAP Equivalence and BPSK Invariance (Section III-A–B)

This module formalizes Sections III-A (`\label{sec:cw_to_mess}`, Eqs. (8)–(10)) and III-B
(`\label{sec:SBND-BPSK}`, Eqs. (11)–(13)) of De Boni Rovella et al. (`arXiv:2403.02850v1`)
strictly inside `namespace Papers.«arxiv-2403.02850»`:

1. **Section III-A (`\label{sec:cw_to_mess}`, Eqs. (8)–(10))**: MAP decoding equivalence between
   transmitted messages $\boldsymbol{U}$ and information-bit noise
   $\boldsymbol{W}_u^b = p_{\mathrm{inv}}(\boldsymbol{W}^b)$, including existence of the
   independent information-bit noise $\boldsymbol{W}_u^b$ from $\boldsymbol{L}^b =
   \mathrm{encode}(\boldsymbol{U}) \oplus \boldsymbol{W}^b$ (`exists_indepFun_messageBitFlipNoise`),
   the regular conditional distribution identity (`condDistrib_message_eq_shift`,
   `mapDecode_condDistrib_iff`), and equivalence with `InformationTheory.IsMLDecoder`.
2. **Section III-B (`\label{sec:SBND-BPSK}`, Eqs. (11)–(13))**: BPSK multiplicative noise
   representation $Y = X \cdot W$, reliability/syndrome invariance, and the measure-level AWGN
   model via `ProbabilityTheory.gaussianReal 1 v` and `nullSingletonClass_gaussianReal`.

## Main declarations

- `Papers.«arxiv-2403.02850».BinaryBlockCodeWithPseudoInv.messageBitFlipNoise`,
  `Papers.«arxiv-2403.02850».BinaryBlockCodeWithPseudoInv.pseudoInv_add_noise_eq`,
  `Papers.«arxiv-2403.02850».exists_indepFun_messageBitFlipNoise`
- `Papers.«arxiv-2403.02850».IsMapMaximizer`,
  `Papers.«arxiv-2403.02850».BinaryBlockCodeWithPseudoInv.mapDecode_eq_pseudoInv_add_mapNoise`,
  `Papers.«arxiv-2403.02850».condDistrib_message_eq_shift`,
  `Papers.«arxiv-2403.02850».mapDecode_condDistrib_iff`,
  `Papers.«arxiv-2403.02850».isMLDecoder_iff_mapPosterior`
- `Papers.«arxiv-2403.02850».bpskModulate`,
  `Papers.«arxiv-2403.02850».bpsk_abs_mul_eq`,
  `Papers.«arxiv-2403.02850».bpsk_hardDecision_mul_eq`,
  `Papers.«arxiv-2403.02850».bpsk_vec_syndrome_eq`,
  `Papers.«arxiv-2403.02850».bpsk_vec_pseudoInv_eq`,
  `Papers.«arxiv-2403.02850».uniformMessageMeasure`,
  `Papers.«arxiv-2403.02850».bpsk_awgn_reliability_syndrome_indep`

## Source correspondence

From `ICMLCN_v2.tex` (`arXiv:2403.02850v1`):
- Section III-A (`\label{sec:cw_to_mess}`), Eqs. (8)–(10).
- Section III-B (`\label{sec:SBND-BPSK}`), Eqs. (11)–(13) (with Eq. (14) and Theorem 2 Eq. (15)
  proved in `Papers.«arxiv-2403.02850».SufficientStatistics`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2403_02850

/-! ### 1. Section III-A: MAP Decoding Equivalence with Binary Noise Detection (Eqs. (8)–(10)) -/

section MapDecodingEquiv

variable {n k : ℕ}

/-- Projected $k$-bit message bit-flip noise
$\boldsymbol{W}_u^b = p_{\mathrm{inv}}(\boldsymbol{W}^b) = \mathrm{A}\boldsymbol{W}^b$
induced by an $n$-bit channel hard-decision error $\boldsymbol{W}^b$. -/
noncomputable def BinaryBlockCodeWithPseudoInv.messageBitFlipNoise
    (bc : BinaryBlockCodeWithPseudoInv n k) (wB : Fin n → ZMod 2) : Fin k → ZMod 2 :=
  bc.pseudoInv wB

@[simp, grind =]
theorem BinaryBlockCodeWithPseudoInv.messageBitFlipNoise_def
    (bc : BinaryBlockCodeWithPseudoInv n k) (wB : Fin n → ZMod 2) :
    bc.messageBitFlipNoise wB = bc.pseudoInv wB := rfl

/-- Message bit-flip relation $p_{\mathrm{inv}}(\mathrm{encode}(\boldsymbol{u}) \oplus
\boldsymbol{w}^b) = \boldsymbol{u} \oplus \boldsymbol{w}_u^b$. -/
theorem BinaryBlockCodeWithPseudoInv.pseudoInv_add_noise_eq
    (bc : BinaryBlockCodeWithPseudoInv n k) (u : Fin k → ZMod 2) (wB : Fin n → ZMod 2) :
    bc.pseudoInv (bc.encode u + wB) = u + bc.messageBitFlipNoise wB := by
  rw [LinearMap.map_add, bc.pseudoInv_encode, bc.messageBitFlipNoise_def]

/-- Inverting the message bit-flip relation over `ZMod 2`: $\boldsymbol{u} =
p_{\mathrm{inv}}(\mathrm{encode}(\boldsymbol{u}) \oplus \boldsymbol{w}^b) \oplus
\boldsymbol{w}_u^b$. -/
theorem BinaryBlockCodeWithPseudoInv.message_eq_pseudoInv_add_noise
    (bc : BinaryBlockCodeWithPseudoInv n k) (u : Fin k → ZMod 2) (wB : Fin n → ZMod 2) :
    u = bc.pseudoInv (bc.encode u + wB) + bc.messageBitFlipNoise wB := by
  rw [bc.pseudoInv_add_noise_eq, zmod2_vec_add_cancel_right]

/-- Codeword-invariant syndrome: $\mathrm{H}(\mathrm{encode}(\boldsymbol{u}) \oplus
\boldsymbol{w}^b) = \mathrm{H}\boldsymbol{w}^b$. -/
@[simp]
theorem BinaryBlockCodeWithPseudoInv.syndrome_encode_add_eq
    (bc : BinaryBlockCodeWithPseudoInv n k) (u : Fin k → ZMod 2) (wB : Fin n → ZMod 2) :
    bc.parityCheck (bc.encode u + wB) = bc.parityCheck wB := by
  rw [LinearMap.map_add, bc.parityCheck_encode, zero_add]

/-- Channel bit-flip noise decomposition $\boldsymbol{W}^b = \mathrm{encode}(w_u^b) \oplus
\mathrm{B}^{-1}(s, 0)$ given $s = \mathrm{H}\boldsymbol{L}^b$, $a = \mathrm{A}\boldsymbol{L}^b$,
and $w_u^b = \boldsymbol{W}_u^b$. -/
theorem BinaryBlockCodeWithPseudoInv.channelBitFlip_eq_of_syndrome_pseudoInv
    (bc : BinaryBlockCodeWithPseudoInv n k) (s : Fin (n - k) → ZMod 2)
    (a wU : Fin k → ZMod 2) :
    bc.syndromePseudoInvEquiv.symm (s, a) + bc.encode (a + wU) =
      bc.encode wU + bc.syndromePseudoInvEquiv.symm (s, 0) := by
  rw [bc.syndromePseudoInvEquiv_symm_eq_encode_add s a, LinearMap.map_add]
  ext i
  simp only [Pi.add_apply]
  have ha : bc.encode a i + bc.encode a i = 0 := CharTwo.add_self_eq_zero _
  calc
    (bc.encode a i + bc.syndromePseudoInvEquiv.symm (s, 0) i) +
        (bc.encode a i + bc.encode wU i)
      = (bc.encode a i + bc.encode a i) +
          (bc.encode wU i + bc.syndromePseudoInvEquiv.symm (s, 0) i) := by ring
    _ = bc.encode wU i + bc.syndromePseudoInvEquiv.symm (s, 0) i := by
        rw [ha, zero_add]

/-- Whenever $\boldsymbol{L}^b = \mathrm{encode}(\boldsymbol{U}) \oplus \boldsymbol{W}^b$ with
$\boldsymbol{W}^b$ independent of $\boldsymbol{U}$, there exists a binary noise sequence
$\boldsymbol{W}_u^b = p_{\mathrm{inv}}(\boldsymbol{W}^b)$ independent of $\boldsymbol{U}$ such
that $p_{\mathrm{inv}}(\boldsymbol{L}^b) = \boldsymbol{U} \oplus \boldsymbol{W}_u^b$. -/
theorem exists_indepFun_messageBitFlipNoise {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (bc : BinaryBlockCodeWithPseudoInv n k) {U : Ω → Fin k → ZMod 2}
    {L_b W_b : Ω → Fin n → ZMod 2} (hWb : Measurable W_b) (hIndep : IndepFun U W_b μ)
    (hChannel : ∀ᵐ ω ∂μ, L_b ω = bc.encode (U ω) + W_b ω) :
    ∃ W_u : Ω → Fin k → ZMod 2, Measurable W_u ∧ IndepFun U W_u μ ∧
      (∀ᵐ ω ∂μ, bc.pseudoInv (L_b ω) = U ω + W_u ω) ∧
      ∀ᵐ ω ∂μ, U ω = bc.pseudoInv (L_b ω) + W_u ω := by
  refine ⟨fun ω ↦ bc.messageBitFlipNoise (W_b ω),
    Measurable.of_discrete.comp hWb, hIndep.comp measurable_id Measurable.of_discrete, ?_, ?_⟩
  · filter_upwards [hChannel] with ω hω
    rw [hω, bc.pseudoInv_add_noise_eq]
  · filter_upwards [hChannel] with ω hω
    rw [hω]
    exact bc.message_eq_pseudoInv_add_noise (U ω) (W_b ω)

/-- Predicate asserting that `xHat` is a Maximum A Posteriori (MAP) maximizer of `P : α → ℝ`. -/
def IsMapMaximizer {α : Type*} (P : α → ℝ) (xHat : α) : Prop :=
  ∀ x : α, P x ≤ P xHat

@[simp, grind =]
theorem isMapMaximizer_iff {α : Type*} (P : α → ℝ) (xHat : α) :
    IsMapMaximizer P xHat ↔ ∀ x : α, P x ≤ P xHat := Iff.rfl

/-- Algebraic MAP equivalence: maximizing over $\boldsymbol{u}$ is equivalent to maximizing over
$\boldsymbol{w}_u^b$ shifted by $p_{\mathrm{inv}}(\boldsymbol{l}^b)$. -/
theorem BinaryBlockCodeWithPseudoInv.mapDecode_eq_pseudoInv_add_mapNoise
    (bc : BinaryBlockCodeWithPseudoInv n k) (lB : Fin n → ZMod 2)
    (noisePosterior : (Fin k → ZMod 2) → ℝ) (wHat : Fin k → ZMod 2) :
    IsMapMaximizer (fun u : Fin k → ZMod 2 ↦ noisePosterior (bc.pseudoInv lB + u))
        (bc.pseudoInv lB + wHat) ↔
      IsMapMaximizer noisePosterior wHat := by
  simp only [IsMapMaximizer, zmod2_vec_add_cancel_left]
  refine ⟨fun h w ↦ ?_, fun h u ↦ h (bc.pseudoInv lB + u)⟩
  have hw := h (bc.pseudoInv lB + w)
  rwa [zmod2_vec_add_cancel_left] at hw

private noncomputable def shiftTau (bc : BinaryBlockCodeWithPseudoInv n k)
    (l : Fin n → ℝ) (w : Fin k → ZMod 2) : Fin k → ZMod 2 :=
  bc.pseudoInv (vecHardDecision l) + w

private lemma measurable_shiftTau (bc : BinaryBlockCodeWithPseudoInv n k) :
    Measurable (fun p : (Fin n → ℝ) × (Fin k → ZMod 2) ↦ shiftTau bc p.1 p.2) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  have hadd : Measurable (fun q : ZMod 2 × ZMod 2 ↦ q.1 + q.2) := Measurable.of_discrete
  have h1 : Measurable (fun v : Fin n → ZMod 2 ↦ bc.pseudoInv v i) := Measurable.of_discrete
  have hL1 : Measurable (fun p : (Fin n → ℝ) × (Fin k → ZMod 2) ↦
      bc.pseudoInv (vecHardDecision p.1) i) :=
    h1.comp (measurable_vecHardDecision.comp measurable_fst)
  have hW1 : Measurable (fun p : (Fin n → ℝ) × (Fin k → ZMod 2) ↦ p.2 i) :=
    (measurable_pi_apply i : Measurable fun x : Fin k → ZMod 2 ↦ x i).comp measurable_snd
  exact hadd.comp (hL1.prodMk hW1)

/-- Measure-space posterior shift identity: whenever $U = p_{\mathrm{inv}}(L^b) \oplus W_u^b$
almost surely, the conditional posterior `condDistrib U L μ` shifts identically from
`condDistrib W_u L μ`. -/
theorem condDistrib_message_eq_shift {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (bc : BinaryBlockCodeWithPseudoInv n k)
    {U W_u : Ω → Fin k → ZMod 2} {L : Ω → Fin n → ℝ}
    (hU : Measurable U) (hWu : Measurable W_u) (hL : Measurable L)
    (hrel : ∀ᵐ ω ∂μ, U ω = bc.pseudoInv (vecHardDecision (L ω)) + W_u ω) :
    ∀ᵐ l ∂(μ.map L), ∀ u : Fin k → ZMod 2,
      condDistrib U L μ l {u} =
        condDistrib W_u L μ l {bc.pseudoInv (vecHardDecision l) + u} := by
  classical
  let g : (Fin n → ℝ) × (Fin k → ZMod 2) → Fin k → ZMod 2 := fun p ↦ shiftTau bc p.1 p.2
  have hg : Measurable g := measurable_shiftTau bc
  let κ : Kernel (Fin n → ℝ) (Fin k → ZMod 2) := (Kernel.id ×ₖ condDistrib W_u L μ).map g
  have hκ_markov : IsMarkovKernel κ := Kernel.IsMarkovKernel.map _ hg
  have hκ_apply : ∀ l : Fin n → ℝ, κ l = (condDistrib W_u L μ l).map (shiftTau bc l) := by
    intro l
    ext S _
    rw [Kernel.map_apply' _ hg l .of_discrete, Kernel.prod_apply, Kernel.id_apply,
      Measure.prod_apply (hg .of_discrete), lintegral_dirac,
      Measure.map_apply Measurable.of_discrete .of_discrete]
    rfl
  have hcomp : μ.map (fun ω ↦ (L ω, U ω)) = (μ.map L) ⊗ₘ κ := by
    ext E hE
    rw [Measure.map_apply (hL.prodMk hU) hE, Measure.compProd_apply hE]
    have hstep : ∀ l : Fin n → ℝ,
        κ l (Prod.mk l ⁻¹' E) =
          ∫⁻ w, E.indicator 1 (l, shiftTau bc l w) ∂(condDistrib W_u L μ l) := by
      intro l
      rw [hκ_apply l, Measure.map_apply Measurable.of_discrete (measurable_prodMk_left hE),
        ← lintegral_indicator_one .of_discrete]
      refine lintegral_congr_ae (ae_of_all _ fun w ↦ ?_)
      simp only [Set.indicator_apply, Set.mem_preimage]; rfl
    simp_rw [hstep]
    have hme : Measurable
        (fun p : (Fin n → ℝ) × (Fin k → ZMod 2) ↦ E.indicator 1 (p.1, shiftTau bc p.1 p.2)) :=
      ((measurable_const (a := (1 : ℝ≥0∞))).indicator hE).comp (measurable_fst.prodMk hg)
    rw [← Measure.lintegral_compProd hme, compProd_map_condDistrib hL.aemeasurable hWu.aemeasurable,
      lintegral_map hme (hL.prodMk hWu), ← lintegral_indicator_one ((hL.prodMk hU) hE)]
    refine lintegral_congr_ae ?_
    filter_upwards [hrel] with ω hω
    have heq : (E.indicator (1 : (Fin n → ℝ) × (Fin k → ZMod 2) → ℝ≥0∞))
        (L ω, shiftTau bc (L ω) (W_u ω)) =
        ((fun a ↦ (L a, U a)) ⁻¹' E).indicator (1 : Ω → ℝ≥0∞) ω := by
      have hu : shiftTau bc (L ω) (W_u ω) = U ω := hω.symm
      rw [hu, Set.indicator_apply, Set.indicator_apply]
      simp only [Set.mem_preimage, Pi.one_apply]
    exact heq.symm
  have hcd := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hL hU hcomp
  filter_upwards [hcd] with l hl u
  rw [hl, hκ_apply l, Measure.map_apply Measurable.of_discrete (measurableSet_singleton u)]
  congr 1; ext w
  simp only [Set.mem_preimage, Set.mem_singleton_iff, shiftTau]
  constructor
  · intro h; rw [← h, zmod2_vec_add_cancel_left]
  · intro h; rw [h, zmod2_vec_add_cancel_left]

/-- Measure-space MAP equivalence: under `U = p_inv(L^b) + W_u` a.s., an estimate
`bc.pseudoInv (vecHardDecision l) + wHat` is a MAP maximizer of `condDistrib U L μ l` iff `wHat`
is a MAP maximizer of `condDistrib W_u L μ l`, for `(μ.map L)`-a.e. `l`. -/
theorem mapDecode_condDistrib_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (bc : BinaryBlockCodeWithPseudoInv n k)
    {U W_u : Ω → Fin k → ZMod 2} {L : Ω → Fin n → ℝ}
    (hU : Measurable U) (hWu : Measurable W_u) (hL : Measurable L)
    (hrel : ∀ᵐ ω ∂μ, U ω = bc.pseudoInv (vecHardDecision (L ω)) + W_u ω) :
    ∀ᵐ l ∂(μ.map L), ∀ wHat : Fin k → ZMod 2,
      IsMapMaximizer (fun u ↦ (condDistrib U L μ l {u}).toReal)
          (bc.pseudoInv (vecHardDecision l) + wHat) ↔
        IsMapMaximizer (fun w ↦ (condDistrib W_u L μ l {w}).toReal) wHat := by
  filter_upwards [condDistrib_message_eq_shift bc hU hWu hL hrel] with l hl wHat
  have heq : (fun u ↦ (condDistrib U L μ l {u}).toReal) =
      fun u ↦ (condDistrib W_u L μ l {bc.pseudoInv (vecHardDecision l) + u}).toReal := by
    ext u; rw [hl u]
  rw [heq]
  exact bc.mapDecode_eq_pseudoInv_add_mapNoise (vecHardDecision l)
    (fun w ↦ (condDistrib W_u L μ l {w}).toReal) wHat

/-- Under a uniform message prior over $M = 2^k$ messages, `InformationTheory.IsMLDecoder` is
equivalent to pointwise Bayes-posterior MAP maximization `IsMapMaximizer`. -/
theorem isMLDecoder_iff_mapPosterior {β : Type*} (k : ℕ) (W : (Fin k → ZMod 2) → PMF β)
    (e : Fin (2 ^ k) ≃ (Fin k → ZMod 2)) (g : β → Fin (2 ^ k)) :
    InformationTheory.IsMLDecoder W e g ↔
      ∀ y : β, IsMapMaximizer
        (fun i : Fin (2 ^ k) ↦
          ((∑ j : Fin (2 ^ k), W (e j) y)⁻¹ * W (e i) y).toReal) (g y) := by
  rw [InformationTheory.isMLDecoder_iff]
  constructor
  · intro h y i
    by_cases hsum : ∑ j : Fin (2 ^ k), W (e j) y = 0
    · have hi : W (e i) y = 0 := le_zero_iff.mp <|
        (Finset.single_le_sum (f := fun j ↦ W (e j) y) (fun _ _ ↦ zero_le)
          (Finset.mem_univ i)).trans_eq hsum
      have hg : W (e (g y)) y = 0 := le_zero_iff.mp <|
        (Finset.single_le_sum (f := fun j ↦ W (e j) y) (fun _ _ ↦ zero_le)
          (Finset.mem_univ (g y))).trans_eq hsum
      simp [hi, hg]
    · have hmul : (∑ j : Fin (2 ^ k), W (e j) y)⁻¹ * W (e i) y ≤
          (∑ j : Fin (2 ^ k), W (e j) y)⁻¹ * W (e (g y)) y :=
        mul_le_mul_right (h y i) _
      have htop : (∑ j : Fin (2 ^ k), W (e j) y)⁻¹ * W (e (g y)) y ≠ ⊤ := by
        refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hsum) (PMF.apply_ne_top _ _)
      exact ENNReal.toReal_mono htop hmul
  · intro h y i
    by_cases hsum : ∑ j : Fin (2 ^ k), W (e j) y = 0
    · have hi : W (e i) y = 0 := le_zero_iff.mp <|
        (Finset.single_le_sum (f := fun j ↦ W (e j) y) (fun _ _ ↦ zero_le)
          (Finset.mem_univ i)).trans_eq hsum
      simp [hi]
    · have hsum_top : ∑ j : Fin (2 ^ k), W (e j) y ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr fun j _ ↦ PMF.apply_ne_top _ _
      have htop_i : (∑ j : Fin (2 ^ k), W (e j) y)⁻¹ * W (e i) y ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hsum) (PMF.apply_ne_top _ _)
      have htop_g : (∑ j : Fin (2 ^ k), W (e j) y)⁻¹ * W (e (g y)) y ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hsum) (PMF.apply_ne_top _ _)
      have hle := (ENNReal.toReal_le_toReal htop_i htop_g).mp (h y i)
      have hpos_inv : (∑ j : Fin (2 ^ k), W (e j) y)⁻¹ ≠ 0 := by
        simp [hsum_top]
      have hntop_inv : (∑ j : Fin (2 ^ k), W (e j) y)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hsum
      rwa [ENNReal.mul_le_mul_iff_right hpos_inv hntop_inv] at hle

end MapDecodingEquiv

/-! ### 2. Section III-B: BPSK Multiplicative Noise & AWGN Measure Model (Eqs. (11)–(13)) -/

section BPSKInvariance

variable {n k : ℕ}

/-- Real BPSK modulation mapping $0 \mapsto +1$ and $1 \mapsto -1$. -/
def bpskModulate (c : ZMod 2) : ℝ := if c = 1 then -1 else 1

@[simp, grind =] theorem bpskModulate_zero : bpskModulate 0 = 1 := rfl
@[simp, grind =] theorem bpskModulate_one : bpskModulate 1 = -1 := rfl

@[simp]
theorem abs_bpskModulate (c : ZMod 2) : |bpskModulate c| = 1 := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl <;> norm_num [bpskModulate]

@[simp]
theorem bpskModulate_sq (c : ZMod 2) : bpskModulate c * bpskModulate c = 1 := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl <;> norm_num [bpskModulate]

theorem bpskModulate_add (c₁ c₂ : ZMod 2) :
    bpskModulate (c₁ + c₂) = bpskModulate c₁ * bpskModulate c₂ := by
  rcases zmod2_eq_zero_or_one c₁ with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one c₂ with rfl | rfl <;>
    simp [bpskModulate]

theorem neg_bpskModulate (c : ZMod 2) : -bpskModulate c = bpskModulate (c + 1) := by
  rw [bpskModulate_add, bpskModulate_one, mul_neg_one]

/-- Under multiplicative modulation $Y = \mathrm{bpskModulate}(c) \cdot w$, $|Y| = |w|$. -/
theorem bpsk_abs_mul_eq (c : ZMod 2) (w : ℝ) : |bpskModulate c * w| = |w| := by
  rw [abs_mul, abs_bpskModulate, one_mul]

/-- For nonzero multiplicative noise $w \neq 0$, $(\mathrm{bpskModulate}(c) \cdot w)^b =
c \oplus w^b$. -/
theorem bpsk_hardDecision_mul_eq (c : ZMod 2) {w : ℝ} (hw : w ≠ 0) :
    llrHardDecision (bpskModulate c * w) = c + llrHardDecision w := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl
  · simp [bpskModulate_zero]
  · rw [bpskModulate_one, neg_one_mul, llrHardDecision_neg_of_ne_zero hw, add_comm]

/-- Invariance of the hard-decision syndrome $\mathrm{H}\boldsymbol{Y}^b =
\mathrm{H}\boldsymbol{W}^b$ under BPSK multiplicative noise. -/
theorem bpsk_vec_syndrome_eq (bc : BinaryBlockCodeWithPseudoInv n k)
    (u : Fin k → ZMod 2) (w : Fin n → ℝ) (hw : ∀ i : Fin n, w i ≠ 0) :
    bc.parityCheck (vecHardDecision fun i ↦ bpskModulate (bc.encode u i) * w i) =
      bc.parityCheck (vecHardDecision w) := by
  have hhd : (vecHardDecision fun i ↦ bpskModulate (bc.encode u i) * w i) =
      bc.encode u + vecHardDecision w := by
    ext i; exact bpsk_hardDecision_mul_eq (bc.encode u i) (hw i)
  rw [hhd, bc.syndrome_encode_add_eq]

/-- Relation $p_{\mathrm{inv}}(\boldsymbol{Y}^b) = \boldsymbol{u} \oplus \boldsymbol{W}_u^b$
under BPSK multiplicative noise. -/
theorem bpsk_vec_pseudoInv_eq (bc : BinaryBlockCodeWithPseudoInv n k)
    (u : Fin k → ZMod 2) (w : Fin n → ℝ) (hw : ∀ i : Fin n, w i ≠ 0) :
    bc.pseudoInv (vecHardDecision fun i ↦ bpskModulate (bc.encode u i) * w i) =
      u + bc.messageBitFlipNoise (vecHardDecision w) := by
  have hhd : (vecHardDecision fun i ↦ bpskModulate (bc.encode u i) * w i) =
      bc.encode u + vecHardDecision w := by
    ext i; exact bpsk_hardDecision_mul_eq (bc.encode u i) (hw i)
  rw [hhd, bc.pseudoInv_add_noise_eq]

/-- Multiplying unit-mean Gaussian multiplicative noise $W \sim \mathcal{N}(1, v)$ by
`bpskModulate c` gives $\mathcal{N}(\mathrm{bpskModulate}(c), v)$ (same law as AWGN $X + Z$). -/
theorem bpsk_gaussian_symm (v : ℝ≥0) (c : ZMod 2) :
    (gaussianReal 1 v).map (fun w ↦ bpskModulate c * w) = gaussianReal (bpskModulate c) v := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl
  · simp [bpskModulate_zero]
  · simpa [bpskModulate_one] using gaussianReal_map_neg (μ := (1 : ℝ)) (v := v)

/-- Under $\sigma^2 = v > 0$, multiplicative Gaussian noise $W \sim \mathcal{N}(1, v)$ is almost
surely nonzero. -/
theorem bpsk_gaussian_ae_ne_zero {v : ℝ≥0} (hv : v ≠ 0) :
    ∀ᵐ w ∂(gaussianReal 1 v), w ≠ 0 := by
  rw [ae_iff]
  simpa [ne_eq, not_not] using (nullSingletonClass_gaussianReal (μ := 1) hv).measure_singleton 0

/-- Uniform message distribution on `(Fin k → ZMod 2)` via `Measure.uniformOfFinset Finset.univ`.
-/
noncomputable def uniformMessageMeasure (k : ℕ) : Measure (Fin k → ZMod 2) :=
  Measure.uniformOfFinset Finset.univ

instance instIsProbabilityMeasureUniformMessage (k : ℕ) :
    IsProbabilityMeasure (uniformMessageMeasure k) where
  measure_univ := by
    rw [uniformMessageMeasure, Measure.uniformOfFinset_apply]
    simp only [Set.mem_univ, Finset.filter_true]
    exact ENNReal.div_self (Nat.cast_ne_zero.mpr Finset.univ_nonempty.card_pos.ne')
      (ENNReal.natCast_ne_top _)

theorem uniformMessageMeasure_def (k : ℕ) :
    uniformMessageMeasure k = Measure.uniformOfFinset Finset.univ := rfl

@[simp]
theorem uniformMessageMeasure_singleton (k : ℕ) (u : Fin k → ZMod 2) :
    uniformMessageMeasure k {u} = ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [uniformMessageMeasure_def,
    Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ u)]
  simp [Fintype.card_pi, ZMod.card]

/-- BPSK multiplicative AWGN model: on `Ω = (Fin k → ZMod 2) × (Fin n → ℝ)` with
$U \sim \mathrm{Unif}(\{0,1\}^k)$ independent of $W \sim \mathcal{N}(1, v)^{\otimes n}$ ($v \neq 0$)
and $Y_i = \mathrm{bpskModulate}((\mathrm{encode}\,U)_i) \cdot W_i$, both $(|Y|, \mathrm{H}Y^b)$
equals $(|W|, \mathrm{H}W^b)$ a.s. and `U` is jointly independent of
`(|Y|, H Y^b, W^b, W_u^b)`. -/
theorem bpsk_awgn_reliability_syndrome_indep (bc : BinaryBlockCodeWithPseudoInv n k)
    {v : ℝ≥0} (hv : v ≠ 0) :
    let μ : Measure ((Fin k → ZMod 2) × (Fin n → ℝ)) :=
      (uniformMessageMeasure k).prod (Measure.pi fun _ : Fin n ↦ gaussianReal 1 v)
    let Y : (Fin k → ZMod 2) × (Fin n → ℝ) → Fin n → ℝ :=
      fun ω i ↦ bpskModulate (bc.encode ω.1 i) * ω.2 i
    (fun ω ↦ (vecReliability (Y ω), bc.parityCheck (vecHardDecision (Y ω)))) =ᵐ[μ]
        (fun ω ↦ (vecReliability ω.2, bc.parityCheck (vecHardDecision ω.2))) ∧
      IndepFun Prod.fst (fun ω ↦
        (vecReliability (Y ω), bc.parityCheck (vecHardDecision (Y ω)),
          vecHardDecision ω.2, bc.messageBitFlipNoise (vecHardDecision ω.2))) μ := by
  intro μ Y
  have hpi : ∀ᵐ w ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 1 v), ∀ i : Fin n, w i ≠ 0 := by
    refine ae_all_iff.2 fun i ↦ ?_
    have hi : ∀ᵐ t ∂(gaussianReal 1 v), t ≠ 0 := bpsk_gaussian_ae_ne_zero hv
    have hpi_m : Measurable (fun w : Fin n → ℝ ↦ w i) := measurable_pi_apply i
    exact ae_of_ae_map (p := fun t : ℝ ↦ t ≠ 0) hpi_m.aemeasurable
      (by rwa [(measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 1 v) i).map_eq])
  have hae : ∀ᵐ ω ∂μ, ∀ i : Fin n, ω.2 i ≠ 0 := by
    rw [ae_iff]
    have hpre : {ω : (Fin k → ZMod 2) × (Fin n → ℝ) | ¬∀ i : Fin n, ω.2 i ≠ 0} =
        Set.univ ×ˢ {w : Fin n → ℝ | ¬∀ i : Fin n, w i ≠ 0} := by
      ext ⟨u, w⟩; simp
    rw [hpre, Measure.prod_prod, ae_iff.mp hpi, mul_zero]
  have hrel : (fun ω ↦ (vecReliability (Y ω), bc.parityCheck (vecHardDecision (Y ω)))) =ᵐ[μ]
      fun ω ↦ (vecReliability ω.2, bc.parityCheck (vecHardDecision ω.2)) := by
    filter_upwards [hae] with ω hω
    ext i
    · exact bpsk_abs_mul_eq (bc.encode ω.1 i) (ω.2 i)
    · exact congrFun (bpsk_vec_syndrome_eq bc ω.1 ω.2 hω) i
  refine ⟨hrel, ?_⟩
  have hind : IndepFun (Prod.fst : (Fin k → ZMod 2) × (Fin n → ℝ) → Fin k → ZMod 2)
      (fun ω ↦ (vecReliability ω.2, bc.parityCheck (vecHardDecision ω.2),
        vecHardDecision ω.2, bc.messageBitFlipNoise (vecHardDecision ω.2))) μ := by
    have hfst : IndepFun (Prod.fst : (Fin k → ZMod 2) × (Fin n → ℝ) → Fin k → ZMod 2)
        Prod.snd μ := by
      rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
        measurable_snd.aemeasurable]
      simp [μ, Measure.map_fst_prod, Measure.map_snd_prod, measure_univ]
    have hcomp : Measurable (fun w : Fin n → ℝ ↦
        (vecReliability w, bc.parityCheck (vecHardDecision w),
          vecHardDecision w, bc.messageBitFlipNoise (vecHardDecision w))) :=
      measurable_vecReliability.prodMk
        ((Measurable.of_discrete.comp measurable_vecHardDecision).prodMk
          (measurable_vecHardDecision.prodMk
            (Measurable.of_discrete.comp measurable_vecHardDecision)))
    exact hfst.comp measurable_id hcomp
  refine hind.congr .rfl ?_
  filter_upwards [hrel] with ω hω
  rw [Prod.ext_iff] at hω
  exact Prod.ext hω.1.symm (Prod.ext hω.2.symm rfl)

end BPSKInvariance

end Papers.arxiv_2403_02850
