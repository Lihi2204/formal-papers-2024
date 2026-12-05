module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Valdeira, João Xavier, Cláudia
   Soares, Yuejie Chi, "Communication-efficient Vertical Federated Learning via Compressed Error
   Feedback", arXiv:2406.14420 (v1), https://arxiv.org/abs/2406.14420. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_14420.Regularity

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Recursive Compression Distortion Bounds and Expected Smoothness Descent

Recursive expected compression distortion inequalities and one-step expected smoothness descent
estimates for Vertical Federated Learning with Compressed Error Feedback (`arXiv:2406.14420v1`),
proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2406.14420».recursive_distortion_bound`,
  `Papers.«arxiv-2406.14420».recursive_distortion_bound_public`,
  `Papers.«arxiv-2406.14420».recursive_distortion_bound_private`: recursive expected compression
  distortion bounds across public-label and private-label updates.
* `Papers.«arxiv-2406.14420».expected_smoothness_descent_step`,
  `Papers.«arxiv-2406.14420».expected_smoothness_descent_public`,
  `Papers.«arxiv-2406.14420».expected_smoothness_descent_private`,
  `Papers.«arxiv-2406.14420».lyapunovVal`: one-step expected smoothness descent inequalities and
  the Polyak-Łojasiewicz Lyapunov potential.

## Source correspondence

* `convergence_guarantees.tex:61-73` (`\label{lemma:distortion_recursive_bound_w_embedding_diff}`,
  `\label{eq:distortion_recursive_bound}`), `proof.tex:121-172` (`\label{app:lemma2_proof}`):
  `recursive_distortion_bound`, `recursive_distortion_bound_public`,
  `recursive_distortion_bound_private`.
* `proof.tex:195-251` (`\label{eq:smoothness_and_lemma1}`),
  `convergence_guarantees.tex:145-148` (`\label{eq:lyapunov}`):
  `expected_smoothness_descent_step`, `expected_smoothness_descent_public`,
  `expected_smoothness_descent_private`, `lyapunovVal`.
-/

public section

namespace Papers.arxiv_2406_14420

open Filter MeasureTheory Metric Set Topology WithLp
open scoped RealInnerProductSpace ENNReal

/-! ### Recursive expected compression distortion bounds -/

section RecursiveDistortion

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {K N : ℕ} {d E : Fin (K + 1) → ℕ}

private lemma stronglyMeasurable_coord_piLp_local {ι : Type*} [Finite ι] {𝒢 : MeasurableSpace Ω}
    {X : ι → Type*} [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]
    {f : Ω → PiLp 2 X} (hf : StronglyMeasurable[𝒢] f) (i : ι) :
    StronglyMeasurable[𝒢] (fun ω ↦ f ω i) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  exact (PiLp.proj (𝕜 := ℝ) 2 X i).continuous.comp_stronglyMeasurable hf

private lemma memLp_two_coord_piLp_local {ι : Type*} [Fintype ι] {ℙ : Measure[mΩ] Ω}
    {X : ι → Type*} [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]
    {f : Ω → PiLp 2 X} (hf : MemLp f 2 ℙ) (i : ι) :
    MemLp (fun ω ↦ f ω i) 2 ℙ :=
  hf.continuousLinearMap_comp (PiLp.proj (𝕜 := ℝ) 2 X i)

private lemma memLp_two_toLp_pi_local {ι : Type*} [Fintype ι] {ℙ : Measure[mΩ] Ω}
    {X : ι → Type*} [∀ i, NormedAddCommGroup (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    [∀ i, SecondCountableTopology (X i)]
    {f : ∀ i, Ω → X i} (hf_sm : ∀ i, StronglyMeasurable[mΩ] (f i))
    (hf_mem : ∀ i, MemLp (f i) 2 ℙ) :
    MemLp (fun ω ↦ WithLp.toLp 2 fun i ↦ f i ω) 2 ℙ := by
  have hsm : StronglyMeasurable[mΩ] (fun ω ↦ WithLp.toLp 2 fun i ↦ f i ω) := by
    let _ : MeasurableSpace Ω := mΩ
    exact Measurable.stronglyMeasurable <|
      (WithLp.measurable_toLp 2 (∀ i, X i)).comp
        (measurable_pi_iff.mpr fun i ↦ stronglyMeasurable_iff_measurable.mp (hf_sm i))
  rw [memLp_two_iff_integrable_sq_norm hsm.aestronglyMeasurable]
  have heq : (fun ω ↦ ‖(WithLp.toLp 2 fun i ↦ f i ω : PiLp 2 X)‖ ^ 2) =
      fun ω ↦ ∑ i : ι, ‖f i ω‖ ^ 2 := by
    ext ω
    exact PiLp.norm_sq_eq_of_L2 X (WithLp.toLp 2 fun i ↦ f i ω)
  rw [heq]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    (memLp_two_iff_integrable_sq_norm (hf_sm i).aestronglyMeasurable).mp (hf_mem i)

/-- Recursive expected compression distortion bound parametric in the deterministic target update
field `gFull`: for any step $t \ge 0$ and $\varepsilon > 0$,
$\mathbb{E} D^{(t+1)} \le (1 - \alpha)(1 + \varepsilon) \mathbb{E} D^{(t)} +
(1 - \alpha)(1 + \varepsilon^{-1}) \eta^2 H_{\mathrm{bound}}^2
(\mathbb{E}\|\bm{g}^t\|^2 + \sigma^2 / B)$. -/
theorem recursive_distortion_bound
    {ℙ : Measure[mΩ] Ω} [IsProbabilityMeasure ℙ]
    {H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k)}
    {DH : ∀ k : Fin (K + 1), ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] BlockEmbed N (E k))}
    {H_bound α η σ : ℝ} {B : ℕ}
    (hα : α ≤ 1)
    (hH : ∀ k : Fin (K + 1), HasBoundedTensorDeriv (H k) (DH k) H_bound)
    (x₀ : ParamSpace K d)
    (initComp : ∀ k : Fin (K + 1), Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (gTilde : ℕ → Ω → ParamSpace K d → JointEmbed K N E → ParamSpace K d)
    (stepComp : ℕ → ∀ k : Fin (K + 1), Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (gFull : ParamSpace K d → JointEmbed K N E → ParamSpace K d)
    {t : ℕ}
    (hx_sm : ∀ s ≤ t, StronglyMeasurable[mΩ] (efvflParam H x₀ η initComp gTilde stepComp s))
    (hG_sm : ∀ s ≤ t, StronglyMeasurable[mΩ] (efvflSurrogate H x₀ η initComp gTilde stepComp s))
    (hxt_mem : MemLp (efvflParam H x₀ η initComp gTilde stepComp t) 2 ℙ)
    (hGt_mem : MemLp (efvflSurrogate H x₀ η initComp gTilde stepComp t) 2 ℙ)
    (hgFull_sm : StronglyMeasurable[efvflSigma H x₀ η initComp gTilde stepComp t]
      (fun ω ↦ gFull (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)))
    (hgFull_mem : MemLp (fun ω ↦ gFull (efvflParam H x₀ η initComp gTilde stepComp t ω)
      (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)) 2 ℙ)
    (hunb : IsUnbiasedUpdate ℙ (efvflSigma H x₀ η initComp gTilde stepComp t)
      (fun ω ↦ gTilde t ω (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω))
      (fun ω ↦ gFull (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)))
    (hvar : HasBoundedUpdateVar ℙ (efvflSigma H x₀ η initComp gTilde stepComp t)
      (fun ω ↦ gTilde t ω (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω))
      (fun ω ↦ gFull (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)) σ B)
    (hStep_meas : ∀ k : Fin (K + 1),
      StronglyMeasurable[mΩ] (fun ω ↦
        stepComp t k ω (H k (efvflParam H x₀ η initComp gTilde stepComp (t + 1) ω k) -
          efvflSurrogate H x₀ η initComp gTilde stepComp t ω k)))
    (hStep_comp : ∀ k : Fin (K + 1),
      Optimization.IsCondContractiveCompressor
        (efvflPostStepSigma H x₀ η initComp gTilde stepComp t) ℙ (stepComp t k) α)
    {ε : ℝ} (hε : 0 < ε) :
    ∫ ω, totalDistortion H (efvflParam H x₀ η initComp gTilde stepComp (t + 1) ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp (t + 1) ω) ∂ℙ ≤
      (1 - α) * (1 + ε) *
          (∫ ω, totalDistortion H (efvflParam H x₀ η initComp gTilde stepComp t ω)
            (efvflSurrogate H x₀ η initComp gTilde stepComp t ω) ∂ℙ) +
        (1 - α) * (1 + ε⁻¹) * η ^ 2 * H_bound ^ 2 *
          ((∫ ω, ‖gFull (efvflParam H x₀ η initComp gTilde stepComp t ω)
              (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)‖ ^ 2 ∂ℙ) +
            σ ^ 2 / (B : ℝ)) := by
  let xt := efvflParam H x₀ η initComp gTilde stepComp t
  let Gt := efvflSurrogate H x₀ η initComp gTilde stepComp t
  let xNext := efvflParam H x₀ η initComp gTilde stepComp (t + 1)
  let GNext := efvflSurrogate H x₀ η initComp gTilde stepComp (t + 1)
  let gHat : Ω → ParamSpace K d := fun ω ↦ gTilde t ω (xt ω) (Gt ω)
  let gDet : Ω → ParamSpace K d := fun ω ↦ gFull (xt ω) (Gt ω)
  let 𝒢 := efvflSigma H x₀ η initComp gTilde stepComp t
  let 𝒢' := efvflPostStepSigma H x₀ η initComp gTilde stepComp t
  rcases isUnbiasedUpdate_iff.mp hunb with ⟨hgHat_sm, hgHat_mem, _⟩
  have hxNext_eq : xNext = fun ω ↦ xt ω - η • gHat ω := by
    funext ω
    exact efvflParam_succ H x₀ η initComp gTilde stepComp t ω
  have hxNext_sm : StronglyMeasurable[mΩ] xNext := by
    rw [hxNext_eq]
    exact (hx_sm t le_rfl).sub (hgHat_sm.const_smul η)
  have hxNext_mem : MemLp xNext 2 ℙ := by
    rw [hxNext_eq]
    exact hxt_mem.sub (hgHat_mem.const_smul η)
  have h𝒢_le : 𝒢 ≤ mΩ := efvflSigma_le hx_sm hG_sm
  have h𝒢'_le : 𝒢' ≤ mΩ := efvflPostStepSigma_le
    (fun s hs ↦ by
      rcases Nat.of_le_succ hs with hst | rfl
      · exact hx_sm s hst
      · exact hxNext_sm)
    hG_sm
  have hGNext_mem : MemLp GNext 2 ℙ := by
    have hGNext_eq : GNext = fun ω ↦ WithLp.toLp 2 fun k ↦
        Gt ω k + stepComp t k ω (H k (xNext ω k) - Gt ω k) := by
      refine funext fun ω ↦ PiLp.ext fun k ↦ ?_
      simp [GNext, Gt, xNext]
    rw [hGNext_eq]
    refine memLp_two_toLp_pi_local
      (fun k ↦ (stronglyMeasurable_coord_piLp_local (hG_sm t le_rfl) k).add (hStep_meas k))
      fun k ↦ ?_
    have hGt_k_mem := memLp_two_coord_piLp_local hGt_mem k
    have hHx_mem := (hH k).memLp_two_comp
      (stronglyMeasurable_coord_piLp_local hxNext_sm k) (memLp_two_coord_piLp_local hxNext_mem k)
    have hdiff_sm : StronglyMeasurable[𝒢'] (fun ω ↦ H k (xNext ω k) - Gt ω k) :=
      ((hH k).continuous.comp_stronglyMeasurable
        (stronglyMeasurable_coord_piLp_local
          (stronglyMeasurable_efvflParam_succ_postStepSigma
            H x₀ η initComp gTilde stepComp t) k)).sub
        (stronglyMeasurable_coord_piLp_local
          (stronglyMeasurable_efvflSurrogate_postStepSigma
            H x₀ η initComp gTilde stepComp t) k)
    exact hGt_k_mem.add ((hStep_comp k).memLp_comp hdiff_sm (hHx_mem.sub hGt_k_mem))
  rcases integrable_totalDistortion_of_memLp hH (hx_sm t le_rfl) hxt_mem hGt_mem with
    ⟨hDt_blk_int, _⟩
  rcases integrable_totalDistortion_of_memLp hH hxNext_sm hxNext_mem hGNext_mem with
    ⟨hDNext_blk_int, _⟩
  have hgHat_coord_int : ∀ k : Fin (K + 1), Integrable (fun ω ↦ ‖gHat ω k‖ ^ 2) ℙ := fun k ↦
    (memLp_two_iff_integrable_sq_norm
      (stronglyMeasurable_coord_piLp_local hgHat_sm k).aestronglyMeasurable).mp
      (memLp_two_coord_piLp_local hgHat_mem k)
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα
  have hβ_nonneg : 0 ≤ (1 - α) * (1 + ε⁻¹) := mul_nonneg h1α (by positivity)
  have hblock_bound : ∀ k : Fin (K + 1),
      ∫ ω, blockDistortion H (xNext ω) (GNext ω) k ∂ℙ ≤
        (1 - α) * (1 + ε) * (∫ ω, blockDistortion H (xt ω) (Gt ω) k ∂ℙ) +
          (1 - α) * (1 + ε⁻¹) * η ^ 2 * H_bound ^ 2 * ∫ ω, ‖gHat ω k‖ ^ 2 ∂ℙ := by
    intro k
    have hu_sm : StronglyMeasurable[𝒢'] (fun ω ↦ Gt ω k) :=
      stronglyMeasurable_coord_piLp_local
        (stronglyMeasurable_efvflSurrogate_postStepSigma H x₀ η initComp gTilde stepComp t) k
    have hu_mem : MemLp (fun ω ↦ Gt ω k) 2 ℙ := memLp_two_coord_piLp_local hGt_mem k
    have hg_sm : StronglyMeasurable[𝒢'] (fun ω ↦ H k (xt ω k)) :=
      (hH k).continuous.comp_stronglyMeasurable
        (stronglyMeasurable_coord_piLp_local
          ((stronglyMeasurable_efvflParam_sigma H x₀ η initComp gTilde stepComp le_rfl).mono
            (efvflSigma_le_postStepSigma H x₀ η initComp gTilde stepComp t)) k)
    have hg_mem : MemLp (fun ω ↦ H k (xt ω k)) 2 ℙ :=
      (hH k).memLp_two_comp
        (stronglyMeasurable_coord_piLp_local (hx_sm t le_rfl) k)
        (memLp_two_coord_piLp_local hxt_mem k)
    have hgNext_sm : StronglyMeasurable[𝒢'] (fun ω ↦ H k (xNext ω k)) :=
      (hH k).continuous.comp_stronglyMeasurable
        (stronglyMeasurable_coord_piLp_local
          (stronglyMeasurable_efvflParam_succ_postStepSigma H x₀ η initComp gTilde stepComp t) k)
    have hgNext_mem : MemLp (fun ω ↦ H k (xNext ω k)) 2 ℙ :=
      (hH k).memLp_two_comp
        (stronglyMeasurable_coord_piLp_local hxNext_sm k)
        (memLp_two_coord_piLp_local hxNext_mem k)
    have h3pc := (hStep_comp k).condExp_three_point_bound h𝒢'_le hα hε
      hu_sm hu_mem hg_sm hg_mem hgNext_sm hgNext_mem
    have hce_le :
        ℙ[fun ω ↦ blockDistortion H (xNext ω) (GNext ω) k | 𝒢'] ≤ᵐ[ℙ]
          fun ω ↦ (1 - α) * (1 + ε) * blockDistortion H (xt ω) (Gt ω) k +
            (1 - α) * (1 + ε⁻¹) * η ^ 2 * H_bound ^ 2 * ‖gHat ω k‖ ^ 2 := by
      have hlhs_eq :
          (fun ω ↦ blockDistortion H (xNext ω) (GNext ω) k) =
            fun ω ↦
              ‖Gt ω k + stepComp t k ω (H k (xNext ω k) - Gt ω k) - H k (xNext ω k)‖ ^ 2 := by
        ext ω
        simp [GNext, xNext, Gt, blockDistortion_apply]
      rw [hlhs_eq]
      refine h3pc.trans (ae_of_all _ fun ω ↦ ?_)
      have hH_lip : ‖H k (xNext ω k) - H k (xt ω k)‖ ≤ H_bound * ‖xNext ω k - xt ω k‖ :=
        (hH k).norm_sub_le (xNext ω k) (xt ω k)
      have hx_diff : ‖xNext ω k - xt ω k‖ = |η| * ‖gHat ω k‖ := by
        have hstep : xNext ω k - xt ω k = -(η • gHat ω k) := by
          rw [congr_fun hxNext_eq ω]
          simp only [PiLp.sub_apply, PiLp.smul_apply]
          abel
        rw [hstep, norm_neg, norm_smul, Real.norm_eq_abs]
      have hH_sq :
          ‖H k (xNext ω k) - H k (xt ω k)‖ ^ 2 ≤ H_bound ^ 2 * η ^ 2 * ‖gHat ω k‖ ^ 2 := by
        have hle1 : ‖H k (xNext ω k) - H k (xt ω k)‖ ≤ H_bound * (|η| * ‖gHat ω k‖) := by
          rwa [hx_diff] at hH_lip
        calc
          ‖H k (xNext ω k) - H k (xt ω k)‖ ^ 2
            ≤ (H_bound * (|η| * ‖gHat ω k‖)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hle1 2
          _ = H_bound ^ 2 * |η| ^ 2 * ‖gHat ω k‖ ^ 2 := by ring
          _ = H_bound ^ 2 * η ^ 2 * ‖gHat ω k‖ ^ 2 := by rw [sq_abs]
      have hterm2 :
          (1 - α) * (1 + ε⁻¹) * ‖H k (xNext ω k) - H k (xt ω k)‖ ^ 2 ≤
            (1 - α) * (1 + ε⁻¹) * η ^ 2 * H_bound ^ 2 * ‖gHat ω k‖ ^ 2 := by
        calc
          (1 - α) * (1 + ε⁻¹) * ‖H k (xNext ω k) - H k (xt ω k)‖ ^ 2
            ≤ (1 - α) * (1 + ε⁻¹) * (H_bound ^ 2 * η ^ 2 * ‖gHat ω k‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hH_sq hβ_nonneg
          _ = (1 - α) * (1 + ε⁻¹) * η ^ 2 * H_bound ^ 2 * ‖gHat ω k‖ ^ 2 := by ring
      have hterm1 :
          (1 - (1 - (1 - α) * (1 + ε))) * ‖Gt ω k - H k (xt ω k)‖ ^ 2 =
            (1 - α) * (1 + ε) * blockDistortion H (xt ω) (Gt ω) k := by
        rw [blockDistortion_apply]
        ring
      linarith
    have hrhs_int : Integrable
        (fun ω ↦ (1 - α) * (1 + ε) * blockDistortion H (xt ω) (Gt ω) k +
          (1 - α) * (1 + ε⁻¹) * η ^ 2 * H_bound ^ 2 * ‖gHat ω k‖ ^ 2) ℙ :=
      ((hDt_blk_int k).const_mul _).add ((hgHat_coord_int k).const_mul _)
    rw [← integral_condExp h𝒢'_le]
    calc
      ∫ ω, ℙ[fun ω' ↦ blockDistortion H (xNext ω') (GNext ω') k | 𝒢'] ω ∂ℙ
        ≤ ∫ ω, ((1 - α) * (1 + ε) * blockDistortion H (xt ω) (Gt ω) k +
            (1 - α) * (1 + ε⁻¹) * η ^ 2 * H_bound ^ 2 * ‖gHat ω k‖ ^ 2) ∂ℙ :=
          integral_mono_ae integrable_condExp hrhs_int hce_le
      _ = (1 - α) * (1 + ε) * (∫ ω, blockDistortion H (xt ω) (Gt ω) k ∂ℙ) +
            (1 - α) * (1 + ε⁻¹) * η ^ 2 * H_bound ^ 2 * ∫ ω, ‖gHat ω k‖ ^ 2 ∂ℙ := by
          rw [integral_add ((hDt_blk_int k).const_mul _) ((hgHat_coord_int k).const_mul _),
            integral_const_mul, integral_const_mul]
  have hsum_gHat :
      (∑ k : Fin (K + 1), ∫ ω, ‖gHat ω k‖ ^ 2 ∂ℙ) = ∫ ω, ‖gHat ω‖ ^ 2 ∂ℙ := by
    rw [← integral_finsetSum Finset.univ fun k _ ↦ hgHat_coord_int k]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    exact (PiLp.norm_sq_eq_of_L2 (fun k : Fin (K + 1) ↦ ParamBlock (d k)) (gHat ω)).symm
  have hsum_Dt :
      (∑ k : Fin (K + 1), ∫ ω, blockDistortion H (xt ω) (Gt ω) k ∂ℙ) =
        ∫ ω, totalDistortion H (xt ω) (Gt ω) ∂ℙ := by
    rw [← integral_finsetSum Finset.univ fun k _ ↦ hDt_blk_int k]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    exact (totalDistortion_apply H (xt ω) (Gt ω)).symm
  have hgHat_var := integral_norm_sq_le_of_unbiased_boundedVar h𝒢_le hgFull_sm hgFull_mem hunb hvar
  have hcoeff_nonneg : 0 ≤ (1 - α) * (1 + ε⁻¹) * η ^ 2 * H_bound ^ 2 :=
    mul_nonneg (mul_nonneg hβ_nonneg (sq_nonneg η)) (sq_nonneg H_bound)
  calc
    ∫ ω, totalDistortion H (xNext ω) (GNext ω) ∂ℙ
      = ∑ k : Fin (K + 1), ∫ ω, blockDistortion H (xNext ω) (GNext ω) k ∂ℙ := by
        simp_rw [totalDistortion_apply]
        exact integral_finsetSum Finset.univ fun k _ ↦ hDNext_blk_int k
    _ ≤ ∑ k : Fin (K + 1),
          ((1 - α) * (1 + ε) * (∫ ω, blockDistortion H (xt ω) (Gt ω) k ∂ℙ) +
            (1 - α) * (1 + ε⁻¹) * η ^ 2 * H_bound ^ 2 * ∫ ω, ‖gHat ω k‖ ^ 2 ∂ℙ) :=
        Finset.sum_le_sum fun k _ ↦ hblock_bound k
    _ = (1 - α) * (1 + ε) * (∑ k : Fin (K + 1), ∫ ω, blockDistortion H (xt ω) (Gt ω) k ∂ℙ) +
          (1 - α) * (1 + ε⁻¹) * η ^ 2 * H_bound ^ 2 *
            (∑ k : Fin (K + 1), ∫ ω, ‖gHat ω k‖ ^ 2 ∂ℙ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = (1 - α) * (1 + ε) * (∫ ω, totalDistortion H (xt ω) (Gt ω) ∂ℙ) +
          (1 - α) * (1 + ε⁻¹) * η ^ 2 * H_bound ^ 2 * ∫ ω, ‖gHat ω‖ ^ 2 ∂ℙ := by
        rw [hsum_Dt, hsum_gHat]
    _ ≤ (1 - α) * (1 + ε) * (∫ ω, totalDistortion H (xt ω) (Gt ω) ∂ℙ) +
          (1 - α) * (1 + ε⁻¹) * η ^ 2 * H_bound ^ 2 *
            ((∫ ω, ‖gDet ω‖ ^ 2 ∂ℙ) + σ ^ 2 / (B : ℝ)) := by
        gcongr

/-- Specialization of `recursive_distortion_bound` to the public-label surrogate gradient
`surrogateGrad H DH grad_Φ`. -/
theorem recursive_distortion_bound_public
    {ℙ : Measure[mΩ] Ω} [IsProbabilityMeasure ℙ]
    {Φ : JointEmbed K N E → ℝ} {grad_Φ : JointEmbed K N E → JointEmbed K N E}
    {H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k)}
    {DH : ∀ k : Fin (K + 1), ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] BlockEmbed N (E k))}
    {L_Φ H_bound α η σ : ℝ} {B : ℕ}
    (hα : α ≤ 1)
    (hΦ : TauCeti.HasLipschitzGrad L_Φ Φ grad_Φ)
    (hH : ∀ k : Fin (K + 1), HasBoundedTensorDeriv (H k) (DH k) H_bound)
    (x₀ : ParamSpace K d)
    (initComp : ∀ k : Fin (K + 1), Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (gTilde : ℕ → Ω → ParamSpace K d → JointEmbed K N E → ParamSpace K d)
    (stepComp : ℕ → ∀ k : Fin (K + 1), Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    {t : ℕ}
    (hx_sm : ∀ s ≤ t, StronglyMeasurable[mΩ] (efvflParam H x₀ η initComp gTilde stepComp s))
    (hG_sm : ∀ s ≤ t, StronglyMeasurable[mΩ] (efvflSurrogate H x₀ η initComp gTilde stepComp s))
    (hxt_mem : MemLp (efvflParam H x₀ η initComp gTilde stepComp t) 2 ℙ)
    (hGt_mem : MemLp (efvflSurrogate H x₀ η initComp gTilde stepComp t) 2 ℙ)
    (hunb : IsUnbiasedUpdate ℙ (efvflSigma H x₀ η initComp gTilde stepComp t)
      (fun ω ↦ gTilde t ω (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω))
      (fun ω ↦ surrogateGrad H DH grad_Φ (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)))
    (hvar : HasBoundedUpdateVar ℙ (efvflSigma H x₀ η initComp gTilde stepComp t)
      (fun ω ↦ gTilde t ω (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω))
      (fun ω ↦ surrogateGrad H DH grad_Φ (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)) σ B)
    (hStep_meas : ∀ k : Fin (K + 1),
      StronglyMeasurable[mΩ] (fun ω ↦
        stepComp t k ω (H k (efvflParam H x₀ η initComp gTilde stepComp (t + 1) ω k) -
          efvflSurrogate H x₀ η initComp gTilde stepComp t ω k)))
    (hStep_comp : ∀ k : Fin (K + 1),
      Optimization.IsCondContractiveCompressor
        (efvflPostStepSigma H x₀ η initComp gTilde stepComp t) ℙ (stepComp t k) α)
    {ε : ℝ} (hε : 0 < ε) :
    ∫ ω, totalDistortion H (efvflParam H x₀ η initComp gTilde stepComp (t + 1) ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp (t + 1) ω) ∂ℙ ≤
      (1 - α) * (1 + ε) *
          (∫ ω, totalDistortion H (efvflParam H x₀ η initComp gTilde stepComp t ω)
            (efvflSurrogate H x₀ η initComp gTilde stepComp t ω) ∂ℙ) +
        (1 - α) * (1 + ε⁻¹) * η ^ 2 * H_bound ^ 2 *
          ((∫ ω, ‖surrogateGrad H DH grad_Φ
              (efvflParam H x₀ η initComp gTilde stepComp t ω)
              (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)‖ ^ 2 ∂ℙ) +
            σ ^ 2 / (B : ℝ)) :=
  recursive_distortion_bound hα hH x₀ initComp gTilde stepComp (surrogateGrad H DH grad_Φ)
    hx_sm hG_sm hxt_mem hGt_mem
    (stronglyMeasurable_surrogateGrad_comp hΦ hH
      (stronglyMeasurable_efvflParam_sigma H x₀ η initComp gTilde stepComp le_rfl)
      (stronglyMeasurable_efvflSurrogate_sigma H x₀ η initComp gTilde stepComp le_rfl))
    (memLp_surrogateGrad_comp hΦ hH (hx_sm t le_rfl) hxt_mem (hG_sm t le_rfl) hGt_mem)
    hunb hvar hStep_meas hStep_comp hε

/-- Specialization of `recursive_distortion_bound` to the private-label surrogate gradient
`privateSurrogateGrad H DH grad_Φ`. -/
theorem recursive_distortion_bound_private
    {ℙ : Measure[mΩ] Ω} [IsProbabilityMeasure ℙ]
    {Φ : JointEmbed K N E → ℝ} {grad_Φ : JointEmbed K N E → JointEmbed K N E}
    {H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k)}
    {DH : ∀ k : Fin (K + 1), ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] BlockEmbed N (E k))}
    {L_Φ H_bound α η σ : ℝ} {B : ℕ}
    (hα : α ≤ 1)
    (hΦ : TauCeti.HasLipschitzGrad L_Φ Φ grad_Φ)
    (hH : ∀ k : Fin (K + 1), HasBoundedTensorDeriv (H k) (DH k) H_bound)
    (x₀ : ParamSpace K d)
    (initComp : ∀ k : Fin (K + 1), Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (gTilde : ℕ → Ω → ParamSpace K d → JointEmbed K N E → ParamSpace K d)
    (stepComp : ℕ → ∀ k : Fin (K + 1), Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    {t : ℕ}
    (hx_sm : ∀ s ≤ t, StronglyMeasurable[mΩ] (efvflParam H x₀ η initComp gTilde stepComp s))
    (hG_sm : ∀ s ≤ t, StronglyMeasurable[mΩ] (efvflSurrogate H x₀ η initComp gTilde stepComp s))
    (hxt_mem : MemLp (efvflParam H x₀ η initComp gTilde stepComp t) 2 ℙ)
    (hGt_mem : MemLp (efvflSurrogate H x₀ η initComp gTilde stepComp t) 2 ℙ)
    (hunb : IsUnbiasedUpdate ℙ (efvflSigma H x₀ η initComp gTilde stepComp t)
      (fun ω ↦ gTilde t ω (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω))
      (fun ω ↦ privateSurrogateGrad H DH grad_Φ (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)))
    (hvar : HasBoundedUpdateVar ℙ (efvflSigma H x₀ η initComp gTilde stepComp t)
      (fun ω ↦ gTilde t ω (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω))
      (fun ω ↦ privateSurrogateGrad H DH grad_Φ (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)) σ B)
    (hStep_meas : ∀ k : Fin (K + 1),
      StronglyMeasurable[mΩ] (fun ω ↦
        stepComp t k ω (H k (efvflParam H x₀ η initComp gTilde stepComp (t + 1) ω k) -
          efvflSurrogate H x₀ η initComp gTilde stepComp t ω k)))
    (hStep_comp : ∀ k : Fin (K + 1),
      Optimization.IsCondContractiveCompressor
        (efvflPostStepSigma H x₀ η initComp gTilde stepComp t) ℙ (stepComp t k) α)
    {ε : ℝ} (hε : 0 < ε) :
    ∫ ω, totalDistortion H (efvflParam H x₀ η initComp gTilde stepComp (t + 1) ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp (t + 1) ω) ∂ℙ ≤
      (1 - α) * (1 + ε) *
          (∫ ω, totalDistortion H (efvflParam H x₀ η initComp gTilde stepComp t ω)
            (efvflSurrogate H x₀ η initComp gTilde stepComp t ω) ∂ℙ) +
        (1 - α) * (1 + ε⁻¹) * η ^ 2 * H_bound ^ 2 *
          ((∫ ω, ‖privateSurrogateGrad H DH grad_Φ
              (efvflParam H x₀ η initComp gTilde stepComp t ω)
              (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)‖ ^ 2 ∂ℙ) +
            σ ^ 2 / (B : ℝ)) :=
  recursive_distortion_bound hα hH x₀ initComp gTilde stepComp (privateSurrogateGrad H DH grad_Φ)
    hx_sm hG_sm hxt_mem hGt_mem
    (stronglyMeasurable_privateSurrogateGrad_comp hΦ hH
      (stronglyMeasurable_efvflParam_sigma H x₀ η initComp gTilde stepComp le_rfl)
      (stronglyMeasurable_efvflSurrogate_sigma H x₀ η initComp gTilde stepComp le_rfl))
    (memLp_privateSurrogateGrad_comp hΦ hH (hx_sm t le_rfl) hxt_mem (hG_sm t le_rfl) hGt_mem)
    hunb hvar hStep_meas hStep_comp hε

end RecursiveDistortion

/-! ### One-step expected smoothness descent and Polyak-Łojasiewicz Lyapunov potential -/

section SmoothnessDescent

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {K N : ℕ} {d E : Fin (K + 1) → ℕ}

/-- General one-step expected smoothness descent parametric in the surrogate update field `gFull`
and offset factor `M_off` (covering $M_{\mathrm{off}} = K$ for public labels and
$M_{\mathrm{off}} = K + 1$ for private labels):
$\mathbb{E} f(\bm{x}^{t+1}) - \mathbb{E} f(\bm{x}^t) \le
-\frac{\eta}{2} \mathbb{E}\|\nabla f(\bm{x}^t)\|^2 -
\frac{\eta}{2}(1 - \eta L) \mathbb{E}\|\bm{g}^t\|^2 +
\frac{\eta M_{\mathrm{off}} H_{\mathrm{bound}}^2 L^2}{2} \mathbb{E} D^{(t)} +
\frac{\eta^2 L \sigma^2}{2 B}$. -/
theorem expected_smoothness_descent_step
    {ℙ : Measure[mΩ] Ω} [IsProbabilityMeasure ℙ]
    {f : ParamSpace K d → ℝ} {grad_f : ParamSpace K d → ParamSpace K d}
    {H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k)}
    {DH : ∀ k : Fin (K + 1), ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] BlockEmbed N (E k))}
    {L H_bound M_off η σ : ℝ} {B : ℕ}
    (hf : TauCeti.HasLipschitzGrad L f grad_f)
    (hH : ∀ k : Fin (K + 1), HasBoundedTensorDeriv (H k) (DH k) H_bound)
    (hη : 0 ≤ η)
    (x₀ : ParamSpace K d)
    (initComp : ∀ k : Fin (K + 1), Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (gTilde : ℕ → Ω → ParamSpace K d → JointEmbed K N E → ParamSpace K d)
    (stepComp : ℕ → ∀ k : Fin (K + 1), Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (gFull : ParamSpace K d → JointEmbed K N E → ParamSpace K d)
    (hoffset : ∀ x G,
      ‖gFull x G - grad_f x‖ ^ 2 ≤ M_off * H_bound ^ 2 * L ^ 2 * totalDistortion H x G)
    {t : ℕ}
    (hx_sm : ∀ s ≤ t, StronglyMeasurable[mΩ] (efvflParam H x₀ η initComp gTilde stepComp s))
    (hG_sm : ∀ s ≤ t, StronglyMeasurable[mΩ] (efvflSurrogate H x₀ η initComp gTilde stepComp s))
    (hxt_mem : MemLp (efvflParam H x₀ η initComp gTilde stepComp t) 2 ℙ)
    (hGt_mem : MemLp (efvflSurrogate H x₀ η initComp gTilde stepComp t) 2 ℙ)
    (hgFull_sm : StronglyMeasurable[efvflSigma H x₀ η initComp gTilde stepComp t]
      (fun ω ↦ gFull (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)))
    (hgFull_mem : MemLp (fun ω ↦ gFull (efvflParam H x₀ η initComp gTilde stepComp t ω)
      (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)) 2 ℙ)
    (hunb : IsUnbiasedUpdate ℙ (efvflSigma H x₀ η initComp gTilde stepComp t)
      (fun ω ↦ gTilde t ω (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω))
      (fun ω ↦ gFull (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)))
    (hvar : HasBoundedUpdateVar ℙ (efvflSigma H x₀ η initComp gTilde stepComp t)
      (fun ω ↦ gTilde t ω (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω))
      (fun ω ↦ gFull (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)) σ B) :
    (∫ ω, f (efvflParam H x₀ η initComp gTilde stepComp (t + 1) ω) ∂ℙ) -
        (∫ ω, f (efvflParam H x₀ η initComp gTilde stepComp t ω) ∂ℙ) ≤
      -(η / 2) * (∫ ω, ‖grad_f (efvflParam H x₀ η initComp gTilde stepComp t ω)‖ ^ 2 ∂ℙ) -
        (η / 2) * (1 - η * L) *
          (∫ ω, ‖gFull (efvflParam H x₀ η initComp gTilde stepComp t ω)
            (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)‖ ^ 2 ∂ℙ) +
        (η * M_off * H_bound ^ 2 * L ^ 2 / 2) *
          (∫ ω, totalDistortion H (efvflParam H x₀ η initComp gTilde stepComp t ω)
            (efvflSurrogate H x₀ η initComp gTilde stepComp t ω) ∂ℙ) +
        η ^ 2 * L * σ ^ 2 / (2 * (B : ℝ)) := by
  let xt := efvflParam H x₀ η initComp gTilde stepComp t
  let Gt := efvflSurrogate H x₀ η initComp gTilde stepComp t
  let xNext := efvflParam H x₀ η initComp gTilde stepComp (t + 1)
  let gHat : Ω → ParamSpace K d := fun ω ↦ gTilde t ω (xt ω) (Gt ω)
  let gDet : Ω → ParamSpace K d := fun ω ↦ gFull (xt ω) (Gt ω)
  let 𝒢 := efvflSigma H x₀ η initComp gTilde stepComp t
  rcases isUnbiasedUpdate_iff.mp hunb with ⟨hgHat_sm, hgHat_mem, _⟩
  have hL : 0 ≤ L := hf.nonneg
  have h𝒢_le : 𝒢 ≤ mΩ := efvflSigma_le hx_sm hG_sm
  have hxNext_eq : xNext = fun ω ↦ xt ω - η • gHat ω := by
    funext ω
    exact efvflParam_succ H x₀ η initComp gTilde stepComp t ω
  have hxNext_sm : StronglyMeasurable[mΩ] xNext := by
    rw [hxNext_eq]
    exact (hx_sm t le_rfl).sub (hgHat_sm.const_smul η)
  have hxNext_mem : MemLp xNext 2 ℙ := by
    rw [hxNext_eq]
    exact hxt_mem.sub (hgHat_mem.const_smul η)
  rcases integrable_obj_and_memLp_grad_of_smooth hf (hx_sm t le_rfl) hxt_mem with
    ⟨hf_xt_int, hgrad_xt_mem, hgrad_xt_sq_int⟩
  rcases integrable_obj_and_memLp_grad_of_smooth hf hxNext_sm hxNext_mem with
    ⟨hf_xNext_int, _, _⟩
  have hDt_int : Integrable (fun ω ↦ totalDistortion H (xt ω) (Gt ω)) ℙ :=
    (integrable_totalDistortion_of_memLp hH (hx_sm t le_rfl) hxt_mem hGt_mem).2
  have hgHat_sq_int : Integrable (fun ω ↦ ‖gHat ω‖ ^ 2) ℙ :=
    (memLp_two_iff_integrable_sq_norm hgHat_sm.aestronglyMeasurable).mp hgHat_mem
  have hgDet_sq_int : Integrable (fun ω ↦ ‖gDet ω‖ ^ 2) ℙ :=
    (memLp_two_iff_integrable_sq_norm (hgFull_sm.mono h𝒢_le).aestronglyMeasurable).mp hgFull_mem
  have hinner_hat_int : Integrable (fun ω ↦ ⟪grad_f (xt ω), gHat ω⟫) ℙ :=
    @MemLp.integrable_inner _ ℝ _ mΩ ℙ _ _ _ _ _ hgrad_xt_mem hgHat_mem
  have hoff_mem : MemLp (fun ω ↦ gDet ω - grad_f (xt ω)) 2 ℙ := hgFull_mem.sub hgrad_xt_mem
  have hoff_sq_int : Integrable (fun ω ↦ ‖gDet ω - grad_f (xt ω)‖ ^ 2) ℙ :=
    (memLp_two_iff_integrable_sq_norm hoff_mem.aestronglyMeasurable).mp hoff_mem
  have hpt : ∀ ω : Ω,
      f (xNext ω) - f (xt ω) ≤
        -η * ⟪grad_f (xt ω), gHat ω⟫ + (η ^ 2 * L / 2) * ‖gHat ω‖ ^ 2 := by
    intro ω
    have hq := hf.apply_le_add_inner_add_div_norm_sq (xt ω) (xNext ω)
    have hdiff : xNext ω - xt ω = -(η • gHat ω) := by
      rw [congr_fun hxNext_eq ω]
      abel
    have hin : ⟪grad_f (xt ω), xNext ω - xt ω⟫ = -η * ⟪grad_f (xt ω), gHat ω⟫ := by
      rw [hdiff, inner_neg_right, inner_smul_right]
      ring
    have hnsq : L / 2 * ‖xNext ω - xt ω‖ ^ 2 = (η ^ 2 * L / 2) * ‖gHat ω‖ ^ 2 := by
      rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    linarith
  have hint_step1 :
      (∫ ω, f (xNext ω) ∂ℙ) - (∫ ω, f (xt ω) ∂ℙ) ≤
        -η * (∫ ω, ⟪grad_f (xt ω), gHat ω⟫ ∂ℙ) +
          (η ^ 2 * L / 2) * (∫ ω, ‖gHat ω‖ ^ 2 ∂ℙ) := by
    rw [← integral_sub hf_xNext_int hf_xt_int]
    have hrhs_int : Integrable
        (fun ω ↦ -η * ⟪grad_f (xt ω), gHat ω⟫ + (η ^ 2 * L / 2) * ‖gHat ω‖ ^ 2) ℙ :=
      (hinner_hat_int.const_mul (-η)).add (hgHat_sq_int.const_mul (η ^ 2 * L / 2))
    calc
      ∫ ω, (f (xNext ω) - f (xt ω)) ∂ℙ
        ≤ ∫ ω, (-η * ⟪grad_f (xt ω), gHat ω⟫ + (η ^ 2 * L / 2) * ‖gHat ω‖ ^ 2) ∂ℙ :=
          integral_mono_ae (hf_xNext_int.sub hf_xt_int) hrhs_int (ae_of_all _ hpt)
      _ = -η * (∫ ω, ⟪grad_f (xt ω), gHat ω⟫ ∂ℙ) +
            (η ^ 2 * L / 2) * (∫ ω, ‖gHat ω‖ ^ 2 ∂ℙ) := by
          rw [integral_add (hinner_hat_int.const_mul _) (hgHat_sq_int.const_mul _),
            integral_const_mul, integral_const_mul]
  have hgrad_xt_sm_sigma : StronglyMeasurable[𝒢] (fun ω ↦ grad_f (xt ω)) :=
    hf.continuous_grad.comp_stronglyMeasurable
      (stronglyMeasurable_efvflParam_sigma H x₀ η initComp gTilde stepComp le_rfl)
  have hin_eq : ∫ ω, ⟪grad_f (xt ω), gHat ω⟫ ∂ℙ = ∫ ω, ⟪grad_f (xt ω), gDet ω⟫ ∂ℙ :=
    integral_inner_eq_of_isUnbiasedUpdate h𝒢_le hgrad_xt_sm_sigma hgrad_xt_mem hunb
  have hgHat_var := integral_norm_sq_le_of_unbiased_boundedVar h𝒢_le hgFull_sm hgFull_mem hunb hvar
  have hpolar :
      ∫ ω, ⟪grad_f (xt ω), gDet ω⟫ ∂ℙ =
        (1 / 2 : ℝ) *
          ((∫ ω, ‖grad_f (xt ω)‖ ^ 2 ∂ℙ) + (∫ ω, ‖gDet ω‖ ^ 2 ∂ℙ) -
            ∫ ω, ‖gDet ω - grad_f (xt ω)‖ ^ 2 ∂ℙ) := by
    have hpt_pol : ∀ ω : Ω,
        ⟪grad_f (xt ω), gDet ω⟫ =
          (1 / 2 : ℝ) * (‖grad_f (xt ω)‖ ^ 2 + ‖gDet ω‖ ^ 2 - ‖gDet ω - grad_f (xt ω)‖ ^ 2) := by
      intro ω
      have hsub := norm_sub_sq_real (gDet ω) (grad_f (xt ω))
      rw [real_inner_comm] at hsub
      linarith
    have hgrad_sq_xt : Integrable (fun ω ↦ ‖grad_f (xt ω)‖ ^ 2) ℙ := hgrad_xt_sq_int
    have hsum_sq_int : Integrable (fun ω ↦ ‖grad_f (xt ω)‖ ^ 2 + ‖gDet ω‖ ^ 2) ℙ :=
      hgrad_sq_xt.add hgDet_sq_int
    calc
      ∫ ω, ⟪grad_f (xt ω), gDet ω⟫ ∂ℙ
        = ∫ ω, (1 / 2 : ℝ) *
            (‖grad_f (xt ω)‖ ^ 2 + ‖gDet ω‖ ^ 2 - ‖gDet ω - grad_f (xt ω)‖ ^ 2) ∂ℙ :=
          integral_congr_ae (ae_of_all _ hpt_pol)
      _ = (1 / 2 : ℝ) *
            ∫ ω, (‖grad_f (xt ω)‖ ^ 2 + ‖gDet ω‖ ^ 2 - ‖gDet ω - grad_f (xt ω)‖ ^ 2) ∂ℙ :=
          integral_const_mul _ _
      _ = (1 / 2 : ℝ) *
            ((∫ ω, ‖grad_f (xt ω)‖ ^ 2 ∂ℙ) + (∫ ω, ‖gDet ω‖ ^ 2 ∂ℙ) -
              ∫ ω, ‖gDet ω - grad_f (xt ω)‖ ^ 2 ∂ℙ) := by
          rw [integral_sub hsum_sq_int hoff_sq_int, integral_add hgrad_sq_xt hgDet_sq_int]
  have hoff_int_le :
      ∫ ω, ‖gDet ω - grad_f (xt ω)‖ ^ 2 ∂ℙ ≤
        M_off * H_bound ^ 2 * L ^ 2 * ∫ ω, totalDistortion H (xt ω) (Gt ω) ∂ℙ := by
    rw [← integral_const_mul]
    exact integral_mono_ae hoff_sq_int (hDt_int.const_mul _)
      (ae_of_all _ fun ω ↦ hoffset (xt ω) (Gt ω))
  have hvar_scaled :
      (η ^ 2 * L / 2) * (∫ ω, ‖gHat ω‖ ^ 2 ∂ℙ) ≤
        (η ^ 2 * L / 2) * ((∫ ω, ‖gDet ω‖ ^ 2 ∂ℙ) + σ ^ 2 / (B : ℝ)) :=
    mul_le_mul_of_nonneg_left hgHat_var (by positivity)
  have hoff_scaled :
      (η / 2) * (∫ ω, ‖gDet ω - grad_f (xt ω)‖ ^ 2 ∂ℙ) ≤
        (η / 2) * (M_off * H_bound ^ 2 * L ^ 2 * ∫ ω, totalDistortion H (xt ω) (Gt ω) ∂ℙ) :=
    mul_le_mul_of_nonneg_left hoff_int_le (by linarith)
  have halg :
      -η * ((1 / 2 : ℝ) *
          ((∫ ω, ‖grad_f (xt ω)‖ ^ 2 ∂ℙ) + (∫ ω, ‖gDet ω‖ ^ 2 ∂ℙ) -
            ∫ ω, ‖gDet ω - grad_f (xt ω)‖ ^ 2 ∂ℙ)) +
        (η ^ 2 * L / 2) * ((∫ ω, ‖gDet ω‖ ^ 2 ∂ℙ) + σ ^ 2 / (B : ℝ)) =
      -(η / 2) * (∫ ω, ‖grad_f (xt ω)‖ ^ 2 ∂ℙ) -
        (η / 2) * (1 - η * L) * (∫ ω, ‖gDet ω‖ ^ 2 ∂ℙ) +
        (η / 2) * (∫ ω, ‖gDet ω - grad_f (xt ω)‖ ^ 2 ∂ℙ) +
        η ^ 2 * L * σ ^ 2 / (2 * (B : ℝ)) := by
    ring
  rw [hin_eq, hpolar] at hint_step1
  linarith

/-- One-step expected smoothness descent for Algorithm 1 (public labels), automatically
identifying `grad_f = exactGrad H DH grad_Φ` from the VFL composition $f(\bm{z}) =
\Phi(\bm{H}(\bm{z}))$. -/
theorem expected_smoothness_descent_public
    {ℙ : Measure[mΩ] Ω} [IsProbabilityMeasure ℙ]
    {f : ParamSpace K d → ℝ} {grad_f : ParamSpace K d → ParamSpace K d}
    {Φ : JointEmbed K N E → ℝ} {grad_Φ : JointEmbed K N E → JointEmbed K N E}
    {H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k)}
    {DH : ∀ k : Fin (K + 1), ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] BlockEmbed N (E k))}
    {L H_bound η σ : ℝ} {B : ℕ}
    (hf : TauCeti.HasLipschitzGrad L f grad_f)
    (hΦ : TauCeti.HasLipschitzGrad L Φ grad_Φ)
    (hH : ∀ k : Fin (K + 1), HasBoundedTensorDeriv (H k) (DH k) H_bound)
    (hf_eq : f = fun z ↦ Φ (jointMap H z))
    (hη : 0 ≤ η)
    (x₀ : ParamSpace K d)
    (initComp : ∀ k : Fin (K + 1), Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (gTilde : ℕ → Ω → ParamSpace K d → JointEmbed K N E → ParamSpace K d)
    (stepComp : ℕ → ∀ k : Fin (K + 1), Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    {t : ℕ}
    (hx_sm : ∀ s ≤ t, StronglyMeasurable[mΩ] (efvflParam H x₀ η initComp gTilde stepComp s))
    (hG_sm : ∀ s ≤ t, StronglyMeasurable[mΩ] (efvflSurrogate H x₀ η initComp gTilde stepComp s))
    (hxt_mem : MemLp (efvflParam H x₀ η initComp gTilde stepComp t) 2 ℙ)
    (hGt_mem : MemLp (efvflSurrogate H x₀ η initComp gTilde stepComp t) 2 ℙ)
    (hunb : IsUnbiasedUpdate ℙ (efvflSigma H x₀ η initComp gTilde stepComp t)
      (fun ω ↦ gTilde t ω (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω))
      (fun ω ↦ surrogateGrad H DH grad_Φ (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)))
    (hvar : HasBoundedUpdateVar ℙ (efvflSigma H x₀ η initComp gTilde stepComp t)
      (fun ω ↦ gTilde t ω (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω))
      (fun ω ↦ surrogateGrad H DH grad_Φ (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)) σ B) :
    (∫ ω, f (efvflParam H x₀ η initComp gTilde stepComp (t + 1) ω) ∂ℙ) -
        (∫ ω, f (efvflParam H x₀ η initComp gTilde stepComp t ω) ∂ℙ) ≤
      -(η / 2) * (∫ ω, ‖grad_f (efvflParam H x₀ η initComp gTilde stepComp t ω)‖ ^ 2 ∂ℙ) -
        (η / 2) * (1 - η * L) *
          (∫ ω, ‖surrogateGrad H DH grad_Φ
            (efvflParam H x₀ η initComp gTilde stepComp t ω)
            (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)‖ ^ 2 ∂ℙ) +
        (η * (K : ℝ) * H_bound ^ 2 * L ^ 2 / 2) *
          (∫ ω, totalDistortion H (efvflParam H x₀ η initComp gTilde stepComp t ω)
            (efvflSurrogate H x₀ η initComp gTilde stepComp t ω) ∂ℙ) +
        η ^ 2 * L * σ ^ 2 / (2 * (B : ℝ)) := by
  refine expected_smoothness_descent_step hf hH hη x₀ initComp gTilde stepComp
    (surrogateGrad H DH grad_Φ) (fun x G ↦ ?_) hx_sm hG_sm hxt_mem hGt_mem
    (stronglyMeasurable_surrogateGrad_comp hΦ hH
      (stronglyMeasurable_efvflParam_sigma H x₀ η initComp gTilde stepComp le_rfl)
      (stronglyMeasurable_efvflSurrogate_sigma H x₀ η initComp gTilde stepComp le_rfl))
    (memLp_surrogateGrad_comp hΦ hH (hx_sm t le_rfl) hxt_mem (hG_sm t le_rfl) hGt_mem)
    hunb hvar
  rw [grad_eq_exactGrad_of_comp hf hΦ hH hf_eq x]
  exact surrogate_offset_bound hΦ hH x G

/-- One-step expected smoothness descent for Algorithm 2 (private labels), with offset constant
$K + 1$. -/
theorem expected_smoothness_descent_private
    {ℙ : Measure[mΩ] Ω} [IsProbabilityMeasure ℙ]
    {f : ParamSpace K d → ℝ} {grad_f : ParamSpace K d → ParamSpace K d}
    {Φ : JointEmbed K N E → ℝ} {grad_Φ : JointEmbed K N E → JointEmbed K N E}
    {H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k)}
    {DH : ∀ k : Fin (K + 1), ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] BlockEmbed N (E k))}
    {L H_bound η σ : ℝ} {B : ℕ}
    (hf : TauCeti.HasLipschitzGrad L f grad_f)
    (hΦ : TauCeti.HasLipschitzGrad L Φ grad_Φ)
    (hH : ∀ k : Fin (K + 1), HasBoundedTensorDeriv (H k) (DH k) H_bound)
    (hf_eq : f = fun z ↦ Φ (jointMap H z))
    (hη : 0 ≤ η)
    (x₀ : ParamSpace K d)
    (initComp : ∀ k : Fin (K + 1), Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (gTilde : ℕ → Ω → ParamSpace K d → JointEmbed K N E → ParamSpace K d)
    (stepComp : ℕ → ∀ k : Fin (K + 1), Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    {t : ℕ}
    (hx_sm : ∀ s ≤ t, StronglyMeasurable[mΩ] (efvflParam H x₀ η initComp gTilde stepComp s))
    (hG_sm : ∀ s ≤ t, StronglyMeasurable[mΩ] (efvflSurrogate H x₀ η initComp gTilde stepComp s))
    (hxt_mem : MemLp (efvflParam H x₀ η initComp gTilde stepComp t) 2 ℙ)
    (hGt_mem : MemLp (efvflSurrogate H x₀ η initComp gTilde stepComp t) 2 ℙ)
    (hunb : IsUnbiasedUpdate ℙ (efvflSigma H x₀ η initComp gTilde stepComp t)
      (fun ω ↦ gTilde t ω (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω))
      (fun ω ↦ privateSurrogateGrad H DH grad_Φ (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)))
    (hvar : HasBoundedUpdateVar ℙ (efvflSigma H x₀ η initComp gTilde stepComp t)
      (fun ω ↦ gTilde t ω (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω))
      (fun ω ↦ privateSurrogateGrad H DH grad_Φ (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)) σ B) :
    (∫ ω, f (efvflParam H x₀ η initComp gTilde stepComp (t + 1) ω) ∂ℙ) -
        (∫ ω, f (efvflParam H x₀ η initComp gTilde stepComp t ω) ∂ℙ) ≤
      -(η / 2) * (∫ ω, ‖grad_f (efvflParam H x₀ η initComp gTilde stepComp t ω)‖ ^ 2 ∂ℙ) -
        (η / 2) * (1 - η * L) *
          (∫ ω, ‖privateSurrogateGrad H DH grad_Φ
            (efvflParam H x₀ η initComp gTilde stepComp t ω)
            (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)‖ ^ 2 ∂ℙ) +
        (η * ((K + 1 : ℕ) : ℝ) * H_bound ^ 2 * L ^ 2 / 2) *
          (∫ ω, totalDistortion H (efvflParam H x₀ η initComp gTilde stepComp t ω)
            (efvflSurrogate H x₀ η initComp gTilde stepComp t ω) ∂ℙ) +
        η ^ 2 * L * σ ^ 2 / (2 * (B : ℝ)) := by
  refine expected_smoothness_descent_step hf hH hη x₀ initComp gTilde stepComp
    (privateSurrogateGrad H DH grad_Φ) (fun x G ↦ ?_) hx_sm hG_sm hxt_mem hGt_mem
    (stronglyMeasurable_privateSurrogateGrad_comp hΦ hH
      (stronglyMeasurable_efvflParam_sigma H x₀ η initComp gTilde stepComp le_rfl)
      (stronglyMeasurable_efvflSurrogate_sigma H x₀ η initComp gTilde stepComp le_rfl))
    (memLp_privateSurrogateGrad_comp hΦ hH (hx_sm t le_rfl) hxt_mem (hG_sm t le_rfl) hGt_mem)
    hunb hvar
  rw [grad_eq_exactGrad_of_comp hf hΦ hH hf_eq x]
  exact private_surrogate_offset_bound hΦ hH x G

/-- Polyak-Łojasiewicz Lyapunov potential
$V = \mathbb{E} f(\bm{x}) - f^\star + c \, \mathbb{E} D$ combining expected objective suboptimality
and $c$-weighted expected total compression distortion. -/
noncomputable def lyapunovVal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℙ : Measure[mΩ] Ω) (f : ParamSpace K d → ℝ) (fStar c : ℝ)
    (H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k))
    (x : Ω → ParamSpace K d) (G : Ω → JointEmbed K N E) : ℝ :=
  (∫ ω, f (x ω) ∂ℙ) - fStar + c * ∫ ω, totalDistortion H (x ω) (G ω) ∂ℙ

theorem lyapunovVal_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℙ : Measure[mΩ] Ω) (f : ParamSpace K d → ℝ) (fStar c : ℝ)
    (H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k)) :
    lyapunovVal ℙ f fStar c H =
      fun x G ↦ (∫ ω, f (x ω) ∂ℙ) - fStar + c * ∫ ω, totalDistortion H (x ω) (G ω) ∂ℙ := by
  rfl

@[simp, grind =]
theorem lyapunovVal_apply {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℙ : Measure[mΩ] Ω) (f : ParamSpace K d → ℝ) (fStar c : ℝ)
    (H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k))
    (x : Ω → ParamSpace K d) (G : Ω → JointEmbed K N E) :
    lyapunovVal ℙ f fStar c H x G =
      (∫ ω, f (x ω) ∂ℙ) - fStar + c * ∫ ω, totalDistortion H (x ω) (G ω) ∂ℙ := by
  rfl

end SmoothnessDescent

end Papers.arxiv_2406_14420
