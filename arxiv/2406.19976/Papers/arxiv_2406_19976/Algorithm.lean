/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Pan, Dylan Zhang, Hanning Zhang,
   Xingyuan Pan, Minrui Xu, Jipeng Zhang, Renjie Pi, Xiaoyu Wang, Tong Zhang, "ScaleBiO:
   Scalable Bilevel Optimization for LLM Data Reweighting", arXiv:2406.19976 (v2),
   https://arxiv.org/abs/2406.19976. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_19976.Defs
public import Papers.arxiv_2406_19976.BlockCoordinate
public import Mathlib.Probability.Process.Adapted

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.L2Space

/-!
# ScaleBiO Algorithm 1 and Step-Wise Conditional Moment Bounds

Stochastic bilevel minimax iterates of Algorithm 1 on a filtered probability space, minimax outer
gradient second-moment bounds under independent and shared training minibatches, and step-wise
conditional first- and second-moment bounds for `λ_k`, `u_k`, and `w_k`.

## Main declarations

* `Papers.arxiv_2406_19976.condExp_minimax_lamGrad_var_le`,
  `Papers.arxiv_2406_19976.condExp_minimax_lamGrad_var_le_sharedBatch`:
  second-moment bounds for stochastic minimax outer gradients under independent and shared
  training minibatches.
* `Papers.arxiv_2406_19976.ScaleBiOIterate`: Algorithm 1 trajectory structure and its conditional
  first- and second-moment step lemmas (`condExp_lamGrad_ae_eq`, `condExp_norm_lamGrad_sq_ae_le`,
  `condExp_uUpdate_ae_eq`, `condExp_uUpdate_inner_ae_eq`, `condExp_norm_uUpdate_sq_ae_le`,
  `condExp_wUpdate_inner_ae_eq`, `condExp_norm_wUpdate_sq_ae_le`).

## Source correspondence

From `acl_latex.tex` (`arXiv:2406.19976v2`):

* Algorithm 1 (`acl_latex.tex:294-314`): `ScaleBiOIterate`.
* Appendix D (`acl_latex.tex:797-829`, `868-888`, `923-925`): outer gradient variance decomposition
  and step moment bounds for `(λ_k, u_k, w_k)`. See `README.md` (`## Formalization Notes`) for the
  shared-minibatch variance factor (`4 * α²` vs `2 * α²`).
-/

noncomputable section

public section

namespace Papers.arxiv_2406_19976

open MeasureTheory PaperLib.Optimization ProbabilityTheory
open scoped RealInnerProductSpace

section OuterGradVariance

private lemma condExp_minimax_lamGrad_of_noise {H₁ Ω : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hm : m ≤ mΩ) {α C : ℝ} {g_stoch g_true e₁ e₂w e₂u : Ω → H₁}
    (hg_true_meas : AEStronglyMeasurable[m] g_true μ) (hg_true_lp : MemLp g_true 2 μ)
    (he₁_lp : MemLp e₁ 2 μ) (he₂w_lp : MemLp e₂w 2 μ) (he₂u_lp : MemLp e₂u 2 μ)
    (hg_decomp : ∀ ω, g_stoch ω = g_true ω + (e₁ ω + α • (e₂w ω - e₂u ω)))
    (he₁_mean : μ[e₁ | m] =ᵐ[μ] 0)
    (he₂w_mean : μ[e₂w | m] =ᵐ[μ] 0)
    (he₂u_mean : μ[e₂u | m] =ᵐ[μ] 0)
    (herr_var : μ[fun ω ↦ ‖e₁ ω + α • (e₂w ω - e₂u ω)‖ ^ 2 | m] ≤ᵐ[μ] fun _ ↦ C) :
    μ[fun ω ↦ ‖g_stoch ω‖ ^ 2 | m] ≤ᵐ[μ] fun ω ↦ C + ‖g_true ω‖ ^ 2 := by
  let err : Ω → H₁ := e₁ + α • (e₂w - e₂u)
  have herr_lp : MemLp err 2 μ := he₁_lp.add ((he₂w_lp.sub he₂u_lp).const_smul α)
  have he₁_int := memLp_one_iff_integrable.1 (he₁_lp.mono_exponent one_le_two)
  have he₂w_int := memLp_one_iff_integrable.1 (he₂w_lp.mono_exponent one_le_two)
  have he₂u_int := memLp_one_iff_integrable.1 (he₂u_lp.mono_exponent one_le_two)
  have herr_zero : μ[err | m] =ᵐ[μ] 0 := by
    have hadd := condExp_add he₁_int ((he₂w_int.sub he₂u_int).smul α) m
    have hsmul := condExp_smul (μ := μ) α (e₂w - e₂u) m
    have hsub := condExp_sub he₂w_int he₂u_int m
    filter_upwards [hadd, hsmul, hsub, he₁_mean, he₂w_mean, he₂u_mean] with
      ω hω₁ hω₂ hω₃ h₁ h₂ h₃
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply] at hω₁ hω₂ hω₃
    change μ[e₁ + α • (e₂w - e₂u) | m] ω = (0 : H₁)
    rw [hω₁, hω₂, hω₃, h₁, h₂, h₃, Pi.zero_apply, sub_self, smul_zero, add_zero]
  have hsplit := condExp_norm_add_sq_of_condExp_eq_zero hm hg_true_meas hg_true_lp herr_lp herr_zero
  have hfun : (fun ω ↦ ‖g_stoch ω‖ ^ 2) = fun ω ↦ ‖g_true ω + err ω‖ ^ 2 := by
    ext ω
    rw [hg_decomp ω]
    rfl
  rw [hfun]
  filter_upwards [hsplit, herr_var] with ω hω₁ hω₂
  rw [hω₁]
  have hle : μ[fun ω' ↦ ‖err ω'‖ ^ 2 | m] ω ≤ C := hω₂
  linarith

/-- Conditional second-moment bound for a stochastic minimax outer gradient with pairwise
uncorrelated error terms: `𝔼[‖g_stoch‖^2 | m] ≤ (σ₁² + 2 α² σ₂²) / B + ‖g_true‖^2`. -/
theorem condExp_minimax_lamGrad_var_le {H₁ Ω : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hm : m ≤ mΩ) {B : ℕ} {α σ₁ σ₂ : ℝ} {g_stoch g_true e₁ e₂w e₂u : Ω → H₁}
    (hg_true_meas : AEStronglyMeasurable[m] g_true μ) (hg_true_lp : MemLp g_true 2 μ)
    (he₁_lp : MemLp e₁ 2 μ) (he₂w_lp : MemLp e₂w 2 μ) (he₂u_lp : MemLp e₂u 2 μ)
    (hg_decomp : ∀ ω, g_stoch ω = g_true ω + (e₁ ω + α • (e₂w ω - e₂u ω)))
    (he₁_mean : μ[e₁ | m] =ᵐ[μ] 0)
    (he₂w_mean : μ[e₂w | m] =ᵐ[μ] 0)
    (he₂u_mean : μ[e₂u | m] =ᵐ[μ] 0)
    (he₁_var : μ[fun ω ↦ ‖e₁ ω‖ ^ 2 | m] ≤ᵐ[μ] fun _ ↦ σ₁ ^ 2 / (B : ℝ))
    (he₂w_var : μ[fun ω ↦ ‖e₂w ω‖ ^ 2 | m] ≤ᵐ[μ] fun _ ↦ σ₂ ^ 2 / (B : ℝ))
    (he₂u_var : μ[fun ω ↦ ‖e₂u ω‖ ^ 2 | m] ≤ᵐ[μ] fun _ ↦ σ₂ ^ 2 / (B : ℝ))
    (h1w : μ[fun ω ↦ ⟪e₁ ω, e₂w ω⟫ | m] =ᵐ[μ] 0)
    (h1u : μ[fun ω ↦ ⟪e₁ ω, e₂u ω⟫ | m] =ᵐ[μ] 0)
    (h2wu : μ[fun ω ↦ ⟪e₂w ω, e₂u ω⟫ | m] =ᵐ[μ] 0) :
    μ[fun ω ↦ ‖g_stoch ω‖ ^ 2 | m] ≤ᵐ[μ]
      fun ω ↦ (σ₁ ^ 2 + 2 * α ^ 2 * σ₂ ^ 2) / (B : ℝ) + ‖g_true ω‖ ^ 2 :=
  condExp_minimax_lamGrad_of_noise hm hg_true_meas hg_true_lp he₁_lp he₂w_lp he₂u_lp
    hg_decomp he₁_mean he₂w_mean he₂u_mean
    (condExp_minimax_noise_sq_le he₁_lp he₂w_lp he₂u_lp
      he₁_var he₂w_var he₂u_var h1w h1u h2wu)

/-- Shared-batch analogue of `condExp_minimax_lamGrad_var_le` giving the variance bound
`(σ₁² + 4 * α² * σ₂²) / B + ‖g_true‖^2` when `e₂w` and `e₂u` may be correlated. -/
theorem condExp_minimax_lamGrad_var_le_sharedBatch {H₁ Ω : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hm : m ≤ mΩ) {B : ℕ} {α σ₁ σ₂ : ℝ} {g_stoch g_true e₁ e₂w e₂u : Ω → H₁}
    (hg_true_meas : AEStronglyMeasurable[m] g_true μ) (hg_true_lp : MemLp g_true 2 μ)
    (he₁_lp : MemLp e₁ 2 μ) (he₂w_lp : MemLp e₂w 2 μ) (he₂u_lp : MemLp e₂u 2 μ)
    (hg_decomp : ∀ ω, g_stoch ω = g_true ω + (e₁ ω + α • (e₂w ω - e₂u ω)))
    (he₁_mean : μ[e₁ | m] =ᵐ[μ] 0)
    (he₂w_mean : μ[e₂w | m] =ᵐ[μ] 0)
    (he₂u_mean : μ[e₂u | m] =ᵐ[μ] 0)
    (he₁_var : μ[fun ω ↦ ‖e₁ ω‖ ^ 2 | m] ≤ᵐ[μ] fun _ ↦ σ₁ ^ 2 / (B : ℝ))
    (he₂w_var : μ[fun ω ↦ ‖e₂w ω‖ ^ 2 | m] ≤ᵐ[μ] fun _ ↦ σ₂ ^ 2 / (B : ℝ))
    (he₂u_var : μ[fun ω ↦ ‖e₂u ω‖ ^ 2 | m] ≤ᵐ[μ] fun _ ↦ σ₂ ^ 2 / (B : ℝ))
    (h1w : μ[fun ω ↦ ⟪e₁ ω, e₂w ω⟫ | m] =ᵐ[μ] 0)
    (h1u : μ[fun ω ↦ ⟪e₁ ω, e₂u ω⟫ | m] =ᵐ[μ] 0) :
    μ[fun ω ↦ ‖g_stoch ω‖ ^ 2 | m] ≤ᵐ[μ]
      fun ω ↦ (σ₁ ^ 2 + 4 * α ^ 2 * σ₂ ^ 2) / (B : ℝ) + ‖g_true ω‖ ^ 2 :=
  condExp_minimax_lamGrad_of_noise hm hg_true_meas hg_true_lp he₁_lp he₂w_lp he₂u_lp
    hg_decomp he₁_mean he₂w_mean he₂u_mean
    (condExp_minimax_noise_sq_le_sharedBatch he₁_lp he₂w_lp he₂u_lp
      he₁_var he₂w_var he₂u_var h1w h1u)

end OuterGradVariance

section ScaleBiOAlgorithm

/-- Algorithm 1 (`ScaleBiO` minimax stochastic block-coordinate SGD) iterate process on real
Hilbert spaces `H₁, H₂` over a filtered probability space `(Ω, mΩ, μ, ℱ)`. -/
structure ScaleBiOIterate
    {H₁ H₂ Ω : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (L₁ L₂ : H₁ → H₂ → ℝ)
    (J B : ℕ) (Bu Bw : Fin J → Type*)
    [∀ j, NormedAddCommGroup (Bu j)] [∀ j, InnerProductSpace ℝ (Bu j)]
    [∀ j, NormedAddCommGroup (Bw j)] [∀ j, InnerProductSpace ℝ (Bw j)] where
  /-- Positivity of the number of coordinate blocks `J`. -/
  hJ : 0 < J
  /-- Positivity of the minibatch size `B`. -/
  hB : 0 < B
  /-- Orthogonal block partition for the auxiliary inner variable `u`. -/
  partU : OrthogonalBlockPartition H₂ J Bu
  /-- Orthogonal block partition for the inner variable `w`. -/
  partW : OrthogonalBlockPartition H₂ J Bw
  /-- Step size for `u`. -/
  ηu : ℝ
  /-- Step size for `w`. -/
  ηw : ℝ
  /-- Step size for `λ`. -/
  ηLam : ℝ
  /-- Minimax penalty multiplier `α`. -/
  α : ℝ
  /-- Nonnegativity of `ηu`. -/
  hηu : 0 ≤ ηu
  /-- Nonnegativity of `ηw`. -/
  hηw : 0 ≤ ηw
  /-- Nonnegativity of `ηLam`. -/
  hηLam : 0 ≤ ηLam
  /-- Nonnegativity of `α`. -/
  hα : 0 ≤ α
  /-- Single-sample variance bound `σ₁` for validation gradients. -/
  σ₁ : ℝ
  /-- Single-sample variance bound `σ₂` for training gradients. -/
  σ₂ : ℝ
  /-- Nonnegativity of `σ₁`. -/
  hσ₁ : 0 ≤ σ₁
  /-- Nonnegativity of `σ₂`. -/
  hσ₂ : 0 ≤ σ₂
  /-- Outer variable iterates `λ_k`. -/
  lam : ℕ → Ω → H₁
  /-- Inner primal iterates `w_k`. -/
  w : ℕ → Ω → H₂
  /-- Inner auxiliary iterates `u_k`. -/
  u : ℕ → Ω → H₂
  /-- Randomly chosen block index `j_k` for `u`. -/
  jIdx : ℕ → Ω → Fin J
  /-- Randomly chosen block index `r_k` for `w`. -/
  rIdx : ℕ → Ω → Fin J
  /-- Intermediate `σ`-algebra including `ℱ_k` and step-`k` minibatch data `(D_tr^k, D_val^k)`. -/
  𝒢_data : ℕ → MeasurableSpace Ω
  /-- Step-`k` minibatch `σ`-algebra refines `ℱ_k`. -/
  gData_ge : ∀ k, ℱ k ≤ 𝒢_data k
  /-- Step-`k` minibatch `σ`-algebra is a sub-`σ`-algebra of `mΩ`. -/
  gData_le : ∀ k, 𝒢_data k ≤ mΩ
  /-- Stochastic partial gradient `∇_λ L₁(λ_k, w_k; D_val^k)`. -/
  g₁Fst : ℕ → Ω → H₁
  /-- Stochastic partial gradient `∇_w L₁(λ_k, w_k; D_val^k)`. -/
  g₁Snd : ℕ → Ω → H₂
  /-- Stochastic partial gradient `∇_λ L₂(λ_k, w_k; D_tr^k)`. -/
  g₂FstW : ℕ → Ω → H₁
  /-- Stochastic partial gradient `∇_w L₂(λ_k, w_k; D_tr^k)`. -/
  g₂SndW : ℕ → Ω → H₂
  /-- Stochastic partial gradient `∇_λ L₂(λ_k, u_k; D_tr^k)`. -/
  g₂FstU : ℕ → Ω → H₁
  /-- Stochastic partial gradient `∇_u L₂(λ_k, u_k; D_tr^k)`. -/
  g₂SndU : ℕ → Ω → H₂
  /-- Algorithm 1 block update recurrence for `u_{k+1}`. -/
  u_step : ∀ k ω, u (k + 1) ω =
    u k ω - (α * ηu) • partU.embed (jIdx k ω) (partU.proj (jIdx k ω) (g₂SndU k ω))
  /-- Algorithm 1 block update recurrence for `w_{k+1}`. -/
  w_step : ∀ k ω, w (k + 1) ω =
    w k ω - ηw • partW.embed (rIdx k ω)
      (partW.proj (rIdx k ω) (g₁Snd k ω + α • g₂SndW k ω))
  /-- Algorithm 1 full gradient update recurrence for `λ_{k+1}`. -/
  lam_step : ∀ k ω, lam (k + 1) ω =
    lam k ω - ηLam • (g₁Fst k ω + α • (g₂FstW k ω - g₂FstU k ω))
  /-- Adaptedness of `λ` to `ℱ`. -/
  lam_adapted : StronglyAdapted ℱ lam
  /-- Adaptedness of `w` to `ℱ`. -/
  w_adapted : StronglyAdapted ℱ w
  /-- Adaptedness of `u` to `ℱ`. -/
  u_adapted : StronglyAdapted ℱ u
  /-- Square-integrability of `λ_k`. -/
  lam_memLp : ∀ k, MemLp (lam k) 2 μ
  /-- Square-integrability of `w_k`. -/
  w_memLp : ∀ k, MemLp (w k) 2 μ
  /-- Square-integrability of `u_k`. -/
  u_memLp : ∀ k, MemLp (u k) 2 μ
  /-- Measurability of `g₁Fst k` with respect to `𝒢_data k`. -/
  g₁Fst_meas : ∀ k, StronglyMeasurable[𝒢_data k] (g₁Fst k)
  /-- Measurability of `g₁Snd k` with respect to `𝒢_data k`. -/
  g₁Snd_meas : ∀ k, StronglyMeasurable[𝒢_data k] (g₁Snd k)
  /-- Measurability of `g₂FstW k` with respect to `𝒢_data k`. -/
  g₂FstW_meas : ∀ k, StronglyMeasurable[𝒢_data k] (g₂FstW k)
  /-- Measurability of `g₂SndW k` with respect to `𝒢_data k`. -/
  g₂SndW_meas : ∀ k, StronglyMeasurable[𝒢_data k] (g₂SndW k)
  /-- Measurability of `g₂FstU k` with respect to `𝒢_data k`. -/
  g₂FstU_meas : ∀ k, StronglyMeasurable[𝒢_data k] (g₂FstU k)
  /-- Measurability of `g₂SndU k` with respect to `𝒢_data k`. -/
  g₂SndU_meas : ∀ k, StronglyMeasurable[𝒢_data k] (g₂SndU k)
  /-- Square-integrability of `g₁Fst k`. -/
  g₁Fst_memLp : ∀ k, MemLp (g₁Fst k) 2 μ
  /-- Square-integrability of `g₁Snd k`. -/
  g₁Snd_memLp : ∀ k, MemLp (g₁Snd k) 2 μ
  /-- Square-integrability of `g₂FstW k`. -/
  g₂FstW_memLp : ∀ k, MemLp (g₂FstW k) 2 μ
  /-- Square-integrability of `g₂SndW k`. -/
  g₂SndW_memLp : ∀ k, MemLp (g₂SndW k) 2 μ
  /-- Square-integrability of `g₂FstU k`. -/
  g₂FstU_memLp : ∀ k, MemLp (g₂FstU k) 2 μ
  /-- Square-integrability of `g₂SndU k`. -/
  g₂SndU_memLp : ∀ k, MemLp (g₂SndU k) 2 μ
  /-- Measurability of `jIdx k`. -/
  jIdx_meas : ∀ k, Measurable (jIdx k)
  /-- Measurability of `rIdx k`. -/
  rIdx_meas : ∀ k, Measurable (rIdx k)
  /-- Uniform law of `jIdx k` over `Fin J`. -/
  jIdx_unif : ∀ k (c : Fin J), μ.real {ω | jIdx k ω = c} = 1 / (J : ℝ)
  /-- Uniform law of `rIdx k` over `Fin J`. -/
  rIdx_unif : ∀ k (c : Fin J), μ.real {ω | rIdx k ω = c} = 1 / (J : ℝ)
  /-- Independence of `jIdx k` from `𝒢_data k`. -/
  jIdx_indep : ∀ k, Indep (MeasurableSpace.comap (jIdx k) ⊤) (𝒢_data k) μ
  /-- Independence of `rIdx k` from `𝒢_data k`. -/
  rIdx_indep : ∀ k, Indep (MeasurableSpace.comap (rIdx k) ⊤) (𝒢_data k) μ
  /-- Unbiasedness of `g₁Fst k` given `ℱ k`. -/
  g₁Fst_unbiased : ∀ k, μ[g₁Fst k | ℱ k] =ᵐ[μ] fun ω ↦ gradFst L₁ (lam k ω) (w k ω)
  /-- Unbiasedness of `g₁Snd k` given `ℱ k`. -/
  g₁Snd_unbiased : ∀ k, μ[g₁Snd k | ℱ k] =ᵐ[μ] fun ω ↦ gradSnd L₁ (lam k ω) (w k ω)
  /-- Unbiasedness of `g₂FstW k` given `ℱ k`. -/
  g₂FstW_unbiased : ∀ k, μ[g₂FstW k | ℱ k] =ᵐ[μ] fun ω ↦ gradFst L₂ (lam k ω) (w k ω)
  /-- Unbiasedness of `g₂SndW k` given `ℱ k`. -/
  g₂SndW_unbiased : ∀ k, μ[g₂SndW k | ℱ k] =ᵐ[μ] fun ω ↦ gradSnd L₂ (lam k ω) (w k ω)
  /-- Unbiasedness of `g₂FstU k` given `ℱ k`. -/
  g₂FstU_unbiased : ∀ k, μ[g₂FstU k | ℱ k] =ᵐ[μ] fun ω ↦ gradFst L₂ (lam k ω) (u k ω)
  /-- Unbiasedness of `g₂SndU k` given `ℱ k`. -/
  g₂SndU_unbiased : ∀ k, μ[g₂SndU k | ℱ k] =ᵐ[μ] fun ω ↦ gradSnd L₂ (lam k ω) (u k ω)
  /-- Conditional variance bound `σ₁^2 / B` for `g₁Fst k`. -/
  g₁Fst_var : ∀ k, μ[fun ω ↦ ‖g₁Fst k ω - gradFst L₁ (lam k ω) (w k ω)‖ ^ 2 | ℱ k] ≤ᵐ[μ]
    fun _ ↦ σ₁ ^ 2 / (B : ℝ)
  /-- Conditional variance bound `σ₁^2 / B` for `g₁Snd k`. -/
  g₁Snd_var : ∀ k, μ[fun ω ↦ ‖g₁Snd k ω - gradSnd L₁ (lam k ω) (w k ω)‖ ^ 2 | ℱ k] ≤ᵐ[μ]
    fun _ ↦ σ₁ ^ 2 / (B : ℝ)
  /-- Conditional variance bound `σ₂^2 / B` for `g₂FstW k`. -/
  g₂FstW_var : ∀ k, μ[fun ω ↦ ‖g₂FstW k ω - gradFst L₂ (lam k ω) (w k ω)‖ ^ 2 | ℱ k] ≤ᵐ[μ]
    fun _ ↦ σ₂ ^ 2 / (B : ℝ)
  /-- Conditional variance bound `σ₂^2 / B` for `g₂SndW k`. -/
  g₂SndW_var : ∀ k, μ[fun ω ↦ ‖g₂SndW k ω - gradSnd L₂ (lam k ω) (w k ω)‖ ^ 2 | ℱ k] ≤ᵐ[μ]
    fun _ ↦ σ₂ ^ 2 / (B : ℝ)
  /-- Conditional variance bound `σ₂^2 / B` for `g₂FstU k`. -/
  g₂FstU_var : ∀ k, μ[fun ω ↦ ‖g₂FstU k ω - gradFst L₂ (lam k ω) (u k ω)‖ ^ 2 | ℱ k] ≤ᵐ[μ]
    fun _ ↦ σ₂ ^ 2 / (B : ℝ)
  /-- Conditional variance bound `σ₂^2 / B` for `g₂SndU k`. -/
  g₂SndU_var : ∀ k, μ[fun ω ↦ ‖g₂SndU k ω - gradSnd L₂ (lam k ω) (u k ω)‖ ^ 2 | ℱ k] ≤ᵐ[μ]
    fun _ ↦ σ₂ ^ 2 / (B : ℝ)
  /-- Conditional uncorrelatedness of validation noise `g₁Fst` and training noise `g₂FstW`. -/
  g₁Fst_g₂FstW_uncorr : ∀ k,
    μ[fun ω ↦ ⟪g₁Fst k ω - gradFst L₁ (lam k ω) (w k ω),
      g₂FstW k ω - gradFst L₂ (lam k ω) (w k ω)⟫ | ℱ k] =ᵐ[μ] 0
  /-- Conditional uncorrelatedness of validation noise `g₁Fst` and training noise `g₂FstU`. -/
  g₁Fst_g₂FstU_uncorr : ∀ k,
    μ[fun ω ↦ ⟪g₁Fst k ω - gradFst L₁ (lam k ω) (w k ω),
      g₂FstU k ω - gradFst L₂ (lam k ω) (u k ω)⟫ | ℱ k] =ᵐ[μ] 0
  /-- Conditional uncorrelatedness of validation noise `g₁Snd` and training noise `g₂SndW`. -/
  g₁Snd_g₂SndW_uncorr : ∀ k,
    μ[fun ω ↦ ⟪g₁Snd k ω - gradSnd L₁ (lam k ω) (w k ω),
      g₂SndW k ω - gradSnd L₂ (lam k ω) (w k ω)⟫ | ℱ k] =ᵐ[μ] 0

private lemma integrable_inner_of_memLp_two_alg {H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {f g : Ω → H}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω ↦ ⟪f ω, g ω⟫) μ := by
  have hfsq := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have hgsq := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg
  refine (hfsq.add hgsq).mono' (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable) ?_
  filter_upwards with ω
  have h1 : ‖⟪f ω, g ω⟫‖ ≤ ‖f ω‖ * ‖g ω‖ := norm_inner_le_norm (f ω) (g ω)
  have h2 : ‖f ω‖ * ‖g ω‖ ≤ ‖f ω‖ ^ 2 + ‖g ω‖ ^ 2 := by
    have hsq := two_mul_le_add_sq ‖f ω‖ ‖g ω‖
    nlinarith [norm_nonneg (f ω), norm_nonneg (g ω)]
  exact h1.trans h2

private lemma memLp_two_of_condExp_ae_eq {H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} {f g : Ω → H}
    (hf : MemLp f 2 μ) (hfg : μ[f | m] =ᵐ[μ] g) : MemLp g 2 μ :=
  (hf.condExp one_le_two).ae_eq hfg

private lemma aestronglyMeasurable_of_condExp_ae_eq {H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} {f g : Ω → H}
    (hfg : μ[f | m] =ᵐ[μ] g) : AEStronglyMeasurable[m] g μ :=
  stronglyMeasurable_condExp.aestronglyMeasurable.congr hfg

private lemma condExp_sub_unbiased_ae_eq {H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hm : m ≤ mΩ) {g gTrue : Ω → H}
    (hg_lp : MemLp g 2 μ) (hunb : μ[g | m] =ᵐ[μ] gTrue) :
    μ[fun ω ↦ g ω - gTrue ω | m] =ᵐ[μ] 0 := by
  have hgTrue_lp := memLp_two_of_condExp_ae_eq hg_lp hunb
  have hg_int := memLp_one_iff_integrable.1 (hg_lp.mono_exponent one_le_two)
  have hgTrue_int := memLp_one_iff_integrable.1 (hgTrue_lp.mono_exponent one_le_two)
  have hsub := condExp_sub hg_int hgTrue_int m
  have hce := condExp_of_aestronglyMeasurable' hm
    (aestronglyMeasurable_of_condExp_ae_eq hunb) hgTrue_int
  filter_upwards [hsub, hunb, hce] with ω hω₁ hω₂ hω₃
  change μ[g - gTrue | m] ω = (0 : H)
  rw [hω₁, Pi.sub_apply, hω₂, hω₃, sub_self]

namespace ScaleBiOIterate

variable {H₁ H₂ Ω : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ mΩ} {L₁ L₂ : H₁ → H₂ → ℝ}
  {J B : ℕ} {Bu Bw : Fin J → Type*}
  [∀ j, NormedAddCommGroup (Bu j)] [∀ j, InnerProductSpace ℝ (Bu j)]
  [∀ j, NormedAddCommGroup (Bw j)] [∀ j, InnerProductSpace ℝ (Bw j)]
  (alg : ScaleBiOIterate μ ℱ L₁ L₂ J B Bu Bw)

/-- Stochastic outer minimax gradient `∇_λ L_{D_k}^α(λ_k, w_k, u_k)` at iteration `k`. -/
def lamStochGrad (k : ℕ) (ω : Ω) : H₁ :=
  alg.g₁Fst k ω + alg.α • (alg.g₂FstW k ω - alg.g₂FstU k ω)

/-- Defining formula for `lamStochGrad`. -/
theorem lamStochGrad_def (k : ℕ) (ω : Ω) :
    alg.lamStochGrad k ω = alg.g₁Fst k ω + alg.α • (alg.g₂FstW k ω - alg.g₂FstU k ω) := by rfl

/-- True outer minimax gradient `∇_λ ℒ^α(λ_k, w_k, u_k)` at iteration `k`. -/
def lamTrueGrad (k : ℕ) (ω : Ω) : H₁ :=
  gradFst L₁ (alg.lam k ω) (alg.w k ω) +
    alg.α • (gradFst L₂ (alg.lam k ω) (alg.w k ω) - gradFst L₂ (alg.lam k ω) (alg.u k ω))

/-- Defining formula for `lamTrueGrad`. -/
theorem lamTrueGrad_def (k : ℕ) (ω : Ω) :
    alg.lamTrueGrad k ω = gradFst L₁ (alg.lam k ω) (alg.w k ω) +
      alg.α • (gradFst L₂ (alg.lam k ω) (alg.w k ω) - gradFst L₂ (alg.lam k ω) (alg.u k ω)) := by
  rfl

/-- Stochastic inner `w`-gradient `∇_w L_1(λ_k, w_k; D_val^k) + α ∇_w L_2(λ_k, w_k; D_tr^k)`. -/
def wStochGrad (k : ℕ) (ω : Ω) : H₂ :=
  alg.g₁Snd k ω + alg.α • alg.g₂SndW k ω

/-- Defining formula for `wStochGrad`. -/
theorem wStochGrad_def (k : ℕ) (ω : Ω) :
    alg.wStochGrad k ω = alg.g₁Snd k ω + alg.α • alg.g₂SndW k ω := by rfl

/-- True inner `w`-gradient `∇_w L_1(λ_k, w_k) + α ∇_w L_2(λ_k, w_k)`. -/
def wTrueGrad (k : ℕ) (ω : Ω) : H₂ :=
  gradSnd L₁ (alg.lam k ω) (alg.w k ω) + alg.α • gradSnd L₂ (alg.lam k ω) (alg.w k ω)

/-- Defining formula for `wTrueGrad`. -/
theorem wTrueGrad_def (k : ℕ) (ω : Ω) :
    alg.wTrueGrad k ω =
      gradSnd L₁ (alg.lam k ω) (alg.w k ω) + alg.α • gradSnd L₂ (alg.lam k ω) (alg.w k ω) := by
  rfl

/-- `lamTrueGrad k` is `L²`-integrable. -/
theorem lamTrueGrad_memLp (k : ℕ) : MemLp (alg.lamTrueGrad k) 2 μ := by
  have h1 := memLp_two_of_condExp_ae_eq (alg.g₁Fst_memLp k) (alg.g₁Fst_unbiased k)
  have h2w := memLp_two_of_condExp_ae_eq (alg.g₂FstW_memLp k) (alg.g₂FstW_unbiased k)
  have h2u := memLp_two_of_condExp_ae_eq (alg.g₂FstU_memLp k) (alg.g₂FstU_unbiased k)
  exact h1.add ((h2w.sub h2u).const_smul alg.α)

/-- `lamTrueGrad k` is `a.e.` `ℱ_k`-strongly measurable. -/
theorem lamTrueGrad_aestronglyMeasurable (k : ℕ) :
    AEStronglyMeasurable[ℱ k] (alg.lamTrueGrad k) μ := by
  have h1 := aestronglyMeasurable_of_condExp_ae_eq (alg.g₁Fst_unbiased k)
  have h2w := aestronglyMeasurable_of_condExp_ae_eq (alg.g₂FstW_unbiased k)
  have h2u := aestronglyMeasurable_of_condExp_ae_eq (alg.g₂FstU_unbiased k)
  exact h1.add ((h2w.sub h2u).const_smul alg.α)

/-- `wTrueGrad k` is `L²`-integrable. -/
theorem wTrueGrad_memLp (k : ℕ) : MemLp (alg.wTrueGrad k) 2 μ := by
  have h1 := memLp_two_of_condExp_ae_eq (alg.g₁Snd_memLp k) (alg.g₁Snd_unbiased k)
  have h2 := memLp_two_of_condExp_ae_eq (alg.g₂SndW_memLp k) (alg.g₂SndW_unbiased k)
  exact h1.add (h2.const_smul alg.α)

/-- `wTrueGrad k` is `a.e.` `ℱ_k`-strongly measurable. -/
theorem wTrueGrad_aestronglyMeasurable (k : ℕ) :
    AEStronglyMeasurable[ℱ k] (alg.wTrueGrad k) μ := by
  have h1 := aestronglyMeasurable_of_condExp_ae_eq (alg.g₁Snd_unbiased k)
  have h2 := aestronglyMeasurable_of_condExp_ae_eq (alg.g₂SndW_unbiased k)
  exact h1.add (h2.const_smul alg.α)

/-- Conditional unbiasedness of the stochastic outer gradient given `ℱ_k`. -/
theorem condExp_lamGrad_ae_eq (k : ℕ) :
    μ[alg.lamStochGrad k | ℱ k] =ᵐ[μ] alg.lamTrueGrad k := by
  have h1_int := memLp_one_iff_integrable.1 ((alg.g₁Fst_memLp k).mono_exponent one_le_two)
  have h2w_int := memLp_one_iff_integrable.1 ((alg.g₂FstW_memLp k).mono_exponent one_le_two)
  have h2u_int := memLp_one_iff_integrable.1 ((alg.g₂FstU_memLp k).mono_exponent one_le_two)
  have hadd := condExp_add h1_int ((h2w_int.sub h2u_int).smul alg.α) (ℱ k)
  have hsmul := condExp_smul (μ := μ) alg.α (alg.g₂FstW k - alg.g₂FstU k) (ℱ k)
  have hsub := condExp_sub h2w_int h2u_int (ℱ k)
  change μ[alg.g₁Fst k + alg.α • (alg.g₂FstW k - alg.g₂FstU k) | ℱ k] =ᵐ[μ] _
  filter_upwards [hadd, hsmul, hsub, alg.g₁Fst_unbiased k, alg.g₂FstW_unbiased k,
    alg.g₂FstU_unbiased k] with ω hω₁ hω₂ hω₃ h₁ h₂ h₃
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply] at hω₁ hω₂ hω₃
  rw [hω₁, hω₂, hω₃, h₁, h₂, h₃, lamTrueGrad_def]

/-- Conditional second-moment bound for the stochastic outer minimax gradient given `ℱ_k`. -/
theorem condExp_norm_lamGrad_sq_ae_le (k : ℕ) :
    μ[fun ω ↦ ‖alg.lamStochGrad k ω‖ ^ 2 | ℱ k] ≤ᵐ[μ]
      fun ω ↦ (alg.σ₁ ^ 2 + 4 * alg.α ^ 2 * alg.σ₂ ^ 2) / (B : ℝ) +
        ‖alg.lamTrueGrad k ω‖ ^ 2 := by
  let e₁ : Ω → H₁ := fun ω ↦ alg.g₁Fst k ω - gradFst L₁ (alg.lam k ω) (alg.w k ω)
  let e₂w : Ω → H₁ := fun ω ↦ alg.g₂FstW k ω - gradFst L₂ (alg.lam k ω) (alg.w k ω)
  let e₂u : Ω → H₁ := fun ω ↦ alg.g₂FstU k ω - gradFst L₂ (alg.lam k ω) (alg.u k ω)
  have he₁_lp := (alg.g₁Fst_memLp k).sub
    (memLp_two_of_condExp_ae_eq (alg.g₁Fst_memLp k) (alg.g₁Fst_unbiased k))
  have he₂w_lp := (alg.g₂FstW_memLp k).sub
    (memLp_two_of_condExp_ae_eq (alg.g₂FstW_memLp k) (alg.g₂FstW_unbiased k))
  have he₂u_lp := (alg.g₂FstU_memLp k).sub
    (memLp_two_of_condExp_ae_eq (alg.g₂FstU_memLp k) (alg.g₂FstU_unbiased k))
  have he₁_mean := condExp_sub_unbiased_ae_eq (ℱ.le k) (alg.g₁Fst_memLp k) (alg.g₁Fst_unbiased k)
  have he₂w_mean :=
    condExp_sub_unbiased_ae_eq (ℱ.le k) (alg.g₂FstW_memLp k) (alg.g₂FstW_unbiased k)
  have he₂u_mean :=
    condExp_sub_unbiased_ae_eq (ℱ.le k) (alg.g₂FstU_memLp k) (alg.g₂FstU_unbiased k)
  have hdecomp : ∀ ω, alg.lamStochGrad k ω =
      alg.lamTrueGrad k ω + (e₁ ω + alg.α • (e₂w ω - e₂u ω)) := by
    intro ω
    rw [lamStochGrad_def, lamTrueGrad_def]
    simp only [e₁, e₂w, e₂u, smul_sub]
    abel
  exact condExp_minimax_lamGrad_var_le_sharedBatch (ℱ.le k)
    (alg.lamTrueGrad_aestronglyMeasurable k) (alg.lamTrueGrad_memLp k)
    he₁_lp he₂w_lp he₂u_lp hdecomp he₁_mean he₂w_mean he₂u_mean
    (alg.g₁Fst_var k) (alg.g₂FstW_var k) (alg.g₂FstU_var k)
    (alg.g₁Fst_g₂FstW_uncorr k) (alg.g₁Fst_g₂FstU_uncorr k)

/-- Conditional expectation of the block `u`-update increment `u_{k+1} - u_k` given `ℱ_k`. -/
theorem condExp_uUpdate_ae_eq (k : ℕ) :
    μ[fun ω ↦ alg.u (k + 1) ω - alg.u k ω | ℱ k] =ᵐ[μ]
      fun ω ↦ -((alg.α * alg.ηu) / (J : ℝ)) • gradSnd L₂ (alg.lam k ω) (alg.u k ω) := by
  have hstep : (fun ω ↦ alg.u (k + 1) ω - alg.u k ω) =
      (-(alg.α * alg.ηu)) •
        fun ω ↦ alg.partU.embed (alg.jIdx k ω)
          (alg.partU.proj (alg.jIdx k ω) (alg.g₂SndU k ω)) := by
    ext ω
    simp only [Pi.smul_apply, neg_smul]
    rw [alg.u_step k ω]
    abel
  have h2u_int := memLp_one_iff_integrable.1 ((alg.g₂SndU_memLp k).mono_exponent one_le_two)
  have hsub := condExp_embed_proj_sub_ae_eq alg.partU (alg.gData_ge k) (alg.gData_le k)
    (alg.jIdx_meas k) (alg.jIdx_unif k) (alg.jIdx_indep k) (alg.g₂SndU_meas k) h2u_int
  have hsmul := condExp_smul (μ := μ) (-(alg.α * alg.ηu))
    (fun ω ↦ alg.partU.embed (alg.jIdx k ω) (alg.partU.proj (alg.jIdx k ω) (alg.g₂SndU k ω)))
    (ℱ k)
  rw [hstep]
  filter_upwards [hsmul, hsub, alg.g₂SndU_unbiased k] with ω hω₁ hω₂ hω₃
  simp only [Pi.smul_apply] at hω₁
  rw [hω₁, hω₂, hω₃, smul_smul]
  congr 1
  ring

/-- Conditional expectation of `⟪v, u_{k+1} - u_k⟫` against any `ℱ_k`-measurable `L²` vector
`v` equals `-(α * ηu / J) * ⟪v, ∇_u L₂(λ_k, u_k)⟫`. -/
theorem condExp_uUpdate_inner_ae_eq (k : ℕ) {v : Ω → H₂}
    (hv_meas : AEStronglyMeasurable[ℱ k] v μ) (hv_lp : MemLp v 2 μ) :
    μ[fun ω ↦ ⟪v ω, alg.u (k + 1) ω - alg.u k ω⟫ | ℱ k] =ᵐ[μ]
      fun ω ↦ -(alg.α * alg.ηu / (J : ℝ)) *
        ⟪v ω, gradSnd L₂ (alg.lam k ω) (alg.u k ω)⟫ := by
  have hupd_lp := (alg.u_memLp (k + 1)).sub (alg.u_memLp k)
  have hupd_int := memLp_one_iff_integrable.1 (hupd_lp.mono_exponent one_le_two)
  have hpull := condExp_bilin_of_aestronglyMeasurable_left (innerSL ℝ) hv_meas
    (integrable_inner_of_memLp_two_alg hv_lp hupd_lp) hupd_int
  filter_upwards [hpull, alg.condExp_uUpdate_ae_eq k] with ω hω₁ hω₂
  change μ[fun ω' ↦ (innerSL ℝ (v ω')) ((alg.u (k + 1) - alg.u k) ω') | ℱ k] ω =
    -(alg.α * alg.ηu / (J : ℝ)) * ⟪v ω, gradSnd L₂ (alg.lam k ω) (alg.u k ω)⟫
  rw [hω₁]
  change ⟪v ω, μ[fun ω' ↦ alg.u (k + 1) ω' - alg.u k ω' | ℱ k] ω⟫ = _
  rw [hω₂, inner_smul_right]

/-- Conditional second-moment bound for the block `u`-update increment `‖u_{k+1} - u_k‖^2` given
`ℱ_k`. -/
theorem condExp_norm_uUpdate_sq_ae_le (k : ℕ) :
    μ[fun ω ↦ ‖alg.u (k + 1) ω - alg.u k ω‖ ^ 2 | ℱ k] ≤ᵐ[μ]
      fun ω ↦ (alg.α ^ 2 * alg.ηu ^ 2 / (J : ℝ)) *
        (alg.σ₂ ^ 2 / (B : ℝ) + ‖gradSnd L₂ (alg.lam k ω) (alg.u k ω)‖ ^ 2) := by
  have hstep : (fun ω ↦ ‖alg.u (k + 1) ω - alg.u k ω‖ ^ 2) =
      ((alg.α * alg.ηu) ^ 2) •
        fun ω ↦ ‖alg.partU.embed (alg.jIdx k ω)
          (alg.partU.proj (alg.jIdx k ω) (alg.g₂SndU k ω))‖ ^ 2 := by
    ext ω
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [alg.u_step k ω]
    have hdiff : alg.u k ω - (alg.α * alg.ηu) •
        alg.partU.embed (alg.jIdx k ω) (alg.partU.proj (alg.jIdx k ω) (alg.g₂SndU k ω)) -
        alg.u k ω =
        -((alg.α * alg.ηu) •
          alg.partU.embed (alg.jIdx k ω) (alg.partU.proj (alg.jIdx k ω) (alg.g₂SndU k ω))) := by
      abel
    rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have h2u_sq := (memLp_two_iff_integrable_sq_norm (alg.g₂SndU_memLp k).aestronglyMeasurable).1
    (alg.g₂SndU_memLp k)
  have hsub := condExp_norm_embed_proj_sq_sub_ae_eq alg.partU (alg.gData_ge k) (alg.gData_le k)
    (alg.jIdx_meas k) (alg.jIdx_unif k) (alg.jIdx_indep k) (alg.g₂SndU_meas k) h2u_sq
  have hsmul := condExp_smul (μ := μ) ((alg.α * alg.ηu) ^ 2)
    (fun ω ↦ ‖alg.partU.embed (alg.jIdx k ω)
      (alg.partU.proj (alg.jIdx k ω) (alg.g₂SndU k ω))‖ ^ 2) (ℱ k)
  let g_true : Ω → H₂ := fun ω ↦ gradSnd L₂ (alg.lam k ω) (alg.u k ω)
  let err : Ω → H₂ := fun ω ↦ alg.g₂SndU k ω - g_true ω
  have htrue_lp : MemLp g_true 2 μ :=
    memLp_two_of_condExp_ae_eq (alg.g₂SndU_memLp k) (alg.g₂SndU_unbiased k)
  have htrue_meas : AEStronglyMeasurable[ℱ k] g_true μ :=
    aestronglyMeasurable_of_condExp_ae_eq (alg.g₂SndU_unbiased k)
  have herr_lp : MemLp err 2 μ := (alg.g₂SndU_memLp k).sub htrue_lp
  have herr_zero : μ[err | ℱ k] =ᵐ[μ] 0 :=
    condExp_sub_unbiased_ae_eq (ℱ.le k) (alg.g₂SndU_memLp k) (alg.g₂SndU_unbiased k)
  have hdecomp : (fun ω ↦ ‖alg.g₂SndU k ω‖ ^ 2) = fun ω ↦ ‖g_true ω + err ω‖ ^ 2 := by
    ext ω
    simp [err]
  have hsplit := condExp_norm_add_sq_of_condExp_eq_zero (ℱ.le k) htrue_meas htrue_lp herr_lp
    herr_zero
  rw [hstep]
  filter_upwards [hsmul, hsub, hsplit, alg.g₂SndU_var k] with ω hω₁ hω₂ hω₃ hω₄
  simp only [Pi.smul_apply, smul_eq_mul] at hω₁
  rw [hω₁, hω₂, hdecomp, hω₃]
  have hcoef_nn : 0 ≤ (alg.α * alg.ηu) ^ 2 * (1 / (J : ℝ)) := by positivity
  calc (alg.α * alg.ηu) ^ 2 * ((1 / (J : ℝ)) *
        (μ[fun ω' ↦ ‖err ω'‖ ^ 2 | ℱ k] ω + ‖g_true ω‖ ^ 2))
      = ((alg.α * alg.ηu) ^ 2 * (1 / (J : ℝ))) *
          (μ[fun ω' ↦ ‖err ω'‖ ^ 2 | ℱ k] ω + ‖g_true ω‖ ^ 2) := by ring
    _ ≤ ((alg.α * alg.ηu) ^ 2 * (1 / (J : ℝ))) *
          (alg.σ₂ ^ 2 / (B : ℝ) + ‖g_true ω‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hω₄ le_rfl) hcoef_nn
    _ = (alg.α ^ 2 * alg.ηu ^ 2 / (J : ℝ)) *
          (alg.σ₂ ^ 2 / (B : ℝ) + ‖g_true ω‖ ^ 2) := by ring

/-- Conditional expectation of `⟪v, w_{k+1} - w_k⟫` against any `ℱ_k`-measurable `L²` vector
`v` equals `-(ηw / J) * ⟪v, wTrueGrad k⟫`. -/
theorem condExp_wUpdate_inner_ae_eq (k : ℕ) {v : Ω → H₂}
    (hv_meas : AEStronglyMeasurable[ℱ k] v μ) (hv_lp : MemLp v 2 μ) :
    μ[fun ω ↦ ⟪v ω, alg.w (k + 1) ω - alg.w k ω⟫ | ℱ k] =ᵐ[μ]
      fun ω ↦ -(alg.ηw / (J : ℝ)) * ⟪v ω, alg.wTrueGrad k ω⟫ := by
  have hw_upd_lp := (alg.w_memLp (k + 1)).sub (alg.w_memLp k)
  have hw_upd_int := memLp_one_iff_integrable.1 (hw_upd_lp.mono_exponent one_le_two)
  have hpull := condExp_bilin_of_aestronglyMeasurable_left (innerSL ℝ) hv_meas
    (integrable_inner_of_memLp_two_alg hv_lp hw_upd_lp) hw_upd_int
  have hstep : (fun ω ↦ alg.w (k + 1) ω - alg.w k ω) =
      (-alg.ηw) •
        fun ω ↦ alg.partW.embed (alg.rIdx k ω)
          (alg.partW.proj (alg.rIdx k ω) (alg.wStochGrad k ω)) := by
    ext ω
    simp only [Pi.smul_apply, neg_smul]
    rw [alg.w_step k ω, ← wStochGrad_def]
    abel
  have hws_meas : StronglyMeasurable[alg.𝒢_data k] (alg.wStochGrad k) :=
    (alg.g₁Snd_meas k).add ((alg.g₂SndW_meas k).const_smul alg.α)
  have hws_lp : MemLp (alg.wStochGrad k) 2 μ :=
    (alg.g₁Snd_memLp k).add ((alg.g₂SndW_memLp k).const_smul alg.α)
  have hws_int := memLp_one_iff_integrable.1 (hws_lp.mono_exponent one_le_two)
  have hsub := condExp_embed_proj_sub_ae_eq alg.partW (alg.gData_ge k) (alg.gData_le k)
    (alg.rIdx_meas k) (alg.rIdx_unif k) (alg.rIdx_indep k) hws_meas hws_int
  have hsmul := condExp_smul (μ := μ) (-alg.ηw)
    (fun ω ↦ alg.partW.embed (alg.rIdx k ω) (alg.partW.proj (alg.rIdx k ω) (alg.wStochGrad k ω)))
    (ℱ k)
  have h1_int := memLp_one_iff_integrable.1 ((alg.g₁Snd_memLp k).mono_exponent one_le_two)
  have h2_int := memLp_one_iff_integrable.1 ((alg.g₂SndW_memLp k).mono_exponent one_le_two)
  have hws_ce : μ[alg.wStochGrad k | ℱ k] =ᵐ[μ] alg.wTrueGrad k := by
    have hadd := condExp_add h1_int (h2_int.smul alg.α) (ℱ k)
    have hsm := condExp_smul (μ := μ) alg.α (alg.g₂SndW k) (ℱ k)
    change μ[alg.g₁Snd k + alg.α • alg.g₂SndW k | ℱ k] =ᵐ[μ] _
    filter_upwards [hadd, hsm, alg.g₁Snd_unbiased k, alg.g₂SndW_unbiased k] with ω hω₁ hω₂ h₁ h₂
    simp only [Pi.add_apply, Pi.smul_apply] at hω₁ hω₂
    rw [hω₁, hω₂, h₁, h₂, wTrueGrad_def]
  have hupd_ce : μ[fun ω ↦ alg.w (k + 1) ω - alg.w k ω | ℱ k] =ᵐ[μ]
      fun ω ↦ -(alg.ηw / (J : ℝ)) • alg.wTrueGrad k ω := by
    rw [hstep]
    filter_upwards [hsmul, hsub, hws_ce] with ω hω₁ hω₂ hω₃
    simp only [Pi.smul_apply] at hω₁
    rw [hω₁, hω₂, hω₃, smul_smul]
    congr 1
    ring
  filter_upwards [hpull, hupd_ce] with ω hω₁ hω₂
  change μ[fun ω' ↦ (innerSL ℝ (v ω')) ((alg.w (k + 1) - alg.w k) ω') | ℱ k] ω =
    -(alg.ηw / (J : ℝ)) * ⟪v ω, alg.wTrueGrad k ω⟫
  rw [hω₁]
  change ⟪v ω, μ[fun ω' ↦ alg.w (k + 1) ω' - alg.w k ω' | ℱ k] ω⟫ = _
  rw [hω₂, inner_smul_right]

/-- Conditional second-moment bound for the block `w`-update increment `‖w_{k+1} - w_k‖^2` given
`ℱ_k`. -/
theorem condExp_norm_wUpdate_sq_ae_le (k : ℕ) :
    μ[fun ω ↦ ‖alg.w (k + 1) ω - alg.w k ω‖ ^ 2 | ℱ k] ≤ᵐ[μ]
      fun ω ↦ (alg.ηw ^ 2 / (J : ℝ)) *
        ((alg.σ₁ ^ 2 + alg.α ^ 2 * alg.σ₂ ^ 2) / (B : ℝ) + ‖alg.wTrueGrad k ω‖ ^ 2) := by
  have hstep : (fun ω ↦ ‖alg.w (k + 1) ω - alg.w k ω‖ ^ 2) =
      (alg.ηw ^ 2) •
        fun ω ↦ ‖alg.partW.embed (alg.rIdx k ω)
          (alg.partW.proj (alg.rIdx k ω) (alg.wStochGrad k ω))‖ ^ 2 := by
    ext ω
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [alg.w_step k ω, ← wStochGrad_def]
    have hdiff : alg.w k ω - alg.ηw •
        alg.partW.embed (alg.rIdx k ω) (alg.partW.proj (alg.rIdx k ω) (alg.wStochGrad k ω)) -
        alg.w k ω =
        -(alg.ηw •
          alg.partW.embed (alg.rIdx k ω) (alg.partW.proj (alg.rIdx k ω) (alg.wStochGrad k ω))) := by
      abel
    rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hws_meas : StronglyMeasurable[alg.𝒢_data k] (alg.wStochGrad k) :=
    (alg.g₁Snd_meas k).add ((alg.g₂SndW_meas k).const_smul alg.α)
  have hws_lp : MemLp (alg.wStochGrad k) 2 μ :=
    (alg.g₁Snd_memLp k).add ((alg.g₂SndW_memLp k).const_smul alg.α)
  have hws_sq := (memLp_two_iff_integrable_sq_norm hws_lp.aestronglyMeasurable).1 hws_lp
  have hsub := condExp_norm_embed_proj_sq_sub_ae_eq alg.partW (alg.gData_ge k) (alg.gData_le k)
    (alg.rIdx_meas k) (alg.rIdx_unif k) (alg.rIdx_indep k) hws_meas hws_sq
  have hsmul := condExp_smul (μ := μ) (alg.ηw ^ 2)
    (fun ω ↦ ‖alg.partW.embed (alg.rIdx k ω)
      (alg.partW.proj (alg.rIdx k ω) (alg.wStochGrad k ω))‖ ^ 2) (ℱ k)
  let e₁ : Ω → H₂ := fun ω ↦ alg.g₁Snd k ω - gradSnd L₁ (alg.lam k ω) (alg.w k ω)
  let e₂ : Ω → H₂ := fun ω ↦ alg.g₂SndW k ω - gradSnd L₂ (alg.lam k ω) (alg.w k ω)
  let err : Ω → H₂ := e₁ + alg.α • e₂
  have he₁_lp : MemLp e₁ 2 μ := (alg.g₁Snd_memLp k).sub
    (memLp_two_of_condExp_ae_eq (alg.g₁Snd_memLp k) (alg.g₁Snd_unbiased k))
  have he₂_lp : MemLp e₂ 2 μ := (alg.g₂SndW_memLp k).sub
    (memLp_two_of_condExp_ae_eq (alg.g₂SndW_memLp k) (alg.g₂SndW_unbiased k))
  have herr_lp : MemLp err 2 μ := he₁_lp.add (he₂_lp.const_smul alg.α)
  have he₁_mean : μ[e₁ | ℱ k] =ᵐ[μ] 0 :=
    condExp_sub_unbiased_ae_eq (ℱ.le k) (alg.g₁Snd_memLp k) (alg.g₁Snd_unbiased k)
  have he₂_mean : μ[e₂ | ℱ k] =ᵐ[μ] 0 :=
    condExp_sub_unbiased_ae_eq (ℱ.le k) (alg.g₂SndW_memLp k) (alg.g₂SndW_unbiased k)
  have herr_mean : μ[err | ℱ k] =ᵐ[μ] 0 := by
    have he₁_int : Integrable e₁ μ := memLp_one_iff_integrable.1 (he₁_lp.mono_exponent one_le_two)
    have he₂_int : Integrable e₂ μ := memLp_one_iff_integrable.1 (he₂_lp.mono_exponent one_le_two)
    have hadd := condExp_add he₁_int (he₂_int.smul alg.α) (ℱ k)
    have hsm := condExp_smul (μ := μ) alg.α e₂ (ℱ k)
    filter_upwards [hadd, hsm, he₁_mean, he₂_mean] with ω hω₁ hω₂ h₁ h₂
    simp only [Pi.add_apply, Pi.smul_apply] at hω₁ hω₂
    change μ[e₁ + alg.α • e₂ | ℱ k] ω = (0 : H₂)
    rw [hω₁, hω₂, h₁, h₂, Pi.zero_apply, smul_zero, add_zero]
  have herr_uncorr : μ[fun ω ↦ ⟪e₁ ω, (alg.α • e₂) ω⟫ | ℱ k] =ᵐ[μ] 0 := by
    have hrew : (fun ω ↦ ⟪e₁ ω, (alg.α • e₂) ω⟫) = alg.α • fun ω ↦ ⟪e₁ ω, e₂ ω⟫ := by
      ext ω
      simp only [Pi.smul_apply, smul_eq_mul, inner_smul_right]
    rw [hrew]
    have hsm := condExp_smul (μ := μ) alg.α (fun ω ↦ ⟪e₁ ω, e₂ ω⟫) (ℱ k)
    filter_upwards [hsm, alg.g₁Snd_g₂SndW_uncorr k] with ω hω₁ hω₂
    simp only [Pi.smul_apply, smul_eq_mul] at hω₁
    change _ = (0 : ℝ)
    rw [hω₁, hω₂, Pi.zero_apply, mul_zero]
  have herr_split := condExp_norm_add_sq_of_uncorr he₁_lp (he₂_lp.const_smul alg.α) herr_uncorr
  have hsc_e₂ : (fun ω ↦ ‖(alg.α • e₂) ω‖ ^ 2) = (alg.α ^ 2) • fun ω ↦ ‖e₂ ω‖ ^ 2 := by
    ext ω
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hce_e₂ := condExp_smul (μ := μ) (alg.α ^ 2) (fun ω ↦ ‖e₂ ω‖ ^ 2) (ℱ k)
  have hdecomp : (fun ω ↦ ‖alg.wStochGrad k ω‖ ^ 2) =
      fun ω ↦ ‖alg.wTrueGrad k ω + err ω‖ ^ 2 := by
    ext ω
    rw [wStochGrad_def, wTrueGrad_def]
    simp only [err, e₁, e₂, Pi.add_apply, Pi.smul_apply, smul_sub]
    abel_nf
  have hsplit := condExp_norm_add_sq_of_condExp_eq_zero (ℱ.le k)
    (alg.wTrueGrad_aestronglyMeasurable k) (alg.wTrueGrad_memLp k) herr_lp herr_mean
  rw [hstep]
  filter_upwards [hsmul, hsub, hsplit, herr_split, hce_e₂,
    alg.g₁Snd_var k, alg.g₂SndW_var k] with ω hω₁ hω₂ hω₃ hω₄ hω₅ h₁ h₂
  simp only [Pi.smul_apply, smul_eq_mul] at hω₁ hω₅
  have hω₄' : μ[fun ω' ↦ ‖err ω'‖ ^ 2 | ℱ k] ω =
      μ[fun ω' ↦ ‖e₁ ω'‖ ^ 2 | ℱ k] ω + μ[fun ω' ↦ ‖(alg.α • e₂) ω'‖ ^ 2 | ℱ k] ω := hω₄
  rw [hω₁, hω₂, hdecomp, hω₃, hω₄', hsc_e₂, hω₅]
  have herr_le : μ[fun ω' ↦ ‖e₁ ω'‖ ^ 2 | ℱ k] ω +
      alg.α ^ 2 * μ[fun ω' ↦ ‖e₂ ω'‖ ^ 2 | ℱ k] ω ≤
      (alg.σ₁ ^ 2 + alg.α ^ 2 * alg.σ₂ ^ 2) / (B : ℝ) := by
    have hsum := add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (sq_nonneg alg.α))
    refine hsum.trans_eq ?_
    ring
  have hcoef_nn : 0 ≤ alg.ηw ^ 2 * (1 / (J : ℝ)) := by positivity
  calc alg.ηw ^ 2 * ((1 / (J : ℝ)) *
        ((μ[fun ω' ↦ ‖e₁ ω'‖ ^ 2 | ℱ k] ω +
          alg.α ^ 2 * μ[fun ω' ↦ ‖e₂ ω'‖ ^ 2 | ℱ k] ω) + ‖alg.wTrueGrad k ω‖ ^ 2))
      = (alg.ηw ^ 2 * (1 / (J : ℝ))) *
          ((μ[fun ω' ↦ ‖e₁ ω'‖ ^ 2 | ℱ k] ω +
            alg.α ^ 2 * μ[fun ω' ↦ ‖e₂ ω'‖ ^ 2 | ℱ k] ω) + ‖alg.wTrueGrad k ω‖ ^ 2) := by ring
    _ ≤ (alg.ηw ^ 2 * (1 / (J : ℝ))) *
          ((alg.σ₁ ^ 2 + alg.α ^ 2 * alg.σ₂ ^ 2) / (B : ℝ) + ‖alg.wTrueGrad k ω‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add herr_le le_rfl) hcoef_nn
    _ = (alg.ηw ^ 2 / (J : ℝ)) *
          ((alg.σ₁ ^ 2 + alg.α ^ 2 * alg.σ₂ ^ 2) / (B : ℝ) + ‖alg.wTrueGrad k ω‖ ^ 2) := by ring

end ScaleBiOIterate

end ScaleBiOAlgorithm

end Papers.arxiv_2406_19976
