/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zihao Li, Boyi Liu, Zhuoran Yang, Zhaoran
   Wang, Mengdi Wang, "Double Duality: Variational Primal-Dual Policy Optimization for
   Constrained Reinforcement Learning", arXiv:2402.10810 (v1), https://arxiv.org/abs/2402.10810v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2402_10810/README.md.
-/

public import Papers.arxiv_2402_10810.MDP
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Kernel.Condexp
public import Mathlib.Probability.Martingale.Basic

import PaperLib.Probability.StatisticalMechanics.DobrushinRetraction
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# Low-Rank MDP Transition Kernels and Multiplicative Martingale Tail Bounds

Low-rank Markov transition kernels (`eq:transition_linear`, `ass:realizability`,
`ass:bound-feature`) and multiplicative supermartingale Bernstein tail bounds for `[0, 1]`-valued
adapted processes used in the finite-class MLE and shrinking confidence-ball analyses of
`main.tex` (`arXiv:2402.10810v1`).

## Main declarations

* `Papers.arxiv_2402_10810.LowRankStageParam`,
  `Papers.arxiv_2402_10810.card_lowRankStageParam_le_mul`,
  `Papers.arxiv_2402_10810.lowRankStageKernel`,
  `Papers.arxiv_2402_10810.lowRankEpisodicKernel`: low-rank stage and episodic transition
  kernels (`main.tex:568-583, 705`).
* `Papers.arxiv_2402_10810.hellingerAffinity_lowRankStageKernel`,
  `Papers.arxiv_2402_10810.tvDist_lowRankStageKernel_eq_integral`,
  `Papers.arxiv_2402_10810.measurable_tvDist_lowRankStageKernel`: Hellinger affinity and `L¹(ν)`
  total-variation formulas for low-rank stage kernels.
* `Papers.arxiv_2402_10810.lintegral_prod_supermartingale_le_one`,
  `Papers.arxiv_2402_10810.measureReal_sum_gt_three_halves_condMean_le`,
  `Papers.arxiv_2402_10810.measureReal_condMean_gt_two_sum_le`: multiplicative supermartingale
  and Bernstein upper/lower tail bounds.

## Source correspondence

Read against `main.tex` (`arXiv:2402.10810v1`, Section 2.3 and
Appendix D).

## Formalization Notes

None for the declarations in this file (see `README.md#formalization-notes`).
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Real BigOperators InnerProductSpace
open scoped ENNReal NNReal

namespace Papers.arxiv_2402_10810

section LowRankKernel

/-- Stage transition parameter `(μ, ϕ)` for a low-rank MDP (`main.tex:568-583`). -/
@[ext]
structure LowRankStageParam (S A : Type*) [MeasurableSpace S] [MeasurableSpace A]
    (ν : Measure S) (d : ℕ) where
  /-- Next-state density embedding `μ : S → ℝ^d`. -/
  μ : S → EuclideanSpace ℝ (Fin d)
  /-- State-action feature embedding `ϕ : S × A → ℝ^d`. -/
  ϕ : S × A → EuclideanSpace ℝ (Fin d)
  /-- Measurability of `μ`. -/
  measurable_μ : Measurable μ
  /-- Measurability of `ϕ`. -/
  measurable_ϕ : Measurable ϕ
  /-- Pointwise nonnegativity of `⟪ϕ(s, a), μ(s')⟫_ℝ`. -/
  density_nonneg : ∀ sa s', 0 ≤ ⟪ϕ sa, μ s'⟫_ℝ
  /-- Normalization `∫⁻ s', ENNReal.ofReal ⟪ϕ(s, a), μ(s')⟫_ℝ ∂ν = 1`. -/
  lintegral_density_eq_one : ∀ sa, ∫⁻ s', ENNReal.ofReal ⟪ϕ sa, μ s'⟫_ℝ ∂ν = 1
  /-- Feature norm bound `‖ϕ(s, a)‖ ≤ 1` (`ass:bound-feature`(2)). -/
  norm_ϕ_le : ∀ sa, ‖ϕ sa‖ ≤ 1
  /-- Integrability of `s ↦ g s • μ s` against `ν` for measurable `g : S → [0, 1]`. -/
  integrable_μ : ∀ g : S → ℝ, Measurable g → (∀ s, 0 ≤ g s ∧ g s ≤ 1) →
    Integrable (fun s ↦ g s • μ s) ν
  /-- Measure embedding norm bound `‖∫ s, g s • μ s ∂ν‖ ≤ √d` (`ass:bound-feature`(2)). -/
  norm_integral_μ_le : ∀ g : S → ℝ, Measurable g → (∀ s, 0 ≤ g s ∧ g s ≤ 1) →
    ‖∫ s, g s • μ s ∂ν‖ ≤ Real.sqrt d

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {ν : Measure S} {d : ℕ}

/-- When `M` draws `ϕ` from `Θ` and `μ` from `Υ` (`main.tex:573, 705`), `|M| ≤ |Θ| * |Υ|`. -/
theorem card_lowRankStageParam_le_mul (M : Finset (LowRankStageParam S A ν d))
    (Θ : Finset (S × A → EuclideanSpace ℝ (Fin d)))
    (Υ : Finset (S → EuclideanSpace ℝ (Fin d))) (hM : ∀ m ∈ M, m.ϕ ∈ Θ ∧ m.μ ∈ Υ) :
    M.card ≤ Θ.card * Υ.card := by
  classical
  rw [← Finset.card_product]
  exact Finset.card_le_card_of_injOn (fun m ↦ (m.ϕ, m.μ))
    (fun m hm ↦ Finset.mem_product.2 (hM m hm))
    (fun _ _ _ _ heq ↦ LowRankStageParam.ext (Prod.ext_iff.1 heq).2 (Prod.ext_iff.1 heq).1)

private lemma measurable_inner_pair {α : Type*} [MeasurableSpace α]
    {f g : α → EuclideanSpace ℝ (Fin d)} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x ↦ ⟪f x, g x⟫_ℝ) := by
  rw [show (fun x ↦ ⟪f x, g x⟫_ℝ) = fun x ↦ ∑ j : Fin d, g x j * f x j from
    funext fun x ↦ by simp [PiLp.inner_apply]]
  exact Finset.measurable_sum _ fun j _ ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp hg).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp hf)

/-- Joint measurability of `(sa, s') ↦ ⟪m.ϕ sa, m.μ s'⟫_ℝ`. -/
theorem LowRankStageParam.measurable_uncurry_density (m : LowRankStageParam S A ν d) :
    Measurable (fun p : (S × A) × S ↦ ⟪m.ϕ p.1, m.μ p.2⟫_ℝ) :=
  measurable_inner_pair (m.measurable_ϕ.comp measurable_fst) (m.measurable_μ.comp measurable_snd)

/-- Measurability of the next-state density `s' ↦ ⟪m.ϕ sa, m.μ s'⟫_ℝ` at fixed `sa`. -/
theorem LowRankStageParam.measurable_density_apply (m : LowRankStageParam S A ν d) (sa : S × A) :
    Measurable (fun s' : S ↦ ⟪m.ϕ sa, m.μ s'⟫_ℝ) :=
  measurable_inner_pair measurable_const m.measurable_μ

/-- Integrability of the next-state density `s' ↦ ⟪m.ϕ sa, m.μ s'⟫_ℝ` with respect to `ν`. -/
theorem LowRankStageParam.integrable_density_apply (m : LowRankStageParam S A ν d) (sa : S × A) :
    Integrable (fun s' : S ↦ ⟪m.ϕ sa, m.μ s'⟫_ℝ) ν := by
  refine ⟨(m.measurable_density_apply sa).aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.2 ?_⟩
  rw [show (fun s' ↦ ‖⟪m.ϕ sa, m.μ s'⟫_ℝ‖ₑ) = fun s' ↦ ENNReal.ofReal ⟪m.ϕ sa, m.μ s'⟫_ℝ from
    funext fun s' ↦ Real.eNorm_eq_ofReal (m.density_nonneg sa s'), m.lintegral_density_eq_one sa]
  exact ENNReal.one_lt_top

/-- Unit Bochner integral `∫ s', ⟪m.ϕ sa, m.μ s'⟫_ℝ ∂ν = 1` of a low-rank stage density. -/
theorem LowRankStageParam.integral_density_eq_one (m : LowRankStageParam S A ν d) (sa : S × A) :
    ∫ s', ⟪m.ϕ sa, m.μ s'⟫_ℝ ∂ν = 1 := by
  have h := ofReal_integral_eq_lintegral_ofReal (m.integrable_density_apply sa)
    (ae_of_all _ (m.density_nonneg sa))
  rw [m.lintegral_density_eq_one sa] at h
  exact (ENNReal.toReal_ofReal (integral_nonneg (m.density_nonneg sa))).symm.trans (by simp [h])

/-- Low-rank stage transition kernel `P(· | s, a) = ⟪ϕ(s, a), μ(·)⟫ dν` (`main.tex:569`). -/
def lowRankStageKernel [SigmaFinite ν] (m : LowRankStageParam S A ν d) : Kernel (S × A) S :=
  ⟨fun sa ↦ ν.withDensity (fun s' ↦ ENNReal.ofReal ⟪m.ϕ sa, m.μ s'⟫_ℝ),
    MeasureTheory.measurable_withDensity m.measurable_uncurry_density.ennreal_ofReal⟩

@[simp]
theorem lowRankStageKernel_apply [SigmaFinite ν] (m : LowRankStageParam S A ν d) (sa : S × A) :
    lowRankStageKernel m sa = ν.withDensity (fun s' ↦ ENNReal.ofReal ⟪m.ϕ sa, m.μ s'⟫_ℝ) := by
  unfold lowRankStageKernel; rfl

/-- `lowRankStageKernel m` is a Markov kernel. -/
instance instIsMarkovKernel_lowRankStageKernel [SigmaFinite ν] (m : LowRankStageParam S A ν d) :
    IsMarkovKernel (lowRankStageKernel m) where
  isProbabilityMeasure sa := ⟨by
    rw [lowRankStageKernel_apply, withDensity_apply _ .univ, Measure.restrict_univ,
      m.lintegral_density_eq_one sa]⟩

/-- Bochner integration against `lowRankStageKernel m sa` as weighted `ν`-integration. -/
theorem integral_lowRankStageKernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SigmaFinite ν] (m : LowRankStageParam S A ν d) (sa : S × A) (g : S → E) :
    ∫ s', g s' ∂lowRankStageKernel m sa = ∫ s', ⟪m.ϕ sa, m.μ s'⟫_ℝ • g s' ∂ν := by
  rw [lowRankStageKernel_apply, integral_withDensity_eq_integral_toReal_smul
    (m.measurable_density_apply sa).ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun s' ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (m.density_nonneg sa s')])

/-- Episodic low-rank transition kernel `{P_h}_{h < H}` built from stage parameters. -/
def lowRankEpisodicKernel {H : ℕ} [SigmaFinite ν]
    (m : Fin H → LowRankStageParam S A ν d) : EpisodicKernel S A H :=
  ⟨fun h ↦ lowRankStageKernel (m h), fun _ ↦ inferInstance⟩

@[simp]
theorem lowRankEpisodicKernel_kernel {H : ℕ} [SigmaFinite ν]
    (m : Fin H → LowRankStageParam S A ν d) (h : Fin H) :
    (lowRankEpisodicKernel m).kernel h = lowRankStageKernel (m h) := by
  unfold lowRankEpisodicKernel; rfl

/-- Exact integral formula for the Hellinger affinity between two low-rank stage kernels. -/
theorem hellingerAffinity_lowRankStageKernel [SigmaFinite ν]
    (m₁ m₂ : LowRankStageParam S A ν d) (sa : S × A) :
    InformationTheory.hellingerAffinity (lowRankStageKernel m₁ sa) (lowRankStageKernel m₂ sa) =
      ∫ s', Real.sqrt (⟪m₁.ϕ sa, m₁.μ s'⟫_ℝ * ⟪m₂.ϕ sa, m₂.μ s'⟫_ℝ) ∂ν := by
  have hac (m : LowRankStageParam S A ν d) : lowRankStageKernel m sa ≪ ν := by
    rw [lowRankStageKernel_apply]; exact withDensity_absolutelyContinuous ν _
  rw [InformationTheory.hellingerAffinity_eq_integral_of_ac (hac m₁) (hac m₂)]
  refine integral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_withDensity ν (m₁.measurable_density_apply sa).ennreal_ofReal,
    Measure.rnDeriv_withDensity ν (m₂.measurable_density_apply sa).ennreal_ofReal] with s' h₁ h₂
  rw [lowRankStageKernel_apply, lowRankStageKernel_apply, h₁, h₂,
    ENNReal.toReal_ofReal (m₁.density_nonneg sa s'),
    ENNReal.toReal_ofReal (m₂.density_nonneg sa s')]

/-- Exact `L¹(ν)` density-difference formula for `tvDist` between two low-rank stage kernels. -/
theorem tvDist_lowRankStageKernel_eq_integral [SigmaFinite ν]
    (m₁ m₂ : LowRankStageParam S A ν d) (sa : S × A) :
    tvDist (lowRankStageKernel m₁ sa) (lowRankStageKernel m₂ sa) =
      ∫ s', |⟪m₁.ϕ sa, m₁.μ s'⟫_ℝ - ⟪m₂.ϕ sa, m₂.μ s'⟫_ℝ| ∂ν := by
  have h := probTvDist_withDensity_eq_half_integral_abs_sub ν (m₁.measurable_density_apply sa)
    (m₂.measurable_density_apply sa) (m₁.density_nonneg sa) (m₂.density_nonneg sa)
    (m₁.integrable_density_apply sa) (m₂.integrable_density_apply sa)
    (m₁.integral_density_eq_one sa) (m₂.integral_density_eq_one sa)
  rw [probTvDist_def, ← lowRankStageKernel_apply, ← lowRankStageKernel_apply] at h; linarith

/-- Measurability of `sa ↦ tvDist (lowRankStageKernel m₁ sa) (lowRankStageKernel m₂ sa)`. -/
theorem measurable_tvDist_lowRankStageKernel [SigmaFinite ν]
    (m₁ m₂ : LowRankStageParam S A ν d) :
    Measurable (fun sa ↦ tvDist (lowRankStageKernel m₁ sa) (lowRankStageKernel m₂ sa)) := by
  rw [show (fun sa ↦ tvDist (lowRankStageKernel m₁ sa) (lowRankStageKernel m₂ sa)) =
      fun sa ↦ 2 * (∫⁻ s', (ENNReal.ofReal ⟪m₁.ϕ sa, m₁.μ s'⟫_ℝ -
        ENNReal.ofReal ⟪m₂.ϕ sa, m₂.μ s'⟫_ℝ) ∂ν).toReal from funext fun sa ↦ by
    have h := probTvDist_withDensity_eq_lintegral_sub ν
      (m₁.measurable_density_apply sa).ennreal_ofReal
      (m₂.measurable_density_apply sa).ennreal_ofReal
      (m₁.lintegral_density_eq_one sa) (m₂.lintegral_density_eq_one sa)
    rw [probTvDist_def, ← lowRankStageKernel_apply, ← lowRankStageKernel_apply] at h; linarith]
  exact measurable_const.mul ((Measurable.lintegral_prod_right'
    (m₁.measurable_uncurry_density.ennreal_ofReal.sub
      m₂.measurable_uncurry_density.ennreal_ofReal)).ennreal_toReal)

/-- Total-variation distance between two low-rank stage kernels is at most `2`. -/
theorem tvDist_lowRankStageKernel_le_two [SigmaFinite ν]
    (m₁ m₂ : LowRankStageParam S A ν d) (sa : S × A) :
    tvDist (lowRankStageKernel m₁ sa) (lowRankStageKernel m₂ sa) ≤ 2 :=
  tvDist_le_add.trans_eq (by rw [probReal_univ, probReal_univ]; norm_num)

end LowRankKernel

section MartingaleTailEngine

private lemma integrable_of_measurable_bdd {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsFiniteMeasure P] {f : α → ℝ} (hf : Measurable f) (C : ℝ) (h0 : ∀ a, 0 ≤ f a)
    (hC : ∀ a, f a ≤ C) : Integrable f P :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun a ↦ by rw [Real.norm_of_nonneg (h0 a)]; exact hC a)

/-- Multiplicative supermartingale expectation bound: if `u_i` is `ℱ_i`-measurable, `v_i` is
`ℱ_{i+1}`-measurable, both are nonnegative, and `u_i * E[v_i | ℱ_i] ≤ 1` a.s., then
`∫⁻ ∏_{i < k} (u_i v_i) dμ ≤ 1` for every `k ≤ t`. -/
theorem lintegral_prod_supermartingale_le_one {Ω : Type*} {m0 : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
    {t : ℕ} {u v : ℕ → Ω → ℝ}
    (hu_m : ∀ i < t, Measurable[ℱ i] (u i)) (hu_0 : ∀ i < t, ∀ ω, 0 ≤ u i ω)
    (hv_m : ∀ i < t, Measurable[ℱ (i + 1)] (v i)) (hv_0 : ∀ i < t, ∀ ω, 0 ≤ v i ω)
    (hstep : ∀ i < t, ∀ᵐ ω ∂μ.trim (ℱ.le i),
      ENNReal.ofReal (u i ω) * ∫⁻ y, ENNReal.ofReal (v i y) ∂condExpKernel μ (ℱ i) ω ≤ 1) :
    ∀ k ≤ t, Measurable[ℱ k] (fun ω ↦ ∏ i ∈ Finset.range k, (u i ω * v i ω)) ∧
      ∫⁻ ω, ENNReal.ofReal (∏ i ∈ Finset.range k, (u i ω * v i ω)) ∂μ ≤ 1 := by
  intro k hk; induction k with
  | zero => simp [measurable_const]
  | succ k ih =>
    have hkt : k < t := Nat.lt_of_succ_le hk
    obtain ⟨hm_k, hle_k⟩ := ih hkt.le
    have hm_s : Measurable[ℱ (k + 1)] (fun ω ↦ ∏ i ∈ Finset.range (k + 1), (u i ω * v i ω)) := by
      simp_rw [Finset.prod_range_succ]
      exact (hm_k.mono (ℱ.mono k.le_succ) le_rfl).mul
        (((hu_m k hkt).mono (ℱ.mono k.le_succ) le_rfl).mul (hv_m k hkt))
    refine ⟨hm_s, ?_⟩
    let Wk (ω : Ω) : ℝ := ∏ i ∈ Finset.range k, (u i ω * v i ω)
    have hWk_0 (ω : Ω) : 0 ≤ Wk ω := Finset.prod_nonneg fun i hi ↦
      mul_nonneg (hu_0 i (lt_trans (Finset.mem_range.1 hi) hkt) ω)
        (hv_0 i (lt_trans (Finset.mem_range.1 hi) hkt) ω)
    have hvk_m0 : Measurable (v k) := (hv_m k hkt).mono (ℱ.le (k + 1)) le_rfl
    let F (p : Ω × Ω) : ℝ≥0∞ := ENNReal.ofReal (Wk p.1 * u k p.1) * ENNReal.ofReal (v k p.2)
    have hF_m : @Measurable (Ω × Ω) ℝ≥0∞ ((ℱ k).prod m0) _ F :=
      (((hm_k.mul (hu_m k hkt)).ennreal_ofReal).comp (@measurable_fst Ω Ω (ℱ k) m0)).mul
        (hvk_m0.ennreal_ofReal.comp (@measurable_snd Ω Ω (ℱ k) m0))
    rw [show ∫⁻ ω, ENNReal.ofReal (∏ i ∈ Finset.range (k + 1), (u i ω * v i ω)) ∂μ =
        ∫⁻ p, F p ∂((μ.trim (ℱ.le k)) ⊗ₘ condExpKernel μ (ℱ k)) by
      rw [compProd_trim_condExpKernel (ℱ.le k), @lintegral_map Ω (Ω × Ω) m0 ((ℱ k).prod m0) μ F
        Function.diag hF_m ((measurable_id'' (ℱ.le k)).prodMk measurable_id)]
      exact lintegral_congr fun ω ↦ by
        simp only [F, Wk, Function.diag, Finset.prod_range_succ, ← mul_assoc,
          ENNReal.ofReal_mul (mul_nonneg (hWk_0 ω) (hu_0 k hkt ω))],
      Measure.lintegral_compProd hF_m]
    refine (lintegral_mono_ae ?_).trans
      ((lintegral_trim (ℱ.le k) hm_k.ennreal_ofReal).trans_le hle_k)
    filter_upwards [hstep k hkt] with ω hω; dsimp only [F]
    rw [lintegral_const_mul _ hvk_m0.ennreal_ofReal, ENNReal.ofReal_mul (hWk_0 ω), mul_assoc]
    exact (mul_le_mul_right hω _).trans_eq (mul_one _)

private lemma markov_measureReal_gt_le {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {W : Ω → ℝ} (hW_m : Measurable W)
    (hW_int : ∫⁻ ω, ENNReal.ofReal (W ω) ∂μ ≤ 1) {η : ℝ} (hη : 0 < η) :
    μ.real {ω | 1 / η < W ω} ≤ η := by
  have hmk := mul_meas_ge_le_lintegral₀ (μ := μ) hW_m.ennreal_ofReal.aemeasurable
    (ENNReal.ofReal (1 / η))
  have hle1 : (ENNReal.ofReal η)⁻¹ * μ {ω | 1 / η < W ω} ≤ 1 := by
    rw [← ENNReal.ofReal_inv_of_pos hη, ← one_div]
    exact (mul_le_mul_right (measure_mono fun _ hω ↦ ENNReal.ofReal_le_ofReal (le_of_lt hω)) _)
      |>.trans (hmk.trans hW_int)
  have hmu_le : μ {ω | 1 / η < W ω} ≤ ENNReal.ofReal η := by
    rw [show μ {ω | 1 / η < W ω} = ENNReal.ofReal η * ((ENNReal.ofReal η)⁻¹ * μ {ω | 1 / η < W ω})
      by rw [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_ne_zero_iff.2 hη)
        ENNReal.ofReal_ne_top, one_mul]]
    exact (mul_le_mul_right hle1 _).trans_eq (mul_one _)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmu_le).trans_eq (ENNReal.toReal_ofReal hη.le)

private lemma lintegral_exp_secant_step {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsProbabilityMeasure P] {x : α → ℝ} (hx_m : Measurable x) (hx_0 : ∀ a, 0 ≤ x a)
    (hx_1 : ∀ a, x a ≤ 1) {lam c : ℝ} (hc : Real.exp lam - 1 ≤ c) :
    ENNReal.ofReal (Real.exp (-c * ∫ a, x a ∂P)) *
      ∫⁻ a, ENNReal.ofReal (Real.exp (lam * x a)) ∂P ≤ 1 := by
  have hx_int := integrable_of_measurable_bdd (P := P) hx_m 1 hx_0 hx_1
  have hexp_int := integrable_of_measurable_bdd (P := P) ((hx_m.const_mul lam).exp)
    (Real.exp |lam|) (fun _ ↦ (Real.exp_pos _).le) fun a ↦ Real.exp_le_exp.2 <|
      (le_abs_self _).trans ((abs_mul _ _).trans_le
        (by rw [abs_of_nonneg (hx_0 a)]; exact mul_le_of_le_one_right (abs_nonneg _) (hx_1 a)))
  have hpt (a : α) : Real.exp (lam * x a) ≤ 1 + c * x a := by
    have hcv := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ lam) (sub_nonneg.2 (hx_1 a))
      (hx_0 a) (sub_add_cancel 1 (x a))
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hcv
    rw [mul_comm (x a) lam] at hcv
    nlinarith [hx_0 a]
  have hint_le : ∫ a, Real.exp (lam * x a) ∂P ≤ Real.exp (c * ∫ a, x a ∂P) := by
    have hmono := integral_mono (g := fun a ↦ 1 + c * x a) hexp_int
      ((integrable_const (1 : ℝ)).add (hx_int.const_mul c)) hpt
    rw [integral_add (f := fun _ ↦ (1 : ℝ)) (g := fun a ↦ c * x a) (integrable_const (1 : ℝ))
      (hx_int.const_mul c), integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_const_mul] at hmono
    exact hmono.trans (by linarith [Real.add_one_le_exp (c * ∫ a, x a ∂P)])
  rw [← ofReal_integral_eq_lintegral_ofReal hexp_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact ENNReal.ofReal_le_one.2 <| (mul_le_mul_of_nonneg_left hint_le (Real.exp_pos _).le).trans_eq
    (by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero)

private lemma measureReal_exp_secant_tail {Ω : Type*} {m0 : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
    {t : ℕ} {X mX : ℕ → Ω → ℝ} {lam c : ℝ} (hc : Real.exp lam - 1 ≤ c)
    (hX_m : ∀ i < t, Measurable[ℱ (i + 1)] (X i))
    (hX_0 : ∀ i < t, ∀ ω, 0 ≤ X i ω) (hX_1 : ∀ i < t, ∀ ω, X i ω ≤ 1)
    (hmX_m : ∀ i < t, Measurable[ℱ i] (mX i))
    (hmean : ∀ i < t, ∀ᵐ ω ∂μ.trim (ℱ.le i), ∫ y, X i y ∂condExpKernel μ (ℱ i) ω = mX i ω)
    {δ' : ℝ} (hδ' : 0 < δ') :
    μ.real {ω | Real.log (1 / δ') < lam * (∑ i ∈ Finset.range t, X i ω) -
        c * ∑ i ∈ Finset.range t, mX i ω} ≤ δ' := by
  let u (i : ℕ) (ω : Ω) : ℝ := Real.exp (-c * mX i ω)
  let v (i : ℕ) (ω : Ω) : ℝ := Real.exp (lam * X i ω)
  have hstep : ∀ i < t, ∀ᵐ ω ∂μ.trim (ℱ.le i),
      ENNReal.ofReal (u i ω) * ∫⁻ y, ENNReal.ofReal (v i y) ∂condExpKernel μ (ℱ i) ω ≤ 1 := by
    intro i hi; filter_upwards [hmean i hi] with ω hω
    have h := lintegral_exp_secant_step (P := condExpKernel μ (ℱ i) ω)
      ((hX_m i hi).mono (ℱ.le _) le_rfl) (hX_0 i hi) (hX_1 i hi) hc
    rwa [hω] at h
  obtain ⟨hm_t, hle_t⟩ := lintegral_prod_supermartingale_le_one (u := u) (v := v)
    (fun i hi ↦ ((hmX_m i hi).const_mul _).exp) (fun _ _ _ ↦ (Real.exp_pos _).le)
    (fun i hi ↦ ((hX_m i hi).const_mul _).exp) (fun _ _ _ ↦ (Real.exp_pos _).le) hstep t le_rfl
  refine (measureReal_mono fun ω hω ↦ ?_).trans
    (markov_measureReal_gt_le (hm_t.mono (ℱ.le t) le_rfl) hle_t hδ')
  dsimp only [Set.mem_ofPred_eq] at hω ⊢
  rw [show ∏ i ∈ Finset.range t, (u i ω * v i ω) =
      Real.exp (lam * (∑ i ∈ Finset.range t, X i ω) - c * ∑ i ∈ Finset.range t, mX i ω) by
    simp_rw [u, v, ← Real.exp_add]; rw [← Real.exp_sum]; congr 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring,
    ← Real.exp_log (one_div_pos.2 hδ')]
  exact Real.exp_lt_exp.2 hω

/-- **Multiplicative Martingale Bernstein Upper Tail** (`[0, 1]`-valued adapted sequence). -/
theorem measureReal_sum_gt_three_halves_condMean_le {Ω : Type*} {m0 : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
    {t : ℕ} {X mX : ℕ → Ω → ℝ} (hX_m : ∀ i < t, Measurable[ℱ (i + 1)] (X i))
    (hX_0 : ∀ i < t, ∀ ω, 0 ≤ X i ω) (hX_1 : ∀ i < t, ∀ ω, X i ω ≤ 1)
    (hmX_m : ∀ i < t, Measurable[ℱ i] (mX i))
    (hmean : ∀ i < t, ∀ᵐ ω ∂μ.trim (ℱ.le i), ∫ y, X i y ∂condExpKernel μ (ℱ i) ω = mX i ω)
    {δ' : ℝ} (hδ' : 0 < δ') :
    let Bad := {ω | (3 / 2) * (∑ i ∈ Finset.range t, mX i ω) + 2 * Real.log (1 / δ') <
      ∑ i ∈ Finset.range t, X i ω}
    MeasurableSet Bad ∧ μ.real Bad ≤ δ' := by
  have hexp : Real.exp (1 / 2) - 1 ≤ 3 / 4 := by
    have hbase : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
    have hpow : (5 / 6 : ℝ) ^ 3 ≤ Real.exp (-(1 / 2 : ℝ)) :=
      (pow_le_pow_left₀ (by norm_num) hbase 3).trans_eq
        ((Real.exp_nat_mul (-(1 / 6 : ℝ)) 3).symm.trans (by congr 1; push_cast; ring))
    have hmul : (5 / 6 : ℝ) ^ 3 * Real.exp (1 / 2 : ℝ) ≤ 1 :=
      (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])
    linarith
  exact ⟨measurableSet_lt ((measurable_const.mul (Finset.measurable_sum _ fun i hi ↦
      (hmX_m i (Finset.mem_range.1 hi)).mono (ℱ.le _) le_rfl)).add measurable_const)
    (Finset.measurable_sum _ fun i hi ↦ (hX_m i (Finset.mem_range.1 hi)).mono (ℱ.le _) le_rfl),
    (measureReal_mono fun _ hω ↦ by dsimp only [Set.mem_ofPred_eq] at hω ⊢; linarith).trans
      (measureReal_exp_secant_tail hexp hX_m hX_0 hX_1 hmX_m hmean hδ')⟩

/-- **Multiplicative Martingale Bernstein Lower Tail** (`[0, 1]`-valued adapted sequence). -/
theorem measureReal_condMean_gt_two_sum_le {Ω : Type*} {m0 : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
    {t : ℕ} {X mX : ℕ → Ω → ℝ} (hX_m : ∀ i < t, Measurable[ℱ (i + 1)] (X i))
    (hX_0 : ∀ i < t, ∀ ω, 0 ≤ X i ω) (hX_1 : ∀ i < t, ∀ ω, X i ω ≤ 1)
    (hmX_m : ∀ i < t, Measurable[ℱ i] (mX i))
    (hmean : ∀ i < t, ∀ᵐ ω ∂μ.trim (ℱ.le i), ∫ y, X i y ∂condExpKernel μ (ℱ i) ω = mX i ω)
    {δ' : ℝ} (hδ' : 0 < δ') :
    let Bad := {ω | 2 * (∑ i ∈ Finset.range t, X i ω) + 4 * Real.log (1 / δ') <
      ∑ i ∈ Finset.range t, mX i ω}
    MeasurableSet Bad ∧ μ.real Bad ≤ δ' := by
  have hexp : Real.exp (-(1 / 2 : ℝ)) - 1 ≤ -(1 / 4 : ℝ) := by
    have h12 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    have hmul : (3 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) ≤ 1 :=
      (mul_le_mul_of_nonneg_right h12 (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
    linarith
  exact ⟨measurableSet_lt ((measurable_const.mul (Finset.measurable_sum _ fun i hi ↦
      (hX_m i (Finset.mem_range.1 hi)).mono (ℱ.le _) le_rfl)).add measurable_const)
    (Finset.measurable_sum _ fun i hi ↦ (hmX_m i (Finset.mem_range.1 hi)).mono (ℱ.le _) le_rfl),
    (measureReal_mono fun _ hω ↦ by dsimp only [Set.mem_ofPred_eq] at hω ⊢; linarith).trans
      (measureReal_exp_secant_tail hexp hX_m hX_0 hX_1 hmX_m hmean hδ')⟩

end MartingaleTailEngine

end Papers.arxiv_2402_10810
