module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Changbing Hu, Junyuan Yang, James D. Johnson, and Jiaxu Li, "Modeling the distribution of insulin
in pancreas", arXiv:2406.00458 (v1), https://arxiv.org/abs/2406.00458v1. Original paper copyright
(c) 2024 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Semigroups.Duhamel
public import Papers.arxiv_2406_00458.AdvDiffSemigroup
public import TauCeti.Analysis.Semigroups.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Hille--Yosida Integrated Semigroup and Duhamel Convolution on `SpaceY`

Constructs the diagonal product resolvent `advDiffYResolventCLM : SpaceY p.L →L[ℝ] SpaceYBC p`,
the concrete Hille--Yosida integrated semigroup `advDiffIntegratedSemigroup`, and the integrated-
semigroup Duhamel convolution `advDiffIntegratedConv` for the non-densely defined advection--
diffusion operator on `SpaceY p.L`. Standard Lean axioms only.
-/

public section

open Filter MeasureTheory Set TauCeti.Semigroups
open scoped NNReal Topology unitInterval

namespace Papers.arxiv_2406_00458

private lemma l2_pair_norm_le {M a b c d : ℝ}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hM : 0 ≤ M) (ha : a ≤ M * c) (hb : b ≤ M * d) :
    Real.sqrt (a ^ 2 + b ^ 2) ≤ M * Real.sqrt (c ^ 2 + d ^ 2) := by
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg hM (Real.sqrt_nonneg _), ?_⟩
  calc a ^ 2 + b ^ 2 ≤ (M * c) ^ 2 + (M * d) ^ 2 :=
        add_le_add (pow_le_pow_left₀ ha0 ha 2) (pow_le_pow_left₀ hb0 hb 2)
    _ = M ^ 2 * (c ^ 2 + d ^ 2) := by ring
    _ = (M * Real.sqrt (c ^ 2 + d ^ 2)) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by positivity)]

private lemma max_alpha_ge_one (p : Params) : 1 ≤ max p.α₁ p.α₂ := le_trans p.hα₁ (le_max_left _ _)

private lemma max_alpha_nonneg (p : Params) : 0 ≤ max p.α₁ p.α₂ :=
  zero_le_one.trans (max_alpha_ge_one p)

private lemma norm_advDiffSemigroup_realOperator_le (p : Params) {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    ‖(advDiffSemigroup p hε).realOperator t‖ ≤ max p.α₁ p.α₂ := by
  rcases le_or_gt 0 t with ht | ht
  · simpa only [zero_mul, Real.exp_zero, mul_one] using
      (hasGrowthBound_advDiffSemigroup p hε).bound t ht
  · rw [(advDiffSemigroup p hε).realOperator_of_nonpos ht.le]
    exact ContinuousLinearMap.norm_id_le.trans (max_alpha_ge_one p)

/-! ### 1. Product resolvent on `SpaceY p.L` -/

/-- Diagonal product resolvent `R_Y(λ) : SpaceY p.L →L[ℝ] SpaceYBC p` acting componentwise by
`advDiffResolventCLM` with boundary ratios `p.α₁` and `p.α₂`. -/
noncomputable def advDiffYResolventCLM (p : Params) {ε : ℝ} (hε : 0 < ε)
    {lam : ℝ} (hlam : 0 < lam) : SpaceY p.L →L[ℝ] SpaceYBC p :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ WithLp.toLp 2
        (advDiffResolventCLM hε p.hc p.hL p.hα₁ hlam y.ofLp.1,
         advDiffResolventCLM hε p.hc p.hL p.hα₂ hlam y.ofLp.2)
      map_add' := fun x y ↦ WithLp.ofLp_injective 2 <| Prod.ext
        (map_add (advDiffResolventCLM hε p.hc p.hL p.hα₁ hlam) x.ofLp.1 y.ofLp.1)
        (map_add (advDiffResolventCLM hε p.hc p.hL p.hα₂ hlam) x.ofLp.2 y.ofLp.2)
      map_smul' := fun r x ↦ WithLp.ofLp_injective 2 <| Prod.ext
        (map_smul (advDiffResolventCLM hε p.hc p.hL p.hα₁ hlam) r x.ofLp.1)
        (map_smul (advDiffResolventCLM hε p.hc p.hL p.hα₂ hlam) r x.ofLp.2) }
    (max p.α₁ p.α₂ / lam)
    (fun y ↦ by
      change ‖WithLp.toLp 2 (advDiffResolventCLM hε p.hc p.hL p.hα₁ hlam y.ofLp.1,
          advDiffResolventCLM hε p.hc p.hL p.hα₂ hlam y.ofLp.2)‖ ≤ (max p.α₁ p.α₂ / lam) * ‖y‖
      rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2]
      refine l2_pair_norm_le (norm_nonneg _) (norm_nonneg _)
        (div_nonneg (max_alpha_nonneg p) hlam.le)
        (((advDiffResolventCLM hε p.hc p.hL p.hα₁ hlam).le_opNorm y.ofLp.1).trans
          (mul_le_mul_of_nonneg_right ((norm_advDiffResolventCLM_le hε p.hc p.hL p.hα₁ hlam).trans
            (div_le_div_of_nonneg_right (le_max_left _ _) hlam.le)) (norm_nonneg _)))
        (((advDiffResolventCLM hε p.hc p.hL p.hα₂ hlam).le_opNorm y.ofLp.2).trans
          (mul_le_mul_of_nonneg_right ((norm_advDiffResolventCLM_le hε p.hc p.hL p.hα₂ hlam).trans
            (div_le_div_of_nonneg_right (le_max_right _ _) hlam.le)) (norm_nonneg _))))

theorem advDiffYResolventCLM_apply_fst (p : Params) {ε : ℝ} (hε : 0 < ε)
    {lam : ℝ} (hlam : 0 < lam) (y : SpaceY p.L) : (advDiffYResolventCLM p hε hlam y).ofLp.1 =
      advDiffResolventCLM hε p.hc p.hL p.hα₁ hlam y.ofLp.1 := by rfl

theorem advDiffYResolventCLM_apply_snd (p : Params) {ε : ℝ} (hε : 0 < ε)
    {lam : ℝ} (hlam : 0 < lam) (y : SpaceY p.L) : (advDiffYResolventCLM p hε hlam y).ofLp.2 =
      advDiffResolventCLM hε p.hc p.hL p.hα₂ hlam y.ofLp.2 := by rfl

/-- Operator norm bound `‖R_Y(λ)‖ ≤ max α₁ α₂ / λ`. -/
theorem norm_advDiffYResolventCLM_le (p : Params) {ε : ℝ} (hε : 0 < ε)
    {lam : ℝ} (hlam : 0 < lam) : ‖advDiffYResolventCLM p hε hlam‖ ≤ max p.α₁ p.α₂ / lam :=
  LinearMap.mkContinuous_norm_le _ (div_nonneg (max_alpha_nonneg p) hlam.le) _

private lemma norm_smul_advDiffYResolventCLM_le (p : Params) {ε : ℝ} (hε : 0 < ε)
    {lam : ℝ} (hlam : 0 < lam) (y : SpaceY p.L) :
    ‖lam • advDiffYResolventCLM p hε hlam y‖ ≤ max p.α₁ p.α₂ * ‖y‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam]
  exact ((mul_le_mul_of_nonneg_left (((advDiffYResolventCLM p hε hlam).le_opNorm y).trans
    (mul_le_mul_of_nonneg_right (norm_advDiffYResolventCLM_le p hε hlam) (norm_nonneg _)))
    hlam.le)).trans_eq (by field_simp [hlam.ne'])

/-- Full resolvent identity on `SpaceY p.L`:
`R_Y(λ) y - R_Y(μ) y = (μ - λ) • R_Y(μ) (ι (R_Y(λ) y))`. -/
theorem advDiffYResolventCLM_sub_eq (p : Params) {ε : ℝ} (hε : 0 < ε)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (y : SpaceY p.L) :
    advDiffYResolventCLM p hε hlam y - advDiffYResolventCLM p hε hmu y =
      (mu - lam) •
        advDiffYResolventCLM p hε hmu (spaceYBCIncl p (advDiffYResolventCLM p hε hlam y)) := by
  apply WithLp.ofLp_injective 2; refine Prod.ext ?_ ?_
  · simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Prod.fst_sub, Prod.smul_fst,
      advDiffYResolventCLM_apply_fst, spaceYBCIncl_apply_fst]
    exact advDiffResolventCLM_sub_eq hε p.hc p.hL p.hα₁ hlam hmu y.ofLp.1
  · simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Prod.snd_sub, Prod.smul_snd,
      advDiffYResolventCLM_apply_snd, spaceYBCIncl_apply_snd]
    exact advDiffResolventCLM_sub_eq hε p.hc p.hL p.hα₂ hlam hmu y.ofLp.2

private lemma advDiffSemigroup_mem_domain_iff (p : Params) {ε : ℝ} (hε : 0 < ε)
    (u : SpaceYBC p) :
    u ∈ (advDiffSemigroup p hε).domain ↔
      u.ofLp.1 ∈ (advDiffScalarSemigroup hε p.hc p.hL p.hα₁).domain ∧
      u.ofLp.2 ∈ (advDiffScalarSemigroup hε p.hc p.hL p.hα₂).domain := by
  let S := advDiffSemigroup p hε
  let S₁ := advDiffScalarSemigroup hε p.hc p.hL p.hα₁
  let S₂ := advDiffScalarSemigroup hε p.hc p.hL p.hα₂
  let π₁ := WithLp.fstL 2 ℝ (SpaceXBC p.L p.α₁ p.hL) (SpaceXBC p.L p.α₂ p.hL)
  let π₂ := WithLp.sndL 2 ℝ (SpaceXBC p.L p.α₁ p.hL) (SpaceXBC p.L p.α₂ p.hL)
  rw [S.mem_domain_iff_tendsto, S₁.mem_domain_iff_tendsto, S₂.mem_domain_iff_tendsto]
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨⟨w.ofLp.1, (π₁.continuous.continuousAt.tendsto.comp hw).congr'
    (Eventually.of_forall fun t ↦ by
      simp only [Function.comp_apply, map_smul, map_sub, π₁, WithLp.fstL_apply]
      change (1 / t) • (((S.realOperator t) u).ofLp.1 - u.ofLp.1) = _
      rw [advDiffSemigroup_realOperator_fst])⟩,
    ⟨w.ofLp.2, (π₂.continuous.continuousAt.tendsto.comp hw).congr'
    (Eventually.of_forall fun t ↦ by
      simp only [Function.comp_apply, map_smul, map_sub, π₂, WithLp.sndL_apply]
      change (1 / t) • (((S.realOperator t) u).ofLp.2 - u.ofLp.2) = _
      rw [advDiffSemigroup_realOperator_snd])⟩⟩, ?_⟩
  rintro ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩
  refine ⟨WithLp.toLp 2 (w₁, w₂), ((WithLp.prod_continuous_toLp 2
    (SpaceXBC p.L p.α₁ p.hL) (SpaceXBC p.L p.α₂ p.hL)).continuousAt.tendsto.comp
    (hw₁.prodMk_nhds hw₂)).congr' (Eventually.of_forall fun t ↦
    WithLp.ofLp_injective 2 (Prod.ext
      (by simp only [Function.comp_apply, WithLp.ofLp_toLp, WithLp.ofLp_smul, WithLp.ofLp_sub,
          Prod.smul_fst, Prod.fst_sub]; rw [advDiffSemigroup_realOperator_fst])
      (by simp only [Function.comp_apply, WithLp.ofLp_toLp, WithLp.ofLp_smul, WithLp.ofLp_sub,
          Prod.smul_snd, Prod.snd_sub]; rw [advDiffSemigroup_realOperator_snd])))⟩

private lemma advDiffSemigroup_generator_fst (p : Params) {ε : ℝ} (hε : 0 < ε)
    {u : SpaceYBC p} (hu : u ∈ (advDiffSemigroup p hε).generator.domain) :
    ((advDiffSemigroup p hε).generator ⟨u, hu⟩).ofLp.1 =
      (advDiffScalarSemigroup hε p.hc p.hL p.hα₁).generator ⟨u.ofLp.1,
        (advDiffScalarSemigroup hε p.hc p.hL p.hα₁).generator_domain.symm ▸
          ((advDiffSemigroup_mem_domain_iff p hε u).mp
            ((advDiffSemigroup p hε).generator_domain ▸ hu)).1⟩ :=
  let S := advDiffSemigroup p hε; let hu' := S.generator_domain ▸ hu
  let π₁ := WithLp.fstL 2 ℝ (SpaceXBC p.L p.α₁ p.hL) (SpaceXBC p.L p.α₂ p.hL)
  ((advDiffScalarSemigroup hε p.hc p.hL p.hα₁).generator_eq_of_tendsto
    ((advDiffSemigroup_mem_domain_iff p hε u).mp hu').1
    ((π₁.continuous.continuousAt.tendsto.comp (S.generator_tendsto ⟨u, hu'⟩)).congr'
      (Eventually.of_forall fun t ↦ by
        simp only [Function.comp_apply, map_smul, map_sub, π₁, WithLp.fstL_apply]
        change (1 / t) • (((S.realOperator t) u).ofLp.1 - u.ofLp.1) = _
        rw [advDiffSemigroup_realOperator_fst]))).symm

private lemma advDiffSemigroup_generator_snd (p : Params) {ε : ℝ} (hε : 0 < ε)
    {u : SpaceYBC p} (hu : u ∈ (advDiffSemigroup p hε).generator.domain) :
    ((advDiffSemigroup p hε).generator ⟨u, hu⟩).ofLp.2 =
      (advDiffScalarSemigroup hε p.hc p.hL p.hα₂).generator ⟨u.ofLp.2,
        (advDiffScalarSemigroup hε p.hc p.hL p.hα₂).generator_domain.symm ▸
          ((advDiffSemigroup_mem_domain_iff p hε u).mp
            ((advDiffSemigroup p hε).generator_domain ▸ hu)).2⟩ :=
  let S := advDiffSemigroup p hε; let hu' := S.generator_domain ▸ hu
  let π₂ := WithLp.sndL 2 ℝ (SpaceXBC p.L p.α₁ p.hL) (SpaceXBC p.L p.α₂ p.hL)
  ((advDiffScalarSemigroup hε p.hc p.hL p.hα₂).generator_eq_of_tendsto
    ((advDiffSemigroup_mem_domain_iff p hε u).mp hu').2
    ((π₂.continuous.continuousAt.tendsto.comp (S.generator_tendsto ⟨u, hu'⟩)).congr'
      (Eventually.of_forall fun t ↦ by
        simp only [Function.comp_apply, map_smul, map_sub, π₂, WithLp.sndL_apply]
        change (1 / t) • (((S.realOperator t) u).ofLp.2 - u.ofLp.2) = _
        rw [advDiffSemigroup_realOperator_snd]))).symm

private lemma isResolventAt_advDiffScalar (p : Params) {ε : ℝ} (hε : 0 < ε)
    {α : ℝ} (hα : 1 ≤ α) {lam : ℝ} (hlam : 0 < lam) :
    (advDiffScalarSemigroup hε p.hc p.hL hα).generator.IsResolventAt lam
      ((advDiffResolventCLM hε p.hc p.hL hα hlam).comp (spaceXBCIncl p.L α p.hL)) := by
  have hmem := mem_resolventSet_advDiffScalarOp hε p.hc p.hL hα hlam
  have heq := resolvent_advDiffScalarOp_eq hε p.hc p.hL hα hlam
  rw [← advDiffScalarSemigroup_generator hε p.hc p.hL hα] at hmem heq
  exact heq ▸ LinearPMap.isResolventAt_resolvent hmem

/-- `advDiffYResolventCLM p hε hlam ∘ spaceYBCIncl p` is the resolvent of
`(advDiffSemigroup p hε).generator` at every `λ > 0`. -/
theorem isResolventAt_advDiffYResolventCLM (p : Params) {ε : ℝ} (hε : 0 < ε)
    {lam : ℝ} (hlam : 0 < lam) :
    (advDiffSemigroup p hε).generator.IsResolventAt lam
      ((advDiffYResolventCLM p hε hlam).comp (spaceYBCIncl p)) := by
  let S := advDiffSemigroup p hε; let S₁ := advDiffScalarSemigroup hε p.hc p.hL p.hα₁
  let S₂ := advDiffScalarSemigroup hε p.hc p.hL p.hα₂
  have hres₁ := isResolventAt_advDiffScalar p hε p.hα₁ hlam
  have hres₂ := isResolventAt_advDiffScalar p hε p.hα₂ hlam
  have hmem : ∀ ψ : SpaceYBC p,
      ((advDiffYResolventCLM p hε hlam).comp (spaceYBCIncl p)) ψ ∈ S.generator.domain := by
    intro ψ; rw [S.generator_domain, advDiffSemigroup_mem_domain_iff]
    exact ⟨(by have h := hres₁.mem_domain ψ.ofLp.1; rw [S₁.generator_domain] at h
               simpa only [ContinuousLinearMap.comp_apply, advDiffYResolventCLM_apply_fst,
                 spaceYBCIncl_apply_fst, spaceXBCIncl_apply] using h),
      (by have h := hres₂.mem_domain ψ.ofLp.2; rw [S₂.generator_domain] at h
          simpa only [ContinuousLinearMap.comp_apply, advDiffYResolventCLM_apply_snd,
            spaceYBCIncl_apply_snd, spaceXBCIncl_apply] using h)⟩
  refine ⟨hmem, fun ψ ↦ WithLp.ofLp_injective 2 (Prod.ext ?_ ?_), fun φ ↦ ?_⟩
  · rw [WithLp.ofLp_sub, WithLp.ofLp_smul, Prod.fst_sub, Prod.smul_fst,
      advDiffSemigroup_generator_fst p hε (hmem ψ)]
    simpa only [ContinuousLinearMap.comp_apply, advDiffYResolventCLM_apply_fst,
      spaceYBCIncl_apply_fst, spaceXBCIncl_apply] using hres₁.smul_sub_apply ψ.ofLp.1
  · rw [WithLp.ofLp_sub, WithLp.ofLp_smul, Prod.snd_sub, Prod.smul_snd,
      advDiffSemigroup_generator_snd p hε (hmem ψ)]
    simpa only [ContinuousLinearMap.comp_apply, advDiffYResolventCLM_apply_snd,
      spaceYBCIncl_apply_snd, spaceXBCIncl_apply] using hres₂.smul_sub_apply ψ.ofLp.2
  · have hdom := (advDiffSemigroup_mem_domain_iff p hε φ.1).mp (S.generator_domain ▸ φ.2)
    apply WithLp.ofLp_injective 2; refine Prod.ext ?_ ?_
    · rw [ContinuousLinearMap.comp_apply, advDiffYResolventCLM_apply_fst, spaceYBCIncl_apply_fst,
        WithLp.ofLp_sub, WithLp.ofLp_smul, Prod.fst_sub, Prod.smul_fst,
        advDiffSemigroup_generator_fst p hε φ.2]
      simpa only [ContinuousLinearMap.comp_apply, spaceXBCIncl_apply] using
        hres₁.apply_smul_sub ⟨φ.1.ofLp.1, S₁.generator_domain.symm ▸ hdom.1⟩
    · rw [ContinuousLinearMap.comp_apply, advDiffYResolventCLM_apply_snd, spaceYBCIncl_apply_snd,
        WithLp.ofLp_sub, WithLp.ofLp_smul, Prod.snd_sub, Prod.smul_snd,
        advDiffSemigroup_generator_snd p hε φ.2]
      simpa only [ContinuousLinearMap.comp_apply, spaceXBCIncl_apply] using
        hres₂.apply_smul_sub ⟨φ.1.ofLp.2, S₂.generator_domain.symm ▸ hdom.2⟩

/-- Strong approximation of `R_Y(1) y` by `R_Y(1) (ι (λ R_Y(λ) y))` for every `y : SpaceY p.L`. -/
theorem tendsto_smul_advDiffYResolventCLM_incl (p : Params) {ε : ℝ} (hε : 0 < ε) (y : SpaceY p.L) :
    Tendsto (fun lam : ℝ ↦ if hlam : 0 < lam then advDiffYResolventCLM p hε zero_lt_one
        (spaceYBCIncl p (lam • advDiffYResolventCLM p hε hlam y)) else 0)
      atTop (𝓝 (advDiffYResolventCLM p hε zero_lt_one y)) := by
  have hscalar : Tendsto (fun lam : ℝ ↦ lam / (lam - 1)) atTop (𝓝 (1 : ℝ)) := by
    have hinv : Tendsto (fun lam : ℝ ↦ 1 - lam⁻¹) atTop (𝓝 (1 : ℝ)) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero
    exact ((@inv_one ℝ _ ▸ hinv.inv₀ one_ne_zero)).congr'
      (by filter_upwards [eventually_gt_atTop (1 : ℝ)] with lam hlam
          have hne : lam ≠ 0 := (zero_lt_one.trans hlam).ne'
          have hne1 : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam.ne'; field_simp [hne, hne1])
  have hRlam : Tendsto
      (fun lam : ℝ ↦ if hlam : 0 < lam then advDiffYResolventCLM p hε hlam y else 0)
      atTop (𝓝 (0 : SpaceYBC p)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      ((tendsto_const_nhds (x := max p.α₁ p.α₂ * ‖y‖)).div_atTop tendsto_id)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam; split_ifs with h'
    · exact ((advDiffYResolventCLM p hε h').le_opNorm y |>.trans (mul_le_mul_of_nonneg_right
        (norm_advDiffYResolventCLM_le p hε h') (norm_nonneg _))).trans_eq (by dsimp only [id]; ring)
    · exact absurd hlam h'
  have hprod := hscalar.smul (by simpa only [sub_zero] using
    (tendsto_const_nhds (x := advDiffYResolventCLM p hε zero_lt_one y)).sub hRlam)
  rw [one_smul] at hprod; refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with lam hlam
  have hlam0 : 0 < lam := zero_lt_one.trans hlam; split_ifs
  have hid' : advDiffYResolventCLM p hε zero_lt_one y - advDiffYResolventCLM p hε hlam0 y =
      (lam - 1) • advDiffYResolventCLM p hε zero_lt_one
        (spaceYBCIncl p (advDiffYResolventCLM p hε hlam0 y)) := by
    rw [← neg_sub (advDiffYResolventCLM p hε hlam0 y),
      advDiffYResolventCLM_sub_eq p hε hlam0 zero_lt_one y, ← neg_smul, neg_sub]
  rw [hid', smul_smul, div_mul_cancel₀ _ (sub_ne_zero.mpr hlam.ne'), map_smul, map_smul]

/-! ### 2. Concrete Hille--Yosida integrated semigroup -/

private noncomputable def integratedSemigroupLift (p : Params) {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    SpaceYBC p →L[ℝ] SpaceYBC p :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ v - (advDiffSemigroup p hε).realOperator t v +
        ∫ s in (0 : ℝ)..(max t 0), (advDiffSemigroup p hε).realOperator s v
      map_add' := fun v₁ v₂ ↦ by
        simp only [map_add]
        rw [intervalIntegral.integral_add
          (((advDiffSemigroup p hε).continuous_realOperator_apply v₁).intervalIntegrable 0 _)
          (((advDiffSemigroup p hε).continuous_realOperator_apply v₂).intervalIntegrable 0 _)]; abel
      map_smul' := fun r v ↦ by
        simp only [map_smul, RingHom.id_apply, intervalIntegral.integral_smul, smul_add, smul_sub] }
    (1 + max p.α₁ p.α₂ + max t 0 * max p.α₁ p.α₂)
    (fun v ↦ by
      have hSt : ‖(advDiffSemigroup p hε).realOperator t v‖ ≤ max p.α₁ p.α₂ * ‖v‖ :=
        ((advDiffSemigroup p hε).realOperator t).le_opNorm v |>.trans (mul_le_mul_of_nonneg_right
          (norm_advDiffSemigroup_realOperator_le p hε t) (norm_nonneg _))
      have hint : ‖∫ s in (0 : ℝ)..(max t 0), (advDiffSemigroup p hε).realOperator s v‖ ≤
          max t 0 * max p.α₁ p.α₂ * ‖v‖ := by
        have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := max t 0)
          (C := max p.α₁ p.α₂ * ‖v‖) (f := fun s ↦ (advDiffSemigroup p hε).realOperator s v)
          fun s _ ↦ ((advDiffSemigroup p hε).realOperator s).le_opNorm v |>.trans
            (mul_le_mul_of_nonneg_right (norm_advDiffSemigroup_realOperator_le p hε s)
              (norm_nonneg _))
        rw [sub_zero, abs_of_nonneg (le_max_right t 0)] at hb; linarith
      exact (norm_add_le _ _).trans
        ((add_le_add ((norm_sub_le _ _).trans (add_le_add le_rfl hSt)) hint).trans_eq (by ring)))

private lemma norm_integratedSemigroupLift_le (p : Params) {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    ‖integratedSemigroupLift p hε t‖ ≤ 1 + max p.α₁ p.α₂ + max t 0 * max p.α₁ p.α₂ :=
  LinearMap.mkContinuous_norm_le _ (by have hM := max_alpha_nonneg p; positivity) _

/-- Concrete Hille--Yosida integrated semigroup `W(t) : SpaceY p.L →L[ℝ] SpaceYBC p` defined by
`W(t) y = R₁ y - S(t) (R₁ y) + ∫₀^{max t 0} S(s) (R₁ y) ds`. -/
noncomputable def advDiffIntegratedSemigroup (p : Params) {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    SpaceY p.L →L[ℝ] SpaceYBC p :=
  (integratedSemigroupLift p hε t).comp (advDiffYResolventCLM p hε zero_lt_one)

theorem advDiffIntegratedSemigroup_apply (p : Params) {ε : ℝ} (hε : 0 < ε) (t : ℝ)
    (y : SpaceY p.L) : advDiffIntegratedSemigroup p hε t y =
      advDiffYResolventCLM p hε zero_lt_one y -
      (advDiffSemigroup p hε).realOperator t (advDiffYResolventCLM p hε zero_lt_one y) +
      ∫ s in (0 : ℝ)..(max t 0),
        (advDiffSemigroup p hε).realOperator s (advDiffYResolventCLM p hε zero_lt_one y) := by
  change integratedSemigroupLift p hε t (advDiffYResolventCLM p hε zero_lt_one y) = _; rfl

/-- For nonpositive times `t ≤ 0`, `advDiffIntegratedSemigroup p hε t = 0`. -/
theorem advDiffIntegratedSemigroup_of_nonpos (p : Params) {ε : ℝ} (hε : 0 < ε)
    {t : ℝ} (ht : t ≤ 0) : advDiffIntegratedSemigroup p hε t = 0 := by
  ext y
  rw [advDiffIntegratedSemigroup_apply, (advDiffSemigroup p hε).realOperator_of_nonpos_apply ht,
    max_eq_right ht, intervalIntegral.integral_same, sub_self, zero_add]; rfl

@[simp]
theorem advDiffIntegratedSemigroup_zero (p : Params) {ε : ℝ} (hε : 0 < ε) :
    advDiffIntegratedSemigroup p hε 0 = 0 := advDiffIntegratedSemigroup_of_nonpos p hε le_rfl

/-- On the boundary-compatible subspace `SpaceYBC p`, `W(t) (ι z) = ∫₀ᵗ S(s) z ds` for `t ≥ 0`. -/
theorem advDiffIntegratedSemigroup_incl (p : Params) {ε : ℝ} (hε : 0 < ε)
    {t : ℝ} (ht : 0 ≤ t) (z : SpaceYBC p) :
    advDiffIntegratedSemigroup p hε t (spaceYBCIncl p z) =
      ∫ s in (0 : ℝ)..t, (advDiffSemigroup p hε).realOperator s z := by
  let S := advDiffSemigroup p hε
  let w : SpaceYBC p := advDiffYResolventCLM p hε zero_lt_one (spaceYBCIncl p z)
  have hres := isResolventAt_advDiffYResolventCLM p hε zero_lt_one
  have hw_dom : w ∈ S.domain := S.generator_domain ▸ hres.mem_domain z
  have hw_gen : S.generator ⟨w, S.generator_domain.symm ▸ hw_dom⟩ = w - z := by
    have h := hres.smul_sub_apply z; rw [one_smul] at h
    exact eq_sub_of_add_eq (sub_eq_iff_eq_add'.mp h).symm
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht
    (S.continuous_realOperator_apply w).continuousOn (fun s hs ↦ by
      have hd := S.realOperator_hasDerivWithinAt_Ici ⟨w, hw_dom⟩ hs.1.le
      rw [S.realOperator_generator_map ⟨w, hw_dom⟩] at hd; exact hd.mono (Ioi_subset_Ici hs.1.le))
    ((S.continuous_realOperator_apply _).intervalIntegrable _ _)
  rw [S.realOperator_zero_apply, show ∫ s in (0 : ℝ)..t,
      S.realOperator s (S.generator ⟨w, S.generator_domain.symm ▸ hw_dom⟩) =
      (∫ s in (0 : ℝ)..t, S.realOperator s w) - ∫ s in (0 : ℝ)..t, S.realOperator s z from by
    rw [← intervalIntegral.integral_sub ((S.continuous_realOperator_apply w).intervalIntegrable 0 t)
      ((S.continuous_realOperator_apply z).intervalIntegrable 0 t)]
    exact intervalIntegral.integral_congr fun s _ ↦ by rw [hw_gen, map_sub]] at hftc
  rw [advDiffIntegratedSemigroup_apply, max_eq_left ht]
  have hrearr : (∫ s in (0 : ℝ)..t, S.realOperator s w) - (S.realOperator t w - w) =
      ∫ s in (0 : ℝ)..t, S.realOperator s z := by rw [← hftc]; abel
  change w - S.realOperator t w + ∫ s in (0 : ℝ)..t, S.realOperator s w =
    ∫ s in (0 : ℝ)..t, S.realOperator s z
  rw [← hrearr]; abel

private noncomputable def yosidaApproxVec (p : Params) {ε : ℝ} (hε : 0 < ε)
    (y : SpaceY p.L) (lam : ℝ) : SpaceYBC p :=
  if hlam : 0 < lam then lam • advDiffYResolventCLM p hε hlam y else 0

private lemma tendsto_R1_yosidaApproxVec (p : Params) {ε : ℝ} (hε : 0 < ε) (y : SpaceY p.L) :
    Tendsto (fun lam ↦ advDiffYResolventCLM p hε zero_lt_one
        (spaceYBCIncl p (yosidaApproxVec p hε y lam)))
      atTop (𝓝 (advDiffYResolventCLM p hε zero_lt_one y)) := by
  refine (tendsto_smul_advDiffYResolventCLM_incl p hε y).congr' (Eventually.of_forall fun lam ↦ ?_)
  dsimp only [yosidaApproxVec]; split_ifs <;> simp only [map_zero]

private lemma norm_yosidaApproxVec_le (p : Params) {ε : ℝ} (hε : 0 < ε) (y : SpaceY p.L)
    (lam : ℝ) : ‖yosidaApproxVec p hε y lam‖ ≤ max p.α₁ p.α₂ * ‖y‖ := by
  dsimp only [yosidaApproxVec]; split_ifs with hlam
  · exact norm_smul_advDiffYResolventCLM_le p hε hlam y
  · rw [norm_zero]; exact mul_nonneg (max_alpha_nonneg p) (norm_nonneg y)

private lemma norm_integratedSemigroup_sub_incl_le (p : Params) {ε : ℝ} (hε : 0 < ε)
    {T r : ℝ} (hr : r ∈ Icc 0 T) (v : SpaceYBC p) (y : SpaceY p.L) :
    ‖advDiffIntegratedSemigroup p hε r (spaceYBCIncl p v) -
        advDiffIntegratedSemigroup p hε r y‖ ≤ (1 + max p.α₁ p.α₂ + T * max p.α₁ p.α₂) *
      ‖advDiffYResolventCLM p hε zero_lt_one (spaceYBCIncl p v) -
        advDiffYResolventCLM p hε zero_lt_one y‖ := by
  rw [show advDiffIntegratedSemigroup p hε r (spaceYBCIncl p v) -
        advDiffIntegratedSemigroup p hε r y = integratedSemigroupLift p hε r
      (advDiffYResolventCLM p hε zero_lt_one (spaceYBCIncl p v) -
        advDiffYResolventCLM p hε zero_lt_one y) from by
    rw [show advDiffIntegratedSemigroup p hε r (spaceYBCIncl p v) =
        integratedSemigroupLift p hε r (advDiffYResolventCLM p hε zero_lt_one (spaceYBCIncl p v))
      from rfl, show advDiffIntegratedSemigroup p hε r y =
        integratedSemigroupLift p hε r (advDiffYResolventCLM p hε zero_lt_one y) from rfl,
      ← map_sub]]
  refine ((integratedSemigroupLift p hε r).le_opNorm _).trans (mul_le_mul_of_nonneg_right
    ?_ (norm_nonneg _))
  have h1 := norm_integratedSemigroupLift_le p hε r; rw [max_eq_left hr.1] at h1
  exact h1.trans (by gcongr; exacts [max_alpha_nonneg p, hr.2])

/-- Lipschitz continuity of `t ↦ advDiffIntegratedSemigroup p hε t y` on `[0, ∞)`:
`‖W(t) y - W(s) y‖ ≤ (max α₁ α₂)² |t - s| ‖y‖` for all `s, t ≥ 0`. -/
theorem norm_advDiffIntegratedSemigroup_sub_le (p : Params) {ε : ℝ} (hε : 0 < ε)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (y : SpaceY p.L) :
    ‖advDiffIntegratedSemigroup p hε t y - advDiffIntegratedSemigroup p hε s y‖ ≤
      (max p.α₁ p.α₂) ^ 2 * |t - s| * ‖y‖ := by
  let S := advDiffSemigroup p hε; let zFun := yosidaApproxVec p hε y
  have hR₁ := tendsto_R1_yosidaApproxVec p hε y
  have hlim : ∀ r : ℝ, Tendsto (fun lam ↦ advDiffIntegratedSemigroup p hε r
      (spaceYBCIncl p (zFun lam))) atTop (𝓝 (advDiffIntegratedSemigroup p hε r y)) := fun r ↦
    ((integratedSemigroupLift p hε r).continuous.continuousAt.tendsto.comp hR₁).congr'
      (Eventually.of_forall fun lam ↦ by simp only [Function.comp_apply]; rfl)
  refine le_of_tendsto ((hlim t).sub (hlim s)).norm ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam _
  rw [show advDiffIntegratedSemigroup p hε t (spaceYBCIncl p (zFun lam)) -
        advDiffIntegratedSemigroup p hε s (spaceYBCIncl p (zFun lam)) =
      ∫ r in s..t, S.realOperator r (zFun lam) from by
    rw [advDiffIntegratedSemigroup_incl p hε ht, advDiffIntegratedSemigroup_incl p hε hs,
      ← intervalIntegral.integral_add_adjacent_intervals
        ((S.continuous_realOperator_apply _).intervalIntegrable 0 s)
        ((S.continuous_realOperator_apply _).intervalIntegrable s t), add_sub_cancel_left]]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t)
    (C := (max p.α₁ p.α₂) ^ 2 * ‖y‖) (f := fun r ↦ S.realOperator r (zFun lam)) fun r _ ↦
      ((S.realOperator r).le_opNorm _).trans
        ((mul_le_mul (norm_advDiffSemigroup_realOperator_le p hε r)
          (norm_yosidaApproxVec_le p hε y lam) (norm_nonneg _) (max_alpha_nonneg p)).trans_eq
          (by ring))
  exact hb.trans_eq (by ring)

private lemma continuous_advDiffIntegratedSemigroup (p : Params) {ε : ℝ} (hε : 0 < ε) :
    Continuous (advDiffIntegratedSemigroup p hε) := by
  have hneg : ContinuousOn (advDiffIntegratedSemigroup p hε) (Iic 0) :=
    continuousOn_const.congr fun t ht ↦ advDiffIntegratedSemigroup_of_nonpos p hε ht
  have hpos : ContinuousOn (advDiffIntegratedSemigroup p hε) (Ici 0) := by
    rw [Metric.continuousOn_iff]; intro t ht δ hδ
    have hM2 : 0 < (max p.α₁ p.α₂) ^ 2 + 1 := by have hM := max_alpha_nonneg p; positivity
    refine ⟨δ / ((max p.α₁ p.α₂) ^ 2 + 1), div_pos hδ hM2, fun s hs hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist; rw [dist_eq_norm]
    have hlip : ‖advDiffIntegratedSemigroup p hε s - advDiffIntegratedSemigroup p hε t‖ ≤
        (max p.α₁ p.α₂) ^ 2 * |s - t| := ContinuousLinearMap.opNorm_le_bound _
      (by have hM := max_alpha_nonneg p; positivity)
      fun y ↦ norm_advDiffIntegratedSemigroup_sub_le p hε ht hs y
    exact (hlip.trans (by nlinarith [abs_nonneg (s - t)])).trans_lt
      ((mul_lt_mul_of_pos_left hdist hM2).trans_eq (mul_div_cancel₀ δ hM2.ne'))
  simpa [Iic_union_Ici] using hneg.union_of_isClosed hpos isClosed_Iic isClosed_Ici

/-- Continuity of `t ↦ advDiffIntegratedSemigroup p hε t y` on all of `ℝ`. -/
theorem continuous_advDiffIntegratedSemigroup_apply (p : Params) {ε : ℝ} (hε : 0 < ε)
    (y : SpaceY p.L) : Continuous (fun t : ℝ ↦ advDiffIntegratedSemigroup p hε t y) :=
  (continuous_advDiffIntegratedSemigroup p hε).clm_apply continuous_const

private lemma norm_advDiffIntegratedSemigroup_le (p : Params) {ε : ℝ} (hε : 0 < ε)
    {t : ℝ} (ht : 0 ≤ t) : ‖advDiffIntegratedSemigroup p hε t‖ ≤ (max p.α₁ p.α₂) ^ 2 * t := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by have hM := max_alpha_nonneg p; positivity)
    fun y ↦ ?_
  have hlip := norm_advDiffIntegratedSemigroup_sub_le p hε le_rfl ht y
  rwa [advDiffIntegratedSemigroup_zero, show (0 : SpaceY p.L →L[ℝ] SpaceYBC p) y = 0 from rfl,
    sub_zero, sub_zero, abs_of_nonneg ht] at hlip

/-- Integrated resolvent relation for `advDiffIntegratedSemigroup` (`t ≥ 0`, `y : SpaceY p.L`):
`∫₀ᵗ W(s) y ds = R₁ (t • y + ι (∫₀ᵗ W(s) y ds) - ι (W(t) y))`. -/
theorem advDiffIntegratedSemigroup_integral_eq (p : Params) {ε : ℝ} (hε : 0 < ε)
    {t : ℝ} (ht : 0 ≤ t) (y : SpaceY p.L) :
    ∫ s in (0 : ℝ)..t, advDiffIntegratedSemigroup p hε s y =
      advDiffYResolventCLM p hε zero_lt_one
        (t • y + spaceYBCIncl p (∫ s in (0 : ℝ)..t, advDiffIntegratedSemigroup p hε s y) -
          spaceYBCIncl p (advDiffIntegratedSemigroup p hε t y)) := by
  let S := advDiffSemigroup p hε; let W := advDiffIntegratedSemigroup p hε
  let R₁ := advDiffYResolventCLM p hε zero_lt_one; let R₁Y := R₁.comp (spaceYBCIncl p)
  have hres := isResolventAt_advDiffYResolventCLM p hε zero_lt_one
  have hincl_eq : ∀ z : SpaceYBC p, ∫ s in (0 : ℝ)..t, W s (spaceYBCIncl p z) =
      R₁ (t • spaceYBCIncl p z + spaceYBCIncl p (∫ s in (0 : ℝ)..t, W s (spaceYBCIncl p z)) -
        spaceYBCIncl p (W t (spaceYBCIncl p z))) := fun z ↦ by
    let Iz : ℝ → SpaceYBC p := fun s ↦ ∫ r in (0 : ℝ)..s, S.realOperator r z
    have hIz_cont : Continuous Iz := intervalIntegral.continuous_primitive
      (fun a b ↦ (S.continuous_realOperator_apply z).intervalIntegrable a b) 0
    have h2 : ∫ s in (0 : ℝ)..t, Iz s =
        R₁Y (∫ s in (0 : ℝ)..t, (Iz s + z - S.realOperator s z)) := by
      have hint_z : IntervalIntegrable (fun s ↦ Iz s + z - S.realOperator s z) volume 0 t :=
        ((hIz_cont.add continuous_const).sub (S.continuous_realOperator_apply z)).intervalIntegrable
          0 t
      rw [← R₁Y.intervalIntegral_comp_comm hint_z]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hs0 := (uIcc_of_le ht ▸ hs).1
      have hdom : Iz s ∈ S.generator.domain := by
        rw [S.generator_domain]; simpa only [Iz, intervalIntegral.integral_of_le hs0] using
          S.integral_orbit_mem_domain z s
      have hleft := hres.apply_smul_sub ⟨Iz s, hdom⟩
      rw [one_smul, show S.generator ⟨Iz s, hdom⟩ = S.realOperator s z - z from by
        simpa only [Iz, intervalIntegral.integral_of_le hs0] using S.generator_integral_orbit z s]
        at hleft
      convert hleft.symm using 2; abel
    have hsplit : ∫ s in (0 : ℝ)..t, (Iz s + z - S.realOperator s z) =
        (∫ s in (0 : ℝ)..t, Iz s) + t • z - Iz t := by
      rw [intervalIntegral.integral_sub
        ((hIz_cont.intervalIntegrable 0 t).add intervalIntegrable_const)
        ((S.continuous_realOperator_apply z).intervalIntegrable 0 t),
        intervalIntegral.integral_add (hIz_cont.intervalIntegrable 0 t) intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero]
    rw [intervalIntegral.integral_congr fun s hs ↦
      advDiffIntegratedSemigroup_incl p hε (uIcc_of_le ht ▸ hs).1 z,
      advDiffIntegratedSemigroup_incl p hε ht z]
    conv_lhs => rw [h2, hsplit]
    dsimp only [R₁Y]; rw [ContinuousLinearMap.comp_apply, map_sub, map_add, map_smul]; congr 1; abel
  let zFun := yosidaApproxVec p hε y; have hR₁z := tendsto_R1_yosidaApproxVec p hε y
  have hW_unif : Tendsto (fun lam ↦ ∫ s in (0 : ℝ)..t, W s (spaceYBCIncl p (zFun lam)))
      atTop (𝓝 (∫ s in (0 : ℝ)..t, W s y)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]; let M := max p.α₁ p.α₂
    have hlim0 : Tendsto (fun lam ↦ (t * (1 + M + t * M)) *
        ‖R₁ (spaceYBCIncl p (zFun lam)) - R₁ y‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_iff_norm_sub_tendsto_zero.mp hR₁z).const_mul (t * (1 + M + t * M))
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun lam ↦ ?_) hlim0
    rw [← intervalIntegral.integral_sub
      ((continuous_advDiffIntegratedSemigroup_apply p hε _).intervalIntegrable 0 t)
      ((continuous_advDiffIntegratedSemigroup_apply p hε _).intervalIntegrable 0 t)]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
      (C := (1 + M + t * M) * ‖R₁ (spaceYBCIncl p (zFun lam)) - R₁ y‖)
      (f := fun s ↦ W s (spaceYBCIncl p (zFun lam)) - W s y) fun s hs ↦
        norm_integratedSemigroup_sub_incl_le p hε
          ⟨(uIoc_of_le ht ▸ hs).1.le, (uIoc_of_le ht ▸ hs).2⟩ (zFun lam) y
    rw [sub_zero, abs_of_nonneg ht] at hb; linarith
  have hWt_tend : Tendsto (fun lam ↦ W t (spaceYBCIncl p (zFun lam))) atTop (𝓝 (W t y)) :=
    ((integratedSemigroupLift p hε t).continuous.continuousAt.tendsto.comp hR₁z).congr'
      (Eventually.of_forall fun lam ↦ by simp only [Function.comp_apply]; rfl)
  have hRHS_tend : Tendsto (fun lam ↦ R₁ (t • spaceYBCIncl p (zFun lam) +
      spaceYBCIncl p (∫ s in (0 : ℝ)..t, W s (spaceYBCIncl p (zFun lam))) -
      spaceYBCIncl p (W t (spaceYBCIncl p (zFun lam)))))
      atTop (𝓝 (R₁ (t • y + spaceYBCIncl p (∫ s in (0 : ℝ)..t, W s y) -
        spaceYBCIncl p (W t y)))) := by
    simp_rw [show ∀ (a : SpaceY p.L) (b c : SpaceYBC p),
        R₁ (t • a + spaceYBCIncl p b - spaceYBCIncl p c) = t • R₁ a + R₁ (spaceYBCIncl p (b - c))
      from fun a b c ↦ by rw [map_sub, map_add, map_smul, map_sub, map_sub, add_sub_assoc]]
    exact (hR₁z.const_smul t).add
      ((R₁.comp (spaceYBCIncl p)).continuous.continuousAt.tendsto.comp (hW_unif.sub hWt_tend))
  exact tendsto_nhds_unique hW_unif
    (hRHS_tend.congr' (Eventually.of_forall fun lam ↦ (hincl_eq (zFun lam)).symm))

/-! ### 3. Integrated-semigroup Duhamel convolution -/

/-- Yosida-approximated Duhamel convolution on `SpaceY p.L`:
`∫₀^{max t 0} S(t - τ) (λ R_Y(λ) g(τ)) dτ` for `λ > 0`. -/
noncomputable def advDiffApproxConv (p : Params) {ε : ℝ} (hε : 0 < ε)
    (g : ℝ → SpaceY p.L) (lam t : ℝ) : SpaceYBC p :=
  if hlam : 0 < lam then ∫ τ in (0 : ℝ)..(max t 0),
    (advDiffSemigroup p hε).realOperator (t - τ) (lam • advDiffYResolventCLM p hε hlam (g τ))
  else 0

/-- Integrated-semigroup Duhamel convolution `(W *' g)(t)` defined as the `λ → ∞` limit of
`advDiffApproxConv p hε g lam t`. -/
noncomputable def advDiffIntegratedConv (p : Params) {ε : ℝ} (hε : 0 < ε)
    (g : ℝ → SpaceY p.L) (t : ℝ) : SpaceYBC p :=
  limUnder atTop (fun lam ↦ advDiffApproxConv p hε g lam t)

theorem advDiffApproxConv_of_nonpos (p : Params) {ε : ℝ} (hε : 0 < ε)
    (g : ℝ → SpaceY p.L) (lam : ℝ) {t : ℝ} (ht : t ≤ 0) :
    advDiffApproxConv p hε g lam t = 0 := by
  dsimp only [advDiffApproxConv]; split_ifs
  · rw [max_eq_right ht, intervalIntegral.integral_same]
  · rfl

theorem advDiffIntegratedConv_of_nonpos (p : Params) {ε : ℝ} (hε : 0 < ε)
    (g : ℝ → SpaceY p.L) {t : ℝ} (ht : t ≤ 0) : advDiffIntegratedConv p hε g t = 0 := by
  dsimp only [advDiffIntegratedConv]
  rw [show (fun lam ↦ advDiffApproxConv p hε g lam t) = fun _ ↦ (0 : SpaceYBC p) from
    funext fun lam ↦ advDiffApproxConv_of_nonpos p hε g lam ht]
  exact tendsto_const_nhds.limUnder_eq

private lemma continuousOn_approxConv_integrand (p : Params) {ε : ℝ} (hε : 0 < ε)
    {g : ℝ → SpaceY p.L} {T : ℝ} (hg : ContinuousOn g (Icc 0 T))
    {lam : ℝ} (hlam : 0 < lam) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContinuousOn (fun τ ↦ (advDiffSemigroup p hε).realOperator (t - τ)
      (lam • advDiffYResolventCLM p hε hlam (g τ))) (Icc 0 t) :=
  (advDiffSemigroup p hε).continuousOn_realOperator_apply
    (continuous_const.sub continuous_id).continuousOn
    (((advDiffYResolventCLM p hε hlam).continuous.const_smul lam).comp_continuousOn
      (hg.mono (Icc_subset_Icc_right ht.2)))

private lemma intervalIntegrable_approxConv_integrand (p : Params) {ε : ℝ} (hε : 0 < ε)
    {g : ℝ → SpaceY p.L} {T : ℝ} (hg : ContinuousOn g (Icc 0 T))
    {lam : ℝ} (hlam : 0 < lam) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun τ ↦ (advDiffSemigroup p hε).realOperator (t - τ)
      (lam • advDiffYResolventCLM p hε hlam (g τ))) volume 0 t :=
  (uIcc_of_le ht.1 ▸ continuousOn_approxConv_integrand p hε hg hlam ht).intervalIntegrable

private lemma advDiffApproxConv_sub (p : Params) {ε : ℝ} (hε : 0 < ε)
    {g₁ g₂ : ℝ → SpaceY p.L} {T : ℝ} (hg₁ : ContinuousOn g₁ (Icc 0 T))
    (hg₂ : ContinuousOn g₂ (Icc 0 T)) (lam : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    advDiffApproxConv p hε (g₁ - g₂) lam t =
      advDiffApproxConv p hε g₁ lam t - advDiffApproxConv p hε g₂ lam t := by
  dsimp only [advDiffApproxConv]; split_ifs with hlam
  · rw [max_eq_left ht.1, ← intervalIntegral.integral_sub
      (intervalIntegrable_approxConv_integrand p hε hg₁ hlam ht)
      (intervalIntegrable_approxConv_integrand p hε hg₂ hlam ht)]
    exact intervalIntegral.integral_congr fun τ _ ↦ by simp only [Pi.sub_apply, map_sub, smul_sub]
  · rw [sub_zero]

private lemma advDiffApproxConv_finset_sum (p : Params) {ε : ℝ} (hε : 0 < ε) {ι : Type*}
    (s : Finset ι) (g : ι → ℝ → SpaceY p.L) {T : ℝ}
    (hg : ∀ i ∈ s, ContinuousOn (g i) (Icc 0 T)) (lam : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    advDiffApproxConv p hε (fun τ ↦ ∑ i ∈ s, g i τ) lam t =
      ∑ i ∈ s, advDiffApproxConv p hε (g i) lam t := by
  dsimp only [advDiffApproxConv]; split_ifs with hlam
  · rw [max_eq_left ht.1, ← intervalIntegral.integral_finsetSum fun i hi ↦
      intervalIntegrable_approxConv_integrand p hε (hg i hi) hlam ht]
    exact intervalIntegral.integral_congr fun τ _ ↦ by simp only [Finset.smul_sum, map_sum]
  · simp only [Finset.sum_const_zero]

private lemma norm_advDiffApproxConv_le (p : Params) {ε : ℝ} (hε : 0 < ε)
    {g : ℝ → SpaceY p.L} {T : ℝ} (hg : ContinuousOn g (Icc 0 T))
    (lam : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖advDiffApproxConv p hε g lam t‖ ≤ (max p.α₁ p.α₂) ^ 2 * ∫ τ in (0 : ℝ)..t, ‖g τ‖ := by
  dsimp only [advDiffApproxConv]; split_ifs with hlam
  · rw [max_eq_left ht.1, ← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
      (intervalIntegral.integral_mono_on ht.1 (uIcc_of_le ht.1 ▸
        (continuousOn_approxConv_integrand p hε hg hlam ht).norm).intervalIntegrable
      ((uIcc_of_le ht.1 ▸
        (hg.mono (Icc_subset_Icc_right ht.2)).norm).intervalIntegrable.const_mul _)
      fun τ _ ↦ ((advDiffSemigroup p hε).realOperator (t - τ)).le_opNorm _ |>.trans
        ((mul_le_mul (norm_advDiffSemigroup_realOperator_le p hε (t - τ))
          (norm_smul_advDiffYResolventCLM_le p hε hlam (g τ)) (norm_nonneg _)
          (max_alpha_nonneg p)).trans_eq (by ring)))
  · simpa only [norm_zero] using mul_nonneg (sq_nonneg _)
      (intervalIntegral.integral_nonneg ht.1 fun τ _ ↦ norm_nonneg _)

private lemma approxConv_eq_duhamel_gExt (p : Params) {ε : ℝ} (hε : 0 < ε)
    {g : ℝ → SpaceY p.L} {T : ℝ} (_hT : 0 ≤ T) {lam : ℝ} (hlam : 0 < lam)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    let gExt : ℝ → SpaceYBC p := fun τ ↦
      lam • advDiffYResolventCLM p hε hlam (g (max 0 (min T τ)))
    advDiffApproxConv p hε g lam t = (advDiffSemigroup p hε).duhamel gExt 0 t := by
  intro gExt; dsimp only [advDiffApproxConv]; split_ifs
  rw [max_eq_left ht.1, (advDiffSemigroup p hε).duhamel_eq_add_intervalIntegral gExt 0 ht.1,
    map_zero, zero_add]
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  have hτIcc : τ ∈ Icc 0 t := uIcc_of_le ht.1 ▸ hτ
  dsimp only [gExt]; rw [min_eq_right (hτIcc.2.trans ht.2), max_eq_right hτIcc.1]

private lemma continuousOn_advDiffApproxConv (p : Params) {ε : ℝ} (hε : 0 < ε)
    {g : ℝ → SpaceY p.L} {T : ℝ} (hg : ContinuousOn g (Icc 0 T)) (lam : ℝ) :
    ContinuousOn (fun t ↦ advDiffApproxConv p hε g lam t) (Icc 0 T) := by
  by_cases hlam : 0 < lam
  · rcases le_or_gt T 0 with hT | hT
    · intro t ht; have hT0 : T = 0 := le_antisymm hT (ht.1.trans ht.2)
      have ht0 : t = 0 := le_antisymm (hT0 ▸ ht.2) ht.1
      subst ht0; rw [hT0, Icc_self]; exact continuousWithinAt_singleton
    · let gExt : ℝ → SpaceYBC p := fun τ ↦
        lam • advDiffYResolventCLM p hε hlam (g (max 0 (min T τ)))
      have hgExt_cont : Continuous gExt :=
        ((advDiffYResolventCLM p hε hlam).continuous.const_smul lam).comp
          (hg.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
            fun τ ↦ ⟨le_max_left 0 _, max_le hT.le (min_le_left T τ)⟩)
      exact (((advDiffSemigroup p hε).continuousOn_duhamel hgExt_cont.continuousOn 0).mono
        Icc_subset_Ici_self).congr fun t ht ↦ approxConv_eq_duhamel_gExt p hε hT.le hlam ht
  · exact continuousOn_const.congr fun t _ ↦ dite_eq_right_iff.mpr (fun h ↦ absurd h hlam)

private lemma advDiffApproxConv_smul_const_eq (p : Params) {ε : ℝ} (hε : 0 < ε)
    {φ φ' : ℝ → ℝ} {T : ℝ} (hφ : ∀ τ ∈ Icc 0 T, HasDerivAt φ (φ' τ) τ)
    (hφ' : ContinuousOn φ' (Icc 0 T)) (v : SpaceY p.L)
    {lam : ℝ} (hlam : 0 < lam) {t : ℝ} (ht : t ∈ Icc 0 T) :
    advDiffApproxConv p hε (fun τ ↦ φ τ • v) lam t =
      φ 0 • advDiffIntegratedSemigroup p hε t
          (spaceYBCIncl p (lam • advDiffYResolventCLM p hε hlam v)) +
        ∫ τ in (0 : ℝ)..t, φ' τ • advDiffIntegratedSemigroup p hε (t - τ)
            (spaceYBCIncl p (lam • advDiffYResolventCLM p hε hlam v)) := by
  let S := advDiffSemigroup p hε; let z := lam • advDiffYResolventCLM p hε hlam v
  let ψ : ℝ → SpaceYBC p := fun τ ↦ -∫ r in (0 : ℝ)..(t - τ), S.realOperator r z
  have hF : ∀ s : ℝ, HasDerivAt (fun r ↦ ∫ u in (0 : ℝ)..r, S.realOperator u z)
      (S.realOperator s z) s := fun s ↦ intervalIntegral.integral_hasDerivAt_right
    ((S.continuous_realOperator_apply z).intervalIntegrable 0 s)
    ((S.continuous_realOperator_apply z).stronglyMeasurableAtFilter _ _)
    (S.continuous_realOperator_apply z).continuousAt
  have hψ_deriv : ∀ τ ∈ uIcc (0 : ℝ) t, HasDerivAt ψ (S.realOperator (t - τ) z) τ := fun τ _ ↦ by
    have hd : HasDerivAt (fun x : ℝ ↦ t - x) (-1) τ := (hasDerivAt_id τ).const_sub t
    have h1 : HasDerivAt (fun x ↦ ∫ r in (0 : ℝ)..(t - x), S.realOperator r z)
        ((-1 : ℝ) • S.realOperator (t - τ) z) τ := (hF (t - τ)).scomp τ hd
    have h2 := h1.neg; rw [neg_smul, one_smul, neg_neg] at h2; exact h2
  have hibp := intervalIntegral.integral_smul_deriv_eq_deriv_smul
    (fun τ hτ ↦ hφ τ ⟨(uIcc_of_le ht.1 ▸ hτ).1, (uIcc_of_le ht.1 ▸ hτ).2.trans ht.2⟩)
    hψ_deriv (uIcc_of_le ht.1 ▸ hφ'.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable
    (S.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
      continuousOn_const).intervalIntegrable
  have hψt : ψ t = 0 := by simp [ψ]
  have hψ0 : ψ 0 = -advDiffIntegratedSemigroup p hε t (spaceYBCIncl p z) := by
    simp only [ψ, sub_zero]; rw [advDiffIntegratedSemigroup_incl p hε ht.1 z]
  dsimp only [advDiffApproxConv]; split_ifs; rw [max_eq_left ht.1]
  have hlhs : ∫ τ in (0 : ℝ)..t, S.realOperator (t - τ)
        (lam • advDiffYResolventCLM p hε hlam (φ τ • v)) =
      ∫ τ in (0 : ℝ)..t, φ τ • S.realOperator (t - τ) z :=
    intervalIntegral.integral_congr fun τ _ ↦ by simp only [z, map_smul, smul_comm lam (φ τ)]
  have hrhs : ∫ τ in (0 : ℝ)..t, φ' τ • ψ τ =
      -∫ τ in (0 : ℝ)..t, φ' τ • advDiffIntegratedSemigroup p hε (t - τ) (spaceYBCIncl p z) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun τ hτ ↦ by
      simp only [ψ, smul_neg]
      rw [advDiffIntegratedSemigroup_incl p hε (sub_nonneg.mpr (uIcc_of_le ht.1 ▸ hτ).2) z]
  rw [hlhs, hibp, hψt, smul_zero, zero_sub, hψ0, smul_neg, neg_neg, hrhs, sub_neg_eq_add]

private lemma tendstoUniformlyOn_advDiffApproxConv_smul_const (p : Params) {ε : ℝ} (hε : 0 < ε)
    {φ φ' : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hφ : ∀ τ ∈ Icc 0 T, HasDerivAt φ (φ' τ) τ)
    (hφ' : ContinuousOn φ' (Icc 0 T)) (v : SpaceY p.L) :
    TendstoUniformlyOn (fun lam t ↦ advDiffApproxConv p hε (fun τ ↦ φ τ • v) lam t)
      (fun t ↦ φ 0 • advDiffIntegratedSemigroup p hε t v +
        ∫ τ in (0 : ℝ)..(max t 0), φ' τ • advDiffIntegratedSemigroup p hε (t - τ) v)
      atTop (Icc 0 T) := by
  let W := advDiffIntegratedSemigroup p hε; let R₁ := advDiffYResolventCLM p hε zero_lt_one
  let zFun := yosidaApproxVec p hε v; let K₁ := 1 + max p.α₁ p.α₂ + T * max p.α₁ p.α₂
  let C : ℝ := (|φ 0| + ∫ τ in (0 : ℝ)..T, |φ' τ|) * K₁
  have hK₁_nn : 0 ≤ K₁ := by have hM := max_alpha_nonneg p; positivity
  rw [Metric.tendstoUniformlyOn_iff]; intro δ hδ
  have h0 : Tendsto (fun lam ↦ ‖R₁ (spaceYBCIncl p (zFun lam)) - R₁ v‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_R1_yosidaApproxVec p hε v)
  have hC1 : 0 < C + 1 := by
    have hC_nn : 0 ≤ C := mul_nonneg (add_nonneg (abs_nonneg _)
      (intervalIntegral.integral_nonneg hT fun _ _ ↦ abs_nonneg _)) hK₁_nn; linarith
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (Metric.tendsto_nhds.mp h0) (δ / (C + 1)) (div_pos hδ hC1)] with lam hlam hball t ht
  rw [dist_comm, dist_eq_norm, advDiffApproxConv_smul_const_eq p hε hφ hφ' v hlam ht,
    max_eq_left ht.1, show lam • advDiffYResolventCLM p hε hlam v = zFun lam from by
      dsimp only [zFun, yosidaApproxVec]; split_ifs with h'
      · rfl
      · exact absurd hlam h']
  have hW_int : ∀ z : SpaceY p.L, IntervalIntegrable (fun τ ↦ φ' τ • W (t - τ) z) volume 0 t :=
    fun z ↦ (uIcc_of_le ht.1 ▸ ((hφ'.mono (Icc_subset_Icc_right ht.2)).smul
      ((continuous_advDiffIntegratedSemigroup_apply p hε z).comp
        (continuous_const.sub continuous_id)).continuousOn :
      ContinuousOn (fun τ ↦ φ' τ • W (t - τ) z) (Icc 0 t))).intervalIntegrable
  have hdiff : (φ 0 • W t (spaceYBCIncl p (zFun lam)) +
        ∫ τ in (0 : ℝ)..t, φ' τ • W (t - τ) (spaceYBCIncl p (zFun lam))) -
      (φ 0 • W t v + ∫ τ in (0 : ℝ)..t, φ' τ • W (t - τ) v) =
      φ 0 • (W t (spaceYBCIncl p (zFun lam)) - W t v) +
        ∫ τ in (0 : ℝ)..t, φ' τ • (W (t - τ) (spaceYBCIncl p (zFun lam)) - W (t - τ) v) := by
    rw [add_sub_add_comm, ← smul_sub, ← intervalIntegral.integral_sub (hW_int _) (hW_int _)]
    congr 1; exact intervalIntegral.integral_congr fun τ _ ↦ (smul_sub _ _ _).symm
  rw [hdiff]
  have hterm1 : ‖φ 0 • (W t (spaceYBCIncl p (zFun lam)) - W t v)‖ ≤
      |φ 0| * K₁ * ‖R₁ (spaceYBCIncl p (zFun lam)) - R₁ v‖ := by
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_integratedSemigroup_sub_incl_le p hε ht (zFun lam) v)
      (abs_nonneg _)
  have hterm2 : ‖∫ τ in (0 : ℝ)..t, φ' τ • (W (t - τ) (spaceYBCIncl p (zFun lam)) - W (t - τ) v)‖ ≤
      (∫ τ in (0 : ℝ)..T, |φ' τ|) * K₁ * ‖R₁ (spaceYBCIncl p (zFun lam)) - R₁ v‖ := by
    have hc_diff : ContinuousOn (fun τ ↦ ‖φ' τ • (W (t - τ) (spaceYBCIncl p (zFun lam)) -
        W (t - τ) v)‖) (Icc 0 t) := ((hφ'.mono (Icc_subset_Icc_right ht.2)).smul
      (((continuous_advDiffIntegratedSemigroup_apply p hε _).comp
        (continuous_const.sub continuous_id)).continuousOn.sub
        ((continuous_advDiffIntegratedSemigroup_apply p hε _).comp
          (continuous_const.sub continuous_id)).continuousOn)).norm
    have hmono : ∫ τ in (0 : ℝ)..t,
          ‖φ' τ • (W (t - τ) (spaceYBCIncl p (zFun lam)) - W (t - τ) v)‖ ≤
        (∫ τ in (0 : ℝ)..t, |φ' τ|) * (K₁ * ‖R₁ (spaceYBCIncl p (zFun lam)) - R₁ v‖) := by
      rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_mono_on ht.1 (uIcc_of_le ht.1 ▸ hc_diff).intervalIntegrable
        ((uIcc_of_le ht.1 ▸ (hφ'.mono (Icc_subset_Icc_right ht.2)).abs).intervalIntegrable.mul_const
          _) fun τ hτ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_integratedSemigroup_sub_incl_le p hε
        ⟨sub_nonneg.mpr hτ.2, by linarith [hτ.1, ht.2]⟩ (zFun lam) v) (abs_nonneg _)
    have hint_le : ∫ τ in (0 : ℝ)..t, |φ' τ| ≤ ∫ τ in (0 : ℝ)..T, |φ' τ| := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (a := (0 : ℝ)) (b := t) (c := T)
        (uIcc_of_le ht.1 ▸ (hφ'.mono (Icc_subset_Icc_right ht.2)).abs).intervalIntegrable
        (uIcc_of_le ht.2 ▸ (hφ'.mono (Icc_subset_Icc_left ht.1)).abs).intervalIntegrable]
      exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg ht.2 fun _ _ ↦ abs_nonneg _)
    exact (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
      ((hmono.trans (mul_le_mul_of_nonneg_right hint_le
        (mul_nonneg hK₁_nn (norm_nonneg _)))).trans_eq (by ring))
  have hnorm_lt : ‖R₁ (spaceYBCIncl p (zFun lam)) - R₁ v‖ < δ / (C + 1) := by
    simpa [Real.dist_eq, sub_zero, abs_norm] using hball
  have hsum : ‖φ 0 • (W t (spaceYBCIncl p (zFun lam)) - W t v) +
        ∫ τ in (0 : ℝ)..t, φ' τ • (W (t - τ) (spaceYBCIncl p (zFun lam)) - W (t - τ) v)‖ ≤
      C * ‖R₁ (spaceYBCIncl p (zFun lam)) - R₁ v‖ := by
    refine (norm_add_le _ _).trans ?_; dsimp only [C]; linarith
  exact (hsum.trans (by linarith [norm_nonneg (R₁ (spaceYBCIncl p (zFun lam)) - R₁ v)])).trans_lt
    ((mul_lt_mul_of_pos_left hnorm_lt hC1).trans_eq (mul_div_cancel₀ δ hC1.ne'))

private lemma uniformCauchySeqOn_advDiffApproxConv_sum_smul (p : Params) {ε : ℝ} (hε : 0 < ε)
    {ι : Type*} (s : Finset ι) (φ φ' : ι → ℝ → ℝ) (v : ι → SpaceY p.L) {T : ℝ} (hT : 0 ≤ T)
    (hφ : ∀ i ∈ s, ∀ τ ∈ Icc 0 T, HasDerivAt (φ i) (φ' i τ) τ)
    (hφ' : ∀ i ∈ s, ContinuousOn (φ' i) (Icc 0 T)) :
    UniformCauchySeqOn (fun lam t ↦ advDiffApproxConv p hε (fun τ ↦ ∑ i ∈ s, φ i τ • v i) lam t)
      atTop (Icc 0 T) := by
  have hcont : ∀ i ∈ s, ContinuousOn (fun τ ↦ φ i τ • v i) (Icc 0 T) := fun i hi ↦
    (show ContinuousOn (φ i) (Icc 0 T) from
      fun τ hτ ↦ (hφ i hi τ hτ).continuousAt.continuousWithinAt).smul continuousOn_const
  let L : ℝ → SpaceYBC p := fun t ↦ ∑ i ∈ s, (φ i 0 • advDiffIntegratedSemigroup p hε t (v i) +
    ∫ τ in (0 : ℝ)..(max t 0), φ' i τ • advDiffIntegratedSemigroup p hε (t - τ) (v i))
  suffices hL : TendstoUniformlyOn
      (fun lam t ↦ advDiffApproxConv p hε (fun τ ↦ ∑ i ∈ s, φ i τ • v i) lam t)
      L atTop (Icc 0 T) from hL.uniformCauchySeqOn
  rw [Metric.tendstoUniformlyOn_iff]; intro δ hδ
  have hs_pos : 0 < (s.card : ℝ) + 1 := by positivity
  filter_upwards [s.eventually_all.mpr fun i hi ↦ (Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_advDiffApproxConv_smul_const p hε hT (hφ i hi) (hφ' i hi) (v i)))
    (δ / ((s.card : ℝ) + 1)) (div_pos hδ hs_pos)] with lam hlam t ht
  rw [advDiffApproxConv_finset_sum p hε s (fun i τ ↦ φ i τ • v i) hcont lam ht,
    dist_eq_norm, ← Finset.sum_sub_distrib]
  have h1 : ∑ i ∈ s, ‖(φ i 0 • advDiffIntegratedSemigroup p hε t (v i) +
        ∫ τ in (0 : ℝ)..(max t 0), φ' i τ • advDiffIntegratedSemigroup p hε (t - τ) (v i)) -
      advDiffApproxConv p hε (fun τ ↦ φ i τ • v i) lam t‖ ≤
      (s.card : ℝ) * (δ / ((s.card : ℝ) + 1)) := by
    calc _ ≤ ∑ _i ∈ s, δ / ((s.card : ℝ) + 1) :=
          Finset.sum_le_sum fun i hi ↦ by simpa only [dist_eq_norm] using (hlam i hi t ht).le
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  exact ((norm_sum_le _ _).trans h1).trans_lt
    ((by gcongr; linarith : (s.card : ℝ) * (δ / ((s.card : ℝ) + 1)) <
      ((s.card : ℝ) + 1) * (δ / ((s.card : ℝ) + 1))).trans_eq (mul_div_cancel₀ δ hs_pos.ne'))

private lemma exists_bernstein_approx_on_Icc (p : Params) (g : ℝ → SpaceY p.L) {T : ℝ}
    (hT : 0 < T) (hg : ContinuousOn g (Icc 0 T)) {η : ℝ} (hη : 0 < η) :
    ∃ (n : ℕ) (φ φ' : Fin (n + 1) → ℝ → ℝ) (v : Fin (n + 1) → SpaceY p.L),
      (∀ k τ, HasDerivAt (φ k) (φ' k τ) τ) ∧ (∀ k, Continuous (φ' k)) ∧
      (∀ τ ∈ Icc 0 T, ‖(∑ k : Fin (n + 1), φ k τ • v k) - g τ‖ < η) := by
  let g₀ : C(I, SpaceY p.L) :=
    ⟨fun x ↦ g (T * x.1), hg.comp_continuous (continuous_const.mul continuous_subtype_val)
      fun x ↦ ⟨mul_nonneg hT.le x.2.1, mul_le_of_le_one_right hT.le x.2.2⟩⟩
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp (bernsteinApproximation_uniform g₀) η hη).exists
  refine ⟨n, fun k τ ↦ (bernsteinPolynomial ℝ n k).eval (τ / T),
    fun k τ ↦ (bernsteinPolynomial ℝ n k).derivative.eval (τ / T) * (1 / T),
    fun k ↦ g₀ (bernstein.z k), fun k τ ↦ ?_,
    fun k ↦ ((bernsteinPolynomial ℝ n k).derivative.continuous.comp
      (continuous_id.div_const T)).mul continuous_const, fun τ hτ ↦ ?_⟩
  · have hd : HasDerivAt (fun x : ℝ ↦ x / T) (1 / T) τ := (hasDerivAt_id τ).div_const T
    exact ((bernsteinPolynomial ℝ n k).hasDerivAt (τ / T)).comp τ hd
  · let x : I := ⟨τ / T, ⟨div_nonneg hτ.1 hT.le, div_le_one_of_le₀ hτ.2 hT.le⟩⟩
    have hB : ∑ k : Fin (n + 1), (bernsteinPolynomial ℝ n k).eval (τ / T) • g₀ (bernstein.z k) =
        bernsteinApproximation n g₀ x := by rw [bernsteinApproximation.apply]; rfl
    have hgτ : g τ = g₀ x := by
      dsimp only [g₀, x, ContinuousMap.coe_mk]; rw [mul_div_cancel₀ τ hT.ne']
    rw [hB, hgτ, ← dist_eq_norm]; exact (ContinuousMap.dist_apply_le_dist x).trans_lt hn

private lemma integral_norm_sub_le {E : Type*} [NormedAddCommGroup E]
    {g B : ℝ → E} {T t η : ℝ} (hη : 0 ≤ η) (ht : t ∈ Icc 0 T)
    (happrox : ∀ τ ∈ Icc 0 T, ‖B τ - g τ‖ ≤ η) :
    ∫ τ in (0 : ℝ)..t, ‖g τ - B τ‖ ≤ T * η := by
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
    (C := η) (f := fun τ ↦ ‖g τ - B τ‖) fun τ hτ ↦ by
      rw [Real.norm_eq_abs, abs_norm, norm_sub_rev]
      exact happrox τ ⟨(uIoc_of_le ht.1 ▸ hτ).1.le, (uIoc_of_le ht.1 ▸ hτ).2.trans ht.2⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦
    norm_nonneg _), sub_zero, abs_of_nonneg ht.1] at hb
  exact hb.trans ((mul_le_mul_of_nonneg_left ht.2 hη).trans_eq (mul_comm _ _))

/-- Uniform convergence of `advDiffApproxConv p hε g lam` to `advDiffIntegratedConv p hε g` on
every compact interval `[0, T]`. -/
theorem tendstoUniformlyOn_advDiffApproxConv (p : Params) {ε : ℝ} (hε : 0 < ε)
    {g : ℝ → SpaceY p.L} {T : ℝ} (hg : ContinuousOn g (Icc 0 T)) :
    TendstoUniformlyOn (fun lam t ↦ advDiffApproxConv p hε g lam t)
      (advDiffIntegratedConv p hε g) atTop (Icc 0 T) := by
  rcases lt_trichotomy T 0 with hT | rfl | hT
  · rw [Icc_eq_empty (not_le.mpr hT)]; exact tendstoUniformlyOn_empty
  · rw [Icc_self, tendstoUniformlyOn_singleton_iff_tendsto]
    simp_rw [advDiffApproxConv_of_nonpos p hε g _ le_rfl,
      advDiffIntegratedConv_of_nonpos p hε g le_rfl]; exact tendsto_const_nhds
  · have huc : UniformCauchySeqOn (fun lam t ↦ advDiffApproxConv p hε g lam t) atTop (Icc 0 T) := by
      rw [Metric.uniformCauchySeqOn_iff]; intro δ hδ; let M := max p.α₁ p.α₂
      have hM := max_alpha_nonneg p; have hden_pos : 0 < 3 * (M ^ 2 * T + 1) := by positivity
      let η : ℝ := δ / (3 * (M ^ 2 * T + 1)); have hη : 0 < η := div_pos hδ hden_pos
      obtain ⟨n, φ, φ', v, hφ, hφ', happrox⟩ := exists_bernstein_approx_on_Icc p g hT hg hη
      let B : ℝ → SpaceY p.L := fun τ ↦ ∑ k : Fin (n + 1), φ k τ • v k
      have hB_cont : ContinuousOn B (Icc 0 T) := continuousOn_finsetSum Finset.univ fun k _ ↦
        (show ContinuousOn (φ k) (Icc 0 T) from
          fun τ _ ↦ (hφ k τ).continuousAt.continuousWithinAt).smul continuousOn_const
      obtain ⟨Λ, hΛ⟩ := (Metric.uniformCauchySeqOn_iff.mp
        (uniformCauchySeqOn_advDiffApproxConv_sum_smul p hε Finset.univ φ φ' v hT.le
          (fun k _ τ _ ↦ hφ k τ) (fun k _ ↦ (hφ' k).continuousOn))) (δ / 3) (by positivity)
      refine ⟨Λ, fun lam₁ hlam₁ lam₂ hlam₂ t ht ↦ ?_⟩
      have happrox_err : ∀ lam : ℝ,
          ‖advDiffApproxConv p hε g lam t - advDiffApproxConv p hε B lam t‖ ≤ δ / 3 := fun lam ↦ by
        rw [← advDiffApproxConv_sub p hε hg hB_cont lam ht]
        have h1 := (norm_advDiffApproxConv_le p hε (hg.sub hB_cont) lam ht).trans
          (mul_le_mul_of_nonneg_left (integral_norm_sub_le hη.le ht
            (fun τ hτ ↦ (happrox τ hτ).le)) (sq_nonneg M))
        have h2 : M ^ 2 * (T * η) ≤ (M ^ 2 * T + 1) * (δ / (3 * (M ^ 2 * T + 1))) := by
          dsimp only [η]; rw [← mul_assoc]; gcongr; linarith
        exact (h1.trans h2).trans_eq (by
          have hne : M ^ 2 * T + 1 ≠ 0 := by positivity
          field_simp [hne])
      have hd1 := (dist_eq_norm _ _).trans_le (happrox_err lam₁)
      have hd3 : dist (advDiffApproxConv p hε B lam₂ t) (advDiffApproxConv p hε g lam₂ t) ≤
          δ / 3 := by rw [dist_comm, dist_eq_norm]; exact happrox_err lam₂
      linarith [hΛ lam₁ hlam₁ lam₂ hlam₂ t ht, dist_triangle4 (advDiffApproxConv p hε g lam₁ t)
        (advDiffApproxConv p hε B lam₁ t) (advDiffApproxConv p hε B lam₂ t)
        (advDiffApproxConv p hε g lam₂ t)]
    exact huc.tendstoUniformlyOn_of_tendsto fun t ht ↦ by
      obtain ⟨y, (hy : Tendsto _ _ _)⟩ := CompleteSpace.complete (huc.cauchySeq ht)
      rw [show advDiffIntegratedConv p hε g t = y from hy.limUnder_eq]; exact hy

/-- Continuity of `advDiffIntegratedConv p hε g` on `[0, T]`. -/
theorem continuousOn_advDiffIntegratedConv (p : Params) {ε : ℝ} (hε : 0 < ε)
    {g : ℝ → SpaceY p.L} {T : ℝ} (hg : ContinuousOn g (Icc 0 T)) :
    ContinuousOn (advDiffIntegratedConv p hε g) (Icc 0 T) :=
  (tendstoUniformlyOn_advDiffApproxConv p hε hg).continuousOn
    (Eventually.of_forall fun lam ↦ continuousOn_advDiffApproxConv p hε hg lam).frequently

/-- Norm bound `‖(W *' g)(t)‖ ≤ (max α₁ α₂)² ∫₀ᵗ ‖g(τ)‖ dτ` for `0 ≤ t ≤ T`. -/
theorem norm_advDiffIntegratedConv_le (p : Params) {ε : ℝ} (hε : 0 < ε)
    {g : ℝ → SpaceY p.L} {T : ℝ} (hg : ContinuousOn g (Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖advDiffIntegratedConv p hε g t‖ ≤ (max p.α₁ p.α₂) ^ 2 * ∫ τ in (0 : ℝ)..t, ‖g τ‖ :=
  le_of_tendsto ((tendstoUniformlyOn_advDiffApproxConv p hε hg).tendsto_at ht).norm
    (Eventually.of_forall fun lam ↦ norm_advDiffApproxConv_le p hε hg lam ht)

/-- Lipschitz difference bound for `advDiffIntegratedConv` on `[0, T]`:
`‖(W *' g₁)(t) - (W *' g₂)(t)‖ ≤ (max α₁ α₂)² ∫₀ᵗ ‖g₁(τ) - g₂(τ)‖ dτ`. -/
theorem norm_advDiffIntegratedConv_sub_le (p : Params) {ε : ℝ} (hε : 0 < ε)
    {g₁ g₂ : ℝ → SpaceY p.L} {T : ℝ} (hg₁ : ContinuousOn g₁ (Icc 0 T))
    (hg₂ : ContinuousOn g₂ (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖advDiffIntegratedConv p hε g₁ t - advDiffIntegratedConv p hε g₂ t‖ ≤
      (max p.α₁ p.α₂) ^ 2 * ∫ τ in (0 : ℝ)..t, ‖g₁ τ - g₂ τ‖ := by
  refine le_of_tendsto (((tendstoUniformlyOn_advDiffApproxConv p hε hg₁).tendsto_at ht).sub
    ((tendstoUniformlyOn_advDiffApproxConv p hε hg₂).tendsto_at ht)).norm
    (Eventually.of_forall fun lam ↦ ?_)
  rw [← advDiffApproxConv_sub p hε hg₁ hg₂ lam ht]
  exact norm_advDiffApproxConv_le p hε (hg₁.sub hg₂) lam ht

/-- Cocycle identity for `advDiffIntegratedConv`: for `0 ≤ s`, `0 ≤ t`, and `g` continuous on
`[0, s + t]`,
`(W *' g)(s + t) = S(t) ((W *' g)(s)) + (W *' g(s + ·))(t)`. -/
theorem advDiffIntegratedConv_add (p : Params) {ε : ℝ} (hε : 0 < ε)
    {g : ℝ → SpaceY p.L} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hg : ContinuousOn g (Icc 0 (s + t))) :
    advDiffIntegratedConv p hε g (s + t) =
      (advDiffSemigroup p hε).realOperator t (advDiffIntegratedConv p hε g s) +
        advDiffIntegratedConv p hε (fun r ↦ g (s + r)) t := by
  let S := advDiffSemigroup p hε
  have hgs : ContinuousOn g (Icc 0 s) := hg.mono (Icc_subset_Icc_right (by linarith))
  have hg_shift : ContinuousOn (fun r ↦ g (s + r)) (Icc 0 t) :=
    hg.comp (continuous_const.add continuous_id).continuousOn fun r hr ↦
      ⟨add_nonneg hs hr.1, by linarith [hr.2]⟩
  have h1 := (tendstoUniformlyOn_advDiffApproxConv p hε hg).tendsto_at ⟨add_nonneg hs ht, le_rfl⟩
  have h2 := (S.realOperator t).continuous.continuousAt.tendsto.comp
    ((tendstoUniformlyOn_advDiffApproxConv p hε hgs).tendsto_at ⟨hs, le_rfl⟩)
  have h3 := (tendstoUniformlyOn_advDiffApproxConv p hε hg_shift).tendsto_at ⟨ht, le_rfl⟩
  refine tendsto_nhds_unique h1 ((h2.add h3).congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  dsimp only [Function.comp_apply, advDiffApproxConv]; split_ifs with h1'
  · rw [max_eq_left (add_nonneg hs ht), max_eq_left hs, max_eq_left ht]
    have h_full := intervalIntegrable_approxConv_integrand p hε hg h1' ⟨add_nonneg hs ht, le_rfl⟩
    have hpush : S.realOperator t (∫ τ in (0 : ℝ)..s, S.realOperator (s - τ)
        (lam • advDiffYResolventCLM p hε h1' (g τ))) = ∫ τ in (0 : ℝ)..s,
        S.realOperator (s + t - τ) (lam • advDiffYResolventCLM p hε h1' (g τ)) := by
      rw [← (S.realOperator t).intervalIntegral_comp_comm
        (intervalIntegrable_approxConv_integrand p hε hgs h1' ⟨hs, le_rfl⟩)]
      exact intervalIntegral.integral_congr fun τ hτ ↦ by
        rw [← S.realOperator_add_apply t (s - τ) ht (sub_nonneg.mpr (uIcc_of_le hs ▸ hτ).2)]
        congr 2; ring
    have hshift : ∫ τ in s..(s + t),
          S.realOperator (s + t - τ) (lam • advDiffYResolventCLM p hε h1' (g τ)) =
        ∫ r in (0 : ℝ)..t,
          S.realOperator (t - r) (lam • advDiffYResolventCLM p hε h1' (g (s + r))) := by
      have hcomp := intervalIntegral.integral_comp_add_left (fun τ ↦
        S.realOperator (s + t - τ) (lam • advDiffYResolventCLM p hε h1' (g τ))) s (a := 0) (b := t)
      rw [add_zero] at hcomp; rw [← hcomp]
      exact intervalIntegral.integral_congr fun r _ ↦ by congr 2; ring
    rw [hpush, ← hshift, intervalIntegral.integral_add_adjacent_intervals
      (h_full.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le (add_nonneg hs ht)]; exact ⟨hs,
        by linarith⟩)))
      (h_full.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le (add_nonneg hs ht)]; exact ⟨hs,
        by linarith⟩)))]
  · exact absurd hlam h1'

private noncomputable def integratedSemigroupAntideriv (p : Params) {ε : ℝ} (hε : 0 < ε)
    (y : SpaceY p.L) (r : ℝ) : SpaceYBC p :=
  ∫ s in (0 : ℝ)..r, advDiffIntegratedSemigroup p hε s y

private lemma integratedSemigroupAntideriv_of_nonpos (p : Params) {ε : ℝ} (hε : 0 < ε)
    (y : SpaceY p.L) {r : ℝ} (hr : r ≤ 0) : integratedSemigroupAntideriv p hε y r = 0 := by
  dsimp only [integratedSemigroupAntideriv]; rw [intervalIntegral.integral_symm]
  rw [show ∫ s in r..(0 : ℝ), advDiffIntegratedSemigroup p hε s y = 0 from by
    rw [← intervalIntegral.integral_zero (a := r) (b := (0 : ℝ)) (E := SpaceYBC p)]
    exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [advDiffIntegratedSemigroup_of_nonpos p hε (uIcc_of_le hr ▸ hs).2]; rfl, neg_zero]

private lemma hasDerivAt_integratedSemigroupAntideriv (p : Params) {ε : ℝ} (hε : 0 < ε)
    (y : SpaceY p.L) (r : ℝ) :
    HasDerivAt (integratedSemigroupAntideriv p hε y) (advDiffIntegratedSemigroup p hε r y) r :=
  intervalIntegral.integral_hasDerivAt_right
    ((continuous_advDiffIntegratedSemigroup_apply p hε y).intervalIntegrable _ _)
    ((continuous_advDiffIntegratedSemigroup_apply p hε y).stronglyMeasurableAtFilter _ _)
    (continuous_advDiffIntegratedSemigroup_apply p hε y).continuousAt

private lemma integral_smul_zero_tail {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ' : ℝ → ℝ} {T s : ℝ} (hs : s ∈ Icc 0 T) (hφ' : ContinuousOn φ' (Icc 0 T))
    {F : ℝ → E} (hFc : Continuous F) (hF0 : ∀ r ≤ 0, F r = 0) :
    ∫ τ in (0 : ℝ)..T, φ' τ • F (s - τ) = ∫ τ in (0 : ℝ)..s, φ' τ • F (s - τ) := by
  have hzero : ∫ τ in s..T, φ' τ • F (s - τ) = 0 := by
    rw [← intervalIntegral.integral_zero (a := s) (b := T) (E := E)]
    exact intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [hF0 _ (sub_nonpos.mpr (uIcc_of_le hs.2 ▸ hτ).1), smul_zero]
  have hcomp : Continuous (fun τ ↦ F (s - τ)) := hFc.comp (continuous_const.sub continuous_id)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (uIcc_of_le hs.1 ▸ ((hφ'.mono (Icc_subset_Icc_right hs.2)).smul hcomp.continuousOn :
      ContinuousOn (fun τ ↦ φ' τ • F (s - τ)) (Icc 0 s))).intervalIntegrable
    (uIcc_of_le hs.2 ▸ ((hφ'.mono (Icc_subset_Icc_left hs.1)).smul hcomp.continuousOn :
      ContinuousOn (fun τ ↦ φ' τ • F (s - τ)) (Icc s T))).intervalIntegrable, hzero, add_zero]

private lemma hasDerivAt_integral_IW (p : Params) {ε : ℝ} (hε : 0 < ε)
    {φ' : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hφ' : ContinuousOn φ' (Icc 0 T))
    (v : SpaceY p.L) (s : ℝ) :
    HasDerivAt (fun r ↦ ∫ τ in (0 : ℝ)..T, φ' τ • integratedSemigroupAntideriv p hε v (r - τ))
      (∫ τ in (0 : ℝ)..T, φ' τ • advDiffIntegratedSemigroup p hε (s - τ) v) s := by
  let W := advDiffIntegratedSemigroup p hε; let IW := integratedSemigroupAntideriv p hε v
  have hIW_cont : Continuous IW := intervalIntegral.continuous_primitive
    (fun a b ↦ (continuous_advDiffIntegratedSemigroup_apply p hε v).intervalIntegrable a b) 0
  simp_rw [intervalIntegral.integral_of_le hT]
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ'
  let K : ℝ := B * ((max p.α₁ p.α₂) ^ 2 * (|s| + 1 + T) * ‖v‖)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioc 0 T))
    (F := fun r τ ↦ φ' τ • IW (r - τ)) (F' := fun r τ ↦ φ' τ • W (r - τ) v)
    (s := Metric.ball s 1) (bound := fun _ ↦ K) (x₀ := s)
    (Metric.ball_mem_nhds s one_pos) ?_ ?_ ?_ ?_ (integrable_const K) ?_).2
  · exact Eventually.of_forall fun r ↦ ((hφ'.smul (hIW_cont.comp
      (continuous_const.sub continuous_id)).continuousOn).mono
      Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · exact (hφ'.smul (hIW_cont.comp
      (continuous_const.sub continuous_id)).continuousOn).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  · exact ((hφ'.smul ((continuous_advDiffIntegratedSemigroup_apply p hε v).comp
      (continuous_const.sub continuous_id)).continuousOn).mono
      Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · refine ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ r hr ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq] at hr
    have hr_abs : |r - τ| ≤ |s| + 1 + T := by
      have h1 : |r| ≤ |s| + 1 := by have := abs_sub_abs_le_abs_sub r s; linarith
      have h2 : |τ| ≤ T := by rw [abs_of_pos hτ.1]; exact hτ.2
      exact (abs_sub r τ).trans (by linarith)
    have hW_le : ‖W (r - τ) v‖ ≤ (max p.α₁ p.α₂) ^ 2 * (|s| + 1 + T) * ‖v‖ := by
      rcases le_or_gt (r - τ) 0 with hneg | hpos
      · rw [show W (r - τ) v = 0 from by
          change advDiffIntegratedSemigroup p hε (r - τ) v = 0
          rw [advDiffIntegratedSemigroup_of_nonpos p hε hneg]; rfl, norm_zero]
        have hM := max_alpha_nonneg p; have hs1 : 0 ≤ |s| + 1 + T := by positivity
        positivity
      · exact ((W (r - τ)).le_opNorm v).trans (mul_le_mul_of_nonneg_right
          ((norm_advDiffIntegratedSemigroup_le p hε hpos.le).trans
            (mul_le_mul_of_nonneg_left ((le_abs_self (r - τ)).trans hr_abs) (sq_nonneg _)))
          (norm_nonneg _))
    have hφ_le : ‖φ' τ‖ ≤ B := hB τ ⟨hτ.1.le, hτ.2⟩; rw [Real.norm_eq_abs] at hφ_le
    exact (norm_smul _ _).le.trans (mul_le_mul hφ_le hW_le (norm_nonneg _)
      ((abs_nonneg _).trans hφ_le))
  · refine ae_restrict_of_forall_mem measurableSet_Ioc fun τ _ r _ ↦ ?_
    have hd : HasDerivAt (fun x : ℝ ↦ x - τ) 1 r := (hasDerivAt_id r).sub_const τ
    have hcomp := (hasDerivAt_integratedSemigroupAntideriv p hε v (r - τ)).scomp r hd
    rw [one_smul] at hcomp; exact hcomp.const_smul (φ' τ)

private lemma integral_advDiffIntegratedConv_smul_const_eq (p : Params) {ε : ℝ} (hε : 0 < ε)
    {φ φ' : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hφ : ∀ τ ∈ Icc 0 T, HasDerivAt φ (φ' τ) τ)
    (hφ' : ContinuousOn φ' (Icc 0 T)) (v : SpaceY p.L) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ s in (0 : ℝ)..t, advDiffIntegratedConv p hε (fun τ ↦ φ τ • v) s =
      ∫ τ in (0 : ℝ)..t, advDiffIntegratedSemigroup p hε (t - τ) (φ τ • v) := by
  let W := advDiffIntegratedSemigroup p hε; let IW := integratedSemigroupAntideriv p hε v
  let L : ℝ → SpaceYBC p := fun s ↦ φ 0 • W s v + ∫ τ in (0 : ℝ)..(max s 0), φ' τ • W (s - τ) v
  have hφc : ContinuousOn φ (Icc 0 T) := fun τ hτ ↦ (hφ τ hτ).continuousAt.continuousWithinAt
  have hconv_eq : ∀ s ∈ Icc 0 T, advDiffIntegratedConv p hε (fun τ ↦ φ τ • v) s = L s := fun s hs ↦
    tendsto_nhds_unique ((tendstoUniformlyOn_advDiffApproxConv p hε
      (hφc.smul continuousOn_const)).tendsto_at hs)
      ((tendstoUniformlyOn_advDiffApproxConv_smul_const p hε hT hφ hφ' v).tendsto_at hs)
  let Φ : ℝ → SpaceYBC p := fun s ↦ φ 0 • IW s + ∫ τ in (0 : ℝ)..T, φ' τ • IW (s - τ)
  have hIW_cont : Continuous IW := intervalIntegral.continuous_primitive
    (fun a b ↦ (continuous_advDiffIntegratedSemigroup_apply p hε v).intervalIntegrable a b) 0
  have hWc := continuous_advDiffIntegratedSemigroup_apply p hε v
  have hΦ_deriv : ∀ s ∈ Icc 0 T, HasDerivAt Φ (L s) s := fun s hs ↦ by
    have hF_deriv := hasDerivAt_integral_IW p hε hT hφ' v s
    rw [integral_smul_zero_tail hs hφ' hWc (fun r hr ↦ by
      change advDiffIntegratedSemigroup p hε r v = 0
      rw [advDiffIntegratedSemigroup_of_nonpos p hε hr]; rfl)] at hF_deriv
    have hF_deriv' : HasDerivAt (fun r ↦ ∫ τ in (0 : ℝ)..T, φ' τ • IW (r - τ))
        (∫ τ in (0 : ℝ)..max s 0, φ' τ • W (s - τ) v) s := by
      simpa only [max_eq_left hs.1] using hF_deriv
    exact ((hasDerivAt_integratedSemigroupAntideriv p hε v s).const_smul (φ 0)).add hF_deriv'
  have hΦ_0 : Φ 0 = 0 := by
    dsimp only [Φ, IW]; rw [integratedSemigroupAntideriv_of_nonpos p hε v le_rfl, smul_zero,
      zero_add, ← intervalIntegral.integral_zero (a := (0 : ℝ)) (b := T) (E := SpaceYBC p)]
    exact intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [integratedSemigroupAntideriv_of_nonpos p hε v (by linarith [(uIcc_of_le hT ▸ hτ).1]),
        smul_zero]
  have hΦ_t : Φ t = ∫ τ in (0 : ℝ)..t, W (t - τ) (φ τ • v) := by
    have hΦ_split : Φ t = φ 0 • IW t + ∫ τ in (0 : ℝ)..t, φ' τ • IW (t - τ) := by
      dsimp only [Φ]
      rw [integral_smul_zero_tail ht hφ' hIW_cont
        (fun r hr ↦ integratedSemigroupAntideriv_of_nonpos p hε v hr)]
    let ψ : ℝ → SpaceYBC p := fun τ ↦ -IW (t - τ)
    have hψ_deriv : ∀ τ ∈ uIcc (0 : ℝ) t, HasDerivAt ψ (W (t - τ) v) τ := fun τ _ ↦ by
      have hd : HasDerivAt (fun x : ℝ ↦ t - x) (-1) τ := (hasDerivAt_id τ).const_sub t
      have h1 : HasDerivAt (fun x ↦ IW (t - x)) ((-1 : ℝ) • W (t - τ) v) τ :=
        (hasDerivAt_integratedSemigroupAntideriv p hε v (t - τ)).scomp τ hd
      have h2 := h1.neg; rw [neg_smul, one_smul, neg_neg] at h2; exact h2
    have hibp := intervalIntegral.integral_smul_deriv_eq_deriv_smul
      (fun τ hτ ↦ hφ τ ⟨(uIcc_of_le ht.1 ▸ hτ).1, (uIcc_of_le ht.1 ▸ hτ).2.trans ht.2⟩)
      hψ_deriv (uIcc_of_le ht.1 ▸ hφ'.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable
      ((hWc.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 t)
    have hW_eq : ∫ τ in (0 : ℝ)..t, W (t - τ) (φ τ • v) = ∫ τ in (0 : ℝ)..t, φ τ • W (t - τ) v :=
      intervalIntegral.integral_congr fun τ _ ↦ map_smul _ _ _
    have hneg_int : ∫ τ in (0 : ℝ)..t, φ' τ • ψ τ = -∫ τ in (0 : ℝ)..t, φ' τ • IW (t - τ) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun τ _ ↦ by simp [ψ, smul_neg]
    have hψt : ψ t = 0 := by simp [ψ, IW, integratedSemigroupAntideriv]
    have hψ0 : ψ 0 = -IW t := by simp [ψ]
    rw [hW_eq, hibp, hψt, smul_zero, zero_sub, hψ0, smul_neg, neg_neg, hΦ_split, hneg_int,
      sub_neg_eq_add]
  have hint_L : IntervalIntegrable L volume 0 t :=
    (uIcc_of_le ht.1 ▸ ((continuousOn_advDiffIntegratedConv p hε (hφc.smul continuousOn_const)).mono
      (Icc_subset_Icc_right ht.2)).congr fun s hs ↦
        (hconv_eq s ⟨hs.1, hs.2.trans ht.2⟩).symm).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (fun s hs ↦ (hΦ_deriv s ⟨hs.1, hs.2.trans ht.2⟩).continuousAt.continuousWithinAt)
    (fun s hs ↦ hΦ_deriv s ⟨hs.1.le, hs.2.le.trans ht.2⟩) hint_L
  rw [hΦ_0, sub_zero, hΦ_t] at hftc
  calc ∫ s in (0 : ℝ)..t, advDiffIntegratedConv p hε (fun τ ↦ φ τ • v) s
      = ∫ s in (0 : ℝ)..t, L s := intervalIntegral.integral_congr fun s hs ↦ by
          have hsI := uIcc_of_le ht.1 ▸ hs; exact hconv_eq s ⟨hsI.1, hsI.2.trans ht.2⟩
    _ = ∫ τ in (0 : ℝ)..t, W (t - τ) (φ τ • v) := hftc

private lemma continuousOn_advDiffIntegratedSemigroup_comp (p : Params) {ε : ℝ} (hε : 0 < ε)
    {g : ℝ → SpaceY p.L} {t : ℝ} (hg : ContinuousOn g (Icc 0 t)) :
    ContinuousOn (fun τ ↦ advDiffIntegratedSemigroup p hε (t - τ) (g τ)) (Icc 0 t) :=
  ((continuous_advDiffIntegratedSemigroup p hε).comp
    (continuous_const.sub continuous_id)).continuousOn.clm_apply hg

private lemma advDiffIntegratedConv_finset_sum (p : Params) {ε : ℝ} (hε : 0 < ε) {ι : Type*}
    (s : Finset ι) (g : ι → ℝ → SpaceY p.L) {T : ℝ}
    (hg : ∀ i ∈ s, ContinuousOn (g i) (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    advDiffIntegratedConv p hε (fun τ ↦ ∑ i ∈ s, g i τ) t =
      ∑ i ∈ s, advDiffIntegratedConv p hε (g i) t :=
  tendsto_nhds_unique
    ((tendstoUniformlyOn_advDiffApproxConv p hε (continuousOn_finsetSum s hg)).tendsto_at ht)
    ((tendsto_finsetSum s fun i hi ↦
      (tendstoUniformlyOn_advDiffApproxConv p hε (hg i hi)).tendsto_at ht).congr'
      (Eventually.of_forall fun lam ↦ (advDiffApproxConv_finset_sum p hε s g hg lam ht).symm))

/-- Integral identity for `advDiffIntegratedConv` on `[0, T]` (`T ≥ 0`):
`∫₀ᵗ (W *' g)(s) ds = ∫₀ᵗ W(t - τ) g(τ) dτ` for all `t ∈ [0, T]`. -/
theorem integral_advDiffIntegratedConv_eq (p : Params) {ε : ℝ} (hε : 0 < ε)
    {g : ℝ → SpaceY p.L} {T : ℝ} (hg : ContinuousOn g (Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ s in (0 : ℝ)..t, advDiffIntegratedConv p hε g s =
      ∫ τ in (0 : ℝ)..t, advDiffIntegratedSemigroup p hε (t - τ) (g τ) := by
  rcases eq_or_lt_of_le (ht.1.trans ht.2) with hT0 | hT
  · rw [le_antisymm (ht.2.trans hT0.symm.le) ht.1,
      intervalIntegral.integral_same, intervalIntegral.integral_same]
  · rw [← norm_sub_eq_zero_iff]
    refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) (norm_nonneg _)
    rw [zero_add]; let M := max p.α₁ p.α₂; let C : ℝ := 2 * (M ^ 2 * T ^ 2 + 1)
    have hM := max_alpha_nonneg p; have hC_pos : 0 < C := by positivity
    let η : ℝ := δ / C; have hη : 0 < η := div_pos hδ hC_pos
    obtain ⟨n, φ, φ', v, hφ, hφ', happrox⟩ := exists_bernstein_approx_on_Icc p g hT hg hη
    let B : ℝ → SpaceY p.L := fun τ ↦ ∑ k : Fin (n + 1), φ k τ • v k
    have hφ_cont : ∀ k, ContinuousOn (fun τ ↦ φ k τ • v k) (Icc 0 T) := fun k ↦
      (show ContinuousOn (φ k) (Icc 0 T) from
        fun τ _ ↦ (hφ k τ).continuousAt.continuousWithinAt).smul continuousOn_const
    have hB_cont : ContinuousOn B (Icc 0 T) :=
      continuousOn_finsetSum Finset.univ fun k _ ↦ hφ_cont k
    have hB_eq : ∫ s in (0 : ℝ)..t, advDiffIntegratedConv p hε B s =
        ∫ τ in (0 : ℝ)..t, advDiffIntegratedSemigroup p hε (t - τ) (B τ) := by
      rw [show ∫ s in (0 : ℝ)..t, advDiffIntegratedConv p hε B s = ∑ k : Fin (n + 1),
          ∫ s in (0 : ℝ)..t, advDiffIntegratedConv p hε (fun τ ↦ φ k τ • v k) s from by
        rw [← intervalIntegral.integral_finsetSum fun k _ ↦ (uIcc_of_le ht.1 ▸
          (continuousOn_advDiffIntegratedConv p hε (hφ_cont k)).mono
          (Icc_subset_Icc_right ht.2)).intervalIntegrable]
        exact intervalIntegral.integral_congr fun s hs ↦ advDiffIntegratedConv_finset_sum p hε
          Finset.univ _ (fun k _ ↦ hφ_cont k)
          ⟨(uIcc_of_le ht.1 ▸ hs).1, (uIcc_of_le ht.1 ▸ hs).2.trans ht.2⟩]
      rw [show ∫ τ in (0 : ℝ)..t, advDiffIntegratedSemigroup p hε (t - τ) (B τ) =
          ∑ k : Fin (n + 1),
            ∫ τ in (0 : ℝ)..t, advDiffIntegratedSemigroup p hε (t - τ) (φ k τ • v k) from by
        rw [← intervalIntegral.integral_finsetSum fun k _ ↦ (uIcc_of_le ht.1 ▸
          continuousOn_advDiffIntegratedSemigroup_comp p hε
          ((hφ_cont k).mono (Icc_subset_Icc_right ht.2))).intervalIntegrable]
        exact intervalIntegral.integral_congr fun τ _ ↦ map_sum _ _ _]
      exact Finset.sum_congr rfl fun k _ ↦ integral_advDiffIntegratedConv_smul_const_eq p hε hT.le
        (fun τ _ ↦ hφ k τ) (hφ' k).continuousOn (v k) ht
    have h_err1 : ‖(∫ s in (0 : ℝ)..t, advDiffIntegratedConv p hε g s) -
          ∫ s in (0 : ℝ)..t, advDiffIntegratedConv p hε B s‖ ≤ M ^ 2 * T ^ 2 * η := by
      rw [← intervalIntegral.integral_sub
        (uIcc_of_le ht.1 ▸ (continuousOn_advDiffIntegratedConv p hε hg).mono
          (Icc_subset_Icc_right ht.2)).intervalIntegrable
        (uIcc_of_le ht.1 ▸ (continuousOn_advDiffIntegratedConv p hε hB_cont).mono
          (Icc_subset_Icc_right ht.2)).intervalIntegrable]
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
        (C := M ^ 2 * T * η) (f := fun s ↦ advDiffIntegratedConv p hε g s -
          advDiffIntegratedConv p hε B s) fun s hs ↦ by
        have hsIcc : s ∈ Icc 0 T :=
          ⟨(uIoc_of_le ht.1 ▸ hs).1.le, (uIoc_of_le ht.1 ▸ hs).2.trans ht.2⟩
        exact (norm_advDiffIntegratedConv_sub_le p hε hg hB_cont hsIcc).trans
          ((mul_le_mul_of_nonneg_left (integral_norm_sub_le hη.le hsIcc
            (fun τ hτ ↦ (happrox τ hτ).le)) (sq_nonneg M)).trans_eq (by ring))
      rw [sub_zero, abs_of_nonneg ht.1] at hb
      exact hb.trans ((mul_le_mul_of_nonneg_left ht.2 (by positivity)).trans_eq (by ring))
    have h_err2 : ‖(∫ τ in (0 : ℝ)..t, advDiffIntegratedSemigroup p hε (t - τ) (B τ)) -
          ∫ τ in (0 : ℝ)..t, advDiffIntegratedSemigroup p hε (t - τ) (g τ)‖ ≤
        M ^ 2 * T ^ 2 * η := by
      rw [← intervalIntegral.integral_sub
        (uIcc_of_le ht.1 ▸ continuousOn_advDiffIntegratedSemigroup_comp p hε
          (hB_cont.mono (Icc_subset_Icc_right ht.2))).intervalIntegrable
        (uIcc_of_le ht.1 ▸ continuousOn_advDiffIntegratedSemigroup_comp p hε
          (hg.mono (Icc_subset_Icc_right ht.2))).intervalIntegrable]
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
        (C := M ^ 2 * T * η) (f := fun τ ↦ advDiffIntegratedSemigroup p hε (t - τ) (B τ) -
          advDiffIntegratedSemigroup p hε (t - τ) (g τ)) fun τ hτ ↦ by
        have hτIcc : τ ∈ Icc 0 T :=
          ⟨(uIoc_of_le ht.1 ▸ hτ).1.le, (uIoc_of_le ht.1 ▸ hτ).2.trans ht.2⟩
        rw [← map_sub]
        have hWn : ‖advDiffIntegratedSemigroup p hε (t - τ)‖ ≤ M ^ 2 * T :=
          (norm_advDiffIntegratedSemigroup_le p hε (sub_nonneg.mpr (uIoc_of_le ht.1 ▸ hτ).2)).trans
            (mul_le_mul_of_nonneg_left (by linarith [hτIcc.1, ht.2]) (sq_nonneg M))
        exact ((advDiffIntegratedSemigroup p hε (t - τ)).le_opNorm _).trans
          ((mul_le_mul hWn (happrox τ hτIcc).le (norm_nonneg _) (by positivity)).trans_eq (by ring))
      rw [sub_zero, abs_of_nonneg ht.1] at hb
      exact hb.trans ((mul_le_mul_of_nonneg_left ht.2 (by positivity)).trans_eq (by ring))
    rw [show (∫ s in (0 : ℝ)..t, advDiffIntegratedConv p hε g s) -
        ∫ τ in (0 : ℝ)..t, advDiffIntegratedSemigroup p hε (t - τ) (g τ) =
      ((∫ s in (0 : ℝ)..t, advDiffIntegratedConv p hε g s) -
        ∫ s in (0 : ℝ)..t, advDiffIntegratedConv p hε B s) +
      ((∫ τ in (0 : ℝ)..t, advDiffIntegratedSemigroup p hε (t - τ) (B τ)) -
        ∫ τ in (0 : ℝ)..t, advDiffIntegratedSemigroup p hε (t - τ) (g τ)) from by rw [hB_eq]; abel]
    exact ((norm_add_le _ _).trans (add_le_add h_err1 h_err2)).trans
      ((by dsimp only [η, C]; nlinarith [div_mul_cancel₀ δ hC_pos.ne'] :
        M ^ 2 * T ^ 2 * η + M ^ 2 * T ^ 2 * η ≤ C * (δ / C)).trans_eq
        (mul_div_cancel₀ δ hC_pos.ne'))

/-- Differentiability of the integrated-semigroup Duhamel integral: for `0 < t < T` and `g`
continuous on `[0, T]`,
`d/dt ∫₀ᵗ W(t - τ) g(τ) dτ = (W *' g)(t)`. -/
theorem hasDerivAt_integratedSemigroup_duhamel (p : Params) {ε : ℝ} (hε : 0 < ε)
    {g : ℝ → SpaceY p.L} {T : ℝ} (hg : ContinuousOn g (Icc 0 T)) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s ↦ ∫ τ in (0 : ℝ)..s, advDiffIntegratedSemigroup p hε (s - τ) (g τ))
      (advDiffIntegratedConv p hε g t) t := by
  have hcOn := continuousOn_advDiffIntegratedConv p hε hg
  have hIcc_nhds : Icc 0 T ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  refine (intervalIntegral.integral_hasDerivAt_right
    (uIcc_of_le ht.1.le ▸ hcOn.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable
    ((hcOn.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
    ((hcOn t (Ioo_subset_Icc_self ht)).continuousAt hIcc_nhds)).congr_of_eventuallyEq ?_
  filter_upwards [hIcc_nhds] with s hs; exact (integral_advDiffIntegratedConv_eq p hε hg hs).symm

/-- Agreement with the classical Duhamel integral on `SpaceYBC p`: if `g τ = ι (h τ)` for all
`τ ∈ [0, T]` with `h` continuous on `[0, T]`, then
`(W *' g)(t) = ∫₀ᵗ S(t - τ) h(τ) dτ` for all `t ∈ [0, T]`. -/
theorem advDiffIntegratedConv_eq_duhamel_of_mem (p : Params) {ε : ℝ} (hε : 0 < ε)
    {g : ℝ → SpaceY p.L} {h : ℝ → SpaceYBC p} {T : ℝ}
    (hh : ContinuousOn h (Icc 0 T)) (hgh : ∀ τ ∈ Icc 0 T, g τ = spaceYBCIncl p (h τ))
    {t : ℝ} (ht : t ∈ Icc 0 T) : advDiffIntegratedConv p hε g t =
      ∫ τ in (0 : ℝ)..t, (advDiffSemigroup p hε).realOperator (t - τ) (h τ) := by
  let S := advDiffSemigroup p hε
  have hg : ContinuousOn g (Icc 0 T) :=
    ((spaceYBCIncl p).continuous.comp_continuousOn hh).congr fun τ hτ ↦ hgh τ hτ
  have hseq := ((tendstoUniformlyOn_advDiffApproxConv p hε hg).tendsto_at ht).comp
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  have hres_tend : ∀ v : SpaceYBC p, Tendsto (fun lam : ℝ ↦ lam • advDiffYResolventCLM p hε
      (lt_of_lt_of_le zero_lt_one (le_max_right lam 1)) (spaceYBCIncl p v)) atTop (𝓝 v) :=
        fun v ↦ by
    have hbound : ∀ lam : ℝ, 0 < lam →
        ‖LinearPMap.resolvent S.generator lam‖ ≤ max p.α₁ p.α₂ / lam := fun lam hlam ↦ by
      rw [LinearPMap.resolvent_eq_of_isResolventAt (isResolventAt_advDiffYResolventCLM p hε hlam)]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul (norm_advDiffYResolventCLM_le p hε hlam) (norm_spaceYBCIncl_le p)
          (norm_nonneg _) (div_nonneg (max_alpha_nonneg p) hlam.le)).trans_eq (mul_one _))
    refine (tendsto_smul_resolvent_apply_atTop
      (fun lam hlam ↦ (isResolventAt_advDiffYResolventCLM p hε hlam).mem_resolventSet)
      hbound (S.generator_domain.symm ▸ S.dense_domain) v).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with lam hlam
    rw [LinearPMap.resolvent_eq_of_isResolventAt
      (isResolventAt_advDiffYResolventCLM p hε (zero_lt_one.trans_le hlam))]
    simp only [ContinuousLinearMap.comp_apply, max_eq_left hlam]
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  let F : ℕ → ℝ → SpaceYBC p := fun n τ ↦ S.realOperator (t - τ)
    (((n : ℝ) + 1) • advDiffYResolventCLM p hε (by positivity : (0 : ℝ) < (n : ℝ) + 1) (g τ))
  have hdom : Tendsto (fun n : ℕ ↦ ∫ τ in Ioc 0 t, F n τ) atTop
      (𝓝 (∫ τ in Ioc 0 t, S.realOperator (t - τ) (h τ))) := by
    refine tendsto_integral_of_dominated_convergence
      (bound := fun _ ↦ (max p.α₁ p.α₂) ^ 2 * B) ?_ (integrable_const _) ?_ ?_
    · exact fun n ↦ ((continuousOn_approxConv_integrand p hε hg
        (by positivity : (0 : ℝ) < (n : ℝ) + 1) ht).mono
        Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · refine fun n ↦ ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ ↦ ?_
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hgn : ‖g τ‖ ≤ B := by
        rw [hgh τ ⟨hτ.1.le, hτ.2.trans ht.2⟩, norm_spaceYBCIncl_apply]
        exact hB τ ⟨hτ.1.le, hτ.2.trans ht.2⟩
      exact ((S.realOperator (t - τ)).le_opNorm _).trans
        ((mul_le_mul (norm_advDiffSemigroup_realOperator_le p hε (t - τ))
          ((norm_smul_advDiffYResolventCLM_le p hε hn (g τ)).trans
            (mul_le_mul_of_nonneg_left hgn (max_alpha_nonneg p)))
          (norm_nonneg _) (max_alpha_nonneg p)).trans_eq (by ring))
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ ↦ ?_
      refine ((S.realOperator (t - τ)).continuous.continuousAt.tendsto.comp ((hres_tend (h τ)).comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n _
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.le_add_left 1 n
      simp only [F, Function.comp_apply, max_eq_left hn1, hgh τ ⟨hτ.1.le, hτ.2.trans ht.2⟩]
  rw [tendsto_nhds_unique (hseq.congr fun n ↦ by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    dsimp only [Function.comp_apply, advDiffApproxConv]; split_ifs with h'
    · rw [max_eq_left ht.1, intervalIntegral.integral_of_le ht.1]
    · exact absurd hn h') hdom, ← intervalIntegral.integral_of_le ht.1]

private lemma pde_coord_of_resolvent {ε c L α : ℝ} (hε : 0 < ε) (hc : 0 < c) (hL : 0 < L)
    (hα : 1 ≤ α) (u₀_i u_i U_i : SpaceXBC L α hL) (g_i : SpaceX L)
    (hU : U_i = advDiffResolventCLM hε hc hL hα zero_lt_one
      (spaceXBCIncl L α hL (U_i - u_i + u₀_i) + g_i)) :
    ∃ W W' W'' : ℝ → ℝ, (∀ x : Domain L, W x.1 = U_i.1 x) ∧
      (∀ x ∈ Icc 0 L, HasDerivAt W (W' x) x ∧ HasDerivAt W' (W'' x) x) ∧
      W L = α * W 0 ∧ W' L = W' 0 ∧
      ∀ x : Domain L, u_i.1 x = u₀_i.1 x + (ε * W'' x.1 - c * W' x.1) + g_i x := by
  let f : SpaceX L := spaceXBCIncl L α hL (U_i - u_i + u₀_i) + g_i
  obtain ⟨W, W', W'', hW_eq, hW_d, hW_ode, hW_bc1, hW_bc2⟩ :=
    advDiffResolventCLM_isSol hε hc hL hα zero_lt_one f
  refine ⟨W, W', W'', fun x ↦ (hW_eq x).trans (by rw [hU]), hW_d, hW_bc1, hW_bc2, fun x ↦ ?_⟩
  have hode := hW_ode x; have hu_eq : W x.1 = U_i.1 x := (hW_eq x).trans (by rw [hU])
  have hf_eq : f x = U_i.1 x - u_i.1 x + u₀_i.1 x + g_i x := by
    simp only [f, add_apply, spaceXBCIncl_apply]; rfl
  rw [one_mul, hu_eq, hf_eq] at hode; linarith

private lemma integral_approxConv_resolvent_eq (p : Params) {ε : ℝ} (hε : 0 < ε)
    {g : ℝ → SpaceY p.L} {T : ℝ} (hg : ContinuousOn g (Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) (n : ℕ) :
    ∫ s in (0 : ℝ)..t, advDiffApproxConv p hε g ((n : ℝ) + 1) s =
      advDiffYResolventCLM p hε zero_lt_one (spaceYBCIncl p
        ((∫ s in (0 : ℝ)..t, advDiffApproxConv p hε g ((n : ℝ) + 1) s) -
          advDiffApproxConv p hε g ((n : ℝ) + 1) t)) +
      ∫ τ in (0 : ℝ)..t, advDiffYResolventCLM p hε zero_lt_one (spaceYBCIncl p
        (((n : ℝ) + 1) • advDiffYResolventCLM p hε
          (by positivity : (0 : ℝ) < (n : ℝ) + 1) (g τ))) := by
  let S := advDiffSemigroup p hε; let R₁ := advDiffYResolventCLM p hε zero_lt_one
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let gExt : ℝ → SpaceYBC p := fun τ ↦
    ((n : ℝ) + 1) • advDiffYResolventCLM p hε hn (g (max 0 (min T τ)))
  have hgExt_cont : Continuous gExt :=
    ((advDiffYResolventCLM p hε hn).continuous.const_smul ((n : ℝ) + 1)).comp
      (hg.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
        fun τ ↦ ⟨le_max_left 0 _, max_le (ht.1.trans ht.2) (min_le_left T τ)⟩)
  have hmild := S.isInhomogeneousMildSolution_duhamel hgExt_cont.continuousOn 0
  have hdom' : (∫ s in (0 : ℝ)..t, S.duhamel gExt 0 s) ∈ S.generator.domain := by
    rw [intervalIntegral.integral_of_le ht.1]; exact hmild.integral_mem_domain ht.1
  have hleft := (isResolventAt_advDiffYResolventCLM p hε zero_lt_one).apply_smul_sub ⟨_, hdom'⟩
  rw [one_smul, show S.generator ⟨∫ s in (0 : ℝ)..t, S.duhamel gExt 0 s, hdom'⟩ =
      S.duhamel gExt 0 t - ∫ τ in (0 : ℝ)..t, gExt τ from by
    simp only [intervalIntegral.integral_of_le ht.1]; simpa only [sub_zero] using
      hmild.map_integral_eq ht.1] at hleft
  have hint_eq : ∫ s in (0 : ℝ)..t, advDiffApproxConv p hε g ((n : ℝ) + 1) s =
      ∫ s in (0 : ℝ)..t, S.duhamel gExt 0 s :=
    intervalIntegral.integral_congr fun s hs ↦ approxConv_eq_duhamel_gExt p hε (ht.1.trans ht.2) hn
      ⟨(uIcc_of_le ht.1 ▸ hs).1, (uIcc_of_le ht.1 ▸ hs).2.trans ht.2⟩
  have hg_eq : ∫ τ in (0 : ℝ)..t, gExt τ =
      ∫ τ in (0 : ℝ)..t, ((n : ℝ) + 1) • advDiffYResolventCLM p hε hn (g τ) :=
    intervalIntegral.integral_congr fun τ hτ ↦ by
      have hτIcc : τ ∈ Icc 0 T := ⟨(uIcc_of_le ht.1 ▸ hτ).1, (uIcc_of_le ht.1 ▸ hτ).2.trans ht.2⟩
      dsimp only [gExt]; rw [min_eq_right hτIcc.2, max_eq_right hτIcc.1]
  have hR_int : IntervalIntegrable
      (fun τ ↦ ((n : ℝ) + 1) • advDiffYResolventCLM p hε hn (g τ)) volume 0 t :=
    (uIcc_of_le ht.1 ▸ (((advDiffYResolventCLM p hε hn).continuous.const_smul
      ((n : ℝ) + 1)).comp_continuousOn (hg.mono (Icc_subset_Icc_right ht.2)))).intervalIntegrable
  dsimp only at hleft
  rw [← hint_eq, ← approxConv_eq_duhamel_gExt p hε (ht.1.trans ht.2) hn ht, hg_eq] at hleft
  conv_lhs => rw [← hleft]
  rw [sub_sub_eq_add_sub, add_sub_right_comm, map_add,
    ← (R₁.comp (spaceYBCIncl p)).intervalIntegral_comp_comm hR_int]
  simp only [ContinuousLinearMap.comp_apply]; rfl

/-- **Integrated classical PDE characterization for integrated-semigroup mild solutions**:
for `u₀ : SpaceYBC p`, `ContinuousOn g (Icc 0 T)`, `u t = S(t) u₀ + (W *' g)(t)`, and
`U t = ∫₀ᵗ u(s) ds`, we have for every `t ∈ [0, T]`:
1. `U t = R_Y(1) (ι (U t - u t + u₀) + ∫₀ᵗ g(τ) dτ)`,
2. Both coordinates `(U t).ofLp.1.1` and `(U t).ofLp.2.1` are classical `C²` functions on
   `[0, p.L]` satisfying the boundary conditions `U₁(L) = α₁ U₁(0)`, `U₁'(L) = U₁'(0)`,
   `U₂(L) = α₂ U₂(0)`, `U₂'(L) = U₂'(0)`, and the integrated PDE
   `u(t) = u₀ + (ε ∂_{xx} - c ∂_x)(U t) + ∫₀ᵗ g(τ) dτ`. -/
theorem integral_advDiffIntegratedMild_pde_eq (p : Params) {ε : ℝ} (hε : 0 < ε)
    (u₀ : SpaceYBC p) {g : ℝ → SpaceY p.L} {T : ℝ} (hg : ContinuousOn g (Icc 0 T)) :
    let u : ℝ → SpaceYBC p := fun t ↦
      (advDiffSemigroup p hε).realOperator t u₀ + advDiffIntegratedConv p hε g t
    let U : ℝ → SpaceYBC p := fun t ↦ ∫ s in (0 : ℝ)..t, u s
    ∀ t ∈ Icc 0 T,
      U t = advDiffYResolventCLM p hε zero_lt_one
          (spaceYBCIncl p (U t - u t + u₀) + ∫ τ in (0 : ℝ)..t, g τ) ∧
      (∃ U₁ U₁' U₁'' : ℝ → ℝ, (∀ x : Domain p.L, U₁ x.1 = (U t).ofLp.1.1 x) ∧
        (∀ x ∈ Icc 0 p.L, HasDerivAt U₁ (U₁' x) x ∧ HasDerivAt U₁' (U₁'' x) x) ∧
        U₁ p.L = p.α₁ * U₁ 0 ∧ U₁' p.L = U₁' 0 ∧
        ∀ x : Domain p.L, (u t).ofLp.1.1 x = u₀.ofLp.1.1 x + (ε * U₁'' x.1 - p.c * U₁' x.1) +
            (∫ τ in (0 : ℝ)..t, g τ).ofLp.1 x) ∧
      (∃ U₂ U₂' U₂'' : ℝ → ℝ, (∀ x : Domain p.L, U₂ x.1 = (U t).ofLp.2.1 x) ∧
        (∀ x ∈ Icc 0 p.L, HasDerivAt U₂ (U₂' x) x ∧ HasDerivAt U₂' (U₂'' x) x) ∧
        U₂ p.L = p.α₂ * U₂ 0 ∧ U₂' p.L = U₂' 0 ∧
        ∀ x : Domain p.L, (u t).ofLp.2.1 x = u₀.ofLp.2.1 x + (ε * U₂'' x.1 - p.c * U₂' x.1) +
            (∫ τ in (0 : ℝ)..t, g τ).ofLp.2 x) := by
  intro u U t ht
  let S := advDiffSemigroup p hε; let R₁ := advDiffYResolventCLM p hε zero_lt_one
  have hres := isResolventAt_advDiffYResolventCLM p hε zero_lt_one
  have hU_eq : U t = R₁ (spaceYBCIncl p (U t - u t + u₀) + ∫ τ in (0 : ℝ)..t, g τ) := by
    have hconv_int : IntervalIntegrable (advDiffIntegratedConv p hε g) volume 0 t :=
      (uIcc_of_le ht.1 ▸ (continuousOn_advDiffIntegratedConv p hε hg).mono
        (Icc_subset_Icc_right ht.2)).intervalIntegrable
    have hU_split : U t = (∫ s in (0 : ℝ)..t, S.realOperator s u₀) +
        ∫ s in (0 : ℝ)..t, advDiffIntegratedConv p hε g s :=
      intervalIntegral.integral_add ((S.continuous_realOperator_apply u₀).intervalIntegrable 0 t)
        hconv_int
    have hhom : ∫ s in (0 : ℝ)..t, S.realOperator s u₀ = R₁ (spaceYBCIncl p
        ((∫ s in (0 : ℝ)..t, S.realOperator s u₀) - S.realOperator t u₀ + u₀)) := by
      have hdom : (∫ s in (0 : ℝ)..t, S.realOperator s u₀) ∈ S.generator.domain := by
        rw [S.generator_domain]
        simpa only [intervalIntegral.integral_of_le ht.1] using S.integral_orbit_mem_domain u₀ t
      have hleft := hres.apply_smul_sub ⟨∫ s in (0 : ℝ)..t, S.realOperator s u₀, hdom⟩
      rw [one_smul, show S.generator ⟨∫ s in (0 : ℝ)..t, S.realOperator s u₀, hdom⟩ =
          S.realOperator t u₀ - u₀ from by
        simpa only [intervalIntegral.integral_of_le ht.1] using S.generator_integral_orbit u₀ t,
        ContinuousLinearMap.comp_apply] at hleft
      dsimp only at hleft; conv_lhs => rw [← hleft]
      congr 2; abel
    have hinhom : ∫ s in (0 : ℝ)..t, advDiffIntegratedConv p hε g s =
        R₁ (spaceYBCIncl p ((∫ s in (0 : ℝ)..t, advDiffIntegratedConv p hε g s) -
          advDiffIntegratedConv p hε g t) + ∫ τ in (0 : ℝ)..t, g τ) := by
      have hlhs_seq : Tendsto (fun n : ℕ ↦
          ∫ s in (0 : ℝ)..t, advDiffApproxConv p hε g ((n : ℝ) + 1) s)
          atTop (𝓝 (∫ s in (0 : ℝ)..t, advDiffIntegratedConv p hε g s)) := by
        rw [Metric.tendsto_nhds]; intro δ hδ
        rcases eq_or_lt_of_le ht.1 with ht0 | ht_pos
        · exact Eventually.of_forall fun _ ↦ by
            simpa only [← ht0, intervalIntegral.integral_same, dist_self]
        · obtain ⟨Λ, hΛ⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp
            (tendstoUniformlyOn_advDiffApproxConv p hε hg)) (δ / (2 * t)) (by positivity))
          obtain ⟨N, hN⟩ := exists_nat_gt Λ; refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
          have hlam : Λ ≤ (n : ℝ) + 1 := by have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
          have hi_n : IntervalIntegrable (fun s ↦ advDiffApproxConv p hε g ((n : ℝ) + 1) s)
              volume 0 t := (uIcc_of_le ht.1 ▸ (continuousOn_advDiffApproxConv p hε hg
                ((n : ℝ) + 1)).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable
          rw [dist_eq_norm, ← intervalIntegral.integral_sub hi_n hconv_int]
          have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
            (C := δ / (2 * t)) (f := fun s ↦ advDiffApproxConv p hε g ((n : ℝ) + 1) s -
              advDiffIntegratedConv p hε g s) fun s hs ↦ by
            rw [← dist_eq_norm, dist_comm]
            exact (hΛ _ hlam s
              ⟨(uIoc_of_le ht.1 ▸ hs).1.le, (uIoc_of_le ht.1 ▸ hs).2.trans ht.2⟩).le
          rw [sub_zero, abs_of_nonneg ht.1] at hb
          exact (hb.trans_eq (by field_simp [ht_pos.ne'])).trans_lt (half_lt_self hδ)
      have hconv_seq := ((tendstoUniformlyOn_advDiffApproxConv p hε hg).tendsto_at ht).comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      have hR_int_seq : Tendsto (fun n : ℕ ↦ ∫ τ in (0 : ℝ)..t, R₁ (spaceYBCIncl p
            (((n : ℝ) + 1) • advDiffYResolventCLM p hε
              (by positivity : (0 : ℝ) < (n : ℝ) + 1) (g τ))))
          atTop (𝓝 (R₁ (∫ τ in (0 : ℝ)..t, g τ))) := by
        obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
        let F : ℕ → ℝ → SpaceYBC p := fun n τ ↦ R₁ (spaceYBCIncl p (((n : ℝ) + 1) •
          advDiffYResolventCLM p hε (by positivity : (0 : ℝ) < (n : ℝ) + 1) (g τ)))
        have hdom : Tendsto (fun n : ℕ ↦ ∫ τ in Ioc 0 t, F n τ) atTop
            (𝓝 (∫ τ in Ioc 0 t, R₁ (g τ))) := by
          refine tendsto_integral_of_dominated_convergence
            (bound := fun _ ↦ (max p.α₁ p.α₂) ^ 2 * B) ?_ (integrable_const _) ?_ ?_
          · exact fun n ↦ ((R₁.comp (spaceYBCIncl p)).continuous.comp_continuousOn
              (((advDiffYResolventCLM p hε (by positivity : (0 : ℝ) < (n : ℝ) + 1)).continuous
                |>.const_smul ((n : ℝ) + 1)).comp_continuousOn
                (hg.mono (Icc_subset_Icc_right ht.2))) |>.mono
              Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
          · refine fun n ↦ ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ ↦ ?_
            have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
            have hR1 : ‖R₁‖ ≤ max p.α₁ p.α₂ := by
              simpa only [div_one] using norm_advDiffYResolventCLM_le p hε zero_lt_one
            refine (R₁.le_opNorm _).trans ?_; rw [norm_spaceYBCIncl_apply]
            exact (mul_le_mul hR1 ((norm_smul_advDiffYResolventCLM_le p hε hn (g τ)).trans
              (mul_le_mul_of_nonneg_left (hB τ ⟨hτ.1.le, hτ.2.trans ht.2⟩) (max_alpha_nonneg p)))
              (norm_nonneg _) (max_alpha_nonneg p)).trans_eq (by ring)
          · refine ae_restrict_of_forall_mem measurableSet_Ioc fun τ _ ↦ ?_
            refine ((tendsto_smul_advDiffYResolventCLM_incl p hε (g τ)).comp
              (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).congr'
              (Eventually.of_forall fun n ↦ ?_)
            have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
            simp only [F, Function.comp_apply, dite_eq_left hn]; rfl
        rw [← intervalIntegral.integral_of_le ht.1, R₁.intervalIntegral_comp_comm
          (uIcc_of_le ht.1 ▸ hg.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable] at hdom
        exact hdom.congr fun n ↦ (intervalIntegral.integral_of_le ht.1).symm
      have hrhs_seq := ((R₁.comp (spaceYBCIncl p)).continuous.continuousAt.tendsto.comp
        (hlhs_seq.sub hconv_seq)).add hR_int_seq
      rw [ContinuousLinearMap.comp_apply, ← map_add] at hrhs_seq
      exact tendsto_nhds_unique hlhs_seq
        (hrhs_seq.congr fun n ↦ (integral_approxConv_resolvent_eq p hε hg ht n).symm)
    conv_lhs => rw [hU_split, hhom, hinhom, ← map_add]
    congr 1; rw [hU_split]; dsimp only [u]; simp only [map_add, map_sub]; abel
  refine ⟨hU_eq, pde_coord_of_resolvent hε p.hc p.hL p.hα₁ _ _ _ _ ?_,
    pde_coord_of_resolvent hε p.hc p.hL p.hα₂ _ _ _ _ ?_⟩
  · simpa only [R₁, advDiffYResolventCLM_apply_fst, WithLp.ofLp_add, Prod.fst_add,
      spaceYBCIncl_apply_fst, WithLp.ofLp_sub, Prod.fst_sub, spaceXBCIncl_apply] using
      congrArg (fun z : SpaceYBC p ↦ z.ofLp.1) hU_eq
  · simpa only [R₁, advDiffYResolventCLM_apply_snd, WithLp.ofLp_add, Prod.snd_add,
      spaceYBCIncl_apply_snd, WithLp.ofLp_sub, Prod.snd_sub, spaceXBCIncl_apply] using
      congrArg (fun z : SpaceYBC p ↦ z.ofLp.2) hU_eq

end Papers.arxiv_2406_00458
