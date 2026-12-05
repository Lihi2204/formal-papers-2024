module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edwin Fong, Andrew Yiu, "Asymptotics for
   parametric martingale posteriors", arXiv:2410.17692, https://arxiv.org/abs/2410.17692, DOI:
   https://doi.org/10.1093/biomet/asag007. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17692.Multivariate

/-!
# Multivariate Fourth-Moment Uniform Integrability (`Proposition F.1`, `\ref{prop:Z4_mv}`)

This module formalizes Proposition F.1 (`\ref{prop:Z4_mv}`) from Section 5.1 and Appendix F of
Edwin Fong and Andrew Yiu, *"Asymptotics for parametric martingale posteriors"*
(`arXiv:2410.17692`): under `E_θ[‖Z(θ, Y)‖^4] ≤ B + C ‖θ‖^4` and `∑_{N > n} α_N^2 < ∞`, both
`sup_{N > n} E[‖θ_N‖^4]` and `sup_{N > n} E[‖Z_N‖^4]` are finite (`prop_Z4_mv_fourth_moment_bdd`),
and the squared Cramér–Wold projections `(⟨t, Z_N⟩^2)_{N > n}` are uniformly integrable for every
`t ∈ EuclideanSpace ℝ (Fin p)` (`prop_Z4_mv_satisfiesUI`, Assumption F.2 `\ref{as:UI_mv}`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2410_17692

section MultivariatePropositionZ4

private lemma z4_mv_linear_recurrence {u a : ℕ → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hu_nn : ∀ k, 0 ≤ u k) (ha_nn : ∀ k, 0 ≤ a k) (ha_sum : Summable a)
    (hrec : ∀ k, u (k + 1) ≤ (1 + c₁ * a k) * u k + c₂ * a k) :
    ∃ D₃ D₄ : ℝ, 0 ≤ D₃ ∧ 0 ≤ D₄ ∧ ∀ k, u k ≤ D₃ * u 0 + D₄ := by
  let S : ℝ := ∑' j, a j
  have hS_nn : 0 ≤ S := tsum_nonneg ha_nn
  have hgron := linear_recurrence_bdd_of_summable (hu_nn 0)
    (fun k ↦ mul_nonneg hc₁ (ha_nn k)) (fun k ↦ mul_nonneg hc₂ (ha_nn k))
    (ha_sum.mul_left c₁) (ha_sum.mul_left c₂) hrec
  refine ⟨Real.exp (c₁ * S), Real.exp (c₁ * S) * (c₂ * S),
    by positivity, by positivity, fun k ↦ ?_⟩
  refine (hgron k).trans ?_
  rw [tsum_mul_left, tsum_mul_left]
  dsimp only [S]
  ring_nf
  exact le_rfl

private lemma z4_mv_hz4_step {p : ℕ} {𝒴 Ω : Type*} [MeasurableSpace 𝒴] [MeasurableSpace Ω]
    {M : MultivariateParametricModel p 𝒴} (proc : MultivariateResamplingProcess M (Ω := Ω))
    {B C : ℝ}
    (hBC : ∀ θ ∈ M.Θ, Integrable (fun y ↦ ‖M.naturalGrad θ y‖ ^ 4 * M.density θ y) M.μ ∧
      ∫ y, ‖M.naturalGrad θ y‖ ^ 4 * M.density θ y ∂M.μ ≤ B + C * ‖θ‖ ^ 4)
    {m : ℕ} (hm : proc.n ≤ m) (hθ4 : Integrable (fun ω ↦ ‖proc.θ m ω‖ ^ 4) proc.P) :
    Integrable (fun ω ↦ ‖proc.naturalGradSeq (m + 1) ω‖ ^ 4) proc.P ∧
      ∫ ω, ‖proc.naturalGradSeq (m + 1) ω‖ ^ 4 ∂proc.P ≤
        B + C * ∫ ω, ‖proc.θ m ω‖ ^ 4 ∂proc.P := by
  have hnat_m : Measurable (Function.uncurry M.naturalGrad) :=
    M.measurable_naturalGrad_uncurry proc.measurable_score_uncurry proc.measurable_fisherInfo
  let g4 : EuclideanSpace ℝ (Fin p) → 𝒴 → ℝ := fun θ y ↦ ‖M.naturalGrad θ y‖ ^ 4
  have hg4_m : Measurable (Function.uncurry g4) :=
    (continuous_norm.measurable.comp hnat_m).pow_const 4
  obtain ⟨hint, hce⟩ := proc.condExp_predictive m hm g4 hg4_m fun θ hθ ↦ (hBC θ hθ).1
  refine ⟨hint, ?_⟩
  have hce_int : ∫ ω, ‖proc.naturalGradSeq (m + 1) ω‖ ^ 4 ∂proc.P =
      ∫ ω, ∫ y, ‖M.naturalGrad (proc.θ m ω) y‖ ^ 4 * M.density (proc.θ m ω) y ∂M.μ ∂proc.P := by
    rw [← integral_condExp (proc.ℱ.le m)]
    exact integral_congr_ae hce
  rw [hce_int]
  have h_rhs_int : Integrable (fun ω ↦ B + C * ‖proc.θ m ω‖ ^ 4) proc.P :=
    (integrable_const B).add (hθ4.const_mul C)
  have h_lhs_int : Integrable (fun ω ↦
      ∫ y, ‖M.naturalGrad (proc.θ m ω) y‖ ^ 4 * M.density (proc.θ m ω) y ∂M.μ) proc.P := by
    have hmeas_lhs : AEStronglyMeasurable (fun ω ↦
        ∫ y, ‖M.naturalGrad (proc.θ m ω) y‖ ^ 4 * M.density (proc.θ m ω) y ∂M.μ) proc.P :=
      ((stronglyMeasurable_condExp (μ := proc.P) (m := proc.ℱ m)
        (f := fun ω ↦ ‖proc.naturalGradSeq (m + 1) ω‖ ^ 4)).mono
        (proc.ℱ.le m)).aestronglyMeasurable.congr hce
    refine h_rhs_int.mono' hmeas_lhs (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun y ↦
      mul_nonneg (pow_nonneg (norm_nonneg _) 4) (M.density_nonneg _ (proc.θ_mem m ω) y))]
    exact (hBC _ (proc.θ_mem m ω)).2
  calc ∫ ω, ∫ y, ‖M.naturalGrad (proc.θ m ω) y‖ ^ 4 * M.density (proc.θ m ω) y ∂M.μ ∂proc.P
      ≤ ∫ ω, (B + C * ‖proc.θ m ω‖ ^ 4) ∂proc.P :=
        integral_mono h_lhs_int h_rhs_int fun ω ↦ (hBC _ (proc.θ_mem m ω)).2
    _ = B + C * ∫ ω, ‖proc.θ m ω‖ ^ 4 ∂proc.P := by
        rw [integral_add (integrable_const B) (hθ4.const_mul C), integral_const, probReal_univ,
          smul_eq_mul, one_mul, integral_const_mul]

private lemma z4_mv_hcross_step {p : ℕ} {𝒴 Ω : Type*} [MeasurableSpace 𝒴] [MeasurableSpace Ω]
    {M : MultivariateParametricModel p 𝒴} (hEx : SatisfiesExistenceMv M)
    (proc : MultivariateResamplingProcess M (Ω := Ω))
    {B C : ℝ}
    (hBC : ∀ θ ∈ M.Θ, Integrable (fun y ↦ ‖M.naturalGrad θ y‖ ^ 4 * M.density θ y) M.μ ∧
      ∫ y, ‖M.naturalGrad θ y‖ ^ 4 * M.density θ y ∂M.μ ≤ B + C * ‖θ‖ ^ 4)
    {m : ℕ} (hm : proc.n ≤ m) :
    Integrable (fun ω ↦ ‖proc.θ m ω‖ ^ 2 * ⟪proc.θ m ω, proc.naturalGradSeq (m + 1) ω⟫) proc.P ∧
      ∫ ω, ‖proc.θ m ω‖ ^ 2 * ⟪proc.θ m ω, proc.naturalGradSeq (m + 1) ω⟫ ∂proc.P = 0 := by
  have hnat_m : Measurable (Function.uncurry M.naturalGrad) :=
    M.measurable_naturalGrad_uncurry proc.measurable_score_uncurry proc.measurable_fisherInfo
  let gc : EuclideanSpace ℝ (Fin p) → 𝒴 → ℝ := fun θ y ↦ ‖θ‖ ^ 2 * ⟪θ, M.naturalGrad θ y⟫
  have hgc_m : Measurable (Function.uncurry gc) :=
    ((continuous_norm.measurable.comp measurable_fst).pow_const 2).mul
      ((continuous_fst.inner continuous_snd).measurable.comp
        (measurable_fst.prodMk hnat_m))
  have hint_gc (θ : EuclideanSpace ℝ (Fin p)) (hθ : θ ∈ M.Θ) :
      Integrable (fun y ↦ gc θ y * M.density θ y) M.μ := by
    have hdom : Integrable (fun y ↦
        ‖θ‖ ^ 3 * (1 + ‖M.naturalGrad θ y‖ ^ 4) * M.density θ y) M.μ := by
      have h1 : Integrable (fun y ↦ M.density θ y) M.μ := by
        by_contra hnot
        have h0 : ∫ y, M.density θ y ∂M.μ = 0 := integral_undef hnot
        linarith [M.integral_density_eq_one θ hθ]
      have heq : (fun y ↦ ‖θ‖ ^ 3 * (1 + ‖M.naturalGrad θ y‖ ^ 4) * M.density θ y) =
          fun y ↦ ‖θ‖ ^ 3 * (M.density θ y + ‖M.naturalGrad θ y‖ ^ 4 * M.density θ y) := by
        ext y; ring
      rw [heq]; exact (h1.add (hBC θ hθ).1).const_mul _
    have haesm : AEStronglyMeasurable (fun y ↦ gc θ y * M.density θ y) M.μ :=
      ((hgc_m.comp (measurable_const.prodMk measurable_id)).mul
        (M.measurable_density θ)).aestronglyMeasurable
    refine hdom.mono' haesm (.of_forall fun y ↦ ?_)
    have hp_nn : 0 ≤ M.density θ y := M.density_nonneg θ hθ y
    have hcs : |⟪θ, M.naturalGrad θ y⟫| ≤ ‖θ‖ * ‖M.naturalGrad θ y‖ :=
      abs_real_inner_le_norm θ (M.naturalGrad θ y)
    have hz_le : ‖M.naturalGrad θ y‖ ≤ 1 + ‖M.naturalGrad θ y‖ ^ 4 := by
      rcases le_total ‖M.naturalGrad θ y‖ 1 with h1 | h1
      · linarith [pow_nonneg (norm_nonneg (M.naturalGrad θ y)) 4]
      · have h2 : ‖M.naturalGrad θ y‖ ≤ ‖M.naturalGrad θ y‖ ^ 4 := by
          calc ‖M.naturalGrad θ y‖ = ‖M.naturalGrad θ y‖ * 1 := by ring
            _ ≤ ‖M.naturalGrad θ y‖ * ‖M.naturalGrad θ y‖ ^ 3 :=
                mul_le_mul_of_nonneg_left (one_le_pow₀ h1) (norm_nonneg _)
            _ = ‖M.naturalGrad θ y‖ ^ 4 := by ring
        linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp_nn]
    dsimp only [gc]
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc ‖θ‖ ^ 2 * |⟪θ, M.naturalGrad θ y⟫| * M.density θ y
        ≤ ‖θ‖ ^ 2 * (‖θ‖ * ‖M.naturalGrad θ y‖) * M.density θ y := by gcongr
      _ = ‖θ‖ ^ 3 * ‖M.naturalGrad θ y‖ * M.density θ y := by ring
      _ ≤ ‖θ‖ ^ 3 * (1 + ‖M.naturalGrad θ y‖ ^ 4) * M.density θ y := by gcongr
  obtain ⟨hint, hce⟩ := proc.condExp_predictive m hm gc hgc_m hint_gc
  refine ⟨hint, ?_⟩
  have hce_int : ∫ ω, ‖proc.θ m ω‖ ^ 2 * ⟪proc.θ m ω, proc.naturalGradSeq (m + 1) ω⟫ ∂proc.P =
      ∫ ω, ∫ y, gc (proc.θ m ω) y * M.density (proc.θ m ω) y ∂M.μ ∂proc.P := by
    rw [← integral_condExp (proc.ℱ.le m)]
    exact integral_congr_ae hce
  rw [hce_int]
  refine integral_eq_zero_of_ae (.of_forall fun ω ↦ ?_)
  dsimp only [Pi.zero_apply]
  have heq : (fun y ↦ gc (proc.θ m ω) y * M.density (proc.θ m ω) y) =
      fun y ↦ ‖proc.θ m ω‖ ^ 2 * (⟪proc.θ m ω, M.naturalGrad (proc.θ m ω) y⟫ *
        M.density (proc.θ m ω) y) := by
    ext y; dsimp only [gc]; ring
  rw [heq, integral_const_mul,
    hEx.integral_inner_naturalGrad_eq_zero (proc.θ_mem m ω) (proc.θ m ω), mul_zero]

private lemma z4_mv_one_step {p : ℕ} {𝒴 Ω : Type*} [MeasurableSpace 𝒴] [MeasurableSpace Ω]
    {M : MultivariateParametricModel p 𝒴} (proc : MultivariateResamplingProcess M (Ω := Ω))
    {B C α_sup : ℝ} (hα_sup : 0 ≤ α_sup) (k : ℕ)
    (hα : proc.α (proc.n + 1 + k) ≤ α_sup)
    (hint_k : Integrable (fun ω ↦ ‖proc.θ (proc.n + k) ω‖ ^ 4) proc.P)
    (hint_z : Integrable (fun ω ↦ ‖proc.naturalGradSeq (proc.n + 1 + k) ω‖ ^ 4) proc.P)
    (hz_le : ∫ ω, ‖proc.naturalGradSeq (proc.n + 1 + k) ω‖ ^ 4 ∂proc.P ≤
      B + C * ∫ ω, ‖proc.θ (proc.n + k) ω‖ ^ 4 ∂proc.P)
    (hint_c : Integrable (fun ω ↦ ‖proc.θ (proc.n + k) ω‖ ^ 2 *
      ⟪proc.θ (proc.n + k) ω, proc.naturalGradSeq (proc.n + 1 + k) ω⟫) proc.P)
    (hc_eq : ∫ ω, ‖proc.θ (proc.n + k) ω‖ ^ 2 *
      ⟪proc.θ (proc.n + k) ω, proc.naturalGradSeq (proc.n + 1 + k) ω⟫ ∂proc.P = 0) :
    Integrable (fun ω ↦ ‖proc.θ (proc.n + (k + 1)) ω‖ ^ 4) proc.P ∧
      ∫ ω, ‖proc.θ (proc.n + (k + 1)) ω‖ ^ 4 ∂proc.P ≤
        (1 + ((6 + 4 * α_sup) + (6 + 4 * α_sup + α_sup ^ 2) * C) *
          proc.α (proc.n + 1 + k) ^ 2) *
          (∫ ω, ‖proc.θ (proc.n + k) ω‖ ^ 4 ∂proc.P) +
          ((6 + 4 * α_sup + α_sup ^ 2) * B) * proc.α (proc.n + 1 + k) ^ 2 := by
  have hgt : proc.n < proc.n + (k + 1) := by omega
  have ha_nn : 0 ≤ proc.α (proc.n + 1 + k) := proc.robbinsMonro.nonneg _ (by omega)
  have hpt (ω : Ω) : ‖proc.θ (proc.n + (k + 1)) ω‖ ^ 4 ≤
      (1 + (6 + 4 * α_sup) * proc.α (proc.n + 1 + k) ^ 2) *
        ‖proc.θ (proc.n + k) ω‖ ^ 4 +
      4 * proc.α (proc.n + 1 + k) *
        (‖proc.θ (proc.n + k) ω‖ ^ 2 *
          ⟪proc.θ (proc.n + k) ω, proc.naturalGradSeq (proc.n + 1 + k) ω⟫) +
      ((6 + 4 * α_sup + α_sup ^ 2) * proc.α (proc.n + 1 + k) ^ 2) *
        ‖proc.naturalGradSeq (proc.n + 1 + k) ω‖ ^ 4 := by
    have hupd := proc.update_eq (proc.n + (k + 1)) hgt ω
    have hidx1 : proc.n + (k + 1) - 1 = proc.n + k := by omega
    have hidx2 : proc.n + (k + 1) = proc.n + 1 + k := by omega
    have hidx3 : proc.n + 1 + k - 1 = proc.n + k := by omega
    rw [hupd, hidx1, hidx2]
    have hbound := norm_add_smul_pow_four_le (proc.θ (proc.n + k) ω)
      (proc.naturalGradSeq (proc.n + 1 + k) ω) ha_nn hα
    rw [MultivariateResamplingProcess.naturalGradSeq_def, hidx3] at hbound ⊢
    linarith
  have hint12 : Integrable (fun ω ↦
      (1 + (6 + 4 * α_sup) * proc.α (proc.n + 1 + k) ^ 2) *
        ‖proc.θ (proc.n + k) ω‖ ^ 4 +
      4 * proc.α (proc.n + 1 + k) *
        (‖proc.θ (proc.n + k) ω‖ ^ 2 *
          ⟪proc.θ (proc.n + k) ω, proc.naturalGradSeq (proc.n + 1 + k) ω⟫)) proc.P :=
    (hint_k.const_mul _).add (hint_c.const_mul _)
  have hdom : Integrable (fun ω ↦
      (1 + (6 + 4 * α_sup) * proc.α (proc.n + 1 + k) ^ 2) *
        ‖proc.θ (proc.n + k) ω‖ ^ 4 +
      4 * proc.α (proc.n + 1 + k) *
        (‖proc.θ (proc.n + k) ω‖ ^ 2 *
          ⟪proc.θ (proc.n + k) ω, proc.naturalGradSeq (proc.n + 1 + k) ω⟫) +
      ((6 + 4 * α_sup + α_sup ^ 2) * proc.α (proc.n + 1 + k) ^ 2) *
        ‖proc.naturalGradSeq (proc.n + 1 + k) ω‖ ^ 4) proc.P :=
    hint12.add (hint_z.const_mul _)
  have haesm : AEStronglyMeasurable (fun ω ↦ ‖proc.θ (proc.n + (k + 1)) ω‖ ^ 4) proc.P :=
    ((continuous_norm.measurable.comp
      ((proc.stronglyMeasurable_θ (proc.n + (k + 1))).mono
        (proc.ℱ.le (proc.n + (k + 1)))).measurable).pow_const 4).aestronglyMeasurable
  have hint_k1 : Integrable (fun ω ↦ ‖proc.θ (proc.n + (k + 1)) ω‖ ^ 4) proc.P :=
    hdom.mono' haesm (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4)]; exact hpt ω)
  refine ⟨hint_k1, ?_⟩
  have hlin : ∫ ω,
      ((1 + (6 + 4 * α_sup) * proc.α (proc.n + 1 + k) ^ 2) *
        ‖proc.θ (proc.n + k) ω‖ ^ 4 +
      4 * proc.α (proc.n + 1 + k) *
        (‖proc.θ (proc.n + k) ω‖ ^ 2 *
          ⟪proc.θ (proc.n + k) ω, proc.naturalGradSeq (proc.n + 1 + k) ω⟫) +
      ((6 + 4 * α_sup + α_sup ^ 2) * proc.α (proc.n + 1 + k) ^ 2) *
        ‖proc.naturalGradSeq (proc.n + 1 + k) ω‖ ^ 4) ∂proc.P =
      (1 + (6 + 4 * α_sup) * proc.α (proc.n + 1 + k) ^ 2) *
        (∫ ω, ‖proc.θ (proc.n + k) ω‖ ^ 4 ∂proc.P) +
      4 * proc.α (proc.n + 1 + k) *
        (∫ ω, ‖proc.θ (proc.n + k) ω‖ ^ 2 *
          ⟪proc.θ (proc.n + k) ω, proc.naturalGradSeq (proc.n + 1 + k) ω⟫ ∂proc.P) +
      ((6 + 4 * α_sup + α_sup ^ 2) * proc.α (proc.n + 1 + k) ^ 2) *
        (∫ ω, ‖proc.naturalGradSeq (proc.n + 1 + k) ω‖ ^ 4 ∂proc.P) := by
    rw [integral_add hint12 (hint_z.const_mul _),
      integral_add (hint_k.const_mul _) (hint_c.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul]
  calc ∫ ω, ‖proc.θ (proc.n + (k + 1)) ω‖ ^ 4 ∂proc.P
      ≤ _ := integral_mono hint_k1 hdom hpt
    _ = _ := hlin
    _ ≤ (1 + ((6 + 4 * α_sup) + (6 + 4 * α_sup + α_sup ^ 2) * C) *
          proc.α (proc.n + 1 + k) ^ 2) *
          (∫ ω, ‖proc.θ (proc.n + k) ω‖ ^ 4 ∂proc.P) +
          ((6 + 4 * α_sup + α_sup ^ 2) * B) * proc.α (proc.n + 1 + k) ^ 2 := by
        rw [hc_eq, mul_zero, add_zero]
        have hmul : ((6 + 4 * α_sup + α_sup ^ 2) * proc.α (proc.n + 1 + k) ^ 2) *
            (∫ ω, ‖proc.naturalGradSeq (proc.n + 1 + k) ω‖ ^ 4 ∂proc.P) ≤
            ((6 + 4 * α_sup + α_sup ^ 2) * proc.α (proc.n + 1 + k) ^ 2) *
              (B + C * ∫ ω, ‖proc.θ (proc.n + k) ω‖ ^ 4 ∂proc.P) :=
          mul_le_mul_of_nonneg_left hz_le (by positivity)
        nlinarith

private lemma z4_mv_combined_step {p : ℕ} {𝒴 Ω : Type*} [MeasurableSpace 𝒴]
    [MeasurableSpace Ω] {M : MultivariateParametricModel p 𝒴}
    (hEx : SatisfiesExistenceMv M)
    (proc : MultivariateResamplingProcess M (Ω := Ω))
    {B C α_sup : ℝ} (hα_sup_nn : 0 ≤ α_sup)
    (hBC : ∀ θ ∈ M.Θ, Integrable (fun y ↦ ‖M.naturalGrad θ y‖ ^ 4 * M.density θ y) M.μ ∧
      ∫ y, ‖M.naturalGrad θ y‖ ^ 4 * M.density θ y ∂M.μ ≤ B + C * ‖θ‖ ^ 4)
    (k : ℕ) (hα : proc.α (proc.n + 1 + k) ≤ α_sup)
    (hint_k : Integrable (fun ω ↦ ‖proc.θ (proc.n + k) ω‖ ^ 4) proc.P) :
    Integrable (fun ω ↦ ‖proc.θ (proc.n + (k + 1)) ω‖ ^ 4) proc.P ∧
      ∫ ω, ‖proc.θ (proc.n + (k + 1)) ω‖ ^ 4 ∂proc.P ≤
        (1 + ((6 + 4 * α_sup) + (6 + 4 * α_sup + α_sup ^ 2) * C) *
          proc.α (proc.n + 1 + k) ^ 2) *
          (∫ ω, ‖proc.θ (proc.n + k) ω‖ ^ 4 ∂proc.P) +
          ((6 + 4 * α_sup + α_sup ^ 2) * B) * proc.α (proc.n + 1 + k) ^ 2 := by
  obtain ⟨hint_z, hint_z_le⟩ := z4_mv_hz4_step proc hBC (m := proc.n + k) (by omega) hint_k
  obtain ⟨hint_c, hint_c_eq⟩ := z4_mv_hcross_step hEx proc hBC (m := proc.n + k) (by omega)
  have hidx : proc.n + k + 1 = proc.n + 1 + k := by omega
  rw [hidx] at hint_z hint_z_le hint_c hint_c_eq
  exact z4_mv_one_step proc hα_sup_nn k hα hint_k hint_z hint_z_le hint_c hint_c_eq

/-- Explicit Gronwall multiplier `D₃(C, α_sup, S) = exp(c₁ · S)` for Proposition F.1. -/
noncomputable def z4MvBoundD3 (C α_sup S : ℝ) : ℝ :=
  Real.exp (((6 + 4 * α_sup) + (6 + 4 * α_sup + α_sup ^ 2) * C) * S)

/-- Explicit Gronwall additive constant `D₄(B, C, α_sup, S) = exp(c₁ · S) · (c₂ · S)` for
Proposition F.1. -/
noncomputable def z4MvBoundD4 (B C α_sup S : ℝ) : ℝ :=
  z4MvBoundD3 C α_sup S * (((6 + 4 * α_sup + α_sup ^ 2) * B) * S)

lemma z4MvBoundD3_nonneg (C α_sup S : ℝ) : 0 ≤ z4MvBoundD3 C α_sup S :=
  Real.exp_nonneg _

lemma z4MvBoundD4_nonneg {B α_sup S : ℝ} (hB : 0 ≤ B) (hα : 0 ≤ α_sup) (hS : 0 ≤ S) (C : ℝ) :
    0 ≤ z4MvBoundD4 B C α_sup S :=
  mul_nonneg (z4MvBoundD3_nonneg C α_sup S) (by positivity)

lemma z4MvBoundD3_mono_S {C α_sup S₁ S₂ : ℝ} (hC : 0 ≤ C) (hα : 0 ≤ α_sup) (hS : S₁ ≤ S₂) :
    z4MvBoundD3 C α_sup S₁ ≤ z4MvBoundD3 C α_sup S₂ :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hS (by positivity))

lemma z4MvBoundD4_mono_S {B C α_sup S₁ S₂ : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hα : 0 ≤ α_sup)
    (hS₁ : 0 ≤ S₁) (hS : S₁ ≤ S₂) :
    z4MvBoundD4 B C α_sup S₁ ≤ z4MvBoundD4 B C α_sup S₂ :=
  mul_le_mul (z4MvBoundD3_mono_S hC hα hS) (mul_le_mul_of_nonneg_left hS (by positivity))
    (mul_nonneg (by positivity) hS₁) (z4MvBoundD3_nonneg C α_sup S₂)

lemma z4MvBoundD3_eq (C α_sup S : ℝ) :
    z4MvBoundD3 C α_sup S =
      Real.exp (((6 + 4 * α_sup) + (6 + 4 * α_sup + α_sup ^ 2) * C) * S) := rfl

lemma z4MvBoundD4_eq (B C α_sup S : ℝ) :
    z4MvBoundD4 B C α_sup S =
      z4MvBoundD3 C α_sup S * (((6 + 4 * α_sup + α_sup ^ 2) * B) * S) := rfl

private lemma z4_mv_linear_recurrence_explicit {u a : ℕ → ℝ} {B C α_sup : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hα : 0 ≤ α_sup)
    (hu_nn : ∀ k, 0 ≤ u k) (ha_nn : ∀ k, 0 ≤ a k) (ha_sum : Summable a)
    (hrec : ∀ k, u (k + 1) ≤
      (1 + ((6 + 4 * α_sup) + (6 + 4 * α_sup + α_sup ^ 2) * C) * a k) * u k +
        ((6 + 4 * α_sup + α_sup ^ 2) * B) * a k) :
    ∀ k, u k ≤ z4MvBoundD3 C α_sup (∑' j, a j) * u 0 + z4MvBoundD4 B C α_sup (∑' j, a j) := by
  let c₁ := (6 + 4 * α_sup) + (6 + 4 * α_sup + α_sup ^ 2) * C
  let c₂ := (6 + 4 * α_sup + α_sup ^ 2) * B
  let S : ℝ := ∑' j, a j
  have hS_nn : 0 ≤ S := tsum_nonneg ha_nn
  have hgron := linear_recurrence_bdd_of_summable (hu_nn 0)
    (fun k ↦ mul_nonneg (by positivity) (ha_nn k)) (fun k ↦ mul_nonneg (by positivity) (ha_nn k))
    (ha_sum.mul_left c₁) (ha_sum.mul_left c₂) hrec
  intro k
  have hk := hgron k
  have hc1S : ∑' j, c₁ * a j = c₁ * S := tsum_mul_left
  have hc2S : ∑' j, c₂ * a j = c₂ * S := tsum_mul_left
  rw [hc1S, hc2S, ← z4MvBoundD3_eq, mul_add, ← z4MvBoundD4_eq] at hk
  exact hk

lemma z4_mv_fourth_moment_bdd_of_step_le {p : ℕ} {𝒴 Ω : Type*} [MeasurableSpace 𝒴]
    [MeasurableSpace Ω] {M : MultivariateParametricModel p 𝒴}
    (hEx : SatisfiesExistenceMv M)
    (proc : MultivariateResamplingProcess M (Ω := Ω))
    {B C α_sup : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hα_sup_nn : 0 ≤ α_sup)
    (hBC : ∀ θ ∈ M.Θ, Integrable (fun y ↦ ‖M.naturalGrad θ y‖ ^ 4 * M.density θ y) M.μ ∧
      ∫ y, ‖M.naturalGrad θ y‖ ^ 4 * M.density θ y ∂M.μ ≤ B + C * ‖θ‖ ^ 4)
    (hα_le : ∀ k, proc.α (proc.n + 1 + k) ≤ α_sup) :
    (∀ k : ℕ, Integrable (fun ω ↦ ‖proc.θ (proc.n + k) ω‖ ^ 4) proc.P ∧
      ∫ ω, ‖proc.θ (proc.n + k) ω‖ ^ 4 ∂proc.P ≤
        z4MvBoundD3 C α_sup (tailStepSqSum proc.α proc.n) * ‖proc.θ_init‖ ^ 4 +
          z4MvBoundD4 B C α_sup (tailStepSqSum proc.α proc.n)) ∧
    (∀ k : ℕ, Integrable (fun ω ↦ ‖proc.naturalGradSeq (proc.n + 1 + k) ω‖ ^ 4) proc.P ∧
      ∫ ω, ‖proc.naturalGradSeq (proc.n + 1 + k) ω‖ ^ 4 ∂proc.P ≤
        B + C * (z4MvBoundD3 C α_sup (tailStepSqSum proc.α proc.n) * ‖proc.θ_init‖ ^ 4 +
          z4MvBoundD4 B C α_sup (tailStepSqSum proc.α proc.n))) := by
  have h0_eq : (fun ω ↦ ‖proc.θ (proc.n + 0) ω‖ ^ 4) = fun _ ↦ ‖proc.θ_init‖ ^ 4 := by
    ext ω; rw [Nat.add_zero, proc.θ_eq_init proc.n le_rfl ω]
  have hint_all : ∀ k : ℕ, Integrable (fun ω ↦ ‖proc.θ (proc.n + k) ω‖ ^ 4) proc.P := by
    intro k; induction k with
    | zero => rw [h0_eq]; exact integrable_const _
    | succ k ih => exact (z4_mv_combined_step hEx proc hα_sup_nn hBC k (hα_le k) ih).1
  have hθ_bd := z4_mv_linear_recurrence_explicit hB hC hα_sup_nn
    (u := fun k ↦ ∫ ω, ‖proc.θ (proc.n + k) ω‖ ^ 4 ∂proc.P)
    (a := fun k ↦ proc.α (proc.n + 1 + k) ^ 2)
    (fun k ↦ integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 4)
    (fun k ↦ sq_nonneg _) proc.robbinsMonro.summable_sq
    (fun k ↦ (z4_mv_combined_step hEx proc hα_sup_nn hBC k (hα_le k) (hint_all k)).2)
  have hu0 : ∫ ω, ‖proc.θ (proc.n + 0) ω‖ ^ 4 ∂proc.P = ‖proc.θ_init‖ ^ 4 := by
    rw [h0_eq, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hθ_k (k : ℕ) : ∫ ω, ‖proc.θ (proc.n + k) ω‖ ^ 4 ∂proc.P ≤
      z4MvBoundD3 C α_sup (tailStepSqSum proc.α proc.n) * ‖proc.θ_init‖ ^ 4 +
        z4MvBoundD4 B C α_sup (tailStepSqSum proc.α proc.n) := by
    have hk := hθ_bd k
    rw [hu0] at hk
    exact hk
  refine ⟨fun k ↦ ⟨hint_all k, hθ_k k⟩, fun k ↦ ?_⟩
  obtain ⟨hint_z, hint_z_le⟩ := z4_mv_hz4_step proc hBC (m := proc.n + k) (by omega) (hint_all k)
  have hidx : proc.n + k + 1 = proc.n + 1 + k := by omega
  rw [hidx] at hint_z hint_z_le
  exact ⟨hint_z, hint_z_le.trans (add_le_add_right (mul_le_mul_of_nonneg_left (hθ_k k) hC) B)⟩

/-- **Proposition F.1 (`\ref{prop:Z4_mv}`)**: if `E_θ[‖Z(θ, Y)‖^4] ≤ B + C ‖θ‖^4` for all `θ ∈ Θ`
and `∑_{N > n} α_N^2 < ∞`, then `sup_{N > n} E[‖θ_N‖^4] < ∞` and `sup_{N > n} E[‖Z_N‖^4] < ∞`. -/
theorem prop_Z4_mv_fourth_moment_bdd {p : ℕ} {𝒴 Ω : Type*} [MeasurableSpace 𝒴]
    [MeasurableSpace Ω] {M : MultivariateParametricModel p 𝒴}
    (hEx : SatisfiesExistenceMv M) (hZ4 : SatisfiesFourthMomentPolyBoundMv M)
    (proc : MultivariateResamplingProcess M (Ω := Ω)) :
    ∃ B C D₃ D₄ : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ D₃ ∧ 0 ≤ D₄ ∧
      (∀ θ ∈ M.Θ, Integrable (fun y ↦ ‖M.naturalGrad θ y‖ ^ 4 * M.density θ y) M.μ ∧
        ∫ y, ‖M.naturalGrad θ y‖ ^ 4 * M.density θ y ∂M.μ ≤ B + C * ‖θ‖ ^ 4) ∧
      (∀ k : ℕ, Integrable (fun ω ↦ ‖proc.θ (proc.n + k) ω‖ ^ 4) proc.P ∧
        ∫ ω, ‖proc.θ (proc.n + k) ω‖ ^ 4 ∂proc.P ≤ D₃ * ‖proc.θ_init‖ ^ 4 + D₄) ∧
      (∀ k : ℕ, Integrable (fun ω ↦ ‖proc.naturalGradSeq (proc.n + 1 + k) ω‖ ^ 4) proc.P ∧
        ∫ ω, ‖proc.naturalGradSeq (proc.n + 1 + k) ω‖ ^ 4 ∂proc.P ≤
          B + C * (D₃ * ‖proc.θ_init‖ ^ 4 + D₄)) := by
  obtain ⟨B, C, hB, hC, hBC⟩ := hZ4
  let α_sup := Real.sqrt (tailStepSqSum proc.α proc.n)
  have hmain := z4_mv_fourth_moment_bdd_of_step_le hEx proc hB hC
    (Real.sqrt_nonneg _) hBC fun k ↦ by
      calc proc.α (proc.n + 1 + k) ≤ Real.sqrt (proc.α (proc.n + 1 + k) ^ 2) :=
            Real.le_sqrt_of_sq_le le_rfl
        _ ≤ α_sup :=
            Real.sqrt_le_sqrt (proc.robbinsMonro.summable_sq.le_tsum k fun _ _ ↦ sq_nonneg _)
  exact ⟨B, C, z4MvBoundD3 C α_sup (tailStepSqSum proc.α proc.n),
    z4MvBoundD4 B C α_sup (tailStepSqSum proc.α proc.n), hB, hC,
    z4MvBoundD3_nonneg _ _ _,
    z4MvBoundD4_nonneg hB (Real.sqrt_nonneg _) (tsum_nonneg fun _ ↦ sq_nonneg _) C,
    hBC, hmain.1, hmain.2⟩

/-- **Proposition F.1 (`\ref{prop:Z4_mv}`, uniform integrability conclusion)**: under the polynomial
fourth-moment norm bound `E_θ[‖Z(θ, Y)‖^4] ≤ B + C ‖θ‖^4`, Assumption F.2 (`SatisfiesUIMv`)
holds for every `t ∈ EuclideanSpace ℝ (Fin p)`. -/
theorem prop_Z4_mv_satisfiesUI {p : ℕ} {𝒴 Ω : Type*} [MeasurableSpace 𝒴]
    [MeasurableSpace Ω] {M : MultivariateParametricModel p 𝒴}
    (hEx : SatisfiesExistenceMv M) (hZ4 : SatisfiesFourthMomentPolyBoundMv M)
    (proc : MultivariateResamplingProcess M (Ω := Ω)) :
    SatisfiesUIMv proc := by
  intro t
  obtain ⟨B, C, D₃, D₄, _, _, _, _, _, _, hz4⟩ := prop_Z4_mv_fourth_moment_bdd hEx hZ4 proc
  let K : ℝ := ‖t‖ ^ 4 * (B + C * (D₃ * ‖proc.θ_init‖ ^ 4 + D₄))
  have hmeas (k : ℕ) :
      AEStronglyMeasurable (fun ω ↦ ⟪t, proc.naturalGradSeq (proc.n + 1 + k) ω⟫) proc.P := by
    have h1 := (proc.integrable_and_condExp_inner_naturalGrad_eq_zero hEx
      (m := proc.n + k) (by omega) t).1.aestronglyMeasurable
    have hidx : proc.n + k + 1 = proc.n + 1 + k := by omega
    simpa only [hidx] using h1
  have hpt (k : ℕ) (ω : Ω) : ⟪t, proc.naturalGradSeq (proc.n + 1 + k) ω⟫ ^ 4 ≤
      ‖t‖ ^ 4 * ‖proc.naturalGradSeq (proc.n + 1 + k) ω‖ ^ 4 := by
    have h1 : |⟪t, proc.naturalGradSeq (proc.n + 1 + k) ω⟫| ≤
        ‖t‖ * ‖proc.naturalGradSeq (proc.n + 1 + k) ω‖ := abs_real_inner_le_norm _ _
    calc ⟪t, proc.naturalGradSeq (proc.n + 1 + k) ω⟫ ^ 4
        = |⟪t, proc.naturalGradSeq (proc.n + 1 + k) ω⟫| ^ 4 := by
            rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
      _ ≤ (‖t‖ * ‖proc.naturalGradSeq (proc.n + 1 + k) ω‖) ^ 4 :=
            pow_le_pow_left₀ (abs_nonneg _) h1 4
      _ = ‖t‖ ^ 4 * ‖proc.naturalGradSeq (proc.n + 1 + k) ω‖ ^ 4 := by ring
  have hint4 (k : ℕ) :
      Integrable (fun ω ↦ ⟪t, proc.naturalGradSeq (proc.n + 1 + k) ω⟫ ^ 4) proc.P :=
    ((hz4 k).1.const_mul (‖t‖ ^ 4)).mono' ((hmeas k).pow 4) (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; exact hpt k ω)
  refine isUnifIntegrable_sq_of_pow_four_bdd (C := K) hmeas hint4 fun k ↦ ?_
  calc ∫ ω, ⟪t, proc.naturalGradSeq (proc.n + 1 + k) ω⟫ ^ 4 ∂proc.P
      ≤ ∫ ω, ‖t‖ ^ 4 * ‖proc.naturalGradSeq (proc.n + 1 + k) ω‖ ^ 4 ∂proc.P :=
        integral_mono (hint4 k) ((hz4 k).1.const_mul _) (hpt k)
    _ = ‖t‖ ^ 4 * ∫ ω, ‖proc.naturalGradSeq (proc.n + 1 + k) ω‖ ^ 4 ∂proc.P :=
        integral_const_mul _ _
    _ ≤ K := mul_le_mul_of_nonneg_left (hz4 k).2 (by positivity)

end MultivariatePropositionZ4

end Papers.arxiv_2410_17692
