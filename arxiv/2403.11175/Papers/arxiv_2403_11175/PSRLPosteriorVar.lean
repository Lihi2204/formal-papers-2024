module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingru Li, Zhi-Quan Luo, "Prior-dependent
   analysis of posterior sampling reinforcement learning with function approximation",
   arXiv:2403.11175 (v1), https://arxiv.org/abs/2403.11175v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_11175.MDP
public import Papers.arxiv_2403_11175.PosteriorVariance
public import Papers.arxiv_2403_11175.AnalysisTools
public import Papers.arxiv_2403_11175.CondIndep
public import Papers.arxiv_2403_11175.PSRLProcess
public import Papers.arxiv_2403_11175.PSRLCondIndep
public import Papers.arxiv_2403_11175.PSRLValueDecomp

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-!
# PSRL Centered Decomposition, Response Moments, and Posterior Variance Reduction

Formalization in Lean with standard axioms of the value-correlated feature measurability and
$L^2$-integrability bounds, centered posterior-deviation corollary,
value-targeted response conditional moments, and PSRL posterior variance reduction from Yingru
Li and Zhi-Quan Luo,
*"Prior-dependent analysis of posterior sampling reinforcement learning with function
approximation"* (`arXiv:2403.11175v1`).

## Main declarations

- `Papers.arxiv_2403_11175.measurable_valueCorFeatHist`,
  `Papers.arxiv_2403_11175.norm_valueCorFeatHist_le`,
  `Papers.arxiv_2403_11175.memLp_valueCorFeatHist`,
  `Papers.arxiv_2403_11175.cor_linear_decompose`: value-correlated feature properties and
  centered posterior-deviation corollary.
- `Papers.arxiv_2403_11175.condExp_responseHist_eq`,
  `Papers.arxiv_2403_11175.condVar_responseHist_eq_stageVar`,
  `Papers.arxiv_2403_11175.stageVar_ae_nonneg_le`,
  `Papers.arxiv_2403_11175.psrl_posterior_variance_reduction`,
  `Papers.arxiv_2403_11175.psrl_posterior_variance_reduction_clipped_sq`,
  `Papers.arxiv_2403_11175.psrl_posterior_variance_reduction_clipped`,
  `Papers.arxiv_2403_11175.psrl_posterior_variance_reduction_inv`: PSRL posterior variance
  reduction inequalities in covariance, clipped rank-one update, and precision inverse forms.

## Source correspondence

- `sections/analysis_perspective.tex`: , .
- `sections/regret_decompose.tex`: .
- `appendix/prelim_proofs.tex`: proof of .

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_11175

open Filter MeasureTheory ProbabilityTheory Matrix Set WithLp
open scoped BigOperators ENNReal NNReal RealInnerProductSpace MatrixOrder

section Helpers

private lemma measurable_prodMk_m {Ω α β : Type*} {m : MeasurableSpace Ω} [MeasurableSpace α]
    [MeasurableSpace β] {f : Ω → α} {g : Ω → β} (hf : Measurable[m] f) (hg : Measurable[m] g) :
    Measurable[m] (fun ω ↦ (f ω, g ω)) := by
  let : MeasurableSpace Ω := m; exact hf.prodMk hg

private lemma measurable_comp_m {Ω α β : Type*} {m : MeasurableSpace Ω} [MeasurableSpace α]
    [MeasurableSpace β] {f : Ω → α} {g : α → β} (hg : Measurable g) (hf : Measurable[m] f) :
    Measurable[m] (fun ω ↦ g (f ω)) := by
  let : MeasurableSpace Ω := m; exact hg.comp hf

private lemma measurable_inner_m {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ}
    {f g : Ω → EuclideanSpace ℝ (Fin d)} (hf : Measurable[m] f) (hg : Measurable[m] g) :
    Measurable[m] (fun ω ↦ ⟪f ω, g ω⟫) := by
  let : MeasurableSpace Ω := m
  exact (continuous_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d))).measurable.comp (hf.prodMk hg)

private lemma measurable_evalVal_prod_m {Ω S 𝒱 : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace S] [MeasurableSpace 𝒱] {evalVal : 𝒱 → S → ℝ}
    (heval : Measurable (fun q : 𝒱 × S ↦ evalVal q.1 q.2))
    {V : Ω → 𝒱} (hV : Measurable[m] V) :
    Measurable[m.prod inferInstance] (Function.uncurry (fun ω y ↦ evalVal (V ω) y)) := by
  let : MeasurableSpace Ω := m
  exact heval.comp ((hV.comp measurable_fst).prodMk measurable_snd)

private lemma comap_of_measurable_m {Ω α : Type*} {m : MeasurableSpace Ω} [MeasurableSpace α]
    {f : Ω → α} (hf : Measurable[m] f) : MeasurableSpace.comap f inferInstance ≤ m := by
  let : MeasurableSpace Ω := m; exact hf.comap_le

private lemma measurable_of_comap_le_m {Ω α : Type*} {m : MeasurableSpace Ω} [MeasurableSpace α]
    {f : Ω → α} (hf : MeasurableSpace.comap f inferInstance ≤ m) : Measurable[m] f := by
  let : MeasurableSpace Ω := m; exact Measurable.of_comap_le hf

private lemma comap_comp_le' {Ω α β : Type*} [mα : MeasurableSpace α] [mβ : MeasurableSpace β]
    (f : Ω → α) {g : α → β} (hg : Measurable g) :
    MeasurableSpace.comap (fun ω ↦ g (f ω)) mβ ≤ MeasurableSpace.comap f mα :=
  (MeasurableSpace.comap_comp (g := f) (f := g)).symm ▸ MeasurableSpace.comap_mono hg.comap_le

private lemma condIndep_congr_left' {Ω : Type*} {mW₁ mW₂ mZ mB : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (heq : mW₁ = mW₂) (hm₁ : mW₁ ≤ m₀) (hm₂ : mW₂ ≤ m₀) (h : CondIndep mW₁ mZ mB hm₁ μ) :
    CondIndep mW₂ mZ mB hm₂ μ := by
  subst heq; exact h

private lemma vecMulVec_clippedStageStd_inv {S A Ω Pol 𝒱 : Type*} [MeasurableSpace S]
    [MeasurableSpace A] [MeasurableSpace Ω] [MeasurableSpace Pol] [MeasurableSpace 𝒱]
    {L H d : ℕ} (P : Measure Ω) (θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d))
    (evalVal : 𝒱 → S → ℝ) (Vhat : Fin L → Fin (H + 2) → Ω → 𝒱)
    (π : Fin L → Ω → Pol) (s : Fin L → Fin (H + 1) → Ω → S) (a : Fin L → Fin H → Ω → A)
    {σMin : ℝ} (hσMin : 0 < σMin) (ℓ : Fin L) (h : Fin H) (x : Fin d → ℝ) (ω : Ω) :
    let s₂ := clippedStageStdSq P θStar evalVal Vhat π s a σMin ℓ h ω
    let s₁ := clippedStageStd P θStar evalVal Vhat π s a σMin ℓ h ω
    0 < s₂ ∧ Matrix.vecMulVec (s₁⁻¹ • x) (s₁⁻¹ • x) = s₂⁻¹ • Matrix.vecMulVec x x := by
  intro s₂ s₁
  have hs₂_pos : 0 < s₂ := lt_of_lt_of_le (sq_pos_of_pos hσMin) (le_max_right _ _)
  have hs₁_sq : s₁ ^ 2 = s₂ := Real.sq_sqrt hs₂_pos.le
  have hinv_sq : s₁⁻¹ * s₁⁻¹ = s₂⁻¹ := by rw [← mul_inv, ← sq, hs₁_sq]
  refine ⟨hs₂_pos, ?_⟩
  ext i j
  simp only [Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
  calc (s₁⁻¹ * x i) * (s₁⁻¹ * x j) = (s₁⁻¹ * s₁⁻¹) * (x i * x j) := by ring
    _ = s₂⁻¹ * (x i * x j) := by rw [hinv_sq]

end Helpers

/-! ### Value-Correlated Features, Response Moments, and Posterior Variance Reduction -/

section ValueTargetedVarianceReduction

variable {S A Ω 𝒰 Pol 𝒱 : Type*} [MeasurableSpace S] [MeasurableSpace A]
  [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace 𝒰]
  [MeasurableSpace Pol] [MeasurableSpace 𝒱] {L H d : ℕ} {ν : Measure S}
  {φ : Fin H → S → A → S → EuclideanSpace ℝ (Fin d)}
  {M_lin : (Fin H → EuclideanSpace ℝ (Fin d)) → FiniteHorizonMDP S A H}
  {evalPol : Pol → DetPolicy S A H} {evalVal : 𝒱 → S → ℝ} {P : Measure Ω}
  [IsProbabilityMeasure P] {θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d)} {U : Fin L → Ω → 𝒰}
  {θHat : Fin L → Fin H → Ω → EuclideanSpace ℝ (Fin d)} {π : Fin L → Ω → Pol}
  {Vhat : Fin L → Fin (H + 2) → Ω → 𝒱} {s : Fin L → Fin (H + 1) → Ω → S}
  {a : Fin L → Fin H → Ω → A}

/-- Value-correlated feature `valueCorFeatHist ν φ evalVal Vhat s a ℓ h` is measurable with
respect to `stageHist s a π Vhat ℓ h.castSucc`. -/
lemma measurable_valueCorFeatHist
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    [SFinite ν] (ℓ : Fin L) (h : Fin H) :
    Measurable[stageHist s a π Vhat ℓ h.castSucc]
      (valueCorFeatHist ν φ evalVal Vhat s a ℓ h) := by
  have hs := measurable_s_stageHist s a π Vhat ℓ (j := h.castSucc) le_rfl
  have ha := measurable_a_stageHist_castSucc s a π Vhat ℓ h
  have hVhat := measurable_Vhat_stageHist s a π Vhat ℓ (j := h.castSucc) (h := h.castSucc) le_rfl
  have hV := measurable_evalVal_prod_m hPSRL.measurable_evalVal hVhat
  exact @measurable_valueCorFeat_param S A Ω _ _ (stageHist s a π Vhat ℓ h.castSucc) H d ν _
    φ hPSRL.measurable_φ h _ hs _ ha _ hV

/-- Under `AsmpFeature ν φ`, `‖valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω‖ ≤ H` pointwise. -/
lemma norm_valueCorFeatHist_le
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (hfeat : AsmpFeature ν φ) (ℓ : Fin L) (h : Fin H) (ω : Ω) :
    ‖valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω‖ ≤ (H : ℝ) := by
  rw [valueCorFeatHist_def]
  have hV_eq : evalVal (Vhat ℓ h.castSucc.succ ω) =
      valFun (M_lin (fun k ↦ θHat ℓ k ω)) (evalPol (π ℓ ω)) h.castSucc.succ.1 :=
    funext fun y ↦ hPSRL.evalVal_Vhat_eq ℓ h.castSucc.succ ω y
  rw [hV_eq]
  exact norm_valueCorFeat_le_of_mem_Icc ν φ hfeat h (s ℓ h.castSucc ω) (a ℓ h ω)
    (Nat.cast_nonneg H) (measurable_valFun _ _ _) fun y ↦ valFun_mem_Icc _ _ _ y

/-- Under `AsmpFeature ν φ`, `valueCorFeatHist ν φ evalVal Vhat s a ℓ h` is in $L^2(P)$. -/
lemma memLp_valueCorFeatHist
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    [SFinite ν] (hfeat : AsmpFeature ν φ) (ℓ : Fin L) (h : Fin H) :
    MemLp (valueCorFeatHist ν φ evalVal Vhat s a ℓ h) 2 P :=
  MemLp.of_bound
    ((measurable_valueCorFeatHist hPSRL ℓ h).mono (hPSRL.stageHist_le ℓ h.castSucc)
      le_rfl).aestronglyMeasurable
    (H : ℝ) (Eventually.of_forall (norm_valueCorFeatHist_le hPSRL hfeat ℓ h))

/-- Inner product `⟪θStar h ω, valueCorFeatHist ... ℓ h ω⟫` lies in `[0, H]`. -/
lemma inner_θStar_valueCorFeatHist_mem_Icc
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (ℓ : Fin L) (h : Fin H) (ω : Ω) :
    ⟪θStar h ω, valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω⟫ ∈ Set.Icc (0 : ℝ) (H : ℝ) := by
  have hV_eq : evalVal (Vhat ℓ h.castSucc.succ ω) =
      valFun (M_lin (fun k ↦ θHat ℓ k ω)) (evalPol (π ℓ ω)) h.castSucc.succ.1 :=
    funext fun y ↦ hPSRL.evalVal_Vhat_eq ℓ h.castSucc.succ ω y
  have hV_meas : Measurable (evalVal (Vhat ℓ h.castSucc.succ ω)) := by
    rw [hV_eq]; exact measurable_valFun _ _ _
  have hV_bdd : ∃ C : ℝ, ∀ y, |evalVal (Vhat ℓ h.castSucc.succ ω) y| ≤ C := by
    refine ⟨(H : ℝ), fun y ↦ ?_⟩
    rw [hV_eq]
    have hy := valFun_mem_Icc (M_lin (fun k ↦ θHat ℓ k ω)) (evalPol (π ℓ ω)) h.castSucc.succ.1 y
    rw [abs_of_nonneg hy.1]
    exact hy.2
  have heq : ⟪θStar h ω, valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω⟫ =
      kernelOp (M_lin (fun k ↦ θStar k ω)) (evalVal (Vhat ℓ h.castSucc.succ ω))
        h (s ℓ h.castSucc ω) (a ℓ h ω) := by
    rw [valueCorFeatHist_def, kernelOp_apply]
    exact (hPSRL.isLinearMixtureKernel_θStar ω h (s ℓ h.castSucc ω) (a ℓ h ω)
      _ hV_meas hV_bdd).symm
  rw [heq]
  exact kernelOp_mem_Icc _ h (s ℓ h.castSucc ω) (a ℓ h ω) fun y ↦ by
    rw [hV_eq]; exact valFun_mem_Icc _ _ _ y

/-- Square-integrability of `⟪θStar h, valueCorFeatHist ... ℓ h⟫` without `AsmpFeature`. -/
lemma memLp_inner_θStar_valueCorFeatHist
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    [SFinite ν] (ℓ : Fin L) (h : Fin H) :
    MemLp (fun ω ↦ ⟪θStar h ω, valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω⟫) 2 P := by
  have hX_meas : Measurable (valueCorFeatHist ν φ evalVal Vhat s a ℓ h) :=
    (measurable_valueCorFeatHist hPSRL ℓ h).mono (hPSRL.stageHist_le ℓ h.castSucc) le_rfl
  have hmeas : Measurable (fun ω ↦ ⟪θStar h ω, valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω⟫) :=
    measurable_inner_m (hPSRL.measurable_θStar h) hX_meas
  refine MemLp.of_bound hmeas.aestronglyMeasurable (H : ℝ) (Eventually.of_forall fun ω ↦ ?_)
  have hmem := inner_θStar_valueCorFeatHist_mem_Icc hPSRL ℓ h ω
  rw [Real.norm_eq_abs, abs_of_nonneg hmem.1]
  exact hmem.2

/-- Stage-`h.succ` measurability of `responseHist evalVal Vhat s ℓ h`. -/
lemma measurable_responseHist
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (ℓ : Fin L) (h : Fin H) :
    Measurable[stageHist s a π Vhat ℓ h.succ] (responseHist evalVal Vhat s ℓ h) := by
  have hVhat := measurable_Vhat_stageHist s a π Vhat ℓ (j := h.castSucc) (h := h.succ)
    (Fin.castSucc_le_succ h)
  have hs := measurable_s_stageHist s a π Vhat ℓ (j := h.succ) (h := h.succ) le_rfl
  exact measurable_comp_m (g := fun q : 𝒱 × S ↦ evalVal q.1 q.2)
    hPSRL.measurable_evalVal (measurable_prodMk_m hVhat hs)

/-- Range `[0, H]` for `responseHist evalVal Vhat s ℓ h`. -/
lemma responseHist_mem_Icc
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (ℓ : Fin L) (h : Fin H) (ω : Ω) :
    responseHist evalVal Vhat s ℓ h ω ∈ Set.Icc (0 : ℝ) (H : ℝ) := by
  rw [responseHist_def, hPSRL.evalVal_Vhat_eq ℓ h.castSucc.succ ω (s ℓ h.succ ω)]
  exact valFun_mem_Icc _ _ _ _

/-- Square-integrability of `responseHist evalVal Vhat s ℓ h`. -/
lemma memLp_responseHist
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (ℓ : Fin L) (h : Fin H) :
    MemLp (responseHist evalVal Vhat s ℓ h) 2 P :=
  MemLp.of_bound
    ((measurable_responseHist hPSRL ℓ h).mono (hPSRL.stageHist_le ℓ h.succ)
      le_rfl).aestronglyMeasurable
    (H : ℝ) (Eventually.of_forall fun ω ↦ by
      have hm := responseHist_mem_Icc hPSRL ℓ h ω
      rw [Real.norm_eq_abs, abs_of_nonneg hm.1]
      exact hm.2)

/-- Posterior expectation equality `P[θHat ℓ j | augHist ℓ] = P[θStar j | augHist ℓ]` a.s. -/
lemma condExp_θHat_eq_θStar_augHist
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (ℓ : Fin L) (j : Fin H) (hθ_int : Integrable (θStar j) P) :
    P[θHat ℓ j | augHist s a π Vhat ℓ.castSucc] =ᵐ[P]
      P[θStar j | augHist s a π Vhat ℓ.castSucc] := by
  let H₀ := augHistMap s a π Vhat ℓ.castSucc
  have hH₀ := measurable_augHistMap hPSRL ℓ.castSucc
  have hΘStar := measurable_pi_iff.mpr hPSRL.measurable_θStar
  have hΘHat := measurable_pi_iff.mpr (hPSRL.measurable_θHat ℓ)
  have hcd_all := condDistrib_θHat_eq_θStar_augHist hPSRL ℓ
  have hcd_j : condDistrib (θHat ℓ j) H₀ P =ᵐ[P.map H₀] condDistrib (θStar j) H₀ P := by
    have h1 := condDistrib_comp (μ := P) hH₀.aemeasurable hΘHat.aemeasurable (measurable_pi_apply j)
    have h2 :=
      condDistrib_comp (μ := P) hH₀.aemeasurable hΘStar.aemeasurable (measurable_pi_apply j)
    filter_upwards [h1, h2, hcd_all] with x hx1 hx2 hx
    change (condDistrib ((fun f ↦ f j) ∘ fun ω a ↦ θHat ℓ a ω)
        (augHistMap s a π Vhat ℓ.castSucc) P) x =
      (condDistrib ((fun f ↦ f j) ∘ fun ω a ↦ θStar a ω)
        (augHistMap s a π Vhat ℓ.castSucc) P) x
    rw [hx1, hx2, Kernel.map_apply _ (measurable_pi_apply j),
      Kernel.map_apply _ (measurable_pi_apply j), hx]
  have hmap_joint :
      P.map (fun ω ↦ (H₀ ω, θHat ℓ j ω)) = P.map (fun ω ↦ (H₀ ω, θStar j ω)) := by
    have hprod_hat := (condDistrib_ae_eq_iff_measure_eq_compProd (μ := P) hH₀.aemeasurable
      (hPSRL.measurable_θHat ℓ j).aemeasurable (condDistrib (θHat ℓ j) H₀ P)).mp EventuallyEq.rfl
    have hprod_star := (condDistrib_ae_eq_iff_measure_eq_compProd (μ := P) hH₀.aemeasurable
      (hPSRL.measurable_θStar j).aemeasurable (condDistrib (θStar j) H₀ P)).mp EventuallyEq.rfl
    rw [hprod_hat, hprod_star, Measure.compProd_congr hcd_j]
  have hmap_j : P.map (θHat ℓ j) = P.map (θStar j) := by
    have hproj := congrArg (Measure.map Prod.snd) hmap_joint
    rwa [Measure.map_map measurable_snd (hH₀.prodMk (hPSRL.measurable_θHat ℓ j)),
      Measure.map_map measurable_snd (hH₀.prodMk (hPSRL.measurable_θStar j))] at hproj
  have hθHat_int : Integrable (θHat ℓ j) P := by
    have h1 := (integrable_map_measure aestronglyMeasurable_id
      (hPSRL.measurable_θStar j).aemeasurable).mpr hθ_int
    rw [← hmap_j] at h1
    exact (integrable_map_measure aestronglyMeasurable_id
      (hPSRL.measurable_θHat ℓ j).aemeasurable).mp h1
  have hce_hat := condExp_ae_eq_integral_condDistrib' (μ := P) hH₀ hθHat_int
  have hce_star := condExp_ae_eq_integral_condDistrib' (μ := P) hH₀ hθ_int
  have hcd_ae := ae_of_ae_map hH₀.aemeasurable hcd_j
  rw [augHist_def]
  filter_upwards [hce_hat, hce_star, hcd_ae] with ω h1 h2 h3
  rw [h1, h2, h3]

private lemma condExp_inner_θStar_valueCorFeatHist
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    [SFinite ν] (ℓ : Fin L) (j : Fin H) (hθ_int : Integrable (θStar j) P) :
    (fun ω ↦ ⟪P[θStar j | stageHist s a π Vhat ℓ j.castSucc] ω,
        valueCorFeatHist ν φ evalVal Vhat s a ℓ j ω⟫) =ᵐ[P]
      P[fun ω' ↦ ⟪θStar j ω', valueCorFeatHist ν φ evalVal Vhat s a ℓ j ω'⟫ |
        stageHist s a π Vhat ℓ j.castSucc] := by
  let m_j : Unit → MeasurableSpace Ω := fun _ ↦ stageHist s a π Vhat ℓ j.castSucc
  let X := valueCorFeatHist ν φ evalVal Vhat s a ℓ j
  have hm_j : m_j () ≤ m₀ := hPSRL.stageHist_le ℓ j.castSucc
  have hX_mj : Measurable[m_j ()] X := measurable_valueCorFeatHist hPSRL ℓ j
  have hθStar_X_int : Integrable (fun ω ↦ ⟪θStar j ω, X ω⟫) P :=
    (memLp_inner_θStar_valueCorFeatHist hPSRL ℓ j).integrable one_le_two
  let B : ℕ → Set Ω := fun n ↦ {ω | ‖X ω‖ ≤ (n : ℝ)}
  have hB_meas (n : ℕ) : MeasurableSet[m_j ()] (B n) := by
    let : MeasurableSpace Ω := m_j ()
    exact measurableSet_le hX_mj.norm measurable_const
  have htrunc (n : ℕ) : ∀ᵐ ω ∂P, ω ∈ B n →
      ⟪P[θStar j | m_j ()] ω, X ω⟫ = P[fun ω' ↦ ⟪θStar j ω', X ω'⟫ | m_j ()] ω := by
    let ind : Ω → ℝ := (B n).indicator 1
    let Xn : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ ind ω • X ω
    have hind_sm : StronglyMeasurable[m_j ()] ind :=
      (stronglyMeasurable_const (b := (1 : ℝ))).indicator (hB_meas n)
    have hXn_sm : StronglyMeasurable[m_j ()] Xn := hind_sm.smul hX_mj.stronglyMeasurable
    have hXn_coord_sm (i : Fin d) : StronglyMeasurable[m_j ()] (fun ω ↦ Xn ω i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_stronglyMeasurable hXn_sm
    have hXn_coord_bdd (i : Fin d) (ω : Ω) : |Xn ω i| ≤ (n : ℝ) := by
      have h1 : |Xn ω i| ≤ ‖Xn ω‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (Xn ω) i
      refine h1.trans ?_
      by_cases hω : ω ∈ B n
      · simp only [Xn, ind, Set.indicator_of_mem hω, Pi.one_apply, one_smul]; exact hω
      · simp [Xn, ind, Set.indicator_of_notMem hω]
    have hθ_coord (i : Fin d) : Integrable (fun ω ↦ θStar j ω i) P :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp (hθ_int)
    have hint_prod (i : Fin d) : Integrable (fun ω ↦ Xn ω i * θStar j ω i) P := by
      refine ((hθ_coord i).norm.const_mul (n : ℝ)).mono'
        (((hXn_coord_sm i).mono hm_j).aestronglyMeasurable.mul
          (hθ_coord i).aestronglyMeasurable) (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hXn_coord_bdd i ω) (abs_nonneg _)
    have hce_mul (i : Fin d) := condExp_mul_of_stronglyMeasurable_left (m := m_j ())
      (hXn_coord_sm i) (hint_prod i) (hθ_coord i)
    have hcoord_comm (i : Fin d) :
        (fun ω ↦ P[θStar j | m_j ()] ω i) =ᵐ[P] P[fun ω ↦ θStar j ω i | m_j ()] :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).comp_condExp_comm (m := m_j ()) hθ_int
    have hsum_fn : (fun ω ↦ ⟪θStar j ω, Xn ω⟫) =
        fun ω ↦ ∑ i : Fin d, Xn ω i * θStar j ω i := by
      ext ω; simp [PiLp.inner_apply, mul_comm]
    have hce_sum : P[fun ω ↦ ∑ i : Fin d, Xn ω i * θStar j ω i | m_j ()] =ᵐ[P]
        fun ω ↦ ∑ i : Fin d, P[fun ω' ↦ Xn ω' i * θStar j ω' i | m_j ()] ω := by
      have hs : (fun ω ↦ ∑ i : Fin d, Xn ω i * θStar j ω i) =
          ∑ i : Fin d, (fun ω ↦ Xn ω i * θStar j ω i) := by ext ω; simp
      rw [hs]
      filter_upwards [condExp_finsetSum (μ := P) (m := m_j ()) (s := Finset.univ)
        fun i _ ↦ hint_prod i] with ω hω
      rw [hω]; simp only [Finset.sum_apply]
    have hpull_ind : P[fun ω ↦ ind ω * ⟪θStar j ω, X ω⟫ | m_j ()] =ᵐ[P]
        fun ω ↦ ind ω * P[fun ω' ↦ ⟪θStar j ω', X ω'⟫ | m_j ()] ω :=
      condExp_mul_of_stronglyMeasurable_left (m := m_j ()) hind_sm
        (hθStar_X_int.norm.mono'
          ((hind_sm.mono hm_j).aestronglyMeasurable.mul hθStar_X_int.aestronglyMeasurable)
          (Eventually.of_forall fun ω ↦ by
            simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
            by_cases hω : ω ∈ B n <;> simp [ind, hω]))
        hθStar_X_int
    have heq_ind : (fun ω ↦ ⟪θStar j ω, Xn ω⟫) = fun ω ↦ ind ω * ⟪θStar j ω, X ω⟫ := by
      ext ω; simp [Xn, inner_smul_right, mul_comm]
    filter_upwards [hce_sum, ae_all_iff.mpr hce_mul, ae_all_iff.mpr hcoord_comm, hpull_ind]
      with ω hs hm hc hp hω
    have h1 : P[fun ω' ↦ ⟪θStar j ω', Xn ω'⟫ | m_j ()] ω = ⟪P[θStar j | m_j ()] ω, Xn ω⟫ := by
      rw [hsum_fn, hs]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hmi : P[fun ω' ↦ Xn ω' i * θStar j ω' i | m_j ()] ω =
          Xn ω i * P[fun ω' ↦ θStar j ω' i | m_j ()] ω := hm i
      rw [hmi, ← hc i]
    rw [heq_ind, hp] at h1
    have hind1 : ind ω = 1 := by simp [ind, hω]
    have hXn_eq : Xn ω = X ω := by simp [Xn, hind1]
    rw [hind1, one_mul, hXn_eq] at h1
    exact h1.symm
  filter_upwards [ae_all_iff.mpr htrunc] with ω hω
  obtain ⟨n, hn⟩ := exists_nat_ge ‖X ω‖
  exact hω n hn

/-- Centered linear error decomposition. -/
theorem cor_linear_decompose
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    [SFinite ν] (hIndep : AsmpMutualIndependence P θStar)
    (ℓ : Fin L) (h : Fin H) (hθ_int : ∀ j, Integrable (θStar j) P) :
    P[fun ω ↦ estErr M_lin evalPol θStar θHat π ℓ h.1 ω (s ℓ h.castSucc ω) |
        stageHist s a π Vhat ℓ h.castSucc] =ᵐ[P]
      P[fun ω ↦ ∑ j ∈ Finset.Ici h,
          P[fun ω' ↦ ⟪θHat ℓ j ω' - P[θHat ℓ j | augHist s a π Vhat ℓ.castSucc] ω',
              valueCorFeatHist ν φ evalVal Vhat s a ℓ j ω'⟫ |
            stageHist s a π Vhat ℓ j.castSucc] ω |
        stageHist s a π Vhat ℓ h.castSucc] := by
  have hlin := condExp_estErr_linear_decomp hPSRL ℓ h
  have hstep : ∀ j : Fin H,
      P[fun ω' ↦ ⟪θHat ℓ j ω' - θStar j ω', valueCorFeatHist ν φ evalVal Vhat s a ℓ j ω'⟫ |
        stageHist s a π Vhat ℓ j.castSucc] =ᵐ[P]
      P[fun ω' ↦ ⟪θHat ℓ j ω' - P[θHat ℓ j | augHist s a π Vhat ℓ.castSucc] ω',
          valueCorFeatHist ν φ evalVal Vhat s a ℓ j ω'⟫ |
        stageHist s a π Vhat ℓ j.castSucc] := fun j ↦ by
    let m_j : Unit → MeasurableSpace Ω := fun _ ↦ stageHist s a π Vhat ℓ j.castSucc
    let X := valueCorFeatHist ν φ evalVal Vhat s a ℓ j
    have hm_j : m_j () ≤ m₀ := hPSRL.stageHist_le ℓ j.castSucc
    have hX_mj : Measurable[m_j ()] X := measurable_valueCorFeatHist hPSRL ℓ j
    have hθStar_X_int : Integrable (fun ω ↦ ⟪θStar j ω, X ω⟫) P :=
      (memLp_inner_θStar_valueCorFeatHist hPSRL ℓ j).integrable one_le_two
    have hinner_eq2 : (fun ω ↦ ⟪P[θHat ℓ j | augHist s a π Vhat ℓ.castSucc] ω, X ω⟫) =ᵐ[P]
        P[fun ω' ↦ ⟪θStar j ω', X ω'⟫ | m_j ()] := by
      filter_upwards [condExp_inner_θStar_valueCorFeatHist hPSRL ℓ j (hθ_int j),
        condExp_θStar_stageHist_eq_augHist hPSRL hIndep ℓ j (hθ_int j),
        condExp_θHat_eq_θStar_augHist hPSRL ℓ j (hθ_int j)] with ω h1 h2 h3
      rw [h3, ← h2, h1]
    have hint_ce_hat : Integrable
        (fun ω ↦ ⟪P[θHat ℓ j | augHist s a π Vhat ℓ.castSucc] ω, X ω⟫) P :=
      integrable_condExp.congr hinner_eq2.symm
    have hsm : StronglyMeasurable[m_j ()]
        (fun ω ↦ ⟪P[θHat ℓ j | augHist s a π Vhat ℓ.castSucc] ω, X ω⟫) :=
      (measurable_inner_m (stronglyMeasurable_condExp.measurable.mono
        (augHist_le_stageHist s a π Vhat ℓ j.castSucc) le_rfl) hX_mj).stronglyMeasurable
    have hce_hat_meas :
        P[fun ω ↦ ⟪P[θHat ℓ j | augHist s a π Vhat ℓ.castSucc] ω, X ω⟫ | m_j ()] =
          fun ω ↦ ⟪P[θHat ℓ j | augHist s a π Vhat ℓ.castSucc] ω, X ω⟫ :=
      condExp_of_stronglyMeasurable hm_j hsm hint_ce_hat
    have hθHat_X_int : Integrable (fun ω ↦ ⟪θHat ℓ j ω, X ω⟫) P := by
      have hdiff_int := integrable_kernelOp_err hPSRL ℓ j
      have hdiff_eq : (fun ω ↦
          kernelOp (M_lin (fun k ↦ θHat ℓ k ω)) (fun y ↦ evalVal (Vhat ℓ j.castSucc.succ ω) y)
            j (s ℓ j.castSucc ω) (a ℓ j ω) -
          kernelOp (M_lin (fun k ↦ θStar k ω)) (fun y ↦ evalVal (Vhat ℓ j.castSucc.succ ω) y)
            j (s ℓ j.castSucc ω) (a ℓ j ω)) =
          fun ω ↦ ⟪θHat ℓ j ω, X ω⟫ - ⟪θStar j ω, X ω⟫ := by
        ext ω; rw [kernelOp_diff_eq_inner_valueCorFeatHist hPSRL ℓ j ω, inner_sub_left]
      rw [hdiff_eq] at hdiff_int
      convert hdiff_int.add hθStar_X_int using 1
      ext ω; simp only [Pi.add_apply, sub_add_cancel]
    have h1 : (fun ω' ↦ ⟪θHat ℓ j ω' - θStar j ω', X ω'⟫) =
        (fun ω' ↦ ⟪θHat ℓ j ω', X ω'⟫) - (fun ω' ↦ ⟪θStar j ω', X ω'⟫) := by
      ext ω'; simp [inner_sub_left]
    have h2 : (fun ω' ↦ ⟪θHat ℓ j ω' - P[θHat ℓ j | augHist s a π Vhat ℓ.castSucc] ω', X ω'⟫) =
        (fun ω' ↦ ⟪θHat ℓ j ω', X ω'⟫) -
          (fun ω' ↦ ⟪P[θHat ℓ j | augHist s a π Vhat ℓ.castSucc] ω', X ω'⟫) := by
      ext ω'; simp [inner_sub_left]
    rw [h1, h2]
    filter_upwards [condExp_sub hθHat_X_int hθStar_X_int (m_j ()),
      condExp_sub hθHat_X_int hint_ce_hat (m_j ()), hinner_eq2] with ω ha hb hd
    rw [ha, hb, Pi.sub_apply, Pi.sub_apply, hce_hat_meas]
    dsimp only
    rw [hd]
  have hsum_ae :
      (fun ω ↦ ∑ j ∈ Finset.Ici h,
        P[fun ω' ↦ ⟪θHat ℓ j ω' - θStar j ω', valueCorFeatHist ν φ evalVal Vhat s a ℓ j ω'⟫ |
          stageHist s a π Vhat ℓ j.castSucc] ω) =ᵐ[P]
      fun ω ↦ ∑ j ∈ Finset.Ici h,
        P[fun ω' ↦ ⟪θHat ℓ j ω' - P[θHat ℓ j | augHist s a π Vhat ℓ.castSucc] ω',
            valueCorFeatHist ν φ evalVal Vhat s a ℓ j ω'⟫ |
          stageHist s a π Vhat ℓ j.castSucc] ω := by
    filter_upwards [ae_all_iff.mpr hstep] with ω hω
    exact Finset.sum_congr rfl fun j _ ↦ hω j
  exact hlin.trans (condExp_congr_ae hsum_ae)

/-- Conditional expectation of `responseHist` given `stageHist ℓ h.castSucc ⊔ comap (θStar h)`:
$\mathbb{E}[Y_{\ell, h+1} \mid \mathcal{H}_{\ell, h}, \theta^*_h] = \langle \theta^*_h,
X_{\ell, h} \rangle$. -/
theorem condExp_responseHist_eq
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    [SFinite ν] (ℓ : Fin L) (h : Fin H) :
    P[responseHist evalVal Vhat s ℓ h |
        stageHist s a π Vhat ℓ h.castSucc ⊔ MeasurableSpace.comap (θStar h) inferInstance] =ᵐ[P]
      fun ω ↦ ⟪θStar h ω, valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω⟫ := by
  let m₁ : Unit → MeasurableSpace Ω := fun _ ↦
    stageHist s a π Vhat ℓ h.castSucc ⊔ MeasurableSpace.comap (θStar h) inferInstance
  have hm₁ : m₁ () ≤ mFull θStar s a U Vhat ℓ h :=
    sup_le (stageHist_le_mFull hPSRL ℓ h) (θStar_le_mFull ℓ h h)
  let F : Ω → S → ℝ := fun ω y ↦ evalVal (Vhat ℓ h.castSucc.succ ω) y
  have hVhat_mF : Measurable[mFull θStar s a U Vhat ℓ h] (Vhat ℓ h.castSucc.succ) :=
    (measurable_Vhat_stageHist s a π Vhat ℓ (j := h.castSucc) (h := h.castSucc) le_rfl).mono
      (stageHist_le_mFull hPSRL ℓ h) le_rfl
  have hF_meas := measurable_evalVal_prod_m hPSRL.measurable_evalVal hVhat_mF
  have hF_bdd : ∃ C : ℝ, ∀ ω y, |F ω y| ≤ C := ⟨(H : ℝ), fun ω y ↦ by
    dsimp only [F]; rw [hPSRL.evalVal_Vhat_eq ℓ h.castSucc.succ ω y]
    have hy := valFun_mem_Icc (M_lin (fun k ↦ θHat ℓ k ω)) (evalPol (π ℓ ω)) h.castSucc.succ.1 y
    rw [abs_of_nonneg hy.1]
    exact hy.2⟩
  have hce_mF := condExp_mFull_stageSucc hPSRL ℓ h hF_meas hF_bdd
  have heq_ker : (fun ω ↦ ∫ y, F ω y ∂((M_lin (fun k ↦ θStar k ω)).transition h
      (s ℓ h.castSucc ω) (a ℓ h ω))) =
      fun ω ↦ ⟪θStar h ω, valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω⟫ := by
    ext ω; rw [valueCorFeatHist_def]
    refine hPSRL.isLinearMixtureKernel_θStar ω h (s ℓ h.castSucc ω) (a ℓ h ω) (F ω) ?_ ?_
    · have hV_eq : F ω = valFun (M_lin (fun k ↦ θHat ℓ k ω)) (evalPol (π ℓ ω))
          h.castSucc.succ.1 := funext fun y ↦ hPSRL.evalVal_Vhat_eq ℓ h.castSucc.succ ω y
      rw [hV_eq]; exact measurable_valFun _ _ _
    · exact ⟨(H : ℝ), fun y ↦ by
        dsimp only [F]; rw [hPSRL.evalVal_Vhat_eq ℓ h.castSucc.succ ω y]
        have hy := valFun_mem_Icc (M_lin (fun k ↦ θHat ℓ k ω)) (evalPol (π ℓ ω))
          h.castSucc.succ.1 y
        rw [abs_of_nonneg hy.1]
        exact hy.2⟩
  have hresp : responseHist evalVal Vhat s ℓ h = fun ω ↦ F ω (s ℓ h.succ ω) := rfl
  rw [hresp]
  have htower := condExp_condExp_of_le (μ := P) (f := fun ω ↦ F ω (s ℓ h.succ ω)) hm₁
    (mFull_le hPSRL ℓ h)
  have hθ_m₁ : Measurable[m₁ ()] (θStar h) :=
    (measurable_of_comap_le_m (le_rfl : MeasurableSpace.comap (θStar h) inferInstance ≤
      MeasurableSpace.comap (θStar h) inferInstance)).mono le_sup_right le_rfl
  have hX_m₁ : Measurable[m₁ ()] (valueCorFeatHist ν φ evalVal Vhat s a ℓ h) :=
    (measurable_valueCorFeatHist hPSRL ℓ h).mono le_sup_left le_rfl
  have hrhs_sm : StronglyMeasurable[m₁ ()]
      (fun ω ↦ ⟪θStar h ω, valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω⟫) :=
    (measurable_inner_m hθ_m₁ hX_m₁).stronglyMeasurable
  have hrhs_ce := condExp_of_stronglyMeasurable (hm₁.trans (mFull_le hPSRL ℓ h)) hrhs_sm
    ((memLp_inner_θStar_valueCorFeatHist hPSRL ℓ h).integrable one_le_two)
  rw [heq_ker] at hce_mF
  filter_upwards [htower, condExp_congr_ae (m := m₁ ()) hce_mF] with ω h1 h2
  rw [← h1, h2, hrhs_ce]

/-- Conditional variance invariance for `responseHist`: dropping $\theta^*_{-h}$ leaves
$\mathrm{Var}(Y_{\ell, h+1} \mid \mathcal{H}_{\ell, h}, \theta^*_h) = \sigma_{\ell, h}^2$ a.s. -/
theorem condVar_responseHist_eq_stageVar
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (ℓ : Fin L) (h : Fin H) :
    Var[responseHist evalVal Vhat s ℓ h; P |
        stageHist s a π Vhat ℓ h.castSucc ⊔ MeasurableSpace.comap (θStar h) inferInstance] =ᵐ[P]
      stageVar P θStar evalVal Vhat π s a ℓ h := by
  let m₁ : Unit → MeasurableSpace Ω := fun _ ↦
    stageHist s a π Vhat ℓ h.castSucc ⊔ MeasurableSpace.comap (θStar h) inferInstance
  let mAll : Unit → MeasurableSpace Ω := fun _ ↦
    MeasurableSpace.comap (fun ω' j ↦ θStar j ω') inferInstance ⊔ stageHist s a π Vhat ℓ h.castSucc
  have hm₁ : m₁ () ≤ m₀ :=
    sup_le (hPSRL.stageHist_le ℓ h.castSucc) (hPSRL.measurable_θStar h).comap_le
  have hmAll : mAll () ≤ m₀ :=
    sup_le (measurable_pi_iff.mpr hPSRL.measurable_θStar).comap_le (hPSRL.stageHist_le ℓ h.castSucc)
  have hm₁_mAll : m₁ () ≤ mAll () :=
    sup_le le_sup_right ((comap_comp_le' (fun ω' j ↦ θStar j ω')
      (measurable_pi_apply h)).trans le_sup_left)
  have hmAll_mF : mAll () ≤ mFull θStar s a U Vhat ℓ h :=
    sup_le (all_θStar_le_mFull ℓ h) (stageHist_le_mFull hPSRL ℓ h)
  have hm_tsa : MeasurableSpace.comap (fun ω ↦ (θStar h ω, s ℓ h.castSucc ω, a ℓ h ω))
      inferInstance ≤ m₁ () :=
    comap_of_measurable_m <|
      measurable_prodMk_m
        ((measurable_of_comap_le_m
          (le_rfl : MeasurableSpace.comap (θStar h) inferInstance ≤ _)).mono
          le_sup_right le_rfl)
        (measurable_prodMk_m
          ((measurable_s_stageHist s a π Vhat ℓ (j := h.castSucc) le_rfl).mono
            le_sup_left le_rfl)
          ((measurable_a_stageHist_castSucc s a π Vhat ℓ h).mono le_sup_left le_rfl))
  have hci_s : CondIndep (m₁ ()) (MeasurableSpace.comap (s ℓ h.succ) inferInstance)
      (mFull θStar s a U Vhat ℓ h) hm₁ P := by
    have hsub := condIndep_det_cond (hm_tsa.trans hm₁) (hPSRL.measurable_s ℓ h.succ).comap_le
      (mFull_le hPSRL ℓ h) hm₁ (hPSRL.condIndep_s_succ ℓ h (hm_tsa.trans hm₁))
      ((hm₁_mAll.trans hmAll_mF).trans le_sup_right)
    exact condIndep_congr_left' (sup_of_le_right hm_tsa) (sup_le (hm_tsa.trans hm₁) hm₁) hm₁ hsub
  have hci_sup : CondIndep (m₁ ()) (m₁ () ⊔ MeasurableSpace.comap (s ℓ h.succ) inferInstance)
      (mFull θStar s a U Vhat ℓ h) hm₁ P :=
    (condIndep_sup_left_right hm₁ (mFull_le hPSRL ℓ h) (hPSRL.measurable_s ℓ h.succ).comap_le
      hci_s.symm).symm
  let Y := responseHist evalVal Vhat s ℓ h
  have hY_le : MeasurableSpace.comap Y inferInstance ≤
      m₁ () ⊔ MeasurableSpace.comap (s ℓ h.succ) inferInstance := by
    have hVhat : Measurable[m₁ () ⊔ MeasurableSpace.comap (s ℓ h.succ) inferInstance]
        (Vhat ℓ h.castSucc.succ) :=
      ((measurable_Vhat_stageHist s a π Vhat ℓ (j := h.castSucc) (h := h.castSucc) le_rfl).mono
        le_sup_left le_rfl).mono le_sup_left le_rfl
    have hs : Measurable[m₁ () ⊔ MeasurableSpace.comap (s ℓ h.succ) inferInstance] (s ℓ h.succ) :=
      (measurable_of_comap_le_m
        (le_rfl : MeasurableSpace.comap (s ℓ h.succ) inferInstance ≤ _)).mono
        le_sup_right le_rfl
    exact comap_of_measurable_m (measurable_comp_m (g := fun q : 𝒱 × S ↦ evalVal q.1 q.2)
      hPSRL.measurable_evalVal (measurable_prodMk_m hVhat hs))
  have hci_Y : CondIndep (m₁ ()) (MeasurableSpace.comap Y inferInstance) (mAll ()) hm₁ P :=
    condIndep_of_condIndep_of_le_right (condIndep_of_condIndep_of_le_left hci_sup hY_le) hmAll_mF
  have hmY : MeasurableSpace.comap Y inferInstance ≤ m₀ :=
    ((measurable_responseHist hPSRL ℓ h).mono (hPSRL.stageHist_le ℓ h.succ) le_rfl).comap_le
  have hY_sm : StronglyMeasurable[MeasurableSpace.comap Y inferInstance] Y :=
    (comap_measurable Y).stronglyMeasurable
  have hY2_sm : StronglyMeasurable[MeasurableSpace.comap Y inferInstance] (Y * Y) :=
    hY_sm.mul hY_sm
  have hY_lp := memLp_responseHist hPSRL ℓ h
  have hce1 : P[Y | mAll ()] =ᵐ[P] P[Y | m₁ ()] := by
    simpa only [sup_of_le_right hm₁_mAll] using
      condExp_eq_of_condIndep hm₁ hmY hmAll hci_Y hY_sm (hY_lp.integrable one_le_two)
  have hce2 : P[Y * Y | mAll ()] =ᵐ[P] P[Y * Y | m₁ ()] := by
    simpa only [sup_of_le_right hm₁_mAll] using
      condExp_eq_of_condIndep hm₁ hmY hmAll hci_Y hY2_sm (hY_lp.integrable_mul hY_lp)
  have hvar1 := condCov_ae_eq_condExp_mul_sub_mul_condExp (μ := P) hm₁ hY_lp hY_lp
  have hvarAll := condCov_ae_eq_condExp_mul_sub_mul_condExp (μ := P) hmAll hY_lp hY_lp
  filter_upwards [hvar1, hvarAll, hce1, hce2] with ω hv1 hvA e1 e2
  rw [stageVar_def]
  change Var[Y; P | m₁ ()] ω = Var[Y; P | mAll ()] ω
  rw [← condCov_self (X := Y) (μ := P) (m := m₁ ()),
    ← condCov_self (X := Y) (μ := P) (m := mAll ())]
  simp only [Pi.sub_apply, Pi.mul_apply] at hv1 hvA
  rw [hv1, ← e2, ← e1, ← hvA]

/-- Almost-sure nonnegativity and boundedness $0 \le \sigma_{\ell, h}^2 \le H^2$ of `stageVar`. -/
theorem stageVar_ae_nonneg_le
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (ℓ : Fin L) (h : Fin H) :
    0 ≤ᵐ[P] stageVar P θStar evalVal Vhat π s a ℓ h ∧
      stageVar P θStar evalVal Vhat π s a ℓ h ≤ᵐ[P] fun _ ↦ (H : ℝ) ^ 2 := by
  refine ⟨condVar_nonneg _ _ _, ?_⟩
  let mAll : Unit → MeasurableSpace Ω := fun _ ↦
    MeasurableSpace.comap (fun ω' j ↦ θStar j ω') inferInstance ⊔ stageHist s a π Vhat ℓ h.castSucc
  have hmAll : mAll () ≤ m₀ :=
    sup_le (measurable_pi_iff.mpr hPSRL.measurable_θStar).comap_le (hPSRL.stageHist_le ℓ h.castSucc)
  have hY_lp := memLp_responseHist hPSRL ℓ h
  have hpyth := condExp_sub_sq_ae_eq (μ := P) hmAll hY_lp (memLp_const (0 : ℝ))
    (stronglyMeasurable_const (b := (0 : ℝ))).aestronglyMeasurable
  have hsub0 : (responseHist evalVal Vhat s ℓ h - fun _ : Ω ↦ (0 : ℝ)) ^ 2 =
      responseHist evalVal Vhat s ℓ h ^ 2 := by ext ω; simp
  rw [hsub0] at hpyth
  have hle_H2 : responseHist evalVal Vhat s ℓ h ^ 2 ≤ᵐ[P] fun _ ↦ (H : ℝ) ^ 2 :=
    Eventually.of_forall fun ω ↦ by
      have hm := responseHist_mem_Icc hPSRL ℓ h ω
      exact sq_le_sq' (by linarith [hm.1, Nat.cast_nonneg (α := ℝ) H]) hm.2
  have hmono := condExp_mono (m := mAll ()) hY_lp.integrable_sq (integrable_const ((H : ℝ) ^ 2))
    hle_H2
  filter_upwards [hpyth, hmono] with ω h1 h2
  rw [condExp_const hmAll ((H : ℝ) ^ 2)] at h2
  rw [stageVar_def]
  simp only [Pi.add_apply, Pi.pow_apply, Pi.sub_apply, sub_zero] at h1
  change P[responseHist evalVal Vhat s ℓ h ^ 2 | mAll ()] ω ≤ (H : ℝ) ^ 2 at h2
  have hsq_nn : 0 ≤ P[responseHist evalVal Vhat s ℓ h | mAll ()] ω ^ 2 := sq_nonneg _
  change Var[responseHist evalVal Vhat s ℓ h; P | mAll ()] ω ≤ (H : ℝ) ^ 2
  linarith

private lemma condExpMatrix_postCov_stageHist_succ
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (hIndep : AsmpMutualIndependence P θStar) (ℓ : Fin L) (h : Fin H)
    (hθ_lp : MemLp (θStar h) 2 P) :
    condExpMatrix P (stageHist s a π Vhat ℓ h.castSucc)
        (condCovMatrix P (stageHist s a π Vhat ℓ h.succ) (θStar h) (θStar h)) =ᵐ[P]
      condExpMatrix P (stageHist s a π Vhat ℓ h.castSucc)
        (postCov P θStar s a π Vhat ℓ.succ h) := by
  have hcov2 := condCovMatrix_stageHist_succ_eq_postCov hPSRL hIndep ℓ h hθ_lp
  have hce : ∀ p : Fin d × Fin d,
      P[fun ω' ↦ condCovMatrix P (stageHist s a π Vhat ℓ h.succ) (θStar h) (θStar h) ω' p.1 p.2 |
          stageHist s a π Vhat ℓ h.castSucc] =ᵐ[P]
        P[fun ω' ↦ postCov P θStar s a π Vhat ℓ.succ h ω' p.1 p.2 |
          stageHist s a π Vhat ℓ h.castSucc] :=
    fun p ↦ condExp_congr_ae (hcov2.mono fun ω' hω' ↦ congrFun (congrFun hω' p.1) p.2)
  filter_upwards [ae_all_iff.mpr hce] with ω hω
  ext i j
  exact hω (i, j)

/-- **PSRL posterior variance reduction**: for general prior and linear
mixture MDP, conditioned on stage history $\mathcal{H}_{\ell, h}$ (without assuming `AsmpFeature`),
the expected next-episode posterior covariance
$\mathbb{E}_{\ell, h}[\boldsymbol{\Gamma}_{\ell+1, h}]$ satisfies the Loewner matrix reduction
inequality. -/
theorem psrl_posterior_variance_reduction
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    [SFinite ν] (hIndep : AsmpMutualIndependence P θStar)
    (ℓ : Fin L) (h : Fin H)
    (hθ_lp : ∀ j, MemLp (θStar j) 2 P)
    (hX_lp : MemLp (valueCorFeatHist ν φ evalVal Vhat s a ℓ h) 2 P) :
    ∀ᵐ ω ∂P,
      condExpMatrix P (stageHist s a π Vhat ℓ h.castSucc)
        (postCov P θStar s a π Vhat ℓ.succ h) ω ≤
      postCov P θStar s a π Vhat ℓ.castSucc h ω -
        ((P[stageVar P θStar evalVal Vhat π s a ℓ h |
            stageHist s a π Vhat ℓ h.castSucc] ω +
          (valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω).ofLp ⬝ᵥ
            (postCov P θStar s a π Vhat ℓ.castSucc h ω *ᵥ
              (valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω).ofLp))⁻¹) •
          (postCov P θStar s a π Vhat ℓ.castSucc h ω *
            Matrix.vecMulVec
              (valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω).ofLp
              (valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω).ofLp *
            postCov P θStar s a π Vhat ℓ.castSucc h ω) := by
  have hpvr := posteriorVarianceReduction
    (stageHist_mono s a π Vhat ℓ (Fin.castSucc_le_succ h)) (hPSRL.stageHist_le ℓ h.succ) (hθ_lp h)
    (measurable_valueCorFeatHist hPSRL ℓ h) hX_lp (memLp_inner_θStar_valueCorFeatHist hPSRL ℓ h)
    (measurable_responseHist hPSRL ℓ h) (memLp_responseHist hPSRL ℓ h)
    integrable_condVar (stageVar_ae_nonneg_le hPSRL ℓ h).1
    (condExp_responseHist_eq hPSRL ℓ h) (condVar_responseHist_eq_stageVar hPSRL ℓ h)
  dsimp only at hpvr
  filter_upwards [hpvr, condCovMatrix_stageHist_eq_postCov hPSRL hIndep ℓ h (hθ_lp h),
    condExpMatrix_postCov_stageHist_succ hPSRL hIndep ℓ h (hθ_lp h)] with ω hω h1 h2
  rwa [h2, h1] at hω

/-- Clipped variance-upper-bound form of PSRL posterior variance reduction in terms of
`clippedStageStdSq`. -/
theorem psrl_posterior_variance_reduction_clipped_sq
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    [SFinite ν] (hIndep : AsmpMutualIndependence P θStar) (σMin : ℝ)
    (ℓ : Fin L) (h : Fin H)
    (hθ_lp : ∀ j, MemLp (θStar j) 2 P)
    (hX_lp : MemLp (valueCorFeatHist ν φ evalVal Vhat s a ℓ h) 2 P) :
    ∀ᵐ ω ∂P,
      condExpMatrix P (stageHist s a π Vhat ℓ h.castSucc)
        (postCov P θStar s a π Vhat ℓ.succ h) ω ≤
      postCov P θStar s a π Vhat ℓ.castSucc h ω -
        ((clippedStageStdSq P θStar evalVal Vhat π s a σMin ℓ h ω +
          (valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω).ofLp ⬝ᵥ
            (postCov P θStar s a π Vhat ℓ.castSucc h ω *ᵥ
              (valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω).ofLp))⁻¹) •
          (postCov P θStar s a π Vhat ℓ.castSucc h ω *
            Matrix.vecMulVec
              (valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω).ofLp
              (valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω).ofLp *
            postCov P θStar s a π Vhat ℓ.castSucc h ω) := by
  have hpvr := posteriorVarianceReduction_of_upperBound
    (stageHist_mono s a π Vhat ℓ (Fin.castSucc_le_succ h)) (hPSRL.stageHist_le ℓ h.succ) (hθ_lp h)
    (measurable_valueCorFeatHist hPSRL ℓ h) hX_lp (memLp_inner_θStar_valueCorFeatHist hPSRL ℓ h)
    (measurable_responseHist hPSRL ℓ h) (memLp_responseHist hPSRL ℓ h)
    integrable_condVar (stageVar_ae_nonneg_le hPSRL ℓ h).1
    (condExp_responseHist_eq hPSRL ℓ h) (condVar_responseHist_eq_stageVar hPSRL ℓ h)
    (σBarSq := clippedStageStdSq P θStar evalVal Vhat π s a σMin ℓ h)
    (Eventually.of_forall fun ω ↦ le_max_left _ _)
  dsimp only at hpvr
  filter_upwards [hpvr, condCovMatrix_stageHist_eq_postCov hPSRL hIndep ℓ h (hθ_lp h),
    condExpMatrix_postCov_stageHist_succ hPSRL hIndep ℓ h (hθ_lp h)] with ω hω h1 h2
  rwa [h2, h1] at hω

/-- Clipped rank-one update form of PSRL posterior variance reduction
for $0 < \sigma_{\min}$. -/
theorem psrl_posterior_variance_reduction_clipped
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    [SFinite ν] (hIndep : AsmpMutualIndependence P θStar)
    {σMin : ℝ} (hσMin : 0 < σMin) (ℓ : Fin L) (h : Fin H)
    (hθ_lp : ∀ j, MemLp (θStar j) 2 P)
    (hX_lp : MemLp (valueCorFeatHist ν φ evalVal Vhat s a ℓ h) 2 P) :
    ∀ᵐ ω ∂P,
      condExpMatrix P (stageHist s a π Vhat ℓ h.castSucc)
        (postCov P θStar s a π Vhat ℓ.succ h) ω ≤
      rankOneUpdate (postCov P θStar s a π Vhat ℓ.castSucc h ω)
        ((clippedStageStd P θStar evalVal Vhat π s a σMin ℓ h ω)⁻¹ •
          (valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω).ofLp) := by
  filter_upwards [psrl_posterior_variance_reduction_clipped_sq hPSRL hIndep σMin ℓ h hθ_lp hX_lp]
    with ω hω
  let Γ := postCov P θStar s a π Vhat ℓ.castSucc h ω
  let x := (valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω).ofLp
  let s₂ := clippedStageStdSq P θStar evalVal Vhat π s a σMin ℓ h ω
  let s₁ := clippedStageStd P θStar evalVal Vhat π s a σMin ℓ h ω
  obtain ⟨hs₂_pos, hvec⟩ :=
    vecMulVec_clippedStageStd_inv P θStar evalVal Vhat π s a hσMin ℓ h x ω
  have hinv_sq : s₁⁻¹ * s₁⁻¹ = s₂⁻¹ := by
    rw [← mul_inv, ← sq]; congr 1; exact Real.sq_sqrt hs₂_pos.le
  have hquad : (s₁⁻¹ • x) ⬝ᵥ (Γ *ᵥ (s₁⁻¹ • x)) = s₂⁻¹ * (x ⬝ᵥ (Γ *ᵥ x)) := by
    simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [← mul_assoc, hinv_sq]
  have hscale : (1 + s₂⁻¹ * (x ⬝ᵥ (Γ *ᵥ x)))⁻¹ * s₂⁻¹ = (s₂ + x ⬝ᵥ (Γ *ᵥ x))⁻¹ := by
    rw [← mul_inv]; congr 1
    rw [mul_comm _ s₂, mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ hs₂_pos.ne', one_mul]
  have hrhs : rankOneUpdate Γ (s₁⁻¹ • x) =
      Γ - (s₂ + x ⬝ᵥ (Γ *ᵥ x))⁻¹ • (Γ * Matrix.vecMulVec x x * Γ) := by
    rw [rankOneUpdate_def, hquad, hvec, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hscale]
  rwa [hrhs]

/-- Precision inverse form of PSRL posterior variance reduction under
almost-sure positive definiteness and $0 < \sigma_{\min}$. -/
theorem psrl_posterior_variance_reduction_inv
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    [SFinite ν] (hIndep : AsmpMutualIndependence P θStar)
    {σMin : ℝ} (hσMin : 0 < σMin) (ℓ : Fin L) (h : Fin H)
    (hθ_lp : ∀ j, MemLp (θStar j) 2 P)
    (hX_lp : MemLp (valueCorFeatHist ν φ evalVal Vhat s a ℓ h) 2 P)
    (hΓ₁_pd : ∀ᵐ ω ∂P, (postCov P θStar s a π Vhat ℓ.castSucc h ω).PosDef)
    (hΓ₂_pd : ∀ᵐ ω ∂P, (condExpMatrix P (stageHist s a π Vhat ℓ h.castSucc)
      (postCov P θStar s a π Vhat ℓ.succ h) ω).PosDef) :
    ∀ᵐ ω ∂P,
      (postCov P θStar s a π Vhat ℓ.castSucc h ω)⁻¹ +
        (clippedStageStdSq P θStar evalVal Vhat π s a σMin ℓ h ω)⁻¹ •
          Matrix.vecMulVec (valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω).ofLp
            (valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω).ofLp ≤
        (condExpMatrix P (stageHist s a π Vhat ℓ h.castSucc)
          (postCov P θStar s a π Vhat ℓ.succ h) ω)⁻¹ := by
  have hclip := psrl_posterior_variance_reduction_clipped hPSRL hIndep hσMin ℓ h hθ_lp hX_lp
  filter_upwards [hclip, hΓ₁_pd, hΓ₂_pd] with ω hω h1 h2
  let x := (valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω).ofLp
  let s₁ := clippedStageStd P θStar evalVal Vhat π s a σMin ℓ h ω
  obtain ⟨_, hvec⟩ := vecMulVec_clippedStageStd_inv P θStar evalVal Vhat π s a hσMin ℓ h x ω
  have hinv := posSemidef_inv_sub_inv_of_posDef h2 hω
  rwa [rankOneUpdate_inv h1 (s₁⁻¹ • x), hvec] at hinv

/-- Feature-assumption convenience specialization of `psrl_posterior_variance_reduction`. -/
theorem psrl_posterior_variance_reduction_of_asmpFeature
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    [SFinite ν] (hfeat : AsmpFeature ν φ) (hIndep : AsmpMutualIndependence P θStar)
    (ℓ : Fin L) (h : Fin H) (hθ_lp : ∀ j, MemLp (θStar j) 2 P) :
    ∀ᵐ ω ∂P,
      condExpMatrix P (stageHist s a π Vhat ℓ h.castSucc)
        (postCov P θStar s a π Vhat ℓ.succ h) ω ≤
      postCov P θStar s a π Vhat ℓ.castSucc h ω -
        ((P[stageVar P θStar evalVal Vhat π s a ℓ h |
            stageHist s a π Vhat ℓ h.castSucc] ω +
          (valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω).ofLp ⬝ᵥ
            (postCov P θStar s a π Vhat ℓ.castSucc h ω *ᵥ
              (valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω).ofLp))⁻¹) •
          (postCov P θStar s a π Vhat ℓ.castSucc h ω *
            Matrix.vecMulVec
              (valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω).ofLp
              (valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω).ofLp *
            postCov P θStar s a π Vhat ℓ.castSucc h ω) :=
  psrl_posterior_variance_reduction hPSRL hIndep ℓ h hθ_lp
    (memLp_valueCorFeatHist hPSRL hfeat ℓ h)

/-- Feature-assumption convenience specialization of `psrl_posterior_variance_reduction_clipped`. -/
theorem psrl_posterior_variance_reduction_clipped_of_asmpFeature
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    [SFinite ν] (hfeat : AsmpFeature ν φ) (hIndep : AsmpMutualIndependence P θStar)
    {σMin : ℝ} (hσMin : 0 < σMin) (ℓ : Fin L) (h : Fin H)
    (hθ_lp : ∀ j, MemLp (θStar j) 2 P) :
    ∀ᵐ ω ∂P,
      condExpMatrix P (stageHist s a π Vhat ℓ h.castSucc)
        (postCov P θStar s a π Vhat ℓ.succ h) ω ≤
      rankOneUpdate (postCov P θStar s a π Vhat ℓ.castSucc h ω)
        ((clippedStageStd P θStar evalVal Vhat π s a σMin ℓ h ω)⁻¹ •
          (valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω).ofLp) :=
  psrl_posterior_variance_reduction_clipped hPSRL hIndep hσMin ℓ h hθ_lp
    (memLp_valueCorFeatHist hPSRL hfeat ℓ h)

end ValueTargetedVarianceReduction

end Papers.arxiv_2403_11175

end
end
