module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Qiang Li, Michal Yemini, Hoi-To Wai,
"Clipped SGD Algorithms for Performative Prediction: Tight Bounds for Clipping Bias and Remedies",
arXiv:2404.10995 (v1), https://arxiv.org/abs/2404.10995. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2404_10995.AppendixA
public import Papers.arxiv_2404_10995.Rollout

import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Strongly Convex `DiceSGD` Convergence and Step-Size Analysis (Theorem 7 and Appendix F)

Formalizes Section 4 (`\label{sec:dice}`, `main_arxiv.tex` lines 650–694) and Appendix F
(`\label{app:dice}`, lines 1444–1588) of `arXiv:2404.10995v1`: error-feedback contraction,
refutation of the literal Theorem 7 step-size condition, `HasQuadGradSecondMoment`, and repaired
strongly convex `O(1 / t)` convergence of `DiceSGD` to `θ_PS`.
-/

@[expose] public section

namespace Papers.arxiv_2404_10995

open Filter InformationTheory MeasureTheory Performative ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

private lemma sub_clipVec_eq_one_sub_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (v : E) :
    let α : ℝ := if ‖v‖ = 0 then 1 else min 1 (c / ‖v‖)
    v - clipVec c v = (1 - α) • v := by
  intro α; by_cases hv : ‖v‖ = 0
  · have hv0 : v = 0 := norm_eq_zero.mp hv; subst hv0; simp [α]
  · rw [show α = min 1 (c / ‖v‖) by simp [α, hv], clipVec_def, sub_smul, one_smul]

/-- **Error-feedback scalar contraction (`eq:er_update` & `def:alpha_et&alpha_t`, lines 1462–1470)**
matching `algo:dicesgd` line 4 (`C₂` on `e_val`, `C₁` on `g_val`). -/
theorem diceErrorStep_eq_smul_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C₁ C₂ : ℝ) (g_val e_val : E) :
    let α_e : ℝ := if ‖e_val‖ = 0 then 1 else min 1 (C₂ / ‖e_val‖)
    let α_g : ℝ := if ‖g_val‖ = 0 then 1 else min 1 (C₁ / ‖g_val‖)
    diceErrorStep C₁ C₂ g_val e_val = (1 - α_e) • e_val + (1 - α_g) • g_val := by
  intro α_e α_g; rw [show diceErrorStep C₁ C₂ g_val e_val = (e_val - clipVec C₂ e_val) +
      (g_val - clipVec C₁ g_val) by rw [diceErrorStep_def, diceGradEst_def]; abel,
    sub_clipVec_eq_one_sub_smul C₂ e_val, sub_clipVec_eq_one_sub_smul C₁ g_val]

/-- When `0 ≤ C₁` and `0 ≤ C₂`, both clipping factors `α_e, α_g` lie in `Set.Icc 0 1`. -/
theorem diceErrorStep_contraction_mem_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (g_val e_val : E) :
    let α_e : ℝ := if ‖e_val‖ = 0 then 1 else min 1 (C₂ / ‖e_val‖)
    let α_g : ℝ := if ‖g_val‖ = 0 then 1 else min 1 (C₁ / ‖g_val‖)
    α_e ∈ Set.Icc 0 1 ∧ α_g ∈ Set.Icc 0 1 ∧
      diceErrorStep C₁ C₂ g_val e_val = (1 - α_e) • e_val + (1 - α_g) • g_val := by
  have hmem : ∀ {c : ℝ} {v : E}, 0 ≤ c →
      (if ‖v‖ = 0 then (1 : ℝ) else min 1 (c / ‖v‖)) ∈ Set.Icc (0 : ℝ) 1 := fun {c v} hc ↦ by
    split_ifs; exacts [⟨zero_le_one, le_rfl⟩,
      ⟨le_min zero_le_one (div_nonneg hc (norm_nonneg v)), min_le_left _ _⟩]
  exact ⟨hmem hC₂, hmem hC₁, diceErrorStep_eq_smul_add_smul C₁ C₂ g_val e_val⟩

/-- **Incompatibility of literal step-size conditions i) and iii) in Theorem 7 (`thm:dicesgd`,
lines 671–675)**: no `γ t = a₀ / (a₁ + t)` (`a₀ > 0`, `a₁ ≥ 0`) satisfies condition iii). -/
theorem not_exists_thm_dicesgd_literal_stepsize :
    ¬ ∃ (a₀ a₁ b_bar : ℝ) (γ : ℕ → ℝ), 0 < a₀ ∧ 0 ≤ a₁ ∧ 0 ≤ b_bar ∧
      (∀ t : ℕ, γ t = a₀ / (a₁ + (t : ℝ))) ∧
      (∀ t ≥ 1, γ t ^ 2 / γ (t + 1) ^ 2 ≤ 1 + b_bar * γ (t + 1) ^ 2) := by
  rintro ⟨a₀, a₁, b_bar, γ, ha₀, ha₁, hb_bar, hγ, hiii⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (b_bar * a₀ ^ 2); let t : ℕ := k + 1; let s : ℝ := a₁ + (t : ℝ)
  have hs_ge : (k : ℝ) + 1 ≤ s := by dsimp only [s, t]; push_cast; linarith
  have ⟨hs_pos, hs1_pos⟩ : 0 < s ∧ 0 < s + 1 :=
    ⟨by linarith [Nat.cast_nonneg (α := ℝ) k], by linarith [Nat.cast_nonneg (α := ℝ) k]⟩
  have hstep := hiii t (Nat.succ_le_succ (Nat.zero_le k))
  rw [hγ t, show γ (t + 1) = a₀ / (s + 1) by rw [hγ (t + 1)]; dsimp only [s]; push_cast; ring_nf,
    show (a₀ / s) ^ 2 / (a₀ / (s + 1)) ^ 2 = (s + 1) ^ 2 / s ^ 2 by
      field_simp [ha₀.ne', hs_pos.ne', hs1_pos.ne']] at hstep
  have h1 := mul_le_mul_of_nonneg_right hstep (by positivity : 0 ≤ s ^ 2 * (s + 1) ^ 2)
  rw [show (s + 1) ^ 2 / s ^ 2 * (s ^ 2 * (s + 1) ^ 2) = (s + 1) ^ 4 by field_simp [hs_pos.ne'],
    show (1 + b_bar * (a₀ / (s + 1)) ^ 2) * (s ^ 2 * (s + 1) ^ 2) =
      s ^ 2 * (s + 1) ^ 2 + b_bar * a₀ ^ 2 * s ^ 2 by field_simp [hs1_pos.ne']] at h1
  have hdiff : (2 * s + 1) * (s + 1) ^ 2 ≤ b_bar * a₀ ^ 2 * (s + 1) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left (show s ^ 2 ≤ (s + 1) ^ 2 by nlinarith)
      (by positivity : 0 ≤ b_bar * a₀ ^ 2)]
  linarith [le_of_mul_le_mul_right hdiff (sq_pos_of_pos hs1_pos), Nat.cast_nonneg (α := ℝ) k]

section GrowthAndDriftMonotonicity

variable {E Z : Type*} [NormedAddCommGroup E] [MeasurableSpace Z]

/-- Quadratic stochastic-gradient second-moment growth around `θ_PS` (`eq:gb_bound`,
`main_arxiv.tex` lines 664–667): `𝔼_{Z ~ D(θ_val)} [‖g(θ_val; Z)‖²] ≤ G² + B² ‖θ_val - θ_PS‖²`. -/
def HasQuadGradSecondMoment (D : E → Measure Z) (g : E → Z → E) (θ_PS : E) (G B : ℝ) : Prop :=
  0 ≤ G ∧ 0 ≤ B ∧ ∀ θ_val : E, Integrable (fun z_val ↦ ‖g θ_val z_val‖ ^ 2) (D θ_val) ∧
    ∫ z_val, ‖g θ_val z_val‖ ^ 2 ∂(D θ_val) ≤ G ^ 2 + B ^ 2 * ‖θ_val - θ_PS‖ ^ 2

/-- Definitional unfolding of `HasQuadGradSecondMoment`. -/
theorem hasQuadGradSecondMoment_def (D : E → Measure Z) (g : E → Z → E) (θ_PS : E) (G B : ℝ) :
    HasQuadGradSecondMoment D g θ_PS G B ↔ 0 ≤ G ∧ 0 ≤ B ∧ ∀ θ_val : E,
      Integrable (fun z_val ↦ ‖g θ_val z_val‖ ^ 2) (D θ_val) ∧
      ∫ z_val, ‖g θ_val z_val‖ ^ 2 ∂(D θ_val) ≤ G ^ 2 + B ^ 2 * ‖θ_val - θ_PS‖ ^ 2 := Iff.rfl

@[simp, grind =]
theorem hasQuadGradSecondMoment_iff {D : E → Measure Z} {g : E → Z → E} {θ_PS : E} {G B : ℝ} :
    HasQuadGradSecondMoment D g θ_PS G B ↔ 0 ≤ G ∧ 0 ≤ B ∧ ∀ θ_val : E,
      Integrable (fun z_val ↦ ‖g θ_val z_val‖ ^ 2) (D θ_val) ∧
      ∫ z_val, ‖g θ_val z_val‖ ^ 2 ∂(D θ_val) ≤ G ^ 2 + B ^ 2 * ‖θ_val - θ_PS‖ ^ 2 := Iff.rfl

private lemma integrable_grad_of_hasAffineGradVariance [NormedSpace ℝ E] {D : E → Measure Z}
    {g : E → Z → E} {σ₀ σ₁ : ℝ} (hvar : HasAffineGradVariance Set.univ D g σ₀ σ₁)
    (hg_sm : ∀ θ_val : E, StronglyMeasurable (g θ_val)) (θ₁ θ₂ : E)
    [IsProbabilityMeasure (D θ₂)] : Integrable (g θ₁) (D θ₂) := by
  let m : E := expectedGrad D g θ₁ θ₂
  have hlp : MemLp (fun z_val ↦ g θ₁ z_val - m) 2 (D θ₂) := (memLp_two_iff_integrable_sq_norm
    ((hg_sm θ₁).sub stronglyMeasurable_const).aestronglyMeasurable).mpr
      (hvar.2.2 θ₁ (mem_univ θ₁) θ₂ (mem_univ θ₂)).1
  exact ((hlp.integrable one_le_two).add (integrable_const m)).congr
    (ae_of_all _ fun _ ↦ sub_add_cancel _ _)

/-- **Derivation of `eq:gb_bound` (`main_arxiv.tex` lines 659–667)** from A2, A4, and A5 with
`G = σ₀` and `B = √(1 + σ₁²) * L * (1 + β)`. -/
theorem hasQuadGradSecondMoment_of_affineGradVariance [InnerProductSpace ℝ E] [CompleteSpace E]
    [PseudoMetricSpace Z] {D : E → Measure Z} {ℓ : E → Z → ℝ} {g : E → Z → E}
    {L ℓ_star σ₀ σ₁ β : ℝ} (hLip : HasLipschitzLossGrad Set.univ ℓ g L ℓ_star)
    (hvar : HasAffineGradVariance Set.univ D g σ₀ σ₁) (hW1 : IsW1SensitiveOn Set.univ D β)
    [∀ θ_val, IsProbabilityMeasure (D θ_val)] (hd : Measurable fun p : Z × Z ↦ edist p.1 p.2)
    {θ_PS : E} (hsps : IsStationaryPerformativeStable Set.univ D g θ_PS)
    (hg_sm : ∀ θ_val : E, StronglyMeasurable (g θ_val)) :
    HasQuadGradSecondMoment D g θ_PS σ₀ (Real.sqrt (1 + σ₁ ^ 2) * L * (1 + β)) := by
  have hint := fun θ₁ θ₂ ↦ integrable_grad_of_hasAffineGradVariance hvar hg_sm θ₁ θ₂
  have _ := hLip.nonneg; have _ := hW1.1
  exact ⟨hvar.1, by positivity, fun θ_val ↦
    ⟨(integral_norm_sq_grad_le_of_hasAffineGradVariance hvar (mem_univ θ_val) (mem_univ θ_val)
      (hint θ_val θ_val)).1, integral_norm_sq_grad_le_of_affineGradVariance_lipschitz hLip hvar
      hW1 hd hsps (fun x ↦ hint x x) (fun x ↦ hint θ_PS x) θ_val⟩⟩

private lemma integrable_grad_cross_of_quadGrowth [InnerProductSpace ℝ E] [PseudoMetricSpace Z]
    {D : E → Measure Z} {ℓ : E → Z → ℝ} {g : E → Z → E} {L ℓ_star G B : ℝ} {θ_PS : E}
    (hLip : HasLipschitzLossGrad Set.univ ℓ g L ℓ_star) (hgb : HasQuadGradSecondMoment D g θ_PS G B)
    (hg_sm : ∀ θ_val : E, StronglyMeasurable (g θ_val)) (θ₁ θ₂ : E)
    [IsProbabilityMeasure (D θ₂)] : Integrable (g θ₁) (D θ₂) := by
  have hlp2 := (memLp_two_iff_integrable_sq_norm (hg_sm θ₂).aestronglyMeasurable).mpr (hgb.2.2 θ₂).1
  refine ((hlp2.integrable one_le_two).norm.add (integrable_const (L * ‖θ₁ - θ₂‖))).mono'
    (hg_sm θ₁).aestronglyMeasurable (ae_of_all _ fun z_val ↦ ?_)
  have hlip := hLip.grad_sub_le (mem_univ θ₁) (mem_univ θ₂) z_val z_val
  simp only [dist_self, add_zero] at hlip
  have htri : ‖g θ₁ z_val‖ ≤ ‖g θ₁ z_val - g θ₂ z_val‖ + ‖g θ₂ z_val‖ := by
    simpa only [sub_add_cancel] using norm_add_le (g θ₁ z_val - g θ₂ z_val) (g θ₂ z_val)
  simp only [Pi.add_apply]; linarith

/-- **Appendix F `B₂` drift inner-product lower bound (`main_arxiv.tex` lines 1508–1520)**. -/
theorem dicesgd_stronglyConvex_drift_inner_ge [InnerProductSpace ℝ E] [PseudoMetricSpace Z]
    {D : E → Measure Z} {ℓ : E → Z → ℝ} {g : E → Z → E} {μ L ℓ_star β : ℝ}
    (hμ : IsExpectedStronglyConvex Set.univ D ℓ g μ)
    (hLip : HasLipschitzLossGrad Set.univ ℓ g L ℓ_star) (hW1 : IsW1SensitiveOn Set.univ D β)
    (hβL : L * β < μ) [∀ θ_val, IsProbabilityMeasure (D θ_val)]
    (hd : Measurable fun p : Z × Z ↦ edist p.1 p.2)
    (hint : ∀ θ₁ θ₂ : E, Integrable (g θ₁) (D θ₂)) (θ_val e_val θ_PS : E) (γ_t : ℝ) :
    let u : E := (θ_val - γ_t • e_val) - θ_PS
    ((μ - L * β) / 2) * ‖u‖ ^ 2 -
        (L ^ 2 * (1 + β) ^ 2 / (2 * (μ - L * β))) * γ_t ^ 2 * ‖e_val‖ ^ 2 ≤
      ⟪u, expectedGrad D g θ_val θ_val - expectedGrad D g θ_PS θ_PS⟫_ℝ := by
  intro u; set θ_tilde : E := θ_val - γ_t • e_val; set μ_tilde : ℝ := μ - L * β
  have hμt_pos : 0 < μ_tilde := sub_pos.mpr hβL
  have hsc : μ * ‖u‖ ^ 2 ≤ ⟪u, expectedGrad D g θ_tilde θ_PS - expectedGrad D g θ_PS θ_PS⟫_ℝ := by
    rw [real_inner_comm]; exact hμ.grad_inner_le (mem_univ θ_PS) (mem_univ θ_tilde) (mem_univ θ_PS)
  have hcont₁ : ‖expectedGrad D g θ_val θ_val - expectedGrad D g θ_tilde θ_tilde‖ ≤
      L * (1 + β) * |γ_t| * ‖e_val‖ := by
    have h1 := norm_expectedGrad_sub_le_of_assumptions hLip hW1 hd (mem_univ θ_val)
      (mem_univ θ_tilde) (mem_univ θ_val) (mem_univ θ_tilde) (hint θ_val θ_val)
      (hint θ_tilde θ_val) (hint θ_tilde θ_tilde)
    rw [show θ_val - θ_tilde = γ_t • e_val by dsimp only [θ_tilde]; abel,
      norm_smul, Real.norm_eq_abs] at h1; linarith
  have hcont₂ :
      ‖expectedGrad D g θ_tilde θ_tilde - expectedGrad D g θ_tilde θ_PS‖ ≤ L * β * ‖u‖ := by
    simpa only [sub_self, norm_zero, mul_zero, zero_add] using
      norm_expectedGrad_sub_le_of_assumptions hLip hW1 hd (mem_univ θ_tilde) (mem_univ θ_tilde)
        (mem_univ θ_tilde) (mem_univ θ_PS) (hint _ _) (hint _ _) (hint _ _)
  have hcs₁ := (abs_le.mp ((abs_real_inner_le_norm u _).trans
    (mul_le_mul_of_nonneg_left hcont₁ (norm_nonneg u)))).1
  have hcs₂ := (abs_le.mp ((abs_real_inner_le_norm u _).trans
    (mul_le_mul_of_nonneg_left hcont₂ (norm_nonneg u)))).1
  have hraw : μ_tilde * ‖u‖ ^ 2 - L * (1 + β) * |γ_t| * ‖u‖ * ‖e_val‖ ≤
      ⟪u, expectedGrad D g θ_val θ_val - expectedGrad D g θ_PS θ_PS⟫_ℝ := by
    rw [show expectedGrad D g θ_val θ_val - expectedGrad D g θ_PS θ_PS =
      (expectedGrad D g θ_tilde θ_PS - expectedGrad D g θ_PS θ_PS) +
        (expectedGrad D g θ_val θ_val - expectedGrad D g θ_tilde θ_tilde) +
        (expectedGrad D g θ_tilde θ_tilde - expectedGrad D g θ_tilde θ_PS) by abel,
      inner_add_right, inner_add_right]; dsimp only [μ_tilde]
    linarith [show ‖u‖ * (L * (1 + β) * |γ_t| * ‖e_val‖) = L * (1 + β) * |γ_t| * ‖u‖ * ‖e_val‖ by
      ring, show ‖u‖ * (L * β * ‖u‖) = L * β * ‖u‖ ^ 2 by ring]
  have hsq : 2 * μ_tilde * (L * (1 + β) * |γ_t| * ‖u‖ * ‖e_val‖) ≤
      μ_tilde ^ 2 * ‖u‖ ^ 2 + L ^ 2 * (1 + β) ^ 2 * γ_t ^ 2 * ‖e_val‖ ^ 2 := by
    nlinarith [sq_nonneg (μ_tilde * ‖u‖ - L * (1 + β) * |γ_t| * ‖e_val‖),
      show (L * (1 + β) * |γ_t| * ‖e_val‖) ^ 2 = L ^ 2 * (1 + β) ^ 2 * γ_t ^ 2 * ‖e_val‖ ^ 2 by
        rw [mul_pow, mul_pow, mul_pow, sq_abs]]
  linarith [((le_div_iff₀' (mul_pos zero_lt_two hμt_pos)).mpr hsq).trans_eq
    (show (μ_tilde ^ 2 * ‖u‖ ^ 2 + L ^ 2 * (1 + β) ^ 2 * γ_t ^ 2 * ‖e_val‖ ^ 2) / (2 * μ_tilde) =
      (μ_tilde / 2) * ‖u‖ ^ 2 + (L ^ 2 * (1 + β) ^ 2 / (2 * μ_tilde)) * γ_t ^ 2 * ‖e_val‖ ^ 2 by
      field_simp [hμt_pos.ne'])]

end GrowthAndDriftMonotonicity

private lemma norm_add_sq_le_two {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  linarith [norm_add_sq_real a b, norm_sub_sq_real a b, sq_nonneg ‖a - b‖]
private lemma norm_add_smul_sq_le_two {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) (r : ℝ) : ‖a + r • b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * r ^ 2 * ‖b‖ ^ 2 :=
  (norm_add_sq_le_two a (r • b)).trans_eq
    (by rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring)
private lemma integrable_inner_of_memLp_two {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P : Measure Ω} {u v : Ω → E}
    (hu : MemLp u 2 P) (hv : MemLp v 2 P) : Integrable (fun ω ↦ ⟪u ω, v ω⟫_ℝ) P := by
  refine ((hu.norm.integrable_sq.add hv.norm.integrable_sq).div_const 2).mono'
    (continuous_inner.comp_aestronglyMeasurable
      (hu.aestronglyMeasurable.prodMk hv.aestronglyMeasurable)) (ae_of_all _ fun ω ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  nlinarith [abs_real_inner_le_norm (u ω) (v ω), sq_nonneg (‖u ω‖ - ‖v ω‖)]
private lemma integral_add₃ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f₁ f₂ f₃ : Ω → ℝ}
    (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) :
    ∫ ω, (f₁ ω + f₂ ω + f₃ ω) ∂μ = ∫ ω, f₁ ω ∂μ + ∫ ω, f₂ ω ∂μ + ∫ ω, f₃ ω ∂μ := by
  rw [integral_add (f := fun ω ↦ f₁ ω + f₂ ω) (g := f₃) (h₁.add h₂) h₃,
    integral_add (f := f₁) (g := f₂) h₁ h₂]
private lemma integral_sub₃ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f₁ f₂ f₃ : Ω → ℝ}
    (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) :
    ∫ ω, (f₁ ω - f₂ ω - f₃ ω) ∂μ = ∫ ω, f₁ ω ∂μ - ∫ ω, f₂ ω ∂μ - ∫ ω, f₃ ω ∂μ := by
  rw [integral_sub (f := fun ω ↦ f₁ ω - f₂ ω) (g := f₃) (h₁.sub h₂) h₃,
    integral_sub (f := f₁) (g := f₂) h₁ h₂]

variable {d : ℕ} {Z Ω : Type*} [MeasurableSpace Z]
  {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
  {D : EuclideanSpace ℝ (Fin d) → Measure Z}
  {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)} {γ : ℕ → ℝ}
  {θ e : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {z : ℕ → Ω → Z}
  {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {θ_PS : EuclideanSpace ℝ (Fin d)}

private lemma memLp_two_sampleGrad_of_quadGrowth {C₁ C₂ σ_DP G B : ℝ}
    (hrun : IsDiceSGDRun ℱ P D g C₁ C₂ σ_DP γ θ e z ζ) (hgb : HasQuadGradSecondMoment D g θ_PS G B)
    (hg_sm : StronglyMeasurable (Function.uncurry g)) (t : ℕ) :
    MemLp (fun ω ↦ g (θ t ω) (z (t + 1) ω)) 2 P := by
  rcases hrun with ⟨_, hD_meas, hD_prob, hθ_ℱ, _, hθ_lp, _, hz_meas, _, _, _, hrect, _, _⟩
  have hθ_meas : Measurable (θ t) := (hθ_ℱ t).measurable.mono (ℱ.le t) le_rfl
  let μ_θ : Measure (EuclideanSpace ℝ (Fin d)) := P.map (θ t)
  have _ : IsProbabilityMeasure μ_θ :=
    (Measure.isProbabilityMeasure_map_iff hθ_meas.aemeasurable).mpr inferInstance
  let K : Kernel (EuclideanSpace ℝ (Fin d)) Z := { toFun := D, measurable' := hD_meas }
  have _ : IsMarkovKernel K := ⟨hD_prob⟩
  have hpair_meas : Measurable (fun ω ↦ (θ t ω, z (t + 1) ω)) := hθ_meas.prodMk (hz_meas t)
  have hlaw_eq : P.map (fun ω ↦ (θ t ω, z (t + 1) ω)) = μ_θ ⊗ₘ K :=
    Measure.ext_prod fun {B₀ A} hB₀ hA ↦ by
      have hKA : Measurable (fun x ↦ K x A) := (Measure.measurable_coe hA).comp K.measurable
      have h3 : ∫⁻ x in B₀, K x A ∂μ_θ = ∫⁻ ω in θ t ⁻¹' B₀, D (θ t ω) A ∂P := by
        rw [← lintegral_indicator hB₀, lintegral_map (hKA.indicator hB₀) hθ_meas,
          ← lintegral_indicator (hθ_meas hB₀)]; rfl
      rw [Measure.map_apply hpair_meas (hB₀.prod hA), Measure.compProd_apply_prod hB₀ hA, h3]
      exact hrect t (θ t ⁻¹' B₀) ((hθ_ℱ t).measurable hB₀) A hA
  have hcomp_sm : StronglyMeasurable (fun ω ↦ g (θ t ω) (z (t + 1) ω)) :=
    hg_sm.comp_measurable hpair_meas
  have hφ_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × Z ↦
      ENNReal.ofReal (‖g p.1 p.2‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp (hg_sm.measurable.norm.pow_const 2)
  have hl_eq : ∫⁻ ω, ENNReal.ofReal (‖g (θ t ω) (z (t + 1) ω)‖ ^ 2) ∂P =
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖g x y‖ ^ 2) ∂(K x) ∂μ_θ := by
    have hm := (lintegral_map hφ_meas hpair_meas (μ := P)).symm
    rwa [hlaw_eq, Measure.lintegral_compProd hφ_meas] at hm
  have hfiber_le : ∀ x, ∫⁻ y, ENNReal.ofReal (‖g x y‖ ^ 2) ∂(K x) ≤
      ENNReal.ofReal (G ^ 2 + B ^ 2 * ‖x - θ_PS‖ ^ 2) := fun x ↦ by
    have _ := hD_prob x; have hpt := hgb.2.2 x
    change ∫⁻ y, ENNReal.ofReal (‖g x y‖ ^ 2) ∂(D x) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal hpt.1 (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hpt.2
  let bound_fn : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ G ^ 2 + B ^ 2 * ‖x - θ_PS‖ ^ 2
  have hdom_int : Integrable (fun ω ↦ bound_fn (θ t ω)) P := (integrable_const (G ^ 2)).add
    (((hθ_lp t).sub (memLp_const θ_PS)).norm.integrable_sq.const_mul (B ^ 2))
  have hfin := (hl_eq ▸ lintegral_mono hfiber_le).trans_lt <|
    (lintegral_map (by fun_prop) hθ_meas).trans_lt <| (ofReal_integral_eq_lintegral_ofReal hdom_int
      (ae_of_all _ fun _ ↦ by dsimp only [bound_fn]; positivity)).symm.trans_lt
      ENNReal.ofReal_lt_top
  exact (memLp_two_iff_integrable_sq_norm hcomp_sm.aestronglyMeasurable).mpr
    ⟨(hcomp_sm.norm.pow 2).aestronglyMeasurable,
      by simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal (sq_nonneg _)] using hfin⟩

/-- **Actual-iterate mean-squared error bridge (`main_arxiv.tex` line 691)**:
`𝔼[‖θ t - θ_PS‖²] ≤ 2 𝔼[‖θ̃ t - θ_PS‖²] + 2 γ_t² M²` under `HasBoundedErrorSecondMoment`. -/
theorem dicesgd_stronglyConvex_param_mse_le {M C₁ C₂ σ_DP : ℝ}
    (hrun : IsDiceSGDRun ℱ P D g C₁ C₂ σ_DP γ θ e z ζ)
    (herr : HasBoundedErrorSecondMoment P e M) (θ_PS : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ∫ ω, ‖θ t ω - θ_PS‖ ^ 2 ∂P ≤
      2 * (∫ ω, ‖diceVirtualIter γ (θ · ω) (e · ω) t - θ_PS‖ ^ 2 ∂P) + 2 * γ t ^ 2 * M ^ 2 := by
  have hθ_lp := hrun.2.2.2.2.2.1 t; have he_lp := hrun.2.2.2.2.2.2.1 t
  have hu_int : Integrable (fun ω ↦ ‖diceVirtualIter γ (θ · ω) (e · ω) t - θ_PS‖ ^ 2) P :=
    (((hθ_lp.sub (he_lp.const_smul (γ t))).sub (memLp_const θ_PS)).norm).integrable_sq
  have hmono := integral_mono (f := fun ω ↦ ‖θ t ω - θ_PS‖ ^ 2)
    (g := fun ω ↦ 2 * ‖diceVirtualIter γ (θ · ω) (e · ω) t - θ_PS‖ ^ 2 + 2 * γ t ^ 2 * ‖e t ω‖ ^ 2)
    (((hθ_lp.sub (memLp_const θ_PS)).norm).integrable_sq)
    ((hu_int.const_mul 2).add ((herr.2 t).1.const_mul (2 * γ t ^ 2))) fun ω ↦ by
      dsimp only
      rw [show θ t ω - θ_PS = (diceVirtualIter γ (θ · ω) (e · ω) t - θ_PS) + γ t • e t ω by
        rw [diceVirtualIter_apply]; abel]
      exact norm_add_smul_sq_le_two _ _ _
  rw [integral_add (f := fun ω ↦ 2 * ‖diceVirtualIter γ (θ · ω) (e · ω) t - θ_PS‖ ^ 2)
      (g := fun ω ↦ 2 * γ t ^ 2 * ‖e t ω‖ ^ 2) (hu_int.const_mul 2) ((herr.2 t).1.const_mul _),
    integral_const_mul, integral_const_mul] at hmono
  linarith [mul_le_mul_of_nonneg_left (herr.2 t).2 (by positivity : 0 ≤ 2 * γ t ^ 2)]

variable [PseudoMetricSpace Z] {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}

/-- **Single-step strongly convex virtual-iterate recurrence for `DiceSGD` (Appendix F,
lines 1472–1564, repaired)** under `0 < γ (t + 1)` and `8 * B ^ 2 * γ (t + 1) ≤ μ - L * β`. -/
theorem dicesgd_stronglyConvex_step_le {μ L ℓ_star β G B M C₁ C₂ σ_DP : ℝ}
    (hrun : IsDiceSGDRun ℱ P D g C₁ C₂ σ_DP γ θ e z ζ)
    (hμ : IsExpectedStronglyConvex Set.univ D ℓ g μ)
    (hLip : HasLipschitzLossGrad Set.univ ℓ g L ℓ_star) (hW1 : IsW1SensitiveOn Set.univ D β)
    (hβL : L * β < μ) (hd : Measurable fun p : Z × Z ↦ edist p.1 p.2)
    (herr : HasBoundedErrorSecondMoment P e M)
    (hsps : IsStationaryPerformativeStable Set.univ D g θ_PS)
    (hgb : HasQuadGradSecondMoment D g θ_PS G B) (hg_sm : StronglyMeasurable (Function.uncurry g))
    {t : ℕ} (hγ_pos : 0 < γ (t + 1)) (hγ_B : 8 * B ^ 2 * γ (t + 1) ≤ μ - L * β) :
    ∫ ω, ‖diceVirtualIter γ (θ · ω) (e · ω) (t + 1) - θ_PS‖ ^ 2 ∂P ≤
      (1 - ((μ - L * β) / 4) * γ (t + 1)) *
          (∫ ω, ‖diceVirtualIter γ (θ · ω) (e · ω) t - θ_PS‖ ^ 2 ∂P) +
        2 * (G ^ 2 + (d : ℝ) * σ_DP ^ 2) * γ (t + 1) ^ 2 +
        (2 + 4 / ((μ - L * β) * γ (t + 1))) * (γ t - γ (t + 1)) ^ 2 * M ^ 2 +
        ((L ^ 2 * (1 + β) ^ 2 / (μ - L * β)) * γ t ^ 2 * γ (t + 1) +
          4 * B ^ 2 * γ t ^ 2 * γ (t + 1) ^ 2) * M ^ 2 := by
  have hg_lp := memLp_two_sampleGrad_of_quadGrowth hrun hgb hg_sm t
  rcases hrun with ⟨_, hD_meas, hD_prob, hθ_ℱ, he_ℱ, hθ_lp, he_lp, hz_meas, hζ_meas,
    hstep_θ, hstep_e, hrect, hζ_indep, hζ_law⟩
  set μ_tilde : ℝ := μ - L * β; have hμt_pos : 0 < μ_tilde := sub_pos.mpr hβL
  have hg_int_all : ∀ θ₁ θ₂, Integrable (g θ₁) (D θ₂) := fun θ₁ θ₂ ↦ by
    have _ := hD_prob θ₂; exact integrable_grad_cross_of_quadGrowth hLip hgb
      (fun _ ↦ hg_sm.comp_measurable (measurable_const.prodMk measurable_id)) θ₁ θ₂
  let u : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun k ω ↦ diceVirtualIter γ (θ · ω) (e · ω) k - θ_PS
  let g_step : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ g (θ t ω) (z (t + 1) ω)
  have hu_lp : ∀ k, MemLp (u k) 2 P := fun k ↦
    ((hθ_lp k).sub ((he_lp k).const_smul (γ k))).sub (memLp_const θ_PS)
  have hu_t_ℱ : StronglyMeasurable[ℱ t] (u t) :=
    ((hθ_ℱ t).sub ((he_ℱ t).const_smul (γ t))).sub stronglyMeasurable_const
  have hζ_lp : MemLp (ζ (t + 1)) 2 P := memLp_two_multivariateGaussianNoise (hζ_meas t) (hζ_law t)
  have hpt_expand : ∀ ω, ‖u (t + 1) ω‖ ^ 2 ≤
      (‖u t ω‖ ^ 2 + 2 * (γ t - γ (t + 1)) ^ 2 * ‖e t ω‖ ^ 2) +
        2 * γ (t + 1) ^ 2 * (‖g_step ω‖ ^ 2 + 2 * ⟪g_step ω, ζ (t + 1) ω⟫_ℝ + ‖ζ (t + 1) ω‖ ^ 2) +
        (2 * ⟪u t ω, (γ t - γ (t + 1)) • e t ω⟫_ℝ - 2 * γ (t + 1) * ⟪u t ω, g_step ω⟫_ℝ -
          2 * γ (t + 1) * ⟪u t ω, ζ (t + 1) ω⟫_ℝ) := fun ω ↦ by
    have hu_succ : u (t + 1) ω =
        u t ω + ((γ t - γ (t + 1)) • e t ω + -(γ (t + 1) • (ζ (t + 1) ω + g_step ω))) := by
      dsimp only [u, g_step]; rw [diceVirtualIter_apply, hstep_θ t ω, hstep_e t ω,
        diceVirtualIter_succ_eq, diceVirtualIter_apply]; abel
    have h2ab : ‖(γ t - γ (t + 1)) • e t ω + -(γ (t + 1) • (ζ (t + 1) ω + g_step ω))‖ ^ 2 ≤
        2 * (γ t - γ (t + 1)) ^ 2 * ‖e t ω‖ ^ 2 + 2 * γ (t + 1) ^ 2 *
          (‖g_step ω‖ ^ 2 + 2 * ⟪g_step ω, ζ (t + 1) ω⟫_ℝ + ‖ζ (t + 1) ω‖ ^ 2) := by
      refine (norm_add_sq_le_two _ _).trans_eq ?_
      rw [norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
        sq_abs, sq_abs, add_comm (ζ (t + 1) ω), norm_add_sq_real]
      ring
    rw [hu_succ, norm_add_sq_real, inner_add_right, inner_neg_right,
      real_inner_smul_right (x := u t ω) (r := γ (t + 1)), inner_add_right]; linarith
  have hint_ut_sq : Integrable (fun ω ↦ ‖u t ω‖ ^ 2) P := (hu_lp t).norm.integrable_sq
  have hint_ut1_sq : Integrable (fun ω ↦ ‖u (t + 1) ω‖ ^ 2) P := (hu_lp (t + 1)).norm.integrable_sq
  have hint_e_sq : Integrable (fun ω ↦ ‖e t ω‖ ^ 2) P := (herr.2 t).1
  have hint_g_sq : Integrable (fun ω ↦ ‖g_step ω‖ ^ 2) P := hg_lp.norm.integrable_sq
  have hint_ζ_sq : Integrable (fun ω ↦ ‖ζ (t + 1) ω‖ ^ 2) P := hζ_lp.norm.integrable_sq
  have hint_gζ : Integrable (fun ω ↦ ⟪g_step ω, ζ (t + 1) ω⟫_ℝ) P :=
    integrable_inner_of_memLp_two hg_lp hζ_lp
  have hint_ue : Integrable (fun ω ↦ ⟪u t ω, (γ t - γ (t + 1)) • e t ω⟫_ℝ) P :=
    integrable_inner_of_memLp_two (hu_lp t) ((he_lp t).const_smul (γ t - γ (t + 1)))
  have hint_ug : Integrable (fun ω ↦ ⟪u t ω, g_step ω⟫_ℝ) P :=
    integrable_inner_of_memLp_two (hu_lp t) hg_lp
  have hint_uζ : Integrable (fun ω ↦ ⟪u t ω, ζ (t + 1) ω⟫_ℝ) P :=
    integrable_inner_of_memLp_two (hu_lp t) hζ_lp
  have hm_sub : ℱ t ≤ ℱ t ⊔ MeasurableSpace.comap (z (t + 1)) inferInstance := le_sup_left
  have hm₁_sub : ℱ t ⊔ MeasurableSpace.comap (z (t + 1)) inferInstance ≤ mΩ :=
    sup_le (ℱ.le t) (hz_meas t).comap_le
  have hg_m₁ : StronglyMeasurable[ℱ t ⊔ MeasurableSpace.comap (z (t + 1)) inferInstance] g_step :=
    hg_sm.comp_measurable (((hθ_ℱ t).measurable.mono hm_sub le_rfl).prodMk
      ((Measurable.of_comap_le le_rfl).mono le_sup_right le_rfl))
  have hzero_gζ : ∫ ω, ⟪g_step ω, ζ (t + 1) ω⟫_ℝ ∂P = 0 := by
    rw [← integral_condExp hm₁_sub, integral_congr_ae (condExp_inner_noise_ae_eq_zero le_rfl
      hm₁_sub hg_m₁ (hg_lp.integrable one_le_two) (hζ_indep t) (hζ_law t))]; simp
  have hzero_uζ : ∫ ω, ⟪u t ω, ζ (t + 1) ω⟫_ℝ ∂P = 0 := by
    rw [← integral_condExp (ℱ.le t), integral_congr_ae (condExp_inner_noise_ae_eq_zero hm_sub
      hm₁_sub (hu_t_ℱ.mono hm_sub) ((hu_lp t).integrable one_le_two) (hζ_indep t) (hζ_law t))]; simp
  have hmean_ζ : ∫ ω, ‖ζ (t + 1) ω‖ ^ 2 ∂P = (d : ℝ) * σ_DP ^ 2 := by
    rw [← integral_condExp (ℱ.le t), integral_congr_ae (condExp_norm_sq_noise_ae_eq hm_sub hm₁_sub
      (hζ_meas t) (hζ_indep t) (hζ_law t)), integral_const, probReal_univ, one_smul]
  have hg_sq_le : ∫ ω, ‖g_step ω‖ ^ 2 ∂P ≤
      G ^ 2 + 2 * B ^ 2 * (∫ ω, ‖u t ω‖ ^ 2 ∂P) + 2 * B ^ 2 * γ t ^ 2 * M ^ 2 := by
    let φ_sq : EuclideanSpace ℝ (Fin d) × Z → ℝ := fun p ↦ ‖g p.1 p.2‖ ^ 2
    have hce := condExp_comp_eq_integral_of_condLaw (φ := φ_sq) (ℱ.le t) (hθ_ℱ t).measurable
      (hz_meas t) hD_meas hD_prob (hrect t) (hg_sm.norm.pow 2) hint_g_sq
    have htower := (integral_condExp (ℱ.le t)).symm.trans (integral_congr_ae hce)
    have hmono := integral_mono (f := fun ω ↦ ∫ y, φ_sq (θ t ω, y) ∂(D (θ t ω)))
      (g := fun ω ↦ G ^ 2 + 2 * B ^ 2 * ‖u t ω‖ ^ 2 + 2 * B ^ 2 * γ t ^ 2 * ‖e t ω‖ ^ 2)
      (integrable_condExp.congr hce)
      (((integrable_const (G ^ 2)).add (hint_ut_sq.const_mul (2 * B ^ 2))).add
        (hint_e_sq.const_mul (2 * B ^ 2 * γ t ^ 2))) fun ω ↦ by
      dsimp only [φ_sq]
      have h2 : ‖θ t ω - θ_PS‖ ^ 2 ≤ 2 * ‖u t ω‖ ^ 2 + 2 * γ t ^ 2 * ‖e t ω‖ ^ 2 := by
        rw [show θ t ω - θ_PS = u t ω + γ t • e t ω by
          dsimp only [u]; rw [diceVirtualIter_apply]; abel]
        exact norm_add_smul_sq_le_two _ _ _
      linarith [(hgb.2.2 (θ t ω)).2, mul_le_mul_of_nonneg_left h2 (sq_nonneg B)]
    rw [integral_add₃ (integrable_const _) (hint_ut_sq.const_mul _) (hint_e_sq.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul] at hmono
    linarith [htower, hmono,
      mul_le_mul_of_nonneg_left (herr.2 t).2 (by positivity : 0 ≤ 2 * B ^ 2 * γ t ^ 2)]
  have hB1_le : ∫ ω, 2 * ⟪u t ω, (γ t - γ (t + 1)) • e t ω⟫_ℝ ∂P ≤
      (μ_tilde / 4) * γ (t + 1) * (∫ ω, ‖u t ω‖ ^ 2 ∂P) +
        (4 / (μ_tilde * γ (t + 1))) * (γ t - γ (t + 1)) ^ 2 * M ^ 2 := by
    have hmono := integral_mono (f := fun ω ↦ 2 * ⟪u t ω, (γ t - γ (t + 1)) • e t ω⟫_ℝ)
      (g := fun ω ↦ ((μ_tilde / 4) * γ (t + 1)) * ‖u t ω‖ ^ 2 +
        ((4 / (μ_tilde * γ (t + 1))) * (γ t - γ (t + 1)) ^ 2) * ‖e t ω‖ ^ 2)
      (hint_ue.const_mul 2) ((hint_ut_sq.const_mul _).add (hint_e_sq.const_mul _)) fun ω ↦ by
        dsimp only; rw [real_inner_smul_right]
        have hcs : 2 * ((γ t - γ (t + 1)) * ⟪u t ω, e t ω⟫_ℝ) ≤
            2 * |γ t - γ (t + 1)| * ‖u t ω‖ * ‖e t ω‖ := by
          linarith [(le_abs_self ((γ t - γ (t + 1)) * ⟪u t ω, e t ω⟫_ℝ)).trans <|
            (abs_mul _ _).trans_le
              (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _))]
        let A : ℝ := μ_tilde * γ (t + 1); have hA_pos : 0 < A := mul_pos hμt_pos hγ_pos
        have hsq : A * (2 * |γ t - γ (t + 1)| * ‖u t ω‖ * ‖e t ω‖) ≤
            (A ^ 2 / 4) * ‖u t ω‖ ^ 2 + 4 * (γ t - γ (t + 1)) ^ 2 * ‖e t ω‖ ^ 2 := by
          nlinarith [sq_nonneg ((A / 2) * ‖u t ω‖ - 2 * |γ t - γ (t + 1)| * ‖e t ω‖),
            show (2 * |γ t - γ (t + 1)| * ‖e t ω‖) ^ 2 =
              4 * (γ t - γ (t + 1)) ^ 2 * ‖e t ω‖ ^ 2 by rw [mul_pow, mul_pow, sq_abs]; ring]
        refine hcs.trans (((le_div_iff₀' hA_pos).mpr hsq).trans_eq ?_)
        dsimp only [A]; field_simp [hμt_pos.ne', hγ_pos.ne']
    rw [integral_add (f := fun ω ↦ ((μ_tilde / 4) * γ (t + 1)) * ‖u t ω‖ ^ 2)
        (g := fun ω ↦ ((4 / (μ_tilde * γ (t + 1))) * (γ t - γ (t + 1)) ^ 2) * ‖e t ω‖ ^ 2)
        (hint_ut_sq.const_mul _) (hint_e_sq.const_mul _),
      integral_const_mul ((μ_tilde / 4) * γ (t + 1)),
      integral_const_mul ((4 / (μ_tilde * γ (t + 1))) * (γ t - γ (t + 1)) ^ 2)] at hmono
    exact hmono.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (herr.2 t).2 (by positivity)))
  have hB2_ge : (μ_tilde / 2) * (∫ ω, ‖u t ω‖ ^ 2 ∂P) -
      (L ^ 2 * (1 + β) ^ 2 / (2 * μ_tilde)) * γ t ^ 2 * M ^ 2 ≤ ∫ ω, ⟪u t ω, g_step ω⟫_ℝ ∂P := by
    let S_pair := EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
    let X_pair : Ω → S_pair := fun ω ↦ (u t ω, θ t ω)
    let φ_ug : S_pair × Z → ℝ := fun q ↦ ⟪q.1.1, g q.1.2 q.2⟫_ℝ
    have hφ_ug_sm : StronglyMeasurable φ_ug := (continuous_inner.measurable.comp
      ((measurable_fst.comp measurable_fst).prodMk (hg_sm.measurable.comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))).stronglyMeasurable
    have hce := condExp_comp_eq_integral_of_condLaw (φ := φ_ug) (κ := fun p : S_pair ↦ D p.2)
      (ℱ.le t) (hu_t_ℱ.measurable.prodMk (hθ_ℱ t).measurable) (hz_meas t)
      (hD_meas.comp measurable_snd) (fun p ↦ hD_prob p.2) (hrect t) hφ_ug_sm hint_ug
    have htower := (integral_condExp (ℱ.le t)).symm.trans (integral_congr_ae hce)
    have hsps_zero := ((isStationaryPerformativeStable_iff_expectedGrad univ D g θ_PS).mp hsps).2
    have hmono := integral_mono
      (f := fun ω ↦ (μ_tilde / 2) * ‖u t ω‖ ^ 2 -
        ((L ^ 2 * (1 + β) ^ 2 / (2 * μ_tilde)) * γ t ^ 2) * ‖e t ω‖ ^ 2)
      (g := fun ω ↦ ∫ y, φ_ug (X_pair ω, y) ∂(D (θ t ω)))
      ((hint_ut_sq.const_mul _).sub (hint_e_sq.const_mul _))
      (integrable_condExp.congr hce) fun ω ↦ by
        dsimp only; have _ := hD_prob (θ t ω)
        rw [show (fun y ↦ φ_ug (X_pair ω, y)) = fun y ↦ (innerSL ℝ (u t ω)) (g (θ t ω) y) from
            funext fun _ ↦ by simp [φ_ug, X_pair, innerSL_apply_apply],
          (innerSL ℝ (u t ω)).integral_comp_comm (hg_int_all (θ t ω) (θ t ω)),
          innerSL_apply_apply, ← expectedGrad_apply, ← sub_zero (expectedGrad D g (θ t ω) (θ t ω)),
          ← hsps_zero]
        exact dicesgd_stronglyConvex_drift_inner_ge hμ hLip hW1 hβL hd hg_int_all
          (θ t ω) (e t ω) θ_PS (γ t)
    rw [integral_sub (f := fun ω ↦ (μ_tilde / 2) * ‖u t ω‖ ^ 2)
        (g := fun ω ↦ ((L ^ 2 * (1 + β) ^ 2 / (2 * μ_tilde)) * γ t ^ 2) * ‖e t ω‖ ^ 2)
        (hint_ut_sq.const_mul _) (hint_e_sq.const_mul _),
      integral_const_mul (μ_tilde / 2),
      integral_const_mul ((L ^ 2 * (1 + β) ^ 2 / (2 * μ_tilde)) * γ t ^ 2)] at hmono
    linarith [htower, hmono, mul_le_mul_of_nonneg_left (herr.2 t).2
      (by positivity : 0 ≤ (L ^ 2 * (1 + β) ^ 2 / (2 * μ_tilde)) * γ t ^ 2)]
  have hint_p1 : Integrable (fun ω ↦ ‖u t ω‖ ^ 2 + 2 * (γ t - γ (t + 1)) ^ 2 * ‖e t ω‖ ^ 2) P :=
    hint_ut_sq.add (hint_e_sq.const_mul _)
  have hint_p2 : Integrable (fun ω ↦ 2 * γ (t + 1) ^ 2 *
      (‖g_step ω‖ ^ 2 + 2 * ⟪g_step ω, ζ (t + 1) ω⟫_ℝ + ‖ζ (t + 1) ω‖ ^ 2)) P :=
    ((hint_g_sq.add (hint_gζ.const_mul 2)).add hint_ζ_sq).const_mul _
  have hint_p3 : Integrable (fun ω ↦ 2 * ⟪u t ω, (γ t - γ (t + 1)) • e t ω⟫_ℝ -
      2 * γ (t + 1) * ⟪u t ω, g_step ω⟫_ℝ - 2 * γ (t + 1) * ⟪u t ω, ζ (t + 1) ω⟫_ℝ) P :=
    ((hint_ue.const_mul 2).sub (hint_ug.const_mul _)).sub (hint_uζ.const_mul _)
  have hmain_int := integral_mono (f := fun ω ↦ ‖u (t + 1) ω‖ ^ 2)
    (g := fun ω ↦ (‖u t ω‖ ^ 2 + 2 * (γ t - γ (t + 1)) ^ 2 * ‖e t ω‖ ^ 2) +
      2 * γ (t + 1) ^ 2 * (‖g_step ω‖ ^ 2 + 2 * ⟪g_step ω, ζ (t + 1) ω⟫_ℝ + ‖ζ (t + 1) ω‖ ^ 2) +
      (2 * ⟪u t ω, (γ t - γ (t + 1)) • e t ω⟫_ℝ - 2 * γ (t + 1) * ⟪u t ω, g_step ω⟫_ℝ -
        2 * γ (t + 1) * ⟪u t ω, ζ (t + 1) ω⟫_ℝ))
    hint_ut1_sq ((hint_p1.add hint_p2).add hint_p3) hpt_expand
  rw [integral_add₃ hint_p1 hint_p2 hint_p3,
    integral_add (f := fun ω ↦ ‖u t ω‖ ^ 2) (g := fun ω ↦ 2 * (γ t - γ (t + 1)) ^ 2 * ‖e t ω‖ ^ 2)
      hint_ut_sq (hint_e_sq.const_mul _),
    integral_const_mul (2 * (γ t - γ (t + 1)) ^ 2), integral_const_mul (2 * γ (t + 1) ^ 2),
    integral_add₃ hint_g_sq (hint_gζ.const_mul 2) hint_ζ_sq,
    integral_const_mul 2, hzero_gζ, mul_zero, add_zero, hmean_ζ,
    integral_sub₃ (hint_ue.const_mul 2) (hint_ug.const_mul _) (hint_uζ.const_mul _),
    integral_const_mul (2 * γ (t + 1)) (fun ω ↦ ⟪u t ω, g_step ω⟫_ℝ),
    integral_const_mul (2 * γ (t + 1)) (fun ω ↦ ⟪u t ω, ζ (t + 1) ω⟫_ℝ),
    hzero_uζ, mul_zero, sub_zero] at hmain_int
  have hB_ut := mul_le_mul_of_nonneg_right
    (show 4 * B ^ 2 * γ (t + 1) ^ 2 ≤ (μ_tilde / 2) * γ (t + 1) by
      linarith [mul_le_mul_of_nonneg_right hγ_B hγ_pos.le])
    (integral_nonneg (μ := P) fun ω ↦ sq_nonneg ‖u t ω‖)
  have hcancel : 2 * γ (t + 1) * ((L ^ 2 * (1 + β) ^ 2 / (2 * μ_tilde)) * γ t ^ 2 * M ^ 2) =
      (L ^ 2 * (1 + β) ^ 2 / μ_tilde) * γ t ^ 2 * γ (t + 1) * M ^ 2 := by field_simp [hμt_pos.ne']
  linarith [hmain_int, mul_le_mul_of_nonneg_left (herr.2 t).2
      (by positivity : 0 ≤ 2 * (γ t - γ (t + 1)) ^ 2),
    mul_le_mul_of_nonneg_left hg_sq_le (by positivity : 0 ≤ 2 * γ (t + 1) ^ 2),
    hB1_le, mul_le_mul_of_nonneg_left hB2_ge (by positivity : 0 ≤ 2 * γ (t + 1)), hB_ut, hcancel]

/-- **Repaired Strongly Convex `DiceSGD` Convergence (`thm:dicesgd`, `main_arxiv.tex`
lines 670–682 & Appendix F lines 1565–1583)**. -/
theorem dicesgd_stronglyConvex_virtual_mse_le {μ L ℓ_star β G B M b C₁ C₂ σ_DP : ℝ}
    (hrun : IsDiceSGDRun ℱ P D g C₁ C₂ σ_DP γ θ e z ζ)
    (hμ : IsExpectedStronglyConvex Set.univ D ℓ g μ)
    (hLip : HasLipschitzLossGrad Set.univ ℓ g L ℓ_star) (hW1 : IsW1SensitiveOn Set.univ D β)
    (hβL : L * β < μ) (hd : Measurable fun p : Z × Z ↦ edist p.1 p.2)
    (herr : HasBoundedErrorSecondMoment P e M)
    (hsps : IsStationaryPerformativeStable Set.univ D g θ_PS)
    (hgb : HasQuadGradSecondMoment D g θ_PS G B) (hg_sm : StronglyMeasurable (Function.uncurry g))
    (t : ℕ) (hγ_pos : ∀ j ∈ Finset.Icc 1 (t + 1), 0 < γ j)
    (hγ_cap : ∀ j ∈ Finset.Icc 1 (t + 1), γ j ≤ 4 / (μ - L * β))
    (hγ_B : ∀ j ∈ Finset.Icc 1 (t + 1), 8 * B ^ 2 * γ j ≤ μ - L * β)
    (hγ_diff : ∀ k ≤ t, 0 ≤ γ k - γ (k + 1) ∧ γ k - γ (k + 1) ≤ b * γ (k + 1) ^ 2)
    (hγ_ratio : ∀ p ∈ ({1, 2, 3} : Finset ℕ), ∀ k ≤ t,
      γ k ^ p ≤ (1 + ((μ - L * β) / 8) * γ (k + 1)) * γ (k + 1) ^ p) :
    ∫ ω, ‖diceVirtualIter γ (θ · ω) (e · ω) (t + 1) - θ_PS‖ ^ 2 ∂P ≤
      (∏ i ∈ Finset.Icc 1 (t + 1), (1 - ((μ - L * β) / 4) * γ i)) *
          (∫ ω, ‖diceVirtualIter γ (θ · ω) (e · ω) 0 - θ_PS‖ ^ 2 ∂P) +
        (16 * (G ^ 2 + (d : ℝ) * σ_DP ^ 2) / (μ - L * β)) * γ (t + 1) +
        ((12 * L ^ 2 * (1 + β) ^ 2 + 32 * b ^ 2) * M ^ 2 / (μ - L * β) ^ 2) * γ (t + 1) ^ 2 +
        (16 * (b ^ 2 + 3 * B ^ 2) * M ^ 2 / (μ - L * β)) * γ (t + 1) ^ 3 := by
  set μ_tilde : ℝ := μ - L * β; set a : ℝ := μ_tilde / 4
  have hμt_pos : 0 < μ_tilde := sub_pos.mpr hβL
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  let A₂ : ℝ := 2 * (G ^ 2 + (d : ℝ) * σ_DP ^ 2); let A₄ : ℝ := (2 * b ^ 2 + 6 * B ^ 2) * M ^ 2
  let A₃ : ℝ := ((3 * L ^ 2 * (1 + β) ^ 2 / 2 + 4 * b ^ 2) / μ_tilde) * M ^ 2
  let V : ℕ → ℝ := fun k ↦ ∫ ω, ‖diceVirtualIter γ (θ · ω) (e · ω) k - θ_PS‖ ^ 2 ∂P
  let U_tr : ℕ → ℝ := fun k ↦ if k ≤ t + 1 then V k else 0
  let q_tr : ℕ → ℝ := fun j ↦ if j ≤ t + 1 then 1 - a * γ j else 0
  let b_tr : ℕ → ℝ := fun j ↦ if j ≤ t + 1 then A₂ * γ j ^ 2 + A₃ * γ j ^ 3 + A₄ * γ j ^ 4 else 0
  have hq_nn : ∀ k, 0 ≤ q_tr (k + 1) := fun k ↦ by
    dsimp only [q_tr]; split_ifs with hk
    · have hmul := (le_div_iff₀' hμt_pos).mp (hγ_cap (k + 1) (Finset.mem_Icc.mpr ⟨by omega, hk⟩))
      dsimp only [a]; linarith
    · exact le_rfl
  have hstep_tr : ∀ k, U_tr (k + 1) ≤ q_tr (k + 1) * U_tr k + b_tr (k + 1) := fun k ↦ by
    dsimp only [U_tr, q_tr, b_tr]; split_ifs with hk1 hk0
    · have hk_le : k ≤ t := by omega
      have hj_mem : k + 1 ∈ Finset.Icc 1 (t + 1) := Finset.mem_Icc.mpr ⟨by omega, hk1⟩
      have hγj_pos : 0 < γ (k + 1) := hγ_pos (k + 1) hj_mem
      have hrec := dicesgd_stronglyConvex_step_le hrun hμ hLip hW1 hβL hd herr hsps hgb hg_sm
        hγj_pos (hγ_B (k + 1) hj_mem)
      have hdiff_sq : (γ k - γ (k + 1)) ^ 2 ≤ b ^ 2 * γ (k + 1) ^ 4 :=
        (pow_le_pow_left₀ (hγ_diff k hk_le).1 (hγ_diff k hk_le).2 2).trans_eq (by ring)
      have hrat2 : γ k ^ 2 ≤ (3 / 2 : ℝ) * γ (k + 1) ^ 2 := by
        have hm := (le_div_iff₀' hμt_pos).mp (hγ_cap (k + 1) hj_mem)
        exact (hγ_ratio 2 (by decide) k hk_le).trans
          (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
      have herr1 : (2 + 4 / (μ_tilde * γ (k + 1))) * (γ k - γ (k + 1)) ^ 2 * M ^ 2 ≤
          2 * b ^ 2 * M ^ 2 * γ (k + 1) ^ 4 + (4 * b ^ 2 * M ^ 2 / μ_tilde) * γ (k + 1) ^ 3 :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff_sq
          (by positivity : 0 ≤ 2 + 4 / (μ_tilde * γ (k + 1)))) (sq_nonneg M)).trans_eq
          (by field_simp [hμt_pos.ne', hγj_pos.ne'])
      have h1 : (L ^ 2 * (1 + β) ^ 2 / μ_tilde) * γ k ^ 2 * γ (k + 1) ≤
          (3 * L ^ 2 * (1 + β) ^ 2 / (2 * μ_tilde)) * γ (k + 1) ^ 3 :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrat2
          (by positivity : 0 ≤ L ^ 2 * (1 + β) ^ 2 / μ_tilde)) hγj_pos.le).trans_eq
          (by field_simp [hμt_pos.ne'])
      have h2 : 4 * B ^ 2 * γ k ^ 2 * γ (k + 1) ^ 2 ≤ 6 * B ^ 2 * γ (k + 1) ^ 4 := by
        linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrat2
          (by positivity : 0 ≤ 4 * B ^ 2)) (sq_nonneg (γ (k + 1)))]
      have herr2 := (mul_le_mul_of_nonneg_right (add_le_add h1 h2) (sq_nonneg M)).trans_eq (show
        ((3 * L ^ 2 * (1 + β) ^ 2 / (2 * μ_tilde)) * γ (k + 1) ^ 3 + 6 * B ^ 2 * γ (k + 1) ^ 4) *
          M ^ 2 = (3 * L ^ 2 * (1 + β) ^ 2 * M ^ 2 / (2 * μ_tilde)) * γ (k + 1) ^ 3 +
          6 * B ^ 2 * M ^ 2 * γ (k + 1) ^ 4 by ring)
      have hcomb : A₂ * γ (k + 1) ^ 2 + A₃ * γ (k + 1) ^ 3 + A₄ * γ (k + 1) ^ 4 =
          2 * (G ^ 2 + (d : ℝ) * σ_DP ^ 2) * γ (k + 1) ^ 2 +
            (2 * b ^ 2 * M ^ 2 * γ (k + 1) ^ 4 + (4 * b ^ 2 * M ^ 2 / μ_tilde) * γ (k + 1) ^ 3) +
            ((3 * L ^ 2 * (1 + β) ^ 2 * M ^ 2 / (2 * μ_tilde)) * γ (k + 1) ^ 3 +
              6 * B ^ 2 * M ^ 2 * γ (k + 1) ^ 4) := by
        dsimp only [A₂, A₃, A₄]; field_simp [hμt_pos.ne']; ring
      change V (k + 1) ≤ _ at hrec; dsimp only [a] at hrec ⊢; linarith
    · omega
    all_goals simp
  have hunroll := unroll_linear_recurrence_Icc hq_nn hstep_tr (t + 1)
  have hprod_eq : ∏ i ∈ Finset.Icc 1 (t + 1), q_tr i = ∏ i ∈ Finset.Icc 1 (t + 1), (1 - a * γ i) :=
    Finset.prod_congr rfl fun i hi ↦ by simp [q_tr, (Finset.mem_Icc.mp hi).2]
  have hsum_eq : ∑ j ∈ Finset.Icc 1 (t + 1), b_tr j * ∏ l ∈ Finset.Icc (j + 1) (t + 1), q_tr l =
      A₂ * (∑ j ∈ Finset.Icc 1 (t + 1), γ j ^ 2 * ∏ l ∈ Finset.Icc (j + 1) (t + 1), (1 - a * γ l)) +
        A₃ * (∑ j ∈ Finset.Icc 1 (t + 1),
          γ j ^ 3 * ∏ l ∈ Finset.Icc (j + 1) (t + 1), (1 - a * γ l)) +
        A₄ * (∑ j ∈ Finset.Icc 1 (t + 1),
          γ j ^ 4 * ∏ l ∈ Finset.Icc (j + 1) (t + 1), (1 - a * γ l)) := by
    rw [Finset.sum_congr rfl fun j hj ↦ show b_tr j * ∏ l ∈ Finset.Icc (j + 1) (t + 1), q_tr l =
        (A₂ * γ j ^ 2 + A₃ * γ j ^ 3 + A₄ * γ j ^ 4) *
          ∏ l ∈ Finset.Icc (j + 1) (t + 1), (1 - a * γ l) by
      rw [show b_tr j = A₂ * γ j ^ 2 + A₃ * γ j ^ 3 + A₄ * γ j ^ 4 by
        simp [b_tr, (Finset.mem_Icc.mp hj).2]]
      exact congrArg _ (Finset.prod_congr rfl fun l hl ↦ by simp [q_tr, (Finset.mem_Icc.mp hl).2])]
    simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [show U_tr (t + 1) = V (t + 1) by simp [U_tr], show U_tr 0 = V 0 by simp [U_tr],
    hprod_eq, hsum_eq] at hunroll
  have haux : ∀ p ∈ ({1, 2, 3} : Finset ℕ), ∑ j ∈ Finset.Icc 1 (t + 1),
      γ j ^ (p + 1) * ∏ l ∈ Finset.Icc (j + 1) (t + 1), (1 - a * γ l) ≤
      (8 / μ_tilde) * γ (t + 1) ^ p := fun p hp ↦ by
    have hp_ne : p ≠ 0 := by fin_cases hp <;> decide
    have h1a : 1 / a = 4 / μ_tilde := by dsimp only [a]; field_simp [hμt_pos.ne']
    refine (sum_step_pow_mul_prod_le (a := a) (γ := γ) (p := p) (t := t + 1) ha_pos
      (Nat.succ_le_succ (Nat.zero_le t)) (fun j hj ↦ (hγ_pos j hj).le)
      (fun j hj ↦ by simp only [hp_ne, ite_false, h1a]; exact hγ_cap j hj) fun j hj ↦ by
        rw [show a / 2 = μ_tilde / 8 by dsimp only [a]; ring]
        exact hγ_ratio p hp j (by simpa [Nat.add_sub_cancel] using (Finset.mem_Icc.mp hj).2))
      |>.trans_eq (by dsimp only [a]; field_simp [hμt_pos.ne']; ring)
  have hp1 := mul_le_mul_of_nonneg_left (haux 1 (by decide)) (by positivity : 0 ≤ A₂)
  have hp2 := mul_le_mul_of_nonneg_left (haux 2 (by decide)) (by positivity : 0 ≤ A₃)
  have hp3 := mul_le_mul_of_nonneg_left (haux 3 (by decide)) (by positivity : 0 ≤ A₄)
  simp only [Nat.reduceAdd, pow_one] at hp1 hp2 hp3
  have halg1 : A₂ * ((8 / μ_tilde) * γ (t + 1)) =
      (16 * (G ^ 2 + (d : ℝ) * σ_DP ^ 2) / μ_tilde) * γ (t + 1) := by dsimp only [A₂]; ring
  have halg2 : A₃ * ((8 / μ_tilde) * γ (t + 1) ^ 2) =
      ((12 * L ^ 2 * (1 + β) ^ 2 + 32 * b ^ 2) * M ^ 2 / μ_tilde ^ 2) * γ (t + 1) ^ 2 := by
    dsimp only [A₃]; field_simp [hμt_pos.ne']; ring
  have halg3 : A₄ * ((8 / μ_tilde) * γ (t + 1) ^ 3) =
      (16 * (b ^ 2 + 3 * B ^ 2) * M ^ 2 / μ_tilde) * γ (t + 1) ^ 3 := by dsimp only [A₄]; ring
  dsimp only [V, a, μ_tilde] at hunroll hp1 hp2 hp3 halg1 halg2 halg3 ⊢
  linarith [hunroll, hp1, hp2, hp3, halg1, halg2, halg3]

/-- **Strongly Convex `DiceSGD` Convergence directly from A1, A2, A4, A5, A8 (`thm:dicesgd`)**. -/
theorem dicesgd_stronglyConvex_virtual_mse_le_of_affineGradVariance
    {μ L ℓ_star σ₀ σ₁ β M b C₁ C₂ σ_DP : ℝ} (hrun : IsDiceSGDRun ℱ P D g C₁ C₂ σ_DP γ θ e z ζ)
    (hμ : IsExpectedStronglyConvex Set.univ D ℓ g μ)
    (hLip : HasLipschitzLossGrad Set.univ ℓ g L ℓ_star)
    (hvar : HasAffineGradVariance Set.univ D g σ₀ σ₁) (hW1 : IsW1SensitiveOn Set.univ D β)
    (hβL : L * β < μ) (hd : Measurable fun p : Z × Z ↦ edist p.1 p.2)
    (herr : HasBoundedErrorSecondMoment P e M) (hps : IsPerformativeStableOn Set.univ D ℓ θ_PS)
    (hg_sm : StronglyMeasurable (Function.uncurry g)) (t : ℕ)
    (hγ_pos : ∀ j ∈ Finset.Icc 1 (t + 1), 0 < γ j)
    (hγ_cap : ∀ j ∈ Finset.Icc 1 (t + 1), γ j ≤ 4 / (μ - L * β))
    (hγ_B : ∀ j ∈ Finset.Icc 1 (t + 1),
      8 * (1 + σ₁ ^ 2) * L ^ 2 * (1 + β) ^ 2 * γ j ≤ μ - L * β)
    (hγ_diff : ∀ k ≤ t, 0 ≤ γ k - γ (k + 1) ∧ γ k - γ (k + 1) ≤ b * γ (k + 1) ^ 2)
    (hγ_ratio : ∀ p ∈ ({1, 2, 3} : Finset ℕ), ∀ k ≤ t,
      γ k ^ p ≤ (1 + ((μ - L * β) / 8) * γ (k + 1)) * γ (k + 1) ^ p) :
    let B : ℝ := Real.sqrt (1 + σ₁ ^ 2) * L * (1 + β)
    ∫ ω, ‖diceVirtualIter γ (θ · ω) (e · ω) (t + 1) - θ_PS‖ ^ 2 ∂P ≤
      (∏ i ∈ Finset.Icc 1 (t + 1), (1 - ((μ - L * β) / 4) * γ i)) *
          (∫ ω, ‖diceVirtualIter γ (θ · ω) (e · ω) 0 - θ_PS‖ ^ 2 ∂P) +
        (16 * (σ₀ ^ 2 + (d : ℝ) * σ_DP ^ 2) / (μ - L * β)) * γ (t + 1) +
        ((12 * L ^ 2 * (1 + β) ^ 2 + 32 * b ^ 2) * M ^ 2 / (μ - L * β) ^ 2) * γ (t + 1) ^ 2 +
        (16 * (b ^ 2 + 3 * B ^ 2) * M ^ 2 / (μ - L * β)) * γ (t + 1) ^ 3 := by
  intro B; have _ : ∀ θ_val, IsProbabilityMeasure (D θ_val) := hrun.2.2.1
  have hsps := hps.isStationaryPerformativeStable_of_univ
    (hμ.hasFDerivAt (mem_univ θ_PS) (mem_univ θ_PS))
  have hgb : HasQuadGradSecondMoment D g θ_PS σ₀ B :=
    hasQuadGradSecondMoment_of_affineGradVariance hLip hvar hW1 hd hsps
      (fun _ ↦ hg_sm.comp_measurable (measurable_const.prodMk measurable_id))
  have hB_sq : B ^ 2 = (1 + σ₁ ^ 2) * L ^ 2 * (1 + β) ^ 2 := by
    dsimp only [B]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  exact dicesgd_stronglyConvex_virtual_mse_le hrun hμ hLip hW1 hβL hd herr hsps hgb hg_sm t
    hγ_pos hγ_cap (fun j hj ↦ by rw [hB_sq]; linarith [hγ_B j hj]) hγ_diff hγ_ratio

/-- **Harmonic Diminishing Step-Size Specialization (`main_arxiv.tex` lines 671 & 1546)** with
`b = 2 / a₀` for `γ k = a₀ / (a₁ + k)`. -/
theorem dicesgd_stronglyConvex_harmonic_le {μ L ℓ_star β G B M a₀ a₁ C₁ C₂ σ_DP : ℝ}
    (hrun : IsDiceSGDRun ℱ P D g C₁ C₂ σ_DP γ θ e z ζ)
    (hμ : IsExpectedStronglyConvex Set.univ D ℓ g μ)
    (hLip : HasLipschitzLossGrad Set.univ ℓ g L ℓ_star) (hW1 : IsW1SensitiveOn Set.univ D β)
    (hβL : L * β < μ) (hd : Measurable fun p : Z × Z ↦ edist p.1 p.2)
    (herr : HasBoundedErrorSecondMoment P e M)
    (hsps : IsStationaryPerformativeStable Set.univ D g θ_PS)
    (hgb : HasQuadGradSecondMoment D g θ_PS G B) (hg_sm : StronglyMeasurable (Function.uncurry g))
    (ha₀ : 60 / (μ - L * β) ≤ a₀)
    (ha₁ : max 1 (max ((μ - L * β) * a₀ / 4) (8 * B ^ 2 * a₀ / (μ - L * β))) ≤ a₁)
    (hγ_eq : ∀ k : ℕ, γ k = a₀ / (a₁ + (k : ℝ))) (t : ℕ) :
    ∫ ω, ‖diceVirtualIter γ (θ · ω) (e · ω) (t + 1) - θ_PS‖ ^ 2 ∂P ≤
      (∏ i ∈ Finset.Icc 1 (t + 1), (1 - ((μ - L * β) / 4) * γ i)) *
          (∫ ω, ‖diceVirtualIter γ (θ · ω) (e · ω) 0 - θ_PS‖ ^ 2 ∂P) +
        (16 * (G ^ 2 + (d : ℝ) * σ_DP ^ 2) / (μ - L * β)) * γ (t + 1) +
        ((12 * L ^ 2 * (1 + β) ^ 2 + 32 * (2 / a₀) ^ 2) * M ^ 2 / (μ - L * β) ^ 2) * γ (t + 1) ^ 2 +
        (16 * ((2 / a₀) ^ 2 + 3 * B ^ 2) * M ^ 2 / (μ - L * β)) * γ (t + 1) ^ 3 := by
  set μ_tilde : ℝ := μ - L * β; have hμt_pos : 0 < μ_tilde := sub_pos.mpr hβL
  have ha₀_pos : 0 < a₀ := (div_pos (by norm_num) hμt_pos).trans_le ha₀
  have hμa₀ : 60 ≤ μ_tilde * a₀ := (div_le_iff₀' hμt_pos).mp ha₀
  have ha₁_ge_cap : μ_tilde * a₀ / 4 ≤ a₁ := (le_max_left _ _).trans ((le_max_right _ _).trans ha₁)
  have ha₁_ge_B : 8 * B ^ 2 * a₀ / μ_tilde ≤ a₁ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ha₁)
  have ha₁_ge15 : 15 ≤ a₁ := by linarith
  refine dicesgd_stronglyConvex_virtual_mse_le hrun hμ hLip hW1 hβL hd herr hsps hgb hg_sm t
    (fun j _ ↦ ?_) (fun j _ ↦ ?_) (fun j _ ↦ ?_) (fun k _ ↦ ?_) (fun p hp k _ ↦ ?_)
  · rw [hγ_eq j]; exact div_pos ha₀_pos (by linarith [Nat.cast_nonneg (α := ℝ) j])
  · rw [hγ_eq j]; refine (div_le_div_of_nonneg_left ha₀_pos.le (by positivity)
      (ha₁_ge_cap.trans (le_add_of_nonneg_right (Nat.cast_nonneg j)))).trans_eq ?_
    change _ = 4 / μ_tilde; field_simp [hμt_pos.ne', ha₀_pos.ne']
  · have hs_pos : 0 < a₁ + (j : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j]
    rw [hγ_eq j, mul_div_assoc', div_le_iff₀ hs_pos]
    nlinarith [(div_le_iff₀' hμt_pos).mp ha₁_ge_B, Nat.cast_nonneg (α := ℝ) j]
  · let s : ℝ := a₁ + (k : ℝ)
    have ⟨hs_ge, hs_pos, hs1_pos⟩ : 15 ≤ s ∧ 0 < s ∧ 0 < s + 1 :=
      ⟨by dsimp only [s]; linarith [Nat.cast_nonneg (α := ℝ) k],
        by dsimp only [s]; linarith [Nat.cast_nonneg (α := ℝ) k],
        by dsimp only [s]; linarith [Nat.cast_nonneg (α := ℝ) k]⟩
    rw [hγ_eq k, show γ (k + 1) = a₀ / (s + 1) by
        rw [hγ_eq (k + 1)]; dsimp only [s]; push_cast; ring_nf,
      show a₀ / s - a₀ / (s + 1) = a₀ / (s * (s + 1)) by field_simp [hs_pos.ne', hs1_pos.ne']; ring]
    refine ⟨by positivity, ?_⟩
    rw [show (2 / a₀) * (a₀ / (s + 1)) ^ 2 = (2 * a₀) / (s + 1) ^ 2 by
        field_simp [ha₀_pos.ne', hs1_pos.ne'],
      div_le_div_iff₀ (mul_pos hs_pos hs1_pos) (sq_pos_of_pos hs1_pos)]
    linarith [mul_le_mul_of_nonneg_left (show (s + 1) ^ 2 ≤ 2 * (s * (s + 1)) by nlinarith)
      ha₀_pos.le]
  · let s : ℝ := a₁ + (k : ℝ)
    have ⟨hs_ge2, hs_pos, hs1_pos⟩ : 2 ≤ s ∧ 0 < s ∧ 0 < s + 1 :=
      ⟨by dsimp only [s]; linarith [Nat.cast_nonneg (α := ℝ) k],
        by dsimp only [s]; linarith [Nat.cast_nonneg (α := ℝ) k],
        by dsimp only [s]; linarith [Nat.cast_nonneg (α := ℝ) k]⟩
    rw [hγ_eq k, show γ (k + 1) = a₀ / (s + 1) by
      rw [hγ_eq (k + 1)]; dsimp only [s]; push_cast; ring_nf]
    have hpow_le : ((s + 1) / s) ^ p ≤ ((s + 1) / s) ^ 3 :=
      pow_le_pow_right₀ (by rw [le_div_iff₀ hs_pos]; linarith) (by fin_cases hp <;> decide)
    have hexp : ((s + 1) / s) ^ 3 - 1 = (3 * s ^ 2 + 3 * s + 1) / s ^ 3 := by
      field_simp [hs_pos.ne']; ring
    have hdiv1 : (3 * s ^ 2 + 3 * s + 1) / s ^ 3 ≤ 60 / (8 * (s + 1)) :=
      (div_le_div_iff₀ (pow_pos hs_pos 3) (by positivity)).mpr (by nlinarith [sq_nonneg (s - 2)])
    have hdiv2 : 60 / (8 * (s + 1)) ≤ (μ_tilde / 8) * (a₀ / (s + 1)) := by
      rw [div_mul_div_comm]; exact div_le_div_of_nonneg_right hμa₀ (by positivity)
    have hcube : ((s + 1) / s) ^ 3 ≤ 1 + (μ_tilde / 8) * (a₀ / (s + 1)) := by linarith
    have hmul := mul_le_mul_of_nonneg_right (hpow_le.trans hcube)
      (pow_nonneg (div_nonneg ha₀_pos.le hs1_pos.le) p)
    rwa [show ((s + 1) / s) ^ p * (a₀ / (s + 1)) ^ p = (a₀ / s) ^ p by
      rw [← mul_pow]; congr 1; field_simp [hs_pos.ne', hs1_pos.ne']] at hmul

/-- **Asymptotic unbiasedness of `DiceSGD` (`main_arxiv.tex` lines 691–693)**:
`𝔼[‖θ t - θ_PS‖²] → 0` as `t → ∞` under the harmonic step-size schedule. -/
theorem tendsto_dicesgd_stronglyConvex_harmonic_zero {μ L ℓ_star β G B M a₀ a₁ C₁ C₂ σ_DP : ℝ}
    (hrun : IsDiceSGDRun ℱ P D g C₁ C₂ σ_DP γ θ e z ζ)
    (hμ : IsExpectedStronglyConvex Set.univ D ℓ g μ)
    (hLip : HasLipschitzLossGrad Set.univ ℓ g L ℓ_star) (hW1 : IsW1SensitiveOn Set.univ D β)
    (hβL : L * β < μ) (hd : Measurable fun p : Z × Z ↦ edist p.1 p.2)
    (herr : HasBoundedErrorSecondMoment P e M)
    (hsps : IsStationaryPerformativeStable Set.univ D g θ_PS)
    (hgb : HasQuadGradSecondMoment D g θ_PS G B) (hg_sm : StronglyMeasurable (Function.uncurry g))
    (ha₀ : 60 / (μ - L * β) ≤ a₀)
    (ha₁ : max 1 (max ((μ - L * β) * a₀ / 4) (8 * B ^ 2 * a₀ / (μ - L * β))) ≤ a₁)
    (hγ_eq : ∀ k : ℕ, γ k = a₀ / (a₁ + (k : ℝ))) :
    Tendsto (fun t ↦ ∫ ω, ‖θ t ω - θ_PS‖ ^ 2 ∂P) atTop (𝓝 0) := by
  set μ_tilde : ℝ := μ - L * β; have hμt_pos : 0 < μ_tilde := sub_pos.mpr hβL
  have hμa₀ : 60 ≤ μ_tilde * a₀ := (div_le_iff₀' hμt_pos).mp ha₀
  have ha₁_ge_cap : μ_tilde * a₀ / 4 ≤ a₁ := (le_max_left _ _).trans ((le_max_right _ _).trans ha₁)
  have ha₁_pos : 0 < a₁ := by linarith
  have hprod_le :
      ∀ n : ℕ, ∏ i ∈ Finset.Icc 1 n, (1 - (μ_tilde / 4) * γ i) ≤ a₁ / (a₁ + (n : ℝ)) := by
    intro n; induction n with
    | zero => simp [div_self ha₁_pos.ne']
    | succ k ih =>
      rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.prod_insert (by simp), hγ_eq (k + 1)]
      have hden_pos : 0 < a₁ + ((k + 1 : ℕ) : ℝ) := by positivity
      have hk_pos : 0 < a₁ + (k : ℝ) := by positivity
      have hfac_le : 1 - (μ_tilde / 4) * (a₀ / (a₁ + ((k + 1 : ℕ) : ℝ))) ≤
          (a₁ + (k : ℝ)) / (a₁ + ((k + 1 : ℕ) : ℝ)) := by
        have hdiv : 1 / (a₁ + ((k + 1 : ℕ) : ℝ)) ≤
            (μ_tilde / 4) * (a₀ / (a₁ + ((k + 1 : ℕ) : ℝ))) := by
          rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by linarith) hden_pos.le
        linarith [show 1 - 1 / (a₁ + ((k + 1 : ℕ) : ℝ)) =
          (a₁ + (k : ℝ)) / (a₁ + ((k + 1 : ℕ) : ℝ)) by field_simp [hden_pos.ne']; push_cast; ring]
      have hprod_nn : 0 ≤ ∏ i ∈ Finset.Icc 1 k, (1 - (μ_tilde / 4) * γ i) :=
        Finset.prod_nonneg fun i _ ↦ by
          rw [hγ_eq i, mul_div_assoc']; exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr
            (by linarith [Nat.cast_nonneg (α := ℝ) i]))
      exact (mul_le_mul hfac_le ih hprod_nn (by positivity)).trans_eq
        (by field_simp [hk_pos.ne', hden_pos.ne'])
  have hinv_tendsto : Tendsto (fun t : ℕ ↦ 1 / (a₁ + ((t + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp
      (Filter.tendsto_atTop_add_const_left _ a₁
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
  have hγ_tendsto : Tendsto (fun t : ℕ ↦ γ (t + 1)) atTop (𝓝 0) := by
    simpa [show (fun t : ℕ ↦ γ (t + 1)) = fun t ↦ a₀ * (1 / (a₁ + ((t + 1 : ℕ) : ℝ))) from
      funext fun t ↦ by rw [hγ_eq (t + 1), mul_one_div]] using hinv_tendsto.const_mul a₀
  let U₀ : ℝ := ∫ ω, ‖diceVirtualIter γ (θ · ω) (e · ω) 0 - θ_PS‖ ^ 2 ∂P
  let K₁ : ℝ := 16 * (G ^ 2 + (d : ℝ) * σ_DP ^ 2) / μ_tilde
  let K₂ : ℝ := (12 * L ^ 2 * (1 + β) ^ 2 + 32 * (2 / a₀) ^ 2) * M ^ 2 / μ_tilde ^ 2
  let K₃ : ℝ := 16 * ((2 / a₀) ^ 2 + 3 * B ^ 2) * M ^ 2 / μ_tilde
  let upper : ℕ → ℝ := fun t ↦ 2 * ((a₁ * (1 / (a₁ + ((t + 1 : ℕ) : ℝ)))) * U₀ +
    K₁ * γ (t + 1) + K₂ * γ (t + 1) ^ 2 + K₃ * γ (t + 1) ^ 3) + 2 * γ (t + 1) ^ 2 * M ^ 2
  have hupper_tendsto : Tendsto upper atTop (𝓝 0) := by
    simpa [upper] using ((((((hinv_tendsto.const_mul a₁).mul_const U₀).add
      (hγ_tendsto.const_mul K₁)).add ((hγ_tendsto.pow 2).const_mul K₂)).add
      ((hγ_tendsto.pow 3).const_mul K₃)).const_mul 2).add
      (((hγ_tendsto.pow 2).const_mul 2).mul_const (M ^ 2))
  refine (tendsto_add_atTop_iff_nat 1).mp <|
    squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun t ↦ ?_) hupper_tendsto
  have hparam := dicesgd_stronglyConvex_param_mse_le hrun herr θ_PS (t + 1)
  have hvirt := dicesgd_stronglyConvex_harmonic_le hrun hμ hLip hW1 hβL hd herr hsps hgb hg_sm
    ha₀ ha₁ hγ_eq t
  have hU₀_nn : 0 ≤ U₀ := integral_nonneg fun _ ↦ sq_nonneg _
  have hp_bd := mul_le_mul_of_nonneg_right (hprod_le (t + 1)) hU₀_nn
  rw [(mul_one_div a₁ _).symm] at hp_bd; dsimp only [upper, U₀, K₁, K₂, K₃]; linarith

end Papers.arxiv_2404_10995
