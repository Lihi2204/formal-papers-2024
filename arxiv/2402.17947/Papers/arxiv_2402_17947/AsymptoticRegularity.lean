module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulo Firmino, Laurentiu Leustean,
   "Quantitative asymptotic regularity of the VAM iteration with error terms for m-accretive
   operators in Banach spaces", arXiv:2402.17947, https://arxiv.org/abs/2402.17947. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2402_17947.VAMeBounds

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Quantitative and Qualitative Asymptotic Regularity of VAMe and Inexact HPPA

This module formalizes under standard Lean axioms the quantitative rates of asymptotic
regularity, $(J^A_{\lambda_n})$-asymptotic regularity, and $J^A_{\lambda_m}$-asymptotic regularity,
together with their qualitative corollaries and inexact Halpern-type proximal point algorithm
(HPPA) specializations, for Paulo Firmino and Lauren\c{t}iu Leu\c{s}tean, *Quantitative asymptotic
regularity of the VAM iteration with error terms for $m$-accretive operators in Banach spaces*
(`arXiv:2402.17947v4`). All positive theorems work over an arbitrary real normed vector space `X`
without requiring completeness, applying automatically to every real Banach space.

## Main declarations

- **Rate combinators**: `vameChi`, `vameChi_def`, `vameChi_apply`, `vamePhi`, `vamePhi_def`,
  `vamePhi_apply`, `vamePsi`, `vamePsi_def`, `vamePsi_apply`, `vameTheta`, `vameTheta_def`,
  `vameTheta_apply`.
- **Quantitative asymptotic regularity of VAMe**: `isRateOfAsymptoticRegularity_vameIter`,
  `isRateOfAsymptoticRegularity_vameIter_star`,
  `isRateOfAsymptoticRegularity_vameIter_of_isH2Lambda_isH3Lambda`.
- **Quantitative $(J^A_{\lambda_n})$- and $J^A_{\lambda_m}$-asymptotic regularity of VAMe**:
  `isRateOfFamilyAsymptoticRegularity_vameIter_of_vameBoundSeq_le`,
  `isRateOfMapAsymptoticRegularity_vameIter_of_vameBoundSeq_le`,
  `isRateOfFamilyAsymptoticRegularity_vameIter_of_isH3Error`,
  `isRateOfMapAsymptoticRegularity_vameIter_of_isH3Error`,
  `isRateOfFamilyAsymptoticRegularity_vameIter`, `isRateOfMapAsymptoticRegularity_vameIter`.
- **Counterexample without summable error norms**:
  `exists_counterexample_vame_resolvent_rate_without_summable_error`.
- **Qualitative asymptotic regularity of VAMe**: `tendsto_norm_vameIter_sub_succ_zero`,
  `tendsto_norm_vameIter_sub_succ_zero_of_tendsto_sum_atTop`,
  `tendsto_norm_vameIter_sub_resolvent_zero`, `tendsto_norm_vameIter_sub_resolvent_const_zero`.
- **Inexact HPPA specializations**: `isRateOfAsymptoticRegularity_hppaIter`,
  `isRateOfAsymptoticRegularity_hppaIter_star`,
  `isRateOfAsymptoticRegularity_hppaIter_of_isH2Lambda_isH3Lambda`,
  `isRateOfFamilyAsymptoticRegularity_hppaIter_of_bound_le`,
  `isRateOfMapAsymptoticRegularity_hppaIter_of_bound_le`,
  `isRateOfFamilyAsymptoticRegularity_hppaIter_of_isH3Error`,
  `isRateOfMapAsymptoticRegularity_hppaIter_of_isH3Error`,
  `isRateOfFamilyAsymptoticRegularity_hppaIter`, `isRateOfMapAsymptoticRegularity_hppaIter`,
  `tendsto_norm_hppaIter_sub_succ_zero`, `tendsto_norm_hppaIter_sub_succ_zero_of_tendsto_sum_atTop`,
  `tendsto_norm_hppaIter_sub_resolvent_zero`, `tendsto_norm_hppaIter_sub_resolvent_const_zero`.

## Source correspondence

- Section 5, Theorem 5.1 (`\label{main-rate-as-reg-VAMe-1}`, `main.tex`, lines 477--543):
  `vameChi`, `vamePhi`, `isRateOfAsymptoticRegularity_vameIter`.
- Section 5, Remarks 5.2--5.3 (`\label{main-theorem-remark-1}`, `\label{main-theorem-remark-2}`,
  `main.tex`, lines 545--554): `isRateOfAsymptoticRegularity_vameIter_star`,
  `isRateOfAsymptoticRegularity_vameIter_of_isH2Lambda_isH3Lambda`.
- Section 5, Theorem 5.4 (`\label{main-rate-as-reg-VAMe-2}`, `main.tex`, lines 562--629):
  `vamePsi`, `vameTheta`, `isRateOfFamilyAsymptoticRegularity_vameIter_of_vameBoundSeq_le`,
  `isRateOfMapAsymptoticRegularity_vameIter_of_vameBoundSeq_le`,
  `isRateOfFamilyAsymptoticRegularity_vameIter_of_isH3Error`,
  `isRateOfMapAsymptoticRegularity_vameIter_of_isH3Error`,
  `isRateOfFamilyAsymptoticRegularity_vameIter`, `isRateOfMapAsymptoticRegularity_vameIter`,
  `exists_counterexample_vame_resolvent_rate_without_summable_error`.
- Section 5, Corollaries 5.5--5.6 (`\label{cor-as-reg-qualitative-1}`,
  `\label{cor-as-reg-qualitative-2}`, `main.tex`, lines 645--663):
  `tendsto_norm_vameIter_sub_succ_zero`, `tendsto_norm_vameIter_sub_succ_zero_of_tendsto_sum_atTop`,
  `tendsto_norm_vameIter_sub_resolvent_zero`, `tendsto_norm_vameIter_sub_resolvent_const_zero`.
- Subsection 5.2, inexact HPPA rates and qualitative corollaries (`main.tex`, lines 725--740):
  `isRateOfAsymptoticRegularity_hppaIter` through `tendsto_norm_hppaIter_sub_resolvent_const_zero`.
-/

@[expose] public section

open Filter Finset MonotoneOperator Set
open scoped Topology

namespace Papers.arxiv_2402_17947

/-! ### 1. Rate Combinators -/

section RateCombinators

/-- Combined series Cauchy modulus $\chi$ for the perturbation terms in the VAMe step recurrence:
$\chi(k) = \max\{\sigma_2(6 K_z (k + 1) - 1),\, \gamma_1(6 K_z (k + 1) - 1),\,
\theta_1(6 k + 5)\}$. -/
def vameChi (Kz : ℕ) (σ₂ γ₁ θ₁ : ℕ → ℕ) (k : ℕ) : ℕ :=
  max (max (σ₂ (6 * Kz * (k + 1) - 1)) (γ₁ (6 * Kz * (k + 1) - 1))) (θ₁ (6 * k + 5))

/-- Definitional unfolding of `vameChi`. -/
theorem vameChi_def (Kz : ℕ) (σ₂ γ₁ θ₁ : ℕ → ℕ) (k : ℕ) :
    vameChi Kz σ₂ γ₁ θ₁ k =
      max (max (σ₂ (6 * Kz * (k + 1) - 1)) (γ₁ (6 * Kz * (k + 1) - 1))) (θ₁ (6 * k + 5)) := rfl

/-- Evaluation rule for `vameChi`. -/
@[simp, grind =]
theorem vameChi_apply (Kz : ℕ) (σ₂ γ₁ θ₁ : ℕ → ℕ) (k : ℕ) :
    vameChi Kz σ₂ γ₁ θ₁ k =
      max (max (σ₂ (6 * Kz * (k + 1) - 1)) (γ₁ (6 * Kz * (k + 1) - 1))) (θ₁ (6 * k + 5)) := rfl

/-- Rate of asymptotic regularity $\Phi$ for the VAMe iteration:
$\Phi(k) = \sigma_1\!\left(\left\lceil \frac{\chi(2k + 1) + 1 +
\lceil \ln(4 K_z (k + 1)) \rceil}{1 - \alpha} \right\rceil + 1\right)$. -/
noncomputable def vamePhi (α : ℝ) (Kz : ℕ) (σ₁ χ : ℕ → ℕ) (k : ℕ) : ℕ :=
  σ₁ (Nat.ceil (((χ (2 * k + 1) + 1 +
    Nat.ceil (Real.log (4 * (Kz : ℝ) * ((k : ℝ) + 1))) : ℕ) : ℝ) / (1 - α)) + 1)

/-- Definitional unfolding of `vamePhi`. -/
theorem vamePhi_def (α : ℝ) (Kz : ℕ) (σ₁ χ : ℕ → ℕ) (k : ℕ) :
    vamePhi α Kz σ₁ χ k =
      σ₁ (Nat.ceil (((χ (2 * k + 1) + 1 +
        Nat.ceil (Real.log (4 * (Kz : ℝ) * ((k : ℝ) + 1))) : ℕ) : ℝ) / (1 - α)) + 1) := rfl

/-- Evaluation rule for `vamePhi`. -/
@[simp, grind =]
theorem vamePhi_apply (α : ℝ) (Kz : ℕ) (σ₁ χ : ℕ → ℕ) (k : ℕ) :
    vamePhi α Kz σ₁ χ k =
      σ₁ (Nat.ceil (((χ (2 * k + 1) + 1 +
        Nat.ceil (Real.log (4 * (Kz : ℝ) * ((k : ℝ) + 1))) : ℕ) : ℝ) / (1 - α)) + 1) := rfl

/-- Rate of $(J^A_{\lambda_n})$-asymptotic regularity $\Psi$ for the VAMe iteration:
$\Psi(k) = \max\{\sigma_3(6 K_z (k + 1) - 1),\, \Phi(3k + 2),\, \theta_2(3k + 2)\}$. -/
def vamePsi (Kz : ℕ) (σ₃ Φ θ₂ : ℕ → ℕ) (k : ℕ) : ℕ :=
  max (max (σ₃ (6 * Kz * (k + 1) - 1)) (Φ (3 * k + 2))) (θ₂ (3 * k + 2))

/-- Definitional unfolding of `vamePsi`. -/
theorem vamePsi_def (Kz : ℕ) (σ₃ Φ θ₂ : ℕ → ℕ) (k : ℕ) :
    vamePsi Kz σ₃ Φ θ₂ k =
      max (max (σ₃ (6 * Kz * (k + 1) - 1)) (Φ (3 * k + 2))) (θ₂ (3 * k + 2)) := rfl

/-- Evaluation rule for `vamePsi`. -/
@[simp, grind =]
theorem vamePsi_apply (Kz : ℕ) (σ₃ Φ θ₂ : ℕ → ℕ) (k : ℕ) :
    vamePsi Kz σ₃ Φ θ₂ k =
      max (max (σ₃ (6 * Kz * (k + 1) - 1)) (Φ (3 * k + 2))) (θ₂ (3 * k + 2)) := rfl

/-- Rate of $J^A_{\lambda_m}$-asymptotic regularity $\Theta_m$ derived from a rate $\Psi$ of
$(J^A_{\lambda_n})$-asymptotic regularity:
$\Theta_m(k) = \max\{N_\Lambda,\, \Psi(\Lambda_m \Lambda (k + 1) - 1),\, \Psi(2k + 1)\}$. -/
def vameTheta (NΛ Λ Λm : ℕ) (Ψ : ℕ → ℕ) (k : ℕ) : ℕ :=
  max (max NΛ (Ψ (Λm * Λ * (k + 1) - 1))) (Ψ (2 * k + 1))

/-- Definitional unfolding of `vameTheta`. -/
theorem vameTheta_def (NΛ Λ Λm : ℕ) (Ψ : ℕ → ℕ) (k : ℕ) :
    vameTheta NΛ Λ Λm Ψ k =
      max (max NΛ (Ψ (Λm * Λ * (k + 1) - 1))) (Ψ (2 * k + 1)) := rfl

/-- Evaluation rule for `vameTheta`. -/
@[simp, grind =]
theorem vameTheta_apply (NΛ Λ Λm : ℕ) (Ψ : ℕ → ℕ) (k : ℕ) :
    vameTheta NΛ Λ Λm Ψ k =
      max (max NΛ (Ψ (Λm * Λ * (k + 1) - 1))) (Ψ (2 * k + 1)) := rfl

end RateCombinators

/-! ### 2. Quantitative Asymptotic Regularity of VAMe -/

section MainAsymptoticRegularity

private lemma six_mul_sub_one_add_one {Kz : ℕ} (hKz_pos : 1 ≤ Kz) (k : ℕ) :
    (((6 * Kz * (k + 1) - 1 : ℕ) : ℝ) + 1) = 6 * (Kz : ℝ) * ((k : ℝ) + 1) := by
  have hpos : 1 ≤ 6 * Kz * (k + 1) := by nlinarith [Nat.le_add_left 1 k]
  have hcast : (((6 * Kz * (k + 1) - 1) + 1 : ℕ) : ℝ) = ((6 * Kz * (k + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hpos
  push_cast at hcast ⊢; exact hcast

private lemma isRateOfDivergence_scaled_shift {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    {αSeq : ℕ → ℝ} (hαSeq : ∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1) {σ₁ : ℕ → ℕ}
    (h1α : IsH1Alpha αSeq σ₁) :
    IsRateOfDivergence (fun n ↦ (1 - α) * αSeq (n + 1))
      (fun k ↦ σ₁ (Nat.ceil ((k : ℝ) / (1 - α)) + 1) - 1) := by
  rw [isRateOfDivergence_iff]; intro k
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα.2
  set Ck : ℕ := Nat.ceil ((k : ℝ) / (1 - α))
  set M : ℕ := σ₁ (Ck + 1)
  have hdiv_M := isH1Alpha_iff.mp h1α (Ck + 1)
  have hmono : ∑ i ∈ Finset.range (M + 1), αSeq i ≤
      ∑ i ∈ Finset.range ((M - 1) + 1 + 1), αSeq i :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.add_le_add_right (by omega : M ≤ (M - 1) + 1) 1))
      fun i _ _ ↦ (hαSeq i).1
  rw [Finset.sum_range_succ' αSeq ((M - 1) + 1)] at hmono
  have htail_ge : (Ck : ℝ) ≤ ∑ n ∈ Finset.range ((M - 1) + 1), αSeq (n + 1) := by
    push_cast at hdiv_M; linarith [(hαSeq 0).2]
  have hk_le : (k : ℝ) ≤ (1 - α) * (Ck : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left (Nat.le_ceil ((k : ℝ) / (1 - α))) h1α_pos.le
    rwa [mul_div_cancel₀ _ h1α_pos.ne'] at hm
  exact hk_le.trans
    ((mul_le_mul_of_nonneg_left htail_ge h1α_pos.le).trans_eq (Finset.mul_sum _ _ _))

private lemma isSeriesCauchyModulus_vameChi {X : Type*} [SeminormedAddCommGroup X]
    {αSeq : ℕ → ℝ} {σ₂ : ℕ → ℕ} (h2α : IsH2Alpha αSeq σ₂)
    {δLam : ℕ → ℝ} (hδ0 : ∀ n, 0 ≤ δLam n) {γ₁ : ℕ → ℕ} (h1lam : IsSeriesCauchyModulus δLam γ₁)
    {eSeq : ℕ → X} {θ₁ : ℕ → ℕ} (h1e : IsH1Error eSeq θ₁) {Kz : ℕ} (hKz_pos : 1 ≤ Kz) :
    IsSeriesCauchyModulus
      (fun n ↦ 2 * (Kz : ℝ) * (|αSeq (n + 1) - αSeq n| + δLam n) + ‖eSeq (n + 1) - eSeq n‖)
      (vameChi Kz σ₂ γ₁ θ₁) := by
  set c : ℕ → ℝ := fun n ↦
    2 * (Kz : ℝ) * (|αSeq (n + 1) - αSeq n| + δLam n) + ‖eSeq (n + 1) - eSeq n‖
  have hc0 : ∀ n, 0 ≤ c n := fun n ↦ by
    dsimp [c]; have := add_nonneg (abs_nonneg (αSeq (n + 1) - αSeq n)) (hδ0 n); positivity
  rw [isSeriesCauchyModulus_iff]; intro k n p hn
  have hsplit : ∑ i ∈ Finset.range (n + p + 1), c i - ∑ i ∈ Finset.range (n + 1), c i =
      ∑ i ∈ Finset.Icc (n + 1) (n + p), c i := by
    have h := Finset.sum_range_add_sum_Ico c (by omega : n + 1 ≤ n + p + 1)
    change ∑ i ∈ Finset.range (n + 1), c i + ∑ i ∈ Finset.Icc (n + 1) (n + p), c i =
      ∑ i ∈ Finset.range (n + p + 1), c i at h
    linarith
  rw [hsplit, abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ hc0 i)]
  have hn_max : max (σ₂ (6 * Kz * (k + 1) - 1)) (γ₁ (6 * Kz * (k + 1) - 1)) ≤ n :=
    (le_max_left _ _).trans hn
  have hn_σ₂ : σ₂ (6 * Kz * (k + 1) - 1) ≤ n := (le_max_left _ _).trans hn_max
  have hn_γ₁ : γ₁ (6 * Kz * (k + 1) - 1) ≤ n := (le_max_right _ _).trans hn_max
  have hn_θ₁ : θ₁ (6 * k + 5) ≤ n := (le_max_right _ _).trans hn
  have hKz_cast_pos : (0 : ℝ) < (Kz : ℝ) := by exact_mod_cast hKz_pos
  have hden6 := six_mul_sub_one_add_one hKz_pos k
  have hα_sum : 2 * (Kz : ℝ) * ∑ i ∈ Finset.Icc (n + 1) (n + p), |αSeq (i + 1) - αSeq i| ≤
      1 / (3 * ((k : ℝ) + 1)) := by
    rw [Finset.sum_congr rfl fun i _ ↦ abs_sub_comm (αSeq (i + 1)) (αSeq i)]
    have hb := h2α.sum_Icc_le hn_σ₂ p; rw [hden6] at hb
    exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by field_simp; ring)
  have hlam_sum : 2 * (Kz : ℝ) * ∑ i ∈ Finset.Icc (n + 1) (n + p), δLam i ≤
      1 / (3 * ((k : ℝ) + 1)) := by
    have hb := sum_Icc_le_of_isSeriesCauchyModulus hδ0 h1lam hn_γ₁ p; rw [hden6] at hb
    exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by field_simp; ring)
  have he_sum : ∑ i ∈ Finset.Icc (n + 1) (n + p), ‖eSeq (i + 1) - eSeq i‖ ≤
      1 / (3 * ((k : ℝ) + 1)) := by
    have htri : ∑ i ∈ Finset.Icc (n + 1) (n + p), ‖eSeq (i + 1) - eSeq i‖ ≤
        (∑ i ∈ Finset.Icc (n + 1) (n + p), ‖eSeq (i + 1)‖) +
          ∑ i ∈ Finset.Icc (n + 1) (n + p), ‖eSeq i‖ := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun i _ ↦ norm_sub_le _ _
    have hshift : ∑ i ∈ Finset.Icc (n + 1) (n + p), ‖eSeq (i + 1)‖ =
        ∑ j ∈ Finset.Icc ((n + 1) + 1) ((n + 1) + p), ‖eSeq j‖ := by
      refine Finset.sum_bij (fun i _ ↦ i + 1) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ by omega)
        (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
      · rw [Finset.mem_Icc] at hi ⊢; omega
      · rw [Finset.mem_Icc] at hj; exact ⟨j - 1, Finset.mem_Icc.mpr (by omega), by omega⟩
    have he1 := h1e.sum_Icc_le hn_θ₁ p
    have he2 := h1e.sum_Icc_le (hn_θ₁.trans (Nat.le_succ n)) p
    have hden_e : (((6 * k + 5 : ℕ) : ℝ) + 1) = 6 * ((k : ℝ) + 1) := by push_cast; ring
    rw [hden_e] at he1 he2
    linarith [htri, hshift, show 1 / (6 * ((k : ℝ) + 1)) + 1 / (6 * ((k : ℝ) + 1)) =
      1 / (3 * ((k : ℝ) + 1)) by field_simp; ring]
  have hexpand : ∑ i ∈ Finset.Icc (n + 1) (n + p), c i =
      2 * (Kz : ℝ) * (∑ i ∈ Finset.Icc (n + 1) (n + p), |αSeq (i + 1) - αSeq i|) +
        2 * (Kz : ℝ) * (∑ i ∈ Finset.Icc (n + 1) (n + p), δLam i) +
        ∑ i ∈ Finset.Icc (n + 1) (n + p), ‖eSeq (i + 1) - eSeq i‖ := by
    dsimp [c]; simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  linarith [show 1 / (3 * ((k : ℝ) + 1)) + 1 / (3 * ((k : ℝ) + 1)) +
    1 / (3 * ((k : ℝ) + 1)) = 1 / ((k : ℝ) + 1) by field_simp; ring]

private lemma two_le_ceil_log_four_mul {Kz : ℕ} (hKz_pos : 1 ≤ Kz) (k : ℕ) :
    2 ≤ Nat.ceil (Real.log (4 * (Kz : ℝ) * ((k : ℝ) + 1))) := by
  have hexp4 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
  have hKz1 : (1 : ℝ) ≤ (Kz : ℝ) := by exact_mod_cast hKz_pos
  have hge4 : (4 : ℝ) ≤ 4 * (Kz : ℝ) * ((k : ℝ) + 1) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hlog_gt1 : ((1 : ℕ) : ℝ) < Real.log (4 * (Kz : ℝ) * ((k : ℝ) + 1)) := by
    rw [Nat.cast_one]; exact (Real.lt_log_iff_exp_lt (by linarith)).mpr (hexp4.trans_le hge4)
  have hlt := Nat.lt_ceil.mpr hlog_gt1
  omega

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem isRateOfAsymptoticRegularity_vameIter_core {A : X → Set X} (hA : IsMAccretive A)
    {f : X → X} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (hf : ∀ u v : X, ‖f u - f v‖ ≤ α * ‖u - v‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1) (hlam : ∀ n, 0 < lamSeq n)
    {σ₁ σ₂ γ₁ θ₁ : ℕ → ℕ} (h1α : IsH1Alpha αSeq σ₁) (h2α : IsH2Alpha αSeq σ₂)
    {δLam : ℕ → ℝ} (hδ0 : ∀ n, 0 ≤ δLam n) (h1lam : IsSeriesCauchyModulus δLam γ₁)
    {eSeq : ℕ → X} (h1e : IsH1Error eSeq θ₁) {x z : X} (hz : z ∈ zeroSet A)
    {Kz : ℕ} (hKz_pos : 1 ≤ Kz)
    (hKz : max ‖x - z‖ (‖f z - z‖ / (1 - α)) +
      (Nat.ceil (∑ i ∈ Finset.range (θ₁ 0 + 1), ‖eSeq i‖) : ℝ) + 1 ≤ (Kz : ℝ))
    (hstep : ∀ n,
      ‖vameIter A f αSeq lamSeq eSeq x (n + 2) - vameIter A f αSeq lamSeq eSeq x (n + 1)‖ ≤
        (1 - (1 - α) * αSeq (n + 1)) *
            ‖vameIter A f αSeq lamSeq eSeq x (n + 1) - vameIter A f αSeq lamSeq eSeq x n‖ +
          (2 * (Kz : ℝ) * (|αSeq (n + 1) - αSeq n| + δLam n) + ‖eSeq (n + 1) - eSeq n‖)) :
    IsRateOfAsymptoticRegularity (vameIter A f αSeq lamSeq eSeq x)
      (vamePhi α Kz σ₁ (vameChi Kz σ₂ γ₁ θ₁)) := by
  set y := vameIter A f αSeq lamSeq eSeq x
  set θ : ℕ → ℕ := fun k ↦ σ₁ (Nat.ceil ((k : ℝ) / (1 - α)) + 1) - 1
  set χ : ℕ → ℕ := vameChi Kz σ₂ γ₁ θ₁
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα.2
  have h1α_le : 1 - α ≤ 1 := by linarith [hα.1]
  have ha_mem : ∀ n, (1 - α) * αSeq (n + 1) ∈ Set.Icc (0 : ℝ) 1 := fun n ↦
    ⟨mul_nonneg h1α_pos.le (hαSeq (n + 1)).1,
      (mul_le_mul h1α_le (hαSeq (n + 1)).2 (hαSeq (n + 1)).1 zero_le_one).trans_eq (one_mul 1)⟩
  have hc0 : ∀ n, 0 ≤ 2 * (Kz : ℝ) * (|αSeq (n + 1) - αSeq n| + δLam n) +
      ‖eSeq (n + 1) - eSeq n‖ := fun n ↦ by
    have := add_nonneg (abs_nonneg (αSeq (n + 1) - αSeq n)) (hδ0 n); positivity
  have hsL : ∀ n, ‖y (n + 1) - y n‖ ≤ ((2 * Kz : ℕ) : ℝ) := fun n ↦ by
    push_cast; exact norm_vameIter_succ_sub_le_of_vameBoundSeq_le hA hα hf hαSeq hlam eSeq x hz
      (vameBoundSeq_le_of_isH1Error h1e hKz) n
  have hxu := isRateOfConvergence_xu_additive (by omega : 1 ≤ 2 * Kz) ha_mem hc0
    (fun _ ↦ norm_nonneg _) hsL (isRateOfDivergence_scaled_shift hα hαSeq h1α)
    (isSeriesCauchyModulus_vameChi h2α hδ0 h1lam h1e hKz_pos) hstep
  have hrate_eq : (fun k ↦
      θ (χ (2 * k + 1) + 1 + Nat.ceil (Real.log (2 * ((2 * Kz : ℕ) : ℝ) * ((k : ℝ) + 1)))) + 1) =
      vamePhi α Kz σ₁ χ := by
    ext k
    rw [show 2 * ((2 * Kz : ℕ) : ℝ) * ((k : ℝ) + 1) = 4 * (Kz : ℝ) * ((k : ℝ) + 1) by
      push_cast; ring]
    set P : ℕ := χ (2 * k + 1) + 1 + Nat.ceil (Real.log (4 * (Kz : ℝ) * ((k : ℝ) + 1)))
    set Q : ℕ := Nat.ceil ((P : ℝ) / (1 - α)) + 1
    change (σ₁ Q - 1) + 1 = σ₁ Q
    have hP_ge3 : 3 ≤ P := by have := two_le_ceil_log_four_mul hKz_pos k; dsimp [P]; omega
    have hP_le_ceil : P ≤ Nat.ceil ((P : ℝ) / (1 - α)) := by
      have hP_div : (P : ℝ) ≤ (P : ℝ) / (1 - α) := by
        rw [le_div_iff₀ h1α_pos]; nlinarith [show (0 : ℝ) ≤ (P : ℝ) by positivity]
      exact Nat.cast_le.mp (hP_div.trans (Nat.le_ceil _))
    have hQ_ge4 : 4 ≤ Q := by dsimp [Q]; omega
    have := sub_two_le_of_isRateOfDivergence hαSeq h1α Q; omega
  rw [hrate_eq] at hxu; rw [isRateOfAsymptoticRegularity_norm_iff]; intro k n hn
  have hs := isRateOfConvergence_iff.mp hxu k n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hs; rwa [norm_sub_rev]

/-- Quantitative asymptotic regularity of the VAMe iteration under `(H1α_n)`, `(H2α_n)`,
`(H1λ_n)`, and `(H1e_n)`: for any $z \in \mathrm{zer} A$ and $K_z \ge 1$ bounding
$\max\{\|x - z\|, \|f(z) - z\| / (1 - \alpha)\} + \lceil \sum_{i=0}^{\theta_1(0)} \|e_i\| \rceil +
1$, `vamePhi α Kz σ₁ (vameChi Kz σ₂ γ₁ θ₁)` is a rate of asymptotic regularity of
`vameIter A f αSeq lamSeq eSeq x`. -/
theorem isRateOfAsymptoticRegularity_vameIter {A : X → Set X} (hA : IsMAccretive A)
    {f : X → X} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (hf : ∀ u v : X, ‖f u - f v‖ ≤ α * ‖u - v‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1) (hlam : ∀ n, 0 < lamSeq n)
    {σ₁ σ₂ γ₁ θ₁ : ℕ → ℕ} (h1α : IsH1Alpha αSeq σ₁) (h2α : IsH2Alpha αSeq σ₂)
    (h1lam : IsH1Lambda lamSeq γ₁) {eSeq : ℕ → X} (h1e : IsH1Error eSeq θ₁)
    {x z : X} (hz : z ∈ zeroSet A) {Kz : ℕ} (hKz_pos : 1 ≤ Kz)
    (hKz : max ‖x - z‖ (‖f z - z‖ / (1 - α)) +
      (Nat.ceil (∑ i ∈ Finset.range (θ₁ 0 + 1), ‖eSeq i‖) : ℝ) + 1 ≤ (Kz : ℝ)) :
    IsRateOfAsymptoticRegularity (vameIter A f αSeq lamSeq eSeq x)
      (vamePhi α Kz σ₁ (vameChi Kz σ₂ γ₁ θ₁)) :=
  isRateOfAsymptoticRegularity_vameIter_core hA hα hf hαSeq hlam h1α h2α (fun _ ↦ abs_nonneg _)
    h1lam h1e hz hKz_pos hKz
    (norm_vameIter_add_two_sub_add_one_le_of_vameBoundSeq_le_simple hA hα hf hαSeq hlam eSeq x hz
      (vameBoundSeq_le_of_isH1Error h1e hKz))

/-- Dual-stepsize variant of quantitative asymptotic regularity for VAMe replacing `(H1λ_n)` with
`(H1λ_n^*)` (`∑ |1 - λ_n / λ_{n+1}| < ∞` with series Cauchy modulus `γ₁Star`). -/
theorem isRateOfAsymptoticRegularity_vameIter_star {A : X → Set X} (hA : IsMAccretive A)
    {f : X → X} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (hf : ∀ u v : X, ‖f u - f v‖ ≤ α * ‖u - v‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1) (hlam : ∀ n, 0 < lamSeq n)
    {σ₁ σ₂ γ₁Star θ₁ : ℕ → ℕ} (h1α : IsH1Alpha αSeq σ₁) (h2α : IsH2Alpha αSeq σ₂)
    (h1lam : IsH1StarLambda lamSeq γ₁Star) {eSeq : ℕ → X} (h1e : IsH1Error eSeq θ₁)
    {x z : X} (hz : z ∈ zeroSet A) {Kz : ℕ} (hKz_pos : 1 ≤ Kz)
    (hKz : max ‖x - z‖ (‖f z - z‖ / (1 - α)) +
      (Nat.ceil (∑ i ∈ Finset.range (θ₁ 0 + 1), ‖eSeq i‖) : ℝ) + 1 ≤ (Kz : ℝ)) :
    IsRateOfAsymptoticRegularity (vameIter A f αSeq lamSeq eSeq x)
      (vamePhi α Kz σ₁ (vameChi Kz σ₂ γ₁Star θ₁)) :=
  isRateOfAsymptoticRegularity_vameIter_core hA hα hf hαSeq hlam h1α h2α (fun _ ↦ abs_nonneg _)
    h1lam h1e hz hKz_pos hKz
    (norm_vameIter_add_two_sub_add_one_star_le_of_vameBoundSeq_le_simple hA hα hf hαSeq hlam
      eSeq x hz (vameBoundSeq_le_of_isH1Error h1e hKz))

/-- Quantitative asymptotic regularity of the VAMe iteration under `(H2λ_n)` and `(H3λ_n)` in
place of `(H1λ_n)`, using the induced modulus `k ↦ max NΛ (γ₃ (Λ * (k + 1) - 1))`. -/
theorem isRateOfAsymptoticRegularity_vameIter_of_isH2Lambda_isH3Lambda
    {A : X → Set X} (hA : IsMAccretive A) {f : X → X} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : X, ‖f u - f v‖ ≤ α * ‖u - v‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1) (hlam : ∀ n, 0 < lamSeq n)
    {σ₁ σ₂ γ₃ θ₁ : ℕ → ℕ} {Λ NΛ : ℕ} (h1α : IsH1Alpha αSeq σ₁) (h2α : IsH2Alpha αSeq σ₂)
    (h2lam : IsH2Lambda lamSeq Λ NΛ) (h3lam : IsH3Lambda lamSeq γ₃)
    {eSeq : ℕ → X} (h1e : IsH1Error eSeq θ₁) {x z : X} (hz : z ∈ zeroSet A)
    {Kz : ℕ} (hKz_pos : 1 ≤ Kz)
    (hKz : max ‖x - z‖ (‖f z - z‖ / (1 - α)) +
      (Nat.ceil (∑ i ∈ Finset.range (θ₁ 0 + 1), ‖eSeq i‖) : ℝ) + 1 ≤ (Kz : ℝ)) :
    IsRateOfAsymptoticRegularity (vameIter A f αSeq lamSeq eSeq x)
      (vamePhi α Kz σ₁ (vameChi Kz σ₂ (fun k ↦ max NΛ (γ₃ (Λ * (k + 1) - 1))) θ₁)) :=
  isRateOfAsymptoticRegularity_vameIter hA hα hf hαSeq hlam h1α h2α
    (h2lam.isH1Lambda h3lam) h1e hz hKz_pos hKz

end MainAsymptoticRegularity

/-! ### 3. Quantitative `(J^A_{λ_n})`- and `J^A_{λ_m}`-Asymptotic Regularity of VAMe -/

section ResolventAsymptoticRegularity

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma isRateOfMapAsymptoticRegularity_resolvent_of_family
    {A : X → Set X} (hA : IsMAccretive A) {lamSeq : ℕ → ℝ} (hlam : ∀ n, 0 < lamSeq n)
    {Λ NΛ : ℕ} (h2lam : IsH2Lambda lamSeq Λ NΛ) {y : ℕ → X} {Ψ : ℕ → ℕ}
    (hΨ : IsRateOfFamilyAsymptoticRegularity (fun n ↦ resolvent A (lamSeq n)) y Ψ)
    {m Λm : ℕ} (hΛm_pos : 1 ≤ Λm) (hΛm : lamSeq m ≤ (Λm : ℝ)) :
    IsRateOfMapAsymptoticRegularity (resolvent A (lamSeq m)) y (vameTheta NΛ Λ Λm Ψ) := by
  rw [isRateOfMapAsymptoticRegularity_norm_iff]; intro k n hn
  have hn_max : max NΛ (Ψ (Λm * Λ * (k + 1) - 1)) ≤ n := (le_max_left _ _).trans hn
  have hn_NΛ : NΛ ≤ n := (le_max_left _ _).trans hn_max
  have hn_Ψ1 : Ψ (Λm * Λ * (k + 1) - 1) ≤ n := (le_max_right _ _).trans hn_max
  have hn_Ψ2 : Ψ (2 * k + 1) ≤ n := (le_max_right _ _).trans hn
  set Jn := resolvent A (lamSeq n) (y n)
  set Jm := resolvent A (lamSeq m) (y n)
  have hpert : ‖y n - Jm‖ ≤ (|lamSeq n - lamSeq m| / lamSeq n + 1) * ‖y n - Jn‖ := by
    have htri : ‖Jm - y n‖ ≤ ‖Jm - Jn‖ + ‖Jn - y n‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    have hJ := mAccretive_norm_resolvent_sub_le hA (hlam n) (hlam m) (y n)
    rw [show |1 - lamSeq m / lamSeq n| = |lamSeq n - lamSeq m| / lamSeq n by
      rw [show 1 - lamSeq m / lamSeq n = (lamSeq n - lamSeq m) / lamSeq n by
        field_simp [(hlam n).ne'], abs_div, abs_of_pos (hlam n)]] at hJ
    rw [norm_sub_rev (y n) Jm, norm_sub_rev (y n) Jn]; linarith
  rcases le_or_gt (lamSeq n) (lamSeq m) with hle | hlt
  · have habs : |lamSeq n - lamSeq m| / lamSeq n + 1 = lamSeq m / lamSeq n := by
      rw [abs_of_nonpos (sub_nonpos.mpr hle)]; field_simp [(hlam n).ne']; ring
    have hΛ_pos : (0 : ℝ) < (Λ : ℝ) := by exact_mod_cast h2lam.1
    have hinv_le : (lamSeq n)⁻¹ ≤ (Λ : ℝ) :=
      (inv_le_comm₀ (hlam n) hΛ_pos).mpr (by simpa only [one_div] using h2lam.2 n hn_NΛ)
    have hquot_le : lamSeq m / lamSeq n ≤ (Λm : ℝ) * (Λ : ℝ) := by
      rw [div_eq_mul_inv]; exact mul_le_mul hΛm hinv_le (inv_nonneg.mpr (hlam n).le) (by positivity)
    have hpos_prod := Nat.mul_pos (Nat.mul_pos hΛm_pos h2lam.1) (Nat.succ_pos k)
    have hden : (((Λm * Λ * (k + 1) - 1 : ℕ) : ℝ) + 1) =
        (Λm : ℝ) * (Λ : ℝ) * ((k : ℝ) + 1) := by
      have hcast : (((Λm * Λ * (k + 1) - 1) + 1 : ℕ) : ℝ) = ((Λm * Λ * (k + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hpos_prod
      push_cast at hcast ⊢; exact hcast
    have hJn_le := isRateOfFamilyAsymptoticRegularity_norm_iff.mp hΨ (Λm * Λ * (k + 1) - 1) n hn_Ψ1
    rw [hden] at hJn_le; rw [habs] at hpert
    have hΛm_cast_pos : (0 : ℝ) < (Λm : ℝ) := by exact_mod_cast hΛm_pos
    exact hpert.trans ((mul_le_mul hquot_le hJn_le (norm_nonneg _) (by positivity)).trans_eq
      (by field_simp))
  · have habs : |lamSeq n - lamSeq m| / lamSeq n + 1 = 2 - lamSeq m / lamSeq n := by
      rw [abs_of_nonneg (sub_nonneg.mpr hlt.le)]; field_simp [(hlam n).ne']; ring
    have hcoef_le : 2 - lamSeq m / lamSeq n ≤ 2 := by linarith [div_pos (hlam m) (hlam n)]
    have hJn_le := isRateOfFamilyAsymptoticRegularity_norm_iff.mp hΨ (2 * k + 1) n hn_Ψ2
    rw [show (((2 * k + 1 : ℕ) : ℝ) + 1) = 2 * ((k : ℝ) + 1) by push_cast; ring] at hJn_le
    rw [habs] at hpert
    exact hpert.trans ((mul_le_mul hcoef_le hJn_le (norm_nonneg _) (by positivity)).trans_eq
      (by field_simp))

/-- Uniform-bound form of quantitative $(J^A_{\lambda_n})$-asymptotic regularity for VAMe: if
$\Phi$ is a rate of asymptotic regularity of $(x_n)$, `(H2e_n)` and `(H3α_n)` hold,
$z \in \mathrm{zer} A$, $K_z \ge 1$, and $K_{z,n} \le K_z$ for all $n \in \mathbb{N}$, then
`vamePsi Kz σ₃ Φ θ₂` is a rate of $(J^A_{\lambda_n})$-asymptotic regularity of $(x_n)$. -/
theorem isRateOfFamilyAsymptoticRegularity_vameIter_of_vameBoundSeq_le
    {A : X → Set X} (hA : IsMAccretive A) {f : X → X} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : X, ‖f u - f v‖ ≤ α * ‖u - v‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1) (hlam : ∀ n, 0 < lamSeq n)
    {eSeq : ℕ → X} {x : X} {Φ θ₂ σ₃ : ℕ → ℕ}
    (hΦ : IsRateOfAsymptoticRegularity (vameIter A f αSeq lamSeq eSeq x) Φ)
    (h2e : IsH2Error eSeq θ₂) (h3α : IsH3Alpha αSeq σ₃)
    {z : X} (hz : z ∈ zeroSet A) {Kz : ℕ} (hKz_pos : 1 ≤ Kz)
    (hK : ∀ n, vameBoundSeq α f eSeq x z n ≤ (Kz : ℝ)) :
    IsRateOfFamilyAsymptoticRegularity (fun n ↦ resolvent A (lamSeq n))
      (vameIter A f αSeq lamSeq eSeq x) (vamePsi Kz σ₃ Φ θ₂) := by
  rw [isRateOfFamilyAsymptoticRegularity_norm_iff]; intro k n hn
  set y := vameIter A f αSeq lamSeq eSeq x
  set Jn := resolvent A (lamSeq n) (y n)
  have hn_max : max (σ₃ (6 * Kz * (k + 1) - 1)) (Φ (3 * k + 2)) ≤ n := (le_max_left _ _).trans hn
  have hn_σ₃ : σ₃ (6 * Kz * (k + 1) - 1) ≤ n := (le_max_left _ _).trans hn_max
  have hn_Φ : Φ (3 * k + 2) ≤ n := (le_max_right _ _).trans hn_max
  have hn_θ₂ : θ₂ (3 * k + 2) ≤ n := (le_max_right _ _).trans hn
  have hstep1 := norm_resolvent_vameIter_sub_succ_le (lamSeq := lamSeq) A f hαSeq eSeq x n
  have hJf := (norm_resolvent_vameIter_sub_self_and_apply_le_of_vameBoundSeq_le
    hA hα hf hαSeq hlam eSeq x hz hK n n).2
  have htri : ‖y n - Jn‖ ≤ 2 * (Kz : ℝ) * αSeq n + ‖y n - y (n + 1)‖ + ‖eSeq n‖ := by
    have ht := norm_sub_le_norm_sub_add_norm_sub Jn (y (n + 1)) (y n)
    have hm := mul_le_mul_of_nonneg_left hJf (hαSeq n).1
    rw [norm_sub_rev (y n) Jn, norm_sub_rev (y n) (y (n + 1))]; linarith
  have hKz_cast_pos : (0 : ℝ) < (Kz : ℝ) := by exact_mod_cast hKz_pos
  have hα_le : 2 * (Kz : ℝ) * αSeq n ≤ 1 / (3 * ((k : ℝ) + 1)) := by
    have ha := (le_abs_self (αSeq n)).trans (isH3Alpha_iff.mp h3α _ n hn_σ₃)
    rw [six_mul_sub_one_add_one hKz_pos k] at ha
    exact (mul_le_mul_of_nonneg_left ha (by positivity)).trans_eq (by field_simp; ring)
  have hden3 : (((3 * k + 2 : ℕ) : ℝ) + 1) = 3 * ((k : ℝ) + 1) := by push_cast; ring
  have hΦ_le := isRateOfAsymptoticRegularity_norm_iff.mp hΦ (3 * k + 2) n hn_Φ
  have he_le := isH2Error_iff.mp h2e (3 * k + 2) n hn_θ₂
  rw [hden3] at hΦ_le he_le
  linarith [show 1 / (3 * ((k : ℝ) + 1)) + 1 / (3 * ((k : ℝ) + 1)) +
    1 / (3 * ((k : ℝ) + 1)) = 1 / ((k : ℝ) + 1) by field_simp; ring]

/-- Uniform-bound form of quantitative $J^A_{\lambda_m}$-asymptotic regularity for VAMe: under the
hypotheses of `isRateOfFamilyAsymptoticRegularity_vameIter_of_vameBoundSeq_le` together with
`(H2λ_n)` and $\lambda_m \le \Lambda_m$ ($\Lambda_m \ge 1$),
`vameTheta NΛ Λ Λm (vamePsi Kz σ₃ Φ θ₂)` is a rate of $J^A_{\lambda_m}$-asymptotic regularity of
$(x_n)$. -/
theorem isRateOfMapAsymptoticRegularity_vameIter_of_vameBoundSeq_le
    {A : X → Set X} (hA : IsMAccretive A) {f : X → X} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : X, ‖f u - f v‖ ≤ α * ‖u - v‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1) (hlam : ∀ n, 0 < lamSeq n)
    {eSeq : ℕ → X} {x : X} {Φ θ₂ σ₃ : ℕ → ℕ} {Λ NΛ : ℕ}
    (hΦ : IsRateOfAsymptoticRegularity (vameIter A f αSeq lamSeq eSeq x) Φ)
    (h2e : IsH2Error eSeq θ₂) (h3α : IsH3Alpha αSeq σ₃) (h2lam : IsH2Lambda lamSeq Λ NΛ)
    {z : X} (hz : z ∈ zeroSet A) {Kz : ℕ} (hKz_pos : 1 ≤ Kz)
    (hK : ∀ n, vameBoundSeq α f eSeq x z n ≤ (Kz : ℝ))
    {m Λm : ℕ} (hΛm_pos : 1 ≤ Λm) (hΛm : lamSeq m ≤ (Λm : ℝ)) :
    IsRateOfMapAsymptoticRegularity (resolvent A (lamSeq m))
      (vameIter A f αSeq lamSeq eSeq x) (vameTheta NΛ Λ Λm (vamePsi Kz σ₃ Φ θ₂)) :=
  isRateOfMapAsymptoticRegularity_resolvent_of_family hA hlam h2lam
    (isRateOfFamilyAsymptoticRegularity_vameIter_of_vameBoundSeq_le hA hα hf hαSeq hlam
      hΦ h2e h3α hz hKz_pos hK) hΛm_pos hΛm

/-- `(H3e_n)` form of quantitative $(J^A_{\lambda_n})$-asymptotic regularity for VAMe: if `(H3e_n)`
holds with bound $E$ and $\max\{\|x - z\|, \|f(z) - z\| / (1 - \alpha)\} + E \le K_z$, then
`vamePsi Kz σ₃ Φ θ₂` is a rate of $(J^A_{\lambda_n})$-asymptotic regularity of $(x_n)$. -/
theorem isRateOfFamilyAsymptoticRegularity_vameIter_of_isH3Error
    {A : X → Set X} (hA : IsMAccretive A) {f : X → X} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : X, ‖f u - f v‖ ≤ α * ‖u - v‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1) (hlam : ∀ n, 0 < lamSeq n)
    {eSeq : ℕ → X} {x : X} {Φ θ₂ σ₃ : ℕ → ℕ} {E Kz : ℕ}
    (hΦ : IsRateOfAsymptoticRegularity (vameIter A f αSeq lamSeq eSeq x) Φ)
    (h2e : IsH2Error eSeq θ₂) (h3e : IsH3Error eSeq E) (h3α : IsH3Alpha αSeq σ₃)
    {z : X} (hz : z ∈ zeroSet A)
    (hKz : max ‖x - z‖ (‖f z - z‖ / (1 - α)) + (E : ℝ) ≤ (Kz : ℝ)) :
    IsRateOfFamilyAsymptoticRegularity (fun n ↦ resolvent A (lamSeq n))
      (vameIter A f αSeq lamSeq eSeq x) (vamePsi Kz σ₃ Φ θ₂) := by
  have hE1 : (1 : ℝ) ≤ (E : ℝ) := by exact_mod_cast h3e.1
  have hmax0 : 0 ≤ max ‖x - z‖ (‖f z - z‖ / (1 - α)) := (norm_nonneg _).trans (le_max_left _ _)
  exact isRateOfFamilyAsymptoticRegularity_vameIter_of_vameBoundSeq_le hA hα hf hαSeq hlam hΦ h2e
    h3α hz (by exact_mod_cast (by linarith : (1 : ℝ) ≤ (Kz : ℝ)))
    (vameBoundSeq_le_of_isH3Error h3e hKz)

/-- `(H3e_n)` form of quantitative $J^A_{\lambda_m}$-asymptotic regularity for VAMe. -/
theorem isRateOfMapAsymptoticRegularity_vameIter_of_isH3Error
    {A : X → Set X} (hA : IsMAccretive A) {f : X → X} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : X, ‖f u - f v‖ ≤ α * ‖u - v‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1) (hlam : ∀ n, 0 < lamSeq n)
    {eSeq : ℕ → X} {x : X} {Φ θ₂ σ₃ : ℕ → ℕ} {E Kz Λ NΛ : ℕ}
    (hΦ : IsRateOfAsymptoticRegularity (vameIter A f αSeq lamSeq eSeq x) Φ)
    (h2e : IsH2Error eSeq θ₂) (h3e : IsH3Error eSeq E) (h3α : IsH3Alpha αSeq σ₃)
    (h2lam : IsH2Lambda lamSeq Λ NΛ) {z : X} (hz : z ∈ zeroSet A)
    (hKz : max ‖x - z‖ (‖f z - z‖ / (1 - α)) + (E : ℝ) ≤ (Kz : ℝ))
    {m Λm : ℕ} (hΛm_pos : 1 ≤ Λm) (hΛm : lamSeq m ≤ (Λm : ℝ)) :
    IsRateOfMapAsymptoticRegularity (resolvent A (lamSeq m))
      (vameIter A f αSeq lamSeq eSeq x) (vameTheta NΛ Λ Λm (vamePsi Kz σ₃ Φ θ₂)) :=
  isRateOfMapAsymptoticRegularity_resolvent_of_family hA hlam h2lam
    (isRateOfFamilyAsymptoticRegularity_vameIter_of_isH3Error hA hα hf hαSeq hlam
      hΦ h2e h3e h3α hz hKz) hΛm_pos hΛm

/-- `(H1e_n)` form of quantitative $(J^A_{\lambda_n})$-asymptotic regularity for VAMe with $K_z$
bounding $\max\{\|x - z\|, \|f(z) - z\| / (1 - \alpha)\} + \lceil \sum_{i=0}^{\theta_1(0)} \|e_i\|
\rceil + 1$ while retaining an arbitrary `(H2e_n)` modulus $\theta_2$ in `vamePsi Kz σ₃ Φ θ₂`. -/
theorem isRateOfFamilyAsymptoticRegularity_vameIter
    {A : X → Set X} (hA : IsMAccretive A) {f : X → X} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : X, ‖f u - f v‖ ≤ α * ‖u - v‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1) (hlam : ∀ n, 0 < lamSeq n)
    {eSeq : ℕ → X} {x : X} {Φ θ₁ θ₂ σ₃ : ℕ → ℕ} {Kz : ℕ}
    (hΦ : IsRateOfAsymptoticRegularity (vameIter A f αSeq lamSeq eSeq x) Φ)
    (h1e : IsH1Error eSeq θ₁) (h2e : IsH2Error eSeq θ₂) (h3α : IsH3Alpha αSeq σ₃)
    {z : X} (hz : z ∈ zeroSet A)
    (hKz : max ‖x - z‖ (‖f z - z‖ / (1 - α)) +
      (Nat.ceil (∑ i ∈ Finset.range (θ₁ 0 + 1), ‖eSeq i‖) : ℝ) + 1 ≤ (Kz : ℝ)) :
    IsRateOfFamilyAsymptoticRegularity (fun n ↦ resolvent A (lamSeq n))
      (vameIter A f αSeq lamSeq eSeq x) (vamePsi Kz σ₃ Φ θ₂) := by
  have hmax0 : 0 ≤ max ‖x - z‖ (‖f z - z‖ / (1 - α)) := (norm_nonneg _).trans (le_max_left _ _)
  have hceil0 : (0 : ℝ) ≤ (Nat.ceil (∑ i ∈ Finset.range (θ₁ 0 + 1), ‖eSeq i‖) : ℝ) :=
    Nat.cast_nonneg _
  exact isRateOfFamilyAsymptoticRegularity_vameIter_of_vameBoundSeq_le hA hα hf hαSeq hlam hΦ h2e
    h3α hz (by exact_mod_cast (by linarith : (1 : ℝ) ≤ (Kz : ℝ)))
    (vameBoundSeq_le_of_isH1Error h1e hKz)

/-- `(H1e_n)` form of quantitative $J^A_{\lambda_m}$-asymptotic regularity for VAMe with $K_z$
bounding $\max\{\|x - z\|, \|f(z) - z\| / (1 - \alpha)\} + \lceil \sum_{i=0}^{\theta_1(0)} \|e_i\|
\rceil + 1$ and arbitrary `(H2e_n)` modulus $\theta_2$. -/
theorem isRateOfMapAsymptoticRegularity_vameIter
    {A : X → Set X} (hA : IsMAccretive A) {f : X → X} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : X, ‖f u - f v‖ ≤ α * ‖u - v‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1) (hlam : ∀ n, 0 < lamSeq n)
    {eSeq : ℕ → X} {x : X} {Φ θ₁ θ₂ σ₃ : ℕ → ℕ} {Kz Λ NΛ : ℕ}
    (hΦ : IsRateOfAsymptoticRegularity (vameIter A f αSeq lamSeq eSeq x) Φ)
    (h1e : IsH1Error eSeq θ₁) (h2e : IsH2Error eSeq θ₂) (h3α : IsH3Alpha αSeq σ₃)
    (h2lam : IsH2Lambda lamSeq Λ NΛ) {z : X} (hz : z ∈ zeroSet A)
    (hKz : max ‖x - z‖ (‖f z - z‖ / (1 - α)) +
      (Nat.ceil (∑ i ∈ Finset.range (θ₁ 0 + 1), ‖eSeq i‖) : ℝ) + 1 ≤ (Kz : ℝ))
    {m Λm : ℕ} (hΛm_pos : 1 ≤ Λm) (hΛm : lamSeq m ≤ (Λm : ℝ)) :
    IsRateOfMapAsymptoticRegularity (resolvent A (lamSeq m))
      (vameIter A f αSeq lamSeq eSeq x) (vameTheta NΛ Λ Λm (vamePsi Kz σ₃ Φ θ₂)) :=
  isRateOfMapAsymptoticRegularity_resolvent_of_family hA hlam h2lam
    (isRateOfFamilyAsymptoticRegularity_vameIter hA hα hf hαSeq hlam
      hΦ h1e h2e h3α hz hKz) hΛm_pos hΛm

end ResolventAsymptoticRegularity

/-! ### 4. Counterexample Without Summable Error Norms -/

section Counterexample

private abbrev E₂ := EuclideanSpace ℝ (Fin 2)
private noncomputable def ceMk (a b : ℝ) : E₂ :=
  WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then a else b
@[simp] private lemma ceMk_zero (a b : ℝ) : ceMk a b 0 = a := rfl
@[simp] private lemma ceMk_one (a b : ℝ) : ceMk a b 1 = b := rfl

private lemma ce_norm_sq (y : E₂) : ‖y‖ ^ 2 = (y 0) ^ 2 + (y 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma ce_norm_eq_abs_zero {y : E₂} (hy1 : y 1 = 0) : ‖y‖ = |y 0| := by
  have hsq : ‖y‖ ^ 2 = |y 0| ^ 2 := by rw [ce_norm_sq, hy1, sq_abs]; ring
  nlinarith [norm_nonneg y, abs_nonneg (y 0)]

private lemma ce_norm_eq_abs_one {y : E₂} (hy0 : y 0 = 0) : ‖y‖ = |y 1| := by
  have hsq : ‖y‖ ^ 2 = |y 1| ^ 2 := by rw [ce_norm_sq, hy0, sq_abs]; ring
  nlinarith [norm_nonneg y, abs_nonneg (y 1)]

private lemma ce_norm_le_add_abs (y : E₂) : ‖y‖ ≤ |y 0| + |y 1| := by
  have hsq : ‖y‖ ^ 2 ≤ (|y 0| + |y 1|) ^ 2 := by
    rw [ce_norm_sq]
    nlinarith [sq_abs (y 0), sq_abs (y 1), mul_nonneg (abs_nonneg (y 0)) (abs_nonneg (y 1))]
  nlinarith [norm_nonneg y, abs_nonneg (y 0), abs_nonneg (y 1)]

private def ceOp (y : E₂) : Set E₂ := {u : E₂ | y 1 = 0 ∧ u 0 = 0}

private lemma ceOp_mem_setResolvent {γ : ℝ} (hγ : 0 < γ) (x : E₂) :
    ceMk (x 0) 0 ∈ setResolvent ceOp γ x := by
  rw [mem_setResolvent_iff]; refine ⟨ceMk 0 (x 1 / γ), ⟨rfl, rfl⟩, ?_⟩
  ext i; fin_cases i <;> simp [mul_div_cancel₀ _ hγ.ne']

private lemma ceOp_isMAccretive : IsMAccretive ceOp := by
  refine ⟨fun x y u v ⟨hx1, hu0⟩ ⟨hy1, hv0⟩ γ _ ↦ ?_, fun γ hγ ↦ ?_⟩
  · have hsq : ‖x - y‖ ^ 2 ≤ ‖x - y + γ • (u - v)‖ ^ 2 := by
      rw [ce_norm_sq, ce_norm_sq]
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hx1, hy1, hu0, hv0,
        sub_zero, mul_zero, add_zero, zero_add]
      nlinarith [sq_nonneg (γ * (u 1 - v 1))]
    nlinarith [norm_nonneg (x - y), norm_nonneg (x - y + γ • (u - v))]
  · ext x; simp only [Set.mem_univ, iff_true, ← effectiveDomain_setResolvent,
      mem_effectiveDomain_iff]
    exact ⟨ceMk (x 0) 0, ceOp_mem_setResolvent hγ x⟩

private lemma ceOp_resolvent_eq {γ : ℝ} (hγ : 0 < γ) (x : E₂) :
    resolvent ceOp γ x = ceMk (x 0) 0 :=
  ((ceOp_isMAccretive.eq_resolvent_iff_mem_setResolvent hγ).mpr (ceOp_mem_setResolvent hγ x)).symm

private noncomputable def ceMap (y : E₂) : E₂ :=
  ceMk ((12544 / 12769 : ℝ) * y 0) ((1680 / 12769 : ℝ) * y 0)

private lemma ceMap_contraction (u v : E₂) : ‖ceMap u - ceMap v‖ ≤ (112 / 113 : ℝ) * ‖u - v‖ := by
  have hsq : ‖ceMap u - ceMap v‖ ^ 2 ≤ ((112 / 113 : ℝ) * ‖u - v‖) ^ 2 := by
    rw [ce_norm_sq, mul_pow, ce_norm_sq]; simp only [ceMap, PiLp.sub_apply, ceMk_zero, ceMk_one]
    have hpyth : (12544 / 12769 : ℝ) ^ 2 + (1680 / 12769 : ℝ) ^ 2 = (112 / 113 : ℝ) ^ 2 := by
      norm_num
    rw [show ((12544 / 12769 : ℝ) * u 0 - (12544 / 12769 : ℝ) * v 0) ^ 2 +
      ((1680 / 12769 : ℝ) * u 0 - (1680 / 12769 : ℝ) * v 0) ^ 2 =
      (112 / 113 : ℝ) ^ 2 * (u 0 - v 0) ^ 2 by linear_combination (u 0 - v 0) ^ 2 * hpyth]
    nlinarith [sq_nonneg (u 1 - v 1)]
  nlinarith [norm_nonneg (ceMap u - ceMap v), mul_nonneg (by norm_num : (0 : ℝ) ≤ 112 / 113)
    (norm_nonneg (u - v))]

private noncomputable def ceR (n : ℕ) : ℝ := Real.sqrt ((n : ℝ) + 1)
private noncomputable def ceQ (n : ℕ) : ℝ := Real.sqrt (ceR n)
private lemma ceR_ge_one (n : ℕ) : 1 ≤ ceR n :=
  Real.sqrt_one ▸ Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) n])
private lemma ceR_pos (n : ℕ) : 0 < ceR n := zero_lt_one.trans_le (ceR_ge_one n)
private lemma ceR_sq (n : ℕ) : (ceR n) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
private lemma ceQ_ge_one (n : ℕ) : 1 ≤ ceQ n := Real.sqrt_one ▸ Real.sqrt_le_sqrt (ceR_ge_one n)
private lemma ceQ_pos (n : ℕ) : 0 < ceQ n := zero_lt_one.trans_le (ceQ_ge_one n)
private lemma ceQ_sq (n : ℕ) : (ceQ n) ^ 2 = ceR n := Real.sq_sqrt (ceR_pos n).le
private lemma ceQ_pow_four (n : ℕ) : (ceQ n) ^ 4 = (n : ℝ) + 1 := by
  calc (ceQ n) ^ 4 = ((ceQ n) ^ 2) ^ 2 := by ring
    _ = (n : ℝ) + 1 := by rw [ceQ_sq, ceR_sq]
private lemma ceR_mono : Monotone ceR := fun _ _ hmn ↦
  Real.sqrt_le_sqrt (by linarith [show (_ : ℝ) ≤ (_ : ℝ) from Nat.cast_le.mpr hmn])
private lemma ceQ_mono : Monotone ceQ := fun _ _ hmn ↦ Real.sqrt_le_sqrt (ceR_mono hmn)

private lemma ceR_succ_sub_bounds (n : ℕ) :
    0 ≤ ceR (n + 1) - ceR n ∧ ceR (n + 1) - ceR n ≤ 1 / (2 * ceR n) := by
  have hle : ceR n ≤ ceR (n + 1) := ceR_mono (Nat.le_succ n)
  refine ⟨sub_nonneg.mpr hle, ?_⟩
  have hprod : (ceR (n + 1) - ceR n) * (ceR (n + 1) + ceR n) = 1 := by
    have h1 := ceR_sq (n + 1); push_cast at h1; nlinarith [ceR_sq n]
  rw [le_div_iff₀ (by positivity [ceR_pos n])]; nlinarith [sub_nonneg.mpr hle]

private lemma inv_ceQ_sub_succ_bounds (m : ℕ) :
    0 ≤ 1 / ceQ m - 1 / ceQ (m + 1) ∧ 1 / ceQ m - 1 / ceQ (m + 1) ≤ 1 / (2 * ceR m) := by
  have hqm := ceQ_ge_one m; have hqm1 := ceQ_ge_one (m + 1)
  have hdiff_nn : 0 ≤ ceQ (m + 1) - ceQ m := sub_nonneg.mpr (ceQ_mono (Nat.le_succ m))
  have hq_diff_le : ceQ (m + 1) - ceQ m ≤ 1 / (2 * ceR m) := by
    have hprod : (ceQ (m + 1) - ceQ m) * (ceQ (m + 1) + ceQ m) = ceR (m + 1) - ceR m := by
      nlinarith [ceQ_sq (m + 1), ceQ_sq m]
    exact ((by nlinarith : ceQ (m + 1) - ceQ m ≤ (ceQ (m + 1) - ceQ m) *
      (ceQ (m + 1) + ceQ m)).trans_eq hprod).trans (ceR_succ_sub_bounds m).2
  rw [show 1 / ceQ m - 1 / ceQ (m + 1) = (ceQ (m + 1) - ceQ m) / (ceQ m * ceQ (m + 1)) by
    field_simp [(ceQ_pos m).ne', (ceQ_pos (m + 1)).ne']]
  have hden_ge1 : 1 ≤ ceQ m * ceQ (m + 1) := by nlinarith
  exact ⟨div_nonneg hdiff_nn (by linarith), (div_le_self hdiff_nn hden_ge1).trans hq_diff_le⟩

private noncomputable def ceAlphaSeq (n : ℕ) : ℝ := 1 / (ceQ n) ^ 3
private def ceLamSeq : ℕ → ℝ := fun _ ↦ 1

private noncomputable def ceTraj : ℕ → E₂
  | 0 => 0
  | m + 1 => ceMk (ceR (m + 1)) ((1680 / 12769 : ℝ) * ceAlphaSeq m *
      (match m with | 0 => 0 | j + 1 => ceR (j + 1)))

private lemma ceTraj_succ_eq (m : ℕ) :
    ceTraj (m + 1) = ceMk (ceR (m + 1)) ((1680 / 12769 : ℝ) * ceAlphaSeq m * (ceTraj m 0)) := by
  cases m <;> simp [ceTraj]

private noncomputable def ceESeq (n : ℕ) : E₂ :=
  ceTraj (n + 1) -
    (ceAlphaSeq n • ceMap (ceTraj n) + (1 - ceAlphaSeq n) • resolvent ceOp (ceLamSeq n) (ceTraj n))

private lemma vameIter_ce_eq_ceTraj :
    vameIter ceOp ceMap ceAlphaSeq ceLamSeq ceESeq 0 = ceTraj := by
  funext n; induction n with
  | zero => rfl
  | succ n ih => rw [vameIter_succ, ih, ceESeq, add_sub_cancel]

private lemma ceAlphaSeq_mul_ceR (n : ℕ) : ceAlphaSeq n * ceR n = 1 / ceQ n := by
  rw [ceAlphaSeq, ← ceQ_sq]; field_simp [(ceQ_pos n).ne']

private lemma ceTraj_add_two_one (j : ℕ) :
    ceTraj (j + 2) 1 = (1680 / 12769 : ℝ) * (1 / ceQ (j + 1)) := by
  rw [show j + 2 = (j + 1) + 1 by omega, ceTraj_succ_eq, ceMk_one]
  change (1680 / 12769 : ℝ) * ceAlphaSeq (j + 1) * ceR (j + 1) = _
  rw [mul_assoc, ceAlphaSeq_mul_ceR]

private lemma ceESeq_one_eq_zero (n : ℕ) : ceESeq n 1 = 0 := by
  rw [ceESeq, ceTraj_succ_eq, ceLamSeq, ceOp_resolvent_eq zero_lt_one]
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ceMap, ceMk_one,
    mul_zero, add_zero]; ring

private lemma ceESeq_succ_zero_eq (m : ℕ) :
    ceESeq (m + 1) 0 = (ceR (m + 2) - ceR (m + 1)) + (225 / 12769 : ℝ) * (1 / ceQ (m + 1)) := by
  have hm0 : ceTraj (m + 1) 0 = ceR (m + 1) := by simp [ceTraj_succ_eq]
  rw [ceESeq, ceTraj_succ_eq, ceLamSeq, ceOp_resolvent_eq zero_lt_one]
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ceMap, ceMk_zero, hm0]
  linear_combination (225 / 12769 : ℝ) * ceAlphaSeq_mul_ceR (m + 1)

private def ceSigma3 (k : ℕ) : ℕ := (k + 1) ^ 2
private def cePhi (k : ℕ) : ℕ := 16 * (k + 1) ^ 2
private noncomputable def ceTheta2 (k : ℕ) : ℕ :=
  300 ^ 4 + (Nat.ceil (((k : ℝ) + 1) / 50)) ^ 4

private lemma ceAlphaSeq_mem_Icc (n : ℕ) : ceAlphaSeq n ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by rw [ceAlphaSeq]; positivity [ceQ_pos n],
    by rw [ceAlphaSeq, div_le_one (by positivity [ceQ_pos n])]; exact one_le_pow₀ (ceQ_ge_one n)⟩

private lemma ceAlphaSeq_isH3Alpha : IsH3Alpha ceAlphaSeq ceSigma3 := by
  rw [isH3Alpha_iff]; intro k n hn
  rw [abs_of_nonneg (ceAlphaSeq_mem_Icc n).1, ceAlphaSeq]
  refine one_div_le_one_div_of_le (by positivity) ?_
  have hsq : ((k : ℝ) + 1) ^ 2 ≤ (ceR n) ^ 2 := by
    rw [ceR_sq]; have hcast : (((k + 1) ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    push_cast at hcast; linarith
  have hk_le_r : (k : ℝ) + 1 ≤ ceR n := by nlinarith [ceR_pos n]
  exact hk_le_r.trans (by rw [← ceQ_sq]; nlinarith [ceQ_ge_one n, sq_nonneg (ceQ n)])

private lemma ceTraj_isRateOfAsymptoticRegularity :
    IsRateOfAsymptoticRegularity ceTraj cePhi := by
  rw [isRateOfAsymptoticRegularity_norm_iff]; intro k n hn
  have hn_ge2 : 2 ≤ n := by
    have hk1 := Nat.one_le_pow 2 (k + 1) (Nat.succ_pos k); dsimp [cePhi] at hn; omega
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
  have hrm : 4 * ((k : ℝ) + 1) ≤ ceR (j + 1) := by
    have hsq : (4 * ((k : ℝ) + 1)) ^ 2 ≤ (ceR (j + 1)) ^ 2 := by
      rw [ceR_sq]
      have hcast : ((16 * (k + 1) ^ 2 : ℕ) : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := Nat.cast_le.mpr hn
      push_cast at hcast ⊢; linarith
    nlinarith [ceR_pos (j + 1)]
  have hrn : 4 * ((k : ℝ) + 1) ≤ ceR (j + 2) := hrm.trans (ceR_mono (Nat.le_succ (j + 1)))
  have h0_le : |(ceTraj (j + 2) - ceTraj (j + 3)) 0| ≤ 1 / (8 * ((k : ℝ) + 1)) := by
    have h2 : ceTraj (j + 2) 0 = ceR (j + 2) := rfl
    have h3 : ceTraj (j + 3) 0 = ceR (j + 3) := rfl
    simp only [PiLp.sub_apply, h2, h3]
    have hb := ceR_succ_sub_bounds (j + 2)
    rw [abs_sub_comm, abs_of_nonneg hb.1]
    exact hb.2.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
  have h1_le : |(ceTraj (j + 2) - ceTraj (j + 3)) 1| ≤ 1 / (8 * ((k : ℝ) + 1)) := by
    simp only [PiLp.sub_apply, ceTraj_add_two_one j, ceTraj_add_two_one (j + 1)]
    have hq := inv_ceQ_sub_succ_bounds (j + 1)
    rw [show (1680 / 12769 : ℝ) * (1 / ceQ (j + 1)) - (1680 / 12769 : ℝ) * (1 / ceQ (j + 2)) =
      (1680 / 12769 : ℝ) * (1 / ceQ (j + 1) - 1 / ceQ (j + 2)) by ring,
      abs_of_nonneg (mul_nonneg (by norm_num) hq.1)]
    exact (by nlinarith [hq.1, hq.2] : (1680 / 12769 : ℝ) * (1 / ceQ (j + 1) - 1 / ceQ (j + 2)) ≤
      1 / (2 * ceR (j + 1))).trans (one_div_le_one_div_of_le (by positivity) (by linarith))
  calc ‖ceTraj (j + 2) - ceTraj (j + 3)‖
      ≤ |(ceTraj (j + 2) - ceTraj (j + 3)) 0| + |(ceTraj (j + 2) - ceTraj (j + 3)) 1| :=
        ce_norm_le_add_abs _
    _ ≤ 1 / (8 * ((k : ℝ) + 1)) + 1 / (8 * ((k : ℝ) + 1)) := add_le_add h0_le h1_le
    _ = 1 / (4 * ((k : ℝ) + 1)) := by field_simp; ring
    _ ≤ 1 / ((k : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)

private lemma ceESeq_isH2Error : IsH2Error ceESeq ceTheta2 := by
  rw [isH2Error_iff]; intro k n hn
  have hn_ge1 : 1 ≤ n := by
    have h300 : 1 ≤ 300 ^ 4 := by decide
    dsimp [ceTheta2] at hn; omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hqn_ge_300 : (300 : ℝ) ≤ ceQ (m + 1) := by
    have hp4 : (300 : ℝ) ^ 4 ≤ (ceQ (m + 1)) ^ 4 := by
      rw [ceQ_pow_four]
      have hcast : ((300 ^ 4 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) :=
        Nat.cast_le.mpr ((Nat.le_add_right _ _).trans hn)
      push_cast at hcast ⊢; linarith
    by_contra! hlt
    linarith [pow_lt_pow_left₀ hlt (ceQ_pos (m + 1)).le (by decide : 4 ≠ 0)]
  have hqn_ge_k : ((k : ℝ) + 1) / 50 ≤ ceQ (m + 1) := by
    set C : ℕ := Nat.ceil (((k : ℝ) + 1) / 50)
    have hp4 : (((k : ℝ) + 1) / 50) ^ 4 ≤ (ceQ (m + 1)) ^ 4 := by
      have hc4 := pow_le_pow_left₀ (by positivity) (Nat.le_ceil (((k : ℝ) + 1) / 50)) 4
      rw [ceQ_pow_four]
      have hcast : ((C ^ 4 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) :=
        Nat.cast_le.mpr ((Nat.le_add_left _ _).trans hn)
      push_cast at hcast ⊢; linarith
    by_contra! hlt
    linarith [pow_lt_pow_left₀ hlt (ceQ_pos (m + 1)).le (by decide : 4 ≠ 0)]
  have hinv_q_le : 1 / ceQ (m + 1) ≤ 50 / ((k : ℝ) + 1) :=
    (one_div_le_one_div_of_le (by positivity) hqn_ge_k).trans_eq (by field_simp)
  have hnorm : ‖ceESeq (m + 1)‖ =
      (ceR (m + 2) - ceR (m + 1)) + (225 / 12769 : ℝ) * (1 / ceQ (m + 1)) := by
    rw [ce_norm_eq_abs_zero (ceESeq_one_eq_zero (m + 1)), ceESeq_succ_zero_eq]
    exact abs_of_nonneg (add_nonneg (ceR_succ_sub_bounds (m + 1)).1
      (mul_nonneg (by norm_num) (by positivity [ceQ_pos (m + 1)])))
  have hr_le : ceR (m + 2) - ceR (m + 1) ≤ (1 / (2 * ceQ (m + 1))) * (1 / ceQ (m + 1)) :=
    (ceR_succ_sub_bounds (m + 1)).2.trans_eq (by rw [← ceQ_sq]; field_simp [(ceQ_pos (m + 1)).ne'])
  have hcoef_le : 1 / (2 * ceQ (m + 1)) + (225 / 12769 : ℝ) ≤ 1 / 50 := by
    have h600 : 1 / (2 * ceQ (m + 1)) ≤ 1 / 600 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith [show (1 : ℝ) / 600 + 225 / 12769 ≤ 1 / 50 by norm_num]
  rw [hnorm]
  exact (by nlinarith [hr_le, ceQ_pos (m + 1)] :
      (ceR (m + 2) - ceR (m + 1)) + (225 / 12769 : ℝ) * (1 / ceQ (m + 1)) ≤
        (1 / (2 * ceQ (m + 1)) + (225 / 12769 : ℝ)) * (1 / ceQ (m + 1))).trans
    ((mul_le_mul hcoef_le hinv_q_le (by positivity [ceQ_pos (m + 1)]) (by norm_num)).trans_eq
      (by field_simp))

private lemma ce_neither_rate_holds (Kz : ℕ) (hKz_pos : 1 ≤ Kz) :
    ¬ IsRateOfFamilyAsymptoticRegularity (fun n ↦ resolvent ceOp (ceLamSeq n))
        (vameIter ceOp ceMap ceAlphaSeq ceLamSeq ceESeq 0)
        (vamePsi Kz ceSigma3 cePhi ceTheta2) ∧
      ¬ IsRateOfMapAsymptoticRegularity (resolvent ceOp (ceLamSeq 0))
        (vameIter ceOp ceMap ceAlphaSeq ceLamSeq ceESeq 0)
        (vameTheta 0 1 1 (vamePsi Kz ceSigma3 cePhi ceTheta2)) := by
  rw [vameIter_ce_eq_ceTraj]
  set m : ℕ := 1000 * Kz
  have hm_ge : 1000 ≤ m := by dsimp [m]; omega
  set k : ℕ := 50 * m - 1
  have hk1 : k + 1 = 50 * m := by dsimp [k]; omega
  set n₂ : ℕ := 300 ^ 4 + (6 * m) ^ 4
  have hθ2_small : ceTheta2 (3 * k + 2) ≤ n₂ := by
    have hc : (((3 * k + 2 : ℕ) : ℝ) + 1) = ((150 * m : ℕ) : ℝ) := by
      exact_mod_cast (show (3 * k + 2) + 1 = 150 * m by omega)
    dsimp [ceTheta2, n₂]
    rw [show (((3 * k + 2 : ℕ) : ℝ) + 1) / 50 = ((3 * m : ℕ) : ℝ) by rw [hc]; push_cast; ring,
      Nat.ceil_natCast]
    exact Nat.add_le_add_left (Nat.pow_le_pow_left (by omega : 3 * m ≤ 6 * m) 4) _
  have hθ2_big : ceTheta2 (6 * k + 5) = n₂ := by
    have hc : (((6 * k + 5 : ℕ) : ℝ) + 1) = ((300 * m : ℕ) : ℝ) := by
      exact_mod_cast (show (6 * k + 5) + 1 = 300 * m by omega)
    dsimp [ceTheta2, n₂]
    rw [show (((6 * k + 5 : ℕ) : ℝ) + 1) / 50 = ((6 * m : ℕ) : ℝ) by rw [hc]; push_cast; ring,
      Nat.ceil_natCast]
  have hm2_ge : 1000000 * Kz ^ 2 = m ^ 2 := by dsimp [m]; ring
  have hm2_ge_const : 1000000 ≤ m ^ 2 := by nlinarith
  have hΨ_k_le : vamePsi Kz ceSigma3 cePhi ceTheta2 k ≤ n₂ := by
    rw [vamePsi_apply]
    have hpos1 : 1 ≤ 6 * Kz * (k + 1) := Nat.mul_pos (by omega) (Nat.succ_pos k)
    have h1 : ceSigma3 (6 * Kz * (k + 1) - 1) ≤ n₂ := by
      dsimp [ceSigma3, n₂]
      rw [show 6 * Kz * (k + 1) - 1 + 1 = 300 * Kz * m by rw [Nat.sub_add_cancel hpos1, hk1]; ring]
      nlinarith [show (300 * Kz * m) ^ 2 = 90000 * Kz ^ 2 * m ^ 2 by ring,
        show (6 * m) ^ 4 = 1296 * (m ^ 2) * m ^ 2 by ring]
    have h2 : cePhi (3 * k + 2) ≤ n₂ := by
      dsimp [cePhi, n₂]; rw [show 3 * k + 2 + 1 = 150 * m by omega]
      nlinarith [show 16 * (150 * m) ^ 2 = 360000 * m ^ 2 by ring,
        show (6 * m) ^ 4 = 1296 * (m ^ 2) * m ^ 2 by ring]
    exact max_le (max_le h1 h2) hθ2_small
  have hΨ_2k1_le : vamePsi Kz ceSigma3 cePhi ceTheta2 (2 * k + 1) ≤ n₂ := by
    rw [vamePsi_apply]
    have hpos2 : 1 ≤ 6 * Kz * (2 * k + 1 + 1) := Nat.mul_pos (by omega) (Nat.succ_pos _)
    have h1 : ceSigma3 (6 * Kz * (2 * k + 1 + 1) - 1) ≤ n₂ := by
      dsimp [ceSigma3, n₂]
      rw [show 6 * Kz * (2 * k + 1 + 1) - 1 + 1 = 600 * Kz * m by
        rw [Nat.sub_add_cancel hpos2, show 2 * k + 1 + 1 = 100 * m by omega]; ring]
      nlinarith [show (600 * Kz * m) ^ 2 = 360000 * Kz ^ 2 * m ^ 2 by ring,
        show (6 * m) ^ 4 = 1296 * (m ^ 2) * m ^ 2 by ring]
    have h2 : cePhi (3 * (2 * k + 1) + 2) ≤ n₂ := by
      dsimp [cePhi, n₂]; rw [show 3 * (2 * k + 1) + 2 + 1 = 300 * m by omega]
      nlinarith [show 16 * (300 * m) ^ 2 = 1440000 * m ^ 2 by ring,
        show (6 * m) ^ 4 = 1296 * (m ^ 2) * m ^ 2 by ring]
    have h3 : ceTheta2 (3 * (2 * k + 1) + 2) ≤ n₂ := by
      rw [show 3 * (2 * k + 1) + 2 = 6 * k + 5 by omega, hθ2_big]
    exact max_le (max_le h1 h2) h3
  have hΘ_k_le : vameTheta 0 1 1 (vamePsi Kz ceSigma3 cePhi ceTheta2) k ≤ n₂ := by
    rw [vameTheta_apply, show 1 * 1 * (k + 1) - 1 = k by omega]
    exact max_le (max_le (Nat.zero_le _) hΨ_k_le) hΨ_2k1_le
  have hdist_gt : 1 / ((k : ℝ) + 1) < ‖ceTraj n₂ - resolvent ceOp 1 (ceTraj n₂)‖ := by
    have hn₂_ge2 : 2 ≤ n₂ := by
      have h300 : 2 ≤ 300 ^ 4 := by decide
      dsimp [n₂]; omega
    obtain ⟨j, hn₂_eq⟩ : ∃ j, n₂ = j + 2 := ⟨n₂ - 2, by omega⟩
    rw [hn₂_eq, ceOp_resolvent_eq zero_lt_one]
    have hzero : (ceTraj (j + 2) - ceMk (ceTraj (j + 2) 0) 0) 0 = 0 := by simp
    have hone : (ceTraj (j + 2) - ceMk (ceTraj (j + 2) 0) 0) 1 =
        (1680 / 12769 : ℝ) * (1 / ceQ (j + 1)) := by simp [ceTraj_add_two_one]
    rw [ce_norm_eq_abs_one hzero, hone,
      abs_of_nonneg (mul_nonneg (by norm_num) (by positivity [ceQ_pos (j + 1)]))]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hqj_le : ceQ (j + 1) ≤ (13 / 2 : ℝ) * (m : ℝ) := by
      have hp4 : (ceQ (j + 1)) ^ 4 ≤ ((13 / 2 : ℝ) * (m : ℝ)) ^ 4 := by
        rw [ceQ_pow_four, show ((j + 1 : ℕ) : ℝ) + 1 = (n₂ : ℝ) by exact_mod_cast hn₂_eq.symm]
        dsimp [n₂]; push_cast
        have hm_real : (1000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
        have hm4 : (300 : ℝ) ^ 4 ≤ (m : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
        rw [mul_pow, mul_pow, show (6 : ℝ) ^ 4 = 1296 by norm_num]
        nlinarith [show (1297 : ℝ) ≤ (13 / 2 : ℝ) ^ 4 by norm_num,
          pow_nonneg (Nat.cast_nonneg (α := ℝ) m) 4]
      by_contra! hgt
      linarith [pow_lt_pow_left₀ hgt (by positivity : 0 ≤ (13 / 2 : ℝ) * (m : ℝ))
        (by decide : 4 ≠ 0)]
    have hinv_ge := one_div_le_one_div_of_le (ceQ_pos (j + 1)) hqj_le
    have hk1_real : (k : ℝ) + 1 = 50 * (m : ℝ) := by
      have hc : ((k + 1 : ℕ) : ℝ) = ((50 * m : ℕ) : ℝ) := by exact_mod_cast hk1
      push_cast at hc; exact hc
    rw [hk1_real]
    calc 1 / (50 * (m : ℝ)) = (1 / 50 : ℝ) * (1 / (m : ℝ)) := by ring
      _ < (3360 / 165997 : ℝ) * (1 / (m : ℝ)) :=
          mul_lt_mul_of_pos_right (by norm_num) (by positivity)
      _ = (1680 / 12769 : ℝ) * (1 / ((13 / 2 : ℝ) * (m : ℝ))) := by field_simp; ring
      _ ≤ (1680 / 12769 : ℝ) * (1 / ceQ (j + 1)) := mul_le_mul_of_nonneg_left hinv_ge (by norm_num)
  refine ⟨fun hfam ↦ ?_, fun hmap ↦ ?_⟩
  · have hle := isRateOfFamilyAsymptoticRegularity_norm_iff.mp hfam k n₂ hΨ_k_le
    dsimp [ceLamSeq] at hle; linarith
  · have hle := isRateOfMapAsymptoticRegularity_norm_iff.mp hmap k n₂ hΘ_k_le
    dsimp [ceLamSeq] at hle; linarith

/-- Standing-assumption-compliant counterexample on the real Hilbert/Banach space
`EuclideanSpace ℝ (Fin 2)`: there exist an $m$-accretive operator $A$ with $0 \in \mathrm{zer} A$,
an $\alpha$-contraction $f$ ($\alpha \in [0, 1)$), parameter sequences $(\alpha_n)$ in $[0, 1]$
and $(\lambda_n)$ in $(0, \infty)$ satisfying `(H3α_n)` and `(H2λ_n)` with $\Lambda = 1$,
$N_\Lambda = 0$, and $\lambda_0 \le 1$, an error sequence $(e_n)$ satisfying `(H2e_n)` with
$\sum_{n=0}^\infty \|e_n\| = \infty$, and an initial point $x$ whose VAMe trajectory $(x_n)$ is
asymptotically regular with rate $\Phi$, yet for every $K_z \ge 1$, neither
`vamePsi Kz σ₃ Φ θ₂` nor `vameTheta 0 1 1 (vamePsi Kz σ₃ Φ θ₂)` is a rate of
$(J^A_{\lambda_n})$- or $J^A_{\lambda_0}$-asymptotic regularity of $(x_n)$. -/
theorem exists_counterexample_vame_resolvent_rate_without_summable_error :
    ∃ (A : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)))
      (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (α : ℝ) (αSeq lamSeq : ℕ → ℝ) (eSeq : ℕ → EuclideanSpace ℝ (Fin 2))
      (x z : EuclideanSpace ℝ (Fin 2)) (Φ θ₂ σ₃ : ℕ → ℕ),
      IsMAccretive A ∧ z ∈ zeroSet A ∧ α ∈ Set.Ico (0 : ℝ) 1 ∧
      (∀ u v, ‖f u - f v‖ ≤ α * ‖u - v‖) ∧
      (∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ n, 0 < lamSeq n) ∧
      IsRateOfAsymptoticRegularity (vameIter A f αSeq lamSeq eSeq x) Φ ∧
      IsH2Error eSeq θ₂ ∧ ¬ Summable (fun n ↦ ‖eSeq n‖) ∧
      IsH3Alpha αSeq σ₃ ∧ IsH2Lambda lamSeq 1 0 ∧ lamSeq 0 ≤ (1 : ℝ) ∧
      ∀ Kz : ℕ, 1 ≤ Kz →
        ¬ IsRateOfFamilyAsymptoticRegularity (fun n ↦ resolvent A (lamSeq n))
            (vameIter A f αSeq lamSeq eSeq x) (vamePsi Kz σ₃ Φ θ₂) ∧
        ¬ IsRateOfMapAsymptoticRegularity (resolvent A (lamSeq 0))
            (vameIter A f αSeq lamSeq eSeq x) (vameTheta 0 1 1 (vamePsi Kz σ₃ Φ θ₂)) := by
  have hα : (112 / 113 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hlam_pos : ∀ n, 0 < ceLamSeq n := fun _ ↦ zero_lt_one
  have h2lam : IsH2Lambda ceLamSeq 1 0 := ⟨le_rfl, fun _ _ ↦ by simp [ceLamSeq]⟩
  have hz : (0 : E₂) ∈ zeroSet ceOp := mem_zeroSet_iff.mpr ⟨rfl, rfl⟩
  have hΦ : IsRateOfAsymptoticRegularity
      (vameIter ceOp ceMap ceAlphaSeq ceLamSeq ceESeq 0) cePhi :=
    vameIter_ce_eq_ceTraj ▸ ceTraj_isRateOfAsymptoticRegularity
  have hnsum : ¬ Summable (fun n ↦ ‖ceESeq n‖) := by
    intro hsum
    obtain ⟨θ₁, h1e⟩ := summable_norm_iff_exists_isH1Error.mp hsum
    set M0 : ℝ := max ‖(0 : E₂) - 0‖ (‖ceMap 0 - 0‖ / (1 - (112 / 113 : ℝ))) +
      (Nat.ceil (∑ i ∈ Finset.range (θ₁ 0 + 1), ‖ceESeq i‖) : ℝ) + 1
    set Kz : ℕ := Nat.ceil M0 + 1
    have hKz_ge : M0 ≤ (Kz : ℝ) := by dsimp [Kz]; push_cast; linarith [Nat.le_ceil M0]
    exact (ce_neither_rate_holds Kz (Nat.le_add_left 1 _)).1
      (isRateOfFamilyAsymptoticRegularity_vameIter ceOp_isMAccretive hα ceMap_contraction
        ceAlphaSeq_mem_Icc hlam_pos hΦ h1e ceESeq_isH2Error ceAlphaSeq_isH3Alpha hz hKz_ge)
  exact ⟨ceOp, ceMap, 112 / 113, ceAlphaSeq, ceLamSeq, ceESeq, 0, 0, cePhi, ceTheta2, ceSigma3,
    ceOp_isMAccretive, hz, hα, ceMap_contraction, ceAlphaSeq_mem_Icc, hlam_pos, hΦ,
    ceESeq_isH2Error, hnsum, ceAlphaSeq_isH3Alpha, h2lam, le_rfl, ce_neither_rate_holds⟩

end Counterexample

/-! ### 5. Qualitative Asymptotic Regularity Corollaries for VAMe -/

section QualitativeVAMe

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Qualitative asymptotic regularity of the VAMe iteration: if $\mathrm{zer} A \ne \emptyset$,
$\sum_{n=0}^\infty \alpha_n = \infty$, $\sum_{n=0}^\infty |\alpha_n - \alpha_{n+1}| < \infty$,
$\sum_{n=0}^\infty \|e_n\| < \infty$, and either
(a) $\sum_{n=0}^\infty |1 - \lambda_{n+1} / \lambda_n| < \infty$,
(b) $\sum_{n=0}^\infty |1 - \lambda_n / \lambda_{n+1}| < \infty$, or
(c) $\inf_{n \in \mathbb{N}} \lambda_n > 0$ and $\sum_{n=0}^\infty |\lambda_n - \lambda_{n+1}| <
\infty$, then $\lim_{n \to \infty} \|x_n - x_{n+1}\| = 0$. -/
theorem tendsto_norm_vameIter_sub_succ_zero
    {A : X → Set X} (hA : IsMAccretive A) (hzer : (zeroSet A).Nonempty)
    {f : X → X} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (hf : ∀ u v : X, ‖f u - f v‖ ≤ α * ‖u - v‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1) (hlam : ∀ n, 0 < lamSeq n)
    {eSeq : ℕ → X} (x : X) (hdiv : ¬ Summable αSeq)
    (h2α : Summable (fun n ↦ |αSeq n - αSeq (n + 1)|)) (he : Summable (fun n ↦ ‖eSeq n‖))
    (hlam_cond : Summable (fun n ↦ |1 - lamSeq (n + 1) / lamSeq n|) ∨
      Summable (fun n ↦ |1 - lamSeq n / lamSeq (n + 1)|) ∨
      (0 < (⨅ n : ℕ, lamSeq n) ∧ Summable (fun n ↦ |lamSeq n - lamSeq (n + 1)|))) :
    Filter.Tendsto
      (fun n ↦ ‖vameIter A f αSeq lamSeq eSeq x n - vameIter A f αSeq lamSeq eSeq x (n + 1)‖)
      Filter.atTop (nhds 0) := by
  obtain ⟨z, hz⟩ := hzer
  obtain ⟨σ₁, h1α⟩ := (not_summable_iff_exists_isH1Alpha fun n ↦ (hαSeq n).1).mp hdiv
  obtain ⟨σ₂, h2α'⟩ := summable_abs_sub_iff_exists_isH2Alpha.mp h2α
  obtain ⟨θ₁, h1e⟩ := summable_norm_iff_exists_isH1Error.mp he
  set M0 : ℝ := max ‖x - z‖ (‖f z - z‖ / (1 - α))
  set S0 : ℕ := Nat.ceil (∑ i ∈ Finset.range (θ₁ 0 + 1), ‖eSeq i‖)
  set Kz : ℕ := Nat.ceil M0 + S0 + 1
  have hKz_pos : 1 ≤ Kz := Nat.le_add_left 1 _
  have hKz : M0 + (S0 : ℝ) + 1 ≤ (Kz : ℝ) := by dsimp [Kz]; push_cast; linarith [Nat.le_ceil M0]
  have hdist : Filter.Tendsto
      (fun n ↦ dist (vameIter A f αSeq lamSeq eSeq x n) (vameIter A f αSeq lamSeq eSeq x (n + 1)))
      Filter.atTop (nhds 0) := by
    rcases hlam_cond with h1 | h1s | ⟨hinf, h3⟩
    · obtain ⟨γ₁, h1lam⟩ := summable_ratio_succ_iff_exists_isH1Lambda.mp h1
      exact tendsto_of_isRateOfConvergence (isRateOfAsymptoticRegularity_vameIter
        hA hα hf hαSeq hlam h1α h2α' h1lam h1e hz hKz_pos hKz)
    · obtain ⟨γ₁Star, h1slam⟩ := summable_ratio_pred_iff_exists_isH1StarLambda.mp h1s
      exact tendsto_of_isRateOfConvergence (isRateOfAsymptoticRegularity_vameIter_star
        hA hα hf hαSeq hlam h1α h2α' h1slam h1e hz hKz_pos hKz)
    · obtain ⟨Λ, h2lam⟩ := (pos_ciInf_iff_exists_pos_le hlam).mp hinf
      obtain ⟨γ₃, h3lam⟩ := summable_abs_sub_iff_exists_isH3Lambda.mp h3
      exact tendsto_of_isRateOfConvergence
        (isRateOfAsymptoticRegularity_vameIter_of_isH2Lambda_isH3Lambda
          hA hα hf hαSeq hlam h1α h2α' h2lam h3lam h1e hz hKz_pos hKz)
  simpa only [dist_eq_norm] using hdist

/-- Partial-sum divergence variant of qualitative asymptotic regularity for VAMe, phrased directly
in terms of $\lim_{n \to \infty} \sum_{i=0}^{n-1} \alpha_i = +\infty$. -/
theorem tendsto_norm_vameIter_sub_succ_zero_of_tendsto_sum_atTop
    {A : X → Set X} (hA : IsMAccretive A) (hzer : (zeroSet A).Nonempty)
    {f : X → X} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (hf : ∀ u v : X, ‖f u - f v‖ ≤ α * ‖u - v‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1) (hlam : ∀ n, 0 < lamSeq n)
    {eSeq : ℕ → X} (x : X)
    (hdiv : Filter.Tendsto (fun n ↦ ∑ i ∈ Finset.range n, αSeq i) Filter.atTop Filter.atTop)
    (h2α : Summable (fun n ↦ |αSeq n - αSeq (n + 1)|)) (he : Summable (fun n ↦ ‖eSeq n‖))
    (hlam_cond : Summable (fun n ↦ |1 - lamSeq (n + 1) / lamSeq n|) ∨
      Summable (fun n ↦ |1 - lamSeq n / lamSeq (n + 1)|) ∨
      (0 < (⨅ n : ℕ, lamSeq n) ∧ Summable (fun n ↦ |lamSeq n - lamSeq (n + 1)|))) :
    Filter.Tendsto
      (fun n ↦ ‖vameIter A f αSeq lamSeq eSeq x n - vameIter A f αSeq lamSeq eSeq x (n + 1)‖)
      Filter.atTop (nhds 0) :=
  tendsto_norm_vameIter_sub_succ_zero hA hzer hα hf hαSeq hlam x
    ((not_summable_iff_exists_isRateOfDivergence fun n ↦ (hαSeq n).1).mpr
      ((tendsto_sum_atTop_iff_exists_isRateOfDivergence fun n ↦ (hαSeq n).1).mp hdiv))
    h2α he hlam_cond

/-- Unconditional qualitative $(J^A_{\lambda_n})$-asymptotic regularity of the VAMe iteration
(holding without any summability hypothesis on $\|e_n\|$): if $\mathrm{zer} A \ne \emptyset$,
$\lim_{n \to \infty} \|x_n - x_{n+1}\| = 0$, $\lim_{n \to \infty} \|e_n\| = 0$, and
$\lim_{n \to \infty} \alpha_n = 0$, then $\lim_{n \to \infty} \|x_n - J^A_{\lambda_n} x_n\| = 0$.
-/
theorem tendsto_norm_vameIter_sub_resolvent_zero
    {A : X → Set X} (hA : IsMAccretive A) (hzer : (zeroSet A).Nonempty)
    {f : X → X} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (hf : ∀ u v : X, ‖f u - f v‖ ≤ α * ‖u - v‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1) (hlam : ∀ n, 0 < lamSeq n)
    {eSeq : ℕ → X} {x : X}
    (hasreg : Filter.Tendsto
      (fun n ↦ ‖vameIter A f αSeq lamSeq eSeq x n - vameIter A f αSeq lamSeq eSeq x (n + 1)‖)
      Filter.atTop (nhds 0))
    (he : Filter.Tendsto (fun n ↦ ‖eSeq n‖) Filter.atTop (nhds 0))
    (hα0 : Filter.Tendsto αSeq Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun n ↦ ‖vameIter A f αSeq lamSeq eSeq x n -
        resolvent A (lamSeq n) (vameIter A f αSeq lamSeq eSeq x n)‖)
      Filter.atTop (nhds 0) := by
  obtain ⟨z, hz⟩ := hzer
  set y := vameIter A f αSeq lamSeq eSeq x
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα.2
  set upper : ℕ → ℝ := fun n ↦
    2 * ((‖y n - y (n + 1)‖ + αSeq n * ‖f z - z‖ + ‖eSeq n‖) / (1 - α)) +
      αSeq n * ‖f z - z‖ + ‖eSeq n‖ + ‖y n - y (n + 1)‖
  have hle_upper : ∀ n, ‖y n - resolvent A (lamSeq n) (y n)‖ ≤ upper n := fun n ↦ by
    set Jn := resolvent A (lamSeq n) (y n)
    have hJz_le : ‖Jn - z‖ ≤ ‖y n - z‖ := by
      simpa [Jn, hA.isAccretive.resolvent_eq_self_of_mem_zeroSet (hlam n) hz] using
        hA.norm_resolvent_sub_le (hlam n) (y n) z
    have hfyz : ‖f (y n) - z‖ ≤ α * ‖y n - z‖ + ‖f z - z‖ := by
      linarith [norm_sub_le_norm_sub_add_norm_sub (f (y n)) (f z) z, hf (y n) z]
    have hJfy : ‖Jn - f (y n)‖ ≤ 2 * ‖y n - z‖ + ‖f z - z‖ := by
      have ht := norm_sub_le_norm_sub_add_norm_sub Jn z (f (y n))
      rw [norm_sub_rev z (f (y n))] at ht; nlinarith [hα.2.le, norm_nonneg (y n - z)]
    have hmul_Jfy := mul_le_mul_of_nonneg_left hJfy (hαSeq n).1
    have hstep1 := norm_resolvent_vameIter_sub_succ_le (lamSeq := lamSeq) A f hαSeq eSeq x n
    have honestep := one_sub_mul_alpha_mul_norm_vameIter_sub_zero_le hA hf hαSeq hlam eSeq x hz n
    rw [norm_sub_rev (y (n + 1)) (y n)] at honestep
    have hα_prod : αSeq n * ‖y n - z‖ ≤
        (‖y n - y (n + 1)‖ + αSeq n * ‖f z - z‖ + ‖eSeq n‖) / (1 - α) := by
      rw [le_div_iff₀ h1α_pos]; linarith
    have htri : ‖y n - Jn‖ ≤ ‖Jn - y (n + 1)‖ + ‖y n - y (n + 1)‖ := by
      rw [norm_sub_rev (y n) Jn, norm_sub_rev (y n) (y (n + 1))]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    dsimp [upper]; linarith
  have hαfz : Filter.Tendsto (fun n ↦ αSeq n * ‖f z - z‖) Filter.atTop (nhds 0) := by
    simpa only [zero_mul] using hα0.mul_const ‖f z - z‖
  have hnum : Filter.Tendsto (fun n ↦ ‖y n - y (n + 1)‖ + αSeq n * ‖f z - z‖ + ‖eSeq n‖)
      Filter.atTop (nhds 0) := by simpa only [add_zero] using (hasreg.add hαfz).add he
  have hdiv0 : Filter.Tendsto
      (fun n ↦ 2 * ((‖y n - y (n + 1)‖ + αSeq n * ‖f z - z‖ + ‖eSeq n‖) / (1 - α)))
      Filter.atTop (nhds 0) := by
    simpa only [zero_div, mul_zero] using (hnum.div_const (1 - α)).const_mul 2
  have hupper0 : Filter.Tendsto upper Filter.atTop (nhds 0) := by
    dsimp [upper]; simpa only [add_zero] using ((hdiv0.add hαfz).add he).add hasreg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper0
    (fun _ ↦ norm_nonneg _) hle_upper

/-- Unconditional qualitative $J^A_{\lambda_m}$-asymptotic regularity of the VAMe iteration
(holding without any summability hypothesis on $\|e_n\|$): if in addition
$\inf_{n \in \mathbb{N}} \lambda_n > 0$, then
$\lim_{n \to \infty} \|x_n - J^A_{\lambda_m} x_n\| = 0$ for every $m \in \mathbb{N}$. -/
theorem tendsto_norm_vameIter_sub_resolvent_const_zero
    {A : X → Set X} (hA : IsMAccretive A) (hzer : (zeroSet A).Nonempty)
    {f : X → X} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (hf : ∀ u v : X, ‖f u - f v‖ ≤ α * ‖u - v‖)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1) (hlam : ∀ n, 0 < lamSeq n)
    {eSeq : ℕ → X} {x : X}
    (hasreg : Filter.Tendsto
      (fun n ↦ ‖vameIter A f αSeq lamSeq eSeq x n - vameIter A f αSeq lamSeq eSeq x (n + 1)‖)
      Filter.atTop (nhds 0))
    (he : Filter.Tendsto (fun n ↦ ‖eSeq n‖) Filter.atTop (nhds 0))
    (hα0 : Filter.Tendsto αSeq Filter.atTop (nhds 0))
    (hinf : 0 < (⨅ n : ℕ, lamSeq n)) (m : ℕ) :
    Filter.Tendsto
      (fun n ↦ ‖vameIter A f αSeq lamSeq eSeq x n -
        resolvent A (lamSeq m) (vameIter A f αSeq lamSeq eSeq x n)‖)
      Filter.atTop (nhds 0) := by
  have hJn0 := tendsto_norm_vameIter_sub_resolvent_zero hA hzer hα hf hαSeq hlam hasreg he hα0
  obtain ⟨Λ, h2lam⟩ := (pos_ciInf_iff_exists_pos_le hlam).mp hinf
  set y := vameIter A f αSeq lamSeq eSeq x
  set C : ℝ := 2 + lamSeq m * (Λ : ℝ)
  have hle : ∀ n, ‖y n - resolvent A (lamSeq m) (y n)‖ ≤
      C * ‖y n - resolvent A (lamSeq n) (y n)‖ := fun n ↦ by
    set Jn := resolvent A (lamSeq n) (y n)
    set Jm := resolvent A (lamSeq m) (y n)
    have htri := norm_sub_le_norm_sub_add_norm_sub Jm Jn (y n)
    have hJ := mAccretive_norm_resolvent_sub_le hA (hlam n) (hlam m) (y n)
    have hΛ_pos : (0 : ℝ) < (Λ : ℝ) := by exact_mod_cast h2lam.1
    have hinv_le : (lamSeq n)⁻¹ ≤ (Λ : ℝ) :=
      (inv_le_comm₀ (hlam n) hΛ_pos).mpr (by simpa only [one_div] using h2lam.2 n (Nat.zero_le n))
    have hquot : lamSeq m / lamSeq n ≤ lamSeq m * (Λ : ℝ) := by
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hinv_le (hlam m).le
    have habs : |1 - lamSeq m / lamSeq n| + 1 ≤ C := by
      have htri_abs : |1 - lamSeq m / lamSeq n| ≤ 1 + |lamSeq m / lamSeq n| := by
        simpa using abs_sub (1 : ℝ) (lamSeq m / lamSeq n)
      rw [abs_of_pos (div_pos (hlam m) (hlam n))] at htri_abs; dsimp [C]; linarith
    rw [norm_sub_rev (y n) Jm, norm_sub_rev (y n) Jn]
    exact (by linarith : ‖Jm - y n‖ ≤ (|1 - lamSeq m / lamSeq n| + 1) * ‖Jn - y n‖).trans
      (mul_le_mul_of_nonneg_right habs (norm_nonneg _))
  have hC0 : Filter.Tendsto (fun n ↦ C * ‖y n - resolvent A (lamSeq n) (y n)‖)
      Filter.atTop (nhds 0) := by simpa only [mul_zero] using hJn0.const_mul C
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hC0
    (fun _ ↦ norm_nonneg _) hle

end QualitativeVAMe

/-! ### 6. Inexact HPPA Specializations -/

section InexactHPPA

private lemma const_contraction_zero {X : Type*} [SeminormedAddCommGroup X] (u v₁ v₂ : X) :
    ‖(fun _ : X ↦ u) v₁ - (fun _ : X ↦ u) v₂‖ ≤ (0 : ℝ) * ‖v₁ - v₂‖ := by simp

private lemma hppa_max_eq {X : Type*} [SeminormedAddCommGroup X] (u x z : X) :
    max ‖x - z‖ (‖(fun _ : X ↦ u) z - z‖ / (1 - (0 : ℝ))) = max ‖x - z‖ ‖u - z‖ := by simp

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Quantitative asymptotic regularity of the inexact HPPA iteration under `(H1α_n)`, `(H2α_n)`,
`(H1λ_n)`, and `(H1e_n)` with $K_z \ge \max\{\|x - z\|, \|u - z\|\} +
\lceil \sum_{i=0}^{\theta_1(0)} \|e_i\| \rceil + 1$. -/
theorem isRateOfAsymptoticRegularity_hppaIter {A : X → Set X} (hA : IsMAccretive A) {u x z : X}
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1) (hlam : ∀ n, 0 < lamSeq n)
    {σ₁ σ₂ γ₁ θ₁ : ℕ → ℕ} (h1α : IsH1Alpha αSeq σ₁) (h2α : IsH2Alpha αSeq σ₂)
    (h1lam : IsH1Lambda lamSeq γ₁) {eSeq : ℕ → X} (h1e : IsH1Error eSeq θ₁)
    (hz : z ∈ zeroSet A) {Kz : ℕ} (hKz_pos : 1 ≤ Kz)
    (hKz : max ‖x - z‖ ‖u - z‖ +
      (Nat.ceil (∑ i ∈ Finset.range (θ₁ 0 + 1), ‖eSeq i‖) : ℝ) + 1 ≤ (Kz : ℝ)) :
    IsRateOfAsymptoticRegularity (hppaIter A u αSeq lamSeq eSeq x)
      (vamePhi 0 Kz σ₁ (vameChi Kz σ₂ γ₁ θ₁)) := by
  rw [hppaIter_eq_vameIter_const]
  exact isRateOfAsymptoticRegularity_vameIter hA ⟨le_rfl, zero_lt_one⟩ (const_contraction_zero u)
    hαSeq hlam h1α h2α h1lam h1e hz hKz_pos ((hppa_max_eq u x z).symm ▸ hKz)

/-- Dual-stepsize variant of quantitative asymptotic regularity for inexact HPPA under `(H1λ_n^*)`.
-/
theorem isRateOfAsymptoticRegularity_hppaIter_star {A : X → Set X} (hA : IsMAccretive A)
    {u x z : X} {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1)
    (hlam : ∀ n, 0 < lamSeq n) {σ₁ σ₂ γ₁Star θ₁ : ℕ → ℕ}
    (h1α : IsH1Alpha αSeq σ₁) (h2α : IsH2Alpha αSeq σ₂) (h1lam : IsH1StarLambda lamSeq γ₁Star)
    {eSeq : ℕ → X} (h1e : IsH1Error eSeq θ₁) (hz : z ∈ zeroSet A) {Kz : ℕ} (hKz_pos : 1 ≤ Kz)
    (hKz : max ‖x - z‖ ‖u - z‖ +
      (Nat.ceil (∑ i ∈ Finset.range (θ₁ 0 + 1), ‖eSeq i‖) : ℝ) + 1 ≤ (Kz : ℝ)) :
    IsRateOfAsymptoticRegularity (hppaIter A u αSeq lamSeq eSeq x)
      (vamePhi 0 Kz σ₁ (vameChi Kz σ₂ γ₁Star θ₁)) := by
  rw [hppaIter_eq_vameIter_const]
  exact isRateOfAsymptoticRegularity_vameIter_star hA ⟨le_rfl, zero_lt_one⟩
    (const_contraction_zero u) hαSeq hlam h1α h2α h1lam h1e hz hKz_pos
    ((hppa_max_eq u x z).symm ▸ hKz)

/-- Quantitative asymptotic regularity of the inexact HPPA iteration under `(H2λ_n)` and `(H3λ_n)`.
-/
theorem isRateOfAsymptoticRegularity_hppaIter_of_isH2Lambda_isH3Lambda
    {A : X → Set X} (hA : IsMAccretive A) {u x z : X} {αSeq lamSeq : ℕ → ℝ}
    (hαSeq : ∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1) (hlam : ∀ n, 0 < lamSeq n)
    {σ₁ σ₂ γ₃ θ₁ : ℕ → ℕ} {Λ NΛ : ℕ} (h1α : IsH1Alpha αSeq σ₁) (h2α : IsH2Alpha αSeq σ₂)
    (h2lam : IsH2Lambda lamSeq Λ NΛ) (h3lam : IsH3Lambda lamSeq γ₃)
    {eSeq : ℕ → X} (h1e : IsH1Error eSeq θ₁) (hz : z ∈ zeroSet A) {Kz : ℕ} (hKz_pos : 1 ≤ Kz)
    (hKz : max ‖x - z‖ ‖u - z‖ +
      (Nat.ceil (∑ i ∈ Finset.range (θ₁ 0 + 1), ‖eSeq i‖) : ℝ) + 1 ≤ (Kz : ℝ)) :
    IsRateOfAsymptoticRegularity (hppaIter A u αSeq lamSeq eSeq x)
      (vamePhi 0 Kz σ₁ (vameChi Kz σ₂ (fun k ↦ max NΛ (γ₃ (Λ * (k + 1) - 1))) θ₁)) := by
  rw [hppaIter_eq_vameIter_const]
  exact isRateOfAsymptoticRegularity_vameIter_of_isH2Lambda_isH3Lambda hA ⟨le_rfl, zero_lt_one⟩
    (const_contraction_zero u) hαSeq hlam h1α h2α h2lam h3lam h1e hz hKz_pos
    ((hppa_max_eq u x z).symm ▸ hKz)

/-- Uniform-bound form of quantitative $(J^A_{\lambda_n})$-asymptotic regularity for inexact HPPA.
-/
theorem isRateOfFamilyAsymptoticRegularity_hppaIter_of_bound_le
    {A : X → Set X} (hA : IsMAccretive A) {u x z : X} {αSeq lamSeq : ℕ → ℝ}
    (hαSeq : ∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1) (hlam : ∀ n, 0 < lamSeq n)
    {eSeq : ℕ → X} {Φ θ₂ σ₃ : ℕ → ℕ}
    (hΦ : IsRateOfAsymptoticRegularity (hppaIter A u αSeq lamSeq eSeq x) Φ)
    (h2e : IsH2Error eSeq θ₂) (h3α : IsH3Alpha αSeq σ₃) (hz : z ∈ zeroSet A)
    {Kz : ℕ} (hKz_pos : 1 ≤ Kz)
    (hK : ∀ n, max ‖x - z‖ ‖u - z‖ + ∑ i ∈ Finset.range n, ‖eSeq i‖ ≤ (Kz : ℝ)) :
    IsRateOfFamilyAsymptoticRegularity (fun n ↦ resolvent A (lamSeq n))
      (hppaIter A u αSeq lamSeq eSeq x) (vamePsi Kz σ₃ Φ θ₂) := by
  rw [hppaIter_eq_vameIter_const] at hΦ ⊢
  refine isRateOfFamilyAsymptoticRegularity_vameIter_of_vameBoundSeq_le hA ⟨le_rfl, zero_lt_one⟩
    (const_contraction_zero u) hαSeq hlam hΦ h2e h3α hz hKz_pos fun n ↦ ?_
  rw [vameBoundSeq_def, hppa_max_eq]; exact hK n

/-- Uniform-bound form of quantitative $J^A_{\lambda_m}$-asymptotic regularity for inexact HPPA. -/
theorem isRateOfMapAsymptoticRegularity_hppaIter_of_bound_le
    {A : X → Set X} (hA : IsMAccretive A) {u x z : X} {αSeq lamSeq : ℕ → ℝ}
    (hαSeq : ∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1) (hlam : ∀ n, 0 < lamSeq n)
    {eSeq : ℕ → X} {Φ θ₂ σ₃ : ℕ → ℕ} {Λ NΛ : ℕ}
    (hΦ : IsRateOfAsymptoticRegularity (hppaIter A u αSeq lamSeq eSeq x) Φ)
    (h2e : IsH2Error eSeq θ₂) (h3α : IsH3Alpha αSeq σ₃) (h2lam : IsH2Lambda lamSeq Λ NΛ)
    (hz : z ∈ zeroSet A) {Kz : ℕ} (hKz_pos : 1 ≤ Kz)
    (hK : ∀ n, max ‖x - z‖ ‖u - z‖ + ∑ i ∈ Finset.range n, ‖eSeq i‖ ≤ (Kz : ℝ))
    {m Λm : ℕ} (hΛm_pos : 1 ≤ Λm) (hΛm : lamSeq m ≤ (Λm : ℝ)) :
    IsRateOfMapAsymptoticRegularity (resolvent A (lamSeq m))
      (hppaIter A u αSeq lamSeq eSeq x) (vameTheta NΛ Λ Λm (vamePsi Kz σ₃ Φ θ₂)) :=
  isRateOfMapAsymptoticRegularity_resolvent_of_family hA hlam h2lam
    (isRateOfFamilyAsymptoticRegularity_hppaIter_of_bound_le hA hαSeq hlam hΦ h2e h3α hz hKz_pos
      hK) hΛm_pos hΛm

/-- `(H3e_n)` form of quantitative $(J^A_{\lambda_n})$-asymptotic regularity for inexact HPPA. -/
theorem isRateOfFamilyAsymptoticRegularity_hppaIter_of_isH3Error
    {A : X → Set X} (hA : IsMAccretive A) {u x z : X} {αSeq lamSeq : ℕ → ℝ}
    (hαSeq : ∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1) (hlam : ∀ n, 0 < lamSeq n)
    {eSeq : ℕ → X} {Φ θ₂ σ₃ : ℕ → ℕ} {E Kz : ℕ}
    (hΦ : IsRateOfAsymptoticRegularity (hppaIter A u αSeq lamSeq eSeq x) Φ)
    (h2e : IsH2Error eSeq θ₂) (h3e : IsH3Error eSeq E) (h3α : IsH3Alpha αSeq σ₃)
    (hz : z ∈ zeroSet A) (hKz : max ‖x - z‖ ‖u - z‖ + (E : ℝ) ≤ (Kz : ℝ)) :
    IsRateOfFamilyAsymptoticRegularity (fun n ↦ resolvent A (lamSeq n))
      (hppaIter A u αSeq lamSeq eSeq x) (vamePsi Kz σ₃ Φ θ₂) := by
  rw [hppaIter_eq_vameIter_const] at hΦ ⊢
  exact isRateOfFamilyAsymptoticRegularity_vameIter_of_isH3Error hA ⟨le_rfl, zero_lt_one⟩
    (const_contraction_zero u) hαSeq hlam hΦ h2e h3e h3α hz ((hppa_max_eq u x z).symm ▸ hKz)

/-- `(H3e_n)` form of quantitative $J^A_{\lambda_m}$-asymptotic regularity for inexact HPPA. -/
theorem isRateOfMapAsymptoticRegularity_hppaIter_of_isH3Error
    {A : X → Set X} (hA : IsMAccretive A) {u x z : X} {αSeq lamSeq : ℕ → ℝ}
    (hαSeq : ∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1) (hlam : ∀ n, 0 < lamSeq n)
    {eSeq : ℕ → X} {Φ θ₂ σ₃ : ℕ → ℕ} {E Kz Λ NΛ : ℕ}
    (hΦ : IsRateOfAsymptoticRegularity (hppaIter A u αSeq lamSeq eSeq x) Φ)
    (h2e : IsH2Error eSeq θ₂) (h3e : IsH3Error eSeq E) (h3α : IsH3Alpha αSeq σ₃)
    (h2lam : IsH2Lambda lamSeq Λ NΛ) (hz : z ∈ zeroSet A)
    (hKz : max ‖x - z‖ ‖u - z‖ + (E : ℝ) ≤ (Kz : ℝ))
    {m Λm : ℕ} (hΛm_pos : 1 ≤ Λm) (hΛm : lamSeq m ≤ (Λm : ℝ)) :
    IsRateOfMapAsymptoticRegularity (resolvent A (lamSeq m))
      (hppaIter A u αSeq lamSeq eSeq x) (vameTheta NΛ Λ Λm (vamePsi Kz σ₃ Φ θ₂)) :=
  isRateOfMapAsymptoticRegularity_resolvent_of_family hA hlam h2lam
    (isRateOfFamilyAsymptoticRegularity_hppaIter_of_isH3Error hA hαSeq hlam hΦ h2e h3e h3α hz hKz)
    hΛm_pos hΛm

/-- `(H1e_n)` form of quantitative $(J^A_{\lambda_n})$-asymptotic regularity for inexact HPPA with
$K_z \ge \max\{\|x - z\|, \|u - z\|\} + \lceil \sum_{i=0}^{\theta_1(0)} \|e_i\| \rceil + 1$. -/
theorem isRateOfFamilyAsymptoticRegularity_hppaIter
    {A : X → Set X} (hA : IsMAccretive A) {u x z : X} {αSeq lamSeq : ℕ → ℝ}
    (hαSeq : ∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1) (hlam : ∀ n, 0 < lamSeq n)
    {eSeq : ℕ → X} {Φ θ₁ θ₂ σ₃ : ℕ → ℕ} {Kz : ℕ}
    (hΦ : IsRateOfAsymptoticRegularity (hppaIter A u αSeq lamSeq eSeq x) Φ)
    (h1e : IsH1Error eSeq θ₁) (h2e : IsH2Error eSeq θ₂) (h3α : IsH3Alpha αSeq σ₃)
    (hz : z ∈ zeroSet A)
    (hKz : max ‖x - z‖ ‖u - z‖ +
      (Nat.ceil (∑ i ∈ Finset.range (θ₁ 0 + 1), ‖eSeq i‖) : ℝ) + 1 ≤ (Kz : ℝ)) :
    IsRateOfFamilyAsymptoticRegularity (fun n ↦ resolvent A (lamSeq n))
      (hppaIter A u αSeq lamSeq eSeq x) (vamePsi Kz σ₃ Φ θ₂) := by
  rw [hppaIter_eq_vameIter_const] at hΦ ⊢
  exact isRateOfFamilyAsymptoticRegularity_vameIter hA ⟨le_rfl, zero_lt_one⟩
    (const_contraction_zero u) hαSeq hlam hΦ h1e h2e h3α hz ((hppa_max_eq u x z).symm ▸ hKz)

/-- `(H1e_n)` form of quantitative $J^A_{\lambda_m}$-asymptotic regularity for inexact HPPA. -/
theorem isRateOfMapAsymptoticRegularity_hppaIter
    {A : X → Set X} (hA : IsMAccretive A) {u x z : X} {αSeq lamSeq : ℕ → ℝ}
    (hαSeq : ∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1) (hlam : ∀ n, 0 < lamSeq n)
    {eSeq : ℕ → X} {Φ θ₁ θ₂ σ₃ : ℕ → ℕ} {Kz Λ NΛ : ℕ}
    (hΦ : IsRateOfAsymptoticRegularity (hppaIter A u αSeq lamSeq eSeq x) Φ)
    (h1e : IsH1Error eSeq θ₁) (h2e : IsH2Error eSeq θ₂) (h3α : IsH3Alpha αSeq σ₃)
    (h2lam : IsH2Lambda lamSeq Λ NΛ) (hz : z ∈ zeroSet A)
    (hKz : max ‖x - z‖ ‖u - z‖ +
      (Nat.ceil (∑ i ∈ Finset.range (θ₁ 0 + 1), ‖eSeq i‖) : ℝ) + 1 ≤ (Kz : ℝ))
    {m Λm : ℕ} (hΛm_pos : 1 ≤ Λm) (hΛm : lamSeq m ≤ (Λm : ℝ)) :
    IsRateOfMapAsymptoticRegularity (resolvent A (lamSeq m))
      (hppaIter A u αSeq lamSeq eSeq x) (vameTheta NΛ Λ Λm (vamePsi Kz σ₃ Φ θ₂)) :=
  isRateOfMapAsymptoticRegularity_resolvent_of_family hA hlam h2lam
    (isRateOfFamilyAsymptoticRegularity_hppaIter hA hαSeq hlam hΦ h1e h2e h3α hz hKz) hΛm_pos hΛm

/-- Qualitative asymptotic regularity of the inexact HPPA iteration. -/
theorem tendsto_norm_hppaIter_sub_succ_zero
    {A : X → Set X} (hA : IsMAccretive A) (hzer : (zeroSet A).Nonempty) (u : X)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1) (hlam : ∀ n, 0 < lamSeq n)
    {eSeq : ℕ → X} (x : X) (hdiv : ¬ Summable αSeq)
    (h2α : Summable (fun n ↦ |αSeq n - αSeq (n + 1)|)) (he : Summable (fun n ↦ ‖eSeq n‖))
    (hlam_cond : Summable (fun n ↦ |1 - lamSeq (n + 1) / lamSeq n|) ∨
      Summable (fun n ↦ |1 - lamSeq n / lamSeq (n + 1)|) ∨
      (0 < (⨅ n : ℕ, lamSeq n) ∧ Summable (fun n ↦ |lamSeq n - lamSeq (n + 1)|))) :
    Filter.Tendsto
      (fun n ↦ ‖hppaIter A u αSeq lamSeq eSeq x n - hppaIter A u αSeq lamSeq eSeq x (n + 1)‖)
      Filter.atTop (nhds 0) := by
  simp only [hppaIter_eq_vameIter_const]
  exact tendsto_norm_vameIter_sub_succ_zero hA hzer ⟨le_rfl, zero_lt_one⟩
    (const_contraction_zero u) hαSeq hlam x hdiv h2α he hlam_cond

/-- Partial-sum divergence variant of qualitative asymptotic regularity for inexact HPPA. -/
theorem tendsto_norm_hppaIter_sub_succ_zero_of_tendsto_sum_atTop
    {A : X → Set X} (hA : IsMAccretive A) (hzer : (zeroSet A).Nonempty) (u : X)
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1) (hlam : ∀ n, 0 < lamSeq n)
    {eSeq : ℕ → X} (x : X)
    (hdiv : Filter.Tendsto (fun n ↦ ∑ i ∈ Finset.range n, αSeq i) Filter.atTop Filter.atTop)
    (h2α : Summable (fun n ↦ |αSeq n - αSeq (n + 1)|)) (he : Summable (fun n ↦ ‖eSeq n‖))
    (hlam_cond : Summable (fun n ↦ |1 - lamSeq (n + 1) / lamSeq n|) ∨
      Summable (fun n ↦ |1 - lamSeq n / lamSeq (n + 1)|) ∨
      (0 < (⨅ n : ℕ, lamSeq n) ∧ Summable (fun n ↦ |lamSeq n - lamSeq (n + 1)|))) :
    Filter.Tendsto
      (fun n ↦ ‖hppaIter A u αSeq lamSeq eSeq x n - hppaIter A u αSeq lamSeq eSeq x (n + 1)‖)
      Filter.atTop (nhds 0) := by
  simp only [hppaIter_eq_vameIter_const]
  exact tendsto_norm_vameIter_sub_succ_zero_of_tendsto_sum_atTop hA hzer ⟨le_rfl, zero_lt_one⟩
    (const_contraction_zero u) hαSeq hlam x hdiv h2α he hlam_cond

/-- Unconditional qualitative $(J^A_{\lambda_n})$-asymptotic regularity of inexact HPPA. -/
theorem tendsto_norm_hppaIter_sub_resolvent_zero
    {A : X → Set X} (hA : IsMAccretive A) (hzer : (zeroSet A).Nonempty) {u x : X}
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1) (hlam : ∀ n, 0 < lamSeq n)
    {eSeq : ℕ → X}
    (hasreg : Filter.Tendsto
      (fun n ↦ ‖hppaIter A u αSeq lamSeq eSeq x n - hppaIter A u αSeq lamSeq eSeq x (n + 1)‖)
      Filter.atTop (nhds 0))
    (he : Filter.Tendsto (fun n ↦ ‖eSeq n‖) Filter.atTop (nhds 0))
    (hα0 : Filter.Tendsto αSeq Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun n ↦ ‖hppaIter A u αSeq lamSeq eSeq x n -
        resolvent A (lamSeq n) (hppaIter A u αSeq lamSeq eSeq x n)‖)
      Filter.atTop (nhds 0) := by
  simp only [hppaIter_eq_vameIter_const] at hasreg ⊢
  exact tendsto_norm_vameIter_sub_resolvent_zero hA hzer ⟨le_rfl, zero_lt_one⟩
    (const_contraction_zero u) hαSeq hlam hasreg he hα0

/-- Unconditional qualitative $J^A_{\lambda_m}$-asymptotic regularity of inexact HPPA. -/
theorem tendsto_norm_hppaIter_sub_resolvent_const_zero
    {A : X → Set X} (hA : IsMAccretive A) (hzer : (zeroSet A).Nonempty) {u x : X}
    {αSeq lamSeq : ℕ → ℝ} (hαSeq : ∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1) (hlam : ∀ n, 0 < lamSeq n)
    {eSeq : ℕ → X}
    (hasreg : Filter.Tendsto
      (fun n ↦ ‖hppaIter A u αSeq lamSeq eSeq x n - hppaIter A u αSeq lamSeq eSeq x (n + 1)‖)
      Filter.atTop (nhds 0))
    (he : Filter.Tendsto (fun n ↦ ‖eSeq n‖) Filter.atTop (nhds 0))
    (hα0 : Filter.Tendsto αSeq Filter.atTop (nhds 0))
    (hinf : 0 < (⨅ n : ℕ, lamSeq n)) (m : ℕ) :
    Filter.Tendsto
      (fun n ↦ ‖hppaIter A u αSeq lamSeq eSeq x n -
        resolvent A (lamSeq m) (hppaIter A u αSeq lamSeq eSeq x n)‖)
      Filter.atTop (nhds 0) := by
  simp only [hppaIter_eq_vameIter_const] at hasreg ⊢
  exact tendsto_norm_vameIter_sub_resolvent_const_zero hA hzer ⟨le_rfl, zero_lt_one⟩
    (const_contraction_zero u) hαSeq hlam hasreg he hα0 hinf m

end InexactHPPA

end Papers.arxiv_2402_17947
