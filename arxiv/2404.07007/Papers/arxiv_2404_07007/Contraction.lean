module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chiara Cicolani and Cristina Pignotti,
   "Opinion dynamics of two populations with time-delayed coupling", arXiv:2404.07007 (v1),
   https://arxiv.org/abs/2404.07007v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07007.InvariantBounds

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Delay-Window Contraction Lemma (`arXiv:2404.07007`, Sections 2–3)

Formalizes the delay-window contraction result (`\label{case1}`) from Section 2 of Chiara Cicolani
and Cristina Pignotti, *Opinion dynamics of two populations with time-delayed coupling*
(`arXiv:2404.07007v1`), together with autonomous time-shift, population-swap, spatial translation,
and direction-negation symmetries, as well as the uniform step-`n` contraction estimate (`n ≥ 1`)
used in Section 3 for the asymptotic consensus iteration.

## Main declarations

- `Papers.arxiv_2404_07007.contractionSigma`,
  `Papers.arxiv_2404_07007.stepSigma`,
  `Papers.arxiv_2404_07007.contractionFactor`: time-window parameters `σ` (`\label{sigma}`),
  `σ_n`, and contraction coefficient `Γ_1` (`\label{gamma1}`).
- `Papers.arxiv_2404_07007.isGlobalSolution_swap`,
  `Papers.arxiv_2404_07007.isGlobalSolution_timeShift`,
  `Papers.arxiv_2404_07007.shiftKernel`,
  `Papers.arxiv_2404_07007.isGlobalSolution_translate`,
  `Papers.arxiv_2404_07007.minProj_neg`: population-swap, autonomous time-shift, spatial
  translation, and direction-negation symmetries of the coupled system.
- `Papers.arxiv_2404_07007.exists_contraction_on_window`: delay-window contraction result
  (`\label{case1}`, `\label{x}`, `\label{y}`), proving the existence of `Γ_1 ∈ (0, 1)` such that
  both populations contract into `[m_0 + (Γ_1 / 2)(M_0 - m_0), M_0 - (Γ_1 / 2)(M_0 - m_0)]` on
  `[5τ, 6τ]`.
- `Papers.arxiv_2404_07007.step_contraction_uniform`: explicit uniform contraction from step
  `n` (`n ≥ 1`) to step `n + 1`, with contraction factor depending only on `D_n = M_n - m_n` and
  initial parameters.

## Source correspondence

- Translation invariance (`0 < m_0 ≤ M_0` reduction) in `opinion_10_April_2024.tex:382–385`.
- Delay-window contraction (`\label{case1}`, `\label{x}`, `\label{y}`), step-size (`\label{sigma}`),
  intermediate constants (`\label{delta_minus1}`, `\label{delta_minu2}`, `\label{delta_plus1}`,
  `\label{delta_plus2}`), and contraction factor (`\label{gamma1}`) in
  `opinion_10_April_2024.tex:389–737`.
- Iterative step-`n` contraction (`\label{mn}`, `\label{Mn}`) in
  `opinion_10_April_2024.tex:763–778`.
-/

@[expose] public section

open Set Filter Metric Real
open scoped Topology InnerProductSpace BigOperators

namespace Papers.arxiv_2404_07007

section ContractionConstants

/-- Time-window parameter `σ = min { τ, D / (4 Λ B) }` (`\label{sigma}`). -/
noncomputable def contractionSigma (τ Λ B D : ℝ) : ℝ :=
  min τ (D / (4 * Λ * B))

lemma contractionSigma_def (τ Λ B D : ℝ) :
    contractionSigma τ Λ B D = min τ (D / (4 * Λ * B)) := rfl

/-- Explicit contraction coefficient
`Γ_1 = (1 / (8 N^4)) * (Γ / Λ)^4 * exp(-6 τ Λ) * (1 - exp(-Λ τ))^3 * (1 - exp(-Λ σ))`
(`\label{gamma1}`). -/
noncomputable def contractionFactor (N : ℕ) (τ Γ Λ σ : ℝ) : ℝ :=
  (1 / (8 * (N : ℝ) ^ 4)) * (Γ / Λ) ^ 4 * exp (-6 * τ * Λ) *
    (1 - exp (-Λ * τ)) ^ 3 * (1 - exp (-Λ * σ))

lemma contractionFactor_def (N : ℕ) (τ Γ Λ σ : ℝ) :
    contractionFactor N τ Γ Λ σ =
      (1 / (8 * (N : ℝ) ^ 4)) * (Γ / Λ) ^ 4 * exp (-6 * τ * Λ) *
        (1 - exp (-Λ * τ)) ^ 3 * (1 - exp (-Λ * σ)) := rfl

private lemma one_sub_exp_neg_mul_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < 1 - exp (-a * b) := by
  have hneg : -a * b < 0 := by nlinarith
  linarith [exp_lt_one_iff.mpr hneg]

private lemma one_sub_exp_neg_mul_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ 1 - exp (-a * b) := by
  have hnonpos : -a * b ≤ 0 := by nlinarith
  linarith [exp_le_one_iff.mpr hnonpos]

private lemma one_sub_exp_neg_mul_le_one (a b : ℝ) : 1 - exp (-a * b) ≤ 1 := by
  linarith [exp_pos (-a * b)]

lemma contractionFactor_mem_Ioo {N : ℕ} (hN : 2 ≤ N) {τ Γ Λ σ : ℝ}
    (hτ : 0 < τ) (hΓ : 0 < Γ) (hΓΛ : Γ ≤ Λ) (hσ : 0 < σ) :
    contractionFactor N τ Γ Λ σ ∈ Ioo 0 1 := by
  have hΛ : 0 < Λ := hΓ.trans_le hΓΛ
  have h1_pos : 0 < 1 / (8 * (N : ℝ) ^ 4) := by
    have : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    positivity
  have h1_lt : 1 / (8 * (N : ℝ) ^ 4) < 1 := by
    have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hpow : (1 : ℝ) ≤ (N : ℝ) ^ 4 := one_le_pow₀ (by linarith)
    rw [div_lt_one (by positivity)]; linarith
  have h2_le : (Γ / Λ) ^ 4 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hΛ).mpr hΓΛ)
  have h3_le : exp (-6 * τ * Λ) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  have h4_pos : 0 < (1 - exp (-Λ * τ)) ^ 3 := pow_pos (one_sub_exp_neg_mul_pos hΛ hτ) 3
  have h4_le : (1 - exp (-Λ * τ)) ^ 3 ≤ 1 :=
    pow_le_one₀ (one_sub_exp_neg_mul_pos hΛ hτ).le (one_sub_exp_neg_mul_le_one Λ τ)
  have h5_le : 1 - exp (-Λ * σ) ≤ 1 := one_sub_exp_neg_mul_le_one Λ σ
  refine ⟨?_, ?_⟩
  · unfold contractionFactor; have h5_pos := one_sub_exp_neg_mul_pos hΛ hσ; positivity
  · unfold contractionFactor
    have hp1 := mul_le_of_le_one_right h1_pos.le h2_le
    have hp2 := (mul_le_of_le_one_right (by positivity) h3_le).trans hp1
    have hp3 := (mul_le_of_le_one_right (by positivity) h4_le).trans hp2
    exact ((mul_le_of_le_one_right (by positivity) h5_le).trans hp3).trans_lt h1_lt

lemma contractionFactor_mono_sigma {N : ℕ} {τ Γ Λ σ₁ σ₂ : ℝ}
    (hτ : 0 ≤ τ) (hΛ : 0 ≤ Λ) (hσ : σ₁ ≤ σ₂) :
    contractionFactor N τ Γ Λ σ₁ ≤ contractionFactor N τ Γ Λ σ₂ := by
  unfold contractionFactor
  have h4 : 0 ≤ (1 - exp (-Λ * τ)) ^ 3 := pow_nonneg (one_sub_exp_neg_mul_nonneg hΛ hτ) 3
  have hbase : 0 ≤ (1 / (8 * (N : ℝ) ^ 4)) * (Γ / Λ) ^ 4 * exp (-6 * τ * Λ) *
      (1 - exp (-Λ * τ)) ^ 3 := by positivity
  have hexp : exp (-Λ * σ₂) ≤ exp (-Λ * σ₁) := exp_le_exp.mpr (by nlinarith)
  exact mul_le_mul_of_nonneg_left (by linarith) hbase

/-- Denominator comparison `(N - 1)(M - 1)(N + h - 1)(M + k - 1) ≤ 4 (max N M)^4`. -/
lemma denom_prod_le_four_max_pow_four {N M k h : ℕ} (hkN : k < N) (hhM : h < M) :
    ((N - 1 : ℕ) : ℝ) * ((M - 1 : ℕ) : ℝ) * ((N + h - 1 : ℕ) : ℝ) * ((M + k - 1 : ℕ) : ℝ) ≤
      4 * ((max N M : ℕ) : ℝ) ^ 4 := by
  set K := max N M
  have h1 : N - 1 ≤ K := (Nat.sub_le N 1).trans (le_max_left N M)
  have h2 : M - 1 ≤ K := (Nat.sub_le M 1).trans (le_max_right N M)
  have h3 : N + h - 1 ≤ 2 * K := by omega
  have h4 : M + k - 1 ≤ 2 * K := by omega
  have hp : (N - 1) * (M - 1) * (N + h - 1) * (M + k - 1) ≤ 4 * K ^ 4 := by
    calc (N - 1) * (M - 1) * (N + h - 1) * (M + k - 1)
        ≤ K * K * (2 * K) * (2 * K) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
      _ = 4 * K ^ 4 := by ring
  exact_mod_cast hp

/-- Uniform step-size parameter `σ_n = min { τ, D / (4 Λ (D_0 + 1)) }` for iterative contraction. -/
noncomputable def stepSigma (τ Λ D₀ D : ℝ) : ℝ := min τ (D / (4 * Λ * (D₀ + 1)))

lemma stepSigma_def (τ Λ D₀ D : ℝ) :
    stepSigma τ Λ D₀ D = min τ (D / (4 * Λ * (D₀ + 1))) := rfl

private lemma inv_nat_mem_Icc {n : ℕ} (hn : 1 ≤ n) : ((n : ℝ)⁻¹) ∈ Icc (0 : ℝ) 1 :=
  ⟨by positivity, inv_le_one_of_one_le₀ (by exact_mod_cast hn)⟩

private lemma mul_mem_Icc_zero_one {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) : a * b ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg ha.1 hb.1, (mul_le_mul_of_nonneg_left hb.2 ha.1).trans (by linarith [ha.2])⟩

private lemma hop_factors_mem_Icc {N M k h : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M)
    {τ Γ Λ σ : ℝ} (hτ : 0 ≤ τ) (hΓ : 0 ≤ Γ) (hΓΛ : Γ ≤ Λ) (hΛ : 0 < Λ) (hσ : 0 ≤ σ) :
    ((N - 1 : ℕ) : ℝ)⁻¹ ∈ Icc (0 : ℝ) 1 ∧ ((M - 1 : ℕ) : ℝ)⁻¹ ∈ Icc (0 : ℝ) 1 ∧
      ((N + h - 1 : ℕ) : ℝ)⁻¹ ∈ Icc (0 : ℝ) 1 ∧ ((M + k - 1 : ℕ) : ℝ)⁻¹ ∈ Icc (0 : ℝ) 1 ∧
      (Γ / Λ) ∈ Icc (0 : ℝ) 1 ∧ (1 - exp (-Λ * τ)) ∈ Icc (0 : ℝ) 1 ∧
      (1 - exp (-Λ * σ)) ∈ Icc (0 : ℝ) 1 :=
  ⟨inv_nat_mem_Icc (by omega), inv_nat_mem_Icc (by omega),
    inv_nat_mem_Icc (by omega), inv_nat_mem_Icc (by omega),
    ⟨by positivity, (div_le_one hΛ).mpr hΓΛ⟩,
    ⟨one_sub_exp_neg_mul_nonneg hΛ.le hτ, one_sub_exp_neg_mul_le_one Λ τ⟩,
    ⟨one_sub_exp_neg_mul_nonneg hΛ.le hσ, one_sub_exp_neg_mul_le_one Λ σ⟩⟩

lemma contractionFactor_le_four_hop {N M k h : ℕ}
    (hN : 2 ≤ N) (hM : 2 ≤ M) (hkN : k < N) (hhM : h < M)
    {τ Λ σ : ℝ} (Γ : ℝ) (hτ : 0 ≤ τ) (hΛ : 0 < Λ) (hσ : 0 ≤ σ) :
    contractionFactor (max N M) τ Γ Λ σ ≤
      ((N - 1 : ℕ) : ℝ)⁻¹ * ((M - 1 : ℕ) : ℝ)⁻¹ *
        ((N + h - 1 : ℕ) : ℝ)⁻¹ * ((M + k - 1 : ℕ) : ℝ)⁻¹ *
        (Γ / Λ) ^ 4 * exp (-6 * τ * Λ) * (1 - exp (-Λ * τ)) ^ 3 * (1 - exp (-Λ * σ)) := by
  set P : ℝ :=
    ((N - 1 : ℕ) : ℝ) * ((M - 1 : ℕ) : ℝ) * ((N + h - 1 : ℕ) : ℝ) * ((M + k - 1 : ℕ) : ℝ)
  have h1 : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2 : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h3 : (0 : ℝ) < ((N + h - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h4 : (0 : ℝ) < ((M + k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hP_pos : 0 < P := by positivity
  have hP_le : P ≤ 8 * ((max N M : ℕ) : ℝ) ^ 4 := by
    have hd := denom_prod_le_four_max_pow_four (k := k) (h := h) hkN hhM
    have hpow : 0 ≤ ((max N M : ℕ) : ℝ) ^ 4 := by positivity
    linarith
  have hinv : 1 / (8 * ((max N M : ℕ) : ℝ) ^ 4) ≤
      ((N - 1 : ℕ) : ℝ)⁻¹ * ((M - 1 : ℕ) : ℝ)⁻¹ *
        ((N + h - 1 : ℕ) : ℝ)⁻¹ * ((M + k - 1 : ℕ) : ℝ)⁻¹ := by
    rw [one_div]; simpa only [P, mul_inv] using inv_anti₀ hP_pos hP_le
  have h1 := one_sub_exp_neg_mul_nonneg hΛ.le hτ
  have h2 := one_sub_exp_neg_mul_nonneg hΛ.le hσ
  have hm := mul_le_mul_of_nonneg_right hinv (by positivity :
    0 ≤ (Γ / Λ) ^ 4 * exp (-6 * τ * Λ) * (1 - exp (-Λ * τ)) ^ 3 * (1 - exp (-Λ * σ)))
  rw [contractionFactor_def]; linarith

private lemma half_contractionFactor_mul_le {N M k h : ℕ}
    (hN : 2 ≤ N) (hM : 2 ≤ M) (hkN : k < N) (hhM : h < M)
    {τ Λ σ D₀ : ℝ} (Γ : ℝ) (hτ : 0 ≤ τ) (hΛ : 0 < Λ) (hσ : 0 ≤ σ) (hD₀ : 0 ≤ D₀) :
    (contractionFactor (max N M) τ Γ Λ σ / 2) * D₀ ≤
      ((N - 1 : ℕ) : ℝ)⁻¹ * ((M - 1 : ℕ) : ℝ)⁻¹ *
        ((N + h - 1 : ℕ) : ℝ)⁻¹ * ((M + k - 1 : ℕ) : ℝ)⁻¹ *
        (Γ / Λ) ^ 4 * (1 - exp (-Λ * τ)) ^ 3 * (1 - exp (-Λ * σ)) *
        ((D₀ / 2) * exp (-6 * τ * Λ)) := by
  have hm := mul_le_mul_of_nonneg_right
    (contractionFactor_le_four_hop hN hM hkN hhM Γ hτ hΛ hσ) (by linarith : 0 ≤ D₀ / 2)
  linarith

end ContractionConstants

section Symmetries

variable {d N M k h : ℕ}

/-- Spatial shift of an influence kernel by a vector `c ∈ ℝ^d`:
`shiftKernel K c (z₁, z₂) = K (z₁ - c, z₂ - c)`. -/
def shiftKernel (K : EuclideanVec d × EuclideanVec d → ℝ) (c : EuclideanVec d)
    (p : EuclideanVec d × EuclideanVec d) : ℝ :=
  K (p.1 - c, p.2 - c)

@[simp]
lemma shiftKernel_apply (K : EuclideanVec d × EuclideanVec d → ℝ) (c : EuclideanVec d)
    (z₁ z₂ : EuclideanVec d) :
    shiftKernel K c (z₁, z₂) = K (z₁ - c, z₂ - c) := rfl

lemma isInfluenceKernel_shiftKernel {K : EuclideanVec d × EuclideanVec d → ℝ}
    (hK : IsInfluenceKernel K) (c : EuclideanVec d) :
    IsInfluenceKernel (shiftKernel K c) where
  continuous_kernel :=
    hK.continuous_kernel.comp ((continuous_fst.sub continuous_const).prodMk
      (continuous_snd.sub continuous_const))
  pos p := hK.pos (p.1 - c, p.2 - c)
  bddAbove_range := by
    obtain ⟨B, hB⟩ := hK.bddAbove_range
    refine ⟨B, ?_⟩; rintro _ ⟨p, rfl⟩; exact hB ⟨(p.1 - c, p.2 - c), rfl⟩

lemma kernelSup_shiftKernel (K : EuclideanVec d × EuclideanVec d → ℝ) (c : EuclideanVec d) :
    kernelSup (shiftKernel K c) = kernelSup K := by
  rw [kernelSup_def, kernelSup_def]; congr 1; ext r; simp only [mem_range, shiftKernel]
  exact ⟨fun ⟨p, hp⟩ ↦ ⟨(p.1 - c, p.2 - c), hp⟩,
    fun ⟨p, hp⟩ ↦ ⟨(p.1 + c, p.2 + c), by simpa using hp⟩⟩

lemma maxWeight_shiftKernel (ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ)
    (c : EuclideanVec d) :
    maxWeight (shiftKernel ψ c) (shiftKernel ψStar c) (shiftKernel φ c) (shiftKernel φStar c) =
      maxWeight ψ ψStar φ φStar := by
  simp [maxWeight_def, kernelSup_shiftKernel]

lemma maxWeight_swap (ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ) :
    maxWeight ψStar ψ φStar φ = maxWeight ψ ψStar φ φStar := by
  simp only [maxWeight_def]
  rw [max_comm (kernelSup ψStar) (kernelSup ψ), max_comm (kernelSup φStar) (kernelSup φ)]

lemma minWeight_swap (ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ) (R : ℝ) :
    minWeight ψStar ψ φStar φ R = minWeight ψ ψStar φ φStar R := by
  simp only [minWeight_def]
  rw [min_comm (kernelMinOnBall ψStar R) (kernelMinOnBall ψ R),
    min_comm (kernelMinOnBall φStar R) (kernelMinOnBall φ R)]

/-- Population-swap symmetry of `(1.1)`: exchanging `(x, N, k, ψ, φ)` with `(y, M, h, ψ*, φ*)`
preserves `IsGlobalSolution`. -/
theorem isGlobalSolution_swap {τ : ℝ}
    {ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ}
    {x : ℝ → Fin N → EuclideanVec d} {y : ℝ → Fin M → EuclideanVec d}
    (hsol : IsGlobalSolution N M k h τ ψ ψStar φ φStar x y) :
    IsGlobalSolution M N h k τ ψStar ψ φStar φ y x where
  continuousOn_leader_x := hsol.continuousOn_leader_y
  continuousOn_follower_x := hsol.continuousOn_follower_y
  continuousOn_leader_y := hsol.continuousOn_leader_x
  continuousOn_follower_y := hsol.continuousOn_follower_x
  hasDerivAt_x j t ht := by
    refine (hsol.hasDerivAt_y j t ht).congr_deriv ?_
    rw [rhsY_def, rhsX_def]; refine congrArg₂ _ ?_ ?_
    · exact Finset.sum_congr rfl fun l _ ↦ by simp [weightB_def, weightA_def, add_comm M k]
    · split_ifs
      · exact Finset.sum_congr rfl fun l _ ↦ by
          simp [weightEta_apply, weightEps_apply, add_comm M k]
      · rfl
  hasDerivAt_y i t ht := by
    refine (hsol.hasDerivAt_x i t ht).congr_deriv ?_
    rw [rhsX_def, rhsY_def]; refine congrArg₂ _ ?_ ?_
    · exact Finset.sum_congr rfl fun l _ ↦ by simp [weightA_def, weightB_def, add_comm N h]
    · split_ifs
      · exact Finset.sum_congr rfl fun l _ ↦ by
          simp [weightEps_apply, weightEta_apply, add_comm N h]
      · rfl

lemma stepProjSet_swap (k h : ℕ) (τ : ℝ)
    (x : ℝ → Fin N → EuclideanVec d) (y : ℝ → Fin M → EuclideanVec d)
    (v : EuclideanVec d) (n : ℕ) :
    stepProjSet h k τ y x v n = stepProjSet k h τ x y v n := by
  ext r; simp only [stepProjSet_def, mem_union]; tauto

lemma minProj_swap (k h : ℕ) (τ : ℝ)
    (x : ℝ → Fin N → EuclideanVec d) (y : ℝ → Fin M → EuclideanVec d)
    (v : EuclideanVec d) (n : ℕ) :
    minProj h k τ y x v n = minProj k h τ x y v n := by
  rw [minProj_def, minProj_def, stepProjSet_swap]

lemma maxProj_swap (k h : ℕ) (τ : ℝ)
    (x : ℝ → Fin N → EuclideanVec d) (y : ℝ → Fin M → EuclideanVec d)
    (v : EuclideanVec d) (n : ℕ) :
    maxProj h k τ y x v n = maxProj k h τ x y v n := by
  rw [maxProj_def, maxProj_def, stepProjSet_swap]

/-- Direction-negation identity `minProj ... (-v) n = -maxProj ... v n`. -/
lemma minProj_neg (k h : ℕ) (τ : ℝ)
    (x : ℝ → Fin N → EuclideanVec d) (y : ℝ → Fin M → EuclideanVec d)
    (v : EuclideanVec d) (n : ℕ) :
    minProj k h τ x y (-v) n = -maxProj k h τ x y v n := by
  have h1 := maxProj_neg k h τ x y (-v) n; rw [neg_neg] at h1; linarith

lemma initNormSet_swap (k h : ℕ) (τ : ℝ)
    (x : ℝ → Fin N → EuclideanVec d) (y : ℝ → Fin M → EuclideanVec d) :
    initNormSet h k τ y x = initNormSet k h τ x y := by
  ext r; simp only [initNormSet_def, mem_union]; tauto

lemma initNormBound_swap (k h : ℕ) (τ : ℝ)
    (x : ℝ → Fin N → EuclideanVec d) (y : ℝ → Fin M → EuclideanVec d) :
    initNormBound h k τ y x = initNormBound k h τ x y := by
  rw [initNormBound_def, initNormBound_def, initNormSet_swap]

/-- Spatial translation symmetry: adding a constant vector `c ∈ ℝ^d` to every opinion trajectory
while shifting the four influence kernels by `c` preserves `IsGlobalSolution`. -/
theorem isGlobalSolution_translate {τ : ℝ}
    {ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ}
    {x : ℝ → Fin N → EuclideanVec d} {y : ℝ → Fin M → EuclideanVec d}
    (hsol : IsGlobalSolution N M k h τ ψ ψStar φ φStar x y) (c : EuclideanVec d) :
    IsGlobalSolution N M k h τ
      (shiftKernel ψ c) (shiftKernel ψStar c) (shiftKernel φ c) (shiftKernel φStar c)
      (fun t i ↦ x t i + c) (fun t j ↦ y t j + c) where
  continuousOn_leader_x i hi := (hsol.continuousOn_leader_x i hi).add continuousOn_const
  continuousOn_follower_x i hi := (hsol.continuousOn_follower_x i hi).add continuousOn_const
  continuousOn_leader_y j hj := (hsol.continuousOn_leader_y j hj).add continuousOn_const
  continuousOn_follower_y j hj := (hsol.continuousOn_follower_y j hj).add continuousOn_const
  hasDerivAt_x i t ht := by
    refine ((hsol.hasDerivAt_x i t ht).add_const c).congr_deriv ?_
    rw [rhsX_def, rhsX_def]; refine congrArg₂ _ ?_ ?_
    · exact Finset.sum_congr rfl fun j _ ↦ by
        rw [weightA_def, weightA_def]; simp [shiftKernel, add_sub_add_right_eq_sub]
    · split_ifs
      · exact Finset.sum_congr rfl fun j _ ↦ by
          simp [weightEps_apply, shiftKernel, add_sub_add_right_eq_sub]
      · rfl
  hasDerivAt_y j t ht := by
    refine ((hsol.hasDerivAt_y j t ht).add_const c).congr_deriv ?_
    rw [rhsY_def, rhsY_def]; refine congrArg₂ _ ?_ ?_
    · exact Finset.sum_congr rfl fun l _ ↦ by
        rw [weightB_def, weightB_def]; simp [shiftKernel, add_sub_add_right_eq_sub]
    · split_ifs
      · exact Finset.sum_congr rfl fun l _ ↦ by
          simp [weightEta_apply, shiftKernel, add_sub_add_right_eq_sub]
      · rfl

/-- Autonomous time-shift symmetry: shifting time by `t₀ ≥ 0` preserves `IsGlobalSolution`. -/
theorem isGlobalSolution_timeShift {τ t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    {ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ}
    {x : ℝ → Fin N → EuclideanVec d} {y : ℝ → Fin M → EuclideanVec d}
    (hsol : IsGlobalSolution N M k h τ ψ ψStar φ φStar x y) :
    IsGlobalSolution N M k h τ ψ ψStar φ φStar
      (fun t ↦ x (t + t₀)) (fun t ↦ y (t + t₀)) where
  continuousOn_leader_x i hi := (hsol.continuousOn_leader_x i hi).comp
    (continuous_id.add continuous_const).continuousOn
    (fun _ (ht : -τ ≤ _) ↦ by change -τ ≤ _; linarith)
  continuousOn_follower_x i hi := (hsol.continuousOn_follower_x i hi).comp
    (continuous_id.add continuous_const).continuousOn
    (fun _ (ht : 0 ≤ _) ↦ by change 0 ≤ _; linarith)
  continuousOn_leader_y j hj := (hsol.continuousOn_leader_y j hj).comp
    (continuous_id.add continuous_const).continuousOn
    (fun _ (ht : -τ ≤ _) ↦ by change -τ ≤ _; linarith)
  continuousOn_follower_y j hj := (hsol.continuousOn_follower_y j hj).comp
    (continuous_id.add continuous_const).continuousOn
    (fun _ (ht : 0 ≤ _) ↦ by change 0 ≤ _; linarith)
  hasDerivAt_x i t ht := by
    refine ((hsol.hasDerivAt_x i (t + t₀) (by linarith)).comp_add_const t t₀).congr_deriv ?_
    rw [rhsX_def, rhsX_def]; refine congrArg₂ _ rfl ?_
    split_ifs
    · exact Finset.sum_congr rfl fun j _ ↦ by
        simp [weightEps_apply, show t + t₀ - τ = t - τ + t₀ by ring]
    · rfl
  hasDerivAt_y j t ht := by
    refine ((hsol.hasDerivAt_y j (t + t₀) (by linarith)).comp_add_const t t₀).congr_deriv ?_
    rw [rhsY_def, rhsY_def]; refine congrArg₂ _ rfl ?_
    split_ifs
    · exact Finset.sum_congr rfl fun l _ ↦ by
        simp [weightEta_apply, show t + t₀ - τ = t - τ + t₀ by ring]
    · rfl

lemma stepProjSet_timeShift_step (k h : ℕ) (τ : ℝ)
    (x : ℝ → Fin N → EuclideanVec d) (y : ℝ → Fin M → EuclideanVec d)
    (v : EuclideanVec d) (n m : ℕ) :
    stepProjSet k h τ (fun t ↦ x (t + 6 * (n : ℝ) * τ))
      (fun t ↦ y (t + 6 * (n : ℝ) * τ)) v m = stepProjSet k h τ x y v (m + n) := by
  have hPt : 6 * (m : ℝ) * τ + 6 * (n : ℝ) * τ = 6 * ((m + n : ℕ) : ℝ) * τ := by push_cast; ring
  ext r
  simp only [stepProjSet_def, stepInterval_def, mem_union, mem_iUnion, mem_image, mem_Icc,
    mem_singleton_iff, Nat.cast_add, hPt]
  constructor
  · rintro (((⟨i, t, ⟨ht1, ht2⟩, rfl⟩ | ⟨i, rfl⟩) | ⟨j, t, ⟨ht1, ht2⟩, rfl⟩) | ⟨j, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨i, t + 6 * (n : ℝ) * τ, ⟨by linarith, by linarith⟩, rfl⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))
    · exact Or.inl (Or.inr ⟨j, t + 6 * (n : ℝ) * τ, ⟨by linarith, by linarith⟩, rfl⟩)
    · exact Or.inr ⟨j, rfl⟩
  · rintro (((⟨i, s, ⟨hs1, hs2⟩, rfl⟩ | ⟨i, rfl⟩) | ⟨j, s, ⟨hs1, hs2⟩, rfl⟩) | ⟨j, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨i, s - 6 * (n : ℝ) * τ, ⟨by linarith, by linarith⟩,
        by rw [show s - 6 * (n : ℝ) * τ + 6 * (n : ℝ) * τ = s by ring]⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))
    · exact Or.inl (Or.inr ⟨j, s - 6 * (n : ℝ) * τ, ⟨by linarith, by linarith⟩,
        by rw [show s - 6 * (n : ℝ) * τ + 6 * (n : ℝ) * τ = s by ring]⟩)
    · exact Or.inr ⟨j, rfl⟩

lemma minProj_timeShift_step (k h : ℕ) (τ : ℝ)
    (x : ℝ → Fin N → EuclideanVec d) (y : ℝ → Fin M → EuclideanVec d)
    (v : EuclideanVec d) (n m : ℕ) :
    minProj k h τ (fun t ↦ x (t + 6 * (n : ℝ) * τ))
      (fun t ↦ y (t + 6 * (n : ℝ) * τ)) v m = minProj k h τ x y v (m + n) := by
  rw [minProj_def, minProj_def, stepProjSet_timeShift_step]

lemma maxProj_timeShift_step (k h : ℕ) (τ : ℝ)
    (x : ℝ → Fin N → EuclideanVec d) (y : ℝ → Fin M → EuclideanVec d)
    (v : EuclideanVec d) (n m : ℕ) :
    maxProj k h τ (fun t ↦ x (t + 6 * (n : ℝ) * τ))
      (fun t ↦ y (t + 6 * (n : ℝ) * τ)) v m = maxProj k h τ x y v (m + n) := by
  rw [maxProj_def, maxProj_def, stepProjSet_timeShift_step]

lemma stepProjSet_translate (k h : ℕ) (τ : ℝ)
    (x : ℝ → Fin N → EuclideanVec d) (y : ℝ → Fin M → EuclideanVec d)
    (c v : EuclideanVec d) (n : ℕ) :
    stepProjSet k h τ (fun t i ↦ x t i + c) (fun t j ↦ y t j + c) v n =
      (fun r ↦ r + ⟪c, v⟫_ℝ) '' stepProjSet k h τ x y v n := by
  ext r
  simp only [stepProjSet_def, mem_union, mem_iUnion, mem_image, mem_singleton_iff, inner_add_left]
  constructor
  · rintro (((⟨i, t, ht, rfl⟩ | ⟨i, rfl⟩) | ⟨j, t, ht, rfl⟩) | ⟨j, rfl⟩)
    · exact ⟨⟪x t i.1, v⟫_ℝ, Or.inl (Or.inl (Or.inl ⟨i, t, ht, rfl⟩)), rfl⟩
    · exact ⟨⟪x (6 * (n : ℝ) * τ) i.1, v⟫_ℝ, Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)), rfl⟩
    · exact ⟨⟪y t j.1, v⟫_ℝ, Or.inl (Or.inr ⟨j, t, ht, rfl⟩), rfl⟩
    · exact ⟨⟪y (6 * (n : ℝ) * τ) j.1, v⟫_ℝ, Or.inr ⟨j, rfl⟩, rfl⟩
  · rintro ⟨u, (((⟨i, t, ht, rfl⟩ | ⟨i, rfl⟩) | ⟨j, t, ht, rfl⟩) | ⟨j, rfl⟩), rfl⟩
    · exact Or.inl (Or.inl (Or.inl ⟨i, t, ht, rfl⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))
    · exact Or.inl (Or.inr ⟨j, t, ht, rfl⟩)
    · exact Or.inr ⟨j, rfl⟩

lemma minProj_translate (hN : 0 < N) {τ : ℝ} (hτ : 0 ≤ τ)
    {ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ}
    {x : ℝ → Fin N → EuclideanVec d} {y : ℝ → Fin M → EuclideanVec d}
    (hsol : IsGlobalSolution N M k h τ ψ ψStar φ φStar x y)
    (c v : EuclideanVec d) (n : ℕ) :
    minProj k h τ (fun t i ↦ x t i + c) (fun t j ↦ y t j + c) v n =
      minProj k h τ x y v n + ⟪c, v⟫_ℝ := by
  have hc := isCompact_stepProjSet hτ hsol v n
  have hne := stepProjSet_nonempty (k := k) (h := h) hN hτ x y v n
  have hmono : Monotone (fun r : ℝ ↦ r + ⟪c, v⟫_ℝ) := fun _ _ hab ↦ by dsimp only; linarith
  have hcont : Continuous (fun r : ℝ ↦ r + ⟪c, v⟫_ℝ) := by fun_prop
  rw [minProj_def, stepProjSet_translate, ← hmono.map_csInf_of_continuousAt
    hcont.continuousAt hne hc.bddBelow, ← minProj_def]

lemma maxProj_translate (hN : 0 < N) {τ : ℝ} (hτ : 0 ≤ τ)
    {ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ}
    {x : ℝ → Fin N → EuclideanVec d} {y : ℝ → Fin M → EuclideanVec d}
    (hsol : IsGlobalSolution N M k h τ ψ ψStar φ φStar x y)
    (c v : EuclideanVec d) (n : ℕ) :
    maxProj k h τ (fun t i ↦ x t i + c) (fun t j ↦ y t j + c) v n =
      maxProj k h τ x y v n + ⟪c, v⟫_ℝ := by
  have hc := isCompact_stepProjSet hτ hsol v n
  have hne := stepProjSet_nonempty (k := k) (h := h) hN hτ x y v n
  have hmono : Monotone (fun r : ℝ ↦ r + ⟪c, v⟫_ℝ) := fun _ _ hab ↦ by dsimp only; linarith
  have hcont : Continuous (fun r : ℝ ↦ r + ⟪c, v⟫_ℝ) := by fun_prop
  rw [maxProj_def, stepProjSet_translate, ← hmono.map_csSup_of_continuousAt
    hcont.continuousAt hne hc.bddAbove, ← maxProj_def]

end Symmetries

section SingleHopPropagation

variable {d N M k h : ℕ}

/-- Splitting helper: if `w j ≥ 0`, `∑_{j ∈ S} w j ≤ Λ`, `g j ≤ M₀` for `j ∈ S`, and for some
`j₀ ∈ S` we have `w j₀ ≥ γ` and `g j₀ ≤ M₀ - E` (`E ≥ 0`), then
`∑_{j ∈ S} w j * (g j - u) ≤ Λ * (M₀ - u) - γ * E` whenever `u ≤ M₀`. -/
private lemma sum_weighted_defect_le {ι : Type*} {S : Finset ι}
    {w g : ι → ℝ} {j₀ : ι} {Λ M₀ u γ E : ℝ}
    (hj₀ : j₀ ∈ S)
    (hw_nn : ∀ j ∈ S, 0 ≤ w j)
    (hw_sum : ∑ j ∈ S, w j ≤ Λ)
    (hw_j₀ : γ ≤ w j₀)
    (hE : 0 ≤ E)
    (hu : u ≤ M₀)
    (hg_le : ∀ j ∈ S, g j ≤ M₀)
    (hg_j₀ : g j₀ ≤ M₀ - E) :
    ∑ j ∈ S, w j * (g j - u) ≤ Λ * (M₀ - u) - γ * E := by
  classical
  have hw0_nn : 0 ≤ w j₀ := hw_nn j₀ hj₀
  have hsplit_g := Finset.add_sum_erase S (fun j ↦ w j * (g j - u)) hj₀
  have hsplit_w := Finset.add_sum_erase S w hj₀
  have herase_le : ∑ j ∈ S.erase j₀, w j * (g j - u) ≤
      (∑ j ∈ S.erase j₀, w j) * (M₀ - u) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjS := Finset.mem_of_mem_erase hj
    exact mul_le_mul_of_nonneg_left (by linarith [hg_le j hjS]) (hw_nn j hjS)
  have hj₀_le : w j₀ * (g j₀ - u) ≤ w j₀ * (M₀ - u) - w j₀ * E := by
    have : g j₀ - u ≤ (M₀ - u) - E := by linarith
    have hm := mul_le_mul_of_nonneg_left this hw0_nn
    linarith
  have hγ_le : γ * E ≤ w j₀ * E := mul_le_mul_of_nonneg_right hw_j₀ hE
  have hw_prod : (∑ j ∈ S, w j) * (M₀ - u) ≤ Λ * (M₀ - u) :=
    mul_le_mul_of_nonneg_right hw_sum (sub_nonneg.mpr hu)
  have hsum_id : w j₀ * (M₀ - u) + (∑ j ∈ S.erase j₀, w j) * (M₀ - u) =
      (∑ j ∈ S, w j) * (M₀ - u) := by
    rw [← add_mul, hsplit_w]
  linarith

private lemma gronwall_defect_on_Icc {g g' : ℝ → ℝ} {a b Λ M₀ γ E : ℝ}
    (hΛ : 0 < Λ) (hg_cont : ContinuousOn g (Icc a b)) (hg_le : ∀ s ∈ Icc a b, g s ≤ M₀)
    (hg_deriv : ∀ s ∈ Ioc a b, HasDerivAt g (g' s) s)
    (hineq : ∀ s ∈ Ioc a b, g' s ≤ Λ * (M₀ - g s) - γ * E) :
    ∀ t ∈ Icc a b, g t ≤ M₀ - (γ / Λ) * E * (1 - exp (-Λ * (t - a))) := fun t ht ↦ by
  by_cases hab : a ≤ b
  · have hB_ineq : ∀ s ∈ Ioc a b, g' s ≤ Λ * (M₀ - (γ / Λ) * E) - Λ * g s := fun s hs ↦ by
      have h1 := hineq s hs
      have h2 : Λ * (M₀ - (γ / Λ) * E) - Λ * g s = Λ * (M₀ - g s) - γ * E := by
        field_simp [hΛ.ne']; ring
      linarith
    have hgr := gronwall_upper_affine hg_cont hg_deriv hB_ineq t ht
    have hga : g a ≤ M₀ := hg_le a ⟨le_rfl, hab⟩
    have hexp_pos : 0 ≤ exp (-Λ * (t - a)) := (exp_pos _).le
    calc g t ≤ exp (-Λ * (t - a)) * g a + (M₀ - (γ / Λ) * E) * (1 - exp (-Λ * (t - a))) := hgr
      _ ≤ exp (-Λ * (t - a)) * M₀ + (M₀ - (γ / Λ) * E) * (1 - exp (-Λ * (t - a))) := by gcongr
      _ = M₀ - (γ / Λ) * E * (1 - exp (-Λ * (t - a))) := by ring
  · exact False.elim (hab (ht.1.trans ht.2))

private lemma gronwall_persist_on_Icc {g g' : ℝ → ℝ} {a b L Λ M₀ E : ℝ}
    (hΛ : 0 ≤ Λ) (hE : 0 ≤ E) (hL : b - a ≤ L) (hg_cont : ContinuousOn g (Icc a b))
    (hga : g a ≤ M₀ - E) (hg_deriv : ∀ s ∈ Ioc a b, HasDerivAt g (g' s) s)
    (hineq : ∀ s ∈ Ioc a b, g' s ≤ Λ * M₀ - Λ * g s) :
    ∀ t ∈ Icc a b, g t ≤ M₀ - E * exp (-Λ * L) := fun t ht ↦ by
  have hgr := gronwall_upper_affine hg_cont hg_deriv hineq t ht
  have hexp_ge : exp (-Λ * L) ≤ exp (-Λ * (t - a)) :=
    exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by linarith [ht.2]) (by linarith))
  calc g t ≤ exp (-Λ * (t - a)) * g a + M₀ * (1 - exp (-Λ * (t - a))) := hgr
    _ ≤ exp (-Λ * (t - a)) * (M₀ - E) + M₀ * (1 - exp (-Λ * (t - a))) := by gcongr
    _ = M₀ - E * exp (-Λ * (t - a)) := by ring
    _ ≤ M₀ - E * exp (-Λ * L) := by linarith [mul_le_mul_of_nonneg_left hexp_ge hE]

private lemma continuousOn_inner_x_Icc
    {ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ}
    {x : ℝ → Fin N → EuclideanVec d} {y : ℝ → Fin M → EuclideanVec d}
    {τ a b : ℝ} (hτ : 0 ≤ τ) (ha : 0 ≤ a)
    (hsol : IsGlobalSolution N M k h τ ψ ψStar φ φStar x y)
    (v : EuclideanVec d) (i : Fin N) :
    ContinuousOn (fun s ↦ ⟪x s i, v⟫_ℝ) (Icc a b) :=
  ((hsol.continuousOn_x_Ici_zero hτ i).mono (fun _ (hs : _ ∈ Icc a b) ↦ ha.trans hs.1)).inner
    continuousOn_const

private lemma hasDerivAt_inner_x_Ioc
    {ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ}
    {x : ℝ → Fin N → EuclideanVec d} {y : ℝ → Fin M → EuclideanVec d}
    {τ a b : ℝ} (ha : 0 ≤ a)
    (hsol : IsGlobalSolution N M k h τ ψ ψStar φ φStar x y)
    (v : EuclideanVec d) (i : Fin N) :
    ∀ s ∈ Ioc a b, HasDerivAt (fun u ↦ ⟪x u i, v⟫_ℝ) ⟪rhsX N M k h τ ψ φ x y s i, v⟫_ℝ s :=
  fun s hs ↦ hasDerivAt_inner_const_right (hsol.hasDerivAt_x i s (ha.trans_lt hs.1))

private lemma propagate_defect_follower_x (hN : 2 ≤ N)
    {ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ} (hψ : IsInfluenceKernel ψ)
    {x : ℝ → Fin N → EuclideanVec d} {y : ℝ → Fin M → EuclideanVec d} {τ Γ : ℝ} (hτ : 0 < τ)
    (hsol : IsGlobalSolution N M k h τ ψ ψStar φ φStar x y)
    (hψ_lo : ∀ s ≥ 0, ∀ p q : Fin N, Γ ≤ ψ (x s p, x s q))
    {v : EuclideanVec d} {M₀ E a b : ℝ} (hE : 0 ≤ E) (ha : 0 ≤ a)
    (hx_ub : ∀ s ∈ Icc a b, ∀ p : Fin N, ⟪x s p, v⟫_ℝ ≤ M₀)
    {j₀ i : Fin N} (hi : k ≤ (i : ℕ)) (hne : j₀ ≠ i)
    (hj₀_def : ∀ s ∈ Icc a b, ⟪x s j₀, v⟫_ℝ ≤ M₀ - E) :
    ∀ t ∈ Icc a b, ⟪x t i, v⟫_ℝ ≤ M₀ -
      (((N - 1 : ℕ) : ℝ)⁻¹ * (Γ / maxWeight ψ ψStar φ φStar) * E) *
        (1 - exp (-maxWeight ψ ψStar φ φStar * (t - a))) := by
  set Λ := maxWeight ψ ψStar φ φStar
  have hineq : ∀ s ∈ Ioc a b,
      ⟪rhsX N M k h τ ψ φ x y s i, v⟫_ℝ ≤
        Λ * (M₀ - ⟪x s i, v⟫_ℝ) - (((N - 1 : ℕ) : ℝ)⁻¹ * Γ) * E := fun s hs ↦ by
    have hs_Icc : s ∈ Icc a b := ⟨hs.1.le, hs.2⟩
    rw [inner_rhsX_eq, ite_eq_right (not_lt.mpr hi), add_zero]
    refine sum_weighted_defect_le (γ := ((N - 1 : ℕ) : ℝ)⁻¹ * Γ)
      (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j₀⟩)
      (fun j _ ↦ weightA_nonneg hψ x s i j)
      (sum_weightA_follower_le (h := h) (ψStar := ψStar) (φ := φ) (φStar := φStar) hN hψ x s hi)
      ?_ hE (hx_ub s hs_Icc i) (fun j _ ↦ hx_ub s hs_Icc j) (hj₀_def s hs_Icc)
    rw [weightA_of_ge hi]
    exact mul_le_mul_of_nonneg_left (hψ_lo s (ha.trans hs.1.le) i j₀)
      (inv_nonneg.mpr (Nat.cast_nonneg _))
  intro t ht
  have hgr := gronwall_defect_on_Icc (maxWeight_pos hψ)
    (continuousOn_inner_x_Icc hτ.le ha hsol v i) (fun s hs ↦ hx_ub s hs i)
    (hasDerivAt_inner_x_Ioc ha hsol v i) hineq t ht
  rwa [show (((N - 1 : ℕ) : ℝ)⁻¹ * Γ) / Λ * E = ((N - 1 : ℕ) : ℝ)⁻¹ * (Γ / Λ) * E by ring] at hgr

private lemma propagate_defect_leader_x_from_x (hN : 2 ≤ N) (hhM : h < M)
    {ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ}
    (hψ : IsInfluenceKernel ψ) (hφ : IsInfluenceKernel φ)
    {x : ℝ → Fin N → EuclideanVec d} {y : ℝ → Fin M → EuclideanVec d} {τ Γ : ℝ} (hτ : 0 < τ)
    (hsol : IsGlobalSolution N M k h τ ψ ψStar φ φStar x y)
    (hψ_lo : ∀ s ≥ 0, ∀ p q : Fin N, Γ ≤ ψ (x s p, x s q))
    {v : EuclideanVec d} {M₀ E a b : ℝ} (hE : 0 ≤ E) (ha : 0 ≤ a)
    (hx_ub : ∀ s ∈ Icc a b, ∀ p : Fin N, ⟪x s p, v⟫_ℝ ≤ M₀)
    (hy_del_ub : ∀ s ∈ Ioc a b, ∀ q : Fin M, (q : ℕ) < h → ⟪y (s - τ) q, v⟫_ℝ ≤ M₀)
    {j₀ i : Fin N} (hi : (i : ℕ) < k) (hne : j₀ ≠ i)
    (hj₀_def : ∀ s ∈ Icc a b, ⟪x s j₀, v⟫_ℝ ≤ M₀ - E) :
    ∀ t ∈ Icc a b, ⟪x t i, v⟫_ℝ ≤ M₀ -
      (((N + h - 1 : ℕ) : ℝ)⁻¹ * (Γ / maxWeight ψ ψStar φ φStar) * E) *
        (1 - exp (-maxWeight ψ ψStar φ φStar * (t - a))) := by
  set Λ := maxWeight ψ ψStar φ φStar
  have hineq : ∀ s ∈ Ioc a b,
      ⟪rhsX N M k h τ ψ φ x y s i, v⟫_ℝ ≤
        Λ * (M₀ - ⟪x s i, v⟫_ℝ) - (((N + h - 1 : ℕ) : ℝ)⁻¹ * Γ) * E := fun s hs ↦ by
    have hs_Icc : s ∈ Icc a b := ⟨hs.1.le, hs.2⟩
    rw [inner_rhsX_eq, ite_eq_left hi]
    have h1 := sum_weighted_defect_le (S := (Finset.univ : Finset (Fin N)).erase i)
      (Λ := ∑ j ∈ Finset.univ.erase i, weightA N k h ψ x s i j)
      (γ := ((N + h - 1 : ℕ) : ℝ)⁻¹ * Γ) (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j₀⟩)
      (fun j _ ↦ weightA_nonneg hψ x s i j) le_rfl
      (by
        rw [weightA_of_lt hi]
        exact mul_le_mul_of_nonneg_left (hψ_lo s (ha.trans hs.1.le) i j₀)
          (inv_nonneg.mpr (Nat.cast_nonneg _)))
      hE (hx_ub s hs_Icc i) (fun j _ ↦ hx_ub s hs_Icc j) (hj₀_def s hs_Icc)
    have h2 : ∑ q ∈ Finset.univ.filter (fun q : Fin M ↦ (q : ℕ) < h),
        weightEps N h τ φ x y s i q * (⟪y (s - τ) q, v⟫_ℝ - ⟪x s i, v⟫_ℝ) ≤
        (∑ q ∈ Finset.univ.filter (fun q : Fin M ↦ (q : ℕ) < h),
          weightEps N h τ φ x y s i q) * (M₀ - ⟪x s i, v⟫_ℝ) := by
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun q hq ↦ ?_
      exact mul_le_mul_of_nonneg_left
        (by linarith [hy_del_ub s hs q (Finset.mem_filter.mp hq).2]) (weightEps_nonneg hφ x y s i q)
    have hw := sum_weightA_add_weightEps_leader_le (τ := τ) (ψStar := ψStar) (φStar := φStar)
      hN hhM.le hψ hφ x y s hi
    have hprod := mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr (hx_ub s hs_Icc i))
    linarith
  intro t ht
  have hgr := gronwall_defect_on_Icc (maxWeight_pos hψ)
    (continuousOn_inner_x_Icc hτ.le ha hsol v i) (fun s hs ↦ hx_ub s hs i)
    (hasDerivAt_inner_x_Ioc ha hsol v i) hineq t ht
  rwa [show (((N + h - 1 : ℕ) : ℝ)⁻¹ * Γ) / Λ * E =
    ((N + h - 1 : ℕ) : ℝ)⁻¹ * (Γ / Λ) * E by ring] at hgr

private lemma propagate_defect_leader_x_from_y (hN : 2 ≤ N) (hhM : h < M)
    {ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ}
    (hψ : IsInfluenceKernel ψ) (hφ : IsInfluenceKernel φ)
    {x : ℝ → Fin N → EuclideanVec d} {y : ℝ → Fin M → EuclideanVec d} {τ Γ : ℝ} (hτ : 0 < τ)
    (hsol : IsGlobalSolution N M k h τ ψ ψStar φ φStar x y)
    (hφ_lo : ∀ s ≥ 0, ∀ (p : Fin N) (q : Fin M), (q : ℕ) < h → Γ ≤ φ (x s p, y (s - τ) q))
    {v : EuclideanVec d} {M₀ E a b : ℝ} (hE : 0 ≤ E) (ha : 0 ≤ a)
    (hx_ub : ∀ s ∈ Icc a b, ∀ p : Fin N, ⟪x s p, v⟫_ℝ ≤ M₀)
    (hy_del_ub : ∀ s ∈ Ioc a b, ∀ q : Fin M, (q : ℕ) < h → ⟪y (s - τ) q, v⟫_ℝ ≤ M₀)
    {q₀ : Fin M} (hq₀ : (q₀ : ℕ) < h) {i : Fin N} (hi : (i : ℕ) < k)
    (hq₀_def : ∀ s ∈ Ioc a b, ⟪y (s - τ) q₀, v⟫_ℝ ≤ M₀ - E) :
    ∀ t ∈ Icc a b, ⟪x t i, v⟫_ℝ ≤ M₀ -
      (((N + h - 1 : ℕ) : ℝ)⁻¹ * (Γ / maxWeight ψ ψStar φ φStar) * E) *
        (1 - exp (-maxWeight ψ ψStar φ φStar * (t - a))) := by
  set Λ := maxWeight ψ ψStar φ φStar
  have hineq : ∀ s ∈ Ioc a b,
      ⟪rhsX N M k h τ ψ φ x y s i, v⟫_ℝ ≤
        Λ * (M₀ - ⟪x s i, v⟫_ℝ) - (((N + h - 1 : ℕ) : ℝ)⁻¹ * Γ) * E := fun s hs ↦ by
    have hs_Icc : s ∈ Icc a b := ⟨hs.1.le, hs.2⟩
    rw [inner_rhsX_eq, ite_eq_left hi]
    have h1 : ∑ j ∈ Finset.univ.erase i, weightA N k h ψ x s i j *
        (⟪x s j, v⟫_ℝ - ⟪x s i, v⟫_ℝ) ≤
        (∑ j ∈ Finset.univ.erase i, weightA N k h ψ x s i j) * (M₀ - ⟪x s i, v⟫_ℝ) := by
      rw [Finset.sum_mul]; exact Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (by linarith [hx_ub s hs_Icc j]) (weightA_nonneg hψ x s i j)
    have h2 := sum_weighted_defect_le
      (S := (Finset.univ : Finset (Fin M)).filter (fun q : Fin M ↦ (q : ℕ) < h))
      (Λ := ∑ q ∈ Finset.univ.filter (fun q : Fin M ↦ (q : ℕ) < h),
        weightEps N h τ φ x y s i q) (γ := ((N + h - 1 : ℕ) : ℝ)⁻¹ * Γ)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ q₀, hq₀⟩)
      (fun q _ ↦ weightEps_nonneg hφ x y s i q) le_rfl
      (by
        rw [weightEps_apply]
        exact mul_le_mul_of_nonneg_left (hφ_lo s (ha.trans hs.1.le) i q₀ hq₀)
          (inv_nonneg.mpr (Nat.cast_nonneg _)))
      hE (hx_ub s hs_Icc i) (fun q hq ↦ hy_del_ub s hs q (Finset.mem_filter.mp hq).2)
      (hq₀_def s hs)
    have hw := sum_weightA_add_weightEps_leader_le (τ := τ) (ψStar := ψStar) (φStar := φStar)
      hN hhM.le hψ hφ x y s hi
    have hprod := mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr (hx_ub s hs_Icc i))
    linarith
  intro t ht
  have hgr := gronwall_defect_on_Icc (maxWeight_pos hψ)
    (continuousOn_inner_x_Icc hτ.le ha hsol v i) (fun s hs ↦ hx_ub s hs i)
    (hasDerivAt_inner_x_Ioc ha hsol v i) hineq t ht
  rwa [show (((N + h - 1 : ℕ) : ℝ)⁻¹ * Γ) / Λ * E =
    ((N + h - 1 : ℕ) : ℝ)⁻¹ * (Γ / Λ) * E by ring] at hgr

private lemma persist_defect_x (hN : 2 ≤ N) (hhM : h < M)
    {ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ}
    (hψ : IsInfluenceKernel ψ) (hφ : IsInfluenceKernel φ)
    {x : ℝ → Fin N → EuclideanVec d} {y : ℝ → Fin M → EuclideanVec d} {τ : ℝ} (hτ : 0 < τ)
    (hsol : IsGlobalSolution N M k h τ ψ ψStar φ φStar x y)
    {v : EuclideanVec d} {M₀ E a b L : ℝ} (hE : 0 ≤ E) (ha : 0 ≤ a) (hL : b - a ≤ L)
    (hx_ub : ∀ s ∈ Icc a b, ∀ p : Fin N, ⟪x s p, v⟫_ℝ ≤ M₀)
    (hy_del_ub : ∀ s ∈ Ioc a b, ∀ q : Fin M, (q : ℕ) < h → ⟪y (s - τ) q, v⟫_ℝ ≤ M₀)
    {i : Fin N} (hia : ⟪x a i, v⟫_ℝ ≤ M₀ - E) :
    ∀ t ∈ Icc a b, ⟪x t i, v⟫_ℝ ≤ M₀ - E * exp (-maxWeight ψ ψStar φ φStar * L) := by
  set Λ := maxWeight ψ ψStar φ φStar
  have hineq : ∀ s ∈ Ioc a b,
      ⟪rhsX N M k h τ ψ φ x y s i, v⟫_ℝ ≤ Λ * M₀ - Λ * ⟪x s i, v⟫_ℝ := fun s hs ↦ by
    have hs_Icc : s ∈ Icc a b := ⟨hs.1.le, hs.2⟩
    have hgap : 0 ≤ M₀ - ⟪x s i, v⟫_ℝ := sub_nonneg.mpr (hx_ub s hs_Icc i)
    rw [inner_rhsX_eq]
    have h1 : ∑ j ∈ Finset.univ.erase i, weightA N k h ψ x s i j *
        (⟪x s j, v⟫_ℝ - ⟪x s i, v⟫_ℝ) ≤
        (∑ j ∈ Finset.univ.erase i, weightA N k h ψ x s i j) * (M₀ - ⟪x s i, v⟫_ℝ) := by
      rw [Finset.sum_mul]; exact Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (by linarith [hx_ub s hs_Icc j]) (weightA_nonneg hψ x s i j)
    by_cases hi : (i : ℕ) < k
    · rw [ite_eq_left hi]
      have h2 : ∑ q ∈ Finset.univ.filter (fun q : Fin M ↦ (q : ℕ) < h),
          weightEps N h τ φ x y s i q * (⟪y (s - τ) q, v⟫_ℝ - ⟪x s i, v⟫_ℝ) ≤
          (∑ q ∈ Finset.univ.filter (fun q : Fin M ↦ (q : ℕ) < h),
            weightEps N h τ φ x y s i q) * (M₀ - ⟪x s i, v⟫_ℝ) := by
        rw [Finset.sum_mul]; exact Finset.sum_le_sum fun q hq ↦
          mul_le_mul_of_nonneg_left (by linarith [hy_del_ub s hs q (Finset.mem_filter.mp hq).2])
            (weightEps_nonneg hφ x y s i q)
      have hw := sum_weightA_add_weightEps_leader_le (τ := τ) (ψStar := ψStar) (φStar := φStar)
        hN hhM.le hψ hφ x y s hi
      have hprod := mul_le_mul_of_nonneg_right hw hgap
      linarith
    · rw [ite_eq_right hi, add_zero]
      have hw := sum_weightA_follower_le (h := h) (ψStar := ψStar) (φ := φ) (φStar := φStar)
        hN hψ x s (not_lt.mp hi)
      have hprod := mul_le_mul_of_nonneg_right hw hgap
      linarith
  exact gronwall_persist_on_Icc (maxWeight_pos hψ).le hE hL
    (continuousOn_inner_x_Icc hτ.le ha hsol v i) hia
    (hasDerivAt_inner_x_Ioc ha hsol v i) hineq

private lemma shrink_defect_window {f : ℝ → ℝ} {a b c τ Λ M₀ C : ℝ}
    (hΛ : 0 ≤ Λ) (hC : 0 ≤ C) (hτ : 0 ≤ τ) (hac : a + τ ≤ c)
    (hf : ∀ t ∈ Icc a b, f t ≤ M₀ - C * (1 - exp (-Λ * (t - a)))) :
    ∀ t ∈ Icc c b, f t ≤ M₀ - C * (1 - exp (-Λ * τ)) := fun t ht ↦ by
  have ht_ab : t ∈ Icc a b := ⟨by linarith [ht.1], ht.2⟩
  have hexp : exp (-Λ * (t - a)) ≤ exp (-Λ * τ) :=
    exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by linarith [ht.1]) (by linarith))
  have hmul : C * (1 - exp (-Λ * τ)) ≤ C * (1 - exp (-Λ * (t - a))) :=
    mul_le_mul_of_nonneg_left (by linarith) hC
  linarith [hf t ht_ab]

private lemma abs_sum_weighted_sub_le {ι : Type*} (S : Finset ι)
    {w g : ι → ℝ} {m₀ M₀ u : ℝ} (hw : ∀ j ∈ S, 0 ≤ w j) (hu : u ∈ Icc m₀ M₀)
    (hg : ∀ j ∈ S, g j ∈ Icc m₀ M₀) :
    |∑ j ∈ S, w j * (g j - u)| ≤ (∑ j ∈ S, w j) * (M₀ - m₀) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j hj ↦ ?_
  rw [abs_mul, abs_of_nonneg (hw j hj)]
  exact mul_le_mul_of_nonneg_left
    (abs_le.mpr ⟨by linarith [(hg j hj).1, hu.2], by linarith [(hg j hj).2, hu.1]⟩) (hw j hj)

private lemma abs_inner_rhsX_le_of_mem_Icc (hN : 2 ≤ N) (hhM : h < M)
    {ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ}
    (hψ : IsInfluenceKernel ψ) (hφ : IsInfluenceKernel φ)
    {x : ℝ → Fin N → EuclideanVec d} {y : ℝ → Fin M → EuclideanVec d}
    {τ m₀ M₀ s : ℝ} {v : EuclideanVec d} {i : Fin N}
    (hx_mem : ∀ j : Fin N, ⟪x s j, v⟫_ℝ ∈ Icc m₀ M₀)
    (hy_mem : ∀ q : Fin M, (q : ℕ) < h → ⟪y (s - τ) q, v⟫_ℝ ∈ Icc m₀ M₀) :
    |⟪rhsX N M k h τ ψ φ x y s i, v⟫_ℝ| ≤ maxWeight ψ ψStar φ φStar * (M₀ - m₀) := by
  have hD : 0 ≤ M₀ - m₀ := sub_nonneg.mpr ((hx_mem i).1.trans (hx_mem i).2)
  rw [inner_rhsX_eq]
  have h1 := abs_sum_weighted_sub_le (Finset.univ.erase i)
    (w := weightA N k h ψ x s i) (fun j _ ↦ weightA_nonneg hψ x s i j)
    (hx_mem i) (fun j _ ↦ hx_mem j)
  by_cases hi : (i : ℕ) < k
  · rw [ite_eq_left hi]
    have h2 := abs_sum_weighted_sub_le (Finset.univ.filter (fun q : Fin M ↦ (q : ℕ) < h))
      (w := weightEps N h τ φ x y s i) (fun q _ ↦ weightEps_nonneg hφ x y s i q)
      (hx_mem i) (fun q hq ↦ hy_mem q (Finset.mem_filter.mp hq).2)
    have hw := sum_weightA_add_weightEps_leader_le (τ := τ) (ψStar := ψStar) (φStar := φStar)
      hN hhM.le hψ hφ x y s hi
    have hprod := mul_le_mul_of_nonneg_right hw hD
    have htri := abs_add_le
      (∑ j ∈ Finset.univ.erase i, weightA N k h ψ x s i j * (⟪x s j, v⟫_ℝ - ⟪x s i, v⟫_ℝ))
      (∑ q ∈ Finset.univ.filter (fun q : Fin M ↦ (q : ℕ) < h),
        weightEps N h τ φ x y s i q * (⟪y (s - τ) q, v⟫_ℝ - ⟪x s i, v⟫_ℝ))
    linarith
  · rw [ite_eq_right hi, add_zero]
    have hw := sum_weightA_follower_le (h := h) (ψStar := ψStar) (φ := φ) (φStar := φStar)
      hN hψ x s (not_lt.mp hi)
    have hprod := mul_le_mul_of_nonneg_right hw hD
    linarith

end SingleHopPropagation

section FourHopContraction

variable {d N M k h : ℕ}

private lemma global_upper_bounds_zero (hN : 2 ≤ N) (hM : 2 ≤ M)
    (hkN : k < N) (hhM : h < M) {τ : ℝ} (hτ : 0 < τ)
    {ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ}
    (hψ : IsInfluenceKernel ψ) (hψS : IsInfluenceKernel ψStar)
    (hφ : IsInfluenceKernel φ) (hφS : IsInfluenceKernel φStar)
    {x : ℝ → Fin N → EuclideanVec d} {y : ℝ → Fin M → EuclideanVec d}
    (hsol : IsGlobalSolution N M k h τ ψ ψStar φ φStar x y) (v : EuclideanVec d) :
    (∀ s ≥ 0, ∀ p : Fin N, ⟪x s p, v⟫_ℝ ≤ maxProj k h τ x y v 0) ∧
      (∀ s ≥ 0, ∀ q : Fin M, ⟪y s q, v⟫_ℝ ≤ maxProj k h τ x y v 0) ∧
      (∀ s ≥ -τ, ∀ p : Fin N, (p : ℕ) < k → ⟪x s p, v⟫_ℝ ≤ maxProj k h τ x y v 0) ∧
      (∀ s ≥ -τ, ∀ q : Fin M, (q : ℕ) < h → ⟪y s q, v⟫_ℝ ≤ maxProj k h τ x y v 0) := by
  have hup := inner_le_maxProj_from_step hN hM hkN hhM hτ hψ hψS hφ hφS hsol v 0
  have hx0 := (inner_x_mem_Icc_initProj hN hM hkN hhM hτ hψ hψS hφ hφS hsol v).1
  have hy0 := (inner_y_mem_Icc_initProj hN hM hkN hhM hτ hψ hψS hφ hφS hsol v).1
  exact ⟨fun s hs p ↦ hup.1 p s (by simpa using hs),
    fun s hs q ↦ hup.2 q s (by simpa using hs),
    fun s hs p hp ↦ (hx0 p hp s hs).2, fun s hs q hq ↦ (hy0 q hq s hs).2⟩

private lemma minProj_le_maxProj_sub_nonneg (hN : 0 < N) {τ : ℝ} (hτ : 0 ≤ τ)
    {ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ}
    {x : ℝ → Fin N → EuclideanVec d} {y : ℝ → Fin M → EuclideanVec d}
    (hsol : IsGlobalSolution N M k h τ ψ ψStar φ φStar x y) (v : EuclideanVec d) (n : ℕ) :
    0 ≤ maxProj k h τ x y v n - minProj k h τ x y v n :=
  sub_nonneg.mpr (minProj_le_maxProj hN hτ hsol v n)

private lemma mul_le_of_Icc {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : 0 ≤ b) :
    a * b ≤ b := by nlinarith [ha.2]

private lemma upper_contraction_of_follower_x (hk : 0 < k) (hkN : k < N)
    (hh : 0 < h) (hhM : h < M) {τ Γ σ : ℝ} (hτ : 0 < τ)
    {ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ}
    (hΓ : 0 < Γ) (hΓΛ : Γ ≤ maxWeight ψ ψStar φ φStar) (hσ : 0 ≤ σ)
    (hψ : IsInfluenceKernel ψ) (hψS : IsInfluenceKernel ψStar)
    (hφ : IsInfluenceKernel φ) (hφS : IsInfluenceKernel φStar)
    {x : ℝ → Fin N → EuclideanVec d} {y : ℝ → Fin M → EuclideanVec d}
    (hsol : IsGlobalSolution N M k h τ ψ ψStar φ φStar x y)
    (hψ_lo : ∀ s ≥ 0, ∀ p q : Fin N, Γ ≤ ψ (x s p, x s q))
    (hψS_lo : ∀ s ≥ 0, ∀ l r : Fin M, Γ ≤ ψStar (y s l, y s r))
    (hφS_lo : ∀ s ≥ 0, ∀ (l : Fin M) (r : Fin N), (r : ℕ) < k → Γ ≤ φStar (y s l, x (s - τ) r))
    (v : EuclideanVec d)
    (hL : ∃ L : Fin N, k ≤ (L : ℕ) ∧
      ⟪x 0 L, v⟫_ℝ ≤
        maxProj k h τ x y v 0 - (maxProj k h τ x y v 0 - minProj k h τ x y v 0) / 2) :
    ∀ t ∈ Icc (5 * τ) (6 * τ),
      (∀ i : Fin N, ⟪x t i, v⟫_ℝ ≤ maxProj k h τ x y v 0 -
        (contractionFactor (max N M) τ Γ (maxWeight ψ ψStar φ φStar) σ / 2) *
          (maxProj k h τ x y v 0 - minProj k h τ x y v 0)) ∧
      (∀ j : Fin M, ⟪y t j, v⟫_ℝ ≤ maxProj k h τ x y v 0 -
        (contractionFactor (max N M) τ Γ (maxWeight ψ ψStar φ φStar) σ / 2) *
          (maxProj k h τ x y v 0 - minProj k h τ x y v 0)) := by
  have hN : 2 ≤ N := by omega
  have hM : 2 ≤ M := by omega
  set M₀ := maxProj k h τ x y v 0
  set D₀ := M₀ - minProj k h τ x y v 0
  set Λ := maxWeight ψ ψStar φ φStar
  have hΛ : 0 < Λ := maxWeight_pos hψ
  have hD₀ : 0 ≤ D₀ := minProj_le_maxProj_sub_nonneg (by omega) hτ.le hsol v 0
  obtain ⟨hx_ub, hy_ub, hx_del, hy_del⟩ :=
    global_upper_bounds_zero hN hM hkN hhM hτ hψ hψS hφ hφS hsol v
  obtain ⟨L, hLk, hL0⟩ := hL
  set p₁ := ((N - 1 : ℕ) : ℝ)⁻¹; set p₂ := ((M - 1 : ℕ) : ℝ)⁻¹
  set p₃ := ((N + h - 1 : ℕ) : ℝ)⁻¹; set p₄ := ((M + k - 1 : ℕ) : ℝ)⁻¹
  set q := Γ / Λ; set eτ := 1 - exp (-Λ * τ); set eσ := 1 - exp (-Λ * σ)
  obtain ⟨hp₁, hp₂, hp₃, hp₄, hq, heτ, heσ⟩ :=
    hop_factors_mem_Icc (k := k) (h := h) hN hM hτ.le hΓ.le hΓΛ hΛ hσ
  set E₁ := (D₀ / 2) * exp (-6 * τ * Λ)
  have hE₁_nn : 0 ≤ E₁ := mul_nonneg (by linarith) (exp_pos _).le
  have hstep_a : ∀ t ∈ Icc 0 (6 * τ), ⟪x t L, v⟫_ℝ ≤ M₀ - E₁ := fun t ht ↦ by
    have hp := persist_defect_x (ψStar := ψStar) (φStar := φStar) hN hhM hψ hφ hτ hsol
      (by linarith) le_rfl (le_of_eq (sub_zero (6 * τ)))
      (fun s hs p ↦ hx_ub s hs.1 p) (fun s hs q hq ↦ hy_del (s - τ) (by linarith [hs.1]) q hq)
      hL0 t ht
    rwa [show -Λ * (6 * τ) = -6 * τ * Λ by ring] at hp
  set E₁_fol := p₁ * q * E₁ * eτ
  have hE₁_fol_nn : 0 ≤ E₁_fol :=
    mul_nonneg (mul_nonneg (mul_nonneg hp₁.1 hq.1) hE₁_nn) heτ.1
  have hstep_b : ∀ i : Fin N, k ≤ (i : ℕ) → L ≠ i →
      ∀ t ∈ Icc (5 * τ) (6 * τ), ⟪x t i, v⟫_ℝ ≤ M₀ - E₁_fol := fun i hi hne ↦
    shrink_defect_window (a := 0) (b := 6 * τ) hΛ.le
      (mul_nonneg (mul_nonneg hp₁.1 hq.1) hE₁_nn) hτ.le (by linarith)
      (propagate_defect_follower_x (h := h) (ψStar := ψStar) (φ := φ) (φStar := φStar)
        hN hψ hτ hsol hψ_lo hE₁_nn le_rfl (fun s hs p ↦ hx_ub s hs.1 p) hi hne hstep_a)
  set E₂ := p₃ * q * E₁ * eτ
  have hE₂_nn : 0 ≤ E₂ := mul_nonneg (mul_nonneg (mul_nonneg hp₃.1 hq.1) hE₁_nn) heτ.1
  have hstep_c : ∀ i : Fin N, (i : ℕ) < k →
      ∀ t ∈ Icc τ (6 * τ), ⟪x t i, v⟫_ℝ ≤ M₀ - E₂ := fun i hi ↦
    shrink_defect_window (a := 0) (b := 6 * τ) hΛ.le
      (mul_nonneg (mul_nonneg hp₃.1 hq.1) hE₁_nn) hτ.le (by linarith)
      (propagate_defect_leader_x_from_x (ψStar := ψStar) (φStar := φStar)
        hN hhM hψ hφ hτ hsol hψ_lo hE₁_nn le_rfl (fun s hs p ↦ hx_ub s hs.1 p)
        (fun s hs r hr ↦ hy_del (s - τ) (by linarith [hs.1]) r hr)
        hi (Fin.ne_of_lt (hi.trans_le hLk)).symm hstep_a)
  let i₀ : Fin N := ⟨0, by omega⟩; set E₃ := p₄ * q * E₂ * eτ
  have hE₃_nn : 0 ≤ E₃ := mul_nonneg (mul_nonneg (mul_nonneg hp₄.1 hq.1) hE₂_nn) heτ.1
  have hstep_d : ∀ j : Fin M, (j : ℕ) < h →
      ∀ t ∈ Icc (3 * τ) (6 * τ), ⟪y t j, v⟫_ℝ ≤ M₀ - E₃ := fun j hj ↦
    shrink_defect_window (a := 2 * τ) (b := 6 * τ) hΛ.le
      (mul_nonneg (mul_nonneg hp₄.1 hq.1) hE₂_nn) hτ.le (by linarith) fun t ht ↦ by
      have hp := propagate_defect_leader_x_from_y (ψStar := ψ) (φStar := φ)
        hM hkN hψS hφS hτ (isGlobalSolution_swap hsol) hφS_lo hE₂_nn (by linarith)
        (fun s hs l ↦ hy_ub s (by linarith [hs.1]) l)
        (fun s hs r hr ↦ hx_del (s - τ) (by linarith [hs.1]) r hr) (q₀ := i₀) hk hj
        (fun s hs ↦ hstep_c i₀ hk (s - τ) ⟨by linarith [hs.1], by linarith [hs.2]⟩) t ht
      rwa [maxWeight_swap] at hp
  let j₀ : Fin M := ⟨0, by omega⟩; set E₄ := p₂ * q * E₃ * eτ
  have hE₄_nn : 0 ≤ E₄ := mul_nonneg (mul_nonneg (mul_nonneg hp₂.1 hq.1) hE₃_nn) heτ.1
  have hstep_e : ∀ j : Fin M, h ≤ (j : ℕ) →
      ∀ t ∈ Icc (5 * τ) (6 * τ), ⟪y t j, v⟫_ℝ ≤ M₀ - E₄ := fun j hj ↦
    shrink_defect_window (a := 3 * τ) (b := 6 * τ) hΛ.le
      (mul_nonneg (mul_nonneg hp₂.1 hq.1) hE₃_nn) hτ.le (by linarith) fun t ht ↦ by
      have hp := propagate_defect_follower_x (h := k) (ψStar := ψ) (φ := φStar) (φStar := φ)
        hM hψS hτ (isGlobalSolution_swap hsol) hψS_lo hE₃_nn (by linarith)
        (fun s hs l ↦ hy_ub s (by linarith [hs.1]) l) hj (Fin.ne_of_lt (hh.trans_le hj))
        (hstep_d j₀ hh) t ht
      rwa [maxWeight_swap] at hp
  set F := (contractionFactor (max N M) τ Γ Λ σ / 2) * D₀
  have hcf := half_contractionFactor_mul_le hN hM hkN hhM Γ hτ.le hΛ hσ hD₀
  have hF_E₄ : F ≤ E₄ :=
    (hcf.trans_eq (by dsimp only [E₄, E₃, E₂, E₁, p₁, p₂, p₃, p₄, q, eτ, eσ]; ring)).trans
      (mul_le_of_Icc (mul_mem_Icc_zero_one hp₁ (mul_mem_Icc_zero_one hq heσ)) hE₄_nn)
  have hE₄_E₃ : E₄ ≤ E₃ :=
    (show E₄ = (p₂ * (q * eτ)) * E₃ by dsimp only [E₄]; ring) ▸
      mul_le_of_Icc (mul_mem_Icc_zero_one hp₂ (mul_mem_Icc_zero_one hq heτ)) hE₃_nn
  have hE₃_E₂ : E₃ ≤ E₂ :=
    (show E₃ = (p₄ * (q * eτ)) * E₂ by dsimp only [E₃]; ring) ▸
      mul_le_of_Icc (mul_mem_Icc_zero_one hp₄ (mul_mem_Icc_zero_one hq heτ)) hE₂_nn
  have hE₂_E₁ : E₂ ≤ E₁ :=
    (show E₂ = (p₃ * (q * eτ)) * E₁ by dsimp only [E₂]; ring) ▸
      mul_le_of_Icc (mul_mem_Icc_zero_one hp₃ (mul_mem_Icc_zero_one hq heτ)) hE₁_nn
  have hF_fol : F ≤ E₁_fol :=
    (hcf.trans_eq (by dsimp only [E₁_fol, E₁, p₁, p₂, p₃, p₄, q, eτ, eσ]; ring)).trans
      (mul_le_of_Icc (mul_mem_Icc_zero_one (mul_mem_Icc_zero_one hp₂
        (mul_mem_Icc_zero_one hp₃ hp₄)) (mul_mem_Icc_zero_one (mul_mem_Icc_zero_one hq
          (mul_mem_Icc_zero_one hq hq)) (mul_mem_Icc_zero_one (mul_mem_Icc_zero_one heτ heτ)
            heσ))) hE₁_fol_nn)
  intro t ht; refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · by_cases hi : (i : ℕ) < k
    · linarith [hstep_c i hi t ⟨by linarith [ht.1], ht.2⟩, hF_E₄, hE₄_E₃, hE₃_E₂]
    · by_cases hLi : L = i
      · subst hLi; linarith [hstep_a t ⟨by linarith [ht.1], ht.2⟩, hF_E₄, hE₄_E₃, hE₃_E₂, hE₂_E₁]
      · linarith [hstep_b i (not_lt.mp hi) hLi t ht, hF_fol]
  · by_cases hj : (j : ℕ) < h
    · linarith [hstep_d j hj t ⟨by linarith [ht.1], ht.2⟩, hF_E₄, hE₄_E₃]
    · linarith [hstep_e j (not_lt.mp hj) t ht, hF_E₄]

private lemma upper_contraction_of_leader_x (hk : 0 < k) (hkN : k < N)
    (hh : 0 < h) (hhM : h < M) {τ Γ σ : ℝ} (hτ : 0 < τ)
    {ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ}
    (hΓ : 0 < Γ) (hΓΛ : Γ ≤ maxWeight ψ ψStar φ φStar) (hσ : 0 < σ)
    (hψ : IsInfluenceKernel ψ) (hψS : IsInfluenceKernel ψStar)
    (hφ : IsInfluenceKernel φ) (hφS : IsInfluenceKernel φStar)
    {x : ℝ → Fin N → EuclideanVec d} {y : ℝ → Fin M → EuclideanVec d}
    (hsol : IsGlobalSolution N M k h τ ψ ψStar φ φStar x y)
    (hψ_lo : ∀ s ≥ 0, ∀ p q : Fin N, Γ ≤ ψ (x s p, x s q))
    (hψS_lo : ∀ s ≥ 0, ∀ l r : Fin M, Γ ≤ ψStar (y s l, y s r))
    (hφ_lo : ∀ s ≥ 0, ∀ (p : Fin N) (q : Fin M), (q : ℕ) < h → Γ ≤ φ (x s p, y (s - τ) q))
    (hφS_lo : ∀ s ≥ 0, ∀ (l : Fin M) (r : Fin N), (r : ℕ) < k → Γ ≤ φStar (y s l, x (s - τ) r))
    (v : EuclideanVec d)
    (hL : ∃ L : Fin N, (L : ℕ) < k ∧ ∃ α β : ℝ, -τ ≤ α ∧ β ≤ 0 ∧ β - α = σ ∧
      ∀ s ∈ Icc α β,
        ⟪x s L, v⟫_ℝ ≤
          maxProj k h τ x y v 0 - (maxProj k h τ x y v 0 - minProj k h τ x y v 0) / 2) :
    ∀ t ∈ Icc (5 * τ) (6 * τ),
      (∀ i : Fin N, ⟪x t i, v⟫_ℝ ≤ maxProj k h τ x y v 0 -
        (contractionFactor (max N M) τ Γ (maxWeight ψ ψStar φ φStar) σ / 2) *
          (maxProj k h τ x y v 0 - minProj k h τ x y v 0)) ∧
      (∀ j : Fin M, ⟪y t j, v⟫_ℝ ≤ maxProj k h τ x y v 0 -
        (contractionFactor (max N M) τ Γ (maxWeight ψ ψStar φ φStar) σ / 2) *
          (maxProj k h τ x y v 0 - minProj k h τ x y v 0)) := by
  have hN : 2 ≤ N := by omega
  have hM : 2 ≤ M := by omega
  set M₀ := maxProj k h τ x y v 0
  set D₀ := M₀ - minProj k h τ x y v 0
  set Λ := maxWeight ψ ψStar φ φStar
  have hΛ : 0 < Λ := maxWeight_pos hψ
  have hD₀ : 0 ≤ D₀ := minProj_le_maxProj_sub_nonneg (by omega) hτ.le hsol v 0
  obtain ⟨hx_ub, hy_ub, hx_del, hy_del⟩ :=
    global_upper_bounds_zero hN hM hkN hhM hτ hψ hψS hφ hφS hsol v
  obtain ⟨L, hLk, α, β, hα, hβ, hβα, hL_def⟩ := hL
  set p₁ := ((N - 1 : ℕ) : ℝ)⁻¹; set p₂ := ((M - 1 : ℕ) : ℝ)⁻¹
  set p₃ := ((N + h - 1 : ℕ) : ℝ)⁻¹; set p₄ := ((M + k - 1 : ℕ) : ℝ)⁻¹
  set q := Γ / Λ; set eτ := 1 - exp (-Λ * τ); set eσ := 1 - exp (-Λ * σ)
  obtain ⟨hp₁, hp₂, hp₃, hp₄, hq, heτ, heσ⟩ :=
    hop_factors_mem_Icc (k := k) (h := h) hN hM hτ.le hΓ.le hΓΛ hΛ hσ.le
  set E₁ := (D₀ / 2) * exp (-6 * τ * Λ); set E₁' := p₄ * q * (D₀ / 2) * eσ
  have hE₁'_nn : 0 ≤ E₁' :=
    mul_nonneg (mul_nonneg (mul_nonneg hp₄.1 hq.1) (by linarith)) heσ.1
  have hstep_a : ∀ j : Fin M, (j : ℕ) < h → ⟪y (β + τ) j, v⟫_ℝ ≤ M₀ - E₁' := fun j hj ↦ by
    have hp := propagate_defect_leader_x_from_y (ψStar := ψ) (φStar := φ)
      hM hkN hψS hφS hτ (isGlobalSolution_swap hsol) hφS_lo (by linarith) (by linarith [hα])
      (a := α + τ) (b := β + τ)
      (fun s hs l ↦ hy_ub s (by linarith [hs.1, hα]) l)
      (fun s hs r hr ↦ hx_del (s - τ) (by linarith [hs.1, hα]) r hr)
      hLk hj (fun s hs ↦ hL_def (s - τ) ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      (β + τ) ⟨by linarith [hβα, hσ], le_rfl⟩
    rwa [maxWeight_swap, show β + τ - (α + τ) = σ by linarith] at hp
  set E₂' := p₄ * q * eσ * E₁
  have hE₂'_nn : 0 ≤ E₂' :=
    mul_nonneg (mul_nonneg (mul_nonneg hp₄.1 hq.1) heσ.1) (mul_nonneg (by linarith) (exp_pos _).le)
  have hstep_b : ∀ j : Fin M, (j : ℕ) < h →
      ∀ t ∈ Icc τ (6 * τ), ⟪y t j, v⟫_ℝ ≤ M₀ - E₂' := fun j hj t ht ↦ by
    have hp := persist_defect_x (ψStar := ψ) (φStar := φ)
      hM hkN hψS hφS hτ (isGlobalSolution_swap hsol) hE₁'_nn (by linarith [hβ, hα]) (L := 6 * τ)
      (by linarith [hα]) (fun s hs l ↦ hy_ub s (by linarith [hs.1, hα]) l)
      (fun s hs r hr ↦ hx_del (s - τ) (by linarith [hs.1, hα]) r hr)
      (hstep_a j hj) t ⟨by linarith [ht.1, hβ], ht.2⟩
    rw [maxWeight_swap, show -Λ * (6 * τ) = -6 * τ * Λ by ring] at hp
    exact hp.trans_eq (by dsimp only [E₂', E₁', E₁]; ring)
  let j₀ : Fin M := ⟨0, by omega⟩; set E₂_fol' := p₂ * q * E₂' * eτ
  have hE₂_fol'_nn : 0 ≤ E₂_fol' :=
    mul_nonneg (mul_nonneg (mul_nonneg hp₂.1 hq.1) hE₂'_nn) heτ.1
  have hstep_c1 : ∀ j : Fin M, h ≤ (j : ℕ) →
      ∀ t ∈ Icc (5 * τ) (6 * τ), ⟪y t j, v⟫_ℝ ≤ M₀ - E₂_fol' := fun j hj ↦
    shrink_defect_window (a := τ) (b := 6 * τ) hΛ.le
      (mul_nonneg (mul_nonneg hp₂.1 hq.1) hE₂'_nn) hτ.le (by linarith) fun t ht ↦ by
      have hp := propagate_defect_follower_x (h := k) (ψStar := ψ) (φ := φStar) (φStar := φ)
        hM hψS hτ (isGlobalSolution_swap hsol) hψS_lo hE₂'_nn hτ.le
        (fun s hs l ↦ hy_ub s (by linarith [hs.1]) l) hj (Fin.ne_of_lt (hh.trans_le hj))
        (hstep_b j₀ hh) t ht
      rwa [maxWeight_swap] at hp
  set E₃' := p₃ * q * E₂' * eτ
  have hE₃'_nn : 0 ≤ E₃' := mul_nonneg (mul_nonneg (mul_nonneg hp₃.1 hq.1) hE₂'_nn) heτ.1
  have hstep_c2 : ∀ i : Fin N, (i : ℕ) < k →
      ∀ t ∈ Icc (3 * τ) (6 * τ), ⟪x t i, v⟫_ℝ ≤ M₀ - E₃' := fun i hi ↦
    shrink_defect_window (a := 2 * τ) (b := 6 * τ) hΛ.le
      (mul_nonneg (mul_nonneg hp₃.1 hq.1) hE₂'_nn) hτ.le (by linarith)
      (propagate_defect_leader_x_from_y (ψStar := ψStar) (φStar := φStar)
        hN hhM hψ hφ hτ hsol hφ_lo hE₂'_nn (by linarith)
        (fun s hs p ↦ hx_ub s (by linarith [hs.1]) p)
        (fun s hs r hr ↦ hy_del (s - τ) (by linarith [hs.1]) r hr) (q₀ := j₀) hh hi
        (fun s hs ↦ hstep_b j₀ hh (s - τ) ⟨by linarith [hs.1], by linarith [hs.2]⟩))
  let i₀ : Fin N := ⟨0, by omega⟩; set E₄' := p₁ * q * E₃' * eτ
  have hE₄'_nn : 0 ≤ E₄' := mul_nonneg (mul_nonneg (mul_nonneg hp₁.1 hq.1) hE₃'_nn) heτ.1
  have hstep_d : ∀ i : Fin N, k ≤ (i : ℕ) →
      ∀ t ∈ Icc (5 * τ) (6 * τ), ⟪x t i, v⟫_ℝ ≤ M₀ - E₄' := fun i hi ↦
    shrink_defect_window (a := 3 * τ) (b := 6 * τ) hΛ.le
      (mul_nonneg (mul_nonneg hp₁.1 hq.1) hE₃'_nn) hτ.le (by linarith)
      (propagate_defect_follower_x (h := h) (ψStar := ψStar) (φ := φ) (φStar := φStar)
        hN hψ hτ hsol hψ_lo hE₃'_nn (by linarith)
        (fun s hs p ↦ hx_ub s (by linarith [hs.1]) p) hi (Fin.ne_of_lt (hk.trans_le hi))
        (hstep_c2 i₀ hk))
  set F := (contractionFactor (max N M) τ Γ Λ σ / 2) * D₀
  have hcf := half_contractionFactor_mul_le hN hM hkN hhM Γ hτ.le hΛ hσ.le hD₀
  have hF_E₄' : F ≤ E₄' :=
    (hcf.trans_eq (by dsimp only [E₄', E₃', E₂', E₁, p₁, p₂, p₃, p₄, q, eτ, eσ]; ring)).trans
      (mul_le_of_Icc (mul_mem_Icc_zero_one hp₂ (mul_mem_Icc_zero_one hq heτ)) hE₄'_nn)
  have hE₄'_E₃' : E₄' ≤ E₃' :=
    (show E₄' = (p₁ * (q * eτ)) * E₃' by dsimp only [E₄']; ring) ▸
      mul_le_of_Icc (mul_mem_Icc_zero_one hp₁ (mul_mem_Icc_zero_one hq heτ)) hE₃'_nn
  have hE₃'_E₂' : E₃' ≤ E₂' :=
    (show E₃' = (p₃ * (q * eτ)) * E₂' by dsimp only [E₃']; ring) ▸
      mul_le_of_Icc (mul_mem_Icc_zero_one hp₃ (mul_mem_Icc_zero_one hq heτ)) hE₂'_nn
  have hF_fol : F ≤ E₂_fol' :=
    (hcf.trans_eq (by dsimp only [E₂_fol', E₂', E₁, p₁, p₂, p₃, p₄, q, eτ, eσ]; ring)).trans
      (mul_le_of_Icc (mul_mem_Icc_zero_one (mul_mem_Icc_zero_one hp₁ hp₃)
        (mul_mem_Icc_zero_one (mul_mem_Icc_zero_one hq hq) (mul_mem_Icc_zero_one heτ heτ)))
        hE₂_fol'_nn)
  intro t ht; refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · by_cases hi : (i : ℕ) < k
    · linarith [hstep_c2 i hi t ⟨by linarith [ht.1], ht.2⟩, hF_E₄', hE₄'_E₃']
    · linarith [hstep_d i (not_lt.mp hi) t ht, hF_E₄']
  · by_cases hj : (j : ℕ) < h
    · linarith [hstep_b j hj t ⟨by linarith [ht.1], ht.2⟩, hF_E₄', hE₄'_E₃', hE₃'_E₂']
    · linarith [hstep_c1 j (not_lt.mp hj) t ht, hF_fol]

private lemma upper_contraction_core (hk : 0 < k) (hkN : k < N)
    (hh : 0 < h) (hhM : h < M) {τ Γ σ : ℝ} (hτ : 0 < τ)
    {ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ}
    (hΓ : 0 < Γ) (hΓΛ : Γ ≤ maxWeight ψ ψStar φ φStar) (hσ : 0 < σ)
    (hψ : IsInfluenceKernel ψ) (hψS : IsInfluenceKernel ψStar)
    (hφ : IsInfluenceKernel φ) (hφS : IsInfluenceKernel φStar)
    {x : ℝ → Fin N → EuclideanVec d} {y : ℝ → Fin M → EuclideanVec d}
    (hsol : IsGlobalSolution N M k h τ ψ ψStar φ φStar x y)
    (hψ_lo : ∀ s ≥ 0, ∀ p q : Fin N, Γ ≤ ψ (x s p, x s q))
    (hψS_lo : ∀ s ≥ 0, ∀ l r : Fin M, Γ ≤ ψStar (y s l, y s r))
    (hφ_lo : ∀ s ≥ 0, ∀ (p : Fin N) (q : Fin M), (q : ℕ) < h → Γ ≤ φ (x s p, y (s - τ) q))
    (hφS_lo : ∀ s ≥ 0, ∀ (l : Fin M) (r : Fin N), (r : ℕ) < k → Γ ≤ φStar (y s l, x (s - τ) r))
    (v : EuclideanVec d)
    (hinit :
      (∃ L : Fin N, k ≤ (L : ℕ) ∧ ⟪x 0 L, v⟫_ℝ ≤
        maxProj k h τ x y v 0 - (maxProj k h τ x y v 0 - minProj k h τ x y v 0) / 2) ∨
      (∃ L : Fin N, (L : ℕ) < k ∧ ∃ α β : ℝ, -τ ≤ α ∧ β ≤ 0 ∧ β - α = σ ∧ ∀ s ∈ Icc α β,
        ⟪x s L, v⟫_ℝ ≤
          maxProj k h τ x y v 0 - (maxProj k h τ x y v 0 - minProj k h τ x y v 0) / 2) ∨
      (∃ L : Fin M, h ≤ (L : ℕ) ∧ ⟪y 0 L, v⟫_ℝ ≤
        maxProj k h τ x y v 0 - (maxProj k h τ x y v 0 - minProj k h τ x y v 0) / 2) ∨
      (∃ L : Fin M, (L : ℕ) < h ∧ ∃ α β : ℝ, -τ ≤ α ∧ β ≤ 0 ∧ β - α = σ ∧ ∀ s ∈ Icc α β,
        ⟪y s L, v⟫_ℝ ≤
          maxProj k h τ x y v 0 - (maxProj k h τ x y v 0 - minProj k h τ x y v 0) / 2)) :
    ∀ t ∈ Icc (5 * τ) (6 * τ),
      (∀ i : Fin N, ⟪x t i, v⟫_ℝ ≤ maxProj k h τ x y v 0 -
        (contractionFactor (max N M) τ Γ (maxWeight ψ ψStar φ φStar) σ / 2) *
          (maxProj k h τ x y v 0 - minProj k h τ x y v 0)) ∧
      (∀ j : Fin M, ⟪y t j, v⟫_ℝ ≤ maxProj k h τ x y v 0 -
        (contractionFactor (max N M) τ Γ (maxWeight ψ ψStar φ φStar) σ / 2) *
          (maxProj k h τ x y v 0 - minProj k h τ x y v 0)) := by
  rcases hinit with hfx | hlx | hfy | hly
  · exact upper_contraction_of_follower_x hk hkN hh hhM hτ hΓ hΓΛ hσ.le
      hψ hψS hφ hφS hsol hψ_lo hψS_lo hφS_lo v hfx
  · exact upper_contraction_of_leader_x hk hkN hh hhM hτ hΓ hΓΛ hσ
      hψ hψS hφ hφS hsol hψ_lo hψS_lo hφ_lo hφS_lo v hlx
  · intro t ht
    have hΓΛ' : Γ ≤ maxWeight ψStar ψ φStar φ := by rw [maxWeight_swap]; exact hΓΛ
    have hres := upper_contraction_of_follower_x hh hhM hk hkN hτ hΓ hΓΛ' hσ.le
      hψS hψ hφS hφ (isGlobalSolution_swap hsol) hψS_lo hψ_lo hφ_lo v
      (by simpa only [maxProj_swap, minProj_swap] using hfy) t ht
    simp only [Nat.max_comm M N, maxWeight_swap, maxProj_swap, minProj_swap] at hres
    exact hres.symm
  · intro t ht
    have hΓΛ' : Γ ≤ maxWeight ψStar ψ φStar φ := by rw [maxWeight_swap]; exact hΓΛ
    have hres := upper_contraction_of_leader_x hh hhM hk hkN hτ hΓ hΓΛ' hσ
      hψS hψ hφS hφ (isGlobalSolution_swap hsol) hψS_lo hψ_lo hφS_lo hφ_lo v
      (by simpa only [maxProj_swap, minProj_swap] using hly) t ht
    simp only [Nat.max_comm M N, maxWeight_swap, maxProj_swap, minProj_swap] at hres
    exact hres.symm

private lemma exists_subinterval_of_continuousOn {f : ℝ → ℝ} {τ s₀ B : ℝ}
    (hτ : 0 < τ) (hf : ContinuousOn f (Icc (-τ) 0))
    (hs₀ : s₀ ∈ Icc (-τ) 0) (hval : f s₀ < B) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ τ ∧
      ∃ α β : ℝ, -τ ≤ α ∧ β ≤ 0 ∧ β - α = σ ∧ ∀ s ∈ Icc α β, f s ≤ B := by
  have hmem : f ⁻¹' Iio B ∈ 𝓝[Icc (-τ) 0] s₀ :=
    (hf s₀ hs₀).preimage_mem_nhdsWithin (Iio_mem_nhds hval)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hmem
  set σ := min (τ / 2) (δ / 2)
  have hσ_pos : 0 < σ := lt_min (half_pos hτ) (half_pos hδ_pos)
  have hσ_le : σ ≤ τ := (min_le_left _ _).trans (by linarith)
  have hσ_lt_δ : σ < δ := (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
  refine ⟨σ, hσ_pos, hσ_le, ?_⟩
  by_cases hright : s₀ + σ ≤ 0
  · refine ⟨s₀, s₀ + σ, hs₀.1, hright, by ring, fun s hs ↦ ?_⟩
    have hball : s ∈ ball s₀ δ := by
      rw [mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]; linarith [hs.2]
    exact (hδ ⟨hball, ⟨by linarith [hs₀.1, hs.1], by linarith [hs.2]⟩⟩).le
  · refine ⟨-σ, 0, by linarith, le_rfl, by ring, fun s hs ↦ ?_⟩
    have hball : s ∈ ball s₀ δ := by
      rw [mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hs.1, hs₀.2], by linarith [hs.2]⟩
    exact (hδ ⟨hball, ⟨by linarith [hs.1], hs.2⟩⟩).le

private lemma exists_upper_contraction_on_window (hk : 0 < k) (hkN : k < N)
    (hh : 0 < h) (hhM : h < M) {τ : ℝ} (hτ : 0 < τ)
    {ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ}
    (hψ : IsInfluenceKernel ψ) (hψS : IsInfluenceKernel ψStar)
    (hφ : IsInfluenceKernel φ) (hφS : IsInfluenceKernel φStar)
    {x : ℝ → Fin N → EuclideanVec d} {y : ℝ → Fin M → EuclideanVec d}
    (hsol : IsGlobalSolution N M k h τ ψ ψStar φ φStar x y)
    (v : EuclideanVec d) :
    ∃ Γ₁ ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (5 * τ) (6 * τ),
      (∀ i : Fin N, ⟪x t i, v⟫_ℝ ≤ maxProj k h τ x y v 0 -
        (Γ₁ / 2) * (maxProj k h τ x y v 0 - minProj k h τ x y v 0)) ∧
      (∀ j : Fin M, ⟪y t j, v⟫_ℝ ≤ maxProj k h τ x y v 0 -
        (Γ₁ / 2) * (maxProj k h τ x y v 0 - minProj k h τ x y v 0)) := by
  have hN : 2 ≤ N := by omega
  have hM : 2 ≤ M := by omega
  set M₀ := maxProj k h τ x y v 0
  set D₀ := M₀ - minProj k h τ x y v 0
  set Γ := minWeight ψ ψStar φ φStar (initNormBound k h τ x y)
  set Λ := maxWeight ψ ψStar φ φStar
  have hR_nn := initNormBound_nonneg hsol
  have hΓ : 0 < Γ := minWeight_pos hψ hψS hφ hφS hR_nn
  have hΓΛ : Γ ≤ Λ := minWeight_le_maxWeight hψ hR_nn
  have hD₀ : 0 ≤ D₀ := minProj_le_maxProj_sub_nonneg (by omega) hτ.le hsol v 0
  have hψ_lo : ∀ s ≥ 0, ∀ p q : Fin N, Γ ≤ ψ (x s p, x s q) :=
    fun _ hs p q ↦ psi_ge_minWeight hN hM hkN hhM hτ hψ hψS hφ hφS hsol p q hs
  have hψS_lo : ∀ s ≥ 0, ∀ l r : Fin M, Γ ≤ ψStar (y s l, y s r) :=
    fun _ hs l r ↦ psiStar_ge_minWeight hN hM hkN hhM hτ hψ hψS hφ hφS hsol l r hs
  have hφ_lo : ∀ s ≥ 0, ∀ (p : Fin N) (q : Fin M), (q : ℕ) < h → Γ ≤ φ (x s p, y (s - τ) q) :=
    fun _ hs p _ hq ↦ phi_ge_minWeight hN hM hkN hhM hτ hψ hψS hφ hφS hsol p hq hs
  have hφS_lo : ∀ s ≥ 0, ∀ (l : Fin M) (r : Fin N), (r : ℕ) < k →
      Γ ≤ φStar (y s l, x (s - τ) r) :=
    fun _ hs l _ hr ↦ phiStar_ge_minWeight hN hM hkN hhM hτ hψ hψS hφ hφS hsol l hr hs
  rcases hD₀.eq_or_lt with hD₀_zero | hD₀_pos
  · refine ⟨contractionFactor (max N M) τ Γ Λ τ,
      contractionFactor_mem_Ioo (by omega) hτ hΓ hΓΛ hτ, fun t ht ↦ ?_⟩
    obtain ⟨hx_ub, hy_ub, -, -⟩ := global_upper_bounds_zero hN hM hkN hhM hτ hψ hψS hφ hφS hsol v
    have hD₀_z : maxProj k h τ x y v 0 - minProj k h τ x y v 0 = 0 := hD₀_zero.symm
    change (∀ i : Fin N, ⟪x t i, v⟫_ℝ ≤ M₀ - contractionFactor (max N M) τ Γ Λ τ / 2 *
        (maxProj k h τ x y v 0 - minProj k h τ x y v 0)) ∧
      (∀ j : Fin M, ⟪y t j, v⟫_ℝ ≤ M₀ - contractionFactor (max N M) τ Γ Λ τ / 2 *
        (maxProj k h τ x y v 0 - minProj k h τ x y v 0))
    rw [hD₀_z, mul_zero, sub_zero]
    exact ⟨fun i ↦ hx_ub t (by linarith [ht.1]) i, fun j ↦ hy_ub t (by linarith [ht.1]) j⟩
  · have hmem := minProj_mem_stepProjSet (by omega) hτ.le hsol v 0
    rw [stepProjSet_def] at hmem
    rcases hmem with (((hxl | hxf) | hyl) | hyf)
    · rcases mem_iUnion.mp hxl with ⟨i, s₀, hs₀, hval⟩
      rw [stepInterval_zero] at hs₀
      have hc : ContinuousOn (fun s ↦ ⟪x s i.1, v⟫_ℝ) (Icc (-τ) 0) :=
        ((hsol.continuousOn_leader_x i.1 i.2).mono fun _ (hs : _ ∈ Icc (-τ) 0) ↦ hs.1).inner
          continuousOn_const
      obtain ⟨σ, hσ_pos, _, α, β, hα, hβ, hβα, hdef⟩ :=
        exists_subinterval_of_continuousOn hτ hc hs₀ (B := M₀ - D₀ / 2) (by linarith)
      exact ⟨contractionFactor (max N M) τ Γ Λ σ,
        contractionFactor_mem_Ioo (by omega) hτ hΓ hΓΛ hσ_pos,
        upper_contraction_core hk hkN hh hhM hτ hΓ hΓΛ hσ_pos hψ hψS hφ hφS hsol
          hψ_lo hψS_lo hφ_lo hφS_lo v (Or.inr (Or.inl ⟨i.1, i.2, α, β, hα, hβ, hβα, hdef⟩))⟩
    · rcases mem_iUnion.mp hxf with ⟨i, hr⟩
      rw [mem_singleton_iff, Nat.cast_zero, mul_zero, zero_mul] at hr
      exact ⟨contractionFactor (max N M) τ Γ Λ τ, contractionFactor_mem_Ioo (by omega) hτ hΓ hΓΛ hτ,
        upper_contraction_core hk hkN hh hhM hτ hΓ hΓΛ hτ hψ hψS hφ hφS hsol
          hψ_lo hψS_lo hφ_lo hφS_lo v (Or.inl ⟨i.1, i.2, by linarith⟩)⟩
    · rcases mem_iUnion.mp hyl with ⟨j, s₀, hs₀, hval⟩
      rw [stepInterval_zero] at hs₀
      have hc : ContinuousOn (fun s ↦ ⟪y s j.1, v⟫_ℝ) (Icc (-τ) 0) :=
        ((hsol.continuousOn_leader_y j.1 j.2).mono fun _ (hs : _ ∈ Icc (-τ) 0) ↦ hs.1).inner
          continuousOn_const
      obtain ⟨σ, hσ_pos, _, α, β, hα, hβ, hβα, hdef⟩ :=
        exists_subinterval_of_continuousOn hτ hc hs₀ (B := M₀ - D₀ / 2) (by linarith)
      exact ⟨contractionFactor (max N M) τ Γ Λ σ,
        contractionFactor_mem_Ioo (by omega) hτ hΓ hΓΛ hσ_pos,
        upper_contraction_core hk hkN hh hhM hτ hΓ hΓΛ hσ_pos hψ hψS hφ hφS hsol
          hψ_lo hψS_lo hφ_lo hφS_lo v
          (Or.inr (Or.inr (Or.inr ⟨j.1, j.2, α, β, hα, hβ, hβα, hdef⟩)))⟩
    · rcases mem_iUnion.mp hyf with ⟨j, hr⟩
      rw [mem_singleton_iff, Nat.cast_zero, mul_zero, zero_mul] at hr
      exact ⟨contractionFactor (max N M) τ Γ Λ τ, contractionFactor_mem_Ioo (by omega) hτ hΓ hΓΛ hτ,
        upper_contraction_core hk hkN hh hhM hτ hΓ hΓΛ hτ hψ hψS hφ hφS hsol
          hψ_lo hψS_lo hφ_lo hφS_lo v (Or.inr (Or.inr (Or.inl ⟨j.1, j.2, by linarith⟩)))⟩

/-- Delay-window contraction (`\label{case1}`, `\label{x}`, `\label{y}`): for any global classical
solution `(x, y)` with positive leader and follower counts in both populations and any direction
`v ∈ ℝ^d`, there exists `Γ₁ ∈ (0, 1)` such that on `[5τ, 6τ]` all scalar projections `⟪x_i(t), v⟫`
and `⟪y_j(t), v⟫` lie in `[m_0 + (Γ₁ / 2)(M_0 - m_0), M_0 - (Γ₁ / 2)(M_0 - m_0)]`. -/
theorem exists_contraction_on_window (hk : 0 < k) (hkN : k < N) (hh : 0 < h) (hhM : h < M)
    {τ : ℝ} (hτ : 0 < τ)
    {ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ}
    (hψ : IsInfluenceKernel ψ) (hψS : IsInfluenceKernel ψStar)
    (hφ : IsInfluenceKernel φ) (hφS : IsInfluenceKernel φStar)
    {x : ℝ → Fin N → EuclideanVec d} {y : ℝ → Fin M → EuclideanVec d}
    (hsol : IsGlobalSolution N M k h τ ψ ψStar φ φStar x y) (v : EuclideanVec d) :
    ∃ Γ₁ ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (5 * τ) (6 * τ),
      (∀ i : Fin N, initMinProj k h τ x y v +
          (Γ₁ / 2) * (initMaxProj k h τ x y v - initMinProj k h τ x y v) ≤ ⟪x t i, v⟫_ℝ ∧
        ⟪x t i, v⟫_ℝ ≤ initMaxProj k h τ x y v -
          (Γ₁ / 2) * (initMaxProj k h τ x y v - initMinProj k h τ x y v)) ∧
      (∀ j : Fin M, initMinProj k h τ x y v +
          (Γ₁ / 2) * (initMaxProj k h τ x y v - initMinProj k h τ x y v) ≤ ⟪y t j, v⟫_ℝ ∧
        ⟪y t j, v⟫_ℝ ≤ initMaxProj k h τ x y v -
          (Γ₁ / 2) * (initMaxProj k h τ x y v - initMinProj k h τ x y v)) := by
  obtain ⟨Γ_up, hΓ_up, hup⟩ :=
    exists_upper_contraction_on_window hk hkN hh hhM hτ hψ hψS hφ hφS hsol v
  obtain ⟨Γ_lo, hΓ_lo, hlo⟩ :=
    exists_upper_contraction_on_window hk hkN hh hhM hτ hψ hψS hφ hφS hsol (-v)
  set Γ₁ := min Γ_up Γ_lo
  have hΓ₁_mem : Γ₁ ∈ Ioo (0 : ℝ) 1 := ⟨lt_min hΓ_up.1 hΓ_lo.1, (min_le_left _ _).trans_lt hΓ_up.2⟩
  have hD₀ : 0 ≤ initMaxProj k h τ x y v - initMinProj k h τ x y v :=
    minProj_le_maxProj_sub_nonneg (by omega) hτ.le hsol v 0
  have h_up_le : (Γ₁ / 2) * (initMaxProj k h τ x y v - initMinProj k h τ x y v) ≤
      (Γ_up / 2) * (initMaxProj k h τ x y v - initMinProj k h τ x y v) :=
    mul_le_mul_of_nonneg_right (by linarith [min_le_left Γ_up Γ_lo]) hD₀
  have h_lo_le : (Γ₁ / 2) * (initMaxProj k h τ x y v - initMinProj k h τ x y v) ≤
      (Γ_lo / 2) * (initMaxProj k h τ x y v - initMinProj k h τ x y v) :=
    mul_le_mul_of_nonneg_right (by linarith [min_le_right Γ_up Γ_lo]) hD₀
  refine ⟨Γ₁, hΓ₁_mem, fun t ht ↦ ⟨fun i ↦ ⟨?_, ?_⟩, fun j ↦ ⟨?_, ?_⟩⟩⟩
  · have h1 := (hlo t ht).1 i; simp only [inner_neg_right, maxProj_neg, minProj_neg] at h1; linarith
  · linarith [(hup t ht).1 i]
  · have h1 := (hlo t ht).2 j; simp only [inner_neg_right, maxProj_neg, minProj_neg] at h1; linarith
  · linarith [(hup t ht).2 j]

private lemma image_sub_le_of_deriv_le {g g' : ℝ → ℝ} {a b C : ℝ}
    (hg_cont : ContinuousOn g (Icc a b)) (hg_deriv : ∀ s ∈ Ioo a b, HasDerivAt g (g' s) s)
    (hg'_le : ∀ s ∈ Ioo a b, g' s ≤ C)
    {u w : ℝ} (hu : u ∈ Icc a b) (hw : w ∈ Icc a b) (huw : u ≤ w) :
    g w ≤ g u + C * (w - u) := by
  let F : ℝ → ℝ := fun s ↦ g s - C * s
  have hF_cont : ContinuousOn F (Icc u w) :=
    (hg_cont.mono (Icc_subset_Icc hu.1 hw.2)).sub (Continuous.continuousOn (by fun_prop))
  have hF_deriv : ∀ s ∈ interior (Icc u w),
      HasDerivWithinAt F (g' s - C) (interior (Icc u w)) s := fun s hs ↦ by
    rw [interior_Icc] at hs
    have hlin : HasDerivAt (fun r ↦ C * r) C s := by simpa using (hasDerivAt_id s).const_mul C
    exact ((hg_deriv s ⟨hu.1.trans_lt hs.1, hs.2.trans_le hw.2⟩).sub hlin).hasDerivWithinAt
  have hF_nonpos : ∀ s ∈ interior (Icc u w), g' s - C ≤ 0 := fun s hs ↦ by
    rw [interior_Icc] at hs
    exact sub_nonpos.mpr (hg'_le s ⟨hu.1.trans_lt hs.1, hs.2.trans_le hw.2⟩)
  have hle := (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc u w) hF_cont hF_deriv hF_nonpos)
    ⟨le_rfl, huw⟩ ⟨huw, le_rfl⟩ huw
  dsimp only [F] at hle; linarith

private lemma exists_subinterval_of_deriv_abs_le {f f' : ℝ → ℝ} {τ σ s₀ m B C : ℝ}
    (hC : 0 ≤ C) (hστ : σ ≤ τ) (hf_cont : ContinuousOn f (Icc (-τ) 0))
    (hf_deriv : ∀ s ∈ Ioo (-τ) 0, HasDerivAt f (f' s) s) (hf'_le : ∀ s ∈ Ioo (-τ) 0, |f' s| ≤ C)
    (hs₀ : s₀ ∈ Icc (-τ) 0) (hfs₀ : f s₀ ≤ m) (hmB : m + C * σ ≤ B) :
    ∃ α β : ℝ, -τ ≤ α ∧ β ≤ 0 ∧ β - α = σ ∧ ∀ s ∈ Icc α β, f s ≤ B := by
  have hlip : ∀ s ∈ Icc (-τ) 0, |s - s₀| ≤ σ → f s ≤ B := fun s hs hdist ↦ by
    rcases le_total s₀ s with hle | hge
    · have h1 := image_sub_le_of_deriv_le hf_cont hf_deriv
        (fun r hr ↦ (abs_le.mp (hf'_le r hr)).2) hs₀ hs hle
      have h2 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hdist) hC; linarith
    · have h1 := image_sub_le_of_deriv_le hf_cont.neg (fun r hr ↦ (hf_deriv r hr).neg)
        (fun r hr ↦ show -(f' r) ≤ C by linarith [(abs_le.mp (hf'_le r hr)).1]) hs hs₀ hge
      have h2 : s₀ - s ≤ σ := by rw [abs_of_nonpos (by linarith)] at hdist; linarith
      have h3 := mul_le_mul_of_nonneg_left h2 hC
      change -f s₀ ≤ -f s + C * (s₀ - s) at h1; linarith
  by_cases hright : s₀ + σ ≤ 0
  · exact ⟨s₀, s₀ + σ, hs₀.1, hright, by ring, fun s hs ↦
      hlip s ⟨hs₀.1.trans hs.1, hs.2.trans hright⟩
        (by rw [abs_of_nonneg (by linarith [hs.1])]; linarith [hs.2])⟩
  · exact ⟨-σ, 0, by linarith, le_rfl, by ring, fun s hs ↦ hlip s ⟨by linarith [hs.1, hστ], hs.2⟩
      (abs_le.mpr ⟨by linarith [hs.1, hs₀.2], by linarith [hs.2]⟩)⟩

private lemma maxProj_one_le_of_Icc (hN : 0 < N) {τ : ℝ} (hτ : 0 ≤ τ)
    {x : ℝ → Fin N → EuclideanVec d} {y : ℝ → Fin M → EuclideanVec d}
    {v : EuclideanVec d} {B : ℝ}
    (hx : ∀ t ∈ Icc (5 * τ) (6 * τ), ∀ i : Fin N, ⟪x t i, v⟫_ℝ ≤ B)
    (hy : ∀ t ∈ Icc (5 * τ) (6 * τ), ∀ j : Fin M, ⟪y t j, v⟫_ℝ ≤ B) :
    maxProj k h τ x y v 1 ≤ B := by
  rw [maxProj_def]; refine csSup_le (stepProjSet_nonempty hN hτ x y v 1) ?_
  rintro r (((hxl | hxf) | hyl) | hyf)
  · rcases mem_iUnion.mp hxl with ⟨i, t, ht, rfl⟩
    rw [stepInterval_def, Nat.cast_one] at ht
    exact hx t ⟨by linarith [ht.1], by linarith [ht.2]⟩ i.1
  · rcases mem_iUnion.mp hxf with ⟨i, hr⟩
    rw [mem_singleton_iff, Nat.cast_one] at hr; rw [hr]
    exact hx (6 * 1 * τ) ⟨by linarith, by linarith⟩ i.1
  · rcases mem_iUnion.mp hyl with ⟨j, t, ht, rfl⟩
    rw [stepInterval_def, Nat.cast_one] at ht
    exact hy t ⟨by linarith [ht.1], by linarith [ht.2]⟩ j.1
  · rcases mem_iUnion.mp hyf with ⟨j, hr⟩
    rw [mem_singleton_iff, Nat.cast_one] at hr; rw [hr]
    exact hy (6 * 1 * τ) ⟨by linarith, by linarith⟩ j.1

private lemma step_upper_contraction_uniform (hk : 0 < k) (hkN : k < N)
    (hh : 0 < h) (hhM : h < M) {τ : ℝ} (hτ : 0 < τ)
    {ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ}
    (hψ : IsInfluenceKernel ψ) (hψS : IsInfluenceKernel ψStar)
    (hφ : IsInfluenceKernel φ) (hφS : IsInfluenceKernel φStar)
    {x : ℝ → Fin N → EuclideanVec d} {y : ℝ → Fin M → EuclideanVec d}
    (hsol : IsGlobalSolution N M k h τ ψ ψStar φ φStar x y)
    (v : EuclideanVec d) {n : ℕ} (hn : 1 ≤ n) :
    let Γ := minWeight ψ ψStar φ φStar (initNormBound k h τ x y)
    let Λ := maxWeight ψ ψStar φ φStar
    let D₀ := initMaxProj k h τ x y v - initMinProj k h τ x y v
    let D_n := maxProj k h τ x y v n - minProj k h τ x y v n
    let Γ₁ := contractionFactor (max N M) τ Γ Λ (stepSigma τ Λ D₀ D_n)
    maxProj k h τ x y v (n + 1) ≤ maxProj k h τ x y v n - (Γ₁ / 2) * D_n := by
  have hN : 2 ≤ N := by omega
  have hM : 2 ≤ M := by omega
  set Γ := minWeight ψ ψStar φ φStar (initNormBound k h τ x y)
  set Λ := maxWeight ψ ψStar φ φStar
  set m₀ := initMinProj k h τ x y v; set M₀ := initMaxProj k h τ x y v
  set D₀ := M₀ - m₀; set m_n := minProj k h τ x y v n; set M_n := maxProj k h τ x y v n
  set D_n := M_n - m_n; set σ_n := stepSigma τ Λ D₀ D_n; set t₀ : ℝ := 6 * (n : ℝ) * τ
  have hn_cast : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ht₀_nn : 0 ≤ t₀ := by positivity
  let x' : ℝ → Fin N → EuclideanVec d := fun t ↦ x (t + t₀)
  let y' : ℝ → Fin M → EuclideanVec d := fun t ↦ y (t + t₀)
  have hsol' := isGlobalSolution_timeShift ht₀_nn hsol
  have hm_eq : minProj k h τ x' y' v 0 = m_n := by
    simpa using minProj_timeShift_step k h τ x y v n 0
  have hM_eq : maxProj k h τ x' y' v 0 = M_n := by
    simpa using maxProj_timeShift_step k h τ x y v n 0
  have hM1_eq : maxProj k h τ x' y' v 1 = maxProj k h τ x y v (n + 1) := by
    simpa [Nat.add_comm] using maxProj_timeShift_step k h τ x y v n 1
  have hD_n_nn : 0 ≤ D_n := minProj_le_maxProj_sub_nonneg (by omega) hτ.le hsol v n
  rcases hD_n_nn.eq_or_lt with hD_zero | hD_pos
  · dsimp only
    have hdz : maxProj k h τ x y v n - minProj k h τ x y v n = 0 := hD_zero.symm
    change maxProj k h τ x y v (n + 1) ≤ M_n - contractionFactor (max N M) τ Γ Λ
      (stepSigma τ Λ D₀ (maxProj k h τ x y v n - minProj k h τ x y v n)) / 2 *
      (maxProj k h τ x y v n - minProj k h τ x y v n)
    rw [hdz, mul_zero, sub_zero, ← hM1_eq, ← hM_eq]
    obtain ⟨hx_ub, hy_ub, -, -⟩ := global_upper_bounds_zero hN hM hkN hhM hτ hψ hψS hφ hφS hsol' v
    exact maxProj_one_le_of_Icc (by omega) hτ.le
      (fun t ht i ↦ hx_ub t (by linarith [ht.1]) i) (fun t ht j ↦ hy_ub t (by linarith [ht.1]) j)
  · have hD₀_nn : 0 ≤ D₀ := minProj_le_maxProj_sub_nonneg (by omega) hτ.le hsol v 0
    have hΛ_pos : 0 < Λ := maxWeight_pos hψ; have hR_nn := initNormBound_nonneg hsol
    have hΓ_pos : 0 < Γ := minWeight_pos hψ hψS hφ hφS hR_nn
    have hΓΛ : Γ ≤ Λ := minWeight_le_maxWeight hψ hR_nn
    have hσ_pos : 0 < σ_n := lt_min hτ (by positivity); have hστ : σ_n ≤ τ := min_le_left _ _
    have hσ_lip : Λ * D₀ * σ_n ≤ D_n / 2 := by
      have h1 : Λ * D₀ * σ_n ≤ Λ * D₀ * (D_n / (4 * Λ * (D₀ + 1))) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      have hden : 0 < 4 * Λ * (D₀ + 1) := by positivity
      have h2 : Λ * D₀ * (D_n / (4 * Λ * (D₀ + 1))) ≤ D_n / 2 := by
        rw [mul_div_assoc', div_le_iff₀ hden]; nlinarith
      exact h1.trans h2
    have hψ_lo : ∀ s ≥ 0, ∀ p q : Fin N, Γ ≤ ψ (x' s p, x' s q) :=
      fun s _ p q ↦ psi_ge_minWeight hN hM hkN hhM hτ hψ hψS hφ hφS hsol p q (by linarith)
    have hψS_lo : ∀ s ≥ 0, ∀ l r : Fin M, Γ ≤ ψStar (y' s l, y' s r) :=
      fun s _ l r ↦ psiStar_ge_minWeight hN hM hkN hhM hτ hψ hψS hφ hφS hsol l r (by linarith)
    have hφ_lo : ∀ s ≥ 0, ∀ (p : Fin N) (q : Fin M), (q : ℕ) < h →
        Γ ≤ φ (x' s p, y' (s - τ) q) := fun s _ p q hq ↦ by
      simpa only [x', y', show s + t₀ - τ = s - τ + t₀ by ring] using
        phi_ge_minWeight hN hM hkN hhM hτ hψ hψS hφ hφS hsol p hq (t := s + t₀) (by linarith)
    have hφS_lo : ∀ s ≥ 0, ∀ (l : Fin M) (r : Fin N), (r : ℕ) < k →
        Γ ≤ φStar (y' s l, x' (s - τ) r) := fun s _ l r hr ↦ by
      simpa only [x', y', show s + t₀ - τ = s - τ + t₀ by ring] using
        phiStar_ge_minWeight hN hM hkN hhM hτ hψ hψS hφ hφS hsol l hr (t := s + t₀) (by linarith)
    have hx_init := inner_x_mem_Icc_initProj hN hM hkN hhM hτ hψ hψS hφ hφS hsol v
    have hy_init := inner_y_mem_Icc_initProj hN hM hkN hhM hτ hψ hψS hφ hφS hsol v
    have hx_mem_pos : ∀ u ≥ 0, ∀ p : Fin N, ⟪x u p, v⟫_ℝ ∈ Icc m₀ M₀ := fun u hu p ↦
      if hp : (p : ℕ) < k then hx_init.1 p hp u (by linarith) else hx_init.2 p (not_lt.mp hp) u hu
    have hy_mem_pos : ∀ u ≥ 0, ∀ q : Fin M, ⟪y u q, v⟫_ℝ ∈ Icc m₀ M₀ := fun u hu q ↦
      if hq : (q : ℕ) < h then hy_init.1 q hq u (by linarith) else hy_init.2 q (not_lt.mp hq) u hu
    have hshift_pos : ∀ s ∈ Ioo (-τ) 0, 0 < s + t₀ := fun s hs ↦ by
      dsimp only [t₀]; nlinarith [hs.1]
    have hmem := minProj_mem_stepProjSet (by omega) hτ.le hsol' v 0
    rw [stepProjSet_def] at hmem
    have hinit :
        (∃ L : Fin N, k ≤ (L : ℕ) ∧ ⟪x' 0 L, v⟫_ℝ ≤
          maxProj k h τ x' y' v 0 - (maxProj k h τ x' y' v 0 - minProj k h τ x' y' v 0) / 2) ∨
        (∃ L : Fin N, (L : ℕ) < k ∧ ∃ α β : ℝ, -τ ≤ α ∧ β ≤ 0 ∧ β - α = σ_n ∧ ∀ s ∈ Icc α β,
          ⟪x' s L, v⟫_ℝ ≤
            maxProj k h τ x' y' v 0 - (maxProj k h τ x' y' v 0 - minProj k h τ x' y' v 0) / 2) ∨
        (∃ L : Fin M, h ≤ (L : ℕ) ∧ ⟪y' 0 L, v⟫_ℝ ≤
          maxProj k h τ x' y' v 0 - (maxProj k h τ x' y' v 0 - minProj k h τ x' y' v 0) / 2) ∨
        (∃ L : Fin M, (L : ℕ) < h ∧ ∃ α β : ℝ, -τ ≤ α ∧ β ≤ 0 ∧ β - α = σ_n ∧ ∀ s ∈ Icc α β,
          ⟪y' s L, v⟫_ℝ ≤
            maxProj k h τ x' y' v 0 - (maxProj k h τ x' y' v 0 - minProj k h τ x' y' v 0) / 2) := by
      rw [hM_eq, hm_eq]
      rcases hmem with (((hxl | hxf) | hyl) | hyf)
      · rcases mem_iUnion.mp hxl with ⟨i, s₀, hs₀, hval⟩
        rw [stepInterval_zero] at hs₀; rw [hm_eq] at hval
        have hc : ContinuousOn (fun s ↦ ⟪x' s i.1, v⟫_ℝ) (Icc (-τ) 0) :=
          ((hsol'.continuousOn_leader_x i.1 i.2).mono
            fun _ (hs : _ ∈ Icc (-τ) 0) ↦ hs.1).inner continuousOn_const
        obtain ⟨α, β, hα, hβ, hβα, hdef⟩ := exists_subinterval_of_deriv_abs_le
          (by positivity : 0 ≤ Λ * D₀) hστ hc
          (fun s hs ↦ hasDerivAt_inner_const_right
            ((hsol.hasDerivAt_x i.1 (s + t₀) (hshift_pos s hs)).comp_add_const s t₀))
          (fun s hs ↦ abs_inner_rhsX_le_of_mem_Icc (ψStar := ψStar) (φStar := φStar)
            hN hhM hψ hφ (hx_mem_pos (s + t₀) (hshift_pos s hs).le)
            (fun q hq ↦ hy_init.1 q hq (s + t₀ - τ) (by linarith [(hshift_pos s hs).le])))
          hs₀ hval.le (B := M_n - D_n / 2) (by linarith)
        exact Or.inr (Or.inl ⟨i.1, i.2, α, β, hα, hβ, hβα, hdef⟩)
      · rcases mem_iUnion.mp hxf with ⟨i, hr⟩
        rw [mem_singleton_iff, Nat.cast_zero, mul_zero, zero_mul, hm_eq] at hr
        exact Or.inl ⟨i.1, i.2, by linarith⟩
      · rcases mem_iUnion.mp hyl with ⟨j, s₀, hs₀, hval⟩
        rw [stepInterval_zero] at hs₀; rw [hm_eq] at hval
        have hc : ContinuousOn (fun s ↦ ⟪y' s j.1, v⟫_ℝ) (Icc (-τ) 0) :=
          ((hsol'.continuousOn_leader_y j.1 j.2).mono
            fun _ (hs : _ ∈ Icc (-τ) 0) ↦ hs.1).inner continuousOn_const
        obtain ⟨α, β, hα, hβ, hβα, hdef⟩ := exists_subinterval_of_deriv_abs_le
          (by positivity : 0 ≤ Λ * D₀) hστ hc
          (fun s hs ↦ hasDerivAt_inner_const_right
            (((isGlobalSolution_swap hsol).hasDerivAt_x j.1 (s + t₀)
              (hshift_pos s hs)).comp_add_const s t₀))
          (fun s hs ↦ by
            have hb := abs_inner_rhsX_le_of_mem_Icc (k := h) (ψStar := ψ) (φStar := φ)
              hM hkN hψS hφS (hy_mem_pos (s + t₀) (hshift_pos s hs).le)
              (fun r hr ↦ hx_init.1 r hr (s + t₀ - τ) (by linarith [(hshift_pos s hs).le]))
              (i := j.1)
            rw [maxWeight_swap] at hb
            simpa only [rhsX_def, rhsY_def] using hb)
          hs₀ hval.le (B := M_n - D_n / 2) (by linarith)
        exact Or.inr (Or.inr (Or.inr ⟨j.1, j.2, α, β, hα, hβ, hβα, hdef⟩))
      · rcases mem_iUnion.mp hyf with ⟨j, hr⟩
        rw [mem_singleton_iff, Nat.cast_zero, mul_zero, zero_mul, hm_eq] at hr
        exact Or.inr (Or.inr (Or.inl ⟨j.1, j.2, by linarith⟩))
    have hcore := upper_contraction_core hk hkN hh hhM hτ hΓ_pos hΓΛ hσ_pos
      hψ hψS hφ hφS hsol' hψ_lo hψS_lo hφ_lo hφS_lo v hinit
    rw [hM_eq, hm_eq] at hcore; dsimp only; rw [← hM1_eq]
    exact maxProj_one_le_of_Icc (by omega) hτ.le
      (fun t ht i ↦ (hcore t ht).1 i) (fun t ht j ↦ (hcore t ht).2 j)

/-- Uniform step-`n` directional contraction (`n ≥ 1`): at every step `n ≥ 1`, `m_{n+1}` increases
by at least `(Γ₁ / 2) D_n`, `M_{n+1}` decreases by at least `(Γ₁ / 2) D_n`, and the directional
diameter `D_{n+1} = M_{n+1} - m_{n+1}` contracts by `D_{n+1} ≤ (1 - Γ₁) D_n` with explicit step
coefficient `Γ₁ = contractionFactor (max N M) τ Γ Λ (stepSigma τ Λ D₀ D_n)`. -/
theorem step_contraction_uniform (hk : 0 < k) (hkN : k < N) (hh : 0 < h) (hhM : h < M)
    {τ : ℝ} (hτ : 0 < τ)
    {ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ}
    (hψ : IsInfluenceKernel ψ) (hψS : IsInfluenceKernel ψStar)
    (hφ : IsInfluenceKernel φ) (hφS : IsInfluenceKernel φStar)
    {x : ℝ → Fin N → EuclideanVec d} {y : ℝ → Fin M → EuclideanVec d}
    (hsol : IsGlobalSolution N M k h τ ψ ψStar φ φStar x y)
    (v : EuclideanVec d) {n : ℕ} (hn : 1 ≤ n) :
    let Γ := minWeight ψ ψStar φ φStar (initNormBound k h τ x y)
    let Λ := maxWeight ψ ψStar φ φStar
    let D₀ := initMaxProj k h τ x y v - initMinProj k h τ x y v
    let D_n := maxProj k h τ x y v n - minProj k h τ x y v n
    let Γ₁ := contractionFactor (max N M) τ Γ Λ (stepSigma τ Λ D₀ D_n)
    minProj k h τ x y v n + (Γ₁ / 2) * D_n ≤ minProj k h τ x y v (n + 1) ∧
    maxProj k h τ x y v (n + 1) ≤ maxProj k h τ x y v n - (Γ₁ / 2) * D_n ∧
    maxProj k h τ x y v (n + 1) - minProj k h τ x y v (n + 1) ≤ (1 - Γ₁) * D_n := by
  have hmax := step_upper_contraction_uniform hk hkN hh hhM hτ hψ hψS hφ hφS hsol v hn
  have hneg := step_upper_contraction_uniform hk hkN hh hhM hτ hψ hψS hφ hφS hsol (-v) hn
  dsimp only at hmax hneg ⊢; simp only [maxProj_neg, minProj_neg] at hneg
  have hD₀_eq : -initMinProj k h τ x y v - -initMaxProj k h τ x y v =
      initMaxProj k h τ x y v - initMinProj k h τ x y v := by ring
  have hDn_eq : -minProj k h τ x y v n - -maxProj k h τ x y v n =
      maxProj k h τ x y v n - minProj k h τ x y v n := by ring
  rw [hD₀_eq, hDn_eq] at hneg
  refine ⟨by linarith, hmax, by linarith⟩

end FourHopContraction

end Papers.arxiv_2404_07007
