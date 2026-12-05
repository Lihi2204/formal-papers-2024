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

public import Papers.arxiv_2404_07007.Defs
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Invariant Projections, State Norm Bounds, and Kernel Lower Bounds (`arXiv:2404.07007`, Section 2)

Formalizes Lemma 2.1 (`\label{2.1}`), Lemma 2.2 (`\label{2.4}`), and Remark 2.3 (`\label{2.5}`)
from Section 2 of Chiara Cicolani and Cristina Pignotti, *Opinion dynamics of two populations with
time-delayed coupling* (`arXiv:2404.07007v1`).

## Main declarations

- `Papers.arxiv_2404_07007.inner_x_mem_Icc_initProj`,
  `Papers.arxiv_2404_07007.inner_y_mem_Icc_initProj`: Lemma 2.1 (`\label{2.1}`,
  `(2.3)`–`(2.4)`), bounding `⟪x_i(t), v⟫` and `⟪y_j(t), v⟫` between `m_0` and `M_0` for all
  `v ∈ ℝ^d`.
- `Papers.arxiv_2404_07007.inner_x_mem_Icc_stepProj`,
  `Papers.arxiv_2404_07007.inner_y_mem_Icc_stepProj`: time-shifted invariance from
  `t = 6nτ`, bounding `⟪x_i(t), v⟫` and `⟪y_j(t), v⟫` between `m_n` and `M_n`.
- `Papers.arxiv_2404_07007.norm_x_le_initNormBound`,
  `Papers.arxiv_2404_07007.norm_y_le_initNormBound`: Lemma 2.2 (`\label{2.4}`, `(2.9)`),
  bounding `‖x_i(t)‖ ≤ C_0` and `‖y_j(t)‖ ≤ C_0`.
- `Papers.arxiv_2404_07007.psi_ge_minWeight`,
  `Papers.arxiv_2404_07007.psiStar_ge_minWeight`,
  `Papers.arxiv_2404_07007.phi_ge_minWeight`,
  `Papers.arxiv_2404_07007.phiStar_ge_minWeight`: Remark 2.3 (`\label{2.5}`), establishing
  the uniform positive lower bound `Γ` along solutions.

## Source correspondence

- Lemma 2.1 (`\label{2.1}`) in `opinion_10_April_2024.tex:250–333`.
- Lemma 2.2 (`\label{2.4}`) in `opinion_10_April_2024.tex:335–357`.
- Remark 2.3 (`\label{2.5}`) and `(2.13)` (`\label{Gamma}`) in `opinion_10_April_2024.tex:358–380`.
-/

@[expose] public section

open Set Filter Metric Real
open scoped Topology InnerProductSpace BigOperators

namespace Papers.arxiv_2404_07007

section WeightSums

variable {d N M k h : ℕ}

private lemma card_univ_erase_fin {N : ℕ} (i : Fin N) :
    ((Finset.univ : Finset (Fin N)).erase i).card = N - 1 := by
  simp

private lemma card_filter_lt_fin {M h : ℕ} (hhM : h ≤ M) :
    ((Finset.univ : Finset (Fin M)).filter (fun j : Fin M ↦ (j : ℕ) < h)).card = h := by
  have hbij : ((Finset.univ : Finset (Fin M)).filter (fun j : Fin M ↦ (j : ℕ) < h)).card =
      (Finset.range h).card := by
    refine Finset.card_bij (fun (j : Fin M) _ ↦ (j : ℕ))
      (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
      (fun j₁ _ j₂ _ heq ↦ Fin.ext heq) ?_
    intro m hm
    have hm_lt : m < h := Finset.mem_range.mp hm
    refine ⟨⟨m, hm_lt.trans_le hhM⟩, ?_, rfl⟩
    simp [hm_lt]
  simpa using hbij

lemma weightA_nonneg {ψ : EuclideanVec d × EuclideanVec d → ℝ}
    (hψ : IsInfluenceKernel ψ) (x : ℝ → Fin N → EuclideanVec d)
    (t : ℝ) (i j : Fin N) :
    0 ≤ weightA N k h ψ x t i j := by
  rw [weightA_def]
  split_ifs <;> exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (hψ.pos _).le

lemma weightB_nonneg {ψStar : EuclideanVec d × EuclideanVec d → ℝ}
    (hψS : IsInfluenceKernel ψStar) (y : ℝ → Fin M → EuclideanVec d)
    (t : ℝ) (i j : Fin M) :
    0 ≤ weightB M k h ψStar y t i j := by
  rw [weightB_def]
  split_ifs <;> exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (hψS.pos _).le

lemma weightEps_nonneg {τ : ℝ} {φ : EuclideanVec d × EuclideanVec d → ℝ}
    (hφ : IsInfluenceKernel φ) (x : ℝ → Fin N → EuclideanVec d)
    (y : ℝ → Fin M → EuclideanVec d) (t : ℝ) (i : Fin N) (j : Fin M) :
    0 ≤ weightEps N h τ φ x y t i j :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (hφ.pos _).le

lemma weightEta_nonneg {τ : ℝ} {φStar : EuclideanVec d × EuclideanVec d → ℝ}
    (hφS : IsInfluenceKernel φStar) (x : ℝ → Fin N → EuclideanVec d)
    (y : ℝ → Fin M → EuclideanVec d) (t : ℝ) (i : Fin M) (j : Fin N) :
    0 ≤ weightEta M k τ φStar x y t i j :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (hφS.pos _).le

lemma sum_weightA_follower_le (hN : 2 ≤ N)
    {ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ}
    (hψ : IsInfluenceKernel ψ)
    (x : ℝ → Fin N → EuclideanVec d) (t : ℝ) {i : Fin N} (hi : k ≤ (i : ℕ)) :
    ∑ j ∈ Finset.univ.erase i, weightA N k h ψ x t i j ≤ maxWeight ψ ψStar φ φStar := by
  have hN1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by
    have : 0 < N - 1 := by omega
    exact Nat.cast_pos.mpr this
  calc
    ∑ j ∈ Finset.univ.erase i, weightA N k h ψ x t i j
      = ∑ j ∈ Finset.univ.erase i, ((N - 1 : ℕ) : ℝ)⁻¹ * ψ (x t i, x t j) := by
          refine Finset.sum_congr rfl fun j _ ↦ weightA_of_ge hi
    _ ≤ ∑ _j ∈ Finset.univ.erase i,
          ((N - 1 : ℕ) : ℝ)⁻¹ * maxWeight ψ ψStar φ φStar := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (le_maxWeight_psi hψ _) (inv_nonneg.mpr hN1_pos.le)
    _ = (((Finset.univ.erase i).card : ℝ) * ((N - 1 : ℕ) : ℝ)⁻¹) *
          maxWeight ψ ψStar φ φStar := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ = maxWeight ψ ψStar φ φStar := by
          rw [card_univ_erase_fin, mul_inv_cancel₀ hN1_pos.ne', one_mul]

lemma sum_weightA_add_weightEps_leader_le (hN : 2 ≤ N) (hhM : h ≤ M)
    {τ : ℝ} {ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ}
    (hψ : IsInfluenceKernel ψ) (hφ : IsInfluenceKernel φ)
    (x : ℝ → Fin N → EuclideanVec d) (y : ℝ → Fin M → EuclideanVec d)
    (t : ℝ) {i : Fin N} (hi : (i : ℕ) < k) :
    (∑ j ∈ Finset.univ.erase i, weightA N k h ψ x t i j) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ (j : ℕ) < h),
        weightEps N h τ φ x y t i j) ≤ maxWeight ψ ψStar φ φStar := by
  have hNh_pos : (0 : ℝ) < ((N + h - 1 : ℕ) : ℝ) := by
    have : 0 < N + h - 1 := by omega
    exact Nat.cast_pos.mpr this
  have h1 : ∑ j ∈ Finset.univ.erase i, weightA N k h ψ x t i j ≤
      ((N - 1 : ℕ) : ℝ) * (((N + h - 1 : ℕ) : ℝ)⁻¹ * maxWeight ψ ψStar φ φStar) := by
    calc
      ∑ j ∈ Finset.univ.erase i, weightA N k h ψ x t i j
        ≤ ∑ _j ∈ Finset.univ.erase i,
            ((N + h - 1 : ℕ) : ℝ)⁻¹ * maxWeight ψ ψStar φ φStar := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [weightA_of_lt hi]
            exact mul_le_mul_of_nonneg_left (le_maxWeight_psi hψ _) (inv_nonneg.mpr hNh_pos.le)
      _ = ((N - 1 : ℕ) : ℝ) * (((N + h - 1 : ℕ) : ℝ)⁻¹ * maxWeight ψ ψStar φ φStar) := by
            rw [Finset.sum_const, card_univ_erase_fin, nsmul_eq_mul]
  have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ (j : ℕ) < h),
      weightEps N h τ φ x y t i j ≤
      (h : ℝ) * (((N + h - 1 : ℕ) : ℝ)⁻¹ * maxWeight ψ ψStar φ φStar) := by
    calc
      ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ (j : ℕ) < h), weightEps N h τ φ x y t i j
        ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin M ↦ (j : ℕ) < h),
            ((N + h - 1 : ℕ) : ℝ)⁻¹ * maxWeight ψ ψStar φ φStar := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            exact mul_le_mul_of_nonneg_left (le_maxWeight_phi hφ _) (inv_nonneg.mpr hNh_pos.le)
      _ = (h : ℝ) * (((N + h - 1 : ℕ) : ℝ)⁻¹ * maxWeight ψ ψStar φ φStar) := by
            rw [Finset.sum_const, card_filter_lt_fin hhM, nsmul_eq_mul]
  have hcast : ((N - 1 : ℕ) : ℝ) + (h : ℝ) = ((N + h - 1 : ℕ) : ℝ) := by
    have : (N - 1) + h = N + h - 1 := by omega
    exact_mod_cast this
  calc
    (∑ j ∈ Finset.univ.erase i, weightA N k h ψ x t i j) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ (j : ℕ) < h),
          weightEps N h τ φ x y t i j)
      ≤ (((N - 1 : ℕ) : ℝ) + (h : ℝ)) *
          (((N + h - 1 : ℕ) : ℝ)⁻¹ * maxWeight ψ ψStar φ φStar) := by linarith
    _ = maxWeight ψ ψStar φ φStar := by
      rw [hcast, ← mul_assoc, mul_inv_cancel₀ hNh_pos.ne', one_mul]

lemma sum_weightB_follower_le (hM : 2 ≤ M)
    {ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ}
    (hψS : IsInfluenceKernel ψStar)
    (y : ℝ → Fin M → EuclideanVec d) (t : ℝ) {i : Fin M} (hi : h ≤ (i : ℕ)) :
    ∑ j ∈ Finset.univ.erase i, weightB M k h ψStar y t i j ≤ maxWeight ψ ψStar φ φStar := by
  have hM1_pos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := by
    have : 0 < M - 1 := by omega
    exact Nat.cast_pos.mpr this
  calc
    ∑ j ∈ Finset.univ.erase i, weightB M k h ψStar y t i j
      = ∑ j ∈ Finset.univ.erase i, ((M - 1 : ℕ) : ℝ)⁻¹ * ψStar (y t i, y t j) := by
          refine Finset.sum_congr rfl fun j _ ↦ weightB_of_ge hi
    _ ≤ ∑ _j ∈ Finset.univ.erase i,
          ((M - 1 : ℕ) : ℝ)⁻¹ * maxWeight ψ ψStar φ φStar := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (le_maxWeight_psiStar hψS _) (inv_nonneg.mpr hM1_pos.le)
    _ = (((Finset.univ.erase i).card : ℝ) * ((M - 1 : ℕ) : ℝ)⁻¹) *
          maxWeight ψ ψStar φ φStar := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ = maxWeight ψ ψStar φ φStar := by
          rw [card_univ_erase_fin, mul_inv_cancel₀ hM1_pos.ne', one_mul]

lemma sum_weightB_add_weightEta_leader_le (hM : 2 ≤ M) (hkN : k ≤ N)
    {τ : ℝ} {ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ}
    (hψS : IsInfluenceKernel ψStar) (hφS : IsInfluenceKernel φStar)
    (x : ℝ → Fin N → EuclideanVec d) (y : ℝ → Fin M → EuclideanVec d)
    (t : ℝ) {i : Fin M} (hi : (i : ℕ) < h) :
    (∑ j ∈ Finset.univ.erase i, weightB M k h ψStar y t i j) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < k),
        weightEta M k τ φStar x y t i j) ≤ maxWeight ψ ψStar φ φStar := by
  have hMk_pos : (0 : ℝ) < ((M + k - 1 : ℕ) : ℝ) := by
    have : 0 < M + k - 1 := by omega
    exact Nat.cast_pos.mpr this
  have h1 : ∑ j ∈ Finset.univ.erase i, weightB M k h ψStar y t i j ≤
      ((M - 1 : ℕ) : ℝ) * (((M + k - 1 : ℕ) : ℝ)⁻¹ * maxWeight ψ ψStar φ φStar) := by
    calc
      ∑ j ∈ Finset.univ.erase i, weightB M k h ψStar y t i j
        ≤ ∑ _j ∈ Finset.univ.erase i,
            ((M + k - 1 : ℕ) : ℝ)⁻¹ * maxWeight ψ ψStar φ φStar := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [weightB_of_lt hi]
            exact mul_le_mul_of_nonneg_left (le_maxWeight_psiStar hψS _) (inv_nonneg.mpr hMk_pos.le)
      _ = ((M - 1 : ℕ) : ℝ) * (((M + k - 1 : ℕ) : ℝ)⁻¹ * maxWeight ψ ψStar φ φStar) := by
            rw [Finset.sum_const, card_univ_erase_fin, nsmul_eq_mul]
  have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < k),
      weightEta M k τ φStar x y t i j ≤
      (k : ℝ) * (((M + k - 1 : ℕ) : ℝ)⁻¹ * maxWeight ψ ψStar φ φStar) := by
    calc
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < k), weightEta M k τ φStar x y t i j
        ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < k),
            ((M + k - 1 : ℕ) : ℝ)⁻¹ * maxWeight ψ ψStar φ φStar := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            exact mul_le_mul_of_nonneg_left (le_maxWeight_phiStar hφS _) (inv_nonneg.mpr hMk_pos.le)
      _ = (k : ℝ) * (((M + k - 1 : ℕ) : ℝ)⁻¹ * maxWeight ψ ψStar φ φStar) := by
            rw [Finset.sum_const, card_filter_lt_fin hkN, nsmul_eq_mul]
  have hcast : ((M - 1 : ℕ) : ℝ) + (k : ℝ) = ((M + k - 1 : ℕ) : ℝ) := by
    have : (M - 1) + k = M + k - 1 := by omega
    exact_mod_cast this
  calc
    (∑ j ∈ Finset.univ.erase i, weightB M k h ψStar y t i j) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < k),
          weightEta M k τ φStar x y t i j)
      ≤ (((M - 1 : ℕ) : ℝ) + (k : ℝ)) *
          (((M + k - 1 : ℕ) : ℝ)⁻¹ * maxWeight ψ ψStar φ φStar) := by linarith
    _ = maxWeight ψ ψStar φ φStar := by
      rw [hcast, ← mul_assoc, mul_inv_cancel₀ hMk_pos.ne', one_mul]

/-- Derivative of `s ↦ ⟪f s, v⟫_ℝ` from `HasDerivAt f f' t`. -/
lemma hasDerivAt_inner_const_right {f : ℝ → EuclideanVec d} {f' v : EuclideanVec d} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ ⟪f s, v⟫_ℝ) ⟪f', v⟫_ℝ t := by
  simpa using HasDerivAt.inner ℝ hf (hasDerivAt_const t v)

/-- Inner product expansion for `rhsX`. -/
lemma inner_rhsX_eq {τ : ℝ} {ψ φ : EuclideanVec d × EuclideanVec d → ℝ}
    (x : ℝ → Fin N → EuclideanVec d) (y : ℝ → Fin M → EuclideanVec d)
    (v : EuclideanVec d) (t : ℝ) (i : Fin N) :
    ⟪rhsX N M k h τ ψ φ x y t i, v⟫_ℝ =
      (∑ j ∈ Finset.univ.erase i, weightA N k h ψ x t i j * (⟪x t j, v⟫_ℝ - ⟪x t i, v⟫_ℝ)) +
        if (i : ℕ) < k then
          ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ (j : ℕ) < h),
            weightEps N h τ φ x y t i j * (⟪y (t - τ) j, v⟫_ℝ - ⟪x t i, v⟫_ℝ)
        else 0 := by
  rw [rhsX_def, inner_add_left]
  congr 1
  · rw [sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_left, inner_sub_left, RCLike.conj_to_real]
  · split_ifs
    · rw [sum_inner]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_smul_left, inner_sub_left, RCLike.conj_to_real]
    · simp

/-- Inner product expansion for `rhsY`. -/
lemma inner_rhsY_eq {τ : ℝ} {ψStar φStar : EuclideanVec d × EuclideanVec d → ℝ}
    (x : ℝ → Fin N → EuclideanVec d) (y : ℝ → Fin M → EuclideanVec d)
    (v : EuclideanVec d) (t : ℝ) (i : Fin M) :
    ⟪rhsY N M k h τ ψStar φStar x y t i, v⟫_ℝ =
      (∑ j ∈ Finset.univ.erase i, weightB M k h ψStar y t i j * (⟪y t j, v⟫_ℝ - ⟪y t i, v⟫_ℝ)) +
        if (i : ℕ) < h then
          ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < k),
            weightEta M k τ φStar x y t i j * (⟪x (t - τ) j, v⟫_ℝ - ⟪y t i, v⟫_ℝ)
        else 0 := by
  rw [rhsY_def, inner_add_left]
  congr 1
  · rw [sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_left, inner_sub_left, RCLike.conj_to_real]
  · split_ifs
    · rw [sum_inner]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_smul_left, inner_sub_left, RCLike.conj_to_real]
    · simp

end WeightSums

section InvariantProjections

variable {d N M k h : ℕ}

/-- Core upper-bound barrier argument starting at `t_n = 6nτ`: for every `t ≥ 6nτ`, both
`⟪x_i(t), v⟫` and `⟪y_j(t), v⟫` remain bounded above by `M_n`. -/
lemma inner_le_maxProj_from_step (hN : 2 ≤ N) (hM : 2 ≤ M)
    (hkN : k < N) (hhM : h < M) {τ : ℝ} (hτ : 0 < τ)
    {ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ}
    (hψ : IsInfluenceKernel ψ) (hψS : IsInfluenceKernel ψStar)
    (hφ : IsInfluenceKernel φ) (hφS : IsInfluenceKernel φStar)
    {x : ℝ → Fin N → EuclideanVec d} {y : ℝ → Fin M → EuclideanVec d}
    (hsol : IsGlobalSolution N M k h τ ψ ψStar φ φStar x y)
    (v : EuclideanVec d) (n : ℕ) :
    (∀ (i : Fin N) (t : ℝ), 6 * (n : ℝ) * τ ≤ t → ⟪x t i, v⟫_ℝ ≤ maxProj k h τ x y v n) ∧
    (∀ (j : Fin M) (t : ℝ), 6 * (n : ℝ) * τ ≤ t → ⟪y t j, v⟫_ℝ ≤ maxProj k h τ x y v n) := by
  set t0 : ℝ := 6 * (n : ℝ) * τ
  set M_n : ℝ := maxProj k h τ x y v n
  set Λ : ℝ := maxWeight ψ ψStar φ φStar
  have hΛ_pos : 0 < Λ := maxWeight_pos hψ
  have ht0_nonneg : 0 ≤ t0 := by
    dsimp only [t0]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    positivity
  have hComp := (isCompact_stepProjSet hτ.le hsol v n).bddAbove
  have hx_init_leader : ∀ (i : Fin N), (i : ℕ) < k → ∀ s ∈ stepInterval τ n,
      ⟪x s i, v⟫_ℝ ≤ M_n := fun i hi s hs ↦
    le_csSup hComp (mem_stepProjSet_leader_x (h := h) hi hs)
  have hx_init_t0 : ∀ i : Fin N, ⟪x t0 i, v⟫_ℝ ≤ M_n := by
    intro i
    by_cases hi : (i : ℕ) < k
    · exact hx_init_leader i hi t0 ⟨by dsimp [t0]; nlinarith, le_rfl⟩
    · exact le_csSup hComp (mem_stepProjSet_follower_x (h := h) (not_lt.mp hi))
  have hy_init_leader : ∀ (j : Fin M), (j : ℕ) < h → ∀ s ∈ stepInterval τ n,
      ⟪y s j, v⟫_ℝ ≤ M_n := fun j hj s hs ↦
    le_csSup hComp (mem_stepProjSet_leader_y (k := k) hj hs)
  have hy_init_t0 : ∀ j : Fin M, ⟪y t0 j, v⟫_ℝ ≤ M_n := by
    intro j
    by_cases hj : (j : ℕ) < h
    · exact hy_init_leader j hj t0 ⟨by dsimp [t0]; nlinarith, le_rfl⟩
    · exact le_csSup hComp (mem_stepProjSet_follower_y (k := k) (not_lt.mp hj))
  suffices hEps : ∀ ε > 0, ∀ t ≥ t0,
      (∀ i : Fin N, ⟪x t i, v⟫_ℝ < M_n + ε) ∧ (∀ j : Fin M, ⟪y t j, v⟫_ℝ < M_n + ε) by
    refine ⟨fun i t ht ↦ le_of_forall_pos_lt_add fun ε hε ↦ (hEps ε hε t ht).1 i,
      fun j t ht ↦ le_of_forall_pos_lt_add fun ε hε ↦ (hEps ε hε t ht).2 j⟩
  intro ε hε
  by_contra hNotAll
  push Not at hNotAll
  obtain ⟨t_bad, ht_bad_ge, h_bad_imp⟩ := hNotAll
  let Bad : Set ℝ :=
    (⋃ i : Fin N, { t : ℝ | t ∈ Ici t0 ∧ M_n + ε ≤ ⟪x t i, v⟫_ℝ }) ∪
    (⋃ j : Fin M, { t : ℝ | t ∈ Ici t0 ∧ M_n + ε ≤ ⟪y t j, v⟫_ℝ })
  have hBad_iff : ∀ s : ℝ, s ∈ Bad ↔ t0 ≤ s ∧
      ¬ ((∀ i : Fin N, ⟪x s i, v⟫_ℝ < M_n + ε) ∧ (∀ j : Fin M, ⟪y s j, v⟫_ℝ < M_n + ε)) := by
    intro s
    simp only [Bad, mem_union, mem_iUnion, mem_Ici, mem_ofPred_eq]
    constructor
    · rintro (⟨i, hs0, hxi⟩ | ⟨j, hs0, hyj⟩)
      · exact ⟨hs0, fun hall ↦ (hall.1 i).not_ge hxi⟩
      · exact ⟨hs0, fun hall ↦ (hall.2 j).not_ge hyj⟩
    · rintro ⟨hs0, hnot⟩
      by_cases hx_all : ∀ i : Fin N, ⟪x s i, v⟫_ℝ < M_n + ε
      · have hy_not : ¬ ∀ j : Fin M, ⟪y s j, v⟫_ℝ < M_n + ε := fun hy_all ↦ hnot ⟨hx_all, hy_all⟩
        push Not at hy_not
        obtain ⟨j, hj⟩ := hy_not
        exact Or.inr ⟨j, hs0, hj⟩
      · push Not at hx_all
        obtain ⟨i, hi⟩ := hx_all
        exact Or.inl ⟨i, hs0, hi⟩
  have hBad_ne : Bad.Nonempty := by
    refine ⟨t_bad, (hBad_iff t_bad).mpr ⟨ht_bad_ge, ?_⟩⟩
    rintro ⟨hx_ok, hy_ok⟩
    obtain ⟨j, hj⟩ := h_bad_imp hx_ok
    exact (hy_ok j).not_ge hj
  have hBad_bdd : BddBelow Bad := ⟨t0, fun s hs ↦ ((hBad_iff s).mp hs).1⟩
  set S : ℝ := sInf Bad
  have hS_ge_t0 : t0 ≤ S := le_csInf hBad_ne fun s hs ↦ ((hBad_iff s).mp hs).1
  have hBad_closed : IsClosed Bad := by
    refine IsClosed.union ?_ ?_
    · refine isClosed_iUnion_of_finite fun i ↦ ?_
      exact IsClosed.isClosed_le isClosed_Ici continuousOn_const
        (((hsol.continuousOn_x_Ici_zero hτ.le i).mono
          (Ici_subset_Ici.mpr ht0_nonneg)).inner continuousOn_const)
    · refine isClosed_iUnion_of_finite fun j ↦ ?_
      exact IsClosed.isClosed_le isClosed_Ici continuousOn_const
        (((hsol.continuousOn_y_Ici_zero hτ.le j).mono
          (Ici_subset_Ici.mpr ht0_nonneg)).inner continuousOn_const)
  have hS_mem : S ∈ Bad := hBad_closed.csInf_mem hBad_ne hBad_bdd
  have hS_not_good := ((hBad_iff S).mp hS_mem).2
  have ht0_good : (∀ i : Fin N, ⟪x t0 i, v⟫_ℝ < M_n + ε) ∧
      (∀ j : Fin M, ⟪y t0 j, v⟫_ℝ < M_n + ε) :=
    ⟨fun i ↦ (hx_init_t0 i).trans_lt (lt_add_of_pos_right _ hε),
     fun j ↦ (hy_init_t0 j).trans_lt (lt_add_of_pos_right _ hε)⟩
  have hS_gt_t0 : t0 < S := lt_of_le_of_ne hS_ge_t0 fun heq ↦ hS_not_good (heq ▸ ht0_good)
  have hBefore : ∀ s ∈ Ico t0 S,
      (∀ i : Fin N, ⟪x s i, v⟫_ℝ < M_n + ε) ∧ (∀ j : Fin M, ⟪y s j, v⟫_ℝ < M_n + ε) := by
    intro s hs
    by_contra hs_not
    have hs_mem : s ∈ Bad := (hBad_iff s).mpr ⟨hs.1, hs_not⟩
    exact hs.2.not_ge (csInf_le hBad_bdd hs_mem)
  have hx_le_on : ∀ i : Fin N, ∀ s ∈ Icc t0 S, ⟪x s i, v⟫_ℝ ≤ M_n + ε := by
    intro i s hs
    rcases hs.2.eq_or_lt with rfl | hlt
    · have hcont : ContinuousWithinAt (fun u ↦ ⟪x u i, v⟫_ℝ) (Iio S) S :=
        (((hsol.continuousOn_x_Ici_zero hτ.le i).continuousAt
          (Ici_mem_nhds (ht0_nonneg.trans_lt hS_gt_t0))).continuousWithinAt
            (s := Iio S)).inner continuousWithinAt_const
      refine le_of_tendsto hcont ?_
      filter_upwards [Ioo_mem_nhdsLT hS_gt_t0] with u hu
      exact ((hBefore u ⟨hu.1.le, hu.2⟩).1 i).le
    · exact ((hBefore s ⟨hs.1, hlt⟩).1 i).le
  have hy_le_on : ∀ j : Fin M, ∀ s ∈ Icc t0 S, ⟪y s j, v⟫_ℝ ≤ M_n + ε := by
    intro j s hs
    rcases hs.2.eq_or_lt with rfl | hlt
    · have hcont : ContinuousWithinAt (fun u ↦ ⟪y u j, v⟫_ℝ) (Iio S) S :=
        (((hsol.continuousOn_y_Ici_zero hτ.le j).continuousAt
          (Ici_mem_nhds (ht0_nonneg.trans_lt hS_gt_t0))).continuousWithinAt
            (s := Iio S)).inner continuousWithinAt_const
      refine le_of_tendsto hcont ?_
      filter_upwards [Ioo_mem_nhdsLT hS_gt_t0] with u hu
      exact ((hBefore u ⟨hu.1.le, hu.2⟩).2 j).le
    · exact ((hBefore s ⟨hs.1, hlt⟩).2 j).le
  have hy_delay_le : ∀ j : Fin M, (j : ℕ) < h → ∀ s ∈ Ioc t0 S,
      ⟪y (s - τ) j, v⟫_ℝ ≤ M_n + ε := by
    intro j hj s hs
    by_cases hs_tau : s - τ ≤ t0
    · have hmem : s - τ ∈ stepInterval τ n := by
        refine ⟨?_, hs_tau⟩
        dsimp [t0] at hs ⊢
        linarith [hs.1]
      exact (hy_init_leader j hj (s - τ) hmem).trans (by linarith)
    · push Not at hs_tau
      exact hy_le_on j (s - τ) ⟨hs_tau.le, by linarith [hs.2]⟩
  have hx_delay_le : ∀ j : Fin N, (j : ℕ) < k → ∀ s ∈ Ioc t0 S,
      ⟪x (s - τ) j, v⟫_ℝ ≤ M_n + ε := by
    intro j hj s hs
    by_cases hs_tau : s - τ ≤ t0
    · have hmem : s - τ ∈ stepInterval τ n := by
        refine ⟨?_, hs_tau⟩
        dsimp [t0] at hs ⊢
        linarith [hs.1]
      exact (hx_init_leader j hj (s - τ) hmem).trans (by linarith)
    · push Not at hs_tau
      exact hx_le_on j (s - τ) ⟨hs_tau.le, by linarith [hs.2]⟩
  have hx_strict_S : ∀ i : Fin N, ⟪x S i, v⟫_ℝ < M_n + ε := by
    intro i
    have hg_cont : ContinuousOn (fun s ↦ ⟪x s i, v⟫_ℝ) (Icc t0 S) := by
      have hc := (hsol.continuousOn_x_Ici_zero hτ.le i).mono
        (fun s hs ↦ ht0_nonneg.trans hs.1 : Icc t0 S ⊆ Ici 0)
      exact hc.inner continuousOn_const
    have hg_deriv : ∀ s ∈ Ioc t0 S,
        HasDerivAt (fun u ↦ ⟪x u i, v⟫_ℝ) ⟪rhsX N M k h τ ψ φ x y s i, v⟫_ℝ s :=
      fun s hs ↦ hasDerivAt_inner_const_right
        (hsol.hasDerivAt_x i s (ht0_nonneg.trans_lt hs.1))
    have hineq : ∀ s ∈ Ioc t0 S,
        ⟪rhsX N M k h τ ψ φ x y s i, v⟫_ℝ ≤ Λ * (M_n + ε) - Λ * ⟪x s i, v⟫_ℝ := by
      intro s hs
      have hgap_nonneg : 0 ≤ M_n + ε - ⟪x s i, v⟫_ℝ :=
        sub_nonneg.mpr (hx_le_on i s ⟨hs.1.le, hs.2⟩)
      rw [inner_rhsX_eq]
      by_cases hi : (i : ℕ) < k
      · rw [ite_eq_left hi]
        have hsum1 : ∑ j ∈ Finset.univ.erase i,
            weightA N k h ψ x s i j * (⟪x s j, v⟫_ℝ - ⟪x s i, v⟫_ℝ) ≤
            (∑ j ∈ Finset.univ.erase i, weightA N k h ψ x s i j) * (M_n + ε - ⟪x s i, v⟫_ℝ) := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left ?_ (weightA_nonneg hψ x s i j)
          linarith [hx_le_on j s ⟨hs.1.le, hs.2⟩]
        have hsum2 : ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ (j : ℕ) < h),
            weightEps N h τ φ x y s i j * (⟪y (s - τ) j, v⟫_ℝ - ⟪x s i, v⟫_ℝ) ≤
            (∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ (j : ℕ) < h),
              weightEps N h τ φ x y s i j) * (M_n + ε - ⟪x s i, v⟫_ℝ) := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun j hj ↦
            mul_le_mul_of_nonneg_left ?_ (weightEps_nonneg hφ x y s i j)
          linarith [hy_delay_le j (Finset.mem_filter.mp hj).2 s hs]
        have hw := sum_weightA_add_weightEps_leader_le (τ := τ) (ψStar := ψStar) (φStar := φStar)
          hN hhM.le hψ hφ x y s hi
        have hprod := mul_le_mul_of_nonneg_right hw hgap_nonneg
        linarith
      · rw [ite_eq_right hi, add_zero]
        have hsum1 : ∑ j ∈ Finset.univ.erase i,
            weightA N k h ψ x s i j * (⟪x s j, v⟫_ℝ - ⟪x s i, v⟫_ℝ) ≤
            (∑ j ∈ Finset.univ.erase i, weightA N k h ψ x s i j) * (M_n + ε - ⟪x s i, v⟫_ℝ) := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left ?_ (weightA_nonneg hψ x s i j)
          linarith [hx_le_on j s ⟨hs.1.le, hs.2⟩]
        have hw := sum_weightA_follower_le (h := h) (ψStar := ψStar) (φ := φ) (φStar := φStar)
          hN hψ x s (not_lt.mp hi)
        have hprod := mul_le_mul_of_nonneg_right hw hgap_nonneg
        linarith
    have hgr := gronwall_upper_affine hg_cont hg_deriv hineq S ⟨hS_gt_t0.le, le_rfl⟩
    have hexp_pos : 0 < exp (-Λ * (S - t0)) := exp_pos _
    calc
      ⟪x S i, v⟫_ℝ ≤ exp (-Λ * (S - t0)) * ⟪x t0 i, v⟫_ℝ +
          (M_n + ε) * (1 - exp (-Λ * (S - t0))) := hgr
      _ ≤ exp (-Λ * (S - t0)) * M_n + (M_n + ε) * (1 - exp (-Λ * (S - t0))) := by
          gcongr
          exact hx_init_t0 i
      _ = M_n + ε - ε * exp (-Λ * (S - t0)) := by ring
      _ < M_n + ε := by linarith [mul_pos hε hexp_pos]
  have hy_strict_S : ∀ j : Fin M, ⟪y S j, v⟫_ℝ < M_n + ε := by
    intro j
    have hg_cont : ContinuousOn (fun s ↦ ⟪y s j, v⟫_ℝ) (Icc t0 S) := by
      have hc := (hsol.continuousOn_y_Ici_zero hτ.le j).mono
        (fun s hs ↦ ht0_nonneg.trans hs.1 : Icc t0 S ⊆ Ici 0)
      exact hc.inner continuousOn_const
    have hg_deriv : ∀ s ∈ Ioc t0 S,
        HasDerivAt (fun u ↦ ⟪y u j, v⟫_ℝ) ⟪rhsY N M k h τ ψStar φStar x y s j, v⟫_ℝ s :=
      fun s hs ↦ hasDerivAt_inner_const_right
        (hsol.hasDerivAt_y j s (ht0_nonneg.trans_lt hs.1))
    have hineq : ∀ s ∈ Ioc t0 S,
        ⟪rhsY N M k h τ ψStar φStar x y s j, v⟫_ℝ ≤ Λ * (M_n + ε) - Λ * ⟪y s j, v⟫_ℝ := by
      intro s hs
      have hgap_nonneg : 0 ≤ M_n + ε - ⟪y s j, v⟫_ℝ :=
        sub_nonneg.mpr (hy_le_on j s ⟨hs.1.le, hs.2⟩)
      rw [inner_rhsY_eq]
      by_cases hj : (j : ℕ) < h
      · rw [ite_eq_left hj]
        have hsum1 : ∑ l ∈ Finset.univ.erase j,
            weightB M k h ψStar y s j l * (⟪y s l, v⟫_ℝ - ⟪y s j, v⟫_ℝ) ≤
            (∑ l ∈ Finset.univ.erase j, weightB M k h ψStar y s j l) *
              (M_n + ε - ⟪y s j, v⟫_ℝ) := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun l _ ↦
            mul_le_mul_of_nonneg_left ?_ (weightB_nonneg hψS y s j l)
          linarith [hy_le_on l s ⟨hs.1.le, hs.2⟩]
        have hsum2 : ∑ l ∈ Finset.univ.filter (fun l : Fin N ↦ (l : ℕ) < k),
            weightEta M k τ φStar x y s j l * (⟪x (s - τ) l, v⟫_ℝ - ⟪y s j, v⟫_ℝ) ≤
            (∑ l ∈ Finset.univ.filter (fun l : Fin N ↦ (l : ℕ) < k),
              weightEta M k τ φStar x y s j l) * (M_n + ε - ⟪y s j, v⟫_ℝ) := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun l hl ↦
            mul_le_mul_of_nonneg_left ?_ (weightEta_nonneg hφS x y s j l)
          linarith [hx_delay_le l (Finset.mem_filter.mp hl).2 s hs]
        have hw := sum_weightB_add_weightEta_leader_le (τ := τ) (ψ := ψ) (φ := φ)
          hM hkN.le hψS hφS x y s hj
        have hprod := mul_le_mul_of_nonneg_right hw hgap_nonneg
        linarith
      · rw [ite_eq_right hj, add_zero]
        have hsum1 : ∑ l ∈ Finset.univ.erase j,
            weightB M k h ψStar y s j l * (⟪y s l, v⟫_ℝ - ⟪y s j, v⟫_ℝ) ≤
            (∑ l ∈ Finset.univ.erase j, weightB M k h ψStar y s j l) *
              (M_n + ε - ⟪y s j, v⟫_ℝ) := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun l _ ↦
            mul_le_mul_of_nonneg_left ?_ (weightB_nonneg hψS y s j l)
          linarith [hy_le_on l s ⟨hs.1.le, hs.2⟩]
        have hw := sum_weightB_follower_le (k := k) (ψ := ψ) (φ := φ) (φStar := φStar)
          hM hψS y s (not_lt.mp hj)
        have hprod := mul_le_mul_of_nonneg_right hw hgap_nonneg
        linarith
    have hgr := gronwall_upper_affine hg_cont hg_deriv hineq S ⟨hS_gt_t0.le, le_rfl⟩
    have hexp_pos : 0 < exp (-Λ * (S - t0)) := exp_pos _
    calc
      ⟪y S j, v⟫_ℝ ≤ exp (-Λ * (S - t0)) * ⟪y t0 j, v⟫_ℝ +
          (M_n + ε) * (1 - exp (-Λ * (S - t0))) := hgr
      _ ≤ exp (-Λ * (S - t0)) * M_n + (M_n + ε) * (1 - exp (-Λ * (S - t0))) := by
          gcongr
          exact hy_init_t0 j
      _ = M_n + ε - ε * exp (-Λ * (S - t0)) := by ring
      _ < M_n + ε := by linarith [mul_pos hε hexp_pos]
  exact hS_not_good ⟨hx_strict_S, hy_strict_S⟩

/-- Dual lower-bound barrier argument from `v ↦ -v`: for every `t ≥ 6nτ`, both `⟪x_i(t), v⟫` and
`⟪y_j(t), v⟫` remain bounded below by `m_n`. -/
lemma minProj_le_inner_from_step (hN : 2 ≤ N) (hM : 2 ≤ M)
    (hkN : k < N) (hhM : h < M) {τ : ℝ} (hτ : 0 < τ)
    {ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ}
    (hψ : IsInfluenceKernel ψ) (hψS : IsInfluenceKernel ψStar)
    (hφ : IsInfluenceKernel φ) (hφS : IsInfluenceKernel φStar)
    {x : ℝ → Fin N → EuclideanVec d} {y : ℝ → Fin M → EuclideanVec d}
    (hsol : IsGlobalSolution N M k h τ ψ ψStar φ φStar x y)
    (v : EuclideanVec d) (n : ℕ) :
    (∀ (i : Fin N) (t : ℝ), 6 * (n : ℝ) * τ ≤ t → minProj k h τ x y v n ≤ ⟪x t i, v⟫_ℝ) ∧
    (∀ (j : Fin M) (t : ℝ), 6 * (n : ℝ) * τ ≤ t → minProj k h τ x y v n ≤ ⟪y t j, v⟫_ℝ) := by
  have hneg := inner_le_maxProj_from_step hN hM hkN hhM hτ hψ hψS hφ hφS hsol (-v) n
  refine ⟨fun i t ht ↦ ?_, fun j t ht ↦ ?_⟩
  · have h1 := hneg.1 i t ht
    rw [inner_neg_right, maxProj_neg] at h1
    linarith
  · have h1 := hneg.2 j t ht
    rw [inner_neg_right, maxProj_neg] at h1
    linarith

/-- Step-`n` directional invariance for the first population: `⟪x_i(t), v⟫ ∈ [m_n, M_n]` for
leaders on `[(6n - 1)τ, ∞)` and followers on `[6nτ, ∞)`. -/
theorem inner_x_mem_Icc_stepProj (hN : 2 ≤ N) (hM : 2 ≤ M)
    (hkN : k < N) (hhM : h < M) {τ : ℝ} (hτ : 0 < τ)
    {ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ}
    (hψ : IsInfluenceKernel ψ) (hψS : IsInfluenceKernel ψStar)
    (hφ : IsInfluenceKernel φ) (hφS : IsInfluenceKernel φStar)
    {x : ℝ → Fin N → EuclideanVec d} {y : ℝ → Fin M → EuclideanVec d}
    (hsol : IsGlobalSolution N M k h τ ψ ψStar φ φStar x y)
    (v : EuclideanVec d) (n : ℕ) :
    (∀ (i : Fin N), (i : ℕ) < k → ∀ t ≥ (6 * (n : ℝ) - 1) * τ,
      ⟪x t i, v⟫_ℝ ∈ Icc (minProj k h τ x y v n) (maxProj k h τ x y v n)) ∧
    (∀ (i : Fin N), k ≤ (i : ℕ) → ∀ t ≥ 6 * (n : ℝ) * τ,
      ⟪x t i, v⟫_ℝ ∈ Icc (minProj k h τ x y v n) (maxProj k h τ x y v n)) := by
  have hup := inner_le_maxProj_from_step hN hM hkN hhM hτ hψ hψS hφ hφS hsol v n
  have hlo := minProj_le_inner_from_step hN hM hkN hhM hτ hψ hψS hφ hφS hsol v n
  have hComp := isCompact_stepProjSet hτ.le hsol v n
  refine ⟨fun i hi t ht ↦ ?_, fun i _ t ht ↦ ⟨hlo.1 i t ht, hup.1 i t ht⟩⟩
  by_cases ht6 : t ≤ 6 * (n : ℝ) * τ
  · have hmem := mem_stepProjSet_leader_x (k := k) (h := h) (x := x) (y := y) (v := v) hi ⟨ht, ht6⟩
    exact ⟨csInf_le hComp.bddBelow hmem, le_csSup hComp.bddAbove hmem⟩
  · push Not at ht6
    exact ⟨hlo.1 i t ht6.le, hup.1 i t ht6.le⟩

/-- Step-`n` directional invariance for the second population: `⟪y_j(t), v⟫ ∈ [m_n, M_n]` for
leaders on `[(6n - 1)τ, ∞)` and followers on `[6nτ, ∞)`. -/
theorem inner_y_mem_Icc_stepProj (hN : 2 ≤ N) (hM : 2 ≤ M)
    (hkN : k < N) (hhM : h < M) {τ : ℝ} (hτ : 0 < τ)
    {ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ}
    (hψ : IsInfluenceKernel ψ) (hψS : IsInfluenceKernel ψStar)
    (hφ : IsInfluenceKernel φ) (hφS : IsInfluenceKernel φStar)
    {x : ℝ → Fin N → EuclideanVec d} {y : ℝ → Fin M → EuclideanVec d}
    (hsol : IsGlobalSolution N M k h τ ψ ψStar φ φStar x y)
    (v : EuclideanVec d) (n : ℕ) :
    (∀ (j : Fin M), (j : ℕ) < h → ∀ t ≥ (6 * (n : ℝ) - 1) * τ,
      ⟪y t j, v⟫_ℝ ∈ Icc (minProj k h τ x y v n) (maxProj k h τ x y v n)) ∧
    (∀ (j : Fin M), h ≤ (j : ℕ) → ∀ t ≥ 6 * (n : ℝ) * τ,
      ⟪y t j, v⟫_ℝ ∈ Icc (minProj k h τ x y v n) (maxProj k h τ x y v n)) := by
  have hup := inner_le_maxProj_from_step hN hM hkN hhM hτ hψ hψS hφ hφS hsol v n
  have hlo := minProj_le_inner_from_step hN hM hkN hhM hτ hψ hψS hφ hφS hsol v n
  have hComp := isCompact_stepProjSet hτ.le hsol v n
  refine ⟨fun j hj t ht ↦ ?_, fun j _ t ht ↦ ⟨hlo.2 j t ht, hup.2 j t ht⟩⟩
  by_cases ht6 : t ≤ 6 * (n : ℝ) * τ
  · have hmem := mem_stepProjSet_leader_y (k := k) (h := h) (x := x) (y := y) (v := v) hj ⟨ht, ht6⟩
    exact ⟨csInf_le hComp.bddBelow hmem, le_csSup hComp.bddAbove hmem⟩
  · push Not at ht6
    exact ⟨hlo.2 j t ht6.le, hup.2 j t ht6.le⟩

/-- Directional invariance for the first population (`\label{2.1}`, `\label{1}`): for every
`v ∈ ℝ^d`, first-population opinions satisfy `m_0 ≤ ⟪x_i(t), v⟫ ≤ M_0` for leaders (`i < k`,
`t ≥ -τ`) and followers (`k ≤ i`, `t ≥ 0`). -/
theorem inner_x_mem_Icc_initProj (hN : 2 ≤ N) (hM : 2 ≤ M)
    (hkN : k < N) (hhM : h < M) {τ : ℝ} (hτ : 0 < τ)
    {ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ}
    (hψ : IsInfluenceKernel ψ) (hψS : IsInfluenceKernel ψStar)
    (hφ : IsInfluenceKernel φ) (hφS : IsInfluenceKernel φStar)
    {x : ℝ → Fin N → EuclideanVec d} {y : ℝ → Fin M → EuclideanVec d}
    (hsol : IsGlobalSolution N M k h τ ψ ψStar φ φStar x y)
    (v : EuclideanVec d) :
    (∀ (i : Fin N), (i : ℕ) < k → ∀ t ≥ -τ,
      ⟪x t i, v⟫_ℝ ∈ Icc (initMinProj k h τ x y v) (initMaxProj k h τ x y v)) ∧
    (∀ (i : Fin N), k ≤ (i : ℕ) → ∀ t ≥ 0,
      ⟪x t i, v⟫_ℝ ∈ Icc (initMinProj k h τ x y v) (initMaxProj k h τ x y v)) := by
  simpa using inner_x_mem_Icc_stepProj hN hM hkN hhM hτ hψ hψS hφ hφS hsol v 0

/-- Directional invariance for the second population (`\label{2.1}`, `\label{2}`): for every
`v ∈ ℝ^d`, second-population opinions satisfy `m_0 ≤ ⟪y_j(t), v⟫ ≤ M_0` for leaders (`j < h`,
`t ≥ -τ`) and followers (`h ≤ j`, `t ≥ 0`). -/
theorem inner_y_mem_Icc_initProj (hN : 2 ≤ N) (hM : 2 ≤ M)
    (hkN : k < N) (hhM : h < M) {τ : ℝ} (hτ : 0 < τ)
    {ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ}
    (hψ : IsInfluenceKernel ψ) (hψS : IsInfluenceKernel ψStar)
    (hφ : IsInfluenceKernel φ) (hφS : IsInfluenceKernel φStar)
    {x : ℝ → Fin N → EuclideanVec d} {y : ℝ → Fin M → EuclideanVec d}
    (hsol : IsGlobalSolution N M k h τ ψ ψStar φ φStar x y)
    (v : EuclideanVec d) :
    (∀ (j : Fin M), (j : ℕ) < h → ∀ t ≥ -τ,
      ⟪y t j, v⟫_ℝ ∈ Icc (initMinProj k h τ x y v) (initMaxProj k h τ x y v)) ∧
    (∀ (j : Fin M), h ≤ (j : ℕ) → ∀ t ≥ 0,
      ⟪y t j, v⟫_ℝ ∈ Icc (initMinProj k h τ x y v) (initMaxProj k h τ x y v)) := by
  simpa using inner_y_mem_Icc_stepProj hN hM hkN hhM hτ hψ hψS hφ hφS hsol v 0

end InvariantProjections

section NormAndKernelBounds

variable {d N M k h : ℕ}

private lemma initMaxProj_le_initNormBound_of_norm_eq_one (hN : 0 < N) {τ : ℝ} (hτ : 0 ≤ τ)
    {ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ}
    {x : ℝ → Fin N → EuclideanVec d} {y : ℝ → Fin M → EuclideanVec d}
    (hsol : IsGlobalSolution N M k h τ ψ ψStar φ φStar x y)
    {v : EuclideanVec d} (hv : ‖v‖ = 1) :
    initMaxProj k h τ x y v ≤ initNormBound k h τ x y := by
  have hBdd := (isCompact_initNormSet hsol).bddAbove
  refine csSup_le (stepProjSet_nonempty hN hτ x y v 0) ?_
  rintro r (((hxl | hxf) | hyl) | hyf)
  · rcases mem_iUnion.mp hxl with ⟨i, t, ht, rfl⟩
    rw [stepInterval_zero] at ht
    calc
      ⟪x t i.1, v⟫_ℝ ≤ ‖x t i.1‖ * ‖v‖ := real_inner_le_norm _ _
      _ = ‖x t i.1‖ := by rw [hv, mul_one]
      _ ≤ initNormBound k h τ x y :=
        le_csSup hBdd (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨i, t, ht, rfl⟩)))))
  · rcases mem_iUnion.mp hxf with ⟨i, hr⟩
    rw [mem_singleton_iff] at hr
    rw [hr, Nat.cast_zero, mul_zero, zero_mul]
    calc
      ⟪x 0 i.1, v⟫_ℝ ≤ ‖x 0 i.1‖ * ‖v‖ := real_inner_le_norm _ _
      _ = ‖x 0 i.1‖ := by rw [hv, mul_one]
      _ ≤ initNormBound k h τ x y :=
        le_csSup hBdd (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨i, rfl⟩))))
  · rcases mem_iUnion.mp hyl with ⟨j, t, ht, rfl⟩
    rw [stepInterval_zero] at ht
    calc
      ⟪y t j.1, v⟫_ℝ ≤ ‖y t j.1‖ * ‖v‖ := real_inner_le_norm _ _
      _ = ‖y t j.1‖ := by rw [hv, mul_one]
      _ ≤ initNormBound k h τ x y :=
        le_csSup hBdd (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, t, ht, rfl⟩)))
  · rcases mem_iUnion.mp hyf with ⟨j, hr⟩
    rw [mem_singleton_iff] at hr
    rw [hr, Nat.cast_zero, mul_zero, zero_mul]
    calc
      ⟪y 0 j.1, v⟫_ℝ ≤ ‖y 0 j.1‖ * ‖v‖ := real_inner_le_norm _ _
      _ = ‖y 0 j.1‖ := by rw [hv, mul_one]
      _ ≤ initNormBound k h τ x y :=
        le_csSup hBdd (Or.inr (mem_iUnion.mpr ⟨j, rfl⟩))

private lemma norm_le_of_inner_unit_le {w : EuclideanVec d} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : EuclideanVec d, ‖v‖ = 1 → ⟪w, v⟫_ℝ ≤ C) :
    ‖w‖ ≤ C := by
  by_cases hw : ‖w‖ = 0
  · linarith
  · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw)
    let v : EuclideanVec d := ‖w‖⁻¹ • w
    have hv_norm : ‖v‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos), inv_mul_cancel₀ hw_pos.ne']
    have h_inner : ⟪w, v⟫_ℝ = ‖w‖ := by
      simp only [v, inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hw_pos.ne']
    rw [← h_inner]
    exact h v hv_norm

/-- Uniform state-norm bound for the first population (`\label{2.4}`, `\label{eq16}`): every
first-population state satisfies `‖x_i(t)‖ ≤ C_0` (`t ≥ -τ` for leaders `i < k`, and `t ≥ 0` for
followers `k ≤ i`). -/
theorem norm_x_le_initNormBound (hN : 2 ≤ N) (hM : 2 ≤ M)
    (hkN : k < N) (hhM : h < M) {τ : ℝ} (hτ : 0 < τ)
    {ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ}
    (hψ : IsInfluenceKernel ψ) (hψS : IsInfluenceKernel ψStar)
    (hφ : IsInfluenceKernel φ) (hφS : IsInfluenceKernel φStar)
    {x : ℝ → Fin N → EuclideanVec d} {y : ℝ → Fin M → EuclideanVec d}
    (hsol : IsGlobalSolution N M k h τ ψ ψStar φ φStar x y) :
    (∀ (i : Fin N), (i : ℕ) < k → ∀ t ≥ -τ, ‖x t i‖ ≤ initNormBound k h τ x y) ∧
    (∀ (i : Fin N), k ≤ (i : ℕ) → ∀ t ≥ 0, ‖x t i‖ ≤ initNormBound k h τ x y) := by
  have hN_pos : 0 < N := by omega
  have hC0_nn := initNormBound_nonneg hsol
  refine ⟨fun i hi t ht ↦ norm_le_of_inner_unit_le hC0_nn fun v hv ↦ ?_,
    fun i hi t ht ↦ norm_le_of_inner_unit_le hC0_nn fun v hv ↦ ?_⟩
  · exact ((inner_x_mem_Icc_initProj hN hM hkN hhM hτ hψ hψS hφ hφS hsol v).1 i hi t ht).2.trans
      (initMaxProj_le_initNormBound_of_norm_eq_one hN_pos hτ.le hsol hv)
  · exact ((inner_x_mem_Icc_initProj hN hM hkN hhM hτ hψ hψS hφ hφS hsol v).2 i hi t ht).2.trans
      (initMaxProj_le_initNormBound_of_norm_eq_one hN_pos hτ.le hsol hv)

/-- Uniform state-norm bound for the second population (`\label{2.4}`, `\label{eq16}`): every
second-population state satisfies `‖y_j(t)‖ ≤ C_0` (`t ≥ -τ` for leaders `j < h`, and `t ≥ 0` for
followers `h ≤ j`). -/
theorem norm_y_le_initNormBound (hN : 2 ≤ N) (hM : 2 ≤ M)
    (hkN : k < N) (hhM : h < M) {τ : ℝ} (hτ : 0 < τ)
    {ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ}
    (hψ : IsInfluenceKernel ψ) (hψS : IsInfluenceKernel ψStar)
    (hφ : IsInfluenceKernel φ) (hφS : IsInfluenceKernel φStar)
    {x : ℝ → Fin N → EuclideanVec d} {y : ℝ → Fin M → EuclideanVec d}
    (hsol : IsGlobalSolution N M k h τ ψ ψStar φ φStar x y) :
    (∀ (j : Fin M), (j : ℕ) < h → ∀ t ≥ -τ, ‖y t j‖ ≤ initNormBound k h τ x y) ∧
    (∀ (j : Fin M), h ≤ (j : ℕ) → ∀ t ≥ 0, ‖y t j‖ ≤ initNormBound k h τ x y) := by
  have hN_pos : 0 < N := by omega
  have hC0_nn := initNormBound_nonneg hsol
  refine ⟨fun j hj t ht ↦ norm_le_of_inner_unit_le hC0_nn fun v hv ↦ ?_,
    fun j hj t ht ↦ norm_le_of_inner_unit_le hC0_nn fun v hv ↦ ?_⟩
  · exact ((inner_y_mem_Icc_initProj hN hM hkN hhM hτ hψ hψS hφ hφS hsol v).1 j hj t ht).2.trans
      (initMaxProj_le_initNormBound_of_norm_eq_one hN_pos hτ.le hsol hv)
  · exact ((inner_y_mem_Icc_initProj hN hM hkN hhM hτ hψ hψS hφ hφS hsol v).2 j hj t ht).2.trans
      (initMaxProj_le_initNormBound_of_norm_eq_one hN_pos hτ.le hsol hv)

lemma norm_x_le_initNormBound_of_nonneg (hN : 2 ≤ N) (hM : 2 ≤ M)
    (hkN : k < N) (hhM : h < M) {τ : ℝ} (hτ : 0 < τ)
    {ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ}
    (hψ : IsInfluenceKernel ψ) (hψS : IsInfluenceKernel ψStar)
    (hφ : IsInfluenceKernel φ) (hφS : IsInfluenceKernel φStar)
    {x : ℝ → Fin N → EuclideanVec d} {y : ℝ → Fin M → EuclideanVec d}
    (hsol : IsGlobalSolution N M k h τ ψ ψStar φ φStar x y)
    (i : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    ‖x t i‖ ≤ initNormBound k h τ x y := by
  have hx := norm_x_le_initNormBound hN hM hkN hhM hτ hψ hψS hφ hφS hsol
  by_cases hi : (i : ℕ) < k
  · exact hx.1 i hi t (by linarith)
  · exact hx.2 i (not_lt.mp hi) t ht

lemma norm_y_le_initNormBound_of_nonneg (hN : 2 ≤ N) (hM : 2 ≤ M)
    (hkN : k < N) (hhM : h < M) {τ : ℝ} (hτ : 0 < τ)
    {ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ}
    (hψ : IsInfluenceKernel ψ) (hψS : IsInfluenceKernel ψStar)
    (hφ : IsInfluenceKernel φ) (hφS : IsInfluenceKernel φStar)
    {x : ℝ → Fin N → EuclideanVec d} {y : ℝ → Fin M → EuclideanVec d}
    (hsol : IsGlobalSolution N M k h τ ψ ψStar φ φStar x y)
    (j : Fin M) {t : ℝ} (ht : 0 ≤ t) :
    ‖y t j‖ ≤ initNormBound k h τ x y := by
  have hy := norm_y_le_initNormBound hN hM hkN hhM hτ hψ hψS hφ hφS hsol
  by_cases hj : (j : ℕ) < h
  · exact hy.1 j hj t (by linarith)
  · exact hy.2 j (not_lt.mp hj) t ht

/-- Uniform positive lower bound for `ψ` along trajectories (`\label{2.5}`): for all `t ≥ 0` and
`i, j`, `ψ(x_i(t), x_j(t)) ≥ Γ`. -/
theorem psi_ge_minWeight (hN : 2 ≤ N) (hM : 2 ≤ M)
    (hkN : k < N) (hhM : h < M) {τ : ℝ} (hτ : 0 < τ)
    {ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ}
    (hψ : IsInfluenceKernel ψ) (hψS : IsInfluenceKernel ψStar)
    (hφ : IsInfluenceKernel φ) (hφS : IsInfluenceKernel φStar)
    {x : ℝ → Fin N → EuclideanVec d} {y : ℝ → Fin M → EuclideanVec d}
    (hsol : IsGlobalSolution N M k h τ ψ ψStar φ φStar x y)
    (i j : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    minWeight ψ ψStar φ φStar (initNormBound k h τ x y) ≤ ψ (x t i, x t j) := by
  refine ((min_le_left _ _).trans (min_le_left _ _)).trans ?_
  exact kernelMinOnBall_le hψ
    (norm_x_le_initNormBound_of_nonneg hN hM hkN hhM hτ hψ hψS hφ hφS hsol i ht)
    (norm_x_le_initNormBound_of_nonneg hN hM hkN hhM hτ hψ hψS hφ hφS hsol j ht)

/-- Uniform positive lower bound for `ψ*` along trajectories (`\label{2.5}`): for all `t ≥ 0` and
`l, r`, `ψ*(y_l(t), y_r(t)) ≥ Γ`. -/
theorem psiStar_ge_minWeight (hN : 2 ≤ N) (hM : 2 ≤ M)
    (hkN : k < N) (hhM : h < M) {τ : ℝ} (hτ : 0 < τ)
    {ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ}
    (hψ : IsInfluenceKernel ψ) (hψS : IsInfluenceKernel ψStar)
    (hφ : IsInfluenceKernel φ) (hφS : IsInfluenceKernel φStar)
    {x : ℝ → Fin N → EuclideanVec d} {y : ℝ → Fin M → EuclideanVec d}
    (hsol : IsGlobalSolution N M k h τ ψ ψStar φ φStar x y)
    (l r : Fin M) {t : ℝ} (ht : 0 ≤ t) :
    minWeight ψ ψStar φ φStar (initNormBound k h τ x y) ≤ ψStar (y t l, y t r) := by
  refine ((min_le_left _ _).trans (min_le_right _ _)).trans ?_
  exact kernelMinOnBall_le hψS
    (norm_y_le_initNormBound_of_nonneg hN hM hkN hhM hτ hψ hψS hφ hφS hsol l ht)
    (norm_y_le_initNormBound_of_nonneg hN hM hkN hhM hτ hψ hψS hφ hφS hsol r ht)

/-- Uniform positive lower bound for `φ` along trajectories (`\label{2.5}`): for all `t ≥ 0`, `i`
and leader `j < h`, `φ(x_i(t), y_j(t - τ)) ≥ Γ`. -/
theorem phi_ge_minWeight (hN : 2 ≤ N) (hM : 2 ≤ M)
    (hkN : k < N) (hhM : h < M) {τ : ℝ} (hτ : 0 < τ)
    {ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ}
    (hψ : IsInfluenceKernel ψ) (hψS : IsInfluenceKernel ψStar)
    (hφ : IsInfluenceKernel φ) (hφS : IsInfluenceKernel φStar)
    {x : ℝ → Fin N → EuclideanVec d} {y : ℝ → Fin M → EuclideanVec d}
    (hsol : IsGlobalSolution N M k h τ ψ ψStar φ φStar x y)
    (i : Fin N) {j : Fin M} (hj : (j : ℕ) < h) {t : ℝ} (ht : 0 ≤ t) :
    minWeight ψ ψStar φ φStar (initNormBound k h τ x y) ≤ φ (x t i, y (t - τ) j) := by
  refine ((min_le_right _ _).trans (min_le_left _ _)).trans ?_
  exact kernelMinOnBall_le hφ
    (norm_x_le_initNormBound_of_nonneg hN hM hkN hhM hτ hψ hψS hφ hφS hsol i ht)
    ((norm_y_le_initNormBound hN hM hkN hhM hτ hψ hψS hφ hφS hsol).1 j hj (t - τ) (by linarith))

/-- Uniform positive lower bound for `φ*` along trajectories (`\label{2.5}`): for all `t ≥ 0`, `l`
and leader `r < k`, `φ*(y_l(t), x_r(t - τ)) ≥ Γ`. -/
theorem phiStar_ge_minWeight (hN : 2 ≤ N) (hM : 2 ≤ M)
    (hkN : k < N) (hhM : h < M) {τ : ℝ} (hτ : 0 < τ)
    {ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ}
    (hψ : IsInfluenceKernel ψ) (hψS : IsInfluenceKernel ψStar)
    (hφ : IsInfluenceKernel φ) (hφS : IsInfluenceKernel φStar)
    {x : ℝ → Fin N → EuclideanVec d} {y : ℝ → Fin M → EuclideanVec d}
    (hsol : IsGlobalSolution N M k h τ ψ ψStar φ φStar x y)
    (l : Fin M) {r : Fin N} (hr : (r : ℕ) < k) {t : ℝ} (ht : 0 ≤ t) :
    minWeight ψ ψStar φ φStar (initNormBound k h τ x y) ≤ φStar (y t l, x (t - τ) r) := by
  refine ((min_le_right _ _).trans (min_le_right _ _)).trans ?_
  exact kernelMinOnBall_le hφS
    (norm_y_le_initNormBound_of_nonneg hN hM hkN hhM hτ hψ hψS hφ hφS hsol l ht)
    ((norm_x_le_initNormBound hN hM hkN hhM hτ hψ hψS hφ hφS hsol).1 r hr (t - τ) (by linarith))

end NormAndKernelBounds

end Papers.arxiv_2404_07007
