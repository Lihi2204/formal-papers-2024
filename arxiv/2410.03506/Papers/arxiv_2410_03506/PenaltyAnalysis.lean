module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa S. Abbas, Zahra Mobini, Hien Quoc
   Ngo, Michail Matthaiou, "Unicast-Multicast Cell-Free Massive MIMO: Gradient-Based Resource
   Allocation", arXiv:2410.03506 (v1), https://arxiv.org/abs/2410.03506v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03506.ProblemFormulation

/-!
# Penalty Analysis and Objective Continuity for Unicast-Multicast CF-mMIMO

This module formalizes the continuous quadratic characterization of binary associations
(Equations (17)–(19)), the quadratic variable substitution $a_{n,u} = z_{n,u}^2$ and
$\bar{a}_{n,m} = \bar{z}_{n,m}^2$ (Equations (20)–(21)), non-negativity and exact zero
characterizations of all six penalty functions (Equations (22)–(25)), the exact equivalence
between the penalized APG objective $g(\boldsymbol{\vartheta})$ (Equation (26)) and
$-\mathrm{weightedSumSETheta}$ at feasible points, and continuity of `apgObjEuclidean` on
`APGPoint N U M`.

## Main declarations

- `Papers.arxiv_2410_03506.mem_binary_iff_Icc_and_sub_sq_nonpos`,
  `Papers.arxiv_2410_03506.binaryPenaltyUnicast_nonneg`,
  `Papers.arxiv_2410_03506.binaryPenaltyUnicast_le_zero_iff`,
  `Papers.arxiv_2410_03506.binaryPenaltyMulticast_nonneg`,
  `Papers.arxiv_2410_03506.binaryPenaltyMulticast_le_zero_iff`,
  `Papers.arxiv_2410_03506.zero_unicast_iff_sq_le_assoc`,
  `Papers.arxiv_2410_03506.zero_multicast_iff_sq_le_assoc`:
  continuous characterization of binary association variables and power-association coupling.
- `Papers.arxiv_2410_03506.penaltyC1Unicast_le_zero_iff`,
  `Papers.arxiv_2410_03506.penaltyC1Multicast_le_zero_iff`,
  `Papers.arxiv_2410_03506.penaltyC2Unicast_le_zero_iff`,
  `Papers.arxiv_2410_03506.penaltyC2Multicast_le_zero_iff`,
  `Papers.arxiv_2410_03506.penaltyC3Unicast_le_zero_iff`,
  `Papers.arxiv_2410_03506.penaltyC3Multicast_le_zero_iff`,
  `Papers.arxiv_2410_03506.apgObjective_ge_neg_weightedSumSETheta`,
  `Papers.arxiv_2410_03506.apgObjective_eq_neg_weightedSumSETheta_iff_penalties_zero`,
  `Papers.arxiv_2410_03506.apgObjective_eq_neg_weightedSumSETheta_iff_isFeasibleTheta`,
- `Papers.arxiv_2410_03506.apgObjective_eq_neg_weightedSumSETheta_iff_isFeasibleTheta_of_one_le_L`
  (exact zero characterizations of all six penalty functions and the penalized APG objective $g$).
- `Papers.arxiv_2410_03506.continuous_apgObjEuclidean`:
  continuity of `apgObjEuclidean` under non-negative power and large-scale fading parameters.

## Source correspondence

- `Globecom.tex`, lines 501–587 (`arXiv:2410.03506v1`), Subsection III-A, Equations (17)–(26)
  (`\label{eq:conua}`, and `\label{eq:fv}`).
-/

public section

namespace Papers.arxiv_2410_03506

open scoped BigOperators

variable {N U M : Type*} {K : M → Type*}

/-! ### Continuous Characterization of Binary Associations (Equations (17)–(19)) -/

private lemma sub_sq_nonneg_of_mem_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ x - x ^ 2 := by
  have h : x - x ^ 2 = x * (1 - x) := by ring
  rw [h]; exact mul_nonneg hx0 (sub_nonneg.mpr hx1)

private lemma sub_sq_eq_zero_iff {x : ℝ} : x - x ^ 2 = 0 ↔ (x = 0 ∨ x = 1) := by
  have h : x - x ^ 2 = x * (1 - x) := by ring
  rw [h, mul_eq_zero, sub_eq_zero]; exact or_congr Iff.rfl eq_comm

/-- Continuous quadratic characterization of a binary variable:
$x \in \{0, 1\} \leftrightarrow (0 \le x \land x \le 1 \land x - x^2 \le 0)$. -/
theorem mem_binary_iff_Icc_and_sub_sq_nonpos (x : ℝ) :
    (x = 0 ∨ x = 1) ↔ (0 ≤ x ∧ x ≤ 1 ∧ x - x ^ 2 ≤ 0) :=
  ⟨by rintro (rfl | rfl) <;> norm_num,
   fun ⟨hx0, hx1, hx_le⟩ ↦
     sub_sq_eq_zero_iff.mp (le_antisymm hx_le (sub_sq_nonneg_of_mem_Icc hx0 hx1))⟩

/-- Non-negativity of the unicast binary association sum $S_u(\mathbf{a})$ when
$a_{n,u} \in [0, 1]$. -/
theorem binaryPenaltyUnicast_nonneg [Fintype N] [Fintype U] (a : N → U → ℝ)
    (ha : ∀ n u, 0 ≤ a n u ∧ a n u ≤ 1) : 0 ≤ binaryPenaltyUnicast a := by
  rw [binaryPenaltyUnicast_def]
  exact Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun n _ ↦
    sub_sq_nonneg_of_mem_Icc (ha n u).1 (ha n u).2

/-- Exact zero characterization of the unicast binary association sum $S_u(\mathbf{a})$ on
$[0, 1]^{N \times U}$. -/
theorem binaryPenaltyUnicast_le_zero_iff [Fintype N] [Fintype U] (a : N → U → ℝ)
    (ha : ∀ n u, 0 ≤ a n u ∧ a n u ≤ 1) :
    binaryPenaltyUnicast a ≤ 0 ↔ ∀ n u, a n u = 0 ∨ a n u = 1 := by
  have h_nn : ∀ u n, 0 ≤ a n u - (a n u) ^ 2 :=
    fun u n ↦ sub_sq_nonneg_of_mem_Icc (ha n u).1 (ha n u).2
  constructor
  · intro h_le n u
    have h_eq : binaryPenaltyUnicast a = 0 :=
      le_antisymm h_le (binaryPenaltyUnicast_nonneg a ha)
    rw [binaryPenaltyUnicast_def,
        Finset.sum_eq_zero_iff_of_nonneg (fun u' _ ↦ Finset.sum_nonneg fun n' _ ↦ h_nn u' n')]
      at h_eq
    have hu := h_eq u (Finset.mem_univ u)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun n' _ ↦ h_nn u n')] at hu
    exact sub_sq_eq_zero_iff.mp (hu n (Finset.mem_univ n))
  · intro h_bin
    have h_eq : binaryPenaltyUnicast a = 0 := by
      rw [binaryPenaltyUnicast_def]
      exact Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun n _ ↦
        sub_sq_eq_zero_iff.mpr (h_bin n u)
    linarith

/-- Non-negativity of the multicast binary association sum $\bar{S}_m(\mathbf{a})$ when
$\bar{a}_{n,m} \in [0, 1]$. -/
theorem binaryPenaltyMulticast_nonneg [Fintype N] [Fintype M] (a_mc : N → M → ℝ)
    (ha : ∀ n m, 0 ≤ a_mc n m ∧ a_mc n m ≤ 1) : 0 ≤ binaryPenaltyMulticast a_mc := by
  rw [binaryPenaltyMulticast_def]
  exact Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun n _ ↦
    sub_sq_nonneg_of_mem_Icc (ha n m).1 (ha n m).2

/-- Exact zero characterization of the multicast binary association sum $\bar{S}_m(\mathbf{a})$ on
$[0, 1]^{N \times M}$. -/
theorem binaryPenaltyMulticast_le_zero_iff [Fintype N] [Fintype M] (a_mc : N → M → ℝ)
    (ha : ∀ n m, 0 ≤ a_mc n m ∧ a_mc n m ≤ 1) :
    binaryPenaltyMulticast a_mc ≤ 0 ↔ ∀ n m, a_mc n m = 0 ∨ a_mc n m = 1 := by
  have h_nn : ∀ m n, 0 ≤ a_mc n m - (a_mc n m) ^ 2 :=
    fun m n ↦ sub_sq_nonneg_of_mem_Icc (ha n m).1 (ha n m).2
  constructor
  · intro h_le n m
    have h_eq : binaryPenaltyMulticast a_mc = 0 :=
      le_antisymm h_le (binaryPenaltyMulticast_nonneg a_mc ha)
    rw [binaryPenaltyMulticast_def,
        Finset.sum_eq_zero_iff_of_nonneg (fun m' _ ↦ Finset.sum_nonneg fun n' _ ↦ h_nn m' n')]
      at h_eq
    have hm := h_eq m (Finset.mem_univ m)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun n' _ ↦ h_nn m n')] at hm
    exact sub_sq_eq_zero_iff.mp (hm n (Finset.mem_univ n))
  · intro h_bin
    have h_eq : binaryPenaltyMulticast a_mc = 0 := by
      rw [binaryPenaltyMulticast_def]
      exact Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun n _ ↦
        sub_sq_eq_zero_iff.mpr (h_bin n m)
    linarith

private lemma mul_sq_theta_le_one_of_power_bound [Fintype U] [Fintype M] {L : ℝ}
    {θ : N → U → ℝ} {θ_mc : N → M → ℝ} {n : N} (u : U) (hL : 0 ≤ L)
    (h_pow : L * (∑ u' : U, (θ n u') ^ 2) + L * (∑ m' : M, (θ_mc n m') ^ 2) ≤ 1) :
    L * (θ n u) ^ 2 ≤ 1 := by
  have h_single := Finset.single_le_sum (fun u' _ ↦ sq_nonneg (θ n u')) (Finset.mem_univ u)
  have h_mc_nn : 0 ≤ L * (∑ m' : M, (θ_mc n m') ^ 2) :=
    mul_nonneg hL (Finset.sum_nonneg fun m' _ ↦ sq_nonneg (θ_mc n m'))
  have h_mul := mul_le_mul_of_nonneg_left h_single hL
  linarith

private lemma mul_sq_theta_mc_le_one_of_power_bound [Fintype U] [Fintype M] {L : ℝ}
    {θ : N → U → ℝ} {θ_mc : N → M → ℝ} {n : N} (m : M) (hL : 0 ≤ L)
    (h_pow : L * (∑ u' : U, (θ n u') ^ 2) + L * (∑ m' : M, (θ_mc n m') ^ 2) ≤ 1) :
    L * (θ_mc n m) ^ 2 ≤ 1 := by
  have h_single := Finset.single_le_sum (fun m' _ ↦ sq_nonneg (θ_mc n m')) (Finset.mem_univ m)
  have h_u_nn : 0 ≤ L * (∑ u' : U, (θ n u') ^ 2) :=
    mul_nonneg hL (Finset.sum_nonneg fun u' _ ↦ sq_nonneg (θ n u'))
  have h_mul := mul_le_mul_of_nonneg_left h_single hL
  linarith

/-- Equivalence between zero unicast power on unassociated APs ($a_{n,u} = 0 \to \theta_{n,u} = 0$)
and the inequality $\theta_{n,u}^2 \le a_{n,u}$ for binary $a_{n,u} \in \{0, 1\}$ and $L \ge 1$
under the per-AP power constraint. -/
theorem zero_unicast_iff_sq_le_assoc [Fintype U] [Fintype M] {L : ℝ}
    (a θ : N → U → ℝ) (θ_mc : N → M → ℝ) (n : N) (u : U)
    (hL : 1 ≤ L) (ha : a n u = 0 ∨ a n u = 1)
    (h_pow : L * (∑ u' : U, (θ n u') ^ 2) + L * (∑ m' : M, (θ_mc n m') ^ 2) ≤ 1) :
    (a n u = 0 → θ n u = 0) ↔ (θ n u) ^ 2 ≤ a n u := by
  constructor
  · intro h_zero
    rcases ha with ha0 | ha1
    · rw [ha0, h_zero ha0]; norm_num
    · rw [ha1]
      have h_Lsq := mul_sq_theta_le_one_of_power_bound u (by linarith) h_pow
      have h_le_Lsq := mul_le_mul_of_nonneg_right hL (sq_nonneg (θ n u))
      linarith
  · intro h_le ha0; rw [ha0] at h_le
    exact sq_eq_zero_iff.mp (le_antisymm h_le (sq_nonneg (θ n u)))

/-- Equivalence between zero multicast power on unassociated APs
($\bar{a}_{n,m} = 0 \to \bar{\theta}_{n,m} = 0$) and the inequality
$\bar{\theta}_{n,m}^2 \le \bar{a}_{n,m}$ for binary $\bar{a}_{n,m} \in \{0, 1\}$ and $L \ge 1$
under the per-AP power constraint. -/
theorem zero_multicast_iff_sq_le_assoc [Fintype U] [Fintype M] {L : ℝ}
    (a_mc : N → M → ℝ) (θ : N → U → ℝ) (θ_mc : N → M → ℝ) (n : N) (m : M)
    (hL : 1 ≤ L) (ha : a_mc n m = 0 ∨ a_mc n m = 1)
    (h_pow : L * (∑ u' : U, (θ n u') ^ 2) + L * (∑ m' : M, (θ_mc n m') ^ 2) ≤ 1) :
    (a_mc n m = 0 → θ_mc n m = 0) ↔ (θ_mc n m) ^ 2 ≤ a_mc n m := by
  constructor
  · intro h_zero
    rcases ha with ha0 | ha1
    · rw [ha0, h_zero ha0]; norm_num
    · rw [ha1]
      have h_Lsq := mul_sq_theta_mc_le_one_of_power_bound m (by linarith) h_pow
      have h_le_Lsq := mul_le_mul_of_nonneg_right hL (sq_nonneg (θ_mc n m))
      linarith
  · intro h_le ha0; rw [ha0] at h_le
    exact sq_eq_zero_iff.mp (le_antisymm h_le (sq_nonneg (θ_mc n m)))

/-! ### Quadratic Substitution and Penalty Characterizations (Equations (20)–(26)) -/

private lemma sq_max_zero_eq_zero_iff {x : ℝ} : (max 0 x) ^ 2 = 0 ↔ x ≤ 0 := by
  rw [sq_eq_zero_iff, max_eq_left_iff]

/-- Non-negativity of the unicast QoS quadratic penalty `penaltyC1Unicast`. -/
theorem penaltyC1Unicast_nonneg [Fintype N] [Fintype U] [Fintype M]
    (T τ p_dl L SE_QoS : ℝ) (β γ θ : N → U → ℝ) (θ_mc : N → M → ℝ) :
    0 ≤ penaltyC1Unicast T τ p_dl L SE_QoS β γ θ θ_mc := by
  rw [penaltyC1Unicast_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Exact zero characterization of the unicast QoS penalty `penaltyC1Unicast`. -/
theorem penaltyC1Unicast_le_zero_iff [Fintype N] [Fintype U] [Fintype M]
    (T τ p_dl L SE_QoS : ℝ) (β γ θ : N → U → ℝ) (θ_mc : N → M → ℝ) :
    penaltyC1Unicast T τ p_dl L SE_QoS β γ θ θ_mc ≤ 0 ↔
      ∀ u : U, unicastSETheta T τ p_dl L β γ θ θ_mc u ≥ SE_QoS := by
  constructor
  · intro h_le u
    have h_eq : penaltyC1Unicast T τ p_dl L SE_QoS β γ θ θ_mc = 0 :=
      le_antisymm h_le (penaltyC1Unicast_nonneg T τ p_dl L SE_QoS β γ θ θ_mc)
    rw [penaltyC1Unicast_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at h_eq
    linarith [sq_max_zero_eq_zero_iff.mp (h_eq u (Finset.mem_univ u))]
  · intro h_qos
    have h_eq : penaltyC1Unicast T τ p_dl L SE_QoS β γ θ θ_mc = 0 := by
      rw [penaltyC1Unicast_def]
      exact Finset.sum_eq_zero fun u _ ↦ sq_max_zero_eq_zero_iff.mpr (by linarith [h_qos u])
    linarith

/-- Non-negativity of the multicast QoS quadratic penalty `penaltyC1Multicast`. -/
theorem penaltyC1Multicast_nonneg [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    (T τ p_dl L SE_mc_QoS : ℝ) (lam_mc ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ)
    (θ : N → U → ℝ) (θ_mc : N → M → ℝ) :
    0 ≤ penaltyC1Multicast T τ p_dl L SE_mc_QoS lam_mc ξ ζ θ θ_mc := by
  rw [penaltyC1Multicast_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Exact zero characterization of the multicast QoS penalty `penaltyC1Multicast`. -/
theorem penaltyC1Multicast_le_zero_iff [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    (T τ p_dl L SE_mc_QoS : ℝ) (lam_mc ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ)
    (θ : N → U → ℝ) (θ_mc : N → M → ℝ) :
    penaltyC1Multicast T τ p_dl L SE_mc_QoS lam_mc ξ ζ θ θ_mc ≤ 0 ↔
      ∀ m : M, ∀ k : K m,
        multicastSETheta T τ p_dl L lam_mc ξ ζ θ θ_mc m k ≥ SE_mc_QoS := by
  constructor
  · intro h_le m k
    have h_eq : penaltyC1Multicast T τ p_dl L SE_mc_QoS lam_mc ξ ζ θ θ_mc = 0 :=
      le_antisymm h_le (penaltyC1Multicast_nonneg T τ p_dl L SE_mc_QoS lam_mc ξ ζ θ θ_mc)
    rw [penaltyC1Multicast_def,
        Finset.sum_eq_zero_iff_of_nonneg
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h_eq
    have hm := h_eq m (Finset.mem_univ m)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hm
    linarith [sq_max_zero_eq_zero_iff.mp (hm k (Finset.mem_univ k))]
  · intro h_qos
    have h_eq : penaltyC1Multicast T τ p_dl L SE_mc_QoS lam_mc ξ ζ θ θ_mc = 0 := by
      rw [penaltyC1Multicast_def]
      exact Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun k _ ↦
        sq_max_zero_eq_zero_iff.mpr (by linarith [h_qos m k])
    linarith

/-- Under the quadratic substitution $a_{n,u} = z_{n,u}^2$, `penaltyC2Unicast z` equals
`binaryPenaltyUnicast (fun n u ↦ (z n u) ^ 2)`. -/
lemma penaltyC2Unicast_eq_binaryPenaltyUnicast_sq [Fintype N] [Fintype U] (z : N → U → ℝ) :
    penaltyC2Unicast z = binaryPenaltyUnicast (fun n u ↦ (z n u) ^ 2) := by
  rw [penaltyC2Unicast_def, binaryPenaltyUnicast_def]
  exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring

/-- Under the quadratic substitution $\bar{a}_{n,m} = \bar{z}_{n,m}^2$,
`penaltyC2Multicast z_mc` equals `binaryPenaltyMulticast (fun n m ↦ (z_mc n m) ^ 2)`. -/
lemma penaltyC2Multicast_eq_binaryPenaltyMulticast_sq [Fintype N] [Fintype M] (z_mc : N → M → ℝ) :
    penaltyC2Multicast z_mc = binaryPenaltyMulticast (fun n m ↦ (z_mc n m) ^ 2) := by
  rw [penaltyC2Multicast_def, binaryPenaltyMulticast_def]
  exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring

private lemma sq_mem_Icc_of_mem_Icc {z : ℝ} (hz : 0 ≤ z ∧ z ≤ 1) : 0 ≤ z ^ 2 ∧ z ^ 2 ≤ 1 :=
  ⟨sq_nonneg z, by nlinarith [hz.1, hz.2]⟩

private lemma sq_binary_iff_of_mem_Icc {z : ℝ} (hz : 0 ≤ z ∧ z ≤ 1) :
    (z ^ 2 = 0 ∨ z ^ 2 = 1) ↔ (z = 0 ∨ z = 1) := by
  constructor
  · rintro (h0 | h1)
    · exact Or.inl (sq_eq_zero_iff.mp h0)
    · exact Or.inr (by nlinarith [hz.1, sq_nonneg (z - 1)])
  · rintro (rfl | rfl) <;> norm_num

/-- Non-negativity of the unicast binary relaxation penalty `penaltyC2Unicast` when
$z_{n,u} \in [0, 1]$. -/
theorem penaltyC2Unicast_nonneg [Fintype N] [Fintype U] (z : N → U → ℝ)
    (hz : ∀ n u, 0 ≤ z n u ∧ z n u ≤ 1) : 0 ≤ penaltyC2Unicast z := by
  rw [penaltyC2Unicast_eq_binaryPenaltyUnicast_sq]
  exact binaryPenaltyUnicast_nonneg _ (fun n u ↦ sq_mem_Icc_of_mem_Icc (hz n u))

/-- Exact zero characterization of the unicast binary relaxation penalty `penaltyC2Unicast` in
terms of $z_{n,u}^2 \in \{0, 1\}$. -/
theorem penaltyC2Unicast_le_zero_iff_sq [Fintype N] [Fintype U] (z : N → U → ℝ)
    (hz : ∀ n u, 0 ≤ z n u ∧ z n u ≤ 1) :
    penaltyC2Unicast z ≤ 0 ↔ ∀ n u, (z n u) ^ 2 = 0 ∨ (z n u) ^ 2 = 1 := by
  rw [penaltyC2Unicast_eq_binaryPenaltyUnicast_sq]
  exact binaryPenaltyUnicast_le_zero_iff _ (fun n u ↦ sq_mem_Icc_of_mem_Icc (hz n u))

/-- Exact zero characterization of the unicast binary relaxation penalty `penaltyC2Unicast` in
terms of $z_{n,u} \in \{0, 1\}$. -/
theorem penaltyC2Unicast_le_zero_iff [Fintype N] [Fintype U] (z : N → U → ℝ)
    (hz : ∀ n u, 0 ≤ z n u ∧ z n u ≤ 1) :
    penaltyC2Unicast z ≤ 0 ↔ ∀ n u, z n u = 0 ∨ z n u = 1 := by
  rw [penaltyC2Unicast_le_zero_iff_sq z hz]
  exact ⟨fun h n u ↦ (sq_binary_iff_of_mem_Icc (hz n u)).mp (h n u),
         fun h n u ↦ (sq_binary_iff_of_mem_Icc (hz n u)).mpr (h n u)⟩

/-- Non-negativity of the multicast binary relaxation penalty `penaltyC2Multicast` when
$\bar{z}_{n,m} \in [0, 1]$. -/
theorem penaltyC2Multicast_nonneg [Fintype N] [Fintype M] (z_mc : N → M → ℝ)
    (hz : ∀ n m, 0 ≤ z_mc n m ∧ z_mc n m ≤ 1) : 0 ≤ penaltyC2Multicast z_mc := by
  rw [penaltyC2Multicast_eq_binaryPenaltyMulticast_sq]
  exact binaryPenaltyMulticast_nonneg _ (fun n m ↦ sq_mem_Icc_of_mem_Icc (hz n m))

/-- Exact zero characterization of the multicast binary relaxation penalty `penaltyC2Multicast` in
terms of $\bar{z}_{n,m}^2 \in \{0, 1\}$. -/
theorem penaltyC2Multicast_le_zero_iff_sq [Fintype N] [Fintype M] (z_mc : N → M → ℝ)
    (hz : ∀ n m, 0 ≤ z_mc n m ∧ z_mc n m ≤ 1) :
    penaltyC2Multicast z_mc ≤ 0 ↔ ∀ n m, (z_mc n m) ^ 2 = 0 ∨ (z_mc n m) ^ 2 = 1 := by
  rw [penaltyC2Multicast_eq_binaryPenaltyMulticast_sq]
  exact binaryPenaltyMulticast_le_zero_iff _ (fun n m ↦ sq_mem_Icc_of_mem_Icc (hz n m))

/-- Exact zero characterization of the multicast binary relaxation penalty `penaltyC2Multicast` in
terms of $\bar{z}_{n,m} \in \{0, 1\}$. -/
theorem penaltyC2Multicast_le_zero_iff [Fintype N] [Fintype M] (z_mc : N → M → ℝ)
    (hz : ∀ n m, 0 ≤ z_mc n m ∧ z_mc n m ≤ 1) :
    penaltyC2Multicast z_mc ≤ 0 ↔ ∀ n m, z_mc n m = 0 ∨ z_mc n m = 1 := by
  rw [penaltyC2Multicast_le_zero_iff_sq z_mc hz]
  exact ⟨fun h n m ↦ (sq_binary_iff_of_mem_Icc (hz n m)).mp (h n m),
         fun h n m ↦ (sq_binary_iff_of_mem_Icc (hz n m)).mpr (h n m)⟩

/-- Non-negativity of the unicast association and power coupling penalty `penaltyC3Unicast`. -/
theorem penaltyC3Unicast_nonneg [Fintype N] [Fintype U] (θ z : N → U → ℝ) :
    0 ≤ penaltyC3Unicast θ z := by
  rw [penaltyC3Unicast_def]
  exact Finset.sum_nonneg fun _ _ ↦
    add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Exact zero characterization of the unicast association and power coupling penalty
`penaltyC3Unicast`. -/
theorem penaltyC3Unicast_le_zero_iff [Fintype N] [Fintype U] (θ z : N → U → ℝ) :
    penaltyC3Unicast θ z ≤ 0 ↔
      (∀ u : U, 1 ≤ ∑ n : N, (z n u) ^ 2) ∧ (∀ n : N, ∀ u : U, (θ n u) ^ 2 ≤ (z n u) ^ 2) := by
  constructor
  · intro h_le
    have h_eq : penaltyC3Unicast θ z = 0 := le_antisymm h_le (penaltyC3Unicast_nonneg θ z)
    rw [penaltyC3Unicast_def,
        Finset.sum_eq_zero_iff_of_nonneg
          (fun _ _ ↦ add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))] at h_eq
    refine ⟨fun u ↦ ?_, fun n u ↦ ?_⟩
    · have hu := h_eq u (Finset.mem_univ u)
      have h_sum_nn : 0 ≤ ∑ n : N, (max 0 ((θ n u) ^ 2 - (z n u) ^ 2)) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have h_first : (max 0 (1 - ∑ n : N, (z n u) ^ 2)) ^ 2 = 0 :=
        le_antisymm (by linarith [sq_nonneg (max 0 (1 - ∑ n : N, (z n u) ^ 2))]) (sq_nonneg _)
      linarith [sq_max_zero_eq_zero_iff.mp h_first]
    · have hu := h_eq u (Finset.mem_univ u)
      have h_second : ∑ n' : N, (max 0 ((θ n' u) ^ 2 - (z n' u) ^ 2)) ^ 2 = 0 :=
        le_antisymm (by linarith [sq_nonneg (max 0 (1 - ∑ n' : N, (z n' u) ^ 2))])
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at h_second
      linarith [sq_max_zero_eq_zero_iff.mp (h_second n (Finset.mem_univ n))]
  · rintro ⟨h_c4, h_tha⟩
    have h_eq : penaltyC3Unicast θ z = 0 := by
      rw [penaltyC3Unicast_def]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      have h1 := sq_max_zero_eq_zero_iff.mpr (by linarith [h_c4 u] : 1 - ∑ n : N, (z n u) ^ 2 ≤ 0)
      have h2 : (∑ n : N, (max 0 ((θ n u) ^ 2 - (z n u) ^ 2)) ^ 2) = 0 :=
        Finset.sum_eq_zero fun n _ ↦ sq_max_zero_eq_zero_iff.mpr (by linarith [h_tha n u])
      linarith
    linarith

/-- Non-negativity of the multicast association and power coupling penalty `penaltyC3Multicast`. -/
theorem penaltyC3Multicast_nonneg [Fintype N] [Fintype M] (θ_mc z_mc : N → M → ℝ) :
    0 ≤ penaltyC3Multicast θ_mc z_mc := by
  rw [penaltyC3Multicast_def]
  exact Finset.sum_nonneg fun _ _ ↦
    add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Exact zero characterization of the multicast association and power coupling penalty
`penaltyC3Multicast`. -/
theorem penaltyC3Multicast_le_zero_iff [Fintype N] [Fintype M] (θ_mc z_mc : N → M → ℝ) :
    penaltyC3Multicast θ_mc z_mc ≤ 0 ↔
      (∀ m : M, 1 ≤ ∑ n : N, (z_mc n m) ^ 2) ∧
      (∀ n : N, ∀ m : M, (θ_mc n m) ^ 2 ≤ (z_mc n m) ^ 2) := by
  constructor
  · intro h_le
    have h_eq : penaltyC3Multicast θ_mc z_mc = 0 :=
      le_antisymm h_le (penaltyC3Multicast_nonneg θ_mc z_mc)
    rw [penaltyC3Multicast_def,
        Finset.sum_eq_zero_iff_of_nonneg
          (fun _ _ ↦ add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))] at h_eq
    refine ⟨fun m ↦ ?_, fun n m ↦ ?_⟩
    · have hm := h_eq m (Finset.mem_univ m)
      have h_sum_nn : 0 ≤ ∑ n : N, (max 0 ((θ_mc n m) ^ 2 - (z_mc n m) ^ 2)) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have h_first : (max 0 (1 - ∑ n : N, (z_mc n m) ^ 2)) ^ 2 = 0 :=
        le_antisymm (by linarith [sq_nonneg (max 0 (1 - ∑ n : N, (z_mc n m) ^ 2))]) (sq_nonneg _)
      linarith [sq_max_zero_eq_zero_iff.mp h_first]
    · have hm := h_eq m (Finset.mem_univ m)
      have h_second : ∑ n' : N, (max 0 ((θ_mc n' m) ^ 2 - (z_mc n' m) ^ 2)) ^ 2 = 0 :=
        le_antisymm (by linarith [sq_nonneg (max 0 (1 - ∑ n' : N, (z_mc n' m) ^ 2))])
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at h_second
      linarith [sq_max_zero_eq_zero_iff.mp (h_second n (Finset.mem_univ n))]
  · rintro ⟨h_c4, h_tha⟩
    have h_eq : penaltyC3Multicast θ_mc z_mc = 0 := by
      rw [penaltyC3Multicast_def]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      have h1 :=
        sq_max_zero_eq_zero_iff.mpr (by linarith [h_c4 m] : 1 - ∑ n : N, (z_mc n m) ^ 2 ≤ 0)
      have h2 : (∑ n : N, (max 0 ((θ_mc n m) ^ 2 - (z_mc n m) ^ 2)) ^ 2) = 0 :=
        Finset.sum_eq_zero fun n _ ↦ sq_max_zero_eq_zero_iff.mpr (by linarith [h_tha n m])
      linarith
    linarith

/-- Decomposition of the penalized APG objective `apgObjective` into the negated weighted sum
spectral efficiency plus $X (C_u(\boldsymbol{\vartheta}) + \bar{C}_m(\boldsymbol{\vartheta}))$. -/
lemma apgObjective_eq_neg_weightedSumSETheta_add_combinedPenalties
    [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ : ℝ)
    (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ) (γ : N → U → ℝ)
    (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ) (θ : N → U → ℝ) (θ_mc : N → M → ℝ)
    (z : N → U → ℝ) (z_mc : N → M → ℝ) :
    apgObjective w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ θ θ_mc z z_mc =
      -weightedSumSETheta w₁ w₂ T τ p_dl L β lam_mc γ ξ ζ θ θ_mc +
        X * (combinedPenaltyUnicast T τ p_dl L SE_QoS μ₁ μ₂ μ₃ β γ θ θ_mc z +
             combinedPenaltyMulticast T τ p_dl L SE_mc_QoS μ₁ μ₂ μ₃ lam_mc ξ ζ θ θ_mc z_mc) := by
  rw [apgObjective_def, combinedPenaltyUnicast_def, combinedPenaltyMulticast_def]; ring

/-- Lower bound on the penalized APG objective `apgObjective` over $\widehat{\mathcal{C}}$ for
non-negative penalty weights $X, \mu_1, \mu_2, \mu_3 \ge 0$. -/
theorem apgObjective_ge_neg_weightedSumSETheta
    [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃ : ℝ)
    (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ) (γ : N → U → ℝ)
    (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ) (θ : N → U → ℝ) (θ_mc : N → M → ℝ)
    (z : N → U → ℝ) (z_mc : N → M → ℝ) (h_feas : InConvexFeasibleSet L K_max θ θ_mc z z_mc)
    (hX : 0 ≤ X) (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (hμ₃ : 0 ≤ μ₃) :
    -weightedSumSETheta w₁ w₂ T τ p_dl L β lam_mc γ ξ ζ θ θ_mc ≤
      apgObjective w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ θ θ_mc z z_mc := by
  rw [apgObjective_def]
  have h1u := penaltyC1Unicast_nonneg T τ p_dl L SE_QoS β γ θ θ_mc
  have h1m := penaltyC1Multicast_nonneg T τ p_dl L SE_mc_QoS lam_mc ξ ζ θ θ_mc
  have h2u := penaltyC2Unicast_nonneg z h_feas.z_bounds
  have h2m := penaltyC2Multicast_nonneg z_mc h_feas.z_mc_bounds
  have h3u := penaltyC3Unicast_nonneg θ z
  have h3m := penaltyC3Multicast_nonneg θ_mc z_mc
  have h_pen_nn : 0 ≤ X * (μ₁ * (penaltyC1Unicast T τ p_dl L SE_QoS β γ θ θ_mc +
      penaltyC1Multicast T τ p_dl L SE_mc_QoS lam_mc ξ ζ θ θ_mc) +
      μ₂ * (penaltyC2Unicast z + penaltyC2Multicast z_mc) +
      μ₃ * (penaltyC3Unicast θ z + penaltyC3Multicast θ_mc z_mc)) := by positivity
  linarith

/-- For a point in $\widehat{\mathcal{C}}$ and strictly positive weights
$X, \mu_1, \mu_2, \mu_3 > 0$, the penalized APG objective equals $-\mathrm{weightedSumSETheta}$ if
and only if all six penalty terms vanish. -/
theorem apgObjective_eq_neg_weightedSumSETheta_iff_penalties_zero
    [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃ : ℝ)
    (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ) (γ : N → U → ℝ)
    (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ) (θ : N → U → ℝ) (θ_mc : N → M → ℝ)
    (z : N → U → ℝ) (z_mc : N → M → ℝ) (h_feas : InConvexFeasibleSet L K_max θ θ_mc z z_mc)
    (hX : 0 < X) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hμ₃ : 0 < μ₃) :
    apgObjective w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ θ θ_mc z z_mc =
        -weightedSumSETheta w₁ w₂ T τ p_dl L β lam_mc γ ξ ζ θ θ_mc ↔
      penaltyC1Unicast T τ p_dl L SE_QoS β γ θ θ_mc = 0 ∧
      penaltyC1Multicast T τ p_dl L SE_mc_QoS lam_mc ξ ζ θ θ_mc = 0 ∧
      penaltyC2Unicast z = 0 ∧ penaltyC2Multicast z_mc = 0 ∧
      penaltyC3Unicast θ z = 0 ∧ penaltyC3Multicast θ_mc z_mc = 0 := by
  have h1u := penaltyC1Unicast_nonneg T τ p_dl L SE_QoS β γ θ θ_mc
  have h1m := penaltyC1Multicast_nonneg T τ p_dl L SE_mc_QoS lam_mc ξ ζ θ θ_mc
  have h2u := penaltyC2Unicast_nonneg z h_feas.z_bounds
  have h2m := penaltyC2Multicast_nonneg z_mc h_feas.z_mc_bounds
  have h3u := penaltyC3Unicast_nonneg θ z
  have h3m := penaltyC3Multicast_nonneg θ_mc z_mc
  rw [apgObjective_def]
  constructor
  · intro h_eq
    have h_prod : X * (μ₁ * (penaltyC1Unicast T τ p_dl L SE_QoS β γ θ θ_mc +
        penaltyC1Multicast T τ p_dl L SE_mc_QoS lam_mc ξ ζ θ θ_mc) +
        μ₂ * (penaltyC2Unicast z + penaltyC2Multicast z_mc) +
        μ₃ * (penaltyC3Unicast θ z + penaltyC3Multicast θ_mc z_mc)) = 0 := by linarith
    have h_sum := (mul_eq_zero.mp h_prod).resolve_left (ne_of_gt hX)
    have h_t1_nn : 0 ≤ μ₁ * (penaltyC1Unicast T τ p_dl L SE_QoS β γ θ θ_mc +
        penaltyC1Multicast T τ p_dl L SE_mc_QoS lam_mc ξ ζ θ θ_mc) := by positivity
    have h_t2_nn : 0 ≤ μ₂ * (penaltyC2Unicast z + penaltyC2Multicast z_mc) := by positivity
    have h_t3_nn : 0 ≤ μ₃ * (penaltyC3Unicast θ z + penaltyC3Multicast θ_mc z_mc) := by positivity
    have h_c1 := (mul_eq_zero.mp (by linarith :
      μ₁ * (penaltyC1Unicast T τ p_dl L SE_QoS β γ θ θ_mc +
            penaltyC1Multicast T τ p_dl L SE_mc_QoS lam_mc ξ ζ θ θ_mc) = 0)).resolve_left
      (ne_of_gt hμ₁)
    have h_c2 := (mul_eq_zero.mp (by linarith :
      μ₂ * (penaltyC2Unicast z + penaltyC2Multicast z_mc) = 0)).resolve_left (ne_of_gt hμ₂)
    have h_c3 := (mul_eq_zero.mp (by linarith :
      μ₃ * (penaltyC3Unicast θ z + penaltyC3Multicast θ_mc z_mc) = 0)).resolve_left (ne_of_gt hμ₃)
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hc1u, hc1m, hc2u, hc2m, hc3u, hc3m⟩
    rw [hc1u, hc1m, hc2u, hc2m, hc3u, hc3m]; ring

/-- Main penalty reformulation equivalence: for
$(\boldsymbol{\theta}, \mathbf{z}) \in \widehat{\mathcal{C}}$ and positive weights
$X, \mu_1, \mu_2, \mu_3 > 0$, the penalized objective `apgObjective` coincides with
$-\mathrm{weightedSumSETheta}$ if and only if
$(z_{n,u}^2, \bar{z}_{n,m}^2, \theta_{n,u}, \bar{\theta}_{n,m})$ satisfies `IsFeasibleTheta`
together with the quadratic power-association coupling $\theta_{n,u}^2 \le z_{n,u}^2$ and
$\bar{\theta}_{n,m}^2 \le \bar{z}_{n,m}^2$. -/
theorem apgObjective_eq_neg_weightedSumSETheta_iff_isFeasibleTheta
    [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃ : ℝ)
    (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ) (γ : N → U → ℝ)
    (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ) (θ : N → U → ℝ) (θ_mc : N → M → ℝ)
    (z : N → U → ℝ) (z_mc : N → M → ℝ) (h_feas : InConvexFeasibleSet L K_max θ θ_mc z z_mc)
    (hX : 0 < X) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hμ₃ : 0 < μ₃) :
    apgObjective w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ θ θ_mc z z_mc =
        -weightedSumSETheta w₁ w₂ T τ p_dl L β lam_mc γ ξ ζ θ θ_mc ↔
      IsFeasibleTheta T τ p_dl L SE_QoS SE_mc_QoS K_max β lam_mc γ ξ ζ
        (fun n u ↦ (z n u) ^ 2) (fun n m ↦ (z_mc n m) ^ 2) θ θ_mc ∧
      (∀ n u, (θ n u) ^ 2 ≤ (z n u) ^ 2) ∧ (∀ n m, (θ_mc n m) ^ 2 ≤ (z_mc n m) ^ 2) := by
  rw [apgObjective_eq_neg_weightedSumSETheta_iff_penalties_zero
        w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃
        β lam_mc γ ξ ζ θ θ_mc z z_mc h_feas hX hμ₁ hμ₂ hμ₃]
  have h1u_nn := penaltyC1Unicast_nonneg T τ p_dl L SE_QoS β γ θ θ_mc
  have h1m_nn := penaltyC1Multicast_nonneg T τ p_dl L SE_mc_QoS lam_mc ξ ζ θ θ_mc
  have h2u_nn := penaltyC2Unicast_nonneg z h_feas.z_bounds
  have h2m_nn := penaltyC2Multicast_nonneg z_mc h_feas.z_mc_bounds
  have h3u_nn := penaltyC3Unicast_nonneg θ z
  have h3m_nn := penaltyC3Multicast_nonneg θ_mc z_mc
  constructor
  · rintro ⟨hc1u, hc1m, hc2u, hc2m, hc3u, hc3m⟩
    have h_qos_u :=
      (penaltyC1Unicast_le_zero_iff T τ p_dl L SE_QoS β γ θ θ_mc).mp (le_of_eq hc1u)
    have h_qos_m :=
      (penaltyC1Multicast_le_zero_iff T τ p_dl L SE_mc_QoS lam_mc ξ ζ θ θ_mc).mp (le_of_eq hc1m)
    have h_bin_u := (penaltyC2Unicast_le_zero_iff_sq z h_feas.z_bounds).mp (le_of_eq hc2u)
    have h_bin_m := (penaltyC2Multicast_le_zero_iff_sq z_mc h_feas.z_mc_bounds).mp (le_of_eq hc2m)
    have ⟨h_c4_u, h_tha_u⟩ := (penaltyC3Unicast_le_zero_iff θ z).mp (le_of_eq hc3u)
    have ⟨h_c4_m, h_tha_m⟩ := (penaltyC3Multicast_le_zero_iff θ_mc z_mc).mp (le_of_eq hc3m)
    refine ⟨⟨(isBinaryAssociation_iff _ _).mpr ⟨h_bin_u, h_bin_m⟩,
             fun n u hz0 ↦ ?_, fun n m hz0 ↦ ?_, h_qos_u, h_qos_m,
             h_feas.theta_nonneg, h_feas.theta_mc_nonneg, h_feas.theta_power,
             h_c4_u, h_c4_m, h_feas.z_capacity⟩, h_tha_u, h_tha_m⟩
    · have h_le := h_tha_u n u; rw [hz0] at h_le
      exact sq_eq_zero_iff.mp (le_antisymm h_le (sq_nonneg (θ n u)))
    · have h_le := h_tha_m n m; rw [hz0] at h_le
      exact sq_eq_zero_iff.mp (le_antisymm h_le (sq_nonneg (θ_mc n m)))
  · rintro ⟨h_theta, h_tha_u, h_tha_m⟩
    have h_bin' := (isBinaryAssociation_iff _ _).mp h_theta.binary
    exact ⟨le_antisymm
            ((penaltyC1Unicast_le_zero_iff T τ p_dl L SE_QoS β γ θ θ_mc).mpr h_theta.c1_unicast)
            h1u_nn,
           le_antisymm
            ((penaltyC1Multicast_le_zero_iff T τ p_dl L SE_mc_QoS lam_mc ξ ζ θ θ_mc).mpr
              h_theta.c1_multicast) h1m_nn,
           le_antisymm
            ((penaltyC2Unicast_le_zero_iff_sq z h_feas.z_bounds).mpr h_bin'.1) h2u_nn,
           le_antisymm
            ((penaltyC2Multicast_le_zero_iff_sq z_mc h_feas.z_mc_bounds).mpr h_bin'.2)
            h2m_nn,
           le_antisymm
            ((penaltyC3Unicast_le_zero_iff θ z).mpr ⟨h_theta.c4_unicast, h_tha_u⟩) h3u_nn,
           le_antisymm
            ((penaltyC3Multicast_le_zero_iff θ_mc z_mc).mpr ⟨h_theta.c4_multicast, h_tha_m⟩)
            h3m_nn⟩

/-- When $L \ge 1$, the quadratic power-association coupling $\theta_{n,u}^2 \le z_{n,u}^2$ and
$\bar{\theta}_{n,m}^2 \le \bar{z}_{n,m}^2$ is automatically implied by `IsFeasibleTheta`, so zero
penalty in `apgObjective` on $\widehat{\mathcal{C}}$ is equivalent directly to `IsFeasibleTheta`. -/
theorem apgObjective_eq_neg_weightedSumSETheta_iff_isFeasibleTheta_of_one_le_L
    [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃ : ℝ)
    (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ) (γ : N → U → ℝ)
    (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ) (θ : N → U → ℝ) (θ_mc : N → M → ℝ)
    (z : N → U → ℝ) (z_mc : N → M → ℝ) (h_feas : InConvexFeasibleSet L K_max θ θ_mc z z_mc)
    (hL : 1 ≤ L) (hX : 0 < X) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hμ₃ : 0 < μ₃) :
    apgObjective w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ θ θ_mc z z_mc =
        -weightedSumSETheta w₁ w₂ T τ p_dl L β lam_mc γ ξ ζ θ θ_mc ↔
      IsFeasibleTheta T τ p_dl L SE_QoS SE_mc_QoS K_max β lam_mc γ ξ ζ
        (fun n u ↦ (z n u) ^ 2) (fun n m ↦ (z_mc n m) ^ 2) θ θ_mc := by
  rw [apgObjective_eq_neg_weightedSumSETheta_iff_isFeasibleTheta
        w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃
        β lam_mc γ ξ ζ θ θ_mc z z_mc h_feas hX hμ₁ hμ₂ hμ₃]
  refine ⟨fun h ↦ h.1, fun h_theta ↦ ⟨h_theta, fun n u ↦ ?_, fun n m ↦ ?_⟩⟩
  · have h_bin' := (isBinaryAssociation_iff _ _).mp h_theta.binary
    exact (zero_unicast_iff_sq_le_assoc (fun n' u' ↦ (z n' u') ^ 2) θ θ_mc n u
      hL (h_bin'.1 n u) (h_theta.c3_power n)).mp (h_theta.zero_unicast n u)
  · have h_bin' := (isBinaryAssociation_iff _ _).mp h_theta.binary
    exact (zero_multicast_iff_sq_le_assoc (fun n' m' ↦ (z_mc n' m') ^ 2) θ θ_mc n m
      hL (h_bin'.2 n m) (h_theta.c3_power n)).mp (h_theta.zero_multicast n m)

/-! ### Continuity of the Penalized Objective `apgObjEuclidean` -/

private lemma unicastInterfDenom_pos [Fintype N] [Fintype U] [Fintype M]
    {p_dl L : ℝ} (hp : 0 ≤ p_dl) (hL : 0 ≤ L) (β : N → U → ℝ) (hβ : ∀ n u, 0 ≤ β n u)
    (θ : N → U → ℝ) (θ_mc : N → M → ℝ) (u : U) :
    0 < unicastInterfDenom p_dl L β θ θ_mc u := by
  rw [unicastInterfDenom_def]
  have h1 : 0 ≤ p_dl * L * ∑ u' : U, ∑ n : N, (θ n u') ^ 2 * β n u :=
    mul_nonneg (mul_nonneg hp hL) (Finset.sum_nonneg fun u' _ ↦ Finset.sum_nonneg fun n _ ↦
      mul_nonneg (sq_nonneg _) (hβ n u))
  have h2 : 0 ≤ p_dl * L * ∑ m : M, ∑ n : N, (θ_mc n m) ^ 2 * β n u :=
    mul_nonneg (mul_nonneg hp hL) (Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun n _ ↦
      mul_nonneg (sq_nonneg _) (hβ n u))
  linarith

private lemma unicastSINRTheta_nonneg [Fintype N] [Fintype U] [Fintype M]
    {p_dl L : ℝ} (hp : 0 ≤ p_dl) (hL : 0 ≤ L) (β γ : N → U → ℝ) (hβ : ∀ n u, 0 ≤ β n u)
    (θ : N → U → ℝ) (θ_mc : N → M → ℝ) (u : U) :
    0 ≤ unicastSINRTheta p_dl L β γ θ θ_mc u := by
  rw [unicastSINRTheta_def, unicastSignalNum_def]
  exact div_nonneg (sq_nonneg _) (le_of_lt (unicastInterfDenom_pos hp hL β hβ θ θ_mc u))

private lemma multicastInterfDenom_pos [Fintype N] [Fintype U] [Fintype M]
    {p_dl L : ℝ} (hp : 0 ≤ p_dl) (hL : 0 ≤ L) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (hlam : ∀ n m k, 0 ≤ lam_mc n m k) (θ : N → U → ℝ) (θ_mc : N → M → ℝ) (m : M) (k : K m) :
    0 < multicastInterfDenom p_dl L lam_mc θ θ_mc m k := by
  rw [multicastInterfDenom_def]
  have h1 : 0 ≤ p_dl * L * ∑ m' : M, ∑ n : N, (θ_mc n m') ^ 2 * lam_mc n m k :=
    mul_nonneg (mul_nonneg hp hL) (Finset.sum_nonneg fun m' _ ↦ Finset.sum_nonneg fun n _ ↦
      mul_nonneg (sq_nonneg _) (hlam n m k))
  have h2 : 0 ≤ p_dl * L * ∑ u : U, ∑ n : N, (θ n u) ^ 2 * lam_mc n m k :=
    mul_nonneg (mul_nonneg hp hL) (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun n _ ↦
      mul_nonneg (sq_nonneg _) (hlam n m k))
  linarith

private lemma multicastSINRTheta_nonneg [Fintype N] [Fintype U] [Fintype M]
    {p_dl L : ℝ} (hp : 0 ≤ p_dl) (hL : 0 ≤ L) (lam_mc ξ : ∀ _n : N, ∀ m : M, K m → ℝ)
    (ζ : N → M → ℝ) (hlam : ∀ n m k, 0 ≤ lam_mc n m k) (θ : N → U → ℝ) (θ_mc : N → M → ℝ)
    (m : M) (k : K m) :
    0 ≤ multicastSINRTheta p_dl L lam_mc ξ ζ θ θ_mc m k := by
  rw [multicastSINRTheta_def, multicastSignalNum_def]
  exact div_nonneg (sq_nonneg _)
    (le_of_lt (multicastInterfDenom_pos hp hL lam_mc hlam θ θ_mc m k))

private lemma continuous_unicastSETheta_euclidean [Fintype N] [Fintype U] [Fintype M]
    (T τ p_dl L : ℝ) (hp : 0 ≤ p_dl) (hL : 0 ≤ L)
    (β γ : N → U → ℝ) (hβ : ∀ n u, 0 ≤ β n u) (u : U) :
    Continuous (fun x : APGPoint N U M ↦
      unicastSETheta T τ p_dl L β γ (thetaPart x) (thetaMcPart x) u) := by
  simp_rw [unicastSETheta_def, spectralEfficiency_def]
  refine continuous_const.mul (Continuous.div_const (Continuous.log ?_ ?_) _)
  · refine continuous_const.add ?_
    simp_rw [unicastSINRTheta_def, unicastSignalNum_def, unicastInterfDenom_def]
    refine Continuous.div ?_ ?_ fun x ↦ ?_
    · fun_prop
    · fun_prop
    · rw [← unicastInterfDenom_def]
      exact ne_of_gt (unicastInterfDenom_pos hp hL β hβ (thetaPart x) (thetaMcPart x) u)
  · intro x
    have hnn := unicastSINRTheta_nonneg hp hL β γ hβ (thetaPart x) (thetaMcPart x) u
    linarith

private lemma continuous_multicastSETheta_euclidean [Fintype N] [Fintype U] [Fintype M]
    (T τ p_dl L : ℝ) (hp : 0 ≤ p_dl) (hL : 0 ≤ L)
    (lam_mc ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ)
    (hlam : ∀ n m k, 0 ≤ lam_mc n m k) (m : M) (k : K m) :
    Continuous (fun x : APGPoint N U M ↦
      multicastSETheta T τ p_dl L lam_mc ξ ζ (thetaPart x) (thetaMcPart x) m k) := by
  simp_rw [multicastSETheta_def, spectralEfficiency_def]
  refine continuous_const.mul (Continuous.div_const (Continuous.log ?_ ?_) _)
  · refine continuous_const.add ?_
    simp_rw [multicastSINRTheta_def, multicastSignalNum_def, multicastInterfDenom_def]
    refine Continuous.div ?_ ?_ fun x ↦ ?_
    · fun_prop
    · fun_prop
    · rw [← multicastInterfDenom_def]
      exact ne_of_gt (multicastInterfDenom_pos hp hL lam_mc hlam (thetaPart x) (thetaMcPart x) m k)
  · intro x
    have hnn := multicastSINRTheta_nonneg hp hL lam_mc ξ ζ hlam (thetaPart x) (thetaMcPart x) m k
    linarith

/-- Continuity of the penalized APG objective `apgObjEuclidean` on `APGPoint N U M` under
non-negative downlink power, antenna count, and large-scale fading coefficients. -/
theorem continuous_apgObjEuclidean [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ : ℝ)
    (hp : 0 ≤ p_dl) (hL : 0 ≤ L)
    (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (γ : N → U → ℝ) (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ)
    (hβ : ∀ n u, 0 ≤ β n u) (hlam : ∀ n m k, 0 ≤ lam_mc n m k) :
    Continuous (apgObjEuclidean (N := N) (U := U) (M := M) (K := K)
      w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ) := by
  have hu : ∀ u : U, Continuous (fun x : APGPoint N U M ↦
      unicastSETheta T τ p_dl L β γ (thetaPart x) (thetaMcPart x) u) :=
    fun u ↦ continuous_unicastSETheta_euclidean T τ p_dl L hp hL β γ hβ u
  have hm : ∀ m : M, ∀ k : K m, Continuous (fun x : APGPoint N U M ↦
      multicastSETheta T τ p_dl L lam_mc ξ ζ (thetaPart x) (thetaMcPart x) m k) :=
    fun m k ↦ continuous_multicastSETheta_euclidean T τ p_dl L hp hL lam_mc ξ ζ hlam m k
  have h_wse : Continuous (fun x : APGPoint N U M ↦
      weightedSumSETheta w₁ w₂ T τ p_dl L β lam_mc γ ξ ζ (thetaPart x) (thetaMcPart x)) := by
    simp_rw [weightedSumSETheta_def]
    exact (continuous_const.mul (continuous_finsetSum Finset.univ fun u _ ↦ hu u)).add
      (continuous_const.mul (continuous_finsetSum Finset.univ fun m _ ↦
        continuous_finsetSum Finset.univ fun k _ ↦ hm m k))
  have hc1u : Continuous (fun x : APGPoint N U M ↦
      penaltyC1Unicast T τ p_dl L SE_QoS β γ (thetaPart x) (thetaMcPart x)) := by
    simp_rw [penaltyC1Unicast_def]
    exact continuous_finsetSum Finset.univ fun u _ ↦
      (continuous_const.max (continuous_const.sub (hu u))).pow 2
  have hc1m : Continuous (fun x : APGPoint N U M ↦
      penaltyC1Multicast T τ p_dl L SE_mc_QoS lam_mc ξ ζ (thetaPart x) (thetaMcPart x)) := by
    simp_rw [penaltyC1Multicast_def]
    exact continuous_finsetSum Finset.univ fun m _ ↦ continuous_finsetSum Finset.univ fun k _ ↦
      (continuous_const.max (continuous_const.sub (hm m k))).pow 2
  have hc2u : Continuous (fun x : APGPoint N U M ↦ penaltyC2Unicast (zPart x)) := by
    simp_rw [penaltyC2Unicast_def]
    fun_prop
  have hc2m : Continuous (fun x : APGPoint N U M ↦ penaltyC2Multicast (zMcPart x)) := by
    simp_rw [penaltyC2Multicast_def]
    fun_prop
  have hc3u : Continuous (fun x : APGPoint N U M ↦ penaltyC3Unicast (thetaPart x) (zPart x)) := by
    simp_rw [penaltyC3Unicast_def]
    exact continuous_finsetSum Finset.univ fun u _ ↦
      ((continuous_const.max (continuous_const.sub (continuous_finsetSum Finset.univ fun n _ ↦
        (continuous_zPart n u).pow 2))).pow 2).add
      (continuous_finsetSum Finset.univ fun n _ ↦
        (continuous_const.max (((continuous_thetaPart n u).pow 2).sub
          ((continuous_zPart n u).pow 2))).pow 2)
  have hc3m : Continuous (fun x : APGPoint N U M ↦
      penaltyC3Multicast (thetaMcPart x) (zMcPart x)) := by
    simp_rw [penaltyC3Multicast_def]
    exact continuous_finsetSum Finset.univ fun m _ ↦
      ((continuous_const.max (continuous_const.sub (continuous_finsetSum Finset.univ fun n _ ↦
        (continuous_zMcPart n m).pow 2))).pow 2).add
      (continuous_finsetSum Finset.univ fun n _ ↦
        (continuous_const.max (((continuous_thetaMcPart n m).pow 2).sub
          ((continuous_zMcPart n m).pow 2))).pow 2)
  have h_all : Continuous (fun x : APGPoint N U M ↦
      apgObjEuclidean (N := N) (U := U) (M := M) (K := K)
        w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ x) := by
    simp_rw [apgObjEuclidean_def, apgObjective_def]
    exact h_wse.neg.add (continuous_const.mul
      (((continuous_const.mul (hc1u.add hc1m)).add (continuous_const.mul (hc2u.add hc2m))).add
        (continuous_const.mul (hc3u.add hc3m))))
  exact h_all

end Papers.arxiv_2410_03506

end
