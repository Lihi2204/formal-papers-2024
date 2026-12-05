module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaohua Yue, Liang Liu, Boya Di,
   "Directivity-Aware Degrees of Freedom Analysis for Extremely Large-Scale MIMO",
   arXiv:2412.14657 (v1), https://arxiv.org/abs/2412.14657. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14657.DirectivityRegimes
public import Papers.arxiv_2412_14657.WavenumberChannel

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Effective Degrees of Freedom (EDoF) Analysis and Truncated Capacity

This module formalizes the effective degrees of freedom (EDoF) analysis via wavenumber-domain
coupling coefficients, the evenness and majorization properties governing EDoF maximization, the
exact closed-form ceiling characterization of uniform-coupling EDoF, the truncated
wavenumber-domain channel capacity and its bridge to `instantaneousWavenumberCapacity`, and a
joint intended-domain non-vacuity witness connecting the spatial-domain model, wavenumber
coupling integrals, capacity equivalence, and EDoF bounds from Sections II–V of Shaohua Yue,
Liang Liu, and Boya Di, *Directivity-Aware Degrees of Freedom Analysis for Extremely Large-Scale
MIMO* (`arXiv:2412.14657v1`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2412_14657.totalCouplingPower`: total wavenumber-domain coupling power
  $\sum_{i=1}^{n} \sigma_i^2$.
* `Papers.arxiv_2412_14657.partialCouplingPower`: cumulative coupling power
  $\sum_{i=1}^{k} \sigma_i^2$ of the first $k$ wavenumber modes.
* `Papers.arxiv_2412_14657.meetsEDoFThreshold`: threshold condition
  $\left(\sum_{i=1}^{k} \sigma_i^2\right) / \left(\sum_{i=1}^{n} \sigma_i^2\right) \ge \gamma$.
* `Papers.arxiv_2412_14657.sideEDoF`: single-side effective degree of freedom
  $\eta_{e,R}, \eta_{e,T}$ defined as the minimal mode count meeting threshold $\gamma$.
* `Papers.arxiv_2412_14657.effectiveDoF`: system effective degree of freedom
  $\eta_e = \min\{\eta_{e,R}, \eta_{e,T}\}$.
* `Papers.arxiv_2412_14657.uniformCoupling`: uniform coupling distribution $\sigma_i^2 = c$.
* `Papers.arxiv_2412_14657.sideEDoF_uniformCoupling_eq_ceil`,
  `Papers.arxiv_2412_14657.effectiveDoF_uniformCoupling_eq_ceil`: exact closed-form ceiling
  formulas $\lceil \gamma n \rceil$ and $\min\{\lceil \gamma n_R \rceil, \lceil \gamma n_T \rceil\}$
  for uniform coupling distributions.
* `Papers.arxiv_2412_14657.sideEDoF_le_of_cumulative_dominance`: cumulative partial-sum
  dominance implies reverse ordering of single-side EDoF.
* `Papers.arxiv_2412_14657.chebyshev_partialCouplingPower_le`: Chebyshev partial-sum inequality
  $k \sum_{i=1}^{n} \sigma_i^2 \le n \sum_{i=1}^{k} \sigma_i^2$ for non-increasing coupling
  coefficients.
* `Papers.arxiv_2412_14657.sideEDoF_le_uniformCoupling`,
  `Papers.arxiv_2412_14657.effectiveDoF_le_uniformCoupling`: optimality of the uniform coupling
  distribution in maximizing single-side and system EDoF among all non-increasing coupling
  distributions.
* `Papers.arxiv_2412_14657.truncatedWavenumberCapacity`,
  `Papers.arxiv_2412_14657.truncatedWavenumberCapacity_full_eq_instantaneousWavenumberCapacity`,
  `Papers.arxiv_2412_14657.truncatedWavenumberCapacity_le_instantaneousWavenumberCapacity`:
  wavenumber-domain channel capacity truncated to the first $m$ dominant orthogonal communication
  modes and its exact recovery of and upper bound by `instantaneousWavenumberCapacity`.
* `Papers.arxiv_2412_14657.exists_nondegenerate_xlmimo_system`: concrete non-degenerate XL-MIMO
  instance simultaneously witnessing orthonormal plane-wave bases, positive cosine-directivity
  coupling integrals, exact spatial-to-wavenumber capacity equivalence, strictly positive capacity,
  and non-trivial system EDoF bounds.

## Source correspondence

* Section III-B in
  `main_final_v0.tex` (`arXiv:2412.14657v1`):
  `totalCouplingPower`, `partialCouplingPower`, `meetsEDoFThreshold`, `sideEDoF`,
  `effectiveDoF`, `meetsEDoFThreshold_sideEDoF`, `sideEDoF_le_of_meetsEDoFThreshold`,
  `div_lt_of_lt_sideEDoF`, `one_le_sideEDoF`, `effectiveDoF_le_min`,
  `sideEDoF_mono_threshold`, `effectiveDoF_mono_threshold`, `sideEDoF_const_mul`.
* Section III-B and Section V in
  `main_final_v0.tex` (`arXiv:2412.14657v1`):
  `uniformCoupling`, `partialCouplingPower_div_total_uniformCoupling`,
  `meetsEDoFThreshold_uniformCoupling_iff`, `sideEDoF_uniformCoupling_eq_ceil`,
  `effectiveDoF_uniformCoupling_eq_ceil`, `sideEDoF_le_of_cumulative_dominance`,
  `chebyshev_partialCouplingPower_le`, `div_le_partialCouplingPower_div_total`,
  `sideEDoF_le_uniformCoupling`, `effectiveDoF_le_uniformCoupling`.
* Section III-B and Section IV in
  `main_final_v0.tex` (`arXiv:2412.14657v1`):
  `truncatedWavenumberCapacity`, `truncatedWavenumberCapacity_nonneg`,
  `truncatedWavenumberCapacity_mono`, `truncatedWavenumberCapacity_of_ge`,
  `truncatedWavenumberCapacity_sub_of_le`, `truncatedWavenumberCapacity_eq_of_tail_eq_zero`,
  `truncatedWavenumberCapacity_full_eq_instantaneousWavenumberCapacity`,
  `truncatedWavenumberCapacity_le_instantaneousWavenumberCapacity`.
* Cross-section consistency (Sections II–III): `exists_nondegenerate_xlmimo_system`.

## Formalization Notes

None.
-/

public section

open Matrix

namespace Papers.arxiv_2412_14657

/-! ### Section III-B: EDoF Analysis via Wavenumber-Domain Coupling Coefficients -/

/-- Total wavenumber-domain coupling power $\sum_{i=1}^{n} \sigma_i^2$ across all $n$
wavenumber modes. -/
def totalCouplingPower {n : ℕ} (σSq : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, σSq i

theorem totalCouplingPower_def {n : ℕ} (σSq : Fin n → ℝ) :
    totalCouplingPower σSq = ∑ i : Fin n, σSq i := by
  rfl

@[simp, grind =]
theorem totalCouplingPower_zero (σSq : Fin 0 → ℝ) :
    totalCouplingPower σSq = 0 := by
  simp [totalCouplingPower]

theorem totalCouplingPower_nonneg {n : ℕ} {σSq : Fin n → ℝ} (hσ : ∀ i, 0 ≤ σSq i) :
    0 ≤ totalCouplingPower σSq :=
  Finset.sum_nonneg (fun i _ ↦ hσ i)

theorem totalCouplingPower_const_mul {n : ℕ} (c : ℝ) (σSq : Fin n → ℝ) :
    totalCouplingPower (fun i ↦ c * σSq i) = c * totalCouplingPower σSq := by
  simp [totalCouplingPower, ← Finset.mul_sum]

theorem totalCouplingPower_pos_imp_card_pos {n : ℕ} {σSq : Fin n → ℝ}
    (hTot : 0 < totalCouplingPower σSq) : 0 < n := by
  by_contra hn
  have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
  subst hn0
  simp at hTot

private theorem filter_val_lt_succ {n k : ℕ} (hk : k < n) :
    Finset.univ.filter (fun i : Fin n ↦ i.val < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter (fun i : Fin n ↦ i.val < k)) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

private theorem card_filter_val_lt {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter (fun i : Fin n ↦ i.val < k)).card = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt : k < n := Nat.lt_of_succ_le hk
    rw [filter_val_lt_succ hlt, Finset.card_insert_of_notMem, ih (Nat.le_of_lt hlt)]
    simp

private theorem card_filter_not_val_lt {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter (fun i : Fin n ↦ ¬ i.val < k)).card = n - k := by
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun i : Fin n ↦ i.val < k)
  rw [card_filter_val_lt hk, Finset.card_univ, Fintype.card_fin] at hsum
  omega

/-- Cumulative coupling power $\sum_{i < k} \sigma_i^2$ of the first $k$ wavenumber modes. -/
def partialCouplingPower {n : ℕ} (σSq : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), σSq i

theorem partialCouplingPower_def {n : ℕ} (σSq : Fin n → ℝ) (k : ℕ) :
    partialCouplingPower σSq k =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), σSq i := by
  rfl

@[simp, grind =]
theorem partialCouplingPower_zero {n : ℕ} (σSq : Fin n → ℝ) :
    partialCouplingPower σSq 0 = 0 := by
  simp [partialCouplingPower]

theorem partialCouplingPower_succ {n : ℕ} (σSq : Fin n → ℝ) {k : ℕ} (hk : k < n) :
    partialCouplingPower σSq (k + 1) = partialCouplingPower σSq k + σSq ⟨k, hk⟩ := by
  rw [partialCouplingPower, filter_val_lt_succ hk, Finset.sum_insert]
  · rw [add_comm, partialCouplingPower]
  · simp

theorem partialCouplingPower_of_ge {n : ℕ} (σSq : Fin n → ℝ) {k : ℕ} (hk : n ≤ k) :
    partialCouplingPower σSq k = totalCouplingPower σSq := by
  unfold partialCouplingPower totalCouplingPower
  congr 1
  ext i
  simp [Nat.lt_of_lt_of_le i.isLt hk]

@[simp, grind =]
theorem partialCouplingPower_self {n : ℕ} (σSq : Fin n → ℝ) :
    partialCouplingPower σSq n = totalCouplingPower σSq :=
  partialCouplingPower_of_ge σSq le_rfl

theorem partialCouplingPower_nonneg {n : ℕ} {σSq : Fin n → ℝ}
    (hσ : ∀ i, 0 ≤ σSq i) (k : ℕ) :
    0 ≤ partialCouplingPower σSq k :=
  Finset.sum_nonneg (fun i _ ↦ hσ i)

theorem partialCouplingPower_mono {n : ℕ} {σSq : Fin n → ℝ}
    (hσ : ∀ i, 0 ≤ σSq i) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    partialCouplingPower σSq k₁ ≤ partialCouplingPower σSq k₂ := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact Nat.lt_of_lt_of_le hi hk
  · intro i _ _
    exact hσ i

theorem partialCouplingPower_le_totalCouplingPower {n : ℕ} {σSq : Fin n → ℝ}
    (hσ : ∀ i, 0 ≤ σSq i) (k : ℕ) :
    partialCouplingPower σSq k ≤ totalCouplingPower σSq := by
  calc
    partialCouplingPower σSq k ≤ partialCouplingPower σSq (max k n) :=
      partialCouplingPower_mono hσ (le_max_left k n)
    _ = totalCouplingPower σSq :=
      partialCouplingPower_of_ge σSq (le_max_right k n)

theorem partialCouplingPower_const_mul {n : ℕ} (c : ℝ) (σSq : Fin n → ℝ) (k : ℕ) :
    partialCouplingPower (fun i ↦ c * σSq i) k = c * partialCouplingPower σSq k := by
  simp [partialCouplingPower, ← Finset.mul_sum]

/-- Predicate asserting that the first $k$ coupling coefficients capture at least a fraction
$\gamma$ of the total coupling power. -/
def meetsEDoFThreshold {n : ℕ} (σSq : Fin n → ℝ) (γ : ℝ) (k : ℕ) : Prop :=
  partialCouplingPower σSq k / totalCouplingPower σSq ≥ γ

@[simp, grind =]
theorem meetsEDoFThreshold_iff {n : ℕ} (σSq : Fin n → ℝ) (γ : ℝ) (k : ℕ) :
    meetsEDoFThreshold σSq γ k ↔ γ ≤ partialCouplingPower σSq k / totalCouplingPower σSq :=
  Iff.rfl

theorem meetsEDoFThreshold_self {n : ℕ} {σSq : Fin n → ℝ} {γ : ℝ}
    (hTot : 0 < totalCouplingPower σSq) (hγ : γ ≤ 1) :
    meetsEDoFThreshold σSq γ n := by
  rw [meetsEDoFThreshold_iff, partialCouplingPower_self, div_self (ne_of_gt hTot)]
  exact hγ

theorem meetsEDoFThreshold_mono_k {n : ℕ} {σSq : Fin n → ℝ} {γ : ℝ}
    (hσ : ∀ i, 0 ≤ σSq i) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (h₁ : meetsEDoFThreshold σSq γ k₁) :
    meetsEDoFThreshold σSq γ k₂ := by
  rw [meetsEDoFThreshold_iff] at h₁ ⊢
  exact h₁.trans (div_le_div_of_nonneg_right (partialCouplingPower_mono hσ hk)
    (totalCouplingPower_nonneg hσ))

theorem meetsEDoFThreshold_anti_threshold {n : ℕ} {σSq : Fin n → ℝ} {γ₁ γ₂ : ℝ} {k : ℕ}
    (hγ : γ₁ ≤ γ₂) (h₂ : meetsEDoFThreshold σSq γ₂ k) :
    meetsEDoFThreshold σSq γ₁ k :=
  hγ.trans h₂

/-- Single-side effective degree of freedom $\eta_{e,R}$ or $\eta_{e,T}$, defined as the smallest
mode count $k \le n$ whose cumulative coupling power fraction meets threshold $\gamma$. -/
noncomputable def sideEDoF {n : ℕ} (σSq : Fin n → ℝ) (γ : ℝ) : ℕ :=
  sInf {k : ℕ | k ≤ n ∧ partialCouplingPower σSq k / totalCouplingPower σSq ≥ γ}

theorem sideEDoF_def {n : ℕ} (σSq : Fin n → ℝ) (γ : ℝ) :
    sideEDoF σSq γ =
      sInf {k : ℕ | k ≤ n ∧ partialCouplingPower σSq k / totalCouplingPower σSq ≥ γ} := by
  rfl

/-- System effective degree of freedom $\eta_e = \min\{\eta_{e,R}, \eta_{e,T}\}$. -/
noncomputable def effectiveDoF {nR nT : ℕ} (σRSq : Fin nR → ℝ) (σTSq : Fin nT → ℝ)
    (γ : ℝ) : ℕ :=
  min (sideEDoF σRSq γ) (sideEDoF σTSq γ)

@[simp, grind =]
theorem effectiveDoF_def {nR nT : ℕ} (σRSq : Fin nR → ℝ) (σTSq : Fin nT → ℝ) (γ : ℝ) :
    effectiveDoF σRSq σTSq γ = min (sideEDoF σRSq γ) (sideEDoF σTSq γ) := by
  rfl

/-- When the total coupling power is positive and $\gamma \le 1$, the full mode count $n$ belongs
to the threshold attainment set. -/
theorem self_mem_sideEDoF_set {n : ℕ} {σSq : Fin n → ℝ} {γ : ℝ}
    (hTot : 0 < totalCouplingPower σSq) (hγ : γ ≤ 1) :
    n ∈ {k : ℕ | k ≤ n ∧ partialCouplingPower σSq k / totalCouplingPower σSq ≥ γ} :=
  ⟨le_rfl, meetsEDoFThreshold_self hTot hγ⟩

/-- When the total coupling power is positive and $\gamma \le 1$, `sideEDoF σSq γ` belongs to the
defining threshold attainment set. -/
theorem sideEDoF_mem_set {n : ℕ} {σSq : Fin n → ℝ} {γ : ℝ}
    (hTot : 0 < totalCouplingPower σSq) (hγ : γ ≤ 1) :
    sideEDoF σSq γ ∈
      {k : ℕ | k ≤ n ∧ partialCouplingPower σSq k / totalCouplingPower σSq ≥ γ} :=
  Nat.sInf_mem ⟨n, self_mem_sideEDoF_set hTot hγ⟩

/-- The single-side EDoF never exceeds the total number of wavenumber modes $n$ when
$0 < \sum_i \sigma_i^2$ and $\gamma \le 1$. -/
theorem sideEDoF_le_card {n : ℕ} {σSq : Fin n → ℝ} {γ : ℝ}
    (hTot : 0 < totalCouplingPower σSq) (hγ : γ ≤ 1) :
    sideEDoF σSq γ ≤ n :=
  (sideEDoF_mem_set hTot hγ).1

/-- Attainment of the EDoF threshold condition at `sideEDoF σSq γ`. -/
theorem meetsEDoFThreshold_sideEDoF {n : ℕ} {σSq : Fin n → ℝ} {γ : ℝ}
    (hTot : 0 < totalCouplingPower σSq) (hγ : γ ≤ 1) :
    meetsEDoFThreshold σSq γ (sideEDoF σSq γ) :=
  (sideEDoF_mem_set hTot hγ).2

/-- Explicit inequality form of threshold attainment at `sideEDoF σSq γ`. -/
theorem le_partialCouplingPower_div_total_sideEDoF {n : ℕ} {σSq : Fin n → ℝ} {γ : ℝ}
    (hTot : 0 < totalCouplingPower σSq) (hγ : γ ≤ 1) :
    γ ≤ partialCouplingPower σSq (sideEDoF σSq γ) / totalCouplingPower σSq :=
  (sideEDoF_mem_set hTot hγ).2

/-- Minimality of `sideEDoF`: any mode count $k \le n$ meeting threshold $\gamma$ is at least
`sideEDoF σSq γ`. -/
theorem sideEDoF_le_of_meetsEDoFThreshold {n : ℕ} {σSq : Fin n → ℝ} {γ : ℝ} {k : ℕ}
    (hk : k ≤ n) (h : meetsEDoFThreshold σSq γ k) :
    sideEDoF σSq γ ≤ k :=
  Nat.sInf_le ⟨hk, h⟩

/-- Any mode count strictly smaller than `sideEDoF σSq γ` fails to meet threshold $\gamma$. -/
theorem not_meetsEDoFThreshold_of_lt_sideEDoF {n : ℕ} {σSq : Fin n → ℝ} {γ : ℝ} {k : ℕ}
    (hk : k < sideEDoF σSq γ) :
    ¬ meetsEDoFThreshold σSq γ k := by
  intro h
  have hne :
      {m : ℕ | m ≤ n ∧ partialCouplingPower σSq m / totalCouplingPower σSq ≥ γ}.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [sideEDoF_def, hempty, Nat.sInf_empty] at hk
    exact Nat.not_lt_zero k hk
  have hmem := Nat.sInf_mem hne
  have hkn : k ≤ n := (Nat.le_of_lt hk).trans hmem.1
  exact Nat.not_le_of_gt hk (sideEDoF_le_of_meetsEDoFThreshold hkn h)

/-- Any mode count strictly smaller than `sideEDoF σSq γ` captures strictly less than a fraction
$\gamma$ of the total coupling power. -/
theorem div_lt_of_lt_sideEDoF {n : ℕ} {σSq : Fin n → ℝ} {γ : ℝ} {k : ℕ}
    (hk : k < sideEDoF σSq γ) :
    partialCouplingPower σSq k / totalCouplingPower σSq < γ := by
  have hnot := not_meetsEDoFThreshold_of_lt_sideEDoF hk
  rw [meetsEDoFThreshold_iff, not_le] at hnot
  exact hnot

/-- Strict positivity of `sideEDoF` when total coupling power is positive and $0 < \gamma \le 1$. -/
theorem one_le_sideEDoF {n : ℕ} {σSq : Fin n → ℝ} {γ : ℝ}
    (hTot : 0 < totalCouplingPower σSq) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    1 ≤ sideEDoF σSq γ := by
  by_contra hlt
  have h0 : sideEDoF σSq γ = 0 := Nat.lt_one_iff.mp (not_le.mp hlt)
  have hmem := meetsEDoFThreshold_sideEDoF hTot hγ1
  rw [h0, meetsEDoFThreshold_iff, partialCouplingPower_zero, zero_div] at hmem
  exact not_lt_of_ge hmem hγ0

/-- Strict positivity of `effectiveDoF` when both sides have positive total coupling power and
$0 < \gamma \le 1$. -/
theorem one_le_effectiveDoF {nR nT : ℕ} {σRSq : Fin nR → ℝ} {σTSq : Fin nT → ℝ} {γ : ℝ}
    (hR : 0 < totalCouplingPower σRSq) (hT : 0 < totalCouplingPower σTSq)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    1 ≤ effectiveDoF σRSq σTSq γ :=
  le_min (one_le_sideEDoF hR hγ0 hγ1) (one_le_sideEDoF hT hγ0 hγ1)

/-- The system effective degree of freedom is bounded above by the wavenumber mode count upper
bound $\min\{n_R, n_T\}$. -/
theorem effectiveDoF_le_min {nR nT : ℕ} {σRSq : Fin nR → ℝ} {σTSq : Fin nT → ℝ} {γ : ℝ}
    (hR : 0 < totalCouplingPower σRSq) (hT : 0 < totalCouplingPower σTSq) (hγ : γ ≤ 1) :
    effectiveDoF σRSq σTSq γ ≤ min nR nT :=
  min_le_min (sideEDoF_le_card hR hγ) (sideEDoF_le_card hT hγ)

/-- Monotonicity of `sideEDoF` with respect to the threshold parameter $\gamma$. -/
theorem sideEDoF_mono_threshold {n : ℕ} {σSq : Fin n → ℝ} {γ₁ γ₂ : ℝ}
    (hTot : 0 < totalCouplingPower σSq) (hγ : γ₁ ≤ γ₂) (hγ₂ : γ₂ ≤ 1) :
    sideEDoF σSq γ₁ ≤ sideEDoF σSq γ₂ := by
  apply sideEDoF_le_of_meetsEDoFThreshold (sideEDoF_le_card hTot hγ₂)
  exact meetsEDoFThreshold_anti_threshold hγ (meetsEDoFThreshold_sideEDoF hTot hγ₂)

/-- Monotonicity of `effectiveDoF` with respect to the threshold parameter $\gamma$. -/
theorem effectiveDoF_mono_threshold {nR nT : ℕ} {σRSq : Fin nR → ℝ} {σTSq : Fin nT → ℝ}
    {γ₁ γ₂ : ℝ} (hR : 0 < totalCouplingPower σRSq) (hT : 0 < totalCouplingPower σTSq)
    (hγ : γ₁ ≤ γ₂) (hγ₂ : γ₂ ≤ 1) :
    effectiveDoF σRSq σTSq γ₁ ≤ effectiveDoF σRSq σTSq γ₂ :=
  min_le_min (sideEDoF_mono_threshold hR hγ hγ₂) (sideEDoF_mono_threshold hT hγ hγ₂)

/-- Positive scaling invariance of `sideEDoF`: scaling all coupling coefficients by a positive
constant $c > 0$ leaves the EDoF unchanged. -/
theorem sideEDoF_const_mul {n : ℕ} (σSq : Fin n → ℝ) (γ : ℝ) {c : ℝ} (hc : 0 < c) :
    sideEDoF (fun i ↦ c * σSq i) γ = sideEDoF σSq γ := by
  unfold sideEDoF
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq, partialCouplingPower_const_mul, totalCouplingPower_const_mul,
    mul_div_mul_left _ _ (ne_of_gt hc)]

/-! ### Section III-B & Section V: Evenness and Majorization Theorems for EDoF -/

/-- Uniform coupling coefficient distribution $\sigma_i^2 = c$ across all $n$ wavenumber modes. -/
def uniformCoupling (n : ℕ) (c : ℝ) : Fin n → ℝ :=
  fun _ ↦ c

@[simp, grind =]
theorem uniformCoupling_apply (n : ℕ) (c : ℝ) (i : Fin n) :
    uniformCoupling n c i = c := by
  rfl

@[simp, grind =]
theorem totalCouplingPower_uniformCoupling (n : ℕ) (c : ℝ) :
    totalCouplingPower (uniformCoupling n c) = (n : ℝ) * c := by
  simp [totalCouplingPower, uniformCoupling]

theorem partialCouplingPower_uniformCoupling {n : ℕ} (c : ℝ) {k : ℕ} (hk : k ≤ n) :
    partialCouplingPower (uniformCoupling n c) k = (k : ℝ) * c := by
  simp [partialCouplingPower, uniformCoupling, card_filter_val_lt hk]

/-- For a uniform coupling distribution $\sigma_i^2 = c > 0$, the cumulative coupling power
fraction of the first $k \le n$ modes equals $k / n$. -/
theorem partialCouplingPower_div_total_uniformCoupling {n : ℕ} {c : ℝ}
    (hc : c ≠ 0) {k : ℕ} (hk : k ≤ n) :
    partialCouplingPower (uniformCoupling n c) k /
        totalCouplingPower (uniformCoupling n c) = (k : ℝ) / (n : ℝ) := by
  rw [partialCouplingPower_uniformCoupling c hk, totalCouplingPower_uniformCoupling,
    mul_div_mul_right _ _ hc]

/-- Threshold characterization for the uniform coupling distribution: the first $k \le n$ modes
capture at least a fraction $\gamma$ of total power if and only if $\gamma n \le k$. -/
theorem meetsEDoFThreshold_uniformCoupling_iff {n : ℕ} {c γ : ℝ}
    (hn : 0 < n) (hc : 0 < c) {k : ℕ} (hk : k ≤ n) :
    meetsEDoFThreshold (uniformCoupling n c) γ k ↔ γ * (n : ℝ) ≤ (k : ℝ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [meetsEDoFThreshold_iff,
    partialCouplingPower_div_total_uniformCoupling (ne_of_gt hc) hk, le_div_iff₀ hnR]

/-- Closed-form single-side EDoF for a uniform coupling distribution $\sigma_i^2 = c > 0$: for
every $n > 0$ and threshold $\gamma \le 1$, $\eta_e = \lceil \gamma n \rceil$. In particular,
at $\gamma = 0$ both sides equal $0$, and for $0 < \gamma \le 1$ both sides lie in $[1, n]$. -/
theorem sideEDoF_uniformCoupling_eq_ceil {n : ℕ} {c γ : ℝ}
    (hn : 0 < n) (hc : 0 < c) (hγ : γ ≤ 1) :
    sideEDoF (uniformCoupling n c) γ = ⌈γ * (n : ℝ)⌉₊ := by
  have hnR : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hTot : 0 < totalCouplingPower (uniformCoupling n c) := by
    rw [totalCouplingPower_uniformCoupling]
    exact mul_pos (Nat.cast_pos.mpr hn) hc
  have hceil_le : ⌈γ * (n : ℝ)⌉₊ ≤ n := Nat.ceil_le.mpr (by nlinarith)
  apply le_antisymm
  · apply sideEDoF_le_of_meetsEDoFThreshold hceil_le
    rw [meetsEDoFThreshold_uniformCoupling_iff hn hc hceil_le]
    exact Nat.le_ceil _
  · have hle_n : sideEDoF (uniformCoupling n c) γ ≤ n := sideEDoF_le_card hTot hγ
    have hthresh := meetsEDoFThreshold_sideEDoF hTot hγ
    rw [meetsEDoFThreshold_uniformCoupling_iff hn hc hle_n] at hthresh
    exact Nat.ceil_le.mpr hthresh

/-- Closed-form system EDoF when both the receive and transmit arrays have uniform coupling
distributions: $\eta_e = \min\{\lceil \gamma n_R \rceil, \lceil \gamma n_T \rceil\}$. -/
theorem effectiveDoF_uniformCoupling_eq_ceil {nR nT : ℕ} {cR cT γ : ℝ}
    (hnR : 0 < nR) (hnT : 0 < nT) (hcR : 0 < cR) (hcT : 0 < cT) (hγ : γ ≤ 1) :
    effectiveDoF (uniformCoupling nR cR) (uniformCoupling nT cT) γ =
      min ⌈γ * (nR : ℝ)⌉₊ ⌈γ * (nT : ℝ)⌉₊ := by
  rw [effectiveDoF_def, sideEDoF_uniformCoupling_eq_ceil hnR hcR hγ,
    sideEDoF_uniformCoupling_eq_ceil hnT hcT hγ]

/-- Majorization / cumulative dominance comparison theorem for single-side EDoF: if distribution
$\sigma_A^2$ is more evenly spread than $\sigma_B^2$ in the sense that its normalized partial sums
are bounded above by those of $\sigma_B^2$ for every $k \le n$, then $\sigma_A^2$ achieves at least
as large an EDoF as $\sigma_B^2$. -/
theorem sideEDoF_le_of_cumulative_dominance {n : ℕ} {σA σB : Fin n → ℝ} {γ : ℝ}
    (hTotA : 0 < totalCouplingPower σA) (hγ : γ ≤ 1)
    (hDom : ∀ k ≤ n,
      partialCouplingPower σA k / totalCouplingPower σA ≤
        partialCouplingPower σB k / totalCouplingPower σB) :
    sideEDoF σB γ ≤ sideEDoF σA γ := by
  have hkA : sideEDoF σA γ ≤ n := sideEDoF_le_card hTotA hγ
  have hThreshA : meetsEDoFThreshold σA γ (sideEDoF σA γ) :=
    meetsEDoFThreshold_sideEDoF hTotA hγ
  apply sideEDoF_le_of_meetsEDoFThreshold hkA
  rw [meetsEDoFThreshold_iff] at hThreshA ⊢
  exact hThreshA.trans (hDom (sideEDoF σA γ) hkA)

/-- Chebyshev partial-sum inequality for non-increasing coupling coefficients: when $\sigma_i^2$
is sorted in non-increasing order (`Antitone σSq`), the average over the first $k \le n$ modes is
at least the overall average across all $n$ modes. -/
theorem chebyshev_partialCouplingPower_le {n : ℕ} {σSq : Fin n → ℝ}
    (hAnti : Antitone σSq) {k : ℕ} (hk : k ≤ n) :
    (k : ℝ) * totalCouplingPower σSq ≤ (n : ℝ) * partialCouplingPower σSq k := by
  let Slt := Finset.univ.filter (fun i : Fin n ↦ i.val < k)
  let Sge := Finset.univ.filter (fun i : Fin n ↦ ¬ i.val < k)
  have hpoint : ∀ i ∈ Slt, ∀ j ∈ Sge, σSq j ≤ σSq i := by
    intro i hi j hj
    have hi' : i.val < k := (Finset.mem_filter.mp hi).2
    have hj' : ¬ j.val < k := (Finset.mem_filter.mp hj).2
    have hij : i ≤ j := Fin.le_iff_val_le_val.mpr (by omega)
    exact hAnti hij
  have hsum_le :
      ∑ i ∈ Slt, ∑ j ∈ Sge, σSq j ≤ ∑ i ∈ Slt, ∑ j ∈ Sge, σSq i := by
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    exact hpoint i hi j hj
  have hL : ∑ i ∈ Slt, ∑ j ∈ Sge, σSq j = (k : ℝ) * ∑ j ∈ Sge, σSq j := by
    rw [Finset.sum_const, nsmul_eq_mul, card_filter_val_lt hk]
  have hR : ∑ i ∈ Slt, ∑ j ∈ Sge, σSq i = ((n - k : ℕ) : ℝ) * partialCouplingPower σSq k := by
    simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [card_filter_not_val_lt hk]
    rfl
  have hsplit : partialCouplingPower σSq k + ∑ j ∈ Sge, σSq j = totalCouplingPower σSq :=
    Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i : Fin n ↦ i.val < k) (f := σSq)
  rw [hL, hR, Nat.cast_sub hk] at hsum_le
  nlinarith

/-- For any non-increasing coupling distribution with positive total power, the cumulative power
fraction of the first $k \le n$ modes is at least the uniform fraction $k / n$. -/
theorem div_le_partialCouplingPower_div_total {n : ℕ} {σSq : Fin n → ℝ}
    (hAnti : Antitone σSq) (hTot : 0 < totalCouplingPower σSq) {k : ℕ} (hk : k ≤ n) :
    (k : ℝ) / (n : ℝ) ≤ partialCouplingPower σSq k / totalCouplingPower σSq := by
  have hn : 0 < n := totalCouplingPower_pos_imp_card_pos hTot
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [div_le_div_iff₀ hnR hTot]
  have hcheb := chebyshev_partialCouplingPower_le hAnti hk
  linarith

/-- Optimality of the uniform coupling distribution for single-side EDoF: among all non-increasing
wavenumber coupling distributions with positive total power, the uniform distribution (achieved on
interior wavenumber cells by the cosine radiation pattern $G(\theta, \phi) = \cos\theta$) maximizes
`sideEDoF`. -/
theorem sideEDoF_le_uniformCoupling {n : ℕ} {σSq : Fin n → ℝ} {c γ : ℝ}
    (hAnti : Antitone σSq) (hTot : 0 < totalCouplingPower σSq)
    (hc : 0 < c) (hγ : γ ≤ 1) :
    sideEDoF σSq γ ≤ sideEDoF (uniformCoupling n c) γ := by
  have hn : 0 < n := totalCouplingPower_pos_imp_card_pos hTot
  have hTotU : 0 < totalCouplingPower (uniformCoupling n c) := by
    rw [totalCouplingPower_uniformCoupling]
    exact mul_pos (Nat.cast_pos.mpr hn) hc
  apply sideEDoF_le_of_cumulative_dominance hTotU hγ
  intro k hk
  rw [partialCouplingPower_div_total_uniformCoupling (ne_of_gt hc) hk]
  exact div_le_partialCouplingPower_div_total hAnti hTot hk

/-- System EDoF optimality of the uniform coupling distribution on both arrays. -/
theorem effectiveDoF_le_uniformCoupling {nR nT : ℕ} {σRSq : Fin nR → ℝ} {σTSq : Fin nT → ℝ}
    {cR cT γ : ℝ} (hAntiR : Antitone σRSq) (hAntiT : Antitone σTSq)
    (hTotR : 0 < totalCouplingPower σRSq) (hTotT : 0 < totalCouplingPower σTSq)
    (hcR : 0 < cR) (hcT : 0 < cT) (hγ : γ ≤ 1) :
    effectiveDoF σRSq σTSq γ ≤
      effectiveDoF (uniformCoupling nR cR) (uniformCoupling nT cT) γ :=
  min_le_min (sideEDoF_le_uniformCoupling hAntiR hTotR hcR hγ)
    (sideEDoF_le_uniformCoupling hAntiT hTotT hcT hγ)

/-! ### Section III-B & Section IV: Truncated Wavenumber Channel Capacity -/

/-- Wavenumber-domain channel capacity truncated to the first $m$ dominant orthogonal
communication modes:
$\sum_{i < m} \log_2(1 + \alpha \tau_i)$. -/
noncomputable def truncatedWavenumberCapacity {n : ℕ} (snrScale : ℝ) (τ : Fin n → ℝ)
    (m : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < m),
    Real.logb 2 (1 + snrScale * τ i)

theorem truncatedWavenumberCapacity_def {n : ℕ} (snrScale : ℝ) (τ : Fin n → ℝ) (m : ℕ) :
    truncatedWavenumberCapacity snrScale τ m =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < m),
        Real.logb 2 (1 + snrScale * τ i) := by
  rfl

@[simp, grind =]
theorem truncatedWavenumberCapacity_zero {n : ℕ} (snrScale : ℝ) (τ : Fin n → ℝ) :
    truncatedWavenumberCapacity snrScale τ 0 = 0 := by
  simp [truncatedWavenumberCapacity]

private theorem logb_two_one_add_mul_nonneg {snrScale t : ℝ}
    (hSnr : 0 ≤ snrScale) (ht : 0 ≤ t) :
    0 ≤ Real.logb 2 (1 + snrScale * t) := by
  apply Real.logb_nonneg (by norm_num)
  linarith [mul_nonneg hSnr ht]

/-- Non-negativity of the truncated wavenumber channel capacity for non-negative SNR scaling and
non-negative mode eigenvalues. -/
theorem truncatedWavenumberCapacity_nonneg {n : ℕ} {snrScale : ℝ} {τ : Fin n → ℝ}
    (hSnr : 0 ≤ snrScale) (hτ : ∀ i, 0 ≤ τ i) (m : ℕ) :
    0 ≤ truncatedWavenumberCapacity snrScale τ m :=
  Finset.sum_nonneg (fun i _ ↦ logb_two_one_add_mul_nonneg hSnr (hτ i))

/-- Monotonicity of the truncated wavenumber channel capacity with respect to the number of
included dominant modes $m$. -/
theorem truncatedWavenumberCapacity_mono {n : ℕ} {snrScale : ℝ} {τ : Fin n → ℝ}
    (hSnr : 0 ≤ snrScale) (hτ : ∀ i, 0 ≤ τ i) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    truncatedWavenumberCapacity snrScale τ m₁ ≤ truncatedWavenumberCapacity snrScale τ m₂ := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact Nat.lt_of_lt_of_le hi hm
  · intro i _ _
    exact logb_two_one_add_mul_nonneg hSnr (hτ i)

/-- Exact tail capacity gap between the upper-bound mode count $\eta_u$ and the effective degree of
freedom $\eta_e \le \eta_u$. -/
theorem truncatedWavenumberCapacity_sub_of_le {n : ℕ} (snrScale : ℝ) (τ : Fin n → ℝ)
    {ηe ηu : ℕ} (hη : ηe ≤ ηu) :
    truncatedWavenumberCapacity snrScale τ ηu - truncatedWavenumberCapacity snrScale τ ηe =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ηe ≤ i.val ∧ i.val < ηu),
        Real.logb 2 (1 + snrScale * τ i) := by
  have hsub :
      Finset.univ.filter (fun i : Fin n ↦ i.val < ηe) ⊆
        Finset.univ.filter (fun i : Fin n ↦ i.val < ηu) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact Nat.lt_of_lt_of_le hi hη
  have hsdiff :
      Finset.univ.filter (fun i : Fin n ↦ i.val < ηu) \
          Finset.univ.filter (fun i : Fin n ↦ i.val < ηe) =
        Finset.univ.filter (fun i : Fin n ↦ ηe ≤ i.val ∧ i.val < ηu) := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [truncatedWavenumberCapacity, truncatedWavenumberCapacity,
    ← Finset.sum_sdiff_eq_sub hsub, hsdiff]

/-- When all excluded modes above $\eta_e$ have zero eigenvalue ($\tau_i = 0$ for $i \ge \eta_e$),
truncating the capacity sum at $\eta_e$ incurs zero capacity loss relative to $\eta_u$. -/
theorem truncatedWavenumberCapacity_eq_of_tail_eq_zero {n : ℕ} (snrScale : ℝ) (τ : Fin n → ℝ)
    {ηe ηu : ℕ} (hη : ηe ≤ ηu) (hZero : ∀ i : Fin n, ηe ≤ i.val → τ i = 0) :
    truncatedWavenumberCapacity snrScale τ ηe = truncatedWavenumberCapacity snrScale τ ηu := by
  symm
  rw [← sub_eq_zero, truncatedWavenumberCapacity_sub_of_le snrScale τ hη]
  apply Finset.sum_eq_zero
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  rw [hZero i hi.1, mul_zero, add_zero, Real.logb_one]

/-- For any truncation mode count $m \ge n$, `truncatedWavenumberCapacity` coincides with the full
sum over all $n$ wavenumber modes. -/
theorem truncatedWavenumberCapacity_of_ge {n : ℕ} (snrScale : ℝ) (τ : Fin n → ℝ)
    {m : ℕ} (hm : n ≤ m) :
    truncatedWavenumberCapacity snrScale τ m = truncatedWavenumberCapacity snrScale τ n := by
  rw [truncatedWavenumberCapacity_def, truncatedWavenumberCapacity_def]
  congr 1
  ext i
  simp [Nat.lt_of_lt_of_le i.isLt hm]

/-- Evaluating `truncatedWavenumberCapacity` at the full receive mode count $n_R$ with the
wavenumber SNR scaling $\frac{N_T N_R}{n_T \mu^2}$ and the eigenvalues of
`symmetrizedWavenumberMatrix` recovers `instantaneousWavenumberCapacity` identically. -/
theorem truncatedWavenumberCapacity_full_eq_instantaneousWavenumberCapacity
    {ιT : Type*} [Fintype ιT] [DecidableEq ιT] {nR : ℕ}
    (NT NR : ℕ) (Hw : Matrix (Fin nR) ιT ℂ) (σT : ιT → ℝ) (σR : Fin nR → ℝ) (μSq : ℝ) :
    truncatedWavenumberCapacity
      (((NT * NR : ℕ) : ℝ) / ((Fintype.card ιT : ℝ) * μSq))
      (isHermitian_symmetrizedWavenumberMatrix Hw σT σR).eigenvalues nR =
      instantaneousWavenumberCapacity NT NR Hw σT σR μSq := by
  rw [truncatedWavenumberCapacity_def, instantaneousWavenumberCapacity_def, spectralCapacitySum_def]
  have hfilt : Finset.univ.filter (fun i : Fin nR ↦ i.val < nR) = Finset.univ := by
    ext i
    simp
  rw [hfilt]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdiv : ∀ a b : ℝ, b * a = a / (1 / b) := fun a b ↦ by
    rw [one_div, div_inv_eq_mul, mul_comm]
  rw [hdiv]

/-- For any truncation mode count $m \in \mathbb{N}$ and positive noise variance $\mu^2 > 0$,
the truncated wavenumber channel capacity never exceeds the full instantaneous wavenumber
channel capacity. -/
theorem truncatedWavenumberCapacity_le_instantaneousWavenumberCapacity
    {ιT : Type*} [Fintype ιT] [DecidableEq ιT] {nR : ℕ}
    (NT NR : ℕ) (Hw : Matrix (Fin nR) ιT ℂ) (σT : ιT → ℝ) (σR : Fin nR → ℝ)
    {μSq : ℝ} (hμ : 0 < μSq) (m : ℕ) :
    truncatedWavenumberCapacity
      (((NT * NR : ℕ) : ℝ) / ((Fintype.card ιT : ℝ) * μSq))
      (isHermitian_symmetrizedWavenumberMatrix Hw σT σR).eigenvalues m ≤
      instantaneousWavenumberCapacity NT NR Hw σT σR μSq := by
  rw [← truncatedWavenumberCapacity_full_eq_instantaneousWavenumberCapacity NT NR Hw σT σR μSq]
  rcases le_or_gt m nR with hm | hm
  · refine truncatedWavenumberCapacity_mono (by positivity)
      (fun i ↦ (posSemidef_symmetrizedWavenumberMatrix Hw σT σR).eigenvalues_nonneg i) hm
  · rw [truncatedWavenumberCapacity_of_ge _ _ (Nat.le_of_lt hm)]

/-! ### Cross-Section Consistency: Non-Degenerate XL-MIMO System Witness -/

private noncomputable def witnessBasisMatrix : Matrix (Fin 4) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if j.val = 0 then (1 / 2 : ℂ)
    else if i.val % 2 = 0 then (1 / 2 : ℂ) else -(1 / 2 : ℂ)

private theorem witnessBasisMatrix_orthonormal :
    witnessBasisMatrixᴴ * witnessBasisMatrix = 1 := by
  ext j k
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases j <;> fin_cases k <;>
    simp [witnessBasisMatrix, Matrix.conjTranspose_apply] <;> norm_num

private theorem witnessCell_subset_closedUnitDisk (i : Fin 2) :
    wavenumberCellRect 4 4 1 ((i.val : ℤ), 0) ⊆ closedUnitDisk := by
  intro p hp
  rw [mem_wavenumberCellRect_iff] at hp
  rw [mem_closedUnitDisk_iff]
  fin_cases i
  · simp only [Int.cast_zero] at hp
    nlinarith [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2]
  · norm_num at hp
    nlinarith [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2]

/-- Joint intended-domain non-vacuity witness for the XL-MIMO system model: there exists a
concrete, non-degenerate system with $N_T = N_R = 4$ antennas, $n_T = n_R = 2$ orthonormal
plane-wave modes, full-rank wavenumber channel $\mathbf{H}_w = \mathbf{I}_2$, and
cosine-directivity ($m = 1$) coupling variances on a $4\lambda \times 4\lambda$ aperture
simultaneously satisfying semi-unitary basis orthogonality, strict positivity of coupling
variances, exact spatial-to-wavenumber capacity equivalence, strictly positive instantaneous
capacity, and non-trivial EDoF bounds $1 \le \eta_e \le 2$ at threshold $\gamma = 3/4$. -/
theorem exists_nondegenerate_xlmimo_system :
    ∃ (ΦT ΦR : Matrix (Fin 4) (Fin 2) ℂ) (Hw : Matrix (Fin 2) (Fin 2) ℂ)
      (σT σR : Fin 2 → ℝ),
      ΦTᴴ * ΦT = 1 ∧
      ΦRᴴ * ΦR = 1 ∧
      (∀ i, σT i ^ 2 = wavenumberCouplingIntegral 1 4 4 1 ((i.val : ℤ), 0) ∧
            σR i ^ 2 = wavenumberCouplingIntegral 1 4 4 1 ((i.val : ℤ), 0)) ∧
      (∀ i, 0 < σT i ^ 2 ∧ 0 < σR i ^ 2) ∧
      instantaneousChannelCapacity
        (spatialChannelFromWavenumber ΦR
          (separableWavenumberChannel (fun l ↦ (σR l : ℂ)) Hw (fun m ↦ (σT m : ℂ))) ΦT)
        (uniformWavenumberCovariance ΦT)
        (isHermitian_uniformWavenumberCovariance ΦT) 1 =
        instantaneousWavenumberCapacity 4 4 Hw σT σR 1 ∧
      0 < instantaneousWavenumberCapacity 4 4 Hw σT σR 1 ∧
      1 ≤ effectiveDoF (fun i ↦ σR i ^ 2) (fun i ↦ σT i ^ 2) (3 / 4) ∧
      effectiveDoF (fun i ↦ σR i ^ 2) (fun i ↦ σT i ^ 2) (3 / 4) ≤ 2 := by
  let c : ℝ := 1 / (32 * Real.pi)
  have hc_pos : 0 < c := by positivity
  let σ : Fin 2 → ℝ := fun i ↦ Real.sqrt (wavenumberCouplingIntegral 1 4 4 1 ((i.val : ℤ), 0))
  have hint_eq : ∀ i : Fin 2, wavenumberCouplingIntegral 1 4 4 1 ((i.val : ℤ), 0) = c := by
    intro i
    rw [wavenumberCouplingIntegral_one_eq_of_subset (by norm_num) (by norm_num) (by norm_num)
      (witnessCell_subset_closedUnitDisk i)]
    dsimp only [c]
    ring
  have hσ_sq : ∀ i : Fin 2, σ i ^ 2 = c := by
    intro i
    dsimp only [σ]
    rw [hint_eq i, Real.sq_sqrt hc_pos.le]
  have hσ_eq : ∀ i : Fin 2, σ i = Real.sqrt c := by
    intro i
    dsimp only [σ]
    rw [hint_eq i]
  have hcap_pos : 0 < instantaneousWavenumberCapacity 4 4 (1 : Matrix (Fin 2) (Fin 2) ℂ) σ σ 1 := by
    rw [instantaneousWavenumberCapacity_eq_logb_re_det 4 4 1 σ σ (by norm_num)]
    have hsym : symmetrizedWavenumberMatrix (1 : Matrix (Fin 2) (Fin 2) ℂ) σ σ =
        Matrix.diagonal (fun _ : Fin 2 ↦ ((c ^ 2 : ℝ) : ℂ)) := by
      rw [symmetrizedWavenumberMatrix_def, Matrix.mul_one, Matrix.conjTranspose_one,
        Matrix.mul_one, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1
      ext i
      rw [hσ_sq i, hσ_eq i]
      have hreal : Real.sqrt c * c * Real.sqrt c = c ^ 2 := by
        calc Real.sqrt c * c * Real.sqrt c
            = (Real.sqrt c * Real.sqrt c) * c := by ring
          _ = c * c := by rw [Real.mul_self_sqrt hc_pos.le]
          _ = c ^ 2 := by ring
      exact_mod_cast hreal
    have hmat :
        (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          ((((4 * 4 : ℕ) : ℝ) / ((Fintype.card (Fin 2) : ℝ) * 1) : ℝ) : ℂ) •
            symmetrizedWavenumberMatrix (1 : Matrix (Fin 2) (Fin 2) ℂ) σ σ =
          Matrix.diagonal (fun _ : Fin 2 ↦ ((1 + 8 * c ^ 2 : ℝ) : ℂ)) := by
      rw [hsym]
      have hscale : (((4 * 4 : ℕ) : ℝ) / ((Fintype.card (Fin 2) : ℝ) * 1) : ℝ) = 8 := by
        norm_num
      rw [hscale]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [Matrix.diagonal]
      · simp [Matrix.diagonal, hij]
    rw [hmat, Matrix.det_diagonal]
    have hprod :
        (∏ _i : Fin 2, ((1 + 8 * c ^ 2 : ℝ) : ℂ)).re = (1 + 8 * c ^ 2) ^ 2 := by
      simp [pow_two]
    rw [hprod]
    apply Real.logb_pos (by norm_num)
    have hsq : 0 < 8 * c ^ 2 := by positivity
    nlinarith
  have hfun_eq : (fun i : Fin 2 ↦ σ i ^ 2) = uniformCoupling 2 c := by
    ext i
    exact hσ_sq i
  have hedof_eq : effectiveDoF (fun i ↦ σ i ^ 2) (fun i ↦ σ i ^ 2) (3 / 4) = 2 := by
    rw [hfun_eq, effectiveDoF_uniformCoupling_eq_ceil (by norm_num) (by norm_num) hc_pos hc_pos
      (by norm_num)]
    have hceil : ⌈(3 / 4 : ℝ) * (2 : ℕ)⌉₊ = 2 := by
      apply le_antisymm
      · exact Nat.ceil_le.mpr (by norm_num)
      · exact Nat.lt_ceil.mpr (by norm_num)
    rw [hceil, min_self]
  refine ⟨witnessBasisMatrix, witnessBasisMatrix, 1, σ, σ,
    witnessBasisMatrix_orthonormal, witnessBasisMatrix_orthonormal, ?_, ?_, ?_, hcap_pos, ?_, ?_⟩
  · intro i
    exact ⟨by rw [hσ_sq i, hint_eq i], by rw [hσ_sq i, hint_eq i]⟩
  · intro i
    rw [hσ_sq i]
    exact ⟨hc_pos, hc_pos⟩
  · exact instantaneousChannelCapacity_eq_wavenumber witnessBasisMatrix 1 witnessBasisMatrix σ σ
      witnessBasisMatrix_orthonormal witnessBasisMatrix_orthonormal (by norm_num)
  · omega
  · omega

end Papers.arxiv_2412_14657
