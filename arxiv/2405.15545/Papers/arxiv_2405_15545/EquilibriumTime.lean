module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Tyurin, Kaja Gruntkowska, Peter
   Richtárik, "Freya PAGE: First Optimal Time Complexity for Large-Scale Nonconvex Finite-Sum
   Optimization with Heterogeneous Asynchronous Computations", arXiv:2405.15545,
   https://arxiv.org/abs/2405.15545. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_15545/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.ENNReal.Operations
public import Mathlib.Topology.Instances.ENNReal.Lemmas

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Equilibrium Time, Large-Dataset Regime, and Asymptotic Straggler Bounds

Formalization of the equilibrium time mapping $t^*(S, [\tau_i]_{i=1}^n)$ in both extended
nonnegative reals `ℝ≥0∞` (covering $\tau_i = 0$ and $\tau_i = \infty$) and positive reals `ℝ`,
together with the large-dataset assumption $m \ge n \log n$, the product-sum inequality, simple
upper bounds comparing equilibrium time against synchronous and single-worker baselines, and the
asymptotic straggler-ignoring limit as $\tau_n \to \infty$ under standard Lean axioms.

## Main declarations

* **Equilibrium time (`ℝ≥0∞` and `ℝ`)**: `Papers.arxiv_2405_15545.equilTerm`,
  `Papers.arxiv_2405_15545.equilTime`, `Papers.arxiv_2405_15545.equilTermReal`,
  `Papers.arxiv_2405_15545.equilTimeReal`, `Papers.arxiv_2405_15545.sum_Iic_inv_pos`,
  `Papers.arxiv_2405_15545.equilTime_ofReal`.
* **Large-dataset assumption**: `Papers.arxiv_2405_15545.IsLargeDataset`,
  `Papers.arxiv_2405_15545.min_mul_log_min_le_of_isLargeDataset`.
* **Auxiliary inequalities & limits**: `Papers.arxiv_2405_15545.one_sub_sum_le_prod_one_sub`,
  `Papers.arxiv_2405_15545.equilTime_le_two_mul_last_mul_max`,
  `Papers.arxiv_2405_15545.equilTime_le_two_mul_first_mul_max`,
  `Papers.arxiv_2405_15545.equilTime_const`,
  `Papers.arxiv_2405_15545.tendsto_equilTime_last_top`,
  `Papers.arxiv_2405_15545.tendsto_sovietBound_last_top`.

## Source correspondence

From `neurips_2024.tex` (`arXiv:2405.15545v1`):

* `\label{ass:m_is_large}`: `IsLargeDataset`, `min_mul_log_min_le_of_isLargeDataset`.
* `\label{def:time_budget}`, `\eqref{eq:equil_time}`: `equilTime`, `equilTimeReal`.
* `\label{lemma:sum_prod}`: `one_sub_sum_le_prod_one_sub`.
* `\label{eq:simple_upper_bounds_for_eq_time}`: `equilTime_le_two_mul_last_mul_max`,
  `equilTime_le_two_mul_first_mul_max`.
* `\label{remark:better}`: `equilTime_const`, `tendsto_equilTime_last_top`,
  `tendsto_sovietBound_last_top`.

## Formalization Notes

None.
-/

public section

open Filter Finset Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2405_15545

/-! ### Equilibrium time in `ℝ≥0∞` and `ℝ` -/

section EquilibriumTime

/-- Candidate equilibrium-time expression at prefix size `j.1 + 1` in `ℝ≥0∞`:
`(∑ i ≤ j, (τ i)⁻¹)⁻¹ * (S + (j.1 + 1))`. -/
noncomputable def equilTerm {n : ℕ} (S : ℝ≥0∞) (τ : Fin n → ℝ≥0∞) (j : Fin n) : ℝ≥0∞ :=
  (∑ i ∈ Finset.Iic j, (τ i)⁻¹)⁻¹ * (S + ((j.1 : ℝ≥0∞) + 1))

/-- Defining formula for `equilTerm`. -/
theorem equilTerm_def {n : ℕ} (S : ℝ≥0∞) (τ : Fin n → ℝ≥0∞) :
    equilTerm S τ = fun j : Fin n ↦
      (∑ i ∈ Finset.Iic j, (τ i)⁻¹)⁻¹ * (S + ((j.1 : ℝ≥0∞) + 1)) := by rfl

@[simp, grind =]
theorem equilTerm_apply {n : ℕ} (S : ℝ≥0∞) (τ : Fin n → ℝ≥0∞) (j : Fin n) :
    equilTerm S τ j = (∑ i ∈ Finset.Iic j, (τ i)⁻¹)⁻¹ * (S + ((j.1 : ℝ≥0∞) + 1)) := by rfl

/-- Equilibrium time `t^*(S, τ)` in `ℝ≥0∞`, minimizing `equilTerm S τ j` over `j : Fin n`. -/
noncomputable def equilTime {n : ℕ} (hn : 0 < n) (S : ℝ≥0∞) (τ : Fin n → ℝ≥0∞) : ℝ≥0∞ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩) (equilTerm S τ)

/-- Defining formula for `equilTime`. -/
theorem equilTime_def {n : ℕ} (hn : 0 < n) (S : ℝ≥0∞) (τ : Fin n → ℝ≥0∞) :
    equilTime hn S τ =
      Finset.univ.inf' (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩) (equilTerm S τ) := by rfl

/-- `equilTime` is bounded above by `equilTerm` at every worker cutoff `j : Fin n`. -/
theorem equilTime_le_equilTerm {n : ℕ} (hn : 0 < n) (S : ℝ≥0∞) (τ : Fin n → ℝ≥0∞) (j : Fin n) :
    equilTime hn S τ ≤ equilTerm S τ j :=
  Finset.inf'_le (equilTerm S τ) (Finset.mem_univ j)

/-- Attainment of the minimum in `equilTime` at some cutoff `j : Fin n`. -/
theorem exists_equilTerm_eq_equilTime {n : ℕ} (hn : 0 < n) (S : ℝ≥0∞) (τ : Fin n → ℝ≥0∞) :
    ∃ j : Fin n, equilTerm S τ j = equilTime hn S τ := by
  obtain ⟨j, _, hj⟩ :=
    Finset.exists_mem_eq_inf' (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩) (equilTerm S τ)
  exact ⟨j, hj.symm⟩

/-- Universal lower-bound characterization of `equilTime`. -/
@[simp, grind =]
theorem le_equilTime_iff {n : ℕ} {hn : 0 < n} {S c : ℝ≥0∞} {τ : Fin n → ℝ≥0∞} :
    c ≤ equilTime hn S τ ↔ ∀ j : Fin n, c ≤ equilTerm S τ j := by
  rw [equilTime_def, Finset.le_inf'_iff]
  exact ⟨fun h j ↦ h j (Finset.mem_univ j), fun h j _ ↦ h j⟩

/-- Monotonicity of `equilTime` in the batch workload `S`. -/
theorem equilTime_mono_S {n : ℕ} (hn : 0 < n) {S₁ S₂ : ℝ≥0∞} (hS : S₁ ≤ S₂)
    (τ : Fin n → ℝ≥0∞) : equilTime hn S₁ τ ≤ equilTime hn S₂ τ := by
  rw [le_equilTime_iff]
  intro j
  refine (equilTime_le_equilTerm hn S₁ τ j).trans ?_
  simp only [equilTerm_apply]
  gcongr

/-- Monotonicity of `equilTime` with respect to pointwise worker processing bounds. -/
theorem equilTime_mono_tau {n : ℕ} (hn : 0 < n) (S : ℝ≥0∞) {τ₁ τ₂ : Fin n → ℝ≥0∞}
    (hτ : ∀ i : Fin n, τ₁ i ≤ τ₂ i) : equilTime hn S τ₁ ≤ equilTime hn S τ₂ := by
  rw [le_equilTime_iff]
  intro j
  refine (equilTime_le_equilTerm hn S τ₁ j).trans ?_
  simp only [equilTerm_apply]
  have hinv : (∑ i ∈ Finset.Iic j, (τ₁ i)⁻¹)⁻¹ ≤ (∑ i ∈ Finset.Iic j, (τ₂ i)⁻¹)⁻¹ :=
    ENNReal.inv_le_inv.2 (Finset.sum_le_sum fun i _ ↦ ENNReal.inv_le_inv.2 (hτ i))
  gcongr

/-- Real-valued candidate equilibrium-time expression at cutoff `j : Fin n`. -/
noncomputable def equilTermReal {n : ℕ} (S : ℝ) (τ : Fin n → ℝ) (j : Fin n) : ℝ :=
  (∑ i ∈ Finset.Iic j, (τ i)⁻¹)⁻¹ * (S + ((j.1 : ℝ) + 1))

/-- Defining formula for `equilTermReal`. -/
theorem equilTermReal_def {n : ℕ} (S : ℝ) (τ : Fin n → ℝ) :
    equilTermReal S τ = fun j : Fin n ↦
      (∑ i ∈ Finset.Iic j, (τ i)⁻¹)⁻¹ * (S + ((j.1 : ℝ) + 1)) := by rfl

@[simp, grind =]
theorem equilTermReal_apply {n : ℕ} (S : ℝ) (τ : Fin n → ℝ) (j : Fin n) :
    equilTermReal S τ j = (∑ i ∈ Finset.Iic j, (τ i)⁻¹)⁻¹ * (S + ((j.1 : ℝ) + 1)) := by rfl

/-- Real-valued equilibrium time `t^*(S, τ)` for finite positive worker processing bounds. -/
noncomputable def equilTimeReal {n : ℕ} (hn : 0 < n) (S : ℝ) (τ : Fin n → ℝ) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩) (equilTermReal S τ)

/-- Defining formula for `equilTimeReal`. -/
theorem equilTimeReal_def {n : ℕ} (hn : 0 < n) (S : ℝ) (τ : Fin n → ℝ) :
    equilTimeReal hn S τ =
      Finset.univ.inf' (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩) (equilTermReal S τ) := by rfl

/-- `equilTimeReal` is bounded above by `equilTermReal` at every cutoff `j : Fin n`. -/
theorem equilTimeReal_le_equilTermReal {n : ℕ} (hn : 0 < n) (S : ℝ) (τ : Fin n → ℝ)
    (j : Fin n) : equilTimeReal hn S τ ≤ equilTermReal S τ j :=
  Finset.inf'_le (equilTermReal S τ) (Finset.mem_univ j)

/-- Attainment of the minimum in `equilTimeReal` at some cutoff `j : Fin n`. -/
theorem exists_equilTermReal_eq_equilTimeReal {n : ℕ} (hn : 0 < n) (S : ℝ) (τ : Fin n → ℝ) :
    ∃ j : Fin n, equilTermReal S τ j = equilTimeReal hn S τ := by
  obtain ⟨j, _, hj⟩ :=
    Finset.exists_mem_eq_inf' (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩) (equilTermReal S τ)
  exact ⟨j, hj.symm⟩

/-- Universal lower-bound characterization of `equilTimeReal`. -/
@[simp, grind =]
theorem le_equilTimeReal_iff {n : ℕ} {hn : 0 < n} {S c : ℝ} {τ : Fin n → ℝ} :
    c ≤ equilTimeReal hn S τ ↔ ∀ j : Fin n, c ≤ equilTermReal S τ j := by
  rw [equilTimeReal_def, Finset.le_inf'_iff]
  exact ⟨fun h j ↦ h j (Finset.mem_univ j), fun h j _ ↦ h j⟩

/-- Positivity of the harmonic-rate prefix sum `∑ i ≤ j, (τ i)⁻¹` for positive `τ`. -/
theorem sum_Iic_inv_pos {n : ℕ} {τ : Fin n → ℝ} (hτ : ∀ i : Fin n, 0 < τ i) (j : Fin n) :
    0 < ∑ i ∈ Finset.Iic j, (τ i)⁻¹ :=
  Finset.sum_pos (fun i _ ↦ inv_pos.2 (hτ i)) ⟨j, Finset.mem_Iic.2 le_rfl⟩

/-- Strict positivity of `equilTermReal` for `0 ≤ S` and strictly positive `τ`. -/
theorem equilTermReal_pos {n : ℕ} {S : ℝ} (hS : 0 ≤ S) {τ : Fin n → ℝ}
    (hτ : ∀ i : Fin n, 0 < τ i) (j : Fin n) : 0 < equilTermReal S τ j := by
  rw [equilTermReal_apply]
  exact mul_pos (inv_pos.2 (sum_Iic_inv_pos hτ j)) (by positivity)

/-- Strict positivity of `equilTimeReal` for `0 ≤ S` and strictly positive `τ`. -/
theorem equilTimeReal_pos {n : ℕ} (hn : 0 < n) {S : ℝ} (hS : 0 ≤ S) {τ : Fin n → ℝ}
    (hτ : ∀ i : Fin n, 0 < τ i) : 0 < equilTimeReal hn S τ := by
  obtain ⟨j, hj⟩ := exists_equilTermReal_eq_equilTimeReal hn S τ
  rw [← hj]
  exact equilTermReal_pos hS hτ j

/-- Nonnegativity of `equilTimeReal` for `0 ≤ S` and strictly positive `τ`. -/
theorem equilTimeReal_nonneg {n : ℕ} (hn : 0 < n) {S : ℝ} (hS : 0 ≤ S) {τ : Fin n → ℝ}
    (hτ : ∀ i : Fin n, 0 < τ i) : 0 ≤ equilTimeReal hn S τ :=
  (equilTimeReal_pos hn hS hτ).le

/-- Monotonicity of `equilTimeReal` in `S` when `∀ i, 0 < τ i`. -/
theorem equilTimeReal_mono_S {n : ℕ} (hn : 0 < n) {S₁ S₂ : ℝ} (hS : S₁ ≤ S₂) {τ : Fin n → ℝ}
    (hτ : ∀ i : Fin n, 0 < τ i) : equilTimeReal hn S₁ τ ≤ equilTimeReal hn S₂ τ := by
  rw [le_equilTimeReal_iff]
  intro j
  refine (equilTimeReal_le_equilTermReal hn S₁ τ j).trans ?_
  rw [equilTermReal_apply, equilTermReal_apply]
  exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 (sum_Iic_inv_pos hτ j).le)

/-- Sublinear scaling of `equilTimeReal`: for `0 < a ≤ b`, `(a / b) * t^*(b) ≤ t^*(a)`. -/
theorem div_mul_equilTimeReal_le {n : ℕ} (hn : 0 < n) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {τ : Fin n → ℝ} (hτ : ∀ i : Fin n, 0 < τ i) :
    (a / b) * equilTimeReal hn b τ ≤ equilTimeReal hn a τ := by
  have hb : 0 < b := ha.trans_le hab
  obtain ⟨j, hj⟩ := exists_equilTermReal_eq_equilTimeReal hn a τ
  rw [← hj]
  calc (a / b) * equilTimeReal hn b τ
      ≤ (a / b) * equilTermReal b τ j :=
        mul_le_mul_of_nonneg_left (equilTimeReal_le_equilTermReal hn b τ j) (div_nonneg ha.le hb.le)
    _ = (∑ i ∈ Finset.Iic j, (τ i)⁻¹)⁻¹ * (a + (a / b) * ((j.1 : ℝ) + 1)) := by
        rw [equilTermReal_apply]
        field_simp [hb.ne']
    _ ≤ equilTermReal a τ j := by
        rw [equilTermReal_apply]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (sum_Iic_inv_pos hτ j).le)
        have hle1 : a / b ≤ 1 := (div_le_one hb).2 hab
        nlinarith [(Nat.cast_nonneg j.1 : (0 : ℝ) ≤ j.1)]

/-- For `S ≥ m / 2`, `(1 / 2) * t^*(m) ≤ t^*(S)`. -/
theorem half_mul_equilTimeReal_le_of_half_le {n : ℕ} (hn : 0 < n) {m S : ℝ}
    (hS : m / 2 ≤ S) {τ : Fin n → ℝ} (hτ : ∀ i : Fin n, 0 < τ i) :
    (1 / 2 : ℝ) * equilTimeReal hn m τ ≤ equilTimeReal hn S τ := by
  obtain ⟨j, hj⟩ := exists_equilTermReal_eq_equilTimeReal hn S τ
  rw [← hj]
  calc (1 / 2 : ℝ) * equilTimeReal hn m τ
      ≤ (1 / 2 : ℝ) * equilTermReal m τ j :=
        mul_le_mul_of_nonneg_left (equilTimeReal_le_equilTermReal hn m τ j) (by norm_num)
    _ ≤ equilTermReal S τ j := by
        rw [equilTermReal_apply, equilTermReal_apply, ← mul_assoc, mul_comm (1 / 2 : ℝ), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (sum_Iic_inv_pos hτ j).le)
        linarith [(Nat.cast_nonneg j.1 : (0 : ℝ) ≤ j.1)]

/-- Exact bridge between `equilTerm` in `ℝ≥0∞` and `equilTermReal` in `ℝ` when `0 ≤ S` and
`∀ i, 0 < τ i`. -/
theorem equilTerm_ofReal {n : ℕ} {S : ℝ} (hS : 0 ≤ S) {τ : Fin n → ℝ}
    (hτ : ∀ i : Fin n, 0 < τ i) (j : Fin n) :
    equilTerm (ENNReal.ofReal S) (fun i ↦ ENNReal.ofReal (τ i)) j =
      ENNReal.ofReal (equilTermReal S τ j) := by
  rw [equilTerm_apply, equilTermReal_apply]
  have hsum_pos : 0 < ∑ i ∈ Finset.Iic j, (τ i)⁻¹ := sum_Iic_inv_pos hτ j
  have hsum_eq : (∑ i ∈ Finset.Iic j, (ENNReal.ofReal (τ i))⁻¹) =
      ENNReal.ofReal (∑ i ∈ Finset.Iic j, (τ i)⁻¹) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ inv_nonneg.2 (hτ i).le)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← ENNReal.ofReal_inv_of_pos (hτ i)]
  have harg_eq : ENNReal.ofReal S + ((j.1 : ℝ≥0∞) + 1) =
      ENNReal.ofReal (S + ((j.1 : ℝ) + 1)) := by
    rw [ENNReal.ofReal_add hS (by positivity), ENNReal.ofReal_add (Nat.cast_nonneg j.1) zero_le_one,
      ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  rw [hsum_eq, ← ENNReal.ofReal_inv_of_pos hsum_pos, harg_eq,
    ← ENNReal.ofReal_mul (inv_nonneg.2 hsum_pos.le)]

/-- Exact bridge between `equilTime` in `ℝ≥0∞` and `equilTimeReal` in `ℝ` when `0 ≤ S` and
`∀ i, 0 < τ i`. -/
theorem equilTime_ofReal {n : ℕ} (hn : 0 < n) {S : ℝ} (hS : 0 ≤ S) {τ : Fin n → ℝ}
    (hτ : ∀ i : Fin n, 0 < τ i) :
    equilTime hn (ENNReal.ofReal S) (fun i ↦ ENNReal.ofReal (τ i)) =
      ENNReal.ofReal (equilTimeReal hn S τ) := by
  apply le_antisymm
  · obtain ⟨j, hj⟩ := exists_equilTermReal_eq_equilTimeReal hn S τ
    rw [← hj, ← equilTerm_ofReal hS hτ j]
    exact equilTime_le_equilTerm hn _ _ j
  · rw [le_equilTime_iff]
    intro j
    rw [equilTerm_ofReal hS hτ j]
    exact ENNReal.ofReal_le_ofReal (equilTimeReal_le_equilTermReal hn S τ j)

end EquilibriumTime

/-! ### Large-dataset assumption $m \ge n \log n$ -/

section LargeDataset

/-- Large-dataset regime `n * log n ≤ m` avoiding coupon-collector logarithmic overhead. -/
def IsLargeDataset (m n : ℕ) : Prop := (n : ℝ) * Real.log (n : ℝ) ≤ (m : ℝ)

/-- Defining condition for `IsLargeDataset`. -/
theorem isLargeDataset_def (m n : ℕ) :
    IsLargeDataset m n = ((n : ℝ) * Real.log (n : ℝ) ≤ (m : ℝ)) := by rfl

@[simp, grind =]
theorem isLargeDataset_iff {m n : ℕ} :
    IsLargeDataset m n ↔ (n : ℝ) * Real.log (n : ℝ) ≤ (m : ℝ) := by exact Iff.rfl

/-- Under `IsLargeDataset m n`, `(min m n) * log (min m n) ≤ m`. -/
theorem min_mul_log_min_le_of_isLargeDataset {m n : ℕ} (h : IsLargeDataset m n) :
    ((min m n : ℕ) : ℝ) * Real.log ((min m n : ℕ) : ℝ) ≤ (m : ℝ) := by
  have hlog : (n : ℝ) * Real.log (n : ℝ) ≤ (m : ℝ) := h
  rcases le_total m n with hmn | hnm
  · rw [Nat.min_eq_left hmn]
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
    · simp
    · by_cases hn3 : 3 ≤ n
      · have hlog1 : 1 < Real.log (n : ℝ) := by
          rw [Real.lt_log_iff_exp_lt (by positivity)]
          linarith [Real.exp_one_lt_d9, (show (3 : ℝ) ≤ n by exact_mod_cast hn3)]
        have hgt : (n : ℝ) < (n : ℝ) * Real.log (n : ℝ) :=
          lt_mul_of_one_lt_right (by positivity) hlog1
        linarith [show (m : ℝ) ≤ n by exact_mod_cast hmn]
      · have hn_cases : n = 1 ∨ n = 2 := by omega
        rcases hn_cases with rfl | rfl
        · have hm1 : m = 1 := by omega
          subst hm1; simp
        · have hm_cases : m = 1 ∨ m = 2 := by omega
          rcases hm_cases with rfl | rfl
          · simp
          · simpa using hlog
  · rw [Nat.min_eq_right hnm]
    exact hlog

end LargeDataset

/-! ### Product-sum inequality, simple upper bounds, and asymptotic straggler limit -/

section UsefulInequalities

private lemma fin_Iic_zero {n : ℕ} (hn : 0 < n) :
    Finset.Iic (⟨0, hn⟩ : Fin n) = {⟨0, hn⟩} := by
  ext i
  simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]
  omega

/-- Prefix sum invariance under order-preserving `Fin` embedding. -/
theorem sum_Iic_prefix {m n : ℕ} {M : Type*} [AddCommMonoid M] (hmn : m ≤ n)
    (f : Fin n → M) (j : Fin m) :
    (∑ i ∈ Finset.Iic (⟨j.1, j.2.trans_le hmn⟩ : Fin n), f i) =
      ∑ i ∈ Finset.Iic j, f ⟨i.1, i.2.trans_le hmn⟩ := by
  let emb : Fin m ↪ Fin n := ⟨fun i ↦ ⟨i.1, i.2.trans_le hmn⟩, fun a b h ↦ by
    simpa [Fin.ext_iff] using h⟩
  have himg : (Finset.Iic j).map emb = Finset.Iic (⟨j.1, j.2.trans_le hmn⟩ : Fin n) := by
    ext x
    simp only [Finset.mem_map, Finset.mem_Iic, Fin.le_def, emb]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hx
      exact ⟨⟨x.1, lt_of_le_of_lt hx j.2⟩, hx, Fin.ext rfl⟩
  rw [← himg, Finset.sum_map]
  rfl

/-- For any sequence `q : Fin n → ℝ` taking values in `[0, 1]`,
`1 - ∑ i, q i ≤ ∏ i, (1 - q i)`. -/
theorem one_sub_sum_le_prod_one_sub {n : ℕ} {q : Fin n → ℝ}
    (hq0 : ∀ i : Fin n, 0 ≤ q i) (hq1 : ∀ i : Fin n, q i ≤ 1) :
    1 - ∑ i : Fin n, q i ≤ ∏ i : Fin n, (1 - q i) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
    have hprev := ih (fun i ↦ hq0 i.castSucc) (fun i ↦ hq1 i.castSucc)
    have hlast0 : 0 ≤ q (Fin.last k) := hq0 (Fin.last k)
    have hlast1 : 0 ≤ 1 - q (Fin.last k) := sub_nonneg.2 (hq1 (Fin.last k))
    have hsum0 : 0 ≤ ∑ i : Fin k, q i.castSucc := Finset.sum_nonneg fun i _ ↦ hq0 i.castSucc
    calc 1 - (∑ i : Fin k, q i.castSucc + q (Fin.last k))
        ≤ (1 - ∑ i : Fin k, q i.castSucc) * (1 - q (Fin.last k)) := by nlinarith
      _ ≤ (∏ i : Fin k, (1 - q i.castSucc)) * (1 - q (Fin.last k)) :=
          mul_le_mul_of_nonneg_right hprev hlast1

/-- Equal-allocation ("Soviet") upper bound on equilibrium time:
`equilTime hn (ENNReal.ofReal S) τ ≤ 2 * τ (n - 1) * max (ENNReal.ofReal S / n) 1` whenever `τ`
is monotone. -/
theorem equilTime_le_two_mul_last_mul_max {n : ℕ} (hn : 0 < n) (S : ℝ)
    {τ : Fin n → ℝ≥0∞} (hmono : Monotone τ) :
    equilTime hn (ENNReal.ofReal S) τ ≤
      2 * τ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ * max (ENNReal.ofReal S / (n : ℝ≥0∞)) 1 := by
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  refine (equilTime_le_equilTerm hn (ENNReal.ofReal S) τ last).trans ?_
  rw [equilTerm_apply]
  have hIic : Finset.Iic last = Finset.univ := by
    ext i; simp only [Finset.mem_Iic, Finset.mem_univ, iff_true, Fin.le_def, last]
    omega
  have hlast_add : ((last.1 : ℝ≥0∞) + 1) = (n : ℝ≥0∞) := by
    have : last.1 + 1 = n := Nat.sub_add_cancel hn
    exact_mod_cast this
  rw [hIic, hlast_add]
  have hn_ne : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hn_top : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
  rcases eq_or_ne (τ last) ⊤ with htop | hntop
  · rw [htop]
    have hmax_pos : (1 : ℝ≥0∞) ≤ max (ENNReal.ofReal S / (n : ℝ≥0∞)) 1 := le_max_right _ _
    have hmul_top : (2 : ℝ≥0∞) * ⊤ * max (ENNReal.ofReal S / (n : ℝ≥0∞)) 1 = ⊤ := by
      rw [ENNReal.mul_top (by norm_num), ENNReal.top_mul (ne_of_gt (zero_lt_one.trans_le hmax_pos))]
    rw [hmul_top]; exact le_top
  · rcases eq_or_ne (τ last) 0 with hzero | hnzero
    · have h0 : τ ⟨0, hn⟩ = 0 :=
        le_antisymm ((hmono (Fin.le_def.2 (Nat.zero_le _))).trans_eq hzero) zero_le
      have hsum_top : (∑ i : Fin n, (τ i)⁻¹) = ⊤ := by
        rw [ENNReal.sum_eq_top]
        exact ⟨⟨0, hn⟩, Finset.mem_univ _, by simp [h0]⟩
      rw [hsum_top, ENNReal.inv_top, zero_mul]; exact zero_le
    · have hsum_ge : (n : ℝ≥0∞) * (τ last)⁻¹ ≤ ∑ i : Fin n, (τ i)⁻¹ := by
        calc (n : ℝ≥0∞) * (τ last)⁻¹
            = ∑ _i : Fin n, (τ last)⁻¹ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ ∑ i : Fin n, (τ i)⁻¹ :=
              Finset.sum_le_sum fun i _ ↦ ENNReal.inv_le_inv.2
                (hmono (Fin.le_def.2 (by dsimp [last]; omega)))
      have hinv_le : (∑ i : Fin n, (τ i)⁻¹)⁻¹ ≤ τ last / (n : ℝ≥0∞) := by
        calc (∑ i : Fin n, (τ i)⁻¹)⁻¹
            ≤ ((n : ℝ≥0∞) * (τ last)⁻¹)⁻¹ := ENNReal.inv_le_inv.2 hsum_ge
          _ = (n : ℝ≥0∞)⁻¹ * ((τ last)⁻¹)⁻¹ :=
              ENNReal.mul_inv (Or.inl hn_ne) (Or.inl hn_top)
          _ = τ last / (n : ℝ≥0∞) := by rw [inv_inv, div_eq_mul_inv, mul_comm]
      have hdist : (n : ℝ≥0∞)⁻¹ * (ENNReal.ofReal S + (n : ℝ≥0∞)) =
          ENNReal.ofReal S / (n : ℝ≥0∞) + 1 := by
        rw [mul_add, ENNReal.inv_mul_cancel hn_ne hn_top, div_eq_mul_inv, mul_comm]
      calc (∑ i : Fin n, (τ i)⁻¹)⁻¹ * (ENNReal.ofReal S + (n : ℝ≥0∞))
          ≤ (τ last / (n : ℝ≥0∞)) * (ENNReal.ofReal S + (n : ℝ≥0∞)) := by gcongr
        _ = τ last * ((n : ℝ≥0∞)⁻¹ * (ENNReal.ofReal S + (n : ℝ≥0∞))) := by
            rw [div_eq_mul_inv, mul_assoc]
        _ = τ last * (ENNReal.ofReal S / (n : ℝ≥0∞) + 1) := by rw [hdist]
        _ ≤ τ last * (2 * max (ENNReal.ofReal S / (n : ℝ≥0∞)) 1) := by
            have h2 : ENNReal.ofReal S / (n : ℝ≥0∞) + 1 ≤
                2 * max (ENNReal.ofReal S / (n : ℝ≥0∞)) 1 := by
              rw [two_mul]
              exact add_le_add (le_max_left _ _) (le_max_right _ _)
            gcongr
        _ = 2 * τ last * max (ENNReal.ofReal S / (n : ℝ≥0∞)) 1 := by ring

/-- Single-worker ("Hero") upper bound on equilibrium time:
`equilTime hn (ENNReal.ofReal S) τ ≤ 2 * τ 0 * max (ENNReal.ofReal S) 1`. -/
theorem equilTime_le_two_mul_first_mul_max {n : ℕ} (hn : 0 < n) (S : ℝ)
    (τ : Fin n → ℝ≥0∞) :
    equilTime hn (ENNReal.ofReal S) τ ≤ 2 * τ ⟨0, hn⟩ * max (ENNReal.ofReal S) 1 := by
  refine (equilTime_le_equilTerm hn (ENNReal.ofReal S) τ ⟨0, hn⟩).trans ?_
  rw [equilTerm_apply, fin_Iic_zero hn, Finset.sum_singleton, inv_inv, Nat.cast_zero, zero_add]
  have h2 : ENNReal.ofReal S + 1 ≤ 2 * max (ENNReal.ofReal S) 1 := by
    rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _)
  calc τ ⟨0, hn⟩ * (ENNReal.ofReal S + 1)
      ≤ τ ⟨0, hn⟩ * (2 * max (ENNReal.ofReal S) 1) := by gcongr
    _ = 2 * τ ⟨0, hn⟩ * max (ENNReal.ofReal S) 1 := by ring

/-- Exact formula for `equilTime` when all `n` workers have equal finite bound `τ₀ : ℝ≥0`. -/
theorem equilTime_const {n : ℕ} (hn : 0 < n) (S : ℝ) (τ₀ : ℝ≥0) :
    equilTime hn (ENNReal.ofReal S) (fun _ : Fin n ↦ (τ₀ : ℝ≥0∞)) =
      (τ₀ : ℝ≥0∞) * (ENNReal.ofReal S / (n : ℝ≥0∞) + 1) := by
  have hterm : ∀ j : Fin n,
      equilTerm (ENNReal.ofReal S) (fun _ : Fin n ↦ (τ₀ : ℝ≥0∞)) j =
        (τ₀ : ℝ≥0∞) * (ENNReal.ofReal S / ((j.1 : ℝ≥0∞) + 1) + 1) := by
    intro j
    have hcard : (Finset.Iic j).card = j.1 + 1 := Fin.card_Iic j
    have hj_ne : ((j.1 : ℝ≥0∞) + 1) ≠ 0 := by positivity
    have hj_top : ((j.1 : ℝ≥0∞) + 1) ≠ ⊤ :=
      ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top _, ENNReal.one_ne_top⟩
    rw [equilTerm_apply, Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    rcases eq_or_ne τ₀ 0 with rfl | hτ₀
    · simp [ENNReal.mul_top hj_ne]
    · rw [ENNReal.mul_inv (Or.inl hj_ne) (Or.inl hj_top), inv_inv, mul_comm ((j.1 : ℝ≥0∞) + 1)⁻¹,
        mul_assoc, mul_add, ENNReal.inv_mul_cancel hj_ne hj_top, div_eq_mul_inv,
        mul_comm ((j.1 : ℝ≥0∞) + 1)⁻¹]
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hlast_val : ((last.1 : ℝ≥0∞) + 1) = (n : ℝ≥0∞) := by
    have : last.1 + 1 = n := Nat.sub_add_cancel hn
    exact_mod_cast this
  apply le_antisymm
  · refine (equilTime_le_equilTerm hn _ _ last).trans ?_
    rw [hterm last, hlast_val]
  · rw [le_equilTime_iff]
    intro j
    rw [hterm j]
    have hdiv : ENNReal.ofReal S / (n : ℝ≥0∞) ≤ ENNReal.ofReal S / ((j.1 : ℝ≥0∞) + 1) := by
      refine ENNReal.div_le_div_left ?_ _
      have hle : j.1 + 1 ≤ n := j.2
      exact_mod_cast hle
    gcongr

/-- Asymptotic straggler robustness: when the first `n - 1` workers have speed `τ₀ : ℝ≥0` and
the `n`-th worker's bound `t` tends to `⊤`, `equilTime` converges to the `(n - 1)`-worker
equilibrium time `τ₀ * (S / (n - 1) + 1)`. -/
theorem tendsto_equilTime_last_top {n : ℕ} (hn : 2 ≤ n) (S : ℝ) (τ₀ : ℝ≥0) :
    Tendsto
      (fun t : ℝ≥0∞ ↦
        equilTime (by omega : 0 < n) (ENNReal.ofReal S)
          (fun i : Fin n ↦ if i.1 < n - 1 then (τ₀ : ℝ≥0∞) else t))
      (𝓝 ⊤)
      (𝓝 (equilTime (by omega : 0 < n - 1) (ENNReal.ofReal S)
        (fun _ : Fin (n - 1) ↦ (τ₀ : ℝ≥0∞)))) := by
  have hn_pos : 0 < n := by omega
  have hn1_pos : 0 < n - 1 := by omega
  set v : ℝ≥0∞ := equilTime hn1_pos (ENNReal.ofReal S) (fun _ : Fin (n - 1) ↦ (τ₀ : ℝ≥0∞))
  have hv_eq : v = (τ₀ : ℝ≥0∞) * (ENNReal.ofReal S / ((n - 1 : ℕ) : ℝ≥0∞) + 1) :=
    equilTime_const hn1_pos S τ₀
  have hv_lt_top : v < ⊤ := by
    rw [hv_eq]
    refine ENNReal.mul_lt_top ENNReal.coe_lt_top ?_
    refine ENNReal.add_lt_top.2 ⟨?_, ENNReal.one_lt_top⟩
    exact ENNReal.div_lt_top ENNReal.ofReal_ne_top (Nat.cast_ne_zero.2 hn1_pos.ne')
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioi_mem_nhds hv_lt_top] with t ht
  let τt : Fin n → ℝ≥0∞ := fun i ↦ if i.1 < n - 1 then (τ₀ : ℝ≥0∞) else t
  have hprefix : ∀ j : Fin (n - 1),
      equilTerm (ENNReal.ofReal S) τt ⟨j.1, by omega⟩ =
        equilTerm (ENNReal.ofReal S) (fun _ : Fin (n - 1) ↦ (τ₀ : ℝ≥0∞)) j := by
    intro j
    rw [equilTerm_apply, equilTerm_apply]
    congr 2
    rw [sum_Iic_prefix (by omega : n - 1 ≤ n) (fun i ↦ (τt i)⁻¹) j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [τt, i.2]
  apply le_antisymm
  · rw [le_equilTime_iff]
    intro j
    by_cases hj : j.1 < n - 1
    · rw [show j = (⟨j.1, by omega⟩ : Fin n) from rfl, hprefix ⟨j.1, hj⟩]
      exact equilTime_le_equilTerm hn1_pos _ _ ⟨j.1, hj⟩
    · have hjeq : j = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; have := j.2; omega)
      rw [hjeq]
      rcases eq_or_ne τ₀ 0 with rfl | hτ₀
      · simp [hv_eq]
      · have ht_ge : v ≤ t := le_of_lt ht
        have hIic_split : (∑ i ∈ Finset.Iic (⟨n - 1, by omega⟩ : Fin n), (τt i)⁻¹) =
            ((n - 1 : ℕ) : ℝ≥0∞) * ((τ₀ : ℝ≥0∞))⁻¹ + t⁻¹ := by
          have huniv : Finset.Iic (⟨n - 1, by omega⟩ : Fin n) = Finset.univ := by
            ext i; simp only [Finset.mem_Iic, Finset.mem_univ, iff_true, Fin.le_def]; omega
          obtain ⟨m', rfl⟩ : ∃ m', n = m' + 1 := ⟨n - 1, by omega⟩
          rw [huniv, Fin.sum_univ_castSucc]
          simp only [Nat.add_sub_cancel, τt, Fin.val_castSucc, Fin.is_lt, ↓reduceIte,
            Fin.val_last, lt_self_iff_false, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
        rw [equilTerm_apply, hIic_split]
        have hn1_ne : ((n - 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hn1_pos.ne'
        have hn1_top : ((n - 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
        have hτ_ne : (τ₀ : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hτ₀
        have hτ_top : (τ₀ : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
        have hden_pos : 0 < ((n - 1 : ℕ) : ℝ≥0∞) * ((τ₀ : ℝ≥0∞))⁻¹ + t⁻¹ :=
          lt_of_lt_of_le (ENNReal.mul_pos hn1_ne (ENNReal.inv_ne_zero.2 hτ_top)) le_self_add
        have hden_ne : ((n - 1 : ℕ) : ℝ≥0∞) * ((τ₀ : ℝ≥0∞))⁻¹ + t⁻¹ ≠ 0 := hden_pos.ne'
        have hden_top : ((n - 1 : ℕ) : ℝ≥0∞) * ((τ₀ : ℝ≥0∞))⁻¹ + t⁻¹ ≠ ⊤ := by
          refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hn1_top (ENNReal.inv_ne_top.2 hτ_ne), ?_⟩
          have hv_pos : 0 < v := by
            rw [hv_eq]
            exact ENNReal.mul_pos hτ_ne (ne_of_gt (by positivity))
          exact ENNReal.inv_ne_top.2 (hv_pos.trans ht).ne'
        have hmul_le : (((n - 1 : ℕ) : ℝ≥0∞) * ((τ₀ : ℝ≥0∞))⁻¹ + t⁻¹) * v ≤
            ENNReal.ofReal S + (((n - 1 : ℕ) : ℝ≥0∞) + 1) := by
          rw [add_mul]
          have h1 : ((n - 1 : ℕ) : ℝ≥0∞) * ((τ₀ : ℝ≥0∞))⁻¹ * v =
              ENNReal.ofReal S + ((n - 1 : ℕ) : ℝ≥0∞) := by
            calc ((n - 1 : ℕ) : ℝ≥0∞) * ((τ₀ : ℝ≥0∞))⁻¹ * v
                = ((n - 1 : ℕ) : ℝ≥0∞) * (((τ₀ : ℝ≥0∞))⁻¹ * (τ₀ : ℝ≥0∞)) *
                    (ENNReal.ofReal S / ((n - 1 : ℕ) : ℝ≥0∞) + 1) := by rw [hv_eq]; ring
              _ = ((n - 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal S / ((n - 1 : ℕ) : ℝ≥0∞) + 1) := by
                  rw [ENNReal.inv_mul_cancel hτ_ne hτ_top, mul_one]
              _ = ((n - 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal S * ((n - 1 : ℕ) : ℝ≥0∞)⁻¹) +
                    ((n - 1 : ℕ) : ℝ≥0∞) := by rw [mul_add, mul_one, div_eq_mul_inv]
              _ = ENNReal.ofReal S * (((n - 1 : ℕ) : ℝ≥0∞) * ((n - 1 : ℕ) : ℝ≥0∞)⁻¹) +
                    ((n - 1 : ℕ) : ℝ≥0∞) := by ring
              _ = ENNReal.ofReal S + ((n - 1 : ℕ) : ℝ≥0∞) := by
                  rw [ENNReal.mul_inv_cancel hn1_ne hn1_top, mul_one]
          have h2 : t⁻¹ * v ≤ 1 := by
            rcases eq_or_ne t ⊤ with rfl | ht_top
            · simp
            · have ht_ne : t ≠ 0 := ne_of_gt (zero_le.trans_lt ht)
              calc t⁻¹ * v ≤ t⁻¹ * t := by gcongr
                _ = 1 := ENNReal.inv_mul_cancel ht_ne ht_top
          rw [h1, add_assoc]
          gcongr
        calc v = ((((n - 1 : ℕ) : ℝ≥0∞) * ((τ₀ : ℝ≥0∞))⁻¹ + t⁻¹)⁻¹ *
              (((n - 1 : ℕ) : ℝ≥0∞) * ((τ₀ : ℝ≥0∞))⁻¹ + t⁻¹)) * v := by
              rw [ENNReal.inv_mul_cancel hden_ne hden_top, one_mul]
          _ = (((n - 1 : ℕ) : ℝ≥0∞) * ((τ₀ : ℝ≥0∞))⁻¹ + t⁻¹)⁻¹ *
              ((((n - 1 : ℕ) : ℝ≥0∞) * ((τ₀ : ℝ≥0∞))⁻¹ + t⁻¹) * v) := by rw [mul_assoc]
          _ ≤ (((n - 1 : ℕ) : ℝ≥0∞) * ((τ₀ : ℝ≥0∞))⁻¹ + t⁻¹)⁻¹ *
              (ENNReal.ofReal S + (((n - 1 : ℕ) : ℝ≥0∞) + 1)) := by gcongr
  · obtain ⟨j, hj⟩ :=
      exists_equilTerm_eq_equilTime hn1_pos (ENNReal.ofReal S) (fun _ : Fin (n - 1) ↦ (τ₀ : ℝ≥0∞))
    rw [show v = equilTerm (ENNReal.ofReal S) (fun _ : Fin (n - 1) ↦ (τ₀ : ℝ≥0∞)) j from hj.symm,
      ← hprefix j]
    exact equilTime_le_equilTerm hn_pos _ _ ⟨j.1, by omega⟩

/-- The equal-allocation ("Soviet") upper bound `2 * τ_n * max (S / n, 1)` diverges to `⊤` as
`τ_n → ⊤`. -/
theorem tendsto_sovietBound_last_top {n : ℕ} (S : ℝ) :
    Tendsto (fun t : ℝ≥0∞ ↦ 2 * t * max (ENNReal.ofReal S / (n : ℝ≥0∞)) 1) (𝓝 ⊤) (𝓝 ⊤) := by
  rw [ENNReal.tendsto_nhds_top_iff_nnreal]
  intro y
  filter_upwards [Ioi_mem_nhds (ENNReal.coe_lt_top (r := y))] with t ht
  have h1 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have h2 : (1 : ℝ≥0∞) ≤ max (ENNReal.ofReal S / (n : ℝ≥0∞)) 1 := le_max_right _ _
  calc (y : ℝ≥0∞) < t := ht
    _ = 1 * t * 1 := by simp
    _ ≤ 2 * t * max (ENNReal.ofReal S / (n : ℝ≥0∞)) 1 := by gcongr

end UsefulInequalities

end Papers.arxiv_2405_15545
