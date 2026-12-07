module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hedy Attouch, Jalal Fadili, and Vyacheslav
   Kungurtsev, "The stochastic Ravine accelerated gradient method with general extrapolation
   coefficients", arXiv:2403.04860 (v2), https://arxiv.org/abs/2403.04860. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2403_04860.AlgorithmEquivalence
public import Papers.arxiv_2403_04860.FilteredMartingale
public import Papers.arxiv_2403_04860.SmoothConvex

import Mathlib.Order.Interval.Finset.Nat
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Extrapolation Weight Sequences, Noise Conditions, and Canonical Filtrations (`arxiv-2403.04860`)

Core definitions and foundational properties for the extrapolation weight sequence
`t_k = 1 + ∑_{i=k}^∞ ∏_{j=k}^i α_j`, its inverse recurrence `α_k = (t_k - 1) / t_{k+1}`,
deterministic weight conditions `(K_0)`, `(K_1)`, `(K_1^+)` (together with thresholded variants
starting at `K₀ ≥ 1`), stochastic martingale-difference noise conditions `(K_2)` and `(K_2^+)`,
`L²`/adaptedness propagation for `(SNAG)` and `(SRAG)`, and the canonical filtrations of `(SNAG)`
and `(SRAG)` from Section 4.1 of Hedy Attouch, Jalal Fadili, and Vyacheslav Kungurtsev, *"The
stochastic Ravine accelerated gradient method with general extrapolation coefficients"*
(`arXiv:2403.04860v2`).

## Main declarations

- `Papers.«arxiv-2403.04860».extrapWeight`,
  `Papers.«arxiv-2403.04860».extrapWeight_eq_one_add_mul`,
  `Papers.«arxiv-2403.04860».alpha_eq_extrapWeight_sub_one_div`: extrapolation weight sequence
  `t_k` and inverse relation `α_k = (t_k - 1) / t_{k+1}`.
- `Papers.«arxiv-2403.04860».SatisfiesK0`, `Papers.«arxiv-2403.04860».SatisfiesK1`,
  `Papers.«arxiv-2403.04860».SatisfiesK1Plus` (and `From` threshold variants): deterministic
  parameter conditions `(K_0)`, `(K_1)`, and `(K_1^+)`.
- `Papers.«arxiv-2403.04860».extrapWeight_succ_le_add_one`,
  `Papers.«arxiv-2403.04860».extrapWeight_succ_le_two_mul`: growth bounds `t_{k+1} ≤ t_k + 1` and
  `t_{k+1} ≤ 2 * t_k`.
- `Papers.«arxiv-2403.04860».condNoiseVar`, `Papers.«arxiv-2403.04860».condNoiseStd`,
  `Papers.«arxiv-2403.04860».IsMartingaleDiffNoise`,
  `Papers.«arxiv-2403.04860».SatisfiesK2`, `Papers.«arxiv-2403.04860».SatisfiesK2Plus`,
  `Papers.«arxiv-2403.04860».SatisfiesK2From`, `Papers.«arxiv-2403.04860».SatisfiesK2PlusFrom`:
  conditional noise variance `σ_k^2` and conditions `(K_2)` and `(K_2^+)` (including thresholded
  `From` forms starting at `K₀`).
- `Papers.«arxiv-2403.04860».snagCanonicalFiltration`,
  `Papers.«arxiv-2403.04860».sragCanonicalFiltration`,
  `Papers.«arxiv-2403.04860».sragCanonicalFiltration_eq`,
  `Papers.«arxiv-2403.04860».stronglyAdapted_snagCanonicalFiltration`,
  `Papers.«arxiv-2403.04860».stronglyAdapted_sragIterY_sragCanonicalFiltration`: canonical
  filtrations, equality under the Ravine–Nesterov correspondence, and adaptedness/measurability.

## Source correspondence

From `main.tex` (`arXiv:2403.04860v2`):
- Weight sequence `t_k` and inverse transform (`\label{def:tk}`, `\label{inverse_tk}`,
  lines 795–803): `Papers.«arxiv-2403.04860».extrapWeight`,
  `Papers.«arxiv-2403.04860».extrapWeight_eq_one_add_mul`,
  `Papers.«arxiv-2403.04860».alpha_eq_extrapWeight_sub_one_div`.
- Canonical filtrations (lines 815–820, 1135):
  `Papers.«arxiv-2403.04860».snagCanonicalFiltration`,
  `Papers.«arxiv-2403.04860».sragCanonicalFiltration`,
  `Papers.«arxiv-2403.04860».sragCanonicalFiltration_eq`.
- Conditions `(K_0)`, `(K_1)`, `(K_1^+)`, `(K_2)`, `(K_2^+)` (`\label{eq:K0}`, `\label{eq:K1}`,
  `\label{eq:K1+}`, `\label{eq:K2}`, `\label{eq:K2+}`, lines 835–875):
  `Papers.«arxiv-2403.04860».SatisfiesK0`, `Papers.«arxiv-2403.04860».SatisfiesK1`,
  `Papers.«arxiv-2403.04860».SatisfiesK1Plus`, `Papers.«arxiv-2403.04860».SatisfiesK2`,
  `Papers.«arxiv-2403.04860».SatisfiesK2Plus`,
  `Papers.«arxiv-2403.04860».SatisfiesK2From`, `Papers.«arxiv-2403.04860».SatisfiesK2PlusFrom`.

-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace

namespace Papers.arxiv_2403_04860

/-! ### 1. Extrapolation weight sequence `t_k` and conditions `(K_0)`, `(K_1)`, `(K_1^+)` -/

section DeterministicWeights

/-- Extrapolation weight sequence `t_k = 1 + ∑_{i=k}^∞ ∏_{j=k}^i α_j` for `k ≥ 1`, normalized to
`1` at `k = 0`. -/
def extrapWeight (α : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 1 else 1 + ∑' m : ℕ, ∏ j ∈ Finset.Icc k (k + m), α j

/-- Definitional unfolding of `extrapWeight`. -/
theorem extrapWeight_def (α : ℕ → ℝ) (k : ℕ) :
    extrapWeight α k =
      if k = 0 then 1 else 1 + ∑' m : ℕ, ∏ j ∈ Finset.Icc k (k + m), α j := by
  rfl

@[simp, grind =]
theorem extrapWeight_zero (α : ℕ → ℝ) : extrapWeight α 0 = 1 := by
  simp [extrapWeight]

/-- Series formula for `extrapWeight α k` when `k ≥ 1`. -/
theorem extrapWeight_of_one_le (α : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    extrapWeight α k = 1 + ∑' m : ℕ, ∏ j ∈ Finset.Icc k (k + m), α j := by
  have hk0 : k ≠ 0 := by omega
  simp [extrapWeight, hk0]

@[simp, grind =]
theorem extrapWeight_succ (α : ℕ → ℝ) (k : ℕ) :
    extrapWeight α (k + 1) =
      1 + ∑' m : ℕ, ∏ j ∈ Finset.Icc (k + 1) (k + 1 + m), α j :=
  extrapWeight_of_one_le α (Nat.le_add_left 1 k)

private lemma prod_Icc_succ_step (α : ℕ → ℝ) (k n : ℕ) :
    (∏ j ∈ Finset.Icc k (k + (n + 1)), α j) =
      α k * ∏ j ∈ Finset.Icc (k + 1) (k + 1 + n), α j := by
  have hset : Finset.Icc k (k + (n + 1)) = insert k (Finset.Icc (k + 1) (k + 1 + n)) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hmem : k ∉ Finset.Icc (k + 1) (k + 1 + n) := by simp
  rw [hset, Finset.prod_insert hmem]

/-- Backward propagation of product-series summability from `k + 1` to `k`. -/
theorem summable_prod_Icc_of_succ {α : ℕ → ℝ} {k : ℕ}
    (hsum : Summable fun m : ℕ ↦ ∏ j ∈ Finset.Icc (k + 1) (k + 1 + m), α j) :
    Summable fun m : ℕ ↦ ∏ j ∈ Finset.Icc k (k + m), α j := by
  rw [← summable_nat_add_iff 1]
  have heq : (fun n : ℕ ↦ ∏ j ∈ Finset.Icc k (k + (n + 1)), α j) =
      fun n : ℕ ↦ α k * ∏ j ∈ Finset.Icc (k + 1) (k + 1 + n), α j :=
    funext (prod_Icc_succ_step α k)
  rw [heq]
  exact hsum.mul_left (α k)

/-- Backward propagation of product-series summability from any `K₀` down to `k ≤ K₀`. -/
theorem summable_prod_Icc_of_le {α : ℕ → ℝ} {k K₀ : ℕ} (hle : k ≤ K₀)
    (hsum : Summable fun m : ℕ ↦ ∏ j ∈ Finset.Icc K₀ (K₀ + m), α j) :
    Summable fun m : ℕ ↦ ∏ j ∈ Finset.Icc k (k + m), α j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d generalizing k with
  | zero => simpa using hsum
  | succ d ih =>
    have hstep : Summable fun m : ℕ ↦ ∏ j ∈ Finset.Icc (k + 1) (k + 1 + m), α j := by
      have hk_eq : k + (d + 1) = (k + 1) + d := by omega
      exact ih (Nat.le_add_right (k + 1) d) (hk_eq ▸ hsum)
    exact summable_prod_Icc_of_succ hstep

/-- Recurrence `extrapWeight α k = 1 + α k * extrapWeight α (k + 1)` for `k ≥ 1` whenever the
`k + 1` product series is summable. -/
theorem extrapWeight_eq_one_add_mul {α : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hsum : Summable fun m : ℕ ↦ ∏ j ∈ Finset.Icc (k + 1) (k + 1 + m), α j) :
    extrapWeight α k = 1 + α k * extrapWeight α (k + 1) := by
  have hsum_k : Summable fun m : ℕ ↦ ∏ j ∈ Finset.Icc k (k + m), α j :=
    summable_prod_Icc_of_succ hsum
  rw [extrapWeight_of_one_le α hk, extrapWeight_succ, hsum_k.tsum_eq_zero_add]
  have h0 : (∏ j ∈ Finset.Icc k (k + 0), α j) = α k := by simp
  have htail : (∑' n : ℕ, ∏ j ∈ Finset.Icc k (k + (n + 1)), α j) =
      α k * ∑' n : ℕ, ∏ j ∈ Finset.Icc (k + 1) (k + 1 + n), α j := by
    simp_rw [prod_Icc_succ_step α k]
    exact tsum_mul_left
  rw [h0, htail]
  ring

/-- Shifted recurrence `extrapWeight α k - 1 = α k * extrapWeight α (k + 1)` for `k ≥ 1`. -/
theorem extrapWeight_sub_one_eq_mul {α : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hsum : Summable fun m : ℕ ↦ ∏ j ∈ Finset.Icc (k + 1) (k + 1 + m), α j) :
    extrapWeight α k - 1 = α k * extrapWeight α (k + 1) := by
  linarith [extrapWeight_eq_one_add_mul hk hsum]

/-- Inverse transform `α k = (extrapWeight α k - 1) / extrapWeight α (k + 1)` for `k ≥ 1` when
`extrapWeight α (k + 1) ≠ 0`. -/
theorem alpha_eq_extrapWeight_sub_one_div {α : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hsum : Summable fun m : ℕ ↦ ∏ j ∈ Finset.Icc (k + 1) (k + 1 + m), α j)
    (hne : extrapWeight α (k + 1) ≠ 0) :
    α k = (extrapWeight α k - 1) / extrapWeight α (k + 1) := by
  rw [extrapWeight_sub_one_eq_mul hk hsum, mul_div_cancel_right₀ _ hne]

/-- Lower bound `1 ≤ extrapWeight α k` when `α j ≥ 0` for all `j ≥ k`. -/
theorem one_le_extrapWeight_of_nonneg {α : ℕ → ℝ} {k : ℕ}
    (hnn : ∀ j ≥ k, 0 ≤ α j) : 1 ≤ extrapWeight α k := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    rw [extrapWeight_of_one_le α hk1]
    have htsum : 0 ≤ ∑' m : ℕ, ∏ j ∈ Finset.Icc k (k + m), α j :=
      tsum_nonneg fun m ↦ Finset.prod_nonneg fun j hj ↦ hnn j (Finset.mem_Icc.mp hj).1
    linarith

/-- Condition `(K_0)` starting at threshold `K₀`: product-series summability for all `k ≥ K₀`. -/
def SatisfiesK0From (K₀ : ℕ) (α : ℕ → ℝ) : Prop :=
  ∀ k ≥ K₀, Summable fun m : ℕ ↦ ∏ j ∈ Finset.Icc k (k + m), α j

theorem satisfiesK0From_def (K₀ : ℕ) (α : ℕ → ℝ) :
    SatisfiesK0From K₀ α = ∀ k ≥ K₀, Summable fun m : ℕ ↦ ∏ j ∈ Finset.Icc k (k + m), α j := by
  rfl

@[simp, grind =]
theorem satisfiesK0From_iff {K₀ : ℕ} {α : ℕ → ℝ} :
    SatisfiesK0From K₀ α ↔ ∀ k ≥ K₀, Summable fun m : ℕ ↦ ∏ j ∈ Finset.Icc k (k + m), α j := by
  rfl

/-- Condition `(K_0)`: for every `k ≥ 1`, `∑_{i=k}^∞ ∏_{j=k}^i α_j < ∞`. -/
def SatisfiesK0 (α : ℕ → ℝ) : Prop :=
  SatisfiesK0From 1 α

theorem satisfiesK0_def (α : ℕ → ℝ) :
    SatisfiesK0 α = ∀ k ≥ 1, Summable fun m : ℕ ↦ ∏ j ∈ Finset.Icc k (k + m), α j := by
  rfl

@[simp, grind =]
theorem satisfiesK0_iff {α : ℕ → ℝ} :
    SatisfiesK0 α ↔ ∀ k ≥ 1, Summable fun m : ℕ ↦ ∏ j ∈ Finset.Icc k (k + m), α j := by
  rfl

/-- Product-series summability from any threshold `K₀ ≥ 1` extends to `SatisfiesK0 α` for all
`k ≥ 1`. -/
theorem SatisfiesK0From.satisfiesK0 {K₀ : ℕ} {α : ℕ → ℝ} (hK : SatisfiesK0From K₀ α) :
    SatisfiesK0 α := by
  intro k hk
  rcases le_or_gt K₀ k with hge | hlt
  · exact hK k hge
  · exact summable_prod_Icc_of_le hlt.le (hK K₀ le_rfl)

/-- Condition `(K_1)` starting at threshold `K₀`: `t_{k+1}^2 - t_k^2 ≤ t_{k+1}` for all
`k ≥ K₀`. -/
def SatisfiesK1From (K₀ : ℕ) (α : ℕ → ℝ) : Prop :=
  ∀ k ≥ K₀, extrapWeight α (k + 1) ^ 2 - extrapWeight α k ^ 2 ≤ extrapWeight α (k + 1)

theorem satisfiesK1From_def (K₀ : ℕ) (α : ℕ → ℝ) :
    SatisfiesK1From K₀ α =
      ∀ k ≥ K₀, extrapWeight α (k + 1) ^ 2 - extrapWeight α k ^ 2 ≤ extrapWeight α (k + 1) := by
  rfl

@[simp, grind =]
theorem satisfiesK1From_iff {K₀ : ℕ} {α : ℕ → ℝ} :
    SatisfiesK1From K₀ α ↔
      ∀ k ≥ K₀, extrapWeight α (k + 1) ^ 2 - extrapWeight α k ^ 2 ≤ extrapWeight α (k + 1) := by
  rfl

/-- Condition `(K_1)`: for every `k ≥ 1`, `t_{k+1}^2 - t_k^2 ≤ t_{k+1}`. -/
def SatisfiesK1 (α : ℕ → ℝ) : Prop :=
  SatisfiesK1From 1 α

theorem satisfiesK1_def (α : ℕ → ℝ) :
    SatisfiesK1 α =
      ∀ k ≥ 1, extrapWeight α (k + 1) ^ 2 - extrapWeight α k ^ 2 ≤ extrapWeight α (k + 1) := by
  rfl

@[simp, grind =]
theorem satisfiesK1_iff {α : ℕ → ℝ} :
    SatisfiesK1 α ↔
      ∀ k ≥ 1, extrapWeight α (k + 1) ^ 2 - extrapWeight α k ^ 2 ≤ extrapWeight α (k + 1) := by
  rfl

/-- Strengthened condition `(K_1^+)` starting at threshold `K₀`: `m ∈ [0, 1)` and
`t_{k+1}^2 - t_k^2 ≤ m * t_{k+1}` for all `k ≥ K₀`. -/
def SatisfiesK1PlusFrom (K₀ : ℕ) (m : ℝ) (α : ℕ → ℝ) : Prop :=
  m ∈ Set.Ico 0 1 ∧
    ∀ k ≥ K₀, extrapWeight α (k + 1) ^ 2 - extrapWeight α k ^ 2 ≤ m * extrapWeight α (k + 1)

theorem satisfiesK1PlusFrom_def (K₀ : ℕ) (m : ℝ) (α : ℕ → ℝ) :
    SatisfiesK1PlusFrom K₀ m α =
      (m ∈ Set.Ico 0 1 ∧
        ∀ k ≥ K₀,
          extrapWeight α (k + 1) ^ 2 - extrapWeight α k ^ 2 ≤ m * extrapWeight α (k + 1)) := by
  rfl

@[simp, grind =]
theorem satisfiesK1PlusFrom_iff {K₀ : ℕ} {m : ℝ} {α : ℕ → ℝ} :
    SatisfiesK1PlusFrom K₀ m α ↔
      m ∈ Set.Ico 0 1 ∧
        ∀ k ≥ K₀,
          extrapWeight α (k + 1) ^ 2 - extrapWeight α k ^ 2 ≤ m * extrapWeight α (k + 1) := by
  rfl

/-- Strengthened condition `(K_1^+)`: `m ∈ [0, 1)` and `t_{k+1}^2 - t_k^2 ≤ m * t_{k+1}` for all
`k ≥ 1`. -/
def SatisfiesK1Plus (m : ℝ) (α : ℕ → ℝ) : Prop :=
  SatisfiesK1PlusFrom 1 m α

theorem satisfiesK1Plus_def (m : ℝ) (α : ℕ → ℝ) :
    SatisfiesK1Plus m α =
      (m ∈ Set.Ico 0 1 ∧
        ∀ k ≥ 1,
          extrapWeight α (k + 1) ^ 2 - extrapWeight α k ^ 2 ≤ m * extrapWeight α (k + 1)) := by
  rfl

@[simp, grind =]
theorem satisfiesK1Plus_iff {m : ℝ} {α : ℕ → ℝ} :
    SatisfiesK1Plus m α ↔
      m ∈ Set.Ico 0 1 ∧
        ∀ k ≥ 1,
          extrapWeight α (k + 1) ^ 2 - extrapWeight α k ^ 2 ≤ m * extrapWeight α (k + 1) := by
  rfl

/-- `SatisfiesK1PlusFrom` implies `SatisfiesK1From` whenever `extrapWeight α (k + 1) ≥ 0` for
`k ≥ K₀`. -/
theorem SatisfiesK1PlusFrom.satisfiesK1From {K₀ : ℕ} {m : ℝ} {α : ℕ → ℝ}
    (h : SatisfiesK1PlusFrom K₀ m α) (hnn : ∀ k ≥ K₀, 0 ≤ extrapWeight α (k + 1)) :
    SatisfiesK1From K₀ α := by
  intro k hk
  have hm1 : m ≤ 1 := h.1.2.le
  exact (h.2 k hk).trans (mul_le_of_le_one_left (hnn k hk) hm1)

/-- `SatisfiesK1Plus` implies `SatisfiesK1` whenever `α k ≥ 0` for `k ≥ 1`. -/
theorem SatisfiesK1Plus.satisfiesK1 {m : ℝ} {α : ℕ → ℝ}
    (h : SatisfiesK1Plus m α) (hα : ∀ k ≥ 1, 0 ≤ α k) :
    SatisfiesK1 α :=
  h.satisfiesK1From fun k _ ↦
    (zero_le_one' ℝ).trans (one_le_extrapWeight_of_nonneg fun j hj ↦ hα j (by omega))

/-- Additive step bound: if `0 ≤ t_k` and `t_{k+1}^2 - t_k^2 ≤ t_{k+1}`, then
`t_{k+1} ≤ t_k + 1`. -/
theorem extrapWeight_succ_le_add_one {α : ℕ → ℝ} {k : ℕ}
    (htk : 0 ≤ extrapWeight α k)
    (hk1 : extrapWeight α (k + 1) ^ 2 - extrapWeight α k ^ 2 ≤ extrapWeight α (k + 1)) :
    extrapWeight α (k + 1) ≤ extrapWeight α k + 1 := by
  by_contra hlt
  push Not at hlt
  nlinarith

/-- Doubling bound: if `1 ≤ t_k` and `t_{k+1}^2 - t_k^2 ≤ t_{k+1}`, then
`t_{k+1} ≤ 2 * t_k`. -/
theorem extrapWeight_succ_le_two_mul {α : ℕ → ℝ} {k : ℕ}
    (htk : 1 ≤ extrapWeight α k)
    (hk1 : extrapWeight α (k + 1) ^ 2 - extrapWeight α k ^ 2 ≤ extrapWeight α (k + 1)) :
    extrapWeight α (k + 1) ≤ 2 * extrapWeight α k := by
  linarith [extrapWeight_succ_le_add_one (zero_le_one.trans htk) hk1]

end DeterministicWeights

/-! ### 2. Stochastic noise conditions `(K_2)` and `(K_2^+)` and canonical filtrations -/

section StochasticNoise

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup H]

/-- Conditional error variance `σ_k^2(ω) = μ[fun ω' ↦ ‖e k ω'‖ ^ 2 | ℱ k] ω`. -/
def condNoiseVar (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (e : ℕ → Ω → H) (k : ℕ) (ω : Ω) : ℝ :=
  μ[fun ω' ↦ ‖e k ω'‖ ^ 2 | ℱ k] ω

theorem condNoiseVar_def (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (e : ℕ → Ω → H) (k : ℕ) :
    condNoiseVar ℱ μ e k = μ[fun ω' ↦ ‖e k ω'‖ ^ 2 | ℱ k] := by
  rfl

@[simp, grind =]
theorem condNoiseVar_apply (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (e : ℕ → Ω → H) (k : ℕ) (ω : Ω) :
    condNoiseVar ℱ μ e k ω = μ[fun ω' ↦ ‖e k ω'‖ ^ 2 | ℱ k] ω := by
  rfl

/-- Conditional error standard deviation `σ_k(ω) = √(σ_k^2(ω))`. -/
def condNoiseStd (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (e : ℕ → Ω → H) (k : ℕ) (ω : Ω) : ℝ :=
  Real.sqrt (condNoiseVar ℱ μ e k ω)

theorem condNoiseStd_def (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (e : ℕ → Ω → H) (k : ℕ) (ω : Ω) :
    condNoiseStd ℱ μ e k ω = Real.sqrt (condNoiseVar ℱ μ e k ω) := by
  rfl

@[simp, grind =]
theorem condNoiseStd_apply (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (e : ℕ → Ω → H) (k : ℕ) (ω : Ω) :
    condNoiseStd ℱ μ e k ω = Real.sqrt (condNoiseVar ℱ μ e k ω) := by
  rfl

/-- Strong adaptedness of `condNoiseVar`. -/
theorem stronglyAdapted_condNoiseVar (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (e : ℕ → Ω → H) :
    StronglyAdapted ℱ (condNoiseVar ℱ μ e) :=
  fun _ ↦ stronglyMeasurable_condExp

/-- Strong adaptedness of `condNoiseStd`. -/
theorem stronglyAdapted_condNoiseStd (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (e : ℕ → Ω → H) :
    StronglyAdapted ℱ (condNoiseStd ℱ μ e) :=
  fun k ↦ Real.continuous_sqrt.comp_stronglyMeasurable (stronglyAdapted_condNoiseVar ℱ μ e k)

/-- Almost-everywhere nonnegativity of `condNoiseVar`. -/
theorem condNoiseVar_ae_nonneg (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (e : ℕ → Ω → H) (k : ℕ) :
    0 ≤ᵐ[μ] condNoiseVar ℱ μ e k :=
  condExp_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)

/-- Pointwise nonnegativity of `condNoiseStd`. -/
theorem condNoiseStd_nonneg (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (e : ℕ → Ω → H) (k : ℕ) (ω : Ω) :
    0 ≤ condNoiseStd ℱ μ e k ω :=
  Real.sqrt_nonneg _

/-- Almost-everywhere identity `condNoiseStd ℱ μ e k ω ^ 2 = condNoiseVar ℱ μ e k ω`. -/
theorem sq_condNoiseStd_ae_eq (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (e : ℕ → Ω → H) (k : ℕ) :
    (fun ω ↦ condNoiseStd ℱ μ e k ω ^ 2) =ᵐ[μ] condNoiseVar ℱ μ e k := by
  filter_upwards [condNoiseVar_ae_nonneg ℱ μ e k] with ω hω
  exact Real.sq_sqrt hω

section MartingaleDiff

variable [NormedSpace ℝ H]

/-- Square-integrable martingale-difference gradient noise wrt filtration `ℱ`:
each `e k` is `ℱ (k + 1)`-strongly measurable, lies in `L²(μ)`, and satisfies
`μ[e k | ℱ k] =ᵐ[μ] 0`. -/
def IsMartingaleDiffNoise (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (e : ℕ → Ω → H) : Prop :=
  (∀ k, StronglyMeasurable[ℱ (k + 1)] (e k)) ∧
    (∀ k, MemLp (e k) 2 μ) ∧
    ∀ k, μ[e k | ℱ k] =ᵐ[μ] 0

theorem isMartingaleDiffNoise_def (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (e : ℕ → Ω → H) :
    IsMartingaleDiffNoise ℱ μ e =
      ((∀ k, StronglyMeasurable[ℱ (k + 1)] (e k)) ∧
        (∀ k, MemLp (e k) 2 μ) ∧
        ∀ k, μ[e k | ℱ k] =ᵐ[μ] 0) := by
  rfl

@[simp, grind =]
theorem isMartingaleDiffNoise_iff {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} {e : ℕ → Ω → H} :
    IsMartingaleDiffNoise ℱ μ e ↔
      (∀ k, StronglyMeasurable[ℱ (k + 1)] (e k)) ∧
        (∀ k, MemLp (e k) 2 μ) ∧
        ∀ k, μ[e k | ℱ k] =ᵐ[μ] 0 := by
  rfl

/-- Condition `(K_2)`: martingale-difference noise with
`(s_k * t_k * σ_k)_{k ∈ ℕ} ∈ \ell^2_+(ℱ)`. -/
def SatisfiesK2 (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (s α : ℕ → ℝ) (e : ℕ → Ω → H) : Prop :=
  IsMartingaleDiffNoise ℱ μ e ∧
    IsAdaptedLpSummable ℱ μ 2 (fun k ω ↦ s k * extrapWeight α k * condNoiseStd ℱ μ e k ω)

theorem satisfiesK2_def (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (s α : ℕ → ℝ) (e : ℕ → Ω → H) :
    SatisfiesK2 ℱ μ s α e =
      (IsMartingaleDiffNoise ℱ μ e ∧
        IsAdaptedLpSummable ℱ μ 2 (fun k ω ↦ s k * extrapWeight α k * condNoiseStd ℱ μ e k ω)) := by
  rfl

@[simp, grind =]
theorem satisfiesK2_iff {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} {s α : ℕ → ℝ} {e : ℕ → Ω → H} :
    SatisfiesK2 ℱ μ s α e ↔
      IsMartingaleDiffNoise ℱ μ e ∧
        IsAdaptedLpSummable ℱ μ 2 (fun k ω ↦ s k * extrapWeight α k * condNoiseStd ℱ μ e k ω) := by
  rfl

/-- Strengthened condition `(K_2^+)`: martingale-difference noise with
`(s_k * t_k * σ_k)_{k ∈ ℕ} ∈ \ell^1_+(ℱ)`. -/
def SatisfiesK2Plus (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (s α : ℕ → ℝ) (e : ℕ → Ω → H) : Prop :=
  IsMartingaleDiffNoise ℱ μ e ∧
    IsAdaptedLpSummable ℱ μ 1 (fun k ω ↦ s k * extrapWeight α k * condNoiseStd ℱ μ e k ω)

theorem satisfiesK2Plus_def (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (s α : ℕ → ℝ) (e : ℕ → Ω → H) :
    SatisfiesK2Plus ℱ μ s α e =
      (IsMartingaleDiffNoise ℱ μ e ∧
        IsAdaptedLpSummable ℱ μ 1 (fun k ω ↦ s k * extrapWeight α k * condNoiseStd ℱ μ e k ω)) := by
  rfl

@[simp, grind =]
theorem satisfiesK2Plus_iff {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} {s α : ℕ → ℝ} {e : ℕ → Ω → H} :
    SatisfiesK2Plus ℱ μ s α e ↔
      IsMartingaleDiffNoise ℱ μ e ∧
        IsAdaptedLpSummable ℱ μ 1 (fun k ω ↦ s k * extrapWeight α k * condNoiseStd ℱ μ e k ω) := by
  rfl

/-- `SatisfiesK2Plus` implies `SatisfiesK2` via `\ell^1_+(ℱ) ⊆ \ell^2_+(ℱ)`. -/
theorem SatisfiesK2Plus.satisfiesK2 {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} {s α : ℕ → ℝ}
    {e : ℕ → Ω → H} (h : SatisfiesK2Plus ℱ μ s α e) :
    SatisfiesK2 ℱ μ s α e :=
  ⟨h.1, h.2.two_of_one⟩

/-- Under `SatisfiesK2Plus` and `s k * extrapWeight α k ≥ 0`, the weighted noise norms
`s k * extrapWeight α k * ‖e k ω‖` are almost surely summable. -/
theorem SatisfiesK2Plus.ae_summable_mul_norm {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s α : ℕ → ℝ} {e : ℕ → Ω → H}
    (h : SatisfiesK2Plus ℱ μ s α e) (hw : ∀ k, 0 ≤ s k * extrapWeight α k) :
    ∀ᵐ ω ∂μ, Summable fun k ↦ s k * extrapWeight α k * ‖e k ω‖ :=
  ae_summable_mul_norm_of_condExp_norm_sq_sqrt_summable h.1.1 h.1.2.1 hw h.2.ae_summable

/-- Thresholded condition `(K_2)` starting at `K₀`: martingale-difference noise with
`(1_{k ≥ K₀} s_k t_k σ_k)_{k ∈ ℕ} ∈ \ell^2_+(ℱ)`. -/
def SatisfiesK2From (K₀ : ℕ) (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (s α : ℕ → ℝ)
    (e : ℕ → Ω → H) : Prop :=
  IsMartingaleDiffNoise ℱ μ e ∧
    IsAdaptedLpSummable ℱ μ 2
      (fun k ω ↦ if K₀ ≤ k then s k * extrapWeight α k * condNoiseStd ℱ μ e k ω else 0)

theorem satisfiesK2From_def (K₀ : ℕ) (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (s α : ℕ → ℝ)
    (e : ℕ → Ω → H) :
    SatisfiesK2From K₀ ℱ μ s α e =
      (IsMartingaleDiffNoise ℱ μ e ∧
        IsAdaptedLpSummable ℱ μ 2
          (fun k ω ↦ if K₀ ≤ k then s k * extrapWeight α k * condNoiseStd ℱ μ e k ω else 0)) := by
  rfl

@[simp, grind =]
theorem satisfiesK2From_iff {K₀ : ℕ} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} {s α : ℕ → ℝ}
    {e : ℕ → Ω → H} :
    SatisfiesK2From K₀ ℱ μ s α e ↔
      IsMartingaleDiffNoise ℱ μ e ∧
        IsAdaptedLpSummable ℱ μ 2
          (fun k ω ↦ if K₀ ≤ k then s k * extrapWeight α k * condNoiseStd ℱ μ e k ω else 0) := by
  rfl

/-- Thresholded strengthened condition `(K_2^+)` starting at `K₀`: martingale-difference noise
with `(1_{k ≥ K₀} s_k t_k σ_k)_{k ∈ ℕ} ∈ \ell^1_+(ℱ)`. -/
def SatisfiesK2PlusFrom (K₀ : ℕ) (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (s α : ℕ → ℝ)
    (e : ℕ → Ω → H) : Prop :=
  IsMartingaleDiffNoise ℱ μ e ∧
    IsAdaptedLpSummable ℱ μ 1
      (fun k ω ↦ if K₀ ≤ k then s k * extrapWeight α k * condNoiseStd ℱ μ e k ω else 0)

theorem satisfiesK2PlusFrom_def (K₀ : ℕ) (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (s α : ℕ → ℝ)
    (e : ℕ → Ω → H) :
    SatisfiesK2PlusFrom K₀ ℱ μ s α e =
      (IsMartingaleDiffNoise ℱ μ e ∧
        IsAdaptedLpSummable ℱ μ 1
          (fun k ω ↦ if K₀ ≤ k then s k * extrapWeight α k * condNoiseStd ℱ μ e k ω else 0)) := by
  rfl

@[simp, grind =]
theorem satisfiesK2PlusFrom_iff {K₀ : ℕ} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} {s α : ℕ → ℝ}
    {e : ℕ → Ω → H} :
    SatisfiesK2PlusFrom K₀ ℱ μ s α e ↔
      IsMartingaleDiffNoise ℱ μ e ∧
        IsAdaptedLpSummable ℱ μ 1
          (fun k ω ↦ if K₀ ≤ k then s k * extrapWeight α k * condNoiseStd ℱ μ e k ω else 0) := by
  rfl

/-- `SatisfiesK2` implies `SatisfiesK2From K₀` for every threshold `K₀ : ℕ`. -/
theorem SatisfiesK2.satisfiesK2From {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} {s α : ℕ → ℝ}
    {e : ℕ → Ω → H} (h : SatisfiesK2 ℱ μ s α e) (K₀ : ℕ) :
    SatisfiesK2From K₀ ℱ μ s α e := by
  refine ⟨h.1, isAdaptedLpSummable_two_iff.mpr
    ⟨isAdaptedNonnegSeq_iff.mpr ⟨fun k ↦ ?_, fun k ↦ ?_⟩, ?_⟩⟩
  · by_cases hk : K₀ ≤ k
    · simp only [hk, ↓reduceIte]; exact h.2.stronglyAdapted k
    · simp only [hk, ↓reduceIte]; exact stronglyMeasurable_const
  · by_cases hk : K₀ ≤ k
    · simp only [hk, ↓reduceIte]; exact h.2.ae_nonneg k
    · simp only [hk, ↓reduceIte]; exact EventuallyLE.rfl
  · filter_upwards [h.2.ae_summable_sq] with ω hω
    exact (summable_nat_add_iff K₀).mp (((summable_nat_add_iff K₀).mpr hω).congr fun n ↦ by
      simp [Nat.le_add_left K₀ n])

/-- `SatisfiesK2Plus` implies `SatisfiesK2PlusFrom K₀` for every threshold `K₀ : ℕ`. -/
theorem SatisfiesK2Plus.satisfiesK2PlusFrom {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} {s α : ℕ → ℝ}
    {e : ℕ → Ω → H} (h : SatisfiesK2Plus ℱ μ s α e) (K₀ : ℕ) :
    SatisfiesK2PlusFrom K₀ ℱ μ s α e := by
  refine ⟨h.1, isAdaptedLpSummable_one_iff.mpr
    ⟨isAdaptedNonnegSeq_iff.mpr ⟨fun k ↦ ?_, fun k ↦ ?_⟩, ?_⟩⟩
  · by_cases hk : K₀ ≤ k
    · simp only [hk, ↓reduceIte]; exact h.2.stronglyAdapted k
    · simp only [hk, ↓reduceIte]; exact stronglyMeasurable_const
  · by_cases hk : K₀ ≤ k
    · simp only [hk, ↓reduceIte]; exact h.2.ae_nonneg k
    · simp only [hk, ↓reduceIte]; exact EventuallyLE.rfl
  · filter_upwards [h.2.ae_summable] with ω hω
    exact (summable_nat_add_iff K₀).mp (((summable_nat_add_iff K₀).mpr hω).congr fun n ↦ by
      simp [Nat.le_add_left K₀ n])

/-- `SatisfiesK2PlusFrom K₀` implies `SatisfiesK2From K₀` via `\ell^1_+(ℱ) ⊆ \ell^2_+(ℱ)`. -/
theorem SatisfiesK2PlusFrom.satisfiesK2From {K₀ : ℕ} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    {s α : ℕ → ℝ} {e : ℕ → Ω → H} (h : SatisfiesK2PlusFrom K₀ ℱ μ s α e) :
    SatisfiesK2From K₀ ℱ μ s α e :=
  ⟨h.1, h.2.two_of_one⟩

/-- Under `SatisfiesK2PlusFrom K₀` and `0 ≤ s k * extrapWeight α k` for `k ≥ K₀`, the weighted
noise norms `s k * extrapWeight α k * ‖e k ω‖` are almost surely summable across all `k : ℕ`. -/
theorem SatisfiesK2PlusFrom.ae_summable_mul_norm {K₀ : ℕ} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s α : ℕ → ℝ} {e : ℕ → Ω → H}
    (h : SatisfiesK2PlusFrom K₀ ℱ μ s α e) (hw : ∀ k ≥ K₀, 0 ≤ s k * extrapWeight α k) :
    ∀ᵐ ω ∂μ, Summable fun k ↦ s k * extrapWeight α k * ‖e k ω‖ := by
  obtain ⟨hmd, hlp1⟩ := satisfiesK2PlusFrom_iff.mp h
  obtain ⟨he_sm, he_L2, -⟩ := isMartingaleDiffNoise_iff.mp hmd
  let w : ℕ → ℝ := fun k ↦ if K₀ ≤ k then s k * extrapWeight α k else 0
  have hw_nn : ∀ k, 0 ≤ w k := fun k ↦ by
    dsimp only [w]; split_ifs with hk; exacts [hw k hk, le_rfl]
  have hw_std : ∀ᵐ ω ∂μ,
      Summable fun k ↦ w k * Real.sqrt (μ[fun ω' ↦ ‖e k ω'‖ ^ 2 | ℱ k] ω) := by
    filter_upwards [hlp1.ae_summable] with ω hω
    exact hω.congr fun k ↦ by
      dsimp only [w]; split_ifs <;> simp [condNoiseStd_apply, condNoiseVar_apply]
  filter_upwards [ae_summable_mul_norm_of_condExp_norm_sq_sqrt_summable he_sm he_L2 hw_nn hw_std]
    with ω hω
  exact (summable_nat_add_iff K₀).mp (((summable_nat_add_iff K₀).mpr hω).congr fun n ↦ by
    simp [w, Nat.le_add_left K₀ n])

/-- Comparison criterion for `SatisfiesK2PlusFrom K₀`: if `e` is martingale-difference noise,
`0 ≤ s k * extrapWeight α k ≤ C * w k` for `k ≥ K₀`, and
`fun k ω ↦ w k * condNoiseStd ℱ μ e k ω` lies in `\ell^1_+(ℱ)`, then
`SatisfiesK2PlusFrom K₀ ℱ μ s α e` holds. -/
theorem satisfiesK2PlusFrom_of_le_mul {K₀ : ℕ} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    {s α w : ℕ → ℝ} {e : ℕ → Ω → H} {C : ℝ} (hmd : IsMartingaleDiffNoise ℱ μ e)
    (hw_nn : ∀ k ≥ K₀, 0 ≤ s k * extrapWeight α k)
    (hw_le : ∀ k ≥ K₀, s k * extrapWeight α k ≤ C * w k)
    (hlp : IsAdaptedLpSummable ℱ μ 1 (fun k ω ↦ w k * condNoiseStd ℱ μ e k ω)) :
    SatisfiesK2PlusFrom K₀ ℱ μ s α e := by
  refine ⟨hmd, isAdaptedLpSummable_one_iff.mpr
    ⟨isAdaptedNonnegSeq_iff.mpr ⟨fun k ↦ ?_, fun k ↦ ?_⟩, ?_⟩⟩
  · by_cases hk : K₀ ≤ k
    · simp only [hk, ↓reduceIte]
      exact stronglyMeasurable_const.mul (stronglyAdapted_condNoiseStd ℱ μ e k)
    · simp only [hk, ↓reduceIte]; exact stronglyMeasurable_const
  · by_cases hk : K₀ ≤ k
    · simp only [hk, ↓reduceIte]
      exact ae_of_all _ fun ω ↦ mul_nonneg (hw_nn k hk) (condNoiseStd_nonneg ℱ μ e k ω)
    · simp only [hk, ↓reduceIte]; exact EventuallyLE.rfl
  · filter_upwards [hlp.ae_summable] with ω hω
    refine (summable_nat_add_iff K₀).mp
      (Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
        ((summable_nat_add_iff K₀).mpr (hω.mul_left C)))
    · have hk : K₀ ≤ n + K₀ := Nat.le_add_left K₀ n
      simp only [hk, ↓reduceIte]
      exact mul_nonneg (hw_nn _ hk) (condNoiseStd_nonneg ℱ μ e _ ω)
    · have hk : K₀ ≤ n + K₀ := Nat.le_add_left K₀ n
      simp only [hk, ↓reduceIte]
      rw [← mul_assoc C (w (n + K₀)) (condNoiseStd ℱ μ e (n + K₀) ω)]
      exact mul_le_mul_of_nonneg_right (hw_le _ hk) (condNoiseStd_nonneg ℱ μ e _ ω)

/-- Comparison criterion for `SatisfiesK2Plus`: if `e` is martingale-difference noise,
`0 ≤ s 0 * extrapWeight α 0`, `0 ≤ s k * extrapWeight α k ≤ C * w k` for `k ≥ 1`,
and `fun k ω ↦ w k * condNoiseStd ℱ μ e k ω` lies in `\ell^1_+(ℱ)`, then
`SatisfiesK2Plus ℱ μ s α e` holds. -/
theorem satisfiesK2Plus_of_le_mul {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    {s α w : ℕ → ℝ} {e : ℕ → Ω → H} {C : ℝ} (hmd : IsMartingaleDiffNoise ℱ μ e)
    (hw0 : 0 ≤ s 0 * extrapWeight α 0)
    (hw_nn : ∀ k ≥ 1, 0 ≤ s k * extrapWeight α k)
    (hw_le : ∀ k ≥ 1, s k * extrapWeight α k ≤ C * w k)
    (hlp : IsAdaptedLpSummable ℱ μ 1 (fun k ω ↦ w k * condNoiseStd ℱ μ e k ω)) :
    SatisfiesK2Plus ℱ μ s α e := by
  have h1 := satisfiesK2PlusFrom_of_le_mul (K₀ := 1) hmd hw_nn hw_le hlp
  refine ⟨hmd, isAdaptedLpSummable_one_iff.mpr ⟨isAdaptedNonnegSeq_iff.mpr ⟨fun k ↦
    stronglyMeasurable_const.mul (stronglyAdapted_condNoiseStd ℱ μ e k), fun k ↦
    ae_of_all _ fun ω ↦ ?_⟩, ?_⟩⟩
  · change 0 ≤ s k * extrapWeight α k * condNoiseStd ℱ μ e k ω
    cases k with
    | zero => exact mul_nonneg hw0 (condNoiseStd_nonneg ℱ μ e 0 ω)
    | succ m =>
      exact mul_nonneg (hw_nn (m + 1) (Nat.le_add_left 1 m))
        (condNoiseStd_nonneg ℱ μ e (m + 1) ω)
  · filter_upwards [h1.2.ae_summable] with ω hω
    exact (summable_nat_add_iff 1).mp (((summable_nat_add_iff 1).mpr hω).congr fun n ↦ by
      simp [Nat.le_add_left 1 n])

end MartingaleDiff

/-! ### 3. Adaptedness, `L²` propagation, and canonical filtrations -/

variable [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Composition of `gradient f` with an `L²` random variable lies in `L²` on a finite measure
space under `IsConvexLSmoothMin f L`. -/
theorem IsConvexLSmoothMin.memLp_gradient_comp {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : H → ℝ} {L : ℝ≥0} (hf : IsConvexLSmoothMin f L) {u : Ω → H} (hu : MemLp u 2 μ) :
    MemLp (fun ω ↦ gradient f (u ω)) 2 μ := by
  obtain ⟨x_star, hx_star⟩ := hf.argmin_nonempty
  have hdom : MemLp (fun ω ↦ (L : ℝ) * ‖u ω - x_star‖) 2 μ :=
    ((hu.sub (memLp_const x_star)).norm).const_mul (L : ℝ)
  refine MemLp.mono' hdom
    (hf.continuous_gradient.comp_aestronglyMeasurable hu.aestronglyMeasurable) ?_
  exact ae_of_all _ fun ω ↦ hf.norm_gradient_le_lip_norm_sub hx_star (u ω)

/-- Suboptimality `f (u ω) - ⨅ z, f z` is `μ`-integrable whenever `u` lies in `L²(μ)` on a finite
measure space. -/
theorem IsConvexLSmoothMin.integrable_sub_iInf_comp {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : H → ℝ} {L : ℝ≥0} (hf : IsConvexLSmoothMin f L) {u : Ω → H} (hu : MemLp u 2 μ) :
    Integrable (fun ω ↦ f (u ω) - ⨅ z, f z) μ := by
  obtain ⟨x_star, hx_star⟩ := hf.argmin_nonempty
  have hdiff_L2 : MemLp (fun ω ↦ u ω - x_star) 2 μ := hu.sub (memLp_const x_star)
  have hdom : Integrable (fun ω ↦ ((L : ℝ) / 2) * ‖u ω - x_star‖ ^ 2) μ :=
    (hdiff_L2.integrable_norm_pow (by norm_num)).const_mul ((L : ℝ) / 2)
  have haesm : AEStronglyMeasurable (fun ω ↦ f (u ω) - ⨅ z, f z) μ :=
    (hf.continuous.sub continuous_const).comp_aestronglyMeasurable hu.aestronglyMeasurable
  refine hdom.mono' haesm (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (hf.sub_iInf_nonneg (u ω))]
  exact hf.sub_iInf_le_half_lip_norm_sub_sq hx_star (u ω)

/-- Squared distance `Metric.infDist (u ω) {x | IsMinOn f Set.univ x} ^ 2` is `μ`-integrable
whenever `u` lies in `L²(μ)` on a finite measure space. -/
theorem IsConvexLSmoothMin.integrable_infDist_argmin_sq_comp {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : H → ℝ} {L : ℝ≥0} (hf : IsConvexLSmoothMin f L) {u : Ω → H} (hu : MemLp u 2 μ) :
    Integrable (fun ω ↦ Metric.infDist (u ω) {x : H | IsMinOn f Set.univ x} ^ 2) μ := by
  obtain ⟨x_star, hx_star⟩ := hf.argmin_nonempty
  have hdiff_L2 : MemLp (fun ω ↦ u ω - x_star) 2 μ := hu.sub (memLp_const x_star)
  have hdom : Integrable (fun ω ↦ ‖u ω - x_star‖ ^ 2) μ :=
    hdiff_L2.integrable_norm_pow (by norm_num)
  have hcont : Continuous (fun z : H ↦ Metric.infDist z {x : H | IsMinOn f Set.univ x} ^ 2) :=
    (Metric.continuous_infDist_pt _).pow 2
  refine hdom.mono' (hcont.comp_aestronglyMeasurable hu.aestronglyMeasurable)
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ Metric.infDist_nonneg (hf.infDist_le_norm_sub hx_star) 2

/-- Strong adaptedness of the general `(SNAG)` rollout `snagGenIter`. -/
theorem stronglyAdapted_snagGenIter {ℱ : Filtration ℕ mΩ} {f : H → ℝ} {L : ℝ≥0}
    (hf : IsConvexLSmoothMin f L) (s α : ℕ → ℝ) {e : ℕ → Ω → H} {x₀ x₁ : Ω → H}
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (hx₁ : StronglyMeasurable[ℱ 1] x₁)
    (he : ∀ k, StronglyMeasurable[ℱ (k + 1)] (e k)) :
    StronglyAdapted ℱ (fun k ω ↦ snagGenIter f s α (fun m ↦ e m ω) (x₀ ω) (x₁ ω) k) := by
  have hpair : ∀ k : ℕ,
      StronglyMeasurable[ℱ k] (fun ω ↦ snagGenIter f s α (fun m ↦ e m ω) (x₀ ω) (x₁ ω) k) ∧
        StronglyMeasurable[ℱ (k + 1)]
          (fun ω ↦ snagGenIter f s α (fun m ↦ e m ω) (x₀ ω) (x₁ ω) (k + 1)) := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.zero_add, snagGenIter_zero, snagGenIter_one]
      exact ⟨hx₀, hx₁⟩
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      have hm_le : ℱ m ≤ ℱ (m + 1) := ℱ.mono m.le_succ
      have hm1_le : ℱ (m + 1) ≤ ℱ (m + 2) := ℱ.mono (m + 1).le_succ
      have hy_sm : StronglyMeasurable[ℱ (m + 1)]
          (fun ω ↦ snagExtrap α (snagGenIter f s α (fun n ↦ e n ω) (x₀ ω) (x₁ ω)) (m + 1)) := by
        simp only [snagExtrap_succ]
        exact ih.2.add ((ih.2.sub (ih.1.mono hm_le)).const_smul (α (m + 1)))
      have hgrad_sm : StronglyMeasurable[ℱ (m + 1)]
          (fun ω ↦ gradient f
            (snagExtrap α (snagGenIter f s α (fun n ↦ e n ω) (x₀ ω) (x₁ ω)) (m + 1))) :=
        hf.continuous_gradient.comp_stronglyMeasurable hy_sm
      have hstep : (fun ω ↦ snagGenIter f s α (fun n ↦ e n ω) (x₀ ω) (x₁ ω) (m + 2)) =
          fun ω ↦ snagExtrap α (snagGenIter f s α (fun n ↦ e n ω) (x₀ ω) (x₁ ω)) (m + 1) -
            s (m + 1) •
              (gradient f
                (snagExtrap α (snagGenIter f s α (fun n ↦ e n ω) (x₀ ω) (x₁ ω)) (m + 1)) +
                e (m + 1) ω) :=
        funext fun ω ↦ snagGenIter_succ_succ f s α _ (x₀ ω) (x₁ ω) m
      rw [hstep]
      exact (hy_sm.mono hm1_le).sub
        (((hgrad_sm.mono hm1_le).add (he (m + 1))).const_smul (s (m + 1)))
  exact fun k ↦ (hpair k).1

/-- `L²` integrability of every iterate of `snagGenIter` when `x₀, x₁ ∈ L²(μ)` and each
`e k ∈ L²(μ)`. -/
theorem memLp_snagGenIter {μ : Measure Ω} [IsFiniteMeasure μ] {f : H → ℝ} {L : ℝ≥0}
    (hf : IsConvexLSmoothMin f L) (s α : ℕ → ℝ) {e : ℕ → Ω → H} {x₀ x₁ : Ω → H}
    (hx₀ : MemLp x₀ 2 μ) (hx₁ : MemLp x₁ 2 μ) (he : ∀ k, MemLp (e k) 2 μ) :
    ∀ k, MemLp (fun ω ↦ snagGenIter f s α (fun m ↦ e m ω) (x₀ ω) (x₁ ω) k) 2 μ := by
  have hpair : ∀ k : ℕ,
      MemLp (fun ω ↦ snagGenIter f s α (fun m ↦ e m ω) (x₀ ω) (x₁ ω) k) 2 μ ∧
        MemLp (fun ω ↦ snagGenIter f s α (fun m ↦ e m ω) (x₀ ω) (x₁ ω) (k + 1)) 2 μ := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.zero_add, snagGenIter_zero, snagGenIter_one]
      exact ⟨hx₀, hx₁⟩
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      have hy_L2 : MemLp
          (fun ω ↦ snagExtrap α (snagGenIter f s α (fun n ↦ e n ω) (x₀ ω) (x₁ ω)) (m + 1)) 2 μ := by
        simp only [snagExtrap_succ]
        exact ih.2.add ((ih.2.sub ih.1).const_smul (α (m + 1)))
      have hgrad_L2 := hf.memLp_gradient_comp hy_L2
      have hstep : (fun ω ↦ snagGenIter f s α (fun n ↦ e n ω) (x₀ ω) (x₁ ω) (m + 2)) =
          fun ω ↦ snagExtrap α (snagGenIter f s α (fun n ↦ e n ω) (x₀ ω) (x₁ ω)) (m + 1) -
            s (m + 1) •
              (gradient f
                (snagExtrap α (snagGenIter f s α (fun n ↦ e n ω) (x₀ ω) (x₁ ω)) (m + 1)) +
                e (m + 1) ω) :=
        funext fun ω ↦ snagGenIter_succ_succ f s α _ (x₀ ω) (x₁ ω) m
      rw [hstep]
      exact hy_L2.sub ((hgrad_L2.add (he (m + 1))).const_smul (s (m + 1)))
  exact fun k ↦ (hpair k).1

/-- Strong adaptedness of the Ravine iterate sequence `sragIterY`. -/
theorem stronglyAdapted_sragIterY {ℱ : Filtration ℕ mΩ} {f : H → ℝ} {L : ℝ≥0}
    (hf : IsConvexLSmoothMin f L) (s α : ℕ → ℝ) {e : ℕ → Ω → H} {y₀ : Ω → H}
    (hy₀ : StronglyMeasurable[ℱ 0] y₀) (he : ∀ k, StronglyMeasurable[ℱ (k + 1)] (e k)) :
    StronglyAdapted ℱ (fun k ω ↦ sragIterY f s α (fun m ↦ e m ω) (y₀ ω) k) := by
  let w₀ : Ω → H := fun ω ↦ sragIterW f s α (fun m ↦ e m ω) (y₀ ω) 0
  have hw₀ : StronglyMeasurable[ℱ 1] w₀ := by
    have h01 : ℱ 0 ≤ ℱ 1 := ℱ.mono (Nat.zero_le 1)
    have hw_eq : w₀ = fun ω ↦ y₀ ω - s 0 • (gradient f (y₀ ω) + e 0 ω) := by
      ext ω
      simp [w₀, sragIterW_def]
    rw [hw_eq]
    exact (hy₀.mono h01).sub
      (((hf.continuous_gradient.comp_stronglyMeasurable hy₀).mono h01).add (he 0) |>.const_smul
        (s 0))
  have hx := stronglyAdapted_snagGenIter hf s α hy₀ hw₀ he
  intro k
  cases k with
  | zero =>
    simp only [sragIterY_zero]
    exact hy₀
  | succ m =>
    dsimp only
    have heq : (fun ω ↦ sragIterY f s α (fun n ↦ e n ω) (y₀ ω) (m + 1)) =
        fun ω ↦ snagExtrap α (snagGenIter f s α (fun n ↦ e n ω) (y₀ ω) (w₀ ω)) (m + 1) :=
      funext fun ω ↦ sragIterY_eq_snagExtrap (Nat.le_add_left 1 m)
    rw [heq]
    simp only [snagExtrap_succ]
    exact (hx (m + 1)).add (((hx (m + 1)).sub ((hx m).mono (ℱ.mono m.le_succ))).const_smul
      (α (m + 1)))

/-- `L²` integrability of every Ravine iterate `sragIterY`. -/
theorem memLp_sragIterY {μ : Measure Ω} [IsFiniteMeasure μ] {f : H → ℝ} {L : ℝ≥0}
    (hf : IsConvexLSmoothMin f L) (s α : ℕ → ℝ) {e : ℕ → Ω → H} {y₀ : Ω → H}
    (hy₀ : MemLp y₀ 2 μ) (he : ∀ k, MemLp (e k) 2 μ) :
    ∀ k, MemLp (fun ω ↦ sragIterY f s α (fun m ↦ e m ω) (y₀ ω) k) 2 μ := by
  let w₀ : Ω → H := fun ω ↦ sragIterW f s α (fun m ↦ e m ω) (y₀ ω) 0
  have hw₀ : MemLp w₀ 2 μ := by
    have hw_eq : w₀ = fun ω ↦ y₀ ω - s 0 • (gradient f (y₀ ω) + e 0 ω) := by
      ext ω
      simp [w₀, sragIterW_def]
    rw [hw_eq]
    exact hy₀.sub (((hf.memLp_gradient_comp hy₀).add (he 0)).const_smul (s 0))
  have hx := memLp_snagGenIter hf s α hy₀ hw₀ he
  intro k
  cases k with
  | zero =>
    simp only [sragIterY_zero]
    exact hy₀
  | succ m =>
    have heq : (fun ω ↦ sragIterY f s α (fun n ↦ e n ω) (y₀ ω) (m + 1)) =
        fun ω ↦ snagExtrap α (snagGenIter f s α (fun n ↦ e n ω) (y₀ ω) (w₀ ω)) (m + 1) :=
      funext fun ω ↦ sragIterY_eq_snagExtrap (Nat.le_add_left 1 m)
    rw [heq]
    simp only [snagExtrap_succ]
    exact (hx (m + 1)).add (((hx (m + 1)).sub (hx m)).const_smul (α (m + 1)))

section CanonicalFiltration

variable [MeasurableSpace H] [BorelSpace H]

/-- Canonical filtration `ℱ_k = σ(x_0, ..., x_k)` associated with a strongly measurable `(SNAG)`
trajectory `x : ℕ → Ω → H`. -/
def snagCanonicalFiltration (x : ℕ → Ω → H) (hx : ∀ k, StronglyMeasurable (x k)) :
    Filtration ℕ mΩ :=
  Filtration.natural x hx

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Level-wise `σ`-algebra of `snagCanonicalFiltration`. -/
theorem snagCanonicalFiltration_apply (x : ℕ → Ω → H) (hx : ∀ k, StronglyMeasurable (x k))
    (k : ℕ) :
    snagCanonicalFiltration x hx k =
      ⨆ j, ⨆ (_ : j ≤ k), MeasurableSpace.comap (x j) inferInstance := by
  rfl

/-- Canonical filtration `ℱ_k = σ(y_0, (w_i)_{i ≤ k-1})` associated with `(SRAG)` initialized at
`y₀` with auxiliary sequence `w`. -/
def sragCanonicalFiltration (y₀ : Ω → H) (w : ℕ → Ω → H)
    (hy₀ : StronglyMeasurable y₀) (hw : ∀ k, StronglyMeasurable (w k)) :
    Filtration ℕ mΩ :=
  Filtration.natural (fun k ω ↦ if k = 0 then y₀ ω else w (k - 1) ω) fun k ↦ by
    cases k with
    | zero => exact hy₀
    | succ m => exact hw m

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Level-wise `σ`-algebra of `sragCanonicalFiltration`. -/
theorem sragCanonicalFiltration_apply (y₀ : Ω → H) (w : ℕ → Ω → H)
    (hy₀ : StronglyMeasurable y₀) (hw : ∀ k, StronglyMeasurable (w k)) (k : ℕ) :
    sragCanonicalFiltration y₀ w hy₀ hw k =
      ⨆ j, ⨆ (_ : j ≤ k),
        MeasurableSpace.comap (fun ω ↦ if j = 0 then y₀ ω else w (j - 1) ω) inferInstance := by
  rfl

/-- Under the pathwise `(SRAG)`-to-`(SNAG)` correspondence `x_0 = y_0`, `x_{i+1} = w_i`, the
canonical `(SRAG)` filtration coincides identically with the canonical `(SNAG)` filtration. -/
theorem sragCanonicalFiltration_eq {f : H → ℝ} {s α : ℕ → ℝ} {e : ℕ → Ω → H} {y₀ : Ω → H}
    (hy₀ : StronglyMeasurable y₀)
    (hw : ∀ k, StronglyMeasurable (fun ω ↦ sragIterW f s α (fun m ↦ e m ω) (y₀ ω) k))
    (hx : ∀ k, StronglyMeasurable (fun ω ↦
      snagGenIter f s α (fun m ↦ e m ω) (y₀ ω)
        (sragIterW f s α (fun m ↦ e m ω) (y₀ ω) 0) k)) :
    sragCanonicalFiltration y₀
        (fun k ω ↦ sragIterW f s α (fun m ↦ e m ω) (y₀ ω) k) hy₀ hw =
      snagCanonicalFiltration
        (fun k ω ↦ snagGenIter f s α (fun m ↦ e m ω) (y₀ ω)
          (sragIterW f s α (fun m ↦ e m ω) (y₀ ω) 0) k) hx := by
  have hproc : (fun k ω ↦ if k = 0 then y₀ ω else
      sragIterW f s α (fun m ↦ e m ω) (y₀ ω) (k - 1)) =
      fun k ω ↦ snagGenIter f s α (fun m ↦ e m ω) (y₀ ω)
        (sragIterW f s α (fun m ↦ e m ω) (y₀ ω) 0) k := by
    ext k ω
    cases k with
    | zero => simp
    | succ m => simpa using (srag_to_snagGenIter_succ (f := f) (s := s) (α := α)
        (e := fun n ↦ e n ω) (y₀ := y₀ ω) m).symm
  dsimp only [sragCanonicalFiltration, snagCanonicalFiltration]
  congr! 1

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Every `(SNAG)` trajectory is strongly adapted to its canonical filtration
`snagCanonicalFiltration`. -/
theorem stronglyAdapted_snagCanonicalFiltration (x : ℕ → Ω → H)
    (hx : ∀ k, StronglyMeasurable (x k)) :
    StronglyAdapted (snagCanonicalFiltration x hx) x :=
  Filtration.stronglyAdapted_natural hx

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- The initial state `x 0` is `snagCanonicalFiltration x hx 0`-strongly measurable. -/
theorem stronglyMeasurable_zero_snagCanonicalFiltration (x : ℕ → Ω → H)
    (hx : ∀ k, StronglyMeasurable (x k)) :
    StronglyMeasurable[snagCanonicalFiltration x hx 0] (x 0) :=
  Filtration.stronglyAdapted_natural hx 0

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- The initial iterate `y₀` is `sragCanonicalFiltration y₀ w hy₀ hw 0`-strongly measurable. -/
theorem stronglyMeasurable_zero_sragCanonicalFiltration (y₀ : Ω → H) (w : ℕ → Ω → H)
    (hy₀ : StronglyMeasurable y₀) (hw : ∀ k, StronglyMeasurable (w k)) :
    StronglyMeasurable[sragCanonicalFiltration y₀ w hy₀ hw 0] y₀ :=
  Filtration.stronglyAdapted_natural
    (u := fun k ω ↦ if k = 0 then y₀ ω else w (k - 1) ω)
    (fun k ↦ by cases k with | zero => exact hy₀ | succ m => exact hw m) 0

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- The gradient-step iterate `w k` is `sragCanonicalFiltration y₀ w hy₀ hw (k + 1)`-strongly
measurable. -/
theorem stronglyMeasurable_succ_sragCanonicalFiltration (y₀ : Ω → H) (w : ℕ → Ω → H)
    (hy₀ : StronglyMeasurable y₀) (hw : ∀ k, StronglyMeasurable (w k)) (k : ℕ) :
    StronglyMeasurable[sragCanonicalFiltration y₀ w hy₀ hw (k + 1)] (w k) :=
  Filtration.stronglyAdapted_natural
    (u := fun j ω ↦ if j = 0 then y₀ ω else w (j - 1) ω)
    (fun j ↦ by cases j with | zero => exact hy₀ | succ m => exact hw m) (k + 1)

/-- The Ravine iterate sequence `sragIterY` is strongly adapted to its canonical filtration
`sragCanonicalFiltration`. -/
theorem stronglyAdapted_sragIterY_sragCanonicalFiltration
    {f : H → ℝ} {s α : ℕ → ℝ} {e : ℕ → Ω → H} {y₀ : Ω → H}
    (hy₀ : StronglyMeasurable y₀)
    (hw : ∀ k, StronglyMeasurable (fun ω ↦ sragIterW f s α (fun m ↦ e m ω) (y₀ ω) k)) :
    StronglyAdapted
      (sragCanonicalFiltration y₀
        (fun k ω ↦ sragIterW f s α (fun m ↦ e m ω) (y₀ ω) k) hy₀ hw)
      (fun k ω ↦ sragIterY f s α (fun m ↦ e m ω) (y₀ ω) k) := by
  let w : ℕ → Ω → H := fun k ω ↦ sragIterW f s α (fun m ↦ e m ω) (y₀ ω) k
  let ℱ := sragCanonicalFiltration y₀ w hy₀ hw
  intro k
  cases k with
  | zero =>
    simp only [sragIterY_zero]
    exact stronglyMeasurable_zero_sragCanonicalFiltration y₀ w hy₀ hw
  | succ m =>
    cases m with
    | zero =>
      change StronglyMeasurable[ℱ 1] (fun ω ↦ sragIterY f s α (fun n ↦ e n ω) (y₀ ω) 1)
      have h1 : (fun ω ↦ sragIterY f s α (fun n ↦ e n ω) (y₀ ω) 1) =
          fun ω ↦ w 0 ω + α 1 • (w 0 ω - y₀ ω) :=
        funext fun ω ↦ sragIterY_one f s α (fun n ↦ e n ω) (y₀ ω)
      rw [h1]
      have hw0 := stronglyMeasurable_succ_sragCanonicalFiltration y₀ w hy₀ hw 0
      have hy0 := (stronglyMeasurable_zero_sragCanonicalFiltration y₀ w hy₀ hw).mono
        (ℱ.mono (Nat.zero_le 1))
      exact hw0.add ((hw0.sub hy0).const_smul (α 1))
    | succ n =>
      change StronglyMeasurable[ℱ (n + 2)]
        (fun ω ↦ sragIterY f s α (fun m ↦ e m ω) (y₀ ω) (n + 2))
      have h2 : (fun ω ↦ sragIterY f s α (fun m ↦ e m ω) (y₀ ω) (n + 2)) =
          fun ω ↦ w (n + 1) ω + α (n + 2) • (w (n + 1) ω - w n ω) :=
        funext fun ω ↦ sragIterY_succ_succ f s α (fun m ↦ e m ω) (y₀ ω) n
      rw [h2]
      have hw1 := stronglyMeasurable_succ_sragCanonicalFiltration y₀ w hy₀ hw (n + 1)
      have hw0 := (stronglyMeasurable_succ_sragCanonicalFiltration y₀ w hy₀ hw n).mono
        (ℱ.mono (Nat.le_succ (n + 1)))
      exact hw1.add ((hw1.sub hw0).const_smul (α (n + 2)))

/-- When `s k ≠ 0` and `gradient f` is continuous, the noise term `e k` is measurable with respect
to `sragCanonicalFiltration ... (k + 1)`. -/
theorem stronglyMeasurable_noise_sragCanonicalFiltration
    {f : H → ℝ} (hf_grad : Continuous (gradient f)) {s α : ℕ → ℝ} (hs : ∀ k, s k ≠ 0)
    {e : ℕ → Ω → H} {y₀ : Ω → H} (hy₀ : StronglyMeasurable y₀)
    (hw : ∀ k, StronglyMeasurable (fun ω ↦ sragIterW f s α (fun m ↦ e m ω) (y₀ ω) k))
    (k : ℕ) :
    StronglyMeasurable[sragCanonicalFiltration y₀
      (fun m ω ↦ sragIterW f s α (fun n ↦ e n ω) (y₀ ω) m) hy₀ hw (k + 1)] (e k) := by
  let w : ℕ → Ω → H := fun m ω ↦ sragIterW f s α (fun n ↦ e n ω) (y₀ ω) m
  let ℱ := sragCanonicalFiltration y₀ w hy₀ hw
  have hy_sm : StronglyMeasurable[ℱ (k + 1)]
      (fun ω ↦ sragIterY f s α (fun n ↦ e n ω) (y₀ ω) k) :=
    (stronglyAdapted_sragIterY_sragCanonicalFiltration hy₀ hw k).mono (ℱ.mono k.le_succ)
  have hw_sm : StronglyMeasurable[ℱ (k + 1)] (w k) :=
    stronglyMeasurable_succ_sragCanonicalFiltration y₀ w hy₀ hw k
  have he_eq : e k = fun ω ↦
      (s k)⁻¹ • (sragIterY f s α (fun n ↦ e n ω) (y₀ ω) k - w k ω) -
        gradient f (sragIterY f s α (fun n ↦ e n ω) (y₀ ω) k) := by
    ext ω
    have hw_eq : w k ω =
        sragIterY f s α (fun n ↦ e n ω) (y₀ ω) k -
          s k • (gradient f (sragIterY f s α (fun n ↦ e n ω) (y₀ ω) k) + e k ω) :=
      sragIterW_def f s α (fun n ↦ e n ω) (y₀ ω) k
    rw [hw_eq, sub_sub_cancel, inv_smul_smul₀ (hs k), add_sub_cancel_left]
  rw [he_eq]
  exact ((hy_sm.sub hw_sm).const_smul (s k)⁻¹).sub (hf_grad.comp_stronglyMeasurable hy_sm)

end CanonicalFiltration

end StochasticNoise

end Papers.arxiv_2403_04860
