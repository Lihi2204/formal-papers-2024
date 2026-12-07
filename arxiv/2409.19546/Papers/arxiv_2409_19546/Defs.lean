module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Blaser, Shangtong Zhang, "Asymptotic
   and Finite Sample Analysis of Nonexpansive Stochastic Approximations with Markovian Noise",
   arXiv:2409.19546 (v1), https://arxiv.org/abs/2409.19546. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import PaperLib.Optimization.FirstOrder.ProximalSplitting.PerturbedKM
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Core Definitions for Nonexpansive Markovian Stochastic Approximation

Core definitions and API lemmas for the Markovian stochastic Krasnoselskii–Mann (SKM)
iteration, Poisson noise decomposition, and learning-rate schedules studied in Blaser–Zhang
(`arXiv:2409.19546v5`).

## Main declarations

* `skmStep`, `alphaProd`, `tauClock`, `sigmaBound`: step sizes `α_n = (n + 1)^{-b}`,
  product weights `α_{k,n}`, effective clock `τ_n = ∑_{k=1}^n α_k (1 - α_k)`, and decay
  profile `σ(y) = min(1, 1 / √(π y))` (extended by `1` for `y ≤ 0`).
* `skmIterate`, `stationaryOp`, `poissonLift`, `markovLift`: Markovian SKM iterates, stationary
  expected operator `h(x) = ∑ y, d(y) • H(x, y)`, and Poisson potential `ν(x, y)`.
* `poissonMartingale`, `poissonErr2`, `poissonErr3`, `totalNonMartingale`, `noiseTracker`,
  `barSum`, `doubleBarSum`: martingale/remainder decomposition and auxiliary noise tracker `U_n`.
* `skmIterate_sub_noiseTracker_eq_inexactKM`: identification of `z_n = x_n - U_n` with an inexact
  Krasnoselskii–Mann iteration `Optimization.inexactKM`.

## Source correspondence

* `icml2025.tex`:
  - `eq:skm_markov`: `skmIterate`.
  - `def: h`: `stationaryOp`.
  - `as:lr`, `eq:alpha_in_define`, `eq:tau_n_def`: `skmStep`, `alphaProd`, `tauClock`.
  - `lem:bravo_2.1`: `sigmaBound`, `skmIterate_sub_noiseTracker_eq_inexactKM`.
  - `eq: Poisson decomp`, `eq:M_define`..`eq:U_n_define`, `eq:Un_norm_bar_bounds`,
    `eq:sumUn_derivation`: `poissonLift`, `poissonMartingale`, `poissonErr2`, `poissonErr3`,
    `totalNonMartingale`, `noiseTracker`, `barSum`, `doubleBarSum`.

## Formalization Notes

* `sigmaBound`: the source declares `σ : (0, ∞) → (0, ∞)` while evaluating `σ(τ_n - τ_k)` at
  `k = n` (`τ_n - τ_n = 0`). We extend `σ(y) = 1` for `y ≤ 0`, matching `lim_{y → 0+} σ(y) = 1`.
-/

public section

open Filter Finset PaperLib
open scoped BigOperators

namespace Papers.arxiv_2409_19546

/-! ### Learning-Rate Schedule and Decay Profile -/

section LearningRateDefs

/-- Polynomial learning rate `α_n = (n + 1)^{-b}` for `n ≥ 1`, with `α_0 = 0`. -/
noncomputable def skmStep (b : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else ((n : ℝ) + 1) ^ (-b)

/-- Definitional equation for `skmStep`. -/
theorem skmStep_def (b : ℝ) (n : ℕ) :
    skmStep b n = if n = 0 then 0 else ((n : ℝ) + 1) ^ (-b) := by
  rfl

/-- `skmStep` vanishes at index `0`. -/
@[simp, grind =]
theorem skmStep_zero (b : ℝ) : skmStep b 0 = 0 := by
  rw [skmStep_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

/-- Evaluation of `skmStep` at positive index `n + 1`. -/
@[simp, grind =]
theorem skmStep_succ (b : ℝ) (n : ℕ) :
    skmStep b (n + 1) = ((n : ℝ) + 2) ^ (-b) := by
  rw [skmStep_def, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero n)]
  push_cast
  ring_nf

/-- Positivity of `skmStep` at every nonzero index. -/
theorem skmStep_pos (b : ℝ) {n : ℕ} (hn : n ≠ 0) : 0 < skmStep b n := by
  rw [skmStep_def, ite_eq_right_iff.mpr fun h ↦ absurd h hn]
  positivity

/-- Nonnegativity of `skmStep`. -/
theorem skmStep_nonneg (b : ℝ) (n : ℕ) : 0 ≤ skmStep b n := by
  by_cases hn : n = 0
  · simp [hn]
  · exact (skmStep_pos b hn).le

/-- For `0 < b`, `skmStep b n < 1` for all `n`. -/
theorem skmStep_lt_one {b : ℝ} (hb : 0 < b) (n : ℕ) : skmStep b n < 1 := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [skmStep_def, ite_eq_right_iff.mpr fun h ↦ absurd h hn, Real.rpow_neg (by positivity)]
    refine inv_lt_one_of_one_lt₀ ?_
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)
    exact Real.one_lt_rpow (by linarith) hb

/-- For `0 ≤ b`, `skmStep b n ≤ 1` for all `n`. -/
theorem skmStep_le_one {b : ℝ} (hb : 0 ≤ b) (n : ℕ) : skmStep b n ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [skmStep_def, ite_eq_right_iff.mpr fun h ↦ absurd h hn, Real.rpow_neg (by positivity)]
    refine inv_le_one_of_one_le₀ ?_
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)
    exact Real.one_le_rpow (by linarith) hb

/-- On positive indices `1 ≤ m ≤ n`, `skmStep b` is antitone when `0 ≤ b`. -/
theorem skmStep_antitone_pos {b : ℝ} (hb : 0 ≤ b) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    skmStep b n ≤ skmStep b m := by
  have hm0 : m ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  simp only [skmStep_def, hm0, ↓reduceIte, hn0]
  rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
  refine inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) ?_ hb)
  exact_mod_cast Nat.add_le_add_right hmn 1

/-- Averaging product weight `α_{k,n} = α_k ∏_{j=k+1}^n (1 - α_j)` for `k ≤ n`, and `0`
otherwise. -/
def alphaProd (α : ℕ → ℝ) (k n : ℕ) : ℝ :=
  if k ≤ n then α k * ∏ j ∈ Finset.Icc (k + 1) n, (1 - α j) else 0

/-- Definitional equation for `alphaProd`. -/
theorem alphaProd_def (α : ℕ → ℝ) (k n : ℕ) :
    alphaProd α k n = if k ≤ n then α k * ∏ j ∈ Finset.Icc (k + 1) n, (1 - α j) else 0 := by
  rfl

/-- Diagonal evaluation `α_{n,n} = α_n`. -/
@[simp, grind =]
theorem alphaProd_self (α : ℕ → ℝ) (n : ℕ) : alphaProd α n n = α n := by
  simp [alphaProd_def]

/-- `alphaProd α k n = 0` when `n < k`. -/
@[simp]
theorem alphaProd_of_gt (α : ℕ → ℝ) {k n : ℕ} (h : n < k) : alphaProd α k n = 0 := by
  rw [alphaProd_def]; exact ite_eq_right_iff.mpr fun hkn ↦ absurd hkn (not_le.mpr h)

/-- `alphaProd α 0 n = 0` whenever `α 0 = 0`. -/
@[simp]
theorem alphaProd_zero_left {α : ℕ → ℝ} (h0 : α 0 = 0) (n : ℕ) : alphaProd α 0 n = 0 := by
  simp [alphaProd_def, h0]

/-- Recursive update `α_{k, n+1} = (1 - α_{n+1}) α_{k,n}` for `k ≤ n`. -/
theorem alphaProd_succ_right (α : ℕ → ℝ) {k n : ℕ} (hkn : k ≤ n) :
    alphaProd α k (n + 1) = (1 - α (n + 1)) * alphaProd α k n := by
  simp only [alphaProd_def, hkn, Nat.le_succ_of_le hkn, ↓reduceIte]
  have hIcc : Finset.Icc (k + 1) (n + 1) = insert (n + 1) (Finset.Icc (k + 1) n) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.prod_insert (by simp)]
  ring

/-- Nonnegativity of `alphaProd α k n` when `0 ≤ α j ≤ 1` for all `j`. -/
theorem alphaProd_nonneg {α : ℕ → ℝ} (h0 : ∀ j, 0 ≤ α j) (h1 : ∀ j, α j ≤ 1) (k n : ℕ) :
    0 ≤ alphaProd α k n := by
  rw [alphaProd_def]
  split_ifs with hkn
  · exact mul_nonneg (h0 k) (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (h1 j))
  · exact le_rfl

/-- Sum of `α_{k,n}` over `1 ≤ k ≤ n`. -/
theorem sum_alphaProd_eq_one_sub_prod (α : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, alphaProd α k n = 1 - ∏ j ∈ Finset.Icc 1 n, (1 - α j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
    rw [hsplit, Finset.sum_insert hnot, Finset.prod_insert hnot, alphaProd_self]
    have hsum : ∑ k ∈ Finset.Icc 1 n, alphaProd α k (n + 1) =
        (1 - α (n + 1)) * ∑ k ∈ Finset.Icc 1 n, alphaProd α k n := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      exact alphaProd_succ_right α (Finset.mem_Icc.mp hk).2
    rw [hsum, ih]
    ring

/-- Sum of `α_{k,n}` over `1 ≤ k ≤ n` is at most `1` when `α j ≤ 1`. -/
theorem sum_alphaProd_le_one {α : ℕ → ℝ} (h1 : ∀ j, α j ≤ 1) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, alphaProd α k n ≤ 1 := by
  rw [sum_alphaProd_eq_one_sub_prod]
  have hprod : 0 ≤ ∏ j ∈ Finset.Icc 1 n, (1 - α j) :=
    Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (h1 j)
  linarith

/-- Effective variance clock `τ_n = ∑_{k=1}^n α_k (1 - α_k)`. -/
def tauClock (α : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, α k * (1 - α k)

/-- Definitional equation for `tauClock`. -/
theorem tauClock_def (α : ℕ → ℝ) (n : ℕ) :
    tauClock α n = ∑ k ∈ Finset.Icc 1 n, α k * (1 - α k) := by
  rfl

/-- `tauClock` is `0` at `n = 0`. -/
@[simp, grind =]
theorem tauClock_zero (α : ℕ → ℝ) : tauClock α 0 = 0 := by
  simp [tauClock_def]

/-- Successor recurrence for `tauClock`. -/
@[simp, grind =]
theorem tauClock_succ (α : ℕ → ℝ) (n : ℕ) :
    tauClock α (n + 1) = tauClock α n + α (n + 1) * (1 - α (n + 1)) := by
  have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [tauClock_def, tauClock_def, hsplit, Finset.sum_insert (by simp), add_comm]

/-- Evaluation of `tauClock` at `n = 1`. -/
theorem tauClock_one (α : ℕ → ℝ) : tauClock α 1 = α 1 * (1 - α 1) := by
  simp

/-- Nonnegativity of `tauClock α n` when `0 ≤ α k ≤ 1`. -/
theorem tauClock_nonneg {α : ℕ → ℝ} (h0 : ∀ k, 0 ≤ α k) (h1 : ∀ k, α k ≤ 1) (n : ℕ) :
    0 ≤ tauClock α n :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (h0 k) (sub_nonneg.mpr (h1 k))

/-- Monotonicity of `tauClock α` when `0 ≤ α k ≤ 1`. -/
theorem tauClock_mono {α : ℕ → ℝ} (h0 : ∀ k, 0 ≤ α k) (h1 : ∀ k, α k ≤ 1) :
    Monotone (tauClock α) :=
  monotone_nat_of_le_succ fun n ↦ by
    rw [tauClock_succ]
    exact le_add_of_nonneg_right (mul_nonneg (h0 (n + 1)) (sub_nonneg.mpr (h1 (n + 1))))

/-- Positivity of `tauClock α n` for `1 ≤ n` when `0 < α k < 1` for `k ≥ 1`. -/
theorem tauClock_pos {α : ℕ → ℝ} (h0 : ∀ k ≥ 1, 0 < α k) (h1 : ∀ k ≥ 1, α k < 1)
    {n : ℕ} (hn : 1 ≤ n) : 0 < tauClock α n := by
  have h1_pos : 0 < tauClock α 1 := by
    rw [tauClock_one]
    exact mul_pos (h0 1 le_rfl) (sub_pos.mpr (h1 1 le_rfl))
  have hle : tauClock α 1 ≤ tauClock α n := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hn) ?_
    intro k hk _
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    exact mul_nonneg (h0 k hk1).le (sub_nonneg.mpr (h1 k hk1).le)
  exact h1_pos.trans_le hle

/-- Difference formula `τ_n - τ_m = ∑_{k=m+1}^n α_k (1 - α_k)` for `m ≤ n`. -/
theorem tauClock_sub_of_le (α : ℕ → ℝ) {m n : ℕ} (hmn : m ≤ n) :
    tauClock α n - tauClock α m = ∑ k ∈ Finset.Icc (m + 1) n, α k * (1 - α k) := by
  rw [tauClock_def, tauClock_def]
  have hsub : Finset.Icc 1 m ⊆ Finset.Icc 1 n := Finset.Icc_subset_Icc_right hmn
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext k; simp only [Finset.mem_sdiff, Finset.mem_Icc]; omega

/-- Rate function `σ(y) = min(1, 1 / √(π y))` for `y > 0`, extended by `1` for `y ≤ 0`. -/
noncomputable def sigmaBound (y : ℝ) : ℝ :=
  if y ≤ 0 then 1 else min 1 (1 / Real.sqrt (Real.pi * y))

/-- Definitional equation for `sigmaBound`. -/
theorem sigmaBound_def (y : ℝ) :
    sigmaBound y = if y ≤ 0 then 1 else min 1 (1 / Real.sqrt (Real.pi * y)) := by
  rfl

/-- `sigmaBound` equals `1` on nonpositive inputs. -/
@[simp]
theorem sigmaBound_of_nonpos {y : ℝ} (hy : y ≤ 0) : sigmaBound y = 1 := by
  rw [sigmaBound_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hy h

/-- `sigmaBound` equals `1` at `0`. -/
@[grind =]
theorem sigmaBound_zero : sigmaBound 0 = 1 :=
  sigmaBound_of_nonpos le_rfl

/-- Evaluation of `sigmaBound` on positive inputs. -/
theorem sigmaBound_of_pos {y : ℝ} (hy : 0 < y) :
    sigmaBound y = min 1 (1 / Real.sqrt (Real.pi * y)) := by
  rw [sigmaBound_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hy)

/-- Positivity of `sigmaBound`. -/
theorem sigmaBound_pos (y : ℝ) : 0 < sigmaBound y := by
  by_cases hy : y ≤ 0
  · simp [hy]
  · rw [sigmaBound_of_pos (not_le.mp hy)]
    exact lt_min zero_lt_one (div_pos zero_lt_one (Real.sqrt_pos.mpr (mul_pos Real.pi_pos
      (not_le.mp hy))))

/-- Nonnegativity of `sigmaBound`. -/
theorem sigmaBound_nonneg (y : ℝ) : 0 ≤ sigmaBound y :=
  (sigmaBound_pos y).le

/-- `sigmaBound y ≤ 1` for all `y`. -/
theorem sigmaBound_le_one (y : ℝ) : sigmaBound y ≤ 1 := by
  by_cases hy : y ≤ 0
  · simp [hy]
  · rw [sigmaBound_of_pos (not_le.mp hy)]
    exact min_le_left _ _

/-- `sigmaBound y ≤ 1 / √(π y)` for `y > 0`. -/
theorem sigmaBound_le_inv_sqrt {y : ℝ} (hy : 0 < y) :
    sigmaBound y ≤ 1 / Real.sqrt (Real.pi * y) := by
  rw [sigmaBound_of_pos hy]
  exact min_le_right _ _

/-- `sigmaBound` is antitone on `ℝ`. -/
theorem sigmaBound_antitone : Antitone sigmaBound := by
  intro y₁ y₂ hy
  by_cases hy₁ : y₁ ≤ 0
  · rw [sigmaBound_of_nonpos hy₁]
    exact sigmaBound_le_one y₂
  · have hy₁_pos : 0 < y₁ := not_le.mp hy₁
    have hy₂_pos : 0 < y₂ := hy₁_pos.trans_le hy
    rw [sigmaBound_of_pos hy₁_pos, sigmaBound_of_pos hy₂_pos]
    refine min_le_min le_rfl (one_div_le_one_div_of_le (Real.sqrt_pos.mpr
      (mul_pos Real.pi_pos hy₁_pos)) ?_)
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hy Real.pi_pos.le)

end LearningRateDefs

/-! ### Markovian SKM Iteration and Poisson Noise Decomposition -/

section MarkovSKMDefs

variable {E Y Ω : Type*}

/-- Stochastic Krasnoselskii–Mann iteration with Markovian and additive noise (`eq:skm_markov`):
`x_{n+1} = x_n + α_{n+1} • (H (x_n, Y_{n+1}) - x_n + ε^{(1)}_{n+1})`. -/
noncomputable def skmIterate [AddCommGroup E] [Module ℝ E]
    (H : E → Y → E) (α : ℕ → ℝ) (Y_seq : ℕ → Ω → Y)
    (e₁ : ℕ → Ω → E) (x₀ : Ω → E) : ℕ → Ω → E
  | 0 => x₀
  | n + 1 => fun ω ↦
      skmIterate H α Y_seq e₁ x₀ n ω +
        α (n + 1) • (H (skmIterate H α Y_seq e₁ x₀ n ω) (Y_seq (n + 1) ω) -
          skmIterate H α Y_seq e₁ x₀ n ω + e₁ (n + 1) ω)

/-- Definitional equation for `skmIterate`. -/
theorem skmIterate_def [AddCommGroup E] [Module ℝ E]
    (H : E → Y → E) (α : ℕ → ℝ) (Y_seq : ℕ → Ω → Y)
    (e₁ : ℕ → Ω → E) (x₀ : Ω → E) (n : ℕ) :
    skmIterate H α Y_seq e₁ x₀ n =
      match n with
      | 0 => x₀
      | k + 1 => fun ω ↦
          skmIterate H α Y_seq e₁ x₀ k ω +
            α (k + 1) • (H (skmIterate H α Y_seq e₁ x₀ k ω) (Y_seq (k + 1) ω) -
              skmIterate H α Y_seq e₁ x₀ k ω + e₁ (k + 1) ω) := by
  cases n <;> rfl

/-- Initial value of `skmIterate`. -/
@[simp, grind =]
theorem skmIterate_zero [AddCommGroup E] [Module ℝ E]
    (H : E → Y → E) (α : ℕ → ℝ) (Y_seq : ℕ → Ω → Y)
    (e₁ : ℕ → Ω → E) (x₀ : Ω → E) :
    skmIterate H α Y_seq e₁ x₀ 0 = x₀ := by
  rfl

/-- Successor recurrence for `skmIterate`. -/
@[simp, grind =]
theorem skmIterate_succ [AddCommGroup E] [Module ℝ E]
    (H : E → Y → E) (α : ℕ → ℝ) (Y_seq : ℕ → Ω → Y)
    (e₁ : ℕ → Ω → E) (x₀ : Ω → E) (n : ℕ) (ω : Ω) :
    skmIterate H α Y_seq e₁ x₀ (n + 1) ω =
      skmIterate H α Y_seq e₁ x₀ n ω +
        α (n + 1) • (H (skmIterate H α Y_seq e₁ x₀ n ω) (Y_seq (n + 1) ω) -
          skmIterate H α Y_seq e₁ x₀ n ω + e₁ (n + 1) ω) := by
  rfl

/-- Convex-combination form of `skmIterate` at step `n + 1`. -/
theorem skmIterate_succ_eq_convex [AddCommGroup E] [Module ℝ E]
    (H : E → Y → E) (α : ℕ → ℝ) (Y_seq : ℕ → Ω → Y)
    (e₁ : ℕ → Ω → E) (x₀ : Ω → E) (n : ℕ) (ω : Ω) :
    skmIterate H α Y_seq e₁ x₀ (n + 1) ω =
      (1 - α (n + 1)) • skmIterate H α Y_seq e₁ x₀ n ω +
        α (n + 1) • (H (skmIterate H α Y_seq e₁ x₀ n ω) (Y_seq (n + 1) ω) + e₁ (n + 1) ω) := by
  rw [skmIterate_succ, sub_smul, one_smul, smul_add, smul_add, smul_sub]
  abel

/-- Stationary expected operator `h(x) = ∑ y, d_μ(y) • H(x, y)` (`def: h`). -/
def stationaryOp [AddCommGroup E] [Module ℝ E] [Fintype Y]
    (H : E → Y → E) (d : Y → ℝ) (x : E) : E :=
  ∑ y : Y, d y • H x y

/-- Definitional equation for `stationaryOp`. -/
theorem stationaryOp_def [AddCommGroup E] [Module ℝ E] [Fintype Y]
    (H : E → Y → E) (d : Y → ℝ) (x : E) :
    stationaryOp H d x = ∑ y : Y, d y • H x y := by
  rfl

/-- Pointwise evaluation of `stationaryOp`. -/
@[simp, grind =]
theorem stationaryOp_apply [AddCommGroup E] [Module ℝ E] [Fintype Y]
    (H : E → Y → E) (d : Y → ℝ) (x : E) :
    stationaryOp H d x = ∑ y : Y, d y • H x y := by
  rfl

/-- Poisson potential `ν(x, y) = ∑ y', H_dev(y, y') • H(x, y')` built from the deviation
matrix `H_dev` of the Markov chain. -/
def poissonLift [AddCommGroup E] [Module ℝ E] [Fintype Y]
    (H : E → Y → E) (H_dev : Matrix Y Y ℝ) (x : E) (y : Y) : E :=
  ∑ y' : Y, H_dev y y' • H x y'

/-- Definitional equation for `poissonLift`. -/
theorem poissonLift_def [AddCommGroup E] [Module ℝ E] [Fintype Y]
    (H : E → Y → E) (H_dev : Matrix Y Y ℝ) (x : E) (y : Y) :
    poissonLift H H_dev x y = ∑ y' : Y, H_dev y y' • H x y' := by
  rfl

/-- Pointwise evaluation of `poissonLift`. -/
@[simp, grind =]
theorem poissonLift_apply [AddCommGroup E] [Module ℝ E] [Fintype Y]
    (H : E → Y → E) (H_dev : Matrix Y Y ℝ) (x : E) (y : Y) :
    poissonLift H H_dev x y = ∑ y' : Y, H_dev y y' • H x y' := by
  rfl

/-- Markov operator `P` acting on `f : E → Y → E` in the second argument:
`(P f)(x, y) = ∑ y', P(y, y') • f(x, y')`. -/
def markovLift [AddCommGroup E] [Module ℝ E] [Fintype Y]
    (P : Matrix Y Y ℝ) (f : E → Y → E) (x : E) (y : Y) : E :=
  ∑ y' : Y, P y y' • f x y'

/-- Definitional equation for `markovLift`. -/
theorem markovLift_def [AddCommGroup E] [Module ℝ E] [Fintype Y]
    (P : Matrix Y Y ℝ) (f : E → Y → E) (x : E) (y : Y) :
    markovLift P f x y = ∑ y' : Y, P y y' • f x y' := by
  rfl

/-- Pointwise evaluation of `markovLift`. -/
@[simp, grind =]
theorem markovLift_apply [AddCommGroup E] [Module ℝ E] [Fintype Y]
    (P : Matrix Y Y ℝ) (f : E → Y → E) (x : E) (y : Y) :
    markovLift P f x y = ∑ y' : Y, P y y' • f x y' := by
  rfl

/-- Martingale difference sequence `M` from Poisson's equation (`eq:M_define`):
`M_{n+1} = ν(x_n, Y_{n+2}) - (P ν)(x_n, Y_{n+1})`, and `M_0 = 0`. -/
def poissonMartingale [AddCommGroup E] [Module ℝ E] [Fintype Y]
    (P : Matrix Y Y ℝ) (ν : E → Y → E) (x : ℕ → Ω → E) (Y_seq : ℕ → Ω → Y) : ℕ → Ω → E
  | 0 => 0
  | n + 1 => fun ω ↦ ν (x n ω) (Y_seq (n + 2) ω) - markovLift P ν (x n ω) (Y_seq (n + 1) ω)

/-- `poissonMartingale` vanishes at index `0`. -/
@[simp, grind =]
theorem poissonMartingale_zero [AddCommGroup E] [Module ℝ E] [Fintype Y]
    (P : Matrix Y Y ℝ) (ν : E → Y → E) (x : ℕ → Ω → E) (Y_seq : ℕ → Ω → Y) (ω : Ω) :
    poissonMartingale P ν x Y_seq 0 ω = 0 := by
  rfl

/-- Evaluation of `poissonMartingale` at `n + 1`. -/
@[simp, grind =]
theorem poissonMartingale_succ [AddCommGroup E] [Module ℝ E] [Fintype Y]
    (P : Matrix Y Y ℝ) (ν : E → Y → E) (x : ℕ → Ω → E) (Y_seq : ℕ → Ω → Y) (n : ℕ) (ω : Ω) :
    poissonMartingale P ν x Y_seq (n + 1) ω =
      ν (x n ω) (Y_seq (n + 2) ω) - markovLift P ν (x n ω) (Y_seq (n + 1) ω) := by
  rfl

/-- Telescoping remainder `ε^{(2)}` (`eq:e2_define`):
`ε^{(2)}_{n+1} = ν(x_n, Y_{n+1}) - ν(x_{n+1}, Y_{n+2})`, and `ε^{(2)}_0 = 0`. -/
def poissonErr2 [AddCommGroup E] (ν : E → Y → E) (x : ℕ → Ω → E) (Y_seq : ℕ → Ω → Y) :
    ℕ → Ω → E
  | 0 => 0
  | n + 1 => fun ω ↦ ν (x n ω) (Y_seq (n + 1) ω) - ν (x (n + 1) ω) (Y_seq (n + 2) ω)

/-- `poissonErr2` vanishes at index `0`. -/
@[simp, grind =]
theorem poissonErr2_zero [AddCommGroup E]
    (ν : E → Y → E) (x : ℕ → Ω → E) (Y_seq : ℕ → Ω → Y) (ω : Ω) :
    poissonErr2 ν x Y_seq 0 ω = 0 := by
  rfl

/-- Evaluation of `poissonErr2` at `n + 1`. -/
@[simp, grind =]
theorem poissonErr2_succ [AddCommGroup E]
    (ν : E → Y → E) (x : ℕ → Ω → E) (Y_seq : ℕ → Ω → Y) (n : ℕ) (ω : Ω) :
    poissonErr2 ν x Y_seq (n + 1) ω =
      ν (x n ω) (Y_seq (n + 1) ω) - ν (x (n + 1) ω) (Y_seq (n + 2) ω) := by
  rfl

/-- Smoothness remainder `ε^{(3)}` (`eq:e3_define`):
`ε^{(3)}_{n+1} = ν(x_{n+1}, Y_{n+2}) - ν(x_n, Y_{n+2})`, and `ε^{(3)}_0 = 0`. -/
def poissonErr3 [AddCommGroup E] (ν : E → Y → E) (x : ℕ → Ω → E) (Y_seq : ℕ → Ω → Y) :
    ℕ → Ω → E
  | 0 => 0
  | n + 1 => fun ω ↦ ν (x (n + 1) ω) (Y_seq (n + 2) ω) - ν (x n ω) (Y_seq (n + 2) ω)

/-- `poissonErr3` vanishes at index `0`. -/
@[simp, grind =]
theorem poissonErr3_zero [AddCommGroup E]
    (ν : E → Y → E) (x : ℕ → Ω → E) (Y_seq : ℕ → Ω → Y) (ω : Ω) :
    poissonErr3 ν x Y_seq 0 ω = 0 := by
  rfl

/-- Evaluation of `poissonErr3` at `n + 1`. -/
@[simp, grind =]
theorem poissonErr3_succ [AddCommGroup E]
    (ν : E → Y → E) (x : ℕ → Ω → E) (Y_seq : ℕ → Ω → Y) (n : ℕ) (ω : Ω) :
    poissonErr3 ν x Y_seq (n + 1) ω =
      ν (x (n + 1) ω) (Y_seq (n + 2) ω) - ν (x n ω) (Y_seq (n + 2) ω) := by
  rfl

/-- Total non-martingale noise `ξ_{n+1} = ε^{(1)}_{n+1} + ε^{(2)}_{n+1} + ε^{(3)}_{n+1}`
(`eq:xi_define`), with `ξ_0 = 0`. -/
def totalNonMartingale [AddCommGroup E] (e₁ e₂ e₃ : ℕ → Ω → E) : ℕ → Ω → E
  | 0 => 0
  | n + 1 => fun ω ↦ e₁ (n + 1) ω + e₂ (n + 1) ω + e₃ (n + 1) ω

/-- `totalNonMartingale` vanishes at index `0`. -/
@[simp, grind =]
theorem totalNonMartingale_zero [AddCommGroup E] (e₁ e₂ e₃ : ℕ → Ω → E) (ω : Ω) :
    totalNonMartingale e₁ e₂ e₃ 0 ω = 0 := by
  rfl

/-- Evaluation of `totalNonMartingale` at `n + 1`. -/
@[simp, grind =]
theorem totalNonMartingale_succ [AddCommGroup E] (e₁ e₂ e₃ : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    totalNonMartingale e₁ e₂ e₃ (n + 1) ω = e₁ (n + 1) ω + e₂ (n + 1) ω + e₃ (n + 1) ω := by
  rfl

/-- Auxiliary noise-tracking sequence `U_n` (`eq:U_n_define`):
`U_0 = 0` and `U_{n+1} = (1 - α_{n+1}) • U_n + α_{n+1} • (M_{n+1} + ξ_{n+1})`. -/
def noiseTracker [AddCommGroup E] [Module ℝ E] (α : ℕ → ℝ) (M ξ : ℕ → Ω → E) : ℕ → Ω → E
  | 0 => 0
  | n + 1 => fun ω ↦ (1 - α (n + 1)) • noiseTracker α M ξ n ω +
      α (n + 1) • (M (n + 1) ω + ξ (n + 1) ω)

/-- `noiseTracker` vanishes at index `0`. -/
@[simp, grind =]
theorem noiseTracker_zero [AddCommGroup E] [Module ℝ E]
    (α : ℕ → ℝ) (M ξ : ℕ → Ω → E) (ω : Ω) :
    noiseTracker α M ξ 0 ω = 0 := by
  rfl

/-- Successor recurrence for `noiseTracker`. -/
@[simp, grind =]
theorem noiseTracker_succ [AddCommGroup E] [Module ℝ E]
    (α : ℕ → ℝ) (M ξ : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    noiseTracker α M ξ (n + 1) ω =
      (1 - α (n + 1)) • noiseTracker α M ξ n ω + α (n + 1) • (M (n + 1) ω + ξ (n + 1) ω) := by
  rfl

/-- Averaged weighted noise sum `\bar{u}_n = ∑_{k=1}^n α_{k,n} • u_k` (`eq:Un_norm_bar_bounds`). -/
def barSum [AddCommGroup E] [Module ℝ E] (α : ℕ → ℝ) (u : ℕ → Ω → E) (n : ℕ) (ω : Ω) : E :=
  ∑ k ∈ Finset.Icc 1 n, alphaProd α k n • u k ω

/-- Definitional equation for `barSum`. -/
theorem barSum_def [AddCommGroup E] [Module ℝ E]
    (α : ℕ → ℝ) (u : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    barSum α u n ω = ∑ k ∈ Finset.Icc 1 n, alphaProd α k n • u k ω := by
  rfl

/-- `barSum` vanishes at `n = 0`. -/
@[simp, grind =]
theorem barSum_zero [AddCommGroup E] [Module ℝ E]
    (α : ℕ → ℝ) (u : ℕ → Ω → E) (ω : Ω) : barSum α u 0 ω = 0 := by
  simp [barSum_def]

/-- Successor recurrence for `barSum`. -/
@[simp, grind =]
theorem barSum_succ [AddCommGroup E] [Module ℝ E]
    (α : ℕ → ℝ) (u : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    barSum α u (n + 1) ω = (1 - α (n + 1)) • barSum α u n ω + α (n + 1) • u (n + 1) ω := by
  have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [barSum_def, barSum_def, hsplit, Finset.sum_insert (by simp), alphaProd_self, Finset.smul_sum]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [alphaProd_succ_right α (Finset.mem_Icc.mp hk).2, mul_smul]

/-- `barSum` is additive in the noise sequence. -/
theorem barSum_add [AddCommGroup E] [Module ℝ E]
    (α : ℕ → ℝ) (u v : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    barSum α (fun k ω' ↦ u k ω' + v k ω') n ω = barSum α u n ω + barSum α v n ω := by
  simp [barSum_def, smul_add, Finset.sum_add_distrib]

/-- Telescoping decomposition of `U_n` into averaged noise sums (`eq:Un_norm_bar_bounds`). -/
theorem noiseTracker_eq_barSum [AddCommGroup E] [Module ℝ E]
    (α : ℕ → ℝ) (M e₁ e₂ e₃ : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    noiseTracker α M (totalNonMartingale e₁ e₂ e₃) n ω =
      barSum α M n ω + barSum α e₁ n ω + barSum α e₂ n ω + barSum α e₃ n ω := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [noiseTracker_succ, ih, totalNonMartingale_succ, barSum_succ, barSum_succ, barSum_succ,
      barSum_succ]
    simp only [smul_add]
    abel

/-- Telescoping identity `U_n = - ∑_{k=1}^n α_k • U_{k-1} + ∑_{k=1}^n α_k • (M_k + ξ_k)`
used in the stability/ODE proof of `thm:main_conv_result`. -/
theorem noiseTracker_eq_sum_sub [AddCommGroup E] [Module ℝ E]
    (α : ℕ → ℝ) (M ξ : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    noiseTracker α M ξ n ω =
      -∑ k ∈ Finset.Icc 1 n, α k • noiseTracker α M ξ (k - 1) ω +
        ∑ k ∈ Finset.Icc 1 n, α k • (M k ω + ξ k ω) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
    rw [noiseTracker_succ, hsplit, Finset.sum_insert hnot, Finset.sum_insert hnot]
    simp only [Nat.succ_sub_one]
    rw [sub_smul, one_smul, ih]
    abel

/-- Cumulative weighted norm sum `\bar{\bar{u}}_n = ∑_{k=1}^n α_k ‖\bar{u}_{k-1}‖`
(`eq:sumUn_derivation`). -/
def doubleBarSum {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (α : ℕ → ℝ) (u : ℕ → Ω → F) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, α k * ‖barSum α u (k - 1) ω‖

/-- Definitional equation for `doubleBarSum`. -/
theorem doubleBarSum_def {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (α : ℕ → ℝ) (u : ℕ → Ω → F) (n : ℕ) (ω : Ω) :
    doubleBarSum α u n ω = ∑ k ∈ Finset.Icc 1 n, α k * ‖barSum α u (k - 1) ω‖ := by
  rfl

/-- `doubleBarSum` vanishes at `n = 0`. -/
@[simp, grind =]
theorem doubleBarSum_zero {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (α : ℕ → ℝ) (u : ℕ → Ω → F) (ω : Ω) :
    doubleBarSum α u 0 ω = 0 := by
  simp [doubleBarSum_def]

/-- Successor recurrence for `doubleBarSum`. -/
@[simp, grind =]
theorem doubleBarSum_succ {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (α : ℕ → ℝ) (u : ℕ → Ω → F) (n : ℕ) (ω : Ω) :
    doubleBarSum α u (n + 1) ω =
      doubleBarSum α u n ω + α (n + 1) * ‖barSum α u n ω‖ := by
  have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [doubleBarSum_def, doubleBarSum_def, hsplit, Finset.sum_insert (by simp),
    Nat.succ_sub_one, add_comm]

/-- `doubleBarSum` is monotone in `n` when `α k ≥ 0`. -/
theorem doubleBarSum_mono {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℕ → ℝ} (hα : ∀ k, 0 ≤ α k) (u : ℕ → Ω → F) (ω : Ω) :
    Monotone (fun n ↦ doubleBarSum α u n ω) :=
  monotone_nat_of_le_succ fun n ↦ by
    rw [doubleBarSum_succ]
    exact le_add_of_nonneg_right (mul_nonneg (hα (n + 1)) (norm_nonneg _))

end MarkovSKMDefs

/-! ### Iterates `z_n = x_n - U_n` as Inexact Krasnoselskii–Mann -/

section IKMReduction

variable {E Y Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype Y]

/-- Assuming Poisson's equation `(1 - P) ν = H - h`, the shifted sequence `z_n = x_n - U_n`
satisfies the inexact Krasnoselskii–Mann recurrence `Optimization.inexactKM` with step sizes
`k ↦ α (k + 1)` and perturbations `k ↦ α (k + 1) • (h (x_k) - h (z_k))`. -/
theorem skmIterate_sub_noiseTracker_eq_inexactKM
    {H : E → Y → E} {α : ℕ → ℝ} {Y_seq : ℕ → Ω → Y} {e₁ : ℕ → Ω → E} {x₀ : Ω → E}
    {P : Matrix Y Y ℝ} {d : Y → ℝ} {H_dev : Matrix Y Y ℝ}
    (hPois : ∀ x y, poissonLift H H_dev x y - markovLift P (poissonLift H H_dev) x y =
      H x y - stationaryOp H d x) (ω : Ω) :
    let x := skmIterate H α Y_seq e₁ x₀
    let ν := poissonLift H H_dev
    let M := poissonMartingale P ν x Y_seq
    let e₂ := poissonErr2 ν x Y_seq
    let e₃ := poissonErr3 ν x Y_seq
    let ξ := totalNonMartingale e₁ e₂ e₃
    let U := noiseTracker α M ξ
    let h := stationaryOp H d
    let z := fun n ↦ x n ω - U n ω
    let err := fun k ↦ α (k + 1) • (h (x k ω) - h (z k))
    ∀ n, z n = Optimization.inexactKM h (fun k ↦ α (k + 1)) err (x₀ ω) n := by
  intro x ν M e₂ e₃ ξ U h z err n
  have hz0 : z 0 = x₀ ω := by simp [z, x, U]
  rw [← hz0]
  refine Optimization.eq_inexactKM_of_succ (x := z) (fun k ↦ ?_) n
  have hdec : H (x k ω) (Y_seq (k + 1) ω) - h (x k ω) =
      M (k + 1) ω + e₂ (k + 1) ω + e₃ (k + 1) ω := by
    have hp := hPois (x k ω) (Y_seq (k + 1) ω)
    simp only [M, e₂, e₃, poissonMartingale_succ, poissonErr2_succ, poissonErr3_succ]
    rw [← hp]
    abel
  have hstep : x (k + 1) ω = (1 - α (k + 1)) • x k ω +
      α (k + 1) • (h (x k ω) + M (k + 1) ω + ξ (k + 1) ω) := by
    dsimp only [x]
    rw [skmIterate_succ_eq_convex]
    have hH : H (x k ω) (Y_seq (k + 1) ω) + e₁ (k + 1) ω =
        h (x k ω) + M (k + 1) ω + ξ (k + 1) ω := by
      simp only [ξ, totalNonMartingale_succ]
      rw [eq_add_of_sub_eq' hdec]
      abel
    rw [hH]
  have hU : U (k + 1) ω = (1 - α (k + 1)) • U k ω +
      α (k + 1) • (M (k + 1) ω + ξ (k + 1) ω) := noiseTracker_succ α M ξ k ω
  change x (k + 1) ω - U (k + 1) ω =
    (1 - α (k + 1)) • (x k ω - U k ω) + α (k + 1) • h (z k) +
      α (k + 1) • (h (x k ω) - h (z k))
  rw [hstep, hU]
  simp only [smul_add, smul_sub]
  abel

end IKMReduction

end Papers.arxiv_2409_19546
