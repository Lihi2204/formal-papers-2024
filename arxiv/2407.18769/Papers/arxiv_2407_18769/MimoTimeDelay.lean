module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhanhao Zhang, Steen Hørsholt, John Bagterp
   Jørgensen, "Numerical Discretization Methods for the Discounted Linear Quadratic Control
   Problem", arXiv:2407.18769v1, https://arxiv.org/abs/2407.18769. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.Basic
public import Papers.arxiv_2407_18769.TimeDelay

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# MIMO Multi-Delay State-Space Assembly and Exact Discretization

Formalization of the continuous-to-discrete multi-delay MIMO formulation in Section 2.2 of
Zhanhao Zhang, Steen Hørsholt, and John Bagterp Jørgensen, *Numerical Discretization Methods for
the Discounted Linear Quadratic Control Problem* (`arXiv:2407.18769v1`), proved under standard
Lean axioms:
1. Ceiling-based decomposition `τ / Ts = m - v` with `m ∈ ℕ` and `0 ≤ v < 1` (`delayIntPart`,
   `delayFracAdvance`, `delay_decomposition_unique`) and delayed zero-order hold input (`uCont`).
2. Historical input vectors (`uHist`, `uAug`), selectors (`augInputSelect`, `augInputSelectMat`),
   shift operators (`histShiftIA`, `histShiftIB`), MIMO matrices (`mimoAc`, `mimoV`, `mimoB1c`,
   `mimoB2c`, `mimoCc`, `mimoDo`), slices (`mimoBo1`, `mimoBo2`, `mimoDo1`, `mimoDo2`), and
   augmented discrete matrices (`mimoAugA`, `mimoAugB`, `mimoAugC`, `mimoAugD`).
3. Exact state transition, augmented trajectory recurrence, and sampled output for arbitrary
   nonnegative channel delays `0 ≤ τ_{ij}` (`mimo_discrete_state_step_exact`).
4. Exact discounted LQ cost discretization for integer-multiple delays `τ_{ij} = m_{ij} Ts`
   (`mimo_integer_delay_cost_equivalence`), augmented-state weight reassociation (`mimoAugQ`,
   `mimoAugM`, `noDelayDiscreteStageCost_mimoAug_eq`), and single-delay specialization
   (`single_integer_delay_cost_equivalence`).

## Main declarations

- `delayIntPart`, `delayFracAdvance`, `delay_decomposition_unique`, `uCont`.
- `TDStateIdx`, `mimoStateVec`, `mimoChannelOutput`, `mimoOutput`, `uHist`, `uAug`,
  `augInputSelect`, `augInputSelectMat`, `histShiftIA`, `histShiftIB`.
- `mimoAc`, `mimoV`, `mimoB1c`, `mimoB2c`, `mimoCc`, `mimoDo`, `mimoBo1`, `mimoBo2`, `mimoDo1`,
  `mimoDo2`, `mimoAugA`, `mimoAugB`, `mimoAugC`, `mimoAugD`.
- `mimo_discrete_state_step_exact`, `mimo_integer_delay_cost_equivalence`, `mimoAugQ`, `mimoAugM`,
  `noDelayDiscreteStageCost_mimoAug_eq`, `single_integer_delay_cost_equivalence`.

## Source correspondence

- `tex/IntroductionZhaz.tex`:
  - Eq. `\label{eq:ContinuousTime-DiscountedLQOCP-TimeDelay}`:
    `single_integer_delay_cost_equivalence`.
  - Eq. `\label{eq:Deterministic-ContinuousTimeDelayStateSpaceMIMO}`,
    `\label{eq:AandB1andB2}`: `delayIntPart`, `delayFracAdvance`, `TDStateIdx`, `mimoStateVec`,
    `mimoChannelOutput`, `mimoOutput`, `uCont`, `uHist`, `uAug`, `augInputSelect`, `histShiftIA`,
    `histShiftIB`, `mimoAc`, `mimoV`, `mimoB1c`, `mimoB2c`, `mimoCc`, `mimoDo`, `mimoBo1`,
    `mimoBo2`, `mimoDo1`, `mimoDo2`, `mimoAugA`, `mimoAugB`, `mimoAugC`, `mimoAugD`,
    `mimo_discrete_state_step_exact`.
  - Proposition `\label{prop:DiscretizationoftheLQOCPWithTimeDelays}`:
    `mimo_integer_delay_cost_equivalence`, `mimoAugQ`, `mimoAugM`,
    `noDelayDiscreteStageCost_mimoAug_eq`.

## Formalization Notes

- `IntroductionZhaz.tex:315` defines `u_{j, k - (\bar m + 1) + p} = e_j E_{\bar m+1}^p \tilde u_k`,
  under which `E_{\bar m+1}^{m_{ij}}` and `E_{\bar m+1}^{m_{ij}+1}` at lines `272, 306, 309`
  select `k - \bar m - 1 + m_{ij}` rather than `k - m_{ij}` and `k - m_{ij} + 1` (intended
  1-based indices `p = \bar m + 1 - m_{ij}` and `p = \bar m + 2 - m_{ij}`); `augInputSelect`,
  `mimoB1c`, `mimoB2c`, and `mimoDo` select the exact indices `k - m_{ij}` and `k - m_{ij} + 1`.
- `IntroductionZhaz.tex:371-377` applies `z(t) = [C_c D_o] \Gamma(t) [x_k; \tilde u_k]` on
  `[0, T_s]`; this holds for integer delays `V = 0` (`mimo_integer_delay_cost_equivalence`), while
  fractional delays `0 < v_{ij} < 1` switch inputs inside `(t_k, t_{k+1})` (counterexample in
  `Counterexamples.lean`).
-/

public section

open MeasureTheory NormedSpace
open scoped Matrix

namespace Papers.arxiv_2407_18769

/-! ### 1. Integer-ceiling and fractional-advance delay decomposition -/

section DelayDecomposition

/-- Nonnegative integer ceiling component `m = ⌈τ / Ts⌉₊` of a normalized time delay `τ / Ts`. -/
noncomputable def delayIntPart (τ Ts : ℝ) : ℕ := ⌈τ / Ts⌉₊

/-- Definitional unfolding of `delayIntPart`. -/
lemma delayIntPart_def (τ Ts : ℝ) : delayIntPart τ Ts = ⌈τ / Ts⌉₊ := by rfl

/-- Fractional advance component `v = m - τ / Ts` satisfying `τ / Ts = m - v`. -/
noncomputable def delayFracAdvance (τ Ts : ℝ) : ℝ := (delayIntPart τ Ts : ℝ) - τ / Ts

/-- Definitional unfolding of `delayFracAdvance`. -/
lemma delayFracAdvance_def (τ Ts : ℝ) :
    delayFracAdvance τ Ts = (delayIntPart τ Ts : ℝ) - τ / Ts := by rfl

/-- The fractional advance `delayFracAdvance τ Ts` is always nonnegative. -/
theorem delayFracAdvance_nonneg (τ Ts : ℝ) : 0 ≤ delayFracAdvance τ Ts := by
  rw [delayFracAdvance_def, delayIntPart_def]; exact sub_nonneg.mpr (Nat.le_ceil (τ / Ts))

/-- For `0 ≤ τ` and `0 < Ts`, the fractional advance satisfies `delayFracAdvance τ Ts < 1`. -/
theorem delayFracAdvance_lt_one {τ Ts : ℝ} (hτ : 0 ≤ τ) (hTs : 0 < Ts) :
    delayFracAdvance τ Ts < 1 := by
  rw [delayFracAdvance_def, delayIntPart_def]
  linarith [Nat.ceil_lt_add_one (div_nonneg hτ hTs.le)]

/-- Exact reconstruction `(m - v) * Ts = τ` from `delayIntPart` and `delayFracAdvance`. -/
theorem delayIntPart_sub_delayFracAdvance_mul {τ Ts : ℝ} (hTs : 0 < Ts) :
    ((delayIntPart τ Ts : ℝ) - delayFracAdvance τ Ts) * Ts = τ := by
  rw [delayFracAdvance_def, sub_sub_cancel, div_mul_cancel₀ τ hTs.ne']

/-- At zero delay `τ = 0`, the integer delay component vanishes. -/
@[simp, grind =]
theorem delayIntPart_zero (Ts : ℝ) : delayIntPart 0 Ts = 0 := by simp [delayIntPart_def]

/-- At zero delay `τ = 0`, the fractional advance component vanishes. -/
@[simp, grind =]
theorem delayFracAdvance_zero (Ts : ℝ) : delayFracAdvance 0 Ts = 0 := by
  simp [delayFracAdvance_def, delayIntPart_zero]

/-- For an integer multiple `τ = m * Ts` with `0 < Ts`, `delayIntPart` recovers `m`. -/
@[simp]
theorem delayIntPart_nat_mul (m : ℕ) {Ts : ℝ} (hTs : 0 < Ts) :
    delayIntPart ((m : ℝ) * Ts) Ts = m := by
  rw [delayIntPart_def, mul_div_cancel_right₀ (m : ℝ) hTs.ne', Nat.ceil_natCast]

/-- For an integer multiple `τ = m * Ts` with `0 < Ts`, `delayFracAdvance` vanishes. -/
@[simp]
theorem delayFracAdvance_nat_mul (m : ℕ) {Ts : ℝ} (hTs : 0 < Ts) :
    delayFracAdvance ((m : ℝ) * Ts) Ts = 0 := by
  rw [delayFracAdvance_def, delayIntPart_nat_mul m hTs, mul_div_cancel_right₀ (m : ℝ) hTs.ne',
    sub_self]

/-- When `0 ≤ τ` and `0 < Ts`, `delayIntPart τ Ts = 0` holds if and only if `τ = 0`. -/
theorem delayIntPart_eq_zero_iff {τ Ts : ℝ} (hτ : 0 ≤ τ) (hTs : 0 < Ts) :
    delayIntPart τ Ts = 0 ↔ τ = 0 := by
  rw [delayIntPart_def, Nat.ceil_eq_zero]
  exact ⟨fun hle ↦ le_antisymm (by linarith [(div_le_iff₀ hTs).mp hle]) hτ,
    by rintro rfl; simp⟩

/-- Uniqueness of `τ = (m - v) * Ts` with `m : ℕ` and `0 ≤ v < 1` for `0 < Ts`. -/
theorem delay_decomposition_unique {τ Ts : ℝ} (hTs : 0 < Ts) {m : ℕ} {v : ℝ}
    (hv0 : 0 ≤ v) (hv1 : v < 1) (heq : ((m : ℝ) - v) * Ts = τ) :
    m = delayIntPart τ Ts ∧ v = delayFracAdvance τ Ts := by
  have hdiv : τ / Ts = (m : ℝ) - v := by rw [← heq, mul_div_cancel_right₀ _ hTs.ne']
  have hm : m = delayIntPart τ Ts := by
    rw [delayIntPart_def, hdiv]
    rcases eq_or_ne m 0 with rfl | hm0
    · symm; rw [Nat.ceil_eq_zero]; push_cast; linarith
    · symm; rw [Nat.ceil_eq_iff hm0, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hm0), Nat.cast_one]
      exact ⟨by linarith, by linarith⟩
  refine ⟨hm, ?_⟩
  rw [delayFracAdvance_def, ← hm, hdiv]; ring

/-- Continuous-time zero-order hold input `u(t) = u_{⌊(t - t₀) / Ts⌋}` generated from a two-sided
discrete-time sequence `u : ℤ → ιu → ℝ`. -/
noncomputable def uCont {ιu : Type*} (u : ℤ → ιu → ℝ) (t₀ Ts t : ℝ) : ιu → ℝ :=
  u ⌊(t - t₀) / Ts⌋

/-- Definitional unfolding of `uCont`. -/
lemma uCont_def {ιu : Type*} (u : ℤ → ιu → ℝ) (t₀ Ts t : ℝ) :
    uCont u t₀ Ts t = u ⌊(t - t₀) / Ts⌋ := by rfl

/-- Componentwise evaluation of `uCont`. -/
@[simp, grind =]
lemma uCont_apply {ιu : Type*} (u : ℤ → ιu → ℝ) (t₀ Ts t : ℝ) (j : ιu) :
    uCont u t₀ Ts t j = u ⌊(t - t₀) / Ts⌋ j := by rfl

/-- On `[t₀ + n * Ts, t₀ + (n + 1) * Ts)` with `0 < Ts`, `uCont` equals `u n`. -/
lemma uCont_eq_of_mem_Ico {ιu : Type*} (u : ℤ → ιu → ℝ) {t₀ Ts t : ℝ} (hTs : 0 < Ts) (n : ℤ)
    (ht : t ∈ Set.Ico (t₀ + (n : ℝ) * Ts) (t₀ + ((n : ℝ) + 1) * Ts)) :
    uCont u t₀ Ts t = u n := by
  rw [uCont_def]; congr 1; rw [Int.floor_eq_iff, le_div_iff₀ hTs, div_lt_iff₀ hTs]
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- At `t = t₀ + k * Ts` with `0 ≤ τ` and `0 < Ts`, `uCont u t₀ Ts (t - τ)` equals
`u (k - delayIntPart τ Ts)`. -/
lemma uCont_sub_delay_at_node {ιu : Type*} (u : ℤ → ιu → ℝ) {t₀ Ts τ : ℝ}
    (hτ : 0 ≤ τ) (hTs : 0 < Ts) (k : ℤ) :
    uCont u t₀ Ts (t₀ + (k : ℝ) * Ts - τ) = u (k - (delayIntPart τ Ts : ℤ)) := by
  apply uCont_eq_of_mem_Ico u hTs
  have htau := delayIntPart_sub_delayFracAdvance_mul (τ := τ) hTs
  have hv0 := delayFracAdvance_nonneg τ Ts
  have hv1 := delayFracAdvance_lt_one hτ hTs
  exact ⟨by push_cast; nlinarith, by push_cast; nlinarith⟩

/-- On `[t_k, t_k + (1 - v) * Ts)` where `t_k = t₀ + k * Ts` and `v = delayFracAdvance τ Ts`,
the delayed input `uCont u t₀ Ts (t - τ)` equals `u (k - delayIntPart τ Ts)`. -/
lemma uCont_sub_delay_left {ιu : Type*} (u : ℤ → ιu → ℝ) {t₀ Ts τ t : ℝ} (hTs : 0 < Ts) (k : ℤ)
    (ht : t ∈ Set.Ico (t₀ + (k : ℝ) * Ts)
      (t₀ + (k : ℝ) * Ts + (1 - delayFracAdvance τ Ts) * Ts)) :
    uCont u t₀ Ts (t - τ) = u (k - (delayIntPart τ Ts : ℤ)) := by
  apply uCont_eq_of_mem_Ico u hTs
  have htau := delayIntPart_sub_delayFracAdvance_mul (τ := τ) hTs
  have hv0 := delayFracAdvance_nonneg τ Ts
  exact ⟨by push_cast; nlinarith [ht.1], by push_cast; nlinarith [ht.2]⟩

/-- On `[t_k + (1 - v) * Ts, t_k + Ts)` with `0 ≤ τ` and `0 < Ts`, the delayed input
`uCont u t₀ Ts (t - τ)` equals `u (k - delayIntPart τ Ts + 1)`. -/
lemma uCont_sub_delay_right {ιu : Type*} (u : ℤ → ιu → ℝ) {t₀ Ts τ t : ℝ}
    (hτ : 0 ≤ τ) (hTs : 0 < Ts) (k : ℤ)
    (ht : t ∈ Set.Ico (t₀ + (k : ℝ) * Ts + (1 - delayFracAdvance τ Ts) * Ts)
      (t₀ + ((k : ℝ) + 1) * Ts)) :
    uCont u t₀ Ts (t - τ) = u (k - (delayIntPart τ Ts : ℤ) + 1) := by
  apply uCont_eq_of_mem_Ico u hTs
  have htau := delayIntPart_sub_delayFracAdvance_mul (τ := τ) hTs
  have hv1 := delayFracAdvance_lt_one hτ hTs
  exact ⟨by push_cast; nlinarith [ht.1], by push_cast; nlinarith [ht.2]⟩

end DelayDecomposition

/-! ### 2. Historical input vectors, shift operators, and MIMO state-space assembly -/

section MimoAssembly

variable {ιz ιu : Type*} {ιx : ιz → ιu → Type*}

/-- Stacked channel state index `Σ p : ιz × ιu, ιx p.1 p.2` across output-input channel pairs. -/
abbrev TDStateIdx (ιx : ιz → ιu → Type*) : Type _ := Σ p : ιz × ιu, ιx p.1 p.2

/-- Stacked MIMO channel state vector `x(t)` assembling `x i j t` across all `(i, j)` channels. -/
def mimoStateVec (x : ∀ i j, ℝ → ιx i j → ℝ) (t : ℝ) : TDStateIdx ιx → ℝ :=
  fun ⟨p, r⟩ ↦ x p.1 p.2 t r

/-- Definitional unfolding of `mimoStateVec`. -/
lemma mimoStateVec_def (x : ∀ i j, ℝ → ιx i j → ℝ) (t : ℝ) :
    mimoStateVec x t = fun ⟨p, r⟩ ↦ x p.1 p.2 t r := by rfl

/-- Componentwise evaluation of `mimoStateVec`. -/
@[simp, grind =]
lemma mimoStateVec_apply (x : ∀ i j, ℝ → ιx i j → ℝ) (t : ℝ) (p : ιz × ιu) (r : ιx p.1 p.2) :
    mimoStateVec x t ⟨p, r⟩ = x p.1 p.2 t r := by rfl

/-- Continuous-time SISO channel output `C_{c,ij} x_{ij}(t) + D_{c,ij} u_j(t - τ_{ij})`. -/
def mimoChannelOutput [∀ i j, Fintype (ιx i j)] (Cc : ∀ i j, ιx i j → ℝ) (Dc : ιz → ιu → ℝ)
    (x : ∀ i j, ℝ → ιx i j → ℝ) (u : ℝ → ιu → ℝ) (τ : ιz → ιu → ℝ) (i : ιz) (j : ιu) (t : ℝ) :
    ℝ := dotProduct (Cc i j) (x i j t) + Dc i j * u (t - τ i j) j

/-- Definitional unfolding of `mimoChannelOutput`. -/
lemma mimoChannelOutput_def [∀ i j, Fintype (ιx i j)] (Cc : ∀ i j, ιx i j → ℝ)
    (Dc : ιz → ιu → ℝ) (x : ∀ i j, ℝ → ιx i j → ℝ) (u : ℝ → ιu → ℝ) (τ : ιz → ιu → ℝ)
    (i : ιz) (j : ιu) (t : ℝ) :
    mimoChannelOutput Cc Dc x u τ i j t =
      dotProduct (Cc i j) (x i j t) + Dc i j * u (t - τ i j) j := by rfl

/-- Continuous-time MIMO output `z(t)` summing channel outputs `z_{ij}(t)` over `j : ιu`. -/
def mimoOutput [Fintype ιu] [∀ i j, Fintype (ιx i j)] (Cc : ∀ i j, ιx i j → ℝ)
    (Dc : ιz → ιu → ℝ) (x : ∀ i j, ℝ → ιx i j → ℝ) (u : ℝ → ιu → ℝ) (τ : ιz → ιu → ℝ)
    (t : ℝ) : ιz → ℝ := fun i ↦ ∑ j : ιu, mimoChannelOutput Cc Dc x u τ i j t

/-- Definitional unfolding of `mimoOutput`. -/
lemma mimoOutput_def [Fintype ιu] [∀ i j, Fintype (ιx i j)] (Cc : ∀ i j, ιx i j → ℝ)
    (Dc : ιz → ιu → ℝ) (x : ∀ i j, ℝ → ιx i j → ℝ) (u : ℝ → ιu → ℝ) (τ : ιz → ιu → ℝ) (t : ℝ) :
    mimoOutput Cc Dc x u τ t = fun i ↦ ∑ j : ιu, mimoChannelOutput Cc Dc x u τ i j t := by rfl

/-- Componentwise evaluation of `mimoOutput`. -/
@[simp, grind =]
lemma mimoOutput_apply [Fintype ιu] [∀ i j, Fintype (ιx i j)] (Cc : ∀ i j, ιx i j → ℝ)
    (Dc : ιz → ιu → ℝ) (x : ∀ i j, ℝ → ιx i j → ℝ) (u : ℝ → ιu → ℝ) (τ : ιz → ιu → ℝ)
    (t : ℝ) (i : ιz) :
    mimoOutput Cc Dc x u τ t i = ∑ j : ιu, mimoChannelOutput Cc Dc x u τ i j t := by rfl

/-- Historical input vector `u_{o,k} = [u_{k - m̄}, ..., u_{k - 1}]` on `Fin mBar × ιu`. -/
def uHist (u : ℤ → ιu → ℝ) (mBar : ℕ) (k : ℤ) : Fin mBar × ιu → ℝ :=
  fun p ↦ u (k - (mBar : ℤ) + (p.1 : ℤ)) p.2

/-- Definitional unfolding of `uHist`. -/
lemma uHist_def (u : ℤ → ιu → ℝ) (mBar : ℕ) (k : ℤ) :
    uHist u mBar k = fun p ↦ u (k - (mBar : ℤ) + (p.1 : ℤ)) p.2 := by rfl

/-- Componentwise evaluation of `uHist`. -/
@[simp, grind =]
lemma uHist_apply (u : ℤ → ιu → ℝ) (mBar : ℕ) (k : ℤ) (p : Fin mBar × ιu) :
    uHist u mBar k p = u (k - (mBar : ℤ) + (p.1 : ℤ)) p.2 := by rfl

/-- Augmented discrete input `ũ_k = [u_{o,k}; u_k]` stacking `uHist u mBar k` above `u k`. -/
def uAug (u : ℤ → ιu → ℝ) (mBar : ℕ) (k : ℤ) : ((Fin mBar × ιu) ⊕ ιu) → ℝ :=
  Sum.elim (uHist u mBar k) (u k)

/-- Definitional unfolding of `uAug`. -/
lemma uAug_def (u : ℤ → ιu → ℝ) (mBar : ℕ) (k : ℤ) :
    uAug u mBar k = Sum.elim (uHist u mBar k) (u k) := by rfl

/-- Historical component evaluation of `uAug`. -/
@[simp, grind =]
lemma uAug_apply_inl (u : ℤ → ιu → ℝ) (mBar : ℕ) (k : ℤ) (p : Fin mBar × ιu) :
    uAug u mBar k (Sum.inl p) = uHist u mBar k p := by rfl

/-- Current-input component evaluation of `uAug`. -/
@[simp, grind =]
lemma uAug_apply_inr (u : ℤ → ιu → ℝ) (mBar : ℕ) (k : ℤ) (j : ιu) :
    uAug u mBar k (Sum.inr j) = u k j := by rfl

/-- Selector row vector extracting `u (k - m) j` from `uAug u mBar k` for any `m ≤ mBar`. -/
def augInputSelect (mBar m : ℕ) [DecidableEq ιu] (j : ιu) : ((Fin mBar × ιu) ⊕ ιu) → ℝ
  | Sum.inl p => if m ≠ 0 ∧ p.1.1 = mBar - m ∧ p.2 = j then 1 else 0
  | Sum.inr j' => if m = 0 ∧ j' = j then 1 else 0

/-- Definitional unfolding of `augInputSelect`. -/
lemma augInputSelect_def (mBar m : ℕ) [DecidableEq ιu] (j : ιu) :
    augInputSelect mBar m j = fun col ↦ match col with
      | Sum.inl p => if m ≠ 0 ∧ p.1.1 = mBar - m ∧ p.2 = j then 1 else 0
      | Sum.inr j' => if m = 0 ∧ j' = j then 1 else 0 := by rfl

/-- Historical-slot evaluation of `augInputSelect`. -/
@[simp, grind =]
lemma augInputSelect_apply_inl (mBar m : ℕ) [DecidableEq ιu] (j : ιu) (p : Fin mBar × ιu) :
    augInputSelect mBar m j (Sum.inl p) =
      if m ≠ 0 ∧ p.1.1 = mBar - m ∧ p.2 = j then 1 else 0 := by rfl

/-- Current-slot evaluation of `augInputSelect`. -/
@[simp, grind =]
lemma augInputSelect_apply_inr (mBar m : ℕ) [DecidableEq ιu] (j j' : ιu) :
    augInputSelect mBar m j (Sum.inr j') = if m = 0 ∧ j' = j then 1 else 0 := by rfl

/-- Inner product of `augInputSelect mBar m j` with `uAug u mBar k` for `m ≤ mBar`. -/
@[simp]
theorem dotProduct_augInputSelect_uAug [Fintype ιu] [DecidableEq ιu]
    (u : ℤ → ιu → ℝ) {mBar m : ℕ} (hm : m ≤ mBar) (k : ℤ) (j : ιu) :
    dotProduct (augInputSelect mBar m j) (uAug u mBar k) = u (k - (m : ℤ)) j := by
  rw [uAug_def]
  simp only [dotProduct, Fintype.sum_sum_type, augInputSelect_apply_inl, augInputSelect_apply_inr,
    Sum.elim_inl, Sum.elim_inr]
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · have hlt : mBar - m < mBar := by omega
    have hright : (∑ x : ιu, (if m = 0 ∧ x = j then (1 : ℝ) else 0) * u k x) = 0 := by simp [hm0]
    rw [hright, add_zero]
    let p₀ : Fin mBar × ιu := (⟨mBar - m, hlt⟩, j)
    rw [Finset.sum_eq_single p₀]
    · simp only [p₀, hm0, ne_eq, not_false_eq_true, and_self, ↓reduceIte, one_mul, uHist_apply]
      exact congr_arg (fun z ↦ u z j) (by rw [Int.ofNat_sub hm]; ring)
    · intro p _ hp
      have hne : ¬(m ≠ 0 ∧ p.1.1 = mBar - m ∧ p.2 = j) := by
        rintro ⟨_, h1, h2⟩; apply hp; ext <;> assumption
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ p₀) hmem

/-- Block-matrix selector extracting `u (k - m)` from `uAug u mBar k` for `m ≤ mBar`. -/
def augInputSelectMat (mBar m : ℕ) [DecidableEq ιu] : Matrix ιu ((Fin mBar × ιu) ⊕ ιu) ℝ :=
  Matrix.of fun j col ↦ augInputSelect mBar m j col

/-- Definitional unfolding of `augInputSelectMat`. -/
lemma augInputSelectMat_def (mBar m : ℕ) [DecidableEq ιu] :
    augInputSelectMat (ιu := ιu) mBar m = Matrix.of fun j col ↦ augInputSelect mBar m j col := by
  rfl

/-- Entrywise evaluation of `augInputSelectMat`. -/
@[simp, grind =]
lemma augInputSelectMat_apply (mBar m : ℕ) [DecidableEq ιu]
    (j : ιu) (col : (Fin mBar × ιu) ⊕ ιu) :
    augInputSelectMat mBar m j col = augInputSelect mBar m j col := by rfl

/-- Action of `augInputSelectMat mBar m` on `uAug u mBar k` for `m ≤ mBar`. -/
@[simp]
theorem augInputSelectMat_mulVec_uAug [Fintype ιu] [DecidableEq ιu]
    (u : ℤ → ιu → ℝ) {mBar m : ℕ} (hm : m ≤ mBar) (k : ℤ) :
    augInputSelectMat mBar m *ᵥ uAug u mBar k = u (k - (m : ℤ)) := by
  ext j; exact dotProduct_augInputSelect_uAug u hm k j

/-- Historical-state shift matrix `I_A` shifting `[u_{k - m̄}, ..., u_{k - 1}]` upward by one
block slot. -/
def histShiftIA (mBar : ℕ) [DecidableEq ιu] : Matrix (Fin mBar × ιu) (Fin mBar × ιu) ℝ :=
  Matrix.of fun p q ↦ if q.1.1 = p.1.1 + 1 ∧ p.2 = q.2 then 1 else 0

/-- Definitional unfolding of `histShiftIA`. -/
lemma histShiftIA_def (mBar : ℕ) [DecidableEq ιu] :
    histShiftIA (ιu := ιu) mBar =
      Matrix.of fun p q ↦ if q.1.1 = p.1.1 + 1 ∧ p.2 = q.2 then 1 else 0 := by rfl

/-- Entrywise evaluation of `histShiftIA`. -/
@[simp, grind =]
lemma histShiftIA_apply (mBar : ℕ) [DecidableEq ιu] (p q : Fin mBar × ιu) :
    histShiftIA mBar p q = if q.1.1 = p.1.1 + 1 ∧ p.2 = q.2 then 1 else 0 := by rfl

/-- Current-input injection matrix `I_B = [0; ...; 0; I]` placing `u_k` into the final slot. -/
def histShiftIB (mBar : ℕ) [DecidableEq ιu] : Matrix (Fin mBar × ιu) ιu ℝ :=
  Matrix.of fun p j ↦ if p.1.1 + 1 = mBar ∧ p.2 = j then 1 else 0

/-- Definitional unfolding of `histShiftIB`. -/
lemma histShiftIB_def (mBar : ℕ) [DecidableEq ιu] :
    histShiftIB (ιu := ιu) mBar =
      Matrix.of fun p j ↦ if p.1.1 + 1 = mBar ∧ p.2 = j then 1 else 0 := by rfl

/-- Entrywise evaluation of `histShiftIB`. -/
@[simp, grind =]
lemma histShiftIB_apply (mBar : ℕ) [DecidableEq ιu] (p : Fin mBar × ιu) (j : ιu) :
    histShiftIB mBar p j = if p.1.1 + 1 = mBar ∧ p.2 = j then 1 else 0 := by rfl

/-- Exact one-step shift identity `I_A u_{o,k} + I_B u_k = u_{o,k+1}` for all `mBar : ℕ`. -/
@[simp]
theorem histShiftIA_mulVec_add_histShiftIB_mulVec [Fintype ιu] [DecidableEq ιu]
    (u : ℤ → ιu → ℝ) (mBar : ℕ) (k : ℤ) :
    histShiftIA mBar *ᵥ uHist u mBar k + histShiftIB mBar *ᵥ u k = uHist u mBar (k + 1) := by
  ext ⟨p, j⟩
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, histShiftIA_apply, histShiftIB_apply,
    uHist_apply]
  by_cases hlast : p.1 + 1 = mBar
  · have hA : (∑ q : Fin mBar × ιu,
        (if q.1.1 = p.1 + 1 ∧ j = q.2 then (1 : ℝ) else 0) *
          u (k - (mBar : ℤ) + (q.1.1 : ℤ)) q.2) = 0 :=
      Finset.sum_eq_zero fun q _ ↦ by have hne : q.1.1 ≠ p.1 + 1 := by omega
                                      simp [hne]
    rw [hA, zero_add]
    simp only [hlast, true_and, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    have hlastZ : (mBar : ℤ) = (p.1 : ℤ) + 1 := by exact_mod_cast hlast.symm
    exact congr_arg (fun z ↦ u z j) (by linarith)
  · have hlt : p.1 + 1 < mBar := by omega
    have hB : (∑ x : ιu, (if p.1 + 1 = mBar ∧ j = x then (1 : ℝ) else 0) * u k x) = 0 := by
      simp [hlast]
    rw [hB, add_zero]
    let q₀ : Fin mBar × ιu := (⟨p.1 + 1, hlt⟩, j)
    rw [Finset.sum_eq_single q₀]
    · simp only [q₀, and_self, ↓reduceIte, one_mul]
      exact congr_arg (fun z ↦ u z j) (by push_cast; ring)
    · intro q _ hq
      have hne : ¬(q.1.1 = p.1 + 1 ∧ j = q.2) := by
        rintro ⟨h1, h2⟩; exact hq (Prod.ext (Fin.ext h1) h2.symm)
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ q₀) hmem

/-- Block-diagonal MIMO state generator `A_c = diag_{i,j}(A_{c,ij})`. -/
def mimoAc [DecidableEq ιz] [DecidableEq ιu] (Ac : ∀ i j, Matrix (ιx i j) (ιx i j) ℝ) :
    Matrix (TDStateIdx ιx) (TDStateIdx ιx) ℝ :=
  Matrix.blockDiagonal' fun p : ιz × ιu ↦ Ac p.1 p.2

/-- Definitional unfolding of `mimoAc`. -/
lemma mimoAc_def [DecidableEq ιz] [DecidableEq ιu] (Ac : ∀ i j, Matrix (ιx i j) (ιx i j) ℝ) :
    mimoAc Ac = Matrix.blockDiagonal' fun p : ιz × ιu ↦ Ac p.1 p.2 := by rfl

/-- Block-diagonal fractional-advance matrix `V = diag_{i,j}(v_{ij} I)`. -/
noncomputable def mimoV [DecidableEq ιz] [DecidableEq ιu] [∀ i j, DecidableEq (ιx i j)]
    (τ : ιz → ιu → ℝ) (Ts : ℝ) : Matrix (TDStateIdx ιx) (TDStateIdx ιx) ℝ :=
  Matrix.blockDiagonal' fun p : ιz × ιu ↦
    delayFracAdvance (τ p.1 p.2) Ts • (1 : Matrix (ιx p.1 p.2) (ιx p.1 p.2) ℝ)

/-- Definitional unfolding of `mimoV`. -/
lemma mimoV_def [DecidableEq ιz] [DecidableEq ιu] [∀ i j, DecidableEq (ιx i j)]
    (τ : ιz → ιu → ℝ) (Ts : ℝ) :
    mimoV (ιx := ιx) τ Ts = Matrix.blockDiagonal' fun p : ιz × ιu ↦
      delayFracAdvance (τ p.1 p.2) Ts • (1 : Matrix (ιx p.1 p.2) (ιx p.1 p.2) ℝ) := by rfl

/-- Primary delayed-input matrix `B_{1c}` selecting `u (k - m_{ij}) j` per `(i, j)` channel. -/
noncomputable def mimoB1c [DecidableEq ιu]
    (Bc : ∀ i j, ιx i j → ℝ) (τ : ιz → ιu → ℝ) (Ts : ℝ) (mBar : ℕ) :
    Matrix (TDStateIdx ιx) ((Fin mBar × ιu) ⊕ ιu) ℝ :=
  Matrix.of fun ⟨p, r⟩ col ↦
    Bc p.1 p.2 r * augInputSelect mBar (delayIntPart (τ p.1 p.2) Ts) p.2 col

/-- Definitional unfolding of `mimoB1c`. -/
lemma mimoB1c_def [DecidableEq ιu]
    (Bc : ∀ i j, ιx i j → ℝ) (τ : ιz → ιu → ℝ) (Ts : ℝ) (mBar : ℕ) :
    mimoB1c Bc τ Ts mBar = Matrix.of fun ⟨p, r⟩ col ↦
      Bc p.1 p.2 r * augInputSelect mBar (delayIntPart (τ p.1 p.2) Ts) p.2 col := by rfl

/-- Entrywise evaluation of `mimoB1c`. -/
@[simp, grind =]
lemma mimoB1c_apply [DecidableEq ιu]
    (Bc : ∀ i j, ιx i j → ℝ) (τ : ιz → ιu → ℝ) (Ts : ℝ) (mBar : ℕ)
    (p : ιz × ιu) (r : ιx p.1 p.2) (col : (Fin mBar × ιu) ⊕ ιu) :
    mimoB1c Bc τ Ts mBar ⟨p, r⟩ col =
      Bc p.1 p.2 r * augInputSelect mBar (delayIntPart (τ p.1 p.2) Ts) p.2 col := by rfl

/-- Secondary delayed-input matrix `B_{2c}` selecting `u (k - m_{ij} + 1) j` when `m_{ij} ≥ 1` and
vanishing on channels with `m_{ij} = 0`. -/
noncomputable def mimoB2c [DecidableEq ιu]
    (Bc : ∀ i j, ιx i j → ℝ) (τ : ιz → ιu → ℝ) (Ts : ℝ) (mBar : ℕ) :
    Matrix (TDStateIdx ιx) ((Fin mBar × ιu) ⊕ ιu) ℝ :=
  Matrix.of fun ⟨p, r⟩ col ↦
    if delayIntPart (τ p.1 p.2) Ts = 0 then 0
    else Bc p.1 p.2 r * augInputSelect mBar (delayIntPart (τ p.1 p.2) Ts - 1) p.2 col

/-- Definitional unfolding of `mimoB2c`. -/
lemma mimoB2c_def [DecidableEq ιu]
    (Bc : ∀ i j, ιx i j → ℝ) (τ : ιz → ιu → ℝ) (Ts : ℝ) (mBar : ℕ) :
    mimoB2c Bc τ Ts mBar = Matrix.of fun ⟨p, r⟩ col ↦
      if delayIntPart (τ p.1 p.2) Ts = 0 then 0
      else Bc p.1 p.2 r * augInputSelect mBar (delayIntPart (τ p.1 p.2) Ts - 1) p.2 col := by rfl

/-- Entrywise evaluation of `mimoB2c`. -/
@[simp, grind =]
lemma mimoB2c_apply [DecidableEq ιu]
    (Bc : ∀ i j, ιx i j → ℝ) (τ : ιz → ιu → ℝ) (Ts : ℝ) (mBar : ℕ)
    (p : ιz × ιu) (r : ιx p.1 p.2) (col : (Fin mBar × ιu) ⊕ ιu) :
    mimoB2c Bc τ Ts mBar ⟨p, r⟩ col =
      if delayIntPart (τ p.1 p.2) Ts = 0 then 0
      else Bc p.1 p.2 r * augInputSelect mBar (delayIntPart (τ p.1 p.2) Ts - 1) p.2 col := by rfl

/-- Assembled MIMO output matrix `C_c` summing channel outputs `C_{c,ij} x_{ij}` over `j`. -/
def mimoCc [DecidableEq ιz] (Cc : ∀ i j, ιx i j → ℝ) : Matrix ιz (TDStateIdx ιx) ℝ :=
  Matrix.of fun i ⟨p, r⟩ ↦ if p.1 = i then Cc p.1 p.2 r else 0

/-- Definitional unfolding of `mimoCc`. -/
lemma mimoCc_def [DecidableEq ιz] (Cc : ∀ i j, ιx i j → ℝ) :
    mimoCc Cc = Matrix.of fun i ⟨p, r⟩ ↦ if p.1 = i then Cc p.1 p.2 r else 0 := by rfl

/-- Entrywise evaluation of `mimoCc`. -/
@[simp, grind =]
lemma mimoCc_apply [DecidableEq ιz] (Cc : ∀ i j, ιx i j → ℝ)
    (i : ιz) (p : ιz × ιu) (r : ιx p.1 p.2) :
    mimoCc Cc i ⟨p, r⟩ = if p.1 = i then Cc p.1 p.2 r else 0 := by rfl

/-- Assembled MIMO feedthrough matrix `D_o` summing `D_{c,ij} u (k - m_{ij}) j` over `j : ιu`. -/
noncomputable def mimoDo [Fintype ιu] [DecidableEq ιu]
    (Dc τ : ιz → ιu → ℝ) (Ts : ℝ) (mBar : ℕ) : Matrix ιz ((Fin mBar × ιu) ⊕ ιu) ℝ :=
  Matrix.of fun i col ↦ ∑ j : ιu, Dc i j * augInputSelect mBar (delayIntPart (τ i j) Ts) j col

/-- Definitional unfolding of `mimoDo`. -/
lemma mimoDo_def [Fintype ιu] [DecidableEq ιu] (Dc τ : ιz → ιu → ℝ) (Ts : ℝ) (mBar : ℕ) :
    mimoDo Dc τ Ts mBar = Matrix.of fun i col ↦
      ∑ j : ιu, Dc i j * augInputSelect mBar (delayIntPart (τ i j) Ts) j col := by rfl

/-- Entrywise evaluation of `mimoDo`. -/
@[simp, grind =]
lemma mimoDo_apply [Fintype ιu] [DecidableEq ιu] (Dc τ : ιz → ιu → ℝ) (Ts : ℝ) (mBar : ℕ)
    (i : ιz) (col : (Fin mBar × ιu) ⊕ ιu) :
    mimoDo Dc τ Ts mBar i col =
      ∑ j : ιu, Dc i j * augInputSelect mBar (delayIntPart (τ i j) Ts) j col := by rfl

/-- Historical-input column slice `B_{o,1}` of `tdBo` for the assembled MIMO system. -/
noncomputable def mimoBo1 [Fintype ιz] [DecidableEq ιz] [Fintype ιu] [DecidableEq ιu]
    [∀ i j, Fintype (ιx i j)] [∀ i j, DecidableEq (ιx i j)]
    (Ac : ∀ i j, Matrix (ιx i j) (ιx i j) ℝ) (Bc : ∀ i j, ιx i j → ℝ)
    (τ : ιz → ιu → ℝ) (Ts : ℝ) (mBar : ℕ) : Matrix (TDStateIdx ιx) (Fin mBar × ιu) ℝ :=
  (tdBo (mimoAc Ac) (mimoV τ Ts) (mimoB1c Bc τ Ts mBar) (mimoB2c Bc τ Ts mBar) Ts).toCols₁

/-- Definitional unfolding of `mimoBo1`. -/
lemma mimoBo1_def [Fintype ιz] [DecidableEq ιz] [Fintype ιu] [DecidableEq ιu]
    [∀ i j, Fintype (ιx i j)] [∀ i j, DecidableEq (ιx i j)]
    (Ac : ∀ i j, Matrix (ιx i j) (ιx i j) ℝ) (Bc : ∀ i j, ιx i j → ℝ)
    (τ : ιz → ιu → ℝ) (Ts : ℝ) (mBar : ℕ) :
    mimoBo1 Ac Bc τ Ts mBar =
      (tdBo (mimoAc Ac) (mimoV τ Ts) (mimoB1c Bc τ Ts mBar)
        (mimoB2c Bc τ Ts mBar) Ts).toCols₁ := by rfl

/-- Current-input column slice `B_{o,2}` of `tdBo` for the assembled MIMO system. -/
noncomputable def mimoBo2 [Fintype ιz] [DecidableEq ιz] [Fintype ιu] [DecidableEq ιu]
    [∀ i j, Fintype (ιx i j)] [∀ i j, DecidableEq (ιx i j)]
    (Ac : ∀ i j, Matrix (ιx i j) (ιx i j) ℝ) (Bc : ∀ i j, ιx i j → ℝ)
    (τ : ιz → ιu → ℝ) (Ts : ℝ) (mBar : ℕ) : Matrix (TDStateIdx ιx) ιu ℝ :=
  (tdBo (mimoAc Ac) (mimoV τ Ts) (mimoB1c Bc τ Ts mBar) (mimoB2c Bc τ Ts mBar) Ts).toCols₂

/-- Definitional unfolding of `mimoBo2`. -/
lemma mimoBo2_def [Fintype ιz] [DecidableEq ιz] [Fintype ιu] [DecidableEq ιu]
    [∀ i j, Fintype (ιx i j)] [∀ i j, DecidableEq (ιx i j)]
    (Ac : ∀ i j, Matrix (ιx i j) (ιx i j) ℝ) (Bc : ∀ i j, ιx i j → ℝ)
    (τ : ιz → ιu → ℝ) (Ts : ℝ) (mBar : ℕ) :
    mimoBo2 Ac Bc τ Ts mBar =
      (tdBo (mimoAc Ac) (mimoV τ Ts) (mimoB1c Bc τ Ts mBar)
        (mimoB2c Bc τ Ts mBar) Ts).toCols₂ := by rfl

/-- Horizontal concatenation `[B_{o,1}, B_{o,2}]` recovers `tdBo`. -/
@[simp]
lemma fromCols_mimoBo1_mimoBo2 [Fintype ιz] [DecidableEq ιz] [Fintype ιu] [DecidableEq ιu]
    [∀ i j, Fintype (ιx i j)] [∀ i j, DecidableEq (ιx i j)]
    (Ac : ∀ i j, Matrix (ιx i j) (ιx i j) ℝ) (Bc : ∀ i j, ιx i j → ℝ)
    (τ : ιz → ιu → ℝ) (Ts : ℝ) (mBar : ℕ) :
    Matrix.fromCols (mimoBo1 Ac Bc τ Ts mBar) (mimoBo2 Ac Bc τ Ts mBar) =
      tdBo (mimoAc Ac) (mimoV τ Ts) (mimoB1c Bc τ Ts mBar) (mimoB2c Bc τ Ts mBar) Ts :=
  Matrix.fromCols_toCols _

/-- Historical-input column slice `D_{o,1}` of `mimoDo`. -/
noncomputable def mimoDo1 [Fintype ιu] [DecidableEq ιu]
    (Dc τ : ιz → ιu → ℝ) (Ts : ℝ) (mBar : ℕ) : Matrix ιz (Fin mBar × ιu) ℝ :=
  (mimoDo Dc τ Ts mBar).toCols₁

/-- Definitional unfolding of `mimoDo1`. -/
lemma mimoDo1_def [Fintype ιu] [DecidableEq ιu] (Dc τ : ιz → ιu → ℝ) (Ts : ℝ) (mBar : ℕ) :
    mimoDo1 Dc τ Ts mBar = (mimoDo Dc τ Ts mBar).toCols₁ := by rfl

/-- Current-input column slice `D_{o,2}` of `mimoDo`. -/
noncomputable def mimoDo2 [Fintype ιu] [DecidableEq ιu]
    (Dc τ : ιz → ιu → ℝ) (Ts : ℝ) (mBar : ℕ) : Matrix ιz ιu ℝ :=
  (mimoDo Dc τ Ts mBar).toCols₂

/-- Definitional unfolding of `mimoDo2`. -/
lemma mimoDo2_def [Fintype ιu] [DecidableEq ιu] (Dc τ : ιz → ιu → ℝ) (Ts : ℝ) (mBar : ℕ) :
    mimoDo2 Dc τ Ts mBar = (mimoDo Dc τ Ts mBar).toCols₂ := by rfl

/-- Horizontal concatenation `[D_{o,1}, D_{o,2}]` recovers `mimoDo`. -/
@[simp]
lemma fromCols_mimoDo1_mimoDo2 [Fintype ιu] [DecidableEq ιu]
    (Dc τ : ιz → ιu → ℝ) (Ts : ℝ) (mBar : ℕ) :
    Matrix.fromCols (mimoDo1 Dc τ Ts mBar) (mimoDo2 Dc τ Ts mBar) = mimoDo Dc τ Ts mBar :=
  Matrix.fromCols_toCols _

/-- Augmented discrete state matrix `Ã = [[A(Ts), B_{o,1}], [0, I_A]]` on `[x_k; u_{o,k}]`. -/
noncomputable def mimoAugA [Fintype ιz] [DecidableEq ιz] [Fintype ιu] [DecidableEq ιu]
    [∀ i j, Fintype (ιx i j)] [∀ i j, DecidableEq (ιx i j)]
    (Ac : ∀ i j, Matrix (ιx i j) (ιx i j) ℝ) (Bc : ∀ i j, ιx i j → ℝ)
    (τ : ιz → ιu → ℝ) (Ts : ℝ) (mBar : ℕ) :
    Matrix (TDStateIdx ιx ⊕ (Fin mBar × ιu)) (TDStateIdx ιx ⊕ (Fin mBar × ιu)) ℝ :=
  Matrix.fromBlocks (tdA (mimoAc Ac) Ts) (mimoBo1 Ac Bc τ Ts mBar) 0 (histShiftIA mBar)

/-- Definitional unfolding of `mimoAugA`. -/
lemma mimoAugA_def [Fintype ιz] [DecidableEq ιz] [Fintype ιu] [DecidableEq ιu]
    [∀ i j, Fintype (ιx i j)] [∀ i j, DecidableEq (ιx i j)]
    (Ac : ∀ i j, Matrix (ιx i j) (ιx i j) ℝ) (Bc : ∀ i j, ιx i j → ℝ)
    (τ : ιz → ιu → ℝ) (Ts : ℝ) (mBar : ℕ) :
    mimoAugA Ac Bc τ Ts mBar =
      Matrix.fromBlocks (tdA (mimoAc Ac) Ts) (mimoBo1 Ac Bc τ Ts mBar) 0 (histShiftIA mBar) := by
  rfl

/-- Augmented discrete input matrix `B̃ = [B_{o,2}; I_B]` acting on current input `u_k`. -/
noncomputable def mimoAugB [Fintype ιz] [DecidableEq ιz] [Fintype ιu] [DecidableEq ιu]
    [∀ i j, Fintype (ιx i j)] [∀ i j, DecidableEq (ιx i j)]
    (Ac : ∀ i j, Matrix (ιx i j) (ιx i j) ℝ) (Bc : ∀ i j, ιx i j → ℝ)
    (τ : ιz → ιu → ℝ) (Ts : ℝ) (mBar : ℕ) :
    Matrix (TDStateIdx ιx ⊕ (Fin mBar × ιu)) ιu ℝ :=
  Matrix.fromRows (mimoBo2 Ac Bc τ Ts mBar) (histShiftIB mBar)

/-- Definitional unfolding of `mimoAugB`. -/
lemma mimoAugB_def [Fintype ιz] [DecidableEq ιz] [Fintype ιu] [DecidableEq ιu]
    [∀ i j, Fintype (ιx i j)] [∀ i j, DecidableEq (ιx i j)]
    (Ac : ∀ i j, Matrix (ιx i j) (ιx i j) ℝ) (Bc : ∀ i j, ιx i j → ℝ)
    (τ : ιz → ιu → ℝ) (Ts : ℝ) (mBar : ℕ) :
    mimoAugB Ac Bc τ Ts mBar =
      Matrix.fromRows (mimoBo2 Ac Bc τ Ts mBar) (histShiftIB mBar) := by rfl

/-- Augmented discrete output matrix `C̃ = [C_c, D_{o,1}]` acting on `[x_k; u_{o,k}]`. -/
noncomputable def mimoAugC [DecidableEq ιz] [Fintype ιu] [DecidableEq ιu]
    (Cc : ∀ i j, ιx i j → ℝ) (Dc τ : ιz → ιu → ℝ) (Ts : ℝ) (mBar : ℕ) :
    Matrix ιz (TDStateIdx ιx ⊕ (Fin mBar × ιu)) ℝ :=
  Matrix.fromCols (mimoCc Cc) (mimoDo1 Dc τ Ts mBar)

/-- Definitional unfolding of `mimoAugC`. -/
lemma mimoAugC_def [DecidableEq ιz] [Fintype ιu] [DecidableEq ιu]
    (Cc : ∀ i j, ιx i j → ℝ) (Dc τ : ιz → ιu → ℝ) (Ts : ℝ) (mBar : ℕ) :
    mimoAugC Cc Dc τ Ts mBar = Matrix.fromCols (mimoCc Cc) (mimoDo1 Dc τ Ts mBar) := by rfl

/-- Augmented discrete feedthrough matrix `D̃ = D_{o,2}` acting on `u_k`. -/
noncomputable def mimoAugD [Fintype ιu] [DecidableEq ιu]
    (Dc τ : ιz → ιu → ℝ) (Ts : ℝ) (mBar : ℕ) : Matrix ιz ιu ℝ :=
  mimoDo2 Dc τ Ts mBar

/-- Definitional unfolding of `mimoAugD`. -/
lemma mimoAugD_def [Fintype ιu] [DecidableEq ιu]
    (Dc τ : ιz → ιu → ℝ) (Ts : ℝ) (mBar : ℕ) :
    mimoAugD Dc τ Ts mBar = mimoDo2 Dc τ Ts mBar := by rfl

/-- Action of `mimoCc Cc` on a stacked state vector `mimoStateVec x t`. -/
lemma mimoCc_mulVec_mimoStateVec [Fintype ιz] [DecidableEq ιz] [Fintype ιu]
    [∀ i j, Fintype (ιx i j)]
    (Cc : ∀ i j, ιx i j → ℝ) (x : ∀ i j, ℝ → ιx i j → ℝ) (t : ℝ) (i : ιz) :
    (mimoCc Cc *ᵥ mimoStateVec x t) i = ∑ j : ιu, dotProduct (Cc i j) (x i j t) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Fintype.sum_sigma, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · exact Finset.sum_congr rfl fun j _ ↦ by simp [mimoCc_apply, mimoStateVec_apply]
  · intro i' _ hi'
    exact Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun r _ ↦ by simp [mimoCc_apply, hi']
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Action of `mimoDo Dc τ Ts mBar` on `uAug u mBar k` when all integer delays satisfy
`delayIntPart (τ i j) Ts ≤ mBar`. -/
lemma mimoDo_mulVec_uAug [Fintype ιu] [DecidableEq ιu]
    (Dc : ιz → ιu → ℝ) (τ : ιz → ιu → ℝ) (Ts : ℝ) {mBar : ℕ}
    (hτ_bound : ∀ i j, delayIntPart (τ i j) Ts ≤ mBar)
    (u : ℤ → ιu → ℝ) (k : ℤ) (i : ιz) :
    (mimoDo Dc τ Ts mBar *ᵥ uAug u mBar k) i =
      ∑ j : ιu, Dc i j * u (k - (delayIntPart (τ i j) Ts : ℤ)) j := by
  simp only [Matrix.mulVec, dotProduct, mimoDo_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmul : (∑ col : (Fin mBar × ιu) ⊕ ιu,
        Dc i j * augInputSelect mBar (delayIntPart (τ i j) Ts) j col * uAug u mBar k col) =
      Dc i j * dotProduct (augInputSelect mBar (delayIntPart (τ i j) Ts) j) (uAug u mBar k) := by
    simp only [dotProduct, Finset.mul_sum, mul_assoc]
  rw [hmul, dotProduct_augInputSelect_uAug u (hτ_bound i j) k j]

/-- At any sampling instant `t₀ + k * Ts` with `0 ≤ τ i j`, `0 < Ts`, and
`delayIntPart (τ i j) Ts ≤ mBar`, the continuous MIMO output coincides with
`mimoAugC *ᵥ [x_k; u_{o,k}] + mimoAugD *ᵥ u_k`. -/
theorem mimoOutput_tNode_eq_mimoAugC_add_mimoAugD
    [Fintype ιz] [DecidableEq ιz] [Fintype ιu] [DecidableEq ιu] [∀ i j, Fintype (ιx i j)]
    (Cc : ∀ i j, ιx i j → ℝ) (Dc : ιz → ιu → ℝ) (τ : ιz → ιu → ℝ)
    {t₀ Ts : ℝ} (hTs : 0 < Ts) {mBar : ℕ}
    (hτ_nonneg : ∀ i j, 0 ≤ τ i j)
    (hτ_bound : ∀ i j, delayIntPart (τ i j) Ts ≤ mBar)
    (x : ∀ i j, ℝ → ιx i j → ℝ) (u : ℤ → ιu → ℝ) (k : ℤ) :
    mimoOutput Cc Dc x (uCont u t₀ Ts) τ (t₀ + (k : ℝ) * Ts) =
      mimoAugC Cc Dc τ Ts mBar *ᵥ
          Sum.elim (mimoStateVec x (t₀ + (k : ℝ) * Ts)) (uHist u mBar k) +
        mimoAugD Dc τ Ts mBar *ᵥ u k := by
  have hCD : mimoAugC Cc Dc τ Ts mBar *ᵥ
        Sum.elim (mimoStateVec x (t₀ + (k : ℝ) * Ts)) (uHist u mBar k) +
      mimoAugD Dc τ Ts mBar *ᵥ u k =
      mimoCc Cc *ᵥ mimoStateVec x (t₀ + (k : ℝ) * Ts) +
        mimoDo Dc τ Ts mBar *ᵥ uAug u mBar k := by
    rw [mimoAugC_def, mimoAugD_def, Matrix.fromCols_mulVec_sumElim, add_assoc,
      ← Matrix.fromCols_mulVec_sumElim, fromCols_mimoDo1_mimoDo2, uAug_def]
  rw [hCD]; ext i
  rw [Pi.add_apply, mimoCc_mulVec_mimoStateVec, mimoDo_mulVec_uAug Dc τ Ts hτ_bound u k i,
    mimoOutput_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mimoChannelOutput_def, uCont_sub_delay_at_node u (hτ_nonneg i j) hTs k]

end MimoAssembly

private lemma fromBlocks_mulVec_sumElim {m n p q : Type*} [Fintype p] [Fintype q]
    (A : Matrix m p ℝ) (B : Matrix m q ℝ) (C : Matrix n p ℝ) (D : Matrix n q ℝ)
    (x : p → ℝ) (y : q → ℝ) :
    Matrix.fromBlocks A B C D *ᵥ Sum.elim x y = Sum.elim (A *ᵥ x + B *ᵥ y) (C *ᵥ x + D *ᵥ y) := by
  rw [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]

/-! ### 3. Exact continuous-to-discrete state transition for arbitrary nonnegative delays -/

section ExactStateDiscretization

variable {ιz ιu : Type*} {ιx : ιz → ιu → Type*}

private noncomputable def zohVecIntegral {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (b : n → ℝ) (h : ℝ) : n → ℝ :=
  ∫ r in (0 : ℝ)..h, Dynamics.zohStateMat A r *ᵥ b

private lemma continuous_zohStateMat_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (b : n → ℝ) :
    Continuous fun r : ℝ ↦ Dynamics.zohStateMat A r *ᵥ b := by
  have hA := Dynamics.continuous_zohStateMat A
  exact continuous_pi fun i ↦ continuous_finsetSum _ fun j _ ↦
    (hA.matrix_elem i j).mul continuous_const

private lemma zohInputMat_mulVec_eq_zohVecIntegral {n γ : Type*} [Fintype n] [DecidableEq n]
    [Fintype γ] (A : Matrix n n ℝ) (B : Matrix n γ ℝ) (h : ℝ) (u : γ → ℝ) :
    Dynamics.zohInputMat A B h *ᵥ u = zohVecIntegral A (B *ᵥ u) h := by
  rw [Dynamics.zohInputMat_mulVec_eq_integral]
  simpa [zohVecIntegral, sub_zero, sub_self] using
    intervalIntegral.integral_comp_sub_left
      (fun r ↦ Dynamics.zohStateMat A r *ᵥ (B *ᵥ u)) h (a := 0) (b := h)

private lemma zohStateMat_blockDiagonal'
    [Fintype ιz] [DecidableEq ιz] [Fintype ιu] [DecidableEq ιu]
    [∀ i j, Fintype (ιx i j)] [∀ i j, DecidableEq (ιx i j)]
    (M : ∀ p : ιz × ιu, Matrix (ιx p.1 p.2) (ιx p.1 p.2) ℝ) (s : ℝ) :
    Dynamics.zohStateMat (Matrix.blockDiagonal' M) s =
      Matrix.blockDiagonal' fun p ↦ Dynamics.zohStateMat (M p) s := by
  open scoped Matrix.Norms.L2Operator in
  let _ : ∀ p : ιz × ιu, NormedAlgebra ℚ (Matrix (ιx p.1 p.2) (ιx p.1 p.2) ℝ) :=
    fun _ ↦ .restrictScalars ℚ ℝ _
  simp_rw [Dynamics.zohStateMat_def, ← Matrix.blockDiagonal'_smul]
  rw [Matrix.exp_blockDiagonal', Pi.exp_def]; rfl

private lemma blockDiagonal'_mulVec_apply
    [Fintype ιz] [DecidableEq ιz] [Fintype ιu] [DecidableEq ιu] [∀ i j, Fintype (ιx i j)]
    (M : ∀ p : ιz × ιu, Matrix (ιx p.1 p.2) (ιx p.1 p.2) ℝ)
    (v : TDStateIdx ιx → ℝ) (p : ιz × ιu) (r : ιx p.1 p.2) :
    (Matrix.blockDiagonal' M *ᵥ v) ⟨p, r⟩ = (M p *ᵥ fun c ↦ v ⟨p, c⟩) r := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Fintype.sum_sigma, Finset.sum_eq_single p]
  · simp [Matrix.blockDiagonal'_apply_eq]
  · intro q _ hqp
    exact Finset.sum_eq_zero fun c _ ↦ by
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ hqp.symm, zero_mul]
  · intro hp; exact absurd (Finset.mem_univ p) hp

private lemma zohInputMat_blockDiagonal'_mulVec_apply {γ : Type*} [Fintype γ]
    [Fintype ιz] [DecidableEq ιz] [Fintype ιu] [DecidableEq ιu]
    [∀ i j, Fintype (ιx i j)] [∀ i j, DecidableEq (ιx i j)]
    (M : ∀ p : ιz × ιu, Matrix (ιx p.1 p.2) (ιx p.1 p.2) ℝ)
    (B : Matrix (TDStateIdx ιx) γ ℝ) (s : ℝ) (u : γ → ℝ) (p : ιz × ιu) (r : ιx p.1 p.2) :
    (Dynamics.zohInputMat (Matrix.blockDiagonal' M) B s *ᵥ u) ⟨p, r⟩ =
      zohVecIntegral (M p) (fun c ↦ (B *ᵥ u) ⟨p, c⟩) s r := by
  rw [zohInputMat_mulVec_eq_zohVecIntegral]
  have hint1 : IntervalIntegrable
      (fun τ ↦ Dynamics.zohStateMat (Matrix.blockDiagonal' M) τ *ᵥ (B *ᵥ u)) volume 0 s :=
    (continuous_zohStateMat_mulVec _ _).intervalIntegrable 0 s
  have hint2 : IntervalIntegrable
      (fun τ ↦ Dynamics.zohStateMat (M p) τ *ᵥ fun c ↦ (B *ᵥ u) ⟨p, c⟩) volume 0 s :=
    (continuous_zohStateMat_mulVec _ _).intervalIntegrable 0 s
  let pr : TDStateIdx ιx := ⟨p, r⟩
  have hev1 := ((ContinuousLinearMap.proj (R := ℝ) pr).intervalIntegral_comp_comm hint1).symm
  have hev2 := ((ContinuousLinearMap.proj (R := ℝ) r).intervalIntegral_comp_comm hint2).symm
  have hcongr :
      (∫ τ in (0 : ℝ)..s, (ContinuousLinearMap.proj (R := ℝ) pr)
          (Dynamics.zohStateMat (Matrix.blockDiagonal' M) τ *ᵥ (B *ᵥ u))) =
      ∫ τ in (0 : ℝ)..s, (ContinuousLinearMap.proj (R := ℝ) r)
          (Dynamics.zohStateMat (M p) τ *ᵥ fun c ↦ (B *ᵥ u) ⟨p, c⟩) :=
    intervalIntegral.integral_congr fun τ _ ↦ by
      dsimp only [ContinuousLinearMap.proj_apply, pr]
      rw [zohStateMat_blockDiagonal', blockDiagonal'_mulVec_apply]
  exact (hev1.trans hcongr).trans hev2.symm

private lemma zohVecIntegral_add {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (b₁ b₂ : n → ℝ) (h : ℝ) :
    zohVecIntegral A (b₁ + b₂) h = zohVecIntegral A b₁ h + zohVecIntegral A b₂ h := by
  dsimp only [zohVecIntegral]; simp_rw [Matrix.mulVec_add]
  exact intervalIntegral.integral_add
    ((continuous_zohStateMat_mulVec A b₁).intervalIntegrable 0 h)
    ((continuous_zohStateMat_mulVec A b₂).intervalIntegrable 0 h)

private lemma zohVecIntegral_scale {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (d : n → ℝ) (v Ts : ℝ) :
    zohVecIntegral (v • A) (v • d) Ts = zohVecIntegral A d (v * Ts) := by
  have hpoint : ∀ σ : ℝ,
      Dynamics.zohStateMat (v • A) σ *ᵥ (v • d) =
        v • (Dynamics.zohStateMat A (v * σ) *ᵥ d) := fun σ ↦ by
    have hexp : Dynamics.zohStateMat (v • A) σ = Dynamics.zohStateMat A (v * σ) := by
      rw [Dynamics.zohStateMat_def, Dynamics.zohStateMat_def, smul_smul, mul_comm]
    rw [hexp, Matrix.mulVec_smul]
  dsimp only [zohVecIntegral]; simp_rw [hpoint]; rw [intervalIntegral.integral_smul]
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · rw [intervalIntegral.integral_comp_mul_left (fun r ↦ Dynamics.zohStateMat A r *ᵥ d) hv,
      mul_zero, smul_smul, mul_inv_cancel₀ hv, one_smul]

private lemma mulVec_intervalIntegral {n : Type*} [Fintype n]
    (K : Matrix n n ℝ) {f : ℝ → n → ℝ} (hf : Continuous f) (a b : ℝ) :
    K *ᵥ (∫ s in a..b, f s) = ∫ s in a..b, K *ᵥ f s := by
  let L : (n → ℝ) →L[ℝ] (n → ℝ) := (Matrix.mulVecLin K).toContinuousLinearMap
  exact (L.intervalIntegral_comp_comm (hf.intervalIntegrable (μ := volume) a b)).symm

private lemma zohVecIntegral_split {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (b : n → ℝ) (v Ts : ℝ) :
    zohVecIntegral A b Ts =
      zohVecIntegral A b (v * Ts) +
        Dynamics.zohStateMat A (v * Ts) *ᵥ zohVecIntegral A b ((1 - v) * Ts) := by
  have hcont := continuous_zohStateMat_mulVec A b
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 (v * Ts))
    (hcont.intervalIntegrable (μ := volume) (v * Ts) Ts)
  dsimp only [zohVecIntegral]; rw [← hadj]; congr 1
  rw [mulVec_intervalIntegral _ hcont 0 ((1 - v) * Ts)]
  have hshift := intervalIntegral.integral_comp_add_right
    (fun r ↦ Dynamics.zohStateMat A r *ᵥ b) (v * Ts) (a := 0) (b := (1 - v) * Ts)
  have h0 : (0 : ℝ) + v * Ts = v * Ts := zero_add _
  have h1 : (1 - v) * Ts + v * Ts = Ts := by ring
  rw [h0, h1] at hshift; rw [← hshift]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [add_comm s (v * Ts), Dynamics.zohStateMat_add, Matrix.mulVec_mulVec]

private lemma mimoB1c_mulVec_uAug_channel [Fintype ιu] [DecidableEq ιu]
    (Bc : ∀ i j, ιx i j → ℝ) (τ : ιz → ιu → ℝ) (Ts : ℝ) {mBar : ℕ}
    (hτ_bound : ∀ i j, delayIntPart (τ i j) Ts ≤ mBar)
    (u : ℤ → ιu → ℝ) (k : ℤ) (p : ιz × ιu) :
    (fun c ↦ (mimoB1c Bc τ Ts mBar *ᵥ uAug u mBar k) ⟨p, c⟩) =
      u (k - (delayIntPart (τ p.1 p.2) Ts : ℤ)) p.2 • Bc p.1 p.2 := by
  ext c
  have hrow : (mimoB1c Bc τ Ts mBar *ᵥ uAug u mBar k) ⟨p, c⟩ =
      Bc p.1 p.2 c *
        dotProduct (augInputSelect mBar (delayIntPart (τ p.1 p.2) Ts) p.2) (uAug u mBar k) := by
    simp only [Matrix.mulVec, dotProduct, mimoB1c_apply, Finset.mul_sum, mul_assoc]
  rw [hrow, dotProduct_augInputSelect_uAug u (hτ_bound p.1 p.2) k p.2, Pi.smul_apply,
    smul_eq_mul, mul_comm]

private lemma tdBarB2c_mimo_mulVec_uAug_channel
    [Fintype ιz] [DecidableEq ιz] [Fintype ιu] [DecidableEq ιu]
    [∀ i j, Fintype (ιx i j)] [∀ i j, DecidableEq (ιx i j)]
    (Bc : ∀ i j, ιx i j → ℝ) (τ : ιz → ιu → ℝ) {Ts : ℝ} (hTs : 0 < Ts) {mBar : ℕ}
    (hτ_nonneg : ∀ i j, 0 ≤ τ i j) (hτ_bound : ∀ i j, delayIntPart (τ i j) Ts ≤ mBar)
    (u : ℤ → ιu → ℝ) (k : ℤ) (p : ιz × ιu) :
    let m := delayIntPart (τ p.1 p.2) Ts
    let v := delayFracAdvance (τ p.1 p.2) Ts
    (fun c ↦ (tdBarB2c (mimoV τ Ts) (mimoB1c Bc τ Ts mBar) (mimoB2c Bc τ Ts mBar) *ᵥ
        uAug u mBar k) ⟨p, c⟩) =
      v • ((u (k - (m : ℤ) + 1) p.2 - u (k - (m : ℤ)) p.2) • Bc p.1 p.2) := by
  intro m v; ext c
  rw [tdBarB2c_def, ← Matrix.mulVec_mulVec, mimoV_def, blockDiagonal'_mulVec_apply]
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.sub_mulVec, Pi.smul_apply,
    Pi.sub_apply, smul_eq_mul]
  rcases eq_or_ne m 0 with hm0 | hm0
  · have hτ0 : τ p.1 p.2 = 0 := (delayIntPart_eq_zero_iff (hτ_nonneg p.1 p.2) hTs).mp hm0
    simp [v, hτ0]
  · have hm_le : m - 1 ≤ mBar := Nat.le_trans (Nat.sub_le m 1) (hτ_bound p.1 p.2)
    have hB1 : (mimoB1c Bc τ Ts mBar *ᵥ uAug u mBar k) ⟨p, c⟩ =
        u (k - (m : ℤ)) p.2 * Bc p.1 p.2 c := by
      have h := congr_fun (mimoB1c_mulVec_uAug_channel Bc τ Ts hτ_bound u k p) c
      simpa [m, Pi.smul_apply, smul_eq_mul] using h
    have hB2 : (mimoB2c Bc τ Ts mBar *ᵥ uAug u mBar k) ⟨p, c⟩ =
        u (k - (m : ℤ) + 1) p.2 * Bc p.1 p.2 c := by
      have hrow : (mimoB2c Bc τ Ts mBar *ᵥ uAug u mBar k) ⟨p, c⟩ =
          Bc p.1 p.2 c * dotProduct (augInputSelect mBar (m - 1) p.2) (uAug u mBar k) := by
        simp only [Matrix.mulVec, dotProduct, mimoB2c_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun col _ ↦ ?_
        have hne : delayIntPart (τ p.1 p.2) Ts ≠ 0 := hm0
        simp [hne, m, mul_assoc]
      rw [hrow, dotProduct_augInputSelect_uAug u hm_le k p.2,
        Int.ofNat_sub (Nat.one_le_iff_ne_zero.mpr hm0)]; ring
    rw [hB2, hB1]; ring

private lemma tNode_mem_Icc_horizon {t₀ Ts : ℝ} (hTs : 0 < Ts) {k N : ℕ} (hk : k ≤ N) :
    t₀ + (k : ℝ) * Ts ∈ Set.Icc t₀ (t₀ + (N : ℝ) * Ts) := by
  have hk0 : (0 : ℝ) ≤ (k : ℝ) * Ts := mul_nonneg (Nat.cast_nonneg k) hTs.le
  have hkN : (k : ℝ) * Ts ≤ (N : ℝ) * Ts :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hTs.le
  exact ⟨by linarith, by linarith⟩

/-- Exact state-step, multi-step augmented trajectory, and sampled output equivalence for the
continuous-time multi-delay MIMO system under zero-order hold inputs and arbitrary nonnegative
delays `0 ≤ τ i j` (including fractional delays `0 ≤ v_{ij} < 1`):
1. across each sampling interval `[t_k, t_{k+1}]`, `mimoStateVec x` evolves by `tdA` and `tdBo`;
2. at all grid nodes `k ≤ N`, the stacked state-history vector `[x(t_k); u_{o,k}]` matches
   `Matrix.controlTrajectory` driven by `(mimoAugA, mimoAugB)`;
3. at all grid nodes `k ≤ N`, the continuous MIMO output `mimoOutput` matches
   `mimoAugC *ᵥ [x(t_k); u_{o,k}] + mimoAugD *ᵥ u_k`. -/
theorem mimo_discrete_state_step_exact
    [Fintype ιz] [DecidableEq ιz] [Fintype ιu] [DecidableEq ιu]
    [∀ i j, Fintype (ιx i j)] [∀ i j, DecidableEq (ιx i j)]
    (Ac : ∀ i j, Matrix (ιx i j) (ιx i j) ℝ) (Bc Cc : ∀ i j, ιx i j → ℝ)
    (Dc τ : ιz → ιu → ℝ) {t₀ Ts : ℝ} (hTs : 0 < Ts) (mBar N : ℕ)
    (hτ_nonneg : ∀ i j, 0 ≤ τ i j) (hτ_bound : ∀ i j, delayIntPart (τ i j) Ts ≤ mBar)
    (u : ℤ → ιu → ℝ) {x : ∀ i j, ℝ → ιx i j → ℝ}
    (hx_cont : ∀ i j, ContinuousOn (x i j) (Set.Icc t₀ (t₀ + (N : ℝ) * Ts)))
    (hx_deriv : ∀ k < N, ∀ i j,
      ∀ t ∈ Set.Ioo (t₀ + (k : ℝ) * Ts)
          (t₀ + (k : ℝ) * Ts + (1 - delayFracAdvance (τ i j) Ts) * Ts) ∪
        Set.Ioo (t₀ + (k : ℝ) * Ts + (1 - delayFracAdvance (τ i j) Ts) * Ts)
          (t₀ + ((k : ℝ) + 1) * Ts),
        HasDerivAt (x i j) (Ac i j *ᵥ x i j t + uCont u t₀ Ts (t - τ i j) j • Bc i j) t) :
    (∀ k < N,
      mimoStateVec x (t₀ + ((k : ℝ) + 1) * Ts) =
        tdA (mimoAc Ac) Ts *ᵥ mimoStateVec x (t₀ + (k : ℝ) * Ts) +
          tdBo (mimoAc Ac) (mimoV τ Ts) (mimoB1c Bc τ Ts mBar) (mimoB2c Bc τ Ts mBar) Ts *ᵥ
            uAug u mBar (k : ℤ)) ∧
      (∀ k ≤ N,
        Sum.elim (mimoStateVec x (t₀ + (k : ℝ) * Ts)) (uHist u mBar (k : ℤ)) =
          Matrix.controlTrajectory
            (mimoAugA Ac Bc τ Ts mBar) (mimoAugB Ac Bc τ Ts mBar)
            (Sum.elim (mimoStateVec x t₀) (uHist u mBar 0)) (fun n : ℕ ↦ u (n : ℤ)) k) ∧
      (∀ k ≤ N,
        mimoOutput Cc Dc x (uCont u t₀ Ts) τ (t₀ + (k : ℝ) * Ts) =
          mimoAugC Cc Dc τ Ts mBar *ᵥ
              Sum.elim (mimoStateVec x (t₀ + (k : ℝ) * Ts)) (uHist u mBar (k : ℤ)) +
            mimoAugD Dc τ Ts mBar *ᵥ u (k : ℤ)) := by
  have hstep : ∀ k < N,
      mimoStateVec x (t₀ + ((k : ℝ) + 1) * Ts) =
        tdA (mimoAc Ac) Ts *ᵥ mimoStateVec x (t₀ + (k : ℝ) * Ts) +
          tdBo (mimoAc Ac) (mimoV τ Ts) (mimoB1c Bc τ Ts mBar) (mimoB2c Bc τ Ts mBar) Ts *ᵥ
            uAug u mBar (k : ℤ) := by
    intro k hk; ext ⟨⟨i, j⟩, r⟩
    let tk := t₀ + (k : ℝ) * Ts; let tk1 := t₀ + ((k : ℝ) + 1) * Ts
    let m := delayIntPart (τ i j) Ts; let v := delayFracAdvance (τ i j) Ts
    let tmid := tk + (1 - v) * Ts
    let u₁ := u ((k : ℤ) - (m : ℤ)) j; let u₂ := u ((k : ℤ) - (m : ℤ) + 1) j
    let Bcol : Matrix (ιx i j) Unit ℝ := Matrix.of fun c _ ↦ Bc i j c
    have hv0 : 0 ≤ v := delayFracAdvance_nonneg (τ i j) Ts
    have hv1 : v < 1 := delayFracAdvance_lt_one (hτ_nonneg i j) hTs
    have hle1 : tk ≤ tmid := by dsimp [tmid]; nlinarith
    have hle2 : tmid ≤ tk1 := by dsimp [tmid, tk, tk1]; nlinarith
    have htk_mem := tNode_mem_Icc_horizon (t₀ := t₀) hTs hk.le
    have htk1_mem : tk1 ∈ Set.Icc t₀ (t₀ + (N : ℝ) * Ts) := by
      simpa [tk1, Nat.cast_add, Nat.cast_one] using tNode_mem_Icc_horizon (t₀ := t₀) hTs hk
    have hBcol : ∀ w : ℝ, Bcol *ᵥ (fun _ : Unit ↦ w) = w • Bc i j := fun w ↦ by
      ext c; simp [Bcol, Matrix.mulVec, dotProduct, mul_comm]
    have hode1 : ∀ t ∈ Set.Ioo tk tmid,
        HasDerivAt (x i j) (Ac i j *ᵥ x i j t + Bcol *ᵥ (fun _ : Unit ↦ u₁)) t := by
      intro t ht
      have hu := congr_fun (uCont_sub_delay_left u hTs (k : ℤ) (τ := τ i j) (t := t)
        ⟨by rw [Int.cast_natCast]; exact ht.1.le, by rw [Int.cast_natCast]; exact ht.2⟩) j
      rw [hBcol]; dsimp only [u₁, m]; rw [← hu]
      exact hx_deriv k hk i j t (Or.inl ht)
    have hode2 : ∀ t ∈ Set.Ioo tmid tk1,
        HasDerivAt (x i j) (Ac i j *ᵥ x i j t + Bcol *ᵥ (fun _ : Unit ↦ u₂)) t := by
      intro t ht
      have hu := congr_fun (uCont_sub_delay_right u (hτ_nonneg i j) hTs (k : ℤ) (τ := τ i j)
        (t := t) ⟨by rw [Int.cast_natCast]; exact ht.1.le,
                  by rw [Int.cast_natCast]; exact ht.2⟩) j
      rw [hBcol]; dsimp only [u₂, m]; rw [← hu]
      exact hx_deriv k hk i j t (Or.inr ht)
    have hx_mid := Dynamics.eq_zohStateMat_mulVec_add_zohInputMat_of_hasDerivAt hle1
      ((hx_cont i j).mono (Set.Icc_subset_Icc htk_mem.1 (hle2.trans htk1_mem.2))) hode1
    have hx_end := Dynamics.eq_zohStateMat_mulVec_add_zohInputMat_of_hasDerivAt hle2
      ((hx_cont i j).mono (Set.Icc_subset_Icc (htk_mem.1.trans hle1) htk1_mem.2)) hode2
    have hdiff1 : tmid - tk = (1 - v) * Ts := by dsimp [tmid]; ring
    have hdiff2 : tk1 - tmid = v * Ts := by dsimp [tk1, tmid, tk]; ring
    rw [hdiff1, zohInputMat_mulVec_eq_zohVecIntegral, hBcol] at hx_mid
    rw [hdiff2, zohInputMat_mulVec_eq_zohVecIntegral, hBcol, hx_mid, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, ← Dynamics.zohStateMat_add] at hx_end
    have hsum_t : v * Ts + (1 - v) * Ts = Ts := by ring
    rw [hsum_t] at hx_end
    have hLHS : mimoStateVec x tk1 ⟨(i, j), r⟩ =
        (Dynamics.zohStateMat (Ac i j) Ts *ᵥ x i j tk +
          (Dynamics.zohStateMat (Ac i j) (v * Ts) *ᵥ
            zohVecIntegral (Ac i j) (u₁ • Bc i j) ((1 - v) * Ts) +
            zohVecIntegral (Ac i j) (u₂ • Bc i j) (v * Ts))) r := by
      rw [mimoStateVec_apply, hx_end, add_assoc]
    have hVAc : mimoV (ιx := ιx) τ Ts * mimoAc Ac =
        Matrix.blockDiagonal' fun p : ιz × ιu ↦
          delayFracAdvance (τ p.1 p.2) Ts • Ac p.1 p.2 := by
      rw [mimoV_def, mimoAc_def, ← Matrix.blockDiagonal'_mul]; congr 1; ext p a b; simp
    change mimoStateVec x tk1 ⟨(i, j), r⟩ = _
    rw [hLHS, tdBo_def, tdB2_def, hVAc, tdA_def, tdB1_def, mimoAc_def]
    simp only [Pi.add_apply, Matrix.add_mulVec, zohStateMat_blockDiagonal',
      blockDiagonal'_mulVec_apply, mimoStateVec_apply, zohInputMat_blockDiagonal'_mulVec_apply,
      mimoB1c_mulVec_uAug_channel Bc τ Ts hτ_bound u (k : ℤ) (i, j),
      tdBarB2c_mimo_mulVec_uAug_channel Bc τ hTs hτ_nonneg hτ_bound u (k : ℤ) (i, j)]
    change _ = (Dynamics.zohStateMat (Ac i j) Ts *ᵥ x i j tk) r +
      (zohVecIntegral (Ac i j) (u₁ • Bc i j) Ts r +
        zohVecIntegral (v • Ac i j) (v • ((u₂ - u₁) • Bc i j)) Ts r)
    rw [zohVecIntegral_scale, zohVecIntegral_split (Ac i j) (u₁ • Bc i j) v Ts]
    have hlin : u₁ • Bc i j + (u₂ - u₁) • Bc i j = u₂ • Bc i j := by
      ext c; simp [Pi.add_apply, Pi.smul_apply]; ring
    have hvec_add := congr_fun
      (zohVecIntegral_add (Ac i j) (u₁ • Bc i j) ((u₂ - u₁) • Bc i j) (v * Ts)) r
    rw [hlin] at hvec_add; simp only [Pi.add_apply] at hvec_add ⊢; linarith
  have htraj : ∀ k ≤ N,
      Sum.elim (mimoStateVec x (t₀ + (k : ℝ) * Ts)) (uHist u mBar (k : ℤ)) =
        Matrix.controlTrajectory
          (mimoAugA Ac Bc τ Ts mBar) (mimoAugB Ac Bc τ Ts mBar)
          (Sum.elim (mimoStateVec x t₀) (uHist u mBar 0)) (fun n : ℕ ↦ u (n : ℤ)) k := by
    intro k hk; induction k with
    | zero => simp [Matrix.controlTrajectory_zero]
    | succ k ih =>
      have hkN : k < N := hk
      rw [Matrix.controlTrajectory_succ, ← ih hkN.le, mimoAugA_def, mimoAugB_def,
        fromBlocks_mulVec_sumElim, Matrix.zero_mulVec, zero_add, Matrix.fromRows_mulVec]
      ext (a | b)
      · simp only [Sum.elim_inl, Pi.add_apply]
        have hBo : mimoBo1 Ac Bc τ Ts mBar *ᵥ uHist u mBar (k : ℤ) +
            mimoBo2 Ac Bc τ Ts mBar *ᵥ u (k : ℤ) =
            tdBo (mimoAc Ac) (mimoV τ Ts) (mimoB1c Bc τ Ts mBar) (mimoB2c Bc τ Ts mBar) Ts *ᵥ
              uAug u mBar (k : ℤ) := by
          rw [← Matrix.fromCols_mulVec_sumElim, fromCols_mimoBo1_mimoBo2, uAug_def]
        have hadd : tdA (mimoAc Ac) Ts *ᵥ mimoStateVec x (t₀ + (k : ℝ) * Ts) +
            mimoBo1 Ac Bc τ Ts mBar *ᵥ uHist u mBar (k : ℤ) +
            mimoBo2 Ac Bc τ Ts mBar *ᵥ u (k : ℤ) =
            tdA (mimoAc Ac) Ts *ᵥ mimoStateVec x (t₀ + (k : ℝ) * Ts) +
              tdBo (mimoAc Ac) (mimoV τ Ts) (mimoB1c Bc τ Ts mBar) (mimoB2c Bc τ Ts mBar) Ts *ᵥ
                uAug u mBar (k : ℤ) := by rw [add_assoc, hBo]
        have hstep_k := congr_fun (hstep k hkN) a
        rw [Nat.cast_add, Nat.cast_one]
        simpa [Pi.add_apply] using hstep_k.trans (congr_fun hadd.symm a)
      · simp only [Sum.elim_inr, Pi.add_apply]
        have hshift := congr_fun (histShiftIA_mulVec_add_histShiftIB_mulVec u mBar (k : ℤ)) b
        rw [Int.natCast_succ]; exact hshift.symm
  refine ⟨hstep, htraj, fun k _ ↦ ?_⟩
  simpa using mimoOutput_tNode_eq_mimoAugC_add_mimoAugD Cc Dc τ hTs hτ_nonneg hτ_bound x u (k : ℤ)

end ExactStateDiscretization

/-! ### 4. Exact discounted cost equivalence under integer time delays -/

section IntegerDelayCostEquivalence

variable {ιz ιu : Type*} {ιx : ιz → ιu → Type*}

/-- When every channel delay is an integer multiple `τ i j = m i j * Ts` of `Ts > 0`, the
fractional-advance matrix `mimoV τ Ts` vanishes identically. -/
theorem mimoV_eq_zero_of_nat_mul
    [DecidableEq ιz] [DecidableEq ιu] [∀ i j, DecidableEq (ιx i j)]
    {τ : ιz → ιu → ℝ} {Ts : ℝ} (hTs : 0 < Ts) (m : ιz → ιu → ℕ)
    (hτ : ∀ i j, τ i j = (m i j : ℝ) * Ts) :
    mimoV (ιx := ιx) τ Ts = 0 := by
  rw [mimoV_def]
  have hzero : (fun p : ιz × ιu ↦
      delayFracAdvance (τ p.1 p.2) Ts • (1 : Matrix (ιx p.1 p.2) (ιx p.1 p.2) ℝ)) = 0 := by
    funext p; rw [hτ p.1 p.2, delayFracAdvance_nat_mul (m p.1 p.2) hTs, zero_smul]; rfl
  rw [hzero, Matrix.blockDiagonal'_zero]

private lemma tdGamma_zero_horizon_cost_eq
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype ιz]
    (Ac V : Matrix α α ℝ) (hV : V = 0) (B1c B2c : Matrix α β ℝ)
    (Cc : Matrix ιz α ℝ) (Do : Matrix ιz β ℝ) (Qc : Matrix ιz ιz ℝ) (hQc : Qcᵀ = Qc)
    {μ t₀ Ts : ℝ} (hμ : 0 < μ) (hTs : 0 < Ts) (N : ℕ)
    (xNode : ℕ → α → ℝ) (uNode : ℕ → β → ℝ) (zBar : ℕ → ιz → ℝ) (zCont : ℝ → ιz → ℝ)
    (hz_on : ∀ k < N, ∀ t ∈ Set.Ioo (t₀ + (k : ℝ) * Ts) (t₀ + ((k : ℝ) + 1) * Ts),
      zCont t = Matrix.fromCols Cc Do *ᵥ
        (tdGamma Ac V B1c B2c (t - (t₀ + (k : ℝ) * Ts)) *ᵥ Sum.elim (xNode k) (uNode k))) :
    (∫ t in t₀..(t₀ + (N : ℝ) * Ts), noDelayStageCost μ Qc t (zCont t - zBar ⌊(t - t₀) / Ts⌋₊)) =
      ∑ k ∈ Finset.range N,
        noDelayDiscreteStageCost μ Ts (t₀ + (k : ℝ) * Ts)
          (tdQ Ac V B1c B2c Cc Do Qc μ Ts) (tdM Ac V B1c B2c Cc Do Qc μ Ts) Qc
          (xNode k) (uNode k) (zBar k) := by
  let tNode : ℕ → ℝ := fun k ↦ t₀ + (k : ℝ) * Ts
  have hcell_le : ∀ k : ℕ, tNode k ≤ tNode (k + 1) := fun k ↦ by
    dsimp [tNode]; push_cast; linarith [hTs.le]
  let fIntegrand : ℝ → ℝ := fun t ↦ noDelayStageCost μ Qc t (zCont t - zBar ⌊(t - t₀) / Ts⌋₊)
  have hGamma_cont : Continuous (tdGamma Ac V B1c B2c) := by
    have heq : tdGamma Ac V B1c B2c = noDelayGamma Ac B1c := by
      funext s; rw [hV]
      exact (remark2_zero_delay_reduction Ac B1c B2c Cc Do Qc μ s).2.2.2.1
    rw [heq, funext (noDelayGamma_def Ac B1c)]
    open scoped Matrix.Norms.L2Operator in
    exact continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_exp_smul_const (noDelayHc Ac B1c) t).continuousAt
  have hcell : ∀ k < N,
      IntervalIntegrable fIntegrand volume (tNode k) (tNode (k + 1)) ∧
        (∫ t in (tNode k)..(tNode (k + 1)), fIntegrand t) =
          noDelayDiscreteStageCost μ Ts (tNode k)
            (tdQ Ac V B1c B2c Cc Do Qc μ Ts) (tdM Ac V B1c B2c Cc Do Qc μ Ts) Qc
            (xNode k) (uNode k) (zBar k) := by
    intro k hk
    let xuk := Sum.elim (xNode k) (uNode k)
    let zModel : ℝ → ιz → ℝ := fun s ↦ Matrix.fromCols Cc Do *ᵥ (tdGamma Ac V B1c B2c s *ᵥ xuk)
    let gCell : ℝ → ℝ := fun t ↦ noDelayStageCost μ Qc t (zModel (t - tNode k) - zBar k)
    have hg_cont : Continuous gCell := by
      have hGs : Continuous fun t ↦ tdGamma Ac V B1c B2c (t - tNode k) :=
        hGamma_cont.comp (continuous_id.sub continuous_const)
      have hz : Continuous fun t ↦ zModel (t - tNode k) - zBar k :=
        (continuous_pi fun i ↦ continuous_finsetSum _ fun j _ ↦
          continuous_const.mul (continuous_finsetSum _ fun l _ ↦
            (hGs.matrix_elem j l).mul continuous_const)).sub continuous_const
      dsimp only [gCell]; simp_rw [noDelayStageCost_def]
      refine (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).mul (continuous_finsetSum _ fun i _ ↦
          ((continuous_apply i).comp hz).mul (continuous_finsetSum _ fun j _ ↦
            continuous_const.mul ((continuous_apply j).comp hz)))
    have hae : ∀ᵐ t ∂volume.restrict (Set.uIoc (tNode k) (tNode (k + 1))),
        fIntegrand t = gCell t := by
      rw [Set.uIoc_of_le (hcell_le k)]
      have hnull : volume ({tNode (k + 1)} : Set ℝ) = 0 := measure_singleton _
      have hmem : ∀ᵐ t ∂volume.restrict (Set.Ioc (tNode k) (tNode (k + 1))),
          t ∈ Set.Ioo (tNode k) (tNode (k + 1)) := by
        rw [MeasureTheory.ae_iff, Measure.restrict_apply' measurableSet_Ioc]
        refine measure_mono_null (fun t ht ↦ ?_) hnull
        obtain ⟨ht3, ht1, ht2⟩ := ht
        simp only [Set.mem_Ioo, not_and, not_lt] at ht3
        exact Set.mem_singleton_iff.mpr (le_antisymm ht2 (ht3 ht1))
      filter_upwards [hmem] with t ht
      have ht_ioo : t ∈ Set.Ioo (t₀ + (k : ℝ) * Ts) (t₀ + ((k : ℝ) + 1) * Ts) := by
        simpa [tNode, Nat.cast_add, Nat.cast_one] using ht
      have hfloor : ⌊(t - t₀) / Ts⌋₊ = k := by
        have ht_diff : t - tNode k ∈ Set.Ioo (0 : ℝ) Ts := by
          refine ⟨by linarith [ht.1], ?_⟩
          have h2 := ht.2; dsimp [tNode] at h2; push_cast at h2; linarith
        have hval : (t - t₀) / Ts = (k : ℝ) + (t - tNode k) / Ts := by
          dsimp [tNode]; field_simp [hTs.ne']; ring
        rw [hval]
        refine (Nat.floor_eq_iff (add_nonneg (Nat.cast_nonneg k)
          (div_nonneg ht_diff.1.le hTs.le))).mpr ⟨by linarith [div_nonneg ht_diff.1.le hTs.le],
            by linarith [(div_lt_one hTs).mpr ht_diff.2]⟩
      dsimp only [fIntegrand, gCell, zModel]; rw [hfloor, hz_on k hk t ht_ioo]
    have hint_f : IntervalIntegrable fIntegrand volume (tNode k) (tNode (k + 1)) :=
      (hg_cont.intervalIntegrable (tNode k) (tNode (k + 1))).congr_ae
        (hae.mono fun _ h ↦ h.symm)
    refine ⟨hint_f, ?_⟩
    rw [intervalIntegral.integral_congr_ae
      ((MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mp hae)]
    have hshift : (∫ t in (tNode k)..(tNode (k + 1)), gCell t) =
        ∫ s in (0 : ℝ)..Ts, noDelayStageCost μ Qc (tNode k + s) (zModel s - zBar k) := by
      have hc := intervalIntegral.integral_comp_add_right gCell (tNode k) (a := 0) (b := Ts)
      have h0 : (0 : ℝ) + tNode k = tNode k := zero_add _
      have h1 : Ts + tNode k = tNode (k + 1) := by dsimp [tNode]; push_cast; ring
      rw [h0, h1] at hc; rw [← hc]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp only [gCell]; rw [add_sub_cancel_right, add_comm s (tNode k)]
    rw [hshift]
    exact prop2_model_stage_cost_eq Ac V B1c B2c Cc Do Qc hQc hμ Ts (tNode k)
      (xNode k) (uNode k) (zBar k)
  have hadj := intervalIntegral.sum_integral_adjacent_intervals (f := fIntegrand) (a := tNode)
     (fun k hk ↦ (hcell k hk).1)
  have ht0 : tNode 0 = t₀ := by simp [tNode]
  have htN : tNode N = t₀ + (N : ℝ) * Ts := by simp [tNode]
  rw [ht0, htN] at hadj; rw [← hadj]
  exact Finset.sum_congr rfl fun k hk ↦ (hcell k (Finset.mem_range.mp hk)).2

private lemma mimo_integer_delay_output_on_Ioo
    [Fintype ιz] [DecidableEq ιz] [Fintype ιu] [DecidableEq ιu]
    [∀ i j, Fintype (ιx i j)] [∀ i j, DecidableEq (ιx i j)]
    (Ac : ∀ i j, Matrix (ιx i j) (ιx i j) ℝ) (Bc Cc : ∀ i j, ιx i j → ℝ)
    (Dc τ : ιz → ιu → ℝ) (m : ιz → ιu → ℕ) {t₀ Ts : ℝ} (hTs : 0 < Ts) {mBar : ℕ}
    (hτ : ∀ i j, τ i j = (m i j : ℝ) * Ts) (hm : ∀ i j, m i j ≤ mBar)
    (u : ℤ → ιu → ℝ) {x : ∀ i j, ℝ → ιx i j → ℝ} {k : ℕ}
    (hx_cont_cell : ∀ i j,
      ContinuousOn (x i j) (Set.Icc (t₀ + (k : ℝ) * Ts) (t₀ + ((k : ℝ) + 1) * Ts)))
    (hx_deriv_cell : ∀ i j,
      ∀ t ∈ Set.Ioo (t₀ + (k : ℝ) * Ts) (t₀ + ((k : ℝ) + 1) * Ts),
        HasDerivAt (x i j) (Ac i j *ᵥ x i j t + uCont u t₀ Ts (t - τ i j) j • Bc i j) t) :
    ∀ t ∈ Set.Ioo (t₀ + (k : ℝ) * Ts) (t₀ + ((k : ℝ) + 1) * Ts),
      mimoOutput Cc Dc x (uCont u t₀ Ts) τ t =
        Matrix.fromCols (mimoCc Cc) (mimoDo Dc τ Ts mBar) *ᵥ
          (tdGamma (mimoAc Ac) (mimoV τ Ts) (mimoB1c Bc τ Ts mBar) (mimoB2c Bc τ Ts mBar)
            (t - (t₀ + (k : ℝ) * Ts)) *ᵥ
            Sum.elim (mimoStateVec x (t₀ + (k : ℝ) * Ts)) (uAug u mBar (k : ℤ))) := by
  intro t ht
  let tk := t₀ + (k : ℝ) * Ts; let tk1 := t₀ + ((k : ℝ) + 1) * Ts
  have hle : tk ≤ tk1 := by dsimp [tk, tk1]; linarith [hTs.le]
  have hτ_bound : ∀ i j, delayIntPart (τ i j) Ts ≤ mBar := fun i j ↦ by
    rw [hτ i j, delayIntPart_nat_mul (m i j) hTs]; exact hm i j
  have hV0 : mimoV (ιx := ιx) τ Ts = 0 := mimoV_eq_zero_of_nat_mul hTs m hτ
  have hu_eval : ∀ i j, ∀ s ∈ Set.Ico tk tk1,
      uCont u t₀ Ts (s - τ i j) j = u ((k : ℤ) - (m i j : ℤ)) j := by
    intro i j s hs
    have hv0 : delayFracAdvance (τ i j) Ts = 0 := by
      rw [hτ i j, delayFracAdvance_nat_mul (m i j) hTs]
    have hm_eq : delayIntPart (τ i j) Ts = m i j := by
      rw [hτ i j, delayIntPart_nat_mul (m i j) hTs]
    have hu := congr_fun (uCont_sub_delay_left u hTs (k : ℤ) (τ := τ i j) (t := s)
      ⟨by rw [Int.cast_natCast]; exact hs.1,
       by rw [Int.cast_natCast, hv0]; have h2 : s < tk1 := hs.2; dsimp [tk1] at h2; linarith⟩) j
    rwa [hm_eq] at hu
  have hx_state : mimoStateVec x t =
      tdA (mimoAc Ac) (t - tk) *ᵥ mimoStateVec x tk +
        tdBo (mimoAc Ac) (mimoV τ Ts) (mimoB1c Bc τ Ts mBar) (mimoB2c Bc τ Ts mBar)
          (t - tk) *ᵥ uAug u mBar (k : ℤ) := by
    ext ⟨⟨i, j⟩, r⟩
    let u₁ := u ((k : ℤ) - (m i j : ℤ)) j
    let Bcol : Matrix (ιx i j) Unit ℝ := Matrix.of fun c _ ↦ Bc i j c
    have hBcol : Bcol *ᵥ (fun _ : Unit ↦ u₁) = u₁ • Bc i j := by
      ext c; simp [Bcol, Matrix.mulVec, dotProduct, mul_comm]
    have hode : ∀ s ∈ Set.Ioo tk tk1,
        HasDerivAt (x i j) (Ac i j *ᵥ x i j s + Bcol *ᵥ (fun _ : Unit ↦ u₁)) s := by
      intro s hs; rw [hBcol]; dsimp only [u₁]; rw [← hu_eval i j s ⟨hs.1.le, hs.2⟩]
      exact hx_deriv_cell i j s hs
    have hxt := Dynamics.eq_zohStateMat_mulVec_add_zohInputMat_on_Icc_of_hasDerivAt hle
      (hx_cont_cell i j) hode t (Set.Ioo_subset_Icc_self ht)
    rw [zohInputMat_mulVec_eq_zohVecIntegral, hBcol] at hxt
    have hB2_zero : tdB2 (mimoAc Ac) (mimoV τ Ts) (mimoB1c Bc τ Ts mBar)
        (mimoB2c Bc τ Ts mBar) (t - tk) = 0 := by
      rw [hV0]; exact (remark2_zero_delay_reduction (mimoAc Ac) (mimoB1c Bc τ Ts mBar)
        (mimoB2c Bc τ Ts mBar) (0 : Matrix Unit (TDStateIdx ιx) ℝ) 0 0 0 (t - tk)).2.1
    have hm_eq : delayIntPart (τ i j) Ts = m i j := by
      rw [hτ i j, delayIntPart_nat_mul (m i j) hTs]
    rw [mimoStateVec_apply, hxt, tdBo_def, hB2_zero, add_zero, tdA_def, tdB1_def, mimoAc_def]
    simp only [Pi.add_apply, zohStateMat_blockDiagonal', blockDiagonal'_mulVec_apply,
      zohInputMat_blockDiagonal'_mulVec_apply,
      mimoB1c_mulVec_uAug_channel Bc τ Ts hτ_bound u (k : ℤ) (i, j), hm_eq, mimoStateVec_apply]
    rfl
  rw [tdGamma_def, fromBlocks_mulVec_sumElim, Matrix.zero_mulVec, zero_add, Matrix.one_mulVec,
    Matrix.fromCols_mulVec_sumElim, ← hx_state]; ext i
  rw [Pi.add_apply, mimoCc_mulVec_mimoStateVec, mimoDo_mulVec_uAug Dc τ Ts hτ_bound u (k : ℤ) i,
    mimoOutput_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hm_eq : delayIntPart (τ i j) Ts = m i j := by
    rw [hτ i j, delayIntPart_nat_mul (m i j) hTs]
  rw [mimoChannelOutput_def, hu_eval i j t ⟨ht.1.le, ht.2⟩, hm_eq]

/-- Exact discounted LQ cost equivalence for the continuous-time multi-delay MIMO system when all
channel delays are integer multiples `τ i j = m i j * Ts` of the sampling period `Ts > 0` with
`m i j ≤ mBar`, discount rate `0 < μ`, and symmetric weight `Qcᵀ = Qc`:
1. `mimoV τ Ts = 0`;
2. on every open sampling interval `(t_k, t_{k+1})`, `mimoOutput` equals
   `[mimoCc, mimoDo] *ᵥ (tdGamma ... (t - t_k) *ᵥ [x(t_k); uAug u mBar k])`;
3. the integrated continuous-time discounted quadratic cost over `[t₀, t₀ + N * Ts]` equals the
   finite-horizon sum of discrete stage costs `noDelayDiscreteStageCost` built from `tdQ` and
   `tdM`. -/
theorem mimo_integer_delay_cost_equivalence
    [Fintype ιz] [DecidableEq ιz] [Fintype ιu] [DecidableEq ιu]
    [∀ i j, Fintype (ιx i j)] [∀ i j, DecidableEq (ιx i j)]
    (Ac : ∀ i j, Matrix (ιx i j) (ιx i j) ℝ) (Bc Cc : ∀ i j, ιx i j → ℝ)
    (Dc : ιz → ιu → ℝ) (Qc : Matrix ιz ιz ℝ) (hQc : Qcᵀ = Qc)
    (τ : ιz → ιu → ℝ) (m : ιz → ιu → ℕ)
    {μ t₀ Ts : ℝ} (hμ : 0 < μ) (hTs : 0 < Ts) {mBar : ℕ} (N : ℕ)
    (hτ : ∀ i j, τ i j = (m i j : ℝ) * Ts) (hm : ∀ i j, m i j ≤ mBar)
    (u : ℤ → ιu → ℝ) (zBar : ℕ → ιz → ℝ) {x : ∀ i j, ℝ → ιx i j → ℝ}
    (hx_cont : ∀ i j, ContinuousOn (x i j) (Set.Icc t₀ (t₀ + (N : ℝ) * Ts)))
    (hx_deriv : ∀ k < N, ∀ i j,
      ∀ t ∈ Set.Ioo (t₀ + (k : ℝ) * Ts) (t₀ + ((k : ℝ) + 1) * Ts),
        HasDerivAt (x i j) (Ac i j *ᵥ x i j t + uCont u t₀ Ts (t - τ i j) j • Bc i j) t) :
    let B1c := mimoB1c Bc τ Ts mBar
    let B2c := mimoB2c Bc τ Ts mBar
    let Q := tdQ (mimoAc Ac) (mimoV τ Ts) B1c B2c (mimoCc Cc) (mimoDo Dc τ Ts mBar) Qc μ Ts
    let M := tdM (mimoAc Ac) (mimoV τ Ts) B1c B2c (mimoCc Cc) (mimoDo Dc τ Ts mBar) Qc μ Ts
    mimoV (ιx := ιx) τ Ts = 0 ∧
      (∀ k < N, ∀ t ∈ Set.Ioo (t₀ + (k : ℝ) * Ts) (t₀ + ((k : ℝ) + 1) * Ts),
        mimoOutput Cc Dc x (uCont u t₀ Ts) τ t =
          Matrix.fromCols (mimoCc Cc) (mimoDo Dc τ Ts mBar) *ᵥ
            (tdGamma (mimoAc Ac) (mimoV τ Ts) B1c B2c (t - (t₀ + (k : ℝ) * Ts)) *ᵥ
              Sum.elim (mimoStateVec x (t₀ + (k : ℝ) * Ts)) (uAug u mBar (k : ℤ)))) ∧
      (∫ t in t₀..(t₀ + (N : ℝ) * Ts),
        noDelayStageCost μ Qc t
          (mimoOutput Cc Dc x (uCont u t₀ Ts) τ t - zBar ⌊(t - t₀) / Ts⌋₊)) =
        ∑ k ∈ Finset.range N,
          noDelayDiscreteStageCost μ Ts (t₀ + (k : ℝ) * Ts) Q M Qc
            (mimoStateVec x (t₀ + (k : ℝ) * Ts)) (uAug u mBar (k : ℤ)) (zBar k) := by
  intro B1c B2c Q M
  have hV0 : mimoV (ιx := ιx) τ Ts = 0 := mimoV_eq_zero_of_nat_mul hTs m hτ
  have hout : ∀ k < N, ∀ t ∈ Set.Ioo (t₀ + (k : ℝ) * Ts) (t₀ + ((k : ℝ) + 1) * Ts),
      mimoOutput Cc Dc x (uCont u t₀ Ts) τ t =
        Matrix.fromCols (mimoCc Cc) (mimoDo Dc τ Ts mBar) *ᵥ
          (tdGamma (mimoAc Ac) (mimoV τ Ts) B1c B2c (t - (t₀ + (k : ℝ) * Ts)) *ᵥ
            Sum.elim (mimoStateVec x (t₀ + (k : ℝ) * Ts)) (uAug u mBar (k : ℤ))) := by
    intro k hk
    have hk_mem := tNode_mem_Icc_horizon (t₀ := t₀) hTs hk.le
    have hk1_mem : t₀ + ((k : ℝ) + 1) * Ts ∈ Set.Icc t₀ (t₀ + (N : ℝ) * Ts) := by
      simpa [Nat.cast_add, Nat.cast_one] using tNode_mem_Icc_horizon (t₀ := t₀) hTs hk
    exact mimo_integer_delay_output_on_Ioo Ac Bc Cc Dc τ m hTs hτ hm u
      (fun i j ↦ (hx_cont i j).mono (Set.Icc_subset_Icc hk_mem.1 hk1_mem.2))
      (fun i j ↦ hx_deriv k hk i j)
  refine ⟨hV0, hout, tdGamma_zero_horizon_cost_eq (mimoAc Ac) (mimoV τ Ts) hV0 B1c B2c
    (mimoCc Cc) (mimoDo Dc τ Ts mBar) Qc hQc hμ hTs N
    (fun k ↦ mimoStateVec x (t₀ + (k : ℝ) * Ts)) (fun k ↦ uAug u mBar (k : ℤ)) zBar
    (mimoOutput Cc Dc x (uCont u t₀ Ts) τ) hout⟩

/-- Reindexed quadratic weight matrix `Q̃` on `([x_k; u_{o,k}], u_k)` obtained from `tdQ` along
`Equiv.sumAssoc`. -/
noncomputable def mimoAugQ
    [Fintype ιz] [DecidableEq ιz] [Fintype ιu] [DecidableEq ιu]
    [∀ i j, Fintype (ιx i j)] [∀ i j, DecidableEq (ιx i j)]
    (Ac : ∀ i j, Matrix (ιx i j) (ιx i j) ℝ) (Bc Cc : ∀ i j, ιx i j → ℝ)
    (Dc : ιz → ιu → ℝ) (Qc : Matrix ιz ιz ℝ) (τ : ιz → ιu → ℝ) (μ Ts : ℝ) (mBar : ℕ) :
    Matrix ((TDStateIdx ιx ⊕ (Fin mBar × ιu)) ⊕ ιu)
      ((TDStateIdx ιx ⊕ (Fin mBar × ιu)) ⊕ ιu) ℝ :=
  (tdQ (mimoAc Ac) (mimoV τ Ts) (mimoB1c Bc τ Ts mBar) (mimoB2c Bc τ Ts mBar)
    (mimoCc Cc) (mimoDo Dc τ Ts mBar) Qc μ Ts).submatrix
    (Equiv.sumAssoc _ _ _) (Equiv.sumAssoc _ _ _)

/-- Definitional unfolding of `mimoAugQ`. -/
lemma mimoAugQ_def
    [Fintype ιz] [DecidableEq ιz] [Fintype ιu] [DecidableEq ιu]
    [∀ i j, Fintype (ιx i j)] [∀ i j, DecidableEq (ιx i j)]
    (Ac : ∀ i j, Matrix (ιx i j) (ιx i j) ℝ) (Bc Cc : ∀ i j, ιx i j → ℝ)
    (Dc : ιz → ιu → ℝ) (Qc : Matrix ιz ιz ℝ) (τ : ιz → ιu → ℝ) (μ Ts : ℝ) (mBar : ℕ) :
    mimoAugQ Ac Bc Cc Dc Qc τ μ Ts mBar =
      (tdQ (mimoAc Ac) (mimoV τ Ts) (mimoB1c Bc τ Ts mBar) (mimoB2c Bc τ Ts mBar)
        (mimoCc Cc) (mimoDo Dc τ Ts mBar) Qc μ Ts).submatrix
        (Equiv.sumAssoc _ _ _) (Equiv.sumAssoc _ _ _) := by rfl

/-- Reindexed cross weight matrix `M̃` on `([x_k; u_{o,k}], u_k)` obtained from `tdM` along
`Equiv.sumAssoc`. -/
noncomputable def mimoAugM
    [Fintype ιz] [DecidableEq ιz] [Fintype ιu] [DecidableEq ιu]
    [∀ i j, Fintype (ιx i j)] [∀ i j, DecidableEq (ιx i j)]
    (Ac : ∀ i j, Matrix (ιx i j) (ιx i j) ℝ) (Bc Cc : ∀ i j, ιx i j → ℝ)
    (Dc : ιz → ιu → ℝ) (Qc : Matrix ιz ιz ℝ) (τ : ιz → ιu → ℝ) (μ Ts : ℝ) (mBar : ℕ) :
    Matrix ((TDStateIdx ιx ⊕ (Fin mBar × ιu)) ⊕ ιu) ιz ℝ :=
  (tdM (mimoAc Ac) (mimoV τ Ts) (mimoB1c Bc τ Ts mBar) (mimoB2c Bc τ Ts mBar)
    (mimoCc Cc) (mimoDo Dc τ Ts mBar) Qc μ Ts).submatrix
    (Equiv.sumAssoc _ _ _) id

/-- Definitional unfolding of `mimoAugM`. -/
lemma mimoAugM_def
    [Fintype ιz] [DecidableEq ιz] [Fintype ιu] [DecidableEq ιu]
    [∀ i j, Fintype (ιx i j)] [∀ i j, DecidableEq (ιx i j)]
    (Ac : ∀ i j, Matrix (ιx i j) (ιx i j) ℝ) (Bc Cc : ∀ i j, ιx i j → ℝ)
    (Dc : ιz → ιu → ℝ) (Qc : Matrix ιz ιz ℝ) (τ : ιz → ιu → ℝ) (μ Ts : ℝ) (mBar : ℕ) :
    mimoAugM Ac Bc Cc Dc Qc τ μ Ts mBar =
      (tdM (mimoAc Ac) (mimoV τ Ts) (mimoB1c Bc τ Ts mBar) (mimoB2c Bc τ Ts mBar)
        (mimoCc Cc) (mimoDo Dc τ Ts mBar) Qc μ Ts).submatrix
        (Equiv.sumAssoc _ _ _) id := by rfl

private lemma dotProduct_submatrix_equiv_quad {α β : Type*} [Fintype α] [Fintype β]
    (K : Matrix β β ℝ) (e : α ≃ β) (v₁ : β → ℝ) (v₂ : α → ℝ) (hv : ∀ i, v₁ (e i) = v₂ i) :
    dotProduct v₁ (K *ᵥ v₁) = dotProduct v₂ (K.submatrix e e *ᵥ v₂) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply]; rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hv i]; congr 1; rw [← e.sum_comp]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hv j]

private lemma dotProduct_submatrix_equiv_lin {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (L : Matrix β γ ℝ) (e : α ≃ β) (w : γ → ℝ) (v₁ : β → ℝ) (v₂ : α → ℝ)
    (hv : ∀ i, v₁ (e i) = v₂ i) :
    dotProduct (L *ᵥ w) v₁ = dotProduct (L.submatrix e id *ᵥ w) v₂ := by
  simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, id_eq]; rw [← e.sum_comp]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hv i]

/-- Reassociating `(x_k, [u_{o,k}; u_k])` into `([x_k; u_{o,k}], u_k)` identifies the time-delay
discrete stage cost with `noDelayDiscreteStageCost` in the augmented state `[x_k; u_{o,k}]` and
current input `u_k`. -/
theorem noDelayDiscreteStageCost_mimoAug_eq
    [Fintype ιz] [DecidableEq ιz] [Fintype ιu] [DecidableEq ιu]
    [∀ i j, Fintype (ιx i j)] [∀ i j, DecidableEq (ιx i j)]
    (Ac : ∀ i j, Matrix (ιx i j) (ιx i j) ℝ) (Bc Cc : ∀ i j, ιx i j → ℝ)
    (Dc : ιz → ιu → ℝ) (Qc : Matrix ιz ιz ℝ) (τ : ιz → ιu → ℝ) (μ Ts t_k : ℝ) (mBar : ℕ)
    (x_k : TDStateIdx ιx → ℝ) (u : ℤ → ιu → ℝ) (k : ℤ) (zBar_k : ιz → ℝ) :
    noDelayDiscreteStageCost μ Ts t_k
        (tdQ (mimoAc Ac) (mimoV τ Ts) (mimoB1c Bc τ Ts mBar) (mimoB2c Bc τ Ts mBar)
          (mimoCc Cc) (mimoDo Dc τ Ts mBar) Qc μ Ts)
        (tdM (mimoAc Ac) (mimoV τ Ts) (mimoB1c Bc τ Ts mBar) (mimoB2c Bc τ Ts mBar)
          (mimoCc Cc) (mimoDo Dc τ Ts mBar) Qc μ Ts)
        Qc x_k (uAug u mBar k) zBar_k =
      noDelayDiscreteStageCost μ Ts t_k
        (mimoAugQ Ac Bc Cc Dc Qc τ μ Ts mBar) (mimoAugM Ac Bc Cc Dc Qc τ μ Ts mBar)
        Qc (Sum.elim x_k (uHist u mBar k)) (u k) zBar_k := by
  have hv : ∀ idx,
      Sum.elim x_k (uAug u mBar k) (Equiv.sumAssoc (TDStateIdx ιx) (Fin mBar × ιu) ιu idx) =
        Sum.elim (Sum.elim x_k (uHist u mBar k)) (u k) idx := by
    rintro ((a | b) | c) <;> rfl
  rw [noDelayDiscreteStageCost_def, noDelayDiscreteStageCost_def, mimoAugQ_def, mimoAugM_def,
    noDelayDiscreteQ_def, noDelayDiscreteQ_def, noDelayDiscreteM_def, noDelayDiscreteM_def]
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_dotProduct]
  rw [dotProduct_submatrix_equiv_quad _ _ _ _ hv, dotProduct_submatrix_equiv_lin _ _ _ _ _ hv]

end IntegerDelayCostEquivalence

/-! ### 5. Specialization to single-delay state-space systems -/

section SingleDelaySpecialization

/-- Exact state-step and discounted LQ cost equivalence for a continuous-time linear state-space
system `ẋ(t) = A_c x(t) + B_c u(t - m Ts)`, `z(t) = C_c x(t) + D_c u(t - m Ts)` with a single
integer-multiple input delay `m ≤ mBar`, positive discount rate `0 < μ`, positive sampling period
`0 < Ts`, and symmetric output weight `Qcᵀ = Qc`. -/
theorem single_integer_delay_cost_equivalence
    {ιx ιu ιz : Type*} [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu] [Fintype ιz]
    (Ac : Matrix ιx ιx ℝ) (Bc : Matrix ιx ιu ℝ) (Cc : Matrix ιz ιx ℝ) (Dc : Matrix ιz ιu ℝ)
    (Qc : Matrix ιz ιz ℝ) (hQc : Qcᵀ = Qc) {μ t₀ Ts : ℝ} (hμ : 0 < μ) (hTs : 0 < Ts)
    {m mBar : ℕ} (hm : m ≤ mBar) (N : ℕ) (u : ℤ → ιu → ℝ) (zBar : ℕ → ιz → ℝ)
    {x : ℝ → ιx → ℝ} (hx_cont : ContinuousOn x (Set.Icc t₀ (t₀ + (N : ℝ) * Ts)))
    (hx_deriv : ∀ k < N,
      ∀ t ∈ Set.Ioo (t₀ + (k : ℝ) * Ts) (t₀ + ((k : ℝ) + 1) * Ts),
        HasDerivAt x (Ac *ᵥ x t + Bc *ᵥ uCont u t₀ Ts (t - (m : ℝ) * Ts)) t) :
    let B1c := Bc * augInputSelectMat mBar m
    let Do := Dc * augInputSelectMat mBar m
    let Q := tdQ Ac 0 B1c 0 Cc Do Qc μ Ts
    let M := tdM Ac 0 B1c 0 Cc Do Qc μ Ts
    (∀ k < N,
      x (t₀ + ((k : ℝ) + 1) * Ts) =
        tdA Ac Ts *ᵥ x (t₀ + (k : ℝ) * Ts) + tdBo Ac 0 B1c 0 Ts *ᵥ uAug u mBar (k : ℤ)) ∧
      (∫ t in t₀..(t₀ + (N : ℝ) * Ts),
        noDelayStageCost μ Qc t
          ((Cc *ᵥ x t + Dc *ᵥ uCont u t₀ Ts (t - (m : ℝ) * Ts)) - zBar ⌊(t - t₀) / Ts⌋₊)) =
        ∑ k ∈ Finset.range N,
          noDelayDiscreteStageCost μ Ts (t₀ + (k : ℝ) * Ts) Q M Qc
            (x (t₀ + (k : ℝ) * Ts)) (uAug u mBar (k : ℤ)) (zBar k) := by
  intro B1c Do Q M
  let tNode : ℕ → ℝ := fun k ↦ t₀ + (k : ℝ) * Ts
  have hcell_le : ∀ k : ℕ, tNode k ≤ tNode (k + 1) := fun k ↦ by
    dsimp [tNode]; push_cast; linarith [hTs.le]
  have hrem := remark2_zero_delay_reduction Ac B1c 0 Cc Do Qc μ
  have hu_on_cell : ∀ k : ℕ, ∀ t ∈ Set.Ico (tNode k) (tNode (k + 1)),
      uCont u t₀ Ts (t - (m : ℝ) * Ts) = u ((k : ℤ) - (m : ℤ)) := by
    intro k t ht
    have hv0 : delayFracAdvance ((m : ℝ) * Ts) Ts = 0 := delayFracAdvance_nat_mul m hTs
    have hm_eq : delayIntPart ((m : ℝ) * Ts) Ts = m := delayIntPart_nat_mul m hTs
    have h := uCont_sub_delay_left u hTs (k : ℤ) (τ := (m : ℝ) * Ts) (t := t)
      ⟨by rw [Int.cast_natCast]; exact ht.1, by
        have h2 := ht.2; dsimp [tNode] at h2; push_cast at h2
        rw [Int.cast_natCast, hv0]; linarith⟩
    rwa [hm_eq] at h
  have hx_on_cell : ∀ k < N, ∀ t ∈ Set.Icc (tNode k) (tNode (k + 1)),
      x t = tdA Ac (t - tNode k) *ᵥ x (tNode k) +
        tdBo Ac 0 B1c 0 (t - tNode k) *ᵥ uAug u mBar (k : ℤ) := by
    intro k hk t ht
    have hk_mem := tNode_mem_Icc_horizon (t₀ := t₀) hTs hk.le
    have hk1_mem := tNode_mem_Icc_horizon (t₀ := t₀) hTs hk
    have hode : ∀ s ∈ Set.Ioo (tNode k) (tNode (k + 1)),
        HasDerivAt x (Ac *ᵥ x s + B1c *ᵥ uAug u mBar (k : ℤ)) s := by
      intro s hs
      have hu := hu_on_cell k s ⟨hs.1.le, hs.2⟩
      have hB1 : B1c *ᵥ uAug u mBar (k : ℤ) = Bc *ᵥ u ((k : ℤ) - (m : ℤ)) := by
        dsimp [B1c]; rw [← Matrix.mulVec_mulVec, augInputSelectMat_mulVec_uAug u hm (k : ℤ)]
      rw [hB1, ← hu]
      exact hx_deriv k hk s (by simpa [tNode, Nat.cast_add, Nat.cast_one] using hs)
    have hxt := Dynamics.eq_zohStateMat_mulVec_add_zohInputMat_on_Icc_of_hasDerivAt
      (hcell_le k) (hx_cont.mono (Set.Icc_subset_Icc hk_mem.1 hk1_mem.2)) hode t ht
    rw [hxt, tdA_def, (hrem (t - tNode k)).2.2.1, noDelayB_def]
  have hstep : ∀ k < N,
      x (t₀ + ((k : ℝ) + 1) * Ts) =
        tdA Ac Ts *ᵥ x (t₀ + (k : ℝ) * Ts) + tdBo Ac 0 B1c 0 Ts *ᵥ uAug u mBar (k : ℤ) := by
    intro k hk
    have h := hx_on_cell k hk (tNode (k + 1)) ⟨hcell_le k, le_rfl⟩
    have hdiff : tNode (k + 1) - tNode k = Ts := by dsimp [tNode]; push_cast; ring
    rw [hdiff] at h
    simpa [tNode, Nat.cast_add, Nat.cast_one] using h
  refine ⟨hstep, ?_⟩
  refine tdGamma_zero_horizon_cost_eq Ac 0 rfl B1c 0 Cc Do Qc hQc hμ hTs N
    (fun k ↦ x (t₀ + (k : ℝ) * Ts)) (fun k ↦ uAug u mBar (k : ℤ)) zBar
    (fun t ↦ Cc *ᵥ x t + Dc *ᵥ uCont u t₀ Ts (t - (m : ℝ) * Ts)) fun k hk t ht ↦ ?_
  have ht_cell : t ∈ Set.Ioo (tNode k) (tNode (k + 1)) := by
    simpa [tNode, Nat.cast_add, Nat.cast_one] using ht
  have hxt := hx_on_cell k hk t (Set.Ioo_subset_Icc_self ht_cell)
  have hut := hu_on_cell k t ⟨ht_cell.1.le, ht_cell.2⟩
  have hDo : Do *ᵥ uAug u mBar (k : ℤ) = Dc *ᵥ u ((k : ℤ) - (m : ℤ)) := by
    dsimp [Do]; rw [← Matrix.mulVec_mulVec, augInputSelectMat_mulVec_uAug u hm (k : ℤ)]
  dsimp only [tNode] at hxt
  rw [hut, ← hDo, hxt, tdGamma_def, fromBlocks_mulVec_sumElim, Matrix.zero_mulVec, zero_add,
    Matrix.one_mulVec, Matrix.fromCols_mulVec_sumElim]

end SingleDelaySpecialization

end Papers.arxiv_2407_18769
