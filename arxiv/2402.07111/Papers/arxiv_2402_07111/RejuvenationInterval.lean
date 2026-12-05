module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Serik Sagitov, Lotta Eriksson, and Marija Cvijovic, "A multitype Galton-Watson model for
rejuvenating cells", arXiv:2402.07111, https://arxiv.org/abs/2402.07111v1. Original paper
copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2402_07111.MarkovChain
public import Papers.arxiv_2402_07111.RejuvenationCurve

/-!
# Rejuvenation Interval Characterization and Comparative Statics

This module bridges the `(m, α)`-case Markov chain `expectedJumpMA` / `IsRejuvenationStateMA`
from `MarkovChain` with the analytic root characterization `rejuvCurve` / `rejuvLowerRoot` /
`rejuvUpperRoot` from `RejuvenationCurve`, formalizing the exact rejuvenation-interval structure,
the worked numerical example `(n, m, p, α) = (100, 15, 1/2, 2)`, the strict parameter
monotonicity inequalities for `expectedNextAgeMA`, and sharp comparative statics (with boundary
counterexamples) for the discrete rejuvenation endpoints.

## Main declarations

* `Papers.arxiv_2402_07111.expectedJumpMA_of_ge_restated`: explicit expected jump
  `d_i = n - i` for `n - m ≤ i`.
* `Papers.arxiv_2402_07111.expectedJumpMA_of_lt_eq_rejuvCurve` and
  `Papers.arxiv_2402_07111.isRejuvenationStateMA_iff_lt_rejuvCurve`: bridge relating
  `expectedJumpMA` and `IsRejuvenationStateMA` to `rejuvCurve`.
* `Papers.arxiv_2402_07111.expectedJumpMA_p_one`: at retention `p = 1`, no state is
  a rejuvenation state.
* `Papers.arxiv_2402_07111.rejuvLowerEnd`,
  `Papers.arxiv_2402_07111.rejuvUpperEnd`,
  `Papers.arxiv_2402_07111.rejuvLowerRootEnd`, and
  `Papers.arxiv_2402_07111.rejuvUpperRootEnd`: exact integer endpoints and real-root
  endpoint formulas.
* `Papers.arxiv_2402_07111.prop_prog`,
  `Papers.arxiv_2402_07111.prop_prog_interval`,
  `Papers.arxiv_2402_07111.prop_prog_interval_of_not_int`,
  `Papers.arxiv_2402_07111.prop_prog_example`, and
  `Papers.arxiv_2402_07111.prop_prog_integer_root_counterexample`: exact rejuvenation
  interval characterization, non-integer agreement, `(100, 15, 1/2, 2)` example (`[19, 63]`), and
  integer-root counterexample `(10, 1, 3/8, 1)`.
* `Papers.arxiv_2402_07111.expectedNextAgeMA_strictMono_p`,
  `Papers.arxiv_2402_07111.expectedNextAgeMA_strictMono_m`, and
  `Papers.arxiv_2402_07111.expectedNextAgeMA_strictAnti_alpha`: strict monotonicity
  of `expectedNextAgeMA` in `p`, `m`, and `α`.
* `Papers.arxiv_2402_07111.prop_cop_nonstrict`,
  `Papers.arxiv_2402_07111.prop_cop_realRoots`,
  `Papers.arxiv_2402_07111.prop_cop`, and
  `Papers.arxiv_2402_07111.prop_cop_counterexample`: sharp comparative statics for
  the rejuvenation interval and concrete discrete-endpoint counterexamples showing strict endpoint
  inequalities fail in general.

## Source correspondence

Formalizes `\label{prog}`, the worked numerical example, and
`\label{h1}`–`\label{h3}` in `arXiv:2402.07111`.

## Formalization Notes

1. In `\label{prog}`, the rejuvenation interval endpoints are written as
   `i_1 = \lceil n y_1 \rceil - m` and `i_2 = \lfloor n y_2 \rfloor - m`. Because rejuvenation
   requires the strict inequality `d_i < 0`, this matches the true rejuvenation set whenever
   neither `n y_1` nor `n y_2` is an integer (`prop_prog_interval_of_not_int`), whereas in general
   the exact endpoints are `\lfloor n y_1 \rfloor + 1 - m` and `\lceil n y_2 \rceil - 1 - m`
   (`prop_prog_interval`), as shown by `prop_prog_integer_root_counterexample`.
2. In `\label{cop}`, strict monotonicity inequalities are stated for the discrete integer
   endpoints `i_1` and `i_2` under small perturbations `\epsilon > 0` in `p` and `\alpha` and
   unit increments `m \mapsto m + 1`. While the underlying continuous real-root intervals
   `(n y_1 - m, n y_2 - m)` satisfy strict containment (`prop_cop_realRoots`) and
   `i_2(p, m + 1, \alpha) < i_2(p, m, \alpha)` holds strictly, integer rounding permits equality on
   `i_1` and `i_2` in the `p`- and `\alpha`-comparisons and on `i_1` (as well as `i_1 = i_2`) in
   the `m`-comparison (`prop_cop_nonstrict`, `prop_cop_counterexample`).
-/

@[expose] public section

open Set
open scoped unitInterval

namespace Papers.arxiv_2402_07111

/-! ### Bridge Between `expectedJumpMA` and `rejuvCurve` -/

/-- Explicit expected jump size `d_i = n - i` for `n - m ≤ i` in the `(m, α)`-case. -/
theorem expectedJumpMA_of_ge_restated {n m : ℕ} (p : I) {α : ℝ} (hn : 0 < n) (hα : 0 ≤ α)
    {i : Fin (n + 1)} (hi : n - m ≤ i.1) :
    expectedJumpMA n m p α i = (n : ℝ) - (i.1 : ℝ) :=
  expectedJumpMA_of_ge p hn hα hi

/-- For `0 < n`, `0 ≤ α`, and `i < n - m`, the expected jump size `expectedJumpMA n m p α i`
equals `n * (m / n - (1 - p) * rejuvCurve α ((i + m) / n))`. -/
theorem expectedJumpMA_of_lt_eq_rejuvCurve {n m : ℕ} (p : I) {α : ℝ} (hn : 0 < n) (hα : 0 ≤ α)
    {i : Fin (n + 1)} (hi : i.1 < n - m) :
    expectedJumpMA n m p α i =
      (n : ℝ) * ((m : ℝ) / (n : ℝ) -
        (1 - (p : ℝ)) * rejuvCurve α (((i.1 + m : ℕ) : ℝ) / (n : ℝ))) := by
  rw [expectedJumpMA_of_lt p hn hα hi, rejuvCurve_apply]
  set y : ℝ := ((i.1 + m : ℕ) : ℝ) / (n : ℝ)
  have hrpow : y ^ (1 + α) = y * y ^ α := by
    by_cases hy0 : y = 0
    · have h1α : (1 : ℝ) + α ≠ 0 := by linarith
      rw [hy0, Real.zero_rpow h1α, zero_mul]
    · have hy_pos : 0 < y := lt_of_le_of_ne (by positivity) (Ne.symm hy0)
      rw [Real.rpow_add hy_pos, Real.rpow_one]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [hrpow]
  have hny : (n : ℝ) * y = ((i.1 + m : ℕ) : ℝ) := by
    dsimp [y]
    exact mul_div_cancel₀ _ hn_ne
  calc
    (m : ℝ) - (1 - (p : ℝ)) * ((i.1 + m : ℕ) : ℝ) * (1 - y ^ α)
        = (n : ℝ) * ((m : ℝ) / (n : ℝ)) -
            (1 - (p : ℝ)) * ((n : ℝ) * y) * (1 - y ^ α) := by
          rw [mul_div_cancel₀ _ hn_ne, hny]
    _ = (n : ℝ) * ((m : ℝ) / (n : ℝ) - (1 - (p : ℝ)) * (y - y * y ^ α)) := by ring

/-- For `0 < n`, `p < 1`, `0 ≤ α`, and `i < n - m`, state `i` is a rejuvenation state if and only
if `m / ((1 - p) * n) < rejuvCurve α ((i + m) / n)`. -/
theorem isRejuvenationStateMA_iff_lt_rejuvCurve {n m : ℕ} {p : I} {α : ℝ}
    (hn : 0 < n) (hp1 : (p : ℝ) < 1) (hα : 0 ≤ α) {i : Fin (n + 1)} (hi : i.1 < n - m) :
    IsRejuvenationStateMA n m p α i ↔
      (m : ℝ) / ((1 - (p : ℝ)) * (n : ℝ)) <
        rejuvCurve α (((i.1 + m : ℕ) : ℝ) / (n : ℝ)) := by
  rw [isRejuvenationStateMA_iff, isRejuvenationState_iff, ← expectedJumpMA_def,
    expectedJumpMA_of_lt_eq_rejuvCurve p hn hα hi]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1p_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  constructor
  · intro h
    have hsub : (m : ℝ) / (n : ℝ) -
        (1 - (p : ℝ)) * rejuvCurve α (((i.1 + m : ℕ) : ℝ) / (n : ℝ)) < 0 := by
      by_contra hge
      have hprod : 0 ≤ (n : ℝ) * ((m : ℝ) / (n : ℝ) -
          (1 - (p : ℝ)) * rejuvCurve α (((i.1 + m : ℕ) : ℝ) / (n : ℝ))) :=
        mul_nonneg hn_pos.le (not_lt.mp hge)
      linarith
    have hlt : (m : ℝ) / (n : ℝ) <
        rejuvCurve α (((i.1 + m : ℕ) : ℝ) / (n : ℝ)) * (1 - (p : ℝ)) := by linarith
    calc
      (m : ℝ) / ((1 - (p : ℝ)) * (n : ℝ)) = ((m : ℝ) / (n : ℝ)) / (1 - (p : ℝ)) := by
        rw [div_div, mul_comm]
      _ < rejuvCurve α (((i.1 + m : ℕ) : ℝ) / (n : ℝ)) := (div_lt_iff₀ h1p_pos).mpr hlt
  · intro h
    have h' : ((m : ℝ) / (n : ℝ)) / (1 - (p : ℝ)) <
        rejuvCurve α (((i.1 + m : ℕ) : ℝ) / (n : ℝ)) := by
      rwa [div_div, mul_comm]
    have hlt := (div_lt_iff₀ h1p_pos).mp h'
    exact mul_neg_of_pos_of_neg hn_pos (by linarith)

/-- States `i` with `n - m ≤ i` are never rejuvenation states in the `(m, α)`-case. -/
theorem not_isRejuvenationStateMA_of_ge {n m : ℕ} (p : I) {α : ℝ} (hn : 0 < n) (hα : 0 ≤ α)
    {i : Fin (n + 1)} (hi : n - m ≤ i.1) :
    ¬ IsRejuvenationStateMA n m p α i := by
  rw [isRejuvenationStateMA_iff, isRejuvenationState_iff, ← expectedJumpMA_def,
    expectedJumpMA_of_ge p hn hα hi, not_lt, sub_nonneg]
  exact_mod_cast Nat.lt_succ_iff.mp i.2

/-- Full rejuvenation-state equivalence for `0 < n`, `p < 1`, and `0 ≤ α`: `IsRejuvenationStateMA`
holds at `i` if and only if `i < n - m` and `m / ((1 - p) * n) < rejuvCurve α ((i + m) / n)`. -/
theorem isRejuvenationStateMA_iff_lt_and_rejuvCurve {n m : ℕ} {p : I} {α : ℝ}
    (hn : 0 < n) (hp1 : (p : ℝ) < 1) (hα : 0 ≤ α) (i : Fin (n + 1)) :
    IsRejuvenationStateMA n m p α i ↔
      i.1 < n - m ∧
        (m : ℝ) / ((1 - (p : ℝ)) * (n : ℝ)) <
          rejuvCurve α (((i.1 + m : ℕ) : ℝ) / (n : ℝ)) := by
  by_cases hi : i.1 < n - m
  · constructor
    · intro h
      exact ⟨hi, (isRejuvenationStateMA_iff_lt_rejuvCurve hn hp1 hα hi).mp h⟩
    · intro h
      exact (isRejuvenationStateMA_iff_lt_rejuvCurve hn hp1 hα hi).mpr h.2
  · have hge : n - m ≤ i.1 := not_lt.mp hi
    exact ⟨fun h ↦ absurd h (not_isRejuvenationStateMA_of_ge p hn hα hge),
      fun h ↦ absurd h.1 hi⟩

/-- Set identity identifying the rejuvenation-state indices of `IsRejuvenationStateMA` with the
superlevel set of `rejuvCurve α`. -/
theorem rejuvStateSet_eq_rejuvCurve_set {n m : ℕ} {p : I} {α : ℝ}
    (hn : 0 < n) (hp1 : (p : ℝ) < 1) (hα : 0 ≤ α) :
    {i : ℕ | ∃ hi : i ≤ n, IsRejuvenationStateMA n m p α ⟨i, Nat.lt_succ_of_le hi⟩} =
      {i : ℕ | i < n - m ∧
        (m : ℝ) / ((1 - (p : ℝ)) * (n : ℝ)) < rejuvCurve α ((i + m : ℝ) / (n : ℝ))} := by
  ext i
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hi, hrej⟩
    have hiff := (isRejuvenationStateMA_iff_lt_and_rejuvCurve hn hp1 hα
      ⟨i, Nat.lt_succ_of_le hi⟩).mp hrej
    refine ⟨hiff.1, ?_⟩
    have hcast : (((i + m : ℕ) : ℝ) / (n : ℝ)) = (i + m : ℝ) / (n : ℝ) := by push_cast; rfl
    simpa only [hcast] using hiff.2
  · rintro ⟨hi_lt, hgt⟩
    have hi : i ≤ n := by omega
    refine ⟨hi, (isRejuvenationStateMA_iff_lt_and_rejuvCurve hn hp1 hα
      ⟨i, Nat.lt_succ_of_le hi⟩).mpr ⟨hi_lt, ?_⟩⟩
    have hcast : (((i + m : ℕ) : ℝ) / (n : ℝ)) = (i + m : ℝ) / (n : ℝ) := by push_cast; rfl
    simpa only [hcast] using hgt

/-- When `p = 1` and `i < n - m`, the expected jump size is identically `m`. -/
theorem expectedJumpMA_p_one_of_lt {n m : ℕ} {p : I} {α : ℝ} (hn : 0 < n) (hα : 0 ≤ α)
    (hp : (p : ℝ) = 1) {i : Fin (n + 1)} (hi : i.1 < n - m) :
    expectedJumpMA n m p α i = (m : ℝ) := by
  rw [expectedJumpMA_of_lt p hn hα hi, hp, sub_self, zero_mul, zero_mul, sub_zero]

/-- When retention is complete (`p = 1`), the expected jump size is at least `m` on `i < n - m`
and nonnegative everywhere, so no state is a rejuvenation state. -/
theorem expectedJumpMA_p_one {n m : ℕ} {p : I} {α : ℝ} (hn : 0 < n) (hα : 0 ≤ α)
    (hp : (p : ℝ) = 1) (i : Fin (n + 1)) :
    (i.1 < n - m → (m : ℝ) ≤ expectedJumpMA n m p α i) ∧
      (n - m ≤ i.1 → 0 ≤ expectedJumpMA n m p α i) ∧
      0 ≤ expectedJumpMA n m p α i ∧
      ¬ IsRejuvenationStateMA n m p α i := by
  have hge_nonneg : n - m ≤ i.1 → 0 ≤ expectedJumpMA n m p α i := by
    intro hge
    rw [expectedJumpMA_of_ge p hn hα hge, sub_nonneg]
    exact_mod_cast Nat.lt_succ_iff.mp i.2
  have hnn : 0 ≤ expectedJumpMA n m p α i := by
    by_cases hi : i.1 < n - m
    · rw [expectedJumpMA_p_one_of_lt hn hα hp hi]
      exact Nat.cast_nonneg m
    · exact hge_nonneg (not_lt.mp hi)
  refine ⟨fun hi ↦ (expectedJumpMA_p_one_of_lt hn hα hp hi).ge, hge_nonneg, hnn, ?_⟩
  rw [isRejuvenationStateMA_iff, isRejuvenationState_iff, ← expectedJumpMA_def, not_lt]
  exact hnn

/-- When `p = 1`, the set of rejuvenation states is empty. -/
theorem rejuvStateSet_p_one_eq_empty {n m : ℕ} {p : I} {α : ℝ} (hn : 0 < n) (hα : 0 ≤ α)
    (hp : (p : ℝ) = 1) :
    {i : ℕ | ∃ hi : i ≤ n, IsRejuvenationStateMA n m p α ⟨i, Nat.lt_succ_of_le hi⟩} = ∅ := by
  ext i
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
  intro hi
  exact (expectedJumpMA_p_one hn hα hp ⟨i, Nat.lt_succ_of_le hi⟩).2.2.2

/-! ### Rejuvenation Interval Endpoints and Structure -/

/-- Exact lower endpoint `⌊n * y₁⌋₊ + 1 - m` of the rejuvenation interval in the `(m, α)`-case. -/
noncomputable def rejuvLowerEnd (n m : ℕ) (p : I) (α : ℝ) : ℕ :=
  ⌊(n : ℝ) * rejuvLowerRoot α ((m : ℝ) / ((1 - (p : ℝ)) * (n : ℝ)))⌋₊ + 1 - m

lemma rejuvLowerEnd_def (n m : ℕ) (p : I) (α : ℝ) :
    rejuvLowerEnd n m p α =
      ⌊(n : ℝ) * rejuvLowerRoot α ((m : ℝ) / ((1 - (p : ℝ)) * (n : ℝ)))⌋₊ + 1 - m :=
  rfl

/-- Exact upper endpoint `⌈n * y₂⌉₊ - 1 - m` of the rejuvenation interval in the `(m, α)`-case. -/
noncomputable def rejuvUpperEnd (n m : ℕ) (p : I) (α : ℝ) : ℕ :=
  ⌈(n : ℝ) * rejuvUpperRoot α ((m : ℝ) / ((1 - (p : ℝ)) * (n : ℝ)))⌉₊ - 1 - m

lemma rejuvUpperEnd_def (n m : ℕ) (p : I) (α : ℝ) :
    rejuvUpperEnd n m p α =
      ⌈(n : ℝ) * rejuvUpperRoot α ((m : ℝ) / ((1 - (p : ℝ)) * (n : ℝ)))⌉₊ - 1 - m :=
  rfl

/-- Real-root lower endpoint `⌈n * y₁⌉₊ - m` obtained by direct ceiling rounding. -/
noncomputable def rejuvLowerRootEnd (n m : ℕ) (p : I) (α : ℝ) : ℕ :=
  ⌈(n : ℝ) * rejuvLowerRoot α ((m : ℝ) / ((1 - (p : ℝ)) * (n : ℝ)))⌉₊ - m

lemma rejuvLowerRootEnd_def (n m : ℕ) (p : I) (α : ℝ) :
    rejuvLowerRootEnd n m p α =
      ⌈(n : ℝ) * rejuvLowerRoot α ((m : ℝ) / ((1 - (p : ℝ)) * (n : ℝ)))⌉₊ - m :=
  rfl

/-- Real-root upper endpoint `⌊n * y₂⌋₊ - m` obtained by direct floor rounding. -/
noncomputable def rejuvUpperRootEnd (n m : ℕ) (p : I) (α : ℝ) : ℕ :=
  ⌊(n : ℝ) * rejuvUpperRoot α ((m : ℝ) / ((1 - (p : ℝ)) * (n : ℝ)))⌋₊ - m

lemma rejuvUpperRootEnd_def (n m : ℕ) (p : I) (α : ℝ) :
    rejuvUpperRootEnd n m p α =
      ⌊(n : ℝ) * rejuvUpperRoot α ((m : ℝ) / ((1 - (p : ℝ)) * (n : ℝ)))⌋₊ - m :=
  rfl

private lemma nat_ceil_le_floor_add_one (x : ℝ) : ⌈x⌉₊ ≤ ⌊x⌋₊ + 1 := by
  by_cases hx : x ≤ 0
  · rw [Nat.ceil_eq_zero.mpr hx]
    omega
  · have hx_pos : 0 < x := not_le.mp hx
    exact Nat.ceil_le.mpr (by exact_mod_cast (Nat.lt_floor_add_one x).le)

/-- The ceiling-based lower endpoint `⌈n * y₁⌉₊ - m` never exceeds the exact lower endpoint
`⌊n * y₁⌋₊ + 1 - m`. -/
theorem rejuvLowerRootEnd_le_rejuvLowerEnd (n m : ℕ) (p : I) (α : ℝ) :
    rejuvLowerRootEnd n m p α ≤ rejuvLowerEnd n m p α := by
  rw [rejuvLowerRootEnd_def, rejuvLowerEnd_def]
  exact Nat.sub_le_sub_right (nat_ceil_le_floor_add_one _) m

/-- The exact upper endpoint `⌈n * y₂⌉₊ - 1 - m` never exceeds the floor-based upper endpoint
`⌊n * y₂⌋₊ - m`. -/
theorem rejuvUpperEnd_le_rejuvUpperRootEnd (n m : ℕ) (p : I) (α : ℝ) :
    rejuvUpperEnd n m p α ≤ rejuvUpperRootEnd n m p α := by
  rw [rejuvUpperEnd_def, rejuvUpperRootEnd_def]
  have hle := nat_ceil_le_floor_add_one
    ((n : ℝ) * rejuvUpperRoot α ((m : ℝ) / ((1 - (p : ℝ)) * (n : ℝ))))
  omega

/-- Under the subcritical condition `c < rejuvCurveMax α`, the set of rejuvenation states equals
`Set.Icc (rejuvLowerEnd n m p α) (rejuvUpperEnd n m p α)`. -/
theorem rejuvStateSet_eq_Icc {n m : ℕ} {p : I} {α : ℝ} (hm : 0 < m) (hmn : m < n)
    (hp1 : (p : ℝ) < 1) (hα : 0 < α)
    (hc : (m : ℝ) / ((1 - (p : ℝ)) * (n : ℝ)) < rejuvCurveMax α) :
    {i : ℕ | ∃ hi : i ≤ n, IsRejuvenationStateMA n m p α ⟨i, Nat.lt_succ_of_le hi⟩} =
      Set.Icc (rejuvLowerEnd n m p α) (rejuvUpperEnd n m p α) := by
  rw [rejuvStateSet_eq_rejuvCurve_set (hm.trans hmn) hp1 hα.le, rejuvLowerEnd_def,
    rejuvUpperEnd_def]
  exact rejuvStates_eq_Icc hm hmn p.2.1 hp1 hα hc

/-- Dichotomy for the rejuvenation-state set: for `0 < m < n`, `p < 1`, and `0 < α`, the set of
rejuvenation states is either empty or equals the nonempty interval `Set.Icc i₁ i₂` with
`0 < i₁ ≤ i₂ < n - m`, where `i₁ = ⌊n * y₁⌋₊ + 1 - m`, `i₂ = ⌈n * y₂⌉₊ - 1 - m`, and
`0 < y₁ < y₂ < 1` are the two roots of `rejuvCurve α y = m / ((1 - p) * n)`. -/
theorem prop_prog_interval {n m : ℕ} {p : I} {α : ℝ} (hm : 0 < m) (hmn : m < n)
    (hp1 : (p : ℝ) < 1) (hα : 0 < α) :
    {i : ℕ | ∃ hi : i ≤ n, IsRejuvenationStateMA n m p α ⟨i, Nat.lt_succ_of_le hi⟩} = ∅ ∨
      ((m : ℝ) / ((1 - (p : ℝ)) * (n : ℝ)) < rejuvCurveMax α ∧
        let c := (m : ℝ) / ((1 - (p : ℝ)) * (n : ℝ))
        let y₁ := rejuvLowerRoot α c
        let y₂ := rejuvUpperRoot α c
        let i₁ := ⌊(n : ℝ) * y₁⌋₊ + 1 - m
        let i₂ := ⌈(n : ℝ) * y₂⌉₊ - 1 - m
        0 < y₁ ∧ y₁ < y₂ ∧ y₂ < 1 ∧ rejuvCurve α y₁ = c ∧ rejuvCurve α y₂ = c ∧
          0 < i₁ ∧ i₁ ≤ i₂ ∧ i₂ < n - m ∧
          {i : ℕ | ∃ hi : i ≤ n, IsRejuvenationStateMA n m p α ⟨i, Nat.lt_succ_of_le hi⟩} =
            Set.Icc i₁ i₂) := by
  have hn : 0 < n := hm.trans hmn
  rw [rejuvStateSet_eq_rejuvCurve_set hn hp1 hα.le]
  rcases rejuvStates_empty_or_Icc hm hmn p.2.1 hp1 hα with h_empty |
      ⟨hc, hi1_pos, hi12, hi2_lt, hset⟩
  · exact Or.inl h_empty
  · right
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have h1p_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
    have hc0 : 0 < (m : ℝ) / ((1 - (p : ℝ)) * (n : ℝ)) := by positivity
    refine ⟨hc, (rejuvLowerRoot_mem_Ioo hα hc0 hc).1,
      rejuvLowerRoot_lt_upperRoot hα hc0 hc,
      (rejuvUpperRoot_mem_Ioo hα hc0 hc).2,
      rejuvCurve_rejuvLowerRoot hα hc0 hc,
      rejuvCurve_rejuvUpperRoot hα hc0 hc,
      hi1_pos, hi12, hi2_lt, hset⟩

/-- Complete characterization of expected jump sizes and the rejuvenation interval for `0 < m < n`,
`p < 1`, and `0 < α`. -/
theorem prop_prog {n m : ℕ} {p : I} {α : ℝ} (hm : 0 < m) (hmn : m < n)
    (hp1 : (p : ℝ) < 1) (hα : 0 < α) :
    (∀ i : Fin (n + 1),
      (n - m ≤ i.1 → expectedJumpMA n m p α i = (n : ℝ) - (i.1 : ℝ)) ∧
      (i.1 < n - m → expectedJumpMA n m p α i =
        (m : ℝ) - (1 - (p : ℝ)) * ((i.1 + m : ℕ) : ℝ) *
          (1 - (((i.1 + m : ℕ) : ℝ) / (n : ℝ)) ^ α))) ∧
    ({i : ℕ | ∃ hi : i ≤ n, IsRejuvenationStateMA n m p α ⟨i, Nat.lt_succ_of_le hi⟩} = ∅ ∨
      ((m : ℝ) / ((1 - (p : ℝ)) * (n : ℝ)) < rejuvCurveMax α ∧
        let c := (m : ℝ) / ((1 - (p : ℝ)) * (n : ℝ))
        let y₁ := rejuvLowerRoot α c
        let y₂ := rejuvUpperRoot α c
        let i₁ := ⌊(n : ℝ) * y₁⌋₊ + 1 - m
        let i₂ := ⌈(n : ℝ) * y₂⌉₊ - 1 - m
        0 < y₁ ∧ y₁ < y₂ ∧ y₂ < 1 ∧ rejuvCurve α y₁ = c ∧ rejuvCurve α y₂ = c ∧
          0 < i₁ ∧ i₁ ≤ i₂ ∧ i₂ < n - m ∧
          {i : ℕ | ∃ hi : i ≤ n, IsRejuvenationStateMA n m p α ⟨i, Nat.lt_succ_of_le hi⟩} =
            Set.Icc i₁ i₂)) := by
  have hn : 0 < n := hm.trans hmn
  refine ⟨fun i ↦ ⟨fun hi ↦ expectedJumpMA_of_ge_restated p hn hα.le hi,
    fun hi ↦ expectedJumpMA_of_lt p hn hα.le hi⟩, prop_prog_interval hm hmn hp1 hα⟩

/-- Equivalence between nonemptiness of the rejuvenation set and the algebraic endpoint condition
`rejuvLowerEnd ≤ rejuvUpperEnd` (with `p < 1` and `m / ((1 - p) * n) < rejuvCurveMax α`). -/
theorem rejuvStateSet_nonempty_iff {n m : ℕ} {p : I} {α : ℝ} (hm : 0 < m) (hmn : m < n)
    (hα : 0 < α) :
    {i : ℕ | ∃ hi : i ≤ n, IsRejuvenationStateMA n m p α ⟨i, Nat.lt_succ_of_le hi⟩}.Nonempty ↔
      (p : ℝ) < 1 ∧ (m : ℝ) / ((1 - (p : ℝ)) * (n : ℝ)) < rejuvCurveMax α ∧
        rejuvLowerEnd n m p α ≤ rejuvUpperEnd n m p α := by
  have hn : 0 < n := hm.trans hmn
  constructor
  · intro hne
    have hp1 : (p : ℝ) < 1 := by
      by_contra hge
      have hp_eq : (p : ℝ) = 1 := le_antisymm p.2.2 (not_lt.mp hge)
      rw [rejuvStateSet_p_one_eq_empty hn hα.le hp_eq] at hne
      exact Set.not_nonempty_empty hne
    rcases prop_prog_interval hm hmn hp1 hα with h_empty | ⟨hc, _, _, _, _, _, _, hi12, _, _⟩
    · rw [h_empty] at hne
      exact absurd hne Set.not_nonempty_empty
    · exact ⟨hp1, hc, hi12⟩
  · rintro ⟨hp1, hc, hle⟩
    rw [rejuvStateSet_eq_Icc hm hmn hp1 hα hc]
    exact Set.nonempty_Icc.mpr hle

/-- When neither `n * y₁` nor `n * y₂` is an integer, the exact rejuvenation interval has
endpoints `⌈n * y₁⌉₊ - m` and `⌊n * y₂⌋₊ - m`. -/
theorem prop_prog_interval_of_not_int {n m : ℕ} {p : I} {α : ℝ} (hm : 0 < m) (hmn : m < n)
    (hp1 : (p : ℝ) < 1) (hα : 0 < α)
    (hc : (m : ℝ) / ((1 - (p : ℝ)) * (n : ℝ)) < rejuvCurveMax α)
    (h1 : ∀ k : ℤ, (k : ℝ) ≠ (n : ℝ) * rejuvLowerRoot α ((m : ℝ) / ((1 - (p : ℝ)) * (n : ℝ))))
    (h2 : ∀ k : ℤ, (k : ℝ) ≠ (n : ℝ) * rejuvUpperRoot α ((m : ℝ) / ((1 - (p : ℝ)) * (n : ℝ)))) :
    {i : ℕ | ∃ hi : i ≤ n, IsRejuvenationStateMA n m p α ⟨i, Nat.lt_succ_of_le hi⟩} =
      Set.Icc (⌈(n : ℝ) * rejuvLowerRoot α ((m : ℝ) / ((1 - (p : ℝ)) * (n : ℝ)))⌉₊ - m)
        (⌊(n : ℝ) * rejuvUpperRoot α ((m : ℝ) / ((1 - (p : ℝ)) * (n : ℝ)))⌋₊ - m) := by
  rw [rejuvStateSet_eq_rejuvCurve_set (hm.trans hmn) hp1 hα.le]
  exact rejuvStates_eq_Icc_of_not_int hm hmn p.2.1 hp1 hα hc h1 h2

/-- Worked example for `n = 100`, `m = 15`, `p = 1 / 2`, and `α = 2`: the exact set of
rejuvenation states of the `(m, α)`-case Markov chain is `Set.Icc 19 63`. -/
theorem prop_prog_example :
    let pHalf : I := ⟨1 / 2, by constructor <;> norm_num⟩
    {i : ℕ | ∃ hi : i ≤ 100, IsRejuvenationStateMA 100 15 pHalf 2 ⟨i, Nat.lt_succ_of_le hi⟩} =
      Set.Icc 19 63 := by
  intro pHalf
  have hp_val : (pHalf : ℝ) = 1 / 2 := rfl
  rw [rejuvStateSet_eq_rejuvCurve_set (by decide) (by rw [hp_val]; norm_num) (by norm_num)]
  have hc_eq : ((15 : ℕ) : ℝ) / ((1 - (pHalf : ℝ)) * (100 : ℕ)) = (3 : ℝ) / 10 := by
    rw [hp_val]
    norm_num
  have h100 : ((100 : ℕ) : ℝ) = 100 := by norm_num
  have h15 : ((15 : ℕ) : ℝ) = 15 := by norm_num
  have hsub : 100 - 15 = 85 := by decide
  rw [hc_eq, h100, h15, hsub]
  exact example_rejuv_set

/-- Concrete Markov-chain boundary counterexample at integer roots (`n = 10`, `m = 1`, `p = 3 / 8`,
`α = 1`): the ceiling/floor root formulas give endpoints `1` and `7`, yet `d₁ = 0` and `d₇ = 0`
so neither `1` nor `7` is a rejuvenation state, and the true rejuvenation set is `Set.Icc 2 6`. -/
theorem prop_prog_integer_root_counterexample :
    let pEx : I := ⟨3 / 8, by constructor <;> norm_num⟩
    let c : ℝ := (1 : ℝ) / ((1 - (pEx : ℝ)) * 10)
    ⌈(10 : ℝ) * rejuvLowerRoot 1 c⌉₊ - 1 = 1 ∧
      ⌊(10 : ℝ) * rejuvUpperRoot 1 c⌋₊ - 1 = 7 ∧
      expectedJumpMA 10 1 pEx 1 ⟨1, by decide⟩ = 0 ∧
      expectedJumpMA 10 1 pEx 1 ⟨7, by decide⟩ = 0 ∧
      ¬ IsRejuvenationStateMA 10 1 pEx 1 ⟨1, by decide⟩ ∧
      ¬ IsRejuvenationStateMA 10 1 pEx 1 ⟨7, by decide⟩ ∧
      {i : ℕ | ∃ hi : i ≤ 10, IsRejuvenationStateMA 10 1 pEx 1 ⟨i, Nat.lt_succ_of_le hi⟩} =
        Set.Icc 2 6 := by
  intro pEx c
  have hp_val : (pEx : ℝ) = 3 / 8 := rfl
  have hc_val : c = (1 : ℝ) / ((1 - 3 / 8) * 10) := by simp [c, hp_val]
  obtain ⟨hceil, hfloor, _, _, hset⟩ := counterexample_integer_roots
  have hd1 : expectedJumpMA 10 1 pEx 1 ⟨1, by decide⟩ = 0 := by
    rw [expectedJumpMA_of_lt pEx (by decide) (by norm_num) (by decide), hp_val]
    norm_num
  have hd7 : expectedJumpMA 10 1 pEx 1 ⟨7, by decide⟩ = 0 := by
    rw [expectedJumpMA_of_lt pEx (by decide) (by norm_num) (by decide), hp_val]
    norm_num
  have hnot1 : ¬ IsRejuvenationStateMA 10 1 pEx 1 ⟨1, by decide⟩ := by
    rw [isRejuvenationStateMA_iff, isRejuvenationState_iff, ← expectedJumpMA_def, hd1]
    exact lt_irrefl 0
  have hnot7 : ¬ IsRejuvenationStateMA 10 1 pEx 1 ⟨7, by decide⟩ := by
    rw [isRejuvenationStateMA_iff, isRejuvenationState_iff, ← expectedJumpMA_def, hd7]
    exact lt_irrefl 0
  have hsetMA :
      {i : ℕ | ∃ hi : i ≤ 10, IsRejuvenationStateMA 10 1 pEx 1 ⟨i, Nat.lt_succ_of_le hi⟩} =
        Set.Icc 2 6 := by
    rw [rejuvStateSet_eq_rejuvCurve_set (by decide) (by rw [hp_val]; norm_num) (by norm_num)]
    have hcast : ((1 : ℕ) : ℝ) / ((1 - (pEx : ℝ)) * (10 : ℕ)) =
        (1 : ℝ) / ((1 - 3 / 8) * 10) := by
      rw [hp_val]
      norm_num
    have h10 : ((10 : ℕ) : ℝ) = 10 := by norm_num
    have h1 : ((1 : ℕ) : ℝ) = 1 := by norm_num
    have hsub : 10 - 1 = 9 := by decide
    simpa only [hcast, h10, h1, hsub] using hset
  exact ⟨hc_val ▸ hceil, hc_val ▸ hfloor, hd1, hd7, hnot1, hnot7, hsetMA⟩

/-! ### Strict Monotonicity of `expectedNextAgeMA` -/

/-- Relation `h_i = d_i + i` between `expectedNextAgeMA` and `expectedJumpMA`. -/
theorem expectedNextAgeMA_eq_expectedJumpMA_add (n m : ℕ) (p : I) (α : ℝ)
    (i : Fin (n + 1)) :
    expectedNextAgeMA n m p α i = expectedJumpMA n m p α i + (i.1 : ℝ) := by
  rw [expectedNextAgeMA_def, expectedJumpMA_def, expectedJump_def]
  ring

/-- For `0 < n`, `0 ≤ α`, and `n - m ≤ i`, the expected next age equals `n`. -/
theorem expectedNextAgeMA_of_ge {n m : ℕ} (p : I) {α : ℝ} (hn : 0 < n) (hα : 0 ≤ α)
    {i : Fin (n + 1)} (hi : n - m ≤ i.1) :
    expectedNextAgeMA n m p α i = (n : ℝ) := by
  rw [expectedNextAgeMA_eq_expectedJumpMA_add, expectedJumpMA_of_ge p hn hα hi]
  ring

/-- Coupling-free algebraic decomposition `h_i = (i + m) - (1 - p)(i + m) divProbMA n α (i + m)`
for `i < n - m`, `0 < n`, and `0 ≤ α`. -/
theorem expectedNextAgeMA_of_lt {n m : ℕ} (p : I) {α : ℝ} (hn : 0 < n) (hα : 0 ≤ α)
    {i : Fin (n + 1)} (hi : i.1 < n - m) :
    expectedNextAgeMA n m p α i =
      ((i.1 + m : ℕ) : ℝ) -
        (1 - (p : ℝ)) * ((i.1 + m : ℕ) : ℝ) * divProbMA n α (i.1 + m) := by
  have him_le : i.1 + m ≤ n := by omega
  rw [expectedNextAgeMA_eq_expectedJumpMA_add, expectedJumpMA_of_lt p hn hα hi,
    divProbMA_of_le him_le]
  push_cast
  ring

/-- Convex-combination form `h_i = p (i + m) + (1 - p) (i + m) ((i + m) / n)^α` for
`i < n - m`, `0 < n`, and `0 ≤ α`. -/
theorem expectedNextAgeMA_of_lt_convex {n m : ℕ} (p : I) {α : ℝ} (hn : 0 < n) (hα : 0 ≤ α)
    {i : Fin (n + 1)} (hi : i.1 < n - m) :
    expectedNextAgeMA n m p α i =
      (p : ℝ) * ((i.1 + m : ℕ) : ℝ) +
        (1 - (p : ℝ)) * (((i.1 + m : ℕ) : ℝ) * (((i.1 + m : ℕ) : ℝ) / (n : ℝ)) ^ α) := by
  have him_le : i.1 + m ≤ n := by omega
  rw [expectedNextAgeMA_of_lt p hn hα hi, divProbMA_of_le him_le]
  ring

/-- Positivity of the division-gain factor `(i + m) * divProbMA n α (i + m)` for `0 < i + m < n`
and `0 < α`. -/
theorem mul_divProbMA_pos {n k : ℕ} {α : ℝ} (hk₀ : 0 < k) (hkn : k < n) (hα : 0 < α) :
    0 < (k : ℝ) * divProbMA n α k :=
  mul_pos (Nat.cast_pos.mpr hk₀) (divProbMA_pos_of_lt hkn hα)

/-- Strict monotonicity of `expectedNextAgeMA` in the retention proportion `p`: for `0 < m`,
`0 < α`, `i < n - m`, and `p < p'`, `h_i(p, m, α) < h_i(p', m, α)`. -/
theorem expectedNextAgeMA_strictMono_p {n m : ℕ} {p p' : I} {α : ℝ} (hm : 0 < m)
    (hα : 0 < α) {i : Fin (n + 1)} (hi : i.1 < n - m) (hpp' : p < p') :
    expectedNextAgeMA n m p α i < expectedNextAgeMA n m p' α i := by
  have hn : 0 < n := by omega
  have him_pos : 0 < i.1 + m := by omega
  have him_lt : i.1 + m < n := by omega
  have hgain : 0 < ((i.1 + m : ℕ) : ℝ) * divProbMA n α (i.1 + m) :=
    mul_divProbMA_pos him_pos him_lt hα
  rw [expectedNextAgeMA_of_lt p hn hα.le hi, expectedNextAgeMA_of_lt p' hn hα.le hi]
  have hp_lt : (p : ℝ) < (p' : ℝ) := hpp'
  nlinarith

/-- Strict monotonicity of `expectedJumpMA` in the retention proportion `p`. -/
theorem expectedJumpMA_strictMono_p {n m : ℕ} {p p' : I} {α : ℝ} (hm : 0 < m)
    (hα : 0 < α) {i : Fin (n + 1)} (hi : i.1 < n - m) (hpp' : p < p') :
    expectedJumpMA n m p α i < expectedJumpMA n m p' α i := by
  have h := expectedNextAgeMA_strictMono_p hm hα hi hpp'
  rw [expectedNextAgeMA_eq_expectedJumpMA_add, expectedNextAgeMA_eq_expectedJumpMA_add] at h
  linarith

/-- Strict monotonicity of `expectedNextAgeMA` in the constant inflow `m`: for any `p : I`,
`0 ≤ α`, and `i < n - m`, `h_i(p, m, α) < h_i(p, m + 1, α)`. -/
theorem expectedNextAgeMA_strictMono_m {n m : ℕ} (p : I) {α : ℝ} (hα : 0 ≤ α)
    {i : Fin (n + 1)} (hi : i.1 < n - m) :
    expectedNextAgeMA n m p α i < expectedNextAgeMA n (m + 1) p α i := by
  have hn : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [expectedNextAgeMA_of_lt_convex p hn hα hi]
  by_cases hi1 : i.1 < n - (m + 1)
  · rw [expectedNextAgeMA_of_lt_convex p hn hα hi1]
    set k : ℕ := i.1 + m
    have hk_cast : ((i.1 + (m + 1) : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast [k]; ring
    have hpow_le : ((k : ℝ) / (n : ℝ)) ^ α ≤ (((k : ℝ) + 1) / (n : ℝ)) ^ α :=
      Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_right (by linarith) hn_pos.le) hα
    have hpow_pos : 0 < (((k : ℝ) + 1) / (n : ℝ)) ^ α :=
      Real.rpow_pos_of_pos (div_pos (by positivity) hn_pos) α
    have hterm_lt :
        (k : ℝ) * ((k : ℝ) / (n : ℝ)) ^ α <
          ((k : ℝ) + 1) * (((k : ℝ) + 1) / (n : ℝ)) ^ α := by
      have hk_nn : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      have h1 : (k : ℝ) * ((k : ℝ) / (n : ℝ)) ^ α ≤ (k : ℝ) * (((k : ℝ) + 1) / (n : ℝ)) ^ α :=
        mul_le_mul_of_nonneg_left hpow_le hk_nn
      have h2 : (k : ℝ) * (((k : ℝ) + 1) / (n : ℝ)) ^ α <
          ((k : ℝ) + 1) * (((k : ℝ) + 1) / (n : ℝ)) ^ α :=
        mul_lt_mul_of_pos_right (by linarith) hpow_pos
      exact h1.trans_lt h2
    have hlin_lt : (k : ℝ) < (k : ℝ) + 1 := by linarith
    rw [hk_cast]
    by_cases hp1 : (p : ℝ) < 1
    · have h1p_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
      have h1 : (p : ℝ) * (k : ℝ) ≤ (p : ℝ) * ((k : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hlin_lt.le p.2.1
      have h2 : (1 - (p : ℝ)) * ((k : ℝ) * ((k : ℝ) / (n : ℝ)) ^ α) <
          (1 - (p : ℝ)) * (((k : ℝ) + 1) * (((k : ℝ) + 1) / (n : ℝ)) ^ α) :=
        mul_lt_mul_of_pos_left hterm_lt h1p_pos
      linarith
    · have hp_eq : (p : ℝ) = 1 := le_antisymm p.2.2 (not_lt.mp hp1)
      rw [hp_eq]
      linarith
  · have hge : n - (m + 1) ≤ i.1 := not_lt.mp hi1
    rw [expectedNextAgeMA_of_ge p hn hα hge]
    have him_lt : ((i.1 + m : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : i.1 + m < n)
    have hdiv_le : ((i.1 + m : ℕ) : ℝ) / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos]
      exact him_lt.le
    have hpow_le : (((i.1 + m : ℕ) : ℝ) / (n : ℝ)) ^ α ≤ 1 :=
      Real.rpow_le_one (by positivity) hdiv_le hα
    have hprod_le :
        ((i.1 + m : ℕ) : ℝ) * (((i.1 + m : ℕ) : ℝ) / (n : ℝ)) ^ α ≤ ((i.1 + m : ℕ) : ℝ) :=
      mul_le_of_le_one_right (Nat.cast_nonneg _) hpow_le
    have h1p0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
    have hmul_le :
        (1 - (p : ℝ)) * (((i.1 + m : ℕ) : ℝ) * (((i.1 + m : ℕ) : ℝ) / (n : ℝ)) ^ α) ≤
          (1 - (p : ℝ)) * ((i.1 + m : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hprod_le h1p0
    linarith

/-- Strict monotonicity of `expectedJumpMA` in the constant inflow `m`. -/
theorem expectedJumpMA_strictMono_m {n m : ℕ} (p : I) {α : ℝ} (hα : 0 ≤ α)
    {i : Fin (n + 1)} (hi : i.1 < n - m) :
    expectedJumpMA n m p α i < expectedJumpMA n (m + 1) p α i := by
  have h := expectedNextAgeMA_strictMono_m p hα hi
  rw [expectedNextAgeMA_eq_expectedJumpMA_add, expectedNextAgeMA_eq_expectedJumpMA_add] at h
  linarith

/-- Strict antitonicity of `expectedNextAgeMA` in the division rate `α`: for `0 < m`, `p < 1`,
`0 < α < α'`, and `i < n - m`, `h_i(p, m, α') < h_i(p, m, α)`. -/
theorem expectedNextAgeMA_strictAnti_alpha {n m : ℕ} {p : I} {α α' : ℝ} (hm : 0 < m)
    (hp1 : (p : ℝ) < 1) (hα : 0 < α) (hα' : α < α') {i : Fin (n + 1)} (hi : i.1 < n - m) :
    expectedNextAgeMA n m p α' i < expectedNextAgeMA n m p α i := by
  have hn : 0 < n := by omega
  have hα'_pos : 0 < α' := hα.trans hα'
  have him_pos : 0 < i.1 + m := by omega
  have him_lt : i.1 + m < n := by omega
  have hb_lt : divProbMA n α (i.1 + m) < divProbMA n α' (i.1 + m) :=
    divProbMA_strictMono_alpha him_pos him_lt hα'
  have hfactor_pos : 0 < (1 - (p : ℝ)) * ((i.1 + m : ℕ) : ℝ) :=
    mul_pos (sub_pos.mpr hp1) (Nat.cast_pos.mpr him_pos)
  have hmul_lt :
      (1 - (p : ℝ)) * ((i.1 + m : ℕ) : ℝ) * divProbMA n α (i.1 + m) <
        (1 - (p : ℝ)) * ((i.1 + m : ℕ) : ℝ) * divProbMA n α' (i.1 + m) :=
    mul_lt_mul_of_pos_left hb_lt hfactor_pos
  rw [expectedNextAgeMA_of_lt p hn hα.le hi, expectedNextAgeMA_of_lt p hn hα'_pos.le hi]
  linarith

/-- Strict antitonicity of `expectedJumpMA` in the division rate `α`. -/
theorem expectedJumpMA_strictAnti_alpha {n m : ℕ} {p : I} {α α' : ℝ} (hm : 0 < m)
    (hp1 : (p : ℝ) < 1) (hα : 0 < α) (hα' : α < α') {i : Fin (n + 1)} (hi : i.1 < n - m) :
    expectedJumpMA n m p α' i < expectedJumpMA n m p α i := by
  have h := expectedNextAgeMA_strictAnti_alpha hm hp1 hα hα' hi
  rw [expectedNextAgeMA_eq_expectedJumpMA_add, expectedNextAgeMA_eq_expectedJumpMA_add] at h
  linarith

/-- Increasing `p` shrinks the set of rejuvenation states. -/
theorem rejuvStateSet_subset_of_p_lt {n m : ℕ} {p p' : I} {α : ℝ} (hm : 0 < m)
    (hn : 0 < n) (hα : 0 < α) (hpp' : p < p') :
    {i : ℕ | ∃ hi : i ≤ n, IsRejuvenationStateMA n m p' α ⟨i, Nat.lt_succ_of_le hi⟩} ⊆
      {i : ℕ | ∃ hi : i ≤ n, IsRejuvenationStateMA n m p α ⟨i, Nat.lt_succ_of_le hi⟩} := by
  rintro i ⟨hi, hrej⟩
  have hilt : i < n - m := by
    by_contra hge
    exact not_isRejuvenationStateMA_of_ge p' hn hα.le (not_lt.mp hge) hrej
  refine ⟨hi, ?_⟩
  rw [isRejuvenationStateMA_iff, isRejuvenationState_iff, ← expectedJumpMA_def] at hrej ⊢
  exact (expectedJumpMA_strictMono_p hm hα hilt hpp').trans hrej

/-- Increasing `m` to `m + 1` shrinks the set of rejuvenation states. -/
theorem rejuvStateSet_subset_of_m_succ {n m : ℕ} (p : I) {α : ℝ} (hn : 0 < n) (hα : 0 ≤ α) :
    {i : ℕ | ∃ hi : i ≤ n, IsRejuvenationStateMA n (m + 1) p α ⟨i, Nat.lt_succ_of_le hi⟩} ⊆
      {i : ℕ | ∃ hi : i ≤ n, IsRejuvenationStateMA n m p α ⟨i, Nat.lt_succ_of_le hi⟩} := by
  rintro i ⟨hi, hrej⟩
  have hilt1 : i < n - (m + 1) := by
    by_contra hge
    exact not_isRejuvenationStateMA_of_ge p hn hα (not_lt.mp hge) hrej
  have hilt : i < n - m := by omega
  refine ⟨hi, ?_⟩
  rw [isRejuvenationStateMA_iff, isRejuvenationState_iff, ← expectedJumpMA_def] at hrej ⊢
  exact (expectedJumpMA_strictMono_m p hα hilt).trans hrej

/-- Increasing `α` enlarges the set of rejuvenation states. -/
theorem rejuvStateSet_subset_of_alpha_lt {n m : ℕ} {p : I} {α α' : ℝ} (hm : 0 < m)
    (hn : 0 < n) (hp1 : (p : ℝ) < 1) (hα : 0 < α) (hα' : α < α') :
    {i : ℕ | ∃ hi : i ≤ n, IsRejuvenationStateMA n m p α ⟨i, Nat.lt_succ_of_le hi⟩} ⊆
      {i : ℕ | ∃ hi : i ≤ n, IsRejuvenationStateMA n m p α' ⟨i, Nat.lt_succ_of_le hi⟩} := by
  rintro i ⟨hi, hrej⟩
  have hilt : i < n - m := by
    by_contra hge
    exact not_isRejuvenationStateMA_of_ge p hn hα.le (not_lt.mp hge) hrej
  refine ⟨hi, ?_⟩
  rw [isRejuvenationStateMA_iff, isRejuvenationState_iff, ← expectedJumpMA_def] at hrej ⊢
  exact (expectedJumpMA_strictAnti_alpha hm hp1 hα hα' hilt).trans hrej

/-! ### Comparative Statics of Rejuvenation Interval Endpoints -/

private lemma c_lt_of_p_lt {n m : ℕ} {p p' : I} (hm : 0 < m) (hn : 0 < n)
    (hpp' : p < p') (hp'1 : (p' : ℝ) < 1) :
    0 < (m : ℝ) / ((1 - (p : ℝ)) * (n : ℝ)) ∧
      (m : ℝ) / ((1 - (p : ℝ)) * (n : ℝ)) < (m : ℝ) / ((1 - (p' : ℝ)) * (n : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1p' : 0 < 1 - (p' : ℝ) := sub_pos.mpr hp'1
  have hp_lt : (p : ℝ) < (p' : ℝ) := hpp'
  have h1p_lt : 1 - (p' : ℝ) < 1 - (p : ℝ) := by linarith
  have h1p : 0 < 1 - (p : ℝ) := h1p'.trans h1p_lt
  refine ⟨by positivity, ?_⟩
  exact div_lt_div_of_pos_left hm_pos (mul_pos h1p' hn_pos)
    (mul_lt_mul_of_pos_right h1p_lt hn_pos)

private lemma c_lt_of_m_succ {n m : ℕ} {p : I} (hm : 0 < m) (hn : 0 < n) (hp1 : (p : ℝ) < 1) :
    0 < (m : ℝ) / ((1 - (p : ℝ)) * (n : ℝ)) ∧
      (m : ℝ) / ((1 - (p : ℝ)) * (n : ℝ)) < ((m + 1 : ℕ) : ℝ) / ((1 - (p : ℝ)) * (n : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1p : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  refine ⟨by positivity, ?_⟩
  exact div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self m) (mul_pos h1p hn_pos)

private lemma ny1_add_one_lt_of_m_succ {n m : ℕ} {p : I} {α : ℝ} (hm : 0 < m)
    (hmn : m + 1 < n) (hp1 : (p : ℝ) < 1) (hα : 0 < α)
    (hc' : ((m + 1 : ℕ) : ℝ) / ((1 - (p : ℝ)) * (n : ℝ)) < rejuvCurveMax α) :
    (n : ℝ) * rejuvLowerRoot α ((m : ℝ) / ((1 - (p : ℝ)) * (n : ℝ))) + 1 <
      (n : ℝ) * rejuvLowerRoot α (((m + 1 : ℕ) : ℝ) / ((1 - (p : ℝ)) * (n : ℝ))) := by
  have hn : 0 < n := (hm.trans (Nat.lt_succ_self m)).trans hmn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1p_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have h1p_le : 1 - (p : ℝ) ≤ 1 := by linarith [p.2.1]
  obtain ⟨hc0, hcc'⟩ := c_lt_of_m_succ hm hn hp1
  have hc : (m : ℝ) / ((1 - (p : ℝ)) * (n : ℝ)) < rejuvCurveMax α := hcc'.trans hc'
  have hc'0 : 0 < ((m + 1 : ℕ) : ℝ) / ((1 - (p : ℝ)) * (n : ℝ)) := hc0.trans hcc'
  set c := (m : ℝ) / ((1 - (p : ℝ)) * (n : ℝ))
  set c' := ((m + 1 : ℕ) : ℝ) / ((1 - (p : ℝ)) * (n : ℝ))
  set y₁ := rejuvLowerRoot α c
  set y₁' := rejuvLowerRoot α c'
  have hy_lt : y₁ < y₁' := (rejuvRoots_strictMono_c hα hc0 hcc' hc').1
  have hy_pos : 0 < y₁ := (rejuvLowerRoot_mem_Ioo hα hc0 hc).1
  have hrpow_lt : y₁ ^ (1 + α) < y₁' ^ (1 + α) :=
    Real.rpow_lt_rpow hy_pos.le hy_lt (by linarith)
  have heq1 : y₁ - y₁ ^ (1 + α) = c := by
    simpa only [rejuvCurve_apply] using rejuvCurve_rejuvLowerRoot hα hc0 hc
  have heq2 : y₁' - y₁' ^ (1 + α) = c' := by
    simpa only [rejuvCurve_apply] using rejuvCurve_rejuvLowerRoot hα hc'0 hc'
  have hcdiff : 1 / (n : ℝ) ≤ c' - c := by
    have hdiff_eq : c' - c = 1 / ((1 - (p : ℝ)) * (n : ℝ)) := by
      dsimp [c, c']
      push_cast
      ring
    rw [hdiff_eq]
    exact one_div_le_one_div_of_le (mul_pos h1p_pos hn_pos)
      (mul_le_of_le_one_left hn_pos.le h1p_le)
  have hydiff : 1 / (n : ℝ) < y₁' - y₁ := by linarith
  have hmul := mul_lt_mul_of_pos_left hydiff hn_pos
  have hny : (n : ℝ) * (1 / (n : ℝ)) = 1 := mul_one_div_cancel hn_pos.ne'
  linarith

private lemma nat_floor_add_one_le_floor_of_add_one_lt {x y : ℝ} (hx : 0 ≤ x) (hxy : x + 1 < y) :
    ⌊x⌋₊ + 1 ≤ ⌊y⌋₊ := by
  refine Nat.le_floor ?_
  push_cast
  linarith [Nat.floor_le hx]

private lemma nat_ceil_add_one_le_ceil_of_add_one_lt {x y : ℝ} (hx : 0 ≤ x) (hxy : x + 1 < y) :
    ⌈x⌉₊ + 1 ≤ ⌈y⌉₊ := by
  refine Nat.succ_le_of_lt (Nat.lt_ceil.mpr ?_)
  linarith [Nat.ceil_lt_add_one hx]

/-- Strict contraction of the real-root interval `(n * y₁ - m, n * y₂ - m)` as `p` increases. -/
theorem rejuvRealRoots_strictMono_p {n m : ℕ} {p p' : I} {α : ℝ} (hm : 0 < m) (hmn : m < n)
    (hpp' : p < p') (hp'1 : (p' : ℝ) < 1) (hα : 0 < α)
    (hc' : (m : ℝ) / ((1 - (p' : ℝ)) * (n : ℝ)) < rejuvCurveMax α) :
    let c := (m : ℝ) / ((1 - (p : ℝ)) * (n : ℝ))
    let c' := (m : ℝ) / ((1 - (p' : ℝ)) * (n : ℝ))
    (n : ℝ) * rejuvLowerRoot α c - (m : ℝ) < (n : ℝ) * rejuvLowerRoot α c' - (m : ℝ) ∧
      (n : ℝ) * rejuvLowerRoot α c' - (m : ℝ) < (n : ℝ) * rejuvUpperRoot α c' - (m : ℝ) ∧
      (n : ℝ) * rejuvUpperRoot α c' - (m : ℝ) < (n : ℝ) * rejuvUpperRoot α c - (m : ℝ) := by
  have hn : 0 < n := hm.trans hmn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨hc0, hcc'⟩ := c_lt_of_p_lt hm hn hpp' hp'1
  obtain ⟨h1, h2, h3⟩ := rejuvRoots_strictMono_c hα hc0 hcc' hc'
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-- Strict contraction of the real-root interval `(n * y₁ - m, n * y₂ - m)` as `m` increases
to `m + 1`. -/
theorem rejuvRealRoots_strictMono_m {n m : ℕ} (p : I) {α : ℝ} (hm : 0 < m) (hmn : m + 1 < n)
    (hp1 : (p : ℝ) < 1) (hα : 0 < α)
    (hc' : ((m + 1 : ℕ) : ℝ) / ((1 - (p : ℝ)) * (n : ℝ)) < rejuvCurveMax α) :
    let c := (m : ℝ) / ((1 - (p : ℝ)) * (n : ℝ))
    let c' := ((m + 1 : ℕ) : ℝ) / ((1 - (p : ℝ)) * (n : ℝ))
    (n : ℝ) * rejuvLowerRoot α c - (m : ℝ) <
        (n : ℝ) * rejuvLowerRoot α c' - ((m + 1 : ℕ) : ℝ) ∧
      (n : ℝ) * rejuvLowerRoot α c' - ((m + 1 : ℕ) : ℝ) <
        (n : ℝ) * rejuvUpperRoot α c' - ((m + 1 : ℕ) : ℝ) ∧
      (n : ℝ) * rejuvUpperRoot α c' - ((m + 1 : ℕ) : ℝ) <
        (n : ℝ) * rejuvUpperRoot α c - (m : ℝ) := by
  intro c c'
  have hn : 0 < n := (hm.trans (Nat.lt_succ_self m)).trans hmn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨hc0, hcc'⟩ := c_lt_of_m_succ hm hn hp1
  obtain ⟨_, h2, h3⟩ := rejuvRoots_strictMono_c hα hc0 hcc' hc'
  have h1 := ny1_add_one_lt_of_m_succ hm hmn hp1 hα hc'
  change (n : ℝ) * rejuvLowerRoot α c + 1 < (n : ℝ) * rejuvLowerRoot α c' at h1
  change rejuvLowerRoot α c' < rejuvUpperRoot α c' at h2
  change rejuvUpperRoot α c' < rejuvUpperRoot α c at h3
  have hm_cast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; rfl
  rw [hm_cast]
  refine ⟨by linarith, by nlinarith, by nlinarith⟩

/-- Strict expansion of the real-root interval `(n * y₁ - m, n * y₂ - m)` as `α` increases. -/
theorem rejuvRealRoots_strictMono_alpha {n m : ℕ} (p : I) {α α' : ℝ} (hm : 0 < m) (hmn : m < n)
    (hp1 : (p : ℝ) < 1) (hα : 0 < α) (hα' : α < α')
    (hc : (m : ℝ) / ((1 - (p : ℝ)) * (n : ℝ)) < rejuvCurveMax α) :
    let c := (m : ℝ) / ((1 - (p : ℝ)) * (n : ℝ))
    (n : ℝ) * rejuvLowerRoot α' c - (m : ℝ) < (n : ℝ) * rejuvLowerRoot α c - (m : ℝ) ∧
      (n : ℝ) * rejuvLowerRoot α c - (m : ℝ) < (n : ℝ) * rejuvUpperRoot α c - (m : ℝ) ∧
      (n : ℝ) * rejuvUpperRoot α c - (m : ℝ) < (n : ℝ) * rejuvUpperRoot α' c - (m : ℝ) := by
  have hn : 0 < n := hm.trans hmn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h1p : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have hc0 : 0 < (m : ℝ) / ((1 - (p : ℝ)) * (n : ℝ)) := by positivity
  obtain ⟨h1, h2, h3⟩ := rejuvRoots_strictMono_alpha hα hα' hc0 hc
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-- Non-strict endpoint monotonicity in `p` for both the exact rejuvenation endpoints
(`rejuvLowerEnd`, `rejuvUpperEnd`) and the root-rounding endpoints (`rejuvLowerRootEnd`,
`rejuvUpperRootEnd`). -/
theorem rejuvEnds_mono_p {n m : ℕ} {p p' : I} {α : ℝ} (hm : 0 < m) (hmn : m < n)
    (hpp' : p < p') (hp'1 : (p' : ℝ) < 1) (hα : 0 < α)
    (hc' : (m : ℝ) / ((1 - (p' : ℝ)) * (n : ℝ)) < rejuvCurveMax α) :
    rejuvLowerEnd n m p α ≤ rejuvLowerEnd n m p' α ∧
      rejuvUpperEnd n m p' α ≤ rejuvUpperEnd n m p α ∧
      rejuvLowerRootEnd n m p α ≤ rejuvLowerRootEnd n m p' α ∧
      rejuvUpperRootEnd n m p' α ≤ rejuvUpperRootEnd n m p α := by
  obtain ⟨h1, _, h3⟩ := rejuvRealRoots_strictMono_p hm hmn hpp' hp'1 hα hc'
  have hny1 : (n : ℝ) * rejuvLowerRoot α ((m : ℝ) / ((1 - (p : ℝ)) * (n : ℝ))) <
      (n : ℝ) * rejuvLowerRoot α ((m : ℝ) / ((1 - (p' : ℝ)) * (n : ℝ))) := by linarith
  have hny2 : (n : ℝ) * rejuvUpperRoot α ((m : ℝ) / ((1 - (p' : ℝ)) * (n : ℝ))) <
      (n : ℝ) * rejuvUpperRoot α ((m : ℝ) / ((1 - (p : ℝ)) * (n : ℝ))) := by linarith
  rw [rejuvLowerEnd_def, rejuvLowerEnd_def, rejuvUpperEnd_def, rejuvUpperEnd_def,
    rejuvLowerRootEnd_def, rejuvLowerRootEnd_def, rejuvUpperRootEnd_def, rejuvUpperRootEnd_def]
  exact ⟨Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.floor_mono hny1.le) 1) m,
    Nat.sub_le_sub_right (Nat.sub_le_sub_right (Nat.ceil_mono hny2.le) 1) m,
    Nat.sub_le_sub_right (Nat.ceil_mono hny1.le) m,
    Nat.sub_le_sub_right (Nat.floor_mono hny2.le) m⟩

/-- Endpoint monotonicity as `m` increases to `m + 1`: `i₁(m) ≤ i₁(m + 1)` and strictly
`i₂(m + 1) < i₂(m)`, for both the exact endpoints and the root-rounding endpoints. -/
theorem rejuvEnds_mono_m {n m : ℕ} (p : I) {α : ℝ} (hm : 0 < m) (hmn : m + 1 < n)
    (hp1 : (p : ℝ) < 1) (hα : 0 < α)
    (hc' : ((m + 1 : ℕ) : ℝ) / ((1 - (p : ℝ)) * (n : ℝ)) < rejuvCurveMax α) :
    rejuvLowerEnd n m p α ≤ rejuvLowerEnd n (m + 1) p α ∧
      rejuvUpperEnd n (m + 1) p α < rejuvUpperEnd n m p α ∧
      rejuvLowerRootEnd n m p α ≤ rejuvLowerRootEnd n (m + 1) p α ∧
      rejuvUpperRootEnd n (m + 1) p α < rejuvUpperRootEnd n m p α := by
  have hn : 0 < n := (hm.trans (Nat.lt_succ_self m)).trans hmn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h1p : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  obtain ⟨hc0, hcc'⟩ := c_lt_of_m_succ hm hn hp1
  have hc : (m : ℝ) / ((1 - (p : ℝ)) * (n : ℝ)) < rejuvCurveMax α := hcc'.trans hc'
  have hc'0 : 0 < ((m + 1 : ℕ) : ℝ) / ((1 - (p : ℝ)) * (n : ℝ)) := hc0.trans hcc'
  set c := (m : ℝ) / ((1 - (p : ℝ)) * (n : ℝ))
  set c' := ((m + 1 : ℕ) : ℝ) / ((1 - (p : ℝ)) * (n : ℝ))
  have hy1_pos : 0 < (n : ℝ) * rejuvLowerRoot α c :=
    mul_pos hn_pos (rejuvLowerRoot_mem_Ioo hα hc0 hc).1
  have hny1_step := ny1_add_one_lt_of_m_succ hm hmn hp1 hα hc'
  have hfloor1 : ⌊(n : ℝ) * rejuvLowerRoot α c⌋₊ + 1 ≤ ⌊(n : ℝ) * rejuvLowerRoot α c'⌋₊ :=
    nat_floor_add_one_le_floor_of_add_one_lt hy1_pos.le hny1_step
  have hceil1 : ⌈(n : ℝ) * rejuvLowerRoot α c⌉₊ + 1 ≤ ⌈(n : ℝ) * rejuvLowerRoot α c'⌉₊ :=
    nat_ceil_add_one_le_ceil_of_add_one_lt hy1_pos.le hny1_step
  have hy2_lt : rejuvUpperRoot α c' < rejuvUpperRoot α c :=
    (rejuvRoots_strictMono_c hα hc0 hcc' hc').2.2
  have hny2_lt : (n : ℝ) * rejuvUpperRoot α c' < (n : ℝ) * rejuvUpperRoot α c :=
    mul_lt_mul_of_pos_left hy2_lt hn_pos
  have hceil2 : ⌈(n : ℝ) * rejuvUpperRoot α c'⌉₊ ≤ ⌈(n : ℝ) * rejuvUpperRoot α c⌉₊ :=
    Nat.ceil_mono hny2_lt.le
  have hfloor2 : ⌊(n : ℝ) * rejuvUpperRoot α c'⌋₊ ≤ ⌊(n : ℝ) * rejuvUpperRoot α c⌋₊ :=
    Nat.floor_mono hny2_lt.le
  have hm1_lt_ny2' : ((m + 1 : ℕ) : ℝ) < (n : ℝ) * rejuvUpperRoot α c' := by
    have hlt := div_lt_rejuvLowerRoot (Nat.succ_pos m) hmn p.2.1 hp1 hα hc'
    have hroot : rejuvLowerRoot α c' < rejuvUpperRoot α c' :=
      rejuvLowerRoot_lt_upperRoot hα hc'0 hc'
    have hmul : ((m + 1 : ℕ) : ℝ) < (n : ℝ) * rejuvLowerRoot α c' := by
      rwa [div_lt_iff₀ hn_pos, mul_comm] at hlt
    exact hmul.trans (mul_lt_mul_of_pos_left hroot hn_pos)
  have hm1_lt_ceil2' : m + 1 < ⌈(n : ℝ) * rejuvUpperRoot α c'⌉₊ := Nat.lt_ceil.mpr hm1_lt_ny2'
  have hm1_le_floor2' : m + 1 ≤ ⌊(n : ℝ) * rejuvUpperRoot α c'⌋₊ :=
    Nat.le_floor hm1_lt_ny2'.le
  rw [rejuvLowerEnd_def, rejuvLowerEnd_def, rejuvUpperEnd_def, rejuvUpperEnd_def,
    rejuvLowerRootEnd_def, rejuvLowerRootEnd_def, rejuvUpperRootEnd_def, rejuvUpperRootEnd_def]
  change ⌊(n : ℝ) * rejuvLowerRoot α c⌋₊ + 1 - m ≤
      ⌊(n : ℝ) * rejuvLowerRoot α c'⌋₊ + 1 - (m + 1) ∧
    ⌈(n : ℝ) * rejuvUpperRoot α c'⌉₊ - 1 - (m + 1) <
      ⌈(n : ℝ) * rejuvUpperRoot α c⌉₊ - 1 - m ∧
    ⌈(n : ℝ) * rejuvLowerRoot α c⌉₊ - m ≤
      ⌈(n : ℝ) * rejuvLowerRoot α c'⌉₊ - (m + 1) ∧
    ⌊(n : ℝ) * rejuvUpperRoot α c'⌋₊ - (m + 1) <
      ⌊(n : ℝ) * rejuvUpperRoot α c⌋₊ - m
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- Non-strict endpoint monotonicity in `α` for both the exact rejuvenation endpoints and the
root-rounding endpoints. -/
theorem rejuvEnds_mono_alpha {n m : ℕ} (p : I) {α α' : ℝ} (hm : 0 < m) (hmn : m < n)
    (hp1 : (p : ℝ) < 1) (hα : 0 < α) (hα' : α < α')
    (hc : (m : ℝ) / ((1 - (p : ℝ)) * (n : ℝ)) < rejuvCurveMax α) :
    rejuvLowerEnd n m p α' ≤ rejuvLowerEnd n m p α ∧
      rejuvUpperEnd n m p α ≤ rejuvUpperEnd n m p α' ∧
      rejuvLowerRootEnd n m p α' ≤ rejuvLowerRootEnd n m p α ∧
      rejuvUpperRootEnd n m p α ≤ rejuvUpperRootEnd n m p α' := by
  obtain ⟨h1, _, h3⟩ := rejuvRealRoots_strictMono_alpha p hm hmn hp1 hα hα' hc
  have hny1 : (n : ℝ) * rejuvLowerRoot α' ((m : ℝ) / ((1 - (p : ℝ)) * (n : ℝ))) <
      (n : ℝ) * rejuvLowerRoot α ((m : ℝ) / ((1 - (p : ℝ)) * (n : ℝ))) := by linarith
  have hny2 : (n : ℝ) * rejuvUpperRoot α ((m : ℝ) / ((1 - (p : ℝ)) * (n : ℝ))) <
      (n : ℝ) * rejuvUpperRoot α' ((m : ℝ) / ((1 - (p : ℝ)) * (n : ℝ))) := by linarith
  rw [rejuvLowerEnd_def, rejuvLowerEnd_def, rejuvUpperEnd_def, rejuvUpperEnd_def,
    rejuvLowerRootEnd_def, rejuvLowerRootEnd_def, rejuvUpperRootEnd_def, rejuvUpperRootEnd_def]
  exact ⟨Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.floor_mono hny1.le) 1) m,
    Nat.sub_le_sub_right (Nat.sub_le_sub_right (Nat.ceil_mono hny2.le) 1) m,
    Nat.sub_le_sub_right (Nat.ceil_mono hny1.le) m,
    Nat.sub_le_sub_right (Nat.floor_mono hny2.le) m⟩

/-- Sharp non-strict comparative statics for the exact discrete rejuvenation endpoints
`rejuvLowerEnd` and `rejuvUpperEnd` across perturbations in `p`, `m`, and `α`. -/
theorem prop_cop_nonstrict {n m : ℕ} (p : I) (α : ℝ) (hm : 0 < m) (hα : 0 < α) :
    (∀ {p' : I}, m < n → p < p' → (p' : ℝ) < 1 →
      (m : ℝ) / ((1 - (p' : ℝ)) * (n : ℝ)) < rejuvCurveMax α →
      rejuvLowerEnd n m p' α ≤ rejuvUpperEnd n m p' α →
      rejuvLowerEnd n m p α ≤ rejuvLowerEnd n m p' α ∧
        rejuvLowerEnd n m p' α ≤ rejuvUpperEnd n m p' α ∧
        rejuvUpperEnd n m p' α ≤ rejuvUpperEnd n m p α) ∧
    (m + 1 < n → (p : ℝ) < 1 →
      ((m + 1 : ℕ) : ℝ) / ((1 - (p : ℝ)) * (n : ℝ)) < rejuvCurveMax α →
      rejuvLowerEnd n (m + 1) p α ≤ rejuvUpperEnd n (m + 1) p α →
      rejuvLowerEnd n m p α ≤ rejuvLowerEnd n (m + 1) p α ∧
        rejuvLowerEnd n (m + 1) p α ≤ rejuvUpperEnd n (m + 1) p α ∧
        rejuvUpperEnd n (m + 1) p α < rejuvUpperEnd n m p α) ∧
    (∀ {α' : ℝ}, m < n → (p : ℝ) < 1 → α < α' →
      (m : ℝ) / ((1 - (p : ℝ)) * (n : ℝ)) < rejuvCurveMax α →
      rejuvLowerEnd n m p α ≤ rejuvUpperEnd n m p α →
      rejuvLowerEnd n m p α' ≤ rejuvLowerEnd n m p α ∧
        rejuvLowerEnd n m p α ≤ rejuvUpperEnd n m p α ∧
        rejuvUpperEnd n m p α ≤ rejuvUpperEnd n m p α') := by
  refine ⟨?_, ?_, ?_⟩
  · intro p' hmn hpp' hp'1 hc' hne
    obtain ⟨hl, hu, _⟩ := rejuvEnds_mono_p hm hmn hpp' hp'1 hα hc'
    exact ⟨hl, hne, hu⟩
  · intro hmn hp1 hc' hne
    obtain ⟨hl, hu, _⟩ := rejuvEnds_mono_m p hm hmn hp1 hα hc'
    exact ⟨hl, hne, hu⟩
  · intro α' hmn hp1 hα' hc hne
    obtain ⟨hl, hu, _⟩ := rejuvEnds_mono_alpha p hm hmn hp1 hα hα' hc
    exact ⟨hl, hne, hu⟩

/-- Comparative statics for both the continuous real-root intervals `(n * y₁ - m, n * y₂ - m)`
(strict containment) and the floor/ceiling real-root endpoint formulas `rejuvLowerRootEnd` and
`rejuvUpperRootEnd` (sharp non-strict monotonicity, with strict upper decrease in `m`). -/
theorem prop_cop_realRoots {n m : ℕ} (p : I) (α : ℝ) (hm : 0 < m) (hα : 0 < α) :
    (∀ {p' : I}, m < n → p < p' → (p' : ℝ) < 1 →
      (m : ℝ) / ((1 - (p' : ℝ)) * (n : ℝ)) < rejuvCurveMax α →
      let c := (m : ℝ) / ((1 - (p : ℝ)) * (n : ℝ))
      let c' := (m : ℝ) / ((1 - (p' : ℝ)) * (n : ℝ))
      ((n : ℝ) * rejuvLowerRoot α c - (m : ℝ) < (n : ℝ) * rejuvLowerRoot α c' - (m : ℝ) ∧
        (n : ℝ) * rejuvLowerRoot α c' - (m : ℝ) < (n : ℝ) * rejuvUpperRoot α c' - (m : ℝ) ∧
        (n : ℝ) * rejuvUpperRoot α c' - (m : ℝ) < (n : ℝ) * rejuvUpperRoot α c - (m : ℝ)) ∧
      (rejuvLowerRootEnd n m p' α ≤ rejuvUpperRootEnd n m p' α →
        rejuvLowerRootEnd n m p α ≤ rejuvLowerRootEnd n m p' α ∧
          rejuvLowerRootEnd n m p' α ≤ rejuvUpperRootEnd n m p' α ∧
          rejuvUpperRootEnd n m p' α ≤ rejuvUpperRootEnd n m p α)) ∧
    (m + 1 < n → (p : ℝ) < 1 →
      ((m + 1 : ℕ) : ℝ) / ((1 - (p : ℝ)) * (n : ℝ)) < rejuvCurveMax α →
      let c := (m : ℝ) / ((1 - (p : ℝ)) * (n : ℝ))
      let c' := ((m + 1 : ℕ) : ℝ) / ((1 - (p : ℝ)) * (n : ℝ))
      ((n : ℝ) * rejuvLowerRoot α c - (m : ℝ) <
          (n : ℝ) * rejuvLowerRoot α c' - ((m + 1 : ℕ) : ℝ) ∧
        (n : ℝ) * rejuvLowerRoot α c' - ((m + 1 : ℕ) : ℝ) <
          (n : ℝ) * rejuvUpperRoot α c' - ((m + 1 : ℕ) : ℝ) ∧
        (n : ℝ) * rejuvUpperRoot α c' - ((m + 1 : ℕ) : ℝ) <
          (n : ℝ) * rejuvUpperRoot α c - (m : ℝ)) ∧
      (rejuvLowerRootEnd n (m + 1) p α ≤ rejuvUpperRootEnd n (m + 1) p α →
        rejuvLowerRootEnd n m p α ≤ rejuvLowerRootEnd n (m + 1) p α ∧
          rejuvLowerRootEnd n (m + 1) p α ≤ rejuvUpperRootEnd n (m + 1) p α ∧
          rejuvUpperRootEnd n (m + 1) p α < rejuvUpperRootEnd n m p α)) ∧
    (∀ {α' : ℝ}, m < n → (p : ℝ) < 1 → α < α' →
      (m : ℝ) / ((1 - (p : ℝ)) * (n : ℝ)) < rejuvCurveMax α →
      let c := (m : ℝ) / ((1 - (p : ℝ)) * (n : ℝ))
      ((n : ℝ) * rejuvLowerRoot α' c - (m : ℝ) < (n : ℝ) * rejuvLowerRoot α c - (m : ℝ) ∧
        (n : ℝ) * rejuvLowerRoot α c - (m : ℝ) < (n : ℝ) * rejuvUpperRoot α c - (m : ℝ) ∧
        (n : ℝ) * rejuvUpperRoot α c - (m : ℝ) < (n : ℝ) * rejuvUpperRoot α' c - (m : ℝ)) ∧
      (rejuvLowerRootEnd n m p α ≤ rejuvUpperRootEnd n m p α →
        rejuvLowerRootEnd n m p α' ≤ rejuvLowerRootEnd n m p α ∧
          rejuvLowerRootEnd n m p α ≤ rejuvUpperRootEnd n m p α ∧
          rejuvUpperRootEnd n m p α ≤ rejuvUpperRootEnd n m p α')) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p' hmn hpp' hp'1 hc'
    refine ⟨rejuvRealRoots_strictMono_p hm hmn hpp' hp'1 hα hc', fun hne ↦ ?_⟩
    obtain ⟨_, _, hl, hu⟩ := rejuvEnds_mono_p hm hmn hpp' hp'1 hα hc'
    exact ⟨hl, hne, hu⟩
  · intro hmn hp1 hc'
    refine ⟨rejuvRealRoots_strictMono_m p hm hmn hp1 hα hc', fun hne ↦ ?_⟩
    obtain ⟨_, _, hl, hu⟩ := rejuvEnds_mono_m p hm hmn hp1 hα hc'
    exact ⟨hl, hne, hu⟩
  · intro α' hmn hp1 hα' hc
    refine ⟨rejuvRealRoots_strictMono_alpha p hm hmn hp1 hα hα' hc, fun hne ↦ ?_⟩
    obtain ⟨_, _, hl, hu⟩ := rejuvEnds_mono_alpha p hm hmn hp1 hα hα' hc
    exact ⟨hl, hne, hu⟩

/-- Full comparative statics for the rejuvenation interval across perturbations in `p`, `m`, and
`α`, combining rejuvenation-set inclusion, exact discrete endpoint monotonicity, and strict
containment of the underlying continuous real-root intervals. -/
theorem prop_cop {n m : ℕ} (p : I) (α : ℝ) (hm : 0 < m) (hα : 0 < α) :
    (∀ {p' : I}, m < n → p < p' → (p' : ℝ) < 1 →
      {i : ℕ | ∃ hi : i ≤ n, IsRejuvenationStateMA n m p' α ⟨i, Nat.lt_succ_of_le hi⟩} ⊆
        {i : ℕ | ∃ hi : i ≤ n, IsRejuvenationStateMA n m p α ⟨i, Nat.lt_succ_of_le hi⟩}) ∧
    (∀ {p' : I}, m < n → p < p' → (p' : ℝ) < 1 →
      (m : ℝ) / ((1 - (p' : ℝ)) * (n : ℝ)) < rejuvCurveMax α →
      rejuvLowerEnd n m p' α ≤ rejuvUpperEnd n m p' α →
      rejuvLowerEnd n m p α ≤ rejuvLowerEnd n m p' α ∧
        rejuvLowerEnd n m p' α ≤ rejuvUpperEnd n m p' α ∧
        rejuvUpperEnd n m p' α ≤ rejuvUpperEnd n m p α) ∧
    (m + 1 < n → (p : ℝ) < 1 →
      {i : ℕ | ∃ hi : i ≤ n, IsRejuvenationStateMA n (m + 1) p α ⟨i, Nat.lt_succ_of_le hi⟩} ⊆
        {i : ℕ | ∃ hi : i ≤ n, IsRejuvenationStateMA n m p α ⟨i, Nat.lt_succ_of_le hi⟩}) ∧
    (m + 1 < n → (p : ℝ) < 1 →
      ((m + 1 : ℕ) : ℝ) / ((1 - (p : ℝ)) * (n : ℝ)) < rejuvCurveMax α →
      rejuvLowerEnd n (m + 1) p α ≤ rejuvUpperEnd n (m + 1) p α →
      rejuvLowerEnd n m p α ≤ rejuvLowerEnd n (m + 1) p α ∧
        rejuvLowerEnd n (m + 1) p α ≤ rejuvUpperEnd n (m + 1) p α ∧
        rejuvUpperEnd n (m + 1) p α < rejuvUpperEnd n m p α) ∧
    (∀ {α' : ℝ}, m < n → (p : ℝ) < 1 → α < α' →
      {i : ℕ | ∃ hi : i ≤ n, IsRejuvenationStateMA n m p α ⟨i, Nat.lt_succ_of_le hi⟩} ⊆
        {i : ℕ | ∃ hi : i ≤ n, IsRejuvenationStateMA n m p α' ⟨i, Nat.lt_succ_of_le hi⟩}) ∧
    (∀ {α' : ℝ}, m < n → (p : ℝ) < 1 → α < α' →
      (m : ℝ) / ((1 - (p : ℝ)) * (n : ℝ)) < rejuvCurveMax α →
      rejuvLowerEnd n m p α ≤ rejuvUpperEnd n m p α →
      rejuvLowerEnd n m p α' ≤ rejuvLowerEnd n m p α ∧
        rejuvLowerEnd n m p α ≤ rejuvUpperEnd n m p α ∧
        rejuvUpperEnd n m p α ≤ rejuvUpperEnd n m p α') := by
  obtain ⟨hp_end, hm_end, hα_end⟩ := prop_cop_nonstrict p α hm hα
  refine ⟨fun hmn hpp' _ ↦ rejuvStateSet_subset_of_p_lt hm (hm.trans hmn) hα hpp',
    hp_end,
    fun hmn _ ↦ rejuvStateSet_subset_of_m_succ p ((hm.trans (Nat.lt_succ_self m)).trans hmn) hα.le,
    hm_end,
    fun hmn hp1 hα' ↦ rejuvStateSet_subset_of_alpha_lt hm (hm.trans hmn) hp1 hα hα',
    hα_end⟩

/-! ### Sharpness Counterexamples for Discrete Endpoints -/

private lemma rejuvCurve_nat_eq (k : ℕ) (y : ℝ) :
    rejuvCurve (k : ℝ) y = y - y ^ (k + 1) := by
  rw [rejuvCurve_apply]
  have hk : (1 : ℝ) + (k : ℝ) = ((k + 1 : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hk, Real.rpow_natCast]

private lemma rejuvRoots_bounds_of_curve {α c a b d e : ℝ} (hα : 0 < α) (hc0 : 0 < c)
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) (hd0 : 0 ≤ d) (hde : d ≤ e) (he1 : e ≤ 1)
    (ha : rejuvCurve α a < c) (hb : c < rejuvCurve α b)
    (hd : c < rejuvCurve α d) (he : rejuvCurve α e < c) :
    c < rejuvCurveMax α ∧
      (a < rejuvLowerRoot α c ∧ rejuvLowerRoot α c < b) ∧
      (d < rejuvUpperRoot α c ∧ rejuvUpperRoot α c < e) := by
  have hb_mem : b ∈ Set.Icc 0 1 := ⟨ha0.trans hab, hb1⟩
  have hc : c < rejuvCurveMax α := hb.trans_le (rejuvCurve_le_max hα hb_mem)
  have hb_mem' := (rejuvCurve_gt_iff_mem_Ioo hα hc0 hc hb_mem).mp hb
  have hd_mem : d ∈ Set.Icc 0 1 := ⟨hd0, hde.trans he1⟩
  have hd_mem' := (rejuvCurve_gt_iff_mem_Ioo hα hc0 hc hd_mem).mp hd
  have ha_mem : a ∈ Set.Icc 0 1 := ⟨ha0, hab.trans hb1⟩
  have ha_not : ¬ (rejuvLowerRoot α c ≤ a ∧ a ≤ rejuvUpperRoot α c) :=
    (rejuvCurve_ge_iff_mem_Icc hα hc0 hc ha_mem).not.mp (not_le.mpr ha)
  have he_mem : e ∈ Set.Icc 0 1 := ⟨hd0.trans hde, he1⟩
  have he_not : ¬ (rejuvLowerRoot α c ≤ e ∧ e ≤ rejuvUpperRoot α c) :=
    (rejuvCurve_ge_iff_mem_Icc hα hc0 hc he_mem).not.mp (not_le.mpr he)
  have ha_lt : a < rejuvLowerRoot α c := by
    by_contra hle
    exact ha_not ⟨not_lt.mp hle, by linarith [hb_mem'.2]⟩
  have he_gt : rejuvUpperRoot α c < e := by
    by_contra hle
    exact he_not ⟨by linarith [hd_mem'.1], not_lt.mp hle⟩
  exact ⟨hc, ⟨ha_lt, hb_mem'.1⟩, ⟨hd_mem'.2, he_gt⟩⟩

private lemma floor_ceil_of_mul_Ioo {n k : ℕ} {y : ℝ} (hn : 0 < n)
    (hl : (k : ℝ) / (n : ℝ) < y) (hu : y < ((k + 1 : ℕ) : ℝ) / (n : ℝ)) :
    ⌊(n : ℝ) * y⌋₊ = k ∧ ⌈(n : ℝ) * y⌉₊ = k + 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 : (k : ℝ) < (n : ℝ) * y := by
    have := (div_lt_iff₀ hn_pos).mp hl
    linarith
  have h2 : (n : ℝ) * y < ((k + 1 : ℕ) : ℝ) := by
    have := (lt_div_iff₀ hn_pos).mp hu
    linarith
  have hfloor : ⌊(n : ℝ) * y⌋₊ = k := by
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    rw [Nat.floor_eq_iff (hk_nn.trans h1.le)]
    push_cast at h2
    exact ⟨h1.le, h2⟩
  have hceil : ⌈(n : ℝ) * y⌉₊ = k + 1 :=
    le_antisymm (Nat.ceil_le.mpr h2.le) (Nat.succ_le_of_lt (Nat.lt_ceil.mpr h1))
  exact ⟨hfloor, hceil⟩

private lemma rejuvEnds_and_set_of_bounds {n m k1 k2 : ℕ} {p : I} {α : ℝ}
    (hm : 0 < m) (hmn : m < n) (hp1 : (p : ℝ) < 1) (hα : 0 < α)
    (hc : (m : ℝ) / ((1 - (p : ℝ)) * (n : ℝ)) < rejuvCurveMax α)
    (h1l : (k1 : ℝ) / (n : ℝ) < rejuvLowerRoot α ((m : ℝ) / ((1 - (p : ℝ)) * (n : ℝ))))
    (h1u : rejuvLowerRoot α ((m : ℝ) / ((1 - (p : ℝ)) * (n : ℝ))) <
      ((k1 + 1 : ℕ) : ℝ) / (n : ℝ))
    (h2l : (k2 : ℝ) / (n : ℝ) < rejuvUpperRoot α ((m : ℝ) / ((1 - (p : ℝ)) * (n : ℝ))))
    (h2u : rejuvUpperRoot α ((m : ℝ) / ((1 - (p : ℝ)) * (n : ℝ))) <
      ((k2 + 1 : ℕ) : ℝ) / (n : ℝ)) :
    rejuvLowerEnd n m p α = k1 + 1 - m ∧
      rejuvUpperEnd n m p α = k2 - m ∧
      rejuvLowerRootEnd n m p α = k1 + 1 - m ∧
      rejuvUpperRootEnd n m p α = k2 - m ∧
      {i : ℕ | ∃ hi : i ≤ n, IsRejuvenationStateMA n m p α ⟨i, Nat.lt_succ_of_le hi⟩} =
        Set.Icc (k1 + 1 - m) (k2 - m) := by
  have hn : 0 < n := hm.trans hmn
  obtain ⟨hf1, hc1⟩ := floor_ceil_of_mul_Ioo hn h1l h1u
  obtain ⟨hf2, hc2⟩ := floor_ceil_of_mul_Ioo hn h2l h2u
  have hset := rejuvStateSet_eq_Icc hm hmn hp1 hα hc
  rw [rejuvLowerEnd_def, rejuvUpperEnd_def, hf1, hc2] at hset
  rw [rejuvLowerEnd_def, rejuvUpperEnd_def, rejuvLowerRootEnd_def, rejuvUpperRootEnd_def,
    hf1, hc1, hf2, hc2]
  refine ⟨rfl, by omega, rfl, rfl, ?_⟩
  have hsub : k2 + 1 - 1 - m = k2 - m := by omega
  simpa only [hsub] using hset

private lemma rejuvEnds_and_set_of_nat_pow {n m k1 k2 r : ℕ} {p : I} {c : ℝ}
    (hm : 0 < m) (hmn : m < n) (hr : 0 < r) (hp1 : (p : ℝ) < 1)
    (hc_eq : (m : ℝ) / ((1 - (p : ℝ)) * (n : ℝ)) = c) (hc0 : 0 < c)
    (hk1 : k1 < n) (hk2 : k2 < n)
    (ha : (k1 : ℝ) / (n : ℝ) - ((k1 : ℝ) / (n : ℝ)) ^ (r + 1) < c)
    (hb : c < ((k1 + 1 : ℕ) : ℝ) / (n : ℝ) - (((k1 + 1 : ℕ) : ℝ) / (n : ℝ)) ^ (r + 1))
    (hd : c < (k2 : ℝ) / (n : ℝ) - ((k2 : ℝ) / (n : ℝ)) ^ (r + 1))
    (he : ((k2 + 1 : ℕ) : ℝ) / (n : ℝ) - (((k2 + 1 : ℕ) : ℝ) / (n : ℝ)) ^ (r + 1) < c) :
    rejuvLowerEnd n m p (r : ℝ) = k1 + 1 - m ∧
      rejuvUpperEnd n m p (r : ℝ) = k2 - m ∧
      rejuvLowerRootEnd n m p (r : ℝ) = k1 + 1 - m ∧
      rejuvUpperRootEnd n m p (r : ℝ) = k2 - m ∧
      {i : ℕ | ∃ hi : i ≤ n, IsRejuvenationStateMA n m p (r : ℝ) ⟨i, Nat.lt_succ_of_le hi⟩} =
        Set.Icc (k1 + 1 - m) (k2 - m) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (hm.trans hmn)
  have hα : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have ha0 : 0 ≤ (k1 : ℝ) / (n : ℝ) := by positivity
  have hab : (k1 : ℝ) / (n : ℝ) ≤ ((k1 + 1 : ℕ) : ℝ) / (n : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k1) hn_pos.le
  have hb1 : ((k1 + 1 : ℕ) : ℝ) / (n : ℝ) ≤ 1 := by
    rw [div_le_one hn_pos]
    exact_mod_cast Nat.succ_le_of_lt hk1
  have hd0 : 0 ≤ (k2 : ℝ) / (n : ℝ) := by positivity
  have hde : (k2 : ℝ) / (n : ℝ) ≤ ((k2 + 1 : ℕ) : ℝ) / (n : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k2) hn_pos.le
  have he1 : ((k2 + 1 : ℕ) : ℝ) / (n : ℝ) ≤ 1 := by
    rw [div_le_one hn_pos]
    exact_mod_cast Nat.succ_le_of_lt hk2
  have ha' : rejuvCurve (r : ℝ) ((k1 : ℝ) / (n : ℝ)) < c := by rwa [rejuvCurve_nat_eq]
  have hb' : c < rejuvCurve (r : ℝ) (((k1 + 1 : ℕ) : ℝ) / (n : ℝ)) := by rwa [rejuvCurve_nat_eq]
  have hd' : c < rejuvCurve (r : ℝ) ((k2 : ℝ) / (n : ℝ)) := by rwa [rejuvCurve_nat_eq]
  have he' : rejuvCurve (r : ℝ) (((k2 + 1 : ℕ) : ℝ) / (n : ℝ)) < c := by rwa [rejuvCurve_nat_eq]
  obtain ⟨hc_max, ⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩ :=
    rejuvRoots_bounds_of_curve hα hc0 ha0 hab hb1 hd0 hde he1 ha' hb' hd' he'
  rw [← hc_eq] at hc_max h1l h1u h2l h2u
  exact rejuvEnds_and_set_of_bounds hm hmn hp1 hα hc_max h1l h1u h2l h2u

/-- Concrete counterexamples on `IsRejuvenationStateMA`, exact endpoints, and root-rounding
endpoints showing why strict inequalities fail in all three comparative-statics directions:
1. For `(n, m, α) = (100, 15, 2)`, increasing `p` from `1 / 2` to `5001 / 10000` leaves the
   rejuvenation set `Set.Icc 19 63` and both endpoints `(19, 63)` unchanged.
2. For `(n, p, α) = (10, 0, 1)`, increasing `m` from `1` to `2` changes the rejuvenation set from
   `Set.Icc 1 7` to `Set.Icc 1 5`, leaving `i₁(1) = 1 = i₁(2)` unchanged; moreover at
   `(n, p, α) = (10, 3 / 16, 1)` and `m = 2`, the rejuvenation set is the singleton `Set.Icc 3 3`
   with `i₁ = 3 = i₂`.
3. For `(n, m, p) = (10, 1, 0)`, increasing `α` from `2` to `3` leaves the rejuvenation set
   `Set.Icc 1 8` and both endpoints `(1, 8)` unchanged. -/
theorem prop_cop_counterexample :
    let pHalf : I := ⟨1 / 2, by constructor <;> norm_num⟩
    let pPerturb : I := ⟨5001 / 10000, by constructor <;> norm_num⟩
    let pZero : I := ⟨0, by constructor <;> norm_num⟩
    let pSing : I := ⟨3 / 16, by constructor <;> norm_num⟩
    (pHalf < pPerturb ∧ (pPerturb : ℝ) < 1 ∧
      {i : ℕ | ∃ hi : i ≤ 100, IsRejuvenationStateMA 100 15 pHalf 2 ⟨i, Nat.lt_succ_of_le hi⟩} =
        Set.Icc 19 63 ∧
      {i : ℕ | ∃ hi : i ≤ 100,
        IsRejuvenationStateMA 100 15 pPerturb 2 ⟨i, Nat.lt_succ_of_le hi⟩} = Set.Icc 19 63 ∧
      rejuvLowerEnd 100 15 pHalf 2 = 19 ∧ rejuvLowerEnd 100 15 pPerturb 2 = 19 ∧
      rejuvUpperEnd 100 15 pHalf 2 = 63 ∧ rejuvUpperEnd 100 15 pPerturb 2 = 63 ∧
      rejuvLowerRootEnd 100 15 pHalf 2 = 19 ∧ rejuvLowerRootEnd 100 15 pPerturb 2 = 19 ∧
      rejuvUpperRootEnd 100 15 pHalf 2 = 63 ∧ rejuvUpperRootEnd 100 15 pPerturb 2 = 63) ∧
    ({i : ℕ | ∃ hi : i ≤ 10, IsRejuvenationStateMA 10 1 pZero 1 ⟨i, Nat.lt_succ_of_le hi⟩} =
        Set.Icc 1 7 ∧
      {i : ℕ | ∃ hi : i ≤ 10, IsRejuvenationStateMA 10 2 pZero 1 ⟨i, Nat.lt_succ_of_le hi⟩} =
        Set.Icc 1 5 ∧
      rejuvLowerEnd 10 1 pZero 1 = 1 ∧ rejuvLowerEnd 10 2 pZero 1 = 1 ∧
      rejuvLowerRootEnd 10 1 pZero 1 = 1 ∧ rejuvLowerRootEnd 10 2 pZero 1 = 1 ∧
      {i : ℕ | ∃ hi : i ≤ 10, IsRejuvenationStateMA 10 2 pSing 1 ⟨i, Nat.lt_succ_of_le hi⟩} =
        Set.Icc 3 3 ∧
      rejuvLowerEnd 10 2 pSing 1 = 3 ∧ rejuvUpperEnd 10 2 pSing 1 = 3 ∧
      rejuvLowerRootEnd 10 2 pSing 1 = 3 ∧ rejuvUpperRootEnd 10 2 pSing 1 = 3) ∧
    ({i : ℕ | ∃ hi : i ≤ 10, IsRejuvenationStateMA 10 1 pZero 2 ⟨i, Nat.lt_succ_of_le hi⟩} =
        Set.Icc 1 8 ∧
      {i : ℕ | ∃ hi : i ≤ 10, IsRejuvenationStateMA 10 1 pZero 3 ⟨i, Nat.lt_succ_of_le hi⟩} =
        Set.Icc 1 8 ∧
      rejuvLowerEnd 10 1 pZero 2 = 1 ∧ rejuvLowerEnd 10 1 pZero 3 = 1 ∧
      rejuvUpperEnd 10 1 pZero 2 = 8 ∧ rejuvUpperEnd 10 1 pZero 3 = 8 ∧
      rejuvLowerRootEnd 10 1 pZero 2 = 1 ∧ rejuvLowerRootEnd 10 1 pZero 3 = 1 ∧
      rejuvUpperRootEnd 10 1 pZero 2 = 8 ∧ rejuvUpperRootEnd 10 1 pZero 3 = 8) := by
  intro pHalf pPerturb pZero pSing
  have hpHalf_val : (pHalf : ℝ) = 1 / 2 := rfl
  have hpPert_val : (pPerturb : ℝ) = 5001 / 10000 := rfl
  have hpZero_val : (pZero : ℝ) = 0 := rfl
  have hpSing_val : (pSing : ℝ) = 3 / 16 := rfl
  have h1 : ((1 : ℕ) : ℝ) = 1 := by norm_num
  have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  have h3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
  have hp_lt : pHalf < pPerturb := by
    change (pHalf : ℝ) < (pPerturb : ℝ)
    rw [hpHalf_val, hpPert_val]; norm_num
  have hpHalf_lt1 : (pHalf : ℝ) < 1 := by rw [hpHalf_val]; norm_num
  have hpPert_lt1 : (pPerturb : ℝ) < 1 := by rw [hpPert_val]; norm_num
  have hpZero_lt1 : (pZero : ℝ) < 1 := by rw [hpZero_val]; norm_num
  have hpSing_lt1 : (pSing : ℝ) < 1 := by rw [hpSing_val]; norm_num
  have hres_half := rejuvEnds_and_set_of_nat_pow (n := 100) (m := 15) (k1 := 33) (k2 := 78)
    (r := 2) (p := pHalf) (c := 3 / 10) (by decide) (by decide) (by decide) hpHalf_lt1
    (by rw [hpHalf_val]; norm_num) (by norm_num) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hres_pert := rejuvEnds_and_set_of_nat_pow (n := 100) (m := 15) (k1 := 33) (k2 := 78)
    (r := 2) (p := pPerturb) (c := 1500 / 4999) (by decide) (by decide) (by decide) hpPert_lt1
    (by rw [hpPert_val]; norm_num) (by norm_num) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hres_m1 := rejuvEnds_and_set_of_nat_pow (n := 10) (m := 1) (k1 := 1) (k2 := 8)
    (r := 1) (p := pZero) (c := 1 / 10) (by decide) (by decide) (by decide) hpZero_lt1
    (by rw [hpZero_val]; norm_num) (by norm_num) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hres_m2 := rejuvEnds_and_set_of_nat_pow (n := 10) (m := 2) (k1 := 2) (k2 := 7)
    (r := 1) (p := pZero) (c := 1 / 5) (by decide) (by decide) (by decide) hpZero_lt1
    (by rw [hpZero_val]; norm_num) (by norm_num) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hres_sing := rejuvEnds_and_set_of_nat_pow (n := 10) (m := 2) (k1 := 4) (k2 := 5)
    (r := 1) (p := pSing) (c := 16 / 65) (by decide) (by decide) (by decide) hpSing_lt1
    (by rw [hpSing_val]; norm_num) (by norm_num) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hres_α2 := rejuvEnds_and_set_of_nat_pow (n := 10) (m := 1) (k1 := 1) (k2 := 9)
    (r := 2) (p := pZero) (c := 1 / 10) (by decide) (by decide) (by decide) hpZero_lt1
    (by rw [hpZero_val]; norm_num) (by norm_num) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hres_α3 := rejuvEnds_and_set_of_nat_pow (n := 10) (m := 1) (k1 := 1) (k2 := 9)
    (r := 3) (p := pZero) (c := 1 / 10) (by decide) (by decide) (by decide) hpZero_lt1
    (by rw [hpZero_val]; norm_num) (by norm_num) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [h2] at hres_half hres_pert hres_α2
  rw [h1] at hres_m1 hres_m2 hres_sing
  rw [h3] at hres_α3
  exact ⟨⟨hp_lt, hpPert_lt1, hres_half.2.2.2.2, hres_pert.2.2.2.2,
      hres_half.1, hres_pert.1, hres_half.2.1, hres_pert.2.1,
      hres_half.2.2.1, hres_pert.2.2.1, hres_half.2.2.2.1, hres_pert.2.2.2.1⟩,
    ⟨hres_m1.2.2.2.2, hres_m2.2.2.2.2,
      hres_m1.1, hres_m2.1, hres_m1.2.2.1, hres_m2.2.2.1,
      hres_sing.2.2.2.2, hres_sing.1, hres_sing.2.1, hres_sing.2.2.1, hres_sing.2.2.2.1⟩,
    ⟨hres_α2.2.2.2.2, hres_α3.2.2.2.2,
      hres_α2.1, hres_α3.1, hres_α2.2.1, hres_α3.2.1,
      hres_α2.2.2.1, hres_α3.2.2.1, hres_α2.2.2.2.1, hres_α3.2.2.2.1⟩⟩

end Papers.arxiv_2402_07111

end
