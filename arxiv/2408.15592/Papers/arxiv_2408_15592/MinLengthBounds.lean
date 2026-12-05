module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Xu, Haibin Kan, Guangyue Han,
   "$r$-Minimal Codes with Respect to Rank Metric", arXiv:2408.15592 (v1),
   https://arxiv.org/abs/2408.15592, DOI:
   https://doi.org/10.1109/tit.2025.3585604. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2408_15592.MinLengthEvasive
public import Papers.arxiv_2408_15592.RankMinimalChars

/-!
# Lower Bounds on Minimal Lengths of $r$-Minimal Rank-Metric Codes

This module formalizes Section 5.2 (lines 1097–1158) of Yang Xu, Haibin Kan, and Guangyue Han,
*"$r$-Minimal Codes with Respect to Rank Metric"* (`arXiv:2408.15592` v1), establishing general
lower bounds on the minimal length $\varpi_{\mathbb{E}/\mathbb{F}}(k, r)$ of $[n, k]$
$r$-minimal rank-metric codes under standard Lean axioms.

## Main declarations

* `mul_sub_add_add_one_le_minCuttingBlockingDim_of_seq`: general sequence-based lower bound on
  `minCuttingBlockingDim F E eps r` (Theorem 5.2).
* `add_le_minCuttingBlockingDim_one_of_sqrt_le` and
  `add_le_minCuttingBlockingDim_one_of_floor_sqrt_le`: square-root threshold lower bound for
  $r = 1$ in both `Nat.sqrt` and `⌊Real.sqrt _⌋₊` forms (Corollary 5.3(1)).
* `add_add_one_le_minCuttingBlockingDim_one_of_ceil_sqrt_sq`: quadratic threshold lower bound
  for $r = 1$ improving $m + k$ to $m + k + 1$ (Corollary 5.3(2)).
* `mul_sub_add_add_one_le_minCuttingBlockingDim`: lower bound `(m - 1) * r + k + 1` for
  $r \ge 2$ and $k \ge r + 2$ (Corollary 5.3(3)).
* `mul_sub_add_add_two_le_minCuttingBlockingDim`: lower bound `(m - 1) * r + k + 2` for
  $r \ge 3$ and $k \ge r + 3$ (Corollary 5.3(4)).
* `two_mul_add_le_minCuttingBlockingDim_two`: lower bound `2 * m + k` for $r = 2$ when
  $k \ge 6$ or $(k = 5, m \le 7)$ (Corollary 5.3(5)).
* `two_mul_le_minCuttingBlockingDim_one_of_finrank_eq_three` and
  `two_mul_add_three_le_minCuttingBlockingDim_two_of_finrank_eq_four`: improved lower bounds for
  small extension degrees $m = 3, r = 1$ and $m = 4, r = 2$ (Theorem 5.3(1)–(2)).

## Source correspondence

* `main.tex`:
  * Section 5.2 (lines 1097–1158): Theorem 5.2, equations (5.9)–(5.10), Corollary 5.3(1)–(5),
    and Theorem 5.3(1)–(2).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_15592

/-! ### Square-root floor and ceiling helpers -/

section SqrtHelpers

private lemma nat_sqrt_eq_floor_sqrt (m : ℕ) :
    Nat.sqrt m = ⌊Real.sqrt (m : ℝ)⌋₊ := by
  symm
  rw [Nat.floor_eq_iff (Real.sqrt_nonneg _)]
  constructor
  · refine Real.le_sqrt_of_sq_le ?_
    have hle : (Nat.sqrt m) ^ 2 ≤ m := Nat.sqrt_le' m
    exact_mod_cast hle
  · rw [Real.sqrt_lt' (by positivity)]
    have hlt : m < (Nat.sqrt m + 1) ^ 2 := Nat.lt_succ_sqrt' m
    exact_mod_cast hlt

private lemma ceil_sqrt_add_one_eq_nat_sqrt_add_one (m : ℕ) :
    ⌈Real.sqrt ((m : ℝ) + 1)⌉₊ = Nat.sqrt m + 1 := by
  rw [Nat.ceil_eq_iff (Nat.succ_ne_zero _), Nat.succ_sub_one]
  constructor
  · refine Real.lt_sqrt_of_sq_lt ?_
    have hlt : (Nat.sqrt m) ^ 2 < m + 1 := Nat.lt_succ_of_le (Nat.sqrt_le' m)
    exact_mod_cast hlt
  · rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hle : m + 1 ≤ (Nat.sqrt m + 1) ^ 2 := Nat.lt_succ_sqrt' m
    exact_mod_cast hle

end SqrtHelpers

/-! ### General sequence lower bound on `minCuttingBlockingDim` -/

section GeneralLowerBound

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]

/-- Sequence-based lower bound on `minCuttingBlockingDim`: for a field extension `E / F` of
degree `2 ≤ Module.finrank F E`, positive `r`, and nonnegative sequence `a : ℕ → ℕ` satisfying
the inductive quadratic condition over `ℤ` together with threshold hypotheses at `(w, k)`, every
`eps ≥ k` satisfies `(Module.finrank F E - 1) * r + eps + w + 1 ≤ minCuttingBlockingDim F E eps r`.
-/
theorem mul_sub_add_add_one_le_minCuttingBlockingDim_of_seq
    (hm : 2 ≤ Module.finrank F E) {r w k eps : ℕ} (hr : 1 ≤ r) {a : ℕ → ℕ}
    (ha : ∀ s : ℕ,
      ((Module.finrank F E : ℤ) - 1) * (∑ i ∈ Finset.Icc 1 s, (a i : ℤ)) +
        Module.finrank F E - s ≤
      (a (s + 1) : ℤ) ^ 2 +
        ((Module.finrank F E : ℤ) * ((r : ℤ) - 1) + 2 +
          (∑ i ∈ Finset.Icc 1 s, (a i : ℤ)) + s) * a (s + 1))
    (hk : r + 1 + ∑ i ∈ Finset.Icc 1 w, a i ≤ k)
    (hwk : w ≤ (Module.finrank F E - 1) * (k - r))
    (hineq : ((∑ i ∈ Finset.Icc 1 w, (a i : ℤ)) + r) *
        (((Module.finrank F E : ℤ) - 1) * r + w) + 1 ≤
      (k : ℤ) ^ 2 -
        (2 * (r : ℤ) - (Module.finrank F E : ℤ) * ((r : ℤ) - 1) +
          (∑ i ∈ Finset.Icc 1 w, (a i : ℤ)) - w) * k)
    (hke : k ≤ eps) :
    (Module.finrank F E - 1) * r + eps + w + 1 ≤ minCuttingBlockingDim F E eps r := by
  set m : ℕ := Module.finrank F E
  have hmr1 : 1 ≤ (m - 1) * r := Nat.mul_pos (by omega) hr
  set u : ℕ := (m - 1) * r - 1
  have hm1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
  have huZ : (u : ℤ) = ((m : ℤ) - 1) * r - 1 := by
    dsimp only [u]
    rw [Nat.cast_sub hmr1, Nat.cast_mul, hm1, Nat.cast_one]
  have hbound : HasEvasiveDimBound F E k (r + 1) w u := by
    refine hasEvasiveDimBound_of_seq (g := a) ?_ hk ?_
    · intro s
      have has := ha s
      rw [huZ]
      have h1 : ((m : ℤ) - 1) * ((r + 1 : ℕ) : ℤ) +
          ((m : ℤ) - 1) * (∑ i ∈ Finset.Icc 1 s, (a i : ℤ)) -
          (((m : ℤ) - 1) * r - 1) - s =
          ((m : ℤ) - 1) * (∑ i ∈ Finset.Icc 1 s, (a i : ℤ)) + m - s := by
        push_cast; ring
      have h2 : (((r + 1 : ℕ) : ℤ) + (((m : ℤ) - 1) * r - 1) + 2 - m +
          (∑ i ∈ Finset.Icc 1 s, (a i : ℤ)) + s) =
          (m : ℤ) * ((r : ℤ) - 1) + 2 + (∑ i ∈ Finset.Icc 1 s, (a i : ℤ)) + s := by
        push_cast; ring
      rw [h1, h2]
      exact has
    · rw [huZ]
      have h1 : (((r + 1 : ℕ) : ℤ) + (∑ i ∈ Finset.Icc 1 w, (a i : ℤ)) - 1) *
          ((((m : ℤ) - 1) * r - 1) + w) + (r + 1 : ℕ) + ∑ i ∈ Finset.Icc 1 w, (a i : ℤ) =
          ((∑ i ∈ Finset.Icc 1 w, (a i : ℤ)) + r) * (((m : ℤ) - 1) * r + w) + 1 := by
        push_cast; ring
      have h2 : (m : ℤ) + (r + 1 : ℕ) - (((m : ℤ) - 1) * r - 1) +
          (∑ i ∈ Finset.Icc 1 w, (a i : ℤ)) - w - 2 =
          2 * (r : ℤ) - (m : ℤ) * ((r : ℤ) - 1) +
            (∑ i ∈ Finset.Icc 1 w, (a i : ℤ)) - w := by
        push_cast; ring
      rw [h1, h2]
      exact hineq
  have hrk : r + 1 ≤ k := hk.trans' (Nat.le_add_right _ _)
  have hre : r < eps := by omega
  have hwe : w ≤ (m - 1) * (eps - r) :=
    hwk.trans (Nat.mul_le_mul_left (m - 1) (Nat.sub_le_sub_right hke r))
  have hbm : (m - 1) * r + eps + w ≤ eps * m := by
    have hmul : (m - 1) * r + (m - 1) * (eps - r) = (m - 1) * eps := by
      rw [← mul_add, Nat.add_sub_of_le hre.le]
    have hm_eq : (m - 1) * eps + eps = eps * m := by
      have : m - 1 + 1 = m := by omega
      calc (m - 1) * eps + eps = (m - 1 + 1) * eps := by ring
        _ = m * eps := by rw [this]
        _ = eps * m := mul_comm m eps
    omega
  rw [le_minCuttingBlockingDim_iff]
  intro U hU
  refine finrank_ge_add_one_of_isEvasive_upper_bound (Module.finrank_fin_fun E) hre hbm ?_ hU
  intro J hJ
  have hJ' : IsEvasive E J (eps - (r + 1)) ((eps - (r + 1) + w : ℕ) : ℤ) := by
    have heq1 : eps - r - 1 = eps - (r + 1) := by omega
    have heq2 : (((m - 1) * r + eps + w : ℕ) : ℤ) - (m * r : ℤ) - 1 =
        ((eps - (r + 1) + w : ℕ) : ℤ) := by
      have hmr_eq : (m - 1) * r + r = m * r := by
        have : m - 1 + 1 = m := by omega
        calc (m - 1) * r + r = (m - 1 + 1) * r := by ring
          _ = m * r := by rw [this]
      omega
    rwa [heq1, heq2] at hJ
  have hfin := hbound.finrank_le hke (Module.finrank_fin_fun E) hJ'
  change Module.finrank F J ≤ eps + w + ((m - 1) * r - 1) at hfin
  omega

end GeneralLowerBound

/-! ### Explicit lower bounds from the sequence criterion -/

section ExplicitLowerBounds

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]

/-- For `2 ≤ Module.finrank F E` and `Nat.sqrt (Module.finrank F E) + 2 ≤ k`,
`Module.finrank F E + k ≤ minCuttingBlockingDim F E k 1`. -/
theorem add_le_minCuttingBlockingDim_one_of_sqrt_le
    (hm : 2 ≤ Module.finrank F E) {k : ℕ} (hk : Nat.sqrt (Module.finrank F E) + 2 ≤ k) :
    Module.finrank F E + k ≤ minCuttingBlockingDim F E k 1 := by
  set m : ℕ := Module.finrank F E
  let a : ℕ → ℕ := fun _ ↦ m
  have ha : ∀ s : ℕ,
      ((m : ℤ) - 1) * (∑ i ∈ Finset.Icc 1 s, (a i : ℤ)) + m - s ≤
      (a (s + 1) : ℤ) ^ 2 +
        ((m : ℤ) * ((1 : ℕ) - 1 : ℤ) + 2 + (∑ i ∈ Finset.Icc 1 s, (a i : ℤ)) + s) *
          a (s + 1) := by
    intro s
    have hsum : ∑ i ∈ Finset.Icc 1 s, (a i : ℤ) = (s : ℤ) * m := by
      simp [a, Nat.card_Icc]
    rw [hsum]
    dsimp only [a]
    nlinarith
  have hIcc0 : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty (by decide)
  have hineq : ((∑ i ∈ Finset.Icc 1 0, (a i : ℤ)) + (1 : ℕ)) *
      (((m : ℤ) - 1) * (1 : ℕ) + (0 : ℕ)) + 1 ≤
      ((Nat.sqrt m + 2 : ℕ) : ℤ) ^ 2 -
        (2 * (1 : ℕ) - (m : ℤ) * ((1 : ℕ) - 1 : ℤ) +
          (∑ i ∈ Finset.Icc 1 0, (a i : ℤ)) - (0 : ℕ)) * (Nat.sqrt m + 2 : ℕ) := by
    rw [hIcc0, Finset.sum_empty]
    push_cast
    have hlt : m < (Nat.sqrt m + 1) ^ 2 := Nat.lt_succ_sqrt' m
    have hltZ : (m : ℤ) + 1 ≤ ((Nat.sqrt m : ℤ) + 1) ^ 2 := by exact_mod_cast hlt
    linarith
  have hres := mul_sub_add_add_one_le_minCuttingBlockingDim_of_seq hm (r := 1) (w := 0)
    (k := Nat.sqrt m + 2) le_rfl ha (by simp) (Nat.zero_le _) hineq hk
  omega

/-- Real floor square-root form of `add_le_minCuttingBlockingDim_one_of_sqrt_le`:
for `2 ≤ Module.finrank F E` and `⌊Real.sqrt (Module.finrank F E : ℝ)⌋₊ + 2 ≤ k`,
`Module.finrank F E + k ≤ minCuttingBlockingDim F E k 1`. -/
theorem add_le_minCuttingBlockingDim_one_of_floor_sqrt_le
    (hm : 2 ≤ Module.finrank F E) {k : ℕ}
    (hk : ⌊Real.sqrt (Module.finrank F E : ℝ)⌋₊ + 2 ≤ k) :
    Module.finrank F E + k ≤ minCuttingBlockingDim F E k 1 := by
  rw [← nat_sqrt_eq_floor_sqrt] at hk
  exact add_le_minCuttingBlockingDim_one_of_sqrt_le hm hk

/-- For `2 ≤ Module.finrank F E` and
`(⌈Real.sqrt ((Module.finrank F E : ℝ) + 1)⌉₊ : ℤ) * Module.finrank F E + 1 ≤
  (k : ℤ) ^ 2 - (⌈Real.sqrt ((Module.finrank F E : ℝ) + 1)⌉₊ : ℤ) * k`,
`Module.finrank F E + k + 1 ≤ minCuttingBlockingDim F E k 1`. -/
theorem add_add_one_le_minCuttingBlockingDim_one_of_ceil_sqrt_sq
    (hm : 2 ≤ Module.finrank F E) {k : ℕ}
    (hk : (⌈Real.sqrt ((Module.finrank F E : ℝ) + 1)⌉₊ : ℤ) * Module.finrank F E + 1 ≤
      (k : ℤ) ^ 2 - (⌈Real.sqrt ((Module.finrank F E : ℝ) + 1)⌉₊ : ℤ) * k) :
    Module.finrank F E + k + 1 ≤ minCuttingBlockingDim F E k 1 := by
  set m : ℕ := Module.finrank F E
  rw [ceil_sqrt_add_one_eq_nat_sqrt_add_one] at hk
  let a : ℕ → ℕ := fun i ↦ if i ≤ 1 then Nat.sqrt m else m
  have hIcc0 : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty (by decide)
  have ha : ∀ s : ℕ,
      ((m : ℤ) - 1) * (∑ i ∈ Finset.Icc 1 s, (a i : ℤ)) + m - s ≤
      (a (s + 1) : ℤ) ^ 2 +
        ((m : ℤ) * ((1 : ℕ) - 1 : ℤ) + 2 + (∑ i ∈ Finset.Icc 1 s, (a i : ℤ)) + s) *
          a (s + 1) := by
    intro s
    cases s with
    | zero =>
      have ha1 : a 1 = Nat.sqrt m := by simp [a]
      rw [hIcc0, Finset.sum_empty, zero_add, ha1]
      push_cast
      have hlt : m < (Nat.sqrt m + 1) ^ 2 := Nat.lt_succ_sqrt' m
      have hltZ : (m : ℤ) + 1 ≤ ((Nat.sqrt m : ℤ) + 1) ^ 2 := by exact_mod_cast hlt
      linarith
    | succ t =>
      have ha_succ : a (t + 2) = m := by simp [a]
      have hS_nonneg : 0 ≤ ∑ i ∈ Finset.Icc 1 (t + 1), (a i : ℤ) :=
        Finset.sum_nonneg fun _ _ ↦ Int.natCast_nonneg _
      rw [show t + 1 + 1 = t + 2 from rfl, ha_succ]
      nlinarith
  have hsum1 : ∑ i ∈ Finset.Icc 1 1, a i = Nat.sqrt m := by simp [a]
  have hsum1Z : ∑ i ∈ Finset.Icc 1 1, (a i : ℤ) = Nat.sqrt m := by simp [a]
  have hk_gt : (Nat.sqrt m : ℤ) + 1 < k := by
    by_contra hle
    have hle' : (k : ℤ) ≤ (Nat.sqrt m : ℤ) + 1 := by omega
    have hpos : (0 : ℤ) < ((Nat.sqrt m + 1 : ℕ) : ℤ) * m + 1 := by positivity
    have hnonpos : (k : ℤ) ^ 2 - ((Nat.sqrt m + 1 : ℕ) : ℤ) * k ≤ 0 := by
      push_cast at hk ⊢
      nlinarith
    linarith
  have hk_bound : 1 + 1 + ∑ i ∈ Finset.Icc 1 1, a i ≤ k := by
    rw [hsum1]
    omega
  have hwk : 1 ≤ (m - 1) * (k - 1) := Nat.mul_pos (by omega) (by omega)
  have hineq : ((∑ i ∈ Finset.Icc 1 1, (a i : ℤ)) + (1 : ℕ)) *
      (((m : ℤ) - 1) * (1 : ℕ) + (1 : ℕ)) + 1 ≤
      (k : ℤ) ^ 2 -
        (2 * (1 : ℕ) - (m : ℤ) * ((1 : ℕ) - 1 : ℤ) +
          (∑ i ∈ Finset.Icc 1 1, (a i : ℤ)) - (1 : ℕ)) * k := by
    rw [hsum1Z]
    push_cast at hk ⊢
    linarith
  have hres := mul_sub_add_add_one_le_minCuttingBlockingDim_of_seq hm (r := 1) (w := 1)
    (k := k) le_rfl ha hk_bound hwk hineq le_rfl
  omega

/-- For `2 ≤ Module.finrank F E`, `2 ≤ r`, and `r + 2 ≤ k`,
`(Module.finrank F E - 1) * r + k + 1 ≤ minCuttingBlockingDim F E k r`. -/
theorem mul_sub_add_add_one_le_minCuttingBlockingDim
    (hm : 2 ≤ Module.finrank F E) {k r : ℕ} (hr : 2 ≤ r) (hk : r + 2 ≤ k) :
    (Module.finrank F E - 1) * r + k + 1 ≤ minCuttingBlockingDim F E k r := by
  set m : ℕ := Module.finrank F E
  let a : ℕ → ℕ := fun _ ↦ m
  have ha : ∀ s : ℕ,
      ((m : ℤ) - 1) * (∑ i ∈ Finset.Icc 1 s, (a i : ℤ)) + m - s ≤
      (a (s + 1) : ℤ) ^ 2 +
        ((m : ℤ) * ((r : ℤ) - 1) + 2 + (∑ i ∈ Finset.Icc 1 s, (a i : ℤ)) + s) *
          a (s + 1) := by
    intro s
    have hsum : ∑ i ∈ Finset.Icc 1 s, (a i : ℤ) = (s : ℤ) * m := by
      simp [a, Nat.card_Icc]
    rw [hsum]
    dsimp only [a]
    have hrZ : (2 : ℤ) ≤ r := by exact_mod_cast hr
    have hmZ : (2 : ℤ) ≤ m := by exact_mod_cast hm
    nlinarith
  have hIcc0 : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty (by decide)
  have hineq : ((∑ i ∈ Finset.Icc 1 0, (a i : ℤ)) + r) *
      (((m : ℤ) - 1) * r + (0 : ℕ)) + 1 ≤
      ((r + 2 : ℕ) : ℤ) ^ 2 -
        (2 * (r : ℤ) - (m : ℤ) * ((r : ℤ) - 1) +
          (∑ i ∈ Finset.Icc 1 0, (a i : ℤ)) - (0 : ℕ)) * (r + 2 : ℕ) := by
    rw [hIcc0, Finset.sum_empty]
    push_cast
    have hrZ : (2 : ℤ) ≤ r := by exact_mod_cast hr
    have hmZ : (2 : ℤ) ≤ m := by exact_mod_cast hm
    nlinarith
  have hres := mul_sub_add_add_one_le_minCuttingBlockingDim_of_seq hm (r := r) (w := 0)
    (k := r + 2) (by omega) ha (by simp) (Nat.zero_le _) hineq hk
  simpa using hres

/-- For `2 ≤ Module.finrank F E`, `3 ≤ r`, and `r + 3 ≤ k`,
`(Module.finrank F E - 1) * r + k + 2 ≤ minCuttingBlockingDim F E k r`. -/
theorem mul_sub_add_add_two_le_minCuttingBlockingDim
    (hm : 2 ≤ Module.finrank F E) {k r : ℕ} (hr : 3 ≤ r) (hk : r + 3 ≤ k) :
    (Module.finrank F E - 1) * r + k + 2 ≤ minCuttingBlockingDim F E k r := by
  set m : ℕ := Module.finrank F E
  let a : ℕ → ℕ := fun i ↦ if i ≤ 1 then 1 else m
  have hIcc0 : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty (by decide)
  have ha : ∀ s : ℕ,
      ((m : ℤ) - 1) * (∑ i ∈ Finset.Icc 1 s, (a i : ℤ)) + m - s ≤
      (a (s + 1) : ℤ) ^ 2 +
        ((m : ℤ) * ((r : ℤ) - 1) + 2 + (∑ i ∈ Finset.Icc 1 s, (a i : ℤ)) + s) *
          a (s + 1) := by
    intro s
    have hrZ : (3 : ℤ) ≤ r := by exact_mod_cast hr
    have hmZ : (2 : ℤ) ≤ m := by exact_mod_cast hm
    cases s with
    | zero =>
      have ha1 : a 1 = 1 := by simp [a]
      rw [hIcc0, Finset.sum_empty, zero_add, ha1]
      push_cast
      nlinarith
    | succ t =>
      have ha_succ : a (t + 2) = m := by simp [a]
      have hS_nonneg : 0 ≤ ∑ i ∈ Finset.Icc 1 (t + 1), (a i : ℤ) :=
        Finset.sum_nonneg fun _ _ ↦ Int.natCast_nonneg _
      rw [show t + 1 + 1 = t + 2 from rfl, ha_succ]
      nlinarith
  have hsum1 : ∑ i ∈ Finset.Icc 1 1, a i = 1 := by simp [a]
  have hsum1Z : ∑ i ∈ Finset.Icc 1 1, (a i : ℤ) = 1 := by simp [a]
  have hwk : 1 ≤ (m - 1) * (r + 3 - r) := Nat.mul_pos (by omega) (by omega)
  have hineq : ((∑ i ∈ Finset.Icc 1 1, (a i : ℤ)) + r) *
      (((m : ℤ) - 1) * r + (1 : ℕ)) + 1 ≤
      ((r + 3 : ℕ) : ℤ) ^ 2 -
        (2 * (r : ℤ) - (m : ℤ) * ((r : ℤ) - 1) +
          (∑ i ∈ Finset.Icc 1 1, (a i : ℤ)) - (1 : ℕ)) * (r + 3 : ℕ) := by
    rw [hsum1Z]
    have hrZ : (3 : ℤ) ≤ r := by exact_mod_cast hr
    have hmZ : (2 : ℤ) ≤ m := by exact_mod_cast hm
    push_cast
    nlinarith
  have hres := mul_sub_add_add_one_le_minCuttingBlockingDim_of_seq hm (r := r) (w := 1)
    (k := r + 3) (by omega) ha (by rw [hsum1]; omega) hwk hineq hk
  omega

/-- For `2 ≤ Module.finrank F E` and either `6 ≤ k` or `k = 5 ∧ Module.finrank F E ≤ 7`,
`2 * Module.finrank F E + k ≤ minCuttingBlockingDim F E k 2`. -/
theorem two_mul_add_le_minCuttingBlockingDim_two
    (hm : 2 ≤ Module.finrank F E) {k : ℕ}
    (hk : 6 ≤ k ∨ (k = 5 ∧ Module.finrank F E ≤ 7)) :
    2 * Module.finrank F E + k ≤ minCuttingBlockingDim F E k 2 := by
  set m : ℕ := Module.finrank F E
  let a : ℕ → ℕ := fun i ↦ if i ≤ 1 then 1 else m
  have hIcc0 : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty (by decide)
  have ha : ∀ s : ℕ,
      ((m : ℤ) - 1) * (∑ i ∈ Finset.Icc 1 s, (a i : ℤ)) + m - s ≤
      (a (s + 1) : ℤ) ^ 2 +
        ((m : ℤ) * ((2 : ℕ) - 1 : ℤ) + 2 + (∑ i ∈ Finset.Icc 1 s, (a i : ℤ)) + s) *
          a (s + 1) := by
    intro s
    have hmZ : (2 : ℤ) ≤ m := by exact_mod_cast hm
    cases s with
    | zero =>
      have ha1 : a 1 = 1 := by simp [a]
      rw [hIcc0, Finset.sum_empty, zero_add, ha1]
      push_cast
      norm_num
      linarith
    | succ t =>
      have ha_succ : a (t + 2) = m := by simp [a]
      have hS_nonneg : 0 ≤ ∑ i ∈ Finset.Icc 1 (t + 1), (a i : ℤ) :=
        Finset.sum_nonneg fun _ _ ↦ Int.natCast_nonneg _
      rw [show t + 1 + 1 = t + 2 from rfl, ha_succ]
      nlinarith
  have hsum1 : ∑ i ∈ Finset.Icc 1 1, a i = 1 := by simp [a]
  have hsum1Z : ∑ i ∈ Finset.Icc 1 1, (a i : ℤ) = 1 := by simp [a]
  rcases hk with hk6 | ⟨rfl, hm7⟩
  · have hwk : 1 ≤ (m - 1) * (6 - 2) := Nat.mul_pos (by omega) (by omega)
    have hineq : ((∑ i ∈ Finset.Icc 1 1, (a i : ℤ)) + (2 : ℕ)) *
        (((m : ℤ) - 1) * (2 : ℕ) + (1 : ℕ)) + 1 ≤
        (6 : ℤ) ^ 2 -
          (2 * (2 : ℕ) - (m : ℤ) * ((2 : ℕ) - 1 : ℤ) +
            (∑ i ∈ Finset.Icc 1 1, (a i : ℤ)) - (1 : ℕ)) * 6 := by
      rw [hsum1Z]
      norm_num
      linarith
    have hres := mul_sub_add_add_one_le_minCuttingBlockingDim_of_seq hm (r := 2) (w := 1)
      (k := 6) (by omega) ha (by rw [hsum1]; omega) hwk hineq hk6
    omega
  · have hwk : 1 ≤ (m - 1) * (5 - 2) := Nat.mul_pos (by omega) (by omega)
    have hineq : ((∑ i ∈ Finset.Icc 1 1, (a i : ℤ)) + (2 : ℕ)) *
        (((m : ℤ) - 1) * (2 : ℕ) + (1 : ℕ)) + 1 ≤
        (5 : ℤ) ^ 2 -
          (2 * (2 : ℕ) - (m : ℤ) * ((2 : ℕ) - 1 : ℤ) +
            (∑ i ∈ Finset.Icc 1 1, (a i : ℤ)) - (1 : ℕ)) * 5 := by
      rw [hsum1Z]
      have hm7Z : (m : ℤ) ≤ 7 := by exact_mod_cast hm7
      norm_num
      linarith
    have hres := mul_sub_add_add_one_le_minCuttingBlockingDim_of_seq hm (r := 2) (w := 1)
      (k := 5) (by omega) ha (by rw [hsum1]; omega) hwk hineq le_rfl
    omega

end ExplicitLowerBounds

/-! ### Improved lower bounds for extension degrees three and four -/

section SmallDegreeBounds

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]

/-- When `Module.finrank F E = 3` and `2 ≤ k`, `2 * k ≤ minCuttingBlockingDim F E k 1`. -/
theorem two_mul_le_minCuttingBlockingDim_one_of_finrank_eq_three
    (hm : Module.finrank F E = 3) {k : ℕ} (hk : 2 ≤ k) :
    2 * k ≤ minCuttingBlockingDim F E k 1 := by
  rcases eq_or_lt_of_le hk with rfl | hk3
  · have h : minCuttingBlockingDim F E 2 1 = (2 - 1) * Module.finrank F E + 1 :=
      minCuttingBlockingDim_sub_one (F := F) (E := E) (k := 2) (by omega)
    rw [hm] at h
    omega
  · rw [le_minCuttingBlockingDim_iff]
    intro A hA
    have hle : 2 * k - 1 ≤ k * Module.finrank F E := by rw [hm]; omega
    refine le_trans (by omega : 2 * k ≤ (2 * k - 1) + 1) ?_
    refine finrank_ge_add_one_of_isEvasive_upper_bound (Module.finrank_fin_fun E)
      (by omega : 1 < k) hle ?_ hA
    intro J hJ
    have hJ' : IsEvasive E J (k - 2) ((2 * k - 2 - 3 : ℕ) : ℤ) := by
      rw [hm] at hJ
      push_cast at hJ ⊢
      have h1 : k - 1 - 1 = k - 2 := by omega
      have h2 : (((2 * k - 1 : ℕ) : ℤ) - 3 - 1) = (2 * (k : ℤ) - 2 - 3) := by omega
      rw [h1, h2] at hJ
      convert hJ using 2
      omega
    have hdim := isEvasive_finrank_le_of_finrank_eq_three_div (lam := 2) (s := 3) (k := k)
      (by omega) hk3 (Module.finrank_fin_fun E) hm hJ'
    omega

/-- When `Module.finrank F E = 4` and `3 ≤ k`, `2 * k + 3 ≤ minCuttingBlockingDim F E k 2`. -/
theorem two_mul_add_three_le_minCuttingBlockingDim_two_of_finrank_eq_four
    (hm : Module.finrank F E = 4) {k : ℕ} (hk : 3 ≤ k) :
    2 * k + 3 ≤ minCuttingBlockingDim F E k 2 := by
  rcases eq_or_lt_of_le hk with rfl | hk4
  · have h : minCuttingBlockingDim F E 3 2 = (3 - 1) * Module.finrank F E + 1 :=
      minCuttingBlockingDim_sub_one (F := F) (E := E) (k := 3) (by omega)
    rw [hm] at h
    omega
  · rw [le_minCuttingBlockingDim_iff]
    intro A hA
    have hle : 2 * k + 2 ≤ k * Module.finrank F E := by rw [hm]; omega
    refine finrank_ge_add_one_of_isEvasive_upper_bound (Module.finrank_fin_fun E)
      (by omega : 2 < k) hle ?_ hA
    intro J hJ
    have hJ' : IsEvasive E J (k - 3) ((2 * k - 3 - 4 : ℕ) : ℤ) := by
      rw [hm] at hJ
      push_cast at hJ ⊢
      have h1 : k - 2 - 1 = k - 3 := by omega
      have h2 : (2 * (k : ℤ) + 2 - 8 - 1) = (2 * (k : ℤ) - 3 - 4) := by omega
      rw [h1, h2] at hJ
      convert hJ using 2
      omega
    have hdim := isEvasive_finrank_le_of_finrank_eq_four (lam := 3) (s := 4) (k := k)
      (by omega) hk4 (Module.finrank_fin_fun E) hm hJ'
    omega

end SmallDegreeBounds

end Papers.arxiv_2408_15592
