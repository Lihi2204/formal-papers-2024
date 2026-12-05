module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. R. Mishra, Yogesh Kumar, Susanta
   Samanta, Atul Gaur, "A New Algorithm for Computing Branch Number of Non-Singular Matrices
   over Finite Fields", arXiv:2405.07007, https://arxiv.org/abs/2405.07007, DOI:
   https://doi.org/10.1007/978-3-031-71073-5_9. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2405_07007.BranchNumber

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Computational Complexity Analysis

Formalization of Section 4 (`sec:computational_complexity`) of Mishra–Kumar–Samanta–Gaur
(`arXiv:2405.07007`), including Proposition 1, Lemma 2, Theorem 3, Theorem 4, and the
special-matrix complexity theorem (Subsection 4.1).

## Main definitions

- `Papers.arxiv_2405_07007.naiveMultCount`: `n^2 * (q^n - 1)`, field multiplications of the
  exhaustive approach (`prp_complexity_naive`).
- `Papers.arxiv_2405_07007.algMultCount`: `2n * ∑_{k=1}^{⌊(n+1)/2⌋} C(n, k) (k - 1) (q - 1)^{k-1}`
  (Equation `complexity_eqn`).
- `Papers.arxiv_2405_07007.specialAlgMultCount`:
  `n * ∑_{k=1}^{⌊(n+1)/2⌋} C(n, k) (k - 1) (q - 1)^{k-1}` for involutory and characteristic-2
  Hadamard matrices (Subsection 4.1).
- `Papers.arxiv_2405_07007.algComplexityBound`, `specialAlgComplexityBound`, `complexityGap`:
  upper-bound functions and exponent gap `f(n, q)` from Theorems 3, 4, and 5.

## Main results

- `naiveMultCount_le`, `naiveMultCount_isBigO`, `naiveMultCount_isBigO_prod`: Proposition 1
  (`prp_complexity_naive`).
- `combinatorial_sum_le` and `combinatorial_sum_counterexample_q2`: Lemma 2 (`Lemma_combinatorial`)
  for `n ≥ 1, q > 2` and sharpness at `n = 9, q = 2`.
- `centralBinom_lt_four_pow_div_sqrt`: Equation `complexity_thm_eqn_2` (`C(2r, r) < 2^{2r} / √r`).
- `algMultCount_lt_algComplexityBound`, `algMultCount_isBigO`, `algMultCount_isBigO_prod`:
  Theorem 3 (`complexity_thm`) under the sharp hypothesis `q > 2` (carried from Lemma 2), together
  with concrete and asymptotic disproofs at `q = 2` (`algComplexityBound_lt_algMultCount_29_2`,
  `not_algMultCount_isBigO_q2`) and the sharp binary bound (`algMultCount_q2_le`).
- `complexityGap_eq`, `complexityGap_strictMono_n`, `complexityGap_strictMono_q`,
  `hasDerivAt_complexityGap_q`, `complexityGap_four_four_eq`, `complexityGap_pos`,
  `algMultCount_lt_naiveMultCount_of_four_le`, `algComplexityBound_isLittleO_naive`:
  Theorem 4 (`thm:4.3`).
- `specialAlgMultCount_lt_bound`, `specialAlgMultCount_isBigO`,
  `specialAlgComplexityBound_lt_specialAlgMultCount_29_2`, `not_specialAlgMultCount_isBigO_q2`:
  Subsection 4.1 Theorem (`main.tex:637-640`) under `q > 2` and disproofs at `q = 2`.
-/

public section

namespace Papers.arxiv_2405_07007

open Asymptotics Filter
open scoped Topology

section CountsAndNaive

/-- Exact number of finite-field multiplications `n^2 * (q^n - 1)` performed by the exhaustive
approach (`prp_complexity_naive`). -/
def naiveMultCount (n q : ℕ) : ℕ :=
  n ^ 2 * (q ^ n - 1)

/-- Exact worst-case number of finite-field multiplications performed in Step 7 of Algorithm 1
(Equation `complexity_eqn`, `main.tex:468`):
`2n * ∑_{k=1}^{⌊(n+1)/2⌋} C(n, k) * (k - 1) * (q - 1)^(k - 1)`. -/
def algMultCount (n q : ℕ) : ℕ :=
  2 * n * ∑ k ∈ Finset.Icc 1 ((n + 1) / 2), n.choose k * (k - 1) * (q - 1) ^ (k - 1)

/-- Exact worst-case number of finite-field multiplications performed by the single-multiplication
Algorithm 1 variant for involutory or characteristic-2 Hadamard matrices (`main.tex:632`):
`n * ∑_{k=1}^{⌊(n+1)/2⌋} C(n, k) * (k - 1) * (q - 1)^(k - 1)`. -/
def specialAlgMultCount (n q : ℕ) : ℕ :=
  n * ∑ k ∈ Finset.Icc 1 ((n + 1) / 2), n.choose k * (k - 1) * (q - 1) ^ (k - 1)

/-- `algMultCount n q = 2 * specialAlgMultCount n q`. -/
theorem algMultCount_eq_two_mul_specialAlgMultCount (n q : ℕ) :
    algMultCount n q = 2 * specialAlgMultCount n q := by
  unfold algMultCount specialAlgMultCount
  ring

/-- `algMultCount` equals `2n * ∑_{k=1}^{⌊(n+1)/2⌋} |S_k| * (k - 1)` over any finite field `F`
of cardinality `q` (Equation `complexity_eqn`). -/
theorem algMultCount_eq_sum_card_repFinset {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (n : ℕ) :
    algMultCount n (Fintype.card F) =
      2 * n * ∑ k ∈ Finset.Icc 1 ((n + 1) / 2), (repFinset n F k).card * (k - 1) := by
  unfold algMultCount
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  rw [card_repFinset hk1]
  ring

/-- `specialAlgMultCount` equals `n * ∑_{k=1}^{⌊(n+1)/2⌋} |S_k| * (k - 1)` over any finite field
`F` of cardinality `q` (`main.tex:632`). -/
theorem specialAlgMultCount_eq_sum_card_repFinset {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (n : ℕ) :
    specialAlgMultCount n (Fintype.card F) =
      n * ∑ k ∈ Finset.Icc 1 ((n + 1) / 2), (repFinset n F k).card * (k - 1) := by
  unfold specialAlgMultCount
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  rw [card_repFinset hk1]
  ring

/-- Pointwise bound for Proposition 1 (`prp_complexity_naive`): `n^2 * (q^n - 1) ≤ n^2 * q^n`. -/
theorem naiveMultCount_le (n q : ℕ) : naiveMultCount n q ≤ n ^ 2 * q ^ n := by
  unfold naiveMultCount
  exact Nat.mul_le_mul_left _ (Nat.sub_le _ 1)

/-- Proposition 1 (`prp_complexity_naive`, univariate form): the exhaustive multiplication count
is `O(n^2 q^n)` as `n → ∞` for any field size `q`. -/
theorem naiveMultCount_isBigO (q : ℕ) :
    (fun n : ℕ ↦ (naiveMultCount n q : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2 * (q : ℝ) ^ n) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards with n
  rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  have hle : (naiveMultCount n q : ℝ) ≤ ((n ^ 2 * q ^ n : ℕ) : ℝ) :=
    Nat.cast_le.mpr (naiveMultCount_le n q)
  simpa using hle

/-- Proposition 1 (`prp_complexity_naive`, joint `(n, q)` form): the exhaustive multiplication
count is uniformly `O(n^2 q^n)` over all `(n, q) ∈ ℕ × ℕ`. -/
theorem naiveMultCount_isBigO_prod :
    (fun p : ℕ × ℕ ↦ (naiveMultCount p.1 p.2 : ℝ)) =O[⊤]
      (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ p.1) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards with p
  rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  have hle : (naiveMultCount p.1 p.2 : ℝ) ≤ ((p.1 ^ 2 * p.2 ^ p.1 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (naiveMultCount_le p.1 p.2)
  simpa using hle

end CountsAndNaive

section CombinatorialLemma

private lemma choose_step_two (m k : ℕ) (hk : k ≤ m) :
    (m + 2 - k) * (m + 1 - k) * (m + 2).choose k = (m + 2) * (m + 1) * m.choose k := by
  have h1 : (m + 1 - k) * (m + 1).choose k = (m + 1) * m.choose k := by
    have hfac := Nat.choose_mul_factorial_mul_factorial hk
    have hk1 : k ≤ m + 1 := by omega
    have hfac1 := Nat.choose_mul_factorial_mul_factorial hk1
    have hsub : m + 1 - k = (m - k) + 1 := by omega
    have hmul : (m + 1 - k) * (m + 1).choose k * (k.factorial * (m - k).factorial) =
        (m + 1) * m.choose k * (k.factorial * (m - k).factorial) := by
      calc (m + 1 - k) * (m + 1).choose k * (k.factorial * (m - k).factorial)
          = (m + 1).choose k * k.factorial * ((m + 1 - k) * (m - k).factorial) := by ring
        _ = (m + 1).choose k * k.factorial * (m + 1 - k).factorial := by
            rw [hsub, Nat.factorial_succ]
        _ = (m + 1).factorial := hfac1
        _ = (m + 1) * m.factorial := Nat.factorial_succ m
        _ = (m + 1) * (m.choose k * k.factorial * (m - k).factorial) := by rw [hfac]
        _ = (m + 1) * m.choose k * (k.factorial * (m - k).factorial) := by ring
    exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos _)) hmul
  have h2 : (m + 2 - k) * (m + 2).choose k = (m + 2) * (m + 1).choose k := by
    have hk1 : k ≤ m + 1 := by omega
    have hk2 : k ≤ m + 2 := by omega
    have hfac1 := Nat.choose_mul_factorial_mul_factorial hk1
    have hfac2 := Nat.choose_mul_factorial_mul_factorial hk2
    have hsub : m + 2 - k = (m + 1 - k) + 1 := by omega
    have hmul : (m + 2 - k) * (m + 2).choose k * (k.factorial * (m + 1 - k).factorial) =
        (m + 2) * (m + 1).choose k * (k.factorial * (m + 1 - k).factorial) := by
      calc (m + 2 - k) * (m + 2).choose k * (k.factorial * (m + 1 - k).factorial)
          = (m + 2).choose k * k.factorial * ((m + 2 - k) * (m + 1 - k).factorial) := by ring
        _ = (m + 2).choose k * k.factorial * (m + 2 - k).factorial := by
            rw [hsub, Nat.factorial_succ]
        _ = (m + 2).factorial := hfac2
        _ = (m + 2) * (m + 1).factorial := Nat.factorial_succ (m + 1)
        _ = (m + 2) * ((m + 1).choose k * k.factorial * (m + 1 - k).factorial) := by rw [hfac1]
        _ = (m + 2) * (m + 1).choose k * (k.factorial * (m + 1 - k).factorial) := by ring
    exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos _)) hmul
  calc (m + 2 - k) * (m + 1 - k) * (m + 2).choose k
      = (m + 1 - k) * ((m + 2 - k) * (m + 2).choose k) := by ring
    _ = (m + 1 - k) * ((m + 2) * (m + 1).choose k) := by rw [h2]
    _ = (m + 2) * ((m + 1 - k) * (m + 1).choose k) := by ring
    _ = (m + 2) * ((m + 1) * m.choose k) := by rw [h1]
    _ = (m + 2) * (m + 1) * m.choose k := by ring

private lemma combinatorial_sum_step {m q : ℕ} (hm : 1 ≤ m) (hq : 2 < q)
    (ih : ∑ k ∈ Finset.Icc 1 ((m - 1) / 2), m.choose k * (k - 1) * (q - 1) ^ (k - 1) ≤
      m.choose ((m + 1) / 2) * ((m - 1) / 2) * (q - 1) ^ ((m - 1) / 2)) :
    ∑ k ∈ Finset.Icc 1 ((m + 2 - 1) / 2), (m + 2).choose k * (k - 1) * (q - 1) ^ (k - 1) ≤
      (m + 2).choose ((m + 2 + 1) / 2) * ((m + 2 - 1) / 2) * (q - 1) ^ ((m + 2 - 1) / 2) := by
  set L := (m - 1) / 2
  have hL1 : (m + 1) / 2 = L + 1 := by omega
  have hL1' : (m + 2 - 1) / 2 = L + 1 := by omega
  have hL2 : (m + 2 + 1) / 2 = L + 2 := by omega
  rw [hL1']
  have hsplit :
      ∑ k ∈ Finset.Icc 1 (L + 1), (m + 2).choose k * (k - 1) * (q - 1) ^ (k - 1) =
        (∑ k ∈ Finset.Icc 1 L, (m + 2).choose k * (k - 1) * (q - 1) ^ (k - 1)) +
          (m + 2).choose (L + 1) * L * (q - 1) ^ L := by
    have hmem : L + 1 ∉ Finset.Icc 1 L := by simp
    have hunion : Finset.Icc 1 (L + 1) = insert (L + 1) (Finset.Icc 1 L) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hunion, Finset.sum_insert hmem, add_comm]
    simp
  rw [hsplit]
  set D := (m + 2 - (L + 1)) * (m + 1 - (L + 1))
  have hDpos : 0 < D := by
    have hLle : L + 1 ≤ m := by omega
    exact Nat.mul_pos (by omega) (by omega)
  have hfirst_mul :
      D * ∑ k ∈ Finset.Icc 1 L, (m + 2).choose k * (k - 1) * (q - 1) ^ (k - 1) ≤
        D * ((m + 2).choose (L + 1) * L * (q - 1) ^ L) := by
    rw [Finset.mul_sum]
    calc ∑ k ∈ Finset.Icc 1 L, D * ((m + 2).choose k * (k - 1) * (q - 1) ^ (k - 1))
        ≤ ∑ k ∈ Finset.Icc 1 L,
            (m + 2 - k) * (m + 1 - k) * ((m + 2).choose k * (k - 1) * (q - 1) ^ (k - 1)) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkle : k ≤ L := (Finset.mem_Icc.mp hk).2
          have hDle : D ≤ (m + 2 - k) * (m + 1 - k) :=
            Nat.mul_le_mul (by omega) (by omega)
          exact Nat.mul_le_mul_right _ hDle
      _ = ∑ k ∈ Finset.Icc 1 L,
            (m + 2) * (m + 1) * (m.choose k * (k - 1) * (q - 1) ^ (k - 1)) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkm : k ≤ m := by
            have := (Finset.mem_Icc.mp hk).2
            omega
          have hcs := choose_step_two m k hkm
          calc (m + 2 - k) * (m + 1 - k) * ((m + 2).choose k * (k - 1) * (q - 1) ^ (k - 1))
              = ((m + 2 - k) * (m + 1 - k) * (m + 2).choose k) * ((k - 1) * (q - 1) ^ (k - 1)) := by
                ring
            _ = ((m + 2) * (m + 1) * m.choose k) * ((k - 1) * (q - 1) ^ (k - 1)) := by rw [hcs]
            _ = (m + 2) * (m + 1) * (m.choose k * (k - 1) * (q - 1) ^ (k - 1)) := by ring
      _ = (m + 2) * (m + 1) * ∑ k ∈ Finset.Icc 1 L, m.choose k * (k - 1) * (q - 1) ^ (k - 1) := by
          rw [← Finset.mul_sum]
      _ ≤ (m + 2) * (m + 1) * (m.choose (L + 1) * L * (q - 1) ^ L) := by
          rw [hL1] at ih
          exact Nat.mul_le_mul_left _ ih
      _ = D * ((m + 2).choose (L + 1) * L * (q - 1) ^ L) := by
          have hcs := choose_step_two m (L + 1) (by omega)
          calc (m + 2) * (m + 1) * (m.choose (L + 1) * L * (q - 1) ^ L)
              = ((m + 2) * (m + 1) * m.choose (L + 1)) * (L * (q - 1) ^ L) := by ring
            _ = (D * (m + 2).choose (L + 1)) * (L * (q - 1) ^ L) := by rw [← hcs]
            _ = D * ((m + 2).choose (L + 1) * L * (q - 1) ^ L) := by ring
  have hfirst :
      ∑ k ∈ Finset.Icc 1 L, (m + 2).choose k * (k - 1) * (q - 1) ^ (k - 1) ≤
        (m + 2).choose (L + 1) * L * (q - 1) ^ L :=
    Nat.le_of_mul_le_mul_left hfirst_mul hDpos
  have hchoose_le : (m + 2).choose (L + 1) ≤ (m + 2).choose (L + 2) := by
    by_cases hmid : 2 * (L + 1) + 1 = m + 2
    · have hsym : m + 2 - (L + 1) = L + 2 := by omega
      rw [← hsym, Nat.choose_symm (by omega)]
    · have hlt : L + 1 < (m + 2) / 2 := by omega
      exact Nat.choose_le_succ_of_lt_half_left hlt
  have hq2 : 2 ≤ q - 1 := by omega
  calc (∑ k ∈ Finset.Icc 1 L, (m + 2).choose k * (k - 1) * (q - 1) ^ (k - 1)) +
        (m + 2).choose (L + 1) * L * (q - 1) ^ L
      ≤ (m + 2).choose (L + 1) * L * (q - 1) ^ L +
          (m + 2).choose (L + 1) * L * (q - 1) ^ L := Nat.add_le_add_right hfirst _
    _ = (m + 2).choose (L + 1) * L * (2 * (q - 1) ^ L) := by ring
    _ ≤ (m + 2).choose (L + 2) * (L + 1) * ((q - 1) * (q - 1) ^ L) := by
        refine Nat.mul_le_mul (Nat.mul_le_mul hchoose_le (Nat.le_succ L)) ?_
        exact Nat.mul_le_mul_right _ hq2
    _ = (m + 2).choose ((m + 2 + 1) / 2) * (L + 1) * (q - 1) ^ (L + 1) := by
        rw [hL2, pow_succ']

/-- Lemma 2 (`Lemma_combinatorial`): for all integers `n ≥ 1` and `q > 2`,
`∑_{k=1}^{⌊(n-1)/2⌋} C(n, k) (k - 1) (q - 1)^{k-1} ≤ C(n, ⌊(n+1)/2⌋) ⌊(n-1)/2⌋ (q - 1)^{⌊(n-1)/2⌋}`.
-/
theorem combinatorial_sum_le {n q : ℕ} (hn : 1 ≤ n) (hq : 2 < q) :
    ∑ k ∈ Finset.Icc 1 ((n - 1) / 2), n.choose k * (k - 1) * (q - 1) ^ (k - 1) ≤
      n.choose ((n + 1) / 2) * ((n - 1) / 2) * (q - 1) ^ ((n - 1) / 2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 => simp
    | 2 => simp
    | m + 3 =>
      have hm1 : 1 ≤ m + 1 := by omega
      exact combinatorial_sum_step hm1 hq (ih (m + 1) (by omega) hm1)

/-- Sharpness of the hypothesis `q > 2` in Lemma 2 (`Lemma_combinatorial`): at `n = 9, q = 2`,
the left-hand side (`582`) strictly exceeds the right-hand side (`504`). -/
theorem combinatorial_sum_counterexample_q2 :
    (9 : ℕ).choose ((9 + 1) / 2) * ((9 - 1) / 2) * (2 - 1) ^ ((9 - 1) / 2) <
      ∑ k ∈ Finset.Icc 1 ((9 - 1) / 2), (9 : ℕ).choose k * (k - 1) * (2 - 1) ^ (k - 1) := by
  decide

end CombinatorialLemma

section CentralBinomialAndTheoremThree

private lemma mul_choose_succ_eq (n k : ℕ) (hk : k ≤ n) :
    (n + 1).choose (k + 1) * (k + 1) = n.choose k * (n + 1) := by
  have hfac := Nat.choose_mul_factorial_mul_factorial hk
  have hk1 : k + 1 ≤ n + 1 := by omega
  have hfac1 := Nat.choose_mul_factorial_mul_factorial hk1
  have hsub : n + 1 - (k + 1) = n - k := by omega
  have hmul :
      (n + 1).choose (k + 1) * (k + 1) * (k.factorial * (n - k).factorial) =
        n.choose k * (n + 1) * (k.factorial * (n - k).factorial) := by
    calc (n + 1).choose (k + 1) * (k + 1) * (k.factorial * (n - k).factorial)
        = (n + 1).choose (k + 1) * ((k + 1) * k.factorial) * (n - k).factorial := by ring
      _ = (n + 1).choose (k + 1) * (k + 1).factorial * (n + 1 - (k + 1)).factorial := by
          rw [Nat.factorial_succ, hsub]
      _ = (n + 1).factorial := hfac1
      _ = (n + 1) * n.factorial := Nat.factorial_succ n
      _ = (n + 1) * (n.choose k * k.factorial * (n - k).factorial) := by rw [hfac]
      _ = n.choose k * (n + 1) * (k.factorial * (n - k).factorial) := by ring
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos _)) hmul

/-- Elementary quadratic central binomial bound `(C(2r, r))^2 * (2r + 1) ≤ 16^r`. -/
private lemma centralBinom_sq_mul_le (r : ℕ) :
    (2 * r).choose r ^ 2 * (2 * r + 1) ≤ 16 ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hrec : (r + 1) * (2 * (r + 1)).choose (r + 1) = 2 * (2 * r + 1) * (2 * r).choose r := by
      have h1 : (2 * r + 2).choose (r + 1) * (r + 1) = (2 * r + 1).choose r * (2 * r + 2) :=
        mul_choose_succ_eq (2 * r + 1) r (by omega)
      have h2 : (2 * r + 1).choose r * (r + 1) = (2 * r).choose r * (2 * r + 1) := by
        have hfac1 := Nat.choose_mul_factorial_mul_factorial (show r ≤ 2 * r from by omega)
        have hfac2 := Nat.choose_mul_factorial_mul_factorial (show r ≤ 2 * r + 1 from by omega)
        have hsub : 2 * r + 1 - r = r + 1 := by omega
        have hsub0 : 2 * r - r = r := by omega
        have hmul : (2 * r + 1).choose r * (r + 1) * (r.factorial * r.factorial) =
            (2 * r).choose r * (2 * r + 1) * (r.factorial * r.factorial) := by
          calc (2 * r + 1).choose r * (r + 1) * (r.factorial * r.factorial)
              = (2 * r + 1).choose r * r.factorial * ((r + 1) * r.factorial) := by ring
            _ = (2 * r + 1).choose r * r.factorial * (2 * r + 1 - r).factorial := by
                rw [hsub, Nat.factorial_succ]
            _ = (2 * r + 1).factorial := hfac2
            _ = (2 * r + 1) * (2 * r).factorial := Nat.factorial_succ (2 * r)
            _ = (2 * r + 1) * ((2 * r).choose r * r.factorial * (2 * r - r).factorial) := by
                rw [hfac1]
            _ = (2 * r).choose r * (2 * r + 1) * (r.factorial * r.factorial) := by
                rw [hsub0]; ring
        exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos r) (Nat.factorial_pos r))
          hmul
      have h3 : (2 * (r + 1)).choose (r + 1) * (r + 1) = 2 * ((2 * r + 1).choose r * (r + 1)) := by
        have : 2 * (r + 1) = 2 * r + 2 := by ring
        rw [this, h1]
        ring
      have h4 : (r + 1) * ((r + 1) * (2 * (r + 1)).choose (r + 1)) =
          (r + 1) * (2 * (2 * r + 1) * (2 * r).choose r) := by
        calc (r + 1) * ((r + 1) * (2 * (r + 1)).choose (r + 1))
            = (r + 1) * ((2 * (r + 1)).choose (r + 1) * (r + 1)) := by ring
          _ = (r + 1) * (2 * ((2 * r + 1).choose r * (r + 1))) := by rw [h3]
          _ = (r + 1) * (2 * ((2 * r).choose r * (2 * r + 1))) := by rw [h2]
          _ = (r + 1) * (2 * (2 * r + 1) * (2 * r).choose r) := by ring
      exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos r) h4
    have hsq_pos : 0 < (r + 1) ^ 2 := by positivity
    have hmul : (r + 1) ^ 2 * ((2 * (r + 1)).choose (r + 1) ^ 2 * (2 * (r + 1) + 1)) ≤
        (r + 1) ^ 2 * 16 ^ (r + 1) := by
      have h1 : (r + 1) ^ 2 * ((2 * (r + 1)).choose (r + 1) ^ 2 * (2 * (r + 1) + 1)) =
          4 * (2 * r + 1) * (2 * r + 3) * ((2 * r).choose r ^ 2 * (2 * r + 1)) := by
        calc (r + 1) ^ 2 * ((2 * (r + 1)).choose (r + 1) ^ 2 * (2 * (r + 1) + 1))
            = ((r + 1) * (2 * (r + 1)).choose (r + 1)) ^ 2 * (2 * r + 3) := by ring
          _ = (2 * (2 * r + 1) * (2 * r).choose r) ^ 2 * (2 * r + 3) := by rw [hrec]
          _ = 4 * (2 * r + 1) * (2 * r + 3) * ((2 * r).choose r ^ 2 * (2 * r + 1)) := by ring
      have h2 : 4 * (2 * r + 1) * (2 * r + 3) ≤ (r + 1) ^ 2 * 16 := by
        have hlt : (2 * r + 1) * (2 * r + 3) ≤ (2 * r + 2) ^ 2 := by nlinarith
        nlinarith
      calc (r + 1) ^ 2 * ((2 * (r + 1)).choose (r + 1) ^ 2 * (2 * (r + 1) + 1))
          = 4 * (2 * r + 1) * (2 * r + 3) * ((2 * r).choose r ^ 2 * (2 * r + 1)) := h1
        _ ≤ ((r + 1) ^ 2 * 16) * 16 ^ r := Nat.mul_le_mul h2 ih
        _ = (r + 1) ^ 2 * 16 ^ (r + 1) := by rw [pow_succ']; ring
    exact Nat.le_of_mul_le_mul_left hmul hsq_pos

/-- Equation (`complexity_thm_eqn_2`, `main.tex:572`): for every positive integer `r`,
`C(2r, r) < 2^(2r) / √r`. -/
theorem centralBinom_lt_four_pow_div_sqrt {r : ℕ} (hr : 1 ≤ r) :
    ((2 * r).choose r : ℝ) < (2 : ℝ) ^ (2 * r) / Real.sqrt r := by
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hsqrt_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hrpos
  rw [lt_div_iff₀ hsqrt_pos]
  have hcb_pos : 0 < (2 * r).choose r := Nat.choose_pos (by omega)
  have hstrict : ((2 * r).choose r : ℝ) ^ 2 * (r : ℝ) < ((2 : ℝ) ^ (2 * r)) ^ 2 := by
    have hnat : (2 * r).choose r ^ 2 * r < 16 ^ r := by
      have hle := centralBinom_sq_mul_le r
      have hsq : 0 < (2 * r).choose r ^ 2 := by positivity
      have hlt : r < 2 * r + 1 := by omega
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hlt hsq) hle
    have hcast : (((2 * r).choose r ^ 2 * r : ℕ) : ℝ) < ((16 ^ r : ℕ) : ℝ) :=
      Nat.cast_lt.mpr hnat
    have h16 : ((16 ^ r : ℕ) : ℝ) = ((2 : ℝ) ^ (2 * r)) ^ 2 := by
      push_cast
      rw [← pow_mul]
      have h24 : (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
      rw [h24, ← pow_mul]
      congr 1
      ring
    simpa [h16] using hcast
  have hsq_lt : (((2 * r).choose r : ℝ) * Real.sqrt r) ^ 2 < ((2 : ℝ) ^ (2 * r)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg r)]
    exact hstrict
  nlinarith [Real.sqrt_nonneg (r : ℝ), pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (2 * r)]

/-- Middle binomial coefficient bound used in Theorem 3 (`main.tex:579`): for all `n ≥ 2`,
`C(n, ⌊n/2⌋) < 2^n / √(⌊n/2⌋)`. -/
theorem choose_half_lt_two_pow_div_sqrt {n : ℕ} (hn : 2 ≤ n) :
    (n.choose (n / 2) : ℝ) < (2 : ℝ) ^ n / Real.sqrt (n / 2 : ℕ) := by
  rcases Nat.even_or_odd' n with ⟨r, rfl | rfl⟩
  · have hr : 1 ≤ r := by omega
    have hdiv : (2 * r) / 2 = r := by omega
    rw [hdiv]
    exact centralBinom_lt_four_pow_div_sqrt hr
  · have hr : 1 ≤ r := by omega
    have hdiv : (2 * r + 1) / 2 = r := by omega
    rw [hdiv]
    have hrel : (2 * r + 1).choose r ≤ 2 * (2 * r).choose r := by
      have hfac1 := Nat.choose_mul_factorial_mul_factorial (show r ≤ 2 * r from by omega)
      have hfac2 := Nat.choose_mul_factorial_mul_factorial (show r ≤ 2 * r + 1 from by omega)
      have hsub : 2 * r + 1 - r = r + 1 := by omega
      have hsub0 : 2 * r - r = r := by omega
      have heq : (2 * r + 1).choose r * (r + 1) = (2 * r).choose r * (2 * r + 1) := by
        have hmul : (2 * r + 1).choose r * (r + 1) * (r.factorial * r.factorial) =
            (2 * r).choose r * (2 * r + 1) * (r.factorial * r.factorial) := by
          calc (2 * r + 1).choose r * (r + 1) * (r.factorial * r.factorial)
              = (2 * r + 1).choose r * r.factorial * ((r + 1) * r.factorial) := by ring
            _ = (2 * r + 1).choose r * r.factorial * (2 * r + 1 - r).factorial := by
                rw [hsub, Nat.factorial_succ]
            _ = (2 * r + 1).factorial := hfac2
            _ = (2 * r + 1) * (2 * r).factorial := Nat.factorial_succ (2 * r)
            _ = (2 * r + 1) * ((2 * r).choose r * r.factorial * (2 * r - r).factorial) := by
                rw [hfac1]
            _ = (2 * r).choose r * (2 * r + 1) * (r.factorial * r.factorial) := by
                rw [hsub0]; ring
        exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos r) (Nat.factorial_pos r))
          hmul
      have hlt : (2 * r + 1).choose r * (r + 1) ≤ (2 * (2 * r).choose r) * (r + 1) := by
        rw [heq]
        nlinarith
      exact Nat.le_of_mul_le_mul_right hlt (Nat.succ_pos r)
    have hcb := centralBinom_lt_four_pow_div_sqrt hr
    have hcast : ((2 * r + 1).choose r : ℝ) ≤ 2 * ((2 * r).choose r : ℝ) := by
      exact_mod_cast hrel
    calc ((2 * r + 1).choose r : ℝ) ≤ 2 * ((2 * r).choose r : ℝ) := hcast
      _ < 2 * ((2 : ℝ) ^ (2 * r) / Real.sqrt r) := by linarith
      _ = (2 : ℝ) ^ (2 * r + 1) / Real.sqrt r := by rw [pow_succ]; ring

/-- Complexity upper-bound function from Theorem 3 (`complexity_thm`, `main.tex:543`):
`2^(n + 3/2 + ((n - 1)/2) * log_2(q - 1) + (3/2) * log_2(n))`. -/
noncomputable def algComplexityBound (n q : ℕ) : ℝ :=
  (2 : ℝ) ^ ((n : ℝ) + 3 / 2 + ((n : ℝ) - 1) / 2 * Real.logb 2 ((q : ℝ) - 1) +
    3 / 2 * Real.logb 2 (n : ℝ))

/-- Complexity upper-bound function from Subsection 4.1 (`main.tex:639`):
`2^(n + 1/2 + ((n - 1)/2) * log_2(q - 1) + (3/2) * log_2(n))`. -/
noncomputable def specialAlgComplexityBound (n q : ℕ) : ℝ :=
  (2 : ℝ) ^ ((n : ℝ) + 1 / 2 + ((n : ℝ) - 1) / 2 * Real.logb 2 ((q : ℝ) - 1) +
    3 / 2 * Real.logb 2 (n : ℝ))

/-- Explicit product form of `algComplexityBound` for `n ≥ 1` and `q ≥ 2` (`main.tex:580-581`). -/
theorem algComplexityBound_eq_prod {n q : ℕ} (hn : 1 ≤ n) (hq : 2 ≤ q) :
    algComplexityBound n q =
      (2 : ℝ) ^ ((n : ℝ) + 3 / 2) * (n : ℝ) ^ ((3 : ℝ) / 2) *
        ((q : ℝ) - 1) ^ (((n : ℝ) - 1) / 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have h2_pos : (0 : ℝ) < 2 := by norm_num
  have h2_ne : (2 : ℝ) ≠ 1 := by norm_num
  unfold algComplexityBound
  rw [Real.rpow_add h2_pos, Real.rpow_add h2_pos]
  have hq_term :
      (2 : ℝ) ^ (((n : ℝ) - 1) / 2 * Real.logb 2 ((q : ℝ) - 1)) =
        ((q : ℝ) - 1) ^ (((n : ℝ) - 1) / 2) := by
    rw [mul_comm, Real.rpow_mul (le_of_lt h2_pos), Real.rpow_logb h2_pos h2_ne hq1_pos]
  have hn_term :
      (2 : ℝ) ^ ((3 : ℝ) / 2 * Real.logb 2 (n : ℝ)) = (n : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [mul_comm, Real.rpow_mul (le_of_lt h2_pos), Real.rpow_logb h2_pos h2_ne hn_pos]
  rw [hq_term, hn_term]
  ring

/-- `specialAlgComplexityBound n q = algComplexityBound n q / 2`. -/
theorem specialAlgComplexityBound_eq_half (n q : ℕ) :
    specialAlgComplexityBound n q = algComplexityBound n q / 2 := by
  unfold specialAlgComplexityBound algComplexityBound
  have h2_pos : (0 : ℝ) < 2 := by norm_num
  have hexp :
      (n : ℝ) + 3 / 2 + ((n : ℝ) - 1) / 2 * Real.logb 2 ((q : ℝ) - 1) +
        3 / 2 * Real.logb 2 (n : ℝ) =
      ((n : ℝ) + 1 / 2 + ((n : ℝ) - 1) / 2 * Real.logb 2 ((q : ℝ) - 1) +
        3 / 2 * Real.logb 2 (n : ℝ)) + 1 := by ring
  conv_rhs => rw [hexp, Real.rpow_add h2_pos, Real.rpow_one]
  ring

/-- Positivity of `algComplexityBound`. -/
theorem algComplexityBound_pos (n q : ℕ) : 0 < algComplexityBound n q :=
  Real.rpow_pos_of_pos (by norm_num) _

/-- Positivity of `specialAlgComplexityBound`. -/
theorem specialAlgComplexityBound_pos (n q : ℕ) : 0 < specialAlgComplexityBound n q :=
  Real.rpow_pos_of_pos (by norm_num) _

/-- Theorem 3 (`complexity_thm`, sharp repaired form for `q > 2`): for every `n ≥ 1` and `q > 2`,
the multiplication count `algMultCount n q` is strictly bounded above by `algComplexityBound n q`.
-/
theorem algMultCount_lt_algComplexityBound {n q : ℕ} (hn : 1 ≤ n) (hq : 2 < q) :
    (algMultCount n q : ℝ) < algComplexityBound n q := by
  by_cases hn1 : n = 1
  · subst hn1
    have hzero : algMultCount 1 q = 0 := by
      unfold algMultCount
      simp
    rw [hzero, Nat.cast_zero]
    exact algComplexityBound_pos 1 q
  have hn2 : 2 ≤ n := by omega
  have hq2 : 2 ≤ q := by omega
  -- Step 1: apply Lemma 2 (`complexity_thm_eqn_1`)
  have hstep1_nat :
      algMultCount n q ≤ 4 * n * n.choose (n / 2) * ((n - 1) / 2) * (q - 1) ^ ((n - 1) / 2) := by
    unfold algMultCount
    set u := (n + 1) / 2
    have hu1 : u - 1 = (n - 1) / 2 := by omega
    have hunion : Finset.Icc 1 u = insert u (Finset.Icc 1 ((n - 1) / 2)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : u ∉ Finset.Icc 1 ((n - 1) / 2) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hunion, Finset.sum_insert hnotmem, hu1]
    have hlem := combinatorial_sum_le hn hq
    have hsym : n.choose ((n + 1) / 2) = n.choose (n / 2) := by
      have hsum : n - (n + 1) / 2 = n / 2 := by omega
      rw [← hsum, Nat.choose_symm (by omega)]
    have hsum_le :
        n.choose u * ((n - 1) / 2) * (q - 1) ^ ((n - 1) / 2) +
          ∑ k ∈ Finset.Icc 1 ((n - 1) / 2), n.choose k * (k - 1) * (q - 1) ^ (k - 1) ≤
        2 * (n.choose (n / 2) * ((n - 1) / 2) * (q - 1) ^ ((n - 1) / 2)) := by
      have h1 : n.choose u = n.choose (n / 2) := hsym
      rw [h1]
      rw [h1] at hlem
      omega
    calc 2 * n *
          (n.choose u * ((n - 1) / 2) * (q - 1) ^ ((n - 1) / 2) +
            ∑ k ∈ Finset.Icc 1 ((n - 1) / 2), n.choose k * (k - 1) * (q - 1) ^ (k - 1))
        ≤ 2 * n * (2 * (n.choose (n / 2) * ((n - 1) / 2) * (q - 1) ^ ((n - 1) / 2))) :=
          Nat.mul_le_mul_left _ hsum_le
      _ = 4 * n * n.choose (n / 2) * ((n - 1) / 2) * (q - 1) ^ ((n - 1) / 2) := by ring
  -- Handle `n = 2` directly since `(n - 1) / 2 = 0`
  by_cases hn2eq : n = 2
  · subst hn2eq
    have hzero : algMultCount 2 q = 0 := by
      unfold algMultCount
      simp
    rw [hzero, Nat.cast_zero]
    exact algComplexityBound_pos 2 q
  have hn3 : 3 ≤ n := by omega
  have hstep1 :
      (algMultCount n q : ℝ) ≤
        4 * (n : ℝ) * (n.choose (n / 2) : ℝ) * ((n - 1) / 2 : ℕ) *
          ((q : ℝ) - 1) ^ ((n - 1) / 2) := by
    have hcast : (algMultCount n q : ℝ) ≤
        ((4 * n * n.choose (n / 2) * ((n - 1) / 2) * (q - 1) ^ ((n - 1) / 2) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hstep1_nat
    have hq1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    simpa [hq1] using hcast
  -- Step 2: apply `choose_half_lt_two_pow_div_sqrt`
  have hcb := choose_half_lt_two_pow_div_sqrt hn2
  have hnm1_pos : (0 : ℝ) < ((n - 1) / 2 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hq1_ge1 : (1 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (3 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hq1_pow_pos : (0 : ℝ) < ((q : ℝ) - 1) ^ ((n - 1) / 2) := by positivity
  have hstep2 :
      4 * (n : ℝ) * (n.choose (n / 2) : ℝ) * ((n - 1) / 2 : ℕ) *
        ((q : ℝ) - 1) ^ ((n - 1) / 2) <
      4 * (n : ℝ) * ((2 : ℝ) ^ n / Real.sqrt (n / 2 : ℕ)) * ((n - 1) / 2 : ℕ) *
        ((q : ℝ) - 1) ^ ((n - 1) / 2) := by
    have hfac : 0 < 4 * (n : ℝ) := by positivity
    have hmul1 : 4 * (n : ℝ) * (n.choose (n / 2) : ℝ) <
        4 * (n : ℝ) * ((2 : ℝ) ^ n / Real.sqrt (n / 2 : ℕ)) :=
      mul_lt_mul_of_pos_left hcb hfac
    have hfac2 : 0 < ((n - 1) / 2 : ℕ) * ((q : ℝ) - 1) ^ ((n - 1) / 2) :=
      mul_pos hnm1_pos hq1_pow_pos
    have hmul2 := mul_lt_mul_of_pos_right hmul1 hfac2
    linarith
  -- Step 3: show `4 * n * (2^n / √(⌊n/2⌋)) * ⌊(n-1)/2⌋ < 2^(n + 3/2) * n^(3/2)`
  have h2_rpow : (2 : ℝ) ^ ((n : ℝ) + 3 / 2) = (2 : ℝ) ^ n * (2 * Real.sqrt 2) := by
    have h2pos : (0 : ℝ) < 2 := by norm_num
    rw [Real.rpow_add h2pos, Real.rpow_natCast]
    have h32 : (2 : ℝ) ^ ((3 : ℝ) / 2) = 2 * Real.sqrt 2 := by
      have : (3 : ℝ) / 2 = 1 + 1 / 2 := by norm_num
      rw [this, Real.rpow_add h2pos, Real.rpow_one, Real.sqrt_eq_rpow]
    rw [h32]
  have hn_rpow : (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * Real.sqrt n := by
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have : (3 : ℝ) / 2 = 1 + 1 / 2 := by norm_num
    rw [this, Real.rpow_add hnpos, Real.rpow_one, Real.sqrt_eq_rpow]
  have hratio :
      4 * (((n - 1) / 2 : ℕ) : ℝ) / Real.sqrt (n / 2 : ℕ) < 2 * Real.sqrt 2 * Real.sqrt n := by
    have hsqrt_pos : 0 < Real.sqrt (n / 2 : ℕ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    rw [div_lt_iff₀ hsqrt_pos]
    have hsq_nat : 2 * ((n - 1) / 2) ^ 2 < n * (n / 2) := by
      rcases Nat.even_or_odd' n with ⟨r, rfl | rfl⟩
      · cases r with
        | zero => omega
        | succ r' =>
          have h1 : (2 * (r' + 1) - 1) / 2 = r' := by omega
          have h2 : (2 * (r' + 1)) / 2 = r' + 1 := by omega
          rw [h1, h2]
          nlinarith
      · have hr : 1 ≤ r := by omega
        have h1 : (2 * r + 1 - 1) / 2 = r := by omega
        have h2 : (2 * r + 1) / 2 = r := by omega
        rw [h1, h2]
        nlinarith
    have hsq_real :
        (4 * (((n - 1) / 2 : ℕ) : ℝ)) ^ 2 <
          (2 * Real.sqrt 2 * Real.sqrt n * Real.sqrt (n / 2 : ℕ)) ^ 2 := by
      have hcast : ((2 * ((n - 1) / 2) ^ 2 : ℕ) : ℝ) < ((n * (n / 2) : ℕ) : ℝ) :=
        Nat.cast_lt.mpr hsq_nat
      push_cast at hcast
      have hrhs : (2 * Real.sqrt 2 * Real.sqrt n * Real.sqrt (n / 2 : ℕ)) ^ 2 =
          8 * (n : ℝ) * ((n / 2 : ℕ) : ℝ) := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
          Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt (Nat.cast_nonneg _)]
        ring
      rw [hrhs]
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_real
  have hpow_q : ((q : ℝ) - 1) ^ ((n - 1) / 2) ≤ ((q : ℝ) - 1) ^ (((n : ℝ) - 1) / 2) := by
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le hq1_ge1 ?_
    have hnat : 2 * ((n - 1) / 2) ≤ n - 1 := Nat.mul_div_le (n - 1) 2
    have hcast : (2 : ℝ) * (((n - 1) / 2 : ℕ) : ℝ) ≤ (n : ℝ) - 1 := by
      have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub hn, Nat.cast_one]
      have h2 : ((2 * ((n - 1) / 2) : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hnat
      simpa [h1] using h2
    linarith
  rw [algComplexityBound_eq_prod hn hq2, h2_rpow, hn_rpow]
  have hstep3 :
      4 * (n : ℝ) * ((2 : ℝ) ^ n / Real.sqrt (n / 2 : ℕ)) * ((n - 1) / 2 : ℕ) ≤
        (2 : ℝ) ^ n * (2 * Real.sqrt 2) * ((n : ℝ) * Real.sqrt n) := by
    have hrew :
        4 * (n : ℝ) * ((2 : ℝ) ^ n / Real.sqrt (n / 2 : ℕ)) * ((n - 1) / 2 : ℕ) =
          (n : ℝ) * (2 : ℝ) ^ n * (4 * (((n - 1) / 2 : ℕ) : ℝ) / Real.sqrt (n / 2 : ℕ)) := by
      ring
    have hrew2 :
        (2 : ℝ) ^ n * (2 * Real.sqrt 2) * ((n : ℝ) * Real.sqrt n) =
          (n : ℝ) * (2 : ℝ) ^ n * (2 * Real.sqrt 2 * Real.sqrt n) := by
      ring
    rw [hrew, hrew2]
    exact le_of_lt (mul_lt_mul_of_pos_left hratio (by positivity))
  calc (algMultCount n q : ℝ)
      ≤ 4 * (n : ℝ) * (n.choose (n / 2) : ℝ) * ((n - 1) / 2 : ℕ) *
          ((q : ℝ) - 1) ^ ((n - 1) / 2) := hstep1
    _ < 4 * (n : ℝ) * ((2 : ℝ) ^ n / Real.sqrt (n / 2 : ℕ)) * ((n - 1) / 2 : ℕ) *
          ((q : ℝ) - 1) ^ ((n - 1) / 2) := hstep2
    _ ≤ (2 : ℝ) ^ n * (2 * Real.sqrt 2) * ((n : ℝ) * Real.sqrt n) *
          ((q : ℝ) - 1) ^ ((n - 1) / 2) :=
        mul_le_mul_of_nonneg_right hstep3 (le_of_lt hq1_pow_pos)
    _ ≤ (2 : ℝ) ^ n * (2 * Real.sqrt 2) * ((n : ℝ) * Real.sqrt n) *
          ((q : ℝ) - 1) ^ (((n : ℝ) - 1) / 2) :=
        mul_le_mul_of_nonneg_left hpow_q (by positivity)

/-- Theorem 3 (`complexity_thm`, asymptotic `O(·)` form for fixed `q > 2`):
`algMultCount n q = O(2^(n + 3/2 + ((n-1)/2) log_2(q-1) + (3/2) log_2 n))` as `n → ∞`. -/
theorem algMultCount_isBigO {q : ℕ} (hq : 2 < q) :
    (fun n : ℕ ↦ (algMultCount n q : ℝ)) =O[atTop] (fun n : ℕ ↦ algComplexityBound n q) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (le_of_lt (algComplexityBound_pos n q))]
  exact le_of_lt (algMultCount_lt_algComplexityBound hn hq)

/-- Theorem 3 (`complexity_thm`, joint `(n, q)` `O(·)` form over `n ≥ 1, q > 2`). -/
theorem algMultCount_isBigO_prod :
    (fun p : ℕ × ℕ ↦ (algMultCount p.1 p.2 : ℝ))
      =O[Filter.principal {p : ℕ × ℕ | 1 ≤ p.1 ∧ 2 < p.2}]
      (fun p : ℕ × ℕ ↦ algComplexityBound p.1 p.2) := by
  refine IsBigO.of_bound 1 ?_
  rw [Filter.eventually_principal]
  rintro ⟨n, q⟩ ⟨hn, hq⟩
  rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (le_of_lt (algComplexityBound_pos n q))]
  exact le_of_lt (algMultCount_lt_algComplexityBound hn hq)

/-- Subsection 4.1 Theorem (`main.tex:637-640`, sharp repaired form for `q > 2`): for every
`n ≥ 1` and `q > 2`, `specialAlgMultCount n q < specialAlgComplexityBound n q`. -/
theorem specialAlgMultCount_lt_bound {n q : ℕ} (hn : 1 ≤ n) (hq : 2 < q) :
    (specialAlgMultCount n q : ℝ) < specialAlgComplexityBound n q := by
  have h := algMultCount_lt_algComplexityBound hn hq
  rw [algMultCount_eq_two_mul_specialAlgMultCount, Nat.cast_mul, Nat.cast_ofNat] at h
  rw [specialAlgComplexityBound_eq_half]
  linarith

/-- Subsection 4.1 Theorem (`main.tex:637-640`, asymptotic `O(·)` form for fixed `q > 2`). -/
theorem specialAlgMultCount_isBigO {q : ℕ} (hq : 2 < q) :
    (fun n : ℕ ↦ (specialAlgMultCount n q : ℝ)) =O[atTop]
      (fun n : ℕ ↦ specialAlgComplexityBound n q) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (le_of_lt (specialAlgComplexityBound_pos n q))]
  exact le_of_lt (specialAlgMultCount_lt_bound hn hq)

/-- Subsection 4.1 Theorem (`main.tex:637-640`, joint `(n, q)` `O(·)` form over `n ≥ 1, q > 2`). -/
theorem specialAlgMultCount_isBigO_prod :
    (fun p : ℕ × ℕ ↦ (specialAlgMultCount p.1 p.2 : ℝ))
      =O[Filter.principal {p : ℕ × ℕ | 1 ≤ p.1 ∧ 2 < p.2}]
      (fun p : ℕ × ℕ ↦ specialAlgComplexityBound p.1 p.2) := by
  refine IsBigO.of_bound 1 ?_
  rw [Filter.eventually_principal]
  rintro ⟨n, q⟩ ⟨hn, hq⟩
  rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (le_of_lt (specialAlgComplexityBound_pos n q))]
  exact le_of_lt (specialAlgMultCount_lt_bound hn hq)

end CentralBinomialAndTheoremThree

section BinaryFieldDisproofs

private lemma sum_half_odd_choose (m : ℕ) (hm : 1 ≤ m) :
    2 * ∑ j ∈ Finset.range m, (2 * m - 1).choose j = 2 ^ (2 * m - 1) := by
  have htot : ∑ j ∈ Finset.range (2 * m), (2 * m - 1).choose j = 2 ^ (2 * m - 1) := by
    have h2m : 2 * m = (2 * m - 1) + 1 := by omega
    rw [h2m]
    exact Nat.sum_range_choose (2 * m - 1)
  have hsplit :
      ∑ j ∈ Finset.range (2 * m), (2 * m - 1).choose j =
        (∑ j ∈ Finset.range m, (2 * m - 1).choose j) +
          ∑ j ∈ Finset.Ico m (2 * m), (2 * m - 1).choose j := by
    have hdisj : Disjoint (Finset.range m) (Finset.Ico m (2 * m)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2
      omega
    have hunion : Finset.range (2 * m) = Finset.range m ∪ Finset.Ico m (2 * m) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    rw [hunion, Finset.sum_union hdisj]
  have hsym :
      ∑ j ∈ Finset.Ico m (2 * m), (2 * m - 1).choose j =
        ∑ j ∈ Finset.range m, (2 * m - 1).choose j := by
    refine Finset.sum_bij (fun j _ ↦ 2 * m - 1 - j) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_Ico] at hj
      simp only [Finset.mem_range]
      omega
    · intro a ha b hb hab
      simp only [Finset.mem_Ico] at ha hb
      omega
    · intro b hb
      simp only [Finset.mem_range] at hb
      refine ⟨2 * m - 1 - b, ?_, by omega⟩
      simp only [Finset.mem_Ico]
      omega
    · intro j hj
      simp only [Finset.mem_Ico] at hj
      exact (Nat.choose_symm (by omega : j ≤ 2 * m - 1)).symm
  omega

private lemma sum_Icc_mul_choose_even (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Icc 1 m, (2 * m).choose k * k = m * 2 ^ (2 * m - 1) := by
  have hterm : ∀ k ∈ Finset.Icc 1 m,
      (2 * m).choose k * k = 2 * m * (2 * m - 1).choose (k - 1) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
    have h1 : 2 * m = (2 * m - 1) + 1 := by omega
    have h2 : k = (k - 1) + 1 := by omega
    have hmc := mul_choose_succ_eq (2 * m - 1) (k - 1) (by omega)
    rw [← h1, ← h2] at hmc
    linarith
  calc ∑ k ∈ Finset.Icc 1 m, (2 * m).choose k * k
      = ∑ k ∈ Finset.Icc 1 m, 2 * m * (2 * m - 1).choose (k - 1) :=
        Finset.sum_congr rfl hterm
    _ = 2 * m * ∑ k ∈ Finset.Icc 1 m, (2 * m - 1).choose (k - 1) := by
        rw [← Finset.mul_sum]
    _ = 2 * m * ∑ j ∈ Finset.range m, (2 * m - 1).choose j := by
        congr 1
        refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_Icc] at hk
          simp only [Finset.mem_range]
          omega
        · intro a ha b hb hab
          simp only [Finset.mem_Icc] at ha hb
          omega
        · intro j hj
          simp only [Finset.mem_range] at hj
          refine ⟨j + 1, ?_, by omega⟩
          simp only [Finset.mem_Icc]
          omega
        · intro k _
          rfl
    _ = m * (2 * ∑ j ∈ Finset.range m, (2 * m - 1).choose j) := by ring
    _ = m * 2 ^ (2 * m - 1) := by rw [sum_half_odd_choose m hm]

private lemma specialAlgMultCount_even_q2_lower (m : ℕ) (hm : 2 ≤ m) :
    m * (m - 2) * 2 ^ (2 * m) ≤ specialAlgMultCount (2 * m) 2 := by
  have hm1 : 1 ≤ m := by omega
  unfold specialAlgMultCount
  have hdiv : (2 * m + 1) / 2 = m := by omega
  rw [hdiv]
  simp only [Nat.reduceSub, one_pow, mul_one]
  have hsum_add :
      (∑ k ∈ Finset.Icc 1 m, (2 * m).choose k * (k - 1)) +
        ∑ k ∈ Finset.Icc 1 m, (2 * m).choose k =
      ∑ k ∈ Finset.Icc 1 m, (2 * m).choose k * k := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hrew : k - 1 + 1 = k := by omega
    calc (2 * m).choose k * (k - 1) + (2 * m).choose k
        = (2 * m).choose k * (k - 1 + 1) := by ring
      _ = (2 * m).choose k * k := by rw [hrew]
  have hle_pow : ∑ k ∈ Finset.Icc 1 m, (2 * m).choose k ≤ 2 ^ (2 * m) := by
    have hsub : Finset.Icc 1 m ⊆ Finset.range (2 * m + 1) := by
      intro k hk
      simp only [Finset.mem_Icc] at hk
      simp only [Finset.mem_range]
      omega
    calc ∑ k ∈ Finset.Icc 1 m, (2 * m).choose k
        ≤ ∑ k ∈ Finset.range (2 * m + 1), (2 * m).choose k :=
          Finset.sum_le_sum_of_subset hsub
      _ = 2 ^ (2 * m) := Nat.sum_range_choose (2 * m)
  have hpow2 : 2 ^ (2 * m) = 2 * 2 ^ (2 * m - 1) := by
    have h1 : 2 * m = (2 * m - 1) + 1 := by omega
    conv_lhs => rw [h1, pow_succ']
  have hdiff : (m - 2) * 2 ^ (2 * m - 1) ≤ ∑ k ∈ Finset.Icc 1 m, (2 * m).choose k * (k - 1) := by
    rw [sum_Icc_mul_choose_even m hm1] at hsum_add
    rw [hpow2] at hle_pow
    have hsub_mul : (m - 2) * 2 ^ (2 * m - 1) + 2 * 2 ^ (2 * m - 1) = m * 2 ^ (2 * m - 1) := by
      have : (m - 2) + 2 = m := by omega
      calc (m - 2) * 2 ^ (2 * m - 1) + 2 * 2 ^ (2 * m - 1)
          = ((m - 2) + 2) * 2 ^ (2 * m - 1) := by ring
        _ = m * 2 ^ (2 * m - 1) := by rw [this]
    omega
  calc m * (m - 2) * 2 ^ (2 * m)
      = 2 * m * ((m - 2) * 2 ^ (2 * m - 1)) := by rw [hpow2]; ring
    _ ≤ 2 * m * ∑ k ∈ Finset.Icc 1 m, (2 * m).choose k * (k - 1) :=
        Nat.mul_le_mul_left _ hdiff

/-- Disproof of Theorem 3 (`complexity_thm`) at `q = 2` (asymptotic failure): over the binary field
`𝔽_2`, `algMultCount n 2` is NOT `O(algComplexityBound n 2)` as `n → ∞`, because
`algMultCount (2m) 2 = Ω(m^2 2^(2m))` whereas `algComplexityBound (2m) 2 = O(m^(3/2) 2^(2m))`. -/
theorem not_algMultCount_isBigO_q2 :
    ¬ ((fun n : ℕ ↦ (algMultCount n 2 : ℝ)) =O[atTop] (fun n : ℕ ↦ algComplexityBound n 2)) := by
  intro hO
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨C, hEv⟩ := hO
  rw [Filter.eventually_atTop] at hEv
  obtain ⟨N, hN⟩ := hEv
  set K : ℕ := max (max N 4) (Nat.ceil (4 * max C 0) + 4)
  set m : ℕ := K ^ 2
  have hK4 : 4 ≤ K := le_trans (le_max_right N 4) (le_max_left _ _)
  have hm_def : m = K ^ 2 := rfl
  have hm2 : 2 ≤ m := by rw [hm_def]; nlinarith
  have h2mN : N ≤ 2 * m := by
    have hNK : N ≤ K := le_trans (le_max_left N 4) (le_max_left _ _)
    rw [hm_def]
    nlinarith
  have hbound := hN (2 * m) h2mN
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (le_of_lt (algComplexityBound_pos (2 * m) 2))] at hbound
  have hC0 : 0 ≤ C := by
    have hpos := algComplexityBound_pos (2 * m) 2
    have hnn : (0 : ℝ) ≤ algMultCount (2 * m) 2 := Nat.cast_nonneg _
    by_contra hlt
    push Not at hlt
    have : C * algComplexityBound (2 * m) 2 < 0 := mul_neg_of_neg_of_pos hlt hpos
    linarith
  have hlow_nat : 2 * (m * (m - 2) * 2 ^ (2 * m)) ≤ algMultCount (2 * m) 2 := by
    rw [algMultCount_eq_two_mul_specialAlgMultCount]
    exact Nat.mul_le_mul_left 2 (specialAlgMultCount_even_q2_lower m hm2)
  have hlow : (2 : ℝ) * (m : ℝ) * ((m : ℝ) - 2) * (2 : ℝ) ^ (2 * m) ≤ algMultCount (2 * m) 2 := by
    have hcast : ((2 * (m * (m - 2) * 2 ^ (2 * m)) : ℕ) : ℝ) ≤ (algMultCount (2 * m) 2 : ℝ) :=
      Nat.cast_le.mpr hlow_nat
    have hm_sub : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by
      rw [Nat.cast_sub hm2, Nat.cast_ofNat]
    simpa [hm_sub, mul_assoc] using hcast
  have hrhs_eq : algComplexityBound (2 * m) 2 = 8 * (m : ℝ) * (K : ℝ) * (2 : ℝ) ^ (2 * m) := by
    rw [algComplexityBound_eq_prod (by omega) le_rfl]
    have hq1 : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
    rw [hq1, Real.one_rpow, mul_one]
    have h2pos : (0 : ℝ) < 2 := by norm_num
    have h2mpos : (0 : ℝ) < (2 * m : ℕ) := Nat.cast_pos.mpr (by omega)
    have hpow1 : (2 : ℝ) ^ (((2 * m : ℕ) : ℝ) + 3 / 2) = (2 : ℝ) ^ (2 * m) * (2 * Real.sqrt 2) := by
      rw [Real.rpow_add h2pos, Real.rpow_natCast]
      have : (3 : ℝ) / 2 = 1 + 1 / 2 := by norm_num
      rw [this, Real.rpow_add h2pos, Real.rpow_one, Real.sqrt_eq_rpow]
    have hpow2 : ((2 * m : ℕ) : ℝ) ^ ((3 : ℝ) / 2) = 2 * (m : ℝ) * (Real.sqrt 2 * (K : ℝ)) := by
      have : (3 : ℝ) / 2 = 1 + 1 / 2 := by norm_num
      rw [this, Real.rpow_add h2mpos, Real.rpow_one, ← Real.sqrt_eq_rpow]
      have hcast2m : ((2 * m : ℕ) : ℝ) = 2 * ((K : ℝ) ^ 2) := by
        simp [m]
      rw [hcast2m, Real.sqrt_mul (by norm_num), Real.sqrt_sq (Nat.cast_nonneg K)]
      simp [m]
    rw [hpow1, hpow2]
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc (2 : ℝ) ^ (2 * m) * (2 * Real.sqrt 2) * (2 * (m : ℝ) * (Real.sqrt 2 * (K : ℝ)))
        = 4 * (Real.sqrt 2 * Real.sqrt 2) * (m : ℝ) * (K : ℝ) * (2 : ℝ) ^ (2 * m) := by ring
      _ = 8 * (m : ℝ) * (K : ℝ) * (2 : ℝ) ^ (2 * m) := by rw [hsq2]; ring
  rw [hrhs_eq] at hbound
  have hK_gt : 4 * C + 3 < (K : ℝ) := by
    have h1 : Nat.ceil (4 * max C 0) + 4 ≤ K := le_max_right _ _
    have h2 : (Nat.ceil (4 * max C 0) : ℝ) + 4 ≤ (K : ℝ) := by exact_mod_cast h1
    have h3 : 4 * max C 0 ≤ (Nat.ceil (4 * max C 0) : ℝ) := Nat.le_ceil _
    have h4 : max C 0 = C := max_eq_left hC0
    linarith
  have hm_eq : (m : ℝ) = (K : ℝ) ^ 2 := by simp [m]
  have hcontra : 4 * C * (K : ℝ) < (m : ℝ) - 2 := by
    rw [hm_eq]
    have hK4r : (4 : ℝ) ≤ K := by exact_mod_cast hK4
    nlinarith
  have hpos_fac : (0 : ℝ) < 2 * (m : ℝ) * (2 : ℝ) ^ (2 * m) := by positivity
  have hgt : C * (8 * (m : ℝ) * (K : ℝ) * (2 : ℝ) ^ (2 * m)) <
      2 * (m : ℝ) * ((m : ℝ) - 2) * (2 : ℝ) ^ (2 * m) := by
    have h1 : C * (8 * (m : ℝ) * (K : ℝ) * (2 : ℝ) ^ (2 * m)) =
        (4 * C * (K : ℝ)) * (2 * (m : ℝ) * (2 : ℝ) ^ (2 * m)) := by ring
    have h2 : 2 * (m : ℝ) * ((m : ℝ) - 2) * (2 : ℝ) ^ (2 * m) =
        ((m : ℝ) - 2) * (2 * (m : ℝ) * (2 : ℝ) ^ (2 * m)) := by ring
    rw [h1, h2]
    exact mul_lt_mul_of_pos_right hcontra hpos_fac
  linarith

/-- Disproof of Subsection 4.1 Theorem (`main.tex:637-640`) at `q = 2` (asymptotic failure):
`specialAlgMultCount n 2` is NOT `O(specialAlgComplexityBound n 2)` as `n → ∞`. -/
theorem not_specialAlgMultCount_isBigO_q2 :
    ¬ ((fun n : ℕ ↦ (specialAlgMultCount n 2 : ℝ)) =O[atTop]
        (fun n : ℕ ↦ specialAlgComplexityBound n 2)) := by
  intro hO
  apply not_algMultCount_isBigO_q2
  have hscale := hO.const_mul_left (2 : ℝ)
  have hfun1 : (fun n : ℕ ↦ (2 : ℝ) * (specialAlgMultCount n 2 : ℝ)) =
      (fun n : ℕ ↦ (algMultCount n 2 : ℝ)) := by
    funext n
    rw [algMultCount_eq_two_mul_specialAlgMultCount]
    push_cast
    rfl
  have hfun2 : (fun n : ℕ ↦ specialAlgComplexityBound n 2) =
      (fun n : ℕ ↦ ((1 : ℝ) / 2) * algComplexityBound n 2) := by
    funext n
    rw [specialAlgComplexityBound_eq_half]
    ring
  rw [hfun1, hfun2] at hscale
  exact hscale.of_const_mul_right

private lemma algMultCount_29_2_val : algMultCount 29 2 = 239424614626 := by
  have c1 : (29 : ℕ).choose 1 = 29 := Nat.choose_one_right 29
  have step : ∀ k, (29 : ℕ).choose (k + 1) * (k + 1) = (29 : ℕ).choose k * (29 - k) :=
    Nat.choose_succ_right_eq 29
  have c2 : (29 : ℕ).choose 2 = 406 := by have := step 1; rw [c1] at this; norm_num at this; omega
  have c3 : (29 : ℕ).choose 3 = 3654 := by have := step 2; rw [c2] at this; norm_num at this; omega
  have c4 : (29 : ℕ).choose 4 = 23751 := by have := step 3; rw [c3] at this; norm_num at this; omega
  have c5 : (29 : ℕ).choose 5 = 118755 := by
    have := step 4; rw [c4] at this; norm_num at this; omega
  have c6 : (29 : ℕ).choose 6 = 475020 := by
    have := step 5; rw [c5] at this; norm_num at this; omega
  have c7 : (29 : ℕ).choose 7 = 1560780 := by
    have := step 6; rw [c6] at this; norm_num at this; omega
  have c8 : (29 : ℕ).choose 8 = 4292145 := by
    have := step 7; rw [c7] at this; norm_num at this; omega
  have c9 : (29 : ℕ).choose 9 = 10015005 := by
    have := step 8; rw [c8] at this; norm_num at this; omega
  have c10 : (29 : ℕ).choose 10 = 20030010 := by
    have := step 9; rw [c9] at this; norm_num at this; omega
  have c11 : (29 : ℕ).choose 11 = 34597290 := by
    have := step 10; rw [c10] at this; norm_num at this; omega
  have c12 : (29 : ℕ).choose 12 = 51895935 := by
    have := step 11; rw [c11] at this; norm_num at this; omega
  have c13 : (29 : ℕ).choose 13 = 67863915 := by
    have := step 12; rw [c12] at this; norm_num at this; omega
  have c14 : (29 : ℕ).choose 14 = 77558760 := by
    have := step 13; rw [c13] at this; norm_num at this; omega
  have c15 : (29 : ℕ).choose 15 = 77558760 := by
    have := step 14; rw [c14] at this; norm_num at this; omega
  unfold algMultCount
  have hIcc : Finset.Icc 1 ((29 + 1) / 2) =
      {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15} := by decide
  rw [hIcc]
  simp [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15]

/-- Concrete pointwise counterexample to Theorem 3 (`complexity_thm`) at `n = 29, q = 2`:
`algComplexityBound 29 2 < algMultCount 29 2`. -/
theorem algComplexityBound_lt_algMultCount_29_2 :
    algComplexityBound 29 2 < (algMultCount 29 2 : ℝ) := by
  rw [algComplexityBound_eq_prod (by omega) le_rfl, algMultCount_29_2_val]
  have hq1 : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
  rw [hq1, Real.one_rpow, mul_one]
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have h29pos : (0 : ℝ) < 29 := by norm_num
  have h1 : (2 : ℝ) ^ ((29 : ℝ) + 3 / 2) = (2 : ℝ) ^ (30 : ℕ) * Real.sqrt 2 := by
    have : (29 : ℝ) + 3 / 2 = (30 : ℕ) + 1 / 2 := by norm_num
    rw [this, Real.rpow_add h2pos, Real.rpow_natCast, Real.sqrt_eq_rpow]
  have h2 : (29 : ℝ) ^ ((3 : ℝ) / 2) = 29 * Real.sqrt 29 := by
    have : (3 : ℝ) / 2 = 1 + 1 / 2 := by norm_num
    rw [this, Real.rpow_add h29pos, Real.rpow_one, Real.sqrt_eq_rpow]
  rw [Nat.cast_ofNat, h1, h2]
  have hsq : ((2 : ℝ) ^ (30 : ℕ) * Real.sqrt 2 * (29 * Real.sqrt 29)) ^ 2 <
      (239424614626 : ℝ) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq

/-- Concrete pointwise counterexample to Subsection 4.1 Theorem (`main.tex:637-640`) at
`n = 29, q = 2`: `specialAlgComplexityBound 29 2 < specialAlgMultCount 29 2`. -/
theorem specialAlgComplexityBound_lt_specialAlgMultCount_29_2 :
    specialAlgComplexityBound 29 2 < (specialAlgMultCount 29 2 : ℝ) := by
  have h := algComplexityBound_lt_algMultCount_29_2
  rw [algMultCount_eq_two_mul_specialAlgMultCount, Nat.cast_mul, Nat.cast_ofNat] at h
  rw [specialAlgComplexityBound_eq_half]
  linarith

/-- True binary-field (`q = 2`) upper bound: `algMultCount n 2 ≤ n^2 * 2^n` for all `n`. -/
theorem algMultCount_q2_le (n : ℕ) : algMultCount n 2 ≤ n ^ 2 * 2 ^ n := by
  unfold algMultCount
  simp only [Nat.reduceSub, one_pow, mul_one]
  have hsum :
      ∑ k ∈ Finset.Icc 1 ((n + 1) / 2), n.choose k * (k - 1) ≤ (n / 2) * 2 ^ n := by
    calc ∑ k ∈ Finset.Icc 1 ((n + 1) / 2), n.choose k * (k - 1)
        ≤ ∑ k ∈ Finset.Icc 1 ((n + 1) / 2), n.choose k * (n / 2) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkle : k ≤ (n + 1) / 2 := (Finset.mem_Icc.mp hk).2
          exact Nat.mul_le_mul_left _ (by omega)
      _ = (∑ k ∈ Finset.Icc 1 ((n + 1) / 2), n.choose k) * (n / 2) := by
          rw [← Finset.sum_mul]
      _ ≤ 2 ^ n * (n / 2) := by
          refine Nat.mul_le_mul_right _ ?_
          have hsub : Finset.Icc 1 ((n + 1) / 2) ⊆ Finset.range (n + 1) := by
            intro k hk
            simp only [Finset.mem_Icc] at hk
            simp only [Finset.mem_range]
            omega
          calc ∑ k ∈ Finset.Icc 1 ((n + 1) / 2), n.choose k
              ≤ ∑ k ∈ Finset.range (n + 1), n.choose k := Finset.sum_le_sum_of_subset hsub
            _ = 2 ^ n := Nat.sum_range_choose n
      _ = (n / 2) * 2 ^ n := mul_comm _ _
  calc 2 * n * ∑ k ∈ Finset.Icc 1 ((n + 1) / 2), n.choose k * (k - 1)
      ≤ 2 * n * ((n / 2) * 2 ^ n) := Nat.mul_le_mul_left _ hsum
    _ = (2 * (n / 2)) * n * 2 ^ n := by ring
    _ ≤ n * n * 2 ^ n := by
        refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_div_le n 2))
    _ = n ^ 2 * 2 ^ n := by ring

end BinaryFieldDisproofs

section TheoremFour

/-- Exponent gap `f(n, q)` from the proof of Theorem 4 (`thm:4.3`, `main.tex:601`):
difference between the base-2 exponent of the exhaustive complexity `n^2 q^n` and the base-2
exponent of Theorem 3's upper bound for Algorithm 1. -/
noncomputable def complexityGap (n q : ℝ) : ℝ :=
  (n * Real.logb 2 q + 2 * Real.logb 2 n) -
    (n + 3 / 2 + (n - 1) / 2 * Real.logb 2 (q - 1) + 3 / 2 * Real.logb 2 n)

/-- Algebraic rewrite of `complexityGap n q` (`main.tex:603`). -/
theorem complexityGap_eq {n q : ℝ} (hq : 1 < q) :
    complexityGap n q =
      (n - 1) / 2 * Real.logb 2 (q / (q - 1)) + (n + 1) / 2 * Real.logb 2 q -
        (n + 3 / 2) + 1 / 2 * Real.logb 2 n := by
  have hq0 : q ≠ 0 := by linarith
  have hq1 : q - 1 ≠ 0 := by linarith
  unfold complexityGap
  rw [Real.logb_div hq0 hq1]
  ring

private lemma complexityGap_eq_grouped {n q : ℝ} (hq : 1 < q) :
    complexityGap n q =
      (n - 1) / 2 * Real.logb 2 (q ^ 2 / (q - 1)) + Real.logb 2 q -
        (n + 3 / 2) + 1 / 2 * Real.logb 2 n := by
  rw [complexityGap_eq hq]
  have hq0 : q ≠ 0 := by linarith
  have hq1 : q - 1 ≠ 0 := by linarith
  have hdiv : Real.logb 2 (q ^ 2 / (q - 1)) = Real.logb 2 (q / (q - 1)) + Real.logb 2 q := by
    have hmul : q ^ 2 / (q - 1) = (q / (q - 1)) * q := by field_simp
    rw [hmul, Real.logb_mul (div_ne_zero hq0 hq1) hq0]
  rw [hdiv]
  ring

private lemma logb_two_sq_div_sub_one_ge_two {q : ℝ} (hq : 1 < q) :
    2 ≤ Real.logb 2 (q ^ 2 / (q - 1)) := by
  have hq1 : 0 < q - 1 := by linarith
  have h4 : (4 : ℝ) ≤ q ^ 2 / (q - 1) := by
    rw [le_div_iff₀ hq1]
    nlinarith [sq_nonneg (q - 2)]
  have hlog4 : Real.logb 2 4 = 2 := by
    have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [this, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    ring
  calc (2 : ℝ) = Real.logb 2 4 := hlog4.symm
    _ ≤ Real.logb 2 (q ^ 2 / (q - 1)) :=
      Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) h4

/-- Theorem 4 monotonicity in `n` (`main.tex:606`): for every `q > 1`, `n ↦ complexityGap n q` is
strictly increasing on `(0, ∞)`. -/
theorem complexityGap_strictMono_n {q n₁ n₂ : ℝ} (hq : 1 < q) (hn₁ : 0 < n₁) (h : n₁ < n₂) :
    complexityGap n₁ q < complexityGap n₂ q := by
  rw [complexityGap_eq_grouped hq, complexityGap_eq_grouped hq]
  have hcoef : 0 ≤ Real.logb 2 (q ^ 2 / (q - 1)) / 2 - 1 := by
    have := logb_two_sq_div_sub_one_ge_two hq
    linarith
  have hlog : Real.logb 2 n₁ < Real.logb 2 n₂ :=
    Real.logb_lt_logb (by norm_num) hn₁ h
  have hdiff :
      ((n₂ - 1) / 2 * Real.logb 2 (q ^ 2 / (q - 1)) + Real.logb 2 q -
          (n₂ + 3 / 2) + 1 / 2 * Real.logb 2 n₂) -
      ((n₁ - 1) / 2 * Real.logb 2 (q ^ 2 / (q - 1)) + Real.logb 2 q -
          (n₁ + 3 / 2) + 1 / 2 * Real.logb 2 n₁) =
      (n₂ - n₁) * (Real.logb 2 (q ^ 2 / (q - 1)) / 2 - 1) +
        1 / 2 * (Real.logb 2 n₂ - Real.logb 2 n₁) := by ring
  have h1 : 0 ≤ (n₂ - n₁) * (Real.logb 2 (q ^ 2 / (q - 1)) / 2 - 1) :=
    mul_nonneg (by linarith) hcoef
  linarith

/-- Theorem 4 monotonicity in `q` (`main.tex:606-613`): for every `n ≥ 1`, `q ↦ complexityGap n q`
is strictly increasing on `[2, ∞)`. -/
theorem complexityGap_strictMono_q {n q₁ q₂ : ℝ} (hn : 1 ≤ n) (hq₁ : 2 ≤ q₁) (h : q₁ < q₂) :
    complexityGap n q₁ < complexityGap n q₂ := by
  have hq₁1 : 1 < q₁ := by linarith
  have hq₂1 : 1 < q₂ := by linarith
  rw [complexityGap_eq_grouped hq₁1, complexityGap_eq_grouped hq₂1]
  have hlogq : Real.logb 2 q₁ < Real.logb 2 q₂ :=
    Real.logb_lt_logb (by norm_num) (by linarith) h
  have hfrac : q₁ ^ 2 / (q₁ - 1) < q₂ ^ 2 / (q₂ - 1) := by
    have h1 : 0 < q₁ - 1 := by linarith
    have h2 : 0 < q₂ - 1 := by linarith
    rw [div_lt_div_iff₀ h1 h2]
    have hfac : q₂ ^ 2 * (q₁ - 1) - q₁ ^ 2 * (q₂ - 1) = (q₂ - q₁) * (q₁ * q₂ - q₁ - q₂) := by ring
    have hpos : 0 < q₁ * q₂ - q₁ - q₂ := by nlinarith
    nlinarith
  have hlog_frac : Real.logb 2 (q₁ ^ 2 / (q₁ - 1)) < Real.logb 2 (q₂ ^ 2 / (q₂ - 1)) :=
    Real.logb_lt_logb (by norm_num) (div_pos (by positivity) (by linarith)) hfrac
  have hterm :
      (n - 1) / 2 * Real.logb 2 (q₁ ^ 2 / (q₁ - 1)) ≤
        (n - 1) / 2 * Real.logb 2 (q₂ ^ 2 / (q₂ - 1)) :=
    mul_le_mul_of_nonneg_left (le_of_lt hlog_frac) (by linarith)
  linarith

/-- Partial derivative of `complexityGap n q` with respect to `q` (`main.tex:610-611`, retaining
the exact positive factor `1 / log 2` from differentiating `log_2`). -/
theorem hasDerivAt_complexityGap_q {n q : ℝ} (hq : 1 < q) :
    HasDerivAt (fun x ↦ complexityGap n x)
      (((n - 1) / (2 * q) * (1 - 1 / (q - 1)) + 1 / q) / Real.log 2) q := by
  have hq0 : q ≠ 0 := by linarith
  have hq1 : q - 1 ≠ 0 := by linarith
  have hlog2 : Real.log 2 ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  have hd_logq : HasDerivAt (fun x ↦ Real.logb 2 x) (q⁻¹ / Real.log 2) q := by
    simpa [Real.logb] using (Real.hasDerivAt_log hq0).div_const (Real.log 2)
  have hd_logqm1 : HasDerivAt (fun x ↦ Real.logb 2 (x - 1)) ((q - 1)⁻¹ / Real.log 2) q := by
    have hsub : HasDerivAt (fun x : ℝ ↦ x - 1) 1 q := (hasDerivAt_id q).sub_const 1
    have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (x - 1)) ((q - 1)⁻¹ * 1) q := by
      simpa [Function.comp_def] using (Real.hasDerivAt_log hq1).comp q hsub
    simpa [Real.logb] using hlog.div_const (Real.log 2)
  have h1 : HasDerivAt (fun x ↦ n * Real.logb 2 x + 2 * Real.logb 2 n)
      (n * (q⁻¹ / Real.log 2)) q :=
    (hd_logq.const_mul n).add_const _
  have h2 : HasDerivAt
      (fun x ↦ n + 3 / 2 + (n - 1) / 2 * Real.logb 2 (x - 1) + 3 / 2 * Real.logb 2 n)
      ((n - 1) / 2 * ((q - 1)⁻¹ / Real.log 2)) q := by
    have ha := (hd_logqm1.const_mul ((n - 1) / 2)).const_add (n + 3 / 2)
    simpa [add_assoc] using ha.add_const (3 / 2 * Real.logb 2 n)
  have hsub := h1.sub h2
  have hval :
      n * (q⁻¹ / Real.log 2) - (n - 1) / 2 * ((q - 1)⁻¹ / Real.log 2) =
        ((n - 1) / (2 * q) * (1 - 1 / (q - 1)) + 1 / q) / Real.log 2 := by
    field_simp [hq0, hq1, hlog2]
    ring
  rw [← hval]
  exact hsub

/-- Value of `complexityGap` at `(4, 4)` (`main.tex:614`):
`f(4, 4) = (3/2) log_2(4/3) + 1/2 > 0`. -/
theorem complexityGap_four_four_eq :
    complexityGap 4 4 = 3 / 2 * Real.logb 2 (4 / 3) + 1 / 2 := by
  rw [complexityGap_eq (by norm_num : (1 : ℝ) < 4)]
  have hlog4 : Real.logb 2 4 = 2 := by
    have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [this, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    ring
  have h43 : (4 : ℝ) / (4 - 1) = 4 / 3 := by norm_num
  rw [h43, hlog4]
  ring

/-- Positivity of `complexityGap` at `(4, 4)` (`main.tex:614`). -/
theorem complexityGap_four_four_pos : 0 < complexityGap 4 4 := by
  rw [complexityGap_four_four_eq]
  have hlog_pos : 0 < Real.logb 2 (4 / 3) :=
    Real.logb_pos (by norm_num) (by norm_num)
  linarith

/-- Theorem 4 (`thm:4.3`, `main.tex:615`): `f(n, q) > 0` for all real `n ≥ 4` and `q ≥ 4`. -/
theorem complexityGap_pos {n q : ℝ} (hn : 4 ≤ n) (hq : 4 ≤ q) :
    0 < complexityGap n q := by
  have h1 : complexityGap 4 4 ≤ complexityGap n 4 := by
    rcases eq_or_lt_of_le hn with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (complexityGap_strictMono_n (by norm_num) (by norm_num) hlt)
  have h2 : complexityGap n 4 ≤ complexityGap n q := by
    rcases eq_or_lt_of_le hq with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (complexityGap_strictMono_q (by linarith) (by norm_num) hlt)
  linarith [complexityGap_four_four_pos]

/-- Theorem 4 (`thm:4.3`, explicit comparison of upper bounds): for all integers `n ≥ 4` and
`q ≥ 4`, `algComplexityBound n q < n^2 * q^n`. -/
theorem algComplexityBound_lt_naiveBound {n q : ℕ} (hn : 4 ≤ n) (hq : 4 ≤ q) :
    algComplexityBound n q < (n : ℝ) ^ 2 * (q : ℝ) ^ n := by
  have hgap := complexityGap_pos (show (4 : ℝ) ≤ n by exact_mod_cast hn)
    (show (4 : ℝ) ≤ q by exact_mod_cast hq)
  unfold complexityGap at hgap
  have hlt_exp :
      (n : ℝ) + 3 / 2 + ((n : ℝ) - 1) / 2 * Real.logb 2 ((q : ℝ) - 1) +
        3 / 2 * Real.logb 2 (n : ℝ) <
      (n : ℝ) * Real.logb 2 (q : ℝ) + 2 * Real.logb 2 (n : ℝ) := by linarith
  have hrhs :
      (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 (q : ℝ) + 2 * Real.logb 2 (n : ℝ)) =
        (n : ℝ) ^ 2 * (q : ℝ) ^ n := by
    have h2pos : (0 : ℝ) < 2 := by norm_num
    have h2ne : (2 : ℝ) ≠ 1 := by norm_num
    have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [Real.rpow_add h2pos]
    have hq_t : (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 (q : ℝ)) = (q : ℝ) ^ n := by
      rw [mul_comm, Real.rpow_mul (le_of_lt h2pos), Real.rpow_logb h2pos h2ne hqpos,
        Real.rpow_natCast]
    have hn_t : (2 : ℝ) ^ ((2 : ℝ) * Real.logb 2 (n : ℝ)) = (n : ℝ) ^ 2 := by
      rw [mul_comm, Real.rpow_mul (le_of_lt h2pos), Real.rpow_logb h2pos h2ne hnpos]
      norm_cast
    rw [hq_t, hn_t, mul_comm]
  rw [← hrhs]
  unfold algComplexityBound
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt_exp

/-- Theorem 4 (`thm:4.3`, direct multiplication-count comparison): for all integers `n ≥ 4` and
`q ≥ 4`, Algorithm 1 requires strictly fewer multiplications than the exhaustive approach
(`algMultCount n q < naiveMultCount n q`). -/
theorem algMultCount_lt_naiveMultCount_of_four_le {n q : ℕ} (hn : 4 ≤ n) (hq : 4 ≤ q) :
    algMultCount n q < naiveMultCount n q := by
  have h1 : (algMultCount n q : ℝ) < algComplexityBound n q :=
    algMultCount_lt_algComplexityBound (by omega) (by omega)
  have h2 : algComplexityBound n q < (n : ℝ) ^ 2 * (q : ℝ) ^ n :=
    algComplexityBound_lt_naiveBound hn hq
  -- Note: `n^2 * q^n - n^2 = naiveMultCount n q`; check `algComplexityBound n q ≤ naiveMultCount`
  have hratio : algComplexityBound n q * 2 < (n : ℝ) ^ 2 * (q : ℝ) ^ n := by
    have hgap := complexityGap_pos (show (4 : ℝ) ≤ n by exact_mod_cast hn)
      (show (4 : ℝ) ≤ q by exact_mod_cast hq)
    -- At `(4, 4)`, `f(4, 4) = 3/2 * logb 2 (4/3) + 1/2 > 1` because `(4/3)^3 = 64/27 > 2`!
    have h44_gt1 : 1 < complexityGap 4 4 := by
      rw [complexityGap_four_four_eq]
      have hlog : (1 : ℝ) / 3 < Real.logb 2 (4 / 3) := by
        have hpow : (2 : ℝ) < (4 / 3 : ℝ) ^ (3 : ℕ) := by norm_num
        have hlt := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num) hpow
        rw [Real.logb_self_eq_one (by norm_num), Real.logb_pow] at hlt
        push_cast at hlt
        linarith
      linarith
    have hgap1 : 1 < complexityGap n q := by
      have hm1 : complexityGap 4 4 ≤ complexityGap n 4 := by
        rcases eq_or_lt_of_le (show (4 : ℝ) ≤ n by exact_mod_cast hn) with hEq | hlt
        · rw [hEq]
        · exact le_of_lt (complexityGap_strictMono_n (by norm_num) (by norm_num) hlt)
      have hm2 : complexityGap n 4 ≤ complexityGap n q := by
        rcases eq_or_lt_of_le (show (4 : ℝ) ≤ q by exact_mod_cast hq) with hEq | hlt
        · rw [hEq]
        · exact le_of_lt (complexityGap_strictMono_q (by exact_mod_cast (by omega : 1 ≤ n))
            (by norm_num) hlt)
      linarith
    unfold complexityGap at hgap1
    have hexp :
        ((n : ℝ) + 3 / 2 + ((n : ℝ) - 1) / 2 * Real.logb 2 ((q : ℝ) - 1) +
          3 / 2 * Real.logb 2 (n : ℝ)) + 1 <
        (n : ℝ) * Real.logb 2 (q : ℝ) + 2 * Real.logb 2 (n : ℝ) := by linarith
    have hrhs :
        (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 (q : ℝ) + 2 * Real.logb 2 (n : ℝ)) =
          (n : ℝ) ^ 2 * (q : ℝ) ^ n := by
      have h2pos : (0 : ℝ) < 2 := by norm_num
      have h2ne : (2 : ℝ) ≠ 1 := by norm_num
      have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
      have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      rw [Real.rpow_add h2pos]
      have hq_t : (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 (q : ℝ)) = (q : ℝ) ^ n := by
        rw [mul_comm, Real.rpow_mul (le_of_lt h2pos), Real.rpow_logb h2pos h2ne hqpos,
          Real.rpow_natCast]
      have hn_t : (2 : ℝ) ^ ((2 : ℝ) * Real.logb 2 (n : ℝ)) = (n : ℝ) ^ 2 := by
        rw [mul_comm, Real.rpow_mul (le_of_lt h2pos), Real.rpow_logb h2pos h2ne hnpos]
        norm_cast
      rw [hq_t, hn_t, mul_comm]
    have hlhs :
        (2 : ℝ) ^ (((n : ℝ) + 3 / 2 + ((n : ℝ) - 1) / 2 * Real.logb 2 ((q : ℝ) - 1) +
          3 / 2 * Real.logb 2 (n : ℝ)) + 1) = algComplexityBound n q * 2 := by
      unfold algComplexityBound
      rw [Real.rpow_add (by norm_num), Real.rpow_one]
    rw [← hlhs, ← hrhs]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp
  have hqn : 2 ≤ q ^ n := by
    have h4n : 4 ^ 4 ≤ q ^ n :=
      le_trans (Nat.pow_le_pow_left hq 4) (Nat.pow_le_pow_right (by omega) hn)
    omega
  have hnaive : ((n : ℝ) ^ 2 * (q : ℝ) ^ n) / 2 ≤ (naiveMultCount n q : ℝ) := by
    unfold naiveMultCount
    have hsub : ((q ^ n - 1 : ℕ) : ℝ) = (q : ℝ) ^ n - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ q ^ n), Nat.cast_pow, Nat.cast_one]
    rw [Nat.cast_mul, Nat.cast_pow, hsub]
    have hqn_r : (2 : ℝ) ≤ (q : ℝ) ^ n := by exact_mod_cast hqn
    nlinarith [sq_nonneg (n : ℝ)]
  have hreal : (algMultCount n q : ℝ) < (naiveMultCount n q : ℝ) := by linarith
  exact_mod_cast hreal

/-- Theorem 4 (`thm:4.3`, asymptotic form): for every fixed `q ≥ 4`, Theorem 3's upper bound for
Algorithm 1 is strictly asymptotically smaller (`=o[atTop]`) than `n^2 * q^n` as `n → ∞`. -/
theorem algComplexityBound_isLittleO_naive {q : ℕ} (hq : 4 ≤ q) :
    (fun n : ℕ ↦ algComplexityBound n q) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2 * (q : ℝ) ^ n) := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · have hbase_lt : (2 * Real.sqrt ((q : ℝ) - 1)) / (q : ℝ) < 1 := by
      have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
      rw [div_lt_one hqpos]
      have hqr : (4 : ℝ) ≤ q := by exact_mod_cast hq
      have hsq : (2 * Real.sqrt ((q : ℝ) - 1)) ^ 2 < (q : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by linarith)]
        nlinarith
      nlinarith [Real.sqrt_nonneg ((q : ℝ) - 1)]
    have hbase_nn : 0 ≤ (2 * Real.sqrt ((q : ℝ) - 1)) / (q : ℝ) := by
      have : (4 : ℝ) ≤ q := by exact_mod_cast hq
      positivity
    have hdom_tendsto :
        Tendsto (fun n : ℕ ↦ (2 * Real.sqrt 2 / Real.sqrt ((q : ℝ) - 1)) *
          ((2 * Real.sqrt ((q : ℝ) - 1)) / (q : ℝ)) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hbase_nn hbase_lt).const_mul
        (2 * Real.sqrt 2 / Real.sqrt ((q : ℝ) - 1))
    refine squeeze_zero' ?_ ?_ hdom_tendsto
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      exact div_nonneg (le_of_lt (algComplexityBound_pos n q)) (by positivity)
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      rw [algComplexityBound_eq_prod hn (by omega)]
      have h2pos : (0 : ℝ) < 2 := by norm_num
      have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hq1pos : (0 : ℝ) < (q : ℝ) - 1 := by
        have : (4 : ℝ) ≤ q := by exact_mod_cast hq
        linarith
      have h2_rpow : (2 : ℝ) ^ ((n : ℝ) + 3 / 2) = (2 : ℝ) ^ n * (2 * Real.sqrt 2) := by
        rw [Real.rpow_add h2pos, Real.rpow_natCast]
        have : (3 : ℝ) / 2 = 1 + 1 / 2 := by norm_num
        rw [this, Real.rpow_add h2pos, Real.rpow_one, Real.sqrt_eq_rpow]
      have hn_rpow : (n : ℝ) ^ ((3 : ℝ) / 2) ≤ (n : ℝ) ^ 2 := by
        have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have hle : (n : ℝ) ^ ((3 : ℝ) / 2) ≤ (n : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
        simpa using hle
      have hq_rpow :
          ((q : ℝ) - 1) ^ (((n : ℝ) - 1) / 2) =
            (Real.sqrt ((q : ℝ) - 1)) ^ n / Real.sqrt ((q : ℝ) - 1) := by
        have hexp : ((n : ℝ) - 1) / 2 = (1 / 2) * (n : ℝ) - 1 / 2 := by ring
        rw [hexp, Real.rpow_sub hq1pos, Real.rpow_mul (le_of_lt hq1pos),
          ← Real.sqrt_eq_rpow, Real.rpow_natCast]
      rw [h2_rpow, hq_rpow]
      have hqpos : (0 : ℝ) < (q : ℝ) ^ n := by positivity
      calc (2 : ℝ) ^ n * (2 * Real.sqrt 2) * (n : ℝ) ^ ((3 : ℝ) / 2) *
            ((Real.sqrt ((q : ℝ) - 1)) ^ n / Real.sqrt ((q : ℝ) - 1)) /
            ((n : ℝ) ^ 2 * (q : ℝ) ^ n)
          ≤ (2 : ℝ) ^ n * (2 * Real.sqrt 2) * (n : ℝ) ^ 2 *
              ((Real.sqrt ((q : ℝ) - 1)) ^ n / Real.sqrt ((q : ℝ) - 1)) /
              ((n : ℝ) ^ 2 * (q : ℝ) ^ n) := by
            gcongr
        _ = (2 * Real.sqrt 2 / Real.sqrt ((q : ℝ) - 1)) *
              ((2 * Real.sqrt ((q : ℝ) - 1)) / (q : ℝ)) ^ n := by
            rw [div_pow, mul_pow]
            have hn2 : (n : ℝ) ^ 2 ≠ 0 := by positivity
            field_simp [hn2]
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn h0
    exfalso
    have hpos : (0 : ℝ) < (n : ℝ) ^ 2 * (q : ℝ) ^ n := by positivity
    linarith

end TheoremFour

end Papers.arxiv_2405_07007
