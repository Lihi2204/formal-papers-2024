module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Dallot, Maciej Pacut, Marcin
   Bienkowski, Darya Melnyk, Stefan Schmid, "Learning Minimum Linear Arrangement of Cliques and
   Lines", arXiv:2405.15963, https://arxiv.org/abs/2405.15963. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.NumberTheory.Harmonic.Defs

import CslibFrontier.Foundations.NumberTheory.Harmonic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Auxiliary Algebraic and Harmonic Inequalities

This module formalizes the auxiliary algebraic and harmonic-sum lemmas used in Sections 3 and 4 of
Julien Dallot, Maciej Pacut, Marcin Bienkowski, Darya Melnyk, and Stefan Schmid,
*Learning Minimum Linear Arrangement of Cliques and Lines* (`arXiv:2405.15963`), together with
exact counterexamples and sharp repairs for two source-statement edge cases.

## Main results

* `harm_sum_for_moving_costs` (`lem:harm_sum_for_moving_costs`):
  `∑ i, s_i / (∑_{j ≤ i} s_j) ≤ H_S`, and the sharper tail form
  `harm_sum_for_moving_costs_tail`.
* `to_shorten_equations` (`lem:to_shorten_equations`):
  expectation of a linear combination of independent Bernoulli variables.
* `generic_cost_up_counterexample`, `generic_cost_up` (`lem:generic_cost_up`):
  counterexample showing nonnegativity `0 ≤ a_i` is necessary, the repaired inequality under
  `0 ≤ a_i`, and the correlation-free `pointwise_cross_product_le`.
* `harm_sum_reversing_first_counterexample`, `harm_sum_reversing_second_counterexample`,
  `harm_sum_for_reversing_costs_first`, `harm_sum_for_reversing_costs_second`
  (`lem:harm_sum_for_reversing_costs`): counterexamples for the literal boundary indices and the
  sharp repaired harmonic inequalities.
* `rearranging_merge_coeff_le`, `pair_total_coeff_le`: sharp harmonic bounds yielding the
  `4 (H_n - 1) ≤ 4 ln n` and `8 H_n` / `8 ln n` cost inequalities.
-/

public section

namespace Papers.arxiv_2405_15963

/-! ### Harmonic sum lemmas (`lem:harm_sum_for_moving_costs`) -/

/-- For all `n`, `H_n - 1 ≤ ln n` (for `n = 0`, `0 - 1 ≤ 0`). -/
theorem harmonic_sub_one_le_log (n : ℕ) :
    (harmonic n : ℝ) - 1 ≤ Real.log (n : ℝ) := by
  have h := harmonic_le_one_add_log n
  linarith

/-- Single step bound: for `a ≤ b` with `0 < b`, `(b - a) / b ≤ H_b - H_a` in `ℝ`. -/
theorem sub_div_le_harmonic_sub_real {a b : ℕ} (hab : a ≤ b) :
    ((b - a : ℕ) : ℝ) / (b : ℝ) ≤ (harmonic b : ℝ) - (harmonic a : ℝ) := by
  have hq : ((b : ℚ) - (a : ℚ)) / (b : ℚ) ≤ harmonic b - harmonic a :=
    sub_div_le_harmonic_sub hab
  have hr : (((b : ℚ) - (a : ℚ)) / (b : ℚ) : ℝ) ≤ ((harmonic b - harmonic a : ℚ) : ℝ) := by
    exact_mod_cast hq
  rw [Nat.cast_sub hab]
  simpa only [Rat.cast_div, Rat.cast_sub, Rat.cast_natCast] using hr

/-- Telescoping tail form of `lem:harm_sum_for_moving_costs`: starting from an initial block of
size `s₀` and successively adding `s 0, ..., s (N - 1)`, the harmonic ratio sum is bounded by
`H_{s₀ + ∑ s} - H_{s₀}`. -/
theorem harm_sum_for_moving_costs_tail {N : ℕ} (s₀ : ℕ) (s : Fin N → ℕ) :
    (∑ i : Fin N,
      (s i : ℝ) / ((s₀ + ∑ j ∈ Finset.univ.filter (· ≤ i), s j : ℕ) : ℝ)) ≤
      (harmonic (s₀ + ∑ j : Fin N, s j) : ℝ) - (harmonic s₀ : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]
    have hinit :
        (∑ i : Fin N,
          (s i.castSucc : ℝ) /
            ((s₀ + ∑ j ∈ Finset.univ.filter (· ≤ i.castSucc), s j : ℕ) : ℝ)) =
        (∑ i : Fin N,
          (s i.castSucc : ℝ) /
            ((s₀ + ∑ j ∈ Finset.univ.filter (· ≤ i), s j.castSucc : ℕ) : ℝ)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 3
      refine Finset.sum_nbij'
        (fun j ↦ if h : j.val < N then ⟨j.val, h⟩ else ⟨0, by have := i.isLt; omega⟩)
        Fin.castSucc ?_ ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        have hjlt : j.val < N := by have := i.isLt; have : j.val ≤ i.val := hj; omega
        simp only [hjlt, ↓reduceDIte]
        exact hj
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact Fin.castSucc_le_castSucc_iff.mpr hj
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hjlt : j.val < N := by have := i.isLt; have : j.val ≤ i.val := hj; omega
        simp only [hjlt, ↓reduceDIte]
        exact Fin.ext rfl
      · intro j _
        simp only [Fin.val_castSucc, j.isLt, ↓reduceDIte, Fin.eta]
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hjlt : j.val < N := by have := i.isLt; have : j.val ≤ i.val := hj; omega
        simp only [hjlt, ↓reduceDIte]
        rfl
    have hlast_filter :
        (Finset.univ.filter (· ≤ Fin.last N) : Finset (Fin (N + 1))) = Finset.univ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_last]
    set S_prev : ℕ := s₀ + ∑ j : Fin N, s j.castSucc
    set S_all : ℕ := s₀ + ∑ j : Fin (N + 1), s j
    have hS_eq : S_all = S_prev + s (Fin.last N) := by
      simp only [S_all, S_prev, Fin.sum_univ_castSucc]; omega
    have hstep :
        (s (Fin.last N) : ℝ) / (S_all : ℝ) ≤ (harmonic S_all : ℝ) - (harmonic S_prev : ℝ) := by
      have hle : S_prev ≤ S_all := by omega
      have hsub : S_all - S_prev = s (Fin.last N) := by omega
      simpa only [hsub] using sub_div_le_harmonic_sub_real hle
    have hih := ih (fun j ↦ s j.castSucc)
    rw [hinit, hlast_filter]
    linarith

/-- **Lemma `lem:harm_sum_for_moving_costs` (`main.tex:550-558`)**: for strictly positive natural
numbers `s₁, ..., s_N` with total sum `S = ∑ s_i`,
`∑_{i=1}^N s_i / (∑_{j=1}^i s_j) ≤ H_S`. -/
theorem harm_sum_for_moving_costs {N : ℕ} (s : Fin N → ℕ) (_hs : ∀ i, 0 < s i) :
    (∑ i : Fin N, (s i : ℝ) / ((∑ j ∈ Finset.univ.filter (· ≤ i), s j : ℕ) : ℝ)) ≤
      (harmonic (∑ j : Fin N, s j) : ℝ) := by
  have h := harm_sum_for_moving_costs_tail 0 s
  simpa only [zero_add, harmonic_zero, Rat.cast_zero, sub_zero] using h

/-! ### Bernoulli product-sum identities (`lem:to_shorten_equations`, `lem:generic_cost_up`) -/

/-- Auxiliary: total probability identity
`∑_{t : Fin N → Bool} ∏ j, (if t j then b j else 1 - b j) = 1`. -/
theorem sum_bernoulli_prod {N : ℕ} (b : Fin N → ℝ) :
    (∑ t : Fin N → Bool, ∏ j : Fin N, if t j then b j else 1 - b j) = 1 := by
  have h := Fintype.prod_sum (fun (j : Fin N) (c : Bool) ↦ if c then b j else 1 - b j)
  rw [← h]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
  ring

/-- Auxiliary: marginal expectation of coordinate `i` under a product Bernoulli law equals `b i`. -/
theorem sum_bernoulli_coord {N : ℕ} (b : Fin N → ℝ) (i : Fin N) :
    (∑ t : Fin N → Bool, (if t i then (1 : ℝ) else 0) *
      ∏ j : Fin N, if t j then b j else 1 - b j) = b i := by
  let f : Fin N → Bool → ℝ := fun j c ↦
    if j = i then (if c then b j else 0) else (if c then b j else 1 - b j)
  have hprod : ∀ t : Fin N → Bool,
      (if t i then (1 : ℝ) else 0) * (∏ j : Fin N, if t j then b j else 1 - b j) =
        ∏ j : Fin N, f j (t j) := by
    intro t
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ f j (t j)) (Finset.mem_univ i)]
    have hrest :
        (∏ j ∈ Finset.univ.erase i, if t j then b j else 1 - b j) =
          ∏ j ∈ Finset.univ.erase i, f j (t j) := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      simp only [f, ite_eq_right (Finset.ne_of_mem_erase hj)]
    rw [← hrest, ← mul_assoc]
    simp only [f, ↓reduceIte]
    cases t i <;> simp
  simp_rw [hprod]
  rw [← Fintype.prod_sum f]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hrest : (∏ j ∈ Finset.univ.erase i, ∑ c : Bool, f j c) = 1 := by
    refine Finset.prod_eq_one fun j hj ↦ ?_
    simp only [f, ite_eq_right (Finset.ne_of_mem_erase hj), Fintype.sum_bool, ↓reduceIte,
      Bool.false_eq_true]
    ring
  rw [hrest, mul_one]
  simp only [f, ↓reduceIte, Fintype.sum_bool, Bool.false_eq_true, add_zero]

/-- **Lemma `lem:to_shorten_equations` (`main.tex:780-788`)**: for any real numbers
`a₁, ..., a_N` and `b₁, ..., b_N` (generalizing `b_i ∈ [0, 1]`),
`∑_{t ∈ {0,1}^N} (∑_i t_i a_i) ∏_j b_j^{t_j} (1 - b_j)^{1 - t_j} = ∑_i a_i b_i`. -/
theorem to_shorten_equations {N : ℕ} (a b : Fin N → ℝ) :
    (∑ t : Fin N → Bool, (∑ i : Fin N, if t i then a i else 0) *
      ∏ j : Fin N, if t j then b j else 1 - b j) =
      ∑ i : Fin N, a i * b i := by
  have h1 : ∀ t : Fin N → Bool,
      (∑ i : Fin N, if t i then a i else 0) * (∏ j : Fin N, if t j then b j else 1 - b j) =
        ∑ i : Fin N, a i * ((if t i then (1 : ℝ) else 0) *
          ∏ j : Fin N, if t j then b j else 1 - b j) := by
    intro t
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases t i <;> simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_sum, sum_bernoulli_coord]

/-- **Pointwise correlation-free cross-product bound**: for nonnegative reals `a₁, ..., a_N` and
any bit-vector `t : Fin N → Bool`,
`(∑_i (1 - t_i) a_i) (∑_i t_i a_i) ≤ ∑_i t_i a_i (A - a_i)` where `A = ∑_j a_j`. -/
theorem pointwise_cross_product_le {N : ℕ} {a : Fin N → ℝ} (ha : ∀ i, 0 ≤ a i)
    (t : Fin N → Bool) :
    (∑ i : Fin N, if !t i then a i else 0) * (∑ i : Fin N, if t i then a i else 0) ≤
      ∑ i : Fin N, (if t i then (1 : ℝ) else 0) * a i * ((∑ j : Fin N, a j) - a i) := by
  rw [mul_comm, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  cases hti : t i
  · simp
  · simp only [↓reduceIte, one_mul]
    refine mul_le_mul_of_nonneg_left ?_ (ha i)
    rw [← Finset.sum_erase_add Finset.univ a (Finset.mem_univ i), add_sub_cancel_right]
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ if !t j then a j else 0) (Finset.mem_univ i)]
    simp only [hti, Bool.not_true, Bool.false_eq_true, ↓reduceIte, zero_add]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    cases t j <;> simp [ha j]

/-- **Counterexample to literal `lem:generic_cost_up` (`main.tex:873-882`) without `0 ≤ a_i`**:
with `N = 2`, `a = ![1, -1]`, `b = ![1, 1]`, the LHS equals `0` while the RHS equals `-2`. -/
theorem generic_cost_up_counterexample :
    ∃ (N : ℕ) (a b : Fin N → ℝ),
      (∀ i, 0 ≤ b i ∧ b i ≤ 1) ∧
      (∑ i : Fin N, b i * a i * ((∑ j : Fin N, a j) - a i)) <
        ∑ t : Fin N → Bool,
          (∑ i : Fin N, if !t i then a i else 0) *
          (∑ i : Fin N, if t i then a i else 0) *
          ∏ k : Fin N, if t k then b k else 1 - b k := by
  refine ⟨2, ![1, -1], ![1, 1], ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num
  · have hsum_a : (∑ j : Fin 2, (![1, -1] : Fin 2 → ℝ) j) = 0 := by
      simp [Fin.sum_univ_two]
    have hrhs : (∑ i : Fin 2, (![1, 1] : Fin 2 → ℝ) i * (![1, -1] : Fin 2 → ℝ) i *
        ((∑ j : Fin 2, (![1, -1] : Fin 2 → ℝ) j) - (![1, -1] : Fin 2 → ℝ) i)) = -2 := by
      rw [hsum_a]; simp [Fin.sum_univ_two]; norm_num
    have hlhs :
        (∑ t : Fin 2 → Bool,
          (∑ i : Fin 2, if !t i then (![1, -1] : Fin 2 → ℝ) i else 0) *
          (∑ i : Fin 2, if t i then (![1, -1] : Fin 2 → ℝ) i else 0) *
          ∏ k : Fin 2,
            if t k then (![1, 1] : Fin 2 → ℝ) k else 1 - (![1, 1] : Fin 2 → ℝ) k) = 0 := by
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      cases h0 : t 0 <;> cases h1 : t 1 <;>
        simp [Fin.sum_univ_two, Fin.prod_univ_two, h0, h1]
    linarith

/-- **Repaired Lemma `lem:generic_cost_up` (`main.tex:873-882`)**: for nonnegative reals
`a₁, ..., a_N ≥ 0` and `b₁, ..., b_N ∈ [0, 1]`,
`∑_{t ∈ {0,1}^N} (∑_i (1-t_i) a_i)(∑_i t_i a_i) ∏_k b_k^{t_k} (1-b_k)^{1-t_k}
≤ ∑_i b_i a_i (A - a_i)`. -/
theorem generic_cost_up {N : ℕ} {a b : Fin N → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 1) :
    (∑ t : Fin N → Bool,
      (∑ i : Fin N, if !t i then a i else 0) *
      (∑ i : Fin N, if t i then a i else 0) *
      ∏ k : Fin N, if t k then b k else 1 - b k) ≤
      ∑ i : Fin N, b i * a i * ((∑ j : Fin N, a j) - a i) := by
  have hprod_nn : ∀ t : Fin N → Bool, 0 ≤ ∏ k : Fin N, if t k then b k else 1 - b k := by
    intro t
    refine Finset.prod_nonneg fun k _ ↦ ?_
    cases t k
    · simp only [Bool.false_eq_true, ↓reduceIte]; linarith [(hb k).2]
    · simp only [↓reduceIte]; exact (hb k).1
  calc
    (∑ t : Fin N → Bool,
      (∑ i : Fin N, if !t i then a i else 0) *
      (∑ i : Fin N, if t i then a i else 0) *
      ∏ k : Fin N, if t k then b k else 1 - b k)
      ≤ ∑ t : Fin N → Bool,
          (∑ i : Fin N, (if t i then (1 : ℝ) else 0) * a i * ((∑ j : Fin N, a j) - a i)) *
          ∏ k : Fin N, if t k then b k else 1 - b k := by
        refine Finset.sum_le_sum fun t _ ↦
          mul_le_mul_of_nonneg_right (pointwise_cross_product_le ha t) (hprod_nn t)
    _ = ∑ t : Fin N → Bool,
          (∑ i : Fin N, if t i then a i * ((∑ j : Fin N, a j) - a i) else 0) *
          ∏ k : Fin N, if t k then b k else 1 - b k := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        cases t i <;> simp
    _ = ∑ i : Fin N, a i * ((∑ j : Fin N, a j) - a i) * b i :=
        to_shorten_equations (fun i ↦ a i * ((∑ j : Fin N, a j) - a i)) b
    _ = ∑ i : Fin N, b i * a i * ((∑ j : Fin N, a j) - a i) := by
        refine Finset.sum_congr rfl fun i _ ↦ by ring

/-! ### Reversing-cost harmonic inequalities (`lem:harm_sum_for_reversing_costs`) -/

/-- **Counterexample to the first literal inequality of `lem:harm_sum_for_reversing_costs`
(`main.tex:936`)**: for `N = 1` and `s₁ = 2`, `s₁² / C(s₁, 2) = 4 > 3 = 2 H₂`. -/
theorem harm_sum_reversing_first_counterexample :
    ∃ (N : ℕ) (s : Fin N → ℕ), (∀ i, 0 < s i) ∧
      2 * (harmonic (∑ i : Fin N, s i) : ℝ) <
        ∑ i : Fin N, ((s i : ℝ) ^ 2) /
          (((∑ j ∈ Finset.univ.filter (· ≤ i), s j).choose 2 : ℕ) : ℝ) := by
  refine ⟨1, ![2], fun i ↦ by fin_cases i; norm_num, ?_⟩
  have hH2 : (harmonic 2 : ℝ) = 3 / 2 := by
    simp [harmonic_succ, harmonic_zero]
    norm_num
  have hsum : (∑ i : Fin 1, (![2] : Fin 1 → ℕ) i) = 2 := by simp
  rw [hsum, hH2]
  simp
  norm_num

/-- **Counterexample to the second literal inequality of `lem:harm_sum_for_reversing_costs`
(`main.tex:936`)**: for `N = 2` and `s = ![10, 2]`, the denominator starting at `j = 2` gives
`s₁ s₂ / C(s₂, 2) = 20 / 1 = 20 > 2 H₁₂`. -/
theorem harm_sum_reversing_second_counterexample :
    ∃ (N : ℕ) (s : Fin N → ℕ), (∀ i, 0 < s i) ∧
      2 * (harmonic (∑ i : Fin N, s i) : ℝ) <
        ∑ i ∈ (Finset.univ : Finset (Fin N)).filter (fun i ↦ 0 < i.val),
          ((s ⟨i.val - 1, by omega⟩ : ℝ) * (s i : ℝ)) /
            (((∑ j ∈ Finset.univ.filter (fun j ↦ 0 < j.val ∧ j ≤ i), s j).choose 2 : ℕ) : ℝ) := by
  refine ⟨2, ![10, 2], fun i ↦ by fin_cases i <;> norm_num, ?_⟩
  have hsum : (∑ i : Fin 2, (![10, 2] : Fin 2 → ℕ) i) = 12 := by simp [Fin.sum_univ_two]
  have hH12 : (harmonic 12 : ℝ) < 4 := by
    have hval : harmonic 12 = 86021 / 27720 := by
      simp [harmonic_succ, harmonic_zero]
      norm_num
    rw [hval]
    norm_num
  have hlhs :
      (∑ i ∈ (Finset.univ : Finset (Fin 2)).filter (fun i ↦ 0 < i.val),
        ((![10, 2] : Fin 2 → ℕ) ⟨i.val - 1, by omega⟩ : ℝ) * ((![10, 2] : Fin 2 → ℕ) i : ℝ) /
          (((∑ j ∈ Finset.univ.filter (fun j ↦ 0 < j.val ∧ j ≤ i),
            (![10, 2] : Fin 2 → ℕ) j).choose 2 : ℕ) : ℝ)) = 20 := by
    have hf : (Finset.univ : Finset (Fin 2)).filter (fun i ↦ 0 < i.val) = {(1 : Fin 2)} := by
      ext i; fin_cases i <;> simp
    rw [hf, Finset.sum_singleton]
    have hf2 :
        (Finset.univ : Finset (Fin 2)).filter (fun j ↦ 0 < j.val ∧ j ≤ 1) = {(1 : Fin 2)} := by
      ext j; fin_cases j <;> simp
    rw [hf2, Finset.sum_singleton]
    norm_num
  rw [hsum, hlhs]
  linarith

/-- **Repaired first inequality of `lem:harm_sum_for_reversing_costs` (`main.tex:936`)**:
summing over `i ≥ 2` (0-indexed `0 < i.val`),
`∑_{i=2}^N s_i² / C(∑_{j=1}^i s_j, 2) ≤ 2 H_S`. -/
theorem harm_sum_for_reversing_costs_first {N : ℕ} (s : Fin N → ℕ) (hs : ∀ i, 0 < s i) :
    (∑ i ∈ (Finset.univ : Finset (Fin N)).filter (fun i ↦ 0 < i.val),
      ((s i : ℝ) ^ 2) /
        (((∑ j ∈ Finset.univ.filter (· ≤ i), s j).choose 2 : ℕ) : ℝ)) ≤
      2 * (harmonic (∑ j : Fin N, s j) : ℝ) := by
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin N)).filter (fun i ↦ 0 < i.val),
      ((s i : ℝ) ^ 2) / (((∑ j ∈ Finset.univ.filter (· ≤ i), s j).choose 2 : ℕ) : ℝ) ≤
        2 * ((s i : ℝ) / ((∑ j ∈ Finset.univ.filter (· ≤ i), s j : ℕ) : ℝ)) := by
    intro i hi
    rw [Finset.mem_filter] at hi
    set P : ℕ := ∑ j ∈ Finset.univ.filter (· ≤ i), s j
    have h0_mem : (⟨0, by omega⟩ : Fin N) ∈ Finset.univ.filter (· ≤ i) := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Nat.zero_le i.val⟩
    have hi_mem : i ∈ Finset.univ.filter (· ≤ i) := by simp
    have h0_ne : (⟨0, by omega⟩ : Fin N) ≠ i := by
      intro h; have := congr_arg Fin.val h; dsimp only at this; omega
    have hP_ge : s ⟨0, by omega⟩ + s i ≤ P := by
      have hsub : ({⟨0, by omega⟩, i} : Finset (Fin N)) ⊆ Finset.univ.filter (· ≤ i) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact h0_mem
        · exact hi_mem
      have hle := Finset.sum_le_sum_of_subset (f := s) hsub
      rwa [Finset.sum_pair h0_ne] at hle
    have hs0 : 1 ≤ s ⟨0, by omega⟩ := hs ⟨0, by omega⟩
    have hsi : 1 ≤ s i := hs i
    have hP_ge2 : 2 ≤ P := by omega
    have hchoose : (2 : ℝ) * (P.choose 2 : ℕ) = (P : ℝ) * ((P : ℝ) - 1) := by
      have hnat : 2 * P.choose 2 = P * (P - 1) := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self P).two_dvd]
      have hcast : (2 : ℝ) * (P.choose 2 : ℕ) = ((P * (P - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [hcast, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
    have hchoose_pos : (0 : ℝ) < (P.choose 2 : ℕ) := by
      have : 0 < P.choose 2 := Nat.choose_pos hP_ge2
      exact_mod_cast this
    have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
    rw [div_le_iff₀ hchoose_pos]
    have hmul : 2 * ((s i : ℝ) / (P : ℝ)) * (P.choose 2 : ℕ) = (s i : ℝ) * ((P : ℝ) - 1) := by
      have h1 : 2 * ((s i : ℝ) / (P : ℝ)) * (P.choose 2 : ℕ) =
          (s i : ℝ) * (2 * (P.choose 2 : ℕ)) / (P : ℝ) := by ring
      rw [h1, hchoose, mul_div_assoc, mul_div_cancel_left₀ _ (ne_of_gt hP_pos)]
    rw [hmul, sq]
    have hle_real : (s i : ℝ) ≤ (P : ℝ) - 1 := by
      have : s i + 1 ≤ P := by omega
      have : (s i : ℝ) + 1 ≤ (P : ℝ) := by exact_mod_cast this
      linarith
    exact mul_le_mul_of_nonneg_left hle_real (Nat.cast_nonneg _)
  calc
    (∑ i ∈ (Finset.univ : Finset (Fin N)).filter (fun i ↦ 0 < i.val),
      ((s i : ℝ) ^ 2) / (((∑ j ∈ Finset.univ.filter (· ≤ i), s j).choose 2 : ℕ) : ℝ))
      ≤ ∑ i ∈ (Finset.univ : Finset (Fin N)).filter (fun i ↦ 0 < i.val),
          2 * ((s i : ℝ) / ((∑ j ∈ Finset.univ.filter (· ≤ i), s j : ℕ) : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = 2 * ∑ i ∈ (Finset.univ : Finset (Fin N)).filter (fun i ↦ 0 < i.val),
          (s i : ℝ) / ((∑ j ∈ Finset.univ.filter (· ≤ i), s j : ℕ) : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ 2 * ∑ i : Fin N, (s i : ℝ) / ((∑ j ∈ Finset.univ.filter (· ≤ i), s j : ℕ) : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by
          positivity
    _ ≤ 2 * (harmonic (∑ j : Fin N, s j) : ℝ) := by
        gcongr
        exact harm_sum_for_moving_costs s hs

/-- **Repaired second inequality of `lem:harm_sum_for_reversing_costs` (`main.tex:936`)**:
with the denominator summing from `j = 1` to `i`,
`∑_{i=2}^N s_{i-1} s_i / C(∑_{j=1}^i s_j, 2) ≤ 2 H_S`. -/
theorem harm_sum_for_reversing_costs_second {N : ℕ} (s : Fin N → ℕ) (hs : ∀ i, 0 < s i) :
    (∑ i ∈ (Finset.univ : Finset (Fin N)).filter (fun i ↦ 0 < i.val),
      ((s ⟨i.val - 1, by omega⟩ : ℝ) * (s i : ℝ)) /
        (((∑ j ∈ Finset.univ.filter (· ≤ i), s j).choose 2 : ℕ) : ℝ)) ≤
      2 * (harmonic (∑ j : Fin N, s j) : ℝ) := by
  let P : Fin N → ℕ := fun i ↦ ∑ j ∈ Finset.univ.filter (· ≤ i), s j
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin N)).filter (fun i ↦ 0 < i.val),
      ((s ⟨i.val - 1, by omega⟩ : ℝ) * (s i : ℝ)) / (((P i).choose 2 : ℕ) : ℝ) ≤
        (s ⟨i.val - 1, by omega⟩ : ℝ) / (P ⟨i.val - 1, by omega⟩ : ℝ) +
          (s i : ℝ) / (P i : ℝ) := by
    intro i hi
    rw [Finset.mem_filter] at hi
    set i' : Fin N := ⟨i.val - 1, by omega⟩
    have hi'_lt : i' < i := Fin.mk_lt_mk.mpr (by omega)
    have hsplit : P i' + s i ≤ P i := by
      have hdisj : Disjoint (Finset.univ.filter (· ≤ i')) {i} := by
        rw [Finset.disjoint_singleton_right, Finset.mem_filter]
        rintro ⟨_, hle⟩; exact not_le_of_gt hi'_lt hle
      have hsub : Finset.univ.filter (· ≤ i') ∪ {i} ⊆ Finset.univ.filter (· ≤ i) := by
        intro x hx
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton] at hx ⊢
        rcases hx with hle | rfl
        · exact le_trans hle (le_of_lt hi'_lt)
        · exact le_rfl
      have := Finset.sum_le_sum_of_subset (f := s) hsub
      rwa [Finset.sum_union hdisj, Finset.sum_singleton] at this
    have hsi' : 1 ≤ s i' := hs i'
    have hsi : 1 ≤ s i := hs i
    have hPi'_ge : s i' ≤ P i' :=
      Finset.single_le_sum (f := s) (fun _ _ ↦ Nat.zero_le _) (by simp)
    have hPi'_pos : 0 < P i' := by omega
    have hPi_ge2 : 2 ≤ P i := by omega
    have hPi_pred : P i' ≤ P i - 1 := by omega
    have hchoose : (2 : ℝ) * ((P i).choose 2 : ℕ) = (P i : ℝ) * ((P i : ℝ) - 1) := by
      have hnat : 2 * (P i).choose 2 = P i * (P i - 1) := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self (P i)).two_dvd]
      have hcast : (2 : ℝ) * ((P i).choose 2 : ℕ) = ((P i * (P i - 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rw [hcast, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
    have hchoose_pos : (0 : ℝ) < ((P i).choose 2 : ℕ) := by
      exact_mod_cast Nat.choose_pos hPi_ge2
    have hPi_pos_r : (0 : ℝ) < (P i : ℝ) := by exact_mod_cast (show 0 < P i by omega)
    have hPi'_pos_r : (0 : ℝ) < (P i' : ℝ) := by exact_mod_cast hPi'_pos
    -- First show LHS ≤ 2 * (s i' / P i') * (s i / P i), then apply AM-GM `2ab ≤ a² + b² ≤ a + b`.
    set a : ℝ := (s i' : ℝ) / (P i' : ℝ)
    set b : ℝ := (s i : ℝ) / (P i : ℝ)
    have ha0 : 0 ≤ a := by positivity
    have hb0 : 0 ≤ b := by positivity
    have ha1 : a ≤ 1 := (div_le_one hPi'_pos_r).mpr (by exact_mod_cast hPi'_ge)
    have hb1 : b ≤ 1 := (div_le_one hPi_pos_r).mpr (by
      have : s i ≤ P i := Finset.single_le_sum (f := s) (fun _ _ ↦ Nat.zero_le _) (by simp)
      exact_mod_cast this)
    have hstep1 : ((s i' : ℝ) * (s i : ℝ)) / (((P i).choose 2 : ℕ) : ℝ) ≤ 2 * a * b := by
      rw [div_le_iff₀ hchoose_pos]
      have hr : 2 * a * b * (((P i).choose 2 : ℕ) : ℝ) =
          (s i' : ℝ) * (s i : ℝ) * (((P i : ℝ) - 1) / (P i' : ℝ)) := by
        have hre : 2 * ((s i' : ℝ) / (P i' : ℝ)) * ((s i : ℝ) / (P i : ℝ)) *
              (((P i).choose 2 : ℕ) : ℝ) =
            (s i' : ℝ) * (s i : ℝ) * (2 * (((P i).choose 2 : ℕ) : ℝ)) /
              ((P i' : ℝ) * (P i : ℝ)) := by
          ring
        rw [hre, hchoose]
        field_simp [ne_of_gt hPi_pos_r, ne_of_gt hPi'_pos_r]
      rw [hr]
      have hge1 : (1 : ℝ) ≤ ((P i : ℝ) - 1) / (P i' : ℝ) := by
        rw [one_le_div hPi'_pos_r]
        have : (P i' : ℝ) ≤ ((P i - 1 : ℕ) : ℝ) := by exact_mod_cast hPi_pred
        rw [Nat.cast_sub (by omega), Nat.cast_one] at this
        exact this
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (s i')) (Nat.cast_nonneg (α := ℝ) (s i))]
    have hstep2 : 2 * a * b ≤ a + b := by
      have hsq : 0 ≤ (a - b) ^ 2 := sq_nonneg (a - b)
      have ha_sq : a ^ 2 ≤ a := by nlinarith
      have hb_sq : b ^ 2 ≤ b := by nlinarith
      nlinarith
    exact le_trans hstep1 hstep2
  have hsum_prev :
      (∑ i ∈ (Finset.univ : Finset (Fin N)).filter (fun i ↦ 0 < i.val),
        (s ⟨i.val - 1, by omega⟩ : ℝ) / (P ⟨i.val - 1, by omega⟩ : ℝ)) ≤
        ∑ i : Fin N, (s i : ℝ) / (P i : ℝ) := by
    let f : Fin N → Fin N := fun i ↦ ⟨i.val - 1, by omega⟩
    have hle :
        (∑ i ∈ (Finset.univ : Finset (Fin N)).filter (fun i ↦ 0 < i.val),
          (s (f i) : ℝ) / (P (f i) : ℝ)) =
        ∑ j ∈ ((Finset.univ : Finset (Fin N)).filter (fun i ↦ 0 < i.val)).image f,
          (s j : ℝ) / (P j : ℝ) := by
      symm
      refine Finset.sum_image fun x hx y hy hxy ↦ ?_
      rw [Finset.mem_coe, Finset.mem_filter] at hx hy
      have hval := congr_arg Fin.val hxy
      dsimp only [f] at hval
      exact Fin.ext (by omega)
    rw [hle]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ by positivity
  have hsum_cur :
      (∑ i ∈ (Finset.univ : Finset (Fin N)).filter (fun i ↦ 0 < i.val),
        (s i : ℝ) / (P i : ℝ)) ≤ ∑ i : Fin N, (s i : ℝ) / (P i : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
  have hH := harm_sum_for_moving_costs s hs
  calc
    (∑ i ∈ (Finset.univ : Finset (Fin N)).filter (fun i ↦ 0 < i.val),
      ((s ⟨i.val - 1, by omega⟩ : ℝ) * (s i : ℝ)) / (((P i).choose 2 : ℕ) : ℝ))
      ≤ ∑ i ∈ (Finset.univ : Finset (Fin N)).filter (fun i ↦ 0 < i.val),
          ((s ⟨i.val - 1, by omega⟩ : ℝ) / (P ⟨i.val - 1, by omega⟩ : ℝ) +
            (s i : ℝ) / (P i : ℝ)) := Finset.sum_le_sum hterm
    _ = (∑ i ∈ (Finset.univ : Finset (Fin N)).filter (fun i ↦ 0 < i.val),
          (s ⟨i.val - 1, by omega⟩ : ℝ) / (P ⟨i.val - 1, by omega⟩ : ℝ)) +
        (∑ i ∈ (Finset.univ : Finset (Fin N)).filter (fun i ↦ 0 < i.val),
          (s i : ℝ) / (P i : ℝ)) := Finset.sum_add_distrib
    _ ≤ (∑ i : Fin N, (s i : ℝ) / (P i : ℝ)) + (∑ i : Fin N, (s i : ℝ) / (P i : ℝ)) :=
        add_le_add hsum_prev hsum_cur
    _ ≤ 2 * (harmonic (∑ j : Fin N, s j) : ℝ) := by linarith

/-! ### Sharp per-pair rearrangement inequalities for `th:ub_rearranging_costs` -/

/-- Exact rearrangement merge coefficient bound: for a component of size `w ≥ 2` merging with a
component of size `d ≥ 1`,
`(w * d + C(d, 2)) / C(w + d, 2) ≤ 2 * (H_{w + d} - H_w)`. -/
theorem rearranging_merge_coeff_le {w d : ℕ} (hw : 2 ≤ w) (hd : 1 ≤ d) :
    ((w * d + d.choose 2 : ℕ) : ℝ) / (((w + d).choose 2 : ℕ) : ℝ) ≤
      2 * ((harmonic (w + d) : ℝ) - (harmonic w : ℝ)) := by
  have hwd : 3 ≤ w + d := by omega
  have hnum_nat : 2 * (w * d + d.choose 2) = d * (2 * w + d - 1) := by
    have hch : 2 * d.choose 2 = d * (d - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self d).two_dvd]
    zify [hd, (show 1 ≤ 2 * w + d by omega)] at hch ⊢
    linarith
  have hden_nat : 2 * (w + d).choose 2 = (w + d) * (w + d - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self (w + d)).two_dvd]
  have hden_pos : (0 : ℝ) < (((w + d).choose 2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (show 2 ≤ w + d by omega)
  have hwd_pos : (0 : ℝ) < ((w + d : ℕ) : ℝ) := by exact_mod_cast (show 0 < w + d by omega)
  have hstep1 :
      ((w * d + d.choose 2 : ℕ) : ℝ) / (((w + d).choose 2 : ℕ) : ℝ) ≤
        2 * ((d : ℝ) / ((w + d : ℕ) : ℝ)) := by
    rw [div_le_iff₀ hden_pos]
    have h1 : 2 * ((d : ℝ) / ((w + d : ℕ) : ℝ)) * (((w + d).choose 2 : ℕ) : ℝ) =
        (d : ℝ) * (2 * (((w + d).choose 2 : ℕ) : ℝ)) / ((w + d : ℕ) : ℝ) := by ring
    rw [h1]
    have hden_r : (2 : ℝ) * (((w + d).choose 2 : ℕ) : ℝ) =
        ((w + d : ℕ) : ℝ) * ((w + d - 1 : ℕ) : ℝ) := by exact_mod_cast hden_nat
    rw [hden_r, mul_div_assoc, mul_div_cancel_left₀ _ (ne_of_gt hwd_pos)]
    have hnum_r : (2 : ℝ) * ((w * d + d.choose 2 : ℕ) : ℝ) =
        (d : ℝ) * ((2 * w + d - 1 : ℕ) : ℝ) := by exact_mod_cast hnum_nat
    have hineq : 2 * w + d - 1 ≤ 2 * (w + d - 1) := by omega
    have hineq_r : ((2 * w + d - 1 : ℕ) : ℝ) ≤ 2 * ((w + d - 1 : ℕ) : ℝ) := by
      exact_mod_cast hineq
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hstep2 : (d : ℝ) / ((w + d : ℕ) : ℝ) ≤ (harmonic (w + d) : ℝ) - (harmonic w : ℝ) := by
    have h := sub_div_le_harmonic_sub_real (a := w) (b := w + d) (by omega)
    simpa only [Nat.add_sub_cancel_left] using h
  linarith

/-- Total per-pair moving + rearranging coefficient bound: for `1 ≤ a`, `1 ≤ b`, `a + b ≤ n`,
`(H_a - 1) + (H_b - 1) + (C(a, 2) + C(b, 2)) / C(a + b, 2) + 2 (H_n - H_{a + b}) ≤ 2 (H_n - 1)`. -/
theorem pair_total_coeff_le {a b n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (_hab : a + b ≤ n) :
    ((harmonic a : ℝ) - 1) + ((harmonic b : ℝ) - 1) +
      ((a.choose 2 + b.choose 2 : ℕ) : ℝ) / (((a + b).choose 2 : ℕ) : ℝ) +
      2 * ((harmonic n : ℝ) - (harmonic (a + b) : ℝ)) ≤
      2 * ((harmonic n : ℝ) - 1) := by
  have hfrac_le_one :
      ((a.choose 2 + b.choose 2 : ℕ) : ℝ) / (((a + b).choose 2 : ℕ) : ℝ) ≤ 1 := by
    have hden_pos : (0 : ℝ) < (((a + b).choose 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos (show 2 ≤ a + b by omega)
    rw [div_le_one hden_pos]
    have hnat : a.choose 2 + b.choose 2 ≤ (a + b).choose 2 := by
      have h1 : 2 * a.choose 2 = a * (a - 1) := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self a).two_dvd]
      have h2 : 2 * b.choose 2 = b * (b - 1) := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self b).two_dvd]
      have h3 : 2 * (a + b).choose 2 = (a + b) * (a + b - 1) := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self (a + b)).two_dvd]
      zify [ha, hb, (show 1 ≤ a + b by omega)] at h1 h2 h3 ⊢
      nlinarith
    exact_mod_cast hnat
  have hHa : (b : ℝ) / ((a + b : ℕ) : ℝ) ≤ (harmonic (a + b) : ℝ) - (harmonic a : ℝ) := by
    have h := sub_div_le_harmonic_sub_real (a := a) (b := a + b) (by omega)
    simpa only [Nat.add_sub_cancel_left] using h
  have hHb : (a : ℝ) / ((a + b : ℕ) : ℝ) ≤ (harmonic (a + b) : ℝ) - (harmonic b : ℝ) := by
    have h := sub_div_le_harmonic_sub_real (a := b) (b := a + b) (by omega)
    simpa only [Nat.add_sub_cancel] using h
  have hsum_ab : (a : ℝ) / ((a + b : ℕ) : ℝ) + (b : ℝ) / ((a + b : ℕ) : ℝ) = 1 := by
    have hpos : ((a + b : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show a + b ≠ 0 by omega)
    rw [← add_div, ← Nat.cast_add, div_self hpos]
  linarith

end Papers.arxiv_2405_15963
