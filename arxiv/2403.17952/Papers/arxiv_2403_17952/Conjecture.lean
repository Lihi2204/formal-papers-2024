module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ende Pan, Ce Xu, "Mneimneh-type Binomial
   Sums of Multiple Harmonic-type Sums", arXiv:2403.17952, https://arxiv.org/abs/2403.17952.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.NumberTheory.MultipleZeta.Basic
public import PaperLib.NumberTheory.MultipleZeta.EulerSum
public import PaperLib.NumberTheory.MultipleZeta.MultipleHarmonic
public import Papers.arxiv_2403_17952.BinomialSums
public import Papers.arxiv_2403_17952.BinomialSumsHigher
public import Papers.arxiv_2403_17952.Defs
public import Papers.arxiv_2403_17952.ToeplitzPolylog

import Mathlib.Tactic.FinCases

/-!
# Mneimneh-type Conjecture and Conditional Polylogarithm Identity (Section 4)

This module formalizes Section 4 (Conjecture 4.1 and Remark 4.2) of Ende Pan and Ce Xu,
*Mneimneh-type Binomial Sums of Multiple Harmonic-type Sums* (`arXiv:2403.17952`):

- Conjecture 4.1: formalized strictly as a named `Prop`
  predicate `mneimnehConjecture`, together with unconditional proofs of the $r = 0$ ($p_1 \ge 2$)
  and $r = 1$ cases and an explicit $r = 2$, $n = 2$ symbolic witness for $\zeta_k^\star(2, 2)$;
- Remark 4.2: the corresponding conditional functional multiple polylogarithmic identity deduced
  from `mneimnehConjecture` via Lemma 3.9 (`toeplitz_tendsto_zero`).

## Main declarations

- `Papers.arxiv_2403_17952.prefixSum`
- `Papers.arxiv_2403_17952.conjectureComposition`
- `Papers.arxiv_2403_17952.conjectureWeight`
- `Papers.arxiv_2403_17952.conjLeftIdx`
- `Papers.arxiv_2403_17952.conjRightIdx`
- `Papers.arxiv_2403_17952.mneimnehConjecture`
- `Papers.arxiv_2403_17952.mneimnehConjecture_zero`
- `Papers.arxiv_2403_17952.mneimnehConjecture_one`
- `Papers.arxiv_2403_17952.mneimnehConjecture_two_witness`
- `Papers.arxiv_2403_17952.conjPolylogArgs₁`
- `Papers.arxiv_2403_17952.mulLast`
- `Papers.arxiv_2403_17952.conjPolylogArgs₂`
- `Papers.arxiv_2403_17952.multipleZetaStar_conjectureComposition_eq_of_mneimnehConjecture`

## Source correspondence

- Conjecture 4.1: `mneimnehConjecture`,
  `mneimnehConjecture_zero`, `mneimnehConjecture_one`, `mneimnehConjecture_two_witness`
- Remark 4.2: `multipleZetaStar_conjectureComposition_eq_of_mneimnehConjecture`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_17952

open Filter Finset
open scoped Topology

section Conjecture41

/-- Partial prefix sum $|\mathbf{k}|_j = k_1 + \cdots + k_j$ (with $|\mathbf{k}|_0 = 0$). -/
def prefixSum {r : ℕ} (v : Fin r → ℕ) (j : ℕ) : ℕ :=
  ∑ i ∈ univ.filter (fun i : Fin r ↦ i.1 < j), v i

/-- Definitional unfolding of `prefixSum`. -/
theorem prefixSum_def {r : ℕ} (v : Fin r → ℕ) (j : ℕ) :
    prefixSum v j = ∑ i ∈ univ.filter (fun i : Fin r ↦ i.1 < j), v i :=
  rfl

/-- At $j = 0$, `prefixSum v 0 = 0`. -/
@[simp, grind =]
theorem prefixSum_zero {r : ℕ} (v : Fin r → ℕ) : prefixSum v 0 = 0 := by
  simp [prefixSum_def]

/-- Step recurrence for `prefixSum`: for $j < r$,
$|\mathbf{v}|_{j+1} = |\mathbf{v}|_j + v_j$. -/
theorem prefixSum_succ {r : ℕ} (v : Fin r → ℕ) {j : ℕ} (hj : j < r) :
    prefixSum v (j + 1) = prefixSum v j + v ⟨j, hj⟩ := by
  rw [prefixSum_def, prefixSum_def]
  have hunion : univ.filter (fun i : Fin r ↦ i.1 < j + 1) =
      insert ⟨j, hj⟩ (univ.filter (fun i : Fin r ↦ i.1 < j)) := by
    ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
  have hnot : (⟨j, hj⟩ : Fin r) ∉ univ.filter (fun i : Fin r ↦ i.1 < j) := by simp
  rw [hunion, sum_insert hnot, add_comm]

/-- Full prefix sum equals the sum over `Fin r`. -/
@[simp, grind =]
theorem prefixSum_full {r : ℕ} (v : Fin r → ℕ) : prefixSum v r = ∑ i : Fin r, v i := by
  rw [prefixSum_def]
  congr 1; ext i; simp

private lemma prefixSum_succ_tail {r : ℕ} (v : Fin (r + 1) → ℕ) (j : ℕ) :
    prefixSum v (j + 1) = v 0 + prefixSum (fun i : Fin r ↦ v i.succ) j := by
  induction j with
  | zero =>
    rw [prefixSum_succ v (Nat.succ_pos r), prefixSum_zero, prefixSum_zero, zero_add, add_zero]
    rfl
  | succ j ih =>
    by_cases hj : j < r
    · rw [prefixSum_succ v (by omega : j + 1 < r + 1),
        prefixSum_succ (fun i : Fin r ↦ v i.succ) hj, ih, add_assoc]
      rfl
    · have h1 : prefixSum v (j + 2) = prefixSum v (j + 1) := by
        rw [prefixSum_def, prefixSum_def]
        congr 1; ext i; simp only [mem_filter, mem_univ, true_and]
        have := i.2; omega
      have h2 : prefixSum (fun i : Fin r ↦ v i.succ) (j + 1) =
          prefixSum (fun i : Fin r ↦ v i.succ) j := by
        rw [prefixSum_def, prefixSum_def]
        congr 1; ext i; simp only [mem_filter, mem_univ, true_and]
        have := i.2; omega
      rw [h1, h2, ih]

/-- Block composition
$(\{1\}_{p_1 - 1}, m_1 + 2, \ldots, \{1\}_{p_r - 1}, m_r + 2, \{1\}_{p_{r+1} - 1})$
built from $\mathbf{p} : \mathrm{Fin}(r + 1) \to \mathbb{N}_0$ and
$\mathbf{m} : \mathrm{Fin}\,r \to \mathbb{N}_0$. -/
def conjectureComposition : {r : ℕ} → (Fin (r + 1) → ℕ) → (Fin r → ℕ) → List ℕ
  | 0, p, _ => List.replicate (p 0 - 1) 1
  | _ + 1, p, m =>
    List.replicate (p 0 - 1) 1 ++ [m 0 + 2] ++
      conjectureComposition (fun i ↦ p i.succ) (fun i ↦ m i.succ)

/-- Base evaluation $r = 0$ of `conjectureComposition`. -/
@[simp, grind =]
theorem conjectureComposition_zero (p : Fin 1 → ℕ) (m : Fin 0 → ℕ) :
    conjectureComposition p m = List.replicate (p 0 - 1) 1 :=
  rfl

/-- Recursive step evaluation $r + 1$ of `conjectureComposition`. -/
@[simp, grind =]
theorem conjectureComposition_succ {r : ℕ} (p : Fin (r + 2) → ℕ) (m : Fin (r + 1) → ℕ) :
    conjectureComposition p m =
      List.replicate (p 0 - 1) 1 ++ [m 0 + 2] ++
        conjectureComposition (fun i ↦ p i.succ) (fun i ↦ m i.succ) :=
  rfl

/-- Total weight $|\mathbf{p}|_{r+1} + |\mathbf{m}|_r + r - 1$ of `conjectureComposition p m`. -/
def conjectureWeight {r : ℕ} (p : Fin (r + 1) → ℕ) (m : Fin r → ℕ) : ℕ :=
  (∑ i : Fin (r + 1), p i) + (∑ i : Fin r, m i) + r - 1

/-- Definitional unfolding of `conjectureWeight`. -/
theorem conjectureWeight_def {r : ℕ} (p : Fin (r + 1) → ℕ) (m : Fin r → ℕ) :
    conjectureWeight p m = (∑ i : Fin (r + 1), p i) + (∑ i : Fin r, m i) + r - 1 :=
  rfl

/-- $0$-based index of the $j$-th upper exponent coordinate
$n_{|\mathbf{p}|_j + |\mathbf{m}|_{j-1} + j - 1}$ for $j \in \mathrm{Fin}\,r$. -/
def conjLeftIdx {r : ℕ} (p : Fin (r + 1) → ℕ) (m : Fin r → ℕ) (j : Fin r) : ℕ :=
  prefixSum p (j.1 + 1) + prefixSum m j.1 + j.1 - 1

/-- Definitional unfolding of `conjLeftIdx`. -/
theorem conjLeftIdx_def {r : ℕ} (p : Fin (r + 1) → ℕ) (m : Fin r → ℕ) (j : Fin r) :
    conjLeftIdx p m j = prefixSum p (j.1 + 1) + prefixSum m j.1 + j.1 - 1 :=
  rfl

/-- $0$-based index of the $j$-th lower exponent coordinate
$n_{|\mathbf{p}|_j + |\mathbf{m}|_j + j}$ for $j \in \mathrm{Fin}\,r$. -/
def conjRightIdx {r : ℕ} (p : Fin (r + 1) → ℕ) (m : Fin r → ℕ) (j : Fin r) : ℕ :=
  prefixSum p (j.1 + 1) + prefixSum m (j.1 + 1) + j.1

/-- Definitional unfolding of `conjRightIdx`. -/
theorem conjRightIdx_def {r : ℕ} (p : Fin (r + 1) → ℕ) (m : Fin r → ℕ) (j : Fin r) :
    conjRightIdx p m j = prefixSum p (j.1 + 1) + prefixSum m (j.1 + 1) + j.1 :=
  rfl

private lemma prefixSum_add_remaining_ge {k : ℕ} {v : Fin k → ℕ} (hv : ∀ i, 1 ≤ v i)
    {j : ℕ} (hj : j ≤ k) : prefixSum v j + (k - j) ≤ ∑ i : Fin k, v i := by
  have hsplit : (∑ i : Fin k, v i) = prefixSum v j +
      ∑ i ∈ univ.filter (fun i : Fin k ↦ ¬ i.1 < j), v i := by
    rw [prefixSum_def]
    exact (sum_filter_add_sum_filter_not univ (fun i : Fin k ↦ i.1 < j) v).symm
  rw [hsplit]
  refine Nat.add_le_add_left ?_ _
  have hcard : (univ.filter (fun i : Fin k ↦ ¬ i.1 < j)).card = k - j := by
    have hlt : (univ.filter (fun i : Fin k ↦ i.1 < j)).card = j := by
      refine Finset.card_bij (fun i _ ↦ i.1) (fun i hi ↦ mem_range.mpr (mem_filter.mp hi).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun a ha ↦ ⟨⟨a, by have := mem_range.mp ha; omega⟩,
          mem_filter.mpr ⟨mem_univ _, mem_range.mp ha⟩, rfl⟩)
      |>.trans (card_range j)
    have htot := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin k)))
      (fun i : Fin k ↦ i.1 < j)
    rw [card_univ, Fintype.card_fin, hlt] at htot
    omega
  calc k - j = (univ.filter (fun i : Fin k ↦ ¬ i.1 < j)).card := hcard.symm
    _ = ∑ _ ∈ univ.filter (fun i : Fin k ↦ ¬ i.1 < j), 1 := by simp
    _ ≤ ∑ i ∈ univ.filter (fun i : Fin k ↦ ¬ i.1 < j), v i := sum_le_sum fun i _ ↦ hv i

private lemma prefixSum_le_sum {k : ℕ} (v : Fin k → ℕ) (j : ℕ) :
    prefixSum v j ≤ ∑ i : Fin k, v i := by
  rw [prefixSum_def]
  exact sum_le_sum_of_subset (filter_subset _ _)

/-- Positivity of `conjectureWeight p m` whenever $p_i \ge 1$ and either $r \ge 1$ or
$p_1 \ge 2$. -/
theorem conjectureWeight_pos {r : ℕ} {p : Fin (r + 1) → ℕ} {m : Fin r → ℕ}
    (hp : ∀ i, 1 ≤ p i) (hnonempty : 1 ≤ r ∨ 2 ≤ p 0) : 1 ≤ conjectureWeight p m := by
  rw [conjectureWeight_def]
  have hsum : r + 1 ≤ ∑ i : Fin (r + 1), p i := by
    calc r + 1 = ∑ _ : Fin (r + 1), 1 := by simp
      _ ≤ ∑ i : Fin (r + 1), p i := sum_le_sum fun i _ ↦ hp i
  rcases hnonempty with hr | hp0
  · omega
  · have hle : p 0 ≤ ∑ i : Fin (r + 1), p i :=
      single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ 0)
    omega

/-- Upper bound `conjRightIdx p m j < conjectureWeight p m`. -/
theorem conjRightIdx_lt_weight {r : ℕ} {p : Fin (r + 1) → ℕ} {m : Fin r → ℕ}
    (hp : ∀ i, 1 ≤ p i) (j : Fin r) : conjRightIdx p m j < conjectureWeight p m := by
  rw [conjRightIdx_def, conjectureWeight_def]
  have hp_rem := prefixSum_add_remaining_ge hp (j := j.1 + 1) (by omega)
  have hm_le := prefixSum_le_sum m (j.1 + 1)
  have hj := j.2
  omega

/-- Ordering `conjLeftIdx p m j < conjRightIdx p m j`. -/
theorem conjLeftIdx_lt_rightIdx {r : ℕ} {p : Fin (r + 1) → ℕ} {m : Fin r → ℕ}
    (hp : ∀ i, 1 ≤ p i) (j : Fin r) : conjLeftIdx p m j < conjRightIdx p m j := by
  rw [conjLeftIdx_def, conjRightIdx_def]
  have hp1 : 1 ≤ prefixSum p (j.1 + 1) := by
    have h0 : p 0 ≤ prefixSum p (j.1 + 1) := by
      rw [prefixSum_def]
      exact single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_filter.mpr ⟨mem_univ _, Nat.succ_pos _⟩)
    exact le_trans (hp 0) h0
  rw [prefixSum_succ m j.2]
  omega

/-- Upper bound `conjLeftIdx p m j < conjectureWeight p m`. -/
theorem conjLeftIdx_lt_weight {r : ℕ} {p : Fin (r + 1) → ℕ} {m : Fin r → ℕ}
    (hp : ∀ i, 1 ≤ p i) (j : Fin r) : conjLeftIdx p m j < conjectureWeight p m :=
  lt_trans (conjLeftIdx_lt_rightIdx hp j) (conjRightIdx_lt_weight hp j)

/-- Conjectural Mneimneh-type binomial sum identity for general block compositions, formalized
as a `Prop` predicate: for all $r, n \in \mathbb{N}_0$, $\mathbf{p} \in \mathbb{N}^{r+1}$,
$\mathbf{m} \in \mathbb{N}_0^r$ with nonempty composition ($r \ge 1$ or $p_1 \ge 2$), and
$x, y \in \mathbb{R}$ with $x + y \ne 0$,
$\sum_{k=0}^n x^k y^{n-k} \binom{n}{k} \zeta_k^\star(\{1\}_{p_1-1}, m_1+2, \dots,
  \{1\}_{p_r-1}, m_r+2, \{1\}_{p_{r+1}-1})
  = (x + y)^n \sum_{n \ge n_1 \ge \cdots \ge n_L \ge 1}
      \frac{\left(\frac{y}{x+y}\right)^{\sum_{j=1}^r (n_{a_j} - n_{b_j})}
        \left(1 - \left(\frac{y}{x+y}\right)^{n_L}\right)}{n_1 \cdots n_L}$,
where $L = |\mathbf{p}|_{r+1} + |\mathbf{m}|_r + r - 1$. -/
def mneimnehConjecture : Prop :=
  ∀ (r n : ℕ) (p : Fin (r + 1) → ℕ) (m : Fin r → ℕ)
    (hp : ∀ i, 1 ≤ p i) (hnonempty : 1 ≤ r ∨ 2 ≤ p 0) (x y : ℝ), x + y ≠ 0 →
    (∑ k ∈ range (n + 1), x ^ k * y ^ (n - k) * (n.choose k : ℝ) *
        MultipleZeta.unsignedHarmonicStar k (conjectureComposition p m)) =
      (x + y) ^ n *
        ∑ u : {u : Fin (conjectureWeight p m) → Fin n // Antitone u},
          ((y / (x + y)) ^
              (∑ j : Fin r,
                (((u.1 ⟨conjLeftIdx p m j, conjLeftIdx_lt_weight hp j⟩ : ℕ) + 1) -
                  ((u.1 ⟨conjRightIdx p m j, conjRightIdx_lt_weight hp j⟩ : ℕ) + 1))) *
            (1 - (y / (x + y)) ^
              ((u.1 ⟨conjectureWeight p m - 1,
                Nat.sub_lt (conjectureWeight_pos hp hnonempty) Nat.one_pos⟩ : ℕ) + 1))) /
            ∏ i : Fin (conjectureWeight p m), (((u.1 i : ℕ) + 1 : ℝ))

/-- Definitional unfolding of `mneimnehConjecture`. -/
theorem mneimnehConjecture_def :
    mneimnehConjecture ↔
      ∀ (r n : ℕ) (p : Fin (r + 1) → ℕ) (m : Fin r → ℕ)
        (hp : ∀ i, 1 ≤ p i) (hnonempty : 1 ≤ r ∨ 2 ≤ p 0) (x y : ℝ), x + y ≠ 0 →
        (∑ k ∈ range (n + 1), x ^ k * y ^ (n - k) * (n.choose k : ℝ) *
            MultipleZeta.unsignedHarmonicStar k (conjectureComposition p m)) =
          (x + y) ^ n *
            ∑ u : {u : Fin (conjectureWeight p m) → Fin n // Antitone u},
              ((y / (x + y)) ^
                  (∑ j : Fin r,
                    (((u.1 ⟨conjLeftIdx p m j, conjLeftIdx_lt_weight hp j⟩ : ℕ) + 1) -
                      ((u.1 ⟨conjRightIdx p m j, conjRightIdx_lt_weight hp j⟩ : ℕ) + 1))) *
                (1 - (y / (x + y)) ^
                  ((u.1 ⟨conjectureWeight p m - 1,
                    Nat.sub_lt (conjectureWeight_pos hp hnonempty) Nat.one_pos⟩ : ℕ) + 1))) /
                ∏ i : Fin (conjectureWeight p m), (((u.1 i : ℕ) + 1 : ℝ)) :=
  Iff.rfl

/-- Unconditional $r = 0$ ($p_1 \ge 2$) case of `mneimnehConjecture` for all
$n \in \mathbb{N}_0$ and $x, y \in \mathbb{R}$ with $x + y \ne 0$. -/
theorem mneimnehConjecture_zero (n : ℕ) (p : Fin 1 → ℕ) (m : Fin 0 → ℕ)
    (hp0 : 2 ≤ p 0) {x y : ℝ} (hxy : x + y ≠ 0) :
    (∑ k ∈ range (n + 1), x ^ k * y ^ (n - k) * (n.choose k : ℝ) *
        MultipleZeta.unsignedHarmonicStar k (conjectureComposition p m)) =
      (x + y) ^ n *
        ∑ u : {u : Fin (conjectureWeight p m) → Fin n // Antitone u},
          (1 - (y / (x + y)) ^
              ((u.1 ⟨conjectureWeight p m - 1, by
                have : conjectureWeight p m = p 0 - 1 := by simp [conjectureWeight_def]
                omega⟩ : ℕ) + 1)) /
            ∏ i : Fin (conjectureWeight p m), (((u.1 i : ℕ) + 1 : ℝ)) := by
  have hw : conjectureWeight p m = p 0 - 1 := by simp [conjectureWeight_def]
  have h1 := binomial_sum_mhtss_replicate_one_eq_cleared n (p := p 0 - 1) (by omega) x y 1
  simp only [mhtss_one_right, mul_one] at h1
  rw [conjectureComposition_zero, h1, mul_sum]
  let e := antitoneCastEquiv (α := Fin n) hw.symm
  rw [← e.symm.sum_comp]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [← (finCongr hw).prod_comp]
  have hprod : (∏ i : Fin (conjectureWeight p m),
        ((((e.symm u).1 (finCongr hw i) : ℕ) + 1 : ℝ))) =
      ∏ i : Fin (conjectureWeight p m), (((u.1 i : ℕ) + 1 : ℝ)) :=
    prod_congr rfl fun i _ ↦ by
      simp only [e, antitoneCastEquiv_symm_apply, finCongr_apply, Fin.cast_cast, Fin.cast_refl,
        id_eq]
  have hlast : ((e.symm u).1 ⟨p 0 - 1 - 1, by omega⟩ : ℕ) =
      (u.1 ⟨conjectureWeight p m - 1, by omega⟩ : ℕ) := by
    simp only [e, antitoneCastEquiv_symm_apply, Fin.cast_mk]
    congr 1
  rw [hprod, hlast]
  have hle : (u.1 ⟨conjectureWeight p m - 1, by omega⟩ : ℕ) + 1 ≤ n :=
    (u.1 ⟨conjectureWeight p m - 1, by omega⟩).2
  have hnum : (x + y) ^ n *
        (1 - (y / (x + y)) ^ ((u.1 ⟨conjectureWeight p m - 1, by omega⟩ : ℕ) + 1)) =
      (x + y) ^ (n - ((u.1 ⟨conjectureWeight p m - 1, by omega⟩ : ℕ) + 1)) *
        ((x + y) ^ ((u.1 ⟨conjectureWeight p m - 1, by omega⟩ : ℕ) + 1) -
          y ^ ((u.1 ⟨conjectureWeight p m - 1, by omega⟩ : ℕ) + 1)) := by
    rw [mul_sub, mul_one, mul_sub, ← pow_add, Nat.sub_add_cancel hle, div_pow, ← mul_div_assoc]
    congr 1
    rw [div_eq_iff (pow_ne_zero _ hxy), mul_right_comm, ← pow_add, Nat.sub_add_cancel hle]
  rw [← mul_div_assoc, hnum]

/-- Unconditional $r = 1$ case of `mneimnehConjecture` for all $n \in \mathbb{N}_0$,
$\mathbf{p} \in \mathbb{N}^2$, $\mathbf{m} \in \mathbb{N}_0^1$, and $x, y \in \mathbb{R}$ with
$x + y \ne 0$. -/
theorem mneimnehConjecture_one (n : ℕ) (p : Fin 2 → ℕ) (m : Fin 1 → ℕ)
    (hp : ∀ i, 1 ≤ p i) {x y : ℝ} (hxy : x + y ≠ 0) :
    (∑ k ∈ range (n + 1), x ^ k * y ^ (n - k) * (n.choose k : ℝ) *
        MultipleZeta.unsignedHarmonicStar k (conjectureComposition p m)) =
      (x + y) ^ n *
        ∑ u : {u : Fin (conjectureWeight p m) → Fin n // Antitone u},
          ((y / (x + y)) ^
              (∑ j : Fin 1,
                (((u.1 ⟨conjLeftIdx p m j, conjLeftIdx_lt_weight hp j⟩ : ℕ) + 1) -
                  ((u.1 ⟨conjRightIdx p m j, conjRightIdx_lt_weight hp j⟩ : ℕ) + 1))) *
            (1 - (y / (x + y)) ^
              ((u.1 ⟨conjectureWeight p m - 1,
                Nat.sub_lt (conjectureWeight_pos hp (Or.inl le_rfl)) Nat.one_pos⟩ : ℕ) + 1))) /
            ∏ i : Fin (conjectureWeight p m), (((u.1 i : ℕ) + 1 : ℝ)) := by
  have hp0 := hp 0
  have hp1 := hp 1
  have hw : conjectureWeight p m = p 0 + m 0 + p 1 := by
    simp [conjectureWeight_def, Fin.sum_univ_two]; omega
  have hcomp : conjectureComposition p m =
      List.replicate (p 0 - 1) 1 ++ [m 0 + 2] ++ List.replicate (p 1 - 1) 1 := by
    rw [conjectureComposition_succ, conjectureComposition_zero]; rfl
  rw [hcomp, binomial_sum_unsignedHarmonicStar_two_block_eq_cleared n (hp 0) (m 0) (hp 1) x y,
    mul_sum]
  let e := antitoneCastEquiv (α := Fin n) hw.symm
  rw [← e.symm.sum_comp]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [← (finCongr hw).prod_comp, Fin.sum_univ_one]
  have hprod : (∏ i : Fin (conjectureWeight p m),
        ((((e.symm u).1 (finCongr hw i) : ℕ) + 1 : ℝ))) =
      ∏ i : Fin (conjectureWeight p m), (((u.1 i : ℕ) + 1 : ℝ)) :=
    prod_congr rfl fun i _ ↦ by
      simp only [e, antitoneCastEquiv_symm_apply, finCongr_apply, Fin.cast_cast, Fin.cast_refl,
        id_eq]
  have hleft_val : conjLeftIdx p m 0 = p 0 - 1 := by
    simp only [conjLeftIdx_def, Fin.val_zero, zero_add, add_zero, prefixSum_zero,
      prefixSum_succ p (by decide : 0 < 2)]
    rfl
  have hright_val : conjRightIdx p m 0 = p 0 + m 0 := by
    simp only [conjRightIdx_def, Fin.val_zero, zero_add, add_zero,
      prefixSum_succ p (by decide : 0 < 2), prefixSum_succ m (by decide : 0 < 1), prefixSum_zero]
    rfl
  have hi_p : ((e.symm u).1 ⟨p 0 - 1, by omega⟩ : ℕ) =
      (u.1 ⟨conjLeftIdx p m 0, conjLeftIdx_lt_weight hp 0⟩ : ℕ) := by
    simp only [e, antitoneCastEquiv_symm_apply, Fin.cast_mk]
    congr 1
  have hi_pm : ((e.symm u).1 ⟨p 0 + m 0, by omega⟩ : ℕ) =
      (u.1 ⟨conjRightIdx p m 0, conjRightIdx_lt_weight hp 0⟩ : ℕ) := by
    simp only [e, antitoneCastEquiv_symm_apply, Fin.cast_mk]
    congr 1
  have hi_end : ((e.symm u).1 ⟨p 0 + m 0 + p 1 - 1, by omega⟩ : ℕ) =
      (u.1 ⟨conjectureWeight p m - 1,
        Nat.sub_lt (conjectureWeight_pos hp (Or.inl le_rfl)) Nat.one_pos⟩ : ℕ) := by
    simp only [e, antitoneCastEquiv_symm_apply, Fin.cast_mk]
    exact congrArg (fun idx ↦ (u.1 idx : ℕ)) (Fin.ext (by simp [hw]))
  rw [hprod, hi_p, hi_pm, hi_end]
  set a := (u.1 ⟨conjLeftIdx p m 0, conjLeftIdx_lt_weight hp 0⟩ : ℕ) + 1
  set b := (u.1 ⟨conjRightIdx p m 0, conjRightIdx_lt_weight hp 0⟩ : ℕ) + 1
  set c := (u.1 ⟨conjectureWeight p m - 1,
    Nat.sub_lt (conjectureWeight_pos hp (Or.inl le_rfl)) Nat.one_pos⟩ : ℕ) + 1
  have hle_na : a ≤ n := (u.1 ⟨conjLeftIdx p m 0, conjLeftIdx_lt_weight hp 0⟩).2
  have hle_ab : b ≤ a := by
    have h : u.1 ⟨conjRightIdx p m 0, conjRightIdx_lt_weight hp 0⟩ ≤
        u.1 ⟨conjLeftIdx p m 0, conjLeftIdx_lt_weight hp 0⟩ :=
      u.2 (Fin.mk_le_mk.mpr (le_of_lt (conjLeftIdx_lt_rightIdx (m := m) hp 0)))
    omega
  have hle_bc : c ≤ b := by
    have h : u.1 ⟨conjectureWeight p m - 1,
          Nat.sub_lt (conjectureWeight_pos hp (Or.inl le_rfl)) Nat.one_pos⟩ ≤
        u.1 ⟨conjRightIdx p m 0, conjRightIdx_lt_weight hp 0⟩ :=
      u.2 (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt (conjRightIdx_lt_weight (m := m) hp 0)))
    omega
  have hnum : (x + y) ^ n * ((y / (x + y)) ^ (a - b) * (1 - (y / (x + y)) ^ c)) =
      (x + y) ^ (n - a) * y ^ (a - b) * ((x + y) ^ b - (x + y) ^ (b - c) * y ^ c) := by
    have h1 : (x + y) ^ n * (y / (x + y)) ^ (a - b) =
        (x + y) ^ (n - a) * y ^ (a - b) * (x + y) ^ b := by
      rw [div_pow, ← mul_div_assoc, div_eq_iff (pow_ne_zero _ hxy)]
      calc (x + y) ^ n * y ^ (a - b)
          = (x + y) ^ ((n - a) + b + (a - b)) * y ^ (a - b) := by
            congr 2; omega
        _ = _ := by rw [pow_add, pow_add]; ring
    have h2 : (x + y) ^ b * (1 - (y / (x + y)) ^ c) = (x + y) ^ b - (x + y) ^ (b - c) * y ^ c := by
      rw [mul_sub, mul_one, div_pow, ← mul_div_assoc]
      congr 1
      rw [div_eq_iff (pow_ne_zero _ hxy), mul_right_comm, ← pow_add, Nat.sub_add_cancel hle_bc]
    calc (x + y) ^ n * ((y / (x + y)) ^ (a - b) * (1 - (y / (x + y)) ^ c))
        = ((x + y) ^ n * (y / (x + y)) ^ (a - b)) * (1 - (y / (x + y)) ^ c) := by ring
      _ = (x + y) ^ (n - a) * y ^ (a - b) * ((x + y) ^ b * (1 - (y / (x + y)) ^ c)) := by
            rw [h1]; ring
      _ = _ := by rw [h2]
  rw [← mul_div_assoc, hnum]

/-- Explicit symbolic $r = 2$, $n = 2$ verification of `mneimnehConjecture` for
$\zeta_k^\star(2, 2)$ ($\mathbf{p} = (1, 1, 1)$, $\mathbf{m} = (0, 0)$) for all
$x, y \in \mathbb{R}$ with $x + y \ne 0$. -/
theorem mneimnehConjecture_two_witness {x y : ℝ} (hxy : x + y ≠ 0) :
    let p : Fin 3 → ℕ := ![1, 1, 1]
    let m : Fin 2 → ℕ := ![0, 0]
    have hp : ∀ i, 1 ≤ p i := fun i ↦ by fin_cases i <;> decide
    (∑ k ∈ range 3, x ^ k * y ^ (2 - k) * ((2 : ℕ).choose k : ℝ) *
        MultipleZeta.unsignedHarmonicStar k (conjectureComposition p m)) =
      (x + y) ^ 2 *
        ∑ u : {u : Fin (conjectureWeight p m) → Fin 2 // Antitone u},
          ((y / (x + y)) ^
              (∑ j : Fin 2,
                (((u.1 ⟨conjLeftIdx p m j, conjLeftIdx_lt_weight hp j⟩ : ℕ) + 1) -
                  ((u.1 ⟨conjRightIdx p m j, conjRightIdx_lt_weight hp j⟩ : ℕ) + 1))) *
            (1 - (y / (x + y)) ^
              ((u.1 ⟨conjectureWeight p m - 1,
                Nat.sub_lt (conjectureWeight_pos hp (Or.inl (by decide))) Nat.one_pos⟩ : ℕ) + 1))) /
            ∏ i : Fin (conjectureWeight p m), (((u.1 i : ℕ) + 1 : ℝ)) := by
  intro p m hp
  have hcomp : conjectureComposition p m = [2, 2] := rfl
  have hw : conjectureWeight p m = 4 := by decide
  have hlhs : (∑ k ∈ range 3, x ^ k * y ^ (2 - k) * ((2 : ℕ).choose k : ℝ) *
        MultipleZeta.unsignedHarmonicStar k [2, 2]) =
      2 * x * y + (21 / 16 : ℝ) * x ^ 2 := by
    have hz0 : MultipleZeta.unsignedHarmonicStar 0 [2, 2] = 0 :=
      MultipleZeta.unsignedHarmonicStar_zero_of_ne_nil (by simp)
    have hz1 : MultipleZeta.unsignedHarmonicStar 1 [2, 2] = 1 := by
      rw [unsignedHarmonicStar_eq_seqHarmonicStarSum]
      simp only [List.map_cons, List.map_nil, MultipleZeta.seqHarmonicStarSum_cons,
        MultipleZeta.seqHarmonicStarSum_nil, mul_one]
      norm_num [Finset.sum_Icc_succ_top]
    have hz2 : MultipleZeta.unsignedHarmonicStar 2 [2, 2] = 21 / 16 := by
      rw [unsignedHarmonicStar_eq_seqHarmonicStarSum]
      simp only [List.map_cons, List.map_nil, MultipleZeta.seqHarmonicStarSum_cons,
        MultipleZeta.seqHarmonicStarSum_nil, mul_one]
      norm_num [Finset.sum_Icc_succ_top]
    rw [sum_range_succ, sum_range_succ, sum_range_one, hz0, hz1, hz2]
    norm_num [Nat.choose]
    ring
  rw [hcomp, hlhs]
  let mkU : Fin 5 → {u : Fin 4 → Fin 2 // Antitone u} := fun t ↦
    ⟨fun i ↦ if i.1 < t.1 then 1 else 0, fun a b hab ↦ by
      by_cases hb : b.1 < t.1
      · have ha : a.1 < t.1 := lt_of_le_of_lt hab hb
        simp [ha, hb]
      · simp [hb]⟩
  let e4 := antitoneCastEquiv (α := Fin 2) hw
  rw [← e4.symm.sum_comp]
  have hbij : ∀ f : {u : Fin 4 → Fin 2 // Antitone u} → ℝ,
      (∑ u : {u : Fin 4 → Fin 2 // Antitone u}, f u) = ∑ t : Fin 5, f (mkU t) := fun f ↦ by
    symm
    refine sum_bij (fun t _ ↦ mkU t) (fun _ _ ↦ mem_univ _)
      (fun t₁ _ t₂ _ h ↦ by
        by_contra hne
        have hlt : t₁.1 < t₂.1 ∨ t₂.1 < t₁.1 := Nat.lt_or_gt_of_ne (fun he ↦ hne (Fin.ext he))
        rcases hlt with h12 | h21
        · have hv := congrFun (congrArg Subtype.val h) ⟨t₁.1, by omega⟩
          simp [mkU, h12] at hv
        · have hv := congrFun (congrArg Subtype.val h) ⟨t₂.1, by omega⟩
          simp [mkU, h21] at hv)
      (fun u _ ↦ by
        refine ⟨⟨(univ.filter fun i : Fin 4 ↦ u.1 i = 1).card, by
          have := card_le_univ (univ.filter fun i : Fin 4 ↦ u.1 i = 1)
          rw [Fintype.card_fin] at this; omega⟩, mem_univ _, ?_⟩
        refine Subtype.ext (funext fun i ↦ ?_)
        have hiff : ∀ k : Fin 4, u.1 k = 1 ↔
            k.1 < (univ.filter fun j : Fin 4 ↦ u.1 j = 1).card := by
          intro k
          have hsub : ∀ a b : Fin 4, a ≤ b → u.1 b = 1 → u.1 a = 1 := fun a b hab hb ↦ by
            have := u.2 hab; rw [hb] at this
            have ha := (u.1 a).2; exact Fin.ext (by omega)
          constructor
          · intro hk
            have hle : (univ.filter fun j : Fin 4 ↦ j.1 ≤ k.1) ⊆
                univ.filter fun j : Fin 4 ↦ u.1 j = 1 := fun j hj ↦
              mem_filter.mpr ⟨mem_univ _, hsub j k (mem_filter.mp hj).2 hk⟩
            have hc := card_le_card hle
            have hk_card : (univ.filter fun j : Fin 4 ↦ j.1 ≤ k.1).card = k.1 + 1 := by
              refine (Finset.card_bij (fun j _ ↦ j.1)
                (fun j hj ↦ mem_range.mpr (by have := (mem_filter.mp hj).2; omega))
                (fun _ _ _ _ h ↦ Fin.ext h)
                (fun a ha ↦ ⟨⟨a, by have := mem_range.mp ha; omega⟩,
                  mem_filter.mpr ⟨mem_univ _, by
                    have := mem_range.mp ha; dsimp; omega⟩, rfl⟩)).trans
                (card_range (k.1 + 1))
            omega
          · intro hk
            by_contra hne
            have hle : (univ.filter fun j : Fin 4 ↦ u.1 j = 1) ⊆
                univ.filter fun j : Fin 4 ↦ j.1 < k.1 := fun j hj ↦ by
              refine mem_filter.mpr ⟨mem_univ _, ?_⟩
              by_contra hge
              have h1 := hsub k j (by omega) (mem_filter.mp hj).2
              exact hne h1
            have hc := card_le_card hle
            have hk_card : (univ.filter fun j : Fin 4 ↦ j.1 < k.1).card = k.1 := by
              refine (Finset.card_bij (fun j _ ↦ j.1)
                (fun j hj ↦ mem_range.mpr (mem_filter.mp hj).2)
                (fun _ _ _ _ h ↦ Fin.ext h)
                (fun a ha ↦ ⟨⟨a, by have := mem_range.mp ha; omega⟩,
                  mem_filter.mpr ⟨mem_univ _, mem_range.mp ha⟩, rfl⟩)).trans (card_range k.1)
            omega
        dsimp only [mkU]
        split_ifs with hlt
        · exact ((hiff i).mpr hlt).symm
        · have hne1 : u.1 i ≠ 1 := fun h1 ↦ hlt ((hiff i).mp h1)
          have := (u.1 i).2
          exact Fin.ext (by omega))
      fun _ _ ↦ rfl
  rw [hbij, Fin.sum_univ_five]
  have hprod4 : ∀ u : {u : Fin 4 → Fin 2 // Antitone u},
      (∏ i : Fin (conjectureWeight p m), (((e4.symm u).1 i : ℕ) + 1 : ℝ)) =
        (((u.1 0 : ℕ) + 1 : ℝ)) * (((u.1 1 : ℕ) + 1 : ℝ)) *
          (((u.1 2 : ℕ) + 1 : ℝ)) * (((u.1 3 : ℕ) + 1 : ℝ)) := fun u ↦ by
    rw [← (finCongr hw.symm).prod_comp, Fin.prod_univ_four]
    simp only [e4, antitoneCastEquiv_symm_apply, finCongr_apply, Fin.cast_cast, Fin.cast_refl,
      id_eq]
  have hL0 : conjLeftIdx p m 0 = 0 := by decide
  have hR0 : conjRightIdx p m 0 = 1 := by decide
  have hL1 : conjLeftIdx p m 1 = 2 := by decide
  have hR1 : conjRightIdx p m 1 = 3 := by decide
  simp_rw [hprod4]
  simp only [Fin.sum_univ_two, hL0, hR0, hL1, hR1, e4, antitoneCastEquiv_symm_apply, Fin.cast_mk,
    mkU]
  simp only [hw]
  norm_num [Fin.isValue]
  field_simp [hxy]
  ring

end Conjecture41

section Remark42

/-- First polylogarithm argument list $\mathbf{x}^{(1)}$: places $y$ at each
`conjLeftIdx p m j`, $y^{-1}$ at each `conjRightIdx p m j`, and $1$ at all remaining
coordinates. -/
noncomputable def conjPolylogArgs₁ : {r : ℕ} → (Fin (r + 1) → ℕ) → (Fin r → ℕ) → ℂ → List ℂ
  | 0, p, _, _ => List.replicate (p 0 - 1) 1
  | _ + 1, p, m, y =>
    List.replicate (p 0 - 1) 1 ++ [y] ++ List.replicate (m 0) 1 ++ [y⁻¹] ++
      conjPolylogArgs₁ (fun i ↦ p i.succ) (fun i ↦ m i.succ) y

/-- Base evaluation $r = 0$ of `conjPolylogArgs₁`. -/
@[simp, grind =]
theorem conjPolylogArgs₁_zero (p : Fin 1 → ℕ) (m : Fin 0 → ℕ) (y : ℂ) :
    conjPolylogArgs₁ p m y = List.replicate (p 0 - 1) 1 :=
  rfl

/-- Recursive step evaluation $r + 1$ of `conjPolylogArgs₁`. -/
@[simp, grind =]
theorem conjPolylogArgs₁_succ {r : ℕ} (p : Fin (r + 2) → ℕ) (m : Fin (r + 1) → ℕ) (y : ℂ) :
    conjPolylogArgs₁ p m y =
      List.replicate (p 0 - 1) 1 ++ [y] ++ List.replicate (m 0) 1 ++ [y⁻¹] ++
        conjPolylogArgs₁ (fun i ↦ p i.succ) (fun i ↦ m i.succ) y :=
  rfl

/-- Multiply the last element of a list in $\mathbb{C}$ by $y$ (identity on `[]`). -/
noncomputable def mulLast (y : ℂ) : List ℂ → List ℂ
  | [] => []
  | [a] => [a * y]
  | a :: b :: rest => a :: mulLast y (b :: rest)

/-- Evaluation of `mulLast` on the empty list. -/
@[simp, grind =]
theorem mulLast_nil (y : ℂ) : mulLast y [] = [] :=
  rfl

/-- Evaluation of `mulLast` on a singleton list. -/
@[simp, grind =]
theorem mulLast_singleton (y a : ℂ) : mulLast y [a] = [a * y] :=
  rfl

/-- Step recurrence for `mulLast` on lists of length at least two. -/
@[simp, grind =]
theorem mulLast_cons_cons (y a b : ℂ) (rest : List ℂ) :
    mulLast y (a :: b :: rest) = a :: mulLast y (b :: rest) :=
  rfl

/-- Second polylogarithm argument list $\mathbf{x}^{(2)}$: multiplies the final coordinate
of `conjPolylogArgs₁ p m y` by $y$. -/
noncomputable def conjPolylogArgs₂ {r : ℕ} (p : Fin (r + 1) → ℕ) (m : Fin r → ℕ) (y : ℂ) : List ℂ :=
  mulLast y (conjPolylogArgs₁ p m y)

/-- Definitional unfolding of `conjPolylogArgs₂`. -/
theorem conjPolylogArgs₂_def {r : ℕ} (p : Fin (r + 1) → ℕ) (m : Fin r → ℕ) (y : ℂ) :
    conjPolylogArgs₂ p m y = mulLast y (conjPolylogArgs₁ p m y) :=
  rfl

private lemma length_mulLast (y : ℂ) (l : List ℂ) : (mulLast y l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b bs => simp [ih]

private lemma prod_mulLast_pow (y : ℂ) {l : List ℂ} (hl : l ≠ []) (e : Fin l.length → ℕ) :
    (∏ i : Fin l.length, (mulLast y l)[i.cast (length_mulLast y l).symm] ^ e i) =
      (∏ i : Fin l.length, l[i] ^ e i) *
        y ^ e ⟨l.length - 1, Nat.sub_lt (List.length_pos_iff.mpr hl) Nat.one_pos⟩ := by
  induction l with
  | nil => contradiction
  | cons a rest ih =>
    cases rest with
    | nil =>
      have h0 : (mulLast y [a])[(finCongr List.length_singleton.symm (0 : Fin 1)).cast
          (length_mulLast y [a]).symm] = a * y := rfl
      have hr0 : [a][finCongr List.length_singleton.symm (0 : Fin 1)] = a := rfl
      rw [← (finCongr List.length_singleton.symm).prod_comp, Fin.prod_univ_one,
        ← (finCongr List.length_singleton.symm).prod_comp, Fin.prod_univ_one, h0, hr0, mul_pow]
      rfl
    | cons b bs =>
      have hne : b :: bs ≠ [] := List.cons_ne_nil b bs
      conv_lhs => rw [← (finCongr List.length_cons.symm).prod_comp, Fin.prod_univ_succ]
      conv_rhs => rw [← (finCongr List.length_cons.symm).prod_comp, Fin.prod_univ_succ]
      have h0 : (mulLast y (a :: b :: bs))[(finCongr List.length_cons.symm (0 : Fin _)).cast
          (length_mulLast y (a :: b :: bs)).symm] = a := rfl
      have hr0 : (a :: b :: bs)[(finCongr List.length_cons.symm (0 : Fin _))] = a := rfl
      have htl := ih hne (fun i ↦ e (finCongr List.length_cons.symm i.succ))
      have hsub_eq : (∏ i : Fin (b :: bs).length,
            (mulLast y (a :: b :: bs))[(finCongr List.length_cons.symm i.succ).cast
              (length_mulLast y (a :: b :: bs)).symm] ^
              e (finCongr List.length_cons.symm i.succ)) =
          ∏ i : Fin (b :: bs).length,
            (mulLast y (b :: bs))[i.cast (length_mulLast y (b :: bs)).symm] ^
              e (finCongr List.length_cons.symm i.succ) :=
        prod_congr rfl fun _ _ ↦ by congr 1
      have hr_sub_eq : (∏ i : Fin (b :: bs).length,
            (a :: b :: bs)[finCongr List.length_cons.symm i.succ] ^
              e (finCongr List.length_cons.symm i.succ)) =
          ∏ i : Fin (b :: bs).length,
            (b :: bs)[i] ^ e (finCongr List.length_cons.symm i.succ) :=
        prod_congr rfl fun _ _ ↦ by congr 1
      rw [h0, hr0, hsub_eq, hr_sub_eq, htl, ← mul_assoc]
      rfl

private lemma length_conjPolylogArgs₁ {r : ℕ} (p : Fin (r + 1) → ℕ) (m : Fin r → ℕ)
    (hp : ∀ i, 1 ≤ p i) (y : ℂ) :
    (conjPolylogArgs₁ p m y).length = conjectureWeight p m := by
  induction r with
  | zero =>
    simp [conjectureWeight_def]
  | succ r ih =>
    have hrec := ih (fun i ↦ p i.succ) (fun i ↦ m i.succ) (fun i ↦ hp i.succ)
    simp only [conjPolylogArgs₁_succ, List.length_append, List.length_replicate,
      List.length_singleton, hrec]
    rw [conjectureWeight_def, conjectureWeight_def, Fin.sum_univ_succ (f := p),
      Fin.sum_univ_succ (f := m)]
    have hp0 := hp 0
    have hsum_tail : r + 1 ≤ ∑ i : Fin (r + 1), p i.succ := by
      calc r + 1 = ∑ _ : Fin (r + 1), 1 := by simp
        _ ≤ ∑ i : Fin (r + 1), p i.succ := sum_le_sum fun i _ ↦ hp i.succ
    omega

private lemma prod_conjPolylogArgs₁_pow {r : ℕ} (p : Fin (r + 1) → ℕ) (m : Fin r → ℕ)
    (hp : ∀ i, 1 ≤ p i) {y : ℝ} (hy : y ≠ 0) (u : Fin (conjectureWeight p m) → ℕ)
    (hu : Antitone u) :
    (∏ i : Fin (conjectureWeight p m),
        (conjPolylogArgs₁ p m (y : ℂ))[i.cast (length_conjPolylogArgs₁ p m hp (y : ℂ)).symm] ^
          (u i + 1)) =
      ((y ^ (∑ j : Fin r,
        ((u ⟨conjLeftIdx p m j, conjLeftIdx_lt_weight hp j⟩ + 1) -
          (u ⟨conjRightIdx p m j, conjRightIdx_lt_weight hp j⟩ + 1))) : ℝ) : ℂ) := by
  induction r with
  | zero =>
    simp only [Fin.sum_univ_zero, pow_zero, Complex.ofReal_one]
    refine prod_eq_one fun i _ ↦ ?_
    have hget : (conjPolylogArgs₁ p m (y : ℂ))[i.cast
        (length_conjPolylogArgs₁ p m hp (y : ℂ)).symm] = 1 := by
      simp [List.getElem_replicate]
    rw [hget, one_pow]
  | succ r ih =>
    let p' : Fin (r + 1) → ℕ := fun i ↦ p i.succ
    let m' : Fin r → ℕ := fun i ↦ m i.succ
    have hp' : ∀ i, 1 ≤ p' i := fun i ↦ hp i.succ
    let L₀ := p 0 + m 0 + 1
    let L₁ := conjectureWeight p' m'
    have hsplit_len : conjectureWeight p m = L₀ + L₁ := by
      have h1 := length_conjPolylogArgs₁ p m hp (y : ℂ)
      have h2 := length_conjPolylogArgs₁ p' m' hp' (y : ℂ)
      simp only [conjPolylogArgs₁_succ, List.length_append, List.length_replicate,
        List.length_singleton] at h1
      change p 0 - 1 + 1 + m 0 + 1 + (conjPolylogArgs₁ p' m' (y : ℂ)).length =
        conjectureWeight p m at h1
      rw [h2] at h1
      have hp0 := hp 0
      dsimp only [L₀, L₁]; omega
    rw [← (finCongr hsplit_len.symm).prod_comp, Fin.prod_univ_add]
    have hhead :
        (∏ i : Fin L₀,
          (conjPolylogArgs₁ p m (y : ℂ))[(finCongr hsplit_len.symm (Fin.castAdd L₁ i)).cast
              (length_conjPolylogArgs₁ p m hp (y : ℂ)).symm] ^
            (u (finCongr hsplit_len.symm (Fin.castAdd L₁ i)) + 1)) =
        ((y ^ ((u ⟨conjLeftIdx p m 0, conjLeftIdx_lt_weight hp 0⟩ + 1) -
          (u ⟨conjRightIdx p m 0, conjRightIdx_lt_weight hp 0⟩ + 1)) : ℝ) : ℂ) := by
      have hp0 := hp 0
      have hL0 : conjLeftIdx p m 0 = p 0 - 1 := by
        simp only [conjLeftIdx_def, Fin.val_zero, zero_add, add_zero, prefixSum_zero,
          prefixSum_succ p (Nat.succ_pos _)]
        rfl
      have hR0 : conjRightIdx p m 0 = p 0 + m 0 := by
        simp only [conjRightIdx_def, Fin.val_zero, zero_add, add_zero,
          prefixSum_succ p (Nat.succ_pos _), prefixSum_succ m (Nat.succ_pos _), prefixSum_zero]
        rfl
      let pref : List ℂ :=
        List.replicate (p 0 - 1) 1 ++ [(y : ℂ)] ++ List.replicate (m 0) 1 ++ [(y : ℂ)⁻¹]
      have hpref_len : pref.length = L₀ := by simp [pref, L₀]; omega
      have hget : ∀ i : Fin L₀,
          (conjPolylogArgs₁ p m (y : ℂ))[(finCongr hsplit_len.symm (Fin.castAdd L₁ i)).cast
              (length_conjPolylogArgs₁ p m hp (y : ℂ)).symm] =
            if i.1 = p 0 - 1 then (y : ℂ)
            else if i.1 = p 0 + m 0 then (y : ℂ)⁻¹ else 1 := fun i ↦ by
        have hi : (conjPolylogArgs₁ p m (y : ℂ))[i.1]'(by
            rw [length_conjPolylogArgs₁ p m hp (y : ℂ)]; omega) =
            if i.1 = p 0 - 1 then (y : ℂ) else if i.1 = p 0 + m 0 then (y : ℂ)⁻¹ else 1 := by
          change (pref ++ conjPolylogArgs₁ p' m' (y : ℂ))[i.1]'(by
            simp [pref]; omega) = _
          rw [List.getElem_append_left (by rw [hpref_len]; exact i.2)]
          dsimp only [pref]
          by_cases h1 : i.1 = p 0 - 1
          · rw [ite_eq_left h1,
              List.getElem_append_left (by
                simp only [List.length_append, List.length_replicate, List.length_singleton]
                omega),
              List.getElem_append_left (by
                simp only [List.length_append, List.length_replicate, List.length_singleton]
                omega),
              List.getElem_append_right (by simp only [List.length_replicate]; omega)]
            simp
          · by_cases h2 : i.1 = p 0 + m 0
            · rw [ite_eq_right h1, ite_eq_left h2,
                List.getElem_append_right (by
                  simp only [List.length_append, List.length_replicate, List.length_singleton]
                  omega)]
              simp
            · rw [ite_eq_right h1, ite_eq_right h2,
                List.getElem_append_left (by
                  simp only [List.length_append, List.length_replicate, List.length_singleton]
                  omega)]
              by_cases hlt : i.1 < p 0 - 1
              · rw [List.getElem_append_left (by
                    simp only [List.length_append, List.length_replicate, List.length_singleton]
                    omega),
                  List.getElem_append_left (by simp only [List.length_replicate]; omega)]
                simp
              · rw [List.getElem_append_right (by
                    simp only [List.length_append, List.length_replicate, List.length_singleton]
                    omega)]
                simp
        exact hi
      have hterm : ∀ i : Fin L₀,
          (conjPolylogArgs₁ p m (y : ℂ))[(finCongr hsplit_len.symm (Fin.castAdd L₁ i)).cast
              (length_conjPolylogArgs₁ p m hp (y : ℂ)).symm] ^
              (u (finCongr hsplit_len.symm (Fin.castAdd L₁ i)) + 1) =
            (if i = ⟨p 0 - 1, by dsimp [L₀]; omega⟩ then
              (y : ℂ) ^ (u ⟨conjLeftIdx p m 0, conjLeftIdx_lt_weight hp 0⟩ + 1) else 1) *
            (if i = ⟨p 0 + m 0, by dsimp [L₀]; omega⟩ then
              ((y : ℂ)⁻¹) ^ (u ⟨conjRightIdx p m 0, conjRightIdx_lt_weight hp 0⟩ + 1) else 1) :=
        fun i ↦ by
          rw [hget i]
          by_cases h1 : i = ⟨p 0 - 1, by dsimp [L₀]; omega⟩
          · subst h1
            have hne : (p 0 - 1 : ℕ) ≠ p 0 + m 0 := by omega
            have hne_fin : (⟨p 0 - 1, by dsimp [L₀]; omega⟩ : Fin L₀) ≠
                ⟨p 0 + m 0, by dsimp [L₀]; omega⟩ := fun h ↦ hne (congrArg Fin.val h)
            have hidx : finCongr hsplit_len.symm (Fin.castAdd L₁ ⟨p 0 - 1, by dsimp [L₀]; omega⟩) =
                ⟨conjLeftIdx p m 0, conjLeftIdx_lt_weight hp 0⟩ := Fin.ext (by simp [hL0])
            rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hne_fin, mul_one, hidx]
          · have h1v : i.1 ≠ p 0 - 1 := fun h ↦ h1 (Fin.ext h)
            by_cases h2 : i = ⟨p 0 + m 0, by dsimp [L₀]; omega⟩
            · subst h2
              have hidx :
                  finCongr hsplit_len.symm (Fin.castAdd L₁ ⟨p 0 + m 0, by dsimp [L₀]; omega⟩) =
                    ⟨conjRightIdx p m 0, conjRightIdx_lt_weight hp 0⟩ := Fin.ext (by simp [hR0])
              rw [ite_eq_right h1v, ite_eq_left rfl, ite_eq_right h1, ite_eq_left rfl, one_mul,
                hidx]
            · have h2v : i.1 ≠ p 0 + m 0 := fun h ↦ h2 (Fin.ext h)
              rw [ite_eq_right h1v, ite_eq_right h2v, ite_eq_right h1, ite_eq_right h2, one_pow,
                mul_one]
      simp_rw [hterm, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true]
      have hle : u ⟨conjRightIdx p m 0, conjRightIdx_lt_weight hp 0⟩ ≤
          u ⟨conjLeftIdx p m 0, conjLeftIdx_lt_weight hp 0⟩ :=
        hu (Fin.mk_le_mk.mpr (le_of_lt (conjLeftIdx_lt_rightIdx hp 0)))
      have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy
      rw [inv_pow, Complex.ofReal_pow, ← div_eq_mul_inv, div_eq_iff (pow_ne_zero _ hyc),
        ← pow_add]
      congr 1; omega
    let u' : Fin L₁ → ℕ := fun i ↦ u (finCongr hsplit_len.symm (Fin.natAdd L₀ i))
    have hu' : Antitone u' := fun a b hab ↦
      hu (Fin.mk_le_mk.mpr (by
        simp only [Fin.val_natAdd, add_le_add_iff_left, Fin.val_fin_le]
        exact hab))
    have htail_ih := ih p' m' hp' u' hu'
    have htail :
        (∏ i : Fin L₁,
          (conjPolylogArgs₁ p m (y : ℂ))[(finCongr hsplit_len.symm (Fin.natAdd L₀ i)).cast
              (length_conjPolylogArgs₁ p m hp (y : ℂ)).symm] ^
            (u (finCongr hsplit_len.symm (Fin.natAdd L₀ i)) + 1)) =
        ((y ^ (∑ j : Fin r,
          ((u ⟨conjLeftIdx p m j.succ, conjLeftIdx_lt_weight hp j.succ⟩ + 1) -
            (u ⟨conjRightIdx p m j.succ, conjRightIdx_lt_weight hp j.succ⟩ + 1))) : ℝ) : ℂ) := by
      have hterm_eq : (∏ i : Fin L₁,
            (conjPolylogArgs₁ p m (y : ℂ))[(finCongr hsplit_len.symm (Fin.natAdd L₀ i)).cast
                (length_conjPolylogArgs₁ p m hp (y : ℂ)).symm] ^
              (u (finCongr hsplit_len.symm (Fin.natAdd L₀ i)) + 1)) =
          ∏ i : Fin L₁,
            (conjPolylogArgs₁ p' m' (y : ℂ))[i.cast
                (length_conjPolylogArgs₁ p' m' hp' (y : ℂ)).symm] ^ (u' i + 1) := by
        refine prod_congr rfl fun i _ ↦ ?_
        congr 1
        let pref : List ℂ :=
          List.replicate (p 0 - 1) 1 ++ [(y : ℂ)] ++ List.replicate (m 0) 1 ++ [(y : ℂ)⁻¹]
        have hpref_len : pref.length = L₀ := by have := hp 0; simp [pref, L₀]; omega
        change (pref ++ conjPolylogArgs₁ p' m' (y : ℂ))[L₀ + i.1]'(by
          rw [List.length_append, hpref_len, length_conjPolylogArgs₁ p' m' hp']; omega) = _
        rw [List.getElem_append_right (by omega)]
        simp [hpref_len]
      rw [hterm_eq, htail_ih]
      congr 2
      refine sum_congr rfl fun j _ ↦ ?_
      have hL_shift : conjLeftIdx p m j.succ = L₀ + conjLeftIdx p' m' j := by
        rw [conjLeftIdx_def, conjLeftIdx_def]
        rw [Fin.val_succ, prefixSum_succ_tail p (j.1 + 1), prefixSum_succ_tail m j.1]
        have hp'1 : 1 ≤ prefixSum p' (j.1 + 1) := by
          have h0 : p' 0 ≤ prefixSum p' (j.1 + 1) := by
            rw [prefixSum_def]
            exact single_le_sum (fun _ _ ↦ Nat.zero_le _)
              (mem_filter.mpr ⟨mem_univ _, Nat.succ_pos _⟩)
          exact le_trans (hp' 0) h0
        have hp0 := hp 0
        dsimp only [p'] at hp'1
        dsimp only [L₀, p', m']
        omega
      have hR_shift : conjRightIdx p m j.succ = L₀ + conjRightIdx p' m' j := by
        rw [conjRightIdx_def, conjRightIdx_def]
        rw [Fin.val_succ, prefixSum_succ_tail p (j.1 + 1), prefixSum_succ_tail m (j.1 + 1)]
        dsimp only [L₀, p', m']
        omega
      have hidxL : finCongr hsplit_len.symm (Fin.natAdd L₀ ⟨conjLeftIdx p' m' j,
          conjLeftIdx_lt_weight hp' j⟩) =
          ⟨conjLeftIdx p m j.succ, conjLeftIdx_lt_weight hp j.succ⟩ :=
        Fin.ext (by simp [hL_shift])
      have hidxR : finCongr hsplit_len.symm (Fin.natAdd L₀ ⟨conjRightIdx p' m' j,
          conjRightIdx_lt_weight hp' j⟩) =
          ⟨conjRightIdx p m j.succ, conjRightIdx_lt_weight hp j.succ⟩ :=
        Fin.ext (by simp [hR_shift])
      simp only [u', hidxL, hidxR]
    rw [hhead, htail, ← Complex.ofReal_mul, ← pow_add, Fin.sum_univ_succ]

private lemma conjectureComposition_admissible {r : ℕ} (hr : 1 ≤ r)
    {p : Fin (r + 1) → ℕ} {m : Fin r → ℕ} (hp0 : p 0 = 1) :
    (∀ c ∈ conjectureComposition p m, 1 ≤ c) ∧
      (∀ hne : conjectureComposition p m ≠ [], 2 ≤ (conjectureComposition p m).head hne) := by
  have hpos : ∀ {k : ℕ} (p' : Fin (k + 1) → ℕ) (m' : Fin k → ℕ),
      ∀ c ∈ conjectureComposition p' m', 1 ≤ c := by
    intro k
    induction k with
    | zero =>
      intro p' m' c hc
      simp only [conjectureComposition_zero, List.mem_replicate] at hc
      omega
    | succ k ih =>
      intro p' m' c hc
      simp only [conjectureComposition_succ, List.mem_append, List.mem_replicate,
        List.mem_singleton] at hc
      rcases hc with (⟨_, rfl⟩ | rfl) | htail
      · omega
      · omega
      · exact ih _ _ c htail
  refine ⟨hpos p m, ?_⟩
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
  intro hne
  simp [hp0]

/-- Conditional functional multiple polylogarithmic identity: assuming `mneimnehConjecture`, for
every $1 \le r$, $\mathbf{p} \in \mathbb{N}^{r+1}$ with $p_1 = 1$, $\mathbf{m} \in \mathbb{N}_0^r$,
and $y \in (0, 1)$, Toeplitz binomial averaging yields
$\zeta^\star(m_1 + 2, \{1\}_{p_2 - 1}, \dots, m_r + 2, \{1\}_{p_{r+1} - 1})
  = \mathrm{Li}_{\{1\}_L}^\star(\mathbf{x}^{(1)})
    - \mathrm{Li}_{\{1\}_L}^\star(\mathbf{x}^{(2)})$,
where $L = |\mathbf{p}|_{r+1} + |\mathbf{m}|_r + r - 1$. -/
theorem multipleZetaStar_conjectureComposition_eq_of_mneimnehConjecture
    (hconj : mneimnehConjecture) {r : ℕ} (hr : 1 ≤ r)
    (p : Fin (r + 1) → ℕ) (m : Fin r → ℕ) (hp : ∀ i, 1 ≤ p i) (hp0 : p 0 = 1)
    {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    (MultipleZeta.multipleZetaStar (conjectureComposition p m) : ℂ) =
      MultipleZeta.mvPolylogStar (List.replicate (conjectureWeight p m) 1)
          (conjPolylogArgs₁ p m (y : ℂ)) -
        MultipleZeta.mvPolylogStar (List.replicate (conjectureWeight p m) 1)
          (conjPolylogArgs₂ p m (y : ℂ)) := by
  let L := conjectureWeight p m
  have hL_ge : m ⟨0, hr⟩ + 2 ≤ L := by
    have hR := conjRightIdx_lt_weight (m := m) hp ⟨0, hr⟩
    have hR0 : conjRightIdx p m ⟨0, hr⟩ = m ⟨0, hr⟩ + 1 := by
      simp only [conjRightIdx_def, add_zero, prefixSum_succ p (by omega : 0 < r + 1),
        prefixSum_succ m hr, prefixSum_zero, zero_add]
      change p 0 + m ⟨0, hr⟩ = m ⟨0, hr⟩ + 1
      rw [hp0]; omega
    dsimp only [L]; omega
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le hL_ge
  have hL_pos : 1 ≤ L := conjectureWeight_pos hp (Or.inl hr)
  obtain ⟨hadm_pos, hadm_head⟩ := conjectureComposition_admissible (m := m) hr hp0
  have hlim_lhs : Tendsto (fun n : ℕ ↦
        ((∑ k ∈ range (n + 1), (1 - y) ^ k * y ^ (n - k) * (n.choose k : ℝ) *
          MultipleZeta.unsignedHarmonicStar k (conjectureComposition p m) : ℝ) : ℂ))
      atTop (𝓝 (MultipleZeta.multipleZetaStar (conjectureComposition p m) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_binomial_sum_of_tendsto
        (MultipleZeta.tendsto_unsignedHarmonicStar hadm_pos hadm_head) hy0 hy1)
  let term1 : {v : Fin L → ℕ // Antitone v} → ℝ := fun v ↦
    y ^ (∑ j : Fin r,
      ((v.1 ⟨conjLeftIdx p m j, conjLeftIdx_lt_weight hp j⟩ + 1) -
        (v.1 ⟨conjRightIdx p m j, conjRightIdx_lt_weight hp j⟩ + 1))) /
      ∏ i : Fin L, (((v.1 i : ℕ) + 1 : ℝ))
  let term2 : {v : Fin L → ℕ // Antitone v} → ℝ := fun v ↦
    y ^ (∑ j : Fin r,
      ((v.1 ⟨conjLeftIdx p m j, conjLeftIdx_lt_weight hp j⟩ + 1) -
        (v.1 ⟨conjRightIdx p m j, conjRightIdx_lt_weight hp j⟩ + 1))) *
      y ^ (v.1 ⟨L - 1, Nat.sub_lt hL_pos Nat.one_pos⟩ + 1) /
      ∏ i : Fin L, (((v.1 i : ℕ) + 1 : ℝ))
  have hsum1 : Summable term1 := by
    have hdom := summable_antitone_y_diff (m ⟨0, hr⟩) s hy0 hy1
    let eL := antitoneCastEquiv (α := ℕ) hs
    refine Summable.of_nonneg_of_le (fun _ ↦ by dsimp [term1]; positivity) (fun v ↦ ?_)
      (eL.summable_iff.mpr hdom)
    dsimp only [Function.comp_apply, term1]
    have hprod_eq : (∏ i : Fin (m ⟨0, hr⟩ + 2 + s), (((eL v).1 i : ℕ) + 1 : ℝ)) =
        ∏ i : Fin L, (((v.1 i : ℕ) + 1 : ℝ)) := by
      rw [← (finCongr hs).prod_comp]
      exact prod_congr rfl fun i _ ↦ by
        simp only [eL, antitoneCastEquiv_apply, finCongr_apply, Fin.cast_cast, Fin.cast_refl,
          id_eq]
    rw [hprod_eq]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hL0 : conjLeftIdx p m ⟨0, hr⟩ = 0 := by
      simp only [conjLeftIdx_def, add_zero, prefixSum_zero,
        prefixSum_succ p (by omega : 0 < r + 1), zero_add]
      change p 0 - 1 = 0; omega
    have hR0 : conjRightIdx p m ⟨0, hr⟩ = m ⟨0, hr⟩ + 1 := by
      simp only [conjRightIdx_def, add_zero, prefixSum_succ p (by omega : 0 < r + 1),
        prefixSum_succ m hr, prefixSum_zero, zero_add]
      change p 0 + m ⟨0, hr⟩ = m ⟨0, hr⟩ + 1; omega
    have hle_exp : (eL v).1 ⟨0, by omega⟩ - (eL v).1 ⟨m ⟨0, hr⟩ + 1, by omega⟩ ≤
        ∑ j : Fin r, ((v.1 ⟨conjLeftIdx p m j, conjLeftIdx_lt_weight hp j⟩ + 1) -
          (v.1 ⟨conjRightIdx p m j, conjRightIdx_lt_weight hp j⟩ + 1)) := by
      have hsingle := single_le_sum (f := fun j : Fin r ↦
        (v.1 ⟨conjLeftIdx p m j, conjLeftIdx_lt_weight hp j⟩ + 1) -
          (v.1 ⟨conjRightIdx p m j, conjRightIdx_lt_weight hp j⟩ + 1))
        (fun _ _ ↦ Nat.zero_le _) (mem_univ (⟨0, hr⟩ : Fin r))
      have hv0 : (eL v).1 ⟨0, by omega⟩ =
          v.1 ⟨conjLeftIdx p m ⟨0, hr⟩, conjLeftIdx_lt_weight hp ⟨0, hr⟩⟩ := by
        simp only [eL, antitoneCastEquiv_apply, Fin.cast_mk]
        exact congrArg v.1 (Fin.ext (by dsimp; exact hL0.symm))
      have hvm : (eL v).1 ⟨m ⟨0, hr⟩ + 1, by omega⟩ =
          v.1 ⟨conjRightIdx p m ⟨0, hr⟩, conjRightIdx_lt_weight hp ⟨0, hr⟩⟩ := by
        simp only [eL, antitoneCastEquiv_apply, Fin.cast_mk]
        exact congrArg v.1 (Fin.ext (by dsimp; exact hR0.symm))
      rw [hv0, hvm, ← Nat.succ_sub_succ_eq_sub]
      exact hsingle
    exact pow_le_pow_of_le_one hy0.le hy1.le hle_exp
  have hsum2 : Summable term2 := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by dsimp [term2]; positivity) (fun v ↦ ?_) hsum1
    dsimp only [term1, term2]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact mul_le_of_le_one_right (pow_nonneg hy0.le _) (pow_le_one₀ hy0.le hy1.le)
  have hlen1 : (conjPolylogArgs₁ p m (y : ℂ)).length = L :=
    length_conjPolylogArgs₁ p m hp (y : ℂ)
  have hmv1 : ∀ n : ℕ,
      MultipleZeta.mvHarmonicStarSum n (List.replicate L 1) (conjPolylogArgs₁ p m (y : ℂ)) =
        ((∑ u : {u : Fin L → Fin n // Antitone u},
          term1 ⟨fun i ↦ (u.1 i : ℕ), fun _ _ h ↦ u.2 h⟩ : ℝ) : ℂ) := fun n ↦ by
    rw [mvHarmonicStarSum_replicate_one_eq_sum_antitone n L hlen1, Complex.ofReal_sum]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [Complex.ofReal_div]
    congr 1
    exact prod_conjPolylogArgs₁_pow p m hp hy0.ne' (fun i ↦ (u.1 i : ℕ)) (fun _ _ h ↦ u.2 h)
  have hmv2 : ∀ n : ℕ,
      MultipleZeta.mvHarmonicStarSum n (List.replicate L 1) (conjPolylogArgs₂ p m (y : ℂ)) =
        ((∑ u : {u : Fin L → Fin n // Antitone u},
          term2 ⟨fun i ↦ (u.1 i : ℕ), fun _ _ h ↦ u.2 h⟩ : ℝ) : ℂ) := fun n ↦ by
    have hlen2 : (conjPolylogArgs₂ p m (y : ℂ)).length = L := by
      rw [conjPolylogArgs₂_def, length_mulLast, hlen1]
    rw [mvHarmonicStarSum_replicate_one_eq_sum_antitone n L hlen2, Complex.ofReal_sum]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [Complex.ofReal_div]
    congr 1
    have hne : conjPolylogArgs₁ p m (y : ℂ) ≠ [] := by
      intro hnil; have := hlen1; rw [hnil] at this; simp at this; omega
    have hmul := prod_mulLast_pow (y : ℂ) hne
      (fun i : Fin (conjPolylogArgs₁ p m (y : ℂ)).length ↦ (u.1 (i.cast hlen1) : ℕ) + 1)
    have hl_rew : (∏ i : Fin L,
          (conjPolylogArgs₂ p m (y : ℂ))[i.cast hlen2.symm] ^ ((u.1 i : ℕ) + 1)) =
        ∏ i : Fin (conjPolylogArgs₁ p m (y : ℂ)).length,
          (mulLast (y : ℂ) (conjPolylogArgs₁ p m (y : ℂ)))[i.cast
            (length_mulLast (y : ℂ) (conjPolylogArgs₁ p m (y : ℂ))).symm] ^
            ((u.1 (i.cast hlen1) : ℕ) + 1) := by
      rw [← (finCongr hlen1.symm).prod_comp]
      refine prod_congr rfl fun i _ ↦ ?_
      simp only [conjPolylogArgs₂_def, finCongr_apply, Fin.cast_cast, Fin.cast_refl, id_eq]
    rw [hl_rew, hmul]
    have hbase := prod_conjPolylogArgs₁_pow p m hp hy0.ne'
      (fun i ↦ (u.1 i : ℕ)) (fun _ _ h ↦ u.2 h)
    have hprod_rew : (∏ i : Fin (conjPolylogArgs₁ p m (y : ℂ)).length,
          (conjPolylogArgs₁ p m (y : ℂ))[i] ^ ((u.1 (i.cast hlen1) : ℕ) + 1)) =
        ∏ i : Fin L, (conjPolylogArgs₁ p m (y : ℂ))[i.cast hlen1.symm] ^ ((u.1 i : ℕ) + 1) := by
      rw [← (finCongr hlen1.symm).prod_comp]
      refine prod_congr rfl fun i _ ↦ ?_
      simp only [finCongr_apply, Fin.cast_cast, Fin.cast_refl, id_eq]
    have hexp_eq :
        (u.1 ((⟨(conjPolylogArgs₁ p m (y : ℂ)).length - 1,
            Nat.sub_lt (List.length_pos_iff.mpr hne) Nat.one_pos⟩ :
            Fin (conjPolylogArgs₁ p m (y : ℂ)).length).cast hlen1) : ℕ) + 1 =
          (u.1 ⟨L - 1, Nat.sub_lt hL_pos Nat.one_pos⟩ : ℕ) + 1 :=
      congrArg (fun idx ↦ (u.1 idx : ℕ) + 1) (Fin.ext (by simp [hlen1]))
    rw [hprod_rew, hbase, hexp_eq, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  have hlim1 : Tendsto (fun n : ℕ ↦
        MultipleZeta.mvHarmonicStarSum n (List.replicate L 1) (conjPolylogArgs₁ p m (y : ℂ)))
      atTop (𝓝 ((∑' v, term1 v : ℝ) : ℂ)) := by
    simp_rw [hmv1]
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp
      (MultipleZeta.tendsto_sum_finAntitone_tsum hsum1)
  have hlim2 : Tendsto (fun n : ℕ ↦
        MultipleZeta.mvHarmonicStarSum n (List.replicate L 1) (conjPolylogArgs₂ p m (y : ℂ)))
      atTop (𝓝 ((∑' v, term2 v : ℝ) : ℂ)) := by
    simp_rw [hmv2]
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp
      (MultipleZeta.tendsto_sum_finAntitone_tsum hsum2)
  have hlim_rhs : Tendsto (fun n : ℕ ↦
        MultipleZeta.mvHarmonicStarSum n (List.replicate L 1) (conjPolylogArgs₁ p m (y : ℂ)) -
        MultipleZeta.mvHarmonicStarSum n (List.replicate L 1) (conjPolylogArgs₂ p m (y : ℂ)))
      atTop (𝓝 (MultipleZeta.mvPolylogStar (List.replicate L 1) (conjPolylogArgs₁ p m (y : ℂ)) -
        MultipleZeta.mvPolylogStar (List.replicate L 1) (conjPolylogArgs₂ p m (y : ℂ)))) := by
    rw [MultipleZeta.mvPolylogStar_def, MultipleZeta.mvPolylogStar_def,
      hlim1.limUnder_eq, hlim2.limUnder_eq]
    exact hlim1.sub hlim2
  have hfin : ∀ n : ℕ,
      ((∑ k ∈ range (n + 1), (1 - y) ^ k * y ^ (n - k) * (n.choose k : ℝ) *
        MultipleZeta.unsignedHarmonicStar k (conjectureComposition p m) : ℝ) : ℂ) =
      MultipleZeta.mvHarmonicStarSum n (List.replicate L 1) (conjPolylogArgs₁ p m (y : ℂ)) -
      MultipleZeta.mvHarmonicStarSum n (List.replicate L 1) (conjPolylogArgs₂ p m (y : ℂ)) :=
    fun n ↦ by
      have hc := hconj r n p m hp (Or.inl hr) (1 - y) y (by rw [sub_add_cancel]; exact one_ne_zero)
      simp only [sub_add_cancel, one_pow, one_mul, div_one] at hc
      rw [hc, hmv1 n, hmv2 n, ← Complex.ofReal_sub]
      congr 1
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun u _ ↦ ?_
      dsimp only [term1, term2]
      ring
  exact tendsto_nhds_unique (hlim_lhs.congr hfin) hlim_rhs

end Remark42

end Papers.arxiv_2403_17952
