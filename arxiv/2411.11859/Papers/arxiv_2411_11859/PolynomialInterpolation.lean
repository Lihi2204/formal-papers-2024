module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eteri Samsonadze, "On sums of powers of
   natural numbers", arXiv:2411.11859 (v1), https://arxiv.org/abs/2411.11859v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_11859.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Rising-Factorial Interpolation and Polynomial Prefix Sums

Formalization of Lemma 2.1, Equation (2.5), Theorem 2.2, and Corollary 2.3 from Section 2 of
Eteri Samsonadze, *"On sums of powers of natural numbers"* (`arXiv:2411.11859v1`).

## Main declarations

- `Papers.arxiv_2411_11859.ascPochhammer_eval_neg_natCast`: Evaluation of the ascending
  Pochhammer polynomial $x(x+1)\cdots(x+i-1)$ at $x = -j$.
- `Papers.arxiv_2411_11859.eval_risingPolyExpansion_neg_natCast`: Coincidence of
  `risingPolyExpansion f n` and $f$ at $x = 0, -1, \dots, -n$.
- `Papers.arxiv_2411_11859.lemma_2_1_poly` and `Papers.arxiv_2411_11859.lemma_2_1`:
  Rising-factorial expansion of any polynomial $f \in K[X]$ of degree $\le n$ (Lemma 2.1).
- `Papers.arxiv_2411_11859.sum_Icc_ascPochhammer_eval`: Discrete summation identity
  $\sum_{x=1}^m x(x+1)\cdots(x+i-1) = \frac{1}{i+1} m(m+1)\cdots(m+i)$ (Equation (2.5)).
- `Papers.arxiv_2411_11859.theorem_2_2`: Explicit formula for $g(m) = \sum_{x=1}^m f(x)$
  (Theorem 2.2, Equation (2.6)).
- `Papers.arxiv_2411_11859.corollary_2_3`: Polynomiality and divisibility by $X$ of the
  interpolating polynomial for $g(m)$ (Corollary 2.3).

## Source correspondence

- `lemma_2_1_poly` and `lemma_2_1`: Lemma 2.1, Equations (2.1)–(2.4), `main.tex:108-138`.
- `sum_Icc_ascPochhammer_eval`: Equation (2.5), `main.tex:144`.
- `theorem_2_2`: Theorem 2.2, Equation (2.6), `main.tex:148-153`.
- `corollary_2_3`: Corollary 2.3, `main.tex:169-171`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_11859

open Polynomial Finset Nat

section Lemma2_1

variable {K : Type*} [Field K]

/-- Evaluation of `ascPochhammer K i` at `-(j : K)`:
$(-j)(-j+1)\cdots(-j+i-1) = (-1)^i i! \binom{j}{i}$. -/
theorem ascPochhammer_eval_neg_natCast [CharZero K] (i j : ℕ) :
    (ascPochhammer K i).eval (-(j : K)) = (-1 : K) ^ i * (i ! : K) * (j.choose i : K) := by
  rw [ascPochhammer_eval_neg_eq_descPochhammer]
  have hchoose : (j.choose i : K) = (descPochhammer K i).eval (j : K) / (i ! : K) :=
    Nat.cast_choose_eq_descPochhammer_div K j i
  have hi_ne : (i ! : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hdesc : (descPochhammer K i).eval (j : K) = (i ! : K) * (j.choose i : K) := by
    rw [hchoose]
    field_simp [hi_ne]
  rw [hdesc]
  ring

private lemma alternating_choose_sum_Icc [CharZero K] {j k : ℕ} (hkj : k ≤ j) :
    (∑ i ∈ Icc k j, (-1 : K) ^ (i + k) * (j.choose i : K) * (i.choose k : K)) =
      if k = j then 1 else 0 := by
  have hreindex :
      (∑ i ∈ Icc k j, (-1 : K) ^ (i + k) * (j.choose i : K) * (i.choose k : K)) =
        (j.choose k : K) *
          ∑ r ∈ range (j - k + 1), (-1 : K) ^ r * ((j - k).choose r : K) := by
    rw [mul_sum]
    refine sum_bij (fun i _ ↦ i - k) ?_ ?_ ?_ ?_
    · intro i hi
      rcases mem_Icc.mp hi with ⟨_, hij⟩
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le_sub_right hij k))
    · intro i₁ hi₁ i₂ hi₂ h
      have hk₁ : k ≤ i₁ := (mem_Icc.mp hi₁).1
      have hk₂ : k ≤ i₂ := (mem_Icc.mp hi₂).1
      omega
    · intro r hr
      have hrle : r ≤ j - k := Nat.lt_succ_iff.mp (mem_range.mp hr)
      refine ⟨k + r, mem_Icc.mpr ⟨Nat.le_add_right k r, ?_⟩, Nat.add_sub_cancel_left k r⟩
      omega
    · intro i hi
      rcases mem_Icc.mp hi with ⟨hki, hij⟩
      have hmul : (j.choose i : K) * (i.choose k : K) =
          (j.choose k : K) * ((j - k).choose (i - k) : K) := by
        exact_mod_cast Nat.choose_mul hki
      have hsign : (-1 : K) ^ (i + k) = (-1 : K) ^ (i - k) := by
        have heq : i + k = (i - k) + 2 * k := by omega
        rw [heq, pow_add, pow_mul]
        norm_num
      calc
        (-1 : K) ^ (i + k) * (j.choose i : K) * (i.choose k : K)
            = (-1 : K) ^ (i + k) * ((j.choose i : K) * (i.choose k : K)) := by ring
        _ = (-1 : K) ^ (i - k) * ((j.choose k : K) * ((j - k).choose (i - k) : K)) := by
            rw [hsign, hmul]
        _ = (j.choose k : K) * ((-1 : K) ^ (i - k) * ((j - k).choose (i - k) : K)) := by ring
  rw [hreindex]
  have halt_int :
      (∑ r ∈ range (j - k + 1), ((-1 : ℤ) ^ r * ((j - k).choose r : ℤ))) =
        if j - k = 0 then 1 else 0 :=
    Int.alternating_sum_range_choose
  have halt_K :
      (∑ r ∈ range (j - k + 1), (-1 : K) ^ r * ((j - k).choose r : K)) =
        if j - k = 0 then 1 else 0 := by
    have hcast := congrArg (Int.cast : ℤ → K) halt_int
    simpa [Int.cast_sum] using hcast
  rw [halt_K]
  by_cases hkj_eq : k = j
  · subst hkj_eq
    simp
  · have hsub : j - k ≠ 0 := by omega
    simp [hkj_eq, hsub]

private lemma eval_risingPolyExpansion_eq_sum_range (f : K[X]) (n : ℕ) (x : K) :
    (risingPolyExpansion f n).eval x =
      ∑ i ∈ range (n + 1), risingDiffCoeff f i * (ascPochhammer K i).eval x := by
  rw [eval_risingPolyExpansion]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (Nat.le_add_left 1 n), ← add_assoc, ih, ← sum_range_succ]

/-- At each of the $n + 1$ points $x = 0, -1, \dots, -n$, `risingPolyExpansion f n` coincides
with $f$ (Equations (2.3)–(2.4)). -/
theorem eval_risingPolyExpansion_neg_natCast [CharZero K] (f : K[X]) {n j : ℕ} (hjn : j ≤ n) :
    (risingPolyExpansion f n).eval (-(j : K)) = f.eval (-(j : K)) := by
  rw [eval_risingPolyExpansion_eq_sum_range]
  have htrunc :
      (∑ i ∈ range (n + 1), risingDiffCoeff f i * (ascPochhammer K i).eval (-(j : K))) =
        ∑ i ∈ range (j + 1), risingDiffCoeff f i * (ascPochhammer K i).eval (-(j : K)) := by
    refine (sum_subset (range_mono (Nat.succ_le_succ hjn)) ?_).symm
    intro i _ hnot
    have hji : j < i := Nat.lt_of_not_ge (fun hij ↦ hnot (mem_range.mpr (Nat.lt_succ_of_le hij)))
    rw [ascPochhammer_eval_neg_natCast_of_lt hji, mul_zero]
  rw [htrunc]
  have hterm :
      (∑ i ∈ range (j + 1), risingDiffCoeff f i * (ascPochhammer K i).eval (-(j : K))) =
        ∑ i ∈ range (j + 1), ∑ k ∈ range (i + 1),
          (-1 : K) ^ (i + k) * (j.choose i : K) * (i.choose k : K) * f.eval (-(k : K)) := by
    refine sum_congr rfl fun i _ ↦ ?_
    rw [risingDiffCoeff_eq_choose, ascPochhammer_eval_neg_natCast]
    have hi_ne : (i ! : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    rw [mul_comm (((i ! : K))⁻¹), mul_assoc _ ((i ! : K))⁻¹]
    have hcancel :
        ((i ! : K))⁻¹ * ((-1 : K) ^ i * (i ! : K) * (j.choose i : K)) =
          (-1 : K) ^ i * (j.choose i : K) := by
      field_simp [hi_ne]
    rw [hcancel, sum_mul]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [pow_add]
    ring
  rw [hterm]
  have hswap :
      (∑ i ∈ range (j + 1), ∑ k ∈ range (i + 1),
        (-1 : K) ^ (i + k) * (j.choose i : K) * (i.choose k : K) * f.eval (-(k : K))) =
      ∑ k ∈ range (j + 1),
        (∑ i ∈ Icc k j, (-1 : K) ^ (i + k) * (j.choose i : K) * (i.choose k : K)) *
          f.eval (-(k : K)) := by
    simp_rw [sum_mul]
    rw [sum_sigma']
    symm
    rw [sum_sigma']
    symm
    refine sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro ⟨i, k⟩ hp
      rcases mem_sigma.mp hp with ⟨hi, hk⟩
      have hij : i ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hi)
      have hki : k ≤ i := Nat.lt_succ_iff.mp (mem_range.mp hk)
      exact mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hki.trans hij)),
        mem_Icc.mpr ⟨hki, hij⟩⟩
    · intro ⟨i₁, k₁⟩ _ ⟨i₂, k₂⟩ _ h
      cases h
      rfl
    · intro ⟨k, i⟩ hp
      rcases mem_sigma.mp hp with ⟨hk, hi⟩
      rcases mem_Icc.mp hi with ⟨hki, hij⟩
      exact ⟨⟨i, k⟩, mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hij),
        mem_range.mpr (Nat.lt_succ_of_le hki)⟩, rfl⟩
    · intro ⟨i, k⟩ _
      rfl
  rw [hswap]
  have hcollapse :
      (∑ k ∈ range (j + 1),
        (∑ i ∈ Icc k j, (-1 : K) ^ (i + k) * (j.choose i : K) * (i.choose k : K)) *
          f.eval (-(k : K))) =
      ∑ k ∈ range (j + 1), if k = j then f.eval (-(j : K)) else 0 := by
    refine sum_congr rfl fun k hk ↦ ?_
    have hkj : k ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [alternating_choose_sum_Icc hkj]
    by_cases hkj_eq : k = j
    · subst hkj_eq
      simp
    · simp [hkj_eq]
  rw [hcollapse, sum_ite_eq' (range (j + 1)) j]
  simp

/-- **Lemma 2.1** (polynomial identity): Every polynomial $f \in K[X]$ of degree $\le n$
coincides with its rising-factorial expansion `risingPolyExpansion f n`. -/
theorem lemma_2_1_poly [CharZero K] {f : K[X]} {n : ℕ} (hdeg : f.natDegree ≤ n) :
    f = risingPolyExpansion f n := by
  refine Polynomial.eq_of_natDegree_lt_card_of_eval_eq f (risingPolyExpansion f n)
    (f := fun j : Fin (n + 1) ↦ -((j : ℕ) : K)) ?_ ?_ ?_
  · intro j₁ j₂ h
    have hcast : ((j₁ : ℕ) : K) = ((j₂ : ℕ) : K) := neg_injective h
    exact Fin.ext (Nat.cast_injective hcast)
  · intro j
    exact (eval_risingPolyExpansion_neg_natCast f (Nat.le_of_lt_succ j.2)).symm
  · rw [Fintype.card_fin]
    exact Nat.lt_succ_of_le (max_le hdeg (natDegree_risingPolyExpansion_le f n))

/-- **Lemma 2.1** (pointwise form, Equation (2.1)): For any polynomial $f \in K[X]$ with
$\deg f \le n$ and any $x \in K$,
$f(x) = f(0) + \sum_{i=1}^n d_i \, x(x+1)\cdots(x+i-1)$. -/
theorem lemma_2_1 [CharZero K] {f : K[X]} {n : ℕ} (hdeg : f.natDegree ≤ n) (x : K) :
    f.eval x =
      f.eval 0 + ∑ i ∈ Icc 1 n, risingDiffCoeff f i * (ascPochhammer K i).eval x := by
  calc
    f.eval x = (risingPolyExpansion f n).eval x := by rw [← lemma_2_1_poly hdeg]
    _ = f.eval 0 + ∑ i ∈ Icc 1 n, risingDiffCoeff f i * (ascPochhammer K i).eval x :=
      eval_risingPolyExpansion f n x

end Lemma2_1

section Theorem2_2

variable {K : Type*} [Field K]

/-- **Equation (2.5)**: Discrete summation of ascending Pochhammer polynomials:
$\sum_{x=1}^m x(x+1)\cdots(x+i-1) = \frac{1}{i+1} m(m+1)\cdots(m+i)$. -/
theorem sum_Icc_ascPochhammer_eval [CharZero K] (m i : ℕ) :
    (∑ x ∈ Icc 1 m, (ascPochhammer K i).eval (x : K)) =
      ((i : K) + 1)⁻¹ * (ascPochhammer K (i + 1)).eval (m : K) := by
  induction m with
  | zero =>
    simp [ascPochhammer_ne_zero_eval_zero (S := K) (Nat.succ_ne_zero i)]
  | succ m ih =>
    rw [sum_Icc_succ_top (Nat.le_add_left 1 m), ih]
    have hleft :
        (ascPochhammer K (i + 1)).eval (m : K) =
          (m : K) * (ascPochhammer K i).eval ((m : K) + 1) := by
      rw [ascPochhammer_succ_left]
      simp [eval_comp]
    have hright :
        (ascPochhammer K (i + 1)).eval ((m + 1 : ℕ) : K) =
          (ascPochhammer K i).eval ((m : K) + 1) * ((m : K) + 1 + (i : K)) := by
      rw [ascPochhammer_succ_right, eval_mul, eval_add, eval_X, eval_natCast]
      push_cast
      rfl
    have hi1_ne : (i : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
    rw [hleft, hright]
    push_cast
    field_simp [hi1_ne]
    ring

/-- **Theorem 2.2** (Equation (2.6)): For any polynomial $f \in K[X]$ of degree $\le n$ and any
$m \in \mathbb{N}$,
$\sum_{x=1}^m f(x) = m f(0) + \sum_{i=1}^n \frac{d_i}{i+1} m(m+1)\cdots(m+i)$. -/
theorem theorem_2_2 [CharZero K] {f : K[X]} {n : ℕ} (hdeg : f.natDegree ≤ n) (m : ℕ) :
    polyPrefixSum f m =
      (m : K) * f.eval 0 +
        ∑ i ∈ Icc 1 n,
          (risingDiffCoeff f i / ((i : K) + 1)) * (ascPochhammer K (i + 1)).eval (m : K) := by
  rw [polyPrefixSum_def]
  calc
    (∑ x ∈ Icc 1 m, f.eval (x : K))
        = ∑ x ∈ Icc 1 m,
            (f.eval 0 + ∑ i ∈ Icc 1 n, risingDiffCoeff f i * (ascPochhammer K i).eval (x : K)) := by
          refine sum_congr rfl fun x _ ↦ lemma_2_1 hdeg (x : K)
    _ = (∑ _x ∈ Icc 1 m, f.eval 0) +
          ∑ x ∈ Icc 1 m, ∑ i ∈ Icc 1 n, risingDiffCoeff f i * (ascPochhammer K i).eval (x : K) := by
          rw [sum_add_distrib]
    _ = (m : K) * f.eval 0 +
          ∑ i ∈ Icc 1 n, risingDiffCoeff f i * ∑ x ∈ Icc 1 m, (ascPochhammer K i).eval (x : K) := by
          rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, sum_comm]
          congr 1
          refine sum_congr rfl fun i _ ↦ ?_
          rw [mul_sum]
    _ = (m : K) * f.eval 0 +
          ∑ i ∈ Icc 1 n,
            (risingDiffCoeff f i / ((i : K) + 1)) * (ascPochhammer K (i + 1)).eval (m : K) := by
          congr 1
          refine sum_congr rfl fun i _ ↦ ?_
          rw [sum_Icc_ascPochhammer_eval, div_eq_mul_inv]
          ring

/-- Evaluation of `polyPrefixSumPoly f n` at `m` equals `polyPrefixSum f m` when
`f.natDegree ≤ n`. -/
theorem polyPrefixSum_eq_eval_polyPrefixSumPoly [CharZero K] {f : K[X]} {n : ℕ}
    (hdeg : f.natDegree ≤ n) (m : ℕ) :
    polyPrefixSum f m = (polyPrefixSumPoly f n).eval (m : K) := by
  rw [theorem_2_2 hdeg m, eval_polyPrefixSumPoly]
  ring

/-- The polynomial `polyPrefixSumPoly f n` is divisible by $X$ in $K[X]$. -/
theorem X_dvd_polyPrefixSumPoly (f : K[X]) (n : ℕ) : X ∣ polyPrefixSumPoly f n := by
  rw [polyPrefixSumPoly_def]
  refine dvd_add (dvd_mul_left X _) (Finset.dvd_sum fun i _ ↦ ?_)
  rw [ascPochhammer_succ_left]
  exact dvd_mul_of_dvd_right (dvd_mul_right X _) _

/-- **Corollary 2.3**: For any polynomial $f \in K[X]$, there exists a polynomial $G \in K[X]$
interpolating $g(m) = \sum_{x=1}^m f(x)$ at every $m \in \mathbb{N}$ such that $X \mid G$. -/
theorem corollary_2_3 [CharZero K] (f : K[X]) :
    ∃ G : K[X], (∀ m : ℕ, G.eval (m : K) = polyPrefixSum f m) ∧ X ∣ G :=
  ⟨polyPrefixSumPoly f f.natDegree,
    fun m ↦ (polyPrefixSum_eq_eval_polyPrefixSumPoly le_rfl m).symm,
    X_dvd_polyPrefixSumPoly f f.natDegree⟩

end Theorem2_2

end Papers.arxiv_2411_11859
