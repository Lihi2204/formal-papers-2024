module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Daniel Chen, "Alternative Proof of the Determinant of Complete Non-Ambiguous Trees",
arXiv:2404.04058 (v1), https://arxiv.org/abs/2404.04058v1. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2404_04058.RootDecomposition
import Mathlib.Algebra.Ring.NegOnePow
import Papers.arxiv_2404_04058.PairSwitchAction

/-!
# Determinant Defect Recurrence and Main Theorem for Complete Non-Ambiguous Trees

Formalization of the determinant-defect recurrence, the main theorem
evaluating $D_n = A_n - B_n$ for all sizes $n$, closed-form simultaneous-equation expressions for
$A_n$ and $B_n$ in terms of $T_n$, vertex-count dimension corollaries, and the exact counting table
for $1 \le n \le 8$ from Sections 2, 3, and 4 of Daniel Chen, *Alternative Proof of the
Determinant of Complete Non-Ambiguous Trees* (`arXiv:2404.04058v1`), proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2404_04058.dims_and_counts_of_card_natVertices`: any complete non-ambiguous tree
  on an $m \times r$ grid with $2n - 1$ vertices ($n \ge 1$) has dimensions $m = n$, $r = n$,
  $n$ leaves, and $n - 1$ internal vertices.
- `Papers.arxiv_2404_04058.cnatDefect_rec`: quadratic signed recurrence for the determinant
  defect $D_n = A_n - B_n$ ($n \ge 2$).
- `Papers.arxiv_2404_04058.cnatDefect_three`: evaluation $D_3 = 0$.
- `Papers.arxiv_2404_04058.cnatDefect_eq`, `Papers.arxiv_2404_04058.cnatDefect_eq_cases`,
  `Papers.arxiv_2404_04058.cnatDefect_eq_zero_of_odd`,
  `Papers.arxiv_2404_04058.cnatDefect_eq_of_even`, and
  `Papers.arxiv_2404_04058.cnatDefect_two_mul`: evaluation of $D_n = A_n - B_n$ as $1$ for
  $n = 1$, $0$ for odd $n > 1$, and $(-1)^{n/2} T_{n/2}$ for even $n$.
- `Papers.arxiv_2404_04058.cnatDetPosCount_eq_cnatDetNegCount_of_odd`,
  `Papers.arxiv_2404_04058.even_cnatTotalCount_of_odd`,
  `Papers.arxiv_2404_04058.cnatDetPosCount_eq_div_two_of_odd`,
  `Papers.arxiv_2404_04058.cnatDetNegCount_eq_div_two_of_odd`,
  `Papers.arxiv_2404_04058.two_mul_cnatDetPosCount_of_even`, and
  `Papers.arxiv_2404_04058.two_mul_cnatDetNegCount_of_even`: even determinant distribution for
  odd sizes $n > 1$ and closed-form expressions for $A_n$ and $B_n$ in terms of $T$.
- Exact Section 3 table evaluations for $n = 4, 5, 6, 7, 8$:
  `cnatTotalCount_{four,five,six,seven,eight}`, `cnatDefect_{four,five,six,seven,eight}`,
  `cnatDetPosCount_{four,five,six,seven,eight}`, `cnatDetNegCount_{four,five,six,seven,eight}`.

## Source correspondence

- Section 2, Definition `\label{def:CNAT}` (`main.tex` lines 83–84):
  `Papers.arxiv_2404_04058.dims_and_counts_of_card_natVertices`.
- Section 3, displayed table and simultaneous-equation formulas
  (`main.tex` lines 112–133):
  `Papers.arxiv_2404_04058.cnatDetPosCount_eq_cnatDetNegCount_of_odd`,
  `Papers.arxiv_2404_04058.cnatDetPosCount_eq_div_two_of_odd`,
  `Papers.arxiv_2404_04058.cnatDetNegCount_eq_div_two_of_odd`,
  `Papers.arxiv_2404_04058.two_mul_cnatDetPosCount_of_even`,
  `Papers.arxiv_2404_04058.two_mul_cnatDetNegCount_of_even`,
  and exact table theorems for $n = 4, \dots, 8$.
- Section 4, Lemma `\label{lem:dets_diffrec}` (`main.tex` lines 172–193):
  `Papers.arxiv_2404_04058.cnatDefect_rec`.
- Section 4, Main Theorem (`main.tex` lines 207–227):
  `Papers.arxiv_2404_04058.cnatDefect_eq`, `Papers.arxiv_2404_04058.cnatDefect_eq_cases`,
  `Papers.arxiv_2404_04058.cnatDefect_eq_zero_of_odd`,
  `Papers.arxiv_2404_04058.cnatDefect_eq_of_even`,
  `Papers.arxiv_2404_04058.cnatDefect_two_mul`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_04058

/-! ### Vertex-count determination of grid dimensions and leaf/internal counts -/

/-- A complete non-ambiguous tree on an $m \times r$ grid having $2n - 1$ vertices ($n \ge 1$)
occupies an $n \times n$ grid (`m = n` and `r = n`) and has exactly $n$ leaves and $n - 1$
internal vertices. -/
theorem dims_and_counts_of_card_natVertices {m r n : ℕ} {G : Fin m → Fin r → Bool}
    (hG : IsCompleteNonAmbiguousTree G) (hn : 1 ≤ n)
    (hcard : Fintype.card (natVertices G) = 2 * n - 1) :
    m = n ∧ r = n ∧
      (Finset.univ.filter fun v : natVertices G ↦ isNatLeaf G v.1.1 v.1.2).card = n ∧
      (Finset.univ.filter fun v : natVertices G ↦ ¬ isNatLeaf G v.1.1 v.1.2).card = n - 1 := by
  have hr_pos : 0 < r := hG.1.pos_right
  have hcard_r := card_natVertices_eq hG
  have hrn : r = n := by omega
  have hmr : m = r := eq_of_isCompleteNonAmbiguousTree hG
  exact ⟨hmr.trans hrn, hrn, hrn ▸ card_natLeaves hG, hrn ▸ card_natInternalVertices hG⟩

/-! ### Quadratic recurrence for the determinant defect $D_n$ -/

/-- For $n \ge 2$, the determinant defect $D_n = A_n - B_n$ satisfies the factored recurrence
$D_n = \sum_{k=1}^{n-1} D_k D_{n-k} (e^{n-1}_{k-1} - o^{n-1}_{k-1})(e^{n-1}_k - o^{n-1}_k)$. -/
theorem cnatDefect_rec {n : ℕ} (hn : 2 ≤ n) :
    cnatDefect n =
      ∑ k ∈ Finset.Icc 1 (n - 1),
        cnatDefect k * cnatDefect (n - k) *
          ((evenSumSubsetCount (n - 1) (k - 1) : ℤ) - oddSumSubsetCount (n - 1) (k - 1)) *
          ((evenSumSubsetCount (n - 1) k : ℤ) - oddSumSubsetCount (n - 1) k) := by
  rw [cnatDefect_def n, cnatDetPosCount_rec hn, cnatDetNegCount_rec hn]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [cnatDefect_def k, cnatDefect_def (n - k)]
  ring

/-- The determinant defect of size-`3` CNATs is $D_3 = 0$. -/
@[simp, grind =]
theorem cnatDefect_three : cnatDefect 3 = 0 := by
  rw [cnatDefect_def, cnatDetPosCount_three, cnatDetNegCount_three]
  rfl

/-! ### Main Theorem: exact closed form of $D_n = A_n - B_n$ -/

private lemma odd_step_summand_eq_zero {n k : ℕ} (hn4 : 4 ≤ n) (hodd : Odd n)
    (hk_mem : k ∈ Finset.Icc 1 (n - 1))
    (ih : ∀ m < n, cnatDefect m =
      if m = 1 then 1
      else if Odd m then 0
      else (-1 : ℤ) ^ (m / 2) * (cnatTotalCount (m / 2) : ℤ)) :
    cnatDefect k * cnatDefect (n - k) *
      ((evenSumSubsetCount (n - 1) (k - 1) : ℤ) - oddSumSubsetCount (n - 1) (k - 1)) *
      ((evenSumSubsetCount (n - 1) k : ℤ) - oddSumSubsetCount (n - 1) k) = 0 := by
  rcases Finset.mem_Icc.mp hk_mem with ⟨hk1, hkn1⟩
  have heven_pred : Even (n - 1) := by
    rcases hodd with ⟨m, rfl⟩
    exact ⟨m, by omega⟩
  by_cases hk_eq1 : k = 1
  · subst hk_eq1
    rw [evenSumSubsetCount_eq_oddSumSubsetCount_one_of_even heven_pred, sub_self, mul_zero]
  · by_cases hk_eqn1 : k = n - 1
    · subst hk_eqn1
      rw [show n - 1 - 1 = n - 2 by omega,
        evenSumSubsetCount_pred_sub_two_eq_oddSumSubsetCount hodd (by omega)]
      ring
    · have hk2 : 2 ≤ k := by omega
      have hnk2 : 2 ≤ n - k := by omega
      rcases Nat.even_or_odd k with hke | hko
      · have hnko : Odd (n - k) := by
          rcases hodd with ⟨m, rfl⟩
          rcases hke with ⟨r, rfl⟩
          exact ⟨m - r, by omega⟩
        have hdef0 : cnatDefect (n - k) = 0 := by
          rw [ih (n - k) (by omega)]
          simp [show n - k ≠ 1 by omega, hnko]
        rw [hdef0]
        ring
      · have hdef0 : cnatDefect k = 0 := by
          rw [ih k (by omega)]
          simp [show k ≠ 1 by omega, hko]
        rw [hdef0]
        ring

private lemma even_step_odd_summand_eq_zero {j k : ℕ} (hj2 : 2 ≤ j)
    (hk_mem : k ∈ Finset.Icc 1 (2 * j - 1)) (hko : Odd k)
    (ih : ∀ m < 2 * j, cnatDefect m =
      if m = 1 then 1
      else if Odd m then 0
      else (-1 : ℤ) ^ (m / 2) * (cnatTotalCount (m / 2) : ℤ)) :
    cnatDefect k * cnatDefect (2 * j - k) *
      ((evenSumSubsetCount (2 * j - 1) (k - 1) : ℤ) - oddSumSubsetCount (2 * j - 1) (k - 1)) *
      ((evenSumSubsetCount (2 * j - 1) k : ℤ) - oddSumSubsetCount (2 * j - 1) k) = 0 := by
  rcases Finset.mem_Icc.mp hk_mem with ⟨hk1, hkn1⟩
  by_cases hk_eq1 : k = 1
  · subst hk_eq1
    have hnko : Odd (2 * j - 1) := ⟨j - 1, by omega⟩
    have hdef0 : cnatDefect (2 * j - 1) = 0 := by
      rw [ih (2 * j - 1) (by omega)]
      simp [show 2 * j - 1 ≠ 1 by omega, hnko]
    rw [hdef0]
    ring
  · have hdef0 : cnatDefect k = 0 := by
      rw [ih k (by omega)]
      simp [hk_eq1, hko]
    rw [hdef0]
    ring

private lemma even_step_eval {j : ℕ} (hj2 : 2 ≤ j)
    (ih : ∀ m < 2 * j, cnatDefect m =
      if m = 1 then 1
      else if Odd m then 0
      else (-1 : ℤ) ^ (m / 2) * (cnatTotalCount (m / 2) : ℤ)) :
    cnatDefect (2 * j) = (-1 : ℤ) ^ j * (cnatTotalCount j : ℤ) := by
  let f : ℕ → ℤ := fun k ↦
    cnatDefect k * cnatDefect (2 * j - k) *
      ((evenSumSubsetCount (2 * j - 1) (k - 1) : ℤ) - oddSumSubsetCount (2 * j - 1) (k - 1)) *
      ((evenSumSubsetCount (2 * j - 1) k : ℤ) - oddSumSubsetCount (2 * j - 1) k)
  rw [cnatDefect_rec (by omega : 2 ≤ 2 * j)]
  change ∑ k ∈ Finset.Icc 1 (2 * j - 1), f k = _
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (2 * j - 1)) Even f]
  have hodd_sum : ∑ k ∈ (Finset.Icc 1 (2 * j - 1)).filter (fun k ↦ ¬ Even k), f k = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rcases Finset.mem_filter.mp hk with ⟨hk_mem, hnot_even⟩
    exact even_step_odd_summand_eq_zero hj2 hk_mem (Nat.not_even_iff_odd.mp hnot_even) ih
  rw [hodd_sum, add_zero]
  have hbij :
      ∑ k ∈ (Finset.Icc 1 (2 * j - 1)).filter Even, f k =
        ∑ r ∈ Finset.Icc 1 (j - 1), f (2 * r) := by
    refine (Finset.sum_bij (fun r _ ↦ 2 * r) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
    · intro r hr
      rcases Finset.mem_Icc.mp hr with ⟨hr1, hrj⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨r, by ring⟩⟩
    · intro r₁ _ r₂ _ heq
      omega
    · intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hk_mem, r, rfl⟩
      rcases Finset.mem_Icc.mp hk_mem with ⟨hk1, hkj⟩
      exact ⟨r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ring⟩
  rw [hbij]
  have hterm : ∀ r ∈ Finset.Icc 1 (j - 1),
      f (2 * r) =
        (-1 : ℤ) ^ j *
          (((j - 1).choose (r - 1) : ℤ) * ((j - 1).choose r : ℤ) *
            (cnatTotalCount r : ℤ) * (cnatTotalCount (j - r) : ℤ)) := by
    intro r hr
    rcases Finset.mem_Icc.mp hr with ⟨hr1, hrj1⟩
    have hrj : r < j := by omega
    have hprod := evenSumSubsetCount_sub_oddSumSubsetCount_pred_mul hr1 hrj
    have hd1 : cnatDefect (2 * r) = (-1 : ℤ) ^ r * (cnatTotalCount r : ℤ) := by
      rw [ih (2 * r) (by omega)]
      have hne1 : 2 * r ≠ 1 := by omega
      have hno : ¬ Odd (2 * r) := Nat.not_odd_iff_even.mpr ⟨r, by ring⟩
      simp [hne1, hno]
    have hd2 : cnatDefect (2 * j - 2 * r) = (-1 : ℤ) ^ (j - r) * (cnatTotalCount (j - r) : ℤ) := by
      have hsub : 2 * j - 2 * r = 2 * (j - r) := by omega
      rw [hsub, ih (2 * (j - r)) (by omega)]
      have hne1 : 2 * (j - r) ≠ 1 := by omega
      have hno : ¬ Odd (2 * (j - r)) := Nat.not_odd_iff_even.mpr ⟨j - r, by ring⟩
      simp [hne1, hno]
    have hsign : (-1 : ℤ) ^ r * (-1 : ℤ) ^ (j - r) = (-1 : ℤ) ^ j := by
      rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt hrj)]
    dsimp only [f]
    rw [mul_assoc (cnatDefect (2 * r) * cnatDefect (2 * j - 2 * r)), hprod, hd1, hd2]
    calc
      ((-1 : ℤ) ^ r * (cnatTotalCount r : ℤ) *
          ((-1 : ℤ) ^ (j - r) * (cnatTotalCount (j - r) : ℤ))) *
        (((j - 1).choose (r - 1) : ℤ) * ((j - 1).choose r : ℤ))
        = ((-1 : ℤ) ^ r * (-1 : ℤ) ^ (j - r)) *
            (((j - 1).choose (r - 1) : ℤ) * ((j - 1).choose r : ℤ) *
              (cnatTotalCount r : ℤ) * (cnatTotalCount (j - r) : ℤ)) := by ring
      _ = (-1 : ℤ) ^ j *
            (((j - 1).choose (r - 1) : ℤ) * ((j - 1).choose r : ℤ) *
              (cnatTotalCount r : ℤ) * (cnatTotalCount (j - r) : ℤ)) := by rw [hsign]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, cnatTotalCount_rec hj2]
  push_cast
  rfl

/-- Exact closed form of the determinant defect $D_n = A_n - B_n$ for all $n \in \mathbb{N}$:
$D_1 = 1$, $D_n = 0$ for odd $n > 1$, and $D_n = (-1)^{n/2} T_{n/2}$ for even $n$. -/
theorem cnatDefect_eq (n : ℕ) :
    cnatDefect n =
      if n = 1 then 1
      else if Odd n then 0
      else (-1 : ℤ) ^ (n / 2) * (cnatTotalCount (n / 2) : ℤ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | 2 =>
      have hno : ¬ Odd 2 := by decide
      simp [hno]
    | 3 =>
      have ho3 : Odd 3 := ⟨1, rfl⟩
      simp [ho3]
    | m + 4 =>
      have hn4 : 4 ≤ m + 4 := by omega
      have hne1 : m + 4 ≠ 1 := by omega
      rcases Nat.even_or_odd (m + 4) with heven | hodd
      · have hnot_odd : ¬ Odd (m + 4) := Nat.not_odd_iff_even.mpr heven
        rcases heven with ⟨j, hj_eq⟩
        have hj2 : 2 ≤ j := by omega
        have h2j : m + 4 = 2 * j := by omega
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne1 h),
          ite_eq_right_iff.mpr fun h ↦ False.elim (hnot_odd h), h2j,
          Nat.mul_div_right j (by decide : 0 < 2)]
        exact even_step_eval hj2 (h2j ▸ ih)
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne1 h),
          ite_eq_left_iff.mpr fun h ↦ False.elim (h hodd),
          cnatDefect_rec (by omega : 2 ≤ m + 4)]
        exact Finset.sum_eq_zero fun k hk ↦ odd_step_summand_eq_zero hn4 hodd hk ih

/-- Three-branch formulation of the determinant defect formula for all $n \in \mathbb{N}$,
matching the piecewise cases $n = 1$, odd $n > 1$, and even $n$. -/
theorem cnatDefect_eq_cases (n : ℕ) :
    cnatDefect n =
      if n = 1 then 1
      else if 1 < n ∧ Odd n then 0
      else (-1 : ℤ) ^ (n / 2) * (cnatTotalCount (n / 2) : ℤ) := by
  rw [cnatDefect_eq n]
  by_cases h1 : n = 1
  · simp [h1]
  · by_cases ho : Odd n
    · have hgt1 : 1 < n := by
        rcases ho with ⟨k, rfl⟩
        omega
      simp [h1, ho, hgt1]
    · simp [h1, ho]

/-- For odd $n > 1$, the determinant defect vanishes ($D_n = 0$). -/
theorem cnatDefect_eq_zero_of_odd {n : ℕ} (hn : 1 < n) (hodd : Odd n) :
    cnatDefect n = 0 := by
  rw [cnatDefect_eq n, ite_eq_right_iff.mpr fun h ↦ by omega,
    ite_eq_left_iff.mpr fun h ↦ False.elim (h hodd)]

/-- For every even $n$, the determinant defect is $D_n = (-1)^{n/2} T_{n/2}$. -/
theorem cnatDefect_eq_of_even {n : ℕ} (heven : Even n) :
    cnatDefect n = (-1 : ℤ) ^ (n / 2) * (cnatTotalCount (n / 2) : ℤ) := by
  have hne1 : n ≠ 1 := by
    rcases heven with ⟨k, rfl⟩
    omega
  rw [cnatDefect_eq n, ite_eq_right_iff.mpr fun h ↦ False.elim (hne1 h),
    ite_eq_right_iff.mpr fun h ↦ False.elim ((Nat.not_odd_iff_even.mpr heven) h)]

/-- Indexed form of the even-size determinant defect: $D_{2j} = (-1)^j T_j$. -/
@[simp]
theorem cnatDefect_two_mul (j : ℕ) :
    cnatDefect (2 * j) = (-1 : ℤ) ^ j * (cnatTotalCount j : ℤ) := by
  simpa using cnatDefect_eq_of_even (n := 2 * j) ⟨j, by omega⟩

/-! ### Simultaneous-equation consequences for $A_n$ and $B_n$ -/

/-- For odd $n > 1$, determinants of size-$n$ CNATs are equidistributed between `1` and `-1`
($A_n = B_n$). -/
theorem cnatDetPosCount_eq_cnatDetNegCount_of_odd {n : ℕ} (hn : 1 < n) (hodd : Odd n) :
    cnatDetPosCount n = cnatDetNegCount n := by
  have h := cnatDefect_eq_zero_of_odd hn hodd
  rw [cnatDefect_def] at h
  omega

/-- For odd $n > 1$, the total number $T_n$ of size-$n$ CNATs is even. -/
theorem even_cnatTotalCount_of_odd {n : ℕ} (hn : 1 < n) (hodd : Odd n) :
    Even (cnatTotalCount n) := by
  refine ⟨cnatDetPosCount n, ?_⟩
  have hsum := cnatDetPosCount_add_cnatDetNegCount n
  rw [← cnatDetPosCount_eq_cnatDetNegCount_of_odd hn hodd] at hsum
  omega

/-- For odd $n > 1$, $A_n = T_n / 2$. -/
theorem cnatDetPosCount_eq_div_two_of_odd {n : ℕ} (hn : 1 < n) (hodd : Odd n) :
    cnatDetPosCount n = cnatTotalCount n / 2 := by
  have hsum := cnatDetPosCount_add_cnatDetNegCount n
  rw [← cnatDetPosCount_eq_cnatDetNegCount_of_odd hn hodd] at hsum
  omega

/-- For odd $n > 1$, $B_n = T_n / 2$. -/
theorem cnatDetNegCount_eq_div_two_of_odd {n : ℕ} (hn : 1 < n) (hodd : Odd n) :
    cnatDetNegCount n = cnatTotalCount n / 2 := by
  rw [← cnatDetPosCount_eq_cnatDetNegCount_of_odd hn hodd]
  exact cnatDetPosCount_eq_div_two_of_odd hn hodd

/-- For even $n$, $2 A_n = T_n + (-1)^{n/2} T_{n/2}$. -/
theorem two_mul_cnatDetPosCount_of_even {n : ℕ} (heven : Even n) :
    2 * (cnatDetPosCount n : ℤ) =
      (cnatTotalCount n : ℤ) + (-1 : ℤ) ^ (n / 2) * (cnatTotalCount (n / 2) : ℤ) := by
  rw [two_mul_cnatDetPosCount, cnatDefect_eq_of_even heven]

/-- For even $n$, $2 B_n = T_n - (-1)^{n/2} T_{n/2}$. -/
theorem two_mul_cnatDetNegCount_of_even {n : ℕ} (heven : Even n) :
    2 * (cnatDetNegCount n : ℤ) =
      (cnatTotalCount n : ℤ) - (-1 : ℤ) ^ (n / 2) * (cnatTotalCount (n / 2) : ℤ) := by
  rw [two_mul_cnatDetNegCount, cnatDefect_eq_of_even heven]

/-! ### Complete Section 3 table evaluations for $4 \le n \le 8$ -/

private lemma total_rec_vals (T : ℕ → ℕ)
    (hrec : ∀ {n : ℕ}, 2 ≤ n → T n =
      ∑ k ∈ Finset.Icc 1 (n - 1), (n - 1).choose (k - 1) * (n - 1).choose k * T k * T (n - k))
    (h1 : T 1 = 1) (h2 : T 2 = 1) (h3 : T 3 = 4) :
    T 4 = 33 ∧ T 5 = 456 ∧ T 6 = 9460 ∧ T 7 = 274800 ∧ T 8 = 10643745 := by
  have hIcc3 : Finset.Icc 1 (4 - 1) = insert 1 (insert 2 {3}) := by decide
  have h4 : T 4 = 33 := by
    rw [hrec (by decide : 2 ≤ 4), hIcc3]
    simp only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, Nat.reduceSub, h1, h2, h3]
    decide
  have hIcc4 : Finset.Icc 1 (5 - 1) = insert 1 (insert 2 (insert 3 {4})) := by decide
  have h5 : T 5 = 456 := by
    rw [hrec (by decide : 2 ≤ 5), hIcc4]
    simp only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, Nat.reduceSub, h1, h2, h3, h4]
    decide
  have hIcc5 : Finset.Icc 1 (6 - 1) = insert 1 (insert 2 (insert 3 (insert 4 {5}))) := by decide
  have h6 : T 6 = 9460 := by
    rw [hrec (by decide : 2 ≤ 6), hIcc5]
    simp only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, Nat.reduceSub,
      h1, h2, h3, h4, h5]
    decide
  have hIcc6 : Finset.Icc 1 (7 - 1) =
      insert 1 (insert 2 (insert 3 (insert 4 (insert 5 {6})))) := by decide
  have h7 : T 7 = 274800 := by
    rw [hrec (by decide : 2 ≤ 7), hIcc6]
    simp only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, Nat.reduceSub,
      h1, h2, h3, h4, h5, h6]
    decide
  have hIcc7 : Finset.Icc 1 (8 - 1) =
      insert 1 (insert 2 (insert 3 (insert 4 (insert 5 (insert 6 {7}))))) := by decide
  have h8 : T 8 = 10643745 := by
    rw [hrec (by decide : 2 ≤ 8), hIcc7]
    simp only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, Nat.reduceSub,
      h1, h2, h3, h4, h5, h6, h7]
    decide
  exact ⟨h4, h5, h6, h7, h8⟩

/-- Total number of CNATs of size `4` is $T_4 = 33$. -/
theorem cnatTotalCount_four : cnatTotalCount 4 = 33 :=
  (total_rec_vals cnatTotalCount cnatTotalCount_rec
    cnatTotalCount_one cnatTotalCount_two cnatTotalCount_three).1

/-- Determinant defect at size `4` is $D_4 = 1$. -/
theorem cnatDefect_four : cnatDefect 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, cnatDefect_two_mul, cnatTotalCount_two]
  norm_num

/-- Number of size-`4` CNATs with determinant `1` is $A_4 = 17$. -/
theorem cnatDetPosCount_four : cnatDetPosCount 4 = 17 := by
  have h := two_mul_cnatDetPosCount 4
  rw [cnatTotalCount_four, cnatDefect_four] at h
  omega

/-- Number of size-`4` CNATs with determinant `-1` is $B_4 = 16$. -/
theorem cnatDetNegCount_four : cnatDetNegCount 4 = 16 := by
  have h := two_mul_cnatDetNegCount 4
  rw [cnatTotalCount_four, cnatDefect_four] at h
  omega

/-- Total number of CNATs of size `5` is $T_5 = 456$. -/
theorem cnatTotalCount_five : cnatTotalCount 5 = 456 :=
  (total_rec_vals cnatTotalCount cnatTotalCount_rec
    cnatTotalCount_one cnatTotalCount_two cnatTotalCount_three).2.1

/-- Determinant defect at size `5` is $D_5 = 0$. -/
theorem cnatDefect_five : cnatDefect 5 = 0 :=
  cnatDefect_eq_zero_of_odd (by decide) ⟨2, rfl⟩

/-- Number of size-`5` CNATs with determinant `1` is $A_5 = 228$. -/
theorem cnatDetPosCount_five : cnatDetPosCount 5 = 228 := by
  rw [cnatDetPosCount_eq_div_two_of_odd (n := 5) (by decide) ⟨2, by decide⟩, cnatTotalCount_five]

/-- Number of size-`5` CNATs with determinant `-1` is $B_5 = 228$. -/
theorem cnatDetNegCount_five : cnatDetNegCount 5 = 228 := by
  rw [cnatDetNegCount_eq_div_two_of_odd (n := 5) (by decide) ⟨2, by decide⟩, cnatTotalCount_five]

/-- Total number of CNATs of size `6` is $T_6 = 9460$. -/
theorem cnatTotalCount_six : cnatTotalCount 6 = 9460 :=
  (total_rec_vals cnatTotalCount cnatTotalCount_rec
    cnatTotalCount_one cnatTotalCount_two cnatTotalCount_three).2.2.1

/-- Determinant defect at size `6` is $D_6 = -4$. -/
theorem cnatDefect_six : cnatDefect 6 = -4 := by
  rw [show (6 : ℕ) = 2 * 3 from rfl, cnatDefect_two_mul, cnatTotalCount_three]
  norm_num

/-- Number of size-`6` CNATs with determinant `1` is $A_6 = 4728$. -/
theorem cnatDetPosCount_six : cnatDetPosCount 6 = 4728 := by
  have h := two_mul_cnatDetPosCount 6
  rw [cnatTotalCount_six, cnatDefect_six] at h
  omega

/-- Number of size-`6` CNATs with determinant `-1` is $B_6 = 4732$. -/
theorem cnatDetNegCount_six : cnatDetNegCount 6 = 4732 := by
  have h := two_mul_cnatDetNegCount 6
  rw [cnatTotalCount_six, cnatDefect_six] at h
  omega

/-- Total number of CNATs of size `7` is $T_7 = 274800$. -/
theorem cnatTotalCount_seven : cnatTotalCount 7 = 274800 :=
  (total_rec_vals cnatTotalCount cnatTotalCount_rec
    cnatTotalCount_one cnatTotalCount_two cnatTotalCount_three).2.2.2.1

/-- Determinant defect at size `7` is $D_7 = 0$. -/
theorem cnatDefect_seven : cnatDefect 7 = 0 :=
  cnatDefect_eq_zero_of_odd (by decide) ⟨3, rfl⟩

/-- Number of size-`7` CNATs with determinant `1` is $A_7 = 137400$. -/
theorem cnatDetPosCount_seven : cnatDetPosCount 7 = 137400 := by
  rw [cnatDetPosCount_eq_div_two_of_odd (n := 7) (by decide) ⟨3, by decide⟩, cnatTotalCount_seven]

/-- Number of size-`7` CNATs with determinant `-1` is $B_7 = 137400$. -/
theorem cnatDetNegCount_seven : cnatDetNegCount 7 = 137400 := by
  rw [cnatDetNegCount_eq_div_two_of_odd (n := 7) (by decide) ⟨3, by decide⟩, cnatTotalCount_seven]

/-- Total number of CNATs of size `8` is $T_8 = 10643745$. -/
theorem cnatTotalCount_eight : cnatTotalCount 8 = 10643745 :=
  (total_rec_vals cnatTotalCount cnatTotalCount_rec
    cnatTotalCount_one cnatTotalCount_two cnatTotalCount_three).2.2.2.2

/-- Determinant defect at size `8` is $D_8 = 33$. -/
theorem cnatDefect_eight : cnatDefect 8 = 33 := by
  rw [show (8 : ℕ) = 2 * 4 from rfl, cnatDefect_two_mul, cnatTotalCount_four]
  norm_num

/-- Number of size-`8` CNATs with determinant `1` is $A_8 = 5321889$. -/
theorem cnatDetPosCount_eight : cnatDetPosCount 8 = 5321889 := by
  have h := two_mul_cnatDetPosCount 8
  rw [cnatTotalCount_eight, cnatDefect_eight] at h
  omega

/-- Number of size-`8` CNATs with determinant `-1` is $B_8 = 5321856$. -/
theorem cnatDetNegCount_eight : cnatDetNegCount 8 = 5321856 := by
  have h := two_mul_cnatDetNegCount 8
  rw [cnatTotalCount_eight, cnatDefect_eight] at h
  omega

end Papers.arxiv_2404_04058

end
