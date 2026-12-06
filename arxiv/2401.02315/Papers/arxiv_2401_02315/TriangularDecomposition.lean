module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xandru Mifsud, "Flip colouring of graphs II", arXiv:2401.02315, https://arxiv.org/abs/2401.02315.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Greedy Triangular Decomposition and Flipping-Interval Arithmetic

Greedy decomposition of natural numbers into triangular numbers $\binom{c}{2}$ with $c \ge 2$,
the quadratic upper bound $(\sum c_i - 1)^2 \le 9u$ on the resulting part sum, the sublinear bound
$\sum c_i < b$ under $2u \le b^2 - 10 b^{3/2}$, and the arithmetic existence lemma supporting the
$q(k)$ lower bound in Section 4.2 of `arXiv:2401.02315`. All declarations live inside
`namespace Papers.«arxiv-2401.02315»`.

## Main declarations

- **Greedy triangular step**: `nextTriStep`, `nextTriStep_zero`, `two_le_nextTriStep`,
  `choose_nextTriStep_le`, `lt_choose_nextTriStep_succ`, `sub_choose_nextTriStep_lt`,
  `sub_choose_nextTriStep_lt_nextTriStep`, `le_nextTriStep_of_choose_le`,
  `nextTriStep_eq_of_bounds`.
- **Greedy triangular decomposition**: `greedyTriangular`, `greedyTriangular_zero`,
  `greedyTriangular_pos`, `two_le_of_mem_greedyTriangular`, `two_le_sum_greedyTriangular`,
  `sum_choose_greedyTriangular`.
- **Part-sum bounds and parameter existence**: `sq_greedyTriangular_sum_sub_one_le`,
  `greedyTriangular_sum_lt_of_bound`, `exists_large_b_flippingInterval`.

## Source correspondence

Section 4.2 (`sections/section4.tex`) of `arXiv:2401.02315v3`:
- Greedy triangular decomposition underlying the flipping-interval construction cited in
  Theorem 4.2 (`flippingIntervalCorr`, `sections/section4.tex:38`): `nextTriStep`,
  `greedyTriangular`, `sum_choose_greedyTriangular`, `sq_greedyTriangular_sum_sub_one_le`,
  `greedyTriangular_sum_lt_of_bound`.
- Arithmetic existence of $b \ge 101$ in Theorem 4.4 (`qKLowerBound`,
  `sections/section4.tex:99`): `exists_large_b_flippingInterval`.

-/

public section

namespace Papers.arxiv_2401_02315

/-! ### 1. Greedy Triangular Step -/

section NextTriStep

private lemma choose_two_succ (c : ℕ) : (c + 1).choose 2 = c.choose 2 + c := by
  simpa [Nat.choose_one_right, Nat.add_comm] using Nat.choose_succ_succ c 1

private lemma two_mul_choose_two (c : ℕ) : 2 * c.choose 2 = c * (c - 1) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [choose_two_succ, Nat.mul_add, ih]
    cases c with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel]
      ring

private lemma lt_choose_two_add_two (u : ℕ) : u < (u + 2).choose 2 := by
  have h : 2 * (u + 2).choose 2 = (u + 2) * (u + 1) := by
    simpa using two_mul_choose_two (u + 2)
  nlinarith

private lemma le_add_two_of_choose_le {u c : ℕ} (hc : 2 ≤ c) (hcu : c.choose 2 ≤ u) :
    c ≤ u + 2 := by
  have h2 : 2 * c.choose 2 = c * (c - 1) := two_mul_choose_two c
  rcases Nat.eq_or_lt_of_le hc with rfl | hc3
  · omega
  · have : c * 2 ≤ c * (c - 1) := Nat.mul_le_mul_left c (by omega)
    omega

private def triCandSet (u : ℕ) : Finset ℕ :=
  (Finset.Icc 2 (u + 2)).filter (fun c ↦ c.choose 2 ≤ u)

private lemma two_mem_triCandSet {u : ℕ} (hu : 0 < u) : 2 ∈ triCandSet u := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩
  have h2 : Nat.choose 2 2 = 1 := by decide
  omega

/-- Largest integer `c ≥ 2` satisfying `c.choose 2 ≤ u`, or `0` when `u = 0`. -/
@[nolint defsWithUnderscore]
def nextTriStep (u : ℕ) : ℕ :=
  if hu : u = 0 then 0
  else (triCandSet u).max' ⟨2, two_mem_triCandSet (Nat.pos_of_ne_zero hu)⟩

@[simp]
theorem nextTriStep_zero : nextTriStep 0 = 0 := by
  simp [nextTriStep]

private theorem nextTriStep_pos_eq {u : ℕ} (hu : 0 < u) :
    nextTriStep u = (triCandSet u).max' ⟨2, two_mem_triCandSet hu⟩ := by
  simp [nextTriStep, hu.ne']

private theorem nextTriStep_mem_triCandSet {u : ℕ} (hu : 0 < u) :
    nextTriStep u ∈ triCandSet u := by
  rw [nextTriStep_pos_eq hu]
  exact Finset.max'_mem _ _

/-- For `u > 0`, the greedy triangular step `nextTriStep u` is at least `2`. -/
theorem two_le_nextTriStep {u : ℕ} (hu : 0 < u) : 2 ≤ nextTriStep u := by
  have hmem := Finset.mem_filter.mp (nextTriStep_mem_triCandSet hu)
  exact (Finset.mem_Icc.mp hmem.1).1

/-- The triangular number `(nextTriStep u).choose 2` never exceeds `u`. -/
theorem choose_nextTriStep_le (u : ℕ) : (nextTriStep u).choose 2 ≤ u := by
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · simp
  · exact (Finset.mem_filter.mp (nextTriStep_mem_triCandSet hu)).2

/-- For `u > 0`, `nextTriStep u` is maximal: `u < (nextTriStep u + 1).choose 2`. -/
theorem lt_choose_nextTriStep_succ {u : ℕ} (hu : 0 < u) :
    u < (nextTriStep u + 1).choose 2 := by
  by_contra hle
  push Not at hle
  have hmem := Finset.mem_filter.mp (nextTriStep_mem_triCandSet hu)
  have hle_add : nextTriStep u ≤ u + 2 := (Finset.mem_Icc.mp hmem.1).2
  have hlt_add : nextTriStep u < u + 2 := by
    rcases Nat.lt_or_eq_of_le hle_add with hlt | heq
    · exact hlt
    · exfalso
      have h1 : (nextTriStep u).choose 2 ≤ u := hmem.2
      rw [heq] at h1
      have h2 : u < (u + 2).choose 2 := lt_choose_two_add_two u
      omega
  have hsucc_mem : nextTriStep u + 1 ∈ triCandSet u :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by have := two_le_nextTriStep hu; omega, by omega⟩, hle⟩
  have hmax : nextTriStep u + 1 ≤ nextTriStep u := by
    calc
      nextTriStep u + 1 ≤ (triCandSet u).max' ⟨2, two_mem_triCandSet hu⟩ :=
        Finset.le_max' _ _ hsucc_mem
      _ = nextTriStep u := (nextTriStep_pos_eq hu).symm
  omega

/-- For `u > 0`, subtracting `(nextTriStep u).choose 2` strictly decreases `u`. -/
theorem sub_choose_nextTriStep_lt {u : ℕ} (hu : 0 < u) :
    u - (nextTriStep u).choose 2 < u := by
  have h2 : 2 ≤ nextTriStep u := two_le_nextTriStep hu
  have h1 : 1 ≤ (nextTriStep u).choose 2 := by
    have : Nat.choose 2 2 ≤ (nextTriStep u).choose 2 := Nat.choose_le_choose 2 h2
    have h22 : Nat.choose 2 2 = 1 := by decide
    omega
  omega

/-- For `u > 0`, the remainder `u - (nextTriStep u).choose 2` is strictly smaller than
`nextTriStep u`. -/
theorem sub_choose_nextTriStep_lt_nextTriStep {u : ℕ} (hu : 0 < u) :
    u - (nextTriStep u).choose 2 < nextTriStep u := by
  have hlt := lt_choose_nextTriStep_succ hu
  have h2 := two_le_nextTriStep hu
  rw [choose_two_succ] at hlt
  omega

/-- Any `c ≥ 2` with `c.choose 2 ≤ u` satisfies `c ≤ nextTriStep u`. -/
theorem le_nextTriStep_of_choose_le {u c : ℕ} (hc : 2 ≤ c) (hcu : c.choose 2 ≤ u) :
    c ≤ nextTriStep u := by
  have h1 : 1 ≤ c.choose 2 := by
    have : Nat.choose 2 2 ≤ c.choose 2 := Nat.choose_le_choose 2 hc
    have h22 : Nat.choose 2 2 = 1 := by decide
    omega
  have hu : 0 < u := lt_of_lt_of_le (by omega) hcu
  have hmem : c ∈ triCandSet u :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hc, le_add_two_of_choose_le hc hcu⟩, hcu⟩
  rw [nextTriStep_pos_eq hu]
  exact Finset.le_max' _ _ hmem

/-- Exact characterization of `nextTriStep u` by the bracketing inequalities
`c.choose 2 ≤ u < (c + 1).choose 2` for `c ≥ 2`. -/
theorem nextTriStep_eq_of_bounds {u c : ℕ} (hc : 2 ≤ c) (hlo : c.choose 2 ≤ u)
    (hhi : u < (c + 1).choose 2) : nextTriStep u = c := by
  have hle : c ≤ nextTriStep u := le_nextTriStep_of_choose_le hc hlo
  by_contra hne
  have hlt : c + 1 ≤ nextTriStep u := by omega
  have hmon : (c + 1).choose 2 ≤ (nextTriStep u).choose 2 := Nat.choose_le_choose 2 hlt
  have hstep : (nextTriStep u).choose 2 ≤ u := choose_nextTriStep_le u
  omega

end NextTriStep

/-! ### 2. Greedy Triangular Decomposition -/

section GreedyList

/-- Greedy decomposition of `u : ℕ` into integers `c ≥ 2` whose triangular numbers `c.choose 2`
sum to `u`. -/
@[nolint defsWithUnderscore]
def greedyTriangular : ℕ → List ℕ
  | 0 => []
  | u + 1 => nextTriStep (u + 1) :: greedyTriangular (u + 1 - (nextTriStep (u + 1)).choose 2)
termination_by u => u
decreasing_by
  exact sub_choose_nextTriStep_lt (Nat.succ_pos u)

@[simp]
theorem greedyTriangular_zero : greedyTriangular 0 = [] := by
  rw [greedyTriangular]

/-- Recursive unfolding of `greedyTriangular u` for `u > 0`. -/
theorem greedyTriangular_pos {u : ℕ} (hu : 0 < u) :
    greedyTriangular u =
      nextTriStep u :: greedyTriangular (u - (nextTriStep u).choose 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne'
  rw [greedyTriangular]

/-- Every element of `greedyTriangular u` is at least `2`. -/
theorem two_le_of_mem_greedyTriangular {u c : ℕ} (hc : c ∈ greedyTriangular u) : 2 ≤ c := by
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    rcases Nat.eq_zero_or_pos u with rfl | hu
    · simp at hc
    · rw [greedyTriangular_pos hu] at hc
      rcases List.mem_cons.mp hc with rfl | htail
      · exact two_le_nextTriStep hu
      · exact ih _ (sub_choose_nextTriStep_lt hu) htail

/-- For `u > 0`, the sum of parts in `greedyTriangular u` is at least `2`. -/
theorem two_le_sum_greedyTriangular {u : ℕ} (hu : 0 < u) :
    2 ≤ (greedyTriangular u).sum := by
  rw [greedyTriangular_pos hu, List.sum_cons]
  have := two_le_nextTriStep hu
  omega

/-- The triangular numbers `c.choose 2` of the parts in `greedyTriangular u` sum back to `u`. -/
theorem sum_choose_greedyTriangular (u : ℕ) :
    ((greedyTriangular u).map (fun c ↦ c.choose 2)).sum = u := by
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    rcases Nat.eq_zero_or_pos u with rfl | hu
    · simp
    · rw [greedyTriangular_pos hu, List.map_cons, List.sum_cons]
      rw [ih _ (sub_choose_nextTriStep_lt hu)]
      have hle := choose_nextTriStep_le u
      omega

end GreedyList

/-! ### 3. Quadratic Upper Bound on the Part Sum -/

section SumUpperBound

private lemma greedyTriangular_1 : greedyTriangular 1 = [2] := by
  have h : nextTriStep 1 = 2 := nextTriStep_eq_of_bounds (by decide) (by decide) (by decide)
  rw [greedyTriangular_pos (by decide), h]
  simp

private lemma greedyTriangular_2 : greedyTriangular 2 = [2, 2] := by
  have h : nextTriStep 2 = 2 := nextTriStep_eq_of_bounds (by decide) (by decide) (by decide)
  rw [greedyTriangular_pos (by decide), h]
  simpa using greedyTriangular_1

private lemma greedyTriangular_3 : greedyTriangular 3 = [3] := by
  have h : nextTriStep 3 = 3 := nextTriStep_eq_of_bounds (by decide) (by decide) (by decide)
  rw [greedyTriangular_pos (by decide), h]
  simp

private lemma greedyTriangular_sum_sq_lt_ten {u : ℕ} (hu0 : 0 < u) (hu10 : u < 10) :
    ((greedyTriangular u).sum - 1) ^ 2 ≤ 9 * u := by
  have h42 : Nat.choose 4 2 = 6 := by decide
  have hcases :
      u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 8 ∨ u = 9 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [greedyTriangular_1]
  · simp [greedyTriangular_2]
  · simp [greedyTriangular_3]
  · have h : nextTriStep 4 = 3 := nextTriStep_eq_of_bounds (by decide) (by decide) (by decide)
    rw [greedyTriangular_pos (by decide), h]
    simp [greedyTriangular_1]
  · have h : nextTriStep 5 = 3 := nextTriStep_eq_of_bounds (by decide) (by decide) (by decide)
    rw [greedyTriangular_pos (by decide), h]
    simp [greedyTriangular_2]
  · have h : nextTriStep 6 = 4 := nextTriStep_eq_of_bounds (by decide) (by decide) (by decide)
    rw [greedyTriangular_pos (by decide), h, h42]
    simp
  · have h : nextTriStep 7 = 4 := nextTriStep_eq_of_bounds (by decide) (by decide) (by decide)
    rw [greedyTriangular_pos (by decide), h, h42]
    simp [greedyTriangular_1]
  · have h : nextTriStep 8 = 4 := nextTriStep_eq_of_bounds (by decide) (by decide) (by decide)
    rw [greedyTriangular_pos (by decide), h, h42]
    simp [greedyTriangular_2]
  · have h : nextTriStep 9 = 4 := nextTriStep_eq_of_bounds (by decide) (by decide) (by decide)
    rw [greedyTriangular_pos (by decide), h, h42]
    simp [greedyTriangular_3]

private lemma mul_sub_one_le_sq_seven_sub_nine {c : ℕ} (hc : 5 ≤ c) :
    144 * (c - 1) ≤ (7 * c - 9) ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hc
  have h1 : 144 * (k + 5 - 1) = 144 * k + 576 := by omega
  have h2 : 7 * (k + 5) - 9 = 7 * k + 26 := by omega
  rw [h1, h2]
  nlinarith

/-- For every `u > 0`, the sum of parts in `greedyTriangular u` satisfies
`((greedyTriangular u).sum - 1) ^ 2 ≤ 9 * u`. -/
theorem sq_greedyTriangular_sum_sub_one_le {u : ℕ} (hu : 0 < u) :
    ((greedyTriangular u).sum - 1) ^ 2 ≤ 9 * u := by
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    by_cases hu10 : u < 10
    · exact greedyTriangular_sum_sq_lt_ten hu hu10
    · have h10 : 10 ≤ u := by omega
      set c := nextTriStep u
      set r := u - c.choose 2
      have hc5 : 5 ≤ c := le_nextTriStep_of_choose_le (by decide) (by
        have : Nat.choose 5 2 = 10 := by decide
        omega)
      have hcu : c.choose 2 ≤ u := choose_nextTriStep_le u
      have hr_lt_u : r < u := sub_choose_nextTriStep_lt hu
      have hr_lt_c : r < c := sub_choose_nextTriStep_lt_nextTriStep hu
      have hu_eq : u = c.choose 2 + r := by omega
      have hsum : (greedyTriangular u).sum = c + (greedyTriangular r).sum := by
        rw [greedyTriangular_pos hu, List.sum_cons]
      rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
      · rw [hsum, hr0, greedyTriangular_zero, List.sum_nil, add_zero]
        have h2c : 2 * c.choose 2 = c * (c - 1) := two_mul_choose_two c
        have hmul_lin : 2 * (c - 1) ≤ 9 * c := by omega
        have hmul_c : (c - 1) * (2 * (c - 1)) ≤ (c - 1) * (9 * c) :=
          Nat.mul_le_mul_left (c - 1) hmul_lin
        have hmul : 2 * (c - 1) ^ 2 ≤ 2 * (9 * u) := by
          have h9 : 2 * (c - 1) ^ 2 ≤ 9 * (c * (c - 1)) := by linarith
          rw [← h2c] at h9
          omega
        exact Nat.le_of_mul_le_mul_left hmul (by decide)
      · have hIH : ((greedyTriangular r).sum - 1) ^ 2 ≤ 9 * r := ih r hr_lt_u hr_pos
        have hSr2 : 2 ≤ (greedyTriangular r).sum := two_le_sum_greedyTriangular hr_pos
        set t := (greedyTriangular r).sum - 1
        have hsum_sub : (greedyTriangular u).sum - 1 = c + t := by
          rw [hsum]
          omega
        rw [hsum_sub]
        have ht_le : t ^ 2 ≤ 9 * (c - 1) := by
          have : r ≤ c - 1 := by omega
          nlinarith
        have h4t_sq : (4 * t) ^ 2 ≤ (7 * c - 9) ^ 2 := by
          calc
            (4 * t) ^ 2 = 16 * t ^ 2 := by ring
            _ ≤ 16 * (9 * (c - 1)) := by omega
            _ = 144 * (c - 1) := by ring
            _ ≤ (7 * c - 9) ^ 2 := mul_sub_one_le_sq_seven_sub_nine hc5
        have h4t : 4 * t ≤ 7 * c - 9 := by
          by_contra hlt
          have : 7 * c - 9 < 4 * t := by omega
          nlinarith
        have h4ct : 4 * c * t ≤ c * (7 * c - 9) := by
          calc
            4 * c * t = c * (4 * t) := by ring
            _ ≤ c * (7 * c - 9) := Nat.mul_le_mul_left c h4t
        have h97 : 9 ≤ 7 * c := by omega
        have h9c7 : 9 * c ≤ 7 * c ^ 2 := by nlinarith
        have hc79 : c * (7 * c - 9) = 7 * c ^ 2 - 9 * c := by
          zify [h97, h9c7]
          ring
        have h2c : 2 * c.choose 2 = c * (c - 1) := two_mul_choose_two c
        have hc1 : 1 ≤ c := by omega
        have h9c2 : 9 * c ≤ 9 * c ^ 2 := by nlinarith
        have h9c : 9 * c ^ 2 - 9 * c = 9 * (2 * c.choose 2) := by
          rw [h2c]
          zify [hc1, h9c2]
          ring
        have hmul : 2 * (c + t) ^ 2 ≤ 2 * (9 * u) := by
          calc
            2 * (c + t) ^ 2 = 2 * c ^ 2 + 4 * c * t + 2 * t ^ 2 := by ring
            _ ≤ 2 * c ^ 2 + (7 * c ^ 2 - 9 * c) + 2 * (9 * r) := by omega
            _ = (9 * c ^ 2 - 9 * c) + 18 * r := by omega
            _ = 9 * (2 * c.choose 2) + 18 * r := by rw [h9c]
            _ = 2 * (9 * (c.choose 2 + r)) := by ring
            _ = 2 * (9 * u) := by rw [← hu_eq]
        exact Nat.le_of_mul_le_mul_left hmul (by decide)

end SumUpperBound

/-! ### 4. Sublinear Part-Sum Bound and Arithmetic Existence -/

section SublinearBound

private lemma rpow_three_div_two_eq_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [Real.zero_rpow (by norm_num : ((3 : ℝ) / 2) ≠ 0)]
  · have hsplit : ((3 : ℝ) / 2) = 1 + 1 / 2 := by norm_num
    rw [hsplit, Real.rpow_add hx_pos, Real.rpow_one, Real.sqrt_eq_rpow]

/-- If `b ≥ 101` and `2 * u ≤ b ^ 2 - 10 * b ^ (3 / 2)`, then `(greedyTriangular u).sum < b`. -/
theorem greedyTriangular_sum_lt_of_bound {b u : ℕ} (hb : 101 ≤ b)
    (hu : (2 : ℝ) * u ≤ (b : ℝ) ^ 2 - 10 * (b : ℝ) ^ ((3 : ℝ) / 2)) :
    (greedyTriangular u).sum < b := by
  rcases Nat.eq_zero_or_pos u with rfl | hu_pos
  · simp
    omega
  · set c := nextTriStep u
    set r := u - c.choose 2
    have hbR : (101 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    have hb0 : (0 : ℝ) ≤ (b : ℝ) := by linarith
    set sb := Real.sqrt (b : ℝ)
    have hsb0 : 0 ≤ sb := Real.sqrt_nonneg _
    have hsb_sq : sb ^ 2 = (b : ℝ) := Real.sq_sqrt hb0
    have hsb10 : (10 : ℝ) ≤ sb := by nlinarith
    have hrpow : (b : ℝ) ^ ((3 : ℝ) / 2) = (b : ℝ) * sb :=
      rpow_three_div_two_eq_mul_sqrt hb0
    have hu' : (2 : ℝ) * (u : ℝ) ≤ (b : ℝ) ^ 2 - 10 * (b : ℝ) * sb := by
      rw [hrpow] at hu
      linarith
    have hc2 : 2 ≤ c := two_le_nextTriStep hu_pos
    have hcu : c.choose 2 ≤ u := choose_nextTriStep_le u
    have h2cu : c * (c - 1) ≤ 2 * u := by
      rw [← two_mul_choose_two c]
      exact Nat.mul_le_mul_left 2 hcu
    have h2cuR : (c : ℝ) * ((c : ℝ) - 1) ≤ (2 : ℝ) * (u : ℝ) := by
      have hc1 : 1 ≤ c := by omega
      have hcast : ((c * (c - 1) : ℕ) : ℝ) ≤ ((2 * u : ℕ) : ℝ) := by exact_mod_cast h2cu
      push_cast [hc1] at hcast
      exact hcast
    have hc_lt : (c : ℝ) < (b : ℝ) - 5 * sb + 1 := by
      by_contra hle
      push Not at hle
      have hsub : (b : ℝ) - 5 * sb ≤ (c : ℝ) - 1 := by linarith
      have hnonneg : 0 ≤ (b : ℝ) - 5 * sb := by nlinarith
      have hprod : ((b : ℝ) - 5 * sb + 1) * ((b : ℝ) - 5 * sb) ≤ (c : ℝ) * ((c : ℝ) - 1) := by
        nlinarith
      have hexp :
          ((b : ℝ) - 5 * sb + 1) * ((b : ℝ) - 5 * sb) =
            (b : ℝ) ^ 2 - 10 * (b : ℝ) * sb + (26 * sb ^ 2 - 5 * sb) := by
        rw [← hsb_sq]
        ring
      have hpos : 0 < 26 * sb ^ 2 - 5 * sb := by nlinarith
      linarith
    have hcb_R : (c : ℝ) < (b : ℝ) := by linarith
    have hcb : c < b := by exact_mod_cast hcb_R
    have hrc : r < c := sub_choose_nextTriStep_lt_nextTriStep hu_pos
    have hrb : r < b := lt_trans hrc hcb
    have hsum : (greedyTriangular u).sum = c + (greedyTriangular r).sum := by
      rw [greedyTriangular_pos hu_pos, List.sum_cons]
    have hr_bound : ((greedyTriangular r).sum : ℝ) < 1 + 3 * sb := by
      rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
      · rw [hr0, greedyTriangular_zero, List.sum_nil]
        norm_num
        linarith
      · set sr := (greedyTriangular r).sum
        have hsr1 : 1 ≤ sr := by
          have := two_le_sum_greedyTriangular hr_pos
          omega
        have hsqN : (sr - 1) ^ 2 ≤ 9 * r := sq_greedyTriangular_sum_sub_one_le hr_pos
        have hltN : (sr - 1) ^ 2 < 9 * b := lt_of_le_of_lt hsqN (by omega)
        have hltR : ((sr : ℝ) - 1) ^ 2 < (3 * sb) ^ 2 := by
          have hcast : (((sr - 1) ^ 2 : ℕ) : ℝ) < ((9 * b : ℕ) : ℝ) := by exact_mod_cast hltN
          push_cast [hsr1] at hcast
          have : (3 * sb) ^ 2 = 9 * (b : ℝ) := by rw [mul_pow, hsb_sq]; ring
          linarith
        have hlin : (sr : ℝ) - 1 < 3 * sb := by nlinarith
        linarith
    have htotalR : ((greedyTriangular u).sum : ℝ) < (b : ℝ) := by
      have hcast : ((greedyTriangular u).sum : ℝ) = (c : ℝ) + ((greedyTriangular r).sum : ℝ) := by
        exact_mod_cast hsum
      linarith
    exact_mod_cast htotalR

/-- Existence of a sufficiently large `b ≥ 101` satisfying the triangular-interval and gap-degree
conditions needed for Theorem 4.4 (`qKLowerBound`, `sections/section4.tex:99`, with
`1 < q` and `4 * q < k`). -/
theorem exists_large_b_flippingInterval (q k : ℕ) (hq : 1 < q) (hk : 4 * q < k) :
    ∃ b : ℕ, 101 ≤ b ∧
      q - 1 ≤ Nat.floor (((b : ℝ) ^ 2 - 10 * (b : ℝ) ^ ((3 : ℝ) / 2)) / 4) ∧
      1 + q * (q - 1) + 5 * (k - q).choose 2 < b * (k - 4 * q) := by
  let b : ℕ := 10000 + 4 * q + 1 + q * (q - 1) + 5 * (k - q).choose 2
  refine ⟨b, ?_, ?_, ?_⟩
  · dsimp [b]
    omega
  · have hb_ge : 10000 ≤ b := by
      dsimp [b]
      omega
    have h4q_le : 4 * q ≤ b := by
      dsimp [b]
      omega
    have hbR : (10000 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_ge
    have h4qR : 4 * (q : ℝ) ≤ (b : ℝ) := by exact_mod_cast h4q_le
    have hq1_le : ((q - 1 : ℕ) : ℝ) ≤ (q : ℝ) := by
      have hq1 : 1 ≤ q := by omega
      push_cast [hq1]
      linarith
    set sb := Real.sqrt (b : ℝ)
    have hsb0 : 0 ≤ sb := Real.sqrt_nonneg _
    have hsb_sq : sb ^ 2 = (b : ℝ) := Real.sq_sqrt (by linarith)
    have h100_sb : 100 * sb ≤ (b : ℝ) := by
      have hsq : (100 * sb) ^ 2 ≤ (b : ℝ) ^ 2 := by
        calc
          (100 * sb) ^ 2 = 10000 * sb ^ 2 := by ring
          _ = 10000 * (b : ℝ) := by rw [hsb_sq]
          _ ≤ (b : ℝ) * (b : ℝ) := mul_le_mul_of_nonneg_right hbR (by linarith)
          _ = (b : ℝ) ^ 2 := by ring
      nlinarith
    have h100_bsb : 100 * (b : ℝ) * sb ≤ (b : ℝ) ^ 2 := by
      calc
        100 * (b : ℝ) * sb = (b : ℝ) * (100 * sb) := by ring
        _ ≤ (b : ℝ) * (b : ℝ) := mul_le_mul_of_nonneg_left h100_sb (by linarith)
        _ = (b : ℝ) ^ 2 := by ring
    have hrpow : (b : ℝ) ^ ((3 : ℝ) / 2) = (b : ℝ) * sb :=
      rpow_three_div_two_eq_mul_sqrt (by linarith)
    have hbound :
        ((q - 1 : ℕ) : ℝ) ≤ ((b : ℝ) ^ 2 - 10 * (b : ℝ) ^ ((3 : ℝ) / 2)) / 4 := by
      rw [hrpow]
      have h9b2 : 10 * (b : ℝ) ≤ 9 * (b : ℝ) ^ 2 := by nlinarith
      linarith
    exact Nat.le_floor hbound
  · have hlt : 1 + q * (q - 1) + 5 * (k - q).choose 2 < b := by
      dsimp [b]
      omega
    have hk_pos : 1 ≤ k - 4 * q := by omega
    calc
      1 + q * (q - 1) + 5 * (k - q).choose 2 < b := hlt
      _ = b * 1 := (Nat.mul_one b).symm
      _ ≤ b * (k - 4 * q) := Nat.mul_le_mul_left b hk_pos

end SublinearBound

end Papers.arxiv_2401_02315
