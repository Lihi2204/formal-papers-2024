module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Bovier, Lisa Hartung, Frank den
   Hollander, "Self-repellent branching random walk", arXiv:2407.15533,
   https://arxiv.org/abs/2407.15533. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2407_15533.Monotonicity

/-!
# Self-Repellent Branching Random Walk: Explicit Tree Dirichlet Solutions

Closed-form solutions, horizon approximations, particle-spacing lower bounds, and spread-out
cost estimates for the tree Dirichlet problem on the binary branching tree (`arXiv:2407.15533`,
`explosion-arxiv.tex`, Sections 2.1 and 3.3; see `OddDirichlet.lean` for the symmetric odd
lattice profile). Formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2407_15533.dirichletCoeff`, `dirichletSol`, `isTreeHarmonic_dirichletSol`,
  `eq_dirichletSol_of_isTreeHarmonic`, `treeIncr_eq_of_isTreeHarmonic`: general tree Dirichlet
  solution in terms of descendant boundary sums.
* `Papers.arxiv_2407_15533.dirichletApprox`, `dirichletApprox_bounds`: two-sided horizon
  approximation for nonnegative boundary data.
* `Papers.arxiv_2407_15533.linearBoundary`, `linearDirichletSol`,
  `isTreeHarmonic_linearDirichletSol`, `treeIncr_linearDirichletSol`,
  `abs_sub_linearDirichletSol_ge`, `spreadCost_linearDirichletSol_le`: exact closed-form solution,
  $\varepsilon$-spacing, and spread-out cost bound for the linear profile.

## Source correspondence

* `\label{solution.1}`, `\label{solution.22}` (lines 659–708):
  `dirichletCoeff`, `dirichletSol`, `isTreeHarmonic_dirichletSol`,
  `eq_dirichletSol_of_isTreeHarmonic`, `treeIncr_eq_of_isTreeHarmonic`.
* `\label{solution.201}`, `\label{error.1}` (lines 712–735):
  `dirichletApprox`, `dirichletApprox_bounds`.
* `\label{linear.101}` (lines 1244–1247): `linearBoundary`, `linearDirichletSol`,
  `isTreeHarmonic_linearDirichletSol`, `abs_sub_linearDirichletSol_ge`,
  `spreadCost_linearDirichletSol_le`.

## Formalization Notes

* In `\label{solution.1}` (`explosion-arxiv.tex` line 660), the source writes
  $b_n = (2^{M-n}-1)^{-1}$ instead of $b_n = (2^{M-n+1}-1)^{-1}$ (from the missing $j = n$ term
  in `\label{lisa.104}`), which is singular at $n = M$ and reverses `\label{error.1}`;
  `dirichletCoeff` uses $b_n = (2^{M-n+1}-1)^{-1}$ and `dirichletApprox_bounds` establishes
  $h(z) \le \bar{h}(z) \le (1 + 2^{-(M-|z|-1)}) h(z)$ for $1 \le |z| < M$.
-/

public section

namespace Papers.arxiv_2407_15533

/-! ### Shared arithmetic and summation helpers -/

private lemma two_pow_sub_one_pos (k : ℕ) : (0 : ℝ) < (2 : ℝ) ^ (k + 1) - 1 := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  rw [pow_succ']; linarith

private lemma geom_sum_two_pow_real (m : ℕ) :
    ∑ r ∈ Finset.range m, (2 : ℝ) ^ r = (2 : ℝ) ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ']; ring

private lemma sum_Icc_rev (a b : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc a b, f k = ∑ k ∈ Finset.Icc a b, f (a + b - k) :=
  Finset.sum_bij (fun k _ ↦ a + b - k)
    (fun k hk ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hk; omega,
      by have := Finset.mem_Icc.mp hk; omega⟩)
    (fun _ hk₁ _ hk₂ heq ↦ by
      have := Finset.mem_Icc.mp hk₁; have := Finset.mem_Icc.mp hk₂; omega)
    (fun k hk ↦ ⟨a + b - k, Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hk; omega,
      by have := Finset.mem_Icc.mp hk; omega⟩, by have := Finset.mem_Icc.mp hk; omega⟩)
    (fun k hk ↦ by have := Finset.mem_Icc.mp hk; congr 1; omega)

private lemma sum_Icc_shift (a b : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc a b, f j = ∑ r ∈ Finset.range (b + 1 - a), f (a + r) :=
  Finset.sum_bij (fun j _ ↦ j - a)
    (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
    (fun _ hj₁ _ hj₂ heq ↦ by
      have := Finset.mem_Icc.mp hj₁; have := Finset.mem_Icc.mp hj₂; omega)
    (fun r hr ↦ ⟨a + r, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hr; omega⟩,
      by omega⟩)
    (fun j hj ↦ by have := Finset.mem_Icc.mp hj; congr 1; omega)

private lemma geom_sum_Icc_two_pow_sub (a b : ℕ) (hab : a ≤ b) :
    ∑ j ∈ Finset.Icc a b, (2 : ℝ) ^ (b - j) = (2 : ℝ) ^ (b - a + 1) - 1 := by
  rw [sum_Icc_rev, sum_Icc_shift, show b + 1 - a = b - a + 1 by omega]
  have hc : ∑ r ∈ Finset.range (b - a + 1), (2 : ℝ) ^ (b - (a + b - (a + r))) =
      ∑ r ∈ Finset.range (b - a + 1), (2 : ℝ) ^ r :=
    Finset.sum_congr rfl fun r hr ↦ congrArg ((2 : ℝ) ^ ·)
      (by have := Finset.mem_range.mp hr; omega)
  rw [hc, geom_sum_two_pow_real]

private lemma geom_sum_Icc_two_pow_neg {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ j ∈ Finset.Icc a b, (2 : ℝ) ^ (-(j : ℤ)) =
      (2 : ℝ) ^ (-((a : ℤ) - 1)) - (2 : ℝ) ^ (-(b : ℤ)) := by
  rw [sum_Icc_rev, sum_Icc_shift, show b + 1 - a = b - a + 1 by omega]
  have hc : ∑ r ∈ Finset.range (b - a + 1), (2 : ℝ) ^ (-((a + b - (a + r) : ℕ) : ℤ)) =
      (2 : ℝ) ^ (-(b : ℤ)) * ∑ r ∈ Finset.range (b - a + 1), (2 : ℝ) ^ r := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr' := Finset.mem_range.mp hr
    rw [show -((a + b - (a + r) : ℕ) : ℤ) = -(b : ℤ) + (r : ℤ) by omega,
      zpow_add₀ (by norm_num), zpow_natCast]
  rw [hc, geom_sum_two_pow_real, mul_sub, mul_one, ← zpow_natCast (2 : ℝ) (b - a + 1),
    ← zpow_add₀ (by norm_num)]
  congr 2; omega

private lemma sum_Icc_const_real {a b : ℕ} (hab : a ≤ b) (c : ℝ) :
    ∑ _j ∈ Finset.Icc a b, c = ((b : ℝ) - a + 1) * c := by
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_add,
    Nat.cast_one]
  ring

private lemma coeff_sub_half_bounds {M j : ℕ} (hj : j ≤ M) :
    0 ≤ (2 : ℝ) ^ (M - j) / ((2 : ℝ) ^ (M - j + 1) - 1) - 1 / 2 ∧
      (2 : ℝ) ^ (M - j) / ((2 : ℝ) ^ (M - j + 1) - 1) - 1 / 2 ≤
        (1 / 2 : ℝ) * (2 : ℝ) ^ (-((M : ℤ) - j)) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (M - j + 1) - 1 := two_pow_sub_one_pos (M - j)
  have hp : (2 : ℝ) ^ (M - j + 1) = 2 * (2 : ℝ) ^ (M - j) := pow_succ' 2 (M - j)
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (M - j) := one_le_pow₀ (by norm_num)
  have hpos_mj : (0 : ℝ) < (2 : ℝ) ^ (M - j) := by positivity
  refine ⟨by rw [sub_nonneg, le_div_iff₀ hpos]; linarith, ?_⟩
  rw [show -((M : ℤ) - j) = -((M - j : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
  field_simp [hpos.ne', hpos_mj.ne']; rw [hp]; nlinarith

/-! ### Explicit solution of the general tree Dirichlet problem -/

/-- Dirichlet recursion coefficient $b_n = (2^{M - n + 1} - 1)^{-1}$. -/
noncomputable def dirichletCoeff (M n : ℕ) : ℝ := ((2 : ℝ) ^ (M - n + 1) - 1)⁻¹

/-- Unfolding identity for `dirichletCoeff`. -/
theorem dirichletCoeff_def (M n : ℕ) :
    dirichletCoeff M n = ((2 : ℝ) ^ (M - n + 1) - 1)⁻¹ := by rfl

/-- `dirichletCoeff M n` is strictly positive for all `M` and `n`. -/
theorem dirichletCoeff_pos (M n : ℕ) : 0 < dirichletCoeff M n :=
  inv_pos.mpr (two_pow_sub_one_pos (M - n))

/-- At `n = M`, `dirichletCoeff M M = 1`. -/
@[simp]
theorem dirichletCoeff_self (M : ℕ) : dirichletCoeff M M = 1 := by
  simp [dirichletCoeff_def]; norm_num

/-- Explicit closed-form solution of the tree Dirichlet problem on $\mathbb{T}^{(M)}$ with
boundary data `u`. -/
noncomputable def dirichletSol (u : List Bool → ℝ) (M : ℕ) (z : List Bool) : ℝ :=
  if z.length = 0 then 0
  else if z.length ≤ M then
    let n := z.length
    dirichletCoeff M n * descendantBoundarySum u M z +
      ((2 : ℝ) ^ (M - n) - 1) * ∑ k ∈ Finset.Icc 1 (n - 1),
        (((2 : ℝ) ^ (M - k + 1) - 1) * ((2 : ℝ) ^ (M - k) - 1))⁻¹ *
          descendantBoundarySum u M (z.take k)
  else u z

/-- Unfolding identity for `dirichletSol`. -/
theorem dirichletSol_def (u : List Bool → ℝ) (M : ℕ) (z : List Bool) :
    dirichletSol u M z =
      if z.length = 0 then 0
      else if z.length ≤ M then
        let n := z.length
        dirichletCoeff M n * descendantBoundarySum u M z +
          ((2 : ℝ) ^ (M - n) - 1) * ∑ k ∈ Finset.Icc 1 (n - 1),
            (((2 : ℝ) ^ (M - k + 1) - 1) * ((2 : ℝ) ^ (M - k) - 1))⁻¹ *
              descendantBoundarySum u M (z.take k)
      else u z := by rfl

/-- At the root `[]`, `dirichletSol u M [] = 0`. -/
@[simp, grind =]
theorem dirichletSol_nil (u : List Bool → ℝ) (M : ℕ) : dirichletSol u M [] = 0 := by
  simp [dirichletSol_def]

/-- Evaluation of `dirichletSol u M z` for `1 ≤ z.length ≤ M`. -/
theorem dirichletSol_apply_of_length_le (u : List Bool → ℝ) {M : ℕ} {z : List Bool}
    (hz1 : 1 ≤ z.length) (hzM : z.length ≤ M) :
    dirichletSol u M z =
      dirichletCoeff M z.length * descendantBoundarySum u M z +
        ((2 : ℝ) ^ (M - z.length) - 1) * ∑ k ∈ Finset.Icc 1 (z.length - 1),
          (((2 : ℝ) ^ (M - k + 1) - 1) * ((2 : ℝ) ^ (M - k) - 1))⁻¹ *
            descendantBoundarySum u M (z.take k) := by
  simp only [dirichletSol_def, show z.length ≠ 0 by omega, hzM, ↓reduceIte]

private lemma dirichletSol_dropLast_eq (u : List Bool → ℝ) {M : ℕ} {z : List Bool}
    (hz1 : 1 ≤ z.length) (hzM : z.length ≤ M) :
    dirichletSol u M z.dropLast =
      ((2 : ℝ) ^ (M - z.length + 1) - 1) * ∑ k ∈ Finset.Icc 1 (z.length - 1),
        (((2 : ℝ) ^ (M - k + 1) - 1) * ((2 : ℝ) ^ (M - k) - 1))⁻¹ *
          descendantBoundarySum u M (z.take k) := by
  set n := z.length
  rcases eq_or_lt_of_le hz1 with hn1 | hn2
  · have hnil : z.dropLast = [] := List.length_eq_zero_iff.mp (by simp [n, ← hn1])
    rw [← hn1, hnil]; simp
  · rw [dirichletSol_apply_of_length_le u (by simp; omega) (by simp; omega),
      show z.dropLast.length = n - 1 by simp [n], show M - (n - 1) = M - n + 1 by omega,
      show Finset.Icc 1 (n - 1) = insert (n - 1) (Finset.Icc 1 (n - 1 - 1)) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp; omega),
      Finset.sum_congr rfl fun k hk ↦ by
        rw [List.dropLast_eq_take, List.take_take,
          Nat.min_eq_left (by have := (Finset.mem_Icc.mp hk).2; omega)],
      List.dropLast_eq_take]
    have hcoeff : dirichletCoeff M (n - 1) = ((2 : ℝ) ^ (M - n + 1) - 1) *
        (((2 : ℝ) ^ (M - (n - 1) + 1) - 1) * ((2 : ℝ) ^ (M - (n - 1)) - 1))⁻¹ := by
      rw [dirichletCoeff_def, show M - (n - 1) = M - n + 1 by omega]
      field_simp [(two_pow_sub_one_pos (M - n)).ne']
    rw [hcoeff]; ring

private lemma dirichletSol_step (u : List Bool → ℝ) {M : ℕ} {z : List Bool}
    (hz1 : 1 ≤ z.length) (hzM : z.length ≤ M) :
    dirichletSol u M z =
      dirichletCoeff M z.length * descendantBoundarySum u M z +
        dirichletCoeff M z.length * ((2 : ℝ) ^ (M - z.length) - 1) *
          dirichletSol u M z.dropLast := by
  rw [dirichletSol_apply_of_length_le u hz1 hzM, dirichletSol_dropLast_eq u hz1 hzM,
    dirichletCoeff_def]
  field_simp [(two_pow_sub_one_pos (M - z.length)).ne']

/-- `dirichletSol u M` solves the tree Dirichlet problem `IsTreeHarmonic · M u` for every
`1 ≤ M`. -/
theorem isTreeHarmonic_dirichletSol (u : List Bool → ℝ) {M : ℕ} (hM : 1 ≤ M) :
    IsTreeHarmonic (dirichletSol u M) M u := by
  rw [isTreeHarmonic_iff]
  refine ⟨dirichletSol_nil u M, fun z hz ↦ ?_, fun n hn z hz ↦ ?_⟩
  · have hzlen : z.length = M := mem_binGen_iff.mp hz
    rw [dirichletSol_apply_of_length_le u (by omega) (by omega), hzlen, dirichletCoeff_self,
      descendantBoundarySum_of_length_eq u hzlen]
    simp
  · simp only [Finset.mem_Icc] at hn
    have hzlen : z.length = n := mem_binGen_iff.mp hz
    have hsf := dirichletSol_step u (M := M) (z := z ++ [false])
      (by rw [List.length_append, List.length_singleton]; omega)
      (by rw [List.length_append, List.length_singleton]; omega)
    have hst := dirichletSol_step u (M := M) (z := z ++ [true])
      (by rw [List.length_append, List.length_singleton]; omega)
      (by rw [List.length_append, List.length_singleton]; omega)
    have hsz := dirichletSol_step u (M := M) (z := z) (by omega) (by omega)
    simp only [List.length_append, List.length_singleton, hzlen, List.dropLast_concat]
      at hsf hst hsz
    have hS_split : descendantBoundarySum u M z =
        descendantBoundarySum u M (z ++ [false]) + descendantBoundarySum u M (z ++ [true]) := by
      rw [descendantBoundarySum_def, descendantBoundarySum_def, descendantBoundarySum_def]
      simp only [List.length_append, List.length_singleton, hzlen,
        show M - n = (M - (n + 1)) + 1 by omega, sum_binGen_succ_cons, List.append_assoc]
      rfl
    have hS_z : descendantBoundarySum u M z =
        ((2 : ℝ) ^ (M - n + 1) - 1) * dirichletSol u M z -
          ((2 : ℝ) ^ (M - n) - 1) * dirichletSol u M z.dropLast := by
      rw [hsz, dirichletCoeff_def]; field_simp [(two_pow_sub_one_pos (M - n)).ne']; ring
    rw [hsf, hst,
      show dirichletCoeff M (n + 1) * descendantBoundarySum u M (z ++ [false]) +
        dirichletCoeff M (n + 1) * ((2 : ℝ) ^ (M - (n + 1)) - 1) * dirichletSol u M z +
        (dirichletCoeff M (n + 1) * descendantBoundarySum u M (z ++ [true]) +
          dirichletCoeff M (n + 1) * ((2 : ℝ) ^ (M - (n + 1)) - 1) * dirichletSol u M z) =
        dirichletCoeff M (n + 1) * descendantBoundarySum u M z +
          2 * dirichletCoeff M (n + 1) * ((2 : ℝ) ^ (M - (n + 1)) - 1) * dirichletSol u M z by
        rw [hS_split]; ring,
      hS_z, dirichletCoeff_def, show M - n = (M - (n + 1)) + 1 by omega]
    field_simp [(two_pow_sub_one_pos (M - (n + 1))).ne']
    have hp1 : (2 : ℝ) ^ (M - (n + 1) + 1) = 2 * (2 : ℝ) ^ (M - (n + 1)) := pow_succ' 2 _
    have hp2 : (2 : ℝ) ^ (M - (n + 1) + 1 + 1) = 4 * (2 : ℝ) ^ (M - (n + 1)) := by
      rw [pow_succ', hp1]; ring
    rw [hp1, hp2]; ring

/-- Any solution of the tree Dirichlet problem `IsTreeHarmonic h M u` coincides with
`dirichletSol u M` on all words of length at most `M`. -/
theorem eq_dirichletSol_of_isTreeHarmonic {h u : List Bool → ℝ} {M : ℕ}
    (hh : IsTreeHarmonic h M u) {z : List Bool} (hz : z.length ≤ M) :
    h z = dirichletSol u M z := by
  cases M with
  | zero =>
    have hnil : z = [] := List.length_eq_zero_iff.mp (by omega)
    subst hnil; rw [isTreeHarmonic_iff] at hh; rw [hh.1, dirichletSol_nil]
  | succ M => exact isTreeHarmonic_unique (isTreeHarmonic_dirichletSol u (by omega)) hh z hz

/-- Explicit formula for parent-to-child increments `treeIncr h z` of a tree-harmonic
configuration on `z ∈ binGen n` (`1 ≤ n ≤ M`). -/
theorem treeIncr_eq_of_isTreeHarmonic {h u : List Bool → ℝ} {M n : ℕ}
    (hh : IsTreeHarmonic h M u) (hn1 : 1 ≤ n) (hnM : n ≤ M) {z : List Bool} (hz : z ∈ binGen n) :
    treeIncr h z =
      dirichletCoeff M n * descendantBoundarySum u M z -
        (2 : ℝ) ^ (M - n) * ∑ k ∈ Finset.Icc 1 (n - 1),
          (((2 : ℝ) ^ (M - k + 1) - 1) * ((2 : ℝ) ^ (M - k) - 1))⁻¹ *
            descendantBoundarySum u M (z.take k) := by
  have hzlen : z.length = n := mem_binGen_iff.mp hz
  rw [treeIncr_apply, eq_dirichletSol_of_isTreeHarmonic hh (by omega),
    eq_dirichletSol_of_isTreeHarmonic hh (by simp [hzlen]; omega),
    dirichletSol_apply_of_length_le u (by omega) (by omega),
    dirichletSol_dropLast_eq u (by omega) (by omega), hzlen,
    show (2 : ℝ) ^ (M - n + 1) = 2 * (2 : ℝ) ^ (M - n) from pow_succ' 2 (M - n)]
  ring

/-- Large-horizon asymptotic approximation $\bar{h}(z) = \sum_{\ell=0}^{|z|-1} 2^{-\ell}
b_{|z|-\ell} S(z^{(|z|-\ell)})$ to `dirichletSol u M z`. -/
noncomputable def dirichletApprox (u : List Bool → ℝ) (M : ℕ) (z : List Bool) : ℝ :=
  ∑ l ∈ Finset.range z.length,
    (2 : ℝ) ^ (-(l : ℤ)) * dirichletCoeff M (z.length - l) *
      descendantBoundarySum u M (z.take (z.length - l))

/-- Unfolding identity for `dirichletApprox`. -/
theorem dirichletApprox_def (u : List Bool → ℝ) (M : ℕ) (z : List Bool) :
    dirichletApprox u M z =
      ∑ l ∈ Finset.range z.length,
        (2 : ℝ) ^ (-(l : ℤ)) * dirichletCoeff M (z.length - l) *
          descendantBoundarySum u M (z.take (z.length - l)) := by rfl

private lemma descendantBoundarySum_nonneg {u : List Bool → ℝ} {M : ℕ}
    (hu : ∀ w ∈ binGen M, 0 ≤ u w) {z : List Bool} (hz : z.length ≤ M) :
    0 ≤ descendantBoundarySum u M z := by
  rw [descendantBoundarySum_def]
  refine Finset.sum_nonneg fun y hy ↦ hu (z ++ y) ?_
  have hzy := append_mem_binGen (mem_binGen_iff.mpr rfl : z ∈ binGen z.length) hy
  rwa [show z.length + (M - z.length) = M by omega] at hzy

/-- Two-sided multiplicative error bound between `dirichletSol u M z` and `dirichletApprox u M z`
for nonnegative boundary data `u` and `1 ≤ z.length < M`. -/
theorem dirichletApprox_bounds {u : List Bool → ℝ} {M : ℕ}
    (hu : ∀ w ∈ binGen M, 0 ≤ u w) {z : List Bool} (hz1 : 1 ≤ z.length) (hzM : z.length < M) :
    dirichletSol u M z ≤ dirichletApprox u M z ∧
      dirichletApprox u M z ≤
        (1 + (2 : ℝ) ^ (-((M : ℤ) - z.length - 1))) * dirichletSol u M z := by
  set n := z.length with hn_def
  have hS_nn : ∀ k ≤ M, 0 ≤ descendantBoundarySum u M (z.take k) := fun k hk ↦
    descendantBoundarySum_nonneg hu (by simp; omega)
  have happrox : dirichletApprox u M z =
      dirichletCoeff M n * descendantBoundarySum u M z +
        ∑ k ∈ Finset.Icc 1 (n - 1),
          (2 : ℝ) ^ (-((n - k : ℕ) : ℤ)) * dirichletCoeff M k *
            descendantBoundarySum u M (z.take k) := by
    rw [dirichletApprox_def, ← hn_def,
      show Finset.range n = insert 0 (Finset.Icc 1 (n - 1)) by
        ext l; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp)]
    simp only [Nat.cast_zero, neg_zero, zpow_zero, one_mul, Nat.sub_zero, hn_def, List.take_length]
    congr 1; rw [sum_Icc_rev 1 (n - 1)]
    exact Finset.sum_congr rfl fun k hk ↦ by
      obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
      rw [← hn_def] at hkn ⊢
      clear hn_def; clear_value n
      have hexp : 1 + (n - 1) - k = n - k := by omega
      rw [hexp, show n - (n - k) = k by omega]
  rw [dirichletSol_apply_of_length_le u hz1 (by omega), ← hn_def, happrox, Finset.mul_sum]
  constructor
  · refine add_le_add le_rfl (Finset.sum_le_sum fun k hk ↦ ?_)
    simp only [Finset.mem_Icc] at hk; rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (hS_nn k (by omega))
    rw [dirichletCoeff_def, zpow_neg, zpow_natCast, ← mul_inv]
    have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (M - k + 1) - 1 := two_pow_sub_one_pos (M - k)
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (M - k) - 1 := by
      rw [show M - k = (M - k - 1) + 1 by omega]; exact two_pow_sub_one_pos (M - k - 1)
    have hpos3 : (0 : ℝ) < (2 : ℝ) ^ (n - k) := by positivity
    have hpow1 : (2 : ℝ) ^ (M - k) = (2 : ℝ) ^ (M - n) * (2 : ℝ) ^ (n - k) := by
      rw [← pow_add]; congr 1; omega
    have hpow2 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (n - k) := pow_le_pow_right₀ (by norm_num) (by omega)
    field_simp [hpos1.ne', hpos2.ne']; nlinarith
  · rw [mul_add, Finset.mul_sum]
    refine add_le_add ?_ (Finset.sum_le_sum fun k hk ↦ ?_)
    · have hzpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (-((M : ℤ) - n - 1)) := zpow_nonneg (by norm_num) _
      exact le_mul_of_one_le_left
        (mul_nonneg (dirichletCoeff_pos M n).le (descendantBoundarySum_nonneg hu (by omega)))
        (by linarith)
    · simp only [Finset.mem_Icc] at hk; rw [← mul_assoc, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (hS_nn k (by omega))
      have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (M - k + 1) - 1 := two_pow_sub_one_pos (M - k)
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (M - k) - 1 := by
        rw [show M - k = (M - k - 1) + 1 by omega]; exact two_pow_sub_one_pos (M - k - 1)
      have hpos3 : (0 : ℝ) < (2 : ℝ) ^ (n - k) := by positivity
      have hpos_m1 : (0 : ℝ) < (2 : ℝ) ^ (M - n - 1) := by positivity
      rw [dirichletCoeff_def, zpow_neg, zpow_natCast,
        show -((M : ℤ) - n - 1) = -((M - n - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
        ← mul_inv, inv_le_iff_one_le_mul₀ (mul_pos hpos3 hpos1)]
      have hpow1 : (2 : ℝ) ^ (M - k) = (2 : ℝ) ^ (M - n) * (2 : ℝ) ^ (n - k) := by
        rw [← pow_add]; congr 1; omega
      have hpow_m : (2 : ℝ) ^ (M - n) = 2 * (2 : ℝ) ^ (M - n - 1) := by
        rw [show M - n = (M - n - 1) + 1 by omega]; exact pow_succ' 2 (M - n - 1)
      have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ (M - n - 1) := one_le_pow₀ (by norm_num)
      have hk_le : (1 : ℝ) ≤ (2 : ℝ) ^ (n - k) := one_le_pow₀ (by norm_num)
      field_simp [hpos1.ne', hpos2.ne', hpos_m1.ne']; nlinarith

/-! ### Linear boundary condition and exact closed-form solution -/

private noncomputable def bitSign (b : Bool) : ℝ := if b then 1 / 2 else -(1 / 2)

private lemma sub_half_eq_bitSign (b : Bool) :
    (if b then (1 : ℝ) else 0) - 1 / 2 = bitSign b := by cases b <;> norm_num [bitSign]

private lemma bitSign_sq (b : Bool) : bitSign b ^ 2 = 1 / 4 := by cases b <;> norm_num [bitSign]

private lemma bitSign_not (b : Bool) : bitSign (!b) = -bitSign b := by
  cases b <;> norm_num [bitSign]

private lemma abs_bitSign (b : Bool) : |bitSign b| = 1 / 2 := by cases b <;> norm_num [bitSign]

/-- Linear equispaced boundary condition
$u(\mathbf{z}^{(M)}) = \varepsilon (\mathrm{binVal}(\mathbf{z}^{(M)}) - 2^{M - 1} + \frac{1}{2})$
for $1 \le M$, and $0$ for $M = 0$. -/
noncomputable def linearBoundary (M : ℕ) (ε : ℝ) (z : List Bool) : ℝ :=
  if 1 ≤ M then ε * ((binVal z : ℝ) - (2 : ℝ) ^ (M - 1) + 1 / 2) else 0

/-- Unfolding identity for `linearBoundary`. -/
theorem linearBoundary_def (M : ℕ) (ε : ℝ) (z : List Bool) :
    linearBoundary M ε z =
      if 1 ≤ M then ε * ((binVal z : ℝ) - (2 : ℝ) ^ (M - 1) + 1 / 2) else 0 := by rfl

/-- At horizon `0`, `linearBoundary 0 ε z = 0`. -/
@[simp, grind =]
theorem linearBoundary_zero (ε : ℝ) (z : List Bool) : linearBoundary 0 ε z = 0 := by
  simp [linearBoundary_def]

/-- Evaluation of `linearBoundary M ε z` on `z ∈ binGen M` (`1 ≤ M`) as a centered bit sum. -/
theorem linearBoundary_eq_sum_bit {M : ℕ} (hM : 1 ≤ M) (ε : ℝ) {z : List Bool}
    (hz : z ∈ binGen M) :
    linearBoundary M ε z =
      ε * ∑ j ∈ Finset.Icc 1 M,
        (2 : ℝ) ^ (M - j) * ((if z[j - 1]! then (1 : ℝ) else 0) - 1 / 2) := by
  have hzlen : z.length = M := mem_binGen_iff.mp hz
  simp only [linearBoundary_def, hM, ↓reduceIte]; congr 1
  have hval : (binVal z : ℝ) =
      ∑ j ∈ Finset.Icc 1 M, (2 : ℝ) ^ (M - j) * (if z[j - 1]! then (1 : ℝ) else 0) := by
    rw [binVal_sum_eq]; push_cast
    refine Finset.sum_bij (fun k _ ↦ (k : ℕ) + 1)
      (fun k _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun _ _ _ _ heq ↦ Fin.ext (by omega))
      (fun j hj ↦ ⟨⟨j - 1, by have := Finset.mem_Icc.mp hj; omega⟩, Finset.mem_univ _,
        by have := Finset.mem_Icc.mp hj; dsimp; omega⟩)
      (fun k _ ↦ by
        have hk_lt : (k : ℕ) < z.length := by omega
        have hidx : z[(k : ℕ) + 1 - 1]! = z[k] := by simp [hk_lt]
        rw [show z.length - 1 - (k : ℕ) = M - ((k : ℕ) + 1) by omega, hidx])
  have hhalf : (1 / 2 : ℝ) * ∑ j ∈ Finset.Icc 1 M, (2 : ℝ) ^ (M - j) =
      (2 : ℝ) ^ (M - 1) - 1 / 2 := by
    rw [geom_sum_Icc_two_pow_sub 1 M hM,
      show (2 : ℝ) ^ (M - 1 + 1) = 2 * (2 : ℝ) ^ (M - 1) from pow_succ' 2 (M - 1)]; ring
  rw [show (binVal z : ℝ) - (2 : ℝ) ^ (M - 1) + 1 / 2 =
      (binVal z : ℝ) - ((2 : ℝ) ^ (M - 1) - 1 / 2) by ring,
    hval, ← hhalf, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Exact closed-form solution of the tree Dirichlet problem on $\mathbb{T}^{(M)}$ with
linear equispaced boundary condition `linearBoundary M ε`. -/
noncomputable def linearDirichletSol (M : ℕ) (ε : ℝ) (z : List Bool) : ℝ :=
  if z.length ≤ M then
    ε * ∑ j ∈ Finset.Icc 1 z.length,
      (((2 : ℝ) ^ (2 * M - 2 * j + 1) - (2 : ℝ) ^ (2 * M - z.length - j)) /
        ((2 : ℝ) ^ (M - j + 1) - 1)) *
        ((if z[j - 1]! then (1 : ℝ) else 0) - 1 / 2)
  else linearBoundary M ε (z.take M)

/-- Unfolding identity for `linearDirichletSol`. -/
theorem linearDirichletSol_def (M : ℕ) (ε : ℝ) (z : List Bool) :
    linearDirichletSol M ε z =
      if z.length ≤ M then
        ε * ∑ j ∈ Finset.Icc 1 z.length,
          (((2 : ℝ) ^ (2 * M - 2 * j + 1) - (2 : ℝ) ^ (2 * M - z.length - j)) /
            ((2 : ℝ) ^ (M - j + 1) - 1)) *
            ((if z[j - 1]! then (1 : ℝ) else 0) - 1 / 2)
      else linearBoundary M ε (z.take M) := by rfl

/-- At the root `[]`, `linearDirichletSol M ε [] = 0`. -/
@[simp, grind =]
theorem linearDirichletSol_nil (M : ℕ) (ε : ℝ) : linearDirichletSol M ε [] = 0 := by
  simp [linearDirichletSol_def]

/-- Exact parent-to-child increment formula for `linearDirichletSol M ε` on `z ∈ binGen n`
(`1 ≤ n ≤ M`). -/
theorem treeIncr_linearDirichletSol (M : ℕ) (ε : ℝ) {n : ℕ} (hn1 : 1 ≤ n) (hnM : n ≤ M)
    {z : List Bool} (hz : z ∈ binGen n) :
    treeIncr (linearDirichletSol M ε) z =
      ε * (2 : ℝ) ^ (M - n) * ∑ j ∈ Finset.Icc 1 n,
        ((2 : ℝ) ^ (M - j) / ((2 : ℝ) ^ (M - j + 1) - 1)) *
          ((if z[j - 1]! then (1 : ℝ) else 0) - 1 / 2) := by
  have hzlen : z.length = n := mem_binGen_iff.mp hz
  have hle1 : z.length ≤ M := by omega
  have hle2 : z.dropLast.length ≤ M := by simp [hzlen]; omega
  simp only [treeIncr_apply, linearDirichletSol_def, hle1, hle2, ↓reduceIte]
  rw [hzlen, show z.dropLast.length = n - 1 by simp [hzlen], ← mul_sub, mul_assoc ε]; congr 1
  rw [show Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    add_sub_assoc, ← Finset.sum_sub_distrib, mul_add]
  refine congr_arg₂ (· + ·) ?_ ?_
  · have hpos : (0 : ℝ) < (2 : ℝ) ^ (M - n + 1) - 1 := two_pow_sub_one_pos (M - n)
    have hp1 : (2 : ℝ) ^ (2 * M - 2 * n + 1) = 2 * (2 : ℝ) ^ (2 * M - 2 * n) := pow_succ' 2 _
    have hp2 : (2 : ℝ) ^ (2 * M - 2 * n) = (2 : ℝ) ^ (M - n) * (2 : ℝ) ^ (M - n) := by
      rw [← pow_add]; congr 1; omega
    have hp3 : (2 : ℝ) ^ (2 * M - n - n) = (2 : ℝ) ^ (M - n) * (2 : ℝ) ^ (M - n) := by
      rw [← pow_add]; congr 1; omega
    field_simp [hpos.ne']; rw [hp1, hp2, hp3]; ring
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_Icc] at hj
    have hidx : z.dropLast[j - 1]! = z[j - 1]! := by
      rw [List.dropLast_eq_take]; simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take]
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h (by omega))]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (M - j + 1) - 1 := two_pow_sub_one_pos (M - j)
    have hp1 : (2 : ℝ) ^ (2 * M - (n - 1) - j) = 2 * (2 : ℝ) ^ (2 * M - n - j) := by
      rw [show 2 * M - (n - 1) - j = (2 * M - n - j) + 1 by omega]; exact pow_succ' 2 _
    have hp2 : (2 : ℝ) ^ (2 * M - n - j) = (2 : ℝ) ^ (M - n) * (2 : ℝ) ^ (M - j) := by
      rw [← pow_add]; congr 1; omega
    rw [hidx]; field_simp [hpos.ne']; rw [hp1, hp2]; ring

/-- `linearDirichletSol M ε` solves the tree Dirichlet problem `IsTreeHarmonic · M
(linearBoundary M ε)` for every `M` and `ε`. -/
theorem isTreeHarmonic_linearDirichletSol (M : ℕ) (ε : ℝ) :
    IsTreeHarmonic (linearDirichletSol M ε) M (linearBoundary M ε) := by
  rw [isTreeHarmonic_iff_isFlowHarmonic, isFlowHarmonic_iff]
  refine ⟨linearDirichletSol_nil M ε, treeIncr_nil _, fun z hz ↦ ?_, fun n hn z hz ↦ ?_⟩
  · have hzlen : z.length = M := mem_binGen_iff.mp hz
    rw [sum_treeIncr_take_eq _ hzlen, linearDirichletSol_nil, sub_zero]
    cases M with
    | zero => have hnil : z = [] := List.length_eq_zero_iff.mp hzlen; subst hnil; simp
    | succ M =>
      have hle : z.length ≤ M + 1 := by omega
      simp only [linearDirichletSol_def, hle, ↓reduceIte]
      rw [hzlen, linearBoundary_eq_sum_bit (by omega) ε hz]
      congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_Icc] at hj
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (M + 1 - j + 1) - 1 := two_pow_sub_one_pos (M + 1 - j)
      rw [show 2 * (M + 1) - (M + 1) - j = M + 1 - j by omega,
        show 2 * (M + 1) - 2 * j + 1 = (M + 1 - j) + (M + 1 - j + 1) by omega, pow_add]
      field_simp [hpos.ne']
  · simp only [Finset.mem_Icc] at hn
    have hzlen : z.length = n := mem_binGen_iff.mp hz
    have hzf : z ++ [false] ∈ binGen (n + 1) := mem_binGen_iff.mpr (by simp [hzlen])
    have hzt : z ++ [true] ∈ binGen (n + 1) := mem_binGen_iff.mpr (by simp [hzlen])
    rw [treeIncr_linearDirichletSol M ε hn.1 (by omega) hz,
      treeIncr_linearDirichletSol M ε (by omega) (by omega) hzf,
      treeIncr_linearDirichletSol M ε (by omega) (by omega) hzt,
      show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      show (z ++ [false])[n + 1 - 1]! = false by simp [hzlen],
      show (z ++ [true])[n + 1 - 1]! = true by simp [hzlen]]
    have hsum_eq :
        (∑ j ∈ Finset.Icc 1 n, ((2 : ℝ) ^ (M - j) / ((2 : ℝ) ^ (M - j + 1) - 1)) *
          ((if (z ++ [false])[j - 1]! then (1 : ℝ) else 0) - 1 / 2)) +
        ∑ j ∈ Finset.Icc 1 n, ((2 : ℝ) ^ (M - j) / ((2 : ℝ) ^ (M - j + 1) - 1)) *
          ((if (z ++ [true])[j - 1]! then (1 : ℝ) else 0) - 1 / 2) =
        2 * ∑ j ∈ Finset.Icc 1 n, ((2 : ℝ) ^ (M - j) / ((2 : ℝ) ^ (M - j + 1) - 1)) *
          ((if z[j - 1]! then (1 : ℝ) else 0) - 1 / 2) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j - 1 < z.length := by have := (Finset.mem_Icc.mp hj).2; omega
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append_left hj_lt]; ring
    have hp : (2 : ℝ) ^ (M - n) = 2 * (2 : ℝ) ^ (M - (n + 1)) := by
      rw [show M - n = (M - (n + 1)) + 1 by omega]; exact pow_succ' 2 _
    calc ε * (2 : ℝ) ^ (M - n) * ∑ j ∈ Finset.Icc 1 n, _
        = ε * (2 : ℝ) ^ (M - (n + 1)) * (2 * ∑ j ∈ Finset.Icc 1 n, _) := by rw [hp]; ring
      _ = _ := by rw [← hsum_eq]; norm_num; ring

private lemma getElem!_cons_of_pos {a : Bool} {xs : List Bool} {m : ℕ} (hm : 1 ≤ m) :
    (a :: xs)[m]! = xs[m - 1]! := by
  cases m with | zero => omega | succ m => simp [List.getElem!_eq_getElem?_getD]

private lemma exists_first_diff_index {z y : List Bool} {n : ℕ}
    (hz : z.length = n) (hy : y.length = n) (hzy : z ≠ y) :
    ∃ k₀ ∈ Finset.Icc 1 n,
      (∀ j ∈ Finset.Icc 1 (k₀ - 1), z[j - 1]! = y[j - 1]!) ∧ z[k₀ - 1]! ≠ y[k₀ - 1]! := by
  induction n generalizing z y with
  | zero =>
    exact False.elim (hzy ((List.length_eq_zero_iff.mp hz).trans
      (List.length_eq_zero_iff.mp hy).symm))
  | succ n ih =>
    cases z with
    | nil => simp at hz
    | cons a zs =>
      cases y with
      | nil => simp at hy
      | cons b ys =>
        by_cases hab : a = b
        · subst hab
          obtain ⟨k₀, hk₀, hpref, hdiff⟩ := ih (by simpa using hz) (by simpa using hy)
            (fun h ↦ hzy (congrArg (List.cons a) h))
          simp only [Finset.mem_Icc] at hk₀
          refine ⟨k₀ + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, fun j hj ↦ ?_, ?_⟩
          · simp only [Finset.mem_Icc] at hj
            rcases eq_or_lt_of_le hj.1 with rfl | hj2
            · simp
            · rw [getElem!_cons_of_pos (by omega), getElem!_cons_of_pos (by omega)]
              exact hpref (j - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          · simp only [Nat.add_sub_cancel, getElem!_cons_of_pos hk₀.1]; exact hdiff
        · refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, fun j hj ↦ ?_, by simpa using hab⟩
          simp only [Finset.mem_Icc] at hj; omega

private lemma linearDirichletSol_sub_ge_of_bit_lt {M n k₀ : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hn : n ≤ M) (hk₀ : k₀ ∈ Finset.Icc 1 n) {z y : List Bool}
    (hz : z ∈ binGen n) (hy : y ∈ binGen n)
    (hpref : ∀ j ∈ Finset.Icc 1 (k₀ - 1), z[j - 1]! = y[j - 1]!)
    (hyk : y[k₀ - 1]! = false) (hzk : z[k₀ - 1]! = true) :
    ε ≤ linearDirichletSol M ε z - linearDirichletSol M ε y := by
  have hzlen : z.length = n := mem_binGen_iff.mp hz
  have hylen : y.length = n := mem_binGen_iff.mp hy
  simp only [Finset.mem_Icc] at hk₀
  rw [linearDirichletSol_def, linearDirichletSol_def]
  split_ifs <;> try omega
  rw [hzlen, hylen, ← mul_sub]
  refine le_mul_of_one_le_right hε.le ?_
  rw [← Finset.sum_sub_distrib]
  let α : ℕ → ℝ := fun j ↦
    ((2 : ℝ) ^ (2 * M - 2 * j + 1) - (2 : ℝ) ^ (2 * M - n - j)) / ((2 : ℝ) ^ (M - j + 1) - 1)
  have hα_eq : ∀ j ∈ Finset.Icc 1 n,
      α j = (2 : ℝ) ^ (M - j) - ((2 : ℝ) ^ (M - n) - 1) *
        ((2 : ℝ) ^ (M - j) / ((2 : ℝ) ^ (M - j + 1) - 1)) := by
    intro j hj; simp only [Finset.mem_Icc] at hj
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (M - j + 1) - 1 := two_pow_sub_one_pos (M - j)
    have hp1 : (2 : ℝ) ^ (2 * M - 2 * j + 1) = (2 : ℝ) ^ (M - j) * (2 : ℝ) ^ (M - j + 1) := by
      rw [← pow_add]; congr 1; omega
    have hp2 : (2 : ℝ) ^ (2 * M - n - j) = (2 : ℝ) ^ (M - n) * (2 : ℝ) ^ (M - j) := by
      rw [← pow_add]; congr 1; omega
    dsimp only [α]; field_simp [hpos.ne']; rw [hp1, hp2]; ring
  have hdisj : Disjoint (Finset.Icc 1 (k₀ - 1)) (insert k₀ (Finset.Icc (k₀ + 1) n)) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    simp only [Finset.mem_Icc, Finset.mem_insert] at hj1 hj2; omega
  change 1 ≤ ∑ j ∈ Finset.Icc 1 n,
    (α j * ((if z[j - 1]! then (1 : ℝ) else 0) - 1 / 2) -
      α j * ((if y[j - 1]! then (1 : ℝ) else 0) - 1 / 2))
  rw [show Finset.Icc 1 n = Finset.Icc 1 (k₀ - 1) ∪ insert k₀ (Finset.Icc (k₀ + 1) n) by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert]; omega,
    Finset.sum_union hdisj, Finset.sum_insert (by simp),
    Finset.sum_eq_zero fun j hj ↦ by rw [hpref j hj, sub_self], zero_add,
    show α k₀ * ((if z[k₀ - 1]! then (1 : ℝ) else 0) - 1 / 2) -
      α k₀ * ((if y[k₀ - 1]! then (1 : ℝ) else 0) - 1 / 2) = α k₀ by rw [hzk, hyk]; norm_num; ring]
  have htail : -(∑ j ∈ Finset.Icc (k₀ + 1) n, (2 : ℝ) ^ (M - j)) ≤
      ∑ j ∈ Finset.Icc (k₀ + 1) n,
        (α j * ((if z[j - 1]! then (1 : ℝ) else 0) - 1 / 2) -
          α j * ((if y[j - 1]! then (1 : ℝ) else 0) - 1 / 2)) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj' := Finset.mem_Icc.mp hj
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (M - j + 1) - 1 := two_pow_sub_one_pos (M - j)
    have hnn1 : (0 : ℝ) ≤ (2 : ℝ) ^ (M - n) - 1 := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (M - n) := one_le_pow₀ (by norm_num); linarith
    have hnn2 : 0 ≤ (2 : ℝ) ^ (M - j) / ((2 : ℝ) ^ (M - j + 1) - 1) := by positivity
    have hα_le : α j ≤ (2 : ℝ) ^ (M - j) := by
      rw [hα_eq j (Finset.mem_Icc.mpr ⟨by omega, hj'.2⟩)]; nlinarith
    have hα_nn : 0 ≤ α j := div_nonneg (sub_nonneg.mpr
      (pow_le_pow_right₀ (by norm_num) (by omega))) hpos.le
    cases z[j - 1]! <;> cases y[j - 1]! <;> norm_num <;> linarith
  have hgeom : (2 : ℝ) ^ (M - k₀) - ∑ j ∈ Finset.Icc (k₀ + 1) n, (2 : ℝ) ^ (M - j) =
      (2 : ℝ) ^ (M - n) := by
    by_cases hkn : k₀ + 1 ≤ n
    · have hp_mk : (2 : ℝ) ^ (M - k₀) = (2 : ℝ) ^ (M - n) * (2 : ℝ) ^ (n - k₀) := by
        rw [← pow_add]; congr 1; omega
      rw [sum_Icc_shift, show n + 1 - (k₀ + 1) = n - k₀ by omega]
      have hc : ∑ r ∈ Finset.range (n - k₀), (2 : ℝ) ^ (M - (k₀ + 1 + r)) =
          (2 : ℝ) ^ (M - n) * ∑ r ∈ Finset.range (n - k₀), (2 : ℝ) ^ r := by
        rw [← Finset.sum_range_reflect (fun r ↦ (2 : ℝ) ^ r) (n - k₀), Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hr' := Finset.mem_range.mp hr
        have hk₀n : k₀ ≤ n := hk₀.2
        have hkrn : k₀ + 1 + r ≤ n := by omega
        have hsplit : M = (M - n) + n := (Nat.sub_add_cancel hn).symm
        have hrem : n - (k₀ + 1 + r) = n - k₀ - 1 - r := Nat.sub_eq_of_eq_add (by omega)
        have hexp : M - (k₀ + 1 + r) = (M - n) + (n - k₀ - 1 - r) := by
          conv_lhs => rw [hsplit]
          rw [Nat.add_sub_assoc hkrn, hrem]
        rw [hexp, pow_add]
      rw [hc, geom_sum_two_pow_real, mul_sub, mul_one, ← hp_mk]; ring
    · have heq_kn : k₀ = n := by omega
      subst heq_kn; simp
  rw [hα_eq k₀ (Finset.mem_Icc.mpr hk₀)]
  have hfrac_le : (2 : ℝ) ^ (M - k₀) / ((2 : ℝ) ^ (M - k₀ + 1) - 1) ≤ 1 := by
    rw [div_le_one (two_pow_sub_one_pos (M - k₀)), pow_succ']
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (M - k₀) := one_le_pow₀ (by norm_num); linarith
  have hnn_mn : (0 : ℝ) ≤ (2 : ℝ) ^ (M - n) - 1 := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (M - n) := one_le_pow₀ (by norm_num); linarith
  nlinarith

/-- Any two distinct generation-`n` particles (`n ≤ M`) under `linearDirichletSol M ε`
(`0 < ε`) are separated by at least `ε`. -/
theorem abs_sub_linearDirichletSol_ge {M n : ℕ} {ε : ℝ} (hε : 0 < ε) (hn : n ≤ M)
    {z y : List Bool} (hz : z ∈ binGen n) (hy : y ∈ binGen n) (hzy : z ≠ y) :
    ε ≤ |linearDirichletSol M ε z - linearDirichletSol M ε y| := by
  obtain ⟨k₀, hk₀, hpref, hdiff⟩ :=
    exists_first_diff_index (mem_binGen_iff.mp hz) (mem_binGen_iff.mp hy) hzy
  cases hyk : y[k₀ - 1]! <;> cases hzk : z[k₀ - 1]!
  · exact False.elim (hdiff (hzk.trans hyk.symm))
  · exact (linearDirichletSol_sub_ge_of_bit_lt hε hn hk₀ hz hy hpref hyk hzk).trans (le_abs_self _)
  · rw [abs_sub_comm]
    exact (linearDirichletSol_sub_ge_of_bit_lt hε hn hk₀ hy hz
      (fun j hj ↦ (hpref j hj).symm) hzk hyk).trans (le_abs_self _)
  · exact False.elim (hdiff (hzk.trans hyk.symm))

/-- `linearDirichletSol M ε` (`0 < ε`) has zero collisions at every generation `n ≤ M`. -/
theorem collisionCountAt_linearDirichletSol_eq_zero {M n : ℕ} {ε : ℝ} (hε : 0 < ε) (hn : n ≤ M) :
    collisionCountAt (linearDirichletSol M ε) ε n = 0 :=
  collisionCountAt_eq_zero_iff.mpr fun _ hz _ hy hzy ↦
    abs_sub_linearDirichletSol_ge hε hn hz hy hzy

/-- `linearDirichletSol M ε` (`0 < ε`) has zero cumulative collision local time up to `M`. -/
theorem totalCollisionTime_linearDirichletSol_eq_zero (M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    totalCollisionTime (linearDirichletSol M ε) ε M = 0 := by
  rw [totalCollisionTime_def]
  exact Finset.sum_eq_zero fun n hn ↦
    collisionCountAt_linearDirichletSol_eq_zero hε (Finset.mem_Icc.mp hn).2

private lemma sum_binGen_bitSign_mul {n j k : ℕ} (hj1 : 1 ≤ j) (hjk : j < k) (hkn : k ≤ n) :
    ∑ z ∈ binGen n, bitSign z[j - 1]! * bitSign z[k - 1]! = 0 := by
  let flip : List Bool → List Bool := fun z ↦ z.set (j - 1) (!z[j - 1]!)
  have hmem : ∀ z ∈ binGen n, flip z ∈ binGen n := fun z hz ↦
    mem_binGen_iff.mpr (by simp [flip, mem_binGen_iff.mp hz])
  have hinv : ∀ z ∈ binGen n, flip (flip z) = z := fun z hz ↦ by
    have hj_lt : j - 1 < z.length := by rw [mem_binGen_iff.mp hz]; omega
    apply List.ext_getElem (by simp [flip]) fun i _ _ ↦ by
      by_cases hij : i = j - 1
      · subst hij; simp [flip, List.getElem!_eq_getElem?_getD, hj_lt]
      · simp [flip, List.getElem_set_of_ne (Ne.symm hij)]
  have hneg : ∀ z ∈ binGen n,
      bitSign (flip z)[j - 1]! * bitSign (flip z)[k - 1]! =
        -(bitSign z[j - 1]! * bitSign z[k - 1]!) := fun z hz ↦ by
    have hzlen : z.length = n := mem_binGen_iff.mp hz
    have h1 : (flip z)[j - 1]! = !z[j - 1]! := by
      simp [flip, List.getElem!_eq_getElem?_getD, show j - 1 < z.length by omega]
    have h2 : (flip z)[k - 1]! = z[k - 1]! := by
      simp [flip, List.getElem!_eq_getElem?_getD, show k - 1 < z.length by omega,
        List.getElem_set_of_ne (show j - 1 ≠ k - 1 by omega)]
    rw [h1, h2, bitSign_not]; ring
  have hbij : ∑ z ∈ binGen n, bitSign (flip z)[j - 1]! * bitSign (flip z)[k - 1]! =
      ∑ z ∈ binGen n, bitSign z[j - 1]! * bitSign z[k - 1]! :=
    Finset.sum_bij (fun z _ ↦ flip z) hmem
      (fun z₁ hz₁ z₂ hz₂ heq ↦ by
        have h1 := congrArg flip heq; rwa [hinv z₁ hz₁, hinv z₂ hz₂] at h1)
      (fun z hz ↦ ⟨flip z, hmem z hz, hinv z hz⟩) (fun _ _ ↦ rfl)
  rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib] at hbij; linarith

private lemma sum_binGen_sq_sum_bitSign (n : ℕ) (c : ℕ → ℝ) :
    ∑ z ∈ binGen n, (∑ j ∈ Finset.Icc 1 n, c j * bitSign z[j - 1]!) ^ 2 =
      (2 : ℝ) ^ n * (1 / 4) * ∑ j ∈ Finset.Icc 1 n, (c j) ^ 2 := by
  have hexpand : ∀ z ∈ binGen n,
      (∑ j ∈ Finset.Icc 1 n, c j * bitSign z[j - 1]!) ^ 2 =
        (∑ j ∈ Finset.Icc 1 n, (c j) ^ 2 * (1 / 4)) +
          ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ (Finset.Icc 1 n).erase j,
            c j * c k * (bitSign z[j - 1]! * bitSign z[k - 1]!) := by
    intro z _; rw [sq, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [← Finset.add_sum_erase _ _ hj, mul_add]
    refine congr_arg₂ (· + ·) ?_
      (by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring)
    calc c j * bitSign z[j - 1]! * (c j * bitSign z[j - 1]!)
        = (c j) ^ 2 * (bitSign z[j - 1]! ^ 2) := by ring
      _ = (c j) ^ 2 * (1 / 4) := by rw [bitSign_sq]
  rw [Finset.sum_congr rfl hexpand, Finset.sum_add_distrib]
  have hdiag : ∑ _z ∈ binGen n, ∑ j ∈ Finset.Icc 1 n, (c j) ^ 2 * (1 / 4) =
      (2 : ℝ) ^ n * (1 / 4) * ∑ j ∈ Finset.Icc 1 n, (c j) ^ 2 := by
    rw [Finset.sum_const, card_binGen, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
      Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hoff : ∑ z ∈ binGen n, ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ (Finset.Icc 1 n).erase j,
      c j * c k * (bitSign z[j - 1]! * bitSign z[k - 1]!) = 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [← Finset.mul_sum]; simp only [Finset.mem_Icc, Finset.mem_erase] at hj hk
    rcases lt_trichotomy j k with hlt | rfl | hgt
    · rw [sum_binGen_bitSign_mul hj.1 hlt hk.2.2, mul_zero]
    · exact False.elim (hk.1 rfl)
    · rw [Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _),
        sum_binGen_bitSign_mul hk.2.1 hgt hj.2, mul_zero]
  rw [hdiag, hoff, add_zero]

/-- Exact orthogonal expansion of `spreadCost (linearDirichletSol M ε) M`. -/
theorem spreadCost_linearDirichletSol_exact (M : ℕ) (ε : ℝ) :
    spreadCost (linearDirichletSol M ε) M =
      ε ^ 2 * ∑ n ∈ Finset.Icc 1 M, (2 : ℝ) ^ (2 * (M : ℤ) - (n : ℤ) - 3) *
        ∑ j ∈ Finset.Icc 1 n, ((2 : ℝ) ^ (M - j) / ((2 : ℝ) ^ (M - j + 1) - 1)) ^ 2 := by
  rw [spreadCost_eq_half_sum_incr, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  simp only [Finset.mem_Icc] at hn
  have hcongr : ∑ z ∈ binGen n,
      (linearDirichletSol M ε z - linearDirichletSol M ε z.dropLast) ^ 2 =
      (ε * (2 : ℝ) ^ (M - n)) ^ 2 * ∑ z ∈ binGen n,
        (∑ j ∈ Finset.Icc 1 n, ((2 : ℝ) ^ (M - j) / ((2 : ℝ) ^ (M - j + 1) - 1)) *
          bitSign z[j - 1]!) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z hz ↦ ?_
    have h1 := treeIncr_linearDirichletSol M ε hn.1 hn.2 hz
    rw [treeIncr_apply] at h1; simp_rw [sub_half_eq_bitSign] at h1; rw [h1, mul_pow]
  have hp : ((2 : ℝ) ^ (M - n)) ^ 2 * (2 : ℝ) ^ n = 8 * (2 : ℝ) ^ (2 * (M : ℤ) - (n : ℤ) - 3) := by
    rw [← pow_mul, ← pow_add, show (M - n) * 2 + n = 2 * M - n by omega, ← zpow_natCast,
      show (8 : ℝ) = (2 : ℝ) ^ (3 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    congr 1; omega
  set S_n := ∑ j ∈ Finset.Icc 1 n, ((2 : ℝ) ^ (M - j) / ((2 : ℝ) ^ (M - j + 1) - 1)) ^ 2
  rw [hcongr, sum_binGen_sq_sum_bitSign]
  calc (1 / 2 : ℝ) * ((ε * (2 : ℝ) ^ (M - n)) ^ 2 * ((2 : ℝ) ^ n * (1 / 4) * S_n))
      = ε ^ 2 * ((1 / 8 : ℝ) * (((2 : ℝ) ^ (M - n)) ^ 2 * (2 : ℝ) ^ n) * S_n) := by ring
    _ = ε ^ 2 * ((2 : ℝ) ^ (2 * (M : ℤ) - (n : ℤ) - 3) * S_n) := by rw [hp]; ring

private lemma coeff_sq_sub_quarter_bounds {M j : ℕ} (hj : j ≤ M) :
    0 ≤ ((2 : ℝ) ^ (M - j) / ((2 : ℝ) ^ (M - j + 1) - 1)) ^ 2 - 1 / 4 ∧
      ((2 : ℝ) ^ (M - j) / ((2 : ℝ) ^ (M - j + 1) - 1)) ^ 2 - 1 / 4 ≤
        (2 : ℝ) ^ (-((M : ℤ) - j)) := by
  have hb := coeff_sub_half_bounds hj
  have hle1 : (2 : ℝ) ^ (M - j) / ((2 : ℝ) ^ (M - j + 1) - 1) + 1 / 2 ≤ 2 := by
    have : (2 : ℝ) ^ (M - j) / ((2 : ℝ) ^ (M - j + 1) - 1) ≤ 1 := by
      rw [div_le_one (two_pow_sub_one_pos (M - j)), pow_succ']
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (M - j) := one_le_pow₀ (by norm_num); linarith
    linarith
  rw [show ((2 : ℝ) ^ (M - j) / ((2 : ℝ) ^ (M - j + 1) - 1)) ^ 2 - 1 / 4 =
    ((2 : ℝ) ^ (M - j) / ((2 : ℝ) ^ (M - j + 1) - 1) - 1 / 2) *
      ((2 : ℝ) ^ (M - j) / ((2 : ℝ) ^ (M - j + 1) - 1) + 1 / 2) by ring]
  exact ⟨by nlinarith [hb.1], by nlinarith [hb.1, hb.2]⟩

private lemma sum_weighted_two_pow_neg (M : ℕ) :
    ∑ n ∈ Finset.Icc 1 M, (n : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) =
      2 - ((M : ℝ) + 2) * (2 : ℝ) ^ (-(M : ℤ)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), ih,
      show (2 : ℝ) ^ (-(M : ℤ)) = 2 * (2 : ℝ) ^ (-((M + 1 : ℕ) : ℤ)) by
        rw [show -(M : ℤ) = -((M + 1 : ℕ) : ℤ) + 1 by omega, zpow_add₀ (by norm_num), zpow_one]
        ring]
    push_cast; ring

/-- Bounds on the finite-horizon remainder sum for `linearDirichletSol M ε`. -/
theorem linearDirichletSol_sum_error_le (M : ℕ) :
    0 ≤ ∑ n ∈ Finset.Icc 1 M, (2 : ℝ) ^ (2 * (M : ℤ) - (n : ℤ) - 3) *
        ∑ j ∈ Finset.Icc 1 n,
          (((2 : ℝ) ^ (M - j) / ((2 : ℝ) ^ (M - j + 1) - 1)) ^ 2 - 1 / 4) ∧
      ∑ n ∈ Finset.Icc 1 M, (2 : ℝ) ^ (2 * (M : ℤ) - (n : ℤ) - 3) *
        ∑ j ∈ Finset.Icc 1 n,
          (((2 : ℝ) ^ (M - j) / ((2 : ℝ) ^ (M - j + 1) - 1)) ^ 2 - 1 / 4) ≤
        (M : ℝ) * (2 : ℝ) ^ ((M : ℤ) - 2) := by
  refine ⟨Finset.sum_nonneg fun n hn ↦ mul_nonneg (zpow_nonneg (by norm_num) _)
    (Finset.sum_nonneg fun j hj ↦ ?_), ?_⟩
  · have := (Finset.mem_Icc.mp hn).2; have := (Finset.mem_Icc.mp hj).2
    exact (coeff_sq_sub_quarter_bounds (by omega)).1
  · calc ∑ n ∈ Finset.Icc 1 M, (2 : ℝ) ^ (2 * (M : ℤ) - (n : ℤ) - 3) *
            ∑ j ∈ Finset.Icc 1 n,
              (((2 : ℝ) ^ (M - j) / ((2 : ℝ) ^ (M - j + 1) - 1)) ^ 2 - 1 / 4)
          ≤ ∑ n ∈ Finset.Icc 1 M, (2 : ℝ) ^ (2 * (M : ℤ) - (n : ℤ) - 3) *
              ∑ j ∈ Finset.Icc 1 n, (2 : ℝ) ^ (-((M : ℤ) - j)) := by
            refine Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun j hj ↦ ?_) (zpow_nonneg (by norm_num) _)
            have := (Finset.mem_Icc.mp hn).2; have := (Finset.mem_Icc.mp hj).2
            exact (coeff_sq_sub_quarter_bounds (by omega)).2
        _ ≤ ∑ n ∈ Finset.Icc 1 M, (2 : ℝ) ^ ((M : ℤ) - 2) := by
            refine Finset.sum_le_sum fun n hn ↦ ?_
            simp only [Finset.mem_Icc] at hn
            have hgeom_j : ∑ j ∈ Finset.Icc 1 n, (2 : ℝ) ^ (-((M : ℤ) - j)) ≤
                (2 : ℝ) ^ ((n : ℤ) - M + 1) := by
              rw [sum_Icc_shift, Nat.add_sub_cancel]
              have hc : ∑ r ∈ Finset.range n, (2 : ℝ) ^ (-((M : ℤ) - ((1 + r : ℕ) : ℤ))) =
                  (2 : ℝ) ^ (-((M : ℤ) - 1)) * ∑ r ∈ Finset.range n, (2 : ℝ) ^ r := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
                rw [show -((M : ℤ) - ((1 + r : ℕ) : ℤ)) = -((M : ℤ) - 1) + (r : ℤ) by omega,
                  zpow_add₀ (by norm_num), zpow_natCast]
              rw [hc, geom_sum_two_pow_real]
              have hle : (2 : ℝ) ^ n - 1 ≤ (2 : ℝ) ^ ((n : ℤ)) := by rw [zpow_natCast]; linarith
              have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (-((M : ℤ) - 1)) := zpow_nonneg (by norm_num) _
              calc (2 : ℝ) ^ (-((M : ℤ) - 1)) * ((2 : ℝ) ^ n - 1)
                  ≤ (2 : ℝ) ^ (-((M : ℤ) - 1)) * (2 : ℝ) ^ ((n : ℤ)) := by gcongr
                _ = (2 : ℝ) ^ ((n : ℤ) - M + 1) := by
                    rw [← zpow_add₀ (by norm_num)]; congr 1; omega
            have hnn_z : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * (M : ℤ) - (n : ℤ) - 3) :=
              zpow_nonneg (by norm_num) _
            calc (2 : ℝ) ^ (2 * (M : ℤ) - (n : ℤ) - 3) *
                  ∑ j ∈ Finset.Icc 1 n, (2 : ℝ) ^ (-((M : ℤ) - j))
                ≤ (2 : ℝ) ^ (2 * (M : ℤ) - (n : ℤ) - 3) * (2 : ℝ) ^ ((n : ℤ) - M + 1) := by
                  gcongr
              _ = (2 : ℝ) ^ ((M : ℤ) - 2) := by
                  rw [← zpow_add₀ (by norm_num)]; congr 1; omega
        _ = (M : ℝ) * (2 : ℝ) ^ ((M : ℤ) - 2) := by simp [Nat.card_Icc]

/-- Decomposition of the orthogonal sum of `linearDirichletSol M ε` into main term and
finite-horizon remainder. -/
theorem linearDirichletSol_split_main_error (M : ℕ) :
    ∑ n ∈ Finset.Icc 1 M, (2 : ℝ) ^ (2 * (M : ℤ) - (n : ℤ) - 3) *
        ∑ j ∈ Finset.Icc 1 n, ((2 : ℝ) ^ (M - j) / ((2 : ℝ) ^ (M - j + 1) - 1)) ^ 2 =
      ((2 : ℝ) ^ (2 * (M : ℤ) - 4) - ((M : ℝ) + 2) * (2 : ℝ) ^ ((M : ℤ) - 5)) +
        ∑ n ∈ Finset.Icc 1 M, (2 : ℝ) ^ (2 * (M : ℤ) - (n : ℤ) - 3) *
          ∑ j ∈ Finset.Icc 1 n,
            (((2 : ℝ) ^ (M - j) / ((2 : ℝ) ^ (M - j + 1) - 1)) ^ 2 - 1 / 4) := by
  have hmain :
      ∑ n ∈ Finset.Icc 1 M, (2 : ℝ) ^ (2 * (M : ℤ) - (n : ℤ) - 3) * ((n : ℝ) * (1 / 4)) =
      (2 : ℝ) ^ (2 * (M : ℤ) - 4) - ((M : ℝ) + 2) * (2 : ℝ) ^ ((M : ℤ) - 5) := by
    have hrew :
        ∑ n ∈ Finset.Icc 1 M, (2 : ℝ) ^ (2 * (M : ℤ) - (n : ℤ) - 3) * ((n : ℝ) * (1 / 4)) =
        (2 : ℝ) ^ (2 * (M : ℤ) - 5) * ∑ n ∈ Finset.Icc 1 M, (n : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) by norm_num]
      calc (2 : ℝ) ^ (2 * (M : ℤ) - (n : ℤ) - 3) * ((n : ℝ) * (2 : ℝ) ^ (-2 : ℤ))
          = (n : ℝ) * ((2 : ℝ) ^ (2 * (M : ℤ) - (n : ℤ) - 3) * (2 : ℝ) ^ (-2 : ℤ)) := by ring
        _ = (n : ℝ) * ((2 : ℝ) ^ (2 * (M : ℤ) - 5) * (2 : ℝ) ^ (-(n : ℤ))) := by
            rw [← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]; congr 2; omega
        _ = _ := by ring
    rw [hrew, sum_weighted_two_pow_neg, mul_sub,
      show (2 : ℝ) ^ (2 * (M : ℤ) - 5) * 2 = (2 : ℝ) ^ (2 * (M : ℤ) - 4) by
        rw [← zpow_add_one₀ (by norm_num)]; congr 1; omega]
    congr 1
    calc (2 : ℝ) ^ (2 * (M : ℤ) - 5) * (((M : ℝ) + 2) * (2 : ℝ) ^ (-(M : ℤ)))
        = ((M : ℝ) + 2) * ((2 : ℝ) ^ (2 * (M : ℤ) - 5) * (2 : ℝ) ^ (-(M : ℤ))) := by ring
      _ = _ := by rw [← zpow_add₀ (by norm_num)]; congr 2; omega
  rw [← hmain, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← mul_add, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
    nsmul_eq_mul]
  ring

/-- Upper bound on the spread-out cost of `linearDirichletSol M ε` for `1 ≤ M`. -/
theorem spreadCost_linearDirichletSol_le_of_pos {M : ℕ} (hM : 1 ≤ M) (ε : ℝ) :
    spreadCost (linearDirichletSol M ε) M ≤
      ε ^ 2 * (2 : ℝ) ^ (2 * M - 3) + ε ^ 2 * (2 : ℝ) ^ (M - 2) := by
  rw [spreadCost_linearDirichletSol_exact, linearDirichletSol_split_main_error]
  have herr := (linearDirichletSol_sum_error_le M).2
  have hM_le_pow : ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (2 : ℝ) ^ (k - 1) := fun k hk ↦ by
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have hp : (2 : ℝ) ^ (k + 1 - 1) = 2 * (2 : ℝ) ^ (k - 1) := by
        rw [show k + 1 - 1 = (k - 1) + 1 by omega]; exact pow_succ' 2 _
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k - 1) := one_le_pow₀ (by norm_num)
      rw [hp]; push_cast; linarith
  have hsq : 0 ≤ ε ^ 2 := sq_nonneg ε
  have hsum_le :
      ((2 : ℝ) ^ (2 * (M : ℤ) - 4) - ((M : ℝ) + 2) * (2 : ℝ) ^ ((M : ℤ) - 5)) +
        ∑ n ∈ Finset.Icc 1 M, (2 : ℝ) ^ (2 * (M : ℤ) - (n : ℤ) - 3) *
          ∑ j ∈ Finset.Icc 1 n,
            (((2 : ℝ) ^ (M - j) / ((2 : ℝ) ^ (M - j + 1) - 1)) ^ 2 - 1 / 4) ≤
      (2 : ℝ) ^ (2 * M - 3) + (2 : ℝ) ^ (M - 2) := by
    rcases eq_or_lt_of_le hM with rfl | hM2
    · simp only [Finset.Icc_self, Finset.sum_singleton] at herr ⊢; norm_num
    · have hM1 : (M - 1 : ℝ) ≤ (2 : ℝ) ^ (M - 2) := by
        have := hM_le_pow (M - 1) (by omega)
        rwa [Nat.cast_sub (by omega), Nat.cast_one, show M - 1 - 1 = M - 2 by omega] at this
      rw [show (2 : ℝ) ^ ((M : ℤ) - 2) = (2 : ℝ) ^ (M - 2) by
          rw [show (M : ℤ) - 2 = ((M - 2 : ℕ) : ℤ) by omega, zpow_natCast]] at herr
      rw [show (2 : ℝ) ^ (2 * (M : ℤ) - 4) = (2 : ℝ) ^ (2 * M - 4) by
          rw [show 2 * (M : ℤ) - 4 = ((2 * M - 4 : ℕ) : ℤ) by omega, zpow_natCast]]
      have hM_term :
          (M : ℝ) * (2 : ℝ) ^ (M - 2) ≤ (2 : ℝ) ^ (2 * M - 4) + (2 : ℝ) ^ (M - 2) := by
        calc (M : ℝ) * (2 : ℝ) ^ (M - 2)
            = (M - 1 : ℝ) * (2 : ℝ) ^ (M - 2) + (2 : ℝ) ^ (M - 2) := by ring
          _ ≤ (2 : ℝ) ^ (M - 2) * (2 : ℝ) ^ (M - 2) + (2 : ℝ) ^ (M - 2) := by gcongr
          _ = (2 : ℝ) ^ (2 * M - 4) + (2 : ℝ) ^ (M - 2) := by rw [← pow_add]; congr 2; omega
      have hrem_nn : 0 ≤ ((M : ℝ) + 2) * (2 : ℝ) ^ ((M : ℤ) - 5) :=
        mul_nonneg (by positivity) (zpow_nonneg (by norm_num) _)
      have h2M3 : (2 : ℝ) ^ (2 * M - 3) = 2 * (2 : ℝ) ^ (2 * M - 4) := by
        rw [show 2 * M - 3 = (2 * M - 4) + 1 by omega]; exact pow_succ' 2 _
      linarith
  nlinarith

/-- Uniform spread-out cost bound `spreadCost (linearDirichletSol M ε) M ≤ ε^2 * 2^(2*M - 2)`
for all `M : ℕ` and `ε : ℝ`. -/
theorem spreadCost_linearDirichletSol_le (M : ℕ) (ε : ℝ) :
    spreadCost (linearDirichletSol M ε) M ≤ ε ^ 2 * (2 : ℝ) ^ (2 * M - 2) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · rw [spreadCost_zero]; positivity
  · have hsq : 0 ≤ ε ^ 2 := sq_nonneg ε
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hM) with rfl | hM2
    · rw [spreadCost_linearDirichletSol_exact, Finset.Icc_self, Finset.sum_singleton,
        Finset.Icc_self, Finset.sum_singleton]
      norm_num
      nlinarith
    · have h1 := spreadCost_linearDirichletSol_le_of_pos hM ε
      have hpow2 : (2 : ℝ) ^ (M - 2) ≤ (2 : ℝ) ^ (2 * M - 3) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hp : (2 : ℝ) ^ (2 * M - 2) = 2 * (2 : ℝ) ^ (2 * M - 3) := by
        rw [show 2 * M - 2 = (2 * M - 3) + 1 by omega, pow_succ']
      nlinarith


end Papers.arxiv_2407_15533
