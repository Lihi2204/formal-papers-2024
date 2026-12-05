module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krzysztof Stempak, "Genuinely sharp
   estimates for heat kernels on some planar cones being Weyl chambers", arXiv:2401.03957,
   https://arxiv.org/abs/2401.03957, DOI: https://doi.org/10.1016/j.jde.2024.05.052. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2401.03957/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Homogeneous Polynomial Series for the Small-Argument $I_2(3)$ Heat Kernel Ratio

Constructs the reduced $I_2(3)$ Dirichlet heat-kernel ratio `dihedralThreeG`, its numerator
`dihedralThreeSmallS`, the truncated layer and small-argument domains, and the exact degree-$m$
homogeneous polynomial decomposition $S_m(s, X, Y) = (1 - s^2) X Y (X + Y) P_m(s, X, Y)$ together
with absolute power-series convergence $\sum_{m=0}^\infty S_m(s, X, Y) = S(s, X, Y)$.

## Main declarations

* `Papers.«arxiv-2401.03957».dihedralThreeG`, `Papers.«arxiv-2401.03957».dihedralThreeSmallS`,
  `Papers.«arxiv-2401.03957».dihedralThreeG_eq_div`,
  `Papers.«arxiv-2401.03957».dihedralThreeSmallS_swap`,
  `Papers.«arxiv-2401.03957».dihedralThreeG_swap`,
  `Papers.«arxiv-2401.03957».dihedralThreeTruncLayer`,
  `Papers.«arxiv-2401.03957».dihedralThreeSmallRegion`.
* `Papers.«arxiv-2401.03957».dihedralThreeSmallQ`,
  `Papers.«arxiv-2401.03957».dihedralThreeSmallR`,
  `Papers.«arxiv-2401.03957».dihedralThreeSmallPm`,
  `Papers.«arxiv-2401.03957».dihedralThreeSmallSm`,
  `Papers.«arxiv-2401.03957».dihedralThreeSmallSm_eq`,
  `Papers.«arxiv-2401.03957».hasSum_dihedralThreeSmallSm`.

## Source correspondence

* `main.tex` (`arXiv:2401.03957v1`), Section 5 (`\label{sec:dih2}`)
  and Section 5.1 (`\label{ssec:first}`), equations `\eqref{qq}`, `\eqref{pmo}`, and
  `\eqref{pme}`.
-/

@[expose] public section

namespace Papers.arxiv_2401_03957

/-! ### Core functions and regions -/

section Core

/-- Reduced kernel ratio $G(s, X, Y)$ on the $I_2(3)$ Weyl chamber. -/
noncomputable def dihedralThreeG (s X Y : ℝ) : ℝ :=
  1 - (Real.exp (s * X) * Real.sinh Y + Real.exp (-s * Y) * Real.sinh X) / Real.sinh (X + Y)

theorem dihedralThreeG_def (s X Y : ℝ) : dihedralThreeG s X Y =
    1 - (Real.exp (s * X) * Real.sinh Y + Real.exp (-s * Y) * Real.sinh X) /
      Real.sinh (X + Y) := rfl

/-- Numerator $S(s, X, Y) = \sinh(X + Y) - (e^{s X} \sinh Y + e^{-s Y} \sinh X)$. -/
noncomputable def dihedralThreeSmallS (s X Y : ℝ) : ℝ :=
  Real.sinh (X + Y) - (Real.exp (s * X) * Real.sinh Y + Real.exp (-s * Y) * Real.sinh X)

theorem dihedralThreeSmallS_def (s X Y : ℝ) : dihedralThreeSmallS s X Y =
    Real.sinh (X + Y) - (Real.exp (s * X) * Real.sinh Y + Real.exp (-s * Y) * Real.sinh X) := rfl

/-- When $X + Y \ne 0$, $G(s, X, Y) = S(s, X, Y) / \sinh(X + Y)$. -/
theorem dihedralThreeG_eq_div {s X Y : ℝ} (hXY : X + Y ≠ 0) :
    dihedralThreeG s X Y = dihedralThreeSmallS s X Y / Real.sinh (X + Y) := by
  have hsinh : Real.sinh (X + Y) ≠ 0 :=
    mt (fun h ↦ Real.sinh_strictMono.injective (h.trans Real.sinh_zero.symm)) hXY
  rw [dihedralThreeG_def, dihedralThreeSmallS_def, sub_div, div_self hsinh]

/-- Symmetry $S(s, Y, X) = S(-s, X, Y)$. -/
theorem dihedralThreeSmallS_swap (s X Y : ℝ) :
    dihedralThreeSmallS s Y X = dihedralThreeSmallS (-s) X Y := by
  simp only [dihedralThreeSmallS_def, add_comm Y X, neg_mul, neg_neg]
  rw [add_comm (Real.exp (s * Y) * Real.sinh X)]

/-- Symmetry $G(s, Y, X) = G(-s, X, Y)$. -/
theorem dihedralThreeG_swap (s X Y : ℝ) : dihedralThreeG s Y X = dihedralThreeG (-s) X Y := by
  simp only [dihedralThreeG_def, add_comm Y X, neg_mul, neg_neg]
  rw [add_comm (Real.exp (s * Y) * Real.sinh X)]

@[simp, grind =] theorem dihedralThreeSmallS_one (X Y : ℝ) : dihedralThreeSmallS 1 X Y = 0 := by
  rw [dihedralThreeSmallS_def, one_mul, neg_one_mul, Real.sinh_add,
    ← Real.cosh_add_sinh, ← Real.cosh_sub_sinh]; ring

@[simp, grind =] theorem dihedralThreeSmallS_neg_one (X Y : ℝ) :
    dihedralThreeSmallS (-1) X Y = 0 := by rw [← dihedralThreeSmallS_swap, dihedralThreeSmallS_one]

@[simp, grind =] theorem dihedralThreeSmallS_zero_left (s Y : ℝ) :
    dihedralThreeSmallS s 0 Y = 0 := by simp [dihedralThreeSmallS_def]

@[simp, grind =] theorem dihedralThreeSmallS_zero_right (s X : ℝ) :
    dihedralThreeSmallS s X 0 = 0 := by simp [dihedralThreeSmallS_def]

/-- Truncated layer $\mathcal{L}_{\mathrm{tr}} = (-1, 1) \times (0, \infty)^2$. -/
def dihedralThreeTruncLayer : Set (ℝ × ℝ × ℝ) := {p | |p.1| < 1 ∧ 0 < p.2.1 ∧ 0 < p.2.2}

theorem dihedralThreeTruncLayer_def :
    dihedralThreeTruncLayer = {p : ℝ × ℝ × ℝ | |p.1| < 1 ∧ 0 < p.2.1 ∧ 0 < p.2.2} := rfl

@[simp, grind =] theorem mem_dihedralThreeTruncLayer_iff {p : ℝ × ℝ × ℝ} :
    p ∈ dihedralThreeTruncLayer ↔ |p.1| < 1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 := Iff.rfl

/-- Small-argument region $\mathcal{R} = (-1, 1) \times \{(X, Y) \mid X, Y > 0,\ X + Y < 1\}$. -/
def dihedralThreeSmallRegion : Set (ℝ × ℝ × ℝ) :=
  {p | |p.1| < 1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.2.1 + p.2.2 < 1}

theorem dihedralThreeSmallRegion_def : dihedralThreeSmallRegion =
    {p : ℝ × ℝ × ℝ | |p.1| < 1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.2.1 + p.2.2 < 1} := rfl

@[simp, grind =] theorem mem_dihedralThreeSmallRegion_iff {p : ℝ × ℝ × ℝ} :
    p ∈ dihedralThreeSmallRegion ↔ |p.1| < 1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.2.1 + p.2.2 < 1 := Iff.rfl

/-- The small-argument region $\mathcal{R}$ lies inside $\mathcal{L}_{\mathrm{tr}}$. -/
theorem dihedralThreeSmallRegion_subset_truncLayer :
    dihedralThreeSmallRegion ⊆ dihedralThreeTruncLayer := fun _ ⟨hs, hX, hY, _⟩ ↦ ⟨hs, hX, hY⟩

/-- Active non-vacuity witness inside `dihedralThreeTruncLayer`. -/
theorem mem_dihedralThreeTruncLayer_witness : (0, 1, 1) ∈ dihedralThreeTruncLayer := by simp

/-- Negative membership witness outside `dihedralThreeTruncLayer`. -/
theorem not_mem_dihedralThreeTruncLayer_witness : (1, 1, 1) ∉ dihedralThreeTruncLayer := by simp

/-- Active non-vacuity witness inside `dihedralThreeSmallRegion`. -/
theorem mem_dihedralThreeSmallRegion_witness :
    (0, (1 : ℝ) / 4, (1 : ℝ) / 4) ∈ dihedralThreeSmallRegion := by simp; norm_num

/-- Negative membership witness outside `dihedralThreeSmallRegion`. -/
theorem not_mem_dihedralThreeSmallRegion_witness :
    (0, 1, 1) ∉ dihedralThreeSmallRegion := by simp

end Core

/-! ### Homogeneous polynomial expansion and Appendix (D) continuity -/

section Expansion

/-- Polynomial factor $Q_{m, j}(s)$ in the homogeneous expansion of $S_m$. -/
noncomputable def dihedralThreeSmallQ (m j : ℕ) (s : ℝ) : ℝ :=
  if Odd m then ∑ i ∈ Finset.range ((m - 1) / 2 - j), (s ^ 2) ^ i
  else s ^ (2 * j) * ∑ i ∈ Finset.range (m / 2 - 2 * j - 1), (s ^ 2) ^ i

theorem dihedralThreeSmallQ_def (m j : ℕ) (s : ℝ) : dihedralThreeSmallQ m j s =
    if Odd m then ∑ i ∈ Finset.range ((m - 1) / 2 - j), (s ^ 2) ^ i
    else s ^ (2 * j) * ∑ i ∈ Finset.range (m / 2 - 2 * j - 1), (s ^ 2) ^ i := rfl

@[simp, grind =] theorem dihedralThreeSmallQ_neg (m j : ℕ) (s : ℝ) :
    dihedralThreeSmallQ m j (-s) = dihedralThreeSmallQ m j s := by
  simp only [dihedralThreeSmallQ_def, neg_sq, (even_two_mul j).neg_pow]

/-- Polynomial factor $R_{m, j}(X, Y)$ in the homogeneous expansion of $S_m$. -/
noncomputable def dihedralThreeSmallR (m j : ℕ) (X Y : ℝ) : ℝ :=
  if Odd m then
    let r := min (2 * j) (m - 2 - 2 * j)
    (X * Y) ^ r *
      ∑ i ∈ Finset.range (m - 2 - 2 * r), (-1 : ℝ) ^ i * X ^ (m - 3 - 2 * r - i) * Y ^ i
  else
    (X * Y) ^ (2 * j) *
      ∑ i ∈ Finset.range (m / 2 - 2 * j - 1), (X ^ 2) ^ (m / 2 - 2 * j - 2 - i) * (Y ^ 2) ^ i

theorem dihedralThreeSmallR_def (m j : ℕ) (X Y : ℝ) : dihedralThreeSmallR m j X Y =
    if Odd m then
      let r := min (2 * j) (m - 2 - 2 * j)
      (X * Y) ^ r *
        ∑ i ∈ Finset.range (m - 2 - 2 * r), (-1 : ℝ) ^ i * X ^ (m - 3 - 2 * r - i) * Y ^ i
    else
      (X * Y) ^ (2 * j) * ∑ i ∈ Finset.range (m / 2 - 2 * j - 1),
        (X ^ 2) ^ (m / 2 - 2 * j - 2 - i) * (Y ^ 2) ^ i := rfl

/-- Symmetry $R_{m, j}(Y, X) = R_{m, j}(X, Y)$ for $m \ge 3$ and valid index $j$. -/
theorem dihedralThreeSmallR_swap {m j : ℕ} (hm : 3 ≤ m)
    (hj : Odd m → j ≤ (m - 3) / 2) (X Y : ℝ) :
    dihedralThreeSmallR m j Y X = dihedralThreeSmallR m j X Y := by
  rw [dihedralThreeSmallR_def, dihedralThreeSmallR_def]; split_ifs with hodd
  · obtain ⟨k, hk⟩ := hodd; set r := min (2 * j) (m - 2 - 2 * j); have hj' := hj ⟨k, hk⟩
    have hr : 2 * r ≤ m - 3 := by
      have h1 : r ≤ 2 * j := min_le_left _ _; have h2 : r ≤ m - 2 - 2 * j := min_le_right _ _
      omega
    have hev : Even (m - 3 - 2 * r) := by
      rw [hk, show 2 * k + 1 - 3 - 2 * r = 2 * (k - 1 - r) by omega]; exact even_two_mul _
    dsimp only; rw [mul_comm Y X, show m - 2 - 2 * r = (m - 3 - 2 * r) + 1 by omega]
    congr 1; rw [← Finset.sum_range_reflect]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ m - 3 - 2 * r := by rw [Finset.mem_range] at hi; omega
    have hpow : (-1 : ℝ) ^ (m - 3 - 2 * r - i) = (-1 : ℝ) ^ i := by
      have hpar : Even (m - 3 - 2 * r - i + i) := by rwa [Nat.sub_add_cancel hi_le]
      rw [Nat.even_add] at hpar
      rcases Nat.even_or_odd i with hei | hoi
      · rw [(hpar.mpr hei).neg_one_pow, hei.neg_one_pow]
      · rw [(Nat.not_even_iff_odd.mp fun h ↦
          (Nat.not_even_iff_odd.mpr hoi) (hpar.mp h)).neg_one_pow, hoi.neg_one_pow]
    rw [show m - 3 - 2 * r + 1 - 1 - i = m - 3 - 2 * r - i by omega,
      show m - 3 - 2 * r - (m - 3 - 2 * r - i) = i by omega, hpow]; ring
  · rw [mul_comm Y X]; congr 1
    rcases le_or_gt (m / 2 - 2 * j) 1 with _ | _
    · simp [show m / 2 - 2 * j - 1 = 0 by omega]
    · set N := m / 2 - 2 * j - 2
      rw [show m / 2 - 2 * j - 1 = N + 1 by omega, ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ N := by rw [Finset.mem_range] at hi; omega
      rw [show N + 1 - 1 - i = N - i by omega, show N - (N - i) = i by omega, mul_comm]

/-- Homogeneous polynomial $P_m(s, X, Y)$ of degree $m - 3$ in $(X, Y)$ for $m \ge 3$. -/
noncomputable def dihedralThreeSmallPm (m : ℕ) (s X Y : ℝ) : ℝ :=
  if m < 3 then 0
  else if Odd m then
    ∑ j ∈ Finset.range ((m - 3) / 2 + 1), dihedralThreeSmallQ m j s * dihedralThreeSmallR m j X Y /
      (((2 * j + 1).factorial : ℝ) * ((m - 2 * j - 1).factorial : ℝ))
  else s * (X - Y) * ∑ j ∈ Finset.range (m / 4), dihedralThreeSmallQ m j s *
    dihedralThreeSmallR m j X Y / (((2 * j + 1).factorial : ℝ) * ((m - 2 * j - 1).factorial : ℝ))

theorem dihedralThreeSmallPm_def (m : ℕ) (s X Y : ℝ) : dihedralThreeSmallPm m s X Y =
    if m < 3 then 0 else if Odd m then ∑ j ∈ Finset.range ((m - 3) / 2 + 1),
      dihedralThreeSmallQ m j s * dihedralThreeSmallR m j X Y /
        (((2 * j + 1).factorial : ℝ) * ((m - 2 * j - 1).factorial : ℝ))
    else s * (X - Y) * ∑ j ∈ Finset.range (m / 4), dihedralThreeSmallQ m j s *
      dihedralThreeSmallR m j X Y /
        (((2 * j + 1).factorial : ℝ) * ((m - 2 * j - 1).factorial : ℝ)) := rfl

@[simp, grind =] theorem dihedralThreeSmallPm_three (s X Y : ℝ) :
    dihedralThreeSmallPm 3 s X Y = 1 / 2 := by
  have hodd : Odd 3 := by decide
  rw [dihedralThreeSmallPm_def]; simp [hodd, dihedralThreeSmallQ_def, dihedralThreeSmallR_def]

@[simp, grind =] theorem dihedralThreeSmallPm_four (s X Y : ℝ) :
    dihedralThreeSmallPm 4 s X Y = 1 / 6 * s * (X - Y) := by
  have hnot : ¬ Odd 4 := by decide
  rw [dihedralThreeSmallPm_def]; simp [hnot, dihedralThreeSmallQ_def, dihedralThreeSmallR_def]; ring

/-- Symmetry $P_m(s, Y, X) = P_m(-s, X, Y)$. -/
theorem dihedralThreeSmallPm_swap (m : ℕ) (s X Y : ℝ) :
    dihedralThreeSmallPm m s Y X = dihedralThreeSmallPm m (-s) X Y := by
  rw [dihedralThreeSmallPm_def, dihedralThreeSmallPm_def]; split_ifs with hm hodd
  · rfl
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [dihedralThreeSmallQ_neg,
      dihedralThreeSmallR_swap (by omega) (fun _ ↦ by rw [Finset.mem_range] at hj; omega)]
  · have hsum : ∑ j ∈ Finset.range (m / 4),
          dihedralThreeSmallQ m j s * dihedralThreeSmallR m j Y X /
            (((2 * j + 1).factorial : ℝ) * ((m - 2 * j - 1).factorial : ℝ)) =
        ∑ j ∈ Finset.range (m / 4), dihedralThreeSmallQ m j (-s) * dihedralThreeSmallR m j X Y /
          (((2 * j + 1).factorial : ℝ) * ((m - 2 * j - 1).factorial : ℝ)) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [dihedralThreeSmallQ_neg, dihedralThreeSmallR_swap (by omega) (fun h ↦ absurd h hodd)]
    rw [hsum]; ring

/-- Degree-$m$ homogeneous part $S_m(s, X, Y)$ in the power-series expansion of $S(s, X, Y)$. -/
noncomputable def dihedralThreeSmallSm (m : ℕ) (s X Y : ℝ) : ℝ :=
  (if Odd m then (X + Y) ^ m / (m.factorial : ℝ) else 0) -
    (∑ a ∈ Finset.range (m + 1), ((s * X) ^ a / (a.factorial : ℝ)) *
        (if Odd (m - a) then Y ^ (m - a) / ((m - a).factorial : ℝ) else 0) +
      ∑ a ∈ Finset.range (m + 1), ((-s * Y) ^ a / (a.factorial : ℝ)) *
        (if Odd (m - a) then X ^ (m - a) / ((m - a).factorial : ℝ) else 0))

theorem dihedralThreeSmallSm_def (m : ℕ) (s X Y : ℝ) : dihedralThreeSmallSm m s X Y =
    (if Odd m then (X + Y) ^ m / (m.factorial : ℝ) else 0) -
      (∑ a ∈ Finset.range (m + 1), ((s * X) ^ a / (a.factorial : ℝ)) *
          (if Odd (m - a) then Y ^ (m - a) / ((m - a).factorial : ℝ) else 0) +
        ∑ a ∈ Finset.range (m + 1), ((-s * Y) ^ a / (a.factorial : ℝ)) *
          (if Odd (m - a) then X ^ (m - a) / ((m - a).factorial : ℝ) else 0)) := rfl

@[simp, grind =] theorem dihedralThreeSmallSm_zero (s X Y : ℝ) :
    dihedralThreeSmallSm 0 s X Y = 0 := by simp [dihedralThreeSmallSm_def]

@[simp, grind =] theorem dihedralThreeSmallSm_one (s X Y : ℝ) :
    dihedralThreeSmallSm 1 s X Y = 0 := by
  simp [dihedralThreeSmallSm_def, Finset.sum_range_succ]; ring

@[simp, grind =] theorem dihedralThreeSmallSm_two (s X Y : ℝ) :
    dihedralThreeSmallSm 2 s X Y = 0 := by
  have h0 : ¬ Odd 2 := by decide
  have h1 : Odd 1 := by decide
  simp [dihedralThreeSmallSm_def, h0, h1, Finset.sum_range_succ]; ring

private noncomputable def facTerm (a b : ℕ) (u v : ℝ) : ℝ :=
  u ^ a * v ^ b / ((a.factorial : ℝ) * (b.factorial : ℝ))

private lemma facTerm_comm (a b : ℕ) (u v : ℝ) : facTerm a b u v = facTerm b a v u := by
  simp only [facTerm]; ring

private lemma one_sub_mul_geom_sum (x : ℝ) (n : ℕ) :
    (1 - x) * ∑ i ∈ Finset.range n, x ^ i = 1 - x ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring

private lemma one_sub_sq_mul_Q_odd {m j : ℕ} (hm : Odd m) (s : ℝ) :
    (1 - s ^ 2) * dihedralThreeSmallQ m j s = 1 - (s ^ 2) ^ ((m - 1) / 2 - j) := by
  simp only [dihedralThreeSmallQ_def, hm, ↓reduceIte, one_sub_mul_geom_sum]

private lemma one_sub_sq_mul_Q_even {m j : ℕ} (hm : ¬ Odd m) (s : ℝ) :
    (1 - s ^ 2) * dihedralThreeSmallQ m j s =
      s ^ (2 * j) * (1 - (s ^ 2) ^ (m / 2 - 2 * j - 1)) := by
  simp only [dihedralThreeSmallQ_def, hm, ↓reduceIte]
  rw [← mul_assoc, mul_comm (1 - s ^ 2), mul_assoc, one_sub_mul_geom_sum]

private lemma add_mul_R_odd {m j : ℕ} (hm : Odd m) (h3 : 3 ≤ m) (hj : j ≤ (m - 3) / 2)
    (X Y : ℝ) : (X + Y) * dihedralThreeSmallR m j X Y =
      X ^ (2 * j) * Y ^ (m - 2 - 2 * j) + Y ^ (2 * j) * X ^ (m - 2 - 2 * j) := by
  simp only [dihedralThreeSmallR_def, hm, ↓reduceIte]; obtain ⟨k, hk⟩ := hm
  set r := min (2 * j) (m - 2 - 2 * j); set n := m - 2 - 2 * r
  have hr : 2 * r ≤ m - 3 := by
    have h1 : r ≤ 2 * j := min_le_left _ _; have h2 : r ≤ m - 2 - 2 * j := min_le_right _ _
    omega
  have hn_odd : Odd n := ⟨k - 1 - r, by omega⟩
  have hsum_eq : ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * X ^ (m - 3 - 2 * r - i) * Y ^ i =
      ∑ i ∈ Finset.range n, X ^ i * (-Y) ^ (n - 1 - i) := by
    rw [← Finset.sum_range_reflect]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ n - 1 := by rw [Finset.mem_range] at hi; omega
    rw [show m - 3 - 2 * r - (n - 1 - i) = i by omega, neg_eq_neg_one_mul Y, mul_pow]; ring
  have hmul := (Commute.all X (-Y)).mul_geom_sum₂ n
  rw [sub_neg_eq_add, hn_odd.neg_pow, sub_neg_eq_add] at hmul
  calc (X + Y) * ((X * Y) ^ r *
          ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * X ^ (m - 3 - 2 * r - i) * Y ^ i)
      = (X * Y) ^ r * ((X + Y) * ∑ i ∈ Finset.range n, X ^ i * (-Y) ^ (n - 1 - i)) := by
          rw [hsum_eq]; ring
    _ = X ^ (r + n) * Y ^ r + X ^ r * Y ^ (r + n) := by
          rw [hmul]; simp only [mul_pow, mul_add, pow_add]; ring
    _ = X ^ (2 * j) * Y ^ (m - 2 - 2 * j) + Y ^ (2 * j) * X ^ (m - 2 - 2 * j) := by
          rcases le_total (2 * j) (m - 2 - 2 * j) with hle | hge
          · have hr1 : r = 2 * j := min_eq_left hle; have hrn : r + n = m - 2 - 2 * j := by omega
            rw [hrn, hr1]; ring
          · have hr2 : r = m - 2 - 2 * j := min_eq_right hge; have hrn : r + n = 2 * j := by omega
            rw [hrn, hr2]; ring

private lemma sq_sub_sq_mul_R_even {m j : ℕ} (hm : ¬ Odd m) (hj : j < m / 4) (X Y : ℝ) :
    (X + Y) * (X - Y) * dihedralThreeSmallR m j X Y =
      Y ^ (2 * j) * X ^ (m - 2 - 2 * j) - X ^ (2 * j) * Y ^ (m - 2 - 2 * j) := by
  simp only [dihedralThreeSmallR_def, hm, ↓reduceIte]
  obtain ⟨k, rfl⟩ := Nat.not_odd_iff_even.mp hm; set n := (k + k) / 2 - 2 * j - 1
  have hn_pos : 1 ≤ n := by omega
  have hsum_eq : ∑ i ∈ Finset.range n, (X ^ 2) ^ ((k + k) / 2 - 2 * j - 2 - i) * (Y ^ 2) ^ i =
      ∑ i ∈ Finset.range n, (X ^ 2) ^ i * (Y ^ 2) ^ (n - 1 - i) := by
    rw [geom_sum₂_comm]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [show (k + k) / 2 - 2 * j - 2 - i = n - 1 - i by omega, mul_comm]
  have hmul := (Commute.all (X ^ 2) (Y ^ 2)).mul_geom_sum₂ n
  calc (X + Y) * (X - Y) * ((X * Y) ^ (2 * j) * ∑ i ∈ Finset.range n,
          (X ^ 2) ^ ((k + k) / 2 - 2 * j - 2 - i) * (Y ^ 2) ^ i)
      = (X * Y) ^ (2 * j) *
          ((X ^ 2 - Y ^ 2) * ∑ i ∈ Finset.range n, (X ^ 2) ^ i * (Y ^ 2) ^ (n - 1 - i)) := by
          rw [hsum_eq]; ring
    _ = (X * Y) ^ (2 * j) * (X ^ (k + k - 4 * j - 2) - Y ^ (k + k - 4 * j - 2)) := by
          rw [hmul, ← pow_mul, ← pow_mul, show 2 * n = k + k - 4 * j - 2 by omega]
    _ = Y ^ (2 * j) * X ^ (k + k - 2 - 2 * j) - X ^ (2 * j) * Y ^ (k + k - 2 - 2 * j) := by
          rw [mul_pow, mul_sub]
          have h1 : X ^ (2 * j) * Y ^ (2 * j) * X ^ (k + k - 4 * j - 2) =
              Y ^ (2 * j) * X ^ (k + k - 2 - 2 * j) := by
            rw [mul_assoc, mul_comm (Y ^ (2 * j)), ← mul_assoc, ← pow_add,
              show 2 * j + (k + k - 4 * j - 2) = k + k - 2 - 2 * j by omega]; ring
          have h2 : X ^ (2 * j) * Y ^ (2 * j) * Y ^ (k + k - 4 * j - 2) =
              X ^ (2 * j) * Y ^ (k + k - 2 - 2 * j) := by
            rw [mul_assoc, ← pow_add, show 2 * j + (k + k - 4 * j - 2) = k + k - 2 - 2 * j by omega]
          rw [h1, h2]

private lemma sum_range_two_mul (f : ℕ → ℝ) (n : ℕ) :
    ∑ a ∈ Finset.range (2 * n), f a = ∑ j ∈ Finset.range n, (f (2 * j) + f (2 * j + 1)) := by
  induction n with | zero => simp | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]; ring

private lemma add_pow_div_factorial (X Y : ℝ) (m : ℕ) :
    (X + Y) ^ m / (m.factorial : ℝ) = ∑ a ∈ Finset.range (m + 1), facTerm a (m - a) X Y := by
  rw [add_pow, Finset.sum_div]; refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hch : (m.choose a : ℝ) * (a.factorial : ℝ) * ((m - a).factorial : ℝ) =
      (m.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))
  simp only [facTerm]; rw [div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (X ^ a * Y ^ (m - a)) * hch

private lemma sum_pair_fold (g : ℕ → ℝ) (n : ℕ) (hmid : Odd n → g (n / 2) = 0) :
    ∑ j ∈ Finset.range n, g j = ∑ j ∈ Finset.range (n / 2), (g j + g (n - 1 - j)) := by
  let F : ℕ → ℝ := fun j ↦ g j + g (n - 1 - j)
  have hF : ∀ j < n, F (n - 1 - j) = F j := fun j hj ↦ by
    dsimp only [F]; rw [show n - 1 - (n - 1 - j) = j by omega, add_comm]
  have h2 : ∑ j ∈ Finset.range n, F j = 2 * ∑ j ∈ Finset.range n, g j := by
    dsimp only [F]; rw [Finset.sum_add_distrib, Finset.sum_range_reflect]; ring
  have hsplit : ∑ j ∈ Finset.range n, F j = 2 * ∑ j ∈ Finset.range (n / 2), F j := by
    rcases Nat.even_or_odd n with ⟨q, hq⟩ | ⟨q, hq⟩
    · rw [hq, Finset.sum_range_add, show (q + q) / 2 = q by omega]
      have hs : ∑ x ∈ Finset.range q, F (q + x) = ∑ j ∈ Finset.range q, F j := by
        rw [← Finset.sum_range_reflect]; exact Finset.sum_congr rfl fun j hj ↦ by
          have hjq : j < q := Finset.mem_range.mp hj
          simpa only [show q + (q - 1 - j) = n - 1 - j by omega] using hF j (by omega)
      rw [hs, two_mul]
    · have hdiv : n / 2 = q := by omega
      rw [hdiv, hq, show 2 * q + 1 = q + 1 + q by omega, Finset.sum_range_add,
        Finset.sum_range_succ]
      have hz : F q = 0 := by
        have hmq := hmid ⟨q, hq⟩; rw [hdiv] at hmq
        dsimp only [F]; rw [hq, show 2 * q + 1 - 1 - q = q by omega, hmq, add_zero]
      have hsub : ∑ x ∈ Finset.range q, F (q + 1 + x) = ∑ j ∈ Finset.range q, F j := by
        rw [← Finset.sum_range_reflect]; exact Finset.sum_congr rfl fun j hj ↦ by
          have hjq : j < q := Finset.mem_range.mp hj
          simpa only [show q + 1 + (q - 1 - j) = n - 1 - j by omega] using hF j (by omega)
      rw [hz, add_zero, hsub, two_mul]
  change ∑ j ∈ Finset.range n, g j = ∑ j ∈ Finset.range (n / 2), F j
  linarith

private lemma binom_odd_part (K : ℕ) (X Y : ℝ) :
    (X + Y) ^ (2 * K + 3) / ((2 * K + 3).factorial : ℝ) =
      facTerm 0 (2 * K + 3) X Y + facTerm (2 * K + 3) 0 X Y +
        ∑ j ∈ Finset.range (K + 1), (facTerm (2 * j + 1) (2 * K + 2 - 2 * j) X Y +
          facTerm (2 * K + 2 - 2 * j) (2 * j + 1) X Y) := by
  rw [add_pow_div_factorial, show 2 * K + 3 + 1 = 2 * (K + 2) by omega, sum_range_two_mul,
    Finset.sum_add_distrib, Finset.sum_range_succ' _ (K + 1), Finset.sum_range_succ _ (K + 1)]
  have htail : ∑ j ∈ Finset.range (K + 1), facTerm (2 * (j + 1)) (2 * K + 3 - 2 * (j + 1)) X Y =
      ∑ j ∈ Finset.range (K + 1), facTerm (2 * K + 2 - 2 * j) (2 * j + 1) X Y := by
    rw [← Finset.sum_range_reflect]; exact Finset.sum_congr rfl fun j hj ↦ by
      have hj_le : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show K + 1 - 1 - j = K - j by omega, show 2 * (K - j + 1) = 2 * K + 2 - 2 * j by omega,
        show 2 * K + 3 - (2 * K + 2 - 2 * j) = 2 * j + 1 by omega]
  have hmid : ∑ j ∈ Finset.range (K + 1), facTerm (2 * j + 1) (2 * K + 3 - (2 * j + 1)) X Y =
      ∑ j ∈ Finset.range (K + 1), facTerm (2 * j + 1) (2 * K + 2 - 2 * j) X Y :=
    Finset.sum_congr rfl fun j hj ↦ by
      have hj_le : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show 2 * K + 3 - (2 * j + 1) = 2 * K + 2 - 2 * j by omega]
  rw [htail, hmid, show 2 * (K + 1) + 1 = 2 * K + 3 by omega, Nat.sub_self, Nat.sub_zero,
    mul_zero, Finset.sum_add_distrib]; ring

private lemma cauchy_odd_part (K : ℕ) (c A B : ℝ) :
    ∑ a ∈ Finset.range (2 * (K + 2)), ((c * A) ^ a / (a.factorial : ℝ)) *
        (if Odd (2 * K + 3 - a) then B ^ (2 * K + 3 - a) / ((2 * K + 3 - a).factorial : ℝ)
         else 0) =
      facTerm 0 (2 * K + 3) A B + ∑ j ∈ Finset.range (K + 1),
        (c ^ 2) ^ (K + 1 - j) * facTerm (2 * K + 2 - 2 * j) (2 * j + 1) A B := by
  have hodd : Odd (2 * K + 3) := ⟨K + 1, by omega⟩; rw [sum_range_two_mul]
  have hev_zero : ∀ j ∈ Finset.range (K + 2),
      ((c * A) ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)) *
        (if Odd (2 * K + 3 - (2 * j + 1)) then
          B ^ (2 * K + 3 - (2 * j + 1)) / ((2 * K + 3 - (2 * j + 1)).factorial : ℝ) else 0) = 0 :=
    fun j hj ↦ by
      have hj_le : j ≤ K + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hnot : ¬ Odd (2 * K + 3 - (2 * j + 1)) := by
        rw [Nat.not_odd_iff_even, show 2 * K + 3 - (2 * j + 1) = 2 * (K + 1 - j) by omega]
        exact even_two_mul _
      simp only [hnot, ↓reduceIte, mul_zero]
  rw [Finset.sum_congr rfl fun j hj ↦ by rw [hev_zero j hj, add_zero],
    Finset.sum_range_succ' _ (K + 1)]
  simp only [mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
    Nat.sub_zero, hodd, ↓reduceIte, facTerm]
  rw [add_comm _ (B ^ (2 * K + 3) / ((2 * K + 3).factorial : ℝ))]; congr 1
  rw [← Finset.sum_range_reflect]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hodd_sub : Odd (2 * K + 3 - 2 * (K - j + 1)) := by
    rw [show 2 * K + 3 - 2 * (K - j + 1) = 2 * j + 1 by omega]; exact ⟨j, by omega⟩
  have h1 : K + 1 - 1 - j = K - j := by omega
  have h2 : 2 * (K - j + 1) = 2 * K + 2 - 2 * j := by omega
  have h3 : 2 * K + 3 - (2 * K + 2 - 2 * j) = 2 * j + 1 := by omega
  have h4 : 2 * K + 2 - 2 * j = 2 * (K + 1 - j) := by omega
  rw [h1, ite_eq_left_iff.mpr fun h ↦ absurd hodd_sub h, h2, h3, mul_pow, h4, pow_mul c 2]; ring

private lemma dihedralThreeSmallSm_eq_odd {m : ℕ} (hm : Odd m) (h3 : 3 ≤ m) (s X Y : ℝ) :
    dihedralThreeSmallSm m s X Y =
      (1 - s ^ 2) * X * Y * (X + Y) * dihedralThreeSmallPm m s X Y := by
  obtain ⟨k, rfl⟩ := hm; set K := k - 1; rw [show 2 * k + 1 = 2 * K + 3 by omega]
  have hodd : Odd (2 * K + 3) := ⟨K + 1, by omega⟩
  simp only [dihedralThreeSmallSm_def, hodd, ↓reduceIte, show 2 * K + 3 + 1 = 2 * (K + 2) by omega]
  rw [binom_odd_part, cauchy_odd_part K s X Y, cauchy_odd_part K (-s) Y X,
    facTerm_comm 0 (2 * K + 3) Y X]
  simp only [neg_sq]
  rw [show ∀ S1 S2 S3 a b : ℝ, a + b + S1 - (a + S2 + (b + S3)) = S1 - (S2 + S3) from
    fun _ _ _ _ _ ↦ by ring, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  simp only [dihedralThreeSmallPm_def, show ¬ (2 * K + 3 < 3) by omega, hodd, ↓reduceIte,
    show (2 * K + 3 - 3) / 2 + 1 = K + 1 by omega, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ (2 * K + 3 - 3) / 2 := by rw [Finset.mem_range] at hj; omega
  have hQ := one_sub_sq_mul_Q_odd (j := j) hodd s
  have hR := add_mul_R_odd hodd (by omega) hj_le X Y
  rw [show (2 * K + 3 - 1) / 2 - j = K + 1 - j by omega] at hQ
  rw [show 2 * K + 3 - 2 - 2 * j = 2 * K + 1 - 2 * j by omega] at hR
  rw [show 2 * K + 3 - 2 * j - 1 = 2 * K + 2 - 2 * j by omega,
    facTerm_comm (2 * K + 2 - 2 * j) (2 * j + 1) Y X]
  have hx : X * Y * (X ^ (2 * j) * Y ^ (2 * K + 1 - 2 * j) +
      Y ^ (2 * j) * X ^ (2 * K + 1 - 2 * j)) = X ^ (2 * j + 1) * Y ^ (2 * K + 2 - 2 * j) +
        Y ^ (2 * j + 1) * X ^ (2 * K + 2 - 2 * j) := by
    have hjK : j ≤ K := by omega
    rw [mul_add, show 2 * K + 2 - 2 * j = (2 * K + 1 - 2 * j) + 1 by omega]
    simp only [pow_succ]; ring
  simp only [facTerm]
  have hnum : (1 - (s ^ 2) ^ (K + 1 - j)) * (X ^ (2 * j + 1) * Y ^ (2 * K + 2 - 2 * j) +
      Y ^ (2 * j + 1) * X ^ (2 * K + 2 - 2 * j)) =
      ((1 - s ^ 2) * dihedralThreeSmallQ (2 * K + 3) j s) * ((X * Y) *
        ((X + Y) * dihedralThreeSmallR (2 * K + 3) j X Y)) := by rw [hQ, hR, hx]
  simp only [div_eq_mul_inv]
  linear_combination ((((2 * j + 1).factorial : ℝ) *
    ((2 * K + 2 - 2 * j).factorial : ℝ))⁻¹) * hnum

private lemma dihedralThreeSmallSm_eq_even {m : ℕ} (hm : ¬ Odd m) (h3 : 3 ≤ m) (s X Y : ℝ) :
    dihedralThreeSmallSm m s X Y =
      (1 - s ^ 2) * X * Y * (X + Y) * dihedralThreeSmallPm m s X Y := by
  obtain ⟨n, rfl⟩ := Nat.not_odd_iff_even.mp hm; have hn : 2 ≤ n := by omega
  rw [show n + n = 2 * n by omega]
  have hnot : ¬ Odd (2 * n) := Nat.not_odd_iff_even.mpr (even_two_mul n)
  simp only [dihedralThreeSmallSm_def, hnot, ↓reduceIte, zero_sub, Finset.sum_range_succ,
    Nat.sub_self, show ¬ Odd 0 by decide, mul_zero, add_zero]
  have hsum_half : ∀ (c A B : ℝ), ∑ a ∈ Finset.range (2 * n), ((c * A) ^ a / (a.factorial : ℝ)) *
        (if Odd (2 * n - a) then B ^ (2 * n - a) / ((2 * n - a).factorial : ℝ) else 0) =
      ∑ j ∈ Finset.range n, c ^ (2 * j + 1) * facTerm (2 * j + 1) (2 * n - 2 * j - 1) A B :=
    fun c A B ↦ by
      rw [sum_range_two_mul]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < n := Finset.mem_range.mp hj
      have hev0 : ¬ Odd (2 * n - 2 * j) := by
        rw [Nat.not_odd_iff_even, show 2 * n - 2 * j = 2 * (n - j) by omega]; exact even_two_mul _
      have hsub : 2 * n - (2 * j + 1) = 2 * n - 2 * j - 1 := by omega
      have hodd1 : Odd (2 * n - 2 * j - 1) := by
        rw [show 2 * n - 2 * j - 1 = 2 * (n - 1 - j) + 1 by omega]; exact ⟨n - 1 - j, by omega⟩
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hev0, mul_zero, zero_add, hsub,
        ite_eq_left_iff.mpr fun h ↦ absurd hodd1 h, mul_pow]; simp only [facTerm]; ring
  rw [hsum_half s X Y, hsum_half (-s) Y X]
  let g : ℕ → ℝ := fun j ↦ s ^ (2 * j + 1) *
    (facTerm (2 * j + 1) (2 * n - 2 * j - 1) Y X - facTerm (2 * j + 1) (2 * n - 2 * j - 1) X Y)
  have hcomb : -(∑ j ∈ Finset.range n, s ^ (2 * j + 1) *
        facTerm (2 * j + 1) (2 * n - 2 * j - 1) X Y +
      ∑ j ∈ Finset.range n, (-s) ^ (2 * j + 1) *
        facTerm (2 * j + 1) (2 * n - 2 * j - 1) Y X) = ∑ j ∈ Finset.range n, g j := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [(show Odd (2 * j + 1) from ⟨j, rfl⟩).neg_pow]; dsimp only [g]; ring
  rw [hcomb, sum_pair_fold g n (fun ⟨q, hq⟩ ↦ by
    dsimp only [g]; rw [hq, show (2 * q + 1) / 2 = q by omega,
      show 2 * (2 * q + 1) - 2 * q - 1 = 2 * q + 1 by omega, facTerm_comm]; ring)]
  simp only [dihedralThreeSmallPm_def, show ¬ (2 * n < 3) by omega, hnot, ↓reduceIte,
    show 2 * n / 4 = n / 2 by omega, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j < n / 2 := Finset.mem_range.mp hj
  have hQ := one_sub_sq_mul_Q_even (j := j) hnot s
  have hR := sq_sub_sq_mul_R_even hnot (show j < 2 * n / 4 by omega) X Y
  rw [show 2 * n / 2 - 2 * j - 1 = n - 2 * j - 1 by omega] at hQ
  rw [show 2 * n - 2 - 2 * j = 2 * n - 2 * j - 2 by omega] at hR
  dsimp only [g]
  rw [show 2 * (n - 1 - j) + 1 = 2 * n - 2 * j - 1 by omega,
    show 2 * n - 2 * (n - 1 - j) - 1 = 2 * j + 1 by omega,
    facTerm_comm (2 * n - 2 * j - 1) (2 * j + 1) Y X,
    facTerm_comm (2 * n - 2 * j - 1) (2 * j + 1) X Y]
  have hs_pow : s * (s ^ (2 * j) * (1 - (s ^ 2) ^ (n - 2 * j - 1))) =
      s ^ (2 * j + 1) - s ^ (2 * n - 2 * j - 1) := by
    rw [← pow_mul, mul_sub, mul_one, ← pow_add,
      show 2 * j + 2 * (n - 2 * j - 1) = 2 * n - 2 * j - 2 by omega,
      mul_sub, ← pow_succ', ← pow_succ', show 2 * n - 2 * j - 2 + 1 = 2 * n - 2 * j - 1 by omega]
  have hxy_pow : X * Y * (Y ^ (2 * j) * X ^ (2 * n - 2 * j - 2) -
      X ^ (2 * j) * Y ^ (2 * n - 2 * j - 2)) = Y ^ (2 * j + 1) * X ^ (2 * n - 2 * j - 1) -
        X ^ (2 * j + 1) * Y ^ (2 * n - 2 * j - 1) := by
    rw [show 2 * n - 2 * j - 1 = (2 * n - 2 * j - 2) + 1 by omega]; simp only [pow_succ]; ring
  simp only [facTerm]
  have hnum : s ^ (2 * j + 1) * (Y ^ (2 * j + 1) * X ^ (2 * n - 2 * j - 1) -
      X ^ (2 * j + 1) * Y ^ (2 * n - 2 * j - 1)) + s ^ (2 * n - 2 * j - 1) *
        (Y ^ (2 * n - 2 * j - 1) * X ^ (2 * j + 1) - X ^ (2 * n - 2 * j - 1) * Y ^ (2 * j + 1)) =
      s * ((1 - s ^ 2) * dihedralThreeSmallQ (2 * n) j s) * ((X * Y) *
        ((X + Y) * (X - Y) * dihedralThreeSmallR (2 * n) j X Y)) := by
    rw [hQ, hR, hs_pow, hxy_pow]; ring
  simp only [div_eq_mul_inv]
  linear_combination ((((2 * j + 1).factorial : ℝ) *
    ((2 * n - 2 * j - 1).factorial : ℝ))⁻¹) * hnum

/-- Homogeneous degree-$m$ factorization: for $m \ge 3$,
$S_m(s, X, Y) = (1 - s^2) X Y (X + Y) P_m(s, X, Y)$. -/
theorem dihedralThreeSmallSm_eq {m : ℕ} (hm : 3 ≤ m) (s X Y : ℝ) :
    dihedralThreeSmallSm m s X Y =
      (1 - s ^ 2) * X * Y * (X + Y) * dihedralThreeSmallPm m s X Y := by
  rcases Nat.even_or_odd m with hev | hodd
  · exact dihedralThreeSmallSm_eq_even (Nat.not_odd_iff_even.mpr hev) hm s X Y
  · exact dihedralThreeSmallSm_eq_odd hodd hm s X Y

private lemma hasSum_odd_pow_div_factorial (x : ℝ) :
    HasSum (fun m : ℕ ↦ if Odd m then x ^ m / (m.factorial : ℝ) else 0) (Real.sinh x) := by
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k + 1) := fun _ _ h ↦ by dsimp only at h; omega
  refine (hinj.hasSum_iff fun m hm ↦ ?_).mp ?_
  · have hnot : ¬ Odd m := fun ⟨k, hk⟩ ↦ hm ⟨k, hk.symm⟩; simp [hnot]
  · refine (Real.hasSum_sinh x).congr_fun fun k ↦ ?_
    have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩; simp [hodd]

private lemma summable_norm_odd_pow_div_factorial (x : ℝ) :
    Summable (fun m : ℕ ↦ ‖if Odd m then x ^ m / (m.factorial : ℝ) else 0‖) := by
  refine (Real.summable_pow_div_factorial |x|).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
  split_ifs; · rw [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
  · simp only [norm_zero]; positivity

/-- The homogeneous series $\sum_{m=0}^\infty S_m(s, X, Y)$ converges to $S(s, X, Y)$. -/
theorem hasSum_dihedralThreeSmallSm (s X Y : ℝ) :
    HasSum (fun m ↦ dihedralThreeSmallSm m s X Y) (dihedralThreeSmallS s X Y) := by
  have hexp : ∀ y : ℝ, HasSum (fun m : ℕ ↦ y ^ m / (m.factorial : ℝ)) (Real.exp y) := fun y ↦
    Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp y
  have hsn : ∀ y : ℝ, Summable (fun m : ℕ ↦ ‖y ^ m / (m.factorial : ℝ)‖) := fun y ↦
    (Real.summable_pow_div_factorial |y|).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ by
      rw [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
  have hp1 := hasSum_sum_range_mul_of_summable_norm (hsn (s * X))
    (summable_norm_odd_pow_div_factorial Y)
  have hp2 := hasSum_sum_range_mul_of_summable_norm (hsn (-s * Y))
    (summable_norm_odd_pow_div_factorial X)
  rw [(hexp (s * X)).tsum_eq, (hasSum_odd_pow_div_factorial Y).tsum_eq] at hp1
  rw [(hexp (-s * Y)).tsum_eq, (hasSum_odd_pow_div_factorial X).tsum_eq] at hp2
  exact (hasSum_odd_pow_div_factorial (X + Y)).sub (hp1.add hp2)


end Expansion

end Papers.arxiv_2401_03957
