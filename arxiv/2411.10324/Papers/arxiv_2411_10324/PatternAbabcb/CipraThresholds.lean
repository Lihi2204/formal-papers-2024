module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théophile Dolmaire, Eleni Hübner-Rosenau,
   "One-dimensional inelastic collapse of four particles: asymmetric collision sequences and
   spherical billiard reduction", arXiv:2411.10324, https://arxiv.org/abs/2411.10324, DOI:
   https://doi.org/10.1088/1361-6544/adc9ee. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_10324.Model
public import Papers.arxiv_2411_10324.PatternAbabcb.Certificates

/-!
# Cipra Thresholds and `(ab)^3(cb)^3` Coincidence

Exact radical thresholds `threeBallCritR`, `cipraMaxR6`, `cipraMaxR5`, `cipraMaxR4`,
`cipraMaxR3`, `cipraMaxR2`, and `cipraExistR` from Cipra et al. (Section 5) and Section 5 of the
source paper, their strict ascending ordering, and `(B * A) ^ n` entry-`(1, 0)` vanishing for
`n = 2, ..., 6` together with the half-period invariant-plane coincidence for `(ab)^3(cb)^3` at
`r = ababcbCritR = 5 - 2 * √6`.

All results hold under standard Lean axioms.

## Source correspondence

- `asymmetric_patterns_eleni.tex` (`arXiv:2411.10324`):
  Remark on the `(ab)^3(cb)^3` critical threshold coincidence (lines 74–76).
- `main.tex` (`arXiv:2411.10324`):
  Cipra et al. threshold inequalities and `J (BA)^n` formulation (lines 914–948).

## Formalization Notes

None.
-/

public section

open Matrix WithLp

namespace Papers.arxiv_2411_10324

section CipraThresholdsAndCoincidence

/-- Three-particle inelastic collapse critical restitution coefficient $7 - 4\sqrt{3}$. -/
noncomputable def threeBallCritR : ℝ := 7 - 4 * Real.sqrt 3
theorem threeBallCritR_def : threeBallCritR = 7 - 4 * Real.sqrt 3 := by rfl

/-- Maximal stability threshold $3 - 2\sqrt{2}$ for the $(ab)^2(cb)^2$ pattern. -/
noncomputable def cipraMaxR2 : ℝ := 3 - 2 * Real.sqrt 2
theorem cipraMaxR2_def : cipraMaxR2 = 3 - 2 * Real.sqrt 2 := by rfl

/-- Maximal stability threshold $5 - 2\sqrt{6}$ for the $(ab)^3(cb)^3$ pattern. -/
noncomputable def cipraMaxR3 : ℝ := 5 - 2 * Real.sqrt 6
theorem cipraMaxR3_def : cipraMaxR3 = 5 - 2 * Real.sqrt 6 := by rfl

/-- Exact equality `cipraMaxR3 = ababcbCritR`. -/
theorem cipraMaxR3_eq_ababcbCritR : cipraMaxR3 = ababcbCritR := by
  rw [cipraMaxR3_def, ababcbCritR_def]

/-- Maximal stability threshold $3 + 2\sqrt{2} - 2\sqrt{4 + 3\sqrt{2}}$ for $(ab)^4(cb)^4$. -/
noncomputable def cipraMaxR4 : ℝ := 3 + 2 * Real.sqrt 2 - 2 * Real.sqrt (4 + 3 * Real.sqrt 2)
theorem cipraMaxR4_def : cipraMaxR4 = 3 + 2 * Real.sqrt 2 - 2 * Real.sqrt (4 + 3 * Real.sqrt 2) :=
  by rfl

/-- Maximal stability threshold $4 + \sqrt{5} - 2\sqrt{5 + 2\sqrt{5}}$ for $(ab)^5(cb)^5$. -/
noncomputable def cipraMaxR5 : ℝ := 4 + Real.sqrt 5 - 2 * Real.sqrt (5 + 2 * Real.sqrt 5)
theorem cipraMaxR5_def : cipraMaxR5 = 4 + Real.sqrt 5 - 2 * Real.sqrt (5 + 2 * Real.sqrt 5) :=
  by rfl

/-- Maximal stability threshold $3 + 2\sqrt{3} - 2\sqrt{5 + 3\sqrt{3}}$ for $(ab)^6(cb)^6$. -/
noncomputable def cipraMaxR6 : ℝ := 3 + 2 * Real.sqrt 3 - 2 * Real.sqrt (5 + 3 * Real.sqrt 3)
theorem cipraMaxR6_def : cipraMaxR6 = 3 + 2 * Real.sqrt 3 - 2 * Real.sqrt (5 + 3 * Real.sqrt 3) :=
  by rfl

/-- Unique real root of `cipraExistPoly` in $(0, 1)$. -/
noncomputable def cipraExistR : ℝ := Classical.choose existsUnique_root_cipraExistPoly_Ioo.exists
theorem cipraExistR_spec : cipraExistR ∈ Set.Ioo (0 : ℝ) 1 ∧ cipraExistPoly cipraExistR = 0 :=
  Classical.choose_spec existsUnique_root_cipraExistPoly_Ioo.exists
theorem cipraExistR_mem_Ioo : cipraExistR ∈ Set.Ioo (0 : ℝ) 1 := cipraExistR_spec.1
theorem cipraExistPoly_cipraExistR : cipraExistPoly cipraExistR = 0 := cipraExistR_spec.2

/-- Minimal quadratic equation for `cipraMaxR2`. -/
theorem cipraMaxR2_sq_sub_six_add_one : cipraMaxR2 ^ 2 - 6 * cipraMaxR2 + 1 = 0 := by
  rw [cipraMaxR2_def]; linear_combination 4 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

/-- Tight rational enclosure $0.17157 < 3 - 2\sqrt{2} < 0.17158$. -/
theorem cipraMaxR2_bounds :
    (17157 : ℝ) / 100000 < cipraMaxR2 ∧ cipraMaxR2 < 17158 / 100000 := by
  rw [cipraMaxR2_def]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  constructor <;> by_contra h <;> push Not at h <;> nlinarith

theorem cipraMaxR2_pos : 0 < cipraMaxR2 := by linarith [cipraMaxR2_bounds.1]
theorem cipraMaxR2_lt_one : cipraMaxR2 < 1 := by linarith [cipraMaxR2_bounds.2]
theorem cipraMaxR2_mem_Ioo : cipraMaxR2 ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨cipraMaxR2_pos, cipraMaxR2_lt_one⟩

private lemma quadTwo_factor (r : ℝ) :
    r ^ 2 - 6 * r + 1 = (r - cipraMaxR2) * (r - (6 - cipraMaxR2)) := by
  linear_combination cipraMaxR2_sq_sub_six_add_one

private lemma quadTwo_other_neg {r : ℝ} (hr : r ≤ 1) : r - (6 - cipraMaxR2) < 0 := by
  linarith [cipraMaxR2_lt_one]

/-- On `(0, 1)`, `r ^ 2 - 6 * r + 1 > 0` iff `r < cipraMaxR2`. -/
theorem quadTwo_pos_iff {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    0 < r ^ 2 - 6 * r + 1 ↔ r < cipraMaxR2 := by
  rw [quadTwo_factor]; have hneg := quadTwo_other_neg hr.2.le
  constructor <;> intro h <;> nlinarith

/-- On `(0, 1)`, `r ^ 2 - 6 * r + 1 = 0` iff `r = cipraMaxR2`. -/
theorem quadTwo_eq_zero_iff {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    r ^ 2 - 6 * r + 1 = 0 ↔ r = cipraMaxR2 := by
  rw [quadTwo_factor]; have hneg := quadTwo_other_neg hr.2.le
  exact ⟨fun h ↦ by rcases mul_eq_zero.mp h with h1 | h2 <;> linarith, fun h ↦ by subst h; simp⟩

/-- On `(0, 1)`, `r ^ 2 - 6 * r + 1 < 0` iff `cipraMaxR2 < r`. -/
theorem quadTwo_neg_iff {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    r ^ 2 - 6 * r + 1 < 0 ↔ cipraMaxR2 < r := by
  rw [quadTwo_factor]; have hneg := quadTwo_other_neg hr.2.le
  constructor <;> intro h <;> nlinarith

/-- Minimal quartic equation for `cipraMaxR4`. -/
theorem cipraMaxR4_quartic :
    cipraMaxR4 ^ 4 - 12 * cipraMaxR4 ^ 3 + 6 * cipraMaxR4 ^ 2 - 12 * cipraMaxR4 + 1 = 0 := by
  rw [cipraMaxR4_def]
  set s := Real.sqrt 2; set t := Real.sqrt (4 + 3 * s)
  have hs : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ht : t ^ 2 = 4 + 3 * s := Real.sq_sqrt (by positivity)
  have h1 : (3 + 2 * s - 2 * t) ^ 2 - 6 * (3 + 2 * s - 2 * t) + 1 =
      4 * (3 + 2 * s - 2 * t) * s := by
    linear_combination 4 * ht - 4 * hs
  have h2 : (3 + 2 * s - 2 * t) ^ 2 - 6 * (3 + 2 * s - 2 * t) + 1 -
      4 * (3 + 2 * s - 2 * t) * s = 0 := sub_eq_zero.mpr h1
  linear_combination
    ((3 + 2 * s - 2 * t) ^ 2 - 6 * (3 + 2 * s - 2 * t) + 1 + 4 * (3 + 2 * s - 2 * t) * s) * h2 +
    16 * (3 + 2 * s - 2 * t) ^ 2 * hs

/-- Minimal quartic equation for `cipraMaxR5`. -/
theorem cipraMaxR5_quartic :
    cipraMaxR5 ^ 4 - 16 * cipraMaxR5 ^ 3 + 46 * cipraMaxR5 ^ 2 - 16 * cipraMaxR5 + 1 = 0 := by
  rw [cipraMaxR5_def]
  set s := Real.sqrt 5; set t := Real.sqrt (5 + 2 * s)
  have hs : s ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have ht : t ^ 2 = 5 + 2 * s := Real.sq_sqrt (by positivity)
  have h1 : (4 + s - 2 * t) ^ 2 - 8 * (4 + s - 2 * t) + 1 = 2 * (4 + s - 2 * t) * s := by
    linear_combination 4 * ht - hs
  have h2 : (4 + s - 2 * t) ^ 2 - 8 * (4 + s - 2 * t) + 1 - 2 * (4 + s - 2 * t) * s = 0 :=
    sub_eq_zero.mpr h1
  linear_combination
    ((4 + s - 2 * t) ^ 2 - 8 * (4 + s - 2 * t) + 1 + 2 * (4 + s - 2 * t) * s) * h2 +
    4 * (4 + s - 2 * t) ^ 2 * hs

/-- Minimal quartic equation for `cipraMaxR6`. -/
theorem cipraMaxR6_quartic :
    cipraMaxR6 ^ 4 - 12 * cipraMaxR6 ^ 3 - 10 * cipraMaxR6 ^ 2 - 12 * cipraMaxR6 + 1 = 0 := by
  rw [cipraMaxR6_def]
  set s := Real.sqrt 3; set t := Real.sqrt (5 + 3 * s)
  have hs : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ht : t ^ 2 = 5 + 3 * s := Real.sq_sqrt (by positivity)
  have h1 : (3 + 2 * s - 2 * t) ^ 2 - 6 * (3 + 2 * s - 2 * t) + 1 =
      4 * (3 + 2 * s - 2 * t) * s := by
    linear_combination 4 * ht - 4 * hs
  have h2 : (3 + 2 * s - 2 * t) ^ 2 - 6 * (3 + 2 * s - 2 * t) + 1 -
      4 * (3 + 2 * s - 2 * t) * s = 0 := sub_eq_zero.mpr h1
  linear_combination
    ((3 + 2 * s - 2 * t) ^ 2 - 6 * (3 + 2 * s - 2 * t) + 1 + 4 * (3 + 2 * s - 2 * t) * s) * h2 +
    16 * (3 + 2 * s - 2 * t) ^ 2 * hs

private lemma sqrt_bounds_of_sq {a b x : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hlo : a ^ 2 < x) (hhi : x < b ^ 2) : a < Real.sqrt x ∧ Real.sqrt x < b := by
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
  have hnn : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  constructor <;> by_contra h <;> push Not at h <;> nlinarith

/-- Rational bounds on `threeBallCritR`, `cipraMaxR6`, `cipraMaxR5`, `cipraMaxR4`, `cipraMaxR3`,
and `cipraExistR`. -/
theorem cipra_threshold_bounds :
    (0 < threeBallCritR ∧ threeBallCritR < 75 / 1000) ∧
    ((75 : ℝ) / 1000 < cipraMaxR6 ∧ cipraMaxR6 < 79 / 1000) ∧
    ((79 : ℝ) / 1000 < cipraMaxR5 ∧ cipraMaxR5 < 83 / 1000) ∧
    ((83 : ℝ) / 1000 < cipraMaxR4 ∧ cipraMaxR4 < 95 / 1000) ∧
    ((95 : ℝ) / 1000 < cipraMaxR3 ∧ cipraMaxR3 < 15 / 100) ∧
    ((1916 : ℝ) / 10000 < cipraExistR ∧ cipraExistR < 1917 / 10000) := by
  obtain ⟨hs2_lo, hs2_hi⟩ :=
    sqrt_bounds_of_sq (a := 14142 / 10000) (b := 14143 / 10000) (x := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hs3_lo, hs3_hi⟩ :=
    sqrt_bounds_of_sq (a := 17320 / 10000) (b := 17321 / 10000) (x := 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hs5_lo, hs5_hi⟩ :=
    sqrt_bounds_of_sq (a := 22360 / 10000) (b := 22361 / 10000) (x := 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨ht4_lo, ht4_hi⟩ :=
    sqrt_bounds_of_sq (a := 28709 / 10000) (b := 28711 / 10000) (x := 4 + 3 * Real.sqrt 2)
      (by positivity) (by norm_num) (by norm_num) (by linarith) (by linarith)
  obtain ⟨ht5_lo, ht5_hi⟩ :=
    sqrt_bounds_of_sq (a := 30776 / 10000) (b := 30777 / 10000) (x := 5 + 2 * Real.sqrt 5)
      (by positivity) (by norm_num) (by norm_num) (by linarith) (by linarith)
  obtain ⟨ht6_lo, ht6_hi⟩ :=
    sqrt_bounds_of_sq (a := 31931 / 10000) (b := 31932 / 10000) (x := 5 + 3 * Real.sqrt 3)
      (by positivity) (by norm_num) (by norm_num) (by linarith) (by linarith)
  obtain ⟨r₀, ⟨hr₀_ioo, h0⟩, _⟩ := existsUnique_root_cipraExistPoly_Ioo_tight
  have hex : cipraExistR = r₀ :=
    existsUnique_root_cipraExistPoly_Ioo.unique cipraExistR_spec
      ⟨⟨by linarith [hr₀_ioo.1], by linarith [hr₀_ioo.2]⟩, h0⟩
  refine ⟨⟨by rw [threeBallCritR_def]; linarith, by rw [threeBallCritR_def]; linarith⟩,
    ⟨by rw [cipraMaxR6_def]; linarith, by rw [cipraMaxR6_def]; linarith⟩,
    ⟨by rw [cipraMaxR5_def]; linarith, by rw [cipraMaxR5_def]; linarith⟩,
    ⟨by rw [cipraMaxR4_def]; linarith, by rw [cipraMaxR4_def]; linarith⟩,
    ⟨by rw [cipraMaxR3_eq_ababcbCritR]; linarith [ababcbCritR_bounds.1],
      by rw [cipraMaxR3_eq_ababcbCritR]; linarith [ababcbCritR_bounds.2]⟩,
    ⟨hex ▸ hr₀_ioo.1, hex ▸ hr₀_ioo.2⟩⟩

/-- Strict ascending ordering of all Section 5 Cipra thresholds. -/
theorem cipra_thresholds_strictMono :
    threeBallCritR < cipraMaxR6 ∧ cipraMaxR6 < cipraMaxR5 ∧ cipraMaxR5 < cipraMaxR4 ∧
      cipraMaxR4 < cipraMaxR3 ∧ cipraMaxR3 < cipraMaxR2 ∧ cipraMaxR2 < cipraExistR := by
  obtain ⟨h3b, h6, h5, h4, h3, hex⟩ := cipra_threshold_bounds
  exact ⟨by linarith, by linarith, by linarith, by linarith,
    by linarith [cipraMaxR2_bounds.1], by linarith [cipraMaxR2_bounds.2]⟩

/-- Coordinate-reversal matrix `J` swapping collision indices `0 ↔ 2` (`a ↔ c`). -/
noncomputable def swapCoordMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 0, 1], ![0, 1, 0], ![1, 0, 0]]
theorem swapCoordMatrix_def :
    swapCoordMatrix = Matrix.of ![![0, 0, 1], ![0, 1, 0], ![1, 0, 0]] := by rfl

/-- Half-period symmetric matrix `J * (B * A)^n` for the `(ab)^n (cb)^n` pattern. -/
noncomputable def symAbCbMatrix (n : ℕ) (r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  swapCoordMatrix * (collisionMatrixB r * collisionMatrixA r) ^ n
theorem symAbCbMatrix_def (n : ℕ) (r : ℝ) :
    symAbCbMatrix n r = swapCoordMatrix * (collisionMatrixB r * collisionMatrixA r) ^ n := by rfl

theorem swapCoordMatrix_sq : swapCoordMatrix * swapCoordMatrix = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [swapCoordMatrix_def, Matrix.mul_apply, Fin.sum_univ_three]

theorem swapCoordMatrix_conj_ba (r : ℝ) :
    swapCoordMatrix * (collisionMatrixB r * collisionMatrixA r) * swapCoordMatrix =
      collisionMatrixB r * collisionMatrixC r := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [swapCoordMatrix_def, collisionMatrixA_def, collisionMatrixB_def,
      collisionMatrixC_def, Matrix.mul_apply, Fin.sum_univ_three]; ring

/-- Full-period matrix `(B * C)^n * (B * A)^n` factors as the square of `symAbCbMatrix n r`. -/
theorem collisionMatrix_abcb_eq_symAbCbMatrix_sq (n : ℕ) (r : ℝ) :
    (collisionMatrixB r * collisionMatrixC r) ^ n * (collisionMatrixB r * collisionMatrixA r) ^ n =
      symAbCbMatrix n r ^ 2 := by
  rw [← swapCoordMatrix_conj_ba r]
  have hconj : (swapCoordMatrix * (collisionMatrixB r * collisionMatrixA r) * swapCoordMatrix) ^ n =
      swapCoordMatrix * (collisionMatrixB r * collisionMatrixA r) ^ n * swapCoordMatrix := by
    induction n with
    | zero => simp [swapCoordMatrix_sq]
    | succ k ih =>
      calc (swapCoordMatrix * (collisionMatrixB r * collisionMatrixA r) * swapCoordMatrix) ^ (k + 1)
          = (swapCoordMatrix * (collisionMatrixB r * collisionMatrixA r) * swapCoordMatrix) ^ k *
              (swapCoordMatrix * (collisionMatrixB r * collisionMatrixA r) * swapCoordMatrix) := by
            rw [pow_succ]
        _ = (swapCoordMatrix * (collisionMatrixB r * collisionMatrixA r) ^ k * swapCoordMatrix) *
              (swapCoordMatrix * (collisionMatrixB r * collisionMatrixA r) * swapCoordMatrix) := by
            rw [ih]
        _ = swapCoordMatrix * (collisionMatrixB r * collisionMatrixA r) ^ k *
              (swapCoordMatrix * swapCoordMatrix) *
              (collisionMatrixB r * collisionMatrixA r) * swapCoordMatrix := by
            simp only [Matrix.mul_assoc]
        _ = swapCoordMatrix * (collisionMatrixB r * collisionMatrixA r) ^ (k + 1) *
              swapCoordMatrix := by
            rw [swapCoordMatrix_sq, Matrix.mul_one, pow_succ]; simp only [Matrix.mul_assoc]
  rw [hconj, symAbCbMatrix_def, sq]; simp only [Matrix.mul_assoc]

private lemma ba_pow_two_entries (r : ℝ) :
    ((collisionMatrixB r * collisionMatrixA r) ^ 2) 1 0 =
      -r * (r + 1) * (r ^ 2 - 6 * r + 1) / 8 ∧
    ((collisionMatrixB r * collisionMatrixA r) ^ 2) 0 1 =
      (r + 1) * (r ^ 2 - 6 * r + 1) / 8 := by
  rw [sq]
  constructor <;>
    simp [collisionMatrixA_def, collisionMatrixB_def, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private lemma ba_pow_three_entries (r : ℝ) :
    ((collisionMatrixB r * collisionMatrixA r) ^ 3) 1 0 =
      -r * (r + 1) * (r - 1) ^ 2 * (r ^ 2 - 10 * r + 1) / 32 ∧
    ((collisionMatrixB r * collisionMatrixA r) ^ 3) 0 1 =
      (r + 1) * (r - 1) ^ 2 * (r ^ 2 - 10 * r + 1) / 32 ∧
    ((collisionMatrixB r * collisionMatrixA r) ^ 3) 1 1 =
      -(r + 5) * (r ^ 2 - 10 * r + 1) * (r ^ 2 - 3 * r + 32) / 16 + 10 - 99 * r ∧
    ((collisionMatrixB r * collisionMatrixA r) ^ 3) 0 2 = 0 ∧
    ((collisionMatrixB r * collisionMatrixA r) ^ 3) 1 2 = 0 ∧
    ((collisionMatrixB r * collisionMatrixA r) ^ 3) 2 2 = 1 := by
  rw [pow_succ, sq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [collisionMatrixA_def, collisionMatrixB_def, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- Exact `(1, 0)` entry of `(B * A)^2` and characterization of its vanishing in `(0, 1)`. -/
theorem ba_pow_two_entry_10 (r : ℝ) :
    ((collisionMatrixB r * collisionMatrixA r) ^ 2) 1 0 =
      -r * (r + 1) * (r ^ 2 - 6 * r + 1) / 8 :=
  (ba_pow_two_entries r).1

theorem ba_pow_two_entry_10_eq_zero_iff {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ((collisionMatrixB r * collisionMatrixA r) ^ 2) 1 0 = 0 ↔ r = cipraMaxR2 := by
  rw [ba_pow_two_entry_10]
  have h1 : -r ≠ 0 := neg_ne_zero.mpr hr.1.ne'
  have h2 : r + 1 ≠ 0 := by linarith [hr.1]
  rw [div_eq_zero_iff, mul_eq_zero, mul_eq_zero]
  simp only [h1, h2, OfNat.ofNat_ne_zero, or_false, false_or]
  exact quadTwo_eq_zero_iff hr

/-- Exact `(1, 0)` entry of `(B * A)^3` and characterization of its vanishing in `(0, 1)`. -/
theorem ba_pow_three_entry_10 (r : ℝ) :
    ((collisionMatrixB r * collisionMatrixA r) ^ 3) 1 0 =
      -r * (r + 1) * (r - 1) ^ 2 * (r ^ 2 - 10 * r + 1) / 32 :=
  (ba_pow_three_entries r).1

theorem ba_pow_three_entry_10_eq_zero_iff {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ((collisionMatrixB r * collisionMatrixA r) ^ 3) 1 0 = 0 ↔ r = cipraMaxR3 := by
  rw [ba_pow_three_entry_10, cipraMaxR3_eq_ababcbCritR]
  have h1 : -r ≠ 0 := neg_ne_zero.mpr hr.1.ne'
  have h2 : r + 1 ≠ 0 := by linarith [hr.1]
  have h3 : (r - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hr.2.ne)
  rw [div_eq_zero_iff, mul_eq_zero, mul_eq_zero, mul_eq_zero]
  simp only [h1, h2, h3, OfNat.ofNat_ne_zero, or_false, false_or]
  exact quadCrit_eq_zero_iff hr

/-- `(ab)^3(cb)^3` threshold coincidence at `r = ababcbCritR`: `(B * A)^3` maps `span{e_0, e_2}`
into `span{e_0, e_2}`, fixes `e_2`, and `symAbCbMatrix 3 ababcbCritR` scales `q 1` by
`10 - 99 * ababcbCritR`. -/
theorem ababcb_cipra_three_coincidence :
    ((collisionMatrixB ababcbCritR * collisionMatrixA ababcbCritR) ^ 3) 1 0 = 0 ∧
    ((collisionMatrixB ababcbCritR * collisionMatrixA ababcbCritR) ^ 3) 0 1 = 0 ∧
    (((collisionMatrixB ababcbCritR * collisionMatrixA ababcbCritR) ^ 3) *ᵥ ![1, 0, 0]) 1 = 0 ∧
    ((collisionMatrixB ababcbCritR * collisionMatrixA ababcbCritR) ^ 3) *ᵥ ![0, 0, 1] = ![0, 0, 1] ∧
    ∀ q : Fin 3 → ℝ,
      (symAbCbMatrix 3 ababcbCritR *ᵥ q) 1 = (10 - 99 * ababcbCritR) * q 1 := by
  obtain ⟨h10, h01, h11, h02, h12, h22⟩ := ba_pow_three_entries ababcbCritR
  have hq := ababcbCritR_sq_sub_ten_add_one
  have h10z : ((collisionMatrixB ababcbCritR * collisionMatrixA ababcbCritR) ^ 3) 1 0 = 0 := by
    rw [h10, hq]; ring
  have h01z : ((collisionMatrixB ababcbCritR * collisionMatrixA ababcbCritR) ^ 3) 0 1 = 0 := by
    rw [h01, hq]; ring
  have h11e : ((collisionMatrixB ababcbCritR * collisionMatrixA ababcbCritR) ^ 3) 1 1 =
      10 - 99 * ababcbCritR := by rw [h11, hq]; ring
  refine ⟨h10z, h01z, ?_, ?_, fun q ↦ ?_⟩
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h10z]
  · ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h02, h12, h22]
  · simp only [symAbCbMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.mul_apply, swapCoordMatrix_def, Matrix.of_apply, cons_val_zero, cons_val_one,
      cons_val_two, tail_cons, head_cons, zero_mul, one_mul, zero_add, add_zero, h10z, h12, h11e]

/-- Entry `(1, 0)` vanishing for `(B * A) ^ n` (`n = 4, 5, 6`) at `cipraMaxR4`, `cipraMaxR5`,
and `cipraMaxR6`. -/
theorem ba_pow_four_entry_10_at_cipraMaxR4 :
    ((collisionMatrixB cipraMaxR4 * collisionMatrixA cipraMaxR4) ^ 4) 1 0 = 0 := by
  have hpow : (collisionMatrixB cipraMaxR4 * collisionMatrixA cipraMaxR4) ^ 4 =
      ((collisionMatrixB cipraMaxR4 * collisionMatrixA cipraMaxR4) ^ 2) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]
  have h : ((collisionMatrixB cipraMaxR4 * collisionMatrixA cipraMaxR4) ^ 4) 1 0 =
      -(cipraMaxR4 * (cipraMaxR4 + 1) * (cipraMaxR4 ^ 2 - 6 * cipraMaxR4 + 1) *
        (cipraMaxR4 ^ 4 - 12 * cipraMaxR4 ^ 3 + 6 * cipraMaxR4 ^ 2 -
          12 * cipraMaxR4 + 1)) / 128 := by
    rw [hpow, sq, sq]
    simp [collisionMatrixA_def, collisionMatrixB_def, Matrix.mul_apply, Fin.sum_univ_three]; ring
  rw [h, cipraMaxR4_quartic]; ring

theorem ba_pow_five_entry_10_at_cipraMaxR5 :
    ((collisionMatrixB cipraMaxR5 * collisionMatrixA cipraMaxR5) ^ 5) 1 0 = 0 := by
  have hpow : (collisionMatrixB cipraMaxR5 * collisionMatrixA cipraMaxR5) ^ 5 =
      ((collisionMatrixB cipraMaxR5 * collisionMatrixA cipraMaxR5) ^ 2) ^ 2 *
        (collisionMatrixB cipraMaxR5 * collisionMatrixA cipraMaxR5) := by
    rw [show (5 : ℕ) = 2 * 2 + 1 by rfl, pow_add, pow_mul, pow_one]
  have h : ((collisionMatrixB cipraMaxR5 * collisionMatrixA cipraMaxR5) ^ 5) 1 0 =
      -(cipraMaxR5 * (cipraMaxR5 + 1) *
        (cipraMaxR5 ^ 4 - 8 * cipraMaxR5 ^ 3 - 2 * cipraMaxR5 ^ 2 - 8 * cipraMaxR5 + 1) *
        (cipraMaxR5 ^ 4 - 16 * cipraMaxR5 ^ 3 + 46 * cipraMaxR5 ^ 2 -
          16 * cipraMaxR5 + 1)) / 512 := by
    rw [hpow, sq, sq]
    simp [collisionMatrixA_def, collisionMatrixB_def, Matrix.mul_apply, Fin.sum_univ_three]; ring
  rw [h, cipraMaxR5_quartic]; ring

theorem ba_pow_six_entry_10_at_cipraMaxR6 :
    ((collisionMatrixB cipraMaxR6 * collisionMatrixA cipraMaxR6) ^ 6) 1 0 = 0 := by
  have hpow : (collisionMatrixB cipraMaxR6 * collisionMatrixA cipraMaxR6) ^ 6 =
      ((collisionMatrixB cipraMaxR6 * collisionMatrixA cipraMaxR6) ^ 3) ^ 2 := by
    rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul]
  have h : ((collisionMatrixB cipraMaxR6 * collisionMatrixA cipraMaxR6) ^ 6) 1 0 =
      -(cipraMaxR6 * (cipraMaxR6 - 1) ^ 2 * (cipraMaxR6 + 1) *
        (cipraMaxR6 ^ 2 - 10 * cipraMaxR6 + 1) * (cipraMaxR6 ^ 2 - 6 * cipraMaxR6 + 1) *
        (cipraMaxR6 ^ 4 - 12 * cipraMaxR6 ^ 3 - 10 * cipraMaxR6 ^ 2 -
          12 * cipraMaxR6 + 1)) / 2048 := by
    rw [hpow, sq, pow_succ, sq]
    simp [collisionMatrixA_def, collisionMatrixB_def, Matrix.mul_apply, Fin.sum_univ_three]; ring
  rw [h, cipraMaxR6_quartic]; ring

end CipraThresholdsAndCoincidence

end Papers.arxiv_2411_10324
