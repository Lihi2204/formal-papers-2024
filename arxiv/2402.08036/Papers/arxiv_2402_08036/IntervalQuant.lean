module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pigar Biteng, Mathieu Caguiat, Tsianna
   Dominguez, Mrinal Kanti Roychowdhury, "Conditional quantization for uniform distributions on
   line segments and regular polygons", arXiv:2402.08036, https://arxiv.org/abs/2402.08036.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08036.Defs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Optimal Quantization Grids and Distortion Bounds on Compact Intervals

Explicit optimal point configurations and sharp distortion lower bounds on $[u, v]$ under
endpoint constraints (both endpoints fixed, right endpoint fixed, left endpoint fixed, or
unconstrained).

## Main declarations

- `Papers.arxiv_2402_08036.gridBoth`, `Papers.arxiv_2402_08036.gridBothSet`: optimal $m$-point
  uniform grid on $[u, v]$ containing both endpoints ($m \ge 2$).
- `Papers.arxiv_2402_08036.gridRight`, `Papers.arxiv_2402_08036.gridRightSet`: optimal $m$-point
  grid on $[u, v]$ containing the right endpoint $v$ ($m \ge 1$).
- `Papers.arxiv_2402_08036.gridLeft`, `Papers.arxiv_2402_08036.gridLeftSet`: optimal $m$-point
  grid on $[u, v]$ containing the left endpoint $u$ ($m \ge 1$).
- `Papers.arxiv_2402_08036.integral_minSqDist_ge_both`,
  `Papers.arxiv_2402_08036.integral_minSqDist_eq_both_iff`: sharp distortion lower bound and
  uniqueness with both endpoints fixed.
- `Papers.arxiv_2402_08036.integral_minSqDist_ge_right`,
  `Papers.arxiv_2402_08036.integral_minSqDist_eq_right_iff`: sharp distortion lower bound and
  uniqueness with right endpoint fixed.
- `Papers.arxiv_2402_08036.integral_minSqDist_ge_left`,
  `Papers.arxiv_2402_08036.integral_minSqDist_eq_left_iff`: sharp distortion lower bound and
  uniqueness with left endpoint fixed.
- `Papers.arxiv_2402_08036.integral_minSqDist_ge_free`: lower bound for unconstrained codebooks
  on $[u, v]$.

## Source correspondence

Corresponds to the single-interval distortion calculus in `main.tex`
(Section 2, proof of Proposition `\label{prop0}`, lines 324–398).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2402_08036

section Grids

/-- Optimal $m$-point grid on $[u, v]$ containing both endpoints ($m \ge 2$), indexed by `Fin m`. -/
noncomputable def gridBoth (u v : ℝ) (m : ℕ) (j : Fin m) : ℝ :=
  u + (j : ℝ) / ((m : ℝ) - 1) * (v - u)

/-- Definitional unfolding of `gridBoth`. -/
theorem gridBoth_def (u v : ℝ) (m : ℕ) (j : Fin m) :
    gridBoth u v m j = u + (j : ℝ) / ((m : ℝ) - 1) * (v - u) := rfl

/-- Finite set of points of `gridBoth u v m`. -/
noncomputable def gridBothSet (u v : ℝ) (m : ℕ) : Finset ℝ :=
  Finset.univ.image (gridBoth u v m)

/-- Definitional unfolding of `gridBothSet`. -/
theorem gridBothSet_def (u v : ℝ) (m : ℕ) :
    gridBothSet u v m = Finset.univ.image (gridBoth u v m) := rfl

/-- `gridBoth u v m` is strictly increasing when `u < v` and `2 ≤ m`. -/
theorem gridBoth_strictMono {u v : ℝ} (huv : u < v) {m : ℕ} (hm : 2 ≤ m) :
    StrictMono (gridBoth u v m) := by
  intro i j hij
  simp only [gridBoth_def]
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hij' : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
  have hdiv : (i : ℝ) / ((m : ℝ) - 1) < (j : ℝ) / ((m : ℝ) - 1) :=
    div_lt_div_of_pos_right hij' hm1
  linarith [mul_lt_mul_of_pos_right hdiv (sub_pos.mpr huv)]

/-- Cardinality of `gridBothSet u v m` when `u < v` and `2 ≤ m`. -/
@[simp, grind =]
theorem card_gridBothSet {u v : ℝ} (huv : u < v) {m : ℕ} (hm : 2 ≤ m) :
    (gridBothSet u v m).card = m := by
  rw [gridBothSet_def, Finset.card_image_of_injective _ (gridBoth_strictMono huv hm).injective,
    Finset.card_univ, Fintype.card_fin]

/-- Left endpoint `u` belongs to `gridBothSet u v m` for `1 ≤ m`. -/
theorem left_mem_gridBothSet (u v : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    u ∈ gridBothSet u v m := by
  rw [gridBothSet_def, Finset.mem_image]
  refine ⟨⟨0, by omega⟩, Finset.mem_univ _, ?_⟩
  simp [gridBoth_def]

/-- Right endpoint `v` belongs to `gridBothSet u v m` for `2 ≤ m`. -/
theorem right_mem_gridBothSet (u v : ℝ) {m : ℕ} (hm : 2 ≤ m) :
    v ∈ gridBothSet u v m := by
  rw [gridBothSet_def, Finset.mem_image]
  refine ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, ?_⟩
  have hm1 : (m : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  simp [gridBoth_def, hcast, div_self hm1]

/-- Every point of `gridBothSet u v m` lies in `Set.Icc u v` when `u ≤ v` and `2 ≤ m`. -/
theorem gridBothSet_subset_Icc {u v : ℝ} (huv : u ≤ v) {m : ℕ} (hm : 2 ≤ m) :
    (gridBothSet u v m : Set ℝ) ⊆ Set.Icc u v := by
  intro x hx
  simp only [Finset.mem_coe, gridBothSet_def, Finset.mem_image, Finset.mem_univ, true_and] at hx
  obtain ⟨j, rfl⟩ := hx
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hj1 : (j : ℝ) ≤ (m : ℝ) - 1 := by
    have : (j : ℕ) ≤ m - 1 := Nat.le_pred_of_lt j.isLt
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [← hcast]
    exact_mod_cast this
  have h0 : 0 ≤ (j : ℝ) / ((m : ℝ) - 1) := div_nonneg (Nat.cast_nonneg _) hm1.le
  have h1 : (j : ℝ) / ((m : ℝ) - 1) ≤ 1 := (div_le_one hm1).mpr hj1
  simp only [gridBoth_def, Set.mem_Icc]
  constructor <;> nlinarith [sub_nonneg.mpr huv]

/-- Optimal $m$-point grid on $[u, v]$ containing the right endpoint $v$ ($m \ge 1$),
indexed by `Fin m`. -/
noncomputable def gridRight (u v : ℝ) (m : ℕ) (j : Fin m) : ℝ :=
  u + (2 * (j : ℝ) + 1) / (2 * (m : ℝ) - 1) * (v - u)

/-- Definitional unfolding of `gridRight`. -/
theorem gridRight_def (u v : ℝ) (m : ℕ) (j : Fin m) :
    gridRight u v m j = u + (2 * (j : ℝ) + 1) / (2 * (m : ℝ) - 1) * (v - u) := rfl

/-- Finite set of points of `gridRight u v m`. -/
noncomputable def gridRightSet (u v : ℝ) (m : ℕ) : Finset ℝ :=
  Finset.univ.image (gridRight u v m)

/-- Definitional unfolding of `gridRightSet`. -/
theorem gridRightSet_def (u v : ℝ) (m : ℕ) :
    gridRightSet u v m = Finset.univ.image (gridRight u v m) := rfl

/-- `gridRight u v m` is strictly increasing when `u < v` and `1 ≤ m`. -/
theorem gridRight_strictMono {u v : ℝ} (huv : u < v) {m : ℕ} (hm : 1 ≤ m) :
    StrictMono (gridRight u v m) := by
  intro i j hij
  simp only [gridRight_def]
  have hm1 : (0 : ℝ) < 2 * (m : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hij' : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
  have hdiv : (2 * (i : ℝ) + 1) / (2 * (m : ℝ) - 1) < (2 * (j : ℝ) + 1) / (2 * (m : ℝ) - 1) :=
    div_lt_div_of_pos_right (by linarith) hm1
  linarith [mul_lt_mul_of_pos_right hdiv (sub_pos.mpr huv)]

/-- Cardinality of `gridRightSet u v m` when `u < v` and `1 ≤ m`. -/
@[simp, grind =]
theorem card_gridRightSet {u v : ℝ} (huv : u < v) {m : ℕ} (hm : 1 ≤ m) :
    (gridRightSet u v m).card = m := by
  rw [gridRightSet_def, Finset.card_image_of_injective _ (gridRight_strictMono huv hm).injective,
    Finset.card_univ, Fintype.card_fin]

/-- Right endpoint `v` belongs to `gridRightSet u v m` for `1 ≤ m`. -/
theorem right_mem_gridRightSet (u v : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    v ∈ gridRightSet u v m := by
  rw [gridRightSet_def, Finset.mem_image]
  refine ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, ?_⟩
  have hm1 : 2 * (m : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
  have hnum : 2 * ((m - 1 : ℕ) : ℝ) + 1 = 2 * (m : ℝ) - 1 := by linarith
  simp [gridRight_def, hnum, div_self hm1]

/-- Every point of `gridRightSet u v m` lies in `Set.Icc u v` when `u ≤ v` and `1 ≤ m`. -/
theorem gridRightSet_subset_Icc {u v : ℝ} (huv : u ≤ v) {m : ℕ} (hm : 1 ≤ m) :
    (gridRightSet u v m : Set ℝ) ⊆ Set.Icc u v := by
  intro x hx
  simp only [Finset.mem_coe, gridRightSet_def, Finset.mem_image, Finset.mem_univ, true_and] at hx
  obtain ⟨j, rfl⟩ := hx
  have hm1 : (0 : ℝ) < 2 * (m : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hj1 : 2 * (j : ℝ) + 1 ≤ 2 * (m : ℝ) - 1 := by
    have : (j : ℕ) ≤ m - 1 := Nat.le_pred_of_lt j.isLt
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
    have hj' : (j : ℝ) ≤ (m : ℝ) - 1 := by rw [← hcast]; exact_mod_cast this
    linarith
  have h0 : 0 ≤ (2 * (j : ℝ) + 1) / (2 * (m : ℝ) - 1) := by positivity
  have h1 : (2 * (j : ℝ) + 1) / (2 * (m : ℝ) - 1) ≤ 1 := (div_le_one hm1).mpr hj1
  simp only [gridRight_def, Set.mem_Icc]
  constructor <;> nlinarith [sub_nonneg.mpr huv]

/-- Optimal $m$-point grid on $[u, v]$ containing the left endpoint $u$ ($m \ge 1$),
indexed by `Fin m`. -/
noncomputable def gridLeft (u v : ℝ) (m : ℕ) (j : Fin m) : ℝ :=
  u + 2 * (j : ℝ) / (2 * (m : ℝ) - 1) * (v - u)

/-- Definitional unfolding of `gridLeft`. -/
theorem gridLeft_def (u v : ℝ) (m : ℕ) (j : Fin m) :
    gridLeft u v m j = u + 2 * (j : ℝ) / (2 * (m : ℝ) - 1) * (v - u) := rfl

/-- Finite set of points of `gridLeft u v m`. -/
noncomputable def gridLeftSet (u v : ℝ) (m : ℕ) : Finset ℝ :=
  Finset.univ.image (gridLeft u v m)

/-- Definitional unfolding of `gridLeftSet`. -/
theorem gridLeftSet_def (u v : ℝ) (m : ℕ) :
    gridLeftSet u v m = Finset.univ.image (gridLeft u v m) := rfl

/-- `gridLeft u v m` is strictly increasing when `u < v` and `1 ≤ m`. -/
theorem gridLeft_strictMono {u v : ℝ} (huv : u < v) {m : ℕ} (hm : 1 ≤ m) :
    StrictMono (gridLeft u v m) := by
  intro i j hij
  simp only [gridLeft_def]
  have hm1 : (0 : ℝ) < 2 * (m : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hij' : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
  have hdiv : 2 * (i : ℝ) / (2 * (m : ℝ) - 1) < 2 * (j : ℝ) / (2 * (m : ℝ) - 1) :=
    div_lt_div_of_pos_right (by linarith) hm1
  linarith [mul_lt_mul_of_pos_right hdiv (sub_pos.mpr huv)]

/-- Cardinality of `gridLeftSet u v m` when `u < v` and `1 ≤ m`. -/
@[simp, grind =]
theorem card_gridLeftSet {u v : ℝ} (huv : u < v) {m : ℕ} (hm : 1 ≤ m) :
    (gridLeftSet u v m).card = m := by
  rw [gridLeftSet_def, Finset.card_image_of_injective _ (gridLeft_strictMono huv hm).injective,
    Finset.card_univ, Fintype.card_fin]

/-- Left endpoint `u` belongs to `gridLeftSet u v m` for `1 ≤ m`. -/
theorem left_mem_gridLeftSet (u v : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    u ∈ gridLeftSet u v m := by
  rw [gridLeftSet_def, Finset.mem_image]
  refine ⟨⟨0, by omega⟩, Finset.mem_univ _, ?_⟩
  simp [gridLeft_def]

/-- Every point of `gridLeftSet u v m` lies in `Set.Icc u v` when `u ≤ v` and `1 ≤ m`. -/
theorem gridLeftSet_subset_Icc {u v : ℝ} (huv : u ≤ v) {m : ℕ} (hm : 1 ≤ m) :
    (gridLeftSet u v m : Set ℝ) ⊆ Set.Icc u v := by
  intro x hx
  simp only [Finset.mem_coe, gridLeftSet_def, Finset.mem_image, Finset.mem_univ, true_and] at hx
  obtain ⟨j, rfl⟩ := hx
  have hm1 : (0 : ℝ) < 2 * (m : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hj1 : 2 * (j : ℝ) ≤ 2 * (m : ℝ) - 1 := by
    have : (j : ℕ) ≤ m - 1 := Nat.le_pred_of_lt j.isLt
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
    have hj' : (j : ℝ) ≤ (m : ℝ) - 1 := by rw [← hcast]; exact_mod_cast this
    linarith
  have h0 : 0 ≤ 2 * (j : ℝ) / (2 * (m : ℝ) - 1) := by positivity
  have h1 : 2 * (j : ℝ) / (2 * (m : ℝ) - 1) ≤ 1 := (div_le_one hm1).mpr hj1
  simp only [gridLeft_def, Set.mem_Icc]
  constructor <;> nlinarith [sub_nonneg.mpr huv]

end Grids

section IntervalIntegrals

private lemma image_orderEmbOfFin {S : Finset ℝ} {m : ℕ} (hcard : S.card = m) :
    Finset.univ.image (S.orderEmbOfFin hcard) = S := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro y hy
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.orderEmbOfFin_mem S hcard j
  · rw [Finset.card_image_of_injective _ (S.orderEmbOfFin hcard).injective,
      Finset.card_univ, Fintype.card_fin, hcard]

private lemma integral_sq_sub (p q c : ℝ) :
    ∫ t in p..q, (t - c) ^ 2 = ((q - c) ^ 3 - (p - c) ^ 3) / 3 := by
  rw [intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ 2) c, integral_pow]
  norm_num

private lemma integral_minSqDist_left_edge {S : Finset ℝ} {u x0 : ℝ}
    (hx0 : x0 ∈ S) (hux : u ≤ x0) (hmin : ∀ y ∈ S, x0 ≤ y) :
    ∫ t in u..x0, minSqDist S t = (x0 - u) ^ 3 / 3 := by
  have hcongr : ∀ t ∈ Set.uIcc u x0, minSqDist S t = (t - x0) ^ 2 := by
    intro t ht
    rw [Set.uIcc_of_le hux] at ht
    refine le_antisymm ?_ ?_
    · have hle := minSqDist_le hx0 t
      rwa [Real.dist_eq, sq_abs] at hle
    · rw [le_minSqDist_iff ⟨x0, hx0⟩]
      intro y hy
      have hyx := hmin y hy
      rw [Real.dist_eq, sq_abs]
      nlinarith [ht.1, ht.2]
  rw [intervalIntegral.integral_congr hcongr, integral_sq_sub]
  ring

private lemma integral_minSqDist_right_edge {S : Finset ℝ} {xm v : ℝ}
    (hxm : xm ∈ S) (hxv : xm ≤ v) (hmax : ∀ y ∈ S, y ≤ xm) :
    ∫ t in xm..v, minSqDist S t = (v - xm) ^ 3 / 3 := by
  have hcongr : ∀ t ∈ Set.uIcc xm v, minSqDist S t = (t - xm) ^ 2 := by
    intro t ht
    rw [Set.uIcc_of_le hxv] at ht
    refine le_antisymm ?_ ?_
    · have hle := minSqDist_le hxm t
      rwa [Real.dist_eq, sq_abs] at hle
    · rw [le_minSqDist_iff ⟨xm, hxm⟩]
      intro y hy
      have hyx := hmax y hy
      rw [Real.dist_eq, sq_abs]
      nlinarith [ht.1, ht.2]
  rw [intervalIntegral.integral_congr hcongr, integral_sq_sub]
  ring

private lemma integral_minSqDist_between_adj {S : Finset ℝ} {p q : ℝ}
    (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≤ q)
    (hadj : ∀ y ∈ S, y ≤ p ∨ q ≤ y) :
    ∫ t in p..q, minSqDist S t = (q - p) ^ 3 / 12 := by
  let mid : ℝ := (p + q) / 2
  have hpm : p ≤ mid := by dsimp [mid]; linarith
  have hmq : mid ≤ q := by dsimp [mid]; linarith
  have h1 : ∀ t ∈ Set.uIcc p mid, minSqDist S t = (t - p) ^ 2 := by
    intro t ht
    rw [Set.uIcc_of_le hpm] at ht
    refine le_antisymm ?_ ?_
    · have hle := minSqDist_le hp t
      rwa [Real.dist_eq, sq_abs] at hle
    · rw [le_minSqDist_iff ⟨p, hp⟩]
      intro y hy
      rw [Real.dist_eq, sq_abs]
      rcases hadj y hy with hyp | hyq
      · nlinarith [ht.1]
      · have htm : t ≤ (p + q) / 2 := ht.2
        nlinarith [ht.1]
  have h2 : ∀ t ∈ Set.uIcc mid q, minSqDist S t = (t - q) ^ 2 := by
    intro t ht
    rw [Set.uIcc_of_le hmq] at ht
    refine le_antisymm ?_ ?_
    · have hle := minSqDist_le hq t
      rwa [Real.dist_eq, sq_abs] at hle
    · rw [le_minSqDist_iff ⟨q, hq⟩]
      intro y hy
      rw [Real.dist_eq, sq_abs]
      rcases hadj y hy with hyp | hyq
      · have htm : (p + q) / 2 ≤ t := ht.1
        nlinarith [ht.2]
      · nlinarith [ht.2]
  rw [← intervalIntegral.integral_add_adjacent_intervals
      ((continuous_minSqDist S).intervalIntegrable p mid)
      ((continuous_minSqDist S).intervalIntegrable mid q),
    intervalIntegral.integral_congr h1, intervalIntegral.integral_congr h2,
    integral_sq_sub, integral_sq_sub]
  dsimp [mid]
  ring

/-- Exact decomposition of `∫ t in u..v, minSqDist S t` for any nonempty finite set `S` of
cardinality `m` contained in `[u, v]`, enumerated in strictly increasing order `x : Fin m ↪o ℝ`. -/
theorem integral_minSqDist_eq_sum_gaps {S : Finset ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hcard : S.card = m) {u v : ℝ} (hsub : (S : Set ℝ) ⊆ Set.Icc u v) :
    let x := S.orderEmbOfFin hcard
    ∫ t in u..v, minSqDist S t =
      (x ⟨0, by omega⟩ - u) ^ 3 / 3 +
      (∑ i : Fin (m - 1), (x ⟨i.1 + 1, by omega⟩ - x ⟨i.1, by omega⟩) ^ 3) / 12 +
      (v - x ⟨m - 1, by omega⟩) ^ 3 / 3 := by
  intro x
  have hx_mem : ∀ j : Fin m, x j ∈ S := fun j ↦ Finset.orderEmbOfFin_mem S hcard j
  have hx_min : ∀ y ∈ S, x ⟨0, by omega⟩ ≤ y := by
    intro y hy
    have hy' : y ∈ Finset.univ.image x := by rw [image_orderEmbOfFin hcard]; exact hy
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy'
    exact x.monotone (Nat.zero_le _)
  have hx_max : ∀ y ∈ S, y ≤ x ⟨m - 1, by omega⟩ := by
    intro y hy
    have hy' : y ∈ Finset.univ.image x := by rw [image_orderEmbOfFin hcard]; exact hy
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy'
    exact x.monotone (Nat.le_pred_of_lt j.isLt)
  have hmid : ∀ k : ℕ, (hk : k ≤ m - 1) →
      ∫ t in (x ⟨0, by omega⟩)..(x ⟨k, by omega⟩), minSqDist S t =
        (∑ i : Fin k, (x ⟨i.1 + 1, by omega⟩ - x ⟨i.1, by omega⟩) ^ 3) / 12 := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      rw [← intervalIntegral.integral_add_adjacent_intervals
        ((continuous_minSqDist S).intervalIntegrable (x ⟨0, by omega⟩) (x ⟨k, by omega⟩))
        ((continuous_minSqDist S).intervalIntegrable (x ⟨k, by omega⟩) (x ⟨k + 1, by omega⟩)),
        ih (by omega), Fin.sum_univ_castSucc]
      have hadj : ∀ y ∈ S, y ≤ x ⟨k, by omega⟩ ∨ x ⟨k + 1, by omega⟩ ≤ y := by
        intro y hy
        have hy' : y ∈ Finset.univ.image x := by rw [image_orderEmbOfFin hcard]; exact hy
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy'
        have hjlt := j.isLt
        by_cases hj : j.1 ≤ k
        · exact Or.inl (x.monotone hj)
        · exact Or.inr (x.monotone (show (⟨k + 1, by omega⟩ : Fin m) ≤ j by
            rw [Fin.le_iff_val_le_val]; dsimp; omega))
      rw [integral_minSqDist_between_adj (hx_mem ⟨k, by omega⟩) (hx_mem ⟨k + 1, by omega⟩)
        (x.monotone (Nat.le_succ k)) hadj]
      simp only [Fin.val_castSucc, Fin.val_last]
      ring
  rw [← intervalIntegral.integral_add_adjacent_intervals
      ((continuous_minSqDist S).intervalIntegrable u (x ⟨0, by omega⟩))
      ((continuous_minSqDist S).intervalIntegrable (x ⟨0, by omega⟩) v),
    ← intervalIntegral.integral_add_adjacent_intervals
      ((continuous_minSqDist S).intervalIntegrable (x ⟨0, by omega⟩) (x ⟨m - 1, by omega⟩))
      ((continuous_minSqDist S).intervalIntegrable (x ⟨m - 1, by omega⟩) v),
    integral_minSqDist_left_edge (hx_mem ⟨0, by omega⟩) (hsub (hx_mem ⟨0, by omega⟩)).1 hx_min,
    hmid (m - 1) le_rfl,
    integral_minSqDist_right_edge (hx_mem ⟨m - 1, by omega⟩)
      (hsub (hx_mem ⟨m - 1, by omega⟩)).2 hx_max]
  ring

private lemma strictMono_eq_of_image_eq {m : ℕ} {f g : Fin m → ℝ}
    (hf : StrictMono f) (hg : StrictMono g)
    (him : Finset.univ.image f = Finset.univ.image g) : f = g := by
  funext j
  induction hj : j.1 using Nat.strongRecOn generalizing j with
  | ind n ih =>
    subst hj
    have hmem_f : f j ∈ Finset.univ.image g := him ▸ Finset.mem_image_of_mem f (Finset.mem_univ j)
    obtain ⟨k, _, hkj⟩ := Finset.mem_image.mp hmem_f
    have hmem_g : g j ∈ Finset.univ.image f :=
      him.symm ▸ Finset.mem_image_of_mem g (Finset.mem_univ j)
    obtain ⟨l, _, hlj⟩ := Finset.mem_image.mp hmem_g
    have hjk : j ≤ k := by
      by_contra hlt
      push Not at hlt
      have heq := ih k.1 hlt k rfl
      rw [← heq] at hkj
      exact hlt.ne (hf.injective hkj)
    have hjl : j ≤ l := by
      by_contra hlt
      push Not at hlt
      have heq := ih l.1 hlt l rfl
      rw [heq] at hlj
      exact hlt.ne (hg.injective hlj)
    exact le_antisymm ((hf.monotone hjl).trans_eq hlj) ((hg.monotone hjk).trans_eq hkj)

private lemma cubic_sum_ge {n : ℕ} (hn : 1 ≤ n) (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i) :
    (∑ i, d i) ^ 3 ≤ (n : ℝ) ^ 2 * ∑ i, d i ^ 3 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hn) with rfl | hn1
    · simp
    · rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      set a := ∑ i : Fin n, d i.castSucc
      set b := d (Fin.last n)
      have ha : 0 ≤ a := Finset.sum_nonneg fun i _ ↦ hd i.castSucc
      have hb : 0 ≤ b := hd (Fin.last n)
      have hih : a ^ 3 ≤ (n : ℝ) ^ 2 * ∑ i : Fin n, d i.castSucc ^ 3 :=
        ih (by omega) (fun i ↦ d i.castSucc) (fun i ↦ hd i.castSucc)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
      have hpoly : (n : ℝ) ^ 2 * (a + b) ^ 3 ≤
          ((n : ℝ) + 1) ^ 2 * a ^ 3 + (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 * b ^ 3 := by
        have hsq : 0 ≤ (a - (n : ℝ) * b) ^ 2 *
            ((2 * (n : ℝ) + 1) * a + (n : ℝ) * ((n : ℝ) + 2) * b) := by positivity
        linarith [show ((n : ℝ) + 1) ^ 2 * a ^ 3 + (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 * b ^ 3 -
            (n : ℝ) ^ 2 * (a + b) ^ 3 =
            (a - (n : ℝ) * b) ^ 2 *
              ((2 * (n : ℝ) + 1) * a + (n : ℝ) * ((n : ℝ) + 2) * b) by ring]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hih (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ 2)]

private lemma cubic_sum_eq_iff {n : ℕ} (hn : 1 ≤ n) (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hpos : 0 < ∑ i, d i) :
    (∑ i, d i) ^ 3 = (n : ℝ) ^ 2 * ∑ i, d i ^ 3 ↔ ∀ i, d i = (∑ j, d j) / n := by
  constructor
  · intro heq
    suffices hconst : ∀ i j : Fin n, d i = d j by
      intro i
      have hsum : ∑ j : Fin n, d j = (n : ℝ) * d i := by
        simp [Finset.sum_congr rfl fun j _ ↦ hconst j i]
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      rw [hsum, mul_div_cancel_left₀ _ hn0]
    induction n with
    | zero => omega
    | succ n ih =>
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hn) with rfl | hn1
      · intro i j; fin_cases i; fin_cases j; rfl
      · rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at heq
        have hpos' : 0 < ∑ i : Fin n, d i.castSucc + d (Fin.last n) := by
          rwa [Fin.sum_univ_castSucc] at hpos
        set a := ∑ i : Fin n, d i.castSucc
        set b := d (Fin.last n)
        have ha : 0 ≤ a := Finset.sum_nonneg fun i _ ↦ hd i.castSucc
        have hb : 0 ≤ b := hd (Fin.last n)
        have hih : a ^ 3 ≤ (n : ℝ) ^ 2 * ∑ i : Fin n, d i.castSucc ^ 3 :=
          cubic_sum_ge (by omega) (fun i ↦ d i.castSucc) (fun i ↦ hd i.castSucc)
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
        have hpoly : (n : ℝ) ^ 2 * (a + b) ^ 3 ≤
            ((n : ℝ) + 1) ^ 2 * a ^ 3 + (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 * b ^ 3 := by
          have hsq : 0 ≤ (a - (n : ℝ) * b) ^ 2 *
              ((2 * (n : ℝ) + 1) * a + (n : ℝ) * ((n : ℝ) + 2) * b) := by positivity
          linarith [show ((n : ℝ) + 1) ^ 2 * a ^ 3 + (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 * b ^ 3 -
              (n : ℝ) ^ 2 * (a + b) ^ 3 =
              (a - (n : ℝ) * b) ^ 2 *
                ((2 * (n : ℝ) + 1) * a + (n : ℝ) * ((n : ℝ) + 2) * b) by ring]
        push_cast at heq
        have h1 : ((n : ℝ) + 1) ^ 2 * a ^ 3 =
            ((n : ℝ) + 1) ^ 2 * ((n : ℝ) ^ 2 * ∑ i : Fin n, d i.castSucc ^ 3) := by
          nlinarith [show (0 : ℝ) < ((n : ℝ) + 1) ^ 2 by positivity]
        have ha_eq : a ^ 3 = (n : ℝ) ^ 2 * ∑ i : Fin n, d i.castSucc ^ 3 :=
          mul_left_cancel₀ (by positivity : ((n : ℝ) + 1) ^ 2 ≠ 0) h1
        have hprod0 : (a - (n : ℝ) * b) ^ 2 *
            ((2 * (n : ℝ) + 1) * a + (n : ℝ) * ((n : ℝ) + 2) * b) = 0 := by
          nlinarith [show ((n : ℝ) + 1) ^ 2 * a ^ 3 + (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 * b ^ 3 -
              (n : ℝ) ^ 2 * (a + b) ^ 3 =
              (a - (n : ℝ) * b) ^ 2 *
                ((2 * (n : ℝ) + 1) * a + (n : ℝ) * ((n : ℝ) + 2) * b) by ring]
        have hlin_pos : 0 < (2 * (n : ℝ) + 1) * a + (n : ℝ) * ((n : ℝ) + 2) * b := by
          by_cases ha0 : a = 0
          · have hb_pos : 0 < b := by linarith
            rw [ha0]; positivity
          · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
            positivity
        have hab : a = (n : ℝ) * b := sub_eq_zero.mp
          (sq_eq_zero_iff.mp ((mul_eq_zero.mp hprod0).resolve_right hlin_pos.ne'))
        have ha_pos : 0 < a := by nlinarith
        have hsub_const : ∀ i j : Fin n, d i.castSucc = d j.castSucc :=
          ih (by omega) (fun i ↦ d i.castSucc) (fun i ↦ hd i.castSucc) ha_pos ha_eq
        have hlast_eq : ∀ i : Fin n, d i.castSucc = b := by
          intro i
          have hsum_a : a = (n : ℝ) * d i.castSucc := by
            simp [a, Finset.sum_congr rfl fun j _ ↦ hsub_const j i]
          exact mul_left_cancel₀ hn_pos.ne' (hsum_a.symm.trans hab)
        intro i j
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · refine Fin.lastCases rfl (fun j' ↦ (hlast_eq j').symm) j
        · refine Fin.lastCases (hlast_eq i') (fun j' ↦ hsub_const i' j') j
  · intro hall
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    calc (∑ i, d i) ^ 3 = (n : ℝ) ^ 2 * ((n : ℝ) * ((∑ j, d j) / n) ^ 3) := by
          field_simp [hn0]
      _ = (n : ℝ) ^ 2 * ∑ i : Fin n, ((∑ j, d j) / n) ^ 3 := by simp
      _ = (n : ℝ) ^ 2 * ∑ i : Fin n, d i ^ 3 := by
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [hall i]

private lemma sum_orderEmb_gaps {S : Finset ℝ} {m : ℕ} (hm : 1 ≤ m) (hcard : S.card = m) :
    let x := S.orderEmbOfFin hcard
    ∑ i : Fin (m - 1), (x ⟨i.1 + 1, by omega⟩ - x ⟨i.1, by omega⟩) =
      x ⟨m - 1, by omega⟩ - x ⟨0, by omega⟩ := by
  intro x
  let f : ℕ → ℝ := fun i ↦ if h : i + 1 < m then x ⟨i + 1, h⟩ - x ⟨i, by omega⟩ else 0
  have hf_eq : ∀ i : Fin (m - 1),
      x ⟨i.1 + 1, by omega⟩ - x ⟨i.1, by omega⟩ = f i.1 := by
    intro i; simp [f, show i.1 + 1 < m by omega]
  simp_rw [hf_eq]
  have htele : ∀ k : ℕ, (hk : k ≤ m - 1) →
      ∑ i : Fin k, f i.1 = x ⟨k, by omega⟩ - x ⟨0, by omega⟩ := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, f, dite_eq_left (show k + 1 < m by omega)]
      rw [ih (by omega)]
      ring
  exact htele (m - 1) le_rfl

private lemma orderEmbOfFin_zero_eq {u v : ℝ} {S : Finset ℝ}
    (hu : u ∈ S) (hsub : (S : Set ℝ) ⊆ Set.Icc u v) {m : ℕ} (hm : 1 ≤ m)
    (hcard : S.card = m) :
    (S.orderEmbOfFin hcard) ⟨0, by omega⟩ = u := by
  refine le_antisymm ?_ (hsub (Finset.orderEmbOfFin_mem S hcard ⟨0, by omega⟩)).1
  have hu' : u ∈ Finset.univ.image (S.orderEmbOfFin hcard) := by
    rw [image_orderEmbOfFin hcard]; exact hu
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hu'
  rw [← hj]; exact (S.orderEmbOfFin hcard).monotone (Nat.zero_le _)

private lemma orderEmbOfFin_last_eq {u v : ℝ} {S : Finset ℝ}
    (hv : v ∈ S) (hsub : (S : Set ℝ) ⊆ Set.Icc u v) {m : ℕ} (hm : 1 ≤ m)
    (hcard : S.card = m) :
    (S.orderEmbOfFin hcard) ⟨m - 1, by omega⟩ = v := by
  refine le_antisymm (hsub (Finset.orderEmbOfFin_mem S hcard ⟨m - 1, by omega⟩)).2 ?_
  have hv' : v ∈ Finset.univ.image (S.orderEmbOfFin hcard) := by
    rw [image_orderEmbOfFin hcard]; exact hv
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hv'
  rw [← hj]; exact (S.orderEmbOfFin hcard).monotone (Nat.le_pred_of_lt j.isLt)

/-- Sharp lower bound for interval distortion with both endpoints fixed (`u ∈ S`, `v ∈ S`,
`2 ≤ S.card`). -/
theorem integral_minSqDist_ge_both {u v : ℝ} {S : Finset ℝ}
    (hu : u ∈ S) (hv : v ∈ S) (hsub : (S : Set ℝ) ⊆ Set.Icc u v) {m : ℕ} (hm : 2 ≤ m)
    (hcard : S.card = m) :
    (v - u) ^ 3 / (12 * ((m : ℝ) - 1) ^ 2) ≤ ∫ t in u..v, minSqDist S t := by
  let x := S.orderEmbOfFin hcard
  have hx0 : x ⟨0, by omega⟩ = u := orderEmbOfFin_zero_eq hu hsub (by omega) hcard
  have hxm : x ⟨m - 1, by omega⟩ = v := orderEmbOfFin_last_eq hv hsub (by omega) hcard
  rw [integral_minSqDist_eq_sum_gaps (by omega) hcard hsub]
  change (v - u) ^ 3 / (12 * ((m : ℝ) - 1) ^ 2) ≤ (x ⟨0, by omega⟩ - u) ^ 3 / 3 +
    (∑ i : Fin (m - 1), (x ⟨i.1 + 1, by omega⟩ - x ⟨i.1, by omega⟩) ^ 3) / 12 +
    (v - x ⟨m - 1, by omega⟩) ^ 3 / 3
  rw [hx0, hxm, sub_self]
  let d : Fin (m - 1) → ℝ := fun i ↦ x ⟨i.1 + 1, by omega⟩ - x ⟨i.1, by omega⟩
  have hd : ∀ i, 0 ≤ d i := fun i ↦ sub_nonneg.mpr (x.monotone (Nat.le_succ i.1))
  have hsum : ∑ i, d i = v - u := by
    have hs := sum_orderEmb_gaps (by omega : 1 ≤ m) hcard
    change ∑ i, d i = x ⟨m - 1, by omega⟩ - x ⟨0, by omega⟩ at hs
    rw [hs, hx0, hxm]
  have hcub := cubic_sum_ge (by omega : 1 ≤ m - 1) d hd
  rw [hsum] at hcub
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  rw [hcast] at hcub
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hm1 : (0 : ℝ) < ((m : ℝ) - 1) ^ 2 := by positivity
  have hdiv : (v - u) ^ 3 / (12 * ((m : ℝ) - 1) ^ 2) ≤ (∑ i, d i ^ 3) / 12 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  dsimp only [d] at hdiv
  linarith

/-- Equality in `integral_minSqDist_ge_both` holds iff `S = gridBothSet u v m`. -/
theorem integral_minSqDist_eq_both_iff {u v : ℝ} (huv : u < v) {S : Finset ℝ}
    (hu : u ∈ S) (hv : v ∈ S) (hsub : (S : Set ℝ) ⊆ Set.Icc u v) {m : ℕ} (hm : 2 ≤ m)
    (hcard : S.card = m) :
    ∫ t in u..v, minSqDist S t = (v - u) ^ 3 / (12 * ((m : ℝ) - 1) ^ 2) ↔
      S = gridBothSet u v m := by
  let x := S.orderEmbOfFin hcard
  have hx0 : x ⟨0, by omega⟩ = u := orderEmbOfFin_zero_eq hu hsub (by omega) hcard
  have hxm : x ⟨m - 1, by omega⟩ = v := orderEmbOfFin_last_eq hv hsub (by omega) hcard
  let d : Fin (m - 1) → ℝ := fun i ↦ x ⟨i.1 + 1, by omega⟩ - x ⟨i.1, by omega⟩
  have hd : ∀ i, 0 ≤ d i := fun i ↦ sub_nonneg.mpr (x.monotone (Nat.le_succ i.1))
  have hsum : ∑ i, d i = v - u := by
    have hs := sum_orderEmb_gaps (by omega : 1 ≤ m) hcard
    change ∑ i, d i = x ⟨m - 1, by omega⟩ - x ⟨0, by omega⟩ at hs
    rw [hs, hx0, hxm]
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  constructor
  · intro heq
    rw [integral_minSqDist_eq_sum_gaps (by omega) hcard hsub] at heq
    change (x ⟨0, by omega⟩ - u) ^ 3 / 3 +
      (∑ i, d i ^ 3) / 12 + (v - x ⟨m - 1, by omega⟩) ^ 3 / 3 = _ at heq
    rw [hx0, hxm, sub_self] at heq
    have hcub_eq : (∑ i, d i) ^ 3 = ((m - 1 : ℕ) : ℝ) ^ 2 * ∑ i, d i ^ 3 := by
      rw [hsum, hcast]
      have h1 : (∑ i, d i ^ 3) / 12 = (v - u) ^ 3 / (12 * ((m : ℝ) - 1) ^ 2) := by linarith
      rw [div_eq_div_iff (by norm_num) (by positivity)] at h1
      linarith
    have hd_const :=
      (cubic_sum_eq_iff (by omega : 1 ≤ m - 1) d hd (hsum ▸ sub_pos.mpr huv)).mp hcub_eq
    rw [hsum, hcast] at hd_const
    have hx_grid : ∀ j : Fin m, x j = gridBoth u v m j := by
      intro ⟨j, hj⟩
      induction j with
      | zero => exact hx0.trans (by simp [gridBoth_def])
      | succ j ih =>
        have hstep := hd_const ⟨j, by omega⟩
        change x ⟨j + 1, hj⟩ - x ⟨j, by omega⟩ = (v - u) / ((m : ℝ) - 1) at hstep
        rw [ih (by omega), gridBoth_def] at hstep
        rw [gridBoth_def]
        push_cast
        linarith [show ((j : ℝ) + 1) / ((m : ℝ) - 1) * (v - u) =
          (j : ℝ) / ((m : ℝ) - 1) * (v - u) + (v - u) / ((m : ℝ) - 1) by ring]
    ext y
    rw [← image_orderEmbOfFin hcard, gridBothSet_def]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨j, (hx_grid j).symm⟩
    · rintro ⟨j, rfl⟩; exact ⟨j, hx_grid j⟩
  · rintro rfl
    have heq_card : (gridBothSet u v m).card = m := card_gridBothSet huv hm
    rw [integral_minSqDist_eq_sum_gaps (by omega) heq_card
      (gridBothSet_subset_Icc huv.le hm)]
    let x' := (gridBothSet u v m).orderEmbOfFin heq_card
    change (x' ⟨0, by omega⟩ - u) ^ 3 / 3 +
      (∑ i : Fin (m - 1), (x' ⟨i.1 + 1, by omega⟩ - x' ⟨i.1, by omega⟩) ^ 3) / 12 +
      (v - x' ⟨m - 1, by omega⟩) ^ 3 / 3 = _
    have hx'_eq : x' = gridBoth u v m :=
      strictMono_eq_of_image_eq x'.strictMono (gridBoth_strictMono huv hm)
        (by rw [image_orderEmbOfFin, gridBothSet_def])
    rw [hx'_eq]
    have h0' : gridBoth u v m ⟨0, by omega⟩ = u := by simp [gridBoth_def]
    have hm' : gridBoth u v m ⟨m - 1, by omega⟩ = v := by
      simp [gridBoth_def, hcast, div_self hm1.ne']
    rw [h0', hm', sub_self]
    have hsum' : ∑ i : Fin (m - 1),
        (gridBoth u v m ⟨i.1 + 1, by omega⟩ - gridBoth u v m ⟨i.1, by omega⟩) ^ 3 =
          ((m - 1 : ℕ) : ℝ) * ((v - u) / ((m : ℝ) - 1)) ^ 3 := by
      have hterm : ∀ i : Fin (m - 1),
          (gridBoth u v m ⟨i.1 + 1, by omega⟩ - gridBoth u v m ⟨i.1, by omega⟩) ^ 3 =
            ((v - u) / ((m : ℝ) - 1)) ^ 3 := by
        intro i
        rw [gridBoth_def, gridBoth_def]
        congr 1; push_cast; ring
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [hsum', hcast]
    field_simp [hm1.ne']
    ring

/-- Sharp lower bound for interval distortion with right endpoint fixed (`v ∈ S`, `1 ≤ S.card`). -/
theorem integral_minSqDist_ge_right {u v : ℝ} {S : Finset ℝ}
    (hv : v ∈ S) (hsub : (S : Set ℝ) ⊆ Set.Icc u v) {m : ℕ} (hm : 1 ≤ m)
    (hcard : S.card = m) :
    (v - u) ^ 3 / (3 * (2 * (m : ℝ) - 1) ^ 2) ≤ ∫ t in u..v, minSqDist S t := by
  let x := S.orderEmbOfFin hcard
  have hx_mem : ∀ j : Fin m, x j ∈ S := fun j ↦ Finset.orderEmbOfFin_mem S hcard j
  have hxm : x ⟨m - 1, by omega⟩ = v := orderEmbOfFin_last_eq hv hsub hm hcard
  rw [integral_minSqDist_eq_sum_gaps hm hcard hsub]
  change (v - u) ^ 3 / (3 * (2 * (m : ℝ) - 1) ^ 2) ≤ (x ⟨0, by omega⟩ - u) ^ 3 / 3 +
    (∑ i : Fin (m - 1), (x ⟨i.1 + 1, by omega⟩ - x ⟨i.1, by omega⟩) ^ 3) / 12 +
    (v - x ⟨m - 1, by omega⟩) ^ 3 / 3
  rw [hxm, sub_self]
  let δ0 := x ⟨0, by omega⟩ - u
  have hδ0 : 0 ≤ δ0 := sub_nonneg.mpr (hsub (hx_mem ⟨0, by omega⟩)).1
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have hδ0_eq : δ0 = v - u := by
      have : x ⟨0, by omega⟩ = v := hxm
      dsimp only [δ0]; linarith
    have hsum0 : ∑ i : Fin (1 - 1), (x ⟨i.1 + 1, by omega⟩ - x ⟨i.1, by omega⟩) ^ 3 = 0 := by
      apply Finset.sum_eq_zero; intro i; have := i.isLt; omega
    change (v - u) ^ 3 / (3 * (2 * ((1 : ℕ) : ℝ) - 1) ^ 2) ≤
      δ0 ^ 3 / 3 + (∑ i : Fin (1 - 1), (x ⟨i.1 + 1, by omega⟩ - x ⟨i.1, by omega⟩) ^ 3) / 12 +
      0 ^ 3 / 3
    rw [hδ0_eq, hsum0]
    norm_num
  · let d : Fin (m - 1) → ℝ := fun i ↦ x ⟨i.1 + 1, by omega⟩ - x ⟨i.1, by omega⟩
    have hd : ∀ i, 0 ≤ d i := fun i ↦ sub_nonneg.mpr (x.monotone (Nat.le_succ i.1))
    let A := ∑ i, d i
    have hA : 0 ≤ A := Finset.sum_nonneg fun i _ ↦ hd i
    have hsum : δ0 + A = v - u := by
      have hs := sum_orderEmb_gaps hm hcard
      change A = x ⟨m - 1, by omega⟩ - x ⟨0, by omega⟩ at hs
      dsimp only [δ0]; linarith
    have hcub : A ^ 3 ≤ ((m - 1 : ℕ) : ℝ) ^ 2 * ∑ i, d i ^ 3 :=
      cubic_sum_ge (by omega : 1 ≤ m - 1) d hd
    let k : ℝ := ((m - 1 : ℕ) : ℝ)
    have hcast : k = (m : ℝ) - 1 := by
      simp only [k, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
      linarith
    have hk_pos : 0 < k := by rw [hcast]; exact hm1_pos
    have hk2 : 0 < k ^ 2 := by positivity
    have h2m1_pos : (0 : ℝ) < 2 * (m : ℝ) - 1 := by linarith
    have hpoly : 4 * k ^ 2 * (δ0 + A) ^ 3 ≤
        (2 * k + 1) ^ 2 * (4 * k ^ 2 * δ0 ^ 3 + A ^ 3) := by
      have hsq : 0 ≤ (A - 2 * k * δ0) ^ 2 * ((4 * k + 1) * A + 4 * k * (k + 1) * δ0) := by
        positivity
      linarith [show (2 * k + 1) ^ 2 * (4 * k ^ 2 * δ0 ^ 3 + A ^ 3) - 4 * k ^ 2 * (δ0 + A) ^ 3 =
        (A - 2 * k * δ0) ^ 2 * ((4 * k + 1) * A + 4 * k * (k + 1) * δ0) by ring]
    have h2m1 : 2 * k + 1 = 2 * (m : ℝ) - 1 := by linarith
    rw [hsum, h2m1] at hpoly
    rw [div_le_iff₀ (by positivity)]
    have hS_ge : A ^ 3 ≤ k ^ 2 * ∑ i, d i ^ 3 := hcub
    change (v - u) ^ 3 ≤
      (δ0 ^ 3 / 3 + (∑ i, d i ^ 3) / 12 + 0 ^ 3 / 3) * (3 * (2 * (m : ℝ) - 1) ^ 2)
    have hstep : 4 * k ^ 2 * (v - u) ^ 3 ≤ 4 * k ^ 2 *
        ((δ0 ^ 3 / 3 + (∑ i, d i ^ 3) / 12 + 0 ^ 3 / 3) * (3 * (2 * (m : ℝ) - 1) ^ 2)) := by
      nlinarith [show (0 : ℝ) < (2 * (m : ℝ) - 1) ^ 2 by positivity]
    nlinarith [hk2]

/-- Equality in `integral_minSqDist_ge_right` holds iff `S = gridRightSet u v m`. -/
theorem integral_minSqDist_eq_right_iff {u v : ℝ} (huv : u < v) {S : Finset ℝ}
    (hv : v ∈ S) (hsub : (S : Set ℝ) ⊆ Set.Icc u v) {m : ℕ} (hm : 1 ≤ m)
    (hcard : S.card = m) :
    ∫ t in u..v, minSqDist S t = (v - u) ^ 3 / (3 * (2 * (m : ℝ) - 1) ^ 2) ↔
      S = gridRightSet u v m := by
  let x := S.orderEmbOfFin hcard
  have hx_mem : ∀ j : Fin m, x j ∈ S := fun j ↦ Finset.orderEmbOfFin_mem S hcard j
  have hxm : x ⟨m - 1, by omega⟩ = v := orderEmbOfFin_last_eq hv hsub hm hcard
  let δ0 := x ⟨0, by omega⟩ - u
  have hδ0 : 0 ≤ δ0 := sub_nonneg.mpr (hsub (hx_mem ⟨0, by omega⟩)).1
  have hm1_pos : (0 : ℝ) < 2 * (m : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  constructor
  · intro heq
    rw [integral_minSqDist_eq_sum_gaps hm hcard hsub] at heq
    change δ0 ^ 3 / 3 +
      (∑ i : Fin (m - 1), (x ⟨i.1 + 1, by omega⟩ - x ⟨i.1, by omega⟩) ^ 3) / 12 +
      (v - x ⟨m - 1, by omega⟩) ^ 3 / 3 = _ at heq
    rw [hxm, sub_self] at heq
    rcases eq_or_lt_of_le hm with rfl | hm2
    · have hx0_v : x ⟨0, by omega⟩ = v := hxm
      ext y
      rw [← image_orderEmbOfFin hcard, gridRightSet_def]
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, rfl⟩
        fin_cases j
        refine ⟨⟨0, by omega⟩, ?_⟩
        rw [hx0_v]; simp [gridRight_def]; norm_num
      · rintro ⟨j, rfl⟩
        fin_cases j
        refine ⟨⟨0, by omega⟩, ?_⟩
        rw [hx0_v]; simp [gridRight_def]; norm_num
    · let d : Fin (m - 1) → ℝ := fun i ↦ x ⟨i.1 + 1, by omega⟩ - x ⟨i.1, by omega⟩
      have hd : ∀ i, 0 ≤ d i := fun i ↦ sub_nonneg.mpr (x.monotone (Nat.le_succ i.1))
      let A := ∑ i, d i
      have hA : 0 ≤ A := Finset.sum_nonneg fun i _ ↦ hd i
      have hsum : δ0 + A = v - u := by
        have hs := sum_orderEmb_gaps hm hcard
        change A = x ⟨m - 1, by omega⟩ - x ⟨0, by omega⟩ at hs
        dsimp only [δ0]; linarith
      have hcub : A ^ 3 ≤ ((m - 1 : ℕ) : ℝ) ^ 2 * ∑ i, d i ^ 3 :=
        cubic_sum_ge (by omega : 1 ≤ m - 1) d hd
      let k : ℝ := ((m - 1 : ℕ) : ℝ)
      have hcast : k = (m : ℝ) - 1 := by
        simp only [k, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      have hm_sub_pos : (0 : ℝ) < (m : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
        linarith
      have hk_pos : 0 < k := by rw [hcast]; exact hm_sub_pos
      have hk2 : 0 < k ^ 2 := by positivity
      have h2m1 : 2 * k + 1 = 2 * (m : ℝ) - 1 := by linarith
      have hpoly : 4 * k ^ 2 * (v - u) ^ 3 ≤
          (2 * (m : ℝ) - 1) ^ 2 * (4 * k ^ 2 * δ0 ^ 3 + A ^ 3) := by
        rw [← hsum, ← h2m1]
        have hsq : 0 ≤ (A - 2 * k * δ0) ^ 2 * ((4 * k + 1) * A + 4 * k * (k + 1) * δ0) := by
          positivity
        linarith [show (2 * k + 1) ^ 2 * (4 * k ^ 2 * δ0 ^ 3 + A ^ 3) - 4 * k ^ 2 * (δ0 + A) ^ 3 =
          (A - 2 * k * δ0) ^ 2 * ((4 * k + 1) * A + 4 * k * (k + 1) * δ0) by ring]
      have hheq' : 4 * k ^ 2 * (v - u) ^ 3 =
          (2 * (m : ℝ) - 1) ^ 2 * (4 * k ^ 2 * δ0 ^ 3 + k ^ 2 * ∑ i, d i ^ 3) := by
        have h1 : (4 * δ0 ^ 3 + ∑ i, d i ^ 3) / 12 =
            (v - u) ^ 3 / (3 * (2 * (m : ℝ) - 1) ^ 2) := by
          change (4 * δ0 ^ 3 +
            ∑ i : Fin (m - 1), (x ⟨i.1 + 1, by omega⟩ - x ⟨i.1, by omega⟩) ^ 3) / 12 = _
          linarith
        rw [div_eq_div_iff (by norm_num) (by positivity)] at h1
        have hfactor : (2 * (m : ℝ) - 1) ^ 2 * (4 * k ^ 2 * δ0 ^ 3 + k ^ 2 * ∑ i, d i ^ 3) =
            k ^ 2 * ((2 * (m : ℝ) - 1) ^ 2 * (4 * δ0 ^ 3 + ∑ i, d i ^ 3)) := by ring
        nlinarith [hk2]
      have hA_eq_sum : A ^ 3 = k ^ 2 * ∑ i, d i ^ 3 := by
        have hS_ge : A ^ 3 ≤ k ^ 2 * ∑ i, d i ^ 3 := hcub
        nlinarith [show (0 : ℝ) < (2 * (m : ℝ) - 1) ^ 2 by positivity]
      rw [← hA_eq_sum] at hheq'
      have hprod0 : (A - 2 * k * δ0) ^ 2 * ((4 * k + 1) * A + 4 * k * (k + 1) * δ0) = 0 := by
        have h1 :
            (2 * k + 1) ^ 2 * (4 * k ^ 2 * δ0 ^ 3 + A ^ 3) - 4 * k ^ 2 * (δ0 + A) ^ 3 = 0 := by
          rw [hsum, h2m1]; linarith
        linarith [show (2 * k + 1) ^ 2 * (4 * k ^ 2 * δ0 ^ 3 + A ^ 3) - 4 * k ^ 2 * (δ0 + A) ^ 3 =
          (A - 2 * k * δ0) ^ 2 * ((4 * k + 1) * A + 4 * k * (k + 1) * δ0) by ring]
      have hlin_pos : 0 < (4 * k + 1) * A + 4 * k * (k + 1) * δ0 := by
        have huv_pos : 0 < δ0 + A := hsum ▸ sub_pos.mpr huv
        by_cases hδ0_0 : δ0 = 0
        · have hA_pos' : 0 < A := by linarith
          rw [hδ0_0]; positivity
        · have hδ0_pos : 0 < δ0 := lt_of_le_of_ne hδ0 (Ne.symm hδ0_0)
          have hpos1 : 0 ≤ (4 * k + 1) * A := by positivity
          have hpos2 : 0 < 4 * k * (k + 1) * δ0 := by positivity
          linarith
      have hA_2k : A = 2 * k * δ0 := sub_eq_zero.mp
        (sq_eq_zero_iff.mp ((mul_eq_zero.mp hprod0).resolve_right hlin_pos.ne'))
      have hδ0_val : δ0 = (v - u) / (2 * (m : ℝ) - 1) := by
        rw [← hsum, hA_2k, ← h2m1]
        field_simp [(by positivity : 2 * k + 1 ≠ 0)]
        ring
      have hA_pos : 0 < A := by
        rw [hA_2k]; have : 0 < δ0 := by rw [hδ0_val]; exact div_pos (sub_pos.mpr huv) hm1_pos
        positivity
      have hd_const := (cubic_sum_eq_iff (by omega : 1 ≤ m - 1) d hd hA_pos).mp hA_eq_sum
      have hd_val : ∀ i : Fin (m - 1), d i = 2 * (v - u) / (2 * (m : ℝ) - 1) := by
        intro i
        rw [hd_const i]
        change A / k = _
        rw [hA_2k, show 2 * k * δ0 / k = 2 * δ0 by field_simp [hk_pos.ne'], hδ0_val]
        ring
      have hx_grid : ∀ j : Fin m, x j = gridRight u v m j := by
        intro ⟨j, hj⟩
        induction j with
        | zero =>
          rw [gridRight_def]
          have : x ⟨0, by omega⟩ = u + δ0 := by dsimp [δ0]; ring
          rw [this, hδ0_val]; simp; ring
        | succ j ih =>
          have hstep := hd_val ⟨j, by omega⟩
          change x ⟨j + 1, hj⟩ - x ⟨j, by omega⟩ = 2 * (v - u) / (2 * (m : ℝ) - 1) at hstep
          rw [ih (by omega), gridRight_def] at hstep
          rw [gridRight_def]
          push_cast
          linarith [show (2 * ((j : ℝ) + 1) + 1) / (2 * (m : ℝ) - 1) * (v - u) =
            (2 * (j : ℝ) + 1) / (2 * (m : ℝ) - 1) * (v - u) +
              2 * (v - u) / (2 * (m : ℝ) - 1) by ring]
      ext y
      rw [← image_orderEmbOfFin hcard, gridRightSet_def]
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, rfl⟩; exact ⟨j, (hx_grid j).symm⟩
      · rintro ⟨j, rfl⟩; exact ⟨j, hx_grid j⟩
  · rintro rfl
    have heq_card : (gridRightSet u v m).card = m := card_gridRightSet huv hm
    rw [integral_minSqDist_eq_sum_gaps hm heq_card (gridRightSet_subset_Icc huv.le hm)]
    let x' := (gridRightSet u v m).orderEmbOfFin heq_card
    change (x' ⟨0, by omega⟩ - u) ^ 3 / 3 +
      (∑ i : Fin (m - 1), (x' ⟨i.1 + 1, by omega⟩ - x' ⟨i.1, by omega⟩) ^ 3) / 12 +
      (v - x' ⟨m - 1, by omega⟩) ^ 3 / 3 = _
    have hx'_eq : x' = gridRight u v m :=
      strictMono_eq_of_image_eq x'.strictMono (gridRight_strictMono huv hm)
        (by rw [image_orderEmbOfFin, gridRightSet_def])
    rw [hx'_eq]
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
    have hm' : gridRight u v m ⟨m - 1, by omega⟩ = v := by
      have hnum : 2 * ((m - 1 : ℕ) : ℝ) + 1 = 2 * (m : ℝ) - 1 := by linarith
      simp [gridRight_def, hnum, div_self hm1_pos.ne']
    rw [hm', sub_self]
    have h0' : gridRight u v m ⟨0, by omega⟩ - u = (v - u) / (2 * (m : ℝ) - 1) := by
      simp [gridRight_def, inv_mul_eq_div]
    have hsum' : ∑ i : Fin (m - 1),
        (gridRight u v m ⟨i.1 + 1, by omega⟩ - gridRight u v m ⟨i.1, by omega⟩) ^ 3 =
          ((m - 1 : ℕ) : ℝ) * (2 * (v - u) / (2 * (m : ℝ) - 1)) ^ 3 := by
      have hterm : ∀ i : Fin (m - 1),
          (gridRight u v m ⟨i.1 + 1, by omega⟩ - gridRight u v m ⟨i.1, by omega⟩) ^ 3 =
            (2 * (v - u) / (2 * (m : ℝ) - 1)) ^ 3 := by
        intro i
        rw [gridRight_def, gridRight_def]
        congr 1; push_cast; ring
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [h0', hsum', hcast]
    field_simp [hm1_pos.ne']
    ring

private lemma minSqDist_image_neg (S : Finset ℝ) (t : ℝ) :
    minSqDist (S.image (fun x ↦ -x)) (-t) = minSqDist S t := by
  by_cases hS : S.Nonempty
  · have hSn : (S.image (fun x ↦ -x)).Nonempty := hS.image _
    apply le_antisymm
    · obtain ⟨a, ha, heq⟩ := exists_eq_minSqDist hS t
      rw [heq]
      have hd : dist (-t) (-a) ^ 2 = dist t a ^ 2 := by simp [Real.dist_eq, sq_abs]
      rw [← hd]
      exact minSqDist_le (Finset.mem_image_of_mem _ ha) (-t)
    · obtain ⟨b, hb, heq⟩ := exists_eq_minSqDist hSn (-t)
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      rw [heq]
      have hd : dist (-t) (-a) ^ 2 = dist t a ^ 2 := by simp [Real.dist_eq, sq_abs]
      rw [hd]
      exact minSqDist_le ha t
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS; simp

private lemma integral_minSqDist_neg (S : Finset ℝ) (u v : ℝ) :
    ∫ t in u..v, minSqDist S t = ∫ s in (-v)..(-u), minSqDist (S.image (fun x ↦ -x)) s := by
  have h1 := intervalIntegral.integral_comp_neg (fun s ↦ minSqDist (S.image (fun x ↦ -x)) s)
    (a := u) (b := v)
  simp only [minSqDist_image_neg] at h1
  exact h1

private lemma image_neg_gridLeftSet (u v : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    (gridLeftSet u v m).image (fun x ↦ -x) = gridRightSet (-v) (-u) m := by
  ext y
  simp only [gridLeftSet_def, gridRightSet_def, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    refine ⟨⟨m - 1 - j.1, by omega⟩, ?_⟩
    have hc1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
    have hc2 : ((m - 1 - j.1 : ℕ) : ℝ) = ((m - 1 : ℕ) : ℝ) - (j : ℝ) :=
      Nat.cast_sub (Nat.le_pred_of_lt j.isLt)
    have hm0 : 2 * (m : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    simp only [gridLeft_def, gridRight_def, hc2, hc1]
    field_simp [hm0]; ring
  · rintro ⟨j, rfl⟩
    refine ⟨gridLeft u v m ⟨m - 1 - j.1, by omega⟩, ⟨⟨m - 1 - j.1, by omega⟩, rfl⟩, ?_⟩
    have hc1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
    have hc2 : ((m - 1 - j.1 : ℕ) : ℝ) = ((m - 1 : ℕ) : ℝ) - (j : ℝ) :=
      Nat.cast_sub (Nat.le_pred_of_lt j.isLt)
    have hm0 : 2 * (m : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    simp only [gridLeft_def, gridRight_def, hc2, hc1]
    field_simp [hm0]; ring

/-- Sharp lower bound for interval distortion with left endpoint fixed (`u ∈ S`, `1 ≤ S.card`). -/
theorem integral_minSqDist_ge_left {u v : ℝ} {S : Finset ℝ}
    (hu : u ∈ S) (hsub : (S : Set ℝ) ⊆ Set.Icc u v) {m : ℕ} (hm : 1 ≤ m)
    (hcard : S.card = m) :
    (v - u) ^ 3 / (3 * (2 * (m : ℝ) - 1) ^ 2) ≤ ∫ t in u..v, minSqDist S t := by
  rw [integral_minSqDist_neg]
  have hcard' : (S.image (fun x ↦ -x)).card = m := by
    rw [Finset.card_image_of_injective _ neg_injective, hcard]
  have hsub' : ((S.image (fun x ↦ -x) : Finset ℝ) : Set ℝ) ⊆ Set.Icc (-v) (-u) := by
    intro y hy
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨h1, h2⟩ := hsub hx
    exact ⟨by linarith, by linarith⟩
  have h := integral_minSqDist_ge_right (u := -v) (v := -u)
    (Finset.mem_image_of_mem _ hu) hsub' hm hcard'
  convert h using 2
  ring

/-- Equality in `integral_minSqDist_ge_left` holds iff `S = gridLeftSet u v m`. -/
theorem integral_minSqDist_eq_left_iff {u v : ℝ} (huv : u < v) {S : Finset ℝ}
    (hu : u ∈ S) (hsub : (S : Set ℝ) ⊆ Set.Icc u v) {m : ℕ} (hm : 1 ≤ m)
    (hcard : S.card = m) :
    ∫ t in u..v, minSqDist S t = (v - u) ^ 3 / (3 * (2 * (m : ℝ) - 1) ^ 2) ↔
      S = gridLeftSet u v m := by
  rw [integral_minSqDist_neg]
  have hcard' : (S.image (fun x ↦ -x)).card = m := by
    rw [Finset.card_image_of_injective _ neg_injective, hcard]
  have hsub' : ((S.image (fun x ↦ -x) : Finset ℝ) : Set ℝ) ⊆ Set.Icc (-v) (-u) := by
    intro y hy
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨h1, h2⟩ := hsub hx
    exact ⟨by linarith, by linarith⟩
  have hiff := integral_minSqDist_eq_right_iff (u := -v) (v := -u) (by linarith)
    (Finset.mem_image_of_mem _ hu) hsub' hm hcard'
  have hnum : (-u - -v) ^ 3 / (3 * (2 * (m : ℝ) - 1) ^ 2) =
      (v - u) ^ 3 / (3 * (2 * (m : ℝ) - 1) ^ 2) := by ring
  rw [hnum] at hiff
  rw [hiff, ← image_neg_gridLeftSet u v hm]
  constructor
  · intro heq
    ext x
    have hmem : -x ∈ S.image (fun z ↦ -z) ↔ -x ∈ (gridLeftSet u v m).image (fun z ↦ -z) := by
      rw [heq]
    simp only [Finset.mem_image, neg_inj, exists_eq_right] at hmem
    exact hmem
  · intro hS; rw [hS]

/-- Lower bound for unconstrained interval distortion (`1 ≤ S.card ≤ m`) when
`(S : Set ℝ) ⊆ [u, v]`. -/
theorem integral_minSqDist_ge_free {u v : ℝ} (huv : u < v) {S : Finset ℝ}
    (hS : S.Nonempty) (hsub : (S : Set ℝ) ⊆ Set.Icc u v) {m : ℕ} (hcard_le : S.card ≤ m) :
    (v - u) ^ 3 / (12 * (m : ℝ) ^ 2) ≤ ∫ t in u..v, minSqDist S t := by
  let r := S.card
  have hr1 : 1 ≤ r := Finset.card_pos.mpr hS
  let x := S.orderEmbOfFin (rfl : S.card = r)
  have hx_mem : ∀ j : Fin r, x j ∈ S := fun j ↦ Finset.orderEmbOfFin_mem S rfl j
  rw [integral_minSqDist_eq_sum_gaps hr1 rfl hsub]
  change (v - u) ^ 3 / (12 * (m : ℝ) ^ 2) ≤ (x ⟨0, by omega⟩ - u) ^ 3 / 3 +
    (∑ i : Fin (r - 1), (x ⟨i.1 + 1, by omega⟩ - x ⟨i.1, by omega⟩) ^ 3) / 12 +
    (v - x ⟨r - 1, by omega⟩) ^ 3 / 3
  let δ0 := x ⟨0, by omega⟩ - u
  let δr := v - x ⟨r - 1, by omega⟩
  have hδ0 : 0 ≤ δ0 := sub_nonneg.mpr (hsub (hx_mem ⟨0, by omega⟩)).1
  have hδr : 0 ≤ δr := sub_nonneg.mpr (hsub (hx_mem ⟨r - 1, by omega⟩)).2
  have hr_le_m : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast hcard_le
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hmono : (v - u) ^ 3 / (12 * (m : ℝ) ^ 2) ≤ (v - u) ^ 3 / (12 * (r : ℝ) ^ 2) := by
    apply div_le_div_of_nonneg_left (by positivity [sub_nonneg.mpr huv.le]) (by positivity)
    nlinarith
  refine hmono.trans ?_
  rcases eq_or_lt_of_le hr1 with hr_eq | hr2
  · have hsum1 : δ0 + δr = v - u := by
      have : x ⟨0, by omega⟩ = x ⟨r - 1, by omega⟩ := by
        congr 1; ext; omega
      dsimp only [δ0, δr]; linarith
    have hpoly : (δ0 + δr) ^ 3 ≤ 4 * (δ0 ^ 3 + δr ^ 3) := by
      have : 0 ≤ 3 * (δ0 - δr) ^ 2 * (δ0 + δr) := by positivity
      linarith [show 4 * (δ0 ^ 3 + δr ^ 3) - (δ0 + δr) ^ 3 =
        3 * (δ0 - δr) ^ 2 * (δ0 + δr) by ring]
    have hsum0 : ∑ i : Fin (r - 1), (x ⟨i.1 + 1, by omega⟩ - x ⟨i.1, by omega⟩) ^ 3 = 0 := by
      apply Finset.sum_eq_zero; intro i; have := i.isLt; omega
    change (v - u) ^ 3 / (12 * ((r : ℕ) : ℝ) ^ 2) ≤
      δ0 ^ 3 / 3 + (∑ i : Fin (r - 1), (x ⟨i.1 + 1, by omega⟩ - x ⟨i.1, by omega⟩) ^ 3) / 12 +
      δr ^ 3 / 3
    rw [hsum0, ← hr_eq]
    simp only [Nat.cast_one, one_pow, mul_one, zero_div, add_zero]
    rw [← hsum1]
    linarith
  · let d : Fin (r - 1) → ℝ := fun i ↦ x ⟨i.1 + 1, by omega⟩ - x ⟨i.1, by omega⟩
    have hd : ∀ i, 0 ≤ d i := fun i ↦ sub_nonneg.mpr (x.monotone (Nat.le_succ i.1))
    let A := ∑ i, d i
    have hA : 0 ≤ A := Finset.sum_nonneg fun i _ ↦ hd i
    have hsum : δ0 + A + δr = v - u := by
      have hs := sum_orderEmb_gaps hr1 rfl
      change A = x ⟨r - 1, by omega⟩ - x ⟨0, by omega⟩ at hs
      dsimp only [δ0, δr]; linarith
    have hcub : A ^ 3 ≤ ((r - 1 : ℕ) : ℝ) ^ 2 * ∑ i, d i ^ 3 :=
      cubic_sum_ge (by omega : 1 ≤ r - 1) d hd
    let k : ℝ := ((r - 1 : ℕ) : ℝ)
    have hcast : k = (r : ℝ) - 1 := by
      simp only [k, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    have hr_sub_pos : (0 : ℝ) < (r : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 2 ≤ r)
      linarith
    have hk_pos : 0 < k := by rw [hcast]; exact hr_sub_pos
    have hk2 : 0 < k ^ 2 := by positivity
    let E := δ0 + δr
    have hE : 0 ≤ E := by positivity
    have hE_cub : E ^ 3 ≤ 4 * (δ0 ^ 3 + δr ^ 3) := by
      have : 0 ≤ 3 * (δ0 - δr) ^ 2 * (δ0 + δr) := by positivity
      linarith [show 4 * (δ0 ^ 3 + δr ^ 3) - (δ0 + δr) ^ 3 =
        3 * (δ0 - δr) ^ 2 * (δ0 + δr) by ring]
    have hpoly2 : k ^ 2 * (E + A) ^ 3 ≤ (k + 1) ^ 2 * (k ^ 2 * E ^ 3 + A ^ 3) := by
      have : 0 ≤ (A - k * E) ^ 2 * ((2 * k + 1) * A + k * (k + 2) * E) := by positivity
      linarith [show (k + 1) ^ 2 * (k ^ 2 * E ^ 3 + A ^ 3) - k ^ 2 * (E + A) ^ 3 =
        (A - k * E) ^ 2 * ((2 * k + 1) * A + k * (k + 2) * E) by ring]
    have hk1 : k + 1 = (r : ℝ) := by linarith
    have hEA : E + A = v - u := by dsimp only [E]; linarith
    rw [hk1, hEA] at hpoly2
    rw [div_le_iff₀ (by positivity)]
    have hS_ge : A ^ 3 ≤ k ^ 2 * ∑ i, d i ^ 3 := hcub
    have hcomb : k ^ 2 * E ^ 3 + A ^ 3 ≤
        k ^ 2 * (4 * (δ0 ^ 3 + δr ^ 3) + ∑ i, d i ^ 3) := by
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ (r : ℝ) ^ 2)
    change (v - u) ^ 3 ≤
      (δ0 ^ 3 / 3 + (∑ i, d i ^ 3) / 12 + δr ^ 3 / 3) * (12 * (r : ℝ) ^ 2)
    have hring : ((δ0 ^ 3 / 3 + (∑ i, d i ^ 3) / 12 + δr ^ 3 / 3) * (12 * (r : ℝ) ^ 2)) =
        (r : ℝ) ^ 2 * (4 * (δ0 ^ 3 + δr ^ 3) + ∑ i, d i ^ 3) := by ring
    have hstep : k ^ 2 * (v - u) ^ 3 ≤
        k ^ 2 * ((δ0 ^ 3 / 3 + (∑ i, d i ^ 3) / 12 + δr ^ 3 / 3) * (12 * (r : ℝ) ^ 2)) := by
      rw [hring]
      linarith
    exact le_of_mul_le_mul_left hstep hk2

end IntervalIntegrals

end Papers.arxiv_2402_08036
