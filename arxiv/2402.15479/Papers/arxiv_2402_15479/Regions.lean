module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: U. R. Olimov, U. A. Rozikov, "Dynamical
   systems of an infinite-dimensional non-linear operator", arXiv:2402.15479,
   https://arxiv.org/abs/2402.15479v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Set.Defs

import Papers.arxiv_2402_15479.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Bifurcation Threshold Curves and Parameter Regions $A_{i,j}$

Formalization of the threshold curves $\hat{L}_1(\theta), \hat{L}_2(\theta)$ and the seven
parameter regions $A_{1,0}, A_{1,2}, A_{2,2}, A_{1,4}, A_{3,2}, A_{2,4}, A_{3,4}$
(`arXiv:2402.15479v1`, Section 3.1 lines 302–309 and Section 3.3 lines 413–415).
-/

public section

namespace Papers.arxiv_2402_15479

open Filter Topology Set Function Complex

/-! ### Threshold Curves $\hat{L}_1, \hat{L}_2$ and Parameter Regions $A_{i,j}$ -/

section Regions

/-- Lower symmetric bifurcation curve $\hat{L}_1(\theta)$ (Section 3.3, line 413). -/
@[expose] noncomputable def LHat1 (θ : ℝ) : ℝ :=
  (2 * θ ^ 2 + 76 * θ - 142 - (2 * θ - 34) * Real.sqrt (θ ^ 2 - 18 * θ + 17)) / 16

/-- Upper symmetric bifurcation curve $\hat{L}_2(\theta)$ (Section 3.3, line 415). -/
@[expose] noncomputable def LHat2 (θ : ℝ) : ℝ :=
  (2 * θ ^ 2 + 76 * θ - 142 + (2 * θ - 34) * Real.sqrt (θ ^ 2 - 18 * θ + 17)) / 16

lemma LHat1_def : LHat1 = fun θ ↦
    (2 * θ ^ 2 + 76 * θ - 142 - (2 * θ - 34) * Real.sqrt (θ ^ 2 - 18 * θ + 17)) / 16 := rfl
lemma LHat2_def : LHat2 = fun θ ↦
    (2 * θ ^ 2 + 76 * θ - 142 + (2 * θ - 34) * Real.sqrt (θ ^ 2 - 18 * θ + 17)) / 16 := rfl
@[simp] lemma LHat1_apply (θ : ℝ) : LHat1 θ =
    (2 * θ ^ 2 + 76 * θ - 142 - (2 * θ - 34) * Real.sqrt (θ ^ 2 - 18 * θ + 17)) / 16 := rfl
@[simp] lemma LHat2_apply (θ : ℝ) : LHat2 θ =
    (2 * θ ^ 2 + 76 * θ - 142 + (2 * θ - 34) * Real.sqrt (θ ^ 2 - 18 * θ + 17)) / 16 := rfl
lemma LHat1_at_seventeen : LHat1 17 = 108 := by simp only [LHat1_apply]; norm_num
lemma LHat2_at_seventeen : LHat2 17 = 108 := by simp only [LHat2_apply]; norm_num
lemma seventeen_lt_nine_add_eight_sqrt_two : (17 : ℝ) < 9 + 8 * Real.sqrt 2 := by
  have : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  linarith
lemma quad_nonneg_of_seventeen_le {θ : ℝ} (hθ : 17 ≤ θ) : 0 ≤ θ ^ 2 - 18 * θ + 17 := by
  have : θ ^ 2 - 18 * θ + 17 = (θ - 1) * (θ - 17) := by ring
  nlinarith
lemma LHat1_lt_LHat2 {θ : ℝ} (hθ : 17 < θ) : LHat1 θ < LHat2 θ := by
  have : 0 < θ ^ 2 - 18 * θ + 17 := by
    have : θ ^ 2 - 18 * θ + 17 = (θ - 1) * (θ - 17) := by ring
    nlinarith
  have := Real.sqrt_pos.mpr this; simp only [LHat1_apply, LHat2_apply]; nlinarith
lemma four_mul_sub_one_lt_LHat1 {θ : ℝ} (hθ : 17 < θ) : 4 * (θ - 1) < LHat1 θ := by
  have hs0 := Real.sqrt_nonneg (θ ^ 2 - 18 * θ + 17)
  have hs2 := Real.sq_sqrt (quad_nonneg_of_seventeen_le hθ.le)
  have h1 : (θ - 17) * Real.sqrt (θ ^ 2 - 18 * θ + 17) < θ ^ 2 + 6 * θ - 39 := by
    nlinarith [sq_nonneg (θ - 15), show 0 < θ - 17 by linarith]
  simp only [LHat1_apply]; linarith
lemma LHat1_pos_of_seventeen_le {θ : ℝ} (hθ : 17 ≤ θ) : 0 < LHat1 θ := by
  rcases eq_or_lt_of_le hθ with rfl | hgt
  · rw [LHat1_at_seventeen]; norm_num
  · linarith [four_mul_sub_one_lt_LHat1 hgt]
lemma LHat2_pos_of_seventeen_le {θ : ℝ} (hθ : 17 ≤ θ) : 0 < LHat2 θ := by
  rcases eq_or_lt_of_le hθ with rfl | hgt
  · rw [LHat2_at_seventeen]; norm_num
  · exact (LHat1_pos_of_seventeen_le hθ).trans (LHat1_lt_LHat2 hgt)
lemma LHat1_at_nine_add_eight_sqrt_two :
    LHat1 (9 + 8 * Real.sqrt 2) = ((9 + 8 * Real.sqrt 2 + 3) ^ 2) / 4 := by
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hrad : (9 + 8 * Real.sqrt 2) ^ 2 - 18 * (9 + 8 * Real.sqrt 2) + 17 = 64 := by
    linear_combination 64 * h2
  have hsqrt : Real.sqrt ((9 + 8 * Real.sqrt 2) ^ 2 - 18 * (9 + 8 * Real.sqrt 2) + 17) = 8 := by
    rw [hrad, show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [LHat1_apply, hsqrt]; ring_nf; rw [h2]; linarith
lemma sq_add_three_div_four_lt_LHat1 {θ : ℝ} (hθ1 : 17 ≤ θ)
    (hθ2 : θ < 9 + 8 * Real.sqrt 2) : (θ + 3) ^ 2 / 4 < LHat1 θ := by
  have hs0 := Real.sqrt_nonneg (θ ^ 2 - 18 * θ + 17)
  have hs2 := Real.sq_sqrt (quad_nonneg_of_seventeen_le hθ1)
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h2pos : 0 < Real.sqrt 2 := by positivity
  have hsub : (θ - 9) ^ 2 < 128 := by nlinarith
  have hlt : (θ - 17) * Real.sqrt (θ ^ 2 - 18 * θ + 17) < -(θ ^ 2 - 26 * θ + 89) := by
    nlinarith [show 0 ≤ (θ - 17) * Real.sqrt (θ ^ 2 - 18 * θ + 17) by positivity,
      show 0 ≤ (θ - 17) ^ 2 by positivity]
  simp only [LHat1_apply]; linarith
lemma LHat1_lt_sq_add_three_div_four {θ : ℝ} (hθ : 9 + 8 * Real.sqrt 2 < θ) :
    LHat1 θ < (θ + 3) ^ 2 / 4 := by
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h2pos : 0 < Real.sqrt 2 := by positivity
  have hθ17 : 17 < θ := seventeen_lt_nine_add_eight_sqrt_two.trans hθ
  have hs0 := Real.sqrt_nonneg (θ ^ 2 - 18 * θ + 17)
  have hs2 := Real.sq_sqrt (quad_nonneg_of_seventeen_le hθ17.le)
  have hsub : 128 < (θ - 9) ^ 2 := by nlinarith
  have hgt : -(θ ^ 2 - 26 * θ + 89) < (θ - 17) * Real.sqrt (θ ^ 2 - 18 * θ + 17) := by
    nlinarith [show 0 ≤ (θ - 17) * Real.sqrt (θ ^ 2 - 18 * θ + 17) by positivity]
  simp only [LHat1_apply]; linarith
lemma sq_add_three_div_four_lt_LHat2 {θ : ℝ} (hθ : 17 ≤ θ) :
    (θ + 3) ^ 2 / 4 < LHat2 θ := by
  have hs0 := Real.sqrt_nonneg (θ ^ 2 - 18 * θ + 17)
  have hs2 := Real.sq_sqrt (quad_nonneg_of_seventeen_le hθ)
  by_cases hneg : θ ^ 2 - 26 * θ + 89 ≤ 0
  · simp only [LHat2_apply]
    nlinarith [show 0 ≤ (θ - 17) * Real.sqrt (θ ^ 2 - 18 * θ + 17) by positivity]
  · push Not at hneg
    have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have h2pos : 0 < Real.sqrt 2 := by positivity
    have hsub : 128 < (θ - 9) ^ 2 := by nlinarith
    have hgt : θ ^ 2 - 26 * θ + 89 < (θ - 17) * Real.sqrt (θ ^ 2 - 18 * θ + 17) := by
      nlinarith [show 0 ≤ (θ - 17) * Real.sqrt (θ ^ 2 - 18 * θ + 17) by positivity]
    simp only [LHat2_apply]; linarith

/-- Region `A_{1,0}` (Section 3.1, lines 302–303). -/
def regionA10 : Set (ℝ × ℝ) :=
  {p | (p.2 ≤ (p.1 + 3) ^ 2 / 4 ∧ 0 < p.1 ∧ p.1 ≤ 5) ∨ (p.2 < 4 * (p.1 - 1) ∧ 5 < p.1)}
/-- Region `A_{1,2}` (Section 3.1, line 304). -/
def regionA12 : Set (ℝ × ℝ) :=
  {p | ((p.1 + 3) ^ 2 / 4 < p.2 ∧ 0 < p.1 ∧ p.1 ≤ 5) ∨
       ((p.1 + 3) ^ 2 / 4 ≤ p.2 ∧ 5 < p.1 ∧ p.1 ≤ 17) ∨
       ((p.1 + 3) ^ 2 / 4 ≤ p.2 ∧ p.2 < LHat1 p.1 ∧ 17 < p.1 ∧ p.1 ≤ 9 + 8 * Real.sqrt 2) ∨
       (LHat2 p.1 < p.2 ∧ 17 < p.1) ∨ (p.2 = 4 * (p.1 - 1) ∧ 5 < p.1)}
/-- Region `A_{2,2}` (Section 3.1, line 305). -/
def regionA22 : Set (ℝ × ℝ) :=
  {p | (p.2 = LHat2 p.1 ∧ 17 < p.1) ∨ (p.2 = LHat1 p.1 ∧ 17 < p.1 ∧ p.1 < 9 + 8 * Real.sqrt 2)}
/-- Region `A_{1,4}` (Section 3.1, line 306). -/
def regionA14 : Set (ℝ × ℝ) :=
  {p | (4 * (p.1 - 1) < p.2 ∧ p.2 < (p.1 + 3) ^ 2 / 4 ∧ 5 < p.1 ∧ p.1 ≤ 9 + 8 * Real.sqrt 2) ∨
       (4 * (p.1 - 1) < p.2 ∧ p.2 < LHat1 p.1 ∧ 9 + 8 * Real.sqrt 2 < p.1)}
/-- Region `A_{3,2}` (Section 3.1, line 307). -/
def regionA32 : Set (ℝ × ℝ) :=
  {p | (LHat1 p.1 < p.2 ∧ p.2 < LHat2 p.1 ∧ 17 < p.1 ∧ p.1 ≤ 9 + 8 * Real.sqrt 2) ∨
       ((p.1 + 3) ^ 2 / 4 ≤ p.2 ∧ p.2 < LHat2 p.1 ∧ 9 + 8 * Real.sqrt 2 < p.1)}
/-- Region `A_{2,4}` (Section 3.1, line 308). -/
def regionA24 : Set (ℝ × ℝ) := {p | p.2 = LHat1 p.1 ∧ 9 + 8 * Real.sqrt 2 < p.1}
/-- Region `A_{3,4}` (Section 3.1, line 309). -/
def regionA34 : Set (ℝ × ℝ) :=
  {p | LHat1 p.1 < p.2 ∧ p.2 < (p.1 + 3) ^ 2 / 4 ∧ 9 + 8 * Real.sqrt 2 < p.1}
lemma mem_regionA10_iff (p : ℝ × ℝ) : p ∈ regionA10 ↔
    (p.2 ≤ (p.1 + 3) ^ 2 / 4 ∧ 0 < p.1 ∧ p.1 ≤ 5) ∨ (p.2 < 4 * (p.1 - 1) ∧ 5 < p.1) := Iff.rfl
lemma mem_regionA12_iff (p : ℝ × ℝ) : p ∈ regionA12 ↔
    ((p.1 + 3) ^ 2 / 4 < p.2 ∧ 0 < p.1 ∧ p.1 ≤ 5) ∨
    ((p.1 + 3) ^ 2 / 4 ≤ p.2 ∧ 5 < p.1 ∧ p.1 ≤ 17) ∨
    ((p.1 + 3) ^ 2 / 4 ≤ p.2 ∧ p.2 < LHat1 p.1 ∧ 17 < p.1 ∧ p.1 ≤ 9 + 8 * Real.sqrt 2) ∨
    (LHat2 p.1 < p.2 ∧ 17 < p.1) ∨ (p.2 = 4 * (p.1 - 1) ∧ 5 < p.1) := Iff.rfl
lemma mem_regionA22_iff (p : ℝ × ℝ) : p ∈ regionA22 ↔
    (p.2 = LHat2 p.1 ∧ 17 < p.1) ∨ (p.2 = LHat1 p.1 ∧ 17 < p.1 ∧ p.1 < 9 + 8 * Real.sqrt 2) :=
  Iff.rfl
lemma mem_regionA14_iff (p : ℝ × ℝ) : p ∈ regionA14 ↔
    (4 * (p.1 - 1) < p.2 ∧ p.2 < (p.1 + 3) ^ 2 / 4 ∧ 5 < p.1 ∧ p.1 ≤ 9 + 8 * Real.sqrt 2) ∨
    (4 * (p.1 - 1) < p.2 ∧ p.2 < LHat1 p.1 ∧ 9 + 8 * Real.sqrt 2 < p.1) := Iff.rfl
lemma mem_regionA32_iff (p : ℝ × ℝ) : p ∈ regionA32 ↔
    (LHat1 p.1 < p.2 ∧ p.2 < LHat2 p.1 ∧ 17 < p.1 ∧ p.1 ≤ 9 + 8 * Real.sqrt 2) ∨
    ((p.1 + 3) ^ 2 / 4 ≤ p.2 ∧ p.2 < LHat2 p.1 ∧ 9 + 8 * Real.sqrt 2 < p.1) := Iff.rfl
lemma mem_regionA24_iff (p : ℝ × ℝ) : p ∈ regionA24 ↔
    p.2 = LHat1 p.1 ∧ 9 + 8 * Real.sqrt 2 < p.1 := Iff.rfl
lemma mem_regionA34_iff (p : ℝ × ℝ) : p ∈ regionA34 ↔
    LHat1 p.1 < p.2 ∧ p.2 < (p.1 + 3) ^ 2 / 4 ∧ 9 + 8 * Real.sqrt 2 < p.1 := Iff.rfl
private lemma lt_LHat1_of_four_mul {θ L : ℝ} (h17 : 17 < θ) (hL : L ≤ 4 * (θ - 1)) :
    L < LHat1 θ ∧ L < LHat2 θ :=
  ⟨by linarith [four_mul_sub_one_lt_LHat1 h17],
   by linarith [four_mul_sub_one_lt_LHat1 h17, LHat1_lt_LHat2 h17]⟩

lemma regionA10_disjoint_other {p : ℝ × ℝ} (hp : p ∈ regionA10) :
    p ∉ regionA12 ∧ p ∉ regionA22 ∧ p ∉ regionA14 ∧
    p ∉ regionA32 ∧ p ∉ regionA24 ∧ p ∉ regionA34 := by
  have h17 := seventeen_lt_nine_add_eight_sqrt_two; rw [mem_regionA10_iff] at hp
  simp only [mem_regionA12_iff, mem_regionA22_iff, mem_regionA14_iff, mem_regionA32_iff,
    mem_regionA24_iff, mem_regionA34_iff]
  rcases hp with ⟨_, _, _⟩ | ⟨hL4, _⟩
  · exact ⟨by rintro (h|h|h|h|h) <;> linarith, by rintro (h|h) <;> linarith,
      by rintro (h|h) <;> linarith, by rintro (h|h) <;> linarith, fun _ ↦ by linarith,
      fun _ ↦ by linarith⟩
  · have hb : 4 * (p.1 - 1) ≤ (p.1 + 3) ^ 2 / 4 := by nlinarith [sq_nonneg (p.1 - 5)]
    refine ⟨?_, ?_, by rintro (h|h) <;> linarith, ?_,
      fun ⟨_, h9⟩ ↦ by linarith [lt_LHat1_of_four_mul (h17.trans h9) hL4.le],
      fun ⟨_, _, h9⟩ ↦ by linarith [lt_LHat1_of_four_mul (h17.trans h9) hL4.le]⟩
    · rintro (h|h|⟨_, _, h17p, _⟩|⟨_, h17p⟩|h) <;> first | linarith |
        linarith [lt_LHat1_of_four_mul h17p hL4.le]
    · rintro (⟨_, h17p⟩|⟨_, h17p, _⟩) <;> linarith [lt_LHat1_of_four_mul h17p hL4.le]
    · rintro (⟨_, _, h17p, _⟩|h) <;> first | linarith | linarith [lt_LHat1_of_four_mul h17p hL4.le]
lemma regionA12_disjoint_later {p : ℝ × ℝ} (hp : p ∈ regionA12) :
    p ∉ regionA22 ∧ p ∉ regionA14 ∧ p ∉ regionA32 ∧ p ∉ regionA24 ∧ p ∉ regionA34 := by
  have h17 := seventeen_lt_nine_add_eight_sqrt_two
  have hb : 4 * (p.1 - 1) ≤ (p.1 + 3) ^ 2 / 4 := by nlinarith [sq_nonneg (p.1 - 5)]
  rw [mem_regionA12_iff] at hp
  simp only [mem_regionA22_iff, mem_regionA14_iff, mem_regionA32_iff, mem_regionA24_iff,
    mem_regionA34_iff]
  rcases hp with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, h17p, _⟩ | ⟨_, h17p⟩ | ⟨hL4, _⟩
  · exact ⟨by rintro (h|h) <;> linarith, by rintro (h|h) <;> linarith,
      by rintro (h|h) <;> linarith, fun _ ↦ by linarith, fun _ ↦ by linarith⟩
  · exact ⟨by rintro (h|h) <;> linarith, by rintro (h|h) <;> linarith,
      by rintro (h|h) <;> linarith, fun _ ↦ by linarith, fun _ ↦ by linarith⟩
  · have := LHat1_lt_LHat2 h17p
    exact ⟨by rintro (h|h) <;> linarith, by rintro (h|h) <;> linarith,
      by rintro (h|h) <;> linarith, fun _ ↦ by linarith, fun _ ↦ by linarith⟩
  · have := sq_add_three_div_four_lt_LHat2 h17p.le; have := LHat1_lt_LHat2 h17p
    exact ⟨by rintro (h|h) <;> linarith, by rintro (h|h) <;> linarith,
      by rintro (h|h) <;> linarith, fun _ ↦ by linarith, fun _ ↦ by linarith⟩
  · have hb_s : 4 * (p.1 - 1) < (p.1 + 3) ^ 2 / 4 := by
      nlinarith [sq_pos_of_ne_zero (by linarith : p.1 - 5 ≠ 0)]
    refine ⟨?_, by rintro (h|h) <;> linarith, ?_,
      fun ⟨_, h9⟩ ↦ by linarith [lt_LHat1_of_four_mul (h17.trans h9) hL4.le],
      fun ⟨_, _, h9⟩ ↦ by linarith [lt_LHat1_of_four_mul (h17.trans h9) hL4.le]⟩
    · rintro (⟨_, h17p⟩|⟨_, h17p, _⟩) <;> linarith [lt_LHat1_of_four_mul h17p hL4.le]
    · rintro (⟨_, _, h17p, _⟩|h) <;> first | linarith | linarith [lt_LHat1_of_four_mul h17p hL4.le]
lemma regionA22_disjoint_later {p : ℝ × ℝ} (hp : p ∈ regionA22) :
    p ∉ regionA14 ∧ p ∉ regionA32 ∧ p ∉ regionA24 ∧ p ∉ regionA34 := by
  rw [mem_regionA22_iff] at hp
  simp only [mem_regionA14_iff, mem_regionA32_iff, mem_regionA24_iff, mem_regionA34_iff]
  rcases hp with ⟨_, h17p⟩ | ⟨_, h17p, h9⟩
  · have := sq_add_three_div_four_lt_LHat2 h17p.le; have := LHat1_lt_LHat2 h17p
    exact ⟨by rintro (h|h) <;> linarith, by rintro (h|h) <;> linarith,
      fun _ ↦ by linarith, fun _ ↦ by linarith⟩
  · have := sq_add_three_div_four_lt_LHat1 h17p.le h9
    exact ⟨by rintro (h|h) <;> linarith, by rintro (h|h) <;> linarith,
      fun _ ↦ by linarith, fun _ ↦ by linarith⟩
lemma regionA14_disjoint_later {p : ℝ × ℝ} (hp : p ∈ regionA14) :
    p ∉ regionA32 ∧ p ∉ regionA24 ∧ p ∉ regionA34 := by
  rw [mem_regionA14_iff] at hp; simp only [mem_regionA32_iff, mem_regionA24_iff, mem_regionA34_iff]
  rcases hp with ⟨_, h2, _, h9⟩ | ⟨_, _, h9⟩
  · refine ⟨?_, fun _ ↦ by linarith, fun _ ↦ by linarith⟩
    rintro (⟨h1, _, h17p, _⟩ | h)
    · rcases eq_or_lt_of_le h9 with heq | hlt
      · rw [heq, LHat1_at_nine_add_eight_sqrt_two] at h1; rw [heq] at h2; linarith
      · linarith [sq_add_three_div_four_lt_LHat1 h17p.le hlt]
    · linarith
  · refine ⟨?_, fun _ ↦ by linarith, fun _ ↦ by linarith⟩
    rintro (h | ⟨_, _, _⟩) <;> first | linarith | linarith [LHat1_lt_sq_add_three_div_four h9]
lemma regionA32_disjoint_later {p : ℝ × ℝ} (hp : p ∈ regionA32) :
    p ∉ regionA24 ∧ p ∉ regionA34 := by
  rw [mem_regionA32_iff] at hp; simp only [mem_regionA24_iff, mem_regionA34_iff]
  rcases hp with ⟨_, _, _, _⟩ | ⟨_, _, h9⟩
  · exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
  · have := LHat1_lt_sq_add_three_div_four h9; exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
lemma regionA24_disjoint_regionA34 {p : ℝ × ℝ} (hp : p ∈ regionA24) : p ∉ regionA34 := by
  rw [mem_regionA24_iff] at hp; rw [mem_regionA34_iff]; rintro _; linarith

/-- Every `(θ, L)` with `0 < θ`, `0 < L`, and `(θ, L) ≠ (9 + 8√2, (9 + 8√2 + 3)² / 4)` lies in a
unique one of the seven regions `A_{1,0}` through `A_{3,4}`. -/
theorem mem_union_regions_of_pos {θ L : ℝ} (hθ : 0 < θ) (_hL : 0 < L)
    (hne : (θ, L) ≠ (9 + 8 * Real.sqrt 2, (9 + 8 * Real.sqrt 2 + 3) ^ 2 / 4)) :
    (θ, L) ∈ regionA10 ∪ regionA12 ∪ regionA22 ∪ regionA14 ∪ regionA32 ∪ regionA24 ∪ regionA34 := by
  have h17 := seventeen_lt_nine_add_eight_sqrt_two; simp only [mem_union]
  have htail (h17θ : 17 < θ) (h32 : L < LHat2 θ → (θ, L) ∈ regionA32) :
      (θ, L) ∈ regionA12 ∨ (θ, L) ∈ regionA22 ∨ (θ, L) ∈ regionA32 := by
    rcases lt_trichotomy L (LHat2 θ) with h | rfl | h <;> [exact .inr (.inr (h32 h));
      exact .inr (.inl (.inl ⟨rfl, h17θ⟩)); exact .inl (.inr (.inr (.inr (.inl ⟨h, h17θ⟩))))]
  rcases le_or_gt θ 5 with hθ5 | hθ5
  · rcases le_or_gt L ((θ + 3) ^ 2 / 4) with hLsq | hLsq <;>
      [exact .inl (.inl (.inl (.inl (.inl (.inl (.inl ⟨hLsq, hθ, hθ5⟩))))));
       exact .inl (.inl (.inl (.inl (.inl (.inr (.inl ⟨hLsq, hθ, hθ5⟩))))))]
  · rcases lt_trichotomy L (4 * (θ - 1)) with hL4 | rfl | hL4gt
    · exact .inl (.inl (.inl (.inl (.inl (.inl (.inr ⟨hL4, hθ5⟩))))))
    · exact .inl (.inl (.inl (.inl (.inl (.inr (.inr (.inr (.inr (.inr ⟨rfl, hθ5⟩)))))))))
    · rcases le_or_gt θ 17 with hθ17 | hθ17
      · rcases lt_or_ge L ((θ + 3) ^ 2 / 4) with hLsq | hLsq <;>
          [exact .inl (.inl (.inl (.inr (.inl ⟨hL4gt, hLsq, hθ5, by linarith⟩))));
           exact .inl (.inl (.inl (.inl (.inl (.inr (.inr (.inl ⟨hLsq, hθ5, hθ17⟩)))))))]
      · rcases lt_trichotomy θ (9 + 8 * Real.sqrt 2) with hθ9 | rfl | hθ9gt
        · rcases lt_or_ge L ((θ + 3) ^ 2 / 4) with hLsq | hLsq
          · exact .inl (.inl (.inl (.inr (.inl ⟨hL4gt, hLsq, hθ5, hθ9.le⟩))))
          · rcases lt_trichotomy L (LHat1 θ) with hL1 | rfl | hL1gt
            · exact .inl (.inl (.inl (.inl (.inl (.inr (.inr (.inr (.inl
                ⟨hLsq, hL1, hθ17, hθ9.le⟩))))))))
            · exact .inl (.inl (.inl (.inl (.inr (.inr ⟨rfl, hθ17, hθ9⟩)))))
            · rcases htail hθ17 (fun h2 ↦ .inl ⟨hL1gt, h2, hθ17, hθ9.le⟩) with h | h | h <;> tauto
        · rcases lt_trichotomy L ((9 + 8 * Real.sqrt 2 + 3) ^ 2 / 4) with hLsq | hLeq | hLsqgt
          · exact .inl (.inl (.inl (.inr (.inl ⟨hL4gt, hLsq, hθ5, le_rfl⟩))))
          · exact False.elim (hne (Prod.ext rfl hLeq))
          · have hL1eq := LHat1_at_nine_add_eight_sqrt_two
            rcases htail hθ17 (fun h2 ↦ .inl ⟨hL1eq.symm ▸ hLsqgt, h2, hθ17, le_rfl⟩)
              with h | h | h <;> tauto
        · rcases lt_trichotomy L (LHat1 θ) with hL1 | rfl | hL1gt
          · exact .inl (.inl (.inl (.inr (.inr ⟨hL4gt, hL1, hθ9gt⟩))))
          · exact .inl (.inr ⟨rfl, hθ9gt⟩)
          · rcases lt_or_ge L ((θ + 3) ^ 2 / 4) with hLsq | hLsq
            · exact .inr ⟨hL1gt, hLsq, hθ9gt⟩
            · rcases htail hθ17 (fun h2 ↦ .inr ⟨hLsq, h2, hθ9gt⟩) with h | h | h <;> tauto

end Regions

lemma LHat1_seventeen : LHat1 17 = 108 := LHat1_at_seventeen
lemma LHat2_seventeen : LHat2 17 = 108 := LHat2_at_seventeen
lemma LHat1_pos {θ : ℝ} (hθ : 17 < θ) : 0 < LHat1 θ := LHat1_pos_of_seventeen_le hθ.le

end Papers.arxiv_2402_15479
