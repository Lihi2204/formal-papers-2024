module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vartan Choulakian, "Geometric
   Interpretation of the Robustness of Taxicab Singular Value Decomposition of High-Dimensional
   Sparse Data", arXiv:2410.15231, https://arxiv.org/abs/2410.15231. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15231.LpProjections

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gardner's Taxicab Triangle Example and Projection Comparisons

This module formalizes Section 5 (Example 3 and its modification) of Vartan Choulakian's
"Geometric Interpretation of the Robustness of Taxicab Singular Value Decomposition of
High-Dimensional Sparse Data" (`arXiv:2410.15231`), building on `LpProjections`.

## Main declarations

* `gardnerA`, `gardnerC`, `gardnerModC`: vectors `a = (6, 8)ᵀ`, `c = (4, 2)ᵀ`, and
  `c_mod = (4, -2)ᵀ`.
* General `p = 2` vs `p = 1` characterization of Eq (14) (`‖a‖_p = ‖c‖_p + ‖a - c‖_p` with
  norms `14, 6, 8`): `l2_triangle_eq_iff`, `example3_eq14_euclidean_iff`,
  `example3_eq14_euclidean_not_linearIndependent`, `example3_eq14_taxicab_iff`,
  `example3_eq14_taxicab_rect_iff`, `example3_eq14_taxicab_family`,
  `example3_eq14_taxicab_infinite`.
* Section 5.1 exact norms and projections for `(6, 8)ᵀ` onto `(4, 2)ᵀ`: `gardner_norms`,
  `gardner_eucl_proj`, `gardner_l1proj`, `gardner_l1min_iff`, `gardner_l1min`.
* Section 5.2 exact norms and projections for `(6, 8)ᵀ` onto `(4, -2)ᵀ`: `gardnerMod_norms`,
  `gardnerMod_eucl_proj`, `gardnerMod_l1proj`, `gardnerMod_l1min_iff`, `gardnerMod_l1min`.

## Source correspondence

* Section 5 (`GeoRobTSVDneg.tex`): Example 3 (Eq (14)), Section 5.1 (Solution by Taxicab
  Pythagorean Theorem), and Section 5.2 (Modification).
-/

@[expose] public section

namespace Papers.arxiv_2410_15231

open Matrix

noncomputable section

section Helpers

private lemma linearIndependent_fin2_of_det_ne_zero {a b : Fin 2 → ℝ}
    (hdet : a 0 * b 1 - a 1 * b 0 ≠ 0) : LinearIndependent ℝ ![a, b] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 h1
  have hc0 : c 0 * (a 0 * b 1 - a 1 * b 0) = 0 := by linear_combination b 1 * h0 - b 0 * h1
  have hc1 : c 1 * (a 0 * b 1 - a 1 * b 0) = 0 := by linear_combination -a 1 * h0 + a 0 * h1
  intro i; fin_cases i
  · exact (mul_eq_zero.mp hc0).resolve_right hdet
  · exact (mul_eq_zero.mp hc1).resolve_right hdet

private lemma two_abs_min_iff {c₁ c₂ r₁ r₂ : ℝ} (hc₂ : 0 ≤ c₂) (hlt : c₂ < c₁) (t : ℝ) :
    (∀ β : ℝ, c₁ * |r₁ - t| + c₂ * |r₂ - t| ≤ c₁ * |r₁ - β| + c₂ * |r₂ - β|) ↔ t = r₁ := by
  have htri : ∀ z : ℝ, |r₂ - r₁| ≤ |r₂ - z| + |r₁ - z| := fun z ↦ by
    have := abs_add_le (r₂ - z) (z - r₁)
    rw [show r₂ - z + (z - r₁) = r₂ - r₁ by ring, abs_sub_comm z r₁] at this; exact this
  refine ⟨fun h ↦ ?_, fun ht β ↦ ?_⟩
  · have hle := h r₁
    have h2 : 0 ≤ c₂ * (|r₁ - t| + |r₂ - t| - |r₂ - r₁|) := mul_nonneg hc₂ (by linarith [htri t])
    rw [sub_self, abs_zero, mul_zero, zero_add] at hle
    have hzero : |r₁ - t| = 0 := by
      by_contra hne
      have hpos := mul_pos (sub_pos.mpr hlt) (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne))
      linarith
    linarith [abs_eq_zero.mp hzero]
  · rw [ht, sub_self, abs_zero, mul_zero, zero_add]
    have h1 : 0 ≤ (c₁ - c₂) * |r₁ - β| := mul_nonneg (sub_pos.mpr hlt).le (abs_nonneg _)
    have h2 : 0 ≤ c₂ * (|r₁ - β| + |r₂ - β| - |r₂ - r₁|) := mul_nonneg hc₂ (by linarith [htri β])
    linarith

end Helpers

section Section5Gardner

/-- First vector `a = (6, 8)ᵀ` in Gardner's triangle example. -/
def gardnerA : Fin 2 → ℝ := ![6, 8]

/-- Second vector `c = (4, 2)ᵀ` in Gardner's triangle example. -/
def gardnerC : Fin 2 → ℝ := ![4, 2]

/-- Modified vector `c = (4, -2)ᵀ` in the modified Gardner triangle example. -/
def gardnerModC : Fin 2 → ℝ := ![4, -2]

lemma gardnerA_def : gardnerA = ![6, 8] := rfl
lemma gardnerC_def : gardnerC = ![4, 2] := rfl
lemma gardnerModC_def : gardnerModC = ![4, -2] := rfl

/-- Euclidean triangle equality `‖a‖_2 = ‖c‖_2 + ‖a - c‖_2` holds iff `c` and `a - c` are
positively collinear in the form `‖a - c‖_2 • c = ‖c‖_2 • (a - c)`. -/
theorem l2_triangle_eq_iff {ι : Type*} [Fintype ι] (a c : ι → ℝ) :
    l2VecNorm a = l2VecNorm c + l2VecNorm (a - c) ↔
      l2VecNorm (a - c) • c = l2VecNorm c • (a - c) := by
  let u := c; let v := a - c
  constructor
  · intro h
    have hsq : l2VecNorm (u + v) ^ 2 = (l2VecNorm u + l2VecNorm v) ^ 2 := by
      rw [show u + v = a by dsimp [u, v]; abel, h]
    have hexp : l2VecNorm (u + v) ^ 2 = l2VecNorm u ^ 2 + 2 * (u ⬝ᵥ v) + l2VecNorm v ^ 2 := by
      rw [l2VecNorm_sq_eq_dotProduct, l2VecNorm_sq_eq_dotProduct, l2VecNorm_sq_eq_dotProduct,
        add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm v u]; ring
    have hdot : u ⬝ᵥ v = l2VecNorm u * l2VecNorm v := by linarith
    have hdiff_sq : l2VecNorm (l2VecNorm v • u - l2VecNorm u • v) ^ 2 = 0 := by
      rw [l2VecNorm_sq_eq_dotProduct, sub_dotProduct, dotProduct_sub, dotProduct_sub]
      simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [← l2VecNorm_sq_eq_dotProduct, ← l2VecNorm_sq_eq_dotProduct, dotProduct_comm v u, hdot]
      ring
    exact sub_eq_zero.mp ((l2VecNorm_eq_zero_iff _).mp (sq_eq_zero_iff.mp hdiff_sq))
  · intro h; by_cases hc : c = 0
    · simp [hc]
    · have hcpos : 0 < l2VecNorm c := l2VecNorm_pos_of_ne_zero hc
      have hac : a - c = (l2VecNorm (a - c) / l2VecNorm c) • c := by
        ext i; have hi := congrFun h i
        simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢; field_simp [hcpos.ne']; linarith
      have ha : a = (1 + l2VecNorm (a - c) / l2VecNorm c) • c := by
        rw [add_smul, one_smul, ← hac]; abel
      have hpos : 0 ≤ 1 + l2VecNorm (a - c) / l2VecNorm c :=
        add_nonneg zero_le_one (div_nonneg (l2VecNorm_nonneg _) hcpos.le)
      conv_lhs => rw [ha, l2VecNorm_smul, abs_of_nonneg hpos]
      field_simp [hcpos.ne']

/-- Eq (14) for `p = 2`: `‖a‖_2 = 14`, `‖c‖_2 = 6`, `‖a - c‖_2 = 8` iff `‖a‖_2 = 14` and
`c = (6 / 14 : ℝ) • a`. -/
theorem example3_eq14_euclidean_iff {ι : Type*} [Fintype ι] (a c : ι → ℝ) :
    (l2VecNorm a = 14 ∧ l2VecNorm c = 6 ∧ l2VecNorm (a - c) = 8) ↔
      (l2VecNorm a = 14 ∧ c = (6 / 14 : ℝ) • a) := by
  constructor
  · rintro ⟨ha, hc, hac⟩; refine ⟨ha, ?_⟩
    have hcol := (l2_triangle_eq_iff a c).mp (by linarith); rw [hc, hac] at hcol
    ext i; have hi := congrFun hcol i; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hi ⊢
    linarith
  · rintro ⟨ha, rfl⟩
    refine ⟨ha, by rw [l2VecNorm_smul, ha]; norm_num, ?_⟩
    rw [show a - (6 / 14 : ℝ) • a = (8 / 14 : ℝ) • a by ext i; simp; ring, l2VecNorm_smul, ha]
    norm_num

/-- Under Eq (14) for `p = 2` with norms `14, 6, 8`, `a` and `c` are linearly dependent. -/
theorem example3_eq14_euclidean_not_linearIndependent {ι : Type*} [Fintype ι] {a c : ι → ℝ}
    (ha : l2VecNorm a = 14) (hc : l2VecNorm c = 6) (hac : l2VecNorm (a - c) = 8) :
    ¬ LinearIndependent ℝ ![a, c] := by
  intro hli; have hc_eq := ((example3_eq14_euclidean_iff a c).mp ⟨ha, hc, hac⟩).2
  have hzero : ((6 / 14 : ℝ) • ![a, c] 0 + (-1 : ℝ) • ![a, c] 1) = 0 := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_smul, one_smul, ← hc_eq]; abel
  have h1 := (Fintype.linearIndependent_iff.mp hli) ![(6 / 14 : ℝ), -1] (by simpa using hzero) 1
  norm_num at h1

/-- Eq (14) for `p = 1` on `ℝ^2` written via coordinate ratios `c = ![α * x, β * y]`. -/
theorem example3_eq14_taxicab_iff (x y α β : ℝ) :
    (l1VecNorm ![x, y] = 14 ∧ l1VecNorm ![α * x, β * y] = 6 ∧
        l1VecNorm (![x, y] - ![α * x, β * y]) = 8) ↔
      (|x| + |y| = 14 ∧ |α| * |x| + |β| * |y| = 6 ∧ |1 - α| * |x| + |1 - β| * |y| = 8) := by
  simp only [l1VecNorm_eq_sum, Fin.sum_univ_two, Pi.sub_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, abs_mul]
  rw [show x - α * x = (1 - α) * x by ring, show y - β * y = (1 - β) * y by ring,
    abs_mul, abs_mul]

/-- Rectangle characterization of Eq (14) for `p = 1` when `a = ![x, y]` lies in the first
quadrant (`0 ≤ x`, `0 ≤ y`, `x + y = 14`). -/
theorem example3_eq14_taxicab_rect_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hsum : x + y = 14)
    (c : Fin 2 → ℝ) :
    (l1VecNorm ![x, y] = 14 ∧ l1VecNorm c = 6 ∧ l1VecNorm (![x, y] - c) = 8) ↔
      (c 0 ∈ Set.Icc 0 x ∧ c 1 ∈ Set.Icc 0 y ∧ c 0 + c 1 = 6) := by
  have ha : l1VecNorm ![x, y] = 14 := by
    simp [l1VecNorm_eq_sum, Fin.sum_univ_two, abs_of_nonneg hx, abs_of_nonneg hy, hsum]
  constructor
  · rintro ⟨_, hc, hac⟩
    have hu := (prop1_taxicab_pythagorean_iff ![x, y] c).mp (by linarith)
    have h0 : c 0 ∈ Set.Icc 0 x := by simpa [Set.uIcc_of_le hx] using hu 0
    have h1 : c 1 ∈ Set.Icc 0 y := by simpa [Set.uIcc_of_le hy] using hu 1
    have hcsum : c 0 + c 1 = 6 := by
      have hc' : |c 0| + |c 1| = 6 := by simpa [l1VecNorm_eq_sum, Fin.sum_univ_two] using hc
      rwa [abs_of_nonneg h0.1, abs_of_nonneg h1.1] at hc'
    exact ⟨h0, h1, hcsum⟩
  · rintro ⟨h0, h1, hcsum⟩; refine ⟨ha,
      by rw [l1VecNorm_eq_sum, Fin.sum_univ_two, abs_of_nonneg h0.1, abs_of_nonneg h1.1, hcsum],
      ?_⟩
    rw [l1VecNorm_eq_sum, Fin.sum_univ_two]; simp only [Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [abs_of_nonneg (sub_nonneg.mpr h0.2), abs_of_nonneg (sub_nonneg.mpr h1.2)]; linarith

/-- One-parameter family of Taxicab solutions `c_t = ![4 + t, 2 - t]` to Eq (14) for
`gardnerA = ![6, 8]`, valid on `t ∈ [-4, 2]` and linearly independent of `gardnerA` when
`t ≠ -10 / 7`. -/
theorem example3_eq14_taxicab_family {t : ℝ} (ht : t ∈ Set.Icc (-4 : ℝ) 2) :
    let c : Fin 2 → ℝ := ![4 + t, 2 - t]
    l1VecNorm gardnerA = 14 ∧ l1VecNorm c = 6 ∧ l1VecNorm (gardnerA - c) = 8 ∧
      (t ≠ -(10 / 7 : ℝ) → LinearIndependent ℝ ![gardnerA, c]) := by
  intro c
  have hrect : c 0 ∈ Set.Icc 0 (6 : ℝ) ∧ c 1 ∈ Set.Icc 0 (8 : ℝ) ∧ c 0 + c 1 = 6 := by
    rcases ht with ⟨htl, htr⟩
    exact ⟨⟨by simp [c]; linarith, by simp [c]; linarith⟩,
      ⟨by simp [c]; linarith, by simp [c]; linarith⟩, by simp [c]; ring⟩
  have hm := (example3_eq14_taxicab_rect_iff (by norm_num) (by norm_num) (by norm_num) c).mpr hrect
  refine ⟨hm.1, hm.2.1, hm.2.2, fun hne ↦ linearIndependent_fin2_of_det_ne_zero ?_⟩
  simp only [gardnerA, c, Matrix.cons_val_zero, Matrix.cons_val_one]
  intro hdet; exact hne (by linarith)

/-- Eq (14) for `p = 1` admits infinitely many solutions `c` linearly independent of `gardnerA`. -/
theorem example3_eq14_taxicab_infinite :
    Set.Infinite { c : Fin 2 → ℝ |
      l1VecNorm gardnerA = 14 ∧ l1VecNorm c = 6 ∧ l1VecNorm (gardnerA - c) = 8 ∧
        LinearIndependent ℝ ![gardnerA, c] } := by
  let f : ℝ → (Fin 2 → ℝ) := fun t ↦ ![4 + t, 2 - t]
  have hf_inj : Set.InjOn f (Set.Ioo (0 : ℝ) 2) := fun t₁ _ t₂ _ heq ↦ by
    have h0 := congrFun heq 0; simp only [f, Matrix.cons_val_zero] at h0; linarith
  refine ((Set.Ioo_infinite (by norm_num : (0 : ℝ) < 2)).image hf_inj).mono ?_
  rintro _ ⟨t, ht, rfl⟩
  have hfam := example3_eq14_taxicab_family ⟨by linarith [ht.1], ht.2.le⟩
  exact ⟨hfam.1, hfam.2.1, hfam.2.2.1, hfam.2.2.2 (by linarith [ht.1])⟩

/-- Section 5.1 Taxicab norms for Gardner's triangle: `14 = 6 + 8`. -/
theorem gardner_norms :
    l1VecNorm gardnerA = 14 ∧ l1VecNorm gardnerC = 6 ∧ l1VecNorm (gardnerA - gardnerC) = 8 ∧
      l1VecNorm gardnerA = l1VecNorm gardnerC + l1VecNorm (gardnerA - gardnerC) := by
  have ha : l1VecNorm gardnerA = 14 := by
    simp [l1VecNorm_eq_sum, Fin.sum_univ_two, gardnerA]; norm_num
  have hc : l1VecNorm gardnerC = 6 := by
    simp [l1VecNorm_eq_sum, Fin.sum_univ_two, gardnerC]; norm_num
  have hac : l1VecNorm (gardnerA - gardnerC) = 8 := by
    simp [l1VecNorm_eq_sum, Fin.sum_univ_two, gardnerA, gardnerC]; norm_num
  exact ⟨ha, hc, hac, by linarith⟩

/-- Section 5.1 Euclidean projection for Gardner's triangle: `θ_eucl = 2`, `100 = 80 + 20`. -/
theorem gardner_eucl_proj :
    l2ProjCoeff gardnerC gardnerA = 2 ∧ l2Proj gardnerC gardnerA = (2 : ℝ) • gardnerC ∧
      l2VecNorm gardnerA ^ 2 = 100 ∧ l2VecNorm (l2Proj gardnerC gardnerA) ^ 2 = 80 ∧
      l2VecNorm (gardnerA - l2Proj gardnerC gardnerA) ^ 2 = 20 ∧
      l2VecNorm gardnerA ^ 2 = l2VecNorm (l2Proj gardnerC gardnerA) ^ 2 +
        l2VecNorm (gardnerA - l2Proj gardnerC gardnerA) ^ 2 := by
  have hcoeff : l2ProjCoeff gardnerC gardnerA = 2 := by
    rw [l2ProjCoeff_def]
    simp [dotProduct, l2VecNorm_sq_eq_sum, Fin.sum_univ_two, gardnerA, gardnerC]
    norm_num
  have hproj : l2Proj gardnerC gardnerA = (2 : ℝ) • gardnerC := by
    rw [l2Proj_eq_smul]; change l2ProjCoeff gardnerC gardnerA • gardnerC = _; rw [hcoeff]
  exact ⟨hcoeff, hproj,
    by simp [l2VecNorm_sq_eq_sum, Fin.sum_univ_two, gardnerA]; norm_num,
    by rw [hproj]; simp [l2VecNorm_sq_eq_sum, Fin.sum_univ_two, gardnerC]; norm_num,
    by rw [hproj]; simp [l2VecNorm_sq_eq_sum, Fin.sum_univ_two, gardnerA, gardnerC]; norm_num,
    by rw [hproj]; simp [l2VecNorm_sq_eq_sum, Fin.sum_univ_two, gardnerA, gardnerC]; norm_num⟩

/-- Section 5.1 `l_1` projection operator for Gardner's triangle: `7 / 3`, `14 < 14 + 20 / 3`. -/
theorem gardner_l1proj :
    l1ProjCoeff gardnerC gardnerA = 7 / 3 ∧ l1VecNorm (l1Proj gardnerC gardnerA) = 14 ∧
      l1VecNorm (gardnerA - l1Proj gardnerC gardnerA) = 20 / 3 ∧
      l1VecNorm gardnerA <
        l1VecNorm (l1Proj gardnerC gardnerA) + l1VecNorm (gardnerA - l1Proj gardnerC gardnerA) := by
  have hcoeff : l1ProjCoeff gardnerC gardnerA = 7 / 3 := by
    rw [l1ProjCoeff_def]
    simp only [dotProduct, Fin.sum_univ_two, l1Dual_apply, l1VecNorm_eq_sum,
      gardnerA, gardnerC, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Real.sign_of_pos (by norm_num), Real.sign_of_pos (by norm_num)]; norm_num
  have hproj : l1Proj gardnerC gardnerA = (7 / 3 : ℝ) • gardnerC := by
    rw [l1Proj_eq_smul_coeff, hcoeff]
  have hp : l1VecNorm (l1Proj gardnerC gardnerA) = 14 := by
    rw [hproj]; simp [l1VecNorm_eq_sum, Fin.sum_univ_two, gardnerC]; norm_num
  have hr : l1VecNorm (gardnerA - l1Proj gardnerC gardnerA) = 20 / 3 := by
    rw [hproj]; simp [l1VecNorm_eq_sum, Fin.sum_univ_two, gardnerA, gardnerC]; norm_num
  exact ⟨hcoeff, hp, hr, by linarith [gardner_norms.1]⟩

/-- Section 5.1 `l1`-minimization characterization: `θ = 3 / 2` is the unique minimizer. -/
theorem gardner_l1min_iff (θ : ℝ) : IsL1MinCoeff gardnerC gardnerA θ ↔ θ = 3 / 2 := by
  have hval : ∀ t : ℝ, l1VecNorm (gardnerA - t • gardnerC) = 4 * |3 / 2 - t| + 2 * |4 - t| :=
    fun t ↦ by rw [eq12_l1VecNorm_sub_smul, Fin.sum_univ_two]; simp [gardnerA, gardnerC]; norm_num
  simpa only [isL1MinCoeff_iff, hval] using
    two_abs_min_iff (c₁ := 4) (c₂ := 2) (r₁ := 3 / 2) (r₂ := 4) (by norm_num) (by norm_num) θ

/-- Section 5.1 `l1`-minimization projection for Gardner's triangle: `14 = 9 + 5`. -/
theorem gardner_l1min :
    IsL1MinCoeff gardnerC gardnerA (3 / 2) ∧ l1VecNorm ((3 / 2 : ℝ) • gardnerC) = 9 ∧
      l1VecNorm (gardnerA - (3 / 2 : ℝ) • gardnerC) = 5 ∧
      l1VecNorm gardnerA =
        l1VecNorm ((3 / 2 : ℝ) • gardnerC) + l1VecNorm (gardnerA - (3 / 2 : ℝ) • gardnerC) :=
  ⟨(gardner_l1min_iff (3 / 2)).mpr rfl,
    by simp [l1VecNorm_eq_sum, Fin.sum_univ_two, gardnerC]; norm_num,
    by simp [l1VecNorm_eq_sum, Fin.sum_univ_two, gardnerA, gardnerC]; norm_num,
    by simp [l1VecNorm_eq_sum, Fin.sum_univ_two, gardnerA, gardnerC]; norm_num⟩

/-- Section 5.2 norms for the modified Gardner vector: `14 < 6 + 12`. -/
theorem gardnerMod_norms :
    l1VecNorm gardnerA = 14 ∧ l1VecNorm gardnerModC = 6 ∧
      l1VecNorm (gardnerA - gardnerModC) = 12 ∧
      l1VecNorm gardnerA < l1VecNorm gardnerModC + l1VecNorm (gardnerA - gardnerModC) :=
  ⟨gardner_norms.1,
    by simp [l1VecNorm_eq_sum, Fin.sum_univ_two, gardnerModC]; norm_num,
    by simp [l1VecNorm_eq_sum, Fin.sum_univ_two, gardnerA, gardnerModC]; norm_num,
    by simp [l1VecNorm_eq_sum, Fin.sum_univ_two, gardnerA, gardnerModC]; norm_num⟩

/-- Section 5.2 Euclidean projection coefficient for the modified Gardner vector: `2 / 5`. -/
theorem gardnerMod_eucl_proj : l2ProjCoeff gardnerModC gardnerA = 2 / 5 := by
  rw [l2ProjCoeff_def]
  simp [dotProduct, l2VecNorm_sq_eq_sum, Fin.sum_univ_two, gardnerA, gardnerModC]
  norm_num

/-- Section 5.2 `l1` projection operator for the modified Gardner vector: `-1 / 3`,
`14 < 2 + 44 / 3`. -/
theorem gardnerMod_l1proj :
    l1ProjCoeff gardnerModC gardnerA = -(1 / 3 : ℝ) ∧
      l1VecNorm (l1Proj gardnerModC gardnerA) = 2 ∧
      l1VecNorm (gardnerA - l1Proj gardnerModC gardnerA) = 44 / 3 ∧
      l1VecNorm gardnerA < l1VecNorm (l1Proj gardnerModC gardnerA) +
        l1VecNorm (gardnerA - l1Proj gardnerModC gardnerA) := by
  have hcoeff : l1ProjCoeff gardnerModC gardnerA = -(1 / 3 : ℝ) := by
    rw [l1ProjCoeff_def]
    simp only [dotProduct, Fin.sum_univ_two, l1Dual_apply, l1VecNorm_eq_sum,
      gardnerA, gardnerModC, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Real.sign_of_pos (by norm_num), Real.sign_of_neg (by norm_num)]; norm_num
  have hproj : l1Proj gardnerModC gardnerA = (-(1 / 3 : ℝ)) • gardnerModC := by
    rw [l1Proj_eq_smul_coeff, hcoeff]
  have hp : l1VecNorm (l1Proj gardnerModC gardnerA) = 2 := by
    rw [hproj]; simp [l1VecNorm_eq_sum, Fin.sum_univ_two, gardnerModC]; norm_num
  have hr : l1VecNorm (gardnerA - l1Proj gardnerModC gardnerA) = 44 / 3 := by
    rw [hproj]; simp [l1VecNorm_eq_sum, Fin.sum_univ_two, gardnerA, gardnerModC]; norm_num
  exact ⟨hcoeff, hp, hr, by linarith [gardner_norms.1]⟩

/-- Section 5.2 `l1`-minimization characterization for the modified Gardner vector: `θ = 3 / 2`. -/
theorem gardnerMod_l1min_iff (θ : ℝ) : IsL1MinCoeff gardnerModC gardnerA θ ↔ θ = 3 / 2 := by
  have hval : ∀ t : ℝ,
      l1VecNorm (gardnerA - t • gardnerModC) = 4 * |3 / 2 - t| + 2 * |(-4 : ℝ) - t| := fun t ↦ by
    rw [eq12_l1VecNorm_sub_smul, Fin.sum_univ_two]; simp [gardnerA, gardnerModC]; norm_num
  simpa only [isL1MinCoeff_iff, hval] using
    two_abs_min_iff (c₁ := 4) (c₂ := 2) (r₁ := 3 / 2) (r₂ := -4) (by norm_num) (by norm_num) θ

/-- Section 5.2 `l1`-minimization projection for the modified Gardner vector: `14 < 9 + 11`. -/
theorem gardnerMod_l1min :
    IsL1MinCoeff gardnerModC gardnerA (3 / 2) ∧ l1VecNorm ((3 / 2 : ℝ) • gardnerModC) = 9 ∧
      l1VecNorm (gardnerA - (3 / 2 : ℝ) • gardnerModC) = 11 ∧
      l1VecNorm gardnerA < l1VecNorm ((3 / 2 : ℝ) • gardnerModC) +
        l1VecNorm (gardnerA - (3 / 2 : ℝ) • gardnerModC) :=
  ⟨(gardnerMod_l1min_iff (3 / 2)).mpr rfl,
    by simp [l1VecNorm_eq_sum, Fin.sum_univ_two, gardnerModC]; norm_num,
    by simp [l1VecNorm_eq_sum, Fin.sum_univ_two, gardnerA, gardnerModC]; norm_num,
    by simp [l1VecNorm_eq_sum, Fin.sum_univ_two, gardnerA, gardnerModC]; norm_num⟩

end Section5Gardner

end

end Papers.arxiv_2410_15231
