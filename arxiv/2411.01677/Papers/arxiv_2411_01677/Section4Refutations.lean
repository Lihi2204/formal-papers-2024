module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasudevarao Allu, Raju Biswas, Rajib
   Mandal, "Operator valued analogues of multidimensional refined Bohr's inequalities",
   arXiv:2411.01677, https://arxiv.org/abs/2411.01677. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_01677.OperatorBohrBackground
import PaperLib.Analysis.Complex.BohrPhenomenon.BohrRadius
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Section 4 Definitions, Root Analyses, Scalar Case, and Refutations

This module formalizes Section 4 of Allu, Biswas, and Mandal ("Operator valued analogues of
multidimensional refined Bohr's inequalities", `arXiv:2411.01677v1`) under standard Lean axioms:

1. The operator-valued refined Bohr functionals `calG`, `calGIndexed`, `calH`, and `calHIndexed`
   corresponding to Equations `(4.1)`–`(4.4)`.
2. Existence, uniqueness, and rational enclosure of the positive roots `r₁ ∈ (0.48, 0.49)`
   (`existsUnique_root_lemma4_6`, `root_lemma4_6_bounds`) and `r₂ ∈ (0.39, 0.40)`
   (`existsUnique_root_lemma4_10`, `root_lemma4_10_bounds`).
3. Standing-hypothesis non-vacuity (`section4_standing_hypotheses_nonempty`) on
   `EuclideanSpace ℂ (Fin 2)` via `f(z) = z E₁₁ + z^2 E₂₂`.
4. Sound scalar-multiple specialization of Lemma 4.4 (`lemma4_4_scalar_multiple`), where every
   Taylor coefficient is a scalar multiple of the identity operator.
5. Formal disproofs of all seven original Section 4 lemmas (`lemma4_4_a_false`,
   `lemma4_4_b_false`, `lemma4_4_false`, `lemma4_5_false`, `lemma4_6_false`, `lemma4_7_false`,
   `lemma4_7_false_on_complex`, `lemma4_8_false`, `lemma4_9_false`, and `lemma4_10_false`).
-/

public section

namespace Papers.arxiv_2411_01677

open Complex Metric
open scoped InnerProductSpace Topology

/-! ### Equations (4.1)–(4.4): Refined operator Bohr functionals -/

section RefinedFunctionals

/-- Equation `(4.1)`: the operator-valued refined Bohr functional `𝒢_f(r)`. -/
noncomputable def calG {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (f : ℂ → (H →L[ℂ] H)) (r : ℝ) : ℝ :=
  (∑' k : ℕ, ‖taylorCoeffZeroOp f (k + 1)‖ * r ^ (k + 1)) +
    (1 / (1 + ‖taylorCoeffZeroOp f 1‖) + r / (1 - r)) *
      ∑' k : ℕ, ‖taylorCoeffZeroOp f (k + 2)‖ ^ 2 * r ^ (2 * (k + 2) - 1)

/-- Explicit formula for `calG`. -/
theorem calG_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (f : ℂ → (H →L[ℂ] H)) (r : ℝ) :
    calG f r = (∑' k : ℕ, ‖taylorCoeffZeroOp f (k + 1)‖ * r ^ (k + 1)) +
      (1 / (1 + ‖taylorCoeffZeroOp f 1‖) + r / (1 - r)) *
        ∑' k : ℕ, ‖taylorCoeffZeroOp f (k + 2)‖ ^ 2 * r ^ (2 * (k + 2) - 1) := by
  rw [calG]

/-- Equation `(4.2)`: the norm-powered operator refined Bohr functional `𝒢_{j,f}(z, r)`. -/
noncomputable def calGIndexed {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (j : ℕ) (f : ℂ → (H →L[ℂ] H)) (z : ℂ) (r : ℝ) : ℝ :=
  ‖f z‖ ^ j + calG f r

/-- Explicit formula for `calGIndexed`. -/
theorem calGIndexed_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (j : ℕ) (f : ℂ → (H →L[ℂ] H)) (z : ℂ) (r : ℝ) :
    calGIndexed j f z r = ‖f z‖ ^ j + calG f r := by
  rw [calGIndexed]

/-- Equation `(4.3)`: the operator-valued refined Bohr functional `ℋ_f(r)`. -/
noncomputable def calH {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (f : ℂ → (H →L[ℂ] H)) (r : ℝ) : ℝ :=
  (∑' k : ℕ, ‖taylorCoeffZeroOp f (k + 1)‖ * r ^ (k + 1)) +
    (r⁻¹ / (1 + ‖taylorCoeffZeroOp f 1‖) + 1 / (1 - r)) *
      ∑' k : ℕ, ‖taylorCoeffZeroOp f (k + 1)‖ ^ 2 * r ^ (2 * (k + 1))

/-- Explicit formula for `calH`. -/
theorem calH_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (f : ℂ → (H →L[ℂ] H)) (r : ℝ) :
    calH f r = (∑' k : ℕ, ‖taylorCoeffZeroOp f (k + 1)‖ * r ^ (k + 1)) +
      (r⁻¹ / (1 + ‖taylorCoeffZeroOp f 1‖) + 1 / (1 - r)) *
        ∑' k : ℕ, ‖taylorCoeffZeroOp f (k + 1)‖ ^ 2 * r ^ (2 * (k + 1)) := by
  rw [calH]

/-- Equation `(4.4)`: the norm-powered operator refined Bohr functional `ℋ_{j,f}(z, r)`. -/
noncomputable def calHIndexed {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (j : ℕ) (f : ℂ → (H →L[ℂ] H)) (z : ℂ) (r : ℝ) : ℝ :=
  ‖f z‖ ^ j + calH f r

/-- Explicit formula for `calHIndexed`. -/
theorem calHIndexed_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (j : ℕ) (f : ℂ → (H →L[ℂ] H)) (z : ℂ) (r : ℝ) :
    calHIndexed j f z r = ‖f z‖ ^ j + calH f r := by
  rw [calHIndexed]

end RefinedFunctionals

/-! ### Unique polynomial roots `r₁` and `r₂` -/

section UniqueRoots

private def polyLemma46 (r : ℝ) : ℝ :=
  44 * r ^ 4 - 68 * r ^ 3 - 121 * r ^ 2 + 22 * r + 23

private lemma polyLemma46_concavity {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    (b - a) * polyLemma46 0 + a * polyLemma46 b ≤ b * polyLemma46 a := by
  have hid : b * polyLemma46 a - (b - a) * polyLemma46 0 - a * polyLemma46 b =
      a * b * (b - a) * (121 + 68 * (a + b) - 44 * (a ^ 2 + a * b + b ^ 2)) := by
    dsimp [polyLemma46]; ring
  have ha_sq : a ^ 2 ≤ a := by nlinarith [ha0, hab, hb1]
  have hb_sq : b ^ 2 ≤ b := by nlinarith [ha0, hab, hb1]
  have hab_sq : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have hpos : 0 ≤ 121 + 68 * (a + b) - 44 * (a ^ 2 + a * b + b ^ 2) := by linarith
  have hmul : 0 ≤ a * b * (b - a) * (121 + 68 * (a + b) - 44 * (a ^ 2 + a * b + b ^ 2)) :=
    mul_nonneg (mul_nonneg (mul_nonneg ha0 (ha0.trans hab)) (sub_nonneg.mpr hab)) hpos
  linarith

private lemma exists_root_lemma4_6_in_Ioo :
    ∃ r : ℝ, r ∈ Set.Ioo (0.48 : ℝ) 0.49 ∧
      44 * r ^ 4 - 68 * r ^ 3 - 121 * r ^ 2 + 22 * r + 23 = 0 := by
  have hcont : ContinuousOn polyLemma46 (Set.Icc (0.48 : ℝ) 0.49) := by
    unfold polyLemma46; fun_prop
  have hlow : (0 : ℝ) < polyLemma46 (0.48 : ℝ) := by dsimp [polyLemma46]; norm_num
  have hhigh : polyLemma46 (0.49 : ℝ) < 0 := by dsimp [polyLemma46]; norm_num
  have hmem : (0 : ℝ) ∈ Set.Icc (polyLemma46 (0.49 : ℝ)) (polyLemma46 (0.48 : ℝ)) :=
    ⟨hhigh.le, hlow.le⟩
  obtain ⟨r, hr_icc, hr_eq⟩ := intermediate_value_Icc' (by norm_num) hcont hmem
  have hr_ne_low : r ≠ 0.48 := fun h ↦ by rw [h] at hr_eq; exact hlow.ne' hr_eq
  have hr_ne_high : r ≠ 0.49 := fun h ↦ by rw [h] at hr_eq; exact hhigh.ne hr_eq
  exact ⟨r, ⟨lt_of_le_of_ne hr_icc.1 hr_ne_low.symm, lt_of_le_of_ne hr_icc.2 hr_ne_high⟩, hr_eq⟩

private lemma eq_of_roots_lemma4_6 {a b : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) (hra : polyLemma46 a = 0) (hrb : polyLemma46 b = 0) :
    a = b := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have hconc := polyLemma46_concavity ha.1.le hlt.le hb.2.le
    rw [hra, hrb, show polyLemma46 0 = 23 by norm_num [polyLemma46]] at hconc
    linarith
  · rfl
  · have hconc := polyLemma46_concavity hb.1.le hgt.le ha.2.le
    rw [hra, hrb, show polyLemma46 0 = 23 by norm_num [polyLemma46]] at hconc
    linarith

/-- Existence and uniqueness of the root `r₁ ∈ (0, 1)` of
`44 r^4 - 68 r^3 - 121 r^2 + 22 r + 23 = 0` via IVT and concavity on `[0, 1]`. -/
theorem existsUnique_root_lemma4_6 :
    ∃! r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 ∧
      44 * r ^ 4 - 68 * r ^ 3 - 121 * r ^ 2 + 22 * r + 23 = 0 := by
  obtain ⟨r₀, hr₀_ioo, hr₀_eq⟩ := exists_root_lemma4_6_in_Ioo
  refine ⟨r₀, ⟨⟨by linarith [hr₀_ioo.1], by linarith [hr₀_ioo.2]⟩, hr₀_eq⟩, ?_⟩
  rintro r ⟨hr_ioo, hr_eq⟩
  exact eq_of_roots_lemma4_6 hr_ioo ⟨by linarith [hr₀_ioo.1], by linarith [hr₀_ioo.2]⟩ hr_eq hr₀_eq

/-- Enclosure `0.48 < r₁ < 0.49` for the unique root `r₁ ∈ (0, 1)` of Lemma 4.6. -/
theorem root_lemma4_6_bounds {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hroot : 44 * r ^ 4 - 68 * r ^ 3 - 121 * r ^ 2 + 22 * r + 23 = 0) :
    (0.48 : ℝ) < r ∧ r < 0.49 := by
  obtain ⟨r₀, hr₀_ioo, hr₀_eq⟩ := exists_root_lemma4_6_in_Ioo
  have heq : r = r₀ := eq_of_roots_lemma4_6 hr
    ⟨by linarith [hr₀_ioo.1], by linarith [hr₀_ioo.2]⟩ hroot hr₀_eq
  rwa [heq]

private def polyLemma410 (r : ℝ) : ℝ :=
  2 * r ^ 3 - r ^ 2 - 5 * r + 2

private lemma polyLemma410_strictAntiOn : StrictAntiOn polyLemma410 (Set.Icc (0 : ℝ) 1) := by
  intro a ha b hb hab
  have hid : polyLemma410 a - polyLemma410 b =
      (b - a) * (5 + (a + b) - 2 * (a ^ 2 + a * b + b ^ 2)) := by
    dsimp [polyLemma410]; ring
  have ha_sq : a ^ 2 ≤ a := by nlinarith [ha.1, ha.2]
  have hb_sq : b ^ 2 ≤ b := by nlinarith [hb.1, hb.2]
  have hab_le : a * b ≤ 1 := by nlinarith [ha.1, ha.2, hb.1, hb.2]
  have hpos : 0 < 5 + (a + b) - 2 * (a ^ 2 + a * b + b ^ 2) := by linarith [ha.2, hb.2]
  have hdiff : 0 < polyLemma410 a - polyLemma410 b := hid ▸ mul_pos (sub_pos.mpr hab) hpos
  linarith

private lemma exists_root_lemma4_10_in_Ioo :
    ∃ r : ℝ, r ∈ Set.Ioo (0.39 : ℝ) 0.40 ∧ 2 * r ^ 3 - r ^ 2 - 5 * r + 2 = 0 := by
  have hcont : ContinuousOn polyLemma410 (Set.Icc (0.39 : ℝ) 0.40) := by
    unfold polyLemma410; fun_prop
  have hlow : (0 : ℝ) < polyLemma410 (0.39 : ℝ) := by dsimp [polyLemma410]; norm_num
  have hhigh : polyLemma410 (0.40 : ℝ) < 0 := by dsimp [polyLemma410]; norm_num
  have hmem : (0 : ℝ) ∈ Set.Icc (polyLemma410 (0.40 : ℝ)) (polyLemma410 (0.39 : ℝ)) :=
    ⟨hhigh.le, hlow.le⟩
  obtain ⟨r, hr_icc, hr_eq⟩ := intermediate_value_Icc' (by norm_num) hcont hmem
  have hr_ne_low : r ≠ 0.39 := fun h ↦ by rw [h] at hr_eq; exact hlow.ne' hr_eq
  have hr_ne_high : r ≠ 0.40 := fun h ↦ by rw [h] at hr_eq; exact hhigh.ne hr_eq
  exact ⟨r, ⟨lt_of_le_of_ne hr_icc.1 hr_ne_low.symm, lt_of_le_of_ne hr_icc.2 hr_ne_high⟩, hr_eq⟩

/-- Existence and uniqueness of the root `r₂ ∈ (0, 1)` of `2 r^3 - r^2 - 5 r + 2 = 0` via IVT
and strict monotonicity on `[0, 1]`. -/
theorem existsUnique_root_lemma4_10 :
    ∃! r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 ∧ 2 * r ^ 3 - r ^ 2 - 5 * r + 2 = 0 := by
  obtain ⟨r₀, hr₀_ioo, hr₀_eq⟩ := exists_root_lemma4_10_in_Ioo
  refine ⟨r₀, ⟨⟨by linarith [hr₀_ioo.1], by linarith [hr₀_ioo.2]⟩, hr₀_eq⟩, ?_⟩
  rintro r ⟨hr_ioo, hr_eq⟩
  exact polyLemma410_strictAntiOn.injOn ⟨hr_ioo.1.le, hr_ioo.2.le⟩
    ⟨by linarith [hr₀_ioo.1], by linarith [hr₀_ioo.2]⟩ (hr_eq.trans hr₀_eq.symm)

/-- Enclosure `0.39 < r₂ < 0.40` for the unique root `r₂ ∈ (0, 1)` of Lemma 4.10. -/
theorem root_lemma4_10_bounds {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hroot : 2 * r ^ 3 - r ^ 2 - 5 * r + 2 = 0) :
    (0.39 : ℝ) < r ∧ r < 0.40 := by
  obtain ⟨r₀, hr₀_ioo, hr₀_eq⟩ := exists_root_lemma4_10_in_Ioo
  have heq : r = r₀ := polyLemma410_strictAntiOn.injOn ⟨hr.1.le, hr.2.le⟩
    ⟨by linarith [hr₀_ioo.1], by linarith [hr₀_ioo.2]⟩ (hroot.trans hr₀_eq.symm)
  rwa [heq]

end UniqueRoots

/-! ### Diagonal operator witnesses on `EuclideanSpace ℂ (Fin 2)` and non-vacuity -/

section DiagonalOperators

private abbrev H2 : Type := EuclideanSpace ℂ (Fin 2)

private noncomputable def diagProj (i : Fin 2) : H2 →L[ℂ] H2 :=
  (EuclideanSpace.proj (𝕜 := ℂ) i).smulRight (EuclideanSpace.single (𝕜 := ℂ) i 1)

private lemma diagProj_apply (i : Fin 2) (x : H2) (j : Fin 2) :
    diagProj i x j = if j = i then x i else 0 := by
  simp [diagProj, EuclideanSpace.single]

private lemma norm_diagComb (a b : ℂ) :
    ‖a • diagProj 0 + b • diagProj 1‖ = max ‖a‖ ‖b‖ := by
  let T : H2 →L[ℂ] H2 := a • diagProj 0 + b • diagProj 1
  have hT_le : ‖T‖ ≤ max ‖a‖ ‖b‖ := by
    refine ContinuousLinearMap.opNorm_le_bound T (le_max_of_le_left (norm_nonneg a)) fun x ↦ ?_
    have hsq : ‖T x‖ ^ 2 ≤ (max ‖a‖ ‖b‖ * ‖x‖) ^ 2 := by
      have h0 : T x 0 = a * x 0 := by simp [T, diagProj_apply]
      have h1 : T x 1 = b * x 1 := by simp [T, diagProj_apply]
      rw [EuclideanSpace.norm_sq_eq (T x), mul_pow, EuclideanSpace.norm_sq_eq x,
        Fin.sum_univ_two, Fin.sum_univ_two, h0, h1]
      simp only [norm_mul]
      have ha_sq : ‖a‖ ^ 2 ≤ max ‖a‖ ‖b‖ ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg a, le_max_left ‖a‖ ‖b‖]) (le_max_left _ _)
      have hb_sq : ‖b‖ ^ 2 ≤ max ‖a‖ ‖b‖ ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg b, le_max_right ‖a‖ ‖b‖]) (le_max_right _ _)
      nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have he0_norm : ‖EuclideanSpace.single (𝕜 := ℂ) (0 : Fin 2) 1‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]
    simp [EuclideanSpace.single]
  have he1_norm : ‖EuclideanSpace.single (𝕜 := ℂ) (1 : Fin 2) 1‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]
    simp [EuclideanSpace.single]
  have hTe0 : T (EuclideanSpace.single (𝕜 := ℂ) (0 : Fin 2) 1) =
      a • EuclideanSpace.single (𝕜 := ℂ) (0 : Fin 2) 1 := by
    ext j; fin_cases j <;> simp [T, diagProj_apply, EuclideanSpace.single]
  have hTe1 : T (EuclideanSpace.single (𝕜 := ℂ) (1 : Fin 2) 1) =
      b • EuclideanSpace.single (𝕜 := ℂ) (1 : Fin 2) 1 := by
    ext j; fin_cases j <;> simp [T, diagProj_apply, EuclideanSpace.single]
  have ha_le : ‖a‖ ≤ ‖T‖ := by
    have h := T.le_opNorm (EuclideanSpace.single (𝕜 := ℂ) (0 : Fin 2) 1)
    rwa [hTe0, norm_smul, he0_norm, mul_one, mul_one] at h
  have hb_le : ‖b‖ ≤ ‖T‖ := by
    have h := T.le_opNorm (EuclideanSpace.single (𝕜 := ℂ) (1 : Fin 2) 1)
    rwa [hTe1, norm_smul, he1_norm, mul_one, mul_one] at h
  exact le_antisymm hT_le (max_le ha_le hb_le)

private noncomputable def diagMonomial (m : ℕ) (z : ℂ) : H2 →L[ℂ] H2 :=
  z • diagProj 0 + z ^ m • diagProj 1

private lemma diagMonomial_zero {m : ℕ} (hm : 1 ≤ m) : diagMonomial m 0 = 0 := by
  ext x; simp [diagMonomial, zero_pow (by omega : m ≠ 0)]

private lemma norm_diagMonomial {m : ℕ} (hm : 1 ≤ m) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖diagMonomial m z‖ = ‖z‖ := by
  rw [diagMonomial, norm_diagComb, norm_pow]
  exact max_eq_left (pow_le_of_le_one (norm_nonneg z) hz (by omega))

private lemma isOpDiskSchur_diagMonomial {m : ℕ} (hm : 1 ≤ m) :
    IsOpDiskSchur (diagMonomial m) := by
  refine isOpDiskSchur_iff.mpr ⟨?_, fun z hz ↦ ?_⟩
  · have h1 : Differentiable ℂ (fun z : ℂ ↦ z • diagProj 0) := differentiable_id.smul_const _
    have h2 : Differentiable ℂ (fun z : ℂ ↦ z ^ m • diagProj 1) :=
      (differentiable_id.pow m).smul_const _
    exact (h1.add h2).differentiableOn
  · rw [norm_diagMonomial hm (mem_ball_zero_iff.mp hz).le]
    exact (mem_ball_zero_iff.mp hz).le

private lemma norm_diagMonomial_lt_one {m : ℕ} (hm : 1 ≤ m) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : ‖diagMonomial m z‖ < 1 := by
  rw [norm_diagMonomial hm (mem_ball_zero_iff.mp hz).le]
  exact mem_ball_zero_iff.mp hz

private lemma taylorCoeffZeroOp_diagMonomial (m n : ℕ) (hm : 2 ≤ m) :
    taylorCoeffZeroOp (diagMonomial m) n =
      (if n = 1 then diagProj 0 else 0) + (if n = m then diagProj 1 else 0) := by
  let A : ℕ → (H2 →L[ℂ] H2) := fun k ↦
    (if k = 1 then diagProj 0 else 0) + (if k = m then diagProj 1 else 0)
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦ z ^ k • A k) (diagMonomial m z) :=
    fun z _ ↦ by
      have hs : HasSum (fun k : ℕ ↦ z ^ k • A k) (∑ k ∈ Finset.range (m + 1), z ^ k • A k) :=
        hasSum_sum_of_ne_finset_zero fun k hk ↦ by
          have hgt : m < k := by simp only [Finset.mem_range, not_lt] at hk; omega
          ext x; simp [A, show k ≠ 1 by omega, hgt.ne']
      have hfin : (∑ k ∈ Finset.range (m + 1), z ^ k • A k) = diagMonomial m z := by
        simp only [A, smul_add, Finset.sum_add_distrib]
        have h1 : (∑ k ∈ Finset.range (m + 1), z ^ k • if k = 1 then diagProj 0 else 0) =
            z • diagProj 0 := by
          rw [Finset.sum_eq_single 1]
          · simp
          · intro k _ hk1; ext x; simp [hk1]
          · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
        have h2 : (∑ k ∈ Finset.range (m + 1), z ^ k • if k = m then diagProj 1 else 0) =
            z ^ m • diagProj 1 := by
          rw [Finset.sum_eq_single m]
          · simp
          · intro k _ hkm; ext x; simp [hkm]
          · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hmem
        rw [h1, h2, diagMonomial]
      rwa [hfin] at hs
  exact taylorCoeffZeroOp_eq_of_hasSum_on_ball hsum n

private lemma norm_diagProj_zero : ‖diagProj 0‖ = 1 := by
  have h := norm_diagComb 1 0
  rw [one_smul, show (0 : ℂ) • diagProj 1 = 0 by ext x; simp, add_zero] at h
  simpa using h

private lemma norm_diagProj_one : ‖diagProj 1‖ = 1 := by
  have h := norm_diagComb 0 1
  rw [one_smul, show (0 : ℂ) • diagProj 0 = 0 by ext x; simp, zero_add] at h
  simpa using h

/-- Non-vacuity of the standing hypotheses of Section 4 on `EuclideanSpace ℂ (Fin 2)` via the
diagonal holomorphic map `f(z) = z E₁₁ + z^2 E₂₂`. -/
theorem section4_standing_hypotheses_nonempty :
    CompleteSpace (EuclideanSpace ℂ (Fin 2)) ∧ Nontrivial (EuclideanSpace ℂ (Fin 2)) ∧
      ∃ f : ℂ → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
        IsOpDiskSchur f ∧ f 0 = 0 ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ < 1) ∧
          taylorCoeffZeroOp f 1 ≠ 0 ∧ taylorCoeffZeroOp f 2 ≠ 0 := by
  refine ⟨inferInstance, inferInstance, diagMonomial 2, isOpDiskSchur_diagMonomial (by norm_num),
    diagMonomial_zero (by norm_num), fun z hz ↦ norm_diagMonomial_lt_one (by norm_num) hz, ?_, ?_⟩
  · intro h1
    have hnorm := congrArg norm h1
    rw [taylorCoeffZeroOp_diagMonomial 2 1 (by norm_num)] at hnorm
    simp [norm_diagProj_zero] at hnorm
  · intro h2
    have hnorm := congrArg norm h2
    rw [taylorCoeffZeroOp_diagMonomial 2 2 (by norm_num)] at hnorm
    simp [norm_diagProj_one] at hnorm

end DiagonalOperators

/-! ### Sound scalar-multiple specialization of Lemma 4.4 -/

section ScalarMultipleLemma44

/-- **Sound scalar-multiple case of Lemma 4.4**: if `f ∈ IsOpDiskSchur` acts on a nontrivial
complex Hilbert space `H` and every Taylor coefficient `taylorCoeffZeroOp f n` is a scalar
multiple of the identity operator `1 : H →L[ℂ] H`, then both Carlson coefficient bounds `(a)` and
`(b)` hold for `f`. -/
theorem lemma4_4_scalar_multiple {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] {f : ℂ → (H →L[ℂ] H)} (hf : IsOpDiskSchur f)
    (hscalar : ∀ n : ℕ, ∃ a : ℂ, taylorCoeffZeroOp f n = a • (1 : H →L[ℂ] H)) :
    (∀ k : ℕ, ‖taylorCoeffZeroOp f (2 * k + 1)‖ ≤
      1 - ‖taylorCoeffZeroOp f 0‖ ^ 2 -
        ∑ j ∈ Finset.Icc 1 k, ‖taylorCoeffZeroOp f j‖ ^ 2) ∧
    (∀ k : ℕ, 1 ≤ k → ‖taylorCoeffZeroOp f (2 * k)‖ ≤
      1 - ‖taylorCoeffZeroOp f 0‖ ^ 2 -
        ∑ j ∈ Finset.Icc 1 (k - 1), ‖taylorCoeffZeroOp f j‖ ^ 2 -
        ‖taylorCoeffZeroOp f k‖ ^ 2 / (1 + ‖taylorCoeffZeroOp f 0‖)) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let x : H := ((‖v‖⁻¹ : ℝ) : ℂ) • v
  have hx_norm : ‖x‖ = 1 := by
    rw [norm_smul, norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
      inv_mul_cancel₀ hv_pos.ne']
  let g : ℂ → ℂ := fun z ↦ ⟪x, f z x⟫_ℂ
  have hg : Complex.IsDiskSchur g := hf.inner_isDiskSchur hx_norm.le hx_norm.le
  have htc : ∀ n : ℕ, ‖Complex.taylorCoeffZero g n‖ = ‖taylorCoeffZeroOp f n‖ := fun n ↦ by
    obtain ⟨a, ha⟩ := hscalar n
    rw [show g = fun z ↦ ⟪x, f z x⟫_ℂ from rfl,
      taylorCoeffZero_inner hf.differentiableOn x x n, ha]
    have hinner : ⟪x, (a • (1 : H →L[ℂ] H)) x⟫_ℂ = a := by
      simp [inner_smul_right, inner_self_eq_norm_sq_to_K, hx_norm]
    rw [hinner, norm_smul, norm_one, mul_one]
  refine ⟨fun k ↦ ?_, fun k hk ↦ ?_⟩
  · simpa only [htc] using carlson_odd_le hg k
  · simpa only [htc] using carlson_even_le hg hk

end ScalarMultipleLemma44

/-! ### Formal disproofs of Lemmas 4.4–4.10 -/

section Refutations

/-- **Formal disproof of Lemma 4.4(a)**: using `f(z) = z E₁₁ + z^3 E₂₂` on
`EuclideanSpace ℂ (Fin 2)` at `k = 1`, `‖A₃‖ = 1` whereas `1 - ‖A₀‖^2 - ‖A₁‖^2 = 0`. -/
theorem lemma4_4_a_false :
    ¬ (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
        [CompleteSpace H] [Nontrivial H] (f : ℂ → (H →L[ℂ] H)),
        IsOpDiskSchur f → (∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ < 1) →
        ∀ (a₀ : ℂ), ‖a₀‖ < 1 → f 0 = a₀ • (1 : H →L[ℂ] H) →
        ∀ k : ℕ, ‖taylorCoeffZeroOp f (2 * k + 1)‖ ≤
          1 - ‖taylorCoeffZeroOp f 0‖ ^ 2 -
            ∑ j ∈ Finset.Icc 1 k, ‖taylorCoeffZeroOp f j‖ ^ 2) := by
  intro h
  have hk := h H2 (diagMonomial 3) (isOpDiskSchur_diagMonomial (by norm_num))
    (fun w hw ↦ norm_diagMonomial_lt_one (by norm_num) hw) 0 (by simp)
    (by simp [diagMonomial_zero]) 1
  have h0 : ‖taylorCoeffZeroOp (diagMonomial 3) 0‖ = 0 := by
    rw [taylorCoeffZeroOp_diagMonomial 3 0 (by norm_num)]; simp
  have h1 : ‖taylorCoeffZeroOp (diagMonomial 3) 1‖ = 1 := by
    rw [taylorCoeffZeroOp_diagMonomial 3 1 (by norm_num)]; simp [norm_diagProj_zero]
  have h3 : ‖taylorCoeffZeroOp (diagMonomial 3) 3‖ = 1 := by
    rw [taylorCoeffZeroOp_diagMonomial 3 3 (by norm_num)]; simp [norm_diagProj_one]
  simp only [Nat.mul_one, Finset.Icc_self, Finset.sum_singleton] at hk
  rw [h3, h0, h1] at hk
  linarith

/-- **Formal disproof of Lemma 4.4(b)**: using `f(z) = z E₁₁ + z^2 E₂₂` on
`EuclideanSpace ℂ (Fin 2)` at `k = 1`, `‖A₂‖ = 1` whereas
`1 - ‖A₀‖^2 - ‖A₁‖^2 / (1 + ‖A₀‖) = 0`. -/
theorem lemma4_4_b_false :
    ¬ (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
        [CompleteSpace H] [Nontrivial H] (f : ℂ → (H →L[ℂ] H)),
        IsOpDiskSchur f → (∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ < 1) →
        ∀ (a₀ : ℂ), ‖a₀‖ < 1 → f 0 = a₀ • (1 : H →L[ℂ] H) →
        ∀ k : ℕ, 1 ≤ k → ‖taylorCoeffZeroOp f (2 * k)‖ ≤
          1 - ‖taylorCoeffZeroOp f 0‖ ^ 2 -
            ∑ j ∈ Finset.Icc 1 (k - 1), ‖taylorCoeffZeroOp f j‖ ^ 2 -
            ‖taylorCoeffZeroOp f k‖ ^ 2 / (1 + ‖taylorCoeffZeroOp f 0‖)) := by
  intro h
  have hk := h H2 (diagMonomial 2) (isOpDiskSchur_diagMonomial (by norm_num))
    (fun w hw ↦ norm_diagMonomial_lt_one (by norm_num) hw) 0 (by simp)
    (by simp [diagMonomial_zero]) 1 le_rfl
  have h0 : ‖taylorCoeffZeroOp (diagMonomial 2) 0‖ = 0 := by
    rw [taylorCoeffZeroOp_diagMonomial 2 0 (by norm_num)]; simp
  have h1 : ‖taylorCoeffZeroOp (diagMonomial 2) 1‖ = 1 := by
    rw [taylorCoeffZeroOp_diagMonomial 2 1 (by norm_num)]; simp [norm_diagProj_zero]
  have h2 : ‖taylorCoeffZeroOp (diagMonomial 2) 2‖ = 1 := by
    rw [taylorCoeffZeroOp_diagMonomial 2 2 (by norm_num)]; simp [norm_diagProj_one]
  simp only [Nat.mul_one, Nat.sub_self, Finset.Icc_eq_empty_of_lt zero_lt_one,
    Finset.sum_empty] at hk
  rw [h2, h0, h1] at hk
  linarith

/-- **Formal disproof of Lemma 4.4**: the full conjunction `(a) ∧ (b)` fails in
general for non-scalar operator coefficients. -/
theorem lemma4_4_false :
    ¬ (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
        [CompleteSpace H] [Nontrivial H] (f : ℂ → (H →L[ℂ] H)),
        IsOpDiskSchur f → (∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ < 1) →
        ∀ (a₀ : ℂ), ‖a₀‖ < 1 → f 0 = a₀ • (1 : H →L[ℂ] H) →
        (∀ k : ℕ, ‖taylorCoeffZeroOp f (2 * k + 1)‖ ≤
          1 - ‖taylorCoeffZeroOp f 0‖ ^ 2 -
            ∑ j ∈ Finset.Icc 1 k, ‖taylorCoeffZeroOp f j‖ ^ 2) ∧
        (∀ k : ℕ, 1 ≤ k → ‖taylorCoeffZeroOp f (2 * k)‖ ≤
          1 - ‖taylorCoeffZeroOp f 0‖ ^ 2 -
            ∑ j ∈ Finset.Icc 1 (k - 1), ‖taylorCoeffZeroOp f j‖ ^ 2 -
            ‖taylorCoeffZeroOp f k‖ ^ 2 / (1 + ‖taylorCoeffZeroOp f 0‖))) :=
  fun h ↦ lemma4_4_a_false fun H _ _ _ _ f hf hlt a₀ ha0 hf0 k ↦ (h H f hf hlt a₀ ha0 hf0).1 k

private lemma calG_diagMonomial2 (r : ℝ) :
    calG (diagMonomial 2) r = r + r ^ 2 + (1 / 2 + r / (1 - r)) * r ^ 3 := by
  have h1 : ‖taylorCoeffZeroOp (diagMonomial 2) 1‖ = 1 := by
    rw [taylorCoeffZeroOp_diagMonomial 2 1 (by norm_num)]; simp [norm_diagProj_zero]
  have h2 : ‖taylorCoeffZeroOp (diagMonomial 2) 2‖ = 1 := by
    rw [taylorCoeffZeroOp_diagMonomial 2 2 (by norm_num)]; simp [norm_diagProj_one]
  have hge3 : ∀ k : ℕ, 3 ≤ k → ‖taylorCoeffZeroOp (diagMonomial 2) k‖ = 0 := fun k hk ↦ by
    rw [taylorCoeffZeroOp_diagMonomial 2 k (by norm_num)]
    simp [show k ≠ 1 by omega, show k ≠ 2 by omega]
  have hlin : (∑' k : ℕ, ‖taylorCoeffZeroOp (diagMonomial 2) (k + 1)‖ * r ^ (k + 1)) =
      r + r ^ 2 := by
    rw [tsum_eq_sum (s := Finset.range 2) fun k hk ↦ ?_]
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      rw [h1, h2]; ring
    · simp only [Finset.mem_range, not_lt] at hk
      rw [hge3 (k + 1) (by omega), zero_mul]
  have hquad : (∑' k : ℕ, ‖taylorCoeffZeroOp (diagMonomial 2) (k + 2)‖ ^ 2 *
      r ^ (2 * (k + 2) - 1)) = r ^ 3 := by
    rw [tsum_eq_single 0 fun k hk ↦ ?_]
    · simp [h2]
    · rw [hge3 (k + 2) (by omega)]; simp
  rw [calG_def, hlin, hquad, h1]
  norm_num

private lemma calH_diagMonomial2 (r : ℝ) :
    calH (diagMonomial 2) r = r + r ^ 2 + (r⁻¹ / 2 + 1 / (1 - r)) * (r ^ 2 + r ^ 4) := by
  have h1 : ‖taylorCoeffZeroOp (diagMonomial 2) 1‖ = 1 := by
    rw [taylorCoeffZeroOp_diagMonomial 2 1 (by norm_num)]; simp [norm_diagProj_zero]
  have h2 : ‖taylorCoeffZeroOp (diagMonomial 2) 2‖ = 1 := by
    rw [taylorCoeffZeroOp_diagMonomial 2 2 (by norm_num)]; simp [norm_diagProj_one]
  have hge3 : ∀ k : ℕ, 3 ≤ k → ‖taylorCoeffZeroOp (diagMonomial 2) k‖ = 0 := fun k hk ↦ by
    rw [taylorCoeffZeroOp_diagMonomial 2 k (by norm_num)]
    simp [show k ≠ 1 by omega, show k ≠ 2 by omega]
  have hlin : (∑' k : ℕ, ‖taylorCoeffZeroOp (diagMonomial 2) (k + 1)‖ * r ^ (k + 1)) =
      r + r ^ 2 := by
    rw [tsum_eq_sum (s := Finset.range 2) fun k hk ↦ ?_]
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      rw [h1, h2]; ring
    · simp only [Finset.mem_range, not_lt] at hk
      rw [hge3 (k + 1) (by omega), zero_mul]
  have hquad : (∑' k : ℕ, ‖taylorCoeffZeroOp (diagMonomial 2) (k + 1)‖ ^ 2 *
      r ^ (2 * (k + 1))) = r ^ 2 + r ^ 4 := by
    rw [tsum_eq_sum (s := Finset.range 2) fun k hk ↦ ?_]
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      rw [h1, h2]; ring
    · simp only [Finset.mem_range, not_lt] at hk
      rw [hge3 (k + 1) (by omega)]; simp
  rw [calH_def, hlin, hquad, h1]
  norm_num

/-- **Formal disproof of Lemma 4.5**: `calG f r ≤ 1` fails for `0 < r ≤ 3 / 5`,
witnessed by `f(z) = z E₁₁ + z^2 E₂₂` at `r = 3 / 5` (`calG f (3 / 5) = 174 / 125 > 1`). -/
theorem lemma4_5_false :
    ¬ (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
        [CompleteSpace H] [Nontrivial H] (f : ℂ → (H →L[ℂ] H)),
        IsOpDiskSchur f → f 0 = 0 → (∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ < 1) →
        ∀ r : ℝ, 0 < r → r ≤ 3 / 5 → calG f r ≤ 1) := by
  intro h
  have hle := h H2 (diagMonomial 2) (isOpDiskSchur_diagMonomial (by norm_num))
    (diagMonomial_zero (by norm_num)) (fun w hw ↦ norm_diagMonomial_lt_one (by norm_num) hw)
    (3 / 5) (by norm_num) le_rfl
  rw [calG_diagMonomial2] at hle
  norm_num at hle

/-- **Formal disproof of Lemma 4.6**: `calGIndexed 1 f z r ≤ 1` fails for
`0 < r ≤ r₁` and `‖z‖ = r`, witnessed by `f(z) = z E₁₁ + z^2 E₂₂` at `z = r = 12 / 25 < r₁`. -/
theorem lemma4_6_false :
    ¬ (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
        [CompleteSpace H] [Nontrivial H] (f : ℂ → (H →L[ℂ] H)),
        IsOpDiskSchur f → f 0 = 0 → (∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ < 1) →
        ∀ r₁ ∈ Set.Ioo (0 : ℝ) 1,
          44 * r₁ ^ 4 - 68 * r₁ ^ 3 - 121 * r₁ ^ 2 + 22 * r₁ + 23 = 0 →
        ∀ (z : ℂ) (r : ℝ), 0 < r → r ≤ r₁ → ‖z‖ = r → calGIndexed 1 f z r ≤ 1) := by
  intro h
  obtain ⟨r₁, ⟨hr₁_ioo, hr₁_eq⟩, -⟩ := existsUnique_root_lemma4_6
  have hr₁_lt := (root_lemma4_6_bounds hr₁_ioo hr₁_eq).1
  have hle := h H2 (diagMonomial 2) (isOpDiskSchur_diagMonomial (by norm_num))
    (diagMonomial_zero (by norm_num)) (fun w hw ↦ norm_diagMonomial_lt_one (by norm_num) hw)
    r₁ hr₁_ioo hr₁_eq ((12 / 25 : ℝ) : ℂ) (12 / 25) (by norm_num) (by linarith)
    (by rw [norm_real, Real.norm_of_nonneg (by norm_num)])
  rw [calGIndexed_def, pow_one, norm_diagMonomial (by norm_num)
    (by rw [norm_real, Real.norm_of_nonneg (by norm_num)]; norm_num),
    calG_diagMonomial2, norm_real, Real.norm_of_nonneg (by norm_num)] at hle
  norm_num at hle

/-- **Formal disproof of Lemma 4.7**: `calGIndexed 2 f z r ≤ 1` fails for
`0 < r ≤ (√5 - 1) / 2` and `‖z‖ = r`, witnessed by `f(z) = z E₁₁ + z^2 E₂₂` at `z = r = 3 / 5`. -/
theorem lemma4_7_false :
    ¬ (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
        [CompleteSpace H] [Nontrivial H] (f : ℂ → (H →L[ℂ] H)),
        IsOpDiskSchur f → f 0 = 0 → (∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ < 1) →
        ∀ (z : ℂ) (r : ℝ), 0 < r → r ≤ (Real.sqrt 5 - 1) / 2 → ‖z‖ = r →
        calGIndexed 2 f z r ≤ 1) := by
  intro h
  have hsq : (11 / 5 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by positivity)]; norm_num
  have hle := h H2 (diagMonomial 2) (isOpDiskSchur_diagMonomial (by norm_num))
    (diagMonomial_zero (by norm_num)) (fun w hw ↦ norm_diagMonomial_lt_one (by norm_num) hw)
    ((3 / 5 : ℝ) : ℂ) (3 / 5) (by norm_num) (by linarith)
    (by rw [norm_real, Real.norm_of_nonneg (by norm_num)])
  rw [calGIndexed_def, norm_diagMonomial (by norm_num)
    (by rw [norm_real, Real.norm_of_nonneg (by norm_num)]; norm_num),
    calG_diagMonomial2, norm_real, Real.norm_of_nonneg (by norm_num)] at hle
  norm_num at hle

/-- **Formal disproof of Lemma 4.7 even in the scalar case `H = ℂ`**: for
`f(z) = (z * diskMoebiusSub (1 / 2) z) • 1` at `z = -3 / 5`, `r = 3 / 5 ≤ (√5 - 1) / 2`, we
already have `calGIndexed 2 f (-3 / 5) (3 / 5) > 1`. -/
theorem lemma4_7_false_on_complex :
    ¬ (∀ f : ℂ → (ℂ →L[ℂ] ℂ),
        IsOpDiskSchur f → f 0 = 0 → (∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ < 1) →
        ∀ (z : ℂ) (r : ℝ), 0 < r → r ≤ (Real.sqrt 5 - 1) / 2 → ‖z‖ = r →
        calGIndexed 2 f z r ≤ 1) := by
  intro h
  let g : ℂ → ℂ := Complex.diskMoebiusSub (1 / 2 : ℝ)
  have hg_schur : Complex.IsDiskSchur g := Complex.isDiskSchur_diskMoebiusSub (by norm_num)
  let s : ℂ → ℂ := fun z ↦ z * g z
  let f : ℂ → (ℂ →L[ℂ] ℂ) := fun z ↦ s z • (1 : ℂ →L[ℂ] ℂ)
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) :=
    (differentiableOn_id.mul hg_schur.differentiableOn).smul (differentiableOn_const _)
  have hf_norm : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ < 1 := fun w hw ↦ by
    rw [norm_smul, norm_one, mul_one, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg w) (hg_schur.norm_le_one hw)).trans_lt
      (mem_ball_zero_iff.mp hw)
  have hf_schur : IsOpDiskSchur f := isOpDiskSchur_iff.mpr ⟨hf_diff, fun w hw ↦ (hf_norm w hw).le⟩
  have hsq : (11 / 5 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by positivity)]; norm_num
  have hle := h f hf_schur (by ext; simp [f, s]) hf_norm ((-3 / 5 : ℝ) : ℂ) (3 / 5)
    (by norm_num) (by linarith) (by rw [norm_real, Real.norm_eq_abs]; norm_num)
  let c : ℕ → ℂ := fun n ↦
    if n = 0 then ((1 / 2 : ℝ) : ℂ)
    else -((1 - (1 / 2 : ℝ) ^ 2 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) ^ (n - 1)
  let A : ℕ → (ℂ →L[ℂ] ℂ) := fun n ↦ if n = 0 then 0 else c (n - 1) • (1 : ℂ →L[ℂ] ℂ)
  have hsum : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ w ^ n • A n) (f w) := fun w hw ↦ by
    have hg_sum := Complex.hasSum_diskMoebiusSub (a := (1 / 2 : ℝ)) (by norm_num) hw
    have hmul_sum : HasSum (fun k : ℕ ↦ w ^ (k + 1) • (c k • (1 : ℂ →L[ℂ] ℂ))) (f w) := by
      refine ((hg_sum.mul_left w).smul_const (1 : ℂ →L[ℂ] ℂ)).congr_fun fun k ↦ ?_
      dsimp only [c, s, f, g]
      rw [smul_smul]; congr 1; ring
    refine (hasSum_nat_add_iff' 1).mp ?_
    simpa [A] using hmul_sum
  have htc : ∀ n : ℕ, taylorCoeffZeroOp f n = A n := taylorCoeffZeroOp_eq_of_hasSum_on_ball hsum
  have ha1 : ‖taylorCoeffZeroOp f 1‖ = 1 / 2 := by
    rw [htc 1]; simp [A, c]
  have ha2 : ‖taylorCoeffZeroOp f 2‖ = 3 / 4 := by
    rw [htc 2]; simp [A, c]; norm_num
  have hnorm_bound : ∀ k : ℕ, ‖taylorCoeffZeroOp f k‖ ≤ 1 := fun k ↦ by
    rw [htc k]
    rcases k with _ | m
    · simp [A]
    · simp only [A, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, norm_smul, norm_one, mul_one]
      rcases m with _ | p
      · norm_num [c]
      · simp only [c, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, norm_mul, norm_neg,
          norm_pow]
        have h12 : ‖((1 / 2 : ℝ) : ℂ)‖ ^ p ≤ 1 :=
          pow_le_one₀ (norm_nonneg _) (by norm_num)
        have h34 : ‖((1 - (1 / 2 : ℝ) ^ 2 : ℝ) : ℂ)‖ = 3 / 4 := by norm_num
        rw [h34]; linarith
  have hsumm_lin : Summable fun k : ℕ ↦ ‖taylorCoeffZeroOp f (k + 1)‖ * (3 / 5 : ℝ) ^ (k + 1) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun k ↦ mul_le_of_le_one_left (pow_nonneg (by norm_num) _) (hnorm_bound (k + 1)))
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (3 / 5 : ℝ) < 1)).mul_left
        (3 / 5) |>.congr fun k ↦ by rw [pow_succ'])
  have hsumm_quad : Summable fun k : ℕ ↦
      ‖taylorCoeffZeroOp f (k + 2)‖ ^ 2 * (3 / 5 : ℝ) ^ (2 * (k + 2) - 1) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun k ↦ mul_le_of_le_one_left (pow_nonneg (by norm_num) _)
        ((sq_le_one_iff₀ (norm_nonneg _)).mpr (hnorm_bound _)))
      ((summable_geometric_of_lt_one (by norm_num)
        (by norm_num : (9 / 25 : ℝ) < 1)).mul_left ((3 / 5 : ℝ) ^ 3) |>.congr fun k ↦ by
          rw [show 2 * (k + 2) - 1 = 2 * k + 3 by omega, pow_add, pow_mul]
          norm_num; ring)
  have hlin_ge : ‖taylorCoeffZeroOp f 1‖ * (3 / 5 : ℝ) ^ 1 +
      ‖taylorCoeffZeroOp f 2‖ * (3 / 5 : ℝ) ^ 2 ≤
      ∑' k : ℕ, ‖taylorCoeffZeroOp f (k + 1)‖ * (3 / 5 : ℝ) ^ (k + 1) := by
    simpa [Finset.sum_range_succ] using
      hsumm_lin.sum_le_tsum (Finset.range 2) fun _ _ ↦ by positivity
  have hquad_ge : ‖taylorCoeffZeroOp f 2‖ ^ 2 * (3 / 5 : ℝ) ^ (2 * 2 - 1) ≤
      ∑' k : ℕ, ‖taylorCoeffZeroOp f (k + 2)‖ ^ 2 * (3 / 5 : ℝ) ^ (2 * (k + 2) - 1) :=
    hsumm_quad.le_tsum 0 fun _ _ ↦ by positivity
  have hfz : ‖f ((-3 / 5 : ℝ) : ℂ)‖ = 33 / 65 := by
    simp only [f, s, g, norm_smul, norm_one, mul_one, Complex.diskMoebiusSub_apply]
    norm_num
  rw [calGIndexed_def, calG_def, hfz] at hle
  rw [ha1] at hlin_ge hle
  rw [ha2] at hlin_ge hquad_ge
  have hcoeff_pos : (0 : ℝ) ≤ 1 / (1 + 1 / 2) + (3 / 5) / (1 - 3 / 5) := by norm_num
  nlinarith

/-- **Formal disproof of Lemma 4.8**: `calH f r ≤ 1` fails for
`0 < r ≤ (5 - √17) / 2`, witnessed by `f(z) = z E₁₁ + z^2 E₂₂` at `r = 2 / 5`
(`calH f (2 / 5) = 413 / 375 > 1`). -/
theorem lemma4_8_false :
    ¬ (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
        [CompleteSpace H] [Nontrivial H] (f : ℂ → (H →L[ℂ] H)),
        IsOpDiskSchur f → f 0 = 0 → (∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ < 1) →
        ∀ r : ℝ, 0 < r → r ≤ (5 - Real.sqrt 17) / 2 → calH f r ≤ 1) := by
  intro h
  have hsq : Real.sqrt 17 < 21 / 5 := by rw [Real.sqrt_lt' (by positivity)]; norm_num
  have hle := h H2 (diagMonomial 2) (isOpDiskSchur_diagMonomial (by norm_num))
    (diagMonomial_zero (by norm_num)) (fun w hw ↦ norm_diagMonomial_lt_one (by norm_num) hw)
    (2 / 5) (by norm_num) (by linarith)
  rw [calH_diagMonomial2] at hle
  norm_num at hle

/-- **Formal disproof of Lemma 4.9**: `calHIndexed 1 f z r ≤ 1` fails for
`0 < r ≤ 1 / 3` and `‖z‖ = r`, witnessed by `f(z) = z E₁₁ + z^2 E₂₂` at `z = r = 1 / 3`
(`calHIndexed 1 f (1 / 3) (1 / 3) = 31 / 27 > 1`). -/
theorem lemma4_9_false :
    ¬ (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
        [CompleteSpace H] [Nontrivial H] (f : ℂ → (H →L[ℂ] H)),
        IsOpDiskSchur f → f 0 = 0 → (∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ < 1) →
        ∀ (z : ℂ) (r : ℝ), 0 < r → r ≤ 1 / 3 → ‖z‖ = r → calHIndexed 1 f z r ≤ 1) := by
  intro h
  have hle := h H2 (diagMonomial 2) (isOpDiskSchur_diagMonomial (by norm_num))
    (diagMonomial_zero (by norm_num)) (fun w hw ↦ norm_diagMonomial_lt_one (by norm_num) hw)
    ((1 / 3 : ℝ) : ℂ) (1 / 3) (by norm_num) le_rfl
    (by rw [norm_real, Real.norm_of_nonneg (by norm_num)])
  rw [calHIndexed_def, pow_one, norm_diagMonomial (by norm_num)
    (by rw [norm_real, Real.norm_of_nonneg (by norm_num)]; norm_num),
    calH_diagMonomial2, norm_real, Real.norm_of_nonneg (by norm_num)] at hle
  norm_num at hle

/-- **Formal disproof of Lemma 4.10**: `calHIndexed 2 f z r ≤ 1` fails for
`0 < r ≤ r₂` and `‖z‖ = r`, witnessed by `f(z) = z E₁₁ + z^2 E₂₂` at `z = r = 39 / 100 < r₂`. -/
theorem lemma4_10_false :
    ¬ (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
        [CompleteSpace H] [Nontrivial H] (f : ℂ → (H →L[ℂ] H)),
        IsOpDiskSchur f → f 0 = 0 → (∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ < 1) →
        ∀ r₂ ∈ Set.Ioo (0 : ℝ) 1, 2 * r₂ ^ 3 - r₂ ^ 2 - 5 * r₂ + 2 = 0 →
        ∀ (z : ℂ) (r : ℝ), 0 < r → r ≤ r₂ → ‖z‖ = r → calHIndexed 2 f z r ≤ 1) := by
  intro h
  obtain ⟨r₂, ⟨hr₂_ioo, hr₂_eq⟩, -⟩ := existsUnique_root_lemma4_10
  have hr₂_lt := (root_lemma4_10_bounds hr₂_ioo hr₂_eq).1
  have hle := h H2 (diagMonomial 2) (isOpDiskSchur_diagMonomial (by norm_num))
    (diagMonomial_zero (by norm_num)) (fun w hw ↦ norm_diagMonomial_lt_one (by norm_num) hw)
    r₂ hr₂_ioo hr₂_eq ((39 / 100 : ℝ) : ℂ) (39 / 100) (by norm_num) (by linarith)
    (by rw [norm_real, Real.norm_of_nonneg (by norm_num)])
  rw [calHIndexed_def, norm_diagMonomial (by norm_num)
    (by rw [norm_real, Real.norm_of_nonneg (by norm_num)]; norm_num),
    calH_diagMonomial2, norm_real, Real.norm_of_nonneg (by norm_num)] at hle
  norm_num at hle

end Refutations

end Papers.arxiv_2411_01677
