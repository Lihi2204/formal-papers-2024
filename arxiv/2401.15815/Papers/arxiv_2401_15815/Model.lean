module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Wen Chang, Yingzi XU, "Success
   probability of the $L_0$-regularized box-constrained Babai point and column permutation
   strategies", arXiv:2401.15815 (v1), https://arxiv.org/abs/2401.15815. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import TauCeti.Probability.Distributions.Categorical.Basic
public import TauCeti.Probability.Distributions.Gaussian.Affine

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# $L_0$-Regularized Box-Constrained Integer Least Squares Model and Babai Points

This module formalizes the signal model, $2M$-ary constellation prior, MAP-to-$L_0$-RBILS
equivalence, QR orthogonal reduction, magnitude-tie-breaking constellation rounding, and Babai
detectors (`x^{RB}`, `x^{BB}`, and `x^{OB}`) from Chang and Xu (`arXiv:2401.15815v1`).

## Main declarations

* `constellation`, `constellationEquiv`, `card_constellation`: the symmetric constellation
  `{0} ∪ {±1, ±3, ..., ±(2M - 1)}` of cardinality `2M + 1`.
* `constellationWeight`, `constellationSimplex`, `constellationMeasure`,
  `constellationIntMeasure`, `lambdaStar`: the categorical prior on the constellation, its
  pushforward to `ℤ`, symmetry under negation, and the optimal regularization parameter `λ^*`.
* `l0Norm`, `l0RbilsObj`, `gaussianCondPdf`, `priorVecProb`, `log_map_eq_const_sub_l0RbilsObj`,
  `map_maximizer_iff_l0Rbils_minimizer`: equivalence between MAP estimation and $L_0$-RBILS.
* `noise_qr_multivariateGaussian`, `obs_qr_multivariateGaussian`, `l0RbilsObj_qr_pythagorean`,
  `l0RbilsObj_qr_minimizer_iff`, `exists_qr_l0Rbils_equiv`: orthogonal QR reduction of the model
  and objective function.
* `roundMag`, `roundConstellation`, `babaiCk`, `babaiGk`, `babaiRB`, `babaiBB`, `babaiOB`,
  `babaiRB_coord_optimal`, `babaiRB_eq_round_iff`, `babaiRB_eq_zero_iff_of_round_pos`,
  `babaiRB_zero_eq_babaiBB`: rounding with smaller-magnitude tie breaking and backward-substitution
  Babai points.

## Source correspondence

- `main.tex` (`arXiv:2401.15815v1`):
  - Section 1 (`\eqref{eq:lm}`–`\eqref{eq:lambda}`): `constellation`, `constellationWeight`,
    `constellationWeight_le_zero`, `constellationSimplex`, `constellationIntMeasure`,
    `lambdaStar`, `l0Norm`, `l0RbilsObj`, `gaussianCondPdf`, `priorVecProb`,
    `log_map_eq_const_sub_l0RbilsObj`, `map_maximizer_iff_l0Rbils_minimizer`.
  - Section 1 Notation (`\lfloor \cdot \rceil`, `\lfloor \cdot \rceil_{\mathcal{X}}`):
    `roundMag`, `roundConstellation`, `roundMag_optimal`, `roundConstellation_optimal`.
  - Section 2.1 (`\eqref{eq:qr}`–`\eqref{eq:xkrb}`): `noise_qr_multivariateGaussian`,
    `obs_qr_multivariateGaussian`, `l0RbilsObj_qr_pythagorean`, `l0RbilsObj_qr_minimizer_iff`,
    `exists_qr_l0Rbils_equiv`, `l0RbilsObj_upperTriangular_eq_sum`, `babaiCk`, `babaiGk`,
    `babaiRB`, `babaiBB`, `babaiOB`, `babaiRB_coord_optimal`, `babaiRB_zero_eq_babaiBB`.
  - Section 3 (`\eqref{eq:xksoln}`–`\eqref{eq:ckrange1}`): `babaiRB_eq_round_iff`,
    `babaiRB_eq_zero_iff_of_round_pos`, and the `sub_roundConstellation_*` interval bounds.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal Matrix

namespace Papers.arxiv_2401_15815

/-! ### 1. Constellation set and indexing -/

/-- The symmetric `(2M + 1)`-point integer constellation `{0} ∪ {±1, ±3, ..., ±(2M - 1)}`. -/
def constellation (M : ℕ) : Finset ℤ :=
  insert 0 ((Finset.range M).image (fun j : ℕ ↦ 2 * (j : ℤ) + 1) ∪
    (Finset.range M).image (fun j : ℕ ↦ -(2 * (j : ℤ) + 1)))

/-- Definitional expansion of `constellation`. -/
theorem constellation_def (M : ℕ) :
    constellation M =
      insert 0 ((Finset.range M).image (fun j : ℕ ↦ 2 * (j : ℤ) + 1) ∪
        (Finset.range M).image (fun j : ℕ ↦ -(2 * (j : ℤ) + 1))) := by rfl

/-- `0` always belongs to `constellation M`. -/
@[simp]
theorem zero_mem_constellation (M : ℕ) :
    (0 : ℤ) ∈ constellation M := Finset.mem_insert_self 0 _

/-- The constellation is closed under integer negation. -/
theorem neg_mem_constellation {M : ℕ} {z : ℤ} (hz : z ∈ constellation M) :
    -z ∈ constellation M := by
  simp only [constellation, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_range] at hz ⊢
  rcases hz with rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inr ⟨j, hj, rfl⟩)
  · exact Or.inr (Or.inl ⟨j, hj, by ring⟩)

/-- Membership in `constellation M` is invariant under negation. -/
@[simp, grind =]
theorem neg_mem_constellation_iff (M : ℕ) (z : ℤ) :
    -z ∈ constellation M ↔ z ∈ constellation M :=
  ⟨fun hz ↦ by simpa using neg_mem_constellation hz, neg_mem_constellation⟩

/-- An integer belongs to `constellation M` iff it is `0` or an odd integer with `|z| ≤ 2M - 1`. -/
theorem mem_constellation_iff (M : ℕ) (z : ℤ) :
    z ∈ constellation M ↔ z = 0 ∨ (Odd z ∧ |z| ≤ 2 * (M : ℤ) - 1) := by
  simp only [constellation, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_range]
  constructor
  · rintro (rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨⟨j, by ring⟩, ?_⟩; rw [abs_of_nonneg (by omega)]; omega
    · refine Or.inr ⟨⟨-(j : ℤ) - 1, by ring⟩, ?_⟩; rw [abs_neg, abs_of_nonneg (by omega)]; omega
  · rintro (rfl | ⟨⟨k, rfl⟩, hk⟩)
    · exact Or.inl rfl
    · by_cases hk0 : 0 ≤ k
      · refine Or.inr (Or.inl ⟨k.toNat, ?_, ?_⟩)
        · rw [abs_of_nonneg (by omega)] at hk; omega
        · rw [Int.toNat_of_nonneg hk0]
      · refine Or.inr (Or.inr ⟨(-k - 1).toNat, ?_, ?_⟩)
        · rw [abs_of_neg (by omega)] at hk; omega
        · rw [Int.toNat_of_nonneg (by omega)]; ring

/-- Every element of `constellation M` has absolute value at most `2M - 1` when `1 ≤ M`. -/
theorem abs_le_of_mem_constellation {M : ℕ} (hM : 1 ≤ M) {z : ℤ} (hz : z ∈ constellation M) :
    |z| ≤ 2 * (M : ℤ) - 1 := by
  rcases (mem_constellation_iff M z).mp hz with rfl | ⟨-, h⟩; exacts [by simp; omega, h]

/-- The constellation `constellation M` has exact cardinality `2M + 1`. -/
@[simp, grind =]
theorem card_constellation (M : ℕ) : (constellation M).card = 2 * M + 1 := by
  let posImg := (Finset.range M).image (fun j : ℕ ↦ 2 * (j : ℤ) + 1)
  let negImg := (Finset.range M).image (fun j : ℕ ↦ -(2 * (j : ℤ) + 1))
  have h0 : (0 : ℤ) ∉ posImg ∪ negImg := by
    simp only [posImg, negImg, Finset.mem_union, Finset.mem_image, Finset.mem_range, not_or]
    exact ⟨fun ⟨_, _, hj⟩ ↦ by omega, fun ⟨_, _, hj⟩ ↦ by omega⟩
  have hdisj : Disjoint posImg negImg := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    simp only [posImg, negImg, Finset.mem_image, Finset.mem_range] at hz1 hz2
    obtain ⟨_, _, rfl⟩ := hz1; obtain ⟨_, _, h⟩ := hz2; omega
  rw [constellation_def, Finset.card_insert_of_notMem h0, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h ↦ by omega),
    Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Finset.card_range]; omega

private lemma constellation_nonzero_pos_M {M : ℕ} {z : ℤ} (hz : z ∈ constellation M)
    (hz0 : z ≠ 0) : 1 ≤ M := by
  rcases (mem_constellation_iff M z).mp hz with rfl | ⟨_, hle⟩
  · exact absurd rfl hz0
  · have : 0 ≤ |z| := abs_nonneg z; omega

/-- Explicit bijection `Fin (2M + 1) ≃ constellation M` mapping `0 ↦ 0`, `1 + j ↦ 2j + 1`, and
`M + 1 + j ↦ -(2j + 1)`. -/
def constellationEquiv (M : ℕ) : Fin (2 * M + 1) ≃ constellation M where
  toFun k :=
    if hk0 : k.val = 0 then ⟨0, zero_mem_constellation M⟩
    else if hkM : k.val ≤ M then
      ⟨2 * ((k.val - 1 : ℕ) : ℤ) + 1, by
        rw [constellation_def]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))))⟩
    else
      ⟨-(2 * ((k.val - (M + 1) : ℕ) : ℤ) + 1), by
        rw [constellation_def]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))))⟩
  invFun z :=
    if hz0 : z.1 = 0 then ⟨0, by omega⟩
    else if hzpos : 0 < z.1 then
      ⟨1 + ((z.1 - 1) / 2).toNat, by
        have hle := abs_le_of_mem_constellation (constellation_nonzero_pos_M z.2 hz0) z.2
        rw [abs_of_pos hzpos] at hle; omega⟩
    else
      ⟨M + 1 + ((-z.1 - 1) / 2).toNat, by
        have hle := abs_le_of_mem_constellation (constellation_nonzero_pos_M z.2 hz0) z.2
        rw [abs_of_neg (lt_of_le_of_ne (le_of_not_gt hzpos) hz0)] at hle; omega⟩
  left_inv k := by
    ext; dsimp only
    by_cases hk0 : k.val = 0; · simp only [hk0, ↓reduceDIte]
    · by_cases hkM : k.val ≤ M
      · have hne : (2 * ((k.val - 1 : ℕ) : ℤ) + 1) ≠ 0 := by omega
        have hpos : (0 : ℤ) < 2 * ((k.val - 1 : ℕ) : ℤ) + 1 := by omega
        simp only [hk0, hkM, hne, hpos, ↓reduceDIte]; omega
      · have hne : (-(2 * ((k.val - (M + 1) : ℕ) : ℤ) + 1)) ≠ 0 := by omega
        have hneg : ¬ ((0 : ℤ) < -(2 * ((k.val - (M + 1) : ℕ) : ℤ) + 1)) := by omega
        simp only [hk0, hkM, hne, hneg, ↓reduceDIte]; omega
  right_inv z := by
    ext; dsimp only
    rcases (mem_constellation_iff M z.1).mp z.2 with hz0 | ⟨⟨r, hr⟩, hle⟩
    · simp only [hz0, ↓reduceDIte]
    · have hz0 : z.1 ≠ 0 := by omega
      by_cases hzpos : 0 < z.1
      · rw [abs_of_pos hzpos] at hle
        have hne : 1 + ((z.1 - 1) / 2).toNat ≠ 0 := by omega
        have hleM : 1 + ((z.1 - 1) / 2).toNat ≤ M := by omega
        simp only [hz0, hzpos, hne, hleM, ↓reduceDIte]; omega
      · rw [abs_of_neg (lt_of_le_of_ne (le_of_not_gt hzpos) hz0)] at hle
        have hne : M + 1 + ((-z.1 - 1) / 2).toNat ≠ 0 := by omega
        have hgtM : ¬ (M + 1 + ((-z.1 - 1) / 2).toNat ≤ M) := by omega
        simp only [hz0, hzpos, hne, hgtM, ↓reduceDIte]; omega

/-- `constellationEquiv M` maps `0` to `0`. -/
@[simp]
theorem constellationEquiv_zero (M : ℕ) :
    (constellationEquiv M 0 : ℤ) = 0 := by simp [constellationEquiv]

/-- `constellationEquiv M` maps `1 + j` to `2j + 1` for `j : Fin M`. -/
theorem constellationEquiv_pos {M : ℕ} (j : Fin M) :
    (constellationEquiv M ⟨1 + j.val, by omega⟩ : ℤ) = 2 * (j.val : ℤ) + 1 := by
  simp [constellationEquiv, show 1 + j.val ≤ M by omega]

/-- `constellationEquiv M` maps `M + 1 + j` to `-(2j + 1)` for `j : Fin M`. -/
theorem constellationEquiv_neg {M : ℕ} (j : Fin M) :
    (constellationEquiv M ⟨M + 1 + j.val, by omega⟩ : ℤ) = -(2 * (j.val : ℤ) + 1) := by
  simp [constellationEquiv, show ¬ (M + 1 + j.val ≤ M) by omega]

/-- The inverse of `constellationEquiv M` maps `0` to `0`. -/
@[simp]
theorem constellationEquiv_symm_zero (M : ℕ) :
    (constellationEquiv M).symm ⟨0, zero_mem_constellation M⟩ = 0 := by
  ext; simp [constellationEquiv]

/-! ### 2. Prior distribution and optimal regularization parameter -/

/-- Prior weight assigned to `z ∈ ℤ`: `1 - p` at `0` and `p / (2M)` away from `0`. -/
noncomputable def constellationWeight (M : ℕ) (p : ℝ) (z : ℤ) : ℝ :=
  if z = 0 then 1 - p else p / (2 * (M : ℝ))

/-- Definitional expansion of `constellationWeight`. -/
theorem constellationWeight_def (M : ℕ) (p : ℝ) (z : ℤ) :
    constellationWeight M p z = if z = 0 then 1 - p else p / (2 * (M : ℝ)) := by rfl

/-- At `0`, the prior weight equals `1 - p`. -/
@[simp, grind =]
theorem constellationWeight_zero (M : ℕ) (p : ℝ) :
    constellationWeight M p 0 = 1 - p := by simp [constellationWeight]

/-- Away from `0`, the prior weight equals `p / (2M)`. -/
@[simp, grind =]
theorem constellationWeight_of_ne_zero (M : ℕ) (p : ℝ) {z : ℤ} (hz : z ≠ 0) :
    constellationWeight M p z = p / (2 * (M : ℝ)) := by simp [constellationWeight, hz]

/-- The prior weight is invariant under negation. -/
@[simp, grind =]
theorem constellationWeight_neg (M : ℕ) (p : ℝ) (z : ℤ) :
    constellationWeight M p (-z) = constellationWeight M p z := by
  by_cases hz : z = 0 <;> simp [constellationWeight, hz]

/-- Equivalence between `p / (2M) ≤ 1 - p` and `p ≤ 2M / (2M + 1)` for `1 ≤ M`. -/
theorem div_two_mul_le_one_sub_iff {M : ℕ} (hM : 1 ≤ M) (p : ℝ) :
    p / (2 * (M : ℝ)) ≤ 1 - p ↔ p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1) := by
  have h2M : (0 : ℝ) < 2 * (M : ℝ) := by positivity
  have h2M1 : (0 : ℝ) < 2 * (M : ℝ) + 1 := by positivity
  rw [div_le_iff₀ h2M, le_div_iff₀ h2M1]; constructor <;> intro h <;> linarith

/-- Under `p ≤ 2M / (2M + 1)`, every constellation weight is at most the weight at `0`. -/
theorem constellationWeight_le_zero {M : ℕ} {p : ℝ} (hM : 1 ≤ M)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (z : ℤ) :
    constellationWeight M p z ≤ constellationWeight M p 0 := by
  by_cases hz : z = 0
  · subst hz; exact le_rfl
  · simp only [constellationWeight_of_ne_zero M p hz, constellationWeight_zero]
    exact (div_two_mul_le_one_sub_iff hM p).mpr hpM

/-- When `1 ≤ M`, `0 < p`, and `p ≤ 2M / (2M + 1)`, every prior weight is strictly positive. -/
theorem constellationWeight_pos {M : ℕ} {p : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (z : ℤ) : 0 < constellationWeight M p z := by
  have hne : (0 : ℝ) < p / (2 * (M : ℝ)) := div_pos hp0 (by positivity)
  by_cases hz : z = 0
  · subst hz; rw [constellationWeight_zero]
    exact lt_of_lt_of_le hne ((div_two_mul_le_one_sub_iff hM p).mpr hpM)
  · rw [constellationWeight_of_ne_zero M p hz]; exact hne

/-- The prior probability vector on `constellation M` as a point in `Convexity.StdSimplex`. -/
noncomputable def constellationSimplex (M : ℕ) (p : ℝ) (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) :
    Convexity.StdSimplex NNReal (constellation M) where
  weights := Finsupp.equivFunOnFinite.symm fun z : constellation M ↦
    Real.toNNReal (constellationWeight M p z.1)
  nonneg _ := bot_le
  total := by
    classical
    rw [Finsupp.sum_fintype _ _ (by simp)]; simp only [Finsupp.coe_equivFunOnFinite_symm]
    apply NNReal.coe_injective; push_cast
    have hpos : ∀ z : constellation M,
        (Real.toNNReal (constellationWeight M p z.1) : ℝ) = constellationWeight M p z.1 :=
      fun z ↦ Real.coe_toNNReal _ (constellationWeight_pos hM hp0 hpM z.1).le
    simp_rw [hpos]; rw [Finset.sum_coe_sort (constellation M) (fun z ↦ constellationWeight M p z)]
    have h0 := zero_mem_constellation M
    rw [← Finset.add_sum_erase (constellation M) (fun z ↦ constellationWeight M p z) h0,
      constellationWeight_zero]
    have herase : ∑ z ∈ (constellation M).erase 0, constellationWeight M p z =
        ∑ _z ∈ (constellation M).erase 0, (p / (2 * (M : ℝ))) :=
      Finset.sum_congr rfl fun z hz ↦
        constellationWeight_of_ne_zero M p (Finset.ne_of_mem_erase hz)
    rw [herase, Finset.sum_const, Finset.card_erase_of_mem h0, card_constellation,
      show (2 * M + 1 - 1 : ℕ) = 2 * M by omega, nsmul_eq_mul]
    push_cast; have hMne : (2 * (M : ℝ)) ≠ 0 := by positivity
    field_simp [hMne]; ring

/-- The simplex weights of `constellationSimplex` cast to `ℝ` equal `constellationWeight`. -/
@[simp, grind =]
theorem constellationSimplex_weights_apply {M : ℕ} {p : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (z : constellation M) :
    ((constellationSimplex M p hM hp0 hpM).weights z : ℝ) = constellationWeight M p z.1 := by
  change ((Real.toNNReal (constellationWeight M p z.1) : NNReal) : ℝ) = _
  exact Real.coe_toNNReal _ (constellationWeight_pos hM hp0 hpM z.1).le

/-- Categorical probability measure on the subtype `constellation M`. -/
noncomputable def constellationMeasure (M : ℕ) (p : ℝ) (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) : Measure (constellation M) :=
  TauCeti.Probability.categoricalMeasure (constellationSimplex M p hM hp0 hpM)

/-- Definitional expansion of `constellationMeasure`. -/
theorem constellationMeasure_def (M : ℕ) (p : ℝ) (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) :
    constellationMeasure M p hM hp0 hpM =
      TauCeti.Probability.categoricalMeasure (constellationSimplex M p hM hp0 hpM) := by rfl

/-- `constellationMeasure` is a probability measure. -/
instance isProbabilityMeasure_constellationMeasure (M : ℕ) (p : ℝ) (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) :
    IsProbabilityMeasure (constellationMeasure M p hM hp0 hpM) :=
  TauCeti.Probability.isProbabilityMeasure_categoricalMeasure _

/-- Pushforward of the constellation categorical measure onto `ℤ`. -/
noncomputable def constellationIntMeasure (M : ℕ) (p : ℝ) (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) : Measure ℤ :=
  (constellationMeasure M p hM hp0 hpM).map Subtype.val

/-- Definitional expansion of `constellationIntMeasure`. -/
theorem constellationIntMeasure_def (M : ℕ) (p : ℝ) (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) :
    constellationIntMeasure M p hM hp0 hpM =
      (constellationMeasure M p hM hp0 hpM).map Subtype.val := by rfl

/-- `constellationIntMeasure` is a probability measure on `ℤ`. -/
instance isProbabilityMeasure_constellationIntMeasure (M : ℕ) (p : ℝ) (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) :
    IsProbabilityMeasure (constellationIntMeasure M p hM hp0 hpM) := by
  rw [constellationIntMeasure_def]; infer_instance

/-- Singleton real probability mass under `constellationIntMeasure`. -/
@[simp]
theorem constellationIntMeasure_real_singleton (M : ℕ) (p : ℝ) (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (z : ℤ) :
    (constellationIntMeasure M p hM hp0 hpM).real {z} =
      if z ∈ constellation M then constellationWeight M p z else 0 := by
  rw [constellationIntMeasure_def, map_measureReal_apply measurable_subtype_coe
    (measurableSet_singleton z)]
  split_ifs with hz
  · have hpre : (Subtype.val : constellation M → ℤ) ⁻¹' {z} = {⟨z, hz⟩} := by
      ext w; simp [Subtype.ext_iff]
    rw [hpre, constellationMeasure_def, TauCeti.Probability.categoricalMeasure_real_singleton,
      constellationSimplex_weights_apply]
  · have hpre : (Subtype.val : constellation M → ℤ) ⁻¹' {z} = ∅ := by
      ext w; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
        iff_false]
      exact fun hw ↦ hz (hw ▸ w.2)
    simp [hpre]

/-- Singleton real mass at a constellation point `z ∈ constellation M`. -/
theorem constellationIntMeasure_real_singleton_of_mem {M : ℕ} {p : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) {z : ℤ} (hz : z ∈ constellation M) :
    (constellationIntMeasure M p hM hp0 hpM).real {z} = constellationWeight M p z := by simp [hz]

/-- Singleton real mass vanishes outside `constellation M`. -/
theorem constellationIntMeasure_real_singleton_of_notMem {M : ℕ} {p : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) {z : ℤ} (hz : z ∉ constellation M) :
    (constellationIntMeasure M p hM hp0 hpM).real {z} = 0 := by simp [hz]

/-- Total real mass of `constellationIntMeasure` equals `1`. -/
theorem constellationIntMeasure_real_univ (M : ℕ) (p : ℝ) (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) :
    (constellationIntMeasure M p hM hp0 hpM).real Set.univ = 1 := probReal_univ

/-- Symmetry of the constellation prior law under negation. -/
theorem constellationIntMeasure_map_neg (M : ℕ) (p : ℝ) (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) :
    (constellationIntMeasure M p hM hp0 hpM).map Neg.neg =
      constellationIntMeasure M p hM hp0 hpM := by
  have hmeas : Measurable (Neg.neg : ℤ → ℤ) := measurable_of_countable _
  apply Measure.ext_of_singleton; intro z
  rw [Measure.map_apply hmeas (measurableSet_singleton z),
    show (Neg.neg : ℤ → ℤ) ⁻¹' {z} = {-z} by ext w; simp]
  have hreal : (constellationIntMeasure M p hM hp0 hpM).real {-z} =
      (constellationIntMeasure M p hM hp0 hpM).real {z} := by simp
  rw [measureReal_def, measureReal_def] at hreal
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal

/-- Optimal regularization parameter `λ^* = σ^2 log((1 - p) / (p / (2M)))`. -/
noncomputable def lambdaStar (M : ℕ) (p σ : ℝ) : ℝ :=
  σ ^ 2 * Real.log ((1 - p) / (p / (2 * (M : ℝ))))

/-- Definitional expansion of `lambdaStar`. -/
theorem lambdaStar_def (M : ℕ) (p σ : ℝ) :
    lambdaStar M p σ = σ ^ 2 * Real.log ((1 - p) / (p / (2 * (M : ℝ)))) := by rfl

private lemma ratio_pos_and_ge_one {M : ℕ} {p : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) :
    0 < p / (2 * (M : ℝ)) ∧ p / (2 * (M : ℝ)) ≤ 1 - p ∧ 1 ≤ (1 - p) / (p / (2 * (M : ℝ))) := by
  have hne : 0 < p / (2 * (M : ℝ)) := div_pos hp0 (by positivity)
  have hle : p / (2 * (M : ℝ)) ≤ 1 - p := (div_two_mul_le_one_sub_iff hM p).mpr hpM
  exact ⟨hne, hle, (one_le_div hne).mpr hle⟩

/-- Under `1 ≤ M`, `0 < p`, and `p ≤ 2M / (2M + 1)`, `λ^* ≥ 0`. -/
theorem lambdaStar_nonneg {M : ℕ} {p : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (σ : ℝ) : 0 ≤ lambdaStar M p σ :=
  mul_nonneg (sq_nonneg σ) (Real.log_nonneg (ratio_pos_and_ge_one hM hp0 hpM).2.2)

/-- For `0 < σ`, `λ^* > 0` iff `p < 2M / (2M + 1)`. -/
theorem lambdaStar_pos_iff {M : ℕ} {p σ : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hσ : 0 < σ) :
    0 < lambdaStar M p σ ↔ p < 2 * (M : ℝ) / (2 * (M : ℝ) + 1) := by
  obtain ⟨hne, _, hratio⟩ := ratio_pos_and_ge_one hM hp0 hpM
  have h2M : (0 : ℝ) < 2 * (M : ℝ) := by positivity
  have h2M1 : (0 : ℝ) < 2 * (M : ℝ) + 1 := by positivity
  rw [lambdaStar_def, mul_pos_iff_of_pos_left (sq_pos_of_pos hσ),
    Real.log_pos_iff (zero_le_one.trans hratio), one_lt_div hne, div_lt_iff₀ h2M, lt_div_iff₀ h2M1]
  constructor <;> intro h <;> linarith

/-- For `0 < σ`, `λ^* = 0` iff `p = 2M / (2M + 1)`. -/
theorem lambdaStar_eq_zero_iff {M : ℕ} {p σ : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hσ : 0 < σ) :
    lambdaStar M p σ = 0 ↔ p = 2 * (M : ℝ) / (2 * (M : ℝ) + 1) := by
  have hle := lambdaStar_nonneg hM hp0 hpM σ
  have hpos := lambdaStar_pos_iff hM hp0 hpM hσ
  constructor
  · intro h0; exact le_antisymm hpM (not_lt.mp fun hlt ↦ (hpos.mpr hlt).ne' h0)
  · intro heq; exact le_antisymm (not_lt.mp fun hlt ↦ (hpos.mp hlt).ne heq) hle

/-- Dividing `λ^*` by `σ^2 ≠ 0` recovers `log((1 - p) / (p / (2M)))`. -/
theorem lambdaStar_div_sigma_sq {M : ℕ} (p : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    lambdaStar M p σ / σ ^ 2 = Real.log ((1 - p) / (p / (2 * (M : ℝ)))) := by
  rw [lambdaStar_def, mul_div_cancel_left₀ _ (pow_ne_zero 2 hσ)]

/-! ### 3. MAP estimation and $L_0$-RBILS equivalence -/

/-- The `L_0` pseudo-norm of an integer vector `x : Fin n → ℤ`: number of nonzero coordinates. -/
def l0Norm {n : ℕ} (x : Fin n → ℤ) : ℕ := (Finset.univ.filter (fun k ↦ x k ≠ 0)).card

/-- Definitional expansion of `l0Norm`. -/
theorem l0Norm_def {n : ℕ} (x : Fin n → ℤ) :
    l0Norm x = (Finset.univ.filter (fun k ↦ x k ≠ 0)).card := by rfl

/-- The `L_0` pseudo-norm of the zero vector is `0`. -/
@[simp, grind =]
theorem l0Norm_zero {n : ℕ} : l0Norm (0 : Fin n → ℤ) = 0 := by simp [l0Norm]

/-- The `L_0` pseudo-norm is invariant under negation. -/
@[simp, grind =]
theorem l0Norm_neg {n : ℕ} (x : Fin n → ℤ) : l0Norm (-x) = l0Norm x := by simp [l0Norm]

/-- The `L_0` pseudo-norm is bounded above by the ambient dimension `n`. -/
theorem l0Norm_le {n : ℕ} (x : Fin n → ℤ) : l0Norm x ≤ n := by
  simpa [l0Norm] using Finset.card_filter_le Finset.univ (fun k ↦ x k ≠ 0)

/-- Indicator-sum representation of `(l0Norm x : ℝ)`. -/
theorem l0Norm_cast_eq_sum {n : ℕ} (x : Fin n → ℤ) :
    (l0Norm x : ℝ) = ∑ k : Fin n, if x k = 0 then (0 : ℝ) else 1 := by
  rw [l0Norm_def, Finset.card_filter]; push_cast
  refine Finset.sum_congr rfl fun k _ ↦ ?_; by_cases hx : x k = 0 <;> simp [hx]

/-- Objective function `(1 / 2) ‖y - A x‖^2 + λ ‖x‖_0` of the $L_0$-RBILS problem. -/
noncomputable def l0RbilsObj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (lam : ℝ) (x : Fin n → ℤ) : ℝ :=
  (1 / 2) * ‖y - A.toEuclideanLin (WithLp.toLp 2 (fun k ↦ (x k : ℝ)))‖ ^ 2 + lam * (l0Norm x : ℝ)

/-- Definitional expansion of `l0RbilsObj`. -/
theorem l0RbilsObj_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (lam : ℝ) (x : Fin n → ℤ) :
    l0RbilsObj A y lam x =
      (1 / 2) * ‖y - A.toEuclideanLin (WithLp.toLp 2 (fun k ↦ (x k : ℝ)))‖ ^ 2 +
        lam * (l0Norm x : ℝ) := by rfl

/-- Conditional Gaussian likelihood density `φ(y | x^* = x)` under `y = A x^* + v`,
`v ~ N(0, σ^2 I)`. -/
noncomputable def gaussianCondPdf {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (x : Fin n → ℤ) : ℝ :=
  (2 * Real.pi * σ ^ 2) ^ (-(m : ℝ) / 2) *
    Real.exp (-(1 / (2 * σ ^ 2)) * ‖y - A.toEuclideanLin (WithLp.toLp 2 (fun k ↦ (x k : ℝ)))‖ ^ 2)

/-- Definitional expansion of `gaussianCondPdf`. -/
theorem gaussianCondPdf_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (x : Fin n → ℤ) :
    gaussianCondPdf A σ y x =
      (2 * Real.pi * σ ^ 2) ^ (-(m : ℝ) / 2) *
        Real.exp (-(1 / (2 * σ ^ 2)) *
          ‖y - A.toEuclideanLin (WithLp.toLp 2 (fun k ↦ (x k : ℝ)))‖ ^ 2) := by rfl

/-- For `0 < σ`, `gaussianCondPdf` is strictly positive everywhere. -/
theorem gaussianCondPdf_pos {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {σ : ℝ} (hσ : 0 < σ)
    (y : EuclideanSpace ℝ (Fin m)) (x : Fin n → ℤ) : 0 < gaussianCondPdf A σ y x :=
  mul_pos (Real.rpow_pos_of_pos (mul_pos (mul_pos two_pos Real.pi_pos) (sq_pos_of_pos hσ)) _)
    (Real.exp_pos _)

/-- Product prior weight `∏ k, constellationWeight M p (x k)` on integer vectors. -/
noncomputable def priorVecProb {n : ℕ} (M : ℕ) (p : ℝ) (x : Fin n → ℤ) : ℝ :=
  ∏ k : Fin n, constellationWeight M p (x k)

/-- Definitional expansion of `priorVecProb`. -/
theorem priorVecProb_def {n : ℕ} (M : ℕ) (p : ℝ) (x : Fin n → ℤ) :
    priorVecProb M p x = ∏ k : Fin n, constellationWeight M p (x k) := by rfl

/-- When `1 ≤ M`, `0 < p`, and `p ≤ 2M / (2M + 1)`, `priorVecProb` is strictly positive. -/
theorem priorVecProb_pos {n M : ℕ} {p : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (x : Fin n → ℤ) : 0 < priorVecProb M p x :=
  Finset.prod_pos fun k _ ↦ constellationWeight_pos hM hp0 hpM (x k)

/-- On vectors with entries in `constellation M`, the product of singleton masses under
`constellationIntMeasure` agrees with `priorVecProb`. -/
theorem prod_constellationIntMeasure_real_singleton {n M : ℕ} {p : ℝ} (hM : 1 ≤ M)
    (hp0 : 0 < p) (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) {x : Fin n → ℤ}
    (hx : ∀ k, x k ∈ constellation M) :
    (∏ k : Fin n, (constellationIntMeasure M p hM hp0 hpM).real {x k}) = priorVecProb M p x :=
  Finset.prod_congr rfl fun k _ ↦ constellationIntMeasure_real_singleton_of_mem hM hp0 hpM (hx k)

/-- Exact identity relating `log(φ(y | x) prior(x))` to an `x`-independent constant minus
`l0RbilsObj A y (lambdaStar M p σ) x / σ^2`. -/
theorem log_map_eq_const_sub_l0RbilsObj {m n M : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {p σ : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hσ : 0 < σ) (x : Fin n → ℤ) :
    Real.log (gaussianCondPdf A σ y x * priorVecProb M p x) =
      -(m : ℝ) / 2 * Real.log (2 * Real.pi * σ ^ 2) + (n : ℝ) * Real.log (1 - p) -
        l0RbilsObj A y (lambdaStar M p σ) x / σ ^ 2 := by
  obtain ⟨hlow, hle, _⟩ := ratio_pos_and_ge_one hM hp0 hpM
  have h1p : 0 < 1 - p := lt_of_lt_of_le hlow hle
  have hbase : 0 < 2 * Real.pi * σ ^ 2 := mul_pos (mul_pos two_pos Real.pi_pos) (sq_pos_of_pos hσ)
  rw [Real.log_mul (gaussianCondPdf_pos A hσ y x).ne' (priorVecProb_pos hM hp0 hpM x).ne',
    gaussianCondPdf_def, Real.log_mul (Real.rpow_pos_of_pos hbase _).ne' (Real.exp_pos _).ne',
    Real.log_rpow hbase, Real.log_exp, priorVecProb_def,
    Real.log_prod (fun k _ ↦ (constellationWeight_pos hM hp0 hpM (x k)).ne')]
  have hsum : ∑ k : Fin n, Real.log (constellationWeight M p (x k)) =
      (n : ℝ) * Real.log (1 - p) - (l0Norm x : ℝ) * (lambdaStar M p σ / σ ^ 2) := by
    rw [lambdaStar_div_sigma_sq p hσ.ne', l0Norm_cast_eq_sum, Finset.sum_mul,
      show (n : ℝ) * Real.log (1 - p) = ∑ _k : Fin n, Real.log (1 - p) by simp,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hxk : x k = 0
    · simp [hxk]
    · simp only [constellationWeight_of_ne_zero M p hxk, hxk, ↓reduceIte, one_mul]
      rw [Real.log_div h1p.ne' hlow.ne']; ring
  rw [hsum, l0RbilsObj_def]; have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'; field_simp [hσ2]; ring

/-- Exact log-posterior identity using `constellationIntMeasure` on `constellation M`. -/
theorem log_map_measure_eq_const_sub_l0RbilsObj {m n M : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {p σ : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hσ : 0 < σ) {x : Fin n → ℤ}
    (hx : ∀ k, x k ∈ constellation M) :
    Real.log (gaussianCondPdf A σ y x *
        ∏ k : Fin n, (constellationIntMeasure M p hM hp0 hpM).real {x k}) =
      -(m : ℝ) / 2 * Real.log (2 * Real.pi * σ ^ 2) + (n : ℝ) * Real.log (1 - p) -
        l0RbilsObj A y (lambdaStar M p σ) x / σ ^ 2 := by
  rw [prod_constellationIntMeasure_real_singleton hM hp0 hpM hx]
  exact log_map_eq_const_sub_l0RbilsObj A y hM hp0 hpM hσ x

/-- Equivalence between maximizing the MAP objective and minimizing `l0RbilsObj` with
regularization parameter `lambdaStar M p σ`. -/
theorem map_maximizer_iff_l0Rbils_minimizer {m n M : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {p σ : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hσ : 0 < σ) (x x' : Fin n → ℤ) :
    Real.log (gaussianCondPdf A σ y x' * priorVecProb M p x') ≤
        Real.log (gaussianCondPdf A σ y x * priorVecProb M p x) ↔
      l0RbilsObj A y (lambdaStar M p σ) x ≤ l0RbilsObj A y (lambdaStar M p σ) x' := by
  rw [log_map_eq_const_sub_l0RbilsObj A y hM hp0 hpM hσ x',
    log_map_eq_const_sub_l0RbilsObj A y hM hp0 hpM hσ x]
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  constructor <;> intro h
  · exact (div_le_div_iff_of_pos_right hσ2).mp (by linarith)
  · have := (div_le_div_iff_of_pos_right hσ2).mpr h; linarith

/-- Constrained MAP maximizers over `constellation M` coincide with $L_0$-RBILS minimizers over
`constellation M`. -/
theorem map_measure_maximizer_iff_l0Rbils_minimizer {m n M : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {p σ : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hσ : 0 < σ) {x : Fin n → ℤ}
    (hx : ∀ k, x k ∈ constellation M) :
    (∀ x' : Fin n → ℤ, (∀ k, x' k ∈ constellation M) →
      Real.log (gaussianCondPdf A σ y x' *
          ∏ k : Fin n, (constellationIntMeasure M p hM hp0 hpM).real {x' k}) ≤
        Real.log (gaussianCondPdf A σ y x *
          ∏ k : Fin n, (constellationIntMeasure M p hM hp0 hpM).real {x k})) ↔
      (∀ x' : Fin n → ℤ, (∀ k, x' k ∈ constellation M) →
        l0RbilsObj A y (lambdaStar M p σ) x ≤ l0RbilsObj A y (lambdaStar M p σ) x') := by
  refine forall₂_congr fun x' hx' ↦ ?_
  rw [prod_constellationIntMeasure_real_singleton hM hp0 hpM hx',
    prod_constellationIntMeasure_real_singleton hM hp0 hpM hx]
  exact map_maximizer_iff_l0Rbils_minimizer A y hM hp0 hpM hσ x x'

/-! ### 4. QR reduction equivalence and Gaussian noise transformation -/

private lemma isUnitaryCols_real_transpose_mul_self {m n : ℕ} {Q₁ : Matrix (Fin m) (Fin n) ℝ}
    (hQ₁ : Q₁.IsUnitaryCols) : Q₁ᵀ * Q₁ = 1 := by
  simpa only [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial] using hQ₁

/-- Left-multiplying isotropic Gaussian noise `v ~ N(0, σ^2 I_m)` by `Q₁ᵀ` (`Q₁.IsUnitaryCols`)
yields `N(0, σ^2 I_n)`. -/
theorem noise_qr_multivariateGaussian {m n : ℕ} {Q₁ : Matrix (Fin m) (Fin n) ℝ}
    (hQ₁ : Q₁.IsUnitaryCols) (σ : ℝ) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin m))
        (σ ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ))).map Q₁ᵀ.toEuclideanLin =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  have hS : (σ ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ)
  have hcov : Q₁ᵀ * (σ ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ)) * (Q₁ᵀ)ᵀ =
      σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.transpose_transpose,
      isUnitaryCols_real_transpose_mul_self hQ₁]
  have hmap : (Q₁ᵀ.toEuclideanLin : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) =
      fun x ↦ Q₁ᵀ.toEuclideanLin x + 0 := by funext x; simp
  rw [hmap, TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin m)) hS Q₁ᵀ 0, map_zero, add_zero, hcov]

/-- Applying `Q₁ᵀ` to `y ~ N(A x, σ^2 I_m)` with `A = Q₁ R` transforms the law to
`N(R x, σ^2 I_n)`. -/
theorem obs_qr_multivariateGaussian {m n : ℕ} {A Q₁ : Matrix (Fin m) (Fin n) ℝ}
    {R : Matrix (Fin n) (Fin n) ℝ} (hQ₁ : Q₁.IsUnitaryCols) (hA : A = Q₁ * R)
    (x : Fin n → ℤ) (σ : ℝ) :
    (multivariateGaussian (A.toEuclideanLin (WithLp.toLp 2 (fun k ↦ (x k : ℝ))))
        (σ ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ))).map Q₁ᵀ.toEuclideanLin =
      multivariateGaussian (R.toEuclideanLin (WithLp.toLp 2 (fun k ↦ (x k : ℝ))))
        (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  have hS : (σ ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ)
  have hmean : Q₁ᵀ.toEuclideanLin (A.toEuclideanLin (WithLp.toLp 2 (fun k ↦ (x k : ℝ)))) =
      R.toEuclideanLin (WithLp.toLp 2 (fun k ↦ (x k : ℝ))) := by
    ext i; rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      Matrix.toLpLin_apply, WithLp.ofLp_toLp, hA, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      isUnitaryCols_real_transpose_mul_self hQ₁, Matrix.one_mul]
  have hcov : Q₁ᵀ * (σ ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ)) * (Q₁ᵀ)ᵀ =
      σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.transpose_transpose,
      isUnitaryCols_real_transpose_mul_self hQ₁]
  have hmap : (Q₁ᵀ.toEuclideanLin : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) =
      fun x ↦ Q₁ᵀ.toEuclideanLin x + 0 := by funext x; simp
  rw [hmap, TauCeti.Probability.map_affine_multivariateGaussian
    (A.toEuclideanLin (WithLp.toLp 2 (fun k ↦ (x k : ℝ)))) hS Q₁ᵀ 0, add_zero, hmean, hcov]

private lemma orthogonal_norm_sq_mulVec {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin m) ℝ) (z : EuclideanSpace ℝ (Fin m)) :
    ‖WithLp.toLp 2 (Qᵀ *ᵥ z.ofLp)‖ ^ 2 = ‖z‖ ^ 2 := by
  have hQQt : Q * Qᵀ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.mp hQ
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]
  have hdot : (Qᵀ *ᵥ z.ofLp) ⬝ᵥ (Qᵀ *ᵥ z.ofLp) = z.ofLp ⬝ᵥ z.ofLp := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hQQt,
      Matrix.one_mulVec]
  simpa [dotProduct, sq] using hdot

/-- Pythagorean splitting of `l0RbilsObj A y lam x` under full orthogonal QR factorization
`A = Q₁ * R`, where `Q = [Q₁, Q₂]` is orthogonal. -/
theorem l0RbilsObj_qr_pythagorean {m n : ℕ} (hmn : n ≤ m) (A : Matrix (Fin m) (Fin n) ℝ)
    {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : Q ∈ Matrix.unitaryGroup (Fin m) ℝ)
    {R : Matrix (Fin n) (Fin n) ℝ} (hA : A = Q.submatrix id (Fin.castLE hmn) * R)
    (y : EuclideanSpace ℝ (Fin m)) (lam : ℝ) (x : Fin n → ℤ) :
    l0RbilsObj A y lam x =
      l0RbilsObj R (WithLp.toLp 2 ((Q.submatrix id (Fin.castLE hmn))ᵀ *ᵥ y.ofLp)) lam x +
      (1 / 2) * ‖WithLp.toLp 2
        ((Q.submatrix id (fun j : Fin (m - n) ↦ ⟨n + j.val, by omega⟩))ᵀ *ᵥ y.ofLp)‖ ^ 2 := by
  let Q₁ : Matrix (Fin m) (Fin n) ℝ := Q.submatrix id (Fin.castLE hmn)
  let Q₂ : Matrix (Fin m) (Fin (m - n)) ℝ :=
    Q.submatrix id (fun j : Fin (m - n) ↦ ⟨n + j.val, by omega⟩)
  let xR : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun k ↦ (x k : ℝ))
  let z : EuclideanSpace ℝ (Fin m) := y - A.toEuclideanLin xR
  have hQtQ : Qᵀ * Q = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.mp hQ
  have hQ1tQ1 : Q₁ᵀ * Q₁ = 1 := by
    ext i j; simpa [Q₁, Matrix.mul_apply, Matrix.one_apply, Fin.castLE_inj] using
      congrFun (congrFun hQtQ (Fin.castLE hmn i)) (Fin.castLE hmn j)
  have hQ2tQ1 : Q₂ᵀ * Q₁ = 0 := by
    ext j i
    have hne : (⟨n + j.val, by omega⟩ : Fin m) ≠ Fin.castLE hmn i :=
      fun heq ↦ by have := congrArg Fin.val heq; dsimp at this; omega
    simpa [Q₁, Q₂, Matrix.mul_apply, Matrix.one_apply, hne] using
      congrFun (congrFun hQtQ ⟨n + j.val, by omega⟩) (Fin.castLE hmn i)
  let e : Fin n ⊕ Fin (m - n) ≃ Fin m :=
    { toFun := Sum.elim (Fin.castLE hmn) (fun j ↦ ⟨n + j.val, by omega⟩)
      invFun := fun i ↦
        if hi : i.val < n then Sum.inl ⟨i.val, hi⟩ else Sum.inr ⟨i.val - n, by omega⟩
      left_inv := fun s ↦ by
        rcases s with i | j; exacts [by simp [i.isLt], by simp [show ¬ (n + j.val < n) by omega]]
      right_inv := fun i ↦ by ext; by_cases hi : i.val < n <;> simp [hi]; omega }
  have hz_split : ‖z‖ ^ 2 =
      ‖WithLp.toLp 2 (Q₁ᵀ *ᵥ z.ofLp)‖ ^ 2 + ‖WithLp.toLp 2 (Q₂ᵀ *ᵥ z.ofLp)‖ ^ 2 := by
    rw [← orthogonal_norm_sq_mulVec hQ z, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]
    rw [← Fintype.sum_equiv e (fun s ↦ (Qᵀ *ᵥ z.ofLp) (e s) ^ 2)
      (fun i ↦ (Qᵀ *ᵥ z.ofLp) i ^ 2) (fun _ ↦ rfl), Fintype.sum_sum_type]; congr 1
  have hz_of : z.ofLp = y.ofLp - Q₁ *ᵥ (R *ᵥ xR.ofLp) := by
    ext i; simp [z, Q₁, Matrix.toLpLin_apply, hA, Matrix.mulVec_mulVec]
  have hQ1z : WithLp.toLp 2 (Q₁ᵀ *ᵥ z.ofLp) =
      WithLp.toLp 2 (Q₁ᵀ *ᵥ y.ofLp) - R.toEuclideanLin xR := by
    ext i; rw [WithLp.ofLp_toLp, hz_of, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hQ1tQ1,
      Matrix.one_mulVec]; simp [Matrix.toLpLin_apply]
  have hQ2z : WithLp.toLp 2 (Q₂ᵀ *ᵥ z.ofLp) = WithLp.toLp 2 (Q₂ᵀ *ᵥ y.ofLp) := by
    ext j; rw [WithLp.ofLp_toLp, hz_of, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hQ2tQ1,
      Matrix.zero_mulVec, sub_zero, WithLp.ofLp_toLp]
  rw [l0RbilsObj_def, l0RbilsObj_def, show y - A.toEuclideanLin xR = z from rfl, hz_split,
    hQ1z, hQ2z]; ring

/-- Equivalence of objective comparisons under an orthogonal QR factorization `A = Q₁ * R`. -/
theorem l0RbilsObj_qr_minimizer_iff {m n : ℕ} (hmn : n ≤ m) (A : Matrix (Fin m) (Fin n) ℝ)
    {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : Q ∈ Matrix.unitaryGroup (Fin m) ℝ)
    {R : Matrix (Fin n) (Fin n) ℝ} (hA : A = Q.submatrix id (Fin.castLE hmn) * R)
    (y : EuclideanSpace ℝ (Fin m)) (lam : ℝ) (x x' : Fin n → ℤ) :
    l0RbilsObj A y lam x ≤ l0RbilsObj A y lam x' ↔
      l0RbilsObj R (WithLp.toLp 2 ((Q.submatrix id (Fin.castLE hmn))ᵀ *ᵥ y.ofLp)) lam x ≤
        l0RbilsObj R (WithLp.toLp 2 ((Q.submatrix id (Fin.castLE hmn))ᵀ *ᵥ y.ofLp)) lam x' := by
  rw [l0RbilsObj_qr_pythagorean hmn A hQ hA y lam x,
    l0RbilsObj_qr_pythagorean hmn A hQ hA y lam x']; exact add_le_add_iff_right _

/-- Every matrix `A : Matrix (Fin m) (Fin n) ℝ` with `n ≤ m` admits an orthogonal QR reduction
preserving the $L_0$-RBILS objective ordering, with positive diagonal entries on `R` when `A` has
full column rank. -/
theorem exists_qr_l0Rbils_equiv {m n : ℕ} (hmn : n ≤ m) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (lam : ℝ) :
    ∃ (Q : Matrix (Fin m) (Fin m) ℝ) (R : Matrix (Fin n) (Fin n) ℝ),
      Q ∈ Matrix.unitaryGroup (Fin m) ℝ ∧
      R.IsUpperTriangular ∧
      (∀ k : Fin n, 0 ≤ R k k) ∧
      (A.rank = n → ∀ k : Fin n, 0 < R k k) ∧
      A = Q.submatrix id (Fin.castLE hmn) * R ∧
      ∀ x x' : Fin n → ℤ,
        let yTilde : EuclideanSpace ℝ (Fin n) :=
          WithLp.toLp 2 ((Q.submatrix id (Fin.castLE hmn))ᵀ *ᵥ y.ofLp)
        (l0RbilsObj A y lam x ≤ l0RbilsObj A y lam x' ↔
          l0RbilsObj R yTilde lam x ≤ l0RbilsObj R yTilde lam x') := by
  obtain ⟨Q, hQ, Rfull, hRfull_trap, hRfull_diag, hAfull⟩ := Matrix.exists_qr_factorization A
  have htrap := Matrix.isUpperTrapezoidal_iff.mp hRfull_trap
  let Q₁ : Matrix (Fin m) (Fin n) ℝ := Q.submatrix id (Fin.castLE hmn)
  let R : Matrix (Fin n) (Fin n) ℝ := Rfull.submatrix (Fin.castLE hmn) id
  have hR_tri : R.IsUpperTriangular := fun _ _ hji ↦ htrap _ _ (by simpa using hji)
  have hR_nonneg : ∀ k : Fin n, 0 ≤ R k k := fun k ↦ hRfull_diag (Fin.castLE hmn k) k rfl
  have hA_eq : A = Q₁ * R := by
    rw [hAfull]; ext i j; rw [Matrix.mul_apply, Matrix.mul_apply]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hmn)))]
    · rw [Finset.sum_image fun _ _ _ _ hab ↦ Fin.castLE_injective hmn hab]; rfl
    · intro k _ hk; have hkn : n ≤ (k : ℕ) := by
        by_contra hlt
        exact hk (Finset.mem_image.mpr ⟨⟨k, Nat.lt_of_not_le hlt⟩, Finset.mem_univ _, rfl⟩)
      rw [htrap k j (lt_of_lt_of_le j.isLt hkn), mul_zero]
  refine ⟨Q, R, hQ, hR_tri, hR_nonneg, ?_, hA_eq,
    fun x x' ↦ l0RbilsObj_qr_minimizer_iff hmn A hQ hA_eq y lam x x'⟩
  intro hrank k
  have hR_rank : R.rank = n := by
    have hle1 : A.rank ≤ R.rank := hA_eq ▸ Matrix.rank_mul_le_right Q₁ R
    have hle2 : R.rank ≤ n := by simpa using R.rank_le_card_width
    omega
  have hsurj : R.mulVec.Surjective :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mpr (hR_rank.trans (Fintype.card_fin n).symm)
  have hdet_ne : R.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det R).mp (Matrix.mulVec_surjective_iff_isUnit.mp hsurj)).ne_zero
  rw [Matrix.det_of_isUpperTriangular hR_tri] at hdet_ne
  exact lt_of_le_of_ne (hR_nonneg k)
    ((Finset.prod_ne_zero_iff.mp hdet_ne) k (Finset.mem_univ k)).symm

/-- Coordinatewise sum decomposition of `l0RbilsObj` for an upper-triangular matrix `R`. -/
theorem l0RbilsObj_upperTriangular_eq_sum {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.IsUpperTriangular) (yTilde : EuclideanSpace ℝ (Fin n)) (lam : ℝ) (x : Fin n → ℤ) :
    l0RbilsObj R yTilde lam x =
      ∑ k : Fin n,
        ((1 / 2) * (yTilde.ofLp k - R k k * (x k : ℝ) -
            ∑ j with k < j, R k j * (x j : ℝ)) ^ 2 +
          if x k = 0 then (0 : ℝ) else lam) := by
  rw [l0RbilsObj_def, EuclideanSpace.norm_sq_eq, l0Norm_cast_eq_sum]
  simp only [Real.norm_eq_abs, sq_abs, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hrow : (R.toEuclideanLin (WithLp.toLp 2 (fun j ↦ (x j : ℝ)))).ofLp k =
      R k k * (x k : ℝ) + ∑ j with k < j, R k j * (x j : ℝ) := by
    rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp]; simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ k ≤ j)]
    have hzero : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ k ≤ j), R k j * (x j : ℝ) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [hR (Fin.lt_def.mp (not_le.mp (Finset.mem_filter.mp hj).2)), zero_mul]
    have hsplit : Finset.univ.filter (fun j : Fin n ↦ k ≤ j) =
        insert k (Finset.univ.filter (fun j : Fin n ↦ k < j)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact le_iff_eq_or_lt.trans (or_congr eq_comm Iff.rfl)
    rw [hzero, add_zero, hsplit, Finset.sum_insert (by simp)]
  have hsub : (yTilde - R.toEuclideanLin (WithLp.toLp 2 (fun j ↦ (x j : ℝ)))).ofLp k =
      yTilde.ofLp k - R k k * (x k : ℝ) - ∑ j with k < j, R k j * (x j : ℝ) := by
    rw [PiLp.sub_apply, hrow]; ring
  rw [hsub]; by_cases hxk : x k = 0 <;> simp [hxk]

/-! ### 5. Magnitude-tie-breaking rounding and Babai points -/

/-- Nearest integer to `x : ℝ`, breaking half-integer ties toward smaller magnitude. -/
noncomputable def roundMag (x : ℝ) : ℤ :=
  if 0 ≤ x then (if x - (⌊x⌋ : ℝ) ≤ 1 / 2 then ⌊x⌋ else ⌈x⌉)
  else -if -x - (⌊-x⌋ : ℝ) ≤ 1 / 2 then ⌊-x⌋ else ⌈-x⌉

/-- Definitional expansion of `roundMag`. -/
theorem roundMag_def (x : ℝ) :
    roundMag x = if 0 ≤ x then (if x - (⌊x⌋ : ℝ) ≤ 1 / 2 then ⌊x⌋ else ⌈x⌉)
      else -if -x - (⌊-x⌋ : ℝ) ≤ 1 / 2 then ⌊-x⌋ else ⌈-x⌉ := by rfl

/-- `roundMag 0 = 0`. -/
@[simp]
theorem roundMag_zero : roundMag 0 = 0 := by simp [roundMag]

/-- `roundMag` is an odd function on `ℝ`. -/
@[simp, grind =]
theorem roundMag_neg (x : ℝ) : roundMag (-x) = -roundMag x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [roundMag, show 0 ≤ -x by linarith, not_le.mpr hx]
  · simp
  · simp [roundMag, show ¬ (0 ≤ -x) by linarith, hx.le]

private lemma roundMag_optimal_nonneg {x : ℝ} (hx : 0 ≤ x) (z : ℤ) :
    |x - (roundMag x : ℝ)| ≤ |x - (z : ℝ)| ∧
      (|x - (roundMag x : ℝ)| = |x - (z : ℝ)| → |roundMag x| ≤ |z|) := by
  have hfl := Int.floor_le x; have hsucc := Int.lt_floor_add_one x
  have hfl0 : 0 ≤ ⌊x⌋ := Int.floor_nonneg.mpr hx
  simp only [roundMag, hx, ↓reduceIte]
  split_ifs with hhalf
  · rw [abs_of_nonneg (by linarith)]
    rcases le_or_gt z ⌊x⌋ with hzl | hzg
    · have hz_r : (z : ℝ) ≤ (⌊x⌋ : ℝ) := Int.cast_le.mpr hzl
      rw [abs_of_nonneg (by linarith)]
      refine ⟨by linarith, fun heq ↦ ?_⟩
      have : z = ⌊x⌋ := Int.cast_injective (by linarith : (z : ℝ) = (⌊x⌋ : ℝ))
      subst this; exact le_rfl
    · have hz_r : (⌊x⌋ : ℝ) + 1 ≤ (z : ℝ) := by exact_mod_cast (by omega : ⌊x⌋ + 1 ≤ z)
      rw [abs_of_neg (by linarith)]
      refine ⟨by linarith, fun heq ↦ ?_⟩
      have hz_eq : z = ⌊x⌋ + 1 := by exact_mod_cast (by linarith : (z : ℝ) = (⌊x⌋ : ℝ) + 1)
      subst hz_eq; rw [abs_of_nonneg hfl0, abs_of_nonneg (by omega)]; omega
  · have hlt : (⌊x⌋ : ℝ) < x := lt_of_le_of_ne hfl (fun h ↦ hhalf (by linarith))
    have hceil_eq : ⌈x⌉ = ⌊x⌋ + 1 :=
      le_antisymm (Int.ceil_le.mpr (by push_cast; linarith)) (Int.lt_ceil.mpr hlt)
    rw [hceil_eq, abs_of_neg (by push_cast; linarith)]
    rcases le_or_gt z ⌊x⌋ with hzl | hzg
    · have hz_r : (z : ℝ) ≤ (⌊x⌋ : ℝ) := Int.cast_le.mpr hzl
      rw [abs_of_nonneg (by linarith)]
      have hstrict : -((x - ((⌊x⌋ + 1 : ℤ) : ℝ))) < x - (z : ℝ) := by push_cast; linarith
      exact ⟨hstrict.le, fun heq ↦ absurd heq hstrict.ne⟩
    · have hz_r : (⌊x⌋ : ℝ) + 1 ≤ (z : ℝ) := by exact_mod_cast (by omega : ⌊x⌋ + 1 ≤ z)
      rw [abs_of_neg (by linarith)]
      refine ⟨by push_cast; linarith, fun heq ↦ ?_⟩
      have hz_eq : z = ⌊x⌋ + 1 := by
        push_cast at heq; exact_mod_cast (by linarith : (z : ℝ) = (⌊x⌋ : ℝ) + 1)
      subst hz_eq; exact le_rfl

/-- `roundMag x` minimizes `|x - z|` over `z : ℤ`, breaking ties in favor of smaller `|z|`. -/
theorem roundMag_optimal (x : ℝ) (z : ℤ) :
    |x - (roundMag x : ℝ)| ≤ |x - (z : ℝ)| ∧
      (|x - (roundMag x : ℝ)| = |x - (z : ℝ)| → |roundMag x| ≤ |z|) := by
  rcases le_or_gt 0 x with hx | hx
  · exact roundMag_optimal_nonneg hx z
  · have h := roundMag_optimal_nonneg (x := -x) (by linarith) (-z)
    have e1 : |-x - (roundMag (-x) : ℝ)| = |x - (roundMag x : ℝ)| := by
      rw [roundMag_neg]; push_cast; rw [← abs_neg]; ring_nf
    have e2 : |-x - ((-z : ℤ) : ℝ)| = |x - (z : ℝ)| := by push_cast; rw [← abs_neg]; ring_nf
    rw [e1, e2, roundMag_neg, abs_neg, abs_neg] at h; exact h

/-- Nearest point in `constellation M` to `x : ℝ`, breaking ties toward smaller magnitude. -/
noncomputable def roundConstellation (M : ℕ) (x : ℝ) : ℤ :=
  if 0 ≤ x then
    if M = 0 then 0 else if x ≤ 1 / 2 then 0 else 2 * (min M ⌈x / 2⌉.toNat : ℤ) - 1
  else -if M = 0 then 0 else if -x ≤ 1 / 2 then 0 else 2 * (min M ⌈-x / 2⌉.toNat : ℤ) - 1

/-- Definitional expansion of `roundConstellation`. -/
theorem roundConstellation_def (M : ℕ) (x : ℝ) :
    roundConstellation M x =
      if 0 ≤ x then
        if M = 0 then 0 else if x ≤ 1 / 2 then 0 else 2 * (min M ⌈x / 2⌉.toNat : ℤ) - 1
      else
        -if M = 0 then 0 else if -x ≤ 1 / 2 then 0 else 2 * (min M ⌈-x / 2⌉.toNat : ℤ) - 1 := by
  rfl

/-- `roundConstellation M 0 = 0`. -/
@[simp]
theorem roundConstellation_zero (M : ℕ) : roundConstellation M 0 = 0 := by simp [roundConstellation]

/-- `roundConstellation 0 x = 0`. -/
@[simp]
theorem roundConstellation_zero_left (x : ℝ) :
    roundConstellation 0 x = 0 := by simp [roundConstellation]

/-- `roundConstellation M` is an odd function of `x`. -/
@[simp, grind =]
theorem roundConstellation_neg (M : ℕ) (x : ℝ) :
    roundConstellation M (-x) = -roundConstellation M x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [roundConstellation, show 0 ≤ -x by linarith, not_le.mpr hx]
  · simp
  · simp [roundConstellation, show ¬ (0 ≤ -x) by linarith, hx.le]

private lemma roundConstellation_mem_nonneg {M : ℕ} {x : ℝ} (hx0 : 0 ≤ x) :
    roundConstellation M x ∈ constellation M := by
  rw [roundConstellation_def, ite_eq_left_iff.mpr (fun h ↦ absurd hx0 h)]
  split_ifs with hM hx
  · exact zero_mem_constellation M
  · exact zero_mem_constellation M
  · have hpos : 0 < ⌈x / 2⌉ := Int.ceil_pos.mpr (by linarith)
    have hk_ge : 1 ≤ min M ⌈x / 2⌉.toNat := le_min (Nat.one_le_iff_ne_zero.mpr hM) (by omega)
    have hk_lt : min M ⌈x / 2⌉.toNat - 1 < M := by have := min_le_left M ⌈x / 2⌉.toNat; omega
    have hmem : (2 * ((min M ⌈x / 2⌉.toNat - 1 : ℕ) : ℤ) + 1) ∈ constellation M := by
      rw [constellation_def]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hk_lt)))
    convert hmem using 1; omega

/-- `roundConstellation M x` always lies in `constellation M`. -/
theorem roundConstellation_mem_constellation (M : ℕ) (x : ℝ) :
    roundConstellation M x ∈ constellation M := by
  rcases le_or_gt 0 x with hx | hx
  · exact roundConstellation_mem_nonneg hx
  · rw [← neg_neg x, roundConstellation_neg]
    exact neg_mem_constellation (roundConstellation_mem_nonneg (by linarith))

private lemma roundConstellation_optimal_nonneg (M : ℕ) {x : ℝ} (hx : 0 ≤ x) {z : ℤ}
    (hz : z ∈ constellation M) :
    |x - (roundConstellation M x : ℝ)| ≤ |x - (z : ℝ)| ∧
      (|x - (roundConstellation M x : ℝ)| = |x - (z : ℝ)| →
        |roundConstellation M x| ≤ |z|) := by
  by_cases hM0 : M = 0
  · subst hM0
    simp only [constellation, Finset.range_zero, Finset.image_empty, Finset.union_empty] at hz
    have : z = 0 := Finset.mem_singleton.mp hz; subst this; simp
  · have hM : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr hM0
    simp only [roundConstellation, hx, ↓reduceIte, hM0]
    split_ifs with hx_half
    · by_cases hz0 : z = 0
      · subst hz0; simp
      · rcases (mem_constellation_iff M z).mp hz with h0 | ⟨⟨r, rfl⟩, _⟩
        · exact absurd h0 hz0
        · simp only [Int.cast_zero, sub_zero]
          by_cases hpos : 0 ≤ r
          · have hz1 : (1 : ℝ) ≤ (2 * r + 1 : ℤ) := by exact_mod_cast (by omega : 1 ≤ 2 * r + 1)
            rw [abs_of_nonneg hx, abs_of_neg (by linarith)]
            refine ⟨by linarith, fun heq ↦ ?_⟩
            have hz_eq : (2 * r + 1 : ℤ) = 1 := by
              exact_mod_cast (by linarith : ((2 * r + 1 : ℤ) : ℝ) = 1)
            rw [hz_eq]; simp
          · have hzn1 : ((2 * r + 1 : ℤ) : ℝ) ≤ -1 := by
              exact_mod_cast (by omega : 2 * r + 1 ≤ -1)
            rw [abs_of_nonneg hx, abs_of_nonneg (by linarith)]
            have hlt : x < x - ((2 * r + 1 : ℤ) : ℝ) := by linarith
            exact ⟨hlt.le, fun heq ↦ absurd heq hlt.ne⟩
    · have hxgt : 1 / 2 < x := not_le.mp hx_half
      have hceil_pos : 0 < ⌈x / 2⌉ := Int.ceil_pos.mpr (by linarith)
      have hk_ge : 1 ≤ min M ⌈x / 2⌉.toNat := le_min hM (by omega)
      by_cases htop : min M ⌈x / 2⌉.toNat = M ∧ 2 * (M : ℝ) < x
      · have hmin : min (M : ℤ) (⌈x / 2⌉.toNat : ℤ) = (M : ℤ) := by exact_mod_cast htop.1
        rw [hmin]
        have hr_lt : (2 * (M : ℝ) - 1) < x := by
          have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
          linarith [htop.2]
        have hz_le : (z : ℝ) ≤ 2 * (M : ℝ) - 1 := by
          exact_mod_cast (le_trans (le_abs_self z) (abs_le_of_mem_constellation hM hz))
        push_cast; rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        refine ⟨by linarith, fun heq ↦ ?_⟩
        have hzeq : z = 2 * (M : ℤ) - 1 := by
          exact_mod_cast (by linarith : (z : ℝ) = 2 * (M : ℝ) - 1)
        subst hzeq; exact le_rfl
      · have hx_le_2M : x ≤ 2 * (M : ℝ) := by
          by_contra hx2M
          have hgt2M : 2 * (M : ℝ) < x := not_le.mp hx2M
          have hM_lt_ceil : (M : ℤ) < ⌈x / 2⌉ := Int.lt_ceil.mpr (by push_cast; linarith)
          exact htop ⟨min_eq_left (by omega), hgt2M⟩
        have hceil_le : ⌈x / 2⌉ ≤ (M : ℤ) := Int.ceil_le.mpr (by push_cast; linarith)
        have hmin : min (M : ℤ) (⌈x / 2⌉.toNat : ℤ) = (⌈x / 2⌉.toNat : ℤ) := by
          exact_mod_cast min_eq_right (by omega)
        rw [hmin]
        have hceil_r : (⌈x / 2⌉.toNat : ℝ) = (⌈x / 2⌉ : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hceil_pos.le
        have hceil_lt := Int.ceil_lt_add_one (x / 2)
        have hle_ceil := Int.le_ceil (x / 2)
        have hx_lo : 2 * (⌈x / 2⌉.toNat : ℝ) - 2 < x := by linarith
        have hx_hi : x ≤ 2 * (⌈x / 2⌉.toNat : ℝ) := by linarith
        have hcast_eq :
            ((2 * (⌈x / 2⌉.toNat : ℤ) - 1 : ℤ) : ℝ) = 2 * (⌈x / 2⌉.toNat : ℝ) - 1 := by
          simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_one]
        rw [hcast_eq]
        have hr_bound : |x - (2 * (⌈x / 2⌉.toNat : ℝ) - 1)| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith
        by_cases hz0 : z = 0
        · subst hz0; simp only [Int.cast_zero, sub_zero]
          have h0_lt : |x - (2 * (⌈x / 2⌉.toNat : ℝ) - 1)| < |x| := by
            rw [abs_of_nonneg hx]
            rcases eq_or_lt_of_le (by omega : 1 ≤ ⌈x / 2⌉.toNat) with hk1 | hk2
            · rw [← hk1]; push_cast; rw [abs_lt]; constructor <;> linarith
            · have hk2r : (2 : ℝ) ≤ (⌈x / 2⌉.toNat : ℝ) := by exact_mod_cast hk2
              exact lt_of_le_of_lt hr_bound (by linarith : 1 < x)
          exact ⟨h0_lt.le, fun heq ↦ absurd heq h0_lt.ne⟩
        · rcases (mem_constellation_iff M z).mp hz with h0 | ⟨⟨m, rfl⟩, _⟩
          · exact absurd h0 hz0
          · rcases lt_trichotomy (2 * m + 1) (2 * (⌈x / 2⌉.toNat : ℤ) - 1) with hlt | heq | hgt
            · have hzr : ((2 * m + 1 : ℤ) : ℝ) ≤ 2 * (⌈x / 2⌉.toNat : ℝ) - 3 := by
                exact_mod_cast (by omega : 2 * m + 1 ≤ 2 * (⌈x / 2⌉.toNat : ℤ) - 3)
              have hrhs : |x - ((2 * m + 1 : ℤ) : ℝ)| = x - ((2 * m + 1 : ℤ) : ℝ) :=
                abs_of_nonneg (by linarith)
              have hstrict : |x - (2 * (⌈x / 2⌉.toNat : ℝ) - 1)| <
                  |x - ((2 * m + 1 : ℤ) : ℝ)| := by
                rw [hrhs]; exact lt_of_le_of_lt hr_bound (by linarith)
              exact ⟨hstrict.le, fun h ↦ absurd h hstrict.ne⟩
            · rw [← hcast_eq, heq]; exact ⟨le_rfl, fun _ ↦ le_rfl⟩
            · have hzr : 2 * (⌈x / 2⌉.toNat : ℝ) + 1 ≤ ((2 * m + 1 : ℤ) : ℝ) := by
                exact_mod_cast (by omega : 2 * (⌈x / 2⌉.toNat : ℤ) + 1 ≤ 2 * m + 1)
              have hge1 : 1 ≤ |x - ((2 * m + 1 : ℤ) : ℝ)| := by
                rw [abs_of_neg (by linarith)]; linarith
              refine ⟨le_trans hr_bound hge1, fun _ ↦ ?_⟩
              rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega

/-- `roundConstellation M x` minimizes `|x - z|` over `z ∈ constellation M`, breaking ties in
favor of smaller `|z|`. -/
theorem roundConstellation_optimal (M : ℕ) (x : ℝ) {z : ℤ} (hz : z ∈ constellation M) :
    |x - (roundConstellation M x : ℝ)| ≤ |x - (z : ℝ)| ∧
      (|x - (roundConstellation M x : ℝ)| = |x - (z : ℝ)| →
        |roundConstellation M x| ≤ |z|) := by
  rcases le_or_gt 0 x with hx | hx
  · exact roundConstellation_optimal_nonneg M hx hz
  · have h := roundConstellation_optimal_nonneg M (x := -x) (by linarith) (neg_mem_constellation hz)
    have e1 : |-x - (roundConstellation M (-x) : ℝ)| = |x - (roundConstellation M x : ℝ)| := by
      rw [roundConstellation_neg]; push_cast; rw [← abs_neg]; ring_nf
    have e2 : |-x - ((-z : ℤ) : ℝ)| = |x - (z : ℝ)| := by
      push_cast; rw [← abs_neg]; ring_nf
    rw [e1, e2, roundConstellation_neg, abs_neg, abs_neg] at h
    exact h

private lemma roundConstellation_nonneg_pos_of_gt {M : ℕ} (hM : 1 ≤ M) {x : ℝ}
    (hx : 1 / 2 < x) :
    1 ≤ roundConstellation M x ∧
      roundConstellation M x = 2 * (min M ⌈x / 2⌉.toNat : ℤ) - 1 := by
  have hceil : 0 < ⌈x / 2⌉ := Int.ceil_pos.mpr (by linarith)
  have hmin : 1 ≤ min M ⌈x / 2⌉.toNat := le_min hM (by omega)
  rw [roundConstellation_def, ite_eq_left_iff.mpr (fun h ↦ absurd (by linarith) h),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by linarith))]
  exact ⟨by omega, rfl⟩

/-- When `1 ≤ M`, `roundConstellation M x = 0` iff `|x| ≤ 1 / 2`. -/
theorem roundConstellation_eq_zero_iff {M : ℕ} (hM : 1 ≤ M) (x : ℝ) :
    roundConstellation M x = 0 ↔ |x| ≤ 1 / 2 := by
  have hnonneg : ∀ y : ℝ, 0 ≤ y → (roundConstellation M y = 0 ↔ y ≤ 1 / 2) := by
    intro y hy
    by_cases hhalf : y ≤ 1 / 2
    · exact ⟨fun _ ↦ hhalf, fun _ ↦ by
        rw [roundConstellation_def, ite_eq_left_iff.mpr (fun h ↦ absurd hy h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
          ite_eq_left_iff.mpr (fun h ↦ absurd hhalf h)]⟩
    · have hpos := (roundConstellation_nonneg_pos_of_gt hM (not_le.mp hhalf)).1
      exact ⟨fun h0 ↦ absurd h0 (by omega), fun hle ↦ absurd hle hhalf⟩
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]; exact hnonneg x hx
  · rw [abs_of_neg hx, ← hnonneg (-x) (by linarith), roundConstellation_neg, neg_eq_zero]

private lemma roundConstellation_pos_imp_half_lt {M : ℕ} {x : ℝ}
    (hr : 0 < roundConstellation M x) : 1 ≤ M ∧ 1 / 2 < x := by
  have hM : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (fun hM ↦ by subst hM; simp at hr)
  refine ⟨hM, ?_⟩
  by_contra hxle
  rcases le_or_gt 0 x with hx0 | hxneg
  · have h0 := (roundConstellation_eq_zero_iff hM x).mpr (by rw [abs_of_nonneg hx0]; linarith)
    omega
  · have hrneg : 0 ≤ roundConstellation M (-x) := by
      by_cases hhalf : -x ≤ 1 / 2
      · rw [(roundConstellation_eq_zero_iff hM (-x)).mpr
          (by rw [abs_of_nonneg (by linarith)]; linarith)]
      · exact le_trans (by omega) (roundConstellation_nonneg_pos_of_gt hM (not_le.mp hhalf)).1
    rw [roundConstellation_neg] at hrneg; omega

/-- When `M = 1`, `roundConstellation 1 x = 1` iff `1 / 2 < x`. -/
theorem roundConstellation_one_eq_one_iff (x : ℝ) :
    roundConstellation 1 x = 1 ↔ 1 / 2 < x := by
  constructor
  · intro hr; exact (roundConstellation_pos_imp_half_lt (by omega : 0 < roundConstellation 1 x)).2
  · intro hx
    have h := (roundConstellation_nonneg_pos_of_gt (M := 1) le_rfl hx).2
    have hceil : 1 ≤ ⌈x / 2⌉.toNat := by
      have : 0 < ⌈x / 2⌉ := Int.ceil_pos.mpr (by linarith); omega
    rw [h]; omega

/-- When `2 ≤ M`, `roundConstellation M x = 1` iff `1 / 2 < x ∧ x ≤ 2`. -/
theorem roundConstellation_eq_one_iff {M : ℕ} (hM : 2 ≤ M) (x : ℝ) :
    roundConstellation M x = 1 ↔ 1 / 2 < x ∧ x ≤ 2 := by
  constructor
  · intro hr
    obtain ⟨hM1, hx⟩ := roundConstellation_pos_imp_half_lt (by omega : 0 < roundConstellation M x)
    have h := (roundConstellation_nonneg_pos_of_gt hM1 hx).2
    rw [hr] at h
    have hceil : ⌈x / 2⌉ ≤ 1 := by omega
    exact ⟨hx, by
      linarith [Int.le_ceil (x / 2), show (⌈x / 2⌉ : ℝ) ≤ 1 from by exact_mod_cast hceil]⟩
  · rintro ⟨hx1, hx2⟩
    have h := (roundConstellation_nonneg_pos_of_gt (by omega : 1 ≤ M) hx1).2
    have hceil_pos : 0 < ⌈x / 2⌉ := Int.ceil_pos.mpr (by linarith)
    have hceil_le : ⌈x / 2⌉ ≤ 1 := Int.ceil_le.mpr (by linarith)
    rw [h]; omega

/-- When `2 ≤ j < M`, `roundConstellation M x = 2j - 1` iff `2j - 2 < x ∧ x ≤ 2j`. -/
theorem roundConstellation_eq_odd_iff {M j : ℕ} (hj : 2 ≤ j) (hjM : j < M) (x : ℝ) :
    roundConstellation M x = 2 * (j : ℤ) - 1 ↔ 2 * (j : ℝ) - 2 < x ∧ x ≤ 2 * (j : ℝ) := by
  constructor
  · intro hr
    obtain ⟨hM1, hx⟩ := roundConstellation_pos_imp_half_lt (by omega : 0 < roundConstellation M x)
    have h := (roundConstellation_nonneg_pos_of_gt hM1 hx).2
    rw [hr] at h
    have hceil_pos : 0 < ⌈x / 2⌉ := Int.ceil_pos.mpr (by linarith)
    have hceil_z : ⌈x / 2⌉ = (j : ℤ) := by omega
    have h1 := Int.ceil_lt_add_one (x / 2); have h2 := Int.le_ceil (x / 2)
    rw [hceil_z] at h1 h2; push_cast at h1 h2; exact ⟨by linarith, by linarith⟩
  · rintro ⟨hx1, hx2⟩
    have hjr : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have h := (roundConstellation_nonneg_pos_of_gt (by omega : 1 ≤ M) (by linarith : 1 / 2 < x)).2
    have hceil_gt : (j : ℤ) - 1 < ⌈x / 2⌉ := Int.lt_ceil.mpr (by push_cast; linarith)
    have hceil_le : ⌈x / 2⌉ ≤ (j : ℤ) := Int.ceil_le.mpr (by push_cast; linarith)
    rw [h]; omega

/-- When `2 ≤ M`, `roundConstellation M x = 2M - 1` iff `2M - 2 < x`. -/
theorem roundConstellation_eq_top_iff {M : ℕ} (hM : 2 ≤ M) (x : ℝ) :
    roundConstellation M x = 2 * (M : ℤ) - 1 ↔ 2 * (M : ℝ) - 2 < x := by
  constructor
  · intro hr
    obtain ⟨hM1, hx⟩ := roundConstellation_pos_imp_half_lt (by omega : 0 < roundConstellation M x)
    have h := (roundConstellation_nonneg_pos_of_gt hM1 hx).2
    rw [hr] at h
    have h1 := Int.ceil_lt_add_one (x / 2)
    have h2 : (M : ℝ) ≤ (⌈x / 2⌉ : ℝ) := by exact_mod_cast (by omega : (M : ℤ) ≤ ⌈x / 2⌉)
    linarith
  · intro hx
    have hMr : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have h := (roundConstellation_nonneg_pos_of_gt (by omega : 1 ≤ M) (by linarith : 1 / 2 < x)).2
    have hceil_gt : (M : ℤ) - 1 < ⌈x / 2⌉ := Int.lt_ceil.mpr (by push_cast; linarith)
    rw [h]; omega

/-- Residual interval when `2 ≤ M` and `roundConstellation M x = 1`. -/
theorem sub_roundConstellation_of_eq_one {M : ℕ} (hM : 2 ≤ M) {x : ℝ}
    (hx : roundConstellation M x = 1) : -(1 / 2 : ℝ) < x - 1 ∧ x - 1 ≤ 1 := by
  obtain ⟨h1, h2⟩ := (roundConstellation_eq_one_iff hM x).mp hx; exact ⟨by linarith, by linarith⟩

/-- Residual interval when `2 ≤ j < M` and `roundConstellation M x = 2j - 1`. -/
theorem sub_roundConstellation_of_eq_odd {M j : ℕ} (hj : 2 ≤ j) (hjM : j < M) {x : ℝ}
    (hx : roundConstellation M x = 2 * (j : ℤ) - 1) :
    -(1 : ℝ) < x - (2 * (j : ℝ) - 1) ∧ x - (2 * (j : ℝ) - 1) ≤ 1 := by
  obtain ⟨h1, h2⟩ := (roundConstellation_eq_odd_iff hj hjM x).mp hx
  exact ⟨by linarith, by linarith⟩

/-- Residual interval when `2 ≤ M` and `roundConstellation M x = 2M - 1`. -/
theorem sub_roundConstellation_of_eq_top {M : ℕ} (hM : 2 ≤ M) {x : ℝ}
    (hx : roundConstellation M x = 2 * (M : ℤ) - 1) : -(1 : ℝ) < x - (2 * (M : ℝ) - 1) := by
  have h1 := (roundConstellation_eq_top_iff hM x).mp hx; linarith

/-- Residual interval when `M = 1` and `roundConstellation 1 x = 1`. -/
theorem sub_roundConstellation_one_of_eq_one {x : ℝ} (hx : roundConstellation 1 x = 1) :
    -(1 / 2 : ℝ) < x - 1 := by
  have h1 := (roundConstellation_one_eq_one_iff x).mp hx; linarith

private lemma babai_decreasing {n : ℕ} {k : Fin n}
    (j : {x : Fin n // x ∈ Finset.univ.filter (fun j : Fin n ↦ k < j)}) :
    n - 1 - j.1.val < n - 1 - k.val :=
  Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le (Fin.lt_def.mp (Finset.mem_filter.mp j.2).2)
    (Nat.le_sub_one_of_lt j.1.isLt)) (Fin.lt_def.mp (Finset.mem_filter.mp j.2).2)

/-- The $L_0$-regularized box-constrained Babai point `x^{RB}` by backward substitution. -/
noncomputable def babaiRB {n : ℕ} (M : ℕ) (R : Matrix (Fin n) (Fin n) ℝ)
    (yTilde : EuclideanSpace ℝ (Fin n)) (lam : ℝ) (k : Fin n) : ℤ :=
  let ck : ℝ :=
    (yTilde.ofLp k - (Finset.univ.filter (fun j : Fin n ↦ k < j)).attach.sum
      (fun j ↦ R k j.1 * (babaiRB M R yTilde lam j.1 : ℝ))) / R k k
  let rx : ℤ := roundConstellation M ck
  let gk : ℝ := (1 / 2) * (R k k) ^ 2 * (rx : ℝ) ^ 2 - (R k k) ^ 2 * (rx : ℝ) * ck + lam
  if 0 ≤ gk then 0 else rx
termination_by n - 1 - k.val
decreasing_by exact babai_decreasing j

/-- Auxiliary scalar `c_k` computed at step `k` of `babaiRB`. -/
noncomputable def babaiCk {n : ℕ} (M : ℕ) (R : Matrix (Fin n) (Fin n) ℝ)
    (yTilde : EuclideanSpace ℝ (Fin n)) (lam : ℝ) (k : Fin n) : ℝ :=
  (yTilde.ofLp k - ∑ j with k < j, R k j * (babaiRB M R yTilde lam j : ℝ)) / R k k

/-- Definitional expansion of `babaiCk`. -/
theorem babaiCk_def {n : ℕ} (M : ℕ) (R : Matrix (Fin n) (Fin n) ℝ)
    (yTilde : EuclideanSpace ℝ (Fin n)) (lam : ℝ) (k : Fin n) :
    babaiCk M R yTilde lam k =
      (yTilde.ofLp k - ∑ j with k < j, R k j * (babaiRB M R yTilde lam j : ℝ)) / R k k := by rfl

/-- Threshold scalar `g_k` deciding between `0` and `⌊c_k⌉_X` at step `k` of `babaiRB`. -/
noncomputable def babaiGk {n : ℕ} (M : ℕ) (R : Matrix (Fin n) (Fin n) ℝ)
    (yTilde : EuclideanSpace ℝ (Fin n)) (lam : ℝ) (k : Fin n) : ℝ :=
  let ck := babaiCk M R yTilde lam k; let rx := roundConstellation M ck
  (1 / 2) * (R k k) ^ 2 * (rx : ℝ) ^ 2 - (R k k) ^ 2 * (rx : ℝ) * ck + lam

/-- Definitional expansion of `babaiGk`. -/
theorem babaiGk_def {n : ℕ} (M : ℕ) (R : Matrix (Fin n) (Fin n) ℝ)
    (yTilde : EuclideanSpace ℝ (Fin n)) (lam : ℝ) (k : Fin n) :
    babaiGk M R yTilde lam k =
      (1 / 2) * (R k k) ^ 2 * (roundConstellation M (babaiCk M R yTilde lam k) : ℝ) ^ 2 -
        (R k k) ^ 2 * (roundConstellation M (babaiCk M R yTilde lam k) : ℝ) *
          babaiCk M R yTilde lam k + lam := by rfl

/-- Unfolding equation for `babaiRB` in terms of `babaiGk` and `babaiCk`. -/
@[simp]
theorem babaiRB_apply {n : ℕ} (M : ℕ) (R : Matrix (Fin n) (Fin n) ℝ)
    (yTilde : EuclideanSpace ℝ (Fin n)) (lam : ℝ) (k : Fin n) :
    babaiRB M R yTilde lam k = if 0 ≤ babaiGk M R yTilde lam k then 0
      else roundConstellation M (babaiCk M R yTilde lam k) := by
  conv_lhs => rw [babaiRB]
  rw [Finset.sum_attach (Finset.univ.filter (fun j : Fin n ↦ k < j))
    (fun j ↦ R k j * (babaiRB M R yTilde lam j : ℝ))]
  simp only [← babaiCk_def, ← babaiGk_def]

/-- The unregularized box-constrained Babai point `x^{BB}` by backward substitution. -/
noncomputable def babaiBB {n : ℕ} (M : ℕ) (R : Matrix (Fin n) (Fin n) ℝ)
    (yTilde : EuclideanSpace ℝ (Fin n)) (k : Fin n) : ℤ :=
  roundConstellation M ((yTilde.ofLp k - (Finset.univ.filter (fun j : Fin n ↦ k < j)).attach.sum
    (fun j ↦ R k j.1 * (babaiBB M R yTilde j.1 : ℝ))) / R k k)
termination_by n - 1 - k.val
decreasing_by exact babai_decreasing j

/-- Unfolding equation for `babaiBB`. -/
theorem babaiBB_apply {n : ℕ} (M : ℕ) (R : Matrix (Fin n) (Fin n) ℝ)
    (yTilde : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    babaiBB M R yTilde k = roundConstellation M
      ((yTilde.ofLp k - ∑ j with k < j, R k j * (babaiBB M R yTilde j : ℝ)) / R k k) := by
  conv_lhs => rw [babaiBB]
  rw [Finset.sum_attach (Finset.univ.filter (fun j : Fin n ↦ k < j))
    (fun j ↦ R k j * (babaiBB M R yTilde j : ℝ))]

/-- The ordinary unconstrained Babai point `x^{OB}` by backward substitution with `roundMag`. -/
noncomputable def babaiOB {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (yTilde : EuclideanSpace ℝ (Fin n)) (k : Fin n) : ℤ :=
  roundMag ((yTilde.ofLp k - (Finset.univ.filter (fun j : Fin n ↦ k < j)).attach.sum
    (fun j ↦ R k j.1 * (babaiOB R yTilde j.1 : ℝ))) / R k k)
termination_by n - 1 - k.val
decreasing_by exact babai_decreasing j

/-- Unfolding equation for `babaiOB`. -/
theorem babaiOB_apply {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (yTilde : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    babaiOB R yTilde k = roundMag
      ((yTilde.ofLp k - ∑ j with k < j, R k j * (babaiOB R yTilde j : ℝ)) / R k k) := by
  conv_lhs => rw [babaiOB]
  rw [Finset.sum_attach (Finset.univ.filter (fun j : Fin n ↦ k < j))
    (fun j ↦ R k j * (babaiOB R yTilde j : ℝ))]

/-- Every coordinate of `babaiRB` lies in `constellation M`. -/
theorem babaiRB_mem_constellation {n : ℕ} (M : ℕ) (R : Matrix (Fin n) (Fin n) ℝ)
    (yTilde : EuclideanSpace ℝ (Fin n)) (lam : ℝ) (k : Fin n) :
    babaiRB M R yTilde lam k ∈ constellation M := by
  rw [babaiRB_apply]; split_ifs; · exact zero_mem_constellation M
  · exact roundConstellation_mem_constellation M _

/-- Every coordinate of `babaiBB` lies in `constellation M`. -/
theorem babaiBB_mem_constellation {n : ℕ} (M : ℕ) (R : Matrix (Fin n) (Fin n) ℝ)
    (yTilde : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    babaiBB M R yTilde k ∈ constellation M := by
  rw [babaiBB_apply]; exact roundConstellation_mem_constellation M _

/-- Single-coordinate subproblem objective `f_k(x_k)` minimized by `babaiRB` at step `k`. -/
noncomputable def babaiCoordObj {n : ℕ} (M : ℕ) (R : Matrix (Fin n) (Fin n) ℝ)
    (yTilde : EuclideanSpace ℝ (Fin n)) (lam : ℝ) (k : Fin n) (xk : ℤ) : ℝ :=
  (1 / 2) * (yTilde.ofLp k - R k k * (xk : ℝ) -
      ∑ j with k < j, R k j * (babaiRB M R yTilde lam j : ℝ)) ^ 2 +
    if xk = 0 then (0 : ℝ) else lam

/-- Definitional expansion of `babaiCoordObj`. -/
theorem babaiCoordObj_def {n : ℕ} (M : ℕ) (R : Matrix (Fin n) (Fin n) ℝ)
    (yTilde : EuclideanSpace ℝ (Fin n)) (lam : ℝ) (k : Fin n) (xk : ℤ) :
    babaiCoordObj M R yTilde lam k xk =
      (1 / 2) * (yTilde.ofLp k - R k k * (xk : ℝ) -
          ∑ j with k < j, R k j * (babaiRB M R yTilde lam j : ℝ)) ^ 2 +
        if xk = 0 then (0 : ℝ) else lam := by rfl

/-- Simplified quadratic form `(1 / 2) r_{kk}^2 (x_k - c_k)^2 + λ ||x_k||_0` of `f_k(x_k)`. -/
theorem babaiCoordObj_eq {n : ℕ} (M : ℕ) {R : Matrix (Fin n) (Fin n) ℝ}
    (yTilde : EuclideanSpace ℝ (Fin n)) (lam : ℝ) {k : Fin n} (hR : R k k ≠ 0) (xk : ℤ) :
    babaiCoordObj M R yTilde lam k xk =
      (1 / 2) * (R k k) ^ 2 * ((xk : ℝ) - babaiCk M R yTilde lam k) ^ 2 +
        if xk = 0 then (0 : ℝ) else lam := by
  rw [babaiCoordObj_def, babaiCk_def]; congr 1; field_simp [hR]; ring

/-- `babaiGk` equals `f_k(⌊c_k⌉_X) - f_k(0)` whenever `⌊c_k⌉_X ≠ 0` and `R k k ≠ 0`. -/
theorem babaiGk_eq_sub {n : ℕ} (M : ℕ) {R : Matrix (Fin n) (Fin n) ℝ}
    (yTilde : EuclideanSpace ℝ (Fin n)) (lam : ℝ) {k : Fin n} (hR : R k k ≠ 0)
    (hrx : roundConstellation M (babaiCk M R yTilde lam k) ≠ 0) :
    babaiGk M R yTilde lam k =
      babaiCoordObj M R yTilde lam k (roundConstellation M (babaiCk M R yTilde lam k)) -
        babaiCoordObj M R yTilde lam k 0 := by
  rw [babaiCoordObj_eq M yTilde lam hR, babaiCoordObj_eq M yTilde lam hR 0, babaiGk_def]
  simp only [hrx, ↓reduceIte, Int.cast_zero, zero_sub, neg_sq]; ring

/-- `babaiRB M R yTilde lam k` minimizes `babaiCoordObj` over `xk ∈ constellation M` when
`0 < R k k` and `0 ≤ lam`. -/
theorem babaiRB_coord_optimal {n : ℕ} (M : ℕ) {R : Matrix (Fin n) (Fin n) ℝ}
    (yTilde : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 ≤ lam) {k : Fin n}
    (hR : 0 < R k k) {xk : ℤ} (hxk : xk ∈ constellation M) :
    babaiCoordObj M R yTilde lam k (babaiRB M R yTilde lam k) ≤
      babaiCoordObj M R yTilde lam k xk := by
  set ck := babaiCk M R yTilde lam k; set rx := roundConstellation M ck
  have hopt := (roundConstellation_optimal M ck hxk).1
  have hsq : ((rx : ℝ) - ck) ^ 2 ≤ ((xk : ℝ) - ck) ^ 2 := by
    rw [← sq_abs (_ - _), ← sq_abs ((xk : ℝ) - _), abs_sub_comm (_ : ℝ), abs_sub_comm (xk : ℝ)]
    exact pow_le_pow_left₀ (abs_nonneg _) hopt 2
  have hquad : (1 / 2) * (R k k) ^ 2 * ((rx : ℝ) - ck) ^ 2 + lam ≤
      (1 / 2) * (R k k) ^ 2 * ((xk : ℝ) - ck) ^ 2 + lam := by
    linarith [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (1 / 2) * (R k k) ^ 2)]
  rw [babaiRB_apply]; split_ifs with hgk
  · by_cases hxk0 : xk = 0
    · subst hxk0; exact le_rfl
    · have hrx_le : babaiCoordObj M R yTilde lam k rx ≤ babaiCoordObj M R yTilde lam k xk := by
        rw [babaiCoordObj_eq M yTilde lam hR.ne', babaiCoordObj_eq M yTilde lam hR.ne']
        simp only [hxk0, ↓reduceIte]
        have hpen : (if rx = 0 then (0 : ℝ) else lam) ≤ lam := by split_ifs <;> linarith
        linarith
      by_cases hrx0 : rx = 0
      · simpa [hrx0] using hrx_le
      · have hsub : 0 ≤ babaiCoordObj M R yTilde lam k rx - babaiCoordObj M R yTilde lam k 0 := by
          rw [← babaiGk_eq_sub M yTilde lam hR.ne' hrx0]; exact hgk
        linarith
  · have hgk_lt : babaiGk M R yTilde lam k < 0 := not_le.mp hgk
    have hrx0 : rx ≠ 0 := fun h0 ↦ hgk (by
      rw [babaiGk_def]; dsimp only [rx, ck] at h0 ⊢; simp [h0, hlam])
    by_cases hxk0 : xk = 0
    · subst hxk0
      have hsub : babaiCoordObj M R yTilde lam k rx - babaiCoordObj M R yTilde lam k 0 < 0 := by
        rw [← babaiGk_eq_sub M yTilde lam hR.ne' hrx0]; exact hgk_lt
      linarith
    · rw [babaiCoordObj_eq M yTilde lam hR.ne', babaiCoordObj_eq M yTilde lam hR.ne']
      dsimp only [rx, ck] at hrx0 hquad; simp only [hrx0, hxk0, ↓reduceIte]; exact hquad

/-- Factored form of `babaiGk` when `⌊c_k⌉_X ≠ 0` and `R k k ≠ 0`. -/
theorem babaiGk_eq_neg_mul {n : ℕ} (M : ℕ) {R : Matrix (Fin n) (Fin n) ℝ}
    (yTilde : EuclideanSpace ℝ (Fin n)) (lam : ℝ) {k : Fin n} (hR : R k k ≠ 0)
    (hrx : roundConstellation M (babaiCk M R yTilde lam k) ≠ 0) :
    babaiGk M R yTilde lam k =
      -(R k k) ^ 2 * (roundConstellation M (babaiCk M R yTilde lam k) : ℝ) *
        (babaiCk M R yTilde lam k -
          (roundConstellation M (babaiCk M R yTilde lam k) : ℝ) -
          lam / ((R k k) ^ 2 * (roundConstellation M (babaiCk M R yTilde lam k) : ℝ)) +
          (1 / 2) * (roundConstellation M (babaiCk M R yTilde lam k) : ℝ)) := by
  rw [babaiGk_def]
  have hrx_r : (roundConstellation M (babaiCk M R yTilde lam k) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hrx
  field_simp [hR, hrx_r]; ring

/-- When `⌊c_k⌉_X ≠ 0`, `x_k^{RB} = ⌊c_k⌉_X` iff `g_k < 0`. -/
theorem babaiRB_eq_round_iff_gk_lt_zero {n : ℕ} (M : ℕ) (R : Matrix (Fin n) (Fin n) ℝ)
    (yTilde : EuclideanSpace ℝ (Fin n)) (lam : ℝ) (k : Fin n)
    (hrx : roundConstellation M (babaiCk M R yTilde lam k) ≠ 0) :
    babaiRB M R yTilde lam k = roundConstellation M (babaiCk M R yTilde lam k) ↔
      babaiGk M R yTilde lam k < 0 := by
  rw [babaiRB_apply]; split_ifs with hgk
  · exact ⟨fun h ↦ absurd h.symm hrx, fun hlt ↦ absurd hgk (not_le.mpr hlt)⟩
  · exact ⟨fun _ ↦ not_le.mp hgk, fun _ ↦ rfl⟩

/-- When `0 < R k k` and `0 < ⌊c_k⌉_X`, `x_k^{RB} = ⌊c_k⌉_X` iff `c_k - ⌊c_k⌉_X` exceeds
`λ / (r_{kk}^2 ⌊c_k⌉_X) - (1 / 2) ⌊c_k⌉_X`. -/
theorem babaiRB_eq_round_iff {n : ℕ} (M : ℕ) {R : Matrix (Fin n) (Fin n) ℝ}
    (yTilde : EuclideanSpace ℝ (Fin n)) (lam : ℝ) {k : Fin n} (hR : 0 < R k k)
    (hrx : 0 < roundConstellation M (babaiCk M R yTilde lam k)) :
    babaiRB M R yTilde lam k = roundConstellation M (babaiCk M R yTilde lam k) ↔
      babaiCk M R yTilde lam k - (roundConstellation M (babaiCk M R yTilde lam k) : ℝ) >
        lam / ((R k k) ^ 2 * (roundConstellation M (babaiCk M R yTilde lam k) : ℝ)) -
          (1 / 2) * (roundConstellation M (babaiCk M R yTilde lam k) : ℝ) := by
  rw [babaiRB_eq_round_iff_gk_lt_zero M R yTilde lam k hrx.ne',
    babaiGk_eq_neg_mul M yTilde lam hR.ne' hrx.ne']
  have hfac : (0 : ℝ) < (R k k) ^ 2 * (roundConstellation M (babaiCk M R yTilde lam k) : ℝ) :=
    mul_pos (sq_pos_of_pos hR) (by exact_mod_cast hrx)
  have hrewrite :
      -(R k k) ^ 2 * (roundConstellation M (babaiCk M R yTilde lam k) : ℝ) *
          (babaiCk M R yTilde lam k - (roundConstellation M (babaiCk M R yTilde lam k) : ℝ) -
            lam / ((R k k) ^ 2 * (roundConstellation M (babaiCk M R yTilde lam k) : ℝ)) +
            (1 / 2) * (roundConstellation M (babaiCk M R yTilde lam k) : ℝ)) =
        -((R k k) ^ 2 * (roundConstellation M (babaiCk M R yTilde lam k) : ℝ)) *
          (babaiCk M R yTilde lam k - (roundConstellation M (babaiCk M R yTilde lam k) : ℝ) -
            (lam / ((R k k) ^ 2 * (roundConstellation M (babaiCk M R yTilde lam k) : ℝ)) -
              (1 / 2) * (roundConstellation M (babaiCk M R yTilde lam k) : ℝ))) := by ring
  rw [hrewrite, neg_mul, neg_lt_zero, mul_pos_iff_of_pos_left hfac, gt_iff_lt, sub_pos]

/-- When `0 < R k k` and `0 < ⌊c_k⌉_X`, `x_k^{RB} = 0` iff `c_k - ⌊c_k⌉_X` is at most
`λ / (r_{kk}^2 ⌊c_k⌉_X) - (1 / 2) ⌊c_k⌉_X`. -/
theorem babaiRB_eq_zero_iff_of_round_pos {n : ℕ} (M : ℕ) {R : Matrix (Fin n) (Fin n) ℝ}
    (yTilde : EuclideanSpace ℝ (Fin n)) (lam : ℝ) {k : Fin n} (hR : 0 < R k k)
    (hrx : 0 < roundConstellation M (babaiCk M R yTilde lam k)) :
    babaiRB M R yTilde lam k = 0 ↔
      babaiCk M R yTilde lam k - (roundConstellation M (babaiCk M R yTilde lam k) : ℝ) ≤
        lam / ((R k k) ^ 2 * (roundConstellation M (babaiCk M R yTilde lam k) : ℝ)) -
          (1 / 2) * (roundConstellation M (babaiCk M R yTilde lam k) : ℝ) := by
  have hround := babaiRB_eq_round_iff M yTilde lam hR hrx
  have hrb_apply := babaiRB_apply M R yTilde lam k
  rw [hrb_apply]
  constructor
  · intro h0; split_ifs at h0 with hgk
    · have hnot : ¬ (babaiGk M R yTilde lam k < 0) := not_lt.mpr hgk
      rw [← babaiRB_eq_round_iff_gk_lt_zero M R yTilde lam k hrx.ne'] at hnot
      exact not_lt.mp fun hgt ↦ hnot (hround.mpr hgt)
    · exact absurd h0 hrx.ne'
  · intro hle
    have hnot : ¬ (babaiRB M R yTilde lam k = roundConstellation M (babaiCk M R yTilde lam k)) :=
      fun heq ↦ (not_lt.mpr hle) (hround.mp heq)
    rw [hrb_apply] at hnot
    split_ifs with hgk
    · rfl
    · simp only [hgk, ↓reduceIte] at hnot; exact (hnot True.intro).elim

/-- Whenever `⌊c_k⌉_X = 0` and `0 ≤ λ`, `x_k^{RB} = 0`. -/
theorem babaiRB_eq_zero_of_round_eq_zero {n : ℕ} (M : ℕ) (R : Matrix (Fin n) (Fin n) ℝ)
    (yTilde : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 ≤ lam) (k : Fin n)
    (hrx : roundConstellation M (babaiCk M R yTilde lam k) = 0) :
    babaiRB M R yTilde lam k = 0 := by
  rw [babaiRB_apply, hrx]
  have hgk : 0 ≤ babaiGk M R yTilde lam k := by simp [babaiGk_def, hrx, hlam]
  simp [hgk]

private lemma roundConstellation_half_lt_of_pos {M : ℕ} {x : ℝ}
    (hr : 0 < roundConstellation M x) : (roundConstellation M x : ℝ) / 2 < x := by
  obtain ⟨hM, hx⟩ := roundConstellation_pos_imp_half_lt hr
  have h := (roundConstellation_nonneg_pos_of_gt hM hx).2
  have hm_ge : 1 ≤ min M ⌈x / 2⌉.toNat := by
    have : 0 < ⌈x / 2⌉ := Int.ceil_pos.mpr (by linarith); exact le_min hM (by omega)
  rw [h]; push_cast
  rcases eq_or_lt_of_le hm_ge with hm1 | hm2
  · have hmin : min (M : ℝ) (⌈x / 2⌉.toNat : ℝ) = 1 := by exact_mod_cast hm1.symm
    rw [hmin]; linarith
  · have hm_z : min (M : ℝ) (⌈x / 2⌉.toNat : ℝ) ≤ (⌈x / 2⌉ : ℝ) := by
      have : min M ⌈x / 2⌉.toNat ≤ ⌈x / 2⌉.toNat := min_le_right _ _
      exact_mod_cast (by omega : (min M ⌈x / 2⌉.toNat : ℤ) ≤ ⌈x / 2⌉)
    have h1 := Int.ceil_lt_add_one (x / 2)
    have hm2r : (2 : ℝ) ≤ min (M : ℝ) (⌈x / 2⌉.toNat : ℝ) := by exact_mod_cast hm2
    linarith

private lemma roundConstellation_mul_sub_half_pos {M : ℕ} {x : ℝ}
    (hr : roundConstellation M x ≠ 0) :
    0 < (roundConstellation M x : ℝ) * (x - (roundConstellation M x : ℝ) / 2) := by
  rcases lt_or_gt_of_ne hr with hrneg | hrpos
  · have hlt := roundConstellation_half_lt_of_pos
      (by rw [roundConstellation_neg]; omega : 0 < roundConstellation M (-x))
    rw [roundConstellation_neg] at hlt; push_cast at hlt
    exact mul_pos_of_neg_of_neg (by exact_mod_cast hrneg) (by linarith)
  · exact mul_pos (by exact_mod_cast hrpos) (sub_pos.mpr (roundConstellation_half_lt_of_pos hrpos))

/-- With zero regularization (`λ = 0`), `babaiRB` coincides with `babaiBB`. -/
theorem babaiRB_zero_eq_babaiBB {n : ℕ} (M : ℕ) (R : Matrix (Fin n) (Fin n) ℝ)
    (yTilde : EuclideanSpace ℝ (Fin n)) : babaiRB M R yTilde 0 = babaiBB M R yTilde := by
  funext k
  have haux : ∀ d : ℕ, ∀ i : Fin n, n - 1 - i.val = d →
      babaiRB M R yTilde 0 i = babaiBB M R yTilde i := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro i hi
      have hind : ∀ j : Fin n, i < j → babaiRB M R yTilde 0 j = babaiBB M R yTilde j := by
        intro j hij; have := hij; have := j.isLt; exact ih (n - 1 - j.val) (by omega) j rfl
      have hsum : (∑ j with i < j, R i j * (babaiRB M R yTilde 0 j : ℝ)) =
          ∑ j with i < j, R i j * (babaiBB M R yTilde j : ℝ) :=
        Finset.sum_congr rfl fun j hj ↦ by rw [hind j (Finset.mem_filter.mp hj).2]
      have hck : babaiCk M R yTilde 0 i =
          (yTilde.ofLp i - ∑ j with i < j, R i j * (babaiBB M R yTilde j : ℝ)) / R i i := by
        rw [babaiCk_def, hsum]
      rw [babaiRB_apply, babaiBB_apply, ← hck]
      by_cases hR0 : R i i = 0
      · have hck0 : babaiCk M R yTilde 0 i = 0 := by simp only [babaiCk_def, hR0, div_zero]
        simp only [babaiGk_def, hR0, hck0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, mul_zero, sub_self, roundConstellation_zero, Int.cast_zero,
          add_zero, le_refl, ↓reduceIte]
      · by_cases hrx0 : roundConstellation M (babaiCk M R yTilde 0 i) = 0
        · simp [babaiGk_def, hrx0]
        · have hgk : babaiGk M R yTilde 0 i < 0 := by
            rw [babaiGk_def, add_zero]
            have hfac : (1 / 2) * (R i i) ^ 2 *
                  (roundConstellation M (babaiCk M R yTilde 0 i) : ℝ) ^ 2 -
                (R i i) ^ 2 * (roundConstellation M (babaiCk M R yTilde 0 i) : ℝ) *
                  babaiCk M R yTilde 0 i = -(R i i) ^ 2 *
                ((roundConstellation M (babaiCk M R yTilde 0 i) : ℝ) *
                  (babaiCk M R yTilde 0 i -
                    (roundConstellation M (babaiCk M R yTilde 0 i) : ℝ) / 2)) := by ring
            rw [hfac, neg_mul, neg_lt_zero]
            exact mul_pos (sq_pos_iff.mpr hR0) (roundConstellation_mul_sub_half_pos hrx0)
          simp [not_le.mpr hgk]
  exact haux (n - 1 - k.val) k rfl

end Papers.arxiv_2401_15815
