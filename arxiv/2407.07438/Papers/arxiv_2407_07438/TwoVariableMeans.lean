module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinmi Hwang, Sejong Kim, "Near-order
   relation of power means", arXiv:2407.07438, https://arxiv.org/abs/2407.07438. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07438.NearOrder
public import Mathlib.Analysis.Matrix.Order

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.TFAE

/-!
# Two-Variable Mean Relations, Erratum 2, and Operator Fidelity Iterations

Two-variable spectral geometric mean, Wasserstein mean, and operator fidelity inequalities in
the near-order for `arXiv:2407.07438v1`:
1. Commuting congruence criterion (`nearOrder_conj_iff_le_of_commute`, re-exported from
   `Papers.arxiv_2407_07438.NearOrder`).
2. Parameter monotonicity of `spectralGeomMean` (`spectralGeomMean_nearOrder_iff` for all
   `s < t`), **Erratum 2** disproofs for `wassersteinMean` outside `[0, 1]`
   (`not_isStrictlyPositive_wassersteinMean_real`, `not_mono_wasserstein_of_nearOrder_real`,
   `not_nearOrder_of_mono_wasserstein_real`) with explicit `Matrix (Fin 1) (Fin 1) ℂ` witnesses,
   and sharp repairs (`nearOrder_iff_wasserstein_mono_of_isStrictlyPositive`,
   `nearOrder_spectral_wasserstein_tfae_of_isStrictlyPositive`,
   `nearOrder_spectral_wasserstein_tfae_Icc`).
3. Variable monotonicity of `spectralGeomMean` and `wassersteinMean` under the self-adjoint
   product hypothesis (`spectralGeomMean_nearOrder_mono_right`,
   `spectralGeomMean_nearOrder_anti_right`, `wassersteinMean_nearOrder_mono_right`).
4. Near-order inequality between `spectralGeomMean` and `wassersteinMean` for `t ∈ [0, 1]`
   (`spectralGeomMean_nearOrder_wassersteinMean`) and its two corollaries
   (`one_le_wassersteinMean_half_inv_of_le`, `conjSqrt_spectralGeomMean_nearOrder_wassersteinMean`).
5. Operator fidelity inversion (`opFidelity_ringInverse`) and dyadic power iterations
   (`rpow_opFidelity_pow_nearOrder`, `pow_opFidelity_pow_nearOrder`,
   `opFidelity_pow_rpow_nearOrder`, `opFidelity_pow_pow_nearOrder`).

## Main declarations

* `spectralGeomMean_nearOrder_iff`
* `exists_not_isStrictlyPositive_wassersteinMean_finOne`,
  `not_isStrictlyPositive_wassersteinMean_real`,
  `exists_nearOrder_not_mono_wasserstein_finOne`,
  `not_mono_wasserstein_of_nearOrder_real`,
  `exists_mono_wasserstein_not_nearOrder_finOne`,
  `not_nearOrder_of_mono_wasserstein_real`
* `nearOrder_iff_wasserstein_mono_of_isStrictlyPositive`,
  `nearOrder_spectral_wasserstein_tfae_of_isStrictlyPositive`,
  `nearOrder_spectral_wasserstein_tfae_Icc`
* `spectralGeomMean_nearOrder_mono_right`, `spectralGeomMean_nearOrder_anti_right`,
  `wassersteinMean_nearOrder_mono_right`
* `spectralGeomMean_nearOrder_wassersteinMean`, `one_le_spectralGeomMean_half_inv_iff`,
  `one_le_wassersteinMean_half_inv_of_le`, `conjSqrt_spectralGeomMean_nearOrder_wassersteinMean`
* `opFidelity_ringInverse`, `rpow_opFidelity_pow_nearOrder`, `pow_opFidelity_pow_nearOrder`,
  `opFidelity_pow_rpow_nearOrder`, `opFidelity_pow_pow_nearOrder`

## Source correspondence (`main.tex`)

* `Lemma \ref{L:commute}`: `nearOrder_conj_iff_le_of_commute` (re-exported via `NearOrder`).
* `Theorem \ref{T:mono-sp+Wass}`: `spectralGeomMean_nearOrder_iff`,
  `nearOrder_iff_wasserstein_mono_of_isStrictlyPositive`,
  `nearOrder_spectral_wasserstein_tfae_of_isStrictlyPositive`,
  `nearOrder_spectral_wasserstein_tfae_Icc`, together with Erratum 2 refutations
  `not_isStrictlyPositive_wassersteinMean_real`, `not_mono_wasserstein_of_nearOrder_real`,
  `not_nearOrder_of_mono_wasserstein_real`.
* Variable monotonicity Proposition: `spectralGeomMean_nearOrder_mono_right`,
  `spectralGeomMean_nearOrder_anti_right`, `wassersteinMean_nearOrder_mono_right`.
* Inequality `\eqref{E:near-sp+Wass}`: `spectralGeomMean_nearOrder_wassersteinMean`.
* Corollary (1)–(2): `one_le_wassersteinMean_half_inv_of_le`,
  `conjSqrt_spectralGeomMean_nearOrder_wassersteinMean`.
* Operator fidelity Proposition (1)–(2): `rpow_opFidelity_pow_nearOrder`,
  `pow_opFidelity_pow_nearOrder`, `opFidelity_pow_rpow_nearOrder`, `opFidelity_pow_pow_nearOrder`.

## Formalization Notes

* **Erratum 2** (`\ref{E:Wass-expression}` extension to `t ∈ ℝ` and
  `Theorem \ref{T:mono-sp+Wass}` `(i) ↔ (iii)`): for `t ∉ [0, 1]`, `wassersteinMean t a b`
  need not be strictly positive (`not_isStrictlyPositive_wassersteinMean_real`, witnessed at
  `a = 1`, `b = 4 • 1`, `t = -1`), and even when `I ∇_s (A⁻¹ # B)` and `I ∇_t (A⁻¹ # B)` are
  invertible and `A ♢_s B, A ♢_t B` are strictly positive, both `(i) → (iii)` (witnessed at
  `(1, 4 • 1, -3, 0)`) and `(iii) → (i)` (witnessed at `(4 • 1, 1, 3, 4)`) fail in general.
  The sharp equivalence holds for all `s < t` when `I ∇_s (A⁻¹ # B)` and `I ∇_t (A⁻¹ # B)` are
  strictly positive, and in particular unconditionally for `0 ≤ s < t ≤ 1`.
-/

public section

namespace Papers.arxiv_2407_07438

open Ring Set
open scoped CStarAlgebra Matrix.Norms.L2Operator MatrixOrder

section ParameterMonotonicityAndErratumTwo

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma one_le_rpow_iff_of_pos {c : A} (hc : IsStrictlyPositive c) {t : ℝ} (ht : 0 < t) :
    (1 : A) ≤ c ^ t ↔ (1 : A) ≤ c := by
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ t) (spectrum ℝ c) :=
    ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (hc.spectrum_pos hx).ne'
  rw [CFC.rpow_eq_cfc_real hc.nonneg, one_le_cfc_iff _ c hcont hc.isSelfAdjoint,
    CFC.one_le_iff (R := ℝ) c hc.isSelfAdjoint]
  refine forall₂_congr fun x hx ↦ ?_
  calc (1 : ℝ) ≤ x ^ t ↔ (1 : ℝ) ^ t ≤ x ^ t := by rw [Real.one_rpow]
    _ ↔ 1 ≤ x := Real.rpow_le_rpow_iff zero_le_one (hc.spectrum_pos hx).le ht

/-- For strictly positive `a, b` and any `s < t`, `nearOrder a b` holds if and only if
`nearOrder (spectralGeomMean s a b) (spectralGeomMean t a b)`. -/
theorem spectralGeomMean_nearOrder_iff {s t : ℝ} (hst : s < t) {a b : A}
    (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b) :
    nearOrder a b ↔ nearOrder (spectralGeomMean s a b) (spectralGeomMean t a b) := by
  have hc := CStarAlgebra.geomMean_isStrictlyPositive ha.ringInverse hb
  rw [nearOrder_iff, nearOrder_iff, geomMean_inv_spectralGeomMean s t ha hb]
  exact (one_le_rpow_iff_of_pos hc (sub_pos.mpr hst)).symm

private lemma geomMean_inv_smul_one_smul_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    CStarAlgebra.geomMean (α • (1 : A))⁻¹ʳ (β • (1 : A)) = Real.sqrt (β / α) • (1 : A) := by
  rw [ringInverse_smul_one hα, ← metricGeomMean_half,
    metricGeomMean_smul (1 / 2) (inv_pos.mpr hα) hβ isStrictlyPositive_one isStrictlyPositive_one,
    metricGeomMean_half, CStarAlgebra.geomMean_self isStrictlyPositive_one]
  congr 1
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_mul (inv_pos.mpr hα).le, inv_mul_eq_div]

omit [PartialOrder A] [StarOrderedRing A] in
private lemma arithMean₂_one_smul_one (t r : ℝ) :
    arithMean₂ t (1 : A) (r • (1 : A)) = ((1 - t) + t * r) • (1 : A) := by
  rw [arithMean₂_def, smul_smul, ← add_smul]

private lemma wassersteinMean_smul_one (t : ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    wassersteinMean t (α • (1 : A)) (β • (1 : A)) =
      (((1 - t) + t * Real.sqrt (β / α)) ^ 2 * α) • (1 : A) := by
  rw [wassersteinMean_def, geomMean_inv_smul_one_smul_one hα hβ, arithMean₂_one_smul_one]
  simp only [mul_smul_comm, mul_one, smul_smul]
  congr 1
  ring

omit [PartialOrder A] [StarOrderedRing A] in
private lemma isUnit_smul_one {k : ℝ} (hk : k ≠ 0) : IsUnit (k • (1 : A)) := by
  rw [← Algebra.algebraMap_eq_smul_one]
  exact (IsUnit.mk0 k hk).map (algebraMap ℝ A)

private lemma one_le_smul_one_iff [Nontrivial A] {k : ℝ} :
    (1 : A) ≤ k • (1 : A) ↔ 1 ≤ k := by
  constructor
  · intro h
    by_contra hk
    push Not at hk
    have h1k : 0 < 1 - k := sub_pos.mpr hk
    have hnonneg : 0 ≤ -((1 - k) • (1 : A)) := by
      have hsub : 0 ≤ k • (1 : A) - (1 : A) := sub_nonneg.mpr h
      simpa only [sub_smul, one_smul, neg_sub] using hsub
    have hneg1 : (1 : A) ≤ 0 := by
      have hs := smul_le_smul_of_nonneg_left hnonneg (inv_pos.mpr h1k).le
      rw [smul_zero, smul_neg, smul_smul, inv_mul_cancel₀ h1k.ne', one_smul] at hs
      exact neg_nonneg.mp hs
    exact one_ne_zero (le_antisymm hneg1 zero_le_one)
  · intro hk
    simpa only [one_smul] using smul_le_smul_of_nonneg_right hk (zero_le_one (α := A))

private lemma nearOrder_smul_one_iff [Nontrivial A] {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    nearOrder (α • (1 : A)) (β • (1 : A)) ↔ 1 ≤ Real.sqrt (β / α) := by
  rw [nearOrder_iff, geomMean_inv_smul_one_smul_one hα hβ, one_le_smul_one_iff]

private lemma sqrt_four_div_one : Real.sqrt (4 / 1) = 2 := by
  rw [div_one, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma sqrt_one_div_four : Real.sqrt (1 / 4) = 1 / 2 := by
  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma isUnit_arithMean₂_smul_one {t α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hne : (1 - t) + t * Real.sqrt (β / α) ≠ 0) :
    IsUnit (arithMean₂ t (1 : A) (CStarAlgebra.geomMean (α • (1 : A))⁻¹ʳ (β • (1 : A)))) := by
  rw [geomMean_inv_smul_one_smul_one hα hβ, arithMean₂_one_smul_one]
  exact isUnit_smul_one hne

/-- Concrete witness on `Matrix (Fin 1) (Fin 1) ℂ` at `a = 1`, `b = 4 • 1`, `t = -1` showing
that `wassersteinMean t a b` can vanish (and fail `IsStrictlyPositive`) for `t ∉ [0, 1]`. -/
theorem exists_not_isStrictlyPositive_wassersteinMean_finOne :
    ∃ (a b : Matrix (Fin 1) (Fin 1) ℂ) (t : ℝ),
      IsStrictlyPositive a ∧ IsStrictlyPositive b ∧
        wassersteinMean t a b = 0 ∧ ¬ IsStrictlyPositive (wassersteinMean t a b) := by
  let a : Matrix (Fin 1) (Fin 1) ℂ := (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
  let b : Matrix (Fin 1) (Fin 1) ℂ := (4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
  have ha : IsStrictlyPositive a := by simpa only [a, one_smul] using isStrictlyPositive_one
  have hb : IsStrictlyPositive b := isStrictlyPositive_smul (by norm_num) isStrictlyPositive_one
  have hw0 : wassersteinMean (-1) a b = 0 := by
    rw [wassersteinMean_smul_one (-1) one_pos (by norm_num), sqrt_four_div_one]
    norm_num
  have hnot : ¬ IsStrictlyPositive (wassersteinMean (-1) a b) := fun hsp ↦
    not_isUnit_zero (hw0 ▸ hsp.isUnit)
  exact ⟨a, b, -1, ha, hb, hw0, hnot⟩

/-- The Wasserstein mean `wassersteinMean t a b` need not be strictly positive for general
`t ∈ ℝ`. -/
theorem not_isStrictlyPositive_wassersteinMean_real :
    ¬ ∀ (A : Type) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
      (a b : A) (t : ℝ), IsStrictlyPositive a → IsStrictlyPositive b →
        IsStrictlyPositive (wassersteinMean t a b) := by
  intro hall
  obtain ⟨a, b, t, ha, hb, _, hnot⟩ := exists_not_isStrictlyPositive_wassersteinMean_finOne
  exact hnot (hall (Matrix (Fin 1) (Fin 1) ℂ) a b t ha hb)

/-- Concrete witness on `Matrix (Fin 1) (Fin 1) ℂ` at `(a, b, s, t) = (1, 4 • 1, -3, 0)` where
`a, b`, `wassersteinMean s a b`, and `wassersteinMean t a b` are strictly positive, the weight
factors `I ∇_s (a⁻¹ # b)` and `I ∇_t (a⁻¹ # b)` are invertible, `s < t`, and `nearOrder a b`
holds, yet `¬ nearOrder (wassersteinMean s a b) (wassersteinMean t a b)`. -/
theorem exists_nearOrder_not_mono_wasserstein_finOne :
    ∃ (a b : Matrix (Fin 1) (Fin 1) ℂ) (s t : ℝ),
      s < t ∧ IsStrictlyPositive a ∧ IsStrictlyPositive b ∧
        IsUnit (arithMean₂ s 1 (CStarAlgebra.geomMean a⁻¹ʳ b)) ∧
        IsUnit (arithMean₂ t 1 (CStarAlgebra.geomMean a⁻¹ʳ b)) ∧
        IsStrictlyPositive (wassersteinMean s a b) ∧
        IsStrictlyPositive (wassersteinMean t a b) ∧
        nearOrder a b ∧ ¬ nearOrder (wassersteinMean s a b) (wassersteinMean t a b) := by
  let a : Matrix (Fin 1) (Fin 1) ℂ := (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
  let b : Matrix (Fin 1) (Fin 1) ℂ := (4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
  have ha : IsStrictlyPositive a := by simpa only [a, one_smul] using isStrictlyPositive_one
  have hb : IsStrictlyPositive b := isStrictlyPositive_smul (by norm_num) isStrictlyPositive_one
  have hws : wassersteinMean (-3) a b = (4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [wassersteinMean_smul_one (-3) one_pos (by norm_num), sqrt_four_div_one]; norm_num
  have hwt : wassersteinMean 0 a b = (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [wassersteinMean_smul_one 0 one_pos (by norm_num), sqrt_four_div_one]; norm_num
  refine ⟨a, b, -3, 0, by norm_num, ha, hb, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isUnit_arithMean₂_smul_one one_pos (by norm_num) (by rw [sqrt_four_div_one]; norm_num)
  · exact isUnit_arithMean₂_smul_one one_pos (by norm_num) (by rw [sqrt_four_div_one]; norm_num)
  · rw [hws]; exact isStrictlyPositive_smul (by norm_num) isStrictlyPositive_one
  · rw [hwt, one_smul]; exact isStrictlyPositive_one
  · rw [nearOrder_smul_one_iff one_pos (by norm_num), sqrt_four_div_one]; norm_num
  · rw [hws, hwt, nearOrder_smul_one_iff (by norm_num) one_pos, sqrt_one_div_four]; norm_num

/-- For arbitrary `s < t` in `ℝ`, `nearOrder a b` does not imply
`nearOrder (wassersteinMean s a b) (wassersteinMean t a b)`, even when both arithmetic-mean
congruence factors are invertible and both Wasserstein means are strictly positive. -/
theorem not_mono_wasserstein_of_nearOrder_real :
    ¬ ∀ (A : Type) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
      (a b : A) (s t : ℝ), s < t →
        IsStrictlyPositive a → IsStrictlyPositive b →
        IsUnit (arithMean₂ s 1 (CStarAlgebra.geomMean a⁻¹ʳ b)) →
        IsUnit (arithMean₂ t 1 (CStarAlgebra.geomMean a⁻¹ʳ b)) →
        IsStrictlyPositive (wassersteinMean s a b) →
        IsStrictlyPositive (wassersteinMean t a b) →
        nearOrder a b →
        nearOrder (wassersteinMean s a b) (wassersteinMean t a b) := by
  intro hall
  obtain ⟨a, b, s, t, hst, ha, hb, hus, hut, hws, hwt, hno, hnot⟩ :=
    exists_nearOrder_not_mono_wasserstein_finOne
  exact hnot (hall (Matrix (Fin 1) (Fin 1) ℂ) a b s t hst ha hb hus hut hws hwt hno)

/-- Concrete witness on `Matrix (Fin 1) (Fin 1) ℂ` at `(a, b, s, t) = (4 • 1, 1, 3, 4)` where
`a, b`, `wassersteinMean s a b`, and `wassersteinMean t a b` are strictly positive, the weight
factors `I ∇_s (a⁻¹ # b)` and `I ∇_t (a⁻¹ # b)` are invertible, `s < t`, and
`nearOrder (wassersteinMean s a b) (wassersteinMean t a b)` holds, yet `¬ nearOrder a b`. -/
theorem exists_mono_wasserstein_not_nearOrder_finOne :
    ∃ (a b : Matrix (Fin 1) (Fin 1) ℂ) (s t : ℝ),
      s < t ∧ IsStrictlyPositive a ∧ IsStrictlyPositive b ∧
        IsUnit (arithMean₂ s 1 (CStarAlgebra.geomMean a⁻¹ʳ b)) ∧
        IsUnit (arithMean₂ t 1 (CStarAlgebra.geomMean a⁻¹ʳ b)) ∧
        IsStrictlyPositive (wassersteinMean s a b) ∧
        IsStrictlyPositive (wassersteinMean t a b) ∧
        nearOrder (wassersteinMean s a b) (wassersteinMean t a b) ∧ ¬ nearOrder a b := by
  let a : Matrix (Fin 1) (Fin 1) ℂ := (4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
  let b : Matrix (Fin 1) (Fin 1) ℂ := (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
  have ha : IsStrictlyPositive a := isStrictlyPositive_smul (by norm_num) isStrictlyPositive_one
  have hb : IsStrictlyPositive b := by simpa only [b, one_smul] using isStrictlyPositive_one
  have hws : wassersteinMean 3 a b = (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [wassersteinMean_smul_one 3 (by norm_num) one_pos, sqrt_one_div_four]; norm_num
  have hwt : wassersteinMean 4 a b = (4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [wassersteinMean_smul_one 4 (by norm_num) one_pos, sqrt_one_div_four]; norm_num
  refine ⟨a, b, 3, 4, by norm_num, ha, hb, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isUnit_arithMean₂_smul_one (by norm_num) one_pos (by rw [sqrt_one_div_four]; norm_num)
  · exact isUnit_arithMean₂_smul_one (by norm_num) one_pos (by rw [sqrt_one_div_four]; norm_num)
  · rw [hws, one_smul]; exact isStrictlyPositive_one
  · rw [hwt]; exact isStrictlyPositive_smul (by norm_num) isStrictlyPositive_one
  · rw [hws, hwt, nearOrder_smul_one_iff one_pos (by norm_num), sqrt_four_div_one]; norm_num
  · rw [nearOrder_smul_one_iff (by norm_num) one_pos, sqrt_one_div_four]; norm_num

/-- For arbitrary `s < t` in `ℝ`, `nearOrder (wassersteinMean s a b) (wassersteinMean t a b)`
does not imply `nearOrder a b`, even when both arithmetic-mean congruence factors are invertible
and both Wasserstein means are strictly positive. -/
theorem not_nearOrder_of_mono_wasserstein_real :
    ¬ ∀ (A : Type) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
      (a b : A) (s t : ℝ), s < t →
        IsStrictlyPositive a → IsStrictlyPositive b →
        IsUnit (arithMean₂ s 1 (CStarAlgebra.geomMean a⁻¹ʳ b)) →
        IsUnit (arithMean₂ t 1 (CStarAlgebra.geomMean a⁻¹ʳ b)) →
        IsStrictlyPositive (wassersteinMean s a b) →
        IsStrictlyPositive (wassersteinMean t a b) →
        nearOrder (wassersteinMean s a b) (wassersteinMean t a b) →
        nearOrder a b := by
  intro hall
  obtain ⟨a, b, s, t, hst, ha, hb, hus, hut, hws, hwt, hwno, hnot⟩ :=
    exists_mono_wasserstein_not_nearOrder_finOne
  exact hnot (hall (Matrix (Fin 1) (Fin 1) ℂ) a b s t hst ha hb hus hut hws hwt hwno)

/-- Sharp repair for Wasserstein parameter monotonicity: for any `s < t` in `ℝ`, provided
`arithMean₂ s 1 (CStarAlgebra.geomMean a⁻¹ʳ b)` and
`arithMean₂ t 1 (CStarAlgebra.geomMean a⁻¹ʳ b)` are both strictly positive,
`nearOrder a b ↔ nearOrder (wassersteinMean s a b) (wassersteinMean t a b)`. -/
theorem nearOrder_iff_wasserstein_mono_of_isStrictlyPositive {s t : ℝ} (hst : s < t) {a b : A}
    (ha : IsStrictlyPositive a)
    (hs : IsStrictlyPositive (arithMean₂ s 1 (CStarAlgebra.geomMean a⁻¹ʳ b)))
    (ht : IsStrictlyPositive (arithMean₂ t 1 (CStarAlgebra.geomMean a⁻¹ʳ b))) :
    nearOrder a b ↔ nearOrder (wassersteinMean s a b) (wassersteinMean t a b) := by
  let c : A := CStarAlgebra.geomMean a⁻¹ʳ b
  have hcomm : Commute (arithMean₂ s 1 c) (arithMean₂ t 1 c) :=
    commute_arithMean₂_one_left s t c
  have hsub : arithMean₂ t 1 c - arithMean₂ s 1 c = (t - s) • (c - 1) := by
    simp only [arithMean₂_def, smul_sub, sub_smul, one_smul]
    abel
  have hts : 0 < t - s := sub_pos.mpr hst
  have hle_iff : (1 : A) ≤ c ↔ arithMean₂ s 1 c ≤ arithMean₂ t 1 c := by
    rw [← sub_nonneg (a := c), ← sub_nonneg (a := arithMean₂ t 1 c), hsub]
    refine ⟨fun h ↦ smul_nonneg hts.le h, fun h ↦ ?_⟩
    have h1 := smul_le_smul_of_nonneg_left h (inv_pos.mpr hts).le
    rwa [smul_zero, smul_smul, inv_mul_cancel₀ hts.ne', one_smul] at h1
  calc nearOrder a b
      ↔ (1 : A) ≤ c := nearOrder_iff a b
    _ ↔ arithMean₂ s 1 c ≤ arithMean₂ t 1 c := hle_iff
    _ ↔ nearOrder (wassersteinMean s a b) (wassersteinMean t a b) := by
        rw [wassersteinMean_def, wassersteinMean_def]
        exact nearOrder_conj_iff_le_of_commute hs ht hcomm ha

/-- Three-way characterization of `nearOrder a b` via parameter monotonicity of
`spectralGeomMean` and `wassersteinMean` for arbitrary `s < t` under strict positivity of the
two Wasserstein congruence factors. -/
theorem nearOrder_spectral_wasserstein_tfae_of_isStrictlyPositive {s t : ℝ} (hst : s < t)
    {a b : A} (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b)
    (hs : IsStrictlyPositive (arithMean₂ s 1 (CStarAlgebra.geomMean a⁻¹ʳ b)))
    (ht : IsStrictlyPositive (arithMean₂ t 1 (CStarAlgebra.geomMean a⁻¹ʳ b))) :
    [ nearOrder a b,
      nearOrder (spectralGeomMean s a b) (spectralGeomMean t a b),
      nearOrder (wassersteinMean s a b) (wassersteinMean t a b) ].TFAE := by
  tfae_have 1 ↔ 2 := spectralGeomMean_nearOrder_iff hst ha hb
  tfae_have 1 ↔ 3 := nearOrder_iff_wasserstein_mono_of_isStrictlyPositive hst ha hs ht
  tfae_finish

/-- For parameters `0 ≤ s < t ≤ 1` and strictly positive `a, b`, near-order `a ⪯ b` is
equivalent to parameter monotonicity of both `spectralGeomMean` and `wassersteinMean`. -/
theorem nearOrder_spectral_wasserstein_tfae_Icc {s t : ℝ} (hs0 : 0 ≤ s) (hst : s < t)
    (ht1 : t ≤ 1) {a b : A} (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b) :
    [ nearOrder a b,
      nearOrder (spectralGeomMean s a b) (spectralGeomMean t a b),
      nearOrder (wassersteinMean s a b) (wassersteinMean t a b) ].TFAE := by
  have hc := CStarAlgebra.geomMean_isStrictlyPositive ha.ringInverse hb
  have hs := isStrictlyPositive_arithMean₂ ⟨hs0, hst.le.trans ht1⟩ isStrictlyPositive_one hc
  have ht := isStrictlyPositive_arithMean₂ ⟨hs0.trans hst.le, ht1⟩ isStrictlyPositive_one hc
  exact nearOrder_spectral_wasserstein_tfae_of_isStrictlyPositive hst ha hb hs ht

end ParameterMonotonicityAndErratumTwo

section VariableMonotonicity

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma commute_geomMean_inv_of_isSelfAdjoint {a b c : A} (ha : IsStrictlyPositive a)
    (hb : IsStrictlyPositive b) (hc : IsStrictlyPositive c)
    (hsa : IsSelfAdjoint (CFC.sqrt (CFC.conjSqrt a b) * a⁻¹ʳ * CFC.sqrt (CFC.conjSqrt a c))) :
    Commute (CStarAlgebra.geomMean a⁻¹ʳ b) (CStarAlgebra.geomMean a⁻¹ʳ c) := by
  let x : A := CStarAlgebra.geomMean a⁻¹ʳ b
  let y : A := CStarAlgebra.geomMean a⁻¹ʳ c
  have hx : IsStrictlyPositive x := CStarAlgebra.geomMean_isStrictlyPositive ha.ringInverse hb
  have hy : IsStrictlyPositive y := CStarAlgebra.geomMean_isStrictlyPositive ha.ringInverse hc
  have hxy_eq : x * y =
      CFC.conjSqrt a⁻¹ʳ (CFC.sqrt (CFC.conjSqrt a b) * a⁻¹ʳ * CFC.sqrt (CFC.conjSqrt a c)) := by
    dsimp only [x, y]
    rw [geomMean_inv_eq_conjSqrt_opFidelity ha, geomMean_inv_eq_conjSqrt_opFidelity ha,
      opFidelity_def, opFidelity_def, CFC.conjSqrt_apply, CFC.conjSqrt_apply, CFC.conjSqrt_apply]
    calc CFC.sqrt a⁻¹ʳ * CFC.sqrt (CFC.conjSqrt a b) * CFC.sqrt a⁻¹ʳ *
          (CFC.sqrt a⁻¹ʳ * CFC.sqrt (CFC.conjSqrt a c) * CFC.sqrt a⁻¹ʳ)
        = CFC.sqrt a⁻¹ʳ * (CFC.sqrt (CFC.conjSqrt a b) * (CFC.sqrt a⁻¹ʳ * CFC.sqrt a⁻¹ʳ) *
            CFC.sqrt (CFC.conjSqrt a c)) * CFC.sqrt a⁻¹ʳ := by simp only [mul_assoc]
      _ = CFC.sqrt a⁻¹ʳ * (CFC.sqrt (CFC.conjSqrt a b) * a⁻¹ʳ * CFC.sqrt (CFC.conjSqrt a c)) *
            CFC.sqrt a⁻¹ʳ := by
          rw [CFC.sqrt_mul_sqrt_self a⁻¹ʳ ha.ringInverse.nonneg]
  have hsa_xy : IsSelfAdjoint (x * y) := by
    rw [hxy_eq, CFC.conjSqrt_apply, isSelfAdjoint_iff, star_mul, star_mul,
      (CFC.sqrt_nonneg (a := a⁻¹ʳ)).isSelfAdjoint.star_eq, hsa.star_eq]
    simp only [mul_assoc]
  change x * y = y * x
  calc x * y = star (x * y) := hsa_xy.star_eq.symm
    _ = star y * star x := star_mul x y
    _ = y * x := by rw [hy.isSelfAdjoint.star_eq, hx.isSelfAdjoint.star_eq]

private lemma commute_rpow_of_commute {x y : A} (hx : IsStrictlyPositive x)
    (hy : IsStrictlyPositive y) (hcomm : Commute x y) (t : ℝ) :
    Commute (x ^ t) (y ^ t) := by
  have hcx : ContinuousOn (fun r : ℝ ↦ r ^ t) (spectrum ℝ x) :=
    ContinuousOn.rpow_const continuousOn_id fun r hr ↦ Or.inl (hx.spectrum_pos hr).ne'
  have hcy : ContinuousOn (fun r : ℝ ↦ r ^ t) (spectrum ℝ y) :=
    ContinuousOn.rpow_const continuousOn_id fun r hr ↦ Or.inl (hy.spectrum_pos hr).ne'
  rw [CFC.rpow_eq_cfc_real hx.nonneg, CFC.rpow_eq_cfc_real hy.nonneg]
  exact commute_cfc_of_commute hx.isSelfAdjoint hy.isSelfAdjoint hcomm _ _ hcx hcy

private lemma geomMean_inv_le_and_commute {a b c : A} (ha : IsStrictlyPositive a)
    (hb : IsStrictlyPositive b) (hc : IsStrictlyPositive c)
    (hsa : IsSelfAdjoint (CFC.sqrt (CFC.conjSqrt a b) * a⁻¹ʳ * CFC.sqrt (CFC.conjSqrt a c)))
    (hbc : b ≤ c) :
    IsStrictlyPositive (CStarAlgebra.geomMean a⁻¹ʳ b) ∧
      IsStrictlyPositive (CStarAlgebra.geomMean a⁻¹ʳ c) ∧
      CStarAlgebra.geomMean a⁻¹ʳ b ≤ CStarAlgebra.geomMean a⁻¹ʳ c ∧
      Commute (CStarAlgebra.geomMean a⁻¹ʳ b) (CStarAlgebra.geomMean a⁻¹ʳ c) := by
  refine ⟨CStarAlgebra.geomMean_isStrictlyPositive ha.ringInverse hb,
    CStarAlgebra.geomMean_isStrictlyPositive ha.ringInverse hc, ?_,
    commute_geomMean_inv_of_isSelfAdjoint ha hb hc hsa⟩
  rw [← metricGeomMean_half, ← metricGeomMean_half]
  exact metricGeomMean_mono_right ⟨by norm_num, by norm_num⟩ hbc

/-- Right-variable near-order monotonicity of `spectralGeomMean` for `t ∈ (0, 1]` when
`(a^{1/2} b a^{1/2})^{1/2} a⁻¹ (a^{1/2} c a^{1/2})^{1/2}` is self-adjoint. -/
theorem spectralGeomMean_nearOrder_mono_right {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) {a b c : A}
    (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b) (hc : IsStrictlyPositive c)
    (hsa : IsSelfAdjoint (CFC.sqrt (CFC.conjSqrt a b) * a⁻¹ʳ * CFC.sqrt (CFC.conjSqrt a c)))
    (hbc : b ≤ c) :
    nearOrder (spectralGeomMean t a b) (spectralGeomMean t a c) := by
  obtain ⟨hx, hy, hxy, hcomm⟩ := geomMean_inv_le_and_commute ha hb hc hsa hbc
  have hle_t := CFC.rpow_le_rpow ⟨ht.1.le, ht.2⟩ hxy
  have hcomm_t := commute_rpow_of_commute hx hy hcomm t
  rw [spectralGeomMean_def, spectralGeomMean_def]
  exact (nearOrder_conj_iff_le_of_commute (hx.rpow _ t) (hy.rpow _ t) hcomm_t ha).mp hle_t

/-- Right-variable near-order antitonicity of `spectralGeomMean` for `t ∈ [-1, 0)` when
`(a^{1/2} b a^{1/2})^{1/2} a⁻¹ (a^{1/2} c a^{1/2})^{1/2}` is self-adjoint. -/
theorem spectralGeomMean_nearOrder_anti_right {t : ℝ} (ht : t ∈ Ico (-1 : ℝ) 0) {a b c : A}
    (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b) (hc : IsStrictlyPositive c)
    (hsa : IsSelfAdjoint (CFC.sqrt (CFC.conjSqrt a b) * a⁻¹ʳ * CFC.sqrt (CFC.conjSqrt a c)))
    (hbc : b ≤ c) :
    nearOrder (spectralGeomMean t a c) (spectralGeomMean t a b) := by
  obtain ⟨hx, hy, hxy, hcomm⟩ := geomMean_inv_le_and_commute ha hb hc hsa hbc
  have hle_t := rpow_le_rpow_of_mem_Icc_neg_one_zero ⟨ht.1, ht.2.le⟩ hx hxy
  have hcomm_t := commute_rpow_of_commute hy hx hcomm.symm t
  rw [spectralGeomMean_def, spectralGeomMean_def]
  exact (nearOrder_conj_iff_le_of_commute (hy.rpow _ t) (hx.rpow _ t) hcomm_t ha).mp hle_t

/-- Right-variable near-order monotonicity of `wassersteinMean` for `t ∈ (0, 1]` when
`(a^{1/2} b a^{1/2})^{1/2} a⁻¹ (a^{1/2} c a^{1/2})^{1/2}` is self-adjoint. -/
theorem wassersteinMean_nearOrder_mono_right {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) {a b c : A}
    (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b) (hc : IsStrictlyPositive c)
    (hsa : IsSelfAdjoint (CFC.sqrt (CFC.conjSqrt a b) * a⁻¹ʳ * CFC.sqrt (CFC.conjSqrt a c)))
    (hbc : b ≤ c) :
    nearOrder (wassersteinMean t a b) (wassersteinMean t a c) := by
  obtain ⟨hx, hy, hxy, hcomm⟩ := geomMean_inv_le_and_commute ha hb hc hsa hbc
  have htIcc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  have hwx := isStrictlyPositive_arithMean₂ htIcc isStrictlyPositive_one hx
  have hwy := isStrictlyPositive_arithMean₂ htIcc isStrictlyPositive_one hy
  have hle_w : arithMean₂ t 1 (CStarAlgebra.geomMean a⁻¹ʳ b) ≤
      arithMean₂ t 1 (CStarAlgebra.geomMean a⁻¹ʳ c) :=
    arithMean₂_mono htIcc le_rfl hxy
  have hcomm_w : Commute (arithMean₂ t 1 (CStarAlgebra.geomMean a⁻¹ʳ b))
      (arithMean₂ t 1 (CStarAlgebra.geomMean a⁻¹ʳ c)) := by
    rw [arithMean₂_def, arithMean₂_def]
    exact ((Commute.one_left _).smul_left _).smul_right _ |>.add_left
      (((Commute.one_right _).smul_right _).smul_left _) |>.add_right
      (((Commute.one_left _).smul_left _).smul_right _ |>.add_left
        ((hcomm.smul_left _).smul_right _))
  rw [wassersteinMean_def, wassersteinMean_def]
  exact (nearOrder_conj_iff_le_of_commute hwx hwy hcomm_w ha).mp hle_w

end VariableMonotonicity

section SpectralToWasserstein

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma rpow_le_arithMean₂_one_left {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {c : A}
    (hc : IsStrictlyPositive c) : c ^ t ≤ arithMean₂ t 1 c := by
  obtain (_ | _) := subsingleton_or_nontrivial A
  · rw [Subsingleton.elim (c ^ t) 0, Subsingleton.elim (arithMean₂ t 1 c) 0]
  · have hcont_pow : ContinuousOn (fun x : ℝ ↦ x ^ t) (spectrum ℝ c) :=
      ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (hc.spectrum_pos hx).ne'
    have hcont_lin : ContinuousOn (fun x : ℝ ↦ (1 - t) + t * x) (spectrum ℝ c) :=
      (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
    have hrhs : arithMean₂ t (1 : A) c = cfc (fun x : ℝ ↦ (1 - t) + t * x) c := by
      rw [arithMean₂_def, cfc_const_add (1 - t) (fun x : ℝ ↦ t * x) c
          ((continuous_const.mul continuous_id).continuousOn) hc.isSelfAdjoint,
        cfc_const_mul t (fun x : ℝ ↦ x) c continuousOn_id,
        cfc_id' ℝ c hc.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]
    rw [CFC.rpow_eq_cfc_real hc.nonneg, hrhs,
      cfc_le_iff _ _ c hcont_pow hcont_lin hc.isSelfAdjoint]
    intro x hx
    simpa only [Real.one_rpow, one_mul, mul_one] using
      Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr ht.2) ht.1 zero_le_one
        (hc.spectrum_pos hx).le (sub_add_cancel 1 t)

/-- For `t ∈ [0, 1]` and strictly positive `a, b`, the spectral geometric mean is near-ordered
below the Wasserstein mean: `nearOrder (spectralGeomMean t a b) (wassersteinMean t a b)`. -/
theorem spectralGeomMean_nearOrder_wassersteinMean {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {a b : A} (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b) :
    nearOrder (spectralGeomMean t a b) (wassersteinMean t a b) := by
  let c : A := CStarAlgebra.geomMean a⁻¹ʳ b
  have hc : IsStrictlyPositive c := CStarAlgebra.geomMean_isStrictlyPositive ha.ringInverse hb
  have hle : c ^ t ≤ arithMean₂ t 1 c := rpow_le_arithMean₂_one_left ht hc
  have hcomm_c : Commute (c ^ t) c := by
    have hcont : ContinuousOn (fun r : ℝ ↦ r ^ t) (spectrum ℝ c) :=
      ContinuousOn.rpow_const continuousOn_id fun r hr ↦ Or.inl (hc.spectrum_pos hr).ne'
    rw [CFC.rpow_eq_cfc_real hc.nonneg]
    conv_rhs => rw [← cfc_id' ℝ c hc.isSelfAdjoint]
    exact commute_cfc_of_commute hc.isSelfAdjoint hc.isSelfAdjoint (Commute.refl c) _ id hcont
      continuousOn_id
  have hcomm : Commute (c ^ t) (arithMean₂ t 1 c) := by
    rw [arithMean₂_def]
    exact ((Commute.one_right _).smul_right _).add_right (hcomm_c.smul_right _)
  have hct := hc.rpow c t
  have hw := isStrictlyPositive_arithMean₂ ht isStrictlyPositive_one hc
  rw [spectralGeomMean_def, wassersteinMean_def]
  exact (nearOrder_conj_iff_le_of_commute hct hw hcomm ha).mp hle

/-- Characterization of the Loewner order via the midpoint spectral geometric mean with inverted
left argument: `1 ≤ spectralGeomMean (1 / 2) a⁻¹ʳ b ↔ a ≤ b`. -/
theorem one_le_spectralGeomMean_half_inv_iff {a b : A}
    (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b) :
    (1 : A) ≤ spectralGeomMean (1 / 2 : ℝ) a⁻¹ʳ b ↔ a ≤ b := by
  let m : A := CStarAlgebra.geomMean a b
  have hm : IsStrictlyPositive m := CStarAlgebra.geomMean_isStrictlyPositive ha hb
  have hmid := (CFC.isStrictlyPositive_conjSqrt_iff a⁻¹ʳ b ha.ringInverse).mpr hb
  have hsp_eq : spectralGeomMean (1 / 2 : ℝ) a⁻¹ʳ b = CFC.conjSqrt m a⁻¹ʳ := by
    rw [spectralGeomMean_def, Ring.inverse_inverse ha.isUnit, ← CFC.sqrt_eq_rpow,
      CFC.conjSqrt_apply]
  have hconj_m : CFC.conjSqrt a⁻¹ʳ m = CFC.sqrt (CFC.conjSqrt a⁻¹ʳ b) := by
    dsimp only [m]
    rw [CStarAlgebra.geomMean_def, CFC.conjSqrt_ringInverse_conjSqrt a _ ha]
  calc (1 : A) ≤ spectralGeomMean (1 / 2 : ℝ) a⁻¹ʳ b
      ↔ (1 : A) ≤ CFC.conjSqrt m a⁻¹ʳ := by rw [hsp_eq]
    _ ↔ CFC.conjSqrt m⁻¹ʳ (1 : A) ≤ CFC.conjSqrt m⁻¹ʳ (CFC.conjSqrt m a⁻¹ʳ) :=
        ⟨CFC.conjSqrt_le_conjSqrt, fun h ↦ by
          simpa only [CFC.conjSqrt_conjSqrt_ringInverse m _ hm] using
            CFC.conjSqrt_le_conjSqrt (c := m) h⟩
    _ ↔ m⁻¹ʳ ≤ a⁻¹ʳ := by
        rw [CFC.conjSqrt_one m⁻¹ʳ hm.ringInverse.nonneg,
          CFC.conjSqrt_ringInverse_conjSqrt m a⁻¹ʳ hm]
    _ ↔ a ≤ m := ringInverse_le_ringInverse_iff hm ha
    _ ↔ CFC.conjSqrt a⁻¹ʳ a ≤ CFC.conjSqrt a⁻¹ʳ m :=
        ⟨CFC.conjSqrt_le_conjSqrt, fun h ↦ by
          simpa only [CFC.conjSqrt_conjSqrt_ringInverse a _ ha] using
            CFC.conjSqrt_le_conjSqrt (c := a) h⟩
    _ ↔ (1 : A) ≤ CFC.sqrt (CFC.conjSqrt a⁻¹ʳ b) := by
        rw [CFC.conjSqrt_ringInverse_self a ha, hconj_m]
    _ ↔ (1 : A) ≤ CFC.conjSqrt a⁻¹ʳ b := by
        rw [CFC.sqrt_eq_rpow]
        exact one_le_rpow_iff_of_pos hmid (by norm_num)
    _ ↔ CFC.conjSqrt a (1 : A) ≤ CFC.conjSqrt a (CFC.conjSqrt a⁻¹ʳ b) :=
        ⟨CFC.conjSqrt_le_conjSqrt, fun h ↦ by
          simpa only [CFC.conjSqrt_ringInverse_conjSqrt a _ ha] using
            CFC.conjSqrt_le_conjSqrt (c := a⁻¹ʳ) h⟩
    _ ↔ a ≤ b := by
        rw [CFC.conjSqrt_one a ha.nonneg, CFC.conjSqrt_conjSqrt_ringInverse a b ha]

/-- For strictly positive `a ≤ b`, `1 ≤ wassersteinMean (1 / 2) a⁻¹ʳ b`. -/
theorem one_le_wassersteinMean_half_inv_of_le {a b : A}
    (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b) (hab : a ≤ b) :
    (1 : A) ≤ wassersteinMean (1 / 2 : ℝ) a⁻¹ʳ b := by
  have h1 : (1 : A) ≤ spectralGeomMean (1 / 2 : ℝ) a⁻¹ʳ b :=
    (one_le_spectralGeomMean_half_inv_iff ha hb).mpr hab
  have hsp := spectralGeomMean_isStrictlyPositive (1 / 2 : ℝ) ha.ringInverse hb
  have hw := wassersteinMean_isStrictlyPositive (t := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩
    ha.ringInverse hb
  have hnear := spectralGeomMean_nearOrder_wassersteinMean (t := (1 / 2 : ℝ))
    ⟨by norm_num, by norm_num⟩ ha.ringInverse hb
  exact (one_nearOrder_iff hw).mp (near_trans_left isStrictlyPositive_one hsp hw h1 hnear)

/-- For `t ∈ [0, 1]` and strictly positive `a, b`, congruence by `a^{1/2}` preserves the
near-order between the spectral geometric mean and the Wasserstein mean:
`nearOrder (CFC.conjSqrt a (spectralGeomMean t a b)) (CFC.conjSqrt a (wassersteinMean t a b))`. -/
theorem conjSqrt_spectralGeomMean_nearOrder_wassersteinMean {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {a b : A} (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b) :
    nearOrder (CFC.conjSqrt a (spectralGeomMean t a b))
      (CFC.conjSqrt a (wassersteinMean t a b)) := by
  let c : A := CStarAlgebra.geomMean a⁻¹ʳ b
  let x : A := c ^ t
  let y : A := arithMean₂ t 1 c
  have hc : IsStrictlyPositive c := CStarAlgebra.geomMean_isStrictlyPositive ha.ringInverse hb
  have hx : IsStrictlyPositive x := hc.rpow c t
  have hy : IsStrictlyPositive y := isStrictlyPositive_arithMean₂ ht isStrictlyPositive_one hc
  have hle : CFC.conjSqrt a x ≤ CFC.conjSqrt a y :=
    CFC.conjSqrt_le_conjSqrt (rpow_le_arithMean₂_one_left ht hc)
  have hcx : IsStrictlyPositive (CFC.conjSqrt a x) :=
    (CFC.isStrictlyPositive_conjSqrt_iff a x ha).mpr hx
  have hcy : IsStrictlyPositive (CFC.conjSqrt a y) :=
    (CFC.isStrictlyPositive_conjSqrt_iff a y ha).mpr hy
  have hsq : nearOrder ((CFC.conjSqrt a x) ^ (2 : ℝ)) ((CFC.conjSqrt a y) ^ (2 : ℝ)) :=
    nearOrder_rpow_of_one_le (by norm_num : (1 : ℝ) ≤ 2) hcx hcy (nearOrder_of_le hcx hle)
  have conjSqrt_sq (z : A) (hz : 0 ≤ z) :
      (CFC.conjSqrt a z) ^ (2 : ℝ) = CFC.conjSqrt a (z * a * z) := by
    have hcz : 0 ≤ CFC.conjSqrt a z := by
      simpa only [map_zero] using CFC.conjSqrt_le_conjSqrt (c := a) hz
    rw [← show ((2 : ℕ) : ℝ) = 2 by norm_num, CFC.rpow_natCast _ 2 hcz, sq,
      CFC.conjSqrt_apply, CFC.conjSqrt_apply]
    calc CFC.sqrt a * z * CFC.sqrt a * (CFC.sqrt a * z * CFC.sqrt a)
        = CFC.sqrt a * (z * (CFC.sqrt a * CFC.sqrt a) * z) * CFC.sqrt a := by
          simp only [mul_assoc]
      _ = CFC.sqrt a * (z * a * z) * CFC.sqrt a := by rw [CFC.sqrt_mul_sqrt_self a ha.nonneg]
  rwa [conjSqrt_sq x hx.nonneg, conjSqrt_sq y hy.nonneg, ← spectralGeomMean_def,
    ← wassersteinMean_def] at hsq

end SpectralToWasserstein

section OperatorFidelityProposition

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Operator fidelity commutes with ring inversion when the left argument is strictly
positive: `(opFidelity a b)⁻¹ʳ = opFidelity a⁻¹ʳ b⁻¹ʳ`. -/
theorem opFidelity_ringInverse {a b : A} (ha : IsStrictlyPositive a) :
    (opFidelity a b)⁻¹ʳ = opFidelity a⁻¹ʳ b⁻¹ʳ := by
  rw [opFidelity_def, opFidelity_def, ← CFC.sqrt_ringInverse, CFC.ringInverse_conjSqrt a b ha]

private lemma ringInverse_rpow {x : A} (hx : IsStrictlyPositive x) (p : ℝ) :
    (x⁻¹ʳ) ^ p = (x ^ p)⁻¹ʳ := by
  rw [CFC.inverse_rpow x p hx, CFC.inverse_eq_rpow_neg_one hx, CFC.rpow_rpow x (-1) p hx,
    neg_one_mul]

private lemma opFidelity_step {a b : A} (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b)
    (h : nearOrder (a ^ (1 / 2 : ℝ)) (opFidelity a b)) :
    nearOrder a (opFidelity (a ^ 2) b) := by
  have h1 := nearOrder_rpow_of_one_le (by norm_num : (1 : ℝ) ≤ 2)
    (ha.rpow a (1 / 2)) (opFidelity_isStrictlyPositive ha hb) h
  have hlhs : (a ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = a := by
    rw [CFC.rpow_rpow a (1 / 2) 2 ha, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
      CFC.rpow_one a ha.nonneg]
  have hrhs : (opFidelity a b) ^ (2 : ℝ) = CFC.conjSqrt a b := by
    have hconj_nn : 0 ≤ CFC.conjSqrt a b := by
      simpa only [map_zero] using CFC.conjSqrt_le_conjSqrt (c := a) hb.nonneg
    rw [opFidelity_def, ← show ((2 : ℕ) : ℝ) = 2 by norm_num,
      CFC.rpow_natCast _ 2 (CFC.sqrt_nonneg _), CFC.sq_sqrt _ hconj_nn]
  rw [hlhs, hrhs, nearOrder_iff] at h1
  have hgeom : CStarAlgebra.geomMean a⁻¹ʳ (CFC.conjSqrt a b) =
      CFC.conjSqrt a⁻¹ʳ (opFidelity (a ^ 2) b) := by
    rw [CStarAlgebra.geomMean_def, Ring.inverse_inverse ha.isUnit, opFidelity_def]
    congr 2
    rw [CFC.conjSqrt_apply, CFC.conjSqrt_apply, CFC.conjSqrt_apply, CFC.sqrt_sq a ha.nonneg]
    calc CFC.sqrt a * (CFC.sqrt a * b * CFC.sqrt a) * CFC.sqrt a
        = (CFC.sqrt a * CFC.sqrt a) * b * (CFC.sqrt a * CFC.sqrt a) := by
          simp only [mul_assoc]
      _ = a * b * a := by rw [CFC.sqrt_mul_sqrt_self a ha.nonneg]
  rw [hgeom] at h1
  have hle : a ≤ opFidelity (a ^ 2) b := by
    have hconj := CFC.conjSqrt_le_conjSqrt (c := a) h1
    rwa [CFC.conjSqrt_one a ha.nonneg, CFC.conjSqrt_conjSqrt_ringInverse a _ ha] at hconj
  exact nearOrder_of_le ha hle

/-- Dyadic power iteration of the left fidelity inequality for all `n : ℕ`:
`nearOrder (a ^ (1 / 2)) (opFidelity a b)` implies
`nearOrder (a ^ ((2 : ℝ) ^ ((n : ℤ) - 1))) (opFidelity (a ^ (2 ^ n)) b)`. -/
theorem rpow_opFidelity_pow_nearOrder {a b : A} (ha : IsStrictlyPositive a)
    (hb : IsStrictlyPositive b) (h : nearOrder (a ^ (1 / 2 : ℝ)) (opFidelity a b)) :
    ∀ n : ℕ, nearOrder (a ^ ((2 : ℝ) ^ ((n : ℤ) - 1))) (opFidelity (a ^ (2 ^ n)) b)
  | 0 => by
    simpa only [CharP.cast_eq_zero, zero_sub, zpow_neg_one, one_div, pow_zero, pow_one] using h
  | n + 1 => by
    have ih := rpow_opFidelity_pow_nearOrder ha hb h n
    have han : IsStrictlyPositive (a ^ (2 ^ n)) := by
      rw [← CFC.rpow_natCast a (2 ^ n) ha.nonneg]
      exact ha.rpow a _
    have hhalf : (a ^ (2 ^ n)) ^ (1 / 2 : ℝ) = a ^ ((2 : ℝ) ^ ((n : ℤ) - 1)) := by
      rw [← CFC.rpow_natCast a (2 ^ n) ha.nonneg, CFC.rpow_rpow a _ (1 / 2) ha]
      congr 1
      rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast (2 : ℝ) n,
        show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℤ) by norm_num,
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), sub_eq_add_neg]
    have hstep := opFidelity_step han hb (by rwa [hhalf])
    have hexp2 : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ (((n + 1 : ℕ) : ℤ) - 1) := by
      rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega, zpow_natCast]
      norm_cast
    have hlhs : a ^ (2 ^ n) = a ^ ((2 : ℝ) ^ (((n + 1 : ℕ) : ℤ) - 1)) := by
      rw [← CFC.rpow_natCast a (2 ^ n) ha.nonneg, hexp2]
    have hrhs : (a ^ (2 ^ n)) ^ 2 = a ^ (2 ^ (n + 1)) := by
      rw [← pow_mul, mul_comm, ← pow_succ']
    conv_lhs at hstep => rw [hlhs]
    conv_rhs at hstep => rw [hrhs]
    exact hstep

/-- Dyadic power iteration of the left fidelity inequality for `1 ≤ n`:
`nearOrder (a ^ (1 / 2)) (opFidelity a b)` implies
`nearOrder (a ^ ((2 : ℕ) ^ (n - 1))) (opFidelity (a ^ (2 ^ n)) b)`. -/
theorem pow_opFidelity_pow_nearOrder {a b : A} (ha : IsStrictlyPositive a)
    (hb : IsStrictlyPositive b) (h : nearOrder (a ^ (1 / 2 : ℝ)) (opFidelity a b))
    {n : ℕ} (hn : 1 ≤ n) :
    nearOrder (a ^ ((2 : ℕ) ^ (n - 1))) (opFidelity (a ^ (2 ^ n)) b) := by
  have h1 := rpow_opFidelity_pow_nearOrder ha hb h n
  have hexp : (2 : ℝ) ^ ((n : ℤ) - 1) = (((2 : ℕ) ^ (n - 1) : ℕ) : ℝ) := by
    rw [show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega, zpow_natCast]
    norm_cast
  rwa [hexp, CFC.rpow_natCast a ((2 : ℕ) ^ (n - 1)) ha.nonneg] at h1

/-- Dyadic power iteration of the right fidelity inequality for all `n : ℕ`:
`nearOrder (opFidelity b a) (b ^ (1 / 2))` implies
`nearOrder (opFidelity (b ^ (2 ^ n)) a) (b ^ ((2 : ℝ) ^ ((n : ℤ) - 1)))`. -/
theorem opFidelity_pow_rpow_nearOrder {a b : A} (ha : IsStrictlyPositive a)
    (hb : IsStrictlyPositive b) (h : nearOrder (opFidelity b a) (b ^ (1 / 2 : ℝ))) :
    ∀ n : ℕ, nearOrder (opFidelity (b ^ (2 ^ n)) a) (b ^ ((2 : ℝ) ^ ((n : ℤ) - 1))) := by
  have hinv : nearOrder ((b⁻¹ʳ) ^ (1 / 2 : ℝ)) (opFidelity b⁻¹ʳ a⁻¹ʳ) := by
    rw [ringInverse_rpow hb (1 / 2), ← opFidelity_ringInverse hb]
    exact (nearOrder_ringInverse_iff (opFidelity_isStrictlyPositive hb ha)
      (hb.rpow b (1 / 2))).mpr h
  intro n
  have h1 := rpow_opFidelity_pow_nearOrder hb.ringInverse ha.ringInverse hinv n
  have hbn : IsStrictlyPositive (b ^ (2 ^ n)) := by
    rw [← CFC.rpow_natCast b (2 ^ n) hb.nonneg]
    exact hb.rpow b _
  have hpow_inv : (b⁻¹ʳ) ^ (2 ^ n) = (b ^ (2 ^ n))⁻¹ʳ := by
    rw [← CFC.rpow_natCast b⁻¹ʳ (2 ^ n) hb.ringInverse.nonneg,
      ← CFC.rpow_natCast b (2 ^ n) hb.nonneg, ringInverse_rpow hb _]
  have hrhs_inv : (b⁻¹ʳ) ^ ((2 : ℝ) ^ ((n : ℤ) - 1)) =
      (b ^ ((2 : ℝ) ^ ((n : ℤ) - 1)))⁻¹ʳ :=
    ringInverse_rpow hb _
  rw [hpow_inv, ← opFidelity_ringInverse hbn, hrhs_inv] at h1
  exact (nearOrder_ringInverse_iff (opFidelity_isStrictlyPositive hbn ha)
    (hb.rpow b _)).mp h1

/-- Dyadic power iteration of the right fidelity inequality for `1 ≤ n`:
`nearOrder (opFidelity b a) (b ^ (1 / 2))` implies
`nearOrder (opFidelity (b ^ (2 ^ n)) a) (b ^ ((2 : ℕ) ^ (n - 1)))`. -/
theorem opFidelity_pow_pow_nearOrder {a b : A} (ha : IsStrictlyPositive a)
    (hb : IsStrictlyPositive b) (h : nearOrder (opFidelity b a) (b ^ (1 / 2 : ℝ)))
    {n : ℕ} (hn : 1 ≤ n) :
    nearOrder (opFidelity (b ^ (2 ^ n)) a) (b ^ ((2 : ℕ) ^ (n - 1))) := by
  have h1 := opFidelity_pow_rpow_nearOrder ha hb h n
  have hexp : (2 : ℝ) ^ ((n : ℤ) - 1) = (((2 : ℕ) ^ (n - 1) : ℕ) : ℝ) := by
    rw [show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega, zpow_natCast]
    norm_cast
  rwa [hexp, CFC.rpow_natCast b ((2 : ℕ) ^ (n - 1)) hb.nonneg] at h1

end OperatorFidelityProposition

end Papers.arxiv_2407_07438
