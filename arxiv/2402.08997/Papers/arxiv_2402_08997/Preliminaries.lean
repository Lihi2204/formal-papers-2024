module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelilah Karara, Mohamed Rossafi,
   "K-biframes in Hilbert spaces", arXiv:2402.08997, https://arxiv.org/abs/2402.08997. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.DouglasFactorization
public import PaperLib.Analysis.InnerProductSpace.MoorePenrose

import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Preliminaries for `$K$`-Biframes in Hilbert Spaces

This module formalizes the operator-theoretic preliminaries from Section 2 of Abdelilah Karara
and Mohamed Rossafi, *$K$-biframes in Hilbert spaces* (`arXiv:2402.08997`):

* Closed-range injectivity characterization (Theorem 2.3): an operator `T : H →L[ℂ] H` is
  injective with closed range if and only if `∃ c > 0, ∀ x, c * ‖x‖ ^ 2 ≤ ‖T x‖ ^ 2`.
* Moore–Penrose pseudoinverse existence, uniqueness from its three defining kernel/range/section
  properties, and equality `T.moorePenrose hT = Ring.inverse T` for invertible `T`
  (Definition 2.4).
* Douglas's three-way equivalence (Theorem 2.5): range inclusion
  `T₁.range ≤ T₂.range`, Loewner majorization `T₁ ∘L T₁† ≤ (λ^2 : ℂ) • (T₂ ∘L T₂†)` for some
  `λ ≥ 0`, and bounded right factorization `∃ U, T₁ = T₂ ∘L U`.

## Main declarations (`Papers.arxiv_2402_08997`)

* `injective_and_isClosed_range_iff_exists_norm_sq_le` (Theorem 2.3)
* `existsUnique_pseudoInverse_of_isClosed_range`, `eq_moorePenrose_of_defining_properties`,
  `moorePenrose_eq_ringInverse_of_isUnit` (Definition 2.4)
* `douglas_three_way_tfae` (Theorem 2.5)

## Source correspondence (`arXiv:2402.08997`)

* Section 2, Theorem 2.3: `injective_and_isClosed_range_iff_exists_norm_sq_le`.
* Section 2, Definition 2.4: `existsUnique_pseudoInverse_of_isClosed_range`,
  `eq_moorePenrose_of_defining_properties`, `moorePenrose_eq_ringInverse_of_isUnit`.
* Section 2, Theorem 2.5: `douglas_three_way_tfae`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open ContinuousLinearMap
open scoped ComplexOrder InnerProductSpace NNReal

namespace Papers.arxiv_2402_08997

section Section2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A bounded linear operator `T : H →L[ℂ] H` is injective with closed range if and only if
there exists `c > 0` such that `c * ‖x‖ ^ 2 ≤ ‖T x‖ ^ 2` for all `x : H`. -/
theorem injective_and_isClosed_range_iff_exists_norm_sq_le (T : H →L[ℂ] H) :
    (Function.Injective T ∧ IsClosed (T.range : Set H)) ↔
      ∃ c : ℝ, 0 < c ∧ ∀ x : H, c * ‖x‖ ^ 2 ≤ ‖T x‖ ^ 2 := by
  constructor
  · rintro ⟨hinj, hclosed⟩
    have hcr : IsClosed (Set.range T) := by
      simpa only [LinearMap.coe_range, coe_coe] using hclosed
    obtain ⟨K, hK⟩ := T.antilipschitz_of_injective_of_isClosed_range hinj hcr
    by_cases hK0 : K = 0
    · refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
      have hdist := hK.le_mul_dist x 0
      simp only [hK0, NNReal.coe_zero, zero_mul, dist_zero_right, norm_le_zero_iff] at hdist
      simp only [hdist, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, sq_nonneg]
    · have hKpos : (0 : ℝ) < K := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hK0)
      refine ⟨(K : ℝ)⁻¹ ^ 2, by positivity, fun x ↦ ?_⟩
      have hdist := hK.le_mul_dist x 0
      simp only [dist_zero_right, map_zero] at hdist
      have hdiv : (K : ℝ)⁻¹ * ‖x‖ ≤ ‖T x‖ := by
        rw [inv_mul_eq_div, div_le_iff₀ hKpos]
        simpa only [mul_comm] using hdist
      have hsq : ((K : ℝ)⁻¹ * ‖x‖) ^ 2 ≤ ‖T x‖ ^ 2 :=
        (sq_le_sq₀ (mul_nonneg (inv_nonneg.mpr hKpos.le) (norm_nonneg x)) (norm_nonneg _)).mpr hdiv
      simpa only [mul_pow] using hsq
  · rintro ⟨c, hc, hle⟩
    have hcpos : (0 : ℝ) < c := hc
    let K : ℝ≥0 := ⟨Real.sqrt (c⁻¹), Real.sqrt_nonneg _⟩
    have hKsq : (K : ℝ) ^ 2 = c⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hcpos.le)
    have hbound : ∀ x : H, ‖x‖ ≤ (K : ℝ) * ‖T x‖ := fun x ↦ by
      rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg K.coe_nonneg (norm_nonneg _)), mul_pow,
        hKsq, inv_mul_eq_div, le_div_iff₀' hcpos]
      exact hle x
    have hanti : AntilipschitzWith K T :=
      AntilipschitzWith.of_le_mul_dist fun x y ↦ by
        simpa only [dist_eq_norm, ← map_sub] using hbound (x - y)
    exact ⟨hanti.injective, by
      simpa only [LinearMap.coe_range, coe_coe] using hanti.isClosed_range T.uniformContinuous⟩

/-- Uniqueness of the Moore–Penrose pseudoinverse: if `T : H →L[ℂ] H` has closed range and
`P : H →L[ℂ] H` satisfies `P.ker = T.rangeᗮ`, `P.range = T.kerᗮ`, and
`∀ x ∈ T.range, T (P x) = x`, then `P = T.moorePenrose hT`. -/
theorem eq_moorePenrose_of_defining_properties (T : H →L[ℂ] H)
    (hT : IsClosed (T.range : Set H)) (P : H →L[ℂ] H)
    (hker : P.ker = T.rangeᗮ) (hrange : P.range = T.kerᗮ)
    (hright : ∀ x ∈ T.range, T (P x) = x) :
    P = T.moorePenrose hT := by
  have : CompleteSpace ↥T.range := hT.completeSpace_coe
  ext x
  have hdecomp : T.range.starProjection x + T.rangeᗮ.starProjection x = x :=
    T.range.starProjection_add_starProjection_orthogonal x
  have h1 : P (T.range.starProjection x) = T.moorePenrose hT (T.range.starProjection x) := by
    have hmem : T.range.starProjection x ∈ T.range := T.range.starProjection_apply_mem x
    have hdiff : P (T.range.starProjection x) - T.moorePenrose hT (T.range.starProjection x) ∈
        T.ker := by
      rw [LinearMap.mem_ker, coe_coe, map_sub, hright _ hmem,
        T.apply_moorePenrose_of_mem_range hT hmem, sub_self]
    have horth : P (T.range.starProjection x) - T.moorePenrose hT (T.range.starProjection x) ∈
        T.kerᗮ := by
      refine Submodule.sub_mem _ ?_ (T.moorePenrose_apply_mem_ker_orthogonal hT _)
      rw [← hrange]
      exact ⟨T.range.starProjection x, rfl⟩
    exact sub_eq_zero.mp (Submodule.orthogonal_disjoint _ |>.eq_bot.le ⟨hdiff, horth⟩)
  have h2 : P (T.rangeᗮ.starProjection x) = 0 := by
    have hmem : T.rangeᗮ.starProjection x ∈ P.ker := by
      rw [hker]
      exact T.rangeᗮ.starProjection_apply_mem x
    simpa only [LinearMap.mem_ker, coe_coe] using hmem
  have h3 : T.moorePenrose hT (T.rangeᗮ.starProjection x) = 0 :=
    T.moorePenrose_apply_of_mem_orthogonal_range hT (T.rangeᗮ.starProjection_apply_mem x)
  calc P x = P (T.range.starProjection x + T.rangeᗮ.starProjection x) := by rw [hdecomp]
    _ = P (T.range.starProjection x) + P (T.rangeᗮ.starProjection x) := map_add P _ _
    _ = T.moorePenrose hT (T.range.starProjection x) +
          T.moorePenrose hT (T.rangeᗮ.starProjection x) := by rw [h1, h2, h3]
    _ = T.moorePenrose hT (T.range.starProjection x + T.rangeᗮ.starProjection x) :=
        (map_add (T.moorePenrose hT) _ _).symm
    _ = T.moorePenrose hT x := by rw [hdecomp]

/-- Existence and uniqueness of the pseudoinverse: for any closed-range operator `T : H →L[ℂ] H`,
there exists a unique bounded operator `P` satisfying `P.ker = T.rangeᗮ`, `P.range = T.kerᗮ`, and
`∀ x ∈ T.range, T (P x) = x`, namely `T.moorePenrose hT`. -/
theorem existsUnique_pseudoInverse_of_isClosed_range (T : H →L[ℂ] H)
    (hT : IsClosed (T.range : Set H)) :
    ∃! P : H →L[ℂ] H, P.ker = T.rangeᗮ ∧ P.range = T.kerᗮ ∧
      ∀ x ∈ T.range, T (P x) = x :=
  ⟨T.moorePenrose hT,
    ⟨T.ker_moorePenrose hT, T.range_moorePenrose hT,
      fun _ hx ↦ T.apply_moorePenrose_of_mem_range hT hx⟩,
    fun P ⟨hker, hrange, hright⟩ ↦ eq_moorePenrose_of_defining_properties T hT P hker hrange hright⟩

/-- Invertible case of the Moore–Penrose pseudoinverse: if `T : H →L[ℂ] H` is invertible
(`IsUnit T`), then its range is closed and its Moore–Penrose pseudoinverse equals
`Ring.inverse T`. -/
theorem moorePenrose_eq_ringInverse_of_isUnit (T : H →L[ℂ] H) (hT : IsUnit T)
    (hclosed : IsClosed (T.range : Set H) := by
      have hsurj := (isUnit_iff_bijective.mp hT).2
      rw [LinearMap.range_eq_top.mpr hsurj]
      exact isClosed_univ) :
    Ring.inverse T = T.moorePenrose hclosed := by
  have hbij := isUnit_iff_bijective.mp hT
  have hker0 : T.ker = ⊥ := LinearMap.ker_eq_bot.mpr hbij.1
  have hrange_top : T.range = ⊤ := LinearMap.range_eq_top.mpr hbij.2
  have hinv_bij : Function.Bijective ⇑(Ring.inverse T) :=
    isUnit_iff_bijective.mp (IsUnit.ringInverse hT)
  refine eq_moorePenrose_of_defining_properties T hclosed (Ring.inverse T) ?_ ?_ ?_
  · rw [LinearMap.ker_eq_bot.mpr hinv_bij.1, hrange_top]
    exact Submodule.top_orthogonal_eq_bot.symm
  · rw [LinearMap.range_eq_top.mpr hinv_bij.2, hker0]
    exact Submodule.bot_orthogonal_eq_top.symm
  · intro x _
    exact apply_ringInverse_apply hT x

/-- Douglas's three-way equivalence on a complex Hilbert space `H`:
1. `T₁.range ≤ T₂.range`;
2. `∃ c : ℝ, 0 ≤ c ∧ T₁ ∘L T₁† ≤ ((c ^ 2 : ℝ) : ℂ) • (T₂ ∘L T₂†)`;
3. `∃ U : H →L[ℂ] H, T₁ = T₂ ∘L U`. -/
theorem douglas_three_way_tfae (T₁ T₂ : H →L[ℂ] H) :
    [T₁.range ≤ T₂.range,
      ∃ c : ℝ, 0 ≤ c ∧ T₁ ∘L T₁.adjoint ≤ ((c ^ 2 : ℝ) : ℂ) • (T₂ ∘L T₂.adjoint),
      ∃ U : H →L[ℂ] H, T₁ = T₂ ∘L U].TFAE := by
  have h5 := douglas_range_tfae T₁ T₂
  tfae_have 1 ↔ 2 := h5.out 1 4
  tfae_have 1 ↔ 3 := (h5.out 1 5).trans (exists_congr fun _ ↦ eq_comm)
  tfae_finish

end Section2

end Papers.arxiv_2402_08997

end
