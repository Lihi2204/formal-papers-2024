module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrii Arman, Andriy Bondarenko, Fedor
   Nazarov, Andriy Prymak, Danylo Radchenko, "Small volume bodies of constant width",
   arXiv:2405.18501 (v2), https://arxiv.org/abs/2405.18501 (DOI:
   https://doi.org/10.1093/imrn/rnaf020). Original paper copyright (c) 2024-2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2405_18501.Construction
public import Papers.arxiv_2405_18501.IntegralIdentity
public import Papers.arxiv_2405_18501.PolynomialAnalysis

import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# Volume Estimates for the Constant-Width Body `M`

This module formalizes Section 3 (`Estimate for Vol(M)`) of Arman, Bondarenko, Nazarov, Prymak,
and Radchenko, *Small volume bodies of constant width*, establishing the planar corner-triangle
inclusion criterion for `Real.subQuadSet`, the coordinate-orthant volume decomposition and
shell-integration identity (Eq. (3)), the corner-triangle bound (Eq. (4)), the
product-of-balls bound, and the exponential volume bound (Eq. (2)).

## Main declarations

- `Real.subQuadSet_subset_cornerTriangle_of_ineq`, `Real.subQuadSet_add_le_sqrt_two`,
  `Real.sqrt_two_le_of_subQuadSet_subset_cornerTriangle`,
  `Real.two_sub_sqrt_two_le_of_subQuadSet_subset_cornerTriangle`: planar inclusion
  `A ⊆ T_{α, β}` from `2 * √(α ^ 2 + β ^ 2) ≤ α * (β + √2)` and necessary axis bounds.
- `Real.subQuadSet_subset_cornerTriangle_sqrt_two_two_and_lt`,
  `Real.subQuadSet_subset_cornerTriangle_iff_of_le`,
  `Real.subQuadSet_subset_cornerTriangle_iff`, `Real.isLeast_cornerTriangle_optRadius`:
  counterexample to the unguarded forward equivalence at `main.tex:278`, repaired equivalence
  for `β ≤ α`, full unrestricted characterization, and equality of the minimum radius with
  `Real.optRadius`.
- `EuclideanSpace.signOrthant`, `EuclideanSpace.signFlip`,
  `EuclideanSpace.iUnion_signOrthant`, `EuclideanSpace.pairwise_aeDisjoint_signOrthant`,
  `EuclideanSpace.volume_real_closedBall_inter_signOrthant`: coordinate sign orthants and
  symmetries.
- `EuclideanSpace.volume_real_constWidthSet_inter_signOrthant_univ`,
  `EuclideanSpace.volume_real_constWidthSet_inter_signOrthant_empty`,
  `EuclideanSpace.volume_real_constWidthSet_inter_signOrthant_eq`,
  `EuclideanSpace.volume_real_constWidthSet_eq_sum_orthant`,
  `EuclideanSpace.volume_real_constWidthSet_le_sum_orthant`: orthant slice volumes and
  Eq. (3).
- `EuclideanSpace.volume_real_constWidthSet_le_sum_ball_prod`,
  `EuclideanSpace.mul_volume_real_closedBall_le`,
  `EuclideanSpace.volume_real_constWidthSet_le_of_subset_cornerTriangle`: Eq. (4) and the
  product-of-balls bound.
- `EuclideanSpace.volume_real_constWidthSet_le_optRadius`,
  `EuclideanSpace.exists_sigma_lt_nine_tenths_volume_real_constWidthSet_le`: Eq. (2),
  exhibiting `0 < σ < 9 / 10` with `Vol(M) ≤ (n + 1) * σ ^ n * Ω_n` for all `n : ℕ`.

## Source correspondence

Source: `main.tex`.

- Section 3 (`main.tex:260–263`, Eq. (2)):
  `EuclideanSpace.volume_real_constWidthSet_le_optRadius`,
  `EuclideanSpace.exists_sigma_lt_nine_tenths_volume_real_constWidthSet_le`.
- Section 3 (`main.tex:264–276`, Eq. (3)): `EuclideanSpace.signOrthant`,
  `EuclideanSpace.volume_real_constWidthSet_inter_signOrthant_univ`,
  `EuclideanSpace.volume_real_constWidthSet_inter_signOrthant_empty`,
  `EuclideanSpace.volume_real_constWidthSet_inter_signOrthant_eq`,
  `EuclideanSpace.volume_real_constWidthSet_eq_sum_orthant`,
  `EuclideanSpace.volume_real_constWidthSet_le_sum_orthant`.
- Section 3 (`main.tex:278, 306–315`, Eq. (4)):
  `Real.subQuadSet_subset_cornerTriangle_of_ineq`,
  `Real.subQuadSet_subset_cornerTriangle_iff_of_le`,
  `Real.subQuadSet_subset_cornerTriangle_iff`, `Real.isLeast_cornerTriangle_optRadius`,
  `Real.sqrt_two_le_of_subQuadSet_subset_cornerTriangle`,
  `Real.two_sub_sqrt_two_le_of_subQuadSet_subset_cornerTriangle`,
  `EuclideanSpace.volume_real_constWidthSet_le_sum_ball_prod`,
  `EuclideanSpace.mul_volume_real_closedBall_le`,
  `EuclideanSpace.volume_real_constWidthSet_le_of_subset_cornerTriangle`.
-/

@[expose] public section

open MeasureTheory Metric Set
open scoped Pointwise

namespace Papers.arxiv_2405_18501

/-! ### Planar Inclusion `A ⊆ T_{α, β}` and `main.tex:278` Repair -/

namespace Real

/-- Sufficient condition for `subQuadSet ⊆ cornerTriangle α β`: whenever `0 < α`, `0 < β`, and
`2 * √(α ^ 2 + β ^ 2) ≤ α * (β + √2)`, the planar region `subQuadSet` lies inside
`cornerTriangle α β`. -/
theorem subQuadSet_subset_cornerTriangle_of_ineq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hineq : 2 * √(α ^ 2 + β ^ 2) ≤ α * (β + √2)) :
    subQuadSet ⊆ cornerTriangle α β := by
  intro p hp
  rcases mem_subQuadSet.mp hp with ⟨hp1, hp2, hsq⟩
  rw [mem_cornerTriangle]
  refine ⟨hp1, hp2, ?_⟩
  have hs_nonneg : 0 ≤ p.1 / α + (p.2 + √2) / β := by positivity
  have hident :
      (p.1 / α + (p.2 + √2) / β) ^ 2 + (p.1 / β - (p.2 + √2) / α) ^ 2 =
        (p.1 ^ 2 + (p.2 + √2) ^ 2) * ((1 / α) ^ 2 + (1 / β) ^ 2) := by
    ring
  have hcs :
      (p.1 / α + (p.2 + √2) / β) ^ 2 ≤
        (p.1 ^ 2 + (p.2 + √2) ^ 2) * ((1 / α) ^ 2 + (1 / β) ^ 2) :=
    by linarith [sq_nonneg (p.1 / β - (p.2 + √2) / α)]
  have hbound1 :
      (p.1 ^ 2 + (p.2 + √2) ^ 2) * ((1 / α) ^ 2 + (1 / β) ^ 2) ≤
        4 * ((1 / α) ^ 2 + (1 / β) ^ 2) :=
    mul_le_mul_of_nonneg_right hsq (by positivity)
  have hsq_ineq : 4 * (α ^ 2 + β ^ 2) ≤ α ^ 2 * (β + √2) ^ 2 := by
    have hpow := pow_le_pow_left₀ (by positivity) hineq 2
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow] at hpow
    linarith
  have hbound2 : 4 * ((1 / α) ^ 2 + (1 / β) ^ 2) ≤ ((β + √2) / β) ^ 2 := by
    have hdiv : 4 * (α ^ 2 + β ^ 2) / (α ^ 2 * β ^ 2) ≤
        (α ^ 2 * (β + √2) ^ 2) / (α ^ 2 * β ^ 2) :=
      div_le_div_of_nonneg_right hsq_ineq (by positivity)
    have hlhs : 4 * ((1 / α) ^ 2 + (1 / β) ^ 2) = 4 * (α ^ 2 + β ^ 2) / (α ^ 2 * β ^ 2) := by
      field_simp [hα.ne', hβ.ne']
      ring
    have hrhs : ((β + √2) / β) ^ 2 = (α ^ 2 * (β + √2) ^ 2) / (α ^ 2 * β ^ 2) := by
      field_simp [hα.ne', hβ.ne']
    rw [hlhs, hrhs]
    exact hdiv
  have hs_sq : (p.1 / α + (p.2 + √2) / β) ^ 2 ≤ ((β + √2) / β) ^ 2 :=
    hcs.trans (hbound1.trans hbound2)
  have hs_le : p.1 / α + (p.2 + √2) / β ≤ (β + √2) / β :=
    (sq_le_sq₀ hs_nonneg (by positivity)).mp hs_sq
  have hsplit : (p.2 + √2) / β = p.2 / β + √2 / β := by ring
  have hrhs : (β + √2) / β = 1 + √2 / β := by
    field_simp [hβ.ne']
  linarith

/-- Every point `(a, b) ∈ subQuadSet` satisfies `a + b ≤ √2`. -/
theorem subQuadSet_add_le_sqrt_two {p : ℝ × ℝ} (hp : p ∈ subQuadSet) : p.1 + p.2 ≤ √2 := by
  have hs_pos : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hineq : 2 * √((√2 : ℝ) ^ 2 + (√2 : ℝ) ^ 2) ≤ √2 * (√2 + √2) := by
    rw [hs2, show (2 : ℝ) + 2 = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    nlinarith [hs2]
  have hmem : p ∈ cornerTriangle √2 √2 :=
    subQuadSet_subset_cornerTriangle_of_ineq hs_pos hs_pos hineq hp
  rcases mem_cornerTriangle.mp hmem with ⟨_, _, hsum⟩
  have hmul := mul_le_mul_of_nonneg_right hsum hs_pos.le
  have hlhs : (p.1 / √2 + p.2 / √2) * √2 = p.1 + p.2 := by
    field_simp [hs_pos.ne']
  linarith

/-- Necessary lower bound `√2 ≤ α` whenever `0 < α` and `subQuadSet ⊆ cornerTriangle α β`
(`main.tex:311`). -/
theorem sqrt_two_le_of_subQuadSet_subset_cornerTriangle {α β : ℝ} (hα : 0 < α)
    (hsub : subQuadSet ⊆ cornerTriangle α β) : √2 ≤ α := by
  have hpt : (√2, (0 : ℝ)) ∈ subQuadSet := by
    rw [mem_subQuadSet]
    refine ⟨Real.sqrt_nonneg 2, le_rfl, ?_⟩
    rw [zero_add, Real.sq_sqrt (by norm_num)]
    norm_num
  rcases mem_cornerTriangle.mp (hsub hpt) with ⟨_, _, hsum⟩
  rw [zero_div, add_zero] at hsum
  exact (div_le_one hα).mp hsum

/-- Necessary lower bound `2 - √2 ≤ β` whenever `0 < β` and `subQuadSet ⊆ cornerTriangle α β`
(`main.tex:311`). -/
theorem two_sub_sqrt_two_le_of_subQuadSet_subset_cornerTriangle {α β : ℝ} (hβ : 0 < β)
    (hsub : subQuadSet ⊆ cornerTriangle α β) : 2 - √2 ≤ β := by
  have hs_le : √2 ≤ 2 := (Real.sqrt_le_left zero_le_two).mpr (by norm_num)
  have hpt : ((0 : ℝ), 2 - √2) ∈ subQuadSet := by
    rw [mem_subQuadSet]
    refine ⟨le_rfl, sub_nonneg.mpr hs_le, ?_⟩
    ring_nf
    norm_num
  rcases mem_cornerTriangle.mp (hsub hpt) with ⟨_, _, hsum⟩
  rw [zero_div, zero_add] at hsum
  exact (div_le_one hβ).mp hsum

/-- Explicit counterexample to the forward implication asserted at `main.tex:278`: at
`(α, β) = (√2, 2)`, `subQuadSet ⊆ cornerTriangle √2 2` holds while
`√2 * (2 + √2) < 2 * √((√2) ^ 2 + 2 ^ 2)`. -/
theorem subQuadSet_subset_cornerTriangle_sqrt_two_two_and_lt :
    0 < (√2 : ℝ) ∧ 0 < (2 : ℝ) ∧ subQuadSet ⊆ cornerTriangle √2 2 ∧
      √2 * (2 + √2) < 2 * √((√2) ^ 2 + 2 ^ 2) := by
  have hs_pos : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hs_le : √2 ≤ 2 := (Real.sqrt_le_left zero_le_two).mpr (by norm_num)
  refine ⟨hs_pos, by norm_num, fun p hp ↦ ?_, ?_⟩
  · have hadd := subQuadSet_add_le_sqrt_two hp
    rcases mem_subQuadSet.mp hp with ⟨hp1, hp2, _⟩
    rw [mem_cornerTriangle]
    refine ⟨hp1, hp2, ?_⟩
    have hdiv_le : p.2 / 2 ≤ p.2 / √2 := div_le_div_of_nonneg_left hp2 hs_pos hs_le
    calc
      p.1 / √2 + p.2 / 2 ≤ p.1 / √2 + p.2 / √2 := add_le_add_right hdiv_le _
      _ = (p.1 + p.2) / √2 := by ring
      _ ≤ √2 / √2 := div_le_div_of_nonneg_right hadd hs_pos.le
      _ = 1 := div_self hs_pos.ne'
  · have hs2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h1 : (√2 * (2 + √2)) ^ 2 = 12 + 8 * √2 := by
      calc
        (√2 * (2 + √2)) ^ 2 = (√2) ^ 2 * (4 + 4 * √2 + (√2) ^ 2) := by ring
        _ = 2 * (4 + 4 * √2 + 2) := by rw [hs2]
        _ = 12 + 8 * √2 := by ring
    have h2 : (2 * √((√2) ^ 2 + 2 ^ 2)) ^ 2 = 24 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), hs2]
      norm_num
    have hlt_sq : 8 * √2 < 12 := by
      have h82 : (8 * √2) ^ 2 < 12 ^ 2 := by
        calc
          (8 * √2) ^ 2 = 64 * (√2) ^ 2 := by ring
          _ = 128 := by rw [hs2]; norm_num
          _ < 144 := by norm_num
          _ = 12 ^ 2 := by norm_num
      exact (sq_lt_sq₀ (by positivity) (by positivity)).mp h82
    exact (sq_lt_sq₀ (by positivity) (by positivity)).mp (by linarith)

/-- Repaired `main.tex:278` equivalence under the sharp regime hypothesis `β ≤ α`: for `0 < α`,
`0 < β`, and `β ≤ α`, `subQuadSet ⊆ cornerTriangle α β ↔ 2 * √(α ^ 2 + β ^ 2) ≤ α * (β + √2)`. -/
theorem subQuadSet_subset_cornerTriangle_iff_of_le {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hβα : β ≤ α) :
    subQuadSet ⊆ cornerTriangle α β ↔ 2 * √(α ^ 2 + β ^ 2) ≤ α * (β + √2) := by
  refine ⟨fun hsub ↦ ?_, subQuadSet_subset_cornerTriangle_of_ineq hα hβ⟩
  set R := √(α ^ 2 + β ^ 2)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR2 : R ^ 2 = α ^ 2 + β ^ 2 := Real.sq_sqrt (by positivity)
  have hR_le : R ^ 2 ≤ 2 * α ^ 2 := by
    have hsq : β ^ 2 ≤ α ^ 2 := sq_le_sq' (by linarith) hβα
    linarith
  have hsqrt_le : √2 * R ≤ 2 * α := by
    have hsq : (√2 * R) ^ 2 ≤ (2 * α) ^ 2 := by
      calc
        (√2 * R) ^ 2 = (√2) ^ 2 * R ^ 2 := by ring
        _ = 2 * R ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
        _ ≤ 2 * (2 * α ^ 2) := by linarith
        _ = (2 * α) ^ 2 := by ring
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
  have hb_nonneg : 0 ≤ 2 * α / R - √2 :=
    sub_nonneg.mpr ((le_div_iff₀ hR_pos).mpr hsqrt_le)
  have hpt : (2 * β / R, 2 * α / R - √2) ∈ subQuadSet := by
    rw [mem_subQuadSet]
    refine ⟨by positivity, hb_nonneg, ?_⟩
    have hsum_eq : (2 * β / R) ^ 2 + (2 * α / R - √2 + √2) ^ 2 = 4 := by
      have hnum : (2 * β) ^ 2 + (2 * α) ^ 2 = 4 * R ^ 2 := by linarith
      calc
        (2 * β / R) ^ 2 + (2 * α / R - √2 + √2) ^ 2 =
            ((2 * β) ^ 2 + (2 * α) ^ 2) / R ^ 2 := by ring
        _ = 4 * R ^ 2 / R ^ 2 := by rw [hnum]
        _ = 4 := by field_simp [hR_pos.ne']
    exact hsum_eq.le
  rcases mem_cornerTriangle.mp (hsub hpt) with ⟨_, _, hsum⟩
  have hmul := mul_le_mul_of_nonneg_right hsum (by positivity : 0 ≤ α * β * R)
  have hclear : (2 * β / R / α + (2 * α / R - √2) / β) * (α * β * R) =
      2 * R ^ 2 - α * √2 * R := by
    have htmp : 2 * β ^ 2 + 2 * α ^ 2 = 2 * R ^ 2 := by linarith
    calc
      (2 * β / R / α + (2 * α / R - √2) / β) * (α * β * R) =
          2 * β ^ 2 + 2 * α ^ 2 - α * √2 * R := by
        field_simp [hα.ne', hβ.ne', hR_pos.ne']
        ring
      _ = 2 * R ^ 2 - α * √2 * R := by rw [htmp]
  have hrhs : 1 * (α * β * R) = α * β * R := one_mul _
  have hineq_R : 2 * R ^ 2 ≤ α * (β + √2) * R := by linarith
  have hdiv := div_le_div_of_nonneg_right hineq_R hR_pos.le
  have hl : 2 * R ^ 2 / R = 2 * R := by field_simp [hR_pos.ne']
  have hr : α * (β + √2) * R / R = α * (β + √2) := by field_simp [hR_pos.ne']
  linarith

/-- Exact unrestricted characterization of `subQuadSet ⊆ cornerTriangle α β` for `0 < α` and
`0 < β`. -/
theorem subQuadSet_subset_cornerTriangle_iff {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    subQuadSet ⊆ cornerTriangle α β ↔
      (β ≤ α ∧ 2 * √(α ^ 2 + β ^ 2) ≤ α * (β + √2)) ∨ (α ≤ β ∧ √2 ≤ α) := by
  constructor
  · intro hsub
    rcases le_total β α with hβα | hαβ
    · exact Or.inl ⟨hβα, (subQuadSet_subset_cornerTriangle_iff_of_le hα hβ hβα).mp hsub⟩
    · exact Or.inr ⟨hαβ, sqrt_two_le_of_subQuadSet_subset_cornerTriangle hα hsub⟩
  · rintro (⟨_, hineq⟩ | ⟨hαβ, hsqrt⟩)
    · exact subQuadSet_subset_cornerTriangle_of_ineq hα hβ hineq
    · intro p hp
      have hadd := subQuadSet_add_le_sqrt_two hp
      rcases mem_subQuadSet.mp hp with ⟨hp1, hp2, _⟩
      rw [mem_cornerTriangle]
      refine ⟨hp1, hp2, ?_⟩
      have hdiv_le : p.2 / β ≤ p.2 / α := div_le_div_of_nonneg_left hp2 hα hαβ
      calc
        p.1 / α + p.2 / β ≤ p.1 / α + p.2 / α := add_le_add_right hdiv_le _
        _ = (p.1 + p.2) / α := by ring
        _ ≤ √2 / α := div_le_div_of_nonneg_right hadd hα.le
        _ ≤ 1 := (div_le_one hα).mpr hsqrt

/-- The geometric minimum of `√(α ^ 2 + β ^ 2)` over all `α, β > 0` with
`subQuadSet ⊆ cornerTriangle α β` equals `optRadius`. -/
theorem isLeast_cornerTriangle_optRadius :
    IsLeast
      {r : ℝ | ∃ α > 0, ∃ β > 0, subQuadSet ⊆ cornerTriangle α β ∧ r = √(α ^ 2 + β ^ 2)}
      optRadius := by
  refine ⟨?_, ?_⟩
  · obtain ⟨α, hα, β, hβ, hineq, hreq⟩ := mem_optRadiusSet.mp optRadius_mem
    exact ⟨α, hα, β, hβ, subQuadSet_subset_cornerTriangle_of_ineq hα hβ hineq, hreq⟩
  · rintro r ⟨α, hα, β, hβ, hsub, rfl⟩
    rcases (subQuadSet_subset_cornerTriangle_iff hα hβ).mp hsub with
      ⟨_, hineq⟩ | ⟨hαβ, hsqrt⟩
    · exact isLeast_optRadius.2 ⟨α, hα, β, hβ, hineq, rfl⟩
    · have hsq2 : 2 ≤ α ^ 2 := by
        have h := pow_le_pow_left₀ (Real.sqrt_nonneg 2) hsqrt 2
        rwa [Real.sq_sqrt (by norm_num)] at h
      have hle_b : √2 ≤ β := hsqrt.trans hαβ
      have hsq2_b : 2 ≤ β ^ 2 := by
        have h := pow_le_pow_left₀ (Real.sqrt_nonneg 2) hle_b 2
        rwa [Real.sq_sqrt (by norm_num)] at h
      have h2_le : 2 ≤ √(α ^ 2 + β ^ 2) := by
        rw [show (2 : ℝ) = √(2 ^ 2) by rw [Real.sqrt_sq zero_le_two]]
        exact Real.sqrt_le_sqrt (by linarith)
      exact optRadius_lt_nine_fifths.le.trans (by linarith)

end Real

/-! ### Coordinate Sign Orthants and Symmetries -/

namespace EuclideanSpace

section SignOrthants

/-- The coordinate sign orthant `Q_I ⊆ EuclideanSpace ℝ (Fin n)` consisting of vectors whose
coordinates `i ∈ I` are nonnegative and whose coordinates `i ∉ I` are nonpositive
(`main.tex:264`). -/
def signOrthant {n : ℕ} (I : Finset (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {v | (∀ i ∈ I, 0 ≤ v.ofLp i) ∧ (∀ i ∉ I, v.ofLp i ≤ 0)}

/-- Definitional unfolding of `EuclideanSpace.signOrthant`. -/
theorem signOrthant_def {n : ℕ} (I : Finset (Fin n)) :
    signOrthant I = {v | (∀ i ∈ I, 0 ≤ v.ofLp i) ∧ (∀ i ∉ I, v.ofLp i ≤ 0)} :=
  rfl

@[simp, grind =]
theorem mem_signOrthant {n : ℕ} {I : Finset (Fin n)} {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ signOrthant I ↔ (∀ i ∈ I, 0 ≤ v.ofLp i) ∧ (∀ i ∉ I, v.ofLp i ≤ 0) :=
  Iff.rfl

/-- Every coordinate sign orthant `signOrthant I` is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_signOrthant {n : ℕ} (I : Finset (Fin n)) : IsClosed (signOrthant I) := by
  have h1 : IsClosed {v : EuclideanSpace ℝ (Fin n) | ∀ i ∈ I, 0 ≤ v.ofLp i} := by
    rw [show {v : EuclideanSpace ℝ (Fin n) | ∀ i ∈ I, 0 ≤ v.ofLp i} =
        ⋂ i : Fin n, ⋂ (_ : i ∈ I), {v : EuclideanSpace ℝ (Fin n) | 0 ≤ v.ofLp i} by ext v; simp]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
      isClosed_Ici.preimage (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i)
  have h2 : IsClosed {v : EuclideanSpace ℝ (Fin n) | ∀ i ∉ I, v.ofLp i ≤ 0} := by
    rw [show {v : EuclideanSpace ℝ (Fin n) | ∀ i ∉ I, v.ofLp i ≤ 0} =
        ⋂ i : Fin n, ⋂ (_ : i ∉ I), {v : EuclideanSpace ℝ (Fin n) | v.ofLp i ≤ 0} by ext v; simp]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
      isClosed_Iic.preimage (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i)
  exact h1.inter h2

/-- Every coordinate sign orthant `signOrthant I` is Borel measurable. -/
theorem measurableSet_signOrthant {n : ℕ} (I : Finset (Fin n)) : MeasurableSet (signOrthant I) :=
  (isClosed_signOrthant I).measurableSet

/-- Positive `[Nontrivial]` witness in `ℝ²`: `e₀ - e₁ ∈ signOrthant {0}`. -/
theorem single_sub_single_mem_signOrthant_zero :
    EuclideanSpace.single (0 : Fin 2) (1 : ℝ) - EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈
      signOrthant ({0} : Finset (Fin 2)) := by
  rw [mem_signOrthant]
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · fin_cases hi
    simp
  · fin_cases i
    · simp at hi
    · simp

/-- Negative `[Nontrivial]` witness in `ℝ²`: `-e₀ ∉ signOrthant {0}`. -/
theorem neg_single_notMem_signOrthant_zero :
    -EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∉ signOrthant ({0} : Finset (Fin 2)) := by
  rw [mem_signOrthant]
  intro h
  have h0 := h.1 0 (Finset.mem_singleton_self 0)
  simp at h0
  linarith

/-- The all-positive orthant `signOrthant Finset.univ` equals `ProperCone.nonnegOrthant (Fin n)`. -/
theorem signOrthant_univ (n : ℕ) :
    signOrthant (Finset.univ : Finset (Fin n)) =
      (ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n))) := by
  ext v
  simp [ProperCone.mem_nonnegOrthant_iff]

/-- The all-negative orthant `signOrthant ∅` equals `-(ProperCone.nonnegOrthant (Fin n))`. -/
theorem signOrthant_empty (n : ℕ) :
    signOrthant (∅ : Finset (Fin n)) =
      -(ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n))) := by
  ext v
  simp [ProperCone.mem_nonnegOrthant_iff]

/-- The `2 ^ n` coordinate sign orthants cover `EuclideanSpace ℝ (Fin n)`. -/
theorem iUnion_signOrthant (n : ℕ) : (⋃ I : Finset (Fin n), signOrthant I) = Set.univ := by
  classical
  refine Set.eq_univ_iff_forall.mpr fun v ↦ Set.mem_iUnion.mpr ?_
  refine ⟨Finset.univ.filter fun i : Fin n ↦ 0 ≤ v.ofLp i, ?_⟩
  rw [mem_signOrthant]
  refine ⟨fun i hi ↦ (Finset.mem_filter.mp hi).2, fun i hi ↦ ?_⟩
  have hnot : ¬ (0 ≤ v.ofLp i) := fun hle ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hle⟩)
  linarith

/-- Distinct coordinate sign orthants are almost everywhere disjoint with respect to `volume`. -/
theorem pairwise_aeDisjoint_signOrthant (n : ℕ) :
    Pairwise fun I J : Finset (Fin n) ↦ AEDisjoint volume (signOrthant I) (signOrthant J) := by
  intro I J hIJ
  change volume (signOrthant I ∩ signOrthant J) = 0
  have hex : ∃ i : Fin n, (i ∈ I ∧ i ∉ J) ∨ (i ∉ I ∧ i ∈ J) := by
    by_contra h
    push Not at h
    apply hIJ
    ext i
    exact ⟨fun hi ↦ (h i).1 hi, fun hj ↦ by_contra fun hni ↦ (h i).2 hni hj⟩
  obtain ⟨i, hi⟩ := hex
  have hsub : signOrthant I ∩ signOrthant J ⊆
      (LinearMap.ker (EuclideanSpace.projₗ i : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) :
        Set (EuclideanSpace ℝ (Fin n))) := by
    intro v ⟨hvI, hvJ⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    change v.ofLp i = 0
    rcases hi with ⟨hiI, hiJ⟩ | ⟨hiI, hiJ⟩
    · exact le_antisymm ((mem_signOrthant.mp hvJ).2 i hiJ) ((mem_signOrthant.mp hvI).1 i hiI)
    · exact le_antisymm ((mem_signOrthant.mp hvI).2 i hiI) ((mem_signOrthant.mp hvJ).1 i hiJ)
  have hne : LinearMap.ker (EuclideanSpace.projₗ i : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) ≠ ⊤ := by
    intro htop
    have hmem : EuclideanSpace.single i (1 : ℝ) ∈
        LinearMap.ker (EuclideanSpace.projₗ i : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) := by
      rw [htop]
      trivial
    rw [LinearMap.mem_ker] at hmem
    have hval : (EuclideanSpace.projₗ i : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ)
        (EuclideanSpace.single i (1 : ℝ)) = 1 := by
      change (EuclideanSpace.single i (1 : ℝ)).ofLp i = 1
      simp
    linarith
  exact measure_mono_null hsub (Measure.addHaar_submodule volume _ hne)

/-- Coordinate sign-flip linear isometry equivalence on `EuclideanSpace ℝ (Fin n)` negating
exactly the coordinates outside `I`. -/
def signFlip {n : ℕ} (I : Finset (Fin n)) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun v := WithLp.toLp 2 fun i ↦ if i ∈ I then v.ofLp i else -v.ofLp i
  invFun v := WithLp.toLp 2 fun i ↦ if i ∈ I then v.ofLp i else -v.ofLp i
  left_inv v := by
    ext i
    dsimp only
    split_ifs <;> simp
  right_inv v := by
    ext i
    dsimp only
    split_ifs <;> simp
  map_add' u v := by
    ext i
    dsimp only
    simp only [PiLp.add_apply]
    split_ifs <;> ring
  map_smul' c v := by
    ext i
    dsimp only
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp [mul_neg]
  norm_map' v := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs]
    change (if i ∈ I then v.ofLp i else -v.ofLp i) ^ 2 = v.ofLp i ^ 2
    split_ifs <;> ring

@[simp, grind =]
theorem signFlip_apply {n : ℕ} (I : Finset (Fin n)) (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (signFlip I v).ofLp i = if i ∈ I then v.ofLp i else -v.ofLp i :=
  rfl

@[simp]
theorem signFlip_symm {n : ℕ} (I : Finset (Fin n)) : (signFlip I).symm = signFlip I := by
  ext v i
  rfl

/-- Inverse evaluation formula for `signFlip`. -/
theorem signFlip_symm_apply {n : ℕ} (I : Finset (Fin n)) (v : EuclideanSpace ℝ (Fin n)) :
    (signFlip I).symm v = signFlip I v := by
  rw [signFlip_symm]

/-- `signFlip Finset.univ` is the identity linear isometry equivalence. -/
@[simp]
theorem signFlip_univ (n : ℕ) :
    signFlip (Finset.univ : Finset (Fin n)) = LinearIsometryEquiv.refl ℝ _ := by
  ext v i
  simp

/-- Composition of `signFlip I` with itself is the identity. -/
@[simp]
theorem signFlip_trans_self {n : ℕ} (I : Finset (Fin n)) :
    (signFlip I).trans (signFlip I) = LinearIsometryEquiv.refl ℝ _ := by
  ext v i
  simp only [LinearIsometryEquiv.trans_apply, signFlip_apply, LinearIsometryEquiv.coe_refl, id_eq]
  split_ifs <;> simp

/-- `signFlip I` is an involution on `EuclideanSpace ℝ (Fin n)`. -/
theorem signFlip_involutive {n : ℕ} (I : Finset (Fin n)) :
    Function.Involutive (signFlip I) := fun v ↦ by
  ext i
  simp only [signFlip_apply]
  split_ifs <;> simp

/-- `signFlip I` sends `v` into `signOrthant I` iff `v ∈ ProperCone.nonnegOrthant (Fin n)`. -/
theorem signFlip_mem_signOrthant_iff {n : ℕ} (I : Finset (Fin n)) (v : EuclideanSpace ℝ (Fin n)) :
    signFlip I v ∈ signOrthant I ↔ v ∈ ProperCone.nonnegOrthant (Fin n) := by
  rw [mem_signOrthant, ProperCone.mem_nonnegOrthant_iff]
  refine ⟨fun ⟨hpos, hneg⟩ i ↦ ?_, fun hv ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩⟩
  · by_cases hi : i ∈ I
    · simpa [signFlip_apply, hi] using hpos i hi
    · have h := hneg i hi
      simp only [signFlip_apply, hi, ↓reduceIte] at h
      linarith
  · simp [signFlip_apply, hi, hv i]
  · simp [signFlip_apply, hi, hv i]

/-- `signFlip I` maps `ProperCone.nonnegOrthant (Fin n)` onto `signOrthant I`. -/
theorem signFlip_image_nonnegOrthant {n : ℕ} (I : Finset (Fin n)) :
    signFlip I '' (ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n))) =
      signOrthant I := by
  ext w
  refine ⟨?_, fun hw ↦ ⟨signFlip I w, ?_, signFlip_involutive I w⟩⟩
  · rintro ⟨v, hv, rfl⟩
    exact (signFlip_mem_signOrthant_iff I v).mpr hv
  · rw [SetLike.mem_coe, ← signFlip_mem_signOrthant_iff I, signFlip_involutive I w]
    exact hw

/-- `signFlip I` preserves Lebesgue volume on `EuclideanSpace ℝ (Fin n)`. -/
theorem measurePreserving_signFlip {n : ℕ} (I : Finset (Fin n)) :
    MeasurePreserving (signFlip I) :=
  (signFlip I).measurePreserving

/-- Every coordinate sign orthant captures a `1 / 2 ^ n` fraction of the volume of any
origin-centered closed ball `Metric.closedBall 0 r`. -/
theorem volume_real_closedBall_inter_signOrthant (n : ℕ) (I : Finset (Fin n)) (r : ℝ) :
    volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r ∩ signOrthant I) =
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r) / 2 ^ n := by
  have hball_eq : ∀ J : Finset (Fin n),
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r ∩ signOrthant J) =
        volume.real
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r ∩
            (ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n)))) := by
    intro J
    have hpre :
        (signFlip J) ⁻¹' (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r ∩ signOrthant J) =
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r ∩
            (ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n))) := by
      ext v
      simp only [Set.mem_preimage, Set.mem_inter_iff, mem_closedBall_zero_iff,
        LinearIsometryEquiv.norm_map, signFlip_mem_signOrthant_iff, SetLike.mem_coe]
    have hmeas : MeasurableSet
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r ∩ signOrthant J) :=
      measurableSet_closedBall.inter (measurableSet_signOrthant J)
    rw [← hpre, (measurePreserving_signFlip J).measureReal_preimage hmeas.nullMeasurableSet]
  have hunion :
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r =
        ⋃ J ∈ (Finset.univ : Finset (Finset (Fin n))),
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r ∩ signOrthant J := by
    rw [← Set.inter_iUnion₂]
    have hu : (⋃ J ∈ (Finset.univ : Finset (Finset (Fin n))), signOrthant J) = Set.univ := by
      simpa using iUnion_signOrthant n
    rw [hu, Set.inter_univ]
  have hsum_ball :
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r) =
        ∑ J : Finset (Fin n),
          volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r ∩ signOrthant J) := by
    conv_lhs => rw [hunion]
    refine measureReal_biUnion_finset₀ ?_ ?_ ?_
    · intro J₁ _ J₂ _ hJ
      exact ((pairwise_aeDisjoint_signOrthant n hJ).mono inter_subset_right inter_subset_right)
    · intro J _
      exact (measurableSet_closedBall.inter (measurableSet_signOrthant J)).nullMeasurableSet
    · intro J _
      exact ((isBounded_closedBall.subset inter_subset_left).measure_lt_top).ne
  rw [hball_eq I]
  have hsum_eq :
      ∑ J : Finset (Fin n),
          volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r ∩ signOrthant J) =
        (2 ^ n : ℝ) *
          volume.real
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r ∩
              (ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n)))) := by
    calc
      ∑ J : Finset (Fin n),
            volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r ∩ signOrthant J)
          = ∑ _J : Finset (Fin n),
              volume.real
                (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r ∩
                  (ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n)))) := by
            refine Finset.sum_congr rfl fun J _ ↦ hball_eq J
      _ = ((Finset.univ : Finset (Finset (Fin n))).card : ℝ) *
            volume.real
              (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r ∩
                (ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n)))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = (2 ^ n : ℝ) *
            volume.real
              (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r ∩
                (ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n)))) := by
            simp [Finset.card_univ, Fintype.card_fin]
  rw [hsum_eq] at hsum_ball
  have h2n : (2 ^ n : ℝ) ≠ 0 := by positivity
  rw [hsum_ball]
  field_simp [h2n]

end SignOrthants

/-! ### Orthant Slice Volumes and Eq. (3) -/

section OrthantVolumes

private lemma volume_real_closedBall_one_pos (n : ℕ) :
    0 < volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  by_cases hn : n = 0
  · subst hn
    have hv : (volume : Measure (EuclideanSpace ℝ (Fin 0))) = Measure.dirac 0 :=
      volume_euclideanSpace_eq_dirac (Fin 0)
    have hmem : (0 : EuclideanSpace ℝ (Fin 0)) ∈
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1 :=
      Metric.mem_closedBall_self zero_le_one
    simp [measureReal_def, hv, hmem]
  · have : NeZero n := ⟨hn⟩
    have hball_pos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩
    have hle : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≤
        volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      measure_mono Metric.ball_subset_closedBall
    have hlt_top : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) < ⊤ :=
      isBounded_closedBall.measure_lt_top
    rw [measureReal_def]
    exact ENNReal.toReal_pos (hball_pos.trans_le hle).ne' hlt_top.ne

/-- Volume of `constWidthSet n` on the all-positive orthant `signOrthant Finset.univ`
(`main.tex:266`). -/
theorem volume_real_constWidthSet_inter_signOrthant_univ (n : ℕ) :
    volume.real (constWidthSet n ∩ signOrthant Finset.univ) =
      (1 / 2 ^ n) * (√2) ^ n *
        volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  rw [signOrthant_univ, constWidthSet_inter_nonnegOrthant, ← signOrthant_univ,
    volume_real_closedBall_inter_signOrthant,
    Measure.addHaar_real_closedBall' volume (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt_nonneg 2),
    finrank_euclideanSpace_fin]
  ring

/-- Volume of `constWidthSet n` on the all-negative orthant `signOrthant ∅` (`main.tex:266`). -/
theorem volume_real_constWidthSet_inter_signOrthant_empty (n : ℕ) :
    volume.real (constWidthSet n ∩ signOrthant ∅) =
      (1 / 2 ^ n) * (2 - √2) ^ n *
        volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  have hs_le : √2 ≤ 2 := (Real.sqrt_le_left zero_le_two).mpr (by norm_num)
  rw [signOrthant_empty, constWidthSet_inter_neg_nonnegOrthant, ← signOrthant_empty,
    volume_real_closedBall_inter_signOrthant,
    Measure.addHaar_real_closedBall' volume (0 : EuclideanSpace ℝ (Fin n)) (sub_nonneg.mpr hs_le),
    finrank_euclideanSpace_fin]
  ring

private lemma card_subtype_not_mem {n : ℕ} (I : Finset (Fin n)) :
    Fintype.card {i : Fin n // i ∉ I} = n - I.card := by
  rw [Fintype.card_subtype_compl (· ∈ I), Fintype.card_fin, Fintype.card_coe]

private noncomputable def splitPosEquiv {n : ℕ} (I : Finset (Fin n)) :
    {i : Fin n // i ∈ I} ≃ Fin I.card :=
  Finset.equivFin I

private noncomputable def splitNegEquiv {n : ℕ} (I : Finset (Fin n)) :
    {i : Fin n // i ∉ I} ≃ Fin (n - I.card) :=
  Fintype.equivFinOfCardEq (card_subtype_not_mem I)

private noncomputable def splitSumEquiv {n : ℕ} (I : Finset (Fin n)) :
    Fin I.card ⊕ Fin (n - I.card) ≃ Fin n :=
  (Equiv.sumCongr (splitPosEquiv I).symm (splitNegEquiv I).symm).trans
    (Equiv.Set.sumCompl (I : Set (Fin n)))

private noncomputable def splitSignIso {n : ℕ} (I : Finset (Fin n)) :
    WithLp 2 (EuclideanSpace ℝ (Fin I.card) × EuclideanSpace ℝ (Fin (n - I.card))) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin n) :=
  (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin I.card ⊕ Fin (n - I.card) ↦ ℝ)).symm.trans
    ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (splitSumEquiv I)).trans (signFlip I))

private lemma splitSignIso_apply_mem {n : ℕ} (I : Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin I.card)) (y : EuclideanSpace ℝ (Fin (n - I.card)))
    {i : Fin n} (hi : i ∈ I) :
    (splitSignIso I (WithLp.toLp 2 (x, y))).ofLp i = x.ofLp (splitPosEquiv I ⟨i, hi⟩) := by
  have heSymm : (splitSumEquiv I).symm i = Sum.inl (splitPosEquiv I ⟨i, hi⟩) := by
    simp [splitSumEquiv, Equiv.Set.sumCompl_symm_apply_of_mem hi]
  dsimp only [splitSignIso]
  simp only [LinearIsometryEquiv.trans_apply, signFlip_apply, hi, ↓reduceIte,
    LinearIsometryEquiv.piLpCongrLeft_apply]
  change (PiLp.sumPiLpEquivProdLpPiLp 2
      (fun _ : Fin I.card ⊕ Fin (n - I.card) ↦ ℝ)).symm (WithLp.toLp 2 (x, y))
        ((splitSumEquiv I).symm i) = _
  rw [heSymm]
  rfl

private lemma splitSignIso_apply_notMem {n : ℕ} (I : Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin I.card)) (y : EuclideanSpace ℝ (Fin (n - I.card)))
    {i : Fin n} (hi : i ∉ I) :
    (splitSignIso I (WithLp.toLp 2 (x, y))).ofLp i = -y.ofLp (splitNegEquiv I ⟨i, hi⟩) := by
  have heSymm : (splitSumEquiv I).symm i = Sum.inr (splitNegEquiv I ⟨i, hi⟩) := by
    simp [splitSumEquiv, Equiv.Set.sumCompl_symm_apply_of_notMem hi]
  dsimp only [splitSignIso]
  simp only [LinearIsometryEquiv.trans_apply, signFlip_apply, hi, ↓reduceIte,
    LinearIsometryEquiv.piLpCongrLeft_apply]
  change -(PiLp.sumPiLpEquivProdLpPiLp 2
      (fun _ : Fin I.card ⊕ Fin (n - I.card) ↦ ℝ)).symm (WithLp.toLp 2 (x, y))
        ((splitSumEquiv I).symm i) = _
  rw [heSymm]
  rfl

private lemma splitSignIso_mem_signOrthant_iff {n : ℕ} (I : Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin I.card)) (y : EuclideanSpace ℝ (Fin (n - I.card))) :
    splitSignIso I (WithLp.toLp 2 (x, y)) ∈ signOrthant I ↔
      x ∈ ProperCone.nonnegOrthant (Fin I.card) ∧
        y ∈ ProperCone.nonnegOrthant (Fin (n - I.card)) := by
  rw [mem_signOrthant, ProperCone.mem_nonnegOrthant_iff, ProperCone.mem_nonnegOrthant_iff]
  refine ⟨fun ⟨hpos, hneg⟩ ↦ ⟨fun j ↦ ?_, fun j ↦ ?_⟩,
      fun ⟨hx, hy⟩ ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩⟩
  · obtain ⟨⟨i, hi⟩, hij⟩ := (splitPosEquiv I).surjective j
    have h := hpos i hi
    rw [splitSignIso_apply_mem I x y hi] at h
    rwa [← hij]
  · obtain ⟨⟨i, hi⟩, hij⟩ := (splitNegEquiv I).surjective j
    have h := hneg i hi
    rw [splitSignIso_apply_notMem I x y hi] at h
    have h' : 0 ≤ y.ofLp (splitNegEquiv I ⟨i, hi⟩) := by linarith
    rwa [← hij]
  · rw [splitSignIso_apply_mem I x y hi]
    exact hx _
  · rw [splitSignIso_apply_notMem I x y hi]
    exact neg_nonpos.mpr (hy _)

private lemma norm_posPart_splitSignIso {n : ℕ} (I : Finset (Fin n))
    {x : EuclideanSpace ℝ (Fin I.card)} {y : EuclideanSpace ℝ (Fin (n - I.card))}
    (hx : x ∈ ProperCone.nonnegOrthant (Fin I.card))
    (hy : y ∈ ProperCone.nonnegOrthant (Fin (n - I.card))) :
    ‖posPart (splitSignIso I (WithLp.toLp 2 (x, y)))‖ = ‖x‖ := by
  rw [ProperCone.mem_nonnegOrthant_iff] at hx hy
  have hpos : posPart (splitSignIso I (WithLp.toLp 2 (x, y))) =
      splitSignIso I (WithLp.toLp 2 (x, 0)) := by
    ext i
    rw [posPart_apply]
    by_cases hi : i ∈ I
    · rw [splitSignIso_apply_mem I x y hi, splitSignIso_apply_mem I x 0 hi]
      exact max_eq_left (hx _)
    · rw [splitSignIso_apply_notMem I x y hi, splitSignIso_apply_notMem I x 0 hi]
      simp [hy _]
  rw [hpos, (splitSignIso I).norm_map]
  have hsq :
      ‖WithLp.toLp 2 (x, (0 : EuclideanSpace ℝ (Fin (n - I.card))))‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma norm_negPart_splitSignIso {n : ℕ} (I : Finset (Fin n))
    {x : EuclideanSpace ℝ (Fin I.card)} {y : EuclideanSpace ℝ (Fin (n - I.card))}
    (hx : x ∈ ProperCone.nonnegOrthant (Fin I.card))
    (hy : y ∈ ProperCone.nonnegOrthant (Fin (n - I.card))) :
    ‖negPart (splitSignIso I (WithLp.toLp 2 (x, y)))‖ = ‖y‖ := by
  rw [ProperCone.mem_nonnegOrthant_iff] at hx hy
  have hneg : negPart (splitSignIso I (WithLp.toLp 2 (x, y))) =
      -(splitSignIso I (WithLp.toLp 2 (0, y))) := by
    ext i
    rw [negPart_apply, PiLp.neg_apply]
    by_cases hi : i ∈ I
    · rw [splitSignIso_apply_mem I x y hi, splitSignIso_apply_mem I 0 y hi]
      simp [hx _]
    · rw [splitSignIso_apply_notMem I x y hi, splitSignIso_apply_notMem I 0 y hi]
      simp only [neg_neg]
      exact max_eq_left (hy _)
  rw [hneg, norm_neg, (splitSignIso I).norm_map]
  have hsq : ‖WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin I.card)), y)‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma ae_eq_subQuadSet_inter_Ioi_prod :
    (Real.subQuadSet ∩ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) : Set (ℝ × ℝ)) =ᵐ[volume]
      Real.subQuadSet := by
  have hsub : Real.subQuadSet \ (Real.subQuadSet ∩ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))) ⊆
      ({(0 : ℝ)} ×ˢ Set.univ) ∪ (Set.univ ×ˢ {(0 : ℝ)}) := by
    rintro ⟨a, b⟩ ⟨hab, hnot⟩
    rcases Real.mem_subQuadSet.mp hab with ⟨ha, hb, _⟩
    have hnot_prod : ¬ (0 < a ∧ 0 < b) := fun h ↦ hnot ⟨hab, h⟩
    by_cases ha0 : a = 0
    · exact Or.inl ⟨ha0, Set.mem_univ b⟩
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hb_le : b ≤ 0 := by
        by_contra hlt
        exact hnot_prod ⟨ha_pos, not_le.mp hlt⟩
      exact Or.inr ⟨Set.mem_univ a, le_antisymm hb_le hb⟩
  have hnull_union :
      (volume : Measure (ℝ × ℝ)) (({(0 : ℝ)} ×ˢ Set.univ) ∪ (Set.univ ×ˢ {(0 : ℝ)})) = 0 := by
    rw [Measure.volume_eq_prod]
    refine le_antisymm ((measure_union_le _ _).trans ?_) bot_le
    rw [Measure.prod_prod, Measure.prod_prod, measure_singleton]
    simp
  exact ae_eq_set.mpr
    ⟨by rw [Set.sdiff_eq_empty.mpr Set.inter_subset_left, measure_empty],
      measure_mono_null hsub hnull_union⟩

private lemma measurableSet_subQuadSet_prod (k m : ℕ) :
    MeasurableSet
      {z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m) |
        (‖z.1‖, ‖z.2‖) ∈ Real.subQuadSet} :=
  Real.measurableSet_subQuadSet.preimage
    ((continuous_fst.norm).prodMk (continuous_snd.norm)).measurable

private lemma volume_subQuadSet_prod_lt_top (k m : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)))
        {z | (‖z.1‖, ‖z.2‖) ∈ Real.subQuadSet} < ⊤ := by
  have hbdd :
      {z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m) |
          (‖z.1‖, ‖z.2‖) ∈ Real.subQuadSet} ⊆
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) √2 ×ˢ
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 2 := by
    rintro ⟨x, y⟩ hxy
    simp only [Set.mem_ofPred_eq] at hxy
    refine ⟨mem_closedBall_zero_iff.mpr (Real.mem_subQuadSet_fst_le_sqrt_two hxy), ?_⟩
    have hy_le := Real.mem_subQuadSet_snd_le_two_sub_sqrt_two hxy
    exact mem_closedBall_zero_iff.mpr (by linarith [Real.sqrt_nonneg 2])
  refine (measure_mono hbdd).trans_lt ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top isBounded_closedBall.measure_lt_top isBounded_closedBall.measure_lt_top

private lemma volume_real_constWidthSet_inter_signOrthant_eq_prod {n : ℕ} (I : Finset (Fin n)) :
    volume.real (constWidthSet n ∩ signOrthant I) =
      (1 / 2 ^ n) *
        volume.real
          {z : EuclideanSpace ℝ (Fin I.card) × EuclideanSpace ℝ (Fin (n - I.card)) |
            (‖z.1‖, ‖z.2‖) ∈ Real.subQuadSet} := by
  let k := I.card
  let m := n - I.card
  let E₁ := EuclideanSpace ℝ (Fin k)
  let E₂ := EuclideanSpace ℝ (Fin m)
  let S_A : Set (E₁ × E₂) := {z | (‖z.1‖, ‖z.2‖) ∈ Real.subQuadSet}
  let S_pos : Set (E₁ × E₂) :=
    S_A ∩ ((ProperCone.nonnegOrthant (Fin k) : Set E₁) ×ˢ
      (ProperCone.nonnegOrthant (Fin m) : Set E₂))
  let ψ : E₁ × E₂ → EuclideanSpace ℝ (Fin n) := fun z ↦ splitSignIso I (WithLp.toLp 2 z)
  have hψ_mp : MeasurePreserving ψ :=
    (splitSignIso I).measurePreserving.comp (WithLp.volume_preserving_toLp E₁ E₂)
  have hpre_eq : ψ ⁻¹' (constWidthSet n ∩ signOrthant I) = S_pos := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_inter_iff, mem_constWidthSet_iff_mem_subQuadSet, S_pos,
      S_A, Set.mem_ofPred_eq, Set.mem_prod]
    change (‖posPart (splitSignIso I (WithLp.toLp 2 (x, y)))‖,
        ‖negPart (splitSignIso I (WithLp.toLp 2 (x, y)))‖) ∈ Real.subQuadSet ∧
      splitSignIso I (WithLp.toLp 2 (x, y)) ∈ signOrthant I ↔
        (‖x‖, ‖y‖) ∈ Real.subQuadSet ∧
          x ∈ ProperCone.nonnegOrthant (Fin k) ∧ y ∈ ProperCone.nonnegOrthant (Fin m)
    rw [splitSignIso_mem_signOrthant_iff]
    refine ⟨fun ⟨hA, hx, hy⟩ ↦ ?_, fun ⟨hA, hx, hy⟩ ↦ ?_⟩
    · rw [norm_posPart_splitSignIso I hx hy, norm_negPart_splitSignIso I hx hy] at hA
      exact ⟨hA, hx, hy⟩
    · rw [norm_posPart_splitSignIso I hx hy, norm_negPart_splitSignIso I hx hy]
      exact ⟨hA, hx, hy⟩
  have hmeas_target : MeasurableSet (constWidthSet n ∩ signOrthant I) :=
    (isClosed_constWidthSet n).measurableSet.inter (measurableSet_signOrthant I)
  have hvol_pos : volume.real (constWidthSet n ∩ signOrthant I) = volume.real S_pos := by
    rw [← hpre_eq, hψ_mp.measureReal_preimage hmeas_target.nullMeasurableSet]
  have hmeas_SA : MeasurableSet S_A := measurableSet_subQuadSet_prod k m
  have hSA_lt_top : (volume : Measure (E₁ × E₂)) S_A < ⊤ := volume_subQuadSet_prod_lt_top k m
  let Jidx := Finset (Fin k) × Finset (Fin m)
  have hSA_union : S_A = ⋃ J ∈ (Finset.univ : Finset Jidx),
      S_A ∩ (signOrthant J.1 ×ˢ signOrthant J.2) := by
    have hprod_univ :
        (⋃ J ∈ (Finset.univ : Finset Jidx), signOrthant J.1 ×ˢ signOrthant J.2) = Set.univ := by
      refine Set.eq_univ_iff_forall.mpr fun ⟨x, y⟩ ↦ Set.mem_iUnion.mpr ?_
      have hx : x ∈ ⋃ J₁ : Finset (Fin k), signOrthant J₁ := by rw [iUnion_signOrthant]; trivial
      have hy : y ∈ ⋃ J₂ : Finset (Fin m), signOrthant J₂ := by rw [iUnion_signOrthant]; trivial
      rcases Set.mem_iUnion.mp hx with ⟨J₁, hJ₁⟩
      rcases Set.mem_iUnion.mp hy with ⟨J₂, hJ₂⟩
      exact ⟨(J₁, J₂), Set.mem_iUnion.mpr ⟨Finset.mem_univ _, hJ₁, hJ₂⟩⟩
    rw [← Set.inter_iUnion₂, hprod_univ, Set.inter_univ]
  have hpiece_eq : ∀ J : Jidx,
      volume.real (S_A ∩ (signOrthant J.1 ×ˢ signOrthant J.2)) = volume.real S_pos := by
    intro ⟨J₁, J₂⟩
    let ΦJ : E₁ × E₂ → E₁ × E₂ := Prod.map (signFlip J₁) (signFlip J₂)
    have hΦ_mp : MeasurePreserving ΦJ :=
      (measurePreserving_signFlip J₁).prod (measurePreserving_signFlip J₂)
    have hpreJ : ΦJ ⁻¹' (S_A ∩ (signOrthant J₁ ×ˢ signOrthant J₂)) = S_pos := by
      ext ⟨x, y⟩
      simp only [Set.mem_preimage, Set.mem_inter_iff, S_A, S_pos, Set.mem_ofPred_eq,
        Set.mem_prod, ΦJ, Prod.map_apply, LinearIsometryEquiv.norm_map,
        signFlip_mem_signOrthant_iff, SetLike.mem_coe]
    have hmeasJ : MeasurableSet (S_A ∩ (signOrthant J₁ ×ˢ signOrthant J₂)) :=
      hmeas_SA.inter ((measurableSet_signOrthant J₁).prod (measurableSet_signOrthant J₂))
    change volume.real (S_A ∩ (signOrthant J₁ ×ˢ signOrthant J₂)) = volume.real S_pos
    rw [← hpreJ, hΦ_mp.measureReal_preimage hmeasJ.nullMeasurableSet]
  have hbi : volume.real S_A =
      ∑ J : Jidx, volume.real (S_A ∩ (signOrthant J.1 ×ˢ signOrthant J.2)) := by
    conv_lhs => rw [hSA_union]
    refine measureReal_biUnion_finset₀ ?_ ?_ ?_
    · rintro ⟨J₁, J₂⟩ _ ⟨J₁', J₂'⟩ _ hne
      have hdisj : AEDisjoint (volume : Measure (E₁ × E₂))
          (signOrthant J₁ ×ˢ signOrthant J₂) (signOrthant J₁' ×ˢ signOrthant J₂') := by
        rw [AEDisjoint, Set.prod_inter_prod, Measure.volume_eq_prod, Measure.prod_prod]
        by_cases h1 : J₁ = J₁'
        · have h2 : J₂ ≠ J₂' := fun h ↦ hne (Prod.ext h1 h)
          rw [pairwise_aeDisjoint_signOrthant m h2, mul_zero]
        · rw [pairwise_aeDisjoint_signOrthant k h1, zero_mul]
      exact hdisj.mono inter_subset_right inter_subset_right
    · intro J _
      exact (hmeas_SA.inter
        ((measurableSet_signOrthant J.1).prod (measurableSet_signOrthant J.2))).nullMeasurableSet
    · intro J _
      exact ((measure_mono inter_subset_left).trans_lt hSA_lt_top).ne
  have hSA_sum : volume.real S_A = (2 ^ n : ℝ) * volume.real S_pos := by
    calc
      volume.real S_A
          = ∑ J : Jidx, volume.real (S_A ∩ (signOrthant J.1 ×ˢ signOrthant J.2)) := hbi
      _ = ∑ _J : Jidx, volume.real S_pos := Finset.sum_congr rfl fun J _ ↦ hpiece_eq J
      _ = ((Finset.univ : Finset Jidx).card : ℝ) * volume.real S_pos := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (2 ^ k * 2 ^ m : ℝ) * volume.real S_pos := by
          simp [Jidx, Finset.card_univ, Fintype.card_fin]
      _ = (2 ^ n : ℝ) * volume.real S_pos := by
          have hkm : k + m = n := Nat.add_sub_of_le (I.card_le_univ.trans_eq (Fintype.card_fin n))
          rw [← pow_add, hkm]
  have h2n : (2 ^ n : ℝ) ≠ 0 := by positivity
  change volume.real (constWidthSet n ∩ signOrthant I) = (1 / 2 ^ n) * volume.real S_A
  rw [hvol_pos, hSA_sum]
  field_simp [h2n]

private lemma volume_real_subQuadSet_prod_eq_integral {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    volume.real
        {z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m) |
          (‖z.1‖, ‖z.2‖) ∈ Real.subQuadSet} =
      (k : ℝ) * (m : ℝ) *
        volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) *
        volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) *
        ∫ p in Real.subQuadSet, p.1 ^ (k - 1) * p.2 ^ (m - 1) := by
  let E₁ := EuclideanSpace ℝ (Fin k)
  let E₂ := EuclideanSpace ℝ (Fin m)
  have : NeZero k := ⟨by omega⟩
  have : NeZero m := ⟨by omega⟩
  let S_A : Set (E₁ × E₂) := {z | (‖z.1‖, ‖z.2‖) ∈ Real.subQuadSet}
  have hmeas_SA : MeasurableSet S_A := measurableSet_subQuadSet_prod k m
  have hSA_lt_top : (volume : Measure (E₁ × E₂)) S_A < ⊤ := volume_subQuadSet_prod_lt_top k m
  have hint_SA : Integrable (fun z : E₁ × E₂ ↦ S_A.indicator (fun _ ↦ (1 : ℝ)) z)
      ((volume : Measure E₁).prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (integrableOn_const (C := (1 : ℝ)) (hs := hSA_lt_top.ne) (hC := by simp)
      ).integrable_indicator hmeas_SA
  have hSA_int : volume.real S_A =
      ∫ x : E₁, ∫ y : E₂, Real.subQuadSet.indicator (fun _ ↦ (1 : ℝ)) (‖x‖, ‖y‖) := by
    have hset : volume.real S_A = ∫ z : E₁ × E₂, S_A.indicator (fun _ ↦ (1 : ℝ)) z := by
      rw [integral_indicator hmeas_SA, setIntegral_const, smul_eq_mul, mul_one]
    rw [hset, Measure.volume_eq_prod, integral_prod _ hint_SA]
    rfl
  have hinner : ∀ x : E₁,
      (∫ y : E₂, Real.subQuadSet.indicator (fun _ ↦ (1 : ℝ)) (‖x‖, ‖y‖)) =
        (m : ℝ) * volume.real (Metric.closedBall (0 : E₂) 1) *
          ∫ b in Set.Ioi (0 : ℝ), b ^ (m - 1) *
            Real.subQuadSet.indicator (fun _ ↦ (1 : ℝ)) (‖x‖, b) := by
    intro x
    have hf := integral_fun_norm_addHaar (volume : Measure E₂)
      (fun b : ℝ ↦ Real.subQuadSet.indicator (fun _ ↦ (1 : ℝ)) (‖x‖, b))
    rw [finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul,
      ← Measure.addHaar_real_closedBall_eq_addHaar_real_ball volume (0 : E₂) 1] at hf
    simp only [smul_eq_mul] at hf
    rw [hf, mul_assoc]
  have houter :
      (∫ x : E₁, (m : ℝ) * volume.real (Metric.closedBall (0 : E₂) 1) *
          ∫ b in Set.Ioi (0 : ℝ), b ^ (m - 1) *
            Real.subQuadSet.indicator (fun _ ↦ (1 : ℝ)) (‖x‖, b)) =
        (k : ℝ) * (m : ℝ) * volume.real (Metric.closedBall (0 : E₁) 1) *
          volume.real (Metric.closedBall (0 : E₂) 1) *
          ∫ a in Set.Ioi (0 : ℝ), a ^ (k - 1) *
            ∫ b in Set.Ioi (0 : ℝ), b ^ (m - 1) *
              Real.subQuadSet.indicator (fun _ ↦ (1 : ℝ)) (a, b) := by
    rw [integral_const_mul]
    have hf := integral_fun_norm_addHaar (volume : Measure E₁)
      (fun a : ℝ ↦ ∫ b in Set.Ioi (0 : ℝ), b ^ (m - 1) *
        Real.subQuadSet.indicator (fun _ ↦ (1 : ℝ)) (a, b))
    rw [finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul,
      ← Measure.addHaar_real_closedBall_eq_addHaar_real_ball volume (0 : E₁) 1] at hf
    simp only [smul_eq_mul] at hf
    rw [hf]
    ring
  have hint_monom : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 ^ (k - 1) * p.2 ^ (m - 1))
      Real.subQuadSet :=
    ((continuous_fst.pow (k - 1)).mul (continuous_snd.pow (m - 1))).continuousOn
      |>.integrableOn_compact Real.isCompact_subQuadSet
  have hint_ind : IntegrableOn
      (fun p : ℝ × ℝ ↦ Real.subQuadSet.indicator (fun q : ℝ × ℝ ↦ q.1 ^ (k - 1) * q.2 ^ (m - 1)) p)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) ((volume : Measure ℝ).prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hint_monom.integrable_indicator Real.measurableSet_subQuadSet).integrableOn
  have hdouble :
      (∫ a in Set.Ioi (0 : ℝ), a ^ (k - 1) *
          ∫ b in Set.Ioi (0 : ℝ), b ^ (m - 1) *
            Real.subQuadSet.indicator (fun _ ↦ (1 : ℝ)) (a, b)) =
        ∫ p in Real.subQuadSet, p.1 ^ (k - 1) * p.2 ^ (m - 1) := by
    have hpull : ∀ a : ℝ,
        a ^ (k - 1) *
            (∫ b in Set.Ioi (0 : ℝ), b ^ (m - 1) *
              Real.subQuadSet.indicator (fun _ ↦ (1 : ℝ)) (a, b)) =
          ∫ b in Set.Ioi (0 : ℝ),
            Real.subQuadSet.indicator (fun q : ℝ × ℝ ↦ q.1 ^ (k - 1) * q.2 ^ (m - 1)) (a, b) := by
      intro a
      rw [← integral_const_mul]
      congr 1
      ext b
      by_cases hmem : (a, b) ∈ Real.subQuadSet
      · simp [hmem]
      · simp [hmem]
    simp_rw [hpull]
    rw [← setIntegral_prod _ hint_ind, ← Measure.volume_eq_prod,
      setIntegral_indicator Real.measurableSet_subQuadSet, Set.inter_comm]
    exact setIntegral_congr_set ae_eq_subQuadSet_inter_Ioi_prod
  change volume.real S_A =
    (k : ℝ) * (m : ℝ) * volume.real (Metric.closedBall (0 : E₁) 1) *
      volume.real (Metric.closedBall (0 : E₂) 1) *
      ∫ p in Real.subQuadSet, p.1 ^ (k - 1) * p.2 ^ (m - 1)
  rw [hSA_int]
  simp_rw [hinner]
  rw [houter, hdouble]

/-- Volume of `constWidthSet n` in any mixed `(k, n - k)` orthant `signOrthant I` with
`1 ≤ I.card < n` (`main.tex:268–272`). -/
theorem volume_real_constWidthSet_inter_signOrthant_eq {n : ℕ} {I : Finset (Fin n)}
    (hk1 : 1 ≤ I.card) (hkn : I.card < n) :
    volume.real (constWidthSet n ∩ signOrthant I) =
      (1 / 2 ^ n) * (I.card : ℝ) * (n - I.card : ℝ) *
        volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin I.card)) 1) *
        volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n - I.card))) 1) *
        ∫ p in Real.subQuadSet, p.1 ^ (I.card - 1) * p.2 ^ (n - I.card - 1) := by
  have hm1 : 1 ≤ n - I.card := Nat.sub_pos_of_lt hkn
  rw [volume_real_constWidthSet_inter_signOrthant_eq_prod I,
    volume_real_subQuadSet_prod_eq_integral hk1 hm1]
  have hm_cast : ((n - I.card : ℕ) : ℝ) = (n : ℝ) - (I.card : ℝ) := Nat.cast_sub hkn.le
  rw [hm_cast]
  ring

/-- Exact orthant-sum decomposition of `volume.real (constWidthSet n)` for `1 ≤ n`
(Eq. (3) equality form, `main.tex:274–276`). -/
theorem volume_real_constWidthSet_eq_sum_orthant {n : ℕ} (hn : 1 ≤ n) :
    volume.real (constWidthSet n) =
      (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) / 2 ^ n) *
        ((√2) ^ n + (2 - √2) ^ n +
          ∑ k ∈ Finset.Ico 1 n,
            (k : ℝ) * (n - k : ℝ) * (n.choose k : ℝ) *
              (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) *
                volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n - k))) 1) /
                volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) *
              ∫ p in Real.subQuadSet, p.1 ^ (k - 1) * p.2 ^ (n - k - 1)) := by
  have hunion : constWidthSet n =
      ⋃ I ∈ (Finset.univ : Finset (Finset (Fin n))), constWidthSet n ∩ signOrthant I := by
    rw [← Set.inter_iUnion₂]
    have hu : (⋃ I ∈ (Finset.univ : Finset (Finset (Fin n))), signOrthant I) = Set.univ := by
      simpa using iUnion_signOrthant n
    rw [hu, Set.inter_univ]
  have hsum_all : volume.real (constWidthSet n) =
      ∑ I : Finset (Fin n), volume.real (constWidthSet n ∩ signOrthant I) := by
    conv_lhs => rw [hunion]
    refine measureReal_biUnion_finset₀ ?_ ?_ ?_
    · intro I _ J _ hIJ
      exact (pairwise_aeDisjoint_signOrthant n hIJ).mono inter_subset_right inter_subset_right
    · intro I _
      exact ((isClosed_constWidthSet n).measurableSet.inter
        (measurableSet_signOrthant I)).nullMeasurableSet
    · intro I _
      exact ((isBounded_constWidthSet n).subset inter_subset_left).measure_lt_top.ne
  have hfiber := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Finset (Fin n))))
    (t := Finset.range (n + 1))
    (g := fun I : Finset (Fin n) ↦ I.card)
    (fun I _ ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le (I.card_le_univ.trans_eq (Fintype.card_fin n))))
    (fun I ↦ volume.real (constWidthSet n ∩ signOrthant I))
  have hsplit_range :
      (∑ k ∈ Finset.range (n + 1),
          ∑ I ∈ Finset.univ with I.card = k, volume.real (constWidthSet n ∩ signOrthant I)) =
        (∑ I ∈ Finset.univ with I.card = 0, volume.real (constWidthSet n ∩ signOrthant I)) +
          (∑ k ∈ Finset.Ico 1 n,
            ∑ I ∈ Finset.univ with I.card = k, volume.real (constWidthSet n ∩ signOrthant I)) +
          (∑ I ∈ Finset.univ with I.card = n, volume.real (constWidthSet n ∩ signOrthant I)) := by
    rw [Finset.sum_range_succ, ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hn]
  have hzero_term :
      (∑ I ∈ Finset.univ with I.card = 0, volume.real (constWidthSet n ∩ signOrthant I)) =
        (1 / 2 ^ n) * (2 - √2) ^ n *
          volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    have hfilt : (Finset.univ.filter fun I : Finset (Fin n) ↦ I.card = 0) = {∅} := by
      ext I
      simp [Finset.card_eq_zero]
    rw [hfilt, Finset.sum_singleton, volume_real_constWidthSet_inter_signOrthant_empty]
  have huniv_term :
      (∑ I ∈ Finset.univ with I.card = n, volume.real (constWidthSet n ∩ signOrthant I)) =
        (1 / 2 ^ n) * (√2) ^ n *
          volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    have hfilt : (Finset.univ.filter fun I : Finset (Fin n) ↦ I.card = n) = {Finset.univ} := by
      ext I
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      simpa [Fintype.card_fin] using (Finset.card_eq_iff_eq_univ (s := I))
    rw [hfilt, Finset.sum_singleton, volume_real_constWidthSet_inter_signOrthant_univ]
  have hmid_terms :
      (∑ k ∈ Finset.Ico 1 n,
          ∑ I ∈ Finset.univ with I.card = k, volume.real (constWidthSet n ∩ signOrthant I)) =
        ∑ k ∈ Finset.Ico 1 n,
          (1 / 2 ^ n) * (k : ℝ) * (n - k : ℝ) * (n.choose k : ℝ) *
            volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) *
            volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n - k))) 1) *
            ∫ p in Real.subQuadSet, p.1 ^ (k - 1) * p.2 ^ (n - k - 1) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rcases Finset.mem_Ico.mp hk with ⟨hk1, hkn⟩
    have hfilt_eq :
        (Finset.univ.filter fun I : Finset (Fin n) ↦ I.card = k) = Finset.univ.powersetCard k := by
      ext I
      simp
    rw [hfilt_eq]
    have hterm_eq : ∀ I ∈ Finset.univ.powersetCard k,
        volume.real (constWidthSet n ∩ signOrthant I) =
          (1 / 2 ^ n) * (k : ℝ) * (n - k : ℝ) *
            volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) *
            volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n - k))) 1) *
            ∫ p in Real.subQuadSet, p.1 ^ (k - 1) * p.2 ^ (n - k - 1) := by
      intro I hI
      have hcard : I.card = k := (Finset.mem_powersetCard.mp hI).2
      have h := volume_real_constWidthSet_inter_signOrthant_eq
        (hcard ▸ hk1) (hcard ▸ hkn)
      rw [h]
      subst hcard
      rfl
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hsum_all, ← hfiber, hsplit_range, hzero_term, huniv_term, hmid_terms]
  have hΩ_ne : volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ 0 :=
    (volume_real_closedBall_one_pos n).ne'
  have hmid_rhs :
      (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) / 2 ^ n) *
          ∑ k ∈ Finset.Ico 1 n,
            (k : ℝ) * (n - k : ℝ) * (n.choose k : ℝ) *
              (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) *
                volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n - k))) 1) /
                volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) *
              ∫ p in Real.subQuadSet, p.1 ^ (k - 1) * p.2 ^ (n - k - 1) =
        ∑ k ∈ Finset.Ico 1 n,
          (1 / 2 ^ n) * (k : ℝ) * (n - k : ℝ) * (n.choose k : ℝ) *
            volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) *
            volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n - k))) 1) *
            ∫ p in Real.subQuadSet, p.1 ^ (k - 1) * p.2 ^ (n - k - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    field_simp [hΩ_ne]
  rw [mul_add, mul_add, hmid_rhs]
  ring

/-- Inequality Eq. (3) (`main.tex:274–276`) bounding `volume.real (constWidthSet n)` for
`1 ≤ n`. -/
theorem volume_real_constWidthSet_le_sum_orthant {n : ℕ} (hn : 1 ≤ n) :
    volume.real (constWidthSet n) ≤
      (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) / 2 ^ n) *
        ((√2) ^ n + (2 - √2) ^ n +
          ∑ k ∈ Finset.Ico 1 n,
            (k : ℝ) * (n - k : ℝ) * (n.choose k : ℝ) *
              (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) *
                volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n - k))) 1) /
                volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) *
              ∫ p in Real.subQuadSet, p.1 ^ (k - 1) * p.2 ^ (n - k - 1)) :=
  (volume_real_constWidthSet_eq_sum_orthant hn).le

end OrthantVolumes

/-! ### Corner-Triangle Bound Eq. (4), Product-of-Balls Bound, and Eq. (2) -/

section VolumeBounds

/-- Corner-triangle upper bound Eq. (4) (`main.tex:312–314`): for `1 ≤ n`, `0 < α`,
`0 < β`, and `Real.subQuadSet ⊆ Real.cornerTriangle α β`,
`Vol(M) ≤ (Ω_n / 2 ^ n) * ∑ k = 0..n, (α ^ k * Ω_k * (β ^ (n - k) * Ω_{n - k})) / Ω_n`. -/
theorem volume_real_constWidthSet_le_sum_ball_prod {n : ℕ} (hn : 1 ≤ n) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hsub : Real.subQuadSet ⊆ Real.cornerTriangle α β) :
    volume.real (constWidthSet n) ≤
      (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) / 2 ^ n) *
        ∑ k ∈ Finset.range (n + 1),
          (α ^ k * volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) *
            (β ^ (n - k) *
              volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n - k))) 1))) /
            volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  have h1 := volume_real_constWidthSet_le_sum_orthant hn
  have hΩ_pos : 0 < volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    volume_real_closedBall_one_pos n
  have hΩ_ne : volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ 0 := hΩ_pos.ne'
  have hΩ0 : volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1) = 1 := by
    have hv : (volume : Measure (EuclideanSpace ℝ (Fin 0))) = Measure.dirac 0 :=
      volume_euclideanSpace_eq_dirac (Fin 0)
    have hmem : (0 : EuclideanSpace ℝ (Fin 0)) ∈
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1 :=
      Metric.mem_closedBall_self zero_le_one
    simp [measureReal_def, hv, hmem]
  have hα_ge : √2 ≤ α := Real.sqrt_two_le_of_subQuadSet_subset_cornerTriangle hα hsub
  have hβ_ge : 2 - √2 ≤ β := Real.two_sub_sqrt_two_le_of_subQuadSet_subset_cornerTriangle hβ hsub
  have hs_le : √2 ≤ 2 := (Real.sqrt_le_left zero_le_two).mpr (by norm_num)
  have hpow_α : (√2) ^ n ≤ α ^ n := pow_le_pow_left₀ (Real.sqrt_nonneg 2) hα_ge n
  have hpow_β : (2 - √2) ^ n ≤ β ^ n := pow_le_pow_left₀ (sub_nonneg.mpr hs_le) hβ_ge n
  have hterm_le : ∀ k ∈ Finset.Ico 1 n,
      (k : ℝ) * (n - k : ℝ) * (n.choose k : ℝ) *
        (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) *
          volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n - k))) 1) /
          volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) *
        (∫ p in Real.subQuadSet, p.1 ^ (k - 1) * p.2 ^ (n - k - 1)) ≤
      (α ^ k * volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) *
        (β ^ (n - k) *
          volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n - k))) 1))) /
        volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    intro k hk
    rcases Finset.mem_Ico.mp hk with ⟨hk1, hkn⟩
    have hint_tri : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 ^ (k - 1) * p.2 ^ (n - k - 1))
        (Real.cornerTriangle α β) :=
      Real.integrableOn_pow_mul_pow_cornerTriangle hα hβ (k - 1) (n - k - 1)
    have hnonneg : ∀ p ∈ Real.cornerTriangle α β, 0 ≤ p.1 ^ (k - 1) * p.2 ^ (n - k - 1) := by
      intro p hp
      rcases Real.mem_cornerTriangle.mp hp with ⟨hp1, hp2, _⟩
      exact mul_nonneg (pow_nonneg hp1 _) (pow_nonneg hp2 _)
    have hint_mono :
        ∫ p in Real.subQuadSet, p.1 ^ (k - 1) * p.2 ^ (n - k - 1) ≤
          ∫ p in Real.cornerTriangle α β, p.1 ^ (k - 1) * p.2 ^ (n - k - 1) :=
      setIntegral_mono_set hint_tri
        (ae_restrict_of_forall_mem (Real.measurableSet_cornerTriangle α β) hnonneg)
        hsub.eventuallySubset
    have hscale := Real.setIntegral_cornerTriangle_scale hα hβ (k - 1) (n - k - 1)
    have hIkl := Real.mul_integral_cornerTriangle_one_one hk1 hkn
    have hk_exp : k - 1 + 1 = k := by omega
    have hnk_exp : n - k - 1 + 1 = n - k := by omega
    have hc_ne : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn.le).ne'
    have hcomb :
        (k : ℝ) * (n - k : ℝ) * (n.choose k : ℝ) *
            ∫ p in Real.subQuadSet, p.1 ^ (k - 1) * p.2 ^ (n - k - 1) ≤
          α ^ k * β ^ (n - k) := by
      calc
        (k : ℝ) * (n - k : ℝ) * (n.choose k : ℝ) *
            ∫ p in Real.subQuadSet, p.1 ^ (k - 1) * p.2 ^ (n - k - 1)
            ≤ (k : ℝ) * (n - k : ℝ) * (n.choose k : ℝ) *
                ∫ p in Real.cornerTriangle α β, p.1 ^ (k - 1) * p.2 ^ (n - k - 1) :=
              mul_le_mul_of_nonneg_left hint_mono
                (mul_nonneg
                  (mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr (by exact_mod_cast hkn.le)))
                  (Nat.cast_nonneg _))
        _ = (k : ℝ) * (n - k : ℝ) * (n.choose k : ℝ) *
              (α ^ k * β ^ (n - k) *
                ∫ p in Real.cornerTriangle 1 1, p.1 ^ (k - 1) * p.2 ^ (n - k - 1)) := by
              rw [hscale, hk_exp, hnk_exp]
        _ = (n.choose k : ℝ) * (α ^ k * β ^ (n - k)) *
              ((k : ℝ) * (n - k : ℝ) *
                ∫ p in Real.cornerTriangle 1 1, p.1 ^ (k - 1) * p.2 ^ (n - k - 1)) := by
              ring
        _ = (n.choose k : ℝ) * (α ^ k * β ^ (n - k)) * ((n.choose k : ℝ))⁻¹ := by rw [hIkl]
        _ = α ^ k * β ^ (n - k) := by field_simp [hc_ne]
    have hΩ_factor : 0 ≤
        volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) *
          volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n - k))) 1) /
          volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
      positivity
    have hmul := mul_le_mul_of_nonneg_right hcomb hΩ_factor
    calc
      (k : ℝ) * (n - k : ℝ) * (n.choose k : ℝ) *
          (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) *
            volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n - k))) 1) /
            volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) *
          ∫ p in Real.subQuadSet, p.1 ^ (k - 1) * p.2 ^ (n - k - 1)
          = ((k : ℝ) * (n - k : ℝ) * (n.choose k : ℝ) *
              ∫ p in Real.subQuadSet, p.1 ^ (k - 1) * p.2 ^ (n - k - 1)) *
            (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) *
              volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n - k))) 1) /
              volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) := by ring
      _ ≤ (α ^ k * β ^ (n - k)) *
            (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) *
              volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n - k))) 1) /
              volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) := hmul
      _ = (α ^ k * volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) *
            (β ^ (n - k) *
              volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n - k))) 1))) /
            volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by ring
  have hsum_le :
      (√2) ^ n + (2 - √2) ^ n +
        ∑ k ∈ Finset.Ico 1 n,
          (k : ℝ) * (n - k : ℝ) * (n.choose k : ℝ) *
            (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) *
              volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n - k))) 1) /
              volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) *
            ∫ p in Real.subQuadSet, p.1 ^ (k - 1) * p.2 ^ (n - k - 1) ≤
      ∑ k ∈ Finset.range (n + 1),
        (α ^ k * volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) *
          (β ^ (n - k) * volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n - k))) 1))) /
          volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    rw [Finset.sum_range_succ, ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hn]
    have hzero_term :
        (α ^ 0 * volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1) *
          (β ^ (n - 0) * volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n - 0))) 1))) /
          volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) = β ^ n := by
      simp only [pow_zero, one_mul, Nat.sub_zero, hΩ0]
      field_simp [hΩ_ne]
    have huniv_term :
        (α ^ n * volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) *
          (β ^ (n - n) * volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n - n))) 1))) /
          volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) = α ^ n := by
      have hΩnn :
          volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n - n))) 1) = 1 := by
        have h : ∀ m : ℕ, m = 0 →
            volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) = 1 := by
          rintro _ rfl
          exact hΩ0
        exact h _ (Nat.sub_self n)
      rw [hΩnn, Nat.sub_self, pow_zero, mul_one]
      field_simp [hΩ_ne]
    rw [hzero_term, huniv_term]
    have hmid_le := Finset.sum_le_sum hterm_le
    linarith [hpow_α, hpow_β, hmid_le]
  exact h1.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))

/-- Product-of-balls volume bound (`main.tex:315`): for all `n k : ℕ` with `k ≤ n` and
`0 ≤ α`, `0 ≤ β`,
`α ^ k * Ω_k * (β ^ (n - k) * Ω_{n - k}) ≤ √(α ^ 2 + β ^ 2) ^ n * Ω_n`. -/
theorem mul_volume_real_closedBall_le {n k : ℕ} (hk : k ≤ n) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    α ^ k * volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) *
        (β ^ (n - k) * volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n - k))) 1)) ≤
      √(α ^ 2 + β ^ 2) ^ n * volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  let E₁ := EuclideanSpace ℝ (Fin k)
  let E₂ := EuclideanSpace ℝ (Fin (n - k))
  let E := EuclideanSpace ℝ (Fin n)
  have hE₁ : volume.real (Metric.closedBall (0 : E₁) α) =
      α ^ k * volume.real (Metric.closedBall (0 : E₁) 1) := by
    rw [Measure.addHaar_real_closedBall' volume (0 : E₁) hα, finrank_euclideanSpace_fin]
  have hE₂ : volume.real (Metric.closedBall (0 : E₂) β) =
      β ^ (n - k) * volume.real (Metric.closedBall (0 : E₂) 1) := by
    rw [Measure.addHaar_real_closedBall' volume (0 : E₂) hβ, finrank_euclideanSpace_fin]
  have hE : volume.real (Metric.closedBall (0 : E) √(α ^ 2 + β ^ 2)) =
      √(α ^ 2 + β ^ 2) ^ n * volume.real (Metric.closedBall (0 : E) 1) := by
    rw [Measure.addHaar_real_closedBall' volume (0 : E) (Real.sqrt_nonneg _),
      finrank_euclideanSpace_fin]
  change α ^ k * volume.real (Metric.closedBall (0 : E₁) 1) *
      (β ^ (n - k) * volume.real (Metric.closedBall (0 : E₂) 1)) ≤
    √(α ^ 2 + β ^ 2) ^ n * volume.real (Metric.closedBall (0 : E) 1)
  rw [← hE₁, ← hE₂, ← hE]
  have hprod :
      volume.real (Metric.closedBall (0 : E₁) α) * volume.real (Metric.closedBall (0 : E₂) β) =
        volume.real (Metric.closedBall (0 : E₁) α ×ˢ Metric.closedBall (0 : E₂) β) := by
    rw [measureReal_def, measureReal_def, measureReal_def, Measure.volume_eq_prod,
      Measure.prod_prod, ENNReal.toReal_mul]
  rw [hprod]
  let eSum : Fin k ⊕ Fin (n - k) ≃ Fin n := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))
  let Φ : WithLp 2 (E₁ × E₂) ≃ₗᵢ[ℝ] E :=
    (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin k ⊕ Fin (n - k) ↦ ℝ)).symm.trans
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eSum)
  let ψ : E₁ × E₂ → E := fun z ↦ Φ (WithLp.toLp 2 z)
  have hψ_mp : MeasurePreserving ψ :=
    Φ.measurePreserving.comp (WithLp.volume_preserving_toLp E₁ E₂)
  have hsub :
      Metric.closedBall (0 : E₁) α ×ˢ Metric.closedBall (0 : E₂) β ⊆
        ψ ⁻¹' Metric.closedBall (0 : E) √(α ^ 2 + β ^ 2) := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    rw [Set.mem_preimage, mem_closedBall_zero_iff]
    rw [mem_closedBall_zero_iff] at hx hy
    have hsq : ‖ψ (x, y)‖ ^ 2 ≤ (√(α ^ 2 + β ^ 2)) ^ 2 := by
      calc
        ‖ψ (x, y)‖ ^ 2 = ‖WithLp.toLp 2 (x, y)‖ ^ 2 := by
          dsimp only [ψ]
          rw [Φ.norm_map]
        _ = ‖x‖ ^ 2 + ‖y‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 _
        _ ≤ α ^ 2 + β ^ 2 :=
          add_le_add (pow_le_pow_left₀ (norm_nonneg _) hx 2)
            (pow_le_pow_left₀ (norm_nonneg _) hy 2)
        _ = (√(α ^ 2 + β ^ 2)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
    exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp hsq
  calc
    volume.real (Metric.closedBall (0 : E₁) α ×ˢ Metric.closedBall (0 : E₂) β)
        ≤ volume.real (ψ ⁻¹' Metric.closedBall (0 : E) √(α ^ 2 + β ^ 2)) :=
          measureReal_mono hsub
            (by
              rw [hψ_mp.measure_preimage measurableSet_closedBall.nullMeasurableSet]
              exact isBounded_closedBall.measure_lt_top.ne)
    _ = volume.real (Metric.closedBall (0 : E) √(α ^ 2 + β ^ 2)) :=
          hψ_mp.measureReal_preimage measurableSet_closedBall.nullMeasurableSet

/-- Exponential-plus-linear volume upper bound for `constWidthSet n` from any corner triangle
`Real.cornerTriangle α β` containing `Real.subQuadSet` (`main.tex:315–318`). -/
theorem volume_real_constWidthSet_le_of_subset_cornerTriangle (n : ℕ) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hsub : Real.subQuadSet ⊆ Real.cornerTriangle α β) :
    volume.real (constWidthSet n) ≤
      (n + 1 : ℝ) * (√(α ^ 2 + β ^ 2) / 2) ^ n *
        volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  by_cases hn : n = 0
  · subst hn
    have hconst_univ : constWidthSet 0 = Set.univ :=
      Set.eq_univ_of_forall fun v ↦ by rw [Subsingleton.elim v 0]; exact zero_mem_constWidthSet 0
    have hball_univ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1 = Set.univ :=
      Set.eq_univ_of_forall fun v ↦ by
        rw [Subsingleton.elim v 0]; exact Metric.mem_closedBall_self zero_le_one
    have hv : (volume : Measure (EuclideanSpace ℝ (Fin 0))) = Measure.dirac 0 :=
      volume_euclideanSpace_eq_dirac (Fin 0)
    simp [hconst_univ, hball_univ, measureReal_def, hv]
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have h2 := volume_real_constWidthSet_le_sum_ball_prod hn1 hα hβ hsub
    have hΩ_pos : 0 < volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      volume_real_closedBall_one_pos n
    have hsum_le :
        ∑ k ∈ Finset.range (n + 1),
            (α ^ k * volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) *
              (β ^ (n - k) *
                volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n - k))) 1))) /
              volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ≤
          (n + 1 : ℝ) * √(α ^ 2 + β ^ 2) ^ n := by
      have hterm : ∀ k ∈ Finset.range (n + 1),
          (α ^ k * volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) *
            (β ^ (n - k) *
              volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n - k))) 1))) /
            volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ≤
          √(α ^ 2 + β ^ 2) ^ n := by
        intro k hk
        have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        exact (div_le_iff₀ hΩ_pos).mpr (mul_volume_real_closedBall_le hk_le hα.le hβ.le)
      calc
        ∑ k ∈ Finset.range (n + 1),
            (α ^ k * volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) *
              (β ^ (n - k) *
                volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n - k))) 1))) /
              volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
            ≤ ∑ _k ∈ Finset.range (n + 1), √(α ^ 2 + β ^ 2) ^ n := Finset.sum_le_sum hterm
        _ = (n + 1 : ℝ) * √(α ^ 2 + β ^ 2) ^ n := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            push_cast
            rfl
    calc
      volume.real (constWidthSet n)
          ≤ (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) / 2 ^ n) *
              ∑ k ∈ Finset.range (n + 1),
                (α ^ k * volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) *
                  (β ^ (n - k) *
                    volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n - k))) 1))) /
                  volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := h2
      _ ≤ (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) / 2 ^ n) *
            ((n + 1 : ℝ) * √(α ^ 2 + β ^ 2) ^ n) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (n + 1 : ℝ) * (√(α ^ 2 + β ^ 2) / 2) ^ n *
            volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
          rw [div_pow]
          ring

/-- Optimal exponential volume upper bound for `constWidthSet n` using `Real.optRadius`
(Eq. (2) / Eq. (6), `main.tex:260–263, 320–323`). -/
theorem volume_real_constWidthSet_le_optRadius (n : ℕ) :
    volume.real (constWidthSet n) ≤
      (n + 1 : ℝ) * (Real.optRadius / 2) ^ n *
        volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  obtain ⟨α, hα, β, hβ, hineq, hreq⟩ := Real.mem_optRadiusSet.mp Real.optRadius_mem
  have hsub : Real.subQuadSet ⊆ Real.cornerTriangle α β :=
    Real.subQuadSet_subset_cornerTriangle_of_ineq hα hβ hineq
  have h := volume_real_constWidthSet_le_of_subset_cornerTriangle n hα hβ hsub
  rwa [← hreq] at h

/-- Main exponential volume estimate Eq. (2) (`main.tex:260–263`): there exists
`0 < σ < 9 / 10` such that `Vol(M) ≤ (n + 1) * σ ^ n * Ω_n` for every `n : ℕ`. -/
theorem exists_sigma_lt_nine_tenths_volume_real_constWidthSet_le :
    ∃ σ : ℝ, 0 < σ ∧ σ < 9 / 10 ∧ ∀ n : ℕ,
      volume.real (constWidthSet n) ≤
        (n + 1 : ℝ) * σ ^ n *
          volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  ⟨Real.optRadius / 2, by linarith [Real.optRadius_pos], Real.half_optRadius_lt_nine_tenths,
    volume_real_constWidthSet_le_optRadius⟩

end VolumeBounds

end EuclideanSpace

end Papers.arxiv_2405_18501
