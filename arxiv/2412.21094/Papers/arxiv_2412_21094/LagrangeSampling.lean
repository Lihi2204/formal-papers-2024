module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luis Daniel Abreu, Franz Luef, and Mohammed Ziyat, "Beurling density theorems for sampling and
interpolation on the flat cylinder", arXiv:2412.21094 (v2), https://arxiv.org/abs/2412.21094
(DOI: 10.1016/j.bulsci.2026.103892). Original paper copyright (c) 2024-2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2412_21094.LagrangeResidues

/-!
# Cylindrical Lagrange Sampling Series (Corollary 3)

Formalization of Corollary 3 (`L1251`–`L1262`) from Section 3.2 of
`Manuscript_Quasi_Tori.tex` (`arXiv:2412.21094v2`):
for `0 < α < β`, a separated sequence `zSeq` uniformly close to `(i π / β) ℤ`, and any
`F ∈ MemCylinderFockInf α ν` (`ν : ℝ` arbitrary), the Lagrange-type cylindrical sampling expansion
`∑' k : ℤ, cylinderWeierstrassQuasiLagrangeTerm α β ν zSeq F k z` converges pointwise to `F z`
(`cylinderWeierstrass_sampling_series_hasSum`) and uniformly on compact subsets of `ℂ`
(`cylinderWeierstrass_sampling_series`), together with the counterexample
`not_corollary3_unmodified_of_not_int` showing that using the untwisted Weierstrass product
`cylinderWeierstrassProd` fails when `ν ∉ ℤ`.

## Main declarations

- `cylinderWeierstrass_sampling_series_hasSum`, `cylinderWeierstrass_sampling_series_hasSum_nuZero`
- `cylinderWeierstrass_sampling_series`
- `not_corollary3_unmodified_of_not_int`

## Source correspondence

From `Manuscript_Quasi_Tori.tex` (`arXiv:2412.21094v2`):
- Corollary 3 (`L1251`–`L1262`): `cylinderWeierstrass_sampling_series` and
  `not_corollary3_unmodified_of_not_int` (see `README.md#formalization-notes`).
-/

public noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace Topology InnerProductSpace Complex
open scoped Real ENNReal NNReal ComplexConjugate Pointwise

namespace Papers.arxiv_2412_21094

/-! ### Lagrange-Type Cylindrical Sampling Series (Corollary 3, `L1251`–`L1262`) -/

private lemma exists_contour_heights_pos_neg {β Q : ℝ} (hβ : 0 < β) (hQ : 0 ≤ Q)
    {zSeq : ℤ → ℂ} (hIm : ∀ k : ℤ, |(zSeq k).im - (Real.pi / β) * (k : ℝ)| ≤ Q) (z_im : ℝ) :
    ∃ η₀ > 0, η₀ ≤ 1 / 4 ∧
      (∃ Y_pos : ℕ → ℝ, (∀ N : ℕ, (N : ℝ) ≤ Y_pos N) ∧ (∀ N : ℕ, Y_pos N ≤ (N : ℝ) + 1) ∧
        (∀ N : ℕ, Y_pos N ≠ z_im) ∧ (∀ (N : ℕ) (k : ℤ), η₀ ≤ |Y_pos N - (zSeq k).im|)) ∧
      (∃ Y_neg : ℕ → ℝ, (∀ N : ℕ, -((N : ℝ) + 1) ≤ Y_neg N) ∧ (∀ N : ℕ, Y_neg N ≤ -(N : ℝ)) ∧
        (∀ N : ℕ, Y_neg N ≠ z_im) ∧ (∀ (N : ℕ) (k : ℤ), η₀ ≤ |Y_neg N - (zSeq k).im|)) := by
  let M_cnt : ℕ := 2 * Nat.ceil ((β / Real.pi) * (2 * Q + 2)) + 4
  let η₀ : ℝ := (1 / 4) / ((M_cnt : ℝ) + 1)
  have hη₀_pos : 0 < η₀ := by dsimp [η₀]; positivity
  have hη₀_le : η₀ ≤ 1 / 4 := by
    dsimp [η₀]; rw [div_le_iff₀ (by positivity)]; linarith [show (0 : ℝ) ≤ M_cnt by positivity]
  have hex_Y : ∀ N : ℕ, ∃ Y : ℝ, (N : ℝ) ≤ Y ∧ Y ≤ (N : ℝ) + 1 ∧ Y ≠ z_im ∧
      ∀ k : ℤ, η₀ ≤ |Y - (zSeq k).im| := by
    intro N
    let a_N : ℤ := ⌊(β / Real.pi) * ((N : ℝ) - 1 - Q)⌋
    let b_N : ℤ := ⌈(β / Real.pi) * ((N : ℝ) + 2 + Q)⌉
    let S_N : Finset ℤ := Finset.Icc a_N b_N
    have hSN_card : (S_N.card : ℝ) ≤ (M_cnt : ℝ) := by
      dsimp [S_N]; rw [Int.card_Icc]
      have hsub_nn : (0 : ℤ) ≤ b_N + 1 - a_N := by
        have : (a_N : ℝ) ≤ (b_N : ℝ) + 1 := by
          have h1 : (a_N : ℝ) ≤ (β / Real.pi) * ((N : ℝ) - 1 - Q) := Int.floor_le _
          have h2 : (β / Real.pi) * ((N : ℝ) + 2 + Q) ≤ (b_N : ℝ) := Int.le_ceil _
          have h3 : 0 ≤ (β / Real.pi) * (3 + 2 * Q) := by positivity
          linarith
        have : ((a_N : ℤ) : ℝ) < ((b_N + 2 : ℤ) : ℝ) := by push_cast; linarith
        have : a_N < b_N + 2 := by exact_mod_cast this
        omega
      have hcast : (((b_N + 1 - a_N).toNat : ℕ) : ℝ) = (b_N : ℝ) + 1 - (a_N : ℝ) := by
        have h1 : ((b_N + 1 - a_N).toNat : ℤ) = b_N + 1 - a_N := Int.toNat_of_nonneg hsub_nn
        have h2 := congrArg (Int.cast (R := ℝ)) h1; push_cast at h2; exact h2
      rw [hcast]
      have h1 : (b_N : ℝ) < (β / Real.pi) * ((N : ℝ) + 2 + Q) + 1 := Int.ceil_lt_add_one _
      have h2 : (β / Real.pi) * ((N : ℝ) - 1 - Q) - 1 < (a_N : ℝ) := Int.sub_one_lt_floor _
      have h3 := Nat.le_ceil ((β / Real.pi) * (2 * Q + 2))
      have h4 : (β / Real.pi) * ((N : ℝ) + 2 + Q) - (β / Real.pi) * ((N : ℝ) - 1 - Q) =
          (β / Real.pi) * (2 * Q + 2) + (β / Real.pi) := by ring
      have h5 : (β / Real.pi) ≤ (β / Real.pi) * (2 * Q + 2) := by
        nlinarith [div_pos hβ Real.pi_pos, hQ]
      dsimp [M_cnt]; push_cast; linarith
    let Bad : Set ℝ := {z_im} ∪ ⋃ k ∈ S_N, Ioo ((zSeq k).im - η₀) ((zSeq k).im + η₀)
    have hBad_lt : volume Bad < volume (Icc (N : ℝ) ((N : ℝ) + 1)) := by
      rw [Real.volume_Icc, show (N : ℝ) + 1 - (N : ℝ) = 1 by ring, ENNReal.ofReal_one]
      calc volume Bad ≤ volume ({z_im} : Set ℝ) +
            ∑ k ∈ S_N, volume (Ioo ((zSeq k).im - η₀) ((zSeq k).im + η₀)) :=
          (measure_union_le _ _).trans (add_le_add le_rfl (measure_biUnion_finset_le _ _))
        _ = ∑ _k ∈ S_N, ENNReal.ofReal (2 * η₀) := by
          rw [measure_singleton, zero_add]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Real.volume_Ioo]; congr 1; ring
        _ = ENNReal.ofReal ((S_N.card : ℝ) * (2 * η₀)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
        _ < 1 := by
          rw [← ENNReal.ofReal_one]
          refine (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr ?_
          dsimp [η₀]
          rw [show (S_N.card : ℝ) * (2 * ((1 / 4) / ((M_cnt : ℝ) + 1))) =
            ((S_N.card : ℝ) * (1 / 2)) / ((M_cnt : ℝ) + 1) by ring, div_lt_one (by positivity)]
          linarith
    have hdiff_ne : (Icc (N : ℝ) ((N : ℝ) + 1) \ Bad).Nonempty := by
      by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
      exact hBad_lt.not_ge (measure_mono (Set.sdiff_eq_empty.mp hempty))
    obtain ⟨Y, ⟨hYN1, hYN2⟩, hY_bad⟩ := hdiff_ne
    refine ⟨Y, hYN1, hYN2, fun h ↦ hY_bad (Or.inl h), fun k ↦ ?_⟩
    by_cases hkS : k ∈ S_N
    · by_contra hlt; push Not at hlt
      exact hY_bad (Or.inr (Set.mem_biUnion hkS
        (Set.mem_Ioo.mpr ⟨by linarith [(abs_sub_lt_iff.mp hlt).2],
          by linarith [(abs_sub_lt_iff.mp hlt).1]⟩)))
    · have him_k := abs_le.mp (hIm k)
      have hnot_Icc : ¬ (a_N ≤ k ∧ k ≤ b_N) := fun h ↦ hkS (Finset.mem_Icc.mpr h)
      have hfar : 1 ≤ |Y - (zSeq k).im| := by
        rcases lt_or_ge k a_N with hlt | hge
        · have hk1 : (k : ℝ) ≤ (a_N : ℝ) - 1 := by
            have : k ≤ a_N - 1 := by omega
            have := (Int.cast_le (R := ℝ)).mpr this; push_cast at this; exact this
          have ha1 : (a_N : ℝ) ≤ (β / Real.pi) * ((N : ℝ) - 1 - Q) := Int.floor_le _
          have hpi := mul_le_mul_of_nonneg_left (by linarith [hk1, ha1] :
            (k : ℝ) ≤ (β / Real.pi) * ((N : ℝ) - 1 - Q)) (show 0 ≤ Real.pi / β by positivity)
          rw [show (Real.pi / β) * ((β / Real.pi) * ((N : ℝ) - 1 - Q)) = (N : ℝ) - 1 - Q by
            field_simp [hβ.ne', Real.pi_pos.ne']] at hpi
          exact le_abs.mpr (Or.inl (by linarith))
        · have hgt : b_N < k := not_le.mp fun hle ↦ hnot_Icc ⟨hge, hle⟩
          have hk1 : (b_N : ℝ) + 1 ≤ (k : ℝ) := by
            have : b_N + 1 ≤ k := by omega
            have := (Int.cast_le (R := ℝ)).mpr this; push_cast at this; exact this
          have hb1 : (β / Real.pi) * ((N : ℝ) + 2 + Q) ≤ (b_N : ℝ) := Int.le_ceil _
          have hpi := mul_le_mul_of_nonneg_left (by linarith [hb1, hk1] :
            (β / Real.pi) * ((N : ℝ) + 2 + Q) ≤ (k : ℝ)) (show 0 ≤ Real.pi / β by positivity)
          rw [show (Real.pi / β) * ((β / Real.pi) * ((N : ℝ) + 2 + Q)) = (N : ℝ) + 2 + Q by
            field_simp [hβ.ne', Real.pi_pos.ne']] at hpi
          exact le_abs.mpr (Or.inr (by linarith))
      linarith
  have hex_Y_neg : ∀ N : ℕ, ∃ Y : ℝ, -((N : ℝ) + 1) ≤ Y ∧ Y ≤ -(N : ℝ) ∧ Y ≠ z_im ∧
      ∀ k : ℤ, η₀ ≤ |Y - (zSeq k).im| := by
    intro N
    let a_N : ℤ := ⌊(β / Real.pi) * (-((N : ℝ) + 2) - Q)⌋
    let b_N : ℤ := ⌈(β / Real.pi) * (-(N : ℝ) + 1 + Q)⌉
    let S_N : Finset ℤ := Finset.Icc a_N b_N
    have hSN_card : (S_N.card : ℝ) ≤ (M_cnt : ℝ) := by
      dsimp [S_N]; rw [Int.card_Icc]
      have hsub_nn : (0 : ℤ) ≤ b_N + 1 - a_N := by
        have : (a_N : ℝ) ≤ (b_N : ℝ) + 1 := by
          have h1 : (a_N : ℝ) ≤ (β / Real.pi) * (-((N : ℝ) + 2) - Q) := Int.floor_le _
          have h2 : (β / Real.pi) * (-(N : ℝ) + 1 + Q) ≤ (b_N : ℝ) := Int.le_ceil _
          have h3 : 0 ≤ (β / Real.pi) * (3 + 2 * Q) := by positivity
          linarith
        have : ((a_N : ℤ) : ℝ) < ((b_N + 2 : ℤ) : ℝ) := by push_cast; linarith
        have : a_N < b_N + 2 := by exact_mod_cast this
        omega
      have hcast : (((b_N + 1 - a_N).toNat : ℕ) : ℝ) = (b_N : ℝ) + 1 - (a_N : ℝ) := by
        have h1 : ((b_N + 1 - a_N).toNat : ℤ) = b_N + 1 - a_N := Int.toNat_of_nonneg hsub_nn
        have h2 := congrArg (Int.cast (R := ℝ)) h1; push_cast at h2; exact h2
      rw [hcast]
      have h1 : (b_N : ℝ) < (β / Real.pi) * (-(N : ℝ) + 1 + Q) + 1 := Int.ceil_lt_add_one _
      have h2 : (β / Real.pi) * (-((N : ℝ) + 2) - Q) - 1 < (a_N : ℝ) := Int.sub_one_lt_floor _
      have h3 := Nat.le_ceil ((β / Real.pi) * (2 * Q + 2))
      dsimp [M_cnt]; push_cast
      linarith [show (β / Real.pi) * (-(N : ℝ) + 1 + Q) - (β / Real.pi) * (-((N : ℝ) + 2) - Q) =
        (β / Real.pi) * (2 * Q + 2) + (β / Real.pi) by ring,
        show (β / Real.pi) ≤ (β / Real.pi) * (2 * Q + 2) by
          nlinarith [div_pos hβ Real.pi_pos, hQ]]
    let Bad : Set ℝ := {z_im} ∪ ⋃ k ∈ S_N, Ioo ((zSeq k).im - η₀) ((zSeq k).im + η₀)
    have hBad_lt : volume Bad < volume (Icc (-((N : ℝ) + 1)) (-(N : ℝ))) := by
      rw [Real.volume_Icc, show -(N : ℝ) - -((N : ℝ) + 1) = 1 by ring, ENNReal.ofReal_one]
      calc volume Bad ≤ volume ({z_im} : Set ℝ) +
            ∑ k ∈ S_N, volume (Ioo ((zSeq k).im - η₀) ((zSeq k).im + η₀)) :=
          (measure_union_le _ _).trans (add_le_add le_rfl (measure_biUnion_finset_le _ _))
        _ = ∑ _k ∈ S_N, ENNReal.ofReal (2 * η₀) := by
          rw [measure_singleton, zero_add]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Real.volume_Ioo]; congr 1; ring
        _ = ENNReal.ofReal ((S_N.card : ℝ) * (2 * η₀)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
        _ < 1 := by
          rw [← ENNReal.ofReal_one]
          refine (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr ?_
          dsimp [η₀]
          rw [show (S_N.card : ℝ) * (2 * ((1 / 4) / ((M_cnt : ℝ) + 1))) =
            ((S_N.card : ℝ) * (1 / 2)) / ((M_cnt : ℝ) + 1) by ring, div_lt_one (by positivity)]
          linarith
    have hdiff_ne : (Icc (-((N : ℝ) + 1)) (-(N : ℝ)) \ Bad).Nonempty := by
      by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
      exact hBad_lt.not_ge (measure_mono (Set.sdiff_eq_empty.mp hempty))
    obtain ⟨Y, ⟨hYN1, hYN2⟩, hY_bad⟩ := hdiff_ne
    refine ⟨Y, hYN1, hYN2, fun h ↦ hY_bad (Or.inl h), fun k ↦ ?_⟩
    by_cases hkS : k ∈ S_N
    · by_contra hlt; push Not at hlt
      exact hY_bad (Or.inr (Set.mem_biUnion hkS
        (Set.mem_Ioo.mpr ⟨by linarith [(abs_sub_lt_iff.mp hlt).2],
          by linarith [(abs_sub_lt_iff.mp hlt).1]⟩)))
    · have him_k := abs_le.mp (hIm k)
      have hnot_Icc : ¬ (a_N ≤ k ∧ k ≤ b_N) := fun h ↦ hkS (Finset.mem_Icc.mpr h)
      have hfar : 1 ≤ |Y - (zSeq k).im| := by
        rcases lt_or_ge k a_N with hlt | hge
        · have hk1 : (k : ℝ) ≤ (a_N : ℝ) - 1 := by
            have : k ≤ a_N - 1 := by omega
            have := (Int.cast_le (R := ℝ)).mpr this; push_cast at this; exact this
          have ha1 : (a_N : ℝ) ≤ (β / Real.pi) * (-((N : ℝ) + 2) - Q) := Int.floor_le _
          have hpi := mul_le_mul_of_nonneg_left (by linarith [hk1, ha1] :
            (k : ℝ) ≤ (β / Real.pi) * (-((N : ℝ) + 2) - Q) - 1) (show 0 ≤ Real.pi / β by
              positivity)
          rw [mul_sub, mul_one,
            show (Real.pi / β) * ((β / Real.pi) * (-((N : ℝ) + 2) - Q)) = -((N : ℝ) + 2) - Q by
              field_simp [hβ.ne', Real.pi_pos.ne']] at hpi
          exact le_abs.mpr (Or.inl (by linarith [div_pos Real.pi_pos hβ]))
        · have hgt : b_N < k := not_le.mp fun hle ↦ hnot_Icc ⟨hge, hle⟩
          have hk1 : (b_N : ℝ) + 1 ≤ (k : ℝ) := by
            have : b_N + 1 ≤ k := by omega
            have := (Int.cast_le (R := ℝ)).mpr this; push_cast at this; exact this
          have hb1 : (β / Real.pi) * (-(N : ℝ) + 1 + Q) ≤ (b_N : ℝ) := Int.le_ceil _
          have hpi := mul_le_mul_of_nonneg_left (by linarith [hb1, hk1] :
            (β / Real.pi) * (-(N : ℝ) + 1 + Q) + 1 ≤ (k : ℝ)) (show 0 ≤ Real.pi / β by
              positivity)
          rw [mul_add, mul_one,
            show (Real.pi / β) * ((β / Real.pi) * (-(N : ℝ) + 1 + Q)) = -(N : ℝ) + 1 + Q by
              field_simp [hβ.ne', Real.pi_pos.ne']] at hpi
          exact le_abs.mpr (Or.inr (by linarith [div_pos Real.pi_pos hβ]))
      linarith
  choose Y_pos hY_pos_lo hY_pos_hi hY_pos_ne hY_pos_far using hex_Y
  choose Y_neg hY_neg_lo hY_neg_hi hY_neg_ne hY_neg_far using hex_Y_neg
  exact ⟨η₀, hη₀_pos, hη₀_le, ⟨Y_pos, hY_pos_lo, hY_pos_hi, hY_pos_ne, hY_pos_far⟩,
    ⟨Y_neg, hY_neg_lo, hY_neg_hi, hY_neg_ne, hY_neg_far⟩⟩

private lemma weierstrass_cauchy_integrand_per {α β Q : ℝ}
    {zSeq : ℤ → ℂ} (hZ : IsUniformlyCloseToStripLattice β Q zSeq)
    {F : ℂ → ℂ} (hF_qp : IsCylinderQuasiPeriodic α 0 F) (z w : ℂ) :
    (F (w + 1) * Complex.exp (((β - α : ℝ) : ℂ) / 2 * (w + 1) ^ 2)) /
        (cylinderWeierstrassProd β zSeq (w + 1) *
          (Complex.exp (2 * Real.pi * Complex.I * (w + 1 - z)) - 1)) =
      (F w * Complex.exp (((β - α : ℝ) : ℂ) / 2 * w ^ 2)) /
        (cylinderWeierstrassProd β zSeq w *
          (Complex.exp (2 * Real.pi * Complex.I * (w - z)) - 1)) := by
  have hG_qp := isCylinderQuasiPeriodic_cylinderWeierstrassProd hZ
  have hF1 : F (w + 1) = Complex.exp ((α / 2 : ℂ) + (α : ℂ) * w) * F w := by
    simpa using hF_qp w 1
  have hG1 : cylinderWeierstrassProd β zSeq (w + 1) =
      Complex.exp ((β / 2 : ℂ) + (β : ℂ) * w) * cylinderWeierstrassProd β zSeq w := by
    simpa using hG_qp w 1
  have hexp_q : Complex.exp (((β - α : ℝ) : ℂ) / 2 * (w + 1) ^ 2) =
      Complex.exp (((β - α : ℝ) : ℂ) / 2 + ((β - α : ℝ) : ℂ) * w) *
        Complex.exp (((β - α : ℝ) : ℂ) / 2 * w ^ 2) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hexp_2pi : Complex.exp (2 * Real.pi * Complex.I * (w + 1 - z)) =
      Complex.exp (2 * Real.pi * Complex.I * (w - z)) := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (w + 1 - z) =
        2 * Real.pi * Complex.I * (w - z) + (1 : ℤ) * (2 * Real.pi * Complex.I) by
          push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hF1, hG1, hexp_q, hexp_2pi]
  by_cases hDen0 : cylinderWeierstrassProd β zSeq w *
      (Complex.exp (2 * Real.pi * Complex.I * (w - z)) - 1) = 0
  · have hDen1 : (Complex.exp ((β / 2 : ℂ) + (β : ℂ) * w) *
        cylinderWeierstrassProd β zSeq w) *
        (Complex.exp (2 * Real.pi * Complex.I * (w - z)) - 1) = 0 := by
      rw [mul_assoc, hDen0, mul_zero]
    rw [hDen0, hDen1, div_zero, div_zero]
  · have hfac : Complex.exp ((α / 2 : ℂ) + (α : ℂ) * w) *
        Complex.exp (((β - α : ℝ) : ℂ) / 2 + ((β - α : ℝ) : ℂ) * w) =
        Complex.exp ((β / 2 : ℂ) + (β : ℂ) * w) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc (Complex.exp ((α / 2 : ℂ) + (α : ℂ) * w) * F w *
            (Complex.exp (((β - α : ℝ) : ℂ) / 2 + ((β - α : ℝ) : ℂ) * w) *
              Complex.exp (((β - α : ℝ) : ℂ) / 2 * w ^ 2))) /
          (Complex.exp ((β / 2 : ℂ) + (β : ℂ) * w) * cylinderWeierstrassProd β zSeq w *
            (Complex.exp (2 * Real.pi * Complex.I * (w - z)) - 1))
        = (Complex.exp ((β / 2 : ℂ) + (β : ℂ) * w) *
            (F w * Complex.exp (((β - α : ℝ) : ℂ) / 2 * w ^ 2))) /
          (Complex.exp ((β / 2 : ℂ) + (β : ℂ) * w) *
            (cylinderWeierstrassProd β zSeq w *
              (Complex.exp (2 * Real.pi * Complex.I * (w - z)) - 1))) := by
          linear_combination (F w * Complex.exp (((β - α : ℝ) : ℂ) / 2 * w ^ 2) /
            (Complex.exp ((β / 2 : ℂ) + (β : ℂ) * w) *
              (cylinderWeierstrassProd β zSeq w *
                (Complex.exp (2 * Real.pi * Complex.I * (w - z)) - 1)))) * hfac
      _ = _ := mul_div_mul_left _ _ (Complex.exp_ne_zero _)

private lemma weierstrass_cauchy_horiz_bound {α β C_F c₁_G γ_minus γ_F η₀ x₀ : ℝ}
    (hαβ : α < β) (hCF : 0 < C_F) (hc₁_G : 0 < c₁_G) (hη₀ : 0 < η₀) (_hx₀ : 0 ≤ x₀)
    {zSeq : ℤ → ℂ} {F : ℂ → ℂ}
    (hF_le : ∀ w : ℂ, ‖F w‖ ≤ C_F * Real.exp ((α / 2) * ‖w‖ ^ 2 + γ_F * |w.im|))
    (hG_lo : ∀ w : ℂ, c₁_G * Real.exp (-γ_minus * |w.im|) *
        Metric.infDist w (cylinderLift (Set.range zSeq)) ≤
      ‖cylinderWeierstrassProd β zSeq w‖ * Real.exp (-(β / 2) * ‖w‖ ^ 2))
    {z : ℂ} (x y : ℝ) (hx : x ∈ Icc x₀ (x₀ + 1)) (hy_z : |z.im| + 1 ≤ |y|)
    (hy_k : ∀ k : ℤ, η₀ ≤ |y - (zSeq k).im|) :
    ‖(F ((x : ℂ) + (y : ℂ) * I) *
        Complex.exp (((β - α : ℝ) : ℂ) / 2 * ((x : ℂ) + (y : ℂ) * I) ^ 2)) /
        (cylinderWeierstrassProd β zSeq ((x : ℂ) + (y : ℂ) * I) *
          (Complex.exp (2 * Real.pi * Complex.I * (((x : ℂ) + (y : ℂ) * I) - z)) - 1))‖ ≤
      (C_F * Real.exp (((β - α) / 2) * (x₀ + 1) ^ 2) /
        (c₁_G * η₀ * (1 - Real.exp (-2 * Real.pi)))) *
        Real.exp (-(β - α) * y ^ 2 + (γ_minus + γ_F) * |y|) := by
  let w : ℂ := (x : ℂ) + (y : ℂ) * I
  have hw_re : w.re = x := by simp [w]
  have hw_im : w.im = y := by simp [w]
  have hinf_ge : η₀ ≤ Metric.infDist w (cylinderLift (Set.range zSeq)) := by
    refine (Metric.le_infDist ⟨zSeq 0, mem_cylinderLift_iff.mpr
      ⟨zSeq 0, Set.mem_range_self 0, 0, by simp⟩⟩).mpr fun u hu ↦ ?_
    obtain ⟨_, ⟨k, rfl⟩, m, rfl⟩ := mem_cylinderLift_iff.mp hu
    refine (hy_k k).trans ?_
    rw [dist_eq_norm, show y - (zSeq k).im = (w - (zSeq k + (m : ℂ))).im by simp [w]]
    exact Complex.abs_im_le_norm _
  have hG_bd := hG_lo w
  rw [hw_im] at hG_bd
  have hG_low : c₁_G * Real.exp (-γ_minus * |y|) * η₀ * Real.exp ((β / 2) * ‖w‖ ^ 2) ≤
      ‖cylinderWeierstrassProd β zSeq w‖ := by
    have h1 := (mul_le_mul_of_nonneg_left hinf_ge (by positivity : 0 ≤ c₁_G * Real.exp
      (-γ_minus * |y|))).trans hG_bd
    calc c₁_G * Real.exp (-γ_minus * |y|) * η₀ * Real.exp ((β / 2) * ‖w‖ ^ 2)
        ≤ (‖cylinderWeierstrassProd β zSeq w‖ * Real.exp (-(β / 2) * ‖w‖ ^ 2)) *
            Real.exp ((β / 2) * ‖w‖ ^ 2) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = ‖cylinderWeierstrassProd β zSeq w‖ := by
          rw [mul_assoc, ← Real.exp_add]; simp
  have h2pi_low : 1 - Real.exp (-2 * Real.pi) ≤
      ‖Complex.exp (2 * Real.pi * Complex.I * (w - z)) - 1‖ := by
    rcases le_abs.mp hy_z with hy_pos | hy_neg
    · have him_ge : 1 ≤ (w - z).im := by simp [w]; linarith [le_abs_self z.im]
      have hexp_le : ‖Complex.exp (2 * Real.pi * Complex.I * (w - z))‖ ≤ Real.exp (-2 *
        Real.pi) := by
        rw [norm_cexp_two_pi_I_mul]; exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
      have htri := norm_sub_norm_le (1 : ℂ) (Complex.exp (2 * Real.pi * Complex.I * (w - z)))
      rw [norm_one, norm_sub_rev] at htri; linarith
    · have him_le : (w - z).im ≤ -1 := by simp [w]; linarith [neg_le_abs z.im]
      have hexp_ge : Real.exp (2 * Real.pi) ≤ ‖Complex.exp (2 * Real.pi * Complex.I * (w -
        z))‖ := by
        rw [norm_cexp_two_pi_I_mul]; exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
      have htri := norm_sub_norm_le (Complex.exp (2 * Real.pi * Complex.I * (w - z))) (1 : ℂ)
      rw [norm_one] at htri
      have hpi2 : Real.exp (-2 * Real.pi) + Real.exp (2 * Real.pi) ≥ 2 := by
        linarith [Real.add_one_le_exp (-2 * Real.pi), Real.add_one_le_exp (2 * Real.pi)]
      linarith
  have hDen_low : c₁_G * η₀ * (1 - Real.exp (-2 * Real.pi)) *
      Real.exp ((β / 2) * ‖w‖ ^ 2 - γ_minus * |y|) ≤
      ‖cylinderWeierstrassProd β zSeq w *
        (Complex.exp (2 * Real.pi * Complex.I * (w - z)) - 1)‖ := by
    rw [norm_mul]
    have h1 := mul_le_mul hG_low h2pi_low
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos]))) (by positivity)
    refine le_trans (le_of_eq ?_) h1
    rw [show (β / 2) * ‖w‖ ^ 2 - γ_minus * |y| = -γ_minus * |y| + (β / 2) * ‖w‖ ^ 2 by ring,
      Real.exp_add]
    ring
  have hNum_up : ‖F w * Complex.exp (((β - α : ℝ) : ℂ) / 2 * w ^ 2)‖ ≤
      C_F * Real.exp (((β - α) / 2) * (x₀ + 1) ^ 2) *
        Real.exp ((β / 2) * ‖w‖ ^ 2 - (β - α) * y ^ 2 + γ_F * |y|) := by
    rw [norm_mul, Complex.norm_exp]
    have hre_w2 : (((β - α : ℝ) : ℂ) / 2 * w ^ 2).re = ((β - α) / 2) * (x ^ 2 - y ^ 2) := by
      simp [w, sq, Complex.mul_re, Complex.mul_im]
    rw [hre_w2]
    have hw_norm_sq : ‖w‖ ^ 2 = x ^ 2 + y ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hw_re, hw_im, sq, sq]
    have hx_sq : x ^ 2 ≤ (x₀ + 1) ^ 2 := by
      have hx_nn : 0 ≤ x := by linarith [hx.1]
      exact (sq_le_sq₀ hx_nn (by linarith)).mpr hx.2
    have hFw := hF_le w
    rw [hw_im] at hFw
    refine (mul_le_mul_of_nonneg_right hFw (Real.exp_pos _).le).trans ?_
    rw [mul_assoc, ← Real.exp_add, mul_assoc C_F, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hCF.le
    have hba_nn : 0 ≤ (β - α) / 2 := by linarith
    have h1 := mul_le_mul_of_nonneg_left hx_sq hba_nn
    rw [hw_norm_sq]
    have h2 : (α / 2) * (x ^ 2 + y ^ 2) + γ_F * |y| + ((β - α) / 2) * (x ^ 2 - y ^ 2) =
        (β / 2) * (x ^ 2 + y ^ 2) - (β - α) * y ^ 2 + γ_F * |y| := by ring
    have h3 : 0 ≤ ((β - α) / 2) * (x₀ + 1) ^ 2 := by positivity
    linarith
  change ‖(F w * Complex.exp (((β - α : ℝ) : ℂ) / 2 * w ^ 2)) /
      (cylinderWeierstrassProd β zSeq w *
        (Complex.exp (2 * Real.pi * Complex.I * (w - z)) - 1))‖ ≤ _
  rw [norm_div]
  have hden_pos : 0 < c₁_G * η₀ * (1 - Real.exp (-2 * Real.pi)) *
      Real.exp ((β / 2) * ‖w‖ ^ 2 - γ_minus * |y|) :=
    mul_pos (mul_pos (mul_pos hc₁_G hη₀)
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])))) (Real.exp_pos _)
  refine (div_le_div₀ (by positivity) hNum_up hden_pos hDen_low).trans_eq ?_
  rw [mul_div_mul_comm, ← Real.exp_sub]; ring_nf

private lemma weierstrass_rect_integral_eq_residues {α β Q : ℝ}
    {zSeq : ℤ → ℂ} (hZ : IsUniformlyCloseToStripLattice β Q zSeq)
    (hinj : Function.Injective zSeq) {F : ℂ → ℂ}
    (hF_diff : Differentiable ℂ F) (hF_qp : IsCylinderQuasiPeriodic α 0 F)
    {z : ℂ} (hz_not_node : ∀ k m : ℤ, z ≠ zSeq k + (m : ℂ))
    (hGz_ne : cylinderWeierstrassProd β zSeq z ≠ 0)
    (hGd_ne : ∀ k : ℤ, deriv (cylinderWeierstrassProd β zSeq) (zSeq k) ≠ 0)
    {x₀ : ℝ}
    (hx₀_z : ∀ m : ℤ, z.re ≠ x₀ + (m : ℝ) ∧ z.re ≠ x₀ + 1 + (m : ℝ))
    (hx₀_node : ∀ k m : ℤ, (zSeq k).re ≠ x₀ + (m : ℝ) ∧ (zSeq k).re ≠ x₀ + 1 + (m : ℝ))
    {Y_neg Y_pos : ℝ} (hYn_lt : Y_neg < z.im) (hYp_gt : z.im < Y_pos)
    (hYn_far : ∀ k : ℤ, Y_neg ≠ (zSeq k).im) (hYp_far : ∀ k : ℤ, Y_pos ≠ (zSeq k).im)
    (box : Finset ℤ)
    (hbox_iff : ∀ k : ℤ, k ∈ box ↔ Y_neg < (zSeq k).im ∧ (zSeq k).im < Y_pos) :
    let Φ : ℂ → ℂ := fun w ↦
      (F w * Complex.exp (((β - α : ℝ) : ℂ) / 2 * w ^ 2)) /
        (cylinderWeierstrassProd β zSeq w *
          (Complex.exp (2 * Real.pi * Complex.I * (w - z)) - 1))
    (∫ x : ℝ in x₀..(x₀ + 1), Φ (x + Y_neg * I)) -
      (∫ x : ℝ in x₀..(x₀ + 1), Φ (x + Y_pos * I)) =
      F z / (cylinderWeierstrassProd β zSeq z *
        Complex.exp (-(((β - α : ℝ) : ℂ) / 2) * z ^ 2)) -
        (∑ k ∈ box, cylinderWeierstrassLagrangeTerm α β zSeq F k z) /
          (cylinderWeierstrassProd β zSeq z *
            Complex.exp (-(((β - α : ℝ) : ℂ) / 2) * z ^ 2)) := by
  intro Φ
  have hZ' := isUniformlyCloseToStripLattice_def _ _ _ ▸ hZ
  have hG_diff := differentiable_cylinderWeierstrassProd hZ
  have hG_qp := isCylinderQuasiPeriodic_cylinderWeierstrassProd hZ
  have hz_lift : z ∉ cylinderLift (Set.range zSeq) := fun hz' ↦ by
    obtain ⟨_, ⟨k, rfl⟩, m, heq⟩ := mem_cylinderLift_iff.mp hz'
    exact hz_not_node k m heq
  let Num : ℂ → ℂ := fun w ↦ F w * Complex.exp (((β - α : ℝ) : ℂ) / 2 * w ^ 2)
  let Den : ℂ → ℂ := fun w ↦ cylinderWeierstrassProd β zSeq w *
    (Complex.exp (2 * Real.pi * Complex.I * (w - z)) - 1)
  have hNum_diff : Differentiable ℂ Num := by
    dsimp [Num]; fun_prop
  have hDen_diff : Differentiable ℂ Den := by
    dsimp [Den]; fun_prop
  have hcd : Y_neg < Y_pos := hYn_lt.trans hYp_gt
  let shiftZ : ℤ → ℂ := fun k ↦ zSeq k + ((-⌊(zSeq k).re - x₀⌋ : ℤ) : ℂ)
  let z_shift : ℂ := z + ((-⌊z.re - x₀⌋ : ℤ) : ℂ)
  have hz_shift_re : x₀ < z_shift.re ∧ z_shift.re < x₀ + 1 := by
    have hlo : x₀ ≤ z_shift.re := by
      dsimp [z_shift]; simp only [Int.cast_neg]
      linarith [Int.floor_le (z.re - x₀)]
    have hhi : z_shift.re ≤ x₀ + 1 := by
      dsimp [z_shift]; simp only [Int.cast_neg]
      linarith [Int.lt_floor_add_one (z.re - x₀)]
    have hne1 : z_shift.re ≠ x₀ := fun h ↦ (hx₀_z ⌊z.re - x₀⌋).1 (by
      dsimp [z_shift] at h; simp at h; linarith)
    have hne2 : z_shift.re ≠ x₀ + 1 := fun h ↦ (hx₀_z ⌊z.re - x₀⌋).2 (by
      dsimp [z_shift] at h; simp at h; linarith)
    exact ⟨lt_of_le_of_ne hlo hne1.symm, lt_of_le_of_ne hhi hne2⟩
  have hshiftZ_re : ∀ k : ℤ, x₀ < (shiftZ k).re ∧ (shiftZ k).re < x₀ + 1 := by
    intro k
    have hlo : x₀ ≤ (shiftZ k).re := by
      dsimp [shiftZ]; simp only [Int.cast_neg]
      linarith [Int.floor_le ((zSeq k).re - x₀)]
    have hhi : (shiftZ k).re ≤ x₀ + 1 := by
      dsimp [shiftZ]; simp only [Int.cast_neg]
      linarith [Int.lt_floor_add_one ((zSeq k).re - x₀)]
    have hne1 : (shiftZ k).re ≠ x₀ := fun h ↦ (hx₀_node k ⌊(zSeq k).re - x₀⌋).1 (by
      dsimp [shiftZ] at h; simp at h; linarith)
    have hne2 : (shiftZ k).re ≠ x₀ + 1 := fun h ↦ (hx₀_node k ⌊(zSeq k).re - x₀⌋).2 (by
      dsimp [shiftZ] at h; simp at h; linarith)
    exact ⟨lt_of_le_of_ne hlo hne1.symm, lt_of_le_of_ne hhi hne2⟩
  let S : Finset ℂ := insert z_shift (box.image shiftZ)
  have hshiftZ_inj : Set.InjOn shiftZ box := fun k₁ _ k₂ _ heq ↦ by
    have h1 := (hZ'.2.2 k₁).1; have h2 := (hZ'.2.2 k₂).1
    have hre : ((-⌊(zSeq k₂).re - x₀⌋ - -⌊(zSeq k₁).re - x₀⌋ : ℤ) : ℝ) =
        (zSeq k₁).re - (zSeq k₂).re := by
      have hre' := congrArg Complex.re heq; dsimp [shiftZ] at hre'
      simp at hre'; push_cast; linarith
    have hm0 : -⌊(zSeq k₂).re - x₀⌋ - -⌊(zSeq k₁).re - x₀⌋ = 0 := by
      have hgt : (-1 : ℝ) < ((-⌊(zSeq k₂).re - x₀⌋ - -⌊(zSeq k₁).re - x₀⌋ : ℤ) : ℝ) := by
        linarith [h1.1, h2.2, hre]
      have hlt : ((-⌊(zSeq k₂).re - x₀⌋ - -⌊(zSeq k₁).re - x₀⌋ : ℤ) : ℝ) < (1 : ℝ) := by
        linarith [h1.2, h2.1, hre]
      have : (-1 : ℤ) < -⌊(zSeq k₂).re - x₀⌋ - -⌊(zSeq k₁).re - x₀⌋ ∧
          -⌊(zSeq k₂).re - x₀⌋ - -⌊(zSeq k₁).re - x₀⌋ < (1 : ℤ) :=
        ⟨by exact_mod_cast hgt, by exact_mod_cast hlt⟩; omega
    have hfl : -⌊(zSeq k₁).re - x₀⌋ = -⌊(zSeq k₂).re - x₀⌋ := by omega
    dsimp [shiftZ] at heq; rw [hfl] at heq; exact hinj (add_right_cancel heq)
  have hz_not_img : z_shift ∉ box.image shiftZ := by
    rw [Finset.mem_image]; rintro ⟨k, _, heq⟩
    dsimp [z_shift, shiftZ] at heq
    refine hz_not_node k (-⌊(zSeq k).re - x₀⌋ - -⌊z.re - x₀⌋) ?_
    symm
    calc zSeq k + ((-⌊(zSeq k).re - x₀⌋ - -⌊z.re - x₀⌋ : ℤ) : ℂ)
        = (zSeq k + ((-⌊(zSeq k).re - x₀⌋ : ℤ) : ℂ)) - ((-⌊z.re - x₀⌋ : ℤ) : ℂ) := by
          push_cast; ring
      _ = (z + ((-⌊z.re - x₀⌋ : ℤ) : ℂ)) - ((-⌊z.re - x₀⌋ : ℤ) : ℂ) := by rw [heq]
      _ = z := by ring
  let R : ℂ → ℂ := fun p ↦ Num p / deriv Den p
  have hS_in : ∀ p ∈ S, x₀ < p.re ∧ p.re < x₀ + 1 ∧ Y_neg < p.im ∧ p.im < Y_pos := by
    intro p hp; rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact ⟨hz_shift_re.1, hz_shift_re.2,
        by simpa [z_shift] using hYn_lt, by simpa [z_shift] using hYp_gt⟩
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hp'
      obtain ⟨hlo, hhi⟩ := (hbox_iff k).mp hk
      exact ⟨(hshiftZ_re k).1, (hshiftZ_re k).2,
        by simpa [shiftZ] using hlo, by simpa [shiftZ] using hhi⟩
  have hΦ_diff : ∀ w ∈ (Icc x₀ (x₀ + 1)) ×ℂ (Icc Y_neg Y_pos), w ∉ S →
      DifferentiableAt ℂ Φ w := by
    intro w hw hwS
    refine (hNum_diff w).div (hDen_diff w) fun hDen0 ↦ hwS ?_
    rcases mul_eq_zero.mp hDen0 with hGw0 | hexp0
    · obtain ⟨_, ⟨k, rfl⟩, m, rfl⟩ := mem_cylinderLift_iff.mp
        ((cylinderWeierstrassProd_eq_zero_iff hZ w).mp hGw0)
      have hre_w : x₀ ≤ (zSeq k).re + (m : ℝ) ∧ (zSeq k).re + (m : ℝ) ≤ x₀ + 1 := by
        simpa using hw.1
      have hne_hi : (zSeq k).re + (m : ℝ) ≠ x₀ + 1 := fun h ↦
        (hx₀_node k (-m)).2 (by push_cast; linarith)
      have hfl : ⌊(zSeq k).re - x₀⌋ = -m := Int.floor_eq_iff.mpr
        ⟨by push_cast; linarith [hre_w.1],
         by
           push_cast
           exact lt_of_le_of_ne (by linarith [hre_w.2]) (fun h ↦ hne_hi (by linarith))⟩
      have hm_eq : m = -⌊(zSeq k).re - x₀⌋ := by omega
      have him_w : Y_neg ≤ (zSeq k).im ∧ (zSeq k).im ≤ Y_pos := by simpa using hw.2
      have hk_box : k ∈ box := (hbox_iff k).mpr
        ⟨lt_of_le_of_ne him_w.1 (hYn_far k), lt_of_le_of_ne him_w.2 (hYp_far k).symm⟩
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨k, hk_box, by dsimp [shiftZ]; rw [hm_eq]⟩)
    · rw [sub_eq_zero, Complex.exp_eq_one_iff] at hexp0
      obtain ⟨n, hn⟩ := hexp0
      have hw_eq : w = z + (n : ℂ) := by
        have h1 : w - z = (n : ℂ) := mul_left_cancel₀
          (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
            Complex.I_ne_zero)
          (by linear_combination hn)
        linear_combination h1
      have hre_w : x₀ ≤ z.re + (n : ℝ) ∧ z.re + (n : ℝ) ≤ x₀ + 1 := by
        have h1 := hw.1; rw [hw_eq] at h1; simpa using h1
      have hne_hi : z.re + (n : ℝ) ≠ x₀ + 1 := fun h ↦
        (hx₀_z (-n)).2 (by push_cast; linarith)
      have hfl : ⌊z.re - x₀⌋ = -n := Int.floor_eq_iff.mpr
        ⟨by push_cast; linarith [hre_w.1],
         by
           push_cast
           exact lt_of_le_of_ne (by linarith [hre_w.2]) (fun h ↦ hne_hi (by linarith))⟩
      have hn_eq : n = -⌊z.re - x₀⌋ := by omega
      exact Finset.mem_insert.mpr (Or.inl (by dsimp [z_shift]; rw [hw_eq, hn_eq]))
  have hΦ_pole : ∀ p ∈ S, ∃ v : ℂ, DifferentiableAt ℂ
      (Function.update (fun w : ℂ ↦ Φ w - R p * (w - p)⁻¹) p v) p := by
    intro p hp
    refine differentiableAt_div_sub_residue_of_deriv_ne_zero hNum_diff hDen_diff ?_ ?_
    · rcases Finset.mem_insert.mp hp with rfl | hp'
      · dsimp [Den, z_shift]
        have hexp1 : Complex.exp (2 * Real.pi * Complex.I *
            (z + ((-⌊z.re - x₀⌋ : ℤ) : ℂ) - z)) = 1 := by
          rw [add_sub_cancel_left, mul_comm (2 * (Real.pi : ℂ) * Complex.I),
            Complex.exp_int_mul_two_pi_mul_I]
        rw [hexp1, sub_self, mul_zero]
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hp'
        dsimp [Den, shiftZ]
        rw [(cylinderWeierstrassProd_eq_zero_iff hZ _).mpr
          (mem_cylinderLift_iff.mpr ⟨zSeq k, Set.mem_range_self k, -⌊(zSeq k).re - x₀⌋, rfl⟩),
          zero_mul]
    · rcases Finset.mem_insert.mp hp with rfl | hp'
      · have hderiv_Den : deriv Den z_shift =
            cylinderWeierstrassProd β zSeq z_shift * (2 * Real.pi * Complex.I) := by
          have hd1 := (hG_diff z_shift).hasDerivAt
          have hd2 : HasDerivAt (fun w : ℂ ↦ Complex.exp (2 * Real.pi * Complex.I * (w - z)) - 1)
              (2 * Real.pi * Complex.I) z_shift := by
            have hsub : HasDerivAt (fun w : ℂ ↦ 2 * Real.pi * Complex.I * (w - z))
                (2 * Real.pi * Complex.I) z_shift := by
              simpa using ((hasDerivAt_id z_shift).sub_const z).const_mul
                (2 * (Real.pi : ℂ) * Complex.I)
            have hexp := (Complex.hasDerivAt_exp _).comp z_shift hsub
            have hexp1 : Complex.exp (2 * Real.pi * Complex.I * (z_shift - z)) = 1 := by
              dsimp [z_shift]; rw [add_sub_cancel_left,
                mul_comm (2 * (Real.pi : ℂ) * Complex.I), Complex.exp_int_mul_two_pi_mul_I]
            rw [hexp1, one_mul] at hexp; exact hexp.sub_const 1
          have hprod := hd1.mul hd2
          have hexp0 : Complex.exp (2 * Real.pi * Complex.I * (z_shift - z)) - 1 = 0 := by
            dsimp [z_shift]; rw [add_sub_cancel_left,
              mul_comm (2 * (Real.pi : ℂ) * Complex.I), Complex.exp_int_mul_two_pi_mul_I, sub_self]
          rw [hexp0, mul_zero, zero_add] at hprod
          dsimp [Den]; exact hprod.deriv
        rw [hderiv_Den]
        have hGz_shift_ne : cylinderWeierstrassProd β zSeq z_shift ≠ 0 := fun h0 ↦
          hz_lift (mem_cylinderLift_iff.mp ((cylinderWeierstrassProd_eq_zero_iff hZ z_shift).mp h0)
            |> fun ⟨w, hw, m, heq⟩ ↦ mem_cylinderLift_iff.mpr ⟨w, hw, m + ⌊z.re - x₀⌋, by
              dsimp [z_shift] at heq; simp only [Int.cast_add, Int.cast_neg] at heq ⊢
              linear_combination heq⟩)
        exact mul_ne_zero hGz_shift_ne
          (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
            Complex.I_ne_zero)
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hp'
        have hderiv_Den : deriv Den (shiftZ k) =
            deriv (cylinderWeierstrassProd β zSeq) (shiftZ k) *
              (Complex.exp (2 * Real.pi * Complex.I * (zSeq k - z)) - 1) := by
          have hd1 := (hG_diff (shiftZ k)).hasDerivAt
          have hd2 := ((Complex.hasDerivAt_exp _).comp (shiftZ k)
            (((hasDerivAt_id (shiftZ k)).sub_const z).const_mul
              (2 * (Real.pi : ℂ) * Complex.I))).sub_const 1
          have hprod := hd1.mul hd2
          rw [(cylinderWeierstrassProd_eq_zero_iff hZ (shiftZ k)).mpr
            (mem_cylinderLift_iff.mpr ⟨zSeq k, Set.mem_range_self k, -⌊(zSeq k).re - x₀⌋, rfl⟩),
            zero_mul, add_zero] at hprod
          have hexp_eq : Complex.exp (2 * Real.pi * Complex.I * (shiftZ k - z)) =
              Complex.exp (2 * Real.pi * Complex.I * (zSeq k - z)) := by
            dsimp [shiftZ]
            rw [show 2 * (Real.pi : ℂ) * Complex.I * (zSeq k + ((-⌊(zSeq k).re - x₀⌋ : ℤ) : ℂ)
              - z) =
                2 * Real.pi * Complex.I * (zSeq k - z) +
                  ((-⌊(zSeq k).re - x₀⌋ : ℤ) : ℤ) * (2 * Real.pi * Complex.I) by
                    push_cast; ring,
              Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
          dsimp [Den]
          have h1 := hprod.deriv
          dsimp only [Function.comp_def, id_eq] at h1
          rwa [hexp_eq] at h1
        rw [hderiv_Den]
        have hGd_shift : deriv (cylinderWeierstrassProd β zSeq) (shiftZ k) ≠ 0 := by
          let m_k : ℤ := -⌊(zSeq k).re - x₀⌋
          have hshift_eq : (fun w : ℂ ↦ cylinderWeierstrassProd β zSeq (w + (m_k : ℂ))) =
              fun w : ℂ ↦ Complex.exp ((β / 2 : ℂ) * (m_k : ℂ) ^ 2 + (β : ℂ) * w * (m_k : ℂ)) *
                cylinderWeierstrassProd β zSeq w := funext fun w ↦ by simpa using hG_qp w m_k
          have hd_lhs : HasDerivAt (fun w : ℂ ↦ cylinderWeierstrassProd β zSeq (w + (m_k : ℂ)))
              (deriv (cylinderWeierstrassProd β zSeq) (shiftZ k)) (zSeq k) := by
            have h1 := (hG_diff (zSeq k + (m_k : ℂ))).hasDerivAt.comp (zSeq k)
              ((hasDerivAt_id (zSeq k)).add_const (m_k : ℂ))
            simpa [shiftZ, m_k, Function.comp_def] using h1
          have hd_rhs : HasDerivAt
              (fun w : ℂ ↦ Complex.exp ((β / 2 : ℂ) * (m_k : ℂ) ^ 2 + (β : ℂ) * w * (m_k : ℂ)) *
                cylinderWeierstrassProd β zSeq w)
              (Complex.exp ((β / 2 : ℂ) * (m_k : ℂ) ^ 2 + (β : ℂ) * zSeq k * (m_k : ℂ)) *
                deriv (cylinderWeierstrassProd β zSeq) (zSeq k)) (zSeq k) := by
            have h1 := ((Complex.hasDerivAt_exp _).comp (zSeq k)
              ((((hasDerivAt_id (zSeq k)).const_mul (β : ℂ)).mul_const (m_k : ℂ)).const_add
                ((β / 2 : ℂ) * (m_k : ℂ) ^ 2))).mul (hG_diff (zSeq k)).hasDerivAt
            rw [(cylinderWeierstrassProd_eq_zero_iff hZ (zSeq k)).mpr
              (mem_cylinderLift_iff.mpr ⟨zSeq k, Set.mem_range_self k, 0, by simp⟩)] at h1
            simp only [mul_zero, zero_add] at h1
            exact h1
          rw [hshift_eq] at hd_lhs
          rw [hd_lhs.unique hd_rhs]
          exact mul_ne_zero (Complex.exp_ne_zero _) (hGd_ne k)
        have hexp_ne : Complex.exp (2 * Real.pi * Complex.I * (zSeq k - z)) - 1 ≠ 0 := by
          rw [sub_ne_zero, ne_eq, Complex.exp_eq_one_iff]; rintro ⟨n, hn⟩
          have h1 : zSeq k - z = (n : ℂ) := mul_left_cancel₀
            (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
              Complex.I_ne_zero)
            (by linear_combination hn)
          exact hz_not_node k (-n) (by push_cast; linear_combination -h1)
        exact mul_ne_zero hGd_shift hexp_ne
  have hrect := integral_boundary_rect_eq_two_pi_I_mul_sum_residues
    (by linarith : x₀ < x₀ + 1) hcd S hS_in R Φ hΦ_diff hΦ_pole
  have hvert_cancel :
      I * (∫ y : ℝ in Y_neg..Y_pos, Φ ((x₀ + 1 : ℝ) + y * I)) -
        I * (∫ y : ℝ in Y_neg..Y_pos, Φ (x₀ + y * I)) = 0 := by
    have heq : (fun y : ℝ ↦ Φ (((x₀ + 1 : ℝ) : ℂ) + (y : ℂ) * I)) =
        fun y : ℝ ↦ Φ ((x₀ : ℂ) + (y : ℂ) * I) := funext fun y ↦ by
      rw [show (((x₀ + 1 : ℝ) : ℂ) + (y : ℂ) * I) = ((x₀ : ℂ) + (y : ℂ) * I) + 1 by
        push_cast; ring]
      exact weierstrass_cauchy_integrand_per hZ hF_qp z ((x₀ : ℂ) + (y : ℂ) * I)
    rw [heq, sub_self]
  have hsum_R : (∑ p ∈ S, R p) * (2 * Real.pi * Complex.I) =
      F z / (cylinderWeierstrassProd β zSeq z *
        Complex.exp (-(((β - α : ℝ) : ℂ) / 2) * z ^ 2)) -
        (∑ k ∈ box, cylinderWeierstrassLagrangeTerm α β zSeq F k z) /
          (cylinderWeierstrassProd β zSeq z *
            Complex.exp (-(((β - α : ℝ) : ℂ) / 2) * z ^ 2)) := by
    dsimp [S]; rw [Finset.sum_insert hz_not_img, Finset.sum_image hshiftZ_inj]
    rw [add_mul, Finset.sum_mul,
      weierstrass_residue_at_z_shift hZ hF_qp hGz_ne x₀,
      Finset.sum_congr rfl fun k _ ↦ weierstrass_residue_at_node_shift (α := α) hZ hF_qp hGz_ne
        hz_not_node x₀ k (hGd_ne k),
      Finset.sum_neg_distrib, ← Finset.sum_div]
    ring
  linear_combination hrect - hvert_cancel + hsum_R

private lemma cylinderWeierstrass_sampling_series_hasSum_of_zero_qp {α β C_F γ_F Q : ℝ}
    (hα : 0 < α) (hαβ : α < β) (hCF : 0 ≤ C_F) (hγ_F : 0 ≤ γ_F)
    {zSeq : ℤ → ℂ} (hZ : IsUniformlyCloseToStripLattice β Q zSeq)
    (hsep : IsCylinderSeparated (Set.range zSeq)) (hinj : Function.Injective zSeq)
    {F : ℂ → ℂ} (hF_diff : Differentiable ℂ F) (hF_qp : IsCylinderQuasiPeriodic α 0 F)
    (hF_le : ∀ w : ℂ, ‖F w‖ ≤ C_F * Real.exp ((α / 2) * ‖w‖ ^ 2 + γ_F * |w.im|)) (z : ℂ) :
    HasSum (fun k : ℤ ↦ cylinderWeierstrassLagrangeTerm α β zSeq F k z) (F z) := by
  have hZ' := isUniformlyCloseToStripLattice_def _ _ _ ▸ hZ
  have hβ : 0 < β := hα.trans hαβ
  have hQ : 0 ≤ Q := hZ'.2.1
  have hIm : ∀ k : ℤ, |(zSeq k).im - (Real.pi / β) * (k : ℝ)| ≤ Q := fun k ↦ (hZ'.2.2 k).2
  obtain ⟨c₁_G, hc₁_G, γ_minus, hγ_minus, hG_lo⟩ := norm_cylinderWeierstrassProd_mul_exp_ge hZ hsep
    hinj
  obtain ⟨c₁_d, hc₁_d, γ_d, hγ_d, hGd_lo⟩ := norm_deriv_cylinderWeierstrassProd_mul_exp_ge hZ hsep
    hinj
  let C_F' : ℝ := C_F + 1
  have hCF'_pos : 0 < C_F' := by dsimp [C_F']; linarith
  have hF_le' : ∀ w : ℂ, ‖F w‖ ≤ C_F' * Real.exp ((α / 2) * ‖w‖ ^ 2 + γ_F * |w.im|) := fun w ↦
    (hF_le w).trans (mul_le_mul_of_nonneg_right (by dsimp [C_F']; linarith) (Real.exp_pos _).le)
  have hGd_ne : ∀ k : ℤ, deriv (cylinderWeierstrassProd β zSeq) (zSeq k) ≠ 0 := fun k h0 ↦ by
    have h1 := hGd_lo k; rw [h0, norm_zero, zero_mul] at h1
    linarith [mul_pos hc₁_d (Real.exp_pos (-γ_d * |(zSeq k).im|))]
  by_cases hz_lift : z ∈ cylinderLift (Set.range zSeq)
  · obtain ⟨_, ⟨k₀, rfl⟩, m₀, rfl⟩ := mem_cylinderLift_iff.mp hz_lift
    have hterm_eq : ∀ j : ℤ,
        cylinderWeierstrassLagrangeTerm α β zSeq F j (zSeq k₀ + (m₀ : ℂ)) =
          if j = k₀ then F (zSeq k₀ + (m₀ : ℂ)) else 0 := fun j ↦
      cylinderWeierstrassLagrangeTerm_eq_at_node (α := α) hZ hinj F k₀ j m₀
    have h1 : HasSum (fun j : ℤ ↦ if j = k₀ then F (zSeq k₀ + (m₀ : ℂ)) else 0)
        (F (zSeq k₀ + (m₀ : ℂ))) := by
      simpa using hasSum_single k₀
        (f := fun j : ℤ ↦ if j = k₀ then F (zSeq k₀ + (m₀ : ℂ)) else 0)
        (fun j hj ↦ by simp [hj])
    exact h1.congr_fun hterm_eq
  · have hGz_ne : cylinderWeierstrassProd β zSeq z ≠ 0 := fun h0 ↦
      hz_lift ((cylinderWeierstrassProd_eq_zero_iff hZ z).mp h0)
    have hz_not_node : ∀ (k m : ℤ), z ≠ zSeq k + (m : ℂ) := fun k m heq ↦
      hz_lift (mem_cylinderLift_iff.mpr ⟨zSeq k, Set.mem_range_self k, m, heq⟩)
    let X_bad : Set ℝ := Set.range (fun m : ℤ ↦ z.re - (m : ℝ)) ∪
      ⋃ k : ℤ, Set.range (fun m : ℤ ↦ (zSeq k).re - (m : ℝ))
    have hX_cnt : X_bad.Countable :=
      (Set.countable_range _).union (Set.countable_iUnion fun _ ↦ Set.countable_range _)
    have hx₀_ex : (Ioo (0 : ℝ) 1 \ X_bad).Nonempty := by
      have hX_vol : volume X_bad = 0 := hX_cnt.measure_zero volume
      have hIoo_pos : (0 : ℝ≥0∞) < volume (Ioo (0 : ℝ) 1) := by simp
      by_contra hempty; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      exact hIoo_pos.ne' (le_antisymm ((measure_mono hempty).trans hX_vol.le) zero_le)
    obtain ⟨x₀, ⟨hx₀_pos, _⟩, hx₀_not⟩ := hx₀_ex
    have hx₀_z : ∀ m : ℤ, z.re ≠ x₀ + (m : ℝ) ∧ z.re ≠ x₀ + 1 + (m : ℝ) := fun m ↦
      ⟨fun h ↦ hx₀_not (Or.inl ⟨m, by linarith⟩),
       fun h ↦ hx₀_not (Or.inl ⟨m + 1, by push_cast; linarith⟩)⟩
    have hx₀_node : ∀ k m : ℤ,
        (zSeq k).re ≠ x₀ + (m : ℝ) ∧ (zSeq k).re ≠ x₀ + 1 + (m : ℝ) := fun k m ↦
      ⟨fun h ↦ hx₀_not (Or.inr (Set.mem_iUnion.mpr ⟨k, ⟨m, by linarith⟩⟩)),
       fun h ↦ hx₀_not (Or.inr (Set.mem_iUnion.mpr ⟨k, ⟨m + 1, by push_cast; linarith⟩⟩))⟩
    obtain ⟨η₀, hη₀_pos, _, ⟨Y_pos, hY_pos_lo, hY_pos_hi, _, hY_pos_far⟩,
        ⟨Y_neg, hY_neg_lo, hY_neg_hi, _, hY_neg_far⟩⟩ :=
      exists_contour_heights_pos_neg hβ hQ hIm z.im
    let Φ : ℂ → ℂ := fun w ↦
      (F w * Complex.exp (((β - α : ℝ) : ℂ) / 2 * w ^ 2)) /
        (cylinderWeierstrassProd β zSeq w *
          (Complex.exp (2 * Real.pi * Complex.I * (w - z)) - 1))
    let N₀ : ℕ := Nat.ceil |z.im| + 2
    let term : ℤ → ℂ := fun k ↦ cylinderWeierstrassLagrangeTerm α β zSeq F k z
    let boxSet : ℕ → Finset ℤ := fun N ↦
      (Finset.Icc (-((Nat.ceil ((β / Real.pi) * ((N : ℝ) + 2 + Q)) + 2 : ℕ) : ℤ))
        ((Nat.ceil ((β / Real.pi) * ((N : ℝ) + 2 + Q)) + 2 : ℕ) : ℤ)).filter
        (fun k ↦ Y_neg N < (zSeq k).im ∧ (zSeq k).im < Y_pos N)
    have hbox_eq_Ioo : ∀ (N : ℕ) (k : ℤ), k ∈ boxSet N ↔
        Y_neg N < (zSeq k).im ∧ (zSeq k).im < Y_pos N := by
      intro N k; dsimp [boxSet]; rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨fun h ↦ h.2, fun ⟨hlo, hhi⟩ ↦ ⟨?_, hlo, hhi⟩⟩
      have him := abs_le.mp (hIm k)
      have hyn1 := hY_neg_lo N; have hyp2 := hY_pos_hi N
      have hceil := Nat.le_ceil ((β / Real.pi) * ((N : ℝ) + 2 + Q))
      have hpi1 : -((N : ℝ) + 2 + Q) ≤ (Real.pi / β) * (k : ℝ) := by linarith
      have hpi2 : (Real.pi / β) * (k : ℝ) ≤ (N : ℝ) + 2 + Q := by linarith
      have hk1 : -((β / Real.pi) * ((N : ℝ) + 2 + Q)) ≤ (k : ℝ) := by
        have := mul_le_mul_of_nonneg_left hpi1 (show 0 ≤ β / Real.pi by positivity)
        rwa [show (β / Real.pi) * ((Real.pi / β) * (k : ℝ)) = (k : ℝ) by
          field_simp [hβ.ne', Real.pi_pos.ne'], mul_neg] at this
      have hk2 : (k : ℝ) ≤ (β / Real.pi) * ((N : ℝ) + 2 + Q) := by
        have := mul_le_mul_of_nonneg_left hpi2 (show 0 ≤ β / Real.pi by positivity)
        rwa [show (β / Real.pi) * ((Real.pi / β) * (k : ℝ)) = (k : ℝ) by
          field_simp [hβ.ne', Real.pi_pos.ne']] at this
      constructor
      · have : -((Nat.ceil ((β / Real.pi) * ((N : ℝ) + 2 + Q)) + 2 : ℕ) : ℝ) < (k : ℝ) := by
          push_cast; linarith
        have : -((Nat.ceil ((β / Real.pi) * ((N : ℝ) + 2 + Q)) + 2 : ℕ) : ℤ) < k := by
          exact_mod_cast this
        omega
      · have : (k : ℝ) < ((Nat.ceil ((β / Real.pi) * ((N : ℝ) + 2 + Q)) + 2 : ℕ) : ℝ) := by
          push_cast; linarith
        have : k < ((Nat.ceil ((β / Real.pi) * ((N : ℝ) + 2 + Q)) + 2 : ℕ) : ℤ) := by
          exact_mod_cast this
        omega
    have hres_N : ∀ N : ℕ, N₀ ≤ N →
        (∫ x : ℝ in x₀..(x₀ + 1), Φ (x + Y_neg N * I)) -
          (∫ x : ℝ in x₀..(x₀ + 1), Φ (x + Y_pos N * I)) =
          F z / (cylinderWeierstrassProd β zSeq z *
            Complex.exp (-(((β - α : ℝ) : ℂ) / 2) * z ^ 2)) -
            (∑ k ∈ boxSet N, term k) /
              (cylinderWeierstrassProd β zSeq z *
                Complex.exp (-(((β - α : ℝ) : ℂ) / 2) * z ^ 2)) := by
      intro N hN
      have hY_neg_lt_z : Y_neg N < z.im := by
        have := Nat.le_ceil |z.im|; have hN' : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
        dsimp [N₀] at hN'; push_cast at hN'; linarith [hY_neg_hi N, neg_le_abs z.im]
      have hz_lt_Y_pos : z.im < Y_pos N := by
        have := Nat.le_ceil |z.im|; have hN' : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
        dsimp [N₀] at hN'; push_cast at hN'; linarith [hY_pos_lo N, le_abs_self z.im]
      have hYn_far' : ∀ k : ℤ, Y_neg N ≠ (zSeq k).im := fun k h ↦ by
        have h1 := hY_neg_far N k; rw [h, sub_self, abs_zero] at h1; linarith
      have hYp_far' : ∀ k : ℤ, Y_pos N ≠ (zSeq k).im := fun k h ↦ by
        have h1 := hY_pos_far N k; rw [h, sub_self, abs_zero] at h1; linarith
      exact weierstrass_rect_integral_eq_residues hZ hinj hF_diff hF_qp hz_not_node hGz_ne
        hGd_ne hx₀_z hx₀_node hY_neg_lt_z hz_lt_Y_pos hYn_far' hYp_far' (boxSet N)
        (hbox_eq_Ioo N)
    let C_term : ℝ := 2 * Real.pi * C_F' *
      ‖cylinderWeierstrassProd β zSeq z * Complex.exp (-(((β - α : ℝ) : ℂ) / 2) * z ^ 2)‖ /
      (c₁_d * (1 - Real.exp (-2 * Real.pi)))
    have hC_term_nn : 0 ≤ C_term := by
      dsimp [C_term]
      exact div_nonneg (mul_nonneg (by positivity) (norm_nonneg _))
        (mul_nonneg hc₁_d.le (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith
          [Real.pi_pos]))))
    have hterm_bd : ∀ k : ℤ, |(zSeq k).im| ≥ |z.im| + 1 →
        ‖term k‖ ≤ C_term *
          Real.exp (-(β - α) * (zSeq k).im ^ 2 + (γ_d + γ_F) * |(zSeq k).im|) :=
      fun k hk ↦ lagrangeTerm_far_norm_le hαβ hCF'_pos.le hc₁_d hGd_lo hF_le' (by linarith)
    have hterm_sum : Summable term := by
      obtain ⟨B_q, _, hB_q⟩ := exists_uniform_tsum_exp_neg_quad_shift
        (show 0 < (β - α) / 2 by linarith) (add_nonneg hγ_d.le hγ_F) (div_pos Real.pi_pos hβ)
      have hquad_k : Summable (fun k : ℤ ↦
          C_term * Real.exp (-(β - α) * (zSeq k).im ^ 2 + (γ_d + γ_F) * |(zSeq k).im|)) := by
        let C_shift : ℝ := Real.exp ((β - α) * Q ^ 2 + (γ_d + γ_F) * Q)
        refine ((hB_q 0).1.mul_left (C_term * C_shift)).of_nonneg_of_le
          (fun _ ↦ mul_nonneg hC_term_nn (Real.exp_pos _).le) fun k ↦ ?_
        calc C_term * Real.exp (-(β - α) * (zSeq k).im ^ 2 + (γ_d + γ_F) * |(zSeq k).im|)
            ≤ C_term * (C_shift *
                Real.exp (-((β - α) / 2) * (0 - (Real.pi / β) * (k : ℝ)) ^ 2 +
                  (γ_d + γ_F) * |0 - (Real.pi / β) * (k : ℝ)|)) :=
              mul_le_mul_of_nonneg_left
                (exp_neg_quad_im_le_shift (by linarith) (add_nonneg hγ_d.le hγ_F)
                  (div_pos Real.pi_pos hβ) hQ (hIm k)) hC_term_nn
          _ = (C_term * C_shift) * _ := by ring
      let s_far : Finset ℤ := Finset.Icc
        (-((Nat.ceil ((β / Real.pi) * (|z.im| + 1 + Q)) + 1 : ℕ) : ℤ))
        ((Nat.ceil ((β / Real.pi) * (|z.im| + 1 + Q)) + 1 : ℕ) : ℤ)
      refine Summable.of_norm_bounded_eventually hquad_k
        (Filter.eventually_cofinite.mpr (s_far.finite_toSet.subset fun k hk ↦ ?_))
      change ¬ ‖term k‖ ≤
          C_term * Real.exp (-(β - α) * (zSeq k).im ^ 2 + (γ_d + γ_F) * |(zSeq k).im|) at hk
      by_contra hk_not
      refine hk (hterm_bd k ?_)
      by_contra hlt; push Not at hlt
      refine hk_not (Finset.mem_Icc.mpr ?_)
      have him_k := abs_le.mp (hIm k)
      have hceil := Nat.le_ceil ((β / Real.pi) * (|z.im| + 1 + Q))
      have habs_k : |(zSeq k).im| ≤ |z.im| + 1 := hlt.le
      have hpi1 : -(|z.im| + 1 + Q) ≤ (Real.pi / β) * (k : ℝ) := by linarith [neg_abs_le (zSeq
        k).im]
      have hpi2 : (Real.pi / β) * (k : ℝ) ≤ |z.im| + 1 + Q := by linarith [le_abs_self (zSeq
        k).im]
      have hk1 : -((β / Real.pi) * (|z.im| + 1 + Q)) ≤ (k : ℝ) := by
        have := mul_le_mul_of_nonneg_left hpi1 (show 0 ≤ β / Real.pi by positivity)
        rwa [show (β / Real.pi) * ((Real.pi / β) * (k : ℝ)) = (k : ℝ) by
          field_simp [hβ.ne', Real.pi_pos.ne'], mul_neg] at this
      have hk2 : (k : ℝ) ≤ (β / Real.pi) * (|z.im| + 1 + Q) := by
        have := mul_le_mul_of_nonneg_left hpi2 (show 0 ≤ β / Real.pi by positivity)
        rwa [show (β / Real.pi) * ((Real.pi / β) * (k : ℝ)) = (k : ℝ) by
          field_simp [hβ.ne', Real.pi_pos.ne']] at this
      constructor
      · have : -((Nat.ceil ((β / Real.pi) * (|z.im| + 1 + Q)) + 1 : ℕ) : ℝ) < (k : ℝ) := by
          push_cast; linarith
        have : -((Nat.ceil ((β / Real.pi) * (|z.im| + 1 + Q)) + 1 : ℕ) : ℤ) < k := by
          exact_mod_cast this
        omega
      · have : (k : ℝ) < ((Nat.ceil ((β / Real.pi) * (|z.im| + 1 + Q)) + 1 : ℕ) : ℝ) := by
          push_cast; linarith
        have : k < ((Nat.ceil ((β / Real.pi) * (|z.im| + 1 + Q)) + 1 : ℕ) : ℤ) := by
          exact_mod_cast this
        omega
    have hbox_lim : Tendsto (fun N : ℕ ↦ ∑ k ∈ boxSet N, term k) atTop (𝓝 (∑' k : ℤ, term k)) :=
      by
      have hcompl_lim : Tendsto (fun s : Finset ℤ ↦ ∑' x : {k : ℤ // k ∉ s}, ‖term x.1‖) atTop (𝓝
        0) := by
        have h1 : (fun s : Finset ℤ ↦ ∑' x : {k : ℤ // k ∉ s}, ‖term x.1‖) =
            fun s ↦ (∑' k : ℤ, ‖term k‖) - ∑ k ∈ s, ‖term k‖ :=
          funext fun s ↦ eq_sub_of_add_eq' (hterm_sum.norm.sum_add_tsum_subtype_compl s)
        rw [h1]; simpa using (tendsto_const_nhds (x := ∑' k : ℤ, ‖term k‖)).sub
          hterm_sum.norm.hasSum
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨s, hs⟩ := Metric.tendsto_atTop.mp hcompl_lim ε hε
      refine ⟨s.sup (fun k ↦ Nat.ceil |(zSeq k).im|) + 1, fun N hN ↦ ?_⟩
      have hs_sub : s ⊆ boxSet N := fun k hk ↦ (hbox_eq_Ioo N k).mpr (by
        have hceil := Nat.le_ceil |(zSeq k).im|
        have hsup : Nat.ceil |(zSeq k).im| + 1 ≤ N :=
          (Nat.add_le_add_right (Finset.le_sup hk) 1).trans hN
        have hN' : ((Nat.ceil |(zSeq k).im| + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hsup
        push_cast at hN'
        exact ⟨by linarith [hY_neg_hi N, neg_abs_le (zSeq k).im],
          by linarith [hY_pos_lo N, le_abs_self (zSeq k).im]⟩)
      have hsplit := hterm_sum.sum_add_tsum_subtype_compl (boxSet N)
      rw [dist_eq_norm, ← hsplit, sub_add_cancel_left, norm_neg]
      have h1 : ‖∑' x : {k : ℤ // k ∉ boxSet N}, term x.1‖ ≤
          ∑' x : {k : ℤ // k ∉ boxSet N}, ‖term x.1‖ :=
        norm_tsum_le_tsum_norm (hterm_sum.norm.subtype _)
      have h2 : ∑' x : {k : ℤ // k ∉ boxSet N}, ‖term x.1‖ ≤
          ∑' x : {k : ℤ // k ∉ s}, ‖term x.1‖ := by
        let hsub_compl : {k : ℤ // k ∉ boxSet N} → {k : ℤ // k ∉ s} :=
          fun x ↦ ⟨x.1, fun hxs ↦ x.2 (hs_sub hxs)⟩
        have hinj_c : Function.Injective hsub_compl := by
          rintro ⟨a, ha⟩ ⟨b, hb⟩ hxy
          cases hxy; rfl
        exact Summable.tsum_le_tsum_of_inj hsub_compl hinj_c
          (fun _ _ ↦ norm_nonneg _) (fun _ ↦ le_rfl)
          (hterm_sum.norm.subtype _) (hterm_sum.norm.subtype _)
      have h3 := hs s le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (tsum_nonneg fun _ ↦ norm_nonneg _)] at h3
      exact (h1.trans h2).trans_lt h3
    have hhoriz_lim : Tendsto (fun N : ℕ ↦
        (∫ x : ℝ in x₀..(x₀ + 1), Φ (x + Y_neg N * I)) -
          (∫ x : ℝ in x₀..(x₀ + 1), Φ (x + Y_pos N * I))) atTop (𝓝 0) := by
      refine weierstrass_horiz_integral_tendsto (show 0 < β - α by linarith)
        (add_nonneg hγ_minus.le hγ_F) hY_pos_lo hY_pos_hi hY_neg_lo hY_neg_hi
        (div_nonneg (by positivity)
          (mul_nonneg (mul_nonneg hc₁_G.le hη₀_pos.le)
            (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])))))
        fun x y hx hy N hN_eq ↦ weierstrass_cauchy_horiz_bound hαβ hCF'_pos hc₁_G hη₀_pos
          (le_of_lt hx₀_pos) hF_le' hG_lo x y hx hy fun k ↦ ?_
      rcases hN_eq with rfl | rfl
      · exact hY_pos_far N k
      · exact hY_neg_far N k
    let D_z : ℂ := cylinderWeierstrassProd β zSeq z *
      Complex.exp (-(((β - α : ℝ) : ℂ) / 2) * z ^ 2)
    have hDz_ne : D_z ≠ 0 := mul_ne_zero hGz_ne (Complex.exp_ne_zero _)
    have hrhs_lim : Tendsto (fun N : ℕ ↦ F z / D_z - (∑ k ∈ boxSet N, term k) / D_z)
        atTop (𝓝 (F z / D_z - (∑' k : ℤ, term k) / D_z)) :=
      tendsto_const_nhds.sub (hbox_lim.div_const D_z)
    have heq_zero : F z / D_z - (∑' k : ℤ, term k) / D_z = 0 :=
      tendsto_nhds_unique (hrhs_lim.congr' (by
        filter_upwards [eventually_ge_atTop N₀] with N hN; exact (hres_N N hN).symm)) hhoriz_lim
    have htsum_eq : ∑' k : ℤ, term k = F z := by
      have h1 : (F z - ∑' k : ℤ, term k) / D_z = 0 := by rwa [sub_div]
      exact sub_eq_zero.mp ((div_eq_zero_iff.mp h1).resolve_right hDz_ne) |>.symm
    exact htsum_eq ▸ hterm_sum.hasSum

private lemma memCylinderFockInf_untwist_props {α ν : ℝ} {F : ℂ → ℂ}
    (hF : MemCylinderFockInf α ν F) :
    let F₀ : ℂ → ℂ := fun w ↦ Complex.exp (-(2 * Real.pi * Complex.I * (ν : ℂ) * w)) * F w
    Differentiable ℂ F₀ ∧ IsCylinderQuasiPeriodic α 0 F₀ ∧
      ∀ w : ℂ, ‖F₀ w‖ ≤
        cylinderFockInfNorm α F * Real.exp ((α / 2) * ‖w‖ ^ 2 + (2 * Real.pi * |ν|) * |w.im|) := by
  intro F₀
  have hdiff_F := hF.1
  have hdiff : Differentiable ℂ F₀ := by dsimp [F₀]; fun_prop
  have hqp : IsCylinderQuasiPeriodic α 0 F₀ := fun w k ↦ by
    dsimp [F₀]
    rw [hF.2.1 w k, show Complex.exp (-(2 * Real.pi * Complex.I * (ν : ℂ) * (w + (k : ℂ)))) =
        Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (ν : ℂ))) *
          Complex.exp (-(2 * Real.pi * Complex.I * (ν : ℂ) * w)) by
        rw [← Complex.exp_add]; congr 1; ring]
    rw [show Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (0 : ℂ) +
          (α / 2 : ℂ) * (k : ℂ) ^ 2 + (α : ℂ) * w * (k : ℂ)) =
        Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (ν : ℂ))) *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ν : ℂ) +
            (α / 2 : ℂ) * (k : ℂ) ^ 2 + (α : ℂ) * w * (k : ℂ)) by
        rw [← Complex.exp_add]; congr 1; simp; ring]
    ring
  have hle : ∀ w : ℂ, ‖F₀ w‖ ≤
      cylinderFockInfNorm α F * Real.exp ((α / 2) * ‖w‖ ^ 2 + (2 * Real.pi * |ν|) * |w.im|) := by
    intro w
    dsimp [F₀]
    rw [norm_mul, Complex.norm_exp]
    have hre : (-(2 * Real.pi * Complex.I * (ν : ℂ) * w)).re = 2 * Real.pi * ν * w.im := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre]
    have hexp1 : Real.exp (2 * Real.pi * ν * w.im) ≤ Real.exp ((2 * Real.pi * |ν|) * |w.im|) := by
      refine Real.exp_le_exp.mpr ((le_abs_self _).trans_eq ?_)
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    calc Real.exp (2 * Real.pi * ν * w.im) * ‖F w‖
        ≤ Real.exp ((2 * Real.pi * |ν|) * |w.im|) *
            (cylinderFockInfNorm α F * Real.exp ((α / 2) * ‖w‖ ^ 2)) :=
          mul_le_mul hexp1 (hF.norm_le w) (norm_nonneg _) (Real.exp_pos _).le
      _ = cylinderFockInfNorm α F *
            Real.exp ((α / 2) * ‖w‖ ^ 2 + (2 * Real.pi * |ν|) * |w.im|) := by
          rw [Real.exp_add]; ring
  exact ⟨hdiff, hqp, hle⟩

/-- Pointwise convergence of the general-`ν` cylindrical Lagrange sampling expansion
(`L1251`–`L1262` of `arXiv:2412.21094v2`). -/
theorem cylinderWeierstrass_sampling_series_hasSum {α β ν Q : ℝ} (hα : 0 < α) (hαβ : α < β)
    {zSeq : ℤ → ℂ} (hZ : IsUniformlyCloseToStripLattice β Q zSeq)
    (hsep : IsCylinderSeparated (Set.range zSeq)) (hinj : Function.Injective zSeq)
    {F : ℂ → ℂ} (hF : MemCylinderFockInf α ν F) (z : ℂ) :
    HasSum (fun k : ℤ ↦ cylinderWeierstrassQuasiLagrangeTerm α β ν zSeq F k z) (F z) := by
  obtain ⟨hF₀_diff, hF₀_qp, hF₀_le⟩ := memCylinderFockInf_untwist_props hF
  have hhas₀ := cylinderWeierstrass_sampling_series_hasSum_of_zero_qp hα hαβ
    (cylinderFockInfNorm_nonneg α F) (by positivity) hZ hsep hinj hF₀_diff hF₀_qp hF₀_le z
  have hhas_mul := hhas₀.mul_left (Complex.exp (2 * Real.pi * Complex.I * (ν : ℂ) * z))
  have hrhs : Complex.exp (2 * Real.pi * Complex.I * (ν : ℂ) * z) *
      (Complex.exp (-(2 * Real.pi * Complex.I * (ν : ℂ) * z)) * F z) = F z := by
    rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  rw [hrhs] at hhas_mul
  exact hhas_mul.congr_fun fun k ↦
    cylinderWeierstrassQuasiLagrangeTerm_eq_exp_mul (α := α) (ν := ν) hZ F k z

/-- Specialization of `cylinderWeierstrass_sampling_series_hasSum` at `ν = 0`. -/
lemma cylinderWeierstrass_sampling_series_hasSum_nuZero {α β Q : ℝ} (hα : 0 < α) (hαβ : α < β)
    {zSeq : ℤ → ℂ} (hZ : IsUniformlyCloseToStripLattice β Q zSeq)
    (hsep : IsCylinderSeparated (Set.range zSeq)) (hinj : Function.Injective zSeq)
    {F : ℂ → ℂ} (hF : MemCylinderFockInf α 0 F) (z : ℂ) :
    HasSum (fun k : ℤ ↦ cylinderWeierstrassLagrangeTerm α β zSeq F k z) (F z) := by
  simpa using cylinderWeierstrass_sampling_series_hasSum hα hαβ hZ hsep hinj hF z

/-- **Corollary 3 (`L1251`–`L1262` of `arXiv:2412.21094v2`)**: general-`ν` Lagrange-type
cylindrical sampling expansion for `F ∈ MemCylinderFockInf α ν` (`0 < α < β`) along a separated
sequence `zSeq` uniformly close to `(i π / β) ℤ`, converging pointwise on `ℂ` and uniformly on
compact subsets of `ℂ`. -/
theorem cylinderWeierstrass_sampling_series {α β ν Q : ℝ} (hα : 0 < α) (hαβ : α < β)
    {zSeq : ℤ → ℂ} (hZ : IsUniformlyCloseToStripLattice β Q zSeq)
    (hsep : IsCylinderSeparated (Set.range zSeq)) (hinj : Function.Injective zSeq)
    {F : ℂ → ℂ} (hF : MemCylinderFockInf α ν F) :
    (∀ z : ℂ, HasSum (fun k : ℤ ↦ cylinderWeierstrassQuasiLagrangeTerm α β ν zSeq F k z) (F z)) ∧
      TendstoLocallyUniformlyOn
        (fun s : Finset ℤ ↦ fun z : ℂ ↦
          ∑ k ∈ s, cylinderWeierstrassQuasiLagrangeTerm α β ν zSeq F k z)
        F atTop univ := by
  have hhasSum : ∀ z : ℂ,
      HasSum (fun k : ℤ ↦ cylinderWeierstrassQuasiLagrangeTerm α β ν zSeq F k z) (F z) :=
    cylinderWeierstrass_sampling_series_hasSum hα hαβ hZ hsep hinj hF
  refine ⟨hhasSum, ?_⟩
  let F₀ : ℂ → ℂ := fun w ↦ Complex.exp (-(2 * Real.pi * Complex.I * (ν : ℂ) * w)) * F w
  obtain ⟨_, _, hF₀_le⟩ := memCylinderFockInf_untwist_props hF
  have hZ' := isUniformlyCloseToStripLattice_def _ _ _ ▸ hZ
  have hβ : 0 < β := hα.trans hαβ
  have hQ : 0 ≤ Q := hZ'.2.1
  have hIm : ∀ k : ℤ, |(zSeq k).im - (Real.pi / β) * (k : ℝ)| ≤ Q := fun k ↦ (hZ'.2.2 k).2
  obtain ⟨C₁_G, hC₁_G, γ_plus, hγ_plus, hG_up⟩ := norm_cylinderWeierstrassProd_mul_exp_le hZ
  obtain ⟨c₁_d, hc₁_d, γ_d, hγ_d, hGd_lo⟩ := norm_deriv_cylinderWeierstrassProd_mul_exp_ge hZ hsep
    hinj
  let C_F : ℝ := cylinderFockInfNorm α F + 1
  let γ_F : ℝ := 2 * Real.pi * |ν|
  have hCF_pos : 0 < C_F := by dsimp [C_F]; linarith [cylinderFockInfNorm_nonneg α F]
  have hγ_F : 0 ≤ γ_F := by dsimp [γ_F]; positivity
  have hF₀_le' : ∀ w : ℂ, ‖F₀ w‖ ≤ C_F * Real.exp ((α / 2) * ‖w‖ ^ 2 + γ_F * |w.im|) :=
    fun w ↦ (hF₀_le w).trans
      (mul_le_mul_of_nonneg_right (by dsimp [C_F]; linarith) (Real.exp_pos _).le)
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
  intro K _ hK
  obtain ⟨R_ball, hR_ball⟩ := hK.isBounded.subset_ball 0
  let R : ℝ := max R_ball 1
  have hK_norm : ∀ z ∈ K, ‖z‖ ≤ R := fun z hz ↦
    (mem_ball_zero_iff.mp (hR_ball hz)).le.trans (le_max_left _ _)
  have hK_im : ∀ z ∈ K, |z.im| ≤ R := fun z hz ↦ (Complex.abs_im_le_norm z).trans (hK_norm z hz)
  let M_K : ℝ := C₁_G * Real.exp ((β / 2) * R ^ 2 + γ_plus * R + ((β - α) / 2) * R ^ 2)
  have hMK_bd : ∀ z ∈ K,
      ‖cylinderWeierstrassProd β zSeq z * Complex.exp (-(((β - α : ℝ) : ℂ) / 2) * z ^ 2)‖ ≤ M_K :=
        by
    intro z hz
    rw [norm_mul, Complex.norm_exp]
    have hre_z : (-(((β - α : ℝ) : ℂ) / 2) * z ^ 2).re = -((β - α) / 2) * (z.re ^ 2 - z.im ^ 2) :=
      by
      simp [sq, Complex.mul_re, Complex.mul_im]
    rw [hre_z]
    have hG1 : ‖cylinderWeierstrassProd β zSeq z‖ ≤
        C₁_G * Real.exp ((β / 2) * ‖z‖ ^ 2 + γ_plus * |z.im|) := by
      calc ‖cylinderWeierstrassProd β zSeq z‖
          = (‖cylinderWeierstrassProd β zSeq z‖ * Real.exp (-(β / 2) * ‖z‖ ^ 2)) *
              Real.exp ((β / 2) * ‖z‖ ^ 2) := by rw [mul_assoc, ← Real.exp_add]; simp
        _ ≤ (C₁_G * Real.exp (γ_plus * |z.im|)) * Real.exp ((β / 2) * ‖z‖ ^ 2) :=
            mul_le_mul_of_nonneg_right (hG_up z) (Real.exp_pos _).le
        _ = C₁_G * Real.exp ((β / 2) * ‖z‖ ^ 2 + γ_plus * |z.im|) := by
            rw [mul_assoc, ← Real.exp_add]; ring_nf
    refine (mul_le_mul hG1 le_rfl (Real.exp_pos _).le (by positivity)).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC₁_G.le
    have hnorm_sq : ‖z‖ ^ 2 ≤ R ^ 2 :=
      (sq_le_sq₀ (norm_nonneg z) (by dsimp [R]; positivity)).mpr (hK_norm z hz)
    have him_sq : z.im ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs z.im]; exact (sq_le_sq₀ (abs_nonneg _) (by dsimp [R]; positivity)).mpr (hK_im z
        hz)
    have hba : 0 ≤ (β - α) / 2 := by linarith
    have h1 := mul_le_mul_of_nonneg_left hnorm_sq (show 0 ≤ β / 2 by positivity)
    have h2 := mul_le_mul_of_nonneg_left (hK_im z hz) hγ_plus.le
    have h3 := mul_le_mul_of_nonneg_left him_sq hba
    nlinarith [sq_nonneg z.re]
  let C_unif : ℝ := Real.exp (γ_F * R) *
    (2 * Real.pi * C_F * M_K / (c₁_d * (1 - Real.exp (-2 * Real.pi))))
  have hC_unif_nn : 0 ≤ C_unif := by
    dsimp [C_unif]
    exact mul_nonneg (Real.exp_pos _).le (div_nonneg (by positivity)
      (mul_nonneg hc₁_d.le (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])))))
  let b : ℤ → ℝ := fun k ↦ C_unif *
    Real.exp (-(β - α) * (zSeq k).im ^ 2 + (γ_d + γ_F) * |(zSeq k).im|)
  have hb_nn : ∀ k : ℤ, 0 ≤ b k := fun k ↦ mul_nonneg hC_unif_nn (Real.exp_pos _).le
  have hb_sum : Summable b := by
    obtain ⟨B_q, _, hB_q⟩ := exists_uniform_tsum_exp_neg_quad_shift
      (show 0 < (β - α) / 2 by linarith) (add_nonneg hγ_d.le hγ_F) (div_pos Real.pi_pos hβ)
    let C_shift : ℝ := Real.exp ((β - α) * Q ^ 2 + (γ_d + γ_F) * Q)
    refine ((hB_q 0).1.mul_left (C_unif * C_shift)).of_nonneg_of_le hb_nn fun k ↦ ?_
    calc b k
        ≤ C_unif * (C_shift *
            Real.exp (-((β - α) / 2) * (0 - (Real.pi / β) * (k : ℝ)) ^ 2 +
              (γ_d + γ_F) * |0 - (Real.pi / β) * (k : ℝ)|)) :=
          mul_le_mul_of_nonneg_left
            (exp_neg_quad_im_le_shift (by linarith) (add_nonneg hγ_d.le hγ_F)
              (div_pos Real.pi_pos hβ) hQ (hIm k)) hC_unif_nn
      _ = (C_unif * C_shift) * _ := by ring
  let s₀ : Finset ℤ := Finset.Icc
    (-((Nat.ceil ((β / Real.pi) * (R + 1 + Q)) + 1 : ℕ) : ℤ))
    ((Nat.ceil ((β / Real.pi) * (R + 1 + Q)) + 1 : ℕ) : ℤ)
  have hterm_K_le : ∀ z ∈ K, ∀ k ∉ s₀,
      ‖cylinderWeierstrassQuasiLagrangeTerm α β ν zSeq F k z‖ ≤ b k := by
    intro z hz k hk
    have hfar_k : R + 1 ≤ |(zSeq k).im| := by
      by_contra hlt; push Not at hlt
      refine hk (Finset.mem_Icc.mpr ?_)
      have him_k := abs_le.mp (hIm k)
      have hceil := Nat.le_ceil ((β / Real.pi) * (R + 1 + Q))
      have hpi1 : -(R + 1 + Q) ≤ (Real.pi / β) * (k : ℝ) := by linarith [neg_abs_le (zSeq k).im]
      have hpi2 : (Real.pi / β) * (k : ℝ) ≤ R + 1 + Q := by linarith [le_abs_self (zSeq k).im]
      have hk1 : -((β / Real.pi) * (R + 1 + Q)) ≤ (k : ℝ) := by
        have := mul_le_mul_of_nonneg_left hpi1 (show 0 ≤ β / Real.pi by positivity)
        rwa [show (β / Real.pi) * ((Real.pi / β) * (k : ℝ)) = (k : ℝ) by
          field_simp [hβ.ne', Real.pi_pos.ne'], mul_neg] at this
      have hk2 : (k : ℝ) ≤ (β / Real.pi) * (R + 1 + Q) := by
        have := mul_le_mul_of_nonneg_left hpi2 (show 0 ≤ β / Real.pi by positivity)
        rwa [show (β / Real.pi) * ((Real.pi / β) * (k : ℝ)) = (k : ℝ) by
          field_simp [hβ.ne', Real.pi_pos.ne']] at this
      constructor
      · have : -((Nat.ceil ((β / Real.pi) * (R + 1 + Q)) + 1 : ℕ) : ℝ) < (k : ℝ) := by
          push_cast; linarith
        have : -((Nat.ceil ((β / Real.pi) * (R + 1 + Q)) + 1 : ℕ) : ℤ) < k := by
          exact_mod_cast this
        omega
      · have : (k : ℝ) < ((Nat.ceil ((β / Real.pi) * (R + 1 + Q)) + 1 : ℕ) : ℝ) := by
          push_cast; linarith
        have : k < ((Nat.ceil ((β / Real.pi) * (R + 1 + Q)) + 1 : ℕ) : ℤ) := by
          exact_mod_cast this
        omega
    rw [cylinderWeierstrassQuasiLagrangeTerm_eq_exp_mul hZ F k z, norm_mul, Complex.norm_exp]
    have hre_z : (2 * Real.pi * Complex.I * (ν : ℂ) * z).re = -2 * Real.pi * ν * z.im := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre_z]
    have hexp_z : Real.exp (-2 * Real.pi * ν * z.im) ≤ Real.exp (γ_F * R) := by
      refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
      rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos two_pos, abs_of_pos Real.pi_pos]
      exact mul_le_mul_of_nonneg_left (hK_im z hz) hγ_F
    have hfar := lagrangeTerm_far_norm_le hαβ hCF_pos.le hc₁_d hGd_lo hF₀_le'
      (z := z) (k := k) (by linarith [hfar_k, hK_im z hz])
    have hdiv_le : 2 * Real.pi * C_F *
        ‖cylinderWeierstrassProd β zSeq z * Complex.exp (-(((β - α : ℝ) : ℂ) / 2) * z ^ 2)‖ /
          (c₁_d * (1 - Real.exp (-2 * Real.pi))) ≤
        2 * Real.pi * C_F * M_K / (c₁_d * (1 - Real.exp (-2 * Real.pi))) := by
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hMK_bd z hz) (by positivity)) ?_
      exact mul_nonneg hc₁_d.le (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith
        [Real.pi_pos])))
    have hlag_le : ‖cylinderWeierstrassLagrangeTerm α β zSeq F₀ k z‖ ≤
        (2 * Real.pi * C_F * M_K / (c₁_d * (1 - Real.exp (-2 * Real.pi)))) *
          Real.exp (-(β - α) * (zSeq k).im ^ 2 + (γ_d + γ_F) * |(zSeq k).im|) :=
      hfar.trans (mul_le_mul_of_nonneg_right hdiv_le (Real.exp_pos _).le)
    calc Real.exp (-2 * Real.pi * ν * z.im) *
          ‖cylinderWeierstrassLagrangeTerm α β zSeq F₀ k z‖
        ≤ Real.exp (γ_F * R) *
            ((2 * Real.pi * C_F * M_K / (c₁_d * (1 - Real.exp (-2 * Real.pi)))) *
              Real.exp (-(β - α) * (zSeq k).im ^ 2 + (γ_d + γ_F) * |(zSeq k).im|)) :=
          mul_le_mul hexp_z hlag_le (norm_nonneg _) (Real.exp_pos _).le
      _ = b k := by dsimp [b, C_unif]; ring
  have hcompl_lim : Tendsto (fun s : Finset ℤ ↦ ∑' x : {k : ℤ // k ∉ s}, b x.1) atTop (𝓝 0) := by
    have h1 : (fun s : Finset ℤ ↦ ∑' x : {k : ℤ // k ∉ s}, b x.1) =
        fun s ↦ (∑' k : ℤ, b k) - ∑ k ∈ s, b k :=
      funext fun s ↦ eq_sub_of_add_eq' (hb_sum.sum_add_tsum_subtype_compl s)
    rw [h1]; simpa using (tendsto_const_nhds (x := ∑' k : ℤ, b k)).sub hb_sum.hasSum
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  filter_upwards [(hcompl_lim.eventually (gt_mem_nhds hε)),
    eventually_atTop.mpr ⟨s₀, fun s hs ↦ hs⟩] with s hs_tail hs_sup z hz
  have hsum_z := (hhasSum z).summable
  have hsplit_z := hsum_z.sum_add_tsum_subtype_compl s
  rw [(hhasSum z).tsum_eq] at hsplit_z
  rw [dist_eq_norm, ← hsplit_z, add_sub_cancel_left]
  refine (norm_tsum_le_tsum_norm (hsum_z.norm.subtype _)).trans_lt ?_
  refine (Summable.tsum_le_tsum (fun x : {k : ℤ // k ∉ s} ↦
      hterm_K_le z hz x.1 (fun hx0 ↦ x.2 (hs_sup hx0)))
    (hsum_z.norm.subtype _) (hb_sum.subtype _)).trans_lt hs_tail

/-- **Source erratum counterexample (`L1251`–`L1262` of `arXiv:2412.21094v2`)**: the unmodified
Corollary 3 expansion using the untwisted product `cylinderWeierstrassProd` fails when `ν ∉ ℤ`,
for example at `α = 1`, `β = 2`, `ν = 1 / 2`, `zSeq k = 1 / 2 + (π / 2) i k`, and
`F z = exp (z ^ 2 / 2 + π i z)` (`F 0 = 1`, `F 1 = -exp (1 / 2)`, whereas
`term k 1 = exp (1 / 2) * term k 0` for all `k : ℤ`). -/
theorem not_corollary3_unmodified_of_not_int :
    ¬ (∀ {α β ν Q : ℝ}, 0 < α → α < β → ∀ {zSeq : ℤ → ℂ},
        IsUniformlyCloseToStripLattice β Q zSeq →
        IsCylinderSeparated (Set.range zSeq) →
        Function.Injective zSeq →
        ∀ {F : ℂ → ℂ}, MemCylinderFockInf α ν F →
          ∀ z : ℂ, HasSum (fun k : ℤ ↦ cylinderWeierstrassLagrangeTerm α β zSeq F k z) (F z)) := by
  intro hall
  let zSeq : ℤ → ℂ := fun k ↦ (1 / 2 : ℂ) + (((Real.pi / 2) * (k : ℝ) : ℝ) : ℂ) * Complex.I
  let F : ℂ → ℂ := fun z ↦ Complex.exp (z ^ 2 / 2 + (Real.pi : ℂ) * Complex.I * z)
  have hZ : IsUniformlyCloseToStripLattice 2 0 zSeq := by
    refine (isUniformlyCloseToStripLattice_def 2 0 zSeq).mpr ⟨by norm_num, le_rfl, fun k ↦ ⟨?_, ?_⟩⟩
    · rw [mem_cylinderStrip_iff]
      have hre : (zSeq k).re = 1 / 2 := by
        simp [zSeq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
          Complex.ofReal_im, Complex.I_im]
      rw [hre]; norm_num
    · simp [zSeq]
  have hrange : Set.range zSeq = vertStripLattice (1 / 2) (Real.pi / 2) := by
    ext w; simp only [Set.mem_range, mem_vertStripLattice_iff, zSeq]
    exact exists_congr fun k ↦ by push_cast; rw [eq_comm]
  have hsep : IsCylinderSeparated (Set.range zSeq) := by
    rw [hrange]
    exact isCylinderSeparated_vertStripLattice (by norm_num) (by norm_num) (by positivity)
  have hinj : Function.Injective zSeq := fun k₁ k₂ heq ↦ by
    have him := congrArg Complex.im heq
    simp only [zSeq, add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero,
      add_zero] at him
    have hpi : (Real.pi / 2 : ℝ) ≠ 0 := by positivity
    have h1 : ((k₁ : ℝ)) = (k₂ : ℝ) := mul_left_cancel₀ hpi (by simpa using him)
    exact_mod_cast h1
  have hF_mem : MemCylinderFockInf 1 (1 / 2) F := by
    refine ⟨by dsimp [F]; fun_prop, fun z k ↦ ?_, ⟨Real.exp (Real.pi ^ 2 / 4), ?_⟩⟩
    · dsimp [F]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    · rintro _ ⟨z, _, rfl⟩
      dsimp [F]; rw [Complex.norm_exp, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hre : (z ^ 2 / 2 + (Real.pi : ℂ) * Complex.I * z).re =
          (z.re ^ 2 - z.im ^ 2) / 2 - Real.pi * z.im := by
        simp [sq, Complex.mul_re, Complex.mul_im]; ring
      have hnorm : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
      rw [hre, hnorm]
      nlinarith [sq_nonneg (z.im + Real.pi / 2)]
  have h0 := hall (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2) hZ hsep hinj hF_mem 0
  have h1 := hall (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2) hZ hsep hinj hF_mem 1
  have hG_qp := isCylinderQuasiPeriodic_cylinderWeierstrassProd hZ
  have hG1 : cylinderWeierstrassProd 2 zSeq 1 =
      Complex.exp 1 * cylinderWeierstrassProd 2 zSeq 0 := by
    have hqp1 := hG_qp 0 1
    simpa [Int.cast_one, mul_one, one_pow, zero_add] using hqp1
  have hterm_ratio : ∀ k : ℤ,
      cylinderWeierstrassLagrangeTerm 1 2 zSeq F k 1 =
        Complex.exp (1 / 2 : ℂ) * cylinderWeierstrassLagrangeTerm 1 2 zSeq F k 0 := fun k ↦ by
    have hnot0 : ∀ m : ℤ, (0 : ℂ) ≠ zSeq k + (m : ℂ) := fun m heq ↦ by
      have hre := congrArg Complex.re heq
      have hzk_re : (zSeq k).re = 1 / 2 := by
        simp [zSeq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
          Complex.ofReal_im, Complex.I_im]
      rw [Complex.zero_re, Complex.add_re, hzk_re, Complex.intCast_re] at hre
      have hm_eq : (m : ℝ) = -(1 / 2 : ℝ) := by linarith
      have : (-1 : ℤ) < m ∧ m < 0 := ⟨by exact_mod_cast (by linarith : (-1 : ℝ) < m),
        by exact_mod_cast (by linarith : (m : ℝ) < 0)⟩
      omega
    have hnot1 : ∀ m : ℤ, (1 : ℂ) ≠ zSeq k + (m : ℂ) := fun m heq ↦ by
      have hre := congrArg Complex.re heq
      have hzk_re : (zSeq k).re = 1 / 2 := by
        simp [zSeq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
          Complex.ofReal_im, Complex.I_im]
      rw [Complex.one_re, Complex.add_re, hzk_re, Complex.intCast_re] at hre
      have hm_eq : (m : ℝ) = (1 / 2 : ℝ) := by linarith
      have : (0 : ℤ) < m ∧ m < 1 := ⟨by exact_mod_cast (by linarith : (0 : ℝ) < m),
        by exact_mod_cast (by linarith : (m : ℝ) < 1)⟩
      omega
    rw [cylinderWeierstrassLagrangeTerm_of_not_mem 1 2 zSeq F hnot1,
      cylinderWeierstrassLagrangeTerm_of_not_mem 1 2 zSeq F hnot0, hG1]
    have hexp_per : Complex.exp (2 * Real.pi * Complex.I * (zSeq k - 1)) =
        Complex.exp (2 * Real.pi * Complex.I * (zSeq k - 0)) := by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (zSeq k - 1) =
          2 * Real.pi * Complex.I * (zSeq k - 0) + (-1 : ℤ) * (2 * Real.pi * Complex.I) by
          push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hexp_half : Complex.exp (1 : ℂ) * Complex.exp (-(((2 - 1 : ℝ) : ℂ) / 2) * (1 : ℂ) ^ 2) =
        Complex.exp (1 / 2 : ℂ) * Complex.exp (-(((2 - 1 : ℝ) : ℂ) / 2) * (0 : ℂ) ^ 2) := by
      simp [← Complex.exp_add]; ring_nf
    rw [hexp_per]
    have hnum_eq : Complex.exp 1 * cylinderWeierstrassProd 2 zSeq 0 *
        Complex.exp (-(((2 - 1 : ℝ) : ℂ) / 2) * (1 : ℂ) ^ 2) =
        Complex.exp (1 / 2 : ℂ) * (cylinderWeierstrassProd 2 zSeq 0 *
          Complex.exp (-(((2 - 1 : ℝ) : ℂ) / 2) * (0 : ℂ) ^ 2)) := by
      linear_combination cylinderWeierstrassProd 2 zSeq 0 * hexp_half
    rw [hnum_eq]
    ring
  have h1' : HasSum (fun k : ℤ ↦ cylinderWeierstrassLagrangeTerm 1 2 zSeq F k 1)
      (Complex.exp (1 / 2 : ℂ) * F 0) :=
    (h0.mul_left (Complex.exp (1 / 2 : ℂ))).congr_fun fun k ↦ hterm_ratio k
  have hFeq : F 1 = Complex.exp (1 / 2 : ℂ) * F 0 := h1.unique h1'
  have hF0 : F 0 = 1 := by simp [F]
  have hF1 : F 1 = -Complex.exp (1 / 2 : ℂ) := by
    dsimp [F]; rw [show ((1 : ℂ) ^ 2 / 2 + (Real.pi : ℂ) * Complex.I * 1) =
        (1 / 2 : ℂ) + (Real.pi : ℂ) * Complex.I by ring,
      Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  rw [hF0, hF1, mul_one] at hFeq
  have hne := Complex.exp_ne_zero (1 / 2 : ℂ)
  have h2 : (2 : ℂ) * Complex.exp (1 / 2 : ℂ) = 0 := by linear_combination -hFeq
  exact mul_ne_zero two_ne_zero hne h2

end Papers.arxiv_2412_21094
