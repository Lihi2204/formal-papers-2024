module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolás Caro-Montoya,
   Daniel Núñez-Alarcón, Diana Serrano-Rodríguez, "The sharp constants in the real
   anisotropic Littlewood’s 4/3 inequality and applications", arXiv:2407.06804,
   https://arxiv.org/abs/2407.06804, DOI: https://doi.org/10.1090/proc/17367.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06804.RealAnisotropic
public import PaperLib.Analysis.BanachLocalTheory.SteinhausSawa

/-!
# Complex Anisotropic Littlewood Constants and Complete Admissibility Characterization

This module formalizes Subsection `\ref{subsection-complex}` and the admissibility characterization
Proposition `\ref{Lab-weak}` of Caro-Montoya, Núñez-Alarcón, and Serrano-Rodríguez
(`arXiv:2407.06804`):

1. **Endpoint `(2, 1)` and `(1, 2)` bounds via Sawa's constant `2 / √π`**:
   `bilinAnisoENorm 2 1 A ≤ (4 / π)^(1/2) * ‖A‖ₑ` and
   `bilinAnisoENorm 1 2 A ≤ (4 / π)^(1/2) * ‖A‖ₑ` for continuous complex bilinear forms
   `A : C₀(ℕ, ℂ) →L[ℂ] StrongDual ℂ C₀(ℕ, ℂ)`.
2. **Lemma `\ref{cota-La1^C}`**:
   `bilinAnisoENorm a 1 A ≤ (4 / π)^(1/a) * ‖A‖ₑ` and
   `anisoLittlewoodConst ℂ a 1 ≤ (4 / π)^(1/a)` for all `a ∈ [2, ∞]`.
3. **Equation `\eqref{Lab^C}` and Theorem `\ref{main-Lab^C}`**:
   `anisoLittlewoodConst ℂ a b ≤ (4 / π)^max(0, 1/a + 1/b - 1)` for all `a, b ∈ [1, ∞]` with
   `1/a + 1/b ≤ 3/2`, and `anisoLittlewoodConst ℂ a b = 1` whenever `1/a + 1/b ≤ 1`.
4. **Proposition `\ref{Lab-weak}`**:
   complete characterization of admissibility `(∃ L ≥ 1, IsAdmissibleAniso 𝕜 a b L)` over both
   `ℝ` and `ℂ` by `1 ≤ a ∧ 1 ≤ b ∧ a⁻¹.toReal + b⁻¹.toReal ≤ 3 / 2`.

## Main declarations

- `Papers.arxiv_2407_06804.bilinAnisoENorm_two_one_complex_le`,
  `bilinAnisoENorm_one_two_complex_le`.
- `bilinAnisoENorm_complex_one_right_le`, `anisoLittlewoodConst_complex_one_right_le`:
  Lemma `\ref{cota-La1^C}`.
- `bilinAnisoENorm_complex_le_of_le_two`, `anisoLittlewoodConst_complex_le_of_le_two`:
  Equation `\eqref{Lab^C}`.
- `bilinAnisoENorm_complex_le_four_div_pi_rpow_max`,
  `anisoLittlewoodConst_complex_le_four_div_pi_rpow_max`,
  `anisoLittlewoodConst_complex_eq_one_of_inv_add_inv_le_one`: Theorem `\ref{main-Lab^C}`.
- `exists_isAdmissibleAniso_iff`, `exists_isAdmissibleAniso_iff_of_lt_top`:
  Proposition `\ref{Lab-weak}`.

## Source correspondence

Corresponds to `arXivDDN2025.tex`:
- `\label{Lab-weak}`: `exists_isAdmissibleAniso_iff`, `exists_isAdmissibleAniso_iff_of_lt_top`.
- `\label{Lab^C}`: `bilinAnisoENorm_complex_le_of_le_two`,
  `anisoLittlewoodConst_complex_le_of_le_two`.
- `\label{cota-La1^C}`: `bilinAnisoENorm_complex_one_right_le`,
  `anisoLittlewoodConst_complex_one_right_le`.
- `\label{main-Lab^C}`: `bilinAnisoENorm_complex_le_four_div_pi_rpow_max`,
  `anisoLittlewoodConst_complex_le_four_div_pi_rpow_max`,
  `anisoLittlewoodConst_complex_eq_one_of_inv_add_inv_le_one`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory PaperLib.Analysis Set
open scoped BigOperators ENNReal NNReal Real ZeroAtInfty

namespace Papers.arxiv_2407_06804

/-! ### 1. Complex `(2, 1)` and `(1, 2)` Bounds and Lemma `\ref{cota-La1^C}` -/

section ComplexLemmaAndEndpoints

private lemma sawaConst_nonneg : 0 ≤ BanachLocalTheory.sawaConst := by
  rw [BanachLocalTheory.sawaConst_def]
  positivity

private lemma ofReal_sawaConst_eq :
    ENNReal.ofReal BanachLocalTheory.sawaConst = ENNReal.ofReal (4 / Real.pi) ^ (1 / 2 : ℝ) := by
  have hval : BanachLocalTheory.sawaConst = (4 / Real.pi) ^ (1 / 2 : ℝ) := by
    rw [BanachLocalTheory.sawaConst_def, ← Real.sqrt_eq_rpow,
      Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq zero_le_two]
  rw [hval, ENNReal.ofReal_rpow_of_pos (div_pos (by norm_num) Real.pi_pos)]

private lemma four_div_pi_rpow_half_eq_sawaConst :
    (4 / Real.pi) ^ (1 / 2 : ℝ) = BanachLocalTheory.sawaConst := by
  rw [BanachLocalTheory.sawaConst_def, ← Real.sqrt_eq_rpow,
    Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq zero_le_two]

private lemma norm_sum_circle_basisVec_le_one (N : ℕ) (z : Fin N → Circle) :
    ‖∑ j : Fin N, (z j : ℂ) • basisVec ℂ j‖ ≤ 1 := by
  refine (ZeroAtInftyContinuousMap.norm_le zero_le_one).2 fun m ↦ ?_
  rw [ZeroAtInftyContinuousMap.coe_sum, Finset.sum_apply]
  by_cases hm : m < N
  · let j₀ : Fin N := ⟨m, hm⟩
    have hsum : (∑ j : Fin N, ((z j : ℂ) • basisVec ℂ j) m) = (z j₀ : ℂ) := by
      rw [Fintype.sum_eq_single j₀]
      · simp [j₀]
      · intro j hj
        have hne : m ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
        simp [basisVec_apply, hne]
    rw [hsum, Circle.norm_coe]
  · have hsum : (∑ j : Fin N, ((z j : ℂ) • basisVec ℂ j) m) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : m ≠ (j : ℕ) := by omega
      simp [basisVec_apply, hne]
    rw [hsum, norm_zero]
    exact zero_le_one

private lemma sum_steinhausMoment_one_bilin_le
    (A : C₀(ℕ, ℂ) →L[ℂ] StrongDual ℂ C₀(ℕ, ℂ)) (N : ℕ) :
    ∑ k ∈ Finset.range N,
        BanachLocalTheory.steinhausMoment 1 (fun j : Fin N ↦ A (basisVec ℂ k) (basisVec ℂ j)) ≤
      ‖A‖ := by
  let μ : Measure (Fin N → Circle) := Measure.pi fun _ : Fin N ↦ TauCeti.haarProb Circle
  have hs1 (k : ℕ) :
      BanachLocalTheory.steinhausMoment 1 (fun j : Fin N ↦ A (basisVec ℂ k) (basisVec ℂ j)) =
        ∫ z : Fin N → Circle,
          ‖A (basisVec ℂ k) (∑ j : Fin N, (z j : ℂ) • basisVec ℂ j)‖ ∂μ := by
    rw [BanachLocalTheory.steinhausMoment_one_eq_integral]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    congr 1
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  have hint (k : ℕ) :
      Integrable (fun z : Fin N → Circle ↦
        ‖A (basisVec ℂ k) (∑ j : Fin N, (z j : ℂ) • basisVec ℂ j)‖) μ := by
    have hcont : Continuous fun z : Fin N → Circle ↦
        ‖A (basisVec ℂ k) (∑ j : Fin N, (z j : ℂ) • basisVec ℂ j)‖ := by
      refine (A (basisVec ℂ k)).continuous.norm.comp ?_
      exact continuous_finsetSum Finset.univ fun j _ ↦ by fun_prop
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [hs1]
  rw [← MeasureTheory.integral_finsetSum (Finset.range N) fun k _ ↦ hint k]
  have hpt (z : Fin N → Circle) :
      ∑ k ∈ Finset.range N,
        ‖A (basisVec ℂ k) (∑ j : Fin N, (z j : ℂ) • basisVec ℂ j)‖ ≤ ‖A‖ := by
    let y : C₀(ℕ, ℂ) := ∑ j : Fin N, (z j : ℂ) • basisVec ℂ j
    let Λ : StrongDual ℂ C₀(ℕ, ℂ) := (ContinuousLinearMap.apply ℂ ℂ y).comp A
    have hsum_le : ∑ k ∈ Finset.range N, ‖Λ (ZeroAtInftyContinuousMap.single k 1)‖ ≤ ‖Λ‖ :=
      ZeroAtInftyContinuousMap.sum_norm_apply_single_one_le Λ (Finset.range N)
    have hΛ_norm : ‖Λ‖ ≤ ‖A‖ := by
      refine ContinuousLinearMap.opNorm_le_bound Λ (norm_nonneg A) fun x ↦ ?_
      simpa [Λ, mul_comm ‖A‖ ‖x‖] using
        (A.le_opNorm₂ x y).trans
          (mul_le_of_le_one_right (mul_nonneg (norm_nonneg A) (norm_nonneg x))
            (norm_sum_circle_basisVec_le_one N z))
    refine (le_trans ?_ hsum_le).trans hΛ_norm
    exact le_of_eq (Finset.sum_congr rfl fun k _ ↦ by simp [Λ, y, basisVec_eq_single_one])
  calc ∫ z : Fin N → Circle,
        ∑ k ∈ Finset.range N,
          ‖A (basisVec ℂ k) (∑ j : Fin N, (z j : ℂ) • basisVec ℂ j)‖ ∂μ
      ≤ ∫ _z : Fin N → Circle, ‖A‖ ∂μ :=
        integral_mono_of_nonneg
          (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
          (integrable_const ‖A‖) (Eventually.of_forall hpt)
    _ = ‖A‖ := by simp [μ]

private lemma seqFinsetENorm_two_range_eq (N : ℕ) (f : ℕ → ℂ) :
    seqFinsetENorm 2 (Finset.range N) (fun j ↦ ‖f j‖ₑ) =
      ENNReal.ofReal ‖WithLp.toLp 2 (fun j : Fin N ↦ f j)‖ := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [seqFinsetENorm_of_ne_top ENNReal.ofNat_ne_top, PiLp.norm_eq_sum (by norm_num), h2,
    ← ENNReal.ofReal_rpow_of_nonneg
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (by norm_num),
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, ofReal_norm]

/-- Complex `(2, 1)` bound via Sawa's sharp `L^1`--`L^2` Steinhaus Khintchine constant `2 / √π`:
`bilinAnisoENorm 2 1 A ≤ ENNReal.ofReal (4 / Real.pi) ^ (1 / 2 : ℝ) * ‖A‖ₑ`. -/
theorem bilinAnisoENorm_two_one_complex_le (A : C₀(ℕ, ℂ) →L[ℂ] StrongDual ℂ C₀(ℕ, ℂ)) :
    bilinAnisoENorm 2 1 A ≤ ENNReal.ofReal (4 / Real.pi) ^ (1 / 2 : ℝ) * ‖A‖ₑ := by
  rw [← ofReal_sawaConst_eq, bilinAnisoENorm_eq_iSup_range zero_lt_two zero_lt_one A]
  refine iSup_le fun N ↦ ?_
  rw [seqFinsetENorm_of_ne_top ENNReal.one_ne_top]
  simp only [ENNReal.toReal_one, div_self one_ne_zero, ENNReal.rpow_one,
    seqFinsetENorm_two_range_eq]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
  have hsum_le :
      ∑ k ∈ Finset.range N, ‖WithLp.toLp 2 (fun j : Fin N ↦ A (basisVec ℂ k) (basisVec ℂ j))‖ ≤
        BanachLocalTheory.sawaConst * ‖A‖ := by
    calc ∑ k ∈ Finset.range N,
          ‖WithLp.toLp 2 (fun j : Fin N ↦ A (basisVec ℂ k) (basisVec ℂ j))‖
        ≤ ∑ k ∈ Finset.range N, BanachLocalTheory.sawaConst *
            BanachLocalTheory.steinhausMoment 1
              (fun j : Fin N ↦ A (basisVec ℂ k) (basisVec ℂ j)) :=
          Finset.sum_le_sum fun k _ ↦
            BanachLocalTheory.norm_toLp_two_le_sawaConst_mul_steinhausMoment_one _
      _ = BanachLocalTheory.sawaConst * ∑ k ∈ Finset.range N,
            BanachLocalTheory.steinhausMoment 1
              (fun j : Fin N ↦ A (basisVec ℂ k) (basisVec ℂ j)) := by
          rw [← Finset.mul_sum]
      _ ≤ BanachLocalTheory.sawaConst * ‖A‖ :=
          mul_le_mul_of_nonneg_left (sum_steinhausMoment_one_bilin_le A N) sawaConst_nonneg
  calc ENNReal.ofReal
        (∑ k ∈ Finset.range N, ‖WithLp.toLp 2 (fun j : Fin N ↦ A (basisVec ℂ k) (basisVec ℂ j))‖)
      ≤ ENNReal.ofReal (BanachLocalTheory.sawaConst * ‖A‖) := ENNReal.ofReal_le_ofReal hsum_le
    _ = ENNReal.ofReal BanachLocalTheory.sawaConst * ‖A‖ₑ := by
        rw [ENNReal.ofReal_mul sawaConst_nonneg, ofReal_norm]

/-- Complex `(1, 2)` bound via transpose:
`bilinAnisoENorm 1 2 A ≤ ENNReal.ofReal (4 / Real.pi) ^ (1 / 2 : ℝ) * ‖A‖ₑ`. -/
theorem bilinAnisoENorm_one_two_complex_le (A : C₀(ℕ, ℂ) →L[ℂ] StrongDual ℂ C₀(ℕ, ℂ)) :
    bilinAnisoENorm 1 2 A ≤ ENNReal.ofReal (4 / Real.pi) ^ (1 / 2 : ℝ) * ‖A‖ₑ := by
  calc bilinAnisoENorm 1 2 A
      ≤ bilinAnisoENorm 2 1 (bilinFlip A) :=
        bilinAnisoENorm_le_bilinFlip zero_lt_one one_le_two (by norm_num) A
    _ ≤ ENNReal.ofReal (4 / Real.pi) ^ (1 / 2 : ℝ) * ‖bilinFlip A‖ₑ :=
        bilinAnisoENorm_two_one_complex_le (bilinFlip A)
    _ = ENNReal.ofReal (4 / Real.pi) ^ (1 / 2 : ℝ) * ‖A‖ₑ := by rw [enorm_bilinFlip]

/-- **Lemma `\ref{cota-La1^C}`**: for all `a ∈ [2, ∞]` and every continuous complex bilinear form
`A : C₀(ℕ, ℂ) →L[ℂ] StrongDual ℂ C₀(ℕ, ℂ)`,
`bilinAnisoENorm a 1 A ≤ (4 / π)^(1/a) * ‖A‖ₑ`. -/
theorem bilinAnisoENorm_complex_one_right_le {a : ℝ≥0∞} (ha : 2 ≤ a)
    (A : C₀(ℕ, ℂ) →L[ℂ] StrongDual ℂ C₀(ℕ, ℂ)) :
    bilinAnisoENorm a 1 A ≤ ENNReal.ofReal (4 / Real.pi) ^ a⁻¹.toReal * ‖A‖ₑ := by
  rcases eq_or_ne a ∞ with rfl | ha_top
  · simpa using bilinAnisoENorm_le_two_rpow_mul_enorm_of_two_le (le_top : (2 : ℝ≥0∞) ≤ ∞) A
  rcases eq_or_lt_of_le ha with rfl | ha_gt
  · simpa [ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div] using
      bilinAnisoENorm_two_one_complex_le A
  have ha1 : 1 ≤ a := one_le_two.trans ha
  have ha_real_gt : 2 < a.toReal := by
    simpa using ENNReal.toReal_strict_mono ha_top ha_gt
  have ha_pos : 0 < a.toReal := by linarith
  set θ : ℝ := 2 / a.toReal
  have hθ : θ ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos zero_lt_two ha_pos, (div_lt_one ha_pos).2 ha_real_gt⟩
  have h2inv : (2 : ℝ≥0∞)⁻¹.toReal = 1 / 2 := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat]; ring
  have ha_eq : a⁻¹.toReal = θ * (2 : ℝ≥0∞)⁻¹.toReal + (1 - θ) * (∞ : ℝ≥0∞)⁻¹.toReal := by
    rw [ENNReal.inv_top, ENNReal.toReal_zero, mul_zero, add_zero, h2inv, ENNReal.toReal_inv]
    dsimp [θ]; field_simp [ha_pos.ne']
  have hb_eq : (1 : ℝ≥0∞)⁻¹.toReal = θ * (1 : ℝ≥0∞)⁻¹.toReal + (1 - θ) * (1 : ℝ≥0∞)⁻¹.toReal := by
    ring
  have hinterp := bilinAnisoENorm_le_rpow_mul_rpow_of_one_le one_le_two le_top le_rfl le_rfl
    ha1 le_rfl hθ ha_eq hb_eq A
  have h21 := bilinAnisoENorm_two_one_complex_le A
  have htop1 : bilinAnisoENorm ∞ 1 A ≤ ‖A‖ₑ := by
    simpa using bilinAnisoENorm_le_two_rpow_mul_enorm_of_two_le (le_top : (2 : ℝ≥0∞) ≤ ∞) A
  set B : ℝ≥0∞ := ENNReal.ofReal (4 / Real.pi)
  have hB_ne0 : B ≠ 0 := (ENNReal.ofReal_pos.2 (div_pos (by norm_num) Real.pi_pos)).ne'
  calc bilinAnisoENorm a 1 A
      ≤ bilinAnisoENorm 2 1 A ^ θ * bilinAnisoENorm ∞ 1 A ^ (1 - θ) := hinterp
    _ ≤ (B ^ (1 / 2 : ℝ) * ‖A‖ₑ) ^ θ * ‖A‖ₑ ^ (1 - θ) :=
        mul_le_mul (ENNReal.rpow_le_rpow h21 hθ.1.le)
          (ENNReal.rpow_le_rpow htop1 (sub_nonneg.2 hθ.2.le)) bot_le bot_le
    _ = (B ^ (1 / 2 : ℝ)) ^ θ * (‖A‖ₑ ^ θ * ‖A‖ₑ ^ (1 - θ)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hθ.1.le, mul_assoc]
    _ = B ^ a⁻¹.toReal * ‖A‖ₑ := by
        rw [← ENNReal.rpow_mul]
        have hexp : (1 / 2 : ℝ) * θ = a⁻¹.toReal := by
          rw [ENNReal.toReal_inv]; dsimp [θ]; field_simp [ha_pos.ne']
        rw [hexp]
        rcases eq_or_ne ‖A‖ₑ 0 with h0 | hne0
        · rw [h0, ENNReal.zero_rpow_of_pos hθ.1, zero_mul, mul_zero]
        · rw [← ENNReal.rpow_add _ _ hne0 eNorm_ne_top, add_sub_cancel, ENNReal.rpow_one]

/-- Optimal-constant corollary of Lemma `\ref{cota-La1^C}` (`2 ≤ a ≤ ∞`). -/
theorem anisoLittlewoodConst_complex_one_right_le {a : ℝ≥0∞} (ha : 2 ≤ a) :
    anisoLittlewoodConst ℂ a 1 ≤ ENNReal.ofReal (4 / Real.pi) ^ a⁻¹.toReal := by
  have h4pi : 0 < 4 / Real.pi := div_pos (by norm_num) Real.pi_pos
  let L : ℝ≥0 := ⟨(4 / Real.pi) ^ a⁻¹.toReal, by positivity⟩
  have hL : (L : ℝ≥0∞) = ENNReal.ofReal (4 / Real.pi) ^ a⁻¹.toReal := by
    rw [← ENNReal.ofReal_coe_nnreal]
    change ENNReal.ofReal ((4 / Real.pi) ^ a⁻¹.toReal) = _
    rw [ENNReal.ofReal_rpow_of_pos h4pi]
  rw [← hL]
  refine anisoLittlewoodConst_le_of_isAdmissible
    ((isAdmissibleAniso_iff (𝕜 := ℂ) a 1 L).2 fun A ↦ ?_)
  rw [hL]
  exact bilinAnisoENorm_complex_one_right_le ha A

end ComplexLemmaAndEndpoints

/-! ### 2. Equation `\eqref{Lab^C}` and Theorem `\ref{main-Lab^C}` -/

section MainComplexTheorem

private lemma ennreal_ofReal_half' : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
  rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]

private lemma two_inv_toReal' : (2 : ℝ≥0∞)⁻¹.toReal = 1 / 2 := by
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat]; ring

/-- **Equation `\eqref{Lab^C}`**: for `a, b ∈ [1, 2]` with `1/a + 1/b ≤ 3/2` and every continuous
complex bilinear form `A`, `bilinAnisoENorm a b A ≤ (4 / π)^(1/a + 1/b - 1) * ‖A‖ₑ`. -/
theorem bilinAnisoENorm_complex_le_of_le_two {a b : ℝ≥0∞}
    (ha1 : 1 ≤ a) (ha2 : a ≤ 2) (hb1 : 1 ≤ b) (hb2 : b ≤ 2)
    (hab : a⁻¹.toReal + b⁻¹.toReal ≤ 3 / 2)
    (A : C₀(ℕ, ℂ) →L[ℂ] StrongDual ℂ C₀(ℕ, ℂ)) :
    bilinAnisoENorm a b A ≤
      ENNReal.ofReal (4 / Real.pi) ^ (a⁻¹.toReal + b⁻¹.toReal - 1) * ‖A‖ₑ := by
  set B : ℝ≥0∞ := ENNReal.ofReal (4 / Real.pi)
  have hB_top : B ≠ ⊤ := ENNReal.ofReal_ne_top
  have h21 : bilinAnisoENorm 2 1 A ≤ B ^ (1 / 2 : ℝ) * ‖A‖ₑ := bilinAnisoENorm_two_one_complex_le A
  have h12 : bilinAnisoENorm 1 2 A ≤ B ^ (1 / 2 : ℝ) * ‖A‖ₑ := bilinAnisoENorm_one_two_complex_le A
  have hedge : ∀ {a₀ b₀ : ℝ≥0∞}, 1 ≤ a₀ → a₀ ≤ 2 → 1 ≤ b₀ → b₀ ≤ 2 →
      a₀⁻¹.toReal + b₀⁻¹.toReal = 3 / 2 →
      bilinAnisoENorm a₀ b₀ A ≤ B ^ (1 / 2 : ℝ) * ‖A‖ₑ := by
    intro a₀ b₀ ha₀1 ha₀2 hb₀1 hb₀2 hsum
    have ha₀_inv_top : a₀⁻¹ ≠ ∞ := ((ENNReal.inv_le_one.2 ha₀1).trans_lt ENNReal.one_lt_top).ne
    have hb₀_inv_top : b₀⁻¹ ≠ ∞ := ((ENNReal.inv_le_one.2 hb₀1).trans_lt ENNReal.one_lt_top).ne
    have ha₀_inv_ge : (1 / 2 : ℝ) ≤ a₀⁻¹.toReal := by
      have hle := ENNReal.toReal_mono ha₀_inv_top (ENNReal.inv_le_inv.2 ha₀2)
      rwa [two_inv_toReal'] at hle
    have ha₀_inv_le : a₀⁻¹.toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (ENNReal.inv_le_one.2 ha₀1)
    rcases eq_or_lt_of_le ha₀_inv_ge with heq_half | hgt_half
    · have ha₀_eq : a₀ = 2 := by
        have h1 : a₀⁻¹ = 2⁻¹ := by
          rw [← ENNReal.ofReal_toReal ha₀_inv_top, ← heq_half, ennreal_ofReal_half']
        exact inv_injective h1
      have hb₀_eq : b₀ = 1 := by
        have hb_inv : b₀⁻¹.toReal = 1 := by linarith
        have h1 : b₀⁻¹ = 1⁻¹ := by
          rw [← ENNReal.ofReal_toReal hb₀_inv_top, hb_inv, ENNReal.ofReal_one, inv_one]
        exact inv_injective h1
      subst ha₀_eq hb₀_eq; exact h21
    rcases eq_or_lt_of_le ha₀_inv_le with heq_one | hlt_one
    · have ha₀_eq : a₀ = 1 := by
        have h1 : a₀⁻¹ = 1⁻¹ := by
          rw [← ENNReal.ofReal_toReal ha₀_inv_top, heq_one, ENNReal.ofReal_one, inv_one]
        exact inv_injective h1
      have hb₀_eq : b₀ = 2 := by
        have hb_inv : b₀⁻¹.toReal = 1 / 2 := by linarith
        have h1 : b₀⁻¹ = 2⁻¹ := by
          rw [← ENNReal.ofReal_toReal hb₀_inv_top, hb_inv, ennreal_ofReal_half']
        exact inv_injective h1
      subst ha₀_eq hb₀_eq; exact h12
    set t : ℝ := 2 - 2 * a₀⁻¹.toReal
    have ht : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
    have ha₀_eq : a₀⁻¹.toReal = t * (2 : ℝ≥0∞)⁻¹.toReal + (1 - t) * (1 : ℝ≥0∞)⁻¹.toReal := by
      rw [two_inv_toReal', inv_one, ENNReal.toReal_one]
      dsimp [t]; ring
    have hb₀_eq : b₀⁻¹.toReal = t * (1 : ℝ≥0∞)⁻¹.toReal + (1 - t) * (2 : ℝ≥0∞)⁻¹.toReal := by
      rw [two_inv_toReal', inv_one, ENNReal.toReal_one]
      dsimp [t]; linarith
    have hinterp := bilinAnisoENorm_le_rpow_mul_rpow_of_one_le one_le_two le_rfl le_rfl one_le_two
      ha₀1 hb₀1 ht ha₀_eq hb₀_eq A
    set C : ℝ≥0∞ := B ^ (1 / 2 : ℝ) * ‖A‖ₑ
    have hC_top : C ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hB_top) eNorm_ne_top
    calc bilinAnisoENorm a₀ b₀ A
        ≤ bilinAnisoENorm 2 1 A ^ t * bilinAnisoENorm 1 2 A ^ (1 - t) := hinterp
      _ ≤ C ^ t * C ^ (1 - t) :=
          mul_le_mul (ENNReal.rpow_le_rpow h21 ht.1.le)
            (ENNReal.rpow_le_rpow h12 (sub_nonneg.2 ht.2.le)) bot_le bot_le
      _ = C := by
          rcases eq_or_ne C 0 with h0 | hne0
          · rw [h0, ENNReal.zero_rpow_of_pos ht.1, zero_mul]
          · rw [← ENNReal.rpow_add _ _ hne0 hC_top, add_sub_cancel, ENNReal.rpow_one]
  have ha_inv_top : a⁻¹ ≠ ∞ := ((ENNReal.inv_le_one.2 ha1).trans_lt ENNReal.one_lt_top).ne
  have hb_inv_top : b⁻¹ ≠ ∞ := ((ENNReal.inv_le_one.2 hb1).trans_lt ENNReal.one_lt_top).ne
  have ha_inv_ge : (1 / 2 : ℝ) ≤ a⁻¹.toReal := by
    have hle := ENNReal.toReal_mono ha_inv_top (ENNReal.inv_le_inv.2 ha2)
    rwa [two_inv_toReal'] at hle
  have hb_inv_ge : (1 / 2 : ℝ) ≤ b⁻¹.toReal := by
    have hle := ENNReal.toReal_mono hb_inv_top (ENNReal.inv_le_inv.2 hb2)
    rwa [two_inv_toReal'] at hle
  set s : ℝ := a⁻¹.toReal + b⁻¹.toReal - 1
  have hs0 : 0 ≤ s := by dsimp [s]; linarith
  have hs_half : s ≤ 1 / 2 := by dsimp [s]; linarith
  rcases eq_or_lt_of_le hs0 with hs_zero | hs_pos
  · have ha_eq2 : a = 2 := by
      have h : a⁻¹.toReal = 1 / 2 := by dsimp [s] at hs_zero; linarith
      have h1 : a⁻¹ = 2⁻¹ := by
        rw [← ENNReal.ofReal_toReal ha_inv_top, h, ennreal_ofReal_half']
      exact inv_injective h1
    have hb_eq2 : b = 2 := by
      have h : b⁻¹.toReal = 1 / 2 := by dsimp [s] at hs_zero; linarith
      have h1 : b⁻¹ = 2⁻¹ := by
        rw [← ENNReal.ofReal_toReal hb_inv_top, h, ennreal_ofReal_half']
      exact inv_injective h1
    subst ha_eq2 hb_eq2
    simpa [← hs_zero] using bilinAnisoENorm_two_two_le A
  rcases eq_or_lt_of_le hs_half with hs_eq_half | hs_lt_half
  · have hsum32 : a⁻¹.toReal + b⁻¹.toReal = 3 / 2 := by dsimp [s] at hs_eq_half; linarith
    simpa [hs_eq_half] using hedge ha1 ha2 hb1 hb2 hsum32
  set θ : ℝ := 2 * s
  have hθ : θ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [θ]; linarith, by dsimp [θ]; linarith⟩
  set u₀ : ℝ := 1 / 2 + (a⁻¹.toReal - 1 / 2) / θ
  set v₀ : ℝ := 1 / 2 + (b⁻¹.toReal - 1 / 2) / θ
  have hu₀_ge : 1 / 2 ≤ u₀ := by
    dsimp [u₀]; linarith [div_nonneg (sub_nonneg.2 ha_inv_ge) hθ.1.le]
  have hv₀_ge : 1 / 2 ≤ v₀ := by
    dsimp [v₀]; linarith [div_nonneg (sub_nonneg.2 hb_inv_ge) hθ.1.le]
  have huv_sum : u₀ + v₀ = 3 / 2 := by
    dsimp [u₀, v₀, θ, s]
    have hs_ne : a⁻¹.toReal + b⁻¹.toReal - 1 ≠ 0 := hs_pos.ne'
    field_simp [hs_ne]; ring
  have hu₀_le : u₀ ≤ 1 := by linarith
  have hv₀_le : v₀ ≤ 1 := by linarith
  set a₀ : ℝ≥0∞ := (ENNReal.ofReal u₀)⁻¹
  set b₀ : ℝ≥0∞ := (ENNReal.ofReal v₀)⁻¹
  have ha₀_inv : a₀⁻¹ = ENNReal.ofReal u₀ := inv_inv _
  have hb₀_inv : b₀⁻¹ = ENNReal.ofReal v₀ := inv_inv _
  have ha₀1 : 1 ≤ a₀ := by
    rw [← ENNReal.inv_le_one, ha₀_inv]
    exact ENNReal.ofReal_le_one.2 hu₀_le
  have ha₀2 : a₀ ≤ 2 := by
    rw [← ENNReal.inv_le_inv, ha₀_inv, ← ennreal_ofReal_half']
    exact ENNReal.ofReal_le_ofReal hu₀_ge
  have hb₀1 : 1 ≤ b₀ := by
    rw [← ENNReal.inv_le_one, hb₀_inv]
    exact ENNReal.ofReal_le_one.2 hv₀_le
  have hb₀2 : b₀ ≤ 2 := by
    rw [← ENNReal.inv_le_inv, hb₀_inv, ← ennreal_ofReal_half']
    exact ENNReal.ofReal_le_ofReal hv₀_ge
  have ha₀_toReal : a₀⁻¹.toReal = u₀ := by
    rw [ha₀_inv, ENNReal.toReal_ofReal (by linarith)]
  have hb₀_toReal : b₀⁻¹.toReal = v₀ := by
    rw [hb₀_inv, ENNReal.toReal_ofReal (by linarith)]
  have ha_eq : a⁻¹.toReal = θ * a₀⁻¹.toReal + (1 - θ) * (2 : ℝ≥0∞)⁻¹.toReal := by
    rw [ha₀_toReal, two_inv_toReal']
    dsimp [u₀]; field_simp [hθ.1.ne']; ring
  have hb_eq : b⁻¹.toReal = θ * b₀⁻¹.toReal + (1 - θ) * (2 : ℝ≥0∞)⁻¹.toReal := by
    rw [hb₀_toReal, two_inv_toReal']
    dsimp [v₀]; field_simp [hθ.1.ne']; ring
  have hinterp := bilinAnisoENorm_le_rpow_mul_rpow_of_one_le ha₀1 one_le_two hb₀1 one_le_two
    ha1 hb1 hθ ha_eq hb_eq A
  have hbnd0 : bilinAnisoENorm a₀ b₀ A ≤ B ^ (1 / 2 : ℝ) * ‖A‖ₑ :=
    hedge ha₀1 ha₀2 hb₀1 hb₀2 (by rw [ha₀_toReal, hb₀_toReal, huv_sum])
  have hbnd22 : bilinAnisoENorm 2 2 A ≤ ‖A‖ₑ := bilinAnisoENorm_two_two_le A
  calc bilinAnisoENorm a b A
      ≤ bilinAnisoENorm a₀ b₀ A ^ θ * bilinAnisoENorm 2 2 A ^ (1 - θ) := hinterp
    _ ≤ (B ^ (1 / 2 : ℝ) * ‖A‖ₑ) ^ θ * ‖A‖ₑ ^ (1 - θ) :=
        mul_le_mul (ENNReal.rpow_le_rpow hbnd0 hθ.1.le)
          (ENNReal.rpow_le_rpow hbnd22 (sub_nonneg.2 hθ.2.le)) bot_le bot_le
    _ = (B ^ (1 / 2 : ℝ)) ^ θ * (‖A‖ₑ ^ θ * ‖A‖ₑ ^ (1 - θ)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hθ.1.le, mul_assoc]
    _ = B ^ (a⁻¹.toReal + b⁻¹.toReal - 1) * ‖A‖ₑ := by
        rw [← ENNReal.rpow_mul]
        have hexp : (1 / 2 : ℝ) * θ = a⁻¹.toReal + b⁻¹.toReal - 1 := by
          dsimp [θ, s]; ring
        rw [hexp]
        rcases eq_or_ne ‖A‖ₑ 0 with h0 | hne0
        · rw [h0, ENNReal.zero_rpow_of_pos hθ.1, zero_mul, mul_zero]
        · rw [← ENNReal.rpow_add _ _ hne0 eNorm_ne_top, add_sub_cancel, ENNReal.rpow_one]

/-- Optimal-constant corollary of Equation `\eqref{Lab^C}`. -/
theorem anisoLittlewoodConst_complex_le_of_le_two {a b : ℝ≥0∞} (ha1 : 1 ≤ a) (ha2 : a ≤ 2)
    (hb1 : 1 ≤ b) (hb2 : b ≤ 2) (hab : a⁻¹.toReal + b⁻¹.toReal ≤ 3 / 2) :
    anisoLittlewoodConst ℂ a b ≤
      ENNReal.ofReal (4 / Real.pi) ^ (a⁻¹.toReal + b⁻¹.toReal - 1) := by
  have h4pi : 0 < 4 / Real.pi := div_pos (by norm_num) Real.pi_pos
  let L : ℝ≥0 := ⟨(4 / Real.pi) ^ (a⁻¹.toReal + b⁻¹.toReal - 1), by positivity⟩
  have hL : (L : ℝ≥0∞) = ENNReal.ofReal (4 / Real.pi) ^ (a⁻¹.toReal + b⁻¹.toReal - 1) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    change ENNReal.ofReal ((4 / Real.pi) ^ (a⁻¹.toReal + b⁻¹.toReal - 1)) = _
    rw [ENNReal.ofReal_rpow_of_pos h4pi]
  rw [← hL]
  refine anisoLittlewoodConst_le_of_isAdmissible
    ((isAdmissibleAniso_iff (𝕜 := ℂ) a b L).2 fun A ↦ ?_)
  rw [hL]
  exact bilinAnisoENorm_complex_le_of_le_two ha1 ha2 hb1 hb2 hab A

private lemma bilinAnisoENorm_complex_le_region_RIII {a b : ℝ≥0∞}
    (ha2 : 2 ≤ a) (hb1 : 1 ≤ b) (hba : b ≤ holderConjENNReal a)
    (A : C₀(ℕ, ℂ) →L[ℂ] StrongDual ℂ C₀(ℕ, ℂ)) :
    bilinAnisoENorm a b A ≤
      ENNReal.ofReal (4 / Real.pi) ^ (a⁻¹.toReal + b⁻¹.toReal - 1) * ‖A‖ₑ := by
  have ha1 : 1 ≤ a := one_le_two.trans ha2
  rcases eq_or_lt_of_le hb1 with rfl | hb_gt1
  · simpa [inv_one, ENNReal.toReal_one] using bilinAnisoENorm_complex_one_right_le ha2 A
  rcases eq_or_lt_of_le hba with rfl | hb_lt_conj
  · rw [inv_toReal_add_inv_holderConjENNReal_toReal ha1, sub_self, ENNReal.rpow_zero, one_mul]
    exact bilinAnisoENorm_holderConj_le ha2 A
  have ha_ne_top : a ≠ ∞ := by
    intro htop
    subst htop
    simp only [holderConjENNReal_top] at hb_lt_conj
    exact (hb_gt1.trans hb_lt_conj).false
  have ha_pos : 0 < a.toReal := ENNReal.toReal_pos (zero_lt_two.trans_le ha2).ne' ha_ne_top
  have hconj_lt_binv : (holderConjENNReal a)⁻¹.toReal < b⁻¹.toReal := by
    have hconj_ne0 : holderConjENNReal a ≠ 0 :=
      (zero_lt_one.trans_le (one_le_holderConjENNReal ha1)).ne'
    have hlt : (holderConjENNReal a)⁻¹ < b⁻¹ := ENNReal.inv_lt_inv.2 hb_lt_conj
    have htop1 : (holderConjENNReal a)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hconj_ne0
    have htop2 : b⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (zero_lt_one.trans_le hb1).ne'
    exact (ENNReal.toReal_lt_toReal htop1 htop2).2 hlt
  have hbinv_lt1 : b⁻¹.toReal < 1 := by
    have hb_ne_top : b ≠ ∞ := ne_top_of_lt (hb_lt_conj.trans_le le_top)
    rw [ENNReal.toReal_inv]
    exact inv_lt_one_of_one_lt₀
      (by simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hb_ne_top).2 hb_gt1)
  have hsum_gt1 : 1 < a⁻¹.toReal + b⁻¹.toReal := by
    linarith [inv_toReal_add_inv_holderConjENNReal_toReal ha1, hconj_lt_binv]
  have hainv_pos : 0 < a⁻¹.toReal := by
    rw [ENNReal.toReal_inv]; exact inv_pos.2 ha_pos
  set θ₁ : ℝ := (a⁻¹.toReal + b⁻¹.toReal - 1) / a⁻¹.toReal
  have hθ₁ : θ₁ ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨div_pos (by linarith) hainv_pos, (div_lt_one hainv_pos).2 (by linarith)⟩
  have ha_eq : a⁻¹.toReal = θ₁ * a⁻¹.toReal + (1 - θ₁) * a⁻¹.toReal := by ring
  have hb_eq : b⁻¹.toReal =
      θ₁ * (1 : ℝ≥0∞)⁻¹.toReal + (1 - θ₁) * (holderConjENNReal a)⁻¹.toReal := by
    have hconj := inv_toReal_add_inv_holderConjENNReal_toReal ha1
    rw [inv_one, ENNReal.toReal_one, mul_one]
    have hconj_eq : (holderConjENNReal a)⁻¹.toReal = 1 - a⁻¹.toReal := by linarith
    rw [hconj_eq]
    dsimp [θ₁]
    field_simp [hainv_pos.ne']
    ring
  have hinterp := bilinAnisoENorm_le_rpow_mul_rpow_of_one_le ha1 ha1 le_rfl
    (one_le_holderConjENNReal ha1) ha1 hb1 hθ₁ ha_eq hb_eq A
  have ha1_bnd := bilinAnisoENorm_complex_one_right_le ha2 A
  have hconj_bnd := bilinAnisoENorm_holderConj_le ha2 A
  set B : ℝ≥0∞ := ENNReal.ofReal (4 / Real.pi)
  calc bilinAnisoENorm a b A
      ≤ bilinAnisoENorm a 1 A ^ θ₁ * bilinAnisoENorm a (holderConjENNReal a) A ^ (1 - θ₁) :=
        hinterp
    _ ≤ (B ^ a⁻¹.toReal * ‖A‖ₑ) ^ θ₁ * ‖A‖ₑ ^ (1 - θ₁) :=
        mul_le_mul (ENNReal.rpow_le_rpow ha1_bnd hθ₁.1.le)
          (ENNReal.rpow_le_rpow hconj_bnd (sub_nonneg.2 hθ₁.2.le)) bot_le bot_le
    _ = (B ^ a⁻¹.toReal) ^ θ₁ * (‖A‖ₑ ^ θ₁ * ‖A‖ₑ ^ (1 - θ₁)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hθ₁.1.le, mul_assoc]
    _ = B ^ (a⁻¹.toReal + b⁻¹.toReal - 1) * ‖A‖ₑ := by
        rw [← ENNReal.rpow_mul]
        have hexp : a⁻¹.toReal * θ₁ = a⁻¹.toReal + b⁻¹.toReal - 1 := by
          dsimp [θ₁]; exact mul_div_cancel₀ _ hainv_pos.ne'
        rw [hexp]
        rcases eq_or_ne ‖A‖ₑ 0 with h0 | hne0
        · rw [h0, ENNReal.zero_rpow_of_pos hθ₁.1, zero_mul, mul_zero]
        · rw [← ENNReal.rpow_add _ _ hne0 eNorm_ne_top, add_sub_cancel, ENNReal.rpow_one]

private lemma bilinAnisoENorm_complex_le_region_RIV {a b : ℝ≥0∞}
    (ha1 : 1 ≤ a) (ha2 : a ≤ 2) (hb2 : 2 ≤ b) (hba : b ≤ holderConjENNReal a)
    (A : C₀(ℕ, ℂ) →L[ℂ] StrongDual ℂ C₀(ℕ, ℂ)) :
    bilinAnisoENorm a b A ≤
      ENNReal.ofReal (4 / Real.pi) ^ (a⁻¹.toReal + b⁻¹.toReal - 1) * ‖A‖ₑ := by
  rcases eq_or_lt_of_le (le_top : b ≤ ∞) with rfl | hb_lt_top
  · have ha_eq1 : a = 1 := by
      refine le_antisymm ?_ ha1
      by_contra hgt1
      push Not at hgt1
      have hainv_lt1 : a⁻¹ < 1 := ENNReal.inv_lt_one.2 hgt1
      have hsub_pos : 0 < (1 : ℝ≥0∞) - a⁻¹ := tsub_pos_iff_lt.2 hainv_lt1
      have hconj_lt_top : holderConjENNReal a < ∞ := by
        rw [holderConjENNReal_def]
        exact ENNReal.inv_lt_top.2 hsub_pos
      exact (hba.trans_lt hconj_lt_top).false
    subst ha_eq1
    simpa using bilinAnisoENorm_one_top_le A
  · have hab_conj : a ≤ holderConjENNReal b := by
      rw [← holderConjENNReal_involutive ha1]
      rw [holderConjENNReal_def (holderConjENNReal a), holderConjENNReal_def b]
      exact ENNReal.inv_le_inv.2 (tsub_le_tsub_left (ENNReal.inv_le_inv.2 hba) 1)
    calc bilinAnisoENorm a b A
        ≤ bilinAnisoENorm b a (bilinFlip A) :=
          bilinAnisoENorm_le_bilinFlip (zero_lt_one.trans_le ha1) (ha2.trans hb2) hb_lt_top A
      _ ≤ ENNReal.ofReal (4 / Real.pi) ^ (b⁻¹.toReal + a⁻¹.toReal - 1) * ‖bilinFlip A‖ₑ :=
          bilinAnisoENorm_complex_le_region_RIII hb2 ha1 hab_conj (bilinFlip A)
      _ = ENNReal.ofReal (4 / Real.pi) ^ (a⁻¹.toReal + b⁻¹.toReal - 1) * ‖A‖ₑ := by
          rw [add_comm b⁻¹.toReal, enorm_bilinFlip]

/-- **Bilinear mixed-norm upper bound in Theorem `\ref{main-Lab^C}`**:
for all `a, b ∈ [1, ∞]` with `1/a + 1/b ≤ 3/2` and every continuous complex bilinear form `A`,
`bilinAnisoENorm a b A ≤ (4 / π)^max(0, 1/a + 1/b - 1) * ‖A‖ₑ`. -/
theorem bilinAnisoENorm_complex_le_four_div_pi_rpow_max {a b : ℝ≥0∞}
    (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hab : a⁻¹.toReal + b⁻¹.toReal ≤ 3 / 2)
    (A : C₀(ℕ, ℂ) →L[ℂ] StrongDual ℂ C₀(ℕ, ℂ)) :
    bilinAnisoENorm a b A ≤
      ENNReal.ofReal (4 / Real.pi) ^ max (0 : ℝ) (a⁻¹.toReal + b⁻¹.toReal - 1) * ‖A‖ₑ := by
  rcases le_total (holderConjENNReal a) b with hRI | hnotRI
  · have hbinv_le : b⁻¹.toReal ≤ (holderConjENNReal a)⁻¹.toReal := by
      have htop : (holderConjENNReal a)⁻¹ ≠ ∞ :=
        ENNReal.inv_ne_top.2 (zero_lt_one.trans_le (one_le_holderConjENNReal ha1)).ne'
      exact ENNReal.toReal_mono htop (ENNReal.inv_le_inv.2 hRI)
    have hsum_le1 : a⁻¹.toReal + b⁻¹.toReal ≤ 1 := by
      linarith [inv_toReal_add_inv_holderConjENNReal_toReal ha1, hbinv_le]
    have hmax : max (0 : ℝ) (a⁻¹.toReal + b⁻¹.toReal - 1) = 0 :=
      max_eq_left (by linarith)
    rw [hmax, ENNReal.rpow_zero, one_mul]
    have hmono : bilinAnisoENorm a b A ≤ bilinAnisoENorm a (holderConjENNReal a) A :=
      bilinAnisoENorm_mono (zero_lt_one.trans_le ha1) le_rfl
        (zero_lt_one.trans_le (one_le_holderConjENNReal ha1)) hRI A
    refine hmono.trans ?_
    rcases le_total 2 a with ha2 | ha2
    · exact bilinAnisoENorm_holderConj_le ha2 A
    · have hconj2 : 2 ≤ holderConjENNReal a := by
        rw [← holderConjENNReal_two, holderConjENNReal_def, holderConjENNReal_def]
        exact ENNReal.inv_le_inv.2 (tsub_le_tsub_left (ENNReal.inv_le_inv.2 ha2) 1)
      have h := bilinAnisoENorm_complex_le_region_RIV ha1 ha2 hconj2 le_rfl A
      rwa [inv_toReal_add_inv_holderConjENNReal_toReal ha1, sub_self, ENNReal.rpow_zero,
        one_mul] at h
  · have hconj_le : (holderConjENNReal a)⁻¹.toReal ≤ b⁻¹.toReal := by
      have htop : b⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (zero_lt_one.trans_le hb1).ne'
      exact ENNReal.toReal_mono htop (ENNReal.inv_le_inv.2 hnotRI)
    have hsum_ge1 : 1 ≤ a⁻¹.toReal + b⁻¹.toReal := by
      linarith [inv_toReal_add_inv_holderConjENNReal_toReal ha1, hconj_le]
    have hmax : max (0 : ℝ) (a⁻¹.toReal + b⁻¹.toReal - 1) = a⁻¹.toReal + b⁻¹.toReal - 1 :=
      max_eq_right (by linarith)
    rw [hmax]
    rcases le_total a 2 with ha2 | ha2
    · rcases le_total b 2 with hb2 | hb2
      · exact bilinAnisoENorm_complex_le_of_le_two ha1 ha2 hb1 hb2 hab A
      · exact bilinAnisoENorm_complex_le_region_RIV ha1 ha2 hb2 hnotRI A
    · exact bilinAnisoENorm_complex_le_region_RIII ha2 hb1 hnotRI A

/-- **Theorem `\ref{main-Lab^C}` (first part)**: for all `a, b ∈ [1, ∞]` with `1/a + 1/b ≤ 3/2`,
`anisoLittlewoodConst ℂ a b ≤ ENNReal.ofReal (4 / Real.pi) ^ max 0 (a⁻¹.toReal + b⁻¹.toReal - 1)`.
-/
theorem anisoLittlewoodConst_complex_le_four_div_pi_rpow_max {a b : ℝ≥0∞}
    (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hab : a⁻¹.toReal + b⁻¹.toReal ≤ 3 / 2) :
    anisoLittlewoodConst ℂ a b ≤
      ENNReal.ofReal (4 / Real.pi) ^ max (0 : ℝ) (a⁻¹.toReal + b⁻¹.toReal - 1) := by
  have h4pi : 0 < 4 / Real.pi := div_pos (by norm_num) Real.pi_pos
  let L : ℝ≥0 := ⟨(4 / Real.pi) ^ max (0 : ℝ) (a⁻¹.toReal + b⁻¹.toReal - 1), by positivity⟩
  have hL : (L : ℝ≥0∞) =
      ENNReal.ofReal (4 / Real.pi) ^ max (0 : ℝ) (a⁻¹.toReal + b⁻¹.toReal - 1) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    change ENNReal.ofReal ((4 / Real.pi) ^ max (0 : ℝ) (a⁻¹.toReal + b⁻¹.toReal - 1)) = _
    rw [ENNReal.ofReal_rpow_of_pos h4pi]
  rw [← hL]
  refine anisoLittlewoodConst_le_of_isAdmissible
    ((isAdmissibleAniso_iff (𝕜 := ℂ) a b L).2 fun A ↦ ?_)
  rw [hL]
  exact bilinAnisoENorm_complex_le_four_div_pi_rpow_max ha1 hb1 hab A

/-- **Theorem `\ref{main-Lab^C}` (second part)**: for all `a, b ∈ [1, ∞]` with `1/a + 1/b ≤ 1`,
`anisoLittlewoodConst ℂ a b = 1`. -/
theorem anisoLittlewoodConst_complex_eq_one_of_inv_add_inv_le_one {a b : ℝ≥0∞}
    (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hab : a⁻¹.toReal + b⁻¹.toReal ≤ 1) :
    anisoLittlewoodConst ℂ a b = 1 := by
  have hle32 : a⁻¹.toReal + b⁻¹.toReal ≤ 3 / 2 := hab.trans (by norm_num)
  have hmax : max (0 : ℝ) (a⁻¹.toReal + b⁻¹.toReal - 1) = 0 := max_eq_left (by linarith)
  refine le_antisymm ?_
    (one_le_anisoLittlewoodConst (zero_lt_one.trans_le ha1) (zero_lt_one.trans_le hb1))
  have h := anisoLittlewoodConst_complex_le_four_div_pi_rpow_max ha1 hb1 hle32
  rwa [hmax, ENNReal.rpow_zero] at h

end MainComplexTheorem

/-! ### 3. Proposition `\ref{Lab-weak}`: Complete Admissibility Characterization -/

section AdmissibilityCharacterization

/-- **Proposition `\ref{Lab-weak}` (extended-exponent form)**: for `0 < a, b ≤ ∞` and
`𝕜 ∈ {ℝ, ℂ}`, `(a, b)` is admissible with some constant `L ≥ 1` if and only if
`1 ≤ a ∧ 1 ≤ b ∧ a⁻¹.toReal + b⁻¹.toReal ≤ 3 / 2`. -/
theorem exists_isAdmissibleAniso_iff (𝕜 : Type*) [RCLike 𝕜] {a b : ℝ≥0∞}
    (ha : 0 < a) (hb : 0 < b) :
    (∃ L : ℝ≥0, 1 ≤ L ∧ IsAdmissibleAniso 𝕜 a b L) ↔
      1 ≤ a ∧ 1 ≤ b ∧ a⁻¹.toReal + b⁻¹.toReal ≤ 3 / 2 := by
  refine ⟨fun ⟨L, _, hL⟩ ↦ inv_add_inv_le_three_halves_of_isAdmissibleAniso ha hb hL, ?_⟩
  rintro ⟨ha1, hb1, hab⟩
  have hconst_le := anisoLittlewoodConst_le_two_rpow_max 𝕜 ha1 hb1 hab
  have hconst_ne_top : anisoLittlewoodConst 𝕜 a b ≠ ∞ :=
    ne_top_of_le_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (le_max_left _ _) ENNReal.ofNat_ne_top) hconst_le
  refine ⟨(anisoLittlewoodConst 𝕜 a b).toNNReal, ?_,
    isAdmissibleAniso_toNNReal_of_ne_top ha hb hconst_ne_top⟩
  have h1 : (1 : ℝ≥0∞) ≤ ((anisoLittlewoodConst 𝕜 a b).toNNReal : ℝ≥0∞) := by
    rw [ENNReal.coe_toNNReal hconst_ne_top]
    exact one_le_anisoLittlewoodConst ha hb
  exact_mod_cast h1

/-- **Proposition `\ref{Lab-weak}` (finite-exponent form `(0, ∞)`)**: for `a, b ∈ (0, ∞)` and
`𝕜 ∈ {ℝ, ℂ}`, `(a, b)` is admissible with some constant `L ≥ 1` if and only if
`1 ≤ a ∧ 1 ≤ b ∧ a⁻¹.toReal + b⁻¹.toReal ≤ 3 / 2`. -/
theorem exists_isAdmissibleAniso_iff_of_lt_top (𝕜 : Type*) [RCLike 𝕜] {a b : ℝ≥0∞}
    (ha : 0 < a) (_ha_top : a < ∞) (hb : 0 < b) (_hb_top : b < ∞) :
    (∃ L : ℝ≥0, 1 ≤ L ∧ IsAdmissibleAniso 𝕜 a b L) ↔
      1 ≤ a ∧ 1 ≤ b ∧ a⁻¹.toReal + b⁻¹.toReal ≤ 3 / 2 :=
  exists_isAdmissibleAniso_iff 𝕜 ha hb

end AdmissibilityCharacterization

end Papers.arxiv_2407_06804

end
