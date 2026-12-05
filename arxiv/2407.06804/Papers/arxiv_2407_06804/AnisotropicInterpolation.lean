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

public import Papers.arxiv_2407_06804.BilinearNorms
public import PaperLib.Analysis.Interpolation.MixedLp

import PaperLib.Analysis.BanachLocalTheory.BleiMixedNorm

/-!
# Admissibility, Mixed-Norm Minkowski Transpose, and Mixed-Norm Interpolation

This module develops optimal anisotropic Littlewood constants `anisoLittlewoodConst 𝕜 a b`
($\mathsf{L}_{a,b}^{\mathbb{K}}$), the infinite mixed-norm Minkowski transpose inequality
(Remark `\ref{minkowski}`), and the mixed-norm log-convexity interpolation inequality
(Proposition `\ref{interpol}`) for continuous bilinear forms on $c_0(\mathbb{K})$.

## Main declarations

- **Admissibility and optimal constants**:
  `Papers.arxiv_2407_06804.IsAdmissibleAniso`, `anisoLittlewoodConst`,
  `bilinAnisoENorm_le_anisoLittlewoodConst_mul`, `anisoLittlewoodConst_le_of_isAdmissible`,
  `isAdmissibleAniso_of_anisoLittlewoodConst_lt`, `isAdmissibleAniso_toNNReal_of_ne_top`,
  `anisoLittlewoodConst_mono`.
- **Mixed-norm Minkowski and transpose**:
  `tsum_rpow_tsum_rpow_le_mixed`, `bilinFlip`, `norm_bilinFlip`, `enorm_bilinFlip`,
  `bilinAnisoENorm_le_bilinFlip`, `bilinAnisoENorm_le_bilinFlip_top`,
  `bilinAnisoENorm_le_bilinFlip_of_le`, `isAdmissibleAniso_swap`,
  `anisoLittlewoodConst_le_flip`, `anisoLittlewoodConst_le_flip_of_le`.
- **Mixed-norm interpolation**:
  `seqTSumENorm_eq_eLpNorm_count`, `bilinAnisoENorm_eq_eProdLpNorm_count`,
  `bilinAnisoENorm_le_rpow_mul_rpow`, `bilinAnisoENorm_le_rpow_mul_rpow_of_one_le`.

## Source correspondence

Corresponds to `arXivDDN2025.tex`:
- Optimal constants $\mathsf{L}_{a,b}^{\mathbb{K}}$ and $\ell_p$ monotonicity:
  `IsAdmissibleAniso`, `anisoLittlewoodConst`, `anisoLittlewoodConst_mono`.
- `\label{minkowski}`: `tsum_rpow_tsum_rpow_le_mixed`, `bilinFlip`,
  `bilinAnisoENorm_le_bilinFlip`, `bilinAnisoENorm_le_bilinFlip_of_le`,
  `isAdmissibleAniso_swap`, `anisoLittlewoodConst_le_flip`, `anisoLittlewoodConst_le_flip_of_le`.
- `\label{interpol}`: `bilinAnisoENorm_le_rpow_mul_rpow`,
  `bilinAnisoENorm_le_rpow_mul_rpow_of_one_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory
open scoped BigOperators ENNReal NNReal ZeroAtInfty

namespace Papers.arxiv_2407_06804

/-! ### 1. Admissibility and Optimal Constants `anisoLittlewoodConst` -/

section AdmissibilityAndOptimalConst

variable (𝕜 : Type*) [RCLike 𝕜]

/-- A pair `(a, b)` of exponents is **admissible** with constant `L : ℝ≥0` over `𝕜` if every
continuous bilinear form `A : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜)` satisfies
`bilinAnisoENorm a b A ≤ (L : ℝ≥0∞) * ‖A‖ₑ`. -/
def IsAdmissibleAniso (a b : ℝ≥0∞) (L : ℝ≥0) : Prop :=
  ∀ A : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜), bilinAnisoENorm a b A ≤ (L : ℝ≥0∞) * ‖A‖ₑ

/-- The optimal anisotropic Littlewood constant `L_{a, b}^𝕜 ∈ [0, ∞]` for exponents `a, b`. -/
noncomputable def anisoLittlewoodConst (a b : ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (L : ℝ≥0) (_ : IsAdmissibleAniso 𝕜 a b L), (L : ℝ≥0∞)

variable {𝕜}

/-- Defining formula for `IsAdmissibleAniso`. -/
theorem isAdmissibleAniso_def (a b : ℝ≥0∞) (L : ℝ≥0) :
    IsAdmissibleAniso 𝕜 a b L ↔
      ∀ A : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜), bilinAnisoENorm a b A ≤ (L : ℝ≥0∞) * ‖A‖ₑ :=
  Iff.rfl

/-- Equivalent `Iff` characterization of `IsAdmissibleAniso`. -/
theorem isAdmissibleAniso_iff (a b : ℝ≥0∞) (L : ℝ≥0) :
    IsAdmissibleAniso 𝕜 a b L ↔
      ∀ A : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜), bilinAnisoENorm a b A ≤ (L : ℝ≥0∞) * ‖A‖ₑ :=
  Iff.rfl

/-- Defining formula for `anisoLittlewoodConst`. -/
theorem anisoLittlewoodConst_def (a b : ℝ≥0∞) :
    anisoLittlewoodConst 𝕜 a b = ⨅ (L : ℝ≥0) (_ : IsAdmissibleAniso 𝕜 a b L), (L : ℝ≥0∞) := by
  rw [anisoLittlewoodConst]

/-- Application of an admissibility witness to any continuous bilinear form `A`. -/
theorem IsAdmissibleAniso.le_mul {a b : ℝ≥0∞} {L : ℝ≥0} (hL : IsAdmissibleAniso 𝕜 a b L)
    (A : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜)) :
    bilinAnisoENorm a b A ≤ (L : ℝ≥0∞) * ‖A‖ₑ :=
  hL A

/-- Enlarging an admissible constant preserves admissibility. -/
theorem IsAdmissibleAniso.mono_const {a b : ℝ≥0∞} {L L' : ℝ≥0}
    (hL : IsAdmissibleAniso 𝕜 a b L) (hLL' : L ≤ L') : IsAdmissibleAniso 𝕜 a b L' := fun A ↦
  (hL A).trans (mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.2 hLL') bot_le)

/-- Enlarging either exponent preserves admissibility with the same constant (`0 < a`, `0 < b`). -/
theorem IsAdmissibleAniso.mono_exponent {a a' b b' : ℝ≥0∞} {L : ℝ≥0}
    (hL : IsAdmissibleAniso 𝕜 a b L) (ha : 0 < a) (haa' : a ≤ a') (hb : 0 < b)
    (hbb' : b ≤ b') : IsAdmissibleAniso 𝕜 a' b' L := fun A ↦
  (bilinAnisoENorm_mono ha haa' hb hbb' A).trans (hL A)

/-- Upper bound `anisoLittlewoodConst 𝕜 a b ≤ L` from an admissibility witness `L`. -/
theorem anisoLittlewoodConst_le_of_isAdmissible {a b : ℝ≥0∞} {L : ℝ≥0}
    (h : IsAdmissibleAniso 𝕜 a b L) : anisoLittlewoodConst 𝕜 a b ≤ L :=
  iInf₂_le L h

/-- Any `L : ℝ≥0` strictly larger than `anisoLittlewoodConst 𝕜 a b` is admissible. -/
theorem isAdmissibleAniso_of_anisoLittlewoodConst_lt {a b : ℝ≥0∞} {L : ℝ≥0}
    (h : anisoLittlewoodConst 𝕜 a b < L) : IsAdmissibleAniso 𝕜 a b L := by
  rw [anisoLittlewoodConst_def, iInf_lt_iff] at h
  obtain ⟨L₀, hL₀⟩ := h
  rw [iInf_lt_iff] at hL₀
  obtain ⟨hL₀_adm, hL₀_lt⟩ := hL₀
  exact hL₀_adm.mono_const (ENNReal.coe_lt_coe.1 hL₀_lt).le

/-- Universal inequality `bilinAnisoENorm a b A ≤ anisoLittlewoodConst 𝕜 a b * ‖A‖ₑ` for all
`0 < a`, `0 < b`, and all continuous bilinear forms `A`. -/
theorem bilinAnisoENorm_le_anisoLittlewoodConst_mul {a b : ℝ≥0∞} (ha : 0 < a) (hb : 0 < b)
    (A : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜)) :
    bilinAnisoENorm a b A ≤ anisoLittlewoodConst 𝕜 a b * ‖A‖ₑ := by
  rcases eq_or_ne A 0 with rfl | hA
  · simp [bilinAnisoENorm_zero ha hb]
  · have hA_pos : 0 < ‖A‖ₑ := by rw [← ofReal_norm, ENNReal.ofReal_pos]; exact norm_pos_iff.2 hA
    have hA_top : ‖A‖ₑ ≠ ⊤ := eNorm_ne_top
    by_cases hadm : ∃ L : ℝ≥0, IsAdmissibleAniso 𝕜 a b L
    · rw [← ENNReal.div_le_iff hA_pos.ne' hA_top, anisoLittlewoodConst_def]
      refine le_iInf₂ fun L hL ↦ ?_
      rw [ENNReal.div_le_iff hA_pos.ne' hA_top]
      exact hL A
    · have htop : anisoLittlewoodConst 𝕜 a b = ⊤ := by
        rw [anisoLittlewoodConst_def]
        exact iInf_eq_top.2 fun L ↦ by
          simp [show ¬ IsAdmissibleAniso 𝕜 a b L from fun h ↦ hadm ⟨L, h⟩]
      rw [htop, ENNReal.top_mul hA_pos.ne']
      exact le_top

/-- When `anisoLittlewoodConst 𝕜 a b < ∞` (`0 < a`, `0 < b`), its `.toNNReal` is admissible. -/
theorem isAdmissibleAniso_toNNReal_of_ne_top {a b : ℝ≥0∞} (ha : 0 < a) (hb : 0 < b)
    (h : anisoLittlewoodConst 𝕜 a b ≠ ⊤) :
    IsAdmissibleAniso 𝕜 a b (anisoLittlewoodConst 𝕜 a b).toNNReal := fun A ↦ by
  rw [ENNReal.coe_toNNReal h]
  exact bilinAnisoENorm_le_anisoLittlewoodConst_mul ha hb A

/-- Monotonicity of `anisoLittlewoodConst` in the exponents: `0 < a ≤ a'` and `0 < b ≤ b'` imply
`anisoLittlewoodConst 𝕜 a' b' ≤ anisoLittlewoodConst 𝕜 a b`. -/
theorem anisoLittlewoodConst_mono {a a' b b' : ℝ≥0∞} (ha : 0 < a) (haa' : a ≤ a') (hb : 0 < b)
    (hbb' : b ≤ b') : anisoLittlewoodConst 𝕜 a' b' ≤ anisoLittlewoodConst 𝕜 a b :=
  le_iInf₂ fun _ hL ↦ anisoLittlewoodConst_le_of_isAdmissible (hL.mono_exponent ha haa' hb hbb')

end AdmissibilityAndOptimalConst

/-! ### 2. Mixed-Norm Minkowski Inequality and Transpose Form -/

section MinkowskiAndFlip

private lemma ofReal_sum_rpow_sum_rpow {E : Type*} [SeminormedAddCommGroup E]
    (u : ℕ → ℕ → E) (p q r : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (s t : Finset ℕ) :
    ENNReal.ofReal ((∑ k ∈ s, (∑ j ∈ t, ‖u k j‖ ^ p) ^ q) ^ r) =
      (∑ k ∈ s, (∑ j ∈ t, ‖u k j‖ₑ ^ p) ^ q) ^ r := by
  have h1 (k : ℕ) : 0 ≤ (∑ j ∈ t, ‖u k j‖ ^ p) ^ q :=
    Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _
  rw [← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun k _ ↦ h1 k) hr,
    ENNReal.ofReal_sum_of_nonneg fun k _ ↦ h1 k]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← ENNReal.ofReal_rpow_of_nonneg
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hq,
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp, ofReal_norm]

private lemma finset_rpow_sum_rpow_le_mixed {E : Type*} [SeminormedAddCommGroup E]
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (x : ℕ → ℕ → E) (K J : ℕ) :
    (∑ k ∈ Finset.range K, (∑ j ∈ Finset.range J, ‖x k j‖ₑ ^ a) ^ (b / a)) ^ (1 / b) ≤
      (∑ j ∈ Finset.range J, (∑ k ∈ Finset.range K, ‖x k j‖ₑ ^ b) ^ (a / b)) ^ (1 / a) := by
  have hb : 0 < b := ha.trans_le hab
  have hq : (1 : ℝ) ≤ b / a := (one_le_div ha).2 hab
  let c : ℕ → ℕ → ℝ := fun j k ↦ ‖x k j‖ ^ a
  have hc : ∀ j ∈ Finset.range J, ∀ k ∈ Finset.range K, 0 ≤ c j k :=
    fun _ _ _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hreal := Real.sum_rpow_sum_rpow_le_mixed (Finset.range J) (Finset.range K) c hc le_rfl hq
  have hlhs_nn : 0 ≤ (∑ k ∈ Finset.range K,
      (∑ j ∈ Finset.range J, c j k ^ (1 : ℝ)) ^ ((b / a) / 1)) ^ (1 / (b / a)) :=
    Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Real.rpow_nonneg (norm_nonneg _) _) _) _) _
  have hpow := Real.rpow_le_rpow hlhs_nn hreal (one_div_nonneg.2 ha.le)
  have hLHS : ((∑ k ∈ Finset.range K,
      (∑ j ∈ Finset.range J, c j k ^ (1 : ℝ)) ^ ((b / a) / 1)) ^ (1 / (b / a))) ^ (1 / a) =
      (∑ k ∈ Finset.range K, (∑ j ∈ Finset.range J, ‖x k j‖ ^ a) ^ (b / a)) ^ (1 / b) := by
    have hnn : 0 ≤ ∑ k ∈ Finset.range K, (∑ j ∈ Finset.range J, ‖x k j‖ ^ a) ^ (b / a) :=
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _
    have hsum : (∑ k ∈ Finset.range K, (∑ j ∈ Finset.range J, c j k ^ (1 : ℝ)) ^ ((b / a) / 1)) =
        ∑ k ∈ Finset.range K, (∑ j ∈ Finset.range J, ‖x k j‖ ^ a) ^ (b / a) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [div_one]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ Real.rpow_one (c j k)
    rw [hsum, ← Real.rpow_mul hnn]
    congr 1
    field_simp [ha.ne', hb.ne']
  have hRHS : ((∑ j ∈ Finset.range J,
      (∑ k ∈ Finset.range K, c j k ^ (b / a)) ^ (1 / (b / a))) ^ (1 / (1 : ℝ))) ^ (1 / a) =
      (∑ j ∈ Finset.range J, (∑ k ∈ Finset.range K, ‖x k j‖ ^ b) ^ (a / b)) ^ (1 / a) := by
    rw [div_one, Real.rpow_one]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_div_div]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [c]
    rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ ha.ne']
  rw [hLHS, hRHS] at hpow
  have hof := ENNReal.ofReal_le_ofReal hpow
  rwa [ofReal_sum_rpow_sum_rpow x a (b / a) (1 / b) ha.le (div_nonneg hb.le ha.le)
      (one_div_nonneg.2 hb.le),
    ofReal_sum_rpow_sum_rpow (fun j k ↦ x k j) b (a / b) (1 / a) hb.le
      (div_nonneg ha.le hb.le) (one_div_nonneg.2 ha.le)] at hof

/-- **Infinite mixed-norm Minkowski inequality.** For `0 < a ≤ b < ∞` and any double sequence
`x : ℕ → ℕ → E` in a seminormed abelian group,
`(∑' k, (∑' j, ‖x k j‖ₑ ^ a.toReal) ^ (b.toReal / a.toReal)) ^ (1 / b.toReal) ≤
(∑' j, (∑' k, ‖x k j‖ₑ ^ b.toReal) ^ (a.toReal / b.toReal)) ^ (1 / a.toReal)`. -/
theorem tsum_rpow_tsum_rpow_le_mixed {E : Type*} [SeminormedAddCommGroup E] {a b : ℝ≥0∞}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < ∞) (x : ℕ → ℕ → E) :
    (∑' k : ℕ, (∑' j : ℕ, ‖x k j‖ₑ ^ a.toReal) ^ (b.toReal / a.toReal)) ^ (1 / b.toReal) ≤
      (∑' j : ℕ, (∑' k : ℕ, ‖x k j‖ₑ ^ b.toReal) ^ (a.toReal / b.toReal)) ^ (1 / a.toReal) := by
  have ha_top : a ≠ ∞ := ne_top_of_le_ne_top hb.ne hab
  have ha_pos : 0 < a.toReal := ENNReal.toReal_pos ha.ne' ha_top
  have hb_pos : 0 < b.toReal := ENNReal.toReal_pos (ha.trans_le hab).ne' hb.ne
  have hab_real : a.toReal ≤ b.toReal := ENNReal.toReal_mono hb.ne hab
  have hfin_tsum (K J : ℕ) :
      (∑ k ∈ Finset.range K, (∑ j ∈ Finset.range J, ‖x k j‖ₑ ^ a.toReal) ^
        (b.toReal / a.toReal)) ^ (1 / b.toReal) ≤
        (∑' j : ℕ, (∑' k : ℕ, ‖x k j‖ₑ ^ b.toReal) ^ (a.toReal / b.toReal)) ^ (1 / a.toReal) := by
    refine (finset_rpow_sum_rpow_le_mixed ha_pos hab_real x K J).trans
      (ENNReal.rpow_le_rpow ?_ (one_div_nonneg.2 ha_pos.le))
    refine (sum_le_tsum (Finset.range J)).trans (tsum_le_tsum fun j ↦ ?_)
    exact ENNReal.rpow_le_rpow (sum_le_tsum (Finset.range K))
      (div_nonneg ha_pos.le hb_pos.le)
  have hJ (K : ℕ) :
      (∑ k ∈ Finset.range K, (∑' j : ℕ, ‖x k j‖ₑ ^ a.toReal) ^ (b.toReal / a.toReal)) ^
        (1 / b.toReal) ≤
        (∑' j : ℕ, (∑' k : ℕ, ‖x k j‖ₑ ^ b.toReal) ^ (a.toReal / b.toReal)) ^ (1 / a.toReal) := by
    have hinner (k : ℕ) :
        (∑' j : ℕ, ‖x k j‖ₑ ^ a.toReal) ^ (b.toReal / a.toReal) =
          ⨆ J : ℕ, (∑ j ∈ Finset.range J, ‖x k j‖ₑ ^ a.toReal) ^ (b.toReal / a.toReal) := by
      rw [ENNReal.tsum_eq_iSup_nat, ENNReal.iSup_rpow_of_pos (div_pos hb_pos ha_pos)]
    have hmono (k : ℕ) :
        Monotone (fun J : ℕ ↦
          (∑ j ∈ Finset.range J, ‖x k j‖ₑ ^ a.toReal) ^ (b.toReal / a.toReal)) :=
      fun _ _ h12 ↦ ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset (Finset.range_mono h12))
        (by positivity)
    simp_rw [hinner]
    rw [ENNReal.finsetSum_iSup_of_monotone hmono, ENNReal.iSup_rpow_of_pos (one_div_pos.2 hb_pos)]
    exact iSup_le (hfin_tsum K)
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.iSup_rpow_of_pos (one_div_pos.2 hb_pos)]
  exact iSup_le hJ

section Flip

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The transpose (flipped) continuous bilinear form `bilinFlip A x y = A y x`. -/
noncomputable def bilinFlip (A : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜)) :
    C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜) :=
  ContinuousLinearMap.flip A

/-- Unfolding formula for `bilinFlip`. -/
@[simp]
theorem bilinFlip_apply (A : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜)) (x y : C₀(ℕ, 𝕜)) :
    bilinFlip A x y = A y x := by
  rw [bilinFlip, ContinuousLinearMap.flip_apply]

/-- Applying `bilinFlip` twice recovers `A`. -/
@[simp]
theorem bilinFlip_bilinFlip (A : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜)) :
    bilinFlip (bilinFlip A) = A := by
  rw [bilinFlip, bilinFlip, ContinuousLinearMap.flip_flip]

/-- The transpose `bilinFlip A` has the exact same operator norm as `A`. -/
theorem norm_bilinFlip (A : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜)) : ‖bilinFlip A‖ = ‖A‖ := by
  rw [bilinFlip, ContinuousLinearMap.opNorm_flip]

/-- The transpose `bilinFlip A` has the exact same extended operator norm as `A`. -/
theorem enorm_bilinFlip (A : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜)) : ‖bilinFlip A‖ₑ = ‖A‖ₑ := by
  rw [bilinFlip, ContinuousLinearMap.opENorm_flip]

/-- Mixed-norm Minkowski transpose inequality for finite exponents (`0 < a ≤ b < ∞`):
`bilinAnisoENorm a b A ≤ bilinAnisoENorm b a (bilinFlip A)`. -/
theorem bilinAnisoENorm_le_bilinFlip {a b : ℝ≥0∞} (ha : 0 < a) (hab : a ≤ b) (hb : b < ∞)
    (A : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜)) :
    bilinAnisoENorm a b A ≤ bilinAnisoENorm b a (bilinFlip A) := by
  have ha_top : a ≠ ∞ := ne_top_of_le_ne_top hb.ne hab
  rw [bilinAnisoENorm_of_ne_top_ne_top ha_top hb.ne A,
    bilinAnisoENorm_of_ne_top_ne_top hb.ne ha_top (bilinFlip A)]
  simpa only [bilinFlip_apply] using
    tsum_rpow_tsum_rpow_le_mixed ha hab hb (fun k j ↦ A (basisVec 𝕜 k) (basisVec 𝕜 j))

/-- Mixed-norm transpose inequality at `b = ∞` (`0 < a < ∞`):
`bilinAnisoENorm a ∞ A ≤ bilinAnisoENorm ∞ a (bilinFlip A)`. -/
theorem bilinAnisoENorm_le_bilinFlip_top {a : ℝ≥0∞} (ha : 0 < a) (ha_top : a < ∞)
    (A : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜)) :
    bilinAnisoENorm a ∞ A ≤ bilinAnisoENorm ∞ a (bilinFlip A) := by
  have ha_pos : 0 < a.toReal := ENNReal.toReal_pos ha.ne' ha_top.ne
  rw [bilinAnisoENorm_top, bilinAnisoENorm_of_ne_top ∞ ha_top.ne]
  refine iSup_le fun k ↦ ?_
  rw [bilinRowENorm_of_ne_top ha_top.ne]
  refine ENNReal.rpow_le_rpow (tsum_le_tsum fun j ↦ ENNReal.rpow_le_rpow ?_ ha_pos.le)
    (one_div_nonneg.2 ha_pos.le)
  rw [bilinRowENorm_top]
  exact le_iSup_of_le k (by simp)

/-- Mixed-norm transpose inequality for all `0 < a ≤ b ≤ ∞`. -/
theorem bilinAnisoENorm_le_bilinFlip_of_le {a b : ℝ≥0∞} (ha : 0 < a) (hab : a ≤ b)
    (A : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜)) :
    bilinAnisoENorm a b A ≤ bilinAnisoENorm b a (bilinFlip A) := by
  rcases eq_or_lt_of_le (le_top : b ≤ ∞) with rfl | hb_top
  · rcases eq_or_lt_of_le (le_top : a ≤ ∞) with rfl | ha_top
    · simp only [bilinAnisoENorm_top_top, bilinFlip_apply]
      exact iSup_comm.le
    · exact bilinAnisoENorm_le_bilinFlip_top ha ha_top A
  · exact bilinAnisoENorm_le_bilinFlip ha hab hb_top A

/-- If `(b, a)` is admissible with constant `L` and `0 < a ≤ b`, then `(a, b)` is admissible
with the same constant `L`. -/
theorem isAdmissibleAniso_swap {a b : ℝ≥0∞} {L : ℝ≥0} (ha : 0 < a) (hab : a ≤ b)
    (h : IsAdmissibleAniso 𝕜 b a L) : IsAdmissibleAniso 𝕜 a b L := fun A ↦ by
  calc bilinAnisoENorm a b A
      ≤ bilinAnisoENorm b a (bilinFlip A) := bilinAnisoENorm_le_bilinFlip_of_le ha hab A
    _ ≤ (L : ℝ≥0∞) * ‖bilinFlip A‖ₑ := h (bilinFlip A)
    _ = (L : ℝ≥0∞) * ‖A‖ₑ := by rw [enorm_bilinFlip]

/-- Optimal-constant transpose inequality (`0 < a ≤ b < ∞`):
`anisoLittlewoodConst 𝕜 a b ≤ anisoLittlewoodConst 𝕜 b a`. -/
theorem anisoLittlewoodConst_le_flip {a b : ℝ≥0∞} (ha : 0 < a) (hab : a ≤ b) (_hb : b < ∞) :
    anisoLittlewoodConst 𝕜 a b ≤ anisoLittlewoodConst 𝕜 b a :=
  le_iInf₂ fun _ hL ↦ anisoLittlewoodConst_le_of_isAdmissible (isAdmissibleAniso_swap ha hab hL)

/-- Optimal-constant transpose inequality for all `0 < a ≤ b ≤ ∞`. -/
theorem anisoLittlewoodConst_le_flip_of_le {a b : ℝ≥0∞} (ha : 0 < a) (hab : a ≤ b) :
    anisoLittlewoodConst 𝕜 a b ≤ anisoLittlewoodConst 𝕜 b a :=
  le_iInf₂ fun _ hL ↦ anisoLittlewoodConst_le_of_isAdmissible (isAdmissibleAniso_swap ha hab hL)

end Flip

end MinkowskiAndFlip

/-! ### 3. Mixed-Norm Interpolation -/

section Interpolation

/-- On `(ℕ, Measure.count)`, `seqTSumENorm p f` coincides with `eLpNorm f p Measure.count` for
all `0 < p ≤ ∞`. -/
theorem seqTSumENorm_eq_eLpNorm_count {p : ℝ≥0∞} (hp : 0 < p) (f : ℕ → ℝ≥0∞) :
    seqTSumENorm p f = eLpNorm f p Measure.count := by
  have hf : AEStronglyMeasurable f Measure.count :=
    (Measurable.of_discrete (f := f)).aestronglyMeasurable
  rcases eq_or_ne p ∞ with rfl | hp_top
  · simp [seqTSumENorm_top, eLpNorm_exponent_top hf, eLpNormEssSup_count]
  · rw [seqTSumENorm_of_ne_top hp_top, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp.ne' hp_top hf]
    simp_rw [eNorm_eq_self, lintegral_count]

/-- On `ℕ × ℕ` with counting measure `Measure.count`, `bilinAnisoENorm a b A` equals the mixed
`eProdLpNorm` of `fun p ↦ ‖A (basisVec 𝕜 p.1) (basisVec 𝕜 p.2)‖ₑ` with exponents `(b, a)`. -/
theorem bilinAnisoENorm_eq_eProdLpNorm_count {𝕜 : Type*} [RCLike 𝕜] {a b : ℝ≥0∞} (ha : 0 < a)
    (hb : 0 < b) (A : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜)) :
    bilinAnisoENorm a b A =
      eProdLpNorm (fun p : ℕ × ℕ ↦ ‖A (basisVec 𝕜 p.1) (basisVec 𝕜 p.2)‖ₑ) b a
        Measure.count Measure.count := by
  rw [bilinAnisoENorm_eq_seqTSumENorm, seqTSumENorm_eq_eLpNorm_count hb, eProdLpNorm_def]
  congr 1 with k
  rw [bilinRowENorm_eq_seqTSumENorm]
  exact seqTSumENorm_eq_eLpNorm_count ha _

/-- **Anisotropic mixed-norm interpolation** (Proposition `\ref{interpol}`, extended-real form):
for `0 < a₀, a₁, b₀, b₁, a, b ≤ ∞`, `θ ∈ [0, 1]`, and reciprocal identities
`a⁻¹ = ENNReal.ofReal θ * a₀⁻¹ + ENNReal.ofReal (1 - θ) * a₁⁻¹` and
`b⁻¹ = ENNReal.ofReal θ * b₀⁻¹ + ENNReal.ofReal (1 - θ) * b₁⁻¹`,
`bilinAnisoENorm a b A ≤ bilinAnisoENorm a₀ b₀ A ^ θ * bilinAnisoENorm a₁ b₁ A ^ (1 - θ)`. -/
theorem bilinAnisoENorm_le_rpow_mul_rpow {𝕜 : Type*} [RCLike 𝕜]
    {a₀ a₁ b₀ b₁ a b : ℝ≥0∞} (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (hb₀ : 0 < b₀) (hb₁ : 0 < b₁)
    (ha : 0 < a) (hb : 0 < b) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (ha_eq : a⁻¹ = ENNReal.ofReal θ * a₀⁻¹ + ENNReal.ofReal (1 - θ) * a₁⁻¹)
    (hb_eq : b⁻¹ = ENNReal.ofReal θ * b₀⁻¹ + ENNReal.ofReal (1 - θ) * b₁⁻¹)
    (A : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜)) :
    bilinAnisoENorm a b A ≤
      bilinAnisoENorm a₀ b₀ A ^ θ * bilinAnisoENorm a₁ b₁ A ^ (1 - θ) := by
  have hθ' : 1 - θ ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 hθ.2, sub_le_self 1 hθ.1⟩
  have hsub : 1 - (1 - θ) = θ := by ring
  let M : ℕ × ℕ → ℝ≥0∞ := fun p ↦ ‖A (basisVec 𝕜 p.1) (basisVec 𝕜 p.2)‖ₑ
  have hM : AEStronglyMeasurable M (Measure.count.prod Measure.count) :=
    (Measurable.of_discrete (f := M)).aestronglyMeasurable
  have hinterp := eProdLpNorm_le_eProdLpNorm_rpow_mul_eProdLpNorm_rpow (ν₁ := Measure.count)
    (ν₂ := Measure.count) (f := M) (q₀ := b₀) (q₁ := b₁) (q := b) (r₀ := a₀) (r₁ := a₁)
    (r := a) hθ' (by simpa [hsub] using hb_eq) (by simpa [hsub] using ha_eq) hM
  rw [hsub] at hinterp
  rwa [← bilinAnisoENorm_eq_eProdLpNorm_count ha hb A,
    ← bilinAnisoENorm_eq_eProdLpNorm_count ha₀ hb₀ A,
    ← bilinAnisoENorm_eq_eProdLpNorm_count ha₁ hb₁ A] at hinterp

/-- **Anisotropic mixed-norm interpolation** (Proposition `\ref{interpol}`, `[1, ∞]` reciprocal
form): if `a₀, a₁, b₀, b₁ ∈ [1, ∞]`, `θ ∈ (0, 1)`, and `a, b ∈ [1, ∞]` satisfy
`a⁻¹.toReal = θ * a₀⁻¹.toReal + (1 - θ) * a₁⁻¹.toReal` and
`b⁻¹.toReal = θ * b₀⁻¹.toReal + (1 - θ) * b₁⁻¹.toReal`, then
`bilinAnisoENorm a b A ≤ bilinAnisoENorm a₀ b₀ A ^ θ * bilinAnisoENorm a₁ b₁ A ^ (1 - θ)`. -/
theorem bilinAnisoENorm_le_rpow_mul_rpow_of_one_le {𝕜 : Type*} [RCLike 𝕜]
    {a₀ a₁ b₀ b₁ a b : ℝ≥0∞} (ha₀ : 1 ≤ a₀) (ha₁ : 1 ≤ a₁) (hb₀ : 1 ≤ b₀) (hb₁ : 1 ≤ b₁)
    (ha : 1 ≤ a) (hb : 1 ≤ b) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (ha_eq : a⁻¹.toReal = θ * a₀⁻¹.toReal + (1 - θ) * a₁⁻¹.toReal)
    (hb_eq : b⁻¹.toReal = θ * b₀⁻¹.toReal + (1 - θ) * b₁⁻¹.toReal)
    (A : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜)) :
    bilinAnisoENorm a b A ≤
      bilinAnisoENorm a₀ b₀ A ^ θ * bilinAnisoENorm a₁ b₁ A ^ (1 - θ) := by
  have hinv_eq {x₀ x₁ x : ℝ≥0∞} (hx₀ : 1 ≤ x₀) (hx₁ : 1 ≤ x₁) (hx : 1 ≤ x)
      (h : x⁻¹.toReal = θ * x₀⁻¹.toReal + (1 - θ) * x₁⁻¹.toReal) :
      x⁻¹ = ENNReal.ofReal θ * x₀⁻¹ + ENNReal.ofReal (1 - θ) * x₁⁻¹ := by
    have hne : ∀ {u : ℝ≥0∞}, 1 ≤ u → u⁻¹ ≠ ⊤ := fun hu ↦
      (ENNReal.inv_le_one.2 hu).trans_lt ENNReal.one_lt_top |>.ne
    rw [← ENNReal.ofReal_toReal (hne hx), ← ENNReal.ofReal_toReal (hne hx₀),
      ← ENNReal.ofReal_toReal (hne hx₁),
      ← ENNReal.ofReal_mul hθ.1.le, ← ENNReal.ofReal_mul (sub_nonneg.2 hθ.2.le),
      ← ENNReal.ofReal_add (mul_nonneg hθ.1.le ENNReal.toReal_nonneg)
        (mul_nonneg (sub_nonneg.2 hθ.2.le) ENNReal.toReal_nonneg), h]
  exact bilinAnisoENorm_le_rpow_mul_rpow (zero_lt_one.trans_le ha₀) (zero_lt_one.trans_le ha₁)
    (zero_lt_one.trans_le hb₀) (zero_lt_one.trans_le hb₁) (zero_lt_one.trans_le ha)
    (zero_lt_one.trans_le hb) ⟨hθ.1.le, hθ.2.le⟩
    (hinv_eq ha₀ ha₁ ha ha_eq) (hinv_eq hb₀ hb₁ hb hb_eq) A

end Interpolation

end Papers.arxiv_2407_06804

end
