module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Köhldorfer, Peter Balazs, "Wiener
   pairs of Banach algebras of operator-valued matrices", arXiv:2407.16416 (v3),
   https://arxiv.org/abs/2407.16416, DOI: https://doi.org/10.1016/j.jmaa.2025.129525. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_16416.Errata

import Mathlib.Basic.Real.Basic

/-!
# Counterexamples for Involution and Operator-Norm Discrepancies in arXiv:2407.16416

Constructs compiling counterexamples on genuine, non-degenerate carriers satisfying all
standing assumptions of Köhldorfer and Balazs, *Wiener pairs of Banach algebras of operator-valued
matrices* (`arXiv:2407.16416`), demonstrating why the left-regular operator norms
`jaffardOpNorm` and `eqnorm` do not preserve the
`⋆`-involution isometrically and why the un-rotated commutator `[M_j, A]` picks up a `-1` sign
under involution (`main.tex` line 943).

## Main declarations

* `erratum_eqnorm_jaffardOpNorm_not_star_isometry`: exhibits `A ∈ J_2(ℕ; ℂ)` with
  `jaffardOpNorm hv2 A ≥ 2` while `jaffardOpNorm hv2 (star A) ≤ 1`.
* `erratum_realCommutator_star_sign`: exhibits `a, b ∈ S_{ν_1}^1(ℕ; ℂ)` where `b` is the
  un-rotated commutator `[M_0, a]` and `star b = -[M_0, star a] ≠ [M_0, star a]`.
* `erratum_eqnorm_anisotropic_not_star_isometry`: exhibits `A ∈ D(δ^{![5]})` over `S_{ν_1}^1(ℕ; ℂ)`
  with `eqnorm 𝒜 ![5] (star A) ≤ 12 < 189 / 12 ≤ eqnorm 𝒜 ![5] A`.
-/

public section

noncomputable section

open Filter Topology PaperLib
open scoped ENNReal NNReal BigOperators InnerProductSpace

namespace Papers.arxiv_2407_16416

section Erratum4

private def scalar1CLM (c : ℂ) : ℂ →L[ℂ] ℂ := c • ContinuousLinearMap.id ℂ ℂ

private lemma scalar1CLM_norm (c : ℂ) : ‖scalar1CLM c‖ = ‖c‖ := by
  simp [scalar1CLM, norm_smul, ContinuousLinearMap.norm_id]

private lemma scalar1CLM_comp (c d : ℂ) : scalar1CLM c ∘L scalar1CLM d = scalar1CLM (c * d) := by
  ext1; simp [scalar1CLM, mul_smul, mul_comm]

private lemma scalar1CLM_adjoint (c : ℂ) :
    (scalar1CLM c).adjoint = scalar1CLM (starRingEnd ℂ c) := by
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_right ℂ fun w ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp [scalar1CLM]; ring

private def basisMat (m₀ n₀ : erratumIndexNat) (c : ℂ) : OpMatrix erratumIndexNat ℂ :=
  fun k l ↦ if k = m₀ ∧ l = n₀ then scalar1CLM c else 0

private lemma basisMat_norm (m₀ n₀ : erratumIndexNat) (c : ℂ) (k l : erratumIndexNat) :
    ‖basisMat m₀ n₀ c k l‖ = if k = m₀ ∧ l = n₀ then ‖c‖ else 0 := by
  by_cases h : k = m₀ ∧ l = n₀ <;> simp [basisMat, h, scalar1CLM_norm]

private lemma nat01_ne : natPt 0 ≠ natPt 1 := fun h ↦ by have := natPt_injective h; omega

/-! ### Part 4(a): Non-isometric involution for `jaffardOpNorm` -/

private def jaffardA_mat : OpMatrix erratumIndexNat ℂ :=
  fun k l ↦
    if k = natPt 0 ∧ l = natPt 0 then scalar1CLM 1
    else if k = natPt 0 ∧ l = natPt 1 then scalar1CLM (1 / 4)
    else 0

private def jaffardB_mat : OpMatrix erratumIndexNat ℂ :=
  fun k l ↦
    if k = natPt 0 ∧ l = natPt 1 then scalar1CLM (1 / 4)
    else if k = natPt 1 ∧ l = natPt 1 then scalar1CLM 1
    else 0

private lemma jaffardA_enorm :
    jaffardENorm (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin 1)) 2)
      erratumIndexNat jaffardA_mat = 1 := by
  rw [jaffardENorm_def]
  refine le_antisymm (iSup₂_le fun k l ↦ ?_) ?_
  · dsimp only [jaffardA_mat]
    split_ifs with h00 h01
    · rcases h00 with ⟨rfl, rfl⟩
      rw [WeightSpace.polyWeight_apply, natPt_sub_norm_eq, sub_self, abs_zero, add_zero,
        Real.one_rpow, scalar1CLM_norm]
      norm_num
    · rcases h01 with ⟨rfl, rfl⟩
      rw [WeightSpace.polyWeight_apply, natPt_sub_norm_eq, scalar1CLM_norm]
      norm_num [abs_of_nonpos]
    · simp
  · calc (1 : ℝ≥0∞)
        = ENNReal.ofReal (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin 1)) 2
            ((natPt 0).1 - (natPt 0).1) * ‖jaffardA_mat (natPt 0) (natPt 0)‖) := by
            simp [jaffardA_mat, WeightSpace.polyWeight_apply, scalar1CLM_norm]
      _ ≤ _ := le_iSup₂ (f := fun k l : erratumIndexNat ↦ ENNReal.ofReal
          (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin 1)) 2 (k.1 - l.1) *
            ‖jaffardA_mat k l‖)) (natPt 0) (natPt 0)

private lemma jaffardB_enorm :
    jaffardENorm (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin 1)) 2)
      erratumIndexNat jaffardB_mat = 1 := by
  rw [jaffardENorm_def]
  refine le_antisymm (iSup₂_le fun k l ↦ ?_) ?_
  · dsimp only [jaffardB_mat]
    split_ifs with h01 h11
    · rcases h01 with ⟨rfl, rfl⟩
      rw [WeightSpace.polyWeight_apply, natPt_sub_norm_eq, scalar1CLM_norm]
      norm_num [abs_of_nonpos]
    · rcases h11 with ⟨rfl, rfl⟩
      rw [WeightSpace.polyWeight_apply, natPt_sub_norm_eq, sub_self, abs_zero, add_zero,
        Real.one_rpow, scalar1CLM_norm]
      norm_num
    · simp
  · calc (1 : ℝ≥0∞)
        = ENNReal.ofReal (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin 1)) 2
            ((natPt 1).1 - (natPt 1).1) * ‖jaffardB_mat (natPt 1) (natPt 1)‖) := by
            simp [jaffardB_mat, nat01_ne.symm, WeightSpace.polyWeight_apply, scalar1CLM_norm]
      _ ≤ _ := le_iSup₂ (f := fun k l : erratumIndexNat ↦ ENNReal.ofReal
          (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin 1)) 2 (k.1 - l.1) *
            ‖jaffardB_mat k l‖)) (natPt 1) (natPt 1)

/-- **Counterexample to isometric involution of `jaffardOpNorm` (`\label{generalvnorm}`,
`main.tex:705-707`)**: on `erratumIndexNat ⊆ ℝ¹` with `s = 2` and `H = ℂ`, there exist a
subconvolutivity bound `hv2` and a finite-rank matrix `A ∈ J_2(erratumIndexNat; ℂ)` satisfying
`jaffardOpNorm hv2 (star A) ≤ 1 < 2 ≤ jaffardOpNorm hv2 A`. -/
theorem erratum_eqnorm_jaffardOpNorm_not_star_isometry :
    let ν := WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin 1)) 2
    let _ : Fact (∀ x, 0 < ν x) := ⟨WeightSpace.isPosWeight_polyWeight 2⟩
    let _ : Fact (WeightSpace.IsSymmWeight ν) := ⟨WeightSpace.isSymmWeight_polyWeight 2⟩
    ∃ (C : ℝ) (hv2 : JaffardMatrix.IsSubconvolutive ν erratumIndexNat C)
      (A : JaffardMatrix ν erratumIndexNat ℂ),
      JaffardMatrix.jaffardOpNorm hv2 (star A) ≤ 1 ∧
      2 ≤ JaffardMatrix.jaffardOpNorm hv2 A := by
  intro ν _ _
  obtain ⟨_, _, C, _, hv2⟩ := JaffardMatrix.polyWeight_satisfies_v1_v2
    erratumIndexNat_isRelativelySeparated (by norm_num : ((1 : ℕ) : ℝ) < 2)
  let A : JaffardMatrix ν erratumIndexNat ℂ :=
    JaffardMatrix.ofMatrix jaffardA_mat (by rw [jaffardA_enorm]; exact ENNReal.one_lt_top)
  let B : JaffardMatrix ν erratumIndexNat ℂ :=
    JaffardMatrix.ofMatrix jaffardB_mat (by rw [jaffardB_enorm]; exact ENNReal.one_lt_top)
  have hB_norm : ‖B‖ = 1 := by
    rw [JaffardMatrix.norm_def]
    change (jaffardENorm ν erratumIndexNat jaffardB_mat).toReal = 1
    rw [jaffardB_enorm]; norm_num
  have hAB_01 : JaffardMatrix.mulOfSubconv hv2 A B (natPt 0) (natPt 1) = scalar1CLM (1 / 2) := by
    rw [JaffardMatrix.mulOfSubconv_apply]
    have hsupport : ∀ n : erratumIndexNat, n ≠ natPt 0 → n ≠ natPt 1 →
        A (natPt 0) n ∘L B n (natPt 1) = 0 := by
      intro n hn0 hn1
      have hAn : A (natPt 0) n = 0 := by
        change jaffardA_mat (natPt 0) n = 0
        simp [jaffardA_mat, hn0, hn1]
      rw [hAn, ContinuousLinearMap.zero_comp]
    have hts : (∑' n : erratumIndexNat, A (natPt 0) n ∘L B n (natPt 1)) =
        ∑ n ∈ ({natPt 0, natPt 1} : Finset erratumIndexNat), A (natPt 0) n ∘L B n (natPt 1) :=
      tsum_eq_sum fun n hn ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        exact hsupport n hn.1 hn.2
    rw [hts, Finset.sum_pair nat01_ne]
    have h0 : A (natPt 0) (natPt 0) ∘L B (natPt 0) (natPt 1) = scalar1CLM (1 / 4) := by
      change jaffardA_mat (natPt 0) (natPt 0) ∘L jaffardB_mat (natPt 0) (natPt 1) = _
      simp [jaffardA_mat, jaffardB_mat, scalar1CLM_comp]
    have h1 : A (natPt 0) (natPt 1) ∘L B (natPt 1) (natPt 1) = scalar1CLM (1 / 4) := by
      change jaffardA_mat (natPt 0) (natPt 1) ∘L jaffardB_mat (natPt 1) (natPt 1) = _
      simp [jaffardA_mat, jaffardB_mat, nat01_ne.symm, scalar1CLM_comp]
    rw [h0, h1]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    change (1 / 4 : ℂ) • v + (1 / 4 : ℂ) • v = (1 / 2 : ℂ) • v
    rw [← add_smul]
    norm_num
  have hAB_ge2 : 2 ≤ ‖JaffardMatrix.mulOfSubconv hv2 A B‖ := by
    have hle := JaffardMatrix.weight_mul_norm_apply_le_norm (JaffardMatrix.mulOfSubconv hv2 A B)
      (natPt 0) (natPt 1)
    rw [hAB_01, WeightSpace.polyWeight_apply, natPt_sub_norm_eq, scalar1CLM_norm] at hle
    norm_num [abs_of_nonpos] at hle
    exact hle
  have hA_op : 2 ≤ JaffardMatrix.jaffardOpNorm hv2 A := by
    refine hAB_ge2.trans ?_
    rw [JaffardMatrix.jaffardOpNorm_def]
    have hbd : BddAbove {r : ℝ | ∃ D : JaffardMatrix ν erratumIndexNat ℂ,
        ‖D‖ = 1 ∧ r = ‖JaffardMatrix.mulOfSubconv hv2 A D‖} :=
      ⟨C * ‖A‖, fun _ ⟨D, hD, hr⟩ ↦ by
        rw [hr]
        calc ‖JaffardMatrix.mulOfSubconv hv2 A D‖
            ≤ C * ‖A‖ * ‖D‖ := JaffardMatrix.norm_mulOfSubconv_le hv2 A D
          _ = C * ‖A‖ := by rw [hD, mul_one]⟩
    exact le_csSup hbd ⟨B, hB_norm, rfl⟩
  have hstar_le1 : JaffardMatrix.jaffardOpNorm hv2 (star A) ≤ 1 := by
    rw [JaffardMatrix.jaffardOpNorm_def]
    refine Real.sSup_le (fun _ ⟨D, hD, hr⟩ ↦ ?_) zero_le_one
    rw [hr]
    refine JaffardMatrix.norm_le_of_jaffardENorm_le zero_le_one _ ?_
    rw [jaffardENorm_def]
    refine iSup₂_le fun k l ↦ ?_
    rw [ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_one.mpr ?_
    have hmul_eval : JaffardMatrix.mulOfSubconv hv2 (star A) D k l =
        (star A) k (natPt 0) ∘L D (natPt 0) l := by
      rw [JaffardMatrix.mulOfSubconv_apply]
      refine tsum_eq_single (natPt 0) fun n hn ↦ ?_
      have hSn : (star A) k n = 0 := by
        rw [JaffardMatrix.star_apply]
        change (jaffardA_mat n k).adjoint = 0
        have hnk : jaffardA_mat n k = 0 := by
          simp [jaffardA_mat, hn]
        rw [hnk, map_zero]
      rw [hSn, ContinuousLinearMap.zero_comp]
    have hDnorm : ∀ m : erratumIndexNat, ‖D (natPt 0) m‖ ≤ (ν ((natPt 0).1 - m.1))⁻¹ :=
      fun m ↦ by simpa only [hD, one_mul] using D.norm_entry_le (natPt 0) m
    have hDk_bound (m : erratumIndexNat) :
        ν (k.1 - m.1) * ‖(star A) k (natPt 0) ∘L D (natPt 0) m‖ ≤ 1 := by
      by_cases hk0 : k = natPt 0
      · subst hk0
        have hS0 : ‖(star A) (natPt 0) (natPt 0)‖ = 1 := by
          rw [JaffardMatrix.star_apply]
          change ‖(jaffardA_mat (natPt 0) (natPt 0)).adjoint‖ = 1
          rw [LinearIsometryEquiv.norm_map]
          simp [jaffardA_mat, scalar1CLM_norm]
        calc ν ((natPt 0).1 - m.1) * ‖(star A) (natPt 0) (natPt 0) ∘L D (natPt 0) m‖
            ≤ ν ((natPt 0).1 - m.1) * (1 * (ν ((natPt 0).1 - m.1))⁻¹) :=
              mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
                (by rw [hS0]; exact mul_le_mul_of_nonneg_left (hDnorm m) zero_le_one))
                (WeightSpace.isPosWeight_polyWeight 2 _).le
          _ = 1 := by
              rw [one_mul]
              exact mul_inv_cancel₀ (WeightSpace.isPosWeight_polyWeight 2 _).ne'
      · by_cases hk1 : k = natPt 1
        · subst hk1
          have hS1 : ‖(star A) (natPt 1) (natPt 0)‖ = 1 / 4 := by
            rw [JaffardMatrix.star_apply]
            change ‖(jaffardA_mat (natPt 0) (natPt 1)).adjoint‖ = 1 / 4
            rw [LinearIsometryEquiv.norm_map]
            simp [jaffardA_mat, nat01_ne.symm, scalar1CLM_norm]
          have hcomp := ContinuousLinearMap.opNorm_comp_le ((star A) (natPt 1) (natPt 0))
            (D (natPt 0) m)
          rw [hS1] at hcomp
          have htri : 1 + ‖(natPt 1).1 - m.1‖ ≤ 2 * (1 + ‖(natPt 0).1 - m.1‖) := by
            have hstep : ‖(natPt 1).1 - m.1‖ ≤ 1 + ‖(natPt 0).1 - m.1‖ := by
              have h01 : ‖(natPt 1).1 - (natPt 0).1‖ = 1 := by
                rw [natPt_sub_norm_eq]; norm_num
              calc ‖(natPt 1).1 - m.1‖
                  = ‖((natPt 1).1 - (natPt 0).1) + ((natPt 0).1 - m.1)‖ := by
                    rw [sub_add_sub_cancel]
                _ ≤ ‖(natPt 1).1 - (natPt 0).1‖ + ‖(natPt 0).1 - m.1‖ := norm_add_le _ _
                _ = 1 + ‖(natPt 0).1 - m.1‖ := by rw [h01]
            linarith [norm_nonneg ((natPt 0).1 - m.1)]
          have hnu : ν ((natPt 1).1 - m.1) ≤ 4 * ν ((natPt 0).1 - m.1) := by
            simp only [ν, WeightSpace.polyWeight_apply]
            have hsq := Real.rpow_le_rpow (by positivity) htri (by norm_num : (0 : ℝ) ≤ 2)
            rw [Real.mul_rpow (by norm_num) (by positivity)] at hsq
            norm_num at hsq ⊢
            exact hsq
          have hpos : 0 < ν ((natPt 0).1 - m.1) := WeightSpace.isPosWeight_polyWeight 2 _
          calc ν ((natPt 1).1 - m.1) * ‖(star A) (natPt 1) (natPt 0) ∘L D (natPt 0) m‖
              ≤ (4 * ν ((natPt 0).1 - m.1)) * ((1 / 4 : ℝ) * (ν ((natPt 0).1 - m.1))⁻¹) :=
                mul_le_mul hnu (hcomp.trans (mul_le_mul_of_nonneg_left (hDnorm m) (by norm_num)))
                  (norm_nonneg _) (by positivity)
            _ = 1 := by
                have hne := hpos.ne'
                field_simp [hne]
        · have hSk0 : (star A) k (natPt 0) = 0 := by
            rw [JaffardMatrix.star_apply]
            change (jaffardA_mat (natPt 0) k).adjoint = 0
            have h0k : jaffardA_mat (natPt 0) k = 0 := by
              simp [jaffardA_mat, hk0, hk1]
            rw [h0k, map_zero]
          rw [hSk0, ContinuousLinearMap.zero_comp, norm_zero, mul_zero]
          exact zero_le_one
    rw [JaffardMatrix.toMatrix_apply, hmul_eval]
    exact hDk_bound l
  exact ⟨C, hv2, A, hstar_le1, hA_op⟩

/-! ### Part 4(b)-(c): Un-rotated commutator involution sign and `eqnorm` asymmetry -/

private def s1E01_mat : OpMatrix erratumIndexNat ℂ := basisMat (natPt 0) (natPt 1) 1

private lemma s1E01_schurENorm :
    schurENorm (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin 1)) 1) 1
      erratumIndexNat s1E01_mat = 2 := by
  have hrow (k : erratumIndexNat) :
      (∑' l : erratumIndexNat, ENNReal.ofReal
        (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin 1)) 1 (k.1 - l.1) *
          ‖s1E01_mat k l‖)) = if k = natPt 0 then 2 else 0 := by
    by_cases hk : k = natPt 0
    · subst hk
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        tsum_eq_single (natPt 1) fun l hl ↦ by
          simp [s1E01_mat, basisMat_norm, hl]]
      simp [s1E01_mat, basisMat_norm, WeightSpace.polyWeight_apply, natPt_sub_norm_eq]
      norm_num
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk),
        tsum_eq_zero_iff.mpr fun l ↦ by
          simp [s1E01_mat, basisMat_norm, hk]]
  have hcol (l : erratumIndexNat) :
      (∑' k : erratumIndexNat, ENNReal.ofReal
        (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin 1)) 1 (k.1 - l.1) *
          ‖s1E01_mat k l‖)) = if l = natPt 1 then 2 else 0 := by
    by_cases hl : l = natPt 1
    · subst hl
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        tsum_eq_single (natPt 0) fun k hk ↦ by
          simp [s1E01_mat, basisMat_norm, hk]]
      simp [s1E01_mat, basisMat_norm, WeightSpace.polyWeight_apply, natPt_sub_norm_eq]
      norm_num
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hl),
        tsum_eq_zero_iff.mpr fun k ↦ by
          simp [s1E01_mat, basisMat_norm, hl]]
  rw [schurENorm_def, schurRowENorm_one, schurColENorm_one]
  have hr : (⨆ k : erratumIndexNat, ∑' l : erratumIndexNat, ENNReal.ofReal
      (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin 1)) 1 (k.1 - l.1) *
        ‖s1E01_mat k l‖)) = 2 := by
    refine le_antisymm (iSup_le fun k ↦ by rw [hrow]; split_ifs <;> simp) ?_
    calc (2 : ℝ≥0∞) = if natPt 0 = natPt 0 then 2 else 0 := by simp
      _ = ∑' l, ENNReal.ofReal (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin 1)) 1
            ((natPt 0).1 - l.1) * ‖s1E01_mat (natPt 0) l‖) := (hrow (natPt 0)).symm
      _ ≤ _ := le_iSup (fun k ↦ ∑' l, ENNReal.ofReal (WeightSpace.polyWeight
          (E := EuclideanSpace ℝ (Fin 1)) 1 (k.1 - l.1) * ‖s1E01_mat k l‖)) (natPt 0)
  have hc : (⨆ l : erratumIndexNat, ∑' k : erratumIndexNat, ENNReal.ofReal
      (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin 1)) 1 (k.1 - l.1) *
        ‖s1E01_mat k l‖)) = 2 := by
    refine le_antisymm (iSup_le fun l ↦ by rw [hcol]; split_ifs <;> simp) ?_
    calc (2 : ℝ≥0∞) = if natPt 1 = natPt 1 then 2 else 0 := by simp
      _ = ∑' k, ENNReal.ofReal (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin 1)) 1
            (k.1 - (natPt 1).1) * ‖s1E01_mat k (natPt 1)‖) := (hcol (natPt 1)).symm
      _ ≤ _ := le_iSup (fun l ↦ ∑' k, ENNReal.ofReal (WeightSpace.polyWeight
          (E := EuclideanSpace ℝ (Fin 1)) 1 (k.1 - l.1) * ‖s1E01_mat k l‖)) (natPt 1)
  rw [hr, hc, max_self]

/-- **Counterexample to real-commutator involution (`main.tex` line 943)**: on
`erratumIndexNat ⊆ ℝ¹` with `ν = polyWeight 1` and `H = ℂ`, `A = E_{0,1}` lies in the domain of
the coordinate commutator `[M_0, -]` with real commutator `b = -E_{0,1}`, and `star b = E_{1,0}`
equals `-[M_0, star A]` rather than `[M_0, star A]`. -/
theorem erratum_realCommutator_star_sign :
    let ν := WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin 1)) 1
    let hν : WeightSpace.IsAdmissibleWeight ν :=
      WeightSpace.isAdmissibleWeight_polyWeight zero_le_one
    let _ : Fact (∀ x, 0 < ν x) := ⟨hν.isPosWeight⟩
    let _ : Fact (WeightSpace.IsSubmultWeight ν) := ⟨hν.isSubmultWeight⟩
    let _ : Fact (WeightSpace.IsSymmWeight ν) := ⟨hν.isSymmWeight⟩
    let 𝒜 : SolidMatrixAlgebra erratumIndexNat ℂ :=
      SchurMatrix.solidMatrixAlgebra (ν := ν) (X := erratumIndexNat) (H := ℂ)
    ∃ a b : 𝒜.Carrier,
      (∀ k l : erratumIndexNat, 𝒜.mat b k l = ((k.1 0 - l.1 0 : ℝ) : ℂ) • 𝒜.mat a k l) ∧
      (𝒜.mat (star b) (natPt 1) (natPt 0) =
        -(((natPt 1).1 0 - (natPt 0).1 0 : ℝ) : ℂ) • 𝒜.mat (star a) (natPt 1) (natPt 0)) ∧
      𝒜.mat (star b) (natPt 1) (natPt 0) ≠
        (((natPt 1).1 0 - (natPt 0).1 0 : ℝ) : ℂ) • 𝒜.mat (star a) (natPt 1) (natPt 0) := by
  intro ν hν _ _ _ 𝒜
  let A_s : SchurMatrix ν 1 erratumIndexNat ℂ :=
    SchurMatrix.ofMatrix s1E01_mat (by rw [s1E01_schurENorm]; exact ENNReal.ofNat_lt_top)
  let hToOp := SchurMatrix.toOpStarAlgHom (d := 1) (ν := ν) (X := erratumIndexNat) (H := ℂ)
  obtain ⟨a, ha_op⟩ :=
    (𝒜.mem_toStarSubalgebra_iff (hToOp A_s)).mp
      ((SchurMatrix.solidMatrixAlgebra_mem_iff _).mpr
        (by dsimp only [hToOp]
            rw [SchurMatrix.toOpStarAlgHom_apply, SchurMatrix.opMatrix_toOpCLM]
            exact A_s.schurENorm_lt_top))
  let b : 𝒜.Carrier := -a
  have hmatA (k l : erratumIndexNat) : 𝒜.mat a k l = s1E01_mat k l := by
    rw [𝒜.mat_apply, ha_op]
    dsimp only [hToOp]
    rw [SchurMatrix.toOpStarAlgHom_apply, SchurMatrix.opMatrix_toOpCLM_apply]
    rfl
  have hmatB (k l : erratumIndexNat) : 𝒜.mat b k l = -s1E01_mat k l := by
    rw [𝒜.mat_neg, hmatA]
  have hcomm : ∀ k l : erratumIndexNat, 𝒜.mat b k l = ((k.1 0 - l.1 0 : ℝ) : ℂ) • 𝒜.mat a k l := by
    intro k l
    rw [hmatB, hmatA]
    by_cases hkl : k = natPt 0 ∧ l = natPt 1
    · rcases hkl with ⟨rfl, rfl⟩
      rw [natPt_coord0, natPt_coord0]
      simp [s1E01_mat, basisMat]
    · simp [s1E01_mat, basisMat, hkl]
  have hneg := realCommutator_star_eq_neg 𝒜 0 hcomm (natPt 1) (natPt 0)
  refine ⟨a, b, hcomm, by simpa only [neg_smul] using hneg, ?_⟩
  rw [hneg]
  have hAstar : 𝒜.mat (star a) (natPt 1) (natPt 0) = scalar1CLM 1 := by
    rw [𝒜.mat_star, hmatA]
    simp [s1E01_mat, basisMat, scalar1CLM_adjoint]
  rw [hAstar, natPt_coord0, natPt_coord0]
  intro heq
  have h1 := congrArg (fun T : ℂ →L[ℂ] ℂ ↦ T 1) heq
  simp [scalar1CLM] at h1
  norm_num at h1

private lemma schurENorm_basisMat (c : ℂ) (k₀ l₀ : erratumIndexNat) :
    schurENorm (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin 1)) 1) 1
      erratumIndexNat (basisMat k₀ l₀ c) =
      ENNReal.ofReal ((1 + ‖k₀.1 - l₀.1‖) * ‖c‖) := by
  have hrow (k : erratumIndexNat) :
      (∑' l : erratumIndexNat, ENNReal.ofReal
        (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin 1)) 1 (k.1 - l.1) *
          ‖basisMat k₀ l₀ c k l‖)) =
        if k = k₀ then ENNReal.ofReal ((1 + ‖k₀.1 - l₀.1‖) * ‖c‖) else 0 := by
    by_cases hk : k = k₀
    · subst hk
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        tsum_eq_single l₀ fun l hl ↦ by simp [basisMat_norm, hl]]
      simp [basisMat_norm, WeightSpace.polyWeight_apply]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk),
        tsum_eq_zero_iff.mpr fun l ↦ by simp [basisMat_norm, hk]]
  have hcol (l : erratumIndexNat) :
      (∑' k : erratumIndexNat, ENNReal.ofReal
        (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin 1)) 1 (k.1 - l.1) *
          ‖basisMat k₀ l₀ c k l‖)) =
        if l = l₀ then ENNReal.ofReal ((1 + ‖k₀.1 - l₀.1‖) * ‖c‖) else 0 := by
    by_cases hl : l = l₀
    · subst hl
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        tsum_eq_single k₀ fun k hk ↦ by simp [basisMat_norm, hk]]
      simp [basisMat_norm, WeightSpace.polyWeight_apply]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hl),
        tsum_eq_zero_iff.mpr fun k ↦ by simp [basisMat_norm, hl]]
  rw [schurENorm_def, schurRowENorm_one, schurColENorm_one]
  set v := ENNReal.ofReal ((1 + ‖k₀.1 - l₀.1‖) * ‖c‖)
  have hr : (⨆ k : erratumIndexNat, ∑' l : erratumIndexNat, ENNReal.ofReal
      (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin 1)) 1 (k.1 - l.1) *
        ‖basisMat k₀ l₀ c k l‖)) = v := by
    refine le_antisymm (iSup_le fun k ↦ by rw [hrow]; split_ifs <;> simp [v]) ?_
    calc v = if k₀ = k₀ then v else 0 := by simp
      _ = ∑' l, ENNReal.ofReal (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin 1)) 1
            (k₀.1 - l.1) * ‖basisMat k₀ l₀ c k₀ l‖) := (hrow k₀).symm
      _ ≤ _ := le_iSup (fun k ↦ ∑' l, ENNReal.ofReal (WeightSpace.polyWeight
          (E := EuclideanSpace ℝ (Fin 1)) 1 (k.1 - l.1) * ‖basisMat k₀ l₀ c k l‖)) k₀
  have hc : (⨆ l : erratumIndexNat, ∑' k : erratumIndexNat, ENNReal.ofReal
      (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin 1)) 1 (k.1 - l.1) *
        ‖basisMat k₀ l₀ c k l‖)) = v := by
    refine le_antisymm (iSup_le fun l ↦ by rw [hcol]; split_ifs <;> simp [v]) ?_
    calc v = if l₀ = l₀ then v else 0 := by simp
      _ = ∑' k, ENNReal.ofReal (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin 1)) 1
            (k.1 - l₀.1) * ‖basisMat k₀ l₀ c k l₀‖) := (hcol l₀).symm
      _ ≤ _ := le_iSup (fun l ↦ ∑' k, ENNReal.ofReal (WeightSpace.polyWeight
          (E := EuclideanSpace ℝ (Fin 1)) 1 (k.1 - l.1) * ‖basisMat k₀ l₀ c k l‖)) l₀
  rw [hr, hc, max_self]

private lemma prod_basisMat_carrier {ν : EuclideanSpace ℝ (Fin 1) → ℝ}
    [Fact (∀ x, 0 < ν x)] [Fact (WeightSpace.IsSubmultWeight ν)] [Fact (WeightSpace.IsSymmWeight ν)]
    (A B : (SchurMatrix.solidMatrixAlgebra (ν := ν) (X := erratumIndexNat) (H := ℂ)).Carrier)
    {k₀ m₀ l₀ : erratumIndexNat} {c₁ c₂ : ℂ}
    (hA : ∀ k l, (SchurMatrix.solidMatrixAlgebra (ν := ν) (X := erratumIndexNat) (H := ℂ)).mat A
      k l = basisMat k₀ m₀ c₁ k l)
    (hB : ∀ k l, (SchurMatrix.solidMatrixAlgebra (ν := ν) (X := erratumIndexNat) (H := ℂ)).mat B
      k l = basisMat m₀ l₀ c₂ k l) :
    ∀ k l, (SchurMatrix.solidMatrixAlgebra (ν := ν) (X := erratumIndexNat) (H := ℂ)).mat (A * B)
      k l = basisMat k₀ l₀ (c₁ * c₂) k l := by
  intro k l
  rw [SchurMatrix.solidMatrixAlgebra_mat_mul]
  have hsingle : (∑' n : erratumIndexNat,
      (SchurMatrix.solidMatrixAlgebra (ν := ν) (X := erratumIndexNat) (H := ℂ)).mat A k n ∘L
      (SchurMatrix.solidMatrixAlgebra (ν := ν) (X := erratumIndexNat) (H := ℂ)).mat B n l) =
      (SchurMatrix.solidMatrixAlgebra (ν := ν) (X := erratumIndexNat) (H := ℂ)).mat A k m₀ ∘L
      (SchurMatrix.solidMatrixAlgebra (ν := ν) (X := erratumIndexNat) (H := ℂ)).mat B m₀ l :=
    tsum_eq_single m₀ fun n hn ↦ by rw [hA k n]; simp [basisMat, hn]
  rw [hsingle, hA k m₀, hB m₀ l]
  by_cases hkl : k = k₀ ∧ l = l₀
  · simp [basisMat, hkl, scalar1CLM_comp]
  · rcases not_and_or.mp hkl with hk | hl
    · simp [basisMat, hk]
    · simp [basisMat, hl]

private lemma natPt_coord0_of_eq {l : erratumIndexNat} {n : ℕ} (hn : l = natPt n) :
    l.1 0 = (n : ℝ) := by
  subst hn; exact natPt_coord0 n

/-- **Counterexample to isometric involution of `eqnorm` (`\label{eqnorm}`, `main.tex:911-914`)**:
on `erratumIndexNat ⊆ ℝ¹` with `𝒜 = SchurMatrix.solidMatrixAlgebra (ν := polyWeight 1)` and
`α = ![5]`, the matrix `A = E_{0,1}` satisfies `eqnorm 𝒜 ![5] (star A) ≤ 12` while
`189 / 12 ≤ eqnorm 𝒜 ![5] A`. -/
theorem erratum_eqnorm_anisotropic_not_star_isometry :
    let ν := WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin 1)) 1
    let hν : WeightSpace.IsAdmissibleWeight ν :=
      WeightSpace.isAdmissibleWeight_polyWeight zero_le_one
    let _ : Fact (∀ x, 0 < ν x) := ⟨hν.isPosWeight⟩
    let _ : Fact (WeightSpace.IsSubmultWeight ν) := ⟨hν.isSubmultWeight⟩
    let _ : Fact (WeightSpace.IsSymmWeight ν) := ⟨hν.isSymmWeight⟩
    let 𝒜 : SolidMatrixAlgebra erratumIndexNat ℂ :=
      SchurMatrix.solidMatrixAlgebra (ν := ν) (X := erratumIndexNat) (H := ℂ)
    let α : Fin 1 → ℕ := ![5]
    ∃ A : AnisotropicCarrier 𝒜 α,
      eqnorm 𝒜 α (star A) ≤ 12 ∧ (189 / 12 : ℝ) ≤ eqnorm 𝒜 α A := by
  intro ν hν _ _ _ 𝒜 α
  have hexists (k₀ l₀ : erratumIndexNat) (c : ℂ) :
      ∃ w : 𝒜.Carrier, ∀ k l : erratumIndexNat, 𝒜.mat w k l = basisMat k₀ l₀ c k l :=
    SchurMatrix.solidMatrixAlgebra_exists_of_enorm (basisMat k₀ l₀ c)
      (by rw [schurENorm_basisMat]; exact ENNReal.ofReal_lt_top)
  let mkCarrier (k₀ l₀ : erratumIndexNat) (c : ℂ) : 𝒜.Carrier :=
    Classical.choose (hexists k₀ l₀ c)
  have hmkCarrier_mat (k₀ l₀ : erratumIndexNat) (c : ℂ) (k l : erratumIndexNat) :
      𝒜.mat (mkCarrier k₀ l₀ c) k l = basisMat k₀ l₀ c k l :=
    Classical.choose_spec (hexists k₀ l₀ c) k l
  have hnorm_basis (k₀ l₀ : erratumIndexNat) (c : ℂ) :
      ‖mkCarrier k₀ l₀ c‖ = (1 + ‖k₀.1 - l₀.1‖) * ‖c‖ := by
    rw [SchurMatrix.solidMatrixAlgebra_norm_eq (ν := ν) (X := erratumIndexNat) (H := ℂ)]
    have hmat_eq : 𝒜.mat (mkCarrier k₀ l₀ c) = basisMat k₀ l₀ c :=
      funext₂ (hmkCarrier_mat k₀ l₀ c)
    change (schurENorm ν 1 erratumIndexNat (𝒜.mat (mkCarrier k₀ l₀ c))).toReal = _
    rw [hmat_eq, schurENorm_basisMat, ENNReal.toReal_ofReal (by positivity)]
  have hmem_aniso (k₀ l₀ : erratumIndexNat) (c : ℂ) :
      mkCarrier k₀ l₀ c ∈ (coordDerivations 𝒜).domain α := by
    rw [mem_iterDomain_iff_anisoDecay]
    refine ⟨((anisoFactor α k₀ l₀ : ℝ) : ℂ) • mkCarrier k₀ l₀ c, fun k l ↦ ?_⟩
    rw [𝒜.mat_smul, hmkCarrier_mat]
    by_cases hkl : k = k₀ ∧ l = l₀
    · rcases hkl with ⟨rfl, rfl⟩
      simp [basisMat]
    · simp [basisMat, hkl]
  let mkAniso (k₀ l₀ : erratumIndexNat) (c : ℂ) : AnisotropicCarrier 𝒜 α :=
    ⟨mkCarrier k₀ l₀ c, hmem_aniso k₀ l₀ c⟩
  have hnorm_beta (k₀ l₀ : erratumIndexNat) (c : ℂ) (β : ↑(Finset.Iic α)) :
      ‖(coordDerivations 𝒜).apply β.1 ((mkAniso k₀ l₀ c).restrict (Finset.mem_Iic.mp β.2))‖ =
        |k₀.1 0 - l₀.1 0| ^ β.1 0 * (1 + ‖k₀.1 - l₀.1‖) * ‖c‖ := by
    let Dβ : 𝒜.Carrier :=
      (coordDerivations 𝒜).apply β.1 ((mkAniso k₀ l₀ c).restrict (Finset.mem_Iic.mp β.2))
    have hDβ_mat (k l : erratumIndexNat) :
        𝒜.mat Dβ k l = basisMat k₀ l₀ (multiDiffWeight β.1 k₀ l₀ * c) k l := by
      dsimp only [Dβ]
      rw [coordDerivations_apply_mat,
        StarAlgebra.CommutingClosedStarDerivations.IterDomain.val_restrict]
      change multiDiffWeight β.1 k l • 𝒜.mat (mkCarrier k₀ l₀ c) k l = _
      rw [hmkCarrier_mat]
      by_cases hkl : k = k₀ ∧ l = l₀
      · rcases hkl with ⟨rfl, rfl⟩
        simp [basisMat, scalar1CLM, smul_smul, mul_comm]
      · simp [basisMat, hkl]
    have hDβ_eq : Dβ = mkCarrier k₀ l₀ (multiDiffWeight β.1 k₀ l₀ * c) :=
      𝒜.ext fun k l ↦ by rw [hDβ_mat, hmkCarrier_mat]
    change ‖Dβ‖ = _
    rw [hDβ_eq, hnorm_basis, norm_mul, norm_multiDiffWeight, Finset.univ_unique,
      Fin.default_eq_zero, Finset.prod_singleton]
    ring
  let A : AnisotropicCarrier 𝒜 α := mkAniso (natPt 0) (natPt 1) 1
  let B : AnisotropicCarrier 𝒜 α := mkAniso (natPt 1) (natPt 2) (1 / 12)
  have hgraph_B : unweightedGraphNorm 𝒜 α B = 1 := by
    rw [unweightedGraphNorm_def]
    have hterm (β : ↑(Finset.Iic α)) :
        ‖(coordDerivations 𝒜).apply β.1 (B.restrict (Finset.mem_Iic.mp β.2))‖ = 1 / 6 := by
      rw [hnorm_beta (natPt 1) (natPt 2) (1 / 12) β, natPt_sub_norm_eq, natPt_coord0,
        natPt_coord0]
      norm_num [abs_of_nonpos]
    rw [Finset.sum_congr rfl fun β _ ↦ hterm β, Finset.sum_const, Finset.card_univ]
    have hcard : Fintype.card ↑(Finset.Iic α) = 6 := by
      rw [Fintype.card_coe]
      have hsub : Finset.Iic α = Finset.map ⟨fun m : ℕ ↦ ![m], fun a b h ↦ by
          simpa using congrFun h 0⟩ (Finset.range 6) := by
        ext γ
        simp only [Finset.mem_Iic, Finset.mem_map, Finset.mem_range]
        constructor
        · intro hγ
          refine ⟨γ 0, Nat.lt_succ_of_le (hγ 0), ?_⟩
          ext i; fin_cases i; rfl
        · rintro ⟨m, hm, rfl⟩ i
          fin_cases i; exact Nat.le_of_lt_succ hm
      rw [hsub, Finset.card_map, Finset.card_range]
    rw [hcard]; norm_num
  have hAB_eq : A * B = mkAniso (natPt 0) (natPt 2) (1 / 12) := by
    apply StarAlgebra.CommutingClosedStarDerivations.IterDomain.val_injective
    refine 𝒜.ext fun k l ↦ ?_
    change 𝒜.mat ((A : 𝒜.Carrier) * (B : 𝒜.Carrier)) k l =
      𝒜.mat (mkCarrier (natPt 0) (natPt 2) (1 / 12)) k l
    have h1 := prod_basisMat_carrier (mkCarrier (natPt 0) (natPt 1) 1)
      (mkCarrier (natPt 1) (natPt 2) (1 / 12)) (hmkCarrier_mat (natPt 0) (natPt 1) 1)
      (hmkCarrier_mat (natPt 1) (natPt 2) (1 / 12)) k l
    simpa only [one_mul, hmkCarrier_mat] using h1
  have hgraph_AB : unweightedGraphNorm 𝒜 α (A * B) = 189 / 12 := by
    rw [hAB_eq, unweightedGraphNorm_def]
    have hterm (β : ↑(Finset.Iic α)) :
        ‖(coordDerivations 𝒜).apply β.1
          ((mkAniso (natPt 0) (natPt 2) (1 / 12)).restrict (Finset.mem_Iic.mp β.2))‖ =
          3 * (2 : ℝ) ^ β.1 0 * (1 / 12) := by
      rw [hnorm_beta (natPt 0) (natPt 2) (1 / 12) β, natPt_sub_norm_eq, natPt_coord0,
        natPt_coord0]
      norm_num [abs_of_nonpos]; ring
    rw [Finset.sum_congr rfl fun β _ ↦ hterm β]
    let heqv : Fin 6 ≃ ↑(Finset.Iic α) :=
      { toFun := fun i ↦ ⟨![i.1], Finset.mem_Iic.mpr fun j ↦ by
          fin_cases j; exact Nat.le_of_lt_succ i.2⟩
        invFun := fun β ↦ ⟨β.1 0, Nat.lt_succ_of_le (Finset.mem_Iic.mp β.2 0)⟩
        left_inv := fun i ↦ by ext; rfl
        right_inv := fun β ↦ by ext j; fin_cases j; rfl }
    have hsum_eq : ∑ β : ↑(Finset.Iic α), (3 : ℝ) * (2 : ℝ) ^ β.1 0 * (1 / 12) =
        ∑ i : Fin 6, (3 : ℝ) * (2 : ℝ) ^ (i : ℕ) * (1 / 12) := by
      refine (Fintype.sum_equiv heqv (fun i ↦ (3 : ℝ) * (2 : ℝ) ^ (i : ℕ) * (1 / 12))
        (fun β ↦ (3 : ℝ) * (2 : ℝ) ^ β.1 0 * (1 / 12)) fun i ↦ rfl).symm
    rw [hsum_eq]
    norm_num [Fin.sum_univ_six]
  have hA_ge : (189 / 12 : ℝ) ≤ eqnorm 𝒜 α A := by
    rw [← hgraph_AB, eqnorm_def]
    have hbd : BddAbove {r : ℝ | ∃ y : AnisotropicCarrier 𝒜 α,
        unweightedGraphNorm 𝒜 α y = 1 ∧ r = unweightedGraphNorm 𝒜 α (A * y)} := by
      refine ⟨(∑ β : ↑(Finset.Iic α), (StarAlgebra.multiBinom α β.1 : ℝ)) * ‖A‖, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      calc unweightedGraphNorm 𝒜 α (A * y) ≤ ‖A * y‖ := unweightedGraphNorm_le_norm 𝒜 α _
        _ ≤ ‖A‖ * ‖y‖ := norm_mul_le A y
        _ ≤ ‖A‖ * ((∑ β : ↑(Finset.Iic α), (StarAlgebra.multiBinom α β.1 : ℝ)) *
              unweightedGraphNorm 𝒜 α y) :=
            mul_le_mul_of_nonneg_left (norm_le_const_mul_unweightedGraphNorm 𝒜 α y) (norm_nonneg A)
        _ = (∑ β : ↑(Finset.Iic α), (StarAlgebra.multiBinom α β.1 : ℝ)) * ‖A‖ := by
            rw [hy, mul_one, mul_comm]
    exact le_csSup hbd ⟨B, hgraph_B, rfl⟩
  have hstar_le : eqnorm 𝒜 α (star A) ≤ 12 := by
    rw [eqnorm_def]
    refine Real.sSup_le (fun _ ⟨Y, hY, hr⟩ ↦ ?_) (by norm_num)
    rw [hr, unweightedGraphNorm_def]
    have hY_sum : ∑ β : ↑(Finset.Iic α),
        ‖(coordDerivations 𝒜).apply β.1 (Y.restrict (Finset.mem_Iic.mp β.2))‖ = 1 := by
      rw [← hY, unweightedGraphNorm_def]
    have hY_norm_le : ∀ β : ↑(Finset.Iic α),
        ‖(coordDerivations 𝒜).apply β.1 (Y.restrict (Finset.mem_Iic.mp β.2))‖ ≤ 1 := fun β ↦ by
      rw [← hY_sum]
      exact Finset.single_le_sum (f := fun γ : ↑(Finset.Iic α) ↦
          ‖(coordDerivations 𝒜).apply γ.1 (Y.restrict (Finset.mem_Iic.mp γ.2))‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ β)
    have hY0_norm : ‖(Y : 𝒜.Carrier)‖ ≤ 1 := by
      have h0 := hY_norm_le ⟨0, Finset.mem_Iic.mpr bot_le⟩
      have hz0 : (coordDerivations 𝒜).apply (0 : Fin 1 → ℕ)
          (Y.restrict (Finset.mem_Iic.mp (Finset.mem_Iic.mpr bot_le))) = (Y : 𝒜.Carrier) := by
        rw [StarAlgebra.CommutingClosedStarDerivations.apply_zero,
          StarAlgebra.CommutingClosedStarDerivations.IterDomain.val_restrict]
      rwa [hz0] at h0
    have hY0_bd (m : erratumIndexNat) :
        ν ((natPt 0).1 - m.1) * ‖𝒜.mat (Y : 𝒜.Carrier) (natPt 0) m‖ ≤ ‖(Y : 𝒜.Carrier)‖ :=
      SchurMatrix.solidMatrixAlgebra_weight_mul_norm_le (ν := ν) (X := erratumIndexNat) (H := ℂ)
        (Y : 𝒜.Carrier) (natPt 0) m
    have hAstar_mat (k n : erratumIndexNat) :
        𝒜.mat (star (A : 𝒜.Carrier)) k n =
          if k = natPt 1 ∧ n = natPt 0 then scalar1CLM 1 else 0 := by
      rw [𝒜.mat_star]
      change (𝒜.mat (mkCarrier (natPt 0) (natPt 1) 1) n k).adjoint = _
      rw [hmkCarrier_mat]
      by_cases hkn : k = natPt 1 ∧ n = natPt 0
      · rcases hkn with ⟨rfl, rfl⟩
        simp [basisMat, scalar1CLM_adjoint]
      · have hnk : ¬ (n = natPt 0 ∧ k = natPt 1) := fun ⟨hn, hk⟩ ↦ hkn ⟨hk, hn⟩
        simp [basisMat, hnk, hkn]
    have hterm_bd (β : ↑(Finset.Iic α)) :
        ‖(coordDerivations 𝒜).apply β.1 ((star A * Y).restrict (Finset.mem_Iic.mp β.2))‖ ≤
          2 * ‖(Y : 𝒜.Carrier)‖ +
            ‖(coordDerivations 𝒜).apply β.1 (Y.restrict (Finset.mem_Iic.mp β.2))‖ := by
      let Z : 𝒜.Carrier :=
        (coordDerivations 𝒜).apply β.1 ((star A * Y).restrict (Finset.mem_Iic.mp β.2))
      let Yb : 𝒜.Carrier :=
        (coordDerivations 𝒜).apply β.1 (Y.restrict (Finset.mem_Iic.mp β.2))
      have hmat_entry (k l : erratumIndexNat) :
          𝒜.mat Z k l =
            if k = natPt 1 then
              multiDiffWeight β.1 (natPt 1) l •
                (scalar1CLM 1 ∘L 𝒜.mat (Y : 𝒜.Carrier) (natPt 0) l)
            else 0 := by
        dsimp only [Z]
        rw [coordDerivations_apply_mat,
          StarAlgebra.CommutingClosedStarDerivations.IterDomain.val_restrict]
        have hmul_entry : 𝒜.mat ((star A * Y : AnisotropicCarrier 𝒜 α) : 𝒜.Carrier) k l =
            ∑' n : erratumIndexNat,
              𝒜.mat (star (A : 𝒜.Carrier)) k n ∘L 𝒜.mat (Y : 𝒜.Carrier) n l :=
          SchurMatrix.solidMatrixAlgebra_mat_mul (ν := ν) (X := erratumIndexNat) (H := ℂ)
            (star (A : 𝒜.Carrier)) (Y : 𝒜.Carrier) k l
        have hsingle : (∑' n : erratumIndexNat,
            𝒜.mat (star (A : 𝒜.Carrier)) k n ∘L 𝒜.mat (Y : 𝒜.Carrier) n l) =
            if k = natPt 1 then
              scalar1CLM 1 ∘L 𝒜.mat (Y : 𝒜.Carrier) (natPt 0) l
            else 0 := by
          by_cases hk : k = natPt 1
          · subst hk
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
            refine (tsum_eq_single (natPt 0) fun n hn ↦ ?_).trans ?_
            · rw [hAstar_mat, ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hn),
                ContinuousLinearMap.zero_comp]
            · rw [hAstar_mat, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, rfl⟩ h)]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
            have hzero_term : ∀ n : erratumIndexNat,
                𝒜.mat (star (A : 𝒜.Carrier)) k n ∘L 𝒜.mat (Y : 𝒜.Carrier) n l = 0 := fun n ↦ by
              rw [hAstar_mat, ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hk),
                ContinuousLinearMap.zero_comp]
            simp_rw [hzero_term]
            exact tsum_zero
        rw [hmul_entry, hsingle]
        by_cases hk : k = natPt 1
        · subst hk; simp only [ite_true]
        · simp only [hk, ite_false, smul_zero]
      have h10 : ‖scalar1CLM 1‖ = 1 := by simp [scalar1CLM_norm]
      have hpt_bd (l : erratumIndexNat) :
          ν ((natPt 1).1 - l.1) * ‖𝒜.mat Z (natPt 1) l‖ ≤
            (if l = natPt 0 then 2 * ‖(Y : 𝒜.Carrier)‖ else 0) +
              ν ((natPt 0).1 - l.1) * ‖𝒜.mat Yb (natPt 0) l‖ := by
        rw [hmat_entry (natPt 1) l, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          norm_smul, norm_multiDiffWeight,
          Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton]
        have hcomp := (ContinuousLinearMap.opNorm_comp_le
          (scalar1CLM 1) (𝒜.mat (Y : 𝒜.Carrier) (natPt 0) l)).trans_eq (by rw [h10, one_mul])
        have hYb_eq : ‖𝒜.mat Yb (natPt 0) l‖ =
            |(natPt 0).1 0 - l.1 0| ^ β.1 0 * ‖𝒜.mat (Y : 𝒜.Carrier) (natPt 0) l‖ := by
          dsimp only [Yb]
          rw [coordDerivations_apply_mat,
            StarAlgebra.CommutingClosedStarDerivations.IterDomain.val_restrict,
            norm_smul, norm_multiDiffWeight, Finset.univ_unique, Fin.default_eq_zero,
            Finset.prod_singleton]
        obtain ⟨n, hl_eq⟩ := exists_natPt_eq l
        have hnu1 : ν ((natPt 1).1 - l.1) = 1 + |(1 : ℝ) - (n : ℝ)| := by
          subst hl_eq; simp [ν, WeightSpace.polyWeight_apply, natPt_sub_norm_eq]
        have hnu0 : ν ((natPt 0).1 - l.1) = 1 + |(0 : ℝ) - (n : ℝ)| := by
          subst hl_eq; simp [ν, WeightSpace.polyWeight_apply, natPt_sub_norm_eq]
        have hcoord0 : (natPt 0).1 0 - l.1 0 = -(n : ℝ) := by
          rw [natPt_coord0, natPt_coord0_of_eq hl_eq]; ring
        have hcoord1 : (natPt 1).1 0 - l.1 0 = 1 - (n : ℝ) := by
          rw [natPt_coord0, natPt_coord0_of_eq hl_eq]; push_cast; rfl
        rcases Nat.eq_zero_or_pos n with rfl | hn_pos
        · have hl0 : l = natPt 0 := hl_eq
          subst hl0
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hnu1, hcoord1, hYb_eq, hnu0, hcoord0]
          simp only [Nat.cast_zero, sub_zero, abs_one, one_pow, abs_zero, add_zero, neg_zero]
          have hY00 : ν ((natPt 0).1 - (natPt 0).1) * ‖𝒜.mat (Y : 𝒜.Carrier) (natPt 0) (natPt 0)‖ ≤
              ‖(Y : 𝒜.Carrier)‖ := hY0_bd (natPt 0)
          have hnu00 : ν ((natPt 0).1 - (natPt 0).1) = 1 := by
            simp [ν, WeightSpace.polyWeight_apply]
          rw [hnu00, one_mul] at hY00
          have h2 : 2 * ‖scalar1CLM 1 ∘L 𝒜.mat (Y : 𝒜.Carrier) (natPt 0) (natPt 0)‖ ≤
              2 * ‖(Y : 𝒜.Carrier)‖ :=
            mul_le_mul_of_nonneg_left (hcomp.trans hY00) (by norm_num)
          have hnn : 0 ≤ (0 : ℝ) ^ β.1 0 * ‖𝒜.mat (Y : 𝒜.Carrier) (natPt 0) (natPt 0)‖ :=
            by positivity
          nlinarith
        · have hl0 : l ≠ natPt 0 := fun h ↦ by
            have := natPt_injective (hl_eq.symm.trans h); omega
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hl0), zero_add, hnu1, hcoord1, hYb_eq, hnu0,
            hcoord0]
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
          have habs1 : |(1 : ℝ) - (n : ℝ)| = (n : ℝ) - 1 := by
            rw [abs_of_nonpos (by linarith)]; ring
          have habs0 : |(0 : ℝ) - (n : ℝ)| = (n : ℝ) := by
            rw [zero_sub, abs_neg, abs_of_nonneg (by positivity)]
          have habs_neg : |-(n : ℝ)| = (n : ℝ) := by
            rw [abs_neg, abs_of_nonneg (by positivity)]
          rw [habs1, habs0, habs_neg]
          have hpow : ((n : ℝ) - 1) ^ β.1 0 ≤ (n : ℝ) ^ β.1 0 :=
            pow_le_pow_left₀ (by linarith) (by linarith) _
          have hmono : (1 + ((n : ℝ) - 1)) * ((n : ℝ) - 1) ^ β.1 0 ≤
              (1 + (n : ℝ)) * (n : ℝ) ^ β.1 0 :=
            mul_le_mul (by linarith) hpow (by positivity) (by linarith)
          calc (1 + ((n : ℝ) - 1)) * (((n : ℝ) - 1) ^ β.1 0 *
                ‖scalar1CLM 1 ∘L 𝒜.mat (Y : 𝒜.Carrier) (natPt 0) l‖)
              = ((1 + ((n : ℝ) - 1)) * ((n : ℝ) - 1) ^ β.1 0) *
                  ‖scalar1CLM 1 ∘L 𝒜.mat (Y : 𝒜.Carrier) (natPt 0) l‖ := by ring
            _ ≤ ((1 + (n : ℝ)) * (n : ℝ) ^ β.1 0) * ‖𝒜.mat (Y : 𝒜.Carrier) (natPt 0) l‖ :=
                mul_le_mul hmono hcomp (norm_nonneg _) (by positivity)
            _ = (1 + (n : ℝ)) * ((n : ℝ) ^ β.1 0 * ‖𝒜.mat (Y : 𝒜.Carrier) (natPt 0) l‖) := by ring
      have hZ_schur : schurENorm ν 1 erratumIndexNat (𝒜.mat Z) ≤
          ENNReal.ofReal (2 * ‖(Y : 𝒜.Carrier)‖ + ‖Yb‖) := by
        have hY_sum_row : Summable (fun l : erratumIndexNat ↦ ν ((natPt 0).1 - l.1) *
            ‖𝒜.mat Yb (natPt 0) l‖) :=
          SchurMatrix.solidMatrixAlgebra_summable_row_norm (ν := ν) (X := erratumIndexNat)
            (H := ℂ) Yb (natPt 0)
        have hY_tsum : ∑' l : erratumIndexNat, ν ((natPt 0).1 - l.1) *
            ‖𝒜.mat Yb (natPt 0) l‖ ≤ ‖Yb‖ :=
          SchurMatrix.solidMatrixAlgebra_tsum_row_norm_le (ν := ν) (X := erratumIndexNat)
            (H := ℂ) Yb (natPt 0)
        have hrow1_bd : (∑' l : erratumIndexNat,
            ENNReal.ofReal (ν ((natPt 1).1 - l.1) * ‖𝒜.mat Z (natPt 1) l‖)) ≤
            ENNReal.ofReal (2 * ‖(Y : 𝒜.Carrier)‖ + ‖Yb‖) := by
          have hsplit : (∑' l : erratumIndexNat,
              ENNReal.ofReal ((if l = natPt 0 then 2 * ‖(Y : 𝒜.Carrier)‖ else 0) +
                ν ((natPt 0).1 - l.1) * ‖𝒜.mat Yb (natPt 0) l‖)) =
              ENNReal.ofReal (2 * ‖(Y : 𝒜.Carrier)‖) +
                ENNReal.ofReal (∑' l : erratumIndexNat,
                  ν ((natPt 0).1 - l.1) * ‖𝒜.mat Yb (natPt 0) l‖) := by
            have hcongr : (fun l : erratumIndexNat ↦
                ENNReal.ofReal ((if l = natPt 0 then 2 * ‖(Y : 𝒜.Carrier)‖ else 0) +
                  ν ((natPt 0).1 - l.1) * ‖𝒜.mat Yb (natPt 0) l‖)) =
                fun l : erratumIndexNat ↦
                  (if l = natPt 0 then ENNReal.ofReal (2 * ‖(Y : 𝒜.Carrier)‖) else 0) +
                    ENNReal.ofReal (ν ((natPt 0).1 - l.1) * ‖𝒜.mat Yb (natPt 0) l‖) := by
              funext l
              rw [ENNReal.ofReal_add (by split_ifs <;> positivity)
                (mul_nonneg (hν.isPosWeight _).le (norm_nonneg _))]
              split_ifs <;> simp
            rw [hcongr, tsum_add, tsum_ite_eq,
              ENNReal.ofReal_tsum_of_nonneg (fun l ↦ mul_nonneg (hν.isPosWeight _).le
                (norm_nonneg _)) hY_sum_row]
          calc ∑' l : erratumIndexNat,
                  ENNReal.ofReal (ν ((natPt 1).1 - l.1) * ‖𝒜.mat Z (natPt 1) l‖)
              ≤ ∑' l : erratumIndexNat, ENNReal.ofReal
                  ((if l = natPt 0 then 2 * ‖(Y : 𝒜.Carrier)‖ else 0) +
                    ν ((natPt 0).1 - l.1) * ‖𝒜.mat Yb (natPt 0) l‖) :=
                tsum_le_tsum fun l ↦ ENNReal.ofReal_le_ofReal (hpt_bd l)
            _ = ENNReal.ofReal (2 * ‖(Y : 𝒜.Carrier)‖) +
                  ENNReal.ofReal (∑' l : erratumIndexNat,
                    ν ((natPt 0).1 - l.1) * ‖𝒜.mat Yb (natPt 0) l‖) := hsplit
            _ ≤ ENNReal.ofReal (2 * ‖(Y : 𝒜.Carrier)‖) + ENNReal.ofReal ‖Yb‖ :=
                add_le_add_right (ENNReal.ofReal_le_ofReal hY_tsum) _
            _ = ENNReal.ofReal (2 * ‖(Y : 𝒜.Carrier)‖ + ‖Yb‖) :=
                (ENNReal.ofReal_add (by positivity) (norm_nonneg _)).symm
        rw [schurENorm_def, schurRowENorm_one, schurColENorm_one, max_le_iff]
        refine ⟨iSup_le fun k ↦ ?_, iSup_le fun l ↦ ?_⟩
        · by_cases hk : k = natPt 1
          · subst hk; exact hrow1_bd
          · rw [tsum_eq_zero_iff.mpr fun l ↦ by
              rw [hmat_entry k l, ite_eq_right_iff.mpr (fun h ↦ absurd h hk),
                norm_zero, mul_zero, ENNReal.ofReal_zero]]
            exact bot_le
        · rw [tsum_eq_single (natPt 1) fun k hk ↦ by
              rw [hmat_entry k l, ite_eq_right_iff.mpr (fun h ↦ absurd h hk),
                norm_zero, mul_zero, ENNReal.ofReal_zero]]
          exact (le_tsum (fun l' : erratumIndexNat ↦
            ENNReal.ofReal (ν ((natPt 1).1 - l'.1) * ‖𝒜.mat Z (natPt 1) l'‖)) l).trans hrow1_bd
      exact SchurMatrix.solidMatrixAlgebra_norm_le_of_schurENorm_le (by positivity) Z hZ_schur
    have hcard : Fintype.card ↑(Finset.Iic α) = 6 := by
      rw [Fintype.card_coe]
      have hsub : Finset.Iic α = Finset.map ⟨fun m : ℕ ↦ ![m], fun a b h ↦ by
          simpa using congrFun h 0⟩ (Finset.range 6) := by
        ext γ
        simp only [Finset.mem_Iic, Finset.mem_map, Finset.mem_range]
        constructor
        · intro hγ; refine ⟨γ 0, Nat.lt_succ_of_le (hγ 0), ?_⟩; ext i; fin_cases i; rfl
        · rintro ⟨m, hm, rfl⟩ i; fin_cases i; exact Nat.le_of_lt_succ hm
      rw [hsub, Finset.card_map, Finset.card_range]
    have h0_star : ‖((star A * Y : AnisotropicCarrier 𝒜 α) : 𝒜.Carrier)‖ ≤
        2 * ‖(Y : 𝒜.Carrier)‖ := by
      have hA_norm : ‖(A : 𝒜.Carrier)‖ = 2 := by
        change ‖mkCarrier (natPt 0) (natPt 1) 1‖ = 2
        rw [hnorm_basis, natPt_sub_norm_eq]
        norm_num [abs_of_nonpos]
      have hstar_norm : ‖(star (A : 𝒜.Carrier) : 𝒜.Carrier)‖ = 2 := by
        rw [norm_star, hA_norm]
      calc ‖((star A * Y : AnisotropicCarrier 𝒜 α) : 𝒜.Carrier)‖
          = ‖(star (A : 𝒜.Carrier)) * (Y : 𝒜.Carrier)‖ := rfl
        _ ≤ ‖(star (A : 𝒜.Carrier))‖ * ‖(Y : 𝒜.Carrier)‖ := norm_mul_le _ _
        _ = 2 * ‖(Y : 𝒜.Carrier)‖ := by rw [hstar_norm]
    let z : ↑(Finset.Iic α) := ⟨0, Finset.mem_Iic.mpr bot_le⟩
    have hz_eq :
        ‖(coordDerivations 𝒜).apply z.1 ((star A * Y).restrict (Finset.mem_Iic.mp z.2))‖ ≤
          2 * ‖(Y : 𝒜.Carrier)‖ := by
      have hz0 : (coordDerivations 𝒜).apply z.1 ((star A * Y).restrict (Finset.mem_Iic.mp z.2)) =
          ((star A * Y : AnisotropicCarrier 𝒜 α) : 𝒜.Carrier) := by
        change (coordDerivations 𝒜).apply 0 ((star A * Y).restrict (Finset.mem_Iic.mp z.2)) = _
        rw [StarAlgebra.CommutingClosedStarDerivations.apply_zero,
          StarAlgebra.CommutingClosedStarDerivations.IterDomain.val_restrict]
      rw [hz0]
      exact h0_star
    have herase_card : ((Finset.univ : Finset ↑(Finset.Iic α)).erase z).card = 5 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, hcard]
    have hsplit_sum :
        (∑ β : ↑(Finset.Iic α),
          ‖(coordDerivations 𝒜).apply β.1 ((star A * Y).restrict (Finset.mem_Iic.mp β.2))‖) =
        ‖(coordDerivations 𝒜).apply z.1 ((star A * Y).restrict (Finset.mem_Iic.mp z.2))‖ +
          ∑ β ∈ (Finset.univ : Finset ↑(Finset.Iic α)).erase z,
            ‖(coordDerivations 𝒜).apply β.1
              ((star A * Y).restrict (Finset.mem_Iic.mp β.2))‖ :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ z)).symm
    have herase_bd :
        ∑ β ∈ (Finset.univ : Finset ↑(Finset.Iic α)).erase z,
          ‖(coordDerivations 𝒜).apply β.1 ((star A * Y).restrict (Finset.mem_Iic.mp β.2))‖ ≤
          5 * (2 * ‖(Y : 𝒜.Carrier)‖) +
            ∑ β ∈ (Finset.univ : Finset ↑(Finset.Iic α)).erase z,
              ‖(coordDerivations 𝒜).apply β.1 (Y.restrict (Finset.mem_Iic.mp β.2))‖ := by
      calc ∑ β ∈ (Finset.univ : Finset ↑(Finset.Iic α)).erase z,
            ‖(coordDerivations 𝒜).apply β.1 ((star A * Y).restrict (Finset.mem_Iic.mp β.2))‖
          ≤ ∑ β ∈ (Finset.univ : Finset ↑(Finset.Iic α)).erase z,
              (2 * ‖(Y : 𝒜.Carrier)‖ +
                ‖(coordDerivations 𝒜).apply β.1 (Y.restrict (Finset.mem_Iic.mp β.2))‖) :=
            Finset.sum_le_sum fun β _ ↦ hterm_bd β
        _ = (∑ _β ∈ (Finset.univ : Finset ↑(Finset.Iic α)).erase z, 2 * ‖(Y : 𝒜.Carrier)‖) +
              ∑ β ∈ (Finset.univ : Finset ↑(Finset.Iic α)).erase z,
                ‖(coordDerivations 𝒜).apply β.1 (Y.restrict (Finset.mem_Iic.mp β.2))‖ :=
            Finset.sum_add_distrib
        _ = 5 * (2 * ‖(Y : 𝒜.Carrier)‖) +
              ∑ β ∈ (Finset.univ : Finset ↑(Finset.Iic α)).erase z,
                ‖(coordDerivations 𝒜).apply β.1 (Y.restrict (Finset.mem_Iic.mp β.2))‖ := by
            rw [Finset.sum_const, herase_card, nsmul_eq_mul]; norm_num
    have hY_split : ‖(Y : 𝒜.Carrier)‖ +
        ∑ β ∈ (Finset.univ : Finset ↑(Finset.Iic α)).erase z,
          ‖(coordDerivations 𝒜).apply β.1 (Y.restrict (Finset.mem_Iic.mp β.2))‖ = 1 := by
      have hzY : (coordDerivations 𝒜).apply z.1 (Y.restrict (Finset.mem_Iic.mp z.2)) =
          (Y : 𝒜.Carrier) := by
        change (coordDerivations 𝒜).apply 0 (Y.restrict (Finset.mem_Iic.mp z.2)) = _
        rw [StarAlgebra.CommutingClosedStarDerivations.apply_zero,
          StarAlgebra.CommutingClosedStarDerivations.IterDomain.val_restrict]
      have h0 := (Finset.add_sum_erase (Finset.univ : Finset ↑(Finset.Iic α))
        (fun β ↦ ‖(coordDerivations 𝒜).apply β.1 (Y.restrict (Finset.mem_Iic.mp β.2))‖)
        (Finset.mem_univ z)).trans hY_sum
      rwa [hzY] at h0
    have hY_erase_le : ∑ β ∈ (Finset.univ : Finset ↑(Finset.Iic α)).erase z,
        ‖(coordDerivations 𝒜).apply β.1 (Y.restrict (Finset.mem_Iic.mp β.2))‖ =
        1 - ‖(Y : 𝒜.Carrier)‖ := by
      linarith
    rw [hsplit_sum]
    linarith [hz_eq, herase_bd, hY_erase_le, hY0_norm]
  exact ⟨A, hstar_le, hA_ge⟩

end Erratum4

end Papers.arxiv_2407_16416
