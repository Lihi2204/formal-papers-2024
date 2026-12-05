module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrizio Neff, Sebastian Holthause, Sergey
   N. Korobeynikov, Ionel-Dumitrel Ghiba, Robert J. Martin, "A natural requirement for objective
   corotational rates -- on structure preserving corotational rates", arXiv:2409.19707 (v1),
   https://arxiv.org/abs/2409.19707. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19707.SpatialStrain

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Seth–Hill Spatial Strain Family and Explicit Rate Pairings

Formalization of Section 1.3.1 of `arXiv:2409.19707v1` (`pos_cor_1_2509.tex:919–1034`) under
standard Lean axioms: normalization and matrix power formulas for `sethHillStrain m`, and rate
pairings with the Green–Naghdi and Zaremba–Jaumann rates (`Examples 1.12–1.17`).

## Main declarations

- `deriv_sethHillScale_one`, `coe_sethHillStrain_natCast`, `coe_sethHillStrain_two`,
  `coe_sethHillStrain_neg_natCast`, `coe_sethHillStrain_neg_one`.
- `greenNaghdi_hencky_inner_eq_daleckiiKrein`, `greenNaghdi_hencky_daleckiiKrein_lower_bound`,
  `greenNaghdi_hencky_rate_pos`, `errata_example112_hencky_missing_half_disproof`,
  `errata_eqGNdalekii_extra_half_disproof` (Example 1.12, `\eqref{eqGNdalekii}`).
- `zarembaJaumann_sethHill_one_inner`, `zarembaJaumann_sethHill_one_pos`,
  `zarembaJaumann_sethHill_two_inner`, `zarembaJaumann_sethHill_two_pos` (Examples 1.13–1.14).
- `coe_fderiv_sym3_pow`, `coe_fderiv_sethHillStrain_natCast`,
  `zarembaJaumann_sethHill_natCast_inner`, `zarembaJaumann_sethHill_natCast_pos`,
  `errata_eqZJmk_upper_index_disproof` (Example 1.15).
- `coe_fderiv_sym3_pow_inv`, `coe_fderiv_sethHillStrain_neg_natCast`,
  `zarembaJaumann_sethHill_neg_one_inner`, `zarembaJaumann_sethHill_neg_one_pos`,
  `errata_almansi_missing_half_disproof` (Example 1.16).
- `zarembaJaumann_sethHill_neg_natCast_inner`, `zarembaJaumann_sethHill_neg_natCast_pos`,
  `errata_neg_pow_upper_index_disproof` (Example 1.17).

## Formalization Notes

1. In Example 1.12 (`pos_cor_1_2509.tex:970, 973`, `\eqref{eqGNdalekii}`), line 970 omits the
   `1 / 2` factor in `E_0(B) = (1 / 2) log B` (`errata_example112_hencky_missing_half_disproof`),
   and the final expression on line 973 retains a spurious factor `1 / 2` in
   `(1 / 2) ⟨D_B log B.[V D V], D⟩` after substituting `D^{GN}/Dt[B] = 2 V D V`
   (`errata_eqGNdalekii_extra_half_disproof`: at `B = I`, `D = I`, LHS = `3 ≠ 3 / 2`).
2. In Examples 1.15 and 1.17 (`pos_cor_1_2509.tex:1007–1033`), `\eqref{eqZJmk}` and its negative
   exponent counterpart write the Fréchet derivative of `B ↦ B^k` (`k ≥ 1`) with upper summation
   index `i = k` rather than `i = k - 1`; in Example 1.16 (`pos_cor_1_2509.tex:1016`), the
   Almansi identity omits `1 / 2` in `(1 / 2)(⟨D B⁻¹, D⟩ + ⟨B⁻¹ D, D⟩)`. At `k = 1`, `B = I`,
   `D = I`, the LHS is `3` while the literal RHS equals `6` (`errata_eqZJmk_upper_index_disproof`,
   `errata_almansi_missing_half_disproof`, `errata_neg_pow_upper_index_disproof`). Restoring upper
   index `k - 1` and prefactor `1 / 2` preserves all stated positivity conclusions.
-/

public section

namespace Papers.arxiv_2409_19707

open scoped Matrix MatrixOrder Matrix.Norms.Frobenius InnerProductSpace

/-! ### Private Helpers -/

private lemma coe_smul_sym3 (r : ℝ) (S : Sym3) : ((r • S : Sym3) : Mat3) = r • (S : Mat3) := rfl
private lemma frobenius_inner_smul_left_real (r : ℝ) (X Y : Mat3) :
    ⟪r • X, Y⟫_ℝ = r * ⟪X, Y⟫_ℝ := by simpa using Matrix.frobenius_inner_smul_left r X Y
private lemma eig_pos {B : Sym3} (hB : B ∈ SymPosDef3) (hH : (B : Mat3).IsHermitian) (i : Fin 3) :
    0 < hH.eigenvalues i := by
  have hsub : hH = ((mem_symPosDef3_iff B).mp hB).1 := Subsingleton.elim _ _
  exact hsub ▸ ((mem_symPosDef3_iff B).mp hB).eigenvalues_pos i
private lemma unitary_mul_transpose_self {U : Matrix.unitaryGroup (Fin 3) ℝ} :
    (U : Mat3) * (U : Mat3)ᵀ = 1 := mem_orthogonalGroup_fin3_iff.mp U.2
private lemma transpose_unitary_mul_self {U : Matrix.unitaryGroup (Fin 3) ℝ} :
    (U : Mat3)ᵀ * (U : Mat3) = 1 := mem_orthogonalGroup_fin3_iff'.mp U.2
private lemma conj_T_mul (U : Matrix.unitaryGroup (Fin 3) ℝ) (X Y : Mat3) :
    (U : Mat3)ᵀ * (X * Y) * (U : Mat3) =
      ((U : Mat3)ᵀ * X * (U : Mat3)) * ((U : Mat3)ᵀ * Y * (U : Mat3)) := by
  calc (U : Mat3)ᵀ * (X * Y) * (U : Mat3)
      = (U : Mat3)ᵀ * X * ((U : Mat3) * (U : Mat3)ᵀ) * Y * (U : Mat3) := by
          rw [unitary_mul_transpose_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]
private lemma conj_mul (U : Matrix.unitaryGroup (Fin 3) ℝ) (X Y : Mat3) :
    ((U : Mat3) * X * (U : Mat3)ᵀ) * ((U : Mat3) * Y * (U : Mat3)ᵀ) =
      (U : Mat3) * (X * Y) * (U : Mat3)ᵀ := by
  calc ((U : Mat3) * X * (U : Mat3)ᵀ) * ((U : Mat3) * Y * (U : Mat3)ᵀ)
      = (U : Mat3) * X * ((U : Mat3)ᵀ * (U : Mat3)) * Y * (U : Mat3)ᵀ := by
          simp only [Matrix.mul_assoc]
    _ = _ := by rw [transpose_unitary_mul_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]
private lemma eq_eigenvectorUnitary_mul_diagonal {B : Sym3} (hH : (B : Mat3).IsHermitian) :
    (B : Mat3) = (hH.eigenvectorUnitary : Mat3) * Matrix.diagonal hH.eigenvalues *
      (hH.eigenvectorUnitary : Mat3)ᵀ := by
  simpa only [Unitary.conjStarAlgAut_apply, Unitary.coe_inv, Unitary.coe_star,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    RCLike.ofReal_real_eq_id, Function.id_comp] using hH.spectral_theorem
private lemma coe_primarySymFun_eq_eigenvectorUnitary (f : ℝ → ℝ) (B : Sym3)
    (hH : (B : Mat3).IsHermitian) :
    (primarySymFun f B : Mat3) = (hH.eigenvectorUnitary : Mat3) *
      Matrix.diagonal (f ∘ hH.eigenvalues) * (hH.eigenvectorUnitary : Mat3)ᵀ := by
  have hBeq : B = conjSym3 (hH.eigenvectorUnitary : Mat3)
      ⟨Matrix.diagonal hH.eigenvalues,
        mem_selfAdjoint_mat3_iff.mpr (Matrix.isSymm_diagonal hH.eigenvalues)⟩ :=
    Subtype.ext (by rw [coe_conjSym3]; exact eq_eigenvectorUnitary_mul_diagonal hH)
  exact (congrArg (fun Y : Sym3 ↦ (primarySymFun f Y : Mat3)) hBeq).trans
    (coe_primarySymFun_conj_diagonal f hH.eigenvectorUnitary hH.eigenvalues)
private lemma isSymm_sqrt_conj_sym3 (B D : Sym3) :
    (CFC.sqrt (B : Mat3) * (D : Mat3) * CFC.sqrt (B : Mat3)).IsSymm := by
  have hs : (CFC.sqrt (B : Mat3)).IsSymm := Matrix.isHermitian_iff_isSymm.mp
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (B : Mat3))).isHermitian
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hs.eq, sym3_coe_transpose,
    Matrix.mul_assoc]
private lemma conj_eigenvectorUnitary_sqrt_mul_mul_sqrt {B : Sym3} (hB : B ∈ SymPosDef3)
    (hH : (B : Mat3).IsHermitian) (D : Sym3) :
    let U : Mat3 := hH.eigenvectorUnitary
    let V : Mat3 := CFC.sqrt (B : Mat3)
    Uᵀ * (V * (D : Mat3) * V) * U = Matrix.of fun i j ↦
      Real.sqrt (hH.eigenvalues i) * Real.sqrt (hH.eigenvalues j) * (Uᵀ * (D : Mat3) * U) i j := by
  intro U V
  have hV_eq : V = U * Matrix.diagonal (Real.sqrt ∘ hH.eigenvalues) * Uᵀ := by
    dsimp only [V]
    rw [← coe_primarySymFun_sqrt ((mem_symPosSemidef3_iff B).mpr
      ((mem_symPosDef3_iff B).mp hB).posSemidef),
      coe_primarySymFun_eq_eigenvectorUnitary Real.sqrt B hH]
  have hV : Uᵀ * V * U = Matrix.diagonal (Real.sqrt ∘ hH.eigenvalues) := by
    rw [hV_eq]
    calc Uᵀ * (U * Matrix.diagonal (Real.sqrt ∘ hH.eigenvalues) * Uᵀ) * U
        = (Uᵀ * U) * Matrix.diagonal (Real.sqrt ∘ hH.eigenvalues) * (Uᵀ * U) := by
            simp only [Matrix.mul_assoc]
      _ = _ := by rw [transpose_unitary_mul_self, Matrix.one_mul, Matrix.mul_one]
  rw [conj_T_mul hH.eigenvectorUnitary (V * (D : Mat3)) V,
    conj_T_mul hH.eigenvectorUnitary V (D : Mat3), hV]; ext i j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Function.comp_apply, Matrix.of_apply]; ring

/-! ### The Seth–Hill Spatial Strain Family and Explicit Rate Pairing Examples -/

/-- Normalization `deriv (sethHillScale m) 1 = 1 / 2` for every `m : ℝ`. -/
theorem deriv_sethHillScale_one (m : ℝ) : deriv (sethHillScale m) 1 = 1 / 2 := by
  by_cases hm : m = 0
  · subst hm
    have hd : HasDerivAt (sethHillScale 0) ((1 / 2 : ℝ) * (1 : ℝ)⁻¹) 1 := by
      rw [show sethHillScale 0 = fun χ ↦ (1 / 2 : ℝ) * Real.log χ from funext sethHillScale_zero]
      exact (Real.hasDerivAt_log one_ne_zero).const_mul _
    rw [hd.deriv]; norm_num
  · have hd : HasDerivAt (sethHillScale m) ((1 / (2 * m)) * (m * (1 : ℝ) ^ (m - 1))) 1 := by
      rw [show sethHillScale m = fun χ ↦ (1 / (2 * m)) * (χ ^ m - 1) from
        funext (sethHillScale_of_ne_zero hm)]
      exact ((Real.hasDerivAt_rpow_const (p := m) (Or.inl one_ne_zero)).sub_const 1).const_mul _
    rw [hd.deriv, Real.one_rpow, mul_one]; field_simp [hm]

/-- Positive-integer Seth–Hill matrix formula `E_k(B) = (1 / (2 * k)) • (B ^ k - I)`. -/
theorem coe_sethHillStrain_natCast {k : ℕ} (hk : 1 ≤ k) (B : Sym3) :
    (sethHillStrain (k : ℝ) B : Mat3) = (1 / (2 * (k : ℝ))) • ((B : Mat3) ^ k - 1) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hk)
  have hscale : sethHillScale (k : ℝ) = fun χ : ℝ ↦ (1 / (2 * (k : ℝ))) • (χ ^ k - 1) := by
    ext χ; rw [sethHillScale_of_ne_zero hk0, Real.rpow_natCast, smul_eq_mul]
  rw [sethHillStrain_apply, coe_primarySymFun, hscale,
    cfc_smul (1 / (2 * (k : ℝ))) (fun χ : ℝ ↦ χ ^ k - 1) (B : Mat3),
    cfc_sub (fun χ : ℝ ↦ χ ^ k) (fun _ : ℝ ↦ (1 : ℝ)) (B : Mat3),
    cfc_pow_id (B : Mat3) k, cfc_const (1 : ℝ) (B : Mat3), Algebra.algebraMap_eq_smul_one, one_smul]

/-- Explicit matrix formula `E_2(B) = (1 / 4) • (B ^ 2 - I)`. -/
theorem coe_sethHillStrain_two (B : Sym3) :
    (sethHillStrain 2 B : Mat3) = (1 / 4 : ℝ) • ((B : Mat3) ^ 2 - 1) := by
  simpa [show ((2 : ℕ) : ℝ) = 2 by norm_num, show (1 : ℝ) / (2 * 2) = 1 / 4 by norm_num]
    using coe_sethHillStrain_natCast (k := 2) (by decide) B

private lemma sym3_pow_eq_eigenvectorUnitary (B : Sym3) (hH : (B : Mat3).IsHermitian) (k : ℕ) :
    (B : Mat3) ^ k = (hH.eigenvectorUnitary : Mat3) *
      Matrix.diagonal (fun i ↦ hH.eigenvalues i ^ k) * (hH.eigenvectorUnitary : Mat3)ᵀ :=
  (cfc_pow_id (B : Mat3) k).symm.trans <| (coe_primarySymFun (fun χ : ℝ ↦ χ ^ k) B).symm.trans <|
    coe_primarySymFun_eq_eigenvectorUnitary (fun χ : ℝ ↦ χ ^ k) B hH
private lemma sym3_pow_inv_eq_eigenvectorUnitary {B : Sym3} (hB : B ∈ SymPosDef3)
    (hH : (B : Mat3).IsHermitian) (k : ℕ) :
    let U : Mat3 := hH.eigenvectorUnitary
    ((B : Mat3) ^ k)⁻¹ = U * Matrix.diagonal (fun i ↦ (hH.eigenvalues i ^ k)⁻¹) * Uᵀ := by
  intro U
  have hd_inv : (fun i ↦ hH.eigenvalues i ^ k * (hH.eigenvalues i ^ k)⁻¹) = (1 : Fin 3 → ℝ) :=
    funext fun i ↦ mul_inv_cancel₀ (pow_pos (eig_pos hB hH i) k).ne'
  refine Matrix.inv_eq_right_inv ?_
  rw [sym3_pow_eq_eigenvectorUnitary B hH k]
  exact (conj_mul hH.eigenvectorUnitary _ _).trans <| by
    rw [Matrix.diagonal_mul_diagonal, hd_inv, Matrix.diagonal_one', Matrix.mul_one,
      unitary_mul_transpose_self]

/-- Negative-integer Seth–Hill matrix formula `E_{-k}(B) = (1 / (2 * k)) • (I - (B ^ k)⁻¹)`. -/
theorem coe_sethHillStrain_neg_natCast {k : ℕ} (hk : 1 ≤ k) {B : Sym3} (hB : B ∈ SymPosDef3) :
    (sethHillStrain (-(k : ℝ)) B : Mat3) = (1 / (2 * (k : ℝ))) • (1 - ((B : Mat3) ^ k)⁻¹) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hk)
  set hH : (B : Mat3).IsHermitian := sym3_coe_isHermitian B
  rw [sethHillStrain_apply, sym3_pow_inv_eq_eigenvectorUnitary hB hH k,
    coe_primarySymFun_eq_eigenvectorUnitary (sethHillScale (-(k : ℝ))) B hH]
  have hdiag : Matrix.diagonal (sethHillScale (-(k : ℝ)) ∘ hH.eigenvalues) =
      (1 / (2 * (k : ℝ))) • (1 - Matrix.diagonal (fun i ↦ (hH.eigenvalues i ^ k)⁻¹)) := by
    ext i j; by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Function.comp_apply,
        sethHillScale_of_ne_zero (neg_ne_zero.mpr hk0), Real.rpow_neg (eig_pos hB hH i).le,
        Real.rpow_natCast, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_eq, smul_eq_mul]
      field_simp [hk0]; ring
    · simp [Matrix.diagonal, hij]
  rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    unitary_mul_transpose_self]

/-- Explicit Almansi matrix formula `E_{-1}(B) = (1 / 2) • (I - B⁻¹)` on `SymPosDef3`. -/
theorem coe_sethHillStrain_neg_one {B : Sym3} (hB : B ∈ SymPosDef3) :
    (sethHillStrain (-1) B : Mat3) = (1 / 2 : ℝ) • (1 - (B : Mat3)⁻¹) := by
  simpa [show -((1 : ℕ) : ℝ) = -1 by norm_num] using
    coe_sethHillStrain_neg_natCast (k := 1) le_rfl hB

/-- Green–Naghdi rate of Hencky strain `sethHillStrain 0` via `Matrix.daleckiiKreinCLM Real.log`. -/
theorem greenNaghdi_hencky_inner_eq_daleckiiKrein {B : Sym3} (hB : B ∈ SymPosDef3) (D : Sym3) :
    ⟪(fderiv ℝ (sethHillStrain 0) B (greenNaghdiOp B D) : Mat3), (D : Mat3)⟫_ℝ =
      (1 / 2 : ℝ) * ⟪Matrix.daleckiiKreinCLM Real.log B (greenNaghdiOp B D), (D : Mat3)⟫_ℝ ∧
    ⟪(fderiv ℝ (sethHillStrain 0) B (greenNaghdiOp B D) : Mat3), (D : Mat3)⟫_ℝ =
      ⟪Matrix.daleckiiKreinCLM Real.log B
        (symPartSym3 (CFC.sqrt (B : Mat3) * (D : Mat3) * CFC.sqrt (B : Mat3))), (D : Mat3)⟫_ℝ := by
  have hseth : sethHillStrain 0 = fun X : Sym3 ↦ (1 / 2 : ℝ) • primarySymFun Real.log X := by
    ext X : 1; apply Subtype.ext
    rw [coe_sethHillStrain_zero, henckyStrain_apply, coe_smul_sym3, coe_primarySymFun]
  have hd_half : HasFDerivAt (fun X : Sym3 ↦ (1 / 2 : ℝ) • primarySymFun Real.log X)
      ((1 / 2 : ℝ) • primarySymFunCLM Real.log B) B :=
    (hasFDerivAt_primarySymFun_of_contDiffOn isOpen_Ioi (convex_Ioi 0)
      ((isStronglyMonotoneScale_iff Real.log).mp isStronglyMonotoneScale_log).1
      (spectrum_subset_Ioi_of_mem_symPosDef3 hB)).const_smul (1 / 2 : ℝ)
  have hfderiv : (fderiv ℝ (sethHillStrain 0) B (greenNaghdiOp B D) : Mat3) =
      (1 / 2 : ℝ) • Matrix.daleckiiKreinCLM Real.log B (greenNaghdiOp B D) := by
    rw [hseth, hd_half.fderiv, FunLike.coe_smul, Pi.smul_apply, coe_smul_sym3,
      coe_primarySymFunCLM_apply]
  have hgn : greenNaghdiOp B D =
      (2 : ℝ) • symPartSym3 (CFC.sqrt (B : Mat3) * (D : Mat3) * CFC.sqrt (B : Mat3)) :=
    Subtype.ext <| by
      rw [coe_greenNaghdiOp_apply, coe_smul_sym3, coe_symPartSym3,
        Matrix.infinitesimalStrain_eq_self_of_isSymm (isSymm_sqrt_conj_sym3 B D)]
  refine ⟨by rw [hfderiv, frobenius_inner_smul_left_real], ?_⟩
  rw [hfderiv, hgn, map_smul, smul_smul]; norm_num

/-- Quantitative Daleckii–Krein Schur-product lower bound for `<D_B log B [V D V], D>_ℝ`. -/
theorem greenNaghdi_hencky_daleckiiKrein_lower_bound {B : Sym3} (hB : B ∈ SymPosDef3) (D : Sym3) :
    let hH : (B : Mat3).IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr B.2
    let mΓ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun p : Fin 3 × Fin 3 ↦
      Matrix.dividedDiffMatrix Real.log (B : Mat3) hH p.1 p.2
    0 < mΓ ∧
      mΓ * ⟪CFC.sqrt (B : Mat3) * (D : Mat3) * CFC.sqrt (B : Mat3), (D : Mat3)⟫_ℝ ≤
        ⟪Matrix.daleckiiKreinCLM Real.log B
          (symPartSym3 (CFC.sqrt (B : Mat3) * (D : Mat3) * CFC.sqrt (B : Mat3))),
          (D : Mat3)⟫_ℝ := by
  intro hH mΓ
  refine ⟨(Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun p _ ↦
    dividedDiffMatrix_pos_of_isStronglyMonotoneScale isStronglyMonotoneScale_log hB hH p.1 p.2, ?_⟩
  have hsym_coe : (symPartSym3 (CFC.sqrt (B : Mat3) * (D : Mat3) * CFC.sqrt (B : Mat3)) : Mat3) =
      CFC.sqrt (B : Mat3) * (D : Mat3) * CFC.sqrt (B : Mat3) := by
    rw [coe_symPartSym3]
    exact Matrix.infinitesimalStrain_eq_self_of_isSymm (isSymm_sqrt_conj_sym3 B D)
  rw [inner_daleckiiKreinCLM_eq_sum, inner_sqrt_conj_sym3_eq_sum hB D]; dsimp only
  rw [hsym_coe, conj_eigenvectorUnitary_sqrt_mul_mul_sqrt hB hH D, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [Matrix.of_apply]
  have hle : mΓ ≤ Matrix.dividedDiffMatrix Real.log (B : Mat3) hH i j :=
    Finset.inf'_le _ (Finset.mem_univ (i, j))
  have hnn : 0 ≤ (Real.sqrt (hH.eigenvalues i) * Real.sqrt (hH.eigenvalues j)) *
      (((hH.eigenvectorUnitary : Mat3)ᵀ * (D : Mat3) * (hH.eigenvectorUnitary : Mat3)) i j) ^ 2 :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (sq_nonneg _)
  have hsub : sym3_coe_isHermitian B = hH := Subsingleton.elim _ _
  rw [hsub]; exact (mul_le_mul_of_nonneg_right hle hnn).trans_eq (by ring)

/-- Strict positivity of the Green–Naghdi rate of Hencky strain `sethHillStrain 0`. -/
theorem greenNaghdi_hencky_rate_pos {B : Sym3} (hB : B ∈ SymPosDef3) {D : Sym3} (hD : D ≠ 0) :
    0 < ⟪Matrix.daleckiiKreinCLM Real.log B
          (symPartSym3 (CFC.sqrt (B : Mat3) * (D : Mat3) * CFC.sqrt (B : Mat3))), (D : Mat3)⟫_ℝ ∧
    0 < ⟪(fderiv ℝ (sethHillStrain 0) B (greenNaghdiOp B D) : Mat3), (D : Mat3)⟫_ℝ := by
  obtain ⟨hmΓ_pos, hle⟩ := greenNaghdi_hencky_daleckiiKrein_lower_bound hB D
  have hpos := lt_of_lt_of_le (mul_pos hmΓ_pos (inner_sqrt_conj_sym3_pos hB hD)) hle
  exact ⟨hpos, (greenNaghdi_hencky_inner_eq_daleckiiKrein hB D).2.symm ▸ hpos⟩

private lemma inner_one_one_mat3 : ⟪(1 : Mat3), (1 : Mat3)⟫_ℝ = 3 := by
  rw [frobenius_inner_mat3_one_right]; simp [Matrix.trace]
private lemma mat3_inv_one : (1 : Mat3)⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.mul_one 1)
private lemma sym3One_ne_zero : (sym3One : Sym3) ≠ 0 := fun h ↦ by
  have h1 := congrFun (congrFun (congrArg Subtype.val h) 0) 0; simp at h1

/-- Counterexample to the inline `E(B) = log B` formula (`pos_cor_1_2509.tex:970`, Example 1.12)
omitting the `1 / 2` factor of `sethHillStrain 0`: at `B = 2 • I ∈ SymPosDef3`, the normalized
Seth–Hill Hencky strain equals `(1 / 2) • log B ≠ log B`. -/
theorem errata_example112_hencky_missing_half_disproof :
    let B : Sym3 := (2 : ℝ) • sym3One
    B ∈ SymPosDef3 ∧ (sethHillStrain 0 B : Mat3) ≠ cfc Real.log (B : Mat3) := by
  intro B
  have hBmat : (B : Mat3) = Matrix.diagonal ![2, 2, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have hB : B ∈ SymPosDef3 := by
    rw [mem_symPosDef3_iff, hBmat, Matrix.posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  refine ⟨hB, fun heq ↦ ?_⟩
  have h00 := congrFun (congrFun heq 0) 0
  rw [coe_sethHillStrain_zero, henckyStrain_apply, hBmat,
    cfc_diagonal_real, Matrix.smul_apply, Matrix.diagonal_apply_eq, Function.comp_apply,
    smul_eq_mul] at h00
  simp only [Matrix.cons_val_zero] at h00
  have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  linarith

/-- Counterexample to the literal final right-hand side `(1 / 2) ⟨D_B log B.[V D V], D⟩` of
`\eqref{eqGNdalekii}` (`pos_cor_1_2509.tex:973`, Example 1.12): at `B = I ∈ SymPosDef3` and
`D = I ≠ 0`, the true rate pairing is `3` whereas the literal printed expression equals `3 / 2`. -/
theorem errata_eqGNdalekii_extra_half_disproof :
    let lhs : ℝ := ⟪(fderiv ℝ (sethHillStrain 0) sym3One
      (greenNaghdiOp sym3One sym3One) : Mat3), (sym3One : Mat3)⟫_ℝ
    let rhs : ℝ := (1 / 2 : ℝ) * ⟪Matrix.daleckiiKreinCLM Real.log sym3One
      (symPartSym3 (CFC.sqrt (sym3One : Mat3) * (sym3One : Mat3) * CFC.sqrt (sym3One : Mat3))),
      (sym3One : Mat3)⟫_ℝ
    sym3One ∈ SymPosDef3 ∧ (sym3One : Sym3) ≠ 0 ∧ lhs = 3 ∧ rhs = 3 / 2 ∧ lhs ≠ rhs := by
  intro lhs rhs
  have hsqrt_one : CFC.sqrt (sym3One : Mat3) = 1 := by
    rw [coe_sym3One]
    exact (CFC.sqrt_eq_iff (1 : Mat3) 1 zero_le_one zero_le_one).mpr (Matrix.mul_one 1)
  have harg : symPartSym3
      (CFC.sqrt (sym3One : Mat3) * (sym3One : Mat3) * CFC.sqrt (sym3One : Mat3)) = sym3One :=
    Subtype.ext <| by
      rw [coe_symPartSym3, hsqrt_one, coe_sym3One, Matrix.mul_one, Matrix.mul_one,
        Matrix.infinitesimalStrain_eq_self_of_isSymm Matrix.isSymm_one]
  have hdk_one : ⟪Matrix.daleckiiKreinCLM Real.log sym3One sym3One, (sym3One : Mat3)⟫_ℝ = 3 := by
    rw [inner_daleckiiKreinCLM_eq_sum]; dsimp only
    set hH : (sym3One : Mat3).IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr sym3One.2
    set U : Mat3 := (hH.eigenvectorUnitary : Mat3)
    have hUTU : Uᵀ * U = 1 := transpose_unitary_mul_self (U := hH.eigenvectorUnitary)
    have hdiag : Matrix.diagonal hH.eigenvalues = 1 := by
      have hspec := eq_eigenvectorUnitary_mul_diagonal hH
      calc Matrix.diagonal hH.eigenvalues
          = (Uᵀ * U) * Matrix.diagonal hH.eigenvalues * (Uᵀ * U) := by
              rw [hUTU, Matrix.one_mul, Matrix.mul_one]
        _ = Uᵀ * (U * Matrix.diagonal hH.eigenvalues * Uᵀ) * U := by simp only [Matrix.mul_assoc]
        _ = Uᵀ * (sym3One : Mat3) * U := by rw [← hspec]
        _ = 1 := by rw [coe_sym3One, Matrix.mul_one, hUTU]
    have heig (i : Fin 3) : hH.eigenvalues i = 1 := by
      have h := congrFun (congrFun hdiag i) i
      simpa using h
    have hmat : Uᵀ * (sym3One : Mat3) * U = 1 := by rw [coe_sym3One, Matrix.mul_one, hUTU]
    simp only [hmat]
    have hdd (i j : Fin 3) : Matrix.dividedDiffMatrix Real.log (sym3One : Mat3) hH i j = 1 := by
      rw [Matrix.dividedDiffMatrix_apply, heig i, heig j, dslope_same, Real.deriv_log, inv_one]
    simp_rw [hdd, one_mul]
    simp [Fin.sum_univ_three]; norm_num
  have hlhs : lhs = 3 := by
    dsimp only [lhs]
    rw [(greenNaghdi_hencky_inner_eq_daleckiiKrein sym3One_mem_symPosDef3 sym3One).2, harg,
      hdk_one]
  have hrhs : rhs = 3 / 2 := by
    dsimp only [rhs]; rw [harg, hdk_one]; norm_num
  exact ⟨sym3One_mem_symPosDef3, sym3One_ne_zero, hlhs, hrhs, by linarith⟩

/-! #### Fréchet Derivatives of Positive and Negative Matrix Powers on `Sym3` -/

private lemma isSymm_sym3_pow (B : Sym3) (k : ℕ) : ((B : Mat3) ^ k).IsSymm := by
  induction k with
  | zero => rw [pow_zero]; exact Matrix.isSymm_one
  | succ n ih =>
    rw [Matrix.IsSymm, pow_succ, Matrix.transpose_mul, sym3_coe_transpose, ih.eq, ← pow_succ',
      ← pow_succ]
private lemma daleckiiKreinCLM_pow_eq_sum (k : ℕ) (B H : Sym3) :
    Matrix.daleckiiKreinCLM (fun χ : ℝ ↦ χ ^ k) B H =
      ∑ m ∈ Finset.range k, (B : Mat3) ^ m * (H : Mat3) * (B : Mat3) ^ (k - 1 - m) := by
  rw [Matrix.daleckiiKreinCLM_apply]; dsimp only
  set hB : (B : Mat3).IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr B.2
  set U : Mat3 := (hB.eigenvectorUnitary : Mat3)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  have hhad : (Matrix.dividedDiffMatrix (fun χ : ℝ ↦ χ ^ k) (B : Mat3) hB).map
      (algebraMap ℝ ℝ) ⊙ (Uᵀ * (H : Mat3) * U) =
      ∑ m ∈ Finset.range k, Matrix.diagonal (fun i ↦ hB.eigenvalues i ^ m) *
        (Uᵀ * (H : Mat3) * U) * Matrix.diagonal (fun j ↦ hB.eigenvalues j ^ (k - 1 - m)) := by
    ext i j
    simp only [Matrix.hadamard_apply, Matrix.map_apply, Algebra.algebraMap_self, RingHom.id_apply,
      Matrix.dividedDiffMatrix_pow, Finset.sum_mul, Matrix.sum_apply, Matrix.diagonal_mul,
      Matrix.mul_diagonal]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hhad, Matrix.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  calc U * (Matrix.diagonal (fun i ↦ hB.eigenvalues i ^ m) * (Uᵀ * (H : Mat3) * U) *
          Matrix.diagonal (fun j ↦ hB.eigenvalues j ^ (k - 1 - m))) * Uᵀ
      = (U * Matrix.diagonal (fun i ↦ hB.eigenvalues i ^ m) * Uᵀ) * (H : Mat3) *
          (U * Matrix.diagonal (fun j ↦ hB.eigenvalues j ^ (k - 1 - m)) * Uᵀ) := by
            simp only [Matrix.mul_assoc]
    _ = (B : Mat3) ^ m * (H : Mat3) * (B : Mat3) ^ (k - 1 - m) := by
          rw [← sym3_pow_eq_eigenvectorUnitary B hB, ← sym3_pow_eq_eigenvectorUnitary B hB]

/-- Coerced matrix formula for the Fréchet derivative of `X ↦ symPartSym3 ((X : Mat3) ^ k)`. -/
theorem coe_fderiv_sym3_pow (k : ℕ) (B H : Sym3) :
    (fderiv ℝ (fun X : Sym3 ↦ symPartSym3 ((X : Mat3) ^ k)) B H : Mat3) =
      ∑ i ∈ Finset.range k, (B : Mat3) ^ i * (H : Mat3) * (B : Mat3) ^ (k - 1 - i) := by
  have hfun : (fun X : Sym3 ↦ symPartSym3 ((X : Mat3) ^ k)) = primarySymFun (fun χ : ℝ ↦ χ ^ k) :=
    funext fun X ↦ Subtype.ext <| by
      rw [coe_symPartSym3, Matrix.infinitesimalStrain_eq_self_of_isSymm (isSymm_sym3_pow X k),
        coe_primarySymFun, cfc_pow_id (X : Mat3) k]
  have hd : HasFDerivAt (primarySymFun (fun χ : ℝ ↦ χ ^ k))
      (primarySymFunCLM (fun χ : ℝ ↦ χ ^ k) B) B :=
    hasFDerivAt_primarySymFun_of_contDiffOn isOpen_univ convex_univ
      (contDiff_id.pow k).contDiffOn (Set.subset_univ (spectrum ℝ (B : Mat3)))
  rw [hfun, hd.fderiv, coe_primarySymFunCLM_apply, daleckiiKreinCLM_pow_eq_sum]

/-- Fréchet derivative of `sethHillStrain (k : ℝ)` for `1 ≤ k`. -/
theorem coe_fderiv_sethHillStrain_natCast {k : ℕ} (hk : 1 ≤ k) (B H : Sym3) :
    (fderiv ℝ (sethHillStrain (k : ℝ)) B H : Mat3) = (1 / (2 * (k : ℝ))) •
      ∑ i ∈ Finset.range k, (B : Mat3) ^ i * (H : Mat3) * (B : Mat3) ^ (k - 1 - i) := by
  have hfun : sethHillStrain (k : ℝ) =
      fun X : Sym3 ↦ (1 / (2 * (k : ℝ))) • (primarySymFun (fun χ : ℝ ↦ χ ^ k) X - sym3One) :=
    funext fun X ↦ Subtype.ext <| by
      rw [coe_sethHillStrain_natCast hk X, coe_smul_sym3, AddSubgroup.coe_sub, coe_primarySymFun,
        cfc_pow_id (X : Mat3) k, coe_sym3One]
  have hd_pow := hasFDerivAt_primarySymFun_of_contDiffOn isOpen_univ convex_univ
    (contDiff_id.pow k).contDiffOn (Set.subset_univ (spectrum ℝ (B : Mat3)))
  have hd : HasFDerivAt
      (fun X : Sym3 ↦ (1 / (2 * (k : ℝ))) • (primarySymFun (fun χ : ℝ ↦ χ ^ k) X - sym3One))
      ((1 / (2 * (k : ℝ))) • primarySymFunCLM (fun χ : ℝ ↦ χ ^ k) B) B :=
    (hd_pow.sub_const sym3One).const_smul (1 / (2 * (k : ℝ)))
  have hdf : fderiv ℝ (sethHillStrain (k : ℝ)) B =
      (1 / (2 * (k : ℝ))) • primarySymFunCLM (fun χ : ℝ ↦ χ ^ k) B := by
    rw [hfun]; exact hd.fderiv
  rw [hdf, FunLike.coe_smul, Pi.smul_apply, coe_smul_sym3, coe_primarySymFunCLM_apply,
    daleckiiKreinCLM_pow_eq_sum]

/-- Zaremba–Jaumann rate pairing for Finger strain (`m = 1`). -/
theorem zarembaJaumann_sethHill_one_inner (B D : Sym3) :
    ⟪(fderiv ℝ (sethHillStrain 1) B (zarembaJaumannOp B D) : Mat3), (D : Mat3)⟫_ℝ =
      (1 / 2 : ℝ) * ⟪(D : Mat3) * (B : Mat3) + (B : Mat3) * (D : Mat3), (D : Mat3)⟫_ℝ := by
  rw [fderiv_sethHillStrain_one, coe_smul_sym3, frobenius_inner_smul_left_real,
    coe_zarembaJaumannOp_apply, add_comm ((B : Mat3) * (D : Mat3))]

/-- Strict positivity of the Zaremba–Jaumann Finger-strain pairing on `SymPosDef3`. -/
theorem zarembaJaumann_sethHill_one_pos {B : Sym3} (hB : B ∈ SymPosDef3) {D : Sym3} (hD : D ≠ 0) :
    0 < (1 / 2 : ℝ) * ⟪(D : Mat3) * (B : Mat3) + (B : Mat3) * (D : Mat3), (D : Mat3)⟫_ℝ := by
  rw [← zarembaJaumann_sethHill_one_inner, sethHillStrain_def]
  exact zarembaJaumannOp_spatialStrain_rate_pos
    ((isSpatialStrainScale_iff _).mp (isSpatialStrainScale_sethHillScale 1)).1 hB hD

/-- Zaremba–Jaumann rate pairing for `sethHillStrain 2` (`m = 2`). -/
theorem zarembaJaumann_sethHill_two_inner (B D : Sym3) :
    ⟪(fderiv ℝ (sethHillStrain 2) B (zarembaJaumannOp B D) : Mat3), (D : Mat3)⟫_ℝ =
      (1 / 4 : ℝ) * ⟪(B : Mat3) ^ 2 * (D : Mat3) + (B : Mat3) * (D : Mat3) * (B : Mat3) +
        (B : Mat3) * (D : Mat3) * (B : Mat3) + (D : Mat3) * (B : Mat3) ^ 2, (D : Mat3)⟫_ℝ := by
  have hf := coe_fderiv_sethHillStrain_natCast (k := 2) (by decide) B (zarembaJaumannOp B D)
  simp only [Nat.cast_ofNat, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, pow_one, Nat.reduceSub, Matrix.one_mul, Matrix.mul_one,
    coe_zarembaJaumannOp_apply] at hf
  rw [hf, show (1 : ℝ) / (2 * 2) = 1 / 4 by norm_num, frobenius_inner_smul_left_real]
  congr 2; rw [sq]; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel

/-- Strict positivity of the Zaremba–Jaumann `m = 2` Seth–Hill pairing on `SymPosDef3`. -/
theorem zarembaJaumann_sethHill_two_pos {B : Sym3} (hB : B ∈ SymPosDef3) {D : Sym3} (hD : D ≠ 0) :
    0 < (1 / 4 : ℝ) * ⟪(B : Mat3) ^ 2 * (D : Mat3) + (B : Mat3) * (D : Mat3) * (B : Mat3) +
      (B : Mat3) * (D : Mat3) * (B : Mat3) + (D : Mat3) * (B : Mat3) ^ 2, (D : Mat3)⟫_ℝ := by
  rw [← zarembaJaumann_sethHill_two_inner, sethHillStrain_def]
  exact zarembaJaumannOp_spatialStrain_rate_pos
    ((isSpatialStrainScale_iff _).mp (isSpatialStrainScale_sethHillScale 2)).1 hB hD

private lemma zj_pow_summand_eq {k i : ℕ} (hik : i < k) (B D : Sym3) :
    (B : Mat3) ^ i * ((B : Mat3) * (D : Mat3) + (D : Mat3) * (B : Mat3)) *
        (B : Mat3) ^ (k - 1 - i) =
      (B : Mat3) ^ (i + 1) * (D : Mat3) * (B : Mat3) ^ (k - 1 - i) +
        (B : Mat3) ^ i * (D : Mat3) * (B : Mat3) ^ (k - i) := by
  have hexp : k - 1 - i + 1 = k - i := by omega
  have h1 : (B : Mat3) ^ i * ((B : Mat3) * (D : Mat3)) * (B : Mat3) ^ (k - 1 - i) =
      (B : Mat3) ^ (i + 1) * (D : Mat3) * (B : Mat3) ^ (k - 1 - i) := by
    rw [← Matrix.mul_assoc ((B : Mat3) ^ i) (B : Mat3) (D : Mat3), ← pow_succ]
  have h2 : (B : Mat3) ^ i * ((D : Mat3) * (B : Mat3)) * (B : Mat3) ^ (k - 1 - i) =
      (B : Mat3) ^ i * (D : Mat3) * (B : Mat3) ^ (k - i) := by
    rw [← Matrix.mul_assoc ((B : Mat3) ^ i) (D : Mat3) (B : Mat3),
      Matrix.mul_assoc ((B : Mat3) ^ i * (D : Mat3)), ← pow_succ', hexp]
  rw [Matrix.mul_add, Matrix.add_mul, h1, h2]

/-- Repaired Zaremba–Jaumann rate pairing for `sethHillStrain (k : ℝ)` (`1 ≤ k`). -/
theorem zarembaJaumann_sethHill_natCast_inner {k : ℕ} (hk : 1 ≤ k) (B D : Sym3) :
    ⟪(fderiv ℝ (sethHillStrain (k : ℝ)) B (zarembaJaumannOp B D) : Mat3), (D : Mat3)⟫_ℝ =
      (1 / (2 * (k : ℝ))) * ⟪∑ i ∈ Finset.range k,
        (B : Mat3) ^ i * ((B : Mat3) * (D : Mat3) + (D : Mat3) * (B : Mat3)) *
          (B : Mat3) ^ (k - 1 - i), (D : Mat3)⟫_ℝ ∧
    ⟪(fderiv ℝ (sethHillStrain (k : ℝ)) B (zarembaJaumannOp B D) : Mat3), (D : Mat3)⟫_ℝ =
      (1 / (2 * (k : ℝ))) * ⟪∑ i ∈ Finset.range k,
        ((B : Mat3) ^ (i + 1) * (D : Mat3) * (B : Mat3) ^ (k - 1 - i) +
          (B : Mat3) ^ i * (D : Mat3) * (B : Mat3) ^ (k - i)), (D : Mat3)⟫_ℝ := by
  rw [coe_fderiv_sethHillStrain_natCast hk B (zarembaJaumannOp B D), frobenius_inner_smul_left_real,
    coe_zarembaJaumannOp_apply]
  refine ⟨rfl, ?_⟩; congr 2
  exact Finset.sum_congr rfl fun i hi ↦ zj_pow_summand_eq (Finset.mem_range.mp hi) B D

/-- Strict positivity of the repaired positive-integer Seth–Hill Zaremba–Jaumann pairing. -/
theorem zarembaJaumann_sethHill_natCast_pos {k : ℕ} (hk : 1 ≤ k) {B : Sym3} (hB : B ∈ SymPosDef3)
    {D : Sym3} (hD : D ≠ 0) :
    0 < (1 / (2 * (k : ℝ))) * ⟪∑ i ∈ Finset.range k,
      ((B : Mat3) ^ (i + 1) * (D : Mat3) * (B : Mat3) ^ (k - 1 - i) +
        (B : Mat3) ^ i * (D : Mat3) * (B : Mat3) ^ (k - i)), (D : Mat3)⟫_ℝ := by
  rw [← (zarembaJaumann_sethHill_natCast_inner hk B D).2, sethHillStrain_def]
  exact zarembaJaumannOp_spatialStrain_rate_pos
    ((isSpatialStrainScale_iff _).mp (isSpatialStrainScale_sethHillScale (k : ℝ))).1 hB hD

/-- Counterexample to `Finset.range (k + 1)` in the positive-integer Zaremba–Jaumann sum. -/
theorem errata_eqZJmk_upper_index_disproof :
    let lhs := ⟪(fderiv ℝ (sethHillStrain ((1 : ℕ) : ℝ)) sym3One
      (zarembaJaumannOp sym3One sym3One) : Mat3), (sym3One : Mat3)⟫_ℝ
    let rhs := (1 / (2 * ((1 : ℕ) : ℝ))) * ⟪∑ i ∈ Finset.range (1 + 1),
      ((sym3One : Mat3) ^ (i + 1) * (sym3One : Mat3) * (sym3One : Mat3) ^ (1 - i) +
        (sym3One : Mat3) ^ i * (sym3One : Mat3) * (sym3One : Mat3) ^ (1 - i + 1)),
      (sym3One : Mat3)⟫_ℝ
    sym3One ∈ SymPosDef3 ∧ (sym3One : Sym3) ≠ 0 ∧ lhs = 3 ∧ rhs = 6 ∧ lhs ≠ rhs := by
  intro lhs rhs
  have hlhs : lhs = 3 := by
    dsimp only [lhs]
    rw [Nat.cast_one, zarembaJaumann_sethHill_one_inner, coe_sym3One, Matrix.mul_one,
      inner_add_left, inner_one_one_mat3]; norm_num
  have hrhs : rhs = 6 := by
    dsimp only [rhs]
    simp only [Nat.cast_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      coe_sym3One, one_pow, Matrix.mul_one]
    rw [inner_add_left, inner_add_left, inner_one_one_mat3]; norm_num
  exact ⟨sym3One_mem_symPosDef3, sym3One_ne_zero, hlhs, hrhs, by linarith⟩

private lemma dividedDiffMatrix_pow_inv (k : ℕ) {B : Sym3} (hB : B ∈ SymPosDef3)
    (hH : (B : Mat3).IsHermitian) (i j : Fin 3) :
    Matrix.dividedDiffMatrix (fun χ : ℝ ↦ (χ ^ k)⁻¹) (B : Mat3) hH i j =
      -(hH.eigenvalues i ^ k)⁻¹ *
        Matrix.dividedDiffMatrix (fun χ : ℝ ↦ χ ^ k) (B : Mat3) hH i j *
        (hH.eigenvalues j ^ k)⁻¹ := by
  have hne_pow (r : Fin 3) : hH.eigenvalues r ^ k ≠ 0 := (pow_pos (eig_pos hB hH r) k).ne'
  by_cases hij : hH.eigenvalues i = hH.eigenvalues j
  · rw [Matrix.dividedDiffMatrix_apply, Matrix.dividedDiffMatrix_apply, hij, dslope_same,
      dslope_same]
    have hd1 : HasDerivAt (fun χ : ℝ ↦ χ ^ k) ((k : ℝ) * hH.eigenvalues j ^ (k - 1))
        (hH.eigenvalues j) := hasDerivAt_pow k (hH.eigenvalues j)
    have hd2 : HasDerivAt (fun χ : ℝ ↦ (χ ^ k)⁻¹)
        (-((k : ℝ) * hH.eigenvalues j ^ (k - 1)) / (hH.eigenvalues j ^ k) ^ 2)
        (hH.eigenvalues j) := hd1.inv (hne_pow j)
    rw [hd1.deriv, hd2.deriv]; have hnz := hne_pow j; field_simp [hnz]
  · rw [Matrix.dividedDiffMatrix_apply_of_ne _ _ _ hij,
      Matrix.dividedDiffMatrix_apply_of_ne _ _ _ hij]
    have hsub_ne : hH.eigenvalues j - hH.eigenvalues i ≠ 0 := sub_ne_zero.mpr (Ne.symm hij)
    have h1 := hne_pow i; have h2 := hne_pow j; field_simp [h1, h2, hsub_ne]; ring
private lemma daleckiiKreinCLM_pow_inv_eq (k : ℕ) {B : Sym3} (hB : B ∈ SymPosDef3) (H : Sym3) :
    Matrix.daleckiiKreinCLM (fun χ : ℝ ↦ (χ ^ k)⁻¹) B H =
      -((B : Mat3) ^ k)⁻¹ *
        (∑ i ∈ Finset.range k, (B : Mat3) ^ i * (H : Mat3) * (B : Mat3) ^ (k - 1 - i)) *
        ((B : Mat3) ^ k)⁻¹ := by
  rw [← daleckiiKreinCLM_pow_eq_sum k B H, Matrix.daleckiiKreinCLM_apply,
    Matrix.daleckiiKreinCLM_apply]; dsimp only
  set hH : (B : Mat3).IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr B.2
  set U : Mat3 := (hH.eigenvectorUnitary : Mat3)
  have hUTU : Uᵀ * U = 1 := transpose_unitary_mul_self
  let Dk : Mat3 := Matrix.diagonal (fun i ↦ (hH.eigenvalues i ^ k)⁻¹)
  let M : Mat3 := (Matrix.dividedDiffMatrix (fun χ : ℝ ↦ χ ^ k) (B : Mat3) hH).map
    (algebraMap ℝ ℝ) ⊙ (Uᵀ * (H : Mat3) * U)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, sym3_pow_inv_eq_eigenvectorUnitary hB hH k]
  have hhad : (Matrix.dividedDiffMatrix (fun χ : ℝ ↦ (χ ^ k)⁻¹) (B : Mat3) hH).map
      (algebraMap ℝ ℝ) ⊙ (Uᵀ * (H : Mat3) * U) = -Dk * M * Dk := by
    ext i j
    simp only [Dk, M, Matrix.hadamard_apply, Matrix.map_apply, Algebra.algebraMap_self,
      RingHom.id_apply, dividedDiffMatrix_pow_inv k hB hH i j, Matrix.neg_mul, Matrix.diagonal_mul,
      Matrix.mul_diagonal, Matrix.neg_apply]; ring
  rw [hhad]
  calc U * (-Dk * M * Dk) * Uᵀ
      = -(U * Dk * (Uᵀ * U) * M * (Uᵀ * U) * Dk * Uᵀ) := by
          rw [hUTU, Matrix.mul_one, Matrix.mul_one]
          simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    _ = -((U * Dk * Uᵀ) * (U * M * Uᵀ) * (U * Dk * Uᵀ)) := by simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Dk, M, Matrix.neg_mul]; rfl
private lemma sym3_pow_inv_eq_primarySymFun_on_posDef (k : ℕ) {X : Sym3} (hX : X ∈ SymPosDef3) :
    symPartSym3 (((X : Mat3) ^ k)⁻¹) = primarySymFun (fun χ : ℝ ↦ (χ ^ k)⁻¹) X := by
  set hH : (X : Mat3).IsHermitian := sym3_coe_isHermitian X
  have hinvSymm : (((X : Mat3) ^ k)⁻¹).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, (isSymm_sym3_pow X k).eq]
  apply Subtype.ext
  rw [coe_symPartSym3, Matrix.infinitesimalStrain_eq_self_of_isSymm hinvSymm,
    sym3_pow_inv_eq_eigenvectorUnitary hX hH k,
    coe_primarySymFun_eq_eigenvectorUnitary (fun χ : ℝ ↦ (χ ^ k)⁻¹) X hH]; rfl

/-- Coerced matrix formula for the Fréchet derivative of `X ↦ symPartSym3 (((X : Mat3) ^ k)⁻¹)`. -/
theorem coe_fderiv_sym3_pow_inv (k : ℕ) {B : Sym3} (hB : B ∈ SymPosDef3) (H : Sym3) :
    (fderiv ℝ (fun X : Sym3 ↦ symPartSym3 (((X : Mat3) ^ k)⁻¹)) B H : Mat3) =
      -((B : Mat3) ^ k)⁻¹ *
        (∑ i ∈ Finset.range k, (B : Mat3) ^ i * (H : Mat3) * (B : Mat3) ^ (k - 1 - i)) *
        ((B : Mat3) ^ k)⁻¹ := by
  have hev : (fun X : Sym3 ↦ symPartSym3 (((X : Mat3) ^ k)⁻¹)) =ᶠ[nhds B]
      primarySymFun (fun χ : ℝ ↦ (χ ^ k)⁻¹) :=
    Filter.eventually_of_mem (isOpen_symPosDef3.mem_nhds hB) fun _ hX ↦
      sym3_pow_inv_eq_primarySymFun_on_posDef k hX
  have hcd : ContDiffOn ℝ 1 (fun χ : ℝ ↦ (χ ^ k)⁻¹) (Set.Ioi 0) :=
    (contDiff_id.pow k).contDiffOn.inv fun x hx ↦ (pow_pos hx k).ne'
  have hd := (hasFDerivAt_primarySymFun_of_contDiffOn isOpen_Ioi (convex_Ioi 0) hcd
    (spectrum_subset_Ioi_of_mem_symPosDef3 hB)).congr_of_eventuallyEq hev
  rw [hd.fderiv, coe_primarySymFunCLM_apply, daleckiiKreinCLM_pow_inv_eq k hB H]

/-- Fréchet derivative of `sethHillStrain (-(k : ℝ))` (`1 ≤ k`) at `B ∈ SymPosDef3`. -/
theorem coe_fderiv_sethHillStrain_neg_natCast {k : ℕ} (hk : 1 ≤ k) {B : Sym3}
    (hB : B ∈ SymPosDef3) (H : Sym3) :
    (fderiv ℝ (sethHillStrain (-(k : ℝ))) B H : Mat3) =
      (1 / (2 * (k : ℝ))) • (((B : Mat3) ^ k)⁻¹ *
        (∑ i ∈ Finset.range k, (B : Mat3) ^ i * (H : Mat3) * (B : Mat3) ^ (k - 1 - i)) *
        ((B : Mat3) ^ k)⁻¹) := by
  have hev : sethHillStrain (-(k : ℝ)) =ᶠ[nhds B]
      fun X : Sym3 ↦ (1 / (2 * (k : ℝ))) •
        (sym3One - primarySymFun (fun χ : ℝ ↦ (χ ^ k)⁻¹) X) :=
    Filter.eventually_of_mem (isOpen_symPosDef3.mem_nhds hB) fun X hX ↦ Subtype.ext <| by
      have hinvSymm : (((X : Mat3) ^ k)⁻¹).IsSymm := by
        rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, (isSymm_sym3_pow X k).eq]
      rw [coe_sethHillStrain_neg_natCast hk hX, coe_smul_sym3, AddSubgroup.coe_sub, coe_sym3One,
        ← sym3_pow_inv_eq_primarySymFun_on_posDef k hX, coe_symPartSym3,
        Matrix.infinitesimalStrain_eq_self_of_isSymm hinvSymm]
  have hcd : ContDiffOn ℝ 1 (fun χ : ℝ ↦ (χ ^ k)⁻¹) (Set.Ioi 0) :=
    (contDiff_id.pow k).contDiffOn.inv fun x hx ↦ (pow_pos hx k).ne'
  have hd_inv := hasFDerivAt_primarySymFun_of_contDiffOn isOpen_Ioi (convex_Ioi 0) hcd
    (spectrum_subset_Ioi_of_mem_symPosDef3 hB)
  have hd_sub : HasFDerivAt
      (fun X : Sym3 ↦ (1 / (2 * (k : ℝ))) • (sym3One - primarySymFun (fun χ : ℝ ↦ (χ ^ k)⁻¹) X))
      ((1 / (2 * (k : ℝ))) • (0 - primarySymFunCLM (fun χ : ℝ ↦ (χ ^ k)⁻¹) B)) B :=
    ((hasFDerivAt_const sym3One B).sub hd_inv).const_smul (1 / (2 * (k : ℝ)))
  have hdf : fderiv ℝ (sethHillStrain (-(k : ℝ))) B =
      (1 / (2 * (k : ℝ))) • (0 - primarySymFunCLM (fun χ : ℝ ↦ (χ ^ k)⁻¹) B) :=
    (hd_sub.congr_of_eventuallyEq hev).fderiv
  rw [hdf, FunLike.coe_smul, Pi.smul_apply, sub_apply, zero_apply, zero_sub, coe_smul_sym3,
    AddSubgroup.coe_neg, coe_primarySymFunCLM_apply, daleckiiKreinCLM_pow_inv_eq k hB H]
  simp only [Matrix.neg_mul, neg_neg]

/-- Repaired Zaremba–Jaumann rate pairing for Almansi strain (`m = -1`) on `SymPosDef3`. -/
theorem zarembaJaumann_sethHill_neg_one_inner {B : Sym3} (hB : B ∈ SymPosDef3) (D : Sym3) :
    ⟪(fderiv ℝ (sethHillStrain (-1)) B (zarembaJaumannOp B D) : Mat3), (D : Mat3)⟫_ℝ =
      (1 / 2 : ℝ) * ⟪(B : Mat3)⁻¹ * ((B : Mat3) * (D : Mat3) + (D : Mat3) * (B : Mat3)) *
        (B : Mat3)⁻¹, (D : Mat3)⟫_ℝ ∧
    ⟪(fderiv ℝ (sethHillStrain (-1)) B (zarembaJaumannOp B D) : Mat3), (D : Mat3)⟫_ℝ =
      (1 / 2 : ℝ) * (⟪(D : Mat3) * (B : Mat3)⁻¹, (D : Mat3)⟫_ℝ +
        ⟪(B : Mat3)⁻¹ * (D : Mat3), (D : Mat3)⟫_ℝ) := by
  have hu : IsUnit (B : Mat3).det :=
    isUnit_iff_ne_zero.mpr ((mem_symPosDef3_iff B).mp hB).det_pos.ne'
  have hf := coe_fderiv_sethHillStrain_neg_natCast (k := 1) le_rfl hB (zarembaJaumannOp B D)
  simp only [Nat.cast_one, mul_one, pow_one, Finset.range_one, Finset.sum_singleton, tsub_self,
    pow_zero, Matrix.one_mul, coe_zarembaJaumannOp_apply] at hf
  have h1 : ⟪(fderiv ℝ (sethHillStrain (-1)) B (zarembaJaumannOp B D) : Mat3), (D : Mat3)⟫_ℝ =
      (1 / 2 : ℝ) * ⟪(B : Mat3)⁻¹ * ((B : Mat3) * (D : Mat3) + (D : Mat3) * (B : Mat3)) *
        (B : Mat3)⁻¹, (D : Mat3)⟫_ℝ := by rw [hf, frobenius_inner_smul_left_real]
  refine ⟨h1, ?_⟩
  have hsimp : (B : Mat3)⁻¹ * ((B : Mat3) * (D : Mat3) + (D : Mat3) * (B : Mat3)) * (B : Mat3)⁻¹ =
      (D : Mat3) * (B : Mat3)⁻¹ + (B : Mat3)⁻¹ * (D : Mat3) := by
    calc (B : Mat3)⁻¹ * ((B : Mat3) * (D : Mat3) + (D : Mat3) * (B : Mat3)) * (B : Mat3)⁻¹
        = ((B : Mat3)⁻¹ * (B : Mat3)) * (D : Mat3) * (B : Mat3)⁻¹ +
            (B : Mat3)⁻¹ * (D : Mat3) * ((B : Mat3) * (B : Mat3)⁻¹) := by
              simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = (D : Mat3) * (B : Mat3)⁻¹ + (B : Mat3)⁻¹ * (D : Mat3) := by
            rw [Matrix.nonsing_inv_mul _ hu, Matrix.mul_nonsing_inv _ hu, Matrix.one_mul,
              Matrix.mul_one]
  rw [h1, hsimp, inner_add_left]

/-- Strict positivity of the repaired Almansi Zaremba–Jaumann pairing on `SymPosDef3`. -/
theorem zarembaJaumann_sethHill_neg_one_pos {B : Sym3} (hB : B ∈ SymPosDef3) {D : Sym3}
    (hD : D ≠ 0) :
    0 < (1 / 2 : ℝ) * (⟪(D : Mat3) * (B : Mat3)⁻¹, (D : Mat3)⟫_ℝ +
      ⟪(B : Mat3)⁻¹ * (D : Mat3), (D : Mat3)⟫_ℝ) := by
  rw [← (zarembaJaumann_sethHill_neg_one_inner hB D).2, sethHillStrain_def]
  exact zarembaJaumannOp_spatialStrain_rate_pos
    ((isSpatialStrainScale_iff _).mp (isSpatialStrainScale_sethHillScale (-1))).1 hB hD

/-- Counterexample to the omitted `1 / 2` prefactor in the Almansi Zaremba–Jaumann formula. -/
theorem errata_almansi_missing_half_disproof :
    let lhs := ⟪(fderiv ℝ (sethHillStrain (-1)) sym3One
      (zarembaJaumannOp sym3One sym3One) : Mat3), (sym3One : Mat3)⟫_ℝ
    let rhs := ⟪(sym3One : Mat3) * (sym3One : Mat3)⁻¹, (sym3One : Mat3)⟫_ℝ +
      ⟪(sym3One : Mat3)⁻¹ * (sym3One : Mat3), (sym3One : Mat3)⟫_ℝ
    sym3One ∈ SymPosDef3 ∧ (sym3One : Sym3) ≠ 0 ∧ lhs = 3 ∧ rhs = 6 ∧ lhs ≠ rhs := by
  intro lhs rhs
  have hlhs : lhs = 3 := by
    dsimp only [lhs]
    rw [(zarembaJaumann_sethHill_neg_one_inner sym3One_mem_symPosDef3 sym3One).2, coe_sym3One,
      mat3_inv_one, Matrix.mul_one, inner_one_one_mat3]; norm_num
  have hrhs : rhs = 6 := by
    dsimp only [rhs]; rw [coe_sym3One, mat3_inv_one, Matrix.mul_one, inner_one_one_mat3]; norm_num
  exact ⟨sym3One_mem_symPosDef3, sym3One_ne_zero, hlhs, hrhs, by linarith⟩

private lemma inv_pow_mul_pow_of_le {M : Mat3} (hu : IsUnit M.det) {a b : ℕ} (hab : b ≤ a) :
    (M⁻¹) ^ a * M ^ b = (M⁻¹) ^ (a - b) := by
  let u : Mat3ˣ := ⟨M, M⁻¹, Matrix.mul_nonsing_inv M hu, Matrix.nonsing_inv_mul M hu⟩
  change (↑u⁻¹ : Mat3) ^ a * (↑u : Mat3) ^ b = (↑u⁻¹ : Mat3) ^ (a - b)
  rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
    ← Units.val_mul]
  congr 1
  conv_lhs => rw [← Nat.sub_add_cancel hab, pow_add, mul_assoc, inv_pow u b, inv_mul_cancel,
    mul_one]
private lemma pow_mul_inv_pow_of_le {M : Mat3} (hu : IsUnit M.det) {a b : ℕ} (hab : b ≤ a) :
    M ^ b * (M⁻¹) ^ a = (M⁻¹) ^ (a - b) := by
  let u : Mat3ˣ := ⟨M, M⁻¹, Matrix.mul_nonsing_inv M hu, Matrix.nonsing_inv_mul M hu⟩
  change (↑u : Mat3) ^ b * (↑u⁻¹ : Mat3) ^ a = (↑u⁻¹ : Mat3) ^ (a - b)
  rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
    ← Units.val_mul]
  congr 1
  conv_lhs => rw [← Nat.add_sub_cancel' hab, pow_add, ← mul_assoc, inv_pow u b, mul_inv_cancel,
    one_mul]

/-- Repaired Zaremba–Jaumann rate pairing for `sethHillStrain (-(k : ℝ))` (`1 ≤ k`). -/
theorem zarembaJaumann_sethHill_neg_natCast_inner {k : ℕ} (hk : 1 ≤ k) {B : Sym3}
    (hB : B ∈ SymPosDef3) (D : Sym3) :
    ⟪(fderiv ℝ (sethHillStrain (-(k : ℝ))) B (zarembaJaumannOp B D) : Mat3), (D : Mat3)⟫_ℝ =
      (1 / (2 * (k : ℝ))) * ⟪((B : Mat3) ^ k)⁻¹ *
        (∑ i ∈ Finset.range k, (B : Mat3) ^ i *
          ((B : Mat3) * (D : Mat3) + (D : Mat3) * (B : Mat3)) * (B : Mat3) ^ (k - 1 - i)) *
        ((B : Mat3) ^ k)⁻¹, (D : Mat3)⟫_ℝ ∧
    ⟪(fderiv ℝ (sethHillStrain (-(k : ℝ))) B (zarembaJaumannOp B D) : Mat3), (D : Mat3)⟫_ℝ =
      (1 / (2 * (k : ℝ))) * ⟪∑ i ∈ Finset.range k,
        (((B : Mat3)⁻¹) ^ (k - 1 - i) * (D : Mat3) * ((B : Mat3)⁻¹) ^ (i + 1) +
          ((B : Mat3)⁻¹) ^ (k - i) * (D : Mat3) * ((B : Mat3)⁻¹) ^ i), (D : Mat3)⟫_ℝ := by
  have hu : IsUnit (B : Mat3).det :=
    isUnit_iff_ne_zero.mpr ((mem_symPosDef3_iff B).mp hB).det_pos.ne'
  have hpow_inv : ((B : Mat3) ^ k)⁻¹ = ((B : Mat3)⁻¹) ^ k :=
    Matrix.inv_eq_right_inv
      (by simpa only [tsub_self, pow_zero] using pow_mul_inv_pow_of_le hu le_rfl)
  rw [coe_fderiv_sethHillStrain_neg_natCast hk hB (zarembaJaumannOp B D),
    frobenius_inner_smul_left_real, coe_zarembaJaumannOp_apply]
  refine ⟨rfl, ?_⟩; congr 2; rw [hpow_inv, Matrix.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i < k := Finset.mem_range.mp hi
  have hexp2 : k - (i + 1) = k - 1 - i := by omega
  have hexp3 : k - (k - 1 - i) = i + 1 := by omega
  have hexp4 : k - (k - i) = i := by omega
  rw [zj_pow_summand_eq hik B D, Matrix.mul_add, Matrix.add_mul]
  have ht1 : ((B : Mat3)⁻¹) ^ k * ((B : Mat3) ^ (i + 1) * (D : Mat3) * (B : Mat3) ^ (k - 1 - i)) *
      ((B : Mat3)⁻¹) ^ k = (((B : Mat3)⁻¹) ^ k * (B : Mat3) ^ (i + 1)) * (D : Mat3) *
        ((B : Mat3) ^ (k - 1 - i) * ((B : Mat3)⁻¹) ^ k) := by simp only [Matrix.mul_assoc]
  have ht2 : ((B : Mat3)⁻¹) ^ k * ((B : Mat3) ^ i * (D : Mat3) * (B : Mat3) ^ (k - i)) *
      ((B : Mat3)⁻¹) ^ k = (((B : Mat3)⁻¹) ^ k * (B : Mat3) ^ i) * (D : Mat3) *
        ((B : Mat3) ^ (k - i) * ((B : Mat3)⁻¹) ^ k) := by simp only [Matrix.mul_assoc]
  rw [ht1, ht2, inv_pow_mul_pow_of_le hu (by omega), pow_mul_inv_pow_of_le hu (by omega),
    inv_pow_mul_pow_of_le hu (by omega), pow_mul_inv_pow_of_le hu (by omega), hexp2, hexp3, hexp4]

/-- Strict positivity of the repaired negative-integer Seth–Hill Zaremba–Jaumann pairing. -/
theorem zarembaJaumann_sethHill_neg_natCast_pos {k : ℕ} (hk : 1 ≤ k) {B : Sym3}
    (hB : B ∈ SymPosDef3) {D : Sym3} (hD : D ≠ 0) :
    0 < (1 / (2 * (k : ℝ))) * ⟪∑ i ∈ Finset.range k,
      (((B : Mat3)⁻¹) ^ (k - 1 - i) * (D : Mat3) * ((B : Mat3)⁻¹) ^ (i + 1) +
        ((B : Mat3)⁻¹) ^ (k - i) * (D : Mat3) * ((B : Mat3)⁻¹) ^ i), (D : Mat3)⟫_ℝ := by
  rw [← (zarembaJaumann_sethHill_neg_natCast_inner hk hB D).2, sethHillStrain_def]
  exact zarembaJaumannOp_spatialStrain_rate_pos
    ((isSpatialStrainScale_iff _).mp (isSpatialStrainScale_sethHillScale (-(k : ℝ)))).1 hB hD

/-- Counterexample to `Finset.range (k + 1)` in the negative-integer Zaremba–Jaumann sum. -/
theorem errata_neg_pow_upper_index_disproof :
    let lhs := ⟪(fderiv ℝ (sethHillStrain (-((1 : ℕ) : ℝ))) sym3One
      (zarembaJaumannOp sym3One sym3One) : Mat3), (sym3One : Mat3)⟫_ℝ
    let rhs := (1 / (2 * ((1 : ℕ) : ℝ))) * ⟪((sym3One : Mat3) ^ 1)⁻¹ *
      (∑ i ∈ Finset.range (1 + 1), (sym3One : Mat3) ^ i *
        ((sym3One : Mat3) * (sym3One : Mat3) + (sym3One : Mat3) * (sym3One : Mat3)) *
        (sym3One : Mat3) ^ (1 - i)) * ((sym3One : Mat3) ^ 1)⁻¹, (sym3One : Mat3)⟫_ℝ
    sym3One ∈ SymPosDef3 ∧ (sym3One : Sym3) ≠ 0 ∧ lhs = 3 ∧ rhs = 6 ∧ lhs ≠ rhs := by
  intro lhs rhs
  have hlhs : lhs = 3 := by
    simpa only [lhs, Nat.cast_one] using errata_almansi_missing_half_disproof.2.2.1
  have hrhs : rhs = 6 := by
    dsimp only [rhs]
    simp only [Nat.cast_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      coe_sym3One, one_pow, mat3_inv_one, Matrix.one_mul, Matrix.mul_one]
    rw [inner_add_left, inner_add_left, inner_one_one_mat3]; norm_num
  exact ⟨sym3One_mem_symPosDef3, sym3One_ne_zero, hlhs, hrhs, by linarith⟩

end Papers.arxiv_2409_19707
