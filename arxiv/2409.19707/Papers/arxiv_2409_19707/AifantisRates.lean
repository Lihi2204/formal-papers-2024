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

public import Papers.arxiv_2409_19707.EigenprojectionStiffness
public import Papers.arxiv_2409_19707.StiffnessPositivity

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Aifantis Corotational Rates, Cayley–Hamilton Reduction, and Positivity

Formalization of the Aifantis spin tensor, Examples 3.2 and 3.3 (`\eqref{eqfirstaif}`,
`\eqref{eqkorob01}`–`\eqref{eqkorob03}`, `\eqref{eqaifantis02}`), the `3 × 3` Cayley–Hamilton
inverse formula, Section 3.3 non-ratio observation (`\eqref{eqkorob04}`–`\eqref{eqkorob05}`,
`pos_cor_1_2509.tex:1706`), and Section 3.4 Items 5–6 positivity and invertibility
(`arXiv:2409.19707v1`), formalized under standard Lean axioms. Tensorial continuity wrt `V` for
`Aif,1` and `Aif,2` (Remark 3.4) is established in `SpinContinuity.lean`.

## Source correspondence

- Section 3.1 (`pos_cor_1_2509.tex`, `\eqref{eqfirstaif}`, `\eqref{eqkorob01}`–`\eqref{eqkorob02}`):
  `aifantisRelativeSpin`, `isMaterialRelativeSpin_aifantisRelativeSpin`, `aifantisIsoStress1`,
  `aifantisRelativeSpin_one_eq_materialRelativeSpin3`, `isTotallyPositiveWeights_aifantis1`,
  `adCommutator_symPosDef3_eq_sum_eigenProjection`, `aifantis1SpinKernel`,
  `aifantisRelativeSpin_one_eq_eigenRelativeSpin`, `aifantis1SpinKernel_not_ratio`.
- Section 3.1 (`pos_cor_1_2509.tex`, `\eqref{eqaifantis02}`, `\eqref{eqkorob03}`) & Section 3.3
  (`pos_cor_1_2509.tex:1706`): `mat3_cayley_hamilton`, `mat3_inv_eq_cayley_hamilton`,
  `aifantisIsoStress2`, `aifantisRelativeSpin_two_eq_materialRelativeSpin3`,
  `not_isTotallyPositiveWeights_aifantis2`, `adCommutator_inv_symPosDef3_eq_sum_eigenProjection`,
  `aifantis2SpinKernel`, `aifantisRelativeSpin_two_eq_eigenRelativeSpin`,
  `aifantis2SpinKernel_not_ratio`.
- Section 3.4 Items 5–6 (`pos_cor_1_2509.tex`, lines 1782–1799):
  `eigenZCoeff_aifantis1_pos`, `isPositiveCorotationalOp_aifantis1`,
  `isInvertibleCorotationalOp_aifantis1`, `eigenZCoeff_aifantis2_pos`,
  `isPositiveCorotationalOp_aifantis2`, `isInvertibleCorotationalOp_aifantis2`,
  `materialStiffnessOp_aifantis1_eq_eigenStiffnessOp`,
  `materialStiffnessOp_aifantis2_eq_eigenStiffnessOp`, `aifantis2_positive_not_totallyPositive`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_19707

open scoped Matrix MatrixOrder Matrix.Norms.Frobenius InnerProductSpace

/-! ### Private Helpers -/

private lemma conj_mat3_mul (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (X Y : Mat3) :
    ((Q : Mat3) * X * (Q : Mat3)ᵀ) * ((Q : Mat3) * Y * (Q : Mat3)ᵀ) =
      (Q : Mat3) * (X * Y) * (Q : Mat3)ᵀ := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Q : Mat3)ᵀ (Q : Mat3) (Y * (Q : Mat3)ᵀ),
    mem_orthogonalGroup_fin3_iff'.mp Q.2, Matrix.one_mul]

private lemma det_conjSym3 (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (B : Sym3) :
    (conjSym3 (Q : Mat3) B : Mat3).det = (B : Mat3).det := by
  have hdetQ : (Q : Mat3).det * (Q : Mat3)ᵀ.det = 1 := by
    rw [← Matrix.det_mul, mem_orthogonalGroup_fin3_iff.mp Q.2, Matrix.det_one]
  rw [coe_conjSym3, Matrix.det_mul, Matrix.det_mul]
  calc (Q : Mat3).det * (B : Mat3).det * (Q : Mat3)ᵀ.det
      = (B : Mat3).det * ((Q : Mat3).det * (Q : Mat3)ᵀ.det) := by ring
    _ = (B : Mat3).det := by rw [hdetQ, mul_one]

private noncomputable def unitDetSym3Mat (B : Sym3) : Mat3 :=
  ((B : Mat3).det ^ (-(1 / 3 : ℝ))) • (B : Mat3)

private lemma unitDetSym3Mat_smul_of_pos {B : Sym3} (hB : B ∈ SymPosDef3) {α : ℝ}
    (hα : 0 < α) : unitDetSym3Mat (α • B) = unitDetSym3Mat B := by
  have hdet_pos : 0 < (B : Mat3).det := ((mem_symPosDef3_iff B).mp hB).det_pos
  have hcoe : ((α • B : Sym3) : Mat3) = α • (B : Mat3) := rfl
  have hdet_smul : (α • (B : Mat3)).det = α ^ (3 : ℕ) * (B : Mat3).det := by
    rw [Matrix.det_smul, Fintype.card_fin]
  have hrpow_α : (α ^ (3 : ℕ)) ^ (-(1 / 3 : ℝ)) = α⁻¹ := by
    rw [← Real.rpow_natCast α 3, ← Real.rpow_mul hα.le]
    norm_num; exact Real.rpow_neg_one α
  dsimp only [unitDetSym3Mat]
  rw [hcoe, hdet_smul, Real.mul_rpow (pow_pos hα 3).le hdet_pos.le, hrpow_α, smul_smul]
  congr 1; field_simp [hα.ne']

private lemma det_sq_smul_rpow_one_third {B : Sym3} (hB : B ∈ SymPosDef3) {α : ℝ} (hα : 0 < α) :
    ((α ^ 2 • B : Sym3) : Mat3).det ^ (1 / 3 : ℝ) = α ^ 2 * (B : Mat3).det ^ (1 / 3 : ℝ) := by
  have hdet_pos : 0 < (B : Mat3).det := ((mem_symPosDef3_iff B).mp hB).det_pos
  have hcoe : ((α ^ 2 • B : Sym3) : Mat3) = α ^ 2 • (B : Mat3) := rfl
  have hrpow_α : ((α ^ 2) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) = α ^ 2 := by
    rw [← pow_mul, ← Real.rpow_natCast α 6, ← Real.rpow_mul hα.le]; norm_num
  rw [hcoe, Matrix.det_smul, Fintype.card_fin,
    Real.mul_rpow (pow_pos (pow_pos hα 2) 3).le hdet_pos.le, hrpow_α]

private lemma skewPartSkew3_sq_mul_sym3_eq (B D : Sym3) :
    (skewPartSkew3 ((B : Mat3) ^ 2 * (D : Mat3)) : Mat3) =
      (1 / 2 : ℝ) • ((B : Mat3) ^ 2 * (D : Mat3) - (D : Mat3) * (B : Mat3) ^ 2) := by
  rw [coe_skewPartSkew3, Matrix.infinitesimalRotation_def, Matrix.transpose_mul,
    Matrix.transpose_pow, sym3_coe_transpose, sym3_coe_transpose]

private lemma commutator_eigenProjection_of_absorb {V : Sym3} {S : Mat3}
    {c : Fin (eigenIndex V) → ℝ}
    (hL : ∀ i : Fin (eigenIndex V), S * (eigenProjection V i : Mat3) =
      c i • (eigenProjection V i : Mat3))
    (hR : ∀ i : Fin (eigenIndex V), (eigenProjection V i : Mat3) * S =
      c i • (eigenProjection V i : Mat3))
    (D : Sym3) :
    S * (D : Mat3) - (D : Mat3) * S =
      ∑ i : Fin (eigenIndex V), ∑ j ∈ Finset.univ.erase i, (c i - c j) •
        ((eigenProjection V i : Mat3) * (D : Mat3) * (eigenProjection V j : Mat3)) := by
  conv_lhs => rw [mat3_eq_sum_diag_add_sum_offDiag_eigenProjection V (D : Mat3)]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Finset.sum_mul]
  have hdiag : ∑ i : Fin (eigenIndex V),
      S * ((eigenProjection V i : Mat3) * (D : Mat3) * (eigenProjection V i : Mat3)) =
      ∑ i : Fin (eigenIndex V),
        ((eigenProjection V i : Mat3) * (D : Mat3) * (eigenProjection V i : Mat3)) * S := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc S (eigenProjection V i : Mat3), hL i, Matrix.smul_mul, hR i,
      Matrix.mul_smul, Matrix.mul_smul]
  have hoffL : ∑ i : Fin (eigenIndex V), ∑ j ∈ Finset.univ.erase i,
      S * ((eigenProjection V i : Mat3) * (D : Mat3) * (eigenProjection V j : Mat3)) =
      ∑ i : Fin (eigenIndex V), ∑ j ∈ Finset.univ.erase i, c i •
        ((eigenProjection V i : Mat3) * (D : Mat3) * (eigenProjection V j : Mat3)) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hL i, Matrix.smul_mul, Matrix.smul_mul]
  have hoffR : ∑ i : Fin (eigenIndex V), ∑ j ∈ Finset.univ.erase i,
      ((eigenProjection V i : Mat3) * (D : Mat3) * (eigenProjection V j : Mat3)) * S =
      ∑ i : Fin (eigenIndex V), ∑ j ∈ Finset.univ.erase i, c j •
        ((eigenProjection V i : Mat3) * (D : Mat3) * (eigenProjection V j : Mat3)) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hR j, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.mul_assoc]
  rw [hdiag, hoffL, hoffR, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ (sub_smul _ _ _).symm

private lemma det_diagSym3 (d : Fin 3 → ℝ) : (diagSym3 d : Mat3).det = d 0 * d 1 * d 2 := by
  rw [coe_diagSym3, Matrix.det_diagonal, Fin.prod_univ_three, mul_assoc]

private lemma rpow_eight_one_third : (8 : ℝ) ^ (1 / 3 : ℝ) = 2 := by
  have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
  rw [h8, ← Real.rpow_natCast (2 : ℝ) 3, ← Real.rpow_mul (by norm_num)]; norm_num

/-! ### Section 3.1: Aifantis General Spin and Example 3.2 -/

/-- Aifantis relative spin `Υ̃(B, D) = 2 ζ sk(σ^iso(B) D) = ζ [σ^iso(B), D]` in `Skew3`. -/
noncomputable def aifantisRelativeSpin (ζ : ℝ) (σIso : Sym3 → Sym3) (B D : Sym3) : Skew3 :=
  (2 * ζ) • skewPartSkew3 ((σIso B : Mat3) * (D : Mat3))
theorem aifantisRelativeSpin_def : aifantisRelativeSpin = fun (ζ : ℝ) (σIso : Sym3 → Sym3)
    (B D : Sym3) ↦ (2 * ζ) • skewPartSkew3 ((σIso B : Mat3) * (D : Mat3)) := by rfl
@[simp, grind =] theorem aifantisRelativeSpin_apply (ζ : ℝ) (σIso : Sym3 → Sym3) (B D : Sym3) :
    aifantisRelativeSpin ζ σIso B D = (2 * ζ) • skewPartSkew3 ((σIso B : Mat3) * (D : Mat3)) := by
  rfl
/-- Commutator representation `ζ • (σ^iso(B) * D - D * σ^iso(B))` of `aifantisRelativeSpin`. -/
theorem coe_aifantisRelativeSpin_eq_commutator (ζ : ℝ) (σIso : Sym3 → Sym3) (B D : Sym3) :
    (aifantisRelativeSpin ζ σIso B D : Mat3) =
      ζ • ((σIso B : Mat3) * (D : Mat3) - (D : Mat3) * (σIso B : Mat3)) := by
  rw [aifantisRelativeSpin_apply]
  change (2 * ζ) • (skewPartSkew3 ((σIso B : Mat3) * (D : Mat3)) : Mat3) = _
  rw [coe_skewPartSkew3_mul_sym3, Matrix.adCommutator_apply, smul_smul]; congr 1; ring
/-- Any isotropic degree-`0` homogeneous stress `σIso` on `SymPosDef3` generates a genuine
Xiao–Bruhns–Meyers material relative spin via `aifantisRelativeSpin ζ σIso`. -/
theorem isMaterialRelativeSpin_aifantisRelativeSpin (ζ : ℝ) {σIso : Sym3 → Sym3}
    (hiso : IsIsotropicOnPosDef σIso)
    (hhom : ∀ B ∈ SymPosDef3, ∀ α : ℝ, 0 < α → σIso (α • B) = σIso B) :
    IsMaterialRelativeSpin (aifantisRelativeSpin ζ σIso) := by
  refine (isMaterialRelativeSpin_iff _).mpr ⟨(isIsotropicRelativeSpin_iff _).mpr fun Q B hB D ↦ ?_,
    fun B _ ↦ ⟨{
      toFun := aifantisRelativeSpin ζ σIso B
      map_add' := fun D₁ D₂ ↦ Subtype.ext <| by
        ext i j; simp only [AddSubgroup.coe_add, coe_aifantisRelativeSpin_eq_commutator,
          Matrix.mul_add, Matrix.add_mul, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul]; ring
      map_smul' := fun c D ↦ Subtype.ext <| by
        have hcS : ((c • D : Sym3) : Mat3) = c • (D : Mat3) := rfl
        have hcK (X : Skew3) : ((c • X : Skew3) : Mat3) = c • (X : Mat3) := rfl
        rw [RingHom.id_apply, hcK, coe_aifantisRelativeSpin_eq_commutator,
          coe_aifantisRelativeSpin_eq_commutator, hcS, Matrix.mul_smul, Matrix.smul_mul,
          ← smul_sub, smul_comm]
    }, fun _ ↦ rfl⟩,
    fun B hB α hα D ↦ Subtype.ext <| by
      rw [coe_aifantisRelativeSpin_eq_commutator, coe_aifantisRelativeSpin_eq_commutator,
        hhom B hB α hα]⟩
  rw [coe_aifantisRelativeSpin_eq_commutator, coe_aifantisRelativeSpin_eq_commutator,
    (isIsotropicOnPosDef_iff _).mp hiso Q B hB, coe_conjSym3, conj_mat3_mul, conj_mat3_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul]

/-- First isochoric Cauchy-elastic stress law `σ^iso(B) = (det B)^(-1/3) B - 1` (Example 3.2). -/
noncomputable def aifantisIsoStress1 (B : Sym3) : Sym3 :=
  ((B : Mat3).det ^ (-(1 / 3 : ℝ))) • B - sym3One
theorem aifantisIsoStress1_def :
    aifantisIsoStress1 = fun B : Sym3 ↦ ((B : Mat3).det ^ (-(1 / 3 : ℝ))) • B - sym3One := by rfl
@[simp, grind =] theorem coe_aifantisIsoStress1 (B : Sym3) :
    (aifantisIsoStress1 B : Mat3) = ((B : Mat3).det ^ (-(1 / 3 : ℝ))) • (B : Mat3) - 1 := by
  rw [aifantisIsoStress1, AddSubgroup.coe_sub, coe_sym3One]; rfl
/-- Isotropy of `aifantisIsoStress1` on `SymPosDef3`. -/
theorem isIsotropicOnPosDef_aifantisIsoStress1 : IsIsotropicOnPosDef aifantisIsoStress1 := by
  rw [isIsotropicOnPosDef_iff]; intro Q B _
  rw [coe_aifantisIsoStress1, coe_aifantisIsoStress1, det_conjSym3 Q B, coe_conjSym3,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, mem_orthogonalGroup_fin3_iff.mp Q.2,
    Matrix.mul_smul, Matrix.smul_mul]
/-- Degree-`0` positive homogeneity of `aifantisIsoStress1` on `SymPosDef3`. -/
theorem aifantisIsoStress1_smul_of_pos {B : Sym3} (hB : B ∈ SymPosDef3) {α : ℝ} (hα : 0 < α) :
    aifantisIsoStress1 (α • B) = aifantisIsoStress1 B := Subtype.ext <| by
  rw [coe_aifantisIsoStress1, coe_aifantisIsoStress1]
  simpa only [unitDetSym3Mat] using congrArg (· - (1 : Mat3)) (unitDetSym3Mat_smul_of_pos hB hα)
/-- The first Aifantis relative spin belongs to the Xiao–Bruhns–Meyers material spin family. -/
theorem isMaterialRelativeSpin_aifantis1 (ζ : ℝ) :
    IsMaterialRelativeSpin (aifantisRelativeSpin ζ aifantisIsoStress1) :=
  isMaterialRelativeSpin_aifantisRelativeSpin ζ isIsotropicOnPosDef_aifantisIsoStress1
    fun _ hB _ hα ↦ aifantisIsoStress1_smul_of_pos hB hα
/-- Unconditional three-term spin form of `aifantisRelativeSpin ζ aifantisIsoStress1`. -/
theorem aifantisRelativeSpin_one_eq_materialRelativeSpin3_negPow (ζ : ℝ) (B D : Sym3) :
    aifantisRelativeSpin ζ aifantisIsoStress1 B D =
      materialRelativeSpin3 (2 * ζ * (B : Mat3).det ^ (-(1 / 3 : ℝ))) 0 0 B D := Subtype.ext <| by
  rw [coe_aifantisRelativeSpin_eq_commutator, coe_aifantisIsoStress1,
    coe_materialRelativeSpin3_eq_sum, coe_skewPartSkew3_mul_sym3, Matrix.adCommutator_apply]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, zero_smul, add_zero, sub_sub_sub_cancel_right, ← smul_sub, smul_smul]
  congr 1; ring
/-- Three-term representation `ν₁ = 2 ζ / (det B)^(1/3)`, `ν₂ = ν₃ = 0` of the first Aifantis
relative spin on `SymPosDef3` (`\eqref{eqfirstaif}`). -/
theorem aifantisRelativeSpin_one_eq_materialRelativeSpin3 (ζ : ℝ) {B : Sym3}
    (hB : B ∈ SymPosDef3) (D : Sym3) :
    aifantisRelativeSpin ζ aifantisIsoStress1 B D =
      materialRelativeSpin3 (2 * ζ / (B : Mat3).det ^ (1 / 3 : ℝ)) 0 0 B D := by
  have hneg : (B : Mat3).det ^ (-(1 / 3 : ℝ)) = ((B : Mat3).det ^ (1 / 3 : ℝ))⁻¹ :=
    Real.rpow_neg ((mem_symPosDef3_iff B).mp hB).det_pos.le (1 / 3 : ℝ)
  rw [aifantisRelativeSpin_one_eq_materialRelativeSpin3_negPow, hneg, ← div_eq_mul_inv]
/-- For `ζ ≥ 0`, the first Aifantis rate has totally positive material-spin weights. -/
theorem isTotallyPositiveWeights_aifantis1 {ζ : ℝ} (hζ : 0 ≤ ζ) :
    IsTotallyPositiveWeights (fun B ↦ 2 * ζ / (B : Mat3).det ^ (1 / 3 : ℝ))
      (fun _ ↦ 0) (fun _ ↦ 0) := by
  rw [isTotallyPositiveWeights_iff]; intro B hB
  exact ⟨div_nonneg (mul_nonneg zero_le_two hζ)
    (Real.rpow_nonneg ((mem_symPosDef3_iff B).mp hB).det_pos.le _), le_rfl, le_rfl⟩

/-- Eigenprojection expansion `[B, D] = ∑_{i ≠ j} (λ_i² - λ_j²) V_i D V_j` on `SymPosDef3`
(`\eqref{eqkorob02}`). -/
theorem adCommutator_symPosDef3_eq_sum_eigenProjection {B : Sym3} (hB : B ∈ SymPosDef3)
    (D : Sym3) :
    let V := leftStretchOfSym3 B
    (B : Mat3) * (D : Mat3) - (D : Mat3) * (B : Mat3) =
      ∑ i : Fin (eigenIndex V), ∑ j ∈ Finset.univ.erase i,
        (distinctEigenvalue V i ^ 2 - distinctEigenvalue V j ^ 2) •
          ((eigenProjection V i : Mat3) * (D : Mat3) * (eigenProjection V j : Mat3)) :=
  commutator_eigenProjection_of_absorb
    (mul_coe_eigenProjection_leftStretchOfSym3 hB)
    (coe_eigenProjection_leftStretchOfSym3_mul hB) D

/-- Scalar eigenprojection kernel `g_1(x, y) = (ζ / (det B)^(1/3)) (x² - y²)` for Example 3.2. -/
noncomputable def aifantis1SpinKernel (ζ : ℝ) (B : Sym3) (x y : ℝ) : ℝ :=
  (ζ / (B : Mat3).det ^ (1 / 3 : ℝ)) * (x ^ 2 - y ^ 2)
theorem aifantis1SpinKernel_def (ζ : ℝ) (B : Sym3) :
    aifantis1SpinKernel ζ B = fun x y ↦ (ζ / (B : Mat3).det ^ (1 / 3 : ℝ)) * (x ^ 2 - y ^ 2) := by
  rfl
@[simp, grind =] theorem aifantis1SpinKernel_apply (ζ : ℝ) (B : Sym3) (x y : ℝ) :
    aifantis1SpinKernel ζ B x y = (ζ / (B : Mat3).det ^ (1 / 3 : ℝ)) * (x ^ 2 - y ^ 2) := by rfl
/-- Antisymmetry `g_1(y, x) = -g_1(x, y)` of `aifantis1SpinKernel ζ B`. -/
theorem aifantis1SpinKernel_antisymm (ζ : ℝ) (B : Sym3) (x y : ℝ) :
    aifantis1SpinKernel ζ B y x = -aifantis1SpinKernel ζ B x y := by
  rw [aifantis1SpinKernel_apply, aifantis1SpinKernel_apply]; ring
/-- Joint degree-`0` positive homogeneity of `aifantis1SpinKernel` under
`(B, x, y) ↦ (α² B, α x, α y)` (`V ↦ α V`) on `SymPosDef3`. -/
theorem aifantis1SpinKernel_smul_of_pos (ζ : ℝ) {B : Sym3} (hB : B ∈ SymPosDef3) {α : ℝ}
    (hα : 0 < α) (x y : ℝ) :
    aifantis1SpinKernel ζ (α ^ 2 • B) (α * x) (α * y) = aifantis1SpinKernel ζ B x y := by
  rw [aifantis1SpinKernel_apply, aifantis1SpinKernel_apply, det_sq_smul_rpow_one_third hB hα]
  field_simp [hα.ne']
/-- For fixed `B ∈ SymPosDef3` and `ζ ≠ 0`, the two-argument slice `aifantis1SpinKernel ζ B` is
homogeneous of degree `2` rather than `0`, so it does not satisfy `IsEigenSpinKernel`. -/
theorem not_isEigenSpinKernel_aifantis1SpinKernel {ζ : ℝ} (hζ : ζ ≠ 0) {B : Sym3}
    (hB : B ∈ SymPosDef3) : ¬ IsEigenSpinKernel (aifantis1SpinKernel ζ B) := by
  intro hg
  have h2 := ((isEigenSpinKernel_iff _).mp hg).2 2 (by norm_num) 1 zero_lt_one 2 (by norm_num)
  rw [aifantis1SpinKernel_apply, aifantis1SpinKernel_apply] at h2
  have hden : (B : Mat3).det ^ (1 / 3 : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos ((mem_symPosDef3_iff B).mp hB).det_pos _).ne'
  have hnum : ζ / (B : Mat3).det ^ (1 / 3 : ℝ) ≠ 0 := div_ne_zero hζ hden
  have hsub : (ζ / (B : Mat3).det ^ (1 / 3 : ℝ)) * ((2 * 2) ^ 2 - (2 * 1) ^ 2) -
      (ζ / (B : Mat3).det ^ (1 / 3 : ℝ)) * (2 ^ 2 - 1 ^ 2) = 0 := sub_eq_zero.mpr h2
  have hmul : (ζ / (B : Mat3).det ^ (1 / 3 : ℝ)) * 9 = 0 := by linarith
  exact absurd ((mul_eq_zero.mp hmul).resolve_right (by norm_num)) hnum
/-- Continuity of `(x, y) ↦ aifantis1SpinKernel ζ B x y` on `ℝ × ℝ` (and hence on `(0, ∞)²`). -/
theorem continuous_aifantis1SpinKernel (ζ : ℝ) (B : Sym3) :
    Continuous (fun p : ℝ × ℝ ↦ aifantis1SpinKernel ζ B p.1 p.2) := by
  simp only [aifantis1SpinKernel_apply]
  exact continuous_const.mul ((continuous_fst.pow 2).sub (continuous_snd.pow 2))
/-- Eigenprojection relative-spin form of `aifantisRelativeSpin ζ aifantisIsoStress1` on
`SymPosDef3`. -/
theorem aifantisRelativeSpin_one_eq_eigenRelativeSpin (ζ : ℝ) {B : Sym3} (hB : B ∈ SymPosDef3)
    (D : Sym3) :
    aifantisRelativeSpin ζ aifantisIsoStress1 B D =
      eigenRelativeSpin (aifantis1SpinKernel ζ B) (leftStretchOfSym3 B) D := Subtype.ext <| by
  have hV : leftStretchOfSym3 B ∈ SymPosDef3 := (leftStretchOfSym3_mem_symPosDef3_iff B).mpr hB
  have hneg : (B : Mat3).det ^ (-(1 / 3 : ℝ)) = ((B : Mat3).det ^ (1 / 3 : ℝ))⁻¹ :=
    Real.rpow_neg ((mem_symPosDef3_iff B).mp hB).det_pos.le (1 / 3 : ℝ)
  rw [coe_aifantisRelativeSpin_eq_commutator, coe_aifantisIsoStress1,
    coe_eigenRelativeSpin_of_antisymm (fun x _ y _ ↦ aifantis1SpinKernel_antisymm ζ B x y) hV D]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, sub_sub_sub_cancel_right, ← smul_sub]
  rw [adCommutator_symPosDef3_eq_sum_eigenProjection hB D, smul_smul, hneg, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_smul, aifantis1SpinKernel_apply]; congr 1
/-- Remark (`pos_cor_1_2509.tex:1706`): for `ζ ≠ 0`, `aifantis1SpinKernel` cannot be expressed as a
single-ratio function `gRatio (x / y)` independent of `B`. -/
theorem aifantis1SpinKernel_not_ratio {ζ : ℝ} (hζ : ζ ≠ 0) :
    ¬ ∃ gRatio : ℝ → ℝ, ∀ B ∈ SymPosDef3, ∀ x > 0, ∀ y > 0,
      aifantis1SpinKernel ζ B x y = gRatio (x / y) := by
  rintro ⟨gRatio, hg⟩
  let B₂ : Sym3 := diagSym3 ![8, 1, 1]
  have hB₂ : B₂ ∈ SymPosDef3 := (diagSym3_mem_symPosDef3_iff _).mpr fun i ↦ by
    fin_cases i <;> norm_num
  have h1 := hg sym3One sym3One_mem_symPosDef3 2 (by norm_num) 1 zero_lt_one
  have h2 := hg B₂ hB₂ 2 (by norm_num) 1 zero_lt_one
  have hdet1 : (sym3One : Mat3).det = 1 := by rw [coe_sym3One, Matrix.det_one]
  have hdet2 : (B₂ : Mat3).det = 8 := by dsimp [B₂]; rw [det_diagSym3]; norm_num
  rw [aifantis1SpinKernel_apply, hdet1, Real.one_rpow] at h1
  rw [aifantis1SpinKernel_apply, hdet2, rpow_eight_one_third] at h2
  have heq : (ζ / 1) * (2 ^ 2 - 1 ^ 2) = (ζ / 2) * (2 ^ 2 - 1 ^ 2) := h1.trans h2.symm
  exact hζ (by linarith)

/-! ### Section 3.1: `3 × 3` Cayley–Hamilton Identity and Example 3.3 -/

/-- Quadratic adjugate identity `adj(B) = B² - tr(B) B + tr(adj B) 1` for `B : Mat3`. -/
theorem mat3_adjugate_eq (B : Mat3) :
    B.adjugate = B ^ 2 - B.trace • B + B.adjugate.trace • (1 : Mat3) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.adjugate_fin_three, Matrix.trace, sq, Matrix.mul_apply, Fin.sum_univ_three] <;>
    ring
/-- Cayley–Hamilton theorem `B³ - tr(B) B² + tr(adj B) B - det(B) 1 = 0` for `3 × 3` real
matrices. -/
theorem mat3_cayley_hamilton (B : Mat3) :
    B ^ 3 - B.trace • B ^ 2 + B.adjugate.trace • B - B.det • (1 : Mat3) = 0 := by
  have hadj : B * B.adjugate = B.det • (1 : Mat3) := Matrix.mul_adjugate B
  have hmul : B * (B ^ 2 - B.trace • B + B.adjugate.trace • (1 : Mat3)) = B.det • (1 : Mat3) := by
    rwa [← mat3_adjugate_eq]
  rw [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
    ← pow_succ', ← sq] at hmul
  rw [hmul, sub_self]
/-- Cayley–Hamilton inverse formula `B⁻¹ = (det B)⁻¹ • (B² - tr(B) B + tr(adj B) 1)` for
invertible `B : Mat3`. -/
theorem mat3_inv_eq_cayley_hamilton {B : Mat3} (hB : B.det ≠ 0) :
    B⁻¹ = B.det⁻¹ • (B ^ 2 - B.trace • B + B.adjugate.trace • (1 : Mat3)) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.mul_smul, ← mat3_adjugate_eq, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hB,
    one_smul]

/-- Second isochoric Cauchy-elastic stress law
`σ^iso(B) = (det B)^(-1/3) B - ((det B)^(-1/3) B)⁻¹` (Example 3.3). -/
noncomputable def aifantisIsoStress2 (B : Sym3) : Sym3 :=
  symPartSym3 (unitDetSym3Mat B - (unitDetSym3Mat B)⁻¹)
theorem aifantisIsoStress2_def : aifantisIsoStress2 = fun B : Sym3 ↦
    symPartSym3 (((B : Mat3).det ^ (-(1 / 3 : ℝ))) • (B : Mat3) -
      (((B : Mat3).det ^ (-(1 / 3 : ℝ))) • (B : Mat3))⁻¹) := by rfl
@[simp, grind =] theorem coe_aifantisIsoStress2 (B : Sym3) :
    (aifantisIsoStress2 B : Mat3) =
      ((B : Mat3).det ^ (-(1 / 3 : ℝ))) • (B : Mat3) -
        (((B : Mat3).det ^ (-(1 / 3 : ℝ))) • (B : Mat3))⁻¹ := by
  have hsymM : (unitDetSym3Mat B).IsSymm := by
    rw [Matrix.IsSymm, unitDetSym3Mat, Matrix.transpose_smul, sym3_coe_transpose]
  have hsymI : ((unitDetSym3Mat B)⁻¹).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hsymM.eq]
  rw [aifantisIsoStress2, coe_symPartSym3]
  exact Matrix.infinitesimalStrain_eq_self_of_isSymm (hsymM.sub hsymI)
/-- Simplified form `(det B)^(-1/3) B - (det B)^(1/3) B⁻¹` of `aifantisIsoStress2` on
`SymPosDef3`. -/
theorem coe_aifantisIsoStress2_of_mem_symPosDef3 {B : Sym3} (hB : B ∈ SymPosDef3) :
    (aifantisIsoStress2 B : Mat3) =
      ((B : Mat3).det ^ (-(1 / 3 : ℝ))) • (B : Mat3) -
        ((B : Mat3).det ^ (1 / 3 : ℝ)) • (B : Mat3)⁻¹ := by
  have hdet : (B : Mat3).det ≠ 0 := ((mem_symPosDef3_iff B).mp hB).det_pos.ne'
  have hinv : (((B : Mat3).det ^ (-(1 / 3 : ℝ))) • (B : Mat3))⁻¹ =
      ((B : Mat3).det ^ (1 / 3 : ℝ)) • (B : Mat3)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
      ← Real.rpow_add ((mem_symPosDef3_iff B).mp hB).det_pos]
    norm_num
  rw [coe_aifantisIsoStress2, hinv]
/-- Isotropy of `aifantisIsoStress2` on `SymPosDef3`. -/
theorem isIsotropicOnPosDef_aifantisIsoStress2 : IsIsotropicOnPosDef aifantisIsoStress2 := by
  rw [isIsotropicOnPosDef_iff]; intro Q B hB
  have hBconj : conjSym3 (Q : Mat3) B ∈ SymPosDef3 := (conjSym3_mem_symPosDef3_iff Q B).mpr hB
  have hdet : (B : Mat3).det ≠ 0 := ((mem_symPosDef3_iff B).mp hB).det_pos.ne'
  have hinv_conj : (conjSym3 (Q : Mat3) B : Mat3)⁻¹ = (Q : Mat3) * (B : Mat3)⁻¹ * (Q : Mat3)ᵀ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [coe_conjSym3, conj_mat3_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.mul_one, mem_orthogonalGroup_fin3_iff.mp Q.2]
  rw [coe_aifantisIsoStress2_of_mem_symPosDef3 hBconj, coe_aifantisIsoStress2_of_mem_symPosDef3 hB,
    det_conjSym3 Q B, hinv_conj, coe_conjSym3, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
/-- Degree-`0` positive homogeneity of `aifantisIsoStress2` on `SymPosDef3`. -/
theorem aifantisIsoStress2_smul_of_pos {B : Sym3} (hB : B ∈ SymPosDef3) {α : ℝ} (hα : 0 < α) :
    aifantisIsoStress2 (α • B) = aifantisIsoStress2 B := by
  dsimp only [aifantisIsoStress2]; rw [unitDetSym3Mat_smul_of_pos hB hα]
/-- The second Aifantis relative spin belongs to the Xiao–Bruhns–Meyers material spin family. -/
theorem isMaterialRelativeSpin_aifantis2 (ζ : ℝ) :
    IsMaterialRelativeSpin (aifantisRelativeSpin ζ aifantisIsoStress2) :=
  isMaterialRelativeSpin_aifantisRelativeSpin ζ isIsotropicOnPosDef_aifantisIsoStress2
    fun _ hB _ hα ↦ aifantisIsoStress2_smul_of_pos hB hα
/-- Three-term representation of the second Aifantis relative spin on `SymPosDef3`
(`\eqref{eqaifantis02}`). -/
theorem aifantisRelativeSpin_two_eq_materialRelativeSpin3 (ζ : ℝ) {B : Sym3}
    (hB : B ∈ SymPosDef3) (D : Sym3) :
    aifantisRelativeSpin ζ aifantisIsoStress2 B D =
      materialRelativeSpin3
        (2 * ζ * ((B : Mat3).det ^ (-(1 / 3 : ℝ)) +
          (B : Mat3).trace / (B : Mat3).det ^ (2 / 3 : ℝ)))
        (-2 * ζ / (B : Mat3).det ^ (2 / 3 : ℝ)) 0 B D := Subtype.ext <| by
  have hdet_pos : 0 < (B : Mat3).det := ((mem_symPosDef3_iff B).mp hB).det_pos
  have hpow23 : (B : Mat3).det ^ (1 / 3 : ℝ) * (B : Mat3).det⁻¹ =
      ((B : Mat3).det ^ (2 / 3 : ℝ))⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hdet_pos, ← Real.rpow_neg hdet_pos.le]
    congr 1; norm_num
  have hch := mat3_inv_eq_cayley_hamilton hdet_pos.ne'
  rw [coe_aifantisRelativeSpin_eq_commutator, coe_aifantisIsoStress2_of_mem_symPosDef3 hB,
    coe_materialRelativeSpin3_eq_sum, coe_skewPartSkew3_mul_sym3, skewPartSkew3_sq_mul_sym3_eq,
    Matrix.adCommutator_apply, zero_smul, add_zero]
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, hch]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, smul_smul, hpow23]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv]
  ring
/-- Strict positivity of the first material-spin weight `ν₁(B)` for Example 3.3 when `ζ > 0`. -/
theorem aifantis2_weight1_pos {ζ : ℝ} (hζ : 0 < ζ) {B : Sym3} (hB : B ∈ SymPosDef3) :
    0 < 2 * ζ * ((B : Mat3).det ^ (-(1 / 3 : ℝ)) +
      (B : Mat3).trace / (B : Mat3).det ^ (2 / 3 : ℝ)) := by
  have hdet_pos : 0 < (B : Mat3).det := ((mem_symPosDef3_iff B).mp hB).det_pos
  have htr_pos : 0 < (B : Mat3).trace := ((mem_symPosDef3_iff B).mp hB).trace_pos
  have h1 : 0 < (B : Mat3).det ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hdet_pos _
  have h2 : 0 < (B : Mat3).det ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hdet_pos _
  positivity
/-- Strict negativity of the second material-spin weight `ν₂(B)` for Example 3.3 when `ζ > 0`. -/
theorem aifantis2_weight2_neg {ζ : ℝ} (hζ : 0 < ζ) {B : Sym3} (hB : B ∈ SymPosDef3) :
    -2 * ζ / (B : Mat3).det ^ (2 / 3 : ℝ) < 0 := by
  have hpow : 0 < (B : Mat3).det ^ (2 / 3 : ℝ) :=
    Real.rpow_pos_of_pos ((mem_symPosDef3_iff B).mp hB).det_pos _
  exact div_neg_of_neg_of_pos (by linarith) hpow
/-- For `ζ > 0`, the second Aifantis rate fails total positivity (`ν₂ < 0` on `SymPosDef3`). -/
theorem not_isTotallyPositiveWeights_aifantis2 {ζ : ℝ} (hζ : 0 < ζ) :
    ¬ IsTotallyPositiveWeights
      (fun B ↦ 2 * ζ * ((B : Mat3).det ^ (-(1 / 3 : ℝ)) +
        (B : Mat3).trace / (B : Mat3).det ^ (2 / 3 : ℝ)))
      (fun B ↦ -2 * ζ / (B : Mat3).det ^ (2 / 3 : ℝ))
      (fun _ ↦ 0) := by
  intro htp
  have h2 := ((isTotallyPositiveWeights_iff _ _ _).mp htp sym3One sym3One_mem_symPosDef3).2.1
  exact not_lt.mpr h2 (aifantis2_weight2_neg hζ sym3One_mem_symPosDef3)

/-- Spectral resolution `B⁻¹ = ∑_i λ_i⁻² V_i` on `SymPosDef3`. -/
theorem coe_inv_symPosDef3_eq_sum_eigenProjection {B : Sym3} (hB : B ∈ SymPosDef3) :
    let V := leftStretchOfSym3 B
    (B : Mat3)⁻¹ = ∑ i : Fin (eigenIndex V),
      (distinctEigenvalue V i ^ 2)⁻¹ • (eigenProjection V i : Mat3) := by
  intro V
  have hV : V ∈ SymPosDef3 := (leftStretchOfSym3_mem_symPosDef3_iff B).mpr hB
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.mul_sum]
  calc ∑ i : Fin (eigenIndex V),
        (B : Mat3) * ((distinctEigenvalue V i ^ 2)⁻¹ • (eigenProjection V i : Mat3))
      = ∑ i : Fin (eigenIndex V), (eigenProjection V i : Mat3) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hlam : distinctEigenvalue V i ^ 2 ≠ 0 :=
            pow_ne_zero 2 (distinctEigenvalue_pos_of_mem_symPosDef3 hV i).ne'
          rw [Matrix.mul_smul, mul_coe_eigenProjection_leftStretchOfSym3 hB i, smul_smul,
            inv_mul_cancel₀ hlam, one_smul]
    _ = 1 := sum_coe_eigenProjection V
/-- Eigenprojection expansion `[B⁻¹, D] = ∑_{i ≠ j} (λ_i⁻² - λ_j⁻²) V_i D V_j` on `SymPosDef3`
(`\eqref{eqkorob03}`). -/
theorem adCommutator_inv_symPosDef3_eq_sum_eigenProjection {B : Sym3} (hB : B ∈ SymPosDef3)
    (D : Sym3) :
    let V := leftStretchOfSym3 B
    (B : Mat3)⁻¹ * (D : Mat3) - (D : Mat3) * (B : Mat3)⁻¹ =
      ∑ i : Fin (eigenIndex V), ∑ j ∈ Finset.univ.erase i,
        ((distinctEigenvalue V i ^ 2)⁻¹ - (distinctEigenvalue V j ^ 2)⁻¹) •
          ((eigenProjection V i : Mat3) * (D : Mat3) * (eigenProjection V j : Mat3)) := by
  intro V
  have hinv := coe_inv_symPosDef3_eq_sum_eigenProjection hB
  have hL (i : Fin (eigenIndex V)) :
      (B : Mat3)⁻¹ * (eigenProjection V i : Mat3) =
        (distinctEigenvalue V i ^ 2)⁻¹ • (eigenProjection V i : Mat3) := by
    rw [hinv, Finset.sum_mul]
    refine (Finset.sum_eq_single i (fun k _ hki ↦ ?_) (fun h ↦ absurd (Finset.mem_univ i) h)).trans
      (by rw [Matrix.smul_mul, coe_eigenProjection_mul_self V i])
    rw [Matrix.smul_mul, coe_eigenProjection_mul_of_ne V hki, smul_zero]
  have hR (i : Fin (eigenIndex V)) :
      (eigenProjection V i : Mat3) * (B : Mat3)⁻¹ =
        (distinctEigenvalue V i ^ 2)⁻¹ • (eigenProjection V i : Mat3) := by
    rw [hinv, Matrix.mul_sum]
    refine (Finset.sum_eq_single i (fun k _ hki ↦ ?_) (fun h ↦ absurd (Finset.mem_univ i) h)).trans
      (by rw [Matrix.mul_smul, coe_eigenProjection_mul_self V i])
    rw [Matrix.mul_smul, coe_eigenProjection_mul_of_ne V hki.symm, smul_zero]
  exact commutator_eigenProjection_of_absorb hL hR D

/-- Scalar eigenprojection kernel
`g_2(x, y) = ζ ((det B)^(-1/3) (x² - y²) + (det B)^(1/3) (y⁻² - x⁻²))` for Example 3.3. -/
noncomputable def aifantis2SpinKernel (ζ : ℝ) (B : Sym3) (x y : ℝ) : ℝ :=
  ζ * ((B : Mat3).det ^ (-(1 / 3 : ℝ)) * (x ^ 2 - y ^ 2) +
    (B : Mat3).det ^ (1 / 3 : ℝ) * ((y ^ 2)⁻¹ - (x ^ 2)⁻¹))
theorem aifantis2SpinKernel_def (ζ : ℝ) (B : Sym3) : aifantis2SpinKernel ζ B = fun x y ↦
    ζ * ((B : Mat3).det ^ (-(1 / 3 : ℝ)) * (x ^ 2 - y ^ 2) +
      (B : Mat3).det ^ (1 / 3 : ℝ) * ((y ^ 2)⁻¹ - (x ^ 2)⁻¹)) := by rfl
@[simp, grind =] theorem aifantis2SpinKernel_apply (ζ : ℝ) (B : Sym3) (x y : ℝ) :
    aifantis2SpinKernel ζ B x y =
      ζ * ((B : Mat3).det ^ (-(1 / 3 : ℝ)) * (x ^ 2 - y ^ 2) +
        (B : Mat3).det ^ (1 / 3 : ℝ) * ((y ^ 2)⁻¹ - (x ^ 2)⁻¹)) := by rfl
/-- Antisymmetry `g_2(y, x) = -g_2(x, y)` of `aifantis2SpinKernel ζ B`. -/
theorem aifantis2SpinKernel_antisymm (ζ : ℝ) (B : Sym3) (x y : ℝ) :
    aifantis2SpinKernel ζ B y x = -aifantis2SpinKernel ζ B x y := by
  rw [aifantis2SpinKernel_apply, aifantis2SpinKernel_apply]; ring
/-- Joint degree-`0` positive homogeneity of `aifantis2SpinKernel` under
`(B, x, y) ↦ (α² B, α x, α y)` (`V ↦ α V`) on `SymPosDef3`. -/
theorem aifantis2SpinKernel_smul_of_pos (ζ : ℝ) {B : Sym3} (hB : B ∈ SymPosDef3) {α : ℝ}
    (hα : 0 < α) (x y : ℝ) :
    aifantis2SpinKernel ζ (α ^ 2 • B) (α * x) (α * y) = aifantis2SpinKernel ζ B x y := by
  have hdet_pos : 0 < (B : Mat3).det := ((mem_symPosDef3_iff B).mp hB).det_pos
  have hdet_smul : 0 ≤ ((α ^ 2 • B : Sym3) : Mat3).det := by
    rw [show ((α ^ 2 • B : Sym3) : Mat3) = α ^ 2 • (B : Mat3) from rfl, Matrix.det_smul]
    positivity
  have hneg : ((α ^ 2 • B : Sym3) : Mat3).det ^ (-(1 / 3 : ℝ)) =
      (α ^ 2)⁻¹ * (B : Mat3).det ^ (-(1 / 3 : ℝ)) := by
    rw [Real.rpow_neg hdet_smul, det_sq_smul_rpow_one_third hB hα, mul_inv,
      Real.rpow_neg hdet_pos.le]
  rw [aifantis2SpinKernel_apply, aifantis2SpinKernel_apply, det_sq_smul_rpow_one_third hB hα, hneg]
  congr 1; field_simp [hα.ne']
/-- For fixed `B ∈ SymPosDef3` and `ζ ≠ 0`, the two-argument slice `aifantis2SpinKernel ζ B` does
not satisfy `IsEigenSpinKernel` (since fixed-`B` dilation fails). -/
theorem not_isEigenSpinKernel_aifantis2SpinKernel {ζ : ℝ} (hζ : ζ ≠ 0) {B : Sym3}
    (hB : B ∈ SymPosDef3) : ¬ IsEigenSpinKernel (aifantis2SpinKernel ζ B) := by
  intro hg
  have h2 := ((isEigenSpinKernel_iff _).mp hg).2 2 (by norm_num) 1 zero_lt_one 2 (by norm_num)
  have hh := ((isEigenSpinKernel_iff _).mp hg).2 2 (by norm_num) 1 zero_lt_one (1 / 2) (by norm_num)
  rw [aifantis2SpinKernel_apply, aifantis2SpinKernel_apply] at h2 hh
  have hdet_pos : 0 < (B : Mat3).det := ((mem_symPosDef3_iff B).mp hB).det_pos
  have hc_pos : 0 < (B : Mat3).det ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hdet_pos _
  have hcn_pos : 0 < (B : Mat3).det ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hdet_pos _
  have hcomb : aifantis2SpinKernel ζ B (2 * 2) (2 * 1) +
      aifantis2SpinKernel ζ B ((1 / 2) * 2) ((1 / 2) * 1) -
      2 * aifantis2SpinKernel ζ B 2 1 = 0 := by
    rw [aifantis2SpinKernel_apply, aifantis2SpinKernel_apply, aifantis2SpinKernel_apply, h2, hh]
    ring
  rw [aifantis2SpinKernel_apply, aifantis2SpinKernel_apply, aifantis2SpinKernel_apply] at hcomb
  have hsum : ζ * ((27 / 4 : ℝ) * (B : Mat3).det ^ (-(1 / 3 : ℝ)) +
      (27 / 16 : ℝ) * (B : Mat3).det ^ (1 / 3 : ℝ)) = 0 := by linarith
  have hpos : 0 < (27 / 4 : ℝ) * (B : Mat3).det ^ (-(1 / 3 : ℝ)) +
      (27 / 16 : ℝ) * (B : Mat3).det ^ (1 / 3 : ℝ) := by positivity
  exact absurd (mul_eq_zero.mp hsum) (not_or.mpr ⟨hζ, hpos.ne'⟩)
/-- Continuity of `(x, y) ↦ aifantis2SpinKernel ζ B x y` on `(0, ∞) × (0, ∞)`. -/
theorem continuousOn_aifantis2SpinKernel (ζ : ℝ) (B : Sym3) :
    ContinuousOn (fun p : ℝ × ℝ ↦ aifantis2SpinKernel ζ B p.1 p.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
  simp only [aifantis2SpinKernel_apply]
  refine continuousOn_const.mul ((continuousOn_const.mul
    ((continuous_fst.pow 2).sub (continuous_snd.pow 2)).continuousOn).add
    (continuousOn_const.mul
      (((continuous_snd.pow 2).continuousOn.inv₀ fun p hp ↦
          pow_ne_zero 2 (Set.mem_Ioi.mp (Set.mem_prod.mp hp).2).ne').sub
        ((continuous_fst.pow 2).continuousOn.inv₀ fun p hp ↦
          pow_ne_zero 2 (Set.mem_Ioi.mp (Set.mem_prod.mp hp).1).ne'))))
/-- Eigenprojection relative-spin form of `aifantisRelativeSpin ζ aifantisIsoStress2` on
`SymPosDef3`. -/
theorem aifantisRelativeSpin_two_eq_eigenRelativeSpin (ζ : ℝ) {B : Sym3} (hB : B ∈ SymPosDef3)
    (D : Sym3) :
    aifantisRelativeSpin ζ aifantisIsoStress2 B D =
      eigenRelativeSpin (aifantis2SpinKernel ζ B) (leftStretchOfSym3 B) D := Subtype.ext <| by
  have hV : leftStretchOfSym3 B ∈ SymPosDef3 := (leftStretchOfSym3_mem_symPosDef3_iff B).mpr hB
  rw [coe_aifantisRelativeSpin_eq_commutator, coe_aifantisIsoStress2_of_mem_symPosDef3 hB,
    coe_eigenRelativeSpin_of_antisymm (fun x _ y _ ↦ aifantis2SpinKernel_antisymm ζ B x y) hV D]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul]
  rw [show (B : Mat3).det ^ (-(1 / 3 : ℝ)) • ((B : Mat3) * (D : Mat3)) -
        (B : Mat3).det ^ (1 / 3 : ℝ) • ((B : Mat3)⁻¹ * (D : Mat3)) -
        ((B : Mat3).det ^ (-(1 / 3 : ℝ)) • ((D : Mat3) * (B : Mat3)) -
          (B : Mat3).det ^ (1 / 3 : ℝ) • ((D : Mat3) * (B : Mat3)⁻¹)) =
      (B : Mat3).det ^ (-(1 / 3 : ℝ)) • ((B : Mat3) * (D : Mat3) - (D : Mat3) * (B : Mat3)) -
        (B : Mat3).det ^ (1 / 3 : ℝ) • ((B : Mat3)⁻¹ * (D : Mat3) - (D : Mat3) * (B : Mat3)⁻¹)
      by simp only [smul_sub]; abel,
    adCommutator_symPosDef3_eq_sum_eigenProjection hB D,
    adCommutator_inv_symPosDef3_eq_sum_eigenProjection hB D,
    Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_smul, smul_smul, ← sub_smul, smul_smul, aifantis2SpinKernel_apply]
  congr 1; ring
/-- Remark (`pos_cor_1_2509.tex:1706`): for `ζ ≠ 0`, `aifantis2SpinKernel` cannot be expressed as a
single-ratio function `gRatio (x / y)` independent of `B`. -/
theorem aifantis2SpinKernel_not_ratio {ζ : ℝ} (hζ : ζ ≠ 0) :
    ¬ ∃ gRatio : ℝ → ℝ, ∀ B ∈ SymPosDef3, ∀ x > 0, ∀ y > 0,
      aifantis2SpinKernel ζ B x y = gRatio (x / y) := by
  rintro ⟨gRatio, hg⟩
  let B₂ : Sym3 := diagSym3 ![8, 1, 1]
  have hB₂ : B₂ ∈ SymPosDef3 := (diagSym3_mem_symPosDef3_iff _).mpr fun i ↦ by
    fin_cases i <;> norm_num
  have h1 := hg sym3One sym3One_mem_symPosDef3 2 (by norm_num) 1 zero_lt_one
  have h2 := hg B₂ hB₂ 2 (by norm_num) 1 zero_lt_one
  have hdet1 : (sym3One : Mat3).det = 1 := by rw [coe_sym3One, Matrix.det_one]
  have hdet2 : (B₂ : Mat3).det = 8 := by dsimp [B₂]; rw [det_diagSym3]; norm_num
  have hrpow_n8 : (8 : ℝ) ^ (-(1 / 3 : ℝ)) = 1 / 2 := by
    rw [Real.rpow_neg (by norm_num), rpow_eight_one_third]; norm_num
  rw [aifantis2SpinKernel_apply, hdet1, Real.one_rpow, Real.one_rpow] at h1
  rw [aifantis2SpinKernel_apply, hdet2, hrpow_n8, rpow_eight_one_third] at h2
  have heq : ζ * (1 * (2 ^ 2 - 1 ^ 2) + 1 * ((1 ^ 2)⁻¹ - (2 ^ 2)⁻¹)) =
      ζ * ((1 / 2 : ℝ) * (2 ^ 2 - 1 ^ 2) + 2 * ((1 ^ 2)⁻¹ - (2 ^ 2)⁻¹)) := h1.trans h2.symm
  exact hζ (by linarith)

/-! ### Section 3.4 Items 5–6: Positivity and Invertibility of Aifantis Rates -/

/-- Spectral stiffness coefficient `z_{ij}^{\Aif,1}` for Example 3.2 (Section 3.4 Item 5). -/
theorem eigenZCoeff_aifantis1_eq (ζ : ℝ) (B : Sym3) (x y : ℝ) :
    eigenZCoeff (aifantis1SpinKernel ζ B) x y =
      x ^ 2 + y ^ 2 + (ζ / (B : Mat3).det ^ (1 / 3 : ℝ)) * (x ^ 2 - y ^ 2) ^ 2 := by
  rw [eigenZCoeff_apply, aifantis1SpinKernel_apply]; ring
/-- Strict positivity `z_{ij}^{\Aif,1} > 0` for `ζ ≥ 0`, `B ∈ SymPosDef3`, and `x, y > 0`. -/
theorem eigenZCoeff_aifantis1_pos {ζ : ℝ} (hζ : 0 ≤ ζ) {B : Sym3} (hB : B ∈ SymPosDef3)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < eigenZCoeff (aifantis1SpinKernel ζ B) x y := by
  have hpow : 0 < (B : Mat3).det ^ (1 / 3 : ℝ) :=
    Real.rpow_pos_of_pos ((mem_symPosDef3_iff B).mp hB).det_pos _
  rw [eigenZCoeff_aifantis1_eq]; positivity
/-- For `ζ ≥ 0`, the first Aifantis eigenprojection stiffness operator is positive corotational. -/
theorem isPositiveCorotationalOp_aifantis1 {ζ : ℝ} (hζ : 0 ≤ ζ) :
    IsPositiveCorotationalOp (fun B ↦ eigenStiffnessOp (aifantis1SpinKernel ζ B) B) := by
  rw [isPositiveCorotationalOp_iff]; intro B hB
  exact (isPosDefSym4_eigenStiffnessOp_iff
    (fun x _ y _ ↦ aifantis1SpinKernel_antisymm ζ B x y) hB).mpr fun i j ↦
      eigenZCoeff_aifantis1_pos hζ hB (principalStretches_pos_of_mem_symPosDef3 hB i)
        (principalStretches_pos_of_mem_symPosDef3 hB j)
/-- For `ζ ≥ 0`, the first Aifantis eigenprojection stiffness operator is invertible on
`SymPosDef3`. -/
theorem isInvertibleCorotationalOp_aifantis1 {ζ : ℝ} (hζ : 0 ≤ ζ) :
    IsInvertibleCorotationalOp (fun B ↦ eigenStiffnessOp (aifantis1SpinKernel ζ B) B) :=
  (isPositiveCorotationalOp_aifantis1 hζ).isInvertibleCorotationalOp
/-- Operator identity equating the three-term material stiffness operator of Example 3.2 to
`eigenStiffnessOp (aifantis1SpinKernel ζ B) B` on `SymPosDef3`. -/
theorem materialStiffnessOp_aifantis1_eq_eigenStiffnessOp (ζ : ℝ) {B : Sym3} (hB : B ∈ SymPosDef3) :
    materialStiffnessOp (2 * ζ / (B : Mat3).det ^ (1 / 3 : ℝ)) 0 0 B =
      eigenStiffnessOp (aifantis1SpinKernel ζ B) B := by
  refine LinearMap.ext fun D ↦ ?_
  rw [materialStiffnessOp_def, eigenStiffnessOp_def,
    ← aifantisRelativeSpin_one_eq_materialRelativeSpin3 ζ hB D,
    aifantisRelativeSpin_one_eq_eigenRelativeSpin ζ hB D]
/-- Positivity `IsPositiveCorotationalOp` for the three-term material stiffness operator of
Example 3.2 when `ζ ≥ 0`. -/
theorem isPositiveCorotationalOp_materialStiffnessOp_aifantis1 {ζ : ℝ} (hζ : 0 ≤ ζ) :
    IsPositiveCorotationalOp
      (fun B ↦ materialStiffnessOp (2 * ζ / (B : Mat3).det ^ (1 / 3 : ℝ)) 0 0 B) := by
  rw [isPositiveCorotationalOp_iff]; intro B hB
  rw [materialStiffnessOp_aifantis1_eq_eigenStiffnessOp ζ hB]
  exact (isPositiveCorotationalOp_iff _).mp (isPositiveCorotationalOp_aifantis1 hζ) B hB
/-- Invertibility `IsInvertibleCorotationalOp` for the three-term material stiffness operator of
Example 3.2 when `ζ ≥ 0`. -/
theorem isInvertibleCorotationalOp_materialStiffnessOp_aifantis1 {ζ : ℝ} (hζ : 0 ≤ ζ) :
    IsInvertibleCorotationalOp
      (fun B ↦ materialStiffnessOp (2 * ζ / (B : Mat3).det ^ (1 / 3 : ℝ)) 0 0 B) :=
  (isPositiveCorotationalOp_materialStiffnessOp_aifantis1 hζ).isInvertibleCorotationalOp
/-- Trajectory corotational rate `D^{Aif,1}/Dt[B] = 𝔸^{Aif,1}(B).D` along any differentiable
invertible motion `F`. -/
theorem corotationalRate_leftCauchyGreen_aifantis1 (ζ : ℝ) {F : ℝ → Mat3} {t : ℝ}
    (hF : DifferentiableAt ℝ F t) (hdet : (F t).det ≠ 0) :
    let B := fun s ↦ leftCauchyGreenSym3 (F s)
    let D := eulerianStretching F
    let Ω := fun s ↦ (vorticity F s : Mat3) +
      (aifantisRelativeSpin ζ aifantisIsoStress1 (B s) (D s) : Mat3)
    corotationalRate Ω (fun s ↦ leftCauchyGreen (F s)) t =
      (eigenStiffnessOp (aifantis1SpinKernel ζ (B t)) (B t) (D t) : Mat3) := by
  intro B D Ω
  have hBt : B t ∈ SymPosDef3 := (leftCauchyGreenSym3_mem_symPosDef3_iff (F t)).mpr hdet
  have heig := corotationalRate_leftCauchyGreen_eigenSpin (fun X ↦ aifantis1SpinKernel ζ X) hF hdet
  dsimp only at heig
  rw [corotationalRate_apply] at heig ⊢
  dsimp only [B, D, Ω] at heig ⊢
  rwa [aifantisRelativeSpin_one_eq_eigenRelativeSpin ζ hBt (eulerianStretching F t)]

/-- Spectral stiffness coefficient `z_{ij}^{\Aif,2}` for Example 3.3 (Section 3.4 Item 6). -/
theorem eigenZCoeff_aifantis2_eq (ζ : ℝ) (B : Sym3) {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    eigenZCoeff (aifantis2SpinKernel ζ B) x y =
      x ^ 2 + y ^ 2 + ζ * ((B : Mat3).det ^ (-(1 / 3 : ℝ)) * (x ^ 2 - y ^ 2) ^ 2 +
        (B : Mat3).det ^ (1 / 3 : ℝ) * (x / y - y / x) ^ 2) := by
  rw [eigenZCoeff_apply, aifantis2SpinKernel_apply]
  field_simp [hx, hy]
/-- Strict positivity `z_{ij}^{\Aif,2} > 0` for `ζ ≥ 0`, `B ∈ SymPosDef3`, and `x, y > 0`. -/
theorem eigenZCoeff_aifantis2_pos {ζ : ℝ} (hζ : 0 ≤ ζ) {B : Sym3} (hB : B ∈ SymPosDef3)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < eigenZCoeff (aifantis2SpinKernel ζ B) x y := by
  have hdet := ((mem_symPosDef3_iff B).mp hB).det_pos
  have hpow1 : 0 < (B : Mat3).det ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hdet _
  have hpow2 : 0 < (B : Mat3).det ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hdet _
  rw [eigenZCoeff_aifantis2_eq ζ B hx.ne' hy.ne']; positivity
/-- For `ζ ≥ 0`, the second Aifantis eigenprojection stiffness operator is positive corotational. -/
theorem isPositiveCorotationalOp_aifantis2 {ζ : ℝ} (hζ : 0 ≤ ζ) :
    IsPositiveCorotationalOp (fun B ↦ eigenStiffnessOp (aifantis2SpinKernel ζ B) B) := by
  rw [isPositiveCorotationalOp_iff]; intro B hB
  exact (isPosDefSym4_eigenStiffnessOp_iff
    (fun x _ y _ ↦ aifantis2SpinKernel_antisymm ζ B x y) hB).mpr fun i j ↦
      eigenZCoeff_aifantis2_pos hζ hB (principalStretches_pos_of_mem_symPosDef3 hB i)
        (principalStretches_pos_of_mem_symPosDef3 hB j)
/-- For `ζ ≥ 0`, the second Aifantis eigenprojection stiffness operator is invertible on
`SymPosDef3`. -/
theorem isInvertibleCorotationalOp_aifantis2 {ζ : ℝ} (hζ : 0 ≤ ζ) :
    IsInvertibleCorotationalOp (fun B ↦ eigenStiffnessOp (aifantis2SpinKernel ζ B) B) :=
  (isPositiveCorotationalOp_aifantis2 hζ).isInvertibleCorotationalOp
/-- Operator identity equating the three-term material stiffness operator of Example 3.3 to
`eigenStiffnessOp (aifantis2SpinKernel ζ B) B` on `SymPosDef3`. -/
theorem materialStiffnessOp_aifantis2_eq_eigenStiffnessOp (ζ : ℝ) {B : Sym3} (hB : B ∈ SymPosDef3) :
    materialStiffnessOp
        (2 * ζ * ((B : Mat3).det ^ (-(1 / 3 : ℝ)) +
          (B : Mat3).trace / (B : Mat3).det ^ (2 / 3 : ℝ)))
        (-2 * ζ / (B : Mat3).det ^ (2 / 3 : ℝ)) 0 B =
      eigenStiffnessOp (aifantis2SpinKernel ζ B) B := by
  refine LinearMap.ext fun D ↦ ?_
  rw [materialStiffnessOp_def, eigenStiffnessOp_def,
    ← aifantisRelativeSpin_two_eq_materialRelativeSpin3 ζ hB D,
    aifantisRelativeSpin_two_eq_eigenRelativeSpin ζ hB D]
/-- Positivity `IsPositiveCorotationalOp` for the three-term material stiffness operator of
Example 3.3 when `ζ ≥ 0`. -/
theorem isPositiveCorotationalOp_materialStiffnessOp_aifantis2 {ζ : ℝ} (hζ : 0 ≤ ζ) :
    IsPositiveCorotationalOp (fun B ↦ materialStiffnessOp
      (2 * ζ * ((B : Mat3).det ^ (-(1 / 3 : ℝ)) +
        (B : Mat3).trace / (B : Mat3).det ^ (2 / 3 : ℝ)))
      (-2 * ζ / (B : Mat3).det ^ (2 / 3 : ℝ)) 0 B) := by
  rw [isPositiveCorotationalOp_iff]; intro B hB
  rw [materialStiffnessOp_aifantis2_eq_eigenStiffnessOp ζ hB]
  exact (isPositiveCorotationalOp_iff _).mp (isPositiveCorotationalOp_aifantis2 hζ) B hB
/-- Invertibility `IsInvertibleCorotationalOp` for the three-term material stiffness operator of
Example 3.3 when `ζ ≥ 0`. -/
theorem isInvertibleCorotationalOp_materialStiffnessOp_aifantis2 {ζ : ℝ} (hζ : 0 ≤ ζ) :
    IsInvertibleCorotationalOp (fun B ↦ materialStiffnessOp
      (2 * ζ * ((B : Mat3).det ^ (-(1 / 3 : ℝ)) +
        (B : Mat3).trace / (B : Mat3).det ^ (2 / 3 : ℝ)))
      (-2 * ζ / (B : Mat3).det ^ (2 / 3 : ℝ)) 0 B) :=
  (isPositiveCorotationalOp_materialStiffnessOp_aifantis2 hζ).isInvertibleCorotationalOp
/-- Trajectory corotational rate `D^{Aif,2}/Dt[B] = 𝔸^{Aif,2}(B).D` along any differentiable
invertible motion `F`. -/
theorem corotationalRate_leftCauchyGreen_aifantis2 (ζ : ℝ) {F : ℝ → Mat3} {t : ℝ}
    (hF : DifferentiableAt ℝ F t) (hdet : (F t).det ≠ 0) :
    let B := fun s ↦ leftCauchyGreenSym3 (F s)
    let D := eulerianStretching F
    let Ω := fun s ↦ (vorticity F s : Mat3) +
      (aifantisRelativeSpin ζ aifantisIsoStress2 (B s) (D s) : Mat3)
    corotationalRate Ω (fun s ↦ leftCauchyGreen (F s)) t =
      (eigenStiffnessOp (aifantis2SpinKernel ζ (B t)) (B t) (D t) : Mat3) := by
  intro B D Ω
  have hBt : B t ∈ SymPosDef3 := (leftCauchyGreenSym3_mem_symPosDef3_iff (F t)).mpr hdet
  have heig := corotationalRate_leftCauchyGreen_eigenSpin (fun X ↦ aifantis2SpinKernel ζ X) hF hdet
  dsimp only at heig
  rw [corotationalRate_apply] at heig ⊢
  dsimp only [B, D, Ω] at heig ⊢
  rwa [aifantisRelativeSpin_two_eq_eigenRelativeSpin ζ hBt (eulerianStretching F t)]
/-- For every `ζ > 0`, the second Aifantis rate gives a genuine positive corotational rate
(`IsPositiveCorotationalOp` for both `eigenStiffnessOp` and `materialStiffnessOp`) while strictly
failing `IsTotallyPositiveWeights`. -/
theorem aifantis2_positive_not_totallyPositive {ζ : ℝ} (hζ : 0 < ζ) :
    IsMaterialRelativeSpin (aifantisRelativeSpin ζ aifantisIsoStress2) ∧
    IsPositiveCorotationalOp (fun B ↦ eigenStiffnessOp (aifantis2SpinKernel ζ B) B) ∧
    IsPositiveCorotationalOp (fun B ↦ materialStiffnessOp
      (2 * ζ * ((B : Mat3).det ^ (-(1 / 3 : ℝ)) +
        (B : Mat3).trace / (B : Mat3).det ^ (2 / 3 : ℝ)))
      (-2 * ζ / (B : Mat3).det ^ (2 / 3 : ℝ)) 0 B) ∧
    ¬ IsTotallyPositiveWeights
      (fun B ↦ 2 * ζ * ((B : Mat3).det ^ (-(1 / 3 : ℝ)) +
        (B : Mat3).trace / (B : Mat3).det ^ (2 / 3 : ℝ)))
      (fun B ↦ -2 * ζ / (B : Mat3).det ^ (2 / 3 : ℝ))
      (fun _ ↦ 0) :=
  ⟨isMaterialRelativeSpin_aifantis2 ζ,
   isPositiveCorotationalOp_aifantis2 hζ.le,
   isPositiveCorotationalOp_materialStiffnessOp_aifantis2 hζ.le,
   not_isTotallyPositiveWeights_aifantis2 hζ⟩

end Papers.arxiv_2409_19707
