module

public import Papers.arxiv_2405_07014.Biderivation
public import Papers.arxiv_2405_07014.LeftSymmetricDefs

import Mathlib.Tactic.NormNum
import Papers.arxiv_2405_07014.MHVBiderivation

/-!
# Algebra Biderivations on the Graded Mirror Heisenberg–Virasoro Left-Symmetric Algebra

Establishes Theorem 20 of `arXiv:2405.07014`: every algebra biderivation of the graded mirror
Heisenberg–Virasoro left-symmetric algebra `\mathcal{A}` (`gradedMHVLSAMul hε hεZ`) is
identically zero, proved via Lemma 19 (`IsAlgBiderivation.isLieBiderivation_commBracket`) and the
classification of Lie biderivations on `\mathfrak{D}` (`isLieBiderivation_mhv_iff`).

## Main declarations

- `Papers.arxiv_2405_07014.isAlgBiderivation_gradedMHVLSA_eq_zero`: triviality of all algebra
  biderivations on `\mathcal{A}` (Theorem 20).

## Source correspondence

`arXiv:2405.07014` (`main.tex`):

- Section 2.2, Theorem 20 (lines 1047–1075): `isAlgBiderivation_gradedMHVLSA_eq_zero` (using
  Lemma 19, `IsAlgBiderivation.isLieBiderivation_commBracket`, and Theorem 6,
  `isLieBiderivation_mhv_iff`).
-/

public section

namespace Papers.arxiv_2405_07014

/-- Theorem 20: Every algebra biderivation on the graded mirror Heisenberg–Virasoro
left-symmetric algebra `\mathcal{A}` is identically zero. -/
theorem isAlgBiderivation_gradedMHVLSA_eq_zero {ε : ℂ} (hε : ε ≠ 0)
    (hεZ : ∀ z : ℤ, ε⁻¹ ≠ (z : ℂ))
    {f : MHV →ₗ[ℂ] MHV →ₗ[ℂ] MHV}
    (hf : IsAlgBiderivation ℂ (gradedMHVLSAMul hε hεZ) f) :
    f = 0 := by
  let mul := gradedMHVLSAMul hε hεZ
  have hcompat : IsCompatibleMHVLSA mul := (isCompatibleMHVLSA_gradedMHVLSAData hε hεZ).2.2
  have hadm : LinearMap.IsLieAdmissible mul := hcompat.1.isLieAdmissible
  have hlie_bilin := IsAlgBiderivation.isLieBiderivation_commBracket hadm hf
  have hbr : ∀ x y : MHV, LinearMap.commBracket mul x y = ⁅x, y⁆ := fun x y ↦ by
    rw [LinearMap.commBracket_apply]
    exact hcompat.2 x y
  have hlie : IsLieBiderivation ℂ MHV f := by
    let : LieRing (LinearMap.BilinLie (LinearMap.commBracket mul)) :=
      LinearMap.BilinLie.lieRing (LinearMap.commBracket_self mul) hadm
    let : LieAlgebra ℂ (LinearMap.BilinLie (LinearMap.commBracket mul)) :=
      LinearMap.BilinLie.lieAlgebra (LinearMap.commBracket_self mul) hadm
    refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩
    · have h1 := congrArg LinearMap.BilinLie.val (hlie_bilin.1 ⟨x⟩ ⟨y⟩ ⟨z⟩)
      simpa only [toBilinLieMap_apply_val, LinearMap.BilinLie.lie_val,
        LinearMap.BilinLie.add_val, hbr] using h1
    · have h2 := congrArg LinearMap.BilinLie.val (hlie_bilin.2 ⟨x⟩ ⟨y⟩ ⟨z⟩)
      simpa only [toBilinLieMap_apply_val, LinearMap.BilinLie.lie_val,
        LinearMap.BilinLie.add_val, hbr] using h2
  rcases (isLieBiderivation_mhv_iff f).mp hlie with ⟨lam, hlam⟩
  have hev := hf.1 (MHV.h 0) (MHV.d 1) (MHV.h (-2))
  simp only [gradedMHVLSAMul_h_d, gradedMHVLSAData_h, zero_smul, map_zero, LinearMap.zero_apply,
    hlam, MHV.bracket_h_h, MHV.heisenbergCocycle_def, MHV.bracket_d_h, map_smul,
    gradedMHVLSAMul_h_h, gradedMHVLSAData_a, gradedMHVLSAData_b, gradedMHVLSAData_ρ] at hev
  have hc := congrArg (fun z : MHV ↦ z.toFinsupp .l) hev
  simp only [MHV.zero_toFinsupp, Finsupp.zero_apply, MHV.smul_toFinsupp, MHV.add_toFinsupp,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, MHV.l_toFinsupp, Finsupp.single_apply,
    ↓reduceIte, mul_one, add_zero, zero_add] at hc
  have hlam0 : lam = 0 := by
    norm_num at hc
    exact hc
  ext x y b
  simp [hlam x y, hlam0]

end Papers.arxiv_2405_07014
