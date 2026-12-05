module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Wembe, Christian Offen, Sofya
   Maslovskaya, Sina Ober-Blöbaum, Pranav Singh, "Commutator-free Cayley methods",
   arXiv:2408.13043, https://arxiv.org/abs/2408.13043, DOI:
   https://doi.org/10.1016/j.cam.2025.117184. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NoncommRing
public import Papers.arxiv_2408_13043.CayleyTransform
public import Papers.arxiv_2408_13043.Defs

/-!
# Commutator-Free Cayley Time-Propagator Scheme (`arXiv:2408.13043`, Section 3 & Appendices A, C)

This module formalizes Section 3.1, Section 3.2, Appendix A (`app1`), and Appendix C (`App3`)
of B. Wembe, C. Offen, S. Maslovskaya, S. Ober-Blöbaum, and P. Singh,
*"Commutator-free Cayley methods"* (`arXiv:2408.13043`), starting from
`isUnit_one_sub_half_of_norm_lt_two`.
-/

public section

namespace Papers.arxiv_2408_13043

open Matrix Asymptotics Filter
open scoped Matrix ComplexOrder Matrix.Norms.Operator Topology

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Section 3.1 & Appendix C: Norm Bounds, Invertibility, and Cayley Inversion Identities -/
private theorem norm_one_matrix_le_one : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
  by_cases hn : Nonempty n
  · rw [norm_one]
  · have : IsEmpty n := not_nonempty_iff.mp hn
    rw [Subsingleton.elim (1 : Matrix n n ℂ) 0, norm_zero]; exact zero_le_one
private theorem mul_nonsing_inv_of_isUnit {M : Matrix n n ℂ} (hM : IsUnit M) : M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM)
private theorem nonsing_inv_mul_of_isUnit {M : Matrix n n ℂ} (hM : IsUnit M) : M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM)
private theorem isUnit_and_inv_eq_of_mul_eq_one {A B : Matrix n n ℂ} (hAB : A * B = 1) (hBA : B * A
  = 1) : IsUnit A ∧ A⁻¹ = B := by
  have hu : IsUnit A := ⟨⟨A, B, hAB, hBA⟩, rfl⟩; refine ⟨hu, ?_⟩
  calc A⁻¹ = A⁻¹ * (A * B) := by rw [hAB, Matrix.mul_one]
    _ = (A⁻¹ * A) * B := by rw [Matrix.mul_assoc]
    _ = B := by rw [nonsing_inv_mul_of_isUnit hu, Matrix.one_mul]
private theorem norm_inv_one_sub_le {X : Matrix n n ℂ} (hX : ‖X‖ < 1) : ‖(1 - X)⁻¹‖ ≤ (1 - ‖X‖)⁻¹
  := by
  have hmul := mul_nonsing_inv_of_isUnit (isUnit_one_sub_of_norm_lt_one hX)
  have hdecomp : (1 - X)⁻¹ = 1 + X * (1 - X)⁻¹ := by
    calc (1 - X)⁻¹ = (1 - X) * (1 - X)⁻¹ + X * (1 - X)⁻¹ := by noncomm_ring
      _ = 1 + X * (1 - X)⁻¹ := by rw [hmul]
  have h1 : ‖(1 - X)⁻¹‖ = ‖1 + X * (1 - X)⁻¹‖ := congrArg norm hdecomp
  have h2 : ‖1 + X * (1 - X)⁻¹‖ ≤ 1 + ‖X‖ * ‖(1 - X)⁻¹‖ :=
    (norm_add_le _ _).trans (add_le_add norm_one_matrix_le_one (norm_mul_le _ _))
  have h3 : (1 - ‖X‖) * ‖(1 - X)⁻¹‖ ≤ 1 := by linarith
  simpa using (le_inv_mul_iff₀ (sub_pos.mpr hX)).mpr h3
/-- For any matrix `X` with operator norm `‖X‖ < 2`, `I - X / 2` is invertible
(`main_arxiv.tex:568, 1062`). -/
theorem isUnit_one_sub_half_of_norm_lt_two {X : Matrix n n ℂ} (hX : ‖X‖ < 2) : IsUnit (1 - (2⁻¹ :
  ℂ) • X) := by
  apply isUnit_one_sub_of_norm_lt_one; rw [norm_smul, norm_inv, Complex.norm_ofNat]; linarith
private theorem norm_inv_one_sub_half_le_of_norm_le {X : Matrix n n ℂ} (hX : ‖X‖ ≤ 1) : ‖(1 - (2⁻¹
  : ℂ) • X)⁻¹‖ ≤ 2 := by
  have hlt : ‖(2⁻¹ : ℂ) • X‖ < 1 := by rw [norm_smul, norm_inv, Complex.norm_ofNat]; linarith
  refine (norm_inv_one_sub_le hlt).trans ?_
  rw [norm_smul, norm_inv, Complex.norm_ofNat, inv_le_iff_one_le_mul₀' (by linarith)]; linarith
private theorem norm_inv_one_sub_half_le_of_norm_le_quarter {X : Matrix n n ℂ} (hX : ‖X‖ ≤ 1 / 4) :
  ‖(1 - (2⁻¹ : ℂ) • X)⁻¹‖ ≤ 8 / 7 := by
  have hlt : ‖(2⁻¹ : ℂ) • X‖ < 1 := by rw [norm_smul, norm_inv, Complex.norm_ofNat]; linarith
  refine (norm_inv_one_sub_le hlt).trans ?_
  rw [norm_smul, norm_inv, Complex.norm_ofNat, inv_le_iff_one_le_mul₀' (by linarith)]; linarith
private theorem cayleyTransform_sub_one {X : Matrix n n ℂ} (hX : IsUnit (1 - (2⁻¹ : ℂ) • X)) :
  cayleyTransform X - 1 = (1 - (2⁻¹ : ℂ) • X)⁻¹ * X := by
  have hmul := nonsing_inv_mul_of_isUnit hX; rw [cayleyTransform_def]; conv_lhs => rhs; rw [← hmul]
  simp only [mul_add, mul_sub, mul_one, mul_smul_comm]; module
private theorem cayleyTransform_sub_one_right {X : Matrix n n ℂ} (hX : IsUnit (1 - (2⁻¹ : ℂ) • X))
  : cayleyTransform X - 1 = X * (1 - (2⁻¹ : ℂ) • X)⁻¹ := by
  have h1 : (1 - (2⁻¹ : ℂ) • X) * X = X * (1 - (2⁻¹ : ℂ) • X) := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
  rw [cayleyTransform_sub_one hX]
  calc (1 - (2⁻¹ : ℂ) • X)⁻¹ * X
      = (1 - (2⁻¹ : ℂ) • X)⁻¹ * X * ((1 - (2⁻¹ : ℂ) • X) * (1 - (2⁻¹ : ℂ) • X)⁻¹) := by
        rw [mul_nonsing_inv_of_isUnit hX, Matrix.mul_one]
    _ = (1 - (2⁻¹ : ℂ) • X)⁻¹ * ((1 - (2⁻¹ : ℂ) • X) * X) * (1 - (2⁻¹ : ℂ) • X)⁻¹ := by noncomm_ring
    _ = ((1 - (2⁻¹ : ℂ) • X)⁻¹ * (1 - (2⁻¹ : ℂ) • X)) * X * (1 - (2⁻¹ : ℂ) • X)⁻¹ := by
        rw [h1]; noncomm_ring
    _ = X * (1 - (2⁻¹ : ℂ) • X)⁻¹ := by rw [nonsing_inv_mul_of_isUnit hX, Matrix.one_mul]
/-- Exact resolvent difference identity for the Cayley transform: $\mathrm{Cay}(X) -
\mathrm{Cay}(Y) = (I - X/2)^{-1}(X - Y)(I - Y/2)^{-1}$. -/
theorem cayleyTransform_sub_cayleyTransform {X Y : Matrix n n ℂ} (hX : IsUnit (1 - (2⁻¹ : ℂ) • X))
  (hY : IsUnit (1 - (2⁻¹ : ℂ) • Y)) : cayleyTransform X - cayleyTransform Y = (1 - (2⁻¹ : ℂ) • X)⁻¹
  * (X - Y) * (1 - (2⁻¹ : ℂ) • Y)⁻¹ := by
  have hXr : (1 - (2⁻¹ : ℂ) • X)⁻¹ * (1 - (2⁻¹ : ℂ) • X) = 1 := nonsing_inv_mul_of_isUnit hX
  have hYr : (1 - (2⁻¹ : ℂ) • Y) * (1 - (2⁻¹ : ℂ) • Y)⁻¹ = 1 := mul_nonsing_inv_of_isUnit hY
  have hdiff : cayleyTransform X - cayleyTransform Y = (cayleyTransform X - 1) - (cayleyTransform Y
    - 1) := by abel
  rw [hdiff, cayleyTransform_sub_one hX, cayleyTransform_sub_one_right hY]
  have hmid : X * (1 - (2⁻¹ : ℂ) • Y) - (1 - (2⁻¹ : ℂ) • X) * Y = X - Y := by
    simp only [mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc]; module
  calc (1 - (2⁻¹ : ℂ) • X)⁻¹ * X - Y * (1 - (2⁻¹ : ℂ) • Y)⁻¹
      = (1 - (2⁻¹ : ℂ) • X)⁻¹ * X * ((1 - (2⁻¹ : ℂ) • Y) * (1 - (2⁻¹ : ℂ) • Y)⁻¹) -
          ((1 - (2⁻¹ : ℂ) • X)⁻¹ * (1 - (2⁻¹ : ℂ) • X)) * Y * (1 - (2⁻¹ : ℂ) • Y)⁻¹ := by
        rw [hYr, hXr, Matrix.mul_one, Matrix.one_mul]
    _ = (1 - (2⁻¹ : ℂ) • X)⁻¹ * (X * (1 - (2⁻¹ : ℂ) • Y) - (1 - (2⁻¹ : ℂ) • X) * Y) *
          (1 - (2⁻¹ : ℂ) • Y)⁻¹ := by noncomm_ring
    _ = (1 - (2⁻¹ : ℂ) • X)⁻¹ * (X - Y) * (1 - (2⁻¹ : ℂ) • Y)⁻¹ := by rw [hmid]
private theorem norm_cayleyTransform_sub_one_le_quarter {X : Matrix n n ℂ} (hX : ‖X‖ ≤ 1 / 4) :
  ‖cayleyTransform X - 1‖ ≤ 2 / 7 ∧ ‖cayleyTransform X‖ ≤ 9 / 7 := by
  have hu : IsUnit (1 - (2⁻¹ : ℂ) • X) := isUnit_one_sub_half_of_norm_lt_two (by linarith)
  have hsub : ‖cayleyTransform X - 1‖ ≤ 2 / 7 := by
    rw [cayleyTransform_sub_one hu]
    linarith [(norm_mul_le _ _).trans (mul_le_mul (norm_inv_one_sub_half_le_of_norm_le_quarter hX)
      hX (norm_nonneg _) (by norm_num))]
  have heq : cayleyTransform X = (cayleyTransform X - 1) + 1 := (by abel); refine ⟨hsub, ?_⟩
  rw [heq]; linarith [(norm_add_le (cayleyTransform X - 1) 1).trans (add_le_add hsub
    norm_one_matrix_le_one)]
private theorem isUnit_and_norm_inv_one_add_le {M : Matrix n n ℂ} (hM : ‖M - 1‖ ≤ 3 / 2) : IsUnit
  (1 + M) ∧ ‖(1 + M)⁻¹‖ ≤ 2 := by
  let Z : Matrix n n ℂ := -(2⁻¹ : ℂ) • (M - 1)
  have hZ : ‖Z‖ ≤ 3 / 4 := by
    dsimp [Z]; rw [norm_smul, norm_neg, norm_inv, Complex.norm_ofNat]; linarith
  have hZlt : ‖Z‖ < 1 := by linarith
  have huZ : IsUnit (1 - Z) := isUnit_one_sub_of_norm_lt_one hZlt
  have h1M : 1 + M = (2 : ℂ) • (1 - Z) := by dsimp [Z]; module
  have hAB : (1 + M) * ((2⁻¹ : ℂ) • (1 - Z)⁻¹) = 1 := by
    rw [h1M, smul_mul_assoc, mul_smul_comm, smul_smul]; norm_num
    exact mul_nonsing_inv_of_isUnit huZ
  have hBA : ((2⁻¹ : ℂ) • (1 - Z)⁻¹) * (1 + M) = 1 := by
    rw [h1M, smul_mul_assoc, mul_smul_comm, smul_smul]; norm_num
    exact nonsing_inv_mul_of_isUnit huZ
  obtain ⟨hu, hinv⟩ := isUnit_and_inv_eq_of_mul_eq_one hAB hBA; have h4 : (1 - ‖Z‖)⁻¹ ≤ 4 :=
    (inv_le_iff_one_le_mul₀' (by linarith : 0 < 1 - ‖Z‖)).mpr (by linarith)
  refine ⟨hu, ?_⟩
  rw [hinv, norm_smul, norm_inv, Complex.norm_ofNat]; linarith [norm_inv_one_sub_le hZlt, h4]
private theorem isUnit_and_norm_inv_one_add_cayleyTransform_mul_three {A B C : Matrix n n ℂ} (hA :
  ‖A‖ ≤ 1 / 4) (hB : ‖B‖ ≤ 1 / 4) (hC : ‖C‖ ≤ 1 / 4) : IsUnit (1 + cayleyTransform A *
  cayleyTransform B * cayleyTransform C) ∧ ‖(1 + cayleyTransform A * cayleyTransform B *
  cayleyTransform C)⁻¹‖ ≤ 2 := by
  let U := cayleyTransform A; let V := cayleyTransform B; let W := cayleyTransform C
  have hU := norm_cayleyTransform_sub_one_le_quarter hA
  have hV := norm_cayleyTransform_sub_one_le_quarter hB
  have hW := norm_cayleyTransform_sub_one_le_quarter hC
  have htel : U * V * W - 1 = (U - 1) * V * W + (V - 1) * W + (W - 1) := by noncomm_ring
  have hdiff : ‖U * V * W - 1‖ ≤ 3 / 2 := by
    rw [htel]
    have h1 : ‖(U - 1) * V * W‖ ≤ (2 / 7) * (9 / 7) * (9 / 7) :=
      (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans
        (mul_le_mul (mul_le_mul hU.1 hV.2 (norm_nonneg _) (by norm_num))
          hW.2 (norm_nonneg _) (by norm_num)))
    have h2 : ‖(V - 1) * W‖ ≤ (2 / 7) * (9 / 7) :=
      (norm_mul_le _ _).trans (mul_le_mul hV.1 hW.2 (norm_nonneg _) (by norm_num))
    have h3 : ‖(U - 1) * V * W + (V - 1) * W + (W - 1)‖ ≤ ‖(U - 1) * V * W‖ + ‖(V - 1) * W‖ + ‖W -
      1‖ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    linarith [hW.1]
  exact isUnit_and_norm_inv_one_add_le hdiff
/-- For matrices `A, B, C` in the neighborhood `‖A‖ ≤ 1 / 4`, `‖B‖ ≤ 1 / 4`, `‖C‖ ≤ 1 / 4`, `I +
\mathrm{Cay}(A)\mathrm{Cay}(B)\mathrm{Cay}(C)` is invertible (`main_arxiv.tex:1062–1073`). -/
theorem isUnit_one_add_cayleyTransform_mul_three {A B C : Matrix n n ℂ} (hA : ‖A‖ ≤ 1 / 4) (hB :
  ‖B‖ ≤ 1 / 4) (hC : ‖C‖ ≤ 1 / 4) : IsUnit (1 + cayleyTransform A * cayleyTransform B *
  cayleyTransform C) := (isUnit_and_norm_inv_one_add_cayleyTransform_mul_three hA hB hC).1
/-- When `1 + M` is invertible, `1 - (2⁻¹ : ℂ) • cayleyTransformInv M` is invertible with inverse
`(2⁻¹ : ℂ) • (1 + M)`. -/
theorem isUnit_one_sub_half_cayleyTransformInv {M : Matrix n n ℂ} (hM : IsUnit (1 + M)) : IsUnit (1
  - (2⁻¹ : ℂ) • cayleyTransformInv M) := by
  have hleft : (1 + M)⁻¹ * (1 + M) = 1 := nonsing_inv_mul_of_isUnit hM
  have hright : (1 + M) * (1 + M)⁻¹ = 1 := mul_nonsing_inv_of_isUnit hM
  have hsub : 1 - (2⁻¹ : ℂ) • cayleyTransformInv M = (2 : ℂ) • (1 + M)⁻¹ := by
    rw [cayleyTransformInv_def]; conv_lhs => lhs; rw [← hleft]
    simp only [mul_add, mul_sub, mul_one, smul_smul]; module
  rw [hsub]; refine (isUnit_and_inv_eq_of_mul_eq_one (B := (2⁻¹ : ℂ) • (1 + M)) ?_ ?_).1
  · rw [smul_mul_assoc, mul_smul_comm, smul_smul]; norm_num; exact hleft
  · rw [smul_mul_assoc, mul_smul_comm, smul_smul]; norm_num; exact hright
/-- Right-inverse identity $\mathrm{Cay}(\mathrm{Cay}^{-1}(M)) = M$ when $I + M$ is invertible. -/
theorem cayleyTransform_cayleyTransformInv {M : Matrix n n ℂ} (hM : IsUnit (1 + M)) :
  cayleyTransform (cayleyTransformInv M) = M := by
  have hleft : (1 + M)⁻¹ * (1 + M) = 1 := nonsing_inv_mul_of_isUnit hM
  have hright : (1 + M) * (1 + M)⁻¹ = 1 := mul_nonsing_inv_of_isUnit hM
  have hsub : 1 - (2⁻¹ : ℂ) • cayleyTransformInv M = (2 : ℂ) • (1 + M)⁻¹ := by
    rw [cayleyTransformInv_def]; conv_lhs => lhs; rw [← hleft]
    simp only [mul_add, mul_sub, mul_one, smul_smul]; module
  have hadd : 1 + (2⁻¹ : ℂ) • cayleyTransformInv M = (2 : ℂ) • ((1 + M)⁻¹ * M) := by
    rw [cayleyTransformInv_def]; conv_lhs => lhs; rw [← hleft]
    simp only [mul_add, mul_sub, mul_one, smul_smul]; module
  have hinv : ((2 : ℂ) • (1 + M)⁻¹)⁻¹ = (2⁻¹ : ℂ) • (1 + M) := by
    refine (isUnit_and_inv_eq_of_mul_eq_one ?_ ?_).2
    · rw [smul_mul_assoc, mul_smul_comm, smul_smul]; norm_num; exact hleft
    · rw [smul_mul_assoc, mul_smul_comm, smul_smul]; norm_num; exact hright
  rw [cayleyTransform_def, hsub, hadd, hinv, smul_mul_assoc, mul_smul_comm, smul_smul]
  norm_num; rw [← Matrix.mul_assoc, hright, Matrix.one_mul]
/-- Exact 3-factor Cayley–BCH composition identity (Proposition 3.1, Eq. (16),
`eq:3-Cayley-composition`, `main_arxiv.tex:550`). -/
theorem cayleyTransform_cayleyBCH3 {A B C : Matrix n n ℂ} (hABC : IsUnit (1 + cayleyTransform A *
  cayleyTransform B * cayleyTransform C)) : cayleyTransform (cayleyBCH3 A B C) = cayleyTransform A
  * cayleyTransform B * cayleyTransform C := by
  rw [cayleyBCH3_def]; exact cayleyTransform_cayleyTransformInv hABC
/-- The right-hand factor expression for $\Omega(A, B, C)$ in the proof of Proposition 3.1
(`main_arxiv.tex:577–580, 1027–1031`). -/
theorem cayleyBCH3_eq_neg_two_mul {A B C : Matrix n n ℂ} (hABC : IsUnit (1 + cayleyTransform A *
  cayleyTransform B * cayleyTransform C)) : cayleyBCH3 A B C = -(2 : ℂ) • ((1 - cayleyTransform A *
  cayleyTransform B * cayleyTransform C) * (1 + cayleyTransform A * cayleyTransform B *
  cayleyTransform C)⁻¹) := by
  let M := cayleyTransform A * cayleyTransform B * cayleyTransform C
  have hleft : (1 + M)⁻¹ * (1 + M) = 1 := nonsing_inv_mul_of_isUnit hABC
  have hright : (1 + M) * (1 + M)⁻¹ = 1 := mul_nonsing_inv_of_isUnit hABC
  have hcomm : (1 + M) * (1 - M) = (1 - M) * (1 + M) := by noncomm_ring
  have hinvcomm : (1 + M)⁻¹ * (1 - M) = (1 - M) * (1 + M)⁻¹ := by
    calc (1 + M)⁻¹ * (1 - M)
        = (1 + M)⁻¹ * (1 - M) * ((1 + M) * (1 + M)⁻¹) := by rw [hright, Matrix.mul_one]
      _ = (1 + M)⁻¹ * ((1 + M) * (1 - M)) * (1 + M)⁻¹ := by rw [hcomm]; noncomm_ring
      _ = ((1 + M)⁻¹ * (1 + M)) * (1 - M) * (1 + M)⁻¹ := by noncomm_ring
      _ = (1 - M) * (1 + M)⁻¹ := by rw [hleft, Matrix.one_mul]
  rw [cayleyBCH3_def, cayleyTransformInv_def]
  change -(2 : ℂ) • ((1 + M)⁻¹ * (1 - M)) = -(2 : ℂ) • ((1 - M) * (1 + M)⁻¹); rw [hinvcomm]
/-- The Cayley transform maps any admissible element of $\mathfrak{g}(J)$ (`IsUnit J`) into $G(J)$
(`main_arxiv.tex:247`). -/
theorem cayleyTransform_mem_quadraticLieGroup {J X : Matrix n n ℂ} (hJ : IsUnit J) (hX : X ∈
  quadraticLieAlgebra J) (hu : IsUnit (1 - (2⁻¹ : ℂ) • X)) : cayleyTransform X ∈ quadraticLieGroup
  J := by
  rw [mem_quadraticLieAlgebra_iff, isQuadraticLieAlgebraElem_iff] at hX
  rw [mem_quadraticLieGroup_iff, isQuadraticLieGroupElem_iff, cayleyTransform_def]
  let U := 1 - (2⁻¹ : ℂ) • X; let V := 1 + (2⁻¹ : ℂ) • X
  have hUleft : U⁻¹ * U = 1 := nonsing_inv_mul_of_isUnit hu
  have hUright : U * U⁻¹ = 1 := mul_nonsing_inv_of_isUnit hu
  have hUH : Uᴴ * (U⁻¹)ᴴ = 1 := by rw [← conjTranspose_mul, hUleft, conjTranspose_one]
  have hVJ : V * J = J * Uᴴ := by
    dsimp [U, V]; rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_one]
    calc (1 + (2⁻¹ : ℂ) • X) * J
        = J + (2⁻¹ : ℂ) • (X * J + J * Xᴴ) - (2⁻¹ : ℂ) • (J * Xᴴ) := by
          simp only [add_mul, one_mul, smul_mul_assoc, smul_add]; module
      _ = J * (1 - star (2⁻¹ : ℂ) • Xᴴ) := by
          rw [hX, smul_zero, add_zero, star_inv₀, star_ofNat, mul_sub, mul_one, mul_smul_comm]
  have hJV : J * Vᴴ = U * J := by
    dsimp [U, V]; rw [conjTranspose_add, conjTranspose_smul, conjTranspose_one]
    calc J * (1 + star (2⁻¹ : ℂ) • Xᴴ)
        = J + (2⁻¹ : ℂ) • (X * J + J * Xᴴ) - (2⁻¹ : ℂ) • (X * J) := by
          rw [star_inv₀, star_ofNat]; simp only [mul_add, mul_one, mul_smul_comm, smul_add]; module
      _ = (1 - (2⁻¹ : ℂ) • X) * J := by
          rw [hX, smul_zero, add_zero, sub_mul, one_mul, smul_mul_assoc]
  have hVU : V * U = U * V := by
    dsimp [U, V]
    simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
    module
  have huUH : IsUnit Uᴴ := (isUnit_and_inv_eq_of_mul_eq_one hUH
    (by rw [← conjTranspose_mul, hUright, conjTranspose_one])).1
  have huV : IsUnit V := by
    have hVeq : V = (V * J) * J⁻¹ := by
      rw [Matrix.mul_assoc, mul_nonsing_inv_of_isUnit hJ, Matrix.mul_one]
    rw [hVeq, hVJ]
    exact (hJ.mul huUH).mul (isUnit_and_inv_eq_of_mul_eq_one (nonsing_inv_mul_of_isUnit hJ)
      (mul_nonsing_inv_of_isUnit hJ)).1
  refine ⟨(isUnit_and_inv_eq_of_mul_eq_one hUleft hUright).1.mul huV, ?_⟩
  change (U⁻¹ * V) * J * (U⁻¹ * V)ᴴ = J; rw [conjTranspose_mul]
  calc U⁻¹ * V * J * (Vᴴ * (U⁻¹)ᴴ) = U⁻¹ * V * (J * Vᴴ) * (U⁻¹)ᴴ := by noncomm_ring
    _ = U⁻¹ * (V * U) * J * (U⁻¹)ᴴ := by rw [hJV]; noncomm_ring
    _ = (U⁻¹ * U) * (V * J) * (U⁻¹)ᴴ := by rw [hVU]; noncomm_ring
    _ = J * (Uᴴ * (U⁻¹)ᴴ) := by rw [hUleft, hVJ]; noncomm_ring
    _ = J := by rw [hUH, Matrix.mul_one]
/-- The inverse Cayley transform maps any admissible element of $G(J)$ into $\mathfrak{g}(J)$
(`main_arxiv.tex:247`). -/
theorem cayleyTransformInv_mem_quadraticLieAlgebra {J M : Matrix n n ℂ} (hM : M ∈ quadraticLieGroup
  J) (hu : IsUnit (1 + M)) : cayleyTransformInv M ∈ quadraticLieAlgebra J := by
  rw [mem_quadraticLieGroup_iff, isQuadraticLieGroupElem_iff] at hM
  rw [mem_quadraticLieAlgebra_iff, isQuadraticLieAlgebraElem_iff, cayleyTransformInv_def]
  let W := 1 + M; let Z := 1 - M; have hWleft : W⁻¹ * W = 1 := nonsing_inv_mul_of_isUnit hu
  have hWH : Wᴴ * (W⁻¹)ᴴ = 1 := by rw [← conjTranspose_mul, hWleft, conjTranspose_one]
  have hZW : Z * J * Wᴴ + W * J * Zᴴ = 0 := by
    dsimp [W, Z]; rw [conjTranspose_add, conjTranspose_sub, conjTranspose_one]
    calc (1 - M) * J * (1 + Mᴴ) + (1 + M) * J * (1 - Mᴴ)
        = (2 : ℂ) • J - (2 : ℂ) • (M * J * Mᴴ) := by
          simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, Matrix.mul_assoc]; module
      _ = 0 := by rw [hM.2, sub_self]
  change (-(2 : ℂ) • (W⁻¹ * Z)) * J + J * (-(2 : ℂ) • (W⁻¹ * Z))ᴴ = 0
  rw [conjTranspose_smul, conjTranspose_mul]
  have hsum : (W⁻¹ * Z) * J + J * (Zᴴ * (W⁻¹)ᴴ) = 0 := by
    calc (W⁻¹ * Z) * J + J * (Zᴴ * (W⁻¹)ᴴ)
        = (W⁻¹ * Z) * J * (Wᴴ * (W⁻¹)ᴴ) + (W⁻¹ * W) * J * (Zᴴ * (W⁻¹)ᴴ) := by
          rw [hWH, hWleft, Matrix.mul_one, Matrix.one_mul]
      _ = W⁻¹ * (Z * J * Wᴴ + W * J * Zᴴ) * (W⁻¹)ᴴ := by noncomm_ring
      _ = 0 := by rw [hZW, Matrix.mul_zero, Matrix.zero_mul]
  simp only [star_neg, star_ofNat, smul_mul_assoc, mul_smul_comm, ← smul_add, hsum, smul_zero]
/-- If $A, B, C \in \mathfrak{g}(J)$ (`IsUnit J`) are in the Cayley domain, then $\Omega(A, B, C)
\in \mathfrak{g}(J)$ (Proposition 3.1, `main_arxiv.tex:546–550`). -/
theorem cayleyBCH3_mem_quadraticLieAlgebra {J A B C : Matrix n n ℂ} (hJ : IsUnit J) (hA : A ∈
  quadraticLieAlgebra J) (hB : B ∈ quadraticLieAlgebra J) (hC : C ∈ quadraticLieAlgebra J) (huA :
  IsUnit (1 - (2⁻¹ : ℂ) • A)) (huB : IsUnit (1 - (2⁻¹ : ℂ) • B)) (huC : IsUnit (1 - (2⁻¹ : ℂ) • C))
  (hABC : IsUnit (1 + cayleyTransform A * cayleyTransform B * cayleyTransform C)) : cayleyBCH3 A B
  C ∈ quadraticLieAlgebra J := by
  rw [cayleyBCH3_def]
  have hmem : ∀ {X : Matrix n n ℂ}, X ∈ quadraticLieAlgebra J → IsUnit (1 - (2⁻¹ : ℂ) • X) →
    cayleyTransform X ∈ quadraticLieSubmonoid J := fun hX hu => by
    rw [mem_quadraticLieSubmonoid_iff, ← mem_quadraticLieGroup_iff]
    exact cayleyTransform_mem_quadraticLieGroup hJ hX hu
  have hprod : cayleyTransform A * cayleyTransform B * cayleyTransform C ∈ quadraticLieGroup J := by
    rw [mem_quadraticLieGroup_iff, ← mem_quadraticLieSubmonoid_iff]
    exact (quadraticLieSubmonoid J).mul_mem
      ((quadraticLieSubmonoid J).mul_mem (hmem hA huA) (hmem hB huB)) (hmem hC huC)
  exact cayleyTransformInv_mem_quadraticLieAlgebra hprod hABC
/-- Degree-$\le 3$ Taylor polynomial of $\mathrm{Cay}(X)$ (Appendix C, `main_arxiv.tex:1041`). -/
noncomputable def cayleyTaylor3 (X : Matrix n n ℂ) : Matrix n n ℂ := 1 + X + (2⁻¹ : ℂ) • X ^ 2 +
  (4⁻¹ : ℂ) • X ^ 3

theorem cayleyTaylor3_def (X : Matrix n n ℂ) : cayleyTaylor3 X = 1 + X + (2⁻¹ : ℂ) • X ^ 2 + (4⁻¹ :
  ℂ) • X ^ 3 := by rfl
/-- Finite geometric series identity for `cayleyTaylor3`: $(I - X/2)(I + X + X^2/2 + X^3/4) = I +
X/2 - X^4/8$. -/
theorem one_sub_half_mul_cayleyTaylor3 (X : Matrix n n ℂ) : (1 - (2⁻¹ : ℂ) • X) * cayleyTaylor3 X =
  1 + (2⁻¹ : ℂ) • X - (8⁻¹ : ℂ) • X ^ 4 := by
  rw [cayleyTaylor3_def]
  simp only [sub_mul, mul_add, one_mul, mul_one, mul_assoc, smul_mul_assoc, mul_smul_comm,
    pow_succ, pow_zero]; module
/-- Exact fourth-order remainder identity for `cayleyTransform`: $\mathrm{Cay}(X) = (I + X + X^2/2
+ X^3/4) + \frac{1}{8}(I - X/2)^{-1} X^4$. -/
theorem cayleyTransform_eq_cayleyTaylor3_add {X : Matrix n n ℂ} (hX : IsUnit (1 - (2⁻¹ : ℂ) • X)) :
  cayleyTransform X = cayleyTaylor3 X + (8⁻¹ : ℂ) • ((1 - (2⁻¹ : ℂ) • X)⁻¹ * X ^ 4) := by
  have hleft : (1 - (2⁻¹ : ℂ) • X)⁻¹ * (1 - (2⁻¹ : ℂ) • X) = 1 := nonsing_inv_mul_of_isUnit hX
  have h1 : 1 + (2⁻¹ : ℂ) • X = (1 - (2⁻¹ : ℂ) • X) * cayleyTaylor3 X + (8⁻¹ : ℂ) • X ^ 4 := by
    rw [one_sub_half_mul_cayleyTaylor3]; module
  rw [cayleyTransform_def, h1, mul_add, mul_smul_comm, ← Matrix.mul_assoc, hleft, Matrix.one_mul]
/-- The Appendix C degree-$\le 3$ polynomial identity (`main_arxiv.tex:1041–1059`). -/
theorem appendix_c_cayleyBCH3Poly_identity
    (A B C : Matrix n n ℂ) :
    let U₁ := A + B + C; let U₂ := (2⁻¹ : ℂ) • (A ^ 2 + B ^ 2 + C ^ 2) + A * B + A * C + B * C
    let U₃ := (4⁻¹ : ℂ) • (A ^ 3 + B ^ 3 + C ^ 3) +
      (2⁻¹ : ℂ) • (A ^ 2 * B + A * B ^ 2 + A ^ 2 * C + A * C ^ 2 + B ^ 2 * C + B * C ^ 2) +
      A * B * C
    U₁ + U₂ + U₃ - (2⁻¹ : ℂ) • (U₁ ^ 2 + U₁ * U₂ + U₂ * U₁) + (4⁻¹ : ℂ) • U₁ ^ 3 =
      cayleyBCH3Poly A B C := by
  dsimp only; rw [cayleyBCH3Poly_def]
  simp only [matrixCommutator_def, add_mul, mul_add, sub_mul, mul_sub, mul_assoc, pow_succ,
    pow_zero, one_mul, mul_smul_comm, smul_mul_assoc]; module
/-- Decomposition of `cayleyBCH3` into `cayleyBCH3Poly` and `cayleyBCH3Remainder` (Proposition 3.1,
Eq. (17), `main_arxiv.tex:558–562`). -/
theorem cayleyBCH3_eq_poly_add_remainder (A B C : Matrix n n ℂ) : cayleyBCH3 A B C = cayleyBCH3Poly
  A B C + cayleyBCH3Remainder A B C := by rw [cayleyBCH3Remainder_def]; abel

/-! ### Corollaries 3.1 & 3.2 and Remark 6: 2-Factor BCH, sBCH, and General $c$-Cayley -/

omit [DecidableEq n] in
/-- Setting $C = 0$ in `cayleyBCH3Poly` yields `cayleyBCH2Poly` (Corollary 3.1, Eq. (19)). -/
theorem cayleyBCH3Poly_zero_right (A B : Matrix n n ℂ) :
    cayleyBCH3Poly A B 0 = cayleyBCH2Poly A B := by
  rw [cayleyBCH3Poly_def, cayleyBCH2Poly_def]
  simp only [matrixCommutator_def, mul_zero, zero_mul, add_zero, sub_zero, smul_zero]
/-- Setting $C = 0$ in `cayleyBCH3` yields `cayleyBCH2` (`main_arxiv.tex:591, 598`). -/
theorem cayleyBCH3_zero_right (A B : Matrix n n ℂ) : cayleyBCH3 A B 0 = cayleyBCH2 A B := by
  rw [cayleyBCH3_def, cayleyBCH2_def, cayleyTransform_zero, Matrix.mul_one]
/-- Setting $C = 0$ in `cayleyBCH3Remainder` yields `cayleyBCH2Remainder` (`main_arxiv.tex:591`). -/
theorem cayleyBCH3Remainder_zero_right (A B : Matrix n n ℂ) : cayleyBCH3Remainder A B 0 =
  cayleyBCH2Remainder A B := by
  rw [cayleyBCH3Remainder_def, cayleyBCH2Remainder_def, cayleyBCH3_zero_right,
    cayleyBCH3Poly_zero_right]
/-- Corollary 3.1 (`eq:2_Cayley_composition`, `eq:composition_matrix-2`, `main_arxiv.tex:593–612`):
2-factor Cayley–BCH composition and polynomial-plus-remainder decomposition. -/
theorem corollary_bch2_composition {A B : Matrix n n ℂ} (hAB : IsUnit (1 + cayleyTransform A *
  cayleyTransform B)) : cayleyTransform A * cayleyTransform B = cayleyTransform (cayleyBCH2 A B) ∧
  cayleyBCH2 A B = cayleyBCH2Poly A B + cayleyBCH2Remainder A B := by
  refine ⟨?_, by rw [cayleyBCH2Remainder_def]; abel⟩
  rw [← cayleyBCH3_zero_right]
  have hAB0 : IsUnit (1 + cayleyTransform A * cayleyTransform B * cayleyTransform 0) := by
    simpa [cayleyTransform_zero] using hAB
  simpa [cayleyTransform_zero] using (cayleyTransform_cayleyBCH3 hAB0).symm
/-- Setting $C = A$ in `cayleyBCH3Poly` yields `cayleySBCHPoly` (Corollary 3.2, Eq. (21)). -/
theorem cayleyBCH3Poly_self_right (A B : Matrix n n ℂ) : cayleyBCH3Poly A B A = cayleySBCHPoly A B
  := by
  rw [cayleyBCH3Poly_def, cayleySBCHPoly_def]
  simp only [matrixCommutator_def, sub_mul, mul_sub, mul_assoc, pow_succ, pow_zero, one_mul]; module
/-- Setting $C = A$ in `cayleyBCH3` yields `cayleySBCH` (`main_arxiv.tex:591, 642`). -/
theorem cayleyBCH3_self_right (A B : Matrix n n ℂ) : cayleyBCH3 A B A = cayleySBCH A B := by rw
  [cayleyBCH3_def, cayleySBCH_def]
/-- Setting $C = A$ in `cayleyBCH3Remainder` yields `cayleySBCHRemainder` (`main_arxiv.tex:591`).
-/
theorem cayleyBCH3Remainder_self_right (A B : Matrix n n ℂ) : cayleyBCH3Remainder A B A =
  cayleySBCHRemainder A B := by
  rw [cayleyBCH3Remainder_def, cayleySBCHRemainder_def, cayleyBCH3_self_right,
    cayleyBCH3Poly_self_right]
/-- Corollary 3.2 (`eq:2-Cayley-composition`, `eq:composition_matrix_2`, `main_arxiv.tex:637–655`):
symmetric 3-factor Cayley–sBCH composition and polynomial-plus-remainder decomposition. -/
theorem corollary_sbch_composition {A B : Matrix n n ℂ} (hABA : IsUnit (1 + cayleyTransform A *
  cayleyTransform B * cayleyTransform A)) : cayleyTransform A * cayleyTransform B * cayleyTransform
  A = cayleyTransform (cayleySBCH A B) ∧ cayleySBCH A B = cayleySBCHPoly A B + cayleySBCHRemainder
  A B := by
  rw [← cayleyBCH3_self_right]; refine ⟨(cayleyTransform_cayleyBCH3 hABA).symm, ?_⟩
  rw [cayleyBCH3_self_right, cayleySBCHRemainder_def]; abel
/-- The degree-$\le 3$ polynomial truncation of the general $(c_1, c_2)$-Cayley 2-factor
composition (Remark 6, `main_arxiv.tex:615–634`). -/
noncomputable def cCayleyBCH2Poly (c₁ c₂ : ℂ) (A B : Matrix n n ℂ) : Matrix n n ℂ :=
  let s₁ := c₁ + star c₁; let s₂ := c₂ + star c₂; let U₁ := s₁ • A + s₂ • B
  let U₂ := (c₁ * s₁) • A ^ 2 + (c₂ * s₂) • B ^ 2 + (s₁ * s₂) • (A * B)
  let U₃ := (c₁ ^ 2 * s₁) • A ^ 3 + (c₂ ^ 2 * s₂) • B ^ 3 +
    (c₁ * s₁ * s₂) • (A ^ 2 * B) + (s₁ * c₂ * s₂) • (A * B ^ 2)
  U₁ + U₂ + U₃ - (2⁻¹ : ℂ) • (U₁ ^ 2 + U₁ * U₂ + U₂ * U₁) + (4⁻¹ : ℂ) • U₁ ^ 3

theorem cCayleyBCH2Poly_def
    (c₁ c₂ : ℂ) (A B : Matrix n n ℂ) :
    cCayleyBCH2Poly c₁ c₂ A B =
      let s₁ := c₁ + star c₁; let s₂ := c₂ + star c₂; let U₁ := s₁ • A + s₂ • B
      let U₂ := (c₁ * s₁) • A ^ 2 + (c₂ * s₂) • B ^ 2 + (s₁ * s₂) • (A * B)
      let U₃ := (c₁ ^ 2 * s₁) • A ^ 3 + (c₂ ^ 2 * s₂) • B ^ 3 +
        (c₁ * s₁ * s₂) • (A ^ 2 * B) + (s₁ * c₂ * s₂) • (A * B ^ 2)
      U₁ + U₂ + U₃ - (2⁻¹ : ℂ) • (U₁ ^ 2 + U₁ * U₂ + U₂ * U₁) + (4⁻¹ : ℂ) • U₁ ^ 3 := by rfl

/-! ### Section 3.2 & Appendix A: CFCT Coefficient Identities and Generator Expansion -/
omit [DecidableEq n] in
/-- BCH development (`eq:BCH-develop`, `main_arxiv.tex:675–681`): Expansion of `cayleyBCH3Poly`
when each stage $\Omega_i = \sum_{j=1}^2 \alpha_{i,j} A_j$ is a real linear combination of
$A_1, A_2$. -/
theorem cayleyBCH3Poly_linearComb_eq_bchDevelop (α : Fin 3 → Fin 2 → ℝ) (A : Fin 2 → Matrix n n ℂ) :
    let Ω : Fin 3 → Matrix n n ℂ := fun i => ∑ j : Fin 2, (α i j : ℂ) • A j
    cayleyBCH3Poly (Ω 0) (Ω 1) (Ω 2) =
      (∑ i : Fin 3, ∑ j : Fin 2, (α i j : ℂ) • A j) +
      (2⁻¹ : ℂ) • (∑ i : Fin 2, ∑ j : Fin 2,
        ((α 0 i * α 1 j + α 0 i * α 2 j + α 1 i * α 2 j : ℝ) : ℂ) •
          matrixCommutator (A i) (A j)) -
      (4⁻¹ : ℂ) • (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
        (cfctCubicCoeff α i j k : ℂ) • (A i * A j * A k)) := by
  dsimp only; rw [cayleyBCH3Poly_def]
  simp only [Fin.sum_univ_three, Fin.sum_univ_two, cfctCubicCoeff_def, matrixCommutator_def,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, add_mul, mul_add, sub_mul, mul_sub,
    mul_assoc, smul_add, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul]; module
/-- Fundamental cubic root identity $\alpha_{11}(1 - \alpha_{11})^2 = \frac{1}{6}$ (Eq. (23),
`eq:coefs`, and Appendix A, `main_arxiv.tex:695, 978–991`). -/
theorem cfctAlpha11_mul_one_sub_sq : cfctAlpha11 * (1 - cfctAlpha11) ^ 2 = 1 / 6 := by
  let u : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ)
  have hu2 : (2 : ℝ) ^ (2 / 3 : ℝ) = u ^ 2 := by
    dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hu3 : u ^ 3 = 2 := by
    dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  calc cfctAlpha11 * (1 - cfctAlpha11) ^ 2
      = (u / 3 + u ^ 2 / 6 + 2 / 3) * (1 - (u / 3 + u ^ 2 / 6 + 2 / 3)) ^ 2 := by
        rw [cfctAlpha11_def, hu2]
    _ = (16 + 8 * u ^ 3 + (u ^ 3) ^ 2 - 12 * u * (2 - u ^ 3) -
          6 * u ^ 2 * (2 - u ^ 3)) / 216 := by ring
    _ = 1 / 6 := by rw [hu3]; norm_num
/-- First order condition of Appendix A (`main_arxiv.tex:979`). -/
theorem cfctAlpha_sum_col1 : cfctAlpha11 + cfctAlpha21 + cfctAlpha31 = 1 := by
  rw [cfctAlpha21_def, cfctAlpha31_def]; ring
/-- Second order condition of Appendix A (`main_arxiv.tex:980`). -/
theorem cfctAlpha_sum_col2 : cfctAlpha12 + cfctAlpha22 + cfctAlpha32 = 0 := by
  rw [cfctAlpha22_def, cfctAlpha32_def]; ring
/-- Third order condition of Appendix A (`main_arxiv.tex:981`). -/
theorem cfctAlpha_commutator_eq : cfctAlpha11 * cfctAlpha22 + cfctAlpha11 * cfctAlpha32 +
  cfctAlpha21 * cfctAlpha32 - cfctAlpha12 * cfctAlpha21 - cfctAlpha12 * cfctAlpha31 - cfctAlpha22 *
  cfctAlpha31 = -1 / 3 := by
  rw [cfctAlpha21_def, cfctAlpha31_def, cfctAlpha32_def, cfctAlpha22_def, cfctAlpha12_def]
  linear_combination -2 * cfctAlpha11_mul_one_sub_sq
/-- Fourth order condition of Appendix A (`main_arxiv.tex:982`). -/
theorem cfctAlpha_cubic_A1_eq : 2 * cfctAlpha11 * cfctAlpha21 * cfctAlpha31 + cfctAlpha11 ^ 2 *
  cfctAlpha21 + cfctAlpha11 * cfctAlpha21 ^ 2 + cfctAlpha11 ^ 2 * cfctAlpha31 + cfctAlpha11 *
  cfctAlpha31 ^ 2 + cfctAlpha21 ^ 2 * cfctAlpha31 + cfctAlpha21 * cfctAlpha31 ^ 2 = 1 / 3 := by
  rw [cfctAlpha21_def, cfctAlpha31_def]; linear_combination 2 * cfctAlpha11_mul_one_sub_sq
/-- Exact polynomial form of $C_{0,0,1}(\alpha)$ (coefficient of $A_1^2 A_2$, matching Appendix A
Eq. (5), `main_arxiv.tex:983–984`). -/
theorem cfctCubicCoeff_0_0_1_eq_appendix_a_eq5 (α : Fin 3 → Fin 2 → ℝ) :
    cfctCubicCoeff α 0 0 1 =
      2 * α 0 0 * α 1 1 * α 2 0 + α 0 0 * α 0 1 * α 1 0 + α 0 0 * α 0 1 * α 2 0 +
        α 0 0 * α 1 0 * α 1 1 + α 0 0 * α 2 0 * α 2 1 + α 1 0 * α 1 1 * α 2 0 +
        α 1 0 * α 2 0 * α 2 1 := by
  rw [cfctCubicCoeff_def]; ring
/-- Exact polynomial form of $C_{0,1,0}(\alpha)$ (coefficient of $A_1 A_2 A_1$, matching repaired
Appendix A Eq. (6), `main_arxiv.tex:985–986`, with $\alpha_{12}\alpha_{31}^2$). -/
theorem cfctCubicCoeff_0_1_0_eq_appendix_a_eq6_repaired (α : Fin 3 → Fin 2 → ℝ) :
    cfctCubicCoeff α 0 1 0 =
      2 * α 0 0 * α 1 0 * α 2 1 + α 0 0 ^ 2 * α 1 1 + α 0 0 ^ 2 * α 2 1 +
        α 0 1 * α 1 0 ^ 2 + α 1 0 ^ 2 * α 2 1 + α 0 1 * α 2 0 ^ 2 + α 1 1 * α 2 0 ^ 2 +
        2 * α 0 1 * α 1 0 * α 2 0 - 2 * α 0 0 * α 1 1 * α 2 0 := by
  rw [cfctCubicCoeff_def]; ring
/-- Fifth order condition of Appendix A (`main_arxiv.tex:983–984`, coefficient of $A_1^2 A_2$ and
$A_2 A_1^2$, i.e. $C_{0,0,1}(\alpha) = C_{1,0,0}(\alpha) = 0$). -/
theorem cfctAlpha_cubic_A1sqA2_eq : 2 * cfctAlpha11 * cfctAlpha22 * cfctAlpha31 + cfctAlpha11 *
  cfctAlpha12 * cfctAlpha21 + cfctAlpha11 * cfctAlpha12 * cfctAlpha31 + cfctAlpha11 * cfctAlpha21 *
  cfctAlpha22 + cfctAlpha11 * cfctAlpha31 * cfctAlpha32 + cfctAlpha21 * cfctAlpha22 * cfctAlpha31 +
  cfctAlpha21 * cfctAlpha31 * cfctAlpha32 = 0 := by
  rw [cfctAlpha21_def, cfctAlpha31_def, cfctAlpha32_def, cfctAlpha22_def, cfctAlpha12_def]; ring
/-- The cubic coefficient $C_{0,0,0}(\alpha)$ of $A_1^3$ equals $\frac{1}{3}$
(`main_arxiv.tex:982`). -/
theorem cfctCubicCoeff_0_0_0 : cfctCubicCoeff cfctAlpha 0 0 0 = 1 / 3 := by
  rw [cfctCubicCoeff_def]
  simp only [cfctAlpha_0_0, cfctAlpha_1_0, cfctAlpha_2_0, cfctAlpha21_def, cfctAlpha31_def]
  linear_combination 2 * cfctAlpha11_mul_one_sub_sq
/-- The cubic coefficient $C_{0,0,1}(\alpha)$ of $A_1^2 A_2$ vanishes (Appendix A Eq. (5),
`main_arxiv.tex:983–984`). -/
theorem cfctCubicCoeff_0_0_1 : cfctCubicCoeff cfctAlpha 0 0 1 = 0 := by
  rw [cfctCubicCoeff_def]
  simp only [cfctAlpha_0_0, cfctAlpha_0_1, cfctAlpha_1_0, cfctAlpha_1_1, cfctAlpha_2_0,
    cfctAlpha_2_1, cfctAlpha21_def, cfctAlpha31_def, cfctAlpha32_def, cfctAlpha22_def,
    cfctAlpha12_def]; ring
/-- The cubic coefficient $C_{0,1,0}(\alpha)$ of $A_1 A_2 A_1$ vanishes (repaired Appendix A
Eq. (6), `main_arxiv.tex:985–986`). -/
theorem cfctCubicCoeff_0_1_0 : cfctCubicCoeff cfctAlpha 0 1 0 = 0 := by
  rw [cfctCubicCoeff_def]
  simp only [cfctAlpha_0_0, cfctAlpha_0_1, cfctAlpha_1_0, cfctAlpha_1_1, cfctAlpha_2_0,
    cfctAlpha_2_1, cfctAlpha21_def, cfctAlpha31_def, cfctAlpha32_def, cfctAlpha22_def,
    cfctAlpha12_def]; ring
/-- The cubic coefficient $C_{1,0,0}(\alpha)$ of $A_2 A_1^2$ vanishes (Appendix A Eq. (5),
`main_arxiv.tex:983–984`, equal to $C_{0,0,1}(\alpha)$). -/
theorem cfctCubicCoeff_1_0_0 : cfctCubicCoeff cfctAlpha 1 0 0 = 0 := by
  rw [cfctCubicCoeff_def]
  simp only [cfctAlpha_0_0, cfctAlpha_0_1, cfctAlpha_1_0, cfctAlpha_1_1, cfctAlpha_2_0,
    cfctAlpha_2_1, cfctAlpha21_def, cfctAlpha31_def, cfctAlpha32_def, cfctAlpha22_def,
    cfctAlpha12_def]; ring
/-- Exact generator matching identity for the CFCT stages (`main_arxiv.tex:675–707`). -/
theorem cayleyBCH3Poly_cfctStages_eq_cmtGenerator_add_quintic (A₁ A₂ : Matrix n n ℂ) :
  cayleyBCH3Poly (cfctStage1 A₁ A₂) (cfctStage2 A₁) (cfctStage3 A₁ A₂) = cmtGenerator A₁ A₂ + (((1
  - cfctAlpha11) * cfctAlpha12 ^ 2 / 2 : ℝ) : ℂ) • (A₁ * A₂ ^ 2 + A₂ ^ 2 * A₁) - (((2 - 3 *
  cfctAlpha11) * cfctAlpha12 ^ 2 / 2 : ℝ) : ℂ) • (A₂ * A₁ * A₂) := by
  have h1 : (cfctAlpha11 : ℂ) * ((1 : ℂ) - (cfctAlpha11 : ℂ)) ^ 2 = (6⁻¹ : ℂ) := by
    have h := congrArg (Complex.ofReal) cfctAlpha11_mul_one_sub_sq
    push_cast at h; simpa using h
  rw [cayleyBCH3Poly_def, cmtGenerator_def, cfctStage1_def, cfctStage2_def, cfctStage3_def,
    cfctAlpha21_def, cfctAlpha12_def]
  simp only [matrixCommutator_def, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat, add_mul, mul_add, sub_mul, mul_sub, mul_assoc,
    pow_succ, pow_zero, one_mul, smul_add, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul]
  match_scalars
  all_goals first
    | linear_combination | linear_combination h1 | linear_combination -h1
    | linear_combination -(2⁻¹ : ℂ) * h1
/-- Time-reversal symmetry of `cayleyBCH3`: $\Omega(-C, -B, -A) = -\Omega(A, B, C)$ when $\|A\|,
\|B\|, \|C\| \le 1/4$. -/
theorem cayleyBCH3_neg_reverse {A B C : Matrix n n ℂ} (hA : ‖A‖ ≤ 1 / 4) (hB : ‖B‖ ≤ 1 / 4) (hC :
  ‖C‖ ≤ 1 / 4) : cayleyBCH3 (-C) (-B) (-A) = -cayleyBCH3 A B C := by
  have hinvX : ∀ X : Matrix n n ℂ, ‖X‖ ≤ 1 / 4 → cayleyTransform (-X) * cayleyTransform X = 1 ∧
    cayleyTransform X * cayleyTransform (-X) = 1 := by
    intro X hX
    have hu1 : IsUnit (1 - (2⁻¹ : ℂ) • X) := isUnit_one_sub_half_of_norm_lt_two (by linarith)
    have hU : 1 - (2⁻¹ : ℂ) • (-X) = 1 + (2⁻¹ : ℂ) • X := by module
    have hV : 1 + (2⁻¹ : ℂ) • (-X) = 1 - (2⁻¹ : ℂ) • X := by module
    have hu2 : IsUnit (1 + (2⁻¹ : ℂ) • X) := by
      rw [← hU]; exact isUnit_one_sub_half_of_norm_lt_two (by rw [norm_neg]; linarith)
    refine ⟨?_, ?_⟩
    · rw [cayleyTransform_def, cayleyTransform_def, hU, hV]
      calc (1 + (2⁻¹ : ℂ) • X)⁻¹ * (1 - (2⁻¹ : ℂ) • X) *
            ((1 - (2⁻¹ : ℂ) • X)⁻¹ * (1 + (2⁻¹ : ℂ) • X)) =
          (1 + (2⁻¹ : ℂ) • X)⁻¹ * ((1 - (2⁻¹ : ℂ) • X) * (1 - (2⁻¹ : ℂ) • X)⁻¹) *
            (1 + (2⁻¹ : ℂ) • X) := by noncomm_ring
        _ = 1 := by
          rw [mul_nonsing_inv_of_isUnit hu1, Matrix.mul_one, nonsing_inv_mul_of_isUnit hu2]
    · rw [cayleyTransform_def, cayleyTransform_def, hU, hV]
      calc (1 - (2⁻¹ : ℂ) • X)⁻¹ * (1 + (2⁻¹ : ℂ) • X) *
            ((1 + (2⁻¹ : ℂ) • X)⁻¹ * (1 - (2⁻¹ : ℂ) • X)) =
          (1 - (2⁻¹ : ℂ) • X)⁻¹ * ((1 + (2⁻¹ : ℂ) • X) * (1 + (2⁻¹ : ℂ) • X)⁻¹) *
            (1 - (2⁻¹ : ℂ) • X) := by noncomm_ring
        _ = 1 := by
          rw [mul_nonsing_inv_of_isUnit hu2, Matrix.mul_one, nonsing_inv_mul_of_isUnit hu1]
  obtain ⟨hA1, hA2⟩ := hinvX A hA; obtain ⟨hB1, hB2⟩ := hinvX B hB; obtain ⟨hC1, hC2⟩ := hinvX C hC
  let M := cayleyTransform A * cayleyTransform B * cayleyTransform C
  let M' := cayleyTransform (-C) * cayleyTransform (-B) * cayleyTransform (-A)
  have hM'M : M' * M = 1 := by
    dsimp [M, M']
    calc cayleyTransform (-C) * cayleyTransform (-B) * cayleyTransform (-A) *
          (cayleyTransform A * cayleyTransform B * cayleyTransform C) =
        cayleyTransform (-C) * (cayleyTransform (-B) *
          (cayleyTransform (-A) * cayleyTransform A) * cayleyTransform B) *
          cayleyTransform C := by noncomm_ring
      _ = 1 := by rw [hA1, Matrix.mul_one, hB1, Matrix.mul_one, hC1]
  have hMM' : M * M' = 1 := by
    dsimp [M, M']
    calc cayleyTransform A * cayleyTransform B * cayleyTransform C *
          (cayleyTransform (-C) * cayleyTransform (-B) * cayleyTransform (-A)) =
        cayleyTransform A * (cayleyTransform B *
          (cayleyTransform C * cayleyTransform (-C)) * cayleyTransform (-B)) *
          cayleyTransform (-A) := by noncomm_ring
      _ = 1 := by rw [hC2, Matrix.mul_one, hB2, Matrix.mul_one, hA2]
  have huM : IsUnit (1 + M) := isUnit_one_add_cayleyTransform_mul_three hA hB hC
  have hleft : (1 + M)⁻¹ * (1 + M) = 1 := nonsing_inv_mul_of_isUnit huM
  have hright : (1 + M) * (1 + M)⁻¹ = 1 := mul_nonsing_inv_of_isUnit huM
  have h1M' : (1 + M') * ((1 + M)⁻¹ * M) = 1 := by
    calc (1 + M') * ((1 + M)⁻¹ * M) = (M' * M + M') * ((1 + M)⁻¹ * M) := by rw [hM'M]
      _ = M' * ((1 + M) * (1 + M)⁻¹) * M := by noncomm_ring
      _ = 1 := by rw [hright, Matrix.mul_one, hM'M]
  have h2M' : ((1 + M)⁻¹ * M) * (1 + M') = 1 := by
    calc ((1 + M)⁻¹ * M) * (1 + M') = (1 + M)⁻¹ * (M + M * M') := by noncomm_ring
      _ = 1 := by rw [hMM', add_comm M 1, hleft]
  have hinvM' : (1 + M')⁻¹ = (1 + M)⁻¹ * M := (isUnit_and_inv_eq_of_mul_eq_one h1M' h2M').2
  rw [cayleyBCH3_def, cayleyBCH3_def, cayleyTransformInv_def, cayleyTransformInv_def]
  change -(2 : ℂ) • ((1 + M')⁻¹ * (1 - M')) = -(-(2 : ℂ) • ((1 + M)⁻¹ * (1 - M)))
  have hsub : (1 + M)⁻¹ * M * (1 - M') = -((1 + M)⁻¹ * (1 - M)) := by
    calc (1 + M)⁻¹ * M * (1 - M') = (1 + M)⁻¹ * (M - M * M') := by noncomm_ring
      _ = -((1 + M)⁻¹ * (1 - M)) := by rw [hMM']; noncomm_ring
  rw [hinvM', hsub, smul_neg]
/-- Oddness of the exact CFCT generator under $A_1 \mapsto -A_1$ (`main_arxiv.tex:704–705`). -/
theorem cayleyBCH3_cfctStages_neg {A₁ A₂ : Matrix n n ℂ} (h1 : ‖cfctStage1 A₁ A₂‖ ≤ 1 / 4) (h2 :
  ‖cfctStage2 A₁‖ ≤ 1 / 4) (h3 : ‖cfctStage3 A₁ A₂‖ ≤ 1 / 4) : cayleyBCH3 (cfctStage1 (-A₁) A₂)
  (cfctStage2 (-A₁)) (cfctStage3 (-A₁) A₂) = -cayleyBCH3 (cfctStage1 A₁ A₂) (cfctStage2 A₁)
  (cfctStage3 A₁ A₂) := by
  have hs1 : cfctStage1 (-A₁) A₂ = -cfctStage3 A₁ A₂ := by
    rw [cfctStage1_def, cfctStage3_def]; module
  have hs2 : cfctStage2 (-A₁) = -cfctStage2 A₁ := by rw [cfctStage2_def, cfctStage2_def]; module
  have hs3 : cfctStage3 (-A₁) A₂ = -cfctStage1 A₁ A₂ := by
    rw [cfctStage1_def, cfctStage3_def]; module
  rw [hs1, hs2, hs3]; exact cayleyBCH3_neg_reverse h1 h2 h3
/-- Remark 8 (`main_arxiv.tex:737–740`): there do not exist real two-stage coefficients
$\beta_{11}, \beta_{21} \in \mathbb{R}$ satisfying $\beta_{11} + \beta_{21} = 1$ and
$-\frac{1}{4}(\beta_{11}^2 \beta_{21} + \beta_{21}^2 \beta_{11}) = -\frac{1}{12}$. -/
theorem remark_no_real_two_stage_fourth_order : ¬ ∃ β₁₁ β₂₁ : ℝ, β₁₁ + β₂₁ = 1 ∧ -(4⁻¹ : ℝ) * (β₁₁
  ^ 2 * β₂₁ + β₂₁ ^ 2 * β₁₁) = -12⁻¹ := by
  rintro ⟨β₁₁, β₂₁, h1, h2⟩
  have hβ : β₂₁ = 1 - β₁₁ := (by linarith); rw [hβ] at h2; nlinarith [sq_nonneg (β₁₁ - 1 / 2)]

/-! ### Appendix C & Section 3.1: Quartic and Quintic Remainder Bounds -/
private theorem norm_mul₂_le {X₁ X₂ : Matrix n n ℂ} {M₁ M₂ : ℝ} (h1 : ‖X₁‖ ≤ M₁) (h2 : ‖X₂‖ ≤ M₂) :
  ‖X₁ * X₂‖ ≤ M₁ * M₂ := (norm_mul_le _ _).trans (mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg
  _).trans h1))
private theorem norm_mul₃_le {X₁ X₂ X₃ : Matrix n n ℂ} {M₁ M₂ M₃ : ℝ} (h1 : ‖X₁‖ ≤ M₁) (h2 : ‖X₂‖ ≤
  M₂) (h3 : ‖X₃‖ ≤ M₃) : ‖X₁ * X₂ * X₃‖ ≤ M₁ * M₂ * M₃ := norm_mul₂_le (norm_mul₂_le h1 h2) h3
private theorem norm_sq_le {X : Matrix n n ℂ} {M : ℝ} (h : ‖X‖ ≤ M) : ‖X ^ 2‖ ≤ M ^ 2 := by
  simpa [sq] using norm_mul₂_le h h
private theorem norm_cube_le {X : Matrix n n ℂ} {M : ℝ} (h : ‖X‖ ≤ M) : ‖X ^ 3‖ ≤ M ^ 3 := by
  simpa [pow_succ, sq] using norm_mul₃_le h h h
private theorem norm_pow4_le {X : Matrix n n ℂ} {M : ℝ} (h : ‖X‖ ≤ M) : ‖X ^ 4‖ ≤ M ^ 4 := by
  simpa [pow_succ, sq] using norm_mul₂_le (norm_mul₃_le h h h) h
private theorem norm_pow5_le {X : Matrix n n ℂ} {M : ℝ} (h : ‖X‖ ≤ M) : ‖X ^ 5‖ ≤ M ^ 5 := by
  simpa [pow_succ, sq] using norm_mul₂_le (norm_pow4_le h) h
private theorem norm_add₂_le {X Y : Matrix n n ℂ} {M₁ M₂ : ℝ} (h1 : ‖X‖ ≤ M₁) (h2 : ‖Y‖ ≤ M₂) : ‖X
  + Y‖ ≤ M₁ + M₂ := (norm_add_le _ _).trans (add_le_add h1 h2)
private theorem norm_sub₂_le {X Y : Matrix n n ℂ} {M₁ M₂ : ℝ} (h1 : ‖X‖ ≤ M₁) (h2 : ‖Y‖ ≤ M₂) : ‖X
  - Y‖ ≤ M₁ + M₂ := (norm_sub_le _ _).trans (add_le_add h1 h2)
private theorem norm_mul_sub_le {X₁ X₂ Y₁ Y₂ : Matrix n n ℂ} {M₁ M₂ D₁ D₂ : ℝ} (hX1 : ‖X₁‖ ≤ M₁)
  (hY2 : ‖Y₂‖ ≤ M₂) (h1 : ‖X₁ - Y₁‖ ≤ D₁) (h2 : ‖X₂ - Y₂‖ ≤ D₂) : ‖X₁ * X₂ - Y₁ * Y₂‖ ≤ M₁ * D₂ +
  D₁ * M₂ := by
  have heq : X₁ * X₂ - Y₁ * Y₂ = X₁ * (X₂ - Y₂) + (X₁ - Y₁) * Y₂ := by noncomm_ring
  rw [heq]; exact norm_add₂_le (norm_mul₂_le hX1 h2) (norm_mul₂_le h1 hY2)
private theorem norm_pow_sub_le {X Y : Matrix n n ℂ} {S D : ℝ} (hX : ‖X‖ ≤ S) (hY : ‖Y‖ ≤ S) (hXY :
  ‖X - Y‖ ≤ D) : ‖X ^ 2 - Y ^ 2‖ ≤ 2 * S * D ∧ ‖X ^ 3 - Y ^ 3‖ ≤ 3 * S ^ 2 * D ∧ ‖X ^ 4 - Y ^ 4‖ ≤
  4 * S ^ 3 * D := by
  have h2 : ‖X ^ 2 - Y ^ 2‖ ≤ 2 * S * D := by rw [sq, sq]; linarith [norm_mul_sub_le hX hY hXY hXY]
  have h3 : ‖X ^ 3 - Y ^ 3‖ ≤ 3 * S ^ 2 * D := by
    have heq : X ^ 3 - Y ^ 3 = X ^ 2 * X - Y ^ 2 * Y := by noncomm_ring
    rw [heq]; linarith [norm_mul_sub_le (norm_sq_le hX) hY h2 hXY]
  have h4 : ‖X ^ 4 - Y ^ 4‖ ≤ 4 * S ^ 3 * D := by
    have heq : X ^ 4 - Y ^ 4 = X ^ 2 * X ^ 2 - Y ^ 2 * Y ^ 2 := by noncomm_ring
    rw [heq]; linarith [norm_mul_sub_le (norm_sq_le hX) (norm_sq_le hY) h2 h2, show S ^ 2 * (2 * S
      * D) = 2 * S ^ 3 * D by ring, show 2 * S * D * S ^ 2 = 2 * S ^ 3 * D by ring]
  exact ⟨h2, h3, h4⟩
private theorem cayleyTransformInv_eq_cubic_sub_quartic
    {M : Matrix n n ℂ} (hM : IsUnit (1 + M)) :
    let U := M - 1
    cayleyTransformInv M =
      U - (2⁻¹ : ℂ) • U ^ 2 + (4⁻¹ : ℂ) • U ^ 3 - (4⁻¹ : ℂ) • ((1 + M)⁻¹ * U ^ 4) := by
  dsimp only
  have hleft : (1 + M)⁻¹ * (1 + M) = 1 := nonsing_inv_mul_of_isUnit hM
  have hid : -(2 : ℂ) • (1 - M) = (1 + M) * ((M - 1) - (2⁻¹ : ℂ) • (M - 1) ^ 2 + (4⁻¹ : ℂ) • (M -
    1) ^ 3) - (4⁻¹ : ℂ) • (M - 1) ^ 4 := by
    simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, mul_assoc, smul_add, smul_sub,
      mul_smul_comm, pow_succ, pow_zero]; module
  rw [cayleyTransformInv_def, ← mul_smul_comm, hid, mul_sub, ← Matrix.mul_assoc, hleft,
    Matrix.one_mul, mul_smul_comm]
private noncomputable def bchU1 {n : Type*} (A B C : Matrix n n ℂ) : Matrix n n ℂ := A + B + C
private noncomputable def bchU2 (A B C : Matrix n n ℂ) : Matrix n n ℂ := (2⁻¹ : ℂ) • (A ^ 2 + B ^ 2
  + C ^ 2) + A * B + A * C + B * C
private noncomputable def bchU3 (A B C : Matrix n n ℂ) : Matrix n n ℂ := (4⁻¹ : ℂ) • (A ^ 3 + B ^ 3
  + C ^ 3) + (2⁻¹ : ℂ) • (A ^ 2 * B + A * B ^ 2 + A ^ 2 * C + A * C ^ 2 + B ^ 2 * C + B * C ^ 2) +
  A * B * C
private noncomputable def bchU4 (A B C : Matrix n n ℂ) : Matrix n n ℂ := (8⁻¹ : ℂ) • (A ^ 4 + B ^ 4
  + C ^ 4) + (4⁻¹ : ℂ) • (A ^ 3 * (B + C) + A * B ^ 3 + B ^ 3 * C + (A + B) * C ^ 3) + (2⁻¹ : ℂ) •
  (A ^ 2 * B * C + A * B ^ 2 * C + A * B * C ^ 2) + (4⁻¹ : ℂ) • (A ^ 2 * B ^ 2 + B ^ 2 * C ^ 2 + A
  ^ 2 * C ^ 2)
private noncomputable def bchRem4 (A B C : Matrix n n ℂ) : Matrix n n ℂ :=
  let U₁ := bchU1 A B C; let U₂ := bchU2 A B C; let U₃ := bchU3 A B C
  bchU4 A B C - (2⁻¹ : ℂ) • (U₁ * U₃ + U₃ * U₁ + U₂ ^ 2) +
    (4⁻¹ : ℂ) • (U₁ ^ 2 * U₂ + U₁ * U₂ * U₁ + U₂ * U₁ ^ 2) - (8⁻¹ : ℂ) • U₁ ^ 4
private theorem bchRem4_neg (A B C : Matrix n n ℂ) : bchRem4 (-A) (-B) (-C) = bchRem4 A B C := by
  have h1 : bchU1 (-A) (-B) (-C) = -bchU1 A B C := by dsimp [bchU1]; module
  have h2 : bchU2 (-A) (-B) (-C) = bchU2 A B C := by
    dsimp [bchU2]; simp only [pow_succ, pow_zero, neg_mul, mul_neg, neg_neg]
  have h3 : bchU3 (-A) (-B) (-C) = -bchU3 A B C := by
    dsimp [bchU3]; simp only [pow_succ, pow_zero, neg_mul, mul_neg, neg_neg, one_mul]; module
  have h4 : bchU4 (-A) (-B) (-C) = bchU4 A B C := by
    dsimp [bchU4]
    simp only [pow_succ, pow_zero, add_mul, mul_add, neg_mul, mul_neg, neg_neg, one_mul]; module
  dsimp only [bchRem4]; rw [h1, h2, h3, h4]
  simp only [pow_succ, pow_zero, neg_mul, mul_neg, neg_neg, one_mul]
private noncomputable def bchP2 (X : Matrix n n ℂ) : Matrix n n ℂ := (2⁻¹ : ℂ) • X ^ 2 + (4⁻¹ : ℂ)
  • X ^ 3
private theorem cayleyTaylor3_mul_three_sub_u123 (A B C : Matrix n n ℂ) : cayleyTaylor3 A *
  cayleyTaylor3 B * cayleyTaylor3 C - (1 + bchU1 A B C + bchU2 A B C + bchU3 A B C) = (4⁻¹ : ℂ) •
  (A ^ 3 * (B + C) + A * B ^ 3 + B ^ 3 * C + (A + B) * C ^ 3) + (bchP2 A * B * C + A * bchP2 B * C
  + A * B * bchP2 C) + (bchP2 A * bchP2 B * cayleyTaylor3 C + (1 + A) * bchP2 B * bchP2 C + bchP2 A
  * (1 + B) * bchP2 C) := by
  dsimp only [cayleyTaylor3, bchU1, bchU2, bchU3, bchP2]
  simp only [add_mul, mul_add, one_mul, mul_one, mul_assoc, smul_add, smul_mul_assoc,
    mul_smul_comm, smul_smul, pow_succ, pow_zero]; module
private theorem cubic_sub_poly_eq_expanded
    (U U₁ U₂ U₃ : Matrix n n ℂ) :
    let R_U := U - (U₁ + U₂ + U₃); let V₃ := U₃ + R_U; let W := U₂ + V₃
    (U - (2⁻¹ : ℂ) • U ^ 2 + (4⁻¹ : ℂ) • U ^ 3) -
        (U₁ + U₂ + U₃ - (2⁻¹ : ℂ) • (U₁ ^ 2 + U₁ * U₂ + U₂ * U₁) + (4⁻¹ : ℂ) • U₁ ^ 3) =
      R_U - (2⁻¹ : ℂ) • (U₁ * V₃ + V₃ * U₁ + W ^ 2) +
        (4⁻¹ : ℂ) • (U₁ ^ 2 * W + U₁ * W * U₁ + W * U₁ ^ 2 +
          U₁ * W ^ 2 + W * U₁ * W + W ^ 2 * U₁ + W ^ 3) := by
  dsimp only
  simp only [add_mul, mul_add, sub_mul, mul_sub, mul_assoc, pow_succ, pow_zero, one_mul]; module
private theorem cayleyBCH3Remainder_eq_expanded
    {A B C : Matrix n n ℂ}
    (hM : IsUnit (1 + cayleyTransform A * cayleyTransform B * cayleyTransform C)) :
    let M := cayleyTransform A * cayleyTransform B * cayleyTransform C
    let U := M - 1; let U₁ := bchU1 A B C; let U₂ := bchU2 A B C; let U₃ := bchU3 A B C
    let R_U := U - (U₁ + U₂ + U₃); let V₃ := U₃ + R_U; let W := U₂ + V₃
    cayleyBCH3Remainder A B C =
      R_U - (2⁻¹ : ℂ) • (U₁ * V₃ + V₃ * U₁ + W ^ 2) +
        (4⁻¹ : ℂ) • (U₁ ^ 2 * W + U₁ * W * U₁ + W * U₁ ^ 2 +
          U₁ * W ^ 2 + W * U₁ * W + W ^ 2 * U₁ + W ^ 3) -
        (4⁻¹ : ℂ) • ((1 + M)⁻¹ * U ^ 4) := by
  dsimp only
  have hpoly : cayleyBCH3Poly A B C = bchU1 A B C + bchU2 A B C + bchU3 A B C - (2⁻¹ : ℂ) • (bchU1
    A B C ^ 2 + bchU1 A B C * bchU2 A B C + bchU2 A B C * bchU1 A B C) + (4⁻¹ : ℂ) • bchU1 A B C ^
    3 := (appendix_c_cayleyBCH3Poly_identity A B C).symm
  rw [cayleyBCH3Remainder_def, cayleyBCH3_def, cayleyTransformInv_eq_cubic_sub_quartic hM, hpoly,
    sub_right_comm, cubic_sub_poly_eq_expanded]
private theorem norm_bchU123_le {A B C : Matrix n n ℂ} {S : ℝ} (hA : ‖A‖ ≤ S) (hB : ‖B‖ ≤ S) (hC :
  ‖C‖ ≤ S) : ‖bchU1 A B C‖ ≤ 3 * S ∧ ‖bchU2 A B C‖ ≤ 6 * S ^ 2 ∧ ‖bchU3 A B C‖ ≤ 10 * S ^ 3 := by
  have hS : 0 ≤ S := (norm_nonneg _).trans hA; have hS2 : 0 ≤ S ^ 2 := (by positivity)
  have hS3 : 0 ≤ S ^ 3 := (by positivity)
  have hA2 := norm_sq_le hA; have hB2 := norm_sq_le hB; have hC2 := norm_sq_le hC
  refine ⟨by dsimp [bchU1]; linarith [norm_add₂_le (norm_add₂_le hA hB) hC], ?_, ?_⟩
  · dsimp [bchU2]
    have h1 : ‖(2⁻¹ : ℂ) • (A ^ 2 + B ^ 2 + C ^ 2)‖ ≤ 3 * S ^ 2 := by
      rw [norm_smul, norm_inv, Complex.norm_ofNat]
      linarith [norm_add₂_le (norm_add₂_le hA2 hB2) hC2]
    linarith [norm_add₂_le (norm_add₂_le (norm_add₂_le h1 (norm_mul₂_le hA hB)) (norm_mul₂_le hA
      hC)) (norm_mul₂_le hB hC), show S * S = S ^ 2 by ring]
  · dsimp [bchU3]
    have h1 : ‖(4⁻¹ : ℂ) • (A ^ 3 + B ^ 3 + C ^ 3)‖ ≤ 3 * S ^ 3 := by
      rw [norm_smul, norm_inv, Complex.norm_ofNat]
      linarith [norm_add₂_le (norm_add₂_le (norm_cube_le hA) (norm_cube_le hB)) (norm_cube_le hC)]
    have h2 : ‖(2⁻¹ : ℂ) • (A ^ 2 * B + A * B ^ 2 + A ^ 2 * C + A * C ^ 2 + B ^ 2 * C + B * C ^ 2)‖
      ≤ 6 * S ^ 3 := by
      rw [norm_smul, norm_inv, Complex.norm_ofNat]
      linarith [norm_add₂_le (norm_add₂_le (norm_add₂_le (norm_add₂_le (norm_add₂_le (norm_mul₂_le
        hA2 hB) (norm_mul₂_le hA hB2)) (norm_mul₂_le hA2 hC)) (norm_mul₂_le hA hC2)) (norm_mul₂_le
        hB2 hC)) (norm_mul₂_le hB hC2), show S ^ 2 * S = S ^ 3 by ring, show S * S ^ 2 = S ^ 3 by
        ring]
    linarith [norm_add₂_le (norm_add₂_le h1 h2) (norm_mul₃_le hA hB hC), show S * S * S = S ^ 3 by
      ring]
private theorem norm_cayleyTaylor3_and_rem_le {X : Matrix n n ℂ} {S : ℝ} (hX : ‖X‖ ≤ S) (hX4 : ‖X‖
  ≤ 1 / 4) (hS1 : S ≤ 1) : ‖bchP2 X‖ ≤ S ^ 2 ∧ ‖cayleyTaylor3 X‖ ≤ 3 ∧ ‖1 + X‖ ≤ 2 ∧
  ‖cayleyTransform X - cayleyTaylor3 X‖ ≤ S ^ 4 ∧ ‖cayleyTransform X - 1‖ ≤ 2 * S ∧ ‖cayleyTaylor3
  X - 1‖ ≤ 2 * S ∧ ‖(cayleyTransform X - cayleyTaylor3 X) - (8⁻¹ : ℂ) • X ^ 4‖ ≤ S ^ 5 := by
  have hS : 0 ≤ S := (norm_nonneg _).trans hX; have hS2 : 0 ≤ S ^ 2 := (by positivity)
  have hS3 : 0 ≤ S ^ 3 := (by positivity); have hS4 : 0 ≤ S ^ 4 := (by positivity)
  have hS5 : 0 ≤ S ^ 5 := (by positivity); have hX1 : ‖X‖ ≤ 1 := (by linarith)
  have hS32 : S ^ 3 ≤ S ^ 2 := (by nlinarith); have hS21 : S ^ 2 ≤ S := (by nlinarith)
  have hP2 : ‖bchP2 X‖ ≤ S ^ 2 := by
    dsimp [bchP2]
    have h1 : ‖(2⁻¹ : ℂ) • X ^ 2‖ ≤ 2⁻¹ * S ^ 2 := by
      rw [norm_smul, norm_inv, Complex.norm_ofNat]; linarith [norm_sq_le hX]
    have h2 : ‖(4⁻¹ : ℂ) • X ^ 3‖ ≤ 4⁻¹ * S ^ 3 := by
      rw [norm_smul, norm_inv, Complex.norm_ofNat]; linarith [norm_cube_le hX]
    linarith [norm_add₂_le h1 h2]
  have h1X : ‖1 + X‖ ≤ 2 := by linarith [norm_add₂_le norm_one_matrix_le_one hX1]
  have hT3 : ‖cayleyTaylor3 X‖ ≤ 3 := by
    have heq : cayleyTaylor3 X = (1 + X) + bchP2 X := by dsimp [cayleyTaylor3, bchP2]; abel
    rw [heq]; nlinarith [norm_add₂_le h1X hP2]
  have hT3sub1 : ‖cayleyTaylor3 X - 1‖ ≤ 2 * S := by
    have heq : cayleyTaylor3 X - 1 = X + bchP2 X := by dsimp [cayleyTaylor3, bchP2]; abel
    rw [heq]; linarith [norm_add₂_le hX hP2]
  have hu : IsUnit (1 - (2⁻¹ : ℂ) • X) := isUnit_one_sub_half_of_norm_lt_two (by linarith)
  have hinv := norm_inv_one_sub_half_le_of_norm_le hX1
  have hCsub1 : ‖cayleyTransform X - 1‖ ≤ 2 * S := by
    rw [cayleyTransform_sub_one hu]; linarith [norm_mul₂_le hinv hX]
  have hrem : ‖cayleyTransform X - cayleyTaylor3 X‖ ≤ S ^ 4 := by
    have heq : cayleyTransform X - cayleyTaylor3 X = (8⁻¹ : ℂ) • ((1 - (2⁻¹ : ℂ) • X)⁻¹ * X ^ 4) :=
      by
      rw [cayleyTransform_eq_cayleyTaylor3_add hu, add_sub_cancel_left]
    rw [heq, norm_smul, norm_inv, Complex.norm_ofNat]
    linarith [norm_mul₂_le hinv (norm_pow4_le hX)]
  have hrem5 : ‖(cayleyTransform X - cayleyTaylor3 X) - (8⁻¹ : ℂ) • X ^ 4‖ ≤ S ^ 5 := by
    have hleft : (1 - (2⁻¹ : ℂ) • X)⁻¹ * (1 - (2⁻¹ : ℂ) • X) = 1 := nonsing_inv_mul_of_isUnit hu
    have hsub : (1 - (2⁻¹ : ℂ) • X)⁻¹ * X ^ 4 - X ^ 4 = (2⁻¹ : ℂ) • ((1 - (2⁻¹ : ℂ) • X)⁻¹ * X ^ 5)
      := by
      calc (1 - (2⁻¹ : ℂ) • X)⁻¹ * X ^ 4 - X ^ 4
          = (1 - (2⁻¹ : ℂ) • X)⁻¹ * X ^ 4 -
              (1 - (2⁻¹ : ℂ) • X)⁻¹ * (1 - (2⁻¹ : ℂ) • X) * X ^ 4 := by rw [hleft, Matrix.one_mul]
        _ = (2⁻¹ : ℂ) • ((1 - (2⁻¹ : ℂ) • X)⁻¹ * X ^ 5) := by
            rw [pow_succ' X 4]
            simp only [mul_sub, sub_mul, mul_one, mul_assoc, mul_smul_comm, smul_mul_assoc]; module
    have heq : (cayleyTransform X - cayleyTaylor3 X) - (8⁻¹ : ℂ) • X ^ 4 = (16⁻¹ : ℂ) • ((1 - (2⁻¹
      : ℂ) • X)⁻¹ * X ^ 5) := by
      rw [cayleyTransform_eq_cayleyTaylor3_add hu, add_sub_cancel_left, ← smul_sub, hsub,
        smul_smul]; norm_num
    rw [heq, norm_smul, norm_inv, Complex.norm_ofNat]
    linarith [norm_mul₂_le hinv (norm_pow5_le hX)]
  exact ⟨hP2, hT3, h1X, hrem, hCsub1, hT3sub1, hrem5⟩
private theorem norm_bchRemU_le {A B C : Matrix n n ℂ} {S : ℝ} (hA : ‖A‖ ≤ S) (hB : ‖B‖ ≤ S) (hC :
  ‖C‖ ≤ S) (hA4 : ‖A‖ ≤ 1 / 4) (hB4 : ‖B‖ ≤ 1 / 4) (hC4 : ‖C‖ ≤ 1 / 4) (hS1 : S ≤ 1) :
  ‖(cayleyTransform A * cayleyTransform B * cayleyTransform C - 1) - (bchU1 A B C + bchU2 A B C +
  bchU3 A B C)‖ ≤ 80 * S ^ 4 ∧ ‖(cayleyTransform A * cayleyTransform B * cayleyTransform C - 1) -
  (bchU1 A B C + bchU2 A B C + bchU3 A B C) - bchU4 A B C‖ ≤ 40 * S ^ 5 := by
  have hS : 0 ≤ S := (norm_nonneg _).trans hA; have hS2 : 0 ≤ S ^ 2 := (by positivity)
  have hS3 : 0 ≤ S ^ 3 := (by positivity); have hS4 : 0 ≤ S ^ 4 := (by positivity)
  have hS5 : 0 ≤ S ^ 5 := (by positivity)
  obtain ⟨hPA, hTA, h1A, hRA, hCA1, hTA1, hRA5⟩ := norm_cayleyTaylor3_and_rem_le hA hA4 hS1
  obtain ⟨hPB, hTB, h1B, hRB, hCB1, hTB1, hRB5⟩ := norm_cayleyTaylor3_and_rem_le hB hB4 hS1
  obtain ⟨hPC, hTC, h1C, hRC, hCC1, hTC1, hRC5⟩ := norm_cayleyTaylor3_and_rem_le hC hC4 hS1
  have hCA : ‖cayleyTransform A‖ ≤ 2 := by
    linarith [(norm_cayleyTransform_sub_one_le_quarter hA4).2]
  have hCB : ‖cayleyTransform B‖ ≤ 2 := by
    linarith [(norm_cayleyTransform_sub_one_le_quarter hB4).2]
  have hCC : ‖cayleyTransform C‖ ≤ 2 := by
    linarith [(norm_cayleyTransform_sub_one_le_quarter hC4).2]
  let M := cayleyTransform A * cayleyTransform B * cayleyTransform C
  let T := cayleyTaylor3 A * cayleyTaylor3 B * cayleyTaylor3 C
  let DA := cayleyTransform A - cayleyTaylor3 A; let DB := cayleyTransform B - cayleyTaylor3 B
  let DC := cayleyTransform C - cayleyTaylor3 C
  have hMT : ‖M - T‖ ≤ 21 * S ^ 4 := by
    have htel : M - T = DA * cayleyTransform B * cayleyTransform C + cayleyTaylor3 A * DB *
      cayleyTransform C + cayleyTaylor3 A * cayleyTaylor3 B * DC := by
      dsimp [M, T, DA, DB, DC]; noncomm_ring
    rw [htel]; linarith [norm_add₂_le (norm_add₂_le (norm_mul₃_le hRA hCB hCC) (norm_mul₃_le hTA
      hRB hCC)) (norm_mul₃_le hTA hTB hRC)]
  have hMT5 : ‖(M - T) - (8⁻¹ : ℂ) • (A ^ 4 + B ^ 4 + C ^ 4)‖ ≤ 23 * S ^ 5 := by
    have htel : (M - T) - (8⁻¹ : ℂ) • (A ^ 4 + B ^ 4 + C ^ 4) = ((DA - (8⁻¹ : ℂ) • A ^ 4) + (DB -
      (8⁻¹ : ℂ) • B ^ 4) + (DC - (8⁻¹ : ℂ) • C ^ 4)) + (DA * (cayleyTransform B - 1) *
      cayleyTransform C + DA * (cayleyTransform C - 1) + (cayleyTaylor3 A - 1) * DB *
      cayleyTransform C + DB * (cayleyTransform C - 1) + (cayleyTaylor3 A - 1) * cayleyTaylor3 B *
      DC + (cayleyTaylor3 B - 1) * DC) := by
      dsimp [M, T, DA, DB, DC]; simp only [smul_add]; noncomm_ring
    rw [htel]
    have hd5 := norm_add₂_le (norm_add₂_le hRA5 hRB5) hRC5
    linarith [norm_add₂_le hd5 (norm_add₂_le (norm_add₂_le (norm_add₂_le (norm_add₂_le
      (norm_add₂_le (norm_mul₃_le hRA hCB1 hCC) (norm_mul₂_le hRA hCC1)) (norm_mul₃_le hTA1 hRB
      hCC)) (norm_mul₂_le hRB hCC1)) (norm_mul₃_le hTA1 hTB hRC)) (norm_mul₂_le hTB1 hRC)), show S
      ^ 4 * (2 * S) * 2 = 4 * S ^ 5 by ring, show S ^ 4 * (2 * S) = 2 * S ^ 5 by ring, show 2 * S *
      S ^ 4 * 2 = 4 * S ^ 5 by ring, show 2 * S * 3 * S ^ 4 = 6 * S ^ 5 by ring, show 2 * S * S ^ 4
      = 2 * S ^ 5 by ring]
  have hA3 := norm_cube_le hA; have hB3 := norm_cube_le hB; have hC3 := norm_cube_le hC
  have hTU : ‖T - (1 + bchU1 A B C + bchU2 A B C + bchU3 A B C)‖ ≤ 59 * S ^ 4 := by
    rw [cayleyTaylor3_mul_three_sub_u123]
    have h1 : ‖(4⁻¹ : ℂ) • (A ^ 3 * (B + C) + A * B ^ 3 + B ^ 3 * C + (A + B) * C ^ 3)‖ ≤ 6 * S ^ 4
      := by
      rw [norm_smul, norm_inv, Complex.norm_ofNat]
      linarith [norm_add₂_le (norm_add₂_le (norm_add₂_le (norm_mul₂_le hA3 (norm_add₂_le hB hC))
        (norm_mul₂_le hA hB3)) (norm_mul₂_le hB3 hC)) (norm_mul₂_le (norm_add₂_le hA hB) hC3), show
        S ^ 3 * (S + S) = 2 * S ^ 4 by ring, show S * S ^ 3 = S ^ 4 by ring, show S ^ 3 * S = S ^ 4
        by ring, show (S + S) * S ^ 3 = 2 * S ^ 4 by ring]
    have h2 : ‖bchP2 A * B * C + A * bchP2 B * C + A * B * bchP2 C‖ ≤ 3 * S ^ 4 := by
      linarith [norm_add₂_le (norm_add₂_le (norm_mul₃_le hPA hB hC) (norm_mul₃_le hA hPB hC))
        (norm_mul₃_le hA hB hPC), show S ^ 2 * S * S = S ^ 4 by ring, show S * S ^ 2 * S = S ^ 4 by
        ring, show S * S * S ^ 2 = S ^ 4 by ring]
    have h3 : ‖bchP2 A * bchP2 B * cayleyTaylor3 C + (1 + A) * bchP2 B * bchP2 C + bchP2 A * (1 +
      B) * bchP2 C‖ ≤ 7 * S ^ 4 := by
      linarith [norm_add₂_le (norm_add₂_le (norm_mul₃_le hPA hPB hTC) (norm_mul₃_le h1A hPB hPC))
        (norm_mul₃_le hPA h1B hPC), show S ^ 2 * S ^ 2 * 3 = 3 * S ^ 4 by ring, show 2 * S ^ 2 * S
        ^ 2 = 2 * S ^ 4 by ring, show S ^ 2 * 2 * S ^ 2 = 2 * S ^ 4 by ring]
    linarith [norm_add₂_le (norm_add₂_le h1 h2) h3]
  have hP2diff : ∀ {X Y : Matrix n n ℂ}, ‖X‖ ≤ S → ‖Y‖ ≤ S → ‖bchP2 X‖ ≤ S ^ 2 → ‖bchP2 X * bchP2 Y
    - ((2⁻¹ : ℂ) • X ^ 2) * ((2⁻¹ : ℂ) • Y ^ 2)‖ ≤ 2 * S ^ 5 := by
    intro X Y hX hY hPX
    have hY2 : ‖(2⁻¹ : ℂ) • Y ^ 2‖ ≤ S ^ 2 := by
      rw [norm_smul, norm_inv, Complex.norm_ofNat]; linarith [norm_sq_le hY, norm_nonneg (Y ^ 2)]
    have hdX : ‖bchP2 X - (2⁻¹ : ℂ) • X ^ 2‖ ≤ S ^ 3 := by
      have heq : bchP2 X - (2⁻¹ : ℂ) • X ^ 2 = (4⁻¹ : ℂ) • X ^ 3 := by dsimp [bchP2]; abel
      rw [heq, norm_smul, norm_inv, Complex.norm_ofNat]
      linarith [norm_cube_le hX, norm_nonneg (X ^ 3)]
    have hdY : ‖bchP2 Y - (2⁻¹ : ℂ) • Y ^ 2‖ ≤ S ^ 3 := by
      have heq : bchP2 Y - (2⁻¹ : ℂ) • Y ^ 2 = (4⁻¹ : ℂ) • Y ^ 3 := by dsimp [bchP2]; abel
      rw [heq, norm_smul, norm_inv, Complex.norm_ofNat]
      linarith [norm_cube_le hY, norm_nonneg (Y ^ 3)]
    linarith [norm_mul_sub_le hPX hY2 hdX hdY, show S ^ 2 * S ^ 3 = S ^ 5 by ring, show S ^ 3 * S ^
      2 = S ^ 5 by ring]
  have hTU5 : ‖(T - (1 + bchU1 A B C + bchU2 A B C + bchU3 A B C)) - (bchU4 A B C - (8⁻¹ : ℂ) • (A
    ^ 4 + B ^ 4 + C ^ 4))‖ ≤ 17 * S ^ 5 := by
    have heq : (T - (1 + bchU1 A B C + bchU2 A B C + bchU3 A B C)) - (bchU4 A B C - (8⁻¹ : ℂ) • (A
      ^ 4 + B ^ 4 + C ^ 4)) = (4⁻¹ : ℂ) • (A ^ 3 * B * C + A * B ^ 3 * C + A * B * C ^ 3) + (bchP2
      A * bchP2 B * (cayleyTaylor3 C - 1) + A * bchP2 B * bchP2 C + bchP2 A * B * bchP2 C) +
      ((bchP2 A * bchP2 B - ((2⁻¹ : ℂ) • A ^ 2) * ((2⁻¹ : ℂ) • B ^ 2)) + (bchP2 B * bchP2 C - ((2⁻¹
      : ℂ) • B ^ 2) * ((2⁻¹ : ℂ) • C ^ 2)) + (bchP2 A * bchP2 C - ((2⁻¹ : ℂ) • A ^ 2) * ((2⁻¹ : ℂ)
      • C ^ 2))) := by
      rw [cayleyTaylor3_mul_three_sub_u123]; dsimp only [bchU4, bchP2]
      simp only [add_mul, mul_add, mul_sub, one_mul, mul_one, mul_assoc, smul_add, smul_mul_assoc,
        mul_smul_comm, smul_smul]; module
    rw [heq]
    have h1 : ‖(4⁻¹ : ℂ) • (A ^ 3 * B * C + A * B ^ 3 * C + A * B * C ^ 3)‖ ≤ 3 * S ^ 5 := by
      rw [norm_smul, norm_inv, Complex.norm_ofNat]
      linarith [norm_add₂_le (norm_add₂_le (norm_mul₃_le hA3 hB hC) (norm_mul₃_le hA hB3 hC))
        (norm_mul₃_le hA hB hC3), show S ^ 3 * S * S = S ^ 5 by ring, show S * S ^ 3 * S = S ^ 5 by
        ring, show S * S * S ^ 3 = S ^ 5 by ring]
    have h2 : ‖bchP2 A * bchP2 B * (cayleyTaylor3 C - 1) + A * bchP2 B * bchP2 C + bchP2 A * B *
      bchP2 C‖ ≤ 4 * S ^ 5 := by
      linarith [norm_add₂_le (norm_add₂_le (norm_mul₃_le hPA hPB hTC1) (norm_mul₃_le hA hPB hPC))
        (norm_mul₃_le hPA hB hPC), show S ^ 2 * S ^ 2 * (2 * S) = 2 * S ^ 5 by ring, show S * S ^ 2
        * S ^ 2 = S ^ 5 by ring, show S ^ 2 * S * S ^ 2 = S ^ 5 by ring]
    linarith [norm_add₂_le (norm_add₂_le h1 h2) (norm_add₂_le (norm_add₂_le (hP2diff hA hB hPA)
      (hP2diff hB hC hPB)) (hP2diff hA hC hPA))]
  refine ⟨?_, ?_⟩
  · have hsplit : (M - 1) - (bchU1 A B C + bchU2 A B C + bchU3 A B C) =
        (M - T) + (T - (1 + bchU1 A B C + bchU2 A B C + bchU3 A B C)) := by abel
    rw [hsplit]; linarith [norm_add₂_le hMT hTU]
  · have hsplit : (M - 1) - (bchU1 A B C + bchU2 A B C + bchU3 A B C) - bchU4 A B C =
        ((M - T) - (8⁻¹ : ℂ) • (A ^ 4 + B ^ 4 + C ^ 4)) +
          ((T - (1 + bchU1 A B C + bchU2 A B C + bchU3 A B C)) -
            (bchU4 A B C - (8⁻¹ : ℂ) • (A ^ 4 + B ^ 4 + C ^ 4))) := by abel
    rw [hsplit]; linarith [norm_add₂_le hMT5 hTU5]
private theorem norm_cayleyBCH3Remainder_and_sub_bchRem4_le {A B C : Matrix n n ℂ} {S : ℝ} (hA :
  ‖A‖ ≤ S) (hB : ‖B‖ ≤ S) (hC : ‖C‖ ≤ S) (hA4 : ‖A‖ ≤ 1 / 4) (hB4 : ‖B‖ ≤ 1 / 4) (hC4 : ‖C‖ ≤ 1 /
  4) (hS1 : S ≤ 1) : ‖cayleyBCH3Remainder A B C‖ ≤ (50000000 : ℝ) * S ^ 4 ∧ ‖cayleyBCH3Remainder A
  B C - bchRem4 A B C‖ ≤ (3000000000 : ℝ) * S ^ 5 := by
  have hS : 0 ≤ S := (norm_nonneg _).trans hA; have hS4 : 0 ≤ S ^ 4 := by positivity
  have hS5 : 0 ≤ S ^ 5 := by positivity
  obtain ⟨hM, hMinv⟩ := isUnit_and_norm_inv_one_add_cayleyTransform_mul_three hA4 hB4 hC4
  obtain ⟨hU1, hU2, hU3⟩ := norm_bchU123_le hA hB hC
  obtain ⟨hRU, hRU5⟩ := norm_bchRemU_le hA hB hC hA4 hB4 hC4 hS1
  let M := cayleyTransform A * cayleyTransform B * cayleyTransform C
  let U := M - 1; let U₁ := bchU1 A B C; let U₂ := bchU2 A B C; let U₃ := bchU3 A B C
  let R_U := U - (U₁ + U₂ + U₃); let V₃ := U₃ + R_U; let W := U₂ + V₃
  have hS43 : S ^ 4 ≤ S ^ 3 := by nlinarith [pow_nonneg hS 3]
  have hS32 : S ^ 3 ≤ S ^ 2 := by nlinarith [pow_nonneg hS 2]
  have hS21 : S ^ 2 ≤ S := by nlinarith
  have hS54 : S ^ 5 ≤ S ^ 4 := by
    nlinarith [mul_le_mul_of_nonneg_right hS32 (by positivity : 0 ≤ S ^ 2), show S ^ 3 * S ^ 2 = S
      ^ 5 by ring, show S ^ 2 * S ^ 2 = S ^ 4 by ring]
  have hS65 : S ^ 6 ≤ S ^ 5 := by
    nlinarith [mul_le_mul_of_nonneg_right hS32 (by positivity : 0 ≤ S ^ 3), show S ^ 3 * S ^ 3 = S
      ^ 6 by ring, show S ^ 2 * S ^ 3 = S ^ 5 by ring]
  have hV3 : ‖V₃‖ ≤ 90 * S ^ 3 := by linarith [norm_add₂_le hU3 hRU]
  have hW : ‖W‖ ≤ 96 * S ^ 2 := by linarith [norm_add₂_le hU2 hV3]
  have hU : ‖U‖ ≤ 99 * S := by
    have heq : U = U₁ + W := by dsimp [U, W, V₃, R_U]; abel
    rw [heq]; linarith [norm_add₂_le hU1 hW]
  have hW2 : ‖W ^ 2‖ ≤ (96 ^ 2 : ℝ) * S ^ 4 := by
    linarith [norm_sq_le hW, show (96 * S ^ 2) ^ 2 = (96 ^ 2 : ℝ) * S ^ 4 by ring]
  have hW3 : ‖W ^ 3‖ ≤ (96 ^ 3 : ℝ) * S ^ 5 := by
    nlinarith [norm_cube_le hW, show (96 * S ^ 2) ^ 3 = (96 ^ 3 : ℝ) * S ^ 6 by ring]
  have hU1sq : ‖U₁ ^ 2‖ ≤ 9 * S ^ 2 := by
    linarith [norm_sq_le hU1, show (3 * S) ^ 2 = 9 * S ^ 2 by ring]
  have ht2 : ‖(2⁻¹ : ℂ) • (U₁ * V₃ + V₃ * U₁ + W ^ 2)‖ ≤ 10000 * S ^ 4 := by
    rw [norm_smul, norm_inv, Complex.norm_ofNat]
    linarith [norm_add₂_le (norm_add₂_le (norm_mul₂_le hU1 hV3) (norm_mul₂_le hV3 hU1)) hW2, show 3
      * S * (90 * S ^ 3) = 270 * S ^ 4 by ring, show 90 * S ^ 3 * (3 * S) = 270 * S ^ 4 by ring]
  have ht3_hi : ‖U₁ * W ^ 2 + W * U₁ * W + W ^ 2 * U₁ + W ^ 3‖ ≤ 1000000 * S ^ 5 := by
    linarith [norm_add₂_le (norm_add₂_le (norm_add₂_le (norm_mul₂_le hU1 hW2) (norm_mul₃_le hW hU1
      hW)) (norm_mul₂_le hW2 hU1)) hW3, show 3 * S * ((96 ^ 2 : ℝ) * S ^ 4) = 27648 * S ^ 5 by
      ring, show 96 * S ^ 2 * (3 * S) * (96 * S ^ 2) = 27648 * S ^ 5 by ring, show (96 ^ 2 : ℝ) * S
      ^ 4 * (3 * S) = 27648 * S ^ 5 by ring]
  have ht3 : ‖(4⁻¹ : ℂ) • (U₁ ^ 2 * W + U₁ * W * U₁ + W * U₁ ^ 2 + U₁ * W ^ 2 + W * U₁ * W + W ^ 2
    * U₁ + W ^ 3)‖ ≤ 1000000 * S ^ 4 := by
    rw [norm_smul, norm_inv, Complex.norm_ofNat]
    have hlo := norm_add₂_le (norm_add₂_le (norm_mul₂_le hU1sq hW)
      (norm_mul₃_le hU1 hW hU1)) (norm_mul₂_le hW hU1sq)
    have heq : U₁ ^ 2 * W + U₁ * W * U₁ + W * U₁ ^ 2 + U₁ * W ^ 2 + W * U₁ * W + W ^ 2 * U₁ + W ^ 3
      = (U₁ ^ 2 * W + U₁ * W * U₁ + W * U₁ ^ 2) + (U₁ * W ^ 2 + W * U₁ * W + W ^ 2 * U₁ + W ^ 3) :=
      by abel
    rw [heq]
    linarith [norm_add₂_le hlo ht3_hi, show 9 * S ^ 2 * (96 * S ^ 2) = 864 * S ^ 4 by ring, show 3
      * S * (96 * S ^ 2) * (3 * S) = 864 * S ^ 4 by ring, show 96 * S ^ 2 * (9 * S ^ 2) = 864 * S ^
      4 by ring]
  have ht4 : ‖(4⁻¹ : ℂ) • ((1 + M)⁻¹ * U ^ 4)‖ ≤ 48029801 * S ^ 4 := by
    rw [norm_smul, norm_inv, Complex.norm_ofNat]
    linarith [norm_mul₂_le hMinv (norm_pow4_le hU), show 2 * (99 * S) ^ 4 = (2 * 99 ^ 4 : ℝ) * S ^
      4 by ring]
  refine ⟨?_, ?_⟩
  · rw [cayleyBCH3Remainder_eq_expanded hM]
    change ‖R_U - (2⁻¹ : ℂ) • (U₁ * V₃ + V₃ * U₁ + W ^ 2) +
      (4⁻¹ : ℂ) • (U₁ ^ 2 * W + U₁ * W * U₁ + W * U₁ ^ 2 +
        U₁ * W ^ 2 + W * U₁ * W + W ^ 2 * U₁ + W ^ 3) -
      (4⁻¹ : ℂ) • ((1 + M)⁻¹ * U ^ 4)‖ ≤ (50000000 : ℝ) * S ^ 4
    linarith [norm_sub₂_le (norm_add₂_le (norm_sub₂_le hRU ht2) ht3) ht4]
  · have ht2_5 : ‖(2⁻¹ : ℂ) • ((U₁ * V₃ + V₃ * U₁ + W ^ 2) -
        (U₁ * U₃ + U₃ * U₁ + U₂ ^ 2))‖ ≤ 10000 * S ^ 5 := by
      have heq : (U₁ * V₃ + V₃ * U₁ + W ^ 2) - (U₁ * U₃ + U₃ * U₁ + U₂ ^ 2) = U₁ * R_U + R_U * U₁ +
        (W ^ 2 - U₂ ^ 2) := by dsimp [V₃]; simp only [mul_add, add_mul]; abel
      have hWU2 : ‖W ^ 2 - U₂ ^ 2‖ ≤ 2 * (96 * S ^ 2) * (90 * S ^ 3) := by
        have hWU : W - U₂ = V₃ := by dsimp [W]; abel
        exact (norm_pow_sub_le hW (hU2.trans (by linarith)) (by rw [hWU]; exact hV3)).1
      rw [heq, norm_smul, norm_inv, Complex.norm_ofNat]
      linarith [norm_add₂_le (norm_add₂_le (norm_mul₂_le hU1 hRU) (norm_mul₂_le hRU hU1)) hWU2,
        show 3 * S * (80 * S ^ 4) = 240 * S ^ 5 by ring, show 80 * S ^ 4 * (3 * S) = 240 * S ^ 5 by
        ring, show 2 * (96 * S ^ 2) * (90 * S ^ 3) = 17280 * S ^ 5 by ring]
    have ht3_5 : ‖(4⁻¹ : ℂ) • ((U₁ ^ 2 * W + U₁ * W * U₁ + W * U₁ ^ 2 + U₁ * W ^ 2 + W * U₁ * W + W
      ^ 2 * U₁ + W ^ 3) - (U₁ ^ 2 * U₂ + U₁ * U₂ * U₁ + U₂ * U₁ ^ 2))‖ ≤ 300000 * S ^ 5 := by
      have heq : (U₁ ^ 2 * W + U₁ * W * U₁ + W * U₁ ^ 2 + U₁ * W ^ 2 + W * U₁ * W + W ^ 2 * U₁ + W
        ^ 3) - (U₁ ^ 2 * U₂ + U₁ * U₂ * U₁ + U₂ * U₁ ^ 2) = (U₁ ^ 2 * V₃ + U₁ * V₃ * U₁ + V₃ * U₁ ^
        2) + (U₁ * W ^ 2 + W * U₁ * W + W ^ 2 * U₁ + W ^ 3) := by
        dsimp [W]; simp only [mul_add, add_mul]; abel
      rw [heq, norm_smul, norm_inv, Complex.norm_ofNat]
      have hlo := norm_add₂_le (norm_add₂_le (norm_mul₂_le hU1sq hV3)
        (norm_mul₃_le hU1 hV3 hU1)) (norm_mul₂_le hV3 hU1sq)
      linarith [norm_add₂_le hlo ht3_hi, show 9 * S ^ 2 * (90 * S ^ 3) = 810 * S ^ 5 by ring, show
        3 * S * (90 * S ^ 3) * (3 * S) = 810 * S ^ 5 by ring, show 90 * S ^ 3 * (9 * S ^ 2) = 810 *
        S ^ 5 by ring]
    have ht4_5 : ‖(4⁻¹ : ℂ) • ((1 + M)⁻¹ * U ^ 4) - (8⁻¹ : ℂ) • U₁ ^ 4‖ ≤ 2500000000 * S ^ 5 := by
      have hleft : (1 + M)⁻¹ * (1 + M) = 1 := nonsing_inv_mul_of_isUnit hM
      have h1M : 1 + M = (2 : ℂ) • (1 : Matrix n n ℂ) + U := by dsimp [U]; module
      have hU4eq : U ^ 4 = (1 + M)⁻¹ * ((2 : ℂ) • (1 : Matrix n n ℂ) + U) * U ^ 4 := by
        rw [← h1M, hleft, Matrix.one_mul]
      have heq : (4⁻¹ : ℂ) • ((1 + M)⁻¹ * U ^ 4) - (8⁻¹ : ℂ) • U₁ ^ 4 = (8⁻¹ : ℂ) • ((U ^ 4 - U₁ ^
        4) - (1 + M)⁻¹ * U ^ 5) := by
        have hstep : (4⁻¹ : ℂ) • ((1 + M)⁻¹ * U ^ 4) - (8⁻¹ : ℂ) • U ^ 4 = -(8⁻¹ : ℂ) • ((1 + M)⁻¹
          * U ^ 5) := by
          conv_lhs => rhs; rw [hU4eq]
          rw [pow_succ' U 4]
          simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, Matrix.mul_one,
            Matrix.mul_assoc]; module
        calc (4⁻¹ : ℂ) • ((1 + M)⁻¹ * U ^ 4) - (8⁻¹ : ℂ) • U₁ ^ 4
            = (8⁻¹ : ℂ) • (U ^ 4 - U₁ ^ 4) +
                ((4⁻¹ : ℂ) • ((1 + M)⁻¹ * U ^ 4) - (8⁻¹ : ℂ) • U ^ 4) := by module
          _ = (8⁻¹ : ℂ) • ((U ^ 4 - U₁ ^ 4) - (1 + M)⁻¹ * U ^ 5) := by rw [hstep]; module
      have hUU1 : ‖U ^ 4 - U₁ ^ 4‖ ≤ 4 * (99 * S) ^ 3 * (96 * S ^ 2) := by
        have hdiff : U - U₁ = W := by dsimp [U, W, V₃, R_U]; abel
        exact (norm_pow_sub_le hU (hU1.trans (by linarith)) (by rw [hdiff]; exact hW)).2.2
      rw [heq, norm_smul, norm_inv, Complex.norm_ofNat]
      have hMinv' : ‖(1 + M)⁻¹‖ ≤ 2 := hMinv
      have hU5 : ‖(1 + M)⁻¹ * U ^ 5‖ ≤ 2 * (99 * S) ^ 5 := norm_mul₂_le hMinv' (norm_pow5_le hU)
      linarith [norm_sub₂_le hUU1 hU5, show 4 * (99 * S) ^ 3 * (96 * S ^ 2) = (4 * 99 ^ 3 * 96 : ℝ)
        * S ^ 5 by ring, show 2 * (99 * S) ^ 5 = (2 * 99 ^ 5 : ℝ) * S ^ 5 by ring]
    rw [cayleyBCH3Remainder_eq_expanded hM]; dsimp only [bchRem4]
    have hsplit : (R_U - (2⁻¹ : ℂ) • (U₁ * V₃ + V₃ * U₁ + W ^ 2) + (4⁻¹ : ℂ) • (U₁ ^ 2 * W + U₁ * W
      * U₁ + W * U₁ ^ 2 + U₁ * W ^ 2 + W * U₁ * W + W ^ 2 * U₁ + W ^ 3) - (4⁻¹ : ℂ) • ((1 + M)⁻¹ *
      U ^ 4)) - (bchU4 A B C - (2⁻¹ : ℂ) • (U₁ * U₃ + U₃ * U₁ + U₂ ^ 2) + (4⁻¹ : ℂ) • (U₁ ^ 2 * U₂
      + U₁ * U₂ * U₁ + U₂ * U₁ ^ 2) - (8⁻¹ : ℂ) • U₁ ^ 4) = (R_U - bchU4 A B C) - (2⁻¹ : ℂ) • ((U₁
      * V₃ + V₃ * U₁ + W ^ 2) - (U₁ * U₃ + U₃ * U₁ + U₂ ^ 2)) + (4⁻¹ : ℂ) • ((U₁ ^ 2 * W + U₁ * W *
      U₁ + W * U₁ ^ 2 + U₁ * W ^ 2 + W * U₁ * W + W ^ 2 * U₁ + W ^ 3) - (U₁ ^ 2 * U₂ + U₁ * U₂ * U₁
      + U₂ * U₁ ^ 2)) - ((4⁻¹ : ℂ) • ((1 + M)⁻¹ * U ^ 4) - (8⁻¹ : ℂ) • U₁ ^ 4) := by module
    rw [hsplit]; linarith [norm_sub₂_le (norm_add₂_le (norm_sub₂_le hRU5 ht2_5) ht3_5) ht4_5]
private theorem norm_cayleyBCH3Remainder_le_of_le_twelfth {A B C : Matrix n n ℂ} (hA : ‖A‖ ≤ 1 /
  12) (hB : ‖B‖ ≤ 1 / 12) (hC : ‖C‖ ≤ 1 / 12) : ‖cayleyBCH3Remainder A B C‖ ≤ (50000000 : ℝ) * (‖A‖
  + ‖B‖ + ‖C‖) ^ 4 := by
  have hAn := norm_nonneg A; have hBn := norm_nonneg B; have hCn := norm_nonneg C
  exact (norm_cayleyBCH3Remainder_and_sub_bchRem4_le
    (S := ‖A‖ + ‖B‖ + ‖C‖) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith)).1
/-- Proposition 3.1 (`prop:Cayley-BCH`, `main_arxiv.tex:543–565`): Quartic remainder bound $\|F(A,
B, C)\| \le K (\|A\| + \|B\| + \|C\|)^4$ near $0$. -/
theorem norm_cayleyBCH3Remainder_le : ∃ δ > (0 : ℝ), ∃ K > (0 : ℝ), ∀ A B C : Matrix n n ℂ, ‖A‖ ≤ δ
  → ‖B‖ ≤ δ → ‖C‖ ≤ δ → ‖cayleyBCH3Remainder A B C‖ ≤ K * (‖A‖ + ‖B‖ + ‖C‖) ^ 4 := ⟨1 / 12, by
  norm_num, 50000000, by norm_num, fun _ _ _ hA hB hC => norm_cayleyBCH3Remainder_le_of_le_twelfth
  hA hB hC⟩
/-- Asymptotic ray bound of Proposition 3.1 (`prop:Cayley-BCH`, `main_arxiv.tex:558–565`): $F(s A,
s B, s C) = O(s^4)$ as $s \to 0$. -/
theorem prop_cayley_bch_remainder_isBigO (A B C : Matrix n n ℂ) : (fun s : ℝ => cayleyBCH3Remainder
  ((s : ℂ) • A) ((s : ℂ) • B) ((s : ℂ) • C)) =O[𝓝 0] (fun s : ℝ => s ^ 4) := by
  let M : ℝ := max 1 (max ‖A‖ (max ‖B‖ ‖C‖))
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hAM : ‖A‖ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hBM : ‖B‖ ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hCM : ‖C‖ ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  rw [isBigO_iff]; refine ⟨(50000000 : ℝ) * (3 * M) ^ 4, ?_⟩
  have h12M : 0 < 12 * M := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < 1 / (12 * M))] with s hs
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
  have hsM : |s| * M ≤ 1 / 12 := by linarith [(lt_div_iff₀ h12M).mp hs]
  have hsX : ∀ {X : Matrix n n ℂ}, ‖X‖ ≤ M → ‖(s : ℂ) • X‖ ≤ 1 / 12 := fun hX => by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hX (abs_nonneg s)).trans hsM
  have hbound := norm_cayleyBCH3Remainder_le_of_le_twelfth (hsX hAM) (hsX hBM) (hsX hCM)
  have hsum : ‖(s : ℂ) • A‖ + ‖(s : ℂ) • B‖ + ‖(s : ℂ) • C‖ ≤ 3 * M * |s| := by
    simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs]; nlinarith [abs_nonneg s]
  have hpow : (‖(s : ℂ) • A‖ + ‖(s : ℂ) • B‖ + ‖(s : ℂ) • C‖) ^ 4 ≤ (3 * M) ^ 4 * ‖s ^ 4‖ := by
    rw [Real.norm_eq_abs, abs_pow, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) hsum 4
  exact hbound.trans (by nlinarith)
/-- Corollary 3.1 (`main_arxiv.tex:593–612`): quartic remainder bound and asymptotic $O(s^4)$ bound
for the 2-factor Cayley–BCH formula. -/
theorem corollary_bch2_remainder_isBigO (A B : Matrix n n ℂ) : (∃ δ > (0 : ℝ), ∃ K > (0 : ℝ), ∀ X Y
  : Matrix n n ℂ, ‖X‖ ≤ δ → ‖Y‖ ≤ δ → ‖cayleyBCH2Remainder X Y‖ ≤ K * (‖X‖ + ‖Y‖) ^ 4) ∧ (fun s : ℝ
  => cayleyBCH2Remainder ((s : ℂ) • A) ((s : ℂ) • B)) =O[𝓝 0] (fun s : ℝ => s ^ 4) := by
  refine ⟨⟨1 / 12, by norm_num, 50000000, by norm_num, fun X Y hX hY => ?_⟩, ?_⟩
  · rw [← cayleyBCH3Remainder_zero_right]
    simpa [norm_zero] using
      norm_cayleyBCH3Remainder_le_of_le_twelfth hX hY (by simp : ‖(0 : Matrix n n ℂ)‖ ≤ 1 / 12)
  · simpa [smul_zero, cayleyBCH3Remainder_zero_right] using prop_cayley_bch_remainder_isBigO A B 0
/-- Corollary 3.2 (`main_arxiv.tex:637–655`): quartic remainder bound and asymptotic $O(s^4)$ bound
for the symmetric 3-factor Cayley–sBCH formula. -/
theorem corollary_sbch_remainder_isBigO (A B : Matrix n n ℂ) : (∃ δ > (0 : ℝ), ∃ K > (0 : ℝ), ∀ X Y
  : Matrix n n ℂ, ‖X‖ ≤ δ → ‖Y‖ ≤ δ → ‖cayleySBCHRemainder X Y‖ ≤ K * (‖X‖ + ‖Y‖) ^ 4) ∧ (fun s : ℝ
  => cayleySBCHRemainder ((s : ℂ) • A) ((s : ℂ) • B)) =O[𝓝 0] (fun s : ℝ => s ^ 4) := by
  refine ⟨⟨1 / 12, by norm_num, 50000000 * 16, by norm_num, fun X Y hX hY => ?_⟩, ?_⟩
  · rw [← cayleyBCH3Remainder_self_right]
    have h1 := norm_cayleyBCH3Remainder_le_of_le_twelfth hX hY hX
    have hle : ‖X‖ + ‖Y‖ + ‖X‖ ≤ 2 * (‖X‖ + ‖Y‖) := by linarith [norm_nonneg X, norm_nonneg Y]
    have h2 : (‖X‖ + ‖Y‖ + ‖X‖) ^ 4 ≤ 16 * (‖X‖ + ‖Y‖) ^ 4 := by
      calc (‖X‖ + ‖Y‖ + ‖X‖) ^ 4 ≤ (2 * (‖X‖ + ‖Y‖)) ^ 4 := pow_le_pow_left₀ (by positivity) hle 4
        _ = 16 * (‖X‖ + ‖Y‖) ^ 4 := by ring
    nlinarith
  · simpa [cayleyBCH3Remainder_self_right] using prop_cayley_bch_remainder_isBigO A B A

/-! ### Section 3.2: Fifth-Order CFCT Remainder Bound and Proposition 3.2 -/
private theorem norm_bchRem4_sub_le {A B C A₀ C₀ : Matrix n n ℂ} {S D : ℝ} (hA : ‖A‖ ≤ S) (hB : ‖B‖
  ≤ S) (hC : ‖C‖ ≤ S) (hA0 : ‖A₀‖ ≤ S) (hC0 : ‖C₀‖ ≤ S) (hAA0 : ‖A - A₀‖ ≤ D) (hCC0 : ‖C - C₀‖ ≤ D)
  (hU1eq : bchU1 A B C = bchU1 A₀ B C₀) : ‖bchRem4 A B C - bchRem4 A₀ B C₀‖ ≤ 150 * S ^ 3 * D := by
  have hS : 0 ≤ S := (norm_nonneg _).trans hA; have hD : 0 ≤ D := (norm_nonneg _).trans hAA0
  have hSD : 0 ≤ S * D := (by positivity); have hS2D : 0 ≤ S ^ 2 * D := (by positivity)
  have hS3D : 0 ≤ S ^ 3 * D := (by positivity)
  obtain ⟨hA2, hA3, hA4⟩ := norm_pow_sub_le hA hA0 hAA0
  obtain ⟨hC2, hC3, hC4⟩ := norm_pow_sub_le hC hC0 hCC0
  obtain ⟨hU1, hU2, _⟩ := norm_bchU123_le hA hB hC
  obtain ⟨_, hU2', _⟩ := norm_bchU123_le hA0 hB hC0
  have hBC : ‖B * C - B * C₀‖ ≤ S * D := by rw [← mul_sub]; exact norm_mul₂_le hB hCC0
  have hdU2 : ‖bchU2 A B C - bchU2 A₀ B C₀‖ ≤ 6 * S * D := by
    have heq : bchU2 A B C - bchU2 A₀ B C₀ = (2⁻¹ : ℂ) • ((A ^ 2 - A₀ ^ 2) + (C ^ 2 - C₀ ^ 2)) +
      ((A - A₀) * B + (A * C - A₀ * C₀) + B * (C - C₀)) := by
      dsimp [bchU2]; simp only [sub_mul, mul_sub]; module
    have h1 : ‖(2⁻¹ : ℂ) • ((A ^ 2 - A₀ ^ 2) + (C ^ 2 - C₀ ^ 2))‖ ≤ 2 * S * D := by
      rw [norm_smul, norm_inv, Complex.norm_ofNat]; linarith [norm_add₂_le hA2 hC2]
    rw [heq]; linarith [norm_add₂_le h1 (norm_add₂_le (norm_add₂_le (norm_mul₂_le hAA0 hB)
      (norm_mul_sub_le hA hC0 hAA0 hCC0)) (norm_mul₂_le hB hCC0)), show D * S = S * D by ring]
  have hdU3 : ‖bchU3 A B C - bchU3 A₀ B C₀‖ ≤ 12 * S ^ 2 * D := by
    have heq : bchU3 A B C - bchU3 A₀ B C₀ = (4⁻¹ : ℂ) • ((A ^ 3 - A₀ ^ 3) + (C ^ 3 - C₀ ^ 3)) +
      (2⁻¹ : ℂ) • ((A ^ 2 - A₀ ^ 2) * B + (A - A₀) * B ^ 2 + (A ^ 2 * C - A₀ ^ 2 * C₀) + (A * C ^ 2
      - A₀ * C₀ ^ 2) + B ^ 2 * (C - C₀) + B * (C ^ 2 - C₀ ^ 2)) + (A * (B * C) - A₀ * (B * C₀)) :=
      by
      dsimp [bchU3]; simp only [sub_mul, mul_sub, Matrix.mul_assoc]; module
    have h1 : ‖(4⁻¹ : ℂ) • ((A ^ 3 - A₀ ^ 3) + (C ^ 3 - C₀ ^ 3))‖ ≤ 2 * S ^ 2 * D := by
      rw [norm_smul, norm_inv, Complex.norm_ofNat]; linarith [norm_add₂_le hA3 hC3]
    have h2 : ‖(2⁻¹ : ℂ) • ((A ^ 2 - A₀ ^ 2) * B + (A - A₀) * B ^ 2 + (A ^ 2 * C - A₀ ^ 2 * C₀) +
      (A * C ^ 2 - A₀ * C₀ ^ 2) + B ^ 2 * (C - C₀) + B * (C ^ 2 - C₀ ^ 2))‖ ≤ 6 * S ^ 2 * D := by
      rw [norm_smul, norm_inv, Complex.norm_ofNat]
      linarith [norm_add₂_le (norm_add₂_le (norm_add₂_le (norm_add₂_le (norm_add₂_le (norm_mul₂_le
        hA2 hB) (norm_mul₂_le hAA0 (norm_sq_le hB))) (norm_mul_sub_le (norm_sq_le hA) hC0 hA2
        hCC0)) (norm_mul_sub_le hA (norm_sq_le hC0) hAA0 hC2)) (norm_mul₂_le (norm_sq_le hB) hCC0))
        (norm_mul₂_le hB hC2), show 2 * S * D * S = 2 * S ^ 2 * D by ring, show D * S ^ 2 = S ^ 2 *
        D by ring, show S * (2 * S * D) = 2 * S ^ 2 * D by ring]
    rw [heq]
    linarith [norm_add₂_le (norm_add₂_le h1 h2) (norm_mul_sub_le hA (norm_mul₂_le hB hC0) hAA0
      hBC), show S * (S * D) + D * (S * S) = 2 * S ^ 2 * D by ring]
  have hdU4 : ‖bchU4 A B C - bchU4 A₀ B C₀‖ ≤ 25 * S ^ 3 * D := by
    have heq : bchU4 A B C - bchU4 A₀ B C₀ = (8⁻¹ : ℂ) • ((A ^ 4 - A₀ ^ 4) + (C ^ 4 - C₀ ^ 4)) +
      (4⁻¹ : ℂ) • ((A ^ 3 * (B + C) - A₀ ^ 3 * (B + C₀)) + (A - A₀) * B ^ 3 + B ^ 3 * (C - C₀) +
      ((A + B) * C ^ 3 - (A₀ + B) * C₀ ^ 3)) + (2⁻¹ : ℂ) • ((A ^ 2 * (B * C) - A₀ ^ 2 * (B * C₀)) +
      (A * (B ^ 2 * C) - A₀ * (B ^ 2 * C₀)) + (A * (B * C ^ 2) - A₀ * (B * C₀ ^ 2))) + (4⁻¹ : ℂ) •
      ((A ^ 2 - A₀ ^ 2) * B ^ 2 + B ^ 2 * (C ^ 2 - C₀ ^ 2) + (A ^ 2 * C ^ 2 - A₀ ^ 2 * C₀ ^ 2)) :=
      by
      dsimp [bchU4]; simp only [sub_mul, mul_sub, add_mul, mul_add, Matrix.mul_assoc]; module
    have h1 : ‖(8⁻¹ : ℂ) • ((A ^ 4 - A₀ ^ 4) + (C ^ 4 - C₀ ^ 4))‖ ≤ S ^ 3 * D := by
      rw [norm_smul, norm_inv, Complex.norm_ofNat]; linarith [norm_add₂_le hA4 hC4]
    have hBCdiff : ‖(B + C) - (B + C₀)‖ ≤ D := by
      have h : (B + C) - (B + C₀) = C - C₀ := (by abel); rw [h]; exact hCC0
    have hABdiff : ‖(A + B) - (A₀ + B)‖ ≤ D := by
      have h : (A + B) - (A₀ + B) = A - A₀ := (by abel); rw [h]; exact hAA0
    have h2 : ‖(4⁻¹ : ℂ) • ((A ^ 3 * (B + C) - A₀ ^ 3 * (B + C₀)) + (A - A₀) * B ^ 3 + B ^ 3 * (C -
      C₀) + ((A + B) * C ^ 3 - (A₀ + B) * C₀ ^ 3))‖ ≤ 5 * S ^ 3 * D := by
      rw [norm_smul, norm_inv, Complex.norm_ofNat]
      linarith [norm_add₂_le (norm_add₂_le (norm_add₂_le (norm_mul_sub_le (norm_cube_le hA)
        (norm_add₂_le hB hC0) hA3 hBCdiff) (norm_mul₂_le hAA0 (norm_cube_le hB))) (norm_mul₂_le
        (norm_cube_le hB) hCC0)) (norm_mul_sub_le (norm_add₂_le hA hB) (norm_cube_le hC0) hABdiff
        hC3), show 3 * S ^ 2 * D * (S + S) = 6 * S ^ 3 * D by ring, show D * S ^ 3 = S ^ 3 * D by
        ring, show (S + S) * (3 * S ^ 2 * D) = 6 * S ^ 3 * D by ring]
    have hB2C : ‖B ^ 2 * C - B ^ 2 * C₀‖ ≤ S ^ 2 * D := by
      rw [← mul_sub]; exact norm_mul₂_le (norm_sq_le hB) hCC0
    have hBC2 : ‖B * C ^ 2 - B * C₀ ^ 2‖ ≤ S * (2 * S * D) := by
      rw [← mul_sub]; exact norm_mul₂_le hB hC2
    have h3 : ‖(2⁻¹ : ℂ) • ((A ^ 2 * (B * C) - A₀ ^ 2 * (B * C₀)) + (A * (B ^ 2 * C) - A₀ * (B ^ 2
      * C₀)) + (A * (B * C ^ 2) - A₀ * (B * C₀ ^ 2)))‖ ≤ 5 * S ^ 3 * D := by
      rw [norm_smul, norm_inv, Complex.norm_ofNat]
      linarith [norm_add₂_le (norm_add₂_le (norm_mul_sub_le (norm_sq_le hA) (norm_mul₂_le hB hC0)
        hA2 hBC) (norm_mul_sub_le hA (norm_mul₂_le (norm_sq_le hB) hC0) hAA0 hB2C))
        (norm_mul_sub_le hA (norm_mul₂_le hB (norm_sq_le hC0)) hAA0 hBC2), show S ^ 2 * (S * D) + 2
        * S * D * (S * S) = 3 * S ^ 3 * D by ring, show S * (S ^ 2 * D) + D * (S ^ 2 * S) = 2 * S ^
        3 * D by ring, show S * (S * (2 * S * D)) + D * (S * S ^ 2) = 3 * S ^ 3 * D by ring]
    have h4 : ‖(4⁻¹ : ℂ) • ((A ^ 2 - A₀ ^ 2) * B ^ 2 + B ^ 2 * (C ^ 2 - C₀ ^ 2) + (A ^ 2 * C ^ 2 -
      A₀ ^ 2 * C₀ ^ 2))‖ ≤ 3 * S ^ 3 * D := by
      rw [norm_smul, norm_inv, Complex.norm_ofNat]
      linarith [norm_add₂_le (norm_add₂_le (norm_mul₂_le hA2 (norm_sq_le hB)) (norm_mul₂_le
        (norm_sq_le hB) hC2)) (norm_mul_sub_le (norm_sq_le hA) (norm_sq_le hC0) hA2 hC2), show 2 *
        S * D * S ^ 2 = 2 * S ^ 3 * D by ring, show S ^ 2 * (2 * S * D) = 2 * S ^ 3 * D by ring]
    rw [heq]; linarith [norm_add₂_le (norm_add₂_le (norm_add₂_le h1 h2) h3) h4]
  let U₁ := bchU1 A B C; let U₂ := bchU2 A B C; let U₂' := bchU2 A₀ B C₀
  let U₃ := bchU3 A B C; let U₃' := bchU3 A₀ B C₀
  have heq : bchRem4 A B C - bchRem4 A₀ B C₀ = (bchU4 A B C - bchU4 A₀ B C₀) - (2⁻¹ : ℂ) • (U₁ *
    (U₃ - U₃') + (U₃ - U₃') * U₁ + (U₂ ^ 2 - U₂' ^ 2)) + (4⁻¹ : ℂ) • (U₁ ^ 2 * (U₂ - U₂') + U₁ *
    (U₂ - U₂') * U₁ + (U₂ - U₂') * U₁ ^ 2) := by
    dsimp [bchRem4, U₁, U₂, U₂', U₃, U₃']; rw [← hU1eq]; simp only [mul_sub, sub_mul]; module
  have hU1sq : ‖U₁ ^ 2‖ ≤ 9 * S ^ 2 := by
    linarith [norm_sq_le hU1, show (3 * S) ^ 2 = 9 * S ^ 2 by ring]
  have hU2sq := (norm_pow_sub_le hU2 hU2' hdU2).1
  have ht2 : ‖(2⁻¹ : ℂ) • (U₁ * (U₃ - U₃') + (U₃ - U₃') * U₁ + (U₂ ^ 2 - U₂' ^ 2))‖ ≤ 75 * S ^ 3 *
    D := by
    rw [norm_smul, norm_inv, Complex.norm_ofNat]
    linarith [norm_add₂_le (norm_add₂_le (norm_mul₂_le hU1 hdU3) (norm_mul₂_le hdU3 hU1)) hU2sq,
      show 3 * S * (12 * S ^ 2 * D) = 36 * S ^ 3 * D by ring, show 12 * S ^ 2 * D * (3 * S) = 36 *
      S ^ 3 * D by ring, show 2 * (6 * S ^ 2) * (6 * S * D) = 72 * S ^ 3 * D by ring]
  have ht3 : ‖(4⁻¹ : ℂ) • (U₁ ^ 2 * (U₂ - U₂') + U₁ * (U₂ - U₂') * U₁ + (U₂ - U₂') * U₁ ^ 2)‖ ≤ 50
    * S ^ 3 * D := by
    rw [norm_smul, norm_inv, Complex.norm_ofNat]
    linarith [norm_add₂_le (norm_add₂_le (norm_mul₂_le hU1sq hdU2) (norm_mul₃_le hU1 hdU2 hU1))
      (norm_mul₂_le hdU2 hU1sq), show 9 * S ^ 2 * (6 * S * D) = 54 * S ^ 3 * D by ring, show 3 * S
      * (6 * S * D) * (3 * S) = 54 * S ^ 3 * D by ring, show 6 * S * D * (9 * S ^ 2) = 54 * S ^ 3 *
      D by ring]
  rw [heq]; linarith [norm_add₂_le (norm_sub₂_le hdU4 ht2) ht3]
private theorem norm_bchRem4_self_right_le {A B : Matrix n n ℂ} {S : ℝ} (hA : ‖A‖ ≤ S) (hB : ‖B‖ ≤
  S) (hA4 : ‖A‖ ≤ 1 / 4) (hB4 : ‖B‖ ≤ 1 / 4) (hS1 : S ≤ 1) : ‖bchRem4 A B A‖ ≤ (3000000000 : ℝ) * S
  ^ 5 := by
  have hpoly : cayleyBCH3Poly (-A) (-B) (-A) = -cayleyBCH3Poly A B A := by
    rw [cayleyBCH3Poly_self_right, cayleyBCH3Poly_self_right, cayleySBCHPoly_def,
      cayleySBCHPoly_def]
    simp only [pow_succ, pow_zero, neg_mul, mul_neg, neg_neg, one_mul]; module
  have hrem : cayleyBCH3Remainder (-A) (-B) (-A) = -cayleyBCH3Remainder A B A := by
    rw [cayleyBCH3Remainder_def, cayleyBCH3Remainder_def, cayleyBCH3_neg_reverse hA4 hB4 hA4,
      hpoly]; module
  have heq : bchRem4 A B A = -(2⁻¹ : ℂ) • ((cayleyBCH3Remainder A B A - bchRem4 A B A) +
    (cayleyBCH3Remainder (-A) (-B) (-A) - bchRem4 (-A) (-B) (-A))) := by
    rw [hrem, bchRem4_neg]; module
  have h1 := (norm_cayleyBCH3Remainder_and_sub_bchRem4_le hA hB hA hA4 hB4 hA4 hS1).2
  have h2 := (norm_cayleyBCH3Remainder_and_sub_bchRem4_le
    (by simpa using hA : ‖-A‖ ≤ S) (by simpa using hB : ‖-B‖ ≤ S) (by simpa using hA : ‖-A‖ ≤ S)
    (by simpa using hA4) (by simpa using hB4) (by simpa using hA4) hS1).2
  rw [heq, norm_smul, norm_neg, norm_inv, Complex.norm_ofNat]; linarith [norm_add₂_le h1 h2]
private theorem abs_cfctAlpha_le : |cfctAlpha11| ≤ 2 ∧ |cfctAlpha21| ≤ 3 ∧ |cfctAlpha12| ≤ 2 := by
  let u : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ); have hu0 : 0 ≤ u := by positivity
  have hu2_eq : (2 : ℝ) ^ (2 / 3 : ℝ) = u ^ 2 := by
    dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hu3 : u ^ 3 = 2 := by
    dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hu2 : u ≤ 2 := by
    nlinarith [sq_nonneg (u + 1), show (u - 2) * ((u + 1) ^ 2 + 3) = u ^ 3 - 8 by ring]
  have h11_0 : 0 ≤ cfctAlpha11 := by rw [cfctAlpha11_def, hu2_eq]; nlinarith
  have h11_2 : cfctAlpha11 ≤ 2 := by rw [cfctAlpha11_def, hu2_eq]; nlinarith
  refine ⟨abs_le.mpr ⟨by linarith, h11_2⟩, ?_, ?_⟩
  · rw [cfctAlpha21_def]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [cfctAlpha12_def]; exact abs_le.mpr ⟨by nlinarith, by nlinarith [sq_nonneg cfctAlpha11]⟩
private theorem norm_cayleyBCH3Remainder_cfctStages_le_of_le {A₁ A₂ : Matrix n n ℂ} (hA1 : ‖A₁‖ ≤ 1
  / 24) (hA2 : ‖A₂‖ ≤ 1 / 24) : ‖cfctStage1 A₁ A₂‖ ≤ 1 / 4 ∧ ‖cfctStage2 A₁‖ ≤ 1 / 4 ∧ ‖cfctStage3
  A₁ A₂‖ ≤ 1 / 4 ∧ ‖cayleyBCH3Remainder (cfctStage1 A₁ A₂) (cfctStage2 A₁) (cfctStage3 A₁ A₂)‖ ≤
  (25000000000000 : ℝ) * (‖A₁‖ ^ 5 + ‖A₁‖ ^ 3 * ‖A₂‖ + ‖A₁‖ ^ 2 * ‖A₂‖ ^ 2 + ‖A₁‖ * ‖A₂‖ ^ 3 + ‖A₂‖
  ^ 4) := by
  let Ω₁ := cfctStage1 A₁ A₂; let B₀ := cfctStage2 A₁; let Ω₃ := cfctStage3 A₁ A₂
  let A₀ : Matrix n n ℂ := (cfctAlpha11 : ℂ) • A₁
  let x := ‖A₁‖; let y := ‖A₂‖; let S := 3 * (x + y)
  have hx : 0 ≤ x := norm_nonneg A₁; have hy : 0 ≤ y := norm_nonneg A₂
  have hx1 : 0 ≤ 1 - x := (by dsimp [x]; linarith); have hy1 : 0 ≤ 1 - y := by dsimp [y]; linarith
  obtain ⟨ha11, ha21, ha12⟩ := abs_cfctAlpha_le
  have hA0' : ‖A₀‖ ≤ 3 * x := by dsimp [A₀, x]; rw [norm_smul, Real.norm_eq_abs]; nlinarith
  have hB0 : ‖B₀‖ ≤ S := by
    dsimp [B₀, S, x]; rw [cfctStage2_def, norm_smul, Complex.norm_real, Real.norm_eq_abs]; nlinarith
  have hd12 : ‖(cfctAlpha12 : ℂ) • A₂‖ ≤ 3 * y := by
    dsimp [y]; rw [norm_smul, Real.norm_eq_abs]; nlinarith
  have hA0 : ‖A₀‖ ≤ S := by dsimp [S]; linarith
  have hΩ1 : ‖Ω₁‖ ≤ S := by dsimp [Ω₁, S]; rw [cfctStage1_def]; linarith [norm_add₂_le hA0' hd12]
  have hΩ3 : ‖Ω₃‖ ≤ S := by dsimp [Ω₃, S]; rw [cfctStage3_def]; linarith [norm_sub₂_le hA0' hd12]
  have hΩ1_sub : ‖Ω₁ - A₀‖ ≤ 3 * y := by
    have h : Ω₁ - A₀ = (cfctAlpha12 : ℂ) • A₂ := by
      rw [show Ω₁ = cfctStage1 A₁ A₂ from rfl, show A₀ = (cfctAlpha11 : ℂ) • A₁ from rfl,
        cfctStage1_def]; abel
    rw [h]; exact hd12
  have hΩ3_sub : ‖Ω₃ - A₀‖ ≤ 3 * y := by
    have h : Ω₃ - A₀ = -((cfctAlpha12 : ℂ) • A₂) := by
      rw [show Ω₃ = cfctStage3 A₁ A₂ from rfl, show A₀ = (cfctAlpha11 : ℂ) • A₁ from rfl,
        cfctStage3_def]; abel
    rw [h, norm_neg]; exact hd12
  have hS4 : S ≤ 1 / 4 := (by dsimp [S, x, y]; linarith); have hS1 : S ≤ 1 := by linarith
  have hU1eq : bchU1 Ω₁ B₀ Ω₃ = bchU1 A₀ B₀ A₀ := by
    dsimp [bchU1, Ω₁, Ω₃, A₀]; rw [cfctStage1_def, cfctStage3_def]; module
  have h1 := (norm_cayleyBCH3Remainder_and_sub_bchRem4_le
    hΩ1 hB0 hΩ3 (hΩ1.trans hS4) (hB0.trans hS4) (hΩ3.trans hS4) hS1).2
  have h2 := norm_bchRem4_sub_le hΩ1 hB0 hΩ3 hA0 hA0 hΩ1_sub hΩ3_sub hU1eq
  have h3 := norm_bchRem4_self_right_le hA0 hB0 (hA0.trans hS4) (hB0.trans hS4) hS1
  have hsplit : cayleyBCH3Remainder Ω₁ B₀ Ω₃ = (cayleyBCH3Remainder Ω₁ B₀ Ω₃ - bchRem4 Ω₁ B₀ Ω₃) +
    (bchRem4 Ω₁ B₀ Ω₃ - bchRem4 A₀ B₀ A₀) + bchRem4 A₀ B₀ A₀ := by abel
  have hx4y : x ^ 4 * y ≤ x ^ 3 * y := by
    linarith [show 0 ≤ x ^ 3 * y * (1 - x) by positivity, show x ^ 3 * y * (1 - x) = x ^ 3 * y - x
      ^ 4 * y by ring]
  have hx3y2 : x ^ 3 * y ^ 2 ≤ x ^ 2 * y ^ 2 := by
    linarith [show 0 ≤ x ^ 2 * y ^ 2 * (1 - x) by positivity, show x ^ 2 * y ^ 2 * (1 - x) = x ^ 2
      * y ^ 2 - x ^ 3 * y ^ 2 by ring]
  have hx2y3 : x ^ 2 * y ^ 3 ≤ x * y ^ 3 := by
    linarith [show 0 ≤ x * y ^ 3 * (1 - x) by positivity, show x * y ^ 3 * (1 - x) = x * y ^ 3 - x
      ^ 2 * y ^ 3 by ring]
  have hxy4 : x * y ^ 4 ≤ y ^ 4 := by
    linarith [show 0 ≤ y ^ 4 * (1 - x) by positivity, show y ^ 4 * (1 - x) = y ^ 4 - x * y ^ 4 by
      ring]
  have hy5 : y ^ 5 ≤ y ^ 4 := by
    linarith [show 0 ≤ y ^ 4 * (1 - y) by positivity, show y ^ 4 * (1 - y) = y ^ 4 - y ^ 5 by ring]
  refine ⟨hΩ1.trans hS4, hB0.trans hS4, hΩ3.trans hS4, ?_⟩; rw [hsplit]
  linarith [norm_add₂_le (norm_add₂_le h1 h2) h3, show S ^ 5 = 243 * (x ^ 5 + 5 * (x ^ 4 * y) + 10
    * (x ^ 3 * y ^ 2) + 10 * (x ^ 2 * y ^ 3) + 5 * (x * y ^ 4) + y ^ 5) by ring, show 150 * S ^ 3 *
    (3 * y) = 12150 * (x ^ 3 * y + 3 * (x ^ 2 * y ^ 2) + 3 * (x * y ^ 3) + y ^ 4) by ring, show 0 ≤
    x ^ 5 by positivity, show 0 ≤ x ^ 3 * y by positivity, show 0 ≤ x ^ 2 * y ^ 2 by positivity,
    show 0 ≤ x * y ^ 3 by positivity, show 0 ≤ y ^ 4 by positivity]
/-- Fifth-order remainder bound for the CFCT stages (`main_arxiv.tex:704–722`). -/
theorem norm_cayleyBCH3Remainder_cfctStages_le : ∃ δ > (0 : ℝ), ∃ K > (0 : ℝ), ∀ A₁ A₂ : Matrix n n
  ℂ, ‖A₁‖ ≤ δ → ‖A₂‖ ≤ δ → ‖cayleyBCH3Remainder (cfctStage1 A₁ A₂) (cfctStage2 A₁) (cfctStage3 A₁
  A₂)‖ ≤ K * (‖A₁‖ ^ 5 + ‖A₁‖ ^ 3 * ‖A₂‖ + ‖A₁‖ ^ 2 * ‖A₂‖ ^ 2 + ‖A₁‖ * ‖A₂‖ ^ 3 + ‖A₂‖ ^ 4) := ⟨1
  / 24, by norm_num, 25000000000000, by norm_num, fun _ _ hA1 hA2 =>
  (norm_cayleyBCH3Remainder_cfctStages_le_of_le hA1 hA2).2.2.2⟩
private theorem poly_bound_s5 {x y M₁ M₂ s : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hs0 : 0 ≤ s) (hs1 : s
  ≤ 1) (hM1 : 0 ≤ M₁) (hM2 : 0 ≤ M₂) (hx : x ≤ M₁ * s) (hy : y ≤ M₂ * s ^ 2) : (25000000000000 : ℝ)
  * (x ^ 5 + x ^ 3 * y + x ^ 2 * y ^ 2 + x * y ^ 3 + y ^ 4) + 28 * (x * y ^ 2) ≤ ((25000000000000 :
  ℝ) * (M₁ ^ 5 + M₁ ^ 3 * M₂ + M₁ ^ 2 * M₂ ^ 2 + M₁ * M₂ ^ 3 + M₂ ^ 4) + 28 * M₁ * M₂ ^ 2) * s ^ 5
  := by
  have h10 : 0 ≤ 1 - s := by linarith
  have h65 : s ^ 6 ≤ s ^ 5 := by
    linarith [show 0 ≤ s ^ 5 * (1 - s) by positivity, show s ^ 5 * (1 - s) = s ^ 5 - s ^ 6 by ring]
  have h76 : s ^ 7 ≤ s ^ 6 := by
    linarith [show 0 ≤ s ^ 6 * (1 - s) by positivity, show s ^ 6 * (1 - s) = s ^ 6 - s ^ 7 by ring]
  have h87 : s ^ 8 ≤ s ^ 7 := by
    linarith [show 0 ≤ s ^ 7 * (1 - s) by positivity, show s ^ 7 * (1 - s) = s ^ 7 - s ^ 8 by ring]
  have h75 : s ^ 7 ≤ s ^ 5 := h76.trans h65; have h85 : s ^ 8 ≤ s ^ 5 := h87.trans h75
  have hm50 : x ^ 5 ≤ M₁ ^ 5 * s ^ 5 := by
    calc x ^ 5 ≤ (M₁ * s) ^ 5 := pow_le_pow_left₀ hx0 hx 5
      _ = M₁ ^ 5 * s ^ 5 := by ring
  have hm31 : x ^ 3 * y ≤ M₁ ^ 3 * M₂ * s ^ 5 := by
    calc x ^ 3 * y ≤ (M₁ * s) ^ 3 * (M₂ * s ^ 2) :=
          mul_le_mul (pow_le_pow_left₀ hx0 hx 3) hy hy0 (by positivity)
      _ = M₁ ^ 3 * M₂ * s ^ 5 := by ring
  have hm22 : x ^ 2 * y ^ 2 ≤ M₁ ^ 2 * M₂ ^ 2 * s ^ 5 := by
    calc x ^ 2 * y ^ 2 ≤ (M₁ * s) ^ 2 * (M₂ * s ^ 2) ^ 2 :=
          mul_le_mul (pow_le_pow_left₀ hx0 hx 2) (pow_le_pow_left₀ hy0 hy 2)
            (by positivity) (by positivity)
      _ = M₁ ^ 2 * M₂ ^ 2 * s ^ 6 := by ring
      _ ≤ M₁ ^ 2 * M₂ ^ 2 * s ^ 5 := mul_le_mul_of_nonneg_left h65 (by positivity)
  have hm13 : x * y ^ 3 ≤ M₁ * M₂ ^ 3 * s ^ 5 := by
    calc x * y ^ 3 ≤ (M₁ * s) * (M₂ * s ^ 2) ^ 3 :=
          mul_le_mul hx (pow_le_pow_left₀ hy0 hy 3) (by positivity) (by positivity)
      _ = M₁ * M₂ ^ 3 * s ^ 7 := by ring
      _ ≤ M₁ * M₂ ^ 3 * s ^ 5 := mul_le_mul_of_nonneg_left h75 (by positivity)
  have hm04 : y ^ 4 ≤ M₂ ^ 4 * s ^ 5 := by
    calc y ^ 4 ≤ (M₂ * s ^ 2) ^ 4 := pow_le_pow_left₀ hy0 hy 4
      _ = M₂ ^ 4 * s ^ 8 := by ring
      _ ≤ M₂ ^ 4 * s ^ 5 := mul_le_mul_of_nonneg_left h85 (by positivity)
  have hm12 : x * y ^ 2 ≤ M₁ * M₂ ^ 2 * s ^ 5 := by
    calc x * y ^ 2 ≤ (M₁ * s) * (M₂ * s ^ 2) ^ 2 :=
          mul_le_mul hx (pow_le_pow_left₀ hy0 hy 2) (by positivity) (by positivity)
      _ = M₁ * M₂ ^ 2 * s ^ 5 := by ring
  linarith
/-- Proposition 3.2 (`main_arxiv.tex:710–722`): When $A_1(\delta t) = O(\delta t)$, $A_2(\delta t)
= O(\delta t^2)$, and the CMT step has local error $Y(t_n + \delta t) - Y_{n+1}^{\mathrm{[CMT]}} =
O(\delta t^5)$, the commutator-free CFCT step has fourth-order local truncation error $Y(t_n +
\delta t) - Y_{n+1}^{\mathrm{[CFCT]}} = O(\delta t^5)$. -/
theorem prop_cfct_fourth_order_isBigO (A : ℝ → Matrix n n ℂ) (Y : ℝ → Matrix n n ℂ) (t_n : ℝ) (hA1
  : (fun δt : ℝ => gaussLegendreA1 A t_n δt) =O[𝓝 0] (fun δt : ℝ => δt)) (hA2 : (fun δt : ℝ =>
  gaussLegendreA2 A t_n δt) =O[𝓝 0] (fun δt : ℝ => δt ^ 2)) (hCMT : (fun δt : ℝ => Y (t_n + δt) -
  cmtStep A t_n δt (Y t_n)) =O[𝓝 0] (fun δt : ℝ => δt ^ 5)) : (fun δt : ℝ => Y (t_n + δt) -
  cfctStep A t_n δt (Y t_n)) =O[𝓝 0] (fun δt : ℝ => δt ^ 5) := by
  have hdiff : (fun δt : ℝ => cmtStep A t_n δt (Y t_n) - cfctStep A t_n δt (Y t_n)) =O[𝓝 0] (fun δt
    : ℝ => δt ^ 5) := by
    obtain ⟨c₁, hc₁⟩ := hA1.bound; obtain ⟨c₂, hc₂⟩ := hA2.bound
    let M₁ : ℝ := max 1 c₁; let M₂ : ℝ := max 1 c₂
    have hM1 : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hM2 : 0 < M₂ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let r : ℝ := min 1 (min (1 / (24 * M₁)) (1 / (24 * M₂)))
    have hr : 0 < r := by refine lt_min zero_lt_one (lt_min ?_ ?_) <;> positivity
    rw [isBigO_iff]; refine ⟨10 * (‖Y t_n‖ + 1) * ((25000000000000 : ℝ) *
      (M₁ ^ 5 + M₁ ^ 3 * M₂ + M₁ ^ 2 * M₂ ^ 2 + M₁ * M₂ ^ 3 + M₂ ^ 4) + 28 * M₁ * M₂ ^ 2), ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr, hc₁, hc₂] with δt hball h1 h2
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hball
    let s := |δt|; let A₁ := gaussLegendreA1 A t_n δt; let A₂ := gaussLegendreA2 A t_n δt
    have hs0 : 0 ≤ s := abs_nonneg δt; have hs1 : s ≤ 1 := (le_of_lt hball).trans (min_le_left _ _)
    have hsM1 : s * M₁ ≤ 1 / 24 := by
      have h : s < 1 / (24 * M₁) :=
        lt_of_lt_of_le hball ((min_le_right _ _).trans (min_le_left _ _))
      linarith [(lt_div_iff₀ (by positivity : 0 < 24 * M₁)).mp h]
    have hsM2 : s * M₂ ≤ 1 / 24 := by
      have h : s < 1 / (24 * M₂) :=
        lt_of_lt_of_le hball ((min_le_right _ _).trans (min_le_right _ _))
      linarith [(lt_div_iff₀ (by positivity : 0 < 24 * M₂)).mp h]
    have hA1_s : ‖A₁‖ ≤ M₁ * s := by
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hs0)
    have hA2_s : ‖A₂‖ ≤ M₂ * s ^ 2 := by
      rw [Real.norm_eq_abs, abs_pow] at h2
      exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    have hA1_24 : ‖A₁‖ ≤ 1 / 24 := hA1_s.trans (by linarith)
    have hA2_24 : ‖A₂‖ ≤ 1 / 24 := hA2_s.trans (by nlinarith)
    obtain ⟨hΩ1_4, hB0_4, hΩ3_4, hrem_le⟩ :=
      norm_cayleyBCH3Remainder_cfctStages_le_of_le hA1_24 hA2_24
    let Ω₁ := cfctStage1 A₁ A₂; let B₀ := cfctStage2 A₁; let Ω₃ := cfctStage3 A₁ A₂
    let Ω_cmt := cmtGenerator A₁ A₂; let Ω_cfct := cayleyBCH3 Ω₁ B₀ Ω₃
    let M := cayleyTransform Ω₁ * cayleyTransform B₀ * cayleyTransform Ω₃
    have hM : IsUnit (1 + M) := isUnit_one_add_cayleyTransform_mul_three hΩ1_4 hB0_4 hΩ3_4
    have hΩ_cmt_le : ‖Ω_cmt‖ ≤ 1 := by
      dsimp [Ω_cmt]; rw [cmtGenerator_def, matrixCommutator_def]
      have hcomm : ‖(6⁻¹ : ℂ) • (A₁ * A₂ - A₂ * A₁)‖ ≤ 1 / 2 := by
        rw [norm_smul, norm_inv, Complex.norm_ofNat]
        linarith [norm_sub₂_le (norm_mul₂_le hA1_24 hA2_24) (norm_mul₂_le hA2_24 hA1_24)]
      have hcube : ‖(12⁻¹ : ℂ) • A₁ ^ 3‖ ≤ 1 / 4 := by
        rw [norm_smul, norm_inv, Complex.norm_ofNat]; linarith [norm_cube_le hA1_24]
      linarith [norm_sub₂_le (norm_sub₂_le hA1_24 hcomm) hcube]
    have hu_cmt : IsUnit (1 - (2⁻¹ : ℂ) • Ω_cmt) :=
      isUnit_one_sub_half_of_norm_lt_two (by linarith)
    have hinv_cmt : ‖(1 - (2⁻¹ : ℂ) • Ω_cmt)⁻¹‖ ≤ 2 :=
      norm_inv_one_sub_half_le_of_norm_le hΩ_cmt_le
    have hu_cfct : IsUnit (1 - (2⁻¹ : ℂ) • Ω_cfct) := by
      dsimp [Ω_cfct]; rw [cayleyBCH3_def]; exact isUnit_one_sub_half_cayleyTransformInv hM
    have hinv_cfct : ‖(1 - (2⁻¹ : ℂ) • Ω_cfct)⁻¹‖ ≤ 5 := by
      have hleft : (1 + M)⁻¹ * (1 + M) = 1 := nonsing_inv_mul_of_isUnit hM
      have hright : (1 + M) * (1 + M)⁻¹ = 1 := mul_nonsing_inv_of_isUnit hM
      have hsub : 1 - (2⁻¹ : ℂ) • Ω_cfct = (2 : ℂ) • (1 + M)⁻¹ := by
        dsimp [Ω_cfct]; rw [cayleyBCH3_def, cayleyTransformInv_def]
        conv_lhs => lhs; rw [← hleft]
        simp only [mul_add, mul_sub, mul_one, smul_smul]; module
      have hinv : (1 - (2⁻¹ : ℂ) • Ω_cfct)⁻¹ = (2⁻¹ : ℂ) • (1 + M) := by
        rw [hsub]; refine (isUnit_and_inv_eq_of_mul_eq_one ?_ ?_).2
        · rw [smul_mul_assoc, mul_smul_comm, smul_smul]; norm_num; exact hleft
        · rw [smul_mul_assoc, mul_smul_comm, smul_smul]; norm_num; exact hright
      have hC1 : ‖cayleyTransform Ω₁‖ ≤ 2 := by
        linarith [(norm_cayleyTransform_sub_one_le_quarter hΩ1_4).2]
      have hC2 : ‖cayleyTransform B₀‖ ≤ 2 := by
        linarith [(norm_cayleyTransform_sub_one_le_quarter hB0_4).2]
      have hC3 : ‖cayleyTransform Ω₃‖ ≤ 2 := by
        linarith [(norm_cayleyTransform_sub_one_le_quarter hΩ3_4).2]
      rw [hinv, norm_smul, norm_inv, Complex.norm_ofNat]
      linarith [norm_add₂_le norm_one_matrix_le_one (norm_mul₃_le hC1 hC2 hC3)]
    have hpoly_diff : ‖cayleyBCH3Poly Ω₁ B₀ Ω₃ - Ω_cmt‖ ≤ 28 * (‖A₁‖ * ‖A₂‖ ^ 2) := by
      have heq : cayleyBCH3Poly Ω₁ B₀ Ω₃ - Ω_cmt = (((1 - cfctAlpha11) * cfctAlpha12 ^ 2 / 2 : ℝ) :
        ℂ) • (A₁ * A₂ ^ 2 + A₂ ^ 2 * A₁) - (((2 - 3 * cfctAlpha11) * cfctAlpha12 ^ 2 / 2 : ℝ) : ℂ)
        • (A₂ * A₁ * A₂) := by
        dsimp [Ω₁, B₀, Ω₃, Ω_cmt]; rw [cayleyBCH3Poly_cfctStages_eq_cmtGenerator_add_quintic]; abel
      obtain ⟨ha11, _, ha12⟩ := abs_cfctAlpha_le
      have h11 := abs_le.mp ha11; have h12 : cfctAlpha12 ^ 2 ≤ 4 := by nlinarith [abs_le.mp ha12]
      have hc1 : |((1 - cfctAlpha11) * cfctAlpha12 ^ 2 / 2 : ℝ)| ≤ 6 :=
        abs_le.mpr ⟨by nlinarith [sq_nonneg cfctAlpha12], by nlinarith [sq_nonneg cfctAlpha12]⟩
      have hc2 : |((2 - 3 * cfctAlpha11) * cfctAlpha12 ^ 2 / 2 : ℝ)| ≤ 16 :=
        abs_le.mpr ⟨by nlinarith [sq_nonneg cfctAlpha12], by nlinarith [sq_nonneg cfctAlpha12]⟩
      have hm1 := norm_add₂_le (norm_mul₂_le (le_refl ‖A₁‖) (norm_sq_le (le_refl ‖A₂‖)))
        (norm_mul₂_le (norm_sq_le (le_refl ‖A₂‖)) (le_refl ‖A₁‖))
      have hm2 := norm_mul₃_le (le_refl ‖A₂‖) (le_refl ‖A₁‖) (le_refl ‖A₂‖)
      have hs1_le : ‖(((1 - cfctAlpha11) * cfctAlpha12 ^ 2 / 2 : ℝ) : ℂ) • (A₁ * A₂ ^ 2 + A₂ ^ 2 *
        A₁)‖ ≤ 6 * (‖A₁‖ * ‖A₂‖ ^ 2 + ‖A₂‖ ^ 2 * ‖A₁‖) := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul hc1 hm1 (norm_nonneg _) (by norm_num)
      have hs2_le : ‖(((2 - 3 * cfctAlpha11) * cfctAlpha12 ^ 2 / 2 : ℝ) : ℂ) • (A₂ * A₁ * A₂)‖ ≤ 16
        * (‖A₂‖ * ‖A₁‖ * ‖A₂‖) := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul hc2 hm2 (norm_nonneg _) (by norm_num)
      rw [heq]; linarith [norm_sub₂_le hs1_le hs2_le, show ‖A₂‖ ^ 2 * ‖A₁‖ = ‖A₁‖ * ‖A₂‖ ^ 2 by
        ring, show ‖A₂‖ * ‖A₁‖ * ‖A₂‖ = ‖A₁‖ * ‖A₂‖ ^ 2 by ring]
    have hΩ_diff : ‖Ω_cmt - Ω_cfct‖ ≤ (25000000000000 : ℝ) * (‖A₁‖ ^ 5 + ‖A₁‖ ^ 3 * ‖A₂‖ + ‖A₁‖ ^ 2
      * ‖A₂‖ ^ 2 + ‖A₁‖ * ‖A₂‖ ^ 3 + ‖A₂‖ ^ 4) + 28 * (‖A₁‖ * ‖A₂‖ ^ 2) := by
      have heq : Ω_cmt - Ω_cfct = -((cayleyBCH3Poly Ω₁ B₀ Ω₃ - Ω_cmt) + cayleyBCH3Remainder Ω₁ B₀
        Ω₃) := by dsimp [Ω_cfct]; rw [cayleyBCH3Remainder_def]; abel
      rw [heq, norm_neg]; linarith [norm_add₂_le hpoly_diff hrem_le]
    have hstep_eq : cmtStep A t_n δt (Y t_n) - cfctStep A t_n δt (Y t_n) = ((1 - (2⁻¹ : ℂ) •
      Ω_cmt)⁻¹ * (Ω_cmt - Ω_cfct) * (1 - (2⁻¹ : ℂ) • Ω_cfct)⁻¹) * Y t_n := by
      have hM_eq : cayleyTransform Ω_cfct = M := cayleyTransform_cayleyBCH3 hM
      rw [cmtStep_def, cfctStep_def, cfctPropagator_def, ← sub_mul]
      change (cayleyTransform Ω_cmt - M) * Y t_n = _
      rw [← hM_eq, cayleyTransform_sub_cayleyTransform hu_cmt hu_cfct]
    have hstep_le : ‖cmtStep A t_n δt (Y t_n) - cfctStep A t_n δt (Y t_n)‖ ≤ 10 * (‖Y t_n‖ + 1) *
      ‖Ω_cmt - Ω_cfct‖ := by
      rw [hstep_eq]
      have hprop := norm_mul₃_le hinv_cmt (le_refl ‖Ω_cmt - Ω_cfct‖) hinv_cfct
      have hY : ‖Y t_n‖ ≤ ‖Y t_n‖ + 1 := by linarith
      linarith [norm_mul₂_le hprop hY, norm_nonneg (Ω_cmt - Ω_cfct), norm_nonneg (Y t_n)]
    have hΩ_s5 : ‖Ω_cmt - Ω_cfct‖ ≤ ((25000000000000 : ℝ) * (M₁ ^ 5 + M₁ ^ 3 * M₂ + M₁ ^ 2 * M₂ ^ 2
      + M₁ * M₂ ^ 3 + M₂ ^ 4) + 28 * M₁ * M₂ ^ 2) * ‖δt ^ 5‖ := by
      rw [Real.norm_eq_abs, abs_pow]
      exact hΩ_diff.trans (poly_bound_s5 (norm_nonneg A₁) (norm_nonneg A₂) hs0 hs1
        (le_of_lt hM1) (le_of_lt hM2) hA1_s hA2_s)
    calc ‖cmtStep A t_n δt (Y t_n) - cfctStep A t_n δt (Y t_n)‖
        ≤ 10 * (‖Y t_n‖ + 1) * ‖Ω_cmt - Ω_cfct‖ := hstep_le
      _ ≤ 10 * (‖Y t_n‖ + 1) * (((25000000000000 : ℝ) *
            (M₁ ^ 5 + M₁ ^ 3 * M₂ + M₁ ^ 2 * M₂ ^ 2 + M₁ * M₂ ^ 3 + M₂ ^ 4) +
            28 * M₁ * M₂ ^ 2) * ‖δt ^ 5‖) :=
          mul_le_mul_of_nonneg_left hΩ_s5 (by positivity)
      _ = 10 * (‖Y t_n‖ + 1) * ((25000000000000 : ℝ) *
            (M₁ ^ 5 + M₁ ^ 3 * M₂ + M₁ ^ 2 * M₂ ^ 2 + M₁ * M₂ ^ 3 + M₂ ^ 4) +
            28 * M₁ * M₂ ^ 2) * ‖δt ^ 5‖ := by ring
  have hsum := hCMT.add hdiff
  have heq : (fun δt : ℝ => Y (t_n + δt) - cfctStep A t_n δt (Y t_n)) = fun δt : ℝ => (Y (t_n + δt)
    - cmtStep A t_n δt (Y t_n)) + (cmtStep A t_n δt (Y t_n) - cfctStep A t_n δt (Y t_n)) := by
    funext δt; abel
  rw [heq]; exact hsum

end Papers.arxiv_2408_13043
