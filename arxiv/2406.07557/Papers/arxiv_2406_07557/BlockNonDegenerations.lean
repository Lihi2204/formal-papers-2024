module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kaygorodov, Yury Volkov,
   "Degenerations of noncommutative Heisenberg algebras", arXiv:2406.07557,
   https://arxiv.org/abs/2406.07557, DOI: https://doi.org/10.1080/00927872.2023.2202752. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2406_07557/README.md.
-/

public import Papers.arxiv_2406_07557.BorelNonDegenerations
public import Papers.arxiv_2406_07557.MatrixRanks
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Papers.arxiv_2406_07557.Congruence4
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Block Borel Non-Degenerations for Five-Dimensional Heisenberg Algebras

This module formalizes the $3 \times 3$ block Borel non-degeneration arguments from Theorem 4
and Figure 1 of Ivan Kaygorodov and Yury Volkov, *Degenerations of noncommutative Heisenberg
algebras*, Communications in Algebra (2023) (`arXiv:2406.07557v1`). It proves pencil congruence
covariance, **ND3** ($\mathfrak{H}_{09}^1 \not\to \mathfrak{H}_{05}^{\lambda \neq 1},
\mathfrak{H}_{04}$) including the symmetric-part rank obstruction at $\lambda = 0$, and the
$\mathfrak{H}_{07}$ Borel obstructions ($\mathfrak{H}_{07} \not\to \mathfrak{H}_{05}^{\lambda \neq
1}, \mathfrak{H}_{04}$). Every theorem is proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_07557.isCongruent_pencilMat`: matrix congruence covariance of the
  quadratic pencil $M^T - \xi M$.
* `Papers.arxiv_2406_07557.exists_gl_matH09_one_mem_nd3Set`,
  `Papers.arxiv_2406_07557.not_congruenceDegeneratesTo_h09_one_h05`,
  `Papers.arxiv_2406_07557.not_congruenceDegeneratesTo_h09_one_h04`: Borel proof of **ND3**
  via $3 \times 3$ block extraction, pencil divisibility by $(1 - X)^2$, and symmetric-part rank at
  $\lambda = 0$.
* `Papers.arxiv_2406_07557.exists_gl_matH07_mem_h07BorelSet`,
  `Papers.arxiv_2406_07557.not_congruenceDegeneratesTo_h07_h05`,
  `Papers.arxiv_2406_07557.not_congruenceDegeneratesTo_h07_h05_neg_one`,
  `Papers.arxiv_2406_07557.not_congruenceDegeneratesTo_h07_h04`: Borel obstructions separating
  $\mathfrak{H}_{07}$ from $\mathfrak{H}_{05}^{\lambda \neq 1}$ and $\mathfrak{H}_{04}$.

## Source correspondence

* `main.tex`, lines 517–633 (Figure 1 non-edges) and
  lines 926–933 (**ND3** in the proof of Theorem 4).
-/

@[expose] public section

namespace Papers.arxiv_2406_07557

open AlgebraVariety
open scoped Matrix

/-! ### Matrix Congruence Covariance for Pencils -/

section PencilCongruence

/-- Matrix congruence $M \mapsto P M P^T$ induces congruence on every pencil $M^T - \xi M$. -/
theorem isCongruent_pencilMat (ξ : ℂ) {M N : Matrix (Fin 4) (Fin 4) ℂ}
    (h : Matrix.IsCongruent M N) : Matrix.IsCongruent (Mᵀ - ξ • M) (Nᵀ - ξ • N) := by
  rcases h with ⟨P, rfl⟩
  refine ⟨P, ?_⟩
  calc P.val * (Mᵀ - ξ • M) * P.valᵀ
      = P.val * Mᵀ * P.valᵀ - P.val * (ξ • M) * P.valᵀ := by rw [Matrix.mul_sub, Matrix.sub_mul]
    _ = (P.val * M * P.valᵀ)ᵀ - ξ • (P.val * M * P.valᵀ) := by
      simp [Matrix.transpose_mul, Matrix.mul_assoc]

end PencilCongruence

/-! ### ND3 (`h09 1` $\not\to$ `h05 (lam ≠ 1), h04`) and `h07` Borel Obstructions -/

section ND3AndH07

private lemma rank_le_two_of_border3_zero_det_eq_zero {A : Matrix (Fin 4) (Fin 4) ℂ}
    (hA3 : ∀ j : Fin 4, A 3 j = 0 ∧ A j 3 = 0)
    (hdet : (A.submatrix Fin.castSucc Fin.castSucc).det = 0) : A.rank ≤ 2 := by
  refine Matrix.rank_le_iff_forall_det_submatrix_eq_zero.mpr fun r c ↦ ?_
  by_cases hr3 : ∃ a : Fin 3, r a = 3
  · rcases hr3 with ⟨a, ha⟩
    exact Matrix.det_eq_zero_of_row_eq_zero a fun k ↦ by simpa [ha] using (hA3 (c k)).1
  · by_cases hc3 : ∃ b : Fin 3, c b = 3
    · rcases hc3 with ⟨b, hb⟩
      exact Matrix.det_eq_zero_of_column_eq_zero b fun k ↦ by simpa [hb] using (hA3 (r k)).2
    · push Not at hr3 hc3
      let r' : Fin 3 → Fin 3 := fun a ↦
        ⟨(r a).1, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (r a).2) (Fin.val_ne_of_ne (hr3 a))⟩
      let c' : Fin 3 → Fin 3 := fun b ↦
        ⟨(c b).1, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (c b).2) (Fin.val_ne_of_ne (hc3 b))⟩
      have hr_inj : Function.Injective r' := fun a₁ a₂ h ↦ by
        have hv : (r a₁).1 = (r a₂).1 := by simpa [r'] using Fin.ext_iff.mp h
        exact r.injective (Fin.ext hv)
      have hc_inj : Function.Injective c' := fun b₁ b₂ h ↦ by
        have hv : (c b₁).1 = (c b₂).1 := by simpa [c'] using Fin.ext_iff.mp h
        exact c.injective (Fin.ext hv)
      let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective r' (Finite.injective_iff_bijective.mp hr_inj)
      let τ : Equiv.Perm (Fin 3) := Equiv.ofBijective c' (Finite.injective_iff_bijective.mp hc_inj)
      have hsub : A.submatrix r c =
          ((A.submatrix Fin.castSucc Fin.castSucc).submatrix id τ).submatrix σ id := by
        ext a b; rfl
      rw [hsub, Matrix.det_permute, ← Matrix.det_transpose, Matrix.transpose_submatrix,
        Matrix.det_permute, Matrix.det_transpose, hdet, mul_zero, mul_zero]

private lemma border3_zero_submatrix3_det_ne_zero {M N : Matrix (Fin 4) (Fin 4) ℂ}
    (hcong : Matrix.IsCongruent M N) (hMrank : M.rank = 3)
    (hM3 : ∀ j : Fin 4, M 3 j = 0 ∧ M j 3 = 0)
    (hN3 : ∀ j : Fin 4, N 3 j = 0 ∧ N j 3 = 0) :
    ∃ c : ℂ, c ≠ 0 ∧
      matrixPencilPoly (N.submatrix Fin.castSucc Fin.castSucc) =
        Polynomial.C c * matrixPencilPoly (M.submatrix Fin.castSucc Fin.castSucc) := by
  rcases hcong with ⟨Q, rfl⟩
  let M₃ := M.submatrix Fin.castSucc Fin.castSucc
  let Q₃ := Q.val.submatrix Fin.castSucc Fin.castSucc
  let N₃ := (Q.val * M * Q.valᵀ).submatrix Fin.castSucc Fin.castSucc
  have hQ3 : Q₃ * M₃ * Q₃ᵀ = N₃ := by
    ext i j
    simp only [M₃, Q₃, N₃, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_four, Fin.sum_univ_three, Fin.isValue, Fin.castSucc_zero, Fin.castSucc_one,
      show (2 : Fin 3).castSucc = 2 from rfl, (hM3 0).1, (hM3 1).1, (hM3 2).1, (hM3 3).1,
      (hM3 0).2, (hM3 1).2, (hM3 2).2]
    ring
  have hNrank : (Q.val * M * Q.valᵀ).rank = 3 :=
    (isCongruent_rank_eq ⟨Q, rfl⟩).symm.trans hMrank
  have hdetN3 : N₃.det ≠ 0 := fun h0 ↦ by
    have hle := rank_le_two_of_border3_zero_det_eq_zero hN3 h0
    omega
  have hdetQ3 : Q₃.det ≠ 0 := fun hq ↦ by
    have hmul : N₃.det = Q₃.det * M₃.det * Q₃.det := by
      rw [← hQ3, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    rw [hq, zero_mul, zero_mul] at hmul
    exact hdetN3 hmul
  refine ⟨Q₃.det ^ 2, pow_ne_zero 2 hdetQ3, ?_⟩
  change matrixPencilPoly N₃ = _
  rw [← hQ3, matrixPencilPoly_congr]

private lemma dvd_pencilPoly_of_block3_nd3 {W : Matrix (Fin 4) (Fin 4) ℂ}
    (h22 : W 2 2 = 0) (h21 : W 2 1 = W 1 2) (h20 : W 2 0 = W 0 2) :
    (1 - Polynomial.X) ^ 2 ∣ matrixPencilPoly (W.submatrix Fin.castSucc Fin.castSucc) := by
  let W₃ := W.submatrix Fin.castSucc Fin.castSucc
  have hpoly : matrixPencilPoly W₃ = (1 - Polynomial.X) ^ 2 *
      (Polynomial.C (W 0 2) *
          ((Polynomial.C (W 0 1) - Polynomial.X * Polynomial.C (W 1 0)) * Polynomial.C (W 1 2) -
            (1 - Polynomial.X) * Polynomial.C (W 1 1) * Polynomial.C (W 0 2)) -
        Polynomial.C (W 1 2) *
          ((1 - Polynomial.X) * Polynomial.C (W 0 0) * Polynomial.C (W 1 2) -
            (Polynomial.C (W 1 0) - Polynomial.X * Polynomial.C (W 0 1)) *
              Polynomial.C (W 0 2))) := by
    rw [matrixPencilPoly_def, Matrix.det_fin_three]
    simp only [W₃, Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.transpose_apply,
      Matrix.submatrix_apply, smul_eq_mul, Fin.isValue, Fin.castSucc_zero, Fin.castSucc_one,
      show (2 : Fin 3).castSucc = 2 from rfl, h22, h21, h20, map_zero]
    ring
  exact ⟨_, hpoly⟩

private lemma det_add_transpose_of_block3_nd3 {W : Matrix (Fin 4) (Fin 4) ℂ}
    (h22 : W 2 2 = 0) (h21 : W 2 1 = W 1 2) (h20 : W 2 0 = W 0 2) :
    ((Wᵀ - (-1 : ℂ) • W).submatrix Fin.castSucc Fin.castSucc).det =
      8 * (W.submatrix Fin.castSucc Fin.castSucc).det := by
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.transpose_apply,
    Matrix.smul_apply, smul_eq_mul, Fin.isValue, Fin.castSucc_zero, Fin.castSucc_one,
    show (2 : Fin 3).castSucc = 2 from rfl, h22, h21, h20]
  ring

private lemma eval_one_eq_zero_of_one_sub_X_sq_dvd {c : ℂ} (hc : c ≠ 0) {p : Polynomial ℂ}
    (hdvd : (1 - Polynomial.X) ^ 2 ∣ Polynomial.C c * ((1 - Polynomial.X) * p)) :
    p.eval 1 = 0 := by
  rcases hdvd with ⟨q, hq⟩
  have hnz : (1 - Polynomial.X : Polynomial ℂ) ≠ 0 := fun h0 ↦ by
    have hv := congrArg (Polynomial.eval 0) h0
    simp at hv
  have hcancel : Polynomial.C c * p = (1 - Polynomial.X) * q :=
    mul_left_cancel₀ hnz (by linear_combination hq)
  have hev := congrArg (Polynomial.eval 1) hcancel
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_X, sub_self, zero_mul] at hev
  exact (mul_eq_zero.mp hev).resolve_left hc

private lemma dvd_matH05_submatrix3_absurd {lam : ℂ} (hlam : lam ≠ 1) {c : ℂ} (hc : c ≠ 0)
    (hdvd : (1 - Polynomial.X) ^ 2 ∣
      Polynomial.C c * matrixPencilPoly ((matH05 lam).submatrix Fin.castSucc Fin.castSucc)) :
    False := by
  have hpoly : matrixPencilPoly ((matH05 lam).submatrix Fin.castSucc Fin.castSucc) =
      -(1 - Polynomial.X) * pencilQuadFactor lam := by
    rw [matrixPencilPoly_def, Matrix.det_fin_three, pencilQuadFactor_def]
    simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.transpose_apply,
      Matrix.submatrix_apply, smul_eq_mul, Fin.isValue, Fin.castSucc_zero, Fin.castSucc_one,
      show (2 : Fin 3).castSucc = 2 from rfl, matH05_apply, Fin.reduceEq, and_self, and_false,
      false_and, or_true, or_false, ↓reduceIte, map_zero, map_one]
    ring
  rw [hpoly] at hdvd
  have heq : Polynomial.C (-c) * ((1 - Polynomial.X) * pencilQuadFactor lam) =
      Polynomial.C c * (-(1 - Polynomial.X) * pencilQuadFactor lam) := by
    rw [map_neg]; ring
  have hev := eval_one_eq_zero_of_one_sub_X_sq_dvd (neg_ne_zero.mpr hc) (heq ▸ hdvd)
  rw [eval_pencilQuadFactor] at hev
  rcases mul_eq_zero.mp hev with h1 | h2
  · exact hlam (by linear_combination -h1)
  · exact hlam (by linear_combination h2)

private lemma dvd_matH04_submatrix3_absurd {c : ℂ} (hc : c ≠ 0)
    (hdvd : (1 - Polynomial.X) ^ 2 ∣
      Polynomial.C c * matrixPencilPoly (matH04.submatrix Fin.castSucc Fin.castSucc)) :
    False := by
  have hpoly : matrixPencilPoly (matH04.submatrix Fin.castSucc Fin.castSucc) =
      (1 - Polynomial.X) * (1 + Polynomial.X) ^ 2 := by
    rw [matrixPencilPoly_def, Matrix.det_fin_three]
    simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.transpose_apply,
      Matrix.submatrix_apply, smul_eq_mul, Fin.isValue, Fin.castSucc_zero, Fin.castSucc_one,
      show (2 : Fin 3).castSucc = 2 from rfl, matH04_apply, Fin.reduceEq, and_self, and_false,
      false_and, or_true, or_false, ↓reduceIte, map_zero, map_one, map_neg]
    ring
  rw [hpoly] at hdvd
  have hev := eval_one_eq_zero_of_one_sub_X_sq_dvd hc hdvd
  norm_num at hev

private lemma exists_nd3_block3_of_congruenceDegeneratesTo {M₁ M₂ : Matrix (Fin 4) (Fin 4) ℂ}
    {R : Set (AlgStruct ℂ 5)} (hR : IsZariskiClosed R)
    (hB : ∀ b ∈ lowerBorelGL ℂ 5, ∀ c ∈ R, conjAction b c ∈ R) (hsub : R ⊆ nd3Set)
    (hM₁ : ∃ P : GL (Fin 4) ℂ, heisenbergStructOfMatrix (P.val * M₁ * P.valᵀ) ∈ R)
    (hMrank : M₂.rank ≤ 3) (hdeg : Matrix.CongruenceDegeneratesTo M₁ M₂) :
    ∃ W : Matrix (Fin 4) (Fin 4) ℂ,
      Matrix.IsCongruent M₂ W ∧ (∀ j : Fin 4, W 3 j = 0 ∧ W j 3 = 0) ∧
        W 2 2 = 0 ∧ W 2 1 = W 1 2 ∧ W 2 0 = W 0 2 := by
  rcases hM₁ with ⟨P, hP⟩
  have hdeg_alg := (degeneratesTo_heisenbergStructOfMatrix_iff M₁ M₂).mpr hdeg
  have hc₁ : ∃ g : GL (Fin 5) ℂ, conjAction g (heisenbergStructOfMatrix M₁) ∈ R :=
    ⟨embedTopLeftGL (transposeGL P)⁻¹, by rwa [conjAction_embedTopLeftGL_transpose_inv]⟩
  rcases hc₁ with ⟨g₁, hg₁⟩
  obtain ⟨c₂, hc₂, hiso⟩ := exists_isomorphic_mem_of_degeneratesTo_of_lowerBorelStable
    hR hB ⟨conjAction g₁ (heisenbergStructOfMatrix M₁), hg₁, g₁, rfl⟩ hdeg_alg
  let N : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j ↦ c₂ (i.castSucc, j.castSucc, 4)
  have hc₂_nd3 : c₂ ∈ nd3Set := hsub hc₂
  have hc₂_eq : c₂ = heisenbergStructOfMatrix N :=
    algStruct_eq_heisenbergStruct_of_vanish
      (mem_pencilPairSet_iff.mp (mem_nd3Set_iff.mp hc₂_nd3).1).1
  rw [hc₂_eq] at hc₂_nd3 hiso
  obtain hcong := (isomorphic_heisenbergStructOfMatrix_iff M₂ N).mp hiso
  rcases mem_nd3Set_iff.mp hc₂_nd3 with ⟨hpair, h20⟩
  rcases mem_pencilPairSet_iff.mp hpair with ⟨-, h13, h22, h23, h31, h32, h33, h30, h21⟩
  change N 1 3 = 0 at h13; change N 2 2 = 0 at h22; change N 2 3 = 0 at h23
  change N 3 1 = 0 at h31; change N 3 2 = 0 at h32; change N 3 3 = 0 at h33
  change N 3 0 = 1 * N 0 3 at h30; change N 2 1 = 1 * N 1 2 at h21
  change N 2 0 = N 0 2 at h20
  rw [one_mul] at h30 h21
  by_cases h03 : N 0 3 = 0
  · refine ⟨N, hcong, fun j ↦ by fin_cases j <;> simp [h30, h31, h32, h33, h03, h13, h23],
      h22, h21, h20⟩
  · have hNrank : N.rank ≤ 3 := (isCongruent_rank_eq hcong).symm ▸ hMrank
    have hdetN : N.det = 0 := by
      by_contra hdnz
      have := rank_eq_four_of_det_ne_zero hdnz
      omega
    have hdet_eq : N.det = (N 0 3 * N 1 2) ^ 2 := by
      rw [borel_det_fin_four, h13, h22, h23, h31, h32, h33, h30, h21]; ring
    have h12 : N 1 2 = 0 :=
      (mul_eq_zero.mp (sq_eq_zero_iff.mp (hdet_eq.symm.trans hdetN))).resolve_left h03
    rw [h12] at h21
    let r : ℂ := -(N 0 2 / N 0 3)
    let E : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 | 1, 1 => 1 | 2, 2 => 1 | 2, 3 => r | 3, 3 => 1 | _, _ => 0
    have hE0 : ∀ j : Fin 4, E 0 j = if j = 0 then 1 else 0 := fun j ↦ by fin_cases j <;> rfl
    have hE1 : ∀ j : Fin 4, E 1 j = if j = 1 then 1 else 0 := fun j ↦ by fin_cases j <;> rfl
    have hE2 : ∀ j : Fin 4, E 2 j = if j = 2 then 1 else if j = 3 then r else 0 := fun j ↦ by
      fin_cases j <;> rfl
    have hE3 : ∀ j : Fin 4, E 3 j = if j = 3 then 1 else 0 := fun j ↦ by fin_cases j <;> rfl
    have hdetE : E.det ≠ 0 := by
      rw [borel_det_fin_four]
      simp [hE0, hE1, hE2, hE3]
    let E_gl : GL (Fin 4) ℂ := Matrix.nonsingInvUnit E (isUnit_iff_ne_zero.mpr hdetE)
    let S : GL (Fin 4) ℂ := borelPermGL (Equiv.swap 2 3) * E_gl
    let W : Matrix (Fin 4) (Fin 4) ℂ := S.val * N * S.valᵀ
    have hcongW : Matrix.IsCongruent M₂ W := by
      rcases hcong with ⟨Q, hQ⟩
      refine ⟨S * Q, ?_⟩
      change (S.val * Q.val) * M₂ * (S.val * Q.val)ᵀ = S.val * N * S.valᵀ
      rw [← hQ, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    have hW_entry (i j : Fin 4) :
        W i j = (E * N * Eᵀ) (Equiv.swap 2 3 i) (Equiv.swap 2 3 j) := by
      have hmul : (borelPermGL (Equiv.swap 2 3)).val * E * N *
          ((borelPermGL (Equiv.swap 2 3)).val * E)ᵀ =
          (borelPermGL (Equiv.swap 2 3)).val * (E * N * Eᵀ) *
            (borelPermGL (Equiv.swap 2 3)).valᵀ := by
        rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      change ((borelPermGL (Equiv.swap 2 3)).val * E * N *
        ((borelPermGL (Equiv.swap 2 3)).val * E)ᵀ) i j = _
      rw [hmul, borelPermGL_conj_apply]
    have hr0 : N 0 2 + r * N 0 3 = 0 := by dsimp [r]; field_simp [h03]; ring
    have hr0' : N 0 2 + N 0 3 * r = 0 := by rw [mul_comm]; exact hr0
    have hsw : Equiv.swap (2 : Fin 4) 3 0 = 0 ∧ Equiv.swap (2 : Fin 4) 3 1 = 1 ∧
        Equiv.swap (2 : Fin 4) 3 2 = 3 ∧ Equiv.swap (2 : Fin 4) 3 3 = 2 := by decide
    have hW3 : ∀ j : Fin 4, W 3 j = 0 ∧ W j 3 = 0 := fun j ↦ by
      rw [hW_entry, hW_entry, hsw.2.2.2]
      fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_four, hE0, hE2, hsw.1, h20, h30, hr0, hr0']
      · simp [Matrix.mul_apply, Fin.sum_univ_four, hE1, hE2, hsw.2.1, h12, h13, h21, h31]
      · simp [Matrix.mul_apply, Fin.sum_univ_four, hE2, hE3, hsw.2.2.1, h23, h32, h33]
      · simp [Matrix.mul_apply, Fin.sum_univ_four, hE2, hsw.2.2.2, h22, h23, h32, h33]
    have hW22 : W 2 2 = 0 := by
      rw [hW_entry, hsw.2.2.1]
      simp [Matrix.mul_apply, hE3, h33]
    have hW21 : W 2 1 = W 1 2 := by
      rw [hW_entry, hW_entry, hsw.2.2.1, hsw.2.1]
      simp [Matrix.mul_apply, hE1, hE3, h13, h31]
    have hW20 : W 2 0 = W 0 2 := by
      rw [hW_entry, hW_entry, hsw.2.2.1, hsw.1]
      simp [Matrix.mul_apply, hE0, hE3, h30]
    exact ⟨W, hcongW, hW3, hW22, hW21, hW20⟩

private lemma not_congruenceDegeneratesTo_of_borel_nd3_rank3 {M₁ M₂ : Matrix (Fin 4) (Fin 4) ℂ}
    {R : Set (AlgStruct ℂ 5)} (hR : IsZariskiClosed R)
    (hB : ∀ b ∈ lowerBorelGL ℂ 5, ∀ c ∈ R, conjAction b c ∈ R) (hsub : R ⊆ nd3Set)
    (hM₁ : ∃ P : GL (Fin 4) ℂ, heisenbergStructOfMatrix (P.val * M₁ * P.valᵀ) ∈ R)
    (hMrank : M₂.rank = 3) (hM3 : ∀ j : Fin 4, M₂ 3 j = 0 ∧ M₂ j 3 = 0)
    (hdvd_absurd : ∀ c : ℂ, c ≠ 0 →
      ¬ ((1 - Polynomial.X) ^ 2 ∣
          Polynomial.C c * matrixPencilPoly (M₂.submatrix Fin.castSucc Fin.castSucc))) :
    ¬ Matrix.CongruenceDegeneratesTo M₁ M₂ := by
  intro hdeg
  obtain ⟨W, hcong, hW3, h22, h21, h20⟩ :=
    exists_nd3_block3_of_congruenceDegeneratesTo hR hB hsub hM₁ hMrank.le hdeg
  obtain ⟨c, hc, hpoly⟩ := border3_zero_submatrix3_det_ne_zero hcong hMrank hM3 hW3
  exact hdvd_absurd c hc (hpoly ▸ dvd_pencilPoly_of_block3_nd3 h22 h21 h20)

private lemma not_congruenceDegeneratesTo_of_borel_nd3_matH05_zero {M₁ : Matrix (Fin 4) (Fin 4) ℂ}
    {R : Set (AlgStruct ℂ 5)} (hR : IsZariskiClosed R)
    (hB : ∀ b ∈ lowerBorelGL ℂ 5, ∀ c ∈ R, conjAction b c ∈ R) (hsub : R ⊆ nd3Set)
    (hM₁ : ∃ P : GL (Fin 4) ℂ, heisenbergStructOfMatrix (P.val * M₁ * P.valᵀ) ∈ R) :
    ¬ Matrix.CongruenceDegeneratesTo M₁ (matH05 0) := by
  intro hdeg
  obtain ⟨W, hcong, hW3, h22, h21, h20⟩ := exists_nd3_block3_of_congruenceDegeneratesTo hR hB hsub
    hM₁ (by rw [rank_matH05_zero]; norm_num) hdeg
  have hWrank : W.rank = 2 := (isCongruent_rank_eq hcong).symm.trans rank_matH05_zero
  have hdetW3 : (W.submatrix Fin.castSucc Fin.castSucc).det = 0 := by
    by_contra hdnz
    have hsub3 : (W.submatrix ![0, 1, 2] ![0, 1, 2]).det ≠ 0 := by
      have heq : W.submatrix ![0, 1, 2] ![0, 1, 2] = W.submatrix Fin.castSucc Fin.castSucc := by
        ext i j; fin_cases i <;> fin_cases j <;> rfl
      rwa [heq]
    have h3 := three_le_rank_of_minor 0 1 2 0 1 2 hsub3
    omega
  have hdetA3 : ((Wᵀ - (-1 : ℂ) • W).submatrix Fin.castSucc Fin.castSucc).det = 0 := by
    rw [det_add_transpose_of_block3_nd3 h22 h21 h20, hdetW3, mul_zero]
  have hA3 : ∀ j : Fin 4, (Wᵀ - (-1 : ℂ) • W) 3 j = 0 ∧ (Wᵀ - (-1 : ℂ) • W) j 3 = 0 :=
    fun j ↦ by simp [(hW3 j).1, (hW3 j).2]
  have hle : (Wᵀ - (-1 : ℂ) • W).rank ≤ 2 :=
    rank_le_two_of_border3_zero_det_eq_zero hA3 hdetA3
  have hrk3 : (Wᵀ - (-1 : ℂ) • W).rank = 3 :=
    (isCongruent_rank_eq (isCongruent_pencilMat (-1) hcong)).symm.trans
      (pencilMat_rank_neg_one_h05_of_ne (by norm_num))
  omega

private lemma not_congruenceDegeneratesTo_nd3_h05 {M₁ : Matrix (Fin 4) (Fin 4) ℂ}
    {R : Set (AlgStruct ℂ 5)} (hR : IsZariskiClosed R)
    (hB : ∀ b ∈ lowerBorelGL ℂ 5, ∀ c ∈ R, conjAction b c ∈ R) (hsub : R ⊆ nd3Set)
    (hM₁ : ∃ P : GL (Fin 4) ℂ, heisenbergStructOfMatrix (P.val * M₁ * P.valᵀ) ∈ R)
    {lam : ℂ} (hlam : lam ≠ 1) : ¬ Matrix.CongruenceDegeneratesTo M₁ (matH05 lam) := by
  by_cases h0 : lam = 0
  · subst h0; exact not_congruenceDegeneratesTo_of_borel_nd3_matH05_zero hR hB hsub hM₁
  · exact not_congruenceDegeneratesTo_of_borel_nd3_rank3 hR hB hsub hM₁
      (rank_matH05_of_ne h0) (fun j ↦ by fin_cases j <;> simp)
      (fun _ hc ↦ dvd_matH05_submatrix3_absurd hlam hc)

private lemma heisenbergStructOfMatrix_entry (M : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 4) :
    heisenbergStructOfMatrix M (i.castSucc, j.castSucc, 4) = M i j := by
  change heisenbergStructOfMatrix M (i.castSucc, j.castSucc, Fin.last 4) = M i j
  rw [heisenbergStructOfMatrix_castSucc_castSucc_last]

private lemma mem_pencilPairSet_of_perm (σ : Equiv.Perm (Fin 4)) {M : Matrix (Fin 4) (Fin 4) ℂ}
    (h13 : M (σ 1) (σ 3) = 0) (h22 : M (σ 2) (σ 2) = 0) (h23 : M (σ 2) (σ 3) = 0)
    (h31 : M (σ 3) (σ 1) = 0) (h32 : M (σ 3) (σ 2) = 0) (h33 : M (σ 3) (σ 3) = 0)
    (h30 : M (σ 3) (σ 0) = M (σ 0) (σ 3)) (h21 : M (σ 2) (σ 1) = M (σ 1) (σ 2)) :
    heisenbergStructOfMatrix ((borelPermGL σ).val * M * (borelPermGL σ).valᵀ) ∈
      pencilPairSet 1 1 := by
  have hc (i j : Fin 4) :
      heisenbergStructOfMatrix ((borelPermGL σ).val * M * (borelPermGL σ).valᵀ)
        (i.castSucc, j.castSucc, 4) = M (σ i) (σ j) :=
    (heisenbergStructOfMatrix_entry _ i j).trans (borelPermGL_conj_apply σ M i j)
  exact mem_pencilPairSet_iff.mpr ⟨heisenberg_vanish _, (hc 1 3).trans h13, (hc 2 2).trans h22,
    (hc 2 3).trans h23, (hc 3 1).trans h31, (hc 3 2).trans h32, (hc 3 3).trans h33,
    (hc 3 0).trans (by rw [one_mul]; exact h30.trans (hc 0 3).symm),
    (hc 2 1).trans (by rw [one_mul]; exact h21.trans (hc 1 2).symm)⟩

/-- Congruence witness for $\mathfrak{H}_{09}^1$ inside `nd3Set` via basis
$e_2, e_3, e_1, e_4, e_5$. -/
theorem exists_gl_matH09_one_mem_nd3Set :
    ∃ P : GL (Fin 4) ℂ, heisenbergStructOfMatrix (P.val * matH09 1 * P.valᵀ) ∈ nd3Set := by
  let σ : Equiv.Perm (Fin 4) :=
    ⟨![1, 2, 0, 3], ![2, 0, 1, 3], fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
  have hσ : σ 0 = 1 ∧ σ 1 = 2 ∧ σ 2 = 0 ∧ σ 3 = 3 := by decide
  have hc (i j : Fin 4) :
      heisenbergStructOfMatrix ((borelPermGL σ).val * matH09 1 * (borelPermGL σ).valᵀ)
        (i.castSucc, j.castSucc, 4) = matH09 1 (σ i) (σ j) :=
    (heisenbergStructOfMatrix_entry _ i j).trans (borelPermGL_conj_apply σ (matH09 1) i j)
  have h20 : heisenbergStructOfMatrix ((borelPermGL σ).val * matH09 1 * (borelPermGL σ).valᵀ)
      (2, 0, 4) =
      heisenbergStructOfMatrix ((borelPermGL σ).val * matH09 1 * (borelPermGL σ).valᵀ)
        (0, 2, 4) :=
    (hc 2 0).trans (by
      have hv : matH09 1 (σ 2) (σ 0) = matH09 1 (σ 0) (σ 2) := by simp [hσ.1, hσ.2.2.1]
      exact hv.trans (hc 0 2).symm)
  refine ⟨borelPermGL σ, mem_nd3Set_iff.mpr
    ⟨mem_pencilPairSet_of_perm σ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, h20⟩⟩ <;>
    simp [hσ.1, hσ.2.1, hσ.2.2.1, hσ.2.2.2]

/-- **ND3**: $\mathfrak{H}_{09}^1 \not\to \mathfrak{H}_{05}^\lambda$ for $\lambda \neq 1$. -/
theorem not_congruenceDegeneratesTo_h09_one_h05 {lam : ℂ} (hlam : lam ≠ 1) :
    ¬ Matrix.CongruenceDegeneratesTo (matH09 1) (matH05 lam) :=
  not_congruenceDegeneratesTo_nd3_h05 isZariskiClosed_nd3Set lowerBorelStable_nd3Set
    (fun _ h ↦ h) exists_gl_matH09_one_mem_nd3Set hlam

/-- **ND3 ($\mathfrak{H}_{04}$ target)**: $\mathfrak{H}_{09}^1 \not\to \mathfrak{H}_{04}$. -/
theorem not_congruenceDegeneratesTo_h09_one_h04 :
    ¬ Matrix.CongruenceDegeneratesTo (matH09 1) matH04 :=
  not_congruenceDegeneratesTo_of_borel_nd3_rank3 isZariskiClosed_nd3Set lowerBorelStable_nd3Set
    (fun _ h ↦ h) exists_gl_matH09_one_mem_nd3Set rank_matH04
    (fun j ↦ by fin_cases j <;> simp) (fun _ hc ↦ dvd_matH04_submatrix3_absurd hc)

/-- Congruence witness for $\mathfrak{H}_{07}$ inside `h07BorelSet` via basis
$e_3, e_2, e_1, e_4, e_5$. -/
theorem exists_gl_matH07_mem_h07BorelSet :
    ∃ P : GL (Fin 4) ℂ, heisenbergStructOfMatrix (P.val * matH07 * P.valᵀ) ∈ h07BorelSet := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2
  have hσ : σ 0 = 2 ∧ σ 1 = 1 ∧ σ 2 = 0 ∧ σ 3 = 3 := by decide
  have hc (i j : Fin 4) :
      heisenbergStructOfMatrix ((borelPermGL σ).val * matH07 * (borelPermGL σ).valᵀ)
        (i.castSucc, j.castSucc, 4) = matH07 (σ i) (σ j) :=
    (heisenbergStructOfMatrix_entry _ i j).trans (borelPermGL_conj_apply σ matH07 i j)
  have h20 : heisenbergStructOfMatrix ((borelPermGL σ).val * matH07 * (borelPermGL σ).valᵀ)
      (2, 0, 4) =
      heisenbergStructOfMatrix ((borelPermGL σ).val * matH07 * (borelPermGL σ).valᵀ)
        (0, 2, 4) :=
    (hc 2 0).trans (by
      have hv : matH07 (σ 2) (σ 0) = matH07 (σ 0) (σ 2) := by simp [hσ.1, hσ.2.2.1]
      exact hv.trans (hc 0 2).symm)
  have h03 : heisenbergStructOfMatrix ((borelPermGL σ).val * matH07 * (borelPermGL σ).valᵀ)
      (0, 3, 4) = 0 := (hc 0 3).trans (by simp [hσ.1, hσ.2.2.2])
  have h12 : heisenbergStructOfMatrix ((borelPermGL σ).val * matH07 * (borelPermGL σ).valᵀ)
      (1, 2, 4) = 0 := (hc 1 2).trans (by simp [hσ.2.1, hσ.2.2.1])
  refine ⟨borelPermGL σ, mem_h07BorelSet_iff.mpr
    ⟨mem_nd3Set_iff.mpr ⟨mem_pencilPairSet_of_perm σ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, h20⟩,
      h03, h12⟩⟩ <;>
    simp [hσ.1, hσ.2.1, hσ.2.2.1, hσ.2.2.2]

/-- $\mathfrak{H}_{07} \not\to \mathfrak{H}_{05}^\lambda$ for $\lambda \neq 1$. -/
theorem not_congruenceDegeneratesTo_h07_h05 {lam : ℂ} (hlam : lam ≠ 1) :
    ¬ Matrix.CongruenceDegeneratesTo matH07 (matH05 lam) :=
  not_congruenceDegeneratesTo_nd3_h05 isZariskiClosed_h07BorelSet lowerBorelStable_h07BorelSet
    (fun _ h ↦ h.1) exists_gl_matH07_mem_h07BorelSet hlam

/-- $\mathfrak{H}_{07} \not\to \mathfrak{H}_{05}^{-1}$. -/
theorem not_congruenceDegeneratesTo_h07_h05_neg_one :
    ¬ Matrix.CongruenceDegeneratesTo matH07 (matH05 (-1)) :=
  not_congruenceDegeneratesTo_h07_h05 (by norm_num)

/-- $\mathfrak{H}_{07} \not\to \mathfrak{H}_{04}$. -/
theorem not_congruenceDegeneratesTo_h07_h04 :
    ¬ Matrix.CongruenceDegeneratesTo matH07 matH04 :=
  not_congruenceDegeneratesTo_of_borel_nd3_rank3 isZariskiClosed_h07BorelSet
    lowerBorelStable_h07BorelSet (fun _ h ↦ h.1) exists_gl_matH07_mem_h07BorelSet
    rank_matH04 (fun j ↦ by fin_cases j <;> simp) (fun _ hc ↦ dvd_matH04_submatrix3_absurd hc)

end ND3AndH07

end Papers.arxiv_2406_07557
