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

public import Papers.arxiv_2406_07557.BlockNonDegenerations
public import Papers.arxiv_2406_07557.BorelNonDegenerations
public import Papers.arxiv_2406_07557.MatrixRanks
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Papers.arxiv_2406_07557.Invariants

/-!
# Twisted-Center, Rank, and Symmetry Non-Degenerations for Five-Dimensional Heisenberg Algebras

This module completes the non-degeneration side of Theorem 4 and Figure 1 of Ivan Kaygorodov and
Yury Volkov, *Degenerations of noncommutative Heisenberg algebras*, Communications in Algebra
(2023) (`arXiv:2406.07557v1`), publicly re-exporting `BorelNonDegenerations`,
`BlockNonDegenerations`, and `MatrixRanks`. It provides rank-$4$ Borel exclusions for
$\mathfrak{H}_{09}^\tau$, $\mathfrak{H}_{12}$, and $\mathfrak{H}_{14}^\tau$, general
$\xi$-twisted center, rank, commutativity, and anticommutativity criteria, the remaining primary
rows (**ND5**–**ND8**, **ND10**), and all spectral-parameter $Z_{\lambda_1}$ obstructions. Every
theorem is proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_07557.exists_gl_matH11_mem_pencilPairSet`,
  `Papers.arxiv_2406_07557.not_congruenceDegeneratesTo_of_pencilPair_matH12`,
  `Papers.arxiv_2406_07557.not_congruenceDegeneratesTo_of_pencilPair_matH14`,
  `Papers.arxiv_2406_07557.not_congruenceDegeneratesTo_of_pencilPair_matH09`: rank-$4$ Borel
  exclusions for $\mathfrak{H}_{12}$, $\mathfrak{H}_{14}^\tau$, and $\mathfrak{H}_{09}^\tau$.
* `Papers.arxiv_2406_07557.not_degeneratesTo_of_pencilMat_rank_lt`,
  `Papers.arxiv_2406_07557.not_congruenceDegeneratesTo_of_pencilMat_rank_lt`,
  `Papers.arxiv_2406_07557.not_degeneratesTo_of_rank_lt`,
  `Papers.arxiv_2406_07557.not_congruenceDegeneratesTo_of_rank_lt`,
  `Papers.arxiv_2406_07557.comm_heisenbergStructOfMatrix_iff`,
  `Papers.arxiv_2406_07557.anticomm_heisenbergStructOfMatrix_iff`,
  `Papers.arxiv_2406_07557.not_degeneratesTo_of_comm`,
  `Papers.arxiv_2406_07557.not_congruenceDegeneratesTo_of_comm`,
  `Papers.arxiv_2406_07557.not_degeneratesTo_of_anticomm`,
  `Papers.arxiv_2406_07557.not_congruenceDegeneratesTo_of_anticomm`: twisted-center, rank,
  symmetry, and antisymmetry obstructions.
* `Papers.arxiv_2406_07557.not_degeneratesTo_h12_h05`,
  `Papers.arxiv_2406_07557.not_degeneratesTo_h13_neg_one_right_h05`,
  `Papers.arxiv_2406_07557.not_degeneratesTo_h13_neg_one_neg_one_h01`,
  `Papers.arxiv_2406_07557.not_degeneratesTo_h13_one_one_h03`,
  `Papers.arxiv_2406_07557.not_degeneratesTo_h13_diag_h05`,
  `Papers.arxiv_2406_07557.not_degeneratesTo_h13_one_one_h05`,
  `Papers.arxiv_2406_07557.not_degeneratesTo_h14_neg_one_h03`: primary rows **ND5**–**ND8**
  and **ND10** (plus $\mathfrak{H}_{13}^{\lambda;\lambda} \not\to \mathfrak{H}_{04},
  \mathfrak{H}_{07}$ and $\mathfrak{H}_{05}^1 \not\to \mathfrak{H}_{05}^{\lambda \neq 1}$).
* `Papers.arxiv_2406_07557.not_degeneratesTo_h03_h03_neg_one`,
  `Papers.arxiv_2406_07557.not_degeneratesTo_h03_h03_of_ne`,
  `Papers.arxiv_2406_07557.not_degeneratesTo_h05_h05_of_ne`,
  `Papers.arxiv_2406_07557.not_degeneratesTo_h09_h09_one`,
  `Papers.arxiv_2406_07557.not_degeneratesTo_h13_diag_h13_one_one`,
  `Papers.arxiv_2406_07557.not_degeneratesTo_h13_diag_h13_neg_one_neg_one`,
  `Papers.arxiv_2406_07557.not_degeneratesTo_h13_neg_one_right_h13_neg_one_neg_one`,
  `Papers.arxiv_2406_07557.not_degeneratesTo_h14_h14_neg_one`: spectral-parameter $Z_{\lambda_1}$
  non-degenerations for Figure 1.

## Source correspondence

* `main.tex`, lines 517–633 (Figure 1 non-edges) and
  lines 944–956, 966–969 (**ND5**–**ND8**, **ND10** in Theorem 4).
-/

@[expose] public section

namespace Papers.arxiv_2406_07557

open AlgebraVariety
open scoped Matrix

/-! ### Rank-4 Borel Exclusions from `pencilPairSet` Witnesses -/

section RankFourBorelExclusions

/-- Congruence witness for $\mathfrak{H}_{11}$ inside `pencilPairSet 1 1`. -/
theorem exists_gl_matH11_mem_pencilPairSet :
    ∃ P : GL (Fin 4) ℂ,
      heisenbergStructOfMatrix (P.val * matH11 * P.valᵀ) ∈ pencilPairSet 1 1 := by
  let P_fix : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j ↦ match i, j with
    | 0, 3 => 1 | 1, 0 => 1 | 2, 0 => 1 | 2, 2 => 1 | 3, 1 => 1 | _, _ => 0
  have hdet : P_fix.det ≠ 0 := by rw [borel_det_fin_four]; simp [P_fix]
  let Q : GL (Fin 4) ℂ := Matrix.nonsingInvUnit P_fix (isUnit_iff_ne_zero.mpr hdet)
  have hc (i j : Fin 4) :
      heisenbergStructOfMatrix (Q.val * matH11 * Q.valᵀ) (i.castSucc, j.castSucc, 4) =
        (P_fix * matH11 * P_fixᵀ) i j := by
    change heisenbergStructOfMatrix (P_fix * matH11 * P_fixᵀ)
      (i.castSucc, j.castSucc, Fin.last 4) = _
    rw [heisenbergStructOfMatrix_castSucc_castSucc_last]
  refine ⟨Q, mem_pencilPairSet_iff.mpr ⟨heisenberg_vanish _,
    (hc 1 3).trans ?_, (hc 2 2).trans ?_, (hc 2 3).trans ?_,
    (hc 3 1).trans ?_, (hc 3 2).trans ?_, (hc 3 3).trans ?_,
    (hc 3 0).trans (by
      rw [one_mul]
      have hv : (P_fix * matH11 * P_fixᵀ) 3 0 = (P_fix * matH11 * P_fixᵀ) 0 3 := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
          Matrix.of_apply, P_fix, matH11_apply]; norm_num
      exact hv.trans (hc 0 3).symm),
    (hc 2 1).trans (by
      rw [one_mul]
      have hv : (P_fix * matH11 * P_fixᵀ) 2 1 = (P_fix * matH11 * P_fixᵀ) 1 2 := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
          Matrix.of_apply, P_fix, matH11_apply]; norm_num
      exact hv.trans (hc 1 2).symm)⟩⟩ <;>
    (simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
      Matrix.of_apply, P_fix, matH11_apply]; norm_num)

/-- Borel exclusion for rank-$4$ target $\mathfrak{H}_{12}$ from any `pencilPairSet α β` witness. -/
theorem not_congruenceDegeneratesTo_of_pencilPair_matH12 {α β : ℂ}
    (hα : inClosedUnitHalfDisk α) (hβ : inClosedUnitHalfDisk β)
    {M₁ : Matrix (Fin 4) (Fin 4) ℂ}
    (hM₁ : ∃ P : GL (Fin 4) ℂ,
      heisenbergStructOfMatrix (P.val * M₁ * P.valᵀ) ∈ pencilPairSet α β)
    (hne : α ≠ -1 ∨ β ≠ -1) : ¬ Matrix.CongruenceDegeneratesTo M₁ matH12 := fun hdeg ↦ by
  rcases eq_pair_of_congruenceDegeneratesTo_of_pencilPair hα hβ hM₁
      inClosedUnitHalfDisk_neg_one inClosedUnitHalfDisk_neg_one matrixPencilPoly_matH12 hdeg with
    ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hne.elim (fun ha ↦ ha h1.symm) (fun hb ↦ hb h2.symm)
  · exact hne.elim (fun ha ↦ ha h2.symm) (fun hb ↦ hb h1.symm)

/-- Borel exclusion for rank-$4$ target $\mathfrak{H}_{14}^\tau$ from any `pencilPairSet α β`
witness. -/
theorem not_congruenceDegeneratesTo_of_pencilPair_matH14 {α β tau : ℂ}
    (hα : inClosedUnitHalfDisk α) (hβ : inClosedUnitHalfDisk β)
    {M₁ : Matrix (Fin 4) (Fin 4) ℂ}
    (hM₁ : ∃ P : GL (Fin 4) ℂ,
      heisenbergStructOfMatrix (P.val * M₁ * P.valᵀ) ∈ pencilPairSet α β)
    (htau : inClosedUnitHalfDisk tau)
    (hne : ¬ ((tau = α ∧ (-1 : ℂ) = β) ∨ (tau = β ∧ (-1 : ℂ) = α))) :
    ¬ Matrix.CongruenceDegeneratesTo M₁ (matH14 tau) := fun hdeg ↦
  hne (eq_pair_of_congruenceDegeneratesTo_of_pencilPair hα hβ hM₁
    htau inClosedUnitHalfDisk_neg_one (matrixPencilPoly_matH14 tau) hdeg)

/-- Borel exclusion for rank-$4$ target $\mathfrak{H}_{09}^\tau$ from any `pencilPairSet α β`
witness. -/
theorem not_congruenceDegeneratesTo_of_pencilPair_matH09 {α β tau : ℂ}
    (hα : inClosedUnitHalfDisk α) (hβ : inClosedUnitHalfDisk β)
    {M₁ : Matrix (Fin 4) (Fin 4) ℂ}
    (hM₁ : ∃ P : GL (Fin 4) ℂ,
      heisenbergStructOfMatrix (P.val * M₁ * P.valᵀ) ∈ pencilPairSet α β)
    (htau : inClosedUnitHalfDisk tau) (hne : α ≠ tau ∨ β ≠ tau) :
    ¬ Matrix.CongruenceDegeneratesTo M₁ (matH09 tau) := fun hdeg ↦ by
  have hpoly : matrixPencilPoly (matH09 tau) = pencilQuadFactor tau * pencilQuadFactor tau := by
    rw [matrixPencilPoly_matH09, sq]
  rcases eq_pair_of_congruenceDegeneratesTo_of_pencilPair hα hβ hM₁ htau htau hpoly hdeg with
    ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hne.elim (fun ha ↦ ha h1.symm) (fun hb ↦ hb h2.symm)
  · exact hne.elim (fun ha ↦ ha h2.symm) (fun hb ↦ hb h1.symm)

end RankFourBorelExclusions

/-! ### Twisted-Center, Rank, Symmetry, and Antisymmetry Obstructions -/

section TwistedCenterAndSymmetry

/-- Upper semicontinuity of $\dim Z_\xi$: $\mathrm{rank}(M_1^T - \xi M_1) <
\mathrm{rank}(M_2^T - \xi M_2)$ obstructs degeneration $\mathfrak{H}(M_1) \to \mathfrak{H}(M_2)$.
-/
theorem not_degeneratesTo_of_pencilMat_rank_lt (ξ : ℂ) {M₁ M₂ : Matrix (Fin 4) (Fin 4) ℂ}
    (h : (M₁ᵀ - ξ • M₁).rank < (M₂ᵀ - ξ • M₂).rank) :
    ¬ DegeneratesTo (heisenbergStructOfMatrix M₁) (heisenbergStructOfMatrix M₂) := by
  intro hdeg
  have hle := finrank_twistedCenter_le_of_degeneratesTo ξ hdeg
  rw [finrank_twistedCenter_heisenbergStructOfMatrix,
    finrank_twistedCenter_heisenbergStructOfMatrix] at hle
  have hrk₁ : (M₁ᵀ - ξ • M₁).rank ≤ 4 := by
    simpa using (M₁ᵀ - ξ • M₁).rank_le_card_width
  have hrk₂ : (M₂ᵀ - ξ • M₂).rank ≤ 4 := by
    simpa using (M₂ᵀ - ξ • M₂).rank_le_card_width
  omega

/-- Matrix congruence obstruction from pencil ranks $\mathrm{rank}(M_1^T - \xi M_1) <
\mathrm{rank}(M_2^T - \xi M_2)$. -/
theorem not_congruenceDegeneratesTo_of_pencilMat_rank_lt (ξ : ℂ)
    {M₁ M₂ : Matrix (Fin 4) (Fin 4) ℂ}
    (h : (M₁ᵀ - ξ • M₁).rank < (M₂ᵀ - ξ • M₂).rank) :
    ¬ Matrix.CongruenceDegeneratesTo M₁ M₂ := fun hdeg ↦
  not_degeneratesTo_of_pencilMat_rank_lt ξ h
    ((degeneratesTo_heisenbergStructOfMatrix_iff M₁ M₂).mpr hdeg)

/-- Rank obstruction: $\mathrm{rank}(M_1) < \mathrm{rank}(M_2)$ forbids $\mathfrak{H}(M_1) \to
\mathfrak{H}(M_2)$. -/
theorem not_degeneratesTo_of_rank_lt {M₁ M₂ : Matrix (Fin 4) (Fin 4) ℂ} (h : M₁.rank < M₂.rank) :
    ¬ DegeneratesTo (heisenbergStructOfMatrix M₁) (heisenbergStructOfMatrix M₂) :=
  not_degeneratesTo_of_pencilMat_rank_lt 0 (by simpa [Matrix.rank_transpose] using h)

/-- Matrix rank obstruction: $\mathrm{rank}(M_1) < \mathrm{rank}(M_2)$ forbids congruence
degeneration $M_1 \to_{\mathrm{cong}} M_2$. -/
theorem not_congruenceDegeneratesTo_of_rank_lt {M₁ M₂ : Matrix (Fin 4) (Fin 4) ℂ}
    (h : M₁.rank < M₂.rank) : ¬ Matrix.CongruenceDegeneratesTo M₁ M₂ := fun hdeg ↦
  not_degeneratesTo_of_rank_lt h ((degeneratesTo_heisenbergStructOfMatrix_iff M₁ M₂).mpr hdeg)

/-- Commutativity of $\mathfrak{H}(M)$ holds if and only if $M^T = M$. -/
theorem comm_heisenbergStructOfMatrix_iff (M : Matrix (Fin 4) (Fin 4) ℂ) :
    (∀ x y : (heisenbergStructOfMatrix M).Alg, x * y = y * x) ↔ Mᵀ = M := by
  constructor
  · intro hcomm
    ext i j
    have hij := congrArg (fun z : (heisenbergStructOfMatrix M).Alg ↦ z.val (Fin.last 4))
      (hcomm ((heisenbergStructOfMatrix M).basisElem i.castSucc)
        ((heisenbergStructOfMatrix M).basisElem j.castSucc))
    simp only [LinearMap.BilinAlg.mul_val, AlgStruct.toBilinMap_apply, AlgStruct.basisElem_val,
      Pi.single_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      heisenbergStructOfMatrix_castSucc_castSucc_last] at hij
    exact hij.symm
  · intro hM x y
    ext k
    rw [heisenbergStructOfMatrix_mul_val, heisenbergStructOfMatrix_mul_val]
    split_ifs with hk
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      have hij : M i j = M j i := by simpa using congrFun (congrFun hM j) i
      rw [hij]; ring
    · rfl

/-- Anticommutativity of $\mathfrak{H}(M)$ holds if and only if $M^T = -M$. -/
theorem anticomm_heisenbergStructOfMatrix_iff (M : Matrix (Fin 4) (Fin 4) ℂ) :
    (∀ x y : (heisenbergStructOfMatrix M).Alg, x * y = -(y * x)) ↔ Mᵀ = -M := by
  constructor
  · intro hanti
    ext i j
    have hij := congrArg (fun z : (heisenbergStructOfMatrix M).Alg ↦ z.val (Fin.last 4))
      (hanti ((heisenbergStructOfMatrix M).basisElem i.castSucc)
        ((heisenbergStructOfMatrix M).basisElem j.castSucc))
    simp only [LinearMap.BilinAlg.neg_val, Pi.neg_apply, LinearMap.BilinAlg.mul_val,
      AlgStruct.toBilinMap_apply, AlgStruct.basisElem_val, Pi.single_apply, ite_mul, one_mul,
      zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      heisenbergStructOfMatrix_castSucc_castSucc_last] at hij
    rw [Matrix.transpose_apply, Matrix.neg_apply]
    linear_combination hij
  · intro hM x y
    ext k
    rw [LinearMap.BilinAlg.neg_val, Pi.neg_apply,
      heisenbergStructOfMatrix_mul_val, heisenbergStructOfMatrix_mul_val]
    split_ifs with hk
    · conv_lhs => rw [Finset.sum_comm]
      simp only [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      have hij : M i j = -M j i := by
        simpa [Matrix.transpose_apply, Matrix.neg_apply] using congrFun (congrFun hM j) i
      rw [hij]; ring
    · simp

/-- Symmetry obstruction: $M_1^T = M_1$ and $M_2^T \ne M_2$ forbid $\mathfrak{H}(M_1) \to
\mathfrak{H}(M_2)$. -/
theorem not_degeneratesTo_of_comm {M₁ M₂ : Matrix (Fin 4) (Fin 4) ℂ} (h₁ : M₁ᵀ = M₁)
    (h₂ : M₂ᵀ ≠ M₂) :
    ¬ DegeneratesTo (heisenbergStructOfMatrix M₁) (heisenbergStructOfMatrix M₂) := fun hdeg ↦
  h₂ ((comm_heisenbergStructOfMatrix_iff M₂).mp
    (hdeg.comm_of_comm ((comm_heisenbergStructOfMatrix_iff M₁).mpr h₁)))

/-- Symmetry obstruction on matrix congruence degenerations. -/
theorem not_congruenceDegeneratesTo_of_comm {M₁ M₂ : Matrix (Fin 4) (Fin 4) ℂ} (h₁ : M₁ᵀ = M₁)
    (h₂ : M₂ᵀ ≠ M₂) : ¬ Matrix.CongruenceDegeneratesTo M₁ M₂ := fun hdeg ↦
  not_degeneratesTo_of_comm h₁ h₂ ((degeneratesTo_heisenbergStructOfMatrix_iff M₁ M₂).mpr hdeg)

/-- Antisymmetry obstruction: $M_1^T = -M_1$ and $M_2^T \ne -M_2$ forbid $\mathfrak{H}(M_1) \to
\mathfrak{H}(M_2)$. -/
theorem not_degeneratesTo_of_anticomm {M₁ M₂ : Matrix (Fin 4) (Fin 4) ℂ} (h₁ : M₁ᵀ = -M₁)
    (h₂ : M₂ᵀ ≠ -M₂) :
    ¬ DegeneratesTo (heisenbergStructOfMatrix M₁) (heisenbergStructOfMatrix M₂) := fun hdeg ↦
  h₂ ((anticomm_heisenbergStructOfMatrix_iff M₂).mp
    (hdeg.anticomm_of_anticomm ((anticomm_heisenbergStructOfMatrix_iff M₁).mpr h₁)))

/-- Antisymmetry obstruction on matrix congruence degenerations. -/
theorem not_congruenceDegeneratesTo_of_anticomm {M₁ M₂ : Matrix (Fin 4) (Fin 4) ℂ} (h₁ : M₁ᵀ = -M₁)
    (h₂ : M₂ᵀ ≠ -M₂) : ¬ Matrix.CongruenceDegeneratesTo M₁ M₂ := fun hdeg ↦
  not_degeneratesTo_of_anticomm h₁ h₂
    ((degeneratesTo_heisenbergStructOfMatrix_iff M₁ M₂).mpr hdeg)

end TwistedCenterAndSymmetry

/-! ### Primary Rows ND5–ND8, ND10, and All Spectral-Parameter Obstructions -/

section PrimaryAndSpectralNonDegenerations

private lemma matH13_one_one_symm : (matH13 1 1)ᵀ = matH13 1 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma matH13_neg_one_neg_one_anticomm : (matH13 (-1) (-1))ᵀ = -(matH13 (-1) (-1)) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- **ND5 (first source)**: $\mathfrak{H}_{12} \not\to \mathfrak{H}_{05}^\lambda$ for
$\lambda \neq -1$ via $Z_{-1}$. -/
theorem not_degeneratesTo_h12_h05 {lam : ℂ} (hlam : lam ≠ -1) :
    ¬ DegeneratesTo (heisenbergStructOfMatrix matH12)
      (heisenbergStructOfMatrix (matH05 lam)) :=
  not_degeneratesTo_of_pencilMat_rank_lt (-1) (by
    rw [pencilMat_rank_neg_one_h12, pencilMat_rank_neg_one_h05_of_ne hlam]; norm_num)

/-- **ND5 (second source)**: $\mathfrak{H}_{13}^{\lambda;-1} \not\to \mathfrak{H}_{05}^\mu$ for
$\mu \neq -1$ via $Z_{-1}$. -/
theorem not_degeneratesTo_h13_neg_one_right_h05 {lam mu : ℂ} (hmu : mu ≠ -1) :
    ¬ DegeneratesTo (heisenbergStructOfMatrix (matH13 lam (-1)))
      (heisenbergStructOfMatrix (matH05 mu)) :=
  not_degeneratesTo_of_pencilMat_rank_lt (-1) (by
    calc ((matH13 lam (-1))ᵀ - (-1 : ℂ) • matH13 lam (-1)).rank
        ≤ 2 := pencilMat_rank_neg_one_h13_le_two
      _ < ((matH05 mu)ᵀ - (-1 : ℂ) • matH05 mu).rank := by
        rw [pencilMat_rank_neg_one_h05_of_ne hmu]; norm_num)

/-- **ND6**: $\mathfrak{H}_{13}^{-1;-1} \not\to \mathfrak{H}_{01}$ by antisymmetry. -/
theorem not_degeneratesTo_h13_neg_one_neg_one_h01 :
    ¬ DegeneratesTo (heisenbergStructOfMatrix (matH13 (-1) (-1)))
      (heisenbergStructOfMatrix matH01) :=
  not_degeneratesTo_of_anticomm matH13_neg_one_neg_one_anticomm fun h ↦ by
    have h00 : (1 : ℂ) = -1 := by simpa using congrFun (congrFun h 0) 0
    norm_num at h00

/-- **ND7**: $\mathfrak{H}_{13}^{1;1} \not\to \mathfrak{H}_{03}^\lambda$ for $\lambda \neq 1$
by symmetry. -/
theorem not_degeneratesTo_h13_one_one_h03 {lam : ℂ} (hlam : lam ≠ 1) :
    ¬ DegeneratesTo (heisenbergStructOfMatrix (matH13 1 1))
      (heisenbergStructOfMatrix (matH03 lam)) :=
  not_degeneratesTo_of_comm matH13_one_one_symm fun h ↦ hlam (by
    simpa using congrFun (congrFun h 0) 1)

/-- **ND8**: $\mathfrak{H}_{13}^{\lambda;\lambda} \not\to \mathfrak{H}_{05}^\mu$ for
$\lambda \neq 1$ and $\mu \neq \lambda$ via $Z_\lambda$. -/
theorem not_degeneratesTo_h13_diag_h05 {lam mu : ℂ} (hlam : inClosedUnitHalfDisk lam)
    (hmu : inClosedUnitHalfDisk mu) (hone : lam ≠ 1) (hne : mu ≠ lam) :
    ¬ DegeneratesTo (heisenbergStructOfMatrix (matH13 lam lam))
      (heisenbergStructOfMatrix (matH05 mu)) :=
  not_degeneratesTo_of_pencilMat_rank_lt lam
    (lt_of_le_of_lt (pencilMat_rank_matH13_diag_self_le lam)
      (three_le_pencilMat_rank_matH05 hone hne
        (one_sub_mul_ne_zero_of_inClosedUnitHalfDisk hmu hlam hne.symm)))

/-- **ND8 ($\lambda = 1$)**: $\mathfrak{H}_{13}^{1;1} \not\to \mathfrak{H}_{05}^\mu$ for
$\mu \neq 1$ by symmetry. -/
theorem not_degeneratesTo_h13_one_one_h05 {mu : ℂ} (hmu : mu ≠ 1) :
    ¬ DegeneratesTo (heisenbergStructOfMatrix (matH13 1 1))
      (heisenbergStructOfMatrix (matH05 mu)) :=
  not_degeneratesTo_of_comm matH13_one_one_symm fun h ↦ hmu (by
    simpa using congrFun (congrFun h 1) 2)

/-- **ND10**: $\mathfrak{H}_{14}^{-1} \not\to \mathfrak{H}_{03}^\lambda$ for $\lambda \neq -1$
via $Z_{-1}$. -/
theorem not_degeneratesTo_h14_neg_one_h03 {lam : ℂ} (hlam : lam ≠ -1) :
    ¬ DegeneratesTo (heisenbergStructOfMatrix (matH14 (-1)))
      (heisenbergStructOfMatrix (matH03 lam)) :=
  not_degeneratesTo_of_pencilMat_rank_lt (-1) (by
    rw [pencilMat_rank_neg_one_h14_neg_one, pencilMat_rank_neg_one_h03_of_ne hlam]; norm_num)

/-- $\mathfrak{H}_{13}^{\lambda;\lambda} \not\to \mathfrak{H}_{04}$ for $\lambda \neq -1$. -/
theorem not_degeneratesTo_h13_diag_h04 {lam : ℂ} (hneg : lam ≠ -1) :
    ¬ DegeneratesTo (heisenbergStructOfMatrix (matH13 lam lam))
      (heisenbergStructOfMatrix matH04) := by
  by_cases hone : lam = 1
  · subst hone
    refine not_degeneratesTo_of_comm matH13_one_one_symm fun h ↦ ?_
    have h12 : (1 : ℂ) = -1 := by simpa using congrFun (congrFun h 1) 2
    norm_num at h12
  · exact not_degeneratesTo_of_pencilMat_rank_lt lam
      (lt_of_le_of_lt (pencilMat_rank_matH13_diag_self_le lam)
        (three_le_pencilMat_rank_matH04 hone hneg))

/-- $\mathfrak{H}_{13}^{\lambda;\lambda} \not\to \mathfrak{H}_{07}$ for $\lambda \neq 1$. -/
theorem not_degeneratesTo_h13_diag_h07 {lam : ℂ} (hone : lam ≠ 1) :
    ¬ DegeneratesTo (heisenbergStructOfMatrix (matH13 lam lam))
      (heisenbergStructOfMatrix matH07) :=
  not_degeneratesTo_of_pencilMat_rank_lt lam
    (lt_of_le_of_lt (pencilMat_rank_matH13_diag_self_le lam) (three_le_pencilMat_rank_matH07 hone))

/-- $\mathfrak{H}_{05}^1 \not\to \mathfrak{H}_{05}^\lambda$ for $\lambda \neq 1$ by symmetry. -/
theorem not_degeneratesTo_h05_one_h05 {lam : ℂ} (hlam : lam ≠ 1) :
    ¬ DegeneratesTo (heisenbergStructOfMatrix (matH05 1))
      (heisenbergStructOfMatrix (matH05 lam)) :=
  not_degeneratesTo_of_comm
    (by ext i j; fin_cases i <;> fin_cases j <;> simp)
    (fun h ↦ hlam (by simpa using congrFun (congrFun h 1) 2))

/-- $\mathfrak{H}_{03}^\lambda \not\to \mathfrak{H}_{03}^{-1}$ for $\lambda \neq -1$ via
$Z_\lambda$. -/
theorem not_degeneratesTo_h03_h03_neg_one {lam : ℂ} (hlam : lam ≠ -1) :
    ¬ DegeneratesTo (heisenbergStructOfMatrix (matH03 lam))
      (heisenbergStructOfMatrix (matH03 (-1))) :=
  not_degeneratesTo_of_pencilMat_rank_lt lam
    (lt_of_le_of_lt (pencilMat_rank_matH03_self_le lam) (two_le_pencilMat_rank_matH03_neg_one hlam))

/-- $\mathfrak{H}_{03}^{\lambda_1} \not\to \mathfrak{H}_{03}^{\lambda_2}$ for distinct canonical
parameters via $Z_{\lambda_1}$. -/
theorem not_degeneratesTo_h03_h03_of_ne {lam₁ lam₂ : ℂ} (h1 : inClosedUnitHalfDisk lam₁)
    (h2 : inClosedUnitHalfDisk lam₂) (hne : lam₂ ≠ lam₁) :
    ¬ DegeneratesTo (heisenbergStructOfMatrix (matH03 lam₁))
      (heisenbergStructOfMatrix (matH03 lam₂)) :=
  not_degeneratesTo_of_pencilMat_rank_lt lam₁
    (lt_of_le_of_lt (pencilMat_rank_matH03_self_le lam₁)
      (two_le_pencilMat_rank_matH03
        (one_sub_mul_ne_zero_of_inClosedUnitHalfDisk h2 h1 hne.symm) hne))

/-- $\mathfrak{H}_{05}^{\lambda_1} \not\to \mathfrak{H}_{05}^{\lambda_2}$ for
$\lambda_1 \neq 1$ and $\lambda_2 \neq \lambda_1$ in $\mathbb{C}_{|\cdot|\le 1}$ via
$Z_{\lambda_1}$. -/
theorem not_degeneratesTo_h05_h05_of_ne {lam₁ lam₂ : ℂ} (h1 : inClosedUnitHalfDisk lam₁)
    (h2 : inClosedUnitHalfDisk lam₂) (hone : lam₁ ≠ 1) (hne : lam₂ ≠ lam₁) :
    ¬ DegeneratesTo (heisenbergStructOfMatrix (matH05 lam₁))
      (heisenbergStructOfMatrix (matH05 lam₂)) :=
  not_degeneratesTo_of_pencilMat_rank_lt lam₁
    (lt_of_le_of_lt (pencilMat_rank_matH05_self_le lam₁)
      (three_le_pencilMat_rank_matH05 hone hne
        (one_sub_mul_ne_zero_of_inClosedUnitHalfDisk h2 h1 hne.symm)))

/-- $\mathfrak{H}_{09}^\lambda \not\to \mathfrak{H}_{09}^1$ for $\lambda \neq 1$ via
$Z_\lambda$. -/
theorem not_degeneratesTo_h09_h09_one {lam : ℂ} (hone : lam ≠ 1) :
    ¬ DegeneratesTo (heisenbergStructOfMatrix (matH09 lam))
      (heisenbergStructOfMatrix (matH09 1)) :=
  not_degeneratesTo_of_pencilMat_rank_lt lam (by
    rw [pencilMat_rank_matH09_one hone]
    exact lt_of_le_of_lt (pencilMat_rank_matH09_self_le lam) (by norm_num))

/-- $\mathfrak{H}_{13}^{\lambda;\lambda} \not\to \mathfrak{H}_{13}^{1;1}$ for $\lambda \neq 1$
via $Z_\lambda$. -/
theorem not_degeneratesTo_h13_diag_h13_one_one {lam : ℂ} (hone : lam ≠ 1) :
    ¬ DegeneratesTo (heisenbergStructOfMatrix (matH13 lam lam))
      (heisenbergStructOfMatrix (matH13 1 1)) :=
  not_degeneratesTo_of_pencilMat_rank_lt lam (by
    rw [pencilMat_rank_matH13_one_one hone]
    exact lt_of_le_of_lt (pencilMat_rank_matH13_diag_self_le lam) (by norm_num))

/-- $\mathfrak{H}_{13}^{\lambda;\lambda} \not\to \mathfrak{H}_{13}^{-1;-1}$ for
$\lambda \neq -1$ via $Z_\lambda$. -/
theorem not_degeneratesTo_h13_diag_h13_neg_one_neg_one {lam : ℂ} (hneg : lam ≠ -1) :
    ¬ DegeneratesTo (heisenbergStructOfMatrix (matH13 lam lam))
      (heisenbergStructOfMatrix (matH13 (-1) (-1))) :=
  not_degeneratesTo_of_pencilMat_rank_lt lam (by
    rw [pencilMat_rank_matH13_neg_one_neg_one hneg]
    exact lt_of_le_of_lt (pencilMat_rank_matH13_diag_self_le lam) (by norm_num))

/-- $\mathfrak{H}_{13}^{\lambda;-1} \not\to \mathfrak{H}_{13}^{-1;-1}$ for $\lambda \neq -1$
via $Z_\lambda$. -/
theorem not_degeneratesTo_h13_neg_one_right_h13_neg_one_neg_one {lam : ℂ} (hneg : lam ≠ -1) :
    ¬ DegeneratesTo (heisenbergStructOfMatrix (matH13 lam (-1)))
      (heisenbergStructOfMatrix (matH13 (-1) (-1))) :=
  not_degeneratesTo_of_pencilMat_rank_lt lam (by
    rw [pencilMat_rank_matH13_neg_one_neg_one hneg]
    exact lt_of_le_of_lt (pencilMat_rank_matH13_left_self_le lam (-1)) (by norm_num))

/-- $\mathfrak{H}_{14}^\lambda \not\to \mathfrak{H}_{14}^{-1}$ for $\lambda \neq -1$ via
$Z_\lambda$. -/
theorem not_degeneratesTo_h14_h14_neg_one {lam : ℂ} (hneg : lam ≠ -1) :
    ¬ DegeneratesTo (heisenbergStructOfMatrix (matH14 lam))
      (heisenbergStructOfMatrix (matH14 (-1))) :=
  not_degeneratesTo_of_pencilMat_rank_lt lam (by
    rw [pencilMat_rank_matH14_neg_one hneg]
    exact lt_of_le_of_lt (pencilMat_rank_matH14_self_le lam) (by norm_num))

end PrimaryAndSpectralNonDegenerations

end Papers.arxiv_2406_07557
