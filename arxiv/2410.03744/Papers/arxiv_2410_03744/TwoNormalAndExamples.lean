module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Blaschke, "Coval description of the
   boundary of a numerical range and the secondary values of a matrix", arXiv:2410.03744 (v1),
   https://arxiv.org/abs/2410.03744. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03744.Defs
public import Papers.arxiv_2410_03744.ConjugateMatrix
public import Papers.arxiv_2410_03744.SecondaryValues
public import Papers.arxiv_2410_03744.FourByFourCases
public import Papers.arxiv_2410_03744.OpenProblems
public import Mathlib.Analysis.Real.Sqrt

import Papers.arxiv_2410_03744.ConjugateIdentities
import Papers.arxiv_2410_03744.SecondaryPolyFormula
import Papers.arxiv_2410_03744.MainCovalTheorem
import PaperLib.Analysis.Matrix.SchurTriangular
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FinCases

/-!
# 2-Normal Matrix Geometry, Referee Counterexample `b = 1/2`, and Example `A3_matrix`

Formalization of three complementary parts of Petr Blaschke's *Coval description of the boundary of
a numerical range and the secondary values of a matrix* (`arXiv:2410.03744v1`):

- **2-normal geometry (`covalnumrange3rev.tex`, L2127–2134)**:
  `isTwoNormal_forall_isConjugateMatrix`, `det_pedalMatrix_factor_of_isTwoNormal`,
  `det_pedalMatrix_eq_zero_of_isTwoNormal_line`, and
  `exists_line_through_eig_and_secondaryValue_det_zero_of_isTwoNormal`.
- **Counterexample at $b = 1/2$ (`covalnumrange3rev.tex`, L2161)**:
  `refereeGamma₂_half_eq`, `refereeGamma₂_half_neg`, `not_forall_refereeGamma₂_nonneg`, and
  `det_pedalMatrix_refereeMatrix_half` (see `README.md#formalization-notes`).
- **Example `A3_matrix` (`covalnumrange3rev.tex`, L1875–1892)**:
  `A3_eig`, `A3_normalityDepartureSq`, `nonNormalityTrace_{one,two,three}_A3_matrix`,
  `secondaryPoly_A3_matrix`, `A3_chiPlus`, `A3_chiMinus`, `A3_gamma2`, `A3_gamma2_pos`,
  `coval_A3_matrix`, `A3_innerlines4`, and `exists_A3_innerConicLine_through_eig`.

All results are proved using standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_03744

open Complex Matrix Polynomial

/-! ### General-$n$ 2-Normal Matrix Geometry (L2127–2134) -/

section TwoNormalGeometry

/-- For a 2-normal matrix `A`, the two-term determinant expansion holds for every conjugate matrix
`Abar` satisfying `IsConjugateMatrix A Abar`, with coefficient `(A.normalityDepartureSq : ℂ) / 4`.
-/
theorem isTwoNormal_forall_isConjugateMatrix {n : Type*} [Fintype n] [DecidableEq n]
    {A Abar : Matrix n n ℂ} (h2 : IsTwoNormal A) (hconj : IsConjugateMatrix A Abar)
    (p θ : ℝ) :
    (pedalMatrix p θ A).det =
      (A.charpoly.roots.map fun z ↦ (pedalCoord p θ z : ℂ)).prod -
        ((A.normalityDepartureSq : ℂ) / 4) *
          ((secondaryPoly A Abar).roots.map fun z ↦ (pedalCoord p θ z : ℂ)).prod := by
  obtain ⟨Abar₀, hconj₀, hdet⟩ := isTwoNormal_iff.mp h2
  rw [hdet p θ, nonNormalityTrace_indep hconj₀ hconj 1,
    nonNormalityTrace_one_eq_normalityDepartureSq hconj, secondaryPoly_indep hconj₀ hconj]

private lemma secondaryPoly_conjugateMatrix_ne_zero_of_not_isStarNormal
    {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} (hnot : ¬ IsStarNormal A) :
    secondaryPoly A (conjugateMatrix A) ≠ 0 := by
  have hn2 : 2 ≤ Fintype.card n := by
    by_contra hlt
    have hsub : Subsingleton n := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hnorm : IsStarNormal A := ⟨by
      ext i j
      simp only [Matrix.mul_apply, Matrix.star_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      cases Subsingleton.elim k i; cases Subsingleton.elim j i; ring⟩
    exact hnot hnorm
  intro hzero
  have hc := congrArg (fun q : Polynomial ℂ ↦ q.coeff (Fintype.card n - 2)) hzero
  rw [secondaryPoly_coeff_top hn2 (isConjugateMatrix_conjugateMatrix A), Polynomial.coeff_zero,
    Complex.ofReal_eq_zero, Matrix.normalityDepartureSq_eq_zero_iff_isStarNormal] at hc
  exact hnot hc

/-- **Eigenvalue / secondary-value annihilation**: for a 2-normal matrix `A`, if an eigenvalue
`lam` is also a secondary value of `A`, then `(pedalCoord p θ lam : ℂ)` factors out of
`(pedalMatrix p θ A).det`. -/
theorem det_pedalMatrix_factor_of_isTwoNormal {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (h2 : IsTwoNormal A) {lam : ℂ}
    (hlam : lam ∈ A.charpoly.roots) (hsec : IsSecondaryValue A lam) (p θ : ℝ) :
    (pedalMatrix p θ A).det =
      (pedalCoord p θ lam : ℂ) *
        (((A.charpoly.roots.erase lam).map fun z ↦ (pedalCoord p θ z : ℂ)).prod -
          ((A.normalityDepartureSq : ℂ) / 4) *
            (((secondaryPoly A (conjugateMatrix A)).roots.erase lam).map
              fun z ↦ (pedalCoord p θ z : ℂ)).prod) := by
  by_cases hnorm : IsStarNormal A
  · have hdep : A.normalityDepartureSq = 0 :=
      (Matrix.normalityDepartureSq_eq_zero_iff_isStarNormal A).mpr hnorm
    rw [det_pedalMatrix_eq_prod_of_isStarNormal hnorm p θ, hdep]
    conv_lhs => rw [← Multiset.cons_erase hlam, Multiset.map_cons, Multiset.prod_cons]
    simp
  · have hne : secondaryPoly A (conjugateMatrix A) ≠ 0 :=
      secondaryPoly_conjugateMatrix_ne_zero_of_not_isStarNormal hnorm
    have hlam_sec : lam ∈ (secondaryPoly A (conjugateMatrix A)).roots :=
      (Polynomial.mem_roots hne).mpr ((isSecondaryValue_eval_iff A lam).mp hsec)
    rw [isTwoNormal_forall_isConjugateMatrix h2 (isConjugateMatrix_conjugateMatrix A) p θ]
    conv_lhs =>
      rw [← Multiset.cons_erase hlam, Multiset.map_cons, Multiset.prod_cons,
        ← Multiset.cons_erase hlam_sec, Multiset.map_cons, Multiset.prod_cons]
    ring

/-- **Connecting-line determinant vanishing**: for a 2-normal matrix `A`, any line `(p, θ)`
passing through an eigenvalue `lam` and a secondary value `chi` satisfies
`(pedalMatrix p θ A).det = 0`. -/
theorem det_pedalMatrix_eq_zero_of_isTwoNormal_line {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (h2 : IsTwoNormal A) {lam chi : ℂ}
    (hlam : lam ∈ A.charpoly.roots) (hchi : IsSecondaryValue A chi)
    {p θ : ℝ} (hp1 : pedalCoord p θ lam = 0) (hp2 : pedalCoord p θ chi = 0) :
    (pedalMatrix p θ A).det = 0 := by
  by_cases hnorm : IsStarNormal A
  · rw [det_pedalMatrix_eq_prod_of_isStarNormal hnorm p θ]
    exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨lam, hlam, by simp [hp1]⟩)
  · have hne : secondaryPoly A (conjugateMatrix A) ≠ 0 :=
      secondaryPoly_conjugateMatrix_ne_zero_of_not_isStarNormal hnorm
    have hchi_sec : chi ∈ (secondaryPoly A (conjugateMatrix A)).roots :=
      (Polynomial.mem_roots hne).mpr ((isSecondaryValue_eval_iff A chi).mp hchi)
    have h1 : (A.charpoly.roots.map fun z ↦ (pedalCoord p θ z : ℂ)).prod = 0 :=
      Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨lam, hlam, by simp [hp1]⟩)
    have h2' : ((secondaryPoly A (conjugateMatrix A)).roots.map
        fun z ↦ (pedalCoord p θ z : ℂ)).prod = 0 :=
      Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨chi, hchi_sec, by simp [hp2]⟩)
    rw [isTwoNormal_forall_isConjugateMatrix h2 (isConjugateMatrix_conjugateMatrix A) p θ,
      h1, h2']
    ring

private lemma exists_line_through_two_points (z w : ℂ) :
    ∃ p θ : ℝ, pedalCoord p θ z = 0 ∧ pedalCoord p θ w = 0 := by
  let θ : ℝ := Complex.arg (w - z)
  let p : ℝ := Real.sin θ * z.re - Real.cos θ * z.im
  refine ⟨p, θ, ?_, ?_⟩
  · simp only [pedalCoord_def, p]; ring
  · have hdiff : pedalCoord p θ w =
        Real.cos θ * (w.im - z.im) - Real.sin θ * (w.re - z.re) := by
      simp only [pedalCoord_def, p]; ring
    rw [hdiff]
    by_cases hwz : w - z = 0
    · have hw : w = z := sub_eq_zero.mp hwz
      rw [hw]; ring
    · have hcos : Real.cos θ = (w - z).re / ‖w - z‖ := Complex.cos_arg hwz
      have hsin : Real.sin θ = (w - z).im / ‖w - z‖ := Complex.sin_arg (w - z)
      rw [hcos, hsin, Complex.sub_re, Complex.sub_im]
      ring

/-- For a 2-normal matrix `A`, any eigenvalue `lam` and secondary value `chi` are joined by a line
`(p, θ)` satisfying `pedalCoord p θ lam = 0`, `pedalCoord p θ chi = 0`, and
`(pedalMatrix p θ A).det = 0`. -/
theorem exists_line_through_eig_and_secondaryValue_det_zero_of_isTwoNormal
    {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (h2 : IsTwoNormal A) {lam chi : ℂ}
    (hlam : lam ∈ A.charpoly.roots) (hchi : IsSecondaryValue A chi) :
    ∃ p θ : ℝ,
      pedalCoord p θ lam = 0 ∧ pedalCoord p θ chi = 0 ∧ (pedalMatrix p θ A).det = 0 := by
  obtain ⟨p, θ, hp1, hp2⟩ := exists_line_through_two_points lam chi
  exact ⟨p, θ, hp1, hp2, det_pedalMatrix_eq_zero_of_isTwoNormal_line h2 hlam hchi hp1 hp2⟩

end TwoNormalGeometry

/-! ### Counterexample `refereeGamma₂ (1 / 2) = -7 / 144 < 0` (`covalnumrange3rev.tex`, L2161) -/

section RefereeHalfCounterexample

/-- Explicit evaluation $\gamma_2(1/2) = -7 / 144$ for the referee matrix $A(1/2)$. -/
theorem refereeGamma₂_half_eq : refereeGamma₂ (1 / 2) = -7 / 144 := by
  have hcond : ¬ (2 : ℝ) ≤ ((1 / 2 : ℂ).re) ^ 2 - ((1 / 2 : ℂ).im) ^ 2 := by norm_num
  have hnorm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real]
    norm_num
  rw [refereeGamma₂_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hcond), hnorm]
  norm_num

/-- Strict negativity $\gamma_2(1/2) < 0$. -/
theorem refereeGamma₂_half_neg : refereeGamma₂ (1 / 2) < 0 := by
  rw [refereeGamma₂_half_eq]; norm_num

/-- Disproof of the conjectured global nonnegativity $\gamma_2(b) \ge 0$ for `refereeMatrix`,
witnessed at $b = 1/2$. -/
theorem not_forall_refereeGamma₂_nonneg : ¬ ∀ b : ℂ, 0 ≤ refereeGamma₂ b :=
  fun h ↦ absurd (h (1 / 2)) (not_le_of_gt refereeGamma₂_half_neg)

/-- Specialization of `det_pedalMatrix_refereeMatrix` at $b = 1/2$. -/
theorem det_pedalMatrix_refereeMatrix_half (p θ : ℝ) :
    (pedalMatrix p θ (refereeMatrix (1 / 2))).det =
      (p : ℂ) ^ 4 - (9 / 8 : ℂ) *
          (pedalCoord p θ (refereeSecondaryRootPos (1 / 2)) : ℂ) *
          (pedalCoord p θ (refereeSecondaryRootNeg (1 / 2)) : ℂ) +
        (-7 / 144 : ℂ) / 16 := by
  have hnorm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real]; norm_num
  rw [det_pedalMatrix_refereeMatrix, refereeGamma₂_half_eq, hnorm]; norm_num

end RefereeHalfCounterexample

/-! ### Example `A3_matrix`: Secondary Values, $\gamma_2$, and Inner Conic Tangents (L1875–1892) -/

section ExampleA3InnerConic

/-- The four eigenvalues of `A3_matrix`. -/
def A3_eig : Fin 4 → ℂ :=
  ![-33 / 10 - (21 / 10) * Complex.I,
    17 / 15 - (89 / 30) * Complex.I,
    12 / 5 - (1 / 10) * Complex.I,
    16 / 5 + (13 / 5) * Complex.I]

/-- Definitional expansion of `A3_eig`. -/
theorem A3_eig_def :
    A3_eig =
      ![-33 / 10 - (21 / 10) * Complex.I,
        17 / 15 - (89 / 30) * Complex.I,
        12 / 5 - (1 / 10) * Complex.I,
        16 / 5 + (13 / 5) * Complex.I] := by rfl

/-- Evaluation of `A3_eig` at index `0`. -/
@[simp] theorem A3_eig_zero : A3_eig 0 = -33 / 10 - (21 / 10) * Complex.I := by rfl

/-- Evaluation of `A3_eig` at index `1`. -/
@[simp] theorem A3_eig_one : A3_eig 1 = 17 / 15 - (89 / 30) * Complex.I := by rfl

/-- Evaluation of `A3_eig` at index `2`. -/
@[simp] theorem A3_eig_two : A3_eig 2 = 12 / 5 - (1 / 10) * Complex.I := by rfl

/-- Evaluation of `A3_eig` at index `3`. -/
@[simp] theorem A3_eig_three : A3_eig 3 = 16 / 5 + (13 / 5) * Complex.I := by rfl

/-- Multiset of characteristic polynomial roots of `A3_matrix` expressed via `A3_eig`. -/
theorem A3_charpoly_roots_eq_map :
    A3_matrix.charpoly.roots = Finset.univ.val.map A3_eig := by
  rw [A3_charpoly_roots]
  simp [Fin.univ_succ, Multiset.insert_eq_cons]

/-- Squared departure from normality $t_1(A_3) = 18163 / 300$. -/
theorem A3_normalityDepartureSq : A3_matrix.normalityDepartureSq = 18163 / 300 := by
  have h1 : (1 : Matrix (Fin 4) (Fin 4) ℂ) ∈ unitaryGroup (Fin 4) ℂ := Submonoid.one_mem _
  have hsum := Matrix.normalityDepartureSq_eq_sum_strictUpper h1
    (by simpa using A3_matrix_isUpperTriangular)
  have hfilt : (Finset.univ.filter (fun p : Fin 4 × Fin 4 ↦ p.1 < p.2)) =
      {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by
    ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> decide
  have hsq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [hsum, show star (1 : Matrix (Fin 4) (Fin 4) ℂ) * A3_matrix * 1 = A3_matrix by simp,
    hfilt, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [hsq, A3_matrix_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  norm_num

private lemma A3_matrix_sq :
    A3_matrix ^ 2 =
      !![162 / 25 + (693 / 50) * Complex.I, -17903 / 900 - (1637 / 225) * Complex.I,
           2753 / 180 - (401 / 75) * Complex.I, 877 / 60 - (937 / 450) * Complex.I;
         0, -451 / 60 - (1513 / 225) * Complex.I,
           6089 / 450 + (1127 / 450) * Complex.I, 14639 / 900 + (661 / 225) * Complex.I;
         0, 0, 23 / 4 - (12 / 25) * Complex.I, 1913 / 100 - (33 / 4) * Complex.I;
         0, 0, 0, 87 / 25 + (416 / 25) * Complex.I] := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [A3_matrix_def, pow_two, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

private lemma A3_matrix_cube :
    A3_matrix ^ 3 =
      !![3861 / 500 - (29673 / 500) * Complex.I,
           3523 / 300 + (1866293 / 27000) * Complex.I,
           -201779 / 27000 - (430273 / 13500) * Complex.I,
           -135367 / 27000 - (63271 / 1350) * Complex.I;
         0, -384319 / 13500 + (396317 / 27000) * Complex.I,
           309697 / 9000 - (673891 / 27000) * Complex.I,
           1019651 / 13500 + (9449 / 1000) * Complex.I;
         0, 0, 1719 / 125 - (1727 / 1000) * Complex.I,
           94691 / 1000 + (7859 / 1000) * Complex.I;
         0, 0, 0, -4016 / 125 + (7787 / 125) * Complex.I] := by
  rw [pow_succ, A3_matrix_sq]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [A3_matrix_def, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

/-- Order-1 non-normality trace $t_1(A_3) = 18163 / 300$. -/
theorem nonNormalityTrace_one_A3_matrix {Abar : Matrix (Fin 4) (Fin 4) ℂ}
    (hconj : IsConjugateMatrix A3_matrix Abar) :
    nonNormalityTrace 1 A3_matrix Abar = 18163 / 300 := by
  rw [nonNormalityTrace_one_eq_normalityDepartureSq hconj, A3_normalityDepartureSq]
  norm_num

/-- Order-2 non-normality trace $t_2(A_3) = 460541/6750 - (510223/3000)i$. -/
theorem nonNormalityTrace_two_A3_matrix {Abar : Matrix (Fin 4) (Fin 4) ℂ}
    (hconj : IsConjugateMatrix A3_matrix Abar) :
    nonNormalityTrace 2 A3_matrix Abar = 460541 / 6750 - (510223 / 3000) * Complex.I := by
  rw [nonNormalityTrace_def, Matrix.mul_sub, Matrix.trace_sub,
    trace_pow_mul_isConjugateMatrix hconj, A3_matrix_sq, A3_charpoly_roots, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_four,
    Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
    Multiset.sum_singleton, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_fin_one, A3_matrix_def, one_div,
    Matrix.conjTranspose_apply, RCLike.star_def, Matrix.cons_val_one, Matrix.cons_val]
  apply Complex.ext <;>
    simp [map_div₀, map_neg, map_ofNat, pow_two] <;> norm_num

/-- Order-3 non-normality trace $t_3(A_3) = -132107/1620 + (302784227/810000)i$. -/
theorem nonNormalityTrace_three_A3_matrix {Abar : Matrix (Fin 4) (Fin 4) ℂ}
    (hconj : IsConjugateMatrix A3_matrix Abar) :
    nonNormalityTrace 3 A3_matrix Abar =
      -132107 / 1620 + (302784227 / 810000) * Complex.I := by
  rw [nonNormalityTrace_def, Matrix.mul_sub, Matrix.trace_sub,
    trace_pow_mul_isConjugateMatrix hconj, A3_matrix_cube, A3_charpoly_roots, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_four,
    Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
    Multiset.sum_singleton, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_fin_one, A3_matrix_def, one_div,
    Matrix.conjTranspose_apply, RCLike.star_def, Matrix.cons_val_one, Matrix.cons_val]
  apply Complex.ext <;>
    simp [map_div₀, map_neg, map_ofNat, pow_succ, pow_zero, one_mul] <;> norm_num

/-- Explicit secondary quadratic polynomial of `A3_matrix` for any conjugate matrix `Abar`. -/
theorem secondaryPoly_A3_matrix {Abar : Matrix (Fin 4) (Fin 4) ℂ}
    (hconj : IsConjugateMatrix A3_matrix Abar) :
    secondaryPoly A3_matrix Abar =
      Polynomial.C (18163 / 300) * Polynomial.X ^ 2 -
        Polynomial.C (3770203 / 27000 + (66059 / 4500) * Complex.I) * Polynomial.X +
        Polynomial.C (1016311 / 33750 - (2858429 / 27000) * Complex.I) := by
  have htr : A3_matrix.trace = 103 / 30 - (77 / 30) * Complex.I := by
    apply Complex.ext <;> simp [Matrix.trace, Fin.sum_univ_four, A3_matrix_def] <;> norm_num
  have he2 : elemSymm A3_matrix 2 = -449 / 300 - (1023 / 50) * Complex.I := by
    have hp := Matrix.charpoly_eq_prod_of_mem_unitaryGroup_isUpperTriangular
      (Submonoid.one_mem _ : (1 : Matrix (Fin 4) (Fin 4) ℂ) ∈ unitaryGroup (Fin 4) ℂ)
      (by simpa using A3_matrix_isUpperTriangular)
    have h1prod : star (1 : Matrix (Fin 4) (Fin 4) ℂ) * A3_matrix * 1 = A3_matrix := by simp
    rw [h1prod, Fin.prod_univ_four] at hp
    let a := A3_matrix 0 0; let b := A3_matrix 1 1
    let c := A3_matrix 2 2; let d := A3_matrix 3 3
    have hc : A3_matrix.charpoly =
        Polynomial.X ^ 4 - Polynomial.C (a + b + c + d) * Polynomial.X ^ 3 +
          Polynomial.C (a * b + a * c + a * d + b * c + b * d + c * d) * Polynomial.X ^ 2 -
          Polynomial.C (a * b * c + a * b * d + a * c * d + b * c * d) * Polynomial.X +
          Polynomial.C (a * b * c * d) := by
      rw [hp]; apply Polynomial.funext; intro x
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X, a, b, c, d]; ring
    rw [elemSymm_def, Fintype.card_fin, show (4 - 2 : ℕ) = 2 by rfl, hc]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    apply Complex.ext <;> simp [a, b, c, d, A3_matrix_def] <;> norm_num
  rw [secondaryPoly_fin_four_eq hconj, nonNormalityTrace_one_A3_matrix hconj,
    nonNormalityTrace_two_A3_matrix hconj, nonNormalityTrace_three_A3_matrix hconj, htr, he2]
  apply Polynomial.funext; intro x
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_pow]
  apply Complex.ext <;> simp <;> ring

/-- Principal square root of the scaled secondary discriminant $8741068240309 +
21679022613444 i$ of `A3_matrix`. -/
def A3_sqrtDisc : ℂ :=
  let R : ℝ := Real.sqrt 546386295455954997621956617
  (Real.sqrt ((R + 8741068240309) / 2) : ℂ) +
    (Real.sqrt ((R - 8741068240309) / 2) : ℂ) * Complex.I

/-- Definitional expansion of `A3_sqrtDisc`. -/
theorem A3_sqrtDisc_def :
    A3_sqrtDisc =
      (Real.sqrt ((Real.sqrt 546386295455954997621956617 + 8741068240309) / 2) : ℂ) +
        (Real.sqrt ((Real.sqrt 546386295455954997621956617 - 8741068240309) / 2) : ℂ) *
          Complex.I := by rfl

/-- Square of `A3_sqrtDisc` equals the scaled secondary discriminant of `A3_matrix`. -/
theorem A3_sqrtDisc_sq :
    A3_sqrtDisc ^ 2 = 8741068240309 + 21679022613444 * Complex.I := by
  set R : ℝ := Real.sqrt 546386295455954997621956617
  have hR_sq : R ^ 2 = 546386295455954997621956617 := Real.sq_sqrt (by norm_num)
  have hR_gt : (8741068240309 : ℝ) ≤ R := by
    nlinarith [Real.sqrt_nonneg 546386295455954997621956617]
  have hp_nn : 0 ≤ (R + 8741068240309) / 2 := by linarith
  have hm_nn : 0 ≤ (R - 8741068240309) / 2 := by linarith
  set u : ℝ := Real.sqrt ((R + 8741068240309) / 2)
  set v : ℝ := Real.sqrt ((R - 8741068240309) / 2)
  have hu2 : u ^ 2 = (R + 8741068240309) / 2 := Real.sq_sqrt hp_nn
  have hv2 : v ^ 2 = (R - 8741068240309) / 2 := Real.sq_sqrt hm_nn
  have huv_sq : (u * v) ^ 2 = 10839511306722 ^ 2 := by
    calc (u * v) ^ 2 = u ^ 2 * v ^ 2 := by ring
      _ = ((R + 8741068240309) / 2) * ((R - 8741068240309) / 2) := by rw [hu2, hv2]
      _ = (R ^ 2 - 8741068240309 ^ 2) / 4 := by ring
      _ = 10839511306722 ^ 2 := by rw [hR_sq]; norm_num
  have huv : u * v = 10839511306722 := by
    have hnn : 0 ≤ u * v := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith
  change ((u : ℂ) + (v : ℂ) * Complex.I) ^ 2 = _
  apply Complex.ext
  · simp [sq]; linarith
  · simp [sq, mul_comm v u, huv]; norm_num

/-- First secondary value $\chi_+$ of `A3_matrix`. -/
def A3_chiPlus : ℂ :=
  3770203 / 3269340 + (66059 / 544890) * Complex.I + A3_sqrtDisc / 3269340

/-- Definitional expansion of `A3_chiPlus`. -/
theorem A3_chiPlus_def :
    A3_chiPlus =
      3770203 / 3269340 + (66059 / 544890) * Complex.I + A3_sqrtDisc / 3269340 := by rfl

/-- Second secondary value $\chi_-$ of `A3_matrix`. -/
def A3_chiMinus : ℂ :=
  3770203 / 3269340 + (66059 / 544890) * Complex.I - A3_sqrtDisc / 3269340

/-- Definitional expansion of `A3_chiMinus`. -/
theorem A3_chiMinus_def :
    A3_chiMinus =
      3770203 / 3269340 + (66059 / 544890) * Complex.I - A3_sqrtDisc / 3269340 := by rfl

/-- Roots of the secondary polynomial of `A3_matrix` are `{A3_chiPlus, A3_chiMinus}`. -/
theorem secondaryPoly_A3_matrix_roots {Abar : Matrix (Fin 4) (Fin 4) ℂ}
    (hconj : IsConjugateMatrix A3_matrix Abar) :
    (secondaryPoly A3_matrix Abar).roots = {A3_chiPlus, A3_chiMinus} := by
  rw [secondaryPoly_A3_matrix hconj]
  have hfac :
      Polynomial.C (18163 / 300) * Polynomial.X ^ 2 -
          Polynomial.C (3770203 / 27000 + (66059 / 4500) * Complex.I) * Polynomial.X +
          Polynomial.C (1016311 / 33750 - (2858429 / 27000) * Complex.I) =
        Polynomial.C (18163 / 300) *
          ((Polynomial.X - Polynomial.C A3_chiPlus) *
            (Polynomial.X - Polynomial.C A3_chiMinus)) := by
    apply Polynomial.funext; intro x
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow]
    have hsum : A3_chiPlus + A3_chiMinus = 3770203 / 1634670 + (66059 / 272445) * Complex.I := by
      rw [A3_chiPlus_def, A3_chiMinus_def]; ring
    have hprod : A3_chiPlus * A3_chiMinus =
        2032622 / 4086675 - (2858429 / 1634670) * Complex.I := by
      rw [A3_chiPlus_def, A3_chiMinus_def]
      calc (3770203 / 3269340 + (66059 / 544890) * Complex.I + A3_sqrtDisc / 3269340) *
            (3770203 / 3269340 + (66059 / 544890) * Complex.I - A3_sqrtDisc / 3269340) =
          (3770203 / 3269340 + (66059 / 544890) * Complex.I) ^ 2 -
            A3_sqrtDisc ^ 2 / 3269340 ^ 2 := by ring
        _ = _ := by
          rw [A3_sqrtDisc_sq]
          apply Complex.ext <;> simp [sq] <;> norm_num
    rw [show (18163 / 300 : ℂ) * ((x - A3_chiPlus) * (x - A3_chiMinus)) =
        (18163 / 300) * (x ^ 2 - (A3_chiPlus + A3_chiMinus) * x + A3_chiPlus * A3_chiMinus) by
      ring, hsum, hprod]
    apply Complex.ext <;> simp <;> ring
  rw [hfac, Polynomial.roots_C_mul _ (by norm_num),
    Polynomial.roots_mul
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  simp [Multiset.insert_eq_cons]

/-- `A3_chiPlus` is a secondary value of `A3_matrix`. -/
theorem isSecondaryValue_A3_chiPlus : IsSecondaryValue A3_matrix A3_chiPlus := by
  rw [isSecondaryValue_eval_iff]
  have hm : A3_chiPlus ∈ (secondaryPoly A3_matrix (conjugateMatrix A3_matrix)).roots := by
    rw [secondaryPoly_A3_matrix_roots (isConjugateMatrix_conjugateMatrix A3_matrix)]; simp
  exact (Polynomial.isRoot_of_mem_roots hm).eq_zero

/-- `A3_chiMinus` is a secondary value of `A3_matrix`. -/
theorem isSecondaryValue_A3_chiMinus : IsSecondaryValue A3_matrix A3_chiMinus := by
  rw [isSecondaryValue_eval_iff]
  have hm : A3_chiMinus ∈ (secondaryPoly A3_matrix (conjugateMatrix A3_matrix)).roots := by
    rw [secondaryPoly_A3_matrix_roots (isConjugateMatrix_conjugateMatrix A3_matrix)]; simp
  exact (Polynomial.isRoot_of_mem_roots hm).eq_zero

/-- Exact degree-4 coval invariant $\gamma_2(A_3) \approx 169.696 > 0$. -/
def A3_gamma2 : ℝ :=
  (38354384597599 - Real.sqrt 546386295455954997621956617) / 88272180000

/-- Definitional expansion of `A3_gamma2`. -/
theorem A3_gamma2_def :
    A3_gamma2 = (38354384597599 - Real.sqrt 546386295455954997621956617) / 88272180000 := by
  rfl

/-- Strict positivity $\gamma_2(A_3) > 0$ (confirming the inner conic is an ellipse). -/
theorem A3_gamma2_pos : 0 < A3_gamma2 := by
  rw [A3_gamma2_def]
  have hlt : Real.sqrt 546386295455954997621956617 < 38354384597599 :=
    Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  linarith

private lemma det_fin_four_laplace (X : Matrix (Fin 4) (Fin 4) ℂ) :
    X.det =
      (X 0 0 * X 1 1 - X 0 1 * X 1 0) * (X 2 2 * X 3 3 - X 2 3 * X 3 2) -
      (X 0 0 * X 1 2 - X 0 2 * X 1 0) * (X 2 1 * X 3 3 - X 2 3 * X 3 1) +
      (X 0 0 * X 1 3 - X 0 3 * X 1 0) * (X 2 1 * X 3 2 - X 2 2 * X 3 1) +
      (X 0 1 * X 1 2 - X 0 2 * X 1 1) * (X 2 0 * X 3 3 - X 2 3 * X 3 0) -
      (X 0 1 * X 1 3 - X 0 3 * X 1 1) * (X 2 0 * X 3 2 - X 2 2 * X 3 0) +
      (X 0 2 * X 1 3 - X 0 3 * X 1 2) * (X 2 0 * X 3 1 - X 2 1 * X 3 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Fin.succAbove]
  ring

private def A3_scaledMat (c a b : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (60 * c : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) +
    (a : ℂ) • ((60 : ℂ) • imagPartMatrix A3_matrix) -
    (b : ℂ) • ((60 : ℂ) • realPartMatrix A3_matrix)

private lemma A3_scaledMat_u (c a b : ℝ) :
    let M := A3_scaledMat c a b
    M 0 0 * M 1 1 - M 0 1 * M 1 0 = ((9131 * a ^ 2 - 26676 * a * b -
      18240 * a * c - 26761 * b ^ 2 + 7800 * b * c + 3600 * c ^ 2 : ℝ) : ℂ) ∧
    M 0 0 * M 1 2 - M 0 2 * M 1 0 = ((-6492 * a ^ 2 + 20592 * a * b +
      4140 * a * c - 8688 * b ^ 2 - 3300 * b * c : ℝ) : ℂ) + ((-3689 * a ^ 2 - 2196 * a * b -
      3300 * a * c - 24281 * b ^ 2 - 4140 * b * c : ℝ) : ℂ) * Complex.I ∧
    M 0 0 * M 1 3 - M 0 3 * M 1 0 = ((9931 * a ^ 2 + 9054 * a * b +
      1140 * a * c + 4009 * b ^ 2 - 2520 * b * c : ℝ) : ℂ) + ((2407 * a ^ 2 - 5922 * a * b -
      2520 * a * c - 6647 * b ^ 2 - 1140 * b * c : ℝ) : ℂ) * Complex.I ∧
    M 0 1 * M 1 2 - M 0 2 * M 1 1 = ((3565 * a ^ 2 - 6038 * a * b -
      4620 * a * c + 6469 * b ^ 2 + 3240 * b * c : ℝ) : ℂ) + ((-10443 * a ^ 2 + 2904 * a * b +
      3240 * a * c - 4405 * b ^ 2 + 4620 * b * c : ℝ) : ℂ) * Complex.I ∧
    M 0 1 * M 1 3 - M 0 3 * M 1 1 = ((11996 * a ^ 2 + 20304 * a * b -
      5700 * a * c + 8654 * b ^ 2 - 3300 * b * c : ℝ) : ℂ) + ((11817 * a ^ 2 - 3342 * a * b -
      3300 * a * c - 8487 * b ^ 2 + 5700 * b * c : ℝ) : ℂ) * Complex.I ∧
    M 0 2 * M 1 3 - M 0 3 * M 1 2 = ((-10385 * a ^ 2 - 5660 * a * b +
      10385 * b ^ 2 : ℝ) : ℂ) + ((-2830 * a ^ 2 + 20770 * a * b +
      2830 * b ^ 2 : ℝ) : ℂ) * Complex.I := by
  intro M
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply Complex.ext <;> simp [M, A3_scaledMat, imagPartMatrix_def, realPartMatrix_def,
      A3_matrix_def, sq] <;> ring)

private lemma A3_scaledMat_m (c a b : ℝ) :
    let M := A3_scaledMat c a b
    M 2 0 * M 3 1 - M 2 1 * M 3 0 = ((-10385 * a ^ 2 - 5660 * a * b +
      10385 * b ^ 2 : ℝ) : ℂ) + ((2830 * a ^ 2 - 20770 * a * b -
      2830 * b ^ 2 : ℝ) : ℂ) * Complex.I ∧
    M 2 0 * M 3 2 - M 2 2 * M 3 0 = ((-8931 * a ^ 2 + 11484 * a * b -
      5700 * a * c + 17421 * b ^ 2 - 3300 * b * c : ℝ) : ℂ) + ((933 * a ^ 2 - 26352 * a * b +
      3300 * a * c + 12417 * b ^ 2 - 5700 * b * c : ℝ) : ℂ) * Complex.I ∧
    M 2 0 * M 3 3 - M 2 3 * M 3 0 = ((22932 * a ^ 2 - 23208 * a * b +
      4620 * a * c + 21288 * b ^ 2 - 3240 * b * c : ℝ) : ℂ) + ((10854 * a ^ 2 + 1644 * a * b +
      3240 * a * c - 12354 * b ^ 2 + 4620 * b * c : ℝ) : ℂ) * Complex.I ∧
    M 2 1 * M 3 2 - M 2 2 * M 3 1 = ((-8856 * a ^ 2 + 1212 * a * b -
      1140 * a * c + 2922 * b ^ 2 + 2520 * b * c : ℝ) : ℂ) + ((888 * a ^ 2 - 11778 * a * b -
      2520 * a * c + 2100 * b ^ 2 - 1140 * b * c : ℝ) : ℂ) * Complex.I ∧
    M 2 1 * M 3 3 - M 2 3 * M 3 1 = ((9291 * a ^ 2 - 21828 * a * b +
      4140 * a * c + 9087 * b ^ 2 - 3300 * b * c : ℝ) : ℂ) + ((13041 * a ^ 2 + 204 * a * b +
      3300 * a * c - 8787 * b ^ 2 + 4140 * b * c : ℝ) : ℂ) * Complex.I ∧
    M 2 2 * M 3 3 - M 2 3 * M 3 2 = ((-11322 * a ^ 2 - 21312 * a * b +
      9000 * a * c + 17262 * b ^ 2 - 20160 * b * c + 3600 * c ^ 2 : ℝ) : ℂ) := by
  intro M
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply Complex.ext <;> simp [M, A3_scaledMat, imagPartMatrix_def, realPartMatrix_def,
      A3_matrix_def, sq] <;> ring)

private lemma A3_scaledMat_det (c a b : ℝ) :
    (A3_scaledMat c a b).det =
      ((247860953 * a ^ 4 - 796028280 * a ^ 3 * b + 171362160 * a ^ 3 * c +
        1641351826 * a ^ 2 * b ^ 2 + 141621960 * a ^ 2 * b * c - 282949200 * a ^ 2 * c ^ 2 -
        793604760 * a * b ^ 3 - 301483440 * a * b ^ 2 * c + 265161600 * a * b * c ^ 2 -
        33264000 * a * c ^ 3 - 200964967 * b ^ 4 + 939513000 * b ^ 3 * c -
        302346000 * b ^ 2 * c ^ 2 - 44496000 * b * c ^ 3 + 12960000 * c ^ 4 : ℝ) : ℂ) := by
  obtain ⟨hu01, hu02, hu03, hu12, hu13, hu23⟩ := A3_scaledMat_u c a b
  obtain ⟨hm01, hm02, hm03, hm12, hm13, hm23⟩ := A3_scaledMat_m c a b
  rw [det_fin_four_laplace (A3_scaledMat c a b), hu01, hu02, hu03, hu12, hu13, hu23,
    hm01, hm02, hm03, hm12, hm13, hm23, Complex.ext_iff]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, mul_one]
  constructor <;> ring

private lemma det_lin_A3 (c a b : ℝ) :
    ((c : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) + (a : ℂ) • imagPartMatrix A3_matrix -
        (b : ℂ) • realPartMatrix A3_matrix).det =
      (((247860953 / 12960000 * a ^ 4 - 6633569 / 108000 * a ^ 3 * b +
        238003 / 18000 * a ^ 3 * c + 820675913 / 6480000 * a ^ 2 * b ^ 2 +
        1180183 / 108000 * a ^ 2 * b * c - 8733 / 400 * a ^ 2 * c ^ 2 -
        6613373 / 108000 * a * b ^ 3 - 418727 / 18000 * a * b ^ 2 * c +
        1023 / 50 * a * b * c ^ 2 - 77 / 30 * a * c ^ 3 -
        200964967 / 12960000 * b ^ 4 + 313171 / 4320 * b ^ 3 * c -
        5599 / 240 * b ^ 2 * c ^ 2 - 103 / 30 * b * c ^ 3 + c ^ 4 : ℝ) : ℂ)) := by
  have hscale :
      A3_scaledMat c a b = (60 : ℂ) • ((c : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) +
        (a : ℂ) • imagPartMatrix A3_matrix - (b : ℂ) • realPartMatrix A3_matrix) := by
    ext i j; by_cases hij : i = j <;> simp [A3_scaledMat, hij] <;> ring
  have hdet_eq : (60 : ℂ) ^ 4 *
      ((c : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) + (a : ℂ) • imagPartMatrix A3_matrix -
        (b : ℂ) • realPartMatrix A3_matrix).det = (A3_scaledMat c a b).det := by
    rw [hscale, Matrix.det_smul, Fintype.card_fin]
  apply mul_left_cancel₀ (by norm_num : (60 : ℂ) ^ 4 ≠ 0)
  rw [hdet_eq, A3_scaledMat_det]
  push_cast
  ring

/-- Concrete four-pole coval expansion (`covalpa4`) for `A3_matrix`. -/
theorem coval_A3_matrix (p θ : ℝ) :
    (pedalMatrix p θ A3_matrix).det =
      (∏ j : Fin 4, (pedalCoord p θ (A3_eig j) : ℂ)) -
        ((A3_matrix.normalityDepartureSq : ℂ) / 4) *
          (pedalCoord p θ A3_chiPlus : ℂ) * (pedalCoord p θ A3_chiMinus : ℂ) +
        (A3_gamma2 : ℂ) / 16 := by
  obtain ⟨eig, χ, γ₂, heig, _, hroots, hdet, _⟩ := coval_fin_four_covalpa4 A3_matrix
  have heig_prod (p₀ θ₀ : ℝ) :
      (∏ j : Fin 4, (pedalCoord p₀ θ₀ (eig j) : ℂ)) =
        ∏ j : Fin 4, (pedalCoord p₀ θ₀ (A3_eig j) : ℂ) := by
    rw [Finset.prod_eq_multiset_prod]
    change ((Finset.univ.val.map eig).map fun z ↦ (pedalCoord p₀ θ₀ z : ℂ)).prod = _
    rw [← heig, A3_charpoly_roots_eq_map]
    change (Finset.univ.val.map fun j ↦ (pedalCoord p₀ θ₀ (A3_eig j) : ℂ)).prod = _
    rw [← Finset.prod_eq_multiset_prod]
  have hchi_ms : ({χ 0, χ 1} : Multiset ℂ) = {A3_chiPlus, A3_chiMinus} := by
    rw [← hroots (conjugateMatrix A3_matrix) (isConjugateMatrix_conjugateMatrix A3_matrix)
        A3_matrix_not_isStarNormal,
      secondaryPoly_A3_matrix_roots (isConjugateMatrix_conjugateMatrix A3_matrix)]
  have hchi_prod (p₀ θ₀ : ℝ) :
      (pedalCoord p₀ θ₀ (χ 0) : ℂ) * (pedalCoord p₀ θ₀ (χ 1) : ℂ) =
        (pedalCoord p₀ θ₀ A3_chiPlus : ℂ) * (pedalCoord p₀ θ₀ A3_chiMinus : ℂ) := by
    have h1 : (({χ 0, χ 1} : Multiset ℂ).map fun z ↦ (pedalCoord p₀ θ₀ z : ℂ)).prod =
        (pedalCoord p₀ θ₀ (χ 0) : ℂ) * (pedalCoord p₀ θ₀ (χ 1) : ℂ) := by
      simp [Multiset.insert_eq_cons]
    have h2 : (({A3_chiPlus, A3_chiMinus} : Multiset ℂ).map
        fun z ↦ (pedalCoord p₀ θ₀ z : ℂ)).prod =
        (pedalCoord p₀ θ₀ A3_chiPlus : ℂ) * (pedalCoord p₀ θ₀ A3_chiMinus : ℂ) := by
      simp [Multiset.insert_eq_cons]
    rw [← h1, hchi_ms, h2]
  have h00 := hdet 0 0
  rw [heig_prod, mul_assoc (_ / 4), hchi_prod, ← mul_assoc (_ / 4)] at h00
  have hdet00 : (pedalMatrix 0 0 A3_matrix).det = (247860953 / 12960000 : ℂ) := by
    rw [pedalMatrix_eq_realPart_imagPart, Real.cos_zero, Real.sin_zero]
    simpa [det_lin_A3 0 1 0] using det_lin_A3 0 1 0
  have heig00 : (∏ j : Fin 4, (pedalCoord 0 0 (A3_eig j) : ℂ)) = (-8099 / 5000 : ℂ) := by
    rw [Fin.prod_univ_four]
    simp only [pedalCoord_def, Real.cos_zero, Real.sin_zero, A3_eig_zero, A3_eig_one, A3_eig_two,
      A3_eig_three]
    norm_num
  have him_prod :
      (pedalCoord 0 0 A3_chiPlus : ℂ) * (pedalCoord 0 0 A3_chiMinus : ℂ) =
        (((66059 / 544890 : ℝ) ^ 2 -
          (Real.sqrt 546386295455954997621956617 - 8741068240309) / (2 * 3269340 ^ 2) : ℝ) :
          ℂ) := by
    set R : ℝ := Real.sqrt 546386295455954997621956617
    set v : ℝ := Real.sqrt ((R - 8741068240309) / 2)
    have hsq : v ^ 2 = (R - 8741068240309) / 2 := Real.sq_sqrt (by
      have hgt : (8741068240309 : ℝ) ≤ R := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 546386295455954997621956617),
          Real.sqrt_nonneg 546386295455954997621956617]
      linarith)
    have hpP : pedalCoord 0 0 A3_chiPlus = 66059 / 544890 + v / 3269340 := by
      simp [pedalCoord_def, A3_chiPlus_def, A3_sqrtDisc_def, R, v]
    have hpM : pedalCoord 0 0 A3_chiMinus = 66059 / 544890 - v / 3269340 := by
      simp [pedalCoord_def, A3_chiMinus_def, A3_sqrtDisc_def, R, v]
    rw [hpP, hpM, ← Complex.ofReal_mul]; congr 1
    calc (66059 / 544890 + v / 3269340) * (66059 / 544890 - v / 3269340) =
        (66059 / 544890) ^ 2 - v ^ 2 / 3269340 ^ 2 := by ring
      _ = _ := by rw [hsq]; ring
  have hγ : γ₂ = A3_gamma2 := by
    rw [hdet00, heig00, mul_assoc (_ / 4), him_prod, A3_normalityDepartureSq] at h00
    have h00' : ((247860953 / 12960000 : ℝ) : ℂ) =
        ((-8099 / 5000 - (18163 / 300) / 4 * ((66059 / 544890 : ℝ) ^ 2 -
          (Real.sqrt 546386295455954997621956617 - 8741068240309) / (2 * 3269340 ^ 2)) +
          γ₂ / 16 : ℝ) : ℂ) := by
      convert h00 using 1 <;> push_cast <;> ring
    have hre := Complex.ofReal_inj.mp h00'
    rw [A3_gamma2_def]; linarith
  rw [hdet p θ, heig_prod, mul_assoc (_ / 4), hchi_prod, ← mul_assoc (_ / 4), hγ]

/-- **Corollary `innerlines4` instantiated on `A3_matrix`**: every line `(p, θ)` tangent to the
inner conic of `A3_matrix` passing through an eigenvalue `A3_eig j` satisfies
`(pedalMatrix p θ A3_matrix).det = 0`. -/
theorem A3_innerlines4 {p θ : ℝ}
    (hconic : IsInnerConicLine A3_matrix A3_chiPlus A3_chiMinus A3_gamma2 p θ)
    {j : Fin 4} (hj : pedalCoord p θ (A3_eig j) = 0) :
    (pedalMatrix p θ A3_matrix).det = 0 :=
  innerlines4 (χ := ![A3_chiPlus, A3_chiMinus]) coval_A3_matrix hconic hj

private lemma A3_ray_pedal_det (z : ℂ) (a b : ℝ)
    (hz : (a : ℂ) + (b : ℂ) * Complex.I ≠ 0) :
    let θ : ℝ := Complex.arg ((a : ℂ) + (b : ℂ) * Complex.I)
    let p : ℝ := Real.sin θ * z.re - Real.cos θ * z.im
    pedalCoord p θ z = 0 ∧
    (pedalMatrix p θ A3_matrix).det =
      ((1 / ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ^ 4 : ℝ) : ℂ) *
        (((b * z.re - a * z.im : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) +
          (a : ℂ) • imagPartMatrix A3_matrix - (b : ℂ) • realPartMatrix A3_matrix).det := by
  intro θ p
  have hp0 : pedalCoord p θ z = 0 := by simp only [pedalCoord_def, p]; ring
  set r : ℝ := ‖(a : ℂ) + (b : ℂ) * Complex.I‖
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hz).ne'
  have hcos : Real.cos θ = a / r := by simpa [θ, r] using Complex.cos_arg hz
  have hsin : Real.sin θ = b / r := by
    simpa [θ, r] using Complex.sin_arg ((a : ℂ) + (b : ℂ) * Complex.I)
  have hmat :
      pedalMatrix p θ A3_matrix =
        (r⁻¹ : ℂ) • (((b * z.re - a * z.im : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) +
          (a : ℂ) • imagPartMatrix A3_matrix - (b : ℂ) • realPartMatrix A3_matrix) := by
    rw [pedalMatrix_eq_realPart_imagPart]
    ext i j
    simp only [p, hcos, hsin, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    push_cast; field_simp [hr_ne]
  refine ⟨hp0, ?_⟩
  rw [hmat, Matrix.det_smul, Fintype.card_fin]
  push_cast; ring

/-- For each of the four eigenvalues `A3_eig j` of `A3_matrix`, there exists a real tangent line
`(p, θ)` to the inner conic passing through `A3_eig j`, and by `A3_innerlines4` it satisfies
`(pedalMatrix p θ A3_matrix).det = 0`. -/
theorem exists_A3_innerConicLine_through_eig (j : Fin 4) :
    ∃ p θ : ℝ,
      IsInnerConicLine A3_matrix A3_chiPlus A3_chiMinus A3_gamma2 p θ ∧
      pedalCoord p θ (A3_eig j) = 0 ∧
      (pedalMatrix p θ A3_matrix).det = 0 := by
  let pFun : ℝ → ℝ := fun θ ↦ Real.sin θ * (A3_eig j).re - Real.cos θ * (A3_eig j).im
  let g : ℝ → ℝ := fun θ ↦
    A3_matrix.normalityDepartureSq * pedalCoord (pFun θ) θ A3_chiPlus *
      pedalCoord (pFun θ) θ A3_chiMinus - A3_gamma2 / 4
  have hg_cont : Continuous g := by simp only [g, pFun, pedalCoord_def]; fun_prop
  have hg_det (θ : ℝ) : g θ = -4 * ((pedalMatrix (pFun θ) θ A3_matrix).det).re := by
    have hpz : pedalCoord (pFun θ) θ (A3_eig j) = 0 := by simp only [pedalCoord_def, pFun]; ring
    have hcov := coval_A3_matrix (pFun θ) θ
    have hprod0 : (∏ k : Fin 4, (pedalCoord (pFun θ) θ (A3_eig k) : ℂ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hpz])
    have hg_eq : -(↑A3_matrix.normalityDepartureSq / 4 *
        (pedalCoord (pFun θ) θ A3_chiPlus : ℂ) *
        (pedalCoord (pFun θ) θ A3_chiMinus : ℂ)) + (A3_gamma2 : ℂ) / 16 =
        ((-(g θ / 4) : ℝ) : ℂ) := by dsimp only [g]; push_cast; ring
    rw [hprod0, zero_sub, hg_eq] at hcov
    rw [hcov, Complex.ofReal_re]; ring
  have hsign (a b : ℝ) (hab : (a : ℂ) + (b : ℂ) * Complex.I ≠ 0) :
      let θ : ℝ := Complex.arg ((a : ℂ) + (b : ℂ) * Complex.I)
      let D : ℝ := ((((b * (A3_eig j).re - a * (A3_eig j).im : ℝ) : ℂ) •
          (1 : Matrix (Fin 4) (Fin 4) ℂ) +
        (a : ℂ) • imagPartMatrix A3_matrix - (b : ℂ) • realPartMatrix A3_matrix).det).re
      (D < 0 → 0 < g θ) ∧ (0 < D → g θ < 0) := by
    intro θ D
    obtain ⟨_, hdet⟩ := A3_ray_pedal_det (A3_eig j) a b hab
    have hr_pos : 0 < ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ^ 4 :=
      pow_pos (norm_pos_iff.mpr hab) 4
    have hdet_re : ((pedalMatrix (pFun θ) θ A3_matrix).det).re =
        D / ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ^ 4 := by
      rw [hdet, Complex.re_ofReal_mul]; simp only [D, div_eq_inv_mul, mul_one]
    rw [hg_det θ, hdet_re]
    exact ⟨fun hD ↦ by nlinarith [div_neg_of_neg_of_pos hD hr_pos],
      fun hD ↦ by nlinarith [div_pos hD hr_pos]⟩
  have h_of_ivt (θ₂ : ℝ) (hθ₂ : 0 ≤ θ₂)
      (h02 : 0 ∈ Set.Icc (g θ₂) (g 0) ∨ 0 ∈ Set.Icc (g 0) (g θ₂)) :
      ∃ p θ : ℝ,
        IsInnerConicLine A3_matrix A3_chiPlus A3_chiMinus A3_gamma2 p θ ∧
        pedalCoord p θ (A3_eig j) = 0 ∧ (pedalMatrix p θ A3_matrix).det = 0 := by
    obtain ⟨θ, _, hθ⟩ := h02.elim
      (fun h ↦ intermediate_value_Icc' hθ₂ hg_cont.continuousOn h)
      (fun h ↦ intermediate_value_Icc hθ₂ hg_cont.continuousOn h)
    have hconic : IsInnerConicLine A3_matrix A3_chiPlus A3_chiMinus A3_gamma2 (pFun θ) θ := by
      rw [isInnerConicLine_iff]; dsimp only [g] at hθ; linarith
    have hpz : pedalCoord (pFun θ) θ (A3_eig j) = 0 := by simp only [pedalCoord_def, pFun]; ring
    exact ⟨pFun θ, θ, hconic, hpz, A3_innerlines4 hconic hpz⟩
  have harg0 : Complex.arg (((1 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) = 0 := by simp
  have hne_re {a b : ℝ} (ha : a ≠ 0) : (a : ℂ) + (b : ℂ) * Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp [ha] at this
  have hne_im {a b : ℝ} (hb : b ≠ 0) : (a : ℂ) + (b : ℂ) * Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp [hb] at this
  fin_cases j
  · have h0 : 0 < g 0 := (harg0 ▸ (hsign 1 0 (by norm_num)).1) (by rw [det_lin_A3]; simp; norm_num)
    have h2 : g (Complex.arg ((2 : ℂ) + (1 : ℂ) * Complex.I)) < 0 :=
      (hsign 2 1 (hne_re two_ne_zero)).2 (by rw [det_lin_A3]; simp; norm_num)
    exact h_of_ivt _ (Complex.arg_nonneg_iff.mpr (by simp)) (Or.inl ⟨h2.le, h0.le⟩)
  · have h0 : 0 < g 0 := (harg0 ▸ (hsign 1 0 (by norm_num)).1) (by rw [det_lin_A3]; simp; norm_num)
    have h2 : g (Complex.arg ((0 : ℂ) + (1 : ℂ) * Complex.I)) < 0 :=
      (hsign 0 1 (hne_im one_ne_zero)).2 (by rw [det_lin_A3]; simp; norm_num)
    exact h_of_ivt _ (Complex.arg_nonneg_iff.mpr (by simp)) (Or.inl ⟨h2.le, h0.le⟩)
  · have h0 : g 0 < 0 := (harg0 ▸ (hsign 1 0 (by norm_num)).2) (by rw [det_lin_A3]; simp; norm_num)
    have h2 : 0 < g (Complex.arg ((1 : ℂ) + (1 : ℂ) * Complex.I)) :=
      (hsign 1 1 (hne_re one_ne_zero)).1 (by rw [det_lin_A3]; simp; norm_num)
    exact h_of_ivt _ (Complex.arg_nonneg_iff.mpr (by simp)) (Or.inr ⟨h0.le, h2.le⟩)
  · have h0 : 0 < g 0 := (harg0 ▸ (hsign 1 0 (by norm_num)).1) (by rw [det_lin_A3]; simp; norm_num)
    have h2 : g (Complex.arg ((1 : ℂ) + (1 : ℂ) * Complex.I)) < 0 :=
      (hsign 1 1 (hne_re one_ne_zero)).2 (by rw [det_lin_A3]; simp; norm_num)
    exact h_of_ivt _ (Complex.arg_nonneg_iff.mpr (by simp)) (Or.inl ⟨h2.le, h0.le⟩)

end ExampleA3InnerConic

end Papers.arxiv_2410_03744
