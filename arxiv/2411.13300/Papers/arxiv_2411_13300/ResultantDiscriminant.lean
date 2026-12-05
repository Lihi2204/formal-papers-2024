module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Michel, Jasper Nalbach, Pierre
   Mathonet, Naïm Zénaïdi, Christopher W. Brown, Erika Ábrahám, James H. Davenport, Matthew
   England, "On Projective Delineability", arXiv:2411.13300 (v1),
   https://arxiv.org/abs/2411.13300v1, DOI: https://doi.org/10.1109/SYNASC65383.2024.00015.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Polynomial.BinaryDiscriminant
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Papers.arxiv_2411_13300.BinaryForms

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.RingTheory.Polynomial.Resultant.Basic

/-!
# Fixed-Degree Resultants, Discriminants, and $\mathrm{GL}_2$-Semi-Invariance

This module formalizes the fixed-degree resultant and discriminant results of Section 3.3
(`prop:GKZ`) and the quartic discriminant computation in Proposition `prop:counter` of Michel et
al., *On Projective Delineability* (`arXiv:2411.13300v1`).

## Main declarations

- `Papers.arxiv_2411_13300.sylvesterDerivDeg`, `Papers.arxiv_2411_13300.discrDeg`: the
  fixed-degree modified Sylvester matrix and fixed-degree discriminant $\mathrm{Disc}^p(P)$
  over any commutative ring $R$, agreeing with `Polynomial.discr` whenever `P.natDegree = p` and
  commuting unconditionally with ring homomorphisms (`discrDeg_map`).
- `Papers.arxiv_2411_13300.resultant_deriv_eq_discrDeg`: exact fixed-degree relation
  $\mathrm{Res}^{p, p-1}(P, P') = (-1)^{p(p-1)/2} P_p \mathrm{Disc}^p(P)$.
- `Papers.arxiv_2411_13300.discrDeg_zero`, `Papers.arxiv_2411_13300.discrDeg_one`,
  `Papers.arxiv_2411_13300.discrDeg_two`, `Papers.arxiv_2411_13300.discrDeg_four`,
  `Papers.arxiv_2411_13300.discrDeg_four_counterexample`: explicit fixed-degree discriminant
  formulas for degrees $0, 1, 2, 4$ and the quartic counterexample of `proj-del.tex:248`.
- `Papers.arxiv_2411_13300.resultant_actPoly`, `Papers.arxiv_2411_13300.discrDeg_actPoly`,
  `Papers.arxiv_2411_13300.resultant_actPoly_gl`,
  `Papers.arxiv_2411_13300.discrDeg_actPoly_gl`: Proposition `prop:GKZ`
  ($\mathrm{GL}_2$-semi-invariance of fixed-degree resultants and discriminants).

## Source correspondence

- `preliminaries.tex`, Section 3.3 (lines 117–126):
  - Fixed-degree discriminant $\mathrm{Disc}^p(P)$: `sylvesterDerivDeg`, `discrDeg`,
    `discrDeg_eq_discr`, `discrDeg_map`, `resultant_deriv_eq_discrDeg`.
  - Proposition `prop:GKZ` (lines 120–126): `resultant_actPoly`, `discrDeg_actPoly`,
    `resultant_actPoly_gl`, `discrDeg_actPoly_gl`.
- `proj-del.tex`, Proposition `prop:counter` (line 248):
  `discrDeg_four`, `discrDeg_four_counterexample`.

## Formalization Notes

None.
-/

@[expose] public section

open Polynomial
open scoped BigOperators Matrix Polynomial

namespace Papers.arxiv_2411_13300

/-! ### Fixed-degree Sylvester derivative matrix and discriminant (`\Disc^p`) -/

section FixedDegreeDiscriminant

variable {R : Type*} [CommRing R]

/-- The modified $(2p - 1) \times (2p - 1)$ Sylvester matrix of $f$ and $f'$ with respect to a
fixed degree $p$, obtained from `f.derivative.sylvester f (p - 1) p` by dividing the last row by
`f.coeff p`. When `p = f.natDegree`, this is definitionally `f.sylvesterDeriv`. -/
noncomputable def sylvesterDerivDeg (p : ℕ) (f : R[X]) :
    Matrix (Fin (p - 1 + p)) (Fin (p - 1 + p)) R :=
  if hp : p = 0 then 0
  else (f.derivative.sylvester f (p - 1) p).updateRow ⟨2 * p - 2, by omega⟩
    (fun j ↦ if ↑j = p - 2 then 1 else (if ↑j = 2 * p - 2 then (p : R) else 0))

/-- The fixed-degree discriminant $\mathrm{Disc}^p(f)$ of a polynomial $f \in R[X]$ with
respect to degree $p \in \mathbb{N}$. -/
noncomputable def discrDeg (p : ℕ) (f : R[X]) : R :=
  (sylvesterDerivDeg p f).det * (-1) ^ (p * (p - 1) / 2)

lemma discrDeg_def (p : ℕ) (f : R[X]) :
    discrDeg p f = (sylvesterDerivDeg p f).det * (-1) ^ (p * (p - 1) / 2) := rfl

lemma sylvesterDerivDeg_eq_sylvesterDeriv (f : R[X]) :
    sylvesterDerivDeg f.natDegree f = f.sylvesterDeriv := rfl

lemma discrDeg_eq_discr {f : R[X]} {p : ℕ} (hp : f.natDegree = p) :
    discrDeg p f = f.discr := by subst hp; rfl

lemma sylvesterDerivDeg_map {S : Type*} [CommRing S] (φ : R →+* S) (p : ℕ) (f : R[X]) :
    sylvesterDerivDeg p (f.map φ) = φ.mapMatrix (sylvesterDerivDeg p f) := by
  by_cases hp : p = 0
  · subst hp; ext i j; simp [sylvesterDerivDeg]
  · ext i j
    simp only [sylvesterDerivDeg, hp, ↓reduceDIte, Polynomial.derivative_map,
      Polynomial.sylvester_map_map, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.updateRow_apply]
    by_cases hi : i = ⟨2 * p - 2, by omega⟩
    · subst hi; simp only [↓reduceIte]; split_ifs <;> simp
    · simp [hi]

lemma discrDeg_map {S : Type*} [CommRing S] (φ : R →+* S) (p : ℕ) (f : R[X]) :
    discrDeg p (f.map φ) = φ (discrDeg p f) := by
  rw [discrDeg_def, discrDeg_def, sylvesterDerivDeg_map, ← RingHom.map_det, map_mul, map_pow,
    map_neg, map_one]

/-- Scaling the last row of `sylvesterDerivDeg p f` by `f.coeff p` recovers the Sylvester matrix
`f.derivative.sylvester f (p - 1) p` unconditionally for every `p > 0` and `f : R[X]`. -/
lemma sylvesterDerivDeg_updateRow {p : ℕ} (hp : 0 < p) (f : R[X]) :
    (sylvesterDerivDeg p f).updateRow ⟨2 * p - 2, by omega⟩
      (f.coeff p • (sylvesterDerivDeg p f ⟨2 * p - 2, by omega⟩)) =
    f.derivative.sylvester f (p - 1) p := by
  have hp0 : p ≠ 0 := Nat.ne_of_gt hp
  ext ⟨i, hi⟩ ⟨j, hj⟩
  rw [sylvesterDerivDeg, dite_eq_right hp0]
  rcases ne_or_eq i (2 * p - 2) with hi' | rfl
  · rw [Matrix.updateRow_ne (Fin.ne_of_val_ne hi'),
      Matrix.updateRow_ne (Fin.ne_of_val_ne hi')]
  · simp only [Polynomial.sylvester, Fin.addCases, Set.mem_Icc, Polynomial.coeff_derivative,
      eq_rec_constant, Matrix.updateRow_self, Matrix.updateRow_apply, ↓reduceIte, Pi.smul_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Matrix.of_apply, Fin.castLT_mk, tsub_le_iff_right,
      Fin.cast_mk, Fin.subNat_mk, dite_eq_ite]
    split_ifs
    on_goal 2 => rw [show p = 1 by omega]
    on_goal 3 => rw [← Nat.cast_one (R := R), ← Nat.cast_add, show p = 1 by omega]; simp
    on_goal 6 =>
      rw [← Nat.cast_one (R := R), ← Nat.cast_add, show 2 * p - 2 - (j - (p - 1)) + 1 = p by omega]
    all_goals grind

/-- Unconditional fixed-degree resultant-discriminant identity: for `p > 0` and any `f : R[X]`,
$\mathrm{Res}^{p, p-1}(f, f') = (-1)^{p(p-1)/2} f_p \mathrm{Disc}^p(f)$. -/
lemma resultant_deriv_eq_discrDeg {p : ℕ} (hp : 0 < p) (f : R[X]) :
    Polynomial.resultant f f.derivative p (p - 1) =
      (-1) ^ (p * (p - 1) / 2) * f.coeff p * discrDeg p f := by
  rw [Polynomial.resultant_comm, Polynomial.resultant, ← sylvesterDerivDeg_updateRow hp f,
    Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, discrDeg_def, mul_comm p]
  have hdvd : 2 ∣ p * (p - 1) := by
    rw [mul_comm]
    convert Nat.two_dvd_mul_add_one (p - 1) using 2
    omega
  have hmul : (-1 : R) ^ (p * (p - 1) / 2) * (-1 : R) ^ (p * (p - 1) / 2) =
      (-1 : R) ^ (p * (p - 1)) := by
    rw [← pow_add, ← two_mul, mul_comm 2, Nat.div_mul_cancel hdvd]
  rw [mul_comm (p - 1) p, ← hmul]; ring

@[simp]
lemma discrDeg_zero (f : R[X]) : discrDeg 0 f = 1 := by simp [discrDeg_def]

@[simp]
lemma discrDeg_one (f : R[X]) : discrDeg 1 f = 1 := by
  have hmat : sylvesterDerivDeg 1 f = !![1] := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    simp [sylvesterDerivDeg]
  simp [discrDeg_def, hmat]

lemma discrDeg_two (f : R[X]) :
    discrDeg 2 f = f.coeff 1 ^ 2 - 4 * f.coeff 0 * f.coeff 2 := by
  have hmat : sylvesterDerivDeg 2 f =
      !![f.coeff 0, f.coeff 1, 0;
         f.coeff 1, 2 * f.coeff 2, f.coeff 1;
         1, 0, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sylvesterDerivDeg, Polynomial.sylvester, Polynomial.coeff_derivative,
        Fin.addCases, mul_comm, one_add_one_eq_two]
  rw [discrDeg_def, hmat]
  change (!![f.coeff 0, f.coeff 1, 0; f.coeff 1, 2 * f.coeff 2, f.coeff 1; 1, 0, 2]).det *
    (-1 : R) ^ (2 * (2 - 1) / 2) = _
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

/-! #### Explicit quartic discriminant (`discrDeg_four`) and Proposition `prop:counter` -/

private def quarticSylMat (a₀ a₁ a₂ a₃ a₄ : R) : Matrix (Fin 7) (Fin 7) R :=
  !![a₀,  0,  0,     a₁,      0,      0,      0;
     a₁, a₀,  0, 2 * a₂,     a₁,      0,      0;
     a₂, a₁, a₀, 3 * a₃, 2 * a₂,     a₁,      0;
     a₃, a₂, a₁, 4 * a₄, 3 * a₃, 2 * a₂,     a₁;
     a₄, a₃, a₂,      0, 4 * a₄, 3 * a₃, 2 * a₂;
      0, a₄, a₃,      0,      0, 4 * a₄, 3 * a₃;
      0,  0,  1,      0,      0,      0,      4]

private lemma det_fin_four (M : Matrix (Fin 4) (Fin 4) R) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
          M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) + M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
          M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) + M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) -
          M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) + M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) -
          M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) + M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.succAbove]
  norm_num [Fin.lt_def]; ring

private lemma det_six_sparse (M : Matrix (Fin 6) (Fin 6) R)
    (h01 : M 0 1 = 0) (h03 : M 0 3 = 0) (h04 : M 0 4 = 0) (h05 : M 0 5 = 0)
    (h50 : M 5 0 = 0) (h52 : M 5 2 = 0) (h53 : M 5 3 = 0) (h54 : M 5 4 = 0) :
    M.det =
      M 0 0 * (M 5 1 * (M.submatrix ![1, 2, 3, 4] ![2, 3, 4, 5]).det +
          M 5 5 * (M.submatrix ![1, 2, 3, 4] ![1, 2, 3, 4]).det) +
      M 0 2 * (-M 5 1 * (M.submatrix ![1, 2, 3, 4] ![0, 3, 4, 5]).det +
          M 5 5 * (M.submatrix ![1, 2, 3, 4] ![0, 1, 3, 4]).det) := by
  have hrow0 : M.det =
      M 0 0 * (M.submatrix Fin.succ (0 : Fin 6).succAbove).det +
        M 0 2 * (M.submatrix Fin.succ (2 : Fin 6).succAbove).det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_six]
    simp only [h01, h03, h04, h05, mul_zero, zero_mul, add_zero]; norm_num
  have hr : Fin.succ ∘ (4 : Fin 5).succAbove = (![1, 2, 3, 4] : Fin 4 → Fin 6) := by
    ext i; fin_cases i <;> decide
  have h5_0 : (M.submatrix Fin.succ (0 : Fin 6).succAbove).det =
      M 5 1 * (M.submatrix ![1, 2, 3, 4] ![2, 3, 4, 5]).det +
        M 5 5 * (M.submatrix ![1, 2, 3, 4] ![1, 2, 3, 4]).det := by
    rw [Matrix.det_succ_row (i := 4), Fin.sum_univ_five]
    simp only [Matrix.submatrix_submatrix, Matrix.submatrix_apply, hr,
      show (0 : Fin 6).succAbove ∘ (0 : Fin 5).succAbove = ![2, 3, 4, 5] by
        ext i; fin_cases i <;> decide,
      show (0 : Fin 6).succAbove ∘ (4 : Fin 5).succAbove = ![1, 2, 3, 4] by
        ext i; fin_cases i <;> decide,
      show (0 : Fin 6).succAbove 0 = 1 by decide, show (0 : Fin 6).succAbove 1 = 2 by decide,
      show (0 : Fin 6).succAbove 2 = 3 by decide, show (0 : Fin 6).succAbove 3 = 4 by decide,
      show (0 : Fin 6).succAbove 4 = 5 by decide, show Fin.succ (4 : Fin 5) = 5 by decide,
      h52, h53, h54, mul_zero, zero_mul, add_zero]; norm_num
  have h5_2 : (M.submatrix Fin.succ (2 : Fin 6).succAbove).det =
      -M 5 1 * (M.submatrix ![1, 2, 3, 4] ![0, 3, 4, 5]).det +
        M 5 5 * (M.submatrix ![1, 2, 3, 4] ![0, 1, 3, 4]).det := by
    rw [Matrix.det_succ_row (i := 4), Fin.sum_univ_five]
    simp only [Matrix.submatrix_submatrix, Matrix.submatrix_apply, hr,
      show (2 : Fin 6).succAbove ∘ (1 : Fin 5).succAbove = ![0, 3, 4, 5] by
        ext i; fin_cases i <;> decide,
      show (2 : Fin 6).succAbove ∘ (4 : Fin 5).succAbove = ![0, 1, 3, 4] by
        ext i; fin_cases i <;> decide,
      show (2 : Fin 6).succAbove 0 = 0 by decide, show (2 : Fin 6).succAbove 1 = 1 by decide,
      show (2 : Fin 6).succAbove 2 = 3 by decide, show (2 : Fin 6).succAbove 3 = 4 by decide,
      show (2 : Fin 6).succAbove 4 = 5 by decide, show Fin.succ (4 : Fin 5) = 5 by decide,
      h50, h53, h54, mul_zero, zero_mul, add_zero, zero_add]; norm_num
  rw [hrow0, h5_0, h5_2]

private lemma sylvesterDerivDeg_four (f : R[X]) :
    sylvesterDerivDeg 4 f =
      quarticSylMat (f.coeff 0) (f.coeff 1) (f.coeff 2) (f.coeff 3) (f.coeff 4) := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  have hi' : i ∈ Finset.range 7 := Finset.mem_range.mpr hi
  have hj' : j ∈ Finset.range 7 := Finset.mem_range.mpr hj
  have h2 : (1 : R) + 1 = 2 := one_add_one_eq_two
  have h3 : (2 : R) + 1 = 3 := by norm_num
  have h4 : (3 : R) + 1 = 4 := by norm_num
  simp only [sylvesterDerivDeg, quarticSylMat, OfNat.ofNat_ne_zero, ↓reduceDIte,
    Polynomial.sylvester, Fin.addCases, Set.mem_Icc, Polynomial.coeff_derivative,
    eq_rec_constant, dite_eq_ite, Matrix.updateRow_apply, Fin.mk.injEq, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_fin_one, Fin.val_castLT, Fin.val_subNat, Fin.val_cast,
    tsub_le_iff_right]
  fin_cases hi' <;>
    (simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
       Matrix.cons_val_one, Matrix.cons_val, Nat.reduceEqDiff, Nat.reduceLeDiff, Nat.reduceAdd,
       Nat.reduceSub, Nat.reduceMul, ↓reduceIte, zero_le, zero_add, and_true, nonpos_iff_eq_zero,
       OfNat.one_ne_ofNat, le_add_iff_nonneg_left];
     fin_cases hj' <;> simp [mul_comm, h2, h3, h4])

private lemma det_quarticSylMat (a₀ a₁ a₂ a₃ a₄ : R) :
    (quarticSylMat a₀ a₁ a₂ a₃ a₄).det =
      256 * a₄ ^ 3 * a₀ ^ 3 - 192 * a₄ ^ 2 * a₃ * a₁ * a₀ ^ 2 -
        128 * a₄ ^ 2 * a₂ ^ 2 * a₀ ^ 2 + 144 * a₄ ^ 2 * a₂ * a₁ ^ 2 * a₀ -
        27 * a₄ ^ 2 * a₁ ^ 4 + 144 * a₄ * a₃ ^ 2 * a₂ * a₀ ^ 2 -
        6 * a₄ * a₃ ^ 2 * a₁ ^ 2 * a₀ - 80 * a₄ * a₃ * a₂ ^ 2 * a₁ * a₀ +
        18 * a₄ * a₃ * a₂ * a₁ ^ 3 + 16 * a₄ * a₂ ^ 4 * a₀ - 4 * a₄ * a₂ ^ 3 * a₁ ^ 2 -
        27 * a₃ ^ 4 * a₀ ^ 2 + 18 * a₃ ^ 3 * a₂ * a₁ * a₀ - 4 * a₃ ^ 3 * a₁ ^ 3 -
        4 * a₃ ^ 2 * a₂ ^ 3 * a₀ + a₃ ^ 2 * a₂ ^ 2 * a₁ ^ 2 := by
  let M7 := quarticSylMat a₀ a₁ a₂ a₃ a₄
  let M7a := M7.updateCol 6 (fun k ↦ M7 k 6 + (-4 : R) • M7 k 2)
  let M7b := M7a.updateCol 5 (fun k ↦ M7a k 5 + (-4 : R) • M7a k 1)
  let M6 : Matrix (Fin 6) (Fin 6) R :=
    !![a₀,  0,     a₁,      0,       0,       0;
       a₁, a₀, 2 * a₂,     a₁, -4 * a₀,       0;
       a₂, a₁, 3 * a₃, 2 * a₂, -3 * a₁, -4 * a₀;
       a₃, a₂, 4 * a₄, 3 * a₃, -2 * a₂, -3 * a₁;
       a₄, a₃,      0, 4 * a₄,     -a₃, -2 * a₂;
        0, a₄,      0,      0,       0,     -a₃]
  have hstep1 : M7.det = M7b.det := by
    rw [← Matrix.det_updateCol_add_smul_self M7 (show (6 : Fin 7) ≠ 2 by decide) (-4),
      ← Matrix.det_updateCol_add_smul_self M7a (show (5 : Fin 7) ≠ 1 by decide) (-4)]
  have hsub : M7b.submatrix (6 : Fin 7).succAbove (2 : Fin 7).succAbove = M6 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      dsimp only [M7b, M7a, M7, quarticSylMat, M6, Matrix.submatrix_apply,
        Matrix.updateCol_apply] <;>
      norm_num [Fin.succAbove, Fin.lt_def] <;>
      ring
  have hstep2 : M7b.det = M6.det := by
    rw [Matrix.det_succ_row (i := 6), Finset.sum_eq_single (2 : Fin 7)]
    · rw [hsub]; dsimp only [M7b, M7a, M7, quarticSylMat, Matrix.updateCol_apply]; norm_num
    · intro j _ hj
      fin_cases j <;>
        (dsimp only [M7b, M7a, M7, quarticSylMat, Matrix.updateCol_apply]
         first | exact absurd rfl hj | norm_num)
    · intro h; exact absurd (Finset.mem_univ _) h
  change M7.det = _
  rw [hstep1, hstep2, det_six_sparse M6 rfl rfl rfl rfl rfl rfl rfl rfl,
    det_fin_four, det_fin_four, det_fin_four, det_fin_four]
  simp only [Matrix.submatrix_apply, M6, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val]
  ring

/-- Explicit fixed-degree quartic discriminant formula over any commutative ring `R`. -/
lemma discrDeg_four (f : R[X]) :
    let a₀ := f.coeff 0; let a₁ := f.coeff 1; let a₂ := f.coeff 2
    let a₃ := f.coeff 3; let a₄ := f.coeff 4
    discrDeg 4 f =
      256 * a₄ ^ 3 * a₀ ^ 3 - 192 * a₄ ^ 2 * a₃ * a₁ * a₀ ^ 2 -
        128 * a₄ ^ 2 * a₂ ^ 2 * a₀ ^ 2 + 144 * a₄ ^ 2 * a₂ * a₁ ^ 2 * a₀ -
        27 * a₄ ^ 2 * a₁ ^ 4 + 144 * a₄ * a₃ ^ 2 * a₂ * a₀ ^ 2 -
        6 * a₄ * a₃ ^ 2 * a₁ ^ 2 * a₀ - 80 * a₄ * a₃ * a₂ ^ 2 * a₁ * a₀ +
        18 * a₄ * a₃ * a₂ * a₁ ^ 3 + 16 * a₄ * a₂ ^ 4 * a₀ - 4 * a₄ * a₂ ^ 3 * a₁ ^ 2 -
        27 * a₃ ^ 4 * a₀ ^ 2 + 18 * a₃ ^ 3 * a₂ * a₁ * a₀ - 4 * a₃ ^ 3 * a₁ ^ 3 -
        4 * a₃ ^ 2 * a₂ ^ 3 * a₀ + a₃ ^ 2 * a₂ ^ 2 * a₁ ^ 2 := by
  have hsign : (-1 : R) ^ (4 * (4 - 1) / 2) = 1 := by norm_num
  rw [discrDeg_def, hsign, mul_one, sylvesterDerivDeg_four]
  exact det_quarticSylMat (f.coeff 0) (f.coeff 1) (f.coeff 2) (f.coeff 3) (f.coeff 4)

/-- Proposition `prop:counter` (`proj-del.tex:248`): explicit quartic discriminant of
$P(x_1, x_2, x_3) = (1 - x_1) x_3^4 + 4 x_2 x_3^3 + (2 + 6 x_1) x_3^2 - 4 x_2 x_3 + (1 - x_1)$
in $(\mathbb{R}[x_1, x_2])[X]$. -/
lemma discrDeg_four_counterexample :
    discrDeg 4
        (C (1 - MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) * X ^ 4 +
          C (4 * MvPolynomial.X 1) * X ^ 3 +
          C (2 + 6 * MvPolynomial.X 0) * X ^ 2 -
          C (4 * MvPolynomial.X 1) * X +
          C (1 - MvPolynomial.X 0)) =
      (2 : MvPolynomial (Fin 2) ℝ) ^ 14 *
        (-1 + MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) ^ 2 *
        (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) := by
  let P : (MvPolynomial (Fin 2) ℝ)[X] :=
    C (1 - MvPolynomial.X (0 : Fin 2)) * X ^ 4 + C (4 * MvPolynomial.X 1) * X ^ 3 +
      C (2 + 6 * MvPolynomial.X 0) * X ^ 2 - C (4 * MvPolynomial.X 1) * X +
      C (1 - MvPolynomial.X 0)
  have hc0 : P.coeff 0 = 1 - MvPolynomial.X 0 := by
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C]; norm_num
  have hc1 : P.coeff 1 = -(4 * MvPolynomial.X 1) := by
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C]; norm_num
  have hc2 : P.coeff 2 = 2 + 6 * MvPolynomial.X 0 := by
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C]; norm_num
  have hc3 : P.coeff 3 = 4 * MvPolynomial.X 1 := by
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C]; norm_num
  have hc4 : P.coeff 4 = 1 - MvPolynomial.X 0 := by
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C]; norm_num
  change discrDeg 4 P = _
  rw [discrDeg_four P, hc0, hc1, hc2, hc3, hc4]
  ring

end FixedDegreeDiscriminant

/-! ### Proposition `prop:GKZ`, Part 1: $\mathrm{GL}_2$-semi-invariance of resultants -/

section ResultantSemiInvariance

variable {R : Type*} [CommRing R]

private lemma resultant_mul_right_of_natDegree_le {f g₁ g₂ : R[X]} {m n₁ n₂ : ℕ}
    (hf : f.natDegree ≤ m) (hg₁ : g₁.natDegree ≤ n₁) (hg₂ : g₂.natDegree ≤ n₂) :
    f.resultant (g₁ * g₂) m (n₁ + n₂) = f.resultant g₁ m n₁ * f.resultant g₂ m n₂ := by
  rw [Polynomial.resultant_comm, Polynomial.resultant_mul_left_of_natDegree_le hg₁ hg₂ hf,
    Polynomial.resultant_comm g₁, Polynomial.resultant_comm g₂]
  have hsign : (-1 : R) ^ (m * (n₁ + n₂)) * ((-1 : R) ^ (n₁ * m) * (-1 : R) ^ (n₂ * m)) = 1 := by
    rw [← pow_add, ← pow_add, mul_comm n₁ m, mul_comm n₂ m, ← mul_add, ← two_mul, pow_mul]
    norm_num
  linear_combination (f.resultant g₁ m n₁ * f.resultant g₂ m n₂) * hsign

private lemma natDegree_linear_le (k ℓ : R) : (C k * X + C ℓ).natDegree ≤ 1 :=
  (Polynomial.natDegree_add_le _ _).trans (max_le
    (Polynomial.natDegree_mul_le.trans (by
      simpa [Polynomial.natDegree_C] using (Polynomial.natDegree_X_le (R := R)))) (by simp))

private lemma natDegree_prod_linear_le {p : ℕ} (k ℓ : Fin p → R) :
    (∏ i : Fin p, (C (k i) * X + C (ℓ i))).natDegree ≤ p :=
  (Polynomial.natDegree_prod_le _ _).trans
    ((Finset.sum_le_sum fun i _ ↦ natDegree_linear_le (k i) (ℓ i)).trans (by simp))

/-- Fixed-degree $(1, 1)$ resultant of two linear polynomials $k X + \ell$ and $r X + s$. -/
lemma resultant_linear_linear (k ℓ r s : R) :
    Polynomial.resultant (C k * X + C ℓ) (C r * X + C s) 1 1 = k * s - ℓ * r := by
  have hmat : (C k * X + C ℓ).sylvester (C r * X + C s) 1 1 = !![s, ℓ; r, k] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Polynomial.sylvester, Fin.addCases]
  rw [Polynomial.resultant, hmat, Matrix.det_fin_two]; simp [mul_comm]

/-- Fixed-degree resultant of two products of linear polynomials over any commutative ring `R`. -/
lemma resultant_prod_linear {p q : ℕ} (k ℓ : Fin p → R) (r s : Fin q → R) :
    Polynomial.resultant
        (∏ i : Fin p, (C (k i) * X + C (ℓ i)))
        (∏ j : Fin q, (C (r j) * X + C (s j))) p q =
      ∏ i : Fin p, ∏ j : Fin q, (k i * s j - ℓ i * r j) := by
  have hleft : ∀ (m : ℕ) (k' ℓ' : Fin m → R) (g : R[X]), g.natDegree ≤ q →
      Polynomial.resultant (∏ i : Fin m, (C (k' i) * X + C (ℓ' i))) g m q =
        ∏ i : Fin m, Polynomial.resultant (C (k' i) * X + C (ℓ' i)) g 1 q := by
    intro m; induction m with
    | zero => intro _ _ _ _; simp
    | succ m ih =>
      intro k' ℓ' g hg
      have hmul := Polynomial.resultant_mul_left_of_natDegree_le
        (natDegree_linear_le (k' 0) (ℓ' 0))
        (natDegree_prod_linear_le (fun i ↦ k' i.succ) (fun i ↦ ℓ' i.succ)) hg
      rw [add_comm 1 m] at hmul
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ, hmul, ih _ _ g hg]
  have hright : ∀ (n : ℕ) (k₀ ℓ₀ : R) (r' s' : Fin n → R),
      Polynomial.resultant (C k₀ * X + C ℓ₀) (∏ j : Fin n, (C (r' j) * X + C (s' j))) 1 n =
        ∏ j : Fin n, (k₀ * s' j - ℓ₀ * r' j) := by
    intro n; induction n with
    | zero => intro _ _ _ _; simp
    | succ n ih =>
      intro k₀ ℓ₀ r' s'
      have hmul := resultant_mul_right_of_natDegree_le (natDegree_linear_le k₀ ℓ₀)
        (natDegree_linear_le (r' 0) (s' 0))
        (natDegree_prod_linear_le (fun i ↦ r' i.succ) (fun i ↦ s' i.succ))
      rw [add_comm 1 n] at hmul
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ, hmul, resultant_linear_linear, ih]
  rw [hleft p k ℓ _ (natDegree_prod_linear_le r s)]
  exact Finset.prod_congr rfl fun i _ ↦ hright q (k i) (ℓ i) r s

/-- Action of a $2 \times 2$ matrix on a degree-1 polynomial $k X + \ell$. -/
lemma actPoly_linear (A : Matrix (Fin 2) (Fin 2) R) (k ℓ : R) :
    actPoly A 1 (C k * X + C ℓ) =
      C (A 0 0 * k + A 1 0 * ℓ) * X + C (A 0 1 * k + A 1 1 * ℓ) := by
  rw [actPoly_eq_sum, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, pow_zero, mul_one, pow_one, Nat.sub_self, Polynomial.coeff_add,
    Polynomial.coeff_C_mul_X, Polynomial.coeff_C, map_add, map_mul]
  norm_num; ring

/-- Action of a $2 \times 2$ matrix on a product of `p` linear polynomials. -/
lemma actPoly_prod_linear (A : Matrix (Fin 2) (Fin 2) R) {p : ℕ} (k ℓ : Fin p → R) :
    actPoly A p (∏ i : Fin p, (C (k i) * X + C (ℓ i))) =
      ∏ i : Fin p, (C (A 0 0 * k i + A 1 0 * ℓ i) * X + C (A 0 1 * k i + A 1 1 * ℓ i)) := by
  induction p with
  | zero => simp [actPoly_eq_sum]
  | succ m ih =>
    have hmul := actPoly_mul_poly A (natDegree_linear_le (k 0) (ℓ 0))
      (natDegree_prod_linear_le (fun i ↦ k i.succ) (fun i ↦ ℓ i.succ))
    rw [add_comm 1 m] at hmul
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, hmul, actPoly_linear, ih]

private lemma resultant_actPoly_prod_linear (A : Matrix (Fin 2) (Fin 2) R) {p q : ℕ}
    (k ℓ : Fin p → R) (r s : Fin q → R) :
    Polynomial.resultant
        (actPoly A p (∏ i : Fin p, (C (k i) * X + C (ℓ i))))
        (actPoly A q (∏ j : Fin q, (C (r j) * X + C (s j)))) p q =
      A.det ^ (p * q) *
        Polynomial.resultant
          (∏ i : Fin p, (C (k i) * X + C (ℓ i)))
          (∏ j : Fin q, (C (r j) * X + C (s j))) p q := by
  rw [actPoly_prod_linear, actPoly_prod_linear, resultant_prod_linear, resultant_prod_linear]
  have hfac : ∀ (i : Fin p) (j : Fin q),
      (A 0 0 * k i + A 1 0 * ℓ i) * (A 0 1 * r j + A 1 1 * s j) -
        (A 0 1 * k i + A 1 1 * ℓ i) * (A 0 0 * r j + A 1 0 * s j) =
      A.det * (k i * s j - ℓ i * r j) := fun i j ↦ by rw [Matrix.det_fin_two]; ring
  simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← pow_mul, mul_comm q p]

private lemma exists_prod_linear_of_isAlgClosed {K : Type*} [Field K] [IsAlgClosed K] :
    ∀ (m : ℕ) (f : K[X]), f ≠ 0 → f.natDegree ≤ m + 1 →
      ∃ k ℓ : Fin (m + 1) → K, f = ∏ i : Fin (m + 1), (C (k i) * X + C (ℓ i))
  | m, f, hf_ne, hf_deg => by
    by_cases h0 : f.natDegree = 0
    · refine ⟨0, fun i ↦ if i.1 = 0 then f.coeff 0 else 1, ?_⟩
      rw [Fin.prod_univ_succ]
      simp only [Pi.zero_apply, map_zero, zero_mul, zero_add, Fin.val_zero, ↓reduceIte,
        Fin.val_succ, Nat.succ_ne_zero, map_one, Finset.prod_const_one, mul_one]
      exact Polynomial.eq_C_of_natDegree_eq_zero h0
    · obtain ⟨α, hα⟩ := IsAlgClosed.exists_root f (by
        rw [Polynomial.degree_eq_natDegree hf_ne]; exact_mod_cast h0)
      obtain ⟨g, hg⟩ := Polynomial.dvd_iff_isRoot.mpr hα
      have hg_ne : g ≠ 0 := fun h ↦ hf_ne (by rw [hg, h, mul_zero])
      have hg_deg : g.natDegree + 1 = f.natDegree := by
        rw [hg, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero α) hg_ne,
          Polynomial.natDegree_X_sub_C, add_comm]
      cases m with
      | zero =>
        refine ⟨fun _ ↦ g.coeff 0, fun _ ↦ -g.coeff 0 * α, ?_⟩
        rw [Fin.prod_univ_one, hg,
          Polynomial.eq_C_of_natDegree_eq_zero (show g.natDegree = 0 by omega)]
        simp [sub_eq_add_neg]; ring
      | succ m' =>
        obtain ⟨k', ℓ', hk'⟩ := exists_prod_linear_of_isAlgClosed m' g hg_ne (by omega)
        refine ⟨Fin.cons 1 k', Fin.cons (-α) ℓ', ?_⟩
        rw [Fin.prod_univ_succ, hg, hk']; simp [sub_eq_add_neg]

private lemma binaryFormToPoly_coeff_eq {d : ℕ} {P : R[X]} (hP : P.natDegree ≤ d) :
    Polynomial.binaryFormToPoly d (fun k ↦ P.coeff k.1) = P := by
  ext k; rw [Polynomial.coeff_binaryFormToPoly]
  by_cases hk : k < d + 1
  · simp [hk]
  · simp only [hk, ↓reduceDIte]
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP (by omega))).symm

/-- Proposition `prop:GKZ` (Part 1, `preliminaries.tex:120-126`): over any commutative ring `R`,
$\mathrm{Res}^{p, q}(A^{*p} P, A^{*q} Q) = \det(A)^{pq} \mathrm{Res}^{p, q}(P, Q)$
for all $P \in R[x]_{\le p}$, $Q \in R[x]_{\le q}$, and $A \in M_2(R)$. -/
theorem resultant_actPoly {p q : ℕ} {P Q : R[X]}
    (hP : P.natDegree ≤ p) (hQ : Q.natDegree ≤ q) (A : Matrix (Fin 2) (Fin 2) R) :
    Polynomial.resultant (actPoly A p P) (actPoly A q Q) p q =
      A.det ^ (p * q) * Polynomial.resultant P Q p q := by
  cases p with
  | zero => simp [actPoly_eq_sum]
  | succ m =>
    cases q with
    | zero => simp [actPoly_eq_sum]
    | succ n =>
      let S := MvPolynomial (Fin 2 × Fin 2 ⊕ Fin (m + 2) ⊕ Fin (n + 2)) ℤ
      let L := FractionRing S; let K := AlgebraicClosure L
      let ι : S →+* K := (algebraMap L K).comp (algebraMap S L)
      have hι : Function.Injective ι :=
        (algebraMap L K).injective.comp (IsFractionRing.injective S L)
      let AG : Matrix (Fin 2) (Fin 2) S := Matrix.of fun r c ↦ MvPolynomial.X (Sum.inl (r, c))
      let PG : S[X] := Polynomial.binaryFormToPoly (m + 1)
        (fun k ↦ MvPolynomial.X (Sum.inr (Sum.inl k)))
      let QG : S[X] := Polynomial.binaryFormToPoly (n + 1)
        (fun j ↦ MvPolynomial.X (Sum.inr (Sum.inr j)))
      have hPG_ne : PG ≠ 0 := fun h0 ↦ MvPolynomial.X_ne_zero _ (by
        simpa [PG] using congrArg (fun f : S[X] ↦ f.coeff 0) h0)
      have hQG_ne : QG ≠ 0 := fun h0 ↦ MvPolynomial.X_ne_zero _ (by
        simpa [QG] using congrArg (fun f : S[X] ↦ f.coeff 0) h0)
      have hS : Polynomial.resultant (actPoly AG (m + 1) PG) (actPoly AG (n + 1) QG)
          (m + 1) (n + 1) =
          AG.det ^ ((m + 1) * (n + 1)) * Polynomial.resultant PG QG (m + 1) (n + 1) := by
        apply hι
        rw [← Polynomial.resultant_map_map, map_actPoly, map_actPoly, map_mul, map_pow,
          RingHom.map_det, ← Polynomial.resultant_map_map]
        obtain ⟨k, ℓ, hk⟩ := exists_prod_linear_of_isAlgClosed m (PG.map ι)
          ((Polynomial.map_ne_zero_iff hι).mpr hPG_ne)
          (Polynomial.natDegree_map_le.trans (Polynomial.natDegree_binaryFormToPoly_le _ _))
        obtain ⟨r, s, hr⟩ := exists_prod_linear_of_isAlgClosed n (QG.map ι)
          ((Polynomial.map_ne_zero_iff hι).mpr hQG_ne)
          (Polynomial.natDegree_map_le.trans (Polynomial.natDegree_binaryFormToPoly_le _ _))
        rw [hk, hr]
        exact resultant_actPoly_prod_linear (ι.mapMatrix AG) k ℓ r s
      let ev : S →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) fun
        | Sum.inl (r, c) => A r c
        | Sum.inr (Sum.inl k) => P.coeff k.1
        | Sum.inr (Sum.inr j) => Q.coeff j.1
      have hAG : ev.mapMatrix AG = A := by
        ext r c; exact MvPolynomial.eval₂Hom_X' _ _ (Sum.inl (r, c))
      have hPG : PG.map ev = P := by
        rw [Polynomial.map_binaryFormToPoly]
        convert binaryFormToPoly_coeff_eq hP using 2
        ext k; exact MvPolynomial.eval₂Hom_X' _ _ (Sum.inr (Sum.inl k))
      have hQG : QG.map ev = Q := by
        rw [Polynomial.map_binaryFormToPoly]
        convert binaryFormToPoly_coeff_eq hQ using 2
        ext j; exact MvPolynomial.eval₂Hom_X' _ _ (Sum.inr (Sum.inr j))
      have hR := congrArg ev hS
      rwa [← Polynomial.resultant_map_map, map_actPoly, map_actPoly, map_mul, map_pow,
        RingHom.map_det, ← Polynomial.resultant_map_map, hAG, hPG, hQG] at hR

/-- Proposition `prop:GKZ` (Part 1, $\mathrm{GL}(2, \mathbb{R})$ specialization). -/
theorem resultant_actPoly_gl {p q : ℕ} {P Q : ℝ[X]}
    (hP : P.natDegree ≤ p) (hQ : Q.natDegree ≤ q) (A : GL (Fin 2) ℝ) :
    Polynomial.resultant (actPoly A.1 p P) (actPoly A.1 q Q) p q =
      A.1.det ^ (p * q) * Polynomial.resultant P Q p q :=
  resultant_actPoly hP hQ A.1

end ResultantSemiInvariance

/-! ### Proposition `prop:GKZ`, Part 2: $\mathrm{GL}_2$-semi-invariance of discriminants -/

section DiscriminantSemiInvariance

variable {R : Type*} [CommRing R]

private lemma binaryFormToPoly_subst_eq_actPoly [IsDomain R] [Infinite R] (d : ℕ)
    (A : Matrix (Fin 2) (Fin 2) R) (f : Fin (d + 1) → R) :
    let M : Matrix (Fin 2) (Fin 2) R := !![A 1 1, A 1 0; A 0 1, A 0 0]
    Polynomial.binaryFormToPoly d (Polynomial.binaryFormSubst d M f) =
      actPoly A d (Polynomial.binaryFormToPoly d f) := by
  intro M
  refine Polynomial.funext fun x ↦ ?_
  rw [Polynomial.eval_binaryFormToPoly, Polynomial.evalBinaryForm_subst, actPoly_eq_sum]
  change f ⬝ᵥ AlgebraicGeometry.veroneseHom d (M 0 0 * 1 + M 0 1 * x) (M 1 0 * 1 + M 1 1 * x) =
    Polynomial.evalRingHom x _
  rw [dotProduct, map_sum, ← Fin.sum_univ_eq_sum_range _ (d + 1)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [AlgebraicGeometry.veroneseHom_apply, M, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one,
    Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.coeff_binaryFormToPoly, k.isLt, ↓reduceDIte]
  ring

/-- Proposition `prop:GKZ` (Part 2, `preliminaries.tex:120-126`): over any commutative ring `R`,
$\mathrm{Disc}^p(A^{*p} P) = \det(A)^{p(p-1)} \mathrm{Disc}^p(P)$
for all $P \in R[x]_{\le p}$ and $A \in M_2(R)$. -/
theorem discrDeg_actPoly {p : ℕ} {P : R[X]} (hP : P.natDegree ≤ p)
    (A : Matrix (Fin 2) (Fin 2) R) :
    discrDeg p (actPoly A p P) = A.det ^ (p * (p - 1)) * discrDeg p P := by
  cases p with
  | zero => simp
  | succ m =>
    cases m with
    | zero => simp
    | succ n =>
      let S := MvPolynomial (Fin 2 × Fin 2 ⊕ Fin (n + 3)) ℤ
      let AG : Matrix (Fin 2) (Fin 2) S := Matrix.of fun r c ↦ MvPolynomial.X (Sum.inl (r, c))
      let MG : Matrix (Fin 2) (Fin 2) S := !![AG 1 1, AG 1 0; AG 0 1, AG 0 0]
      let fG : Fin (n + 3) → S := fun k ↦ MvPolynomial.X (Sum.inr k)
      let PG : S[X] := Polynomial.binaryFormToPoly (n + 2) fG
      have hdetM : MG.det = AG.det := by
        rw [Matrix.det_fin_two, Matrix.det_fin_two]
        simp only [MG, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
      have hbridge : Polynomial.binaryFormToPoly (n + 2)
          (Polynomial.binaryFormSubst (n + 2) MG fG) = actPoly AG (n + 2) PG :=
        binaryFormToPoly_subst_eq_actPoly (n + 2) AG fG
      have hchar : ((n + 2 : ℕ) : S) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
      have htop_fG : fG (Fin.last (n + 2)) ≠ 0 := MvPolynomial.X_ne_zero _
      have htop_subst : Polynomial.binaryFormSubst (n + 2) MG fG (Fin.last (n + 2)) ≠ 0 := by
        intro h0
        let ev1 : S →+* ℤ := MvPolynomial.eval₂Hom (RingHom.id ℤ) fun
          | Sum.inl (r, c) => if r = c then 1 else 0
          | Sum.inr k => if k = Fin.last (n + 2) then 1 else 0
        have hAG1 : ev1.mapMatrix AG = (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
          ext r c
          simp only [RingHom.mapMatrix_apply, Matrix.map_apply, AG, Matrix.of_apply,
            Matrix.one_apply]
          exact MvPolynomial.eval₂Hom_X' _ _ (Sum.inl (r, c))
        have hPG1 : PG.map ev1 = (X : ℤ[X]) ^ (n + 2) := by
          ext k
          rw [Polynomial.coeff_map, Polynomial.coeff_binaryFormToPoly, Polynomial.coeff_X_pow]
          by_cases hk : k < n + 3
          · rw [dite_eq_left hk]
            change ev1 (MvPolynomial.X (Sum.inr ⟨k, hk⟩)) = _
            rw [MvPolynomial.eval₂Hom_X']
            by_cases hkeq : k = n + 2
            · subst hkeq; simp [Fin.last]
            · simp [show (⟨k, hk⟩ : Fin (n + 3)) ≠ Fin.last (n + 2) from
                fun h ↦ hkeq (congrArg Fin.val h), hkeq]
          · simp [hk, show k ≠ n + 2 by omega]
        have hcoeff := congrArg (fun p : S[X] ↦ p.coeff (n + 2)) hbridge
        rw [Polynomial.coeff_binaryFormToPoly, dite_eq_left (Nat.lt_succ_self _)] at hcoeff
        change Polynomial.binaryFormSubst (n + 2) MG fG (Fin.last (n + 2)) = _ at hcoeff
        have h1 : ev1 ((actPoly AG (n + 2) PG).coeff (n + 2)) = 1 := by
          rw [← Polynomial.coeff_map, map_actPoly, hAG1, hPG1,
            actPoly_one (by simp), Polynomial.coeff_X_pow_self]
        rw [← hcoeff, h0, map_zero] at h1
        exact zero_ne_one h1
      have hdeg_PG : PG.natDegree = n + 2 := le_antisymm
        (Polynomial.natDegree_binaryFormToPoly_le (n + 2) fG)
        (Polynomial.le_natDegree_of_ne_zero (by
          rw [Polynomial.coeff_binaryFormToPoly]; simpa [Fin.last] using htop_fG))
      have hdeg_act : (actPoly AG (n + 2) PG).natDegree = n + 2 := le_antisymm
        (natDegree_actPoly_le AG (n + 2) PG)
        (Polynomial.le_natDegree_of_ne_zero (by
          rw [← hbridge, Polynomial.coeff_binaryFormToPoly]
          simpa [Fin.last] using htop_subst))
      have hS : discrDeg (n + 2) (actPoly AG (n + 2) PG) =
          AG.det ^ ((n + 2) * (n + 1)) * discrDeg (n + 2) PG := by
        have hsub := Polynomial.binaryFormDiscr_subst (by omega : 1 ≤ n + 2) MG fG
        rw [Polynomial.binaryFormDiscr_eq_discr (by omega : 1 ≤ n + 1) hchar _ htop_subst,
          Polynomial.binaryFormDiscr_eq_discr (by omega : 1 ≤ n + 1) hchar fG htop_fG,
          hbridge, ← discrDeg_eq_discr hdeg_act, ← discrDeg_eq_discr hdeg_PG, hdetM,
          show n + 2 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega] at hsub
        have hfac_ne :
            ((-1 : S) ^ ((n + 2) * (n + 1) / 2) * ((n + 2 : ℕ) : S) ^ n) ≠ 0 :=
          mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero _ hchar)
        refine mul_left_cancel₀ hfac_ne ?_
        linear_combination hsub
      let ev : S →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) fun
        | Sum.inl (r, c) => A r c
        | Sum.inr k => P.coeff k.1
      have hAG : ev.mapMatrix AG = A := by
        ext r c; exact MvPolynomial.eval₂Hom_X' _ _ (Sum.inl (r, c))
      have hPG : PG.map ev = P := by
        rw [Polynomial.map_binaryFormToPoly]
        convert binaryFormToPoly_coeff_eq hP using 2
        ext k; exact MvPolynomial.eval₂Hom_X' _ _ (Sum.inr k)
      have hR := congrArg ev hS
      rw [← discrDeg_map, map_actPoly, map_mul, map_pow, RingHom.map_det, ← discrDeg_map,
        hAG, hPG] at hR
      simpa only [Nat.add_sub_cancel] using hR

/-- Proposition `prop:GKZ` (Part 2, $\mathrm{GL}(2, \mathbb{R})$ specialization). -/
theorem discrDeg_actPoly_gl {p : ℕ} {P : ℝ[X]} (hP : P.natDegree ≤ p) (A : GL (Fin 2) ℝ) :
    discrDeg p (actPoly A.1 p P) = A.1.det ^ (p * (p - 1)) * discrDeg p P :=
  discrDeg_actPoly hP A.1

end DiscriminantSemiInvariance

end Papers.arxiv_2411_13300
