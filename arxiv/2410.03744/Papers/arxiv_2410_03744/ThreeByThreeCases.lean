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
public import Papers.arxiv_2410_03744.OvalsAndTriangulation
public import Papers.arxiv_2410_03744.CovalsAndConics
public import Papers.arxiv_2410_03744.CopolarAndGreedy
public import Papers.arxiv_2410_03744.ConjugateMatrix
public import Papers.arxiv_2410_03744.ConjugateIdentities
public import Papers.arxiv_2410_03744.SecondaryPolyFormula
public import Papers.arxiv_2410_03744.MainCovalTheorem
public import Papers.arxiv_2410_03744.PrimalKippenhahnCurve
public import PaperLib.Analysis.Matrix.SchurTriangular
public import Mathlib.Algebra.MvPolynomial.Basic

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases

/-!
# Kippenhahn Correspondence, Proposition `P2`, and Three-by-Three Coval Theory

Formalization of the Kippenhahn dual correspondence remark (§4.1), Proposition `P2` (§1 & §2),
the $A_0$ degree-6 Kippenhahn curve, non-trillipse refutation, and two-term coval (§1), and the
$3 \times 3$ specialization of the main coval theorem (§4.3) from Petr Blaschke's *Coval
description of the boundary of a numerical range and the secondary values of a matrix*
(`arXiv:2410.03744v1`).

## Main declarations

- `Papers.arxiv_2410_03744.kippenhahnMatrix`, `Papers.arxiv_2410_03744.kippenhahnPoly`:
  the line-coordinate dual Kippenhahn pencil $I - x\,\mathrm{Re}(A) - y\,\mathrm{Im}(A)$ and
  dual Kippenhahn polynomial of Remark L1100–1105, and exact correspondence with `pedalMatrix`.
- `Papers.arxiv_2410_03744.proposition_P2`,
  `Papers.arxiv_2410_03744.det_kippenhahn_three_pole_oval`:
  three-pole algebraic oval representation of the primal Kippenhahn curve $C(A)$
  (`kippenhahnCurve A`) and boundary $\partial W(A)$ via the degree-$\le 6$ polynomial
  `primalKippenhahnPoly A` on three non-collinear poles.
- `Papers.arxiv_2410_03744.det_pedalMatrix_fin_three`,
  `Papers.arxiv_2410_03744.secondaryValue_fin_three_eq`,
  `Papers.arxiv_2410_03744.rayleigh_upperTriangular_fin_three_eq`,
  `Papers.arxiv_2410_03744.secondaryValue_mem_numericalRange_fin_three`:
  Corollary `3by3cor`, Schur trace formulas for $t_1, t_2$, explicit secondary value $\chi$,
  and $\chi \in W(A)$ via the Rayleigh quotient of $u = (c_1, -b_2, b_1)$.
- `Papers.arxiv_2410_03744.det_pedalMatrix_A0_matrix`,
  `Papers.arxiv_2410_03744.A0_secondaryValue_mem_numericalRange`:
  exact invariants $t_1(A_0) = 16$, $t_2(A_0) = 75 + 18i$, $\chi(A_0) = (5 + 14i)/16 \in W(A_0)$,
  and the two-term coval of $A_0$.
- `Papers.arxiv_2410_03744.kippenhahnPoly_A0_matrix`,
  `Papers.arxiv_2410_03744.A0_kippenhahnCurve`,
  `Papers.arxiv_2410_03744.eval_primalKippenhahnPoly_A0_matrix`,
  `Papers.arxiv_2410_03744.A0_kippenhahnCurve_of_singularSolution`,
  `Papers.arxiv_2410_03744.A0_frontier_not_trillipse`,
  `Papers.arxiv_2410_03744.not_forall_three_by_three_trillipse`:
  explicit degree-3 line-coordinate Kippenhahn polynomial of $A_0$, its 28-coefficient degree-6
  primal curve `(\ref{n3example})` linked to `primalKippenhahnPoly A0_matrix`, and refutation of
  the $3 \times 3$ trial trillipse conjecture `(\ref{trialtrillipse})`.
- `Papers.arxiv_2410_03744.cardioidMatrix3`,
  `Papers.arxiv_2410_03744.det_pedalMatrix_cardioidMatrix3`:
  general Schur characterization and explicit matrix realization of the cardioid
  $4p(a)^3 = 27a^2 p$.
- `Papers.arxiv_2410_03744.det_pedalMatrix_fin_three_of_secondaryValue_eq_eig`,
  `Papers.arxiv_2410_03744.innerlines3`,
  `Papers.arxiv_2410_03744.exists_line_through_secondaryValue_and_eig_det_zero`:
  eigenvalue annihilation when $\chi = \lambda_1$ and the three tangent lines through $\chi$.

## Source correspondence

- `covalnumrange3rev.tex` (`arXiv:2410.03744v1`): trial trillipse refutation
  `\label{trialtrillipse}` and Kippenhahn curve `\label{n3example}` (L167–198), Proposition
  `\label{P2}` (L205–210, L353–355), $A_0$ coval (L241–244), Kippenhahn Remark (L1090–1105),
  Corollary `\label{3by3cor}` (L1578–1664), Cardioid Example (L1665–1709), Corollary (L1713–1719),
  and Corollary `\label{innerlines3}` (L1746–1755).

## Formalization Notes

None in the results formalized in this module; see `Papers/arxiv_2410_03744/README.md`
(`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2410_03744

open Complex Matrix
open scoped ComplexOrder InnerProductSpace

/-! ### Kippenhahn Correspondence Remark (§4.1) -/

section KippenhahnCorrespondence

/-- The Hermitian Kippenhahn pencil $I - x\,\mathrm{Re}(A) - y\,\mathrm{Im}(A)$. -/
def kippenhahnMatrix {n : Type*} [DecidableEq n] (A : Matrix n n ℂ) (x y : ℝ) :
    Matrix n n ℂ :=
  (1 : Matrix n n ℂ) - (x : ℂ) • realPartMatrix A - (y : ℂ) • imagPartMatrix A

/-- Definitional expansion of `kippenhahnMatrix`. -/
theorem kippenhahnMatrix_def {n : Type*} [DecidableEq n] (A : Matrix n n ℂ) (x y : ℝ) :
    kippenhahnMatrix A x y =
      (1 : Matrix n n ℂ) - (x : ℂ) • realPartMatrix A - (y : ℂ) • imagPartMatrix A := by
  rfl

@[simp]
theorem kippenhahnMatrix_zero_zero {n : Type*} [DecidableEq n] (A : Matrix n n ℂ) :
    kippenhahnMatrix A 0 0 = 1 := by
  rw [kippenhahnMatrix_def]
  simp

/-- `kippenhahnMatrix A x y` is Hermitian for all real `x, y`. -/
theorem isHermitian_kippenhahnMatrix {n : Type*} [DecidableEq n] (A : Matrix n n ℂ)
    (x y : ℝ) :
    (kippenhahnMatrix A x y).IsHermitian := by
  rw [IsHermitian, kippenhahnMatrix_def, conjTranspose_sub, conjTranspose_sub, conjTranspose_one,
    conjTranspose_smul, conjTranspose_smul, (isHermitian_realPartMatrix A).eq,
    (isHermitian_imagPartMatrix A).eq, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]

/-- The determinant of `kippenhahnMatrix A x y` has vanishing imaginary part. -/
theorem det_kippenhahnMatrix_im {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (x y : ℝ) :
    (kippenhahnMatrix A x y).det.im = 0 := by
  have hstar : star (kippenhahnMatrix A x y).det = (kippenhahnMatrix A x y).det := by
    rw [← Matrix.det_conjTranspose, (isHermitian_kippenhahnMatrix A x y).eq]
  have him := congrArg Complex.im hstar
  simp only [Complex.star_def, Complex.conj_im] at him; linarith

/-- Complex-coefficient determinant polynomial
$\det(I - X_0\,\mathrm{Re}(A) - X_1\,\mathrm{Im}(A))$. -/
def kippenhahnPolyComplex {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    MvPolynomial (Fin 2) ℂ :=
  Matrix.det ((1 : Matrix n n (MvPolynomial (Fin 2) ℂ)) -
    (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) •
      (realPartMatrix A).map MvPolynomial.C -
    (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) •
      (imagPartMatrix A).map MvPolynomial.C)

/-- Definitional expansion of `kippenhahnPolyComplex`. -/
theorem kippenhahnPolyComplex_def {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    kippenhahnPolyComplex A =
      Matrix.det ((1 : Matrix n n (MvPolynomial (Fin 2) ℂ)) -
        (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) •
          (realPartMatrix A).map MvPolynomial.C -
        (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) •
          (imagPartMatrix A).map MvPolynomial.C) := by
  rfl

/-- Real-coefficient Kippenhahn polynomial of `A`, obtained by taking real parts of the
coefficients of $\det(I - X_0\,\mathrm{Re}(A) - X_1\,\mathrm{Im}(A))$. -/
def kippenhahnPoly {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    MvPolynomial (Fin 2) ℝ :=
  ∑ d ∈ (kippenhahnPolyComplex A).support,
    MvPolynomial.monomial d ((kippenhahnPolyComplex A).coeff d).re

/-- Definitional expansion of `kippenhahnPoly`. -/
theorem kippenhahnPoly_def {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    kippenhahnPoly A =
      ∑ d ∈ (kippenhahnPolyComplex A).support,
        MvPolynomial.monomial d ((kippenhahnPolyComplex A).coeff d).re := by
  rfl

@[simp]
theorem eval_kippenhahnPolyComplex {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (x y : ℝ) :
    MvPolynomial.eval ![(x : ℂ), (y : ℂ)] (kippenhahnPolyComplex A) =
      (kippenhahnMatrix A x y).det := by
  let φ : MvPolynomial (Fin 2) ℂ →+* ℂ := MvPolynomial.eval ![(x : ℂ), (y : ℂ)]
  rw [kippenhahnPolyComplex_def,
    show MvPolynomial.eval ![(x : ℂ), (y : ℂ)] (Matrix.det _) = φ (Matrix.det _) from rfl,
    RingHom.map_det φ, kippenhahnMatrix_def]
  congr 1; ext i j; by_cases hij : i = j <;> simp [φ, hij]

/-- Evaluating `kippenhahnPoly A` at `![x, y]` equals `(kippenhahnMatrix A x y).det.re`. -/
@[simp]
theorem eval_kippenhahnPoly {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (x y : ℝ) :
    MvPolynomial.eval ![x, y] (kippenhahnPoly A) = (kippenhahnMatrix A x y).det.re := by
  let Pℂ := kippenhahnPolyComplex A
  have hev_c : (kippenhahnMatrix A x y).det =
      ∑ d ∈ Pℂ.support, Pℂ.coeff d * ((d.prod fun i k ↦ (![x, y] i) ^ k : ℝ) : ℂ) := by
    rw [← eval_kippenhahnPolyComplex A x y]
    conv_lhs => rw [show kippenhahnPolyComplex A = Pℂ from rfl, MvPolynomial.as_sum (p := Pℂ)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [MvPolynomial.eval_monomial]; congr 1
    rw [Finsupp.prod, Finsupp.prod, Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by fin_cases i <;> simp
  rw [kippenhahnPoly_def, map_sum, hev_c, Complex.re_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [MvPolynomial.eval_monomial, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]

/-- Evaluating `kippenhahnPoly A` at `(0, 0)` equals `1`. -/
@[simp]
theorem eval_kippenhahnPoly_zero {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    MvPolynomial.eval ![0, 0] (kippenhahnPoly A) = 1 := by
  rw [eval_kippenhahnPoly, kippenhahnMatrix_zero_zero, Matrix.det_one, Complex.one_re]

/-- The real Kippenhahn polynomial of every complex square matrix is nonzero. -/
theorem kippenhahnPoly_ne_zero {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    kippenhahnPoly A ≠ 0 := by
  intro h0
  have h1 := eval_kippenhahnPoly_zero A
  rw [h0, map_zero] at h1; norm_num at h1

/-- Real-part lift of `(kippenhahnMatrix A x y).det` to `kippenhahnPoly A`. -/
theorem det_kippenhahnMatrix_eq_ofReal_eval {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (x y : ℝ) :
    (kippenhahnMatrix A x y).det = (MvPolynomial.eval ![x, y] (kippenhahnPoly A) : ℂ) :=
  Complex.ext (by rw [eval_kippenhahnPoly, Complex.ofReal_re])
    (by rw [det_kippenhahnMatrix_im, Complex.ofReal_im])

/-- Vanishing of `det (kippenhahnMatrix A x y)` is equivalent to vanishing of `kippenhahnPoly A`. -/
theorem det_kippenhahnMatrix_eq_zero_iff_eval_kippenhahnPoly {n : Type*} [Fintype n]
    [DecidableEq n] (A : Matrix n n ℂ) (x y : ℝ) :
    (kippenhahnMatrix A x y).det = 0 ↔ MvPolynomial.eval ![x, y] (kippenhahnPoly A) = 0 := by
  rw [det_kippenhahnMatrix_eq_ofReal_eval, Complex.ofReal_eq_zero]

/-- Algebraic relation between `kippenhahnMatrix` and `pedalMatrix` for `p ≠ 0`:
$I - \frac{\sin\theta}{p}\mathrm{Re}(A) - \frac{-\cos\theta}{p}\mathrm{Im}(A) = p^{-1}\,p(A)$. -/
theorem kippenhahnMatrix_eq_inv_smul_pedalMatrix {n : Type*} [DecidableEq n]
    (A : Matrix n n ℂ) {p : ℝ} (hp : p ≠ 0) (θ : ℝ) :
    kippenhahnMatrix A (Real.sin θ / p) (-Real.cos θ / p) =
      (p⁻¹ : ℂ) • pedalMatrix p θ A := by
  rw [kippenhahnMatrix_def, pedalMatrix_eq_realPart_imagPart]
  have hpC : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, Complex.ofReal_div, Complex.ofReal_neg]
    field_simp [hpC]; ring
  · simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hij,
      smul_eq_mul, Complex.ofReal_div, Complex.ofReal_neg]
    field_simp [hpC]; ring

/-- Determinant correspondence between `kippenhahnMatrix` and `pedalMatrix` for `p ≠ 0`. -/
theorem det_kippenhahnMatrix_eq_det_pedalMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) {p : ℝ} (hp : p ≠ 0) (θ : ℝ) :
    (kippenhahnMatrix A (Real.sin θ / p) (-Real.cos θ / p)).det =
      (p : ℂ)⁻¹ ^ Fintype.card n * (pedalMatrix p θ A).det := by
  rw [kippenhahnMatrix_eq_inv_smul_pedalMatrix A hp θ, Matrix.det_smul]

/-- Dual curve equivalence for `p ≠ 0`: `det (pedalMatrix p θ A) = 0` iff
`det (kippenhahnMatrix A (sin θ / p) (-cos θ / p)) = 0`. -/
theorem det_pedalMatrix_eq_zero_iff_kippenhahnMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) {p : ℝ} (hp : p ≠ 0) (θ : ℝ) :
    (pedalMatrix p θ A).det = 0 ↔
      (kippenhahnMatrix A (Real.sin θ / p) (-Real.cos θ / p)).det = 0 := by
  have hfac : (p : ℂ)⁻¹ ^ Fintype.card n ≠ 0 :=
    pow_ne_zero _ (inv_ne_zero (Complex.ofReal_ne_zero.mpr hp))
  rw [det_kippenhahnMatrix_eq_det_pedalMatrix A hp θ, mul_eq_zero, or_iff_right hfac]

/-- Inverse correspondence from any nonzero point `(x, y) ≠ (0, 0)` to pedal parameters
`(p, θ)` with `0 < p`, `sin θ / p = x`, and `-cos θ / p = y`. -/
theorem exists_pedal_of_kippenhahn_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) {x y : ℝ} (hxy : x ≠ 0 ∨ y ≠ 0) :
    ∃ p θ : ℝ, 0 < p ∧ Real.sin θ / p = x ∧ -Real.cos θ / p = y ∧
      (kippenhahnMatrix A x y).det = (p : ℂ)⁻¹ ^ Fintype.card n * (pedalMatrix p θ A).det ∧
      ((kippenhahnMatrix A x y).det = 0 ↔ (pedalMatrix p θ A).det = 0) := by
  let w : ℂ := ⟨-y, x⟩
  have hw : w ≠ 0 := fun h0 ↦ hxy.elim
    (fun hx ↦ hx (by simpa [w] using congrArg Complex.im h0))
    (fun hy ↦ hy (by simpa [w] using neg_eq_zero.mp (congrArg Complex.re h0)))
  let θ : ℝ := Complex.arg w; let p : ℝ := ‖w‖⁻¹
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hp_pos : 0 < p := inv_pos.mpr hnorm_pos
  have hsin : Real.sin θ / p = x := by
    dsimp only [θ, p]; rw [Complex.sin_arg, show w.im = x from rfl]; field_simp [hnorm_pos.ne']
  have hcos : -Real.cos θ / p = y := by
    dsimp only [θ, p]; rw [Complex.cos_arg hw, show w.re = -y from rfl]
    field_simp [hnorm_pos.ne']
  refine ⟨p, θ, hp_pos, hsin, hcos, ?_, ?_⟩
  · simpa [hsin, hcos] using det_kippenhahnMatrix_eq_det_pedalMatrix A hp_pos.ne' θ
  · simpa [hsin, hcos] using (det_pedalMatrix_eq_zero_iff_kippenhahnMatrix A hp_pos.ne' θ).symm

end KippenhahnCorrespondence

/-! ### Proposition `P2` (§1 & §2) -/

section PropositionP2

/-- Algebraic three-pole oval description of the primal Kippenhahn curve `kippenhahnCurve A` and
`frontier A.numericalRange` for any $3 \times 3$ matrix `A` with simple spectrum and any three
non-collinear poles `a, b, c`. -/
theorem det_kippenhahn_three_pole_oval (A : Matrix (Fin 3) (Fin 3) ℂ)
    (hnd : A.charpoly.roots.Nodup) {a b c : ℂ} (hnc : ¬ Collinear ℝ ({a, b, c} : Set ℂ)) :
    ∃ f : MvPolynomial (Fin 3) ℝ,
      IsAlgebraicOval (kippenhahnCurve A) ![a, b, c] f ∧
        IsAlgebraicOval (frontier A.numericalRange) ![a, b, c] f := by
  obtain ⟨f, hf, hev⟩ :=
    algebraicOval_of_mvPolynomial (primalKippenhahnPoly A) (primalKippenhahnPoly_ne_zero hnd) hnc
  exact ⟨f, isAlgebraicOval_iff.mpr ⟨hf, fun z hz ↦
      (hev z).trans (eval_primalKippenhahnPoly_eq_zero_of_mem_kippenhahnCurve A hz)⟩,
    isAlgebraicOval_iff.mpr ⟨hf, fun z hz ↦
      (hev z).trans (eval_primalKippenhahnPoly_eq_zero_of_mem_frontier_numericalRange A hz)⟩⟩

/-- **Proposition `P2`**: for any $3 \times 3$ complex matrix `A` with non-collinear eigenvalues
`a, b, c`, there exists a nonzero three-variable real polynomial `f` describing `kippenhahnCurve A`
and `frontier A.numericalRange` as three-pole algebraic ovals agreeing with
`primalKippenhahnPoly A`. -/
theorem proposition_P2 (A : Matrix (Fin 3) (Fin 3) ℂ) {a b c : ℂ}
    (heig : A.charpoly.roots = {a, b, c}) (hnc : ¬ Collinear ℝ ({a, b, c} : Set ℂ)) :
    ∃ f : MvPolynomial (Fin 3) ℝ,
      IsAlgebraicOval (kippenhahnCurve A) ![a, b, c] f ∧
        IsAlgebraicOval (frontier A.numericalRange) ![a, b, c] f ∧
        ∀ z : ℂ, MvPolynomial.eval (fun j ↦ ovalDist z (![a, b, c] j)) f =
          MvPolynomial.eval ![z.re, z.im] (primalKippenhahnPoly A) := by
  have htri : tripleAreaDet a b c ≠ 0 :=
    mt (collinear_complex_iff_tripleAreaDet_eq_zero a b c).mpr hnc
  have hab : a ≠ b := fun h ↦ htri (by subst h; rw [tripleAreaDet_def]; ring)
  have hac : a ≠ c := fun h ↦ htri (by subst h; rw [tripleAreaDet_def]; ring)
  have hbc : b ≠ c := fun h ↦ htri (by subst h; rw [tripleAreaDet_def]; ring)
  have hnd : A.charpoly.roots.Nodup := by
    rw [heig]
    exact Multiset.nodup_cons.mpr ⟨by simp [hab, hac],
      Multiset.nodup_cons.mpr ⟨by simp [hbc], Multiset.nodup_singleton c⟩⟩
  obtain ⟨f, hf, hev⟩ :=
    algebraicOval_of_mvPolynomial (primalKippenhahnPoly A) (primalKippenhahnPoly_ne_zero hnd) hnc
  exact ⟨f, isAlgebraicOval_iff.mpr ⟨hf, fun z hz ↦
      (hev z).trans (eval_primalKippenhahnPoly_eq_zero_of_mem_kippenhahnCurve A hz)⟩,
    isAlgebraicOval_iff.mpr ⟨hf, fun z hz ↦
      (hev z).trans (eval_primalKippenhahnPoly_eq_zero_of_mem_frontier_numericalRange A hz)⟩, hev⟩

end PropositionP2

/-! ### Corollary `3by3cor`: $3 \times 3$ Coval Formula and Secondary Value (§4.3) -/

section ThreeByThreeCoval

private lemma sum_strictUpper_fin_three (f : Fin 3 × Fin 3 → ℝ) :
    (∑ p ∈ Finset.univ.filter (fun p : Fin 3 × Fin 3 ↦ p.1 < p.2), f p) =
      f (0, 1) + f (0, 2) + f (1, 2) := by
  have hset : Finset.univ.filter (fun p : Fin 3 × Fin 3 ↦ p.1 < p.2) =
      {(0, 1), (0, 2), (1, 2)} := by decide
  rw [hset, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; ring

private lemma ofReal_norm_sq_eq_mul_star (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj]

private lemma roots_charpoly_eq_map_diag_of_isUpperTriangular {n : Type*} [Fintype n]
    [LinearOrder n] {T : Matrix n n ℂ} (hT : T.IsUpperTriangular) :
    T.charpoly.roots = Finset.univ.val.map fun i : n ↦ T i i := by
  have h1 : (1 : Matrix n n ℂ) ∈ unitaryGroup n ℂ := Submonoid.one_mem _
  have hT1 : (star (1 : Matrix n n ℂ) * T * 1).IsUpperTriangular := by simpa using hT
  simpa using Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular h1 hT1

/-- Explicit Schur formula for $t_1(T)$ of an upper-triangular $3 \times 3$ matrix `T`
with any matrix conjugate `Tbar` satisfying `IsConjugateMatrix T Tbar`:
$t_1(T) = |b_1|^2 + |b_2|^2 + |c_1|^2$. -/
theorem nonNormalityTrace_one_upperTriangular_fin_three {T Tbar : Matrix (Fin 3) (Fin 3) ℂ}
    (hT : T.IsUpperTriangular) (hconj : IsConjugateMatrix T Tbar) :
    nonNormalityTrace 1 T Tbar =
      ((‖T 0 1‖ ^ 2 + ‖T 0 2‖ ^ 2 + ‖T 1 2‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : (1 : Matrix (Fin 3) (Fin 3) ℂ) ∈ unitaryGroup (Fin 3) ℂ := Submonoid.one_mem _
  have hT1 : (star (1 : Matrix (Fin 3) (Fin 3) ℂ) * T * 1).IsUpperTriangular := by simpa using hT
  rw [nonNormalityTrace_one_eq_normalityDepartureSq hconj,
    Matrix.normalityDepartureSq_eq_sum_strictUpper h1 hT1]
  simp only [star_one, Matrix.one_mul, Matrix.mul_one, sum_strictUpper_fin_three]

/-- Explicit Schur formula for $t_2(T)$ of an upper-triangular $3 \times 3$ matrix `T`
with any matrix conjugate `Tbar` satisfying `IsConjugateMatrix T Tbar`:
$t_2(T) = |b_1|^2 (\lambda_1 + \lambda_2) + |b_2|^2 (\lambda_1 + \lambda_3) +
|c_1|^2 (\lambda_2 + \lambda_3) + \bar{b}_2 b_1 c_1$. -/
theorem nonNormalityTrace_two_upperTriangular_fin_three {T Tbar : Matrix (Fin 3) (Fin 3) ℂ}
    (hT : T.IsUpperTriangular) (hconj : IsConjugateMatrix T Tbar) :
    nonNormalityTrace 2 T Tbar =
      ((‖T 0 1‖ ^ 2 : ℝ) : ℂ) * (T 0 0 + T 1 1) +
        ((‖T 0 2‖ ^ 2 : ℝ) : ℂ) * (T 0 0 + T 2 2) +
        ((‖T 1 2‖ ^ 2 : ℝ) : ℂ) * (T 1 1 + T 2 2) +
        star (T 0 2) * T 0 1 * T 1 2 := by
  have h10 : T 1 0 = 0 := hT (by decide : (0 : Fin 3) < 1)
  have h20 : T 2 0 = 0 := hT (by decide : (0 : Fin 3) < 2)
  have h21 : T 2 1 = 0 := hT (by decide : (1 : Fin 3) < 2)
  have hconj_tr : (T ^ 2 * Tbar).trace =
      T 0 0 ^ 2 * star (T 0 0) + T 1 1 ^ 2 * star (T 1 1) + T 2 2 ^ 2 * star (T 2 2) := by
    rw [trace_pow_mul_isConjugateMatrix hconj 2,
      roots_charpoly_eq_map_diag_of_isUpperTriangular hT, Multiset.map_map,
      ← Finset.sum_eq_multiset_sum, Fin.sum_univ_three]; rfl
  have hstar_tr : (T ^ 2 * Tᴴ).trace =
      T 0 0 ^ 2 * star (T 0 0) + T 1 1 ^ 2 * star (T 1 1) + T 2 2 ^ 2 * star (T 2 2) +
        T 0 1 * star (T 0 1) * (T 0 0 + T 1 1) + T 0 2 * star (T 0 2) * (T 0 0 + T 2 2) +
        T 1 2 * star (T 1 2) * (T 1 1 + T 2 2) + star (T 0 2) * T 0 1 * T 1 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, sq, Matrix.mul_apply, conjTranspose_apply,
      Fin.sum_univ_three, h10, h20, h21, zero_mul, mul_zero, add_zero, zero_add]; ring
  rw [nonNormalityTrace_def, Matrix.mul_sub, Matrix.trace_sub, hconj_tr, hstar_tr,
    ofReal_norm_sq_eq_mul_star (T 0 1), ofReal_norm_sq_eq_mul_star (T 0 2),
    ofReal_norm_sq_eq_mul_star (T 1 2)]
  ring

/-- Invariance of `nonNormalityTrace` under unitary similarity `star U * A * U`. -/
theorem nonNormalityTrace_conj_unitary {n : Type*} [Fintype n] [DecidableEq n]
    {A Abar U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) (k : ℕ) :
    nonNormalityTrace k (star U * A * U) (star U * Abar * U) = nonNormalityTrace k A Abar := by
  have hU_right : U * star U = 1 := mem_unitaryGroup_iff.mp hU
  have hU_left : star U * U = 1 := mem_unitaryGroup_iff'.mp hU
  have hpow : (star U * A * U) ^ k = star U * A ^ k * U := by
    induction k with
    | zero => simp [hU_left]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U (star U), hU_right, Matrix.one_mul]
  have hstar : (star U * A * U)ᴴ = star U * Aᴴ * U := by
    simp [star_eq_conjTranspose, Matrix.mul_assoc]
  rw [nonNormalityTrace_def, nonNormalityTrace_def, hpow, hstar]
  have hsub : star U * Aᴴ * U - star U * Abar * U = star U * (Aᴴ - Abar) * U := by
    simp only [Matrix.mul_sub, Matrix.sub_mul]
  have hprod : (star U * A ^ k * U) * (star U * (Aᴴ - Abar) * U) =
      star U * (A ^ k * (Aᴴ - Abar)) * U := by
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc U (star U), hU_right, Matrix.one_mul]
  rw [hsub, hprod, Matrix.trace_mul_cycle, hU_right, Matrix.one_mul]

/-- Unique root formula for the $3 \times 3$ secondary polynomial when `A` is non-normal:
`eval x (secondaryPoly A Abar) = 0 ↔ x = A.trace - t₂(A) / t₁(A)`. -/
theorem secondaryValue_fin_three_eq {A Abar : Matrix (Fin 3) (Fin 3) ℂ}
    (hconj : IsConjugateMatrix A Abar) (hnot : ¬ IsStarNormal A) (x : ℂ) :
    (secondaryPoly A Abar).eval x = 0 ↔
      x = A.trace - nonNormalityTrace 2 A Abar / nonNormalityTrace 1 A Abar := by
  have ht1 : nonNormalityTrace 1 A Abar ≠ 0 := by
    rwa [Ne, nonNormalityTrace_one_eq_zero_iff_isStarNormal hconj]
  rw [eval_secondaryPoly_fin_three hconj x, elemSymm_one A]
  refine ⟨fun hx ↦ ?_, fun hx ↦ by rw [hx]; field_simp [ht1]; ring⟩
  have hx' : x - A.trace = -nonNormalityTrace 2 A Abar / nonNormalityTrace 1 A Abar := by
    rw [eq_div_iff ht1]; linear_combination hx
  linear_combination hx'

/-- **Corollary `3by3cor` (general $3 \times 3$ coval expansion)**:
for every $A \in M_3(\mathbb{C})$, there exist eigenvalues `eig : Fin 3 → ℂ` and a secondary
value `χ : ℂ` (root of `secondaryPoly`) such that
$\det(p(A)) = \prod_{j=0}^2 p(\lambda_j) - \frac{\Delta_{\mathrm{F}}^2(A)}{4}\,p(\chi)$. -/
theorem det_pedalMatrix_fin_three (A : Matrix (Fin 3) (Fin 3) ℂ) :
    ∃ (eig : Fin 3 → ℂ) (χ : ℂ),
      A.charpoly.roots = Finset.univ.val.map eig ∧
      (∀ (Abar : Matrix (Fin 3) (Fin 3) ℂ), IsConjugateMatrix A Abar →
        (secondaryPoly A Abar).eval χ = 0) ∧
      (∀ p θ : ℝ,
        (pedalMatrix p θ A).det =
          (∏ j : Fin 3, (pedalCoord p θ (eig j) : ℂ)) -
            (A.normalityDepartureSq : ℂ) / 4 * (pedalCoord p θ χ : ℂ)) := by
  obtain ⟨eig, χvec, _, _, heig, _, hχ, hdet, _⟩ :=
    coval_expansion_maint A (by decide : 2 ≤ Fintype.card (Fin 3))
  let i0 : Fin (Fintype.card (Fin 3) - 2) := ⟨0, by decide⟩
  refine ⟨eig, χvec i0, heig, fun Abar hconj ↦ hχ Abar hconj i0, fun p θ ↦ ?_⟩
  have hχprod : (∏ j : Fin (Fintype.card (Fin 3) - 2), (pedalCoord p θ (χvec j) : ℂ)) =
      (pedalCoord p θ (χvec i0) : ℂ) :=
    Finset.prod_eq_single i0 (fun j _ hj ↦ by
      exfalso; apply hj; refine Fin.ext ?_
      have hlt := j.isLt; simp only [Fintype.card_fin] at hlt; change j.val = 0; omega)
      (fun h ↦ absurd (Finset.mem_univ _) h)
  have heq := hdet p θ
  rw [show Finset.Icc 2 (Fintype.card (Fin 3) / 2) = ∅ by decide, Finset.sum_empty, add_zero,
    hχprod] at heq
  exact heq

/-- Non-normal `3by3cor` determinant expansion for any eigenvalue enumeration `eig` of `A`,
explicitly expressing the secondary value as `A.trace - t₂(A) / t₁(A)`. -/
theorem det_pedalMatrix_fin_three_of_roots {A Abar : Matrix (Fin 3) (Fin 3) ℂ}
    (hconj : IsConjugateMatrix A Abar) (hnot : ¬ IsStarNormal A)
    {eig : Fin 3 → ℂ} (heig : A.charpoly.roots = Finset.univ.val.map eig) (p θ : ℝ) :
    (pedalMatrix p θ A).det =
      (∏ j : Fin 3, (pedalCoord p θ (eig j) : ℂ)) -
        nonNormalityTrace 1 A Abar / 4 *
          (pedalCoord p θ
            (A.trace - nonNormalityTrace 2 A Abar / nonNormalityTrace 1 A Abar) : ℂ) := by
  obtain ⟨eig₀, χ₀, heig₀, hχ₀, hdet₀⟩ := det_pedalMatrix_fin_three A
  have hχ_eq : χ₀ = A.trace - nonNormalityTrace 2 A Abar / nonNormalityTrace 1 A Abar :=
    (secondaryValue_fin_three_eq hconj hnot χ₀).mp (hχ₀ Abar hconj)
  have hprod_eq : (∏ j : Fin 3, (pedalCoord p θ (eig₀ j) : ℂ)) =
      ∏ j : Fin 3, (pedalCoord p θ (eig j) : ℂ) := by
    have hmap := congrArg (fun m : Multiset ℂ ↦ (m.map fun z ↦ (pedalCoord p θ z : ℂ)).prod)
      (heig₀.symm.trans heig)
    rw [Finset.prod_eq_multiset_prod, Finset.prod_eq_multiset_prod]
    simpa only [Multiset.map_map, Function.comp_def] using hmap
  rw [hdet₀ p θ, hprod_eq, hχ_eq, nonNormalityTrace_one_eq_normalityDepartureSq hconj]

/-- Unitary upper-triangular Rayleigh quotient formula: for upper-triangular non-normal `T`,
the vector $u = (c_1, -b_2, b_1)$ is nonzero and has Rayleigh quotient
$\frac{u^* T u}{u^* u} = \mathrm{tr}(T) - \frac{t_2(T)}{t_1(T)}$. -/
theorem rayleigh_upperTriangular_fin_three_eq {T Tbar : Matrix (Fin 3) (Fin 3) ℂ}
    (hT : T.IsUpperTriangular) (hconj : IsConjugateMatrix T Tbar) (hnot : ¬ IsStarNormal T) :
    let u : Fin 3 → ℂ := ![T 1 2, -T 0 2, T 0 1]
    u ≠ 0 ∧ (star u ⬝ᵥ T *ᵥ u) / (star u ⬝ᵥ u) =
      T.trace - nonNormalityTrace 2 T Tbar / nonNormalityTrace 1 T Tbar := by
  intro u
  have h10 : T 1 0 = 0 := hT (by decide : (0 : Fin 3) < 1)
  have h20 : T 2 0 = 0 := hT (by decide : (0 : Fin 3) < 2)
  have h21 : T 2 1 = 0 := hT (by decide : (1 : Fin 3) < 2)
  have ht1 : nonNormalityTrace 1 T Tbar =
      ((‖T 0 1‖ ^ 2 + ‖T 0 2‖ ^ 2 + ‖T 1 2‖ ^ 2 : ℝ) : ℂ) :=
    nonNormalityTrace_one_upperTriangular_fin_three hT hconj
  have ht1_ne : nonNormalityTrace 1 T Tbar ≠ 0 := by
    rwa [Ne, nonNormalityTrace_one_eq_zero_iff_isStarNormal hconj]
  have hden : star u ⬝ᵥ u = nonNormalityTrace 1 T Tbar := by
    rw [ht1, dotProduct, Fin.sum_univ_three]
    simp only [Complex.ofReal_add, Pi.star_apply, u, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, star_neg]
    rw [ofReal_norm_sq_eq_mul_star (T 0 1), ofReal_norm_sq_eq_mul_star (T 0 2),
      ofReal_norm_sq_eq_mul_star (T 1 2)]; ring
  have hu_ne : u ≠ 0 := fun hu0 ↦ ht1_ne (by rw [← hden, hu0]; simp)
  refine ⟨hu_ne, ?_⟩
  have hnum : star u ⬝ᵥ T *ᵥ u =
      T.trace * nonNormalityTrace 1 T Tbar - nonNormalityTrace 2 T Tbar := by
    rw [ht1, nonNormalityTrace_two_upperTriangular_fin_three hT hconj, Matrix.trace,
      dotProduct, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Complex.ofReal_add, Matrix.diag_apply, mulVec, dotProduct, Fin.sum_univ_three,
      Pi.star_apply, u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, h10, h20, h21, zero_mul, add_zero, star_neg]
    rw [ofReal_norm_sq_eq_mul_star (T 0 1), ofReal_norm_sq_eq_mul_star (T 0 2),
      ofReal_norm_sq_eq_mul_star (T 1 2)]; ring
  rw [hnum, hden]; field_simp [ht1_ne]

/-- **Secondary value lies in the numerical range (`chiinWA`)**:
for any non-normal $3 \times 3$ complex matrix `A`, the secondary value
$\chi = \mathrm{tr}(A) - t_2(A)/t_1(A)$ belongs to $W(A)$. -/
theorem secondaryValue_mem_numericalRange_fin_three {A Abar : Matrix (Fin 3) (Fin 3) ℂ}
    (hconj : IsConjugateMatrix A Abar) (hnot : ¬ IsStarNormal A) :
    A.trace - nonNormalityTrace 2 A Abar / nonNormalityTrace 1 A Abar ∈ A.numericalRange := by
  obtain ⟨U, hU, hT⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular A
  let T := star U * A * U; let Tbar := star U * Abar * U
  have hU_right : U * star U = 1 := mem_unitaryGroup_iff.mp hU
  have hconjT : IsConjugateMatrix T Tbar := isConjugateMatrix_conj_unitary hconj hU
  have ht1_eq : nonNormalityTrace 1 T Tbar = nonNormalityTrace 1 A Abar :=
    nonNormalityTrace_conj_unitary hU 1
  have ht2_eq : nonNormalityTrace 2 T Tbar = nonNormalityTrace 2 A Abar :=
    nonNormalityTrace_conj_unitary hU 2
  have htr_eq : T.trace = A.trace := by
    rw [show T = star U * A * U from rfl, Matrix.trace_mul_cycle, hU_right, Matrix.one_mul]
  have hnotT : ¬ IsStarNormal T := fun hnormT ↦ hnot <| by
    rwa [← nonNormalityTrace_one_eq_zero_iff_isStarNormal hconj, ← ht1_eq,
      nonNormalityTrace_one_eq_zero_iff_isStarNormal hconjT]
  obtain ⟨hu_ne, hray⟩ := rayleigh_upperTriangular_fin_three_eq hT hconjT hnotT
  have hmemT : T.trace - nonNormalityTrace 2 T Tbar / nonNormalityTrace 1 T Tbar ∈
      T.numericalRange := (mem_numericalRange_iff_rayleighQuotient T _).mpr ⟨_, hu_ne, hray⟩
  rw [htr_eq, ht1_eq, ht2_eq] at hmemT
  rwa [show T = Uᴴ * A * U from rfl, Matrix.numericalRange_conjTranspose_mul_mul_unitary hU A]
    at hmemT

end ThreeByThreeCoval

/-! ### Example `A₀` Two-Term Coval (§1) -/

section A0CovalExample

/-- `A0_matrix` is upper triangular. -/
theorem isUpperTriangular_A0_matrix : A0_matrix.IsUpperTriangular := by
  intro i j hji
  change j < i at hji
  rw [A0_matrix_def]
  fin_cases i <;> fin_cases j <;> simp_all

/-- Trace of `A0_matrix`: $\mathrm{tr}(A_0) = 5 + 2i$. -/
theorem trace_A0_matrix : A0_matrix.trace = 5 + 2 * Complex.I := by
  have h00 : A0_matrix 0 0 = 1 + Complex.I := by rw [A0_matrix_def]; rfl
  have h11 : A0_matrix 1 1 = 5 - Complex.I := by rw [A0_matrix_def]; rfl
  have h22 : A0_matrix 2 2 = -1 + 2 * Complex.I := by rw [A0_matrix_def]; rfl
  rw [Matrix.trace, Fin.sum_univ_three, Matrix.diag_apply, Matrix.diag_apply, Matrix.diag_apply,
    h00, h11, h22]
  ring

/-- Eigenvalues of `A0_matrix` as characteristic polynomial roots: `![1 + I, 5 - I, -1 + 2 * I]`. -/
theorem roots_charpoly_A0_matrix :
    A0_matrix.charpoly.roots =
      Finset.univ.val.map ![1 + Complex.I, 5 - Complex.I, -1 + 2 * Complex.I] := by
  rw [roots_charpoly_eq_map_diag_of_isUpperTriangular isUpperTriangular_A0_matrix]
  congr 1; ext i; rw [A0_matrix_def]; fin_cases i <;> rfl

private lemma A0_matrix_entries :
    A0_matrix 0 0 = 1 + Complex.I ∧ A0_matrix 1 1 = 5 - Complex.I ∧
      A0_matrix 2 2 = -1 + 2 * Complex.I ∧ A0_matrix 0 1 = 2 + Complex.I ∧
      A0_matrix 0 2 = 1 ∧ A0_matrix 1 2 = 3 + Complex.I := by
  rw [A0_matrix_def]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- First non-normality trace of `A0_matrix`: $t_1(A_0) = 16$. -/
theorem nonNormalityTrace_one_A0_matrix {Abar : Matrix (Fin 3) (Fin 3) ℂ}
    (hconj : IsConjugateMatrix A0_matrix Abar) :
    nonNormalityTrace 1 A0_matrix Abar = 16 := by
  obtain ⟨_, _, _, h01, h02, h12⟩ := A0_matrix_entries
  rw [nonNormalityTrace_one_upperTriangular_fin_three isUpperTriangular_A0_matrix hconj,
    h01, h02, h12]
  have hsq : ‖(2 : ℂ) + Complex.I‖ ^ 2 + ‖(1 : ℂ)‖ ^ 2 + ‖(3 : ℂ) + Complex.I‖ ^ 2 = 16 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
      Complex.add_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im]
    norm_num
  rw [hsq]; norm_num

/-- `A0_matrix` is not normal. -/
theorem not_isStarNormal_A0_matrix : ¬ IsStarNormal A0_matrix := by
  have hconj := isConjugateMatrix_conjugateMatrix A0_matrix
  rw [← nonNormalityTrace_one_eq_zero_iff_isStarNormal hconj, nonNormalityTrace_one_A0_matrix hconj]
  norm_num

/-- Second non-normality trace of `A0_matrix`: $t_2(A_0) = 75 + 18i$. -/
theorem nonNormalityTrace_two_A0_matrix {Abar : Matrix (Fin 3) (Fin 3) ℂ}
    (hconj : IsConjugateMatrix A0_matrix Abar) :
    nonNormalityTrace 2 A0_matrix Abar = 75 + 18 * Complex.I := by
  obtain ⟨h00, h11, h22, h01, h02, h12⟩ := A0_matrix_entries
  rw [nonNormalityTrace_two_upperTriangular_fin_three isUpperTriangular_A0_matrix hconj,
    h00, h11, h22, h01, h02, h12]
  have hns01 : ‖(2 : ℂ) + Complex.I‖ ^ 2 = 5 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.I_re, Complex.I_im]; norm_num
  have hns02 : ‖(1 : ℂ)‖ ^ 2 = 1 := by simp
  have hns12 : ‖(3 : ℂ) + Complex.I‖ ^ 2 = 10 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.I_re, Complex.I_im]; norm_num
  rw [hns01, hns02, hns12]
  apply Complex.ext <;> simp <;> norm_num

/-- The unique secondary value of `A0_matrix` is $\chi(A_0) = \frac{5 + 14i}{16}$. -/
theorem secondaryValue_A0_matrix {Abar : Matrix (Fin 3) (Fin 3) ℂ}
    (hconj : IsConjugateMatrix A0_matrix Abar) :
    A0_matrix.trace - nonNormalityTrace 2 A0_matrix Abar / nonNormalityTrace 1 A0_matrix Abar =
      (5 + 14 * Complex.I) / 16 := by
  rw [trace_A0_matrix, nonNormalityTrace_one_A0_matrix hconj,
    nonNormalityTrace_two_A0_matrix hconj]
  ring

/-- Unique root characterization of `secondaryPoly A0_matrix Abar`:
`eval x (secondaryPoly A0_matrix Abar) = 0 ↔ x = (5 + 14 * I) / 16`. -/
theorem eval_secondaryPoly_A0_matrix_eq_zero_iff {Abar : Matrix (Fin 3) (Fin 3) ℂ}
    (hconj : IsConjugateMatrix A0_matrix Abar) (x : ℂ) :
    (secondaryPoly A0_matrix Abar).eval x = 0 ↔ x = (5 + 14 * Complex.I) / 16 := by
  rw [secondaryValue_fin_three_eq hconj not_isStarNormal_A0_matrix x,
    secondaryValue_A0_matrix hconj]

/-- Exact two-term coval representation of `A0_matrix`:
$\det(p(A_0)) = p(1+i)\,p(5-i)\,p(-1+2i) - 4\,p\left(\frac{5+14i}{16}\right)$. -/
theorem det_pedalMatrix_A0_matrix (p θ : ℝ) :
    (pedalMatrix p θ A0_matrix).det =
      (pedalCoord p θ (1 + Complex.I) : ℂ) *
        (pedalCoord p θ (5 - Complex.I) : ℂ) *
        (pedalCoord p θ (-1 + 2 * Complex.I) : ℂ) -
        4 * (pedalCoord p θ ((5 + 14 * Complex.I) / 16) : ℂ) := by
  have hconj := isConjugateMatrix_conjugateMatrix A0_matrix
  rw [det_pedalMatrix_fin_three_of_roots hconj not_isStarNormal_A0_matrix roots_charpoly_A0_matrix
      p θ,
    secondaryValue_A0_matrix hconj, nonNormalityTrace_one_A0_matrix hconj, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  norm_num

/-- The secondary value $\frac{5 + 14i}{16}$ lies in $W(A_0)$. -/
theorem A0_secondaryValue_mem_numericalRange :
    (5 + 14 * Complex.I) / 16 ∈ A0_matrix.numericalRange := by
  have hconj := isConjugateMatrix_conjugateMatrix A0_matrix
  rw [← secondaryValue_A0_matrix hconj]
  exact secondaryValue_mem_numericalRange_fin_three hconj not_isStarNormal_A0_matrix

end A0CovalExample

/-! ### Cardioid Example (§4.3) -/

section CardioidExample

/-- The $3 \times 3$ upper-triangular matrix realizing the cardioid $4 p(a)^3 = 27 a^2 p$:
$a \begin{pmatrix} 1 & 3 & 3 \\ 0 & 1 & 3 \\ 0 & 0 & 1 \end{pmatrix}$. -/
def cardioidMatrix3 (a : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (a : ℂ) • !![1, 3, 3; 0, 1, 3; 0, 0, 1]

/-- Definitional expansion of `cardioidMatrix3`. -/
theorem cardioidMatrix3_def (a : ℝ) :
    cardioidMatrix3 a = (a : ℂ) • !![1, 3, 3; 0, 1, 3; 0, 0, 1] := by
  rfl

/-- General Schur characterization of $3 \times 3$ matrices producing the cardioid coval:
if `A` is upper triangular with diagonal `(a : ℂ)`, $|b_1|^2 + |b_2|^2 + |c_1|^2 = 27 a^2$,
and $\bar{b}_2 b_1 c_1 = 27 a^3$, then $t_1(A) = 27a^2$, $t_2(A) = 81a^3$, $\chi = 0$ (for `a ≠ 0`),
and $\det(p(A)) = p(a)^3 - \frac{27}{4}a^2 p$. -/
theorem det_pedalMatrix_cardioid_of_upperTriangular {A : Matrix (Fin 3) (Fin 3) ℂ} (a : ℝ)
    (hA : A.IsUpperTriangular) (hdiag : ∀ i : Fin 3, A i i = (a : ℂ))
    (ht1 : ‖A 0 1‖ ^ 2 + ‖A 0 2‖ ^ 2 + ‖A 1 2‖ ^ 2 = 27 * a ^ 2)
    (hcubic : star (A 0 2) * A 0 1 * A 1 2 = ((27 * a ^ 3 : ℝ) : ℂ)) :
    (∀ {Abar : Matrix (Fin 3) (Fin 3) ℂ}, IsConjugateMatrix A Abar →
      nonNormalityTrace 1 A Abar = ((27 * a ^ 2 : ℝ) : ℂ) ∧
      nonNormalityTrace 2 A Abar = ((81 * a ^ 3 : ℝ) : ℂ)) ∧
    (a ≠ 0 → ∀ {Abar : Matrix (Fin 3) (Fin 3) ℂ}, IsConjugateMatrix A Abar →
      A.trace - nonNormalityTrace 2 A Abar / nonNormalityTrace 1 A Abar = 0) ∧
    (∀ p θ : ℝ,
      (pedalMatrix p θ A).det =
        (pedalCoord p θ (a : ℂ) : ℂ) ^ 3 - ((27 * a ^ 2 / 4 : ℝ) : ℂ) * (p : ℂ)) := by
  have htr : A.trace = 3 * (a : ℂ) := by
    rw [Matrix.trace, Fin.sum_univ_three, Matrix.diag_apply, Matrix.diag_apply, Matrix.diag_apply,
      hdiag 0, hdiag 1, hdiag 2]
    ring
  have htraces : ∀ {Abar : Matrix (Fin 3) (Fin 3) ℂ}, IsConjugateMatrix A Abar →
      nonNormalityTrace 1 A Abar = ((27 * a ^ 2 : ℝ) : ℂ) ∧
      nonNormalityTrace 2 A Abar = ((81 * a ^ 3 : ℝ) : ℂ) := fun {Abar} hconj ↦ by
    refine ⟨by rw [nonNormalityTrace_one_upperTriangular_fin_three hA hconj, ht1], ?_⟩
    rw [nonNormalityTrace_two_upperTriangular_fin_three hA hconj, hdiag 0, hdiag 1, hdiag 2, hcubic]
    have hsum : ((‖A 0 1‖ ^ 2 : ℝ) : ℂ) * ((a : ℂ) + (a : ℂ)) +
        ((‖A 0 2‖ ^ 2 : ℝ) : ℂ) * ((a : ℂ) + (a : ℂ)) +
        ((‖A 1 2‖ ^ 2 : ℝ) : ℂ) * ((a : ℂ) + (a : ℂ)) =
        ((‖A 0 1‖ ^ 2 + ‖A 0 2‖ ^ 2 + ‖A 1 2‖ ^ 2 : ℝ) : ℂ) * (2 * (a : ℂ)) := by
      simp only [Complex.ofReal_add]; ring
    rw [hsum, ht1]; push_cast; ring
  have hchi : a ≠ 0 → ∀ {Abar : Matrix (Fin 3) (Fin 3) ℂ}, IsConjugateMatrix A Abar →
      A.trace - nonNormalityTrace 2 A Abar / nonNormalityTrace 1 A Abar = 0 := by
    intro ha Abar hconj
    obtain ⟨h1, h2⟩ := htraces hconj
    rw [htr, h1, h2]
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr ha]; ring
  refine ⟨htraces, hchi, fun p θ ↦ ?_⟩
  have hconj := isConjugateMatrix_conjugateMatrix A
  obtain ⟨h1, _⟩ := htraces hconj
  have hroots : A.charpoly.roots = Finset.univ.val.map fun _ : Fin 3 ↦ (a : ℂ) := by
    simpa [hdiag] using roots_charpoly_eq_map_diag_of_isUpperTriangular hA
  by_cases ha : a = 0
  · subst ha
    have hnorm : IsStarNormal A := by
      rw [← nonNormalityTrace_one_eq_zero_iff_isStarNormal hconj, h1]; norm_num
    rw [det_pedalMatrix_eq_prod_of_isStarNormal hnorm p θ, hroots, Multiset.map_map,
      ← Finset.prod_eq_multiset_prod, Fin.prod_univ_three]
    norm_num; ring
  · have hnot : ¬ IsStarNormal A := by
      rw [← nonNormalityTrace_one_eq_zero_iff_isStarNormal hconj, h1]
      push_cast; exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr ha))
    rw [det_pedalMatrix_fin_three_of_roots hconj hnot hroots p θ, hchi ha hconj, h1,
      pedalCoord_zero, Fin.prod_univ_three]
    push_cast; ring

/-- `cardioidMatrix3 a` is upper triangular for every `a : ℝ`. -/
theorem isUpperTriangular_cardioidMatrix3 (a : ℝ) :
    (cardioidMatrix3 a).IsUpperTriangular := by
  intro i j hji; change j < i at hji; rw [cardioidMatrix3_def]
  fin_cases i <;> fin_cases j <;> simp_all

private lemma cardioidMatrix3_spec (a : ℝ) :
    (∀ i : Fin 3, cardioidMatrix3 a i i = (a : ℂ)) ∧
      ‖cardioidMatrix3 a 0 1‖ ^ 2 + ‖cardioidMatrix3 a 0 2‖ ^ 2 +
        ‖cardioidMatrix3 a 1 2‖ ^ 2 = 27 * a ^ 2 ∧
      star (cardioidMatrix3 a 0 2) * cardioidMatrix3 a 0 1 * cardioidMatrix3 a 1 2 =
        ((27 * a ^ 3 : ℝ) : ℂ) := by
  have hdiag : ∀ i : Fin 3, cardioidMatrix3 a i i = (a : ℂ) := fun i ↦ by
    rw [cardioidMatrix3_def]; fin_cases i <;> simp
  have h01 : cardioidMatrix3 a 0 1 = 3 * (a : ℂ) := by rw [cardioidMatrix3_def]; simp; ring
  have h02 : cardioidMatrix3 a 0 2 = 3 * (a : ℂ) := by rw [cardioidMatrix3_def]; simp; ring
  have h12 : cardioidMatrix3 a 1 2 = 3 * (a : ℂ) := by rw [cardioidMatrix3_def]; simp; ring
  have ht1 : ‖cardioidMatrix3 a 0 1‖ ^ 2 + ‖cardioidMatrix3 a 0 2‖ ^ 2 +
      ‖cardioidMatrix3 a 1 2‖ ^ 2 = 27 * a ^ 2 := by
    rw [h01, h02, h12]
    have hnorm : ‖(3 : ℂ) * (a : ℂ)‖ ^ 2 = 9 * a ^ 2 := by
      rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]; ring
    rw [hnorm]; ring
  have hcubic : star (cardioidMatrix3 a 0 2) * cardioidMatrix3 a 0 1 * cardioidMatrix3 a 1 2 =
      ((27 * a ^ 3 : ℝ) : ℂ) := by
    rw [h01, h02, h12]
    simp only [Complex.star_def, map_mul, map_ofNat, Complex.conj_ofReal]
    push_cast; ring
  exact ⟨hdiag, ht1, hcubic⟩

/-- Determinant coval formula for `cardioidMatrix3 a`:
$\det(p(A)) = p(a)^3 - \frac{27}{4}a^2 p$ for all `a, p, θ : ℝ`. -/
theorem det_pedalMatrix_cardioidMatrix3 (a p θ : ℝ) :
    (pedalMatrix p θ (cardioidMatrix3 a)).det =
      (pedalCoord p θ (a : ℂ) : ℂ) ^ 3 - ((27 * a ^ 2 / 4 : ℝ) : ℂ) * (p : ℂ) := by
  obtain ⟨hdiag, ht1, hcubic⟩ := cardioidMatrix3_spec a
  exact (det_pedalMatrix_cardioid_of_upperTriangular a (isUpperTriangular_cardioidMatrix3 a)
    hdiag ht1 hcubic).2.2 p θ

/-- Zero-determinant characterization of the cardioid curve $4 p(a)^3 = 27 a^2 p$. -/
theorem det_pedalMatrix_cardioidMatrix3_eq_zero_iff (a p θ : ℝ) :
    (pedalMatrix p θ (cardioidMatrix3 a)).det = 0 ↔
      4 * pedalCoord p θ (a : ℂ) ^ 3 = 27 * a ^ 2 * p := by
  rw [det_pedalMatrix_cardioidMatrix3 a p θ, sub_eq_zero,
    show (pedalCoord p θ (a : ℂ) : ℂ) ^ 3 = ((pedalCoord p θ (a : ℂ) ^ 3 : ℝ) : ℂ) by
      push_cast; rfl,
    ← Complex.ofReal_mul, Complex.ofReal_inj]
  constructor <;> intro h <;> linarith

/-- For `a ≠ 0`, `cardioidMatrix3 a` has non-normality traces $t_1 = 27a^2$, $t_2 = 81a^3$,
and secondary value $\chi = 0 \in W(A)$. -/
theorem secondaryValue_cardioidMatrix3 {a : ℝ} (ha : a ≠ 0) :
    (∀ {Abar : Matrix (Fin 3) (Fin 3) ℂ}, IsConjugateMatrix (cardioidMatrix3 a) Abar →
      nonNormalityTrace 1 (cardioidMatrix3 a) Abar = ((27 * a ^ 2 : ℝ) : ℂ) ∧
      nonNormalityTrace 2 (cardioidMatrix3 a) Abar = ((81 * a ^ 3 : ℝ) : ℂ) ∧
      (cardioidMatrix3 a).trace -
        nonNormalityTrace 2 (cardioidMatrix3 a) Abar /
          nonNormalityTrace 1 (cardioidMatrix3 a) Abar = 0) ∧
    (0 : ℂ) ∈ (cardioidMatrix3 a).numericalRange := by
  obtain ⟨hdiag, ht1, hcubic⟩ := cardioidMatrix3_spec a
  obtain ⟨htraces, hchi, _⟩ := det_pedalMatrix_cardioid_of_upperTriangular a
    (isUpperTriangular_cardioidMatrix3 a) hdiag ht1 hcubic
  refine ⟨fun hconj ↦ ⟨(htraces hconj).1, (htraces hconj).2, hchi ha hconj⟩, ?_⟩
  have hconj := isConjugateMatrix_conjugateMatrix (cardioidMatrix3 a)
  have hnot : ¬ IsStarNormal (cardioidMatrix3 a) := by
    rw [← nonNormalityTrace_one_eq_zero_iff_isStarNormal hconj, (htraces hconj).1]
    push_cast; exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr ha))
  rw [← hchi ha hconj]
  exact secondaryValue_mem_numericalRange_fin_three hconj hnot

end CardioidExample

/-! ### Eigenvalue Annihilation and Inner Tangent Lines (`L1713–1719`, `innerlines3`) -/

section EigenvalueAnnihilationAndInnerLines

/-- **Corollary (eigenvalue annihilation)**: when the secondary value $\chi$ equals the
eigenvalue `eig 0`, the $3 \times 3$ pedal determinant factors as
$p(\lambda_0)\bigl(p(\lambda_1)p(\lambda_2) - \frac{\Delta_{\mathrm{F}}^2(A)}{4}\bigr)$. -/
theorem det_pedalMatrix_fin_three_of_secondaryValue_eq_eig {A : Matrix (Fin 3) (Fin 3) ℂ}
    {eig : Fin 3 → ℂ} {χ : ℂ}
    (hdet : ∀ p θ : ℝ,
      (pedalMatrix p θ A).det =
        (∏ j : Fin 3, (pedalCoord p θ (eig j) : ℂ)) -
          (A.normalityDepartureSq : ℂ) / 4 * (pedalCoord p θ χ : ℂ))
    (hχ : χ = eig 0) (p θ : ℝ) :
    (pedalMatrix p θ A).det =
      (pedalCoord p θ (eig 0) : ℂ) *
        ((pedalCoord p θ (eig 1) : ℂ) * (pedalCoord p θ (eig 2) : ℂ) -
          (A.normalityDepartureSq : ℂ) / 4) := by
  rw [hdet p θ, hχ, Fin.prod_univ_three]
  ring

/-- Non-normal form of the eigenvalue-annihilation corollary: if
`(secondaryPoly A Abar).eval (eig 0) = 0`, then
$\det(p(A)) = p(\lambda_0)\bigl(p(\lambda_1)p(\lambda_2) - \frac{t_1(A)}{4}\bigr)$. -/
theorem det_pedalMatrix_fin_three_of_eval_secondaryPoly_eig_zero
    {A Abar : Matrix (Fin 3) (Fin 3) ℂ} (hconj : IsConjugateMatrix A Abar)
    (hnot : ¬ IsStarNormal A) {eig : Fin 3 → ℂ}
    (heig : A.charpoly.roots = Finset.univ.val.map eig)
    (hroot : (secondaryPoly A Abar).eval (eig 0) = 0) (p θ : ℝ) :
    (pedalMatrix p θ A).det =
      (pedalCoord p θ (eig 0) : ℂ) *
        ((pedalCoord p θ (eig 1) : ℂ) * (pedalCoord p θ (eig 2) : ℂ) -
          nonNormalityTrace 1 A Abar / 4) := by
  have hχ : A.trace - nonNormalityTrace 2 A Abar / nonNormalityTrace 1 A Abar = eig 0 :=
    ((secondaryValue_fin_three_eq hconj hnot (eig 0)).mp hroot).symm
  rw [det_pedalMatrix_fin_three_of_roots hconj hnot heig p θ, hχ, Fin.prod_univ_three]
  ring

/-- **Corollary `innerlines3` (general form)**: any line `(p, θ)` through $\chi$ satisfies
$\det(p(A)) = 0$ if and only if it passes through one of the eigenvalues `eig j`. -/
theorem innerlines3_of_coval {A : Matrix (Fin 3) (Fin 3) ℂ} {eig : Fin 3 → ℂ} {χ : ℂ}
    (hdet : ∀ p θ : ℝ,
      (pedalMatrix p θ A).det =
        (∏ j : Fin 3, (pedalCoord p θ (eig j) : ℂ)) -
          (A.normalityDepartureSq : ℂ) / 4 * (pedalCoord p θ χ : ℂ))
    (p θ : ℝ) :
    pedalCoord p θ χ = 0 ∧ (pedalMatrix p θ A).det = 0 ↔
      pedalCoord p θ χ = 0 ∧ ∃ j : Fin 3, pedalCoord p θ (eig j) = 0 := by
  refine and_congr_right fun hχ0 ↦ ?_
  rw [hdet p θ, hχ0, Complex.ofReal_zero, mul_zero, sub_zero, Finset.prod_eq_zero_iff]
  simp [Complex.ofReal_eq_zero]

/-- **Corollary `innerlines3` (non-normal explicit form)**: for non-normal `A` with secondary
value $\chi = \mathrm{tr}(A) - t_2(A) / t_1(A)$, the lines `(p, θ)` through $\chi$ solving
$\det(p(A)) = 0$ are precisely the lines through $\chi$ and one of the eigenvalues `eig j`. -/
theorem innerlines3 {A Abar : Matrix (Fin 3) (Fin 3) ℂ} (hconj : IsConjugateMatrix A Abar)
    (hnot : ¬ IsStarNormal A) {eig : Fin 3 → ℂ}
    (heig : A.charpoly.roots = Finset.univ.val.map eig) (p θ : ℝ) :
    let χ := A.trace - nonNormalityTrace 2 A Abar / nonNormalityTrace 1 A Abar
    pedalCoord p θ χ = 0 ∧ (pedalMatrix p θ A).det = 0 ↔
      pedalCoord p θ χ = 0 ∧ ∃ j : Fin 3, pedalCoord p θ (eig j) = 0 := by
  intro χ
  refine innerlines3_of_coval (fun p' θ' ↦ ?_) p θ
  rw [det_pedalMatrix_fin_three_of_roots hconj hnot heig p' θ',
    show A.trace - nonNormalityTrace 2 A Abar / nonNormalityTrace 1 A Abar = χ from rfl,
    nonNormalityTrace_one_eq_normalityDepartureSq hconj]

/-- Existence of pedal parameters `(p, θ)` for a line passing through any two complex points
`a, b ∈ ℂ`. -/
theorem exists_pedalCoord_eq_zero_two_points (a b : ℂ) :
    ∃ p θ : ℝ, pedalCoord p θ a = 0 ∧ pedalCoord p θ b = 0 := by
  let d : ℂ := b - a; let θ : ℝ := Complex.arg d
  refine ⟨Real.sin θ * a.re - Real.cos θ * a.im, θ, by rw [pedalCoord_def]; ring, ?_⟩
  rw [pedalCoord_def, show Real.sin θ * a.re - Real.cos θ * a.im + Real.cos θ * b.im -
      Real.sin θ * b.re = Real.cos θ * d.im - Real.sin θ * d.re by
    simp only [d, Complex.sub_re, Complex.sub_im]; ring]
  by_cases hd : d = 0
  · simp [hd]
  · rw [show θ = Complex.arg d from rfl, Complex.cos_arg hd, Complex.sin_arg]; ring

/-- Every line connecting the secondary value $\chi$ with any eigenvalue `eig j` solves
$\det(p(A)) = 0$. -/
theorem exists_line_through_secondaryValue_and_eig_det_zero {A Abar : Matrix (Fin 3) (Fin 3) ℂ}
    (hconj : IsConjugateMatrix A Abar) (hnot : ¬ IsStarNormal A) {eig : Fin 3 → ℂ}
    (heig : A.charpoly.roots = Finset.univ.val.map eig) (j : Fin 3) :
    let χ := A.trace - nonNormalityTrace 2 A Abar / nonNormalityTrace 1 A Abar
    ∃ p θ : ℝ, pedalCoord p θ χ = 0 ∧ pedalCoord p θ (eig j) = 0 ∧ (pedalMatrix p θ A).det = 0 := by
  intro χ
  obtain ⟨p, θ, hχ0, hj0⟩ := exists_pedalCoord_eq_zero_two_points χ (eig j)
  exact ⟨p, θ, hχ0, hj0, ((innerlines3 hconj hnot heig p θ).mpr ⟨hχ0, j, hj0⟩).2⟩

end EigenvalueAnnihilationAndInnerLines

/-! ### Explicit Kippenhahn Curve of `A₀` (`\ref{n3example}`, L179–190) -/

section A0KippenhahnCurve

/-- Evaluation of the degree-3 line-coordinate Kippenhahn polynomial
`kippenhahnPoly A0_matrix = det(I - x Re(A₀) - y Im(A₀))`. -/
theorem eval_kippenhahnPoly_A0_matrix (x y : ℝ) :
    MvPolynomial.eval ![x, y] (kippenhahnPoly A0_matrix) =
      25 / 4 * x ^ 3 - 5 / 2 * x ^ 2 * y - 5 * x ^ 2 - 31 / 4 * x * y ^ 2 + 16 * x * y -
        5 * x + 11 / 2 * y ^ 3 - 5 * y ^ 2 - 2 * y + 1 := by
  by_cases hxy : x = 0 ∧ y = 0
  · rcases hxy with ⟨rfl, rfl⟩
    rw [eval_kippenhahnPoly_zero]; norm_num
  · have hne : x ≠ 0 ∨ y ≠ 0 := not_and_or.mp hxy
    obtain ⟨p, θ, hp_pos, hsin, hcos, hdet, _⟩ :=
      exists_pedal_of_kippenhahn_ne_zero A0_matrix hne
    have hre : MvPolynomial.eval ![x, y] (kippenhahnPoly A0_matrix) =
        p⁻¹ ^ 3 * (pedalMatrix p θ A0_matrix).det.re := by
      rw [eval_kippenhahnPoly, hdet, Fintype.card_fin]
      simp [← Complex.ofReal_inv, ← Complex.ofReal_pow]
    have hped : ∀ z : ℂ, p⁻¹ * pedalCoord p θ z = 1 - y * z.im - x * z.re := fun z ↦ by
      rw [pedalCoord_def]
      calc p⁻¹ * (p + Real.cos θ * z.im - Real.sin θ * z.re)
          = p⁻¹ * p - (-Real.cos θ / p) * z.im - (Real.sin θ / p) * z.re := by ring
        _ = 1 - y * z.im - x * z.re := by rw [inv_mul_cancel₀ hp_pos.ne', hcos, hsin]
    have hinv2 : p⁻¹ ^ 2 = x ^ 2 + y ^ 2 := by
      rw [← hsin, ← hcos]
      have hsc := Real.sin_sq_add_cos_sq θ
      field_simp [hp_pos.ne']; linarith
    have hdet_re :
        ((pedalCoord p θ (1 + Complex.I) : ℂ) * (pedalCoord p θ (5 - Complex.I) : ℂ) *
            (pedalCoord p θ (-1 + 2 * Complex.I) : ℂ) -
          4 * (pedalCoord p θ ((5 + 14 * Complex.I) / 16) : ℂ)).re =
          pedalCoord p θ (1 + Complex.I) * pedalCoord p θ (5 - Complex.I) *
            pedalCoord p θ (-1 + 2 * Complex.I) -
            4 * pedalCoord p θ ((5 + 14 * Complex.I) / 16) := by
      simp [← Complex.ofReal_mul]
    rw [hre, det_pedalMatrix_A0_matrix p θ, hdet_re]
    calc p⁻¹ ^ 3 * (pedalCoord p θ (1 + Complex.I) * pedalCoord p θ (5 - Complex.I) *
            pedalCoord p θ (-1 + 2 * Complex.I) -
            4 * pedalCoord p θ ((5 + 14 * Complex.I) / 16))
        = (p⁻¹ * pedalCoord p θ (1 + Complex.I)) * (p⁻¹ * pedalCoord p θ (5 - Complex.I)) *
            (p⁻¹ * pedalCoord p θ (-1 + 2 * Complex.I)) -
            4 * (p⁻¹ * pedalCoord p θ ((5 + 14 * Complex.I) / 16)) * p⁻¹ ^ 2 := by ring
      _ = _ := by
          rw [hped, hped, hped, hped, hinv2]
          simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
            Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im, Complex.I_re,
            Complex.I_im, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]
          norm_num; ring

/-- Explicit multivariate polynomial identity for `kippenhahnPoly A0_matrix`. -/
theorem kippenhahnPoly_A0_matrix :
    kippenhahnPoly A0_matrix =
      MvPolynomial.C (25 / 4 : ℝ) * MvPolynomial.X 0 ^ 3 -
        MvPolynomial.C (5 / 2 : ℝ) * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 -
        MvPolynomial.C (5 : ℝ) * MvPolynomial.X 0 ^ 2 -
        MvPolynomial.C (31 / 4 : ℝ) * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 +
        MvPolynomial.C (16 : ℝ) * MvPolynomial.X 0 * MvPolynomial.X 1 -
        MvPolynomial.C (5 : ℝ) * MvPolynomial.X 0 +
        MvPolynomial.C (11 / 2 : ℝ) * MvPolynomial.X 1 ^ 3 -
        MvPolynomial.C (5 : ℝ) * MvPolynomial.X 1 ^ 2 -
        MvPolynomial.C (2 : ℝ) * MvPolynomial.X 1 +
        1 := by
  apply MvPolynomial.funext
  intro u
  have hu : ![u 0, u 1] = u := by ext k; fin_cases k <;> rfl
  rw [← hu, eval_kippenhahnPoly_A0_matrix]
  simp only [map_add, map_sub, map_mul, map_pow, map_one, MvPolynomial.eval_C,
    MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Dual slope-form polynomial of `A0_matrix` for tangent lines through `(x, y)` of slope `m`. -/
def A0_slopePoly (x y m : ℝ) : ℝ :=
  ((x - 1) * m - (y - 1)) * ((x - 5) * m - (y + 1)) * ((x + 1) * m - (y - 2)) -
    4 * ((x - 5 / 16) * m - (y - 7 / 8)) * (1 + m ^ 2)

/-- Definitional expansion of `A0_slopePoly`. -/
theorem A0_slopePoly_def (x y m : ℝ) :
    A0_slopePoly x y m =
      ((x - 1) * m - (y - 1)) * ((x - 5) * m - (y + 1)) * ((x + 1) * m - (y - 2)) -
        4 * ((x - 5 / 16) * m - (y - 7 / 8)) * (1 + m ^ 2) := by
  rfl

/-- Projective duality bridge between the degree-3 tangential polynomial
`kippenhahnPoly A0_matrix` and `A0_slopePoly`. -/
theorem A0_slopePoly_eq_det_kippenhahnPoly {x y m : ℝ} (hden : m * x - y ≠ 0) :
    (m * x - y) ^ 3 *
        MvPolynomial.eval ![m / (m * x - y), -1 / (m * x - y)] (kippenhahnPoly A0_matrix) =
      A0_slopePoly x y m := by
  rw [eval_kippenhahnPoly_A0_matrix, A0_slopePoly_def]
  field_simp [hden]; ring

/-- Bridge between `det (pedalMatrix (x sin θ - y cos θ) θ A0_matrix)` and `A0_slopePoly`
for `cos θ ≠ 0`. -/
theorem A0_slopePoly_eq_det_pedalMatrix {x y θ : ℝ} (hcos : Real.cos θ ≠ 0) :
    (pedalMatrix (x * Real.sin θ - y * Real.cos θ) θ A0_matrix).det =
      (Real.cos θ : ℂ) ^ 3 * (A0_slopePoly x y (Real.sin θ / Real.cos θ) : ℂ) := by
  have hped : ∀ z : ℂ, pedalCoord (x * Real.sin θ - y * Real.cos θ) θ z =
      Real.cos θ * ((x - z.re) * (Real.sin θ / Real.cos θ) - (y - z.im)) := fun z ↦ by
    rw [pedalCoord_def]; field_simp [hcos]; ring
  have htrig : 1 + (Real.sin θ / Real.cos θ) ^ 2 = 1 / Real.cos θ ^ 2 := by
    field_simp [hcos]; rw [Real.cos_sq_add_sin_sq]
  have hreal : pedalCoord (x * Real.sin θ - y * Real.cos θ) θ (1 + Complex.I) *
        pedalCoord (x * Real.sin θ - y * Real.cos θ) θ (5 - Complex.I) *
        pedalCoord (x * Real.sin θ - y * Real.cos θ) θ (-1 + 2 * Complex.I) -
        4 * pedalCoord (x * Real.sin θ - y * Real.cos θ) θ ((5 + 14 * Complex.I) / 16) =
      Real.cos θ ^ 3 * A0_slopePoly x y (Real.sin θ / Real.cos θ) := by
    rw [hped, hped, hped, hped, A0_slopePoly_def]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
      Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]
    norm_num; rw [htrig]; field_simp [hcos]
  rw [det_pedalMatrix_A0_matrix]
  exact_mod_cast hreal

/-- Expanded cubic-in-`m` form of `A0_slopePoly`. -/
theorem A0_slopePoly_eq (x y m : ℝ) :
    A0_slopePoly x y m =
      (x ^ 3 - 5 * x ^ 2 - 5 * x + 25 / 4) * m ^ 3 +
        (-3 * x ^ 2 * y + 2 * x ^ 2 + 10 * x * y - 16 * x + 5 * y + 5 / 2) * m ^ 2 +
        (3 * x * y ^ 2 - 4 * x * y - 5 * x - 5 * y ^ 2 + 16 * y - 31 / 4) * m +
        (-y ^ 3 + 2 * y ^ 2 + 5 * y - 11 / 2) := by
  rw [A0_slopePoly_def]; ring

private theorem hasDerivAt_poly3_a0 (A B C D m : ℝ) :
    HasDerivAt (fun t : ℝ ↦ A * t ^ 3 + B * t ^ 2 + C * t + D)
      (3 * A * m ^ 2 + 2 * B * m + C) m := by
  have h := (((((hasDerivAt_id' m).pow 3).const_mul A).add
    (((hasDerivAt_id' m).pow 2).const_mul B)).add ((hasDerivAt_id' m).const_mul C)).add_const D
  exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)

/-- Derivative of `m ↦ A0_slopePoly x y m`. -/
theorem hasDerivAt_A0_slopePoly (x y m : ℝ) :
    HasDerivAt (fun t ↦ A0_slopePoly x y t)
      (3 * (x ^ 3 - 5 * x ^ 2 - 5 * x + 25 / 4) * m ^ 2 +
        2 * (-3 * x ^ 2 * y + 2 * x ^ 2 + 10 * x * y - 16 * x + 5 * y + 5 / 2) * m +
        (3 * x * y ^ 2 - 4 * x * y - 5 * x - 5 * y ^ 2 + 16 * y - 31 / 4)) m := by
  have h := hasDerivAt_poly3_a0 (x ^ 3 - 5 * x ^ 2 - 5 * x + 25 / 4)
    (-3 * x ^ 2 * y + 2 * x ^ 2 + 10 * x * y - 16 * x + 5 * y + 5 / 2)
    (3 * x * y ^ 2 - 4 * x * y - 5 * x - 5 * y ^ 2 + 16 * y - 31 / 4)
    (-y ^ 3 + 2 * y ^ 2 + 5 * y - 11 / 2) m
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv (by ring)
  rw [A0_slopePoly_eq]

/-- Explicit 28-coefficient degree-6 Kippenhahn curve `C(A₀)` from `(\ref{n3example})`
(`covalnumrange3rev.tex:180-189`). -/
def A0_kippenhahnCurve (x y : ℝ) : ℝ :=
  60752 * x ^ 6 + 233872 * x ^ 5 * y + 613524 * x ^ 4 * y ^ 2 + 1025696 * x ^ 3 * y ^ 3 +
    1206840 * x ^ 2 * y ^ 4 + 893200 * x * y ^ 5 + 384500 * y ^ 6 -
    566848 * x ^ 5 - 2408352 * x ^ 4 * y - 5636272 * x ^ 3 * y ^ 2 -
    8074720 * x ^ 2 * y ^ 3 - 6812400 * x * y ^ 4 - 2728000 * y ^ 5 +
    1891120 * x ^ 4 + 9243072 * x ^ 3 * y + 18686944 * x ^ 2 * y ^ 2 +
    18747840 * x * y ^ 3 + 7597600 * y ^ 4 -
    4248260 * x ^ 3 - 16941432 * x ^ 2 * y - 23257860 * x * y ^ 2 - 11055800 * y ^ 3 +
    4897364 * x ^ 2 + 12045760 * x * y + 7823900 * y ^ 2 -
    1615440 * x - 1538400 * y - 483825

/-- Definitional expansion of `A0_kippenhahnCurve`. -/
theorem A0_kippenhahnCurve_def (x y : ℝ) :
    A0_kippenhahnCurve x y =
      60752 * x ^ 6 + 233872 * x ^ 5 * y + 613524 * x ^ 4 * y ^ 2 + 1025696 * x ^ 3 * y ^ 3 +
        1206840 * x ^ 2 * y ^ 4 + 893200 * x * y ^ 5 + 384500 * y ^ 6 -
        566848 * x ^ 5 - 2408352 * x ^ 4 * y - 5636272 * x ^ 3 * y ^ 2 -
        8074720 * x ^ 2 * y ^ 3 - 6812400 * x * y ^ 4 - 2728000 * y ^ 5 +
        1891120 * x ^ 4 + 9243072 * x ^ 3 * y + 18686944 * x ^ 2 * y ^ 2 +
        18747840 * x * y ^ 3 + 7597600 * y ^ 4 -
        4248260 * x ^ 3 - 16941432 * x ^ 2 * y - 23257860 * x * y ^ 2 - 11055800 * y ^ 3 +
        4897364 * x ^ 2 + 12045760 * x * y + 7823900 * y ^ 2 -
        1615440 * x - 1538400 * y - 483825 := by
  rfl

/-- Exact equality `A0_kippenhahnCurve x y = 64 * cubicDiscriminant A₃ A₂ A₁ A₀` matching all
28 integer coefficients of `(\ref{n3example})`. -/
theorem A0_kippenhahnCurve_eq_cubicDiscriminant (x y : ℝ) :
    A0_kippenhahnCurve x y =
      64 * cubicDiscriminant (x ^ 3 - 5 * x ^ 2 - 5 * x + 25 / 4)
        (-3 * x ^ 2 * y + 2 * x ^ 2 + 10 * x * y - 16 * x + 5 * y + 5 / 2)
        (3 * x * y ^ 2 - 4 * x * y - 5 * x - 5 * y ^ 2 + 16 * y - 31 / 4)
        (-y ^ 3 + 2 * y ^ 2 + 5 * y - 11 / 2) := by
  rw [A0_kippenhahnCurve_def, cubicDiscriminant_def]; ring

private theorem cubic_common_root_discriminant_eq_zero_a0 (A B C D m : ℝ)
    (hf : A * m ^ 3 + B * m ^ 2 + C * m + D = 0)
    (hdf : 3 * A * m ^ 2 + 2 * B * m + C = 0) :
    cubicDiscriminant A B C D = 0 := by
  rw [cubicDiscriminant_def]
  linear_combination
    (18 * A ^ 2 * C * m - 27 * A ^ 2 * D - 6 * A * B ^ 2 * m + 15 * A * B * C - 4 * B ^ 3) * hf +
    (-6 * A ^ 2 * C * m ^ 2 + 9 * A ^ 2 * D * m + 2 * A * B ^ 2 * m ^ 2 - 7 * A * B * C * m +
      3 * A * B * D - 4 * A * C ^ 2 + 2 * B ^ 3 * m + B ^ 2 * C) * hdf

/-- Eliminating the slope `m` from `A0_slopePoly x y m = 0` and `∂_m A0_slopePoly = 0` yields
the 28-coefficient degree-6 Kippenhahn curve `A0_kippenhahnCurve x y = 0` (`(\ref{n3example})`). -/
theorem A0_kippenhahnCurve_of_singularSolution {x y m : ℝ}
    (hf : A0_slopePoly x y m = 0) (hdf : deriv (fun t ↦ A0_slopePoly x y t) m = 0) :
    A0_kippenhahnCurve x y = 0 := by
  rw [A0_slopePoly_eq] at hf
  rw [(hasDerivAt_A0_slopePoly x y m).deriv] at hdf
  have hdisc := cubic_common_root_discriminant_eq_zero_a0 _ _ _ _ m hf hdf
  rw [A0_kippenhahnCurve_eq_cubicDiscriminant, hdisc, mul_zero]

/-- Exact bridge between `primalKippenhahnPoly A0_matrix` and `A0_kippenhahnCurve / 64`. -/
theorem eval_primalKippenhahnPoly_A0_matrix (x y : ℝ) :
    MvPolynomial.eval ![x, y] (primalKippenhahnPoly A0_matrix) = A0_kippenhahnCurve x y / 64 := by
  have hev (u : ℝ) : homogeneousKippenhahnPolyEval A0_matrix u (-1) (-(u * x + -1 * y)) =
      -A0_slopePoly x y u := by
    let θ := Complex.arg ⟨1, u⟩
    have hw : (⟨1, u⟩ : ℂ) ≠ 0 := fun h ↦ by simpa using congrArg Complex.re h
    have hcos : Real.cos θ ≠ 0 := by
      rw [Complex.cos_arg hw]; exact div_ne_zero one_ne_zero (norm_ne_zero_iff.mpr hw)
    have htan : Real.sin θ / Real.cos θ = u := by
      rw [Complex.sin_arg, Complex.cos_arg hw]; field_simp [norm_ne_zero_iff.mpr hw]
    have hmat : pedalMatrix (x * Real.sin θ - y * Real.cos θ) θ A0_matrix = (-Real.cos θ : ℂ) •
        ((u : ℂ) • realPartMatrix A0_matrix + ((-1 : ℝ) : ℂ) • imagPartMatrix A0_matrix +
          ((-(u * x + -1 * y) : ℝ) : ℂ) • 1) := by
      rw [pedalMatrix_eq_realPart_imagPart, (div_eq_iff hcos).mp htan]; ext i j; simp; ring
    have hd := A0_slopePoly_eq_det_pedalMatrix (x := x) (y := y) hcos
    rw [hmat, htan, Matrix.det_smul, Fintype.card_fin, ← ofReal_homogeneousKippenhahnPolyEval] at hd
    have hre : Real.cos θ ^ 3 * (-homogeneousKippenhahnPolyEval A0_matrix u (-1)
        (-(u * x + -1 * y))) = Real.cos θ ^ 3 * A0_slopePoly x y u :=
      Complex.ofReal_injective (by
        simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg]
        linear_combination hd)
    linarith [mul_left_cancel₀ (pow_ne_zero 3 hcos) hre]
  rw [eval_primalKippenhahnPoly, A0_kippenhahnCurve_eq_cubicDiscriminant, cubicDiscriminant_def,
    cubicDiscriminant_def]
  obtain ⟨h3, h2, h1, h0⟩ := cubic_poly_coeffs_eq (K := ℝ)
    (a3 := MvPolynomial.eval ![x, y] (primalKippenhahnCoeff3 A0_matrix))
    (a2 := -MvPolynomial.eval ![x, y] (primalKippenhahnCoeff2 A0_matrix))
    (a1 := MvPolynomial.eval ![x, y] (primalKippenhahnCoeff1 A0_matrix))
    (a0 := -MvPolynomial.eval ![x, y] (primalKippenhahnCoeff0 A0_matrix))
    (b3 := -(x ^ 3 - 5 * x ^ 2 - 5 * x + 25 / 4))
    (b2 := -(-3 * x ^ 2 * y + 2 * x ^ 2 + 10 * x * y - 16 * x + 5 * y + 5 / 2))
    (b1 := -(3 * x * y ^ 2 - 4 * x * y - 5 * x - 5 * y ^ 2 + 16 * y - 31 / 4))
    (b0 := -(-y ^ 3 + 2 * y ^ 2 + 5 * y - 11 / 2)) (Polynomial.funext fun u ↦ by
      have h := (kippenhahnPolyEval_neg_linear_eq_cubic A0_matrix x y u (-1)).symm.trans (hev u)
      rw [A0_slopePoly_eq] at h
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
        Polynomial.eval_X]; linarith)
  rw [h3, neg_inj.mp h2, h1, neg_inj.mp h0]; ring

/-- Every point on `kippenhahnCurve A0_matrix` satisfies `A0_kippenhahnCurve z.re z.im = 0`. -/
theorem A0_kippenhahnCurve_eq_zero_of_mem_kippenhahnCurve {z : ℂ}
    (hz : z ∈ kippenhahnCurve A0_matrix) : A0_kippenhahnCurve z.re z.im = 0 := by
  have h := eval_primalKippenhahnPoly_eq_zero_of_mem_kippenhahnCurve A0_matrix hz
  rw [eval_primalKippenhahnPoly_A0_matrix] at h; linarith

end A0KippenhahnCurve

/-! ### Refutation of the `3 × 3` Trial Trillipse Conjecture (`\ref{trialtrillipse}`, L167–198) -/

section A0NotTrillipse

private lemma complex_eq_zero_of_sq_add_sq {z : ℂ} (h : z.re ^ 2 + z.im ^ 2 = 0) : z = 0 :=
  Complex.ext (by rw [Complex.zero_re]; nlinarith [sq_nonneg z.im])
    (by rw [Complex.zero_im]; nlinarith [sq_nonneg z.re])

private lemma posDef_of_isHermitian_fin_three {M : Matrix (Fin 3) (Fin 3) ℂ}
    (hM : M.IsHermitian) (hm1 : 0 < (M 0 0).re)
    (hm2 : 0 < (M 0 0 * M 1 1 - M 0 1 * M 1 0).re) (hm3 : 0 < M.det.re) :
    M.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hM, fun u hu ↦ ?_⟩
  have hoff : ∀ i j : Fin 3, M j i = star (M i j) := fun i j ↦
    (by simpa [conjTranspose_apply] using congrFun (congrFun hM.eq j) i : star (M i j) = M j i).symm
  have him : (star u ⬝ᵥ M *ᵥ u).im = 0 := by
    have hstar : star (star u ⬝ᵥ M *ᵥ u) = star u ⬝ᵥ M *ᵥ u := by
      simp only [dotProduct, mulVec, star_sum, star_mul', Pi.star_apply, star_star,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← hoff j i]; ring
    have := congrArg Complex.im hstar
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith
  rw [Complex.pos_iff]
  refine ⟨?_, him.symm⟩
  have hdiag_im : ∀ i : Fin 3, (M i i).im = 0 := fun i ↦ by
    have := congrArg Complex.im (hoff i i)
    simp only [Complex.star_def, Complex.conj_im] at this; linarith
  have h10 := hoff 0 1; have h20 := hoff 0 2; have h21 := hoff 1 2
  set d0 : ℝ := (M 0 0).re
  set m2 : ℝ := (M 0 0 * M 1 1 - M 0 1 * M 1 0).re
  set m3 : ℝ := M.det.re
  let w0 : ℂ := (d0 : ℂ) * u 0 + M 0 1 * u 1 + M 0 2 * u 2
  let w1 : ℂ := (m2 : ℂ) * u 1 + ((d0 : ℂ) * M 1 2 - star (M 0 1) * M 0 2) * u 2
  have hid : d0 * m2 * (star u ⬝ᵥ M *ᵥ u).re =
      m2 * (w0.re ^ 2 + w0.im ^ 2) + (w1.re ^ 2 + w1.im ^ 2) +
        d0 * m3 * ((u 2).re ^ 2 + (u 2).im ^ 2) := by
    have h00_re : M 0 0 = (d0 : ℂ) := Complex.ext rfl (hdiag_im 0)
    have hm2_eq : m2 = d0 * (M 1 1).re - ((M 0 1).re ^ 2 + (M 0 1).im ^ 2) := by
      simp only [m2, h10, Complex.sub_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
        Complex.conj_im, hdiag_im 0, hdiag_im 1]
      dsimp only [d0]; ring
    rw [show m3 = M.det.re from rfl, Matrix.det_fin_three]
    simp only [dotProduct, mulVec, Fin.sum_univ_three, h10, h20, h21, h00_re, w0, w1,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Pi.star_apply, hdiag_im 1, hdiag_im 2]
    rw [hm2_eq]; ring
  by_contra hle
  push Not at hle
  have hprod_le := mul_nonpos_of_nonneg_of_nonpos (mul_pos hm1 hm2).le hle
  have hnn0 : 0 ≤ m2 * (w0.re ^ 2 + w0.im ^ 2) :=
    mul_nonneg hm2.le (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hnn1 : 0 ≤ w1.re ^ 2 + w1.im ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hnn2 : 0 ≤ d0 * m3 * ((u 2).re ^ 2 + (u 2).im ^ 2) :=
    mul_nonneg (mul_pos hm1 hm3).le (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hu2 : u 2 = 0 := complex_eq_zero_of_sq_add_sq
    (by nlinarith [mul_pos hm1 hm3, sq_nonneg (u 2).re, sq_nonneg (u 2).im])
  have hw1 : w1 = 0 := complex_eq_zero_of_sq_add_sq (by linarith)
  have hu1 : u 1 = 0 := by
    have : (m2 : ℂ) * u 1 = 0 := by simpa [w1, hu2] using hw1
    exact (mul_eq_zero.mp this).resolve_left (Complex.ofReal_ne_zero.mpr hm2.ne')
  have hw0 : w0 = 0 := complex_eq_zero_of_sq_add_sq
    (by nlinarith [sq_nonneg w0.re, sq_nonneg w0.im])
  have hu0 : u 0 = 0 := by
    have : (d0 : ℂ) * u 0 = 0 := by simpa [w0, hu1, hu2] using hw0
    exact (mul_eq_zero.mp this).resolve_left (Complex.ofReal_ne_zero.mpr hm1.ne')
  exact hu (by ext i; fin_cases i <;> assumption)

private lemma pedalMatrix_A0_entry00 (p θ : ℝ) :
    pedalMatrix p θ A0_matrix 0 0 = (pedalCoord p θ (1 + Complex.I) : ℂ) := by
  simp only [pedalMatrix_def, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, conjTranspose_apply, smul_eq_mul, mul_one, A0_matrix_def,
    Matrix.of_apply, Matrix.cons_val_zero, ofReal_pedalCoord_eq]

private lemma pedalMatrix_A0_subdet (p θ : ℝ) :
    pedalMatrix p θ A0_matrix 0 0 * pedalMatrix p θ A0_matrix 1 1 -
        pedalMatrix p θ A0_matrix 0 1 * pedalMatrix p θ A0_matrix 1 0 =
      (pedalCoord p θ (1 + Complex.I) : ℂ) * (pedalCoord p θ (5 - Complex.I) : ℂ) -
        (5 / 4 : ℂ) := by
  have h00 := pedalMatrix_A0_entry00 p θ
  have h11 : pedalMatrix p θ A0_matrix 1 1 = (pedalCoord p θ (5 - Complex.I) : ℂ) := by
    simp only [pedalMatrix_def, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, conjTranspose_apply, smul_eq_mul, mul_one, A0_matrix_def,
      Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, ofReal_pedalCoord_eq]
  have h01 : pedalMatrix p θ A0_matrix 0 1 =
      (Complex.exp (-(Complex.I * (θ : ℂ))) / (2 * Complex.I)) * (2 + Complex.I) := by
    simp [pedalMatrix_def, A0_matrix_def]
  have h10 : pedalMatrix p θ A0_matrix 1 0 =
      -(Complex.exp (Complex.I * (θ : ℂ)) / (2 * Complex.I)) * star (2 + Complex.I) := by
    simp [pedalMatrix_def, A0_matrix_def]
  have hexp : (Complex.exp (-(Complex.I * (θ : ℂ))) / (2 * Complex.I)) *
      (-(Complex.exp (Complex.I * (θ : ℂ)) / (2 * Complex.I))) = (1 / 4 : ℂ) := by
    rw [mul_neg, div_mul_div_comm, ← Complex.exp_add,
      show -(Complex.I * (θ : ℂ)) + Complex.I * (θ : ℂ) = 0 by ring, Complex.exp_zero,
      show (2 * Complex.I) * (2 * Complex.I) = -4 by
        rw [show (2 * Complex.I) * (2 * Complex.I) = 4 * Complex.I ^ 2 by ring, Complex.I_sq]; ring]
    ring
  have h5 : (2 + Complex.I) * star (2 + Complex.I) = (5 : ℂ) := by
    apply Complex.ext <;> simp; norm_num
  rw [h00, h11, h01, h10]
  calc _ = (pedalCoord p θ (1 + Complex.I) : ℂ) * (pedalCoord p θ (5 - Complex.I) : ℂ) -
        ((Complex.exp (-(Complex.I * (θ : ℂ))) / (2 * Complex.I)) *
          (-(Complex.exp (Complex.I * (θ : ℂ)) / (2 * Complex.I)))) *
          ((2 + Complex.I) * star (2 + Complex.I)) := by ring
    _ = _ := by rw [hexp, h5]; ring

private lemma pedalMatrix_A0_posSemidef_of_minors {p θ : ℝ}
    (hm1 : 0 < pedalCoord p θ (1 + Complex.I))
    (hm2 : 0 < pedalCoord p θ (1 + Complex.I) * pedalCoord p θ (5 - Complex.I) - 5 / 4)
    (hm3 : 0 < pedalCoord p θ (1 + Complex.I) * pedalCoord p θ (5 - Complex.I) *
      pedalCoord p θ (-1 + 2 * Complex.I) - 4 * pedalCoord p θ ((5 + 14 * Complex.I) / 16)) :
    ∀ w ∈ A0_matrix.numericalRange, 0 ≤ pedalCoord p θ w := by
  have hm1' : 0 < (pedalMatrix p θ A0_matrix 0 0).re := by
    rw [pedalMatrix_A0_entry00, Complex.ofReal_re]; exact hm1
  have hm2' : 0 < (pedalMatrix p θ A0_matrix 0 0 * pedalMatrix p θ A0_matrix 1 1 -
      pedalMatrix p θ A0_matrix 0 1 * pedalMatrix p θ A0_matrix 1 0).re := by
    rw [pedalMatrix_A0_subdet]; simpa [← Complex.ofReal_mul] using hm2
  have hm3' : 0 < (pedalMatrix p θ A0_matrix).det.re := by
    rw [det_pedalMatrix_A0_matrix]; simpa [← Complex.ofReal_mul] using hm3
  exact (posSemidef_pedalMatrix_iff_forall_numericalRange p θ A0_matrix).mp
    (posDef_of_isHermitian_fin_three (isHermitian_pedalMatrix p θ A0_matrix)
      hm1' hm2' hm3').posSemidef

private def trillipseSumA0 (z : ℂ) : ℝ :=
  ovalDist z (1 + Complex.I) + ovalDist z (5 - Complex.I) + ovalDist z (-1 + 2 * Complex.I)

private lemma trillipseSumA0_convex {w₁ w₂ : ℂ} {t C : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (h1 : trillipseSumA0 w₁ ≤ C) (h2 : trillipseSumA0 w₂ ≤ C) :
    trillipseSumA0 ((1 - t) • w₁ + t • w₂) ≤ C := by
  have hdist : ∀ p : ℂ, ovalDist ((1 - t) • w₁ + t • w₂) p ≤
      (1 - t) * ovalDist w₁ p + t * ovalDist w₂ p := fun p ↦ by
    rw [ovalDist_def, ovalDist_def, ovalDist_def,
      show (1 - t) • w₁ + t • w₂ - p = (1 - t) • (w₁ - p) + t • (w₂ - p) by module]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1), Real.norm_of_nonneg ht0]
  have hsum : trillipseSumA0 ((1 - t) • w₁ + t • w₂) ≤
      (1 - t) * trillipseSumA0 w₁ + t * trillipseSumA0 w₂ := by
    dsimp only [trillipseSumA0]
    linarith [hdist (1 + Complex.I), hdist (5 - Complex.I), hdist (-1 + 2 * Complex.I)]
  exact hsum.trans (by nlinarith [sub_nonneg.mpr ht1])

private lemma trillipseSumA0_le_of_sq (z : ℂ) (q1 q2 q3 : ℝ)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3)
    (h1 : ovalDist z (1 + Complex.I) ^ 2 ≤ q1 ^ 2)
    (h2 : ovalDist z (5 - Complex.I) ^ 2 ≤ q2 ^ 2)
    (h3 : ovalDist z (-1 + 2 * Complex.I) ^ 2 ≤ q3 ^ 2)
    (hsum : q1 + q2 + q3 ≤ 23 / 2) : trillipseSumA0 z ≤ 23 / 2 := by
  have d1 : ovalDist z (1 + Complex.I) ≤ q1 := by nlinarith [ovalDist_nonneg z (1 + Complex.I)]
  have d2 : ovalDist z (5 - Complex.I) ≤ q2 := by nlinarith [ovalDist_nonneg z (5 - Complex.I)]
  have d3 : ovalDist z (-1 + 2 * Complex.I) ≤ q3 := by
    nlinarith [ovalDist_nonneg z (-1 + 2 * Complex.I)]
  dsimp only [trillipseSumA0]; linarith

private lemma trillipseSumA0_trapezoid_le {z : ℂ}
    (hx : -3 / 2 ≤ z.re) (hy : -2 ≤ z.im)
    (hlo : -1 ≤ 4 * z.im + 3 * z.re) (hhi : 4 * z.im + 3 * z.re ≤ -1 / 2) :
    trillipseSumA0 z ≤ 23 / 2 := by
  let v1 : ℂ := ⟨-3 / 2, 7 / 8⟩; let v2 : ℂ := ⟨-3 / 2, 1⟩
  let v3 : ℂ := ⟨7 / 3, -2⟩; let v4 : ℂ := ⟨5 / 2, -2⟩
  have hv1 : trillipseSumA0 v1 ≤ 23 / 2 := trillipseSumA0_le_of_sq v1 3 7 (3 / 2)
    (by norm_num) (by norm_num) (by norm_num)
    (by rw [ovalDist_sq]; simp [v1]; norm_num)
    (by rw [ovalDist_sq]; simp [v1]; norm_num)
    (by rw [ovalDist_sq]; simp [v1]; norm_num) (by norm_num)
  have hv2 : trillipseSumA0 v2 ≤ 23 / 2 := trillipseSumA0_le_of_sq v2 3 7 (3 / 2)
    (by norm_num) (by norm_num) (by norm_num)
    (by rw [ovalDist_sq]; simp [v2]; norm_num)
    (by rw [ovalDist_sq]; simp [v2]; norm_num)
    (by rw [ovalDist_sq]; simp [v2]; norm_num) (by norm_num)
  have hv3 : trillipseSumA0 v3 ≤ 23 / 2 := trillipseSumA0_le_of_sq v3 (10 / 3) (23 / 8) (21 / 4)
    (by norm_num) (by norm_num) (by norm_num)
    (by rw [ovalDist_sq]; simp [v3]; norm_num)
    (by rw [ovalDist_sq]; simp [v3]; norm_num)
    (by rw [ovalDist_sq]; simp [v3]; norm_num) (by norm_num)
  have hv4 : trillipseSumA0 v4 ≤ 23 / 2 := trillipseSumA0_le_of_sq v4 (17 / 5) (11 / 4) (16 / 3)
    (by norm_num) (by norm_num) (by norm_num)
    (by rw [ovalDist_sq]; simp [v4]; norm_num)
    (by rw [ovalDist_sq]; simp [v4]; norm_num)
    (by rw [ovalDist_sq]; simp [v4]; norm_num) (by norm_num)
  let s : ℝ := 4 * z.im + 3 * z.re; let u : ℝ := 2 * (s + 1)
  have hu0 : 0 ≤ u := by dsimp [u, s]; linarith
  have hu1 : u ≤ 1 := by dsimp [u, s]; linarith
  let denom : ℝ := (2 * s + 25) / 6
  have hden : 0 < denom := by dsimp [denom, s]; linarith
  let t : ℝ := (z.re + 3 / 2) / denom
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hden.le
  have ht1 : t ≤ 1 := (div_le_one hden).mpr (by dsimp [denom, s]; linarith)
  have hz_eq : (1 - t) • ((1 - u) • v1 + u • v2) + t • ((1 - u) • v3 + u • v4) = z := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, v1, v2, v3, v4]
      dsimp only [t, u]; field_simp [hden.ne']; dsimp only [denom, s]; ring
    · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, v1, v2, v3, v4]
      dsimp only [t, u]; field_simp [hden.ne']; dsimp only [denom, s]; ring
  rw [← hz_eq]
  exact trillipseSumA0_convex ht0 ht1 (trillipseSumA0_convex hu0 hu1 hv1 hv2)
    (trillipseSumA0_convex hu0 hu1 hv3 hv4)

private lemma pedalCoord_sSup_eq_zero_le {θ : ℝ} {z w : ℂ}
    (hz : pedalCoord (sSup ((fun a : ℂ ↦ Real.sin θ * a.re - Real.cos θ * a.im) ''
      A0_matrix.numericalRange)) θ z = 0)
    (hw : w ∈ A0_matrix.numericalRange) :
    Real.sin θ * w.re - Real.cos θ * w.im ≤ Real.sin θ * z.re - Real.cos θ * z.im := by
  have hbdd : BddAbove ((fun a : ℂ ↦ Real.sin θ * a.re - Real.cos θ * a.im) ''
      A0_matrix.numericalRange) :=
    (A0_matrix.isCompact_numericalRange.image <|
      (continuous_const.mul Complex.continuous_re).sub
        (continuous_const.mul Complex.continuous_im)).bddAbove
  have hle := le_csSup hbdd ⟨w, hw, rfl⟩
  rw [pedalCoord_def] at hz
  linarith

/-- Explicit refutation on `A0_matrix` of the trial trillipse conjecture
`(\ref{trialtrillipse})` (`covalnumrange3rev.tex:167-198`): there is no constant `L` equal to
`|z - (1 + i)| + |z - (5 - i)| + |z - (-1 + 2i)|` on all boundary points `z ∈ ∂W(A₀)`. -/
theorem A0_frontier_not_trillipse :
    ¬ ∃ L : ℝ, ∀ z ∈ frontier A0_matrix.numericalRange,
      ovalDist z (1 + Complex.I) + ovalDist z (5 - Complex.I) +
        ovalDist z (-1 + 2 * Complex.I) = L := by
  rintro ⟨L, hL⟩
  obtain ⟨_, _, z_hi, hz_hi_fr, hz_hi_p⟩ := exists_frontier_supporting_line (Real.pi / 2) A0_matrix
  let u_hi : Fin 3 → ℂ := ![1, 4, 1]
  let w_hi : ℂ := (star u_hi ⬝ᵥ A0_matrix *ᵥ u_hi) / (star u_hi ⬝ᵥ u_hi)
  have hw_hi_mem : w_hi ∈ A0_matrix.numericalRange :=
    (mem_numericalRange_iff_rayleighQuotient A0_matrix w_hi).mpr
      ⟨u_hi, fun h0 ↦ by simpa [u_hi] using congrFun h0 0, rfl⟩
  have hw_hi_val : w_hi = (101 : ℂ) / 18 - (5 : ℂ) / 18 * Complex.I := by
    have hnum : star u_hi ⬝ᵥ A0_matrix *ᵥ u_hi = (101 : ℂ) - 5 * Complex.I := by
      apply Complex.ext <;> simp [dotProduct, mulVec, Fin.sum_univ_three, A0_matrix_def, u_hi] <;>
        norm_num
    have hden : star u_hi ⬝ᵥ u_hi = (18 : ℂ) := by
      apply Complex.ext <;> simp [dotProduct, Fin.sum_univ_three, u_hi]; norm_num
    dsimp only [w_hi]; rw [hnum, hden]; ring
  have hz_hi_re : 101 / 18 ≤ z_hi.re := by
    have hle := pedalCoord_sSup_eq_zero_le hz_hi_p hw_hi_mem
    rw [Real.sin_pi_div_two, Real.cos_pi_div_two, hw_hi_val] at hle
    simp only [one_mul, zero_mul, sub_zero, Complex.sub_re, Complex.mul_re, Complex.I_re,
      Complex.I_im] at hle
    norm_num at hle; linarith
  have hsum_hi : 71 / 6 ≤ trillipseSumA0 z_hi := by
    have d1 : z_hi.re - 1 ≤ ovalDist z_hi (1 + Complex.I) := by
      simpa [ovalDist_def] using
        (le_abs_self _).trans (Complex.abs_re_le_norm (z_hi - (1 + Complex.I)))
    have d2 : z_hi.re - 5 ≤ ovalDist z_hi (5 - Complex.I) := by
      simpa [ovalDist_def] using
        (le_abs_self _).trans (Complex.abs_re_le_norm (z_hi - (5 - Complex.I)))
    have d3 : z_hi.re + 1 ≤ ovalDist z_hi (-1 + 2 * Complex.I) := by
      have := (le_abs_self _).trans (Complex.abs_re_le_norm (z_hi - (-1 + 2 * Complex.I)))
      rw [← ovalDist_def] at this; simp at this; linarith
    dsimp only [trillipseSumA0]; linarith
  let d2 : ℂ := ⟨4, -3⟩
  have hd2_ne : d2 ≠ 0 := fun h0 ↦ by have := congrArg Complex.re h0; simp [d2] at this
  have hd2_norm : ‖d2‖ = 5 := by
    have hsq : ‖d2‖ ^ 2 = 25 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [d2]; norm_num
    nlinarith [norm_nonneg d2]
  let θ₂ : ℝ := Complex.arg d2
  have hcos2 : Real.cos θ₂ = 4 / 5 := by dsimp only [θ₂]; rw [Complex.cos_arg hd2_ne, hd2_norm]
  have hsin2 : Real.sin θ₂ = -3 / 5 := by dsimp only [θ₂]; rw [Complex.sin_arg, hd2_norm]
  obtain ⟨_, _, z_lo, hz_lo_fr, hz_lo_p⟩ := exists_frontier_supporting_line θ₂ A0_matrix
  have hz_lo_mem : z_lo ∈ A0_matrix.numericalRange :=
    A0_matrix.isCompact_numericalRange.isClosed.closure_eq ▸ frontier_subset_closure hz_lo_fr
  have hbox1 : -1 ≤ 4 * z_lo.im + 3 * z_lo.re := by
    have hge := pedalMatrix_A0_posSemidef_of_minors (p := 1 / 5) (θ := θ₂)
      (by rw [pedalCoord_def, hcos2, hsin2]; norm_num)
      (by simp only [pedalCoord_def, hcos2, hsin2]; norm_num)
      (by simp only [pedalCoord_def, hcos2, hsin2]; norm_num) z_lo hz_lo_mem
    rw [pedalCoord_def, hcos2, hsin2] at hge; linarith
  have hbox2 : -3 / 2 ≤ z_lo.re := by
    have hge := pedalMatrix_A0_posSemidef_of_minors (p := 3 / 2) (θ := -(Real.pi / 2))
      (by rw [pedalCoord_def, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two,
        Real.sin_pi_div_two]; norm_num)
      (by simp only [pedalCoord_def, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two,
        Real.sin_pi_div_two]; norm_num)
      (by simp only [pedalCoord_def, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two,
        Real.sin_pi_div_two]; norm_num) z_lo hz_lo_mem
    rw [pedalCoord_def, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two,
      Real.sin_pi_div_two] at hge
    linarith
  have hbox3 : -2 ≤ z_lo.im := by
    have hge := pedalMatrix_A0_posSemidef_of_minors (p := 2) (θ := 0)
      (by rw [pedalCoord_def, Real.cos_zero, Real.sin_zero]; norm_num)
      (by simp only [pedalCoord_def, Real.cos_zero, Real.sin_zero]; norm_num)
      (by simp only [pedalCoord_def, Real.cos_zero, Real.sin_zero]; norm_num) z_lo hz_lo_mem
    rw [pedalCoord_def, Real.cos_zero, Real.sin_zero] at hge; linarith
  let u_lo : Fin 3 → ℂ := ![1, -2 - Complex.I, 1 + 3 * Complex.I]
  let w_lo : ℂ := (star u_lo ⬝ᵥ A0_matrix *ᵥ u_lo) / (star u_lo ⬝ᵥ u_lo)
  have hw_lo_mem : w_lo ∈ A0_matrix.numericalRange :=
    (mem_numericalRange_iff_rayleighQuotient A0_matrix w_lo).mpr
      ⟨u_lo, fun h0 ↦ by simpa [u_lo] using congrFun h0 0, rfl⟩
  have hw_lo_val : w_lo = (1 : ℂ) / 4 - (5 : ℂ) / 16 * Complex.I := by
    have hnum : star u_lo ⬝ᵥ A0_matrix *ᵥ u_lo = (4 : ℂ) - 5 * Complex.I := by
      apply Complex.ext <;> simp [dotProduct, mulVec, Fin.sum_univ_three, A0_matrix_def, u_lo] <;>
        norm_num
    have hden : star u_lo ⬝ᵥ u_lo = (16 : ℂ) := by
      apply Complex.ext <;> simp [dotProduct, Fin.sum_univ_three, u_lo]; norm_num
    dsimp only [w_lo]; rw [hnum, hden]; ring
  have hbox4 : 4 * z_lo.im + 3 * z_lo.re ≤ -1 / 2 := by
    have hle := pedalCoord_sSup_eq_zero_le hz_lo_p hw_lo_mem
    rw [hcos2, hsin2, hw_lo_val] at hle
    simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.sub_im, Complex.mul_im] at hle
    norm_num at hle; linarith
  have hsum_lo : trillipseSumA0 z_lo ≤ 23 / 2 :=
    trillipseSumA0_trapezoid_le hbox2 hbox3 hbox1 hbox4
  have hL_hi : trillipseSumA0 z_hi = L := hL z_hi hz_hi_fr
  have hL_lo : trillipseSumA0 z_lo = L := hL z_lo hz_lo_fr
  linarith

/-- Disproof of the general $3 \times 3$ trial trillipse conjecture (`(\ref{trialtrillipse})`,
`covalnumrange3rev.tex:167-198`): not every $3 \times 3$ matrix has `∂W(A)` equal to a trillipse
with its eigenvalues as foci. -/
theorem not_forall_three_by_three_trillipse :
    ¬ ∀ (A : Matrix (Fin 3) (Fin 3) ℂ) (e : Fin 3 → ℂ),
      A.charpoly.roots = Finset.univ.val.map e →
      ∃ L : ℝ, 0 < L ∧ ∀ z ∈ frontier A.numericalRange,
        ∑ j : Fin 3, ovalDist z (e j) = L := by
  intro h
  obtain ⟨L, _, hL⟩ := h A0_matrix ![1 + Complex.I, 5 - Complex.I, -1 + 2 * Complex.I]
    roots_charpoly_A0_matrix
  apply A0_frontier_not_trillipse
  refine ⟨L, fun z hz ↦ ?_⟩
  have hsum := hL z hz
  rw [Fin.sum_univ_three] at hsum
  simpa [add_assoc] using hsum

end A0NotTrillipse

end Papers.arxiv_2410_03744
