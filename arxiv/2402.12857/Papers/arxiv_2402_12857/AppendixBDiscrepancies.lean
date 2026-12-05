module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Kunik, Adrian Kolb, Siegfried
   Müller, Ferdinand Thein, "Radially symmetric solutions of the ultra-relativistic Euler
   equations in several space dimensions", arXiv:2402.12857 (v1),
   https://arxiv.org/abs/2402.12857. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_12857.Defs
public import Papers.arxiv_2402_12857.FluxJacobian
public import Papers.arxiv_2402_12857.Eigensystem
public import Papers.arxiv_2402_12857.UREEigensystem

/-!
# Genuine-Carrier Counterexamples for Appendix B Discrepancies

This module formalizes five genuine-carrier counterexamples refuting the literal printed formulas
for four statement-level typographical discrepancies in Appendix B of Kunik, Kolb, Müller, and
Thein (`arXiv:2402.12857v1`), under standard Lean axioms.

## Main declarations

* `rightEigMatrix_mul_ureFluxJacobian_mul_leftEigMatrix_ne`: counterexample at
  `d = 2, p = 1, u = 0, n = e₁, T = 1` showing `R_{n̄} A_{n̄} L_{n̄} ≠ Λ_{n̄}` whereas
  `L_{n̄} A_{n̄} R_{n̄} = Λ_{n̄}` (`appendix.tex` line 674).
* `printedEigSumS`, `printedEigDetD`, `printedLeftEigVecZero`, `printedLeftEigMatrix`,
  `printedLeftEigMatrix_mul_rightEigMatrix_ne_one`: counterexample at
  `d = 2, p = 1, u = (0, 1), n = (1, 0), T = 1` showing `L_{n̄,printed} R_{n̄} ≠ I` when
  `u_{t_i}` replaces `w̄_{t_i}` (`appendix.tex` lines 863 and 875).
* `printedUreEigenvaluePlus`, `det_ureFluxJacobian_sub_printedUreEigenvaluePlus_ne_zero`:
  counterexample at `d = 2, p = 1, u = n = (1, 0)` showing
  `det(A_{n̄} - λ_{+,printed} I) ≠ 0` (`appendix.tex` line 962).
* `printedUreAlphaShear`, `printedUreRightEigVecZero`,
  `ureFluxJacobian_mulVec_printedUreRightEigVecZero_ne`,
  `ureFluxJacobian_mulVec_printedUreRightEigVecZero_ne_twoD`: counterexamples at
  `d = 3, p = 1, u = (0, 0, 1), n = (1, 0, 0), T = 1` (isolating the `i = 2..2` upper summation
  limit) and `d = 2, p = 1, u = (1, 1), n = (1, 0), T = 1` (isolating the `1 + |u|² + u_{t_2}²`
  vs. `1 + 2(|u|² - u_n²)` denominator even when `d = 2`), showing `α_{i,printed} ≠ α_i` and
  `A_{n̄} r_{0,printed}^i ≠ λ_0 r_{0,printed}^i` (`appendix.tex` line 1017).

## Source correspondence

* `appendix.tex` line 674: `rightEigMatrix_mul_ureFluxJacobian_mul_leftEigMatrix_ne`.
* `appendix.tex` lines 863 and 875: `printedEigSumS`, `printedEigDetD`, `printedLeftEigVecZero`,
  `printedLeftEigMatrix`, `printedLeftEigMatrix_mul_rightEigMatrix_ne_one`.
* `appendix.tex` `\eqref{eq:lambda-spec-pm}` (line 962): `printedUreEigenvaluePlus`,
  `det_ureFluxJacobian_sub_printedUreEigenvaluePlus_ne_zero`.
* `appendix.tex` line 1017: `printedUreAlphaShear`, `printedUreRightEigVecZero`,
  `ureFluxJacobian_mulVec_printedUreRightEigVecZero_ne`,
  `ureFluxJacobian_mulVec_printedUreRightEigVecZero_ne_twoD`.

## Formalization notes

Four statement-level typographical discrepancies appear in Appendix B of `arXiv:2402.12857v1`:

1. **`appendix.tex` line 674 (similarity factor order)**: Writes `R_{n̄} A_{n̄} L_{n̄} = Λ_{n̄}`
   instead of `L_{n̄} A_{n̄} R_{n̄} = Λ_{n̄}`; refuted by
   `rightEigMatrix_mul_ureFluxJacobian_mul_leftEigMatrix_ne`.
2. **`appendix.tex` lines 863 and 875 (`u_{t_i}` vs. `w̄_{t_i}` in `l_0^i` and `S`)**: Prints
   `u_{t_i}` instead of conserved momentum `w̄_{t_i}` (compare line 1024); refuted by
   `printedLeftEigMatrix_mul_rightEigMatrix_ne_one`.
3. **`appendix.tex` line 962 (`\eqref{eq:lambda-spec-pm}`, `2 u_n²` vs. `2 u_n √(1 + |u|²)`)**:
   Prints `2 u_n²` instead of `2 u_n √(1 + |u|²)`; refuted by
   `det_ureFluxJacobian_sub_printedUreEigenvaluePlus_ne_zero`.
4. **`appendix.tex` line 1017 (primitive `α_i` denominator)**: Prints
   `1 + |u|² + ∑_{i=2}^2 u_{t_i}²` instead of `1 + 2 ∑_{k=2}^d u_{t_k}² = 1 + 2 (|u|² - u_n²)`;
   refuted in 3D (`d = 3`) by `ureFluxJacobian_mulVec_printedUreRightEigVecZero_ne` and in 2D
   (`d = 2`) by `ureFluxJacobian_mulVec_printedUreRightEigVecZero_ne_twoD`.
-/

public section

namespace Papers.arxiv_2402_12857

open scoped Matrix

private lemma inner_euclidean_eq_sum {m : ℕ} (x y : EuclideanSpace ℝ (Fin m)) :
    inner ℝ x y = ∑ i : Fin m, x i * y i := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

private lemma norm_euclidean_sq_eq_sum {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    ‖x‖ ^ 2 = ∑ i : Fin m, x i ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ by positivity)]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

private lemma lt_sqrt_of_sq_lt {a b : ℝ} (ha : 0 ≤ a) (h : a ^ 2 < b) : a < Real.sqrt b := by
  rw [← Real.sqrt_sq ha]; exact Real.sqrt_lt_sqrt (sq_nonneg a) h

private lemma sqrt_lt_of_lt_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a < b ^ 2) :
    Real.sqrt a < b := by rw [← Real.sqrt_sq hb]; exact Real.sqrt_lt_sqrt ha h

private lemma extFrameVec_castSucc {d : ℕ} (T : Matrix (Fin d) (Fin d) ℝ) (j i : Fin d) :
    extFrameVec T j i.castSucc = T i j := by rw [extFrameVec_apply, Fin.lastCases_castSucc]
private lemma extFrameVec_last {d : ℕ} (T : Matrix (Fin d) (Fin d) ℝ) (j : Fin d) :
    extFrameVec T j (Fin.last d) = 0 := by rw [extFrameVec_apply, Fin.lastCases_last]
private lemma energyBasisVec_castSucc (d : ℕ) (i : Fin d) :
    energyBasisVec d i.castSucc = 0 := by rw [energyBasisVec_apply, Fin.lastCases_castSucc]
private lemma energyBasisVec_last (d : ℕ) :
    energyBasisVec d (Fin.last d) = 1 := by rw [energyBasisVec_apply, Fin.lastCases_last]

private lemma isAdaptedOrthonormalFrame_single_zero {d : ℕ} [NeZero d] :
    IsAdaptedOrthonormalFrame (EuclideanSpace.single (0 : Fin d) 1)
      (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [isAdaptedOrthonormalFrame_iff]; refine ⟨by simp, fun i ↦ ?_⟩
  by_cases hi : i = 0; · subst hi; simp
  · simp [hi]

/-! ### 1. Similarity factor order (`appendix.tex` line 674) -/

/-- Counterexample showing `R_{n̄} A_{n̄} L_{n̄} ≠ Λ_{n̄}` at `d = 2, p = 1, u = 0, n = e₁, T = 1`,
whereas `L_{n̄} A_{n̄} R_{n̄} = Λ_{n̄}`. -/
theorem rightEigMatrix_mul_ureFluxJacobian_mul_leftEigMatrix_ne :
    let n : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let T : Matrix (Fin 2) (Fin 2) ℝ := 1
    let u : EuclideanSpace ℝ (Fin 2) := 0
    let w : Fin 3 → ℝ := primToConserved 1 u
    let g := urePressureGrad w; let dp := urePressureEnergyDeriv w; let pr := conservedPressure w
    rightEigMatrix n T g dp w pr * ureFluxJacobian n w * leftEigMatrix n T g dp w pr ≠
        eigDiagMatrix n g dp w pr ∧
      leftEigMatrix n T g dp w pr * ureFluxJacobian n w * rightEigMatrix n T g dp w pr =
        eigDiagMatrix n g dp w pr := by
  intro n T u w g dp pr
  have hT : IsAdaptedOrthonormalFrame n T := isAdaptedOrthonormalFrame_single_zero
  refine ⟨fun hbad ↦ ?_, ure_leftEigMatrix_mul_ureFluxJacobian_mul_rightEigMatrix zero_lt_one hT u⟩
  have hRA : rightEigMatrix n T g dp w pr * ureFluxJacobian n w =
      eigDiagMatrix n g dp w pr * rightEigMatrix n T g dp w pr := by
    calc rightEigMatrix n T g dp w pr * ureFluxJacobian n w
        = rightEigMatrix n T g dp w pr * ureFluxJacobian n w *
            (leftEigMatrix n T g dp w pr * rightEigMatrix n T g dp w pr) := by
            rw [ure_leftEigMatrix_mul_rightEigMatrix zero_lt_one hT u, Matrix.mul_one]
      _ = (rightEigMatrix n T g dp w pr * ureFluxJacobian n w * leftEigMatrix n T g dp w pr) *
            rightEigMatrix n T g dp w pr := by simp only [Matrix.mul_assoc]
      _ = eigDiagMatrix n g dp w pr * rightEigMatrix n T g dp w pr := by rw [hbad]
  have h22 := congrFun (congrFun hRA 2) 2
  rw [eigDiagMatrix_def] at h22; dsimp only at h22
  rw [Matrix.diagonal_mul, Matrix.mul_apply, Fin.sum_univ_three] at h22
  have hc0 : (0 : Fin 3) = (0 : Fin 2).castSucc := rfl
  have hc1 : (1 : Fin 3) = (1 : Fin 2).castSucc := rfl
  have hl2 : (2 : Fin 3) = Fin.last 2 := rfl
  have hgrad : g = 0 := by
    dsimp only [g, w]; rw [urePressureGrad_primToConserved zero_lt_one u]; simp [u]
  rw [show rightEigMatrix n T g dp w pr 2 0 = 1 by
      rw [hl2, hc0, rightEigMatrix_apply, Fin.lastCases_castSucc, rightEigVecMinus_apply]
      simp only [↓reduceIte, extFrameVec_last, energyBasisVec_last, mul_zero,
        Finset.sum_const_zero, add_zero, zero_add],
    show rightEigMatrix n T g dp w pr 2 1 = 0 by
      rw [hl2, hc1, rightEigMatrix_apply, Fin.lastCases_castSucc]
      simp only [one_ne_zero, ↓reduceIte, rightEigVecZero_apply, alphaShear_apply, hgrad,
        inner_zero_right, zero_div, extFrameVec_last, energyBasisVec_last, zero_mul, sub_self],
    show rightEigMatrix n T g dp w pr 2 2 = 1 by
      rw [hl2, rightEigMatrix_apply, Fin.lastCases_last, rightEigVecPlus_apply]
      simp only [extFrameVec_last, energyBasisVec_last, mul_zero, Finset.sum_const_zero,
        add_zero, zero_add],
    show ureFluxJacobian n w 0 2 = 1 / 3 by
      rw [ureFluxJacobian_apply, hc0, hl2, fluxJacobianMatrix_castSucc_last,
        show urePressureEnergyDeriv w = 1 / 3 by
          dsimp only [w]; rw [urePressureEnergyDeriv_primToConserved zero_lt_one u, norm_zero]
          norm_num,
        show conservedMomentum w = 0 by simp [w, u, conservedMomentum_primToConserved]]; simp [n],
    show ureFluxJacobian n w 2 2 = 0 by
      rw [ureFluxJacobian_apply, hl2, fluxJacobianMatrix_last_last],
    zero_mul, hl2, Fin.lastCases_last, show eigenvaluePlus n g dp w pr = Real.sqrt 3 / 3 by
      dsimp only [g, dp, pr, w]
      rw [eigenvaluePlus_primToConserved zero_lt_one hT.norm_eq_one, ureEigenvaluePlus_apply,
        norm_zero, inner_zero_right]; norm_num] at h22
  linarith [lt_sqrt_of_sq_lt (a := 1) (b := 3) (by norm_num) (by norm_num)]

/-! ### 2. Left shear eigenvector and sum `S` with `u_{t_i}` (`appendix.tex` lines 863, 875) -/

section PrintedLeftDefs
variable {d : ℕ} [NeZero d] (n : EuclideanSpace ℝ (Fin d)) (T : Matrix (Fin d) (Fin d) ℝ)
  (g : EuclideanSpace ℝ (Fin d)) (dp : ℝ) (w : Fin (d + 1) → ℝ) (p : ℝ)

/-- Literal printed tangential sum `S_printed = ∑_{i ≠ 0} α_i u_{t_i}` using velocity `u_{t_i}`. -/
noncomputable def printedEigSumS : ℝ := ∑ i ∈ Finset.univ.erase (0 : Fin d),
  alphaShear n T g dp w p i * inner ℝ (frameVec T i) (conservedVelocity w)
lemma printedEigSumS_def : printedEigSumS (d := d) = fun n' T' g' dp' w' p' ↦
    ∑ i ∈ Finset.univ.erase (0 : Fin d),
      alphaShear n' T' g' dp' w' p' i * inner ℝ (frameVec T' i) (conservedVelocity w') := by rfl
@[simp] lemma printedEigSumS_apply : printedEigSumS n T g dp w p =
    ∑ i ∈ Finset.univ.erase (0 : Fin d),
      alphaShear n T g dp w p i * inner ℝ (frameVec T i) (conservedVelocity w) := by rfl

/-- Literal printed normalization determinant `D_printed` evaluated with `printedEigSumS`. -/
noncomputable def printedEigDetD : ℝ :=
  let S := printedEigSumS n T g dp w p; let l0 := eigenvalueZero n w p
  let αp := alphaAcousticPlus n g dp w p; let αm := alphaAcousticMinus n g dp w p
  (eigenvalueMinus n g dp w p + αm * l0 * S) * (1 + αp * S) -
    (eigenvaluePlus n g dp w p + αp * l0 * S) * (1 + αm * S)
lemma printedEigDetD_def : printedEigDetD (d := d) = fun n' T' g' dp' w' p' ↦
    let S := printedEigSumS n' T' g' dp' w' p'; let l0 := eigenvalueZero n' w' p'
    let αp := alphaAcousticPlus n' g' dp' w' p'; let αm := alphaAcousticMinus n' g' dp' w' p'
    (eigenvalueMinus n' g' dp' w' p' + αm * l0 * S) * (1 + αp * S) -
      (eigenvaluePlus n' g' dp' w' p' + αp * l0 * S) * (1 + αm * S) := by rfl
@[simp] lemma printedEigDetD_apply : printedEigDetD n T g dp w p =
    (eigenvalueMinus n g dp w p + alphaAcousticMinus n g dp w p * eigenvalueZero n w p *
        printedEigSumS n T g dp w p) * (1 + alphaAcousticPlus n g dp w p *
        printedEigSumS n T g dp w p) -
      (eigenvaluePlus n g dp w p + alphaAcousticPlus n g dp w p * eigenvalueZero n w p *
        printedEigSumS n T g dp w p) * (1 + alphaAcousticMinus n g dp w p *
        printedEigSumS n T g dp w p) := by rfl

/-- Literal printed left shear vector `l_{0,printed}^i` using `u_{t_i}` in place of `w̄_{t_i}`. -/
noncomputable def printedLeftEigVecZero (i : Fin d) : Fin (d + 1) → ℝ :=
  let Dp := printedEigDetD n T g dp w p; let ut := inner ℝ (frameVec T i) (conservedVelocity w)
  let αp := alphaAcousticPlus n g dp w p; let αm := alphaAcousticMinus n g dp w p
  (1 / Dp) • ((ut * (αp - αm)) • extFrameVec T 0 + (∑ j ∈ Finset.univ.erase (0 : Fin d),
    (Dp * (if i = j then 1 else 0) - alphaShear n T g dp w p j * ut * eigBeta n g dp w p) •
      extFrameVec T j) -
    (ut * (αp * eigenvalueMinus n g dp w p - αm * eigenvaluePlus n g dp w p)) • energyBasisVec d)
lemma printedLeftEigVecZero_def : printedLeftEigVecZero (d := d) = fun n' T' g' dp' w' p' i ↦
    let Dp := printedEigDetD n' T' g' dp' w' p'
    let ut := inner ℝ (frameVec T' i) (conservedVelocity w')
    let αp := alphaAcousticPlus n' g' dp' w' p'; let αm := alphaAcousticMinus n' g' dp' w' p'
    (1 / Dp) • ((ut * (αp - αm)) • extFrameVec T' 0 + (∑ j ∈ Finset.univ.erase (0 : Fin d),
      (Dp * (if i = j then 1 else 0) - alphaShear n' T' g' dp' w' p' j * ut *
        eigBeta n' g' dp' w' p') • extFrameVec T' j) - (ut * (αp * eigenvalueMinus n' g' dp' w' p' -
          αm * eigenvaluePlus n' g' dp' w' p')) • energyBasisVec d) := by rfl
@[simp] lemma printedLeftEigVecZero_apply (i : Fin d) (α : Fin (d + 1)) :
    printedLeftEigVecZero n T g dp w p i α = 1 / printedEigDetD n T g dp w p *
      (inner ℝ (frameVec T i) (conservedVelocity w) *
          (alphaAcousticPlus n g dp w p - alphaAcousticMinus n g dp w p) * extFrameVec T 0 α +
        (∑ j ∈ Finset.univ.erase (0 : Fin d), (printedEigDetD n T g dp w p *
          (if i = j then 1 else 0) - alphaShear n T g dp w p j *
          inner ℝ (frameVec T i) (conservedVelocity w) * eigBeta n g dp w p) * extFrameVec T j α) -
        inner ℝ (frameVec T i) (conservedVelocity w) *
          (alphaAcousticPlus n g dp w p * eigenvalueMinus n g dp w p -
            alphaAcousticMinus n g dp w p * eigenvaluePlus n g dp w p) * energyBasisVec d α) := by
  simp only [printedLeftEigVecZero, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Finset.sum_apply,
    smul_eq_mul]

/-- Matrix `L_{n̄,printed}` assembled from the literal printed left-eigenvector formulas. -/
noncomputable def printedLeftEigMatrix : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  let Sp := printedEigSumS n T g dp w p; let Dp := printedEigDetD n T g dp w p
  Matrix.of fun α β ↦ Fin.lastCases
    ((-1 / Dp) * ((1 + alphaAcousticMinus n g dp w p * Sp) * extFrameVec T 0 β +
      (∑ i ∈ Finset.univ.erase (0 : Fin d), alphaShear n T g dp w p i *
        (eigenvalueZero n w p - eigenvalueMinus n g dp w p) * extFrameVec T i β) -
      (alphaAcousticMinus n g dp w p * eigenvalueZero n w p * Sp + eigenvalueMinus n g dp w p) *
        energyBasisVec d β))
    (fun i ↦ if i = 0 then (1 / Dp) * ((1 + alphaAcousticPlus n g dp w p * Sp) * extFrameVec T 0 β +
      (∑ k ∈ Finset.univ.erase (0 : Fin d), alphaShear n T g dp w p k *
        (eigenvalueZero n w p - eigenvaluePlus n g dp w p) * extFrameVec T k β) -
      (alphaAcousticPlus n g dp w p * eigenvalueZero n w p * Sp + eigenvaluePlus n g dp w p) *
        energyBasisVec d β)
    else printedLeftEigVecZero n T g dp w p i β) α
lemma printedLeftEigMatrix_def : printedLeftEigMatrix (d := d) = fun n' T' g' dp' w' p' ↦
    let Sp := printedEigSumS n' T' g' dp' w' p'; let Dp := printedEigDetD n' T' g' dp' w' p'
    Matrix.of fun α β ↦ Fin.lastCases
      ((-1 / Dp) * ((1 + alphaAcousticMinus n' g' dp' w' p' * Sp) * extFrameVec T' 0 β +
        (∑ i ∈ Finset.univ.erase (0 : Fin d), alphaShear n' T' g' dp' w' p' i *
          (eigenvalueZero n' w' p' - eigenvalueMinus n' g' dp' w' p') * extFrameVec T' i β) -
        (alphaAcousticMinus n' g' dp' w' p' * eigenvalueZero n' w' p' * Sp +
          eigenvalueMinus n' g' dp' w' p') * energyBasisVec d β))
      (fun i ↦ if i = 0 then (1 / Dp) *
        ((1 + alphaAcousticPlus n' g' dp' w' p' * Sp) * extFrameVec T' 0 β +
          (∑ k ∈ Finset.univ.erase (0 : Fin d), alphaShear n' T' g' dp' w' p' k *
            (eigenvalueZero n' w' p' - eigenvaluePlus n' g' dp' w' p') * extFrameVec T' k β) -
          (alphaAcousticPlus n' g' dp' w' p' * eigenvalueZero n' w' p' * Sp +
            eigenvaluePlus n' g' dp' w' p') * energyBasisVec d β)
      else printedLeftEigVecZero n' T' g' dp' w' p' i β) α := by rfl
@[simp] lemma printedLeftEigMatrix_apply (α β : Fin (d + 1)) :
    printedLeftEigMatrix n T g dp w p α β =
      let Sp := printedEigSumS n T g dp w p; let Dp := printedEigDetD n T g dp w p
      Fin.lastCases
        ((-1 / Dp) * ((1 + alphaAcousticMinus n g dp w p * Sp) * extFrameVec T 0 β +
          (∑ i ∈ Finset.univ.erase (0 : Fin d), alphaShear n T g dp w p i *
            (eigenvalueZero n w p - eigenvalueMinus n g dp w p) * extFrameVec T i β) -
          (alphaAcousticMinus n g dp w p * eigenvalueZero n w p * Sp + eigenvalueMinus n g dp w p) *
            energyBasisVec d β))
        (fun i ↦ if i = 0 then (1 / Dp) *
          ((1 + alphaAcousticPlus n g dp w p * Sp) * extFrameVec T 0 β +
            (∑ k ∈ Finset.univ.erase (0 : Fin d), alphaShear n T g dp w p k *
              (eigenvalueZero n w p - eigenvaluePlus n g dp w p) * extFrameVec T k β) -
            (alphaAcousticPlus n g dp w p * eigenvalueZero n w p * Sp + eigenvaluePlus n g dp w p) *
              energyBasisVec d β)
        else printedLeftEigVecZero n T g dp w p i β) α := by rfl

end PrintedLeftDefs

private lemma sum_erase_zero_fin_two (f : Fin 2 → ℝ) :
    (∑ i ∈ Finset.univ.erase (0 : Fin 2), f i) = f 1 := by
  have h := Finset.add_sum_erase Finset.univ f (Finset.mem_univ (0 : Fin 2))
  rw [Fin.sum_univ_two] at h; linarith

/-- Counterexample showing `L_{n̄,printed} R_{n̄} ≠ I` at `d = 2, p = 1, u = (0, 1), n = (1, 0),
T = 1` when `u_{t_i}` replaces `w̄_{t_i}`. -/
theorem printedLeftEigMatrix_mul_rightEigMatrix_ne_one :
    let n : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let T : Matrix (Fin 2) (Fin 2) ℝ := 1
    let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let w : Fin 3 → ℝ := primToConserved 1 u
    let g := urePressureGrad w; let dp := urePressureEnergyDeriv w; let pr := conservedPressure w
    printedLeftEigMatrix n T g dp w pr * rightEigMatrix n T g dp w pr ≠ 1 := by
  intro n T u w g dp pr hbad
  have hT : IsAdaptedOrthonormalFrame n T := isAdaptedOrthonormalFrame_single_zero
  have hn : ‖n‖ = 1 := hT.norm_eq_one
  have hu2 : ‖u‖ ^ 2 = 1 := by rw [norm_euclidean_sq_eq_sum, Fin.sum_univ_two]; simp [u]
  have hun : inner ℝ n u = 0 := by rw [inner_euclidean_eq_sum, Fin.sum_univ_two]; simp [n, u]
  have hut1 : inner ℝ (frameVec T 1) u = 1 := by
    rw [inner_euclidean_eq_sum, Fin.sum_univ_two]; simp [T, u]
  have hvel : conservedVelocity w = u := conservedVelocity_primToConserved zero_lt_one u
  have hwt1 : inner ℝ (frameVec T 1) (conservedMomentum w) = 4 * Real.sqrt 2 := by
    rw [inner_conservedMomentum_primToConserved, hu2, hut1]; norm_num
  have hl0 : eigenvalueZero n w pr = 0 := by
    dsimp only [w, pr]
    rw [eigenvalueZero_primToConserved zero_lt_one, ureEigenvalueZero_apply, hun, zero_div]
  have hlp : eigenvaluePlus n g dp w pr = Real.sqrt 5 / 5 := by
    dsimp only [g, dp, pr, w]
    rw [eigenvaluePlus_primToConserved zero_lt_one hn, ureEigenvaluePlus_apply, hu2, hun]; norm_num
  have hlm : eigenvalueMinus n g dp w pr = -Real.sqrt 5 / 5 := by
    dsimp only [g, dp, pr, w]
    rw [eigenvalueMinus_primToConserved zero_lt_one hn, ureEigenvalueMinus_apply, hu2, hun]
    norm_num
  have hα1 : alphaShear n T g dp w pr 1 = -2 * Real.sqrt 2 / 3 := by
    dsimp only [g, dp, pr, w]
    rw [alphaShear_primToConserved zero_lt_one hT u 1, ureAlphaShear_eq_sub_norm hT, hu2, hun, hut1]
    norm_num
  have hαp : alphaAcousticPlus n g dp w pr = 1 / 8 := by
    dsimp only [g, dp, pr, w]
    rw [alphaAcousticPlus_primToConserved zero_lt_one hn, ureAlphaAcousticPlus_apply, hu2, hun]
    norm_num
  have hαm : alphaAcousticMinus n g dp w pr = 1 / 8 := by
    dsimp only [g, dp, pr, w]
    rw [alphaAcousticMinus_primToConserved zero_lt_one hn, ureAlphaAcousticMinus_apply, hu2, hun]
    norm_num
  have hβ : eigBeta n g dp w pr = -Real.sqrt 5 / 20 := by
    rw [eigBeta_apply, hαp, hαm, hlm, hlp, hl0]; ring
  have hSp : printedEigSumS n T g dp w pr = -2 * Real.sqrt 2 / 3 := by
    rw [printedEigSumS_apply, sum_erase_zero_fin_two, hvel, hut1, hα1]; ring
  set Dp := printedEigDetD n T g dp w pr
  have hDp_val : Dp = Real.sqrt 5 * (Real.sqrt 2 - 12) / 30 := by
    dsimp only [Dp]; rw [printedEigDetD_apply, hlm, hlp, hl0, hαp, hαm, hSp]; ring
  have hs2_lt_2 : Real.sqrt 2 < 2 := sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  have hs2_gt_1 : (1 : ℝ) < Real.sqrt 2 := lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have hs5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hDp_neg : Dp < 0 := by rw [hDp_val]; nlinarith
  have h12 := congrFun (congrFun hbad 1) 2
  rw [show (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 2 = 0 by simp, Matrix.mul_apply,
    Fin.sum_univ_three] at h12
  have hc0 : (0 : Fin 3) = (0 : Fin 2).castSucc := rfl
  have hc1 : (1 : Fin 3) = (1 : Fin 2).castSucc := rfl
  have hl2 : (2 : Fin 3) = Fin.last 2 := rfl
  rw [show printedLeftEigMatrix n T g dp w pr 1 0 = 0 by
      rw [hc1, hc0, printedLeftEigMatrix_apply, Fin.lastCases_castSucc]
      simp only [one_ne_zero, zero_ne_one, ↓reduceIte, printedLeftEigVecZero_apply, hvel, hut1, hαp,
        hαm, sub_self, mul_zero, sum_erase_zero_fin_two, extFrameVec_castSucc,
        energyBasisVec_castSucc, T, Matrix.one_apply, add_zero, sub_zero]; ring,
    show printedLeftEigMatrix n T g dp w pr 1 1 =
        1 / Dp * (Dp - (-2 * Real.sqrt 2 / 3) * 1 * (-Real.sqrt 5 / 20)) by
      rw [hc1, printedLeftEigMatrix_apply, Fin.lastCases_castSucc]
      simp only [one_ne_zero, ↓reduceIte, printedLeftEigVecZero_apply, hvel, hut1, hαp, hαm,
        hα1, hβ, sum_erase_zero_fin_two, extFrameVec_castSucc, energyBasisVec_castSucc, T,
        Matrix.one_apply, mul_one, mul_zero, zero_add, sub_zero]; rfl,
    show printedLeftEigMatrix n T g dp w pr 1 2 = 1 / Dp * (Real.sqrt 5 / 20) by
      rw [hc1, hl2, printedLeftEigMatrix_apply, Fin.lastCases_castSucc]
      simp only [one_ne_zero, ↓reduceIte, printedLeftEigVecZero_apply, hvel, hut1, hαp, hαm,
        hlm, hlp, extFrameVec_last, energyBasisVec_last, mul_zero, Finset.sum_const_zero,
        add_zero]; ring,
    show rightEigMatrix n T g dp w pr 1 2 = 1 / 8 * (4 * Real.sqrt 2) by
      rw [hc1, hl2, rightEigMatrix_apply, Fin.lastCases_last, rightEigVecPlus_apply,
        sum_erase_zero_fin_two, hαp, hwt1, extFrameVec_castSucc, extFrameVec_castSucc,
        energyBasisVec_castSucc]
      simp only [T, Matrix.one_apply, one_ne_zero, ↓reduceIte, mul_zero, zero_add, mul_one,
        add_zero],
    show rightEigMatrix n T g dp w pr 2 2 = 1 by
      rw [hl2, rightEigMatrix_apply, Fin.lastCases_last, rightEigVecPlus_apply, extFrameVec_last,
        energyBasisVec_last]
      simp only [extFrameVec_last, mul_zero, Finset.sum_const_zero, add_zero, zero_add],
    zero_mul, zero_add, show 1 / Dp * (Dp - -2 * Real.sqrt 2 / 3 * 1 * (-Real.sqrt 5 / 20)) *
        (1 / 8 * (4 * Real.sqrt 2)) + 1 / Dp * (Real.sqrt 5 / 20) * 1 =
      1 / Dp * (Real.sqrt 5 * (1 - 4 * Real.sqrt 2) / 20) by rw [hDp_val]; ring] at h12
  exact mul_ne_zero (one_div_ne_zero hDp_neg.ne)
    (div_ne_zero (mul_ne_zero hs5_pos.ne' (by linarith)) (by norm_num)) h12

/-! ### 3. Primitive fast acoustic eigenvalue (`appendix.tex` line 962) -/

/-- Literal printed fast acoustic eigenvalue with `2 u_n²` in place of `2 u_n √(1 + ‖u‖²)`. -/
noncomputable def printedUreEigenvaluePlus {d : ℕ} (n u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (2 * inner ℝ n u ^ 2 + Real.sqrt (2 * (‖u‖ ^ 2 - inner ℝ n u ^ 2) + 3)) / (3 + 2 * ‖u‖ ^ 2)
lemma printedUreEigenvaluePlus_def {d : ℕ} : printedUreEigenvaluePlus (d := d) = fun n u ↦
    (2 * inner ℝ n u ^ 2 + Real.sqrt (2 * (‖u‖ ^ 2 - inner ℝ n u ^ 2) + 3)) /
      (3 + 2 * ‖u‖ ^ 2) := by rfl
@[simp] lemma printedUreEigenvaluePlus_apply {d : ℕ} (n u : EuclideanSpace ℝ (Fin d)) :
    printedUreEigenvaluePlus n u = (2 * inner ℝ n u ^ 2 +
      Real.sqrt (2 * (‖u‖ ^ 2 - inner ℝ n u ^ 2) + 3)) / (3 + 2 * ‖u‖ ^ 2) := by rfl

/-- Counterexample showing `det(A_{n̄} - λ_{+,printed} I) ≠ 0` at `d = 2, p = 1, u = n = (1, 0)`. -/
theorem det_ureFluxJacobian_sub_printedUreEigenvaluePlus_ne_zero :
    let n : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let w : Fin 3 → ℝ := primToConserved 1 u
    (ureFluxJacobian n w -
      printedUreEigenvaluePlus n u • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det ≠ 0 := by
  intro n u w hdet
  have hn : ‖n‖ = 1 := (isAdaptedOrthonormalFrame_single_zero (d := 2)).norm_eq_one
  have hu2 : ‖u‖ ^ 2 = 1 := by rw [show u = n from rfl, hn]; norm_num
  have hun : inner ℝ n u = 1 := by rw [inner_euclidean_eq_sum, Fin.sum_univ_two]; simp [n, u]
  have hw_mem : w ∈ multiDConservedSpace 2 := primToConserved_mem_multiDConservedSpace zero_lt_one u
  rw [ureFluxJacobian_eq, det_fluxJacobianMatrix_sub_smul_eq_zero_iff hn _ _ w _
    (conservedEnergy_add_conservedPressure_pos hw_mem).ne'
    (ure_charDiscriminant_nonneg zero_lt_one hn u),
    eigenvalueZero_primToConserved zero_lt_one, eigenvalueMinus_primToConserved zero_lt_one hn,
    eigenvaluePlus_primToConserved zero_lt_one hn] at hdet
  rw [show printedUreEigenvaluePlus n u = (2 + Real.sqrt 3) / 5 by
      rw [printedUreEigenvaluePlus_apply, hu2, hun]; norm_num,
    show ureEigenvalueZero n u = 1 / Real.sqrt 2 by
      rw [ureEigenvalueZero_apply, hu2, hun]; norm_num,
    show ureEigenvalueMinus n u = (2 * Real.sqrt 2 - Real.sqrt 3) / 5 by
      rw [ureEigenvalueMinus_apply, hu2, hun]; norm_num,
    show ureEigenvaluePlus n u = (2 * Real.sqrt 2 + Real.sqrt 3) / 5 by
      rw [ureEigenvaluePlus_apply, hu2, hun]; norm_num] at hdet
  have hs2_gt_1 : (1 : ℝ) < Real.sqrt 2 := lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have hs2_pos : 0 < Real.sqrt 2 := by linarith
  have hs3_gt_1 : (1 : ℝ) < Real.sqrt 3 := lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have hs2_lt_32 : Real.sqrt 2 < 3 / 2 :=
    sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  rcases hdet with ⟨_, h0⟩ | hm | hp
  · have hmul : 5 = Real.sqrt 2 * (2 + Real.sqrt 3) := by field_simp [hs2_pos.ne'] at h0; linarith
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h118 : (11 / 8 : ℝ) < Real.sqrt 3 := lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
    have h25 : (25 : ℝ) = 14 + 8 * Real.sqrt 3 := by
      calc (25 : ℝ) = (Real.sqrt 2 * (2 + Real.sqrt 3)) ^ 2 := by rw [← hmul]; norm_num
        _ = Real.sqrt 2 ^ 2 * (4 + 4 * Real.sqrt 3 + Real.sqrt 3 ^ 2) := by ring
        _ = 14 + 8 * Real.sqrt 3 := by rw [hsq2, hsq3]; ring
    linarith
  · linarith
  · linarith

/-! ### 4. Primitive shear coefficient denominator (`appendix.tex` line 1017) -/

/-- Literal printed primitive shear coefficient `α_{i,printed}` with upper summation limit `2`. -/
noncomputable def printedUreAlphaShear {d : ℕ} (T : Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (i : Fin d) : ℝ :=
  -2 * inner ℝ (frameVec T i) u * Real.sqrt (1 + ‖u‖ ^ 2) /
    (1 + ‖u‖ ^ 2 + ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ k.val = 1),
      inner ℝ (frameVec T k) u ^ 2)
lemma printedUreAlphaShear_def {d : ℕ} : printedUreAlphaShear (d := d) = fun T u i ↦
    -2 * inner ℝ (frameVec T i) u * Real.sqrt (1 + ‖u‖ ^ 2) /
      (1 + ‖u‖ ^ 2 + ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ k.val = 1),
        inner ℝ (frameVec T k) u ^ 2) := by rfl
@[simp] lemma printedUreAlphaShear_apply {d : ℕ} (T : Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (i : Fin d) : printedUreAlphaShear T u i =
      -2 * inner ℝ (frameVec T i) u * Real.sqrt (1 + ‖u‖ ^ 2) /
        (1 + ‖u‖ ^ 2 + ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ k.val = 1),
          inner ℝ (frameVec T k) u ^ 2) := by rfl

/-- Literal printed primitive right shear vector `r_{0,printed}^i`. -/
noncomputable def printedUreRightEigVecZero {d : ℕ} [NeZero d] (n : EuclideanSpace ℝ (Fin d))
    (T : Matrix (Fin d) (Fin d) ℝ) (u : EuclideanSpace ℝ (Fin d)) (i : Fin d) : Fin (d + 1) → ℝ :=
  extFrameVec T i -
    printedUreAlphaShear T u i • (energyBasisVec d + ureEigenvalueZero n u • extFrameVec T 0)
lemma printedUreRightEigVecZero_def {d : ℕ} [NeZero d] :
    printedUreRightEigVecZero (d := d) = fun n T u i ↦ extFrameVec T i -
      printedUreAlphaShear T u i •
        (energyBasisVec d + ureEigenvalueZero n u • extFrameVec T 0) := by rfl
@[simp] lemma printedUreRightEigVecZero_apply {d : ℕ} [NeZero d] (n : EuclideanSpace ℝ (Fin d))
    (T : Matrix (Fin d) (Fin d) ℝ) (u : EuclideanSpace ℝ (Fin d)) (i : Fin d) (α : Fin (d + 1)) :
    printedUreRightEigVecZero n T u i α = extFrameVec T i α - printedUreAlphaShear T u i *
      (energyBasisVec d α + ureEigenvalueZero n u * extFrameVec T 0 α) := by
  simp only [printedUreRightEigVecZero, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]

/-- Counterexample showing `A_{n̄} r_{0,printed}^3 ≠ λ_0 r_{0,printed}^3` at `d = 3, p = 1`,
`u = (0, 0, 1)`, `n = (1, 0, 0)`, `T = 1`. -/
theorem ureFluxJacobian_mulVec_printedUreRightEigVecZero_ne :
    let n : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let T : Matrix (Fin 3) (Fin 3) ℝ := 1
    let u : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
    let w : Fin 4 → ℝ := primToConserved 1 u
    ureFluxJacobian n w *ᵥ printedUreRightEigVecZero n T u 2 ≠
      eigenvalueZero n w (conservedPressure w) • printedUreRightEigVecZero n T u 2 := by
  intro n T u w hbad
  have hu2 : ‖u‖ ^ 2 = 1 := by rw [norm_euclidean_sq_eq_sum, Fin.sum_univ_three]; simp [u]
  have hun : inner ℝ n u = 0 := by rw [inner_euclidean_eq_sum, Fin.sum_univ_three]; simp [n, u]
  have hut2 : inner ℝ (frameVec T 2) u = 1 := by
    rw [inner_euclidean_eq_sum, Fin.sum_univ_three]; simp [T, u]
  have hfilt : (∑ k ∈ Finset.univ.filter (fun k : Fin 3 ↦ k.val = 1),
      inner ℝ (frameVec T k) u ^ 2) = 0 := Finset.sum_eq_zero fun k hk ↦ by
    have hk1 : k = 1 := Fin.ext (Finset.mem_filter.mp hk).2
    subst hk1; rw [inner_euclidean_eq_sum, Fin.sum_univ_three]; simp [T, u]
  have hαp : printedUreAlphaShear T u 2 = -Real.sqrt 2 := by
    rw [printedUreAlphaShear_apply, hu2, hut2, hfilt]; norm_num; ring
  have hl0_prim : ureEigenvalueZero n u = 0 := by rw [ureEigenvalueZero_apply, hun, zero_div]
  have hl0 : eigenvalueZero n w (conservedPressure w) = 0 := by
    rw [eigenvalueZero_primToConserved zero_lt_one, hl0_prim]
  have hwn : inner ℝ n (conservedMomentum w) = 0 := by
    rw [inner_conservedMomentum_primToConserved, hun, mul_zero]
  have hgrad2 : urePressureGrad w 2 = -2 * Real.sqrt 2 / 5 := by
    rw [urePressureGrad_primToConserved zero_lt_one u, hu2]; simp [u]; norm_num; ring
  have hdpE : urePressureEnergyDeriv w = 3 / 5 := by
    rw [urePressureEnergyDeriv_primToConserved zero_lt_one u, hu2]; norm_num
  have h0 := congrFun hbad 0
  rw [hl0, Pi.smul_apply, zero_smul, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h0
  have hc0 : (0 : Fin 4) = (0 : Fin 3).castSucc := rfl
  have hc1 : (1 : Fin 4) = (1 : Fin 3).castSucc := rfl
  have hc2 : (2 : Fin 4) = (2 : Fin 3).castSucc := rfl
  have hl3 : (3 : Fin 4) = Fin.last 3 := rfl
  rw [show printedUreRightEigVecZero n T u 2 0 = 0 by
      rw [hc0, printedUreRightEigVecZero_apply, hl0_prim, extFrameVec_castSucc,
        extFrameVec_castSucc, energyBasisVec_castSucc]; simp [T],
    show printedUreRightEigVecZero n T u 2 1 = 0 by
      rw [hc1, printedUreRightEigVecZero_apply, hl0_prim, extFrameVec_castSucc,
        extFrameVec_castSucc, energyBasisVec_castSucc]; simp [T],
    show printedUreRightEigVecZero n T u 2 2 = 1 by
      rw [hc2, printedUreRightEigVecZero_apply, hl0_prim, extFrameVec_castSucc,
        extFrameVec_castSucc, energyBasisVec_castSucc]; simp [T],
    show printedUreRightEigVecZero n T u 2 3 = Real.sqrt 2 by
      rw [hl3, printedUreRightEigVecZero_apply, hl0_prim, hαp, extFrameVec_last, extFrameVec_last,
        energyBasisVec_last]; ring,
    show ureFluxJacobian n w 0 2 = -2 * Real.sqrt 2 / 5 by
      rw [ureFluxJacobian_apply, hc0, hc2, fluxJacobianMatrix_castSucc_castSucc, hwn, hgrad2]
      simp [w, u, n],
    show ureFluxJacobian n w 0 3 = 3 / 5 by
      rw [ureFluxJacobian_apply, hc0, hl3, fluxJacobianMatrix_castSucc_last, hwn, hdpE]
      simp [n]] at h0
  linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)]

/-- Counterexample showing `α_{2,printed} ≠ α_2` and `A_{n̄} r_{0,printed}^2 ≠ λ_0 r_{0,printed}^2`
at `d = 2, p = 1, u = (1, 1), n = (1, 0), T = 1`, where `d = 2` matches the summation upper
limit `i = 2..2` in `appendix.tex` line 1017 yet `1 + |u|² + u_{t_2}² = 4 ≠ 3`. -/
theorem ureFluxJacobian_mulVec_printedUreRightEigVecZero_ne_twoD :
    let n : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let T : Matrix (Fin 2) (Fin 2) ℝ := 1
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let w : Fin 3 → ℝ := primToConserved 1 u
    printedUreAlphaShear T u 1 ≠ ureAlphaShear T u 1 ∧
      ureFluxJacobian n w *ᵥ printedUreRightEigVecZero n T u 1 ≠
        eigenvalueZero n w (conservedPressure w) • printedUreRightEigVecZero n T u 1 := by
  intro n T u w
  have hT : IsAdaptedOrthonormalFrame n T := isAdaptedOrthonormalFrame_single_zero
  have hu0 : u 0 = 1 := rfl
  have hu1 : u 1 = 1 := rfl
  have hu2 : ‖u‖ ^ 2 = 2 := by
    rw [norm_euclidean_sq_eq_sum, Fin.sum_univ_two, hu0, hu1]; norm_num
  have hun : inner ℝ n u = 1 := by
    rw [inner_euclidean_eq_sum, Fin.sum_univ_two, hu0, hu1]; simp [n]
  have hut1 : inner ℝ (frameVec T 1) u = 1 := by
    rw [inner_euclidean_eq_sum, Fin.sum_univ_two, hu0, hu1]; simp [T]
  have hfilt : (∑ k ∈ Finset.univ.filter (fun k : Fin 2 ↦ k.val = 1),
      inner ℝ (frameVec T k) u ^ 2) = 1 := by
    have hset : Finset.univ.filter (fun k : Fin 2 ↦ k.val = 1) = {1} := by
      ext k; fin_cases k <;> simp
    rw [hset, Finset.sum_singleton, hut1]; norm_num
  have hαp : printedUreAlphaShear T u 1 = -Real.sqrt 3 / 2 := by
    rw [printedUreAlphaShear_apply, hu2, hut1, hfilt]; norm_num; ring
  have hαt : ureAlphaShear T u 1 = -2 * Real.sqrt 3 / 3 := by
    rw [ureAlphaShear_eq_sub_norm hT, hu2, hun, hut1]; norm_num
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (show (0 : ℝ) < 3 by norm_num)
  refine ⟨fun hαeq ↦ by rw [hαp, hαt] at hαeq; linarith, fun hbad ↦ ?_⟩
  have hl0_prim : ureEigenvalueZero n u = 1 / Real.sqrt 3 := by
    rw [ureEigenvalueZero_apply, hu2, hun]; norm_num
  have hl0 : eigenvalueZero n w (conservedPressure w) = 1 / Real.sqrt 3 := by
    rw [eigenvalueZero_primToConserved zero_lt_one, hl0_prim]
  have hwn : inner ℝ n (conservedMomentum w) = 4 * Real.sqrt 3 := by
    rw [inner_conservedMomentum_primToConserved, hu2, hun]; norm_num
  have hw0 : w (0 : Fin 2).castSucc = 4 * Real.sqrt 3 := by
    dsimp only [w]; rw [primToConserved_castSucc, hu0, hu2]; norm_num
  have hw_end : conservedEnergy w = 11 := by
    dsimp only [w]; rw [conservedEnergy_primToConserved, hu2]; norm_num
  have hp_val : conservedPressure w = 1 := by
    dsimp only [w]; rw [conservedPressure_primToConserved zero_lt_one]
  have hgrad0 : urePressureGrad w 0 = -2 * Real.sqrt 3 / 7 := by
    rw [urePressureGrad_primToConserved zero_lt_one u, hu2]; simp [hu0]; norm_num; ring
  have hgrad1 : urePressureGrad w 1 = -2 * Real.sqrt 3 / 7 := by
    rw [urePressureGrad_primToConserved zero_lt_one u, hu2]; simp [hu1]; norm_num; ring
  have hdpE : urePressureEnergyDeriv w = 5 / 7 := by
    rw [urePressureEnergyDeriv_primToConserved zero_lt_one u, hu2]; norm_num
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hn0 : n 0 = 1 := by simp [n]
  have hn1 : n 1 = 0 := by simp [n]
  have h0 := congrFun hbad 0
  rw [hl0, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0
  have hc0 : (0 : Fin 3) = (0 : Fin 2).castSucc := rfl
  have hc1 : (1 : Fin 3) = (1 : Fin 2).castSucc := rfl
  have hl2 : (2 : Fin 3) = Fin.last 2 := rfl
  have hr0 : printedUreRightEigVecZero n T u 1 0 = 1 / 2 := by
    rw [hc0, printedUreRightEigVecZero_apply, hαp, hl0_prim, extFrameVec_castSucc,
      extFrameVec_castSucc, energyBasisVec_castSucc]
    simp only [T, Matrix.one_apply, zero_ne_one, ↓reduceIte, zero_add, mul_one, zero_sub]
    field_simp [hs3_pos.ne']
  have hr1 : printedUreRightEigVecZero n T u 1 1 = 1 := by
    rw [hc1, printedUreRightEigVecZero_apply, extFrameVec_castSucc, extFrameVec_castSucc,
      energyBasisVec_castSucc]; simp [T]
  have hr2 : printedUreRightEigVecZero n T u 1 2 = Real.sqrt 3 / 2 := by
    rw [hl2, printedUreRightEigVecZero_apply, hαp, extFrameVec_last, extFrameVec_last,
      energyBasisVec_last]; ring
  have hA00 : ureFluxJacobian n w 0 0 = 10 * Real.sqrt 3 / 21 := by
    rw [ureFluxJacobian_apply, hc0, fluxJacobianMatrix_castSucc_castSucc, hwn, hw_end, hp_val,
      hw0, hgrad0, hn0]
    simp only [↓reduceIte, one_mul, mul_one]
    linear_combination 2 / 63 * Real.sqrt 3 * hsq3
  have hA01 : ureFluxJacobian n w 0 1 = -4 * Real.sqrt 3 / 21 := by
    rw [ureFluxJacobian_apply, hc0, hc1, fluxJacobianMatrix_castSucc_castSucc, hwn, hw_end,
      hp_val, hw0, hgrad1, hn0, hn1]
    simp only [zero_ne_one, ↓reduceIte, one_mul, mul_zero, add_zero]
    linear_combination 2 / 63 * Real.sqrt 3 * hsq3
  have hA02 : ureFluxJacobian n w 0 2 = 1 / 7 := by
    rw [ureFluxJacobian_apply, hc0, hl2, fluxJacobianMatrix_castSucc_last, hwn, hw_end, hp_val,
      hw0, hdpE, hn0, mul_one]
    linear_combination -4 / 21 * hsq3
  rw [hr0, hr1, hr2, hA00, hA01, hA02] at h0
  have h15 : (15 : ℝ) = 21 := by
    have hmul : (10 * Real.sqrt 3 / 21 * (1 / 2) + -4 * Real.sqrt 3 / 21 * 1 +
        1 / 7 * (Real.sqrt 3 / 2)) * (42 * Real.sqrt 3) =
        1 / Real.sqrt 3 * (1 / 2) * (42 * Real.sqrt 3) := congrArg (· * (42 * Real.sqrt 3)) h0
    have hlhs : (10 * Real.sqrt 3 / 21 * (1 / 2) + -4 * Real.sqrt 3 / 21 * 1 +
        1 / 7 * (Real.sqrt 3 / 2)) * (42 * Real.sqrt 3) = 15 := by
      linear_combination 5 * hsq3
    have hrhs : 1 / Real.sqrt 3 * (1 / 2) * (42 * Real.sqrt 3) = 21 := by
      field_simp [hs3_pos.ne']; ring
    linarith
  norm_num at h15

end Papers.arxiv_2402_12857
