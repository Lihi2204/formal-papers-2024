module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander Dyachenko, Carlos M. da Fonseca, and Mikhail Tyaglov, "$a$-potent Schwarz matrices and
Bessel-like Jacobi polynomials", arXiv:2406.11032, https://arxiv.org/abs/2406.11032. Original paper
copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2406_11032/README.md. -/

public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import Papers.arxiv_2406_11032.OrthogonalityWeights
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Determinantal Orthogonal Polynomials, Norms, and Distributional Weight

Formalization of the second half of Section 3.2 (`\label{subsection:orthogonality}`, lines
1113–1388) of Alexander Dyachenko, Carlos M. da Fonseca, and Mikhail Tyaglov, *$a$-potent Schwarz
matrices and Bessel-like Jacobi polynomials* (`arXiv:2406.11032`):

1. **Determinantal orthogonal polynomials `Q_m` and orthogonality** (`\eqref{orthopoly.functional}`,
   `\eqref{three-term.rec.rel.ortopoly.Q}`, `\eqref{orthogonality}`, `\eqref{norm.2}`):
   `detOrthogPoly`, three-term recurrence and coincidence `Q_m = P_m` for `m ≤ n`, prefix
   orthogonality `Polynomial.IsOrthogonalPrefix`, and exact squared norms `C_m` in product,
   binomial/double-factorial, and `Real.Gamma` forms.
2. **Distributional weight `w_a` and inverse Fourier transform** (`\eqref{functional.w}`, Theorem
   line 1345, lines 1378–1386): `schwarzDistribFunctional`, unconditional series convergence of
   `F⁻¹ w_a(t) = (-a e^{-i a t} / (2π)) L_{n-1}^{(1)}(2 i a t)`, and recovery of `\alpha_k` and
   `\mathcal{L}_n^a` via derivatives at `t = 0`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_11032

noncomputable section

open Finset Matrix PaperLib Polynomial
open scoped Matrix Polynomial Nat Real Topology ENNReal

/-! ### 1. Determinantal orthogonal polynomials `Q_m` and orthogonality -/

section OrthogonalPolynomials

/-- The `(m + 1) × (m + 1)` polynomial matrix defining `Q_m(z)` (`\eqref{orthopoly.functional}`,
line 1129), whose first `m` rows are Hankel moments `C (s_{i+j})` and whose last row is
`(1, X, ..., X^m)`. -/
def detOrthogPolyMatrix {R : Type*} [CommRing R] (n : ℕ) (a : R) (m : ℕ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R[X] :=
  Matrix.of fun i j : Fin (m + 1) ↦
    if i.1 = m then X ^ j.1 else C (momentS n a (i.1 + j.1))

/-- The `m`-th determinantal orthogonal polynomial `Q_m(X)` (`\eqref{orthopoly.functional}`,
line 1129): `(schwarzHankelDet n a m)⁻¹ * det (detOrthogPolyMatrix n a m)`. -/
def detOrthogPoly {K : Type*} [Field K] (n : ℕ) (a : K) (m : ℕ) : K[X] :=
  C (schwarzHankelDet n a m)⁻¹ * (detOrthogPolyMatrix n a m).det

/-- Definitional unfolding of `detOrthogPoly`. -/
theorem detOrthogPoly_def {K : Type*} [Field K] (n : ℕ) (a : K) (m : ℕ) :
    detOrthogPoly n a m = C (schwarzHankelDet n a m)⁻¹ * (detOrthogPolyMatrix n a m).det := rfl

@[simp, grind =]
theorem detOrthogPoly_zero {K : Type*} [Field K] (n : ℕ) (a : K) :
    detOrthogPoly n a 0 = 1 := by
  simp [detOrthogPoly_def, detOrthogPolyMatrix]

private lemma det_detOrthogPolyMatrix_eq_sum {R : Type*} [CommRing R] (n : ℕ) (a : R) (m : ℕ) :
    (detOrthogPolyMatrix n a m).det =
      ∑ j : Fin (m + 1),
        (-1 : R[X]) ^ (m + j.1) * X ^ j.1 *
          C (((detOrthogPolyMatrix n a m).submatrix (Fin.last m).succAbove j.succAbove).map
            (eval 0)).det := by
  rw [Matrix.det_succ_row (detOrthogPolyMatrix n a m) (Fin.last m)]
  refine sum_congr rfl fun j _ ↦ ?_
  have hrow : detOrthogPolyMatrix n a m (Fin.last m) j = X ^ j.1 := by
    simp [detOrthogPolyMatrix]
  have hsub :
      (detOrthogPolyMatrix n a m).submatrix (Fin.last m).succAbove j.succAbove =
        C.mapMatrix (((detOrthogPolyMatrix n a m).submatrix (Fin.last m).succAbove j.succAbove).map
          (eval 0)) := by
    refine Matrix.ext fun i k ↦ ?_
    have hi : i.1 ≠ m := Nat.ne_of_lt i.isLt
    simp [detOrthogPolyMatrix, hi]
  conv_lhs => rw [hrow, hsub]
  rw [RingHom.map_det, Fin.val_last]

private lemma coeff_neg_one_pow_mul_X_pow_mul_C {R : Type*} [CommRing R] (e j k : ℕ) (c : R) :
    ((-1 : R[X]) ^ e * X ^ j * C c).coeff k = if k = j then (-1 : R) ^ e * c else 0 := by
  have h : (-1 : R[X]) ^ e * X ^ j * C c = C ((-1 : R) ^ e * c) * X ^ j := by
    have hneg : (-1 : R[X]) ^ e = C ((-1 : R) ^ e) := by simp
    rw [hneg, C_mul]; ring
  rw [h, coeff_C_mul, coeff_X_pow]; split_ifs <;> ring

private lemma coeff_det_detOrthogPolyMatrix_of_gt {R : Type*} [CommRing R] (n : ℕ) (a : R)
    {m k : ℕ} (hmk : m < k) :
    (detOrthogPolyMatrix n a m).det.coeff k = 0 := by
  rw [det_detOrthogPolyMatrix_eq_sum, finsetSum_coeff]
  refine sum_eq_zero fun j _ ↦ ?_
  have hj_lt : j.1 < k := lt_of_le_of_lt (Nat.lt_succ_iff.mp j.isLt) hmk
  rw [coeff_neg_one_pow_mul_X_pow_mul_C, ite_eq_right (Nat.ne_of_gt hj_lt)]

private lemma coeff_det_detOrthogPolyMatrix_self {R : Type*} [CommRing R] (n : ℕ) (a : R) (m : ℕ) :
    (detOrthogPolyMatrix n a m).det.coeff m = schwarzHankelDet n a m := by
  rw [det_detOrthogPolyMatrix_eq_sum, finsetSum_coeff, sum_eq_single (Fin.last m)]
  · rw [coeff_neg_one_pow_mul_X_pow_mul_C, Fin.val_last, ite_eq_left rfl, ← two_mul,
      pow_mul, neg_one_sq, one_pow, one_mul, schwarzHankelDet_def]
    exact congrArg Matrix.det (Matrix.ext fun i k ↦ by
      simp [detOrthogPolyMatrix, schwarzHankelMatrix_apply, Nat.ne_of_lt i.isLt])
  · intro j _ hj
    rw [coeff_neg_one_pow_mul_X_pow_mul_C, ite_eq_right fun h ↦ hj (Fin.ext h.symm)]
  · intro hmem; exact absurd (mem_univ _) hmem

/-- When `schwarzHankelDet n a m ≠ 0`, `(detOrthogPoly n a m).natDegree = m`. -/
theorem natDegree_detOrthogPoly {K : Type*} [Field K] (n : ℕ) (a : K) (m : ℕ)
    (hD : schwarzHankelDet n a m ≠ 0) :
    (detOrthogPoly n a m).natDegree = m := by
  refine le_antisymm ?_ (le_natDegree_of_ne_zero ?_)
  · rw [natDegree_le_iff_coeff_eq_zero]
    exact fun k hmk ↦ by
      rw [detOrthogPoly_def, coeff_C_mul, coeff_det_detOrthogPolyMatrix_of_gt n a hmk, mul_zero]
  · rw [detOrthogPoly_def, coeff_C_mul, coeff_det_detOrthogPolyMatrix_self, inv_mul_cancel₀ hD]
    exact one_ne_zero

/-- When `schwarzHankelDet n a m ≠ 0`, `detOrthogPoly n a m` is monic of degree `m`. -/
theorem monic_detOrthogPoly {K : Type*} [Field K] (n : ℕ) (a : K) (m : ℕ)
    (hD : schwarzHankelDet n a m ≠ 0) :
    (detOrthogPoly n a m).Monic := by
  rw [Monic, leadingCoeff, natDegree_detOrthogPoly n a m hD, detOrthogPoly_def, coeff_C_mul,
    coeff_det_detOrthogPolyMatrix_self, inv_mul_cancel₀ hD]

/-- **Second leading coefficient formula (`\eqref{orthopoly.functional.2nd.coef}`, line 1177)**:
for `1 ≤ m` and `schwarzHankelDet n a m ≠ 0`,
`(detOrthogPoly n a m).coeff (m - 1) = -shiftedSchwarzHankelDet n a m / schwarzHankelDet n a m`. -/
theorem coeff_detOrthogPoly_sub_one {K : Type*} [Field K] (n : ℕ) (a : K) {m : ℕ} (hm : 1 ≤ m)
    (hD : schwarzHankelDet n a m ≠ 0) :
    (detOrthogPoly n a m).coeff (m - 1) =
      -shiftedSchwarzHankelDet n a m / schwarzHankelDet n a m := by
  let j0 : Fin (m + 1) := ⟨m - 1, by omega⟩
  rw [detOrthogPoly_def, coeff_C_mul, det_detOrthogPolyMatrix_eq_sum, finsetSum_coeff,
    sum_eq_single j0]
  · rw [coeff_neg_one_pow_mul_X_pow_mul_C, ite_eq_left rfl]
    have hsign : (-1 : K) ^ (m + j0.1) = -1 := by
      have hexp : m + j0.1 = 2 * (m - 1) + 1 := by dsimp [j0]; omega
      rw [hexp, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
    have hsub :
        (((detOrthogPolyMatrix n a m).submatrix (Fin.last m).succAbove j0.succAbove).map
          (eval 0)).det = shiftedSchwarzHankelDet n a m := by
      rw [shiftedSchwarzHankelDet_def]
      refine congrArg Matrix.det (Matrix.ext fun i k ↦ ?_)
      have hi_val : ((Fin.last m).succAbove i).1 = i.1 := by simp [Fin.succAbove]
      simp only [Matrix.map_apply, Matrix.submatrix_apply, detOrthogPolyMatrix, Matrix.of_apply,
        hi_val, Nat.ne_of_lt i.isLt, ↓reduceIte, eval_C, shiftedSchwarzHankelMatrix_apply]
      by_cases hk : k.1 < m - 1
      · have hk_val : (j0.succAbove k).1 = k.1 := by simp [Fin.succAbove, j0, Fin.lt_def, hk]
        rw [hk_val, ite_eq_right (by omega : k.1 + 1 ≠ m)]
      · have hk_val : (j0.succAbove k).1 = k.1 + 1 := by
          simp [Fin.succAbove, j0, Fin.lt_def, show ¬ k.1 < m - 1 by omega]
        rw [hk_val, ite_eq_left (by have := k.isLt; omega),
          show i.1 + (k.1 + 1) = i.1 + m by have := k.isLt; omega]
    rw [hsign, hsub]; field_simp [hD]
  · intro j _ hj
    rw [coeff_neg_one_pow_mul_X_pow_mul_C, ite_eq_right fun h ↦ hj (Fin.ext h.symm)]
  · intro hmem; exact absurd (mem_univ _) hmem

/-- Exact second coefficient `A_{1, m} = -a n` (line 1259) for `1 ≤ m ≤ n` and `a ≠ 0`. -/
theorem coeff_detOrthogPoly_sub_one_eq_neg_mul {K : Type*} [Field K] [CharZero K]
    {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) {a : K} (ha : a ≠ 0) :
    (detOrthogPoly n a m).coeff (m - 1) = -a * (n : K) := by
  have hD := schwarzHankelDet_ne_zero hm hmn ha
  rw [coeff_detOrthogPoly_sub_one n a hm hD, shiftedSchwarzHankelDet_eq hm hmn a]
  field_simp [hD]

private lemma schwarzPolyFunctional_X_pow_mul_det_detOrthogPolyMatrix {K : Type*} [Field K]
    [CharZero K] (n : ℕ) (a : K) (m r : ℕ) :
    schwarzPolyFunctional n a (X ^ r * (detOrthogPolyMatrix n a m).det) =
      (Matrix.of fun i j : Fin (m + 1) ↦
        momentS n a ((if i.1 = m then r else i.1) + j.1)).det := by
  rw [det_detOrthogPolyMatrix_eq_sum, mul_sum, map_sum, Matrix.det_succ_row _ (Fin.last m)]
  refine sum_congr rfl fun j _ ↦ ?_
  set c := (((detOrthogPolyMatrix n a m).submatrix (Fin.last m).succAbove j.succAbove).map
    (eval 0)).det
  have hpoly :
      X ^ r * ((-1 : K[X]) ^ (m + j.1) * X ^ j.1 * C c) =
        ((-1 : K) ^ (m + j.1) * c) • X ^ (r + j.1) := by
    simp [smul_eq_C_mul, pow_add]; ring
  rw [hpoly, map_smul, smul_eq_mul, schwarzPolyFunctional_X_pow]
  simp only [Fin.val_last, Matrix.of_apply, ↓reduceIte]
  have hsub :
      ((Matrix.of fun i k : Fin (m + 1) ↦
          momentS n a ((if i.1 = m then r else i.1) + k.1)).submatrix
        (Fin.last m).succAbove j.succAbove).det = c := by
    dsimp only [c]
    exact congrArg Matrix.det (Matrix.ext fun i k ↦ by
      simp [detOrthogPolyMatrix, Nat.ne_of_lt i.isLt])
  rw [hsub]; ring

/-- Monomial orthogonality of `detOrthogPoly n a m`: for all `r < m`,
`\mathcal{L}_n^a(X^r Q_m(X)) = 0`. -/
theorem schwarzPolyFunctional_X_pow_mul_detOrthogPoly {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (a : K) {m r : ℕ} (hrm : r < m) :
    schwarzPolyFunctional n a (X ^ r * detOrthogPoly n a m) = 0 := by
  rw [detOrthogPoly_def,
    show X ^ r * (C (schwarzHankelDet n a m)⁻¹ * (detOrthogPolyMatrix n a m).det) =
      (schwarzHankelDet n a m)⁻¹ • (X ^ r * (detOrthogPolyMatrix n a m).det) by
      rw [smul_eq_C_mul]; ring,
    map_smul, smul_eq_mul, schwarzPolyFunctional_X_pow_mul_det_detOrthogPolyMatrix]
  have hdet0 : (Matrix.of fun i j : Fin (m + 1) ↦
      momentS n a ((if i.1 = m then r else i.1) + j.1)).det = 0 := by
    refine Matrix.det_zero_of_row_eq (i := ⟨r, by omega⟩) (j := Fin.last m)
      (Fin.ext_iff.not.mpr (by simp; omega)) ?_
    ext k; simp [show r ≠ m by omega]
  rw [hdet0, mul_zero]

private lemma schwarzPolyFunctional_X_pow_self_mul_detOrthogPoly {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (a : K) (m : ℕ) :
    schwarzPolyFunctional n a (X ^ m * detOrthogPoly n a m) =
      (schwarzHankelDet n a m)⁻¹ * schwarzHankelDet n a (m + 1) := by
  rw [detOrthogPoly_def,
    show X ^ m * (C (schwarzHankelDet n a m)⁻¹ * (detOrthogPolyMatrix n a m).det) =
      (schwarzHankelDet n a m)⁻¹ • (X ^ m * (detOrthogPolyMatrix n a m).det) by
      rw [smul_eq_C_mul]; ring,
    map_smul, smul_eq_mul, schwarzPolyFunctional_X_pow_mul_det_detOrthogPolyMatrix,
    schwarzHankelDet_def]
  refine congrArg ((schwarzHankelDet n a m)⁻¹ * ·) (congrArg Matrix.det (Matrix.ext fun i j ↦ ?_))
  simp only [Matrix.of_apply, schwarzHankelMatrix_apply]; split_ifs with hi <;> simp [hi]

private lemma eq_zero_of_degree_lt_of_forall_lt_X_pow {K : Type*} [Field K] [CharZero K]
    {n : ℕ} {a : K} (m : ℕ) (hD : ∀ k ≤ m, schwarzHankelDet n a k ≠ 0)
    {R : K[X]} (hdeg : R.degree < m)
    (horth : ∀ j < m, schwarzPolyFunctional n a (X ^ j * R) = 0) :
    R = 0 := by
  induction m generalizing R with
  | zero =>
    by_contra h0; rw [degree_eq_natDegree h0] at hdeg
    exact not_lt_of_ge (WithBot.coe_le_coe.mpr (Nat.zero_le _)) hdeg
  | succ m ih =>
    let Qm := detOrthogPoly n a m
    let c := R.coeff m
    let R' := R - C c * Qm
    have hDm : schwarzHankelDet n a m ≠ 0 := hD m (Nat.le_succ m)
    have hDm1 : schwarzHankelDet n a (m + 1) ≠ 0 := hD (m + 1) le_rfl
    have hdeg_R' : R'.degree < m := by
      have hcoeff : ∀ k : ℕ, m ≤ k → R'.coeff k = 0 := by
        intro k hk
        rcases eq_or_lt_of_le hk with rfl | hgt
        · simp only [R', c, Qm, coeff_sub, coeff_C_mul]
          have hmon : (detOrthogPoly n a m).coeff m = 1 := by
            simpa [Monic, leadingCoeff, natDegree_detOrthogPoly n a m hDm] using
              monic_detOrthogPoly n a m hDm
          rw [hmon, mul_one, sub_self]
        · simp only [R', Qm, coeff_sub, coeff_C_mul,
            coeff_eq_zero_of_degree_lt
              (hdeg.trans_le (WithBot.coe_le_coe.mpr (show m + 1 ≤ k by omega))),
            coeff_eq_zero_of_natDegree_lt ((natDegree_detOrthogPoly n a m hDm).trans_lt hgt),
            mul_zero, sub_zero]
      by_cases h0 : R' = 0
      · simp [h0]
      · rw [degree_eq_natDegree h0]
        exact WithBot.coe_lt_coe.mpr (lt_of_not_ge fun hge ↦
          leadingCoeff_ne_zero.mpr h0 (hcoeff _ hge))
    have horth_R' : ∀ j < m, schwarzPolyFunctional n a (X ^ j * R') = 0 := by
      intro j hj
      rw [show X ^ j * R' = X ^ j * R - c • (X ^ j * Qm) by dsimp [R']; rw [smul_eq_C_mul]; ring,
        map_sub, map_smul, smul_eq_mul, horth j (by omega),
        schwarzPolyFunctional_X_pow_mul_detOrthogPoly n a hj, mul_zero, sub_zero]
    have hR_eq : R = C c * Qm := sub_eq_zero.mp (ih (fun k hk ↦ hD k (by omega)) hdeg_R' horth_R')
    have hm_orth := horth m (Nat.lt_succ_self m)
    rw [hR_eq, show X ^ m * (C c * Qm) = c • (X ^ m * Qm) by rw [smul_eq_C_mul]; ring,
      map_smul, smul_eq_mul, schwarzPolyFunctional_X_pow_self_mul_detOrthogPoly] at hm_orth
    have hc0 : c = 0 := (mul_eq_zero.mp hm_orth).resolve_right
      (mul_ne_zero (inv_ne_zero hDm) hDm1)
    rw [hR_eq, hc0, map_zero, zero_mul]

/-- **Three-term recurrence for `detOrthogPoly` (`\eqref{three-term.rec.rel.ortopoly.Q}`,
`\eqref{orthogonal.polynomials2}`, line 1274)**: for `1 ≤ m`, `m + 1 ≤ n`, and `a ≠ 0`,
`Q_{m+1}(X) = X Q_m(X) + b_m Q_{m-1}(X)`. -/
theorem detOrthogPoly_threeTerm {K : Type*} [Field K] [CharZero K]
    {n m : ℕ} (hm : 1 ≤ m) (hmn : m + 1 ≤ n) {a : K} (ha : a ≠ 0) :
    detOrthogPoly n a (m + 1) =
      X * detOrthogPoly n a m + C (aPotentParam a n m) * detOrthogPoly n a (m - 1) := by
  let Q := detOrthogPoly n a
  let L := schwarzPolyFunctional n a
  let b := aPotentParam a n m
  let R_poly : K[X] := Q (m + 1) - X * Q m - C b * Q (m - 1)
  have hD_all : ∀ k ≤ m, schwarzHankelDet n a k ≠ 0 := fun k hk ↦ by
    cases k with
    | zero => simp
    | succ k' => exact schwarzHankelDet_ne_zero (Nat.succ_pos k') (by omega) ha
  have hDm1 : schwarzHankelDet n a (m + 1) ≠ 0 := schwarzHankelDet_ne_zero (by omega) hmn ha
  have hDm : schwarzHankelDet n a m ≠ 0 := hD_all m le_rfl
  have hDm_pred : schwarzHankelDet n a (m - 1) ≠ 0 := hD_all (m - 1) (by omega)
  have hdeg_R : R_poly.degree < m := by
    have hcoeff_ge : ∀ k : ℕ, m ≤ k → R_poly.coeff k = 0 := by
      intro k hk
      rcases eq_or_lt_of_le hk with rfl | hgt
      · simp only [R_poly, coeff_sub, coeff_C_mul]
        have hXm : (X * Q m).coeff m = (Q m).coeff (m - 1) := by
          have h := coeff_X_mul (Q m) (m - 1); rwa [Nat.sub_add_cancel hm] at h
        rw [hXm, show (Q (m + 1)).coeff m = -a * (n : K) by
            simpa using coeff_detOrthogPoly_sub_one_eq_neg_mul (by omega : 1 ≤ m + 1) hmn ha,
          coeff_detOrthogPoly_sub_one_eq_neg_mul hm (by omega) ha,
          coeff_eq_zero_of_natDegree_lt
            ((natDegree_detOrthogPoly n a (m - 1) hDm_pred).trans_lt (by omega))]
        ring
      · rcases eq_or_lt_of_le (show m + 1 ≤ k by omega) with rfl | hgt2
        · simp only [R_poly, coeff_sub, coeff_C_mul, coeff_X_mul]
          have hc1 : (Q (m + 1)).coeff (m + 1) = 1 := by
            simpa [Monic, leadingCoeff, natDegree_detOrthogPoly n a (m + 1) hDm1] using
              monic_detOrthogPoly n a (m + 1) hDm1
          have hc2 : (Q m).coeff m = 1 := by
            simpa [Monic, leadingCoeff, natDegree_detOrthogPoly n a m hDm] using
              monic_detOrthogPoly n a m hDm
          rw [hc1, hc2, coeff_eq_zero_of_natDegree_lt
            ((natDegree_detOrthogPoly n a (m - 1) hDm_pred).trans_lt (by omega))]
          ring
        · simp only [R_poly, coeff_sub, coeff_C_mul]
          have hXk : (X * Q m).coeff k = (Q m).coeff (k - 1) := by
            have h := coeff_X_mul (Q m) (k - 1)
            rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)] at h
          rw [hXk,
            coeff_eq_zero_of_natDegree_lt
              ((natDegree_detOrthogPoly n a (m + 1) hDm1).trans_lt hgt2),
            coeff_eq_zero_of_natDegree_lt ((natDegree_detOrthogPoly n a m hDm).trans_lt (by omega)),
            coeff_eq_zero_of_natDegree_lt
              ((natDegree_detOrthogPoly n a (m - 1) hDm_pred).trans_lt (by omega))]
          ring
    by_cases hR0 : R_poly = 0
    · simp [hR0]
    · rw [degree_eq_natDegree hR0]
      exact WithBot.coe_lt_coe.mpr (lt_of_not_ge fun hge ↦
        leadingCoeff_ne_zero.mpr hR0 (hcoeff_ge _ hge))
  have horth_R : ∀ j < m, L (X ^ j * R_poly) = 0 := by
    intro j hj
    rw [show X ^ j * R_poly = X ^ j * Q (m + 1) - X ^ (j + 1) * Q m - b • (X ^ j * Q (m - 1)) by
        dsimp [R_poly]; rw [smul_eq_C_mul, pow_succ]; ring,
      map_sub, map_sub, map_smul, smul_eq_mul,
      schwarzPolyFunctional_X_pow_mul_detOrthogPoly n a (by omega : j < m + 1), zero_sub]
    rcases lt_or_eq_of_le (show j ≤ m - 1 by omega) with hj_lt | rfl
    · rw [schwarzPolyFunctional_X_pow_mul_detOrthogPoly n a (by omega : j + 1 < m),
        schwarzPolyFunctional_X_pow_mul_detOrthogPoly n a (by omega : j < m - 1)]; ring
    · rw [Nat.sub_add_cancel hm, schwarzPolyFunctional_X_pow_self_mul_detOrthogPoly n a m,
        schwarzPolyFunctional_X_pow_self_mul_detOrthogPoly n a (m - 1)]
      have hb_eq : b = a ^ 2 * ((n : K) ^ 2 - (m : K) ^ 2) / (4 * (m : K) ^ 2 - 1) := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
        exact aPotentParam_succ a n k
      rw [hb_eq, ← schwarzHankelDet_b_k hm (by omega : m < n) ha]
      field_simp [hDm, hDm_pred]; rw [show m - 1 + 1 = m by omega]; ring
  have hR_zero : R_poly = 0 := eq_zero_of_degree_lt_of_forall_lt_X_pow m hD_all hdeg_R horth_R
  dsimp only [R_poly, Q, b] at hR_zero
  linear_combination hR_zero

/-- **Coincidence of determinantal and recurrence polynomials (`Q_m = P_m`, line 1279)**:
for all `m ≤ n` and `a ≠ 0`, `detOrthogPoly n a m = schwarzRecPoly (aPotentParam a n) m`. -/
theorem detOrthogPoly_eq_schwarzRecPoly {K : Type*} [Field K] [CharZero K]
    {n m : ℕ} (hmn : m ≤ n) {a : K} (ha : a ≠ 0) :
    detOrthogPoly n a m = schwarzRecPoly (aPotentParam a n) m := by
  induction m using Nat.twoStepInduction with
  | zero => rw [detOrthogPoly_zero, schwarzRecPoly_zero]
  | one =>
    rw [schwarzRecPoly_one, aPotentParam_zero]
    have hD1 : schwarzHankelDet n a 1 ≠ 0 := schwarzHankelDet_ne_zero le_rfl hmn ha
    have hc1 : (detOrthogPoly n a 1).coeff 1 = 1 := by
      simpa [Monic, leadingCoeff, natDegree_detOrthogPoly n a 1 hD1] using
        monic_detOrthogPoly n a 1 hD1
    have hc0 : (detOrthogPoly n a 1).coeff 0 = -a * (n : K) := by
      simpa using coeff_detOrthogPoly_sub_one_eq_neg_mul le_rfl hmn ha
    ext k
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [hc0]
    · rcases eq_or_ne k 1 with rfl | hk1
      · simp [hc1]
      · have h1 : (detOrthogPoly n a 1).coeff k = 0 :=
          coeff_eq_zero_of_natDegree_lt ((natDegree_detOrthogPoly n a 1 hD1).trans_lt (by omega))
        simp [h1, coeff_X_of_ne_one hk1, coeff_C_of_ne_zero hk0]
  | more k ih0 ih1 =>
    rw [detOrthogPoly_threeTerm (by omega : 1 ≤ k + 1) hmn ha, schwarzRecPoly_add_two,
      Nat.add_sub_cancel, ih1 (by omega), ih0 (by omega)]

/-- **Orthogonality of `{P_k}_{k=0}^{n-1}` w.r.t. `\mathcal{L}_n^a` (`\eqref{orthogonality}`,
line 1113)**: `schwarzRecPoly (aPotentParam a n)` is an orthogonal prefix of length `n` for
`schwarzPolyFunctional n a`. -/
theorem isOrthogonalPrefix_schwarzRecPoly {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (a : K) :
    Polynomial.IsOrthogonalPrefix (schwarzPolyFunctional n a)
      (schwarzRecPoly (aPotentParam a n)) n := by
  refine ⟨fun i _ ↦ ⟨natDegree_schwarzRecPoly _ i, (monic_schwarzRecPoly _ i).ne_zero⟩, ?_⟩
  intro i hi j hj hij
  by_cases ha : a = 0
  · subst ha
    have hL0 : schwarzPolyFunctional n (0 : K) = 0 :=
      LinearMap.ext (schwarzPolyFunctional_zero_middle n)
    simp [hL0]
  · have horth_gt : ∀ {p q : ℕ}, q < p → p < n →
        schwarzPolyFunctional n a
          (schwarzRecPoly (aPotentParam a n) p * schwarzRecPoly (aPotentParam a n) q) = 0 := by
      intro p q hqp hpn
      rw [← detOrthogPoly_eq_schwarzRecPoly hpn.le ha]
      refine Polynomial.apply_mul_eq_zero_of_forall_lt_X_pow
        (fun r hr ↦ schwarzPolyFunctional_X_pow_mul_detOrthogPoly n a hr) ?_
      rw [degree_eq_natDegree (monic_schwarzRecPoly _ q).ne_zero, natDegree_schwarzRecPoly]
      exact WithBot.coe_lt_coe.mpr hqp
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · rw [mul_comm]; exact horth_gt hlt hj
    · exact horth_gt hgt hi

/-- Pairwise orthogonality (`\eqref{orthogonality}`, line 1113): for `m < n`, `k < n`, and
`m ≠ k`, `\mathcal{L}_n^a(P_m P_k) = 0`. -/
theorem schwarzPolyFunctional_schwarzRecPoly_mul_eq_zero {K : Type*} [Field K] [CharZero K]
    {n m k : ℕ} (hm : m < n) (hk : k < n) (hmk : m ≠ k) (a : K) :
    schwarzPolyFunctional n a
      (schwarzRecPoly (aPotentParam a n) m * schwarzRecPoly (aPotentParam a n) k) = 0 :=
  (isOrthogonalPrefix_schwarzRecPoly n a).2 m hm k hk hmk

/-- **Squared norm formula `C_m = \mathcal{L}_n^a(P_m^2)` (product form, line 1287)**:
for `m < n`,
`\mathcal{L}_n^a(P_m^2) = (-1)^{m+1} a^{2m+1} n \prod_{k=1}^m (n^2 - k^2) / (4 k^2 - 1)`. -/
theorem schwarzPolyFunctional_schwarzRecPoly_sq {K : Type*} [Field K] [CharZero K]
    {n m : ℕ} (hm : m < n) (a : K) :
    schwarzPolyFunctional n a (schwarzRecPoly (aPotentParam a n) m ^ 2) =
      (-1 : K) ^ (m + 1) * a ^ (2 * m + 1) * (n : K) *
        ∏ k ∈ Icc 1 m, (((n : K) ^ 2 - (k : K) ^ 2) / (4 * (k : K) ^ 2 - 1)) := by
  by_cases ha : a = 0
  · subst ha
    rw [schwarzPolyFunctional_zero_middle, zero_pow (by omega), mul_zero, zero_mul, zero_mul]
  · obtain ⟨P, hP⟩ : ∃ P : ℕ → K[X], P = schwarzRecPoly (aPotentParam a n) := ⟨_, rfl⟩
    obtain ⟨L, hL⟩ : ∃ L : K[X] →ₗ[K] K, L = schwarzPolyFunctional n a := ⟨_, rfl⟩
    rw [← hP, ← hL]
    have hdeg_P : ∀ j : ℕ, (P j).degree = (j : WithBot ℕ) := fun j ↦ by
      rw [hP, degree_eq_natDegree (monic_schwarzRecPoly _ j).ne_zero, natDegree_schwarzRecPoly]
    have horth_lt : ∀ k ≤ n, ∀ {q : K[X]}, q.degree < k → L (P k * q) = 0 := by
      intro k hk q hq
      rw [hL, hP, ← detOrthogPoly_eq_schwarzRecPoly hk ha]
      exact Polynomial.apply_mul_eq_zero_of_forall_lt_X_pow
        (fun j hj ↦ schwarzPolyFunctional_X_pow_mul_detOrthogPoly n a hj) hq
    have hdeg_C_mul : ∀ (c : K) (q : K[X]), (C c * q).degree ≤ q.degree := fun c q ↦ by
      calc (C c * q).degree ≤ (C c).degree + q.degree := degree_mul_le (C c) q
        _ ≤ 0 + q.degree := add_le_add_left degree_C_le q.degree
        _ = q.degree := zero_add q.degree
    have hstep : ∀ k : ℕ, k + 1 < n →
        L (P (k + 1) ^ 2) = -(aPotentParam a n (k + 1)) * L (P k ^ 2) := by
      intro k hk1
      have hXP : X * P k = P (k + 1) -
          (if k = 0 then C (aPotentParam a n 0) * P 0 else C (aPotentParam a n k) * P (k - 1)) := by
        rw [hP]
        cases k with
        | zero => simp only [zero_add, ↓reduceIte, schwarzRecPoly_one, schwarzRecPoly_zero]; ring
        | succ k' =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, schwarzRecPoly_add_two, Nat.add_sub_cancel]; ring
      have hq_deg :
          (if k = 0 then C (aPotentParam a n 0) * P 0
            else C (aPotentParam a n k) * P (k - 1)).degree < (k + 1 : ℕ) := by
        split_ifs with hk0
        · subst hk0; refine (hdeg_C_mul _ _).trans_lt ?_
          rw [hdeg_P 0]; exact WithBot.coe_lt_coe.mpr Nat.zero_lt_one
        · refine (hdeg_C_mul _ _).trans_lt ?_
          rw [hdeg_P (k - 1)]; exact WithBot.coe_lt_coe.mpr (show k - 1 < k + 1 by omega)
      have hpair : L (P (k + 1) * (X * P k)) = L (P (k + 1) ^ 2) := by
        rw [hXP, mul_sub, map_sub, horth_lt (k + 1) hk1.le hq_deg, sub_zero, ← sq]
      have horth_k2 : L (P (k + 2) * P k) = 0 := by
        refine horth_lt (k + 2) (by omega) ?_
        rw [hdeg_P k]; exact WithBot.coe_lt_coe.mpr (show k < k + 2 by omega)
      have horth0 : L (P (k + 2) * P k) =
          L ((X * P (k + 1) + C (aPotentParam a n (k + 1)) * P k) * P k) := by
        rw [hP, schwarzRecPoly_add_two]
      rw [horth_k2, add_mul, map_add,
        show X * P (k + 1) * P k = P (k + 1) * (X * P k) by ring,
        show C (aPotentParam a n (k + 1)) * P k * P k =
          aPotentParam a n (k + 1) • (P k ^ 2) by rw [smul_eq_C_mul, sq]; ring,
        map_smul, smul_eq_mul, hpair] at horth0
      linear_combination -horth0
    induction m with
    | zero =>
      rw [hP, hL]
      simp only [schwarzRecPoly_zero, one_pow, zero_add, pow_one, mul_zero,
        Icc_eq_empty_of_lt Nat.zero_lt_one, prod_empty, mul_one]
      rw [show (1 : K[X]) = X ^ 0 by simp, schwarzPolyFunctional_X_pow, momentS_eq_sum_alphaCoeff,
        show min n (0 + 1) = 1 by omega, Icc_self, sum_singleton,
        alphaCoeff_eq_of_mem a le_rfl hm]
      simp
    | succ k ih =>
      have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hstep k hm, ih (by omega), aPotentParam_succ, hIcc, prod_insert (by simp),
        pow_succ (-1 : K) (k + 1), show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add a]
      ring

private lemma nat_prod_sq_sub_eq_choose_mul_factorial {n m : ℕ} (hm : m < n) :
    n * ∏ k ∈ Icc 1 m, (n ^ 2 - k ^ 2) =
      (n + m).choose (2 * m + 1) * (2 * m + 1).factorial := by
  have hdesc : n * ∏ k ∈ Icc 1 m, (n ^ 2 - k ^ 2) = (n + m).descFactorial (2 * m + 1) := by
    induction m with
    | zero => simp
    | succ k ih =>
      have hk : k < n := by omega
      have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      have hsq : n ^ 2 - (k + 1) ^ 2 = (n + k + 1) * (n - (k + 1)) := by
        zify [show k + 1 ≤ n by omega, show (k + 1) ^ 2 ≤ n ^ 2 by nlinarith]; ring
      conv_rhs =>
        rw [show n + (k + 1) = (n + k) + 1 by omega,
          show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega,
          Nat.descFactorial_succ, show n + k + 1 - (2 * k + 2) = n - (k + 1) by omega,
          show 2 * k + 2 = (2 * k + 1) + 1 by omega, Nat.succ_descFactorial_succ]
      rw [hIcc, prod_insert (by simp), mul_comm ((n ^ 2 - (k + 1) ^ 2)), ← mul_assoc, ih hk, hsq]
      ring
  rw [hdesc, Nat.descFactorial_eq_factorial_mul_choose, mul_comm]

private lemma nat_prod_four_sq_sub_one_mul_sq_eq {m : ℕ} :
    (∏ k ∈ Icc 1 m, (4 * k ^ 2 - 1)) * (2 ^ m * m.factorial) ^ 2 =
      (2 * m + 1).factorial * (2 * m).factorial := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have h4 : 4 * (k + 1) ^ 2 - 1 = (2 * k + 1) * (2 * k + 3) := by
      have hge : 1 ≤ (k + 1) ^ 2 := Nat.one_le_pow 2 (k + 1) (Nat.succ_pos k)
      zify [show 1 ≤ 4 * (k + 1) ^ 2 by omega]; ring
    have hfac1 : (2 * (k + 1) + 1).factorial =
        (2 * k + 3) * (2 * k + 2) * (2 * k + 1).factorial := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, Nat.factorial_succ,
        show 2 * k + 2 = (2 * k + 1) + 1 by omega, Nat.factorial_succ]; ring
    have hfac2 : (2 * (k + 1)).factorial =
        (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]; ring
    rw [hIcc, prod_insert (by simp), pow_succ 2 k, Nat.factorial_succ k, h4, hfac1, hfac2]
    calc (((2 * k + 1) * (2 * k + 3)) * ∏ i ∈ Icc 1 k, (4 * i ^ 2 - 1)) *
            (2 ^ k * 2 * ((k + 1) * k.factorial)) ^ 2
        = ((∏ i ∈ Icc 1 k, (4 * i ^ 2 - 1)) * (2 ^ k * k.factorial) ^ 2) *
            ((2 * k + 3) * (2 * k + 2) * ((2 * k + 2) * (2 * k + 1))) := by ring
      _ = ((2 * k + 1).factorial * (2 * k).factorial) *
            ((2 * k + 3) * (2 * k + 2) * ((2 * k + 2) * (2 * k + 1))) := by rw [ih]
      _ = _ := by ring

/-- **Squared norm formula `C_m` (binomial and double-factorial form, line 1288)**:
for `m < n`,
`\mathcal{L}_n^a(P_m^2) = (-1)^{m+1} a^{2m+1} \binom{n+m}{2m+1} \frac{(2^m m!)^2}{(2m)!}`. -/
theorem schwarzPolyFunctional_schwarzRecPoly_sq_eq_choose {K : Type*} [Field K] [CharZero K]
    {n m : ℕ} (hm : m < n) (a : K) :
    schwarzPolyFunctional n a (schwarzRecPoly (aPotentParam a n) m ^ 2) =
      (-1 : K) ^ (m + 1) * a ^ (2 * m + 1) *
        (((n + m).choose (2 * m + 1) : K) *
          (((2 : K) ^ m * (m.factorial : K)) ^ 2 / ((2 * m).factorial : K))) := by
  rw [schwarzPolyFunctional_schwarzRecPoly_sq hm a, prod_div_distrib]
  have hnum : (n : K) * ∏ k ∈ Icc 1 m, ((n : K) ^ 2 - (k : K) ^ 2) =
      ((n + m).choose (2 * m + 1) : K) * ((2 * m + 1).factorial : K) := by
    have hnat := congrArg (Nat.cast : ℕ → K) (nat_prod_sq_sub_eq_choose_mul_factorial hm)
    push_cast at hnat
    have hcast : ∀ k ∈ Icc 1 m, ((n : K) ^ 2 - (k : K) ^ 2) = ((n ^ 2 - k ^ 2 : ℕ) : K) := by
      intro k hk
      rw [Nat.cast_sub (Nat.pow_le_pow_left (le_trans (mem_Icc.mp hk).2 hm.le) 2),
        Nat.cast_pow, Nat.cast_pow]
    rw [Finset.prod_congr rfl hcast]; exact hnat
  have hden : (∏ k ∈ Icc 1 m, (4 * (k : K) ^ 2 - 1)) * ((2 : K) ^ m * (m.factorial : K)) ^ 2 =
      ((2 * m + 1).factorial : K) * ((2 * m).factorial : K) := by
    have hnat := congrArg (Nat.cast : ℕ → K) (nat_prod_four_sq_sub_one_mul_sq_eq (m := m))
    push_cast at hnat
    have hcast : ∀ k ∈ Icc 1 m, (4 * (k : K) ^ 2 - 1) = ((4 * k ^ 2 - 1 : ℕ) : K) := by
      intro k hk; have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
      rw [Nat.cast_sub (by nlinarith), Nat.cast_mul, Nat.cast_pow]; norm_num
    rw [Finset.prod_congr rfl hcast]; exact hnat
  have hden_ne : (∏ k ∈ Icc 1 m, (4 * (k : K) ^ 2 - 1)) ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun k hk ↦ ?_; have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    rw [show 4 * (k : K) ^ 2 - 1 = (((2 * k - 1) * (2 * k + 1) : ℕ) : K) by
      rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring]
    exact Nat.cast_ne_zero.mpr (Nat.mul_pos (by omega) (by omega)).ne'
  rw [mul_assoc ((-1 : K) ^ (m + 1) * a ^ (2 * m + 1)), ← mul_div_assoc, hnum]
  congr 1
  rw [← mul_div_assoc, div_eq_div_iff hden_ne (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
  calc ((n + m).choose (2 * m + 1) : K) * ((2 * m + 1).factorial : K) * ((2 * m).factorial : K)
      = ((n + m).choose (2 * m + 1) : K) *
          (((2 * m + 1).factorial : K) * ((2 * m).factorial : K)) := by ring
    _ = ((n + m).choose (2 * m + 1) : K) *
          ((∏ k ∈ Icc 1 m, (4 * (k : K) ^ 2 - 1)) * ((2 : K) ^ m * (m.factorial : K)) ^ 2) := by
        rw [← hden]
    _ = _ := by ring

private lemma real_gamma_one_half : Real.Gamma (1 / 2) = Real.sqrt Real.pi := by
  have hgam_nn : 0 ≤ Real.Gamma (1 / 2) := Real.Gamma_nonneg_of_nonneg (by norm_num)
  refine (sq_eq_sq₀ hgam_nn (Real.sqrt_nonneg _)).mp ?_
  rw [Real.sq_sqrt Real.pi_pos.le]
  let I : ℝ := ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ 2)
  have hI_eq : Real.Gamma (1 / 2) = 2 * I := by
    rw [Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 1 / 2),
      ← MeasureTheory.integral_comp_rpow_Ioi_of_pos (by norm_num : (0 : ℝ) < 2),
      ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    rw [smul_eq_mul, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, ← Real.rpow_natCast x 2,
      ← Real.rpow_mul hx.le]
    have hpow : x * x ^ ((2 : ℝ) * (1 / 2 - 1)) = 1 := by
      calc x * x ^ ((2 : ℝ) * (1 / 2 - 1)) = x ^ (1 : ℝ) * x ^ (-1 : ℝ) := by
            rw [Real.rpow_one]; norm_num
        _ = x ^ ((1 : ℝ) + (-1 : ℝ)) := (Real.rpow_add hx 1 (-1)).symm
        _ = 1 := by rw [show (1 : ℝ) + (-1 : ℝ) = 0 by norm_num, Real.rpow_zero]
    rw [Nat.cast_ofNat]
    linear_combination (2 * Real.exp (-x ^ (2 : ℝ))) * hpow
  have hint_sq : MeasureTheory.IntegrableOn (fun x : ℝ ↦ Real.exp (-x ^ 2)) (Set.Ioi 0) := by
    refine ((integrableOn_exp_neg_Ioi 0).const_mul (Real.exp 1)).mono'
      (by fun_prop) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hI_nn : 0 ≤ I :=
    MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun x _ ↦ (Real.exp_pos _).le
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))
  have hI_ofReal :
      ENNReal.ofReal I = MeasureTheory.lintegral μ (fun x ↦ ENNReal.ofReal (Real.exp (-x ^ 2))) :=
    MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_sq
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
  have hinner_eq : ∀ x : ℝ, 0 < x →
      MeasureTheory.lintegral μ (fun y ↦ ENNReal.ofReal (Real.exp (-(x ^ 2 + y ^ 2)))) =
        MeasureTheory.lintegral μ
          (fun t ↦ ENNReal.ofReal (x * Real.exp (-(1 + t ^ 2) * x ^ 2))) := by
    intro x hx
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
      (fun y : ℝ ↦ Real.exp (-(x ^ 2 + y ^ 2))) 0 hx
    rw [mul_zero, smul_eq_mul] at hcomp
    have hcomp' :
        (∫ y in Set.Ioi (0 : ℝ), Real.exp (-(x ^ 2 + y ^ 2))) =
          x * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(x ^ 2 + (x * t) ^ 2)) := by
      rw [hcomp]; field_simp [hx.ne']
    have hint_y : MeasureTheory.IntegrableOn
        (fun y : ℝ ↦ Real.exp (-(x ^ 2 + y ^ 2))) (Set.Ioi 0) := by
      have heq : (fun y : ℝ ↦ Real.exp (-(x ^ 2 + y ^ 2))) =
          fun y : ℝ ↦ Real.exp (-x ^ 2) * Real.exp (-y ^ 2) := by
        ext y; rw [← Real.exp_add]; congr 1; ring
      rw [heq]; exact hint_sq.const_mul _
    have hint_t : MeasureTheory.IntegrableOn
        (fun t : ℝ ↦ x * Real.exp (-(1 + t ^ 2) * x ^ 2)) (Set.Ioi 0) := by
      have hint_xt : MeasureTheory.IntegrableOn
          (fun t : ℝ ↦ Real.exp (-(x ^ 2 + (x * t) ^ 2))) (Set.Ioi 0) := by
        have hiff := MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
          (fun y : ℝ ↦ Real.exp (-(x ^ 2 + y ^ 2))) 0 hx
        rw [mul_zero] at hiff; exact hiff.mpr hint_y
      refine (MeasureTheory.Integrable.const_mul hint_xt x).congr
        (Filter.Eventually.of_forall fun t ↦ ?_)
      dsimp only; congr 2; ring
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_y
        (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le),
      ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_t
        (Filter.Eventually.of_forall fun _ ↦ mul_nonneg hx.le (Real.exp_pos _).le),
      hcomp', ← MeasureTheory.integral_const_mul]
    congr 1
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    congr 2; ring
  have htonelli : ENNReal.ofReal (I ^ 2) = ENNReal.ofReal (Real.pi / 4) := by
    calc ENNReal.ofReal (I ^ 2) = ENNReal.ofReal I * ENNReal.ofReal I := by
          rw [sq, ENNReal.ofReal_mul hI_nn]
      _ = MeasureTheory.lintegral μ (fun x ↦
            ENNReal.ofReal (Real.exp (-x ^ 2)) *
              MeasureTheory.lintegral μ (fun y ↦ ENNReal.ofReal (Real.exp (-y ^ 2)))) := by
          rw [hI_ofReal, MeasureTheory.lintegral_mul_const _ (by fun_prop)]
      _ = MeasureTheory.lintegral μ (fun x ↦
            MeasureTheory.lintegral μ (fun y ↦ ENNReal.ofReal (Real.exp (-(x ^ 2 + y ^ 2))))) := by
          refine MeasureTheory.lintegral_congr fun x ↦ ?_
          rw [← MeasureTheory.lintegral_const_mul _ (by fun_prop)]
          refine MeasureTheory.lintegral_congr fun y ↦ ?_
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
      _ = MeasureTheory.lintegral μ (fun x ↦
            MeasureTheory.lintegral μ (fun t ↦
              ENNReal.ofReal (x * Real.exp (-(1 + t ^ 2) * x ^ 2)))) := by
          refine MeasureTheory.lintegral_congr_ae ?_
          filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
          exact hinner_eq x hx
      _ = MeasureTheory.lintegral μ (fun t ↦
            MeasureTheory.lintegral μ (fun x ↦
              ENNReal.ofReal (x * Real.exp (-(1 + t ^ 2) * x ^ 2)))) :=
          MeasureTheory.lintegral_lintegral_swap (by fun_prop)
      _ = MeasureTheory.lintegral μ (fun t ↦ ENNReal.ofReal ((2 * (1 + t ^ 2))⁻¹)) := by
          refine MeasureTheory.lintegral_congr fun t ↦ ?_
          have hc : 0 < 1 + t ^ 2 := by positivity
          have hsub := MeasureTheory.integral_comp_rpow_Ioi_of_pos (by norm_num : (0 : ℝ) < 2)
            (g := fun u : ℝ ↦ Real.exp (-((1 + t ^ 2) * u)))
          have hmul_u := MeasureTheory.integral_comp_mul_left_Ioi
            (fun u : ℝ ↦ Real.exp (-u)) 0 hc
          rw [mul_zero, smul_eq_mul, integral_exp_neg_Ioi_zero, mul_one] at hmul_u
          have hint_x : MeasureTheory.IntegrableOn
              (fun x : ℝ ↦ x * Real.exp (-(1 + t ^ 2) * x ^ 2)) (Set.Ioi 0) := by
            have hiff := MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
              (fun u : ℝ ↦ Real.exp (-u)) 0 hc
            rw [mul_zero] at hiff
            have hint_u2 := (MeasureTheory.integrableOn_Ioi_comp_rpow_iff'
              (fun u : ℝ ↦ Real.exp (-((1 + t ^ 2) * u))) (by norm_num : (2 : ℝ) ≠ 0)).mpr
              (hiff.mpr (integrableOn_exp_neg_Ioi 0))
            refine hint_u2.congr ?_
            filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
            rw [smul_eq_mul, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two,
              neg_mul]
          have hae_x : ∀ᵐ x ∂μ, 0 ≤ x * Real.exp (-(1 + t ^ 2) * x ^ 2) := by
            filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
            exact mul_nonneg hx.le (Real.exp_pos _).le
          rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_x hae_x]
          congr 1
          have hval : ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-(1 + t ^ 2) * x ^ 2) =
              (2 : ℝ)⁻¹ * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-((1 + t ^ 2) * u)) := by
            rw [← hsub, ← MeasureTheory.integral_const_mul]
            refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
            rw [smul_eq_mul, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two,
              neg_mul]
            field_simp
          rw [hval, hmul_u]
          field_simp [hc.ne']
      _ = ENNReal.ofReal (Real.pi / 4) := by
          have hint_inv :
              MeasureTheory.IntegrableOn (fun t : ℝ ↦ (2 * (1 + t ^ 2))⁻¹) (Set.Ioi 0) :=
            (integrable_inv_one_add_sq.integrableOn.const_mul (2 : ℝ)⁻¹).congr
              (Filter.Eventually.of_forall fun t ↦ by dsimp only; field_simp)
          rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_inv
              (Filter.Eventually.of_forall fun t ↦ by positivity)]
          congr 1
          have heq : (∫ t in Set.Ioi (0 : ℝ), (2 * (1 + t ^ 2))⁻¹) =
              (2 : ℝ)⁻¹ * ∫ t in Set.Ioi (0 : ℝ), (1 + t ^ 2)⁻¹ := by
            rw [← MeasureTheory.integral_const_mul]
            exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by field_simp
          rw [heq, integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero]; ring
  rw [hI_eq, show (2 * I) ^ 2 = 4 * I ^ 2 by ring,
    (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg I) (by positivity)).mp htonelli]
  ring

private lemma real_gamma_nat_add_half (m : ℕ) :
    Real.Gamma ((m : ℝ) + 1 / 2) =
      (((2 * m).factorial : ℝ) / ((4 : ℝ) ^ m * (m.factorial : ℝ))) * Real.sqrt Real.pi := by
  induction m with
  | zero => simpa using real_gamma_one_half
  | succ m ih =>
    rw [Nat.cast_add, Nat.cast_one, add_right_comm, Real.Gamma_add_one (by positivity), ih]
    have hfac1 : ((2 * (m + 1)).factorial : ℝ) =
        (2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 1) * ((2 * m).factorial : ℝ) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hfac2 : ((m + 1).factorial : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
    rw [hfac1, hfac2, pow_succ]
    field_simp [(pow_ne_zero m (by norm_num) : (4 : ℝ) ^ m ≠ 0),
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m) : (m.factorial : ℝ) ≠ 0),
      (by positivity : (m : ℝ) + 1 ≠ 0)]; ring

/-- **Squared norm formula `C_m` in terms of `Real.Gamma` (`\eqref{norm.2}`, lines 1299–1301)**:
over `ℝ`, for `m < n`,
`\mathcal{L}_n^a(P_m^2) = (-1)^{m+1} a^{2m+1} \sqrt{\pi} \binom{n+m}{2m+1}`
`  * \Gamma(m+1) / \Gamma(m+1/2)`. -/
theorem schwarzPolyFunctional_schwarzRecPoly_sq_eq_gamma {n m : ℕ} (hm : m < n) (a : ℝ) :
    schwarzPolyFunctional n a (schwarzRecPoly (aPotentParam a n) m ^ 2) =
      (-1 : ℝ) ^ (m + 1) * a ^ (2 * m + 1) * Real.sqrt Real.pi *
        ((n + m).choose (2 * m + 1) : ℝ) *
        (Real.Gamma ((m : ℝ) + 1) / Real.Gamma ((m : ℝ) + 1 / 2)) := by
  rw [schwarzPolyFunctional_schwarzRecPoly_sq_eq_choose hm a, Real.Gamma_nat_eq_factorial,
    real_gamma_nat_add_half,
    show (4 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 2 by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm 2 m, pow_mul]]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne',
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * m)) : ((2 * m).factorial : ℝ) ≠ 0),
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m) : (m.factorial : ℝ) ≠ 0),
    (pow_ne_zero m (by norm_num) : (4 : ℝ) ^ m ≠ 0)]

/-- **Top squared norm `C_{n-1}` (line 1307)**: for `1 ≤ n` and `a : ℝ`,
`\mathcal{L}_n^a(P_{n-1}^2) = (-1)^n a^{2n-1} \sqrt{\pi} \frac{\Gamma(n)}{\Gamma(n - 1/2)}`. -/
theorem schwarzPolyFunctional_schwarzRecPoly_top_sq_eq_gamma {n : ℕ} (hn : 1 ≤ n) (a : ℝ) :
    schwarzPolyFunctional n a (schwarzRecPoly (aPotentParam a n) (n - 1) ^ 2) =
      (-1 : ℝ) ^ n * a ^ (2 * n - 1) * Real.sqrt Real.pi *
        (Real.Gamma (n : ℝ) / Real.Gamma ((n : ℝ) - 1 / 2)) := by
  rw [schwarzPolyFunctional_schwarzRecPoly_sq_eq_gamma (by omega : n - 1 < n) a]
  have hchoose : (n + (n - 1)).choose (2 * (n - 1) + 1) = 1 := by
    rw [show n + (n - 1) = 2 * (n - 1) + 1 by omega, Nat.choose_self]
  have h1 : (n - 1) + 1 = n := Nat.sub_add_cancel hn
  have h2 : 2 * (n - 1) + 1 = 2 * n - 1 := by omega
  have h3 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast h1
  have h4 : ((n - 1 : ℕ) : ℝ) + 1 / 2 = (n : ℝ) - 1 / 2 := by
    rw [Nat.cast_sub hn]; push_cast; ring
  rw [hchoose, Nat.cast_one, mul_one, h1, h2, h3, h4]

end OrthogonalPolynomials

/-! ### 2. Distributional weight `w_a` and inverse Fourier transform -/

section DistributionalWeight

private lemma iterate_derivative_sum {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (f : ι → R[X]) (k : ℕ) :
    derivative^[k] (∑ i ∈ s, f i) = ∑ i ∈ s, derivative^[k] (f i) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply, derivative_sum, ih]

private lemma iterate_derivative_C_mul' {R : Type*} [CommRing R] (k : ℕ) (c : R) (f : R[X]) :
    derivative^[k] (C c * f) = C c * derivative^[k] f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply, derivative_C_mul, ih]

private lemma iterate_derivative_X_pow' {R : Type*} [CommRing R] (m r : ℕ) :
    derivative^[r] (X ^ m : R[X]) =
      if r ≤ m then C (m.descFactorial r : R) * X ^ (m - r) else 0 := by
  induction r generalizing m with
  | zero => simp
  | succ r ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [Function.iterate_succ_apply, derivative_X_pow, Nat.add_sub_cancel,
        iterate_derivative_C_mul', ih m]
      split_ifs with h1 h2 h3
      · rw [← mul_assoc, ← C_mul, ← Nat.cast_mul, ← Nat.succ_descFactorial_succ,
          show m - r = m + 1 - (r + 1) by omega]
      · omega
      · omega
      · simp

/-- The distributional weight functional
`\langle w_a, f \rangle = \sum_{m=0}^\infty s_m f^{(m)}(0) / m!` (`\eqref{functional.w}`,
line 1320), defined via `tsum` over `ℂ`. -/
def schwarzDistribFunctional (n : ℕ) (a : ℂ) (f : ℂ → ℂ) : ℂ :=
  ∑' m : ℕ, momentS n a m * iteratedDeriv m f 0 / (m.factorial : ℂ)

/-- Definitional unfolding of `schwarzDistribFunctional`. -/
theorem schwarzDistribFunctional_def (n : ℕ) (a : ℂ) (f : ℂ → ℂ) :
    schwarzDistribFunctional n a f =
      ∑' m : ℕ, momentS n a m * iteratedDeriv m f 0 / (m.factorial : ℂ) :=
  rfl

/-- Agreement of `schwarzDistribFunctional` and `schwarzPolyFunctional` on polynomials. -/
theorem schwarzDistribFunctional_poly_eval (n : ℕ) (a : ℂ) (p : ℂ[X]) :
    schwarzDistribFunctional n a (fun z ↦ p.eval z) = schwarzPolyFunctional n a p := by
  rw [schwarzDistribFunctional_def, tsum_eq_sum (s := range (p.natDegree + 1))]
  · conv_rhs => rw [as_sum_range_C_mul_X_pow' p (Nat.lt_succ_self _)]
    rw [map_sum]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [iteratedDeriv_poly_eval, ← coeff_zero_eq_eval_zero, coeff_iterate_derivative,
      zero_add, Nat.descFactorial_self, nsmul_eq_mul, ← smul_eq_C_mul, map_smul, smul_eq_mul,
      schwarzPolyFunctional_X_pow]
    field_simp [(Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m) : (m.factorial : ℂ) ≠ 0)]
  · intro m hm
    have hgt : p.natDegree < m := by rw [mem_range, not_lt] at hm; omega
    rw [iteratedDeriv_poly_eval, iterate_derivative_eq_zero hgt, eval_zero, mul_zero, zero_div]

private lemma hasSum_momentS_term_invFourier (n k : ℕ) (a t : ℂ) :
    HasSum
      (fun m : ℕ ↦
        (1 / (2 * Real.pi : ℂ)) *
          ((-a ^ (m + 1) * ((2 : ℂ) ^ (k - 1) * (m.choose (k - 1) : ℂ) * (n.choose k : ℂ))) *
            (-Complex.I * t) ^ m / (m.factorial : ℂ)))
      ((-a * Complex.exp (-Complex.I * a * t) / (2 * Real.pi : ℂ)) *
        ((-2 * Complex.I * a * t) ^ (k - 1) * (n.choose k : ℂ) / ((k - 1).factorial : ℂ))) := by
  have hexp : HasSum (fun r : ℕ ↦ (-Complex.I * a * t) ^ r / (r.factorial : ℂ))
      (Complex.exp (-Complex.I * a * t)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp (-Complex.I * a * t)
  set c : ℂ :=
    (1 / (2 * Real.pi : ℂ)) *
      (-a * (2 : ℂ) ^ (k - 1) * (n.choose k : ℂ) * (-Complex.I * a * t) ^ (k - 1) /
        ((k - 1).factorial : ℂ))
  have hshift :
      HasSum
        (fun m : ℕ ↦
          (1 / (2 * Real.pi : ℂ)) *
            ((-a ^ (m + 1) * ((2 : ℂ) ^ (k - 1) * (m.choose (k - 1) : ℂ) * (n.choose k : ℂ))) *
              (-Complex.I * t) ^ m / (m.factorial : ℂ)))
        (c * Complex.exp (-Complex.I * a * t)) := by
    rw [← hasSum_nat_add_iff' (k - 1)]
    have hhead :
        ∑ m ∈ range (k - 1),
          (1 / (2 * Real.pi : ℂ)) *
            ((-a ^ (m + 1) * ((2 : ℂ) ^ (k - 1) * (m.choose (k - 1) : ℂ) * (n.choose k : ℂ))) *
              (-Complex.I * t) ^ m / (m.factorial : ℂ)) = 0 :=
      sum_eq_zero fun m hm ↦ by rw [Nat.choose_eq_zero_of_lt (mem_range.mp hm)]; simp
    rw [hhead, sub_zero]
    refine (hexp.mul_left c).congr_fun fun r ↦ ?_
    dsimp only [c]
    have hfac_eq : (((r + (k - 1)).factorial : ℂ)) =
        (((r + (k - 1)).choose (k - 1) : ℂ) * ((k - 1).factorial : ℂ) * (r.factorial : ℂ)) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left (k - 1) r)
      rw [Nat.add_sub_cancel] at hnat; exact_mod_cast hnat.symm
    have hfac_k : ((k - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac_r : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hch_ne : (((r + (k - 1)).choose (k - 1) : ℂ)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left _ _)).ne'
    rw [hfac_eq, show r + (k - 1) + 1 = 1 + r + (k - 1) by omega, pow_add a, pow_add a,
      pow_one, pow_add (-Complex.I * t),
      show -Complex.I * a * t = a * (-Complex.I * t) by ring, mul_pow a (-Complex.I * t)]
    field_simp [hfac_k, hfac_r, hch_ne]; ring
  convert hshift using 1
  dsimp only [c]
  rw [show -2 * Complex.I * a * t = 2 * (-Complex.I * a * t) by ring, mul_pow]; ring

/-- **Inverse Fourier transform of the distributional weight (`Theorem`, line 1345)**:
for `1 ≤ n` and `a t : ℂ`,
`(2π)⁻¹ ∑_{m=0}^∞ s_m (-i t)^m / m! = (-a e^{-i a t} / (2π)) L_{n-1}^{(1)}(2 i a t)`. -/
theorem hasSum_momentS_invFourier_eq_genLaguerre {n : ℕ} (hn : 1 ≤ n) (a t : ℂ) :
    HasSum
      (fun m : ℕ ↦
        (1 / (2 * Real.pi : ℂ)) * (momentS n a m * (-Complex.I * t) ^ m / (m.factorial : ℂ)))
      ((-a * Complex.exp (-Complex.I * a * t) / (2 * Real.pi : ℂ)) *
        (Polynomial.genLaguerre ℂ 1 (n - 1)).eval (2 * Complex.I * a * t)) := by
  have hsum_k := hasSum_sum (s := Icc 1 n) fun k _ ↦
    hasSum_momentS_term_invFourier n k a t
  have hlag :
      (∑ k ∈ Icc 1 n,
        (-a * Complex.exp (-Complex.I * a * t) / (2 * Real.pi : ℂ)) *
          ((-2 * Complex.I * a * t) ^ (k - 1) * (n.choose k : ℂ) / ((k - 1).factorial : ℂ))) =
      (-a * Complex.exp (-Complex.I * a * t) / (2 * Real.pi : ℂ)) *
        (Polynomial.genLaguerre ℂ 1 (n - 1)).eval (2 * Complex.I * a * t) := by
    rw [← mul_sum, Polynomial.genLaguerre_def, eval_finsetSum, show (n - 1) + 1 = n by omega]
    congr 1
    refine (sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_).symm
    · intro j hj; rw [mem_range] at hj; rw [mem_Icc]; omega
    · intro _ _ _ _ h; omega
    · intro k hk; rw [mem_Icc] at hk; exact ⟨k - 1, mem_range.mpr (by omega), by omega⟩
    · intro j hj
      have hjn : j < n := mem_range.mp hj
      simp only [Nat.add_sub_cancel, eval_mul, eval_C, eval_pow, eval_X]
      have hchoose : Ring.choose ((1 : ℂ) + ((n - 1 : ℕ) : ℂ)) ((n - 1) - j) =
          (n.choose (j + 1) : ℂ) := by
        have h1 : (1 : ℂ) + ((n - 1 : ℕ) : ℂ) = (n : ℂ) := by
          rw [Nat.cast_sub hn]; push_cast; ring
        rw [h1, Ring.choose_natCast, ← Nat.choose_symm (by omega : j + 1 ≤ n),
          show n - (j + 1) = n - 1 - j by omega]
      rw [hchoose, show -2 * Complex.I * a * t = (-1 : ℂ) * (2 * Complex.I * a * t) by ring,
        mul_pow (-1 : ℂ)]; ring
  rw [hlag] at hsum_k
  exact hsum_k.congr_fun fun m ↦ by
    rw [momentS_apply, ← mul_sum, ← sum_div, ← sum_mul, ← mul_sum]

/-- `tsum` corollary of `hasSum_momentS_invFourier_eq_genLaguerre`. -/
theorem tsum_momentS_invFourier_eq_genLaguerre {n : ℕ} (hn : 1 ≤ n) (a t : ℂ) :
    (∑' m : ℕ,
        (1 / (2 * Real.pi : ℂ)) * (momentS n a m * (-Complex.I * t) ^ m / (m.factorial : ℂ))) =
      (-a * Complex.exp (-Complex.I * a * t) / (2 * Real.pi : ℂ)) *
        (Polynomial.genLaguerre ℂ 1 (n - 1)).eval (2 * Complex.I * a * t) :=
  (hasSum_momentS_invFourier_eq_genLaguerre hn a t).tsum_eq

/-- Expansion of the inverse Fourier transform in terms of `\alpha_k` (line 1380):
for `1 ≤ n` and `a t : ℂ`, `(-a e^{-i a t} / (2π)) L_{n-1}^{(1)}(2 i a t)`
equals `\sum_{k=1}^n \alpha_k (-i t)^{k-1} e^{-i a t} / (2π (k - 1)!)`. -/
theorem invFourier_genLaguerre_eq_sum_alphaCoeff {n : ℕ} (hn : 1 ≤ n) (a t : ℂ) :
    (-a * Complex.exp (-Complex.I * a * t) / (2 * Real.pi : ℂ)) *
        (Polynomial.genLaguerre ℂ 1 (n - 1)).eval (2 * Complex.I * a * t) =
      ∑ k ∈ Icc 1 n,
        (alphaCoeff n a k / ((k - 1).factorial : ℂ)) *
          ((-Complex.I * t) ^ (k - 1) * Complex.exp (-Complex.I * a * t) / (2 * Real.pi : ℂ)) := by
  rw [Polynomial.genLaguerre_def, eval_finsetSum, mul_sum, show (n - 1) + 1 = n by omega]
  refine sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
  · intro j hj; rw [mem_range] at hj; rw [mem_Icc]; omega
  · intro _ _ _ _ h; omega
  · intro k hk; rw [mem_Icc] at hk; exact ⟨k - 1, mem_range.mpr (by omega), by omega⟩
  · intro j hj
    have hjn : j < n := mem_range.mp hj
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    rw [alphaCoeff_eq_of_mem a (by omega : 1 ≤ j + 1) (by omega : j + 1 ≤ n), Nat.add_sub_cancel]
    have hchoose : Ring.choose ((1 : ℂ) + ((n - 1 : ℕ) : ℂ)) ((n - 1) - j) =
        (n.choose (j + 1) : ℂ) := by
      have h1 : (1 : ℂ) + ((n - 1 : ℕ) : ℂ) = (n : ℂ) := by rw [Nat.cast_sub hn]; push_cast; ring
      rw [h1, Ring.choose_natCast, ← Nat.choose_symm (by omega : j + 1 ≤ n),
        show n - (j + 1) = n - 1 - j by omega]
    rw [hchoose, pow_succ a j,
      mul_pow (2 * Complex.I * a) t, mul_pow (2 * Complex.I) a, mul_pow 2 Complex.I,
      mul_pow (-Complex.I) t]
    have hI2 : (-Complex.I) ^ j = (-1 : ℂ) ^ j * Complex.I ^ j := by
      rw [← mul_pow]; congr 1; ring
    rw [hI2]; ring

/-- **Fourier inversion recovery of `\alpha_k` (lines 1381–1386)**: for `1 ≤ n` and
`1 ≤ k ≤ n`, `\alpha_k` is recovered from the `(k - 1)`-st derivative at `t = 0` of
`e^{i a t} (2\pi F^{-1} w_a(t)) = -a L_{n-1}^{(1)}(2 i a t)`. -/
theorem alphaCoeff_eq_iteratedDeriv_invFourier {n : ℕ} (hn : 1 ≤ n) (a : ℂ) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    alphaCoeff n a k =
      Complex.I ^ (k - 1) *
        iteratedDeriv (k - 1)
          (fun t : ℂ ↦
            Complex.exp (Complex.I * a * t) * (2 * Real.pi : ℂ) *
              ((-a * Complex.exp (-Complex.I * a * t) / (2 * Real.pi : ℂ)) *
                (Polynomial.genLaguerre ℂ 1 (n - 1)).eval (2 * Complex.I * a * t))) 0 := by
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hfn :
      (fun t : ℂ ↦
        Complex.exp (Complex.I * a * t) * (2 * Real.pi : ℂ) *
          ((-a * Complex.exp (-Complex.I * a * t) / (2 * Real.pi : ℂ)) *
            (Polynomial.genLaguerre ℂ 1 (n - 1)).eval (2 * Complex.I * a * t))) =
      (∑ j ∈ Icc 1 n,
        C (alphaCoeff n a j * (-Complex.I) ^ (j - 1) / ((j - 1).factorial : ℂ)) *
          X ^ (j - 1)).eval := by
    ext t
    rw [invFourier_genLaguerre_eq_sum_alphaCoeff hn a t, eval_finsetSum, mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    have hexp_cancel : Complex.exp (Complex.I * a * t) * Complex.exp (-Complex.I * a * t) = 1 := by
      rw [← Complex.exp_add, show Complex.I * a * t + -Complex.I * a * t = 0 by ring,
        Complex.exp_zero]
    rw [mul_pow (-Complex.I) t]
    calc Complex.exp (Complex.I * a * t) * (2 * Real.pi : ℂ) *
            ((alphaCoeff n a j / ((j - 1).factorial : ℂ)) *
              ((-Complex.I) ^ (j - 1) * t ^ (j - 1) * Complex.exp (-Complex.I * a * t) /
                (2 * Real.pi : ℂ)))
        = (Complex.exp (Complex.I * a * t) * Complex.exp (-Complex.I * a * t)) *
            ((2 * Real.pi : ℂ) / (2 * Real.pi : ℂ)) *
            (alphaCoeff n a j * (-Complex.I) ^ (j - 1) / ((j - 1).factorial : ℂ) *
              t ^ (j - 1)) := by ring
      _ = _ := by rw [hexp_cancel, div_self h2pi, one_mul, one_mul]
  rw [hfn, iteratedDeriv_poly_eval, iterate_derivative_sum, eval_finsetSum, sum_eq_single k]
  · rw [iterate_derivative_C_mul', iterate_derivative_X_pow', ite_eq_left le_rfl, Nat.sub_self,
      pow_zero, mul_one, eval_mul, eval_C, eval_C, Nat.descFactorial_self]
    have hfac : ((k - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hI_cancel : Complex.I ^ (k - 1) * (-Complex.I) ^ (k - 1) = 1 := by
      rw [← mul_pow, show Complex.I * -Complex.I = 1 by simp, one_pow]
    rw [div_mul_cancel₀ _ hfac, ← mul_assoc, mul_comm (Complex.I ^ (k - 1)), mul_assoc,
      hI_cancel, mul_one]
  · intro j hj _
    have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
    rw [iterate_derivative_C_mul', iterate_derivative_X_pow']
    split_ifs with hle
    · rw [eval_mul, eval_C, eval_mul, eval_C, eval_pow, eval_X, zero_pow (by omega),
        mul_zero, mul_zero]
    · simp
  · intro hk_not; exact absurd (mem_Icc.mpr ⟨hk1, hkn⟩) hk_not

/-- **Fourier inversion recovery of `\mathcal{L}_n^a` (lines 1385–1386)**: for `1 ≤ n`,
`a : ℂ`, and any `f : ℂ → ℂ`, `\mathcal{L}_n^a(f)` is expressed directly in terms of the
derivatives of `e^{i a t} (2\pi F^{-1} w_a(t))` at `t = 0`. -/
theorem schwarzDiffFunctional_eq_sum_iteratedDeriv_invFourier {n : ℕ} (hn : 1 ≤ n)
    (a : ℂ) (f : ℂ → ℂ) :
    schwarzDiffFunctional n a f =
      ∑ k ∈ Icc 1 n,
        iteratedDeriv (k - 1) f a *
          (Complex.I ^ (k - 1) *
            iteratedDeriv (k - 1)
              (fun t : ℂ ↦
                Complex.exp (Complex.I * a * t) * (2 * Real.pi : ℂ) *
                  ((-a * Complex.exp (-Complex.I * a * t) / (2 * Real.pi : ℂ)) *
                    (Polynomial.genLaguerre ℂ 1 (n - 1)).eval (2 * Complex.I * a * t))) 0) /
          ((k - 1).factorial : ℂ) := by
  rw [schwarzDiffFunctional_def]
  exact sum_congr rfl fun k hk ↦ by
    rw [← alphaCoeff_eq_iteratedDeriv_invFourier hn a (mem_Icc.mp hk).1 (mem_Icc.mp hk).2]

end DistributionalWeight

/-! ### 3. Non-vacuity witness over `ℚ` -/

section Witness

/-- Non-vacuity witness over `ℚ`: for `n = 3` and `a = 1`, `P_0 = 1`, `P_1 = X - 3`,
`P_2 = X^2 - 3X + 8/3` are pairwise orthogonal under `schwarzPolyFunctional 3 (1 : ℚ)` with
squared norms `C_0 = -3`, `C_1 = 8`, `C_2 = -8/3`, and `D'_2(R) = 3 D_2(R)`. -/
theorem schwarzPolyFunctional_rat_three_one_witness :
    let L := schwarzPolyFunctional 3 (1 : ℚ)
    let P := schwarzRecPoly (aPotentParam (1 : ℚ) 3)
    L (P 0 * P 1) = 0 ∧ L (P 0 * P 2) = 0 ∧ L (P 1 * P 2) = 0 ∧
      L (P 0 ^ 2) = -3 ∧ L (P 1 ^ 2) = 8 ∧ L (P 2 ^ 2) = -(8 / 3) ∧
      shiftedSchwarzHankelDet 3 (1 : ℚ) 2 = 3 * schwarzHankelDet 3 (1 : ℚ) 2 := by
  refine ⟨
    schwarzPolyFunctional_schwarzRecPoly_mul_eq_zero (by decide) (by decide) (by decide) (1 : ℚ),
    schwarzPolyFunctional_schwarzRecPoly_mul_eq_zero (by decide) (by decide) (by decide) (1 : ℚ),
    schwarzPolyFunctional_schwarzRecPoly_mul_eq_zero (by decide) (by decide) (by decide) (1 : ℚ),
    ?_, ?_, ?_, ?_⟩
  · rw [schwarzPolyFunctional_schwarzRecPoly_sq (by decide : 0 < 3) (1 : ℚ)]; norm_num
  · rw [schwarzPolyFunctional_schwarzRecPoly_sq (by decide : 1 < 3) (1 : ℚ)]; norm_num
  · rw [schwarzPolyFunctional_schwarzRecPoly_sq (by decide : 2 < 3) (1 : ℚ),
      show Icc 1 2 = {1, 2} by decide]; norm_num
  · simpa using shiftedSchwarzHankelDet_eq (by decide : 1 ≤ 2) (by decide : 2 ≤ 3) (1 : ℚ)

end Witness

end

end Papers.arxiv_2406_11032
