module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Blaschke, "Coval description of the
   boundary of a numerical range and the secondary values of a matrix", arXiv:2410.03744 (v3),
   https://arxiv.org/abs/2410.03744. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03744.Defs
public import Papers.arxiv_2410_03744.CopolarAndGreedy
public import Papers.arxiv_2410_03744.ConjugateMatrix
public import Papers.arxiv_2410_03744.ConjugateIdentities
public import Papers.arxiv_2410_03744.SecondaryPolyFormula
public import Papers.arxiv_2410_03744.MainCovalTheorem
public import PaperLib.Analysis.Matrix.SchurTriangular
public import Mathlib.Analysis.Convex.Hull

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FinCases

/-!
# The 4x4 Coval Expansion, Centroid Inclusion, Inner Conic, and Examples

Formalization of Section 4.3 (`\label{4by4case}`, L1771–1951) of Petr Blaschke's *Coval
description of the boundary of a numerical range and the secondary values of a matrix*
(`arXiv:2410.03744v3`), with Case-1 repairs and counterexamples for the omitted non-normality
hypothesis in `centroid4by4`, the missing $1/4$ factor in L1906, and the semi-minor axis
normalization in L1914–1942.

## Main declarations

- `eval_secondaryPoly_fin_four_quadratic`, `secondaryPoly_fin_four_eq`,
  `nonNormalityTrace_fin_four_const_eq_neg_det_mul_inv`, `eval_secondaryPoly_fin_four_inv`,
  `gamma2_formula`, `coval_fin_four_covalpa4`: the $4 \times 4$ quadratic secondary equation,
  coval expansion, and explicit $\gamma_2$ formula.
- `centroid_trace_mem_numericalRange_fin_four`, `centroid_mem_numericalRange_fin_four`,
  `centroid4by4_normal_disproof`: $(\chi_+ + \chi_-)/2 \in W(A)$ for non-normal $A$ and Case-1
  normal counterexample.
- `A4_matrix`, `A4_numericalRange_not_real_symmetric`, `A4_det_not_ellipse_times_roots`:
  the $4 \times 4$ counterexample $A_4$ whose numerical range does not reduce to an ellipse.
- `IsInnerConicLine`, `innerlines4`, `A3_matrix`: inner conic, Corollary `innerlines4`, and $A_3$.
- `twoEllipseBlock`, `twoEllipseMatrix`, `det_pedalMatrix_twoEllipseMatrix`,
  `numericalRange_twoEllipseMatrix`, `twoellipsenumrange_coval_relation`,
  `twoellipsenumrangea_exact_identity`, `twoellipsenumrange_innerConicLine_of_tangent`,
  `twoellipsenumrangea_exact_identity_doubled`, `twoellipsenumrange_L1906_disproof`,
  `twoellipsenumrange_L1914_disproof`, `twoellipsenumrangea_L1942_disproof`,
  `twoellipsenumrange_secondaryValues_not_mem_numericalRange`: two-ellipse block examples, conic
  identities, Case-1 errata, and proof that $\chi_\pm \notin W(A)$ in general.

## Source correspondence

- `covalnumrange3rev.tex` §4.3 (`arXiv:2410.03744v3`, L1771–1951).

## Formalization Notes

- `centroid4by4` (L1787) omits $t_1(A) \ne 0$ (normal $A$ gives `secondaryPoly = 0`), and L1779,
  L1783 require $\det A \ne 0$.
- In `twoellipsenumrange` (L1906, L1914–1917) and `twoellipsenumrangea` (L1935–1938, L1942),
  the matrix entries `a, b` correspond to semi-minor axes `a/2, b/2`, so the literal matrix
  `twoEllipseMatrix lam1 lam2 lam3 lam4 a b` requires $a^2/4, b^2/4$ in place of $a^2, b^2$
  and gives $a^2 b^2 (\alpha - 1)/4 + \gamma_2/4$ in L1942 (matching L1921 and L1942 under the
  `(2a, 2b)` semi-minor axis normalization). See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_03744

open Complex Matrix Polynomial
open scoped ComplexOrder InnerProductSpace

/-! ### Auxiliary Polynomial & Algebraic Helpers -/

section Helpers

private abbrev X₃ (i : Fin 3) : MvPolynomial (Fin 3) ℂ := MvPolynomial.X i

private lemma polynomial_eq_zero_of_infinite_eval {q : Polynomial ℂ} {S : Set ℂ}
    (hS : S.Infinite) (hq : ∀ z ∈ S, q.eval z = 0) : q = 0 := by
  by_contra hne
  exact hS ((Finset.finite_toSet _).subset fun z hz ↦
    Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (hq z hz))))

private lemma polynomial_eq_zero_of_real_eval' {q : Polynomial ℂ}
    (hq : ∀ x : ℝ, q.eval (x : ℂ) = 0) : q = 0 :=
  polynomial_eq_zero_of_infinite_eval (Set.infinite_range_of_injective Complex.ofReal_injective)
    (fun _ ⟨x, hx⟩ ↦ hx ▸ hq x)

private lemma exp_two_mul_I_inv_nat_injective :
    Function.Injective
      (fun k : ℕ ↦ Complex.exp (2 * Complex.I * ((1 / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ))) := by
  intro k m hkm
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hkm
  have him := congrArg Complex.im hn
  simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat,
    Complex.im_ofNat, mul_zero, zero_mul, add_zero, zero_add, mul_one] at him
  have hk_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  have hm_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  have hk_le : 1 / ((k + 1 : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ (by norm_cast; omega) hk_pos.le
  have hm_le : 1 / ((m + 1 : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ (by norm_cast; omega) hm_pos.le
  have habs : |1 / ((k + 1 : ℕ) : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)| < 1 :=
    abs_lt.mpr ⟨by linarith [div_pos one_pos hk_pos], by linarith [div_pos one_pos hm_pos]⟩
  have hn0 : n = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have habs_eq : |1 / ((k + 1 : ℕ) : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)| = |(n : ℝ)| * Real.pi := by
      rw [show 1 / ((k + 1 : ℕ) : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) = (n : ℝ) * Real.pi by linarith,
        abs_mul, abs_of_pos (lt_of_lt_of_le zero_lt_two Real.two_le_pi)]
    nlinarith [Real.two_le_pi]
  subst hn0
  have hinv : ((k + 1 : ℕ) : ℝ)⁻¹ = ((m + 1 : ℕ) : ℝ)⁻¹ := by
    simpa [one_div] using
      sub_eq_zero.mp (by linarith : 1 / ((k + 1 : ℕ) : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) = 0)
  exact Nat.succ_injective (Nat.cast_injective (inv_inj.mp hinv))

private def homIdx3 (m k b : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 k + Finsupp.single 1 b + Finsupp.single 2 (m - k - b)

private lemma homogeneous_eq_zero_of_eval_pedal {H : MvPolynomial (Fin 3) ℂ} {m : ℕ}
    (hm : H.IsHomogeneous m)
    (hev : ∀ p θ : ℝ,
      MvPolynomial.eval ![(p : ℂ), Complex.exp (Complex.I * (θ : ℂ)) / (2 * Complex.I),
        -Complex.exp (-(Complex.I * (θ : ℂ))) / (2 * Complex.I)] H = 0) :
    H = 0 := by
  have hi0 (k b : ℕ) : homIdx3 m k b 0 = k := by simp [homIdx3]
  have hi1 (k b : ℕ) : homIdx3 m k b 1 = b := by simp [homIdx3]
  have hi2 (k b : ℕ) : homIdx3 m k b 2 = m - k - b := by simp [homIdx3]
  have hH_exp : H = ∑ k ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m - k + 1),
      MvPolynomial.monomial (homIdx3 m k b) (H.coeff (homIdx3 m k b)) := by
    ext d; simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hd : d ∈ H.support
    · have hdeg : d 0 + d 1 + d 2 = m := by
        have h := hm (MvPolynomial.mem_support_iff.mp hd)
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
          Fin.sum_univ_three] at h
        simpa using h
      have hd_eq : homIdx3 m (d 0) (d 1) = d := by
        ext i; fin_cases i <;> simp [hi0, hi1, hi2]; omega
      rw [Finset.sum_eq_single (d 0)]
      · rw [Finset.sum_eq_single (d 1) (fun b _ hb ↦ ite_eq_right_iff.mpr fun h ↦
            absurd (by simpa [hi1] using congrFun (congrArg DFunLike.coe h) 1) hb)
          (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)]
        simp [hd_eq]
      · exact fun k _ hk ↦ Finset.sum_eq_zero fun b _ ↦ ite_eq_right_iff.mpr fun h ↦
          absurd (by simpa [hi0] using congrFun (congrArg DFunLike.coe h) 0) hk
      · exact fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h
    · have h0 : H.coeff d = 0 := MvPolynomial.notMem_support_iff.mp hd
      rw [h0, eq_comm]
      exact Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun b _ ↦
        ite_eq_right_iff.mpr fun h ↦ h ▸ h0
  have hk_zero (k : ℕ) (hk : k ≤ m) (a : ℕ) (ha : a ≤ m - k) : H.coeff (homIdx3 m k a) = 0 := by
    have hcoeff_sum (θ : ℝ) :
        ∑ b ∈ Finset.range (m - k + 1), H.coeff (homIdx3 m k b) *
            (Complex.exp (Complex.I * (θ : ℂ)) / (2 * Complex.I)) ^ b *
            (-Complex.exp (-(Complex.I * (θ : ℂ))) / (2 * Complex.I)) ^ (m - k - b) = 0 := by
      let yθ : ℂ := Complex.exp (Complex.I * (θ : ℂ)) / (2 * Complex.I)
      let zθ : ℂ := -Complex.exp (-(Complex.I * (θ : ℂ))) / (2 * Complex.I)
      let P : Polynomial ℂ := ∑ r ∈ Finset.range (m + 1),
        Polynomial.C (∑ b ∈ Finset.range (m - r + 1),
          H.coeff (homIdx3 m r b) * yθ ^ b * zθ ^ (m - r - b)) * Polynomial.X ^ r
      have hP_eval (p : ℝ) : P.eval (p : ℂ) = 0 := by
        rw [← hev p θ, hH_exp, map_sum]
        simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_mul, map_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ by simp),
          Fin.prod_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, hi0, hi1, hi2]
        change _ = _ * ((p : ℂ) ^ r * yθ ^ b * zθ ^ (m - r - b)); ring
      have hP0 := congrArg (fun q : Polynomial ℂ ↦ q.coeff k)
        (polynomial_eq_zero_of_real_eval' hP_eval)
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_zero,
        Polynomial.coeff_C_mul_X_pow] at hP0
      rw [Finset.sum_eq_single k (fun r _ hr ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hr)
        (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) h)] at hP0
      simpa using hP0
    let Q : Polynomial ℂ := ∑ b ∈ Finset.range (m - k + 1),
      Polynomial.C (H.coeff (homIdx3 m k b) * (-1 : ℂ) ^ (m - k - b)) * Polynomial.X ^ b
    have hQ_eval (θ : ℝ) : Q.eval (Complex.exp (2 * Complex.I * (θ : ℂ))) = 0 := by
      let w : ℂ := Complex.exp (Complex.I * (θ : ℂ))
      have hw_ne : w ≠ 0 := Complex.exp_ne_zero _
      have hw_sq : Complex.exp (2 * Complex.I * (θ : ℂ)) = w ^ 2 := by
        dsimp only [w]; rw [← Complex.exp_nsmul]; congr 1; ring
      have h2i_ne : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
      have hscale : ((2 * Complex.I) ^ (m - k) * w ^ (m - k)) *
          (∑ b ∈ Finset.range (m - k + 1), H.coeff (homIdx3 m k b) *
            (w / (2 * Complex.I)) ^ b * (-w⁻¹ / (2 * Complex.I)) ^ (m - k - b)) = 0 := by
        have hsum_w : ∑ b ∈ Finset.range (m - k + 1), H.coeff (homIdx3 m k b) *
            (w / (2 * Complex.I)) ^ b * (-w⁻¹ / (2 * Complex.I)) ^ (m - k - b) = 0 := by
          simpa [w, Complex.exp_neg] using hcoeff_sum θ
        rw [hsum_w, mul_zero]
      rw [← hscale, hw_sq, Finset.mul_sum]
      simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hb_le : b ≤ m - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      have hexp_mk : (2 * Complex.I : ℂ) ^ (m - k) =
          (2 * Complex.I) ^ b * (2 * Complex.I) ^ (m - k - b) := by
        rw [← pow_add, Nat.add_sub_cancel' hb_le]
      have hw_mk : w ^ (m - k) = w ^ b * w ^ (m - k - b) := by
        rw [← pow_add, Nat.add_sub_cancel' hb_le]
      rw [show (-w⁻¹ / (2 * Complex.I) : ℂ) = (-1 : ℂ) * w⁻¹ / (2 * Complex.I) by ring,
        div_pow, div_pow, mul_pow (-1 : ℂ), inv_pow, hexp_mk, hw_mk,
        show (w ^ 2) ^ b = w ^ b * w ^ b by rw [← pow_mul, two_mul, pow_add]]
      field_simp [hw_ne, h2i_ne]
    have hQ0 : Q = 0 := polynomial_eq_zero_of_infinite_eval
      (Set.infinite_range_of_injective exp_two_mul_I_inv_nat_injective)
      (fun _ ⟨n, hn⟩ ↦ hn ▸ hQ_eval (1 / ((n + 1 : ℕ) : ℝ)))
    have hc := congrArg (fun q : Polynomial ℂ ↦ q.coeff a) hQ0
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_zero,
      Polynomial.coeff_C_mul_X_pow] at hc
    rw [Finset.sum_eq_single a (fun b _ hb ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hb)
      (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le ha)) h)] at hc
    simpa using hc
  rw [hH_exp]
  refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun b hb ↦ ?_
  rw [hk_zero k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) b
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)), map_zero]

private lemma charpoly_roots_upperTriangular_fin_four {T : Matrix (Fin 4) (Fin 4) ℂ}
    (hT : T.IsUpperTriangular) : T.charpoly.roots = {T 0 0, T 1 1, T 2 2, T 3 3} := by
  have h1 : (1 : Matrix (Fin 4) (Fin 4) ℂ) ∈ unitaryGroup (Fin 4) ℂ := Submonoid.one_mem _
  have hr := Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular h1
    (by simpa using hT)
  simpa [Fin.univ_succ, Multiset.insert_eq_cons] using hr

private lemma normalityDepartureSq_upperTriangular_fin_four {T : Matrix (Fin 4) (Fin 4) ℂ}
    (hT : T.IsUpperTriangular) :
    T.normalityDepartureSq =
      ‖T 0 1‖ ^ 2 + ‖T 0 2‖ ^ 2 + ‖T 0 3‖ ^ 2 + ‖T 1 2‖ ^ 2 + ‖T 1 3‖ ^ 2 + ‖T 2 3‖ ^ 2 := by
  have h1 : (1 : Matrix (Fin 4) (Fin 4) ℂ) ∈ unitaryGroup (Fin 4) ℂ := Submonoid.one_mem _
  have hsum := Matrix.normalityDepartureSq_eq_sum_strictUpper h1 (by simpa using hT)
  have hfilt : (Finset.univ.filter (fun p : Fin 4 × Fin 4 ↦ p.1 < p.2)) =
      {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by
    ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> decide
  rw [hsum, show star (1 : Matrix (Fin 4) (Fin 4) ℂ) * T * 1 = T by simp, hfilt,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]; ring

private lemma trace_mul_fin_four (M N : Matrix (Fin 4) (Fin 4) ℂ) :
    (M * N).trace = ∑ i : Fin 4, ∑ k : Fin 4, M i k * N k i := by
  simp [Matrix.trace, Matrix.mul_apply]

private lemma f0Sub_eq_det {A Abar : Matrix (Fin 4) (Fin 4) ℂ}
    (hconj : IsConjugateMatrix A Abar) {eig : Fin 4 → ℂ}
    (heig : A.charpoly.roots = Finset.univ.val.map eig) :
    (∏ j : Fin 4, covalFactor (.finite (eig j))) = Matrix.det
      (X₃ 0 • (1 : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 3) ℂ)) -
        X₃ 1 • Abar.map MvPolynomial.C - X₃ 2 • A.map MvPolynomial.C) := by
  rw [mvPolynomial_det_linear_sub_isConjugateMatrix hconj, heig, Multiset.map_map,
    ← Finset.prod_eq_multiset_prod]
  exact Finset.prod_congr rfl fun j _ ↦ by simp [covalFactor_finite]

private lemma elemSymm_two_upperTriangular_fin_four {T : Matrix (Fin 4) (Fin 4) ℂ}
    (hT : T.IsUpperTriangular) :
    elemSymm T 2 =
      T 0 0 * T 1 1 + T 0 0 * T 2 2 + T 0 0 * T 3 3 +
        T 1 1 * T 2 2 + T 1 1 * T 3 3 + T 2 2 * T 3 3 := by
  have h1 : (1 : Matrix (Fin 4) (Fin 4) ℂ) ∈ unitaryGroup (Fin 4) ℂ := Submonoid.one_mem _
  have hp := Matrix.charpoly_eq_prod_of_mem_unitaryGroup_isUpperTriangular h1 (by simpa using hT)
  have h1prod : star (1 : Matrix (Fin 4) (Fin 4) ℂ) * T * 1 = T := by simp
  rw [h1prod, Fin.prod_univ_four] at hp
  let c3 := T 0 0 + T 1 1 + T 2 2 + T 3 3
  let c2 := T 0 0 * T 1 1 + T 0 0 * T 2 2 + T 0 0 * T 3 3 +
    T 1 1 * T 2 2 + T 1 1 * T 3 3 + T 2 2 * T 3 3
  let c1 := T 0 0 * T 1 1 * T 2 2 + T 0 0 * T 1 1 * T 3 3 +
    T 0 0 * T 2 2 * T 3 3 + T 1 1 * T 2 2 * T 3 3
  let c0 := T 0 0 * T 1 1 * T 2 2 * T 3 3
  have hc : T.charpoly = Polynomial.X ^ 4 - Polynomial.C c3 * Polynomial.X ^ 3 +
      Polynomial.C c2 * Polynomial.X ^ 2 - Polynomial.C c1 * Polynomial.X + Polynomial.C c0 := by
    rw [hp]; apply Polynomial.funext; intro x
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, c3, c2, c1, c0]; ring
  rw [elemSymm_def, Fintype.card_fin, show (4 - 2 : ℕ) = 2 by rfl, hc]
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
  dsimp only [c2]; norm_num

private lemma roots_C_mul_sub_two {c : ℂ} (hc : c ≠ 0) (a b : ℂ) :
    (Polynomial.C c * ((Polynomial.X - Polynomial.C a) *
      (Polynomial.X - Polynomial.C b))).roots = {a, b} := by
  rw [Polynomial.roots_C_mul _ hc, Polynomial.roots_mul (mul_ne_zero
    (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  simp [Multiset.insert_eq_cons]

end Helpers

/-! ### Corollary `4by4case` (L1771–1831) -/

section FourByFourCase

/-- Quadratic form of the $4 \times 4$ secondary polynomial (`lambda2jformula`, L1778–1779):
$\mathrm{tr}(\mathrm{adj}(xI - A)(A^* - \bar{A})) =
t_1(A) x^2 - (t_1(A)\mathrm{tr}(A) - t_2(A)) x + (t_1(A) e_2(A) - t_2(A)\mathrm{tr}(A) + t_3(A))$.
-/
theorem eval_secondaryPoly_fin_four_quadratic {A Abar : Matrix (Fin 4) (Fin 4) ℂ}
    (hconj : IsConjugateMatrix A Abar) (x : ℂ) :
    (secondaryPoly A Abar).eval x =
      nonNormalityTrace 1 A Abar * x ^ 2 -
        (nonNormalityTrace 1 A Abar * A.trace - nonNormalityTrace 2 A Abar) * x +
        (nonNormalityTrace 1 A Abar * elemSymm A 2 -
          nonNormalityTrace 2 A Abar * A.trace + nonNormalityTrace 3 A Abar) := by
  rw [eval_secondaryPoly_fin_four hconj x, elemSymm_one]
  ring

/-- Polynomial form of `eval_secondaryPoly_fin_four_quadratic`. -/
theorem secondaryPoly_fin_four_eq {A Abar : Matrix (Fin 4) (Fin 4) ℂ}
    (hconj : IsConjugateMatrix A Abar) :
    secondaryPoly A Abar =
      Polynomial.C (nonNormalityTrace 1 A Abar) * Polynomial.X ^ 2 -
        Polynomial.C (nonNormalityTrace 1 A Abar * A.trace - nonNormalityTrace 2 A Abar) *
          Polynomial.X +
        Polynomial.C (nonNormalityTrace 1 A Abar * elemSymm A 2 -
          nonNormalityTrace 2 A Abar * A.trace + nonNormalityTrace 3 A Abar) := by
  apply Polynomial.funext
  intro x
  rw [eval_secondaryPoly_fin_four_quadratic hconj x]
  simp

/-- Constant-term $A^{-1}$ identity in `lambda2jformula` (L1779) for invertible $4 \times 4$
matrices: $t_1(A) e_2(A) - t_2(A)\mathrm{tr}(A) + t_3(A) = -\det(A)\,\mathrm{tr}(A^{-1}(A^* -
\bar{A}))$. -/
theorem nonNormalityTrace_fin_four_const_eq_neg_det_mul_inv
    {A Abar : Matrix (Fin 4) (Fin 4) ℂ} (hconj : IsConjugateMatrix A Abar) (hA : IsUnit A) :
    nonNormalityTrace 1 A Abar * elemSymm A 2 -
        nonNormalityTrace 2 A Abar * A.trace + nonNormalityTrace 3 A Abar =
      -(A.det * (A⁻¹ * (Aᴴ - Abar)).trace) := by
  have hev := eval_secondaryPoly_fin_four_quadratic hconj 0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero,
    zero_add] at hev
  rw [← hev, eval_secondaryPoly,
    show (0 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - A = (-1 : ℂ) • A by simp,
    Matrix.adjugate_smul, Fintype.card_fin]
  have hunit_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hadj : A.adjugate = A.det • A⁻¹ := by
    rw [Matrix.nonsing_inv_apply A hunit_det, smul_smul, hunit_det.mul_val_inv, one_smul]
  rw [show ((-1 : ℂ) ^ (4 - 1) • A.adjugate) = -(A.det • A⁻¹) by norm_num [hadj],
    Matrix.neg_mul, Matrix.trace_neg, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

/-- Invertible $4 \times 4$ form of the secondary quadratic equation (`lambda2jformula`, L1779):
$\mathrm{tr}(\mathrm{adj}(xI - A)(A^* - \bar{A})) =
t_1(A)x^2 - (t_1(A)\mathrm{tr}(A) - t_2(A))x - \det(A)\,\mathrm{tr}(A^{-1}(A^* - \bar{A}))$. -/
theorem eval_secondaryPoly_fin_four_inv {A Abar : Matrix (Fin 4) (Fin 4) ℂ}
    (hconj : IsConjugateMatrix A Abar) (hA : IsUnit A) (x : ℂ) :
    (secondaryPoly A Abar).eval x =
      nonNormalityTrace 1 A Abar * x ^ 2 -
        (nonNormalityTrace 1 A Abar * A.trace - nonNormalityTrace 2 A Abar) * x -
        A.det * (A⁻¹ * (Aᴴ - Abar)).trace := by
  rw [eval_secondaryPoly_fin_four_quadratic hconj x,
    nonNormalityTrace_fin_four_const_eq_neg_det_mul_inv hconj hA]
  ring

/-- Explicit formula (L1783) for the degree-4 coval invariant
$\gamma_2 = \det(A)\bigl(e_2(A^{-1}A^*) - e_2(A^{-1}\bar{A})\bigr) +
t_1(A)(\chi_+\overline{\chi_-} + \overline{\chi_+}\chi_-)$. -/
def gamma2_formula (A Abar : Matrix (Fin 4) (Fin 4) ℂ) (χp χm : ℂ) : ℂ :=
  A.det * (elemSymm (A⁻¹ * Aᴴ) 2 - elemSymm (A⁻¹ * Abar) 2) +
    nonNormalityTrace 1 A Abar * (χp * star χm + star χp * χm)

/-- Definitional expansion of `gamma2_formula`. -/
theorem gamma2_formula_def (A Abar : Matrix (Fin 4) (Fin 4) ℂ) (χp χm : ℂ) :
    gamma2_formula A Abar χp χm =
      A.det * (elemSymm (A⁻¹ * Aᴴ) 2 - elemSymm (A⁻¹ * Abar) 2) +
        nonNormalityTrace 1 A Abar * (χp * star χm + star χp * χm) := by rfl

private lemma mvPolynomial_det_coval_fin_four {A : Matrix (Fin 4) (Fin 4) ℂ}
    {eig : Fin 4 → ℂ} {χ : Fin 2 → ℂ} {γ₂ : ℝ}
    (hcoval : ∀ p θ : ℝ, (pedalMatrix p θ A).det =
      (∏ j : Fin 4, (pedalCoord p θ (eig j) : ℂ)) -
        ((A.normalityDepartureSq : ℂ) / 4) *
          (pedalCoord p θ (χ 0) : ℂ) * (pedalCoord p θ (χ 1) : ℂ) + (γ₂ : ℂ) / 16) :
    f0 A - (∏ j : Fin 4, covalFactor (.finite (eig j))) +
      MvPolynomial.C (A.normalityDepartureSq : ℂ) * (X₃ 1 * X₃ 2) *
          covalFactor (.finite (χ 0)) * covalFactor (.finite (χ 1)) -
        MvPolynomial.C (γ₂ : ℂ) * (X₃ 1 * X₃ 2) ^ 2 = 0 := by
  have hcf_hom (a : ℂ) : (covalFactor (.finite a)).IsHomogeneous 1 := by
    rw [covalFactor_finite]
    exact ((MvPolynomial.isHomogeneous_X ℂ (0 : Fin 3)).sub
      (MvPolynomial.isHomogeneous_C_mul_X _ (1 : Fin 3))).sub
      (MvPolynomial.isHomogeneous_C_mul_X _ (2 : Fin 3))
  have hf0_hom : (f0 A).IsHomogeneous 4 := by simpa using f0_isHomogeneous A
  have hsub_hom : (∏ j : Fin 4, covalFactor (.finite (eig j))).IsHomogeneous 4 := by
    simpa using MvPolynomial.IsHomogeneous.prod Finset.univ
      (fun j : Fin 4 ↦ covalFactor (.finite (eig j))) (fun _ ↦ 1) (fun j _ ↦ hcf_hom (eig j))
  have hx12_hom : (X₃ 1 * X₃ 2).IsHomogeneous 2 := by
    simpa using (MvPolynomial.isHomogeneous_X ℂ (1 : Fin 3)).mul
      (MvPolynomial.isHomogeneous_X ℂ (2 : Fin 3))
  have hmid_hom : (MvPolynomial.C (A.normalityDepartureSq : ℂ) * (X₃ 1 * X₃ 2) *
      covalFactor (.finite (χ 0)) * covalFactor (.finite (χ 1))).IsHomogeneous 4 :=
    ((hx12_hom.C_mul _).mul (hcf_hom (χ 0))).mul (hcf_hom (χ 1))
  have hlast_hom : (MvPolynomial.C (γ₂ : ℂ) * (X₃ 1 * X₃ 2) ^ 2).IsHomogeneous 4 := by
    simpa using (hx12_hom.pow 2).C_mul (γ₂ : ℂ)
  refine homogeneous_eq_zero_of_eval_pedal (((hf0_hom.sub hsub_hom).add hmid_hom).sub hlast_hom)
    fun p θ ↦ ?_
  have hv12 : MvPolynomial.eval ![(p : ℂ), Complex.exp (Complex.I * (θ : ℂ)) / (2 * Complex.I),
      -Complex.exp (-(Complex.I * (θ : ℂ))) / (2 * Complex.I)] (X₃ 1 * X₃ 2) = (1 / 4 : ℂ) := by
    simp only [X₃, map_mul, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hexp : Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-(Complex.I * (θ : ℂ))) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hi2 : (2 * Complex.I : ℂ) * (2 * Complex.I) = -4 := by linear_combination 4 * Complex.I_sq
    rw [show (Complex.exp (Complex.I * (θ : ℂ)) / (2 * Complex.I)) *
        (-Complex.exp (-(Complex.I * (θ : ℂ))) / (2 * Complex.I)) =
      -(Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-(Complex.I * (θ : ℂ)))) /
        ((2 * Complex.I) * (2 * Complex.I)) by ring, hexp, hi2]; norm_num
  have hev_c (a : ℂ) : MvPolynomial.eval ![(p : ℂ),
      Complex.exp (Complex.I * (θ : ℂ)) / (2 * Complex.I),
      -Complex.exp (-(Complex.I * (θ : ℂ))) / (2 * Complex.I)] (covalFactor (.finite a)) =
      (pedalCoord p θ a : ℂ) := by
    simpa only [pedalCoordPole_finite] using eval_covalFactor_pedal p θ (.finite a)
  simp only [map_sub, map_add, map_mul, map_pow, map_prod, MvPolynomial.eval_C,
    eval_f0_pedal, hev_c, hv12, hcoval p θ]; ring

private lemma secondaryPoly_eq_C_mul_roots_of_coval {A Abar : Matrix (Fin 4) (Fin 4) ℂ}
    (hconj : IsConjugateMatrix A Abar) {eig : Fin 4 → ℂ} {χ : Fin 2 → ℂ} {γ₂ : ℝ}
    (heig : A.charpoly.roots = Finset.univ.val.map eig)
    (hcoval : ∀ p θ : ℝ, (pedalMatrix p θ A).det =
      (∏ j : Fin 4, (pedalCoord p θ (eig j) : ℂ)) -
        ((A.normalityDepartureSq : ℂ) / 4) *
          (pedalCoord p θ (χ 0) : ℂ) * (pedalCoord p θ (χ 1) : ℂ) + (γ₂ : ℂ) / 16) :
    secondaryPoly A Abar = Polynomial.C (nonNormalityTrace 1 A Abar) *
      (Polynomial.X - Polynomial.C (χ 0)) * (Polynomial.X - Polynomial.C (χ 1)) := by
  have hH := mvPolynomial_det_coval_fin_four hcoval
  let f0Sub : MvPolynomial (Fin 3) ℂ := ∏ j : Fin 4, covalFactor (.finite (eig j))
  have hf0Sub_det := f0Sub_eq_det hconj heig
  apply Polynomial.funext; intro x
  let ψ : MvPolynomial (Fin 3) ℂ →+* Polynomial ℂ :=
    MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.C x, Polynomial.X, 1]
  have hψ_f0 : ψ (f0 A) = (((x • (1 : Matrix (Fin 4) (Fin 4) ℂ) - A).map Polynomial.C +
      (Polynomial.X : Polynomial ℂ) • (-Aᴴ).map Polynomial.C)).det := by
    rw [f0_def, RingHom.map_det ψ]; congr 1; ext i j
    by_cases hij : i = j <;> simp [ψ, hij] <;> ring
  have hψ_sub : ψ f0Sub = (((x • (1 : Matrix (Fin 4) (Fin 4) ℂ) - A).map Polynomial.C +
      (Polynomial.X : Polynomial ℂ) • (-Abar).map Polynomial.C)).det := by
    rw [show f0Sub = Matrix.det _ from hf0Sub_det, RingHom.map_det ψ]
    congr 1; ext i j; by_cases hij : i = j <;> simp [ψ, hij] <;> ring
  have hdiff : f0 A - f0Sub = -MvPolynomial.C (A.normalityDepartureSq : ℂ) * (X₃ 1 * X₃ 2) *
      covalFactor (.finite (χ 0)) * covalFactor (.finite (χ 1)) +
      MvPolynomial.C (γ₂ : ℂ) * (X₃ 1 * X₃ 2) ^ 2 := by linear_combination hH
  have hψ_eq := congrArg (fun q : Polynomial ℂ ↦ q.coeff 1) (congrArg ψ hdiff)
  have hlhs_c1 : (ψ (f0 A - f0Sub)).coeff 1 = -(secondaryPoly A Abar).eval x := by
    rw [map_sub, Polynomial.coeff_sub, hψ_f0, hψ_sub, coeff_det_map_C_add_X_smul_one,
      coeff_det_map_C_add_X_smul_one, eval_secondaryPoly, ← Matrix.trace_sub, ← Matrix.mul_sub,
      ← Matrix.trace_neg, ← Matrix.mul_neg]
    congr 2; ext i j; simp; ring
  have hrhs_c1 : (ψ (-MvPolynomial.C (A.normalityDepartureSq : ℂ) * (X₃ 1 * X₃ 2) *
      covalFactor (.finite (χ 0)) * covalFactor (.finite (χ 1)) +
      MvPolynomial.C (γ₂ : ℂ) * (X₃ 1 * X₃ 2) ^ 2)).coeff 1 =
      -(A.normalityDepartureSq : ℂ) * (x - χ 0) * (x - χ 1) := by
    have hX1 : ψ (X₃ 1) = Polynomial.X := by simp [ψ, X₃]
    have hX2 : ψ (X₃ 2) = 1 := by simp [ψ, X₃]
    have hC (c : ℂ) : ψ (MvPolynomial.C c) = Polynomial.C c := by simp [ψ]
    have hcf (a : ℂ) : ψ (covalFactor (.finite a)) =
        Polynomial.C (x - a) - Polynomial.C (star a) * Polynomial.X := by
      simp only [ψ, covalFactor_finite, map_sub, map_mul, MvPolynomial.eval₂Hom_X',
        MvPolynomial.eval₂Hom_C, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_one]; ring
    simp only [map_add, map_mul, map_neg, map_pow, hC, hX1, hX2, hcf, mul_one, Polynomial.coeff_add]
    have hc1_tail : (Polynomial.C (γ₂ : ℂ) * Polynomial.X ^ 2).coeff 1 = 0 := by simp
    rw [show -Polynomial.C (A.normalityDepartureSq : ℂ) * Polynomial.X *
        (Polynomial.C (x - χ 0) - Polynomial.C (star (χ 0)) * Polynomial.X) *
        (Polynomial.C (x - χ 1) - Polynomial.C (star (χ 1)) * Polynomial.X) =
      Polynomial.X * (-Polynomial.C (A.normalityDepartureSq : ℂ) *
        ((Polynomial.C (x - χ 0) - Polynomial.C (star (χ 0)) * Polynomial.X) *
        (Polynomial.C (x - χ 1) - Polynomial.C (star (χ 1)) * Polynomial.X))) by ring,
      Polynomial.coeff_X_mul, hc1_tail, add_zero, Polynomial.coeff_zero_eq_eval_zero]
    simp only [Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X, mul_zero, sub_zero]; ring
  rw [hlhs_c1, hrhs_c1] at hψ_eq
  rw [nonNormalityTrace_one_eq_normalityDepartureSq hconj]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
  linear_combination -hψ_eq

private lemma gamma2_eq_gamma2_formula_of_coval {A Abar : Matrix (Fin 4) (Fin 4) ℂ}
    (hconj : IsConjugateMatrix A Abar) (hA : IsUnit A) {eig : Fin 4 → ℂ} {χ : Fin 2 → ℂ}
    {γ₂ : ℝ} (heig : A.charpoly.roots = Finset.univ.val.map eig)
    (hcoval : ∀ p θ : ℝ, (pedalMatrix p θ A).det =
      (∏ j : Fin 4, (pedalCoord p θ (eig j) : ℂ)) -
        ((A.normalityDepartureSq : ℂ) / 4) *
          (pedalCoord p θ (χ 0) : ℂ) * (pedalCoord p θ (χ 1) : ℂ) + (γ₂ : ℂ) / 16) :
    (γ₂ : ℂ) = gamma2_formula A Abar (χ 0) (χ 1) := by
  have hH := mvPolynomial_det_coval_fin_four hcoval
  have hf0Sub_det := f0Sub_eq_det hconj heig
  have hAAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  have hmul_char (M : Matrix (Fin 4) (Fin 4) ℂ) (x : ℂ) :
      A * (Matrix.scalar (Fin 4) x - A⁻¹ * M) = x • A - M := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, hAAinv, Matrix.one_mul,
      show Matrix.scalar (Fin 4) x = x • (1 : Matrix (Fin 4) (Fin 4) ℂ) by
        ext i j; by_cases hij : i = j <;> simp [hij, Matrix.scalar_apply],
      Matrix.mul_smul, Matrix.mul_one]
  have heval (x : ℂ) :
      A.det * (A⁻¹ * Aᴴ).charpoly.eval x - A.det * (A⁻¹ * Abar).charpoly.eval x +
        (A.normalityDepartureSq : ℂ) * (-x) * (χ 0 * x - star (χ 0)) * (χ 1 * x - star (χ 1)) -
        (γ₂ : ℂ) * (-x) ^ 2 = 0 := by
    have hv := congrArg (MvPolynomial.eval ![0, 1, -x]) hH
    have hf0_ev : MvPolynomial.eval ![0, 1, -x] (f0 A) = A.det * (A⁻¹ * Aᴴ).charpoly.eval x := by
      rw [eval_f0, Matrix.eval_charpoly, ← Matrix.det_mul, hmul_char]; congr 1; ext i j; simp; ring
    have hf0Sub_ev : MvPolynomial.eval ![0, 1, -x] (∏ j : Fin 4, covalFactor (.finite (eig j))) =
        A.det * (A⁻¹ * Abar).charpoly.eval x := by
      let φ : MvPolynomial (Fin 3) ℂ →+* ℂ := MvPolynomial.eval ![0, 1, -x]
      have hdet_ev : MvPolynomial.eval ![0, 1, -x] (∏ j : Fin 4, covalFactor (.finite (eig j))) =
          ((0 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - (1 : ℂ) • Abar - (-x) • A).det := by
        rw [hf0Sub_det, show MvPolynomial.eval ![0, 1, -x] (Matrix.det _) = φ (Matrix.det _) from
          rfl, RingHom.map_det φ]
        congr 1; ext i j; by_cases hij : i = j <;> simp [φ, hij]
      rw [hdet_ev, Matrix.eval_charpoly, ← Matrix.det_mul, hmul_char]; congr 1; ext i j; simp; ring
    have hx12 : MvPolynomial.eval ![0, 1, -x] (X₃ 1 * X₃ 2) = -x := by simp [X₃]
    have hcf (a : ℂ) : MvPolynomial.eval ![0, 1, -x] (covalFactor (.finite a)) =
        a * x - star a := by simp [covalFactor_finite]; ring
    simp only [map_sub, map_add, map_mul, map_pow, MvPolynomial.eval_C, hf0_ev, hf0Sub_ev,
      hx12, hcf] at hv
    exact hv
  let Q : Polynomial ℂ :=
    Polynomial.C A.det * (A⁻¹ * Aᴴ).charpoly - Polynomial.C A.det * (A⁻¹ * Abar).charpoly -
      Polynomial.C (A.normalityDepartureSq : ℂ) * Polynomial.X *
        (Polynomial.C (χ 0) * Polynomial.X - Polynomial.C (star (χ 0))) *
        (Polynomial.C (χ 1) * Polynomial.X - Polynomial.C (star (χ 1))) -
      Polynomial.C (γ₂ : ℂ) * Polynomial.X ^ 2
  have hQ0 : Q = 0 := polynomial_eq_zero_of_infinite_eval
    (Set.infinite_range_of_injective Complex.ofReal_injective) fun _ ⟨x, hx⟩ ↦ by
      subst hx; simpa [Q, sub_eq_add_neg] using heval (x : ℂ)
  have hc2 := congrArg (fun q : Polynomial ℂ ↦ q.coeff 2) hQ0
  have he2 (M : Matrix (Fin 4) (Fin 4) ℂ) : M.charpoly.coeff 2 = elemSymm M 2 := by
    rw [elemSymm_def, Fintype.card_fin]; norm_num
  have hmid : (Polynomial.C (A.normalityDepartureSq : ℂ) * Polynomial.X *
      (Polynomial.C (χ 0) * Polynomial.X - Polynomial.C (star (χ 0))) *
      (Polynomial.C (χ 1) * Polynomial.X - Polynomial.C (star (χ 1)))).coeff 2 =
      -(A.normalityDepartureSq : ℂ) * (χ 0 * star (χ 1) + star (χ 0) * χ 1) := by
    rw [show Polynomial.C (A.normalityDepartureSq : ℂ) * Polynomial.X *
        (Polynomial.C (χ 0) * Polynomial.X - Polynomial.C (star (χ 0))) *
        (Polynomial.C (χ 1) * Polynomial.X - Polynomial.C (star (χ 1))) =
      Polynomial.X * (Polynomial.C (A.normalityDepartureSq : ℂ) *
        (Polynomial.C (χ 0 * χ 1) * Polynomial.X ^ 2 -
          Polynomial.C (χ 0 * star (χ 1) + star (χ 0) * χ 1) * Polynomial.X +
          Polynomial.C (star (χ 0) * star (χ 1)))) by simp only [map_mul, map_add]; ring,
      Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, Polynomial.coeff_add,
      Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X]
    simp; ring
  simp only [Q, Polynomial.coeff_zero, Polynomial.coeff_sub, Polynomial.coeff_C_mul, he2,
    hmid, Polynomial.coeff_X_pow, ite_true, mul_one] at hc2
  rw [gamma2_formula_def, nonNormalityTrace_one_eq_normalityDepartureSq hconj]
  linear_combination -hc2

/-- **Corollary `4by4case` (`covalpa4`, L1771–1784)**: for every $A \in \mathbb{C}^{4\times 4}$,
$\det(p(A))$ admits the four-pole coval expansion with secondary values $\chi_0, \chi_1$ and
real invariant $\gamma_2 \in \mathbb{R}$, which coincides with `gamma2_formula A Abar (χ 0) (χ 1)`
whenever $A$ is invertible. -/
theorem coval_fin_four_covalpa4 (A : Matrix (Fin 4) (Fin 4) ℂ) :
    ∃ (eig : Fin 4 → ℂ) (χ : Fin 2 → ℂ) (γ₂ : ℝ),
      A.charpoly.roots = Finset.univ.val.map eig ∧
      (∀ (Abar : Matrix (Fin 4) (Fin 4) ℂ), IsConjugateMatrix A Abar →
        ∀ j : Fin 2, (secondaryPoly A Abar).eval (χ j) = 0) ∧
      (∀ (Abar : Matrix (Fin 4) (Fin 4) ℂ), IsConjugateMatrix A Abar → ¬ IsStarNormal A →
        (secondaryPoly A Abar).roots = {χ 0, χ 1}) ∧
      (∀ p θ : ℝ,
        (pedalMatrix p θ A).det =
          (∏ j : Fin 4, (pedalCoord p θ (eig j) : ℂ)) -
            ((A.normalityDepartureSq : ℂ) / 4) *
              (pedalCoord p θ (χ 0) : ℂ) * (pedalCoord p θ (χ 1) : ℂ) +
            (γ₂ : ℂ) / 16) ∧
      (∀ (Abar : Matrix (Fin 4) (Fin 4) ℂ), IsConjugateMatrix A Abar → IsUnit A →
        (γ₂ : ℂ) = gamma2_formula A Abar (χ 0) (χ 1)) := by
  obtain ⟨eig, χ, γ, poles, heig, _, hχ_all, hdet, _⟩ :=
    coval_expansion_maint A (by decide : 2 ≤ Fintype.card (Fin 4))
  let eig' : Fin 4 → ℂ := fun j ↦ eig (Fin.cast (by decide) j)
  let χ' : Fin 2 → ℂ := fun j ↦ χ (Fin.cast (by decide) j)
  have heig' : A.charpoly.roots = Finset.univ.val.map eig' := by simpa [eig'] using heig
  have hχ' : ∀ (Abar : Matrix (Fin 4) (Fin 4) ℂ), IsConjugateMatrix A Abar →
      ∀ j : Fin 2, (secondaryPoly A Abar).eval (χ' j) = 0 :=
    fun Abar hconj j ↦ hχ_all Abar hconj (Fin.cast (by decide) j)
  have hdet' : ∀ p θ : ℝ, (pedalMatrix p θ A).det =
      (∏ j : Fin 4, (pedalCoord p θ (eig' j) : ℂ)) - ((A.normalityDepartureSq : ℂ) / 4) *
        (pedalCoord p θ (χ' 0) : ℂ) * (pedalCoord p θ (χ' 1) : ℂ) + (γ 2 : ℂ) / 16 := by
    intro p θ
    have hpe : (∏ j : Fin (Fintype.card (Fin 4)), (pedalCoord p θ (eig j) : ℂ)) =
        ∏ j : Fin 4, (pedalCoord p θ (eig' j) : ℂ) :=
      Fintype.prod_equiv (finCongr (by decide : Fintype.card (Fin 4) = 4)) _ _ fun _ ↦ rfl
    have hpc : (∏ j : Fin (Fintype.card (Fin 4) - 2), (pedalCoord p θ (χ j) : ℂ)) =
        (pedalCoord p θ (χ' 0) : ℂ) * (pedalCoord p θ (χ' 1) : ℂ) := by
      rw [Fintype.prod_equiv (finCongr (by decide : Fintype.card (Fin 4) - 2 = 2))
        (fun j ↦ (pedalCoord p θ (χ j) : ℂ)) (fun j ↦ (pedalCoord p θ (χ' j) : ℂ)) fun _ ↦ rfl,
        Fin.prod_univ_two]
    have hrem : (∑ k ∈ Finset.Icc 2 (Fintype.card (Fin 4) / 2), ((γ k : ℂ) / (4 : ℂ) ^ k) *
        ∏ j : Fin (Fintype.card (Fin 4) - 2 * k), (pedalCoordPole p θ (poles k j) : ℂ)) =
        (γ 2 : ℂ) / 16 := by
      rw [show Finset.Icc 2 (Fintype.card (Fin 4) / 2) = {2} by decide, Finset.sum_singleton]
      have h0 : Finset.univ = (∅ : Finset (Fin (Fintype.card (Fin 4) - 2 * 2))) := by
        ext j; exact Fin.elim0 (Fin.cast (by decide) j)
      rw [Finset.prod_eq_one fun j hj ↦ by rw [h0] at hj; simp at hj]; norm_num
    rw [hdet p θ, hpe, hpc, hrem]; ring
  refine ⟨eig', χ', γ 2, heig', hχ', ?_, hdet', ?_⟩
  · intro Abar hconj hnot
    rw [secondaryPoly_eq_C_mul_roots_of_coval hconj heig' hdet', mul_assoc]
    have ht1 : nonNormalityTrace 1 A Abar ≠ 0 := by
      rw [nonNormalityTrace_one_eq_normalityDepartureSq hconj, Complex.ofReal_ne_zero]
      exact mt (Matrix.normalityDepartureSq_eq_zero_iff_isStarNormal A).mp hnot
    exact roots_C_mul_sub_two ht1 (χ' 0) (χ' 1)
  · exact fun Abar hconj hA ↦ gamma2_eq_gamma2_formula_of_coval hconj hA heig' hdet'

private lemma sum_roots_secondaryPoly_fin_four {A Abar : Matrix (Fin 4) (Fin 4) ℂ}
    (hconj : IsConjugateMatrix A Abar) (hnot : ¬ IsStarNormal A) {χp χm : ℂ}
    (hroots : (secondaryPoly A Abar).roots = {χp, χm}) :
    χp + χm = A.trace - nonNormalityTrace 2 A Abar / nonNormalityTrace 1 A Abar := by
  have ht1 : nonNormalityTrace 1 A Abar ≠ 0 := by
    rw [nonNormalityTrace_one_eq_normalityDepartureSq hconj, Complex.ofReal_ne_zero]
    exact mt (Matrix.normalityDepartureSq_eq_zero_iff_isStarNormal A).mp hnot
  have hlc : (secondaryPoly A Abar).leadingCoeff = nonNormalityTrace 1 A Abar := by
    rw [Polynomial.leadingCoeff, secondaryPoly_natDegree_eq (by decide) hconj hnot,
      secondaryPoly_coeff_top (by decide) hconj,
      nonNormalityTrace_one_eq_normalityDepartureSq hconj]
  have hsp : secondaryPoly A Abar = Polynomial.C (nonNormalityTrace 1 A Abar) *
      ((Polynomial.X - Polynomial.C χp) * (Polynomial.X - Polynomial.C χm)) := by
    have hfac := (IsAlgClosed.splits (secondaryPoly A Abar)).eq_prod_roots
    rw [hlc, hroots] at hfac; simpa [Multiset.insert_eq_cons, mul_assoc] using hfac
  have hc1 := congrArg (fun q : Polynomial ℂ ↦ q.coeff 1)
    (hsp.symm.trans (secondaryPoly_fin_four_eq hconj))
  have hlhs_c1 : (Polynomial.C (nonNormalityTrace 1 A Abar) *
      ((Polynomial.X - Polynomial.C χp) * (Polynomial.X - Polynomial.C χm))).coeff 1 =
      -(nonNormalityTrace 1 A Abar * (χp + χm)) := by
    rw [show (Polynomial.X - Polynomial.C χp) * (Polynomial.X - Polynomial.C χm) =
        Polynomial.X ^ 2 - Polynomial.C (χp + χm) * Polynomial.X + Polynomial.C (χp * χm) by
      simp only [map_add, map_mul]; ring]
    simp only [mul_add, mul_sub, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_C]; norm_num; ring
  have hrhs_c1 : (Polynomial.C (nonNormalityTrace 1 A Abar) * Polynomial.X ^ 2 -
      Polynomial.C (nonNormalityTrace 1 A Abar * A.trace - nonNormalityTrace 2 A Abar) *
        Polynomial.X +
      Polynomial.C (nonNormalityTrace 1 A Abar * elemSymm A 2 -
        nonNormalityTrace 2 A Abar * A.trace + nonNormalityTrace 3 A Abar)).coeff 1 =
      -(nonNormalityTrace 1 A Abar * A.trace - nonNormalityTrace 2 A Abar) := by
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_C]; norm_num
  rw [hlhs_c1, hrhs_c1] at hc1; field_simp [ht1]; linear_combination -hc1

private lemma upperTriangular_fin_four_centroid_identities {T Tbar : Matrix (Fin 4) (Fin 4) ℂ}
    (hT : T.IsUpperTriangular) (hconj : IsConjugateMatrix T Tbar) :
    let u₀ : Fin 4 → ℂ := ![0, T 2 3, -T 1 3, T 1 2]
    let u₁ : Fin 4 → ℂ := ![T 2 3, 0, -T 0 3, T 0 2]
    let u₂ : Fin 4 → ℂ := ![T 1 3, -T 0 3, 0, T 0 1]
    let u₃ : Fin 4 → ℂ := ![T 1 2, -T 0 2, T 0 1, 0]
    let u : Fin 4 → Fin 4 → ℂ := ![u₀, u₁, u₂, u₃]
    (∑ j : Fin 4, star (u j) ⬝ᵥ u j = 2 * nonNormalityTrace 1 T Tbar) ∧
    (∑ j : Fin 4, star (u j) ⬝ᵥ T *ᵥ u j =
      T.trace * nonNormalityTrace 1 T Tbar - nonNormalityTrace 2 T Tbar) := by
  have h10 := hT (by decide : (0 : Fin 4) < 1); have h20 := hT (by decide : (0 : Fin 4) < 2)
  have h21 := hT (by decide : (1 : Fin 4) < 2); have h30 := hT (by decide : (0 : Fin 4) < 3)
  have h31 := hT (by decide : (1 : Fin 4) < 3); have h32 := hT (by decide : (2 : Fin 4) < 3)
  have hnorm_sq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have ht1 : nonNormalityTrace 1 T Tbar =
      T 0 1 * star (T 0 1) + T 0 2 * star (T 0 2) + T 0 3 * star (T 0 3) +
        T 1 2 * star (T 1 2) + T 1 3 * star (T 1 3) + T 2 3 * star (T 2 3) := by
    rw [nonNormalityTrace_one_eq_normalityDepartureSq hconj,
      normalityDepartureSq_upperTriangular_fin_four hT]
    simp only [Complex.ofReal_add, hnorm_sq]
  have ht2 : nonNormalityTrace 2 T Tbar = (T ^ 2 * Tᴴ).trace -
      ((T 0 0) ^ 2 * star (T 0 0) + (T 1 1) ^ 2 * star (T 1 1) +
        (T 2 2) ^ 2 * star (T 2 2) + (T 3 3) ^ 2 * star (T 3 3)) := by
    rw [nonNormalityTrace_def, Matrix.mul_sub, Matrix.trace_sub,
      trace_pow_mul_isConjugateMatrix hconj, charpoly_roots_upperTriangular_fin_four hT]
    simp [Multiset.insert_eq_cons]; ring
  have htr : T.trace = T 0 0 + T 1 1 + T 2 2 + T 3 3 := by simp [Matrix.trace, Fin.sum_univ_four]
  refine ⟨?_, ?_⟩
  · rw [ht1]; simp [Fin.sum_univ_four, dotProduct]; ring
  · rw [ht1, ht2, htr]
    simp [Fin.sum_univ_four, Matrix.trace, Matrix.mul_apply, dotProduct, mulVec, pow_two,
      h10, h20, h21, h30, h31, h32]; ring

/-- Centroid inclusion (`centroid4by4`, L1787) in trace form for any non-normal $4 \times 4$
matrix: $\frac{1}{2}\left(\mathrm{tr}(A) - \frac{t_2(A)}{t_1(A)}\right) \in W(A)$. -/
theorem centroid_trace_mem_numericalRange_fin_four {A Abar : Matrix (Fin 4) (Fin 4) ℂ}
    (hconj : IsConjugateMatrix A Abar) (hnot : ¬ IsStarNormal A) :
    (A.trace - nonNormalityTrace 2 A Abar / nonNormalityTrace 1 A Abar) / 2 ∈ A.numericalRange := by
  obtain ⟨U, hU, hT⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular A
  let T : Matrix (Fin 4) (Fin 4) ℂ := star U * A * U
  let Tbar : Matrix (Fin 4) (Fin 4) ℂ := star U * Abar * U
  have hconjT : IsConjugateMatrix T Tbar := isConjugateMatrix_conj_unitary hconj hU
  have hU_right : U * star U = 1 := mem_unitaryGroup_iff.mp hU
  have hU_left : star U * U = 1 := mem_unitaryGroup_iff'.mp hU
  have hW : T.numericalRange = A.numericalRange := by
    simpa [T, star_eq_conjTranspose] using Matrix.numericalRange_conjTranspose_mul_mul_unitary hU A
  have htr_eq : T.trace = A.trace := by
    rw [show T = star U * A * U from rfl, trace_mul_cycle, hU_right, Matrix.one_mul]
  have hchar : T.charpoly = A.charpoly := by
    rw [show T = star U * A * U from rfl, Matrix.mul_assoc, Matrix.charpoly_mul_comm,
      Matrix.mul_assoc, hU_right, Matrix.mul_one]
  have ht_eq (k : ℕ) : nonNormalityTrace k T Tbar = nonNormalityTrace k A Abar := by
    rw [nonNormalityTrace_def, nonNormalityTrace_def, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.trace_sub, Matrix.trace_sub, trace_pow_mul_isConjugateMatrix hconjT,
      trace_pow_mul_isConjugateMatrix hconj, hchar]
    congr 1
    have hpow : T ^ k = star U * A ^ k * U := by
      induction k with
      | zero => simp [hU_left]
      | succ k ih =>
        rw [pow_succ, ih, pow_succ]; simp only [T, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc U (star U), hU_right, Matrix.one_mul]
    have hstar : Tᴴ = star U * Aᴴ * U := by simp [T, star_eq_conjTranspose, Matrix.mul_assoc]
    calc (T ^ k * Tᴴ).trace = (star U * (A ^ k * Aᴴ) * U).trace := by
          congr 1; rw [hpow, hstar]; simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc U (star U), hU_right, Matrix.one_mul]
      _ = (A ^ k * Aᴴ).trace := by rw [trace_mul_cycle, hU_right, Matrix.one_mul]
  rw [← hW, ← htr_eq, ← ht_eq 1, ← ht_eq 2]
  have ht1_pos : 0 < A.normalityDepartureSq := lt_of_le_of_ne (Matrix.normalityDepartureSq_nonneg A)
    (Ne.symm (mt (Matrix.normalityDepartureSq_eq_zero_iff_isStarNormal A).mp hnot))
  have ht1_real : nonNormalityTrace 1 T Tbar = (A.normalityDepartureSq : ℂ) := by
    rw [ht_eq 1, nonNormalityTrace_one_eq_normalityDepartureSq hconj]
  have ht1_ne : nonNormalityTrace 1 T Tbar ≠ 0 := by
    rw [ht1_real, Complex.ofReal_ne_zero]; exact ht1_pos.ne'
  let u₀ : Fin 4 → ℂ := ![0, T 2 3, -T 1 3, T 1 2]
  let u₁ : Fin 4 → ℂ := ![T 2 3, 0, -T 0 3, T 0 2]
  let u₂ : Fin 4 → ℂ := ![T 1 3, -T 0 3, 0, T 0 1]
  let u₃ : Fin 4 → ℂ := ![T 1 2, -T 0 2, T 0 1, 0]
  let u : Fin 4 → Fin 4 → ℂ := ![u₀, u₁, u₂, u₃]
  obtain ⟨hu_norm, hu_ray⟩ := upperTriangular_fin_four_centroid_identities hT hconjT
  change ∑ j : Fin 4, star (u j) ⬝ᵥ u j = 2 * nonNormalityTrace 1 T Tbar at hu_norm
  change ∑ j : Fin 4, star (u j) ⬝ᵥ T *ᵥ u j =
    T.trace * nonNormalityTrace 1 T Tbar - nonNormalityTrace 2 T Tbar at hu_ray
  let s : Finset (Fin 4) := Finset.univ.filter fun j ↦ u j ≠ 0
  have hudot (j : Fin 4) : star (u j) ⬝ᵥ u j = ((∑ i : Fin 4, ‖u j i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, ← Complex.ofReal_sum]
  let w : Fin 4 → ℝ := fun j ↦ (star (u j) ⬝ᵥ u j).re / (2 * A.normalityDepartureSq)
  let z : Fin 4 → ℂ := fun j ↦ (star (u j) ⬝ᵥ T *ᵥ u j) / (star (u j) ⬝ᵥ u j)
  have hw_nn : ∀ j ∈ s, 0 ≤ w j := fun j _ ↦ by
    dsimp only [w]; rw [hudot, Complex.ofReal_re]
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
  have hw_sum : ∑ j ∈ s, w j = 1 := by
    have hzero : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ u j ≠ 0), (star (u j) ⬝ᵥ u j).re = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [not_not.mp (Finset.mem_filter.mp hj).2]
    have hs_eq : ∑ j ∈ s, (star (u j) ⬝ᵥ u j).re = ∑ j : Fin 4, (star (u j) ⬝ᵥ u j).re := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ u j ≠ 0), hzero, add_zero]
    have hre := congrArg Complex.re hu_norm
    rw [Complex.re_sum, ht1_real, show (2 * (A.normalityDepartureSq : ℂ)).re =
      2 * A.normalityDepartureSq by simp] at hre
    simp only [w, ← Finset.sum_div, hs_eq, hre]; exact div_self (by positivity)
  have hz_mem : ∀ j ∈ s, z j ∈ T.numericalRange := fun j hj ↦
    (mem_numericalRange_iff_rayleighQuotient T (z j)).mpr ⟨u j, (Finset.mem_filter.mp hj).2, rfl⟩
  have hconv : ∑ j ∈ s, w j • z j ∈ T.numericalRange :=
    (Matrix.convex_numericalRange T).sum_mem hw_nn hw_sum hz_mem
  have hsum_eq : ∑ j ∈ s, w j • z j =
      (T.trace - nonNormalityTrace 2 T Tbar / nonNormalityTrace 1 T Tbar) / 2 := by
    have hterm : ∀ j ∈ s, w j • z j =
        (star (u j) ⬝ᵥ T *ᵥ u j) / (2 * nonNormalityTrace 1 T Tbar) := fun j hj ↦ by
      have hj_ne : u j ≠ 0 := (Finset.mem_filter.mp hj).2
      have hdot_ne : star (u j) ⬝ᵥ u j ≠ 0 := by
        rw [hudot, Complex.ofReal_ne_zero]
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hj_ne
        exact (lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hi))
          (Finset.single_le_sum (f := fun l ↦ ‖u j l‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
            (Finset.mem_univ i))).ne'
      have hw_coe : (w j : ℂ) = (star (u j) ⬝ᵥ u j) / (2 * nonNormalityTrace 1 T Tbar) := by
        dsimp only [w]
        rw [hudot, Complex.ofReal_re, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
          ← ht1_real]
      rw [Complex.real_smul, hw_coe]; dsimp only [z]; field_simp [hdot_ne]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
    have hzero : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ u j ≠ 0), star (u j) ⬝ᵥ T *ᵥ u j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [not_not.mp (Finset.mem_filter.mp hj).2]
    have hs_ray : ∑ j ∈ s, star (u j) ⬝ᵥ T *ᵥ u j = ∑ j : Fin 4, star (u j) ⬝ᵥ T *ᵥ u j := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ u j ≠ 0), hzero, add_zero]
    rw [hs_ray, hu_ray]; field_simp [ht1_ne]
  exact hsum_eq ▸ hconv

/-- **Centroid inclusion (`centroid4by4`, L1787)**: whenever $A \in \mathbb{C}^{4\times 4}$ is
not normal, the midpoint $\frac{\chi_+ + \chi_-}{2}$ of the two secondary values belongs to the
numerical range $W(A)$. -/
theorem centroid_mem_numericalRange_fin_four {A Abar : Matrix (Fin 4) (Fin 4) ℂ}
    (hconj : IsConjugateMatrix A Abar) (hnot : ¬ IsStarNormal A) {χp χm : ℂ}
    (hroots : (secondaryPoly A Abar).roots = {χp, χm}) :
    (χp + χm) / 2 ∈ A.numericalRange := by
  rw [sum_roots_secondaryPoly_fin_four hconj hnot hroots]
  exact centroid_trace_mem_numericalRange_fin_four hconj hnot

/-- **Case-1 erratum disproof for `centroid4by4` (L1787)**: without the non-normality hypothesis
$t_1(A) \neq 0$, a normal matrix such as $A = 0$ has `secondaryPoly A Abar = 0`, so $\chi_+ =
\chi_- = 1$ are roots of the secondary equation with $(\chi_+ + \chi_-)/2 = 1 \notin W(0) =
\{0\}$. -/
theorem centroid4by4_normal_disproof :
    let A : Matrix (Fin 4) (Fin 4) ℂ := 0
    ∀ Abar : Matrix (Fin 4) (Fin 4) ℂ, IsConjugateMatrix A Abar →
      ∃ χp χm : ℂ,
        (secondaryPoly A Abar).eval χp = 0 ∧
        (secondaryPoly A Abar).eval χm = 0 ∧
        (χp + χm) / 2 ∉ A.numericalRange := by
  intro A Abar hconj
  have hnorm : IsStarNormal A := ⟨by simp [A]⟩
  have hsec : secondaryPoly A Abar = 0 := secondaryPoly_eq_zero_of_isStarNormal hnorm hconj
  refine ⟨1, 1, by simp [hsec], by simp [hsec], fun hmem ↦ ?_⟩
  norm_num at hmem

end FourByFourCase

/-! ### Example `4by4counterexample` ($A_4$, L1833–1859) -/

section CounterexampleA4

/-- The $4 \times 4$ upper-triangular counterexample matrix $A_4$ of Section 4.3 (L1837–1842). -/
def A4_matrix : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1 - Complex.I, 0, -2 - Complex.I, 2 + Complex.I;
     0, -1 - Complex.I, 1, -Complex.I;
     0, 0, 1, 2 - 2 * Complex.I;
     0, 0, 0, -1]

/-- Definitional expansion of `A4_matrix`. -/
theorem A4_matrix_def :
    A4_matrix =
      !![1 - Complex.I, 0, -2 - Complex.I, 2 + Complex.I;
         0, -1 - Complex.I, 1, -Complex.I;
         0, 0, 1, 2 - 2 * Complex.I;
         0, 0, 0, -1] := by rfl

theorem A4_matrix_isUpperTriangular : A4_matrix.IsUpperTriangular := by
  intro i j hji
  fin_cases i <;> fin_cases j <;> simp_all [A4_matrix_def]

/-- Eigenvalues of `A4_matrix` are `1 - I`, `-1 - I`, `1`, and `-1` (L1844). -/
theorem A4_charpoly_roots :
    A4_matrix.charpoly.roots = {1 - Complex.I, -1 - Complex.I, 1, -1} := by
  rw [charpoly_roots_upperTriangular_fin_four A4_matrix_isUpperTriangular]
  simp [A4_matrix_def]

theorem A4_normalityDepartureSq : A4_matrix.normalityDepartureSq = 20 := by
  rw [normalityDepartureSq_upperTriangular_fin_four A4_matrix_isUpperTriangular]
  have hsq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  simp only [hsq, A4_matrix_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  norm_num

theorem A4_matrix_not_isStarNormal : ¬ IsStarNormal A4_matrix := by
  rw [← Matrix.normalityDepartureSq_eq_zero_iff_isStarNormal, A4_normalityDepartureSq]
  norm_num

/-- Secondary polynomial of `A4_matrix` (L1845–1846): $20(x^2 + 2i x - 2)$. -/
theorem secondaryPoly_A4_matrix {Abar : Matrix (Fin 4) (Fin 4) ℂ}
    (hconj : IsConjugateMatrix A4_matrix Abar) :
    secondaryPoly A4_matrix Abar =
      Polynomial.C 20 * (Polynomial.X ^ 2 + Polynomial.C (2 * Complex.I) * Polynomial.X - 2) := by
  have he1 : elemSymm A4_matrix 1 = -2 * Complex.I := by
    rw [elemSymm_one]; simp [A4_matrix_def, Matrix.trace, Fin.sum_univ_four]; ring
  have he2 : elemSymm A4_matrix 2 = -3 := by
    rw [elemSymm_two_upperTriangular_fin_four A4_matrix_isUpperTriangular]
    apply Complex.ext <;> simp [A4_matrix_def]; norm_num
  have hsq : A4_matrix ^ 2 =
      !![-2 * Complex.I, 0, -5, -5; 0, 2 * Complex.I, -Complex.I, 1; 0, 0, 1, 0; 0, 0, 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [A4_matrix_def, pow_two, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have hcu : A4_matrix ^ 3 =
      !![-2 - 2 * Complex.I, 0, -7 + 4 * Complex.I, -3 + 6 * Complex.I;
         0, 2 - 2 * Complex.I, Complex.I, -1 - 2 * Complex.I;
         0, 0, 1, 2 - 2 * Complex.I; 0, 0, 0, -1] := by
    rw [pow_succ, hsq]; ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [A4_matrix_def, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have ht1 : nonNormalityTrace 1 A4_matrix Abar = 20 := by
    rw [nonNormalityTrace_one_eq_normalityDepartureSq hconj, A4_normalityDepartureSq]; norm_num
  have ht2 : nonNormalityTrace 2 A4_matrix Abar = 0 := by
    rw [nonNormalityTrace_def, Matrix.mul_sub, Matrix.trace_sub,
      trace_pow_mul_isConjugateMatrix hconj, A4_charpoly_roots, trace_mul_fin_four, hsq]
    apply Complex.ext <;>
      simp [Fin.sum_univ_four, A4_matrix_def, Multiset.insert_eq_cons, pow_two]; norm_num
  have ht3 : nonNormalityTrace 3 A4_matrix Abar = 20 := by
    rw [nonNormalityTrace_def, Matrix.mul_sub, Matrix.trace_sub,
      trace_pow_mul_isConjugateMatrix hconj, A4_charpoly_roots, trace_mul_fin_four, hcu]
    apply Complex.ext <;>
      simp [Fin.sum_univ_four, A4_matrix_def, Multiset.insert_eq_cons, pow_succ] <;> norm_num
  rw [secondaryPoly_fin_four_eq hconj, ht1, ht2, ht3, ← elemSymm_one A4_matrix, he1, he2]
  apply Polynomial.funext; intro x
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_ofNat, pow_two]
  apply Complex.ext <;> simp <;> ring

/-- Secondary values of `A4_matrix` are `1 - I` and `-1 - I`, coinciding with two of its
eigenvalues (L1844). -/
theorem secondaryPoly_A4_matrix_roots {Abar : Matrix (Fin 4) (Fin 4) ℂ}
    (hconj : IsConjugateMatrix A4_matrix Abar) :
    (secondaryPoly A4_matrix Abar).roots = {1 - Complex.I, -1 - Complex.I} := by
  rw [secondaryPoly_A4_matrix hconj]
  have hfac : Polynomial.X ^ 2 + Polynomial.C (2 * Complex.I) * Polynomial.X - 2 =
      (Polynomial.X - Polynomial.C (1 - Complex.I)) *
        (Polynomial.X - Polynomial.C (-1 - Complex.I)) := by
    apply Polynomial.funext; intro x
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_ofNat, pow_two]
    apply Complex.ext <;> simp <;> ring
  rw [hfac]; exact roots_C_mul_sub_two (by norm_num) _ _

/-- Non-symmetry of $W(A_4)$ under complex conjugation (L1848–1852):
there exists $z \in W(A_4)$ with $\mathrm{Im}(z) > 2.2$, whereas every $z \in W(A_4)$ satisfies
$\mathrm{Im}(z) \ge -2.15$. -/
theorem A4_numericalRange_not_real_symmetric :
    (∃ z ∈ A4_matrix.numericalRange, (22 / 10 : ℝ) < z.im) ∧
    (∀ z ∈ A4_matrix.numericalRange, -(43 / 20 : ℝ) ≤ z.im) ∧
    ¬ (∀ z ∈ A4_matrix.numericalRange, star z ∈ A4_matrix.numericalRange) := by
  have hupper : ∃ z ∈ A4_matrix.numericalRange, (22 / 10 : ℝ) < z.im := by
    let u : Fin 4 → ℂ := ![-1 + 9 * Complex.I, 2 - 4 * Complex.I, 14, -10 + 10 * Complex.I]
    have hu : u ≠ 0 := fun h0 ↦ by have h2 := congrFun h0 2; simp [u] at h2
    have huu : star u ⬝ᵥ u = 498 := by
      apply Complex.ext <;> simp [dotProduct, Fin.sum_univ_four, u] <;> norm_num
    have huAu : (star u ⬝ᵥ A4_matrix *ᵥ u).im = 1100 := by
      simp [dotProduct, mulVec, Fin.sum_univ_four, u, A4_matrix_def]; norm_num
    refine ⟨(star u ⬝ᵥ A4_matrix *ᵥ u) / (star u ⬝ᵥ u),
      (mem_numericalRange_iff_rayleighQuotient A4_matrix _).mpr ⟨u, hu, rfl⟩, ?_⟩
    rw [huu, show (498 : ℂ) = ((498 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im, huAu]; norm_num
  have hlower : ∀ z ∈ A4_matrix.numericalRange, -(43 / 20 : ℝ) ≤ z.im := by
    have hpsd : (pedalMatrix (43 / 20) 0 A4_matrix).PosSemidef := by
      refine (Matrix.posSemidef_iff_dotProduct_mulVec).mpr
        ⟨isHermitian_pedalMatrix (43 / 20) 0 A4_matrix, fun u ↦ ?_⟩
      have hquad : star u ⬝ᵥ (pedalMatrix (43 / 20) 0 A4_matrix) *ᵥ u =
          ((23 / 20 : ℝ) *
            Complex.normSq (u 0 + ((-10 + 20 * Complex.I) / 23) * (u 2 - u 3)) +
          (23 / 20 : ℝ) * Complex.normSq (u 1 + (-10 / 23 : ℂ) * (Complex.I * u 2 + u 3)) +
          (389 / 460 : ℝ) * Complex.normSq (u 2 + ((40 - 360 * Complex.I) / 389) * u 3) +
          (20121 / 178940 : ℝ) * Complex.normSq (u 3) : ℂ) := by
        apply Complex.ext
        · simp [pedalMatrix_def, dotProduct, mulVec, Fin.sum_univ_four, A4_matrix_def,
            Complex.normSq_apply]; ring
        · simp [pedalMatrix_def, dotProduct, mulVec, Fin.sum_univ_four, A4_matrix_def]; ring
      rw [hquad, Complex.nonneg_iff]
      refine ⟨?_, by simp⟩
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero]
      nlinarith [Complex.normSq_nonneg (u 0 + ((-10 + 20 * Complex.I) / 23) * (u 2 - u 3)),
        Complex.normSq_nonneg (u 1 + (-10 / 23 : ℂ) * (Complex.I * u 2 + u 3)),
        Complex.normSq_nonneg (u 2 + ((40 - 360 * Complex.I) / 389) * u 3),
        Complex.normSq_nonneg (u 3)]
    intro z hz
    have hcoord := (posSemidef_pedalMatrix_iff_forall_numericalRange (43 / 20) 0 A4_matrix).mp
      hpsd z hz
    rw [pedalCoord_def, Real.cos_zero, Real.sin_zero] at hcoord; linarith
  refine ⟨hupper, hlower, fun hsym ↦ ?_⟩
  obtain ⟨z, hz_mem, hz_im⟩ := hupper
  have hbot := hlower (star z) (hsym z hz_mem)
  simp only [Complex.star_def, Complex.conj_im] at hbot; linarith

/-- Non-factorization of $\det(p(A_4))$ as an ellipse with foci $\pm 1$ times the remaining
eigenvalues $p(1 - i) p(-1 - i)$ (L1848–1852). -/
theorem A4_det_not_ellipse_times_roots :
    ¬ ∃ L : ℝ, ∀ p θ : ℝ,
      (pedalMatrix p θ A4_matrix).det =
        ((pedalCoord p θ 1 * pedalCoord p θ (-1) - L ^ 2 : ℝ) : ℂ) *
          (pedalCoord p θ (1 - Complex.I) : ℂ) * (pedalCoord p θ (-1 - Complex.I) : ℂ) := by
  rintro ⟨L, hL⟩
  have h10 := hL 1 0
  have hpc : pedalCoord 1 0 (1 - Complex.I) = 0 := by
    rw [pedalCoord_def, Real.cos_zero, Real.sin_zero]; simp
  have hmat : pedalMatrix 1 0 A4_matrix =
      !![0, 0, -1 / 2 + Complex.I, 1 / 2 - Complex.I; 0, 0, -Complex.I / 2, -1 / 2;
         -1 / 2 - Complex.I, Complex.I / 2, 1, -1 - Complex.I;
         1 / 2 + Complex.I, -1 / 2, -1 + Complex.I, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [pedalMatrix_def, A4_matrix_def] <;> norm_num
  have hdet : (pedalMatrix 1 0 A4_matrix).det = 5 / 8 := by
    rw [hmat, Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp only [Matrix.submatrix_apply, Matrix.det_fin_three, Fin.succAbove]
    apply Complex.ext <;> simp <;> norm_num
  rw [hpc, Complex.ofReal_zero, hdet] at h10; norm_num at h10

end CounterexampleA4

/-! ### Definition `innerConic`, Corollary `innerlines4`, Example `A3_matrix` (L1861–1893) -/

section InnerConic

/-- A line `(p, θ)` satisfies the $4 \times 4$ inner conic equation (L1864) when
$t_1(A) p(\chi_+) p(\chi_-) = \gamma_2 / 4$. -/
def IsInnerConicLine (A : Matrix (Fin 4) (Fin 4) ℂ) (χp χm : ℂ) (γ₂ : ℝ) (p θ : ℝ) : Prop :=
  A.normalityDepartureSq * pedalCoord p θ χp * pedalCoord p θ χm = γ₂ / 4

/-- Definitional expansion of `IsInnerConicLine`. -/
theorem isInnerConicLine_def (A : Matrix (Fin 4) (Fin 4) ℂ) (χp χm : ℂ) (γ₂ p θ : ℝ) :
    IsInnerConicLine A χp χm γ₂ p θ =
      (A.normalityDepartureSq * pedalCoord p θ χp * pedalCoord p θ χm = γ₂ / 4) := by rfl

@[simp]
theorem isInnerConicLine_iff {A : Matrix (Fin 4) (Fin 4) ℂ} {χp χm : ℂ} {γ₂ p θ : ℝ} :
    IsInnerConicLine A χp χm γ₂ p θ ↔
      A.normalityDepartureSq * pedalCoord p θ χp * pedalCoord p θ χm = γ₂ / 4 := by rfl

/-- **Corollary `innerlines4` (L1868–1874)**: any tangent line `(p, θ)` to the inner conic of $A$
that passes through an eigenvalue $\lambda_j$ satisfies $\det(p(A)) = 0$. -/
theorem innerlines4 {A : Matrix (Fin 4) (Fin 4) ℂ} {eig : Fin 4 → ℂ} {χ : Fin 2 → ℂ}
    {γ₂ : ℝ}
    (hcoval : ∀ p θ : ℝ,
      (pedalMatrix p θ A).det =
        (∏ j : Fin 4, (pedalCoord p θ (eig j) : ℂ)) -
          ((A.normalityDepartureSq : ℂ) / 4) *
            (pedalCoord p θ (χ 0) : ℂ) * (pedalCoord p θ (χ 1) : ℂ) +
          (γ₂ : ℂ) / 16)
    {p θ : ℝ} (hconic : IsInnerConicLine A (χ 0) (χ 1) γ₂ p θ)
    {j : Fin 4} (hj : pedalCoord p θ (eig j) = 0) :
    (pedalMatrix p θ A).det = 0 := by
  rw [hcoval p θ]
  have hprod : (∏ k : Fin 4, (pedalCoord p θ (eig k) : ℂ)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
  have hconic_c : ((A.normalityDepartureSq : ℂ) / 4) *
      (pedalCoord p θ (χ 0) : ℂ) * (pedalCoord p θ (χ 1) : ℂ) = (γ₂ : ℂ) / 16 := by
    have hr := congrArg (fun r : ℝ ↦ (r : ℂ) / 4) (isInnerConicLine_iff.mp hconic)
    push_cast at hr; linear_combination hr
  rw [hprod, hconic_c]; ring

/-- The $4 \times 4$ upper-triangular example matrix $A_3$ of Section 4.3 (L1878–1884). -/
def A3_matrix : Matrix (Fin 4) (Fin 4) ℂ :=
  !![-33 / 10 - (21 / 10) * Complex.I, 79 / 30 - (14 / 5) * Complex.I,
       9 / 5 + (77 / 30) * Complex.I, -11 / 6 + (19 / 6) * Complex.I;
     0, 17 / 15 - (89 / 30) * Complex.I,
       11 / 6 + (23 / 10) * Complex.I, 7 / 5 + (19 / 30) * Complex.I;
     0, 0, 12 / 5 - (1 / 10) * Complex.I, 23 / 10 - (5 / 2) * Complex.I;
     0, 0, 0, 16 / 5 + (13 / 5) * Complex.I]

/-- Definitional expansion of `A3_matrix`. -/
theorem A3_matrix_def :
    A3_matrix =
      !![-33 / 10 - (21 / 10) * Complex.I, 79 / 30 - (14 / 5) * Complex.I,
           9 / 5 + (77 / 30) * Complex.I, -11 / 6 + (19 / 6) * Complex.I;
         0, 17 / 15 - (89 / 30) * Complex.I,
           11 / 6 + (23 / 10) * Complex.I, 7 / 5 + (19 / 30) * Complex.I;
         0, 0, 12 / 5 - (1 / 10) * Complex.I, 23 / 10 - (5 / 2) * Complex.I;
         0, 0, 0, 16 / 5 + (13 / 5) * Complex.I] := by rfl

theorem A3_matrix_isUpperTriangular : A3_matrix.IsUpperTriangular := by
  intro i j hji; fin_cases i <;> fin_cases j <;> simp_all [A3_matrix_def]

theorem A3_charpoly_roots :
    A3_matrix.charpoly.roots =
      {-33 / 10 - (21 / 10) * Complex.I, 17 / 15 - (89 / 30) * Complex.I,
        12 / 5 - (1 / 10) * Complex.I, 16 / 5 + (13 / 5) * Complex.I} := by
  rw [charpoly_roots_upperTriangular_fin_four A3_matrix_isUpperTriangular]; simp [A3_matrix_def]

theorem A3_matrix_not_isStarNormal : ¬ IsStarNormal A3_matrix := by
  intro hnorm
  have hdep := (Matrix.normalityDepartureSq_eq_zero_iff_isStarNormal A3_matrix).mpr hnorm
  rw [normalityDepartureSq_upperTriangular_fin_four A3_matrix_isUpperTriangular] at hdep
  have h01 : ‖A3_matrix 0 1‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖A3_matrix 0 1‖, sq_nonneg ‖A3_matrix 0 2‖, sq_nonneg ‖A3_matrix 0 3‖,
      sq_nonneg ‖A3_matrix 1 2‖, sq_nonneg ‖A3_matrix 1 3‖, sq_nonneg ‖A3_matrix 2 3‖]
  have hre := congrArg Complex.re (norm_eq_zero.mp (sq_eq_zero_iff.mp h01))
  simp [A3_matrix_def] at hre

end InnerConic

/-! ### Two-Ellipse Block Matrices (`twoellipsenumrange`, `twoellipsenumrangea`) & Errata -/

section TwoEllipseExamples

/-- A $2 \times 2$ upper-triangular block with eigenvalues `lam1, lam2` and off-diagonal entry `c`.
-/
def twoEllipseBlock (lam1 lam2 : ℂ) (c : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![lam1, (c : ℂ); 0, lam2]

/-- Definitional expansion of `twoEllipseBlock`. -/
theorem twoEllipseBlock_def (lam1 lam2 : ℂ) (c : ℝ) :
    twoEllipseBlock lam1 lam2 c = !![lam1, (c : ℂ); 0, lam2] := by rfl

/-- The $4 \times 4$ block-diagonal matrix of `twoellipsenumrange` (L1897–1902):
direct sum of `twoEllipseBlock lam1 lam2 a` and `twoEllipseBlock lam3 lam4 b`. -/
def twoEllipseMatrix (lam1 lam2 lam3 lam4 : ℂ) (a b : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![lam1, (a : ℂ), 0, 0;
     0, lam2, 0, 0;
     0, 0, lam3, (b : ℂ);
     0, 0, 0, lam4]

/-- Definitional expansion of `twoEllipseMatrix`. -/
theorem twoEllipseMatrix_def (lam1 lam2 lam3 lam4 : ℂ) (a b : ℝ) :
    twoEllipseMatrix lam1 lam2 lam3 lam4 a b =
      !![lam1, (a : ℂ), 0, 0;
         0, lam2, 0, 0;
         0, 0, lam3, (b : ℂ);
         0, 0, 0, lam4] := by rfl

theorem twoEllipseMatrix_isUpperTriangular (lam1 lam2 lam3 lam4 : ℂ) (a b : ℝ) :
    (twoEllipseMatrix lam1 lam2 lam3 lam4 a b).IsUpperTriangular := by
  intro i j hji; fin_cases i <;> fin_cases j <;> simp_all [twoEllipseMatrix_def]

theorem charpoly_roots_twoEllipseMatrix (lam1 lam2 lam3 lam4 : ℂ) (a b : ℝ) :
    (twoEllipseMatrix lam1 lam2 lam3 lam4 a b).charpoly.roots = {lam1, lam2, lam3, lam4} := by
  rw [charpoly_roots_upperTriangular_fin_four (twoEllipseMatrix_isUpperTriangular _ _ _ _ _ _)]
  simp [twoEllipseMatrix_def]

private lemma det_pedalMatrix_twoEllipseBlock (lam1 lam2 : ℂ) (c p θ : ℝ) :
    (pedalMatrix p θ (twoEllipseBlock lam1 lam2 c)).det =
      ((pedalCoord p θ lam1 * pedalCoord p θ lam2 - c ^ 2 / 4 : ℝ) : ℂ) := by
  have htri : (twoEllipseBlock lam1 lam2 c).IsUpperTriangular := by
    intro i j hji; fin_cases i <;> fin_cases j <;> simp_all [twoEllipseBlock_def]
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ unitaryGroup (Fin 2) ℂ := Submonoid.one_mem _
  have hroots : (twoEllipseBlock lam1 lam2 c).charpoly.roots = {lam1, lam2} := by
    have hr := Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular h1
      (by simpa using htri)
    simpa [Fin.univ_succ, Multiset.insert_eq_cons, twoEllipseBlock_def] using hr
  have hdep : (twoEllipseBlock lam1 lam2 c).normalityDepartureSq = c ^ 2 := by
    have hs := Matrix.normalityDepartureSq_eq_sum_strictUpper h1 (by simpa using htri)
    have hfilt : (Finset.univ.filter (fun p : Fin 2 × Fin 2 ↦ p.1 < p.2)) = {(0, 1)} := by
      ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> decide
    rw [hs, hfilt, Finset.sum_singleton]; simp [twoEllipseBlock_def]
  rw [det_pedalMatrix_fin_two p θ _ hroots, hdep]; push_cast; ring

/-- Exact determinant factorization (repair of L1906) for `twoEllipseMatrix`:
$\det(p(A)) = (p(\lambda_1)p(\lambda_2) - a^2/4)(p(\lambda_3)p(\lambda_4) - b^2/4)$. -/
theorem det_pedalMatrix_twoEllipseMatrix (lam1 lam2 lam3 lam4 : ℂ) (a b p θ : ℝ) :
    (pedalMatrix p θ (twoEllipseMatrix lam1 lam2 lam3 lam4 a b)).det =
      ((pedalCoord p θ lam1 * pedalCoord p θ lam2 - a ^ 2 / 4 : ℝ) : ℂ) *
        ((pedalCoord p θ lam3 * pedalCoord p θ lam4 - b ^ 2 / 4 : ℝ) : ℂ) := by
  let e : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
  let M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ := Matrix.fromBlocks
    (pedalMatrix p θ (twoEllipseBlock lam1 lam2 a)) 0 0
    (pedalMatrix p θ (twoEllipseBlock lam3 lam4 b))
  have hl0 : e (Sum.inl 0) = 0 := rfl; have hl1 : e (Sum.inl 1) = 1 := rfl
  have hr0 : e (Sum.inr 0) = 2 := rfl; have hr1 : e (Sum.inr 1) = 3 := rfl
  have hre : Matrix.reindex e.symm e.symm
      (pedalMatrix p θ (twoEllipseMatrix lam1 lam2 lam3 lam4 a b)) = M := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.reindex_apply, Equiv.symm_symm, hl0, hl1, hr0, hr1,
        pedalMatrix_def, twoEllipseMatrix_def, twoEllipseBlock_def]
  rw [← Matrix.det_reindex_self e.symm, hre]
  dsimp only [M]; rw [Matrix.det_fromBlocks_zero₂₁, det_pedalMatrix_twoEllipseBlock,
    det_pedalMatrix_twoEllipseBlock]

/-- Numerical range of `twoEllipseMatrix` equals the convex hull of the numerical ranges of its
two $2 \times 2$ elliptical blocks (L1904). -/
theorem numericalRange_twoEllipseMatrix (lam1 lam2 lam3 lam4 : ℂ) (a b : ℝ) :
    (twoEllipseMatrix lam1 lam2 lam3 lam4 a b).numericalRange =
      convexHull ℝ
        ((twoEllipseBlock lam1 lam2 a).numericalRange ∪
          (twoEllipseBlock lam3 lam4 b).numericalRange) := by
  let A := twoEllipseMatrix lam1 lam2 lam3 lam4 a b
  let B₁ := twoEllipseBlock lam1 lam2 a; let B₂ := twoEllipseBlock lam3 lam4 b
  have hB₁_sub : A.submatrix (Fin.castAdd 2) (Fin.castAdd 2) = B₁ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B₁, twoEllipseMatrix_def, twoEllipseBlock_def]
  have hB₂_sub : A.submatrix (Fin.natAdd 2) (Fin.natAdd 2) = B₂ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B₂, twoEllipseMatrix_def, twoEllipseBlock_def]
  have h1 : B₁.numericalRange ⊆ A.numericalRange := hB₁_sub ▸
    Matrix.numericalRange_submatrix_subset A ⟨Fin.castAdd 2, Fin.castAdd_injective 2 2⟩
  have h2 : B₂.numericalRange ⊆ A.numericalRange := hB₂_sub ▸
    Matrix.numericalRange_submatrix_subset A
      (⟨Fin.natAdd 2, Fin.natAdd_injective 2 2⟩ : Fin 2 ↪ Fin 4)
  refine le_antisymm ?_ (convexHull_min (Set.union_subset h1 h2) (Matrix.convex_numericalRange A))
  intro z hz
  obtain ⟨u, hu, rfl⟩ := (mem_numericalRange_iff_rayleighQuotient A z).mp hz
  let u₁ : Fin 2 → ℂ := fun i ↦ u (Fin.castAdd 2 i)
  let u₂ : Fin 2 → ℂ := fun i ↦ u (Fin.natAdd 2 i)
  have hdot_split : star u ⬝ᵥ u = star u₁ ⬝ᵥ u₁ + star u₂ ⬝ᵥ u₂ := by
    simp [dotProduct, Fin.sum_univ_four, Fin.sum_univ_two, u₁, u₂]; ring
  have hquad_split : star u ⬝ᵥ A *ᵥ u = star u₁ ⬝ᵥ B₁ *ᵥ u₁ + star u₂ ⬝ᵥ B₂ *ᵥ u₂ := by
    simp [dotProduct, mulVec, Fin.sum_univ_four, Fin.sum_univ_two, u₁, u₂, A, B₁, B₂,
      twoEllipseMatrix_def, twoEllipseBlock_def]; ring
  have hudot_re (k : Fin 2 → ℂ) : star k ⬝ᵥ k = ((∑ i : Fin 2, ‖k i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, ← Complex.ofReal_sum]
  have hu_pos (k : Fin 2 → ℂ) (hk : k ≠ 0) : 0 < ∑ i : Fin 2, ‖k i‖ ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
    exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hi))
      (Finset.single_le_sum (f := fun j ↦ ‖k j‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
  by_cases h1_zero : u₁ = 0
  · have h2_ne : u₂ ≠ 0 := fun h2_zero ↦ hu (funext fun i ↦ by
      fin_cases i <;> [exact congrFun h1_zero 0; exact congrFun h1_zero 1;
        exact congrFun h2_zero 0; exact congrFun h2_zero 1])
    rw [show (star u ⬝ᵥ A *ᵥ u) / (star u ⬝ᵥ u) = (star u₂ ⬝ᵥ B₂ *ᵥ u₂) / (star u₂ ⬝ᵥ u₂) by
      rw [hdot_split, hquad_split, h1_zero]; simp]
    exact subset_convexHull ℝ _ (Set.mem_union_right _
      ((mem_numericalRange_iff_rayleighQuotient B₂ _).mpr ⟨u₂, h2_ne, rfl⟩))
  · by_cases h2_zero : u₂ = 0
    · rw [show (star u ⬝ᵥ A *ᵥ u) / (star u ⬝ᵥ u) = (star u₁ ⬝ᵥ B₁ *ᵥ u₁) / (star u₁ ⬝ᵥ u₁) by
        rw [hdot_split, hquad_split, h2_zero]; simp]
      exact subset_convexHull ℝ _ (Set.mem_union_left _
        ((mem_numericalRange_iff_rayleighQuotient B₁ _).mpr ⟨u₁, h1_zero, rfl⟩))
    · let r₁ : ℝ := ∑ i : Fin 2, ‖u₁ i‖ ^ 2; let r₂ : ℝ := ∑ i : Fin 2, ‖u₂ i‖ ^ 2
      have hr₁_pos : 0 < r₁ := hu_pos u₁ h1_zero; have hr₂_pos : 0 < r₂ := hu_pos u₂ h2_zero
      have hr_pos : 0 < r₁ + r₂ := add_pos hr₁_pos hr₂_pos
      let t₁ : ℝ := r₁ / (r₁ + r₂); let t₂ : ℝ := r₂ / (r₁ + r₂)
      let z₁ : ℂ := (star u₁ ⬝ᵥ B₁ *ᵥ u₁) / (star u₁ ⬝ᵥ u₁)
      let z₂ : ℂ := (star u₂ ⬝ᵥ B₂ *ᵥ u₂) / (star u₂ ⬝ᵥ u₂)
      have hz₁ : z₁ ∈ B₁.numericalRange ∪ B₂.numericalRange := Set.mem_union_left _
        ((mem_numericalRange_iff_rayleighQuotient B₁ z₁).mpr ⟨u₁, h1_zero, rfl⟩)
      have hz₂ : z₂ ∈ B₁.numericalRange ∪ B₂.numericalRange := Set.mem_union_right _
        ((mem_numericalRange_iff_rayleighQuotient B₂ z₂).mpr ⟨u₂, h2_zero, rfl⟩)
      have hcomb : (star u ⬝ᵥ A *ᵥ u) / (star u ⬝ᵥ u) = t₁ • z₁ + t₂ • z₂ := by
        have hu1_dot : star u₁ ⬝ᵥ u₁ = (r₁ : ℂ) := hudot_re u₁
        have hu2_dot : star u₂ ⬝ᵥ u₂ = (r₂ : ℂ) := hudot_re u₂
        rw [hdot_split, hquad_split, hu1_dot, hu2_dot, Complex.real_smul, Complex.real_smul]
        dsimp only [t₁, t₂, z₁, z₂]
        rw [hu1_dot, hu2_dot, Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_add]
        have hr₁c : (r₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₁_pos.ne'
        have hr₂c : (r₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₂_pos.ne'
        have hrc : (r₁ : ℂ) + (r₂ : ℂ) ≠ 0 :=
          Complex.ofReal_add r₁ r₂ ▸ Complex.ofReal_ne_zero.mpr hr_pos.ne'
        field_simp [hr₁c, hr₂c, hrc]
      rw [hcomb]
      exact (convex_iff_add_mem.mp (convex_convexHull ℝ _))
        (subset_convexHull ℝ _ hz₁) (subset_convexHull ℝ _ hz₂)
        (div_nonneg hr₁_pos.le hr_pos.le) (div_nonneg hr₂_pos.le hr_pos.le)
        (by dsimp only [t₁, t₂]; field_simp [hr_pos.ne'])

/-- General degree-4 coval identity for `twoEllipseMatrix lam1 lam2 lam3 lam4 a b`:
$t_1(A) p(\chi_0) p(\chi_1) = a^2 p(\lambda_3)p(\lambda_4) + b^2 p(\lambda_1)p(\lambda_2) -
\frac{a^2 b^2}{4} + \frac{\gamma_2}{4}$. -/
theorem twoellipsenumrange_coval_relation (lam1 lam2 lam3 lam4 : ℂ) (a b : ℝ)
    {eig : Fin 4 → ℂ} {χ : Fin 2 → ℂ} {γ₂ : ℝ}
    (heig : (twoEllipseMatrix lam1 lam2 lam3 lam4 a b).charpoly.roots = Finset.univ.val.map eig)
    (hcoval : ∀ p θ : ℝ,
      (pedalMatrix p θ (twoEllipseMatrix lam1 lam2 lam3 lam4 a b)).det =
        (∏ j : Fin 4, (pedalCoord p θ (eig j) : ℂ)) -
          (((twoEllipseMatrix lam1 lam2 lam3 lam4 a b).normalityDepartureSq : ℂ) / 4) *
            (pedalCoord p θ (χ 0) : ℂ) * (pedalCoord p θ (χ 1) : ℂ) +
          (γ₂ : ℂ) / 16)
    (p θ : ℝ) :
    (twoEllipseMatrix lam1 lam2 lam3 lam4 a b).normalityDepartureSq *
        pedalCoord p θ (χ 0) * pedalCoord p θ (χ 1) =
      a ^ 2 * (pedalCoord p θ lam3 * pedalCoord p θ lam4) +
        b ^ 2 * (pedalCoord p θ lam1 * pedalCoord p θ lam2) -
        a ^ 2 * b ^ 2 / 4 + γ₂ / 4 := by
  have hprod : (∏ j : Fin 4, (pedalCoord p θ (eig j) : ℂ)) =
      (pedalCoord p θ lam1 : ℂ) * (pedalCoord p θ lam2 : ℂ) *
        (pedalCoord p θ lam3 : ℂ) * (pedalCoord p θ lam4 : ℂ) := by
    have hmap := congrArg (fun m : Multiset ℂ ↦ (m.map (fun z ↦ (pedalCoord p θ z : ℂ))).prod)
      (heig.symm.trans (charpoly_roots_twoEllipseMatrix lam1 lam2 lam3 lam4 a b))
    rw [Finset.prod_eq_multiset_prod]
    simpa [Multiset.map_map, Multiset.insert_eq_cons, mul_assoc] using hmap
  have hdet := (hcoval p θ).symm.trans
    (det_pedalMatrix_twoEllipseMatrix lam1 lam2 lam3 lam4 a b p θ)
  rw [hprod] at hdet; norm_cast at hdet; linarith

/-- **Exact conic identity for `twoellipsenumrangea` (L1935–1942)** under the literal matrix
entries `(a, b)`: any of the 8 lines passing through an eigenvalue of one block and tangent to
the $\alpha$-scaled ellipse of the other block satisfies
$t_1(A) p(\chi_0) p(\chi_1) = \frac{a^2 b^2 (\alpha - 1)}{4} + \frac{\gamma_2}{4}$. -/
theorem twoellipsenumrangea_exact_identity (lam1 lam2 lam3 lam4 : ℂ) (a b α : ℝ)
    {eig : Fin 4 → ℂ} {χ : Fin 2 → ℂ} {γ₂ : ℝ}
    (heig : (twoEllipseMatrix lam1 lam2 lam3 lam4 a b).charpoly.roots = Finset.univ.val.map eig)
    (hcoval : ∀ p θ : ℝ,
      (pedalMatrix p θ (twoEllipseMatrix lam1 lam2 lam3 lam4 a b)).det =
        (∏ j : Fin 4, (pedalCoord p θ (eig j) : ℂ)) -
          (((twoEllipseMatrix lam1 lam2 lam3 lam4 a b).normalityDepartureSq : ℂ) / 4) *
            (pedalCoord p θ (χ 0) : ℂ) * (pedalCoord p θ (χ 1) : ℂ) +
          (γ₂ : ℂ) / 16)
    {p θ : ℝ}
    (htan :
      (pedalCoord p θ lam1 * pedalCoord p θ lam2 = 0 ∧
        pedalCoord p θ lam3 * pedalCoord p θ lam4 = α * b ^ 2 / 4) ∨
      (pedalCoord p θ lam3 * pedalCoord p θ lam4 = 0 ∧
        pedalCoord p θ lam1 * pedalCoord p θ lam2 = α * a ^ 2 / 4)) :
    (twoEllipseMatrix lam1 lam2 lam3 lam4 a b).normalityDepartureSq *
        pedalCoord p θ (χ 0) * pedalCoord p θ (χ 1) =
      a ^ 2 * b ^ 2 * (α - 1) / 4 + γ₂ / 4 := by
  have hrel := twoellipsenumrange_coval_relation lam1 lam2 lam3 lam4 a b heig hcoval p θ
  rcases htan with ⟨h12, h34⟩ | ⟨h34, h12⟩ <;> rw [h12, h34] at hrel <;> linarith

/-- **Inner-conic tangency for `twoellipsenumrange` (L1914–1921)**: when $\alpha = 1$, every
line through an eigenvalue of one block tangent to the ellipse of the other block is tangent to
the inner conic of $A$. -/
theorem twoellipsenumrange_innerConicLine_of_tangent (lam1 lam2 lam3 lam4 : ℂ) (a b : ℝ)
    {eig : Fin 4 → ℂ} {χ : Fin 2 → ℂ} {γ₂ : ℝ}
    (heig : (twoEllipseMatrix lam1 lam2 lam3 lam4 a b).charpoly.roots = Finset.univ.val.map eig)
    (hcoval : ∀ p θ : ℝ,
      (pedalMatrix p θ (twoEllipseMatrix lam1 lam2 lam3 lam4 a b)).det =
        (∏ j : Fin 4, (pedalCoord p θ (eig j) : ℂ)) -
          (((twoEllipseMatrix lam1 lam2 lam3 lam4 a b).normalityDepartureSq : ℂ) / 4) *
            (pedalCoord p θ (χ 0) : ℂ) * (pedalCoord p θ (χ 1) : ℂ) +
          (γ₂ : ℂ) / 16)
    {p θ : ℝ}
    (htan :
      (pedalCoord p θ lam1 * pedalCoord p θ lam2 = 0 ∧
        pedalCoord p θ lam3 * pedalCoord p θ lam4 = b ^ 2 / 4) ∨
      (pedalCoord p θ lam3 * pedalCoord p θ lam4 = 0 ∧
        pedalCoord p θ lam1 * pedalCoord p θ lam2 = a ^ 2 / 4)) :
    IsInnerConicLine (twoEllipseMatrix lam1 lam2 lam3 lam4 a b) (χ 0) (χ 1) γ₂ p θ := by
  rw [isInnerConicLine_iff]
  have h := twoellipsenumrangea_exact_identity lam1 lam2 lam3 lam4 a b 1 heig hcoval
    (by simpa using htan)
  linarith

/-- Doubled `(2a, 2b)` semi-minor axis normalization of `twoellipsenumrangea` (L1942 verbatim):
$t_1(A) p(\chi_0) p(\chi_1) = 4 a^2 b^2 (\alpha - 1) + \gamma_2 / 4$. -/
theorem twoellipsenumrangea_exact_identity_doubled (lam1 lam2 lam3 lam4 : ℂ) (a b α : ℝ)
    {eig : Fin 4 → ℂ} {χ : Fin 2 → ℂ} {γ₂ : ℝ}
    (heig : (twoEllipseMatrix lam1 lam2 lam3 lam4 (2 * a) (2 * b)).charpoly.roots =
      Finset.univ.val.map eig)
    (hcoval : ∀ p θ : ℝ,
      (pedalMatrix p θ (twoEllipseMatrix lam1 lam2 lam3 lam4 (2 * a) (2 * b))).det =
        (∏ j : Fin 4, (pedalCoord p θ (eig j) : ℂ)) -
          (((twoEllipseMatrix lam1 lam2 lam3 lam4 (2 * a) (2 * b)).normalityDepartureSq : ℂ) / 4) *
            (pedalCoord p θ (χ 0) : ℂ) * (pedalCoord p θ (χ 1) : ℂ) +
          (γ₂ : ℂ) / 16)
    {p θ : ℝ}
    (htan :
      (pedalCoord p θ lam1 * pedalCoord p θ lam2 = 0 ∧
        pedalCoord p θ lam3 * pedalCoord p θ lam4 = α * b ^ 2) ∨
      (pedalCoord p θ lam3 * pedalCoord p θ lam4 = 0 ∧
        pedalCoord p θ lam1 * pedalCoord p θ lam2 = α * a ^ 2)) :
    (twoEllipseMatrix lam1 lam2 lam3 lam4 (2 * a) (2 * b)).normalityDepartureSq *
        pedalCoord p θ (χ 0) * pedalCoord p θ (χ 1) =
      4 * a ^ 2 * b ^ 2 * (α - 1) + γ₂ / 4 := by
  have h := twoellipsenumrangea_exact_identity lam1 lam2 lam3 lam4 (2 * a) (2 * b) α heig hcoval
    (by rcases htan with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [left; right] <;> refine ⟨h1, by linarith⟩)
  linarith

/-- **Case-1 erratum disproof for L1906**: the literal printed formula
`(p(λ₁)p(λ₂) - a²)(p(λ₃)p(λ₄) - b²)` omits the factor `1/4` on `a²` and `b²`. -/
theorem twoellipsenumrange_L1906_disproof :
    ∃ (lam1 lam2 lam3 lam4 : ℂ) (a b p θ : ℝ), 0 < a ∧ 0 < b ∧
      (pedalMatrix p θ (twoEllipseMatrix lam1 lam2 lam3 lam4 a b)).det ≠
        ((pedalCoord p θ lam1 * pedalCoord p θ lam2 - a ^ 2 : ℝ) : ℂ) *
          ((pedalCoord p θ lam3 * pedalCoord p θ lam4 - b ^ 2 : ℝ) : ℂ) := by
  refine ⟨0, 0, 0, 0, 2, 2, 0, 0, by norm_num, by norm_num, ?_⟩
  rw [det_pedalMatrix_twoEllipseMatrix]; simp only [pedalCoord_zero]; norm_num

/-- **Case-1 erratum disproof for L1914–1921**: under the literal matrix entries `(a, b) = (2, 2)`,
a line satisfying the literal L1914 tangent condition `p(λ₁) = 0 ∧ p(λ₃)p(λ₄) = b²` fails
`IsInnerConicLine` (yielding `12 + γ₂ / 4 ≠ γ₂ / 4`). -/
theorem twoellipsenumrange_L1914_disproof :
    let A := twoEllipseMatrix 0 0 (2 * Complex.I) (2 * Complex.I) 2 2
    let p : ℝ := 0
    let θ : ℝ := 0
    pedalCoord p θ 0 = 0 ∧
    pedalCoord p θ (2 * Complex.I) * pedalCoord p θ (2 * Complex.I) = (2 : ℝ) ^ 2 ∧
    ∀ {eig : Fin 4 → ℂ} {χ : Fin 2 → ℂ} {γ₂ : ℝ},
      A.charpoly.roots = Finset.univ.val.map eig →
      (∀ p' θ' : ℝ,
        (pedalMatrix p' θ' A).det =
          (∏ j : Fin 4, (pedalCoord p' θ' (eig j) : ℂ)) -
            ((A.normalityDepartureSq : ℂ) / 4) *
              (pedalCoord p' θ' (χ 0) : ℂ) * (pedalCoord p' θ' (χ 1) : ℂ) +
            (γ₂ : ℂ) / 16) →
      ¬ IsInnerConicLine A (χ 0) (χ 1) γ₂ p θ := by
  intro A p θ
  have hp0 : pedalCoord p θ 0 = 0 := by simp [p, θ, pedalCoord_def]
  have hp2i : pedalCoord p θ (2 * Complex.I) = 2 := by simp [p, θ, pedalCoord_def]
  have h12 : pedalCoord p θ 0 * pedalCoord p θ 0 = 0 := by rw [hp0]; norm_num
  have h34 : pedalCoord p θ (2 * Complex.I) * pedalCoord p θ (2 * Complex.I) = (2 : ℝ) ^ 2 := by
    rw [hp2i]; norm_num
  refine ⟨hp0, h34, fun {eig χ γ₂} heig hcoval hconic ↦ ?_⟩
  have hrel := twoellipsenumrange_coval_relation 0 0 (2 * Complex.I) (2 * Complex.I) 2 2
    heig hcoval p θ
  rw [h12, h34] at hrel; have hic := isInnerConicLine_iff.mp hconic; linarith

/-- **Case-1 erratum disproof for L1942**: under the literal matrix entries `(a, b) = (2, 2)`,
the line `(p, θ) = (0, 0)` satisfying `p(λ₁) = 0 ∧ p(λ₃)p(λ₄) = α b²` for `α = 1/4` gives
`t₁ p(χ₀) p(χ₁) = γ₂ / 4 ≠ 4 a² b² (α - 1) + γ₂ / 4 = -48 + γ₂ / 4`. -/
theorem twoellipsenumrangea_L1942_disproof :
    let A := twoEllipseMatrix 0 0 Complex.I Complex.I 2 2
    let p : ℝ := 0
    let θ : ℝ := 0
    let α : ℝ := 1 / 4
    pedalCoord p θ 0 = 0 ∧
    pedalCoord p θ Complex.I * pedalCoord p θ Complex.I = α * (2 : ℝ) ^ 2 ∧
    ∀ {eig : Fin 4 → ℂ} {χ : Fin 2 → ℂ} {γ₂ : ℝ},
      A.charpoly.roots = Finset.univ.val.map eig →
      (∀ p' θ' : ℝ,
        (pedalMatrix p' θ' A).det =
          (∏ j : Fin 4, (pedalCoord p' θ' (eig j) : ℂ)) -
            ((A.normalityDepartureSq : ℂ) / 4) *
              (pedalCoord p' θ' (χ 0) : ℂ) * (pedalCoord p' θ' (χ 1) : ℂ) +
            (γ₂ : ℂ) / 16) →
      A.normalityDepartureSq * pedalCoord p θ (χ 0) * pedalCoord p θ (χ 1) ≠
        4 * (2 : ℝ) ^ 2 * (2 : ℝ) ^ 2 * (α - 1) + γ₂ / 4 := by
  intro A p θ α
  have hp0 : pedalCoord p θ 0 = 0 := by simp [p, θ, pedalCoord_def]
  have hpi : pedalCoord p θ Complex.I = 1 := by simp [p, θ, pedalCoord_def]
  have h12 : pedalCoord p θ 0 * pedalCoord p θ 0 = 0 := by rw [hp0]; norm_num
  have h34 : pedalCoord p θ Complex.I * pedalCoord p θ Complex.I = α * (2 : ℝ) ^ 2 := by
    rw [hpi]; dsimp only [α]; norm_num
  refine ⟨hp0, h34, fun {eig χ γ₂} heig hcoval hbad ↦ ?_⟩
  have hrel := twoellipsenumrange_coval_relation 0 0 Complex.I Complex.I 2 2 heig hcoval p θ
  rw [h12, h34] at hrel; dsimp only [α] at hrel hbad; linarith

private lemma norm_sub_le_of_mem_numericalRange_twoEllipseBlock (μ : ℂ) (c : ℝ) {z : ℂ}
    (hz : z ∈ (twoEllipseBlock μ μ c).numericalRange) : ‖z - μ‖ ≤ |c| / 2 := by
  rw [Matrix.mem_numericalRange_iff] at hz; obtain ⟨x, hx, rfl⟩ := hz
  have hsq : ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 = 1 := by
    simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hx] using (EuclideanSpace.norm_sq_eq x).symm
  have hdot : starRingEnd ℂ (x 0) * x 0 + starRingEnd ℂ (x 1) * x 1 = 1 := by
    rw [mul_comm (starRingEnd ℂ (x 0)), mul_comm (starRingEnd ℂ (x 1)), Complex.mul_conj,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_add, hsq, Complex.ofReal_one]
  have hval : ⟪x, (twoEllipseBlock μ μ c).toEuclideanLin x⟫_ℂ - μ = (c : ℂ) * star (x 0) * x 1 := by
    simp only [PiLp.inner_apply, toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two,
      twoEllipseBlock_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.inner_apply, Complex.star_def]
    linear_combination μ * hdot
  rw [hval, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star]
  have hxy : 2 * (‖x 0‖ * ‖x 1‖) ≤ 1 := by nlinarith [sq_nonneg (‖x 0‖ - ‖x 1‖)]
  nlinarith [abs_nonneg c]

/-- **Non-inclusion of secondary values in $W(A)$ (L1923)**: for
$A = \mathrm{twoEllipseMatrix}(0, 0, 4i, 4i, 2, 4)$, the secondary values are
$\chi_\pm = \pm \frac{8}{5} + \frac{4}{5}i$ and satisfy $\chi_+, \chi_- \notin W(A)$. -/
theorem twoellipsenumrange_secondaryValues_not_mem_numericalRange :
    let A := twoEllipseMatrix 0 0 (4 * Complex.I) (4 * Complex.I) 2 4
    let χp : ℂ := 8 / 5 + (4 / 5) * Complex.I
    let χm : ℂ := -8 / 5 + (4 / 5) * Complex.I
    (secondaryPoly A (conjugateMatrix A)).roots = {χp, χm} ∧
    χp ∉ A.numericalRange ∧
    χm ∉ A.numericalRange := by
  intro A χp χm
  have htri : A.IsUpperTriangular := twoEllipseMatrix_isUpperTriangular _ _ _ _ _ _
  have hconj := isConjugateMatrix_conjugateMatrix A
  have hroots_A : A.charpoly.roots = {0, 0, 4 * Complex.I, 4 * Complex.I} := by
    simpa [A] using charpoly_roots_twoEllipseMatrix 0 0 (4 * Complex.I) (4 * Complex.I) 2 4
  have he1 : elemSymm A 1 = 8 * Complex.I := by
    rw [elemSymm_one]; simp [A, twoEllipseMatrix_def, Matrix.trace, Fin.sum_univ_four]; ring
  have he2 : elemSymm A 2 = -16 := by
    rw [elemSymm_two_upperTriangular_fin_four htri]
    apply Complex.ext <;> simp [A, twoEllipseMatrix_def]; norm_num
  have hsq : A ^ 2 = !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, -16, 32 * Complex.I; 0, 0, 0, -16] := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [A, twoEllipseMatrix_def, pow_two, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have hcu : A ^ 3 =
      !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, -64 * Complex.I, -192; 0, 0, 0, -64 * Complex.I] := by
    rw [pow_succ, hsq]; ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [A, twoEllipseMatrix_def, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have ht1 : nonNormalityTrace 1 A (conjugateMatrix A) = 20 := by
    rw [nonNormalityTrace_one_eq_normalityDepartureSq hconj,
      normalityDepartureSq_upperTriangular_fin_four htri]
    simp [A, twoEllipseMatrix_def]; norm_num
  have ht2 : nonNormalityTrace 2 A (conjugateMatrix A) = 128 * Complex.I := by
    rw [nonNormalityTrace_def, Matrix.mul_sub, Matrix.trace_sub,
      trace_pow_mul_isConjugateMatrix hconj, hroots_A, trace_mul_fin_four, hsq]
    apply Complex.ext <;> simp [Fin.sum_univ_four, A, twoEllipseMatrix_def,
      Multiset.insert_eq_cons, pow_two]; norm_num
  have ht3 : nonNormalityTrace 3 A (conjugateMatrix A) = -768 := by
    rw [nonNormalityTrace_def, Matrix.mul_sub, Matrix.trace_sub,
      trace_pow_mul_isConjugateMatrix hconj, hroots_A, trace_mul_fin_four, hcu]
    apply Complex.ext <;> simp [Fin.sum_univ_four, A, twoEllipseMatrix_def,
      Multiset.insert_eq_cons, pow_succ]; norm_num
  have hsec_roots : (secondaryPoly A (conjugateMatrix A)).roots = {χp, χm} := by
    have hpoly : secondaryPoly A (conjugateMatrix A) = Polynomial.C 20 *
        ((Polynomial.X - Polynomial.C χp) * (Polynomial.X - Polynomial.C χm)) := by
      rw [secondaryPoly_fin_four_eq hconj, ht1, ht2, ht3, ← elemSymm_one A, he1, he2]
      apply Polynomial.funext; intro x
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, pow_two]
      apply Complex.ext <;> simp [χp, χm] <;> ring
    rw [hpoly]; exact roots_C_mul_sub_two (by norm_num) χp χm
  have hbound (s : ℝ) (hs : s = 4 ∨ s = -4) : ∀ z ∈ A.numericalRange, s * z.re - z.im ≤ 5 := by
    let B₁ := twoEllipseBlock 0 0 2; let B₂ := twoEllipseBlock (4 * Complex.I) (4 * Complex.I) 4
    let H : Set ℂ := {z | s * z.re - z.im ≤ 5}
    have hH_conv : Convex ℝ H := fun x hx y hy a b ha hb _ ↦ by
      change s * (a • x + b • y).re - (a • x + b • y).im ≤ 5
      change s * x.re - x.im ≤ 5 at hx; change s * y.re - y.im ≤ 5 at hy
      simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.re_ofReal_mul,
        Complex.im_ofReal_mul]; nlinarith
    have hB₁_sub : B₁.numericalRange ⊆ H := fun z hz ↦ by
      have hn := norm_sub_le_of_mem_numericalRange_twoEllipseBlock 0 2 hz
      rw [sub_zero] at hn
      have hn1 : ‖z‖ ≤ 1 := by norm_num at hn; exact hn
      have hre := abs_le.mp ((Complex.abs_re_le_norm z).trans hn1)
      have him := abs_le.mp ((Complex.abs_im_le_norm z).trans hn1)
      change s * z.re - z.im ≤ 5; rcases hs with rfl | rfl <;> linarith [hre.1, hre.2, him.1, him.2]
    have hB₂_sub : B₂.numericalRange ⊆ H := fun z hz ↦ by
      have hn := norm_sub_le_of_mem_numericalRange_twoEllipseBlock (4 * Complex.I) 4 hz
      have hn2 : ‖z - 4 * Complex.I‖ ≤ 2 := by norm_num at hn; exact hn
      let w : ℂ := z - 4 * Complex.I
      have hw_sq : w.re ^ 2 + w.im ^ 2 ≤ 4 := by
        have hns := Complex.normSq_eq_norm_sq w; rw [Complex.normSq_apply] at hns
        nlinarith [norm_nonneg w]
      have hss : s ^ 2 + 1 = 17 := by rcases hs with rfl | rfl <;> norm_num
      have hcs : (s * w.re - w.im) ^ 2 < 81 := by nlinarith [sq_nonneg (w.re + s * w.im)]
      have hlin : s * w.re - w.im < 9 := by nlinarith
      have hre : w.re = z.re := by simp [w]
      have him : w.im = z.im - 4 := by simp [w]
      change s * z.re - z.im ≤ 5; rw [hre, him] at hlin; linarith
    rw [show A.numericalRange = convexHull ℝ (B₁.numericalRange ∪ B₂.numericalRange) from
      numericalRange_twoEllipseMatrix 0 0 (4 * Complex.I) (4 * Complex.I) 2 4]
    exact convexHull_min (Set.union_subset hB₁_sub hB₂_sub) hH_conv
  refine ⟨hsec_roots, fun hmem ↦ ?_, fun hmem ↦ ?_⟩
  · have hb := hbound 4 (Or.inl rfl) χp hmem; simp [χp] at hb; norm_num at hb
  · have hb := hbound (-4) (Or.inr rfl) χm hmem; simp [χm] at hb; norm_num at hb

end TwoEllipseExamples

end Papers.arxiv_2410_03744
