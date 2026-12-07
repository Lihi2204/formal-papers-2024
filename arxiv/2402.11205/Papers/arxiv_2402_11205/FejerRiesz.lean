module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diyi Liu, Weijie Du, Lin Lin, James P.
   Vary, Chao Yang, "An Efficient Quantum Circuit for Block Encoding a Pairing Hamiltonian",
   arXiv:2402.11205 (v3), https://arxiv.org/abs/2402.11205. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Real Fejér–Riesz Factorization for Palindromic Polynomials (`arXiv:2402.11205v3`)

This module formalizes the real Fejér–Riesz factorization lemma (`fejerRiesz_real`) used to
construct complementary QSP polynomials (`Papers.arxiv_2402_11205.QSPRealization`) under standard
Lean axioms:

- `IsPalindromic d P`: palindromic real polynomials of degree `≤ 2 * d` satisfying
  `P.coeff k = P.coeff (2 * d - k)` for all `k ≤ 2 * d`.
- `fejerRiesz_real`: every palindromic `P : Polynomial ℝ` of degree `≤ 2 * d` whose unit-circle
  Laurent evaluation `e^{-i d φ} P(e^{i φ})` is nonnegative admits a real polynomial
  `R : Polynomial ℝ` of degree `≤ d` satisfying `e^{-i d φ} P(e^{i φ}) = |R(e^{i φ})|^2`
  for all `φ : ℝ`.
-/

public section

namespace Papers.arxiv_2402_11205

private lemma eval_map_ofReal (P : Polynomial ℝ) (r : ℝ) :
    (P.map (algebraMap ℝ ℂ)).eval (r : ℂ) = ((P.eval r : ℝ) : ℂ) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add, Polynomial.eval_add, Complex.ofReal_add, hp, hq]
  | monomial k a => simp [Complex.coe_algebraMap]

private lemma isRoot_of_map_isRoot_ofReal {P : Polynomial ℝ} {r : ℝ}
    (h : (P.map (algebraMap ℝ ℂ)).IsRoot (r : ℂ)) : P.IsRoot r := by
  rw [Polynomial.IsRoot]
  apply (algebraMap ℝ ℂ).injective
  rw [Complex.coe_algebraMap, ← eval_map_ofReal, h.eq_zero, Complex.ofReal_zero]

private lemma eval_map_conj (P : Polynomial ℝ) (z : ℂ) :
    (P.map (algebraMap ℝ ℂ)).eval (star z) = star ((P.map (algebraMap ℝ ℂ)).eval z) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add, Polynomial.eval_add, star_add, hp, hq]
  | monomial k a => simp [Complex.coe_algebraMap]

private lemma exp_I_add_exp_neg_I (φ : ℝ) :
    Complex.exp (Complex.I * (φ : ℂ)) + Complex.exp (-Complex.I * (φ : ℂ)) =
      ((2 * Real.cos φ : ℝ) : ℂ) := by
  rw [show Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I by ring,
    show -Complex.I * (φ : ℂ) = (-φ : ℂ) * Complex.I by ring,
    Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
    ← Complex.ofReal_cos]
  push_cast; ring

private noncomputable def revPoly (N : ℕ) (P : Polynomial ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (N + 1), Polynomial.C (P.coeff (N - k)) * Polynomial.X ^ k

private lemma revPoly_coeff (N : ℕ) (P : Polynomial ℝ) (k : ℕ) :
    (revPoly N P).coeff k = if k ≤ N then P.coeff (N - k) else 0 := by
  rw [revPoly, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  split_ifs with hk
  · rw [Finset.sum_eq_single k
      (fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hj)
      (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) h)]
    simp
  · refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_le : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hj_le) hk

private lemma revPoly_eval_complex (N : ℕ) (P : Polynomial ℝ) (hdeg : P.natDegree ≤ N)
    {w : ℂ} (hw : w ≠ 0) :
    ((revPoly N P).map (algebraMap ℝ ℂ)).eval w =
      w ^ N * (P.map (algebraMap ℝ ℂ)).eval w⁻¹ := by
  have hrev_deg : ((revPoly N P).map (algebraMap ℝ ℂ)).natDegree < N + 1 := by
    refine (Polynomial.natDegree_map_le).trans_lt ?_
    rw [Nat.lt_succ_iff, Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [revPoly_coeff]
    split_ifs with hkN
    · omega
    · rfl
  have hP_deg : (P.map (algebraMap ℝ ℂ)).natDegree < N + 1 :=
    (Polynomial.natDegree_map_le).trans_lt (Nat.lt_succ_of_le hdeg)
  rw [Polynomial.eval_eq_sum_range' (n := N + 1) hrev_deg,
    Polynomial.eval_eq_sum_range' (n := N + 1) hP_deg, Finset.mul_sum]
  have hre : (∑ k ∈ Finset.range (N + 1),
      ((revPoly N P).map (algebraMap ℝ ℂ)).coeff k * w ^ k) =
      ∑ k ∈ Finset.range (N + 1), (P.coeff (N - k) : ℂ) * w ^ k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp [Complex.coe_algebraMap, revPoly_coeff, hk_le]
  rw [hre]
  refine Finset.sum_bij (fun k _ ↦ N - k)
    (fun k hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_range] at hk; omega))
    (fun k₁ hk₁ k₂ hk₂ h ↦ by rw [Finset.mem_range] at hk₁ hk₂; omega)
    (fun k hk ↦ ⟨N - k, Finset.mem_range.mpr (by rw [Finset.mem_range] at hk; omega), by
      rw [Finset.mem_range] at hk; omega⟩)
    (fun k hk ↦ ?_)
  have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hpow : w ^ k = w ^ N * (w⁻¹) ^ (N - k) := by
    have hN : w ^ N = w ^ k * w ^ (N - k) := by rw [← pow_add, Nat.add_sub_cancel' hk_le]
    calc w ^ k = w ^ k * (w * w⁻¹) ^ (N - k) := by rw [mul_inv_cancel₀ hw, one_pow, mul_one]
      _ = w ^ N * (w⁻¹) ^ (N - k) := by rw [mul_pow, ← mul_assoc, ← hN]
  simp only [Polynomial.coeff_map, Complex.coe_algebraMap]
  rw [hpow]; ring

/-- A real polynomial `P` is `d`-palindromic if `P.natDegree ≤ 2 * d` and
`P.coeff k = P.coeff (2 * d - k)` for all `k ≤ 2 * d`. -/
def IsPalindromic (d : ℕ) (P : Polynomial ℝ) : Prop :=
  P.natDegree ≤ 2 * d ∧ ∀ k : ℕ, k ≤ 2 * d → P.coeff k = P.coeff (2 * d - k)

private lemma isPalindromic_iff_revPoly {d : ℕ} {P : Polynomial ℝ} :
    IsPalindromic d P ↔ P.natDegree ≤ 2 * d ∧ P = revPoly (2 * d) P := by
  constructor
  · rintro ⟨hdeg, hcoeff⟩
    refine ⟨hdeg, ?_⟩
    ext k
    rw [revPoly_coeff]
    split_ifs with hk
    · exact hcoeff k hk
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (by omega))
  · rintro ⟨hdeg, hrev⟩
    refine ⟨hdeg, fun k hk ↦ ?_⟩
    have hcoeff := congrArg (fun Q : Polynomial ℝ ↦ Q.coeff k) hrev
    rw [revPoly_coeff] at hcoeff
    simpa [hk] using hcoeff

private lemma isPalindromic_neg {d : ℕ} {P : Polynomial ℝ} (hP : IsPalindromic d P) :
    IsPalindromic d (-P) :=
  ⟨(Polynomial.natDegree_neg P).le.trans hP.1, fun k hk ↦ by simp [hP.2 k hk]⟩

private lemma isPalindromic_eval_inv {d : ℕ} {P : Polynomial ℝ} (hP : IsPalindromic d P)
    {w : ℂ} (hw : w ≠ 0) :
    (P.map (algebraMap ℝ ℂ)).eval w = w ^ (2 * d) * (P.map (algebraMap ℝ ℂ)).eval w⁻¹ := by
  obtain ⟨hdeg, hrev⟩ := isPalindromic_iff_revPoly.mp hP
  conv_lhs => rw [hrev]
  exact revPoly_eval_complex (2 * d) P hdeg hw

lemma isPalindromic_of_eval_inv {d : ℕ} {P : Polynomial ℝ} (hdeg : P.natDegree ≤ 2 * d)
    (heval : ∀ w : ℂ, w ≠ 0 →
      (P.map (algebraMap ℝ ℂ)).eval w = w ^ (2 * d) * (P.map (algebraMap ℝ ℂ)).eval w⁻¹) :
    IsPalindromic d P := by
  rw [isPalindromic_iff_revPoly]
  refine ⟨hdeg, ?_⟩
  have hinf : (Set.univ \ {(0 : ℂ)}).Infinite :=
    Set.infinite_univ.sdiff (Set.finite_singleton 0)
  have hsub : P.map (algebraMap ℝ ℂ) - (revPoly (2 * d) P).map (algebraMap ℝ ℂ) = 0 :=
    Polynomial.eq_zero_of_infinite_isRoot _ <| hinf.mono fun w hw ↦ by
      have hw0 : w ≠ 0 := by simpa using hw
      simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, Polynomial.eval_sub]
      rw [heval w hw0, revPoly_eval_complex (2 * d) P hdeg hw0, sub_self]
  exact Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective (sub_eq_zero.mp hsub)

private lemma isPalindromic_mul {d₁ d₂ : ℕ} {P Q : Polynomial ℝ}
    (hP : IsPalindromic d₁ P) (hQ : IsPalindromic d₂ Q) :
    IsPalindromic (d₁ + d₂) (P * Q) := by
  have hPdeg := hP.1
  have hQdeg := hQ.1
  refine isPalindromic_of_eval_inv (Polynomial.natDegree_mul_le.trans (by omega)) fun w hw ↦ ?_
  simp only [Polynomial.map_mul, Polynomial.eval_mul]
  rw [isPalindromic_eval_inv hP hw, isPalindromic_eval_inv hQ hw]
  rw [mul_add, pow_add]; ring

private lemma isPalindromic_quad (c : ℝ) :
    IsPalindromic 1 (Polynomial.X ^ 2 - Polynomial.C c * Polynomial.X + 1) := by
  have hdeg : (Polynomial.X ^ 2 - Polynomial.C c * Polynomial.X + (1 : Polynomial ℝ)).natDegree ≤
      2 * 1 := by compute_degree!
  refine isPalindromic_of_eval_inv hdeg fun w hw ↦ ?_
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_X, Polynomial.map_one, Complex.coe_algebraMap,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
  field_simp [hw]; ring

private lemma isPalindromic_div_of_mul {d₁ d₂ : ℕ} {P F Q : Polynomial ℝ}
    (hP : IsPalindromic (d₁ + d₂) P) (hF : IsPalindromic d₁ F)
    (hF0 : F ≠ 0) (hFdeg : F.natDegree = 2 * d₁) (hmul : P = F * Q) :
    IsPalindromic d₂ Q := by
  have hQdeg : Q.natDegree ≤ 2 * d₂ := by
    by_cases hQ0 : Q = 0
    · simp [hQ0]
    · have hnd := Polynomial.natDegree_mul hF0 hQ0
      have hPdeg : P.natDegree ≤ 2 * (d₁ + d₂) := hP.1
      rw [← hmul, hFdeg] at hnd
      omega
  rw [isPalindromic_iff_revPoly]
  refine ⟨hQdeg, ?_⟩
  have hinf : (Set.univ \ {(0 : ℂ)}).Infinite :=
    Set.infinite_univ.sdiff (Set.finite_singleton 0)
  have hsub : (F * Q).map (algebraMap ℝ ℂ) -
      (F * revPoly (2 * d₂) Q).map (algebraMap ℝ ℂ) = 0 :=
    Polynomial.eq_zero_of_infinite_isRoot _ <| hinf.mono fun w hw ↦ by
      have hw0 : w ≠ 0 := by simpa using hw
      simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, Polynomial.eval_sub,
        Polynomial.map_mul, Polynomial.eval_mul]
      rw [revPoly_eval_complex (2 * d₂) Q hQdeg hw0, ← Polynomial.eval_mul, ← Polynomial.map_mul,
        ← hmul, isPalindromic_eval_inv hP hw0, hmul, Polynomial.map_mul, Polynomial.eval_mul,
        isPalindromic_eval_inv hF hw0, mul_add, pow_add]
      ring
  have hpoly : F * Q = F * revPoly (2 * d₂) Q :=
    Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective (sub_eq_zero.mp hsub)
  exact mul_left_cancel₀ hF0 hpoly

private lemma isPalindromic_im_zero {d : ℕ} {P : Polynomial ℝ} (hP : IsPalindromic d P) (φ : ℝ) :
    (Complex.exp (-Complex.I * d * φ) *
      (P.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))).im = 0 := by
  set z : ℂ := Complex.exp (-Complex.I * d * φ) *
    (P.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))
  have hstar_exp :
      star (Complex.exp (Complex.I * (φ : ℂ))) = Complex.exp (-Complex.I * (φ : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj]; simp
  have hinv_exp : (Complex.exp (Complex.I * (φ : ℂ)))⁻¹ = Complex.exp (-Complex.I * (φ : ℂ)) := by
    rw [← Complex.exp_neg]; congr 1; ring
  have hconj : star z = z := by
    dsimp only [z]
    rw [star_mul, ← eval_map_conj, hstar_exp]
    have h1 : star (Complex.exp (-Complex.I * (d : ℂ) * (φ : ℂ))) =
        Complex.exp (Complex.I * (d : ℂ) * (φ : ℂ)) := by
      rw [Complex.star_def, ← Complex.exp_conj]; simp
    have h2 := isPalindromic_eval_inv hP (Complex.exp_ne_zero (Complex.I * φ))
    rw [hinv_exp] at h2
    rw [h1]
    have hpow : Complex.exp (Complex.I * (φ : ℂ)) ^ (2 * d) =
        Complex.exp (2 * Complex.I * (d : ℂ) * (φ : ℂ)) := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hexp : Complex.exp (Complex.I * (d : ℂ) * (φ : ℂ)) =
        Complex.exp (-Complex.I * (d : ℂ) * (φ : ℂ)) *
          Complex.exp (2 * Complex.I * (d : ℂ) * (φ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    have hlhs :
        (P.map (algebraMap ℝ ℂ)).eval (Complex.exp (-Complex.I * (φ : ℂ))) *
          (Complex.exp (-Complex.I * (d : ℂ) * (φ : ℂ)) *
            Complex.exp (Complex.I * (φ : ℂ)) ^ (2 * d)) =
          Complex.exp (-Complex.I * (d : ℂ) * (φ : ℂ)) *
            (Complex.exp (Complex.I * (φ : ℂ)) ^ (2 * d) *
              (P.map (algebraMap ℝ ℂ)).eval (Complex.exp (-Complex.I * (φ : ℂ)))) := by ring
    rw [hexp, ← hpow, hlhs, ← h2]
  exact Complex.conj_eq_iff_im.mp hconj

private lemma dvd_of_map_complex_dvd (F P : Polynomial ℝ)
    (h : F.map (algebraMap ℝ ℂ) ∣ P.map (algebraMap ℝ ℂ)) : F ∣ P := by
  by_cases hF : F = 0
  · subst hF
    simp only [Polynomial.map_zero, zero_dvd_iff] at h
    have hP0 : P = 0 := Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
      (by simpa using h)
    rw [hP0]
  · have hmod_map : (P % F).map (algebraMap ℝ ℂ) = 0 := by
      have hdiv := EuclideanDomain.div_add_mod P F
      have hdiv_map : F.map (algebraMap ℝ ℂ) * (P / F).map (algebraMap ℝ ℂ) +
            (P % F).map (algebraMap ℝ ℂ) = P.map (algebraMap ℝ ℂ) := by
        simpa [Polynomial.map_add, Polynomial.map_mul] using
          congrArg (Polynomial.map (algebraMap ℝ ℂ)) hdiv
      have hdvd_mod : F.map (algebraMap ℝ ℂ) ∣ (P % F).map (algebraMap ℝ ℂ) := by
        have hsub := dvd_sub h
          (dvd_mul_right (F.map (algebraMap ℝ ℂ)) ((P / F).map (algebraMap ℝ ℂ)))
        have heq : P.map (algebraMap ℝ ℂ) -
            F.map (algebraMap ℝ ℂ) * (P / F).map (algebraMap ℝ ℂ) =
            (P % F).map (algebraMap ℝ ℂ) := by
          linear_combination -hdiv_map
        rwa [heq] at hsub
      by_contra hne
      have hdeg1 : (F.map (algebraMap ℝ ℂ)).degree ≤ ((P % F).map (algebraMap ℝ ℂ)).degree :=
        Polynomial.degree_le_of_dvd hdvd_mod hne
      have hdeg2 : ((P % F).map (algebraMap ℝ ℂ)).degree < (F.map (algebraMap ℝ ℂ)).degree := by
        rw [Polynomial.degree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
          Polynomial.degree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
        exact Polynomial.degree_mod_lt P hF
      exact not_lt_of_ge hdeg1 hdeg2
    have hmod0 : P % F = 0 :=
      Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
        (by simpa using hmod_map)
    have hdiv := EuclideanDomain.div_add_mod P F
    rw [hmod0, add_zero] at hdiv
    exact ⟨P / F, hdiv.symm⟩

private lemma mul_dvd_of_isRoot_of_ne {K : Type*} [Field K] {P : Polynomial K} {a b : K}
    (ha : P.IsRoot a) (hb : P.IsRoot b) (hab : a ≠ b) :
    (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) ∣ P := by
  obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr ha
  have hQb : Q.IsRoot b := by
    have h0 := Polynomial.IsRoot.eq_zero hb
    rw [hQ, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h0
    exact mul_eq_zero.mp h0 |>.resolve_left (sub_ne_zero.mpr hab.symm)
  obtain ⟨R, hR⟩ := Polynomial.dvd_iff_isRoot.mpr hQb
  exact ⟨R, by rw [hQ, hR]; ring⟩

private lemma continuous_trig_re (d : ℕ) (P : Polynomial ℝ) :
    Continuous fun φ : ℝ ↦
      (Complex.exp (-Complex.I * d * φ) *
        (P.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))).re := by
  have h1 : Continuous fun φ : ℝ ↦ Complex.exp (-Complex.I * d * (φ : ℂ)) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have h2 : Continuous fun φ : ℝ ↦
      (P.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (φ : ℂ))) :=
    (P.map (algebraMap ℝ ℂ)).continuous.comp
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  exact Complex.continuous_re.comp (h1.mul h2)

private lemma quad_unit_circle_factor_eval (c : ℝ) (φ : ℝ) :
    let F : Polynomial ℝ := Polynomial.X ^ 2 - Polynomial.C (2 * c) * Polynomial.X + 1
    Complex.exp (-Complex.I * φ) * (F.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ)) =
      ((2 * (Real.cos φ - c) : ℝ) : ℂ) := by
  intro F
  have hexp_inv : Complex.exp (-Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  have hcos := exp_I_add_exp_neg_I φ
  simp only [F, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_X, Polynomial.map_one, Complex.coe_algebraMap,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
  calc Complex.exp (-Complex.I * (φ : ℂ)) *
        (Complex.exp (Complex.I * (φ : ℂ)) ^ 2 -
          ((2 * c : ℝ) : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) + 1)
      = Complex.exp (Complex.I * (φ : ℂ)) *
          (Complex.exp (-Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ))) -
          ((2 * c : ℝ) : ℂ) *
            (Complex.exp (-Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ))) +
          Complex.exp (-Complex.I * (φ : ℂ)) := by ring
    _ = (Complex.exp (Complex.I * (φ : ℂ)) + Complex.exp (-Complex.I * (φ : ℂ))) -
          ((2 * c : ℝ) : ℂ) := by rw [hexp_inv]; ring
    _ = ((2 * Real.cos φ : ℝ) : ℂ) - ((2 * c : ℝ) : ℂ) := by rw [hcos]
    _ = ((2 * (Real.cos φ - c) : ℝ) : ℂ) := by push_cast; ring

private lemma cos_ne_const_near (φ₀ c : ℝ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ φ ∈ Set.Ioo (φ₀ - δ) (φ₀ + δ), Real.cos φ ≠ c := by
  by_contra hconst
  push Not at hconst
  have hderiv_zero : HasDerivAt Real.cos 0 φ₀ := by
    have hconst_nhds : ∀ᶠ φ in nhds φ₀, Real.cos φ = c := by
      filter_upwards [Ioo_mem_nhds (by linarith : φ₀ - δ < φ₀) (by linarith : φ₀ < φ₀ + δ)]
        with φ hφ
      exact hconst φ hφ
    exact (hasDerivAt_const φ₀ c).congr_of_eventuallyEq hconst_nhds
  have hsin_eq : Real.sin φ₀ = 0 := by
    have := (Real.hasDerivAt_cos φ₀).unique hderiv_zero
    linarith
  have hcos_sq : Real.cos φ₀ ^ 2 = 1 := by
    have := Real.sin_sq_add_cos_sq φ₀; rw [hsin_eq] at this; linarith
  have hcos_pm : Real.cos φ₀ = 1 ∨ Real.cos φ₀ = -1 := sq_eq_one_iff.mp hcos_sq
  have hε_pos : 0 < min (δ / 2) 1 := by positivity
  have hne : Real.cos (φ₀ + min (δ / 2) 1) ≠ Real.cos φ₀ := by
    rcases hcos_pm with hpos1 | hneg1
    · intro heq
      rw [hpos1, Real.cos_eq_one_iff] at heq
      rw [Real.cos_eq_one_iff] at hpos1
      rcases heq with ⟨k₁, hk₁⟩
      rcases hpos1 with ⟨k₀, hk₀⟩
      have hdiff : min (δ / 2) 1 = ((k₁ - k₀ : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; linarith
      have hk1 : (1 : ℝ) ≤ ((k₁ - k₀ : ℤ) : ℝ) := by
        exact_mod_cast (by
          by_contra! hle
          have : ((k₁ - k₀ : ℤ) : ℝ) ≤ 0 := by exact_mod_cast (by omega : k₁ - k₀ ≤ 0)
          nlinarith [Real.pi_pos] : (1 : ℤ) ≤ k₁ - k₀)
      nlinarith [Real.two_le_pi, min_le_right (δ / 2) 1]
    · intro heq
      have h1 : Real.cos (φ₀ + min (δ / 2) 1 - Real.pi) = 1 := by
        rw [Real.cos_sub_pi, heq, hneg1]; ring
      have h0 : Real.cos (φ₀ - Real.pi) = 1 := by rw [Real.cos_sub_pi, hneg1]; ring
      rw [Real.cos_eq_one_iff] at h1 h0
      rcases h1 with ⟨k₁, hk₁⟩
      rcases h0 with ⟨k₀, hk₀⟩
      have hdiff : min (δ / 2) 1 = ((k₁ - k₀ : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; linarith
      have hk1 : (1 : ℝ) ≤ ((k₁ - k₀ : ℤ) : ℝ) := by
        exact_mod_cast (by
          by_contra! hle
          have : ((k₁ - k₀ : ℤ) : ℝ) ≤ 0 := by exact_mod_cast (by omega : k₁ - k₀ ≤ 0)
          nlinarith [Real.pi_pos] : (1 : ℤ) ≤ k₁ - k₀)
      nlinarith [Real.two_le_pi, min_le_right (δ / 2) 1]
  have hmem : φ₀ + min (δ / 2) 1 ∈ Set.Ioo (φ₀ - δ) (φ₀ + δ) :=
    ⟨by linarith, by linarith [min_le_left (δ / 2) 1]⟩
  exact hne (by rw [hconst _ hmem, hconst φ₀ ⟨by linarith, by linarith⟩])

private lemma nonneg_of_sq_mul_nonneg {f : ℝ → ℝ} (hf : Continuous f) (c : ℝ)
    (hsq : ∀ φ : ℝ, 0 ≤ (Real.cos φ - c) ^ 2 * f φ) :
    ∀ φ : ℝ, 0 ≤ f φ := by
  intro φ₀
  by_cases hne : Real.cos φ₀ ≠ c
  · exact nonneg_of_mul_nonneg_right (hsq φ₀) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  · push Not at hne
    by_contra hlt
    push Not at hlt
    obtain ⟨δ, hδ, hδ_neg⟩ := Metric.continuousAt_iff.mp hf.continuousAt (-f φ₀ / 2) (by linarith)
    obtain ⟨φ, hφ_mem, hφ_ne⟩ := cos_ne_const_near φ₀ c δ hδ
    have hdist : dist φ φ₀ < δ := by
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hφ_mem.1], by linarith [hφ_mem.2]⟩
    have hfx : f φ < 0 := by
      have := hδ_neg hdist
      rw [Real.dist_eq, abs_lt] at this
      linarith
    have hpos_sq : 0 < (Real.cos φ - c) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hφ_ne)
    have := hsq φ
    nlinarith

private lemma normSq_eval_of_real_factor (F₁ : Polynomial ℝ) (φ : ℝ) :
    ((‖(F₁.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))‖ ^ 2 : ℝ) : ℂ) =
      (F₁.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ)) *
        (F₁.map (algebraMap ℝ ℂ)).eval (Complex.exp (-Complex.I * φ)) := by
  have hstar : star (Complex.exp (Complex.I * (φ : ℂ))) = Complex.exp (-Complex.I * (φ : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj]; simp
  have h1 : (F₁.map (algebraMap ℝ ℂ)).eval (Complex.exp (-Complex.I * (φ : ℂ))) =
      star ((F₁.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (φ : ℂ)))) := by
    rw [← hstar, eval_map_conj]
  rw [h1, ← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj]

/-- **Real Fejér–Riesz Factorization Theorem**:
every `d`-palindromic real polynomial `P : Polynomial ℝ` (`P.natDegree ≤ 2 * d`) whose Laurent
unit-circle evaluation `e^{-i d φ} P(e^{i φ})` is everywhere nonnegative admits a real polynomial
`R : Polynomial ℝ` of degree `≤ d` such that
`e^{-i d φ} P(e^{i φ}) = |R(e^{i φ})|^2` for all `φ : ℝ`. -/
theorem fejerRiesz_real :
    ∀ d : ℕ, ∀ P : Polynomial ℝ,
      IsPalindromic d P →
      (∀ φ : ℝ, 0 ≤ (Complex.exp (-Complex.I * d * φ) *
        (P.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))).re) →
      ∃ R : Polynomial ℝ, R.natDegree ≤ d ∧ ∀ φ : ℝ,
        Complex.exp (-Complex.I * d * φ) *
          (P.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ)) =
          ((‖(R.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))‖ ^ 2 : ℝ) : ℂ) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro P hP hnonneg
    rcases eq_or_ne d 0 with rfl | hd0
    · obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp (Nat.le_zero.mp hP.1)
      have hc : 0 ≤ c := by simpa using hnonneg 0
      refine ⟨Polynomial.C (Real.sqrt c), by simp, fun φ ↦ ?_⟩
      simp [Complex.coe_algebraMap, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hc]
    · have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
      by_cases hP0 : P = 0
      · subst hP0
        refine ⟨0, by simp, fun φ ↦ by simp⟩
      · by_cases hzero : P.coeff 0 = 0
        · let Q : Polynomial ℝ := P.divX
          have hXQ : P = Polynomial.X * Q := by
            simpa [Q, hzero] using (Polynomial.X_mul_divX_add P).symm
          have hP2d : P.coeff (2 * d) = 0 := by
            have := hP.2 0 (by omega)
            rw [Nat.sub_zero] at this
            rwa [← this]
          have hQdeg : Q.natDegree ≤ 2 * (d - 1) := by
            refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
            rw [Polynomial.coeff_divX]
            rcases eq_or_ne (k + 1) (2 * d) with hk1 | hk1
            · rw [hk1, hP2d]
            · exact Polynomial.coeff_eq_zero_of_natDegree_lt
                (lt_of_le_of_lt hP.1 (by omega))
          have hQpal : IsPalindromic (d - 1) Q := by
            refine ⟨hQdeg, fun k hk ↦ ?_⟩
            rw [Polynomial.coeff_divX, Polynomial.coeff_divX]
            have := hP.2 (k + 1) (by omega)
            rwa [show 2 * d - (k + 1) = 2 * (d - 1) - k + 1 by omega] at this
          have hQ_eval : ∀ φ : ℝ,
              Complex.exp (-Complex.I * (d - 1 : ℕ) * φ) *
                (Q.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ)) =
              Complex.exp (-Complex.I * d * φ) *
                (P.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ)) := fun φ ↦ by
            have h1 : Complex.exp (-Complex.I * (d : ℂ) * (φ : ℂ)) =
                Complex.exp (-Complex.I * ((d - 1 : ℕ) : ℂ) * (φ : ℂ)) *
                  Complex.exp (-Complex.I * (φ : ℂ)) := by
              rw [← Complex.exp_add]; congr 1
              have hcast : ((d : ℕ) : ℂ) = ((d - 1 : ℕ) : ℂ) + 1 := by
                exact_mod_cast (Nat.sub_add_cancel hdpos).symm
              rw [hcast]; ring
            have h2 : Complex.exp (-Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ)) =
                1 := by
              rw [← Complex.exp_add]; simp
            rw [h1, hXQ, Polynomial.map_mul, Polynomial.eval_mul, Polynomial.map_X,
              Polynomial.eval_X]
            linear_combination
              -((Q.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (φ : ℂ))) *
                Complex.exp (-Complex.I * ((d - 1 : ℕ) : ℂ) * (φ : ℂ))) * h2
          obtain ⟨R, hRdeg, hR⟩ := ih (d - 1) (by omega) Q hQpal fun φ ↦ by
            rw [hQ_eval φ]; exact hnonneg φ
          refine ⟨R, hRdeg.trans (by omega), fun φ ↦ ?_⟩
          rw [← hQ_eval φ, hR φ]
        · have hP_deg2d : (P.map (algebraMap ℝ ℂ)).natDegree = 2 * d := by
            rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
            refine le_antisymm hP.1 (Polynomial.le_natDegree_of_ne_zero ?_)
            have hcoeff0 := hP.2 0 (by omega)
            rw [Nat.sub_zero] at hcoeff0
            rwa [← hcoeff0]
          have hP_posdeg : 0 < (P.map (algebraMap ℝ ℂ)).natDegree := by omega
          obtain ⟨α_raw, hα_raw⟩ := IsAlgClosed.exists_root (P.map (algebraMap ℝ ℂ))
            (by
              rw [Polynomial.degree_eq_natDegree (by
                intro h; rw [h, Polynomial.natDegree_zero] at hP_posdeg; omega)]
              exact_mod_cast hP_posdeg.ne')
          have hα_raw_ne0 : α_raw ≠ 0 := by
            intro h0
            rw [h0, Polynomial.IsRoot, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map,
              Complex.coe_algebraMap, Complex.ofReal_eq_zero] at hα_raw
            exact hzero hα_raw
          let α : ℂ := if ‖α_raw‖ ≤ 1 then α_raw else α_raw⁻¹
          have hα_root : (P.map (algebraMap ℝ ℂ)).IsRoot α := by
            dsimp only [α]
            split_ifs
            · exact hα_raw
            · rw [Polynomial.IsRoot]
              have := isPalindromic_eval_inv hP hα_raw_ne0
              rw [Polynomial.IsRoot.eq_zero hα_raw] at this
              have hpow_ne0 : α_raw ^ (2 * d) ≠ 0 := pow_ne_zero _ hα_raw_ne0
              simpa [hpow_ne0] using this.symm
          have hα_ne0 : α ≠ 0 := by
            dsimp only [α]; split_ifs
            · exact hα_raw_ne0
            · exact inv_ne_zero hα_raw_ne0
          have hα_norm_le : ‖α‖ ≤ 1 := by
            dsimp only [α]; split_ifs with hle
            · exact hle
            · rw [norm_inv]; exact inv_le_one_of_one_le₀ (by linarith)
          have hα_inv_root : (P.map (algebraMap ℝ ℂ)).IsRoot α⁻¹ := by
            have := isPalindromic_eval_inv hP hα_ne0
            rw [Polynomial.IsRoot.eq_zero hα_root] at this
            have hpow_ne0 : α ^ (2 * d) ≠ 0 := pow_ne_zero _ hα_ne0
            simpa [Polynomial.IsRoot, hpow_ne0] using this.symm
          by_cases hnorm_lt : ‖α‖ < 1
          · by_cases him : α.im = 0
            · -- Subcase 1: real root r with 0 < |r| < 1
              set r : ℝ := α.re
              have hα_eq : α = (r : ℂ) := Complex.ext rfl him
              have hr_ne0 : r ≠ 0 := fun h ↦ hα_ne0 (by simp [hα_eq, h])
              have hr_abs_lt : |r| < 1 := by simpa [hα_eq, Complex.norm_real] using hnorm_lt
              have hr_ne_inv : r ≠ r⁻¹ := by
                intro h
                have hr2 : r ^ 2 = 1 := by
                  calc r ^ 2 = r * r := sq r
                    _ = r * r⁻¹ := by nth_rw 2 [h]
                    _ = 1 := mul_inv_cancel₀ hr_ne0
                have hr1 : |r| = 1 := by rw [← sq_abs] at hr2; nlinarith [abs_nonneg r]
                linarith
              have hroot_r : P.IsRoot r :=
                isRoot_of_map_isRoot_ofReal (by simpa [hα_eq] using hα_root)
              have hroot_rinv : P.IsRoot r⁻¹ :=
                isRoot_of_map_isRoot_ofReal (by simpa [hα_eq] using hα_inv_root)
              let F : Polynomial ℝ :=
                (Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C r⁻¹)
              obtain ⟨Q, hPQ⟩ := mul_dvd_of_isRoot_of_ne hroot_r hroot_rinv hr_ne_inv
              change P = F * Q at hPQ
              have hF_eq : F = Polynomial.X ^ 2 - Polynomial.C (r + r⁻¹) * Polynomial.X + 1 := by
                calc F = Polynomial.X ^ 2 - Polynomial.C (r + r⁻¹) * Polynomial.X +
                      Polynomial.C (r * r⁻¹) := by
                      simp only [F, Polynomial.C_add, Polynomial.C_mul]; ring
                  _ = Polynomial.X ^ 2 - Polynomial.C (r + r⁻¹) * Polynomial.X + 1 := by
                      rw [mul_inv_cancel₀ hr_ne0, Polynomial.C_1]
              have hFdeg : F.natDegree = 2 := by rw [hF_eq]; compute_degree!
              have hFne0 : F ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hFdeg; omega
              have hFpal : IsPalindromic 1 F := by
                rw [hF_eq]; exact isPalindromic_quad (r + r⁻¹)
              have hPpal' : IsPalindromic (1 + (d - 1)) P := by
                rwa [show 1 + (d - 1) = d by omega]
              have hQpal : IsPalindromic (d - 1) Q :=
                isPalindromic_div_of_mul hPpal' hFpal hFne0 hFdeg hPQ
              have hFeval : ∀ φ : ℝ,
                  Complex.exp (-Complex.I * φ) *
                    (F.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ)) =
                    ((-r⁻¹ : ℝ) : ℂ) *
                      ((‖((Polynomial.X - Polynomial.C (r : ℂ)).eval
                        (Complex.exp (Complex.I * φ)))‖ ^ 2 : ℝ) : ℂ) := fun φ ↦ by
                have hexp_inv : Complex.exp (-Complex.I * (φ : ℂ)) *
                    Complex.exp (Complex.I * (φ : ℂ)) = 1 := by
                  rw [← Complex.exp_add]; simp
                have hstar_w : star (Complex.exp (Complex.I * (φ : ℂ)) - (r : ℂ)) =
                    Complex.exp (-Complex.I * (φ : ℂ)) - (r : ℂ) := by
                  rw [star_sub, Complex.star_def, ← Complex.exp_conj]; simp
                have hns : ((‖Complex.exp (Complex.I * (φ : ℂ)) - (r : ℂ)‖ ^ 2 : ℝ) : ℂ) =
                    (Complex.exp (Complex.I * (φ : ℂ)) - (r : ℂ)) *
                      (Complex.exp (-Complex.I * (φ : ℂ)) - (r : ℂ)) := by
                  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def, hstar_w]
                rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, hns]
                simp only [F, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
                  Polynomial.map_C, Complex.coe_algebraMap, Polynomial.eval_mul,
                  Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
                have hr_inv : (r : ℂ) * ((r⁻¹ : ℝ) : ℂ) = 1 := by
                  exact_mod_cast mul_inv_cancel₀ hr_ne0
                have hleft : Complex.exp (-Complex.I * (φ : ℂ)) *
                    ((Complex.exp (Complex.I * (φ : ℂ)) - (r : ℂ)) *
                      (Complex.exp (Complex.I * (φ : ℂ)) - ((r⁻¹ : ℝ) : ℂ))) =
                    (Complex.exp (Complex.I * (φ : ℂ)) - (r : ℂ)) *
                      (1 - ((r⁻¹ : ℝ) : ℂ) * Complex.exp (-Complex.I * (φ : ℂ))) := by
                  calc Complex.exp (-Complex.I * (φ : ℂ)) *
                        ((Complex.exp (Complex.I * (φ : ℂ)) - (r : ℂ)) *
                          (Complex.exp (Complex.I * (φ : ℂ)) - ((r⁻¹ : ℝ) : ℂ)))
                      = (Complex.exp (Complex.I * (φ : ℂ)) - (r : ℂ)) *
                          (Complex.exp (-Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ)) -
                            ((r⁻¹ : ℝ) : ℂ) * Complex.exp (-Complex.I * (φ : ℂ))) := by ring
                    _ = _ := by rw [hexp_inv]
                have hright : ((-r⁻¹ : ℝ) : ℂ) *
                    ((Complex.exp (Complex.I * (φ : ℂ)) - (r : ℂ)) *
                      (Complex.exp (-Complex.I * (φ : ℂ)) - (r : ℂ))) =
                    (Complex.exp (Complex.I * (φ : ℂ)) - (r : ℂ)) *
                      ((r : ℂ) * ((r⁻¹ : ℝ) : ℂ) -
                        ((r⁻¹ : ℝ) : ℂ) * Complex.exp (-Complex.I * (φ : ℂ))) := by
                  push_cast; ring
                rw [hleft, hright, hr_inv]
              have hsplit_eval : ∀ φ : ℝ,
                  Complex.exp (-Complex.I * d * φ) *
                    (P.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ)) =
                  (Complex.exp (-Complex.I * φ) *
                    (F.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))) *
                  (Complex.exp (-Complex.I * (d - 1 : ℕ) * φ) *
                    (Q.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))) := fun φ ↦ by
                have hexp : Complex.exp (-Complex.I * (d : ℂ) * (φ : ℂ)) =
                    Complex.exp (-Complex.I * (φ : ℂ)) *
                      Complex.exp (-Complex.I * ((d - 1 : ℕ) : ℂ) * (φ : ℂ)) := by
                  rw [← Complex.exp_add]; congr 1
                  have hcast : ((d : ℕ) : ℂ) = ((d - 1 : ℕ) : ℂ) + 1 := by
                    exact_mod_cast (Nat.sub_add_cancel hdpos).symm
                  rw [hcast]; ring
                rw [hPQ, Polynomial.map_mul, Polynomial.eval_mul, hexp]; ring
              have hnorm_pos : ∀ φ : ℝ,
                  0 < ‖Complex.exp (Complex.I * (φ : ℂ)) - (r : ℂ)‖ ^ 2 := fun φ ↦ by
                have hne : Complex.exp (Complex.I * (φ : ℂ)) - (r : ℂ) ≠ 0 := by
                  intro h0
                  have heq := congrArg norm (sub_eq_zero.mp h0)
                  rw [Complex.norm_exp_I_mul_ofReal, Complex.norm_real, Real.norm_eq_abs] at heq
                  linarith
                exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne)
              rcases lt_or_gt_of_ne hr_ne0 with hr_neg | hr_pos
              · have hQ_nonneg : ∀ φ : ℝ, 0 ≤ (Complex.exp (-Complex.I * (d - 1 : ℕ) * φ) *
                    (Q.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))).re := fun φ ↦ by
                  have hre := hnonneg φ
                  rw [hsplit_eval φ, hFeval φ, Complex.mul_re] at hre
                  have him0 : ((((-r⁻¹ : ℝ) : ℂ) *
                      ((‖((Polynomial.X - Polynomial.C (r : ℂ)).eval
                        (Complex.exp (Complex.I * φ)))‖ ^ 2 : ℝ) : ℂ)).im) = 0 := by
                    rw [← Complex.ofReal_mul, Complex.ofReal_im]
                  rw [him0, zero_mul, sub_zero] at hre
                  have hre0 : ((((-r⁻¹ : ℝ) : ℂ) *
                      ((‖((Polynomial.X - Polynomial.C (r : ℂ)).eval
                        (Complex.exp (Complex.I * φ)))‖ ^ 2 : ℝ) : ℂ)).re) =
                      -r⁻¹ * ‖Complex.exp (Complex.I * (φ : ℂ)) - (r : ℂ)‖ ^ 2 := by
                    rw [← Complex.ofReal_mul, Complex.ofReal_re]
                    simp [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
                  rw [hre0] at hre
                  have hpos : 0 < -r⁻¹ * ‖Complex.exp (Complex.I * (φ : ℂ)) - (r : ℂ)‖ ^ 2 :=
                    mul_pos (neg_pos.mpr (inv_lt_zero.mpr hr_neg)) (hnorm_pos φ)
                  exact nonneg_of_mul_nonneg_right hre hpos
                obtain ⟨R₀, hR₀deg, hR₀⟩ := ih (d - 1) (by omega) Q hQpal hQ_nonneg
                refine ⟨Polynomial.C (Real.sqrt (-r⁻¹)) * (Polynomial.X - Polynomial.C r) * R₀,
                  ?_, fun φ ↦ ?_⟩
                · have h1 : (Polynomial.C (Real.sqrt (-r⁻¹)) *
                      (Polynomial.X - Polynomial.C r)).natDegree ≤ 1 := by compute_degree!
                  exact Polynomial.natDegree_mul_le.trans (by omega)
                · rw [hsplit_eval φ, hFeval φ, hR₀ φ]
                  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C,
                    Polynomial.map_X, Complex.coe_algebraMap, Polynomial.eval_mul,
                    Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, norm_mul, mul_pow,
                    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
                    Real.sq_sqrt (neg_nonneg.mpr (inv_lt_zero.mpr hr_neg).le)]
                  push_cast; ring
              · have hQ_nonneg : ∀ φ : ℝ, 0 ≤ (Complex.exp (-Complex.I * (d - 1 : ℕ) * φ) *
                    ((-Q).map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))).re :=
                  fun φ ↦ by
                  have hre := hnonneg φ
                  rw [hsplit_eval φ, hFeval φ, Complex.mul_re] at hre
                  have him0 : ((((-r⁻¹ : ℝ) : ℂ) *
                      ((‖((Polynomial.X - Polynomial.C (r : ℂ)).eval
                        (Complex.exp (Complex.I * φ)))‖ ^ 2 : ℝ) : ℂ)).im) = 0 := by
                    rw [← Complex.ofReal_mul, Complex.ofReal_im]
                  rw [him0, zero_mul, sub_zero] at hre
                  have hre0 : ((((-r⁻¹ : ℝ) : ℂ) *
                      ((‖((Polynomial.X - Polynomial.C (r : ℂ)).eval
                        (Complex.exp (Complex.I * φ)))‖ ^ 2 : ℝ) : ℂ)).re) =
                      -r⁻¹ * ‖Complex.exp (Complex.I * (φ : ℂ)) - (r : ℂ)‖ ^ 2 := by
                    rw [← Complex.ofReal_mul, Complex.ofReal_re]
                    simp [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
                  rw [hre0] at hre
                  have hneg_fac :
                      -r⁻¹ * ‖Complex.exp (Complex.I * (φ : ℂ)) - (r : ℂ)‖ ^ 2 < 0 :=
                    mul_neg_of_neg_of_pos (neg_lt_zero.mpr (inv_pos.mpr hr_pos)) (hnorm_pos φ)
                  have hle0 : (Complex.exp (-Complex.I * (d - 1 : ℕ) * φ) *
                      (Q.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))).re ≤ 0 := by
                    by_contra hgt
                    push Not at hgt
                    have hmul_neg : (-r⁻¹ * ‖Complex.exp (Complex.I * (φ : ℂ)) - (r : ℂ)‖ ^ 2) *
                        (Complex.exp (-Complex.I * (d - 1 : ℕ) * φ) *
                          (Q.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))).re < 0 :=
                      mul_neg_of_neg_of_pos hneg_fac hgt
                    linarith
                  simpa [Polynomial.map_neg, Polynomial.eval_neg, mul_neg] using neg_nonneg.mpr hle0
                obtain ⟨R₀, hR₀deg, hR₀⟩ := ih (d - 1) (by omega) (-Q) (isPalindromic_neg hQpal)
                  hQ_nonneg
                refine ⟨Polynomial.C (Real.sqrt r⁻¹) * (Polynomial.X - Polynomial.C r) * R₀,
                  ?_, fun φ ↦ ?_⟩
                · have h1 : (Polynomial.C (Real.sqrt r⁻¹) *
                      (Polynomial.X - Polynomial.C r)).natDegree ≤ 1 := by compute_degree!
                  exact Polynomial.natDegree_mul_le.trans (by omega)
                · have hR₀' : Complex.exp (-Complex.I * (d - 1 : ℕ) * φ) *
                      (Q.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ)) =
                      -((‖(R₀.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))‖ ^ 2 : ℝ) :
                        ℂ) := by
                    have h := hR₀ φ
                    simp only [Polynomial.map_neg, Polynomial.eval_neg, mul_neg] at h
                    exact neg_eq_iff_eq_neg.mp h
                  rw [hsplit_eval φ, hFeval φ, hR₀']
                  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C,
                    Polynomial.map_X, Complex.coe_algebraMap, Polynomial.eval_mul,
                    Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, norm_mul, mul_pow,
                    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
                    Real.sq_sqrt (inv_pos.mpr hr_pos).le]
                  push_cast; ring
            · -- Subcase 2: non-real root α with 0 < ‖α‖ < 1
              let F₁ : Polynomial ℝ := Polynomial.X ^ 2 - Polynomial.C (2 * α.re) * Polynomial.X +
                Polynomial.C (Complex.normSq α)
              let F₂ : Polynomial ℝ := Polynomial.X ^ 2 -
                Polynomial.C (2 * α⁻¹.re) * Polynomial.X + Polynomial.C (Complex.normSq α⁻¹)
              have hF₁_map : F₁.map (algebraMap ℝ ℂ) =
                  (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C (star α)) := by
                have hadd : α + star α = ((2 * α.re : ℝ) : ℂ) := by
                  apply Complex.ext <;> simp [two_mul]
                have hmul : α * star α = ((Complex.normSq α : ℝ) : ℂ) := by
                  rw [Complex.star_def, Complex.mul_conj]
                calc F₁.map (algebraMap ℝ ℂ)
                    = Polynomial.X ^ 2 - Polynomial.C ((2 * α.re : ℝ) : ℂ) * Polynomial.X +
                        Polynomial.C ((Complex.normSq α : ℝ) : ℂ) := by
                      simp [F₁, Complex.coe_algebraMap]
                  _ = Polynomial.X ^ 2 - Polynomial.C (α + star α) * Polynomial.X +
                        Polynomial.C (α * star α) := by rw [hadd, hmul]
                  _ = (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C (star α)) := by
                      simp only [Polynomial.C_add, Polynomial.C_mul]; ring
              have hF₂_map : F₂.map (algebraMap ℝ ℂ) =
                  (Polynomial.X - Polynomial.C α⁻¹) *
                    (Polynomial.X - Polynomial.C (star α⁻¹)) := by
                have hadd : α⁻¹ + star α⁻¹ = ((2 * α⁻¹.re : ℝ) : ℂ) := by
                  apply Complex.ext <;> simp [two_mul]; ring
                have hmul : α⁻¹ * star α⁻¹ = ((Complex.normSq α⁻¹ : ℝ) : ℂ) := by
                  rw [Complex.star_def, Complex.mul_conj]
                calc F₂.map (algebraMap ℝ ℂ)
                    = Polynomial.X ^ 2 - Polynomial.C ((2 * α⁻¹.re : ℝ) : ℂ) * Polynomial.X +
                        Polynomial.C ((Complex.normSq α⁻¹ : ℝ) : ℂ) := by
                      simp [F₂, Complex.coe_algebraMap]
                  _ = Polynomial.X ^ 2 - Polynomial.C (α⁻¹ + star α⁻¹) * Polynomial.X +
                        Polynomial.C (α⁻¹ * star α⁻¹) := by rw [hadd, hmul]
                  _ = (Polynomial.X - Polynomial.C α⁻¹) *
                        (Polynomial.X - Polynomial.C (star α⁻¹)) := by
                      simp only [Polynomial.C_add, Polynomial.C_mul]; ring
              have hstar_root : (P.map (algebraMap ℝ ℂ)).IsRoot (star α) := by
                rw [Polynomial.IsRoot, eval_map_conj, Polynomial.IsRoot.eq_zero hα_root, star_zero]
              have hne_conj : α ≠ star α := fun h ↦ him (by
                have := congrArg Complex.im h
                simp only [Complex.star_def, Complex.conj_im] at this
                linarith)
              have hne_inv_conj : α⁻¹ ≠ star α⁻¹ := fun h ↦ by
                have him_inv : α⁻¹.im ≠ 0 := by
                  rw [Complex.inv_im, neg_div, ne_eq, neg_eq_zero, div_eq_zero_iff]
                  exact not_or.mpr ⟨him, (Complex.normSq_pos.mpr hα_ne0).ne'⟩
                have := congrArg Complex.im h
                simp only [Complex.star_def, Complex.conj_im] at this
                exact him_inv (by linarith)
              have hF₁_dvd_C : F₁.map (algebraMap ℝ ℂ) ∣ P.map (algebraMap ℝ ℂ) := by
                rw [hF₁_map]
                exact mul_dvd_of_isRoot_of_ne hα_root hstar_root hne_conj
              obtain ⟨Q₁, hPQ₁⟩ := dvd_of_map_complex_dvd F₁ P hF₁_dvd_C
              have hQ₁_inv : (Q₁.map (algebraMap ℝ ℂ)).IsRoot α⁻¹ := by
                have h0 := Polynomial.IsRoot.eq_zero hα_inv_root
                rw [hPQ₁, Polynomial.map_mul, Polynomial.eval_mul] at h0
                have hF₁_ne0 : (F₁.map (algebraMap ℝ ℂ)).eval α⁻¹ ≠ 0 := by
                  rw [hF₁_map, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_sub,
                    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C]
                  refine mul_ne_zero (sub_ne_zero.mpr ?_) (sub_ne_zero.mpr ?_)
                  · intro heq
                    have hnorm := congrArg norm heq
                    rw [norm_inv] at hnorm
                    have : ‖α‖ ^ 2 = 1 := by
                      calc ‖α‖ ^ 2 = ‖α‖ * ‖α‖ := sq ‖α‖
                        _ = ‖α‖ * ‖α‖⁻¹ := by nth_rw 2 [← hnorm]
                        _ = 1 := mul_inv_cancel₀ (norm_ne_zero_iff.mpr hα_ne0)
                    have : ‖α‖ = 1 := by nlinarith [norm_nonneg α]
                    linarith
                  · intro heq
                    have hnorm := congrArg norm heq
                    rw [norm_inv, norm_star] at hnorm
                    have : ‖α‖ ^ 2 = 1 := by
                      calc ‖α‖ ^ 2 = ‖α‖ * ‖α‖ := sq ‖α‖
                        _ = ‖α‖ * ‖α‖⁻¹ := by nth_rw 2 [← hnorm]
                        _ = 1 := mul_inv_cancel₀ (norm_ne_zero_iff.mpr hα_ne0)
                    have : ‖α‖ = 1 := by nlinarith [norm_nonneg α]
                    linarith
                exact mul_eq_zero.mp h0 |>.resolve_left hF₁_ne0
              have hQ₁_star_inv : (Q₁.map (algebraMap ℝ ℂ)).IsRoot (star α⁻¹) := by
                rw [Polynomial.IsRoot, eval_map_conj, Polynomial.IsRoot.eq_zero hQ₁_inv, star_zero]
              have hF₂_dvd_C : F₂.map (algebraMap ℝ ℂ) ∣ Q₁.map (algebraMap ℝ ℂ) := by
                rw [hF₂_map]
                exact mul_dvd_of_isRoot_of_ne hQ₁_inv hQ₁_star_inv hne_inv_conj
              obtain ⟨Q, hQ₁Q⟩ := dvd_of_map_complex_dvd F₂ Q₁ hF₂_dvd_C
              let F : Polynomial ℝ := F₁ * F₂
              have hPQ : P = F * Q := by rw [hPQ₁, hQ₁Q, mul_assoc]
              have hF₁_deg : F₁.natDegree = 2 := by dsimp only [F₁]; compute_degree!
              have hF₂_deg : F₂.natDegree = 2 := by dsimp only [F₂]; compute_degree!
              have hF₁_ne0 : F₁ ≠ 0 := fun h ↦ by
                rw [h, Polynomial.natDegree_zero] at hF₁_deg; omega
              have hF₂_ne0 : F₂ ≠ 0 := fun h ↦ by
                rw [h, Polynomial.natDegree_zero] at hF₂_deg; omega
              have hFdeg : F.natDegree = 4 := by
                rw [Polynomial.natDegree_mul hF₁_ne0 hF₂_ne0, hF₁_deg, hF₂_deg]
              have hFne0 : F ≠ 0 := mul_ne_zero hF₁_ne0 hF₂_ne0
              have hd2 : 2 ≤ d := by
                have := Polynomial.natDegree_le_of_dvd ⟨Q, hPQ⟩ hP0
                have hPd := hP.1
                omega
              have hns_pos : 0 < Complex.normSq α := Complex.normSq_pos.mpr hα_ne0
              have hF₁_w : ∀ w : ℂ, w ≠ 0 →
                  (F₁.map (algebraMap ℝ ℂ)).eval w =
                    ((Complex.normSq α : ℝ) : ℂ) * w ^ 2 * (F₂.map (algebraMap ℝ ℂ)).eval w⁻¹ := by
                intro w hw
                rw [hF₁_map, hF₂_map]
                simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
                  Polynomial.eval_C]
                have h1 : α * star α = ((Complex.normSq α : ℝ) : ℂ) := by
                  rw [Complex.star_def, Complex.mul_conj]
                have hαs : star α ≠ 0 := star_ne_zero.mpr hα_ne0
                have hst_inv : star (α⁻¹) = (star α)⁻¹ := map_inv₀ (starRingEnd ℂ) α
                rw [hst_inv, ← h1]
                field_simp [hα_ne0, hαs, hw]; ring
              have hF₂_w : ∀ w : ℂ, w ≠ 0 →
                  (F₂.map (algebraMap ℝ ℂ)).eval w =
                    (((Complex.normSq α)⁻¹ : ℝ) : ℂ) * w ^ 2 *
                      (F₁.map (algebraMap ℝ ℂ)).eval w⁻¹ := by
                intro w hw
                have hnsC : ((Complex.normSq α : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hns_pos.ne'
                have h := hF₁_w w⁻¹ (inv_ne_zero hw)
                rw [inv_inv] at h
                rw [h, Complex.ofReal_inv]
                field_simp [hnsC, hw]
              have hF_eval : ∀ φ : ℝ,
                  Complex.exp (-2 * Complex.I * φ) *
                    (F.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ)) =
                    (((Complex.normSq α)⁻¹ : ℝ) : ℂ) *
                      ((‖(F₁.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))‖ ^ 2 : ℝ) :
                        ℂ) := fun φ ↦ by
                have hw : Complex.exp (Complex.I * (φ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
                have hwinv : (Complex.exp (Complex.I * (φ : ℂ)))⁻¹ =
                    Complex.exp (-Complex.I * (φ : ℂ)) := by
                  rw [← Complex.exp_neg]; congr 1; ring
                have hexp2 : Complex.exp (-2 * Complex.I * (φ : ℂ)) *
                    Complex.exp (Complex.I * (φ : ℂ)) ^ 2 = 1 := by
                  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
                  have : -2 * Complex.I * (φ : ℂ) + (2 : ℕ) * (Complex.I * (φ : ℂ)) = 0 := by
                    push_cast; ring
                  rw [this, Complex.exp_zero]
                rw [Polynomial.map_mul, Polynomial.eval_mul, hF₂_w _ hw, hwinv,
                  normSq_eval_of_real_factor F₁ φ]
                linear_combination
                  (((Complex.normSq α)⁻¹ : ℝ) : ℂ) *
                    (F₁.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (φ : ℂ))) *
                    (F₁.map (algebraMap ℝ ℂ)).eval (Complex.exp (-Complex.I * (φ : ℂ))) *
                    hexp2
              have hFpal : IsPalindromic 2 F := by
                refine isPalindromic_of_eval_inv hFdeg.le fun w hw ↦ ?_
                rw [Polynomial.map_mul, Polynomial.eval_mul, Polynomial.eval_mul,
                  hF₁_w w hw, hF₂_w w hw]
                have hns_mul : ((Complex.normSq α : ℝ) : ℂ) * (((Complex.normSq α)⁻¹ : ℝ) : ℂ) =
                    1 := by exact_mod_cast mul_inv_cancel₀ hns_pos.ne'
                linear_combination
                  w ^ 4 * (F₁.map (algebraMap ℝ ℂ)).eval w⁻¹ *
                    (F₂.map (algebraMap ℝ ℂ)).eval w⁻¹ * hns_mul
              have hPpal' : IsPalindromic (2 + (d - 2)) P := by
                rwa [show 2 + (d - 2) = d by omega]
              have hQpal : IsPalindromic (d - 2) Q :=
                isPalindromic_div_of_mul hPpal' hFpal hFne0 hFdeg hPQ
              have hsplit_eval : ∀ φ : ℝ,
                  Complex.exp (-Complex.I * d * φ) *
                    (P.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ)) =
                  (Complex.exp (-2 * Complex.I * φ) *
                    (F.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))) *
                  (Complex.exp (-Complex.I * (d - 2 : ℕ) * φ) *
                    (Q.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))) := fun φ ↦ by
                have hexp : Complex.exp (-Complex.I * (d : ℂ) * (φ : ℂ)) =
                    Complex.exp (-2 * Complex.I * (φ : ℂ)) *
                      Complex.exp (-Complex.I * ((d - 2 : ℕ) : ℂ) * (φ : ℂ)) := by
                  rw [← Complex.exp_add]; congr 1
                  have hcast : ((d : ℕ) : ℂ) = ((d - 2 : ℕ) : ℂ) + 2 := by
                    exact_mod_cast (Nat.sub_add_cancel hd2).symm
                  rw [hcast]; ring
                rw [hPQ, Polynomial.map_mul, Polynomial.eval_mul, hexp]; ring
              have hF₁_pos : ∀ φ : ℝ,
                  0 < ‖(F₁.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))‖ ^ 2 :=
                fun φ ↦ by
                have hne : (F₁.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ)) ≠ 0 := by
                  rw [hF₁_map, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_sub,
                    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C]
                  refine mul_ne_zero (sub_ne_zero.mpr ?_) (sub_ne_zero.mpr ?_)
                  · intro heq
                    have hn := congrArg norm heq
                    rw [Complex.norm_exp_I_mul_ofReal] at hn
                    linarith
                  · intro heq
                    have hn := congrArg norm heq
                    rw [Complex.norm_exp_I_mul_ofReal, norm_star] at hn
                    linarith
                exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne)
              have hQ_nonneg : ∀ φ : ℝ, 0 ≤ (Complex.exp (-Complex.I * (d - 2 : ℕ) * φ) *
                    (Q.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))).re := fun φ ↦ by
                have hre := hnonneg φ
                rw [hsplit_eval φ, hF_eval φ, Complex.mul_re] at hre
                have him0 : ((((Complex.normSq α)⁻¹ : ℝ) : ℂ) *
                    ((‖(F₁.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))‖ ^ 2 : ℝ) :
                      ℂ)).im = 0 := by
                  rw [← Complex.ofReal_mul, Complex.ofReal_im]
                rw [him0, zero_mul, sub_zero] at hre
                have hre0 : ((((Complex.normSq α)⁻¹ : ℝ) : ℂ) *
                    ((‖(F₁.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))‖ ^ 2 : ℝ) :
                      ℂ)).re =
                    (Complex.normSq α)⁻¹ *
                      ‖(F₁.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))‖ ^ 2 := by
                  rw [← Complex.ofReal_mul, Complex.ofReal_re]
                rw [hre0] at hre
                have hpos : 0 < (Complex.normSq α)⁻¹ *
                    ‖(F₁.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))‖ ^ 2 :=
                  mul_pos (inv_pos.mpr hns_pos) (hF₁_pos φ)
                exact nonneg_of_mul_nonneg_right hre hpos
              obtain ⟨R₀, hR₀deg, hR₀⟩ := ih (d - 2) (by omega) Q hQpal hQ_nonneg
              refine ⟨Polynomial.C ‖α‖⁻¹ * F₁ * R₀, ?_, fun φ ↦ ?_⟩
              · have h1 : (Polynomial.C ‖α‖⁻¹ * F₁).natDegree ≤ 2 :=
                  (Polynomial.natDegree_C_mul_le _ _).trans hF₁_deg.le
                exact Polynomial.natDegree_mul_le.trans (by omega)
              · rw [hsplit_eval φ, hF_eval φ, hR₀ φ]
                simp only [Polynomial.map_mul, Polynomial.map_C, Complex.coe_algebraMap,
                  Polynomial.eval_mul, Polynomial.eval_C, norm_mul, mul_pow, Complex.norm_real,
                  Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg α))]
                have hsq_norm : ‖α‖ ^ 2 = Complex.normSq α := (Complex.normSq_eq_norm_sq α).symm
                rw [inv_pow, hsq_norm]
                push_cast; ring
          · -- ‖α‖ = 1
            have hnorm_eq : ‖α‖ = 1 := le_antisymm hα_norm_le (not_lt.mp hnorm_lt)
            by_cases him : α.im = 0
            · -- Subcase 3: α = 1 or α = -1
              have hre_sq : α.re ^ 2 = 1 := by
                have := Complex.normSq_eq_norm_sq α
                rw [hnorm_eq, one_pow, Complex.normSq_apply, him, mul_zero, add_zero] at this
                nlinarith
              rcases sq_eq_one_iff.mp hre_sq with h1 | hn1
              · have hα1 : α = 1 := Complex.ext h1 him
                have hroot1 : P.IsRoot 1 :=
                  isRoot_of_map_isRoot_ofReal (by simpa [hα1] using hα_root)
                obtain ⟨Q₁, hPQ₁⟩ := Polynomial.dvd_iff_isRoot.mpr hroot1
                have hQ₁_root1 : Q₁.IsRoot 1 := by
                  have hinf : (Set.univ \ {(0 : ℂ), (1 : ℂ)}).Infinite :=
                    Set.infinite_univ.sdiff ((Set.finite_singleton (1 : ℂ)).insert 0)
                  have hQ₁_deg : Q₁.natDegree ≤ 2 * d - 1 := by
                    by_cases hq0 : Q₁ = 0
                    · simp [hq0]
                    · have hmul_deg := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero 1) hq0
                      have hxd : (Polynomial.X - Polynomial.C (1 : ℝ)).natDegree = 1 :=
                        Polynomial.natDegree_X_sub_C 1
                      rw [← hPQ₁, hxd] at hmul_deg
                      have hPd := hP.1
                      omega
                  have hQ₁_pal : ∀ w : ℂ, w ≠ 0 → w ≠ 1 →
                      (Q₁.map (algebraMap ℝ ℂ)).eval w =
                        -w ^ (2 * d - 1) * (Q₁.map (algebraMap ℝ ℂ)).eval w⁻¹ := by
                    intro w hw0 hw1
                    have hp := isPalindromic_eval_inv hP hw0
                    simp only [hPQ₁, Polynomial.map_mul, Polynomial.eval_mul,
                      Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
                      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
                      Complex.coe_algebraMap, Complex.ofReal_one] at hp
                    have hfac : w ^ (2 * d) * (w⁻¹ - 1) = -(w - 1) * w ^ (2 * d - 1) := by
                      have hsplit : 2 * d = 1 + (2 * d - 1) := by omega
                      conv_lhs => rw [hsplit, pow_add, pow_one]
                      have : w * (w⁻¹ - 1) = -(w - 1) := by
                        calc w * (w⁻¹ - 1) = w * w⁻¹ - w := by ring
                          _ = 1 - w := by rw [mul_inv_cancel₀ hw0]
                          _ = -(w - 1) := by ring
                      calc w * w ^ (2 * d - 1) * (w⁻¹ - 1)
                          = w ^ (2 * d - 1) * (w * (w⁻¹ - 1)) := by ring
                        _ = -(w - 1) * w ^ (2 * d - 1) := by rw [this]; ring
                    have hwsub : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
                    have hmul_eq : (w - 1) * (Q₁.map (algebraMap ℝ ℂ)).eval w =
                        (w - 1) * (-w ^ (2 * d - 1) * (Q₁.map (algebraMap ℝ ℂ)).eval w⁻¹) := by
                      rw [hp]
                      linear_combination (Q₁.map (algebraMap ℝ ℂ)).eval w⁻¹ * hfac
                    exact mul_left_cancel₀ hwsub hmul_eq
                  have hsub : (Q₁.map (algebraMap ℝ ℂ)) +
                      ((revPoly (2 * d - 1) Q₁).map (algebraMap ℝ ℂ)) = 0 := by
                    refine Polynomial.eq_zero_of_infinite_isRoot _ <| hinf.mono fun w hw ↦ ?_
                    simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_insert_iff,
                      Set.mem_singleton_iff, not_or, true_and] at hw
                    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, Polynomial.eval_add]
                    rw [hQ₁_pal w hw.1 hw.2, revPoly_eval_complex (2 * d - 1) Q₁ hQ₁_deg hw.1]
                    ring
                  have hQ₁_eq : Q₁ = -revPoly (2 * d - 1) Q₁ := by
                    apply Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
                    rw [Polynomial.map_neg]
                    exact eq_neg_of_add_eq_zero_left hsub
                  have hev' : (Q₁.map (algebraMap ℝ ℂ)).eval 1 =
                      -(1 : ℂ) ^ (2 * d - 1) * (Q₁.map (algebraMap ℝ ℂ)).eval 1⁻¹ := by
                    conv_lhs => rw [hQ₁_eq]
                    rw [Polynomial.map_neg, Polynomial.eval_neg,
                      revPoly_eval_complex (2 * d - 1) Q₁ hQ₁_deg one_ne_zero]
                    ring
                  simp only [one_pow, inv_one, neg_mul, one_mul] at hev'
                  have h0C : (Q₁.map (algebraMap ℝ ℂ)).eval 1 = 0 := by
                    have h2 : (2 : ℂ) * (Q₁.map (algebraMap ℝ ℂ)).eval 1 = 0 := by
                      linear_combination hev'
                    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
                  exact isRoot_of_map_isRoot_ofReal (by simpa using h0C)
                obtain ⟨Q, hQ₁Q⟩ := Polynomial.dvd_iff_isRoot.mpr hQ₁_root1
                let F : Polynomial ℝ := (Polynomial.X - 1) ^ 2
                have hPQ : P = F * Q := by
                  rw [hPQ₁, hQ₁Q]; dsimp [F]; simp only [Polynomial.C_1]; ring
                have hF_eq : F = Polynomial.X ^ 2 - Polynomial.C 2 * Polynomial.X + 1 := by
                  dsimp [F]; simp only [Polynomial.C_ofNat]; ring
                have hFdeg : F.natDegree = 2 := by rw [hF_eq]; compute_degree!
                have hFne0 : F ≠ 0 := fun h ↦ by rw [h, Polynomial.natDegree_zero] at hFdeg; omega
                have hFpal : IsPalindromic 1 F := by
                  rw [hF_eq]; exact isPalindromic_quad 2
                have hPpal' : IsPalindromic (1 + (d - 1)) P := by
                  rwa [show 1 + (d - 1) = d by omega]
                have hQpal : IsPalindromic (d - 1) Q :=
                  isPalindromic_div_of_mul hPpal' hFpal hFne0 hFdeg hPQ
                have hFeval : ∀ φ : ℝ,
                    Complex.exp (-Complex.I * φ) *
                      (F.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ)) =
                      ((2 * (Real.cos φ - 1) : ℝ) : ℂ) := fun φ ↦ by
                  rw [hF_eq]
                  simpa using quad_unit_circle_factor_eval 1 φ
                have hsplit_eval : ∀ φ : ℝ,
                    Complex.exp (-Complex.I * d * φ) *
                      (P.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ)) =
                    (Complex.exp (-Complex.I * φ) *
                      (F.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))) *
                    (Complex.exp (-Complex.I * (d - 1 : ℕ) * φ) *
                      (Q.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))) := fun φ ↦ by
                  have hexp : Complex.exp (-Complex.I * (d : ℂ) * (φ : ℂ)) =
                      Complex.exp (-Complex.I * (φ : ℂ)) *
                        Complex.exp (-Complex.I * ((d - 1 : ℕ) : ℂ) * (φ : ℂ)) := by
                    rw [← Complex.exp_add]; congr 1
                    have hcast : ((d : ℕ) : ℂ) = ((d - 1 : ℕ) : ℂ) + 1 := by
                      exact_mod_cast (Nat.sub_add_cancel hdpos).symm
                    rw [hcast]; ring
                  rw [hPQ, Polynomial.map_mul, Polynomial.eval_mul, hexp]; ring
                have hQ_neg_nonneg : ∀ φ : ℝ, 0 ≤ (Complex.exp (-Complex.I * (d - 1 : ℕ) * φ) *
                    ((-Q).map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))).re := by
                  refine nonneg_of_sq_mul_nonneg (continuous_trig_re (d - 1) (-Q)) 1 fun φ ↦ ?_
                  have hre := hnonneg φ
                  rw [hsplit_eval φ, hFeval φ, Complex.mul_re] at hre
                  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
                  have hneg_re : (Complex.exp (-Complex.I * (d - 1 : ℕ) * φ) *
                      ((-Q).map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))).re =
                      -(Complex.exp (-Complex.I * (d - 1 : ℕ) * φ) *
                        (Q.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))).re := by
                    simp [Polynomial.map_neg, Polynomial.eval_neg]
                  rw [hneg_re]
                  have : (Real.cos φ - 1) ^ 2 *
                      (-(Complex.exp (-Complex.I * (d - 1 : ℕ) * φ) *
                        (Q.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))).re) =
                      ((1 - Real.cos φ) / 2) * (2 * (Real.cos φ - 1) *
                        (Complex.exp (-Complex.I * (d - 1 : ℕ) * φ) *
                          (Q.map (algebraMap ℝ ℂ)).eval (Complex.I * φ |> Complex.exp)).re) := by
                    ring
                  rw [this]
                  exact mul_nonneg (by linarith [Real.cos_le_one φ]) hre
                obtain ⟨R₀, hR₀deg, hR₀⟩ := ih (d - 1) (by omega) (-Q) (isPalindromic_neg hQpal)
                  hQ_neg_nonneg
                refine ⟨(Polynomial.X - 1) * R₀, ?_, fun φ ↦ ?_⟩
                · have h1 : (Polynomial.X - (1 : Polynomial ℝ)).natDegree ≤ 1 := by compute_degree!
                  exact Polynomial.natDegree_mul_le.trans (by omega)
                · have hR₀' : Complex.exp (-Complex.I * (d - 1 : ℕ) * φ) *
                      (Q.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ)) =
                      -((‖(R₀.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))‖ ^ 2 : ℝ) :
                        ℂ) := by
                    have h := hR₀ φ
                    simp only [Polynomial.map_neg, Polynomial.eval_neg, mul_neg] at h
                    exact neg_eq_iff_eq_neg.mp h
                  rw [hsplit_eval φ, hFeval φ, hR₀']
                  have hnorm_fac : ((‖((Polynomial.X - 1 : Polynomial ℝ).map
                        (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))‖ ^ 2 : ℝ) : ℂ) =
                      -((2 * (Real.cos φ - 1) : ℝ) : ℂ) := by
                    have hstar : star (Complex.exp (Complex.I * (φ : ℂ)) - 1) =
                        Complex.exp (-Complex.I * (φ : ℂ)) - 1 := by
                      rw [star_sub, star_one, Complex.star_def, ← Complex.exp_conj]; simp
                    have hns : ((‖Complex.exp (Complex.I * (φ : ℂ)) - 1‖ ^ 2 : ℝ) : ℂ) =
                        (Complex.exp (Complex.I * (φ : ℂ)) - 1) *
                          (Complex.exp (-Complex.I * (φ : ℂ)) - 1) := by
                      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
                        ← Complex.star_def, hstar]
                    have hexp_inv : Complex.exp (-Complex.I * (φ : ℂ)) *
                        Complex.exp (Complex.I * (φ : ℂ)) = 1 := by
                      rw [← Complex.exp_add]; simp
                    have hcos := exp_I_add_exp_neg_I φ
                    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one,
                      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
                    rw [hns]
                    calc (Complex.exp (Complex.I * (φ : ℂ)) - 1) *
                          (Complex.exp (-Complex.I * (φ : ℂ)) - 1)
                        = Complex.exp (Complex.I * (φ : ℂ)) *
                            Complex.exp (-Complex.I * (φ : ℂ)) + 1 -
                            (Complex.exp (Complex.I * (φ : ℂ)) +
                              Complex.exp (-Complex.I * (φ : ℂ))) := by ring
                      _ = 2 - ((2 * Real.cos φ : ℝ) : ℂ) := by
                            rw [mul_comm (Complex.exp _), hexp_inv, hcos]; norm_num
                      _ = -((2 * (Real.cos φ - 1) : ℝ) : ℂ) := by push_cast; ring
                  simp only [Polynomial.map_mul, Polynomial.eval_mul, norm_mul, mul_pow,
                    Complex.ofReal_mul, hnorm_fac]
                  ring
              · -- α = -1
                have hαn1 : α = -1 := Complex.ext hn1 (by simp [him])
                have hrootn1 : P.IsRoot (-1) :=
                  isRoot_of_map_isRoot_ofReal (by simpa [hαn1] using hα_root)
                obtain ⟨Q₁, hPQ₁⟩ := Polynomial.dvd_iff_isRoot.mpr hrootn1
                have hQ₁_rootn1 : Q₁.IsRoot (-1) := by
                  have hinf : (Set.univ \ {(0 : ℂ), (-1 : ℂ)}).Infinite :=
                    Set.infinite_univ.sdiff ((Set.finite_singleton (-1 : ℂ)).insert 0)
                  have hQ₁_deg : Q₁.natDegree ≤ 2 * d - 1 := by
                    by_cases hq0 : Q₁ = 0
                    · simp [hq0]
                    · have hmul_deg := Polynomial.natDegree_mul
                        (Polynomial.X_sub_C_ne_zero (-1)) hq0
                      have hxd : (Polynomial.X - Polynomial.C (-1 : ℝ)).natDegree = 1 :=
                        Polynomial.natDegree_X_sub_C (-1)
                      rw [← hPQ₁, hxd] at hmul_deg
                      have hPd := hP.1
                      omega
                  have hQ₁_pal : ∀ w : ℂ, w ≠ 0 → w ≠ -1 →
                      (Q₁.map (algebraMap ℝ ℂ)).eval w =
                        w ^ (2 * d - 1) * (Q₁.map (algebraMap ℝ ℂ)).eval w⁻¹ := by
                    intro w hw0 hwn1
                    have hp := isPalindromic_eval_inv hP hw0
                    simp only [hPQ₁, Polynomial.map_mul, Polynomial.eval_mul,
                      Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
                      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
                      Complex.coe_algebraMap, Complex.ofReal_neg, Complex.ofReal_one] at hp
                    have hfac : w ^ (2 * d) * (w⁻¹ - -1) = (w - -1) * w ^ (2 * d - 1) := by
                      have hsplit : 2 * d = 1 + (2 * d - 1) := by omega
                      conv_lhs => rw [hsplit, pow_add, pow_one]
                      have : w * (w⁻¹ - -1) = w - -1 := by
                        calc w * (w⁻¹ - -1) = w * w⁻¹ + w := by ring
                          _ = 1 + w := by rw [mul_inv_cancel₀ hw0]
                          _ = w - -1 := by ring
                      calc w * w ^ (2 * d - 1) * (w⁻¹ - -1)
                          = w ^ (2 * d - 1) * (w * (w⁻¹ - -1)) := by ring
                        _ = (w - -1) * w ^ (2 * d - 1) := by rw [this]; ring
                    have hwsub : w - -1 ≠ 0 := sub_ne_zero.mpr hwn1
                    have hmul_eq : (w - -1) * (Q₁.map (algebraMap ℝ ℂ)).eval w =
                        (w - -1) * (w ^ (2 * d - 1) * (Q₁.map (algebraMap ℝ ℂ)).eval w⁻¹) := by
                      rw [hp]
                      linear_combination (Q₁.map (algebraMap ℝ ℂ)).eval w⁻¹ * hfac
                    exact mul_left_cancel₀ hwsub hmul_eq
                  have hsub : (Q₁.map (algebraMap ℝ ℂ)) -
                      ((revPoly (2 * d - 1) Q₁).map (algebraMap ℝ ℂ)) = 0 := by
                    refine Polynomial.eq_zero_of_infinite_isRoot _ <| hinf.mono fun w hw ↦ ?_
                    simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_insert_iff,
                      Set.mem_singleton_iff, not_or, true_and] at hw
                    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, Polynomial.eval_sub]
                    rw [hQ₁_pal w hw.1 hw.2, revPoly_eval_complex (2 * d - 1) Q₁ hQ₁_deg hw.1,
                      sub_self]
                  have hQ₁_eq : Q₁ = revPoly (2 * d - 1) Q₁ :=
                    Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
                      (sub_eq_zero.mp hsub)
                  have hev' : (Q₁.map (algebraMap ℝ ℂ)).eval (-1) =
                      (-1 : ℂ) ^ (2 * d - 1) * (Q₁.map (algebraMap ℝ ℂ)).eval (-1)⁻¹ := by
                    conv_lhs => rw [hQ₁_eq]
                    exact revPoly_eval_complex (2 * d - 1) Q₁ hQ₁_deg (by norm_num)
                  have hodd : (-1 : ℂ) ^ (2 * d - 1) = -1 :=
                    Odd.neg_one_pow ⟨d - 1, by omega⟩
                  rw [hodd, inv_neg, inv_one, neg_mul, one_mul] at hev'
                  have h0C : (Q₁.map (algebraMap ℝ ℂ)).eval (-1) = 0 := by
                    have h2 : (2 : ℂ) * (Q₁.map (algebraMap ℝ ℂ)).eval (-1) = 0 := by
                      linear_combination hev'
                    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
                  exact isRoot_of_map_isRoot_ofReal (by simpa using h0C)
                obtain ⟨Q, hQ₁Q⟩ := Polynomial.dvd_iff_isRoot.mpr hQ₁_rootn1
                let F : Polynomial ℝ := (Polynomial.X + 1) ^ 2
                have hPQ : P = F * Q := by
                  rw [hPQ₁, hQ₁Q]; dsimp [F]; simp only [Polynomial.C_neg, Polynomial.C_1]; ring
                have hF_eq : F = Polynomial.X ^ 2 - Polynomial.C (2 * (-1)) * Polynomial.X + 1 := by
                  dsimp [F]; simp only [Polynomial.C_mul, Polynomial.C_neg, Polynomial.C_ofNat]
                  rw [Polynomial.C_1]; ring
                have hFdeg : F.natDegree = 2 := by rw [hF_eq]; compute_degree!
                have hFne0 : F ≠ 0 := fun h ↦ by rw [h, Polynomial.natDegree_zero] at hFdeg; omega
                have hFpal : IsPalindromic 1 F := by
                  rw [hF_eq]; exact isPalindromic_quad (2 * (-1))
                have hPpal' : IsPalindromic (1 + (d - 1)) P := by
                  rwa [show 1 + (d - 1) = d by omega]
                have hQpal : IsPalindromic (d - 1) Q :=
                  isPalindromic_div_of_mul hPpal' hFpal hFne0 hFdeg hPQ
                have hFeval : ∀ φ : ℝ,
                    Complex.exp (-Complex.I * φ) *
                      (F.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ)) =
                      ((2 * (Real.cos φ - (-1)) : ℝ) : ℂ) := fun φ ↦ by
                  rw [hF_eq]; exact quad_unit_circle_factor_eval (-1) φ
                have hsplit_eval : ∀ φ : ℝ,
                    Complex.exp (-Complex.I * d * φ) *
                      (P.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ)) =
                    (Complex.exp (-Complex.I * φ) *
                      (F.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))) *
                    (Complex.exp (-Complex.I * (d - 1 : ℕ) * φ) *
                      (Q.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))) := fun φ ↦ by
                  have hexp : Complex.exp (-Complex.I * (d : ℂ) * (φ : ℂ)) =
                      Complex.exp (-Complex.I * (φ : ℂ)) *
                        Complex.exp (-Complex.I * ((d - 1 : ℕ) : ℂ) * (φ : ℂ)) := by
                    rw [← Complex.exp_add]; congr 1
                    have hcast : ((d : ℕ) : ℂ) = ((d - 1 : ℕ) : ℂ) + 1 := by
                      exact_mod_cast (Nat.sub_add_cancel hdpos).symm
                    rw [hcast]; ring
                  rw [hPQ, Polynomial.map_mul, Polynomial.eval_mul, hexp]; ring
                have hQ_nonneg : ∀ φ : ℝ, 0 ≤ (Complex.exp (-Complex.I * (d - 1 : ℕ) * φ) *
                    (Q.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))).re := by
                  refine nonneg_of_sq_mul_nonneg (continuous_trig_re (d - 1) Q) (-1) fun φ ↦ ?_
                  have hre := hnonneg φ
                  rw [hsplit_eval φ, hFeval φ, Complex.mul_re] at hre
                  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
                  have : (Real.cos φ - -1) ^ 2 *
                      (Complex.exp (-Complex.I * (d - 1 : ℕ) * φ) *
                        (Q.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))).re =
                      ((Real.cos φ + 1) / 2) * (2 * (Real.cos φ - -1) *
                        (Complex.exp (-Complex.I * (d - 1 : ℕ) * φ) *
                          (Q.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))).re) := by
                    ring
                  rw [this]
                  exact mul_nonneg (by linarith [Real.neg_one_le_cos φ]) hre
                obtain ⟨R₀, hR₀deg, hR₀⟩ := ih (d - 1) (by omega) Q hQpal hQ_nonneg
                refine ⟨(Polynomial.X + 1) * R₀, ?_, fun φ ↦ ?_⟩
                · have h1 : (Polynomial.X + (1 : Polynomial ℝ)).natDegree ≤ 1 := by compute_degree!
                  exact Polynomial.natDegree_mul_le.trans (by omega)
                · rw [hsplit_eval φ, hFeval φ, hR₀ φ]
                  have hnorm_fac : ((‖((Polynomial.X + 1 : Polynomial ℝ).map
                        (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))‖ ^ 2 : ℝ) : ℂ) =
                      ((2 * (Real.cos φ - (-1)) : ℝ) : ℂ) := by
                    have hstar : star (Complex.exp (Complex.I * (φ : ℂ)) + 1) =
                        Complex.exp (-Complex.I * (φ : ℂ)) + 1 := by
                      rw [star_add, star_one, Complex.star_def, ← Complex.exp_conj]; simp
                    have hns : ((‖Complex.exp (Complex.I * (φ : ℂ)) + 1‖ ^ 2 : ℝ) : ℂ) =
                        (Complex.exp (Complex.I * (φ : ℂ)) + 1) *
                          (Complex.exp (-Complex.I * (φ : ℂ)) + 1) := by
                      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
                        ← Complex.star_def, hstar]
                    have hexp_inv : Complex.exp (-Complex.I * (φ : ℂ)) *
                        Complex.exp (Complex.I * (φ : ℂ)) = 1 := by
                      rw [← Complex.exp_add]; simp
                    have hcos := exp_I_add_exp_neg_I φ
                    simp only [Polynomial.map_add, Polynomial.map_X, Polynomial.map_one,
                      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
                    rw [hns]
                    calc (Complex.exp (Complex.I * (φ : ℂ)) + 1) *
                          (Complex.exp (-Complex.I * (φ : ℂ)) + 1)
                        = Complex.exp (Complex.I * (φ : ℂ)) *
                            Complex.exp (-Complex.I * (φ : ℂ)) + 1 +
                            (Complex.exp (Complex.I * (φ : ℂ)) +
                              Complex.exp (-Complex.I * (φ : ℂ))) := by ring
                      _ = 2 + ((2 * Real.cos φ : ℝ) : ℂ) := by
                            rw [mul_comm (Complex.exp _), hexp_inv, hcos]; norm_num
                      _ = ((2 * (Real.cos φ - (-1)) : ℝ) : ℂ) := by push_cast; ring
                  simp only [Polynomial.map_mul, Polynomial.eval_mul, norm_mul, mul_pow,
                    Complex.ofReal_mul, hnorm_fac]
            · -- Subcase 4: unit-circle non-real root α with ‖α‖ = 1 and α.im ≠ 0
              let F : Polynomial ℝ := Polynomial.X ^ 2 - Polynomial.C (2 * α.re) * Polynomial.X + 1
              have hns1 : Complex.normSq α = 1 := by
                rw [Complex.normSq_eq_norm_sq, hnorm_eq, one_pow]
              have hF_map : F.map (algebraMap ℝ ℂ) =
                  (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C (star α)) := by
                have hadd : α + star α = ((2 * α.re : ℝ) : ℂ) := by
                  apply Complex.ext <;> simp [two_mul]
                have hmul : α * star α = 1 := by
                  rw [Complex.star_def, Complex.mul_conj, hns1]; simp
                calc F.map (algebraMap ℝ ℂ)
                    = Polynomial.X ^ 2 - Polynomial.C ((2 * α.re : ℝ) : ℂ) * Polynomial.X + 1 := by
                      simp [F, Complex.coe_algebraMap]
                  _ = Polynomial.X ^ 2 - Polynomial.C (α + star α) * Polynomial.X +
                        Polynomial.C (α * star α) := by rw [hadd, hmul, Polynomial.C_1]
                  _ = (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C (star α)) := by
                      simp only [Polynomial.C_add, Polynomial.C_mul]; ring
              have hstar_root : (P.map (algebraMap ℝ ℂ)).IsRoot (star α) := by
                rw [Polynomial.IsRoot, eval_map_conj, Polynomial.IsRoot.eq_zero hα_root, star_zero]
              have hne_conj : α ≠ star α := fun h ↦ him (by
                have := congrArg Complex.im h
                simp only [Complex.star_def, Complex.conj_im] at this
                linarith)
              have hF_dvd_C : F.map (algebraMap ℝ ℂ) ∣ P.map (algebraMap ℝ ℂ) := by
                rw [hF_map]; exact mul_dvd_of_isRoot_of_ne hα_root hstar_root hne_conj
              obtain ⟨Q₁, hPQ₁⟩ := dvd_of_map_complex_dvd F P hF_dvd_C
              have hFdeg : F.natDegree = 2 := by dsimp only [F]; compute_degree!
              have hFne0 : F ≠ 0 := fun h ↦ by rw [h, Polynomial.natDegree_zero] at hFdeg; omega
              have hFpal : IsPalindromic 1 F := isPalindromic_quad (2 * α.re)
              have hPpal' : IsPalindromic (1 + (d - 1)) P := by
                rwa [show 1 + (d - 1) = d by omega]
              have hQ₁pal : IsPalindromic (d - 1) Q₁ :=
                isPalindromic_div_of_mul hPpal' hFpal hFne0 hFdeg hPQ₁
              have hsplit₁ : ∀ φ : ℝ,
                  Complex.exp (-Complex.I * d * φ) *
                    (P.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ)) =
                  (Complex.exp (-Complex.I * φ) *
                    (F.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))) *
                  (Complex.exp (-Complex.I * (d - 1 : ℕ) * φ) *
                    (Q₁.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))) := fun φ ↦ by
                have hexp : Complex.exp (-Complex.I * (d : ℂ) * (φ : ℂ)) =
                    Complex.exp (-Complex.I * (φ : ℂ)) *
                      Complex.exp (-Complex.I * ((d - 1 : ℕ) : ℂ) * (φ : ℂ)) := by
                  rw [← Complex.exp_add]; congr 1
                  have hcast : ((d : ℕ) : ℂ) = ((d - 1 : ℕ) : ℂ) + 1 := by
                    exact_mod_cast (Nat.sub_add_cancel hdpos).symm
                  rw [hcast]; ring
                rw [hPQ₁, Polynomial.map_mul, Polynomial.eval_mul, hexp]; ring
              let φ₀ : ℝ := Complex.arg α
              have hexp_φ₀ : Complex.exp (Complex.I * φ₀) = α := by
                have h := Complex.norm_mul_exp_arg_mul_I α
                rw [hnorm_eq, Complex.ofReal_one, one_mul, mul_comm] at h
                exact h
              have hsin_ne0 : Real.sin φ₀ ≠ 0 := by
                have h := congrArg Complex.im hexp_φ₀
                rw [show Complex.I * (φ₀ : ℂ) = (φ₀ : ℂ) * Complex.I by ring,
                  Complex.exp_mul_I] at h
                simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, mul_one,
                  mul_zero, add_zero, Complex.cos_ofReal_im, Complex.sin_ofReal_re, zero_add] at h
                rw [h]; exact him
              have hcos_eq_re : Real.cos φ₀ = α.re := by
                have h := congrArg Complex.re hexp_φ₀
                rw [show Complex.I * (φ₀ : ℂ) = (φ₀ : ℂ) * Complex.I by ring,
                  Complex.exp_mul_I] at h
                simpa [Complex.cos_ofReal_re, Complex.sin_ofReal_im] using h
              let hQ₁_re : ℝ → ℝ := fun φ ↦
                (Complex.exp (-Complex.I * (d - 1 : ℕ) * φ) *
                  (Q₁.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))).re
              have hQ₁_re_zero : hQ₁_re φ₀ = 0 := by
                have hprod_nonneg : ∀ φ : ℝ, 0 ≤ 2 * (Real.cos φ - α.re) * hQ₁_re φ := fun φ ↦ by
                  have hre := hnonneg φ
                  rw [hsplit₁ φ, quad_unit_circle_factor_eval α.re φ, Complex.mul_re,
                    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
                  exact hre
                have hcont : Continuous hQ₁_re := continuous_trig_re (d - 1) Q₁
                by_contra hne0
                have hderiv : Filter.Tendsto
                    (fun δ : ℝ ↦ (Real.cos (φ₀ + δ) - Real.cos φ₀) / δ)
                    (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (-Real.sin φ₀)) := by
                  simpa [smul_eq_mul, div_eq_inv_mul] using
                    (Real.hasDerivAt_cos φ₀).tendsto_slope_zero
                obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp hderiv
                  (|Real.sin φ₀| / 2) (by positivity)
                obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp hcont.continuousAt
                  (|hQ₁_re φ₀| / 2) (by positivity)
                let δ : ℝ := min (δ₁ / 2) (δ₂ / 2)
                have hδ_pos : 0 < δ := by positivity
                have hd_pos_mem : δ ∈ ({(0 : ℝ)}ᶜ : Set ℝ) :=
                  Set.mem_compl_singleton_iff.mpr hδ_pos.ne'
                have hd_neg_mem : -δ ∈ ({(0 : ℝ)}ᶜ : Set ℝ) :=
                  Set.mem_compl_singleton_iff.mpr (neg_lt_zero.mpr hδ_pos).ne
                have hslope_pos : dist ((Real.cos (φ₀ + δ) - Real.cos φ₀) / δ) (-Real.sin φ₀) <
                    |Real.sin φ₀| / 2 :=
                  hδ₁ hd_pos_mem (by
                    rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
                    exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
                have hslope_neg :
                    dist ((Real.cos (φ₀ + (-δ)) - Real.cos φ₀) / (-δ)) (-Real.sin φ₀) <
                      |Real.sin φ₀| / 2 :=
                  hδ₁ hd_neg_mem (by
                    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hδ_pos]
                    exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
                have hval_pos : dist (hQ₁_re (φ₀ + δ)) (hQ₁_re φ₀) < |hQ₁_re φ₀| / 2 :=
                  hδ₂ (by
                    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]
                    exact lt_of_le_of_lt (min_le_right _ _) (by linarith))
                have hval_neg : dist (hQ₁_re (φ₀ + (-δ))) (hQ₁_re φ₀) < |hQ₁_re φ₀| / 2 :=
                  hδ₂ (by
                    rw [Real.dist_eq, add_sub_cancel_left, abs_neg, abs_of_pos hδ_pos]
                    exact lt_of_le_of_lt (min_le_right _ _) (by linarith))
                have hp₁ := hprod_nonneg (φ₀ + δ)
                have hp₂ := hprod_nonneg (φ₀ - δ)
                rw [← hcos_eq_re] at hp₁ hp₂
                rw [Real.dist_eq, abs_lt] at hslope_pos hslope_neg hval_pos hval_neg
                rcases lt_or_gt_of_ne hsin_ne0 with hs_neg | hs_pos <;>
                  rcases lt_or_gt_of_ne hne0 with hq_neg | hq_pos
                · have hsin_abs : |Real.sin φ₀| = -Real.sin φ₀ := abs_of_neg hs_neg
                  have hq_abs : |hQ₁_re φ₀| = -hQ₁_re φ₀ := abs_of_neg hq_neg
                  have hsl1 : 0 < (Real.cos (φ₀ + δ) - Real.cos φ₀) / δ := by linarith
                  have hc1 : 0 < Real.cos (φ₀ + δ) - Real.cos φ₀ :=
                    (mul_pos hsl1 hδ_pos).trans_eq (div_mul_cancel₀ _ hδ_pos.ne')
                  have hq1 : hQ₁_re (φ₀ + δ) < 0 := by linarith
                  nlinarith
                · have hsin_abs : |Real.sin φ₀| = -Real.sin φ₀ := abs_of_neg hs_neg
                  have hq_abs : |hQ₁_re φ₀| = hQ₁_re φ₀ := abs_of_pos hq_pos
                  have hsl2 : 0 < (Real.cos (φ₀ + -δ) - Real.cos φ₀) / (-δ) := by linarith
                  have hc2 : Real.cos (φ₀ - δ) - Real.cos φ₀ < 0 := by
                    rw [show φ₀ - δ = φ₀ + -δ by ring]
                    have := mul_neg_of_pos_of_neg hsl2 (neg_lt_zero.mpr hδ_pos)
                    rwa [div_mul_cancel₀ _ (neg_ne_zero.mpr hδ_pos.ne')] at this
                  have hq2 : 0 < hQ₁_re (φ₀ - δ) := by
                    rw [show φ₀ - δ = φ₀ + -δ by ring]; linarith
                  nlinarith
                · have hsin_abs : |Real.sin φ₀| = Real.sin φ₀ := abs_of_pos hs_pos
                  have hq_abs : |hQ₁_re φ₀| = -hQ₁_re φ₀ := abs_of_neg hq_neg
                  have hsl2 : (Real.cos (φ₀ + -δ) - Real.cos φ₀) / (-δ) < 0 := by linarith
                  have hc2 : 0 < Real.cos (φ₀ - δ) - Real.cos φ₀ := by
                    rw [show φ₀ - δ = φ₀ + -δ by ring]
                    have := mul_pos_of_neg_of_neg hsl2 (neg_lt_zero.mpr hδ_pos)
                    rwa [div_mul_cancel₀ _ (neg_ne_zero.mpr hδ_pos.ne')] at this
                  have hq2 : hQ₁_re (φ₀ - δ) < 0 := by
                    rw [show φ₀ - δ = φ₀ + -δ by ring]; linarith
                  nlinarith
                · have hsin_abs : |Real.sin φ₀| = Real.sin φ₀ := abs_of_pos hs_pos
                  have hq_abs : |hQ₁_re φ₀| = hQ₁_re φ₀ := abs_of_pos hq_pos
                  have hsl1 : (Real.cos (φ₀ + δ) - Real.cos φ₀) / δ < 0 := by linarith
                  have hc1 : Real.cos (φ₀ + δ) - Real.cos φ₀ < 0 :=
                    (div_mul_cancel₀ _ hδ_pos.ne').symm.trans_lt (mul_neg_of_neg_of_pos hsl1 hδ_pos)
                  have hq1 : 0 < hQ₁_re (φ₀ + δ) := by linarith
                  nlinarith
              have hQ₁_im_zero : (Complex.exp (-Complex.I * (d - 1 : ℕ) * φ₀) *
                  (Q₁.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ₀))).im = 0 :=
                isPalindromic_im_zero hQ₁pal φ₀
              have hQ₁_zero_prod : Complex.exp (-Complex.I * (d - 1 : ℕ) * φ₀) *
                  (Q₁.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ₀)) = 0 :=
                Complex.ext hQ₁_re_zero hQ₁_im_zero
              have hQ₁_root_α : (Q₁.map (algebraMap ℝ ℂ)).IsRoot α := by
                rw [Polynomial.IsRoot, ← hexp_φ₀]
                exact mul_eq_zero.mp hQ₁_zero_prod |>.resolve_left (Complex.exp_ne_zero _)
              have hQ₁_root_star : (Q₁.map (algebraMap ℝ ℂ)).IsRoot (star α) := by
                rw [Polynomial.IsRoot, eval_map_conj, Polynomial.IsRoot.eq_zero hQ₁_root_α,
                  star_zero]
              have hF_dvd_Q₁ : F ∣ Q₁ := by
                apply dvd_of_map_complex_dvd
                rw [hF_map]
                exact mul_dvd_of_isRoot_of_ne hQ₁_root_α hQ₁_root_star hne_conj
              obtain ⟨Q, hQ₁Q⟩ := hF_dvd_Q₁
              have hPQ : P = (F * F) * Q := by rw [hPQ₁, hQ₁Q]; ring
              have hd2 : 2 ≤ d := by
                have hFF_deg : (F * F).natDegree = 4 := by
                  rw [Polynomial.natDegree_mul hFne0 hFne0, hFdeg]
                have := Polynomial.natDegree_le_of_dvd ⟨Q, hPQ⟩ hP0
                have hPd := hP.1
                omega
              have hFFpal : IsPalindromic 2 (F * F) := isPalindromic_mul hFpal hFpal
              have hFFdeg : (F * F).natDegree = 4 := by
                rw [Polynomial.natDegree_mul hFne0 hFne0, hFdeg]
              have hPpal'' : IsPalindromic (2 + (d - 2)) P := by
                rwa [show 2 + (d - 2) = d by omega]
              have hQpal : IsPalindromic (d - 2) Q :=
                isPalindromic_div_of_mul hPpal'' hFFpal (mul_ne_zero hFne0 hFne0) hFFdeg hPQ
              have hsplit₂ : ∀ φ : ℝ,
                  Complex.exp (-Complex.I * d * φ) *
                    (P.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ)) =
                  ((4 * (Real.cos φ - α.re) ^ 2 : ℝ) : ℂ) *
                  (Complex.exp (-Complex.I * (d - 2 : ℕ) * φ) *
                    (Q.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))) := fun φ ↦ by
                have hexp : Complex.exp (-Complex.I * (d : ℂ) * (φ : ℂ)) =
                    (Complex.exp (-Complex.I * (φ : ℂ)) * Complex.exp (-Complex.I * (φ : ℂ))) *
                      Complex.exp (-Complex.I * ((d - 2 : ℕ) : ℂ) * (φ : ℂ)) := by
                  rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
                  have hcast : ((d : ℕ) : ℂ) = ((d - 2 : ℕ) : ℂ) + 2 := by
                    exact_mod_cast (Nat.sub_add_cancel hd2).symm
                  rw [hcast]; ring
                have hFsq : (Complex.exp (-Complex.I * (φ : ℂ)) *
                    (F.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (φ : ℂ)))) ^ 2 =
                    ((4 * (Real.cos φ - α.re) ^ 2 : ℝ) : ℂ) := by
                  rw [quad_unit_circle_factor_eval α.re φ]
                  push_cast; ring
                rw [hPQ, Polynomial.map_mul, Polynomial.map_mul, Polynomial.eval_mul,
                  Polynomial.eval_mul, hexp, ← hFsq]
                ring
              have hQ_nonneg : ∀ φ : ℝ, 0 ≤ (Complex.exp (-Complex.I * (d - 2 : ℕ) * φ) *
                  (Q.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))).re := by
                refine nonneg_of_sq_mul_nonneg (continuous_trig_re (d - 2) Q) α.re fun φ ↦ ?_
                have hre := hnonneg φ
                rw [hsplit₂ φ, Complex.mul_re] at hre
                simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
                nlinarith
              obtain ⟨R₀, hR₀deg, hR₀⟩ := ih (d - 2) (by omega) Q hQpal hQ_nonneg
              refine ⟨F * R₀, Polynomial.natDegree_mul_le.trans (by omega), fun φ ↦ ?_⟩
              rw [hsplit₂ φ, hR₀ φ]
              have hFnorm :
                  ((‖(F.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))‖ ^ 2 : ℝ) : ℂ) =
                    ((4 * (Real.cos φ - α.re) ^ 2 : ℝ) : ℂ) := by
                have h1 := quad_unit_circle_factor_eval α.re φ
                have hns' : ‖Complex.exp (-Complex.I * (φ : ℂ)) *
                    (F.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (φ : ℂ)))‖ =
                    ‖(F.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (φ : ℂ)))‖ := by
                  rw [norm_mul, show -Complex.I * (φ : ℂ) = Complex.I * ((-φ : ℝ) : ℂ) by
                    push_cast; ring, Complex.norm_exp_I_mul_ofReal, one_mul]
                rw [← hns', h1, Complex.norm_real, Real.norm_eq_abs, sq_abs]
                push_cast; ring
              simp only [Polynomial.map_mul, Polynomial.eval_mul, norm_mul, mul_pow,
                Complex.ofReal_mul, hFnorm]

end Papers.arxiv_2402_11205
