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

public import PaperLib.LinearAlgebra.QuantumInformation.HermitianQSVT

import Papers.arxiv_2402_11205.FejerRiesz
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Real-Part QSP Complementary Polynomial Realization (`arXiv:2402.11205v3`)

This module proves the general QSP/QSVT real-part complementary polynomial theorem (Gilyén–Su–
Low–Wiebe 2019, Corollary 10 / `blockencode.tex` Figure 3 & `examples.tex` Section 5.3) under
standard Lean axioms:

1. **Bounded Real-Polynomial QSP Lifting (`exists_qspPolyPair_realPart_eq_of_abs_le_one`)**:
   Every real polynomial `f : Polynomial ℝ` of degree `≤ d`, parity `d mod 2`, and uniform bound
   `|f(t)| ≤ 1` on `[-1, 1]` (without requiring `|f(±1)| = 1`) admits a QSP polynomial pair
   `(p, q)` satisfying `Re(i^d p(t)) = f(t)` and `|p(t)|^2 + (1 - t^2)|q(t)|^2 = 1` on `[-1, 1]`.
2. **Hermitian QSVT Realization and Even Continuous Approximation**:
   `qsvtHermitian_exists_realPart_cfc` realizes any bounded parity-definite real polynomial in the
   ancilla-zero block of `qsvtHermitianCircuit`, and `exists_even_realPoly_approx_of_abs_le_one`
   constructs uniform even polynomial surrogates with `|f(t)| ≤ 1` on `[-1, 1]` for any continuous
   even target in `[0, 1]`.
-/

public section

open scoped Matrix Kronecker ComplexConjugate
open QuantumInformation

namespace Papers.arxiv_2402_11205

private lemma eval_map_ofReal_qsp (P : Polynomial ℝ) (r : ℝ) :
    (P.map (algebraMap ℝ ℂ)).eval (r : ℂ) = ((P.eval r : ℝ) : ℂ) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add, Polynomial.eval_add, Complex.ofReal_add, hp, hq]
  | monomial k a => simp [Complex.coe_algebraMap]

private lemma exp_I_add_exp_neg_I_qsp (φ : ℝ) :
    Complex.exp (Complex.I * (φ : ℂ)) + Complex.exp (-Complex.I * (φ : ℂ)) =
      ((2 * Real.cos φ : ℝ) : ℂ) := by
  rw [show Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I by ring,
    show -Complex.I * (φ : ℂ) = (-(φ : ℂ)) * Complex.I by ring,
    Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
    Complex.ofReal_mul, Complex.ofReal_ofNat, ← Complex.ofReal_cos]
  ring

private lemma coeff_comp_neg_X (p : Polynomial ℂ) (n : ℕ) :
    (p.comp (-Polynomial.X)).coeff n = (-1 : ℂ) ^ n * p.coeff n := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    simp only [Polynomial.add_comp, Polynomial.coeff_add, hp₁, hp₂, mul_add]
  | monomial m a =>
    simp only [Polynomial.monomial_comp]
    rw [show (-Polynomial.X : Polynomial ℂ) = Polynomial.C (-1 : ℂ) * Polynomial.X by simp,
      mul_pow, ← Polynomial.C_pow, Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.C_mul_monomial, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    by_cases hnm : m = n <;> simp [hnm, mul_comm]

private lemma hasParity_of_eval_neg {p : Polynomial ℂ} {k : ℕ}
    (h : ∀ x : ℂ, p.eval (-x) = (-1 : ℂ) ^ k * p.eval x) : HasParity p k := by
  rw [hasParity_iff]
  intro n hn
  have hpoly : p.comp (-Polynomial.X) = ((-1 : ℂ) ^ k) • p := by
    apply Polynomial.funext
    intro x
    simp only [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X,
      Polynomial.eval_smul, smul_eq_mul]
    exact h x
  have hcoeff := congrArg (fun q : Polynomial ℂ ↦ q.coeff n) hpoly
  rw [coeff_comp_neg_X, Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul] at hcoeff
  have hpow : (-1 : ℂ) ^ n = -((-1 : ℂ) ^ k) := by
    rcases Nat.mod_two_eq_zero_or_one n with hn0 | hn1 <;>
      rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
    · omega
    · simp [(Nat.even_iff.mpr hn0).neg_one_pow, (Nat.odd_iff.mpr hk1).neg_one_pow]
    · simp [(Nat.odd_iff.mpr hn1).neg_one_pow, (Nat.even_iff.mpr hk0).neg_one_pow]
    · omega
  rw [hpow] at hcoeff
  have h2 : (2 * (-1 : ℂ) ^ k) * p.coeff n = 0 := by linear_combination -hcoeff
  have hne0 : (2 * (-1 : ℂ) ^ k) ≠ 0 := by
    rcases neg_one_pow_eq_or ℂ k with hk | hk <;> simp [hk]
  exact mul_eq_zero.mp h2 |>.resolve_left hne0

private lemma negOnePow_coe_nat (n : ℕ) :
    ((n : ℤ).negOnePow : ℂ) = (-1 : ℂ) ^ n := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h1 : Even ((m + m : ℕ) : ℤ) := ⟨m, by omega⟩
    have h2 : Even (m + m) := ⟨m, rfl⟩
    rw [Int.negOnePow_even _ h1, h2.neg_one_pow]; norm_num
  · have h1 : Odd ((2 * m + 1 : ℕ) : ℤ) := ⟨m, by omega⟩
    have h2 : Odd (2 * m + 1) := ⟨m, rfl⟩
    rw [Int.negOnePow_odd _ h1, h2.neg_one_pow]; norm_num

private lemma hasParity_chebyshev_T (k : ℤ) :
    HasParity ((Polynomial.Chebyshev.T ℝ k).map (algebraMap ℝ ℂ)) k.natAbs := by
  refine hasParity_of_eval_neg fun x ↦ ?_
  rw [Polynomial.Chebyshev.map_T, Polynomial.Chebyshev.T_eval_neg]
  have hneg : (k.negOnePow : ℂ) = (-1 : ℂ) ^ k.natAbs := by
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h2 : Even (m + m).natAbs := Nat.even_iff.mpr (by omega)
      rw [Int.negOnePow_even _ ⟨m, rfl⟩, h2.neg_one_pow]; norm_num
    · have h2 : Odd (2 * m + 1).natAbs := Nat.odd_iff.mpr (by omega)
      rw [Int.negOnePow_odd _ ⟨m, rfl⟩, h2.neg_one_pow]; norm_num
  rw [hneg]

private lemma hasParity_chebyshev_U_sub_one (k : ℤ) (hk : k ≠ 0) :
    HasParity ((Polynomial.Chebyshev.U ℝ (k - 1)).map (algebraMap ℝ ℂ)) (k.natAbs - 1) := by
  refine hasParity_of_eval_neg fun x ↦ ?_
  rw [Polynomial.Chebyshev.map_U]
  have hnat : (k - 1 : ℤ) = (k.natAbs - 1 : ℕ) ∨ (k - 1 : ℤ) = -((k.natAbs - 1 : ℕ) : ℤ) - 2 := by
    rcases lt_trichotomy k 0 with hkneg | rfl | hkpos
    · right
      have : k = -(k.natAbs : ℤ) := Int.eq_neg_natAbs_of_nonpos hkneg.le
      have hpos : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hk
      omega
    · exact absurd rfl hk
    · left
      have : k = (k.natAbs : ℤ) := (Int.natAbs_of_nonneg hkpos.le).symm
      have hpos : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hk
      omega
  rcases hnat with h | h
  · rw [h, Polynomial.Chebyshev.U_eval_neg, negOnePow_coe_nat]
  · rw [h, Polynomial.Chebyshev.U_neg_sub_two, Polynomial.eval_neg,
      Polynomial.Chebyshev.U_eval_neg, negOnePow_coe_nat, Polynomial.eval_neg, mul_neg]

private lemma sum_range_two_mul_add_one (g : ℕ → ℝ) (d : ℕ) :
    (∑ j ∈ Finset.range (2 * d + 1), g j) =
      (∑ k ∈ Finset.range (d + 1), g (2 * k)) + (∑ k ∈ Finset.range d, g (2 * k + 1)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : (∑ k ∈ Finset.range (d + 1 + 1), g (2 * k)) =
        (∑ k ∈ Finset.range (d + 1), g (2 * k)) + g (2 * (d + 1)) :=
      Finset.sum_range_succ _ (d + 1)
    have h2 : (∑ k ∈ Finset.range (d + 1), g (2 * k + 1)) =
        (∑ k ∈ Finset.range d, g (2 * k + 1)) + g (2 * d + 1) :=
      Finset.sum_range_succ _ d
    rw [h1, h2, show 2 * (d + 1) + 1 = (2 * d + 1) + 2 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    rw [show 2 * (d + 1) = (2 * d + 1) + 1 by omega]
    ring

private lemma eval_sum_range {R : Type*} [CommSemiring R] (f : ℕ → Polynomial R)
    (n : ℕ) (x : R) :
    (∑ k ∈ Finset.range n, f k).eval x = ∑ k ∈ Finset.range n, (f k).eval x := by
  induction n with
  | zero => simp
  | succ n ih => simp [Finset.sum_range_succ, ih]

/-- **QSP Real-Part Complementary Polynomial Theorem** (Gilyén–Su–Low–Wiebe 2019,
Corollary 10): any real polynomial `f : Polynomial ℝ` of degree `≤ d`, parity `d mod 2`, and
uniform bound `|f(t)| ≤ 1` on `[-1, 1]` (without requiring `|f(±1)| = 1`) admits a QSP
polynomial pair `(p, q)` satisfying `(Complex.I ^ d * p.eval (t : ℂ)).re = f.eval t` and
`‖p.eval (t : ℂ)‖ ^ 2 + (1 - t ^ 2) * ‖q.eval (t : ℂ)‖ ^ 2 = 1` for all `t ∈ [-1, 1]`. -/
theorem exists_qspPolyPair_realPart_eq_of_abs_le_one (d : ℕ) (f : Polynomial ℝ)
    (hf_deg : f.natDegree ≤ d) (hf_par : HasParity (f.map (algebraMap ℝ ℂ)) d)
    (hf_bound : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |f.eval t| ≤ 1) :
    ∃ p q : Polynomial ℂ,
      p.natDegree ≤ d ∧
      (d = 0 → q = 0) ∧
      (0 < d → q.natDegree ≤ d - 1 ∧ HasParity q (d - 1)) ∧
      HasParity p d ∧
      (∀ t : ℝ, |t| ≤ 1 → (Complex.I ^ d * p.eval (t : ℂ)).re = f.eval t) ∧
      (∀ t : ℝ, |t| ≤ 1 →
        ‖p.eval (t : ℂ)‖ ^ 2 + (1 - t ^ 2) * ‖q.eval (t : ℂ)‖ ^ 2 = 1) := by
  rcases eq_or_ne d 0 with rfl | hd0
  · obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp (Nat.le_zero.mp hf_deg)
    have hc : |c| ≤ 1 := by simpa using hf_bound 0 ⟨by norm_num, by norm_num⟩
    have hc2 : 0 ≤ 1 - c ^ 2 := by nlinarith [abs_le.mp hc]
    refine ⟨Polynomial.C ((c : ℂ) + Complex.I * (Real.sqrt (1 - c ^ 2) : ℂ)), 0,
      (Polynomial.natDegree_C _).le, fun _ ↦ rfl, fun h ↦ absurd h (by omega),
      hasParity_C _ (by omega), fun t _ ↦ by simp, fun t _ ↦ ?_⟩
    simp only [Polynomial.eval_C, Polynomial.eval_zero, norm_zero, sq (0 : ℝ), mul_zero, add_zero]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Real.mul_self_sqrt hc2]
    ring
  · have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
    let S : Polynomial ℝ := 1 - f ^ 2
    have hS_deg : S.natDegree ≤ 2 * d := by
      have hf2 : (f ^ 2).natDegree ≤ 2 * d := by
        simpa [sq, two_mul] using (Polynomial.natDegree_mul_le (p := f) (q := f)).trans
          (Nat.add_le_add hf_deg hf_deg)
      exact (Polynomial.natDegree_sub_le 1 (f ^ 2)).trans
        (max_le (by simp) hf2)
    have hS_odd : ∀ k : ℕ, S.coeff (2 * k + 1) = 0 := fun k ↦ by
      have h1 : (1 : Polynomial ℝ).coeff (2 * k + 1) = 0 := by
        rw [Polynomial.coeff_one, ite_eq_right]; intro h; omega
      have hf_par' := hf_par
      rw [hasParity_iff] at hf_par'
      have h2 : (f ^ 2).coeff (2 * k + 1) = 0 := by
        rw [sq, Polynomial.coeff_mul]
        refine Finset.sum_eq_zero fun ⟨a, b⟩ hab ↦ ?_
        rw [Finset.mem_antidiagonal] at hab
        have hpar : a % 2 ≠ d % 2 ∨ b % 2 ≠ d % 2 := by omega
        rcases hpar with ha | hb
        · have hca := hf_par' a ha
          simp only [Polynomial.coeff_map, Complex.coe_algebraMap, Complex.ofReal_eq_zero] at hca
          rw [hca, zero_mul]
        · have hcb := hf_par' b hb
          simp only [Polynomial.coeff_map, Complex.coe_algebraMap, Complex.ofReal_eq_zero] at hcb
          rw [hcb, mul_zero]
      simp [S, h1, h2]
    let S_half : Polynomial ℝ :=
      ∑ k ∈ Finset.range (d + 1), Polynomial.C (S.coeff (2 * k)) * Polynomial.X ^ k
    have hSh_deg : S_half.natDegree ≤ d := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
      have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le k)).trans
        hk_le
    have hSh_eval : ∀ t : ℝ, S_half.eval (t ^ 2) = S.eval t := fun t ↦ by
      rw [Polynomial.eval_eq_sum_range' (p := S) (n := 2 * d + 1) (by omega),
        eval_sum_range _ (d + 1)]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        ← pow_mul]
      rw [sum_range_two_mul_add_one (fun j ↦ S.coeff j * t ^ j) d]
      have hzero : (∑ k ∈ Finset.range d, S.coeff (2 * k + 1) * t ^ (2 * k + 1)) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by rw [hS_odd k, zero_mul]
      rw [hzero, add_zero]
    let P : Polynomial ℝ := ∑ k ∈ Finset.range (d + 1),
      Polynomial.C (S_half.coeff k / 4 ^ k) * Polynomial.X ^ (d - k) * (Polynomial.X + 1) ^ (2 * k)
    have hP_deg : P.natDegree ≤ 2 * d := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
      have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      refine Polynomial.natDegree_mul_le.trans ?_
      have h1 : (Polynomial.C (S_half.coeff k / 4 ^ k) * Polynomial.X ^ (d - k)).natDegree ≤
          d - k := (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le _)
      have h2 : ((Polynomial.X + (1 : Polynomial ℝ)) ^ (2 * k)).natDegree ≤ 2 * k := by
        refine (Polynomial.natDegree_pow_le).trans ?_
        have hx1 : (Polynomial.X + (1 : Polynomial ℝ)).natDegree ≤ 1 := by compute_degree!
        nlinarith
      omega
    have hP_eval : ∀ w : ℂ, w ≠ 0 →
        (P.map (algebraMap ℝ ℂ)).eval w =
          w ^ d * (S_half.map (algebraMap ℝ ℂ)).eval ((w + 2 + w⁻¹) / 4) := fun w hw ↦ by
      rw [Polynomial.eval_eq_sum_range' (n := d + 1)
        ((Polynomial.natDegree_map_le).trans_lt (Nat.lt_succ_of_le hSh_deg)), Finset.mul_sum]
      simp only [P, Polynomial.map_sum]
      rw [eval_sum_range _ (d + 1)]
      simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_add, Polynomial.map_X, Polynomial.map_one, Complex.coe_algebraMap,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, Polynomial.coeff_map]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hfac : ((w + 2 + w⁻¹) / 4) ^ k = (w + 1) ^ (2 * k) * (4 ^ k)⁻¹ * (w⁻¹) ^ k := by
        have hid : (w + 2 + w⁻¹) / 4 = (w + 1) ^ 2 / 4 * w⁻¹ := by field_simp [hw]; ring
        rw [hid, mul_pow, div_pow, ← pow_mul, mul_comm 2 k]; ring
      have hpow : w ^ d * (w⁻¹) ^ k = w ^ (d - k) := by
        have hsplit : d = (d - k) + k := (Nat.sub_add_cancel hk_le).symm
        conv_lhs => rw [hsplit, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hw, one_pow, mul_one]
      rw [hfac]
      push_cast
      calc (S_half.coeff k : ℂ) / (4 : ℂ) ^ k * w ^ (d - k) * (w + 1) ^ (2 * k)
          = (S_half.coeff k : ℂ) * ((w ^ (d - k)) * (w + 1) ^ (2 * k) * ((4 : ℂ) ^ k)⁻¹) := by
            ring
        _ = (S_half.coeff k : ℂ) * ((w ^ d * (w⁻¹) ^ k) * (w + 1) ^ (2 * k) * ((4 : ℂ) ^ k)⁻¹) := by
            rw [hpow]
        _ = w ^ d * ((S_half.coeff k : ℂ) * ((w + 1) ^ (2 * k) * ((4 : ℂ) ^ k)⁻¹ * (w⁻¹) ^ k)) := by
            ring
    have hP_pal : IsPalindromic d P := by
      refine isPalindromic_of_eval_inv hP_deg fun w hw ↦ ?_
      rw [hP_eval w hw, hP_eval w⁻¹ (inv_ne_zero hw), inv_inv]
      have hadd : w + 2 + w⁻¹ = w⁻¹ + 2 + w := by ring
      have hpow : w ^ (2 * d) * (w⁻¹) ^ d = w ^ d := by
        rw [two_mul, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hw, one_pow, mul_one]
      rw [hadd]
      linear_combination (S_half.map (algebraMap ℝ ℂ)).eval ((w⁻¹ + 2 + w) / 4) * hpow.symm
    have hP_nonneg : ∀ φ : ℝ, 0 ≤ (Complex.exp (-Complex.I * d * φ) *
        (P.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))).re := fun φ ↦ by
      rw [hP_eval _ (Complex.exp_ne_zero _)]
      have hcancel : Complex.exp (-Complex.I * (d : ℂ) * (φ : ℂ)) *
          Complex.exp (Complex.I * (φ : ℂ)) ^ d = 1 := by
        rw [← Complex.exp_nat_mul, ← Complex.exp_add]
        have : -Complex.I * (d : ℂ) * (φ : ℂ) + (d : ℂ) * (Complex.I * (φ : ℂ)) = 0 := by ring
        rw [this, Complex.exp_zero]
      have harg : (Complex.exp (Complex.I * (φ : ℂ)) + 2 +
          (Complex.exp (Complex.I * (φ : ℂ)))⁻¹) / 4 =
          (((Real.cos (φ / 2) ^ 2 : ℝ) : ℂ)) := by
        have hinv : (Complex.exp (Complex.I * (φ : ℂ)))⁻¹ = Complex.exp (-Complex.I * (φ : ℂ)) := by
          rw [← Complex.exp_neg]; congr 1; ring
        have hcos := exp_I_add_exp_neg_I_qsp φ
        have hhalf : (Real.cos φ + 1) / 2 = Real.cos (φ / 2) ^ 2 := by
          have := Real.cos_sq (φ / 2)
          rw [show 2 * (φ / 2) = φ by ring] at this
          linarith
        have hreord : Complex.exp (Complex.I * (φ : ℂ)) + 2 + Complex.exp (-Complex.I * (φ : ℂ)) =
            (Complex.exp (Complex.I * (φ : ℂ)) + Complex.exp (-Complex.I * (φ : ℂ))) + 2 := by ring
        rw [hinv, hreord, hcos, ← hhalf]
        push_cast; ring
      rw [← mul_assoc, hcancel, one_mul, harg, eval_map_ofReal_qsp, Complex.ofReal_re, hSh_eval]
      simp only [S, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow]
      have hbd := hf_bound (Real.cos (φ / 2)) ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
      have hsq : f.eval (Real.cos (φ / 2)) ^ 2 ≤ 1 := by nlinarith [abs_le.mp hbd]
      linarith
    obtain ⟨R, hR_deg, hR⟩ := fejerRiesz_real d P hP_pal hP_nonneg
    let g : Polynomial ℝ := ∑ j ∈ Finset.range (d + 1),
      Polynomial.C (R.coeff j) * Polynomial.Chebyshev.T ℝ (2 * (j : ℤ) - d)
    let q_real : Polynomial ℝ := ∑ j ∈ Finset.range (d + 1),
      Polynomial.C (R.coeff j) * Polynomial.Chebyshev.U ℝ (2 * (j : ℤ) - d - 1)
    have hg_deg : g.natDegree ≤ d := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
      have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rw [Polynomial.Chebyshev.natDegree_T]
      omega
    have hq_deg : q_real.natDegree ≤ d - 1 := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
      have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rw [Polynomial.Chebyshev.natDegree_U]
      omega
    have hg_par : HasParity (g.map (algebraMap ℝ ℂ)) d := by
      rw [Polynomial.map_sum]
      refine Finset.sum_induction _ (fun p ↦ HasParity p d)
        (fun _ _ hp hq ↦ hasParity_add hp hq) (hasParity_zero d) fun j hj ↦ ?_
      have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Polynomial.map_mul, Polynomial.map_C, Complex.coe_algebraMap,
        ← Polynomial.smul_eq_C_mul]
      refine hasParity_smul _ ?_
      refine (hasParity_of_mod_eq ?_).mp (hasParity_chebyshev_T (2 * (j : ℤ) - d))
      omega
    have hq_par : HasParity (q_real.map (algebraMap ℝ ℂ)) (d - 1) := by
      rw [Polynomial.map_sum]
      refine Finset.sum_induction _ (fun p ↦ HasParity p (d - 1))
        (fun _ _ hp hq ↦ hasParity_add hp hq) (hasParity_zero (d - 1)) fun j hj ↦ ?_
      have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      by_cases hkz : (2 * (j : ℤ) - d : ℤ) = 0
      · simp [hkz]
      · rw [Polynomial.map_mul, Polynomial.map_C, Complex.coe_algebraMap,
          ← Polynomial.smul_eq_C_mul]
        refine hasParity_smul _ ?_
        refine (hasParity_of_mod_eq ?_).mp (hasParity_chebyshev_U_sub_one (2 * (j : ℤ) - d) hkz)
        omega
    have htrig_eq : ∀ θ : ℝ,
        ((g.eval (Real.cos θ) : ℝ) : ℂ) +
          Complex.I * ((Real.sin θ * q_real.eval (Real.cos θ) : ℝ) : ℂ) =
        Complex.exp (-Complex.I * d * θ) *
          (R.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (2 * θ))) := fun θ ↦ by
      rw [Polynomial.eval_eq_sum_range' (n := d + 1)
        ((Polynomial.natDegree_map_le).trans_lt (Nat.lt_succ_of_le hR_deg)), Finset.mul_sum]
      simp only [g, q_real]
      rw [eval_sum_range _ (d + 1), eval_sum_range _ (d + 1)]
      simp only [Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.Chebyshev.T_real_cos, Finset.mul_sum, Complex.ofReal_sum,
        Polynomial.coeff_map, Complex.coe_algebraMap, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hU : (Polynomial.Chebyshev.U ℝ (2 * (j : ℤ) - d - 1)).eval (Real.cos θ) *
          Real.sin θ = Real.sin (((2 * (j : ℤ) - d : ℤ) : ℝ) * θ) := by
        simp [sub_add_cancel]
      have hexp_j : Complex.exp (-Complex.I * (d : ℂ) * (θ : ℂ)) *
          Complex.exp (Complex.I * (2 * (θ : ℂ))) ^ j =
          Complex.exp ((((2 * (j : ℤ) - d : ℤ) : ℝ) * θ : ℝ) * Complex.I) := by
        rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1
        push_cast; ring
      rw [← mul_assoc (Real.sin θ), mul_comm (Real.sin θ) (R.coeff j), mul_assoc (R.coeff j),
        mul_comm (Real.sin θ), hU, ← mul_assoc, mul_right_comm _ (R.coeff j : ℂ), hexp_j,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      push_cast; ring
    have hpyth : ∀ t : ℝ, |t| ≤ 1 →
        f.eval t ^ 2 + g.eval t ^ 2 + (1 - t ^ 2) * q_real.eval t ^ 2 = 1 := fun t ht ↦ by
      obtain ⟨ht1, ht2⟩ := abs_le.mp ht
      set θ : ℝ := Real.arccos t
      have hcos : Real.cos θ = t := Real.cos_arccos ht1 ht2
      have hsin2 : Real.sin θ ^ 2 = 1 - t ^ 2 := by
        have := Real.sin_sq_add_cos_sq θ; rw [hcos] at this; linarith
      have hnorm_lhs : ‖((g.eval t : ℝ) : ℂ) +
          Complex.I * ((Real.sin θ * q_real.eval t : ℝ) : ℂ)‖ ^ 2 =
          g.eval t ^ 2 + (1 - t ^ 2) * q_real.eval t ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
          Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.add_im,
          Complex.mul_im, one_mul, zero_add]
        calc g.eval t * g.eval t + Real.sin θ * q_real.eval t * (Real.sin θ * q_real.eval t)
            = g.eval t ^ 2 + Real.sin θ ^ 2 * q_real.eval t ^ 2 := by ring
          _ = g.eval t ^ 2 + (1 - t ^ 2) * q_real.eval t ^ 2 := by rw [hsin2]
      have hnorm_rhs : ‖Complex.exp (-Complex.I * (d : ℂ) * (θ : ℂ)) *
          (R.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)))‖ ^ 2 =
          1 - f.eval t ^ 2 := by
        rw [norm_mul, show -Complex.I * (d : ℂ) * (θ : ℂ) = Complex.I * ((-(d * θ) : ℝ) : ℂ) by
          push_cast; ring, Complex.norm_exp_I_mul_ofReal, one_mul]
        have hR2 := hR (2 * θ)
        have hP2 : Complex.exp (-Complex.I * (d : ℂ) * ((2 * θ : ℝ) : ℂ)) *
            (P.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ))) =
            ((1 - f.eval t ^ 2 : ℝ) : ℂ) := by
          rw [hP_eval _ (Complex.exp_ne_zero _)]
          have hcancel : Complex.exp (-Complex.I * (d : ℂ) * ((2 * θ : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)) ^ d = 1 := by
            rw [← Complex.exp_nat_mul, ← Complex.exp_add]
            have : -Complex.I * (d : ℂ) * ((2 * θ : ℝ) : ℂ) +
                (d : ℂ) * (Complex.I * ((2 * θ : ℝ) : ℂ)) = 0 := by ring
            rw [this, Complex.exp_zero]
          have harg : (Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)) + 2 +
              (Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)))⁻¹) / 4 =
              (((Real.cos θ ^ 2 : ℝ) : ℂ)) := by
            have hinv : (Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)))⁻¹ =
                Complex.exp (-Complex.I * ((2 * θ : ℝ) : ℂ)) := by
              rw [← Complex.exp_neg]; congr 1; ring
            have hcos2 := exp_I_add_exp_neg_I_qsp (2 * θ)
            have hhalf : (Real.cos (2 * θ) + 1) / 2 = Real.cos θ ^ 2 := by
              linarith [Real.cos_sq θ]
            have hreord : Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)) + 2 +
                Complex.exp (-Complex.I * ((2 * θ : ℝ) : ℂ)) =
                (Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)) +
                  Complex.exp (-Complex.I * ((2 * θ : ℝ) : ℂ))) + 2 := by ring
            rw [hinv, hreord, hcos2, ← hhalf]; push_cast; ring
          rw [← mul_assoc, hcancel, one_mul, harg, eval_map_ofReal_qsp, hSh_eval, hcos]
          simp [S]
        have hC := congrArg Complex.re (hR2.symm.trans hP2)
        rw [Complex.ofReal_re, Complex.ofReal_re] at hC
        exact hC
      have htr := htrig_eq θ
      rw [hcos] at htr
      have hnorm_eq := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) htr
      rw [hnorm_lhs, show (2 * (θ : ℂ)) = ((2 * θ : ℝ) : ℂ) by push_cast; ring,
        hnorm_rhs] at hnorm_eq
      linarith
    let p : Polynomial ℂ := ((-Complex.I) ^ d) •
      (f.map (algebraMap ℝ ℂ) + Complex.I • g.map (algebraMap ℝ ℂ))
    let q : Polynomial ℂ := q_real.map (algebraMap ℝ ℂ)
    refine ⟨p, q, ?_, fun h ↦ absurd h hd0, fun _ ↦ ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · refine (Polynomial.natDegree_smul_le _ _).trans ?_
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_map_le).trans hf_deg
      · exact (Polynomial.natDegree_smul_le _ _).trans ((Polynomial.natDegree_map_le).trans hg_deg)
    · exact (Polynomial.natDegree_map_le).trans hq_deg
    · exact hq_par
    · exact hasParity_smul _ (hasParity_add hf_par (hasParity_smul _ hg_par))
    · intro t _
      have hp_eval : Complex.I ^ d * p.eval (t : ℂ) =
          ((f.eval t : ℝ) : ℂ) + Complex.I * ((g.eval t : ℝ) : ℂ) := by
        have hI : Complex.I * (-Complex.I) = (1 : ℂ) := by ring_nf; simp
        simp only [p, Polynomial.eval_smul, Polynomial.eval_add, eval_map_ofReal_qsp, smul_eq_mul]
        calc Complex.I ^ d * ((-Complex.I) ^ d *
              (((f.eval t : ℝ) : ℂ) + Complex.I * ((g.eval t : ℝ) : ℂ)))
            = (Complex.I * (-Complex.I)) ^ d *
                (((f.eval t : ℝ) : ℂ) + Complex.I * ((g.eval t : ℝ) : ℂ)) := by ring
          _ = ((f.eval t : ℝ) : ℂ) + Complex.I * ((g.eval t : ℝ) : ℂ) := by
              rw [hI, one_pow, one_mul]
      rw [hp_eval]
      simp
    · intro t ht
      have hp_eval : Complex.I ^ d * p.eval (t : ℂ) =
          ((f.eval t : ℝ) : ℂ) + Complex.I * ((g.eval t : ℝ) : ℂ) := by
        have hI : Complex.I * (-Complex.I) = (1 : ℂ) := by ring_nf; simp
        simp only [p, Polynomial.eval_smul, Polynomial.eval_add, eval_map_ofReal_qsp, smul_eq_mul]
        calc Complex.I ^ d * ((-Complex.I) ^ d *
              (((f.eval t : ℝ) : ℂ) + Complex.I * ((g.eval t : ℝ) : ℂ)))
            = (Complex.I * (-Complex.I)) ^ d *
                (((f.eval t : ℝ) : ℂ) + Complex.I * ((g.eval t : ℝ) : ℂ)) := by ring
          _ = ((f.eval t : ℝ) : ℂ) + Complex.I * ((g.eval t : ℝ) : ℂ) := by
              rw [hI, one_pow, one_mul]
      have hp_norm : ‖p.eval (t : ℂ)‖ ^ 2 = f.eval t ^ 2 + g.eval t ^ 2 := by
        have h1 : ‖Complex.I ^ d * p.eval (t : ℂ)‖ = ‖p.eval (t : ℂ)‖ := by
          rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
        rw [← h1, hp_eval, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp [sq]
      have hq_norm : ‖q.eval (t : ℂ)‖ ^ 2 = q_real.eval t ^ 2 := by
        dsimp only [q]
        rw [eval_map_ofReal_qsp, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [hp_norm, hq_norm]
      exact hpyth t ht

/-- **Matrix-Level Hermitian QSVT Real-Part Realization** (without requiring `|f(±1)| = 1`):
for any real polynomial `f : Polynomial ℝ` of degree `≤ d`, parity `d mod 2`, and `|f(t)| ≤ 1`
on `[-1, 1]`, and any unitary `(1, m)`-block-encoding `U_A` of a Hermitian matrix `A`, there
exists `Φ : Fin (d + 1) → ℝ` such that the `|0⟩|0^m⟩` block of `qsvtHermitianCircuit m n U_A Φ`
equals `cfc (fun x ↦ f.eval x) A`. -/
theorem qsvtHermitian_exists_realPart_cfc {m n d : ℕ}
    (U_A : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (hU_unit : U_A ∈ Matrix.unitaryGroup ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hA_herm : A.IsHermitian)
    (hBE : ∀ j k : Fin n → Bool,
      U_A (fun _ : Fin m ↦ false, j) (fun _ : Fin m ↦ false, k) = A j k)
    (f : Polynomial ℝ) (hf_deg : f.natDegree ≤ d)
    (hf_par : HasParity (f.map (algebraMap ℝ ℂ)) d)
    (hf_bound : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |f.eval t| ≤ 1) :
    ∃ Φ : Fin (d + 1) → ℝ, ∀ i j : Fin n → Bool,
      qsvtHermitianCircuit m n U_A Φ
          (false, fun _ : Fin m ↦ false, i) (false, fun _ : Fin m ↦ false, j) =
        cfc (fun x : ℝ ↦ f.eval x) A i j := by
  obtain ⟨p, q, hpdeg, hq0, hqdeg, hppar, hre, hnorm⟩ :=
    exists_qspPolyPair_realPart_eq_of_abs_le_one d f hf_deg hf_par hf_bound
  obtain ⟨Φ, hΦ⟩ := qsvtHermitian_exists_poly_cfc U_A hU_unit A hA_herm hBE p q hpdeg hq0 hqdeg
    hppar hnorm
  refine ⟨Φ, fun i j ↦ ?_⟩
  rw [hΦ i j]
  have hcfc : cfc (fun x : ℝ ↦ (Complex.I ^ d * p.eval (x : ℂ)).re) A =
      cfc (fun x : ℝ ↦ f.eval x) A := by
    refine cfc_congr fun x hx ↦ ?_
    obtain ⟨k, _, rfl⟩ := by
      simpa [hA_herm.spectrum_real_eq_range_eigenvalues] using hx
    have hmem : hA_herm.eigenvalues k ∈ Set.Icc (-1 : ℝ) 1 := by
      have hψ := hA_herm.eigenvectorBasis.orthonormal.ne_zero k
      have hev : A *ᵥ (hA_herm.eigenvectorBasis k).ofLp =
          ((hA_herm.eigenvalues k : ℝ) : ℂ) • (hA_herm.eigenvectorBasis k).ofLp := by
        ext r; simpa using congrFun (hA_herm.mulVec_eigenvectorBasis k) r
      have hvec0 : (hA_herm.eigenvectorBasis k).ofLp ≠ 0 := fun h0 ↦ hψ (by ext r; simp [h0])
      exact abs_le.mp (abs_eigenvalue_le_one_of_unitary_blockEncoding U_A hU_unit A hBE hev hvec0)
    exact hre (hA_herm.eigenvalues k) (abs_le.mpr hmem)
  exact congrFun (congrFun hcfc i) j

/-- For any continuous even function `k : ℝ → ℝ` on `[-1, 1]` taking values in `[0, 1]` and any
`ε > 0`, there exists an even-degree real polynomial `f : Polynomial ℝ` of even parity satisfying
`|f.eval t| ≤ 1` and `|f.eval t - k t| ≤ ε` for all `t ∈ [-1, 1]`. -/
theorem exists_even_realPoly_approx_of_abs_le_one (k : ℝ → ℝ)
    (hk_cont : ContinuousOn k (Set.Icc (-1 : ℝ) 1))
    (hk_even : ∀ t : ℝ, k (-t) = k t)
    (hk_nonneg : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ k t)
    (hk_le_one : ∀ t ∈ Set.Icc (-1 : ℝ) 1, k t ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (f : Polynomial ℝ),
      f.natDegree ≤ 2 * n ∧
      HasParity (f.map (algebraMap ℝ ℂ)) (2 * n) ∧
      (∀ t ∈ Set.Icc (-1 : ℝ) 1, |f.eval t| ≤ 1) ∧
      (∀ t ∈ Set.Icc (-1 : ℝ) 1, |f.eval t - k t| ≤ ε) := by
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ : 0 < δ := by positivity
  have hcont_scaled : ContinuousOn (fun t : ℝ ↦ (1 - δ) * k t) (Set.Icc (-1 : ℝ) 1) :=
    continuousOn_const.mul hk_cont
  obtain ⟨p₀, hp₀⟩ := exists_polynomial_near_of_continuousOn (-1) 1 _ hcont_scaled δ hδ
  let f : Polynomial ℝ := (1 / 2 : ℝ) • (p₀ + p₀.comp (-Polynomial.X))
  refine ⟨f.natDegree, f, by omega, ?_, ?_, ?_⟩
  · refine hasParity_of_eval_neg fun x ↦ ?_
    have hev : (2 * f.natDegree) % 2 = 0 := by omega
    have hpow : (-1 : ℂ) ^ (2 * f.natDegree) = 1 :=
      (Nat.even_iff.mpr hev).neg_one_pow
    rw [hpow, one_mul]
    simp only [f, Polynomial.map_smul, Polynomial.map_add, Polynomial.map_comp,
      Polynomial.map_neg, Polynomial.map_X, Polynomial.eval_smul, Polynomial.eval_add,
      Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, smul_eq_mul, neg_neg]
    ring
  · intro t ht
    have hnt : -t ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h1 := hp₀ t ht
    have h2 := hp₀ (-t) hnt
    have hkt0 : 0 ≤ k t := hk_nonneg t ht
    have hkt1 : k t ≤ 1 := hk_le_one t ht
    have hfev : f.eval t = (p₀.eval t + p₀.eval (-t)) / 2 := by
      simp [f, Polynomial.eval_smul, Polynomial.eval_add, Polynomial.eval_comp]; ring
    rw [hk_even t] at h2
    rw [abs_lt] at h1 h2
    rw [hfev, abs_le]
    have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
    constructor <;> nlinarith
  · intro t ht
    have hnt : -t ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h1 := hp₀ t ht
    have h2 := hp₀ (-t) hnt
    have hkt0 : 0 ≤ k t := hk_nonneg t ht
    have hkt1 : k t ≤ 1 := hk_le_one t ht
    have hfev : f.eval t = (p₀.eval t + p₀.eval (-t)) / 2 := by
      simp [f, Polynomial.eval_smul, Polynomial.eval_add, Polynomial.eval_comp]; ring
    rw [hk_even t] at h2
    rw [abs_lt] at h1 h2
    have hδε : δ ≤ ε / 2 := min_le_left _ _
    rw [hfev, abs_le]
    constructor <;> nlinarith

end Papers.arxiv_2402_11205
