module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Sanju Mandal,
   "Existence of Solutions to Systems of General Quadratic Functional Equations in
   $\mathbb{C}^n$", arXiv:2404.11102, https://arxiv.org/abs/2404.11102. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_11102.BorelPeriodic
public import Papers.arxiv_2404_11102.DifferenceSystems
public import Papers.arxiv_2404_11102.QuadraticAlgebra

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Difference-System Counterexamples and Example 3.1 Analysis

This module formalizes under standard Lean axioms the $\mathbb{C}^3$ counterexample to the
Equation (3.1) four-term univariate-sum ansatz and the non-existence audit and valid order-5
symmetric companion for Example 3.1 in Subsection 3.1 of `arXiv:2404.11102`:

* Explicit $\mathbb{C}^3$ solution demonstrating that finite-order transcendental entire solutions
  need not fit the four-term univariate-sum periodic ansatz (`counterexample_eq_3_1_ansatz_dim3`).
* Non-existence audit for the asymmetric system printed in Example 3.1 (`example_3_1_no_solution`,
  `example_3_1_printed_pair_fails`) together with an explicit symmetric order-5 companion solution
  (`example_3_1_order_five_companion`).

## Main declarations

All public declarations live in `namespace Papers.«arxiv-2404.11102»`:

* `counterexample_eq_3_1_ansatz_dim3`
* `example_3_1_no_solution`, `example_3_1_printed_pair_fails`, `example_3_1_order_five_companion`

## Source correspondence

In `arXiv:2404.11102`, Subsection 3.1:
* Equation (3.1) (lines 521--526): `counterexample_eq_3_1_ansatz_dim3`.
* Example 3.1 (lines 790--806): `example_3_1_no_solution`, `example_3_1_printed_pair_fails`,
  `example_3_1_order_five_companion`.
-/

public section

open Complex

namespace Papers.arxiv_2404_11102

private lemma not_const_of_C_mul_not_const_ex {n : ℕ} {u : ℂ} {P : MvPolynomial (Fin n) ℂ}
    (hu : u ≠ 0) (hP : ¬ ∃ w : ℂ, P = MvPolynomial.C w) :
    ¬ ∃ w : ℂ, MvPolynomial.C u * P = MvPolynomial.C w := by
  rintro ⟨w, hw⟩; refine hP ⟨u⁻¹ * w, ?_⟩
  calc P = MvPolynomial.C u⁻¹ * (MvPolynomial.C u * P) := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hu, map_one, one_mul]
    _ = MvPolynomial.C (u⁻¹ * w) := by rw [hw, ← map_mul]

private lemma linearPoly_eval_ex {n : ℕ} (a : Fin n → ℂ) (z : Fin n → ℂ) :
    MvPolynomial.eval z (∑ r : Fin n, MvPolynomial.C (a r) * MvPolynomial.X r) =
      linearForm a z := by simp [linearForm_def]

/-! ### Counterexample to the Four-Term Univariate-Sum Ansatz in $\mathbb{C}^3$ -/

private lemma trig_poly_eq_implies_pm_const {n : ℕ} {D₁₁ D₁₂ : ℂ}
    (hminus : I * D₁₁ - D₁₂ ≠ 0) (_hplus : I * D₁₁ + D₁₂ ≠ 0)
    {P Q : MvPolynomial (Fin n) ℂ} (hP_nc : ¬ ∃ w : ℂ, P = MvPolynomial.C w)
    (heq : ∀ z : Fin n → ℂ,
      D₁₁ * Complex.cos (MvPolynomial.eval z P) - D₁₂ * Complex.sin (MvPolynomial.eval z P) =
      D₁₁ * Complex.cos (MvPolynomial.eval z Q) - D₁₂ * Complex.sin (MvPolynomial.eval z Q)) :
    (∃ w : ℂ, P - Q = MvPolynomial.C w) ∨ (∃ w : ℂ, P + Q = MvPolynomial.C w) := by
  by_contra hboth
  have hsub_nc : ¬ ∃ w : ℂ, P - Q = MvPolynomial.C w := fun h ↦ hboth (Or.inl h)
  have hadd_nc : ¬ ∃ w : ℂ, P + Q = MvPolynomial.C w := fun h ↦ hboth (Or.inr h)
  let α₁ : ℂ := (D₁₁ + I * D₁₂) / 2; let α₂ : ℂ := (D₁₁ - I * D₁₂) / 2
  have hα₁_ne : α₁ ≠ 0 := fun h0 ↦ hminus <| by
    have h1 : D₁₁ + I * D₁₂ = 0 := by dsimp [α₁] at h0; linear_combination 2 * h0
    linear_combination I * h1 - D₁₂ * I_sq
  have htrig (θ : ℂ) : D₁₁ * Complex.cos θ - D₁₂ * Complex.sin θ =
      α₁ * Complex.exp (I * θ) + α₂ * Complex.exp (-I * θ) := by
    rw [Complex.cos, Complex.sin, mul_comm θ I, show -θ * I = -I * θ by ring]
    dsimp [α₁, α₂]; ring
  have h2I : (2 : ℂ) * I ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
  have hm2I : (-2 : ℂ) * I ≠ 0 := mul_ne_zero (neg_ne_zero.mpr two_ne_zero) I_ne_zero
  have hQ_nc : ¬ ∃ w : ℂ, Q = MvPolynomial.C w := by
    rintro ⟨w, rfl⟩
    let Ps3 : Fin 3 → MvPolynomial (Fin n) ℂ :=
      ![MvPolynomial.C α₁, MvPolynomial.C α₂,
        MvPolynomial.C (-(D₁₁ * Complex.cos w - D₁₂ * Complex.sin w))]
    let Qs3 : Fin 3 → MvPolynomial (Fin n) ℂ :=
      ![MvPolynomial.C I * P, MvPolynomial.C (-I) * P, 0]
    have hQs3 : ∀ i ∈ (Finset.univ : Finset (Fin 3)), ∀ j ∈ Finset.univ, i ≠ j →
        ¬ ∃ c : ℂ, Qs3 i - Qs3 j = MvPolynomial.C c := by
      intro i _ j _ hij; fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · change ¬ ∃ c, MvPolynomial.C I * P - MvPolynomial.C (-I) * P = MvPolynomial.C c
        rw [show MvPolynomial.C I * P - MvPolynomial.C (-I) * P = MvPolynomial.C (2 * I) * P by
          rw [← sub_mul, ← map_sub]; congr 2; ring]
        exact not_const_of_C_mul_not_const_ex h2I hP_nc
      · change ¬ ∃ c, MvPolynomial.C I * P - (0 : MvPolynomial (Fin n) ℂ) = MvPolynomial.C c
        simpa using not_const_of_C_mul_not_const_ex I_ne_zero hP_nc
      · change ¬ ∃ c, MvPolynomial.C (-I) * P - MvPolynomial.C I * P = MvPolynomial.C c
        rw [show MvPolynomial.C (-I) * P - MvPolynomial.C I * P = MvPolynomial.C (-2 * I) * P by
          rw [← sub_mul, ← map_sub]; congr 2; ring]
        exact not_const_of_C_mul_not_const_ex hm2I hP_nc
      · exact absurd rfl hij
      · change ¬ ∃ c, MvPolynomial.C (-I) * P - (0 : MvPolynomial (Fin n) ℂ) = MvPolynomial.C c
        simpa using not_const_of_C_mul_not_const_ex (neg_ne_zero.mpr I_ne_zero) hP_nc
      · change ¬ ∃ c, (0 : MvPolynomial (Fin n) ℂ) - MvPolynomial.C I * P = MvPolynomial.C c
        rw [show (0 : MvPolynomial (Fin n) ℂ) - MvPolynomial.C I * P =
          MvPolynomial.C (-I) * P by rw [zero_sub, ← neg_mul, ← map_neg]]
        exact not_const_of_C_mul_not_const_ex (neg_ne_zero.mpr I_ne_zero) hP_nc
      · change ¬ ∃ c, (0 : MvPolynomial (Fin n) ℂ) - MvPolynomial.C (-I) * P = MvPolynomial.C c
        rw [show (0 : MvPolynomial (Fin n) ℂ) - MvPolynomial.C (-I) * P =
          MvPolynomial.C I * P by rw [zero_sub, ← neg_mul, ← map_neg, neg_neg]]
        exact not_const_of_C_mul_not_const_ex I_ne_zero hP_nc
      · exact absurd rfl hij
    have hsum3 (z : Fin n → ℂ) :
        ∑ k : Fin 3,
          MvPolynomial.eval z (Ps3 k) * Complex.exp (MvPolynomial.eval z (Qs3 k)) = 0 := by
      rw [Fin.sum_univ_three]
      simp only [Ps3, Qs3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        map_mul, map_zero, MvPolynomial.eval_C, Complex.exp_zero, mul_one]
      have hz := heq z; rw [htrig, MvPolynomial.eval_C] at hz; linear_combination hz
    have h0 := eq_zero_of_sum_mvPolynomial_mul_exp_eq_zero
      Finset.univ Ps3 Qs3 hQs3 hsum3 0 (Finset.mem_univ 0)
    exact hα₁_ne (by simpa [Ps3] using congr_arg (MvPolynomial.eval 0) h0)
  have hneg_sub : ¬ ∃ w : ℂ, Q - P = MvPolynomial.C w := fun ⟨w, hw⟩ ↦
    hsub_nc ⟨-w, by rw [show P - Q = -(Q - P) by abel, hw, map_neg]⟩
  have hneg_add : ¬ ∃ w : ℂ, Q + P = MvPolynomial.C w := fun ⟨w, hw⟩ ↦
    hadd_nc ⟨w, by rw [add_comm]; exact hw⟩
  let Ps : Fin 4 → MvPolynomial (Fin n) ℂ :=
    ![MvPolynomial.C α₁, MvPolynomial.C α₂, MvPolynomial.C (-α₁), MvPolynomial.C (-α₂)]
  let Qs : Fin 4 → MvPolynomial (Fin n) ℂ :=
    ![MvPolynomial.C I * P, MvPolynomial.C (-I) * P, MvPolynomial.C I * Q, MvPolynomial.C (-I) * Q]
  have hQs : ∀ i ∈ (Finset.univ : Finset (Fin 4)), ∀ j ∈ Finset.univ, i ≠ j →
      ¬ ∃ w : ℂ, Qs i - Qs j = MvPolynomial.C w := by
    intro i _ j _ hij; fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change ¬ ∃ w, MvPolynomial.C I * P - MvPolynomial.C (-I) * P = MvPolynomial.C w
      rw [show MvPolynomial.C I * P - MvPolynomial.C (-I) * P = MvPolynomial.C (2 * I) * P by
        rw [← sub_mul, ← map_sub]; congr 2; ring]
      exact not_const_of_C_mul_not_const_ex h2I hP_nc
    · change ¬ ∃ w, MvPolynomial.C I * P - MvPolynomial.C I * Q = MvPolynomial.C w
      rw [show MvPolynomial.C I * P - MvPolynomial.C I * Q = MvPolynomial.C I * (P - Q) by ring]
      exact not_const_of_C_mul_not_const_ex I_ne_zero hsub_nc
    · change ¬ ∃ w, MvPolynomial.C I * P - MvPolynomial.C (-I) * Q = MvPolynomial.C w
      rw [show MvPolynomial.C I * P - MvPolynomial.C (-I) * Q = MvPolynomial.C I * (P + Q) by
        rw [map_neg]; ring]
      exact not_const_of_C_mul_not_const_ex I_ne_zero hadd_nc
    · change ¬ ∃ w, MvPolynomial.C (-I) * P - MvPolynomial.C I * P = MvPolynomial.C w
      rw [show MvPolynomial.C (-I) * P - MvPolynomial.C I * P = MvPolynomial.C (-2 * I) * P by
        rw [← sub_mul, ← map_sub]; congr 2; ring]
      exact not_const_of_C_mul_not_const_ex hm2I hP_nc
    · exact absurd rfl hij
    · change ¬ ∃ w, MvPolynomial.C (-I) * P - MvPolynomial.C I * Q = MvPolynomial.C w
      rw [show MvPolynomial.C (-I) * P - MvPolynomial.C I * Q = MvPolynomial.C (-I) * (P + Q) by
        rw [map_neg]; ring]
      exact not_const_of_C_mul_not_const_ex (neg_ne_zero.mpr I_ne_zero) hadd_nc
    · change ¬ ∃ w, MvPolynomial.C (-I) * P - MvPolynomial.C (-I) * Q = MvPolynomial.C w
      rw [show MvPolynomial.C (-I) * P - MvPolynomial.C (-I) * Q =
        MvPolynomial.C (-I) * (P - Q) by ring]
      exact not_const_of_C_mul_not_const_ex (neg_ne_zero.mpr I_ne_zero) hsub_nc
    · change ¬ ∃ w, MvPolynomial.C I * Q - MvPolynomial.C I * P = MvPolynomial.C w
      rw [show MvPolynomial.C I * Q - MvPolynomial.C I * P = MvPolynomial.C I * (Q - P) by ring]
      exact not_const_of_C_mul_not_const_ex I_ne_zero hneg_sub
    · change ¬ ∃ w, MvPolynomial.C I * Q - MvPolynomial.C (-I) * P = MvPolynomial.C w
      rw [show MvPolynomial.C I * Q - MvPolynomial.C (-I) * P = MvPolynomial.C I * (Q + P) by
        rw [map_neg]; ring]
      exact not_const_of_C_mul_not_const_ex I_ne_zero hneg_add
    · exact absurd rfl hij
    · change ¬ ∃ w, MvPolynomial.C I * Q - MvPolynomial.C (-I) * Q = MvPolynomial.C w
      rw [show MvPolynomial.C I * Q - MvPolynomial.C (-I) * Q = MvPolynomial.C (2 * I) * Q by
        rw [← sub_mul, ← map_sub]; congr 2; ring]
      exact not_const_of_C_mul_not_const_ex h2I hQ_nc
    · change ¬ ∃ w, MvPolynomial.C (-I) * Q - MvPolynomial.C I * P = MvPolynomial.C w
      rw [show MvPolynomial.C (-I) * Q - MvPolynomial.C I * P = MvPolynomial.C (-I) * (Q + P) by
        rw [map_neg]; ring]
      exact not_const_of_C_mul_not_const_ex (neg_ne_zero.mpr I_ne_zero) hneg_add
    · change ¬ ∃ w, MvPolynomial.C (-I) * Q - MvPolynomial.C (-I) * P = MvPolynomial.C w
      rw [show MvPolynomial.C (-I) * Q - MvPolynomial.C (-I) * P =
        MvPolynomial.C (-I) * (Q - P) by ring]
      exact not_const_of_C_mul_not_const_ex (neg_ne_zero.mpr I_ne_zero) hneg_sub
    · change ¬ ∃ w, MvPolynomial.C (-I) * Q - MvPolynomial.C I * Q = MvPolynomial.C w
      rw [show MvPolynomial.C (-I) * Q - MvPolynomial.C I * Q = MvPolynomial.C (-2 * I) * Q by
        rw [← sub_mul, ← map_sub]; congr 2; ring]
      exact not_const_of_C_mul_not_const_ex hm2I hQ_nc
    · exact absurd rfl hij
  have hsum4 (z : Fin n → ℂ) :
      ∑ k : Fin 4, MvPolynomial.eval z (Ps k) * Complex.exp (MvPolynomial.eval z (Qs k)) = 0 := by
    rw [Fin.sum_univ_four]
    simp only [Ps, Qs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      map_mul, MvPolynomial.eval_C]
    have hz := heq z; rw [htrig, htrig] at hz; linear_combination hz
  have h0 := eq_zero_of_sum_mvPolynomial_mul_exp_eq_zero
    Finset.univ Ps Qs hQs hsum4 0 (Finset.mem_univ 0)
  exact hα₁_ne (by simpa [Ps] using congr_arg (MvPolynomial.eval 0) h0)

private lemma homogeneousComponent_aeval_linear {n : ℕ} (k : ℕ) (d : Fin n → ℂ)
    (p : Polynomial ℂ) :
    MvPolynomial.homogeneousComponent k
        (Polynomial.aeval (∑ j : Fin n, MvPolynomial.C (d j) * MvPolynomial.X j) p) =
      Polynomial.aeval (∑ j : Fin n, MvPolynomial.C (d j) * MvPolynomial.X j)
        (Polynomial.monomial k (p.coeff k)) := by
  let L : MvPolynomial (Fin n) ℂ := ∑ j : Fin n, MvPolynomial.C (d j) * MvPolynomial.X j
  have hL_hom : L.IsHomogeneous 1 :=
    MvPolynomial.IsHomogeneous.sum Finset.univ _ 1 fun j _ ↦ MvPolynomial.isHomogeneous_C_mul_X _ _
  change MvPolynomial.homogeneousComponent k (Polynomial.aeval L p) =
    Polynomial.aeval L (Polynomial.monomial k (p.coeff k))
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, Polynomial.coeff_add, map_add, map_add, hp, hq]
  | monomial m c =>
    have hmon_eq (r : ℕ) (a : ℂ) :
        Polynomial.aeval L (Polynomial.monomial r a) = MvPolynomial.C a * L ^ r := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C,
        MvPolynomial.algebraMap_eq, map_pow, Polynomial.aeval_X]
    have hmon_hom : (MvPolynomial.C c * L ^ m).IsHomogeneous m := by
      simpa only [one_mul] using (hL_hom.pow m).C_mul c
    rw [hmon_eq m c, MvPolynomial.homogeneousComponent_of_mem hmon_hom, Polynomial.coeff_monomial]
    by_cases hkm : k = m
    · subst hkm; simp [hmon_eq]
    · simp [hkm]

private lemma homogeneousComponent_C_of_pos {n k : ℕ} (hk : 0 < k) (w : ℂ) :
    MvPolynomial.homogeneousComponent k (MvPolynomial.C w : MvPolynomial (Fin n) ℂ) = 0 :=
  MvPolynomial.homogeneousComponent_eq_zero k (MvPolynomial.C w)
    (by simpa [MvPolynomial.totalDegree_C] using hk)

/-- **Counterexample to the Four-Term Univariate-Sum Periodic Ansatz in $\mathbb{C}^3$**: for
`c = ![1, 1, 1] : Fin 3 → ℂ` and `(a, α, b, β, γ, C) = (1, 2, 1, 0, 0, -1)` (satisfying all
standing difference-system hypotheses), there exists a finite-order transcendental entire solution
pair `(f₁, f₂)` to the quadratic difference system such that `f₁` cannot be written in the
trigonometric form using any sum of four univariate polynomials in linear forms. -/
theorem counterexample_eq_3_1_ansatz_dim3 :
    let c : Fin 3 → ℂ := ![1, 1, 1]
    ∃ f₁ f₂ : (Fin 3 → ℂ) → ℂ,
      IsFiniteOrderTranscendentalEntire f₁ ∧ IsFiniteOrderTranscendentalEntire f₂ ∧
      (∀ z, quadPoly 1 2 1 0 0 (-1) (f₁ z) (f₂ (z + c)) = 0) ∧
      (∀ z, quadPoly 1 2 1 0 0 (-1) (f₂ z) (f₁ (z + c)) = 0) ∧
      ¬ ∃ (a' : Fin 3 → ℂ) (b' : ℂ) (d : Fin 4 → Fin 3 → ℂ) (H : Fin 4 → Polynomial ℂ),
        ∀ z, f₁ z =
          coeffD11 1 2 1 0 0 (-1) *
            Complex.cos (linearForm a' z +
              (∑ m : Fin 4, (H m).eval (linearForm (d m) z)) + b') -
          coeffD12 1 2 1 0 0 (-1) *
            Complex.sin (linearForm a' z +
              (∑ m : Fin 4, (H m).eval (linearForm (d m) z)) + b') +
          shiftT1 1 2 1 0 0 := by
  intro c
  have hab : (1 : ℂ) * 1 ≠ 0 := by norm_num
  have hΔ : companionDet 1 2 1 0 0 (-1) ≠ 0 := by rw [companionDet_def]; norm_num
  have hα0 : (2 : ℂ) ^ 2 ≠ 0 := by norm_num
  have hαab : (2 : ℂ) ^ 2 ≠ 1 * 1 := by norm_num
  have hsym : symEigenDiscr 1 2 1 ≠ 0 := by rw [symEigenDiscr_def]; norm_num
  have hT : shiftT1 1 2 1 0 0 = shiftT2 1 2 1 0 0 := by
    rw [shiftT1_zero_zero, shiftT2_zero_zero]
  have hR12_ne : ratioR12 1 2 1 0 0 (-1) ≠ 0 := by
    simpa only [ratioR12Signed_one] using
      ratioR12Signed_ne_zero hab hΔ hα0 hαab hsym (by norm_num : (1 : ℂ) ^ 2 = 1)
  have hR_prod : ratioR11 1 2 1 0 0 (-1) * ratioR12 1 2 1 0 0 (-1) = ratioR13 1 2 1 0 0 (-1) :=
    (ratioR11_mul_ratioR12_eq_ratioR13_iff hab hΔ hα0 hαab hsym).mpr rfl
  let lam0 : ℂ := -I * Complex.log (ratioR12 1 2 1 0 0 (-1))
  have hexp_pos : Complex.exp (I * lam0) = ratioR12 1 2 1 0 0 (-1) := by
    have hI : I * lam0 = Complex.log (ratioR12 1 2 1 0 0 (-1)) := by
      dsimp [lam0]; calc I * (-I * Complex.log _) = -(I ^ 2) * Complex.log _ := by ring
        _ = Complex.log _ := by rw [I_sq]; ring
    rw [hI, Complex.exp_log hR12_ne]
  let a_lin : Fin 3 → ℂ := ![lam0, 0, 0]
  have hac : linearForm a_lin c = lam0 := by
    simp [linearForm_def, Fin.sum_univ_three, a_lin, c]
  let Ψ : MvPolynomial (Fin 3) ℂ :=
    (MvPolynomial.X 0 - MvPolynomial.X 1) ^ 4 * (MvPolynomial.X 1 - MvPolynomial.X 2) ^ 4
  have hper_and := not_exists_four_univariate_linear_of_c3_periodic
  have hΨ_hom : Ψ.IsHomogeneous 8 := by
    have h1 : (MvPolynomial.X (0 : Fin 3) - MvPolynomial.X 1 :
        MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 :=
      (MvPolynomial.isHomogeneous_X ℂ 0).sub (MvPolynomial.isHomogeneous_X ℂ 1)
    have h2 : (MvPolynomial.X (1 : Fin 3) - MvPolynomial.X 2 :
        MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 :=
      (MvPolynomial.isHomogeneous_X ℂ 1).sub (MvPolynomial.isHomogeneous_X ℂ 2)
    simpa only [one_mul] using (h1.pow 4).mul (h2.pow 4)
  have hΨ_ne0 : Ψ ≠ 0 := fun h0 ↦ by
    have hv := congr_arg (MvPolynomial.eval (![1, 0, -1] : Fin 3 → ℂ)) h0
    simp [Ψ] at hv
  have hL_hom (v : Fin 3 → ℂ) :
      (∑ r : Fin 3, MvPolynomial.C (v r) * MvPolynomial.X r).IsHomogeneous 1 :=
    MvPolynomial.IsHomogeneous.sum Finset.univ _ 1 fun r _ ↦ MvPolynomial.isHomogeneous_C_mul_X _ _
  have hnc : ¬ ∃ w : ℂ,
      (∑ r : Fin 3, MvPolynomial.C (a_lin r) * MvPolynomial.X r) + Ψ = MvPolynomial.C w := by
    rintro ⟨w, hw⟩
    have hcomp := congr_arg (MvPolynomial.homogeneousComponent 8) hw
    rw [map_add, MvPolynomial.homogeneousComponent_of_mem (hL_hom a_lin),
      MvPolynomial.homogeneousComponent_of_mem hΨ_hom,
      homogeneousComponent_C_of_pos (by decide : 0 < 8)] at hcomp
    rw [ite_eq_right (by decide : (8 : ℕ) ≠ 1), zero_add,
      ite_eq_left (rfl : (8 : ℕ) = 8)] at hcomp
    exact hΨ_ne0 hcomp
  have h12_eq : ratioR12 1 2 1 0 0 (-1) * Complex.exp (I * (-linearForm a_lin c - 0 + 0)) = 1 := by
    rw [sub_zero, add_zero, hac, mul_neg, Complex.exp_neg, hexp_pos, mul_inv_cancel₀ hR12_ne]
  have h11_eq : ratioR11 1 2 1 0 0 (-1) * Complex.exp (I * (linearForm a_lin c + 0 - 0)) =
      ratioR13 1 2 1 0 0 (-1) := by rw [add_zero, sub_zero, hac, hexp_pos, hR_prod]
  have hsol := difference_system_of_branch_one hab hΔ hα0 hαab hsym hT hper_and.1 hnc
    h12_eq (by simpa only [sub_zero, add_zero] using h12_eq)
    h11_eq (by simpa only [sub_zero, add_zero] using h11_eq)
  refine ⟨_, _, hsol.1, hsol.2.1, hsol.2.2.1, hsol.2.2.2, ?_⟩
  rintro ⟨a', b', d, H, hf₁_eq⟩
  let P : MvPolynomial (Fin 3) ℂ :=
    (∑ r : Fin 3, MvPolynomial.C (a_lin r) * MvPolynomial.X r) + Ψ
  let Q : MvPolynomial (Fin 3) ℂ :=
    (∑ r : Fin 3, MvPolynomial.C (a' r) * MvPolynomial.X r) +
      (∑ m : Fin 4,
        Polynomial.aeval (∑ j : Fin 3, MvPolynomial.C (d m j) * MvPolynomial.X j) (H m)) +
      MvPolynomial.C b'
  have hterm_eval (z : Fin 3 → ℂ) (m : Fin 4) :
      MvPolynomial.eval z
          (Polynomial.aeval (∑ j : Fin 3, MvPolynomial.C (d m j) * MvPolynomial.X j) (H m)) =
        (H m).eval (linearForm (d m) z) := by
    have hcomp : (MvPolynomial.aeval z).comp
        (Polynomial.aeval (∑ j : Fin 3, MvPolynomial.C (d m j) * MvPolynomial.X j)) =
        Polynomial.aeval (linearForm (d m) z) := by
      apply Polynomial.algHom_ext; simp [linearForm_def]
    exact AlgHom.congr_fun hcomp (H m)
  have hQ_eval (z : Fin 3 → ℂ) :
      MvPolynomial.eval z Q =
        linearForm a' z + (∑ m : Fin 4, (H m).eval (linearForm (d m) z)) + b' := by
    dsimp [Q]
    rw [map_add, map_add, linearPoly_eval_ex, map_sum, MvPolynomial.eval_C]
    simp_rw [hterm_eval]
  have htrig_eq (z : Fin 3 → ℂ) :
      coeffD11 1 2 1 0 0 (-1) * Complex.cos (MvPolynomial.eval z P) -
        coeffD12 1 2 1 0 0 (-1) * Complex.sin (MvPolynomial.eval z P) =
      coeffD11 1 2 1 0 0 (-1) * Complex.cos (MvPolynomial.eval z Q) -
        coeffD12 1 2 1 0 0 (-1) * Complex.sin (MvPolynomial.eval z Q) := by
    have hz := hf₁_eq z
    have hPe : MvPolynomial.eval z P = linearForm a_lin z + MvPolynomial.eval z Ψ + 0 := by
      dsimp [P]; rw [map_add, linearPoly_eval_ex, add_zero]
    rw [hPe, hQ_eval z]; linear_combination hz
  have hDm := I_mul_coeffD11Signed_sub_ne_zero hab hΔ hα0 hαab hsym (by norm_num : (1 : ℂ) ^ 2 = 1)
  have hDp := I_mul_coeffD11Signed_add_ne_zero hab hΔ hα0 hαab hsym (by norm_num : (1 : ℂ) ^ 2 = 1)
  simp only [coeffD11Signed_one, coeffD12Signed_one] at hDm hDp
  have hdeg8_P : MvPolynomial.homogeneousComponent 8 P = Ψ := by
    simp [P, map_add, MvPolynomial.homogeneousComponent_of_mem (hL_hom a_lin),
      MvPolynomial.homogeneousComponent_of_mem hΨ_hom]
  have hdeg8_Q : MvPolynomial.homogeneousComponent 8 Q =
      ∑ m : Fin 4, Polynomial.aeval (∑ j : Fin 3, MvPolynomial.C (d m j) * MvPolynomial.X j)
        (Polynomial.monomial 8 ((H m).coeff 8)) := by
    dsimp [Q]
    rw [map_add, map_add, MvPolynomial.homogeneousComponent_of_mem (hL_hom a'),
      ite_eq_right (by decide : (8 : ℕ) ≠ 1), zero_add,
      homogeneousComponent_C_of_pos (by decide : 0 < 8), add_zero, map_sum]
    exact Finset.sum_congr rfl fun m _ ↦ homogeneousComponent_aeval_linear 8 (d m) (H m)
  rcases trig_poly_eq_implies_pm_const hDm hDp hnc htrig_eq with ⟨w, hw⟩ | ⟨w, hw⟩
  · have h8 := congr_arg (MvPolynomial.homogeneousComponent 8) hw
    rw [map_sub, hdeg8_P, hdeg8_Q, homogeneousComponent_C_of_pos (by decide : 0 < 8)] at h8
    exact hper_and.2 ⟨d, fun m ↦ Polynomial.monomial 8 ((H m).coeff 8), sub_eq_zero.mp h8⟩
  · have h8 := congr_arg (MvPolynomial.homogeneousComponent 8) hw
    rw [map_add, hdeg8_P, hdeg8_Q, homogeneousComponent_C_of_pos (by decide : 0 < 8)] at h8
    refine hper_and.2 ⟨d, fun m ↦ Polynomial.monomial 8 (-(H m).coeff 8), ?_⟩
    change Ψ = _
    rw [eq_neg_of_add_eq_zero_left h8, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [← map_neg, ← Polynomial.monomial_neg]

/-! ### Example 3.1 Non-Existence Audit and Valid Order-5 Symmetric Companion -/

/-- **Non-Existence Audit for the Asymmetric Example System**: the asymmetric quadratic difference
system `3 f₁(z)^2 - 4 f₁(z) f₂(z+c) + f₂(z+c)^2 + 4 f₁(z) - 4 f₂(z+c) = 1` and its swap with
`c = ![3, 1, -2]` satisfies all standing hypotheses (`ab ≠ 0`, `Δ ≠ 0`, `α^2 ≠ 0, ab`, `c ≠ 0`),
yet admits no pair of finite-order transcendental entire solutions because `a = 3 ≠ 1 = b`. -/
theorem example_3_1_no_solution :
    let c : Fin 3 → ℂ := ![3, 1, -2]
    ((3 : ℂ) * 1 ≠ 0) ∧ (companionDet 3 (-2) 1 2 (-2) (-1) ≠ 0) ∧
    ((-2 : ℂ) ^ 2 ≠ 0) ∧ ((-2 : ℂ) ^ 2 ≠ 3 * 1) ∧ (c ≠ 0) ∧
    ¬ ∃ f₁ f₂ : (Fin 3 → ℂ) → ℂ,
      IsFiniteOrderTranscendentalEntire f₁ ∧ IsFiniteOrderTranscendentalEntire f₂ ∧
      (∀ z, 3 * f₁ z ^ 2 - 4 * f₁ z * f₂ (z + c) + f₂ (z + c) ^ 2 +
        4 * f₁ z - 4 * f₂ (z + c) = 1) ∧
      (∀ z, 3 * f₂ z ^ 2 - 4 * f₂ z * f₁ (z + c) + f₁ (z + c) ^ 2 +
        4 * f₂ z - 4 * f₁ (z + c) = 1) := by
  intro c
  have hab : (3 : ℂ) * 1 ≠ 0 := by norm_num
  have hΔ : companionDet 3 (-2) 1 2 (-2) (-1) ≠ 0 := by rw [companionDet_def]; norm_num
  have hα0 : (-2 : ℂ) ^ 2 ≠ 0 := by norm_num
  have hαab : (-2 : ℂ) ^ 2 ≠ 3 * 1 := by norm_num
  have hc : c ≠ 0 := fun h0 ↦ by have := congr_fun h0 0; simp [c] at this
  refine ⟨hab, hΔ, hα0, hαab, hc, ?_⟩
  rintro ⟨f₁, f₂, hf₁, hf₂, h1, h2⟩
  have h3eq1 := (eq_and_shiftT1_eq_shiftT2_of_difference_system hc hab hΔ hα0 hαab hf₁ hf₂
    (fun z ↦ by rw [quadPoly_def]; linear_combination h1 z)
    (fun z ↦ by rw [quadPoly_def]; linear_combination h2 z)).1
  norm_num at h3eq1

/-- Direct verification confirming that the printed trigonometric-polynomial pair (for either sign
choice `ε ∈ {1, -1}` of the printed square roots) does not satisfy the displayed asymmetric
difference system on `Fin 3 → ℂ`. -/
theorem example_3_1_printed_pair_fails (ε : ℂ) (hε : ε ^ 2 = 1) :
    let c : Fin 3 → ℂ := ![3, 1, -2]
    let d1 : ℂ := (-2 : ℂ) / csqrt (10 + ε * 6 * csqrt 5)
    let d2 : ℂ := (-1 + ε * csqrt 5) / csqrt (30 - ε * 14 * csqrt 5)
    let L : (Fin 3 → ℂ) → ℂ := fun z ↦
      2 * z 0 + (Complex.log 3 / (2 * I)) * z 1 + 3 * z 2
    let p : (Fin 3 → ℂ) → ℂ := fun z ↦ 2 * z 0 - 4 * z 1 + z 2
    let b₁ : ℂ := (1 + Complex.log 5) / (2 * I)
    let b₂ : ℂ := 1 / (2 * I)
    let f₁ : (Fin 3 → ℂ) → ℂ := fun z ↦
      d1 * Complex.cos (L z + p z ^ 5 + b₁) - d2 * Complex.sin (L z + p z ^ 2 + b₁) - 2
    let f₂ : (Fin 3 → ℂ) → ℂ := fun z ↦
      d1 * Complex.cos (L z + p z ^ 5 + b₂) + d2 * Complex.sin (L z + p z ^ 4 + b₂) - 2
    ¬ ((∀ z, 3 * f₁ z ^ 2 - 4 * f₁ z * f₂ (z + c) + f₂ (z + c) ^ 2 +
          4 * f₁ z - 4 * f₂ (z + c) = 1) ∧
       (∀ z, 3 * f₂ z ^ 2 - 4 * f₂ z * f₁ (z + c) + f₁ (z + c) ^ 2 +
          4 * f₂ z - 4 * f₁ (z + c) = 1)) := by
  intro c d1 d2 L p b₁ b₂ f₁ f₂ ⟨h1, h2⟩
  have h5_sq : csqrt 5 ^ 2 = 5 := csqrt_sq 5
  have hd1_ne : d1 ≠ 0 := by
    refine div_ne_zero (by norm_num) (csqrt_eq_zero_iff.not.mpr fun h0 ↦ ?_)
    have hsq : (10 : ℂ) ^ 2 - (ε * 6 * csqrt 5) ^ 2 = 0 := by
      linear_combination (10 - ε * 6 * csqrt 5) * h0
    have hval : (10 : ℂ) ^ 2 - (ε * 6 * csqrt 5) ^ 2 = -80 := by
      linear_combination -36 * csqrt 5 ^ 2 * hε - 36 * h5_sq
    rw [hval] at hsq; norm_num at hsq
  let mkP (k : ℕ) (b₀ : ℂ) : MvPolynomial (Fin 3) ℂ :=
    MvPolynomial.C 2 * MvPolynomial.X 0 +
      MvPolynomial.C (Complex.log 3 / (2 * I)) * MvPolynomial.X 1 +
      MvPolynomial.C 3 * MvPolynomial.X 2 +
      (MvPolynomial.C 2 * MvPolynomial.X 0 - MvPolynomial.C 4 * MvPolynomial.X 1 +
        MvPolynomial.X 2) ^ k + MvPolynomial.C b₀
  have hmkP (k : ℕ) (b₀ : ℂ) (z : Fin 3 → ℂ) :
      MvPolynomial.eval z (mkP k b₀) = L z + p z ^ k + b₀ := by simp [mkP, L, p]
  have mkFOTE (b₀ : ℂ) (k : ℕ) (hk : k < 5) (sgn : ℂ) :
      IsFiniteOrderTranscendentalEntire (fun z ↦
        d1 * Complex.cos (L z + p z ^ 5 + b₀) +
          sgn * d2 * Complex.sin (L z + p z ^ k + b₀) - 2) := by
    let g : (Fin 3 → ℂ) → ℂ := fun z ↦
      d1 * Complex.cos (L z + p z ^ 5 + b₀) + sgn * d2 * Complex.sin (L z + p z ^ k + b₀) - 2
    have hg_eq : g = fun z ↦
        d1 * Complex.cos (MvPolynomial.eval z (mkP 5 b₀)) +
          (sgn * d2) * Complex.sin (MvPolynomial.eval z (mkP k b₀)) - 2 := by
      ext z; simp only [g, hmkP]
    have hd1 : Differentiable ℂ (fun z ↦ d1 * Complex.cos (MvPolynomial.eval z (mkP 5 b₀))) :=
      (Complex.differentiable_cos.comp (MvPolynomial.differentiable_eval (mkP 5 b₀))).const_mul d1
    have hd2 : Differentiable ℂ
        (fun z ↦ (sgn * d2) * Complex.sin (MvPolynomial.eval z (mkP k b₀))) :=
      (Complex.differentiable_sin.comp
        (MvPolynomial.differentiable_eval (mkP k b₀))).const_mul (sgn * d2)
    have hg_diff : Differentiable ℂ g := by
      rw [hg_eq]; exact (hd1.add hd2).sub (differentiable_const 2)
    have hg_ord : IsFiniteSCVOrder g := by
      rw [hg_eq]
      have ho1 := (isFiniteSCVOrder_cos_mvPolynomial (mkP 5 b₀)).const_mul
        (Complex.differentiable_cos.comp (MvPolynomial.differentiable_eval (mkP 5 b₀))) d1
      have ho2 := (isFiniteSCVOrder_sin_mvPolynomial (mkP k b₀)).const_mul
        (Complex.differentiable_sin.comp (MvPolynomial.differentiable_eval (mkP k b₀))) (sgn * d2)
      exact (ho1.add hd1 hd2 ho2).sub (hd1.add hd2) (differentiable_const 2)
        (isFiniteSCVOrder_const 2)
    refine ⟨isTranscendentalEntire_of_scvOrder_ne_zero hg_diff ?_, hg_ord⟩
    let v : Fin 3 → ℂ := ![0, 0, -I]
    have hv : v ≠ 0 := fun h0 ↦ I_ne_zero (by simpa [v] using congr_fun h0 2)
    have hLp (t : ℝ) : L ((t : ℂ) • v) = -3 * I * (t : ℂ) ∧ p ((t : ℂ) • v) = -I * (t : ℂ) := by
      simp [L, p, v]; constructor <;> ring
    have harg5 (t : ℝ) :
        I * (L ((t : ℂ) • v) + p ((t : ℂ) • v) ^ 5 + b₀) = (t : ℂ) ^ 5 + 3 * (t : ℂ) + I * b₀ := by
      rw [(hLp t).1, (hLp t).2, mul_pow]
      have hI5 : (-I) ^ 5 = -I := by
        calc (-I) ^ 5 = -(I ^ 2) ^ 2 * I := by ring
          _ = -I := by rw [I_sq]; ring
      rw [hI5]
      calc I * (-3 * I * (t : ℂ) + -I * (t : ℂ) ^ 5 + b₀)
          = -(I ^ 2) * ((t : ℂ) ^ 5 + 3 * (t : ℂ)) + I * b₀ := by ring
        _ = (t : ℂ) ^ 5 + 3 * (t : ℂ) + I * b₀ := by rw [I_sq]; ring
    let A₀ : ℝ := ‖d1‖ / 2 * Real.exp (I * b₀).re
    have hA₀_pos : 0 < A₀ := mul_pos (div_pos (norm_pos_iff.mpr hd1_ne) two_pos) (Real.exp_pos _)
    let M₁ : ℝ := ‖d1‖ / 2 * Real.exp (-(I * b₀).re) + ‖sgn * d2‖ * Real.exp ‖b₀‖ + 2
    have hM₁_pos : 0 < M₁ := by
      have : 0 ≤ ‖d1‖ / 2 * Real.exp (-(I * b₀).re) + ‖sgn * d2‖ * Real.exp ‖b₀‖ := by positivity
      dsimp [M₁]; linarith
    let R₀ : ℝ := max 8 (Real.log (2 * M₁ / A₀) + 1)
    have hray : ∀ t : ℝ, R₀ ≤ t →
        (A₀ / 2) * Real.exp ((1 / 2 : ℝ) * t ^ (5 : ℝ)) ≤ ‖g ((t : ℂ) • v)‖ := by
      intro t ht
      have ht8 : 8 ≤ t := (le_max_left _ _).trans ht
      have ht1 : 1 ≤ t := by linarith
      have ht0 : 0 ≤ t := by linarith
      have hlog : Real.log (2 * M₁ / A₀) + 1 ≤ t := (le_max_right _ _).trans ht
      set θ₅ : ℂ := L ((t : ℂ) • v) + p ((t : ℂ) • v) ^ 5 + b₀
      set θk : ℂ := L ((t : ℂ) • v) + p ((t : ℂ) • v) ^ k + b₀
      have hsplit : g ((t : ℂ) • v) =
          (d1 / 2) * Complex.exp (I * θ₅) +
          ((d1 / 2) * Complex.exp (-I * θ₅) + sgn * d2 * Complex.sin θk - 2) := by
        dsimp only [g]; rw [Complex.cos, mul_comm θ₅ I, show -θ₅ * I = -I * θ₅ by ring]; ring
      have hnorm_lead : ‖(d1 / 2) * Complex.exp (I * θ₅)‖ = A₀ * Real.exp (t ^ 5 + 3 * t) := by
        rw [harg5 t, norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_exp]
        have hre : ((t : ℂ) ^ 5 + 3 * (t : ℂ) + I * b₀).re = t ^ 5 + 3 * t + (I * b₀).re := by
          simp [← Complex.ofReal_pow]
        rw [hre, Real.exp_add]; dsimp [A₀]; ring
      have hneg_exp : ‖(d1 / 2) * Complex.exp (-I * θ₅)‖ ≤
          ‖d1‖ / 2 * Real.exp (-(I * b₀).re) := by
        rw [show -I * θ₅ = -(I * θ₅) by ring, harg5 t, norm_mul, norm_div, Complex.norm_ofNat,
          Complex.norm_exp]
        have hre : (-((t : ℂ) ^ 5 + 3 * (t : ℂ) + I * b₀)).re =
            -(t ^ 5 + 3 * t) + -(I * b₀).re := by simp [← Complex.ofReal_pow]; ring
        rw [hre, Real.exp_add]
        have hle1 : Real.exp (-(t ^ 5 + 3 * t)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [pow_nonneg ht0 5])
        have hmul := mul_le_mul_of_nonneg_right hle1 (Real.exp_pos (-(I * b₀).re)).le
        rw [one_mul] at hmul
        exact mul_le_mul_of_nonneg_left hmul (by positivity)
      have hsin_le : ‖Complex.sin θk‖ ≤ Real.exp (3 * t + t ^ k + ‖b₀‖) := by
        have hsin_w : ‖Complex.sin θk‖ ≤ Real.exp ‖θk‖ := by
          rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
          have e1 : ‖Complex.exp (-θk * I)‖ ≤ Real.exp ‖θk‖ := by
            rw [Complex.norm_exp]
            exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans_eq (by simp))
          have e2 : ‖Complex.exp (θk * I)‖ ≤ Real.exp ‖θk‖ := by
            rw [Complex.norm_exp]
            exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans_eq (by simp))
          linarith [norm_sub_le (Complex.exp (-θk * I)) (Complex.exp (θk * I))]
        refine hsin_w.trans (Real.exp_le_exp.mpr ?_)
        have h1 : ‖-3 * I * (t : ℂ)‖ = 3 * t := by
          simp [Complex.norm_real, Real.norm_of_nonneg ht0]
        have h2 : ‖(-I * (t : ℂ)) ^ k‖ = t ^ k := by
          rw [norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_of_nonneg ht0]
        have hθk : θk = -3 * I * (t : ℂ) + (-I * (t : ℂ)) ^ k + b₀ := by
          dsimp only [θk]; rw [(hLp t).1, (hLp t).2]
        calc ‖θk‖ = ‖-3 * I * (t : ℂ) + (-I * (t : ℂ)) ^ k + b₀‖ := by rw [hθk]
          _ ≤ ‖-3 * I * (t : ℂ) + (-I * (t : ℂ)) ^ k‖ + ‖b₀‖ := norm_add_le _ _
          _ ≤ ‖-3 * I * (t : ℂ)‖ + ‖(-I * (t : ℂ)) ^ k‖ + ‖b₀‖ :=
              add_le_add_left (norm_add_le _ _) _
          _ = 3 * t + t ^ k + ‖b₀‖ := by rw [h1, h2]
      have ht4_le_t5 : 4 * t ^ 4 ≤ (1 / 2 : ℝ) * t ^ 5 := by
        have ht5 : t ^ 5 = t ^ 4 * t := by ring
        nlinarith [pow_nonneg ht0 4]
      have h3t_le : 3 * t + t ^ k ≤ (1 / 2 : ℝ) * t ^ 5 := by
        have htk : t ^ k ≤ t ^ 4 := pow_le_pow_right₀ ht1 (by omega)
        have h14 : t ≤ t ^ 4 := by
          calc t = t ^ 1 := (pow_one t).symm
            _ ≤ t ^ 4 := pow_le_pow_right₀ ht1 (by decide)
        linarith
      have hrem_le : ‖(d1 / 2) * Complex.exp (-I * θ₅) + sgn * d2 * Complex.sin θk - 2‖ ≤
          M₁ * Real.exp ((1 / 2 : ℝ) * t ^ 5) := by
        have h1e : 1 ≤ Real.exp ((1 / 2 : ℝ) * t ^ 5) := Real.one_le_exp (by positivity)
        have hsin_e : Real.exp (3 * t + t ^ k + ‖b₀‖) ≤
            Real.exp ‖b₀‖ * Real.exp ((1 / 2 : ℝ) * t ^ 5) := by
          rw [Real.exp_add, mul_comm]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h3t_le) (Real.exp_pos _).le
        calc ‖(d1 / 2) * Complex.exp (-I * θ₅) + sgn * d2 * Complex.sin θk - 2‖
            ≤ ‖(d1 / 2) * Complex.exp (-I * θ₅) + sgn * d2 * Complex.sin θk‖ + ‖(2 : ℂ)‖ :=
              norm_sub_le _ _
          _ ≤ ‖(d1 / 2) * Complex.exp (-I * θ₅)‖ + ‖sgn * d2‖ * ‖Complex.sin θk‖ + 2 := by
              rw [Complex.norm_ofNat, ← norm_mul]; exact add_le_add_left (norm_add_le _ _) 2
          _ ≤ ‖d1‖ / 2 * Real.exp (-(I * b₀).re) +
                ‖sgn * d2‖ * (Real.exp ‖b₀‖ * Real.exp ((1 / 2 : ℝ) * t ^ 5)) + 2 :=
              add_le_add (add_le_add hneg_exp
                (mul_le_mul_of_nonneg_left (hsin_le.trans hsin_e) (norm_nonneg _))) le_rfl
          _ ≤ (‖d1‖ / 2 * Real.exp (-(I * b₀).re)) * Real.exp ((1 / 2 : ℝ) * t ^ 5) +
                (‖sgn * d2‖ * Real.exp ‖b₀‖) * Real.exp ((1 / 2 : ℝ) * t ^ 5) +
                2 * Real.exp ((1 / 2 : ℝ) * t ^ 5) :=
              add_le_add (add_le_add (le_mul_of_one_le_right (by positivity) h1e)
                (by ring_nf; exact le_rfl)) (le_mul_of_one_le_right zero_le_two h1e)
          _ = M₁ * Real.exp ((1 / 2 : ℝ) * t ^ 5) := by dsimp [M₁]; ring
      have hdom : M₁ * Real.exp ((1 / 2 : ℝ) * t ^ 5) ≤ (A₀ / 2) * Real.exp (t ^ 5 + 3 * t) := by
        have hbig : 2 * M₁ / A₀ ≤ Real.exp ((1 / 2 : ℝ) * t ^ 5 + 3 * t) := by
          rw [← Real.exp_log (div_pos (mul_pos two_pos hM₁_pos) hA₀_pos)]
          exact Real.exp_le_exp.mpr (by nlinarith [pow_nonneg ht0 5])
        have hm := mul_le_mul_of_nonneg_left hbig
          (mul_pos (half_pos hA₀_pos) (Real.exp_pos ((1 / 2 : ℝ) * t ^ 5))).le
        have hrhs : (A₀ / 2) * Real.exp ((1 / 2 : ℝ) * t ^ 5) *
            Real.exp ((1 / 2 : ℝ) * t ^ 5 + 3 * t) = (A₀ / 2) * Real.exp (t ^ 5 + 3 * t) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        have hlhs : (A₀ / 2) * Real.exp ((1 / 2 : ℝ) * t ^ 5) * (2 * M₁ / A₀) =
            M₁ * Real.exp ((1 / 2 : ℝ) * t ^ 5) := by field_simp [hA₀_pos.ne']
        linarith
      have hrev := norm_sub_norm_le ((d1 / 2) * Complex.exp (I * θ₅))
        (-((d1 / 2) * Complex.exp (-I * θ₅) + sgn * d2 * Complex.sin θk - 2))
      rw [sub_neg_eq_add, ← hsplit, norm_neg, hnorm_lead] at hrev
      have hA_le : (A₀ / 2) * Real.exp ((1 / 2 : ℝ) * t ^ 5) ≤
          (A₀ / 2) * Real.exp (t ^ 5 + 3 * t) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [pow_nonneg ht0 5]))
          (half_pos hA₀_pos).le
      rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      linarith
    have hge := ofReal_le_scvOrder_of_ray_exp_lower_bound hg_diff (by norm_num : (0 : ℝ) ≤ 5) hv
      (half_pos hA₀_pos) (by norm_num : (0 : ℝ) < 1 / 2) hray
    intro h0; rw [h0] at hge
    exact ((ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 5)).trans_le hge).false
  have hf₁_fe : IsFiniteOrderTranscendentalEntire f₁ := by
    convert mkFOTE b₁ 2 (by decide) (-1) using 1; ext z; simp [f₁]; ring
  have hf₂_fe : IsFiniteOrderTranscendentalEntire f₂ := by
    convert mkFOTE b₂ 4 (by decide) 1 using 1; ext z; simp [f₂]
  exact example_3_1_no_solution.2.2.2.2.2 ⟨f₁, f₂, hf₁_fe, hf₂_fe, h1, h2⟩

/-- **Valid Order-5 Symmetric Difference-System Solution**: for the symmetric quadratic system
`(a, α, b, β, γ, C) = (3, -2, 3, -2, -2, 3)` (`ab = 9 ≠ 0`, `α^2 = 4 ≠ 0, 9`, `D = 5`,
`T₁ = T₂ = 2`, `Δ = -25 ≠ 0`) with shift `c = ![3, 1, -2] : Fin 3 → ℂ` and `c`-periodic degree-5
polynomial `(2 z₀ - 4 z₁ + z₂)^5`, there exists an explicit pair `(f₁, f₂)` of finite-order
transcendental entire functions solving the quadratic difference system with exact SCV growth order
`scvOrder f₁ = 5` and `scvOrder f₂ = 5`. -/
theorem example_3_1_order_five_companion :
    let c : Fin 3 → ℂ := ![3, 1, -2]
    ∃ f₁ f₂ : (Fin 3 → ℂ) → ℂ,
      IsFiniteOrderTranscendentalEntire f₁ ∧ IsFiniteOrderTranscendentalEntire f₂ ∧
      (∀ z, quadPoly 3 (-2) 3 (-2) (-2) 3 (f₁ z) (f₂ (z + c)) = 0) ∧
      (∀ z, quadPoly 3 (-2) 3 (-2) (-2) 3 (f₂ z) (f₁ (z + c)) = 0) ∧
      scvOrder f₁ = 5 ∧ scvOrder f₂ = 5 := by
  intro c
  have hab : (3 : ℂ) * 3 ≠ 0 := by norm_num
  have hΔ : companionDet 3 (-2) 3 (-2) (-2) 3 ≠ 0 := by rw [companionDet_def]; norm_num
  have hα0 : (-2 : ℂ) ^ 2 ≠ 0 := by norm_num
  have hαab : (-2 : ℂ) ^ 2 ≠ 3 * 3 := by norm_num
  have hsym : symEigenDiscr 3 (-2) 3 ≠ 0 := by rw [symEigenDiscr_def]; norm_num
  have hT : shiftT1 3 (-2) 3 (-2) (-2) = shiftT2 3 (-2) 3 (-2) (-2) := by
    rw [shiftT1_def, shiftT2_def]
  have hR12_ne : ratioR12 3 (-2) 3 (-2) (-2) 3 ≠ 0 := by
    simpa only [ratioR12Signed_one] using
      ratioR12Signed_ne_zero hab hΔ hα0 hαab hsym (by norm_num : (1 : ℂ) ^ 2 = 1)
  have hR_prod : ratioR11 3 (-2) 3 (-2) (-2) 3 * ratioR12 3 (-2) 3 (-2) (-2) 3 =
      ratioR13 3 (-2) 3 (-2) (-2) 3 :=
    (ratioR11_mul_ratioR12_eq_ratioR13_iff hab hΔ hα0 hαab hsym).mpr rfl
  let lam0 : ℂ := -I * Complex.log (ratioR12 3 (-2) 3 (-2) (-2) 3)
  have hexp_pos : Complex.exp (I * lam0) = ratioR12 3 (-2) 3 (-2) (-2) 3 := by
    have hI : I * lam0 = Complex.log (ratioR12 3 (-2) 3 (-2) (-2) 3) := by
      dsimp [lam0]; calc I * (-I * Complex.log _) = -(I ^ 2) * Complex.log _ := by ring
        _ = Complex.log _ := by rw [I_sq]; ring
    rw [hI, Complex.exp_log hR12_ne]
  let a_lin : Fin 3 → ℂ := ![0, lam0, 0]
  have hac : linearForm a_lin c = lam0 := by
    simp [linearForm_def, Fin.sum_univ_three, a_lin, c]
  let Ψ : MvPolynomial (Fin 3) ℂ :=
    (MvPolynomial.C 2 * MvPolynomial.X 0 - MvPolynomial.C 4 * MvPolynomial.X 1 +
      MvPolynomial.X 2) ^ 5
  have hper : IsShiftPeriodicPoly c Ψ := fun z ↦ by
    simp only [Ψ, c, map_pow, map_add, map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Pi.add_apply]
    change (2 * (z 0 + ![3, 1, -2] 0) - 4 * (z 1 + ![3, 1, -2] 1) + (z 2 + ![3, 1, -2] 2)) ^ 5 =
      (2 * z 0 - 4 * z 1 + z 2) ^ 5
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hΨ_hom : Ψ.IsHomogeneous 5 := by
    have h1 : (MvPolynomial.C (2 : ℂ) * MvPolynomial.X (0 : Fin 3) -
        MvPolynomial.C 4 * MvPolynomial.X 1 + MvPolynomial.X 2).IsHomogeneous 1 :=
      ((MvPolynomial.isHomogeneous_C_mul_X 2 0).sub
        (MvPolynomial.isHomogeneous_C_mul_X 4 1)).add (MvPolynomial.isHomogeneous_X ℂ 2)
    simpa only [one_mul] using h1.pow 5
  have hΨ_ne0 : Ψ ≠ 0 := fun h0 ↦ by
    have hv := congr_arg (MvPolynomial.eval (![0, 0, 1] : Fin 3 → ℂ)) h0
    simp [Ψ] at hv
  have hL_hom : (∑ r : Fin 3, MvPolynomial.C (a_lin r) * MvPolynomial.X r).IsHomogeneous 1 :=
    MvPolynomial.IsHomogeneous.sum Finset.univ _ 1 fun r _ ↦ MvPolynomial.isHomogeneous_C_mul_X _ _
  have hnc : ¬ ∃ w : ℂ,
      (∑ r : Fin 3, MvPolynomial.C (a_lin r) * MvPolynomial.X r) + Ψ = MvPolynomial.C w := by
    rintro ⟨w, hw⟩
    have hcomp := congr_arg (MvPolynomial.homogeneousComponent 5) hw
    rw [map_add, MvPolynomial.homogeneousComponent_of_mem hL_hom,
      MvPolynomial.homogeneousComponent_of_mem hΨ_hom,
      homogeneousComponent_C_of_pos (by decide : 0 < 5)] at hcomp
    rw [ite_eq_right (by decide : (5 : ℕ) ≠ 1), zero_add,
      ite_eq_left (rfl : (5 : ℕ) = 5)] at hcomp
    exact hΨ_ne0 hcomp
  have h12_eq : ratioR12 3 (-2) 3 (-2) (-2) 3 *
      Complex.exp (I * (-linearForm a_lin c - 0 + 0)) = 1 := by
    rw [sub_zero, add_zero, hac, mul_neg, Complex.exp_neg, hexp_pos, mul_inv_cancel₀ hR12_ne]
  have h11_eq : ratioR11 3 (-2) 3 (-2) (-2) 3 *
      Complex.exp (I * (linearForm a_lin c + 0 - 0)) = ratioR13 3 (-2) 3 (-2) (-2) 3 := by
    rw [add_zero, sub_zero, hac, hexp_pos, hR_prod]
  have hsol := difference_system_of_branch_one hab hΔ hα0 hαab hsym hT hper hnc
    h12_eq (by simpa only [sub_zero, add_zero] using h12_eq)
    h11_eq (by simpa only [sub_zero, add_zero] using h11_eq)
  let P : MvPolynomial (Fin 3) ℂ :=
    (∑ r : Fin 3, MvPolynomial.C (a_lin r) * MvPolynomial.X r) + Ψ
  have hP_deg : P.totalDegree ≤ 5 :=
    (MvPolynomial.totalDegree_add _ _).trans
      (max_le (hL_hom.totalDegree_le.trans (by decide)) hΨ_hom.totalDegree_le)
  let D₁₁ := coeffD11 3 (-2) 3 (-2) (-2) 3
  let D₁₂ := coeffD12 3 (-2) 3 (-2) (-2) 3
  let T₁ := shiftT1 3 (-2) 3 (-2) (-2)
  let f : (Fin 3 → ℂ) → ℂ := fun z ↦
    D₁₁ * Complex.cos (linearForm a_lin z + MvPolynomial.eval z Ψ + 0) -
      D₁₂ * Complex.sin (linearForm a_lin z + MvPolynomial.eval z Ψ + 0) + T₁
  have hupper : HasSCVOrderLE f 5 := by
    rw [hasSCVOrderLE_iff_forall_exp_norm_bound hsol.1.1.1 (by norm_num : (0 : ℝ) ≤ 5)]
    intro σ' hσ'
    obtain ⟨C₁, _, hb₁⟩ := (hasSCVOrderLE_iff_forall_exp_norm_bound
      (Complex.differentiable_cos.comp (MvPolynomial.differentiable_eval P))
      (by norm_num : (0 : ℝ) ≤ 5)).mp
      ((hasSCVOrderLE_cos_mvPolynomial P).mono (Nat.cast_le.mpr hP_deg)) σ' hσ'
    obtain ⟨C₂, _, hb₂⟩ := (hasSCVOrderLE_iff_forall_exp_norm_bound
      (Complex.differentiable_sin.comp (MvPolynomial.differentiable_eval P))
      (by norm_num : (0 : ℝ) ≤ 5)).mp
      ((hasSCVOrderLE_sin_mvPolynomial P).mono (Nat.cast_le.mpr hP_deg)) σ' hσ'
    let C₀ : ℝ := ‖D₁₁‖ * C₁ + ‖D₁₂‖ * C₂ + ‖T₁‖ + 1
    refine ⟨C₀, by dsimp [C₀]; positivity, fun z ↦ ?_⟩
    have hPe : MvPolynomial.eval z P = linearForm a_lin z + MvPolynomial.eval z Ψ + 0 := by
      dsimp [P]; rw [map_add, linearPoly_eval_ex, add_zero]
    have h1e : 1 ≤ Real.exp (‖z‖ ^ σ') := Real.one_le_exp (Real.rpow_nonneg (norm_nonneg z) σ')
    have hf_z : f z = D₁₁ * Complex.cos (MvPolynomial.eval z P) -
        D₁₂ * Complex.sin (MvPolynomial.eval z P) + T₁ := by simp only [f, hPe]
    change ‖f z‖ ≤ C₀ * Real.exp (‖z‖ ^ σ')
    rw [hf_z]
    calc ‖D₁₁ * Complex.cos (MvPolynomial.eval z P) -
            D₁₂ * Complex.sin (MvPolynomial.eval z P) + T₁‖
        ≤ ‖D₁₁‖ * ‖Complex.cos (MvPolynomial.eval z P)‖ +
            ‖D₁₂‖ * ‖Complex.sin (MvPolynomial.eval z P)‖ + ‖T₁‖ := by
          rw [← norm_mul, ← norm_mul]
          exact (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
      _ ≤ ‖D₁₁‖ * (C₁ * Real.exp (‖z‖ ^ σ')) + ‖D₁₂‖ * (C₂ * Real.exp (‖z‖ ^ σ')) +
            ‖T₁‖ * Real.exp (‖z‖ ^ σ') :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hb₁ z) (norm_nonneg D₁₁))
            (mul_le_mul_of_nonneg_left (hb₂ z) (norm_nonneg D₁₂)))
            (le_mul_of_one_le_right (norm_nonneg T₁) h1e)
      _ ≤ C₀ * Real.exp (‖z‖ ^ σ') := by
          have : ‖D₁₁‖ * (C₁ * Real.exp (‖z‖ ^ σ')) + ‖D₁₂‖ * (C₂ * Real.exp (‖z‖ ^ σ')) +
              ‖T₁‖ * Real.exp (‖z‖ ^ σ') =
              (‖D₁₁‖ * C₁ + ‖D₁₂‖ * C₂ + ‖T₁‖) * Real.exp (‖z‖ ^ σ') := by ring
          rw [this]; exact mul_le_mul_of_nonneg_right (by dsimp [C₀]; linarith) (Real.exp_pos _).le
  have hord_eq : scvOrder f = 5 := by
    let v : Fin 3 → ℂ := ![0, 0, -I]
    have hv : v ≠ 0 := fun h0 ↦ I_ne_zero (by simpa [v] using congr_fun h0 2)
    let α₁ : ℂ := (D₁₁ + I * D₁₂) / 2; let α₂ : ℂ := (D₁₁ - I * D₁₂) / 2
    have hα₁_ne : α₁ ≠ 0 := fun h0 ↦ by
      have hDm := I_mul_coeffD11Signed_sub_ne_zero hab hΔ hα0 hαab hsym
        (by norm_num : (1 : ℂ) ^ 2 = 1)
      have h1 : D₁₁ + I * D₁₂ = 0 := by dsimp [α₁] at h0; linear_combination 2 * h0
      exact hDm (by simpa only [coeffD11Signed_one, coeffD12Signed_one] using
        (by linear_combination I * h1 - D₁₂ * I_sq : I * D₁₁ - D₁₂ = 0))
    have hP_ray (t : ℝ) :
        linearForm a_lin ((t : ℂ) • v) + MvPolynomial.eval ((t : ℂ) • v) Ψ + 0 =
          -I * (t : ℂ) ^ 5 := by
      have hI5 : (-I) ^ 5 = -I := by
        calc (-I) ^ 5 = -(I ^ 2) ^ 2 * I := by ring
          _ = -I := by rw [I_sq]; ring
      simp only [linearForm_def, Fin.sum_univ_three, a_lin, v, Ψ, map_pow, map_add, map_sub,
        map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, zero_mul, add_zero,
        sub_zero, zero_add]
      rw [mul_comm (t : ℂ) (-I), mul_pow, hI5]
    have hf_ray (t : ℝ) : f ((t : ℂ) • v) =
        α₁ * Complex.exp ((t : ℂ) ^ 5) + (α₂ * Complex.exp (-((t : ℂ) ^ 5)) + T₁) := by
      have h1 : f ((t : ℂ) • v) =
          D₁₁ * Complex.cos (-I * (t : ℂ) ^ 5) - D₁₂ * Complex.sin (-I * (t : ℂ) ^ 5) + T₁ := by
        dsimp only [f]; rw [hP_ray t]
      rw [h1, Complex.cos, Complex.sin]
      have ha : (-I * (t : ℂ) ^ 5) * I = (t : ℂ) ^ 5 := by
        calc (-I * (t : ℂ) ^ 5) * I = -(I ^ 2) * (t : ℂ) ^ 5 := by ring
          _ = (t : ℂ) ^ 5 := by rw [I_sq]; ring
      have hb' : -(-I * (t : ℂ) ^ 5) * I = -(t : ℂ) ^ 5 := by
        calc -(-I * (t : ℂ) ^ 5) * I = (I ^ 2) * (t : ℂ) ^ 5 := by ring
          _ = -(t : ℂ) ^ 5 := by rw [I_sq]; ring
      rw [ha, hb']; dsimp [α₁, α₂]; ring
    let M : ℝ := ‖α₂‖ + ‖T₁‖ + 1
    have hM_pos : 0 < M := by dsimp [M]; positivity
    have hα₁_pos : 0 < ‖α₁‖ := norm_pos_iff.mpr hα₁_ne
    refine scvOrder_eq_natCast_of_hasSCVOrderLE_of_ray_lower_bound hsol.1.1.1 hupper hv
      (half_pos hα₁_pos) zero_lt_one (R₀ := max 1 (Real.log (2 * M / ‖α₁‖) + 1)) fun t ht ↦ ?_
    have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
    have ht0 : 0 ≤ t := zero_le_one.trans ht1
    have hlog : Real.log (2 * M / ‖α₁‖) + 1 ≤ t := (le_max_right _ _).trans ht
    have hnorm_pos : ‖α₁ * Complex.exp ((t : ℂ) ^ 5)‖ = ‖α₁‖ * Real.exp (t ^ 5) := by
      rw [norm_mul, Complex.norm_exp, ← Complex.ofReal_pow, Complex.ofReal_re]
    have hnorm_rem : ‖α₂ * Complex.exp (-((t : ℂ) ^ 5)) + T₁‖ ≤ M := by
      have hle1 : Real.exp (-(t ^ 5)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [pow_nonneg ht0 5])
      calc ‖α₂ * Complex.exp (-((t : ℂ) ^ 5)) + T₁‖
          ≤ ‖α₂ * Complex.exp (-((t : ℂ) ^ 5))‖ + ‖T₁‖ := norm_add_le _ _
        _ = ‖α₂‖ * Real.exp (-(t ^ 5)) + ‖T₁‖ := by
            rw [norm_mul, Complex.norm_exp, ← Complex.ofReal_pow, ← Complex.ofReal_neg,
              Complex.ofReal_re]
        _ ≤ ‖α₂‖ * 1 + ‖T₁‖ := add_le_add_left (mul_le_mul_of_nonneg_left hle1 (norm_nonneg α₂)) _
        _ ≤ M := by dsimp [M]; linarith
    have hdom : M ≤ (‖α₁‖ / 2) * Real.exp (t ^ 5) := by
      have hbig : 2 * M / ‖α₁‖ ≤ Real.exp (t ^ 5) := by
        rw [← Real.exp_log (div_pos (mul_pos two_pos hM_pos) hα₁_pos)]
        exact Real.exp_le_exp.mpr (by
          have : t ≤ t ^ 5 := by calc t = t ^ 1 := (pow_one t).symm
            _ ≤ t ^ 5 := pow_le_pow_right₀ ht1 (by decide)
          linarith)
      have hm := mul_le_mul_of_nonneg_left hbig (half_pos hα₁_pos).le
      have hlhs : (‖α₁‖ / 2) * (2 * M / ‖α₁‖) = M := by field_simp [hα₁_pos.ne']
      linarith
    have hrev := norm_sub_norm_le (α₁ * Complex.exp ((t : ℂ) ^ 5))
      (-(α₂ * Complex.exp (-((t : ℂ) ^ 5)) + T₁))
    rw [sub_neg_eq_add, ← hf_ray t, norm_neg, hnorm_pos] at hrev
    rw [Real.rpow_natCast, one_mul]; linarith
  exact ⟨f, f, hsol.1, hsol.2.1, hsol.2.2.1, hsol.2.2.2, hord_eq, hord_eq⟩

end Papers.arxiv_2404_11102
