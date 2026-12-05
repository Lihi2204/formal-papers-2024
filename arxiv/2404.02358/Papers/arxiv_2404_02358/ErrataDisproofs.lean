module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elija Perrier, Christopher S. Jackson,
   "Solving the $KP$ problem with the Global Cartan Decomposition", arXiv:2404.02358 (v1),
   https://arxiv.org/abs/2404.02358v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02358.SU2Control
public import Papers.arxiv_2404_02358.SU3Control

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Normed.Algebra.Basic

/-!
# Disproofs of Statement Discrepancies in `arXiv:2404.02358v1`

This module provides `0`-`sorry`, standard-Lean-axioms counterexamples and disproofs for the
literal statement discrepancies in `arXiv:2404.02358v1` (`main.tex`),
organized across the five groups documented in `README.md#formalization-notes`:

1. **Non-abelian commutant holonomy (`L362`, `L380`, `L1167`, `L1720–L1728`, `L1740`)**:
   explicit $SU(3)$ witness `(Θ, Φ)` with `I • Θ ∈ su3P_mat`, `Φ ∈ su3K_mat`, `exp Φ = 1`,
   `Commute (exp Φ) (exp (I • Θ))`, and `exp (-(adCos Θ Φ)) * exp Φ = 1`, while
   `exp (Φ - adCos Θ Φ) ≠ 1` and `exp (-(Φ - adCos Θ Φ)) ≠ 1`.
2. **Table 1 commutator sign flips (`L789`, `L797`)**: sign errors in `[-iλ₅, -iλ₇]` and
   `[-iλ₇, -iλ₅]`.
3. **$SU(3)$ basis, signs, $\mathrm{ad}_\Theta^2$, and commutant (`L822`, `L842`, `L850`, `L1162`,
   `L1222`, `L1231`)**: missing factor $i$ in $\mathrm{ad}_\Theta^2(-i H_{\mathrm{III}}^\perp)$,
   sign flips in $H_{\mathrm{III}}^{\perp''}$ and $H_{\mathrm{III}}''$, non-eigenvector claim for
   $\cos(\mathrm{ad}_\Theta)(-i H_{\mathrm{III}}^{\perp''})$, explicit failure of arbitrary
   unit-vector $2\pi k$-quantized elements to lie in the commutant $M$, and root brackets.
4. **D'Alessandro--Albertini signs (`L1290`, `L1429`)**: sign of the Hadamard exponential and
   generator/sign in $e^{At} P e^{-At}$.
5. **General, $SU(2)$, and Appendix discrepancies (`L284`, `L307`, `L433`, `L571`, `L629`,
   `L649`, `L1745`, `L1780`)**: Jurdjevic product order/ODE, $KAK$ conjugation exponent sign,
   missing factor $i$ in $\sinh(\mathrm{ad}_{i\Theta})$, variational derivative sum, missing `1 -`
   in $\sin^2\theta$, half-angle typo in $SU(2)$ Hamiltonian, missing $T^{-1}$ in the optimal
   Hamiltonian, and `Θ ∈ k` vs `Θ ∈ p`.

## Main declarations

* `Papers.arxiv_2404_02358.errata_nonabelian_commutant_holonomy`
* `Papers.arxiv_2404_02358.errata_table1_lam5_lam7`, `errata_table1_lam7_lam5`
* `Papers.arxiv_2404_02358.errata_L822_ad_sq_missing_I`, `errata_L842_HIIIPerpPP_diag`,
  `errata_L850_HIIIPP_diag`, `errata_L1162_cos_ad_HIIIPerpPP`,
  `errata_L1222_commutant_membership`, `errata_L1231_commutator_lam5_lam4_lam3`
* `Papers.arxiv_2404_02358.errata_L1290_hadamard_exp_sign`,
  `errata_L1429_hamiltonian_sin_term`
* `Papers.arxiv_2404_02358.errata_L284_jurdjevic_ode`, `errata_L307_kak_conj_sign`,
  `errata_L433_adSinh_missing_I`, `errata_L571_dS_sum_nonzero`, `errata_L629_sin_sq_identity`,
  `errata_L649_hamiltonian_half_angle`, `errata_L1745_hamiltonian_missing_T_inv`,
  `errata_L1780_theta_in_k`

## Source correspondence

Disproves the literal false claims logged in `README.md#formalization-notes` for
`arXiv:2404.02358v1` (`main.tex`).

## Formalization Notes

Every declaration in this module is a formal counterexample or disproof of a literal discrepancy
in `main.tex`; see `README.md#formalization-notes`.
-/

public section

open Complex NormedSpace Topology
open scoped Matrix BigOperators Matrix.Norms.L2Operator

namespace Papers.arxiv_2404_02358

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma fin3_cases {P : Fin 3 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i : Fin 3, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2

private lemma rsmul_mat3 (r : ℝ) (A : Matrix (Fin 3) (Fin 3) ℂ) : r • A = (r : ℂ) • A := by
  ext i j; simp [Complex.real_smul]

private lemma rsmul_mat2 (r : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) : r • A = (r : ℂ) • A := by
  ext i j; simp [Complex.real_smul]

private lemma sqrt2_sq_C : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  norm_cast; exact Real.sq_sqrt (by norm_num)

private lemma sqrt3_sq_C : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
  norm_cast; exact Real.sq_sqrt (by norm_num)

private lemma sqrt105_sq_C : ((Real.sqrt 105 : ℝ) : ℂ) ^ 2 = 105 := by
  norm_cast; exact Real.sq_sqrt (by norm_num)

private lemma sqrt3_ne_zero_C : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (by positivity)

private noncomputable def proj01 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![1, 1, 0]
private noncomputable def proj2 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![0, 0, 1]

private lemma proj01_cube : proj01 ^ 3 = proj01 := by
  ext i j; induction i using fin3_cases <;> induction j using fin3_cases <;>
    simp [proj01, pow_succ, Matrix.mul_apply, Fin.sum_univ_three]

private lemma proj2_cube : proj2 ^ 3 = proj2 := by
  ext i j; induction i using fin3_cases <;> induction j using fin3_cases <;>
    simp [proj2, pow_succ, Matrix.mul_apply, Fin.sum_univ_three]

private lemma proj01_mul_proj2 : proj01 * proj2 = 0 := by
  ext i j; induction i using fin3_cases <;> induction j using fin3_cases <;>
    simp [proj01, proj2, Matrix.mul_apply, Fin.sum_univ_three]

private lemma proj2_mul_proj01 : proj2 * proj01 = 0 := by
  ext i j; induction i using fin3_cases <;> induction j using fin3_cases <;>
    simp [proj01, proj2, Matrix.mul_apply, Fin.sum_univ_three]

/-! ### 1. Non-Abelian Commutant Holonomy (L362, L380, L1167, L1720–L1728, L1740) -/

section NonAbelianHolonomy

private noncomputable def holWitnessM : Matrix (Fin 3) (Fin 3) ℂ :=
  (2 * Real.sqrt 2 : ℂ) • su3Lam 0 + (2 : ℂ) • su3HIIIPerp

private noncomputable def holWitnessA : Matrix (Fin 3) (Fin 3) ℂ :=
  (3 : ℂ)⁻¹ • (holWitnessM - 1)

private lemma holWitnessA_sq : holWitnessA ^ 2 = 1 := by
  ext i j
  induction i using fin3_cases <;> induction j using fin3_cases <;>
    simp only [holWitnessA, holWitnessM, Fin.isValue, su3HIIIPerp_eq_diagonal,
      Nat.succ_eq_add_one, Nat.reduceAdd, pow_two, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.sub_apply, Matrix.add_apply, su3Lam_apply, ↓reduceIte, true_and, zero_ne_one,
      false_and, or_false, smul_eq_mul, mul_ite, mul_one, mul_zero, and_false, and_true,
      false_or, Fin.sum_univ_three, Matrix.diagonal_apply_eq, Matrix.cons_val_zero, zero_add,
      Matrix.one_apply_eq, ne_eq, not_false_eq_true, Matrix.diagonal_apply_ne, add_zero,
      Matrix.one_apply_ne, sub_zero, one_ne_zero, Fin.reduceEq, sub_self] <;>
    (ring_nf; try rw [sqrt2_sq_C]) <;> norm_num

private lemma holWitnessA_cube : holWitnessA ^ 3 = holWitnessA := by
  rw [pow_succ, holWitnessA_sq, one_mul]

private noncomputable def holB : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j : Fin 3 ↦
    if i = 0 ∧ j = 0 then ((Real.sqrt 3 : ℝ) : ℂ)⁻¹
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then
      ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹
    else if i = 1 ∧ j = 1 then -((Real.sqrt 3 : ℝ) : ℂ)⁻¹
    else 0

private lemma holB_sq : holB ^ 2 = proj01 := by
  ext i j
  induction i using fin3_cases <;> induction j using fin3_cases <;>
    simp [holB, proj01, pow_two, Matrix.mul_apply, Fin.sum_univ_three]
  · field_simp [sqrt3_ne_zero_C]; rw [sqrt2_sq_C, sqrt3_sq_C]; norm_num
  · ring
  · ring
  · field_simp [sqrt3_ne_zero_C]; rw [sqrt2_sq_C, sqrt3_sq_C]; norm_num

private lemma proj01_mul_holB : proj01 * holB = holB := by
  ext i j; induction i using fin3_cases <;> induction j using fin3_cases <;>
    simp [proj01, holB, Matrix.mul_apply, Fin.sum_univ_three]

private lemma holB_mul_proj01 : holB * proj01 = holB := by
  ext i j; induction i using fin3_cases <;> induction j using fin3_cases <;>
    simp [proj01, holB, Matrix.mul_apply, Fin.sum_univ_three]

private lemma holB_cube : holB ^ 3 = holB := by
  rw [pow_succ, holB_sq, proj01_mul_holB]

private lemma holB_mul_proj2 : holB * proj2 = 0 := by
  ext i j; induction i using fin3_cases <;> induction j using fin3_cases <;>
    simp [holB, proj2, Matrix.mul_apply, Fin.sum_univ_three]

private lemma proj2_mul_holB : proj2 * holB = 0 := by
  ext i j; induction i using fin3_cases <;> induction j using fin3_cases <;>
    simp [holB, proj2, Matrix.mul_apply, Fin.sum_univ_three]

private lemma hol_diff_exp_pm (s : ℝ) (hs : s = 1 ∨ s = -1) :
    let Δ := (-I) • ((2 * Real.sqrt 2 * Real.pi : ℂ) • su3Lam 0 +
      (2 * Real.pi : ℂ) • su3HIIIPerp) - (2 * Real.pi : ℝ) • (I • su3HIIIPerp)
    exp (s • Δ) = 1 + ((Real.cos (2 * Real.sqrt 3 * Real.pi) : ℂ) - 1) • proj01 +
      (s : ℂ) • ((-(I * (Real.sin (2 * Real.sqrt 3 * Real.pi) : ℂ))) • holB) := by
  let _ : NormedAlgebra ℚ (Matrix (Fin 3) (Fin 3) ℂ) := TauCeti.normedAlgebraRatOfReal
  intro Δ
  have hΔ : Δ = (-2 * Real.pi) • (I • proj01) +
      (-2 * Real.sqrt 3 * Real.pi) • (I • holB) + (4 * Real.pi) • (I • proj2) := by
    dsimp only [Δ]
    ext i j
    induction i using fin3_cases <;> induction j using fin3_cases <;>
      simp [su3HIIIPerp_eq_diagonal, proj01, proj2, holB, Complex.real_smul] <;>
      field_simp [sqrt3_ne_zero_C] <;> ring
  have hc0B : Commute proj01 holB := proj01_mul_holB.trans holB_mul_proj01.symm
  have hc02 : Commute proj01 proj2 := proj01_mul_proj2.trans proj2_mul_proj01.symm
  have hcB2 : Commute holB proj2 := holB_mul_proj2.trans proj2_mul_holB.symm
  have hs0B : Commute ((s * (-2 * Real.pi)) • (I • proj01))
      ((s * (-2 * Real.sqrt 3 * Real.pi)) • (I • holB)) :=
    ((hc0B.smul_left I).smul_right I).smul_left _ |>.smul_right _
  have hs0B2 : Commute ((s * (-2 * Real.pi)) • (I • proj01) +
        (s * (-2 * Real.sqrt 3 * Real.pi)) • (I • holB))
      ((s * (4 * Real.pi)) • (I • proj2)) :=
    (((hc02.smul_left I).smul_right I).smul_left _ |>.smul_right _).add_left
      (((hcB2.smul_left I).smul_right I).smul_left _ |>.smul_right _)
  have hsplit : s • Δ = (s * (-2 * Real.pi)) • (I • proj01) +
      (s * (-2 * Real.sqrt 3 * Real.pi)) • (I • holB) +
      (s * (4 * Real.pi)) • (I • proj2) := by
    rw [hΔ, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
  rw [hsplit, exp_add_of_commute hs0B2, exp_add_of_commute hs0B]
  have hE0 : exp ((s * (-2 * Real.pi)) • (I • proj01)) = 1 := by
    rw [exp_smul_I_of_cube_eq_self proj01_cube]
    rcases hs with rfl | rfl <;>
      simp [show (-2 * Real.pi : ℝ) = -(2 * Real.pi) by ring, Real.cos_two_pi, Real.sin_two_pi]
  have hE2 : exp ((s * (4 * Real.pi)) • (I • proj2)) = 1 := by
    rw [exp_smul_I_of_cube_eq_self proj2_cube]
    have hc4 : Real.cos (4 * Real.pi) = 1 := by
      rw [show (4 * Real.pi : ℝ) = ((2 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_int_mul_two_pi]
    have hs4 : Real.sin (4 * Real.pi) = 0 := by
      rw [show (4 * Real.pi : ℝ) = ((4 : ℤ) : ℝ) * Real.pi by push_cast; ring,
        Real.sin_int_mul_pi]
    rcases hs with rfl | rfl <;> simp [hc4, hs4]
  have hEB : exp ((s * (-2 * Real.sqrt 3 * Real.pi)) • (I • holB)) =
      1 + ((Real.cos (2 * Real.sqrt 3 * Real.pi) : ℂ) - 1) • proj01 +
        (s : ℂ) • ((-(I * (Real.sin (2 * Real.sqrt 3 * Real.pi) : ℂ))) • holB) := by
    rw [exp_smul_I_of_cube_eq_self holB_cube, holB_sq]
    rcases hs with rfl | rfl
    · simp
    · simp [neg_smul, smul_neg]
  rw [hE0, one_mul, hE2, mul_one, hEB]

/-- **Refutation of the non-abelian commutant holonomy collapse (`L362`, `L380`, `L1167`,
`L1720–L1728`, `L1740`)**: with `Θ = (π / 2) • λ₅` (`I • Θ ∈ su3P_mat`) and
`Φ = -i (2√2 π λ₁ + 2π H_III^⊥) ∈ su3K_mat`, we have `exp Φ = 1`, `Commute (exp Φ) (exp (I • Θ))`,
and `constThetaKAKTraj 1 Θ Φ 1 * exp (-(I • Θ)) = exp (-(adCos Θ Φ)) * exp Φ = 1`, whereas
`exp (Φ - adCos Θ Φ) ≠ 1` and `exp (-(Φ - adCos Θ Φ)) ≠ 1` because `[adCos Θ Φ, Φ] ≠ 0`. -/
theorem errata_nonabelian_commutant_holonomy :
    let Θ : Matrix (Fin 3) (Fin 3) ℂ := ((Real.pi / 2 : ℝ) : ℂ) • su3Lam 4
    let Φ : Matrix (Fin 3) (Fin 3) ℂ :=
      (-I) • ((2 * Real.sqrt 2 * Real.pi : ℂ) • su3Lam 0 + (2 * Real.pi : ℂ) • su3HIIIPerp)
    I • Θ ∈ su3P_mat ∧ Φ ∈ su3K_mat ∧
    exp Φ = 1 ∧ Commute (exp Φ) (exp (I • Θ)) ∧
    adCos Θ Φ = (2 * Real.pi : ℝ) • (I • su3HIIIPerp) ∧
    exp (-(adCos Θ Φ)) * exp Φ = 1 ∧
    constThetaKAKTraj 1 Θ Φ 1 * exp (-(I • Θ)) = 1 ∧
    exp (Φ - adCos Θ Φ) ≠ 1 ∧ exp (-(Φ - adCos Θ Φ)) ≠ 1 ∧
    constThetaKAKTraj 1 Θ Φ 1 * exp (-(I • Θ)) ≠ exp (Φ - adCos Θ Φ) ∧
    constThetaKAKTraj 1 Θ Φ 1 * exp (-(I • Θ)) ≠ exp (-(Φ - adCos Θ Φ)) := by
  let _ : NormedAlgebra ℚ (Matrix (Fin 3) (Fin 3) ℂ) := TauCeti.normedAlgebraRatOfReal
  intro Θ Φ
  have hΘ : I • Θ ∈ su3P_mat := by
    rw [show I • Θ = (Real.pi / 2 : ℝ) • (I • su3Lam 4) by
      dsimp only [Θ]; rw [rsmul_mat3, smul_comm]]
    exact su3P_mat.smul_mem _ (I_smul_su3Lam_mem_su3P (Or.inr (Or.inl rfl)))
  have hΦ_eq : Φ = (-(2 * Real.sqrt 2 * Real.pi)) • (I • su3Lam 0) +
      (-(2 * Real.pi)) • (I • su3HIIIPerp) := by
    dsimp only [Φ]
    rw [smul_add, smul_smul, smul_smul, rsmul_mat3, rsmul_mat3, smul_smul, smul_smul]
    congr 1 <;> congr 1 <;> push_cast <;> ring
  have hΦ : Φ ∈ su3K_mat := by
    rw [hΦ_eq]
    exact su3K_mat.add_mem (su3K_mat.smul_mem _ (I_smul_su3Lam_mem_su3K (Or.inl rfl)))
      (su3K_mat.smul_mem _ I_smul_su3HIIIPerp_mem_su3K)
  have hexpΦ : exp Φ = 1 := by
    have hsplit : Φ = (-Real.pi) • (I • (1 : Matrix (Fin 3) (Fin 3) ℂ)) +
        (-3 * Real.pi) • (I • holWitnessA) := by
      dsimp only [Φ, holWitnessA, holWitnessM]
      simp only [rsmul_mat3, smul_sub, smul_add, smul_smul]
      push_cast; module
    have hcomm1A : Commute ((-Real.pi) • (I • (1 : Matrix (Fin 3) (Fin 3) ℂ)))
        ((-3 * Real.pi) • (I • holWitnessA)) :=
      (((Commute.one_left holWitnessA).smul_left I).smul_right I).smul_left _ |>.smul_right _
    rw [hsplit, exp_add_of_commute hcomm1A]
    have hE1 : exp ((-Real.pi) • (I • (1 : Matrix (Fin 3) (Fin 3) ℂ))) = -1 := by
      rw [exp_smul_I_of_cube_eq_self (one_pow 3), Real.cos_neg, Real.sin_neg,
        Real.cos_pi, Real.sin_pi]
      simp only [one_pow]; push_cast; module
    have hEA : exp ((-3 * Real.pi) • (I • holWitnessA)) = -1 := by
      rw [exp_smul_I_of_cube_eq_self holWitnessA_cube, holWitnessA_sq,
        show (-3 * Real.pi : ℝ) = -(Real.pi + 2 * Real.pi) by ring, Real.cos_neg, Real.sin_neg,
        Real.cos_add_two_pi, Real.sin_add_two_pi, Real.cos_pi, Real.sin_pi]
      push_cast; module
    rw [hE1, hEA, neg_mul_neg, one_mul]
  have hcomm : Commute (exp Φ) (exp (I • Θ)) := hexpΦ ▸ Commute.one_left _
  have hadCos : adCos Θ Φ = (2 * Real.pi : ℝ) • (I • su3HIIIPerp) := by
    rw [hΦ_eq, map_add]
    have h0 : adCos Θ ((-(2 * Real.sqrt 2 * Real.pi)) • (I • su3Lam 0)) = 0 := by
      dsimp only [Θ]
      rw [rsmul_mat3, map_smul, su3_adCos_lam0, Real.cos_pi_div_two, zero_smul, smul_zero]
    have h1 : adCos Θ ((-(2 * Real.pi)) • (I • su3HIIIPerp)) =
        (2 * Real.pi : ℝ) • (I • su3HIIIPerp) := by
      dsimp only [Θ]
      rw [rsmul_mat3, map_smul, su3_adCos_HIIIPerp, show 2 * (Real.pi / 2) = Real.pi by ring,
        Real.cos_pi, rsmul_mat3, smul_smul, rsmul_mat3]
      congr 1; push_cast; ring
    rw [h0, h1, zero_add]
  have hhol_prod : exp (-(adCos Θ Φ)) * exp Φ = 1 := by
    rw [hadCos, hexpΦ, mul_one, ← neg_smul,
      show -(2 * Real.pi) = -2 * Real.pi by ring, exp_two_pi_smul_I_su3HIIIPerp.2]
  have htraj : constThetaKAKTraj 1 Θ Φ 1 * exp (-(I • Θ)) = 1 := by
    rw [(constThetaTraj_commutant_holonomy one_ne_zero hcomm).1, hhol_prod]
  have hcos_ne : Real.cos (2 * Real.sqrt 3 * Real.pi) ≠ 1 := by
    intro hc
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp hc
    have h3lt : (3 : ℝ) < 2 * Real.sqrt 3 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
    have hlt4 : 2 * Real.sqrt 3 < 4 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
    have hi3 : (3 : ℤ) < 2 * n := by
      exact_mod_cast (by nlinarith [Real.pi_pos] : (3 : ℝ) < 2 * (n : ℝ))
    have hi4 : 2 * n < (4 : ℤ) := by
      exact_mod_cast (by nlinarith [Real.pi_pos] : 2 * (n : ℝ) < 4)
    omega
  have htr_ne : ∀ s : ℝ, (s = 1 ∨ s = -1) →
      Matrix.trace (1 + ((Real.cos (2 * Real.sqrt 3 * Real.pi) : ℂ) - 1) • proj01 +
        (s : ℂ) • ((-(I * (Real.sin (2 * Real.sqrt 3 * Real.pi) : ℂ))) • holB)) ≠
      Matrix.trace (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    intro s _ htr
    have hP0_tr : Matrix.trace proj01 = 2 := by
      simp [proj01, Matrix.trace_diagonal, Fin.sum_univ_three]; norm_num
    have hB_tr : Matrix.trace holB = 0 := by
      simp [holB, Matrix.trace, Fin.sum_univ_three]
    rw [Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, hP0_tr, hB_tr] at htr
    simp only [smul_eq_mul, mul_zero, add_zero] at htr
    rw [Nat.cast_ofNat] at htr
    exact hcos_ne <|
      Complex.ofReal_injective (by rw [Complex.ofReal_one]; linear_combination htr / 2)
  have hpos_ne : exp (Φ - adCos Θ Φ) ≠ 1 := by
    intro heq
    have h := congrArg Matrix.trace heq
    have h1 := hol_diff_exp_pm 1 (Or.inl rfl)
    dsimp only at h1; rw [one_smul, ← hadCos] at h1; rw [h1] at h
    exact htr_ne 1 (Or.inl rfl) h
  have hneg_ne : exp (-(Φ - adCos Θ Φ)) ≠ 1 := by
    intro heq
    have h := congrArg Matrix.trace heq
    have h1 := hol_diff_exp_pm (-1) (Or.inr rfl)
    dsimp only at h1; rw [neg_one_smul, ← hadCos] at h1; rw [h1] at h
    exact htr_ne (-1) (Or.inr rfl) h
  exact ⟨hΘ, hΦ, hexpΦ, hcomm, hadCos, hhol_prod, htraj, hpos_ne, hneg_ne,
    by rw [htraj]; exact hpos_ne.symm, by rw [htraj]; exact hneg_ne.symm⟩

end NonAbelianHolonomy

/-! ### 2. Table 1 Commutator Sign Flips (L789, L797) -/

section Table1SignFlips

/-- **Table 1 sign flip (`L789`)**: `[-iλ₅, -iλ₇] = -iλ₂`, disproving the printed `+iλ₂`. -/
theorem errata_table1_lam5_lam7 :
    ⁅(-I) • su3Lam 4, (-I) • su3Lam 6⁆ ≠ I • su3Lam 1 := by
  have htrue : ⁅(-I) • su3Lam 4, (-I) • su3Lam 6⁆ = (-I) • su3Lam 1 := by
    rw [← su3TableGen_five, ← su3TableGen_seven, bracket_su3TableGen, su3TableEntry_def]
    simp only [Fin.reduceEq, ↓reduceIte]
  rw [htrue]
  intro heq
  have h01 := congrFun (congrFun heq 0) 1
  simp [su3Lam_apply] at h01
  norm_num at h01

/-- **Table 1 sign flip (`L797`)**: `[-iλ₇, -iλ₅] = +iλ₂`, disproving the printed `-iλ₂`. -/
theorem errata_table1_lam7_lam5 :
    ⁅(-I) • su3Lam 6, (-I) • su3Lam 4⁆ ≠ (-I) • su3Lam 1 := by
  have htrue : ⁅(-I) • su3Lam 6, (-I) • su3Lam 4⁆ = I • su3Lam 1 := by
    rw [← su3TableGen_seven, ← su3TableGen_five, bracket_su3TableGen, su3TableEntry_def]
    simp only [Fin.reduceEq, ↓reduceIte]
  rw [htrue]
  intro heq
  have h01 := congrFun (congrFun heq 0) 1
  simp [su3Lam_apply] at h01
  norm_num at h01

end Table1SignFlips

/-! ### 3. $SU(3)$ Basis, Signs, $\mathrm{ad}_\Theta^2$, and Commutant (`L822`, `L842`..`L1231`) -/

section SU3BasisAndCommutant

/-- **Missing factor $i$ in $\mathrm{ad}_\Theta^2(-i H_{\mathrm{III}}^\perp)$ (`L822`)**:
for any `θ ≠ 0`, `ad_{θ λ₅}^2(-i H_III^⊥) = (-2θ)^2 (-i H_III^⊥) ≠ (-2θ)^2 (-H_III^⊥)`. -/
theorem errata_L822_ad_sq_missing_I {θ : ℝ} (hθ : θ ≠ 0) :
    (TauCeti.Lie.continuousCommutator ℂ ((θ : ℂ) • su3Lam 4) ^ 2) ((-I) • su3HIIIPerp) ≠
      ((-2 * (θ : ℂ)) ^ 2) • (-su3HIIIPerp) := by
  have h1 : TauCeti.Lie.continuousCommutator ℂ (su3Lam 4) (I • su3HIIIPerp) =
      (-2 : ℂ) • su3Lam 3 := by
    have h0 : ⁅(-I) • su3Lam 4, (-I) • su3HIIIPerp⁆ = (-2 * I) • su3Lam 3 := by
      rw [← su3TableGen_five, ← su3TableGen_three, bracket_su3TableGen, su3TableEntry_def]
      simp only [Fin.reduceEq, ↓reduceIte]
    have hc : TauCeti.Lie.continuousCommutator ℂ (su3Lam 4) su3HIIIPerp = (2 * I) • su3Lam 3 := by
      rw [TauCeti.Lie.continuousCommutator_apply, ← neg_inj]
      calc -(su3Lam 4 * su3HIIIPerp - su3HIIIPerp * su3Lam 4)
          = ((-I) • su3Lam 4) * ((-I) • su3HIIIPerp) -
              ((-I) • su3HIIIPerp) * ((-I) • su3Lam 4) := by
            simp only [smul_mul_assoc, mul_smul_comm, smul_smul, neg_mul_neg,
              Complex.I_mul_I, neg_one_smul]; abel
        _ = (-2 * I) • su3Lam 3 := h0
        _ = -((2 * I) • su3Lam 3) := by rw [neg_mul, neg_smul]
    rw [map_smul, hc, smul_smul, show I * (2 * I) = -2 by linear_combination 2 * Complex.I_sq]
  have h2 : TauCeti.Lie.continuousCommutator ℂ (su3Lam 4) ((-2 : ℂ) • su3Lam 3) =
      ((2 : ℝ) : ℂ) ^ 2 • (I • su3HIIIPerp) := by
    have h0 : ⁅I • su3Lam 4, I • su3Lam 3⁆ = (2 * I) • su3HIIIPerp :=
      bracket_I_smul_su3Lam_root.2.2.2.2.1
    have hc : TauCeti.Lie.continuousCommutator ℂ (su3Lam 4) (su3Lam 3) =
        -((2 * I) • su3HIIIPerp) := by
      rw [TauCeti.Lie.continuousCommutator_apply, ← neg_inj, neg_neg]
      calc -(su3Lam 4 * su3Lam 3 - su3Lam 3 * su3Lam 4)
          = (I • su3Lam 4) * (I • su3Lam 3) - (I • su3Lam 3) * (I • su3Lam 4) := by
            simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I,
              neg_one_smul]; abel
        _ = (2 * I) • su3HIIIPerp := h0
    rw [map_smul, hc, smul_neg, smul_smul, ← neg_smul, smul_smul]
    congr 1; push_cast; ring
  have hL : TauCeti.Lie.continuousCommutator ℂ ((θ : ℂ) • su3Lam 4) =
      (θ : ℂ) • TauCeti.Lie.continuousCommutator ℂ (su3Lam 4) :=
    ContinuousLinearMap.ext fun M ↦ by
      simp only [smul_apply, TauCeti.Lie.continuousCommutator_apply,
        smul_mul_assoc, mul_smul_comm, smul_sub]
  have hpos : (TauCeti.Lie.continuousCommutator ℂ ((θ : ℂ) • su3Lam 4) ^ 2)
      (I • su3HIIIPerp) = ((-2 * (θ : ℂ)) ^ 2) • (I • su3HIIIPerp) := by
    rw [hL, pow_two, mul_apply_eq_comp, smul_apply, smul_apply, map_smul, smul_smul, h1, h2,
      smul_smul]
    congr 1; push_cast; ring
  have hsq : (TauCeti.Lie.continuousCommutator ℂ ((θ : ℂ) • su3Lam 4) ^ 2)
      ((-I) • su3HIIIPerp) = ((-2 * (θ : ℂ)) ^ 2) • ((-I) • su3HIIIPerp) := by
    rw [neg_smul, pow_two, mul_apply_eq_comp, map_neg, map_neg, ← mul_apply_eq_comp, ← pow_two,
      hpos, smul_neg]
  rw [hsq]
  intro heq
  have h00 := congrFun (congrFun heq 0) 0
  simp only [Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul, neg_smul,
    su3HIIIPerp_eq_diagonal, Matrix.diagonal_apply_eq, Matrix.cons_val_zero] at h00
  have hc : (-2 * (θ : ℂ)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hθ))
  have hI : (-I : ℂ) = -1 := mul_left_cancel₀ hc (by linear_combination h00)
  have him := congrArg Complex.im (neg_inj.mp hI)
  simp at him

/-- **Sign flip in $H_{\mathrm{III}}^{\perp''}$ (`L842`)**:
`su3HIIIPerpPP = diag(0, -1, 1) ≠ diag(0, 1, -1)`. -/
theorem errata_L842_HIIIPerpPP_diag :
    su3HIIIPerpPP ≠ Matrix.diagonal ![0, 1, -1] := by
  rw [su3HIIIPerpPP_eq_diagonal]
  intro heq
  have h11 := congrFun (congrFun heq 1) 1
  simp at h11
  norm_num at h11

/-- **Misprinted diagonal in $H_{\mathrm{III}}''$ (`L850`)**:
`su3HIIIPP = diag(-1, -1, 2) ≠ diag(-2, 1, 1)`. -/
theorem errata_L850_HIIIPP_diag :
    su3HIIIPP ≠ Matrix.diagonal ![-2, 1, 1] := by
  rw [su3HIIIPP_eq_diagonal]
  intro heq
  have h00 := congrFun (congrFun heq 0) 0
  simp at h00

/-- **Non-eigenvector claim for $\cos(\mathrm{ad}_\Theta)(-i H_{\mathrm{III}}^{\perp''})$
(`L1162`)**: at `θ = π / 2`, `adCos (θ λ₅) (-i H_III^{⊥''})` has nonzero `(0, 0)` entry `i`,
disproving `cos(2θ)(-i H_III^{⊥''})`. -/
theorem errata_L1162_cos_ad_HIIIPerpPP :
    let θ : ℝ := Real.pi / 2
    adCos ((θ : ℂ) • su3Lam 4) ((-I) • su3HIIIPerpPP) ≠
      (Real.cos (2 * θ) : ℂ) • ((-I) • su3HIIIPerpPP) := by
  intro θ heq
  have h00 := congrFun (congrFun heq 0) 0
  rw [neg_smul, map_neg, su3_adCos_HIIIPerpPP] at h00
  have h2θ : Real.cos (2 * θ) = -1 := by
    dsimp only [θ]; rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi]
  simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul, h2θ,
    su3HIII_eq_diagonal, su3HIIIPerp_eq_diagonal, su3HIIIPerpPP_eq_diagonal,
    Matrix.diagonal_apply_eq, Matrix.add_apply, Matrix.cons_val_zero, mul_zero,
    neg_zero] at h00
  push_cast at h00
  have hsim : (Real.sqrt 3 : ℂ) * (((Real.sqrt 3 : ℝ) : ℂ)⁻¹) = 1 :=
    mul_inv_cancel₀ sqrt3_ne_zero_C
  have hI0 : -I = 0 := by
    calc -I = -(-(1 / 2 : ℂ) *
          ((Real.sqrt 3 : ℂ) * (((Real.sqrt 3 : ℝ) : ℂ)⁻¹) * (-I) - I)) := by
          rw [hsim]; ring
      _ = 0 := by linear_combination h00
  exact Complex.I_ne_zero (neg_eq_zero.mp hI0)

private noncomputable def commC (s : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j : Fin 3 ↦
    if i = 0 ∧ j = 0 then (4 * (s : ℂ)) / 11
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then ((Real.sqrt 105 : ℝ) : ℂ) / 11
    else if i = 1 ∧ j = 1 then -(4 * (s : ℂ)) / 11
    else 0

private lemma commC_sq (s : ℝ) (hs : s = 1 ∨ s = -1) : commC s ^ 2 = proj01 := by
  have hs2 : (s : ℂ) ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  ext i j
  induction i using fin3_cases <;> induction j using fin3_cases
  case h0.h0 =>
    have hlhs : (commC s ^ 2) 0 0 = (4 * (s : ℂ) / 11) ^ 2 +
        (((Real.sqrt 105 : ℝ) : ℂ) / 11) ^ 2 := by
      simp [commC, pow_two, Matrix.mul_apply, Fin.sum_univ_three]
    have hrhs : proj01 0 0 = 1 := by simp [proj01]
    rw [hlhs, hrhs]; linear_combination (16 * hs2 + sqrt105_sq_C) / 121
  case h1.h1 =>
    have hlhs : (commC s ^ 2) 1 1 = (-(4 * (s : ℂ)) / 11) ^ 2 +
        (((Real.sqrt 105 : ℝ) : ℂ) / 11) ^ 2 := by
      simp [commC, pow_two, Matrix.mul_apply, Fin.sum_univ_three]; ring
    have hrhs : proj01 1 1 = 1 := by simp [proj01]
    rw [hlhs, hrhs]; linear_combination (16 * hs2 + sqrt105_sq_C) / 121
  case h0.h1 | h1.h0 =>
    simp [commC, proj01, pow_two, Matrix.mul_apply, Fin.sum_univ_three]; ring
  all_goals simp [commC, proj01, pow_two, Matrix.mul_apply]

private lemma proj01_mul_commC (s : ℝ) : proj01 * commC s = commC s := by
  ext i j; induction i using fin3_cases <;> induction j using fin3_cases <;>
    simp [proj01, commC, Matrix.mul_apply, Fin.sum_univ_three]

private lemma commC_mul_proj01 (s : ℝ) : commC s * proj01 = commC s := by
  ext i j; induction i using fin3_cases <;> induction j using fin3_cases <;>
    simp [proj01, commC, Matrix.mul_apply, Fin.sum_univ_three]

private lemma commC_cube (s : ℝ) (hs : s = 1 ∨ s = -1) : commC s ^ 3 = commC s := by
  rw [pow_succ, commC_sq s hs, proj01_mul_commC]

private lemma commC_mul_proj2 (s : ℝ) : commC s * proj2 = 0 := by
  ext i j; induction i using fin3_cases <;> induction j using fin3_cases <;>
    simp [commC, proj2, Matrix.mul_apply, Fin.sum_univ_three]

private lemma proj2_mul_commC (s : ℝ) : proj2 * commC s = 0 := by
  ext i j; induction i using fin3_cases <;> induction j using fin3_cases <;>
    simp [commC, proj2, Matrix.mul_apply, Fin.sum_univ_three]

private lemma exp_lam4_pi_div_two :
    exp (I • (((Real.pi / 2 : ℝ) : ℂ) • su3Lam 4)) =
      Matrix.of fun i j : Fin 3 ↦
        if i = 0 ∧ j = 2 then 1 else if i = 1 ∧ j = 1 then 1
        else if i = 2 ∧ j = 0 then -1 else 0 := by
  rw [show I • (((Real.pi / 2 : ℝ) : ℂ) • su3Lam 4) =
      (Real.pi / 2 : ℝ) • (I • su3Lam 4) by rw [rsmul_mat3, smul_comm],
    exp_smul_I_of_cube_eq_self (su3Lam_cube_eq_self (by decide : (4 : Fin 8) ≠ 7))
      (Real.pi / 2), Real.cos_pi_div_two, Real.sin_pi_div_two]
  ext i j
  induction i using fin3_cases <;> induction j using fin3_cases <;>
    simp [pow_two, Matrix.mul_apply, su3Lam_apply]

private lemma comm_witness_not_commute (s : ℝ) (hs : s = 1 ∨ s = -1) :
    let Φ := (-I) • ((2 * Real.pi : ℂ) •
      (((Real.sqrt 105 / 13 : ℝ) : ℂ) • su3Lam 0 + ((8 / 13 : ℝ) : ℂ) • (s • su3HIIIPerpPP)))
    ¬ Commute (exp Φ) (exp (I • (((Real.pi / 2 : ℝ) : ℂ) • su3Lam 4))) := by
  let _ : NormedAlgebra ℚ (Matrix (Fin 3) (Fin 3) ℂ) := TauCeti.normedAlgebraRatOfReal
  intro Φ hcomm
  have hΦ : Φ = (8 * s * Real.pi / 13) • (I • proj01) +
      (-22 * Real.pi / 13) • (I • commC s) + (-16 * s * Real.pi / 13) • (I • proj2) := by
    dsimp only [Φ]
    ext i j
    induction i using fin3_cases <;> induction j using fin3_cases <;>
      simp [su3HIIIPerpPP_eq_diagonal, proj01, proj2, commC, Complex.real_smul] <;> ring
  have hc0C : Commute proj01 (commC s) := (proj01_mul_commC s).trans (commC_mul_proj01 s).symm
  have hc02 : Commute proj01 proj2 := proj01_mul_proj2.trans proj2_mul_proj01.symm
  have hcC2 : Commute (commC s) proj2 := (commC_mul_proj2 s).trans (proj2_mul_commC s).symm
  have hs0C : Commute ((8 * s * Real.pi / 13) • (I • proj01))
      ((-22 * Real.pi / 13) • (I • commC s)) :=
    ((hc0C.smul_left I).smul_right I).smul_left _ |>.smul_right _
  have hs0C2 : Commute ((8 * s * Real.pi / 13) • (I • proj01) +
        (-22 * Real.pi / 13) • (I • commC s))
      ((-16 * s * Real.pi / 13) • (I • proj2)) :=
    (((hc02.smul_left I).smul_right I).smul_left _ |>.smul_right _).add_left
      (((hcC2.smul_left I).smul_right I).smul_left _ |>.smul_right _)
  have hexp : exp Φ = exp ((8 * s * Real.pi / 13) • (I • proj01)) *
      exp ((-22 * Real.pi / 13) • (I • commC s)) *
      exp ((-16 * s * Real.pi / 13) • (I • proj2)) := by
    rw [hΦ, exp_add_of_commute hs0C2, exp_add_of_commute hs0C]
  have hE0 : exp ((8 * s * Real.pi / 13) • (I • proj01)) =
      Matrix.diagonal ![Complex.exp (I * ((8 * s * Real.pi / 13 : ℝ) : ℂ)),
        Complex.exp (I * ((8 * s * Real.pi / 13 : ℝ) : ℂ)), 1] := by
    have hdiag : (8 * s * Real.pi / 13) • (I • proj01) =
        Matrix.diagonal ![I * ((8 * s * Real.pi / 13 : ℝ) : ℂ),
          I * ((8 * s * Real.pi / 13 : ℝ) : ℂ), 0] := by
      ext i j; induction i using fin3_cases <;> induction j using fin3_cases <;>
        simp [proj01, Complex.real_smul, mul_comm]
    rw [hdiag, Matrix.exp_diagonal]
    congr 1; ext i; induction i using fin3_cases <;> simp [← Complex.exp_eq_exp_ℂ]
  have hE2 : exp ((-16 * s * Real.pi / 13) • (I • proj2)) =
      Matrix.diagonal ![1, 1, Complex.exp (I * ((-16 * s * Real.pi / 13 : ℝ) : ℂ))] := by
    have hdiag : (-16 * s * Real.pi / 13) • (I • proj2) =
        Matrix.diagonal ![0, 0, I * ((-16 * s * Real.pi / 13 : ℝ) : ℂ)] := by
      ext i j; induction i using fin3_cases <;> induction j using fin3_cases <;>
        simp [proj2, Complex.real_smul, mul_comm]
    rw [hdiag, Matrix.exp_diagonal]
    congr 1; ext i; induction i using fin3_cases <;> simp [← Complex.exp_eq_exp_ℂ]
  have hEC : exp ((-22 * Real.pi / 13) • (I • commC s)) =
      1 + ((Real.cos (-22 * Real.pi / 13) : ℂ) - 1) • proj01 +
        (I * (Real.sin (-22 * Real.pi / 13) : ℂ)) • commC s := by
    rw [exp_smul_I_of_cube_eq_self (commC_cube s hs), commC_sq s hs]
  have h12 : (exp Φ) 1 2 = 0 := by
    rw [hexp, hE0, hEC, hE2]; simp [Matrix.mul_apply, Fin.sum_univ_three, proj01, commC]
  have h10 : (exp Φ) 1 0 = Complex.exp (I * ((8 * s * Real.pi / 13 : ℝ) : ℂ)) *
      (I * (Real.sin (-22 * Real.pi / 13) : ℂ) * (((Real.sqrt 105 : ℝ) : ℂ) / 11)) := by
    rw [hexp, hE0, hEC, hE2]; simp [Matrix.mul_apply, Fin.sum_univ_three, proj01, commC]
  have hmul12 := congrFun (congrFun hcomm.eq 1) 2
  rw [exp_lam4_pi_div_two] at hmul12
  simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three, Fin.isValue,
    Fin.reduceEq, ↓reduceIte, one_ne_zero, zero_ne_one, true_and, and_true, false_and,
    and_false, mul_zero, mul_one, zero_mul, add_zero, zero_add] at hmul12
  rw [h12, mul_zero] at hmul12
  have h10_zero : (exp Φ) 1 0 = 0 := hmul12
  rw [h10] at h10_zero
  have hexp_ne : Complex.exp (I * ((8 * s * Real.pi / 13 : ℝ) : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hsin_val : Real.sin (-22 * Real.pi / 13) = Real.sin (4 * Real.pi / 13) := by
    rw [show -22 * Real.pi / 13 = 4 * Real.pi / 13 - 2 * Real.pi by ring, Real.sin_sub_two_pi]
  have hsin_pos : 0 < Real.sin (4 * Real.pi / 13) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hsin_ne : (Real.sin (-22 * Real.pi / 13) : ℂ) ≠ 0 := by
    rw [hsin_val]; exact Complex.ofReal_ne_zero.mpr hsin_pos.ne'
  have hsq_ne : (((Real.sqrt 105 : ℝ) : ℂ) / 11) ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) (by norm_num)
  exact (mul_ne_zero hexp_ne (mul_ne_zero (mul_ne_zero Complex.I_ne_zero hsin_ne) hsq_ne))
    h10_zero

/-- **Failure of generic $2\pi k$-quantized commutant membership (`L1222`)**:
for the unit vector `n = (√105/13, 0, 8/13)` and `k = 1`, `φ₃ = 0`, `Φ ∈ su3K_mat` fails to
commute with `exp (i (π/2) λ₅)` (both with `su3HIIIPerpPP` and with `diag(0, 1, -1)`). -/
theorem errata_L1222_commutant_membership :
    let Θ : Matrix (Fin 3) (Fin 3) ℂ := ((Real.pi / 2 : ℝ) : ℂ) • su3Lam 4
    let nx : ℝ := Real.sqrt 105 / 13
    let ny : ℝ := 0
    let nz : ℝ := 8 / 13
    let Φ₁ : Matrix (Fin 3) (Fin 3) ℂ :=
      (-I) • ((2 * Real.pi : ℂ) • ((nx : ℂ) • su3Lam 0 + (ny : ℂ) • su3Lam 1 +
        (nz : ℂ) • su3HIIIPerpPP))
    let Φ₂ : Matrix (Fin 3) (Fin 3) ℂ :=
      (-I) • ((2 * Real.pi : ℂ) • ((nx : ℂ) • su3Lam 0 + (ny : ℂ) • su3Lam 1 +
        (nz : ℂ) • Matrix.diagonal ![0, 1, -1]))
    nx ^ 2 + ny ^ 2 + nz ^ 2 = 1 ∧
    I • Θ ∈ su3P_mat ∧ Φ₁ ∈ su3K_mat ∧ Φ₂ ∈ su3K_mat ∧
    ¬ Commute (exp Φ₁) (exp (I • Θ)) ∧ ¬ Commute (exp Φ₂) (exp (I • Θ)) := by
  intro Θ nx ny nz Φ₁ Φ₂
  have hunit : nx ^ 2 + ny ^ 2 + nz ^ 2 = 1 := by
    dsimp only [nx, ny, nz]
    have hsq : Real.sqrt 105 ^ 2 = 105 := Real.sq_sqrt (by norm_num)
    ring_nf; rw [hsq]; norm_num
  have hΘ : I • Θ ∈ su3P_mat := by
    rw [show I • Θ = (Real.pi / 2 : ℝ) • (I • su3Lam 4) by
      dsimp only [Θ]; rw [rsmul_mat3, smul_comm]]
    exact su3P_mat.smul_mem _ (I_smul_su3Lam_mem_su3P (Or.inr (Or.inl rfl)))
  have hΦ₁ : Φ₁ ∈ su3K_mat := by
    have heq : Φ₁ = (-(2 * Real.pi * nx)) • (I • su3Lam 0) +
        (-(2 * Real.pi * nz)) • (I • su3HIIIPerpPP) := by
      dsimp only [Φ₁, ny]
      simp only [Complex.ofReal_zero, zero_smul, add_zero, smul_add, smul_smul, rsmul_mat3]
      congr 1 <;> congr 1 <;> push_cast <;> ring
    rw [heq]
    exact su3K_mat.add_mem (su3K_mat.smul_mem _ (I_smul_su3Lam_mem_su3K (Or.inl rfl)))
      (su3K_mat.smul_mem _ I_smul_su3HIIIPerpPP_mem_su3K)
  have hdiag_eq : Matrix.diagonal ![0, 1, -1] = -su3HIIIPerpPP := by
    rw [su3HIIIPerpPP_eq_diagonal]
    ext i j; induction i using fin3_cases <;> induction j using fin3_cases <;> simp
  have hΦ₂ : Φ₂ ∈ su3K_mat := by
    have heq : Φ₂ = (-(2 * Real.pi * nx)) • (I • su3Lam 0) +
        (2 * Real.pi * nz) • (I • su3HIIIPerpPP) := by
      dsimp only [Φ₂, ny]
      rw [hdiag_eq, rsmul_mat3, rsmul_mat3]
      push_cast
      module
    rw [heq]
    exact su3K_mat.add_mem (su3K_mat.smul_mem _ (I_smul_su3Lam_mem_su3K (Or.inl rfl)))
      (su3K_mat.smul_mem _ I_smul_su3HIIIPerpPP_mem_su3K)
  have hnc1 : ¬ Commute (exp Φ₁) (exp (I • Θ)) := by
    have h1 : Φ₁ = (-I) • ((2 * Real.pi : ℂ) • (((Real.sqrt 105 / 13 : ℝ) : ℂ) • su3Lam 0 +
        ((8 / 13 : ℝ) : ℂ) • ((1 : ℝ) • su3HIIIPerpPP))) := by
      dsimp only [Φ₁, nx, ny, nz]
      simp only [Complex.ofReal_zero, zero_smul, add_zero, one_smul]
    rw [h1]; exact comm_witness_not_commute 1 (Or.inl rfl)
  have hnc2 : ¬ Commute (exp Φ₂) (exp (I • Θ)) := by
    have h2 : Φ₂ = (-I) • ((2 * Real.pi : ℂ) • (((Real.sqrt 105 / 13 : ℝ) : ℂ) • su3Lam 0 +
        ((8 / 13 : ℝ) : ℂ) • ((-1 : ℝ) • su3HIIIPerpPP))) := by
      dsimp only [Φ₂, nx, ny, nz]
      rw [hdiag_eq, neg_one_smul]
      simp only [Complex.ofReal_zero, zero_smul, add_zero]
    rw [h2]; exact comm_witness_not_commute (-1) (Or.inr rfl)
  exact ⟨hunit, hΘ, hΦ₁, hΦ₂, hnc1, hnc2⟩

/-- **Root-space commutators with `iλ₅` (`L1231`)**:
`[iλ₅, iλ₄] = 2i H_III^⊥ ≠ 2iλ₃` and `[iλ₅, iλ₃] = -iλ₄ ≠ -2iλ₄`. -/
theorem errata_L1231_commutator_lam5_lam4_lam3 :
    ⁅I • su3Lam 4, I • su3Lam 3⁆ ≠ (2 * I) • su3Lam 2 ∧
    ⁅I • su3Lam 4, I • su3Lam 2⁆ ≠ (-2 * I) • su3Lam 3 := by
  refine ⟨?_, ?_⟩
  · rw [bracket_I_smul_su3Lam_root.2.2.2.2.1]
    intro heq
    have h22 := congrFun (congrFun heq 2) 2
    simp [su3HIIIPerp_eq_diagonal, su3Lam_apply] at h22
  · rw [bracket_I_smul_su3Lam_root.2.2.2.2.2]
    intro heq
    have h02 := congrFun (congrFun heq 0) 2
    simp [su3Lam_apply] at h02

end SU3BasisAndCommutant

/-! ### 4. D'Alessandro--Albertini Signs (`L1290`, `L1429`) -/

section DalessandroAlbertiniErrata

/-- **Hadamard exponential sign (`L1290`)**:
`hadamardGateSU3 = exp (+i(π/4)λ₆) ≠ exp (-i(π/4)λ₆)`. -/
theorem errata_L1290_hadamard_exp_sign :
    hadamardGateSU3 ≠ exp (-(I * (Real.pi / 4 : ℂ)) • su3Lam 5) := by
  have hexp : exp (-(I * (Real.pi / 4 : ℂ)) • su3Lam 5) =
      exp (I • (((-Real.pi / 4 : ℝ) : ℂ) • su3Lam 5)) := by
    congr 1; rw [smul_smul]; push_cast; ring_nf
  rw [hexp, show I • (((-Real.pi / 4 : ℝ) : ℂ) • su3Lam 5) =
      (-Real.pi / 4 : ℝ) • (I • su3Lam 5) by rw [rsmul_mat3, smul_comm],
    exp_smul_I_of_cube_eq_self (su3Lam_cube_eq_self (by decide : (5 : Fin 8) ≠ 7))]
  intro heq
  have h12 := congrFun (congrFun heq 1) 2
  have harg : -Real.pi / 4 = -(Real.pi / 4) := by ring
  rw [harg, Real.sin_neg, Real.sin_pi_div_four] at h12
  have h12' : I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = -(I * (((Real.sqrt 2 : ℝ) : ℂ) / 2)) := by
    simpa [hadamardGateSU3_def, pow_two, Matrix.mul_apply, su3Lam_apply] using h12
  have hC : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = ((-(Real.sqrt 2 / 2) : ℝ) : ℂ) := by
    push_cast
    exact mul_left_cancel₀ Complex.I_ne_zero (by rw [mul_neg]; exact h12')
  have hreal := Complex.ofReal_injective hC
  have hpos : 0 < (Real.sqrt 2)⁻¹ + Real.sqrt 2 / 2 := by positivity
  linarith

/-- **D'Alessandro--Albertini Hamiltonian conjugation term (`L1429`)**:
`exp (t A) P exp (-t A) = cos(ωt) iλ₁ - sin(ωt) iλ₅`, which is neither
`cos(ωt) iλ₁ + sin(ωt) iλ₆` nor `cos(ωt) iλ₁ - sin(ωt) iλ₆`. -/
theorem errata_L1429_hamiltonian_sin_term :
    let ω : ℝ := 7 / Real.sqrt 15
    let t : ℝ := Real.pi / (2 * ω)
    let A : Matrix (Fin 3) (Fin 3) ℂ := -(ω : ℂ) • (I • su3Lam 5)
    let P : Matrix (Fin 3) (Fin 3) ℂ := I • su3Lam 0
    A ∈ su3DalK_mat ∧ P ∈ su3DalP_mat ∧
    exp (t • A) * P * exp ((-t) • A) ≠
      Real.cos (ω * t) • (I • su3Lam 0) + Real.sin (ω * t) • (I • su3Lam 5) ∧
    exp (t • A) * P * exp ((-t) • A) ≠
      Real.cos (ω * t) • (I • su3Lam 0) - Real.sin (ω * t) • (I • su3Lam 5) := by
  intro ω t A P
  have hω : ω = dalOmega := dalOmega_def.symm
  have hA : A = dalA := by dsimp only [A]; rw [dalA_def, ← hω]
  have hP : P = dalP := dalP_def.symm
  have hω_ne : ω ≠ 0 := by dsimp only [ω]; positivity
  have hωt : ω * t = Real.pi / 2 := by dsimp only [t]; field_simp [hω_ne]
  have hconj : exp (t • A) * P * exp ((-t) • A) = -(I • su3Lam 4) := by
    rw [hA, hP, dal_hamiltonian_conj t, ← hω, hωt, Real.cos_pi_div_two, Real.sin_pi_div_two,
      zero_smul, one_smul, zero_sub]
  refine ⟨hA ▸ dalA_mem_su3DalK, hP ▸ dalP_mem_su3DalP, ?_, ?_⟩
  · rw [hconj]; intro heq
    have h02 := congrFun (congrFun heq 0) 2
    simp [su3Lam_apply] at h02
  · rw [hconj]; intro heq
    have h02 := congrFun (congrFun heq 0) 2
    simp [su3Lam_apply] at h02

end DalessandroAlbertiniErrata

/-! ### 5. General, $SU(2)$, and Appendix Discrepancies (`L284`, `L307`..`L1780`) -/

section GeneralAndSU2Errata

/-- **Jurdjevic factor-order and ODE discrepancy (`L283–L284`)**:
for `A = I • su2J 2 ∈ su2K` and `P = I • su2J 0 ∈ su2P`, the curve
`γ(t) = exp (t • (-A + P)) * exp ((-t) • A)` has derivative `(-2 : ℝ) • A + P` at `t = 0`,
which differs from `γ 0 * (exp (0 • K) * P * exp ((-0) • A)) = P`. -/
theorem errata_L284_jurdjevic_ode :
    let A : Matrix (Fin 2) (Fin 2) ℂ := I • su2J 2
    let P : Matrix (Fin 2) (Fin 2) ℂ := I • su2J 0
    let γ : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t ↦ exp (t • (-A + P)) * exp ((-t) • A)
    A ∈ su2K.map (LieAlgebra.Unitary.su (Fin 2)).incl ∧
    P ∈ su2P.map (LieAlgebra.Unitary.su (Fin 2)).incl.toLinearMap ∧
    γ 0 = 1 ∧
    HasDerivAt γ ((-2 : ℝ) • A + P) 0 ∧
    (∀ K : Matrix (Fin 2) (Fin 2) ℂ,
      ¬ HasDerivAt γ (γ 0 * (exp ((0 : ℝ) • K) * P * exp ((-0 : ℝ) • A))) 0) := by
  intro A P γ
  have h1 : HasDerivAt (fun t : ℝ ↦ exp (t • (-A + P))) (1 * (-A + P)) 0 := by
    have hd := hasDerivAt_exp_of_commute ((hasDerivAt_id (0 : ℝ)).smul_const (-A + P))
      (by simp [Commute])
    simpa [NormedSpace.exp_zero] using hd
  have h2 : HasDerivAt (fun t : ℝ ↦ exp ((-t) • A)) (1 * (-A)) 0 := by
    have hd := hasDerivAt_exp_of_commute ((hasDerivAt_id (0 : ℝ)).neg.smul_const A)
      (by simp [Commute])
    simpa [NormedSpace.exp_zero] using hd
  have hγ : HasDerivAt γ ((-2 : ℝ) • A + P) 0 := by
    refine (h1.mul h2).congr_deriv ?_
    simp only [zero_smul, neg_zero, NormedSpace.exp_zero, one_mul, mul_one]
    rw [rsmul_mat2]; push_cast; module
  have hγ0 : γ 0 = 1 := by
    dsimp only [γ]; simp [NormedSpace.exp_zero]
  refine ⟨I_smul_su2J_two_mem_su2K, I_smul_su2J_zero_mem_su2P, hγ0, hγ, fun K hfalse ↦ ?_⟩
  have hEq : (-2 : ℝ) • A + P = γ 0 * (exp ((0 : ℝ) • K) * P * exp ((-0 : ℝ) • A)) :=
    hγ.unique hfalse
  rw [hγ0, zero_smul, neg_zero, zero_smul, NormedSpace.exp_zero, one_mul, one_mul, mul_one] at hEq
  have h00 := congrFun (congrFun hEq 0) 0
  simp only [A, P, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul,
    su2J_zero_eq, su2J_two_eq, Matrix.of_apply, ↓reduceIte, Matrix.diagonal_apply_eq,
    Matrix.cons_val_zero, mul_zero, add_zero] at h00
  push_cast at h00
  exact Complex.I_ne_zero (by linear_combination -h00)

/-- **Sign error in alternative $KAK$ exponent (`L307`)**:
for `Θ = π • su2J 1` (`I • Θ ∈ su2P`), `k = c = 1`,
`k * exp (I • Θ) * c ≠ (k * c) * exp (-(I • (c⁻¹ * Θ * c)))`. -/
theorem errata_L307_kak_conj_sign :
    let Θ : Matrix (Fin 2) (Fin 2) ℂ := (Real.pi : ℂ) • su2J 1
    let k : Matrix (Fin 2) (Fin 2) ℂ := 1
    let c : Matrix (Fin 2) (Fin 2) ℂ := 1
    I • Θ ∈ su2P.map (LieAlgebra.Unitary.su (Fin 2)).incl.toLinearMap ∧
    k * exp (I • Θ) * c ≠ (k * c) * exp (-(I • (c⁻¹ * Θ * c))) := by
  intro Θ k c
  have hΘ : I • Θ ∈ su2P.map (LieAlgebra.Unitary.su (Fin 2)).incl.toLinearMap := by
    rw [show I • Θ = Real.pi • (I • su2J 1) by dsimp only [Θ]; rw [rsmul_mat2, smul_comm]]
    exact (su2P.map (LieAlgebra.Unitary.su (Fin 2)).incl.toLinearMap).smul_mem _
      I_smul_su2J_one_mem_su2P
  refine ⟨hΘ, ?_⟩
  have hL : k * exp (I • Θ) * c = exp ((I * (Real.pi : ℂ)) • su2J 1) := by
    dsimp only [k, c, Θ]; rw [one_mul, mul_one, smul_smul]
  have hR : (k * c) * exp (-(I • (c⁻¹ * Θ * c))) =
      exp ((I * ((-Real.pi : ℝ) : ℂ)) • su2J 1) := by
    dsimp only [k, c, Θ]
    rw [inv_one, one_mul, one_mul, mul_one, one_mul, smul_smul, ← neg_smul]
    congr 2; push_cast; ring
  rw [hL, hR, exp_I_mul_su2J_one Real.pi, exp_I_mul_su2J_one (-Real.pi)]
  intro heq
  have h01 := congrFun (congrFun heq 0) 1
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.sin_pi_div_two, Complex.ofReal_one] at h01
  rw [show -Real.pi / 2 = -(Real.pi / 2) by ring, Real.sin_neg, Real.sin_pi_div_two] at h01
  norm_num at h01

/-- **Missing factor $i$ in $\sinh(\mathrm{ad}_{i\Theta}) = \sin(\mathrm{ad}_\Theta)$ (`L433`)**:
for `Θ = (π/2) • su2J 1` and `X = I • su2J 2`, `adSinh (I • Θ) X = I • adSin Θ X ≠ adSin Θ X`. -/
theorem errata_L433_adSinh_missing_I :
    let Θ : Matrix (Fin 2) (Fin 2) ℂ := ((Real.pi / 2 : ℝ) : ℂ) • su2J 1
    let X : Matrix (Fin 2) (Fin 2) ℂ := I • su2J 2
    I • Θ ∈ su2P.map (LieAlgebra.Unitary.su (Fin 2)).incl.toLinearMap ∧
    X ∈ su2K.map (LieAlgebra.Unitary.su (Fin 2)).incl ∧
    adSinh (I • Θ) X ≠ adSin Θ X := by
  intro Θ X
  have hΘ : I • Θ ∈ su2P.map (LieAlgebra.Unitary.su (Fin 2)).incl.toLinearMap := by
    rw [show I • Θ = (Real.pi / 2 : ℝ) • (I • su2J 1) by
      dsimp only [Θ]; rw [rsmul_mat2, smul_comm]]
    exact (su2P.map (LieAlgebra.Unitary.su (Fin 2)).incl.toLinearMap).smul_mem _
      I_smul_su2J_one_mem_su2P
  refine ⟨hΘ, I_smul_su2J_two_mem_su2K, ?_⟩
  rw [← I_smul_adSin_eq_adSinh_I_smul]
  dsimp only [Θ, X]
  rw [su2_I_smul_adSin, su2_adSin, Real.sin_pi_div_two, one_smul, one_smul]
  intro heq
  have h01 := congrFun (congrFun heq 0) 1
  simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, su2J_zero_eq, Matrix.of_apply,
    zero_ne_one, ↓reduceIte] at h01
  have him := congrArg Complex.im (by linear_combination -2 * h01 : (I : ℂ) = 1)
  simp at him

/-- **Variational derivative sum (`L571`)**:
whenever `0 < φ'` and `0 < t'`, at `θ' = 0` we have `φ' / t' + θ' / t' ≠ 0`; and for any
Lagrangian parameters satisfying the minimal connection and gauge-fixing conditions with
`0 < cwSpeedSq` and `0 < gα a₀`, `0 < φ' a₀`, `θ' = 0`, the sum of `δL/δφ'` and `δL/δθ'` is
nonzero. -/
theorem errata_L571_dS_sum_nonzero {φ' t' : ℝ} (hφ : 0 < φ') (ht : 0 < t') :
    let θ' : ℝ := 0
    φ' / t' + θ' / t' ≠ 0 ∧
    (∀ {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
        (gθ : κ → κ → ℝ), (∀ k l : κ, gθ k l = gθ l k) →
        ∀ (gα cosα sinα lam ψ₀ φ₀ : ι → ℝ) (a₀ : ι) (k₀ : κ),
      0 < cwSpeedSq gθ gα cosα sinα ψ₀ φ₀ 0 →
      cosα a₀ ^ 2 + sinα a₀ ^ 2 = 1 →
      ψ₀ a₀ + φ₀ a₀ * cosα a₀ = 0 →
      ψ₀ a₀ / Real.sqrt (cwSpeedSq gθ gα cosα sinα ψ₀ φ₀ 0) + lam a₀ = 0 →
      0 < gα a₀ → 0 < φ₀ a₀ →
      let s' := Real.sqrt (cwSpeedSq gθ gα cosα sinα ψ₀ φ₀ 0)
      let dPhi := gα a₀ * (φ₀ a₀ / s' + (ψ₀ a₀ / s' + lam a₀) * cosα a₀)
      let dTheta := (∑ l : κ, gθ k₀ l * (0 : κ → ℝ) l) / s'
      HasDerivAt
        (fun v ↦ cwLagrangian gθ gα cosα sinα lam ψ₀ (Function.update φ₀ a₀ v) 0) dPhi (φ₀ a₀) ∧
      HasDerivAt
        (fun w ↦ cwLagrangian gθ gα cosα sinα lam ψ₀ φ₀ (Function.update 0 k₀ w)) dTheta 0 ∧
      dPhi + dTheta ≠ 0) := by
  intro θ'
  refine ⟨by dsimp only [θ']; rw [zero_div, add_zero]; exact (div_pos hφ ht).ne', ?_⟩
  intro ι κ _ _ _ _ gθ hsym gα cosα sinα lam ψ₀ φ₀ a₀ k₀ hsq htrig hmin hgauge hgα hφ₀
    s' dPhi dTheta
  have hs'_pos : 0 < s' := Real.sqrt_pos.mpr hsq
  have hdPhi : HasDerivAt
      (fun v ↦ cwLagrangian gθ gα cosα sinα lam ψ₀ (Function.update φ₀ a₀ v) 0) dPhi (φ₀ a₀) :=
    cwLagrangian_hasDerivAt_phiDot gθ gα cosα sinα lam ψ₀ φ₀ 0 a₀ hsq htrig
  have hdTheta : HasDerivAt
      (fun w ↦ cwLagrangian gθ gα cosα sinα lam ψ₀ φ₀ (Function.update 0 k₀ w)) dTheta 0 :=
    cwLagrangian_hasDerivAt_thetaDot gθ hsym gα cosα sinα lam ψ₀ φ₀ 0 k₀ hsq
  have hne : dPhi + dTheta ≠ 0 := by
    dsimp only [dPhi, dTheta]
    rw [hgauge, zero_mul, add_zero]
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_div, add_zero]
    exact (mul_pos hgα (div_pos hφ₀ hs'_pos)).ne'
  exact ⟨hdPhi, hdTheta, hne⟩

/-- **Missing `1 -` in $\sin^2\theta$ (`L629`)**:
at `η = π / 2` and `n = 1` (`0 < η < 2π`),
`(1 - η / (nπ))^2 = 1/4 ≠ 3/4 = 2η / (nπ) - (η / (nπ))^2`. -/
theorem errata_L629_sin_sq_identity :
    let η : ℝ := Real.pi / 2
    let n : ℕ := 1
    0 < η ∧ η < 2 * Real.pi ∧ 1 ≤ n ∧
    (1 - η / ((n : ℝ) * Real.pi)) ^ 2 ≠
      2 * η / ((n : ℝ) * Real.pi) - (η / ((n : ℝ) * Real.pi)) ^ 2 := by
  intro η n
  refine ⟨by positivity [Real.pi_pos], by dsimp only [η]; linarith [Real.pi_pos], le_rfl, ?_⟩
  have hval : η / ((n : ℝ) * Real.pi) = 1 / 2 := by
    dsimp only [η, n]; push_cast; field_simp [Real.pi_ne_zero]
  rw [show 2 * η / ((n : ℝ) * Real.pi) = 2 * (η / ((n : ℝ) * Real.pi)) by ring, hval]
  norm_num

/-- **Half-angle factor in $SU(2)$ Hamiltonian conjugation (`L649`)**:
at `Ω = 1`, `λ = 1`, `t = π / 2`, `e^{-i J_z λ t / 2} J_x e^{i J_z λ t / 2}` has `(0, 1)` real
part `√2/4 ≠ 0`, disproving `cos(λ t) J_x + sin(λ t) J_y` (which needs `λ t`, not `λ t / 2`). -/
theorem errata_L649_hamiltonian_half_angle :
    let Ω : ℝ := 1
    let lam : ℝ := 1
    let t : ℝ := Real.pi / 2
    Ω • (exp (-(I • ((lam * t / 2 : ℝ) : ℂ) • su2J 2)) * su2J 0 *
        exp (I • ((lam * t / 2 : ℝ) : ℂ) • su2J 2)) ≠
      Ω • (Real.cos (lam * t) • su2J 0 + Real.sin (lam * t) • su2J 1) := by
  intro Ω lam t heq
  have hargL : -(I • ((lam * t / 2 : ℝ) : ℂ) • su2J 2) =
      (I * ((-Real.pi / 4 : ℝ) : ℂ)) • su2J 2 := by
    dsimp only [lam, t]; rw [smul_smul, ← neg_smul]; congr 1; push_cast; ring
  have hargR : I • ((lam * t / 2 : ℝ) : ℂ) • su2J 2 =
      (I * ((Real.pi / 4 : ℝ) : ℂ)) • su2J 2 := by
    dsimp only [lam, t]; rw [smul_smul]; congr 1; push_cast; ring
  rw [hargL, hargR, exp_I_mul_su2J 2, exp_I_mul_su2J 2] at heq
  have h01 := congrArg Complex.re (congrFun (congrFun heq 0) 1)
  have hdivN : ((-Real.pi / 4 : ℝ) : ℂ) / 2 = ((-Real.pi / 8 : ℝ) : ℂ) := by push_cast; ring
  have hdivP : ((Real.pi / 4 : ℝ) : ℂ) / 2 = ((Real.pi / 8 : ℝ) : ℂ) := by push_cast; ring
  rw [hdivN, hdivP, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    show -Real.pi / 8 = -(Real.pi / 8) by ring, Real.cos_neg, Real.sin_neg] at h01
  dsimp only [Ω, lam, t] at h01
  rw [one_mul, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, one_smul, zero_add] at h01
  simp only [one_smul, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, zero_ne_one, one_ne_zero, su2J_zero_eq,
    su2J_one_eq, su2J_two_eq, Matrix.of_apply, ↓reduceIte, Matrix.diagonal_apply_eq] at h01
  norm_num at h01
  have hsqp : Real.sqrt (2 + Real.sqrt 2) ^ 2 = 2 + Real.sqrt 2 :=
    Real.sq_sqrt (by positivity)
  have hsqm : Real.sqrt (2 - Real.sqrt 2) ^ 2 = 2 - Real.sqrt 2 :=
    Real.sq_sqrt (by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)])
  have hzero : Real.sqrt 2 / 4 = 0 := by linear_combination h01 - (hsqp - hsqm) / 8
  have hpos : 0 < Real.sqrt 2 / 4 := by positivity
  linarith

/-- **Missing `T⁻¹` in Appendix A optimal Hamiltonian (`L1745`)**:
on `SU(2)` with `T = 2`, `Ω = 1`, `Θ₀ = su2OptimalTheta Real.pi • su2J 1`, and
`X_K = 2 • (I • su2J 2)`, `constThetaDriftP T Θ₀ X_K` has `2 * traceBilinForm (Fin 2)` norm
`1 = Ω^2`, whereas omitting `T⁻¹` gives norm `4 ≠ 1`; and on the actual `SU(2)` optimal holonomy
trajectory at `Ω = 1, η = Real.pi` (`T = 2π`), omitting `T⁻¹` gives norm `4π² ≠ 1` and fails
`HasDerivAt`. -/
theorem errata_L1745_hamiltonian_missing_T_inv :
    (let T : ℝ := 2
     let Ω : ℝ := 1
     let Θ₀ := su2OptimalTheta Real.pi • su2J 1
     let X_K := (2 : ℝ) • (I • su2J 2)
     2 * LieAlgebra.Unitary.traceBilinForm (Fin 2)
         (constThetaDriftP T Θ₀ X_K) (constThetaDriftP T Θ₀ X_K) = Ω ^ 2 ∧
     2 * LieAlgebra.Unitary.traceBilinForm (Fin 2)
         (I • adSin Θ₀ X_K) (I • adSin Θ₀ X_K) = 4 ∧
     (4 : ℝ) ≠ Ω ^ 2) ∧
    (let Ω : ℝ := 1
     let η : ℝ := Real.pi
     let T := su2OptimalTime Ω η
     let Θ₀ := su2OptimalTheta η • su2J 1
     let Φ := (2 * Real.pi : ℝ) • (I • su2J 2)
     let Hlit := fun t : ℝ ↦ exp ((-t) • constThetaTurnRate T Θ₀ Φ) *
       (I • adSin Θ₀ Φ) * exp (t • constThetaTurnRate T Θ₀ Φ)
     2 * LieAlgebra.Unitary.traceBilinForm (Fin 2) (Hlit 0) (Hlit 0) = 4 * Real.pi ^ 2 ∧
     2 * LieAlgebra.Unitary.traceBilinForm (Fin 2) (Hlit 0) (Hlit 0) ≠ Ω ^ 2 ∧
     ¬ HasDerivAt (constThetaKAKTraj T Θ₀ Φ) (Hlit 0 * constThetaKAKTraj T Θ₀ Φ 0) 0) := by
  have hθ : su2OptimalTheta Real.pi = Real.pi / 2 := by
    rw [su2OptimalTheta_def, div_self Real.pi_ne_zero, sub_self, Real.arccos_zero]
  have hadSin2 : I • adSin (su2OptimalTheta Real.pi • su2J 1) ((2 : ℝ) • (I • su2J 2)) =
      -((2 : ℝ) • (I • su2J 0)) := by
    rw [hθ, rsmul_mat2 (Real.pi / 2), rsmul_mat2 2, map_smul, ← rsmul_mat2 2,
      smul_comm I (2 : ℝ), su2_I_smul_adSin, Real.sin_pi_div_two, one_smul, smul_neg]
  refine ⟨?_, ?_⟩
  · intro T Ω Θ₀ X_K
    have hdrift : constThetaDriftP T Θ₀ X_K = -(I • su2J 0) := by
      rw [constThetaDriftP_def]
      dsimp only [Θ₀, X_K]
      rw [hadSin2, smul_neg, smul_smul]
      dsimp only [T]; norm_num
    have hn1 : 2 * LieAlgebra.Unitary.traceBilinForm (Fin 2)
        (constThetaDriftP T Θ₀ X_K) (constThetaDriftP T Θ₀ X_K) = Ω ^ 2 := by
      rw [hdrift]
      simp only [map_neg, LinearMap.neg_apply, neg_neg, traceBilinForm_I_smul_su2J, ↓reduceIte]
      dsimp only [Ω]; norm_num
    have hn4 : 2 * LieAlgebra.Unitary.traceBilinForm (Fin 2)
        (I • adSin Θ₀ X_K) (I • adSin Θ₀ X_K) = 4 := by
      dsimp only [Θ₀, X_K]
      rw [hadSin2]
      simp only [map_neg, LinearMap.neg_apply, map_smul, LinearMap.smul_apply,
        smul_eq_mul, traceBilinForm_I_smul_su2J, ↓reduceIte]
      norm_num
    exact ⟨hn1, hn4, by dsimp only [Ω]; norm_num⟩
  · intro Ω η T Θ₀ Φ Hlit
    have hspec := su2OptimalKAK_spec Real.pi_pos (by linarith [Real.pi_pos]) one_pos
    dsimp only at hspec
    rcases hspec with ⟨_, _, hTpos, _, hP0, _, hSU, hDeriv, hNorm, _⟩
    have hTval : T = 2 * Real.pi := by
      rw [show T = su2OptimalTime Ω η from rfl, su2OptimalTime_def]
      dsimp only [Ω, η]
      rw [show 2 * Real.pi - Real.pi = Real.pi by ring, ← sq, Real.sqrt_sq Real.pi_pos.le,
        div_one]
    have hIsin : I • adSin Θ₀ Φ = -((2 * Real.pi : ℝ) • (I • su2J 0)) := by
      have hP0' : constThetaDriftP T Θ₀ Φ = -(I • su2J 0) := by
        simpa [Ω] using hP0
      rw [constThetaDriftP_def] at hP0'
      calc I • adSin Θ₀ Φ = T • (T⁻¹ • (I • adSin Θ₀ Φ)) := by
            rw [smul_smul, mul_inv_cancel₀ hTpos.ne', one_smul]
        _ = (2 * Real.pi) • (-(I • su2J 0)) := by rw [hP0', hTval]
        _ = -((2 * Real.pi : ℝ) • (I • su2J 0)) := smul_neg _ _
    have hH0 : Hlit 0 = -((2 * Real.pi : ℝ) • (I • su2J 0)) := by
      dsimp only [Hlit]
      simp only [neg_zero, zero_smul, NormedSpace.exp_zero, one_mul, mul_one, hIsin]
    have hnorm0 : 2 * LieAlgebra.Unitary.traceBilinForm (Fin 2) (Hlit 0) (Hlit 0) =
        4 * Real.pi ^ 2 := by
      rw [hH0]
      simp only [map_neg, LinearMap.neg_apply, map_smul, LinearMap.smul_apply,
        smul_eq_mul, traceBilinForm_I_smul_su2J, ↓reduceIte]
      ring
    have hne1 : 2 * LieAlgebra.Unitary.traceBilinForm (Fin 2) (Hlit 0) (Hlit 0) ≠ Ω ^ 2 := by
      rw [hnorm0]; dsimp only [Ω]; norm_num
      intro hpi2
      have : Real.pi ^ 2 = 1 / 4 := by linarith
      have : 2 ≤ Real.pi := Real.two_le_pi
      nlinarith
    refine ⟨hnorm0, hne1, fun hfalse ↦ ?_⟩
    have hEq := (hDeriv 0).unique hfalse
    have hU0 : constThetaKAKTraj T Θ₀ Φ 0 ∈ Matrix.unitaryGroup (Fin 2) ℂ := (hSU 0).1
    have hU0_inv : constThetaKAKTraj T Θ₀ Φ 0 * (constThetaKAKTraj T Θ₀ Φ 0)ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU0
    have hH_eq : constThetaHamGen T Θ₀ Φ 0 = Hlit 0 := by
      calc constThetaHamGen T Θ₀ Φ 0
          = (constThetaHamGen T Θ₀ Φ 0 * constThetaKAKTraj T Θ₀ Φ 0) *
              (constThetaKAKTraj T Θ₀ Φ 0)ᴴ := by
            rw [mul_assoc, hU0_inv, mul_one]
        _ = (Hlit 0 * constThetaKAKTraj T Θ₀ Φ 0) * (constThetaKAKTraj T Θ₀ Φ 0)ᴴ := by
            rw [hEq]
        _ = Hlit 0 := by rw [mul_assoc, hU0_inv, mul_one]
    have hN0 := hNorm 0
    rw [hH_eq] at hN0
    exact hne1 hN0

/-- **Appendix B typo writing `Θ ∈ k` instead of `Θ ∈ p` (`L1780`)**:
for `Θ = I • su3Lam 0 ∈ su3K_mat` and `X = I • su3Lam 1 ∈ su3K_mat`, `⁅Θ, X⁆ ∉ su3P_mat`. -/
theorem errata_L1780_theta_in_k :
    ¬ (∀ Θ X : Matrix (Fin 3) (Fin 3) ℂ,
      Θ ∈ su3K.map (LieAlgebra.Unitary.su (Fin 3)).incl →
      X ∈ su3K.map (LieAlgebra.Unitary.su (Fin 3)).incl →
      ⁅Θ, X⁆ ∈ su3P.map (LieAlgebra.Unitary.su (Fin 3)).incl.toLinearMap) := by
  intro h
  have hmem := h (I • su3Lam 0) (I • su3Lam 1)
    (su3K_mat_def ▸ I_smul_su3Lam_mem_su3K (Or.inl rfl))
    (su3K_mat_def ▸ I_smul_su3Lam_mem_su3K (Or.inr (Or.inl rfl)))
  rw [Submodule.mem_map] at hmem
  obtain ⟨y, hyP, hy_eq⟩ := hmem
  have h00 := (mem_su3P_iff_entries.mp hyP).1
  change (y : Matrix (Fin 3) (Fin 3) ℂ) = ⁅I • su3Lam 0, I • su3Lam 1⁆ at hy_eq
  rw [hy_eq] at h00
  have hbr : ⁅I • su3Lam 0, I • su3Lam 1⁆ 0 0 = -2 * I := by
    change ((I • su3Lam 0) * (I • su3Lam 1) - (I • su3Lam 1) * (I • su3Lam 0)) 0 0 = -2 * I
    simp [Matrix.mul_apply, su3Lam_apply]
    ring
  rw [hbr] at h00
  exact Complex.I_ne_zero (by linear_combination -h00 / 2)

end GeneralAndSU2Errata

end Papers.arxiv_2404_02358
