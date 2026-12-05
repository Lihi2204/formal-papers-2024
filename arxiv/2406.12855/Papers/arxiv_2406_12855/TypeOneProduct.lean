module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shou-Jyun Zou, "Moving frame and spin field
   representations of submanifolds in flat space", arXiv:2406.12855 (v1),
   https://arxiv.org/abs/2406.12855v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12855.Defs
public import Papers.arxiv_2406_12855.MovingFrameCalculus
public import Papers.arxiv_2406_12855.SpinFieldProduct
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Type 1 Spin Field Product Transformation (Section 3.1.2 & Appendix A)

This module formalizes the Type 1 product transformation
$\psi_1 = f + \sum_{\mu=0}^3 f^{\mu 5}\hat{e}_\mu\hat{e}_5$
(Section 3.1.2 and Appendix A of Shou-Jyun Zou, *Moving frame and spin field representations of
submanifolds in flat space*, `arXiv:2406.12855v1`), establishing the exact induced connection
$\omega'$, extrinsic curvature $H'$, and normal gauge field $A'$ for $\psi_1\psi_2$, together with
genuine-carrier counterexamples resolving the typographical coefficient and omitted-$H^{(1)}$
discrepancies in the printed formulas of Section 3.1.2 and Appendix A.

## Main declarations

- `type1SpinFieldOp`, `type1ProdOmega`, `type1ProdH`, `type1ProdA`,
  `type1SpinFieldOp_conj_killingBivector`, `type1SpinFieldOp_mul_solves_killingSpinEq`:
  exact Type 1 spin field conjugation and solution generation (retaining both $\omega^{(1)}$ and
  $H^{(1)}$).
- `type1Prod_omega_erratum_counterexample`, `type1Prod_H5_erratum_counterexample`,
  `type1Prod_H5_missing_H1_counterexample`, `type1Prod_Hi_erratum_counterexample`,
  `type1Prod_A5i_erratum_counterexample`: genuine-carrier counterexamples for the printed
  coefficient and omitted-$H^{(1)}$ discrepancies in Section 3.1.2 / Appendix A.

## Source correspondence

- `moving_frame_and_spin_field_representations_of_submainfolds.tex`
  Section 3.1.2 (lines 560–605) and Appendix A (lines 789–820), `arXiv:2406.12855v1`.

## Formalization notes

Five typographical discrepancies in the printed formulas of Section 3.1.2 / Appendix A are
documented and disproved via explicit counterexamples:
1. Printed $\omega'^{\mu\nu}_\alpha$ (lines 578, 813) restricts the coefficient of
   $\omega^{(2)\;\mu\nu}_\alpha$ to $f^2 + \sum_{\gamma \neq \mu,\nu} f_{\gamma 5} f^{\gamma 5}$
   while summing the $2\omega^{(2)}$ cross terms over all $\gamma$, omitting the $\gamma = \mu$
   and $\gamma = \nu$ diagonal terms from $\hat{e}_\gamma \hat{e}_\mu \hat{e}_\nu \hat{e}_\gamma$;
   the true coefficient is $f^2 + \sum_\gamma \eta_{\gamma\gamma}(f^{\gamma 5})^2$.
2. Printed $H'^{\mu 5}_\alpha$ (lines 585, 815) omits the $\gamma = \mu$ diagonal term, carries a
   spurious factor of $2$ on $\sum_{\gamma \neq \mu} f_{\gamma 5} f^{\gamma 5}$, and prints $4$
   instead of $2$ on the restricted $\gamma \neq \mu$ sum
   $\sum_{\gamma \neq \mu} H^{(2)}_{\alpha\gamma 5} f^{\gamma 5} f^{\mu 5}$.
3. Printed $H'^{\mu 5}_\alpha$ (line 585) also omits the additive term $H^{(1)\;\mu 5}_\alpha$
   present in lines 563 and 570 (`type1Prod_H5_missing_H1_counterexample`).
4. Printed $H'^{\mu i}_\alpha$ for $i \neq 5$ (lines 586, 816) omits the $\gamma = \mu$ diagonal
   term $-\eta_{\mu\mu}(f^{\mu 5})^2$ and prints $+2$ instead of $-2$ on the $\gamma \neq \mu$
   sum $\sum_{\gamma \neq \mu} H^{(2)\;i}_{\alpha\gamma} f^{\gamma}_{\;5} f^{\mu 5}$.
5. Printed $A'^{5i}_\alpha$ (lines 592, 818) carries a spurious factor of $2$ in
   $(f)^2 - 2\sum_\gamma f_{\gamma 5} f^{\gamma 5}$.
-/

namespace Papers.arxiv_2406_12855

open scoped BigOperators
open CliffordAlgebra

public section

private theorem eHat_mem_odd (I : Fin 10) : eHat I ∈ evenOdd minkowskiForm 1 := by
  rw [eHat_def]
  exact ι_mem_evenOdd_one minkowskiForm (Pi.single I 1)

private theorem eHat_mul_eHat_mem_even (I J : Fin 10) :
    eHat I * eHat J ∈ evenOdd minkowskiForm 0 := by
  have h1 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [← h1]
  exact evenOdd_mul_le minkowskiForm 1 1
    (Submodule.mul_mem_mul (eHat_mem_odd I) (eHat_mem_odd J))

/-! ### Section 3.1.2 & Appendix A: Type 1 Product Transformation -/

/-- Type 1 spin field operator $\psi_1 = f + \sum_{\mu=0}^3 f^{\mu 5}\hat{e}_\mu\hat{e}_5$
from Section 3.1.2 (where `normalIdx 1` is ambient direction $5$). -/
noncomputable def type1SpinFieldOp (f : ℝ) (f5 : Fin 4 → ℝ) : Cl19 :=
  algebraMap ℝ Cl19 f + ∑ mu : Fin 4, f5 mu • (eHat (tangentIdx mu) * eHat (normalIdx 1))

theorem type1SpinFieldOp_def (f : ℝ) (f5 : Fin 4 → ℝ) :
    type1SpinFieldOp f f5 =
      algebraMap ℝ Cl19 f +
        ∑ mu : Fin 4, f5 mu • (eHat (tangentIdx mu) * eHat (normalIdx 1)) := by
  unfold type1SpinFieldOp
  rfl

theorem type1SpinFieldOp_mem_even (f : ℝ) (f5 : Fin 4 → ℝ) :
    type1SpinFieldOp f f5 ∈ evenOdd minkowskiForm 0 := by
  rw [type1SpinFieldOp_def, Algebra.algebraMap_eq_smul_one]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (SetLike.one_mem_graded _))
    (Submodule.sum_mem _ fun mu _ ↦
      Submodule.smul_mem _ _ (eHat_mul_eHat_mem_even (tangentIdx mu) (normalIdx 1)))

theorem reverse_type1SpinFieldOp (f : ℝ) (f5 : Fin 4 → ℝ) :
    reverse (type1SpinFieldOp f f5) =
      algebraMap ℝ Cl19 f -
        ∑ mu : Fin 4, f5 mu • (eHat (tangentIdx mu) * eHat (normalIdx 1)) := by
  rw [type1SpinFieldOp_def, map_add, reverse.commutes, map_sum, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun mu _ ↦ ?_
  rw [map_smul, reverse_eHat_mul_eHat_of_ne (tangentIdx_ne_normalIdx mu 1), smul_neg]

private noncomputable def tangentVec (f5 : Fin 4 → ℝ) : Cl19 :=
  ∑ mu : Fin 4, f5 mu • eHat (tangentIdx mu)

private theorem tangentVec_mul_eHat5_eq (f5 : Fin 4 → ℝ) :
    tangentVec f5 * eHat (normalIdx 1) =
      ∑ mu : Fin 4, f5 mu • (eHat (tangentIdx mu) * eHat (normalIdx 1)) := by
  simp only [tangentVec, Finset.sum_mul, smul_mul_assoc]

private theorem tangentVec_comm_normal (f5 : Fin 4 → ℝ) (i : Fin 6) :
    tangentVec f5 * eHat (normalIdx i) = -(eHat (normalIdx i) * tangentVec f5) := by
  simp only [tangentVec, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun mu _ ↦ ?_
  rw [smul_mul_assoc, mul_smul_comm, eHat_mul_eHat_of_ne (tangentIdx_ne_normalIdx mu i), smul_neg]

private theorem tangentVec_mul_eHat_add_swap (f5 : Fin 4 → ℝ) (mu : Fin 4) :
    tangentVec f5 * eHat (tangentIdx mu) + eHat (tangentIdx mu) * tangentVec f5 =
      algebraMap ℝ Cl19 (2 * eta (tangentIdx mu) * f5 mu) := by
  simp only [tangentVec, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hterm : ∀ gamma : Fin 4,
      (f5 gamma • eHat (tangentIdx gamma)) * eHat (tangentIdx mu) +
        eHat (tangentIdx mu) * (f5 gamma • eHat (tangentIdx gamma)) =
      if gamma = mu then algebraMap ℝ Cl19 (2 * eta (tangentIdx mu) * f5 mu) else 0 := by
    intro gamma
    rw [smul_mul_assoc, mul_smul_comm, ← smul_add]
    by_cases hgm : gamma = mu
    · subst hgm
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), eHat_mul_self,
        Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_add,
        ← two_smul ℝ, smul_smul, smul_smul]
      congr 1; ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hgm),
        eHat_mul_eHat_add_swap_of_ne (tangentIdx_inj.ne.mpr hgm), smul_zero]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  simp

private theorem tangentVec_sq (f5 : Fin 4 → ℝ) :
    tangentVec f5 * tangentVec f5 =
      algebraMap ℝ Cl19 (∑ gamma : Fin 4, eta (tangentIdx gamma) * f5 gamma ^ 2) := by
  have h2 : (2 : ℝ) • (tangentVec f5 * tangentVec f5) =
      (2 : ℝ) • algebraMap ℝ Cl19 (∑ gamma : Fin 4, eta (tangentIdx gamma) * f5 gamma ^ 2) := by
    calc (2 : ℝ) • (tangentVec f5 * tangentVec f5)
        = ∑ mu : Fin 4, f5 mu •
            (tangentVec f5 * eHat (tangentIdx mu) + eHat (tangentIdx mu) * tangentVec f5) := by
            rw [two_smul]
            have h1 : tangentVec f5 * tangentVec f5 = ∑ mu : Fin 4, f5 mu •
                (tangentVec f5 * eHat (tangentIdx mu)) := by
              simp only [tangentVec, Finset.mul_sum, Algebra.mul_smul_comm]
            have h2' : tangentVec f5 * tangentVec f5 = ∑ mu : Fin 4, f5 mu •
                (eHat (tangentIdx mu) * tangentVec f5) := by
              simp only [tangentVec, Finset.sum_mul, Algebra.smul_mul_assoc]
            conv_lhs => arg 1; rw [h1]
            conv_lhs => arg 2; rw [h2']
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun mu _ ↦ (smul_add _ _ _).symm
      _ = ∑ mu : Fin 4, algebraMap ℝ Cl19 (2 * eta (tangentIdx mu) * f5 mu ^ 2) := by
            refine Finset.sum_congr rfl fun mu _ ↦ ?_
            rw [tangentVec_mul_eHat_add_swap, Algebra.algebraMap_eq_smul_one,
              Algebra.algebraMap_eq_smul_one, smul_smul]
            congr 1; ring
      _ = (2 : ℝ) •
            algebraMap ℝ Cl19 (∑ gamma : Fin 4, eta (tangentIdx gamma) * f5 gamma ^ 2) := by
            rw [← map_sum, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
              smul_smul, Finset.mul_sum]
            refine congrArg (· • (1 : Cl19)) (Finset.sum_congr rfl fun gamma _ ↦ by ring)
  exact smul_right_injective Cl19 two_ne_zero h2

theorem reverse_type1SpinFieldOp_mul_self (f : ℝ) (f5 : Fin 4 → ℝ) :
    reverse (type1SpinFieldOp f f5) * type1SpinFieldOp f f5 =
      algebraMap ℝ Cl19 (f ^ 2 + ∑ gamma : Fin 4, eta (tangentIdx gamma) * f5 gamma ^ 2) := by
  rw [reverse_type1SpinFieldOp, type1SpinFieldOp_def, ← tangentVec_mul_eHat5_eq]
  set V : Cl19 := tangentVec f5 * eHat (normalIdx 1)
  have hVsq : V * V =
      -algebraMap ℝ Cl19 (∑ gamma : Fin 4, eta (tangentIdx gamma) * f5 gamma ^ 2) := by
    have h1s : eHat (normalIdx 1) * eHat (normalIdx 1) = 1 := by simp
    have hcomm := neg_eq_iff_eq_neg.mp (tangentVec_comm_normal f5 1).symm
    calc (tangentVec f5 * eHat (normalIdx 1)) * (tangentVec f5 * eHat (normalIdx 1))
        = tangentVec f5 * (eHat (normalIdx 1) * tangentVec f5) * eHat (normalIdx 1) := by
            noncomm_ring
      _ = -(tangentVec f5 * tangentVec f5) * (eHat (normalIdx 1) * eHat (normalIdx 1)) := by
            rw [hcomm]; noncomm_ring
      _ = -algebraMap ℝ Cl19 (∑ gamma : Fin 4, eta (tangentIdx gamma) * f5 gamma ^ 2) := by
            rw [tangentVec_sq, h1s]; noncomm_ring
  calc (algebraMap ℝ Cl19 f - V) * (algebraMap ℝ Cl19 f + V)
      = algebraMap ℝ Cl19 f * algebraMap ℝ Cl19 f +
          (algebraMap ℝ Cl19 f * V - V * algebraMap ℝ Cl19 f) - V * V := by noncomm_ring
    _ = algebraMap ℝ Cl19 (f ^ 2 + ∑ gamma : Fin 4, eta (tangentIdx gamma) * f5 gamma ^ 2) := by
          rw [← map_mul, ← sq, Algebra.commutes, sub_self, hVsq, add_zero,
            sub_neg_eq_add, map_add]

private theorem tangentVec_mul_eHat_eq (f5 : Fin 4 → ℝ) (mu : Fin 4) :
    tangentVec f5 * eHat (tangentIdx mu) =
      -(eHat (tangentIdx mu) * tangentVec f5) +
        algebraMap ℝ Cl19 (2 * eta (tangentIdx mu) * f5 mu) := by
  have h := tangentVec_mul_eHat_add_swap f5 mu
  calc tangentVec f5 * eHat (tangentIdx mu)
      = (tangentVec f5 * eHat (tangentIdx mu) + eHat (tangentIdx mu) * tangentVec f5) -
          eHat (tangentIdx mu) * tangentVec f5 := by noncomm_ring
    _ = -(eHat (tangentIdx mu) * tangentVec f5) +
          algebraMap ℝ Cl19 (2 * eta (tangentIdx mu) * f5 mu) := by
        rw [h]; abel

private theorem tangentVec_conj_eHat (f5 : Fin 4 → ℝ) (mu : Fin 4) :
    tangentVec f5 * eHat (tangentIdx mu) * tangentVec f5 =
      -(∑ gamma : Fin 4, eta (tangentIdx gamma) * f5 gamma ^ 2) • eHat (tangentIdx mu) +
      (2 * eta (tangentIdx mu) * f5 mu) • tangentVec f5 := by
  calc tangentVec f5 * eHat (tangentIdx mu) * tangentVec f5
      = (-(eHat (tangentIdx mu) * tangentVec f5) +
          algebraMap ℝ Cl19 (2 * eta (tangentIdx mu) * f5 mu)) * tangentVec f5 := by
            rw [tangentVec_mul_eHat_eq]
    _ = -eHat (tangentIdx mu) * (tangentVec f5 * tangentVec f5) +
          algebraMap ℝ Cl19 (2 * eta (tangentIdx mu) * f5 mu) * tangentVec f5 := by noncomm_ring
    _ = -(∑ gamma : Fin 4, eta (tangentIdx gamma) * f5 gamma ^ 2) • eHat (tangentIdx mu) +
          (2 * eta (tangentIdx mu) * f5 mu) • tangentVec f5 := by
          rw [tangentVec_sq, ← Algebra.commutes, ← Algebra.smul_def, ← Algebra.smul_def]
          simp only [smul_neg, neg_smul]

private theorem tangentVec_conj_bivector (f5 : Fin 4 → ℝ) (mu nu : Fin 4) :
    tangentVec f5 * (eHat (tangentIdx mu) * eHat (tangentIdx nu)) * tangentVec f5 =
      (∑ gamma : Fin 4, eta (tangentIdx gamma) * f5 gamma ^ 2) •
        (eHat (tangentIdx mu) * eHat (tangentIdx nu)) -
      (2 * eta (tangentIdx nu) * f5 nu) • (eHat (tangentIdx mu) * tangentVec f5) +
      (2 * eta (tangentIdx mu) * f5 mu) • (eHat (tangentIdx nu) * tangentVec f5) := by
  calc tangentVec f5 * (eHat (tangentIdx mu) * eHat (tangentIdx nu)) * tangentVec f5
      = (tangentVec f5 * eHat (tangentIdx mu)) * eHat (tangentIdx nu) * tangentVec f5 := by
          noncomm_ring
    _ = -eHat (tangentIdx mu) * (tangentVec f5 * eHat (tangentIdx nu) * tangentVec f5) +
          algebraMap ℝ Cl19 (2 * eta (tangentIdx mu) * f5 mu) *
            (eHat (tangentIdx nu) * tangentVec f5) := by
          rw [tangentVec_mul_eHat_eq]; noncomm_ring
    _ = -eHat (tangentIdx mu) *
          (-(∑ gamma : Fin 4, eta (tangentIdx gamma) * f5 gamma ^ 2) • eHat (tangentIdx nu) +
            (2 * eta (tangentIdx nu) * f5 nu) • tangentVec f5) +
          (2 * eta (tangentIdx mu) * f5 mu) • (eHat (tangentIdx nu) * tangentVec f5) := by
          rw [tangentVec_conj_eHat, ← Algebra.smul_def]
    _ = (∑ gamma : Fin 4, eta (tangentIdx gamma) * f5 gamma ^ 2) •
          (eHat (tangentIdx mu) * eHat (tangentIdx nu)) -
        (2 * eta (tangentIdx nu) * f5 nu) • (eHat (tangentIdx mu) * tangentVec f5) +
        (2 * eta (tangentIdx mu) * f5 mu) • (eHat (tangentIdx nu) * tangentVec f5) := by
          rw [mul_add, mul_smul_comm, mul_smul_comm, neg_mul, smul_neg, neg_smul, neg_neg,
            sub_eq_add_neg, neg_mul, smul_neg]

private theorem sum_fin4_split_one (g : Fin 4 → ℝ) (mu : Fin 4) :
    ∑ gamma : Fin 4, g gamma = g mu + ∑ gamma : Fin 4, if gamma ≠ mu then g gamma else 0 := by
  classical
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ mu)]
  congr 1
  rw [← Finset.sum_subset (Finset.subset_univ _)]
  · exact Finset.sum_congr rfl fun gamma hg ↦ by simp [(Finset.mem_erase.mp hg).1]
  · intro gamma _ hg
    have hnot : ¬(gamma ≠ mu) := fun hgm ↦ hg (Finset.mem_erase.mpr ⟨hgm, Finset.mem_univ gamma⟩)
    simp [hnot]

/-- Exact induced tangent connection $\omega'^{\mu\nu}_\alpha$ under Type 1 spin field
multiplication (Section 3.1.2 / Appendix A, eq. (578), resolving the printed summation-range
discrepancy). -/
def type1ProdOmega
    (f : (Fin 4 → ℝ) → ℝ) (f5 : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (omega₁ omega₂ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (H₂ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ)
    (x : Fin 4 → ℝ) (alpha mu nu : Fin 4) : ℝ :=
  omega₁ x alpha mu nu +
    omega₂ x alpha mu nu * (f x ^ 2 + ∑ gamma : Fin 4, eta (tangentIdx gamma) * f5 x gamma ^ 2) +
    2 * (∑ gamma : Fin 4,
      eta (tangentIdx gamma) * omega₂ x alpha nu gamma * f5 x mu * f5 x gamma) -
    2 * (∑ gamma : Fin 4,
      eta (tangentIdx gamma) * omega₂ x alpha mu gamma * f5 x nu * f5 x gamma) +
    2 * H₂ x alpha mu 1 * (f x * f5 x nu) -
    2 * H₂ x alpha nu 1 * (f x * f5 x mu)

/-- Defining formula for `type1ProdOmega`. -/
theorem type1ProdOmega_def
    (f : (Fin 4 → ℝ) → ℝ) (f5 : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (omega₁ omega₂ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (H₂ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ)
    (x : Fin 4 → ℝ) (alpha mu nu : Fin 4) :
    type1ProdOmega f f5 omega₁ omega₂ H₂ x alpha mu nu =
      omega₁ x alpha mu nu +
        omega₂ x alpha mu nu *
          (f x ^ 2 + ∑ gamma : Fin 4, eta (tangentIdx gamma) * f5 x gamma ^ 2) +
        2 * (∑ gamma : Fin 4,
          eta (tangentIdx gamma) * omega₂ x alpha nu gamma * f5 x mu * f5 x gamma) -
        2 * (∑ gamma : Fin 4,
          eta (tangentIdx gamma) * omega₂ x alpha mu gamma * f5 x nu * f5 x gamma) +
        2 * H₂ x alpha mu 1 * (f x * f5 x nu) -
        2 * H₂ x alpha nu 1 * (f x * f5 x mu) := by
  unfold type1ProdOmega
  rfl

/-- Exact induced extrinsic curvature $H'^{\mu i}_\alpha$ under Type 1 spin field multiplication
(Section 3.1.2 / Appendix A, retaining the $H^{(1)\;\mu 5}_\alpha$ contribution from lines 563/570
and resolving the printed sign, factor, and diagonal-term discrepancies). -/
def type1ProdH
    (f : (Fin 4 → ℝ) → ℝ) (f5 : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (omega₂ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (H₁ H₂ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ)
    (A₂ : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ)
    (x : Fin 4 → ℝ) (alpha mu : Fin 4) (i : Fin 6) : ℝ :=
  if i = 1 then
    H₁ x alpha mu 1 +
      H₂ x alpha mu 1 *
        (f x ^ 2 + eta (tangentIdx mu) * f5 x mu ^ 2 -
          ∑ gamma : Fin 4,
            if gamma ≠ mu then eta (tangentIdx gamma) * f5 x gamma ^ 2 else 0) -
      2 * (∑ gamma : Fin 4, eta (tangentIdx gamma) * omega₂ x alpha mu gamma * f x * f5 x gamma) +
      2 * (∑ gamma : Fin 4,
        if gamma ≠ mu then eta (tangentIdx gamma) * H₂ x alpha gamma 1 * f5 x gamma * f5 x mu
        else 0)
  else
    H₂ x alpha mu i *
      (f x ^ 2 - eta (tangentIdx mu) * f5 x mu ^ 2 +
        ∑ gamma : Fin 4,
          if gamma ≠ mu then eta (tangentIdx gamma) * f5 x gamma ^ 2 else 0) +
      2 * A₂ x alpha 1 i * (f x * f5 x mu) -
      2 * (∑ gamma : Fin 4,
        if gamma ≠ mu then eta (tangentIdx gamma) * H₂ x alpha gamma i * f5 x gamma * f5 x mu
        else 0)

/-- Defining formula for `type1ProdH`. -/
theorem type1ProdH_def
    (f : (Fin 4 → ℝ) → ℝ) (f5 : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (omega₂ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (H₁ H₂ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ)
    (A₂ : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ)
    (x : Fin 4 → ℝ) (alpha mu : Fin 4) (i : Fin 6) :
    type1ProdH f f5 omega₂ H₁ H₂ A₂ x alpha mu i =
      if i = 1 then
        H₁ x alpha mu 1 +
          H₂ x alpha mu 1 *
            (f x ^ 2 + eta (tangentIdx mu) * f5 x mu ^ 2 -
              ∑ gamma : Fin 4,
                if gamma ≠ mu then eta (tangentIdx gamma) * f5 x gamma ^ 2 else 0) -
          2 * (∑ gamma : Fin 4,
            eta (tangentIdx gamma) * omega₂ x alpha mu gamma * f x * f5 x gamma) +
          2 * (∑ gamma : Fin 4,
            if gamma ≠ mu then eta (tangentIdx gamma) * H₂ x alpha gamma 1 * f5 x gamma * f5 x mu
            else 0)
      else
        H₂ x alpha mu i *
          (f x ^ 2 - eta (tangentIdx mu) * f5 x mu ^ 2 +
            ∑ gamma : Fin 4,
              if gamma ≠ mu then eta (tangentIdx gamma) * f5 x gamma ^ 2 else 0) +
          2 * A₂ x alpha 1 i * (f x * f5 x mu) -
          2 * (∑ gamma : Fin 4,
            if gamma ≠ mu then eta (tangentIdx gamma) * H₂ x alpha gamma i * f5 x gamma * f5 x mu
            else 0) := by
  unfold type1ProdH
  rfl

/-- Exact induced normal bundle gauge field $A'^{ij}_\alpha$ under Type 1 spin field
multiplication (Section 3.1.2 / Appendix A, resolving the printed factor-of-2 discrepancy). -/
def type1ProdA
    (f : (Fin 4 → ℝ) → ℝ) (f5 : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (H₂ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ)
    (A₂ : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ)
    (x : Fin 4 → ℝ) (alpha : Fin 4) (i j : Fin 6) : ℝ :=
  if i = 1 ∧ j = 1 then 0
  else if i = 1 then
    A₂ x alpha 1 j * (f x ^ 2 - ∑ gamma : Fin 4, eta (tangentIdx gamma) * f5 x gamma ^ 2) -
      2 * (∑ gamma : Fin 4, eta (tangentIdx gamma) * H₂ x alpha gamma j * f x * f5 x gamma)
  else if j = 1 then
    -(A₂ x alpha 1 i * (f x ^ 2 - ∑ gamma : Fin 4, eta (tangentIdx gamma) * f5 x gamma ^ 2) -
      2 * (∑ gamma : Fin 4, eta (tangentIdx gamma) * H₂ x alpha gamma i * f x * f5 x gamma))
  else
    A₂ x alpha i j

/-- Defining formula for `type1ProdA`. -/
theorem type1ProdA_def
    (f : (Fin 4 → ℝ) → ℝ) (f5 : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (H₂ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ)
    (A₂ : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ)
    (x : Fin 4 → ℝ) (alpha : Fin 4) (i j : Fin 6) :
    type1ProdA f f5 H₂ A₂ x alpha i j =
      if i = 1 ∧ j = 1 then 0
      else if i = 1 then
        A₂ x alpha 1 j * (f x ^ 2 - ∑ gamma : Fin 4, eta (tangentIdx gamma) * f5 x gamma ^ 2) -
          2 * (∑ gamma : Fin 4, eta (tangentIdx gamma) * H₂ x alpha gamma j * f x * f5 x gamma)
      else if j = 1 then
        -(A₂ x alpha 1 i * (f x ^ 2 - ∑ gamma : Fin 4, eta (tangentIdx gamma) * f5 x gamma ^ 2) -
          2 * (∑ gamma : Fin 4, eta (tangentIdx gamma) * H₂ x alpha gamma i * f x * f5 x gamma))
      else
        A₂ x alpha i j := by
  unfold type1ProdA
  rfl

private theorem type1Bivector_comm_killingBivector
    {omega₂ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {H₂ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ}
    {A₂ : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ}
    (homega₂ : ∀ x alpha mu nu, omega₂ x alpha mu nu = -omega₂ x alpha nu mu)
    (hA₂ : ∀ x alpha i j, A₂ x alpha i j = -A₂ x alpha j i)
    (x : Fin 4 → ℝ) (alpha gamma : Fin 4) :
    (eHat (tangentIdx gamma) * eHat (normalIdx 1)) * killingBivector omega₂ H₂ A₂ x alpha -
      killingBivector omega₂ H₂ A₂ x alpha * (eHat (tangentIdx gamma) * eHat (normalIdx 1)) =
      -(∑ mu : Fin 4, H₂ x alpha mu 1 • (eHat (tangentIdx gamma) * eHat (tangentIdx mu))) +
      (∑ sigma : Fin 4, (eta (tangentIdx gamma) * omega₂ x alpha gamma sigma) •
        (eHat (tangentIdx sigma) * eHat (normalIdx 1))) +
      (∑ j : Fin 6, A₂ x alpha 1 j • (eHat (tangentIdx gamma) * eHat (normalIdx j))) +
      (∑ j : Fin 6, (eta (tangentIdx gamma) * H₂ x alpha gamma j) •
        (eHat (normalIdx j) * eHat (normalIdx 1))) := by
  have hsplit : (eHat (tangentIdx gamma) * eHat (normalIdx 1)) *
      killingBivector omega₂ H₂ A₂ x alpha -
      killingBivector omega₂ H₂ A₂ x alpha *
        (eHat (tangentIdx gamma) * eHat (normalIdx 1)) =
      eHat (tangentIdx gamma) *
        (eHat (normalIdx 1) * killingBivector omega₂ H₂ A₂ x alpha -
          killingBivector omega₂ H₂ A₂ x alpha * eHat (normalIdx 1)) +
      (eHat (tangentIdx gamma) * killingBivector omega₂ H₂ A₂ x alpha -
        killingBivector omega₂ H₂ A₂ x alpha * eHat (tangentIdx gamma)) *
        eHat (normalIdx 1) := by noncomm_ring
  rw [hsplit, eHat_normal_comm_killingBivector hA₂, eHat_tangent_comm_killingBivector homega₂,
    mul_add, add_mul, mul_neg, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  simp only [mul_smul_comm, smul_mul_assoc]; abel

private theorem type1_comm_killingBivector
    (f : (Fin 4 → ℝ) → ℝ) (f5 : (Fin 4 → ℝ) → Fin 4 → ℝ)
    {omega₂ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {H₂ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ}
    {A₂ : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ}
    (homega₂ : ∀ x alpha mu nu, omega₂ x alpha mu nu = -omega₂ x alpha nu mu)
    (hA₂ : ∀ x alpha i j, A₂ x alpha i j = -A₂ x alpha j i)
    (x : Fin 4 → ℝ) (alpha : Fin 4) :
    f x • ((tangentVec (f5 x) * eHat (normalIdx 1)) * killingBivector omega₂ H₂ A₂ x alpha -
        killingBivector omega₂ H₂ A₂ x alpha * (tangentVec (f5 x) * eHat (normalIdx 1))) =
      ((1 / 4 : ℝ) • ∑ mu : Fin 4, ∑ nu : Fin 4,
        (2 * H₂ x alpha mu 1 * (f x * f5 x nu) - 2 * H₂ x alpha nu 1 * (f x * f5 x mu)) •
          (eHat (tangentIdx mu) * eHat (tangentIdx nu))) +
      ((1 / 2 : ℝ) • ∑ mu : Fin 4, ∑ i : Fin 6,
        (if i = 1 then
          -2 * (∑ gamma : Fin 4,
            eta (tangentIdx gamma) * omega₂ x alpha mu gamma * f x * f5 x gamma)
         else
          2 * A₂ x alpha 1 i * (f x * f5 x mu)) •
          (eHat (tangentIdx mu) * eHat (normalIdx i))) +
      ((1 / 4 : ℝ) • ∑ i : Fin 6, ∑ j : Fin 6,
        (if i = 1 ∧ j = 1 then 0
         else if i = 1 then
          -2 * (∑ gamma : Fin 4, eta (tangentIdx gamma) * H₂ x alpha gamma j * f x * f5 x gamma)
         else if j = 1 then
          2 * (∑ gamma : Fin 4, eta (tangentIdx gamma) * H₂ x alpha gamma i * f x * f5 x gamma)
         else 0) •
          (eHat (normalIdx i) * eHat (normalIdx j))) := by
  classical
  have h1s : eHat (normalIdx 1) * eHat (normalIdx 1) = 1 := by simp
  have hV : (tangentVec (f5 x) * eHat (normalIdx 1)) * killingBivector omega₂ H₂ A₂ x alpha -
      killingBivector omega₂ H₂ A₂ x alpha * (tangentVec (f5 x) * eHat (normalIdx 1)) =
      ∑ gamma : Fin 4, f5 x gamma •
        ((eHat (tangentIdx gamma) * eHat (normalIdx 1)) *
          killingBivector omega₂ H₂ A₂ x alpha -
          killingBivector omega₂ H₂ A₂ x alpha *
            (eHat (tangentIdx gamma) * eHat (normalIdx 1))) := by
    simp only [tangentVec, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun gamma _ ↦ by
      rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← smul_sub]
  rw [hV]
  simp_rw [type1Bivector_comm_killingBivector homega₂ hA₂ x alpha]
  simp only [smul_add, Finset.sum_add_distrib, Finset.smul_sum]
  have ht1 : (∑ gamma : Fin 4, f x • (f5 x gamma •
        -(∑ mu : Fin 4, H₂ x alpha mu 1 •
          (eHat (tangentIdx gamma) * eHat (tangentIdx mu))))) =
      ((1 / 4 : ℝ) • ∑ mu : Fin 4, ∑ nu : Fin 4,
        (2 * H₂ x alpha mu 1 * (f x * f5 x nu) -
          2 * H₂ x alpha nu 1 * (f x * f5 x mu)) •
          (eHat (tangentIdx mu) * eHat (tangentIdx nu))) -
      (∑ gamma : Fin 4, (eta (tangentIdx gamma) * H₂ x alpha gamma 1 * f x * f5 x gamma) •
        (1 : Cl19)) := by
    simp only [smul_neg, Finset.sum_neg_distrib, Finset.smul_sum, smul_smul, sub_smul,
      Finset.sum_sub_distrib]
    have ha : ((1 / 4 : ℝ) • ∑ mu : Fin 4, ∑ nu : Fin 4,
        (2 * H₂ x alpha mu 1 * (f x * f5 x nu)) •
          (eHat (tangentIdx mu) * eHat (tangentIdx nu))) =
        (∑ gamma : Fin 4,
          (eta (tangentIdx gamma) * H₂ x alpha gamma 1 * f x * f5 x gamma) • (1 : Cl19)) -
        ((1 / 2 : ℝ) • ∑ gamma : Fin 4, ∑ mu : Fin 4,
          (f x * (f5 x gamma * H₂ x alpha mu 1)) •
            (eHat (tangentIdx gamma) * eHat (tangentIdx mu))) := by
      rw [Finset.sum_comm, sub_eq_add_neg, ← neg_smul, Finset.smul_sum, Finset.smul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun gamma _ ↦ ?_
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ gamma),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ gamma), smul_add]
      have hdiag : (1 / 4 : ℝ) • ((2 * H₂ x alpha gamma 1 * (f x * f5 x gamma)) •
          (eHat (tangentIdx gamma) * eHat (tangentIdx gamma))) =
          (eta (tangentIdx gamma) * H₂ x alpha gamma 1 * f x * f5 x gamma) • (1 : Cl19) +
          (-(1 / 2 : ℝ)) • ((f x * (f5 x gamma * H₂ x alpha gamma 1)) •
            (eHat (tangentIdx gamma) * eHat (tangentIdx gamma))) := by
        rw [eHat_mul_self, Algebra.algebraMap_eq_smul_one, smul_smul, smul_smul, smul_smul,
          smul_smul, ← add_smul]
        exact congrArg (· • (1 : Cl19)) (by ring)
      rw [hdiag, add_assoc]
      congr 1
      have htail : (1 / 4 : ℝ) • ∑ mu ∈ Finset.univ.erase gamma,
            (2 * H₂ x alpha mu 1 * (f x * f5 x gamma)) •
              (eHat (tangentIdx mu) * eHat (tangentIdx gamma)) =
          (-(1 / 2 : ℝ)) • ∑ mu ∈ Finset.univ.erase gamma,
            (f x * (f5 x gamma * H₂ x alpha mu 1)) •
              (eHat (tangentIdx gamma) * eHat (tangentIdx mu)) := by
        rw [Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun mu hmu ↦ ?_
        have hgm : gamma ≠ mu := Ne.symm (Finset.mem_erase.mp hmu).1
        rw [eHat_mul_eHat_of_ne (tangentIdx_inj.ne.mpr hgm), smul_neg, ← neg_smul, smul_smul,
          smul_smul]
        exact congrArg (· • _) (by ring)
      rw [htail, ← smul_add]
    have hb : ((1 / 4 : ℝ) • ∑ mu : Fin 4, ∑ nu : Fin 4,
        (2 * H₂ x alpha nu 1 * (f x * f5 x mu)) •
          (eHat (tangentIdx mu) * eHat (tangentIdx nu))) =
        (1 / 2 : ℝ) • ∑ gamma : Fin 4, ∑ mu : Fin 4,
          (f x * (f5 x gamma * H₂ x alpha mu 1)) •
            (eHat (tangentIdx gamma) * eHat (tangentIdx mu)) := by
      simp only [Finset.smul_sum, smul_smul]
      exact Finset.sum_congr rfl fun gamma _ ↦ Finset.sum_congr rfl fun mu _ ↦
        congrArg (· • _) (by ring)
    rw [smul_sub, ha, hb]
    set X := ∑ gamma : Fin 4,
      (eta (tangentIdx gamma) * H₂ x alpha gamma 1 * f x * f5 x gamma) • (1 : Cl19)
    set Y := (1 / 2 : ℝ) • ∑ gamma : Fin 4, ∑ mu : Fin 4,
      (f x * (f5 x gamma * H₂ x alpha mu 1)) • (eHat (tangentIdx gamma) * eHat (tangentIdx mu))
    have htwoY : Y + Y = ∑ gamma : Fin 4, ∑ mu : Fin 4,
        (f x * (f5 x gamma * H₂ x alpha mu 1)) •
          (eHat (tangentIdx gamma) * eHat (tangentIdx mu)) := by
      simp only [Y, ← two_smul ℝ, smul_smul]; norm_num
    rw [← htwoY]; abel
  have ht2 : (∑ gamma : Fin 4, f x • (f5 x gamma •
        ∑ sigma : Fin 4, (eta (tangentIdx gamma) * omega₂ x alpha gamma sigma) •
          (eHat (tangentIdx sigma) * eHat (normalIdx 1)))) +
      (∑ gamma : Fin 4, f x • (f5 x gamma •
        ∑ j : Fin 6, A₂ x alpha 1 j • (eHat (tangentIdx gamma) * eHat (normalIdx j)))) =
      (1 / 2 : ℝ) • ∑ mu : Fin 4, ∑ i : Fin 6,
        (if i = 1 then
          -2 * (∑ gamma : Fin 4,
            eta (tangentIdx gamma) * omega₂ x alpha mu gamma * f x * f5 x gamma)
         else 2 * A₂ x alpha 1 i * (f x * f5 x mu)) •
          (eHat (tangentIdx mu) * eHat (normalIdx i)) := by
    have ht2a : (∑ gamma : Fin 4, f x • (f5 x gamma •
        ∑ sigma : Fin 4, (eta (tangentIdx gamma) * omega₂ x alpha gamma sigma) •
          (eHat (tangentIdx sigma) * eHat (normalIdx 1)))) =
        (1 / 2 : ℝ) • ∑ mu : Fin 4,
          (-2 * (∑ gamma : Fin 4,
            eta (tangentIdx gamma) * omega₂ x alpha mu gamma * f x * f5 x gamma)) •
            (eHat (tangentIdx mu) * eHat (normalIdx 1)) := by
      simp only [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun mu _ ↦ ?_
      simp only [Finset.mul_sum, Finset.sum_smul]
      exact Finset.sum_congr rfl fun gamma _ ↦ by
        rw [homega₂ x alpha gamma mu]; exact congrArg (· • _) (by ring)
    have ht2b : (∑ gamma : Fin 4, f x • (f5 x gamma •
        ∑ j : Fin 6, A₂ x alpha 1 j • (eHat (tangentIdx gamma) * eHat (normalIdx j)))) =
        (1 / 2 : ℝ) • ∑ mu : Fin 4, ∑ i : Fin 6,
          (if i = 1 then 0 else 2 * A₂ x alpha 1 i * (f x * f5 x mu)) •
            (eHat (tangentIdx mu) * eHat (normalIdx i)) := by
      simp only [Finset.smul_sum]
      refine Finset.sum_congr rfl fun mu _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i = 1
      · subst hi; have hA0 : A₂ x alpha 1 1 = 0 := by have := hA₂ x alpha 1 1; linarith
        simp [hA0]
      · simp only [hi, ↓reduceIte, smul_smul]; exact congrArg (· • _) (by ring)
    rw [ht2a, ht2b, ← smul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun mu _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : Fin 6)),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : Fin 6))]
    simp only [↓reduceIte, zero_smul, zero_add]
    congr 1
  have ht3 : (∑ gamma : Fin 4, f x • (f5 x gamma •
        ∑ j : Fin 6, (eta (tangentIdx gamma) * H₂ x alpha gamma j) •
          (eHat (normalIdx j) * eHat (normalIdx 1)))) =
      (∑ gamma : Fin 4, (eta (tangentIdx gamma) * H₂ x alpha gamma 1 * f x * f5 x gamma) •
        (1 : Cl19)) +
      ((1 / 4 : ℝ) • ∑ i : Fin 6, ∑ j : Fin 6,
        (if i = 1 ∧ j = 1 then 0
         else if i = 1 then
          -2 * (∑ gamma : Fin 4, eta (tangentIdx gamma) * H₂ x alpha gamma j * f x * f5 x gamma)
         else if j = 1 then
          2 * (∑ gamma : Fin 4, eta (tangentIdx gamma) * H₂ x alpha gamma i * f x * f5 x gamma)
         else 0) •
          (eHat (normalIdx i) * eHat (normalIdx j))) := by
    have h1 : (∑ gamma : Fin 4, f x • (f5 x gamma •
          ∑ j : Fin 6, (eta (tangentIdx gamma) * H₂ x alpha gamma j) •
            (eHat (normalIdx j) * eHat (normalIdx 1)))) =
        (∑ gamma : Fin 4, (eta (tangentIdx gamma) * H₂ x alpha gamma 1 * f x * f5 x gamma) •
          (1 : Cl19)) +
        ∑ j ∈ Finset.univ.erase (1 : Fin 6),
          (-(∑ gamma : Fin 4, eta (tangentIdx gamma) * H₂ x alpha gamma j * f x * f5 x gamma)) •
            (eHat (normalIdx 1) * eHat (normalIdx j)) := by
      simp only [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : Fin 6))]
      simp only [h1s]; congr 1
      · exact Finset.sum_congr rfl fun gamma _ ↦ congrArg (· • (1 : Cl19)) (by ring)
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj1 : j ≠ 1 := (Finset.mem_erase.mp hj).1
        simp only [neg_smul, Finset.sum_smul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun gamma _ ↦ ?_
        rw [eHat_mul_eHat_of_ne (normalIdx_inj.ne.mpr hj1), smul_neg, neg_inj]
        exact congrArg (· • _) (by ring)
    rw [h1]; congr 1
    let C : Fin 6 → Fin 6 → ℝ := fun i j ↦
      if i = 1 ∧ j = 1 then 0
      else if i = 1 then
        -2 * (∑ gamma : Fin 4, eta (tangentIdx gamma) * H₂ x alpha gamma j * f x * f5 x gamma)
      else if j = 1 then
        2 * (∑ gamma : Fin 4, eta (tangentIdx gamma) * H₂ x alpha gamma i * f x * f5 x gamma)
      else 0
    change _ = (1 / 4 : ℝ) •
        ∑ i : Fin 6, ∑ j : Fin 6, C i j • (eHat (normalIdx i) * eHat (normalIdx j))
    have hother : ∑ i ∈ Finset.univ.erase (1 : Fin 6), ∑ j : Fin 6,
        C i j • (eHat (normalIdx i) * eHat (normalIdx j)) =
        ∑ j ∈ Finset.univ.erase (1 : Fin 6), C 1 j • (eHat (normalIdx 1) * eHat (normalIdx j)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : j ≠ 1 := (Finset.mem_erase.mp hj).1
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : Fin 6))]
      have hrest : ∑ k ∈ Finset.univ.erase (1 : Fin 6),
          C j k • (eHat (normalIdx j) * eHat (normalIdx k)) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by simp [C, hj1, (Finset.mem_erase.mp hk).1]
      rw [hrest, add_zero]
      simp only [C, hj1, false_and, ↓reduceIte, and_false,
        eHat_mul_eHat_of_ne (normalIdx_inj.ne.mpr hj1), smul_neg, ← neg_smul]
      exact congrArg (· • _) (by ring)
    have hrow1 : ∑ j : Fin 6, C 1 j • (eHat (normalIdx 1) * eHat (normalIdx j)) =
        ∑ j ∈ Finset.univ.erase (1 : Fin 6), C 1 j • (eHat (normalIdx 1) * eHat (normalIdx j)) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : Fin 6))]; simp [C]
    rw [← Finset.add_sum_erase Finset.univ
        (fun i ↦ ∑ j : Fin 6, C i j • (eHat (normalIdx i) * eHat (normalIdx j)))
        (Finset.mem_univ (1 : Fin 6)),
      hrow1, hother, ← two_smul ℝ, smul_smul, show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : j ≠ 1 := (Finset.mem_erase.mp hj).1
    simp only [C, hj1, and_false, ↓reduceIte, smul_smul]
    exact congrArg (· • _) (by ring)
  simp only [Finset.smul_sum, smul_smul, mul_assoc] at ht1 ht2 ht3 ⊢
  conv_lhs =>
    rw [show ∀ a b c d : Cl19, ((a + b) + c) + d = (a + (b + c)) + d from fun _ _ _ _ ↦ by abel]
  rw [ht1, ht2, ht3]
  abel

private theorem type1_quad_killingBivector
    (f5 : (Fin 4 → ℝ) → Fin 4 → ℝ)
    {omega₂ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {H₂ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ}
    {A₂ : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ}
    (homega₂ : ∀ x alpha mu nu, omega₂ x alpha mu nu = -omega₂ x alpha nu mu)
    (hA₂ : ∀ x alpha i j, A₂ x alpha i j = -A₂ x alpha j i)
    (x : Fin 4 → ℝ) (alpha : Fin 4) :
    -((tangentVec (f5 x) * eHat (normalIdx 1)) * killingBivector omega₂ H₂ A₂ x alpha *
        (tangentVec (f5 x) * eHat (normalIdx 1))) =
      ((1 / 4 : ℝ) • ∑ mu : Fin 4, ∑ nu : Fin 4,
        (omega₂ x alpha mu nu * (∑ gamma : Fin 4, eta (tangentIdx gamma) * f5 x gamma ^ 2) +
          2 * (∑ gamma : Fin 4,
            eta (tangentIdx gamma) * omega₂ x alpha nu gamma * f5 x mu * f5 x gamma) -
          2 * (∑ gamma : Fin 4,
            eta (tangentIdx gamma) * omega₂ x alpha mu gamma * f5 x nu * f5 x gamma)) •
          (eHat (tangentIdx mu) * eHat (tangentIdx nu))) +
      ((1 / 2 : ℝ) • ∑ mu : Fin 4, ∑ i : Fin 6,
        (if i = 1 then
          H₂ x alpha mu 1 *
            (eta (tangentIdx mu) * f5 x mu ^ 2 -
              ∑ gamma : Fin 4,
                if gamma ≠ mu then eta (tangentIdx gamma) * f5 x gamma ^ 2 else 0) +
          2 * (∑ gamma : Fin 4,
            if gamma ≠ mu then eta (tangentIdx gamma) * H₂ x alpha gamma 1 * f5 x gamma * f5 x mu
            else 0)
         else
          H₂ x alpha mu i *
            (-eta (tangentIdx mu) * f5 x mu ^ 2 +
              ∑ gamma : Fin 4,
                if gamma ≠ mu then eta (tangentIdx gamma) * f5 x gamma ^ 2 else 0) -
          2 * (∑ gamma : Fin 4,
            if gamma ≠ mu then eta (tangentIdx gamma) * H₂ x alpha gamma i * f5 x gamma * f5 x mu
            else 0)) •
          (eHat (tangentIdx mu) * eHat (normalIdx i))) +
      ((1 / 4 : ℝ) • ∑ i : Fin 6, ∑ j : Fin 6,
        (if i = 1 ∧ j = 1 then 0
         else if i = 1 then
          -A₂ x alpha 1 j * (∑ gamma : Fin 4, eta (tangentIdx gamma) * f5 x gamma ^ 2)
         else if j = 1 then
          A₂ x alpha 1 i * (∑ gamma : Fin 4, eta (tangentIdx gamma) * f5 x gamma ^ 2)
         else
          A₂ x alpha i j * (∑ gamma : Fin 4, eta (tangentIdx gamma) * f5 x gamma ^ 2)) •
          (eHat (normalIdx i) * eHat (normalIdx j))) := by
  classical
  set w : Cl19 := tangentVec (f5 x)
  set V : Cl19 := w * eHat (normalIdx 1)
  set S : ℝ := ∑ gamma : Fin 4, eta (tangentIdx gamma) * f5 x gamma ^ 2
  have h1s : eHat (normalIdx 1) * eHat (normalIdx 1) = 1 := by simp
  have hw_sq : w * w = algebraMap ℝ Cl19 S := tangentVec_sq (f5 x)
  have hw_e5 : w * eHat (normalIdx 1) = -(eHat (normalIdx 1) * w) :=
    tangentVec_comm_normal (f5 x) 1
  have hswap {a b : Cl19} (h : a = -b) : b = -a := neg_eq_iff_eq_neg.mp h.symm
  have he5w : eHat (normalIdx 1) * w = -(w * eHat (normalIdx 1)) := hswap hw_e5
  conv_lhs => simp only [killingBivector_def, mul_add, add_mul, neg_add]
  have hb1 : -(V * ((1 / 4 : ℝ) • ∑ mu : Fin 4, ∑ nu : Fin 4,
        omega₂ x alpha mu nu • (eHat (tangentIdx mu) * eHat (tangentIdx nu))) * V) =
      (1 / 4 : ℝ) • ∑ mu : Fin 4, ∑ nu : Fin 4,
        (omega₂ x alpha mu nu * (∑ gamma : Fin 4, eta (tangentIdx gamma) * f5 x gamma ^ 2) +
          2 * (∑ gamma : Fin 4,
            eta (tangentIdx gamma) * omega₂ x alpha nu gamma * f5 x mu * f5 x gamma) -
          2 * (∑ gamma : Fin 4,
            eta (tangentIdx gamma) * omega₂ x alpha mu gamma * f5 x nu * f5 x gamma)) •
          (eHat (tangentIdx mu) * eHat (tangentIdx nu)) := by
    have hconj_mn (mu nu : Fin 4) :
        -(V * (eHat (tangentIdx mu) * eHat (tangentIdx nu)) * V) =
          S • (eHat (tangentIdx mu) * eHat (tangentIdx nu)) -
          (2 * eta (tangentIdx nu) * f5 x nu) • (eHat (tangentIdx mu) * w) +
          (2 * eta (tangentIdx mu) * f5 x mu) • (eHat (tangentIdx nu) * w) := by
      have hm := eHat_mul_eHat_of_ne (normalIdx_ne_tangentIdx 1 mu)
      have hn := eHat_mul_eHat_of_ne (normalIdx_ne_tangentIdx 1 nu)
      calc -(V * (eHat (tangentIdx mu) * eHat (tangentIdx nu)) * V)
          = -(w * (eHat (normalIdx 1) * eHat (tangentIdx mu)) * eHat (tangentIdx nu) *
              w * eHat (normalIdx 1)) := by simp only [V]; noncomm_ring
        _ = w * eHat (tangentIdx mu) * (eHat (normalIdx 1) * eHat (tangentIdx nu)) *
              w * eHat (normalIdx 1) := by rw [hm]; noncomm_ring
        _ = -w * (eHat (tangentIdx mu) * eHat (tangentIdx nu)) * (eHat (normalIdx 1) * w) *
              eHat (normalIdx 1) := by rw [hn]; noncomm_ring
        _ = (w * (eHat (tangentIdx mu) * eHat (tangentIdx nu)) * w) *
              (eHat (normalIdx 1) * eHat (normalIdx 1)) := by rw [he5w]; noncomm_ring
        _ = _ := by rw [h1s, mul_one]; exact tangentVec_conj_bivector (f5 x) mu nu
    simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
      ← Finset.sum_neg_distrib, ← smul_neg]
    congr 1
    have hinner (mu nu : Fin 4) :
        omega₂ x alpha mu nu • -(V * (eHat (tangentIdx mu) * eHat (tangentIdx nu)) * V) =
          (omega₂ x alpha mu nu * S) • (eHat (tangentIdx mu) * eHat (tangentIdx nu)) +
          (-(2 * eta (tangentIdx nu) * omega₂ x alpha mu nu * f5 x nu) •
            (eHat (tangentIdx mu) * w) +
          (2 * eta (tangentIdx mu) * omega₂ x alpha mu nu * f5 x mu) •
            (eHat (tangentIdx nu) * w)) := by
      rw [hconj_mn, smul_add, smul_sub, smul_smul, smul_smul, smul_smul, sub_eq_add_neg, add_assoc]
      congr 1; congr 1
      · rw [← neg_smul]; exact congrArg (· • _) (by ring)
      · exact congrArg (· • _) (by ring)
    simp_rw [hinner, Finset.sum_add_distrib]
    have hcross1 : (∑ mu : Fin 4, ∑ nu : Fin 4,
        -(2 * eta (tangentIdx nu) * omega₂ x alpha mu nu * f5 x nu) •
          (eHat (tangentIdx mu) * w)) =
        ∑ mu : Fin 4, ∑ nu : Fin 4,
          (-(2 * ∑ gamma : Fin 4,
            eta (tangentIdx gamma) * omega₂ x alpha mu gamma * f5 x nu * f5 x gamma)) •
            (eHat (tangentIdx mu) * eHat (tangentIdx nu)) := by
      refine Finset.sum_congr rfl fun mu _ ↦ ?_
      simp only [w, tangentVec, Finset.mul_sum, mul_smul_comm, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun nu _ ↦ ?_
      rw [← Finset.sum_neg_distrib, Finset.sum_smul]
      exact Finset.sum_congr rfl fun gamma _ ↦ congrArg (· • _) (by ring)
    have hcross2 : (∑ mu : Fin 4, ∑ nu : Fin 4,
        (2 * eta (tangentIdx mu) * omega₂ x alpha mu nu * f5 x mu) •
          (eHat (tangentIdx nu) * w)) =
        ∑ mu : Fin 4, ∑ nu : Fin 4,
          (2 * ∑ gamma : Fin 4,
            eta (tangentIdx gamma) * omega₂ x alpha nu gamma * f5 x mu * f5 x gamma) •
            (eHat (tangentIdx mu) * eHat (tangentIdx nu)) := by
      let c : Fin 4 → Fin 4 → ℝ := fun mu nu ↦ 2 * ∑ gamma : Fin 4,
        eta (tangentIdx gamma) * omega₂ x alpha nu gamma * f5 x mu * f5 x gamma
      let D : Fin 4 → Fin 4 → ℝ := fun mu gamma ↦ eta (tangentIdx mu) * eta (tangentIdx gamma) *
        omega₂ x alpha mu gamma * f5 x mu * f5 x gamma
      have h2_eq_1 : (∑ mu : Fin 4, ∑ nu : Fin 4, (2 * eta (tangentIdx mu) * omega₂ x alpha mu nu *
          f5 x mu) • (eHat (tangentIdx nu) * w)) = ∑ mu : Fin 4, ∑ nu : Fin 4,
            (-c nu mu) • (eHat (tangentIdx mu) * eHat (tangentIdx nu)) := by
        dsimp only [c]; rw [← hcross1, Finset.sum_comm]
        exact Finset.sum_congr rfl fun mu _ ↦ Finset.sum_congr rfl fun nu _ ↦ by
          rw [homega₂ x alpha nu mu]; exact congrArg (· • _) (by ring)
      have hdiag : (∑ mu : Fin 4, ∑ gamma : Fin 4, D mu gamma) = 0 := by
        have hneg : (∑ mu : Fin 4, ∑ gamma : Fin 4, D mu gamma) =
            -(∑ mu : Fin 4, ∑ gamma : Fin 4, D mu gamma) := calc
          ∑ mu : Fin 4, ∑ gamma : Fin 4, D mu gamma
              = ∑ gamma : Fin 4, ∑ mu : Fin 4, D mu gamma := Finset.sum_comm
          _ = ∑ gamma : Fin 4, ∑ mu : Fin 4, (-D gamma mu) :=
              Finset.sum_congr rfl fun gamma _ ↦ Finset.sum_congr rfl fun mu _ ↦ by
                dsimp only [D]; rw [homega₂ x alpha mu gamma]; ring
          _ = -(∑ gamma : Fin 4, ∑ mu : Fin 4, D gamma mu) := by
              simp only [Finset.sum_neg_distrib]
        linarith
      have hsplit (mu : Fin 4) :
          (∑ nu : Fin 4, (-c mu nu) • (eHat (tangentIdx nu) * eHat (tangentIdx mu))) -
          (∑ nu : Fin 4, c mu nu • (eHat (tangentIdx mu) * eHat (tangentIdx nu))) =
          ((-4 : ℝ) * ∑ gamma : Fin 4, D mu gamma) • (1 : Cl19) := by
        rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ mu),
          Finset.sum_eq_zero fun nu hnu ↦ by
            rw [eHat_mul_eHat_of_ne (tangentIdx_inj.ne.mpr (Finset.mem_erase.mp hnu).1),
              smul_neg, neg_smul, neg_neg, sub_self],
          add_zero, eHat_mul_self, Algebra.algebraMap_eq_smul_one, smul_smul, smul_smul,
          ← sub_smul]
        refine congrArg (· • (1 : Cl19)) ?_
        simp only [c, D, neg_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun gamma _ ↦ by ring
      refine eq_of_sub_eq_zero ?_
      rw [h2_eq_1]
      change (∑ mu : Fin 4, ∑ nu : Fin 4,
          (-c nu mu) • (eHat (tangentIdx mu) * eHat (tangentIdx nu))) -
        (∑ mu : Fin 4, ∑ nu : Fin 4,
          c mu nu • (eHat (tangentIdx mu) * eHat (tangentIdx nu))) = 0
      conv_lhs => arg 1; rw [Finset.sum_comm]
      rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun mu _ ↦ hsplit mu,
        ← Finset.sum_smul, ← Finset.mul_sum, hdiag, mul_zero, zero_smul]
    rw [hcross1, hcross2, ← add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun mu _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun nu _ ↦ ?_
    rw [← add_smul, ← add_smul]; congr 1
    dsimp only [S]; simp only [Finset.mul_sum]; ring
  have hb2 : -(V * ((1 / 2 : ℝ) • ∑ mu : Fin 4, ∑ i : Fin 6,
        H₂ x alpha mu i • (eHat (tangentIdx mu) * eHat (normalIdx i))) * V) =
      (1 / 2 : ℝ) • ∑ mu : Fin 4, ∑ i : Fin 6,
        (if i = 1 then
          H₂ x alpha mu 1 *
            (eta (tangentIdx mu) * f5 x mu ^ 2 -
              ∑ gamma : Fin 4,
                if gamma ≠ mu then eta (tangentIdx gamma) * f5 x gamma ^ 2 else 0) +
          2 * (∑ gamma : Fin 4,
            if gamma ≠ mu then eta (tangentIdx gamma) * H₂ x alpha gamma 1 * f5 x gamma * f5 x mu
            else 0)
         else
          H₂ x alpha mu i *
            (-eta (tangentIdx mu) * f5 x mu ^ 2 +
              ∑ gamma : Fin 4,
                if gamma ≠ mu then eta (tangentIdx gamma) * f5 x gamma ^ 2 else 0) -
          2 * (∑ gamma : Fin 4,
            if gamma ≠ mu then eta (tangentIdx gamma) * H₂ x alpha gamma i * f5 x gamma * f5 x mu
            else 0)) •
          (eHat (tangentIdx mu) * eHat (normalIdx i)) := by
    have hconj_mi (mu : Fin 4) (i : Fin 6) :
        -(V * (eHat (tangentIdx mu) * eHat (normalIdx i)) * V) =
          if i = 1 then (w * eHat (tangentIdx mu) * w) * eHat (normalIdx 1)
          else -((w * eHat (tangentIdx mu) * w) * eHat (normalIdx i)) := by
      have h1m := eHat_mul_eHat_of_ne (normalIdx_ne_tangentIdx 1 mu)
      by_cases hi : i = 1
      · subst hi; simp only [↓reduceIte]
        calc -(V * (eHat (tangentIdx mu) * eHat (normalIdx 1)) * V)
            = -(w * (eHat (normalIdx 1) * eHat (tangentIdx mu)) *
                eHat (normalIdx 1) * w * eHat (normalIdx 1)) := by simp only [V]; noncomm_ring
          _ = (w * eHat (tangentIdx mu) * (eHat (normalIdx 1) * eHat (normalIdx 1)) *
                w * eHat (normalIdx 1)) := by rw [h1m]; noncomm_ring
          _ = (w * eHat (tangentIdx mu) * w) * eHat (normalIdx 1) := by rw [h1s]; noncomm_ring
      · simp only [hi, ↓reduceIte]
        have h1i := eHat_mul_eHat_of_ne (normalIdx_inj.ne.mpr (Ne.symm hi))
        have heiw : eHat (normalIdx i) * w = -(w * eHat (normalIdx i)) :=
          hswap (tangentVec_comm_normal (f5 x) i)
        calc -(V * (eHat (tangentIdx mu) * eHat (normalIdx i)) * V)
            = -(w * (eHat (normalIdx 1) * eHat (tangentIdx mu)) *
                eHat (normalIdx i) * w * eHat (normalIdx 1)) := by simp only [V]; noncomm_ring
          _ = w * eHat (tangentIdx mu) * (eHat (normalIdx 1) * eHat (normalIdx i)) *
                w * eHat (normalIdx 1) := by rw [h1m]; noncomm_ring
          _ = -w * eHat (tangentIdx mu) * eHat (normalIdx i) *
                (eHat (normalIdx 1) * w) * eHat (normalIdx 1) := by rw [h1i]; noncomm_ring
          _ = w * eHat (tangentIdx mu) * eHat (normalIdx i) * w *
                (eHat (normalIdx 1) * eHat (normalIdx 1)) := by rw [he5w]; noncomm_ring
          _ = -((w * eHat (tangentIdx mu) * w) * eHat (normalIdx i)) := by
                rw [h1s, mul_one, mul_assoc (w * eHat (tangentIdx mu)), heiw]; noncomm_ring
    simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
      ← Finset.sum_neg_distrib, ← smul_neg]
    congr 1; rw [Finset.sum_comm]; refine eq_of_sub_eq_zero ?_
    conv_lhs => rhs; rw [Finset.sum_comm]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_; rw [sub_eq_zero]
    by_cases hi : i = 1
    · subst hi
      have hterm (mu : Fin 4) :
          H₂ x alpha mu 1 • -(V * (eHat (tangentIdx mu) * eHat (normalIdx 1)) * V) =
          (-(H₂ x alpha mu 1 * S)) • (eHat (tangentIdx mu) * eHat (normalIdx 1)) +
          (H₂ x alpha mu 1 * (2 * eta (tangentIdx mu) * f5 x mu)) • (w * eHat (normalIdx 1)) := by
        rw [hconj_mi mu 1, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), tangentVec_conj_eHat,
          add_mul, smul_add, smul_mul_assoc, smul_mul_assoc, neg_smul, smul_neg, smul_smul,
          smul_smul, ← neg_smul, show -(H₂ x alpha mu 1 * S) = H₂ x alpha mu 1 * -S by ring]
      rw [Finset.sum_congr rfl fun mu _ ↦ hterm mu, Finset.sum_add_distrib]
      have hcross : (∑ mu : Fin 4,
          (H₂ x alpha mu 1 * (2 * eta (tangentIdx mu) * f5 x mu)) • (w * eHat (normalIdx 1))) =
          ∑ mu : Fin 4,
            (2 * ∑ gamma : Fin 4,
              eta (tangentIdx gamma) * H₂ x alpha gamma 1 * f5 x gamma * f5 x mu) •
              (eHat (tangentIdx mu) * eHat (normalIdx 1)) := by
        simp only [w, tangentVec, Finset.sum_mul, smul_mul_assoc, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun mu _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_smul]
        exact Finset.sum_congr rfl fun gamma _ ↦ congrArg (· • _) (by ring)
      rw [hcross, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun mu _ ↦ ?_
      rw [← add_smul]; congr 1
      have hS := sum_fin4_split_one (fun gamma ↦ eta (tangentIdx gamma) * f5 x gamma ^ 2) mu
      have hsum := sum_fin4_split_one
        (fun gamma ↦ eta (tangentIdx gamma) * H₂ x alpha gamma 1 * f5 x gamma * f5 x mu) mu
      dsimp only [S]; simp only [↓reduceIte]
      rw [hS, hsum, ← Finset.mul_sum]; ring
    · have hterm (mu : Fin 4) :
          H₂ x alpha mu i • -(V * (eHat (tangentIdx mu) * eHat (normalIdx i)) * V) =
          (H₂ x alpha mu i * S) • (eHat (tangentIdx mu) * eHat (normalIdx i)) +
          (-(H₂ x alpha mu i * (2 * eta (tangentIdx mu) * f5 x mu))) •
            (w * eHat (normalIdx i)) := by
        rw [hconj_mi mu i, ite_eq_right_iff.mpr (fun h ↦ absurd h hi), tangentVec_conj_eHat,
          add_mul, neg_add, smul_add, smul_mul_assoc, smul_mul_assoc, neg_smul, neg_neg, smul_neg,
          smul_smul, smul_smul, ← neg_smul]
      rw [Finset.sum_congr rfl fun mu _ ↦ hterm mu, Finset.sum_add_distrib]
      have hcross : (∑ mu : Fin 4,
          (-(H₂ x alpha mu i * (2 * eta (tangentIdx mu) * f5 x mu))) • (w * eHat (normalIdx i))) =
          ∑ mu : Fin 4,
            (-2 * ∑ gamma : Fin 4,
              eta (tangentIdx gamma) * H₂ x alpha gamma i * f5 x gamma * f5 x mu) •
              (eHat (tangentIdx mu) * eHat (normalIdx i)) := by
        simp only [w, tangentVec, Finset.sum_mul, smul_mul_assoc, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun mu _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_smul]
        exact Finset.sum_congr rfl fun gamma _ ↦ congrArg (· • _) (by ring)
      rw [hcross, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun mu _ ↦ ?_
      rw [← add_smul]; congr 1
      have hS := sum_fin4_split_one (fun gamma ↦ eta (tangentIdx gamma) * f5 x gamma ^ 2) mu
      have hsum := sum_fin4_split_one
        (fun gamma ↦ eta (tangentIdx gamma) * H₂ x alpha gamma i * f5 x gamma * f5 x mu) mu
      dsimp only [S]; simp only [hi, ↓reduceIte]
      rw [hS, hsum, ← Finset.mul_sum]; ring
  have hb3 : -(V * ((1 / 4 : ℝ) • ∑ i : Fin 6, ∑ j : Fin 6,
        A₂ x alpha i j • (eHat (normalIdx i) * eHat (normalIdx j))) * V) =
      (1 / 4 : ℝ) • ∑ i : Fin 6, ∑ j : Fin 6,
        (if i = 1 ∧ j = 1 then 0
         else if i = 1 then -A₂ x alpha 1 j * S
         else if j = 1 then A₂ x alpha 1 i * S
         else A₂ x alpha i j * S) •
          (eHat (normalIdx i) * eHat (normalIdx j)) := by
    simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
      ← Finset.sum_neg_distrib, ← smul_neg]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hi : i = 1 <;> by_cases hj : j = 1
    · subst hi hj; have hA0 : A₂ x alpha 1 1 = 0 := by have := hA₂ x alpha 1 1; linarith
      simp [hA0]
    · subst hi; simp only [hj, and_false, ↓reduceIte]
      have h1j := eHat_mul_eHat_of_ne (normalIdx_inj.ne.mpr (Ne.symm hj))
      have hejw : eHat (normalIdx j) * w = -(w * eHat (normalIdx j)) :=
        hswap (tangentVec_comm_normal (f5 x) j)
      have hprod : -(V * (eHat (normalIdx 1) * eHat (normalIdx j)) * V) =
          -(S • (eHat (normalIdx 1) * eHat (normalIdx j))) := by
        calc -(V * (eHat (normalIdx 1) * eHat (normalIdx j)) * V)
            = -(w * (eHat (normalIdx 1) * eHat (normalIdx 1)) *
                (eHat (normalIdx j) * w) * eHat (normalIdx 1)) := by simp only [V]; noncomm_ring
          _ = (w * w) * eHat (normalIdx j) * eHat (normalIdx 1) := by
                rw [h1s, mul_one, hejw]; noncomm_ring
          _ = -(S • (eHat (normalIdx 1) * eHat (normalIdx j))) := by
                rw [hw_sq, Algebra.algebraMap_eq_smul_one, Algebra.smul_mul_assoc, one_mul,
                  Algebra.smul_mul_assoc, h1j, smul_neg, neg_neg]
      rw [hprod, smul_neg, smul_smul, ← neg_smul]; exact congrArg (· • _) (by ring)
    · subst hj; simp only [hi, false_and, ↓reduceIte]
      have h1i := eHat_mul_eHat_of_ne (normalIdx_inj.ne.mpr (Ne.symm hi))
      have heiw : eHat (normalIdx i) * w = -(w * eHat (normalIdx i)) :=
        hswap (tangentVec_comm_normal (f5 x) i)
      have hprod : -(V * (eHat (normalIdx i) * eHat (normalIdx 1)) * V) =
          -(S • (eHat (normalIdx i) * eHat (normalIdx 1))) := by
        calc -(V * (eHat (normalIdx i) * eHat (normalIdx 1)) * V)
            = -(w * (eHat (normalIdx 1) * eHat (normalIdx i)) *
                eHat (normalIdx 1) * (w * eHat (normalIdx 1))) := by simp only [V]; noncomm_ring
          _ = w * eHat (normalIdx i) * (eHat (normalIdx 1) * eHat (normalIdx 1)) *
                w * eHat (normalIdx 1) := by rw [h1i]; noncomm_ring
          _ = -(S • (eHat (normalIdx i) * eHat (normalIdx 1))) := by
                rw [h1s, mul_one, mul_assoc w (eHat (normalIdx i)), heiw, mul_neg, neg_mul,
                  ← mul_assoc w w, hw_sq, Algebra.algebraMap_eq_smul_one,
                  Algebra.smul_mul_assoc, one_mul, Algebra.smul_mul_assoc, ← smul_neg]
      rw [hprod, smul_neg, smul_smul, hA₂ x alpha i 1, ← neg_smul]
      exact congrArg (· • _) (by ring)
    · simp only [hi, hj, and_self, ↓reduceIte]
      have h1i := eHat_mul_eHat_of_ne (normalIdx_inj.ne.mpr (Ne.symm hi))
      have h1j := eHat_mul_eHat_of_ne (normalIdx_inj.ne.mpr (Ne.symm hj))
      have heiw : eHat (normalIdx i) * w = -(w * eHat (normalIdx i)) :=
        hswap (tangentVec_comm_normal (f5 x) i)
      have hejw : eHat (normalIdx j) * w = -(w * eHat (normalIdx j)) :=
        hswap (tangentVec_comm_normal (f5 x) j)
      have hprod : -(V * (eHat (normalIdx i) * eHat (normalIdx j)) * V) =
          S • (eHat (normalIdx i) * eHat (normalIdx j)) := by
        calc -(V * (eHat (normalIdx i) * eHat (normalIdx j)) * V)
            = -(w * (eHat (normalIdx 1) * eHat (normalIdx i)) * eHat (normalIdx j) *
                (w * eHat (normalIdx 1))) := by simp only [V]; noncomm_ring
          _ = w * eHat (normalIdx i) * (eHat (normalIdx 1) * eHat (normalIdx j)) *
                w * eHat (normalIdx 1) := by rw [h1i]; noncomm_ring
          _ = -(w * eHat (normalIdx i) * eHat (normalIdx j) * (eHat (normalIdx 1) * w) *
                eHat (normalIdx 1)) := by rw [h1j]; noncomm_ring
          _ = (w * eHat (normalIdx i)) * (eHat (normalIdx j) * w) *
                (eHat (normalIdx 1) * eHat (normalIdx 1)) := by rw [he5w]; noncomm_ring
          _ = -((w * (eHat (normalIdx i) * w)) * eHat (normalIdx j)) := by
                rw [h1s, mul_one, hejw]; noncomm_ring
          _ = (w * w) * (eHat (normalIdx i) * eHat (normalIdx j)) := by
                rw [heiw]; noncomm_ring
          _ = S • (eHat (normalIdx i) * eHat (normalIdx j)) := by
                rw [hw_sq, Algebra.algebraMap_eq_smul_one, Algebra.smul_mul_assoc, one_mul,
                  ← mul_smul_comm]
      rw [hprod, smul_smul]
  rw [hb1, hb2, hb3]

/-- Exact Clifford conjugation of $\Omega^{(2)}_\alpha$ by the Type 1 spin field
$\psi_1 = f + \sum_{\mu=0}^3 f^{\mu 5}\hat{e}_\mu\hat{e}_5$ (including the left generator
$(\omega^{(1)}, H^{(1)})$ where $H^{(1)\;\mu i}_\alpha$ is supported on $i = 5$) when
$\omega^{(2)}, A^{(2)}$ are antisymmetric and
$f^2 + \sum_\gamma \eta_{\gamma\gamma}(f^{\gamma 5})^2 = 1$. -/
theorem type1SpinFieldOp_conj_killingBivector
    {f : (Fin 4 → ℝ) → ℝ} {f5 : (Fin 4 → ℝ) → Fin 4 → ℝ}
    {omega₁ omega₂ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {H₁ H₂ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ}
    {A₂ : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ}
    (hH₁_only5 : ∀ x alpha mu i, i ≠ 1 → H₁ x alpha mu i = 0)
    (homega₂ : ∀ x alpha mu nu, omega₂ x alpha mu nu = -omega₂ x alpha nu mu)
    (hA₂ : ∀ x alpha i j, A₂ x alpha i j = -A₂ x alpha j i)
    (x : Fin 4 → ℝ) (alpha : Fin 4)
    (hnorm : f x ^ 2 + ∑ gamma : Fin 4, eta (tangentIdx gamma) * f5 x gamma ^ 2 = 1) :
    killingBivector omega₁ H₁ (fun _ _ _ _ ↦ 0) x alpha +
      type1SpinFieldOp (f x) (f5 x) * killingBivector omega₂ H₂ A₂ x alpha *
        reverse (type1SpinFieldOp (f x) (f5 x)) =
      killingBivector (type1ProdOmega f f5 omega₁ omega₂ H₂)
        (type1ProdH f f5 omega₂ H₁ H₂ A₂) (type1ProdA f f5 H₂ A₂) x alpha := by
  classical
  set V : Cl19 := tangentVec (f5 x) * eHat (normalIdx 1)
  set Ω₂ : Cl19 := killingBivector omega₂ H₂ A₂ x alpha
  set S : ℝ := ∑ gamma : Fin 4, eta (tangentIdx gamma) * f5 x gamma ^ 2
  have hconj :
      type1SpinFieldOp (f x) (f5 x) * Ω₂ * reverse (type1SpinFieldOp (f x) (f5 x)) =
        (f x ^ 2) • Ω₂ + f x • (V * Ω₂ - Ω₂ * V) - V * Ω₂ * V := by
    rw [reverse_type1SpinFieldOp, type1SpinFieldOp_def, ← tangentVec_mul_eHat5_eq]
    have hcomm : Ω₂ * algebraMap ℝ Cl19 (f x) = algebraMap ℝ Cl19 (f x) * Ω₂ :=
      (Algebra.commutes (f x) Ω₂).symm
    have hcommV : V * algebraMap ℝ Cl19 (f x) = algebraMap ℝ Cl19 (f x) * V :=
      (Algebra.commutes (f x) V).symm
    calc (algebraMap ℝ Cl19 (f x) + V) * Ω₂ * (algebraMap ℝ Cl19 (f x) - V)
        = algebraMap ℝ Cl19 (f x) * (Ω₂ * algebraMap ℝ Cl19 (f x)) -
            algebraMap ℝ Cl19 (f x) * (Ω₂ * V) +
            V * (Ω₂ * algebraMap ℝ Cl19 (f x)) - V * Ω₂ * V := by noncomm_ring
      _ = (algebraMap ℝ Cl19 (f x) * algebraMap ℝ Cl19 (f x)) * Ω₂ +
            algebraMap ℝ Cl19 (f x) * (V * Ω₂ - Ω₂ * V) - V * Ω₂ * V := by
          rw [hcomm, ← mul_assoc V, hcommV]; noncomm_ring
      _ = (f x ^ 2) • Ω₂ + f x • (V * Ω₂ - Ω₂ * V) - V * Ω₂ * V := by
          rw [← map_mul, ← sq, ← Algebra.smul_def, ← Algebra.smul_def]
  rw [show type1SpinFieldOp (f x) (f5 x) * killingBivector omega₂ H₂ A₂ x alpha *
      reverse (type1SpinFieldOp (f x) (f5 x)) =
      (f x ^ 2) • Ω₂ + f x • (V * Ω₂ - Ω₂ * V) - V * Ω₂ * V from hconj,
    sub_eq_add_neg,
    type1_comm_killingBivector f f5 homega₂ hA₂ x alpha,
    type1_quad_killingBivector f5 homega₂ hA₂ x alpha]
  simp only [killingBivector_def, Ω₂, smul_add, smul_smul, zero_smul, Finset.sum_const_zero,
    smul_zero, add_zero]
  have hgroup : ∀ a₁ b₁ a₂ b₂ c₂ a₃ b₃ c₃ a₄ b₄ c₄ : Cl19,
      (a₁ + b₁) + ((a₂ + b₂ + c₂) + (a₃ + b₃ + c₃) + (a₄ + b₄ + c₄)) =
        (a₁ + a₂ + a₃ + a₄) + (b₁ + b₂ + b₃ + b₄) + (c₂ + c₃ + c₄) :=
    fun _ _ _ _ _ _ _ _ _ _ _ ↦ by abel
  rw [hgroup]
  congr 1
  · congr 1
    · rw [mul_comm (f x ^ 2) (1 / 4 : ℝ), ← smul_smul, ← smul_add, ← smul_add, ← smul_add]
      congr 1; simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun mu _ ↦ Finset.sum_congr rfl fun nu _ ↦ ?_
      simp only [smul_smul, ← add_smul]; congr 1; rw [type1ProdOmega_def]; ring
    · rw [mul_comm (f x ^ 2) (1 / 2 : ℝ), ← smul_smul, ← smul_add, ← smul_add, ← smul_add]
      congr 1; simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun mu _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [smul_smul, ← add_smul]; congr 1; rw [type1ProdH_def]
      by_cases hi : i = 1
      · subst hi; simp only [↓reduceIte]; ring
      · simp only [hi, ↓reduceIte, hH₁_only5 x alpha mu i hi, zero_add]; ring
  · rw [mul_comm (f x ^ 2) (1 / 4 : ℝ), ← smul_smul, ← smul_add, ← smul_add]
    congr 1; simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [smul_smul, ← add_smul]; congr 1; rw [type1ProdA_def]
    by_cases hi : i = 1 <;> by_cases hj : j = 1
    · subst hi hj; have hA0 : A₂ x alpha 1 1 = 0 := by have := hA₂ x alpha 1 1; linarith
      simp [hA0]
    · subst hi; simp only [hj, and_false, ↓reduceIte]; ring
    · subst hj; simp only [hi, ↓reduceIte, false_and]; rw [hA₂ x alpha i 1]; ring
    · simp only [hi, hj, and_self, ↓reduceIte]
      have hS1 : f x ^ 2 + S = 1 := hnorm
      calc f x ^ 2 * A₂ x alpha i j + 0 + A₂ x alpha i j * S
          = A₂ x alpha i j * (f x ^ 2 + S) := by ring
        _ = A₂ x alpha i j := by rw [hS1, mul_one]

/-- Main Type 1 solution-generation theorem (Section 3.1.2): if $\psi_1(x) = f(x) +
\sum_{\mu=0}^3 f^{\mu 5}(x)\hat{e}_\mu\hat{e}_5$ satisfies $\tilde{\psi}_1\psi_1 = 1$ and solves
the Killing spin field equation with $(\omega^{(1)}, H^{(1)}, 0)$ (where $H^{(1)\;\mu i}_\alpha =
0$ for $i \neq 5$), and $\psi_2$ solves the Killing spin field equation with antisymmetric
$\omega^{(2)}, A^{(2)}$ and extrinsic curvature $H^{(2)}$, then $\psi_1\psi_2$ solves the Killing
spin field equation with induced coefficients `type1ProdOmega`, `type1ProdH`, and `type1ProdA`. -/
theorem type1SpinFieldOp_mul_solves_killingSpinEq
    {U : Set (Fin 4 → ℝ)}
    {f : (Fin 4 → ℝ) → ℝ} {f5 : (Fin 4 → ℝ) → Fin 4 → ℝ}
    {ψ₂ : (Fin 4 → ℝ) → Cl19}
    {omega₁ omega₂ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {H₁ H₂ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ}
    {A₂ : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ}
    (hks₁ : SatisfiesKillingSpinEq U (fun x ↦ type1SpinFieldOp (f x) (f5 x))
      omega₁ H₁ (fun _ _ _ _ ↦ 0))
    (hH₁_only5 : ∀ x alpha mu i, i ≠ 1 → H₁ x alpha mu i = 0)
    (hks₂ : SatisfiesKillingSpinEq U ψ₂ omega₂ H₂ A₂)
    (homega₂ : ∀ x alpha mu nu, omega₂ x alpha mu nu = -omega₂ x alpha nu mu)
    (hA₂ : ∀ x alpha i j, A₂ x alpha i j = -A₂ x alpha j i)
    (hnorm : ∀ x ∈ U, f x ^ 2 + ∑ gamma : Fin 4, eta (tangentIdx gamma) * f5 x gamma ^ 2 = 1) :
    SatisfiesKillingSpinEq U (fun x ↦ type1SpinFieldOp (f x) (f5 x) * ψ₂ x)
      (type1ProdOmega f f5 omega₁ omega₂ H₂)
      (type1ProdH f f5 omega₂ H₁ H₂ A₂)
      (type1ProdA f f5 H₂ A₂) := by
  have hnorm₁ : ∀ x ∈ U,
      reverse (type1SpinFieldOp (f x) (f5 x)) * type1SpinFieldOp (f x) (f5 x) = 1 := by
    intro x hx
    rw [reverse_type1SpinFieldOp_mul_self, hnorm x hx, map_one]
  rw [satisfiesKillingSpinEq_iff]
  refine ⟨fun x hx ↦ (spinField_mul_killing_pde hks₁ hks₂ hnorm₁ hx).1, fun x hx alpha ↦ ?_⟩
  rw [(spinField_mul_killing_pde hks₁ hks₂ hnorm₁ hx).2 alpha,
    type1SpinFieldOp_conj_killingBivector hH₁_only5 homega₂ hA₂ x alpha (hnorm x hx)]

/-! ### Section 3.1.2 / Appendix A Discrepancy Counterexamples -/

private theorem eta_tangent_fin4_eval :
    eta (tangentIdx 0) = -1 ∧ eta (tangentIdx 1) = 1 ∧
      eta (tangentIdx 2) = 1 ∧ eta (tangentIdx 3) = 1 :=
  ⟨eta_tangentIdx_zero, eta_tangentIdx_succ 0, eta_tangentIdx_succ 1, eta_tangentIdx_succ 2⟩

/-- Counterexample for printed equation (578) / Appendix A line 813 ($\omega'^{\mu\nu}_\alpha$):
at $f = 0$, $f^{\mu 5} = \delta^\mu_1$ ($\eta_{11} = +1$, so
$f^2 + \sum_\gamma \eta_{\gamma\gamma}(f^{\gamma 5})^2 = 1$), $\omega^{(1)} = 0$, $H^{(2)} = 0$,
and $\omega^{(2)\;12}_\alpha = -\omega^{(2)\;21}_\alpha = 1$, the true Clifford conjugation
coefficient `type1ProdOmega` at $(\mu, \nu) = (1, 2)$ is $-1$, whereas the printed formula (578)
evaluates to $-2$. -/
theorem type1Prod_omega_erratum_counterexample :
    let f : (Fin 4 → ℝ) → ℝ := fun _ ↦ 0
    let f5 : (Fin 4 → ℝ) → Fin 4 → ℝ := fun _ ↦ ![0, 1, 0, 0]
    let omega₁ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ := fun _ _ _ _ ↦ 0
    let omega₂ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ :=
      fun _ _ mu nu ↦ if mu = 1 ∧ nu = 2 then 1 else if mu = 2 ∧ nu = 1 then -1 else 0
    let H₂ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ := fun _ _ _ _ ↦ 0
    let printedOmega12 : ℝ :=
      omega₁ 0 0 1 2 +
      omega₂ 0 0 1 2 * (f 0 ^ 2 + ∑ gamma : Fin 4,
        if gamma ≠ 1 ∧ gamma ≠ 2 then eta (tangentIdx gamma) * f5 0 gamma ^ 2 else 0) +
      2 * (∑ gamma : Fin 4,
        eta (tangentIdx gamma) * omega₂ 0 0 2 gamma * f5 0 1 * f5 0 gamma) -
      2 * (∑ gamma : Fin 4,
        eta (tangentIdx gamma) * omega₂ 0 0 1 gamma * f5 0 2 * f5 0 gamma) +
      2 * H₂ 0 0 1 1 * (f 0 * f5 0 2) - 2 * H₂ 0 0 2 1 * (f 0 * f5 0 1)
    f 0 ^ 2 + ∑ gamma : Fin 4, eta (tangentIdx gamma) * f5 0 gamma ^ 2 = 1 ∧
      type1ProdOmega f f5 omega₁ omega₂ H₂ 0 0 1 2 = -1 ∧
      printedOmega12 = -2 ∧
      type1ProdOmega f f5 omega₁ omega₂ H₂ 0 0 1 2 ≠ printedOmega12 := by
  intro f f5 omega₁ omega₂ H₂ printedOmega12
  rw [type1ProdOmega_def]
  simp only [Fin.sum_univ_four, eta_tangent_fin4_eval, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, f, f5, omega₁, omega₂, H₂, printedOmega12]
  norm_num

/-- Counterexample for printed equation (585) / Appendix A line 815 ($H'^{\mu 5}_\alpha$):
at $f = 0$, $f^{\mu 5} = \delta^\mu_1$ ($\eta_{11} = +1$, so
$f^2 + \sum_\gamma \eta_{\gamma\gamma}(f^{\gamma 5})^2 = 1$), $H^{(1)} = 0$,
$H^{(2)\;15}_\alpha = 1$, and $H^{(2)\;25}_\alpha = 1$, the true Clifford conjugation coefficient
`type1ProdH` at $(\mu, i) = (1, 1)$ is $1$, whereas the printed formula (585) evaluates to $4$. -/
theorem type1Prod_H5_erratum_counterexample :
    let f : (Fin 4 → ℝ) → ℝ := fun _ ↦ 0
    let f5 : (Fin 4 → ℝ) → Fin 4 → ℝ := fun _ ↦ ![0, 1, 0, 0]
    let omega₂ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ := fun _ _ _ _ ↦ 0
    let H₁ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ := fun _ _ _ _ ↦ 0
    let H₂ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ :=
      fun _ _ mu i ↦ if (mu = 1 ∨ mu = 2) ∧ i = 1 then 1 else 0
    let A₂ : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ := fun _ _ _ _ ↦ 0
    let printedH5 : ℝ :=
      H₂ 0 0 1 1 * (f 0 ^ 2 - 2 * ∑ gamma : Fin 4,
        if gamma ≠ 1 then eta (tangentIdx gamma) * f5 0 gamma ^ 2 else 0) -
      2 * (∑ gamma : Fin 4, eta (tangentIdx gamma) * omega₂ 0 0 1 gamma * f 0 * f5 0 gamma) +
      4 * (∑ gamma : Fin 4, eta (tangentIdx gamma) * H₂ 0 0 gamma 1 * f5 0 gamma * f5 0 1)
    f 0 ^ 2 + ∑ gamma : Fin 4, eta (tangentIdx gamma) * f5 0 gamma ^ 2 = 1 ∧
      type1ProdH f f5 omega₂ H₁ H₂ A₂ 0 0 1 1 = 1 ∧
      printedH5 = 4 ∧
      type1ProdH f f5 omega₂ H₁ H₂ A₂ 0 0 1 1 ≠ printedH5 := by
  intro f f5 omega₂ H₁ H₂ A₂ printedH5
  rw [type1ProdH_def]
  simp only [Fin.sum_univ_four, eta_tangent_fin4_eval, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, f, f5, omega₂, H₁, H₂, A₂, printedH5]
  norm_num

/-- Counterexample showing that printed equation (585) also omits the $H^{(1)\;\mu 5}_\alpha$
term present in lines 563 and 570: when $\psi_1 = 1$ ($f = 1, f^{\mu 5} = 0$, $\omega^{(2)} = 0$,
$H^{(2)} = 0$, $A^{(2)} = 0$) and $H^{(1)\;15}_\alpha = 1$, `type1ProdH` evaluates to $1$,
whereas the printed formula (585) gives $0$. -/
theorem type1Prod_H5_missing_H1_counterexample :
    let f : (Fin 4 → ℝ) → ℝ := fun _ ↦ 1
    let f5 : (Fin 4 → ℝ) → Fin 4 → ℝ := fun _ _ ↦ 0
    let omega₂ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ := fun _ _ _ _ ↦ 0
    let H₁ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ :=
      fun _ _ mu i ↦ if mu = 1 ∧ i = 1 then 1 else 0
    let H₂ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ := fun _ _ _ _ ↦ 0
    let A₂ : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ := fun _ _ _ _ ↦ 0
    let printedH5 : ℝ :=
      H₂ 0 0 1 1 * (f 0 ^ 2 - 2 * ∑ gamma : Fin 4,
        if gamma ≠ 1 then eta (tangentIdx gamma) * f5 0 gamma ^ 2 else 0) -
      2 * (∑ gamma : Fin 4, eta (tangentIdx gamma) * omega₂ 0 0 1 gamma * f 0 * f5 0 gamma) +
      4 * (∑ gamma : Fin 4, eta (tangentIdx gamma) * H₂ 0 0 gamma 1 * f5 0 gamma * f5 0 1)
    f 0 ^ 2 + ∑ gamma : Fin 4, eta (tangentIdx gamma) * f5 0 gamma ^ 2 = 1 ∧
      type1ProdH f f5 omega₂ H₁ H₂ A₂ 0 0 1 1 = 1 ∧
      printedH5 = 0 ∧
      type1ProdH f f5 omega₂ H₁ H₂ A₂ 0 0 1 1 ≠ printedH5 := by
  intro f f5 omega₂ H₁ H₂ A₂ printedH5
  rw [type1ProdH_def]
  simp only [Fin.sum_univ_four, eta_tangent_fin4_eval, Fin.isValue,
    f, f5, omega₂, H₁, H₂, A₂, printedH5]
  norm_num

/-- Counterexample for printed equation (586) / Appendix A line 816 ($H'^{\mu i}_\alpha$,
$i \neq 5$): at $f = 0$, $f^{\mu 5} = \delta^\mu_1$, $H^{(1)} = 0$, and $H^{(2)\;14}_\alpha = 1$
(normal index $i = 0$, ambient index $4$), the true Clifford conjugation coefficient `type1ProdH`
at $(\mu, i) = (1, 0)$ is $-1$, whereas the printed formula (586) evaluates to $+2$. -/
theorem type1Prod_Hi_erratum_counterexample :
    let f : (Fin 4 → ℝ) → ℝ := fun _ ↦ 0
    let f5 : (Fin 4 → ℝ) → Fin 4 → ℝ := fun _ ↦ ![0, 1, 0, 0]
    let omega₂ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ := fun _ _ _ _ ↦ 0
    let H₁ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ := fun _ _ _ _ ↦ 0
    let H₂ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ :=
      fun _ _ mu i ↦ if mu = 1 ∧ i = 0 then 1 else 0
    let A₂ : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ := fun _ _ _ _ ↦ 0
    let printedHi : ℝ :=
      H₂ 0 0 1 0 * (f 0 ^ 2 + ∑ gamma : Fin 4,
        if gamma ≠ 1 then eta (tangentIdx gamma) * f5 0 gamma ^ 2 else 0) +
      2 * A₂ 0 0 1 0 * (f 0 * f5 0 1) +
      2 * (∑ gamma : Fin 4, eta (tangentIdx gamma) * H₂ 0 0 gamma 0 * f5 0 gamma * f5 0 1)
    f 0 ^ 2 + ∑ gamma : Fin 4, eta (tangentIdx gamma) * f5 0 gamma ^ 2 = 1 ∧
      type1ProdH f f5 omega₂ H₁ H₂ A₂ 0 0 1 0 = -1 ∧
      printedHi = 2 ∧
      type1ProdH f f5 omega₂ H₁ H₂ A₂ 0 0 1 0 ≠ printedHi := by
  intro f f5 omega₂ H₁ H₂ A₂ printedHi
  rw [type1ProdH_def]
  simp only [Fin.sum_univ_four, eta_tangent_fin4_eval, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, f, f5, omega₂, H₁, H₂, A₂, printedHi]
  norm_num

/-- Counterexample for printed equation (592) / Appendix A line 818 ($A'^{5i}_\alpha$):
at $f = 0$, $f^{\mu 5} = \delta^\mu_1$, and $A^{(2)\;54}_\alpha = 1$ (normal indices $(1, 0)$,
ambient indices $(5, 4)$), the true Clifford conjugation coefficient `type1ProdA` at
$(i, j) = (1, 0)$ is $-1$, whereas the printed formula (592) evaluates to $-2$. -/
theorem type1Prod_A5i_erratum_counterexample :
    let f : (Fin 4 → ℝ) → ℝ := fun _ ↦ 0
    let f5 : (Fin 4 → ℝ) → Fin 4 → ℝ := fun _ ↦ ![0, 1, 0, 0]
    let H₂ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ := fun _ _ _ _ ↦ 0
    let A₂ : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ :=
      fun _ _ i j ↦ if i = 1 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then -1 else 0
    let printedA5i : ℝ :=
      A₂ 0 0 1 0 * (f 0 ^ 2 - 2 * ∑ gamma : Fin 4, eta (tangentIdx gamma) * f5 0 gamma ^ 2) -
      2 * (∑ gamma : Fin 4, eta (tangentIdx gamma) * H₂ 0 0 gamma 0 * f 0 * f5 0 gamma)
    f 0 ^ 2 + ∑ gamma : Fin 4, eta (tangentIdx gamma) * f5 0 gamma ^ 2 = 1 ∧
      type1ProdA f f5 H₂ A₂ 0 0 1 0 = -1 ∧
      printedA5i = -2 ∧
      type1ProdA f f5 H₂ A₂ 0 0 1 0 ≠ printedA5i := by
  intro f f5 H₂ A₂ printedA5i
  rw [type1ProdA_def]
  simp only [Fin.sum_univ_four, eta_tangent_fin4_eval, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, f, f5, H₂, A₂, printedA5i]
  norm_num

end

end Papers.arxiv_2406_12855
