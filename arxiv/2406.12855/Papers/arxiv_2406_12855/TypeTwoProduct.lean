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

public import Papers.arxiv_2406_12855.TypeTwoAnsatz
public import Papers.arxiv_2406_12855.SpinFieldProduct
import Papers.arxiv_2406_12855.MovingFrameCalculus
import Papers.arxiv_2406_12855.SphereCurvature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Type 2 Product Solution Generation and Appendix B Notes (Section 3.2.1 & Appendix B)

This module formalizes Section 3.2.1 and Appendix B of Shou-Jyun Zou, *Moving frame and spin
field representations of submanifolds in flat space* (`arXiv:2406.12855v1`), establishing the exact
Clifford conjugation $\Omega^{(1)}_\alpha + \psi_1\Omega^{(2)}_\alpha\tilde{\psi}_1$ and Killing
spin field solution generation for $\psi_1\psi_2$ with Type 2 left factor
$\psi_1 = f + \sum_{k=4}^9 f^{1k}\hat{e}_1\hat{e}_k$, together with genuine-carrier
counterexamples resolving four typographical discrepancies in the printed formulas of Section 3.2.1
and Appendix B.

## Main declarations

- `type2SpinFieldOp`, `type2ProdOmega`, `type2ProdH`, `type2ProdA`,
  `type2SpinFieldOp_conj_killingBivector`, `type2SpinFieldOp_mul_solves_killingSpinEq`: exact
  Type 2 spin field conjugation and Killing spin field solution generation.
- `type2Prod_omega1mu_erratum_counterexample`, `type2Prod_H1i_erratum_counterexample`,
  `type2Prod_Hmui_erratum_counterexample`, `type2Prod_Aij_erratum_counterexample`: counterexamples
  for the four printed coefficient discrepancies in Section 3.2.1 / Appendix B.
- `type2SpinFieldOp_mul_nonvacuity`: unconditional non-degenerate witness showing
  `type2SpinFieldOp_mul_solves_killingSpinEq` applies to concrete curved solutions.

## Source correspondence

- `arXiv:2406.12855`
  `moving_frame_and_spin_field_representations_of_submainfolds.tex`,
  Section 3.2.1 (lines 676–716) and Appendix B (lines 826–855), `arXiv:2406.12855v1`.

## Formalization notes

Four typographical coefficient discrepancies in the printed formulas of Section 3.2.1 and
Appendix B are resolved with genuine-carrier counterexamples:
1. Printed $\omega'^{1\mu}_\alpha$ (lines 698, 850) carries a spurious factor of $2$ in
   $(f)^2 - 2(f^1_{\;\;k}f^{1k})$.
2. Printed $H'^{1i}_\alpha$ (lines 705, 852) restricts the quadratic diagonal sum to $k \neq i$
   while doubling coefficients $1 \mapsto 2$ and $2 \mapsto 4$.
3. Printed $H'^{\mu i}_\alpha$ for $\mu \neq 1$ (lines 706, 851) omits the $k = i$ diagonal term
   $-H^{(2)\;\mu i}_\alpha (f^{1i})^2$ while retaining $k = i$ in the final sum.
4. Printed $A'^{ij}_\alpha$ (lines 712, 853) restricts the first sum to $k \neq i, j$ while
   retaining $m = i, j$ in the subsequent sums.
-/

namespace Papers.arxiv_2406_12855

open scoped BigOperators
open CliffordAlgebra

public section

private theorem sum_univ_congr {ι : Type*} [Fintype ι] {M : Type*} [AddCommMonoid M]
    {f g : ι → M} (h : ∀ i, f i = g i) : ∑ i : ι, f i = ∑ i : ι, g i :=
  Finset.sum_congr rfl fun i _ ↦ h i

private theorem eHat_tangent1_sq : eHat (tangentIdx 1) * eHat (tangentIdx 1) = 1 := by
  rw [eHat_mul_self, show (1 : Fin 4) = Fin.succ 0 from rfl, eta_tangentIdx_succ, map_one]

/-! ### Section 3.2.1 & Appendix B: Type 2 Product Transformation -/

/-- Type 2 spin field operator $\psi_1 = f + \sum_{k=4}^9 f^{1k}\hat{e}_1\hat{e}_k$
from Section 3.2.1 (`tangentIdx 1` corresponds to ambient index $1$). -/
noncomputable def type2SpinFieldOp (f : ℝ) (f1 : Fin 6 → ℝ) : Cl19 :=
  algebraMap ℝ Cl19 f + ∑ k : Fin 6, f1 k • (eHat (tangentIdx 1) * eHat (normalIdx k))

/-- Defining formula for `type2SpinFieldOp`. -/
theorem type2SpinFieldOp_def (f : ℝ) (f1 : Fin 6 → ℝ) :
    type2SpinFieldOp f f1 = algebraMap ℝ Cl19 f +
      ∑ k : Fin 6, f1 k • (eHat (tangentIdx 1) * eHat (normalIdx k)) := by
  unfold type2SpinFieldOp; rfl

/-- Reversal of `type2SpinFieldOp`:
$\tilde{\psi}_1 = f - \sum_{k=4}^9 f^{1k}\hat{e}_1\hat{e}_k$. -/
theorem reverse_type2SpinFieldOp (f : ℝ) (f1 : Fin 6 → ℝ) :
    reverse (type2SpinFieldOp f f1) = algebraMap ℝ Cl19 f -
      ∑ k : Fin 6, f1 k • (eHat (tangentIdx 1) * eHat (normalIdx k)) := by
  rw [type2SpinFieldOp_def, map_add, reverse.commutes, map_sum, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by
    rw [map_smul, reverse_eHat_mul_eHat_of_ne (tangentIdx_ne_normalIdx 1 k), smul_neg]

private noncomputable def normalVec (f1 : Fin 6 → ℝ) : Cl19 :=
  ∑ k : Fin 6, f1 k • eHat (normalIdx k)

private theorem eHat1_mul_normalVec_eq (f1 : Fin 6 → ℝ) :
    eHat (tangentIdx 1) * normalVec f1 =
      ∑ k : Fin 6, f1 k • (eHat (tangentIdx 1) * eHat (normalIdx k)) := by
  simp only [normalVec, Finset.mul_sum, mul_smul_comm]

private theorem normalVec_comm_tangent (f1 : Fin 6 → ℝ) (mu : Fin 4) :
    normalVec f1 * eHat (tangentIdx mu) = -(eHat (tangentIdx mu) * normalVec f1) := by
  simp only [normalVec, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [smul_mul_assoc, mul_smul_comm, eHat_mul_eHat_of_ne (normalIdx_ne_tangentIdx k mu), smul_neg]

private theorem normalVec_mul_eHat_add_swap (f1 : Fin 6 → ℝ) (i : Fin 6) :
    normalVec f1 * eHat (normalIdx i) + eHat (normalIdx i) * normalVec f1 =
      algebraMap ℝ Cl19 (2 * f1 i) := by
  simp only [normalVec, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hterm (k : Fin 6) : (f1 k • eHat (normalIdx k)) * eHat (normalIdx i) +
      eHat (normalIdx i) * (f1 k • eHat (normalIdx k)) =
      if k = i then algebraMap ℝ Cl19 (2 * f1 i) else 0 := by
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_add]
    by_cases hki : k = i
    · subst hki; simp only [↓reduceIte, eHat_mul_self, eta_normalIdx, map_one, ← two_smul ℝ,
        smul_smul, Algebra.algebraMap_eq_smul_one]; congr 1; ring
    · simp [hki, eHat_mul_eHat_add_swap_of_ne (normalIdx_inj.ne.mpr hki)]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem normalVec_sq (f1 : Fin 6 → ℝ) :
    normalVec f1 * normalVec f1 = algebraMap ℝ Cl19 (∑ k : Fin 6, f1 k ^ 2) := by
  have h2 : (2 : ℝ) • (normalVec f1 * normalVec f1) =
      (2 : ℝ) • algebraMap ℝ Cl19 (∑ k : Fin 6, f1 k ^ 2) := by
    rw [two_smul]
    nth_rw 1 [show normalVec f1 * normalVec f1 =
        ∑ i : Fin 6, f1 i • (normalVec f1 * eHat (normalIdx i)) from by
      simp only [normalVec, Finset.mul_sum, Algebra.mul_smul_comm]]
    nth_rw 1 [show normalVec f1 * normalVec f1 =
        ∑ i : Fin 6, f1 i • (eHat (normalIdx i) * normalVec f1) from by
      simp only [normalVec, Finset.sum_mul, Algebra.smul_mul_assoc]]
    rw [← Finset.sum_add_distrib]
    simp only [← smul_add, normalVec_mul_eHat_add_swap, Algebra.algebraMap_eq_smul_one,
      smul_smul, ← Finset.sum_smul, Finset.mul_sum]
    congr 1; exact sum_univ_congr fun i ↦ by ring
  exact smul_right_injective Cl19 (show (2 : ℝ) ≠ 0 by norm_num) h2

/-- Spinor norm identity $\tilde{\psi}_1 \psi_1 = f^2 + \sum_{k=4}^9 (f^{1k})^2$ for
`type2SpinFieldOp`. -/
theorem reverse_type2SpinFieldOp_mul_self (f : ℝ) (f1 : Fin 6 → ℝ) :
    reverse (type2SpinFieldOp f f1) * type2SpinFieldOp f f1 =
      algebraMap ℝ Cl19 (f ^ 2 + ∑ k : Fin 6, f1 k ^ 2) := by
  rw [show type2SpinFieldOp f f1 = type2SpinField f f1 by rw [type2SpinFieldOp_def,
    type2SpinField_def]]
  exact reverse_type2SpinField_mul_self f f1

private theorem normalVec_mul_eHat_eq (f1 : Fin 6 → ℝ) (i : Fin 6) :
    normalVec f1 * eHat (normalIdx i) =
      -(eHat (normalIdx i) * normalVec f1) + algebraMap ℝ Cl19 (2 * f1 i) := by
  rw [← add_sub_cancel_right (normalVec f1 * eHat (normalIdx i))
    (eHat (normalIdx i) * normalVec f1), normalVec_mul_eHat_add_swap]; abel

private theorem normalVec_conj_eHat (f1 : Fin 6 → ℝ) (i : Fin 6) :
    normalVec f1 * eHat (normalIdx i) * normalVec f1 =
      -(∑ k : Fin 6, f1 k ^ 2) • eHat (normalIdx i) + (2 * f1 i) • normalVec f1 := by
  rw [normalVec_mul_eHat_eq, add_mul, neg_mul, mul_assoc, normalVec_sq, ← Algebra.commutes,
    ← Algebra.smul_def, ← Algebra.smul_def, ← neg_smul]

private theorem normalVec_conj_bivector (f1 : Fin 6 → ℝ) (i j : Fin 6) :
    normalVec f1 * (eHat (normalIdx i) * eHat (normalIdx j)) * normalVec f1 =
      (∑ k : Fin 6, f1 k ^ 2) • (eHat (normalIdx i) * eHat (normalIdx j)) -
      (2 * f1 j) • (eHat (normalIdx i) * normalVec f1) +
      (2 * f1 i) • (eHat (normalIdx j) * normalVec f1) := by
  rw [show normalVec f1 * (eHat (normalIdx i) * eHat (normalIdx j)) * normalVec f1 =
      (normalVec f1 * eHat (normalIdx i)) * eHat (normalIdx j) * normalVec f1 from by
    noncomm_ring, normalVec_mul_eHat_eq, add_mul, add_mul, neg_mul, neg_mul,
    mul_assoc (eHat (normalIdx i)), mul_assoc (eHat (normalIdx i)), normalVec_conj_eHat,
    mul_add, mul_smul_comm, mul_smul_comm, neg_add, neg_smul, neg_neg,
    mul_assoc (algebraMap ℝ Cl19 (2 * f1 i)), ← Algebra.smul_def, sub_eq_add_neg]

private theorem sum_smul_eHat_mul_normalVec (c f1 : Fin 6 → ℝ) (E : Cl19) :
    (∑ i : Fin 6, c i • (E * normalVec f1)) =
      ∑ k : Fin 6, (f1 k * ∑ i : Fin 6, c i) • (E * eHat (normalIdx k)) := by
  simp only [normalVec, Finset.mul_sum, Finset.smul_sum, Algebra.mul_smul_comm, smul_smul]
  rw [Finset.sum_comm]; refine sum_univ_congr fun k ↦ ?_
  rw [← Finset.sum_smul]; congr 1; exact sum_univ_congr fun i ↦ mul_comm _ _

/-- Exact induced tangent connection $\omega'^{\mu\nu}_\alpha$ under Type 2 spin field
multiplication (Section 3.2.1 / Appendix B, resolving the printed factor-of-$2$ discrepancy in
$\omega'^{1\mu}_\alpha$). -/
def type2ProdOmega (f : (Fin 4 → ℝ) → ℝ) (f1 : (Fin 4 → ℝ) → Fin 6 → ℝ)
    (omega₂ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (H₂ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ) (x : Fin 4 → ℝ) (alpha mu nu : Fin 4) : ℝ :=
  if mu = 1 ∧ nu = 1 then 0
  else if mu = 1 then omega₂ x alpha 1 nu * (f x ^ 2 - ∑ k : Fin 6, f1 x k ^ 2) -
    2 * (∑ k : Fin 6, H₂ x alpha nu k * (f x * f1 x k))
  else if nu = 1 then -(omega₂ x alpha 1 mu * (f x ^ 2 - ∑ k : Fin 6, f1 x k ^ 2) -
    2 * (∑ k : Fin 6, H₂ x alpha mu k * (f x * f1 x k)))
  else omega₂ x alpha mu nu

/-- Defining formula for `type2ProdOmega`. -/
theorem type2ProdOmega_def (f : (Fin 4 → ℝ) → ℝ) (f1 : (Fin 4 → ℝ) → Fin 6 → ℝ)
    (omega₂ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (H₂ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ) (x : Fin 4 → ℝ) (alpha mu nu : Fin 4) :
    type2ProdOmega f f1 omega₂ H₂ x alpha mu nu =
      if mu = 1 ∧ nu = 1 then 0
      else if mu = 1 then omega₂ x alpha 1 nu * (f x ^ 2 - ∑ k : Fin 6, f1 x k ^ 2) -
        2 * (∑ k : Fin 6, H₂ x alpha nu k * (f x * f1 x k))
      else if nu = 1 then -(omega₂ x alpha 1 mu * (f x ^ 2 - ∑ k : Fin 6, f1 x k ^ 2) -
        2 * (∑ k : Fin 6, H₂ x alpha mu k * (f x * f1 x k)))
      else omega₂ x alpha mu nu := by unfold type2ProdOmega; rfl

/-- Exact induced extrinsic curvature $H'^{\mu i}_\alpha$ under Type 2 spin field multiplication
(Section 3.2.1 / Appendix B, resolving the printed diagonal-term and factor-of-$2$
discrepancies). -/
def type2ProdH (f : (Fin 4 → ℝ) → ℝ) (f1 : (Fin 4 → ℝ) → Fin 6 → ℝ)
    (omega₂ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (H₁ H₂ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ)
    (A₂ : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ)
    (x : Fin 4 → ℝ) (alpha mu : Fin 4) (i : Fin 6) : ℝ :=
  if mu = 1 then H₁ x alpha 1 i + H₂ x alpha 1 i * (f x ^ 2 - ∑ k : Fin 6, f1 x k ^ 2) -
    2 * (∑ k : Fin 6, A₂ x alpha i k * (f x * f1 x k)) +
    2 * (∑ k : Fin 6, H₂ x alpha 1 k * (f1 x k * f1 x i))
  else H₁ x alpha mu i + H₂ x alpha mu i * (f x ^ 2 + ∑ k : Fin 6, f1 x k ^ 2) -
    2 * omega₂ x alpha mu 1 * (f x * f1 x i) -
    2 * (∑ k : Fin 6, H₂ x alpha mu k * (f1 x i * f1 x k))

/-- Defining formula for `type2ProdH`. -/
theorem type2ProdH_def (f : (Fin 4 → ℝ) → ℝ) (f1 : (Fin 4 → ℝ) → Fin 6 → ℝ)
    (omega₂ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (H₁ H₂ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ)
    (A₂ : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ)
    (x : Fin 4 → ℝ) (alpha mu : Fin 4) (i : Fin 6) :
    type2ProdH f f1 omega₂ H₁ H₂ A₂ x alpha mu i =
      if mu = 1 then H₁ x alpha 1 i + H₂ x alpha 1 i * (f x ^ 2 - ∑ k : Fin 6, f1 x k ^ 2) -
        2 * (∑ k : Fin 6, A₂ x alpha i k * (f x * f1 x k)) +
        2 * (∑ k : Fin 6, H₂ x alpha 1 k * (f1 x k * f1 x i))
      else H₁ x alpha mu i + H₂ x alpha mu i * (f x ^ 2 + ∑ k : Fin 6, f1 x k ^ 2) -
        2 * omega₂ x alpha mu 1 * (f x * f1 x i) -
        2 * (∑ k : Fin 6, H₂ x alpha mu k * (f1 x i * f1 x k)) := by unfold type2ProdH; rfl

/-- Exact induced normal bundle gauge field $A'^{ij}_\alpha$ under Type 2 spin field
multiplication (Section 3.2.1 / Appendix B, resolving the printed summation-range discrepancy). -/
def type2ProdA (f : (Fin 4 → ℝ) → ℝ) (f1 : (Fin 4 → ℝ) → Fin 6 → ℝ)
    (H₂ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ)
    (A₁ A₂ : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ)
    (x : Fin 4 → ℝ) (alpha : Fin 4) (i j : Fin 6) : ℝ :=
  A₁ x alpha i j + A₂ x alpha i j * (f x ^ 2 + ∑ k : Fin 6, f1 x k ^ 2) +
    2 * (∑ m : Fin 6, A₂ x alpha j m * (f1 x i * f1 x m)) -
    2 * (∑ m : Fin 6, A₂ x alpha i m * (f1 x j * f1 x m)) +
    2 * H₂ x alpha 1 i * (f x * f1 x j) - 2 * H₂ x alpha 1 j * (f x * f1 x i)

/-- Defining formula for `type2ProdA`. -/
theorem type2ProdA_def (f : (Fin 4 → ℝ) → ℝ) (f1 : (Fin 4 → ℝ) → Fin 6 → ℝ)
    (H₂ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ)
    (A₁ A₂ : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ)
    (x : Fin 4 → ℝ) (alpha : Fin 4) (i j : Fin 6) :
    type2ProdA f f1 H₂ A₁ A₂ x alpha i j =
      A₁ x alpha i j + A₂ x alpha i j * (f x ^ 2 + ∑ k : Fin 6, f1 x k ^ 2) +
        2 * (∑ m : Fin 6, A₂ x alpha j m * (f1 x i * f1 x m)) -
        2 * (∑ m : Fin 6, A₂ x alpha i m * (f1 x j * f1 x m)) +
        2 * H₂ x alpha 1 i * (f x * f1 x j) - 2 * H₂ x alpha 1 j * (f x * f1 x i) := by
  unfold type2ProdA; rfl

private theorem type2Bivector_comm_killingBivector
    {omega₂ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {H₂ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ}
    {A₂ : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ}
    (homega₂ : ∀ x alpha mu nu, omega₂ x alpha mu nu = -omega₂ x alpha nu mu)
    (hA₂ : ∀ x alpha i j, A₂ x alpha i j = -A₂ x alpha j i)
    (x : Fin 4 → ℝ) (alpha : Fin 4) (k : Fin 6) :
    (eHat (tangentIdx 1) * eHat (normalIdx k)) * killingBivector omega₂ H₂ A₂ x alpha -
      killingBivector omega₂ H₂ A₂ x alpha * (eHat (tangentIdx 1) * eHat (normalIdx k)) =
      -(∑ beta : Fin 4, H₂ x alpha beta k • (eHat (tangentIdx 1) * eHat (tangentIdx beta))) +
      (∑ j : Fin 6, A₂ x alpha k j • (eHat (tangentIdx 1) * eHat (normalIdx j))) +
      (∑ beta : Fin 4, omega₂ x alpha 1 beta • (eHat (tangentIdx beta) * eHat (normalIdx k))) +
      (∑ i : Fin 6, H₂ x alpha 1 i • (eHat (normalIdx i) * eHat (normalIdx k))) := by
  have heta1 : eta (tangentIdx 1) = 1 := eta_tangentIdx_succ 0
  rw [show (eHat (tangentIdx 1) * eHat (normalIdx k)) * killingBivector omega₂ H₂ A₂ x alpha -
      killingBivector omega₂ H₂ A₂ x alpha * (eHat (tangentIdx 1) * eHat (normalIdx k)) =
      eHat (tangentIdx 1) * (eHat (normalIdx k) * killingBivector omega₂ H₂ A₂ x alpha -
        killingBivector omega₂ H₂ A₂ x alpha * eHat (normalIdx k)) +
      (eHat (tangentIdx 1) * killingBivector omega₂ H₂ A₂ x alpha -
        killingBivector omega₂ H₂ A₂ x alpha * eHat (tangentIdx 1)) * eHat (normalIdx k) from by
      noncomm_ring, eHat_normal_comm_killingBivector hA₂,
    eHat_tangent_comm_killingBivector homega₂, heta1]
  simp only [one_mul, mul_add, add_mul, mul_neg, Finset.mul_sum, Finset.sum_mul,
    mul_smul_comm, smul_mul_assoc]; abel

private theorem tangent_axis1_pair_sum (c : Fin 4 → ℝ) :
    ((1 / 4 : ℝ) • ∑ mu : Fin 4, ∑ nu : Fin 4,
      (if mu = 1 ∧ nu = 1 then 0 else if mu = 1 then c nu else if nu = 1 then -c mu else 0) •
        (eHat (tangentIdx mu) * eHat (tangentIdx nu))) =
      (1 / 2 : ℝ) • ∑ nu : Fin 4,
        (if nu = 1 then 0 else c nu) • (eHat (tangentIdx 1) * eHat (tangentIdx nu)) := by
  have hsplit (mu nu : Fin 4) :
      (if mu = 1 ∧ nu = 1 then 0 else if mu = 1 then c nu else if nu = 1 then -c mu else 0) •
        (eHat (tangentIdx mu) * eHat (tangentIdx nu)) =
      (if mu = 1 ∧ nu ≠ 1 then c nu • (eHat (tangentIdx 1) * eHat (tangentIdx nu)) else 0) +
      (if mu ≠ 1 ∧ nu = 1 then c mu • (eHat (tangentIdx 1) * eHat (tangentIdx mu)) else 0) := by
    by_cases hm : mu = 1 <;> by_cases hn : nu = 1
    · subst hm hn; simp
    · subst hm; simp [hn]
    · subst hn; simp [hm, eHat_mul_eHat_of_ne (tangentIdx_inj.ne.mpr hm), smul_neg]
    · simp [hm, hn]
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [show (∑ mu : Fin 4, ∑ nu : Fin 4, if mu = 1 ∧ nu ≠ 1 then
        c nu • (eHat (tangentIdx 1) * eHat (tangentIdx nu)) else 0) =
      ∑ nu : Fin 4, if nu = 1 then 0 else c nu • (eHat (tangentIdx 1) * eHat (tangentIdx nu)) from
      by rw [Finset.sum_comm]
         exact sum_univ_congr fun nu ↦ by by_cases hn : nu = 1 <;> simp [hn],
    show (∑ mu : Fin 4, ∑ nu : Fin 4, if mu ≠ 1 ∧ nu = 1 then
        c mu • (eHat (tangentIdx 1) * eHat (tangentIdx mu)) else 0) =
      ∑ mu : Fin 4, if mu = 1 then 0 else c mu • (eHat (tangentIdx 1) * eHat (tangentIdx mu)) from
      sum_univ_congr fun mu ↦ by by_cases hm : mu = 1 <;> simp [hm],
    ← two_smul ℝ, smul_smul, show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num]
  congr 1; exact sum_univ_congr fun nu ↦ by split_ifs <;> simp

private theorem normal_antisymm_pair_sum (g h : Fin 6 → ℝ) :
    (∑ k : Fin 6, ∑ i : Fin 6, (g i * h k) • (eHat (normalIdx i) * eHat (normalIdx k))) =
      (∑ k : Fin 6, (g k * h k) • (1 : Cl19)) + (1 / 4 : ℝ) • ∑ i : Fin 6, ∑ j : Fin 6,
        (2 * g i * h j - 2 * g j * h i) • (eHat (normalIdx i) * eHat (normalIdx j)) := by
  have hpt (i j : Fin 6) : (2 * g i * h j) • (eHat (normalIdx i) * eHat (normalIdx j)) +
      (2 * g j * h i) • (eHat (normalIdx j) * eHat (normalIdx i)) =
      (2 * g i * h j - 2 * g j * h i) • (eHat (normalIdx i) * eHat (normalIdx j)) +
      (if i = j then (4 * g i * h i) • (1 : Cl19) else 0) := by
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, sub_self, zero_smul, zero_add, eHat_mul_self,
        eta_normalIdx, map_one, ← add_smul]; congr 1; ring
    · simp only [hij, ↓reduceIte, add_zero,
        eHat_mul_eHat_of_ne (normalIdx_inj.ne.mpr (Ne.symm hij)), smul_neg, ← sub_eq_add_neg,
        ← sub_smul]
  have hsum : (2 : ℝ) • (∑ i : Fin 6, ∑ j : Fin 6,
        (2 * g i * h j) • (eHat (normalIdx i) * eHat (normalIdx j))) =
      (∑ i : Fin 6, ∑ j : Fin 6,
        (2 * g i * h j - 2 * g j * h i) • (eHat (normalIdx i) * eHat (normalIdx j))) +
      (4 : ℝ) • ∑ k : Fin 6, (g k * h k) • (1 : Cl19) := by
    rw [two_smul]; nth_rw 2 [Finset.sum_comm]; rw [← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib, hpt, Finset.sum_add_distrib]; congr 1
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.smul_sum, smul_smul]
    exact sum_univ_congr fun k ↦ congrArg (· • (1 : Cl19)) (by ring)
  exact smul_right_injective Cl19 (show (4 : ℝ) ≠ 0 by norm_num) (by
    dsimp only; rw [show (4 : ℝ) • ∑ k : Fin 6, ∑ i : Fin 6,
        (g i * h k) • (eHat (normalIdx i) * eHat (normalIdx k)) =
        (2 : ℝ) • ∑ i : Fin 6, ∑ j : Fin 6,
          (2 * g i * h j) • (eHat (normalIdx i) * eHat (normalIdx j)) from by
      rw [Finset.sum_comm]; simp only [Finset.smul_sum, smul_smul]
      exact sum_univ_congr fun i ↦ sum_univ_congr fun j ↦ congrArg (· • _) (by ring),
      hsum, smul_add, smul_smul, show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, one_smul, add_comm])

private theorem type2_comm_killingBivector
    (f : (Fin 4 → ℝ) → ℝ) (f1 : (Fin 4 → ℝ) → Fin 6 → ℝ)
    {omega₂ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {H₂ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ}
    {A₂ : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ}
    (homega₂ : ∀ x alpha mu nu, omega₂ x alpha mu nu = -omega₂ x alpha nu mu)
    (hA₂ : ∀ x alpha i j, A₂ x alpha i j = -A₂ x alpha j i)
    (x : Fin 4 → ℝ) (alpha : Fin 4) :
    f x • ((eHat (tangentIdx 1) * normalVec (f1 x)) * killingBivector omega₂ H₂ A₂ x alpha -
        killingBivector omega₂ H₂ A₂ x alpha * (eHat (tangentIdx 1) * normalVec (f1 x))) =
      ((1 / 4 : ℝ) • ∑ mu : Fin 4, ∑ nu : Fin 4,
        (if mu = 1 ∧ nu = 1 then 0
         else if mu = 1 then -2 * (∑ k : Fin 6, H₂ x alpha nu k * (f x * f1 x k))
         else if nu = 1 then 2 * (∑ k : Fin 6, H₂ x alpha mu k * (f x * f1 x k))
         else 0) • (eHat (tangentIdx mu) * eHat (tangentIdx nu))) +
      ((1 / 2 : ℝ) • ∑ mu : Fin 4, ∑ i : Fin 6,
        (if mu = 1 then -2 * (∑ k : Fin 6, A₂ x alpha i k * (f x * f1 x k))
         else -2 * omega₂ x alpha mu 1 * (f x * f1 x i)) •
          (eHat (tangentIdx mu) * eHat (normalIdx i))) +
      ((1 / 4 : ℝ) • ∑ i : Fin 6, ∑ j : Fin 6,
        (2 * H₂ x alpha 1 i * (f x * f1 x j) - 2 * H₂ x alpha 1 j * (f x * f1 x i)) •
          (eHat (normalIdx i) * eHat (normalIdx j))) := by
  classical
  have hV : (eHat (tangentIdx 1) * normalVec (f1 x)) * killingBivector omega₂ H₂ A₂ x alpha -
      killingBivector omega₂ H₂ A₂ x alpha * (eHat (tangentIdx 1) * normalVec (f1 x)) =
      ∑ k : Fin 6, f1 x k •
        ((eHat (tangentIdx 1) * eHat (normalIdx k)) * killingBivector omega₂ H₂ A₂ x alpha -
          killingBivector omega₂ H₂ A₂ x alpha * (eHat (tangentIdx 1) * eHat (normalIdx k))) := by
    simp only [eHat1_mul_normalVec_eq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_sub]
  conv_lhs =>
    rw [hV]
    simp only [type2Bivector_comm_killingBivector homega₂ hA₂ x alpha, smul_add, smul_neg,
      Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.smul_sum, smul_smul]
  set T1 := -(∑ k : Fin 6, ∑ beta : Fin 4,
    (f x * (f1 x k * H₂ x alpha beta k)) • (eHat (tangentIdx 1) * eHat (tangentIdx beta)))
  set T2 := ∑ k : Fin 6, ∑ j : Fin 6,
    (f x * (f1 x k * A₂ x alpha k j)) • (eHat (tangentIdx 1) * eHat (normalIdx j))
  set T3 := ∑ k : Fin 6, ∑ beta : Fin 4,
    (f x * (f1 x k * omega₂ x alpha 1 beta)) • (eHat (tangentIdx beta) * eHat (normalIdx k))
  set T4 := ∑ k : Fin 6, ∑ i : Fin 6,
    (f x * (f1 x k * H₂ x alpha 1 i)) • (eHat (normalIdx i) * eHat (normalIdx k))
  set D := ∑ k : Fin 6, (H₂ x alpha 1 k * f x * f1 x k) • (1 : Cl19)
  have ht1 : T1 = ((1 / 4 : ℝ) • ∑ mu : Fin 4, ∑ nu : Fin 4,
      (if mu = 1 ∧ nu = 1 then 0
       else if mu = 1 then -2 * (∑ k : Fin 6, H₂ x alpha nu k * (f x * f1 x k))
       else if nu = 1 then 2 * (∑ k : Fin 6, H₂ x alpha mu k * (f x * f1 x k))
       else 0) • (eHat (tangentIdx mu) * eHat (tangentIdx nu))) - D := by
    have hrhs := tangent_axis1_pair_sum (fun nu ↦ -2 * ∑ k : Fin 6, H₂ x alpha nu k *
      (f x * f1 x k))
    conv_lhs at hrhs => simp only [show ∀ r : ℝ, -(-2 * r) = 2 * r from fun r ↦ by ring]
    conv_rhs at hrhs => simp only [Finset.smul_sum, smul_smul]
    rw [hrhs, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : Fin 4))]
    simp only [↓reduceIte, mul_zero, zero_smul, zero_add]
    have htail : ∑ beta ∈ Finset.univ.erase (1 : Fin 4),
        (1 / 2 * if beta = 1 then 0 else -2 * ∑ k : Fin 6, H₂ x alpha beta k *
          (f x * f1 x k)) • (eHat (tangentIdx 1) * eHat (tangentIdx beta)) =
        -(∑ beta ∈ Finset.univ.erase (1 : Fin 4), ∑ k : Fin 6,
          (f x * (f1 x k * H₂ x alpha beta k)) •
            (eHat (tangentIdx 1) * eHat (tangentIdx beta))) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun beta hb ↦ ?_
      simp only [(Finset.mem_erase.mp hb).1, ↓reduceIte, ← neg_smul, ← Finset.sum_smul]
      congr 1; simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact sum_univ_congr fun k ↦ by ring
    dsimp only [T1, D]; rw [htail, Finset.sum_comm,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : Fin 4)), eHat_tangent1_sq,
      show ∑ k : Fin 6, (f x * (f1 x k * H₂ x alpha 1 k)) • (1 : Cl19) =
        ∑ k : Fin 6, (H₂ x alpha 1 k * f x * f1 x k) • (1 : Cl19) from
      sum_univ_congr fun k ↦ congrArg (· • (1 : Cl19)) (by ring)]; abel
  have ht2 : T2 + T3 = (1 / 2 : ℝ) • ∑ mu : Fin 4, ∑ i : Fin 6,
      (if mu = 1 then -2 * (∑ k : Fin 6, A₂ x alpha i k * (f x * f1 x k))
       else -2 * omega₂ x alpha mu 1 * (f x * f1 x i)) •
        (eHat (tangentIdx mu) * eHat (normalIdx i)) := by
    have ha : T2 = (1 / 2 : ℝ) • ∑ i : Fin 6,
        (-2 * ∑ k : Fin 6, A₂ x alpha i k * (f x * f1 x k)) •
          (eHat (tangentIdx 1) * eHat (normalIdx i)) := by
      dsimp [T2]; rw [Finset.sum_comm]
      simp only [Finset.smul_sum, Finset.mul_sum, Finset.sum_smul, smul_smul]
      exact sum_univ_congr fun i ↦ sum_univ_congr fun k ↦ by
        rw [hA₂ x alpha k i]; exact congrArg (· • _) (by ring)
    have hb : T3 = (1 / 2 : ℝ) • ∑ mu : Fin 4, ∑ i : Fin 6,
        (if mu = 1 then 0 else -2 * omega₂ x alpha mu 1 * (f x * f1 x i)) •
          (eHat (tangentIdx mu) * eHat (normalIdx i)) := by
      dsimp [T3]; rw [Finset.sum_comm]; simp only [Finset.smul_sum]
      refine sum_univ_congr fun mu ↦ sum_univ_congr fun i ↦ ?_
      by_cases hm : mu = 1
      · subst hm; simp [show omega₂ x alpha 1 1 = 0 by linarith [homega₂ x alpha 1 1]]
      · simp only [hm, ↓reduceIte, homega₂ x alpha 1 mu, smul_smul]
        exact congrArg (· • _) (by ring)
    rw [ha, hb, ← smul_add]; congr 1
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : Fin 4)),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : Fin 4))]
    simp only [↓reduceIte, zero_smul, Finset.sum_const_zero, zero_add]; congr 1
  have ht3 : T4 = D + (1 / 4 : ℝ) • ∑ i : Fin 6, ∑ j : Fin 6,
      (2 * H₂ x alpha 1 i * (f x * f1 x j) - 2 * H₂ x alpha 1 j * (f x * f1 x i)) •
        (eHat (normalIdx i) * eHat (normalIdx j)) := by
    rw [show T4 = ∑ k : Fin 6, ∑ i : Fin 6, (H₂ x alpha 1 i * (f x * f1 x k)) •
        (eHat (normalIdx i) * eHat (normalIdx k)) from
      sum_univ_congr fun k ↦ sum_univ_congr fun i ↦ congrArg (· • _) (by ring),
      show D = ∑ k : Fin 6, (H₂ x alpha 1 k * (f x * f1 x k)) • (1 : Cl19) from
      sum_univ_congr fun k ↦ congrArg (· • (1 : Cl19)) (by ring),
      normal_antisymm_pair_sum (fun i ↦ H₂ x alpha 1 i) (fun k ↦ f x * f1 x k)]
  rw [add_assoc T1 T2 T3, ht1, ht2, ht3]; abel

private theorem type2V_comm_tangent_of_ne (f1 : Fin 6 → ℝ) {mu : Fin 4} (hm : mu ≠ 1) :
    (eHat (tangentIdx 1) * normalVec f1) * eHat (tangentIdx mu) =
      eHat (tangentIdx mu) * (eHat (tangentIdx 1) * normalVec f1) := by
  rw [mul_assoc, normalVec_comm_tangent f1 mu, mul_neg, ← mul_assoc,
    eHat_mul_eHat_of_ne (tangentIdx_inj.ne.mpr (Ne.symm hm)), neg_mul, neg_neg, mul_assoc]

private theorem type2V_sq (f1 : Fin 6 → ℝ) :
    (eHat (tangentIdx 1) * normalVec f1) * (eHat (tangentIdx 1) * normalVec f1) =
      -algebraMap ℝ Cl19 (∑ k : Fin 6, f1 k ^ 2) := by
  rw [show (eHat (tangentIdx 1) * normalVec f1) * (eHat (tangentIdx 1) * normalVec f1) =
      eHat (tangentIdx 1) * (normalVec f1 * eHat (tangentIdx 1)) * normalVec f1 from by
    noncomm_ring, normalVec_comm_tangent f1 1,
    show eHat (tangentIdx 1) * -(eHat (tangentIdx 1) * normalVec f1) * normalVec f1 =
      -(eHat (tangentIdx 1) * eHat (tangentIdx 1)) * (normalVec f1 * normalVec f1) from by
    noncomm_ring, eHat_tangent1_sq, neg_mul, one_mul, normalVec_sq]

private theorem type2V_conj_normal_eHat (f1 : Fin 6 → ℝ) (i : Fin 6) :
    (eHat (tangentIdx 1) * normalVec f1) * eHat (normalIdx i) *
        (eHat (tangentIdx 1) * normalVec f1) =
      normalVec f1 * eHat (normalIdx i) * normalVec f1 := by
  rw [show (eHat (tangentIdx 1) * normalVec f1) * eHat (normalIdx i) *
      (eHat (tangentIdx 1) * normalVec f1) = eHat (tangentIdx 1) * normalVec f1 *
      (eHat (normalIdx i) * eHat (tangentIdx 1)) * normalVec f1 from by noncomm_ring,
    eHat_mul_eHat_of_ne (normalIdx_ne_tangentIdx i 1),
    show eHat (tangentIdx 1) * normalVec f1 * -(eHat (tangentIdx 1) * eHat (normalIdx i)) *
        normalVec f1 = -(eHat (tangentIdx 1) * (normalVec f1 * eHat (tangentIdx 1)) *
        eHat (normalIdx i) * normalVec f1) from by noncomm_ring,
    normalVec_comm_tangent f1 1,
    show -(eHat (tangentIdx 1) * -(eHat (tangentIdx 1) * normalVec f1) *
        eHat (normalIdx i) * normalVec f1) = (eHat (tangentIdx 1) * eHat (tangentIdx 1)) *
        (normalVec f1 * eHat (normalIdx i) * normalVec f1) from by noncomm_ring,
    eHat_tangent1_sq, one_mul]

private theorem type2V_conj_normal_bivector (f1 : Fin 6 → ℝ) (i j : Fin 6) :
    -((eHat (tangentIdx 1) * normalVec f1) * (eHat (normalIdx i) * eHat (normalIdx j)) *
        (eHat (tangentIdx 1) * normalVec f1)) =
      normalVec f1 * (eHat (normalIdx i) * eHat (normalIdx j)) * normalVec f1 := by
  have hij1 : eHat (normalIdx i) * eHat (normalIdx j) * eHat (tangentIdx 1) =
      eHat (tangentIdx 1) * (eHat (normalIdx i) * eHat (normalIdx j)) := by
    rw [mul_assoc, eHat_mul_eHat_of_ne (normalIdx_ne_tangentIdx j 1), mul_neg, ← mul_assoc,
      eHat_mul_eHat_of_ne (normalIdx_ne_tangentIdx i 1), neg_mul, neg_neg, mul_assoc]
  rw [show -((eHat (tangentIdx 1) * normalVec f1) * (eHat (normalIdx i) * eHat (normalIdx j)) *
      (eHat (tangentIdx 1) * normalVec f1)) = -(eHat (tangentIdx 1) * normalVec f1 *
      (eHat (normalIdx i) * eHat (normalIdx j) * eHat (tangentIdx 1)) * normalVec f1) from by
    noncomm_ring, hij1,
    show -(eHat (tangentIdx 1) * normalVec f1 *
        (eHat (tangentIdx 1) * (eHat (normalIdx i) * eHat (normalIdx j))) * normalVec f1) =
        -(eHat (tangentIdx 1) * (normalVec f1 * eHat (tangentIdx 1)) *
        (eHat (normalIdx i) * eHat (normalIdx j)) * normalVec f1) from by noncomm_ring,
    normalVec_comm_tangent f1 1,
    show -(eHat (tangentIdx 1) * -(eHat (tangentIdx 1) * normalVec f1) *
        (eHat (normalIdx i) * eHat (normalIdx j)) * normalVec f1) =
        (eHat (tangentIdx 1) * eHat (tangentIdx 1)) *
        (normalVec f1 * (eHat (normalIdx i) * eHat (normalIdx j)) * normalVec f1) from by
      noncomm_ring, eHat_tangent1_sq, one_mul]

private theorem type2_quad_killingBivector (f1 : (Fin 4 → ℝ) → Fin 6 → ℝ)
    {omega₂ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {H₂ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ}
    {A₂ : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ}
    (homega₂ : ∀ x alpha mu nu, omega₂ x alpha mu nu = -omega₂ x alpha nu mu)
    (hA₂ : ∀ x alpha i j, A₂ x alpha i j = -A₂ x alpha j i)
    (x : Fin 4 → ℝ) (alpha : Fin 4) :
    -((eHat (tangentIdx 1) * normalVec (f1 x)) * killingBivector omega₂ H₂ A₂ x alpha *
        (eHat (tangentIdx 1) * normalVec (f1 x))) =
      ((1 / 4 : ℝ) • ∑ mu : Fin 4, ∑ nu : Fin 4,
        (if mu = 1 ∧ nu = 1 then 0
         else if mu = 1 then -omega₂ x alpha 1 nu * (∑ k : Fin 6, f1 x k ^ 2)
         else if nu = 1 then omega₂ x alpha 1 mu * (∑ k : Fin 6, f1 x k ^ 2)
         else omega₂ x alpha mu nu * (∑ k : Fin 6, f1 x k ^ 2)) •
          (eHat (tangentIdx mu) * eHat (tangentIdx nu))) +
      ((1 / 2 : ℝ) • ∑ mu : Fin 4, ∑ i : Fin 6,
        (if mu = 1 then
          -H₂ x alpha 1 i * (∑ k : Fin 6, f1 x k ^ 2) +
            2 * (∑ k : Fin 6, H₂ x alpha 1 k * (f1 x k * f1 x i))
         else
          H₂ x alpha mu i * (∑ k : Fin 6, f1 x k ^ 2) -
            2 * (∑ k : Fin 6, H₂ x alpha mu k * (f1 x i * f1 x k))) •
          (eHat (tangentIdx mu) * eHat (normalIdx i))) +
      ((1 / 4 : ℝ) • ∑ i : Fin 6, ∑ j : Fin 6,
        (A₂ x alpha i j * (∑ k : Fin 6, f1 x k ^ 2) +
          2 * (∑ m : Fin 6, A₂ x alpha j m * (f1 x i * f1 x m)) -
          2 * (∑ m : Fin 6, A₂ x alpha i m * (f1 x j * f1 x m))) •
          (eHat (normalIdx i) * eHat (normalIdx j))) := by
  classical
  set w : Cl19 := normalVec (f1 x); set V : Cl19 := eHat (tangentIdx 1) * w
  set S : ℝ := ∑ k : Fin 6, f1 x k ^ 2
  have hV1 : V * eHat (tangentIdx 1) = -(eHat (tangentIdx 1) * V) := by
    rw [mul_assoc, normalVec_comm_tangent (f1 x) 1, mul_neg]
  have h1V : eHat (tangentIdx 1) * V = -(V * eHat (tangentIdx 1)) := by rw [hV1, neg_neg]
  simp only [killingBivector_def, mul_add, add_mul, neg_add]
  have hb1 : -(V * ((1 / 4 : ℝ) • ∑ mu : Fin 4, ∑ nu : Fin 4,
        omega₂ x alpha mu nu • (eHat (tangentIdx mu) * eHat (tangentIdx nu))) * V) =
      (1 / 4 : ℝ) • ∑ mu : Fin 4, ∑ nu : Fin 4,
        (if mu = 1 ∧ nu = 1 then 0
         else if mu = 1 then -omega₂ x alpha 1 nu * S
         else if nu = 1 then omega₂ x alpha 1 mu * S
         else omega₂ x alpha mu nu * S) • (eHat (tangentIdx mu) * eHat (tangentIdx nu)) := by
    simp only [Finset.mul_sum, Finset.sum_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      ← Finset.sum_neg_distrib, ← smul_neg]
    congr 1; refine sum_univ_congr fun mu ↦ sum_univ_congr fun nu ↦ ?_
    have hneg_conj (B : Cl19) (hBV : B * V = -(V * B)) : -(V * B * V) = -(S • B) := by
      rw [mul_assoc V, hBV, mul_neg, neg_neg, ← mul_assoc, type2V_sq (f1 x), neg_mul,
        ← Algebra.smul_def]
    by_cases hm : mu = 1 <;> by_cases hn : nu = 1
    · subst hm hn; simp [show omega₂ x alpha 1 1 = 0 by linarith [homega₂ x alpha 1 1]]
    · subst hm; simp only [hn, and_false, ↓reduceIte]
      rw [hneg_conj _ (by rw [mul_assoc, (type2V_comm_tangent_of_ne (f1 x) hn).symm,
        ← mul_assoc, h1V, neg_mul, mul_assoc]), smul_neg, smul_smul, ← neg_smul]
      exact congrArg (· • _) (by ring)
    · subst hn; simp only [hm, and_true, ↓reduceIte]
      rw [hneg_conj _ (by rw [mul_assoc, h1V, mul_neg, ← mul_assoc,
        (type2V_comm_tangent_of_ne (f1 x) hm).symm, mul_assoc]), smul_neg, smul_smul,
        homega₂ x alpha mu 1, ← neg_smul]
      exact congrArg (· • _) (by ring)
    · simp only [hm, hn, and_self, ↓reduceIte]
      rw [show -(V * (eHat (tangentIdx mu) * eHat (tangentIdx nu)) * V) =
          S • (eHat (tangentIdx mu) * eHat (tangentIdx nu)) from by
        rw [mul_assoc V, show (eHat (tangentIdx mu) * eHat (tangentIdx nu)) * V =
            V * (eHat (tangentIdx mu) * eHat (tangentIdx nu)) from by
          rw [mul_assoc, (type2V_comm_tangent_of_ne (f1 x) hn).symm, ← mul_assoc,
            (type2V_comm_tangent_of_ne (f1 x) hm).symm, mul_assoc],
          ← mul_assoc, type2V_sq (f1 x), neg_mul, neg_neg, ← Algebra.smul_def], smul_smul]
  have hb2 : -(V * ((1 / 2 : ℝ) • ∑ mu : Fin 4, ∑ i : Fin 6,
        H₂ x alpha mu i • (eHat (tangentIdx mu) * eHat (normalIdx i))) * V) =
      (1 / 2 : ℝ) • ∑ mu : Fin 4, ∑ i : Fin 6,
        (if mu = 1 then
          -H₂ x alpha 1 i * S + 2 * (∑ k : Fin 6, H₂ x alpha 1 k * (f1 x k * f1 x i))
         else
          H₂ x alpha mu i * S - 2 * (∑ k : Fin 6, H₂ x alpha mu k * (f1 x i * f1 x k))) •
          (eHat (tangentIdx mu) * eHat (normalIdx i)) := by
    rw [show -(V * ((1 / 2 : ℝ) • ∑ mu : Fin 4, ∑ i : Fin 6,
        H₂ x alpha mu i • (eHat (tangentIdx mu) * eHat (normalIdx i))) * V) =
        (1 / 2 : ℝ) • ∑ mu : Fin 4, ∑ i : Fin 6,
          H₂ x alpha mu i • -(V * (eHat (tangentIdx mu) * eHat (normalIdx i)) * V) from by
      simp only [Finset.mul_sum, Finset.sum_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
        ← Finset.sum_neg_distrib, ← smul_neg]]
    congr 1; refine sum_univ_congr fun mu ↦ ?_
    let sgn : ℝ := if mu = 1 then -1 else 1
    have hVmu : V * eHat (tangentIdx mu) = sgn • (eHat (tangentIdx mu) * V) := by
      by_cases hm : mu = 1
      · subst hm; simp [sgn, hV1]
      · simp only [sgn, hm, ↓reduceIte, one_smul]; exact type2V_comm_tangent_of_ne (f1 x) hm
    have h1 (i : Fin 6) :
        H₂ x alpha mu i • -(V * (eHat (tangentIdx mu) * eHat (normalIdx i)) * V) =
        (sgn * (H₂ x alpha mu i * S)) • (eHat (tangentIdx mu) * eHat (normalIdx i)) +
        (-(sgn * (H₂ x alpha mu i * (2 * f1 x i)))) • (eHat (tangentIdx mu) * w) := by
      have hconj : -(V * (eHat (tangentIdx mu) * eHat (normalIdx i)) * V) =
          (-sgn) • (eHat (tangentIdx mu) * (V * eHat (normalIdx i) * V)) := by
        rw [← mul_assoc V, hVmu, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, ← neg_smul,
          mul_assoc, mul_assoc, ← mul_assoc V (eHat (normalIdx i)) V]
      rw [hconj, type2V_conj_normal_eHat, normalVec_conj_eHat]
      simp only [mul_add, mul_smul_comm, smul_add, smul_smul]
      congr 1 <;> exact congrArg (· • _) (by ring)
    have hcross : (∑ i : Fin 6,
          (-(sgn * (H₂ x alpha mu i * (2 * f1 x i)))) • (eHat (tangentIdx mu) * w)) =
        ∑ i : Fin 6, (-(sgn * (2 * ∑ k : Fin 6, H₂ x alpha mu k * (f1 x i * f1 x k)))) •
          (eHat (tangentIdx mu) * eHat (normalIdx i)) := by
      rw [sum_smul_eHat_mul_normalVec]; refine sum_univ_congr fun i ↦ congrArg (· • _) ?_
      simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]; exact sum_univ_congr fun k ↦ by ring
    simp_rw [h1]; rw [Finset.sum_add_distrib, hcross, ← Finset.sum_add_distrib]
    refine sum_univ_congr fun i ↦ ?_; rw [← add_smul]; congr 1
    by_cases hm : mu = 1
    · subst hm; simp only [sgn, ↓reduceIte, neg_one_mul, neg_neg]
      rw [show ∑ k : Fin 6, H₂ x alpha 1 k * (f1 x i * f1 x k) =
        ∑ k : Fin 6, H₂ x alpha 1 k * (f1 x k * f1 x i) from sum_univ_congr fun k ↦ by ring]
      ring
    · simp only [sgn, hm, ↓reduceIte]; ring
  have hb3 : -(V * ((1 / 4 : ℝ) • ∑ i : Fin 6, ∑ j : Fin 6,
        A₂ x alpha i j • (eHat (normalIdx i) * eHat (normalIdx j))) * V) =
      (1 / 4 : ℝ) • ∑ i : Fin 6, ∑ j : Fin 6,
        (A₂ x alpha i j * S + 2 * (∑ m : Fin 6, A₂ x alpha j m * (f1 x i * f1 x m)) -
          2 * (∑ m : Fin 6, A₂ x alpha i m * (f1 x j * f1 x m))) •
          (eHat (normalIdx i) * eHat (normalIdx j)) := by
    let T : Fin 6 → Fin 6 → ℝ := fun a b ↦ ∑ m : Fin 6, A₂ x alpha a m * (f1 x b * f1 x m)
    have hdiag_T : (∑ i : Fin 6, T i i) = 0 := by
      have hswap : (∑ i : Fin 6, T i i) = -∑ i : Fin 6, T i i := by
        calc (∑ i : Fin 6, T i i)
            = ∑ i : Fin 6, ∑ m : Fin 6, -(A₂ x alpha m i * (f1 x i * f1 x m)) :=
              sum_univ_congr fun i ↦ sum_univ_congr fun m ↦ by rw [hA₂ x alpha i m]; ring
          _ = -∑ m : Fin 6, ∑ i : Fin 6, A₂ x alpha m i * (f1 x m * f1 x i) := by
              rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
              exact sum_univ_congr fun m ↦ by
                rw [← Finset.sum_neg_distrib]; exact sum_univ_congr fun i ↦ by ring
      linarith
    have hinner (i j : Fin 6) :
        A₂ x alpha i j • -(V * (eHat (normalIdx i) * eHat (normalIdx j)) * V) =
          (A₂ x alpha i j * S) • (eHat (normalIdx i) * eHat (normalIdx j)) +
          ((-(2 * A₂ x alpha i j * f1 x j)) • (eHat (normalIdx i) * w) +
            (2 * A₂ x alpha i j * f1 x i) • (eHat (normalIdx j) * w)) := by
      rw [type2V_conj_normal_bivector, normalVec_conj_bivector, smul_add, smul_sub, smul_smul,
        smul_smul, smul_smul, sub_eq_add_neg, add_assoc]
      congr 1; congr 1
      · rw [← neg_smul]; exact congrArg (· • _) (by ring)
      · exact congrArg (· • _) (by ring)
    have hcross1 : (∑ i : Fin 6, ∑ j : Fin 6,
        (-(2 * A₂ x alpha i j * f1 x j)) • (eHat (normalIdx i) * w)) =
        ∑ i : Fin 6, ∑ j : Fin 6, (-2 * T i j) • (eHat (normalIdx i) * eHat (normalIdx j)) := by
      refine sum_univ_congr fun i ↦ ?_; rw [sum_smul_eHat_mul_normalVec]
      refine sum_univ_congr fun j ↦ congrArg (· • _) ?_
      simp only [T, Finset.mul_sum]; exact sum_univ_congr fun m ↦ by ring
    have hcross2 : (∑ i : Fin 6, ∑ j : Fin 6,
        (2 * A₂ x alpha i j * f1 x i) • (eHat (normalIdx j) * w)) =
        ∑ i : Fin 6, ∑ j : Fin 6, (2 * T j i) • (eHat (normalIdx i) * eHat (normalIdx j)) := by
      have hraw : (∑ i : Fin 6, ∑ j : Fin 6,
          (2 * A₂ x alpha i j * f1 x i) • (eHat (normalIdx j) * w)) =
          ∑ j : Fin 6, ∑ i : Fin 6, (-2 * T j i) • (eHat (normalIdx j) * eHat (normalIdx i)) := by
        rw [Finset.sum_comm]; refine sum_univ_congr fun j ↦ ?_; rw [sum_smul_eHat_mul_normalVec]
        refine sum_univ_congr fun i ↦ congrArg (· • _) ?_
        simp only [T, Finset.mul_sum]; exact sum_univ_congr fun m ↦ by rw [hA₂ x alpha m j]; ring
      have hflip : (∑ j : Fin 6, ∑ i : Fin 6,
          (-2 * T j i) • (eHat (normalIdx j) * eHat (normalIdx i))) +
          (∑ j : Fin 6, ∑ i : Fin 6, if j = i then (4 * T i i) • (1 : Cl19) else 0) =
          ∑ j : Fin 6, ∑ i : Fin 6, (2 * T j i) • (eHat (normalIdx i) * eHat (normalIdx j)) := by
        rw [← Finset.sum_add_distrib]; refine sum_univ_congr fun j ↦ ?_
        rw [← Finset.sum_add_distrib]; refine sum_univ_congr fun i ↦ ?_
        by_cases hij : j = i
        · subst hij; simp only [↓reduceIte, eHat_mul_self, eta_normalIdx, map_one, ← add_smul]
          congr 1; ring
        · simp only [hij, ↓reduceIte, add_zero, eHat_mul_eHat_of_ne (normalIdx_inj.ne.mpr hij),
            smul_neg, ← neg_smul]; congr 1; ring
      have hdz : (∑ j : Fin 6, ∑ i : Fin 6,
          if j = i then (4 * T i i) • (1 : Cl19) else 0) = 0 := by
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.sum_smul,
          ← Finset.mul_sum, hdiag_T, mul_zero, zero_smul]
      rw [hdz, add_zero] at hflip; rw [hraw, hflip, Finset.sum_comm]
    rw [show -(V * ((1 / 4 : ℝ) • ∑ i : Fin 6, ∑ j : Fin 6,
        A₂ x alpha i j • (eHat (normalIdx i) * eHat (normalIdx j))) * V) =
        (1 / 4 : ℝ) • ∑ i : Fin 6, ∑ j : Fin 6,
          A₂ x alpha i j • -(V * (eHat (normalIdx i) * eHat (normalIdx j)) * V) from by
      simp only [Finset.mul_sum, Finset.sum_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
        ← Finset.sum_neg_distrib, ← smul_neg]]
    congr 1; simp_rw [hinner, Finset.sum_add_distrib, hcross1, hcross2, ← add_assoc,
      ← Finset.sum_add_distrib]
    refine sum_univ_congr fun i ↦ sum_univ_congr fun j ↦ ?_
    rw [← add_smul, ← add_smul]; congr 1
    change A₂ x alpha i j * S + (-2 * T i j) + 2 * T j i =
      A₂ x alpha i j * S + 2 * T j i - 2 * T i j; ring
  rw [hb1, hb2, hb3]

/-- Exact Clifford conjugation of $\Omega^{(2)}_\alpha$ by the Type 2 spin field
$\psi_1 = f + \sum_{k=4}^9 f^{1k}\hat{e}_1\hat{e}_k$ when $\omega^{(2)}, A^{(2)}$ are
antisymmetric and $f^2 + \sum_k (f^{1k})^2 = 1$. -/
theorem type2SpinFieldOp_conj_killingBivector
    {f : (Fin 4 → ℝ) → ℝ} {f1 : (Fin 4 → ℝ) → Fin 6 → ℝ}
    {omega₂ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {H₁ H₂ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ}
    {A₁ A₂ : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ}
    (homega₂ : ∀ x alpha mu nu, omega₂ x alpha mu nu = -omega₂ x alpha nu mu)
    (hA₂ : ∀ x alpha i j, A₂ x alpha i j = -A₂ x alpha j i)
    (x : Fin 4 → ℝ) (alpha : Fin 4) (hnorm : f x ^ 2 + ∑ k : Fin 6, f1 x k ^ 2 = 1) :
    killingBivector 0 H₁ A₁ x alpha +
      type2SpinFieldOp (f x) (f1 x) * killingBivector omega₂ H₂ A₂ x alpha *
        reverse (type2SpinFieldOp (f x) (f1 x)) =
      killingBivector (type2ProdOmega f f1 omega₂ H₂)
        (type2ProdH f f1 omega₂ H₁ H₂ A₂) (type2ProdA f f1 H₂ A₁ A₂) x alpha := by
  classical
  set V : Cl19 := eHat (tangentIdx 1) * normalVec (f1 x)
  set Ω₂ : Cl19 := killingBivector omega₂ H₂ A₂ x alpha; set S : ℝ := ∑ k : Fin 6, f1 x k ^ 2
  have hconj : type2SpinFieldOp (f x) (f1 x) * Ω₂ * reverse (type2SpinFieldOp (f x) (f1 x)) =
      (f x ^ 2) • Ω₂ + f x • (V * Ω₂ - Ω₂ * V) - V * Ω₂ * V := by
    rw [reverse_type2SpinFieldOp, type2SpinFieldOp_def, ← eHat1_mul_normalVec_eq,
      show eHat (tangentIdx 1) * normalVec (f1 x) = V from rfl]
    simp only [Algebra.algebraMap_eq_smul_one, add_mul, mul_sub, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, one_mul, mul_one, smul_add, smul_sub, smul_smul, ← sq]; abel
  rw [hconj, sub_eq_add_neg, type2_comm_killingBivector f f1 homega₂ hA₂ x alpha,
    type2_quad_killingBivector f1 homega₂ hA₂ x alpha]
  simp only [killingBivector_def, Ω₂, smul_add, smul_smul, Pi.zero_apply, zero_smul,
    Finset.sum_const_zero, smul_zero, zero_add]
  rw [show ∀ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ a₄ b₄ c₄ : Cl19,
      (b₁ + c₁) + ((a₂ + b₂ + c₂) + (a₃ + b₃ + c₃) + (a₄ + b₄ + c₄)) =
        (a₂ + a₃ + a₄) + (b₁ + b₂ + b₃ + b₄) + (c₁ + c₂ + c₃ + c₄) from
      fun _ _ _ _ _ _ _ _ _ _ _ ↦ by abel]; congr 1
  · congr 1
    · rw [mul_comm (f x ^ 2) (1 / 4 : ℝ), ← smul_smul, ← smul_add, ← smul_add]
      congr 1; simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine sum_univ_congr fun mu ↦ sum_univ_congr fun nu ↦ ?_
      simp only [smul_smul, ← add_smul]; congr 1; rw [type2ProdOmega_def]
      by_cases hm : mu = 1 <;> by_cases hn : nu = 1
      · subst hm hn; simp [show omega₂ x alpha 1 1 = 0 by linarith [homega₂ x alpha 1 1]]
      · subst hm; simp only [hn, and_false, ↓reduceIte]; ring
      · subst hn; simp only [hm, and_true, ↓reduceIte]; rw [homega₂ x alpha mu 1]; ring
      · simp only [hm, hn, and_self, ↓reduceIte]
        rw [show f x ^ 2 * omega₂ x alpha mu nu + 0 + omega₂ x alpha mu nu * S =
          omega₂ x alpha mu nu * (f x ^ 2 + S) from by ring, hnorm, mul_one]
    · rw [mul_comm (f x ^ 2) (1 / 2 : ℝ), ← smul_smul, ← smul_add, ← smul_add, ← smul_add]
      congr 1; simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine sum_univ_congr fun mu ↦ sum_univ_congr fun i ↦ ?_
      simp only [smul_smul, ← add_smul]; congr 1; rw [type2ProdH_def]
      by_cases hm : mu = 1 <;> simp only [hm, ↓reduceIte] <;> ring
  · rw [mul_comm (f x ^ 2) (1 / 4 : ℝ), ← smul_smul, ← smul_add, ← smul_add, ← smul_add]
    congr 1; simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine sum_univ_congr fun i ↦ sum_univ_congr fun j ↦ ?_
    simp only [smul_smul, ← add_smul]; congr 1; rw [type2ProdA_def]; ring

/-- Main Type 2 solution-generation theorem (Section 3.2.1): if $\psi_1(x) = f(x) +
\sum_{k=4}^9 f^{1k}(x)\hat{e}_1\hat{e}_k$ satisfies $\tilde{\psi}_1\psi_1 = 1$ and solves
the Killing spin field equation with $\omega^{(1)} = 0$, $H^{(1)}$, and $A^{(1)}$, and $\psi_2$
solves the Killing spin field equation with antisymmetric $\omega^{(2)}, A^{(2)}$ and extrinsic
curvature $H^{(2)}$, then $\psi_1\psi_2$ solves the Killing spin field equation with induced
coefficients `type2ProdOmega`, `type2ProdH`, and `type2ProdA`. -/
theorem type2SpinFieldOp_mul_solves_killingSpinEq
    {U : Set (Fin 4 → ℝ)}
    {f : (Fin 4 → ℝ) → ℝ} {f1 : (Fin 4 → ℝ) → Fin 6 → ℝ} {ψ₂ : (Fin 4 → ℝ) → Cl19}
    {omega₂ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {H₁ H₂ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ}
    {A₁ A₂ : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ}
    (hks₁ : SatisfiesKillingSpinEq U (fun x ↦ type2SpinFieldOp (f x) (f1 x)) 0 H₁ A₁)
    (hks₂ : SatisfiesKillingSpinEq U ψ₂ omega₂ H₂ A₂)
    (homega₂ : ∀ x alpha mu nu, omega₂ x alpha mu nu = -omega₂ x alpha nu mu)
    (hA₂ : ∀ x alpha i j, A₂ x alpha i j = -A₂ x alpha j i)
    (hnorm : ∀ x ∈ U, f x ^ 2 + ∑ k : Fin 6, f1 x k ^ 2 = 1) :
    SatisfiesKillingSpinEq U (fun x ↦ type2SpinFieldOp (f x) (f1 x) * ψ₂ x)
      (type2ProdOmega f f1 omega₂ H₂) (type2ProdH f f1 omega₂ H₁ H₂ A₂)
      (type2ProdA f f1 H₂ A₁ A₂) := by
  have hnorm₁ : ∀ x ∈ U,
      reverse (type2SpinFieldOp (f x) (f1 x)) * type2SpinFieldOp (f x) (f1 x) = 1 :=
    fun x hx ↦ by rw [reverse_type2SpinFieldOp_mul_self, hnorm x hx, map_one]
  rw [satisfiesKillingSpinEq_iff]
  refine ⟨fun x hx ↦ (spinField_mul_killing_pde hks₁ hks₂ hnorm₁ hx).1, fun x hx alpha ↦ ?_⟩
  rw [(spinField_mul_killing_pde hks₁ hks₂ hnorm₁ hx).2 alpha,
    type2SpinFieldOp_conj_killingBivector homega₂ hA₂ x alpha (hnorm x hx)]

/-! ### Section 3.2.1 / Appendix B Discrepancy Counterexamples -/

/-- Counterexample for printed equation (698) / Appendix B line 850 ($\omega'^{1\mu}_\alpha$):
at $f = 0$, $f^{1k} = \delta^k_0$ (ambient index $4$, so $f^2 + \sum_k (f^{1k})^2 = 1$), and
$\omega^{(2)\;12}_\alpha = 1$, the true Clifford conjugation coefficient `type2ProdOmega` at
$(\mu, \nu) = (1, 2)$ is $-1$, whereas the printed formula (698) evaluates to $-2$. -/
theorem type2Prod_omega1mu_erratum_counterexample :
    let f : (Fin 4 → ℝ) → ℝ := fun _ ↦ 0
    let f1 : (Fin 4 → ℝ) → Fin 6 → ℝ := fun _ ↦ ![1, 0, 0, 0, 0, 0]
    let omega₂ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ :=
      fun _ _ mu nu ↦ if mu = 1 ∧ nu = 2 then 1 else if mu = 2 ∧ nu = 1 then -1 else 0
    let H₂ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ := fun _ _ _ _ ↦ 0
    let printedOmega12 : ℝ := omega₂ 0 0 1 2 * f 0 ^ 2 -
      2 * (eta (tangentIdx 1) * omega₂ 0 0 1 2) * (∑ k : Fin 6, f1 0 k ^ 2) -
      2 * (∑ k : Fin 6, H₂ 0 0 2 k * (f 0 * f1 0 k))
    f 0 ^ 2 + ∑ k : Fin 6, f1 0 k ^ 2 = 1 ∧ type2ProdOmega f f1 omega₂ H₂ 0 0 1 2 = -1 ∧
      printedOmega12 = -2 ∧ type2ProdOmega f f1 omega₂ H₂ 0 0 1 2 ≠ printedOmega12 := by
  have he1 : eta (tangentIdx 1) = 1 := eta_tangentIdx_succ 0
  simp only [type2ProdOmega_def, he1, Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- Counterexample for printed equation (705) / Appendix B line 852 ($H'^{1i}_\alpha$):
at $f = 0$, $f^{1k} = \delta^k_0$ (ambient index $4$), $H^{(2)\;14}_\alpha = 1$, and
$H^{(2)\;15}_\alpha = 1$, the true Clifford conjugation coefficient `type2ProdH` at
$(\mu, i) = (1, 0)$ is $+1$, whereas the printed formula (705) evaluates to $+4$. -/
theorem type2Prod_H1i_erratum_counterexample :
    let f : (Fin 4 → ℝ) → ℝ := fun _ ↦ 0
    let f1 : (Fin 4 → ℝ) → Fin 6 → ℝ := fun _ ↦ ![1, 0, 0, 0, 0, 0]
    let omega₂ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ := fun _ _ _ _ ↦ 0
    let H₁ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ := fun _ _ _ _ ↦ 0
    let H₂ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ :=
      fun _ _ mu i ↦ if mu = 1 ∧ (i = 0 ∨ i = 1) then 1 else 0
    let A₂ : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ := fun _ _ _ _ ↦ 0
    let printedH10 : ℝ := H₁ 0 0 1 0 +
      H₂ 0 0 1 0 * (f 0 ^ 2 - 2 * ∑ k : Fin 6, if k ≠ 0 then f1 0 k ^ 2 else 0) -
      2 * (∑ k : Fin 6, A₂ 0 0 0 k * (f 0 * f1 0 k)) +
      4 * (∑ k : Fin 6, H₂ 0 0 1 k * (f1 0 k * f1 0 0))
    f 0 ^ 2 + ∑ k : Fin 6, f1 0 k ^ 2 = 1 ∧ type2ProdH f f1 omega₂ H₁ H₂ A₂ 0 0 1 0 = 1 ∧
      printedH10 = 4 ∧ type2ProdH f f1 omega₂ H₁ H₂ A₂ 0 0 1 0 ≠ printedH10 := by
  simp only [type2ProdH_def, Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- Counterexample for printed equation (706) / Appendix B line 851 ($H'^{\mu i}_\alpha$,
$\mu \neq 1$): at $f = 0$, $f^{1k} = \delta^k_0$ (ambient index $4$), and $H^{(2)\;24}_\alpha = 1$
($\mu = 2$, $i = 0$), the true Clifford conjugation coefficient `type2ProdH` at $(2, 0)$ is $-1$,
whereas the printed formula (706) evaluates to $-2$. -/
theorem type2Prod_Hmui_erratum_counterexample :
    let f : (Fin 4 → ℝ) → ℝ := fun _ ↦ 0
    let f1 : (Fin 4 → ℝ) → Fin 6 → ℝ := fun _ ↦ ![1, 0, 0, 0, 0, 0]
    let omega₂ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ := fun _ _ _ _ ↦ 0
    let H₁ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ := fun _ _ _ _ ↦ 0
    let H₂ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ :=
      fun _ _ mu i ↦ if mu = 2 ∧ i = 0 then 1 else 0
    let A₂ : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ := fun _ _ _ _ ↦ 0
    let printedH20 : ℝ :=
      H₂ 0 0 2 0 * (f 0 ^ 2 + ∑ k : Fin 6, if k ≠ 0 then f1 0 k ^ 2 else 0) -
        2 * omega₂ 0 0 2 1 * (f 0 * f1 0 0) -
        2 * (∑ k : Fin 6, H₂ 0 0 2 k * (f1 0 0 * f1 0 k))
    f 0 ^ 2 + ∑ k : Fin 6, f1 0 k ^ 2 = 1 ∧ type2ProdH f f1 omega₂ H₁ H₂ A₂ 0 0 2 0 = -1 ∧
      printedH20 = -2 ∧ type2ProdH f f1 omega₂ H₁ H₂ A₂ 0 0 2 0 ≠ printedH20 := by
  simp only [type2ProdH_def, Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- Counterexample for printed equation (712) / Appendix B line 853 ($A'^{ij}_\alpha$):
at $f = 0$, $f^{1k} = \delta^k_0$ (ambient index $4$), and $A^{(2)\;45}_\alpha = 1$
(normal indices $(0, 1)$), the true Clifford conjugation coefficient `type2ProdA` at $(0, 1)$ is
$-1$, whereas the printed formula (712) evaluates to $-2$. -/
theorem type2Prod_Aij_erratum_counterexample :
    let f : (Fin 4 → ℝ) → ℝ := fun _ ↦ 0
    let f1 : (Fin 4 → ℝ) → Fin 6 → ℝ := fun _ ↦ ![1, 0, 0, 0, 0, 0]
    let H₂ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ := fun _ _ _ _ ↦ 0
    let A₁ : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ := fun _ _ _ _ ↦ 0
    let A₂ : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ :=
      fun _ _ i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
    let printedA01 : ℝ := A₁ 0 0 0 1 +
      A₂ 0 0 0 1 * (f 0 ^ 2 + ∑ k : Fin 6, if k ≠ 0 ∧ k ≠ 1 then f1 0 k ^ 2 else 0) +
      2 * (∑ m : Fin 6, A₂ 0 0 1 m * (f1 0 0 * f1 0 m)) -
      2 * (∑ m : Fin 6, A₂ 0 0 0 m * (f1 0 1 * f1 0 m)) +
      2 * H₂ 0 0 1 0 * (f 0 * f1 0 1) - 2 * H₂ 0 0 1 1 * (f 0 * f1 0 0)
    f 0 ^ 2 + ∑ k : Fin 6, f1 0 k ^ 2 = 1 ∧ type2ProdA f f1 H₂ A₁ A₂ 0 0 0 1 = -1 ∧
      printedA01 = -2 ∧ type2ProdA f f1 H₂ A₁ A₂ 0 0 0 1 ≠ printedA01 := by
  simp only [type2ProdA_def, Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-! ### Non-degenerate Witness for Type 2 Product Solution Generation -/

/-- Unconditional non-degenerate witness for `type2SpinFieldOp_mul_solves_killingSpinEq`:
multiplying a non-constant Type 2 spin field (with nonzero `type2Extrinsic` and
`type2NormalConnection`) on the left with the curved $S^3 \times \mathbb{R}$ spin field on the
right yields a Killing spin field solution on an open set $U$. -/
theorem type2SpinFieldOp_mul_nonvacuity :
    ∃ (U : Set (Fin 4 → ℝ)) (f : (Fin 4 → ℝ) → ℝ) (f1 : (Fin 4 → ℝ) → Fin 6 → ℝ)
      (ψ₂ : (Fin 4 → ℝ) → Cl19)
      (omega₂ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ)
      (H₁ H₂ : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ)
      (A₁ A₂ : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ)
      (x₀ : Fin 4 → ℝ),
      IsOpen U ∧ x₀ ∈ U ∧
        SatisfiesKillingSpinEq U (fun x ↦ type2SpinFieldOp (f x) (f1 x)) 0 H₁ A₁ ∧
        SatisfiesKillingSpinEq U ψ₂ omega₂ H₂ A₂ ∧
        (∀ x alpha mu nu, omega₂ x alpha mu nu = -omega₂ x alpha nu mu) ∧
        (∀ x alpha i j, A₂ x alpha i j = -A₂ x alpha j i) ∧
        (∀ x ∈ U, f x ^ 2 + ∑ k : Fin 6, f1 x k ^ 2 = 1) ∧
        SatisfiesKillingSpinEq U (fun x ↦ type2SpinFieldOp (f x) (f1 x) * ψ₂ x)
          (type2ProdOmega f f1 omega₂ H₂)
          (type2ProdH f f1 omega₂ H₁ H₂ A₂)
          (type2ProdA f f1 H₂ A₁ A₂) ∧
        H₂ x₀ 1 1 1 ≠ 0 := by
  let U : Set (Fin 4 → ℝ) := {x : Fin 4 → ℝ | |x 1| < 1 / 2}
  let f : (Fin 4 → ℝ) → ℝ := fun x ↦ Real.cos (x 1)
  let f1 : (Fin 4 → ℝ) → Fin 6 → ℝ := fun x k ↦ if k = 0 then Real.sin (x 1) else 0
  let x₀ : Fin 4 → ℝ := ![0, 1 / 4, 0, 0]
  have hU : IsOpen U := isOpen_lt (continuous_abs.comp (continuous_apply 1)) continuous_const
  have hx₀ : x₀ ∈ U := by change |(1 / 4 : ℝ)| < 1 / 2; norm_num
  have hcos_pos : ∀ y : ℝ, |y| < 1 / 2 → 0 < Real.cos y := fun y hy ↦ by
    have hpi : (1 / 2 : ℝ) < Real.pi / 2 := by linarith [Real.two_le_pi]
    have hlt : -(Real.pi / 2) < y ∧ y < Real.pi / 2 := by
      have hab := abs_lt.mp hy; constructor <;> linarith
    exact Real.cos_pos_of_mem_Ioo hlt
  have hf_diff : ∀ x, DifferentiableAt ℝ f x := fun x ↦
    Real.differentiable_cos.differentiableAt.comp x (differentiableAt_apply 1 x)
  have hf1_diff : ∀ x (k : Fin 6), DifferentiableAt ℝ (fun y ↦ f1 y k) x := fun x k ↦ by
    by_cases hk : k = 0
    · subst hk; exact Real.differentiable_sin.differentiableAt.comp x (differentiableAt_apply 1 x)
    · simp [f1, hk]
  have hf_ne : ∀ x ∈ U, f x ≠ 0 := fun x hx ↦ (hcos_pos (x 1) hx).ne'
  have hnorm : ∀ x ∈ U, (f x) ^ 2 + ∑ k : Fin 6, (f1 x k) ^ 2 = 1 := fun x _ ↦ by
    simp only [Fin.sum_univ_six, f, f1, Fin.isValue]
    norm_num
  have hks₁_pre := (type2SpinField_solves_killingSpinEq hU (fun x _ ↦ hf_diff x)
    (fun x _ k ↦ hf1_diff x k) hf_ne hnorm).2
  have hks₁ : SatisfiesKillingSpinEq U (fun x ↦ type2SpinFieldOp (f x) (f1 x))
      0 (type2Extrinsic f f1) (type2NormalConnection f f1) := by
    have hop : (fun x ↦ type2SpinFieldOp (f x) (f1 x)) = fun x ↦ type2SpinField (f x) (f1 x) :=
      funext fun x ↦ by rw [type2SpinFieldOp_def, type2SpinField_def]
    rw [hop]
    exact hks₁_pre
  have hks₂_raw := (satisfiesKillingSpinEq_iff Set.univ sphereSpinField
    sphereConnection sphereExtrinsic 0).mp sphereSpinField_solves_killingSpinEq
  have hks₂ : SatisfiesKillingSpinEq U sphereSpinField sphereConnection sphereExtrinsic 0 :=
    (satisfiesKillingSpinEq_iff U sphereSpinField sphereConnection sphereExtrinsic 0).mpr
      ⟨fun x _ ↦ hks₂_raw.1 x trivial, fun x _ alpha ↦ hks₂_raw.2 x trivial alpha⟩
  have hmul := type2SpinFieldOp_mul_solves_killingSpinEq hks₁ hks₂
    (fun x alpha mu nu ↦ sphereConnection_antisymm x alpha mu nu)
    (fun _ _ _ _ ↦ by simp) hnorm
  have hHs : sphereExtrinsic x₀ 1 1 1 ≠ 0 := by
    rw [sphereExtrinsic_def]
    simp only [Fin.isValue, ne_eq, one_ne_zero, not_false_eq_true, and_self, ↓reduceIte]
    have hpos : 0 < 1 + spatialRadiusSq x₀ := one_add_spatialRadiusSq_pos x₀
    exact div_ne_zero (by norm_num) hpos.ne'
  exact ⟨U, f, f1, sphereSpinField, sphereConnection, type2Extrinsic f f1, sphereExtrinsic,
    type2NormalConnection f f1, 0, x₀, hU, hx₀, hks₁, hks₂,
    (fun x alpha mu nu ↦ sphereConnection_antisymm x alpha mu nu),
    (fun _ _ _ _ ↦ by simp), hnorm, hmul, hHs⟩

end

end Papers.arxiv_2406_12855
