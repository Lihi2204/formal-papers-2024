module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mensah Folly-Gbetoula, Kwassi Anani,
   "Method of Lie Symmetry for analytical solutions, periodicity and attractivity of a family of
   tenth-order difference equations", arXiv:2409.19244, https://arxiv.org/abs/2409.19244. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_19244/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2409_19244.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Lie Symmetry Condition, Annihilator Reduction, and Quadratic Ansatz

This module formalizes Subsection 1.1 and the differential Lie symmetry reduction in the first half
of Section 2 (`\label{5}` through `\label{f4}`) of `arXiv:2409.19244v1`:

1. Rational RHS `ratTenthRhs` (`\eqref{5}`, `\eqref{shift}`), partial derivatives
   `ratTenthRhs_hasDerivAt_slot`, and `ratTenthRhs_partial0_ne_zero` ($A \neq 0$).
2. Symmetry generator `tenthSymmetryAction` (`\eqref{Ngener}`), `LinearizedSymmetryCondition`
   (`\eqref{LSC}`), and rational expansion `ratTenthRhs_lsc_eq` (`\eqref{a1}`).
3. Annihilator `annihilatorOp` (`\eqref{D}`), vanishing on $\Omega$ and $Q(n+10, \Omega)$, and
   reduced identity `annihilatorOp_symmetry_eq_zero` (`\eqref{a13}`).
4. ODE reduction `ode_f1_solution_on` (`\eqref{f1}`), constant-term counterexample
   `ode_f1_const_term_ne_zero`, linear characteristic sufficiency `linearSym_satisfies_LSC`
   (`\eqref{f3}`), and quadratic-ansatz characterization `quadAnsatz_lsc_iff` (`\eqref{f4}`).

## Main declarations

- `Papers.arxiv_2409_19244.ratTenthRhs`, `Papers.arxiv_2409_19244.ratTenthRhs_hasDerivAt_slot`,
  `Papers.arxiv_2409_19244.ratTenthRhs_partial0_ne_zero`
- `Papers.arxiv_2409_19244.tenthSymmetryAction`,
  `Papers.arxiv_2409_19244.LinearizedSymmetryCondition`,
  `Papers.arxiv_2409_19244.ratTenthRhs_lsc_eq`
- `Papers.arxiv_2409_19244.annihilatorOp`,
  `Papers.arxiv_2409_19244.annihilatorOp_ratTenthRhs_eq_zero`,
  `Papers.arxiv_2409_19244.annihilatorOp_symmetry_eq_zero`
- `Papers.arxiv_2409_19244.ode_f1_solution_on`,
  `Papers.arxiv_2409_19244.ode_f1_const_term_ne_zero`,
  `Papers.arxiv_2409_19244.linearSym_satisfies_LSC`,
  `Papers.arxiv_2409_19244.quadAnsatz_lsc_iff`

## Source correspondence

Corresponds to `Article__Folly_Anani_3.tex` (`arXiv:2409.19244v1`,
Subsection 1.1 lines 140–167 and Section 2 lines 175–210): `\eqref{5}`, `\eqref{Ngener}`,
`\eqref{LSC}`, `\eqref{shift}`, `\eqref{a1}`, `\eqref{D}`, `\eqref{a13}`, `\eqref{f1}`,
`\eqref{f4}`, `\eqref{f3}`.

## Formalization Notes

- In `\eqref{a13}` (lines 188–190), an unintroduced scalar factor $\alpha_n$ appears on every term
  prior to line 196; clearing $-A_n / D^2$ yields `annihilatorOp_symmetry_eq_zero`, and multiplying
  by any scalar $\alpha$ yields `annihilatorOp_symmetry_eq_zero_scaled`.
- At line 196, the displayed solution of the second-order ODE `\eqref{f1}` writes a third term
  $+\beta_n$ in $Q(n, x_n) = \gamma_n x_n^2 + \alpha_n x_n + \beta_n$, whereas `\eqref{f1}` already
  forces $\beta_n = 0$ on $(0, \infty)$ and $(-\infty, 0)$ (`ode_f1_solution_on`, counterexample
  `ode_f1_const_term_ne_zero`); substituting the full quadratic ansatz into `\eqref{LSC}` confirms
  $\gamma_n = \beta_n = 0$ (`quadAnsatz_lsc_iff`).
-/

public section

namespace Papers.arxiv_2409_19244

open Finset
open scoped Topology

/-! ### 1. Rational right-hand side (`\eqref{5}`, `\eqref{shift}`) and partial derivatives -/

section RationalRhs

/-- Rational step function
$\Omega(u_0, u_1, u_2, u_3, u_4) = \frac{u_0}{A + B u_0 u_1 u_2 u_3 u_4}$ from `\eqref{shift}`. -/
noncomputable def ratTenthRhs (A B : ℝ) (u : Fin 5 → ℝ) : ℝ :=
  u 0 / (A + B * (u 0 * u 1 * u 2 * u 3 * u 4))

/-- Definitional unfolding of `ratTenthRhs`. -/
theorem ratTenthRhs_def (A B : ℝ) (u : Fin 5 → ℝ) :
    ratTenthRhs A B u = u 0 / (A + B * (u 0 * u 1 * u 2 * u 3 * u 4)) := by rfl

@[simp, grind =] theorem ratTenthRhs_apply (A B : ℝ) (u : Fin 5 → ℝ) :
    ratTenthRhs A B u = u 0 / (A + B * (u 0 * u 1 * u 2 * u 3 * u 4)) := by rfl

/-- Product-form expression of `ratTenthRhs`. -/
theorem ratTenthRhs_eq_div_prod (A B : ℝ) (u : Fin 5 → ℝ) :
    ratTenthRhs A B u = u 0 / (A + B * ∏ m : Fin 5, u m) := by
  rw [ratTenthRhs_apply, Fin.prod_univ_five]

/-- Bridge between the 10-tuple delay step map `constTenthOp` and `ratTenthRhs`. -/
theorem constTenthOp_eq_ratTenthRhs (A B : ℝ) (u : Fin 10 → ℝ) :
    constTenthOp A B u = ratTenthRhs A B (fun j : Fin 5 ↦ u ⟨2 * j.1, by omega⟩) := by
  simp only [constTenthOp_apply, ratTenthRhs_apply]; rfl

/-- Evaluating `ratTenthRhs A B` on the alternating-lag tuple `(x n, ..., x (n + 8))`. -/
theorem ratTenthRhs_lagTuple (A B : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    ratTenthRhs A B (fun j : Fin 5 ↦ x (n + 2 * j.1)) = x n / (A + B * fiveLagProd x n) := by
  simp only [ratTenthRhs_apply, fiveLagProd_apply]; rfl

/-- Equivalence between `IsShiftedTenthSol A B x` and `ratTenthRhs (A n) (B n)`. -/
theorem isShiftedTenthSol_iff_ratTenthRhs (A B : ℕ → ℝ) (x : ℕ → ℝ) :
    IsShiftedTenthSol A B x ↔
      ∀ n : ℕ, x (n + 10) = ratTenthRhs (A n) (B n) (fun j : Fin 5 ↦ x (n + 2 * j.1)) := by
  simp only [isShiftedTenthSol_iff, ratTenthRhs_lagTuple]

private lemma prod_update_fin5 (u : Fin 5 → ℝ) (j : Fin 5) (t : ℝ) :
    (∏ m : Fin 5, Function.update u j t m) = t * ∏ m ∈ univ.erase j, u m := by
  rw [← Finset.mul_prod_erase univ (Function.update u j t) (mem_univ j), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun m hm ↦ Function.update_of_ne (Finset.ne_of_mem_erase hm) t u

private lemma hasDerivAt_linear_denom (a b t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ a + b * s) b t := by
  simpa using ((hasDerivAt_id t).const_mul b).const_add a

/-- Partial derivative of `ratTenthRhs A B` in slot `j = 0`:
$\frac{\partial \Omega}{\partial u_0} = \frac{A}{(A + B \prod_m u_m)^2}$. -/
theorem ratTenthRhs_hasDerivAt_zero {A B : ℝ} {u : Fin 5 → ℝ}
    (hD : A + B * ∏ m : Fin 5, u m ≠ 0) :
    HasDerivAt (fun t ↦ ratTenthRhs A B (Function.update u 0 t))
      (A / (A + B * ∏ m : Fin 5, u m) ^ 2) (u 0) := by
  have hfun : (fun t ↦ ratTenthRhs A B (Function.update u 0 t)) =
      fun t ↦ t / (A + (B * ∏ m ∈ univ.erase (0 : Fin 5), u m) * t) := by
    ext t; rw [ratTenthRhs_eq_div_prod, Function.update_self, prod_update_fin5]; ring
  rw [hfun]
  have hden_eq : A + (B * ∏ m ∈ univ.erase (0 : Fin 5), u m) * u 0 =
      A + B * ∏ m : Fin 5, u m := by
    rw [mul_assoc, mul_comm (∏ m ∈ univ.erase (0 : Fin 5), u m) (u 0),
      Finset.mul_prod_erase univ u (mem_univ (0 : Fin 5))]
  have hd := (hasDerivAt_id (u 0)).div
    (hasDerivAt_linear_denom A (B * ∏ m ∈ univ.erase (0 : Fin 5), u m) (u 0)) (by rwa [hden_eq])
  exact hd.congr_deriv (by rw [id, hden_eq]; rw [← hden_eq]; ring)

/-- Partial derivative of `ratTenthRhs A B` in any slot `j ≠ 0`:
$\frac{\partial \Omega}{\partial u_j} = \frac{-B u_0 \prod_{m \neq j} u_m}{(A + B \prod_m u_m)^2}$.
-/
theorem ratTenthRhs_hasDerivAt_of_ne_zero {A B : ℝ} {u : Fin 5 → ℝ} {j : Fin 5} (hj : j ≠ 0)
    (hD : A + B * ∏ m : Fin 5, u m ≠ 0) :
    HasDerivAt (fun t ↦ ratTenthRhs A B (Function.update u j t))
      (-B * u 0 * (∏ m ∈ univ.erase j, u m) / (A + B * ∏ m : Fin 5, u m) ^ 2) (u j) := by
  have hfun : (fun t ↦ ratTenthRhs A B (Function.update u j t)) =
      fun t ↦ u 0 / (A + (B * ∏ m ∈ univ.erase j, u m) * t) := by
    ext t; rw [ratTenthRhs_eq_div_prod, Function.update_of_ne hj.symm, prod_update_fin5]; ring
  rw [hfun]
  have hden_eq : A + (B * ∏ m ∈ univ.erase j, u m) * u j = A + B * ∏ m : Fin 5, u m := by
    rw [mul_assoc, mul_comm (∏ m ∈ univ.erase j, u m) (u j),
      Finset.mul_prod_erase univ u (mem_univ j)]
  have hd := (hasDerivAt_const (u j) (u 0)).div
    (hasDerivAt_linear_denom A (B * ∏ m ∈ univ.erase j, u m) (u j)) (by rwa [hden_eq])
  exact hd.congr_deriv (by rw [hden_eq]; ring)

/-- Unified partial derivative formula for `ratTenthRhs A B` across all five slots `j : Fin 5`. -/
theorem ratTenthRhs_hasDerivAt_slot {A B : ℝ} {u : Fin 5 → ℝ} (j : Fin 5)
    (hD : A + B * ∏ m : Fin 5, u m ≠ 0) :
    HasDerivAt (fun t ↦ ratTenthRhs A B (Function.update u j t))
      (if j = 0 then A / (A + B * ∏ m : Fin 5, u m) ^ 2
      else -B * u 0 * (∏ m ∈ univ.erase j, u m) / (A + B * ∏ m : Fin 5, u m) ^ 2) (u j) := by
  by_cases hj : j = 0
  · subst hj; simpa using ratTenthRhs_hasDerivAt_zero hD
  · simp only [hj, ↓reduceIte]; exact ratTenthRhs_hasDerivAt_of_ne_zero hj hD

/-- Non-degeneracy $\frac{\partial \Omega}{\partial x_n} \neq 0$ (`\eqref{5}`) for $A \neq 0$. -/
theorem ratTenthRhs_partial0_ne_zero {A B : ℝ} {u : Fin 5 → ℝ} (hA : A ≠ 0)
    (hD : A + B * (u 0 * u 1 * u 2 * u 3 * u 4) ≠ 0) :
    deriv (fun t ↦ ratTenthRhs A B (Function.update u 0 t)) (u 0) ≠ 0 := by
  have hD' : A + B * ∏ m : Fin 5, u m ≠ 0 := by rwa [Fin.prod_univ_five]
  rw [(ratTenthRhs_hasDerivAt_zero hD').deriv]
  exact div_ne_zero hA (pow_ne_zero 2 hD')

end RationalRhs

/-! ### 2. Symmetry generator and linearized symmetry condition (`\eqref{Ngener}`, `\eqref{LSC}`,
`\eqref{a1}`) -/

section SymmetryCondition

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]

/-- Action of the symmetry generator `X` (`\eqref{Ngener}`) with characteristic `Q` on `Ω`. -/
noncomputable def tenthSymmetryAction (Q : ℕ → ℝ → 𝕜) (Ω : (Fin 5 → ℝ) → ℝ)
    (n : ℕ) (u : Fin 5 → ℝ) : 𝕜 :=
  ∑ j : Fin 5, Q (n + 2 * j.1) (u j) *
    (algebraMap ℝ 𝕜) (deriv (fun t ↦ Ω (Function.update u j t)) (u j))

/-- Definitional unfolding of `tenthSymmetryAction`. -/
theorem tenthSymmetryAction_def (Q : ℕ → ℝ → 𝕜) (Ω : (Fin 5 → ℝ) → ℝ)
    (n : ℕ) (u : Fin 5 → ℝ) :
    tenthSymmetryAction Q Ω n u =
      ∑ j : Fin 5, Q (n + 2 * j.1) (u j) *
        (algebraMap ℝ 𝕜) (deriv (fun t ↦ Ω (Function.update u j t)) (u j)) := by rfl

@[simp, grind =] theorem tenthSymmetryAction_apply (Q : ℕ → ℝ → 𝕜) (Ω : (Fin 5 → ℝ) → ℝ)
    (n : ℕ) (u : Fin 5 → ℝ) :
    tenthSymmetryAction Q Ω n u =
      ∑ j : Fin 5, Q (n + 2 * j.1) (u j) *
        (algebraMap ℝ 𝕜) (deriv (fun t ↦ Ω (Function.update u j t)) (u j)) := by rfl

/-- Linearized symmetry condition $\mathcal{S}^{(10)} Q - X \Omega = 0$ (`\eqref{LSC}`). -/
def LinearizedSymmetryCondition (Q : ℕ → ℝ → 𝕜) (Ω : (Fin 5 → ℝ) → ℝ)
    (n : ℕ) (u : Fin 5 → ℝ) : Prop :=
  Q (n + 10) (Ω u) - tenthSymmetryAction Q Ω n u = 0

/-- Definitional unfolding of `LinearizedSymmetryCondition`. -/
theorem linearizedSymmetryCondition_def (Q : ℕ → ℝ → 𝕜) (Ω : (Fin 5 → ℝ) → ℝ)
    (n : ℕ) (u : Fin 5 → ℝ) :
    LinearizedSymmetryCondition Q Ω n u =
      (Q (n + 10) (Ω u) - tenthSymmetryAction Q Ω n u = 0) := by rfl

@[simp, grind =] theorem linearizedSymmetryCondition_iff (Q : ℕ → ℝ → 𝕜) (Ω : (Fin 5 → ℝ) → ℝ)
    (n : ℕ) (u : Fin 5 → ℝ) :
    LinearizedSymmetryCondition Q Ω n u ↔
      Q (n + 10) (Ω u) - tenthSymmetryAction Q Ω n u = 0 := Iff.rfl

/-- Explicit rational expansion `\eqref{a1}` of the linearized symmetry condition on
`ratTenthRhs A B` when $D = A + B u_0 u_1 u_2 u_3 u_4 \neq 0$. -/
theorem ratTenthRhs_lsc_eq (Q : ℕ → ℝ → 𝕜) {A B : ℝ} (n : ℕ) {u : Fin 5 → ℝ}
    (hD : A + B * (u 0 * u 1 * u 2 * u 3 * u 4) ≠ 0) :
    Q (n + 10) (ratTenthRhs A B u) - tenthSymmetryAction Q (ratTenthRhs A B) n u =
      Q (n + 10) (u 0 / (A + B * (u 0 * u 1 * u 2 * u 3 * u 4))) -
        (algebraMap ℝ 𝕜 A * Q n (u 0) - algebraMap ℝ 𝕜 (B * u 0) *
          ∑ j ∈ univ.erase (0 : Fin 5),
            Q (n + 2 * j.1) (u j) * algebraMap ℝ 𝕜 (∏ m ∈ univ.erase j, u m)) /
          (algebraMap ℝ 𝕜 (A + B * (u 0 * u 1 * u 2 * u 3 * u 4))) ^ 2 := by
  set D : ℝ := A + B * (u 0 * u 1 * u 2 * u 3 * u 4)
  have hD_prod : A + B * ∏ m : Fin 5, u m = D := by rw [Fin.prod_univ_five]
  have hD_ne : A + B * ∏ m : Fin 5, u m ≠ 0 := by rwa [hD_prod]
  rw [ratTenthRhs_apply, tenthSymmetryAction_apply,
    ← Finset.add_sum_erase univ _ (mem_univ (0 : Fin 5))]
  have h0 : deriv (fun t ↦ ratTenthRhs A B (Function.update u 0 t)) (u 0) = A / D ^ 2 := by
    rw [(ratTenthRhs_hasDerivAt_zero hD_ne).deriv, hD_prod]
  have hj_deriv : ∀ j ∈ univ.erase (0 : Fin 5),
      deriv (fun t ↦ ratTenthRhs A B (Function.update u j t)) (u j) =
        -B * u 0 * (∏ m ∈ univ.erase j, u m) / D ^ 2 := fun j hj ↦ by
    rw [(ratTenthRhs_hasDerivAt_of_ne_zero (Finset.ne_of_mem_erase hj) hD_ne).deriv, hD_prod]
  have hsum : ∑ j ∈ univ.erase (0 : Fin 5),
      Q (n + 2 * j.1) (u j) *
        algebraMap ℝ 𝕜 (deriv (fun t ↦ ratTenthRhs A B (Function.update u j t)) (u j)) =
      -(algebraMap ℝ 𝕜 (B * u 0) * ∑ j ∈ univ.erase (0 : Fin 5),
          Q (n + 2 * j.1) (u j) * algebraMap ℝ 𝕜 (∏ m ∈ univ.erase j, u m)) /
        (algebraMap ℝ 𝕜 D) ^ 2 := by
    have hterm : ∀ j ∈ univ.erase (0 : Fin 5),
        Q (n + 2 * j.1) (u j) *
          algebraMap ℝ 𝕜 (deriv (fun t ↦ ratTenthRhs A B (Function.update u j t)) (u j)) =
          (-(algebraMap ℝ 𝕜 (B * u 0) *
            (Q (n + 2 * j.1) (u j) * algebraMap ℝ 𝕜 (∏ m ∈ univ.erase j, u m)))) /
            (algebraMap ℝ 𝕜 D) ^ 2 := fun j hj ↦ by
      rw [hj_deriv j hj, map_div₀, map_pow, map_mul, map_mul, map_neg,
        map_mul (algebraMap ℝ 𝕜) B (u 0)]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, Finset.sum_neg_distrib, ← Finset.mul_sum]
  rw [h0, hsum, map_div₀, map_pow]
  simp only [Fin.val_zero, mul_zero, add_zero]
  ring

end SymmetryCondition

/-! ### 3. Annihilator operator `L` (`\eqref{D}`) and reduced symmetry identity (`\eqref{a13}`) -/

section AnnihilatorReduction

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]

/-- Annihilating differential operator
$L = \frac{\partial}{\partial u_0} + \frac{A}{B u_0^2 u_2 u_3 u_4}\frac{\partial}{\partial u_1}$
(`annihilatorOp`, `\eqref{D}`). -/
noncomputable def annihilatorOp (A B : ℝ) (f : (Fin 5 → ℝ) → 𝕜) (u : Fin 5 → ℝ) : 𝕜 :=
  deriv (fun t ↦ f (Function.update u 0 t)) (u 0) +
    (A / (B * u 0 ^ 2 * u 2 * u 3 * u 4)) • deriv (fun t ↦ f (Function.update u 1 t)) (u 1)

/-- Definitional unfolding of `annihilatorOp`. -/
theorem annihilatorOp_def (A B : ℝ) (f : (Fin 5 → ℝ) → 𝕜) (u : Fin 5 → ℝ) :
    annihilatorOp A B f u =
      deriv (fun t ↦ f (Function.update u 0 t)) (u 0) +
        (A / (B * u 0 ^ 2 * u 2 * u 3 * u 4)) •
          deriv (fun t ↦ f (Function.update u 1 t)) (u 1) := by rfl

@[simp, grind =] theorem annihilatorOp_apply (A B : ℝ) (f : (Fin 5 → ℝ) → 𝕜) (u : Fin 5 → ℝ) :
    annihilatorOp A B f u =
      deriv (fun t ↦ f (Function.update u 0 t)) (u 0) +
        (A / (B * u 0 ^ 2 * u 2 * u 3 * u 4)) •
          deriv (fun t ↦ f (Function.update u 1 t)) (u 1) := by rfl

private lemma alg_ne_zero {r : ℝ} (hr : r ≠ 0) : algebraMap ℝ 𝕜 r ≠ 0 :=
  fun h ↦ hr ((algebraMap ℝ 𝕜).injective (h.trans (map_zero _).symm))

private lemma prod_erase_one (u : Fin 5 → ℝ) :
    ∏ m ∈ univ.erase (1 : Fin 5), u m = u 0 * u 2 * u 3 * u 4 := by
  have hs : univ.erase (1 : Fin 5) = {0, 2, 3, 4} := by decide
  rw [hs]; simp [mul_assoc]

private lemma sum_erase_zero_fin5 {M : Type*} [AddCommMonoid M] (f : Fin 5 → M) :
    ∑ j ∈ univ.erase (0 : Fin 5), f j = f 1 + f 2 + f 3 + f 4 := by
  have hs : univ.erase (0 : Fin 5) = {1, 2, 3, 4} := by decide
  rw [hs]; simp [add_assoc]

private lemma erase_fin5_vals (u : Fin 5 → ℝ) :
    (∏ m ∈ univ.erase (1 : Fin 5), u m = u 0 * u 2 * u 3 * u 4) ∧
      (∏ m ∈ univ.erase (2 : Fin 5), u m = u 0 * u 1 * u 3 * u 4) ∧
      (∏ m ∈ univ.erase (3 : Fin 5), u m = u 0 * u 1 * u 2 * u 4) ∧
      (∏ m ∈ univ.erase (4 : Fin 5), u m = u 0 * u 1 * u 2 * u 3) := by
  have h1 : univ.erase (1 : Fin 5) = {0, 2, 3, 4} := by decide
  have h2 : univ.erase (2 : Fin 5) = {0, 1, 3, 4} := by decide
  have h3 : univ.erase (3 : Fin 5) = {0, 1, 2, 4} := by decide
  have h4 : univ.erase (4 : Fin 5) = {0, 1, 2, 3} := by decide
  rw [h1, h2, h3, h4]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [mul_assoc]

private lemma update0_vals (u : Fin 5 → ℝ) (t : ℝ) :
    Function.update u 0 t 0 = t ∧ Function.update u 0 t 1 = u 1 ∧
      Function.update u 0 t 2 = u 2 ∧ Function.update u 0 t 3 = u 3 ∧
      Function.update u 0 t 4 = u 4 :=
  ⟨Function.update_self 0 t u, Function.update_of_ne (by decide) t u,
    Function.update_of_ne (by decide) t u, Function.update_of_ne (by decide) t u,
    Function.update_of_ne (by decide) t u⟩

private lemma update1_vals (u : Fin 5 → ℝ) (s : ℝ) :
    Function.update u 1 s 0 = u 0 ∧ Function.update u 1 s 1 = s ∧
      Function.update u 1 s 2 = u 2 ∧ Function.update u 1 s 3 = u 3 ∧
      Function.update u 1 s 4 = u 4 :=
  ⟨Function.update_of_ne (by decide) s u, Function.update_self 1 s u,
    Function.update_of_ne (by decide) s u, Function.update_of_ne (by decide) s u,
    Function.update_of_ne (by decide) s u⟩

/-- `annihilatorOp A B` annihilates $\Omega = \mathrm{ratTenthRhs}\ A\ B$. -/
theorem annihilatorOp_ratTenthRhs_eq_zero {A B : ℝ} {u : Fin 5 → ℝ}
    (hB : B ≠ 0) (hu0 : u 0 ≠ 0) (hu2 : u 2 ≠ 0) (hu3 : u 3 ≠ 0) (hu4 : u 4 ≠ 0)
    (hD : A + B * (u 0 * u 1 * u 2 * u 3 * u 4) ≠ 0) :
    annihilatorOp A B (ratTenthRhs A B) u = 0 := by
  have hD' : A + B * ∏ m : Fin 5, u m ≠ 0 := by rwa [Fin.prod_univ_five]
  rw [annihilatorOp_apply, (ratTenthRhs_hasDerivAt_zero hD').deriv,
    (ratTenthRhs_hasDerivAt_of_ne_zero (by decide : (1 : Fin 5) ≠ 0) hD').deriv, prod_erase_one]
  simp only [smul_eq_mul]; field_simp [hB, hu0, hu2, hu3, hu4, hD']; ring

/-- By the chain rule, `annihilatorOp A B` annihilates $v \mapsto Q(\Omega(v))$. -/
theorem annihilatorOp_comp_ratTenthRhs_eq_zero {Q : ℝ → 𝕜} {A B : ℝ} {u : Fin 5 → ℝ}
    (hB : B ≠ 0) (hu0 : u 0 ≠ 0) (hu2 : u 2 ≠ 0) (hu3 : u 3 ≠ 0) (hu4 : u 4 ≠ 0)
    (hD : A + B * (u 0 * u 1 * u 2 * u 3 * u 4) ≠ 0)
    (hQ : DifferentiableAt ℝ Q (ratTenthRhs A B u)) :
    annihilatorOp A B (fun v ↦ Q (ratTenthRhs A B v)) u = 0 := by
  have hD' : A + B * ∏ m : Fin 5, u m ≠ 0 := by rwa [Fin.prod_univ_five]
  have hd0 := hQ.hasDerivAt.scomp_of_eq (x := u 0) (ratTenthRhs_hasDerivAt_zero hD')
    (by rw [Function.update_eq_self])
  have hd1 := hQ.hasDerivAt.scomp_of_eq (x := u 1)
    (ratTenthRhs_hasDerivAt_of_ne_zero (by decide : (1 : Fin 5) ≠ 0) hD')
    (by rw [Function.update_eq_self])
  rw [annihilatorOp_apply]
  change deriv (Q ∘ fun t ↦ ratTenthRhs A B (Function.update u 0 t)) (u 0) +
      (A / (B * u 0 ^ 2 * u 2 * u 3 * u 4)) •
        deriv (Q ∘ fun t ↦ ratTenthRhs A B (Function.update u 1 t)) (u 1) = 0
  rw [hd0.deriv, hd1.deriv, prod_erase_one, smul_smul, ← add_smul]
  have hcoef : A / (A + B * ∏ m : Fin 5, u m) ^ 2 +
      A / (B * u 0 ^ 2 * u 2 * u 3 * u 4) *
        (-B * u 0 * (u 0 * u 2 * u 3 * u 4) / (A + B * ∏ m : Fin 5, u m) ^ 2) = 0 := by
    field_simp [hB, hu0, hu2, hu3, hu4, hD']; ring
  rw [hcoef, zero_smul]

private lemma tenthSymmetryAction_ratTenthRhs_eq {Q : ℕ → ℝ → 𝕜} {A B : ℝ} (n : ℕ)
    {v : Fin 5 → ℝ} (hD : A + B * (v 0 * v 1 * v 2 * v 3 * v 4) ≠ 0) :
    tenthSymmetryAction Q (ratTenthRhs A B) n v =
      (algebraMap ℝ 𝕜 A * Q n (v 0) -
        algebraMap ℝ 𝕜 (B * v 0 ^ 2 * v 2 * v 3 * v 4) * Q (n + 2) (v 1) -
        algebraMap ℝ 𝕜 (B * v 0 ^ 2 * v 1 * v 3 * v 4) * Q (n + 4) (v 2) -
        algebraMap ℝ 𝕜 (B * v 0 ^ 2 * v 1 * v 2 * v 4) * Q (n + 6) (v 3) -
        algebraMap ℝ 𝕜 (B * v 0 ^ 2 * v 1 * v 2 * v 3) * Q (n + 8) (v 4)) /
        (algebraMap ℝ 𝕜 (A + B * (v 0 * v 1 * v 2 * v 3 * v 4))) ^ 2 := by
  have hlsc := ratTenthRhs_lsc_eq Q n hD
  rw [ratTenthRhs_apply] at hlsc
  have hact : tenthSymmetryAction Q (ratTenthRhs A B) n v =
      (algebraMap ℝ 𝕜 A * Q n (v 0) - algebraMap ℝ 𝕜 (B * v 0) *
        ∑ j ∈ univ.erase (0 : Fin 5),
          Q (n + 2 * j.1) (v j) * algebraMap ℝ 𝕜 (∏ m ∈ univ.erase j, v m)) /
        (algebraMap ℝ 𝕜 (A + B * (v 0 * v 1 * v 2 * v 3 * v 4))) ^ 2 := by
    linear_combination -hlsc
  obtain ⟨e1, e2, e3, e4⟩ := erase_fin5_vals v
  rw [hact, sum_erase_zero_fin5, e1, e2, e3, e4]
  change (algebraMap ℝ 𝕜 A * Q n (v 0) - algebraMap ℝ 𝕜 (B * v 0) *
      (Q (n + 2 * 1) (v 1) * algebraMap ℝ 𝕜 (v 0 * v 2 * v 3 * v 4) +
        Q (n + 2 * 2) (v 2) * algebraMap ℝ 𝕜 (v 0 * v 1 * v 3 * v 4) +
        Q (n + 2 * 3) (v 3) * algebraMap ℝ 𝕜 (v 0 * v 1 * v 2 * v 4) +
        Q (n + 2 * 4) (v 4) * algebraMap ℝ 𝕜 (v 0 * v 1 * v 2 * v 3))) / _ = _
  simp only [map_mul, map_pow]; ring

private lemma hasDerivAt_algebraMap (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ algebraMap ℝ 𝕜 t) (1 : 𝕜) x := by
  have h : (fun t : ℝ ↦ algebraMap ℝ 𝕜 t) = fun t : ℝ ↦ t • (1 : 𝕜) := by
    ext t; rw [Algebra.smul_def, mul_one]
  rw [h]; simpa using (hasDerivAt_id x).smul_const (1 : 𝕜)

private lemma hasDerivAt_algebraMap_sq (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (algebraMap ℝ 𝕜 t) ^ 2) (2 * algebraMap ℝ 𝕜 x) x := by
  convert (hasDerivAt_algebraMap (𝕜 := 𝕜) x).pow 2 using 1
  simp

private lemma hasDerivAt_div_sq_linear {f : ℝ → 𝕜} {f' : 𝕜} {x a b : ℝ}
    (hf : HasDerivAt f f' x) (hab : a + b * x ≠ 0) :
    HasDerivAt (fun t ↦ f t / algebraMap ℝ 𝕜 (a + b * t) ^ 2)
      ((f' * algebraMap ℝ 𝕜 (a + b * x) - algebraMap ℝ 𝕜 (2 * b) * f x) /
        algebraMap ℝ 𝕜 (a + b * x) ^ 3) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ algebraMap ℝ 𝕜 (a + b * t)) (algebraMap ℝ 𝕜 b) x := by
    have h1 := (hasDerivAt_linear_denom a b x).smul_const (1 : 𝕜)
    simpa [Algebra.smul_def, mul_one] using h1
  have hne : algebraMap ℝ 𝕜 (a + b * x) ≠ 0 := alg_ne_zero hab
  have hd := hf.div (hlin.pow 2) (pow_ne_zero 2 hne)
  refine hd.congr_deriv ?_
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, map_mul, map_ofNat]
  field_simp [hne]

private lemma eventually_denom_update0 {A B : ℝ} {u : Fin 5 → ℝ}
    (hD : A + B * (u 0 * u 1 * u 2 * u 3 * u 4) ≠ 0) :
    ∀ᶠ t in 𝓝 (u 0), A + B * (Function.update u 0 t 0 * Function.update u 0 t 1 *
      Function.update u 0 t 2 * Function.update u 0 t 3 * Function.update u 0 t 4) ≠ 0 := by
  have hcont : ContinuousAt (fun t : ℝ ↦ A + B * (t * u 1 * u 2 * u 3 * u 4)) (u 0) := by
    fun_prop
  refine (hcont.eventually_ne hD).mono fun t ht ↦ ?_
  obtain ⟨v0, v1, v2, v3, v4⟩ := update0_vals u t; rwa [v0, v1, v2, v3, v4]

private lemma eventually_denom_update1 {A B : ℝ} {u : Fin 5 → ℝ}
    (hD : A + B * (u 0 * u 1 * u 2 * u 3 * u 4) ≠ 0) :
    ∀ᶠ s in 𝓝 (u 1), A + B * (Function.update u 1 s 0 * Function.update u 1 s 1 *
      Function.update u 1 s 2 * Function.update u 1 s 3 * Function.update u 1 s 4) ≠ 0 := by
  have hcont : ContinuousAt (fun s : ℝ ↦ A + B * (u 0 * s * u 2 * u 3 * u 4)) (u 1) := by
    fun_prop
  refine (hcont.eventually_ne hD).mono fun s hs ↦ ?_
  obtain ⟨v0, v1, v2, v3, v4⟩ := update1_vals u s; rwa [v0, v1, v2, v3, v4]

/-- Action of `annihilatorOp A B` on `tenthSymmetryAction Q (ratTenthRhs A B) n`. -/
theorem annihilatorOp_tenthSymmetryAction_ratTenthRhs {Q : ℕ → ℝ → 𝕜} {A B : ℝ} (n : ℕ)
    {u : Fin 5 → ℝ} (hB : B ≠ 0) (hu0 : u 0 ≠ 0) (hu2 : u 2 ≠ 0) (hu3 : u 3 ≠ 0) (hu4 : u 4 ≠ 0)
    (hD : A + B * (u 0 * u 1 * u 2 * u 3 * u 4) ≠ 0)
    (hQ0 : DifferentiableAt ℝ (Q n) (u 0)) (hQ1 : DifferentiableAt ℝ (Q (n + 2)) (u 1)) :
    annihilatorOp A B (tenthSymmetryAction Q (ratTenthRhs A B) n) u =
      (algebraMap ℝ 𝕜 A / (algebraMap ℝ 𝕜 (A + B * (u 0 * u 1 * u 2 * u 3 * u 4))) ^ 2) *
        (deriv (Q n) (u 0) - (2 / u 0) • Q n (u 0) - deriv (Q (n + 2)) (u 1) -
          Q (n + 4) (u 2) / algebraMap ℝ 𝕜 (u 2) - Q (n + 6) (u 3) / algebraMap ℝ 𝕜 (u 3) -
          Q (n + 8) (u 4) / algebraMap ℝ 𝕜 (u 4)) := by
  set D : ℝ := A + B * (u 0 * u 1 * u 2 * u 3 * u 4)
  set C0 : 𝕜 := algebraMap ℝ 𝕜 (B * u 2 * u 3 * u 4) * Q (n + 2) (u 1) +
    algebraMap ℝ 𝕜 (B * u 1 * u 3 * u 4) * Q (n + 4) (u 2) +
    algebraMap ℝ 𝕜 (B * u 1 * u 2 * u 4) * Q (n + 6) (u 3) +
    algebraMap ℝ 𝕜 (B * u 1 * u 2 * u 3) * Q (n + 8) (u 4)
  set num0 : ℝ → 𝕜 := fun t ↦ algebraMap ℝ 𝕜 A * Q n t - (algebraMap ℝ 𝕜 t) ^ 2 * C0
  have hev0 :
      (fun t ↦ tenthSymmetryAction Q (ratTenthRhs A B) n (Function.update u 0 t)) =ᶠ[𝓝 (u 0)]
        fun t ↦ num0 t / algebraMap ℝ 𝕜 (A + (B * u 1 * u 2 * u 3 * u 4) * t) ^ 2 := by
    refine (eventually_denom_update0 hD).mono fun t ht ↦ ?_
    dsimp only [num0, C0]; rw [tenthSymmetryAction_ratTenthRhs_eq n ht]
    obtain ⟨v0, v1, v2, v3, v4⟩ := update0_vals u t
    rw [v0, v1, v2, v3, v4]
    simp only [map_mul, map_pow]; ring
  have hnum0_deriv : HasDerivAt num0
      (algebraMap ℝ 𝕜 A * deriv (Q n) (u 0) - 2 * algebraMap ℝ 𝕜 (u 0) * C0) (u 0) :=
    (hQ0.hasDerivAt.const_mul (algebraMap ℝ 𝕜 A)).sub
      ((hasDerivAt_algebraMap_sq (u 0)).mul_const C0)
  have hD0 : A + (B * u 1 * u 2 * u 3 * u 4) * u 0 = D := by dsimp [D]; ring
  have hd0 := hasDerivAt_div_sq_linear hnum0_deriv (by rwa [hD0])
  rw [hD0] at hd0
  set C1 : 𝕜 := algebraMap ℝ 𝕜 (B * u 0 ^ 2 * u 3 * u 4) * Q (n + 4) (u 2) +
    algebraMap ℝ 𝕜 (B * u 0 ^ 2 * u 2 * u 4) * Q (n + 6) (u 3) +
    algebraMap ℝ 𝕜 (B * u 0 ^ 2 * u 2 * u 3) * Q (n + 8) (u 4)
  set num1 : ℝ → 𝕜 := fun s ↦
    algebraMap ℝ 𝕜 A * Q n (u 0) -
      algebraMap ℝ 𝕜 (B * u 0 ^ 2 * u 2 * u 3 * u 4) * Q (n + 2) s - algebraMap ℝ 𝕜 s * C1
  have hev1 :
      (fun s ↦ tenthSymmetryAction Q (ratTenthRhs A B) n (Function.update u 1 s)) =ᶠ[𝓝 (u 1)]
        fun s ↦ num1 s / algebraMap ℝ 𝕜 (A + (B * u 0 * u 2 * u 3 * u 4) * s) ^ 2 := by
    refine (eventually_denom_update1 hD).mono fun s hs ↦ ?_
    dsimp only [num1, C1]; rw [tenthSymmetryAction_ratTenthRhs_eq n hs]
    obtain ⟨v0, v1, v2, v3, v4⟩ := update1_vals u s
    rw [v0, v1, v2, v3, v4]
    simp only [map_mul, map_pow]; ring
  have hnum1_deriv : HasDerivAt num1
      (-algebraMap ℝ 𝕜 (B * u 0 ^ 2 * u 2 * u 3 * u 4) * deriv (Q (n + 2)) (u 1) - C1)
      (u 1) := by
    have h0 := hasDerivAt_const (u 1) (algebraMap ℝ 𝕜 A * Q n (u 0))
    have h1 := hQ1.hasDerivAt.const_mul (algebraMap ℝ 𝕜 (B * u 0 ^ 2 * u 2 * u 3 * u 4))
    have h2 := (hasDerivAt_algebraMap (u 1)).mul_const C1
    exact ((h0.sub h1).sub h2).congr_deriv (by ring)
  have hD1 : A + (B * u 0 * u 2 * u 3 * u 4) * u 1 = D := by dsimp [D]; ring
  have hd1 := hasDerivAt_div_sq_linear hnum1_deriv (by rwa [hD1])
  rw [hD1] at hd1
  rw [annihilatorOp_apply, hev0.deriv_eq, hev1.deriv_eq, hd0.deriv, hd1.deriv]
  have hDk : algebraMap ℝ 𝕜 D ≠ 0 := alg_ne_zero hD
  dsimp only [num0, num1, C0, C1]
  rw [Algebra.smul_def, Algebra.smul_def]
  simp only [map_div₀, map_mul, map_pow, map_ofNat]
  field_simp [alg_ne_zero hB, alg_ne_zero hu0, alg_ne_zero hu2, alg_ne_zero hu3,
    alg_ne_zero hu4, hDk]
  dsimp only [D]
  simp only [map_add, map_mul]
  ring

/-- **Reduced symmetry identity (`\eqref{a13}`)** obtained by applying `annihilatorOp A B` to
`\eqref{a1}` and clearing `-A / D^2`. -/
theorem annihilatorOp_symmetry_eq_zero {Q : ℕ → ℝ → 𝕜} {A B : ℝ} {n : ℕ} {u : Fin 5 → ℝ}
    (hA : A ≠ 0) (hB : B ≠ 0) (hu : ∀ j : Fin 5, u j ≠ 0)
    (hD : A + B * (u 0 * u 1 * u 2 * u 3 * u 4) ≠ 0)
    (hQ0 : DifferentiableAt ℝ (Q n) (u 0)) (hQ1 : DifferentiableAt ℝ (Q (n + 2)) (u 1))
    (hQ10 : DifferentiableAt ℝ (Q (n + 10)) (ratTenthRhs A B u))
    (hlsc0 : ∀ᶠ t in 𝓝 (u 0),
      LinearizedSymmetryCondition Q (ratTenthRhs A B) n (Function.update u 0 t))
    (hlsc1 : ∀ᶠ s in 𝓝 (u 1),
      LinearizedSymmetryCondition Q (ratTenthRhs A B) n (Function.update u 1 s)) :
    -deriv (Q n) (u 0) + (2 / u 0) • Q n (u 0) + deriv (Q (n + 2)) (u 1) +
      Q (n + 4) (u 2) / algebraMap ℝ 𝕜 (u 2) + Q (n + 6) (u 3) / algebraMap ℝ 𝕜 (u 3) +
      Q (n + 8) (u 4) / algebraMap ℝ 𝕜 (u 4) = 0 := by
  have hcomp := annihilatorOp_comp_ratTenthRhs_eq_zero hB (hu 0) (hu 2) (hu 3) (hu 4) hD hQ10
  have hev0 : (fun t ↦ Q (n + 10) (ratTenthRhs A B (Function.update u 0 t))) =ᶠ[𝓝 (u 0)]
      fun t ↦ tenthSymmetryAction Q (ratTenthRhs A B) n (Function.update u 0 t) :=
    hlsc0.mono fun t ht ↦ sub_eq_zero.mp ht
  have hev1 : (fun s ↦ Q (n + 10) (ratTenthRhs A B (Function.update u 1 s))) =ᶠ[𝓝 (u 1)]
      fun s ↦ tenthSymmetryAction Q (ratTenthRhs A B) n (Function.update u 1 s) :=
    hlsc1.mono fun s hs ↦ sub_eq_zero.mp hs
  have hL_eq : annihilatorOp A B (tenthSymmetryAction Q (ratTenthRhs A B) n) u = 0 := by
    rw [← hcomp, annihilatorOp_apply, annihilatorOp_apply, hev0.deriv_eq, hev1.deriv_eq]
  rw [annihilatorOp_tenthSymmetryAction_ratTenthRhs n hB (hu 0) (hu 2) (hu 3) (hu 4)
    hD hQ0 hQ1] at hL_eq
  have hfac : algebraMap ℝ 𝕜 A /
      (algebraMap ℝ 𝕜 (A + B * (u 0 * u 1 * u 2 * u 3 * u 4))) ^ 2 ≠ 0 :=
    div_ne_zero (alg_ne_zero hA) (pow_ne_zero 2 (alg_ne_zero hD))
  linear_combination -(mul_eq_zero.mp hL_eq).resolve_left hfac

/-- Convenience form of `annihilatorOp_symmetry_eq_zero` assuming `LinearizedSymmetryCondition`
on the admissible domain `(∀ j, v j ≠ 0)` and `A + B * prod v ≠ 0`. -/
theorem annihilatorOp_symmetry_eq_zero_of_forall {Q : ℕ → ℝ → 𝕜} {A B : ℝ} {n : ℕ}
    {u : Fin 5 → ℝ} (hA : A ≠ 0) (hB : B ≠ 0) (hu : ∀ j : Fin 5, u j ≠ 0)
    (hD : A + B * (u 0 * u 1 * u 2 * u 3 * u 4) ≠ 0)
    (hQ0 : DifferentiableAt ℝ (Q n) (u 0)) (hQ1 : DifferentiableAt ℝ (Q (n + 2)) (u 1))
    (hQ10 : DifferentiableAt ℝ (Q (n + 10)) (ratTenthRhs A B u))
    (hlsc : ∀ v : Fin 5 → ℝ, (∀ j : Fin 5, v j ≠ 0) →
      A + B * (v 0 * v 1 * v 2 * v 3 * v 4) ≠ 0 →
      LinearizedSymmetryCondition Q (ratTenthRhs A B) n v) :
    -deriv (Q n) (u 0) + (2 / u 0) • Q n (u 0) + deriv (Q (n + 2)) (u 1) +
      Q (n + 4) (u 2) / algebraMap ℝ 𝕜 (u 2) + Q (n + 6) (u 3) / algebraMap ℝ 𝕜 (u 3) +
      Q (n + 8) (u 4) / algebraMap ℝ 𝕜 (u 4) = 0 := by
  have hlsc0 : ∀ᶠ t in 𝓝 (u 0),
      LinearizedSymmetryCondition Q (ratTenthRhs A B) n (Function.update u 0 t) := by
    have hne : ∀ᶠ t : ℝ in 𝓝 (u 0), t ≠ 0 :=
      (continuousAt_id : ContinuousAt (fun t : ℝ ↦ t) (u 0)).eventually_ne (hu 0)
    refine ((eventually_denom_update0 hD).and hne).mono fun t ⟨htD, ht0⟩ ↦ hlsc _ (fun j ↦ ?_) htD
    fin_cases j <;> simp [ht0, hu 1, hu 2, hu 3, hu 4]
  have hlsc1 : ∀ᶠ s in 𝓝 (u 1),
      LinearizedSymmetryCondition Q (ratTenthRhs A B) n (Function.update u 1 s) := by
    have hne : ∀ᶠ s : ℝ in 𝓝 (u 1), s ≠ 0 :=
      (continuousAt_id : ContinuousAt (fun s : ℝ ↦ s) (u 1)).eventually_ne (hu 1)
    refine ((eventually_denom_update1 hD).and hne).mono fun s ⟨hsD, hs0⟩ ↦ hlsc _ (fun j ↦ ?_) hsD
    fin_cases j <;> simp [hs0, hu 0, hu 2, hu 3, hu 4]
  exact annihilatorOp_symmetry_eq_zero hA hB hu hD hQ0 hQ1 hQ10 hlsc0 hlsc1

/-- Scaled form of `\eqref{a13}` multiplied by an arbitrary scalar `α : 𝕜`. -/
theorem annihilatorOp_symmetry_eq_zero_scaled {Q : ℕ → ℝ → 𝕜} {A B : ℝ} {n : ℕ} {u : Fin 5 → ℝ}
    (α : 𝕜) (hA : A ≠ 0) (hB : B ≠ 0) (hu : ∀ j : Fin 5, u j ≠ 0)
    (hD : A + B * (u 0 * u 1 * u 2 * u 3 * u 4) ≠ 0)
    (hQ0 : DifferentiableAt ℝ (Q n) (u 0)) (hQ1 : DifferentiableAt ℝ (Q (n + 2)) (u 1))
    (hQ10 : DifferentiableAt ℝ (Q (n + 10)) (ratTenthRhs A B u))
    (hlsc0 : ∀ᶠ t in 𝓝 (u 0),
      LinearizedSymmetryCondition Q (ratTenthRhs A B) n (Function.update u 0 t))
    (hlsc1 : ∀ᶠ s in 𝓝 (u 1),
      LinearizedSymmetryCondition Q (ratTenthRhs A B) n (Function.update u 1 s)) :
    -α * deriv (Q n) (u 0) + (2 / u 0) • (α * Q n (u 0)) + α * deriv (Q (n + 2)) (u 1) +
      α * Q (n + 4) (u 2) / algebraMap ℝ 𝕜 (u 2) + α * Q (n + 6) (u 3) / algebraMap ℝ 𝕜 (u 3) +
      α * Q (n + 8) (u 4) / algebraMap ℝ 𝕜 (u 4) = 0 := by
  have h := annihilatorOp_symmetry_eq_zero hA hB hu hD hQ0 hQ1 hQ10 hlsc0 hlsc1
  calc _ = α * (-deriv (Q n) (u 0) + (2 / u 0) • Q n (u 0) + deriv (Q (n + 2)) (u 1) +
        Q (n + 4) (u 2) / algebraMap ℝ 𝕜 (u 2) + Q (n + 6) (u 3) / algebraMap ℝ 𝕜 (u 3) +
        Q (n + 8) (u 4) / algebraMap ℝ 𝕜 (u 4)) := by simp only [Algebra.smul_def]; ring
    _ = 0 := by rw [h, mul_zero]

end AnnihilatorReduction

/-! ### 4. ODE reduction (`\eqref{f1}`) and quadratic-ansatz characterization (`\eqref{f4}`) -/

section OdeAndQuadraticAnsatz

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]

/-- General solution on any open preconnected set `I` avoiding `0` of `\eqref{f1}`:
$\frac{d}{dx}\left(-q'(x) + \frac{2}{x} q(x)\right) = 0 \implies q(x) = \gamma x^2 + \alpha x$. -/
theorem ode_f1_solution_of_isOpen {I : Set ℝ} (hIopen : IsOpen I) (hIconn : IsPreconnected I)
    (hI0 : (0 : ℝ) ∉ I) {q : ℝ → 𝕜} (hq : DifferentiableOn ℝ q I)
    (hq' : DifferentiableOn ℝ (deriv q) I)
    (hode : ∀ x ∈ I, deriv (fun t ↦ -deriv q t + (2 / t : ℝ) • q t) x = 0) :
    ∃ γ α : 𝕜, ∀ x ∈ I, q x = γ * (algebraMap ℝ 𝕜 x) ^ 2 + α * algebraMap ℝ 𝕜 x := by
  set g : ℝ → 𝕜 := fun t ↦ -deriv q t + (2 / t : ℝ) • q t
  have hg_diff : DifferentiableOn ℝ g I := fun x hx ↦ by
    have hrat := (differentiableAt_const (2 : ℝ)).div differentiableAt_id
      (ne_of_mem_of_not_mem hx hI0)
    exact ((hq'.differentiableAt (hIopen.mem_nhds hx)).neg.add
      (hrat.smul (hq.differentiableAt (hIopen.mem_nhds hx)))).differentiableWithinAt
  obtain ⟨c, hc⟩ := hIopen.exists_is_const_of_deriv_eq_zero hIconn hg_diff hode
  set k : ℝ → 𝕜 := fun t ↦ (t ^ 2)⁻¹ • q t - t⁻¹ • c
  have hk_hasDeriv : ∀ x ∈ I, HasDerivAt k 0 x := fun x hx ↦ by
    have hx0 : x ≠ 0 := ne_of_mem_of_not_mem hx hI0
    have hpow2 : HasDerivAt (fun t : ℝ ↦ (t ^ 2)⁻¹) (-2 / x ^ 3) x := by
      convert (hasDerivAt_pow 2 x).inv (pow_ne_zero 2 hx0) using 1; field_simp [hx0]; ring
    have hk_at := (hpow2.smul (hq.differentiableAt (hIopen.mem_nhds hx)).hasDerivAt).sub
      ((hasDerivAt_inv hx0).smul_const c)
    have hcx : deriv q x = (2 / x : ℝ) • q x - c := by
      have := hc x hx; dsimp only [g] at this; linear_combination -this
    have hEq : (x ^ 2)⁻¹ • deriv q x + (-2 / x ^ 3) • q x - (-(x ^ 2)⁻¹) • c = 0 := by
      rw [hcx, smul_sub, smul_smul]
      simp only [Algebra.smul_def, map_div₀, map_mul, map_pow, map_inv₀, map_neg, map_ofNat]
      have hx0k : algebraMap ℝ 𝕜 x ≠ 0 := alg_ne_zero hx0
      field_simp [hx0k]; ring
    rwa [hEq] at hk_at
  obtain ⟨γ, hγ⟩ := hIopen.exists_is_const_of_deriv_eq_zero hIconn
    (fun x hx ↦ (hk_hasDeriv x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (hk_hasDeriv x hx).deriv)
  refine ⟨γ, c, fun x hx ↦ ?_⟩
  have hx0 : x ≠ 0 := ne_of_mem_of_not_mem hx hI0
  have hsmul := congrArg ((x ^ 2) • ·) (hγ x hx)
  dsimp only [k] at hsmul
  rw [smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hx0), one_smul] at hsmul
  have hxq : q x = (x ^ 2) • γ + (x ^ 2 * x⁻¹) • c := by linear_combination hsmul
  have hxpow : x ^ 2 * x⁻¹ = x := by field_simp [hx0]
  rw [hxq, hxpow, Algebra.smul_def, Algebra.smul_def, map_pow, mul_comm _ γ, mul_comm _ c]

/-- Solution of `\eqref{f1}` on `Set.Ioi (0 : ℝ)` and `Set.Iio (0 : ℝ)` (forcing $\beta_n = 0$). -/
theorem ode_f1_solution_on {I : Set ℝ} (hI : I = Set.Ioi (0 : ℝ) ∨ I = Set.Iio (0 : ℝ))
    {q : ℝ → 𝕜} (hq : DifferentiableOn ℝ q I) (hq' : DifferentiableOn ℝ (deriv q) I)
    (hode : ∀ x ∈ I, deriv (fun t ↦ -deriv q t + (2 / t : ℝ) • q t) x = 0) :
    ∃ γ α : 𝕜, ∀ x ∈ I, q x = γ * (algebraMap ℝ 𝕜 x) ^ 2 + α * algebraMap ℝ 𝕜 x := by
  rcases hI with rfl | rfl
  · exact ode_f1_solution_of_isOpen isOpen_Ioi isPreconnected_Ioi (by simp) hq hq' hode
  · exact ode_f1_solution_of_isOpen isOpen_Iio isPreconnected_Iio (by simp) hq hq' hode

/-- Differentiating `\eqref{a13}` with respect to $u_0$ yields `\eqref{f1}` and hence
$Q(n, x) = \gamma_n x^2 + \alpha_n x$ on `I = (0, \infty)` or `I = (-\infty, 0)`. -/
theorem annihilatorOp_symmetry_ode_f1 {Q : ℕ → ℝ → 𝕜} {A B : ℝ} {n : ℕ} {I : Set ℝ}
    (hI : I = Set.Ioi (0 : ℝ) ∨ I = Set.Iio (0 : ℝ)) (hA : A ≠ 0) (hB : B ≠ 0)
    (hQn : DifferentiableOn ℝ (Q n) I) (hQn' : DifferentiableOn ℝ (deriv (Q n)) I)
    (hQ1 : ∀ y ∈ ({1, 2} : Finset ℝ), DifferentiableAt ℝ (Q (n + 2)) y)
    (hQ10 : ∀ x ∈ I, ∀ y ∈ ({1, 2} : Finset ℝ),
      DifferentiableAt ℝ (Q (n + 10)) (ratTenthRhs A B ![x, y, 1, 1, 1]))
    (hlsc : ∀ v : Fin 5 → ℝ, (∀ j : Fin 5, v j ≠ 0) →
      A + B * (v 0 * v 1 * v 2 * v 3 * v 4) ≠ 0 →
      LinearizedSymmetryCondition Q (ratTenthRhs A B) n v) :
    ∃ γ α : 𝕜, ∀ x ∈ I, Q n x = γ * (algebraMap ℝ 𝕜 x) ^ 2 + α * algebraMap ℝ 𝕜 x := by
  have hIopen : IsOpen I := by rcases hI with rfl | rfl <;> [exact isOpen_Ioi; exact isOpen_Iio]
  have hI0 : (0 : ℝ) ∉ I := by rcases hI with rfl | rfl <;> simp
  refine ode_f1_solution_on hI hQn hQn' fun x hx ↦ ?_
  have hx0 : x ≠ 0 := ne_of_mem_of_not_mem hx hI0
  have pick : ∃ u1 ∈ ({1, 2} : Finset ℝ), A + B * (x * u1 * 1 * 1 * 1) ≠ 0 := by
    by_cases h1 : A + B * (x * 1 * 1 * 1 * 1) = 0
    · refine ⟨2, by simp, fun h2 ↦ ?_⟩
      have : B * x = 0 := by linear_combination h2 - h1
      rcases mul_eq_zero.mp this with hB0 | hx0' <;> [exact hB hB0; exact hx0 hx0']
    · exact ⟨1, by simp, h1⟩
  obtain ⟨u1, hu1_mem, hD⟩ := pick
  have hu1_ne : u1 ≠ 0 := by
    rcases Finset.mem_insert.mp hu1_mem with rfl | h
    · norm_num
    · rw [Finset.mem_singleton.mp h]; norm_num
  set C : 𝕜 := deriv (Q (n + 2)) u1 + Q (n + 4) 1 + Q (n + 6) 1 + Q (n + 8) 1
  have hev : (fun t ↦ -deriv (Q n) t + (2 / t : ℝ) • Q n t) =ᶠ[𝓝 x] fun _ ↦ -C := by
    have hcont : ContinuousAt (fun t : ℝ ↦ A + B * (t * u1 * 1 * 1 * 1)) x := by fun_prop
    refine (Filter.Eventually.and (hIopen.mem_nhds hx) (hcont.eventually_ne hD)).mono
      fun t ⟨htI, htD⟩ ↦ ?_
    have ht0 : t ≠ 0 := ne_of_mem_of_not_mem htI hI0
    set v : Fin 5 → ℝ := ![t, u1, 1, 1, 1]
    have hv0 : v 0 = t := rfl; have hv1 : v 1 = u1 := rfl
    have hv2 : v 2 = 1 := rfl; have hv3 : v 3 = 1 := rfl; have hv4 : v 4 = 1 := rfl
    have hQ0_t : DifferentiableAt ℝ (Q n) (v 0) := by
      rw [hv0]; exact hQn.differentiableAt (hIopen.mem_nhds htI)
    have hQ1_t : DifferentiableAt ℝ (Q (n + 2)) (v 1) := by rw [hv1]; exact hQ1 u1 hu1_mem
    have hQ10_t : DifferentiableAt ℝ (Q (n + 10)) (ratTenthRhs A B v) := hQ10 t htI u1 hu1_mem
    have hv_ne : ∀ j : Fin 5, v j ≠ 0 := fun j ↦ by fin_cases j <;> simp [v, ht0, hu1_ne]
    have ha13 := annihilatorOp_symmetry_eq_zero_of_forall hA hB hv_ne htD hQ0_t hQ1_t hQ10_t hlsc
    rw [hv0, hv1, hv2, hv3, hv4, map_one, div_one] at ha13
    linear_combination ha13
  rw [hev.deriv_eq, deriv_const]

/-- Any linear characteristic $Q(m, x) = \alpha_m x$ whose coefficient sequence solves `\eqref{f4}`
satisfies `LinearizedSymmetryCondition` for `ratTenthRhs A B`. -/
theorem linearSym_satisfies_LSC {α : ℕ → 𝕜}
    (hα : ∀ m : ℕ, α m + α (m + 2) + α (m + 4) + α (m + 6) + α (m + 8) = 0)
    {A B : ℝ} (n : ℕ) {u : Fin 5 → ℝ}
    (hD : A + B * (u 0 * u 1 * u 2 * u 3 * u 4) ≠ 0) :
    LinearizedSymmetryCondition (fun m x ↦ α m * algebraMap ℝ 𝕜 x)
      (ratTenthRhs A B) n u := by
  have h10 : α (n + 10) = α n := by
    have h1 := hα n; have h2 := hα (n + 2)
    have e4 : n + 2 + 2 = n + 4 := by omega
    have e6 : n + 2 + 4 = n + 6 := by omega
    have e8 : n + 2 + 6 = n + 8 := by omega
    have e10 : n + 2 + 8 = n + 10 := by omega
    rw [e4, e6, e8, e10] at h2; linear_combination h2 - h1
  have hlsc := ratTenthRhs_lsc_eq (fun m x ↦ α m * algebraMap ℝ 𝕜 x) n hD
  rw [linearizedSymmetryCondition_iff]
  change (fun m x ↦ α m * algebraMap ℝ 𝕜 x) (n + 10) (ratTenthRhs A B u) -
      tenthSymmetryAction (fun m x ↦ α m * algebraMap ℝ 𝕜 x) (ratTenthRhs A B) n u = 0
  rw [hlsc]
  obtain ⟨e1, e2, e3, e4⟩ := erase_fin5_vals u
  rw [sum_erase_zero_fin5, e1, e2, e3, e4]
  change α (n + 10) * algebraMap ℝ 𝕜 (u 0 / (A + B * (u 0 * u 1 * u 2 * u 3 * u 4))) -
      (algebraMap ℝ 𝕜 A * (α n * algebraMap ℝ 𝕜 (u 0)) - algebraMap ℝ 𝕜 (B * u 0) *
        (α (n + 2) * algebraMap ℝ 𝕜 (u 1) * algebraMap ℝ 𝕜 (u 0 * u 2 * u 3 * u 4) +
         α (n + 4) * algebraMap ℝ 𝕜 (u 2) * algebraMap ℝ 𝕜 (u 0 * u 1 * u 3 * u 4) +
         α (n + 6) * algebraMap ℝ 𝕜 (u 3) * algebraMap ℝ 𝕜 (u 0 * u 1 * u 2 * u 4) +
         α (n + 8) * algebraMap ℝ 𝕜 (u 4) * algebraMap ℝ 𝕜 (u 0 * u 1 * u 2 * u 3))) /
        algebraMap ℝ 𝕜 (A + B * (u 0 * u 1 * u 2 * u 3 * u 4)) ^ 2 = 0
  have hα8 : α (n + 8) = -(α n + α (n + 2) + α (n + 4) + α (n + 6)) := by
    linear_combination hα n
  have hDk : algebraMap ℝ 𝕜 (A + B * (u 0 * u 1 * u 2 * u 3 * u 4)) ≠ 0 := alg_ne_zero hD
  rw [h10, hα8, map_div₀, ← mul_div_assoc, sub_eq_zero,
    div_eq_div_iff hDk (pow_ne_zero 2 hDk)]
  simp only [map_add, map_mul]
  ring

private lemma quad_hasDerivAt (γ α β : 𝕜) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ γ * algebraMap ℝ 𝕜 t ^ 2 + α * algebraMap ℝ 𝕜 t + β)
      (2 * γ * algebraMap ℝ 𝕜 x + α) x := by
  have h1 := ((hasDerivAt_algebraMap_sq (𝕜 := 𝕜) x).const_mul γ)
  have h2 := ((hasDerivAt_algebraMap x).const_mul α)
  exact ((h1.add h2).add (hasDerivAt_const x β)).congr_deriv (by ring)

/-- Counterexample for line 196 (`Q(n, x_n) = \gamma_n x_n^2 + \alpha_n x_n + \beta_n`): when
$\beta \neq 0$, the quadratic polynomial $q(t) = \gamma t^2 + \alpha t + \beta$ does not satisfy
the second-order ODE `\eqref{f1}` at any $x \neq 0$, since
$\frac{d}{dx}\bigl(-q'(x) + \frac{2}{x} q(x)\bigr) = -\frac{2\beta}{x^2} \neq 0$. -/
theorem ode_f1_const_term_ne_zero (γ α : 𝕜) {β : 𝕜} (hβ : β ≠ 0) {x : ℝ} (hx : x ≠ 0) :
    let q : ℝ → 𝕜 := fun t ↦ γ * (algebraMap ℝ 𝕜 t) ^ 2 + α * algebraMap ℝ 𝕜 t + β
    deriv (fun t ↦ -deriv q t + (2 / t : ℝ) • q t) x =
      -(2 * β / (algebraMap ℝ 𝕜 x) ^ 2) ∧
      deriv (fun t ↦ -deriv q t + (2 / t : ℝ) • q t) x ≠ 0 := by
  intro q
  have hev : (fun t : ℝ ↦ -deriv q t + (2 / t : ℝ) • q t) =ᶠ[𝓝 x]
      fun t : ℝ ↦ α + ((2 : ℝ) * t⁻¹) • β := by
    have hne : ∀ᶠ t : ℝ in 𝓝 x, t ≠ 0 :=
      (continuousAt_id : ContinuousAt (fun t : ℝ ↦ t) x).eventually_ne hx
    refine hne.mono fun t ht ↦ ?_
    dsimp only [q]
    rw [(quad_hasDerivAt γ α β t).deriv]
    simp only [Algebra.smul_def, map_div₀, map_mul, map_inv₀, map_ofNat]
    field_simp [alg_ne_zero ht]
    ring
  have hd_term : HasDerivAt (fun t : ℝ ↦ α + ((2 : ℝ) * t⁻¹) • β)
      (-(2 * β / (algebraMap ℝ 𝕜 x) ^ 2)) x := by
    have hd := (hasDerivAt_const x α).add (((hasDerivAt_inv hx).const_mul (2 : ℝ)).smul_const β)
    refine hd.congr_deriv ?_
    simp only [zero_add, Algebra.smul_def, map_mul, map_neg, map_inv₀, map_pow, map_ofNat]
    field_simp [alg_ne_zero hx]
  have hval : deriv (fun t ↦ -deriv q t + (2 / t : ℝ) • q t) x =
      -(2 * β / (algebraMap ℝ 𝕜 x) ^ 2) := by
    rw [hev.deriv_eq, hd_term.deriv]
  have h20 : (2 : 𝕜) ≠ 0 := by
    simpa only [map_ofNat] using alg_ne_zero (by norm_num : (2 : ℝ) ≠ 0)
  refine ⟨hval, ?_⟩
  rw [hval]
  exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero h20 hβ) (pow_ne_zero 2 (alg_ne_zero hx)))

private lemma pick_two_admissible {A B : ℝ} (hB : B ≠ 0) :
    ∃ t₁ t₂ : ℝ, t₁ ≠ 0 ∧ t₂ ≠ 0 ∧ t₁ ≠ t₂ ∧ A + B * t₁ ≠ 0 ∧ A + B * t₂ ≠ 0 := by
  by_cases h1 : A + B * 1 = 0
  · refine ⟨2, 3, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
    · intro h2; apply hB; linear_combination h2 - h1
    · intro h3; apply hB; linear_combination (h3 - h1) / 2
  · by_cases h2 : A + B * 2 = 0
    · refine ⟨1, 3, by norm_num, by norm_num, by norm_num, h1, ?_⟩
      intro h3; apply hB; linear_combination h3 - h2
    · exact ⟨1, 2, by norm_num, by norm_num, by norm_num, h1, h2⟩

/-- **Quadratic-ansatz characterization (`\eqref{f4}`)**: for
$Q(m, x) = \gamma_m x^2 + \alpha_m x + \beta_m$ and $A_n, B_n \neq 0$,
`LinearizedSymmetryCondition` holds on all admissible tuples iff $\gamma_n = 0$, $\beta_n = 0$, and
$\alpha_n + \alpha_{n+2} + \alpha_{n+4} + \alpha_{n+6} + \alpha_{n+8} = 0$ for all $n$. -/
theorem quadAnsatz_lsc_iff {A B : ℕ → ℝ} (hA : ∀ n : ℕ, A n ≠ 0) (hB : ∀ n : ℕ, B n ≠ 0)
    (γ α β : ℕ → 𝕜) :
    (∀ (n : ℕ) (u : Fin 5 → ℝ), (∀ j : Fin 5, u j ≠ 0) →
      A n + B n * (u 0 * u 1 * u 2 * u 3 * u 4) ≠ 0 →
      LinearizedSymmetryCondition
        (fun m x ↦ γ m * (algebraMap ℝ 𝕜 x) ^ 2 + α m * algebraMap ℝ 𝕜 x + β m)
        (ratTenthRhs (A n) (B n)) n u) ↔
      (∀ n : ℕ, γ n = 0) ∧ (∀ n : ℕ, β n = 0) ∧
        (∀ n : ℕ, α n + α (n + 2) + α (n + 4) + α (n + 6) + α (n + 8) = 0) := by
  constructor
  · intro hlsc
    let Q : ℕ → ℝ → 𝕜 :=
      fun m x ↦ γ m * (algebraMap ℝ 𝕜 x) ^ 2 + α m * algebraMap ℝ 𝕜 x + β m
    have hQ_diff : ∀ m x, DifferentiableAt ℝ (Q m) x :=
      fun m x ↦ (quad_hasDerivAt (γ m) (α m) (β m) x).differentiableAt
    have hQ_deriv : ∀ m x, deriv (Q m) x = 2 * γ m * algebraMap ℝ 𝕜 x + α m :=
      fun m x ↦ (quad_hasDerivAt (γ m) (α m) (β m) x).deriv
    have ha13 : ∀ (n : ℕ) (u : Fin 5 → ℝ), (∀ j : Fin 5, u j ≠ 0) →
        A n + B n * (u 0 * u 1 * u 2 * u 3 * u 4) ≠ 0 →
        (α n + α (n + 2) + α (n + 4) + α (n + 6) + α (n + 8)) +
          2 * β n / algebraMap ℝ 𝕜 (u 0) + 2 * γ (n + 2) * algebraMap ℝ 𝕜 (u 1) +
          (γ (n + 4) * algebraMap ℝ 𝕜 (u 2) + β (n + 4) / algebraMap ℝ 𝕜 (u 2)) +
          (γ (n + 6) * algebraMap ℝ 𝕜 (u 3) + β (n + 6) / algebraMap ℝ 𝕜 (u 3)) +
          (γ (n + 8) * algebraMap ℝ 𝕜 (u 4) + β (n + 8) / algebraMap ℝ 𝕜 (u 4)) = 0 := by
      intro n u hu hD
      have h := annihilatorOp_symmetry_eq_zero_of_forall (hA n) (hB n) hu hD
        (hQ_diff n (u 0)) (hQ_diff (n + 2) (u 1)) (hQ_diff (n + 10) (ratTenthRhs (A n) (B n) u))
        (hlsc n)
      rw [hQ_deriv, hQ_deriv] at h
      simp only [Q, Algebra.smul_def, map_div₀, map_ofNat] at h
      field_simp [alg_ne_zero (hu 0), alg_ne_zero (hu 2), alg_ne_zero (hu 3),
        alg_ne_zero (hu 4)] at h ⊢
      linear_combination h
    have h20 : (2 : 𝕜) ≠ 0 := by
      simpa only [map_ofNat] using alg_ne_zero (by norm_num : (2 : ℝ) ≠ 0)
    have hβ : ∀ n : ℕ, β n = 0 := fun n ↦ by
      obtain ⟨t₁, t₂, ht1, ht2, hne, hD1, hD2⟩ := pick_two_admissible (hB n)
      let u₁ := Function.update (fun _ : Fin 5 ↦ (1 : ℝ)) 0 t₁
      let u₂ := Function.update (fun _ : Fin 5 ↦ (1 : ℝ)) 0 t₂
      obtain ⟨p10, p11, p12, p13, p14⟩ := update0_vals (fun _ : Fin 5 ↦ (1 : ℝ)) t₁
      obtain ⟨p20, p21, p22, p23, p24⟩ := update0_vals (fun _ : Fin 5 ↦ (1 : ℝ)) t₂
      have e1 := ha13 n u₁ (fun j ↦ by fin_cases j <;> simp [u₁, ht1])
        (by dsimp [u₁]; rw [p10, p11, p12, p13, p14]; simpa using hD1)
      have e2 := ha13 n u₂ (fun j ↦ by fin_cases j <;> simp [u₂, ht2])
        (by dsimp [u₂]; rw [p20, p21, p22, p23, p24]; simpa using hD2)
      dsimp [u₁, u₂] at e1 e2
      rw [p10, p11, p12, p13, p14] at e1; rw [p20, p21, p22, p23, p24] at e2
      have hdiff : 2 * β n * ((algebraMap ℝ 𝕜 t₁)⁻¹ - (algebraMap ℝ 𝕜 t₂)⁻¹) = 0 := by
        linear_combination e1 - e2
      have hinv : (algebraMap ℝ 𝕜 t₁)⁻¹ - (algebraMap ℝ 𝕜 t₂)⁻¹ ≠ 0 := fun h0 ↦
        hne ((algebraMap ℝ 𝕜).injective (inv_inj.mp (sub_eq_zero.mp h0)))
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hinv)).resolve_left h20
    have hγ_ge2 : ∀ n : ℕ, γ (n + 2) = 0 := fun n ↦ by
      obtain ⟨t₁, t₂, ht1, ht2, hne, hD1, hD2⟩ := pick_two_admissible (hB n)
      let u₁ := Function.update (fun _ : Fin 5 ↦ (1 : ℝ)) 1 t₁
      let u₂ := Function.update (fun _ : Fin 5 ↦ (1 : ℝ)) 1 t₂
      obtain ⟨p10, p11, p12, p13, p14⟩ := update1_vals (fun _ : Fin 5 ↦ (1 : ℝ)) t₁
      obtain ⟨p20, p21, p22, p23, p24⟩ := update1_vals (fun _ : Fin 5 ↦ (1 : ℝ)) t₂
      have e1 := ha13 n u₁ (fun j ↦ by fin_cases j <;> simp [u₁, ht1])
        (by dsimp [u₁]; rw [p10, p11, p12, p13, p14]; simpa using hD1)
      have e2 := ha13 n u₂ (fun j ↦ by fin_cases j <;> simp [u₂, ht2])
        (by dsimp [u₂]; rw [p20, p21, p22, p23, p24]; simpa using hD2)
      dsimp [u₁, u₂] at e1 e2
      rw [p10, p11, p12, p13, p14] at e1; rw [p20, p21, p22, p23, p24] at e2
      have hdiff : 2 * γ (n + 2) * (algebraMap ℝ 𝕜 t₁ - algebraMap ℝ 𝕜 t₂) = 0 := by
        linear_combination e1 - e2
      have hsub : algebraMap ℝ 𝕜 t₁ - algebraMap ℝ 𝕜 t₂ ≠ 0 :=
        sub_ne_zero.mpr fun h ↦ hne ((algebraMap ℝ 𝕜).injective h)
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hsub)).resolve_left h20
    have hα : ∀ n : ℕ, α n + α (n + 2) + α (n + 4) + α (n + 6) + α (n + 8) = 0 := fun n ↦ by
      obtain ⟨t₁, _, ht1, _, _, hD1, _⟩ := pick_two_admissible (hB n)
      let u₁ := Function.update (fun _ : Fin 5 ↦ (1 : ℝ)) 0 t₁
      obtain ⟨p10, p11, p12, p13, p14⟩ := update0_vals (fun _ : Fin 5 ↦ (1 : ℝ)) t₁
      have e1 := ha13 n u₁ (fun j ↦ by fin_cases j <;> simp [u₁, ht1])
        (by dsimp [u₁]; rw [p10, p11, p12, p13, p14]; simpa using hD1)
      dsimp [u₁] at e1; rw [p10, p11, p12, p13, p14] at e1
      have g2 : γ (n + 2) = 0 := hγ_ge2 n
      have g4 : γ (n + 4) = 0 := by simpa [Nat.add_assoc] using hγ_ge2 (n + 2)
      have g6 : γ (n + 6) = 0 := by simpa [Nat.add_assoc] using hγ_ge2 (n + 4)
      have g8 : γ (n + 8) = 0 := by simpa [Nat.add_assoc] using hγ_ge2 (n + 6)
      simp only [hβ, g2, g4, g6, g8, zero_mul, mul_zero, zero_div, add_zero] at e1
      exact e1
    have hγ : ∀ n : ℕ, γ n = 0 := fun n ↦ by
      obtain ⟨t₁, _, ht1, _, _, hD1, _⟩ := pick_two_admissible (hB n)
      have h10 : α (n + 10) = α n := by
        have ha1 := hα n; have ha2 := hα (n + 2)
        have e4 : n + 2 + 2 = n + 4 := by omega
        have e6 : n + 2 + 4 = n + 6 := by omega
        have e8 : n + 2 + 6 = n + 8 := by omega
        have e10 : n + 2 + 8 = n + 10 := by omega
        rw [e4, e6, e8, e10] at ha2; linear_combination ha2 - ha1
      have g2 : γ (n + 2) = 0 := hγ_ge2 n
      have g4 : γ (n + 4) = 0 := by simpa [Nat.add_assoc] using hγ_ge2 (n + 2)
      have g6 : γ (n + 6) = 0 := by simpa [Nat.add_assoc] using hγ_ge2 (n + 4)
      have g8 : γ (n + 8) = 0 := by simpa [Nat.add_assoc] using hγ_ge2 (n + 6)
      have g10 : γ (n + 10) = 0 := by simpa [Nat.add_assoc] using hγ_ge2 (n + 8)
      let u := Function.update (fun _ : Fin 5 ↦ (1 : ℝ)) 0 t₁
      obtain ⟨p0, p1, p2, p3, p4⟩ := update0_vals (fun _ : Fin 5 ↦ (1 : ℝ)) t₁
      have hu : ∀ j : Fin 5, u j ≠ 0 := fun j ↦ by fin_cases j <;> simp [u, ht1]
      have hD : A n + B n * (u 0 * u 1 * u 2 * u 3 * u 4) ≠ 0 := by
        dsimp [u]; rw [p0, p1, p2, p3, p4]; simpa using hD1
      have hlsc_u := hlsc n u hu hD
      rw [linearizedSymmetryCondition_iff] at hlsc_u
      change Q (n + 10) (ratTenthRhs (A n) (B n) u) -
          tenthSymmetryAction Q (ratTenthRhs (A n) (B n)) n u = 0 at hlsc_u
      rw [ratTenthRhs_lsc_eq Q n hD] at hlsc_u
      obtain ⟨e1, e2, e3, e4⟩ := erase_fin5_vals u
      rw [sum_erase_zero_fin5, e1, e2, e3, e4] at hlsc_u
      change Q (n + 10) (u 0 / (A n + B n * (u 0 * u 1 * u 2 * u 3 * u 4))) -
          (algebraMap ℝ 𝕜 (A n) * Q n (u 0) - algebraMap ℝ 𝕜 (B n * u 0) *
            (Q (n + 2 * 1) (u 1) * algebraMap ℝ 𝕜 (u 0 * u 2 * u 3 * u 4) +
             Q (n + 2 * 2) (u 2) * algebraMap ℝ 𝕜 (u 0 * u 1 * u 3 * u 4) +
             Q (n + 2 * 3) (u 3) * algebraMap ℝ 𝕜 (u 0 * u 1 * u 2 * u 4) +
             Q (n + 2 * 4) (u 4) * algebraMap ℝ 𝕜 (u 0 * u 1 * u 2 * u 3))) /
            algebraMap ℝ 𝕜 (A n + B n * (u 0 * u 1 * u 2 * u 3 * u 4)) ^ 2 = 0 at hlsc_u
      dsimp [u] at hlsc_u; rw [p0, p1, p2, p3, p4] at hlsc_u
      simp only [Q, hβ, g2, g4, g6, g8, g10, h10, zero_mul, zero_add, add_zero, mul_one,
        map_one] at hlsc_u
      have hα_sum : α (n + 2) + α (n + 4) + α (n + 6) + α (n + 8) = -α n := by
        linear_combination hα n
      have hDk : algebraMap ℝ 𝕜 (A n + B n * t₁) ≠ 0 := alg_ne_zero hD1
      have hsimp : -(algebraMap ℝ 𝕜 (A n) * (γ n * algebraMap ℝ 𝕜 t₁ ^ 2)) /
          algebraMap ℝ 𝕜 (A n + B n * t₁) ^ 2 = 0 := by
        convert hlsc_u using 1
        rw [map_div₀]
        field_simp [hDk]
        simp only [map_add, map_mul]
        linear_combination (algebraMap ℝ 𝕜 (B n) * algebraMap ℝ 𝕜 t₁ ^ 2) * (-hα_sum)
      have hnum := (div_eq_zero_iff.mp hsimp).resolve_right (pow_ne_zero 2 hDk)
      exact (mul_eq_zero.mp ((mul_eq_zero.mp (neg_eq_zero.mp hnum)).resolve_left
        (alg_ne_zero (hA n)))).resolve_right (pow_ne_zero 2 (alg_ne_zero ht1))
    exact ⟨hγ, hβ, hα⟩
  · rintro ⟨hγ, hβ, hα⟩ n u _ hD
    have hfun : (fun m x ↦ γ m * (algebraMap ℝ 𝕜 x) ^ 2 + α m * algebraMap ℝ 𝕜 x + β m) =
        fun m x ↦ α m * algebraMap ℝ 𝕜 x := by
      ext m x; simp [hγ m, hβ m]
    rw [hfun]; exact linearSym_satisfies_LSC hα n hD

end OdeAndQuadraticAnsatz

end Papers.arxiv_2409_19244
