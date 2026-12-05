module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "Irrationality of the
   Deformed Euler Numbers ${\rm e}_{s,t,u}$", arXiv:2406.15930,
   https://arxiv.org/abs/2406.15930. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_15930.DeformedExponential

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2406_15930.STDerivative

/-!
# Deformed Euler `(s, t)`-Numbers and Parameter Regimes

This module formalizes Section 3.1 of Ronald Orozco López,
*Irrationality of the Deformed Euler Numbers $\mathrm{e}_{s,t,u}$* (`arXiv:2406.15930`), under
standard Lean axioms.

## Main declarations

* `deformedEulerTerm`, `deformedEuler`, `eulerST`, `deformedEulerInvTerm`, `deformedEulerInv`:
  real series terms and infinite series for $\mathrm{e}_{s,t,u}$, $\mathrm{e}_{s,t}$, and
  $\mathrm{e}_{s,t,u}^{-1}$, with unconditional complex-cast bridges `ofReal_deformedEuler`,
  `ofReal_eulerST`, and `ofReal_deformedEulerInv` to `deformedExp` and `expST`.
* `eulerDeformed`, `eulerST_two_neg_one`, `eulerFibDeformed`, `eulerFib`, `eulerPellDeformed`,
  `eulerPell`, `eulerJacobsthalDeformed`, `eulerJacobsthal`, `eulerMersenneDeformed`,
  `eulerMersenne`: classical $(2, -1)$, Fibonacci, Pell, Jacobsthal, and Mersenne specializations,
  expressed on the canonical `Nat.fib`, `Nat.pell`, `Nat.jacobsthal`, and `mersenne` sequences.
* `paramSetE11Star`, `paramSetE12Star`, `paramSetE21Star`, `paramSetE22Star`,
  `paramSetD11Star`, `paramSetD12Star`, `paramSetD21Star`, `paramSetD22Star`,
  `deformedEulerPhi`, `deformedEulerPhiInv`, `deformedEulerPhiPrime`, `deformedEulerPhiPrimeInv`:
  entire and boundary parameter regimes, root-magnitude bounds, regime-swap analysis, and absolute
  summability theorems.

## Source correspondence

* Section 3.1 (`eqn_ep`, Definitions 3 and 4, parameter sets $E_{ij}^*$ and $D_{ij}^*$, and the
  five classical specializations): `deformedEuler`, `eulerST`, `deformedEulerInv`,
  `eulerDeformed`, `eulerFibDeformed`, `eulerPellDeformed`, `eulerJacobsthalDeformed`,
  `eulerMersenneDeformed`, `paramSetE11Star`, `paramSetE12Star`, `paramSetE21Star`,
  `paramSetE22Star`, `paramSetD11Star`, `paramSetD12Star`, `paramSetD21Star`, `paramSetD22Star`,
  `deformedEulerPhi`, `deformedEulerPhiInv`, `deformedEulerPhiPrime`, `deformedEulerPhiPrimeInv`.

## Formalization Notes

* In Section 3.1, the sets $E_{12}^*$ and $E_{21}^*$ interchange $E_1$ and $E_2$: on
  $(-\infty, -1) \times (t - 1, -2\sqrt{-t}]$ one has $s < 0$ so $|q| > 1$ (`paramSetE12Star` is
  empty, `paramSetE12Star_eq_empty`), while on $(-\infty, -1) \times [2\sqrt{-t}, 1 - t)$ one has
  $s > 0$ so $0 < |q| < 1$ (`paramSetE21Star` is empty, `paramSetE21Star_eq_empty`). Swapping
  $E_1 \leftrightarrow E_2$ makes both regimes nonempty with both characteristic roots exceeding $1$
  in absolute value (`nonempty_swapped_paramSetE12Star`, `nonempty_swapped_paramSetE21Star`).
-/

@[expose] public section

namespace Papers.arxiv_2406_15930

open Filter Set
open scoped Topology

/-! ### Deformed Euler `(s, t)`-numbers and `ℂ`-cast bridges -/

section DeformedEulerDefs

/-- General `n`-th series term `u ^ C(n, 2) / {n}_{s,t}!` of the `u`-deformed Euler
`(s, t)`-number $\mathrm{e}_{s,t,u}$. -/
noncomputable def deformedEulerTerm (s t u : ℝ) (n : ℕ) : ℝ :=
  u ^ (n.choose 2) / genFibFactorial s t n

/-- Definitional formula for `deformedEulerTerm`. -/
theorem deformedEulerTerm_def (s t u : ℝ) (n : ℕ) :
    deformedEulerTerm s t u n = u ^ (n.choose 2) / genFibFactorial s t n := rfl

@[simp, grind =]
theorem deformedEulerTerm_zero (s t u : ℝ) : deformedEulerTerm s t u 0 = 1 := by
  simp [deformedEulerTerm_def]

@[simp, grind =]
theorem deformedEulerTerm_one (s t u : ℝ) : deformedEulerTerm s t u 1 = 1 := by
  simp [deformedEulerTerm_def]

/-- **The `u`-deformed Euler `(s, t)`-number $\mathrm{e}_{s,t,u}$.** Defined for all real
parameters `s, t, u` as the infinite series `∑' n : ℕ, u ^ C(n, 2) / {n}_{s,t}!`. -/
noncomputable def deformedEuler (s t u : ℝ) : ℝ :=
  ∑' n : ℕ, deformedEulerTerm s t u n

/-- Definitional formula for `deformedEuler`. -/
theorem deformedEuler_def (s t u : ℝ) :
    deformedEuler s t u = ∑' n : ℕ, deformedEulerTerm s t u n := rfl

/-- **The unweighted Euler `(s, t)`-number $\mathrm{e}_{s,t} = \mathrm{e}_{s,t,1}$.** -/
noncomputable def eulerST (s t : ℝ) : ℝ := deformedEuler s t 1

/-- Definitional formula for `eulerST`. -/
theorem eulerST_def (s t : ℝ) : eulerST s t = deformedEuler s t 1 := rfl

/-- Series expansion `eulerST s t = ∑' n : ℕ, 1 / {n}_{s,t}!`. -/
theorem eulerST_eq_tsum (s t : ℝ) :
    eulerST s t = ∑' n : ℕ, 1 / genFibFactorial s t n := by
  simp [eulerST_def, deformedEuler_def, deformedEulerTerm_def]

/-- General `n`-th alternating series term `(-1) ^ n * (u ^ C(n, 2) / {n}_{s,t}!)` of
$\mathrm{e}_{s,t,u}^{-1}$. -/
noncomputable def deformedEulerInvTerm (s t u : ℝ) (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n * (u ^ (n.choose 2) / genFibFactorial s t n)

/-- Definitional formula for `deformedEulerInvTerm`. -/
theorem deformedEulerInvTerm_def (s t u : ℝ) (n : ℕ) :
    deformedEulerInvTerm s t u n = (-1 : ℝ) ^ n * (u ^ (n.choose 2) / genFibFactorial s t n) := rfl

@[simp, grind =]
theorem deformedEulerInvTerm_zero (s t u : ℝ) : deformedEulerInvTerm s t u 0 = 1 := by
  simp [deformedEulerInvTerm_def]

@[simp, grind =]
theorem deformedEulerInvTerm_one (s t u : ℝ) : deformedEulerInvTerm s t u 1 = -1 := by
  simp [deformedEulerInvTerm_def]

/-- Relation `deformedEulerInvTerm s t u n = (-1) ^ n * deformedEulerTerm s t u n`. -/
theorem deformedEulerInvTerm_eq_neg_one_pow_mul (s t u : ℝ) (n : ℕ) :
    deformedEulerInvTerm s t u n = (-1 : ℝ) ^ n * deformedEulerTerm s t u n := rfl

/-- Equality of absolute values `|deformedEulerInvTerm s t u n| = |deformedEulerTerm s t u n|`. -/
@[simp]
theorem abs_deformedEulerInvTerm (s t u : ℝ) (n : ℕ) :
    |deformedEulerInvTerm s t u n| = |deformedEulerTerm s t u n| := by
  rw [deformedEulerInvTerm_eq_neg_one_pow_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul]

/-- **The alternating `u`-deformed Euler `(s, t)`-number $\mathrm{e}_{s,t,u}^{-1}$.** Defined for
all real parameters `s, t, u` as `∑' n : ℕ, (-1) ^ n * (u ^ C(n, 2) / {n}_{s,t}!)`. -/
noncomputable def deformedEulerInv (s t u : ℝ) : ℝ :=
  ∑' n : ℕ, deformedEulerInvTerm s t u n

/-- Definitional formula for `deformedEulerInv`. -/
theorem deformedEulerInv_def (s t u : ℝ) :
    deformedEulerInv s t u = ∑' n : ℕ, deformedEulerInvTerm s t u n := rfl

/-- Termwise complex-cast bridge identifying `deformedEulerTerm s t u n` with
`deformedExpTerm (s : ℂ) (t : ℂ) 1 (u : ℂ) n`. -/
@[norm_cast]
theorem ofReal_deformedEulerTerm (s t u : ℝ) (n : ℕ) :
    ((deformedEulerTerm s t u n : ℝ) : ℂ) = deformedExpTerm (s : ℂ) (t : ℂ) 1 (u : ℂ) n := by
  have hcast : ((genFibFactorial s t n : ℝ) : ℂ) = genFibFactorial (s : ℂ) (t : ℂ) n :=
    map_genFibFactorial Complex.ofRealHom s t n
  rw [deformedEulerTerm_def, deformedExpTerm_def, ← hcast, one_pow]
  push_cast; ring

/-- Termwise complex-cast bridge identifying `deformedEulerInvTerm s t u n` with
`deformedExpTerm (s : ℂ) (t : ℂ) (-1) (u : ℂ) n`. -/
@[norm_cast]
theorem ofReal_deformedEulerInvTerm (s t u : ℝ) (n : ℕ) :
    ((deformedEulerInvTerm s t u n : ℝ) : ℂ) =
      deformedExpTerm (s : ℂ) (t : ℂ) (-1) (u : ℂ) n := by
  have hcast : ((genFibFactorial s t n : ℝ) : ℂ) = genFibFactorial (s : ℂ) (t : ℂ) n :=
    map_genFibFactorial Complex.ofRealHom s t n
  rw [deformedEulerInvTerm_def, deformedExpTerm_def, ← hcast]
  push_cast; ring

/-- **Unconditional complex-cast bridge for `deformedEuler`:**
`((deformedEuler s t u : ℝ) : ℂ) = deformedExp (s : ℂ) (t : ℂ) 1 (u : ℂ)`. -/
@[norm_cast]
theorem ofReal_deformedEuler (s t u : ℝ) :
    ((deformedEuler s t u : ℝ) : ℂ) = deformedExp (s : ℂ) (t : ℂ) 1 (u : ℂ) := by
  rw [deformedEuler_def, deformedExp_def, Complex.ofReal_tsum]
  exact tsum_congr (ofReal_deformedEulerTerm s t u)

/-- **Unconditional complex-cast bridge for `eulerST`:**
`((eulerST s t : ℝ) : ℂ) = expST (s : ℂ) (t : ℂ) 1`. -/
@[norm_cast]
theorem ofReal_eulerST (s t : ℝ) :
    ((eulerST s t : ℝ) : ℂ) = expST (s : ℂ) (t : ℂ) 1 := by
  rw [eulerST_def, expST_def, ofReal_deformedEuler, Complex.ofReal_one]

/-- **Unconditional complex-cast bridge for `deformedEulerInv`:**
`((deformedEulerInv s t u : ℝ) : ℂ) = deformedExp (s : ℂ) (t : ℂ) (-1) (u : ℂ)`. -/
@[norm_cast]
theorem ofReal_deformedEulerInv (s t u : ℝ) :
    ((deformedEulerInv s t u : ℝ) : ℂ) = deformedExp (s : ℂ) (t : ℂ) (-1) (u : ℂ) := by
  rw [deformedEulerInv_def, deformedExp_def, Complex.ofReal_tsum]
  exact tsum_congr (ofReal_deformedEulerInvTerm s t u)

/-- Evaluation at `u = 0`: $\mathrm{e}_{s,t,0} = 2$. -/
@[simp, grind =]
theorem deformedEuler_zero_right (s t : ℝ) : deformedEuler s t 0 = 2 := by
  apply Complex.ofReal_injective
  rw [ofReal_deformedEuler, Complex.ofReal_zero, deformedExp_zero_right]
  norm_num

/-- Evaluation at `u = 0`: $\mathrm{e}_{s,t,0}^{-1} = 0$. -/
@[simp, grind =]
theorem deformedEulerInv_zero_right (s t : ℝ) : deformedEulerInv s t 0 = 0 := by
  apply Complex.ofReal_injective
  rw [ofReal_deformedEulerInv, Complex.ofReal_zero, deformedExp_zero_right]
  norm_num

/-- Norm of `deformedEulerTerm s t u n` when `0 ≤ s ^ 2 + 4 * t`. -/
theorem abs_deformedEulerTerm_of_disc_nonneg {s t : ℝ} (hΔ : 0 ≤ s ^ 2 + 4 * t) (u : ℝ) (n : ℕ) :
    |deformedEulerTerm s t u n| = |u| ^ (n.choose 2) / genFibFactorial |s| t n := by
  rw [deformedEulerTerm_def, abs_div, abs_pow, abs_genFibFactorial_eq hΔ n]

end DeformedEulerDefs

/-! ### Classical specializations: `(2, -1)`, Fibonacci, Pell, Jacobsthal, and Mersenne -/

section ClassicalSpecializations

/-- Classical deformed Euler number $\mathrm{e}_u = \mathrm{e}_{2,-1,u}$. -/
noncomputable def eulerDeformed (u : ℝ) : ℝ := deformedEuler 2 (-1) u

/-- Definitional formula for `eulerDeformed`. -/
theorem eulerDeformed_def (u : ℝ) : eulerDeformed u = deformedEuler 2 (-1) u := rfl

/-- Explicit factorial series $\mathrm{e}_u = \sum_{n=0}^{\infty} u^{\binom{n}{2}} / n!$. -/
theorem eulerDeformed_eq_tsum (u : ℝ) :
    eulerDeformed u = ∑' n : ℕ, u ^ (n.choose 2) / (Nat.factorial n : ℝ) := by
  simp [eulerDeformed_def, deformedEuler_def, deformedEulerTerm_def]

/-- At `(s, t) = (2, -1)`, the unweighted deformed Euler number equals Euler's number
$\mathrm{e}_{2,-1} = \exp(1)$. -/
@[simp]
theorem eulerST_two_neg_one : eulerST 2 (-1) = Real.exp 1 := by
  apply Complex.ofReal_injective
  rw [ofReal_eulerST, Complex.ofReal_ofNat, Complex.ofReal_neg, Complex.ofReal_one,
    (deformedExp_two_neg_one_specializations 1 1).2.1, Complex.ofReal_exp, Complex.ofReal_one]

/-- Deformed Fibonacci-Euler number $\mathrm{e}_{F,u} = \mathrm{e}_{1,1,u}$. -/
noncomputable def eulerFibDeformed (u : ℝ) : ℝ := deformedEuler 1 1 u

/-- Definitional formula for `eulerFibDeformed`. -/
theorem eulerFibDeformed_def (u : ℝ) : eulerFibDeformed u = deformedEuler 1 1 u := rfl

/-- Unweighted Fibonacci-Euler constant $\mathrm{e}_F = \mathrm{e}_{1,1}$. -/
noncomputable def eulerFib : ℝ := eulerST 1 1

/-- Definitional formula for `eulerFib`. -/
theorem eulerFib_def : eulerFib = eulerST 1 1 := rfl

/-- Fibotorial product series for $\mathrm{e}_{F,u}$ in terms of `Nat.fib`. -/
theorem eulerFibDeformed_eq_tsum (u : ℝ) :
    eulerFibDeformed u =
      ∑' n : ℕ, u ^ (n.choose 2) / (∏ k ∈ Finset.Icc 1 n, (Nat.fib k : ℝ)) := by
  rw [eulerFibDeformed_def, deformedEuler_def]
  refine tsum_congr fun n ↦ ?_
  rw [deformedEulerTerm_def, genFibFactorial_one_one_eq_prod_fib]

/-- Deformed Pell-Euler number $\mathrm{e}_{P,u} = \mathrm{e}_{2,1,u}$. -/
noncomputable def eulerPellDeformed (u : ℝ) : ℝ := deformedEuler 2 1 u

/-- Definitional formula for `eulerPellDeformed`. -/
theorem eulerPellDeformed_def (u : ℝ) : eulerPellDeformed u = deformedEuler 2 1 u := rfl

/-- Unweighted Pell-Euler constant $\mathrm{e}_P = \mathrm{e}_{2,1}$. -/
noncomputable def eulerPell : ℝ := eulerST 2 1

/-- Definitional formula for `eulerPell`. -/
theorem eulerPell_def : eulerPell = eulerST 2 1 := rfl

/-- Pell-factorial product series for $\mathrm{e}_{P,u}$ in terms of `Nat.pell`. -/
theorem eulerPellDeformed_eq_tsum (u : ℝ) :
    eulerPellDeformed u =
      ∑' n : ℕ, u ^ (n.choose 2) / (∏ k ∈ Finset.Icc 1 n, (Nat.pell k : ℝ)) := by
  rw [eulerPellDeformed_def, deformedEuler_def]
  refine tsum_congr fun n ↦ ?_
  rw [deformedEulerTerm_def, genFibFactorial_eq_prod]
  congr 1
  exact Finset.prod_congr rfl fun k _ ↦ genFib_two_one_eq_pell k

/-- Deformed Jacobsthal-Euler number $\mathrm{e}_{J,u} = \mathrm{e}_{1,2,u}$. -/
noncomputable def eulerJacobsthalDeformed (u : ℝ) : ℝ := deformedEuler 1 2 u

/-- Definitional formula for `eulerJacobsthalDeformed`. -/
theorem eulerJacobsthalDeformed_def (u : ℝ) : eulerJacobsthalDeformed u = deformedEuler 1 2 u := rfl

/-- Unweighted Jacobsthal-Euler constant $\mathrm{e}_J = \mathrm{e}_{1,2}$. -/
noncomputable def eulerJacobsthal : ℝ := eulerST 1 2

/-- Definitional formula for `eulerJacobsthal`. -/
theorem eulerJacobsthal_def : eulerJacobsthal = eulerST 1 2 := rfl

/-- Jacobsthal-factorial product series for $\mathrm{e}_{J,u}$ in terms of `Nat.jacobsthal`. -/
theorem eulerJacobsthalDeformed_eq_tsum (u : ℝ) :
    eulerJacobsthalDeformed u =
      ∑' n : ℕ, u ^ (n.choose 2) / (∏ k ∈ Finset.Icc 1 n, (Nat.jacobsthal k : ℝ)) := by
  rw [eulerJacobsthalDeformed_def, deformedEuler_def]
  refine tsum_congr fun n ↦ ?_
  rw [deformedEulerTerm_def, genFibFactorial_eq_prod]
  congr 1
  exact Finset.prod_congr rfl fun k _ ↦ genFib_one_two_eq_jacobsthal k

/-- Deformed Mersenne-Euler number $\mathrm{e}_{M,u} = \mathrm{e}_{3,-2,u}$. -/
noncomputable def eulerMersenneDeformed (u : ℝ) : ℝ := deformedEuler 3 (-2) u

/-- Definitional formula for `eulerMersenneDeformed`. -/
theorem eulerMersenneDeformed_def (u : ℝ) : eulerMersenneDeformed u = deformedEuler 3 (-2) u := rfl

/-- Unweighted Mersenne-Euler constant $\mathrm{e}_M = \mathrm{e}_{3,-2}$. -/
noncomputable def eulerMersenne : ℝ := eulerST 3 (-2)

/-- Definitional formula for `eulerMersenne`. -/
theorem eulerMersenne_def : eulerMersenne = eulerST 3 (-2) := rfl

/-- Mersenne-factorial product series for $\mathrm{e}_{M,u}$ in terms of `mersenne`. -/
theorem eulerMersenneDeformed_eq_tsum (u : ℝ) :
    eulerMersenneDeformed u =
      ∑' n : ℕ, u ^ (n.choose 2) / (∏ k ∈ Finset.Icc 1 n, (mersenne k : ℝ)) := by
  rw [eulerMersenneDeformed_def, deformedEuler_def]
  refine tsum_congr fun n ↦ ?_
  rw [deformedEulerTerm_def, genFibFactorial_eq_prod]
  congr 1
  exact Finset.prod_congr rfl fun k _ ↦ genFib_three_neg_two_eq_mersenne k

end ClassicalSpecializations

/-! ### Parameter regimes $E_{11}^*, E_{12}^*, E_{21}^*, E_{22}^*$ and summability -/

section ParameterRegimesE

/-- Parameter set $E_{11}^*$: pairs `(q, u) ∈ E_1` with `(t, s) ∈ [-1, ∞) × (1 - t, ∞)` or
`(t, s) ∈ (-∞, -1) × [2√(-t), ∞)`. -/
def paramSetE11Star (s t : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ convRegimeE1 s t | (-1 ≤ t ∧ 1 - t < s) ∨ (t < -1 ∧ 2 * Real.sqrt (-t) ≤ s)}

/-- Parameter set $E_{12}^*$: pairs `(q, u) ∈ E_1` with `(t, s) ∈ (-∞, -1) × (t - 1, -2√(-t)]`. -/
def paramSetE12Star (s t : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ convRegimeE1 s t | t < -1 ∧ t - 1 < s ∧ s ≤ -2 * Real.sqrt (-t)}

/-- Parameter set $E_{21}^*$: pairs `(q, u) ∈ E_2` with `(t, s) ∈ (-∞, -1) × [2√(-t), 1 - t)`. -/
def paramSetE21Star (s t : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ convRegimeE2 s t | t < -1 ∧ 2 * Real.sqrt (-t) ≤ s ∧ s < 1 - t}

/-- Parameter set $E_{22}^*$: pairs `(q, u) ∈ E_2` with `(t, s) ∈ [-1, ∞) × (-∞, t - 1)` or
`(t, s) ∈ (-∞, -1) × (-∞, -2√(-t)]`. -/
def paramSetE22Star (s t : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ convRegimeE2 s t | (-1 ≤ t ∧ s < t - 1) ∨ (t < -1 ∧ s ≤ -2 * Real.sqrt (-t))}

@[simp, grind =]
theorem mem_paramSetE11Star_iff (s t : ℝ) (p : ℝ × ℝ) :
    p ∈ paramSetE11Star s t ↔
      p ∈ convRegimeE1 s t ∧ ((-1 ≤ t ∧ 1 - t < s) ∨ (t < -1 ∧ 2 * Real.sqrt (-t) ≤ s)) := Iff.rfl

@[simp, grind =]
theorem mem_paramSetE12Star_iff (s t : ℝ) (p : ℝ × ℝ) :
    p ∈ paramSetE12Star s t ↔
      p ∈ convRegimeE1 s t ∧ t < -1 ∧ t - 1 < s ∧ s ≤ -2 * Real.sqrt (-t) := Iff.rfl

@[simp, grind =]
theorem mem_paramSetE21Star_iff (s t : ℝ) (p : ℝ × ℝ) :
    p ∈ paramSetE21Star s t ↔
      p ∈ convRegimeE2 s t ∧ t < -1 ∧ 2 * Real.sqrt (-t) ≤ s ∧ s < 1 - t := Iff.rfl

@[simp, grind =]
theorem mem_paramSetE22Star_iff (s t : ℝ) (p : ℝ × ℝ) :
    p ∈ paramSetE22Star s t ↔
      p ∈ convRegimeE2 s t ∧ ((-1 ≤ t ∧ s < t - 1) ∨ (t < -1 ∧ s ≤ -2 * Real.sqrt (-t))) := Iff.rfl

private lemma one_lt_phiST_of_e11_cond {s t : ℝ}
    (h : (-1 ≤ t ∧ 1 - t < s) ∨ (t < -1 ∧ 2 * Real.sqrt (-t) ≤ s)) :
    1 < phiST s t := by
  rw [phiST_def]
  rcases h with ⟨_, hst⟩ | ⟨ht, hs⟩
  · have hsq : (2 - s) ^ 2 < s ^ 2 + 4 * t := by nlinarith
    have hlt : |2 - s| < Real.sqrt (s ^ 2 + 4 * t) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    linarith [le_abs_self (2 - s)]
  · have hr1 : 1 < Real.sqrt (-t) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    linarith [Real.sqrt_nonneg (s ^ 2 + 4 * t)]

/-- Every point of `paramSetE11Star s t` satisfies `1 < phiST s t` and `1 < |phiST s t|`. -/
theorem one_lt_abs_phiST_of_mem_paramSetE11Star {s t : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ paramSetE11Star s t) : 1 < phiST s t ∧ 1 < |phiST s t| := by
  have h1 : 1 < phiST s t := one_lt_phiST_of_e11_cond hp.2
  exact ⟨h1, lt_of_lt_of_le h1 (le_abs_self _)⟩

/-- Every point of `paramSetE22Star s t` satisfies `1 < |phiPrimeST s t|`. -/
theorem one_lt_abs_phiPrimeST_of_mem_paramSetE22Star {s t : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ paramSetE22Star s t) : 1 < |phiPrimeST s t| := by
  have hcond : (-1 ≤ t ∧ 1 - t < -s) ∨ (t < -1 ∧ 2 * Real.sqrt (-t) ≤ -s) := by
    rcases hp.2 with ⟨ht, hs⟩ | ⟨ht, hs⟩
    · exact Or.inl ⟨ht, by linarith⟩
    · exact Or.inr ⟨ht, by linarith⟩
  have h1 : 1 < phiST (-s) t := one_lt_phiST_of_e11_cond hcond
  rw [phiST_neg_left] at h1
  rw [← abs_neg]
  exact lt_of_lt_of_le h1 (le_abs_self _)

/-- Concrete Fibonacci witness `(qRatio 1 1, 1) ∈ paramSetE11Star 1 1` with `1 < |phiST 1 1|`. -/
theorem mem_paramSetE11Star_one_one :
    (qRatio 1 1, (1 : ℝ)) ∈ paramSetE11Star 1 1 ∧ 1 < |phiST 1 1| := by
  have hq : 0 < |qRatio 1 1| ∧ |qRatio 1 1| < 1 :=
    (abs_qRatio_pos_and_lt_one_iff (by norm_num) (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  have hφ : 1 < |phiST 1 1| :=
    lt_of_lt_of_le (one_lt_phiST_of_e11_cond (Or.inl ⟨by norm_num, by norm_num⟩)) (le_abs_self _)
  exact ⟨⟨⟨rfl, hq.1, hq.2, by norm_num, hφ⟩, Or.inl ⟨by norm_num, by norm_num⟩⟩, hφ⟩

/-- Concrete witness `(qRatio (-1) 1, 1) ∈ paramSetE22Star (-1) 1` with
`1 < |phiPrimeST (-1) 1|`. -/
theorem mem_paramSetE22Star_neg_one_one :
    (qRatio (-1) 1, (1 : ℝ)) ∈ paramSetE22Star (-1) 1 ∧ 1 < |phiPrimeST (-1) 1| := by
  have hq : 1 < |qRatio (-1) 1| :=
    (one_lt_abs_qRatio_iff (by norm_num) (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  have h1 : 1 < phiST 1 1 := one_lt_phiST_of_e11_cond (Or.inl ⟨by norm_num, by norm_num⟩)
  have hφ' : 1 < |phiPrimeST (-1) 1| := by
    have hneg := phiST_neg_left (-1) 1
    rw [neg_neg] at hneg
    have hgt : 1 < -phiPrimeST (-1) 1 := by linarith
    rw [← abs_neg]
    exact lt_of_lt_of_le hgt (le_abs_self _)
  exact ⟨⟨⟨rfl, hq, by norm_num, hφ'⟩, Or.inl ⟨by norm_num, by norm_num⟩⟩, hφ'⟩

/-- **Emptiness of literal `paramSetE12Star`:** for all `s, t : ℝ`, `paramSetE12Star s t = ∅`
because `t < -1` and `s ≤ -2 * √(-t)` force `s < 0`, contradicting `convRegimeE1 s t` (`0 < s`). -/
theorem paramSetE12Star_eq_empty (s t : ℝ) : paramSetE12Star s t = ∅ := by
  ext p
  simp only [mem_paramSetE12Star_iff, mem_convRegimeE1_iff, mem_empty_iff_false, iff_false]
  rintro ⟨⟨hp1, hq0, hq1, _, _⟩, ht, _, hs_le⟩
  rw [hp1] at hq0 hq1
  have hr_pos : 0 < Real.sqrt (-t) := Real.sqrt_pos.mpr (by linarith)
  have hs_neg : s < 0 := by linarith
  have hs_pos : 0 < s := ((abs_qRatio_pos_and_lt_one_iff hs_neg.ne (by linarith)).mp ⟨hq0, hq1⟩).1
  linarith

/-- **Emptiness of literal `paramSetE21Star`:** for all `s, t : ℝ`, `paramSetE21Star s t = ∅`
because `t < -1` and `2 * √(-t) ≤ s` force `0 < s`, contradicting `convRegimeE2 s t` (`s < 0`). -/
theorem paramSetE21Star_eq_empty (s t : ℝ) : paramSetE21Star s t = ∅ := by
  ext p
  simp only [mem_paramSetE21Star_iff, mem_convRegimeE2_iff, mem_empty_iff_false, iff_false]
  rintro ⟨⟨hp1, hq1, _, _⟩, ht, hs_ge, _⟩
  rw [hp1] at hq1
  have hr_pos : 0 < Real.sqrt (-t) := Real.sqrt_pos.mpr (by linarith)
  have hs_pos : 0 < s := by linarith
  have hs_neg : s < 0 := ((one_lt_abs_qRatio_iff hs_pos.ne' (by linarith)).mp hq1).1
  linarith

private lemma one_lt_abs_phiST_of_swapped_e12 {s t : ℝ} (ht : t < -1) (hst : t - 1 < s)
    (hs : s < -2 * Real.sqrt (-t)) :
    0 < s ^ 2 + 4 * t ∧ 1 < |phiST s t| ∧ |phiST s t| < |phiPrimeST s t| := by
  have hr1 : 1 < Real.sqrt (-t) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hr_sq : Real.sqrt (-t) ^ 2 = -t := Real.sq_sqrt (by linarith)
  have hΔ : 0 < s ^ 2 + 4 * t := by
    have hlt : (2 * Real.sqrt (-t)) ^ 2 < (-s) ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_pos (by positivity), abs_of_pos (by linarith)]; linarith)
    nlinarith
  have hsqrt_lt : Real.sqrt (s ^ 2 + 4 * t) < -s - 2 := by
    have hpos : 0 < -s - 2 := by linarith
    rw [← Real.sqrt_sq hpos.le]
    exact Real.sqrt_lt_sqrt hΔ.le (by nlinarith)
  have hφ_neg : phiST s t < -1 := by rw [phiST_def]; linarith
  have hφ_gt1 : 1 < |phiST s t| := by
    rw [abs_of_neg (by linarith : phiST s t < 0)]; linarith
  have hsqrt_pos : 0 < Real.sqrt (s ^ 2 + 4 * t) := Real.sqrt_pos.mpr hΔ
  have hφ'_neg : phiPrimeST s t < 0 := by rw [phiPrimeST_def]; linarith
  have hlt_prime : |phiST s t| < |phiPrimeST s t| := by
    rw [abs_of_neg (by linarith : phiST s t < 0), abs_of_neg hφ'_neg, phiST_def, phiPrimeST_def]
    linarith
  exact ⟨hΔ, hφ_gt1, hlt_prime⟩

/-- **Swapped $E_{12}^*$ regime (`convRegimeE2` in place of `convRegimeE1`):** whenever `t < -1`
and `t - 1 < s < -2 * √(-t)` (witnessed by `t = -4, s = -9 / 2`), `(qRatio s t, 1)` belongs to
`convRegimeE2 s t` with `1 < |phiST s t| < |phiPrimeST s t|`. -/
theorem nonempty_swapped_paramSetE12Star :
    (∀ s t : ℝ, t < -1 → t - 1 < s → s < -2 * Real.sqrt (-t) →
      (qRatio s t, (1 : ℝ)) ∈ convRegimeE2 s t ∧ 1 < |phiST s t| ∧ 1 < |phiPrimeST s t|) ∧
    ((-4 : ℝ) < -1 ∧ (-4 : ℝ) - 1 < -9 / 2 ∧ (-9 / 2 : ℝ) < -2 * Real.sqrt (-(-4 : ℝ))) := by
  refine ⟨fun s t ht hst hs ↦ ?_, ?_⟩
  · rcases one_lt_abs_phiST_of_swapped_e12 ht hst hs with ⟨hΔ, hφ, hlt⟩
    have hr_pos : 0 < Real.sqrt (-t) := Real.sqrt_pos.mpr (by linarith)
    have hs_neg : s < 0 := by linarith
    have hq1 : 1 < |qRatio s t| :=
      (one_lt_abs_qRatio_iff hs_neg.ne (by linarith)).mpr ⟨hs_neg, hΔ⟩
    exact ⟨⟨rfl, hq1, by norm_num, lt_trans hφ hlt⟩, hφ, lt_trans hφ hlt⟩
  · rw [show -(-4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num

/-- **Swapped $E_{21}^*$ regime (`convRegimeE1` in place of `convRegimeE2`):** whenever `t < -1`
and `2 * √(-t) < s < 1 - t` (witnessed by `t = -4, s = 9 / 2`), `(qRatio s t, 1)` belongs to
`convRegimeE1 s t` with `1 < |phiPrimeST s t| < |phiST s t|`. -/
theorem nonempty_swapped_paramSetE21Star :
    (∀ s t : ℝ, t < -1 → 2 * Real.sqrt (-t) < s → s < 1 - t →
      (qRatio s t, (1 : ℝ)) ∈ convRegimeE1 s t ∧ 1 < |phiPrimeST s t| ∧ 1 < |phiST s t|) ∧
    ((-4 : ℝ) < -1 ∧ 2 * Real.sqrt (-(-4 : ℝ)) < (9 / 2 : ℝ) ∧ (9 / 2 : ℝ) < 1 - (-4 : ℝ)) := by
  refine ⟨fun s t ht hs hst ↦ ?_, ?_⟩
  · rcases one_lt_abs_phiST_of_swapped_e12 ht (s := -s) (by linarith) (by linarith) with
      ⟨hΔ_neg, hφ_neg, hlt_neg⟩
    rw [neg_sq] at hΔ_neg
    rw [phiST_neg_left, abs_neg] at hφ_neg hlt_neg
    rw [phiPrimeST_neg_left, abs_neg] at hlt_neg
    have hr_pos : 0 < Real.sqrt (-t) := Real.sqrt_pos.mpr (by linarith)
    have hs_pos : 0 < s := by linarith
    rcases (abs_qRatio_pos_and_lt_one_iff hs_pos.ne' (by linarith)).mpr ⟨hs_pos, hΔ_neg⟩ with
      ⟨hq0, hq1⟩
    exact ⟨⟨rfl, hq0, hq1, by norm_num, lt_trans hφ_neg hlt_neg⟩, hφ_neg, lt_trans hφ_neg hlt_neg⟩
  · rw [show -(-4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num

/-- **Hyperbolic absolute summability of `deformedEulerTerm` and `deformedEulerInvTerm`:** whenever
`s ≠ 0`, `t ≠ 0`, `0 < s ^ 2 + 4 * t`, and `|u| < max |phiST s t| |phiPrimeST s t|`, both series
converge absolutely. -/
theorem summable_abs_deformedEulerTerm_of_lt_max {s t u : ℝ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hΔ : 0 < s ^ 2 + 4 * t) (hu : |u| < max |phiST s t| |phiPrimeST s t|) :
    Summable (fun n : ℕ ↦ |deformedEulerTerm s t u n|) ∧
      Summable (fun n : ℕ ↦ |deformedEulerInvTerm s t u n|) := by
  have hu_c : ‖(u : ℂ)‖ < max |phiST s t| |phiPrimeST s t| := by
    rwa [Complex.norm_real, Real.norm_eq_abs]
  have hsum := summable_norm_deformedExpTerm_of_lt_max hs ht hΔ 1 hu_c
  have heq : (fun n : ℕ ↦ |deformedEulerTerm s t u n|) =
      fun n : ℕ ↦ ‖deformedExpTerm (s : ℂ) (t : ℂ) 1 (u : ℂ) n‖ := by
    ext n; rw [← ofReal_deformedEulerTerm, Complex.norm_real, Real.norm_eq_abs]
  rw [← heq] at hsum
  exact ⟨hsum, by simp_rw [abs_deformedEulerInvTerm]; exact hsum⟩

/-- Absolute summability on `convRegimeE1 s t` (and hence on `paramSetE11Star s t`). -/
theorem summable_abs_deformedEulerTerm_of_mem_convRegimeE1 {s t u : ℝ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hu : (qRatio s t, u) ∈ convRegimeE1 s t) :
    Summable (fun n : ℕ ↦ |deformedEulerTerm s t u n|) ∧
      Summable (fun n : ℕ ↦ |deformedEulerInvTerm s t u n|) := by
  rcases (mem_convRegimeE1_iff s t (qRatio s t, u)).mp hu with ⟨_, hq0, hq1, hu0, huφ⟩
  have hΔ : 0 < s ^ 2 + 4 * t := ((abs_qRatio_pos_and_lt_one_iff hs ht).mp ⟨hq0, hq1⟩).2
  exact summable_abs_deformedEulerTerm_of_lt_max hs ht hΔ
    (by rw [abs_of_pos hu0]; exact lt_of_lt_of_le huφ (le_max_left _ _))

/-- Absolute summability on `convRegimeE2 s t` (and hence on `paramSetE22Star s t`). -/
theorem summable_abs_deformedEulerTerm_of_mem_convRegimeE2 {s t u : ℝ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hu : (qRatio s t, u) ∈ convRegimeE2 s t) :
    Summable (fun n : ℕ ↦ |deformedEulerTerm s t u n|) ∧
      Summable (fun n : ℕ ↦ |deformedEulerInvTerm s t u n|) := by
  rcases (mem_convRegimeE2_iff s t (qRatio s t, u)).mp hu with ⟨_, hq1, hu0, huφ'⟩
  have hΔ : 0 < s ^ 2 + 4 * t := ((one_lt_abs_qRatio_iff hs ht).mp hq1).2
  exact summable_abs_deformedEulerTerm_of_lt_max hs ht hΔ
    (by rw [abs_of_pos hu0]; exact lt_of_lt_of_le huφ' (le_max_right _ _))

/-- Absolute summability on `paramSetE11Star s t` for both `u` and `1`. -/
theorem summable_abs_deformedEulerTerm_of_mem_paramSetE11Star {s t u : ℝ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hu : (qRatio s t, u) ∈ paramSetE11Star s t) :
    Summable (fun n : ℕ ↦ |deformedEulerTerm s t u n|) ∧
      Summable (fun n : ℕ ↦ |deformedEulerInvTerm s t u n|) ∧
      Summable (fun n : ℕ ↦ |deformedEulerTerm s t 1 n|) := by
  rcases summable_abs_deformedEulerTerm_of_mem_convRegimeE1 hs ht hu.1 with ⟨h1, h2⟩
  rcases (mem_convRegimeE1_iff s t (qRatio s t, u)).mp hu.1 with ⟨_, hq0, hq1, _, _⟩
  have hφ1 := (one_lt_abs_phiST_of_mem_paramSetE11Star hu).2
  have h1_mem : (qRatio s t, (1 : ℝ)) ∈ convRegimeE1 s t :=
    ⟨rfl, hq0, hq1, zero_lt_one, hφ1⟩
  exact ⟨h1, h2, (summable_abs_deformedEulerTerm_of_mem_convRegimeE1 hs ht h1_mem).1⟩

/-- Absolute summability on `paramSetE22Star s t` for both `u` and `1`. -/
theorem summable_abs_deformedEulerTerm_of_mem_paramSetE22Star {s t u : ℝ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hu : (qRatio s t, u) ∈ paramSetE22Star s t) :
    Summable (fun n : ℕ ↦ |deformedEulerTerm s t u n|) ∧
      Summable (fun n : ℕ ↦ |deformedEulerInvTerm s t u n|) ∧
      Summable (fun n : ℕ ↦ |deformedEulerTerm s t 1 n|) := by
  rcases summable_abs_deformedEulerTerm_of_mem_convRegimeE2 hs ht hu.1 with ⟨h1, h2⟩
  rcases (mem_convRegimeE2_iff s t (qRatio s t, u)).mp hu.1 with ⟨_, hq1, _, _⟩
  have hφ'1 := one_lt_abs_phiPrimeST_of_mem_paramSetE22Star hu
  have h1_mem : (qRatio s t, (1 : ℝ)) ∈ convRegimeE2 s t :=
    ⟨rfl, hq1, zero_lt_one, hφ'1⟩
  exact ⟨h1, h2, (summable_abs_deformedEulerTerm_of_mem_convRegimeE2 hs ht h1_mem).1⟩

/-- **Parabolic absolute summability of `deformedEulerTerm` and `deformedEulerInvTerm`:** whenever
`s ≠ 0`, `t < 0`, `s ^ 2 + 4 * t = 0`, and `|u| ≤ √(-t)`, both series converge absolutely. -/
theorem summable_abs_deformedEulerTerm_parabolic {s t u : ℝ} (hs : s ≠ 0) (ht : t < 0)
    (hΔ : s ^ 2 + 4 * t = 0) (hu : |u| ≤ Real.sqrt (-t)) :
    Summable (fun n : ℕ ↦ |deformedEulerTerm s t u n|) ∧
      Summable (fun n : ℕ ↦ |deformedEulerInvTerm s t u n|) := by
  have hr_nn : 0 ≤ Real.sqrt (-t) := Real.sqrt_nonneg (-t)
  have hr_sq : Real.sqrt (-t) ^ 2 = -t := Real.sq_sqrt (neg_nonneg.mpr ht.le)
  have hs2 : |s / 2| = Real.sqrt (-t) := by
    have hsq : (s / 2) ^ 2 = Real.sqrt (-t) ^ 2 := by linarith
    have habs := congr_arg Real.sqrt hsq
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hr_nn] at habs
  have hu_c : ‖(u : ℂ)‖ ≤ |s / 2| := by
    rw [Complex.norm_real, Real.norm_eq_abs, hs2]; exact hu
  have hsum := (summable_norm_and_differentiable_deformedExp_parabolic hs hΔ hu_c).1 1
  have heq : (fun n : ℕ ↦ |deformedEulerTerm s t u n|) =
      fun n : ℕ ↦ ‖deformedExpTerm (s : ℂ) (t : ℂ) 1 (u : ℂ) n‖ := by
    ext n; rw [← ofReal_deformedEulerTerm, Complex.norm_real, Real.norm_eq_abs]
  rw [← heq] at hsum
  exact ⟨hsum, by simp_rw [abs_deformedEulerInvTerm]; exact hsum⟩

end ParameterRegimesE

/-! ### Parameter regimes $D_{ij}^*$ and $\varphi$-deformed Euler numbers -/

section ParameterRegimesD

/-- Parameter set $D_{11}^* = \{(t, s) \in (-\infty, 0) \times (2\sqrt{-t}, \infty)\}$. -/
def paramSetD11Star : Set (ℝ × ℝ) :=
  {p | p.1 < 0 ∧ 2 * Real.sqrt (-p.1) < p.2}

/-- Parameter set $D_{12}^* = \{(t, s) \in (-\infty, 0) \times (-3\sqrt{-2t}/2, -2\sqrt{-t})\}$. -/
def paramSetD12Star : Set (ℝ × ℝ) :=
  {p | p.1 < 0 ∧ -3 * Real.sqrt (-2 * p.1) / 2 < p.2 ∧ p.2 < -2 * Real.sqrt (-p.1)}

/-- Parameter set $D_{21}^* = \{(t, s) \in (-\infty, 0) \times (2\sqrt{-t}, 3\sqrt{-2t}/2)\}$. -/
def paramSetD21Star : Set (ℝ × ℝ) :=
  {p | p.1 < 0 ∧ 2 * Real.sqrt (-p.1) < p.2 ∧ p.2 < 3 * Real.sqrt (-2 * p.1) / 2}

/-- Parameter set $D_{22}^* = \{(t, s) \in (-\infty, 0) \times (-\infty, -2\sqrt{-t})\}$. -/
def paramSetD22Star : Set (ℝ × ℝ) :=
  {p | p.1 < 0 ∧ p.2 < -2 * Real.sqrt (-p.1)}

@[simp, grind =]
theorem mem_paramSetD11Star_iff (p : ℝ × ℝ) :
    p ∈ paramSetD11Star ↔ p.1 < 0 ∧ 2 * Real.sqrt (-p.1) < p.2 := Iff.rfl

@[simp, grind =]
theorem mem_paramSetD12Star_iff (p : ℝ × ℝ) :
    p ∈ paramSetD12Star ↔
      p.1 < 0 ∧ -3 * Real.sqrt (-2 * p.1) / 2 < p.2 ∧ p.2 < -2 * Real.sqrt (-p.1) := Iff.rfl

@[simp, grind =]
theorem mem_paramSetD21Star_iff (p : ℝ × ℝ) :
    p ∈ paramSetD21Star ↔
      p.1 < 0 ∧ 2 * Real.sqrt (-p.1) < p.2 ∧ p.2 < 3 * Real.sqrt (-2 * p.1) / 2 := Iff.rfl

@[simp, grind =]
theorem mem_paramSetD22Star_iff (p : ℝ × ℝ) :
    p ∈ paramSetD22Star ↔ p.1 < 0 ∧ p.2 < -2 * Real.sqrt (-p.1) := Iff.rfl

/-- Concrete inhabitation witnesses for all four boundary parameter sets $D_{11}^*, D_{12}^*,
D_{21}^*, D_{22}^*$. -/
theorem mem_paramSetD_witnesses :
    ((-2 : ℝ), (3 : ℝ)) ∈ paramSetD11Star ∧
      ((-2 : ℝ), (-29 / 10 : ℝ)) ∈ paramSetD12Star ∧
      ((-2 : ℝ), (29 / 10 : ℝ)) ∈ paramSetD21Star ∧
      ((-2 : ℝ), (-3 : ℝ)) ∈ paramSetD22Star := by
  have hsqrt4 : Real.sqrt (-2 * (-2 : ℝ)) = 2 := by
    rw [show -2 * (-2 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h2sqrt2_lt_29 : 2 * Real.sqrt 2 < 29 / 10 := by
    have hsq : (2 * Real.sqrt 2) ^ 2 < (29 / 10 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hlt := (sq_lt_sq.mp hsq)
    rw [abs_of_pos (by positivity), abs_of_pos (by norm_num)] at hlt
    exact hlt
  simp only [mem_paramSetD11Star_iff, mem_paramSetD12Star_iff, mem_paramSetD21Star_iff,
    mem_paramSetD22Star_iff, neg_neg]
  refine ⟨⟨by norm_num, by linarith⟩, ⟨by norm_num, by rw [hsqrt4]; norm_num, by linarith⟩,
    ⟨by norm_num, h2sqrt2_lt_29, by rw [hsqrt4]; norm_num⟩, ⟨by norm_num, by linarith⟩⟩

/-- The $\varphi$-deformed Euler `(s, t)`-number $\mathrm{e}_{s,t,\varphi} =
\mathrm{e}_{s,t,\varphi_{s,t}}$. -/
noncomputable def deformedEulerPhi (s t : ℝ) : ℝ := deformedEuler s t (phiST s t)

/-- Definitional formula for `deformedEulerPhi`. -/
theorem deformedEulerPhi_def (s t : ℝ) : deformedEulerPhi s t = deformedEuler s t (phiST s t) := rfl

/-- The alternating $\varphi$-deformed Euler `(s, t)`-number $\mathrm{e}_{s,t,\varphi_{s,t}}^{-1}$.
-/
noncomputable def deformedEulerPhiInv (s t : ℝ) : ℝ := deformedEulerInv s t (phiST s t)

/-- Definitional formula for `deformedEulerPhiInv`. -/
theorem deformedEulerPhiInv_def (s t : ℝ) :
    deformedEulerPhiInv s t = deformedEulerInv s t (phiST s t) := rfl

/-- The $\varphi'$-deformed Euler `(s, t)`-number $\mathrm{e}_{s,t,\varphi'} =
\mathrm{e}_{s,t,\varphi'_{s,t}}$. -/
noncomputable def deformedEulerPhiPrime (s t : ℝ) : ℝ := deformedEuler s t (phiPrimeST s t)

/-- Definitional formula for `deformedEulerPhiPrime`. -/
theorem deformedEulerPhiPrime_def (s t : ℝ) :
    deformedEulerPhiPrime s t = deformedEuler s t (phiPrimeST s t) := rfl

/-- The alternating $\varphi'$-deformed Euler `(s, t)`-number
$\mathrm{e}_{s,t,\varphi'_{s,t}}^{-1}$. -/
noncomputable def deformedEulerPhiPrimeInv (s t : ℝ) : ℝ := deformedEulerInv s t (phiPrimeST s t)

/-- Definitional formula for `deformedEulerPhiPrimeInv`. -/
theorem deformedEulerPhiPrimeInv_def (s t : ℝ) :
    deformedEulerPhiPrimeInv s t = deformedEulerInv s t (phiPrimeST s t) := rfl

/-- Complex-cast bridges from `deformedEulerPhi`, `deformedEulerPhiInv`, `deformedEulerPhiPrime`,
and `deformedEulerPhiPrimeInv` to `bigExpST` and `bigExpPrimeST`. -/
theorem ofReal_deformedEulerPhi_and_prime (s t : ℝ) :
    ((deformedEulerPhi s t : ℝ) : ℂ) = bigExpST s t 1 ∧
      ((deformedEulerPhiInv s t : ℝ) : ℂ) = bigExpST s t (-1) ∧
      ((deformedEulerPhiPrime s t : ℝ) : ℂ) = bigExpPrimeST s t 1 ∧
      ((deformedEulerPhiPrimeInv s t : ℝ) : ℂ) = bigExpPrimeST s t (-1) :=
  ⟨by rw [deformedEulerPhi_def, bigExpST_def, ofReal_deformedEuler],
   by rw [deformedEulerPhiInv_def, bigExpST_def, ofReal_deformedEulerInv],
   by rw [deformedEulerPhiPrime_def, bigExpPrimeST_def, ofReal_deformedEuler],
   by rw [deformedEulerPhiPrimeInv_def, bigExpPrimeST_def, ofReal_deformedEulerInv]⟩

private lemma summable_abs_deformedEuler_phiST_of_d11 {s t : ℝ} (ht : t < 0)
    (hs : 2 * Real.sqrt (-t) < s) :
    Summable (fun n : ℕ ↦ |deformedEulerTerm s t (phiST s t) n|) ∧
      Summable (fun n : ℕ ↦ |deformedEulerInvTerm s t (phiST s t) n|) := by
  have hr_pos : 0 < Real.sqrt (-t) := Real.sqrt_pos.mpr (neg_pos.mpr ht)
  have hs_pos : 0 < s := by linarith
  have hr_sq : Real.sqrt (-t) ^ 2 = -t := Real.sq_sqrt (neg_nonneg.mpr ht.le)
  have hΔ : 0 < s ^ 2 + 4 * t := by
    have hlt : (2 * Real.sqrt (-t)) ^ 2 < s ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_pos (by positivity), abs_of_pos hs_pos]; exact hs)
    nlinarith
  have hmax : max |phiST s t| |phiPrimeST s t| = phiST s t := by
    rw [← phiST_abs_eq_max s t, abs_of_pos hs_pos]
  have hu : ‖(phiST s t : ℂ)‖ = max |phiST s t| |phiPrimeST s t| := by
    rw [Complex.norm_real, Real.norm_of_nonneg (phiST_pos_of_pos hs_pos).le, hmax]
  have hsqrt_lt_s : Real.sqrt (s ^ 2 + 4 * t) < s := by
    conv_rhs => rw [← Real.sqrt_sq hs_pos.le]
    exact Real.sqrt_lt_sqrt hΔ.le (by linarith)
  have hz : ‖(1 : ℂ)‖ < max |phiST s t| |phiPrimeST s t| / Real.sqrt (s ^ 2 + 4 * t) := by
    rw [norm_one, hmax, one_lt_div (Real.sqrt_pos.mpr hΔ), phiST_def]; linarith
  have hsum := summable_norm_deformedExpTerm_of_eq_max hs_pos.ne' ht.ne hΔ hu hz
  have heq : (fun n : ℕ ↦ |deformedEulerTerm s t (phiST s t) n|) =
      fun n : ℕ ↦ ‖deformedExpTerm (s : ℂ) (t : ℂ) 1 (phiST s t : ℂ) n‖ := by
    ext n; rw [← ofReal_deformedEulerTerm, Complex.norm_real, Real.norm_eq_abs]
  rw [← heq] at hsum
  exact ⟨hsum, by simp_rw [abs_deformedEulerInvTerm]; exact hsum⟩

/-- **Absolute summability of $\mathrm{e}_{s,t,\varphi}$ and $\mathrm{e}_{s,t,\varphi_{s,t}}^{-1}$
on $D_{11}^* \cup D_{12}^*$.** -/
theorem summable_abs_deformedEuler_phiST_of_mem_D11_or_D12 {s t : ℝ}
    (h : (t, s) ∈ paramSetD11Star ∪ paramSetD12Star) :
    Summable (fun n : ℕ ↦ |deformedEulerTerm s t (phiST s t) n|) ∧
      Summable (fun n : ℕ ↦ |deformedEulerInvTerm s t (phiST s t) n|) := by
  rcases h with hd11 | hd12
  · exact summable_abs_deformedEuler_phiST_of_d11 hd11.1 hd11.2
  · rcases hd12 with ⟨ht, _, hs_lt⟩
    have hr_pos : 0 < Real.sqrt (-t) := Real.sqrt_pos.mpr (neg_pos.mpr ht)
    have hs_neg : s < 0 := by linarith
    have hr_sq : Real.sqrt (-t) ^ 2 = -t := Real.sq_sqrt (neg_nonneg.mpr ht.le)
    have hΔ : 0 < s ^ 2 + 4 * t := by
      have hlt : (2 * Real.sqrt (-t)) ^ 2 < (-s) ^ 2 :=
        sq_lt_sq.mpr (by rw [abs_of_pos (by positivity), abs_of_pos (by linarith)]; linarith)
      nlinarith
    have hsqrt_pos : 0 < Real.sqrt (s ^ 2 + 4 * t) := Real.sqrt_pos.mpr hΔ
    have hsqrt_lt_negs : Real.sqrt (s ^ 2 + 4 * t) < -s := by
      conv_rhs => rw [← Real.sqrt_sq (by linarith : 0 ≤ -s)]
      exact Real.sqrt_lt_sqrt hΔ.le (by linarith)
    have hφ_neg : phiST s t < 0 := by rw [phiST_def]; linarith
    have hφ'_neg : phiPrimeST s t < 0 := by rw [phiPrimeST_def]; linarith
    have hlt_max : |phiST s t| < max |phiST s t| |phiPrimeST s t| := by
      refine lt_of_lt_of_le ?_ (le_max_right _ _)
      rw [abs_of_neg hφ_neg, abs_of_neg hφ'_neg, phiST_def, phiPrimeST_def]; linarith
    exact summable_abs_deformedEulerTerm_of_lt_max hs_neg.ne ht.ne hΔ hlt_max

/-- **Absolute summability of $\mathrm{e}_{s,t,\varphi'}$ and
$\mathrm{e}_{s,t,\varphi'_{s,t}}^{-1}$ on $D_{21}^* \cup D_{22}^*$.** -/
theorem summable_abs_deformedEuler_phiPrimeST_of_mem_D21_or_D22 {s t : ℝ}
    (h : (t, s) ∈ paramSetD21Star ∪ paramSetD22Star) :
    Summable (fun n : ℕ ↦ |deformedEulerTerm s t (phiPrimeST s t) n|) ∧
      Summable (fun n : ℕ ↦ |deformedEulerInvTerm s t (phiPrimeST s t) n|) := by
  have hsym : (t, -s) ∈ paramSetD11Star ∪ paramSetD12Star := by
    rcases h with ⟨ht, hs1, hs2⟩ | ⟨ht, hs⟩
    · exact Or.inr ⟨ht, by linarith, by linarith⟩
    · exact Or.inl ⟨ht, by linarith⟩
  have hΔ : 0 ≤ s ^ 2 + 4 * t := by
    rcases h with ⟨ht, hs1, _⟩ | ⟨ht, hs⟩
    · have hr_pos : 0 < Real.sqrt (-t) := Real.sqrt_pos.mpr (neg_pos.mpr ht)
      have hr_sq : Real.sqrt (-t) ^ 2 = -t := Real.sq_sqrt (neg_nonneg.mpr ht.le)
      have hlt : (2 * Real.sqrt (-t)) ^ 2 < s ^ 2 :=
        sq_lt_sq.mpr (by rw [abs_of_pos (by positivity), abs_of_pos (by linarith)]; exact hs1)
      nlinarith
    · have hr_pos : 0 < Real.sqrt (-t) := Real.sqrt_pos.mpr (neg_pos.mpr ht)
      have hr_sq : Real.sqrt (-t) ^ 2 = -t := Real.sq_sqrt (neg_nonneg.mpr ht.le)
      have hlt : (2 * Real.sqrt (-t)) ^ 2 < (-s) ^ 2 :=
        sq_lt_sq.mpr (by rw [abs_of_pos (by positivity), abs_of_pos (by linarith)]; linarith)
      nlinarith
  rcases summable_abs_deformedEuler_phiST_of_mem_D11_or_D12 hsym with ⟨hsum, _⟩
  have heq : (fun n : ℕ ↦ |deformedEulerTerm s t (phiPrimeST s t) n|) =
      fun n : ℕ ↦ |deformedEulerTerm (-s) t (phiST (-s) t) n| := by
    ext n
    rw [abs_deformedEulerTerm_of_disc_nonneg hΔ,
      abs_deformedEulerTerm_of_disc_nonneg (by rwa [neg_sq]), abs_neg, phiST_neg_left, abs_neg]
  rw [← heq] at hsum
  exact ⟨hsum, by simp_rw [abs_deformedEulerInvTerm]; exact hsum⟩

end ParameterRegimesD

end Papers.arxiv_2406_15930
