module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richárd Grünwald, Zsolt Páles, "Comparison
   of Gini means with fixed number of variables", arXiv:2408.07658,
   https://arxiv.org/abs/2408.07658v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_07658.StructuralProperties

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Basic

/-!
# Conjectures on Global Comparison of Gini Means

This module formalizes Section 4 of Richárd Grünwald and Zsolt Páles, *Comparison of Gini means
with fixed number of variables* (`arXiv:2408.07658v1`). The two open problems formulated by the
authors for $n \ge 3$ variables—one characterizing $\Gamma_n(I)$ on bounded subintervals
$I \subseteq (0, \infty)$ with $0 < \inf I < \sup I < \infty$ via endpoint corner tuples
$(a, \dots, a, b)$ and $(a, b, \dots, b)$, and one characterizing $\Gamma_n(I)$ when
$\inf(I \cdot I^{-1}) = 0$ via unconstrained Lagrange critical points—are stated as canonical
`Prop` definitions. In addition, we prove unconditionally, under standard Lean axioms, the
necessary (forward) directions of both conjectures, canonical interval-reduction equivalences,
negation-transpose duality of the bounded endpoint conditions, and unconditional validity of both
conjectured equivalences on the diagonal and coordinatewise dominance regions.

## Main declarations

* `Papers.arxiv_2408_07658.endpointVecLast`, `Papers.arxiv_2408_07658.endpointVecFirst`:
  the $n$-tuples $(a, \dots, a, b)$ and $(a, b, \dots, b)$ associated with endpoints $a, b \in
  \mathbb{R}$.
* `Papers.arxiv_2408_07658.GiniBoundedComparisonConjecture`: the `Prop` statement of the open
  bounded-interval comparison conjecture for $n \ge 3$ and $0 < \inf I < \sup I < \infty$.
* `Papers.arxiv_2408_07658.GiniUnboundedLagrangeConjecture`: the `Prop` statement of the open
  Lagrange-multiplier comparison conjecture for $n \ge 3$ and $\inf(I \cdot I^{-1}) = 0$.
* `Papers.arxiv_2408_07658.add_le_add_of_mem_giniCompSet_of_nontrivial`: unconditional
  second-order asymptotic proof that $((r, s), (p, q)) \in \Gamma_n(I)$ implies $r + s \le p + q$
  on any nontrivial order-connected subinterval $I \subseteq (0, \infty)$ for $n \ge 2$.
* `Papers.arxiv_2408_07658.mem_giniCompSet_imp_bounded_conditions`: unconditional proof of the
  forward (necessity) direction of `GiniBoundedComparisonConjecture` for all $n \ge 2$.
* `Papers.arxiv_2408_07658.one_le_giniMean_of_mem_giniCompSet_of_sInf_mul_inv_eq_zero`,
  `Papers.arxiv_2408_07658.mem_giniCompSet_imp_unbounded_lagrange`: unconditional proof of the
  forward (necessity) direction of `GiniUnboundedLagrangeConjecture` for all $n \ge 1$.
* `Papers.arxiv_2408_07658.giniBoundedComparisonConjecture_iff_Icc_one`,
  `Papers.arxiv_2408_07658.giniUnboundedLagrangeConjecture_iff_Ioi`: canonical reductions of the
  two conjectures to $[1, b]$ ($b > 1$) and $(0, \infty)$, respectively.
* `Papers.arxiv_2408_07658.self_mem_giniCompSet_iff_bounded_conditions`,
  `Papers.arxiv_2408_07658.self_mem_giniCompSet_iff_unbounded_lagrange`: unconditional validity
  of both conjectured characterizations on the diagonal $(r, s) = (p, q)$ (and more generally for
  $r \le p$, $s \le q$).

## Source correspondence

* Section 4, Conjecture 1: `endpointVecLast`, `endpointVecFirst`,
  `GiniBoundedComparisonConjecture`, `giniBoundedComparisonConjecture_def`,
  `giniBoundedComparisonConjecture_iff`, `giniCompSet_eq_of_boundedComparisonConjecture`,
  `mem_giniCompSet_iff_of_boundedComparisonConjecture`, `mem_giniCompSet_imp_bounded_conditions`,
  `giniBoundedComparisonConjecture_iff_Icc_one`, `self_mem_giniCompSet_iff_bounded_conditions`.
* Section 4, Conjecture 2: `GiniUnboundedLagrangeConjecture`,
  `giniUnboundedLagrangeConjecture_def`, `giniUnboundedLagrangeConjecture_iff`,
  `mem_giniCompSet_iff_of_unboundedLagrangeConjecture`, `mem_giniCompSet_imp_unbounded_lagrange`,
  `giniUnboundedLagrangeConjecture_iff_Ioi`, `self_mem_giniCompSet_iff_unbounded_lagrange`.

## Formalization Notes

None.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2408_07658

/-! ### Endpoint corner tuples $(a, \dots, a, b)$ and $(a, b, \dots, b)$ -/

/-- The $n$-tuple $(a, \dots, a, b)$ whose first $n - 1$ coordinates equal $a$ and whose last
coordinate (when $n \ge 1$) equals $b$. -/
def endpointVecLast (n : ℕ) (a b : ℝ) : Fin n → ℝ :=
  fun i ↦ if i.1 + 1 < n then a else b

/-- The $n$-tuple $(a, b, \dots, b)$ whose initial coordinate (when $n \ge 1$) equals $a$ and whose
remaining $n - 1$ coordinates equal $b$. -/
def endpointVecFirst (n : ℕ) (a b : ℝ) : Fin n → ℝ :=
  fun i ↦ if i.1 = 0 then a else b

/-- Definitional unfolding of `endpointVecLast`. -/
theorem endpointVecLast_def (n : ℕ) (a b : ℝ) :
    endpointVecLast n a b = fun i ↦ if i.1 + 1 < n then a else b := by
  rfl

/-- Definitional unfolding of `endpointVecFirst`. -/
theorem endpointVecFirst_def (n : ℕ) (a b : ℝ) :
    endpointVecFirst n a b = fun i ↦ if i.1 = 0 then a else b := by
  rfl

/-- Coordinate evaluation of `endpointVecLast`. -/
@[simp, grind =]
theorem endpointVecLast_apply (n : ℕ) (a b : ℝ) (i : Fin n) :
    endpointVecLast n a b i = if i.1 + 1 < n then a else b := by
  rfl

/-- Coordinate evaluation of `endpointVecFirst`. -/
@[simp, grind =]
theorem endpointVecFirst_apply (n : ℕ) (a b : ℝ) (i : Fin n) :
    endpointVecFirst n a b i = if i.1 = 0 then a else b := by
  rfl

/-- On coordinates strictly preceding the last index, `endpointVecLast n a b` evaluates to $a$. -/
theorem endpointVecLast_of_lt {n : ℕ} (a b : ℝ) {i : Fin n} (hi : i.1 + 1 < n) :
    endpointVecLast n a b i = a := by
  rw [endpointVecLast_apply, ite_eq_left hi]

/-- At the final coordinate $n - 1$ (for $1 \le n$), `endpointVecLast n a b` evaluates to $b$. -/
theorem endpointVecLast_last {n : ℕ} (hn : 1 ≤ n) (a b : ℝ) :
    endpointVecLast n a b ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = b := by
  have hnot : ¬ (n - 1 + 1 < n) := by omega
  rw [endpointVecLast_apply, ite_eq_right hnot]

/-- At coordinate $0$ (for $1 \le n$), `endpointVecFirst n a b` evaluates to $a$. -/
theorem endpointVecFirst_zero {n : ℕ} (hn : 1 ≤ n) (a b : ℝ) :
    endpointVecFirst n a b ⟨0, hn⟩ = a := by
  simp

/-- At any nonzero coordinate, `endpointVecFirst n a b` evaluates to $b$. -/
theorem endpointVecFirst_of_ne_zero {n : ℕ} (a b : ℝ) {i : Fin n} (hi : i.1 ≠ 0) :
    endpointVecFirst n a b i = b := by
  rw [endpointVecFirst_apply, ite_eq_right hi]

/-- When both endpoints coincide, `endpointVecLast n a a` is the constant tuple $(a, \dots, a)$. -/
@[simp, grind =]
theorem endpointVecLast_same (n : ℕ) (a : ℝ) :
    endpointVecLast n a a = fun _ ↦ a := by
  ext i
  simp

/-- When both endpoints coincide, `endpointVecFirst n a a` is the constant tuple $(a, \dots, a)$. -/
@[simp, grind =]
theorem endpointVecFirst_same (n : ℕ) (a : ℝ) :
    endpointVecFirst n a a = fun _ ↦ a := by
  ext i
  simp

/-- In two variables, both `endpointVecLast 2 a b` and `endpointVecFirst 2 a b` represent
$(a, b)$. -/
theorem endpointVecLast_two_eq_endpointVecFirst_two (a b : ℝ) :
    endpointVecLast 2 a b = endpointVecFirst 2 a b := by
  ext i
  fin_cases i <;> simp

/-- Every coordinate of `endpointVecLast n a b` lies in $[a, b]$ whenever $a \le b$. -/
theorem endpointVecLast_mem_Icc {n : ℕ} {a b : ℝ} (hab : a ≤ b) (i : Fin n) :
    endpointVecLast n a b i ∈ Set.Icc a b := by
  rw [endpointVecLast_apply]
  split_ifs
  · exact ⟨le_rfl, hab⟩
  · exact ⟨hab, le_rfl⟩

/-- Every coordinate of `endpointVecFirst n a b` lies in $[a, b]$ whenever $a \le b$. -/
theorem endpointVecFirst_mem_Icc {n : ℕ} {a b : ℝ} (hab : a ≤ b) (i : Fin n) :
    endpointVecFirst n a b i ∈ Set.Icc a b := by
  rw [endpointVecFirst_apply]
  split_ifs
  · exact ⟨le_rfl, hab⟩
  · exact ⟨hab, le_rfl⟩

/-- Every coordinate of `endpointVecLast n a b` is strictly positive when $0 < a$ and $0 < b$. -/
theorem endpointVecLast_pos {n : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (i : Fin n) :
    0 < endpointVecLast n a b i := by
  rw [endpointVecLast_apply]
  split_ifs
  · exact ha
  · exact hb

/-- Every coordinate of `endpointVecFirst n a b` is strictly positive when $0 < a$ and $0 < b$. -/
theorem endpointVecFirst_pos {n : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (i : Fin n) :
    0 < endpointVecFirst n a b i := by
  rw [endpointVecFirst_apply]
  split_ifs
  · exact ha
  · exact hb

/-- Scalar multiplication distributes into the endpoints of `endpointVecLast`. -/
theorem endpointVecLast_smul (n : ℕ) (t a b : ℝ) :
    (fun i ↦ t * endpointVecLast n a b i) = endpointVecLast n (t * a) (t * b) := by
  ext i
  rw [endpointVecLast_apply, endpointVecLast_apply]
  split_ifs <;> rfl

/-- Scalar multiplication distributes into the endpoints of `endpointVecFirst`. -/
theorem endpointVecFirst_smul (n : ℕ) (t a b : ℝ) :
    (fun i ↦ t * endpointVecFirst n a b i) = endpointVecFirst n (t * a) (t * b) := by
  ext i
  rw [endpointVecFirst_apply, endpointVecFirst_apply]
  split_ifs <;> rfl

/-- Reversing coordinates via `Fin.revPerm` transforms $(b, a, \dots, a)$ into
$(a, \dots, a, b)$. -/
theorem endpointVecFirst_comp_revPerm (n : ℕ) (a b : ℝ) :
    endpointVecFirst n b a ∘ Fin.revPerm = endpointVecLast n a b := by
  ext i
  simp only [Function.comp_apply, Fin.revPerm_apply, endpointVecFirst_apply, endpointVecLast_apply,
    Fin.val_rev]
  by_cases hi : i.1 + 1 < n
  · have hne : n - (i.1 + 1) ≠ 0 := by omega
    rw [ite_eq_right hne, ite_eq_left hi]
  · have heq : n - (i.1 + 1) = 0 := by omega
    rw [ite_eq_left heq, ite_eq_right hi]

/-- By permutation invariance of Gini means, evaluating $G_{p,q}^{[n]}$ at $(a, \dots, a, b)$
equals evaluating $G_{p,q}^{[n]}$ at $(b, a, \dots, a)$. -/
theorem giniMean_endpointVecLast_eq_endpointVecFirst_swap (n : ℕ) (p q a b : ℝ) :
    giniMean n p q (endpointVecLast n a b) = giniMean n p q (endpointVecFirst n b a) := by
  rw [← endpointVecFirst_comp_revPerm n a b, giniMean_comp_perm]

/-! ### Bounded-interval comparison conjecture -/

/-- Open conjecture characterizing the $n$-variable Gini mean comparison set $\Gamma_n(I)$ for
$n \ge 3$ on any bounded-above subinterval $I \subseteq (0, \infty)$ with
$0 < a := \inf I < \sup I =: b < \infty$ by the parameter-sum condition $r + s \le p + q$ together
with comparison at the two endpoint corner tuples $(a, \dots, a, b)$ and $(a, b, \dots, b)$. -/
def GiniBoundedComparisonConjecture : Prop :=
  ∀ ⦃n : ℕ⦄, 3 ≤ n →
    ∀ ⦃I : Set ℝ⦄, I ⊆ Set.Ioi 0 → I.OrdConnected → BddAbove I →
      0 < sInf I → sInf I < sSup I →
      giniCompSet n I =
        { param | param.1.1 + param.1.2 ≤ param.2.1 + param.2.2 ∧
            giniMean n param.1.1 param.1.2 (endpointVecLast n (sInf I) (sSup I)) ≤
              giniMean n param.2.1 param.2.2 (endpointVecLast n (sInf I) (sSup I)) ∧
            giniMean n param.1.1 param.1.2 (endpointVecFirst n (sInf I) (sSup I)) ≤
              giniMean n param.2.1 param.2.2 (endpointVecFirst n (sInf I) (sSup I)) }

/-- Definitional unfolding of `GiniBoundedComparisonConjecture`. -/
theorem giniBoundedComparisonConjecture_def :
    GiniBoundedComparisonConjecture =
      ∀ ⦃n : ℕ⦄, 3 ≤ n →
        ∀ ⦃I : Set ℝ⦄, I ⊆ Set.Ioi 0 → I.OrdConnected → BddAbove I →
          0 < sInf I → sInf I < sSup I →
          giniCompSet n I =
            { param | param.1.1 + param.1.2 ≤ param.2.1 + param.2.2 ∧
                giniMean n param.1.1 param.1.2 (endpointVecLast n (sInf I) (sSup I)) ≤
                  giniMean n param.2.1 param.2.2 (endpointVecLast n (sInf I) (sSup I)) ∧
                giniMean n param.1.1 param.1.2 (endpointVecFirst n (sInf I) (sSup I)) ≤
                  giniMean n param.2.1 param.2.2 (endpointVecFirst n (sInf I) (sSup I)) } := by
  rfl

/-- Logical equivalence unfolding `GiniBoundedComparisonConjecture`. -/
@[simp, grind =]
theorem giniBoundedComparisonConjecture_iff :
    GiniBoundedComparisonConjecture ↔
      ∀ ⦃n : ℕ⦄, 3 ≤ n →
        ∀ ⦃I : Set ℝ⦄, I ⊆ Set.Ioi 0 → I.OrdConnected → BddAbove I →
          0 < sInf I → sInf I < sSup I →
          giniCompSet n I =
            { param | param.1.1 + param.1.2 ≤ param.2.1 + param.2.2 ∧
                giniMean n param.1.1 param.1.2 (endpointVecLast n (sInf I) (sSup I)) ≤
                  giniMean n param.2.1 param.2.2 (endpointVecLast n (sInf I) (sSup I)) ∧
                giniMean n param.1.1 param.1.2 (endpointVecFirst n (sInf I) (sSup I)) ≤
                  giniMean n param.2.1 param.2.2 (endpointVecFirst n (sInf I) (sSup I)) } := by
  rfl

/-- Conditional set-equality form of `GiniBoundedComparisonConjecture` on a bounded subinterval
$I \subseteq (0, \infty)$ with $0 < \inf I < \sup I < \infty$ and $n \ge 3$. -/
theorem giniCompSet_eq_of_boundedComparisonConjecture
    (h : GiniBoundedComparisonConjecture) {n : ℕ} (hn : 3 ≤ n)
    {I : Set ℝ} (hIpos : I ⊆ Set.Ioi 0) (hIint : I.OrdConnected) (hbdd : BddAbove I)
    (ha : 0 < sInf I) (hab : sInf I < sSup I) :
    giniCompSet n I =
      { param | param.1.1 + param.1.2 ≤ param.2.1 + param.2.2 ∧
          giniMean n param.1.1 param.1.2 (endpointVecLast n (sInf I) (sSup I)) ≤
            giniMean n param.2.1 param.2.2 (endpointVecLast n (sInf I) (sSup I)) ∧
          giniMean n param.1.1 param.1.2 (endpointVecFirst n (sInf I) (sSup I)) ≤
            giniMean n param.2.1 param.2.2 (endpointVecFirst n (sInf I) (sSup I)) } :=
  h hn hIpos hIint hbdd ha hab

/-- Elementwise characterization of $((r, s), (p, q)) \in \Gamma_n(I)$ for $n \ge 3$ and
$0 < \inf I < \sup I < \infty$, conditional on `GiniBoundedComparisonConjecture`. -/
theorem mem_giniCompSet_iff_of_boundedComparisonConjecture
    (h : GiniBoundedComparisonConjecture) {n : ℕ} (hn : 3 ≤ n)
    {I : Set ℝ} (hIpos : I ⊆ Set.Ioi 0) (hIint : I.OrdConnected) (hbdd : BddAbove I)
    (ha : 0 < sInf I) (hab : sInf I < sSup I) (r s p q : ℝ) :
    ((r, s), (p, q)) ∈ giniCompSet n I ↔
      r + s ≤ p + q ∧
        giniMean n r s (endpointVecLast n (sInf I) (sSup I)) ≤
          giniMean n p q (endpointVecLast n (sInf I) (sSup I)) ∧
        giniMean n r s (endpointVecFirst n (sInf I) (sSup I)) ≤
          giniMean n p q (endpointVecFirst n (sInf I) (sSup I)) := by
  rw [h hn hIpos hIint hbdd ha hab]
  rfl

/-! ### Unbounded / zero-infimum Lagrange comparison conjecture -/

/-- Open conjecture characterizing $((r, s), (p, q)) \in \Gamma_n(I)$ for $n \ge 3$ on any nonempty
order-connected subinterval $I \subseteq (0, \infty)$ satisfying $\inf(I \cdot I^{-1}) = 0$ via the
inequality $1 \le G_{p,q}^{[n]}(u)$ at all positive critical tuples $u \in (0, \infty)^n$ satisfying
$G_{r,s}^{[n]}(u) = 1$ and $\chi'_{p,q}(u_k) + \rho \chi'_{r,s}(u_k) = 0$ ($k = 1, \dots, n$) for
some multiplier $\rho \in \mathbb{R}$. -/
def GiniUnboundedLagrangeConjecture : Prop :=
  ∀ ⦃n : ℕ⦄, 3 ≤ n →
    ∀ ⦃I : Set ℝ⦄, I ⊆ Set.Ioi 0 → I.Nonempty → I.OrdConnected →
      sInf (I * I⁻¹) = 0 →
      ∀ r s p q : ℝ,
        ((r, s), (p, q)) ∈ giniCompSet n I ↔
          ∀ u : Fin n → ℝ, (∀ k, 0 < u k) →
            giniMean n r s u = 1 →
            (∃ ρ : ℝ, ∀ k, deriv (giniChi p q) (u k) + ρ * deriv (giniChi r s) (u k) = 0) →
            1 ≤ giniMean n p q u

/-- Definitional unfolding of `GiniUnboundedLagrangeConjecture`. -/
theorem giniUnboundedLagrangeConjecture_def :
    GiniUnboundedLagrangeConjecture =
      ∀ ⦃n : ℕ⦄, 3 ≤ n →
        ∀ ⦃I : Set ℝ⦄, I ⊆ Set.Ioi 0 → I.Nonempty → I.OrdConnected →
          sInf (I * I⁻¹) = 0 →
          ∀ r s p q : ℝ,
            ((r, s), (p, q)) ∈ giniCompSet n I ↔
              ∀ u : Fin n → ℝ, (∀ k, 0 < u k) →
                giniMean n r s u = 1 →
                (∃ ρ : ℝ, ∀ k, deriv (giniChi p q) (u k) + ρ * deriv (giniChi r s) (u k) = 0) →
                1 ≤ giniMean n p q u := by
  rfl

/-- Logical equivalence unfolding `GiniUnboundedLagrangeConjecture`. -/
@[simp, grind =]
theorem giniUnboundedLagrangeConjecture_iff :
    GiniUnboundedLagrangeConjecture ↔
      ∀ ⦃n : ℕ⦄, 3 ≤ n →
        ∀ ⦃I : Set ℝ⦄, I ⊆ Set.Ioi 0 → I.Nonempty → I.OrdConnected →
          sInf (I * I⁻¹) = 0 →
          ∀ r s p q : ℝ,
            ((r, s), (p, q)) ∈ giniCompSet n I ↔
              ∀ u : Fin n → ℝ, (∀ k, 0 < u k) →
                giniMean n r s u = 1 →
                (∃ ρ : ℝ, ∀ k, deriv (giniChi p q) (u k) + ρ * deriv (giniChi r s) (u k) = 0) →
                1 ≤ giniMean n p q u := by
  rfl

/-- Conditional specialization of `GiniUnboundedLagrangeConjecture` to a nonempty order-connected
subinterval $I \subseteq (0, \infty)$ with $\inf(I \cdot I^{-1}) = 0$ and $n \ge 3$. -/
theorem mem_giniCompSet_iff_of_unboundedLagrangeConjecture
    (h : GiniUnboundedLagrangeConjecture) {n : ℕ} (hn : 3 ≤ n)
    {I : Set ℝ} (hIpos : I ⊆ Set.Ioi 0) (hIne : I.Nonempty) (hIint : I.OrdConnected)
    (h0 : sInf (I * I⁻¹) = 0) (r s p q : ℝ) :
    ((r, s), (p, q)) ∈ giniCompSet n I ↔
      ∀ u : Fin n → ℝ, (∀ k, 0 < u k) →
        giniMean n r s u = 1 →
        (∃ ρ : ℝ, ∀ k, deriv (giniChi p q) (u k) + ρ * deriv (giniChi r s) (u k) = 0) →
        1 ≤ giniMean n p q u :=
  h hn hIpos hIne hIint h0 r s p q

/-- Conditional specialization of `GiniUnboundedLagrangeConjecture` when either $\inf I = 0$ or
$I$ is not bounded above. -/
theorem mem_giniCompSet_iff_of_unboundedLagrangeConjecture_of_sInf_eq_zero_or_not_bddAbove
    (h : GiniUnboundedLagrangeConjecture) {n : ℕ} (hn : 3 ≤ n)
    {I : Set ℝ} (hIpos : I ⊆ Set.Ioi 0) (hIne : I.Nonempty) (hIint : I.OrdConnected)
    (hI : sInf I = 0 ∨ ¬ BddAbove I) (r s p q : ℝ) :
    ((r, s), (p, q)) ∈ giniCompSet n I ↔
      ∀ u : Fin n → ℝ, (∀ k, 0 < u k) →
        giniMean n r s u = 1 →
        (∃ ρ : ℝ, ∀ k, deriv (giniChi p q) (u k) + ρ * deriv (giniChi r s) (u k) = 0) →
        1 ≤ giniMean n p q u :=
  h hn hIpos hIne hIint ((sInf_mul_inv_eq_zero_iff hIpos hIne).mpr hI) r s p q

/-! ### Unconditional asymptotic proof of $r + s \le p + q$ and bounded comparison necessity -/

private noncomputable def symmExpVec (u : ℝ) : Fin 2 → ℝ :=
  endpointVecFirst 2 (Real.exp (-u)) (Real.exp u)

private noncomputable def logHalfExpSum (c u : ℝ) : ℝ :=
  Real.log ((Real.exp (c * u) + Real.exp (-(c * u))) / 2)

private theorem symmExpVec_pos (u : ℝ) (i : Fin 2) : 0 < symmExpVec u i :=
  endpointVecFirst_pos (Real.exp_pos (-u)) (Real.exp_pos u) i

private theorem sum_symmExpVec_rpow (p u : ℝ) :
    (∑ i : Fin 2, symmExpVec u i ^ p) = Real.exp (p * u) + Real.exp (-(p * u)) := by
  rw [Fin.sum_univ_two]
  have h0 : symmExpVec u 0 = Real.exp (-u) := by simp [symmExpVec]
  have h1 : symmExpVec u 1 = Real.exp u := by simp [symmExpVec]
  rw [h0, h1, Real.rpow_def_of_pos (Real.exp_pos (-u)) p,
    Real.rpow_def_of_pos (Real.exp_pos u) p, Real.log_exp, Real.log_exp]
  have ha : -u * p = -(p * u) := by ring
  have hb : u * p = p * u := by ring
  rw [ha, hb, add_comm]

private theorem sum_symmExpVec_rpow_mul_log (p u : ℝ) :
    (∑ i : Fin 2, symmExpVec u i ^ p * Real.log (symmExpVec u i)) =
      u * (Real.exp (p * u) - Real.exp (-(p * u))) := by
  rw [Fin.sum_univ_two]
  have h0 : symmExpVec u 0 = Real.exp (-u) := by simp [symmExpVec]
  have h1 : symmExpVec u 1 = Real.exp u := by simp [symmExpVec]
  rw [h0, h1, Real.rpow_def_of_pos (Real.exp_pos (-u)) p,
    Real.rpow_def_of_pos (Real.exp_pos u) p, Real.log_exp, Real.log_exp]
  have ha : -u * p = -(p * u) := by ring
  have hb : u * p = p * u := by ring
  rw [ha, hb]
  ring

private theorem log_giniMean_two_symmExpVec_self (p u : ℝ) :
    Real.log (giniMean 2 p p (symmExpVec u)) =
      u * (Real.exp (p * u) - Real.exp (-(p * u))) /
        (Real.exp (p * u) + Real.exp (-(p * u))) := by
  rw [giniMean_eq_self, Real.log_exp, sum_symmExpVec_rpow_mul_log, sum_symmExpVec_rpow]

private theorem log_giniMean_two_symmExpVec_of_ne {p q : ℝ} (hpq : p ≠ q) (u : ℝ) :
    Real.log (giniMean 2 p q (symmExpVec u)) =
      (logHalfExpSum p u - logHalfExpSum q u) / (p - q) := by
  rw [giniMean_of_ne hpq, sum_symmExpVec_rpow, sum_symmExpVec_rpow]
  have hsp : 0 < Real.exp (p * u) + Real.exp (-(p * u)) := by positivity
  have hsq : 0 < Real.exp (q * u) + Real.exp (-(q * u)) := by positivity
  rw [Real.log_rpow (div_pos hsp hsq)]
  have hquot :
      (Real.exp (p * u) + Real.exp (-(p * u))) / (Real.exp (q * u) + Real.exp (-(q * u))) =
        ((Real.exp (p * u) + Real.exp (-(p * u))) / 2) /
          ((Real.exp (q * u) + Real.exp (-(q * u))) / 2) := by
    field_simp
  rw [hquot, Real.log_div (half_pos hsp).ne' (half_pos hsq).ne']
  dsimp only [logHalfExpSum]
  ring

private theorem hasDerivAt_exp_mul_pos (c u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.exp (c * x)) (c * Real.exp (c * u)) u := by
  have hlin : HasDerivAt (fun x : ℝ ↦ c * x) (c * 1) u := (hasDerivAt_id u).const_mul c
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (c * x)) (Real.exp (c * u) * (c * 1)) u :=
    hlin.exp
  rwa [mul_one, mul_comm] at hexp

private theorem hasDerivAt_exp_mul_neg (c u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.exp (-(c * x))) (-(c * Real.exp (-(c * u)))) u := by
  simpa only [neg_mul] using hasDerivAt_exp_mul_pos (-c) u

private theorem tendsto_exp_sub_exp_div (c : ℝ) :
    Filter.Tendsto (fun u : ℝ ↦ (Real.exp (c * u) - Real.exp (-(c * u))) / u)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * c)) := by
  let f : ℝ → ℝ := fun u ↦ Real.exp (c * u) - Real.exp (-(c * u))
  let f' : ℝ → ℝ := fun u ↦ c * Real.exp (c * u) + c * Real.exp (-(c * u))
  have hff' : ∀ u : ℝ, HasDerivAt f (f' u) u := by
    intro u
    have hsub := (hasDerivAt_exp_mul_pos c u).sub (hasDerivAt_exp_mul_neg c u)
    rwa [sub_neg_eq_add] at hsub
  have hf0 : Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h0 : f 0 = 0 := by simp [f]
    have ht : Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds (f 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds (hff' 0).continuousAt.tendsto
    rwa [h0] at ht
  have hg0 : Filter.Tendsto (fun u : ℝ ↦ u) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds continuous_id.continuousAt.tendsto
  have hdiv : Filter.Tendsto (fun u : ℝ ↦ f' u / 1) (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * c)) := by
    have hcont : Continuous (fun u : ℝ ↦ f' u / 1) := by
      dsimp only [f']
      exact (((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).add
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id).neg)))).div_const 1
    have hval : f' 0 / 1 = 2 * c := by
      simp [f']
      ring
    have ht : Filter.Tendsto (fun u : ℝ ↦ f' u / 1) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (f' 0 / 1)) :=
      tendsto_nhdsWithin_of_tendsto_nhds hcont.continuousAt.tendsto
    rwa [hval] at ht
  exact HasDerivAt.lhopital_zero_nhdsGT
    (Filter.Eventually.of_forall hff')
    (Filter.Eventually.of_forall fun u ↦ hasDerivAt_id u)
    (Filter.Eventually.of_forall fun _ ↦ one_ne_zero)
    hf0 hg0 hdiv

private theorem hasDerivAt_logHalfExpSum (c u : ℝ) :
    HasDerivAt (logHalfExpSum c)
      (c * (Real.exp (c * u) - Real.exp (-(c * u))) /
        (Real.exp (c * u) + Real.exp (-(c * u)))) u := by
  have hsum : HasDerivAt (fun x : ℝ ↦ (Real.exp (c * x) + Real.exp (-(c * x))) / 2)
      ((c * Real.exp (c * u) + -(c * Real.exp (-(c * u)))) / 2) u :=
    ((hasDerivAt_exp_mul_pos c u).add (hasDerivAt_exp_mul_neg c u)).div_const 2
  have hpos : 0 < (Real.exp (c * u) + Real.exp (-(c * u))) / 2 := by positivity
  have hlog : HasDerivAt (logHalfExpSum c)
      (((c * Real.exp (c * u) + -(c * Real.exp (-(c * u)))) / 2) /
        ((Real.exp (c * u) + Real.exp (-(c * u))) / 2)) u :=
    hsum.log hpos.ne'
  have hval :
      ((c * Real.exp (c * u) + -(c * Real.exp (-(c * u)))) / 2) /
        ((Real.exp (c * u) + Real.exp (-(c * u))) / 2) =
      c * (Real.exp (c * u) - Real.exp (-(c * u))) /
        (Real.exp (c * u) + Real.exp (-(c * u))) := by
    have hden : Real.exp (c * u) + Real.exp (-(c * u)) ≠ 0 := by positivity
    field_simp
    ring
  rwa [hval] at hlog

private theorem tendsto_logHalfExpSum_div_sq (c : ℝ) :
    Filter.Tendsto (fun u : ℝ ↦ logHalfExpSum c u / u ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (c ^ 2 / 2)) := by
  let f' : ℝ → ℝ := fun u ↦
    c * (Real.exp (c * u) - Real.exp (-(c * u))) / (Real.exp (c * u) + Real.exp (-(c * u)))
  have hgg' : ∀ u : ℝ, HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u := by
    intro u
    have hp := hasDerivAt_pow 2 u
    rwa [Nat.cast_ofNat, pow_one] at hp
  have hg' : ∀ᶠ u in nhdsWithin (0 : ℝ) (Set.Ioi 0), 2 * u ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    change 0 < u at hu
    linarith
  have hf0 : Filter.Tendsto (logHalfExpSum c) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h0 : logHalfExpSum c 0 = 0 := by simp [logHalfExpSum]
    have ht : Filter.Tendsto (logHalfExpSum c) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (logHalfExpSum c 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds (hasDerivAt_logHalfExpSum c 0).continuousAt.tendsto
    rwa [h0] at ht
  have hg0 : Filter.Tendsto (fun u : ℝ ↦ u ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h0 : (0 : ℝ) ^ 2 = 0 := by ring
    have ht : Filter.Tendsto (fun u : ℝ ↦ u ^ 2) (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((0 : ℝ) ^ 2)) :=
      tendsto_nhdsWithin_of_tendsto_nhds (hgg' 0).continuousAt.tendsto
    rwa [h0] at ht
  have hdiv :
      Filter.Tendsto (fun u : ℝ ↦ f' u / (2 * u))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (c ^ 2 / 2)) := by
    have hrew : (fun u : ℝ ↦ f' u / (2 * u)) =
        fun u ↦ (c / (2 * (Real.exp (c * u) + Real.exp (-(c * u))))) *
          ((Real.exp (c * u) - Real.exp (-(c * u))) / u) := by
      ext u
      dsimp only [f']
      by_cases hu : u = 0
      · simp [hu]
      · have hden : Real.exp (c * u) + Real.exp (-(c * u)) ≠ 0 := by positivity
        field_simp
    rw [hrew]
    have hfac1 :
        Filter.Tendsto (fun u : ℝ ↦ c / (2 * (Real.exp (c * u) + Real.exp (-(c * u)))))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (c / 4)) := by
      have hcont : Continuous (fun u : ℝ ↦ c / (2 * (Real.exp (c * u) + Real.exp (-(c * u))))) :=
        continuous_const.div
          (continuous_const.mul ((Real.continuous_exp.comp
            (continuous_const.mul continuous_id)).add
            (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)))
          fun u ↦ by positivity
      have hval : c / (2 * (Real.exp (c * 0) + Real.exp (-(c * 0)))) = c / 4 := by
        simp
        ring
      have ht : Filter.Tendsto (fun u : ℝ ↦ c / (2 * (Real.exp (c * u) + Real.exp (-(c * u)))))
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (c / (2 * (Real.exp (c * 0) + Real.exp (-(c * 0)))))) :=
        tendsto_nhdsWithin_of_tendsto_nhds hcont.continuousAt.tendsto
      rwa [hval] at ht
    have hprod := hfac1.mul (tendsto_exp_sub_exp_div c)
    have hlim : (c / 4) * (2 * c) = c ^ 2 / 2 := by ring
    rwa [hlim] at hprod
  exact HasDerivAt.lhopital_zero_nhdsGT
    (Filter.Eventually.of_forall (hasDerivAt_logHalfExpSum c))
    (Filter.Eventually.of_forall hgg')
    hg' hf0 hg0 hdiv

private theorem tendsto_log_giniMean_two_symmExpVec_div_sq (p q : ℝ) :
    Filter.Tendsto (fun u : ℝ ↦ Real.log (giniMean 2 p q (symmExpVec u)) / u ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((p + q) / 2)) := by
  by_cases hpq : p = q
  · subst hpq
    have hcongr :
        (fun u : ℝ ↦ Real.log (giniMean 2 p p (symmExpVec u)) / u ^ 2) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
          fun u ↦ (1 / (Real.exp (p * u) + Real.exp (-(p * u)))) *
            ((Real.exp (p * u) - Real.exp (-(p * u))) / u) := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      change 0 < u at hu
      rw [log_giniMean_two_symmExpVec_self]
      have hune : u ≠ 0 := hu.ne'
      have hden : Real.exp (p * u) + Real.exp (-(p * u)) ≠ 0 := by positivity
      field_simp
    refine Filter.Tendsto.congr' hcongr.symm ?_
    have hfac1 :
        Filter.Tendsto (fun u : ℝ ↦ 1 / (Real.exp (p * u) + Real.exp (-(p * u))))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 2)) := by
      have hcont : Continuous (fun u : ℝ ↦ 1 / (Real.exp (p * u) + Real.exp (-(p * u)))) :=
        continuous_const.div
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).add
            (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg))
          fun u ↦ by positivity
      have hval : (1 : ℝ) / (Real.exp (p * 0) + Real.exp (-(p * 0))) = 1 / 2 := by
        simp
        ring
      have ht : Filter.Tendsto (fun u : ℝ ↦ 1 / (Real.exp (p * u) + Real.exp (-(p * u))))
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds ((1 : ℝ) / (Real.exp (p * 0) + Real.exp (-(p * 0))))) :=
        tendsto_nhdsWithin_of_tendsto_nhds hcont.continuousAt.tendsto
      rwa [hval] at ht
    have hprod := hfac1.mul (tendsto_exp_sub_exp_div p)
    have hlim : (1 / 2 : ℝ) * (2 * p) = (p + p) / 2 := by ring
    rwa [hlim] at hprod
  · have hrew :
        (fun u : ℝ ↦ Real.log (giniMean 2 p q (symmExpVec u)) / u ^ 2) =
          fun u ↦ (logHalfExpSum p u / u ^ 2 - logHalfExpSum q u / u ^ 2) / (p - q) := by
      ext u
      rw [log_giniMean_two_symmExpVec_of_ne hpq]
      ring
    rw [hrew]
    have hsub : p - q ≠ 0 := sub_ne_zero.mpr hpq
    have hlim_q := ((tendsto_logHalfExpSum_div_sq p).sub
      (tendsto_logHalfExpSum_div_sq q)).div_const (p - q)
    have halg : (p ^ 2 / 2 - q ^ 2 / 2) / (p - q) = (p + q) / 2 := by
      field_simp
      ring
    rwa [halg] at hlim_q

private theorem add_le_add_of_mem_giniCompSet_two_Icc {a b r s p q : ℝ}
    (ha : 0 < a) (hab : a < b) (hmem : ((r, s), (p, q)) ∈ giniCompSet 2 (Set.Icc a b)) :
    r + s ≤ p + q := by
  let m : ℝ := Real.exp ((Real.log a + Real.log b) / 2)
  let U : ℝ := (Real.log b - Real.log a) / 2
  have hm_pos : 0 < m := Real.exp_pos _
  have hlog_lt : Real.log a < Real.log b := Real.log_lt_log ha hab
  have hU_pos : 0 < U := by
    dsimp only [U]
    linarith
  have hm_lo : m * Real.exp (-U) = a := by
    dsimp only [m, U]
    rw [← Real.exp_add]
    have hexp : (Real.log a + Real.log b) / 2 + -((Real.log b - Real.log a) / 2) = Real.log a := by
      ring
    rw [hexp, Real.exp_log ha]
  have hm_hi : m * Real.exp U = b := by
    dsimp only [m, U]
    rw [← Real.exp_add]
    have hexp : (Real.log a + Real.log b) / 2 + (Real.log b - Real.log a) / 2 = Real.log b := by
      ring
    rw [hexp, Real.exp_log (ha.trans hab)]
  have hev : ∀ᶠ u in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      Real.log (giniMean 2 r s (symmExpVec u)) / u ^ 2 ≤
        Real.log (giniMean 2 p q (symmExpVec u)) / u ^ 2 := by
    filter_upwards [Ioo_mem_nhdsGT hU_pos] with u hu
    have hu_pos : 0 < u := hu.1
    have hu_lt : u < U := hu.2
    have hlo_mem : m * Real.exp (-u) ∈ Set.Icc a b := by
      refine ⟨?_, ?_⟩
      · rw [← hm_lo]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hm_pos.le
      · rw [← hm_hi]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hm_pos.le
    have hhi_mem : m * Real.exp u ∈ Set.Icc a b := by
      refine ⟨?_, ?_⟩
      · rw [← hm_lo]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hm_pos.le
      · rw [← hm_hi]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu_lt.le) hm_pos.le
    have hvec_mem : ∀ i : Fin 2, m * symmExpVec u i ∈ Set.Icc a b := by
      intro i
      dsimp only [symmExpVec]
      rw [endpointVecFirst_apply]
      split_ifs
      · exact hlo_mem
      · exact hhi_mem
    have h2 : 1 ≤ 2 := by omega
    have hscaled := mem_giniCompSet_iff.mp hmem (fun i ↦ m * symmExpVec u i) hvec_mem
    rw [giniMean_homog h2 hm_pos (symmExpVec_pos u),
      giniMean_homog h2 hm_pos (symmExpVec_pos u)] at hscaled
    have hmean_le : giniMean 2 r s (symmExpVec u) ≤ giniMean 2 p q (symmExpVec u) :=
      le_of_mul_le_mul_left hscaled hm_pos
    have hlog_le :
        Real.log (giniMean 2 r s (symmExpVec u)) ≤ Real.log (giniMean 2 p q (symmExpVec u)) :=
      Real.log_le_log (giniMean_pos h2 (symmExpVec_pos u)) hmean_le
    exact div_le_div_of_nonneg_right hlog_le (sq_nonneg u)
  have hhalf : (r + s) / 2 ≤ (p + q) / 2 :=
    le_of_tendsto_of_tendsto
      (tendsto_log_giniMean_two_symmExpVec_div_sq r s)
      (tendsto_log_giniMean_two_symmExpVec_div_sq p q)
      hev
  linarith

/-- On any nontrivial order-connected subinterval $I \subseteq (0, \infty)$ with $2 \le n$,
membership $((r, s), (p, q)) \in \Gamma_n(I)$ implies the parameter-sum inequality
$r + s \le p + q$. -/
theorem add_le_add_of_mem_giniCompSet_of_nontrivial
    {n : ℕ} (hn : 2 ≤ n) {I : Set ℝ} (hIpos : I ⊆ Set.Ioi 0)
    (hIint : I.OrdConnected) (hInt : I.Nontrivial)
    {r s p q : ℝ} (hmem : ((r, s), (p, q)) ∈ giniCompSet n I) :
    r + s ≤ p + q := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hInt
  let a : ℝ := min x y
  let b : ℝ := max x y
  have ha_mem : a ∈ I := by
    dsimp only [a]
    rcases min_choice x y with hmin | hmin <;> rwa [hmin]
  have hb_mem : b ∈ I := by
    dsimp only [b]
    rcases max_choice x y with hmax | hmax <;> rwa [hmax]
  have hab : a < b := by
    dsimp only [a, b]
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · rwa [min_eq_left hlt.le, max_eq_right hlt.le]
    · rwa [min_eq_right hgt.le, max_eq_left hgt.le]
  have hsub : Set.Icc a b ⊆ I := fun z hz ↦ hIint.out ha_mem hb_mem hz
  have hIcc_pos : Set.Icc a b ⊆ Set.Ioi 0 := fun z hz ↦ hIpos (hsub hz)
  have hmem_n_Icc : ((r, s), (p, q)) ∈ giniCompSet n (Set.Icc a b) :=
    giniCompSet_anti_set hsub n hmem
  have hmem_2_Icc : ((r, s), (p, q)) ∈ giniCompSet 2 (Set.Icc a b) :=
    giniCompSet_anti hIcc_pos Set.ordConnected_Icc (by omega) hn hmem_n_Icc
  exact add_le_add_of_mem_giniCompSet_two_Icc (hIpos ha_mem) hab hmem_2_Icc

/-- Unconditional necessity (forward direction) of the bounded-interval comparison conditions:
for any $2 \le n$ and any order-connected bounded-above subinterval $I \subseteq (0, \infty)$ with
$0 < \inf I < \sup I$, every $((r, s), (p, q)) \in \Gamma_n(I)$ satisfies $r + s \le p + q$ together
with $G_{r,s}^{[n]}(\inf I, \dots, \inf I, \sup I) \le G_{p,q}^{[n]}(\inf I, \dots, \inf I, \sup I)$
and $G_{r,s}^{[n]}(\inf I, \sup I, \dots, \sup I) \le
G_{p,q}^{[n]}(\inf I, \sup I, \dots, \sup I)$. -/
theorem mem_giniCompSet_imp_bounded_conditions
    {n : ℕ} (hn : 2 ≤ n) {I : Set ℝ} (hIpos : I ⊆ Set.Ioi 0)
    (hIint : I.OrdConnected) (hbdd : BddAbove I) (ha : 0 < sInf I) (hab : sInf I < sSup I)
    {r s p q : ℝ} (hmem : ((r, s), (p, q)) ∈ giniCompSet n I) :
    r + s ≤ p + q ∧
      giniMean n r s (endpointVecLast n (sInf I) (sSup I)) ≤
        giniMean n p q (endpointVecLast n (sInf I) (sSup I)) ∧
      giniMean n r s (endpointVecFirst n (sInf I) (sSup I)) ≤
        giniMean n p q (endpointVecFirst n (sInf I) (sSup I)) := by
  have hn1 : 1 ≤ n := by omega
  have hmem_Icc : ((r, s), (p, q)) ∈ giniCompSet n (Set.Icc (sInf I) (sSup I)) := by
    rwa [← giniCompSet_eq_Icc_of_bddAbove_sInf_pos hIpos hIint hbdd ha hab.le hn1]
  have hIcc_pos : Set.Icc (sInf I) (sSup I) ⊆ Set.Ioi 0 :=
    fun _ hx ↦ lt_of_lt_of_le ha hx.1
  have hmem_2 : ((r, s), (p, q)) ∈ giniCompSet 2 (Set.Icc (sInf I) (sSup I)) :=
    giniCompSet_anti hIcc_pos Set.ordConnected_Icc (by omega) hn hmem_Icc
  refine ⟨add_le_add_of_mem_giniCompSet_two_Icc ha hab hmem_2, ?_, ?_⟩
  · exact mem_giniCompSet_iff.mp hmem_Icc
      (endpointVecLast n (sInf I) (sSup I)) (endpointVecLast_mem_Icc hab.le)
  · exact mem_giniCompSet_iff.mp hmem_Icc
      (endpointVecFirst n (sInf I) (sSup I)) (endpointVecFirst_mem_Icc hab.le)

/-! ### Unconditional necessity of unbounded Lagrange conjecture and canonical reductions -/

/-- Unconditional normalized comparison on zero-spread-infimum intervals: for $1 \le n$ and any
nonempty order-connected $I \subseteq (0, \infty)$ with $\inf(I \cdot I^{-1}) = 0$, membership
$((r, s), (p, q)) \in \Gamma_n(I)$ implies $1 \le G_{p,q}^{[n]}(u)$ for every $u \in (0, \infty)^n$
with $G_{r,s}^{[n]}(u) = 1$. -/
theorem one_le_giniMean_of_mem_giniCompSet_of_sInf_mul_inv_eq_zero
    {n : ℕ} (hn : 1 ≤ n) {I : Set ℝ} (hIpos : I ⊆ Set.Ioi 0)
    (hIne : I.Nonempty) (hIint : I.OrdConnected) (h0 : sInf (I * I⁻¹) = 0)
    {r s p q : ℝ} (hmem : ((r, s), (p, q)) ∈ giniCompSet n I)
    {u : Fin n → ℝ} (hu : ∀ k, 0 < u k) (hGrs : giniMean n r s u = 1) :
    1 ≤ giniMean n p q u := by
  rw [giniCompSet_eq_Ioi_of_sInf_mul_inv_eq_zero hIpos hIne hIint hn h0,
    mem_giniCompSet_iff] at hmem
  exact hGrs ▸ hmem u hu

/-- Unconditional necessity (forward direction) of the unbounded Lagrange comparison condition:
for any $1 \le n$ and any nonempty order-connected $I \subseteq (0, \infty)$ with
$\inf(I \cdot I^{-1}) = 0$, every $((r, s), (p, q)) \in \Gamma_n(I)$ satisfies
$1 \le G_{p,q}^{[n]}(u)$ at all positive normalized Lagrange critical tuples
$u \in (0, \infty)^n$. -/
theorem mem_giniCompSet_imp_unbounded_lagrange
    {n : ℕ} (hn : 1 ≤ n) {I : Set ℝ} (hIpos : I ⊆ Set.Ioi 0)
    (hIne : I.Nonempty) (hIint : I.OrdConnected) (h0 : sInf (I * I⁻¹) = 0)
    {r s p q : ℝ} (hmem : ((r, s), (p, q)) ∈ giniCompSet n I) :
    ∀ u : Fin n → ℝ, (∀ k, 0 < u k) →
      giniMean n r s u = 1 →
      (∃ ρ : ℝ, ∀ k, deriv (giniChi p q) (u k) + ρ * deriv (giniChi r s) (u k) = 0) →
      1 ≤ giniMean n p q u :=
  fun _ hu hGrs _ ↦
    one_le_giniMean_of_mem_giniCompSet_of_sInf_mul_inv_eq_zero hn hIpos hIne hIint h0 hmem hu hGrs

private theorem sInf_Ioi_zero_mul_inv :
    sInf (Set.Ioi (0 : ℝ) * (Set.Ioi (0 : ℝ))⁻¹) = 0 := by
  have hunbdd : ¬ BddAbove (Set.Ioi (0 : ℝ)) := by
    rintro ⟨M, hM⟩
    have hgt : 0 < max M 0 + 1 := by positivity
    have hle : max M 0 + 1 ≤ M := hM hgt
    linarith [le_max_left M 0]
  exact (sInf_mul_inv_eq_zero_iff Set.Subset.rfl ⟨1, zero_lt_one⟩).mpr (Or.inr hunbdd)

/-- Interval-independence reduction of `GiniUnboundedLagrangeConjecture`: the conjecture holds over
all nonempty order-connected subintervals $I \subseteq (0, \infty)$ with $\inf(I \cdot I^{-1}) = 0$
if and only if it holds for the single canonical interval $I = (0, \infty)$. -/
theorem giniUnboundedLagrangeConjecture_iff_Ioi :
    GiniUnboundedLagrangeConjecture ↔
      ∀ ⦃n : ℕ⦄, 3 ≤ n → ∀ r s p q : ℝ,
        ((r, s), (p, q)) ∈ giniCompSet n (Set.Ioi 0) ↔
          ∀ u : Fin n → ℝ, (∀ k, 0 < u k) →
            giniMean n r s u = 1 →
            (∃ ρ : ℝ, ∀ k, deriv (giniChi p q) (u k) + ρ * deriv (giniChi r s) (u k) = 0) →
            1 ≤ giniMean n p q u := by
  constructor
  · intro h n hn r s p q
    exact h hn Set.Subset.rfl ⟨1, zero_lt_one⟩ Set.ordConnected_Ioi sInf_Ioi_zero_mul_inv r s p q
  · intro hIoi n hn I hIpos hIne hIint h0 r s p q
    rw [giniCompSet_eq_Ioi_of_sInf_mul_inv_eq_zero hIpos hIne hIint (by omega) h0]
    exact hIoi hn r s p q

/-- Canonical unit-left-endpoint reduction of `GiniBoundedComparisonConjecture`: by interval
closure invariance and positive homogeneity, the conjecture holds over all bounded-above
order-connected subintervals $I \subseteq (0, \infty)$ with $0 < \inf I < \sup I$ if and only if it
holds for every normalized closed interval $[1, c]$ with $1 < c$. -/
theorem giniBoundedComparisonConjecture_iff_Icc_one :
    GiniBoundedComparisonConjecture ↔
      ∀ ⦃n : ℕ⦄, 3 ≤ n → ∀ ⦃c : ℝ⦄, 1 < c →
        giniCompSet n (Set.Icc 1 c) =
          { param | param.1.1 + param.1.2 ≤ param.2.1 + param.2.2 ∧
              giniMean n param.1.1 param.1.2 (endpointVecLast n 1 c) ≤
                giniMean n param.2.1 param.2.2 (endpointVecLast n 1 c) ∧
              giniMean n param.1.1 param.1.2 (endpointVecFirst n 1 c) ≤
                giniMean n param.2.1 param.2.2 (endpointVecFirst n 1 c) } := by
  constructor
  · intro h n hn c hc
    have hpos : Set.Icc (1 : ℝ) c ⊆ Set.Ioi 0 := fun _ hx ↦ lt_of_lt_of_le zero_lt_one hx.1
    have hinf : sInf (Set.Icc (1 : ℝ) c) = 1 := csInf_Icc hc.le
    have hsup : sSup (Set.Icc (1 : ℝ) c) = c := csSup_Icc hc.le
    have ha : 0 < sInf (Set.Icc (1 : ℝ) c) := by
      rw [hinf]
      exact zero_lt_one
    have hab : sInf (Set.Icc (1 : ℝ) c) < sSup (Set.Icc (1 : ℝ) c) := by
      rw [hinf, hsup]
      exact hc
    simpa only [hinf, hsup] using h hn hpos Set.ordConnected_Icc bddAbove_Icc ha hab
  · intro hIcc n hn I hIpos hIint hbdd ha hab
    have hn1 : 1 ≤ n := by omega
    let a : ℝ := sInf I
    let b : ℝ := sSup I
    let c : ℝ := b / a
    have hc : 1 < c := (one_lt_div ha).mpr hab
    have hc_pos : 0 < c := zero_lt_one.trans hc
    have hsmul_set : a • Set.Icc (1 : ℝ) c = Set.Icc a b := by
      ext y
      constructor
      · rintro ⟨x, ⟨hx1, hxc⟩, rfl⟩
        change a ≤ a * x ∧ a * x ≤ b
        refine ⟨by nlinarith, ?_⟩
        have hmul : a * x ≤ a * (b / a) := mul_le_mul_of_nonneg_left hxc ha.le
        have hcancel : a * (b / a) = b := mul_div_cancel₀ b ha.ne'
        linarith
      · rintro ⟨hay, hyb⟩
        refine ⟨y / a, ⟨(one_le_div ha).mpr hay, (div_le_div_iff_of_pos_right ha).mpr hyb⟩, ?_⟩
        exact mul_div_cancel₀ y ha.ne'
    have h1c_pos : Set.Icc (1 : ℝ) c ⊆ Set.Ioi 0 := fun _ hx ↦ lt_of_lt_of_le zero_lt_one hx.1
    have hcomp_eq : giniCompSet n I = giniCompSet n (Set.Icc 1 c) := by
      rw [giniCompSet_eq_Icc_of_bddAbove_sInf_pos hIpos hIint hbdd ha hab.le hn1]
      change giniCompSet n (Set.Icc a b) = giniCompSet n (Set.Icc 1 c)
      rw [← hsmul_set, giniCompSet_smul h1c_pos hn1 ha]
    rw [hcomp_eq, hIcc hn hc]
    have hlast_eq : endpointVecLast n a b = fun i ↦ a * endpointVecLast n 1 c i := by
      rw [endpointVecLast_smul, mul_one, mul_div_cancel₀ b ha.ne']
    have hfirst_eq : endpointVecFirst n a b = fun i ↦ a * endpointVecFirst n 1 c i := by
      rw [endpointVecFirst_smul, mul_one, mul_div_cancel₀ b ha.ne']
    ext param
    change (param.1.1 + param.1.2 ≤ param.2.1 + param.2.2 ∧
        giniMean n param.1.1 param.1.2 (endpointVecLast n 1 c) ≤
          giniMean n param.2.1 param.2.2 (endpointVecLast n 1 c) ∧
        giniMean n param.1.1 param.1.2 (endpointVecFirst n 1 c) ≤
          giniMean n param.2.1 param.2.2 (endpointVecFirst n 1 c)) ↔
      (param.1.1 + param.1.2 ≤ param.2.1 + param.2.2 ∧
        giniMean n param.1.1 param.1.2 (endpointVecLast n a b) ≤
          giniMean n param.2.1 param.2.2 (endpointVecLast n a b) ∧
        giniMean n param.1.1 param.1.2 (endpointVecFirst n a b) ≤
          giniMean n param.2.1 param.2.2 (endpointVecFirst n a b))
    rw [hlast_eq, hfirst_eq,
      giniMean_homog hn1 ha (endpointVecLast_pos zero_lt_one hc_pos),
      giniMean_homog hn1 ha (endpointVecLast_pos zero_lt_one hc_pos),
      giniMean_homog hn1 ha (endpointVecFirst_pos zero_lt_one hc_pos),
      giniMean_homog hn1 ha (endpointVecFirst_pos zero_lt_one hc_pos),
      mul_le_mul_iff_right₀ ha, mul_le_mul_iff_right₀ ha]

/-! ### Negation-transpose duality of bounded endpoint inequalities -/

/-- Endpoint duality identity $G_{-p,-q}^{[n]}(a, \dots, a, b) \cdot G_{p,q}^{[n]}(a, b, \dots, b)
= a b$ for $1 \le n$ and $a, b > 0$, showing that parameter negation swaps the two endpoint corner
tuples. -/
theorem giniMean_neg_endpointVecLast_mul_endpointVecFirst
    {n : ℕ} (hn : 1 ≤ n) (p q : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    giniMean n (-p) (-q) (endpointVecLast n a b) *
      giniMean n p q (endpointVecFirst n a b) = a * b := by
  have hneg1 : (-1 : ℝ) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hpos_last : ∀ i, 0 < endpointVecLast n a b i := endpointVecLast_pos ha hb
  have hpos_ba : ∀ i, 0 < endpointVecLast n b a i := endpointVecLast_pos hb ha
  have hmul := giniMean_mul_params hn hneg1 hpos_last (p := p) (q := q)
  simp only [neg_one_mul, div_neg, div_one] at hmul
  have hinv_vec :
      (fun i ↦ endpointVecLast n a b i ^ (-1 : ℝ)) =
        fun i ↦ (a * b)⁻¹ * endpointVecLast n b a i := by
    ext i
    rw [Real.rpow_neg_one, endpointVecLast_apply, endpointVecLast_apply]
    split_ifs
    · field_simp [ha.ne', hb.ne']
    · field_simp [ha.ne', hb.ne']
  have hab_inv_pos : 0 < (a * b)⁻¹ := inv_pos.mpr (mul_pos ha hb)
  rw [hmul, hinv_vec, giniMean_homog hn hab_inv_pos hpos_ba,
    giniMean_endpointVecLast_eq_endpointVecFirst_swap, Real.rpow_neg_one]
  have hmean_pos : 0 < giniMean n p q (endpointVecFirst n a b) :=
    giniMean_pos hn (endpointVecFirst_pos ha hb)
  field_simp [ha.ne', hb.ne', hmean_pos.ne']

/-- Negation-transpose invariance of the candidate bounded comparison conditions: for $1 \le n$ and
$a, b > 0$, the triple of inequalities for $((-p, -q), (-r, -s))$ holds if and only if the triple of
inequalities for $((r, s), (p, q))$ holds (with the two corner inequalities interchanged). -/
theorem bounded_conditions_neg_swap_iff
    {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (r s p q : ℝ) :
    (-p + -q ≤ -r + -s ∧
      giniMean n (-p) (-q) (endpointVecLast n a b) ≤
        giniMean n (-r) (-s) (endpointVecLast n a b) ∧
      giniMean n (-p) (-q) (endpointVecFirst n a b) ≤
        giniMean n (-r) (-s) (endpointVecFirst n a b)) ↔
      (r + s ≤ p + q ∧
        giniMean n r s (endpointVecLast n a b) ≤
          giniMean n p q (endpointVecLast n a b) ∧
        giniMean n r s (endpointVecFirst n a b) ≤
          giniMean n p q (endpointVecFirst n a b)) := by
  have hab : 0 < a * b := mul_pos ha hb
  have hFp : 0 < giniMean n p q (endpointVecFirst n a b) :=
    giniMean_pos hn (endpointVecFirst_pos ha hb)
  have hFr : 0 < giniMean n r s (endpointVecFirst n a b) :=
    giniMean_pos hn (endpointVecFirst_pos ha hb)
  have hLp : 0 < giniMean n p q (endpointVecLast n a b) :=
    giniMean_pos hn (endpointVecLast_pos ha hb)
  have hLr : 0 < giniMean n r s (endpointVecLast n a b) :=
    giniMean_pos hn (endpointVecLast_pos ha hb)
  have eq1 : giniMean n (-p) (-q) (endpointVecLast n a b) =
      (a * b) / giniMean n p q (endpointVecFirst n a b) :=
    eq_div_of_mul_eq hFp.ne' (giniMean_neg_endpointVecLast_mul_endpointVecFirst hn p q ha hb)
  have eq2 : giniMean n (-r) (-s) (endpointVecLast n a b) =
      (a * b) / giniMean n r s (endpointVecFirst n a b) :=
    eq_div_of_mul_eq hFr.ne' (giniMean_neg_endpointVecLast_mul_endpointVecFirst hn r s ha hb)
  have eq3 : giniMean n (-p) (-q) (endpointVecFirst n a b) =
      (a * b) / giniMean n p q (endpointVecLast n a b) := by
    rw [← giniMean_endpointVecLast_eq_endpointVecFirst_swap n (-p) (-q) b a,
      eq_div_of_mul_eq (giniMean_pos hn (endpointVecFirst_pos hb ha)).ne'
        (giniMean_neg_endpointVecLast_mul_endpointVecFirst hn p q hb ha),
      mul_comm b a, ← giniMean_endpointVecLast_eq_endpointVecFirst_swap n p q a b]
  have eq4 : giniMean n (-r) (-s) (endpointVecFirst n a b) =
      (a * b) / giniMean n r s (endpointVecLast n a b) := by
    rw [← giniMean_endpointVecLast_eq_endpointVecFirst_swap n (-r) (-s) b a,
      eq_div_of_mul_eq (giniMean_pos hn (endpointVecFirst_pos hb ha)).ne'
        (giniMean_neg_endpointVecLast_mul_endpointVecFirst hn r s hb ha),
      mul_comm b a, ← giniMean_endpointVecLast_eq_endpointVecFirst_swap n r s a b]
  rw [eq1, eq2, eq3, eq4, div_le_div_iff₀ hFp hFr, div_le_div_iff₀ hLp hLr,
    mul_le_mul_iff_right₀ hab, mul_le_mul_iff_right₀ hab]
  constructor
  · rintro ⟨hsum, hfirst, hlast⟩
    exact ⟨by linarith, hlast, hfirst⟩
  · rintro ⟨hsum, hlast, hfirst⟩
    exact ⟨by linarith, hfirst, hlast⟩

/-! ### Unconditional diagonal and coordinatewise dominance cases of both conjectures -/

/-- Unconditional diagonal case of `GiniBoundedComparisonConjecture`: for $(r, s) = (p, q)$, the
conjectured bounded-interval equivalence holds unconditionally for all $n \in \mathbb{N}$ and
$I \subseteq \mathbb{R}$. -/
theorem self_mem_giniCompSet_iff_bounded_conditions (n : ℕ) (I : Set ℝ) (p q : ℝ) :
    ((p, q), (p, q)) ∈ giniCompSet n I ↔
      p + q ≤ p + q ∧
        giniMean n p q (endpointVecLast n (sInf I) (sSup I)) ≤
          giniMean n p q (endpointVecLast n (sInf I) (sSup I)) ∧
        giniMean n p q (endpointVecFirst n (sInf I) (sSup I)) ≤
          giniMean n p q (endpointVecFirst n (sInf I) (sSup I)) :=
  ⟨fun _ ↦ ⟨le_rfl, le_rfl, le_rfl⟩, fun _ ↦ self_mem_giniCompSet n I (p, q)⟩

/-- Unconditional diagonal case of `GiniUnboundedLagrangeConjecture`: for $(r, s) = (p, q)$, the
conjectured Lagrange-multiplier equivalence holds unconditionally for all $n \in \mathbb{N}$ and
$I \subseteq \mathbb{R}$. -/
theorem self_mem_giniCompSet_iff_unbounded_lagrange (n : ℕ) (I : Set ℝ) (p q : ℝ) :
    ((p, q), (p, q)) ∈ giniCompSet n I ↔
      ∀ u : Fin n → ℝ, (∀ k, 0 < u k) →
        giniMean n p q u = 1 →
        (∃ ρ : ℝ, ∀ k, deriv (giniChi p q) (u k) + ρ * deriv (giniChi p q) (u k) = 0) →
        1 ≤ giniMean n p q u :=
  ⟨fun _ _ _ hG _ ↦ hG.ge, fun _ ↦ self_mem_giniCompSet n I (p, q)⟩

/-- Unconditional coordinatewise dominance case of `GiniBoundedComparisonConjecture`: whenever
$r \le p$ and $s \le q$ with $1 \le n$, $I \subseteq (0, \infty)$ bounded above, and
$0 < \inf I$, the conjectured bounded-interval equivalence holds unconditionally. -/
theorem mem_giniCompSet_iff_bounded_conditions_of_le
    {n : ℕ} (hn : 1 ≤ n) {I : Set ℝ} (hIpos : I ⊆ Set.Ioi 0) (hbdd : BddAbove I)
    (ha : 0 < sInf I) {r s p q : ℝ} (hrp : r ≤ p) (hsq : s ≤ q) :
    ((r, s), (p, q)) ∈ giniCompSet n I ↔
      r + s ≤ p + q ∧
        giniMean n r s (endpointVecLast n (sInf I) (sSup I)) ≤
          giniMean n p q (endpointVecLast n (sInf I) (sSup I)) ∧
        giniMean n r s (endpointVecFirst n (sInf I) (sSup I)) ≤
          giniMean n p q (endpointVecFirst n (sInf I) (sSup I)) := by
  have hIne : I.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    simp at ha
  obtain ⟨x₀, hx₀⟩ := hIne
  have hb : 0 < sSup I := lt_of_lt_of_le (hIpos hx₀) (le_csSup hbdd hx₀)
  constructor
  · intro _
    exact ⟨add_le_add hrp hsq,
      giniMean_mono_params hn hrp hsq (endpointVecLast_pos ha hb),
      giniMean_mono_params hn hrp hsq (endpointVecFirst_pos ha hb)⟩
  · intro _
    exact mem_giniCompSet_iff.mpr fun x hx ↦
      giniMean_mono_params hn hrp hsq fun i ↦ hIpos (hx i)

/-- Unconditional coordinatewise dominance case of `GiniUnboundedLagrangeConjecture`: whenever
$r \le p$ and $s \le q$ with $1 \le n$ and $I \subseteq (0, \infty)$, the conjectured Lagrange
comparison equivalence holds unconditionally. -/
theorem mem_giniCompSet_iff_unbounded_lagrange_of_le
    {n : ℕ} (hn : 1 ≤ n) {I : Set ℝ} (hIpos : I ⊆ Set.Ioi 0)
    {r s p q : ℝ} (hrp : r ≤ p) (hsq : s ≤ q) :
    ((r, s), (p, q)) ∈ giniCompSet n I ↔
      ∀ u : Fin n → ℝ, (∀ k, 0 < u k) →
        giniMean n r s u = 1 →
        (∃ ρ : ℝ, ∀ k, deriv (giniChi p q) (u k) + ρ * deriv (giniChi r s) (u k) = 0) →
        1 ≤ giniMean n p q u := by
  constructor
  · intro _ u hu hGrs _
    exact hGrs ▸ giniMean_mono_params hn hrp hsq hu
  · intro _
    exact mem_giniCompSet_iff.mpr fun x hx ↦
      giniMean_mono_params hn hrp hsq fun i ↦ hIpos (hx i)

end Papers.arxiv_2408_07658
