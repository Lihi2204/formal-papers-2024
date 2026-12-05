module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Potechin and Aaron Zhang, "Bounds on
   the Total Coefficient Size of Nullstellensatz Proofs of the Pigeonhole Principle",
   lipics-icalp-2024-117, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2024.117. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_icalp_2024_117.PigeonholeDual

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Total Coefficient Size Upper Bound for the Pigeonhole Principle

This module formalizes Appendix B, Theorem 29, and Theorem 2 of *Bounds on the Total Coefficient
Size of Nullstellensatz Proofs of the Pigeonhole Principle* (`lipics-icalp-2024-117`,
`doi:10.4230/LIPIcs.ICALP.2024.117`):

- **Definition 28**: The Buss–Pitassi clauses `C_{S, [j, n]}` (`bussPitassiClause`).
- **Theorem 29**: For every `n : ℕ`, there exists a unary Nullstellensatz proof of `PHP_n`
  (`phpAxioms n`) of unary size at most `2 ^ (5 * (n + 1))`, constructed by divide-and-conquer
  recursion on hole subsets.
- **Theorem 2**: Consequently, for every `n ≥ 1`, `PHP_n` admits a Nullstellensatz proof with
  total coefficient size at most `2 ^ (5 * (n + 1))`.
-/

public section

namespace Papers.lipics_icalp_2024_117

open MvPolynomial Cslib.Logic.PL

/-! ### Definition 28: Buss–Pitassi clauses `C_{S, [j, n]}` -/

/-- The Buss–Pitassi clause `C_{S, [j, n]} = ⋁_{s ∈ S, k ≥ j} x_{s, k}` asserting that at least
one pigeon in `S` goes into a hole with index at least `j` (Definition 28). -/
@[expose] def bussPitassiClause (n : ℕ) (S : Finset (Fin (n + 1))) (j : ℕ) :
    Clause (PHPVar n) :=
  ((List.finRange (n + 1)).filter (· ∈ S)).flatMap fun s ↦
    ((List.finRange n).filter (j ≤ ·.val)).map fun k ↦ ((s, k), true)

/-- Evaluation semantics of `bussPitassiClause`. -/
theorem eval_bussPitassiClause_eq_true_iff (n : ℕ) (S : Finset (Fin (n + 1))) (j : ℕ)
    (σ : PHPVar n → Bool) :
    (bussPitassiClause n S j).eval σ = true ↔
      ∃ s ∈ S, ∃ k : Fin n, j ≤ k.val ∧ σ (s, k) = true := by
  rw [Clause.eval_eq_true_iff]
  simp only [bussPitassiClause, List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq, List.mem_map]
  constructor
  · rintro ⟨l, ⟨s, hs, k, hk, rfl⟩, hσ⟩
    exact ⟨s, hs, k, hk, hσ⟩
  · rintro ⟨s, hs, k, hk, hσ⟩
    exact ⟨((s, k), true), ⟨s, hs, k, hk, rfl⟩, hσ⟩

/-! ### Unary Boolean-monomial algebra -/

section UnaryAlgebra

variable {V : Type*}

private noncomputable def intDecompPoly (c : BoolMonomial V →₀ ℤ) :
    MvPolynomial (Literal V) ℝ :=
  c.sum fun r k ↦ C (k : ℝ) * r.toPoly ℝ

private def intDecompCost (c : BoolMonomial V →₀ ℤ) : ℕ :=
  c.sum fun _ k ↦ k.natAbs

private theorem eval_intDecompPoly (c : BoolMonomial V →₀ ℤ) (x : V → Bool) :
    eval (Literal.toPolyAssignment ℝ x) (intDecompPoly c) =
      c.sum fun r k ↦ (k : ℝ) * (if r.satisfies x then 1 else 0) := by
  simp only [intDecompPoly, Finsupp.sum, map_sum, map_mul, eval_C, BoolMonomial.eval_toPoly]

private theorem intDecompPoly_zero : intDecompPoly (0 : BoolMonomial V →₀ ℤ) = 0 := by
  simp [intDecompPoly]

private theorem intDecompCost_zero : intDecompCost (0 : BoolMonomial V →₀ ℤ) = 0 := by
  simp [intDecompCost]

private theorem intDecompPoly_single (r : BoolMonomial V) (k : ℤ) :
    intDecompPoly (Finsupp.single r k) = C (k : ℝ) * r.toPoly ℝ := by
  by_cases hk : k = 0
  · simp [hk, intDecompPoly]
  · simp [intDecompPoly, Finsupp.sum_single_index]

private theorem intDecompCost_single (r : BoolMonomial V) (k : ℤ) :
    intDecompCost (Finsupp.single r k) = k.natAbs := by
  by_cases hk : k = 0
  · simp [hk, intDecompCost]
  · simp [intDecompCost, Finsupp.sum_single_index]

private theorem intDecompPoly_add (c₁ c₂ : BoolMonomial V →₀ ℤ) :
    intDecompPoly (c₁ + c₂) = intDecompPoly c₁ + intDecompPoly c₂ := by
  simp only [intDecompPoly]
  rw [Finsupp.sum_add_index']
  · intro m; simp
  · intro m a b; simp [add_mul]

private theorem intDecompCost_add_le (c₁ c₂ : BoolMonomial V →₀ ℤ) :
    intDecompCost (c₁ + c₂) ≤ intDecompCost c₁ + intDecompCost c₂ := by
  classical
  have hsub : (c₁ + c₂).support ⊆ c₁.support ∪ c₂.support := Finsupp.support_add
  calc
    intDecompCost (c₁ + c₂)
        = ∑ m ∈ c₁.support ∪ c₂.support, (c₁ m + c₂ m).natAbs := by
          rw [intDecompCost, Finsupp.sum]
          refine Finset.sum_subset hsub fun m _ hm ↦ ?_
          have h0 : (c₁ + c₂) m = 0 := Finsupp.notMem_support_iff.1 hm
          simpa [Finsupp.add_apply] using congrArg Int.natAbs h0
    _ ≤ ∑ m ∈ c₁.support ∪ c₂.support, ((c₁ m).natAbs + (c₂ m).natAbs) :=
          Finset.sum_le_sum fun m _ ↦ Int.natAbs_add_le _ _
    _ = (∑ m ∈ c₁.support ∪ c₂.support, (c₁ m).natAbs) +
          (∑ m ∈ c₁.support ∪ c₂.support, (c₂ m).natAbs) :=
          Finset.sum_add_distrib
    _ = intDecompCost c₁ + intDecompCost c₂ := by
          congr 1
          · rw [intDecompCost, Finsupp.sum]
            exact (Finset.sum_subset Finset.subset_union_left fun m _ hm ↦ by
              simp [Finsupp.notMem_support_iff.1 hm]).symm
          · rw [intDecompCost, Finsupp.sum]
            exact (Finset.sum_subset Finset.subset_union_right fun m _ hm ↦ by
              simp [Finsupp.notMem_support_iff.1 hm]).symm

private theorem intDecompPoly_sum {ι : Type*} (s : Finset ι) (f : ι → BoolMonomial V →₀ ℤ) :
    intDecompPoly (∑ i ∈ s, f i) = ∑ i ∈ s, intDecompPoly (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intDecompPoly_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, intDecompPoly_add, ih, Finset.sum_insert ha]

private theorem intDecompCost_sum_le {ι : Type*} (s : Finset ι) (f : ι → BoolMonomial V →₀ ℤ) :
    intDecompCost (∑ i ∈ s, f i) ≤ ∑ i ∈ s, intDecompCost (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intDecompCost_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (intDecompCost_add_le _ _).trans (Nat.add_le_add_left ih _)

private theorem intDecompPoly_zsmul (a : ℤ) (c : BoolMonomial V →₀ ℤ) :
    intDecompPoly (a • c) = C (a : ℝ) * intDecompPoly c := by
  simp only [intDecompPoly, Finsupp.sum, Finset.mul_sum]
  rw [Finset.sum_subset (Finsupp.support_smul (b := a) (g := c))
    (fun m _ hm ↦ by simp [Finsupp.notMem_support_iff.1 hm])]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp [Finsupp.coe_smul, Pi.smul_apply, map_mul, mul_assoc]

private theorem intDecompCost_zsmul (a : ℤ) (c : BoolMonomial V →₀ ℤ) :
    intDecompCost (a • c) = a.natAbs * intDecompCost c := by
  simp only [intDecompCost, Finsupp.sum, Finset.mul_sum]
  rw [Finset.sum_subset (Finsupp.support_smul (b := a) (g := c))
    (fun m _ hm ↦ by simp [Finsupp.notMem_support_iff.1 hm])]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp [Finsupp.coe_smul, Pi.smul_apply, Int.natAbs_mul]

private noncomputable def mulByMonomial [DecidableEq V] (m : BoolMonomial V)
    (c : BoolMonomial V →₀ ℤ) : BoolMonomial V →₀ ℤ :=
  c.sum fun r k ↦
    if h : Disjoint m.pos r.neg ∧ Disjoint r.pos m.neg then
      Finsupp.single (m.mulCompatible r h.1 h.2) k
    else 0

private theorem eval_intDecompPoly_mulByMonomial [DecidableEq V] (m : BoolMonomial V)
    (c : BoolMonomial V →₀ ℤ) (x : V → Bool) :
    eval (Literal.toPolyAssignment ℝ x) (intDecompPoly (mulByMonomial m c)) =
      eval (Literal.toPolyAssignment ℝ x) (m.toPoly ℝ) *
        eval (Literal.toPolyAssignment ℝ x) (intDecompPoly c) := by
  classical
  rw [mulByMonomial, Finsupp.sum, intDecompPoly_sum, map_sum,
    show intDecompPoly c = ∑ r ∈ c.support, C (c r : ℝ) * r.toPoly ℝ from rfl,
    map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases h : Disjoint m.pos r.neg ∧ Disjoint r.pos m.neg
  · split_ifs
    rw [intDecompPoly_single, map_mul, map_mul, eval_C,
      BoolMonomial.eval_toPoly_mulCompatible ℝ m r h.1 h.2 x]
    ring
  · simp only [h, ↓reduceDIte, intDecompPoly_zero, map_zero, map_mul, eval_C,
      BoolMonomial.eval_toPoly]
    have hfalse : ¬ (m.satisfies x ∧ r.satisfies x) := by
      rintro ⟨hm, hr⟩
      apply h
      constructor
      · rw [Finset.disjoint_left]
        intro v hv1 hv2
        have h1 : x v = true := hm.1 v hv1
        have h2 : x v = false := hr.2 v hv2
        simp [h1] at h2
      · rw [Finset.disjoint_left]
        intro v hv1 hv2
        have h1 : x v = true := hr.1 v hv1
        have h2 : x v = false := hm.2 v hv2
        simp [h1] at h2
    by_cases hm : m.satisfies x <;> by_cases hr : r.satisfies x
    · exact (hfalse ⟨hm, hr⟩).elim
    · simp [hm, hr]
    · simp [hm, hr]
    · simp [hm, hr]

private theorem intDecompCost_mulByMonomial_le [DecidableEq V] (m : BoolMonomial V)
    (c : BoolMonomial V →₀ ℤ) :
    intDecompCost (mulByMonomial m c) ≤ intDecompCost c := by
  classical
  rw [mulByMonomial, Finsupp.sum]
  refine (intDecompCost_sum_le _ _).trans ?_
  rw [intDecompCost, Finsupp.sum]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  split_ifs
  · rw [intDecompCost_single]
  · simp [intDecompCost_zero]

private noncomputable def mulIntDecomp [DecidableEq V] (a c : BoolMonomial V →₀ ℤ) :
    BoolMonomial V →₀ ℤ :=
  a.sum fun m k ↦ k • mulByMonomial m c

private theorem eval_intDecompPoly_mulIntDecomp [DecidableEq V] (a c : BoolMonomial V →₀ ℤ)
    (x : V → Bool) :
    eval (Literal.toPolyAssignment ℝ x) (intDecompPoly (mulIntDecomp a c)) =
      eval (Literal.toPolyAssignment ℝ x) (intDecompPoly a) *
        eval (Literal.toPolyAssignment ℝ x) (intDecompPoly c) := by
  classical
  rw [mulIntDecomp, Finsupp.sum, intDecompPoly_sum, map_sum,
    show intDecompPoly a = ∑ m ∈ a.support, C (a m : ℝ) * m.toPoly ℝ from rfl,
    map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [intDecompPoly_zsmul, map_mul, eval_C, eval_intDecompPoly_mulByMonomial, map_mul, eval_C]
  ring

private theorem intDecompCost_mulIntDecomp_le [DecidableEq V] (a c : BoolMonomial V →₀ ℤ) :
    intDecompCost (mulIntDecomp a c) ≤ intDecompCost a * intDecompCost c := by
  classical
  rw [mulIntDecomp, Finsupp.sum]
  refine (intDecompCost_sum_le _ _).trans ?_
  rw [intDecompCost, Finsupp.sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  rw [intDecompCost_zsmul]
  exact Nat.mul_le_mul_left _ (intDecompCost_mulByMonomial_le m c)

private theorem exists_prod_intDecomp {ι : Type*} (s : Finset ι)
    (f : ι → BoolMonomial V →₀ ℤ) :
    ∃ d : BoolMonomial V →₀ ℤ,
      (∀ x : V → Bool,
        eval (Literal.toPolyAssignment ℝ x) (intDecompPoly d) =
          ∏ i ∈ s, eval (Literal.toPolyAssignment ℝ x) (intDecompPoly (f i))) ∧
      intDecompCost d ≤ ∏ i ∈ s, intDecompCost (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Finsupp.single BoolMonomial.one 1, fun x ↦ ?_, ?_⟩
    · simp [intDecompPoly_single]
    · simp [intDecompCost_single]
  | insert a s ha ih =>
    obtain ⟨d, hd_eval, hd_cost⟩ := ih
    refine ⟨mulIntDecomp (f a) d, fun x ↦ ?_, ?_⟩
    · rw [eval_intDecompPoly_mulIntDecomp, hd_eval x, Finset.prod_insert ha]
    · rw [Finset.prod_insert ha]
      exact (intDecompCost_mulIntDecomp_le _ _).trans (Nat.mul_le_mul_left _ hd_cost)

end UnaryAlgebra

/-! ### Recursive divide-and-conquer unary derivation of PHP_n (Theorem 29 & Theorem 2) -/

private def negHoleMonomial (n : ℕ) (p : Fin (n + 1)) (H : Finset (Fin n)) :
    BoolMonomial (PHPVar n) where
  pos := ∅
  neg := H.image fun b ↦ (p, b)
  disjoint := Finset.disjoint_empty_left _

private theorem eval_negHoleMonomial {n : ℕ} (p : Fin (n + 1)) (H : Finset (Fin n))
    (x : PHPVar n → Bool) :
    eval (Literal.toPolyAssignment ℝ x) ((negHoleMonomial n p H).toPoly ℝ) =
      ∏ b ∈ H, eval (Literal.toPolyAssignment ℝ x) (negVar (p, b)) := by
  rw [BoolMonomial.toPoly_eq_prod, negHoleMonomial]
  simp only [Finset.prod_empty, one_mul, map_prod]
  rw [Finset.prod_image (fun a _ b _ h ↦ (Prod.mk.inj h).2)]
  rfl

private noncomputable def oneSubNegHoleDecomp (n : ℕ) (p : Fin (n + 1)) (H : Finset (Fin n)) :
    BoolMonomial (PHPVar n) →₀ ℤ :=
  Finsupp.single BoolMonomial.one 1 + Finsupp.single (negHoleMonomial n p H) (-1)

private theorem eval_oneSubNegHoleDecomp {n : ℕ} (p : Fin (n + 1)) (H : Finset (Fin n))
    (x : PHPVar n → Bool) :
    eval (Literal.toPolyAssignment ℝ x) (intDecompPoly (oneSubNegHoleDecomp n p H)) =
      1 - ∏ b ∈ H, eval (Literal.toPolyAssignment ℝ x) (negVar (p, b)) := by
  rw [oneSubNegHoleDecomp, intDecompPoly_add, intDecompPoly_single, intDecompPoly_single,
    map_add, map_mul, map_mul, eval_C, eval_C, BoolMonomial.toPoly_one, map_one,
    eval_negHoleMonomial]
  norm_num
  ring

private theorem cost_oneSubNegHoleDecomp_le (n : ℕ) (p : Fin (n + 1)) (H : Finset (Fin n)) :
    intDecompCost (oneSubNegHoleDecomp n p H) ≤ 2 := by
  refine (intDecompCost_add_le _ _).trans ?_
  rw [intDecompCost_single, intDecompCost_single]
  decide

private noncomputable def splitNegHoleDecomp (n : ℕ) (p : Fin (n + 1)) (H₁ H₂ : Finset (Fin n)) :
    BoolMonomial (PHPVar n) →₀ ℤ :=
  Finsupp.single (negHoleMonomial n p H₁) 1 +
    Finsupp.single (negHoleMonomial n p (H₁ ∪ H₂)) (-1)

private theorem eval_splitNegHoleDecomp {n : ℕ} (p : Fin (n + 1)) {H₁ H₂ : Finset (Fin n)}
    (hdisj : Disjoint H₁ H₂) (x : PHPVar n → Bool) :
    eval (Literal.toPolyAssignment ℝ x) (intDecompPoly (splitNegHoleDecomp n p H₁ H₂)) =
      (∏ b ∈ H₁, eval (Literal.toPolyAssignment ℝ x) (negVar (p, b))) *
        (1 - ∏ b ∈ H₂, eval (Literal.toPolyAssignment ℝ x) (negVar (p, b))) := by
  rw [splitNegHoleDecomp, intDecompPoly_add, intDecompPoly_single, intDecompPoly_single,
    map_add, map_mul, map_mul, eval_C, eval_C, eval_negHoleMonomial, eval_negHoleMonomial,
    Finset.prod_union hdisj]
  norm_num
  ring

private theorem cost_splitNegHoleDecomp_le (n : ℕ) (p : Fin (n + 1)) (H₁ H₂ : Finset (Fin n)) :
    intDecompCost (splitNegHoleDecomp n p H₁ H₂) ≤ 2 := by
  refine (intDecompCost_add_le _ _).trans ?_
  rw [intDecompCost_single, intDecompCost_single]
  decide

private theorem pow_two_recurrence_even {t : ℕ} (ht : 1 ≤ t) :
    2 ^ (2 * t + 1) * (2 ^ t * 2 ^ (5 * t)) ≤ 2 ^ (5 * (2 * t)) := by
  rw [← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem pow_two_recurrence_odd {t : ℕ} (ht : 1 ≤ t) :
    2 ^ (2 * t + 1) * (2 ^ t * 2 ^ (5 * (t + 1))) +
      2 ^ (2 * t + 2) * (2 ^ (t + 1) * 2 ^ (5 * t)) ≤ 2 ^ (5 * (2 * t + 1)) := by
  have h1 : 2 ^ (2 * t + 1) * (2 ^ t * 2 ^ (5 * (t + 1))) = 2 ^ (8 * t + 6) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have h2 : 2 ^ (2 * t + 2) * (2 ^ (t + 1) * 2 ^ (5 * t)) = 2 ^ (8 * t + 3) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  rw [h1, h2]
  have hle : 2 ^ (8 * t + 3) ≤ 2 ^ (8 * t + 6) := Nat.pow_le_pow_right (by decide) (by omega)
  have hpow : 2 ^ (8 * t + 7) = 2 ^ (8 * t + 6) + 2 ^ (8 * t + 6) := by
    rw [show 8 * t + 7 = (8 * t + 6) + 1 by omega, pow_succ, mul_two]
  have hsum : 2 ^ (8 * t + 6) + 2 ^ (8 * t + 3) ≤ 2 ^ (8 * t + 7) := by
    rw [hpow]
    exact Nat.add_le_add_left hle _
  exact hsum.trans (Nat.pow_le_pow_right (by decide) (by omega))

private theorem exists_hole_deriv_of_card_eq (n : ℕ) :
    ∀ k : ℕ, 1 ≤ k →
      ∀ (S : Finset (Fin (n + 1))) (H : Finset (Fin n)),
        S.card = k + 1 → H.card = k →
        ∃ c : Fin (phpAxiomList n).length → BoolMonomial (PHPVar n) →₀ ℤ,
          (∀ x : PHPVar n → Bool,
            eval (Literal.toPolyAssignment ℝ x)
              (∑ i, phpAxioms n i * intDecompPoly (c i)) =
            ∏ a ∈ S, (1 - ∏ b ∈ H, eval (Literal.toPolyAssignment ℝ x) (negVar (a, b)))) ∧
          (∑ i, intDecompCost (c i)) ≤ 2 ^ (5 * k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk1 S H hS hH
    by_cases hk2 : k = 1
    · -- Base case `k = 1`: `S = {p₁, p₂}`, `H = {h₁}`, single hole axiom.
      subst hk2
      obtain ⟨p₁, p₂, hpne, rfl⟩ := Finset.card_eq_two.1 hS
      obtain ⟨h₁, rfl⟩ := Finset.card_eq_one.1 hH
      have hpair : ∃ a b : Fin (n + 1), a < b ∧ ({p₁, p₂} : Finset (Fin (n + 1))) = {a, b} := by
        rcases lt_or_gt_of_ne hpne with hlt | hlt
        · exact ⟨p₁, p₂, hlt, rfl⟩
        · exact ⟨p₂, p₁, hlt, Finset.pair_comm p₁ p₂⟩
      rcases hpair with ⟨a, b, hab, hSab⟩
      rw [hSab]
      have hmem : phpHoleAxiom n a b h₁ ∈ phpAxiomList n :=
        mem_phpAxiomList_iff.2 (Or.inr ⟨a, b, h₁, hab, rfl⟩)
      obtain ⟨idx, hidx⟩ := exists_phpAxioms_eq_of_mem hmem
      let c : Fin (phpAxiomList n).length → BoolMonomial (PHPVar n) →₀ ℤ :=
        Pi.single idx (Finsupp.single BoolMonomial.one 1)
      refine ⟨c, fun x ↦ ?_, ?_⟩
      · rw [map_sum, Finset.sum_eq_single idx]
        · simp only [c, Pi.single_eq_same, hidx, intDecompPoly_single,
            BoolMonomial.toPoly_one, mul_one, map_mul, eval_C, Int.cast_one,
            Finset.prod_pair hab.ne, Finset.prod_singleton, phpHoleAxiom_eq_mul,
            eval_posVar, eval_negVar]
          cases x (a, h₁) <;> cases x (b, h₁) <;> simp
        · intro i _ hne
          simp [c, Pi.single_eq_of_ne hne, intDecompPoly_zero]
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      · rw [Finset.sum_eq_single idx]
        · simp [c, intDecompCost_single]
        · intro i _ hne
          simp [c, Pi.single_eq_of_ne hne, intDecompCost_zero]
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    · -- Inductive step `k ≥ 2`: split `H` into `H₁` of size `m₁ = (k + 1) / 2` and `H₂ = H \ H₁`.
      have hk_ge2 : 2 ≤ k := by omega
      let m₁ : ℕ := (k + 1) / 2
      let m₂ : ℕ := k / 2
      have hm1_pos : 1 ≤ m₁ := by omega
      have hm2_pos : 1 ≤ m₂ := by omega
      have hm1_lt : m₁ < k := by omega
      have hm2_lt : m₂ < k := by omega
      have hm_add : m₁ + m₂ = k := by omega
      obtain ⟨H₁, hH₁sub, hH₁card⟩ := Finset.exists_subset_card_eq (show m₁ ≤ H.card by omega)
      let H₂ : Finset (Fin n) := H \ H₁
      have hdisjH : Disjoint H₁ H₂ := Finset.disjoint_sdiff
      have hunionH : H₁ ∪ H₂ = H := Finset.union_sdiff_of_subset hH₁sub
      have hH₂card : H₂.card = m₂ := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.2 hH₁sub, hH, hH₁card]
        omega
      -- Construct a derivation `c_A` for each subset `A ∈ S.powerset`.
      have hbranch : ∀ A ∈ S.powerset,
          ∃ cA : Fin (phpAxiomList n).length → BoolMonomial (PHPVar n) →₀ ℤ,
            (∀ x : PHPVar n → Bool,
              eval (Literal.toPolyAssignment ℝ x)
                (∑ i, phpAxioms n i * intDecompPoly (cA i)) =
              (∏ a ∈ A, (1 - ∏ b ∈ H₁, eval (Literal.toPolyAssignment ℝ x) (negVar (a, b)))) *
              (∏ a ∈ S \ A,
                (∏ b ∈ H₁, eval (Literal.toPolyAssignment ℝ x) (negVar (a, b))) *
                (1 - ∏ b ∈ H₂, eval (Literal.toPolyAssignment ℝ x) (negVar (a, b))))) ∧
            (∑ i, intDecompCost (cA i)) ≤
              if m₁ + 1 ≤ A.card then 2 ^ m₂ * 2 ^ (5 * m₁) else 2 ^ m₁ * 2 ^ (5 * m₂) := by
        intro A hA
        have hAsub : A ⊆ S := Finset.mem_powerset.1 hA
        by_cases hbig : m₁ + 1 ≤ A.card
        · -- Case 1: `|A| ≥ m₁ + 1`; recurse on `A' ⊆ A` of size `m₁ + 1` and `H₁`.
          obtain ⟨A', hA'sub, hA'card⟩ := Finset.exists_subset_card_eq hbig
          obtain ⟨c₁, hc₁_eval, hc₁_cost⟩ := ih m₁ hm1_lt hm1_pos A' H₁ hA'card hH₁card
          let fRem : Fin (n + 1) → BoolMonomial (PHPVar n) →₀ ℤ := fun a ↦
            if a ∈ A then oneSubNegHoleDecomp n a H₁ else splitNegHoleDecomp n a H₁ H₂
          obtain ⟨dRem, hdRem_eval, hdRem_cost⟩ := exists_prod_intDecomp (S \ A') fRem
          refine ⟨fun i ↦ mulIntDecomp dRem (c₁ i), fun x ↦ ?_, ?_⟩
          · rw [map_sum]
            have hpull :
                ∑ i, eval (Literal.toPolyAssignment ℝ x)
                    (phpAxioms n i * intDecompPoly (mulIntDecomp dRem (c₁ i))) =
                  eval (Literal.toPolyAssignment ℝ x) (intDecompPoly dRem) *
                    eval (Literal.toPolyAssignment ℝ x)
                      (∑ i, phpAxioms n i * intDecompPoly (c₁ i)) := by
              rw [map_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [map_mul, map_mul, eval_intDecompPoly_mulIntDecomp]
              ring
            rw [hpull, hdRem_eval x, hc₁_eval x]
            have hsplitSA' : S \ A' = (A \ A') ∪ (S \ A) := by
              ext a
              simp only [Finset.mem_sdiff, Finset.mem_union]
              by_cases haS : a ∈ S <;> by_cases haA : a ∈ A <;> by_cases haA' : a ∈ A'
              all_goals simp only [haS, haA, haA', and_true, and_false,
                not_true_eq_false, not_false_eq_true, or_true, or_false, iff_self, false_iff]
              · exact False.elim (haA (hA'sub haA'))
              · exact False.elim (haS (hAsub haA))
            have hdisjRem : Disjoint (A \ A') (S \ A) := by
              rw [Finset.disjoint_left]
              intro a ha1 ha2
              exact (Finset.mem_sdiff.1 ha2).2 (Finset.mem_sdiff.1 ha1).1
            rw [hsplitSA', Finset.prod_union hdisjRem]
            have hp1 : ∏ a ∈ A \ A', eval (Literal.toPolyAssignment ℝ x) (intDecompPoly (fRem a)) =
                ∏ a ∈ A \ A',
                  (1 - ∏ b ∈ H₁, eval (Literal.toPolyAssignment ℝ x) (negVar (a, b))) := by
              refine Finset.prod_congr rfl fun a ha ↦ ?_
              simp [fRem, (Finset.mem_sdiff.1 ha).1, eval_oneSubNegHoleDecomp]
            have hp2 : ∏ a ∈ S \ A, eval (Literal.toPolyAssignment ℝ x) (intDecompPoly (fRem a)) =
                ∏ a ∈ S \ A,
                  (∏ b ∈ H₁, eval (Literal.toPolyAssignment ℝ x) (negVar (a, b))) *
                  (1 - ∏ b ∈ H₂, eval (Literal.toPolyAssignment ℝ x) (negVar (a, b))) := by
              refine Finset.prod_congr rfl fun a ha ↦ ?_
              simp [fRem, (Finset.mem_sdiff.1 ha).2, eval_splitNegHoleDecomp a hdisjH]
            rw [hp1, hp2]
            have hAunion : A' ∪ (A \ A') = A := Finset.union_sdiff_of_subset hA'sub
            have hAprod :
                (∏ a ∈ A, (1 - ∏ b ∈ H₁, eval (Literal.toPolyAssignment ℝ x) (negVar (a, b)))) =
                (∏ a ∈ A', (1 - ∏ b ∈ H₁, eval (Literal.toPolyAssignment ℝ x) (negVar (a, b)))) *
                (∏ a ∈ A \ A',
                  (1 - ∏ b ∈ H₁, eval (Literal.toPolyAssignment ℝ x) (negVar (a, b)))) := by
              conv_lhs => rw [← hAunion]
              exact Finset.prod_union Finset.disjoint_sdiff
            rw [hAprod]
            ring
          · simp only [hbig, ↓reduceIte]
            have hcardRem : (S \ A').card = m₂ := by
              have hsubS : A' ⊆ S := hA'sub.trans hAsub
              rw [Finset.card_sdiff, Finset.inter_eq_left.2 hsubS, hS, hA'card]
              omega
            have hdle : intDecompCost dRem ≤ 2 ^ m₂ := by
              refine hdRem_cost.trans ?_
              calc
                ∏ a ∈ S \ A', intDecompCost (fRem a)
                    ≤ ∏ _ ∈ S \ A', (2 : ℕ) := Finset.prod_le_prod fun a _ ↦ by
                      simp only [fRem]
                      split_ifs
                      · exact cost_oneSubNegHoleDecomp_le n a H₁
                      · exact cost_splitNegHoleDecomp_le n a H₁ H₂
                _ = 2 ^ m₂ := by rw [Finset.prod_const, hcardRem]
            calc
              ∑ i, intDecompCost (mulIntDecomp dRem (c₁ i))
                  ≤ ∑ i, intDecompCost dRem * intDecompCost (c₁ i) :=
                    Finset.sum_le_sum fun i _ ↦ intDecompCost_mulIntDecomp_le _ _
              _ = intDecompCost dRem * ∑ i, intDecompCost (c₁ i) := (Finset.mul_sum _ _ _).symm
              _ ≤ 2 ^ m₂ * 2 ^ (5 * m₁) := Nat.mul_le_mul hdle hc₁_cost
        · -- Case 2: `|A| ≤ m₁`, so `|S \ A| ≥ m₂ + 1`; recurse on `A'' ⊆ S \ A` and `H₂`.
          have hSAcard : m₂ + 1 ≤ (S \ A).card := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.2 hAsub, hS]
            omega
          obtain ⟨A'', hA''sub, hA''card⟩ := Finset.exists_subset_card_eq hSAcard
          obtain ⟨c₂, hc₂_eval, hc₂_cost⟩ := ih m₂ hm2_lt hm2_pos A'' H₂ hA''card hH₂card
          let fRem : Fin (n + 1) → BoolMonomial (PHPVar n) →₀ ℤ := fun a ↦
            if a ∈ A then oneSubNegHoleDecomp n a H₁ else splitNegHoleDecomp n a H₁ H₂
          obtain ⟨dRem, hdRem_eval, hdRem_cost⟩ := exists_prod_intDecomp (S \ A'') fRem
          let mU1 : BoolMonomial (PHPVar n) :=
            ⟨∅, A''.biUnion fun a ↦ H₁.image fun b ↦ (a, b), Finset.disjoint_empty_left _⟩
          have hmU1_eval (x : PHPVar n → Bool) :
              eval (Literal.toPolyAssignment ℝ x) (mU1.toPoly ℝ) =
                ∏ a ∈ A'', ∏ b ∈ H₁, eval (Literal.toPolyAssignment ℝ x) (negVar (a, b)) := by
            rw [BoolMonomial.toPoly_eq_prod]
            simp only [mU1, Finset.prod_empty, one_mul, map_prod]
            rw [Finset.prod_biUnion]
            · refine Finset.prod_congr rfl fun a _ ↦ ?_
              rw [Finset.prod_image (fun b₁ _ b₂ _ h ↦ (Prod.mk.inj h).2)]
              rfl
            · intro a₁ _ a₂ _ hne
              change Disjoint (H₁.image fun b ↦ (a₁, b)) (H₁.image fun b ↦ (a₂, b))
              rw [Finset.disjoint_left]
              intro p hp1 hp2
              rcases Finset.mem_image.1 hp1 with ⟨b₁, _, rfl⟩
              rcases Finset.mem_image.1 hp2 with ⟨b₂, _, heq⟩
              exact hne (Prod.mk.inj heq).1.symm
          let dAll : BoolMonomial (PHPVar n) →₀ ℤ := mulByMonomial mU1 dRem
          refine ⟨fun i ↦ mulIntDecomp dAll (c₂ i), fun x ↦ ?_, ?_⟩
          · rw [map_sum]
            have hpull :
                ∑ i, eval (Literal.toPolyAssignment ℝ x)
                    (phpAxioms n i * intDecompPoly (mulIntDecomp dAll (c₂ i))) =
                  eval (Literal.toPolyAssignment ℝ x) (intDecompPoly dAll) *
                    eval (Literal.toPolyAssignment ℝ x)
                      (∑ i, phpAxioms n i * intDecompPoly (c₂ i)) := by
              rw [map_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [map_mul, map_mul, eval_intDecompPoly_mulIntDecomp]
              ring
            rw [hpull, eval_intDecompPoly_mulByMonomial, hmU1_eval x, hdRem_eval x, hc₂_eval x]
            have hdisjAA'' : Disjoint A A'' :=
              Finset.disjoint_of_subset_right hA''sub Finset.disjoint_sdiff
            have hA''subS : A'' ⊆ S := hA''sub.trans Finset.sdiff_subset
            have hsplitSA'' : S \ A'' = A ∪ ((S \ A) \ A'') := by
              ext a
              simp only [Finset.mem_sdiff, Finset.mem_union]
              by_cases haS : a ∈ S <;> by_cases haA : a ∈ A <;> by_cases haA'' : a ∈ A''
              all_goals simp only [haS, haA, haA'', and_true, and_false,
                not_true_eq_false, not_false_eq_true, or_true, or_false, iff_self, false_iff]
              · exact False.elim (Finset.disjoint_left.1 hdisjAA'' haA haA'')
              · exact False.elim (haS (hAsub haA))
              · exact False.elim (haS (hAsub haA))
            have hdisjRem : Disjoint A ((S \ A) \ A'') :=
              Finset.disjoint_of_subset_right Finset.sdiff_subset Finset.disjoint_sdiff
            rw [hsplitSA'', Finset.prod_union hdisjRem]
            have hp1 : ∏ a ∈ A, eval (Literal.toPolyAssignment ℝ x) (intDecompPoly (fRem a)) =
                ∏ a ∈ A, (1 - ∏ b ∈ H₁, eval (Literal.toPolyAssignment ℝ x) (negVar (a, b))) := by
              refine Finset.prod_congr rfl fun a ha ↦ ?_
              simp [fRem, ha, eval_oneSubNegHoleDecomp]
            have hp2 : ∏ a ∈ (S \ A) \ A'',
                  eval (Literal.toPolyAssignment ℝ x) (intDecompPoly (fRem a)) =
                ∏ a ∈ (S \ A) \ A'',
                  (∏ b ∈ H₁, eval (Literal.toPolyAssignment ℝ x) (negVar (a, b))) *
                  (1 - ∏ b ∈ H₂, eval (Literal.toPolyAssignment ℝ x) (negVar (a, b))) := by
              refine Finset.prod_congr rfl fun a ha ↦ ?_
              have hnotA : a ∉ A := (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 ha).1).2
              simp [fRem, hnotA, eval_splitNegHoleDecomp a hdisjH]
            rw [hp1, hp2]
            have hSAunion : A'' ∪ ((S \ A) \ A'') = S \ A :=
              Finset.union_sdiff_of_subset hA''sub
            have hSAprod :
                ∏ a ∈ S \ A,
                  (∏ b ∈ H₁, eval (Literal.toPolyAssignment ℝ x) (negVar (a, b))) *
                  (1 - ∏ b ∈ H₂, eval (Literal.toPolyAssignment ℝ x) (negVar (a, b))) =
                (∏ a ∈ A'', ∏ b ∈ H₁, eval (Literal.toPolyAssignment ℝ x) (negVar (a, b))) *
                (∏ a ∈ A'', (1 - ∏ b ∈ H₂, eval (Literal.toPolyAssignment ℝ x) (negVar (a, b)))) *
                (∏ a ∈ (S \ A) \ A'',
                  (∏ b ∈ H₁, eval (Literal.toPolyAssignment ℝ x) (negVar (a, b))) *
                  (1 - ∏ b ∈ H₂, eval (Literal.toPolyAssignment ℝ x) (negVar (a, b)))) := by
              conv_lhs => rw [← hSAunion]
              rw [Finset.prod_union Finset.disjoint_sdiff, Finset.prod_mul_distrib]
            rw [hSAprod]
            ring
          · simp only [hbig, ↓reduceIte]
            have hA''subS : A'' ⊆ S := hA''sub.trans Finset.sdiff_subset
            have hcardRem : (S \ A'').card = m₁ := by
              rw [Finset.card_sdiff, Finset.inter_eq_left.2 hA''subS, hS, hA''card]
              omega
            have hdle : intDecompCost dAll ≤ 2 ^ m₁ := by
              refine (intDecompCost_mulByMonomial_le mU1 dRem).trans (hdRem_cost.trans ?_)
              calc
                ∏ a ∈ S \ A'', intDecompCost (fRem a)
                    ≤ ∏ _ ∈ S \ A'', (2 : ℕ) := Finset.prod_le_prod fun a _ ↦ by
                      simp only [fRem]
                      split_ifs
                      · exact cost_oneSubNegHoleDecomp_le n a H₁
                      · exact cost_splitNegHoleDecomp_le n a H₁ H₂
                _ = 2 ^ m₁ := by rw [Finset.prod_const, hcardRem]
            calc
              ∑ i, intDecompCost (mulIntDecomp dAll (c₂ i))
                  ≤ ∑ i, intDecompCost dAll * intDecompCost (c₂ i) :=
                    Finset.sum_le_sum fun i _ ↦ intDecompCost_mulIntDecomp_le _ _
              _ = intDecompCost dAll * ∑ i, intDecompCost (c₂ i) := (Finset.mul_sum _ _ _).symm
              _ ≤ 2 ^ m₁ * 2 ^ (5 * m₂) := Nat.mul_le_mul hdle hc₂_cost
      -- Sum `cA` over `A ∈ S.powerset`.
      choose cA hcA_eval hcA_cost using hbranch
      let cTot : Fin (phpAxiomList n).length → BoolMonomial (PHPVar n) →₀ ℤ := fun i ↦
        ∑ A ∈ S.powerset.attach, cA A.1 A.2 i
      refine ⟨cTot, fun x ↦ ?_, ?_⟩
      · -- Evaluation matches `∏ a ∈ S, (1 - ∏ b ∈ H, \bar{x}_{a, b})` via `Finset.prod_add`.
        have hsum_eval :
            eval (Literal.toPolyAssignment ℝ x)
                (∑ i, phpAxioms n i * intDecompPoly (cTot i)) =
              ∑ A ∈ S.powerset.attach,
                eval (Literal.toPolyAssignment ℝ x)
                  (∑ i, phpAxioms n i * intDecompPoly (cA A.1 A.2 i)) := by
          simp only [cTot, intDecompPoly_sum, Finset.mul_sum, map_sum]
          rw [Finset.sum_comm]
        rw [hsum_eval]
        have hstep :
            ∑ A ∈ S.powerset.attach,
                eval (Literal.toPolyAssignment ℝ x)
                  (∑ i, phpAxioms n i * intDecompPoly (cA A.1 A.2 i)) =
              ∑ A ∈ S.powerset,
                (∏ a ∈ A, (1 - ∏ b ∈ H₁, eval (Literal.toPolyAssignment ℝ x) (negVar (a, b)))) *
                (∏ a ∈ S \ A,
                  (∏ b ∈ H₁, eval (Literal.toPolyAssignment ℝ x) (negVar (a, b))) *
                  (1 - ∏ b ∈ H₂, eval (Literal.toPolyAssignment ℝ x) (negVar (a, b)))) := by
          rw [← Finset.sum_attach S.powerset]
          refine Finset.sum_congr rfl fun A _ ↦ hcA_eval A.1 A.2 x
        rw [hstep, ← Finset.prod_add]
        refine Finset.prod_congr rfl fun a _ ↦ ?_
        rw [← hunionH, Finset.prod_union hdisjH]
        ring
      · -- Cost bound `≤ 2 ^ (5 * k)` via even/odd case split.
        have hcost_sum :
            ∑ i, intDecompCost (cTot i) ≤
              ∑ A ∈ S.powerset,
                if m₁ + 1 ≤ A.card then 2 ^ m₂ * 2 ^ (5 * m₁) else 2 ^ m₁ * 2 ^ (5 * m₂) := by
          calc
            ∑ i, intDecompCost (cTot i)
                ≤ ∑ i, ∑ A ∈ S.powerset.attach, intDecompCost (cA A.1 A.2 i) :=
                  Finset.sum_le_sum fun i _ ↦ intDecompCost_sum_le _ _
            _ = ∑ A ∈ S.powerset.attach, ∑ i, intDecompCost (cA A.1 A.2 i) := Finset.sum_comm
            _ ≤ ∑ A ∈ S.powerset.attach,
                  (if m₁ + 1 ≤ A.1.card then 2 ^ m₂ * 2 ^ (5 * m₁)
                   else 2 ^ m₁ * 2 ^ (5 * m₂)) :=
                  Finset.sum_le_sum fun A _ ↦ hcA_cost A.1 A.2
            _ = _ := Finset.sum_attach S.powerset fun A ↦
                  if m₁ + 1 ≤ A.card then 2 ^ m₂ * 2 ^ (5 * m₁) else 2 ^ m₁ * 2 ^ (5 * m₂)
        refine hcost_sum.trans ?_
        rcases Nat.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
        · -- Even `k = 2 * t`, `t ≥ 1`: `m₁ = m₂ = t`.
          have ht1 : 1 ≤ t := by omega
          have hm1t : m₁ = t := by omega
          have hm2t : m₂ = t := by omega
          rw [hm1t, hm2t]
          simp only [ite_self, Finset.sum_const, Finset.card_powerset, hS, smul_eq_mul]
          have hkt : k = 2 * t := by omega
          rw [hkt]
          exact pow_two_recurrence_even ht1
        · -- Odd `k = 2 * t + 1`, `t ≥ 1`: `m₁ = t + 1`, `m₂ = t`.
          have ht1 : 1 ≤ t := by omega
          have hm1t : m₁ = t + 1 := by omega
          have hm2t : m₂ = t := by omega
          let big := S.powerset.filter fun A ↦ m₁ + 1 ≤ A.card
          let small := S.powerset.filter fun A ↦ ¬ m₁ + 1 ≤ A.card
          have hsplit :
              ∑ A ∈ S.powerset,
                (if m₁ + 1 ≤ A.card then 2 ^ m₂ * 2 ^ (5 * m₁) else 2 ^ m₁ * 2 ^ (5 * m₂)) =
              big.card * (2 ^ m₂ * 2 ^ (5 * m₁)) + small.card * (2 ^ m₁ * 2 ^ (5 * m₂)) := by
            rw [← Finset.sum_filter_add_sum_filter_not S.powerset (fun A ↦ m₁ + 1 ≤ A.card)]
            congr 1
            · trans ∑ _ ∈ big, (2 ^ m₂ * 2 ^ (5 * m₁))
              · exact Finset.sum_congr rfl fun A hA ↦ by simp [(Finset.mem_filter.1 hA).2]
              · rw [Finset.sum_const, smul_eq_mul]
            · trans ∑ _ ∈ small, (2 ^ m₁ * 2 ^ (5 * m₂))
              · exact Finset.sum_congr rfl fun A hA ↦ by simp [(Finset.mem_filter.1 hA).2]
              · rw [Finset.sum_const, smul_eq_mul]
          have hbig_le_small : big.card ≤ small.card := by
            refine Finset.card_le_card_of_injOn (fun A ↦ S \ A) (fun A hA ↦ ?_)
              (fun A₁ hA₁ A₂ hA₂ heq ↦ ?_)
            · rcases Finset.mem_filter.1 hA with ⟨hAp, hAcard⟩
              have hAsub : A ⊆ S := Finset.mem_powerset.1 hAp
              refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 Finset.sdiff_subset, ?_⟩
              rw [Finset.card_sdiff, Finset.inter_eq_left.2 hAsub, hS]
              omega
            · dsimp only at heq
              have h1 : A₁ ⊆ S := Finset.mem_powerset.1 (Finset.mem_filter.1 hA₁).1
              have h2 : A₂ ⊆ S := Finset.mem_powerset.1 (Finset.mem_filter.1 hA₂).1
              have h1' : S \ (S \ A₁) = A₁ := Finset.sdiff_sdiff_eq_self h1
              have h2' : S \ (S \ A₂) = A₂ := Finset.sdiff_sdiff_eq_self h2
              rw [← h1', ← h2', heq]
          have htot : big.card + small.card = 2 ^ (2 * t + 2) := by
            have := Finset.sum_filter_add_sum_filter_not S.powerset
              (fun A ↦ m₁ + 1 ≤ A.card) (fun _ ↦ (1 : ℕ))
            simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_powerset, hS, ht] at this
            simpa [big, small, show 2 * t + 1 + 1 = 2 * t + 2 by omega] using this
          have hbig_card : big.card ≤ 2 ^ (2 * t + 1) := by
            have hpow : 2 ^ (2 * t + 2) = 2 * 2 ^ (2 * t + 1) := by
              rw [show 2 * t + 2 = (2 * t + 1) + 1 by omega, pow_succ, mul_comm]
            omega
          have hsmall_card : small.card ≤ 2 ^ (2 * t + 2) := by omega
          rw [hsplit, hm1t, hm2t, ht]
          calc
            big.card * (2 ^ t * 2 ^ (5 * (t + 1))) + small.card * (2 ^ (t + 1) * 2 ^ (5 * t))
                ≤ 2 ^ (2 * t + 1) * (2 ^ t * 2 ^ (5 * (t + 1))) +
                    2 ^ (2 * t + 2) * (2 ^ (t + 1) * 2 ^ (5 * t)) :=
                  Nat.add_le_add (Nat.mul_le_mul_right _ hbig_card)
                    (Nat.mul_le_mul_right _ hsmall_card)
            _ ≤ 2 ^ (5 * (2 * t + 1)) := pow_two_recurrence_odd ht1

private theorem telescoping_prod_identity {R : Type*} [CommRing R] (m : ℕ) (u : Fin m → R) :
    (∏ a : Fin m, (1 - u a)) +
      ∑ j : Fin m, u j * (∏ a ∈ Finset.univ.filter (· < j), (1 - u a)) = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    have hlast : Finset.univ.filter (· < Fin.last m) =
        Finset.univ.image Fin.castSucc := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hlt
        exact ⟨⟨a.val, hlt⟩, Fin.ext rfl⟩
      · rintro ⟨b, rfl⟩
        exact b.isLt
    have hcast (j : Fin m) : Finset.univ.filter (· < j.castSucc) =
        (Finset.univ.filter (· < j)).image Fin.castSucc := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hlt
        exact ⟨⟨a.val, lt_trans hlt j.isLt⟩, hlt, Fin.ext rfl⟩
      · rintro ⟨b, hbj, rfl⟩
        exact hbj
    have hprod_last :
        ∏ a ∈ Finset.univ.filter (· < Fin.last m), (1 - u a) =
          ∏ a : Fin m, (1 - u a.castSucc) := by
      rw [hlast, Finset.prod_image (fun a _ b _ h ↦ Fin.castSucc_injective m h)]
    have hsum_cast :
        ∑ j : Fin m, u j.castSucc * ∏ a ∈ Finset.univ.filter (· < j.castSucc), (1 - u a) =
          ∑ j : Fin m, u j.castSucc * ∏ a ∈ Finset.univ.filter (· < j), (1 - u a.castSucc) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hcast j, Finset.prod_image (fun a _ b _ h ↦ Fin.castSucc_injective m h)]
    rw [hprod_last, hsum_cast]
    have hih := ih (fun a ↦ u a.castSucc)
    calc
      (∏ i : Fin m, (1 - u i.castSucc)) * (1 - u (Fin.last m)) +
          ((∑ j : Fin m, u j.castSucc * ∏ a ∈ Finset.univ.filter (· < j), (1 - u a.castSucc)) +
            u (Fin.last m) * ∏ a : Fin m, (1 - u a.castSucc))
          = (∏ a : Fin m, (1 - u a.castSucc)) +
              ∑ j : Fin m, u j.castSucc *
                ∏ a ∈ Finset.univ.filter (· < j), (1 - u a.castSucc) := by ring
      _ = 1 := hih

/-- **Theorem 29**: for all `n : ℕ`, there exists a unary Nullstellensatz proof of `PHP_n`
(`phpAxioms n`) with unary size at most `2 ^ (5 * (n + 1))`. -/
theorem theorem29_php_unary_upper_bound (n : ℕ) :
    ∃ P : UnaryNSProof (PHPVar n) (phpAxioms n), P.unarySize ≤ 2 ^ (5 * (n + 1)) := by
  by_cases hn0 : n = 0
  · subst hn0
    have hmem : phpPigeonAxiom 0 0 ∈ phpAxiomList 0 :=
      mem_phpAxiomList_iff.2 (Or.inl ⟨0, rfl⟩)
    obtain ⟨idx, hidx⟩ := exists_phpAxioms_eq_of_mem hmem
    let c : Fin (phpAxiomList 0).length → BoolMonomial (PHPVar 0) →₀ ℤ :=
      Pi.single idx (Finsupp.single BoolMonomial.one 1)
    have heval : ∀ x : PHPVar 0 → Bool,
        eval (Literal.toPolyAssignment ℝ x)
          (∑ i, phpAxioms 0 i * ((c i).sum fun r k ↦ C (k : ℝ) * r.toPoly ℝ)) = 1 := by
      intro x
      rw [map_sum, Finset.sum_eq_single idx]
      · simp [c, hidx, phpPigeonAxiom_eq_prod]
      · intro i _ hne
        simp [c, Pi.single_eq_of_ne hne]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    obtain ⟨P, hPc⟩ := exists_unaryNSProof_of_eval_eq_one c heval
    refine ⟨P, ?_⟩
    rw [UnaryNSProof.unarySize_eq_sum, hPc, Finset.sum_eq_single idx]
    · simp [c]
    · intro i _ hne
      simp [c, Pi.single_eq_of_ne hne]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  · have hn1 : 1 ≤ n := by omega
    obtain ⟨cHole, hcHole_eval, hcHole_cost⟩ :=
      exists_hole_deriv_of_card_eq n n hn1 Finset.univ Finset.univ (by simp) (by simp)
    -- Build the telescoping multipliers for the `n + 1` pigeon axioms.
    have hpig : ∀ j : Fin (n + 1),
        ∃ (idx : Fin (phpAxiomList n).length) (d : BoolMonomial (PHPVar n) →₀ ℤ),
          phpAxioms n idx = phpPigeonAxiom n j ∧
          (∀ x : PHPVar n → Bool,
            eval (Literal.toPolyAssignment ℝ x) (intDecompPoly d) =
              ∏ a ∈ Finset.univ.filter (· < j),
                (1 - eval (Literal.toPolyAssignment ℝ x) (phpPigeonAxiom n a))) ∧
          intDecompCost d ≤ 2 ^ j.val := by
      intro j
      have hmem : phpPigeonAxiom n j ∈ phpAxiomList n :=
        mem_phpAxiomList_iff.2 (Or.inl ⟨j, rfl⟩)
      obtain ⟨idx, hidx⟩ := exists_phpAxioms_eq_of_mem hmem
      obtain ⟨d, hd_eval, hd_cost⟩ :=
        exists_prod_intDecomp (Finset.univ.filter (· < j))
          (fun a ↦ oneSubNegHoleDecomp n a Finset.univ)
      refine ⟨idx, d, hidx, fun x ↦ ?_, ?_⟩
      · rw [hd_eval x]
        refine Finset.prod_congr rfl fun a _ ↦ ?_
        rw [eval_oneSubNegHoleDecomp, phpPigeonAxiom_eq_prod, map_prod]
      · refine hd_cost.trans ?_
        have hcard : (Finset.univ.filter (· < j)).card = j.val := by
          have heq : Finset.univ.filter (· < j) =
              (Finset.range j.val).attach.image
                (fun k ↦ ⟨k.1, lt_trans (Finset.mem_range.1 k.2) j.isLt⟩) := by
            ext a
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, Subtype.exists, Finset.mem_range]
            constructor
            · intro hlt; exact ⟨a.val, hlt, Fin.ext rfl⟩
            · rintro ⟨k, hkj, rfl⟩; exact hkj
          rw [heq, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (congrArg Fin.val h)),
            Finset.card_attach, Finset.card_range]
        calc
          ∏ a ∈ Finset.univ.filter (· < j), intDecompCost (oneSubNegHoleDecomp n a Finset.univ)
              ≤ ∏ _ ∈ Finset.univ.filter (· < j), (2 : ℕ) :=
                Finset.prod_le_prod fun a _ ↦ cost_oneSubNegHoleDecomp_le n a Finset.univ
          _ = 2 ^ j.val := by rw [Finset.prod_const, hcard]
    choose pIdx pD hpIdx hpD_eval hpD_cost using hpig
    let singlePig (j : Fin (n + 1)) :
        Fin (phpAxiomList n).length → BoolMonomial (PHPVar n) →₀ ℤ :=
      Pi.single (pIdx j) (pD j)
    let cTot : Fin (phpAxiomList n).length → BoolMonomial (PHPVar n) →₀ ℤ := fun i ↦
      cHole i + ∑ j : Fin (n + 1), singlePig j i
    have heval : ∀ x : PHPVar n → Bool,
        eval (Literal.toPolyAssignment ℝ x)
          (∑ i, phpAxioms n i * ((cTot i).sum fun r k ↦ C (k : ℝ) * r.toPoly ℝ)) = 1 := by
      intro x
      have hdecomp :
          eval (Literal.toPolyAssignment ℝ x)
              (∑ i, phpAxioms n i * intDecompPoly (cTot i)) =
            eval (Literal.toPolyAssignment ℝ x)
              (∑ i, phpAxioms n i * intDecompPoly (cHole i)) +
            ∑ j : Fin (n + 1),
              eval (Literal.toPolyAssignment ℝ x) (phpPigeonAxiom n j) *
                eval (Literal.toPolyAssignment ℝ x) (intDecompPoly (pD j)) := by
        simp only [cTot, intDecompPoly_add, intDecompPoly_sum, mul_add, Finset.mul_sum,
          Finset.sum_add_distrib, map_add, map_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_eq_single (pIdx j)]
        · rw [show singlePig j (pIdx j) = pD j from Pi.single_eq_same _ _, hpIdx j, map_mul]
        · intro i _ hne
          rw [show singlePig j i = 0 from Pi.single_eq_of_ne hne _, intDecompPoly_zero, mul_zero,
            map_zero]
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      change eval (Literal.toPolyAssignment ℝ x)
        (∑ i, phpAxioms n i * intDecompPoly (cTot i)) = 1
      rw [hdecomp, hcHole_eval x]
      have hprod_eq :
          ∏ a : Fin (n + 1),
              (1 - ∏ b : Fin n, eval (Literal.toPolyAssignment ℝ x) (negVar (a, b))) =
            ∏ a : Fin (n + 1),
              (1 - eval (Literal.toPolyAssignment ℝ x) (phpPigeonAxiom n a)) := by
        refine Finset.prod_congr rfl fun a _ ↦ ?_
        rw [phpPigeonAxiom_eq_prod, map_prod]
      rw [hprod_eq]
      simp_rw [hpD_eval]
      exact telescoping_prod_identity (n + 1)
        (fun a ↦ eval (Literal.toPolyAssignment ℝ x) (phpPigeonAxiom n a))
    obtain ⟨P, hPc⟩ := exists_unaryNSProof_of_eval_eq_one cTot heval
    refine ⟨P, ?_⟩
    have hcost_bound : ∑ i, intDecompCost (cTot i) ≤ 2 ^ (5 * (n + 1)) := by
      have h1 : ∑ i, intDecompCost (cTot i) ≤
          (∑ i, intDecompCost (cHole i)) +
            ∑ j : Fin (n + 1), intDecompCost (pD j) := by
        calc
          ∑ i, intDecompCost (cTot i)
              ≤ ∑ i, (intDecompCost (cHole i) +
                  ∑ j : Fin (n + 1), intDecompCost (singlePig j i)) :=
                Finset.sum_le_sum fun i _ ↦
                  (intDecompCost_add_le _ _).trans
                    (Nat.add_le_add_left (intDecompCost_sum_le _ _) _)
          _ = (∑ i, intDecompCost (cHole i)) +
                ∑ i, ∑ j : Fin (n + 1), intDecompCost (singlePig j i) :=
                Finset.sum_add_distrib
          _ = (∑ i, intDecompCost (cHole i)) +
                ∑ j : Fin (n + 1), ∑ i, intDecompCost (singlePig j i) := by
                rw [Finset.sum_comm]
          _ = (∑ i, intDecompCost (cHole i)) + ∑ j : Fin (n + 1), intDecompCost (pD j) := by
                congr 1
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [Finset.sum_eq_single (pIdx j)]
                · rw [show singlePig j (pIdx j) = pD j from Pi.single_eq_same _ _]
                · intro i _ hne
                  rw [show singlePig j i = 0 from Pi.single_eq_of_ne hne _, intDecompCost_zero]
                · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      have h2 : ∑ j : Fin (n + 1), intDecompCost (pD j) ≤ 2 ^ (n + 1) := by
        have hgeom : ∀ m : ℕ, ∑ k ∈ Finset.range m, 2 ^ k + 1 = 2 ^ m := by
          intro m
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [Finset.sum_range_succ, pow_succ]
            omega
        calc
          ∑ j : Fin (n + 1), intDecompCost (pD j)
              ≤ ∑ j : Fin (n + 1), 2 ^ j.val := Finset.sum_le_sum fun j _ ↦ hpD_cost j
          _ = ∑ k ∈ Finset.range (n + 1), 2 ^ k := Fin.sum_univ_eq_sum_range (fun k ↦ 2 ^ k) (n + 1)
          _ ≤ 2 ^ (n + 1) := by have := hgeom (n + 1); omega
      have h3 : 2 ^ (5 * n) + 2 ^ (n + 1) ≤ 2 ^ (5 * (n + 1)) := by
        have hle1 : 2 ^ (n + 1) ≤ 2 ^ (5 * n) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        have hle2 : 2 ^ (5 * n) + 2 ^ (5 * n) = 2 ^ (5 * n + 1) := by
          rw [pow_succ]; omega
        have hle3 : 2 ^ (5 * n + 1) ≤ 2 ^ (5 * (n + 1)) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        omega
      omega
    rw [UnaryNSProof.unarySize_eq_sum, hPc]
    exact hcost_bound

/-- **Theorem 2**: for all `n : ℕ` (in particular all `n ≥ 1`), there exists a Nullstellensatz
proof of `PHP_n` with total coefficient size at most `2 ^ (5 * (n + 1))`. -/
theorem theorem2_php_upper_bound (n : ℕ) :
    ∃ P : NSProof (PHPVar n) (phpAxioms n), P.totalCoeffSize ≤ (2 : ℝ) ^ (5 * (n + 1)) := by
  obtain ⟨U, hU⟩ := theorem29_php_unary_upper_bound n
  refine ⟨U.toNSProof, U.totalCoeffSize_toNSProof_le.trans ?_⟩
  exact_mod_cast hU

end Papers.lipics_icalp_2024_117
