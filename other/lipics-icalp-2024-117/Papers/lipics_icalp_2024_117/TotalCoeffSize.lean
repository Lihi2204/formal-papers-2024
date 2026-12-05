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

public import CslibFrontier.Logics.Propositional.Algebraic.CNF.PCR
public import CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.Combination
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Data.Fintype.Powerset
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Total Coefficient Size of Boolean Nullstellensatz Proofs

This module formalizes Section 2 of *Bounds on the Total Coefficient Size of Nullstellensatz
Proofs of the Pigeonhole Principle* (`lipics-icalp-2024-117`,
`doi:10.4230/LIPIcs.ICALP.2024.117`):

- **Definitions 5–6**: Twin variables `x_i, \bar{x}_i` (reusing `Cslib.Logic.PL.Literal`,
  `Cslib.Logic.PL.Algebraic.boolAxiom`, and `Cslib.Logic.PL.PCR.complementAxiom`) and Boolean
  monomials (`BoolMonomial`).
- **Definition 7**: Total coefficient size `totalCoeffSize` (`T(f)`) of a polynomial on Boolean
  variables, together with its worked 2-variable example `T(1 - x₁ - x₂ + 2 x₁ x₂) = 2`.
- **Definitions 8–9 & Remark 10**: Axiom weakenings (`IsWeakening`), Nullstellensatz proofs
  (`NSProof`), unary Nullstellensatz proofs (`UnaryNSProof`), monomial size
  (`NSProof.monomialSize`), bridge to `Cslib.Logic.PL.NS.IsProof`, and equivalence with
  Boolean-cube polynomial identities via the Combinatorial Nullstellensatz.
- **Example 11**: The 2-variable system `1 - x₁ = 0, 1 - x₂ = 0, x₁ x₂ = 0` with optimal family
  parameterized by `a ∈ [0, 1]` and minimum total coefficient size `3`.
- **Proposition 12**: Weak LP duality for Nullstellensatz total coefficient size.
-/

public section

namespace Papers.lipics_icalp_2024_117

open MvPolynomial Cslib.Logic.PL

/-! ### Definitions 5–6: Twin variables and Boolean monomials -/

/-- The positive variable polynomial `x_v` in the twin-variable ring `MvPolynomial (Literal V) R`
(Definition 5). -/
@[expose] noncomputable def posVar {V R : Type*} [CommSemiring R] (v : V) :
    MvPolynomial (Literal V) R :=
  X (v, true)

/-- The twin (negated) variable polynomial `\bar{x}_v` in `MvPolynomial (Literal V) R`, linked to
`posVar v` by `PCR.complementAxiom v = x_v + \bar{x}_v - 1` (Definition 5). -/
@[expose] noncomputable def negVar {V R : Type*} [CommSemiring R] (v : V) :
    MvPolynomial (Literal V) R :=
  X (v, false)

theorem posVar_eq_X {V R : Type*} [CommSemiring R] (v : V) :
    (posVar v : MvPolynomial (Literal V) R) = X (v, true) := rfl

theorem negVar_eq_X {V R : Type*} [CommSemiring R] (v : V) :
    (negVar v : MvPolynomial (Literal V) R) = X (v, false) := rfl

@[simp]
theorem eval_posVar {V R : Type*} [CommSemiring R] (x : V → Bool) (v : V) :
    eval (Literal.toPolyAssignment R x) (posVar v) = if x v then 1 else 0 := by
  cases hx : x v <;> simp [posVar, hx]

@[simp]
theorem eval_negVar {V R : Type*} [CommSemiring R] (x : V → Bool) (v : V) :
    eval (Literal.toPolyAssignment R x) (negVar v) = if x v then 0 else 1 := by
  cases hx : x v <;> simp [negVar, hx]

/-- A Boolean monomial `(\prod_{i ∈ pos} x_i) (\prod_{j ∈ neg} \bar{x}_j)` for disjoint finite
sets `pos, neg` of variables (Definition 6). -/
@[ext]
structure BoolMonomial (V : Type*) where
  /-- Variables appearing positively (`x_i`). -/
  pos : Finset V
  /-- Variables appearing negatively (`\bar{x}_j`). -/
  neg : Finset V
  /-- The positive and negative variable sets are disjoint. -/
  disjoint : Disjoint pos neg

namespace BoolMonomial

variable {V : Type*}

/-- The empty Boolean monomial representing `1`. -/
@[expose] def one : BoolMonomial V :=
  ⟨∅, ∅, Finset.disjoint_empty_left _⟩

instance : Inhabited (BoolMonomial V) := ⟨one⟩

/-- The single-variable positive Boolean monomial `x_v`. -/
@[expose] def ofPos (v : V) : BoolMonomial V :=
  ⟨{v}, ∅, Finset.disjoint_empty_right _⟩

/-- The single-variable negative Boolean monomial `\bar{x}_v`. -/
@[expose] def ofNeg (v : V) : BoolMonomial V :=
  ⟨∅, {v}, Finset.disjoint_empty_left _⟩

/-- The complete indicator Boolean monomial of a Boolean assignment `x : V → Bool`. -/
@[expose] def indicator [Fintype V] (x : V → Bool) : BoolMonomial V :=
  ⟨Finset.univ.filter (fun v ↦ x v = true), Finset.univ.filter (fun v ↦ x v = false),
    Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ by simp [h1] at h2⟩

/-- The polynomial `(\prod_{i ∈ m.pos} x_i) * (\prod_{j ∈ m.neg} \bar{x}_j)` represented by a
Boolean monomial `m` (Definition 6). -/
@[expose] noncomputable def toPoly (R : Type*) [CommSemiring R] (m : BoolMonomial V) :
    MvPolynomial (Literal V) R :=
  (∏ i ∈ m.pos, X (i, true)) * (∏ j ∈ m.neg, X (j, false))

/-- Boolean satisfaction predicate for a Boolean monomial at an assignment `x : V → Bool`. -/
@[expose] def satisfies (m : BoolMonomial V) (x : V → Bool) : Prop :=
  (∀ i ∈ m.pos, x i = true) ∧ (∀ j ∈ m.neg, x j = false)

instance instDecidableSatisfies (m : BoolMonomial V) (x : V → Bool) :
    Decidable (m.satisfies x) :=
  inferInstanceAs (Decidable ((∀ i ∈ m.pos, x i = true) ∧ (∀ j ∈ m.neg, x j = false)))

@[simp]
theorem pos_one : (one : BoolMonomial V).pos = ∅ := rfl

@[simp]
theorem neg_one : (one : BoolMonomial V).neg = ∅ := rfl

theorem toPoly_eq_prod (R : Type*) [CommSemiring R] (m : BoolMonomial V) :
    m.toPoly R = (∏ i ∈ m.pos, X (i, true)) * (∏ j ∈ m.neg, X (j, false)) := rfl

theorem satisfies_iff (m : BoolMonomial V) (x : V → Bool) :
    m.satisfies x ↔ (∀ i ∈ m.pos, x i = true) ∧ (∀ j ∈ m.neg, x j = false) := Iff.rfl

@[simp]
theorem toPoly_one (R : Type*) [CommSemiring R] :
    (one : BoolMonomial V).toPoly R = 1 := by
  simp [toPoly, one]

@[simp]
theorem toPoly_ofPos (R : Type*) [CommSemiring R] (v : V) :
    (ofPos v).toPoly R = X (v, true) := by
  simp [toPoly, ofPos]

@[simp]
theorem toPoly_ofNeg (R : Type*) [CommSemiring R] (v : V) :
    (ofNeg v).toPoly R = X (v, false) := by
  simp [toPoly, ofNeg]

@[simp]
theorem satisfies_one (x : V → Bool) : (one : BoolMonomial V).satisfies x := by
  simp [satisfies, one]

@[simp]
theorem satisfies_ofPos (v : V) (x : V → Bool) : (ofPos v).satisfies x ↔ x v = true := by
  simp [satisfies, ofPos]

@[simp]
theorem satisfies_ofNeg (v : V) (x : V → Bool) : (ofNeg v).satisfies x ↔ x v = false := by
  simp [satisfies, ofNeg]

/-- The indicator monomial of `x` is satisfied by `y` if and only if `y = x`. -/
theorem satisfies_indicator_iff [Fintype V] (x y : V → Bool) :
    (indicator x).satisfies y ↔ y = x := by
  constructor
  · rintro ⟨hpos, hneg⟩
    funext v
    cases hx : x v
    · exact hneg v (Finset.mem_filter.2 ⟨Finset.mem_univ v, hx⟩)
    · exact hpos v (Finset.mem_filter.2 ⟨Finset.mem_univ v, hx⟩)
  · rintro rfl
    exact ⟨fun i hi ↦ (Finset.mem_filter.1 hi).2, fun j hj ↦ (Finset.mem_filter.1 hj).2⟩

/-- Evaluation of a Boolean monomial polynomial at a Boolean assignment `x : V → Bool`. -/
theorem eval_toPoly (R : Type*) [CommSemiring R] (m : BoolMonomial V) (x : V → Bool) :
    eval (Literal.toPolyAssignment R x) (m.toPoly R) = if m.satisfies x then 1 else 0 := by
  rw [toPoly, map_mul, map_prod, map_prod]
  split_ifs with h
  · have h1 : ∏ i ∈ m.pos, eval (Literal.toPolyAssignment R x) (X (i, true)) = (1 : R) :=
      Finset.prod_eq_one fun i hi ↦ by simp [h.1 i hi]
    have h2 : ∏ j ∈ m.neg, eval (Literal.toPolyAssignment R x) (X (j, false)) = (1 : R) :=
      Finset.prod_eq_one fun j hj ↦ by simp [h.2 j hj]
    rw [h1, h2, mul_one]
  · simp only [satisfies, not_and_or, not_forall] at h
    rcases h with ⟨i, hi, hxi⟩ | ⟨j, hj, hxj⟩
    · have h0 : ∏ k ∈ m.pos, eval (Literal.toPolyAssignment R x) (X (k, true)) = (0 : R) :=
        Finset.prod_eq_zero hi (by cases hx : x i <;> simp_all)
      rw [h0, zero_mul]
    · have h0 : ∏ k ∈ m.neg, eval (Literal.toPolyAssignment R x) (X (k, false)) = (0 : R) :=
        Finset.prod_eq_zero hj (by cases hx : x j <;> simp_all)
      rw [h0, mul_zero]

/-- Product of two compatible Boolean monomials (no variable occurs positively in one and
negatively in the other). -/
@[expose] def mulCompatible [DecidableEq V] (m₁ m₂ : BoolMonomial V)
    (h₁₂ : Disjoint m₁.pos m₂.neg) (h₂₁ : Disjoint m₂.pos m₁.neg) : BoolMonomial V :=
  ⟨m₁.pos ∪ m₂.pos, m₁.neg ∪ m₂.neg,
    Finset.disjoint_union_left.2
      ⟨Finset.disjoint_union_right.2 ⟨m₁.disjoint, h₁₂⟩,
       Finset.disjoint_union_right.2 ⟨h₂₁, m₂.disjoint⟩⟩⟩

@[simp]
theorem pos_mulCompatible [DecidableEq V] (m₁ m₂ : BoolMonomial V)
    (h₁₂ : Disjoint m₁.pos m₂.neg) (h₂₁ : Disjoint m₂.pos m₁.neg) :
    (mulCompatible m₁ m₂ h₁₂ h₂₁).pos = m₁.pos ∪ m₂.pos := rfl

@[simp]
theorem neg_mulCompatible [DecidableEq V] (m₁ m₂ : BoolMonomial V)
    (h₁₂ : Disjoint m₁.pos m₂.neg) (h₂₁ : Disjoint m₂.pos m₁.neg) :
    (mulCompatible m₁ m₂ h₁₂ h₂₁).neg = m₁.neg ∪ m₂.neg := rfl

theorem satisfies_mulCompatible_iff [DecidableEq V] (m₁ m₂ : BoolMonomial V)
    (h₁₂ : Disjoint m₁.pos m₂.neg) (h₂₁ : Disjoint m₂.pos m₁.neg) (x : V → Bool) :
    (mulCompatible m₁ m₂ h₁₂ h₂₁).satisfies x ↔ m₁.satisfies x ∧ m₂.satisfies x := by
  simp only [satisfies, mulCompatible, Finset.mem_union, or_imp, forall_and]
  tauto

/-- When two Boolean monomials have completely disjoint variable supports, `mulCompatible`
corresponds literally to polynomial multiplication. -/
theorem toPoly_mulCompatible [DecidableEq V] (R : Type*) [CommSemiring R]
    (m₁ m₂ : BoolMonomial V) (hpos : Disjoint m₁.pos m₂.pos) (hneg : Disjoint m₁.neg m₂.neg)
    (h₁₂ : Disjoint m₁.pos m₂.neg) (h₂₁ : Disjoint m₂.pos m₁.neg) :
    (mulCompatible m₁ m₂ h₁₂ h₂₁).toPoly R = m₁.toPoly R * m₂.toPoly R := by
  simp only [toPoly, mulCompatible, Finset.prod_union hpos, Finset.prod_union hneg]
  ac_rfl

/-- Evaluation of `mulCompatible` equals the product of evaluations. -/
theorem eval_toPoly_mulCompatible [DecidableEq V] (R : Type*) [CommSemiring R]
    (m₁ m₂ : BoolMonomial V) (h₁₂ : Disjoint m₁.pos m₂.neg) (h₂₁ : Disjoint m₂.pos m₁.neg)
    (x : V → Bool) :
    eval (Literal.toPolyAssignment R x) ((mulCompatible m₁ m₂ h₁₂ h₂₁).toPoly R) =
      eval (Literal.toPolyAssignment R x) (m₁.toPoly R) *
        eval (Literal.toPolyAssignment R x) (m₂.toPoly R) := by
  rw [eval_toPoly, eval_toPoly, eval_toPoly]
  have hsat : (mulCompatible m₁ m₂ h₁₂ h₂₁).satisfies x ↔ m₁.satisfies x ∧ m₂.satisfies x := by
    simp only [satisfies, mulCompatible, Finset.mem_union, or_imp, forall_and]
    tauto
  by_cases h1 : m₁.satisfies x <;> by_cases h2 : m₂.satisfies x <;> simp [hsat, h1, h2]

end BoolMonomial

/-! ### Boolean-cube ideal membership via Combinatorial Nullstellensatz -/

section BooleanIdeal

variable {V : Type*}

private noncomputable def eliminateTwins :
    MvPolynomial (Literal V) ℝ →ₐ[ℝ] MvPolynomial V ℝ :=
  MvPolynomial.aeval fun l : Literal V ↦ if l.2 then X l.1 else 1 - X l.1

private noncomputable def liftPos :
    MvPolynomial V ℝ →ₐ[ℝ] MvPolynomial (Literal V) ℝ :=
  MvPolynomial.aeval fun v : V ↦ X (v, true)

private theorem eval_eliminateTwins (x : V → Bool) (p : MvPolynomial (Literal V) ℝ) :
    eval (fun v ↦ ((x v).toNat : ℝ)) (eliminateTwins p) =
      eval (Literal.toPolyAssignment ℝ x) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [eliminateTwins]
  | add p q hp hq => simp [hp, hq]
  | mul_X p l hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    rcases l with ⟨v, b⟩
    cases b <;> cases hx : x v <;> simp [eliminateTwins, hx]

private theorem sub_liftPos_eliminateTwins_mem_span (p : MvPolynomial (Literal V) ℝ) :
    p - liftPos (eliminateTwins p) ∈
      Ideal.span
        (Set.range (fun v : V ↦ (PCR.complementAxiom v : MvPolynomial (Literal V) ℝ))) := by
  set I := Ideal.span
    (Set.range (fun v : V ↦ (PCR.complementAxiom v : MvPolynomial (Literal V) ℝ)))
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp [eliminateTwins, liftPos]
  | add p q hp hq =>
    have heq : (p + q) - liftPos (eliminateTwins (p + q)) =
        (p - liftPos (eliminateTwins p)) + (q - liftPos (eliminateTwins q)) := by
      simp [map_add]
      ring
    rw [heq]
    exact I.add_mem hp hq
  | mul_X p l hp =>
    have hgen : X l - liftPos (eliminateTwins (X l)) ∈ I := by
      rcases l with ⟨v, b⟩
      cases b
      · have hmem : (PCR.complementAxiom v : MvPolynomial (Literal V) ℝ) ∈ I :=
          Ideal.subset_span ⟨v, rfl⟩
        have heq : (X (v, false) : MvPolynomial (Literal V) ℝ) -
            liftPos (eliminateTwins (X (v, false))) = PCR.complementAxiom v := by
          simp only [eliminateTwins, liftPos, PCR.complementAxiom, aeval_X, Bool.false_eq_true,
            ↓reduceIte, map_sub, map_one]
          ring
        rw [heq]
        exact hmem
      · simp [eliminateTwins, liftPos]
    have heq : p * X l - liftPos (eliminateTwins (p * X l)) =
        (p - liftPos (eliminateTwins p)) * X l +
          liftPos (eliminateTwins p) * (X l - liftPos (eliminateTwins (X l))) := by
      simp only [map_mul]
      ring
    rw [heq]
    exact I.add_mem (I.mul_mem_right _ hp) (I.mul_mem_left _ hgen)

private theorem mem_span_range_iff_exists_sum {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    (f : ι → R) (p : R) :
    p ∈ Ideal.span (Set.range f) ↔ ∃ g : ι → R, ∑ i, f i * g i = p := by
  classical
  constructor
  · intro hp
    rw [Ideal.mem_span_range_iff_exists_fun] at hp
    obtain ⟨g, hg⟩ := hp
    exact ⟨g, by simpa [mul_comm] using hg⟩
  · rintro ⟨g, rfl⟩
    exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)

/-- **Boolean-cube vanishing theorem**: a polynomial `p ∈ ℝ[x, \bar{x}]` vanishes on all Boolean
assignments (`Literal.toPolyAssignment ℝ x`) if and only if it belongs to the ideal generated by
the Boolean axioms `x_j^2 - x_j` and twin axioms `x_j + \bar{x}_j - 1`. -/
theorem forall_eval_eq_zero_iff_exists_bool_twin_comb [Fintype V]
    (p : MvPolynomial (Literal V) ℝ) :
    (∀ x : V → Bool, eval (Literal.toPolyAssignment ℝ x) p = 0) ↔
      ∃ (g h : V → MvPolynomial (Literal V) ℝ),
        p = ∑ j, Algebraic.boolAxiom (j, true) * g j + ∑ j, PCR.complementAxiom j * h j := by
  classical
  constructor
  · intro hp
    have hvan : ∀ z : V → ℝ, (∀ j, z j ∈ ({0, 1} : Finset ℝ)) →
        eval z (eliminateTwins p) = 0 := by
      intro z hz
      let x : V → Bool := fun j ↦ decide (z j = 1)
      have hzx : z = fun j ↦ ((x j).toNat : ℝ) := by
        funext j
        rcases (by simpa using hz j : z j = 0 ∨ z j = 1) with h0 | h1
        · simp [x, h0]
        · simp [x, h1]
      rw [hzx, eval_eliminateTwins]
      exact hp x
    obtain ⟨g₀, -, hg₀⟩ := MvPolynomial.combinatorial_nullstellensatz_exists_linearCombination
      (fun _ : V ↦ ({0, 1} : Finset ℝ)) (fun _ ↦ Finset.insert_nonempty _ _)
      (eliminateTwins p) hvan
    have hprod (j : V) :
        ∏ r ∈ ({0, 1} : Finset ℝ), (X j - C r : MvPolynomial V ℝ) = X j ^ 2 - X j := by
      rw [Finset.prod_pair zero_ne_one, C_0, C_1, sub_zero]
      ring
    simp only [hprod, Finsupp.linearCombination_apply, smul_eq_mul] at hg₀
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hg₀
    have hlift : liftPos (eliminateTwins p) =
        ∑ j, Algebraic.boolAxiom (j, true) * liftPos (g₀ j) := by
      rw [hg₀, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [liftPos, Algebraic.boolAxiom, map_mul, map_sub, map_pow, aeval_X]
      ring
    obtain ⟨h, hh⟩ := (mem_span_range_iff_exists_sum _ _).1 (sub_liftPos_eliminateTwins_mem_span p)
    refine ⟨fun j ↦ liftPos (g₀ j), h, ?_⟩
    calc
      p = liftPos (eliminateTwins p) + (p - liftPos (eliminateTwins p)) := by ring
      _ = ∑ j, Algebraic.boolAxiom (j, true) * liftPos (g₀ j) +
            ∑ j, PCR.complementAxiom j * h j := by rw [← hh, hlift]
  · rintro ⟨g, h, rfl⟩ x
    simp only [map_add, map_sum, map_mul, PCR.eval_complementAxiom, zero_mul,
      Finset.sum_const_zero, add_zero]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hb : eval (Literal.toPolyAssignment ℝ x)
        (Algebraic.boolAxiom (j, true) : MvPolynomial (Literal V) ℝ) = 0 := by
      cases hx : x j <;> simp [Algebraic.boolAxiom, hx]
    rw [hb, zero_mul]

end BooleanIdeal

/-! ### Definition 7: Total coefficient size `T(f)` -/

section TotalCoeffSize

variable {V : Type*}

/-- The polynomial formed by a finitely supported real linear combination of Boolean monomials. -/
@[expose] noncomputable def decompPoly (c : BoolMonomial V →₀ ℝ) :
    MvPolynomial (Literal V) ℝ :=
  c.sum fun m r ↦ C r * m.toPoly ℝ

/-- The L¹ cost `\sum_m |c_m|` of a Boolean monomial decomposition. -/
@[expose] noncomputable def decompCost (c : BoolMonomial V →₀ ℝ) : ℝ :=
  c.sum fun _ r ↦ |r|

/-- `c` is a valid Boolean monomial decomposition of `f` if `f` and `decompPoly c` agree on every
Boolean assignment (equivalently, modulo the Boolean and twin-variable axioms). -/
@[expose] def IsMonomialDecomp (f : MvPolynomial (Literal V) ℝ)
    (c : BoolMonomial V →₀ ℝ) : Prop :=
  ∀ x : V → Bool,
    eval (Literal.toPolyAssignment ℝ x) f =
      eval (Literal.toPolyAssignment ℝ x) (decompPoly c)

/-- Evaluation of `decompPoly c` at a Boolean assignment `x`. -/
theorem eval_decompPoly (c : BoolMonomial V →₀ ℝ) (x : V → Bool) :
    eval (Literal.toPolyAssignment ℝ x) (decompPoly c) =
      c.sum fun m r ↦ r * if m.satisfies x then 1 else 0 := by
  simp only [decompPoly, Finsupp.sum, map_sum, map_mul, eval_C, BoolMonomial.eval_toPoly]

/-- `decompCost c` is always nonnegative. -/
theorem decompCost_nonneg (c : BoolMonomial V →₀ ℝ) : 0 ≤ decompCost c :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

@[simp]
theorem decompPoly_zero : decompPoly (0 : BoolMonomial V →₀ ℝ) = 0 := by
  simp [decompPoly]

@[simp]
theorem decompCost_zero : decompCost (0 : BoolMonomial V →₀ ℝ) = 0 := by
  simp [decompCost]

@[simp]
theorem decompPoly_single (m : BoolMonomial V) (r : ℝ) :
    decompPoly (Finsupp.single m r) = C r * m.toPoly ℝ := by
  by_cases hr : r = 0
  · simp [hr, decompPoly]
  · simp [decompPoly, Finsupp.sum_single_index]

@[simp]
theorem decompCost_single (m : BoolMonomial V) (r : ℝ) :
    decompCost (Finsupp.single m r) = |r| := by
  by_cases hr : r = 0
  · simp [hr, decompCost]
  · simp [decompCost, Finsupp.sum_single_index]

theorem decompPoly_add (c₁ c₂ : BoolMonomial V →₀ ℝ) :
    decompPoly (c₁ + c₂) = decompPoly c₁ + decompPoly c₂ := by
  simp only [decompPoly]
  rw [Finsupp.sum_add_index']
  · intro m; simp
  · intro m r₁ r₂; simp [add_mul]

theorem decompCost_add_le (c₁ c₂ : BoolMonomial V →₀ ℝ) :
    decompCost (c₁ + c₂) ≤ decompCost c₁ + decompCost c₂ := by
  classical
  have hsub : (c₁ + c₂).support ⊆ c₁.support ∪ c₂.support := Finsupp.support_add
  calc
    decompCost (c₁ + c₂)
        = ∑ m ∈ c₁.support ∪ c₂.support, |c₁ m + c₂ m| := by
          rw [decompCost, Finsupp.sum]
          refine Finset.sum_subset hsub fun m _ hm ↦ ?_
          have h0 : (c₁ + c₂) m = 0 := Finsupp.notMem_support_iff.1 hm
          simpa [Finsupp.add_apply] using congrArg abs h0
    _ ≤ ∑ m ∈ c₁.support ∪ c₂.support, (|c₁ m| + |c₂ m|) :=
          Finset.sum_le_sum fun m _ ↦ abs_add_le _ _
    _ = (∑ m ∈ c₁.support ∪ c₂.support, |c₁ m|) + (∑ m ∈ c₁.support ∪ c₂.support, |c₂ m|) :=
          Finset.sum_add_distrib
    _ = decompCost c₁ + decompCost c₂ := by
          congr 1
          · rw [decompCost, Finsupp.sum]
            exact (Finset.sum_subset Finset.subset_union_left fun m _ hm ↦ by
              simp [Finsupp.notMem_support_iff.1 hm]).symm
          · rw [decompCost, Finsupp.sum]
            exact (Finset.sum_subset Finset.subset_union_right fun m _ hm ↦ by
              simp [Finsupp.notMem_support_iff.1 hm]).symm

theorem decompPoly_smul (a : ℝ) (c : BoolMonomial V →₀ ℝ) :
    decompPoly (a • c) = C a * decompPoly c := by
  simp only [decompPoly, Finsupp.sum, Finset.mul_sum]
  rw [Finset.sum_subset (Finsupp.support_smul (b := a) (g := c))
    (fun m _ hm ↦ by simp [Finsupp.notMem_support_iff.1 hm])]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]

theorem decompCost_smul (a : ℝ) (c : BoolMonomial V →₀ ℝ) :
    decompCost (a • c) = |a| * decompCost c := by
  simp only [decompCost, Finsupp.sum, Finset.mul_sum]
  rw [Finset.sum_subset (Finsupp.support_smul (b := a) (g := c))
    (fun m _ hm ↦ by simp [Finsupp.notMem_support_iff.1 hm])]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, abs_mul]

/-- Every polynomial on finitely many Boolean variables admits a Boolean monomial decomposition
(via indicator monomials). -/
theorem exists_isMonomialDecomp [Finite V] (f : MvPolynomial (Literal V) ℝ) :
    ∃ c : BoolMonomial V →₀ ℝ, IsMonomialDecomp f c := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  let c : BoolMonomial V →₀ ℝ :=
    ∑ y : V → Bool,
      Finsupp.single (BoolMonomial.indicator y) (eval (Literal.toPolyAssignment ℝ y) f)
  refine ⟨c, fun x ↦ ?_⟩
  have hpoly : decompPoly c =
      ∑ y : V → Bool, C (eval (Literal.toPolyAssignment ℝ y) f) *
        (BoolMonomial.indicator y).toPoly ℝ := by
    have hsum : ∀ (s : Finset (V → Bool)),
        decompPoly (∑ y ∈ s, Finsupp.single (BoolMonomial.indicator y)
          (eval (Literal.toPolyAssignment ℝ y) f)) =
        ∑ y ∈ s, C (eval (Literal.toPolyAssignment ℝ y) f) *
          (BoolMonomial.indicator y).toPoly ℝ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, decompPoly_add, decompPoly_single, ih, Finset.sum_insert ha]
    exact hsum Finset.univ
  rw [hpoly, map_sum]
  simp only [map_mul, eval_C, BoolMonomial.eval_toPoly, BoolMonomial.satisfies_indicator_iff,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hyx
    simp [Ne.symm hyx]
  · intro hx
    exact (hx (Finset.mem_univ x)).elim

/-- The **total coefficient size** `T(f)` of a polynomial `f` on Boolean variables: the infimum
of `\sum_m |c_m|` over all Boolean monomial decompositions of `f` (Definition 7). -/
noncomputable def totalCoeffSize (f : MvPolynomial (Literal V) ℝ) : ℝ :=
  sInf { s : ℝ | ∃ c : BoolMonomial V →₀ ℝ, IsMonomialDecomp f c ∧ s = decompCost c }

private theorem totalCoeffSize_set_nonempty [Finite V] (f : MvPolynomial (Literal V) ℝ) :
    { s : ℝ | ∃ c : BoolMonomial V →₀ ℝ, IsMonomialDecomp f c ∧ s = decompCost c }.Nonempty := by
  obtain ⟨c, hc⟩ := exists_isMonomialDecomp f
  exact ⟨decompCost c, c, hc, rfl⟩

private theorem totalCoeffSize_set_bddBelow (f : MvPolynomial (Literal V) ℝ) :
    BddBelow { s : ℝ | ∃ c : BoolMonomial V →₀ ℝ, IsMonomialDecomp f c ∧ s = decompCost c } :=
  ⟨0, by rintro s ⟨c, -, rfl⟩; exact decompCost_nonneg c⟩

/-- Total coefficient size is always nonnegative. -/
theorem totalCoeffSize_nonneg [Finite V] (f : MvPolynomial (Literal V) ℝ) :
    0 ≤ totalCoeffSize f :=
  le_csInf (totalCoeffSize_set_nonempty f) (by rintro s ⟨c, -, rfl⟩; exact decompCost_nonneg c)

/-- Any Boolean monomial decomposition of `f` upper-bounds `totalCoeffSize f`. -/
theorem totalCoeffSize_le_of_decomp {f : MvPolynomial (Literal V) ℝ}
    {c : BoolMonomial V →₀ ℝ} (hc : IsMonomialDecomp f c) :
    totalCoeffSize f ≤ decompCost c :=
  csInf_le (totalCoeffSize_set_bddBelow f) ⟨c, hc, rfl⟩

/-- Lower-bounding `totalCoeffSize f` by bounding every decomposition's cost from below. -/
theorem le_totalCoeffSize [Finite V] {f : MvPolynomial (Literal V) ℝ} {b : ℝ}
    (hb : ∀ c : BoolMonomial V →₀ ℝ, IsMonomialDecomp f c → b ≤ decompCost c) :
    b ≤ totalCoeffSize f :=
  le_csInf (totalCoeffSize_set_nonempty f) (by rintro s ⟨c, hc, rfl⟩; exact hb c hc)

/-- Polynomials agreeing on all Boolean assignments have the same total coefficient size. -/
theorem totalCoeffSize_congr_eval {f g : MvPolynomial (Literal V) ℝ}
    (h : ∀ x : V → Bool,
      eval (Literal.toPolyAssignment ℝ x) f = eval (Literal.toPolyAssignment ℝ x) g) :
    totalCoeffSize f = totalCoeffSize g := by
  unfold totalCoeffSize
  congr 1
  ext s
  simp [IsMonomialDecomp, h]

/-- `T(0) = 0`. -/
@[simp]
theorem totalCoeffSize_zero [Finite V] :
    totalCoeffSize (0 : MvPolynomial (Literal V) ℝ) = 0 :=
  le_antisymm
    ((totalCoeffSize_le_of_decomp (c := 0) (fun x ↦ by simp [decompPoly])).trans_eq decompCost_zero)
    (totalCoeffSize_nonneg 0)

/-- Any single Boolean monomial has total coefficient size at most `1`. -/
theorem totalCoeffSize_boolMonomial_le (m : BoolMonomial V) :
    totalCoeffSize (m.toPoly ℝ) ≤ 1 := by
  have hc : IsMonomialDecomp (m.toPoly ℝ) (Finsupp.single m 1) := fun x ↦ by
    simp [decompPoly_single]
  exact (totalCoeffSize_le_of_decomp hc).trans (by simp)

/-- Subadditivity of total coefficient size: `T(f + g) ≤ T(f) + T(g)`. -/
theorem totalCoeffSize_add_le [Finite V] (f g : MvPolynomial (Literal V) ℝ) :
    totalCoeffSize (f + g) ≤ totalCoeffSize f + totalCoeffSize g := by
  have h1 : ∀ c₁ : BoolMonomial V →₀ ℝ, IsMonomialDecomp f c₁ →
      totalCoeffSize (f + g) - decompCost c₁ ≤ totalCoeffSize g := by
    intro c₁ hc₁
    refine le_totalCoeffSize (V := V) fun c₂ hc₂ ↦ ?_
    rw [sub_le_iff_le_add]
    have hadd : IsMonomialDecomp (f + g) (c₁ + c₂) := fun x ↦ by
      rw [map_add, hc₁ x, hc₂ x, decompPoly_add, map_add]
    calc
      totalCoeffSize (f + g) ≤ decompCost (c₁ + c₂) := totalCoeffSize_le_of_decomp hadd
      _ ≤ decompCost c₁ + decompCost c₂ := decompCost_add_le c₁ c₂
      _ = decompCost c₂ + decompCost c₁ := add_comm _ _
  have h2 : totalCoeffSize (f + g) - totalCoeffSize g ≤ totalCoeffSize f := by
    refine le_totalCoeffSize (V := V) fun c₁ hc₁ ↦ ?_
    have := h1 c₁ hc₁
    linarith
  linarith

private def boolPairEquivFin2 : (Bool × Bool) ≃ (Fin 2 → Bool) where
  toFun p := fun i ↦ if i = 0 then p.1 else p.2
  invFun x := (x 0, x 1)
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv x := by funext i; fin_cases i <;> rfl

/-- Worked example in Definition 7: for `f(x₁, x₂) = 1 - x₁ - x₂ + 2 x₁ x₂`, `T(f) = 2`. -/
theorem def7_example_totalCoeffSize :
    totalCoeffSize
      (1 - posVar (0 : Fin 2) - posVar (1 : Fin 2) +
        C (2 : ℝ) * posVar (0 : Fin 2) * posVar (1 : Fin 2)) = 2 := by
  set f : MvPolynomial (Literal (Fin 2)) ℝ :=
    1 - posVar (0 : Fin 2) - posVar (1 : Fin 2) +
      C (2 : ℝ) * posVar (0 : Fin 2) * posVar (1 : Fin 2)
  let m00 : BoolMonomial (Fin 2) := ⟨∅, Finset.univ, Finset.disjoint_empty_left _⟩
  let m11 : BoolMonomial (Fin 2) := ⟨Finset.univ, ∅, Finset.disjoint_empty_right _⟩
  have hle : totalCoeffSize f ≤ 2 := by
    let c : BoolMonomial (Fin 2) →₀ ℝ := Finsupp.single m00 1 + Finsupp.single m11 1
    have hc : IsMonomialDecomp f c := fun x ↦ by
      rw [decompPoly_add, decompPoly_single, decompPoly_single]
      simp only [map_add, map_mul, eval_C, one_mul, BoolMonomial.eval_toPoly]
      cases h0 : x 0 <;> cases h1 : x 1 <;>
        simp [f, posVar, m00, m11, BoolMonomial.satisfies, Fin.forall_fin_two, h0, h1]
      norm_num
    calc
      totalCoeffSize f ≤ decompCost c := totalCoeffSize_le_of_decomp hc
      _ ≤ decompCost (Finsupp.single m00 1) + decompCost (Finsupp.single m11 1) :=
        decompCost_add_le _ _
      _ = 2 := by norm_num
  have hge : 2 ≤ totalCoeffSize f := by
    refine le_totalCoeffSize fun c hc ↦ ?_
    let D : (Fin 2 → Bool) → ℝ := fun x ↦ if x 0 = x 1 then 1 else -1
    have hcalc : ∀ x : Fin 2 → Bool,
        D x * eval (Literal.toPolyAssignment ℝ x) f =
          if x 0 = x 1 then 1 else 0 := by
      intro x
      cases h0 : x 0 <;> cases h1 : x 1 <;> simp [D, f, posVar, h0, h1]
      norm_num
    have hDf : ∑ x : Fin 2 → Bool, D x * eval (Literal.toPolyAssignment ℝ x) f = 2 := by
      rw [← Fintype.sum_equiv boolPairEquivFin2 _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
      simp [hcalc, boolPairEquivFin2]
    have hDm : ∀ m : BoolMonomial (Fin 2),
        |∑ x : Fin 2 → Bool, D x * (if m.satisfies x then (1 : ℝ) else 0)| ≤ 1 := by
      intro m
      rw [← Fintype.sum_equiv boolPairEquivFin2 _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
      have h0p := m.disjoint
      by_cases h0pos : (0 : Fin 2) ∈ m.pos <;> by_cases h0neg : (0 : Fin 2) ∈ m.neg <;>
        by_cases h1pos : (1 : Fin 2) ∈ m.pos <;> by_cases h1neg : (1 : Fin 2) ∈ m.neg
      all_goals
        try exact (Finset.disjoint_left.1 h0p h0pos h0neg).elim
        try exact (Finset.disjoint_left.1 h0p h1pos h1neg).elim
      all_goals
        simp [boolPairEquivFin2, D, BoolMonomial.satisfies, Fin.forall_fin_two,
          h0pos, h0neg, h1pos, h1neg]
    calc
      (2 : ℝ) = ∑ x : Fin 2 → Bool, D x * eval (Literal.toPolyAssignment ℝ x) f := hDf.symm
      _ = ∑ x : Fin 2 → Bool, D x * eval (Literal.toPolyAssignment ℝ x) (decompPoly c) :=
        Finset.sum_congr rfl fun x _ ↦ by rw [hc x]
      _ = c.sum fun m r ↦ r * ∑ x : Fin 2 → Bool, D x * (if m.satisfies x then 1 else 0) := by
        simp only [eval_decompPoly, Finsupp.sum, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        refine Finset.sum_congr rfl fun x _ ↦ by ring
      _ ≤ c.sum fun m r ↦ |r| * 1 := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        calc
          c m * ∑ x : Fin 2 → Bool, D x * (if m.satisfies x then 1 else 0)
              ≤ |c m * ∑ x : Fin 2 → Bool, D x * (if m.satisfies x then 1 else 0)| :=
                le_abs_self _
          _ = |c m| * |∑ x : Fin 2 → Bool, D x * (if m.satisfies x then 1 else 0)| := abs_mul _ _
          _ ≤ |c m| * 1 := mul_le_mul_of_nonneg_left (hDm m) (abs_nonneg _)
      _ = decompCost c := by simp [decompCost]
  exact le_antisymm hle hge

end TotalCoeffSize

/-! ### Definitions 8–9 & Remark 10: Weakenings and Nullstellensatz proofs -/

section NSProof

variable {V : Type*}

/-- A polynomial `W` is a **weakening** of an axiom system `axioms` if `W = r * axioms i` for
some axiom index `i` and some Boolean monomial `r` (Definition 8). -/
@[expose] def IsWeakening {m : ℕ} (axioms : Fin m → MvPolynomial (Literal V) ℝ)
    (W : MvPolynomial (Literal V) ℝ) : Prop :=
  ∃ (i : Fin m) (r : BoolMonomial V), W = r.toPoly ℝ * axioms i

/-- A **Nullstellensatz proof of infeasibility** for a polynomial system `axioms` on Boolean
variables `V` (Definition 9):
`1 = ∑ i, axioms i * q i + ∑ j, (x_j^2 - x_j) * g j + ∑ j, (x_j + \bar{x}_j - 1) * h j`. -/
@[ext]
structure NSProof (V : Type*) [Fintype V] {m : ℕ}
    (axioms : Fin m → MvPolynomial (Literal V) ℝ) where
  /-- Multipliers for the system axioms. -/
  q : Fin m → MvPolynomial (Literal V) ℝ
  /-- Multipliers for the Boolean axioms `x_j^2 - x_j`. -/
  g : V → MvPolynomial (Literal V) ℝ
  /-- Multipliers for the twin-variable axioms `x_j + \bar{x}_j - 1`. -/
  h : V → MvPolynomial (Literal V) ℝ
  /-- The defining Nullstellensatz polynomial identity. -/
  identity :
    ∑ i, axioms i * q i +
      ∑ j, Algebraic.boolAxiom (j, true) * g j +
      ∑ j, PCR.complementAxiom j * h j = 1

/-- The **total coefficient size** of a Nullstellensatz proof `P`: `∑ i, T(P.q i)`
(Definition 9). -/
noncomputable def NSProof.totalCoeffSize [Fintype V] {m : ℕ}
    {axioms : Fin m → MvPolynomial (Literal V) ℝ} (P : NSProof V axioms) : ℝ :=
  ∑ i, Papers.lipics_icalp_2024_117.totalCoeffSize (P.q i)

/-- Unfolding lemma for `NSProof.totalCoeffSize`. -/
theorem NSProof.totalCoeffSize_eq_sum [Fintype V] {m : ℕ}
    {axioms : Fin m → MvPolynomial (Literal V) ℝ} (P : NSProof V axioms) :
    P.totalCoeffSize = ∑ i, Papers.lipics_icalp_2024_117.totalCoeffSize (P.q i) := by
  rfl

/-- The **monomial size** of a Nullstellensatz proof `P`: the minimum total number of nonzero
Boolean monomials used across decompositions of `P.q i` (Section 1 & Appendix A). -/
noncomputable def NSProof.monomialSize [Fintype V] {m : ℕ}
    {axioms : Fin m → MvPolynomial (Literal V) ℝ} (P : NSProof V axioms) : ℕ :=
  sInf { k : ℕ | ∃ c : Fin m → BoolMonomial V →₀ ℝ,
    (∀ i, IsMonomialDecomp (P.q i) (c i)) ∧ k = ∑ i, (c i).support.card }

/-- A **unary Nullstellensatz proof** (integer coefficients on Boolean monomials, Remark 10 and
Theorem 29), whose unary size is `∑ i, ∑ r, |c i r|`. -/
@[ext]
structure UnaryNSProof (V : Type*) [Fintype V] {m : ℕ}
    (axioms : Fin m → MvPolynomial (Literal V) ℝ) where
  /-- Integer Boolean-monomial decompositions of each axiom multiplier. -/
  c : Fin m → BoolMonomial V →₀ ℤ
  /-- Multipliers for the Boolean axioms `x_j^2 - x_j`. -/
  g : V → MvPolynomial (Literal V) ℝ
  /-- Multipliers for the twin-variable axioms `x_j + \bar{x}_j - 1`. -/
  h : V → MvPolynomial (Literal V) ℝ
  /-- The defining Nullstellensatz polynomial identity. -/
  identity :
    ∑ i, axioms i * ((c i).sum fun r k ↦ C (k : ℝ) * r.toPoly ℝ) +
      ∑ j, Algebraic.boolAxiom (j, true) * g j +
      ∑ j, PCR.complementAxiom j * h j = 1

/-- The unary size `∑ i, ∑ r, |c i r|` of a unary Nullstellensatz proof. -/
def UnaryNSProof.unarySize [Fintype V] {m : ℕ}
    {axioms : Fin m → MvPolynomial (Literal V) ℝ} (P : UnaryNSProof V axioms) : ℕ :=
  ∑ i, (P.c i).sum fun _ k ↦ k.natAbs

theorem UnaryNSProof.unarySize_eq_sum [Fintype V] {m : ℕ}
    {axioms : Fin m → MvPolynomial (Literal V) ℝ} (P : UnaryNSProof V axioms) :
    P.unarySize = ∑ i, (P.c i).sum fun _ k ↦ k.natAbs := by
  rfl

/-- Convert a unary Nullstellensatz proof to a general `NSProof`. -/
noncomputable def UnaryNSProof.toNSProof [Fintype V] {m : ℕ}
    {axioms : Fin m → MvPolynomial (Literal V) ℝ} (P : UnaryNSProof V axioms) :
    NSProof V axioms where
  q i := (P.c i).sum fun r k ↦ C (k : ℝ) * r.toPoly ℝ
  g := P.g
  h := P.h
  identity := P.identity

/-- The total coefficient size of a unary Nullstellensatz proof is at most its unary size. -/
theorem UnaryNSProof.totalCoeffSize_toNSProof_le [Fintype V] {m : ℕ}
    {axioms : Fin m → MvPolynomial (Literal V) ℝ} (P : UnaryNSProof V axioms) :
    P.toNSProof.totalCoeffSize ≤ (P.unarySize : ℝ) := by
  classical
  rw [NSProof.totalCoeffSize, UnaryNSProof.unarySize, Nat.cast_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let cr : BoolMonomial V →₀ ℝ := (P.c i).mapRange (fun k : ℤ ↦ (k : ℝ)) Int.cast_zero
  have hpoly : decompPoly cr = P.toNSProof.q i := by
    rw [decompPoly, UnaryNSProof.toNSProof]
    exact Finsupp.sum_mapRange_index (by intro _; simp)
  have hdec : IsMonomialDecomp (P.toNSProof.q i) cr := fun x ↦ by rw [hpoly]
  have hcost : decompCost cr = (((P.c i).sum fun _ k ↦ k.natAbs : ℕ) : ℝ) := by
    rw [decompCost, Finsupp.sum_mapRange_index (by intro _; simp), Finsupp.sum, Finsupp.sum,
      Nat.cast_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  exact (totalCoeffSize_le_of_decomp hdec).trans_eq hcost

/-- The monomial size of a unary Nullstellensatz proof is at most its unary size. -/
theorem UnaryNSProof.monomialSize_toNSProof_le [Fintype V] {m : ℕ}
    {axioms : Fin m → MvPolynomial (Literal V) ℝ} (P : UnaryNSProof V axioms) :
    P.toNSProof.monomialSize ≤ P.unarySize := by
  classical
  let cr : Fin m → BoolMonomial V →₀ ℝ :=
    fun i ↦ (P.c i).mapRange (fun k : ℤ ↦ (k : ℝ)) Int.cast_zero
  have hdec : ∀ i, IsMonomialDecomp (P.toNSProof.q i) (cr i) := fun i x ↦ by
    have hpoly : decompPoly (cr i) = P.toNSProof.q i := by
      rw [decompPoly, UnaryNSProof.toNSProof]
      exact Finsupp.sum_mapRange_index (by intro _; simp)
    rw [hpoly]
  have hle : P.toNSProof.monomialSize ≤ ∑ i, (cr i).support.card :=
    Nat.sInf_le ⟨cr, hdec, rfl⟩
  refine hle.trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hsupp : (cr i).support ⊆ (P.c i).support := Finsupp.support_mapRange
  calc
    (cr i).support.card ≤ (P.c i).support.card := Finset.card_le_card hsupp
    _ = ∑ _ ∈ (P.c i).support, 1 := by simp
    _ ≤ (P.c i).sum fun _ k ↦ k.natAbs := by
      refine Finset.sum_le_sum fun r hr ↦ ?_
      exact Int.natAbs_pos.2 (Finsupp.mem_support_iff.1 hr)

/-- Every `NSProof` evaluates to `1` on every Boolean assignment via its system-axiom sum alone. -/
theorem NSProof.eval_sum_eq_one [Fintype V] {m : ℕ}
    {axioms : Fin m → MvPolynomial (Literal V) ℝ} (P : NSProof V axioms) (x : V → Bool) :
    ∑ i, eval (Literal.toPolyAssignment ℝ x) (axioms i) *
      eval (Literal.toPolyAssignment ℝ x) (P.q i) = 1 := by
  have h := congrArg (eval (Literal.toPolyAssignment ℝ x)) P.identity
  simp only [map_add, map_sum, map_mul, map_one, PCR.eval_complementAxiom, zero_mul,
    Finset.sum_const_zero, add_zero] at h
  have hbool : ∑ j : V, eval (Literal.toPolyAssignment ℝ x) (Algebraic.boolAxiom (j, true)) *
      eval (Literal.toPolyAssignment ℝ x) (P.g j) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      cases hx : x j <;> simp [Algebraic.boolAxiom, hx]
  linarith

/-- Soundness of `NSProof`: a system with an `NSProof` has no Boolean solution. -/
theorem NSProof.not_forall_eval_eq_zero [Fintype V] {m : ℕ}
    {axioms : Fin m → MvPolynomial (Literal V) ℝ} (P : NSProof V axioms) (x : V → Bool) :
    ∃ i : Fin m, eval (Literal.toPolyAssignment ℝ x) (axioms i) ≠ 0 := by
  by_contra! hx
  have h1 := P.eval_sum_eq_one x
  simp only [hx, zero_mul, Finset.sum_const_zero] at h1
  exact zero_ne_one h1

/-- Bridge to upstream `Cslib.Logic.PL.NS.IsProof`: every `NSProof` induces a standard
Nullstellensatz refutation over `List.ofFn axioms ++ PCR.axioms V ℝ`. -/
theorem NSProof.exists_cslib_isProof [Fintype V] {m : ℕ}
    {axioms : Fin m → MvPolynomial (Literal V) ℝ} (P : NSProof V axioms) :
    ∃ cert, NS.IsProof (List.ofFn axioms ++ PCR.axioms V ℝ) cert 1 := by
  classical
  let F := List.ofFn axioms ++ PCR.axioms V ℝ
  let f : Fin m ⊕ V ⊕ V → MvPolynomial (Literal V) ℝ
    | .inl i => axioms i
    | .inr (.inl j) => Algebraic.boolAxiom (j, true)
    | .inr (.inr j) => PCR.complementAxiom j
  let g : Fin m ⊕ V ⊕ V → MvPolynomial (Literal V) ℝ
    | .inl i => P.q i
    | .inr (.inl j) => P.g j
    | .inr (.inr j) => P.h j
  have hf : ∀ t ∈ (Finset.univ : Finset (Fin m ⊕ V ⊕ V)), f t ∈ F := by
    rintro (i | j | j) _
    · exact List.mem_append_left _ (List.mem_ofFn.2 ⟨i, rfl⟩)
    · exact List.mem_append_right _ (PCR.boolAxiom_mem_axioms (j, true))
    · exact List.mem_append_right _ (PCR.complementAxiom_mem_axioms j)
  let d := Finset.univ.sup fun t ↦ (f t).totalDegree + (g t).totalDegree
  obtain ⟨cert, hcert, -⟩ := NS.exists_isProof_of_sum (F := F) Finset.univ f g hf (d := d)
    (fun t _ _ ↦ Finset.le_sup (f := fun t ↦ (f t).totalDegree + (g t).totalDegree)
      (Finset.mem_univ t))
  have hsum : ∑ t : Fin m ⊕ V ⊕ V, f t * g t = 1 := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simpa [f, g, add_assoc] using P.identity
  exact ⟨cert, hsum ▸ hcert⟩

/-- Construct an `NSProof` with prescribed multipliers `q` whenever `∑ i, axioms i * q i`
evaluates to `1` on every Boolean assignment (Remark 10). -/
theorem exists_nsProof_of_eval_eq_one [Fintype V] {m : ℕ}
    {axioms : Fin m → MvPolynomial (Literal V) ℝ}
    (q : Fin m → MvPolynomial (Literal V) ℝ)
    (heval : ∀ x : V → Bool,
      eval (Literal.toPolyAssignment ℝ x) (∑ i, axioms i * q i) = 1) :
    ∃ P : NSProof V axioms, P.q = q := by
  have hvan : ∀ x : V → Bool,
      eval (Literal.toPolyAssignment ℝ x) (1 - ∑ i, axioms i * q i) = 0 := fun x ↦ by
    rw [map_sub, map_one, heval x, sub_self]
  obtain ⟨g, h, hgh⟩ := (forall_eval_eq_zero_iff_exists_bool_twin_comb _).1 hvan
  refine ⟨⟨q, g, h, ?_⟩, rfl⟩
  rw [add_assoc, ← hgh]
  ring

/-- Construct a `UnaryNSProof` with prescribed integer decompositions `c` whenever the
corresponding sum evaluates to `1` on every Boolean assignment. -/
theorem exists_unaryNSProof_of_eval_eq_one [Fintype V] {m : ℕ}
    {axioms : Fin m → MvPolynomial (Literal V) ℝ}
    (c : Fin m → BoolMonomial V →₀ ℤ)
    (heval : ∀ x : V → Bool,
      eval (Literal.toPolyAssignment ℝ x)
        (∑ i, axioms i * ((c i).sum fun r k ↦ C (k : ℝ) * r.toPoly ℝ)) = 1) :
    ∃ P : UnaryNSProof V axioms, P.c = c := by
  have hvan : ∀ x : V → Bool,
      eval (Literal.toPolyAssignment ℝ x)
        (1 - ∑ i, axioms i * ((c i).sum fun r k ↦ C (k : ℝ) * r.toPoly ℝ)) = 0 := fun x ↦ by
    rw [map_sub, map_one, heval x, sub_self]
  obtain ⟨g, h, hgh⟩ := (forall_eval_eq_zero_iff_exists_bool_twin_comb _).1 hvan
  refine ⟨⟨c, g, h, ?_⟩, rfl⟩
  rw [add_assoc, ← hgh]
  ring

/-- Helper upper bound on `NSProof.totalCoeffSize` from explicit Boolean monomial decompositions. -/
theorem NSProof.totalCoeffSize_le_of_decomp [Fintype V] {m : ℕ}
    {axioms : Fin m → MvPolynomial (Literal V) ℝ} (P : NSProof V axioms)
    (c : Fin m → BoolMonomial V →₀ ℝ) (hc : ∀ i, IsMonomialDecomp (P.q i) (c i)) :
    P.totalCoeffSize ≤ ∑ i, decompCost (c i) :=
  Finset.sum_le_sum fun i _ ↦
    Papers.lipics_icalp_2024_117.totalCoeffSize_le_of_decomp (hc i)

/-- Helper upper bound on `NSProof.monomialSize` from explicit Boolean monomial decompositions. -/
theorem NSProof.monomialSize_le_of_decomp [Fintype V] {m : ℕ}
    {axioms : Fin m → MvPolynomial (Literal V) ℝ} (P : NSProof V axioms)
    (c : Fin m → BoolMonomial V →₀ ℝ) (hc : ∀ i, IsMonomialDecomp (P.q i) (c i)) :
    P.monomialSize ≤ ∑ i, (c i).support.card :=
  Nat.sInf_le ⟨c, hc, rfl⟩

/-- Helper lower bound on `NSProof.monomialSize` by bounding every decomposition's support size. -/
theorem NSProof.le_monomialSize [Fintype V] {m : ℕ}
    {axioms : Fin m → MvPolynomial (Literal V) ℝ} (P : NSProof V axioms) {k : ℕ}
    (hk : ∀ c : Fin m → BoolMonomial V →₀ ℝ,
      (∀ i, IsMonomialDecomp (P.q i) (c i)) → k ≤ ∑ i, (c i).support.card) :
    k ≤ P.monomialSize := by
  classical
  refine le_csInf ?_ ?_
  · choose c hc using fun i ↦ exists_isMonomialDecomp (P.q i)
    exact ⟨∑ i, (c i).support.card, c, hc, rfl⟩
  · rintro s ⟨c, hc, rfl⟩
    exact hk c hc

end NSProof

/-! ### Proposition 12: Weak LP duality -/

section WeakDuality

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The linear functional `\widehat{D}(f) = ∑_{x ∈ {0,1}^V} D(x) f(x)` induced by a dual
assignment `D : (V → Bool) → ℝ` (Section 2). -/
@[expose] def dualEval (D : (V → Bool) → ℝ) (f : MvPolynomial (Literal V) ℝ) : ℝ :=
  ∑ x : V → Bool, D x * eval (Literal.toPolyAssignment ℝ x) f

theorem dualEval_eq_sum (D : (V → Bool) → ℝ) (f : MvPolynomial (Literal V) ℝ) :
    dualEval D f = ∑ x : V → Bool, D x * eval (Literal.toPolyAssignment ℝ x) f := rfl

theorem dualEval_equiv {W : Type*} [Fintype W] (e : W ≃ (V → Bool))
    (D : (V → Bool) → ℝ) (f : MvPolynomial (Literal V) ℝ) :
    dualEval D f = ∑ w : W, D (e w) * eval (Literal.toPolyAssignment ℝ (e w)) f := by
  rw [dualEval, ← Fintype.sum_equiv e _ _ (fun _ ↦ rfl)]

theorem dualEval_eq_zero_of_eval_eq_zero (D : (V → Bool) → ℝ) {f : MvPolynomial (Literal V) ℝ}
    (h : ∀ x : V → Bool, eval (Literal.toPolyAssignment ℝ x) f = 0) :
    dualEval D f = 0 := by
  simp [dualEval, h]

theorem dualEval_one (D : (V → Bool) → ℝ) :
    dualEval D 1 = ∑ x : V → Bool, D x := by
  simp [dualEval]

theorem dualEval_add (D : (V → Bool) → ℝ) (f g : MvPolynomial (Literal V) ℝ) :
    dualEval D (f + g) = dualEval D f + dualEval D g := by
  simp only [dualEval, map_add, mul_add, Finset.sum_add_distrib]

theorem dualEval_sum {ι : Type*} (D : (V → Bool) → ℝ) (s : Finset ι)
    (f : ι → MvPolynomial (Literal V) ℝ) :
    dualEval D (∑ i ∈ s, f i) = ∑ i ∈ s, dualEval D (f i) := by
  simp only [dualEval, map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem dualEval_C_mul (D : (V → Bool) → ℝ) (a : ℝ) (f : MvPolynomial (Literal V) ℝ) :
    dualEval D (C a * f) = a * dualEval D f := by
  simp only [dualEval, map_mul, eval_C, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ by ring

theorem dualEval_congr_eval (D : (V → Bool) → ℝ) {f g : MvPolynomial (Literal V) ℝ}
    (h : ∀ x : V → Bool,
      eval (Literal.toPolyAssignment ℝ x) f = eval (Literal.toPolyAssignment ℝ x) g) :
    dualEval D f = dualEval D g :=
  Finset.sum_congr rfl fun x _ ↦ by rw [h x]

omit [DecidableEq V] in
/-- **Proposition 12 (general linear-map form)**: if `L` is an `ℝ`-linear map on polynomials that
respects Boolean evaluations and satisfies `|L W| ≤ 1` for every weakening `W`, then every
Nullstellensatz proof has total coefficient size at least `L 1`. -/
theorem proposition12_linearMap {m : ℕ} {axioms : Fin m → MvPolynomial (Literal V) ℝ}
    (L : MvPolynomial (Literal V) ℝ →ₗ[ℝ] ℝ)
    (hBool : ∀ f g,
      (∀ x : V → Bool,
        eval (Literal.toPolyAssignment ℝ x) f = eval (Literal.toPolyAssignment ℝ x) g) →
      L f = L g)
    (hW : ∀ W, IsWeakening axioms W → |L W| ≤ 1)
    (P : NSProof V axioms) :
    L 1 ≤ P.totalCoeffSize := by
  have h1 : L 1 = ∑ i, L (axioms i * P.q i) := by
    rw [← map_sum]
    refine hBool 1 (∑ i, axioms i * P.q i) fun x ↦ ?_
    rw [map_one, map_sum]
    simpa only [map_mul] using (P.eval_sum_eq_one x).symm
  rw [h1, NSProof.totalCoeffSize]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  refine le_totalCoeffSize fun c hc ↦ ?_
  have hci : L (axioms i * P.q i) = L (axioms i * decompPoly c) :=
    hBool _ _ fun x ↦ by simp only [map_mul, hc x]
  rw [hci]
  have hmul : axioms i * decompPoly c = c.sum fun r a ↦ a • (r.toPoly ℝ * axioms i) := by
    simp only [decompPoly, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
    ring
  rw [hmul, Finsupp.sum, map_sum]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  rw [map_smul, smul_eq_mul]
  calc
    c r * L (r.toPoly ℝ * axioms i)
        ≤ |c r * L (r.toPoly ℝ * axioms i)| := le_abs_self _
    _ = |c r| * |L (r.toPoly ℝ * axioms i)| := abs_mul _ _
    _ ≤ |c r| * 1 := mul_le_mul_of_nonneg_left (hW _ ⟨i, r, rfl⟩) (abs_nonneg _)
    _ = |c r| := mul_one _

/-- **Proposition 12 (dual assignment form)**: if `D : (V → Bool) → ℝ` satisfies
`|dualEval D W| ≤ 1` for every weakening `W` of `axioms`, then every Nullstellensatz proof `P`
has total coefficient size at least `dualEval D 1`. -/
theorem proposition12_weak_duality {m : ℕ} {axioms : Fin m → MvPolynomial (Literal V) ℝ}
    (D : (V → Bool) → ℝ)
    (hD : ∀ W, IsWeakening axioms W → |dualEval D W| ≤ 1)
    (P : NSProof V axioms) :
    dualEval D 1 ≤ P.totalCoeffSize := by
  let L : MvPolynomial (Literal V) ℝ →ₗ[ℝ] ℝ :=
    { toFun := dualEval D
      map_add' := dualEval_add D
      map_smul' := fun a f ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
        exact dualEval_C_mul D a f }
  exact proposition12_linearMap L (fun _ _ h ↦ dualEval_congr_eval D h) hD P

end WeakDuality

/-! ### Example 11: Optimal 2-variable Nullstellensatz proofs -/

section Example11

/-- The 2-variable axiom system of Example 11: `\bar{x}_1 = 0`, `\bar{x}_2 = 0`, `x_1 x_2 = 0`. -/
noncomputable def example11Axioms : Fin 3 → MvPolynomial (Literal (Fin 2)) ℝ
  | ⟨0, _⟩ => negVar 0
  | ⟨1, _⟩ => negVar 1
  | ⟨2, _⟩ => posVar 0 * posVar 1

/-- Example 11 upper bound: for every `a ∈ [0, 1]`, there is a Nullstellensatz proof of
`example11Axioms` corresponding to
`1 = x₁ x₂ + a((1 - x₁) + x₁(1 - x₂)) + (1 - a)((1 - x₁)x₂ + (1 - x₂))` with total coefficient
size at most `3`. -/
theorem example11_upper_bound {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∃ P : NSProof (Fin 2) example11Axioms, P.totalCoeffSize ≤ 3 := by
  let c0 : BoolMonomial (Fin 2) →₀ ℝ :=
    Finsupp.single BoolMonomial.one a + Finsupp.single (BoolMonomial.ofPos 1) (1 - a)
  let c1 : BoolMonomial (Fin 2) →₀ ℝ :=
    Finsupp.single BoolMonomial.one (1 - a) + Finsupp.single (BoolMonomial.ofPos 0) a
  let c2 : BoolMonomial (Fin 2) →₀ ℝ := Finsupp.single BoolMonomial.one 1
  let c : Fin 3 → BoolMonomial (Fin 2) →₀ ℝ
    | ⟨0, _⟩ => c0
    | ⟨1, _⟩ => c1
    | ⟨2, _⟩ => c2
  let q : Fin 3 → MvPolynomial (Literal (Fin 2)) ℝ := fun i ↦ decompPoly (c i)
  have heval : ∀ x : Fin 2 → Bool,
      eval (Literal.toPolyAssignment ℝ x) (∑ i, example11Axioms i * q i) = 1 := by
    intro x
    rw [Fin.sum_univ_three]
    simp only [q, c, c0, c1, c2, example11Axioms, decompPoly_add, decompPoly_single,
      map_add, map_mul, eval_C, BoolMonomial.eval_toPoly, BoolMonomial.satisfies_one,
      BoolMonomial.satisfies_ofPos, posVar, negVar]
    cases h0 : x 0 <;> cases h1 : x 1 <;> simp [h0, h1]
  obtain ⟨P, hPq⟩ := exists_nsProof_of_eval_eq_one q heval
  refine ⟨P, ?_⟩
  have hc : ∀ i, IsMonomialDecomp (P.q i) (c i) := fun i x ↦ by rw [hPq]
  refine (P.totalCoeffSize_le_of_decomp c hc).trans ?_
  rw [Fin.sum_univ_three]
  have h0 : decompCost (c 0) ≤ a + (1 - a) := by
    refine (decompCost_add_le _ _).trans ?_
    simp only [decompCost_single, abs_of_nonneg ha0, abs_of_nonneg (sub_nonneg.2 ha1), le_refl]
  have h1 : decompCost (c 1) ≤ (1 - a) + a := by
    refine (decompCost_add_le _ _).trans ?_
    simp only [decompCost_single, abs_of_nonneg ha0, abs_of_nonneg (sub_nonneg.2 ha1), le_refl]
  have h2 : decompCost (c 2) = 1 := by simp [c, c2]
  linarith

/-- Example 11 lower bound: every Nullstellensatz proof of `example11Axioms` has total coefficient
size at least `3`, witnessed by the dual `D(0,0) = 0, D(0,1) = D(1,0) = D(1,1) = 1`. -/
theorem example11_lower_bound (P : NSProof (Fin 2) example11Axioms) :
    3 ≤ P.totalCoeffSize := by
  let D : (Fin 2 → Bool) → ℝ := fun x ↦ if x 0 = false ∧ x 1 = false then 0 else 1
  have hD1 : dualEval D 1 = 3 := by
    rw [dualEval_one]
    rw [← Fintype.sum_equiv boolPairEquivFin2 _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
    simp [boolPairEquivFin2, D]
    norm_num
  have hDnonneg : ∀ x, 0 ≤ D x := fun x ↦ by simp only [D]; split_ifs <;> norm_num
  have hDW : ∀ W, IsWeakening example11Axioms W → |dualEval D W| ≤ 1 := by
    rintro W ⟨i, r, rfl⟩
    have hev_nonneg : ∀ x, 0 ≤ eval (Literal.toPolyAssignment ℝ x)
        (r.toPoly ℝ * example11Axioms i) := fun x ↦ by
      rw [map_mul, BoolMonomial.eval_toPoly]
      fin_cases i <;>
        (cases h0 : x 0 <;> cases h1 : x 1 <;>
          simp [example11Axioms, posVar, negVar, h0, h1] <;> split_ifs <;> norm_num)
    have hsum_nonneg : 0 ≤ dualEval D (r.toPoly ℝ * example11Axioms i) :=
      Finset.sum_nonneg fun x _ ↦ mul_nonneg (hDnonneg x) (hev_nonneg x)
    rw [abs_of_nonneg hsum_nonneg]
    have hle_ax : dualEval D (r.toPoly ℝ * example11Axioms i) ≤ dualEval D (example11Axioms i) := by
      refine Finset.sum_le_sum fun x _ ↦ ?_
      rw [map_mul, BoolMonomial.eval_toPoly]
      have hax : 0 ≤ eval (Literal.toPolyAssignment ℝ x) (example11Axioms i) := by
        fin_cases i <;>
          (cases h0 : x 0 <;> cases h1 : x 1 <;>
            simp [example11Axioms, posVar, negVar, h0, h1])
      split_ifs
      · simp
      · simpa using mul_nonneg (hDnonneg x) hax
    refine hle_ax.trans ?_
    simp only [dualEval]
    rw [← Fintype.sum_equiv boolPairEquivFin2 _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
    fin_cases i <;> simp [boolPairEquivFin2, D, example11Axioms, posVar, negVar]
  exact hD1 ▸ proposition12_weak_duality D hDW P

end Example11

end Papers.lipics_icalp_2024_117
