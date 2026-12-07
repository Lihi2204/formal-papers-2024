module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpitha P. Bharathi, Monaldo Mastrolilli,
   "Ideal Membership Problem for Boolean Minority and Dual Discriminator", arXiv:2410.22102,
   https://arxiv.org/abs/2410.22102, DOI: https://doi.org/10.1137/23m1556010. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Polymorphism
public import Mathlib.Data.Finsupp.Lex
public import Mathlib.Data.Finsupp.MonomialOrder.DegLex
public import Mathlib.Data.Rat.Defs
public import Mathlib.RingTheory.Nullstellensatz
public import PaperLib.Algebra.Universal.DualDiscriminator
public import PaperLib.RingTheory.Groebner.Truncated
public import TauCeti.RingTheory.MvPolynomial.Groebner.Buchberger
public import TauCeti.RingTheory.MvPolynomial.Groebner.NormalForm
public import TauCeti.RingTheory.MvPolynomial.Groebner.Reduced
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Preliminaries: Ideals, CSPs, Polymorphisms, Gröbner Bases, and the IMP

This module formalizes Section 2 (`sec:preliminaries`) and the core operation definitions of
Sections 3–4 of Arpitha P. Bharathi and Monaldo Mastrolilli, *Ideal Membership Problem for Boolean
Minority and Dual Discriminator* (`arXiv:2410.22102`), built on canonical carriers from `Mathlib`,
`TauCeti`, `CslibFrontier`, and `PaperLib` under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2410_22102.generatedIdeal`, `Papers.arxiv_2410_22102.IsRadicalIdeal`,
  `Papers.arxiv_2410_22102.affineVariety`, `Papers.arxiv_2410_22102.idealSum`: Section 2.1
  recalls of ideals, radical ideals, affine varieties, and ideal sums.
* `Papers.arxiv_2410_22102.Relation`, `Papers.arxiv_2410_22102.Language`,
  `Papers.arxiv_2410_22102.booleanDomain`, `Papers.arxiv_2410_22102.Constraint`,
  `Papers.arxiv_2410_22102.Instance`, `Papers.arxiv_2410_22102.Instance.solutions`,
  `Papers.arxiv_2410_22102.Instance.solutionPoints`, `Papers.arxiv_2410_22102.CSP`: Section 2.2
  nonuniform constraint satisfaction problem carriers (`def:csp`).
* `Papers.arxiv_2410_22102.Relation.PreservedBy`,
  `Papers.arxiv_2410_22102.Language.ClosedUnder`,
  `Papers.arxiv_2410_22102.Language.IsMinorityClosed`,
  `Papers.arxiv_2410_22102.Language.IsMajorityClosed`,
  `Papers.arxiv_2410_22102.Language.IsDualDiscriminatorClosed`,
  `Papers.arxiv_2410_22102.booleanMinorityOp`: Section 2.2, 3, and 4 polymorphism predicates and
  operations (`def:polymorph`, `def:minority`, `def:dual discriminator`), bridged to
  `Cslib.Logic.IsPolymorphism` and `PaperLib.Polymorphism`.
* `Papers.arxiv_2410_22102.domainPolynomial`,
  `Papers.arxiv_2410_22102.Instance.combinatorialIdeal`: Section 2.3 combinatorial vanishing
  ideals `I_C = I(Sol(C))`.
* `Papers.arxiv_2410_22102.IMPInput`, `Papers.arxiv_2410_22102.IMP`,
  `Papers.arxiv_2410_22102.IMPdInput`, `Papers.arxiv_2410_22102.IMPd`,
  `Papers.arxiv_2410_22102.IsMembershipProof`,
  `Papers.arxiv_2410_22102.IsGroebnerMembershipProof`: Section 2.5 Ideal Membership Problem
  (`def:IMP`) and bounded-degree membership certificates.

## Main results

* `Papers.arxiv_2410_22102.zeroLocus_inf` (`th:ideal_intersection`),
  `Papers.arxiv_2410_22102.span_finset_eq_sum_singleton` (`cor:ideal_sum`),
  `Papers.arxiv_2410_22102.zeroLocus_add` (`th:ideal_sum`).
* `Papers.arxiv_2410_22102.example_csp_solution` and
  `Papers.arxiv_2410_22102.example_csp_dualDiscriminatorClosed` (`example:CSP`).
* `Papers.arxiv_2410_22102.Instance.zeroLocus_combinatorialIdeal`,
  `Papers.arxiv_2410_22102.Instance.isRadical_combinatorialIdeal`,
  `Papers.arxiv_2410_22102.Instance.one_mem_combinatorialIdeal_iff` (Section 2.3 ideal–CSP
  correspondence and Weak Nullstellensatz).
* `Papers.arxiv_2410_22102.example_nonunique_division` (Section 2.4 division example),
  `Papers.arxiv_2410_22102.groebner_division_unique` (`th:gbprop`),
  `Papers.arxiv_2410_22102.groebner_mem_iff` (`th:imp`),
  `Papers.arxiv_2410_22102.buchberger_criterion` (`th:crit`),
  `Papers.arxiv_2410_22102.sPolynomial_remainder_zero_of_relPrime` (`th:rel_prime`).
* `Papers.arxiv_2410_22102.mem_combinatorialIdeal_iff_truncated_degLex` (`def:dTruncated GB`) and
  `Papers.arxiv_2410_22102.lex_remainder_degree_unbounded` (`rm:order`).

## References

* A. P. Bharathi, M. Mastrolilli, *Ideal Membership Problem for Boolean Minority and Dual
  Discriminator*, `arXiv:2410.22102`, DOI: `10.1137/23m1556010`.
-/

public section

namespace Papers.arxiv_2410_22102

open MvPolynomial PaperLib PaperLib.MonomialOrder PaperLib.Polymorphism
open scoped _root_.MonomialOrder

/-! ### Section 2.1: Ideals and varieties (`sect:background`) -/

section IdealsAndVarieties

variable {σ K : Type*} [Field K]

/-- Definition 2.1 (`def:ideal`, `main.tex:142–148`): the ideal `⟨f₁, …, fₘ⟩` generated by a
finite set `s` of polynomials in `K[X]`. -/
noncomputable abbrev generatedIdeal (s : Finset (MvPolynomial σ K)) : Ideal (MvPolynomial σ K) :=
  Ideal.span (s : Set (MvPolynomial σ K))

/-- Definition 2.2 (`main.tex:150–152`): an ideal `I` is radical if `f ^ m ∈ I` for some `m ≥ 1`
implies `f ∈ I`, agreeing with `Ideal.IsRadical`. -/
abbrev IsRadicalIdeal (I : Ideal (MvPolynomial σ K)) : Prop :=
  I.IsRadical

/-- Equivalence of `IsRadicalIdeal` with the positive-exponent formulation `m ≥ 1` of
`main.tex:150–152`. -/
theorem isRadicalIdeal_iff (I : Ideal (MvPolynomial σ K)) :
    IsRadicalIdeal I ↔ ∀ f : MvPolynomial σ K, (∃ m ≥ 1, f ^ m ∈ I) → f ∈ I := by
  constructor
  · rintro hI f ⟨m, _, hfm⟩
    exact hI ⟨m, hfm⟩
  · rintro hI f ⟨m, hfm⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [pow_zero] at hfm
      exact (Ideal.eq_top_iff_one I |>.2 hfm) ▸ Submodule.mem_top
    · exact hI f ⟨m, hm, hfm⟩

/-- Definition 2.3 (`def:V(I)`, `main.tex:158–163`): the affine variety `V(I) ⊆ K^σ` of an ideal
`I ⊆ K[X]`. -/
abbrev affineVariety (I : Ideal (MvPolynomial σ K)) :
    Set (σ → K) :=
  MvPolynomial.zeroLocus K I

/-- Theorem 2.4 (`th:ideal_intersection`, `main.tex:165–167`): for any ideals `I, J ⊆ K[X]`,
`V(I ∩ J) = V(I) ∪ V(J)`. -/
theorem zeroLocus_inf (I J : Ideal (MvPolynomial σ K)) :
    zeroLocus K (I ⊓ J) = zeroLocus K I ∪ zeroLocus K J := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_) ?_
  · by_cases hxI : x ∈ zeroLocus K I
    · exact Or.inl hxI
    · right
      simp only [mem_zeroLocus_iff, not_forall] at hxI
      obtain ⟨f, hfI, hfx⟩ := hxI
      intro g hgJ
      have hfg : f * g ∈ I ⊓ J := ⟨I.mul_mem_right g hfI, J.mul_mem_left f hgJ⟩
      have hmul : aeval x f * aeval x g = 0 := by simpa [map_mul] using hx (f * g) hfg
      exact (mul_eq_zero.1 hmul).resolve_left hfx
  · rintro x (hx | hx)
    · exact zeroLocus_anti_mono inf_le_left hx
    · exact zeroLocus_anti_mono inf_le_right hx

/-- Definition 2.5 (`def:ideal_sum`, `main.tex:169–171`): the sum `I + J` of two ideals in
`K[X]`. -/
noncomputable abbrev idealSum (I J : Ideal (MvPolynomial σ K)) : Ideal (MvPolynomial σ K) :=
  I + J

/-- Membership characterization for `idealSum`: `h ∈ I + J ↔ ∃ f ∈ I, ∃ g ∈ J, h = f + g`. -/
theorem mem_idealSum_iff {I J : Ideal (MvPolynomial σ K)} {h : MvPolynomial σ K} :
    h ∈ idealSum I J ↔ ∃ f ∈ I, ∃ g ∈ J, h = f + g := by
  rw [idealSum, Submodule.add_eq_sup, Submodule.mem_sup]
  exact ⟨fun ⟨f, hf, g, hg, heq⟩ ↦ ⟨f, hf, g, hg, heq.symm⟩,
    fun ⟨f, hf, g, hg, heq⟩ ↦ ⟨f, hf, g, hg, heq.symm⟩⟩

/-- Corollary 2.6 (`cor:ideal_sum`, `main.tex:173–176`): for any finite set `s ⊆ K[X]`,
`⟨s⟩ = ∑ f ∈ s, ⟨f⟩`. -/
theorem span_finset_eq_sum_singleton (s : Finset (MvPolynomial σ K)) :
    Ideal.span (s : Set (MvPolynomial σ K)) =
      ∑ f ∈ s, Ideal.span ({f} : Set (MvPolynomial σ K)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert f t hft ih =>
    rw [Finset.coe_insert, Ideal.span_insert, Finset.sum_insert hft, Submodule.add_eq_sup, ih]

/-- Theorem 2.7 (`th:ideal_sum`, `main.tex:178–180`): for any ideals `I, J ⊆ K[X]`,
`V(I + J) = V(I) ∩ V(J)`. -/
theorem zeroLocus_add (I J : Ideal (MvPolynomial σ K)) :
    zeroLocus K (I + J) = zeroLocus K I ∩ zeroLocus K J := by
  rw [Submodule.add_eq_sup]
  exact zeroLocus_vanishingIdeal_galoisConnection.l_sup

end IdealsAndVarieties

/-! ### Section 2.2: CSP and polymorphisms (`sec:CSPandpolymorphisms`) -/

section CSPAndPolymorphisms

variable {K : Type*}

/-- A finite `k`-ary relation `R ⊆ D^k` over a finite domain `D ⊆ K`. -/
@[ext]
structure Relation (D : Finset K) where
  /-- The arity `k` of the relation `R ⊆ D^k`. -/
  arity : ℕ
  /-- The finite set of `k`-tuples belonging to `R`. -/
  tuples : Finset (Fin arity → D)
  deriving DecidableEq

/-- A finite constraint language `Γ` over a finite domain `D`. -/
abbrev Language (D : Finset K) : Type _ := Finset (Relation D)

/-- The Boolean domain `{0, 1} ⊂ ℚ`. -/
@[expose]
def booleanDomain : Finset ℚ := {0, 1}

/-- Membership in `booleanDomain`. -/
@[simp]
theorem mem_booleanDomain_iff {x : ℚ} : x ∈ booleanDomain ↔ x = 0 ∨ x = 1 := by
  simp [booleanDomain]

/-- The cardinality of `booleanDomain` is `2`. -/
@[simp]
theorem card_booleanDomain : booleanDomain.card = 2 := by
  simp [booleanDomain]

/-- Equivalence between `booleanDomain = {0, 1} ⊂ ℚ` and `Bool` sending `0 ↦ false` and
`1 ↦ true`. -/
@[expose]
def booleanDomainEquivBool : booleanDomain ≃ Bool where
  toFun a := decide (a.1 = 1)
  invFun b := if b then ⟨1, by simp⟩ else ⟨0, by simp⟩
  left_inv := by
    rintro ⟨x, hx⟩
    rcases mem_booleanDomain_iff.1 hx with rfl | rfl <;> simp
  right_inv b := by cases b <;> simp

/-- `booleanDomainEquivBool` maps `0 ∈ booleanDomain` to `false`. -/
theorem booleanDomainEquivBool_zero : booleanDomainEquivBool ⟨0, by simp⟩ = false := by decide

/-- `booleanDomainEquivBool` maps `1 ∈ booleanDomain` to `true`. -/
theorem booleanDomainEquivBool_one : booleanDomainEquivBool ⟨1, by simp⟩ = true := by decide

/-- `booleanDomainEquivBool.symm false` has underlying rational value `0`. -/
theorem booleanDomainEquivBool_symm_false : (booleanDomainEquivBool.symm false : ℚ) = 0 := rfl

/-- `booleanDomainEquivBool.symm true` has underlying rational value `1`. -/
theorem booleanDomainEquivBool_symm_true : (booleanDomainEquivBool.symm true : ℚ) = 1 := rfl

/-- A constraint `R(x_{i₁}, …, x_{i_k})` over a constraint language `Γ` on `n` variables
`Fin n`. -/
@[ext]
structure Constraint {D : Finset K} (Γ : Language D) (n : ℕ) where
  /-- The relation `R ∈ Γ` applied by the constraint. -/
  rel : Relation D
  /-- Proof that `rel` belongs to `Γ`. -/
  rel_mem : rel ∈ Γ
  /-- Variable scope `(i₁, …, i_k) : Fin rel.arity → Fin n`. -/
  scope : Fin rel.arity → Fin n
  deriving DecidableEq

/-- Equivalence between `Constraint Γ n` and the finite dependent pair type
`Σ R : {R // R ∈ Γ}, (Fin R.1.arity → Fin n)`. -/
def Constraint.equivSigma {D : Finset K} (Γ : Language D) (n : ℕ) :
    Constraint Γ n ≃ Σ R : {R // R ∈ Γ}, (Fin R.1.arity → Fin n) where
  toFun c := ⟨⟨c.rel, c.rel_mem⟩, c.scope⟩
  invFun s := ⟨s.1.1, s.1.2, s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Finite type instance for `Constraint Γ n`. -/
instance Constraint.instFintype {D : Finset K} (Γ : Language D) (n : ℕ) :
    Fintype (Constraint Γ n) :=
  Fintype.ofEquiv _ (Constraint.equivSigma Γ n).symm

/-- Satisfaction of a constraint `c = R(x_{i₁}, …, x_{i_k})` by an assignment `φ : Fin n → D`. -/
@[expose]
def Constraint.SatisfiedBy {D : Finset K} {Γ : Language D} {n : ℕ}
    (c : Constraint Γ n) (φ : Fin n → D) : Prop :=
  (fun j ↦ φ (c.scope j)) ∈ c.rel.tuples

/-- Decidability of `Constraint.SatisfiedBy`. -/
instance Constraint.instDecidableSatisfiedBy [DecidableEq K] {D : Finset K} {Γ : Language D}
    {n : ℕ} (c : Constraint Γ n) (φ : Fin n → D) : Decidable (c.SatisfiedBy φ) :=
  inferInstanceAs (Decidable ((fun j ↦ φ (c.scope j)) ∈ c.rel.tuples))

/-- An instance `C = (X, D, C)` of `CSP(Γ)` on `n = numVars` variables `Fin numVars`. -/
@[ext]
structure Instance {D : Finset K} (Γ : Language D) where
  /-- Number `n = |X|` of variables. -/
  numVars : ℕ
  /-- Finite set of constraints over `Γ` on `Fin numVars`. -/
  constraints : Finset (Constraint Γ numVars)
  deriving DecidableEq

/-- The finite solution set `Sol(C) ⊆ D^n` of a `CSP(Γ)` instance `C`. -/
def Instance.solutions [DecidableEq K] {D : Finset K} {Γ : Language D}
    (C : Instance Γ) : Finset (Fin C.numVars → D) :=
  Finset.univ.filter fun φ ↦ ∀ c ∈ C.constraints, c.SatisfiedBy φ

/-- Characterization of membership in `C.solutions`. -/
theorem Instance.mem_solutions_iff [DecidableEq K] {D : Finset K} {Γ : Language D}
    {C : Instance Γ} {φ : Fin C.numVars → D} :
    φ ∈ C.solutions ↔ ∀ c ∈ C.constraints, c.SatisfiedBy φ := by
  simp [Instance.solutions]

/-- Definition 2.8 (`def:csp`, `main.tex:190–192`): the nonuniform decision problem `CSP(Γ)`,
consisting of all satisfiable instances of `Γ`. -/
def CSP [DecidableEq K] {D : Finset K} (Γ : Language D) : Set (Instance Γ) :=
  {C | C.solutions.Nonempty}

/-- Ambient solution point set `Sol(C) ⊆ K^n` obtained by coercing `Fin C.numVars → D` into
`Fin C.numVars → K`. -/
def Instance.solutionPoints [DecidableEq K] {D : Finset K} {Γ : Language D}
    (C : Instance Γ) : Set (Fin C.numVars → K) :=
  (fun (φ : Fin C.numVars → D) i ↦ (φ i : K)) '' (C.solutions : Set (Fin C.numVars → D))

/-- Membership characterization for `C.solutionPoints`. -/
theorem Instance.mem_solutionPoints_iff [DecidableEq K] {D : Finset K} {Γ : Language D}
    {C : Instance Γ} {x : Fin C.numVars → K} :
    x ∈ C.solutionPoints ↔ ∃ φ ∈ C.solutions, (fun i ↦ (φ i : K)) = x := by
  simp [Instance.solutionPoints]

/-- Every CSP solution point set `C.solutionPoints` is finite. -/
theorem Instance.solutionPoints_finite [DecidableEq K] {D : Finset K} {Γ : Language D}
    (C : Instance Γ) : C.solutionPoints.Finite :=
  C.solutions.finite_toSet.image _

/-- `C.solutionPoints` is empty if and only if `C.solutions` is empty. -/
theorem Instance.solutionPoints_eq_empty_iff [DecidableEq K] {D : Finset K} {Γ : Language D}
    (C : Instance Γ) : C.solutionPoints = ∅ ↔ C.solutions = ∅ :=
  (Set.image_eq_empty (f := fun (φ : Fin C.numVars → D) i ↦ (φ i : K))
    (s := (C.solutions : Set (Fin C.numVars → D)))).trans Finset.coe_eq_empty

/-- Definition 2.9 (`def:polymorph`, `main.tex:194–196`): an `m`-ary operation
`f : (Fin m → D) → D` is a polymorphism of (preserves) a relation `R ⊆ D^k`, defined directly via
`Cslib.Logic.IsPolymorphism`. -/
abbrev Relation.PreservedBy {D : Finset K} (R : Relation D) {m : ℕ}
    (f : (Fin m → D) → D) : Prop :=
  Cslib.Logic.IsPolymorphism f (R.tuples : Set (Fin R.arity → D))

/-- An `m`-ary operation `f : (Fin m → D) → D` is a polymorphism of a constraint language `Γ` if
it preserves every relation `R ∈ Γ`. -/
@[expose]
def Language.ClosedUnder {D : Finset K} (Γ : Language D) {m : ℕ}
    (f : (Fin m → D) → D) : Prop :=
  ∀ R ∈ Γ, R.PreservedBy f

/-- If `Γ` is closed under an `m`-ary polymorphism `f`, then the solution set `Sol(C)` of every
instance `C : Instance Γ` is preserved by `f`. -/
theorem Instance.isPolymorphism_solutions [DecidableEq K] {D : Finset K} {Γ : Language D}
    {m : ℕ} {f : (Fin m → D) → D} (hΓ : Γ.ClosedUnder f) (C : Instance Γ) :
    Cslib.Logic.IsPolymorphism f (C.solutions : Set (Fin C.numVars → D)) := by
  intro a ha
  change _ ∈ C.solutions
  rw [Instance.mem_solutions_iff]
  intro c hc
  exact hΓ c.rel c.rel_mem (fun r j ↦ a r (c.scope j)) fun r ↦
    (Instance.mem_solutions_iff.1 (ha r)) c hc

/-- Definition 3.1 (`def:minority`, `main.tex:592–594`): a constraint language `Γ` over `D` is
closed under a minority polymorphism if some `f : (Fin 3 → D) → D` satisfying
`PaperLib.Polymorphism.IsMinorityOp f` preserves every relation in `Γ`. -/
@[expose]
def Language.IsMinorityClosed {D : Finset K} (Γ : Language D) : Prop :=
  ∃ f : (Fin 3 → D) → D, IsMinorityOp f ∧ Γ.ClosedUnder f

/-- A constraint language `Γ` over `D` is closed under a majority polymorphism if some
`f : (Fin 3 → D) → D` satisfying `PaperLib.Polymorphism.IsMajorityOp f` preserves every relation
in `Γ`. -/
@[expose]
def Language.IsMajorityClosed {D : Finset K} (Γ : Language D) : Prop :=
  ∃ f : (Fin 3 → D) → D, IsMajorityOp f ∧ Γ.ClosedUnder f

/-- Definition 4.1 (`def:dual discriminator`, `main.tex:830–832`): a constraint language `Γ` over
`D` is closed under the dual discriminator polymorphism `∇` if some `f : (Fin 3 → D) → D`
satisfying `PaperLib.Polymorphism.IsDualDiscriminatorOp f` preserves every relation in `Γ`. -/
@[expose]
def Language.IsDualDiscriminatorClosed {D : Finset K} (Γ : Language D) : Prop :=
  ∃ f : (Fin 3 → D) → D, IsDualDiscriminatorOp f ∧ Γ.ClosedUnder f

/-- Equivalence between `Γ.IsDualDiscriminatorClosed` and closure under the canonical
`PaperLib.Polymorphism.dualDiscriminator`. -/
theorem Language.isDualDiscriminatorClosed_iff [DecidableEq K] {D : Finset K} (Γ : Language D) :
    Γ.IsDualDiscriminatorClosed ↔ Γ.ClosedUnder (dualDiscriminator (D := D)) := by
  refine ⟨fun ⟨f, hf, hΓ⟩ ↦ hf.eq_dualDiscriminator ▸ hΓ,
    fun hΓ ↦ ⟨dualDiscriminator, isDualDiscriminatorOp_dualDiscriminator, hΓ⟩⟩

/-- Every dual-discriminator-closed language is majority-closed. -/
theorem Language.IsDualDiscriminatorClosed.isMajorityClosed {D : Finset K} {Γ : Language D}
    (hΓ : Γ.IsDualDiscriminatorClosed) : Γ.IsMajorityClosed :=
  let ⟨f, hf, hcl⟩ := hΓ
  ⟨f, hf.isMajorityOp, hcl⟩

/-- The canonical Boolean minority operation `a ⊕ b ⊕ c` on `booleanDomain = {0, 1} ⊂ ℚ`. -/
@[expose]
def booleanMinorityOp (v : Fin 3 → booleanDomain) : booleanDomain :=
  booleanDomainEquivBool.symm
    (xor (xor (booleanDomainEquivBool (v 0)) (booleanDomainEquivBool (v 1)))
      (booleanDomainEquivBool (v 2)))

/-- `booleanDomainEquivBool` conjugates `booleanMinorityOp` to ternary `xor`. -/
theorem booleanDomainEquivBool_booleanMinorityOp (v : Fin 3 → booleanDomain) :
    booleanDomainEquivBool (booleanMinorityOp v) =
      xor (xor (booleanDomainEquivBool (v 0)) (booleanDomainEquivBool (v 1)))
        (booleanDomainEquivBool (v 2)) :=
  Equiv.apply_symm_apply _ _

/-- Action of `booleanMinorityOp` on `booleanDomainEquivBool.symm` images. -/
theorem booleanMinorityOp_symm (b₀ b₁ b₂ : Bool) :
    booleanMinorityOp (fun i ↦ booleanDomainEquivBool.symm (![b₀, b₁, b₂] i)) =
      booleanDomainEquivBool.symm (xor (xor b₀ b₁) b₂) := by
  simp [booleanMinorityOp]

/-- `booleanMinorityOp` is a minority operation on `booleanDomain`. -/
theorem isMinorityOp_booleanMinorityOp : IsMinorityOp booleanMinorityOp := by
  intro a b
  obtain ⟨ba, rfl⟩ := booleanDomainEquivBool.symm.surjective a
  obtain ⟨bb, rfl⟩ := booleanDomainEquivBool.symm.surjective b
  cases ba <;> cases bb <;> refine ⟨?_, ?_, ?_⟩ <;> simp [booleanMinorityOp]

/-- `booleanMinorityOp` is the unique minority operation on `booleanDomain = {0, 1}`. -/
theorem eq_booleanMinorityOp_of_isMinorityOp {f : (Fin 3 → booleanDomain) → booleanDomain}
    (hf : IsMinorityOp f) : f = booleanMinorityOp :=
  hf.eq_of_card_two (by simp [Fintype.card_coe]) isMinorityOp_booleanMinorityOp

/-- A Boolean constraint language `Γ` is minority-closed if and only if it is closed under
`booleanMinorityOp`. -/
theorem Language.isMinorityClosed_boolean_iff (Γ : Language booleanDomain) :
    Γ.IsMinorityClosed ↔ Γ.ClosedUnder booleanMinorityOp := by
  refine ⟨fun ⟨f, hf, hcl⟩ ↦ (eq_booleanMinorityOp_of_isMinorityOp hf) ▸ hcl,
    fun hcl ↦ ⟨booleanMinorityOp, isMinorityOp_booleanMinorityOp, hcl⟩⟩

/-! #### Example 2.10 (`example:CSP`, `main.tex:198–200`, `836`) -/

/-- The ternary domain `D = {0, 1, 2} ⊂ ℚ` of Example 2.10 (`example:CSP`). -/
@[expose] def ternaryDomain : Finset ℚ := {0, 1, 2}

/-- Domain element `0 ∈ {0, 1, 2}`. -/
@[expose] def td0 : ternaryDomain := ⟨0, by simp [ternaryDomain]⟩
/-- Domain element `1 ∈ {0, 1, 2}`. -/
@[expose] def td1 : ternaryDomain := ⟨1, by simp [ternaryDomain]⟩
/-- Domain element `2 ∈ {0, 1, 2}`. -/
@[expose] def td2 : ternaryDomain := ⟨2, by simp [ternaryDomain]⟩

/-- Exhaustive case split on `ternaryDomain`: every element is `td0`, `td1`, or `td2`. -/
theorem ternaryDomain_cases (u : ternaryDomain) : u = td0 ∨ u = td1 ∨ u = td2 := by
  rcases u with ⟨v, hv⟩
  simp only [ternaryDomain, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- The ternary relation `R₁ = {(0,1,1), (2,0,2), (2,2,1), (2,0,1), (2,1,1)}` of `example:CSP`. -/
abbrev exampleRel1 : Relation ternaryDomain where
  arity := 3
  tuples := {![td0, td1, td1], ![td2, td0, td2], ![td2, td2, td1],
    ![td2, td0, td1], ![td2, td1, td1]}

/-- The binary relation `R₂ = {(1,1), (2,1)}` of `example:CSP`. -/
abbrev exampleRel2 : Relation ternaryDomain where
  arity := 2
  tuples := {![td1, td1], ![td2, td1]}

/-- The constraint language `Γ = {R₁, R₂}` of `example:CSP`. -/
@[expose] def exampleCSPLanguage : Language ternaryDomain := {exampleRel1, exampleRel2}

/-- `exampleRel1` belongs to `exampleCSPLanguage`. -/
theorem exampleRel1_mem_exampleCSPLanguage : exampleRel1 ∈ exampleCSPLanguage := by
  simp [exampleCSPLanguage]

/-- The instance `C = ({x, y, z}, {0, 1, 2}, {R₁(x, y, z), R₂(x, z)})` of `example:CSP`. -/
abbrev exampleCSPInstance : Instance exampleCSPLanguage where
  numVars := 3
  constraints :=
    { ⟨exampleRel1, by simp [exampleCSPLanguage], id⟩,
      ⟨exampleRel2, by simp [exampleCSPLanguage], ![0, 2]⟩ }

/-- Example 2.10 (`example:CSP`, `main.tex:198–200`): the assignment `φ = (2, 0, 1)` satisfies
`exampleCSPInstance`. -/
theorem example_csp_solution :
    (![(⟨2, by simp [ternaryDomain]⟩ : ternaryDomain),
       ⟨0, by simp [ternaryDomain]⟩,
       ⟨1, by simp [ternaryDomain]⟩] : Fin exampleCSPInstance.numVars → ternaryDomain) ∈
      exampleCSPInstance.solutions := by
  let φ : Fin 3 → ternaryDomain := ![td2, td0, td1]
  change φ ∈ exampleCSPInstance.solutions
  rw [Instance.mem_solutions_iff]
  intro c hc
  simp only [exampleCSPInstance, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl
  · change (fun j : Fin 3 ↦ φ j) ∈ exampleRel1.tuples
    have heq : (fun j : Fin 3 ↦ φ j) = ![td2, td0, td1] := by
      ext j; fin_cases j <;> rfl
    rw [heq]; simp [exampleRel1]
  · change (fun j : Fin 2 ↦ φ (![(0 : Fin 3), 2] j)) ∈ exampleRel2.tuples
    have heq : (fun j : Fin 2 ↦ φ (![(0 : Fin 3), 2] j)) = ![td2, td1] := by
      ext j; fin_cases j <;> rfl
    rw [heq]; simp [exampleRel2]

/-- Observation in `main.tex:836`: both `R₁` and `R₂` from Example 2.10 (`example:CSP`) are
preserved by the dual discriminator polymorphism `∇`. -/
theorem example_csp_dualDiscriminatorClosed : exampleCSPLanguage.IsDualDiscriminatorClosed := by
  rw [Language.isDualDiscriminatorClosed_iff]
  have hdd_eq : ∀ v : Fin 3 → ternaryDomain,
      v 1 = v 2 → dualDiscriminator v = v 1 := fun v h ↦ by
    have hv : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
    rw [hv, h]
    exact (isDualDiscriminatorOp_iff.1 isDualDiscriminatorOp_dualDiscriminator).1 (v 0) (v 2)
  have hdd_ne : ∀ v : Fin 3 → ternaryDomain,
      v 1 ≠ v 2 → dualDiscriminator v = v 0 := fun v h ↦ by
    have hv : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
    rw [hv]
    exact (isDualDiscriminatorOp_iff.1 isDualDiscriminatorOp_dualDiscriminator).2 _ _ _ h
  intro R hR
  simp only [exampleCSPLanguage, Finset.mem_insert, Finset.mem_singleton] at hR
  have hdom : ∀ u : ternaryDomain, u = td0 ∨ u = td1 ∨ u = td2 := by
    rintro ⟨v, hv⟩
    simp only [ternaryDomain, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have h02 : td0 ≠ td2 := by decide
  have h12 : td1 ≠ td2 := by decide
  have h01 : td0 ≠ td1 := by decide
  rcases hR with rfl | rfl
  · change Cslib.Logic.IsPolymorphism dualDiscriminator
      (exampleRel1.tuples : Set (Fin 3 → ternaryDomain))
    have hmem : ∀ t : Fin 3 → ternaryDomain, t ∈ exampleRel1.tuples ↔
        (t 0 = td0 ∧ t 1 = td1 ∧ t 2 = td1) ∨
        (t 0 = td2 ∧ t 2 = td1) ∨
        (t 0 = td2 ∧ t 1 = td0 ∧ t 2 = td2) := by
      intro t
      have ht : t = ![t 0, t 1, t 2] := by ext j; fin_cases j <;> rfl
      have hvec : ∀ a₀ a₁ a₂ b₀ b₁ b₂ : ternaryDomain,
          (![a₀, a₁, a₂] : Fin 3 → ternaryDomain) = ![b₀, b₁, b₂] ↔
            a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ := fun a₀ a₁ a₂ b₀ b₁ b₂ ↦
        ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩,
          fun ⟨h0, h1, h2⟩ ↦ by funext j; fin_cases j <;> simp [h0, h1, h2]⟩
      conv_lhs => rw [ht]
      change ![t 0, t 1, t 2] ∈ ({![td0, td1, td1], ![td2, td0, td2], ![td2, td2, td1],
        ![td2, td0, td1], ![td2, td1, td1]} : Finset _) ↔ _
      simp only [Finset.mem_insert, Finset.mem_singleton, hvec]
      rcases hdom (t 0) with h0 | h0 | h0 <;>
        rcases hdom (t 1) with h1 | h1 | h1 <;>
        rcases hdom (t 2) with h2 | h2 | h2 <;>
        simp [h0, h1, h2, h01, h01.symm, h02, h02.symm, h12, h12.symm]
    intro (a : Fin 3 → Fin 3 → ternaryDomain) ha
    refine (hmem fun j ↦ dualDiscriminator (fun i ↦ a i j)).2 ?_
    have heq' : ∀ j : Fin 3, a 1 j = a 2 j →
        dualDiscriminator (fun i ↦ a i j) = a 1 j := fun j h ↦ hdd_eq _ h
    have hne' : ∀ j : Fin 3, a 1 j ≠ a 2 j →
        dualDiscriminator (fun i ↦ a i j) = a 0 j := fun j h ↦ hdd_ne _ h
    rcases (hmem (a 1)).1 (ha 1) with ⟨h10, h11, h12'⟩ | ⟨h10, h12'⟩ | ⟨h10, h11, h12'⟩ <;>
      rcases (hmem (a 2)).1 (ha 2) with ⟨h20, h21, h22'⟩ | ⟨h20, h22'⟩ | ⟨h20, h21, h22'⟩
    · exact Or.inl ⟨(heq' 0 (h10.trans h20.symm)).trans h10,
        (heq' 1 (h11.trans h21.symm)).trans h11, (heq' 2 (h12'.trans h22'.symm)).trans h12'⟩
    · have hc0 := hne' 0 (by rw [h10, h20]; exact h02)
      have hc2 := (heq' 2 (h12'.trans h22'.symm)).trans h12'
      rcases (hmem (a 0)).1 (ha 0) with ⟨h00, h01', _⟩ | ⟨h00, _⟩ | ⟨h00, _, _⟩
      · by_cases hb : a 1 1 = a 2 1
        · exact Or.inl ⟨hc0.trans h00, (heq' 1 hb).trans h11, hc2⟩
        · exact Or.inl ⟨hc0.trans h00, (hne' 1 hb).trans h01', hc2⟩
      · exact Or.inr (Or.inl ⟨hc0.trans h00, hc2⟩)
      · exact Or.inr (Or.inl ⟨hc0.trans h00, hc2⟩)
    · have hc0 := hne' 0 (by rw [h10, h20]; exact h02)
      have hc1 := hne' 1 (by rw [h11, h21]; exact h01.symm)
      have hc2 := hne' 2 (by rw [h12', h22']; exact h12)
      rcases (hmem (a 0)).1 (ha 0) with ⟨h00, h01', h02'⟩ | ⟨h00, h02'⟩ | ⟨h00, h01', h02'⟩
      · exact Or.inl ⟨hc0.trans h00, hc1.trans h01', hc2.trans h02'⟩
      · exact Or.inr (Or.inl ⟨hc0.trans h00, hc2.trans h02'⟩)
      · exact Or.inr (Or.inr ⟨hc0.trans h00, hc1.trans h01', hc2.trans h02'⟩)
    · have hc0 := hne' 0 (by rw [h10, h20]; exact h02.symm)
      have hc2 := (heq' 2 (h12'.trans h22'.symm)).trans h12'
      rcases (hmem (a 0)).1 (ha 0) with ⟨h00, h01', _⟩ | ⟨h00, _⟩ | ⟨h00, _, _⟩
      · by_cases hb : a 1 1 = a 2 1
        · exact Or.inl ⟨hc0.trans h00, (heq' 1 hb).trans (hb.trans h21), hc2⟩
        · exact Or.inl ⟨hc0.trans h00, (hne' 1 hb).trans h01', hc2⟩
      · exact Or.inr (Or.inl ⟨hc0.trans h00, hc2⟩)
      · exact Or.inr (Or.inl ⟨hc0.trans h00, hc2⟩)
    · exact Or.inr (Or.inl ⟨(heq' 0 (h10.trans h20.symm)).trans h10,
        (heq' 2 (h12'.trans h22'.symm)).trans h12'⟩)
    · have hc0 := (heq' 0 (h10.trans h20.symm)).trans h10
      have hc2 := hne' 2 (by rw [h12', h22']; exact h12)
      rcases (hmem (a 0)).1 (ha 0) with ⟨_, _, h02'⟩ | ⟨_, h02'⟩ | ⟨_, h01', h02'⟩
      · exact Or.inr (Or.inl ⟨hc0, hc2.trans h02'⟩)
      · exact Or.inr (Or.inl ⟨hc0, hc2.trans h02'⟩)
      · by_cases hb : a 1 1 = a 2 1
        · exact Or.inr (Or.inr ⟨hc0, (heq' 1 hb).trans (hb.trans h21), hc2.trans h02'⟩)
        · exact Or.inr (Or.inr ⟨hc0, (hne' 1 hb).trans h01', hc2.trans h02'⟩)
    · have hc0 := hne' 0 (by rw [h10, h20]; exact h02.symm)
      have hc1 := hne' 1 (by rw [h11, h21]; exact h01)
      have hc2 := hne' 2 (by rw [h12', h22']; exact h12.symm)
      rcases (hmem (a 0)).1 (ha 0) with ⟨h00, h01', h02'⟩ | ⟨h00, h02'⟩ | ⟨h00, h01', h02'⟩
      · exact Or.inl ⟨hc0.trans h00, hc1.trans h01', hc2.trans h02'⟩
      · exact Or.inr (Or.inl ⟨hc0.trans h00, hc2.trans h02'⟩)
      · exact Or.inr (Or.inr ⟨hc0.trans h00, hc1.trans h01', hc2.trans h02'⟩)
    · have hc0 := (heq' 0 (h10.trans h20.symm)).trans h10
      have hc2 := hne' 2 (by rw [h12', h22']; exact h12.symm)
      rcases (hmem (a 0)).1 (ha 0) with ⟨_, _, h02'⟩ | ⟨_, h02'⟩ | ⟨_, h01', h02'⟩
      · exact Or.inr (Or.inl ⟨hc0, hc2.trans h02'⟩)
      · exact Or.inr (Or.inl ⟨hc0, hc2.trans h02'⟩)
      · by_cases hb : a 1 1 = a 2 1
        · exact Or.inr (Or.inr ⟨hc0, (heq' 1 hb).trans h11, hc2.trans h02'⟩)
        · exact Or.inr (Or.inr ⟨hc0, (hne' 1 hb).trans h01', hc2.trans h02'⟩)
    · exact Or.inr (Or.inr ⟨(heq' 0 (h10.trans h20.symm)).trans h10,
        (heq' 1 (h11.trans h21.symm)).trans h11, (heq' 2 (h12'.trans h22'.symm)).trans h12'⟩)
  · change Cslib.Logic.IsPolymorphism dualDiscriminator
      (exampleRel2.tuples : Set (Fin 2 → ternaryDomain))
    have hmem : ∀ t : Fin 2 → ternaryDomain, t ∈ exampleRel2.tuples ↔
        (t 0 = td1 ∨ t 0 = td2) ∧ t 1 = td1 := by
      intro t
      have ht : t = ![t 0, t 1] := by ext j; fin_cases j <;> rfl
      conv_lhs => rw [ht]
      change ![t 0, t 1] ∈ ({![td1, td1], ![td2, td1]} : Finset _) ↔ _
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h | h)
        · exact ⟨Or.inl (congrFun h 0), congrFun h 1⟩
        · exact ⟨Or.inr (congrFun h 0), congrFun h 1⟩
      · rintro ⟨h0 | h0, h1⟩
        · left; funext j; fin_cases j <;> simp [h0, h1]
        · right; funext j; fin_cases j <;> simp [h0, h1]
    intro (a : Fin 3 → Fin 2 → ternaryDomain) ha
    refine (hmem fun j ↦ dualDiscriminator (fun i ↦ a i j)).2 ?_
    obtain ⟨h00, _⟩ := (hmem (a 0)).1 (ha 0)
    obtain ⟨h10, h11⟩ := (hmem (a 1)).1 (ha 1)
    obtain ⟨_, h21⟩ := (hmem (a 2)).1 (ha 2)
    refine ⟨?_, (hdd_eq (fun i ↦ a i 1) (h11.trans h21.symm)).trans h11⟩
    rcases isDualDiscriminatorOp_dualDiscriminator.apply_eq_first_or_second (fun j ↦ a j 0)
      with h | h <;> rw [h] <;> assumption

end CSPAndPolymorphisms

/-! ### Section 2.3: The ideal–CSP correspondence (`sect:idealCSP`) -/

section IdealCSPCorrespondence

/-- The domain polynomial `∏ a ∈ D, (X i - C a)` in `K[x₀, …, x_{n-1}]` (`main.tex:204–212`),
abbreviating `PaperLib.MonomialOrder.domainPoly`. -/
noncomputable abbrev domainPolynomial {K : Type*} [CommRing K] (D : Finset K) {n : ℕ}
    (i : Fin n) : MvPolynomial (Fin n) K :=
  PaperLib.MonomialOrder.domainPoly D i

/-- Over `booleanDomain = {0, 1}`, `domainPolynomial booleanDomain j = X j ^ 2 - X j`. -/
theorem domainPolynomial_booleanDomain {n : ℕ} (j : Fin n) :
    domainPolynomial booleanDomain j = X j ^ 2 - X j := by
  have h01 : (0 : ℚ) ∉ ({1} : Finset ℚ) := by simp
  rw [domainPolynomial, booleanDomain, domainPoly_insert h01, domainPoly_singleton, map_zero,
    map_one, sub_zero]
  ring

/-- The combinatorial ideal `I_C := I(Sol(C)) ⊆ K[x₀, …, x_{n-1}]` of a `CSP(Γ)` instance `C`
(`main.tex:206`, `547`). -/
noncomputable def Instance.combinatorialIdeal {K : Type*} [Field K] [DecidableEq K]
    {D : Finset K} {Γ : Language D} (C : Instance Γ) :
    Ideal (MvPolynomial (Fin C.numVars) K) :=
  MvPolynomial.vanishingIdeal K C.solutionPoints

/-- Membership in `C.combinatorialIdeal`: `f ∈ I_C` iff `f` vanishes on every solution `φ ∈ Sol(C)`.
-/
theorem Instance.mem_combinatorialIdeal_iff {K : Type*} [Field K] [DecidableEq K]
    {D : Finset K} {Γ : Language D} {C : Instance Γ}
    {f : MvPolynomial (Fin C.numVars) K} :
    f ∈ C.combinatorialIdeal ↔
      ∀ φ ∈ C.solutions, MvPolynomial.eval (fun i ↦ (φ i : K)) f = 0 := by
  simp [Instance.combinatorialIdeal, Instance.solutionPoints, MvPolynomial.mem_vanishingIdeal_iff]

/-- Every domain polynomial `domainPolynomial D i` belongs to `C.combinatorialIdeal`. -/
theorem Instance.domainPolynomial_mem_combinatorialIdeal {K : Type*} [Field K] [DecidableEq K]
    {D : Finset K} {Γ : Language D} (C : Instance Γ) (i : Fin C.numVars) :
    domainPolynomial D i ∈ C.combinatorialIdeal :=
  domainPoly_mem_vanishingIdeal <| by
    rintro _ ⟨φ, _, rfl⟩
    exact (φ i).2

/-- Ideal–CSP variety correspondence (`main.tex:206`): `V(I_C) = Sol(C)` over every field `K`. -/
@[simp]
theorem Instance.zeroLocus_combinatorialIdeal {K : Type*} [Field K] [DecidableEq K]
    {D : Finset K} {Γ : Language D} (C : Instance Γ) :
    zeroLocus K C.combinatorialIdeal = C.solutionPoints :=
  zeroLocus_vanishingIdeal_eq_of_finite C.solutionPoints_finite

/-- Every combinatorial ideal `I_C` is radical (`main.tex:206`). -/
theorem Instance.isRadical_combinatorialIdeal {K : Type*} [Field K] [DecidableEq K]
    {D : Finset K} {Γ : Language D} (C : Instance Γ) :
    C.combinatorialIdeal.IsRadical :=
  isRadical_of_domainPoly_mem (fun _ ↦ D) C.combinatorialIdeal
    C.domainPolynomial_mem_combinatorialIdeal

/-- Strong Nullstellensatz criterion for generating `I_C`: any ideal `J` containing all domain
polynomials whose zero locus equals `C.solutionPoints` coincides with `C.combinatorialIdeal`. -/
theorem Instance.eq_combinatorialIdeal_of_zeroLocus_eq {K : Type*} [Field K] [DecidableEq K]
    {D : Finset K} {Γ : Language D} (C : Instance Γ)
    (J : Ideal (MvPolynomial (Fin C.numVars) K))
    (hdom : ∀ i : Fin C.numVars, domainPolynomial D i ∈ J)
    (hloc : zeroLocus K J = C.solutionPoints) :
    J = C.combinatorialIdeal := by
  change J = MvPolynomial.vanishingIdeal K C.solutionPoints
  rw [← vanishingIdeal_zeroLocus_eq_of_domainPoly_mem (fun _ ↦ D) J hdom, hloc]

/-- Weak Nullstellensatz for combinatorial ideals (`main.tex:314–325`): `1 ∈ I_C` if and only if
`Sol(C) = ∅`. -/
theorem Instance.one_mem_combinatorialIdeal_iff {K : Type*} [Field K] [DecidableEq K]
    {D : Finset K} {Γ : Language D} (C : Instance Γ) :
    (1 : MvPolynomial (Fin C.numVars) K) ∈ C.combinatorialIdeal ↔ C.solutions = ∅ := by
  rw [one_mem_iff_zeroLocus_eq_empty_of_domainPoly_mem (fun _ ↦ D) C.combinatorialIdeal
    C.domainPolynomial_mem_combinatorialIdeal,
    C.zeroLocus_combinatorialIdeal, C.solutionPoints_eq_empty_iff]

end IdealCSPCorrespondence

/-! ### Section 2.4: Gröbner bases (`sect:GBbasics`) -/

section GroebnerPreliminaries

/-- Definition 2.11 (`def:lex and grlex`, `main.tex:343–349`): both `MonomialOrder.lex` and
`MonomialOrder.degLex` on `Fin n` order variables as `x₀ > x₁ > … > x_{n-1}` (corresponding to
the paper's 1-indexed `x₁ > x₂ > … > xₙ`). -/
theorem var_order_lex_and_degLex {n : ℕ} {i j : Fin n} (hij : i < j) :
    Finsupp.single j 1 ≺[_root_.MonomialOrder.lex] Finsupp.single i 1 ∧
      Finsupp.single j 1 ≺[_root_.MonomialOrder.degLex] Finsupp.single i 1 := by
  refine ⟨?_, ?_⟩
  · rw [_root_.MonomialOrder.lex_lt_iff]
    exact Finsupp.Lex.single_lt_iff.2 hij
  · rw [_root_.MonomialOrder.degLex_single_lt_iff]
    exact hij

/-- Example 2.14 (`main.tex:386–390`): under `degLex` on `ℚ[x, y]` (`x = X 0 > y = X 1`),
dividing `f = x y² - y³` by `G = {x y - 1, y² - 1}` admits both the nonzero remainder `x - y` and
the zero remainder `0`. -/
theorem example_nonunique_division :
    _root_.MonomialOrder.degLex.IsRemainder
        ((X 0 : MvPolynomial (Fin 2) ℚ) * X 1 ^ 2 - X 1 ^ 3)
        {(X 0 : MvPolynomial (Fin 2) ℚ) * X 1 - 1, X 1 ^ 2 - 1} (X 0 - X 1) ∧
      _root_.MonomialOrder.degLex.IsRemainder
        ((X 0 : MvPolynomial (Fin 2) ℚ) * X 1 ^ 2 - X 1 ^ 3)
        {(X 0 : MvPolynomial (Fin 2) ℚ) * X 1 - 1, X 1 ^ 2 - 1} 0 ∧
      (X 0 - X 1 : MvPolynomial (Fin 2) ℚ) ≠ 0 := by
  classical
  let m := _root_.MonomialOrder.degLex (σ := Fin 2)
  let x : MvPolynomial (Fin 2) ℚ := X 0
  let y : MvPolynomial (Fin 2) ℚ := X 1
  let f : MvPolynomial (Fin 2) ℚ := x * y ^ 2 - y ^ 3
  let g₁ : MvPolynomial (Fin 2) ℚ := x * y - 1
  let g₂ : MvPolynomial (Fin 2) ℚ := y ^ 2 - 1
  let G : Set (MvPolynomial (Fin 2) ℚ) := {g₁, g₂}
  let e : ℕ → ℕ → (Fin 2 →₀ ℕ) := fun a b ↦ Finsupp.single 0 a + Finsupp.single 1 b
  have he_app : ∀ a b (i : Fin 2), e a b i = if i = 0 then a else b := by
    intro a b i
    fin_cases i <;> simp [e]
  have he_deg : ∀ a b, (e a b).degree = a + b := by
    intro a b
    simp [e, map_add, Finsupp.degree_single]
  have hmon : ∀ a b, (X 0 : MvPolynomial (Fin 2) ℚ) ^ a * (X 1) ^ b = monomial (e a b) 1 := by
    intro a b
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one]
  have hf_eq : f = monomial (e 1 2) 1 - monomial (e 0 3) 1 := by
    change x * y ^ 2 - y ^ 3 = _
    have h1 : x * y ^ 2 = monomial (e 1 2) 1 := by simpa [x, y] using hmon 1 2
    have h2 : y ^ 3 = monomial (e 0 3) 1 := by simpa [y] using hmon 0 3
    rw [h1, h2]
  have hg₁_eq : g₁ = monomial (e 1 1) 1 - monomial (e 0 0) 1 := by
    have h1 : x * y = monomial (e 1 1) 1 := by simpa [x, y] using hmon 1 1
    have h0 : (1 : MvPolynomial (Fin 2) ℚ) = monomial (e 0 0) 1 := by simp [e]
    rw [show g₁ = x * y - 1 from rfl, h1, h0]
  have hg₂_eq : g₂ = monomial (e 0 2) 1 - monomial (e 0 0) 1 := by
    have h1 : y ^ 2 = monomial (e 0 2) 1 := by simpa [y] using hmon 0 2
    have h0 : (1 : MvPolynomial (Fin 2) ℚ) = monomial (e 0 0) 1 := by simp [e]
    rw [show g₂ = y ^ 2 - 1 from rfl, h1, h0]
  have hxy_eq : x - y = monomial (e 1 0) 1 - monomial (e 0 1) 1 := by
    have h1 : x = monomial (e 1 0) 1 := by simpa [x] using hmon 1 0
    have h2 : y = monomial (e 0 1) 1 := by simpa [y] using hmon 0 1
    rw [h1, h2]
  have hdeg_bin : ∀ {α β : Fin 2 →₀ ℕ}, β ≺[m] α →
      m.degree (monomial α (1 : ℚ) - monomial β 1) = α ∧
        monomial α (1 : ℚ) - monomial β 1 ≠ 0 := by
    intro α β hlt
    have hne_αβ : β ≠ α := fun h ↦ lt_irrefl _ (h ▸ hlt)
    have hcoeff : (monomial α (1 : ℚ) - monomial β 1).coeff α = 1 := by
      simp [coeff_monomial, hne_αβ]
    have hne : monomial α (1 : ℚ) - monomial β 1 ≠ 0 := fun h ↦ by simp [h] at hcoeff
    refine ⟨m.toSyn.injective (le_antisymm ?_
      (m.le_degree (mem_support_iff.2 (hcoeff.symm ▸ one_ne_zero)))), hne⟩
    refine m.degree_le_iff.2 fun c hc ↦ ?_
    rcases Finset.mem_union.1 (support_sub _ _ _ hc) with h1 | h2
    · rw [Finset.mem_singleton.1 (support_monomial_subset h1)]
    · rw [Finset.mem_singleton.1 (support_monomial_subset h2)]
      exact hlt.le
  have hlt_f : e 0 3 ≺[m] e 1 2 := by
    rw [_root_.MonomialOrder.degLex_lt_iff, Finsupp.DegLex.lt_iff]
    right
    refine ⟨by simp [he_deg], ⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j), by simp [he_app]⟩⟩
  have hlt_g₁ : e 0 0 ≺[m] e 1 1 := by
    rw [_root_.MonomialOrder.degLex_lt_iff, Finsupp.DegLex.lt_iff]
    left
    simp [he_deg]
  have hlt_g₂ : e 0 0 ≺[m] e 0 2 := by
    rw [_root_.MonomialOrder.degLex_lt_iff, Finsupp.DegLex.lt_iff]
    left
    simp [he_deg]
  have hlt_xy : e 0 1 ≺[m] e 1 0 := by
    rw [_root_.MonomialOrder.degLex_lt_iff, Finsupp.DegLex.lt_iff]
    right
    refine ⟨by simp [he_deg], ⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j), by simp [he_app]⟩⟩
  obtain ⟨hdeg_f, hf_ne⟩ := hdeg_bin hlt_f
  rw [← hf_eq] at hdeg_f hf_ne
  obtain ⟨hdeg_g₁, hg₁_ne⟩ := hdeg_bin hlt_g₁
  rw [← hg₁_eq] at hdeg_g₁ hg₁_ne
  obtain ⟨hdeg_g₂, hg₂_ne⟩ := hdeg_bin hlt_g₂
  rw [← hg₂_eq] at hdeg_g₂ hg₂_ne
  obtain ⟨hdeg_xy, hxy_ne⟩ := hdeg_bin hlt_xy
  rw [← hxy_eq] at hdeg_xy hxy_ne
  have hdeg_y : m.degree y = e 0 1 ∧ y ≠ 0 := by
    have hy : y = monomial (e 0 1) 1 := by simpa [y] using hmon 0 1
    refine ⟨by rw [hy, m.degree_monomial, ite_eq_right one_ne_zero], fun h ↦ ?_⟩
    have hc : y.coeff (e 0 1) = 1 := by simp [hy]
    simp [h] at hc
  have he_add : ∀ a₁ b₁ a₂ b₂, e a₁ b₁ + e a₂ b₂ = e (a₁ + a₂) (b₁ + b₂) := by
    intro a₁ b₁ a₂ b₂
    ext i
    fin_cases i <;> simp [e]
  have hg₁_mem : g₁ ∈ G := Set.mem_insert g₁ {g₂}
  have hg₂_mem : g₂ ∈ G := Set.mem_insert_of_mem g₁ rfl
  refine ⟨?_, ?_, hxy_ne⟩
  · -- First division: `f = (x - y) * g₂ + (x - y)`.
    let q : G →₀ MvPolynomial (Fin 2) ℚ := Finsupp.single ⟨g₂, hg₂_mem⟩ (x - y)
    refine _root_.MonomialOrder.isRemainder_iff.2 ⟨⟨q, ?_, ?_⟩, ?_⟩
    · simp only [q, Finsupp.linearCombination_single, smul_eq_mul]
      change x * y ^ 2 - y ^ 3 = (x - y) * (y ^ 2 - 1) + (x - y)
      ring
    · intro b
      by_cases hb : b = ⟨g₂, hg₂_mem⟩
      · subst hb
        simp only [q, Finsupp.single_eq_same]
        rw [_root_.MonomialOrder.toWithBotSyn_withBotDegree_add_le_iff hg₂_ne hxy_ne hf_ne,
          hdeg_g₂, hdeg_xy, hdeg_f, ← map_add, he_add]
      · have hqb : q b = 0 := Finsupp.single_eq_of_ne hb
        simp [hqb]
    · intro c hc b hb _ hle
      have hc_cases : c = e 1 0 ∨ c = e 0 1 := by
        rw [hxy_eq] at hc
        rcases Finset.mem_union.1 (support_sub _ _ _ hc) with h1 | h2
        · exact Or.inl (Finset.mem_singleton.1 (support_monomial_subset h1))
        · exact Or.inr (Finset.mem_singleton.1 (support_monomial_subset h2))
      rcases hb with rfl | rfl
      · rw [hdeg_g₁] at hle
        rcases hc_cases with rfl | rfl
        · have := hle 1; simp [he_app] at this
        · have := hle 0; simp [he_app] at this
      · rw [hdeg_g₂] at hle
        rcases hc_cases with rfl | rfl <;> { have := hle 1; simp [he_app] at this }
  · -- Second division: `f = y * g₁ + (-y) * g₂ + 0`.
    refine isRemainder_zero_of_finset_sum (s := Finset.univ) ![y, -y] ![g₁, g₂]
      (fun i _ ↦ by fin_cases i; exacts [hg₁_mem, hg₂_mem])
      (by
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        change x * y ^ 2 - y ^ 3 = y * (x * y - 1) + (-y) * (y ^ 2 - 1)
        ring) ?_
    intro i _ _ _
    fin_cases i
    · dsimp
      rw [hdeg_g₁, hdeg_y.1, hdeg_f, ← map_add, he_add]
    · dsimp
      rw [m.degree_neg, hdeg_g₂, hdeg_y.1, hdeg_f, ← map_add, he_add]
      exact hlt_f.le

/-- Proposition 2.17 (`th:gbprop`, `main.tex:409–420`): every polynomial `f ∈ K[X]` has a unique
remainder on division by a Gröbner basis `G` of `I`. -/
theorem groebner_division_unique {σ K : Type*} [Field K] (m : _root_.MonomialOrder σ)
    {G : Set (MvPolynomial σ K)} {I : Ideal (MvPolynomial σ K)} (hG : m.IsGroebnerBasis G I)
    (f : MvPolynomial σ K) :
    ∃! r, m.IsRemainder f G r :=
  hG.existsUnique_isRemainder (fun _ _ hg0 ↦ m.isUnit_leadingCoeff.2 hg0) f

/-- Corollary 2.18 (`th:imp`, `main.tex:422–424`): for a Gröbner basis `G` of `I ⊆ K[X]`, `f ∈ I`
if and only if `0` is the remainder of `f` on division by `G`. -/
theorem groebner_mem_iff {σ K : Type*} [Field K] (m : _root_.MonomialOrder σ)
    {G : Set (MvPolynomial σ K)} {I : Ideal (MvPolynomial σ K)} (hG : m.IsGroebnerBasis G I)
    (f : MvPolynomial σ K) :
    f ∈ I ↔ m.IsRemainder f G 0 :=
  hG.isRemainder_zero_iff_mem.symm

/-- Theorem 2.21 (`th:crit`, Buchberger's criterion, `main.tex:444–446`): a generating set `G` of
`I ⊆ K[X]` is a Gröbner basis of `I` if and only if every `S`-polynomial `S(g₁, g₂)` of distinct
elements `g₁, g₂ ∈ G` has remainder `0` on division by `G`. -/
theorem buchberger_criterion {σ K : Type*} [Field K] (m : _root_.MonomialOrder σ)
    {G : Set (MvPolynomial σ K)} {I : Ideal (MvPolynomial σ K)} (hspan : I = Ideal.span G) :
    m.IsGroebnerBasis G I ↔
      ∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ ≠ g₂ → m.IsRemainder (m.sPolynomial g₁ g₂) G 0 := by
  rw [m.isGroebnerBasis_iff_span_eq_and_isRemainder_sPolynomial_zero
    (fun _ _ hg0 ↦ m.isUnit_leadingCoeff.2 hg0)]
  refine ⟨fun ⟨_, h⟩ g₁ hg₁ g₂ hg₂ _ ↦ h g₁ hg₁ g₂ hg₂,
    fun h ↦ ⟨hspan.symm, fun g₁ hg₁ g₂ hg₂ ↦ ?_⟩⟩
  by_cases hne : g₁ = g₂
  · subst hne
    simp [_root_.MonomialOrder.sPolynomial_self]
  · exact h g₁ hg₁ g₂ hg₂ hne

/-- Proposition 2.22 (`th:rel_prime`, `main.tex:454–457`): if `f, g ∈ G ⊆ K[X]` have relatively
prime leading monomials (`m.degree f ⊔ m.degree g = m.degree f + m.degree g`), then `S(f, g)` has
remainder `0` on division by `G`. -/
theorem sPolynomial_remainder_zero_of_relPrime {σ K : Type*} [Field K]
    (m : _root_.MonomialOrder σ) {G : Set (MvPolynomial σ K)} {f g : MvPolynomial σ K}
    (hf : f ∈ G) (hg : g ∈ G)
    (hcop : m.degree f ⊔ m.degree g = m.degree f + m.degree g) :
    m.IsRemainder (m.sPolynomial f g) G 0 :=
  isRemainder_sPolynomial_zero_of_sup_eq_add hf hg hcop

end GroebnerPreliminaries

/-! ### Section 2.5: The Ideal Membership Problem `IMP(Γ)` and `d`-truncated bases (`sec:IMPdef`) -/

section IMPAndTruncatedBases

/-- Definition 2.23 (`def:IMP`, `main.tex:549–552`): an input pair `(C, f)` to `IMP(Γ)` over `ℚ`,
consisting of a `CSP(Γ)` instance `C` and a polynomial `f ∈ ℚ[x₀, …, x_{n-1}]`. -/
@[ext]
structure IMPInput {D : Finset ℚ} (Γ : Language D) where
  /-- The `CSP(Γ)` instance `C = (X, D, C)`. -/
  inst : Instance Γ
  /-- The query polynomial `f ∈ ℚ[X]`. -/
  poly : MvPolynomial (Fin inst.numVars) ℚ
  deriving DecidableEq

/-- Definition 2.23 (`def:IMP`, `main.tex:549–552`): the Ideal Membership Problem `IMP(Γ)` over
`ℚ`, deciding whether `f ∈ I_C`. -/
def IMP {D : Finset ℚ} (Γ : Language D) : Set (IMPInput Γ) :=
  {inp | inp.poly ∈ inp.inst.combinatorialIdeal}

/-- Membership in `IMP Γ`. -/
@[simp]
theorem mem_imp_iff {D : Finset ℚ} {Γ : Language D} {inp : IMPInput Γ} :
    inp ∈ IMP Γ ↔ inp.poly ∈ inp.inst.combinatorialIdeal :=
  Iff.rfl

/-- Degree-bounded input pair `(C, f)` for `IMP_d(Γ)` with `f.totalDegree ≤ d`. -/
@[ext]
structure IMPdInput {D : Finset ℚ} (Γ : Language D) (d : ℕ) where
  /-- The `CSP(Γ)` instance `C = (X, D, C)`. -/
  inst : Instance Γ
  /-- The query polynomial `f ∈ ℚ[X]`. -/
  poly : MvPolynomial (Fin inst.numVars) ℚ
  /-- Degree bound `deg(f) ≤ d`. -/
  totalDegree_le : poly.totalDegree ≤ d
  deriving DecidableEq

/-- Definition 2.23 (`def:IMP`, `main.tex:549–552`): the degree-`d` Ideal Membership Problem
`IMP_d(Γ)` over `ℚ`. -/
def IMPd {D : Finset ℚ} (Γ : Language D) (d : ℕ) : Set (IMPdInput Γ d) :=
  {inp | inp.poly ∈ inp.inst.combinatorialIdeal}

/-- Membership in `IMPd Γ d`. -/
@[simp]
theorem mem_impd_iff {D : Finset ℚ} {Γ : Language D} {d : ℕ} {inp : IMPdInput Γ d} :
    inp ∈ IMPd Γ d ↔ inp.poly ∈ inp.inst.combinatorialIdeal :=
  Iff.rfl

/-- A bounded-degree ideal membership proof certificate for `f ∈ I_C`: a finite list of
cofactor–generator pairs `(h_j, g_j)` such that `f = ∑_j h_j g_j`, every `g_j ∈ I_C`, and every
summand satisfies `deg(h_j) + deg(g_j) ≤ deg(f)` (hence `deg(h_j g_j) ≤ deg(f)`). -/
@[expose]
def IsMembershipProof {K : Type*} [Field K] [DecidableEq K] {D : Finset K} {Γ : Language D}
    (C : Instance Γ) (f : MvPolynomial (Fin C.numVars) K)
    (cert : List (MvPolynomial (Fin C.numVars) K × MvPolynomial (Fin C.numVars) K)) : Prop :=
  f = (cert.map fun p ↦ p.1 * p.2).sum ∧
    ∀ p ∈ cert, p.2 ∈ C.combinatorialIdeal ∧
      (p.1 * p.2).totalDegree ≤ f.totalDegree ∧
      (p.1 ≠ 0 → p.2 ≠ 0 → p.1.totalDegree + p.2.totalDegree ≤ f.totalDegree)

/-- A Gröbner membership proof certificate for `f ∈ I_C` relative to a specific (possibly
truncated) basis `G ⊆ I_C`: a valid `IsMembershipProof` whose generators `g_j` all lie in `G` and
satisfy the standard `degLex` representation bound `deg(g_j) + deg(h_j) ≤ deg(f)`. -/
@[expose]
def IsGroebnerMembershipProof {K : Type*} [Field K] [DecidableEq K] {D : Finset K}
    {Γ : Language D} (C : Instance Γ) (G : Set (MvPolynomial (Fin C.numVars) K))
    (f : MvPolynomial (Fin C.numVars) K)
    (cert : List (MvPolynomial (Fin C.numVars) K × MvPolynomial (Fin C.numVars) K)) : Prop :=
  IsMembershipProof C f cert ∧
    ∀ p ∈ cert, p.2 ∈ G ∧
      (p.1 ≠ 0 → p.2 ≠ 0 →
        _root_.MonomialOrder.degLex.toSyn (_root_.MonomialOrder.degLex.degree p.2) +
          _root_.MonomialOrder.degLex.toSyn (_root_.MonomialOrder.degLex.degree p.1) ≤
          _root_.MonomialOrder.degLex.toSyn (_root_.MonomialOrder.degLex.degree f))

/-- Soundness of bounded-degree membership proofs: if `IsMembershipProof C f cert`, then
`f ∈ I_C`. -/
theorem IsMembershipProof.mem_combinatorialIdeal {K : Type*} [Field K] [DecidableEq K]
    {D : Finset K} {Γ : Language D} {C : Instance Γ} {f : MvPolynomial (Fin C.numVars) K}
    {cert : List (MvPolynomial (Fin C.numVars) K × MvPolynomial (Fin C.numVars) K)}
    (hcert : IsMembershipProof C f cert) :
    f ∈ C.combinatorialIdeal := by
  rw [hcert.1]
  have hmem : ∀ p ∈ cert, p.2 ∈ C.combinatorialIdeal := fun p hp ↦ (hcert.2 p hp).1
  clear hcert
  induction cert with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Ideal.add_mem _
      (Ideal.mul_mem_left _ hd.1 (hmem hd List.mem_cons_self))
      (ih fun p hp ↦ hmem p (List.mem_cons_of_mem hd hp))

/-- Every `IsGroebnerMembershipProof C G f cert` witnesses `degLex.IsRemainder f G 0`. -/
theorem IsGroebnerMembershipProof.isRemainder_zero {K : Type*} [Field K] [DecidableEq K]
    {D : Finset K} {Γ : Language D} {C : Instance Γ}
    {G : Set (MvPolynomial (Fin C.numVars) K)} {f : MvPolynomial (Fin C.numVars) K}
    {cert : List (MvPolynomial (Fin C.numVars) K × MvPolynomial (Fin C.numVars) K)}
    (hcert : IsGroebnerMembershipProof C G f cert) :
    _root_.MonomialOrder.degLex.IsRemainder f G 0 := by
  refine isRemainder_zero_of_finset_sum (s := Finset.univ (α := Fin cert.length))
    (fun i ↦ (cert.get i).1) (fun i ↦ (cert.get i).2)
    (fun i _ ↦ (hcert.2 _ (List.get_mem cert i)).1) ?_
    (fun i _ hq hb ↦ (hcert.2 _ (List.get_mem cert i)).2 hq hb)
  rw [hcert.1.1]
  have hsum : ∀ l : List (MvPolynomial (Fin C.numVars) K × MvPolynomial (Fin C.numVars) K),
      (l.map fun p ↦ p.1 * p.2).sum = ∑ i : Fin l.length, (l.get i).1 * (l.get i).2 := by
    intro l
    induction l with
    | nil => simp
    | cons hd tl ih =>
      rw [List.map_cons, List.sum_cons, ih]
      symm
      exact Fin.sum_univ_succ fun i : Fin (tl.length + 1) ↦
        ((hd :: tl).get i).1 * ((hd :: tl).get i).2
  exact hsum cert

/-- Definition 2.24 & membership equivalence (`def:dTruncated GB`, `eq:Gd`, `main.tex:556–576`):
if `G` is a `degLex` Gröbner basis of `C.combinatorialIdeal` and `f.totalDegree ≤ d`, then
`f ∈ I_C` if and only if `0` is the `degLex`-remainder of `f` modulo `G ∩ K[X]_d =
truncatedBasis G d`, and every `degLex`-remainder of `f` modulo `truncatedBasis G d` has total
degree at most `d`. -/
theorem mem_combinatorialIdeal_iff_truncated_degLex {K : Type*} [Field K] [DecidableEq K]
    {D : Finset K} {Γ : Language D} {C : Instance Γ}
    {G : Set (MvPolynomial (Fin C.numVars) K)} {f : MvPolynomial (Fin C.numVars) K} {d : ℕ}
    (hG : _root_.MonomialOrder.degLex.IsGroebnerBasis G C.combinatorialIdeal)
    (hf : f.totalDegree ≤ d) :
    (f ∈ C.combinatorialIdeal ↔
      _root_.MonomialOrder.degLex.IsRemainder f (truncatedBasis G d) 0) ∧
    (∀ r, _root_.MonomialOrder.degLex.IsRemainder f (truncatedBasis G d) r →
      r.totalDegree ≤ d) :=
  ⟨mem_iff_isRemainder_truncatedBasis_zero hG hf,
    fun _ hr ↦ totalDegree_le_of_isRemainder_degLex hr hf⟩

/-- Remark 2.25 (`rm:order`, `main.tex:579–581`): in contrast to `degLex`, dividing a polynomial of
fixed degree `d ≥ 1` by a reduced `lex` Gröbner basis can produce a remainder of arbitrarily large
total degree `> k`. -/
theorem lex_remainder_degree_unbounded {K : Type*} [Field K] {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    ∃ (I : Ideal (MvPolynomial (Fin 2) K)) (G : Set (MvPolynomial (Fin 2) K))
      (f r : MvPolynomial (Fin 2) K),
      _root_.MonomialOrder.lex.IsReducedGroebnerBasis G I ∧
      f.totalDegree = d ∧
      _root_.MonomialOrder.lex.IsRemainder f G r ∧
      k < r.totalDegree := by
  classical
  let m := _root_.MonomialOrder.lex (σ := Fin 2)
  let s : ℕ := k + 1
  let g : MvPolynomial (Fin 2) K := X 0 - X 1 ^ s
  let G : Set (MvPolynomial (Fin 2) K) := {g}
  let I : Ideal (MvPolynomial (Fin 2) K) := Ideal.span G
  let f : MvPolynomial (Fin 2) K := X 0 ^ d
  let r : MvPolynomial (Fin 2) K := X 1 ^ (d * s)
  have hlt : Finsupp.single (1 : Fin 2) s ≺[m] Finsupp.single 0 1 := by
    rw [_root_.MonomialOrder.lex_lt_iff]
    refine ⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j), by simp⟩
  have hg_eq : g = monomial (Finsupp.single 0 1) 1 - monomial (Finsupp.single 1 s) 1 := by
    change X 0 - X 1 ^ s = _
    rw [X, X_pow_eq_monomial]
  have hne_exp : Finsupp.single (1 : Fin 2) s ≠ Finsupp.single 0 1 :=
    fun h ↦ lt_irrefl _ (h ▸ hlt)
  have hg_coeff : g.coeff (Finsupp.single 0 1) = 1 := by
    simp [hg_eq, coeff_monomial, hne_exp]
  have hg_ne : g ≠ 0 := fun h ↦ by simp [h] at hg_coeff
  have hg_deg : m.degree g = Finsupp.single 0 1 := by
    refine m.toSyn.injective (le_antisymm ?_
      (m.le_degree (mem_support_iff.2 (hg_coeff.symm ▸ (one_ne_zero (α := K))))))
    refine m.degree_le_iff.2 fun c hc ↦ ?_
    rw [hg_eq] at hc
    rcases Finset.mem_union.1 (support_sub _ _ _ hc) with h1 | h2
    · rw [Finset.mem_singleton.1 (support_monomial_subset h1)]
    · rw [Finset.mem_singleton.1 (support_monomial_subset h2)]
      exact hlt.le
  have hg_monic : m.Monic g := by
    rw [_root_.MonomialOrder.Monic, _root_.MonomialOrder.leadingCoeff, hg_deg, hg_coeff]
  have hGB : m.IsGroebnerBasis G I := by
    refine (buchberger_criterion m rfl).2 fun g₁ hg₁ g₂ hg₂ hne ↦ ?_
    rw [Set.mem_singleton_iff.1 hg₁, Set.mem_singleton_iff.1 hg₂] at hne
    exact absurd rfl hne
  have hred : m.IsReducedGroebnerBasis G I :=
    ⟨hGB, fun _ h ↦ (Set.mem_singleton_iff.1 h) ▸ hg_ne,
      fun _ h ↦ (Set.mem_singleton_iff.1 h) ▸ hg_monic,
      fun _ h₁ _ _ _ h₂ hne ↦
        absurd ((Set.mem_singleton_iff.1 h₂).trans (Set.mem_singleton_iff.1 h₁).symm) hne⟩
  let q : MvPolynomial (Fin 2) K :=
    ∑ j ∈ Finset.range d, X 0 ^ j * (X 1 ^ s) ^ (d - 1 - j)
  have hfq : f = q * g + r := by
    have hgeom := geom_sum₂_mul (X 0 : MvPolynomial (Fin 2) K) (X 1 ^ s) d
    have hpow : (X 1 ^ s : MvPolynomial (Fin 2) K) ^ d = r := by
      simp [r, ← pow_mul, mul_comm]
    change X 0 ^ d = q * (X 0 - X 1 ^ s) + r
    rw [← hpow, show q * (X 0 - X 1 ^ s) = X 0 ^ d - (X 1 ^ s) ^ d from hgeom, sub_add_cancel]
  have hf_deg : m.degree f = Finsupp.single 0 d ∧ f ≠ 0 := by
    have hfe : f = monomial (Finsupp.single 0 d) 1 := by simp [f, X_pow_eq_monomial]
    refine ⟨by rw [hfe, m.degree_monomial, ite_eq_right one_ne_zero], fun h ↦ ?_⟩
    have hc : f.coeff (Finsupp.single 0 d) = 1 := by simp [hfe]
    simp [h] at hc
  have hq_le : q ≠ 0 → m.degree g + m.degree q ≼[m] m.degree f := by
    intro hq0
    rw [hg_deg, hf_deg.1, map_add]
    have hqd : m.degree q ≼[m] Finsupp.single 0 (d - 1) := by
      refine m.degree_le_iff.2 fun c hc ↦ ?_
      have hne_c : q.coeff c ≠ 0 := mem_support_iff.1 hc
      simp only [q, coeff_sum] at hne_c
      obtain ⟨j, hj, hcj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne_c
      have hjd : j ≤ d - 1 := by
        have := Finset.mem_range.1 hj
        omega
      have hterm : (X 0 : MvPolynomial (Fin 2) K) ^ j * (X 1 ^ s) ^ (d - 1 - j) =
          monomial (Finsupp.single 0 j + Finsupp.single 1 (s * (d - 1 - j))) 1 := by
        rw [← pow_mul, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one]
      rw [hterm, coeff_monomial] at hcj
      split_ifs at hcj with heq
      · subst heq
        rcases lt_or_eq_of_le hjd with hlt_j | rfl
        · exact (_root_.MonomialOrder.lex_lt_iff.2
            ⟨0, fun u hu ↦ absurd hu (Fin.not_lt_zero u), by simp [hlt_j]⟩).le
        · simp
      · exact absurd rfl hcj
    have hsum_single : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 0 (d - 1) =
        Finsupp.single 0 d := by
      rw [← Finsupp.single_add]
      congr 1
      omega
    calc m.toSyn (Finsupp.single 0 1) + m.toSyn (m.degree q)
        ≤ m.toSyn (Finsupp.single 0 1) + m.toSyn (Finsupp.single 0 (d - 1)) :=
          add_le_add_right hqd _
      _ = m.toSyn (Finsupp.single 0 d) := by rw [← map_add, hsum_single]
  have hrem : m.IsRemainder f G r := by
    let qf : G →₀ MvPolynomial (Fin 2) K := Finsupp.single ⟨g, rfl⟩ q
    refine _root_.MonomialOrder.isRemainder_iff.2 ⟨⟨qf, ?_, ?_⟩, ?_⟩
    · simpa [qf, Finsupp.linearCombination_single, smul_eq_mul] using hfq
    · rintro ⟨b, hb⟩
      have hbg : b = g := Set.mem_singleton_iff.1 hb
      subst hbg
      simp only [qf, Finsupp.single_eq_same]
      rcases eq_or_ne q 0 with hq0 | hq0
      · simp [hq0]
      · rw [_root_.MonomialOrder.toWithBotSyn_withBotDegree_add_le_iff hg_ne hq0 hf_deg.2,
          ← map_add]
        exact hq_le hq0
    · intro c hc b hb _ hle
      rw [Set.mem_singleton_iff.1 hb, hg_deg] at hle
      have hre : r = monomial (Finsupp.single 1 (d * s)) 1 := by simp [r, X_pow_eq_monomial]
      rw [hre] at hc
      rw [Finset.mem_singleton.1 (support_monomial_subset hc)] at hle
      have := hle 0
      simp at this
  have hf_td : f.totalDegree = d := by
    simp [f, X_pow_eq_monomial, totalDegree_monomial]
  have hr_td : r.totalDegree = d * s := by
    simp [r, X_pow_eq_monomial, totalDegree_monomial]
  refine ⟨I, G, f, r, hred, hf_td, hrem, ?_⟩
  rw [hr_td]
  have hle : 1 * s ≤ d * s := Nat.mul_le_mul_right s hd
  dsimp [s] at hle ⊢
  omega

end IMPAndTruncatedBases

end Papers.arxiv_2410_22102
