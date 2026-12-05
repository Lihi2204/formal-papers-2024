module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Bernardoni, "A Universal Property
   of the Spectrum of a Ring and the Semiring of its Ideals", arXiv:2404.10937,
   https://arxiv.org/abs/2404.10937. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.PrincipalIdealDomain
public import Papers.arxiv_2404_10937.PrimeFilter
public import Papers.arxiv_2404_10937.SemiringValuation

import Mathlib.Algebra.EuclideanDomain.Int

/-!
# Counterexample Witnesses and Repaired Equivalences on `R = ℤ`

This module formalizes self-contained counterexamples on the commutative principal ideal domain
`R = ℤ` and sharp equivalence theorems under standard Lean axioms, documenting the compiled-source
statement and proof-remark discrepancies in William Bernardoni, *"A Universal Property of the
Spectrum of a Ring and the Semiring of its Ideals"* (`arXiv:2404.10937v1`):

1. **Partition-completeness vs. infinitary idempotence**: `PartitionCompleteSemiring` formalizes the
   infinitary summation and partition-decomposition axioms (`template.tex`, lines 306–317). Over any
   Baker semiring, `isGLB_isum_iff_isum_const` proves that `isum b` is the greatest lower bound of
   `Set.range b` for every family `b` if and only if nonempty constant sums are idempotent
   (`isum (fun _ : I ↦ a) = a`). Without infinitary idempotence, `ThreeElemOmegaSemiring =
   {ω < 1 < 0}` with support-based `omegaISum` satisfies all partition-completeness axioms while
   `omegaISum (fun _ : ℤ ↦ .one) = .omega ≠ .one`; on `R = ℤ`, `intOmegaValuation` violates
   `N((1)) = ν(1)` (`omegaISum_intOmegaValuation_span_one_ne`) and no unital homomorphism
   `(Ideal ℤ)ᵒᵈ →+* ThreeElemOmegaSemiring` preserves `ℤ`-indexed infima
   (`not_exists_ringHom_ideal_int_map_iInf_omegaISum`).
2. **Non-unit properness for prime elements and prime filters**: on `(Ideal ℤ)ᵒᵈ`, `toDual ⊤ = 1`
   and `Set.univ = principalFilter (toDual ⊤)` satisfy the unguarded multiplicative primality
   implication even though `(⊤ : Ideal ℤ)` is not a prime ideal and `Set.univ` is not proper
   (`top_ideal_int_weakPrime_not_prime`, `univ_filter_ideal_int_weakPrime_not_proper`), confirming
   the necessity of `¬ (p ≤ 1)` in `IsSemiringPrimeElem` and `(1 : Γ) ∉ F` in `IsPrimeFilter`.
3. **Non-multiplicativity and non-injectivity of upward-preimage ideal maps**: on `R = ℤ` (both a
   PID and a commutative Noetherian ring), `evenBoolValuation` has upward-preimage map
   `evenIdealOfVal` with `evenIdealOfVal (0 * 0) = toDual (2) ≠ toDual (4) = evenIdealOfVal 0 *
   evenIdealOfVal 0` (`evenIdealOfVal_not_mul`), and pushing forward to `CoframeSemiring ThreeChain`
   yields a non-injective upward-preimage map (`not_injective_evenThreeChainIdealOfVal`).

## Main declarations

* `PartitionCompleteSemiring`, `isGLB_isum_iff_isum_const`,
  `instPartitionCompleteSemiringOfIsCompleteBaker`
* `ThreeElemOmegaSemiring`, `omegaISum`, `instPartitionCompleteSemiringThreeElemOmega`,
  `omegaISum_const_int_one`, `intOmegaValuation`, `omegaISum_intOmegaValuation_span_one_ne`,
  `not_exists_ringHom_ideal_int_map_iInf_omegaISum`
* `top_ideal_int_weakPrime_not_prime`, `not_isSemiringPrimeElem_top_ideal_int`,
  `univ_filter_ideal_int_weakPrime_not_proper`, `not_isPrimeFilter_univ_ideal_int`
* `evenBoolValuation`, `evenIdealOfVal`, `evenIdealOfVal_not_mul`, `ThreeChain`,
  `evenThreeChainValuation`, `evenThreeChainIdealOfVal`, `not_injective_evenThreeChainIdealOfVal`

## Source correspondence

* `template.tex`:
  * Definition 2.20 (lines 306–324), Theorem 4.15 (line 735), Theorem 4.18 (lines 755–757),
    Corollary 4.21 (`\label{thm:I(R) initial}`, lines 790–794): Section 1.
  * Definition 4.24 (lines 846–850), Proposition 4.25 (`\label{thm:KrullsDef}`, lines 852–855),
    Definition 4.26 (line 867), Proposition 4.27 (`\label{thm:PrincipalPrimeisPrime}`,
    lines 878–880): Section 2.
  * Proof remark inside Theorem 4.15 (line 727): Section 3.
-/

@[expose] public section

namespace Papers.arxiv_2404_10937

open scoped BigOperators
universe u v

/-! ### 1. Partition-completeness vs. infinitary idempotence -/

/-- A semiring `S : Type v` equipped with an infinitary summation operator `isum` over `Type u`
index types satisfying empty, singleton, binary, reindexing, Sigma-partition associativity, and
two-sided multiplicative distributivity laws. -/
class PartitionCompleteSemiring (S : Type v) [Semiring S] where
  /-- Infinitary sum of an `I`-indexed family `b : I → S`. -/
  isum : ∀ {I : Type u}, (I → S) → S
  /-- Empty index sum equals `0`. -/
  isum_empty : ∀ {I : Type u} [IsEmpty I] (b : I → S), isum b = 0
  /-- Singleton index sum evaluates at `default`. -/
  isum_unique : ∀ {I : Type u} [Unique I] (b : I → S), isum b = b default
  /-- Two-element index sum over `ULift Bool` agrees with binary `+`. -/
  isum_ulift_bool : ∀ a b : S, isum (fun x : ULift.{u} Bool ↦ Bool.rec a b x.down) = a + b
  /-- Invariance of `isum` under index bijections `e : I' ≃ I`. -/
  isum_reindex : ∀ {I I' : Type u} (e : I' ≃ I) (b : I → S), isum (b ∘ e) = isum b
  /-- Disjoint-partition (`Sigma`) associativity of `isum`. -/
  isum_sigma : ∀ {J : Type u} {β : J → Type u} (b : Sigma β → S),
    isum (fun j ↦ isum (fun i ↦ b ⟨j, i⟩)) = isum b
  /-- Left distributivity of `*` over `isum`. -/
  mul_isum : ∀ {I : Type u} (a : S) (b : I → S), a * isum b = isum (fun i ↦ a * b i)
  /-- Right distributivity of `*` over `isum`. -/
  isum_mul : ∀ {I : Type u} (b : I → S) (a : S), isum b * a = isum (fun i ↦ b i * a)

namespace PartitionCompleteSemiring

/-- Binary `Bool`-indexed sum in a `Type 0`-indexed `PartitionCompleteSemiring`. -/
theorem isum_bool {S : Type v} [Semiring S] [PartitionCompleteSemiring.{0, v} S] (a b : S) :
    isum.{0, v} (Bool.rec a b) = a + b := by
  simpa [Function.comp_def] using (isum_reindex.{0, v} Equiv.ulift (Bool.rec a b)).symm.trans
    (isum_ulift_bool.{0, v} a b)

private theorem isum_split_pred {S : Type v} [Semiring S] [PartitionCompleteSemiring.{u, v} S]
    {I : Type u} (P : I → Prop) (b : I → S) :
    isum b = isum (fun x : {i : I // P i} ↦ b x.1) + isum (fun x : {i : I // ¬ P i} ↦ b x.1) := by
  classical
  let β : ULift.{u} Bool → Type u := fun flag ↦ cond flag.down {i : I // ¬ P i} {i : I // P i}
  let e : Sigma β ≃ I :=
    { toFun := fun p ↦ match p with | ⟨⟨false⟩, x⟩ => x.1 | ⟨⟨true⟩, x⟩ => x.1
      invFun := fun i ↦ if h : P i then ⟨⟨false⟩, ⟨i, h⟩⟩ else ⟨⟨true⟩, ⟨i, h⟩⟩
      left_inv := fun p ↦ match p with
        | ⟨⟨false⟩, ⟨i, hi⟩⟩ => by dsimp; simp [hi]
        | ⟨⟨true⟩, ⟨i, hni⟩⟩ => by dsimp; simp [hni]
      right_inv := fun i ↦ by by_cases h : P i <;> simp [h] }
  calc
    isum b = isum (fun flag : ULift.{u} Bool ↦ isum (fun z : β flag ↦ b (e ⟨flag, z⟩))) :=
      (isum_reindex e b).symm.trans (isum_sigma _).symm
    _ = isum (fun flag : ULift.{u} Bool ↦
          Bool.rec (isum (fun x : {i : I // P i} ↦ b x.1))
            (isum (fun x : {i : I // ¬ P i} ↦ b x.1)) flag.down) := by
        congr 1; ext ⟨flag⟩; cases flag <;> rfl
    _ = isum (fun x : {i : I // P i} ↦ b x.1) + isum (fun x : {i : I // ¬ P i} ↦ b x.1) :=
        isum_ulift_bool _ _

private theorem isum_finset_coe {S : Type v} [Semiring S] [PartitionCompleteSemiring.{u, v} S]
    {I : Type u} (s : Finset I) (b : I → S) :
    isum (fun x : ↥s ↦ b x.1) = ∑ i ∈ s, b i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have _ : IsEmpty ↥(∅ : Finset I) := ⟨fun x ↦ Finset.notMem_empty x.1 x.2⟩
    rw [isum_empty, Finset.sum_empty]
  | insert a t hat ih =>
    rw [isum_split_pred (fun x : ↥(insert a t) ↦ x.1 = a), Finset.sum_insert hat]
    let _ : Unique {x : ↥(insert a t) // x.1 = a} :=
      ⟨⟨⟨⟨a, Finset.mem_insert_self a t⟩, rfl⟩⟩, fun ⟨⟨x, _⟩, hx⟩ ↦ by
        change x = a at hx; subst hx; rfl⟩
    let et : ↥t ≃ {x : ↥(insert a t) // x.1 ≠ a} :=
      ⟨fun y ↦ ⟨⟨y.1, Finset.mem_insert_of_mem y.2⟩, fun h ↦ hat (h ▸ y.2)⟩,
        fun z ↦ ⟨z.1.1, (Finset.mem_insert.mp z.1.2).resolve_left z.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [isum_unique, ← isum_reindex et (fun z : {x : ↥(insert a t) // x.1 ≠ a} ↦ b z.1.1)]
    exact congrArg (b a + ·) ih

/-- Agreement of `PartitionCompleteSemiring.isum` with finite `Finset.univ` sums on `[Fintype I]`.
-/
theorem isum_fintype {S : Type v} [Semiring S] [PartitionCompleteSemiring.{u, v} S]
    {I : Type u} [Fintype I] (b : I → S) : isum b = ∑ i, b i := by
  let e : ↥(Finset.univ : Finset I) ≃ I :=
    ⟨fun x ↦ x.1, fun i ↦ ⟨i, Finset.mem_univ i⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact (isum_reindex e b).symm.trans (isum_finset_coe Finset.univ b)

/-- In any Baker semiring with `PartitionCompleteSemiring`, `isum b ≤ b i₀` for every `i₀ : I`. -/
theorem isum_le {S : Type v} [Semiring S] [PartialOrder S] [IsBakerSemiring S]
    [PartitionCompleteSemiring.{u, v} S] {I : Type u} (b : I → S) (i₀ : I) : isum b ≤ b i₀ := by
  let _ : Unique {i : I // i = i₀} := ⟨⟨⟨i₀, rfl⟩⟩, fun ⟨i, hi⟩ ↦ by subst hi; rfl⟩
  have hsplit : isum b = b i₀ + isum (fun x : {i : I // i ≠ i₀} ↦ b x.1) := by
    rw [isum_split_pred (fun i : I ↦ i = i₀) b, isum_unique]; rfl
  rw [IsBakerSemiring.le_iff_add_eq_left, hsplit,
    add_comm (b i₀) (isum (fun x : {i : I // i ≠ i₀} ↦ b x.1)), add_assoc,
    IsAddIdempotentSemiring.add_self, add_comm]

end PartitionCompleteSemiring

/-- **Sharp completeness equivalence**: over any Baker semiring `S` equipped with
`PartitionCompleteSemiring S`, `isum b` is the greatest lower bound of `Set.range b` for every
family `b : I → S` if and only if nonempty constant infinitary sums are idempotent
(`isum (fun _ : I ↦ a) = a`). -/
theorem isGLB_isum_iff_isum_const {S : Type v} [Semiring S] [PartialOrder S]
    [IsBakerSemiring S] [PartitionCompleteSemiring.{u, v} S] :
    (∀ {I : Type u} (b : I → S), IsGLB (Set.range b) (PartitionCompleteSemiring.isum b)) ↔
      (∀ {I : Type u} [Nonempty I] (a : S),
        PartitionCompleteSemiring.isum (fun _ : I ↦ a) = a) := by
  refine ⟨fun hglb I _ a ↦ ?_, fun hidem I b ↦ ?_⟩
  · have h := hglb (fun _ : I ↦ a); rw [Set.range_const] at h; exact h.unique isGLB_singleton
  · refine ⟨by rintro _ ⟨i, rfl⟩; exact PartitionCompleteSemiring.isum_le b i, fun c hc ↦ ?_⟩
    by_cases hI : Nonempty I
    · let F : (Σ _ : ULift.{u} Bool, I) → S := fun ⟨flag, i⟩ ↦ Bool.rec (b i) c flag.down
      let e : (Σ _ : I, ULift.{u} Bool) ≃ (Σ _ : ULift.{u} Bool, I) :=
        ⟨fun ⟨i, flag⟩ ↦ ⟨flag, i⟩, fun ⟨flag, i⟩ ↦ ⟨i, flag⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      have hfubini₁ : PartitionCompleteSemiring.isum F = PartitionCompleteSemiring.isum b + c := by
        rw [← PartitionCompleteSemiring.isum_sigma F]
        have hcongr : (fun flag : ULift.{u} Bool ↦
            PartitionCompleteSemiring.isum (fun i : I ↦ F ⟨flag, i⟩)) =
            (fun flag : ULift.{u} Bool ↦
              Bool.rec (PartitionCompleteSemiring.isum b) c flag.down) := by
          ext ⟨flag⟩; cases flag; exacts [rfl, hidem c]
        rw [hcongr, PartitionCompleteSemiring.isum_ulift_bool]
      have hfubini₂ : PartitionCompleteSemiring.isum F =
          PartitionCompleteSemiring.isum (fun i : I ↦ b i + c) := by
        rw [← PartitionCompleteSemiring.isum_reindex e F,
          ← PartitionCompleteSemiring.isum_sigma (F ∘ e)]
        congr 1; ext i; exact PartitionCompleteSemiring.isum_ulift_bool (b i) c
      have hbc : ∀ i : I, b i + c = c := fun i ↦ by
        rw [add_comm, IsBakerSemiring.add_eq_left_of_le (hc ⟨i, rfl⟩)]
      rw [IsBakerSemiring.le_iff_add_eq_left, add_comm, ← hfubini₁, hfubini₂]
      simp_rw [hbc]; exact hidem c
    · have _ : IsEmpty I := not_nonempty_iff.mp hI
      rw [PartitionCompleteSemiring.isum_empty]; exact IsBakerSemiring.le_zero c

/-- Every `IsCompleteBakerSemiring` is a `PartitionCompleteSemiring` under `isum b = ⨅ i, b i`,
satisfying both sides of `isGLB_isum_iff_isum_const`. -/
noncomputable instance instPartitionCompleteSemiringOfIsCompleteBaker {S : Type v}
    [Semiring S] [CompleteLattice S] [IsCompleteBakerSemiring S] :
    PartitionCompleteSemiring.{u, v} S where
  isum b := ⨅ i, b i
  isum_empty _ := by rw [iInf_of_empty, IsBakerSemiring.zero_eq_top]
  isum_unique _ := by simp
  isum_ulift_bool a b := by
    refine le_antisymm (IsBakerSemiring.le_add
      (iInf_le _ (⟨false⟩ : ULift.{u} Bool)) (iInf_le _ (⟨true⟩ : ULift.{u} Bool))) ?_
    exact le_iInf fun ⟨flag⟩ ↦ by
      cases flag; exacts [IsBakerSemiring.add_le_left a b, IsBakerSemiring.add_le_right a b]
  isum_reindex e _ := by exact e.iInf_comp
  isum_sigma _ := by exact iInf_sigma.symm
  mul_isum a b := by exact IsCompleteBakerSemiring.mul_iInf a b
  isum_mul b a := by exact IsCompleteBakerSemiring.iInf_mul b a

/-- The 3-element commutative, linearly ordered, additively idempotent Baker semiring
`{ω < 1 < 0}` separating partition-completeness from infinitary idempotence. -/
inductive ThreeElemOmegaSemiring : Type
  /-- Absorbing infinite-sum bottom element `ω`. -/
  | omega
  /-- Multiplicative identity `1`. -/
  | one
  /-- Additive identity `0` (top element in the Baker order). -/
  | zero
  deriving DecidableEq

namespace ThreeElemOmegaSemiring

/-- Index map `ThreeElemOmegaSemiring → Fin 3` (`omega ↦ 0`, `one ↦ 1`, `zero ↦ 2`). -/
def toFin : ThreeElemOmegaSemiring → Fin 3 | .omega => 0 | .one => 1 | .zero => 2
/-- Inverse map `Fin 3 → ThreeElemOmegaSemiring`. -/
def ofFin : Fin 3 → ThreeElemOmegaSemiring | 0 => .omega | 1 => .one | 2 => .zero
/-- Canonical bijection between `ThreeElemOmegaSemiring` and `Fin 3`. -/
def equivFin3 : ThreeElemOmegaSemiring ≃ Fin 3 :=
  ⟨toFin, ofFin, fun x ↦ by cases x <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
/-- Finite enumeration instance for `ThreeElemOmegaSemiring`. -/
instance instFintype : Fintype ThreeElemOmegaSemiring := Fintype.ofEquiv (Fin 3) equivFin3.symm
/-- `ThreeElemOmegaSemiring` has cardinality `3`. -/
@[simp] theorem card_eq_three : Fintype.card ThreeElemOmegaSemiring = 3 :=
  (Fintype.card_congr equivFin3).trans (Fintype.card_fin 3)
/-- Additive identity `0 = .zero` on `ThreeElemOmegaSemiring`. -/
instance instZero : Zero ThreeElemOmegaSemiring := ⟨.zero⟩
/-- Multiplicative identity `1 = .one` on `ThreeElemOmegaSemiring`. -/
instance instOne : One ThreeElemOmegaSemiring := ⟨.one⟩
/-- Idempotent addition (`min` in `ω < 1 < 0`) on `ThreeElemOmegaSemiring`. -/
instance instAdd : Add ThreeElemOmegaSemiring where
  add | .omega, _ | _, .omega => .omega | .one, _ | _, .one => .one | .zero, .zero => .zero
/-- Commutative multiplication on `ThreeElemOmegaSemiring` (`0` annihilates, `1` is neutral,
`ω * ω = ω`). -/
instance instMul : Mul ThreeElemOmegaSemiring where
  mul | .zero, _ | _, .zero => .zero | .one, x | x, .one => x | .omega, .omega => .omega

/-- Commutative semiring instance on `ThreeElemOmegaSemiring`. -/
instance instCommSemiring : CommSemiring ThreeElemOmegaSemiring where
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_add a := (by cases a <;> rfl); add_zero a := by cases a <;> rfl
  add_comm a b := (by cases a <;> cases b <;> rfl); nsmul := nsmulRec
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := (by cases a <;> rfl); mul_one a := by cases a <;> rfl
  zero_mul a := (by cases a <;> rfl); mul_zero a := by cases a <;> rfl
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  right_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  mul_comm a b := (by cases a <;> cases b <;> rfl); npow := npowRec

/-- Total Baker order `ω < 1 < 0` on `ThreeElemOmegaSemiring`. -/
instance instLinearOrder : LinearOrder ThreeElemOmegaSemiring :=
  LinearOrder.lift' toFin equivFin3.injective
/-- `ThreeElemOmegaSemiring` is a Baker semiring (`a ≤ b ↔ a + b = a`). -/
instance instIsBakerSemiring : IsBakerSemiring ThreeElemOmegaSemiring where
  add_idem a := by cases a <;> rfl
  le_iff_add_eq_left a b := by cases a <;> cases b <;> decide
/-- Explicit separation `.omega ≠ .one` in `ThreeElemOmegaSemiring`. -/
theorem omega_ne_one : (ThreeElemOmegaSemiring.omega : ThreeElemOmegaSemiring) ≠ .one := by decide
/-- Strict inequality `.omega < .one` in `ThreeElemOmegaSemiring`. -/
theorem omega_lt_one : (ThreeElemOmegaSemiring.omega : ThreeElemOmegaSemiring) < .one := by decide

end ThreeElemOmegaSemiring

/-- Support-based infinitary sum on `ThreeElemOmegaSemiring`: returns `.omega` if some term equals
`.omega` or infinitely many terms are nonzero, `.one` if finitely many (at least one) terms are
nonzero and none equals `.omega`, and `.zero` if all terms are `.zero`. -/
noncomputable def omegaISum {I : Type*} (b : I → ThreeElemOmegaSemiring) :
    ThreeElemOmegaSemiring := by
  classical exact
    if (∃ i, b i = .omega) ∨ {i : I | b i ≠ .zero}.Infinite then .omega
    else if ∃ i, b i ≠ .zero then .one else .zero

private theorem omegaISum_eq_zero_iff {I : Type*} {b : I → ThreeElemOmegaSemiring} :
    omegaISum b = .zero ↔ ∀ i, b i = .zero := by
  classical
  dsimp [omegaISum]; split_ifs with h₁ h₂
  · refine ⟨fun h ↦ False.elim (by cases h), fun hall ↦ False.elim ?_⟩
    rcases h₁ with ⟨i, hi⟩ | hinf
    · exact absurd (hall i ▸ hi) (by decide)
    · exact hinf (by simp [hall])
  · exact ⟨fun h ↦ False.elim (by cases h), fun hall ↦ let ⟨i, hi⟩ := h₂; False.elim (hi (hall i))⟩
  · exact ⟨fun _ i ↦ by_contra fun hi ↦ h₂ ⟨i, hi⟩, fun _ ↦ rfl⟩

private theorem omegaISum_ne_zero_iff {I : Type*} {b : I → ThreeElemOmegaSemiring} :
    omegaISum b ≠ .zero ↔ ∃ i, b i ≠ .zero := by
  classical exact omegaISum_eq_zero_iff.not.trans not_forall

private theorem omegaISum_eq_omega_iff {I : Type*} {b : I → ThreeElemOmegaSemiring} :
    omegaISum b = .omega ↔ (∃ i, b i = .omega) ∨ {i : I | b i ≠ .zero}.Infinite := by
  classical
  dsimp [omegaISum]; split_ifs with h₁ _
  · exact ⟨fun _ ↦ h₁, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ False.elim (by cases h), fun h ↦ False.elim (h₁ h)⟩
  · exact ⟨fun h ↦ False.elim (by cases h), fun h ↦ False.elim (h₁ h)⟩

private theorem eq_of_zero_and_omega_iff {x y : ThreeElemOmegaSemiring}
    (hz : x = .zero ↔ y = .zero) (hw : x = .omega ↔ y = .omega) : x = y := by
  cases x <;> cases y <;> simp_all

private theorem omega_mul_isum {I : Type*} (a : ThreeElemOmegaSemiring)
    (b : I → ThreeElemOmegaSemiring) : a * omegaISum b = omegaISum (fun i ↦ a * b i) := by
  classical
  cases a
  · by_cases hall : ∀ i, b i = .zero
    · rw [omegaISum_eq_zero_iff.mpr hall,
        omegaISum_eq_zero_iff.mpr fun i ↦ by rw [hall i]; rfl]; rfl
    · obtain ⟨i₀, hi₀⟩ := not_forall.mp hall
      have hne : omegaISum b ≠ .zero := omegaISum_ne_zero_iff.mpr ⟨i₀, hi₀⟩
      have hlhs : ThreeElemOmegaSemiring.omega * omegaISum b = .omega := by
        cases h : omegaISum b; exacts [rfl, rfl, False.elim (hne h)]
      have hbi₀ : ThreeElemOmegaSemiring.omega * b i₀ = .omega := by
        cases h : b i₀; exacts [rfl, rfl, False.elim (hi₀ h)]
      rw [hlhs, omegaISum_eq_omega_iff.mpr (Or.inl ⟨i₀, hbi₀⟩)]
  · change 1 * omegaISum b = omegaISum (fun i ↦ 1 * b i); simp only [one_mul]
  · change 0 * omegaISum b = omegaISum (fun i ↦ 0 * b i)
    simp only [zero_mul]; exact (omegaISum_eq_zero_iff.mpr fun _ ↦ rfl).symm

/-- `ThreeElemOmegaSemiring` equipped with `omegaISum` satisfies every axiom of
`PartitionCompleteSemiring` over arbitrary index universes `Type u`. -/
noncomputable instance instPartitionCompleteSemiringThreeElemOmega :
    PartitionCompleteSemiring.{u, 0} ThreeElemOmegaSemiring where
  isum := omegaISum
  isum_empty b := by exact omegaISum_eq_zero_iff.mpr fun i ↦ IsEmpty.elim ‹_› i
  isum_unique {I} _ b := by
    have hfin : ¬ {i : I | b i ≠ .zero}.Infinite := Set.not_infinite.mpr (Set.toFinite _)
    cases hb : b default
    · exact omegaISum_eq_omega_iff.mpr (Or.inl ⟨default, hb⟩)
    · apply eq_of_zero_and_omega_iff
      · simp [omegaISum_eq_zero_iff, Unique.forall_iff, hb]
      · simp [omegaISum_eq_omega_iff, Unique.exists_iff, hb, hfin]
    · exact omegaISum_eq_zero_iff.mpr (Unique.forall_iff.mpr hb)
  isum_ulift_bool a b := by
    have hfin : ¬ {x : ULift.{u} Bool |
        Bool.rec a b x.down ≠ ThreeElemOmegaSemiring.zero}.Infinite :=
      Set.not_infinite.mpr (Set.toFinite _)
    apply eq_of_zero_and_omega_iff
    · rw [omegaISum_eq_zero_iff, Equiv.ulift.forall_congr_left, Bool.forall_bool]
      change (a = .zero ∧ b = .zero) ↔ a + b = .zero
      cases a <;> cases b <;> decide
    · rw [omegaISum_eq_omega_iff, or_iff_left hfin, Equiv.ulift.exists_congr_left, Bool.exists_bool]
      change (a = .omega ∨ b = .omega) ↔ a + b = .omega
      cases a <;> cases b <;> decide
  isum_reindex e b := by
    apply eq_of_zero_and_omega_iff
    · rw [omegaISum_eq_zero_iff, omegaISum_eq_zero_iff]
      exact ⟨fun h i ↦ by simpa using h (e.symm i), fun h i' ↦ h (e i')⟩
    · rw [omegaISum_eq_omega_iff, omegaISum_eq_omega_iff]
      refine or_congr ⟨fun ⟨i', hi'⟩ ↦ ⟨e i', hi'⟩,
        fun ⟨i, hi⟩ ↦ ⟨e.symm i, by simpa using hi⟩⟩ ?_
      have himg : e '' {i' | (b ∘ e) i' ≠ .zero} = {i | b i ≠ .zero} := by
        ext i; refine ⟨?_, fun hi ↦ ⟨e.symm i, by simpa using hi, e.apply_symm_apply i⟩⟩
        rintro ⟨i', hi', rfl⟩; exact hi'
      rw [← himg, Set.infinite_image_iff e.injective.injOn]
  isum_sigma {J β} b := by
    classical
    set g : J → ThreeElemOmegaSemiring := fun j ↦ omegaISum (fun i : β j ↦ b ⟨j, i⟩)
    apply eq_of_zero_and_omega_iff
    · simp only [omegaISum_eq_zero_iff, g, Sigma.forall]
    · rw [omegaISum_eq_omega_iff, omegaISum_eq_omega_iff]
      refine ⟨?_, ?_⟩
      · rintro (⟨j, hj⟩ | hinfJ)
        · rcases omegaISum_eq_omega_iff.mp hj with ⟨i, hi⟩ | hinf_j
          · exact Or.inl ⟨⟨j, i⟩, hi⟩
          · refine Or.inr ((hinf_j.image (f := fun i : β j ↦ (⟨j, i⟩ : Sigma β))
              (fun _ _ _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2)).mono ?_)
            rintro _ ⟨i, hi, rfl⟩; exact hi
        · refine Or.inr ?_
          rw [← Set.infinite_coe_iff] at hinfJ ⊢
          have hex : ∀ j : ↥{j : J | g j ≠ .zero}, ∃ i : β j.1, b ⟨j.1, i⟩ ≠ .zero :=
            fun j ↦ omegaISum_ne_zero_iff.mp j.2
          exact Infinite.of_injective
            (fun j : ↥{j : J | g j ≠ .zero} ↦
              (⟨⟨j.1, (hex j).choose⟩, (hex j).choose_spec⟩ : ↥{p : Sigma β | b p ≠ .zero}))
            fun j₁ j₂ h ↦ Subtype.ext (Sigma.mk.inj_iff.mp (Subtype.ext_iff.mp h)).1
      · rintro (⟨⟨j, i⟩, hi⟩ | hinfS)
        · exact Or.inl ⟨j, omegaISum_eq_omega_iff.mpr (Or.inl ⟨i, hi⟩)⟩
        · by_contra! hnot
          have _ : Finite ↥{j : J | g j ≠ .zero} := hnot.2
          have _ : ∀ j : ↥{j : J | g j ≠ .zero},
              Finite ↥{i : β j.1 | b ⟨j.1, i⟩ ≠ .zero} := fun j ↦ by
            have hnw := omegaISum_eq_omega_iff.not.mp (hnot.1 j.1)
            exact Set.not_infinite.mp (not_or.mp hnw).2
          let emb : ↥{p : Sigma β | b p ≠ .zero} →
              Σ j : ↥{j : J | g j ≠ .zero}, ↥{i : β j.1 | b ⟨j.1, i⟩ ≠ .zero} :=
            fun ⟨⟨j, i⟩, hp⟩ ↦ ⟨⟨j, omegaISum_ne_zero_iff.mpr ⟨i, hp⟩⟩, ⟨i, hp⟩⟩
          have hinj : Function.Injective emb := by
            rintro ⟨⟨j₁, i₁⟩, _⟩ ⟨⟨j₂, i₂⟩, _⟩ h
            obtain ⟨hj, hi⟩ := Sigma.mk.inj_iff.mp h
            cases Subtype.ext_iff.mp hj; cases Subtype.ext_iff.mp (eq_of_heq hi); rfl
          have _ : Finite ↥{p : Sigma β | b p ≠ .zero} := Finite.of_injective emb hinj
          exact (Set.infinite_coe_iff.mpr hinfS).false
  mul_isum a b := by exact omega_mul_isum a b
  isum_mul b a := by rw [mul_comm]; simp_rw [mul_comm _ a]; exact omega_mul_isum a b

/-- Constant `ℤ`-indexed sum of `.one` in `ThreeElemOmegaSemiring` equals `.omega` rather than
`.one`, refuting infinitary idempotence under partition-completeness alone. -/
theorem omegaISum_const_int_one :
    omegaISum (fun _ : ℤ ↦ ThreeElemOmegaSemiring.one) = .omega :=
  omegaISum_eq_omega_iff.mpr <| Or.inr <|
    Set.infinite_univ.mono fun _ _ ↦ (by decide : ThreeElemOmegaSemiring.one ≠ .zero)

/-- Constant sum of `.one` over `J = (⊤ : Ideal ℤ)` in `ThreeElemOmegaSemiring` equals `.omega ≠
.one`. -/
theorem omegaISum_const_top_ideal_int_one :
    omegaISum (fun _ : ↥(⊤ : Ideal ℤ) ↦ ThreeElemOmegaSemiring.one) = .omega :=
  omegaISum_eq_omega_iff.mpr <| Or.inr <| by
    have _ : Infinite ↥(⊤ : Ideal ℤ) :=
      Infinite.of_injective (fun n : ℤ ↦ (⟨n, Submodule.mem_top⟩ : ↥(⊤ : Ideal ℤ)))
        fun _ _ h ↦ Subtype.ext_iff.mp h
    exact Set.infinite_univ.mono fun _ _ ↦ (by decide : ThreeElemOmegaSemiring.one ≠ .zero)

/-- Positive generalized valuation `ℤ → ThreeElemOmegaSemiring` sending `0 ↦ .zero` and `n ≠ 0` to
`.one`. -/
def intOmegaValuation : SemiringValuation ℤ ThreeElemOmegaSemiring where
  toFun n := if n = 0 then .zero else .one
  map_zero' := rfl
  map_one' := by decide
  map_mul' a b := by
    rcases eq_or_ne a 0 with rfl | ha
    · by_cases hb : b = 0 <;> simp only [zero_mul, hb, ↓reduceIte] <;> rfl
    · rcases eq_or_ne b 0 with rfl | hb
      · simp only [mul_zero, ha, ↓reduceIte]; rfl
      · simp only [ha, hb, mul_ne_zero ha hb, ↓reduceIte]; rfl
  map_add_ge' a b := by split_ifs <;> first | omega | decide
  map_neg_one' := by decide

/-- Positivity of `intOmegaValuation`: `1 ≤ intOmegaValuation n` for every `n : ℤ`. -/
theorem one_le_intOmegaValuation (n : ℤ) : 1 ≤ intOmegaValuation n := by
  change (ThreeElemOmegaSemiring.one : ThreeElemOmegaSemiring) ≤ if n = 0 then .zero else .one
  split_ifs <;> decide

/-- Evaluating `N(J) = ∑_{x ∈ J} ν(x)` on `J = Ideal.span {(1 : ℤ)}` gives `.omega`. -/
theorem omegaISum_intOmegaValuation_span_one :
    omegaISum (fun x : ↥(Ideal.span ({(1 : ℤ)} : Set ℤ)) ↦ intOmegaValuation x.1) = .omega := by
  refine omegaISum_eq_omega_iff.mpr (Or.inr (Set.infinite_coe_iff.mp ?_))
  refine Infinite.of_injective
    (fun k : ℕ ↦ (⟨⟨((k + 1 : ℕ) : ℤ), by simp [Ideal.span_singleton_one]⟩, ?_⟩ :
      ↥{x : ↥(Ideal.span ({(1 : ℤ)} : Set ℤ)) | intOmegaValuation x.1 ≠ .zero})) ?_
  · change (if ((k + 1 : ℕ) : ℤ) = 0 then ThreeElemOmegaSemiring.zero else .one) ≠ .zero
    have hk : ((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
    simp only [hk, ↓reduceIte]; decide
  · intro k₁ k₂ h; have hk := Subtype.ext_iff.mp (Subtype.ext_iff.mp h); dsimp at hk; omega

/-- On `R = ℤ` with `intOmegaValuation`, `N((1)) = .omega ≠ .one = ν(1)` without infinitary
idempotence. -/
theorem omegaISum_intOmegaValuation_span_one_ne :
    omegaISum (fun x : ↥(Ideal.span ({(1 : ℤ)} : Set ℤ)) ↦ intOmegaValuation x.1) ≠
      intOmegaValuation 1 := by rw [omegaISum_intOmegaValuation_span_one]; decide

/-- No unital semiring homomorphism `φ : (Ideal ℤ)ᵒᵈ →+* ThreeElemOmegaSemiring` commutes with
`ℤ`-indexed infima / `omegaISum`. -/
theorem not_exists_ringHom_ideal_int_map_iInf_omegaISum :
    ¬ ∃ φ : (Ideal ℤ)ᵒᵈ →+* ThreeElemOmegaSemiring,
      ∀ b : ℤ → (Ideal ℤ)ᵒᵈ, φ (⨅ n, b n) = omegaISum (fun n ↦ φ (b n)) := by
  rintro ⟨φ, hφ⟩; have h1 := hφ (fun _ : ℤ ↦ (1 : (Ideal ℤ)ᵒᵈ)); rw [iInf_const, φ.map_one] at h1
  change ThreeElemOmegaSemiring.one = omegaISum (fun _ : ℤ ↦ ThreeElemOmegaSemiring.one) at h1
  exact ThreeElemOmegaSemiring.omega_ne_one (omegaISum_const_int_one ▸ h1.symm)

/-! ### 2. Non-unit properness for prime elements and prime filters -/

/-- On `R = ℤ`, `OrderDual.toDual (⊤ : Ideal ℤ)` satisfies the unguarded multiplicative primality
implication `IsWeakSemiringPrimeElem` even though `(⊤ : Ideal ℤ)` is not a prime ideal. -/
theorem top_ideal_int_weakPrime_not_prime :
    IsWeakSemiringPrimeElem (OrderDual.toDual (⊤ : Ideal ℤ)) ∧ ¬ (⊤ : Ideal ℤ).IsPrime :=
  isWeakSemiringPrimeElem_top_int

/-- With the non-unit guard `¬ (p ≤ 1)`, `OrderDual.toDual (⊤ : Ideal ℤ)` is excluded from
`IsSemiringPrimeElem`, matching `¬ (⊤ : Ideal ℤ).IsPrime`. -/
theorem not_isSemiringPrimeElem_top_ideal_int :
    ¬ IsSemiringPrimeElem (OrderDual.toDual (⊤ : Ideal ℤ)) :=
  (isSemiringPrimeElem_ideal_iff (⊤ : Ideal ℤ)).not.mpr fun h ↦ h.ne_top rfl

/-- On `(Ideal ℤ)ᵒᵈ`, the improper filter `Set.univ` equals `principalFilter (toDual ⊤)`, is a
semiring filter satisfying the unguarded implication `a * b ∈ F → a ∈ F ∨ b ∈ F`, yet is not a
proper filter and contains `1 = toDual ⊤`. -/
theorem univ_filter_ideal_int_weakPrime_not_proper :
    (Set.univ : Set (Ideal ℤ)ᵒᵈ) = principalFilter (OrderDual.toDual (⊤ : Ideal ℤ)) ∧
      IsSemiringFilter (Set.univ : Set (Ideal ℤ)ᵒᵈ) ∧
      (∀ a b : (Ideal ℤ)ᵒᵈ, a * b ∈ (Set.univ : Set (Ideal ℤ)ᵒᵈ) →
        a ∈ (Set.univ : Set (Ideal ℤ)ᵒᵈ) ∨ b ∈ (Set.univ : Set (Ideal ℤ)ᵒᵈ)) ∧
      ¬ IsProperFilter (Set.univ : Set (Ideal ℤ)ᵒᵈ) ∧
      (1 : (Ideal ℤ)ᵒᵈ) ∈ (Set.univ : Set (Ideal ℤ)ᵒᵈ) := by
  refine ⟨Set.ext fun x ↦ ?_, isSemiringFilter_univ _, fun _ _ _ ↦ Or.inl trivial,
    fun h ↦ h.2 rfl, trivial⟩
  induction x using OrderDual.rec with | toDual I =>
    simp only [Set.mem_univ, mem_principalFilter_iff, true_iff]; exact (le_top : I ≤ ⊤)

/-- With `(1 : (Ideal ℤ)ᵒᵈ) ∉ F` in `IsPrimeFilter`, `Set.univ` is excluded from prime filters. -/
theorem not_isPrimeFilter_univ_ideal_int :
    ¬ IsPrimeFilter (Set.univ : Set (Ideal ℤ)ᵒᵈ) := fun h ↦ h.isProperFilter.2 rfl

/-! ### 3. Non-multiplicativity and non-injectivity of upward-preimage ideal maps on `R = ℤ` -/

/-- Witness that `ℤ` is simultaneously a principal ideal ring (`IsPrincipalIdealRing ℤ`, hence a
PID since `IsDomain ℤ`) and a commutative Noetherian ring (`IsNoetherianRing ℤ`). -/
theorem int_isPrincipalIdealRing_and_isNoetherianRing :
    IsPrincipalIdealRing ℤ ∧ IsNoetherianRing ℤ := ⟨inferInstance, inferInstance⟩

/-- Positive `2`-divisibility valuation `ℤ → BoolSemiring` (`2 ∣ n ↦ 0`, `¬ 2 ∣ n ↦ 1`). -/
def evenBoolValuation : SemiringValuation ℤ BoolSemiring where
  toFun n := if (2 : ℤ) ∣ n then 0 else 1
  map_zero' := by simp
  map_one' := by
    have h : ¬ ((2 : ℤ) ∣ 1) := by omega
    simp [h]
  map_mul' a b := by
    by_cases ha : (2 : ℤ) ∣ a
    · simp [ha, dvd_mul_of_dvd_left ha b]
    · by_cases hb : (2 : ℤ) ∣ b
      · simp [ha, hb, dvd_mul_of_dvd_right hb a]
      · have hab : ¬ ((2 : ℤ) ∣ a * b) := by
          rintro ⟨k, hk⟩
          have hodd : (2 * (a / 2) + 1) * (2 * (b / 2) + 1) =
              2 * (2 * (a / 2) * (b / 2) + a / 2 + b / 2) + 1 := by ring
          have ha' : a = 2 * (a / 2) + 1 := by omega
          have hb' : b = 2 * (b / 2) + 1 := by omega
          rw [ha', hb', hodd] at hk; omega
        simp [ha, hb, hab]
  map_add_ge' a b := by
    by_cases ha : (2 : ℤ) ∣ a <;> by_cases hb : (2 : ℤ) ∣ b <;> simp [ha, hb, dvd_add]
  map_neg_one' := by
    have h : ¬ ((2 : ℤ) ∣ -1) := by omega
    simp [h]

/-- Positivity of `evenBoolValuation`: `1 ≤ evenBoolValuation n` for every `n : ℤ`. -/
theorem one_le_evenBoolValuation (n : ℤ) : 1 ≤ evenBoolValuation n := BoolSemiring.one_le _

/-- Upward-preimage ideal map `γ ↦ {r ∈ ℤ | γ ≤ evenBoolValuation r}` in `(Ideal ℤ)ᵒᵈ`. -/
def evenIdealOfVal (γ : BoolSemiring) : (Ideal ℤ)ᵒᵈ :=
  OrderDual.toDual
    { carrier := {r : ℤ | γ ≤ evenBoolValuation r}
      zero_mem' := by
        simpa only [Set.mem_ofPred_eq, evenBoolValuation.map_zero] using IsBakerSemiring.le_zero γ
      add_mem' := fun {a b} ha hb ↦
        (IsBakerSemiring.le_add ha hb).trans (evenBoolValuation.map_add_ge a b)
      smul_mem' := fun r {a} ha ↦ by
        change γ ≤ evenBoolValuation (r * a); rw [evenBoolValuation.map_mul]
        simpa only [one_mul] using IsBakerSemiring.mul_mono (one_le_evenBoolValuation r) ha }

/-- Membership in `OrderDual.ofDual (evenIdealOfVal γ)`. -/
@[simp, grind =] theorem mem_ofDual_evenIdealOfVal_iff {γ : BoolSemiring} {r : ℤ} :
    r ∈ OrderDual.ofDual (evenIdealOfVal γ) ↔ γ ≤ evenBoolValuation r := Iff.rfl

/-- At `γ = 0`, `evenIdealOfVal 0` is the principal ideal `(2)` in `(Ideal ℤ)ᵒᵈ`. -/
theorem evenIdealOfVal_zero :
    evenIdealOfVal 0 = OrderDual.toDual (Ideal.span ({(2 : ℤ)} : Set ℤ)) := by
  apply congrArg OrderDual.toDual; ext r
  change (0 : BoolSemiring) ≤ (if (2 : ℤ) ∣ r then 0 else 1) ↔ r ∈ Ideal.span ({(2 : ℤ)} : Set ℤ)
  rw [Ideal.mem_span_singleton]; split_ifs with hdvd
  · simp [hdvd]
  · exact ⟨fun h ↦ False.elim (BoolSemiring.one_lt_zero.not_ge h), fun h ↦ False.elim (hdvd h)⟩

/-- Squaring `evenIdealOfVal 0` in `(Ideal ℤ)ᵒᵈ` yields `(2) * (2) = (4)`. -/
theorem evenIdealOfVal_zero_mul_zero_eq :
    evenIdealOfVal 0 * evenIdealOfVal 0 = OrderDual.toDual (Ideal.span ({(4 : ℤ)} : Set ℤ)) := by
  rw [evenIdealOfVal_zero]
  change OrderDual.toDual (Ideal.span ({(2 : ℤ)} : Set ℤ) * Ideal.span ({(2 : ℤ)} : Set ℤ)) = _
  rw [Ideal.span_singleton_mul_span_singleton]; norm_num

/-- Counterexample to multiplicativity of `γ ↦ I(γ)` on the PID and Noetherian ring `R = ℤ`:
`evenIdealOfVal (0 * 0) = toDual (2) ≠ toDual (4) = evenIdealOfVal 0 * evenIdealOfVal 0`. -/
theorem evenIdealOfVal_not_mul :
    evenIdealOfVal (0 * 0) ≠ evenIdealOfVal 0 * evenIdealOfVal 0 := by
  rw [evenIdealOfVal_zero_mul_zero_eq, zero_mul, evenIdealOfVal_zero]; intro hEq
  have hmem : (2 : ℤ) ∈ Ideal.span ({(4 : ℤ)} : Set ℤ) :=
    (OrderDual.toDual.injective hEq) ▸ Ideal.mem_span_singleton_self (2 : ℤ)
  rw [Ideal.mem_span_singleton] at hmem; omega

/-- A 3-element complete linear order (`0 < 1 < 2`) inducing a 3-element `CoframeSemiring`. -/
@[ext] structure ThreeChain where
  /-- Underlying index in `Fin 3`. -/
  val : Fin 3
  deriving DecidableEq

namespace ThreeChain
/-- Canonical bijection between `ThreeChain` and `Fin 3`. -/
def equivFin3 : ThreeChain ≃ Fin 3 := ⟨val, mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩
/-- Finite enumeration instance for `ThreeChain`. -/
instance instFintype : Fintype ThreeChain := Fintype.ofEquiv (Fin 3) equivFin3.symm
/-- `ThreeChain` has cardinality `3`. -/
@[simp] theorem card_eq_three : Fintype.card ThreeChain = 3 :=
  (Fintype.card_congr equivFin3).trans (Fintype.card_fin 3)
/-- Linear order on `ThreeChain` inherited from `Fin 3`. -/
instance instLinearOrder : LinearOrder ThreeChain where
  le a b := a.val ≤ b.val; lt a b := a.val < b.val; le_refl a := le_refl a.val
  le_trans _ _ _ := le_trans; lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h₁ h₂ := ThreeChain.ext (le_antisymm h₁ h₂); le_total a b := le_total a.val b.val
  toDecidableLE a b := inferInstanceAs (Decidable (a.val ≤ b.val))

/-- Complete lattice instance on `ThreeChain`. -/
noncomputable instance instCompleteLattice : CompleteLattice ThreeChain where
  __ := instLinearOrder.toLattice
  top := ⟨2⟩; le_top a := by have := a.val.isLt; change a.val ≤ 2; omega
  bot := ⟨0⟩; bot_le a := Nat.zero_le a.val.1
  sSup s := by classical exact if ⟨2⟩ ∈ s then ⟨2⟩ else if ⟨1⟩ ∈ s then ⟨1⟩ else ⟨0⟩
  sInf s := by classical exact if ⟨0⟩ ∈ s then ⟨0⟩ else if ⟨1⟩ ∈ s then ⟨1⟩ else ⟨2⟩
  isLUB_sSup s := by
    classical refine ⟨fun ⟨i⟩ ha ↦ ?_, fun ⟨c⟩ hc ↦ ?_⟩
    · fin_cases i <;> dsimp at ha ⊢ <;> split_ifs <;> decide
    · split_ifs with h2 h1; exacts [hc h2, hc h1, Nat.zero_le c.1]
  isGLB_sInf s := by
    classical refine ⟨fun ⟨i⟩ ha ↦ ?_, fun ⟨c⟩ hc ↦ ?_⟩
    · fin_cases i <;> dsimp at ha ⊢ <;> split_ifs <;> decide
    · split_ifs with h0 h1; exacts [hc h0, hc h1, by have := c.isLt; change c ≤ 2; omega]

/-- Coframe instance on `ThreeChain`. -/
noncomputable instance instCoframe : Order.Coframe ThreeChain :=
  Order.Coframe.ofMinimalAxioms
    { iInf_sup_le_sup_sInf a s := by
        classical
        change (⨅ b ∈ s, a ⊔ b) ≤ a ⊔ if ⟨0⟩ ∈ s then ⟨0⟩ else if ⟨1⟩ ∈ s then ⟨1⟩ else ⟨2⟩
        split_ifs with h0 h1; exacts [biInf_le (f := fun b ↦ a ⊔ b) h0,
          biInf_le (f := fun b ↦ a ⊔ b) h1, le_top.trans (le_sup_right (a := a) (b := ⊤))] }
end ThreeChain

/-- Finite enumeration instance for `CoframeSemiring ThreeChain`. -/
instance instFintypeCoframeThreeChain : Fintype (CoframeSemiring ThreeChain) :=
  Fintype.ofEquiv ThreeChain CoframeSemiring.ofCoframe
/-- `CoframeSemiring ThreeChain` has cardinality `3`. -/
@[simp] theorem card_coframeSemiring_threeChain : Fintype.card (CoframeSemiring ThreeChain) = 3 :=
  (Fintype.card_congr CoframeSemiring.toCoframe).trans ThreeChain.card_eq_three
/-- Positive valuation `ℤ → CoframeSemiring ThreeChain` (`2 ∣ n ↦ 0`, `¬ 2 ∣ n ↦ 1`). -/
noncomputable def evenThreeChainValuation : SemiringValuation ℤ (CoframeSemiring ThreeChain) :=
  evenBoolValuation.comp (boolSemiringHom (CoframeSemiring ThreeChain))
/-- Positivity of `evenThreeChainValuation`: `1 ≤ evenThreeChainValuation n` for every `n : ℤ`. -/
theorem one_le_evenThreeChainValuation (n : ℤ) : 1 ≤ evenThreeChainValuation n :=
  CoframeSemiring.one_le _

/-- Upward-preimage ideal map `γ ↦ {r ∈ ℤ | γ ≤ evenThreeChainValuation r}` in `(Ideal ℤ)ᵒᵈ`. -/
noncomputable def evenThreeChainIdealOfVal (γ : CoframeSemiring ThreeChain) : (Ideal ℤ)ᵒᵈ :=
  OrderDual.toDual
    { carrier := {r : ℤ | γ ≤ evenThreeChainValuation r}
      zero_mem' := by simpa only [Set.mem_ofPred_eq, evenThreeChainValuation.map_zero] using
        IsBakerSemiring.le_zero γ
      add_mem' := fun {a b} ha hb ↦
        (IsBakerSemiring.le_add ha hb).trans (evenThreeChainValuation.map_add_ge a b)
      smul_mem' := fun r {a} ha ↦ by
        change γ ≤ evenThreeChainValuation (r * a); rw [evenThreeChainValuation.map_mul]
        simpa only [one_mul] using IsBakerSemiring.mul_mono (one_le_evenThreeChainValuation r) ha }

/-- Counterexample to injectivity ("monic map") of `γ ↦ I(γ)` on `R = ℤ` into a complete
commutative Baker semiring: `CoframeSemiring.ofCoframe ⟨1⟩ ≠ 0`, yet both have the same upward
preimage `(2) : Ideal ℤ`. -/
theorem not_injective_evenThreeChainIdealOfVal :
    ¬ Function.Injective evenThreeChainIdealOfVal := by
  intro hinj; let mid : CoframeSemiring ThreeChain := CoframeSemiring.ofCoframe ⟨1⟩
  have hEq : evenThreeChainIdealOfVal mid = evenThreeChainIdealOfVal 0 := by
    apply congrArg OrderDual.toDual; ext r
    change mid ≤ evenThreeChainValuation r ↔ 0 ≤ evenThreeChainValuation r
    dsimp [evenThreeChainValuation, evenBoolValuation, mid]
    by_cases hdvd : (2 : ℤ) ∣ r
    · simp only [hdvd, ↓reduceIte, BoolSemiring.val_zero, Bool.false_eq_true, le_refl, iff_true]
      exact le_top (a := (⟨1⟩ : ThreeChain))
    · simp only [hdvd, ↓reduceIte, BoolSemiring.val_one]
      change (⟨1⟩ : ThreeChain) ≤ ⟨0⟩ ↔ (⟨2⟩ : ThreeChain) ≤ ⟨0⟩; decide
  have hval : (⟨1⟩ : ThreeChain) = ⟨2⟩ := congrArg CoframeSemiring.toCoframe (hinj hEq)
  exact absurd (congrArg ThreeChain.val hval) (by decide)

end Papers.arxiv_2404_10937
